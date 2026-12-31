import OMAReductions.R_Erdos699_erdos_699_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.NumberTheory.LucasPrimality

-- Reduction Erdos699.erdos_699.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1 of step Erdos699.erdos_699.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @dianconghong
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/405133
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/385556
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/afa4d8f4f4f6551a1ccf86150851100b48b6bc97/reductions/Erdos699.erdos_699.R1.H2.R2.H1.R1.H2.R1.H2.R1.lean
-- Source: https://www.erdosproblems.com/699
-- Source: https://erdosproblems.ai/wiki/research/erdos_699/remaining/details/cubic_abc_factorization
-- Source: https://erdosproblems.ai/wiki/research/erdos_699/remaining/details/cubic_uniform
-- Source: https://erdosproblems.ai/wiki/research/erdos_699/remaining/details/cubic_residue_groups
-- Source: https://erdosproblems.ai/wiki/research/erdos_699/archive/other_approaches/cubic_label_families
-- The finite window lemmas and parity restrictions are due to @sezryo.

/-
The ordinary square obstruction for Erdős 699.

Completing the square and extracting an integral shift gives a quadratic
in B, with no d. Successive nonzero integer errors give upper bounds
for H in terms of P = k² s v³, including H¹⁷ < 2¹¹⁵ P³⁸. Splitting the
shift forces coprime factorizations of A and 2Hv - 1. A cubic norm
argument excludes ten square classes of s under a condition on k.
A second argument with integer moments bounds both the column and its
distance from the midpoint by powers of the row size (column_bounds).
The more general lemma tall_columns does not need a choice of square
case. For N = n/2 it proves N^14 < 2^56 j^17, N^19 < 2^92 j^23
and N^5 < 756 (N-j)^6. These follow
from the two index-three divisibilities alone, given 4 | n, n ≥ 128,
and 4 ≤ j ≤ n/2. For each odd numerator a and even denominator
2m with a ≤ m, rational_columns gives a further gap around a/(2m).
The proof centers an integer polynomial to order five, then uses
its value modulo four. The ordinary case has a better constant.
For the sparse rows we also treat the direction 1/3. Here the polynomial
can vanish on less restricted rows. To exclude a zero we factor it
into two cubics and use the moduli 27 and 73 of the cubic label family.
At odd reduced denominators larger than three a fourth-order
moment rules out a common zero. See all_directions for the general
fifth-power gap, including its explicit threshold.
In no_eleven we also exclude the Pell conic with parameter 11 at
all heights. The extra divisibility from n-2 determines N modulo
121, which gives a nonsquare modulo 89. The bounds do not exhaust
the interior of the interval.

For each reduced p/q below one, quadratic_directions gives
N^5 < 432 |q (N-j)^2 - p N^2|^3 for N at least 32768 q^6,
or equality on a specified Pell conic with an additional cubic
congruence. The gap is unconditional for opposite parities and,
on the indicated sparse rows, for 1/11 and 5/7. For the latter the
proof uses quadratic reciprocity along a repeated squaring sequence.
A second descent handles B=15, K=1. This and the periodic tests
exclude all B below 23 in the ordinary case.

At h = 62 through 66, a finite floor test covers the larger v.
The smaller v use factorizations of Hv - 1 checked by Lucas certificates.
The remaining two steps are indexed by a = 1 and a = 3. In each case
h, v and a single divisor B determine the coefficients of the quadratic.
-/

namespace OMA.R_Erdos699_erdos_699_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Fin699_60

variable {H v k s A B d K E F : ℕ}

lemma dual (hf : A*B+1 = H*v) (hr : k*v^2*A = s*B^2+1) :
    s*B^3+B+k*v^2 = k*H*v^3 := by
  calc
    _ = (s*B^2+1)*B+k*v^2 := by ring
    _ = k*v^2*(A*B+1) := by rw [← hr]; ring
    _ = _ := by rw [hf]; ring

lemma defect (hf : A*B+1 = H*v) (hr : k*v^2*A = s*B^2+1)
    (hg : k*A^3 = s*H^2+d^2) :
    (v*d)^2+s*(2*A*B+1) = A^2 := by
  suffices s*(A*B)^2+((v*d)^2+s*(2*A*B+1)) =
      s*(A*B)^2+A^2 by exact Nat.add_left_cancel this
  calc
    _ = s*(A*B+1)^2+d^2*v^2 := by ring
    _ = (s*H^2+d^2)*v^2 := by rw [hf]; ring
    _ = (k*v^2*A)*A^2 := by rw [← hg]; ring
    _ = _ := by rw [hr]; ring

lemma large_A {m : ℕ} (hr : K*A = s*B^2+1) (hb : m*K ≤ B) :
    m*(s*B) < A := by
  apply Nat.lt_of_mul_lt_mul_right (a := K)
  calc
    _ = s*B*(m*K) := by ring
    _ ≤ s*B*B := Nat.mul_le_mul_left _ hb
    _ = s*B^2 := by ring
    _ < _ := by rw [Nat.mul_comm A K, hr]; omega

lemma shift_dvd (hf : A*B+1 = H*v) (hr : k*v^2*A = s*B^2+1) :
    v ∣ A-s*B := by
  have hc := ((adjacent hf).of_dvd_right (dvd_mul_left v H)).symm
  apply (hc.of_dvd_right (dvd_mul_left B A)).dvd_of_dvd_mul_right
  have h₁ : v ∣ A*B+1 := by rw [hf]; exact dvd_mul_left _ _
  have h₂ : v ∣ s*B^2+1 := ⟨k*v*A, by rw [← hr]; ring⟩
  rw [Nat.sub_mul, show s*B*B = s*B^2 by ring]
  simpa only [Nat.add_sub_add_right] using Nat.dvd_sub h₁ h₂

-- Subtract the two leading terms of the positive root, then factor again.
lemma complete_sq (hr : K*A = s*B^2+1)
    (hF : F^2+s*(2*A*B+1) = A^2)
    (hE : E+(2*(s*B)+K*s) = 2*A) :
    E^2 = (2*F)^2+K*s^2*(4*B+K) := by
  let C := 2*(s*B)+K*s
  change E+C = 2*A at hE
  suffices E^2+2*(2*A)*C =
      (2*F)^2+K*s^2*(4*B+K)+2*(2*A)*C by
    exact Nat.add_right_cancel this
  calc
    _ = (2*A)^2+C^2 := by rw [← hE]; ring
    _ = 4*(F^2+s*(2*A*B+1))+C^2 := by rw [hF]; ring
    _ = (2*F)^2+K*s^2*(4*B+K) +
        (8*A*s*B+4*s*(s*B^2+1)) := by unfold C; ring
    _ = _ := by rw [← hr]; unfold C; ring

lemma mod_four {x y z : ℕ} (h : x^2 = (2*y)^2+16*z) :
    4 ∣ x-2*y := by
  have h₂ : 2 ∣ x := by
    apply (Nat.pow_dvd_pow_iff (n := 2) (by decide)).mp
    exact ⟨y^2+4*z, by rw [h]; ring⟩
  obtain ⟨t, rfl⟩ := h₂
  have ht : t^2 = y^2+4*z := by
    apply Nat.eq_of_mul_eq_mul_left (n := 4) (by decide)
    calc
      _ = (2*t)^2 := by ring
      _ = _ := by rw [h]; ring
  have sqmod (u : ℕ) : u^2 % 2 = u % 2 := by
    rw [Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one u with he | he <;> rw [he]
  have he := sqmod t
  have he' := sqmod y
  omega

lemma four_ks
    (hp : (k % 2 = 1 ∧ 8 ∣ s) ∨ (4 ∣ k ∧ s % 2 = 1)) :
    4 ∣ k*s := by
  rcases hp with ⟨_, h⟩ | ⟨h, _⟩
  · exact dvd_mul_of_dvd_right (dvd_trans (by decide : 4 ∣ 8) h) _
  · exact dvd_mul_of_dvd_left h _

lemma factor_dvd (B v : ℕ)
    (hp : (k % 2 = 1 ∧ 8 ∣ s) ∨ (4 ∣ k ∧ s % 2 = 1)) :
    16 ∣ k*v^2*s^2*(4*B+k*v^2) := by
  rcases hp with ⟨_, ⟨u, rfl⟩⟩ | ⟨⟨u, rfl⟩, _⟩
  · exact ⟨4*k*v^2*u^2*(4*B+k*v^2), by ring⟩
  · exact ⟨u*v^2*s^2*(B+u*v^2), by ring⟩

lemma small_shift (hv : Odd v) (hk : 0 < k) (hs : 0 < s)
    (hp : (k % 2 = 1 ∧ 8 ∣ s) ∨ (4 ∣ k ∧ s % 2 = 1))
    (hf : A*B+1 = H*v) (hb : 2*(k*v^2) < B)
    (hr : k*v^2*A = s*B^2+1)
    (hg : k*A^3 = s*H^2+d^2) :
    ∃ z : ℕ, 0 < z ∧ 2*A = 2*(s*B)+k*v^2*s+2*v*(d+2*z) ∧
      16*z*(z+d) = k*s^2*(4*B+k*v^2) := by
  have hv0 : 0 < v := hv.pos
  have hA := large_A hr hb.le
  have hB := Nat.mul_le_mul_left s hb.le
  rw [show s*(2*(k*v^2)) = 2*(k*v^2*s) by ring] at hB
  let E := 2*A-(2*(s*B)+k*v^2*s)
  have hE : E+(2*(s*B)+k*v^2*s) = 2*A := Nat.sub_add_cancel (by omega)
  have heq := complete_sq hr (defect hf hr hg) hE
  have hlt : 2*(v*d) < E := by
    apply (Nat.pow_lt_pow_iff_left (n := 2) (by decide)).mp
    rw [heq]
    exact Nat.lt_add_of_pos_right (by positivity)
  have hfour : 4 ∣ E-2*(v*d) := by
    obtain ⟨t, ht⟩ := factor_dvd B v hp
    exact mod_four (z := t) (heq.trans (by rw [ht]))
  have hvd : v ∣ E-2*(v*d) := by
    have ht : v ∣ 2*(A-s*B) := dvd_mul_of_dvd_right (shift_dvd hf hr) _
    have hu : v ∣ k*v^2*s := ⟨k*v*s, by ring⟩
    rw [show E = 2*(A-s*B)-k*v^2*s by omega]
    exact Nat.dvd_sub (Nat.dvd_sub ht hu) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  have hc : Nat.Coprime 4 v := (Nat.coprime_two_left.mpr hv).pow_left 2
  obtain ⟨z, hz⟩ := hc.mul_dvd_of_dvd_of_dvd hfour hvd
  have hz0 : 0 < z := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hz; omega)
  have he : E = 2*(v*d)+4*v*z := by omega
  refine ⟨z, hz0, ?_, ?_⟩
  · rw [show 2*v*(d+2*z) = 2*(v*d)+4*v*z by ring]
    omega
  · apply Nat.eq_of_mul_eq_mul_left (n := v^2) (by positivity)
    suffices (2*(v*d))^2+v^2*(16*z*(z+d)) =
        (2*(v*d))^2+v^2*(k*s^2*(4*B+k*v^2)) by
      exact Nat.add_left_cancel this
    calc
      _ = E^2 := by rw [he]; ring
      _ = _ := by rw [heq]; ring

lemma narrow {z : ℕ} (hv : 0 < v) (hk : 0 < k) (hs : 0 < s)
    (hb : 3*(k*v^2) ≤ B) (hr : k*v^2*A = s*B^2+1)
    (he : 2*A = 2*(s*B)+k*v^2*s+2*v*(d+2*z))
    (hz : 16*z*(z+d) = k*s^2*(4*B+k*v^2)) :
    z*B < k^2*s*v^3 := by
  have hA := large_A hr hb
  have hB := Nat.mul_le_mul_left s hb
  rw [show s*(3*(k*v^2)) = 3*(k*v^2*s) by ring] at hB
  have ha : 3*A < 10*v*(z+d) := by
    have hh : 2*(10*v*(z+d)) = 5*(2*v*(d+2*z))+10*v*d := by ring
    omega
  have hgap : z*A < k*s^2*B*v := by
    have hK : 0 < k*v^2 := by positivity
    apply Nat.lt_of_mul_lt_mul_right (a := 48)
    calc
      _ = 16*z*(3*A) := by ring
      _ ≤ 16*z*(10*v*(z+d)) := Nat.mul_le_mul_left _ ha.le
      _ = 10*v*(16*z*(z+d)) := by ring
      _ = (k*s^2*v)*(10*(4*B+k*v^2)) := by rw [hz]; ring
      _ < (k*s^2*v)*(48*B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ = _ := by ring
  apply Nat.lt_of_mul_lt_mul_right (a := s*B)
  calc
    _ = z*(s*B^2) := by ring
    _ ≤ z*(k*v^2*A) := Nat.mul_le_mul_left _ (by omega)
    _ = z*A*(k*v^2) := by ring
    _ < k*s^2*B*v*(k*v^2) := Nat.mul_lt_mul_of_pos_right hgap (by positivity)
    _ = _ := by ring

lemma upper_B {z : ℕ} (hv : 0 < v) (hk : 0 < k) (hs : 0 < s)
    (hp : (k % 2 = 1 ∧ 8 ∣ s) ∨ (4 ∣ k ∧ s % 2 = 1))
    (hr : k*v^2*A = s*B^2+1)
    (he : 2*A = 2*(s*B)+k*v^2*s+2*v*(d+2*z))
    (hz0 : 0 < z) (hz : 16*z*(z+d) = k*s^2*(4*B+k*v^2)) :
    B < k^2*s*v^3 := by
  by_cases h : 3*(k*v^2) ≤ B
  · have h₁ := narrow hv hk hs h hr he hz
    have h₂ : B ≤ z*B := by simpa using Nat.mul_le_mul_right B hz0
    exact h₂.trans_lt h₁
  · have h₁ : 4 ≤ k*s := Nat.le_of_dvd (by positivity) (four_ks hp)
    calc
      _ < 3*(k*v^2) := Nat.lt_of_not_ge h
      _ ≤ (k*s*v)*(k*v^2) := Nat.mul_le_mul_right _
        (by have : k*s ≤ k*s*v := by simpa using Nat.mul_le_mul_left (k*s) hv
            omega)
      _ = _ := by ring

lemma no_cube (hs : 0 < s) (hb : 2*(k*v^2) < B)
    (ht : s*B^3+B+k*v^2 = k*H*v^3) :
    ∀ x : ℕ, s^2*k*H ≠ x^3 := by
  intro x hx
  have he : (x*v)^3 = (s*B)^3+s^2*(B+k*v^2) := by
    calc
      _ = s^2*(k*H*v^3) := by rw [mul_pow, ← hx]; ring
      _ = _ := by rw [← ht]; ring
  have hB : 0 < B := by omega
  have h₁ : s*B < x*v := by
    apply (Nat.pow_lt_pow_iff_left (n := 3) (by decide)).mp
    rw [he]
    exact Nat.lt_add_of_pos_right (by positivity)
  have h₂ : B ≤ B^2 := Nat.le_self_pow (by decide) _
  have h₃ : s^2*(B+k*v^2) < 3*(s*B)^2 := by
    calc
      _ < s^2*(3*B^2) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ = _ := by ring
  have hc := Nat.pow_le_pow_left (show s*B+1 ≤ x*v from h₁) 3
  rw [show (s*B+1)^3 = (s*B)^3+3*(s*B)^2+3*(s*B)+1 by ring] at hc
  omega

lemma no_scaled_cube {h a : ℕ} (hs : 0 < s) (hb : 2*(k*v^2) < B)
    (ht : s*B^3+B+k*v^2 = k*(2^(h-1)*a)*v^3) :
    ∀ x : ℕ, s^2*k*a*2^((h-1) % 3) ≠ x^3 := by
  intro x hx
  apply no_cube hs hb ht (x*2^((h-1) / 3))
  calc
    _ = s^2*k*a*(2^((h-1) % 3)*2^(3*((h-1) / 3))) := by
      rw [← pow_add, Nat.mod_add_div]; ring
    _ = _ := by rw [mul_pow, ← hx, ← pow_mul, Nat.mul_comm ((h-1) / 3)]; ring

-- Put u = ksv/4 and p = u + z. The new quadratic in B has positive discriminant.
lemma shift_product {u p z : ℕ} (hu : k*s*v = 4*u) (hP : p = u+z)
    (he : 2*A = 2*(s*B)+k*v^2*s+2*v*(d+2*z))
    (hz : 16*z*(z+d) = k*s^2*(4*B+k*v^2)) :
    A = s*B+v*(d+2*p) ∧ v*p*(p+d) = u*A := by
  have ha : A = s*B+v*(d+2*p) := by
    apply Nat.eq_of_mul_eq_mul_left (n := 2) (by decide)
    rw [he, hP, show k*v^2*s = (k*s*v)*v by ring, hu]
    ring
  have hp : v*p*(p+d) = u*A := by
    apply Nat.eq_of_mul_eq_mul_left (n := 16) (by decide)
    calc
      _ = v*(16*z*(z+d))+16*v*u*(u+2*z+d) := by rw [hP]; ring
      _ = 4*(k*s*v)*(s*B)+v*(k*s*v)^2 +
          16*v*u*(u+2*z+d) := by rw [hz]; ring
      _ = _ := by rw [hu, ha, hP]; ring
  exact ⟨ha, hp⟩

lemma quad {u p z : ℕ} (hu : k*s*v = 4*u) (hP : p = u+z)
    (hr : k*v^2*A = s*B^2+1)
    (he : 2*A = 2*(s*B)+k*v^2*s+2*v*(d+2*z))
    (hz : 16*z*(z+d) = k*s^2*(4*B+k*v^2)) :
    s*z*B^2+z = k*v^2*p*s*B+k*v^3*p^2 := by
  obtain ⟨ha,hp⟩ := shift_product hu hP he hz
  have hq : z*A = p*s*B+v*p^2 := by
    suffices z*A+u*A = p*s*B+v*p^2+u*A by
      exact Nat.add_right_cancel this
    calc
      _ = p*A := by rw [hP]; ring
      _ = p*s*B+v*p^2+v*p*(p+d) := by rw [ha]; ring
      _ = _ := by rw [hp]
  calc
    _ = z*(s*B^2+1) := by ring
    _ = k*v^2*(z*A) := by rw [← hr]; ring
    _ = _ := by rw [hq]; ring

lemma discriminant {u p z : ℕ} (hu : k*s*v = 4*u) (hP : p = u+z)
    (hk : 0 < k) (hv : 0 < v) (_hs : 0 < s) (hu0 : 0 < u)
    (hq : s*z*B^2+z = k*v^2*p*s*B+k*v^3*p^2) :
    ∃ y : ℕ, y+8*v*u*p = 4*s*z*B ∧
      y^2+16*s*z^2 = 64*v^2*u*p^3 := by
  have h1 : z < k*v^3*p^2 := by
    calc
      _ < p := by omega
      _ ≤ p^2 := Nat.le_self_pow (by decide) _
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
  have h2 : 8*v*u*p ≤ 4*s*z*B := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < B by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h] at hq
      simp only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, mul_zero, zero_add] at hq
      omega)
    have hi : k*v^2*p*s*B < s*z*B^2 := by omega
    calc
      _ = 2*(k*s*v)*v*p*B := by rw [hu]; ring
      _ = 2*(k*v^2*p*s*B) := by ring
      _ ≤ 4*(s*z*B^2) := by omega
      _ = _ := by ring
  obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le h2
  rw [Nat.add_comm] at hy
  refine ⟨y, hy.symm, ?_⟩
  have hd : (4*s*z*B)^2+16*s*z^2 =
      2*(8*v*u*p)*(4*s*z*B)+64*v^2*u*p^2*z := by
    calc
      _ = 16*s*z*(s*z*B^2+z) := by ring
      _ = 16*(k*s*v)*v*p*(s*z*B) +
          16*v^2*(k*s*v)*p^2*z := by rw [hq]; ring
      _ = _ := by rw [hu]; ring
  let c := 8*v*u*p
  suffices y^2+16*s*z^2+2*c*(y+c) =
      64*v^2*u*p^3+2*c*(y+c) by exact Nat.add_right_cancel this
  calc
    _ = (y+c)^2+16*s*z^2+c^2 := by ring
    _ = (4*s*z*B)^2+16*s*z^2+c^2 := by unfold c; rw [hy]
    _ = _ := by rw [hd, hy]; unfold c; rw [hP]; ring


-- Two consecutive terms of the binomial expansion trap y in a short interval.
-- All comparisons use polynomial identities, without estimates on real roots.
lemma trap {u z y : ℕ} (hu : 0 < u) (hv : 0 < v) (hz : 0 < z) (hs : s ≤ 4*u)
    (hy : y^2+16*s*z^2 = 64*v^2*u*(u+z)^3) :
    v*(8*u^2+12*u*z) < y ∧
    y < v*(8*u^2+12*u*z+3*z^2) ∧
    2*u*(v*(8*u^2+12*u*z+3*z^2)-y) < 9*v*z^3 := by
  let L := v*(8*u^2+12*u*z)
  let X := v*(8*u^2+12*u*z+3*z^2)
  have h₁ : L < y := by
    have ht : s < v^2*u*(3*u+4*z) := by
      calc
        _ ≤ 4*u := hs
        _ < (3*u+4*z)*u := Nat.mul_lt_mul_of_pos_right (by omega) hu
        _ = u*(3*u+4*z) := by ring
        _ ≤ _ := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by positivity)
    have hlt := Nat.mul_lt_mul_of_pos_right ht (show 0 < 16*z^2 by positivity)
    have he : L^2+(v^2*u*(3*u+4*z))*(16*z^2) =
        y^2+s*(16*z^2) := by
      rw [show s*(16*z^2) = 16*s*z^2 by ring, hy]; unfold L; ring
    apply (Nat.pow_lt_pow_iff_left (n := 2) (by decide)).mp
    omega
  have he : X^2 = y^2+(v^2*z^3*(8*u+9*z)+16*s*z^2) := by
    calc
      _ = 64*v^2*u*(u+z)^3+v^2*z^3*(8*u+9*z) := by
        unfold X; ring
      _ = _ := by rw [← hy]; ring
  have h₂ : y < X := by
    apply (Nat.pow_lt_pow_iff_left (n := 2) (by decide)).mp
    rw [he]
    exact Nat.lt_add_of_pos_right (by positivity)
  refine ⟨h₁, h₂, ?_⟩
  have hleft : 2*v*u*(8*u+9*z) < X+y := by
    calc
      _ ≤ X+L := by
        rw [show X+L = 2*v*u*(8*u+9*z)+(6*v*u*z+3*v*z^2)
          by unfold X L; ring]
        exact Nat.le_add_right _ _
      _ < _ := Nat.add_lt_add_left h₁ _
  have hright : 16*s*z^2 ≤ 8*v^2*z^3*(8*u+9*z) := by
    calc
      _ ≤ 16*(4*u)*z^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
      _ = 8*z^2*(8*u) := by ring
      _ ≤ 8*z^3*(8*u+9*z) := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hz (by decide))) (by omega)
      _ ≤ (8*z^3*(8*u+9*z))*v^2 := Nat.le_mul_of_pos_right _ (by positivity)
      _ = _ := by ring
  apply Nat.lt_of_mul_lt_mul_right (a := v*(8*u+9*z))
  calc
    _ = 2*v*u*(8*u+9*z)*(X-y) := by unfold X; ring
    _ < (X+y)*(X-y) := Nat.mul_lt_mul_of_pos_right hleft (by omega)
    _ = v^2*z^3*(8*u+9*z)+16*s*z^2 := by
      rw [← Nat.sq_sub_sq, he, Nat.add_sub_cancel_left]
    _ ≤ v^2*z^3*(8*u+9*z)+8*v^2*z^3*(8*u+9*z) :=
      Nat.add_le_add_left hright _
    _ = _ := by ring

lemma z_bounds {u z : ℕ} (hu : k*s*v = 4*u) (hk : 0 < k) (hv : 0 < v)
    (hs : 0 < s) (hz : 0 < z)
    (hq : s*z*B^2+z = k*v^2*(u+z)*s*B+k*v^3*(u+z)^2) :
    k*s < 18*z^3 ∧ s < 3*v*z^2 ∧
      k*v^2*(4*u+5*z) < 4*z*B ∧
      4*s*z*B < k*v^2*(4*u+5*z)*s+3*v*z^2 ∧
      ∃ T D : ℕ, 0 < T ∧ 0 < D ∧
        4*z*B = k*v^2*(4*u+5*z)+T ∧
        s*T+D = 3*v*z^2 ∧ k*s*D < 18*z^3 := by
  have h0 : 0 < u := by have : 0 < k*s*v := by positivity
                        omega
  have hs' : s ≤ 4*u := by
    rw [← hu]
    exact le_trans (Nat.le_mul_of_pos_left _ hk) (Nat.le_mul_of_pos_right _ hv)
  obtain ⟨y, hy, he⟩ := discriminant hu rfl hk hv hs h0 hq
  obtain ⟨hl, hx, ht⟩ := trap h0 hv hz hs' he
  let M := k*v^2*(4*u+5*z)
  have mid : M*s = v*(8*u^2+12*u*z)+8*v*u*(u+z) := by
    calc
      _ = (k*s*v)*v*(4*u+5*z) := by unfold M; ring
      _ = _ := by rw [hu]; ring
  have lo : M < 4*z*B := by
    apply Nat.lt_of_mul_lt_mul_right (a := s)
    rw [mid, show 4*z*B*s = 4*s*z*B by ring, ← hy]
    omega
  have hi : 4*s*z*B < M*s+3*v*z^2 := by
    rw [mid, ← hy]
    rw [show v*(8*u^2+12*u*z+3*z^2) =
        v*(8*u^2+12*u*z)+3*v*z^2 by ring] at hx
    omega
  obtain ⟨T, hT⟩ := Nat.exists_eq_add_of_le lo.le
  have hT0 : 0 < T := by omega
  let X := v*(8*u^2+12*u*z+3*z^2)
  let D := X-y
  have hd : 0 < D := Nat.sub_pos_of_lt hx
  have hd' : s*T+D = 3*v*z^2 := by
    have eq : X+8*v*u*(u+z) = M*s+3*v*z^2 := by
      rw [mid]; unfold X; ring
    have heq : 4*s*z*B = M*s+s*T := by
      rw [show 4*s*z*B = (4*z*B)*s by ring, hT]; ring
    change y < X at hx
    unfold D
    omega
  have hds : k*s*D < 18*z^3 := by
    apply Nat.lt_of_mul_lt_mul_right (a := v)
    rw [show k*s*D*v = (k*s*v)*D by ring, hu,
        show 4*u*D = 2*(2*u*D) by ring,
        show 18*z^3*v = 2*(9*v*z^3) by ring]
    exact Nat.mul_lt_mul_of_pos_left ht (by decide)
  refine ⟨(Nat.le_mul_of_pos_right _ hd).trans_lt hds, ?_, lo, hi,
    T, D, hT0, hd, hT, hd', hds⟩
  exact (Nat.le_mul_of_pos_right s hT0).trans_lt (by omega)


lemma near_limit (hs : 0 < s)
    (hb : 2*(k*v^2) < B) (hu : B < 6*(k*v^2))
    (ht : s*B^3+B+k*v^2 = k*H*v^3) :
    H < 216*k^2*s*v^3 := by
  apply Nat.lt_of_mul_lt_mul_right (a := k*v^3)
  calc
    _ = s*B^3+B+k*v^2 := by rw [ht]; ring
    _ < s*B^3+s*(3*B^2+3*B+1) := by
      have h := Nat.le_mul_of_pos_left (3*B^2+3*B+1) hs
      omega
    _ = s*(B+1)^3 := by ring
    _ ≤ s*(6*(k*v^2))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 3)
    _ = _ := by ring

lemma far_limit {u z : ℕ}
    (hu : k*s*v = 4*u) (hb : 6*(k*v^2) ≤ B)
    (hn : z*B < k^2*s*v^3)
    (hi : 4*s*z*B < k*v^2*(4*u+5*z)*s+3*v*z^2) :
    3*(z*B) < k^2*s*v^3 := by
  have hw : k^2*s*v^3 = k*v^2*(4*u) := by rw [← hu]; ring
  have hz : z < u := by
    apply Nat.lt_of_mul_lt_mul_right (a := 4*(k*v^2))
    calc
      _ ≤ z*B := Nat.mul_le_mul_left z (by omega)
      _ < _ := hn
      _ = _ := by rw [hw]; ring
  have hs1 : 3*v*z^2 ≤ k*v^2*z*s := by
    calc
      _ = 3*z*(v*z) := by ring
      _ ≤ 4*u*(v*z) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [← hu]; ring
  have ht : 4*(z*B) < k*v^2*(4*u)+6*(k*v^2)*z := by
    apply Nat.lt_of_mul_lt_mul_right (a := s)
    calc
      _ = 4*s*z*B := by ring
      _ < _ := hi
      _ ≤ k*v^2*(4*u+5*z)*s+k*v^2*z*s :=
        Nat.add_le_add_left hs1 _
      _ = _ := by ring
  have hmul := Nat.mul_le_mul_right z hb
  rw [mul_comm B z] at hmul
  rw [hw]
  omega

lemma height_bound {z L M : ℕ} (hv : 0 < v) (hk : 0 < k) (hs : 0 < s)
    (hH : 46656 ≤ H) (hb : 2*(k*v^2) < B)
    (ht : s*B^3+B+k*v^2 = k*H*v^3)
    (hfar : 6*(k*v^2) ≤ B → 3*(z*B) < k^2*s*v^3)
    (hM : 0 < M) (hz : L ≤ 18*M*z^3) (hl : 0 < L) (hw : L ≤ k*s^2*M) :
    H*L < k^5*s^4*v^6*M := by
  by_cases h : 6*(k*v^2) ≤ B
  · have hK : 0 < k*v^2 := by positivity
    have hB : 3 ≤ B := by omega
    have he : 2*(B+k*v^2) ≤ s*B^3 := by
      calc
        _ ≤ B*3^2 := by omega
        _ ≤ B*B^2 := Nat.mul_le_mul_left B (Nat.pow_le_pow_left hB 2)
        _ = B^3 := by ring
        _ ≤ _ := Nat.le_mul_of_pos_left _ hs
    have hh : 2*(k*H*v^3) ≤ 3*(s*B^3) := by omega
    apply Nat.lt_of_mul_lt_mul_right (a := 9*k*v^3)
    calc
      _ = 9*(k*H*v^3)*L := by ring
      _ ≤ 9*(k*H*v^3)*(18*M*z^3) := Nat.mul_le_mul_left _ hz
      _ = 81*(2*(k*H*v^3))*(M*z^3) := by ring
      _ ≤ 81*(3*(s*B^3))*(M*z^3) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh)
      _ = 9*s*M*(3*(z*B))^3 := by ring
      _ < 9*s*M*(k^2*s*v^3)^3 :=
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (hfar h) (by decide)) (by positivity)
      _ = _ := by ring
  · have hm := near_limit hs hb (Nat.lt_of_not_ge h) ht
    have hmin : 216 ≤ k^2*s*v^3 := by
      rw [show 216*k^2*s*v^3 = 216*(k^2*s*v^3) by ring] at hm
      omega
    calc
      _ < (216*k^2*s*v^3)*L := Nat.mul_lt_mul_of_pos_right hm hl
      _ = 216*(k^2*s*v^3)*L := by ring
      _ ≤ ((k^2*s*v^3)*(k^2*s*v^3))*(k*s^2*M) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hmin) hw
      _ = _ := by ring


-- Comparing the small error D with 3z/K gives a second bound, useful when s dominates K.
lemma balance {z u T D : ℕ} (hu : k*s*v = 4*u)
    (hq : s*z*B^2+z = k*v^2*(u+z)*s*B+k*v^3*(u+z)^2)
    (hd : s*T+D = 3*v*z^2) :
    s*(12*z*B^2)+12*z =
      s*(12*(k*v^2)*(u+z)*B+4*(k*v^2)*T +
        3*(k*v^2)^2*(u+2*z))+4*(k*v^2)*D := by
  calc
    _ = 12*(s*z*B^2+z) := by ring
    _ = 12*(k*v^2)*(u+z)*B*s+4*(k*v^2)*(3*v*z^2) +
        3*k*v^3*(4*u)*(u+2*z) := by rw [hq]; ring
    _ = _ := by rw [← hd, ← hu]; ring

lemma exact_balance {z u T D : ℕ} (hK : 0 < K)
    (hu : K*s = 4*u*v) (hT : 4*z*B = K*(4*u+5*z)+T)
    (hd : s*T+D = 3*v*z^2) (he : K*D = 3*z)
    (hm : 12*z*B^2 =
      12*K*(u+z)*B+4*K*T+3*K^2*(u+2*z)) :
    3*v*T^2+2*K*v*z*T = 9*K*z := by
  have hB : 12*B*T = 13*K*T+9*K^2*z := by
    let C := 48*K*(u+z)*B+12*K^2*u+15*K^2*z+3*K*T
    suffices 12*B*T+C = (13*K*T+9*K^2*z)+C by
      exact Nat.add_right_cancel this
    calc
      _ = 12*B*T+48*K*(u+z)*B+3*K*(K*(4*u+5*z)+T) := by
        unfold C; ring
      _ = 12*B*(K*(4*u+5*z)+T) := by
        conv_lhs => rw [← hT]
        ring
      _ = 4*(12*z*B^2) := by rw [← hT]; ring
      _ = _ := by rw [hm]; unfold C; ring
  have haux : 4*u*v*T+3*z = 3*K*v*z^2 := by
    rw [← hu, ← he, mul_assoc K s T, ← Nat.mul_add, hd]
    ring
  apply Nat.eq_of_mul_eq_mul_left (n := K) hK
  let L := 13*K^2*v*z*T+9*K^3*v*z^2
  suffices K*(3*v*T^2+2*K*v*z*T)+L = K*(9*K*z)+L by
    exact Nat.add_right_cancel this
  calc
    _ = 3*K*v*T^2+15*K^2*v*z*T+3*K^2*(3*K*v*z^2) := by
      unfold L; ring
    _ = 3*K*v*T*(K*(4*u+5*z)+T)+9*K^2*z := by
      rw [← haux]; ring
    _ = K*v*z*(12*B*T)+9*K^2*z := by rw [← hT]; ring
    _ = _ := by rw [hB]; unfold L; ring

lemma exact_small {z T : ℕ} (_hK : 0 < K) (hv : 0 < v) (_hz : 0 < z) (hT : 0 < T)
    (he : 3*v*T^2+2*K*v*z*T = 9*K*z) : K*z ≤ 48 := by
  have hpos : 0 < 3*v*T^2 := by positivity
  have ht : v*T ≤ 4 := by
    have hlt : 2*(v*T) < 9 := by
      apply Nat.lt_of_mul_lt_mul_right (a := K*z)
      rw [show 2*(v*T)*(K*z) = 2*K*v*z*T by ring,
          show 9*(K*z) = 9*K*z by ring]
      omega
    omega
  have h1 := (Nat.le_mul_of_pos_left T hv).trans ht
  have h2 := Nat.mul_le_mul ht h1
  rw [show v*T*T = v*T^2 by ring] at h2
  have h3 : 2*K*v*z*T ≤ 8*(K*z) := by
    rw [show 2*K*v*z*T = 2*(v*T)*(K*z) by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [show 9*K*z = 9*(K*z) by ring, show 3*v*T^2 = 3*(v*T^2) by ring] at he
  omega

lemma nonzero_gap {m n D z : ℕ} (_hk : 0 < k) (hv : 0 < v) (hz : 0 < z) (hs : 0 < s)
    (he : s*m+12*z = s*n+4*(k*v^2)*D)
    (hne : m ≠ n) (hd : k*s*D < 18*z^3) :
    s^2 ≤ 144*v^2*z^3 := by
  rcases lt_or_gt_of_ne hne with h | h
  · have h₁ := Nat.mul_le_mul_left s (show m+1 ≤ n from h)
    rw [Nat.mul_add, mul_one] at h₁
    have h₂ : s ≤ 12*z := by omega
    calc
      _ ≤ (12*z)^2 := Nat.pow_le_pow_left h₂ _
      _ = 144*z^2 := by ring
      _ ≤ 144*z^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hz (by decide))
      _ ≤ 144*v^2*z^3 :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity))
  · have h₁ := Nat.mul_le_mul_left s (show n+1 ≤ m from h)
    rw [Nat.mul_add, mul_one] at h₁
    have h₂ : s < 4*(k*v^2)*D := by omega
    apply Nat.le_of_lt
    calc
      _ = s*s := by ring
      _ < s*(4*(k*v^2)*D) := Nat.mul_lt_mul_of_pos_left h₂ hs
      _ = 4*v^2*(k*s*D) := by ring
      _ < 4*v^2*(18*z^3) := Nat.mul_lt_mul_of_pos_left hd (by positivity)
      _ = 72*v^2*z^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 72 ≤ 144))


lemma secondary {u z T D : ℕ} (hv : 0 < v) (hk : 0 < k) (hs : 0 < s)
    (hu : k*s*v = 4*u) (hz : 0 < z) (ht : 0 < T)
    (hq : s*z*B^2+z = k*v^2*(u+z)*s*B+k*v^3*(u+z)^2)
    (hT : 4*z*B = k*v^2*(4*u+5*z)+T)
    (hd : s*T+D = 3*v*z^2) (hds : k*s*D < 18*z^3)
    (hsz : s < 3*v*z^2) (hH : 2^61 ≤ H) (hh : H < k^4*s^3*v^6) :
    s^2 ≤ 144*v^2*z^3 := by
  have eq := balance hu hq hd
  apply nonzero_gap hk hv hz hs eq _ hds
  intro hm
  rw [hm] at eq
  have he : k*v^2*D = 3*z := by
    rw [show 4*(k*v^2)*D = 4*(k*v^2*D) by ring] at eq
    omega
  have hK : 0 < k*v^2 := by positivity
  have heq := exact_balance hK (by rw [← hu]; ring : k*v^2*s = 4*u*v) hT hd he hm
  have hsmall := exact_small hK hv hz ht heq
  have h₁ : k^2*s*v^3 ≤ 6912 := by
    calc
      _ = k^2*v^3*s := by ring
      _ ≤ k^2*v^3*(3*v*z^2) := Nat.mul_le_mul_left _ hsz.le
      _ = 3*(k*v^2*z)^2 := by ring
      _ ≤ 3*48^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsmall 2)
      _ = _ := by decide
  have h₂ : k^4*s^3*v^6 ≤ 6912^3 := by
    calc
      _ ≤ k^4*s^3*v^6*(k^2*v^3) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = (k^2*s*v^3)^3 := by ring
      _ ≤ _ := Nat.pow_le_pow_left h₁ 3
  omega


-- A second form of the same curve, quadratic in the height.
lemma reciprocal (hf : A*B+1 = H*v) (hr : k*v^2*A = s*B^2+1)
    (hg : k*A^3 = s*H^2+d^2) {M : ℕ} (hm : M+2*(k*v^2) = B) :
    M*H^2+3*k*v*H = B^3*d^2+k := by
  have ht := dual hf hr
  let c := (s*B^3+3*(k*v^2))*H^2
  suffices M*H^2+3*k*v*H+c = B^3*d^2+k+c by
    exact Nat.add_right_cancel this
  calc
    _ = (s*B^3+(M+2*(k*v^2))+k*v^2)*H^2+3*k*(H*v) := by
      unfold c; ring
    _ = k*(H*v)^3+3*k*(H*v) := by rw [hm, ht]; ring
    _ = k*A^3*B^3+3*k*(H*v)^2+k := by rw [← hf]; ring
    _ = _ := by rw [hg]; unfold c; ring

lemma pell {M : ℕ} (hm : M+2*(k*v^2) = B)
    (hq : M*H^2+3*k*v*H = B^3*d^2+k) :
    (2*M*H+3*k*v)^2 =
      B*M*(2*B*d)^2+k*(4*B+k*v^2) := by
  calc
    _ = 4*M*(M*H^2+3*k*v*H)+9*k^2*v^2 := by ring
    _ = B*M*(2*B*d)^2+k*(4*(M+2*(k*v^2))+k*v^2) := by
      rw [hq]; ring
    _ = _ := by rw [hm]

lemma nonsquare (hk : 0 < k) (hs : 0 < s) (hv : 0 < v)
    (hf : A*B+1 = H*v) (hb : 2*(k*v^2) < B)
    (hr : k*v^2*A = s*B^2+1) (hg : k*A^3 = s*H^2+d^2) :
    ∀ r : ℕ, B*(B-2*(k*v^2)) ≠ r^2 := by
  intro r h
  let M := B-2*(k*v^2)
  have hm : M+2*(k*v^2) = B := Nat.sub_add_cancel hb.le
  have hM : 0 < M := Nat.sub_pos_of_lt hb
  have he := pell hm (reciprocal hf hr hg hm)
  change B*M = r^2 at h
  rw [h, ← mul_pow] at he
  have hA : 4*(k*v) < A := by
    have hw : v ≤ v^2 := Nat.le_self_pow (by decide) _
    have h₁ := Nat.mul_le_mul_left k hw
    have h₂ := Nat.le_mul_of_pos_left B hs
    have h₃ := large_A hr hb.le
    omega
  have hH : 4*k*B < H := by
    apply Nat.lt_of_mul_lt_mul_right (a := v)
    rw [← hf, show 4*k*B*v = 4*(k*v)*B by ring]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right B hA.le)
  have hsmall : k*(4*B+k*v^2) < 2*M*H+3*k*v := by
    calc
      _ ≤ k*(8*B) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*(4*k*B) := by ring
      _ < 2*H := Nat.mul_lt_mul_of_pos_left hH (by decide)
      _ ≤ _ := by have h₁ := Nat.le_mul_of_pos_left H hM
                  rw [mul_assoc 2 M H]; omega
  have hl : r*(2*B*d) < 2*M*H+3*k*v := by
    apply (Nat.pow_lt_pow_iff_left (n := 2) (by decide)).mp
    rw [he]
    exact Nat.lt_add_of_pos_right (by positivity)
  have hd := Nat.le_mul_of_pos_right (2*M*H+3*k*v+r*(2*B*d))
    (show 0 < 2*M*H+3*k*v-r*(2*B*d) by omega)
  rw [← Nat.sq_sub_sq, he, Nat.add_sub_cancel_left] at hd
  omega

lemma both_bounds {u z : ℕ} (hv : 0 < v) (hk : 0 < k) (hs : 0 < s)
    (hH : 2^61 ≤ H) (hu : k*s*v = 4*u) (hz : 0 < z)
    (hb : 2*(k*v^2) < B)
    (ht : s*B^3+B+k*v^2 = k*H*v^3)
    (hn : 3*(k*v^2) ≤ B → z*B < k^2*s*v^3)
    (hq : s*z*B^2+z = k*v^2*(u+z)*s*B+k*v^3*(u+z)^2) :
    H < k^4*s^3*v^6 ∧ H < 8*k^5*s^2*v^8 ∧
    k*H^5 < 512*(k^2*s*v^3)^12 ∧
    k*s < 18*z^3 ∧ s^2 ≤ 144*v^2*z^3 ∧
    (6*(k*v^2) ≤ B → 3*(z*B) < k^2*s*v^3) := by
  obtain ⟨hks, hsz, hlow, hhi, T, D, ht0, hd0, hT, hd, hds⟩ :=
    z_bounds hu hk hv hs hz hq
  have hf : 6*(k*v^2) ≤ B → 3*(z*B) < k^2*s*v^3 :=
    fun h => far_limit hu h (hn (by omega)) hhi
  have hbound {L M : ℕ} := height_bound (L := L) (M := M) hv hk hs (by omega : 46656 ≤ H) hb ht hf
  have h₁ : H < k^4*s^3*v^6 := by
    apply Nat.lt_of_mul_lt_mul_right (a := k*s)
    have he : k*s ≤ k*s^2*1 := by
      rw [mul_one]; exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
    calc
      _ < k^5*s^4*v^6*1 :=
        hbound (by decide) (by rw [mul_one]; exact hks.le) (by positivity) he
      _ = _ := by ring
  have hss := secondary hv hk hs hu hz ht0 hq hT hd hds hsz hH h₁
  have h₂ : H < 8*k^5*s^2*v^8 := by
    apply Nat.lt_of_mul_lt_mul_right (a := s^2)
    have he : s^2 ≤ k*s^2*(8*v^2) := le_trans (Nat.le_mul_of_pos_left _ hk)
      (Nat.le_mul_of_pos_right _ (by positivity))
    calc
      _ < k^5*s^4*v^6*(8*v^2) :=
        hbound (by positivity) (by rw [show 18*(8*v^2) = 144*v^2 by ring]; exact hss)
          (by positivity) he
      _ = _ := by ring
  refine ⟨h₁, h₂, ?_, hks, hss, hf⟩
  have hh0 : 0 < H := by omega
  calc
    _ = k*(H^2*H^3) := by ring
    _ < k*((k^4*s^3*v^6)^2*(8*k^5*s^2*v^8)^3) :=
      Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h₂ (by decide)) (by positivity) |>.trans
          (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left h₁ (by decide)) (by positivity))) hk
    _ = _ := by ring


-- Splitting the two shifts gives two proper, coprime factors of A.
-- The quotients x and y have product ks/4 and recover H by a linear identity.
lemma split_shift {p u : ℕ} (hv : 0 < v) (hs : 0 < s) (hb : 0 < B) (hp0 : 0 < p)
    (hf : A*B+1 = H*v) (hr : k*v^2*A = s*B^2+1)
    (hu : k*s*v = 4*u)
    (ha : A = s*B+v*(d+2*p)) (hp : v*p*(p+d) = u*A) :
    ∃ g q x y : ℕ, 1 < g ∧ 1 < q ∧ 0 < x ∧ 0 < y ∧ Nat.Coprime g q ∧
      g*q = A ∧ g*x = p ∧ q*y = p+d ∧ 4*(x*y) = k*s ∧
      H = k*v*(g*q)+B*(g*x+q*y) := by
  have hA0 : 0 < A := by rw [ha]; positivity
  have hdiv : A ∣ p*(p+d) := by
    have hco := ((adjacent hf).of_dvd_left (dvd_mul_right A B)).of_dvd_right (dvd_mul_left v H)
    apply hco.dvd_of_dvd_mul_left
    rw [← mul_assoc, hp]
    exact dvd_mul_left A u
  obtain ⟨g,q,⟨x,hx⟩,⟨y,hy⟩,hA⟩ := Nat.dvd_mul.mp hdiv
  have hx0 : 0 < x := Nat.pos_of_mul_pos_left (hx ▸ hp0)
  have hy0 : 0 < y := Nat.pos_of_mul_pos_left (by rw [← hy]; omega : 0 < q*y)
  have hlt : p+d < A := by
    have := Nat.le_mul_of_pos_left (d+2*p) hv
    omega
  have hg : 1 < g := by
    by_contra! h
    have h₁ := Nat.mul_le_mul_right q h
    have h₂ := Nat.le_mul_of_pos_right q hy0
    omega
  have hq : 1 < q := by
    by_contra! h
    have h₁ := Nat.mul_le_mul_left g h
    have h₂ := Nat.le_mul_of_pos_right g hx0
    omega
  have hc : Nat.Coprime g q := by
    let r := Nat.gcd g q
    have hg' : r ∣ g := Nat.gcd_dvd_left _ _
    have hq' : r ∣ q := Nat.gcd_dvd_right _ _
    have hrA : r ∣ A := by rw [← hA]; exact dvd_mul_of_dvd_left hg' _
    have hrp : r ∣ p := by rw [hx]; exact dvd_mul_of_dvd_left hg' _
    have hry : r ∣ p+d := by rw [hy]; exact dvd_mul_of_dvd_left hq' _
    have hrb : r ∣ s*B := by
      rw [show d+2*p = p+(p+d) by omega] at ha
      exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right (Nat.dvd_add hrp hry) v)).mpr
        (ha ▸ hrA)
    have hc' := ((adjacent hr.symm).symm.of_dvd_left
      (dvd_mul_of_dvd_right hrA _)).of_dvd_right
      (show r ∣ s*B^2 by rw [sq, ← mul_assoc]; exact dvd_mul_of_dvd_left hrb _)
    exact show r = 1 from (Nat.gcd_self r).symm.trans hc'.gcd_eq_one
  refine ⟨g,q,x,y,hg,hq,hx0,hy0,hc,hA,hx.symm,hy.symm,?_,?_⟩
  · apply Nat.eq_of_mul_eq_mul_right hA0
    apply Nat.eq_of_mul_eq_mul_right hv
    calc
      _ = 4*(v*(g*x)*(q*y)) := by rw [← hA]; ring
      _ = 4*(u*A) := by rw [← hx, ← hy, hp]
      _ = _ := by rw [mul_right_comm (k*s) A v, hu]; ring
  · apply Nat.eq_of_mul_eq_mul_right hv
    rw [← hf, ← hx, ← hy, hA]
    calc
      _ = (s*B^2+1)+v*B*(p+(p+d)) := by rw [ha]; ring
      _ = _ := by rw [← hr]; ring

-- A lower bound on both coprime factors. If l = g - v y, then
-- s divides 4 y l, and 4 v y l is at most g².
lemma factor_weight {g q x y : ℕ}
    (_hv : 0 < v) (hs : 0 < s) (hb : 0 < B)
    (_hq : 0 < q) (hy : 0 < y)
    (he : g*q = s*B+v*(g*x+q*y))
    (hk : 4*(x*y) = k*s) (hc : Nat.Coprime s q) :
    v < g ∧ v*s ≤ g^2 ∧ x^2 ∣ k*(x*(g-v*y)) := by
  have he' : g*q = s*B+v*g*x+v*y*q := by rw [he]; ring
  have hg' : v*y < g := by
    apply Nat.lt_of_mul_lt_mul_right (a := q)
    have : 0 < s*B := by positivity
    omega
  let l := g-v*y
  have hl : 0 < l := Nat.sub_pos_of_lt hg'
  have hsum : l+v*y = g := Nat.sub_add_cancel hg'.le
  have eq : l*q = s*B+v*g*x := by
    apply Nat.add_right_cancel (m := v*y*q)
    rw [← Nat.add_mul, hsum, he']
  have hdiv : s ∣ 4*y*l := by
    apply hc.dvd_of_dvd_mul_right
    refine ⟨4*y*B+k*v*g, ?_⟩
    calc
      _ = 4*y*(l*q) := by ring
      _ = s*(4*y*B)+(4*(x*y))*v*g := by rw [eq]; ring
      _ = _ := by rw [hk]; ring
  refine ⟨lt_of_le_of_lt (Nat.le_mul_of_pos_right v hy) hg',?_,?_⟩
  · calc
      _ ≤ v*(4*y*l) := Nat.mul_le_mul_left _ (Nat.le_of_dvd (by positivity) hdiv)
      _ = 4*l*(v*y) := by ring
      _ ≤ (l+v*y)^2 := by
        have hint : (4 : ℤ)*l*↑(v*y) ≤ ((l : ℤ)+↑(v*y))^2 := by
          nlinarith only [sq_nonneg ((l : ℤ)-↑(v*y))]
        exact_mod_cast hint
      _ = _ := by rw [hsum]
  · obtain ⟨r,hr⟩ := hdiv
    refine ⟨r,?_⟩
    apply Nat.eq_of_mul_eq_mul_left hs
    change s*(k*(x*l)) = _
    calc
      _ = k*s*x*l := by ring
      _ = x^2*(4*y*l) := by rw [← hk]; ring
      _ = _ := by rw [hr]; ring

lemma weighted_pair {g q x y z u : ℕ}
    (hv : 0 < v) (hs : 0 < s) (hb : 0 < B)
    (hg : 0 < g) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y)
    (hu : k*s*v = 4*u)
    (he : g*q = s*B+v*(g*x+q*y))
    (hk : 4*(x*y) = k*s) (hp : g*x = u+z)
    (hr : k*v^2*(g*q) = s*B^2+1) :
    v < g ∧ v < q ∧ v*s ≤ g^2 ∧ v*s ≤ q^2 ∧ x^2 ∣ k*z := by
  have hc := (adjacent hr.symm).of_dvd_left (dvd_mul_right s (B^2))
  have hco := hc.of_dvd_right (dvd_mul_left (g*q) _)
  obtain ⟨hg',hg'',ht⟩ := factor_weight hv hs hb hq hy he hk
    (hco.of_dvd_right (dvd_mul_left q g))
  have he' : q*g = s*B+v*(q*y+g*x) := by rw [mul_comm q g,add_comm (q*y),he]
  obtain ⟨hq',hq'',_⟩ := factor_weight hv hs hb hg hx he' (by rw [mul_comm y x,hk])
    (hco.of_dvd_right (dvd_mul_right g q))
  have h1 : x*(v*y) = u := by
    apply Nat.eq_of_mul_eq_mul_left (n := 4) (by decide)
    rw [show 4*(x*(v*y)) = 4*(x*y)*v by ring,hk,hu]
  rw [Nat.mul_sub, h1, Nat.mul_comm x g, hp, Nat.add_sub_cancel_left] at ht
  exact ⟨hg',hq',hg'',hq'',ht⟩

-- A row and one divisor B uniquely specify all the coefficients.
lemma recover (hv : 0 < v) (hf : A*B+1 = H*v)
    (hb : 2*(k*v^2) < B) (hr : k*v^2*A = s*B^2+1) :
    B ∣ H*v-1 ∧ (H*v-1) / B = A ∧
    ((A : ZMod B)⁻¹).val = k*v^2 ∧
    k*v^2 / v^2 = k ∧ (k*v^2*A-1) / B^2 = s := by
  have hb0 : 0 < B := by omega
  have h : (A : ZMod B)*(↑(k*v^2) : ZMod B) = 1 := by
    rw [← Nat.cast_mul, Nat.mul_comm A, hr]
    simp
  have hu : IsUnit (A : ZMod B) := ⟨Units.mkOfMulEqOne _ _ h, rfl⟩
  have hi : (A : ZMod B)⁻¹ = ↑(k*v^2) := by
    calc
      _ = (A : ZMod B)⁻¹*((A : ZMod B)*↑(k*v^2)) := by rw [h, mul_one]
      _ = _ := by rw [← mul_assoc, mul_comm _ (A : ZMod B), ZMod.mul_inv_of_unit _ hu, one_mul]
  rw [hi, ZMod.val_natCast_of_lt (by omega : k*v^2 < B),
    ← hf, Nat.add_sub_cancel, hr, Nat.add_sub_cancel]
  exact ⟨dvd_mul_left _ _, Nat.mul_div_cancel _ hb0, rfl,
    Nat.mul_div_cancel _ (by positivity), Nat.mul_div_cancel _ (by positivity)⟩

-- Both factors of the adjacent odd integer 2Hv - 1 must also be large.
lemma outer_pair {g q x y : ℕ} (hv : 0 < v) (hk : 0 < k) (hs : 0 < s)
    (hg : v < g) (hq : v < q) (hxy : 4*(x*y) = k*s)
    (hH : H = k*v*(g*q)+B*(g*x+q*y))
    (hr : k*v^2*(g*q) = s*B^2+1) :
    ∃ X Y R T : ℕ, X*Y = s ∧ Nat.Coprime R T ∧
      B*X+v^2 < R ∧ B*Y+v^2 < T ∧ R*T+1 = 2*(H*v) := by
  have hprod : 2*x*(2*y) = k*s := by rw [← hxy]; ring
  obtain ⟨a,X,⟨b,hk'⟩,⟨Y,hs'⟩,ha⟩ :=
    Nat.dvd_mul.mp (show 2*x ∣ k*s from ⟨2*y,hprod.symm⟩)
  have hx : 0 < 2*x := Nat.pos_of_mul_pos_right (hprod.symm ▸ mul_pos hk hs)
  have hby : b*Y = 2*y := by
    apply Nat.eq_of_mul_eq_mul_left hx
    rw [hprod, hk', hs', ← ha]
    ring
  have ha0 : 0 < a := Nat.pos_of_mul_pos_right (hk' ▸ hk)
  have hb0 : 0 < b := Nat.pos_of_mul_pos_left (hk' ▸ hk)
  let R := b*v*q+B*X
  let T := a*v*g+B*Y
  have he : B*X*T+1 = v*a*g*R := by
    calc
      _ = B*X*(a*v*g)+(s*B^2+1) := by unfold T; rw [hs']; ring
      _ = _ := by unfold R; rw [← hr, hk']; ring
  have hco : Nat.Coprime R T :=
    ((adjacent he).symm.of_dvd_left (dvd_mul_left _ _)).of_dvd_right (dvd_mul_left _ _)
  have upper {i j : ℕ} (hi : 0 < i) (hj : v < j) : v^2 < i*v*j := by
    rw [sq]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hj hv)
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hi))
  refine ⟨X,Y,R,T,hs'.symm,hco,?_,?_,?_⟩
  · have := upper hb0 hq
    unfold R; omega
  · have := upper ha0 hg
    unfold T; omega
  · calc
      _ = k*v^2*(g*q)+v*B*(g*(a*X)+q*(b*Y)) +
          (s*B^2+1) := by unfold R T; rw [hk', hs']; ring
      _ = _ := by rw [← hr, ha, hby, hH]; ring

-- A third integral error. In the notation of z_bounds the tiny difference
-- 2 z T - 3 k v D is an integer. Keep the positive and negative parts
-- separate, so the near cancellations here use only natural numbers.
lemma next_balance {u z T D K : ℕ} (hu : k*s*v = 4*u)
    (hK : K = k*v^2)
    (hT : 4*z*B = K*(4*u+5*z)+T)
    (hd : s*T+D = 3*v*z^2)
    (he : s*(12*z*B^2)+12*z =
      s*(12*K*(u+z)*B+4*K*T+3*K^2*(u+2*z))+4*K*D) :
    K*s*(2*z*T)+48*z^2+3*s*T^2 =
      K*s*(3*k*v*D)+16*K*D*z := by
  let L := 12*z*B^2
  let R := 12*K*(u+z)*B+4*K*T+3*K^2*(u+2*z)
  have h0 : 12*u*T+3*k*v*D = 9*K*z^2 := by
    calc
      _ = 3*(4*u)*T+3*k*v*D := by ring
      _ = 3*k*v*(s*T+D) := by rw [← hu]; ring
      _ = _ := by rw [hd,hK]; ring
  have h1 : 4*z*L+K*(3*k*v*D) =
      4*z*R+3*T^2+K*(2*z*T) := by
    have hl : 4*z*L = 3*(4*z*B)^2 := by unfold L; ring
    have hr : 4*z*R = 12*K*(u+z)*(4*z*B) +
        4*z*(4*K*T+3*K^2*(u+2*z)) := by unfold R; ring
    rw [hl,hr,hT]
    apply Nat.add_left_cancel (n := K*(12*u*T))
    calc
      _ = 3*(K*(4*u+5*z)+T)^2+K*(12*u*T+3*k*v*D) := by ring
      _ = _ := by rw [h0]; ring
  change s*L+12*z = s*R+4*K*D at he
  apply Nat.add_left_cancel (n := 4*z*s*R)
  calc
    _ = s*(4*z*R+3*T^2+K*(2*z*T))+48*z^2 := by ring
    _ = 4*z*(s*L+12*z)+s*K*(3*k*v*D) := by rw [← h1]; ring
    _ = _ := by rw [he]; ring

lemma large_Kz {K z : ℕ} (hK : K = k*v^2)
    (hh : 2^61 ≤ H) (hH : H < 8*k^5*s^2*v^8)
    (hs : s < 3*v*z^2) (hz : 0 < z) : 2000 < K*z := by
  by_contra! small
  have h : H < 2^61 := by
    calc
      H < 8*k^5*s^2*v^8 := hH
      _ ≤ 8*k^5*(3*v*z^2)^2*v^8 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs.le 2))
      _ = 72*K^5*z^4 := by rw [hK]; ring
      _ ≤ 72*K^5*z^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hz (by decide))
      _ = 72*(K*z)^5 := by ring
      _ ≤ 72*2000^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small 5)
      _ < _ := by decide
  omega

lemma next_nonzero {K z T D : ℕ}
    (hv : 0 < v) (hz : 0 < z) (hD : 0 < D) (hT : 0 < T) (hK : K = k*v^2)
    (hl : 2000 < K*z) (hd : s*T+D = 3*v*z^2)
    (he : K*s*(2*z*T)+48*z^2+3*s*T^2 =
      K*s*(3*k*v*D)+16*K*D*z) :
    2*z*T ≠ 3*k*v*D := by
  intro heq
  rw [heq, add_assoc] at he
  have h1 := Nat.add_left_cancel he
  have h2 : 3*K*D = 2*v*z*T := by
    calc
      _ = v*(3*k*v*D) := by rw [hK]; ring
      _ = _ := by rw [← heq]; ring
  have h3 : 5*(v*T)*z^2+9*D*T = 144*z^2 := by
    apply Nat.add_right_cancel (m := 9*s*T^2)
    calc
      _ = 5*(v*T)*z^2+9*(s*T+D)*T := by ring
      _ = 16*(2*v*z*T)*z := by rw [hd]; ring
      _ = 3*(16*K*D*z) := by rw [← h2]; ring
      _ = _ := by rw [← h1]; ring
  have ht : v*T ≤ 28 := by
    have lt : 5*(v*T) < 144 := by
      apply Nat.lt_of_mul_lt_mul_right (a := z^2)
      rw [← h3]; exact Nat.lt_add_of_pos_right (by positivity)
    omega
  have h4 : 4*(K*z) ≤ 6*(v*T)*T := by
    apply Nat.le_of_mul_le_mul_right _ hz
    calc
      _ = K*(4*z^2) := by ring
      _ ≤ K*(9*D*T) := Nat.mul_le_mul_left _ (by
        have := Nat.mul_le_mul_right (z^2) (Nat.mul_le_mul_left 5 ht)
        omega)
      _ = 3*(3*K*D)*T := by ring
      _ = _ := by rw [h2]; ring
  have ht' : T ≤ 28 := le_trans (Nat.le_mul_of_pos_left _ hv) ht
  have h5 := Nat.mul_le_mul (Nat.mul_le_mul_left 6 ht) ht'
  omega

lemma third_bound {K z T D : ℕ} (hv : 0 < v) (_hs : 0 < s)
    (hK : K = k*v^2) (hsz : s < 3*v*z^2)
    (hd : s*T+D = 3*v*z^2) (hds : k*s*D < 18*z^3)
    (he : K*s*(2*z*T)+48*z^2+3*s*T^2 =
      K*s*(3*k*v*D)+16*K*D*z)
    (hne : 2*z*T ≠ 3*k*v*D) :
    k*s^2 ≤ 288*z^4 := by
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < v^2)
  rw [show k*s^2*v^2 = K*s*s by rw [hK]; ring]
  rcases lt_or_gt_of_ne hne with h | h
  · have h0 := Nat.mul_le_mul_left (K*s) (show 2*z*T+1 ≤ 3*k*v*D from h)
    rw [Nat.left_distrib, mul_one] at h0
    have h1 : K*s ≤ 48*z^2+3*s*T^2 := by omega
    have h2 : s*z^2 ≤ 3*z^4*v^2 := by
      calc
        _ ≤ (3*v*z^2)*z^2 := Nat.mul_le_mul_right _ hsz.le
        _ = 3*z^4*v := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
    have h3 : (s*T)^2 ≤ 9*z^4*v^2 := by
      rw [show 9*z^4*v^2 = (3*v*z^2)^2 by ring]
      exact Nat.pow_le_pow_left (by omega) _
    calc
      _ ≤ (48*z^2+3*s*T^2)*s := Nat.mul_le_mul_right _ h1
      _ = 48*(s*z^2)+3*(s*T)^2 := by ring
      _ ≤ 48*(3*z^4*v^2)+3*(9*z^4*v^2) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h2) (Nat.mul_le_mul_left _ h3)
      _ ≤ _ := by
        rw [show 48*(3*z^4*v^2)+3*(9*z^4*v^2) =
          171*z^4*v^2 by ring]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  · have h0 := Nat.mul_le_mul_left (K*s) (show 3*k*v*D+1 ≤ 2*z*T from h)
    rw [Nat.left_distrib, mul_one] at h0
    have h1 : K*s ≤ 16*K*D*z := by omega
    calc
      _ ≤ 16*K*D*z*s := Nat.mul_le_mul_right _ h1
      _ = k*s*D*(16*z*v^2) := by rw [hK]; ring
      _ ≤ 18*z^3*(16*z*v^2) := Nat.mul_le_mul_right _ hds.le
      _ = _ := by ring

-- Combine the two height bounds to eliminate the relative size of k, s and v.
lemma balanced_height {z : ℕ} (hv : 0 < v) (hk : 0 < k) (hs : 0 < s)
    (hz : 0 < z) (hh : 2^61 ≤ H) (hb : 2*(k*v^2) < B)
    (ht : s*B^3+B+k*v^2 = k*H*v^3)
    (hf : 6*(k*v^2) ≤ B → 3*(z*B) < k^2*s*v^3)
    (hH : H < 8*k^5*s^2*v^8)
    (h3 : k*s^2 ≤ 288*z^4) :
    H^4 < 256*k^17*s^10*v^24 ∧
    H^7 < 131072*(k^2*s*v^3)^16 := by
  let L := min (k*s^2) (18*z^3)
  have hl : 0 < L := lt_min (by positivity) (by positivity)
  have h4 : (k*s^2)^3 ≤ 256*L^4 := by
    unfold L
    rcases le_total (k*s^2) (18*z^3) with h | h
    · rw [min_eq_left h]
      exact le_trans (Nat.pow_le_pow_right (by positivity) (by decide : 3 ≤ 4))
        (Nat.le_mul_of_pos_left _ (by decide))
    · rw [min_eq_right h]
      calc
        _ ≤ (288*z^4)^3 := Nat.pow_le_pow_left h3 _
        _ = 23887872*z^12 := by ring
        _ ≤ 26873856*z^12 := Nat.mul_le_mul_right _ (by decide)
        _ = _ := by ring
  have hbound : H*L < k^5*s^4*v^6 := by
    have h := height_bound (L := L) (M := 1) hv hk hs (by omega) hb ht hf
      (by decide) (by rw [mul_one]; exact min_le_right _ _) hl
        (by rw [mul_one]; exact min_le_left _ _)
    rwa [mul_one] at h
  have ht4 : H^4 < 256*k^17*s^10*v^24 := by
    apply Nat.lt_of_mul_lt_mul_right (a := (k*s^2)^3)
    calc
      _ ≤ H^4*(256*L^4) := Nat.mul_le_mul_left _ h4
      _ = 256*(H*L)^4 := by ring
      _ < 256*(k^5*s^4*v^6)^4 :=
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hbound (by decide)) (by decide)
      _ = _ := by ring
  refine ⟨ht4, ?_⟩
  have h0 : 0 < H := by omega
  calc
    _ = H^4*H^3 := by ring
    _ < (256*k^17*s^10*v^24)*H^3 :=
      Nat.mul_lt_mul_of_pos_right ht4 (by positivity)
    _ ≤ (256*k^17*s^10*v^24)*(8*k^5*s^2*v^8)^3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hH.le _)
    _ = _ := by ring

-- An integral linear combination of three errors. When vT is large the
-- right side in the identity below is strictly positive. Divisibility by v
-- gives a second unit of precision unless the first error m is already large.
set_option maxHeartbeats 1500000 in
lemma fourth_relation {K v z T D m : ℕ}
    (hA : 4*v*m*z+3*K^2*D = 3*v*T^2+2*K*v*z*T)
    (hB : 4*K*D*T+m*D = 12*z*T+3*m*v*z^2) :
    let r := v*T
    let U := K*(32*v*T^2)+243*m
    let W := K*(36*v*m*z+144*T)+2*m*r
    let M := 9*K*(4*K*v*z+6*r+27)+16*m*v
    M*U+(34992*K^2*T+28*K*r^2*m+32*r*m^2*v) =
      M*W+((10332*r+59049)*K*m+3888*m^2*v) := by
  dsimp only
  zify at hA hB ⊢
  linear_combination 144*(K : ℤ)*v *
    (3*(K : ℤ)^2*hB-(4*(K : ℤ)*T+m)*hA)

lemma fourth_unit {K v z T D m : ℕ} (hK : 0 < K) (_hv : 0 < v) (hT : 0 < T)
    (ht : 400 ≤ v*T) (hd : v ∣ K)
    (hA : 4*v*m*z+3*K^2*D = 3*v*T^2+2*K*v*z*T)
    (hB : 4*K*D*T+m*D = 12*z*T+3*m*v*z^2) :
    ∃ j : ℕ, 0 < j ∧ v ≤ j+243*m ∧
      36*K^2*v*z*j ≤
      34992*K^2*T+28*K*(v*T)^2*m+32*(v*T)*m^2*v := by
  let r := v*T
  let U := K*(32*v*T^2)+243*m
  let W := K*(36*v*m*z+144*T)+2*m*r
  let M := 9*K*(4*K*v*z+6*r+27)+16*m*v
  let P := 34992*K^2*T+28*K*r^2*m+32*r*m^2*v
  let Q := (10332*r+59049)*K*m+3888*m^2*v
  have he : M*U+P = M*W+Q := fourth_relation hA hB
  have hr : 10332*r+59049 ≤ 28*r^2 := by
    change 400 ≤ r at ht
    nlinarith [Nat.mul_le_mul_right r ht]
  have hq : Q < P := by
    have h1 := Nat.mul_le_mul_right m (Nat.mul_le_mul_right K hr)
    rw [show 28*r^2*K*m = 28*K*r^2*m by ring] at h1
    have h2 := Nat.mul_le_mul_right v (Nat.mul_le_mul_right (m^2)
      (show 3888 ≤ 32*r by unfold r; omega))
    have h3 : 0 < 34992*K^2*T := by positivity
    unfold P Q
    omega
  have hlt : U < W := by
    apply Nat.lt_of_mul_lt_mul_left (a := M)
    omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hlt.le
  have hj0 : 0 < j := by omega
  refine ⟨j,hj0,?_,?_⟩
  · have hw : v ∣ W := by
      unfold W r
      exact Nat.dvd_add (dvd_mul_of_dvd_left hd _)
        (dvd_mul_of_dvd_right (dvd_mul_right v T) _)
    have hdiv : v ∣ j+243*m := by
      rw [hj, show U+j = K*(32*v*T^2)+(j+243*m) by unfold U; ring] at hw
      exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hd _)).mpr hw
    exact Nat.le_of_dvd (by positivity) hdiv
  · have hμ : 36*K^2*v*z ≤ M := by
      rw [show M = 36*K^2*v*z+(9*K*(6*r+27)+16*m*v) by unfold M; ring]
      exact Nat.le_add_right _ _
    apply le_trans (Nat.mul_le_mul_right j hμ)
    change M*j ≤ P
    rw [hj, Nat.left_distrib M U j] at he
    omega

lemma positive_m {K z D : ℕ} (hs : 0 < s)
    (hwide : 32768*z < s) (hne : K*D ≠ 3*z)
    (hdiv : ∃ a b, s*a+12*z = s*b+4*K*D) :
    ∃ m : ℕ, 0 < m ∧ s*m+12*z = 4*K*D := by
  obtain ⟨a,b,he⟩ := hdiv
  have h : b < a := by
    rcases lt_trichotomy b a with h | h | h
    · exact h
    · rw [h] at he
      rw [mul_assoc 4 K D] at he
      omega
    · have hh := Nat.mul_le_mul_left s (show a+1 ≤ b from h)
      rw [Nat.left_distrib, mul_one] at hh
      omega
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le h.le
  rw [hm, Nat.left_distrib] at he
  exact ⟨m, by omega, by omega⟩

lemma fourth_inputs {K v z T D m : ℕ} (hK : K = k*v^2)
    (hd : s*T+D = 3*v*z^2) (hm : s*m+12*z = 4*K*D)
    (he : K*s*(2*z*T)+48*z^2+3*s*T^2 =
      K*s*(3*k*v*D)+16*K*D*z) (hs : 0 < s) :
    4*v*m*z+3*K^2*D = 3*v*T^2+2*K*v*z*T ∧
    4*K*D*T+m*D = 12*z*T+3*m*v*z^2 := by
  constructor
  · apply Nat.eq_of_mul_eq_mul_left hs
    apply Nat.add_left_cancel (n := v*(48*z^2))
    calc
      _ = v*((s*m+12*z)*(4*z)+K*s*(3*k*v*D)) := by rw [hK]; ring
      _ = v*(K*s*(3*k*v*D)+16*K*D*z) := by rw [hm]; ring
      _ = _ := by rw [← he]; ring
  · calc
      _ = 12*z*T+m*(s*T+D) := by rw [← hm]; ring
      _ = _ := by rw [hd]; ring

lemma fourth_absorb {K v z T m j : ℕ} (hK : 0 < K) (_hv : 0 < v) (_hz : 0 < z)
    (hj : 0 < j) (ht : 1944*T ≤ v*z) (hm : m ≤ K*T)
    (he : 36*K^2*v*z*j ≤
      34992*K^2*T+28*K*(v*T)^2*m+32*(v*T)*m^2*v) :
    K*v*z*j ≤ 4*(v*T)^2*m := by
  have h₁ : 34992*K^2*T ≤ 18*K^2*v*z*j := by
    calc
      _ = 18*K^2*(1944*T) := by ring
      _ ≤ 18*K^2*(v*z) := Nat.mul_le_mul_left _ ht
      _ ≤ 18*K^2*(v*z)*j := Nat.le_mul_of_pos_right _ hj
      _ = _ := by ring
  have h₂ : 32*(v*T)*m^2*v ≤ 32*K*(v*T)^2*m := by
    calc
      _ = 32*(v*T)*m*v*m := by ring
      _ ≤ 32*(v*T)*m*v*(K*T) := Nat.mul_le_mul_left _ hm
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ hK
  linarith only [he,h₁,h₂,Nat.zero_le (K*(v*T)^2*m)]

lemma fourth_weight {K z T m j : ℕ} (hv : 0 < v) (hz : 0 < z) (hj : 0 < j)
    (hK : K = k*v^2) (hs : s^2 ≤ 144*v^2*z^3)
    (ht : s*T ≤ 3*v*z^2) (hm : m*s^2 ≤ 72*v^2*z^3)
    (ha : K*v*z*j ≤ 4*(v*T)^2*m) (hd : v ≤ j+243*m) :
    k*s^6 ≤ 50096498540544*v^4*z^9 := by
  have hb : k*j*s^4 ≤ 2592*v^3*z^6 := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < v^3*z)
    calc
      _ = K*v*z*j*s^4 := by rw [hK]; ring
      _ ≤ 4*(v*T)^2*m*s^4 := Nat.mul_le_mul_right _ ha
      _ = 4*v^2*(s*T)^2*(m*s^2) := by ring
      _ ≤ 4*v^2*(3*v*z^2)^2*(72*v^2*z^3) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2)) hm
      _ = _ := by ring
  have hb' := le_trans (Nat.mul_le_mul_right (s^4) (Nat.le_mul_of_pos_right k hj)) hb
  apply Nat.le_of_mul_le_mul_right _ hv
  calc
    _ ≤ k*s^6*(j+243*m) := Nat.mul_le_mul_left _ hd
    _ = k*j*s^4*s^2+243*(k*s^4*(m*s^2)) := by ring
    _ ≤ 2592*v^3*z^6*(144*v^2*z^3) +
        243*(2592*v^3*z^6*(72*v^2*z^3)) :=
      Nat.add_le_add (Nat.mul_le_mul hb hs) (Nat.mul_le_mul_left _ (Nat.mul_le_mul hb' hm))
    _ = (2592*144+243*2592*72)*(v^5*z^9) := by ring
    _ ≤ 50096498540544*(v^5*z^9) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

lemma fourth_bound {K z T D : ℕ}
    (hv : 0 < v) (hk : 0 < k) (hs : 0 < s) (hz : 0 < z) (ht0 : 0 < T)
    (hK : K = k*v^2) (hd : s*T+D = 3*v*z^2)
    (hds : k*s*D < 18*z^3)
    (he : K*s*(2*z*T)+48*z^2+3*s*T^2 =
      K*s*(3*k*v*D)+16*K*D*z)
    (hss : s^2 ≤ 144*v^2*z^3) (h3 : k*s^2 ≤ 288*z^4)
    (hne : K*D ≠ 3*z) (hdiv : ∃ a b, s*a+12*z = s*b+4*K*D) :
    k*s^6 ≤ 50096498540544*v^4*z^9 := by
  by_cases hwide : s ≤ 32768*z
  · calc
      _ = k*s^2*s^2*s^2 := by ring
      _ ≤ 288*z^4*(32768*z)^2*(144*v^2*z^3) :=
        Nat.mul_le_mul (Nat.mul_le_mul h3 (Nat.pow_le_pow_left hwide _)) hss
      _ = 44530220924928*v^2*z^9 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide)
        (Nat.pow_le_pow_right hv (by decide)))
  have hvK : v ≤ K := by
    rw [hK]
    exact le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) _) (Nat.le_mul_of_pos_left _ hk)
  have ht : 2*v*z^2 ≤ s*T := by
    have hD : D ≤ z^2 := by
      apply Nat.le_of_mul_le_mul_left _ hs
      calc
        _ ≤ k*s*D := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hk)
        _ ≤ 18*z^3 := hds.le
        _ = 18*z*z^2 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    have hD' := hD.trans (Nat.le_mul_of_pos_left _ hv)
    rw [show 3*v*z^2 = 2*v*z^2+v*z^2 by ring] at hd
    omega
  have ht' : s*T ≤ 3*v*z^2 := by omega
  have ht400 : 400 ≤ v*T := by
    have hs' : s ≤ 72*(v*T)*z := by
      apply Nat.le_of_mul_le_mul_left _ hs
      calc
        _ = s^2 := (sq _).symm
        _ ≤ 144*v^2*z^3 := hss
        _ = 72*v*z*(2*v*z^2) := by ring
        _ ≤ 72*v*z*(s*T) := Nat.mul_le_mul_left _ ht
        _ = _ := by ring
    by_contra! h
    have hh := Nat.mul_le_mul_right z (Nat.mul_le_mul_left 72 h.le)
    omega
  obtain ⟨m,hm0,hm⟩ := positive_m hs (by omega) hne hdiv
  have hm' : m*s^2 ≤ 72*v^2*z^3 := by
    calc
      _ = s*m*s := by ring
      _ ≤ 4*K*D*s := Nat.mul_le_mul_right _ (by omega)
      _ = 4*v^2*(k*s*D) := by rw [hK]; ring
      _ ≤ 4*v^2*(18*z^3) := Nat.mul_le_mul_left _ hds.le
      _ = _ := by ring
  have hmK : m ≤ K*T := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < s^2)
    calc
      _ ≤ 72*v^2*z^3 := hm'
      _ = v*(2*v*z^2)*(36*z) := by ring
      _ ≤ K*(s*T)*s := Nat.mul_le_mul (Nat.mul_le_mul hvK ht) (by omega)
      _ = _ := by ring
  have htK : 1944*T ≤ v*z := by
    apply Nat.le_of_mul_le_mul_left _ hs
    calc
      _ = 1944*(s*T) := by ring
      _ ≤ 1944*(3*v*z^2) := Nat.mul_le_mul_left _ ht'
      _ = 5832*z*(v*z) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hk0 := lt_of_lt_of_le hv hvK
  obtain ⟨hA,hB⟩ := fourth_inputs hK hd hm he hs
  obtain ⟨j,hj,hjv,hu⟩ := fourth_unit hk0 hv ht0 ht400 ⟨k*v, by rw [hK]; ring⟩ hA hB
  exact fourth_weight hv hz hj hK hss ht' hm' (fourth_absorb hk0 hv hz hj htK hmK hu) hjv

-- A bound uniform in the relative sizes of the coefficients.
lemma fourth_height {z : ℕ} (hv : 0 < v) (hk : 0 < k) (hs : 0 < s)
    (hz : 0 < z) (hh : 2^61 ≤ H) (hb : 2*(k*v^2) < B)
    (ht : s*B^3+B+k*v^2 = k*H*v^3)
    (hf : 6*(k*v^2) ≤ B → 3*(z*B) < k^2*s*v^3)
    (ht4 : H^4 < 256*k^17*s^10*v^24)
    (h4 : k*s^6 ≤ 50096498540544*v^4*z^9) :
    H^3 < 2^33*k^14*s^6*v^22 ∧
    H^17 < 2^115*(k^2*s*v^3)^38 := by
  let L := min (k*s^2) (18*z^3)
  have hl : 0 < L := lt_min (by positivity) (by positivity)
  have hmin : k*s^6 ≤ 2^33*v^4*L^3 := by
    unfold L
    rcases le_total (k*s^2) (18*z^3) with h | h
    · rw [min_eq_left h]
      calc
        _ ≤ k^3*s^6 := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
        _ = (k*s^2)^3 := by ring
        _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
    · rw [min_eq_right h]
      exact le_trans h4 (by apply le_of_eq; ring)
  have hbound : H*L < k^5*s^4*v^6 := by
    have h := height_bound (L := L) (M := 1) hv hk hs (by omega) hb ht hf
      (by decide) (by rw [mul_one]; exact min_le_right _ _) hl
        (by rw [mul_one]; exact min_le_left _ _)
    rwa [mul_one] at h
  have ht3 : H^3 < 2^33*k^14*s^6*v^22 := by
    apply Nat.lt_of_mul_lt_mul_right (a := k*s^6)
    calc
      _ ≤ H^3*(2^33*v^4*L^3) := Nat.mul_le_mul_left _ hmin
      _ = 2^33*v^4*(H*L)^3 := by ring
      _ < 2^33*v^4*(k^5*s^4*v^6)^3 :=
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hbound (by decide)) (by positivity)
      _ = _ := by ring
  refine ⟨ht3,?_⟩
  have h0 : 0 < H := by omega
  calc
    _ = (H^4)^2*(H^3)^3 := by ring
    _ < (256*k^17*s^10*v^24)^2*(H^3)^3 :=
      Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left ht4 (by decide)) (by positivity)
    _ ≤ (256*k^17*s^10*v^24)^2*(2^33*k^14*s^6*v^22)^3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht3.le _)
    _ = _ := by ring

lemma last_bounds {u z : ℕ} (hv : 0 < v) (hk : 0 < k) (hs : 0 < s)
    (hH : 2^61 ≤ H) (hu : k*s*v = 4*u) (hz : 0 < z)
    (hb : 2*(k*v^2) < B)
    (ht : s*B^3+B+k*v^2 = k*H*v^3)
    (hf : 6*(k*v^2) ≤ B → 3*(z*B) < k^2*s*v^3)
    (hq : s*z*B^2+z = k*v^2*(u+z)*s*B+k*v^3*(u+z)^2)
    (h₂ : H < 8*k^5*s^2*v^8) (hss : s^2 ≤ 144*v^2*z^3) :
    k*s^2 ≤ 288*z^4 ∧ k*s^6 ≤ 50096498540544*v^4*z^9 ∧
    H^4 < 256*k^17*s^10*v^24 ∧ H^7 < 131072*(k^2*s*v^3)^16 ∧
    H^3 < 2^33*k^14*s^6*v^22 ∧ H^17 < 2^115*(k^2*s*v^3)^38 := by
  obtain ⟨_,hsz,_,_,T,D,ht0,hd0,hT,hd,hds⟩ := z_bounds hu hk hv hs hz hq
  have hbase := balance hu hq hd
  have he := next_balance hu rfl hT hd hbase
  have hlarge := large_Kz rfl hH h₂ hsz hz
  have hne := next_nonzero hv hz hd0 ht0 rfl hlarge hd he
  have h3 := third_bound hv hs rfl hsz hd hds he hne
  have h0 : k*v^2*D ≠ 3*z := by
    intro he0
    have hm : s*0+12*z = 4*(k*v^2)*D := by rw [mul_assoc 4,he0]; ring
    have heq := (fourth_inputs rfl hd hm he hs).1
    have hx : 3*v*T^2+2*(k*v^2)*v*z*T = 9*(k*v^2)*z := by
      rw [← heq]
      calc
        _ = 3*(k*v^2)*(k*v^2*D) := by ring
        _ = _ := by rw [he0]; ring
    have := exact_small (by positivity) hv hz ht0 hx
    omega
  have h4 := fourth_bound hv hk hs hz ht0 rfl hd hds he hss h3 h0 ⟨_,_,hbase⟩
  obtain ⟨ht4,ht7⟩ := balanced_height hv hk hs hz hH hb ht hf h₂ h3
  exact ⟨h3,h4,ht4,ht7,fourth_height hv hk hs hz hH hb ht hf ht4 h4⟩

lemma square_step {U V : ℤ} (hu : 0 ≤ U) (h : U^2 ≠ V^2) :
    U ≤ |U^2-V^2| := by
  have hv := abs_nonneg V
  have ha : |V|^2 = V^2 := sq_abs V
  rcases lt_trichotomy U |V| with h' | h' | h'
  · apply le_trans _ (neg_le_abs _)
    have ht : U+1 ≤ |V| := h'
    nlinarith only [ha,hv,mul_nonneg (sub_nonneg.mpr ht) (add_nonneg hu hv)]
  · exact (h (by rw [h',ha])).elim
  · apply le_trans _ (le_abs_self _)
    have ht : |V|+1 ≤ U := h'
    nlinarith only [ha,hv,mul_nonneg (sub_nonneg.mpr ht) (add_nonneg hu hv)]

lemma gap_rewrite {b : ℤ} {r w V : ℤ}
    (he : V^2 = 36*r^4-8*r^3*w-16*b*r^2*w+8*b*r*w^2-b*w^3) :
    let a := 162*r^2-18*r*w-36*b*w-w^2
    a^2-(27*V)^2 = w^2*(36*r*(w-126*b)+w^2+801*b*w+1296*b^2) := by
  dsimp only
  linear_combination -729*he

lemma gap_again {b : ℤ} {r w l : ℤ}
    (he : l*(2*(162*r^2-18*r*w-36*b*w-w^2)-l) =
      w^2*(36*r*(w-126*b)+w^2+801*b*w+1296*b^2)) :
    let U := 2*w^3-252*b*w^2+3*l*w+927*b*l
    let V := 2*(18*l*r-l*w-w^3+126*b*w^2)
    U^2-V^2 = -(l*(4*l^2+3*l*w^2-5274*b*l*w-859329*b^2*l +
      472392*b^2*w^2)) := by
  dsimp only
  linear_combination -4*l*he

-- A third approximation to the small-column moments. All estimates
-- use signed integers, because the last error can have either sign.
lemma third_relation {w l i b : ℤ}
    (he : i*(i+2*(2*w^3-252*b*w^2+3*l*w+927*b*l)) =
      l*(4*l^2+3*l*w^2-5274*b*l*w-859329*b^2*l+472392*b^2*w^2)) :
    let V := (4*w+6528*b)*i-3*l^2-472392*b^2*l
    V*(w*(w-1758*b)) =
      4*l^3+830465136*b^3*w*l-859329*b^2*l^2-11476224*b^2*w*i -
        6*i*l*w-1854*b*i*l-i^2 := by
  dsimp only
  linear_combination he

-- If V vanished, l would divide a small explicit nonzero number.
lemma third_exact {w l i b : ℤ}
    (he : i*(i+2*(2*w^3-252*b*w^2+3*l*w+927*b*l)) =
      l*(4*l^2+3*l*w^2-5274*b*l*w-859329*b^2*l+472392*b^2*w^2))
    (hv : (4*w+6528*b)*i-3*l^2-472392*b^2*l = 0) :
    l ∣ 4*i^2*(18729197568*b^3-i) := by
  have hx : 0 = 4*l^3+830465136*b^3*w*l-859329*b^2*l^2 -
      11476224*b^2*w*i-6*i*l*w-1854*b*i*l-i^2 := by
    simpa only [hv,zero_mul] using third_relation he
  refine ⟨(2*i-2491395408*b^3)*l^2+(40700340*b^2*i-392305086525312*b^5)*l +
      10842552815616*b^4*i-31752*b*i^2, ?_⟩
  linear_combination -4*i*hx+(11476224*b^2*i+6*i*l-830465136*b^3*l)*hv

-- A zero error forces the cubic expression in third_exact to be
-- nonzero. Keeping the factor i^2 in the resulting bound is important.
lemma bound_third_exact {w l i b : ℤ}
    (hb : 1 ≤ b) (hl : 0 < l) (hi : 0 < i) (hw : 2^33*b^3*l ≤ w)
    (hiw : i*w ≤ 4*l^2)
    (he : i*(i+2*(2*w^3-252*b*w^2+3*l*w+927*b*l)) =
      l*(4*l^2+3*l*w^2-5274*b*l*w-859329*b^2*l+472392*b^2*w^2))
    (hv : (4*w+6528*b)*i-3*l^2-472392*b^2*l = 0) :
    w^2 ≤ 2^46*b^5*l^3 := by
  have hb0 : 0 < b := by omega
  have hbl : b ≤ b^3*l :=
    (show b ≤ b^3 from by simpa using pow_le_pow_right₀ hb (by decide : 1 ≤ 3)).trans
      (le_mul_of_one_le_right (by positivity) hl)
  have hw0 : 0 < w := by linarith only [hb0,hbl,hw]
  have hx : 0 = 4*l^3+830465136*b^3*w*l-859329*b^2*l^2 -
      11476224*b^2*w*i-6*i*l*w-1854*b*i*l-i^2 := by
    simpa only [hv,zero_mul] using third_relation he
  have hj : 73*l^2 ≤ 100*(i*w) := by
    have h1 := mul_le_mul_of_nonneg_right (show 652800*b ≤ w by linarith only [hw,hbl,hb0]) hi.le
    nlinarith only [hv,h1,show 0 ≤ b^2*l by positivity,mul_pos hi hw0]
  have hbnd : l^2 ≤ 2300000000*b^3*w := by
    apply le_of_mul_le_mul_right _ hl
    linarith only [hx,mul_le_mul_of_nonneg_right hj hl.le,
      show 0 ≤ b^2*l^2 by positivity,show 0 ≤ b^2*w*i by positivity,
      show 0 ≤ b*i*l by positivity,sq_nonneg i,show 0 ≤ b^3*w*l by positivity]
  have hi' : i ≤ 9200000000*b^3 := by
    apply le_of_mul_le_mul_right _ hw0
    linarith only [hiw,hbnd]
  have hd : 0 < 18729197568*b^3-i := by linarith only [hi',hi]
  have ht := Int.le_of_dvd (show 0 < 4*i^2*(18729197568*b^3-i) by positivity) (third_exact he hv)
  have hl' : 16*l ≤ 2^46*b^5*i^2 := by
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by decide : 3 ≤ 5)) (sq_nonneg i)
    linarith only [ht,h,show 0 ≤ i^3 by positivity,show 0 ≤ b^3*i^2 by positivity]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < i^2)
  linarith only [pow_le_pow_left₀ (by positivity) hiw 2,mul_le_mul_of_nonneg_right hl' (by positivity : 0 ≤ l^3)]

lemma third_gap {w l i b : ℤ}
    (hb : 1 ≤ b) (hl : 0 < l) (hi : 0 < i) (hw : 2^33*b^3*l ≤ w)
    (hiw : i*w ≤ 4*l^2)
    (he : i*(i+2*(2*w^3-252*b*w^2+3*l*w+927*b*l)) =
      l*(4*l^2+3*l*w^2-5274*b*l*w-859329*b^2*l+472392*b^2*w^2)) :
    w^2 ≤ 2^46*b^5*l^3 := by
  let V := (4*w+6528*b)*i-3*l^2-472392*b^2*l
  by_cases hv : V = 0
  · exact bound_third_exact hb hl hi hw hiw he hv
  have hb0 : 0 < b := by omega
  have hbl : b ≤ b^3*l :=
    (show b ≤ b^3 from by simpa using pow_le_pow_right₀ hb (by decide : 1 ≤ 3)).trans
      (le_mul_of_one_le_right (by positivity) hl)
  have hw0 : 0 < w := by linarith only [hb0,hbl,hw]
  have hw2 : 2^33*l ≤ w := by
    linarith only [hw,mul_le_mul_of_nonneg_right (one_le_pow₀ hb (n := 3)) hl.le]
  have hil : i ≤ l := by
    apply le_of_mul_le_mul_right _ hw0
    linarith only [hiw,mul_le_mul_of_nonneg_right hw2 hl.le,sq_nonneg l]
  have hf : w^2 ≤ 2*(w*(w-1758*b)) := by
    linarith only [mul_le_mul_of_nonneg_right (show 3516*b ≤ w by linarith only [hb0,hbl,hw]) hw0.le]
  have hf0 : 0 ≤ w*(w-1758*b) := by linarith only [hf,sq_nonneg w]
  have hg : V*(w*(w-1758*b)) =
      4*l^3+830465136*b^3*w*l-859329*b^2*l^2 -
      11476224*b^2*w*i-6*i*l*w-1854*b*i*l-i^2 := third_relation he
  have hd : 8*(830465136*b^3*w*l) ≤ w^2 := by
    linarith only [mul_le_mul_of_nonneg_right hw hw0.le,show 0 ≤ b^3*w*l by positivity]
  have hm : l^3 ≤ b^5*l^3 :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ hb)
  rcases (show V ≤ -1 ∨ 1 ≤ V by omega) with h | h
  · have hls : 2^66*b^2*l^2 ≤ w^2 := by
      have hh := mul_le_mul_of_nonneg_right
        (show b ≤ b^3 from by simpa using pow_le_pow_right₀ hb (by decide : 1 ≤ 3)) hl.le
      have ht : 2^33*b*l ≤ w := by linarith only [hh,hw]
      linarith only [pow_le_pow_left₀ (by positivity) ht 2]
    have ht : 859329*b^2*l^2+11476224*b^2*w*i+1854*b*i*l+i^2 ≤
        50000000*b^2*l^2 := by
      have h₁ := mul_le_mul_of_nonneg_left hiw (sq_nonneg b)
      have h₂ := mul_le_mul_of_nonneg_left hil (show 0 ≤ b*l by positivity)
      have h₃ := mul_le_mul_of_nonneg_right (show b ≤ b^2 by nlinarith only [hb]) (sq_nonneg l)
      have h₄ := le_mul_of_one_le_left (sq_nonneg l) (one_le_pow₀ hb (n := 2))
      linarith only [h₁,h₂,h₃,h₄,pow_le_pow_left₀ hi.le hil 2,sq_nonneg l]
    linarith only [mul_le_mul_of_nonneg_right h hf0,hf,hg,hls,ht,hm,
      mul_le_mul_of_nonneg_right hiw hl.le,show 0 ≤ b^3*w*l by positivity,
      show 0 ≤ b^2*l^2 by positivity,show 0 ≤ l^3 by positivity]
  · linarith only [mul_le_mul_of_nonneg_right h hf0,hf,hg,hd,hm,
      show 0 ≤ b^2*l^2 by positivity,show 0 ≤ b^2*w*i by positivity,
      show 0 ≤ i*l*w by positivity,show 0 ≤ b*i*l by positivity,sq_nonneg i,
      show 0 ≤ l^3 by positivity]

lemma third_size {w l i b : ℤ}
    (hb : 1 ≤ b) (hl : 0 < l) (hi : 0 < i) (hw : 0 < w)
    (hiw : 2*(i*w) ≤ 7*l^2+472392*b^2*l)
    (he : i*(i+2*(2*w^3-252*b*w^2+3*l*w+927*b*l)) =
      l*(4*l^2+3*l*w^2-5274*b*l*w-859329*b^2*l+472392*b^2*w^2)) :
    w^2 ≤ 2^46*b^5*l^3 := by
  by_cases hs : l ≤ 2^20*b^2
  · have h₁ : w ≤ 2^23*b^2*l := by
      linarith only [hiw,mul_le_mul_of_nonneg_right hs hl.le,
        mul_le_mul_of_nonneg_right (show 1 ≤ i from hi) hw.le,show 0 ≤ b^2*l by positivity]
    calc
      _ ≤ (2^23*b^2*l)^2 := pow_le_pow_left₀ hw.le h₁ _
      _ = 2^46*b^4*l^2 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hb (by decide : 4 ≤ 5)) (by positivity))
          (pow_le_pow_right₀ (show 1 ≤ l from hl) (by decide : 2 ≤ 3)) (by positivity) (by positivity)
  have h₂ : i*w ≤ 4*l^2 := by
    linarith only [hiw,mul_le_mul_of_nonneg_right (le_of_not_ge hs) hl.le,
      show 0 ≤ b^2*l by positivity]
  by_cases h : 2^33*b^3*l ≤ w
  · exact third_gap hb hl hi h h₂ he
  have h₃ : 2^20*b ≤ l := by
    linarith only [(le_of_not_ge hs),show b ≤ b^2 by nlinarith only [hb]]
  calc
    _ ≤ (2^33*b^3*l)^2 := pow_le_pow_left₀ hw.le (le_of_not_ge h) _
    _ = 2^46*b^5*l^2*(2^20*b) := by ring
    _ ≤ 2^46*b^5*l^2*l := mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ = _ := by ring

lemma third_from_square {w l b V : ℤ}
    (hb : 1 ≤ b) (hl : 0 < l) (hw : 0 < w) (hlw : l ≤ w^2)
    (hu : w^3 ≤ 2*w^3-252*b*w^2+3*l*w+927*b*l)
    (hd : 0 < 4*l^2+3*l*w^2-5274*b*l*w-859329*b^2*l+472392*b^2*w^2)
    (hf : (2*w^3-252*b*w^2+3*l*w+927*b*l)^2-V^2 =
      -(l*(4*l^2+3*l*w^2-5274*b*l*w-859329*b^2*l+472392*b^2*w^2))) :
    w^2 ≤ 2^46*b^5*l^3 := by
  let U := 2*w^3-252*b*w^2+3*l*w+927*b*l
  let D := 4*l^2+3*l*w^2-5274*b*l*w-859329*b^2*l+472392*b^2*w^2
  let i := |V|-U
  change w^3 ≤ U at hu
  change 0 < D at hd
  change U^2-V^2 = -(l*D) at hf
  have hi : 0 < i := by
    unfold i
    have hs : |V|^2 = V^2 := sq_abs V
    have hu' : 0 < U := lt_of_lt_of_le (by positivity) hu
    by_contra! h
    have ht := pow_le_pow_left₀ (abs_nonneg V) (sub_nonpos.mp h) 2
    linarith only [ht,hf,hs,mul_pos hl hd]
  have he : i*(i+2*U) = l*D := by
    unfold i
    linarith only [hf,sq_abs V]
  have hd' : D ≤ (7*l+472392*b^2)*w^2 := by
    unfold D
    linarith only [mul_le_mul_of_nonneg_left hlw hl.le,show 0 ≤ b*l*w by positivity,
      show 0 ≤ b^2*l by positivity]
  have hiw : 2*(i*w) ≤ 7*l^2+472392*b^2*l := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < w^2)
    linarith only [he,mul_le_mul_of_nonneg_left hu hi.le,sq_nonneg i,mul_le_mul_of_nonneg_left hd' hl.le]
  exact third_size hb hl hi hw hiw he

lemma second_gap {b r w l : ℤ} (hb : 1 ≤ b) (hw : 4096*b ≤ w) (hr : w ≤ r)
    (hl : 1 ≤ l) (hsmall : l*r ≤ w^3)
    (he : l*(2*(162*r^2-18*r*w-36*b*w-w^2)-l) =
      w^2*(36*r*(w-126*b)+w^2+801*b*w+1296*b^2)) :
    r^2 ≤ 472399*b^2*w^5 ∧ r^3 ≤ 2^46*b^5*w^7 := by
  let U := 2*w^3-252*b*w^2+3*l*w+927*b*l
  let V := 2*(18*l*r-l*w-w^3+126*b*w^2)
  let D := 4*l^2+3*l*w^2-5274*b*l*w-859329*b^2*l+472392*b^2*w^2
  have hf : U^2-V^2 = -(l*D) := gap_again he
  have hb0 : 0 < b := by omega
  have hw0 : 0 < w := by omega
  have hl0 : 0 < l := by omega
  have hu : w^3 ≤ U := by
    unfold U
    nlinarith only [mul_nonneg (show 0 ≤ w-252*b by omega) (sq_nonneg w),
      mul_pos hl0 hw0,mul_pos hb0 hl0]
  have hlw : l ≤ w^2 := by
    apply le_of_mul_le_mul_right _ hw0
    nlinarith only [mul_le_mul_of_nonneg_left hr hl0.le,hsmall]
  have hd : 0 < D := by
    have h : 5274*b*w+859329*b^2 ≤ 3*w^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hw hb0.le, mul_le_mul_of_nonneg_right hw hw0.le,sq_nonneg b]
    unfold D
    nlinarith only [mul_le_mul_of_nonneg_left h hl0.le, mul_nonneg (sq_nonneg b) (sq_nonneg w), mul_pos hl0 hl0]
  have hd' : D ≤ 472399*b^2*l*w^2 := by
    unfold D
    have h := mul_le_mul_of_nonneg_right (one_le_pow₀ hb (n := 2))
      (show 0 ≤ l*w^2 by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left hlw hl0.le,
      show 0 ≤ b*l*w by positivity,show 0 ≤ b^2*l by positivity,
      h,mul_le_mul_of_nonneg_right hl (show 0 ≤ b^2*w^2 by positivity)]
  have hdiff : U^2 ≠ V^2 := by
    intro h
    have := mul_pos hl0 hd
    omega
  have hz : w^3 ≤ 472399*b^2*l^2*w^2 := by
    apply le_trans hu
    apply le_trans (square_step (le_trans (by positivity) hu) hdiff)
    rw [hf,abs_neg,abs_of_pos (mul_pos hl0 hd)]
    nlinarith only [mul_le_mul_of_nonneg_left hd' hl0.le]
  have hw' : w ≤ 472399*b^2*l^2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < w^2)
    linarith only [hz]
  constructor
  case right =>
    have hr0 : 0 < r := by omega
    have hc := third_from_square (V := V) hb hl0 hw0 hlw hu hd hf
    have ht : (l*r)^3 ≤ (w^3)^3 :=
      pow_le_pow_left₀ (mul_nonneg hl0.le (by omega)) hsmall _
    apply le_of_mul_le_mul_right _ (by positivity : 0 < w^2)
    linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ r^3 by positivity),
      mul_le_mul_of_nonneg_left ht (show 0 ≤ 2^46*b^5 by positivity)]
  apply le_of_mul_le_mul_right _ hw0
  have hsq : (l*r)^2 ≤ (w^3)^2 :=
    pow_le_pow_left₀ (mul_nonneg hl0.le (by omega)) hsmall _
  linarith only [mul_le_mul_of_nonneg_right hw' (sq_nonneg r),mul_le_mul_of_nonneg_left hsq (sq_nonneg b)]

lemma first_gap {b r w V : ℤ} (hb : 1 ≤ b) (hw : 1 ≤ w) (hr : w ≤ r)
    (he : V^2 = 36*r^4-8*r^3*w-16*b*r^2*w+8*b*r*w^2-b*w^3) :
    r^2 ≤ 2^25*b^3*w^5 ∧ r^3 ≤ 2^46*b^5*w^7 := by
  have finish : w < 4096*b → r^2 ≤ 2^25*b^3*w^5 →
      r^2 ≤ 2^25*b^3*w^5 ∧ r^3 ≤ 2^46*b^5*w^7 := by
    intro hw' h
    refine ⟨h, ?_⟩
    have hr0 : 0 ≤ r := by omega
    have hh : (r^3)^2 ≤ (2^46*b^5*w^7)^2 := by
      calc
        _ = (r^2)^3 := by ring
        _ ≤ (2^25*b^3*w^5)^3 := pow_le_pow_left₀ (sq_nonneg _) h _
        _ = (2^75*w)*(b^9*w^14) := by ring
        _ ≤ (2^92*b)*(b^9*w^14) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
        _ = _ := by ring
    exact le_of_sq_le_sq hh (by positivity)
  by_cases tiny : r < b
  · apply finish (by omega)
    have hr0 : 0 ≤ r := by omega
    calc
      _ ≤ b^2 := pow_le_pow_left₀ hr0 tiny.le _
      _ ≤ b^3 := pow_le_pow_right₀ hb (by decide)
      _ ≤ 2^25*b^3 := le_mul_of_one_le_left (by positivity) (by decide)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hw)
  let a := 162*r^2-18*r*w-36*b*w-w^2
  let f := 36*r*(w-126*b)+w^2+801*b*w+1296*b^2
  have hr0 : 0 < r := by omega
  have hb0 : 0 < b := by omega
  have hw0 : 0 < w := by omega
  have hb' : b ≤ r := by omega
  have hbw := mul_le_mul_of_nonneg_right hb' hw0.le
  have hbb := mul_le_mul_of_nonneg_right hb' hb0.le
  have hbr := mul_le_mul_of_nonneg_right hr hb0.le
  have h1 := mul_le_mul_of_nonneg_left hr hr0.le
  have h2 := mul_le_mul_of_nonneg_right hr hw0.le
  have ha : 100*r^2 ≤ a := by
    unfold a
    nlinarith only [h1,h2,hbw,sq_nonneg r]
  have hpos : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hg : a^2-(27*V)^2 = w^2*f := gap_rewrite he
  have hfw : f ≤ 6700*b*r*w := by
    unfold f
    nlinarith only [h2,hbb,hbw,mul_le_mul_of_nonneg_left hw (show 0 ≤ b*r by positivity),mul_le_mul_of_nonneg_right hb (show 0 ≤ r*w by positivity),show 0 ≤ b*r*w by positivity,show 0 ≤ b*r by positivity]
  by_cases hlarge : 4096*b ≤ w
  · have hf : 0 < f := by
      unfold f
      have : 0 < w-126*b := by omega
      positivity
    have hf' : f ≤ 100*r*w := by
      unfold f
      nlinarith only [h2,hbb,hbr,show 0 ≤ r*w by positivity,show 0 ≤ b*r by positivity]
    let l := a-|27*V|
    have ht : l*(2*a-l) = w^2*f := by
      rw [← hg,← sq_abs (27*V)]
      unfold l; ring
    have hlpos : 0 < l := by
      unfold l
      have := mul_pos (by positivity : 0 < w^2) hf
      have hab := abs_nonneg (27*V)
      nlinarith only [hg,this,sq_abs (27*V),hpos,hab]
    have hlt : l*r ≤ w^3 := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < 100*r)
      calc
        _ = l*(100*r^2) := by ring
        _ ≤ l*(2*a-l) := mul_le_mul_of_nonneg_left
          (by unfold l; have := abs_nonneg (27*V); omega) hlpos.le
        _ = w^2*f := ht
        _ ≤ w^2*(100*r*w) := mul_le_mul_of_nonneg_left hf' (sq_nonneg _)
        _ = _ := by ring
    obtain ⟨hs₂,hs₃⟩ := second_gap hb hlarge hr (by omega : 1 ≤ l) hlt ht
    refine ⟨?_,hs₃⟩
    exact le_trans hs₂
      (mul_le_mul_of_nonneg_right (mul_le_mul (by decide) (pow_le_pow_right₀ hb (by decide : 2 ≤ 3))
        (by positivity) (by positivity)) (by positivity))
  apply finish (by omega)
  by_cases heq : f = 0
  · have hw' : w < 126*b := by
      by_contra! h
      have : 0 ≤ w-126*b := by omega
      have : 0 < f := by unfold f; positivity
      omega
    have hwb : b ≤ w := by
      by_contra! h
      unfold f at heq
      nlinarith only [heq,hbw,hbb,mul_le_mul_of_nonneg_left h.le hr0.le,
        mul_le_mul_of_nonneg_right h.le hb0.le,mul_le_mul_of_nonneg_left h.le hw0.le,
        mul_pos hb0 hr0]
    have ht : r ≤ 3300*b^2 := by
      unfold f at heq
      nlinarith only [heq,mul_le_mul_of_nonneg_left (show w+1 ≤ 126*b from hw') hr0.le,
        mul_le_mul_of_nonneg_right hw'.le hw0.le,mul_le_mul_of_nonneg_right hw'.le hb0.le,
        sq_nonneg b]
    calc
      _ ≤ (3300*b^2)^2 := pow_le_pow_left₀ hr0.le ht _
      _ = (3300^2*b^3)*b := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (by decide) (by positivity))
        (hwb.trans ((le_of_eq (pow_one w).symm).trans (pow_le_pow_right₀ hw (by decide : 1 ≤ 5))))
        hb0.le (by positivity)
  have hne : a^2 ≠ (27*V)^2 := sub_ne_zero.mp (hg ▸
    (mul_ne_zero (pow_ne_zero 2 hw0.ne') heq : w^2*f ≠ 0))
  have hfl : -(6700*b*r*w) ≤ f := by
    unfold f
    nlinarith only [sq_nonneg w,sq_nonneg b,mul_pos hr0 hw0,mul_pos hb0 hw0,show 0 ≤ b*r by positivity,mul_le_mul_of_nonneg_left hw (show 0 ≤ b*r by positivity)]
  have hgap := square_step hpos.le hne
  rw [hg, abs_mul, abs_of_nonneg (sq_nonneg w)] at hgap
  have hmul := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hfl,hfw⟩) (sq_nonneg w)
  have ht : r ≤ 67*b*w^3 := by
    apply le_of_mul_le_mul_left _ hr0
    linarith only [ha,hgap,hmul]
  calc
    _ ≤ (67*b*w^3)^2 := pow_le_pow_left₀ hr0.le ht _
    _ = (4489*w)*(b^2*w^5) := by ring
    _ ≤ (2^25*b)*(b^2*w^5) :=
      mul_le_mul_of_nonneg_right (by omega) (by positivity)
    _ = _ := by ring

lemma moment_scale {x r w N C b d c : ℕ} (hw : 0 < w) (hr : 0 < r)
    (hN : N*r ≤ x^2) (hC : N*x < C^2)
    (h5 : w^2*x ≤ b*r^3) (hg : r^2 ≤ d*w^5)
    (hc : b^5*d^2 ≤ c^2) (hc0 : 0 < c) : N^14 < c*C^17 := by
  have h6 : N^11 ≤ c^2*x^17 := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < r^11*w^10)
    calc
      _ = (N*r)^11*w^10 := by ring
      _ ≤ (x^2)^11*w^10 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hN _)
      _ = x^17*(w^2*x)^5 := by ring
      _ ≤ x^17*(b*r^3)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h5 _)
      _ = b^5*x^17*r^11*(r^2)^2 := by ring
      _ ≤ b^5*x^17*r^11*(d*w^5)^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg _)
      _ = (b^5*d^2)*(x^17*r^11*w^10) := by ring
      _ ≤ c^2*(x^17*r^11*w^10) := Nat.mul_le_mul_right _ hc
      _ = _ := by ring
  apply (Nat.pow_lt_pow_iff_left (n := 2) (by decide)).mp
  calc
    _ = N^11*N^17 := by ring
    _ ≤ c^2*x^17*N^17 := Nat.mul_le_mul_right _ h6
    _ = c^2*(N*x)^17 := by ring
    _ < c^2*(C^2)^17 :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hC (by decide)) (by positivity)
    _ = _ := by ring


lemma moment_scale_three {x r w N C b d c : ℕ} (hw : 0 < w) (hr : 0 < r)
    (hN : N*r ≤ x^2) (hC : N*x < C^2)
    (h7 : w^2*x ≤ b*r^3) (hg : r^3 ≤ d*w^7)
    (hc : b^7*d^2 ≤ c^2) (hc0 : 0 < c) : N^19 < c*C^23 := by
  have h8 : N^15 ≤ c^2*x^23 := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < r^15*w^14)
    calc
      _ = (N*r)^15*w^14 := by ring
      _ ≤ (x^2)^15*w^14 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hN _)
      _ = x^23*(w^2*x)^7 := by ring
      _ ≤ x^23*(b*r^3)^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h7 _)
      _ = b^7*x^23*r^15*(r^3)^2 := by ring
      _ ≤ b^7*x^23*r^15*(d*w^7)^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg _)
      _ = (b^7*d^2)*(x^23*r^15*w^14) := by ring
      _ ≤ c^2*(x^23*r^15*w^14) := Nat.mul_le_mul_right _ hc
      _ = _ := by ring
  apply (Nat.pow_lt_pow_iff_left (n := 2) (by decide)).mp
  calc
    _ = N^15*N^23 := by ring
    _ ≤ c^2*x^23*N^23 := Nat.mul_le_mul_right _ h8
    _ = c^2*(N*x)^23 := by ring
    _ < c^2*(C^2)^23 :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hC (by decide)) (by positivity)
    _ = _ := by ring


lemma moment_gap {x r y w : ℕ} (hw : 0 < w)
    (h1 : w*x+2*r^2+4*r = 3*r*y+w)
    (h2 : y^2+w = 4*r*(x+1)) : r^2 ≤ 2^25*w^5 ∧
      r^3 ≤ 2^46*w^7 := by
  by_cases hr : w ≤ r
  · zify at h1 h2 hw hr ⊢
    have he : ((w : ℤ)*y-6*r^2)^2 =
        36*(r : ℤ)^4-8*(r : ℤ)^3*w-16*(r : ℤ)^2*w+8*r*w^2-w^3 := by
      linear_combination (w : ℤ)^2*h2+4*r*w*h1
    have he' := first_gap (b := 1) (r := r) (w := w)
      (V := (w : ℤ)*y-6*r^2) (by decide) hw hr (by simpa only [mul_one, one_mul] using he)
    simpa only [one_pow, mul_one] using he'
  · constructor
    · exact le_trans (Nat.pow_le_pow_left (by omega : r ≤ w) 2)
        (le_trans (Nat.pow_le_pow_right hw (by decide : 2 ≤ 5))
          (Nat.le_mul_of_pos_left _ (by decide)))
    · exact le_trans (Nat.pow_le_pow_left (by omega : r ≤ w) 3)
        (le_trans (Nat.pow_le_pow_right hw (by decide : 3 ≤ 7))
          (Nat.le_mul_of_pos_left _ (by decide)))

lemma moment_size {x r y w N C : ℕ} (hw : 0 < w) (hr : 0 < r) (hx : 0 < x)
    (hw4 : w ≤ 4*r) (h1 : w*x+2*r^2+4*r = 3*r*y+w)
    (h2 : y^2+w = 4*r*(x+1))
    (hN : N*r ≤ x^2) (hC : N*x < C^2) :
    N^14 < 2^41*C^17 ∧ N^19 < 2^68*C^23 := by
  have hg := moment_gap hw h1 h2
  have h3 : (w*x)^2 ≤ (3*r*y)^2 := Nat.pow_le_pow_left (by omega) _
  have h4 : y^2 ≤ 8*r*x := by
    have hh := Nat.mul_le_mul_left (4*r) (by omega : x+1 ≤ 2*x)
    linarith only [hh,h2,Nat.zero_le w]
  have h5 : w^2*x ≤ 72*r^3 := by
    apply Nat.le_of_mul_le_mul_right _ hx
    linarith only [h3,Nat.mul_le_mul_left (9*r^2) h4]
  exact ⟨moment_scale hw hr hN hC h5 hg.1 (by decide) (by decide),
    moment_scale_three hw hr hN hC h5 hg.2 (by decide) (by decide)⟩

-- A compressed form of the endpoint moments. In the original coordinates
-- N = n/2, C = K A, j = C + 2 x and x = j(j-1)/(2(n-1)).
lemma moment_input {P Z r w : ℕ}
    (hp : 4*P = K*s+4*Z)
    (hr : Z*B = K*P+r) (hw : K*Z+w = 4*r)
    (he : s*Z*B^2+Z = K*P*s*B+K*P^2) :
    let x := P*B
    let y := 2*r+K*P
    w*x+2*r^2+4*r = 3*r*y+w ∧
      y^2+w = 4*r*(x+1) := by
  have h₁ : s*B*r+Z = K*P^2 := by
    apply Nat.add_left_cancel (n := K*P*s*B)
    calc
      _ = s*B*(K*P+r)+Z := by ring
      _ = s*Z*B^2+Z := by rw [← hr]; ring
      _ = _ := he
  have h₂ : 4*(P*B) = K*s*B+4*(K*P+r) := by
    rw [← mul_assoc, hp, ← hr]; ring
  dsimp only
  zify at hw hr h₁ h₂ ⊢
  constructor
  · linear_combination ((P : ℤ)*B-1)*hw+r*h₂+K*h₁-K*P*hr
  · linear_combination hw-r*h₂-K*h₁


lemma scaled_moment_gap {x r y w : ℕ} (hw : 0 < w)
    (h1 : w*x+2*r^2+36*r = 9*r*y+3*w)
    (h2 : 3*y^2+w = 4*r*(x+3)) : r^2 ≤ 2^37*w^5 ∧
      r^3 ≤ (2^46*27^4)*w^7 := by
  by_cases hr : w ≤ 3*r
  · zify at h1 h2 hw hr ⊢
    let R := 3*(r : ℤ)
    have he : (9*((w : ℤ)*y-6*r^2))^2 =
        36*R^4-8*R^3*w-432*R^2*w+216*R*w^2-27*w^3 := by
      unfold R
      linear_combination 27*(w : ℤ)^2*h2+108*r*w*h1
    have hgap := first_gap (b := 27) (r := R) (w := w)
      (V := 9*((w : ℤ)*y-6*r^2)) (by decide) hw (show (w : ℤ) ≤ R from hr)
      (by convert he using 1; ring)
    unfold R at hgap
    constructor
    · linarith only [hgap.1, sq_nonneg (r : ℤ)]
    · linarith only [hgap.2]
  · constructor
    · exact le_trans (Nat.pow_le_pow_left (by omega : r ≤ w) 2)
        (le_trans (Nat.pow_le_pow_right hw (by decide : 2 ≤ 5))
          (Nat.le_mul_of_pos_left _ (by decide)))
    · exact le_trans (Nat.pow_le_pow_left (by omega : r ≤ w) 3)
        (le_trans (Nat.pow_le_pow_right hw (by decide : 3 ≤ 7))
          (Nat.le_mul_of_pos_left _ (by decide)))

lemma scaled_moment_size {x r y w N C : ℕ} (hw : 0 < w) (hr : 0 < r) (hx : 4 ≤ x)
    (hw4 : w ≤ 9*r) (h1 : w*x+2*r^2+36*r = 9*r*y+3*w)
    (h2 : 3*y^2+w = 4*r*(x+3))
    (hN : N*r ≤ x^2) (hC : N*x < C^2) :
    N^14 < 2^56*C^17 ∧ N^19 < 2^92*C^23 := by
  have hg := scaled_moment_gap hw h1 h2
  have h3 : (w*x)^2 ≤ (9*r*y)^2 := Nat.pow_le_pow_left (by omega) _
  have h4 : 3*y^2 ≤ 7*r*x := by
    have hh := Nat.mul_le_mul_left r (by omega : 4*(x+3) ≤ 7*x)
    linarith only [hh,h2,Nat.zero_le w]
  have h5 : w^2*x ≤ 189*r^3 := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < x)
    linarith only [h3,Nat.mul_le_mul_left (27*r^2) h4]
  exact ⟨moment_scale hw hr hN hC h5 hg.1 (by decide) (by decide),
    moment_scale_three hw hr hN hC h5 hg.2 (by decide) (by decide)⟩

-- Integer moments of orders two, three, four and a combination of five
-- and six. Retain the scale L = 1 or 3 throughout.
lemma clear_moments {n j L x y r : ℤ}
    (hx : 2*(n-1)*x = L*(j*(j-1)))
    (hy : (n-2)*y = 2*x*(j-2)) (hr : (n-2)*r = 2*x*(x-L)) :
    let p := j*(j-1)
    let q := p*(j-2)
    let f := p*(p-2*(n-1))
    let w := 4*r*(x+L)-L*y^2
    (n-1)*(n-2)*y = L*q ∧ 2*(n-1)^2*(n-2)*r = L^2*f ∧
      (n-1)^3*(n-2)^2*w = L^3*((n-2)*f*(p+2*(n-1))-(n-1)*q^2) := by
  dsimp only
  have h3 : (n-1)*(n-2)*y = L*(j*(j-1)*(j-2)) := by
    linear_combination (n-1)*hy+(j-2)*hx
  have h4 : 2*(n-1)^2*(n-2)*r = L^2*(j*(j-1)*(j*(j-1)-2*(n-1))) := by
    linear_combination 2*(n-1)^2*hr+(2*(n-1)*x+L*(j*(j-1)-2*(n-1)))*hx
  refine ⟨h3,h4,?_⟩
  linear_combination 2*(n-1)*(n-2)*(x+L)*h4 +
    (n-2)*L^2*j*(j-1)*(j*(j-1)-2*(n-1))*hx -
    L*(n-1)*((n-1)*(n-2)*y+L*j*(j-1)*(j-2))*h3

-- At odd numerator and even denominator the centered polynomial is
-- always 2 mod 4. In particular, no exceptional zero needs to be removed.
lemma parity_distance {L n a : ℤ} (hL : L%2 = 1) (hn : 4 ∣ n) (ha : a%2 = 1)
    (m j x y r w : ℤ) :
    let b := 2*m
    let Z := b^6*w+30*a*(a-b)*b^4*L*r-10*a^2*(4*a-3*b)*b^3*L^2*y +
      30*a^3*(3*a-2*b)*b^2*L^2*x+L^3*(-3*a^4*(8*a-5*b)*b*j +
        a^5*(5*a-3*b)*n+2*a^2*(a-b)^2*(11*a^2-11*a*b+2*b^2))
    2 ≤ |Z| := by
  intro b Z
  obtain ⟨q,rfl⟩ := hn
  have hh : Z-22*L^3*a^6 = 4 *
      (16*m^6*w+120*a*(a-b)*m^4*L*r-20*a^2*(4*a-3*b)*m^3*L^2*y +
        30*a^3*(3*a-2*b)*m^2*L^2*x+L^3*(-3*a^4*(4*a-5*m)*m*j +
        a^5*(5*a-3*b)*q+a^2*m*(-33*a^3+70*a^2*m-60*a*m^2+16*m^3))) := by
    unfold Z b
    ring
  have h1 : (L^3*a^6)%2 = 1 := by
    have aux {v : ℤ} (hv : v % 2 = 1) (u : ℕ) : v^u % 2 = 1 := by
      induction u with
      | zero => rw [pow_zero]; decide
      | succ u ih => rw [pow_succ,Int.mul_emod,ih,hv]; decide
    rw [Int.mul_emod,aux hL,aux ha]
    decide
  have h2 : 4 ∣ Z-22*(L^3*a^6) := by
    rw [←mul_assoc,hh]; exact dvd_mul_right _ _
  have := le_abs_self Z
  have := neg_le_abs Z
  omega

-- A uniform bound for the monomials below, including lower degree terms.
lemma direction_term {n m c D : ℤ} (hn : 1 ≤ n) (hm : 0 ≤ m)
    (hc : |c| ≤ m) (hd : |D| ≤ m*n)
    (s i k d p t : ℕ) (h : k+p+d = s) (hi : d+i ≤ t) :
    |c^k*m^p*D^d*n^i| ≤ m^s*n^t := by
  have hn0 : 0 ≤ n := by omega
  rw [abs_mul,abs_mul,abs_mul,abs_pow,abs_pow,abs_pow,abs_pow,abs_of_nonneg hm,abs_of_nonneg hn0]
  calc
    _ ≤ m^k*m^p*(m*n)^d*n^i :=
      mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hc _) (by positivity))
        (pow_le_pow_left₀ (abs_nonneg _) hd _) (by positivity) (by positivity)) (by positivity)
    _ = m^(k+p+d)*n^(d+i) := by rw [mul_pow,pow_add,pow_add,pow_add]; ring
    _ ≤ _ := by rw [h]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn hi) (by positivity)

lemma direction_lead {D n m c : ℤ} (hc : |c| ≤ m)
    (hn : 0 ≤ n) (hd : |D| ≤ m*n) :
    |(6*c*n-D)*D^5| ≤ 7*m*n*|D|^5 := by
  rw [abs_mul,abs_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_trans (abs_sub _ _)
  rw [abs_mul,abs_mul,abs_of_nonneg hn,abs_of_pos (by decide : (0 : ℤ) < 6)]
  linarith only [mul_le_mul_of_nonneg_right hc hn,hd]

set_option maxHeartbeats 2600000 in
lemma direction_var {n m c D : ℤ} (hn : 128 ≤ n) (hm : 0 ≤ m)
    (hc : |c| ≤ m) (hd : |D| ≤ m*n) :
    |(-5*(3*c-m)*(3*c+m)*D^3*n +
        2*(15*c^2-m^2)*D^3 +
        20*c*(c-m)*(c+m)*D^2*n^2 +
        8*c*(10*c^2+m^2)*D^2*n -
        80*c^3*D^2 -
        4*(15*c^4+m^4)*D*n^3 +
        (165*c^4+78*c^2*m^2+13*m^4)*D*n^2 -
        12*(25*c^4+5*c^2*m^2+2*m^4)*D*n +
        12*(15*c^4+m^4)*D +
        8*c*(c-m)*(c+m)*(3*c-m)*(3*c+m)*n^4 -
        2*c*(117*c^4-194*c^2*m^2+13*m^4)*n^3 +
        16*c*(15*c^4-50*c^2*m^2+3*m^4)*n^2 +
        8*c*(3*c^4+80*c^2*m^2-3*m^4)*n -
        32*c^3*(3*c^2+5*m^2))| ≤ 400*m^5*n^4 := by
  have T := direction_term (by omega : 1 ≤ n) hm hc hd 5
  have h0 := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ m^5*n^3)
  have h1 : 0 ≤ m^5*n^3 := by positivity
  have h2 : 0 ≤ m^5*n^4 := by positivity
  apply abs_le.mpr
  constructor <;> linarith only [h0,h1,h2,
    abs_le.mp (T 1 2 3 0 4 (by decide) (by decide)),
    abs_le.mp (T 1 0 3 2 4 (by decide) (by decide)),
    abs_le.mp (T 0 2 3 0 3 (by decide) (by decide)),
    abs_le.mp (T 0 0 3 2 3 (by decide) (by decide)),
    abs_le.mp (T 2 3 2 0 4 (by decide) (by decide)),
    abs_le.mp (T 2 1 2 2 4 (by decide) (by decide)),
    abs_le.mp (T 1 3 2 0 3 (by decide) (by decide)),
    abs_le.mp (T 1 1 2 2 3 (by decide) (by decide)),
    abs_le.mp (T 0 3 2 0 3 (by decide) (by decide)),
    abs_le.mp (T 3 4 1 0 4 (by decide) (by decide)),
    abs_le.mp (T 3 0 1 4 4 (by decide) (by decide)),
    abs_le.mp (T 2 4 1 0 3 (by decide) (by decide)),
    abs_le.mp (T 2 2 1 2 3 (by decide) (by decide)),
    abs_le.mp (T 2 0 1 4 3 (by decide) (by decide)),
    abs_le.mp (T 1 4 1 0 3 (by decide) (by decide)),
    abs_le.mp (T 1 2 1 2 3 (by decide) (by decide)),
    abs_le.mp (T 1 0 1 4 3 (by decide) (by decide)),
    abs_le.mp (T 0 4 1 0 3 (by decide) (by decide)),
    abs_le.mp (T 0 0 1 4 3 (by decide) (by decide)),
    abs_le.mp (T 4 5 0 0 4 (by decide) (by decide)),
    abs_le.mp (T 4 3 0 2 4 (by decide) (by decide)),
    abs_le.mp (T 4 1 0 4 4 (by decide) (by decide)),
    abs_le.mp (T 3 5 0 0 3 (by decide) (by decide)),
    abs_le.mp (T 3 3 0 2 3 (by decide) (by decide)),
    abs_le.mp (T 3 1 0 4 3 (by decide) (by decide)),
    abs_le.mp (T 2 5 0 0 3 (by decide) (by decide)),
    abs_le.mp (T 2 3 0 2 3 (by decide) (by decide)),
    abs_le.mp (T 2 1 0 4 3 (by decide) (by decide)),
    abs_le.mp (T 1 5 0 0 3 (by decide) (by decide)),
    abs_le.mp (T 1 3 0 2 3 (by decide) (by decide)),
    abs_le.mp (T 1 1 0 4 3 (by decide) (by decide)),
    abs_le.mp (T 0 5 0 0 3 (by decide) (by decide)),
    abs_le.mp (T 0 3 0 2 3 (by decide) (by decide))]

set_option maxHeartbeats 2600000 in
lemma direction_const {n m c D : ℤ} (hn : 128 ≤ n) (hm : 0 ≤ m)
    (hc : |c| ≤ m) (hd : |D| ≤ m*n) :
    |(-4*(c-m)*(c+m)*(25*c^4-12*c^2*m^2+3*m^4)*n^4 +
        (c-m)*(c+m)*(433*c^4-242*c^2*m^2+65*m^4)*n^3 -
        2*(c-m)*(c+m)*(337*c^4-238*c^2*m^2+61*m^4)*n^2 +
        4*(c-m)*(c+m)*(107*c^4-98*c^2*m^2+23*m^4)*n -
        8*(c-m)^2*(c+m)^2*(11*c^2-3*m^2))| ≤ 400*m^6*n^4 := by
  have T := direction_term (by omega : 1 ≤ n) hm hc hd 6
  have h0 := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ m^6*n^3)
  have h1 : 0 ≤ m^6*n^3 := by positivity
  have h2 : 0 ≤ m^6*n^4 := by positivity
  apply abs_le.mpr
  constructor <;> linarith only [h0,h1,h2,
    abs_le.mp (T 4 6 0 0 4 (by decide) (by decide)),
    abs_le.mp (T 4 4 0 2 4 (by decide) (by decide)),
    abs_le.mp (T 4 2 0 4 4 (by decide) (by decide)),
    abs_le.mp (T 4 0 0 6 4 (by decide) (by decide)),
    abs_le.mp (T 3 6 0 0 3 (by decide) (by decide)),
    abs_le.mp (T 3 4 0 2 3 (by decide) (by decide)),
    abs_le.mp (T 3 2 0 4 3 (by decide) (by decide)),
    abs_le.mp (T 3 0 0 6 3 (by decide) (by decide)),
    abs_le.mp (T 2 6 0 0 3 (by decide) (by decide)),
    abs_le.mp (T 2 4 0 2 3 (by decide) (by decide)),
    abs_le.mp (T 2 2 0 4 3 (by decide) (by decide)),
    abs_le.mp (T 2 0 0 6 3 (by decide) (by decide)),
    abs_le.mp (T 1 6 0 0 3 (by decide) (by decide)),
    abs_le.mp (T 1 4 0 2 3 (by decide) (by decide)),
    abs_le.mp (T 1 2 0 4 3 (by decide) (by decide)),
    abs_le.mp (T 1 0 0 6 3 (by decide) (by decide)),
    abs_le.mp (T 0 6 0 0 3 (by decide) (by decide)),
    abs_le.mp (T 0 4 0 2 3 (by decide) (by decide)),
    abs_le.mp (T 0 2 0 4 3 (by decide) (by decide)),
    abs_le.mp (T 0 0 0 6 3 (by decide) (by decide))]

-- The leading polynomial in j/n has a zero of order five at a/(2m).
-- Its first correction is centered there as well.
set_option maxHeartbeats 4500000 in
lemma direction_identity {n j L x y r w : ℤ} (a m : ℤ)
    (hx : 2*(n-1)*x = L*(j*(j-1)))
    (hy : (n-1)*(n-2)*y = L*(j*(j-1)*(j-2)))
    (hr : 2*(n-1)^2*(n-2)*r = L^2*(j*(j-1)*(j*(j-1)-2*(n-1))))
    (hw : (n-1)^3*(n-2)^2*w = L^3*((n-2)*(j*(j-1)*(j*(j-1)-2*(n-1)))*
      (j*(j-1)+2*(n-1))-(n-1)*(j*(j-1)*(j-2))^2)) :
    let b := 2*m
    let Z := b^6*w+30*a*(a-b)*b^4*L*r-10*a^2*(4*a-3*b)*b^3*L^2*y +
      30*a^3*(3*a-2*b)*b^2*L^2*x+L^3*(-3*a^4*(8*a-5*b)*b*j +
        a^5*(5*a-3*b)*n+2*a^2*(a-b)^2*(11*a^2-11*a*b+2*b^2))
    let D := b*j-a*n
    let c := m-a
    let U := -5*(3*c-m)*(3*c+m)*D^3*n +
        2*(15*c^2-m^2)*D^3 +
        20*c*(c-m)*(c+m)*D^2*n^2 +
        8*c*(10*c^2+m^2)*D^2*n -
        80*c^3*D^2 -
        4*(15*c^4+m^4)*D*n^3 +
        (165*c^4+78*c^2*m^2+13*m^4)*D*n^2 -
        12*(25*c^4+5*c^2*m^2+2*m^4)*D*n +
        12*(15*c^4+m^4)*D +
        8*c*(c-m)*(c+m)*(3*c-m)*(3*c+m)*n^4 -
        2*c*(117*c^4-194*c^2*m^2+13*m^4)*n^3 +
        16*c*(15*c^4-50*c^2*m^2+3*m^4)*n^2 +
        8*c*(3*c^4+80*c^2*m^2-3*m^4)*n -
        32*c^3*(3*c^2+5*m^2)
    let V := -4*(c-m)*(c+m)*(25*c^4-12*c^2*m^2+3*m^4)*n^4 +
        (c-m)*(c+m)*(433*c^4-242*c^2*m^2+65*m^4)*n^3 -
        2*(c-m)*(c+m)*(337*c^4-238*c^2*m^2+61*m^4)*n^2 +
        4*(c-m)*(c+m)*(107*c^4-98*c^2*m^2+23*m^4)*n -
        8*(c-m)^2*(c+m)^2*(11*c^2-3*m^2)
    (n-1)^3*(n-2)^2*Z = L^3*((6*c*n-D)*D^5+D*U+V) := by
  intro b Z D c U V
  unfold Z V U c D
  unfold b
  linear_combination (2*m)^6*hw +
    15*a*(a-2*m)*(2*m)^4*L*(n-1)*(n-2)*hr -
    10*a^2*(4*a-3*(2*m))*(2*m)^3*L^2*(n-1)^2*(n-2)*hy +
    15*a^3*(3*a-2*(2*m))*(2*m)^2*L^2*(n-1)^2*(n-2)^2*hx

-- The odd denominator 3 is exceptional. At 1/3 the centered polynomial
-- factors into two cubics. The first is related to the cubic label
-- family, for which the moduli 27 and 73 are useful.
lemma third_period {h : ℕ} (hr : (2:ℤ)^h % 27 = 19) : (2:ℤ)^h % 73 = 8 := by
  have hp {p : ℤ} (he : (2:ℤ)^18 % p = 1) : (2:ℤ)^h % p = (2:ℤ)^(h%18) % p := by
    have hi (k : ℕ) : ((2:ℤ)^18)^k % p = 1 := by
      have h1 : 1 % p = 1 := by
        calc
          (1:ℤ) % p = ((2:ℤ)^18%p)%p := by rw [he]
          _ = 1 := by rw [Int.emod_emod,he]
      induction k with
      | zero => rw [pow_zero,h1]
      | succ k ih => rw [pow_succ,Int.mul_emod,he,ih,one_mul,h1]
    conv_lhs => rw [← Nat.mod_add_div h 18, pow_add, pow_mul, Int.mul_emod,hi,mul_one,Int.emod_emod]
  rw [hp (by decide : (2:ℤ)^18 % 27 = 1)] at hr
  rw [hp (by decide : (2:ℤ)^18 % 73 = 1)]
  have hb := Nat.mod_lt h (by decide : 0 < 18)
  generalize h%18 = r at *
  have hlt : r < 18 := by omega
  interval_cases r <;> first | exact absurd hr (by decide) | decide

lemma third_modulus {n D : ℤ} (h : n%73 = 8)
    (he : -D^3+3*D^2+6*D*n-6*D+8*n^2-28*n+16 = 0) : False := by
  let r := D%73
  let t := D/73
  let u := n/73
  have hD : D = r+73*t := by unfold r t; omega
  have hn : n = 8+73*u := by unfold u; omega
  have hd : 73 ∣ -r^3+3*r^2+42*r+304 := by
    rw [hD,hn] at he
    refine ⟨3*r^2*t+219*r*t^2+5329*t^3-6*r*t-219*t^2-6*r*u -
      438*t*u-42*t-584*u^2-100*u, ?_⟩
    linear_combination he
  have h0 : 0 ≤ r := by unfold r; omega
  have h1 : r ≤ 72 := by unfold r; omega
  clear hD hn he h
  generalize r = x at hd h0 h1
  interval_cases x <;> exact absurd hd (by decide)

lemma third_first {n j x y r w : ℤ}
    (hs : (∃ h : ℕ, ∃ v : ℤ, 0 < v ∧ v%2 = 1 ∧ v ∣ j ∧ n = 2^h*v) ∨ 3 ∣ n)
    (hn : 128 ≤ n)
    (hx : 2*(n-1)*x = 3*(j*(j-1)))
    (hz : 27*w-540*r+1350*y-270*x+63*j-4*n-32 = 0)
    (hf : -(3*j-n)^3+3*(3*j-n)^2+6*(3*j-n)*n-6*(3*j-n)+8*n^2-28*n+16 = 0) :
    False := by
  have h₁ : (n-1)^2*(j*(n+7-9*j)+6*x*(3*j+1-2*x)) = 0 := by
    linear_combination j*hf +
      (3*(3*j+1)*(n-1)-3*(2*(n-1)*x+3*j*(j-1)))*hx
  have hh := (mul_eq_zero.mp h₁).resolve_left (pow_ne_zero 2 (show n-1 ≠ 0 by omega))
  have hj : 3 ∣ j := by
    obtain ⟨t,ht⟩ : 3 ∣ n-1 := by omega
    have he : 3 ∣ 8*j := by
      refine ⟨-j*t+3*j^2-2*x*(3*j+1-2*x), ?_⟩
      linear_combination hh-j*ht
    omega
  have hr : n%27 = 19 := by omega
  rcases hs with ⟨h,v,hv,ho,hd,he⟩ | ht
  · have hd' : v ∣ 3*j-n := dvd_sub (dvd_mul_of_dvd_right hd _) (he.symm ▸ dvd_mul_left v _)
    obtain ⟨z,hz'⟩ := hd'
    have hvd : v ∣ 16 := by
      refine ⟨z*((3*j-n)^2-3*(3*j-n)-6*n+6)+2^h*(28-8*n), ?_⟩
      linear_combination hf+((3*j-n)^2-3*(3*j-n)-6*n+6)*hz'+(28-8*n)*he
    have hv' : v = 1 := by
      have hlt := Int.le_of_dvd (by decide : (0:ℤ) < 16) hvd
      interval_cases v <;> omega
    rw [hv',mul_one] at he
    rw [he] at hr
    exact third_modulus (he ▸ third_period hr : n%73=8) hf
  · omega

lemma third_second {n j x : ℤ} (hn : 128 ≤ n) (heven : 4 ∣ n) (hj : 0 < j) (hjn : 2*j ≤ n)
    (hx : 2*(n-1)*x = 3*(j*(j-1)))
    (hg : (3*j-n)^3-3*(3*j-n)^2*n+3*(3*j-n)^2-3*(3*j-n)*n +
      10*n^2-20*n+8 = 0) : False := by
  let D := 3*j-n
  let X := 6*x-6*j+n+2
  have he : (D+1)*(D-2) = (n-1)*X := by
    unfold D X
    linear_combination -3*hx
  have ht : (n-1)*(X*(3*n-D-4)-(10*n-6*D-16)) = 0 := by
    change D^3-3*D^2*n+3*D^2-3*D*n+10*n^2-20*n+8 = 0 at hg
    linear_combination -hg-(3*n-D-4)*he
  have hh := (mul_eq_zero.mp ht).resolve_left (by omega)
  have hp : 0 < 3*n-D-4 := by unfold D; omega
  have ht' : X ≤ 2 ∨ 4 ≤ X := by unfold X; omega
  rcases ht' with h | h <;>
    have := mul_le_mul_of_nonneg_right h hp.le <;>
    unfold D at*<;> linarith only [this,hh,hj,hjn,hn]

lemma third_nonzero {n j x y r w : ℤ}
    (hs : (∃ h : ℕ, ∃ v : ℤ, 0 < v ∧ v%2 = 1 ∧ v ∣ j ∧ n = 2^h*v) ∨ 3 ∣ n)
    (hn : 128 ≤ n) (heven : 4 ∣ n) (hj : 0 < j) (hjn : 2*j ≤ n)
    (hx : 2*(n-1)*x = 3*(j*(j-1)))
    (hy : (n-1)*(n-2)*y = j*(j-1)*(j-2))
    (hr : 2*(n-1)^2*(n-2)*r = 3^2*(j*(j-1)*(j*(j-1)-2*(n-1))))
    (hw : (n-1)^3*(n-2)^2*w = 3^3*((n-2)*(j*(j-1)*(j*(j-1)-2*(n-1)))*
      (j*(j-1)+2*(n-1))-(n-1)*(j*(j-1)*(j-2))^2)) :
    27*w-540*r+1350*y-270*x+63*j-4*n-32 ≠ 0 := by
  intro hz
  have h : (-(3*j-n)^3+3*(3*j-n)^2+6*(3*j-n)*n-6*(3*j-n)+8*n^2-28*n+16) *
      ((3*j-n)^3-3*(3*j-n)^2*n+3*(3*j-n)^2-3*(3*j-n)*n+10*n^2-20*n+8) = 0 := by
    linear_combination (n-1)^3*(n-2)^2*hz-27*hw+270*(n-1)*(n-2)*hr -
      1350*(n-1)^2*(n-2)*hy+135*(n-1)^2*(n-2)^2*hx
  rcases mul_eq_zero.mp h with he | he
  · exact third_first hs hn hx hz he
  · exact third_second hn heven hj hjn hx he

-- Removing the possible common zero of two centered polynomials.
-- The leading coefficients in the numerator of the slope are
-- 27(5n+22) and 9(n+14). Elimination forces the denominator to divide
-- 16*81, or even 16*3 when the denominator is a multiple of three.
lemma odd_direction_pair {m a n j x y r w : ℤ} (hm : 3 < m) (ho : m%2 = 1)
    (hc : IsCoprime m a)
    (hz : m^6*w+90*a*(a-m)*m^4*r-90*a^2*(4*a-3*m)*m^3*y+
      270*a^3*(3*a-2*m)*m^2*x+27*(-3*a^4*(8*a-5*m)*m*j+
      a^5*(5*a-3*m)*n+2*a^2*(a-m)^2*(11*a^2-11*a*m+2*m^2)) = 0) :
    9*a^4*n+126*a^4-36*a^3*m*j-252*a^3*m+36*a^2*m^2*x +
      150*a^2*m^2-12*a*m^3*y-24*a*m^3+2*m^4*r ≠ 0 := by
  intro hj
  have h2 : IsCoprime m 2 := ⟨1,-(m/2),by omega⟩
  have h16 : IsCoprime m 16 := h2.pow_right (n := 4)
  have ha : IsCoprime m (a^6) := hc.pow_right
  by_cases h : 3 ∣ m
  · obtain ⟨t,ht⟩ := h
    have hd : m ∣ 48*a^6 := by
      refine ⟨9*t^5*w-270*a*t^4*r+t^3*(60*a^2*r+270*a^2*y+108*a^2) -
        t^2*(180*a^3*x+60*a^3*y+150*a^3)+t*(45*a^4*j+30*a^4*x-40*a^4) +
        a^5*(74-4*j-3*n), ?_⟩
      rw [ht] at hz hj ⊢
      linarith only [hz,congrArg (fun e => 15*a^2*e) hj]
    have ht3 := h16.dvd_of_dvd_mul_left (show m ∣ 16*3 from ha.dvd_of_dvd_mul_right hd)
    exact (not_le.mpr hm) (Int.le_of_dvd (by decide : (0:ℤ) < 3) ht3)
  have hp : IsCoprime m 3 := by
    rcases (show m%3 = 1 ∨ m%3 = 2 by omega) with h' | h'
    · exact ⟨1,-(m/3),by omega⟩
    · exact ⟨-1,m/3+1,by omega⟩
  have hd : m ∣ 1296*a^6 := by
    refine ⟨m^5*w-90*a*m^4*r+m^3*(60*a^2*r+270*a^2*y+108*a^2) -
      m^2*(540*a^3*x+180*a^3*y+450*a^3)+m*(405*a^4*j+270*a^4*x-360*a^4) +
      a^5*(1998-108*j-81*n), ?_⟩
    linear_combination -hz+15*a^2*hj
  have h81 : IsCoprime m 81 := hp.pow_right (n := 4)
  have ht := h16.dvd_of_dvd_mul_left (show m ∣ 16*81 from ha.dvd_of_dvd_mul_right hd)
  have h1 := h81.dvd_of_dvd_mul_left (show m ∣ 81*1 by simpa using ht)
  have := Int.le_of_dvd (by decide : (0:ℤ) < 1) h1
  omega

-- The two consecutive moduli preclude a very small displacement.
lemma two_labels {n m a j x y : ℤ} (hn : 2^96*m^24 < n) (hm : 3 < m)
    (ha : 0 < a) (hb : 2*a < m)
    (hx : 2*(n-1)*x = 3*(j*(j-1)))
    (hy : (n-1)*(n-2)*y = 3*(j*(j-1)*(j-2))) :
    2500*m^6 < |2*m*j-2*a*n| := by
  let d := m*j-a*n
  have hm1 : 1 ≤ m := by omega
  have hm6 : m ≤ m^6 := by simpa using pow_le_pow_right₀ hm1 (by decide : 1 ≤ 6)
  have hm0 : 0 < m := by omega
  have hn0 : 2 < n := by
    have h := one_le_pow₀ hm1 (n := 24)
    omega
  by_contra! h
  rw [show 2*m*j-2*a*n = 2*d by unfold d; ring,abs_mul,abs_of_pos (by decide : (0:ℤ) < 2)] at h
  let W := 2048*m^6
  have hu := le_abs_self d
  have hl := neg_le_abs d
  have h₁ : n-1 ∣ 3*(d+a)*(d+a-m) := by
    refine ⟨2*m^2*x-3*a*m*(2*j-1)+3*a^2*(n-1), ?_⟩
    unfold d
    linear_combination -(m^2)*hx
  have h₂ : n-2 ∣ 3*(d+2*a)*(d+2*a-m)*(d+2*a-2*m) := by
    refine ⟨m^3*(n-1)*y-3*a*m^2*(3*j^2-6*j+2) +
      9*a^2*m*(n-2)*(j-1)-3*a^3*(n-2)^2, ?_⟩
    unfold d
    linear_combination -(m^3)*hy
  have ha₁ : |d+a| ≤ W := by unfold W; apply abs_le.mpr; omega
  have ha₂ : |d+a-m| ≤ W := by unfold W; apply abs_le.mpr; omega
  have hb₁ : |d+2*a| ≤ W := by unfold W; apply abs_le.mpr; omega
  have hb₂ : |d+2*a-m| ≤ W := by unfold W; apply abs_le.mpr; omega
  have hb₃ : |d+2*a-2*m| ≤ W := by unfold W; apply abs_le.mpr; omega
  have hW : 0 < W := by unfold W; positivity
  have ht : 3*W^3 < n-2 := by
    unfold W
    linarith only [hn,pow_le_pow_right₀ hm1 (by decide : 18 ≤ 24),one_le_pow₀ hm1 (n := 18)]
  have vanish {z q : ℤ} (hd : q ∣ z) (hsmall : |z| < q) : z = 0 := by
    by_contra hz
    exact (not_le.mpr hsmall) (Int.le_of_dvd (abs_pos.mpr hz) ((dvd_abs _ _).mpr hd))
  have he₁ := vanish h₁ (by
    rw [abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ) < 3)]
    have h' := mul_le_mul (mul_le_mul_of_nonneg_left ha₁ (by decide : (0:ℤ) ≤ 3))
      ha₂ (abs_nonneg _) (by positivity)
    linarith only [ht,h',pow_le_pow_right₀ (show 1 ≤ W from hW) (by decide : 2 ≤ 3)])
  have he₂ := vanish h₂ (by
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ) < 3)]
    have h' := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hb₁ (by decide : (0:ℤ) ≤ 3))
      hb₂ (abs_nonneg _) (by positivity)) hb₃ (abs_nonneg _) (by positivity)
    linarith only [ht,h'])
  simp only [mul_eq_zero] at he₁ he₂
  omega

set_option maxHeartbeats 2600000 in
lemma tail_second {n m c D : ℤ} (hn : 128 ≤ n) (hm : 0 ≤ m)
    (hc : |c| ≤ m) (hd : |D| ≤ m*n) :
    |(-36*c*D^3 -
        27*(3*c-m)*(3*c+m)*D^2*n +
        18*(21*c^2-m^2)*D^2 +
        144*c*(2*c-m)*(2*c+m)*D*n^2 +
        36*c*(c^2+7*m^2)*D*n -
        72*c*(11*c^2+m^2)*D -
        24*(2*c-m)*(2*c+m)*(3*c-m)*(3*c+m)*n^3 +
        6*(195*c^4+38*c^2*m^2+7*m^4)*n^2 -
        12*(132*c^4+77*c^2*m^2+7*m^4)*n +
        24*(57*c^4+13*c^2*m^2+2*m^4))| ≤ 10000*m^4*n^3 := by
  have T (i k d p : ℕ) := direction_term (by omega : 1 ≤ n) hm hc hd 4 i k d p 3
  have h0 : 0 ≤ m^4*n^3 := by positivity
  apply abs_le.mpr
  constructor <;> linarith only [h0,
    abs_le.mp (T 0 1 3 0 (by decide) (by decide)),
    abs_le.mp (T 1 2 2 0 (by decide) (by decide)),
    abs_le.mp (T 1 0 2 2 (by decide) (by decide)),
    abs_le.mp (T 0 2 2 0 (by decide) (by decide)),
    abs_le.mp (T 0 0 2 2 (by decide) (by decide)),
    abs_le.mp (T 2 3 1 0 (by decide) (by decide)),
    abs_le.mp (T 2 1 1 2 (by decide) (by decide)),
    abs_le.mp (T 1 3 1 0 (by decide) (by decide)),
    abs_le.mp (T 1 1 1 2 (by decide) (by decide)),
    abs_le.mp (T 0 3 1 0 (by decide) (by decide)),
    abs_le.mp (T 0 1 1 2 (by decide) (by decide)),
    abs_le.mp (T 3 4 0 0 (by decide) (by decide)),
    abs_le.mp (T 3 2 0 2 (by decide) (by decide)),
    abs_le.mp (T 3 0 0 4 (by decide) (by decide)),
    abs_le.mp (T 2 4 0 0 (by decide) (by decide)),
    abs_le.mp (T 2 2 0 2 (by decide) (by decide)),
    abs_le.mp (T 2 0 0 4 (by decide) (by decide)),
    abs_le.mp (T 1 4 0 0 (by decide) (by decide)),
    abs_le.mp (T 1 2 0 2 (by decide) (by decide)),
    abs_le.mp (T 1 0 0 4 (by decide) (by decide)),
    abs_le.mp (T 0 4 0 0 (by decide) (by decide)),
    abs_le.mp (T 0 2 0 2 (by decide) (by decide)),
    abs_le.mp (T 0 0 0 4 (by decide) (by decide))]

set_option maxHeartbeats 2600000 in
lemma tail_first {n m c D : ℤ} (hn : 128 ≤ n) (hm : 0 ≤ m)
    (hc : |c| ≤ m) (hd : |D| ≤ m*n) :
    |(72*c*(15*c^4-2*c^2*m^2+3*m^4)*D*n^3 -
        72*c*(c^2+m^2)*(27*c^2+5*m^2)*D*n^2 +
        144*c*(12*c^4+27*c^2*m^2+m^4)*D*n -
        288*c^3*(3*c^2+5*m^2)*D -
        36*(c-m)*(c+m)*(25*c^4-12*c^2*m^2+3*m^4)*n^4 +
        9*(c-m)*(c+m)*(433*c^4-242*c^2*m^2+65*m^4)*n^3 -
        18*(c-m)*(c+m)*(337*c^4-238*c^2*m^2+61*m^4)*n^2 +
        36*(c-m)*(c+m)*(107*c^4-98*c^2*m^2+23*m^4)*n -
        72*(c-m)^2*(c+m)^2*(11*c^2-3*m^2))| ≤ 75000*m^6*n^4 := by
  have T (i k d p : ℕ) := direction_term (by omega : 1 ≤ n) hm hc hd 6 i k d p 4
  have h0 : 0 ≤ m^6*n^4 := by positivity
  apply abs_le.mpr
  constructor <;> linarith only [h0,
    abs_le.mp (T 3 5 1 0 (by decide) (by decide)),
    abs_le.mp (T 3 3 1 2 (by decide) (by decide)),
    abs_le.mp (T 3 1 1 4 (by decide) (by decide)),
    abs_le.mp (T 2 5 1 0 (by decide) (by decide)),
    abs_le.mp (T 2 3 1 2 (by decide) (by decide)),
    abs_le.mp (T 2 1 1 4 (by decide) (by decide)),
    abs_le.mp (T 1 5 1 0 (by decide) (by decide)),
    abs_le.mp (T 1 3 1 2 (by decide) (by decide)),
    abs_le.mp (T 1 1 1 4 (by decide) (by decide)),
    abs_le.mp (T 0 5 1 0 (by decide) (by decide)),
    abs_le.mp (T 0 3 1 2 (by decide) (by decide)),
    abs_le.mp (T 4 6 0 0 (by decide) (by decide)),
    abs_le.mp (T 4 4 0 2 (by decide) (by decide)),
    abs_le.mp (T 4 2 0 4 (by decide) (by decide)),
    abs_le.mp (T 4 0 0 6 (by decide) (by decide)),
    abs_le.mp (T 3 6 0 0 (by decide) (by decide)),
    abs_le.mp (T 3 4 0 2 (by decide) (by decide)),
    abs_le.mp (T 3 2 0 4 (by decide) (by decide)),
    abs_le.mp (T 3 0 0 6 (by decide) (by decide)),
    abs_le.mp (T 2 6 0 0 (by decide) (by decide)),
    abs_le.mp (T 2 4 0 2 (by decide) (by decide)),
    abs_le.mp (T 2 2 0 4 (by decide) (by decide)),
    abs_le.mp (T 2 0 0 6 (by decide) (by decide)),
    abs_le.mp (T 1 6 0 0 (by decide) (by decide)),
    abs_le.mp (T 1 4 0 2 (by decide) (by decide)),
    abs_le.mp (T 1 2 0 4 (by decide) (by decide)),
    abs_le.mp (T 1 0 0 6 (by decide) (by decide)),
    abs_le.mp (T 0 6 0 0 (by decide) (by decide)),
    abs_le.mp (T 0 4 0 2 (by decide) (by decide)),
    abs_le.mp (T 0 2 0 4 (by decide) (by decide)),
    abs_le.mp (T 0 0 0 6 (by decide) (by decide))]

-- Subtract a multiple of the fourth moment to leave a term
-- divisible by D^2, together with terms of lower total degree.
set_option maxHeartbeats 6000000 in
lemma mixed_identity {n j x y r w : ℤ} (a m : ℤ)
    (hx : 2*(n-1)*x = 3*(j*(j-1)))
    (hy : (n-1)*(n-2)*y = 3*(j*(j-1)*(j-2)))
    (hr : 2*(n-1)^2*(n-2)*r = 3^2*(j*(j-1)*(j*(j-1)-2*(n-1))))
    (hw : (n-1)^3*(n-2)^2*w = 3^3*((n-2)*(j*(j-1)*(j*(j-1)-2*(n-1)))*
      (j*(j-1)+2*(n-1))-(n-1)*(j*(j-1)*(j-2))^2)) :
    let Z := m^6*w+90*a*(a-m)*m^4*r-90*a^2*(4*a-3*m)*m^3*y+
      270*a^3*(3*a-2*m)*m^2*x+27*(-3*a^4*(8*a-5*m)*m*j+
      a^5*(5*a-3*m)*n+2*a^2*(a-m)^2*(11*a^2-11*a*m+2*m^2))
    let J := 9*a^4*n+126*a^4-36*a^3*m*j-252*a^3*m+36*a^2*m^2*x +
      150*a^2*m^2-12*a*m^3*y-24*a*m^3+2*m^4*r
    let D := 2*m*j-2*a*n
    let c := m-2*a
    let U := -36*c*D^3 -
        27*(3*c-m)*(3*c+m)*D^2*n +
        18*(21*c^2-m^2)*D^2 +
        144*c*(2*c-m)*(2*c+m)*D*n^2 +
        36*c*(c^2+7*m^2)*D*n -
        72*c*(11*c^2+m^2)*D -
        24*(2*c-m)*(2*c+m)*(3*c-m)*(3*c+m)*n^3 +
        6*(195*c^4+38*c^2*m^2+7*m^4)*n^2 -
        12*(132*c^4+77*c^2*m^2+7*m^4)*n +
        24*(57*c^4+13*c^2*m^2+2*m^4)
    let V := 72*c*(15*c^4-2*c^2*m^2+3*m^4)*D*n^3 -
        72*c*(c^2+m^2)*(27*c^2+5*m^2)*D*n^2 +
        144*c*(12*c^4+27*c^2*m^2+m^4)*D*n -
        288*c^3*(3*c^2+5*m^2)*D -
        36*(c-m)*(c+m)*(25*c^4-12*c^2*m^2+3*m^4)*n^4 +
        9*(c-m)*(c+m)*(433*c^4-242*c^2*m^2+65*m^4)*n^3 -
        18*(c-m)*(c+m)*(337*c^4-238*c^2*m^2+61*m^4)*n^2 +
        36*(c-m)*(c+m)*(107*c^4-98*c^2*m^2+23*m^4)*n -
        72*(c-m)^2*(c+m)^2*(11*c^2-3*m^2)
    64*((n-1)^3*(n-2)^2)*Z-48*D*(6*c*n-D)*((n-1)^2*(n-2))*J =
      3*(D^2*U+V) := by
  intro Z J D c U V
  unfold Z J V U D c
  linear_combination 64*m^6*hw +
    (2880*a*(a-m)*(n-1)*(n-2)-48*(2*m*j-2*a*n)*(6*(m-2*a)*n-(2*m*j-2*a*n)))*m^4*hr +
    (-5760*a^2*(4*a-3*m)*(n-1)*(n-2) +
      576*(2*m*j-2*a*n)*(6*(m-2*a)*n-(2*m*j-2*a*n))*a)*(n-1)*m^3*hy +
    (8640*a^3*(3*a-2*m)*(n-1)*(n-2) -
      864*(2*m*j-2*a*n)*(6*(m-2*a)*n-(2*m*j-2*a*n))*a^2)*(n-1)*(n-2)*m^2*hx

lemma mixed_size {D c J n m U V : ℤ} (hn : 128 ≤ n) (hm : 3 < m)
    (hc : 1 ≤ c) (hJ : J ≠ 0)
    (hD : 2500*m^6 < |D|) (ht : 1000*m^4*|D| ≤ n)
    (hu : |U| ≤ 10000*m^4*n^3) (hv : |V| ≤ 75000*m^6*n^4)
    (he : -(48*D*(6*c*n-D)*((n-1)^2*(n-2))*J) = 3*(D^2*U+V)) : False := by
  have hn0 : 0 < n := by omega
  have hm0 : 0 < m := by omega
  have hq : n^3 ≤ 2*((n-1)^2*(n-2)) := by
    have h := pow_le_pow_left₀ (show 0 ≤ 7*n by positivity) (show 7*n ≤ 8*(n-2) by omega) 3
    have h' := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (show 0 ≤ n-2 by omega) (show n-2 ≤ n-1 by omega) 2)
      (show 0 ≤ n-2 by omega)
    linarith only [h,h',show 0 ≤ n^3 by positivity]
  have hq0 : 0 ≤ (n-1)^2*(n-2) := mul_nonneg (sq_nonneg _) (by omega)
  have hd : D ≤ n := by
    have h := mul_le_mul_of_nonneg_right (one_le_pow₀ (by omega : 1 ≤ m) (n := 4)) (abs_nonneg D)
    linarith only [ht,h,le_abs_self D,abs_nonneg D]
  have hh : 5*n ≤ 6*c*n-D := by
    linarith only [hd,mul_le_mul_of_nonneg_right hc hn0.le]
  have hh0 : 0 ≤ 6*c*n-D := by omega
  have hx : 120*|D| *n^4 ≤ |48*D*(6*c*n-D)*((n-1)^2*(n-2))*J| := by
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg hq0,abs_of_nonneg hh0,
      abs_of_pos (by decide : (0:ℤ) < 48)]
    have hg : 1 ≤ |J| := abs_pos.mpr hJ
    apply le_trans _ (le_mul_of_one_le_right (by positivity) hg)
    have h := mul_le_mul hh hq (show 0 ≤ n^3 by positivity) hh0
    linarith only [mul_le_mul_of_nonneg_left h (abs_nonneg D)]
  have hy := congrArg (fun a : ℤ => |a|) he
  rw [abs_neg,abs_mul (3:ℤ),abs_of_pos (by decide : (0:ℤ) < 3)] at hy
  have hs : |D^2*U+V| ≤ |D|^2*(10000*m^4*n^3)+75000*m^6*n^4 := by
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_pow]
    exact add_le_add (mul_le_mul_of_nonneg_left hu (sq_nonneg _)) hv
  have hsq := mul_le_mul_of_nonneg_right ht (show 0 ≤ |D| *n^3 by positivity)
  have hf := mul_lt_mul_of_pos_right hD (by positivity : 0 < n^4)
  linarith only [hx,hy,hs,hsq,hf]

lemma odd_near {n j x y r w a m : ℤ} (hn : 128 ≤ n) (ht : 2^96*m^24 < n)
    (hm : 3 < m) (ho : m%2 = 1) (hc : IsCoprime m a) (ha : 0 < a) (hb : 2*a < m)
    (hs : 1000*m^4*|2*m*j-2*a*n| ≤ n)
    (hd : |2*m*j-2*a*n| ≤ m*n)
    (hx : 2*(n-1)*x = 3*(j*(j-1)))
    (hy : (n-1)*(n-2)*y = 3*(j*(j-1)*(j-2)))
    (hr : 2*(n-1)^2*(n-2)*r = 3^2*(j*(j-1)*(j*(j-1)-2*(n-1))))
    (hw : (n-1)^3*(n-2)^2*w = 3^3*((n-2)*(j*(j-1)*(j*(j-1)-2*(n-1)))*
      (j*(j-1)+2*(n-1))-(n-1)*(j*(j-1)*(j-2))^2)) :
    let Z := m^6*w+90*a*(a-m)*m^4*r-90*a^2*(4*a-3*m)*m^3*y+
      270*a^3*(3*a-2*m)*m^2*x+27*(-3*a^4*(8*a-5*m)*m*j+
      a^5*(5*a-3*m)*n+2*a^2*(a-m)^2*(11*a^2-11*a*m+2*m^2))
    Z ≠ 0 := by
  intro Z hz
  let J := 9*a^4*n+126*a^4-36*a^3*m*j-252*a^3*m+36*a^2*m^2*x +
      150*a^2*m^2-12*a*m^3*y-24*a*m^3+2*m^4*r
  let D := 2*m*j-2*a*n
  let c := m-2*a
  let U := -36*c*D^3 -
        27*(3*c-m)*(3*c+m)*D^2*n +
        18*(21*c^2-m^2)*D^2 +
        144*c*(2*c-m)*(2*c+m)*D*n^2 +
        36*c*(c^2+7*m^2)*D*n -
        72*c*(11*c^2+m^2)*D -
        24*(2*c-m)*(2*c+m)*(3*c-m)*(3*c+m)*n^3 +
        6*(195*c^4+38*c^2*m^2+7*m^4)*n^2 -
        12*(132*c^4+77*c^2*m^2+7*m^4)*n +
        24*(57*c^4+13*c^2*m^2+2*m^4)
  let V := 72*c*(15*c^4-2*c^2*m^2+3*m^4)*D*n^3 -
        72*c*(c^2+m^2)*(27*c^2+5*m^2)*D*n^2 +
        144*c*(12*c^4+27*c^2*m^2+m^4)*D*n -
        288*c^3*(3*c^2+5*m^2)*D -
        36*(c-m)*(c+m)*(25*c^4-12*c^2*m^2+3*m^4)*n^4 +
        9*(c-m)*(c+m)*(433*c^4-242*c^2*m^2+65*m^4)*n^3 -
        18*(c-m)*(c+m)*(337*c^4-238*c^2*m^2+61*m^4)*n^2 +
        36*(c-m)*(c+m)*(107*c^4-98*c^2*m^2+23*m^4)*n -
        72*(c-m)^2*(c+m)^2*(11*c^2-3*m^2)
  have hJ : J ≠ 0 := odd_direction_pair hm ho hc hz
  have he : 64*((n-1)^3*(n-2)^2)*Z-48*D*(6*c*n-D)*((n-1)^2*(n-2))*J =
      3*(D^2*U+V) := mixed_identity a m hx hy hr hw
  rw [hz,mul_zero,zero_sub] at he
  have hm0 : 0 ≤ m := by omega
  have hc' : |c| ≤ m := abs_le.mpr (by unfold c; omega)
  exact mixed_size hn hm (by unfold c; omega : 1 ≤ c) hJ (two_labels ht hm ha hb hx hy) hs
    (tail_second hn hm0 hc' hd) (tail_first hn hm0 hc' hd) he

lemma odd_far {n m D : ℤ} (ht : 2^96*m^24 < n) (hm : 3 < m)
    (h : 7*m*|D|^5+400*m^5*n^3*(|D|+m) < n^4) :
    1000*m^4*|D| ≤ n := by
  by_contra! hf
  have hm0 : 0 < m := by omega
  have hn : 0 < n := lt_trans (by positivity) ht
  have hx : (1000*m^4)^5 ≤ n := by
    linarith only [ht,pow_le_pow_right₀ (by omega : 1 ≤ m) (by decide : 20 ≤ 24),
      show 0 ≤ m^20 by positivity]
  have hd : n^4 < |D|^5 := by
    apply lt_of_mul_lt_mul_left _ hn.le
    linarith only [pow_lt_pow_left₀ hf hn.le (by decide : 5 ≠ 0),
      mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ |D|^5)]
  linarith only [hd,h,mul_le_mul_of_nonneg_right hm.le (show 0 ≤ |D|^5 by positivity),
    show 0 ≤ |D|^5 by positivity,show 0 ≤ m^5*n^3*(|D|+m) by positivity]

lemma direction_size {n Z c m D L U V : ℤ}
    (hn : 128 ≤ n) (hc : |c| ≤ m)
    (hd : |D| ≤ m*n) (hl : 0 ≤ L)
    (hz : 2 ≤ |Z|) (hu : |U| ≤ 400*m^5*n^4) (hv : |V| ≤ 400*m^6*n^4)
    (he : (n-1)^3*(n-2)^2*Z = L^3*((6*c*n-D)*D^5+D*U+V)) :
    n^4 ≤ L^3*(7*m*|D|^5+400*m^5*n^3*(|D|+m)) := by
  have hn0 : 0 < n := by omega
  have hb : n^5 ≤ 2*((n-1)^3*(n-2)^2) := by
    have h := pow_le_pow_left₀ (show 0 ≤ 7*n by positivity) (show 7*n ≤ 8*(n-2) by omega) 5
    have h' := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (show 0 ≤ n-2 by omega) (show n-2 ≤ n-1 by omega) 3) (sq_nonneg (n-2))
    linarith only [h,h',show 0 ≤ n^5 by positivity]
  have hq : 0 ≤ (n-1)^3*(n-2)^2 := by
    have : 0 ≤ n-1 := by omega
    positivity
  have hx : n^5 ≤ L^3*|(6*c*n-D)*D^5+D*U+V| := by
    have h := congrArg (fun t : ℤ => |t|) he
    rw [abs_mul,abs_of_nonneg hq,abs_mul (L^3),abs_of_nonneg (by positivity : 0 ≤ L^3)] at h
    rw [← h]
    linarith only [hb,mul_le_mul_of_nonneg_left hz hq]
  have hs : |(6*c*n-D)*D^5+D*U+V| ≤
      7*m*n*|D|^5+|D| *(400*m^5*n^4)+400*m^6*n^4 := by
    apply le_trans (abs_add_le _ _)
    refine add_le_add (le_trans (abs_add_le _ _) (add_le_add (direction_lead hc hn0.le hd) ?_)) hv
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  apply le_of_mul_le_mul_left _ hn0
  linarith only [hx,mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ L^3)]

set_option maxHeartbeats 3600000 in
lemma direction_bound {n j L x y r : ℤ}
    (hn : 128 ≤ n) (hn4 : 4 ∣ n) (hj0 : 0 ≤ j) (hj : 2*j ≤ n)
    (hl : 0 ≤ L) (hL : L%2 = 1)
    (hx : 2*(n-1)*x = L*(j*(j-1)))
    (hy : (n-2)*y = 2*x*(j-2)) (hr : (n-2)*r = 2*x*(x-L))
    {a m : ℤ} (ha : ((L=1 ∨ L=3) ∧ ∃ p, a=2*p ∧ 0 < p ∧ 2*p < m ∧ 3 < m ∧ m%2=1 ∧
        IsCoprime m p ∧ 2^96*m^24 < n) ∨ a%2 = 1 ∨ a = 2 ∧ m = 3 ∧ (L = 1 ∨ L = 3 ∧ 3 ∣ y) ∧ 0 < j ∧
      ((∃ h : ℕ, ∃ v : ℤ, 0 < v ∧ v%2 = 1 ∧ v ∣ j ∧ n = 2^h*v) ∨ 3 ∣ n)) (ha0 : 0 ≤ a) (hm : a ≤ m) :
    let D := 2*m*j-a*n
    n^4 ≤ L^3*(7*m*|D|^5+400*m^5*n^3*(|D|+m)) := by
  let w := 4*r*(x+L)-L*y^2
  let b := 2*m
  let Z := b^6*w+30*a*(a-b)*b^4*L*r-10*a^2*(4*a-3*b)*b^3*L^2*y +
      30*a^3*(3*a-2*b)*b^2*L^2*x+L^3*(-3*a^4*(8*a-5*b)*b*j +
        a^5*(5*a-3*b)*n+2*a^2*(a-b)^2*(11*a^2-11*a*b+2*b^2))
  let D := b*j-a*n
  let c := m-a
  let U := -5*(3*c-m)*(3*c+m)*D^3*n +
        2*(15*c^2-m^2)*D^3 +
        20*c*(c-m)*(c+m)*D^2*n^2 +
        8*c*(10*c^2+m^2)*D^2*n -
        80*c^3*D^2 -
        4*(15*c^4+m^4)*D*n^3 +
        (165*c^4+78*c^2*m^2+13*m^4)*D*n^2 -
        12*(25*c^4+5*c^2*m^2+2*m^4)*D*n +
        12*(15*c^4+m^4)*D +
        8*c*(c-m)*(c+m)*(3*c-m)*(3*c+m)*n^4 -
        2*c*(117*c^4-194*c^2*m^2+13*m^4)*n^3 +
        16*c*(15*c^4-50*c^2*m^2+3*m^4)*n^2 +
        8*c*(3*c^4+80*c^2*m^2-3*m^4)*n -
        32*c^3*(3*c^2+5*m^2)
  let V := -4*(c-m)*(c+m)*(25*c^4-12*c^2*m^2+3*m^4)*n^4 +
        (c-m)*(c+m)*(433*c^4-242*c^2*m^2+65*m^4)*n^3 -
        2*(c-m)*(c+m)*(337*c^4-238*c^2*m^2+61*m^4)*n^2 +
        4*(c-m)*(c+m)*(107*c^4-98*c^2*m^2+23*m^4)*n -
        8*(c-m)^2*(c+m)^2*(11*c^2-3*m^2)
  have hm0 : 0 ≤ m := by omega
  have hc : |c| ≤ m := abs_le.mpr (by unfold c; omega)
  have hd : |D| ≤ m*n := by
    unfold D b
    apply abs_le.mpr
    have hn0 : 0 ≤ n := by omega
    constructor
    · linarith only [mul_le_mul_of_nonneg_right hm hn0, mul_nonneg hm0 hj0]
    · linarith only [mul_le_mul_of_nonneg_left hj hm0,mul_nonneg ha0 hn0]
  obtain ⟨hy',hr',hw⟩ := clear_moments hx hy hr
  change n^4 ≤ L^3*(7*m*|D|^5+400*m^5*n^3*(|D|+m))
  by_contra! hbad
  have hgap : 2 ≤ |Z| := by
    rcases ha with ⟨hL',p,rfl,hp,hpm,hm',ho,hco,ht⟩ | ho | ⟨rfl,rfl,hsc,hj',hs⟩
    · change (n-1)^3*(n-2)^2*w = _ at hw
      have h0 := le_abs_self Z
      have h1 := neg_le_abs Z
      have hs : 1000*m^4*|D| ≤ n := by
        apply odd_far ht hm'
        have hl1 : 1 ≤ L^3 := one_le_pow₀ (by omega)
        have ht' := mul_le_mul_of_nonneg_right hl1
          (show 0 ≤ 7*m*|D|^5+400*m^5*n^3*(|D|+m) by positivity)
        linarith only [ht',hbad,show 0 ≤ 400*m^5*n^3*(|D|+m) by positivity,
          show 0 ≤ m*|D|^5 by positivity,hm']
      rcases hL' with rfl | rfl
      · have hz := odd_near (x := 3*x) (y := 3*y) (r := 9*r) (w := 27*w) hn ht hm' ho hco hp hpm hs hd
          (by linear_combination 3*hx) (by linear_combination 3*hy')
          (by linear_combination 9*hr') (by linear_combination 27*hw)
        have he : Z*27 = 64*(m^6*(27*w)+90*p*(p-m)*m^4*(9*r)-90*p^2*(4*p-3*m)*m^3*(3*y)+
            270*p^3*(3*p-2*m)*m^2*(3*x)+27*(-3*p^4*(8*p-5*m)*m*j+
            p^5*(5*p-3*m)*n+2*p^2*(p-m)^2*(11*p^2-11*p*m+2*m^2))) := by
          unfold Z b; ring
        dsimp only at hz
        omega
      · have hz := odd_near (w := w) hn ht hm' ho hco hp hpm hs hd hx hy' hr' hw
        have he : Z = 64*(m^6*w+90*p*(p-m)*m^4*r-90*p^2*(4*p-3*m)*m^3*y+
            270*p^3*(3*p-2*m)*m^2*x+27*(-3*p^4*(8*p-5*m)*m*j+
            p^5*(5*p-3*m)*n+2*p^2*(p-m)^2*(11*p^2-11*p*m+2*m^2))) := by
          unfold Z b; ring
        dsimp only at hz
        omega
    · exact parity_distance hL hn4 ho m j x y r w
    · change (n-1)^3*(n-2)^2*w = _ at hw
      have hl' := le_abs_self Z
      have hr'' := neg_le_abs Z
      rcases hsc with rfl | ⟨rfl,⟨t,ht⟩⟩
      · have h1 := third_nonzero (x := 3*x) (r := 9*r) (w := 27*w) (y := y) hs hn hn4 hj' hj
          (by linear_combination 3*hx) (by linear_combination hy') (by linear_combination 9*hr')
          (by linear_combination 27*hw)
        have he : Z = 64*(27*(27*w)-540*(9*r)+1350*y-270*(3*x)+63*j-4*n-32) := by
          unfold Z b; ring
        omega
      · have h1 := third_nonzero (w := w) (y := t) hs hn hn4 hj' hj hx
          (by rw [ht] at hy'; linarith only [hy']) hr' hw
        have he : Z = 1728*(27*w-540*r+1350*t-270*x+63*j-4*n-32) := by
          unfold Z b; rw [ht]; ring
        omega
  apply not_le.mpr hbad
  exact direction_size (Z := Z) (U := U) (V := V) hn hc hd hl
    hgap
    (direction_var hn hm0 hc hd) (direction_const hn hm0 hc hd)
    (direction_identity a m hx hy' hr' hw)

lemma rational_exclusion {N j x y r L a m : ℕ}
    (hn : 64 ≤ N) (hev : Even N) (hj : j ≤ N) (hL : Odd L)
    (hx : j^2*L+2*x = 4*N*x+L*j)
    (hy : x*j+y = N*y+2*x) (hr : x^2+r = N*r+L*x)
    (ha : ((L = 1 ∨ L = 3) ∧ (∃ p, a=2*p ∧ 0 < p ∧ 2*p < m ∧ 3 < m ∧ Odd m ∧ m.Coprime p ∧ 2^96*m^24 < 2*N)) ∨ Odd a ∨ a = 2 ∧ m = 3 ∧ (L = 1 ∨ L = 3 ∧ 3 ∣ y) ∧ (0 < j ∧ ((∃ h v : ℕ, 0 < v ∧ Odd v ∧ v ∣ j ∧ 2*N = 2^h*v) ∨ 3 ∣ 2*N))) (hm : a ≤ m) :
    let D := ((m : ℤ)*j-a*N).natAbs
    N^4 ≤ L^3*(14*m*D^5+200*m^5*N^3*(2*D+m)) := by
  intro D
  obtain ⟨l,hL⟩ := hL
  have hnew : (((L:ℤ)=1 ∨ (L:ℤ)=3) ∧ ∃ p : ℤ, (a:ℤ)=2*p ∧ 0 < p ∧ 2*p < (m:ℤ) ∧ 3 < (m:ℤ) ∧
        (m:ℤ)%2=1 ∧ IsCoprime (m:ℤ) p ∧ 2^96*(m:ℤ)^24 < 2*(N:ℤ)) ∨ (a:ℤ)%2 = 1 ∨ (a:ℤ) = 2 ∧ (m:ℤ) = 3 ∧ ((L:ℤ) = 1 ∨ (L:ℤ) = 3 ∧ 3 ∣ (y:ℤ)) ∧ 0 < (j:ℤ) ∧
      ((∃ h : ℕ, ∃ v : ℤ, 0 < v ∧ v%2 = 1 ∧ v ∣ (j:ℤ) ∧ 2*(N:ℤ) = 2^h*v) ∨ 3 ∣ 2*(N:ℤ)) := by
    rcases ha with ⟨hh,p,eq,hp,hpm,hm',⟨k,hk⟩,hco,ht⟩ | ha
    · left
      exact ⟨by omega,p,by omega,by omega,by omega,by omega,by omega,hco.isCoprime,by exact_mod_cast ht⟩
    right
    rcases ha with ⟨k,hk⟩ | ⟨ha,hm',hl,hj',hs⟩
    · left; omega
    right
    refine ⟨by omega, by omega, by exact_mod_cast hl, by omega, ?_⟩
    rcases hs with ⟨h,v,hv,⟨k,hk⟩,hd,hv'⟩ | h
    · left
      exact ⟨h,v,by omega,by omega,by exact_mod_cast hd,by exact_mod_cast hv'⟩
    · right; exact_mod_cast h
  obtain ⟨p,hp⟩ := hev
  have hd : |2*(m : ℤ)*j-a*(2*N)| = 2*(D : ℤ) := by
    rw [show 2*(m : ℤ)*j-a*(2*N) = 2*((m : ℤ)*j-a*N) by ring,
      abs_mul,abs_of_pos (by decide : (0:ℤ) < 2)]
    simp [D]
  zify at hx hy hr
  have ht := direction_bound (n := 2*(N : ℤ)) (j := j) (L := L) (x := x)
    (y := y) (r := r) (a := a) (m := m) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by linarith only [hx]) (by linarith only [hy]) (by linarith only [hr])
    hnew (by omega) (by omega)
  dsimp only at ht
  rw [hd] at ht
  zify
  linarith only [ht]

lemma ordinary_direction {P N R : ℕ}
    (hf : A*B+1 = N) (hR : A*R+P = B*P^2)
    (hj : K*A+2*(P*B) ≤ N)
    (hj2 : 4*N*(P*B)+K*A = (K*A+2*(P*B))^2)
    (hN : 64 ≤ N) (hev : Even N) {a m : ℕ} (ho : (∃ p, a=2*p ∧ 0 < p ∧ 2*p < m ∧ 3 < m ∧ Odd m ∧ m.Coprime p ∧ 2^96*m^24 < 2*N) ∨ Odd a ∨ a = 2 ∧ m = 3 ∧ (0 < (K*A+2*(P*B)) ∧ ((∃ h v : ℕ, 0 < v ∧ Odd v ∧ v ∣ (K*A+2*(P*B)) ∧ 2*N = 2^h*v) ∨ 3 ∣ 2*N))) (hle : a ≤ m) :
    let D := ((m : ℤ)*(↑(K*A+2*(P*B)))-a*N).natAbs
    N^4 ≤ 14*m*D^5+200*m^5*N^3*(2*D+m) := by
  have hrr : (P*B)^2+R = N*R+1*(P*B) := by
    rw [←hf]
    symm
    linear_combination B*hR
  have hy : P*B*(K*A+2*(P*B))+(2*R+K*P) = N*(2*R+K*P)+2*(P*B) := by
    linear_combination 2*hrr+K*P*hf
  have hx : (K*A+2*(P*B))^2*1+2*(P*B) = 4*N*(P*B)+1*(K*A+2*(P*B)) := by
    rw [←hj2]; ring
  simpa only [one_pow,one_mul] using rational_exclusion hN hev hj (show Odd 1 from ⟨0,rfl⟩)
    hx hy hrr (ho.imp (fun h => ⟨Or.inl rfl,h⟩)
      (fun hh => hh.imp_right fun h => ⟨h.1,h.2.1,Or.inl rfl,h.2.2⟩)) hle

lemma column_size {P N : ℕ} (hf : A*B+1 = N) (hC : K*A = s*B^2+1)
    (ha : A = s*B+v*d+2*P)
    (hd : (v*d)^2+s*(2*A*B+1) = A^2) :
    N*(P*B) < (K*A)^2 ∧ K*A+2*(P*B) = N-v*B*d ∧
      4*N*(P*B)+K*A = (K*A+2*(P*B))^2 := by
  let j := K*A+2*(P*B)
  have hj : j+v*B*d = N := by unfold j; rw [hC,←hf,ha]; ring
  have he : (v*B*d)^2+K*A*(2*A*B+1) = N^2 := by
    calc
      _ = ((v*d)^2+s*(2*A*B+1))*B^2+(2*A*B+1) := by rw [hC]; ring
      _ = _ := by rw [hd,←hf]; ring
  have hj' : j^2+2*N*(v*B*d) = N^2+(v*B*d)^2 := by rw [←hj]; ring
  have he' : 4*N*(P*B)+K*A = j^2 := by
    have hN := congrArg (fun n => 2*N*n) hj
    have hnf := congrArg (fun n => 2*(K*A)*n) hf
    unfold j at hN
    linarith only [hN,hnf,he,hj']
  have hpos : 0 < K*A := by omega
  have hl : 4*(P*B) < j := by
    apply Nat.lt_of_mul_lt_mul_right (a := j)
    have h := Nat.mul_le_mul_right (4*(P*B)) (show j ≤ N by omega)
    linarith only [he',h,hpos]
  have ht : j < 2*(K*A) := by unfold j at *; omega
  refine ⟨?_,by unfold j at *; omega,he'⟩
  have := Nat.pow_lt_pow_left ht (by decide : 2 ≠ 0)
  linarith only [he',this,hpos]

lemma edge_bound {P Z w N : ℕ} (hK : 0 < K) (hb : 0 < B) (hw : 0 < w)
    (hz : 0 < Z) (hzp : Z ≤ P)
    (hf : A*B+1 = N) (hC : K*A = s*B^2+1)
    (hp : 4*P = K*s+4*Z)
    (hw' : 4*(Z*B) = 4*(K*P)+K*Z+w)
    (he : s*Z*B^2+Z = K*P*s*B+K*P^2)
    (hc : N*(P*B) < (K*A)^2) :
    N^14 < 2^41*(K*A)^17 ∧ N^19 < 2^68*(K*A)^23 ∧
      ∃ R, A*R+P = B*P^2 := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (by omega : K*P ≤ Z*B)
  have hwr : K*Z+w = 4*r := by omega
  have hr0 : 0 < r := by omega
  have hx : 0 < P*B := mul_pos (lt_of_lt_of_le hz hzp) hb
  have h₁ : s*B*r+Z = K*P^2 := by
    apply Nat.add_left_cancel (n := K*P*s*B)
    calc
      _ = s*B*(K*P+r)+Z := by ring
      _ = s*Z*B^2+Z := by rw [← hr]; ring
      _ = _ := he
  have h₂ : A*r+P = B*P^2 := by
    apply Nat.eq_of_mul_eq_mul_left hK
    calc
      _ = K*A*r+K*P := by ring
      _ = s*B^2*r+(K*P+r) := by rw [hC]; ring
      _ = B*(s*B*r+Z) := by rw [← hr]; ring
      _ = _ := by rw [h₁]; ring
  have hn : N*r ≤ (P*B)^2 := by
    have hle : r ≤ B*P := by
      have := Nat.mul_le_mul_right B hzp
      rw [mul_comm B]; omega
    calc
      _ = B*(A*r)+r := by rw [←hf]; ring
      _ ≤ B*(A*r)+B*P := Nat.add_le_add_left hle _
      _ = _ := by rw [←mul_add,h₂]; ring
  obtain ⟨h3,h4⟩ := moment_input hp hr hwr he
  obtain ⟨h14,h19⟩ := moment_size hw hr0 hx (by omega) h3 h4 hn hc
  exact ⟨h14,h19,r,h₂⟩

-- There is a second useful scale at the other end of the interval.
-- If M = lB - 2K, reducing K A = s B² + l modulo K gives
-- K | s M² + l³. The lower bound below works for either value of l.
lemma midpoint {l M N e : ℕ} (hs : 0 < s) (hK : 0 < K) (hB : 0 < B)
    (hM : 0 < M) (hm : M+2*K = l*B)
    (hN : A*B+1 = N) (hr : K*A = s*B^2+l)
    (he : M*N^2+3*K*N = l*B*e^2+K) :
    N^5 < (1+l^3)*l^3*e^6 := by
  have hN0 : 0 < N := by omega
  have hk : K ∣ s*M^2+l^3 := by
    have hev : s*M^2+l^3+K*(4*s*(M+K)) = K*A*l^2 := by
      calc
        _ = s*(M+2*K)^2+l^3 := by ring
        _ = _ := by rw [hm,hr]; ring
    exact (Nat.dvd_add_iff_left (dvd_mul_right K (4*s*(M+K)))).mpr
      (hev.symm ▸ dvd_mul_of_dvd_left (dvd_mul_right K A) _)
  have hle : K ≤ (1+l^3)*(s*M^3) := by
    apply le_trans (Nat.le_of_dvd (by positivity) hk)
    rw [add_mul,one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM (by decide)))
      (Nat.le_mul_of_pos_right _ (by positivity))
  have hgt : s*B^3 < K*N := by
    calc
      _ < s*B^3+(l*B+K) := Nat.lt_add_of_pos_right (by positivity)
      _ = (s*B^2+l)*B+K := by ring
      _ = _ := by rw [←hr,←hN]; ring
  have hb3 : B^3 < (1+l^3)*M^3*N := by
    apply Nat.lt_of_mul_lt_mul_left (a := s)
    calc
      _ < K*N := hgt
      _ ≤ (1+l^3)*(s*M^3)*N := Nat.mul_le_mul_right _ hle
      _ = _ := by ring
  have he' : M*N^2 ≤ l*B*e^2 := by
    have : K ≤ K*N := Nat.le_mul_of_pos_right _ hN0
    rw [mul_assoc 3 K] at he
    omega
  apply Nat.lt_of_mul_lt_mul_right (a := B^3)
  calc
    _ < N^5*((1+l^3)*M^3*N) := Nat.mul_lt_mul_of_pos_left hb3 (by positivity)
    _ = (1+l^3)*(M*N^2)^3 := by ring
    _ ≤ (1+l^3)*(l*B*e^2)^3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he' _)
    _ = _ := by ring

-- For a putative column j = Hv - vBd of row n = 2Hv, both endpoint estimates
-- also hold for C = k v^2 A, the smaller integral parameter.
lemma column_bounds (hv : Odd v) (hk : 0 < k) (hs : 0 < s)
    (hp : (k % 2 = 1 ∧ 8 ∣ s) ∨ (4 ∣ k ∧ s % 2 = 1))
    (hf : A*B+1 = H*v) (hb : 2*(k*v^2) < B)
    (hr : k*v^2*A = s*B^2+1)
    (hg : k*A^3 = s*H^2+d^2) :
    let N := H*v
    let C := k*v^2*A
    N^14 < 2^41*C^17 ∧ N^19 < 2^68*C^23 ∧ N^5 < 2*(N^2+C-2*N*C)^3 ∧
    N^14 < 2^41*(N-v*B*d)^17 ∧ N^19 < 2^68*(N-v*B*d)^23 ∧
    N^5 < 2*(v*B*d)^6 ∧
    ∀ a m : ℕ, 64 ≤ N → Even N →
      ((∃ p, a=2*p ∧ 0 < p ∧ 2*p < m ∧ 3 < m ∧ Odd m ∧ m.Coprime p ∧ 2^96*m^24 < 2*N) ∨ Odd a ∨ a = 2 ∧ m = 3 ∧ (0 < (N-v*B*d) ∧ ((∃ h q : ℕ, 0 < q ∧ Odd q ∧ q ∣ (N-v*B*d) ∧ 2*N = 2^h*q) ∨ 3 ∣ 2*N))) → a ≤ m →
      let D := ((m : ℤ)*↑(N-v*B*d)-a*N).natAbs
      N^4 ≤ 14*m*D^5+200*m^5*N^3*(2*D+m) := by
  let N := H*v
  let K := k*v^2
  let C := K*A
  let M := B-2*K
  let e := v*B*d
  have hv0 := hv.pos
  have hK : 0 < K := by unfold K; positivity
  have hm : M+2*K = B := Nat.sub_add_cancel hb.le
  have hM : 0 < M := Nat.sub_pos_of_lt hb
  have hB : 0 < B := by omega
  have hpell : M*N^2+3*K*N = 1*B*e^2+K := by
    have h := reciprocal hf hr hg hm
    unfold N K e
    linear_combination v^2*h
  have hc : N^5 < 2*e^6 := midpoint hs hK hB hM (by rw [hm, one_mul]) hf hr hpell
  have hd := defect hf hr hg
  have hsquare : N^2+C-2*N*C = e^2 := by
    have he : N^2+C = e^2+2*N*C := by
      unfold N C e K
      rw [←hf,hr]
      symm
      linear_combination (B^2)*hd
    rw [he, Nat.add_sub_cancel]
  obtain ⟨z,hz0,he,hz⟩ := small_shift hv hk hs hp hf hb hr hg
  obtain ⟨u,hu⟩ := dvd_mul_of_dvd_left (four_ks hp) v
  have hq := quad hu rfl hr he hz
  obtain ⟨_,_,_,_,T,_,ht0,_,hT,_,_⟩ := z_bounds hu hk hv0 hs hz0 hq
  let P := v*(u+z)
  let Z := v*z
  have hA : A = s*B+v*d+2*P := by
    rw [(shift_product hu rfl he hz).1]
    unfold P; ring
  obtain ⟨hx,hj',hj2⟩ := column_size hf hr hA hd
  have hj : K*A ≤ N-v*B*d := by rw [←hj']; exact Nat.le_add_right _ _
  have hP : 4*P = K*s+4*Z := by
    unfold P K Z
    rw [show k*v^2*s = k*s*v*v by ring,hu]; ring
  have hw : 4*(Z*B) = 4*(K*P)+K*Z+v*T := by
    unfold P K Z
    linear_combination v*hT
  have heq : s*Z*B^2+Z = K*P*s*B+K*P^2 := by
    unfold P Z K
    linear_combination v*hq
  obtain ⟨hcol,hcol3,R,hR⟩ :=
    edge_bound hK hB (mul_pos hv0 ht0) (mul_pos hv0 hz0) (Nat.mul_le_mul_left _ (by omega : z ≤ u+z))
      hf hr hP hw heq hx
  refine ⟨hcol, hcol3, by rw [hsquare, ←pow_mul]; exact hc,
    hcol.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj _)),
    hcol3.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj _)),hc,?_⟩
  intro a m hN hev
  rw [←hj']
  exact ordinary_direction hf hR (by rw [hj']; exact Nat.sub_le _ _) hj2 hN hev

-- The two divisibilities used here hold before separating the square
-- and triple-square cases. The factor of three is retained in the moments.
lemma extract_moments {N j : ℕ} (hj : 4 ≤ j) (hn : j ≤ N)
    (h1 : 2*N-1 ∣ 3*j*(2*N-j))
    (h2 : (2*N-1)*(2*N-2) ∣ j*(j-1)*(j-2)) :
    ∃ x t : ℕ, 0 < t ∧
      3*j*(j-1) = 2*(2*(N-1)+1)*x ∧
      x*(j-2) = (N-1)*(3*t) := by
  let D := 2*(N-1)+1
  have hD : 2*N-1 = D := by unfold D; omega
  have hd : D ∣ 3*j*(j-1) := by
    rw [hD] at h1
    apply (Nat.dvd_add_iff_right h1).mpr
    rw [← mul_add, show 2*N-j+(j-1) = D by omega]
    exact dvd_mul_left _ _
  have he : 2 ∣ 3*j*(j-1) := by
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h) _) _
    · exact dvd_mul_of_dvd_right (by omega : 2 ∣ j-1) _
  have ho : Odd D := ⟨N-1,rfl⟩
  obtain ⟨x,hx⟩ := ho.coprime_two_left.mul_dvd_of_dvd_of_dvd he hd
  rw [hD,show 2*N-2 = 2*(N-1) by omega] at h2
  obtain ⟨t,ht⟩ := h2
  have ht0 : 0 < t := Nat.pos_of_mul_pos_left (by
    rw [←ht]
    have : 0 < j-2 := by omega
    have : 0 < j-1 := by omega
    positivity)
  refine ⟨x,t,ht0,hx,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by unfold D; positivity : 0 < 2*D)
  calc
    _ = 3*j*(j-1)*(j-2) := by rw [hx]; ring
    _ = 3*(j*(j-1)*(j-2)) := by ring
    _ = _ := by rw [ht]; ring

lemma moment_relations {M j x t : ℕ} (hj : 4 ≤ j) (hn : j ≤ M+1)
    (ho : Odd M) (ht : 0 < t)
    (hx : 3*j*(j-1) = 2*(2*M+1)*x)
    (hy : x*(j-2) = M*(3*t)) :
    4 ≤ x ∧ x < j ∧ (M+1)*x < j^2 ∧
    ∃ r : ℕ, 0 < r ∧ r < 3*t ∧ M*r+3*x = x^2 ∧
      3*(j+1)*(3*t) = 4*x^2+2*r := by
  have hm : 0 < M := by omega
  have hj0 : 0 < j := by omega
  have hx0 : 3 < x := by
    apply Nat.lt_of_mul_lt_mul_right (a := j-2)
    rw [hy]
    calc
      _ < 3*M := Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
      _ ≤ 3*M*t := Nat.le_mul_of_pos_right _ ht
      _ = _ := by ring
  have he : 3*j^2 = 2*(2*M+1)*x+3*j := by
    rw [←hx,← Nat.mul_succ, Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ j)]
    ring
  have hlt : x < j := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2*(2*M+1))
    nlinarith only [he,hj0,Nat.mul_le_mul_right j hn]
  have hxx : (M+1)*x < j^2 := by nlinarith only [he,hlt,Nat.zero_le (M*x)]
  let y := 3*t
  have hyy : 3*(j+1)*(M*y)+6*x = 4*M*x^2+2*x^2 := by
    unfold y
    rw [← hy]
    have hz : j-2+2 = j := Nat.sub_add_cancel (by omega)
    nlinarith only [congrArg (fun a => a*x) he,
      congrArg (fun b => 3*(j+1)*(x*b)) hz]
  have hdiv : M ∣ 2*(x*(x-3)) := by
    have heq : 2*(x*(x-3))+M*(4*x^2) = 3*(j+1)*(M*y) := by
      have hsub := congrArg (fun a => 2*x*a) (Nat.sub_add_cancel hx0.le)
      nlinarith only [hyy,hsub]
    apply (Nat.dvd_add_iff_left (dvd_mul_right M (4*x^2))).mpr
    rw [heq]
    exact dvd_mul_of_dvd_right (dvd_mul_right M y) _
  obtain ⟨r,hr⟩ := ho.coprime_two_right.dvd_of_dvd_mul_left hdiv
  have hr0 : 0 < r := Nat.pos_of_mul_pos_left (by
    rw [←hr]
    have : 0 < x-3 := by omega
    positivity)
  have hlt' : r < 3*t := by
    apply Nat.lt_of_mul_lt_mul_left (a := M)
    rw [←hr,←hy]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hrr : M*r+3*x = x^2 := by
    rw [←hr, mul_comm 3, ← mul_add, Nat.sub_add_cancel hx0.le,sq]
  refine ⟨hx0,hlt,hxx,r,hr0,hlt',hrr,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hm
  change M*(3*(j+1)*y) = _
  linarith only [hyy,hrr]

-- An integral fifth-power gap at rational directions.
theorem rational_columns {N j : ℕ} (hN : 64 ≤ N) (hj : 4 ≤ j) (hn : j ≤ N) (hev : Even N)
    (h1 : 2*N-1 ∣ 3*j*(2*N-j))
    (h2 : (2*N-1)*(2*N-2) ∣ j*(j-1)*(j-2))
    {a m : ℕ} (ha : (∃ p, a=2*p ∧ 0 < p ∧ 2*p < m ∧ 3 < m ∧ Odd m ∧ m.Coprime p ∧ 2^96*m^24 < 2*N) ∨ Odd a ∨ a = 2 ∧ m = 3 ∧
      ((∃ h v : ℕ, 0 < v ∧ Odd v ∧ v ∣ j ∧ 2*N = 2^h*v) ∨ 3 ∣ 2*N)) (hm : a ≤ m) :
    let D := ((m : ℤ)*j-a*N).natAbs
    N^4 ≤ 27*(14*m*D^5+200*m^5*N^3*(2*D+m)) := by
  obtain ⟨x,t,ht,hx,hy⟩ := extract_moments hj hn h1 h2
  have ho : Odd (N-1) := by obtain ⟨v,hv⟩ := hev; exact ⟨v-1,by omega⟩
  obtain ⟨_,_,_,r,_,_,hrr,_⟩ :=
    moment_relations hj (by omega) ho ht hx hy
  have he : j^2*3+2*x = 4*N*x+3*j := by
    zify [show 1 ≤ j by omega,show 1 ≤ N by omega] at hx ⊢
    linarith only [hx]
  have he' : x*j+3*t = N*(3*t)+2*x := by
    zify [show 2 ≤ j by omega,show 1 ≤ N by omega] at hy ⊢
    linarith only [hy]
  have he'' : x^2+r = N*r+3*x := by
    zify [show 1 ≤ N by omega] at hrr ⊢
    linarith only [hrr]
  exact rational_exclusion hN hev hn (show Odd 3 from ⟨1,rfl⟩) he he' he''
    (ha.imp (fun h => ⟨Or.inr rfl,h⟩) (fun hh => hh.imp_right fun h =>
      ⟨h.1,h.2.1,Or.inr ⟨rfl,dvd_mul_right 3 t⟩,by omega,h.2.2⟩)) hm

/-- The direction 1/3 for rows whose odd part divides the column,
or whose row index is divisible by three. -/
theorem one_third_columns {N j : ℕ} (hN : 64 ≤ N) (hj : 4 ≤ j) (hn : j ≤ N) (hev : Even N)
    (h1 : 2*N-1 ∣ 3*j*(2*N-j))
    (h2 : (2*N-1)*(2*N-2) ∣ j*(j-1)*(j-2))
    (hs : (∃ h v : ℕ, 0 < v ∧ Odd v ∧ v ∣ j ∧ 2*N = 2^h*v) ∨ 3 ∣ 2*N) :
    let D := ((3 : ℤ)*j-2*N).natAbs
    N^4 ≤ 27*(42*D^5+48600*N^3*(2*D+3)) := by
  have h := rational_columns hN hj hn hev h1 h2 (a := 2) (m := 3)
    (Or.inr (Or.inr ⟨rfl,rfl,hs⟩)) (by decide)
  exact h

-- A pure fifth-power bound once N is large relative to the denominator.
lemma fifth_distance {N m q D : ℕ} (hm : 0 < m)
    (h : N^4 ≤ q*(14*m*D^5+200*m^5*N^3*(2*D+m)))
    (ht : 90000000000000*q^4*m^24 < N) :
    N^4 < 28*q*m*D^5 := by
  have hn : 0 < N := by omega
  by_contra! hu
  have he : N ≤ 400*q*m^5*(2*D+m) := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < N^3)
    linarith only [hu,h]
  rcases le_total D m with h₁ | h₁
  · have hb : N ≤ 1200*q*m^6 := by
      linarith only [he,Nat.mul_le_mul_left (q*m^5) h₁]
    have hq' : q ≤ q^4 := Nat.le_self_pow (by decide) _
    have hm' := Nat.pow_le_pow_right hm (by decide : 6 ≤ 24)
    linarith only [ht,hb,Nat.mul_le_mul hq' hm',Nat.zero_le (q*m^6)]
  · have hb : N ≤ 1200*q*m^5*D := by
      linarith only [he,Nat.mul_le_mul_left (q*m^5) h₁]
    have hd := Nat.mul_lt_mul_of_pos_right ht (by positivity : 0 < N^4)
    linarith only [hd,Nat.pow_le_pow_left hb 5,
      Nat.mul_le_mul_left (90000000000000*q^4*m^24) hu,Nat.zero_le (q^5*m^25*D^5)]

/-- For each fixed direction allowed in rational_columns the distance
from that line grows at least as N^(4/5). The dependence on m is explicit. -/
theorem away_from_rational {N j : ℕ} (hN : 64 ≤ N) (hj : 4 ≤ j) (hn : j ≤ N) (hev : Even N)
    (h1 : 2*N-1 ∣ 3*j*(2*N-j))
    (h2 : (2*N-1)*(2*N-2) ∣ j*(j-1)*(j-2))
    {a m : ℕ} (ha : (∃ p, a=2*p ∧ 0 < p ∧ 2*p < m ∧ 3 < m ∧ Odd m ∧ m.Coprime p ∧ 2^96*m^24 < 2*N) ∨ Odd a ∨ a = 2 ∧ m = 3 ∧
      ((∃ h v : ℕ, 0 < v ∧ Odd v ∧ v ∣ j ∧ 2*N = 2^h*v) ∨ 3 ∣ 2*N)) (hm : a ≤ m)
    (ht : 90000000000000*27^4*m^24 < N) :
    N^4 < 756*m*((m : ℤ)*j-a*N).natAbs^5 := by
  have hm0 : 0 < m := by
    rcases ha with ⟨_,_,_,_,hm,_,_,_⟩ | h | ⟨h,_,_⟩
    · omega
    · exact lt_of_lt_of_le h.pos hm
    · omega
  exact fifth_distance hm0 (rational_columns hN hj hn hev h1 h2 ha hm) ht

/-- Every fixed positive rational direction up to the midpoint.
Here a/m is the reduced ratio to the half-row N. The only direction
requiring an extra condition on the row is a/m = 2/3. -/
theorem all_directions {N j a m : ℕ} (hj : 4 ≤ j) (hn : j ≤ N) (hev : Even N)
    (h1 : 2*N-1 ∣ 3*j*(2*N-j)) (h2 : (2*N-1)*(2*N-2) ∣ j*(j-1)*(j-2))
    (ha : 0 < a) (hm : a ≤ m) (hc : a.Coprime m) (ht : 2^96*m^24 < 2*N)
    (hex : a=2 → m=3 →
      ((∃ h v : ℕ, 0 < v ∧ Odd v ∧ v ∣ j ∧ 2*N = 2^h*v) ∨ 3 ∣ 2*N)) :
    N^4 < 756*m*((m : ℤ)*j-a*N).natAbs^5 := by
  have hpos : 1 ≤ m^24 := Nat.one_le_pow _ _ (by omega)
  refine away_from_rational (by omega) hj hn hev h1 h2 ?_ hm (by omega)
  rcases Nat.even_or_odd a with ⟨p,hp⟩ | h
  · have he : a = 2*p := by omega
    have ho : Odd m := by
      rcases Nat.even_or_odd m with ⟨q,hq⟩ | h
      · have hd := Nat.dvd_gcd (by omega : 2 ∣ a) (by omega : 2 ∣ m)
        rw [hc] at hd
        omega
      · exact h
    obtain ⟨q,hq⟩ := ho
    by_cases hb : m = 3
    · exact Or.inr (Or.inr ⟨by omega,hb,hex (by omega) hb⟩)
    · exact Or.inl ⟨p,he,by omega,by omega,by omega,⟨q,hq⟩,
        hc.symm.of_dvd_right ⟨2,by omega⟩,ht⟩
  · exact Or.inr (Or.inl h)

lemma close_moments {M j x t r : ℕ} (hj : 4 ≤ j) (hn : j ≤ M+1)
    (ht : 0 < t) (hx : 4 ≤ x) (hxx : (M+1)*x < j^2)
    (hy : x*(j-2) = M*(3*t)) (hr : 0 < r) (hry : r < 3*t)
    (hrr : M*r+3*x = x^2)
    (hz : 3*(j+1)*(3*t) = 4*x^2+2*r) :
    (M+1)^14 < 2^56*j^17 ∧ (M+1)^19 < 2^92*j^23 := by
  let y := 3*t
  have hm : 0 < M := by omega
  have hyx : y < x := by
    apply Nat.lt_of_mul_lt_mul_left (a := M)
    unfold y
    rw [← hy,mul_comm M x]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  change x*(j-2) = M*y at hy
  change r < y at hry
  change 3*(j+1)*y = _ at hz
  have hxy : r*(j-2)+3*y = x*y := by
    apply Nat.eq_of_mul_eq_mul_left hm
    calc
      _ = (M*r)*(j-2)+3*(M*y) := by ring
      _ = (M*r+3*x)*(j-2) := by rw [←hy]; ring
      _ = _ := by rw [hrr,mul_left_comm M x,←hy]; ring
  have hyt : 6 ≤ y := by
    by_contra! bad
    have hy3 : y = 3 := by unfold y at *; omega
    have hle := Nat.le_mul_of_pos_left (j-2) hr
    rw [hy3] at hxy hz
    have hjx : j ≤ 3*x-7 := by omega
    have : j+7 ≤ 3*x := by omega
    nlinarith only [this,hz,hr,show 4 ≤ x from hx,Nat.mul_le_mul_left x hx]
  have hpos : 2*r+36 < 9*y := by omega
  have hid : 2*r^2+4*r*x^2+9*y^2 = 9*r*y+3*x*y^2 := by
    have he : r*j+3*y = x*y+2*r := by
      have h := congrArg (fun i => r*i) (Nat.sub_add_cancel (by omega : 2 ≤ j))
      nlinarith only [h,hxy]
    zify at he hz ⊢
    linear_combination 3*y*he-r*hz
  have hmore : 3*y^2 < 4*r*(x+3) := by
    apply Nat.lt_of_mul_lt_mul_right (a := x-3)
    have h0 := Nat.sub_add_cancel (show 3 ≤ x by omega)
    have hmul := Nat.mul_lt_mul_of_pos_left hpos hr
    have h3 := congrArg (fun b => 3*y^2*b) h0
    have h4 := congrArg (fun b => 4*r*(x+3)*b) h0
    nlinarith only [hid,hmul,h3,h4]
  obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le hmore.le
  have hw0 : 0 < w := by omega
  have hw1 : w*x+2*r^2+36*r = 9*r*y+3*w := by
    zify at hw hid ⊢
    linear_combination hid-(x-3)*hw
  have hw9 : w ≤ 9*r := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < x-3)
    have h0 := Nat.sub_add_cancel (show 3 ≤ x by omega)
    have h3 := congrArg (fun b => w*b) h0
    have h4 := congrArg (fun b => 9*r*b) h0
    nlinarith only [hw1,h3,h4,Nat.mul_le_mul_left (9*r) hyx.le,Nat.zero_le r,Nat.zero_le (r^2)]
  exact scaled_moment_size hw0 hr hx hw9 hw1 hw.symm (by rw [Nat.add_mul,one_mul]; omega) hxx

theorem endpoint {N j : ℕ} (hj : 4 ≤ j) (hn : j ≤ N) (hev : Even N)
    (h1 : 2*N-1 ∣ 3*j*(2*N-j))
    (h2 : (2*N-1)*(2*N-2) ∣ j*(j-1)*(j-2)) :
    N^14 < 2^56*j^17 ∧ N^19 < 2^92*j^23 := by
  obtain ⟨x,t,ht,hx,hy⟩ := extract_moments hj hn h1 h2
  have ho : Odd (N-1) := by obtain ⟨m,hm⟩ := hev; exact ⟨m-1,by omega⟩
  obtain ⟨hx0,_,hxx,r,hr,hry,hrr,hz⟩ :=
    moment_relations hj (by omega) ho ht hx hy
  have h := close_moments hj (by omega) ht hx0 hxx hy hr hry hrr hz
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ N)] at h

lemma split_mid {N j : ℕ} (hj : 4 ≤ j) (hn : j ≤ N)
    (h1 : 2*N-1 ∣ 3*j*(2*N-j))
    (h2 : (2*N-1)*(2*N-2) ∣ j*(j-1)*(j-2)) :
    ∃ A B K s : ℕ, 0 < B ∧ 0 < K ∧ 0 < s ∧ A*B+1 = N ∧
      K*A = s*B^2+3 ∧ K*A*(2*N-1) = 3*j*(2*N-j) := by
  let D := 2*N-1
  have hD : D = 2*(N-1)+1 := by unfold D; omega
  have h0 : 0 < D := by omega
  obtain ⟨C,hC⟩ := h1
  change 3*j*(2*N-j) = D*C at hC
  have he : 3*(j-1)*(2*N-j-1)+D*3 = D*C := by
    have e : 2*N-j = 2*N-j-1+1 := by omega
    have f : D = j+(2*N-j-1) := by omega
    rw [← hC]
    conv_rhs => rw [e]
    rw [f]
    have hj' : j-1+1 = j := by omega
    nlinarith only [hj',Nat.mul_comm (j-1) (2*N-j-1),congrArg (fun b => b*(2*N-j-1)) hj']
  have hpos : 3 < C := by
    apply Nat.lt_of_mul_lt_mul_left (a := D)
    rw [← he]
    have : 0 < j-1 := by omega
    have : 0 < 2*N-j-1 := by omega
    exact Nat.lt_add_of_pos_left (by positivity)
  have hd : N-1 ∣ j*(j-2)*(j-1) := by
    rw [mul_right_comm]
    exact dvd_trans (dvd_mul_of_dvd_right (show N-1 ∣ 2*N-2 from ⟨2,by omega⟩) _) h2
  obtain ⟨A,B,ha,hb,hf0⟩ := Nat.dvd_mul.mp hd
  have hf := hf0.symm
  have hf' : A*B+1 = N := by omega
  have hB : 0 < B := Nat.pos_of_mul_pos_left (by rw [←hf]; omega : 0 < A*B)
  have hc : Nat.Coprime (N-1) D := by
    rw [hD]
    exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).of_dvd_left
      (dvd_mul_left (N-1) 2)
  have hA : A ∣ C := by
    apply (hc.of_dvd_left (show A ∣ N-1 by rw [hf]; exact dvd_mul_right _ _)).dvd_of_dvd_mul_left
    rw [←hC]
    have hq : A ∣ j*(2*N-j) := by
      apply (Nat.dvd_add_iff_left ha).mpr
      rw [←mul_add,show 2*N-j+(j-2) = 2*(N-1) by omega,hf]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _
    rw [mul_assoc]; exact dvd_mul_of_dvd_right hq 3
  have hB' : B^2 ∣ C-3 := by
    have hbd := hc.of_dvd_left (show B ∣ N-1 by rw [hf]; exact dvd_mul_left _ _)
    apply (hbd.pow_left 2).dvd_of_dvd_mul_left
    have he' : D*(C-3) = 3*(j-1)*(2*N-j-1) := by
      rw [Nat.mul_sub]; omega
    have hb' : B ∣ 2*N-j-1 := by
      apply (Nat.dvd_add_iff_right hb).mpr
      rw [show j-1+(2*N-j-1) = 2*(N-1) by omega,hf]
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    rw [he',sq]
    exact Nat.mul_dvd_mul (dvd_mul_of_dvd_right hb _) hb'
  obtain ⟨K,hK⟩ := hA
  obtain ⟨s,hs⟩ := hB'
  have hk : 0 < K := Nat.pos_of_mul_pos_left (by rw [←hK]; omega)
  have hs0 : 0 < s := Nat.pos_of_mul_pos_left (by rw [←hs]; omega)
  refine ⟨A,B,K,s,hB,hk,hs0,hf',?_,?_⟩
  · rw [mul_comm K,←hK,mul_comm s,←hs]; omega
  · rw [mul_comm K,←hK,hC,mul_comm C]

lemma mid_ratio {N j A B K s : ℕ} (hn : 64 ≤ N) (hev : Even N) (hj : j ≤ N)
    (hs : 0 < s) (hf : A*B+1 = N)
    (hr : K*A = s*B^2+3)
    (hc : K*A*(2*N-1) = 3*j*(2*N-j)) :
    2*K < 3*B := by
  have hN : j*(2*N-j)+(N-j)^2 = N^2 := by
    have h := Nat.sub_add_cancel hj
    rw [show 2*N-j = (N-j)*2+j by omega]
    conv_rhs => rw [←h]
    ring
  have hlt : 4*(K*A) < 6*N+4 := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2*N-1)
    have he : 2*N-1+1 = 2*N := by omega
    have hs' := congrArg (fun b => (6*N+4)*b) he
    nlinarith only [hs',hc,hN,hn,Nat.zero_le ((N-j)^2)]
  have ha : 6 ≤ A := by
    by_contra! h
    have hp := Nat.mul_le_mul_right B (by omega : A ≤ 5)
    have hb0 : 13 ≤ B := by omega
    have hsq : B^2 ≤ s*B^2 := Nat.le_mul_of_pos_left _ hs
    nlinarith only [hsq,hr,hlt,hf,hp,hb0,Nat.mul_le_mul_right B hb0]
  have hodd : ¬ 2 ∣ B := by
    intro h
    have : 2 ∣ A*B := dvd_mul_of_dvd_right h _
    obtain ⟨u,hu⟩ := hev
    omega
  by_contra! h
  have hh := Nat.mul_le_mul_right A (by omega : 3*B+1 ≤ 2*K)
  nlinarith only [hh,ha,hf,hlt]

theorem centre {N j : ℕ} (hN : 64 ≤ N) (hj : 4 ≤ j) (hn : j ≤ N) (hev : Even N)
    (h1 : 2*N-1 ∣ 3*j*(2*N-j))
    (h2 : (2*N-1)*(2*N-2) ∣ j*(j-1)*(j-2)) :
    N^5 < 756*(N-j)^6 := by
  obtain ⟨A,B,K,s,hb,hk,hs,hf,hr,hc⟩ := split_mid hj hn h1 h2
  have hlt := mid_ratio hN hev hn hs hf hr hc
  let M := 3*B-2*K
  have hm : M+2*K = 3*B := Nat.sub_add_cancel hlt.le
  have he : M*N^2+3*K*N = 3*B*(N-j)^2+K := by
    have hq : 3*N^2 = K*A*(2*N-1)+3*(N-j)^2 := by
      rw [hc, show 2*N-j = 2*(N-j)+j by omega]
      conv_lhs => rw [←Nat.sub_add_cancel hn]
      ring
    have e : 2*N-1+1 = 2*N := by omega
    zify at hf hm hq e ⊢
    linear_combination (N:ℤ)^2*hm+B*hq+K*(↑(2*N-1 : ℕ) : ℤ)*hf+K*(N-1)*e
  exact midpoint hs hk hb (Nat.sub_pos_of_lt hlt) hm hf hr he

/-- These estimates only use the two integer divisibilities and the interval
hypotheses. Neither the height cutoff nor the factorization of the odd part
is needed. Any row n = 2N divisible by 4 is allowed. -/
theorem both_columns {N j : ℕ} (hN : 64 ≤ N) (hj : 4 ≤ j) (hn : j ≤ N) (hev : Even N)
    (h1 : 2*N-1 ∣ 3*j*(2*N-j))
    (h2 : (2*N-1)*(2*N-2) ∣ j*(j-1)*(j-2)) :
    N^14 < 2^56*j^17 ∧ N^19 < 2^92*j^23 ∧ N^5 < 756*(N-j)^6 :=
  let h := endpoint hj hn hev h1 h2
  ⟨h.1,h.2,centre hN hj hn hev h1 h2⟩

/-- In the tall index-three reduction, drop u from the two divisors. -/
theorem tall_columns {n u j : ℕ} (hn : 128 ≤ n) (h4 : 4 ∣ n) (hj : 3 < j) (hjn : 2*j ≤ n)
    (h1 : u*(n-1) ∣ 3*j*(n-j))
    (h2 : u*(n-1)*(n-2) ∣ j*(j-1)*(j-2)) :
    (n/2)^14 < 2^56*j^17 ∧ (n/2)^19 < 2^92*j^23 ∧ (n/2)^5 < 756*(n/2-j)^6 := by
  have hev : Even (n/2) := ⟨n/4,by omega⟩
  apply both_columns (by omega) hj (by omega) hev
  · rw [show 2*(n/2) = n by omega]
    exact dvd_trans (dvd_mul_left _ _) h1
  · rw [show 2*(n/2) = n by omega]
    exact dvd_trans (Nat.mul_dvd_mul (dvd_mul_left _ _) (dvd_refl _)) h2

-- A primitive cubic norm for ten squarefree coefficients. Use a short
-- vector in a two-dimensional lattice, followed by small residue tables.
lemma box_size (Z : ℕ) :
    Z < ((2*Z).sqrt+1)*((Z / 2).sqrt+1) := by
  let a := (2*Z).sqrt+1
  let b := (Z / 2).sqrt+1
  have ha : 2*Z < a*a := Nat.lt_succ_sqrt _
  have hb : Z < 2*(b*b) := by
    have : Z / 2 < b*b := Nat.lt_succ_sqrt _
    omega
  apply (Nat.pow_lt_pow_iff_left (n := 2) (by decide)).mp
  apply Nat.lt_of_mul_lt_mul_right (a := 2)
  calc
    _ = (2*Z)*Z := by ring
    _ ≤ (a*a)*Z := Nat.mul_le_mul_right _ ha.le
    _ < (a*a)*(2*(b*b)) := Nat.mul_lt_mul_of_pos_left hb (by positivity)
    _ = _ := by unfold a b; ring

lemma box_square {n : ℕ} (i j : Fin (n.sqrt+1)) :
    ((i.val : ℤ)-j.val)^2 ≤ (n : ℤ) := by
  have hi : (i.val : ℤ) ≤ n.sqrt := by omega
  have hj : (j.val : ℤ) ≤ n.sqrt := by omega
  have h₁ : 0 ≤ (n.sqrt : ℤ)-(i.val-(j.val : ℤ)) := by omega
  have h₂ : 0 ≤ (n.sqrt : ℤ)+(i.val-(j.val : ℤ)) := by omega
  have h₃ : (n.sqrt : ℤ)*n.sqrt ≤ (n : ℤ) := by exact_mod_cast Nat.sqrt_le n
  nlinarith [mul_nonneg h₁ h₂]

lemma box_vector {Z : ℕ} (ho : Odd Z) (X Y : ℤ) :
    ∃ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) ∧ p^2 ≤ 2*Z ∧ 2*q^2 < Z ∧
      (Z : ℤ) ∣ p*Y-q*X := by
  have hz : 0 < Z := ho.pos
  let f := fun t : Fin ((2*Z).sqrt+1) × Fin ((Z / 2).sqrt+1) =>
    (t.1.val : ℤ)*Y-(t.2.val : ℤ)*X
  let g := fun t => (⟨(f t % Z).toNat, by
    have h₁ := Int.emod_nonneg (f t) (show (Z : ℤ) ≠ 0 by omega)
    have h₂ := Int.emod_lt_of_pos (f t) (show (0 : ℤ) < Z by omega)
    omega⟩ : Fin Z)
  obtain ⟨x, y, hxy, he⟩ := Fintype.exists_ne_map_eq_of_card_lt g
    (by simpa only [Fintype.card_prod, Fintype.card_fin] using box_size Z)
  refine ⟨(x.1.val : ℤ)-y.1.val, (x.2.val : ℤ)-y.2.val, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    exact hxy (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · have ht := box_square x.1 y.1
    push_cast at ht
    exact ht
  · have ht := box_square x.2 y.2
    obtain ⟨j, hj⟩ := ho
    omega
  · have hx := Int.emod_nonneg (f x) (show (Z : ℤ) ≠ 0 by omega)
    have hy := Int.emod_nonneg (f y) (show (Z : ℤ) ≠ 0 by omega)
    have he' : (f x % Z).toNat = (f y % Z).toNat := congrArg Fin.val he
    have hm : f x % Z = f y % Z := by omega
    rw [show ((x.1.val : ℤ)-y.1.val)*Y-(x.2.val-(y.2.val : ℤ))*X = f x-f y
          by unfold f; ring]
    exact Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hm)

-- Residue constraints on a possible small multiple of the norm.
set_option maxHeartbeats 3000000 in
lemma multiplier_table :
    ∀ a b : Fin 22,
      let c : ℤ := a.val
      let m : ℤ := b.val
      0 < c → 2730 % c = 0 → c ≠ 14 → 0 < m → 2*m < 4+c →
      (∃ t : Fin 22, m % c = (t.val : ℤ)^2 % c) →
      (∃ u v : Fin 16, m % 16 = ((u.val : ℤ)^2+c*(v.val : ℤ)^2) % 16) →
      m = 1 ∨ (m = 2 ∧ c = 1) ∨ (m = c ∧ (c = 2 ∨ c = 3)) ∨
      (m = 4 ∧ c ≠ 3) ∨ (m = 9 ∧ (c = 15 ∨ c = 21)) := by
  decide +kernel

lemma halves_table :
    ∀ a : Fin 22, ∀ b d : Fin 8,
      let c : ℤ := a.val
      let x : ℤ := b.val
      let y : ℤ := d.val
      0 < c → 2730 % c = 0 → c ≠ 14 → c ≠ 3 →
      (x^2+c*y^2) % 8 = 4 → x % 2 = 0 ∧ y % 2 = 0 := by
  decide +kernel

lemma thirds_table :
    ∀ b d : Fin 9,
      let x : ℤ := b.val
      let y : ℤ := d.val
      ((x^2+15*y^2) % 9 = 0 ∨ (x^2+21*y^2) % 9 = 0) →
      x % 3 = 0 ∧ y % 3 = 0 := by
  decide +kernel

lemma finite_rep (x : ℤ) {n : ℕ} (h : 0 ≤ x) (h' : x < n) :
    ∃ t : Fin n, (t.val : ℤ) = x :=
  ⟨⟨x.toNat, by omega⟩, by simp [Int.toNat_of_nonneg h]⟩

lemma residue_rep (x : ℤ) {n : ℕ} (h : 0 < n) :
    ∃ t : Fin n, (t.val : ℤ) = x % n :=
  finite_rep _ (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ (by omega))

lemma residue_norm (c p q n : ℤ) :
    (p^2+c*q^2) % n = ((p % n)^2+c*(q % n)^2) % n :=
  show p^2+c*q^2 ≡ (p % n)^2+c*(q % n)^2 [ZMOD n] from
    ((show p ≡ p % n [ZMOD n] from (Int.emod_emod _ _).symm).pow 2).add
      (((show q ≡ q % n [ZMOD n] from (Int.emod_emod _ _).symm).pow 2).mul_left c)

lemma classify_norm {c m Z X Y p q : ℤ} (hc : 0 < c ∧ c ≤ 21 ∧ 2730 % c = 0 ∧ c ≠ 14)
    (hm : 0 < m) (hl : 2*m < 4+c) (hodd : ¬ 2 ∣ Z) (hcop : IsCoprime Z c)
    (hn : X^2+c*Y^2 = Z^3) (hp : p^2+c*q^2 = Z*m) :
    m = 1 ∨ (m = 2 ∧ c = 1) ∨ (m = c ∧ (c = 2 ∨ c = 3)) ∨
    (m = 4 ∧ c ≠ 3) ∨ (m = 9 ∧ (c = 15 ∨ c = 21)) := by
  let b := p*X-c*q*Y
  let d := q*X+p*Y
  have he : b^2+c*d^2 = m*Z^4 := by
    calc
      _ = (p^2+c*q^2)*(X^2+c*Y^2) := by unfold b d; ring
      _ = _ := by rw [hp, hn]; ring
  obtain ⟨a,ha⟩ := finite_rep c hc.1.le (n := 22) (by omega)
  obtain ⟨t,ht⟩ := finite_rep m hm.le (n := 22) (by omega)
  have aux := multiplier_table a t
  dsimp only at aux
  rw [ha, ht] at aux
  apply aux hc.1 hc.2.2.1 hc.2.2.2 hm hl
  · obtain ⟨u,v,hu⟩ := hcop
    have hz : u*Z ≡ 1 [ZMOD c] := Int.modEq_iff_dvd.mpr ⟨v, by linarith⟩
    have hb : b^2 ≡ m*Z^4 [ZMOD c] := Int.modEq_iff_dvd.mpr ⟨d^2, by linarith⟩
    have heq : (b*u^2)^2 ≡ m [ZMOD c] := by
      rw [mul_pow, ← pow_mul]
      calc
        _ ≡ m*Z^4*u^4 [ZMOD c] := hb.mul_right _
        _ = m*(u*Z)^4 := by ring
        _ ≡ m*1^4 [ZMOD c] := (hz.pow 4).mul_left _
        _ = _ := by ring
    let z := b*u^2
    obtain ⟨i,hi⟩ := finite_rep (n := 22) (z % c) (Int.emod_nonneg _ (by omega))
      ((Int.emod_lt_of_pos _ hc.1).trans_le (by omega))
    refine ⟨i, ?_⟩
    rw [hi]
    exact heq.symm.trans ((show z ≡ z % c [ZMOD c] from (Int.emod_emod _ _).symm).pow 2)
  · obtain ⟨i,hi⟩ := residue_rep b (by decide : 0 < 16)
    obtain ⟨j,hj⟩ := residue_rep d (by decide : 0 < 16)
    have h16 : Z^4 % 16 = 1 := by
      have h := (show Z ≡ Z % 16 [ZMOD 16] from (Int.emod_emod _ _).symm).pow 4
      change Z^4 % 16 = (Z % 16)^4 % 16 at h
      rw [h]
      have hodd' : Z % 16 % 2 = 1 := by omega
      have hbound : 0 ≤ Z % 16 ∧ Z % 16 < 16 := by omega
      generalize Z % 16 = j at hbound hodd' ⊢
      have hx : j = 1 ∨ j = 3 ∨ j = 5 ∨ j = 7 ∨ j = 9 ∨ j = 11 ∨ j = 13 ∨ j = 15 := by
        omega
      rcases hx with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
    refine ⟨i,j,?_⟩
    rw [hi, hj]
    change m % 16 = ((b % 16)^2+c*(d % 16)^2) % 16
    rw [← residue_norm, he, Int.mul_emod, h16, mul_one, Int.emod_emod]

lemma shrink_factor {Z X Y p q c n : ℤ}
    (hcop : IsCoprime Z n) (hn : n ≠ 0)
    (he : p^2+c*q^2 = Z*n^2)
    (hr : Z ∣ p*Y-q*X) (hp : n ∣ p) (hq : n ∣ q) :
    ∃ i j : ℤ, i^2+c*j^2 = Z ∧ Z ∣ i*Y-j*X := by
  obtain ⟨i,rfl⟩ := hp
  obtain ⟨j,rfl⟩ := hq
  refine ⟨i,j,?_,hcop.dvd_of_dvd_mul_left ?_⟩
  · apply mul_right_cancel₀ (pow_ne_zero 2 hn)
    rw [← he]; ring
  · rw [mul_sub, ← mul_assoc, ← mul_assoc]
    exact hr

lemma halves {Z p q c : ℤ}
    (hc : 0 < c ∧ c ≤ 21 ∧ 2730 % c = 0 ∧ c ≠ 14)
    (ht : c ≠ 3) (ho : ¬ 2 ∣ Z) (he : p^2+c*q^2 = Z*4) :
    2 ∣ p ∧ 2 ∣ q := by
  obtain ⟨a,ha⟩ := finite_rep c hc.1.le (n := 22) (by omega)
  obtain ⟨b,hb⟩ := residue_rep p (by decide : 0 < 8)
  obtain ⟨d,hd⟩ := residue_rep q (by decide : 0 < 8)
  have aux := halves_table a b d
  dsimp only at aux
  rw [ha, hb, hd] at aux
  have h := aux hc.1 hc.2.2.1 hc.2.2.2 ht (by
    change ((p % 8)^2+c*(q % 8)^2) % 8 = 4
    rw [← residue_norm, he]
    omega)
  change p % 8 % 2 = 0 ∧ q % 8 % 2 = 0 at h
  omega

lemma thirds {Z p q c : ℤ} (hc : c = 15 ∨ c = 21)
    (he : p^2+c*q^2 = Z*9) :
    3 ∣ p ∧ 3 ∣ q := by
  obtain ⟨b,hb⟩ := residue_rep p (by decide : 0 < 9)
  obtain ⟨d,hd⟩ := residue_rep q (by decide : 0 < 9)
  have aux := thirds_table b d
  dsimp only at aux
  rw [hb,hd] at aux
  have he' : ((p % 9)^2+c*(q % 9)^2) % 9 = 0 := by
    rw [← residue_norm, he]
    omega
  have h := aux (by rcases hc with rfl | rfl; exact Or.inl he'; exact Or.inr he')
  change p % 9 % 3 = 0 ∧ q % 9 % 3 = 0 at h
  omega

lemma divide_by_c {Z p q c : ℤ} (hc : c = 2 ∨ c = 3)
    (he : p^2+c*q^2 = Z*c) :
    c ∣ p := by
  have hm : p^2 % c = 0 := by rcases hc with rfl | rfl <;> omega
  rw [sq, Int.mul_emod] at hm
  rcases hc with rfl | rfl
  · rcases (show p % 2 = 0 ∨ p % 2 = 1 by omega) with h | h
    · exact Int.dvd_iff_emod_eq_zero.mpr h
    · rw [h] at hm; contradiction
  · rcases (show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h | h
    · exact Int.dvd_iff_emod_eq_zero.mpr h
    · rw [h] at hm; contradiction
    · rw [h] at hm; contradiction

lemma int_sq_mod (p : ℤ) : p^2 % 2 = p % 2 := by
  rw [sq, Int.mul_emod]
  rcases (show p % 2 = 0 ∨ p % 2 = 1 by omega) with h | h <;> rw [h] <;> norm_num

lemma orient {Z X Y p q c : ℤ} (hcop : IsCoprime Z Y)
    (hn : X^2+c*Y^2 = Z^3) (hr : Z ∣ p*Y-q*X) :
    Z ∣ p*X+c*q*Y := by
  apply hcop.dvd_of_dvd_mul_left
  rw [show Y*(p*X+c*q*Y) = X*(p*Y-q*X)+Z*(q*Z^2) by
    linear_combination q*hn]
  exact dvd_add (dvd_mul_of_dvd_right hr _) (dvd_mul_right _ _)

lemma norm_factor {Z : ℕ} {X Y c : ℤ} (ho : Odd Z) (hc : 0 < c ∧ c ≤ 21 ∧ 2730 % c = 0 ∧ c ≠ 14)
    (hcZ : IsCoprime (Z : ℤ) c)
    (hcop : IsCoprime (Z : ℤ) Y) (hn : X^2+c*Y^2 = (Z : ℤ)^3) :
    ∃ p q : ℤ, p^2+c*q^2 = (Z : ℤ) ∧ (Z : ℤ) ∣ p*Y-q*X := by
  have hz : 0 < (Z : ℤ) := by exact_mod_cast ho.pos
  have htwo : IsCoprime (Z : ℤ) 2 := by
    exact_mod_cast (Nat.coprime_two_right.mpr ho).isCoprime
  obtain ⟨p, q, hneq, hp, hq, hr⟩ := box_vector ho X Y
  have hdiv : (Z : ℤ) ∣ p^2+c*q^2 := by
    apply (hcop.pow_right (n := 2)).dvd_of_dvd_mul_left
    rw [show Y^2*(p^2+c*q^2) =
      (p*Y-q*X)*(p*Y+q*X)+Z*(q^2*(Z : ℤ)^2) by
        linear_combination q^2*hn]
    exact dvd_add (dvd_mul_of_dvd_left hr _) (dvd_mul_right _ _)
  have hpos : 0 < p^2+c*q^2 := by
    rcases hneq with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (mul_nonneg hc.1.le (sq_nonneg q))
    · exact add_pos_of_nonneg_of_pos (sq_nonneg p) (mul_pos hc.1 (sq_pos_of_ne_zero h))
  have hlt : 2*(p^2+c*q^2) < (4+c)*Z := by
    linarith [mul_lt_mul_of_pos_left hq hc.1]
  obtain ⟨r, he⟩ := hdiv
  have hrpos : 0 < r := pos_of_mul_pos_right (he ▸ hpos) hz.le
  have hrlt : 2*r < 4+c := by
    apply lt_of_mul_lt_mul_left _ hz.le
    rw [he] at hlt
    linarith
  have hodd : ¬ (2 : ℤ) ∣ (Z : ℤ) := by obtain ⟨i,hi⟩ := ho; omega
  have hother := orient hcop hn hr
  rcases classify_norm hc hrpos hrlt hodd hcZ hn he with
    rfl | ⟨rfl,rfl⟩ | ⟨hEq,hc'⟩ | ⟨rfl,hc'⟩ | ⟨rfl,hc'⟩
  · exact ⟨p, q, by simpa using he, hr⟩
  · have hp2 := int_sq_mod p
    have hq2 := int_sq_mod q
    have ha : (p+q) / 2*2 = p+q := by omega
    have hb : (q-p) / 2*2 = q-p := by omega
    refine ⟨(p+q) / 2, (q-p) / 2, ?_, ?_⟩
    · have ha' := congrArg (fun x : ℤ => x^2) ha
      have hb' := congrArg (fun x : ℤ => x^2) hb
      nlinarith
    · apply htwo.dvd_of_dvd_mul_left
      rw [show 2*((p+q) / 2*Y-(q-p) / 2*X) =
            (p*Y-q*X)+(p*X+1*q*Y) by linear_combination Y*ha-X*hb]
      exact dvd_add hr hother
  · subst r
    obtain ⟨P,hP⟩ := divide_by_c hc' he
    refine ⟨q, -P, ?_, ?_⟩
    · apply mul_left_cancel₀ hc.1.ne'
      rw [hP] at he
      linear_combination he
    · apply hcZ.dvd_of_dvd_mul_left
      rw [show c*(q*Y- -P*X) = p*X+c*q*Y by rw [hP]; ring]
      exact hother
  · obtain ⟨hp2,hq2⟩ := halves hc hc' hodd he
    exact shrink_factor htwo (by decide) (by norm_num; exact he) hr hp2 hq2
  · obtain ⟨hp3,hq3⟩ := thirds hc' he
    have ht : IsCoprime (Z : ℤ) 3 :=
      hcZ.of_isCoprime_of_dvd_right (by omega)
    exact shrink_factor ht (by decide) (by norm_num; exact he) hr hp3 hq3

lemma norm_divide {Z X Y c p q w : ℤ} (hz : Z ≠ 0) (hn : X^2+c*Y^2 = Z*w)
    (hp : p^2+c*q^2 = Z) (hx : Z ∣ p*X+c*q*Y)
    (hy : Z ∣ p*Y-q*X) :
    ∃ x y : ℤ, X = p*x-c*q*y ∧ Y = q*x+p*y ∧ x^2+c*y^2 = w := by
  obtain ⟨x, h₁⟩ := hx
  obtain ⟨y, h₂⟩ := hy
  have hx' : X = p*x-c*q*y := by
    apply mul_left_cancel₀ hz
    linear_combination p*h₁-c*q*h₂-X*hp
  have hy' : Y = q*x+p*y := by
    apply mul_left_cancel₀ hz
    linear_combination q*h₁+p*h₂-Y*hp
  refine ⟨x, y, hx', hy', ?_⟩
  apply mul_left_cancel₀ hz
  rw [← hn, hx', hy', ← hp]
  ring

lemma next_factor {Z Y c p q x y w : ℤ} (hcop : IsCoprime Z Y)
    (hp : p^2+c*q^2 = Z) (hy : Y = q*x+p*y)
    (hn : x^2+c*y^2 = Z*w) :
    (Z ∣ p*x+c*q*y) ∧ (Z ∣ p*y-q*x) ∧ IsCoprime Z y := by
  refine ⟨hcop.dvd_of_dvd_mul_left ?_, hcop.dvd_of_dvd_mul_left ?_, ?_⟩
  · refine ⟨x*y+p*q*w, ?_⟩
    rw [hy]
    linear_combination x*y*hp+p*q*hn
  · refine ⟨y^2-q^2*w, ?_⟩
    rw [hy]
    linear_combination y^2*hp-q^2*hn
  · have he : Y^2 = Z*(q^2*w)+y*((p^2-c*q^2)*y+2*p*q*x) := by
      rw [hy]
      linear_combination q^2*hn
    have h : IsCoprime Z (Y^2) := hcop.pow_right
    rw [he] at h
    exact h.of_mul_add_left_right.of_mul_right_left

lemma unit_norm {x y c : ℤ} (hc : 0 < c) (h : x^2+c*y^2 = 1) :
    (y = 0 ∧ (x = 1 ∨ x = -1)) ∨ (x = 0 ∧ (y = 1 ∨ y = -1)) := by
  have hx : x^2 ≤ 1 := by linarith [mul_nonneg hc.le (sq_nonneg y)]
  have hy : y^2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (show 1 ≤ c by omega)) (sq_nonneg y), sq_nonneg x]
  have bounds (t : ℤ) (ht : t^2 ≤ 1) : -1 ≤ t ∧ t ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (t+1), sq_nonneg (t-1)]
  obtain ⟨hx0, hx1⟩ := bounds _ hx
  obtain ⟨hy0, hy1⟩ := bounds _ hy
  interval_cases x <;> interval_cases y <;> first | decide | (norm_num at h <;> omega)

lemma norm_cube {Z : ℕ} {c X Y : ℤ} (hc : 0 < c ∧ c ≤ 21 ∧ 2730 % c = 0 ∧ c ≠ 14)
    (ho : Odd Z) (hcZ : IsCoprime (Z : ℤ) c)
    (hcop : IsCoprime (Z : ℤ) Y) (hn : X^2+c*Y^2 = (Z : ℤ)^3) :
    ∃ p m : ℤ, Y = p*m ∧ ¬ 2 ∣ m ∧ p^2 ≤ (Z : ℤ) := by
  obtain ⟨p,q,hp,hr⟩ := norm_factor ho hc hcZ hcop hn
  have hz : (Z : ℤ) ≠ 0 := by have := ho.pos; omega
  obtain ⟨x,y,hx,hy,hxy⟩ := norm_divide (w := (Z : ℤ)^2) hz
    (by rw [hn]; ring) hp (orient hcop hn hr) hr
  rw [sq (Z : ℤ)] at hxy
  obtain ⟨h₁,h₂,hyc⟩ := next_factor hcop hp hy hxy
  obtain ⟨a,b,ha,hb,hab⟩ := norm_divide hz hxy hp h₁ h₂
  have hab' : a^2+c*b^2 = Z*(1 : ℤ) := by rwa [mul_one]
  obtain ⟨h₃,h₄,_⟩ := next_factor hyc hp hb hab'
  obtain ⟨u,t,hu,ht,hut⟩ := norm_divide hz hab' hp h₃ h₄
  have hey : Y = q*((3*p^2-c*q^2)*u)+p*((p^2-3*c*q^2)*t) := by
    rw [hy, ha, hb, hu, ht]; ring
  have hz2 : ¬ (2 : ℤ) ∣ (Z : ℤ) := by obtain ⟨i,hi⟩ := ho; omega
  rcases unit_norm hc.1 hut with ⟨ht0,hu1⟩ | ⟨hu0,ht1⟩
  · refine ⟨q, (3*p^2-c*q^2)*u, by simpa only [ht0, mul_zero, add_zero] using hey,
      ?_, ?_⟩
    · have he : 3*p^2-c*q^2 = Z+2*(p^2-c*q^2) := by rw [← hp]; ring
      rcases hu1 with he' | he' <;> rw [he, he'] <;> omega
    · nlinarith [mul_nonneg (sub_nonneg.mpr (show 1 ≤ c by omega)) (sq_nonneg q), sq_nonneg p]
  · refine ⟨p, (p^2-3*c*q^2)*t, by simpa only [hu0, mul_zero, zero_add] using hey,
      ?_, ?_⟩
    · have he : p^2-3*c*q^2 = Z-4*(c*q^2) := by rw [← hp]; ring
      rcases ht1 with he' | he' <;> rw [he, he'] <;> omega
    · linarith [mul_nonneg hc.1.le (sq_nonneg q)]

lemma norm_large {X Y c Z w e : ℕ} (hc : 0 < c ∧ c ≤ 21 ∧ 2730 % c = 0 ∧ c ≠ 14)
    (ho : Odd Z) (hcZ : Nat.Coprime Z c)
    (hcop : Nat.Coprime Z Y) (hn : X^2+c*Y^2 = Z^3) (hY : 0 < Y)
    (hw : 0 < w) (he : 2^e ∣ w*Y) : (2^e)^2 ≤ w^2*Z := by
  obtain ⟨p,m,hpm,hm,hp⟩ := norm_cube (X := X) (c := c)
    (by exact_mod_cast hc) ho hcZ.isCoprime hcop.isCoprime (by exact_mod_cast hn)
  have hpm' : Y = p.natAbs*m.natAbs := by
    simpa only [Int.natAbs_natCast, Int.natAbs_mul] using congrArg Int.natAbs hpm
  have hodd : Odd m.natAbs := by
    have h : ¬ (2 : ℕ) ∣ m.natAbs := fun h => hm (Int.natCast_dvd.mpr h)
    exact Nat.odd_iff.mpr (by omega)
  have hpow : Nat.Coprime (2^e) m.natAbs := (Nat.coprime_two_left.mpr hodd).pow_left _
  rw [hpm', ← Nat.mul_assoc] at he
  have hp0 : 0 < p.natAbs := by
    by_contra! h
    have : p.natAbs = 0 := by omega
    rw [this, zero_mul] at hpm'
    omega
  have hzp : p.natAbs^2 ≤ Z := by
    rw [← Int.natAbs_sq p] at hp
    exact_mod_cast hp
  calc
    _ ≤ (w*p.natAbs)^2 := Nat.pow_le_pow_left
      (Nat.le_of_dvd (by positivity) (hpow.dvd_of_dvd_mul_right he)) _
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ hzp

-- If a square factor of k can be absorbed into H, the remaining odd cube
-- rules out ten possible squarefree parts of s.
lemma norm_exclusion {e a : ℕ} (hE : 3 < 2^e) (ha : a ≤ 3) (hH : H = 2^e*a)
    (hk : 0 < k) (hs : 0 < s) (hA : A % 2 = 1)
    (hf : A*B+1 = H*v) (hb : 2*(k*v^2) < B)
    (hr : k*v^2*A = s*B^2+1) (hg : k*A^3 = s*H^2+d^2)
    (w r L t c : ℕ) (hw : w*L = H) (he : w^2*r^3 = k)
    (ho : Odd r) (hc : Nat.Coprime r L)
    (hcase : 0 < c ∧ c ≤ 21 ∧ 2730 % c = 0 ∧ c ≠ 14) :
    s ≠ c*t^2 := by
  have hbound : w^2*(r*A) < (2^e)^2 := by
    have h₁ : w^2*r ≤ k := by
      rw [← he]
      exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
    have h₂ : w^2*(r*A) < H := by
      apply Nat.lt_of_mul_lt_mul_right (a := v)
      calc
        _ = A*(w^2*r*v) := by ring
        _ ≤ A*(k*v^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h₁
            (Nat.le_self_pow (by decide) _))
        _ ≤ A*B := Nat.mul_le_mul_left _ (by omega)
        _ < _ := by omega
    rw [hH] at h₂
    exact h₂.trans ((Nat.mul_lt_mul_of_pos_left (by omega : a < 2^e)
      (Nat.two_pow_pos e)).trans_eq (sq _).symm)
  have hw0 : 0 < w := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_pow (by decide), zero_mul] at he
    omega
  have hd : w ∣ d := by
    apply (Nat.pow_dvd_pow_iff (n := 2) (by decide)).mp
    have h1 : w^2 ∣ s*H^2 := dvd_mul_of_dvd_right
      (pow_dvd_pow_of_dvd (show w ∣ H from ⟨L, hw.symm⟩) 2) _
    apply (Nat.dvd_add_iff_right h1).mpr
    rw [← hg, ← he]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  obtain ⟨X, hd'⟩ := hd
  have hL : 0 < L := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hw
    rw [← hw, zero_mul] at hf
    omega
  have hcA : Nat.Coprime A L := by
    have hcH := (adjacent hf).of_dvd_left (dvd_mul_right A B)
    exact hcH.of_dvd_right (dvd_mul_of_dvd_left (show L ∣ H by
      rw [← hw]; exact dvd_mul_left _ _) _)
  intro hcst
  have h₁ : r*A ∣ k*v^2*A := by
    rw [← he]
    exact ⟨w^2*r^2*v^2, by ring⟩
  have hcop := (adjacent hr.symm).symm.of_dvd_left h₁
  have hcZ : Nat.Coprime (r*A) c := hcop.of_dvd_right (by
    rw [hcst]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have ht : 0 < t := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_pow (by decide), mul_zero] at hcst
    omega
  have hct : Nat.Coprime (r*A) t := by
    have h₂ : t ∣ s*B^2 := ⟨c*t*B^2, by rw [hcst]; ring⟩
    exact hcop.of_dvd_right h₂
  have hZ : Nat.Coprime (r*A) (L*t) := (hc.mul_left hcA).mul_right hct
  have hnorm : X^2+c*(L*t)^2 = (r*A)^3 := by
    apply Nat.eq_of_mul_eq_mul_left (n := w^2) (by positivity)
    calc
      _ = s*H^2+d^2 := by rw [← hw, hd', hcst]; ring
      _ = _ := by rw [← hg, ← he]; ring
  have hey : 2^e ∣ w*(L*t) := ⟨a*t, by rw [← mul_assoc, hw, hH]; ring⟩
  exact (Nat.not_le_of_lt hbound)
    (norm_large hcase (ho.mul (Nat.odd_iff.mpr hA)) hcZ hZ hnorm (by positivity) hw0 hey)

-- The conic with parameter 11. The condition from n-2 supplies an
-- extra power of 11, which fixes the residue of the dyadic exponent.
lemma no_eleven_residue {H e : ℕ} (hH : H % 89 = 39)
    (he : 11*e^2+5 = H^2+15*H) : False := by
  have hm := congrArg (fun x : ℕ => x % 89) he
  rw [Nat.add_mod,Nat.add_mod (H^2),Nat.mul_mod 11,Nat.pow_mod e,
    Nat.pow_mod H,Nat.mul_mod 15,hH] at hm
  have hl := Nat.mod_lt e (by decide : 0 < 89)
  generalize e % 89 = m at *
  interval_cases m <;> exact absurd hm (by decide)

set_option maxHeartbeats 1200000 in
lemma eleven_period {h : ℕ} (hr : 2^h % 121 = 100) : 2^h % 89 = 39 := by
  have hp {p : ℕ} (he : 2^110 % p = 1) : 2^h % p = 2^(h%110) % p := by
    have hi (k : ℕ) : (2^110)^k % p = 1 := by
      have h1 : 1 % p = 1 := by rw [← he, Nat.mod_mod]
      induction k with
      | zero => rw [pow_zero,h1]
      | succ k ih => rw [pow_succ,Nat.mul_mod,he,ih,one_mul,h1]
    conv_lhs => rw [← Nat.mod_add_div h 110, pow_add, pow_mul, Nat.mul_mod,hi,mul_one,Nat.mod_mod]
  rw [hp (by decide : 2^110 % 121 = 1)] at hr
  rw [hp (by decide : 2^110 % 89 = 1)]
  have hb := Nat.mod_lt h (by decide : 0 < 110)
  generalize h%110 = r at *
  interval_cases r <;> first | exact absurd hr (by decide) | decide

lemma eleven_row {N e h u : ℕ} (hn : N = 2^h*u) (hu : u ∣ 3*e)
    (he : 11*e^2+5 = N^2+15*N) : u = 1 := by
  have hd : u ∣ N := hn.symm ▸ dvd_mul_left u _
  have h45 : u ∣ 45 := by
    have hf : u ∣ 99*e^2 := by
      rw [show 99*e^2 = 33*e*(3*e) by ring]
      exact dvd_mul_of_dvd_right hu _
    apply (Nat.dvd_add_iff_left hf).mpr
    rw [show 45+99*e^2 = 9*(N+15)*N by nlinarith only [he]]
    exact dvd_mul_of_dvd_right hd _
  have hu0 : 0 < u := Nat.pos_of_dvd_of_pos h45 (by decide)
  have hu1 : u ≤ 45 := Nat.le_of_dvd (by decide) h45
  have hs : u^2 ∣ 45* (3*N-1) := by
    have hp : u^2 ∣ 9*N^2 := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd 2) _
    have hm : u^2 ∣ 99*e^2 := by
      rw [show 99*e^2 = 11*(3*e)^2 by ring]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hu 2) _
    have hn0 : 0 < N := by rw [hn]; positivity
    apply (Nat.dvd_add_iff_left hp).mpr
    rw [show 45*(3*N-1)+9*N^2 = 99*e^2 by rw [Nat.mul_sub]; omega]
    exact hm
  have h3 : ¬3 ∣ N := by
    have h := congrArg (fun x : ℕ => x % 3) he
    intro hx
    rw [Nat.add_mod,Nat.add_mod (N^2),Nat.mul_mod 11,Nat.pow_mod e,
      Nat.pow_mod N,Nat.mul_mod 15,Nat.mod_eq_zero_of_dvd hx] at h
    have hl := Nat.mod_lt e (by decide : 0 < 3)
    generalize e%3 = m at *
    interval_cases m <;> exact absurd h (by decide)
  have h5 : ¬5 ∣ u := by
    intro h
    have hz := dvd_trans (pow_dvd_pow_of_dvd h 2) hs
    have hz' := dvd_trans h hd
    norm_num at hz
    omega
  have h3u : ¬3 ∣ u := fun h => h3 (dvd_trans h hd)
  interval_cases u <;> omega

lemma eleven_constraint {N e B K A s : ℕ} (hn : 4 ≤ N)
    (hf : A*B+1 = N) (hr : K*A = s*B^2+3)
    (hd : K*A*(2*N-1)+3*e^2 = 3*N^2) (he : 11*e^2+5 = N^2+15*N) :
    N%121 = 100 := by
  have hm : 11*(K*A) = 15*(N-1) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2*N-1 by omega)
    have h0 := Nat.sub_add_cancel (show 1 ≤ 2*N by omega)
    have h1 := Nat.sub_add_cancel (show 1 ≤ N by omega)
    nlinarith only [hd,he,congrArg (fun z => (N-1)*z) h0,
      congrArg (fun z => z*(2*N)) h1,h1]
  have hK : 11*K = 15*B := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < A from Nat.pos_of_mul_pos_right (show 0 < A*B by omega))
    rw [mul_assoc,hm,mul_assoc,mul_comm B A]
    omega
  have hb : 11 ∣ B := by omega
  obtain ⟨b,hb⟩ := hb
  rw [hr,hb] at hm
  have hh : 15*(N-1) = 1331*(s*b^2)+33 := by rw [← hm]; ring
  omega

theorem no_eleven {N j h u : ℕ} (hj : 4 ≤ j) (hn : j ≤ N)
    (h1 : 2*N-1 ∣ 3*j*(2*N-j))
    (h2 : (2*N-1)*(2*N-2) ∣ j*(j-1)*(j-2))
    (hN : N = 2^h*u) (hu : u ∣ 3*j) :
    11*(N-j)^2+5 ≠ N^2+15*N := by
  intro he
  have hu' : u ∣ 3*(N-j) := by
    rw [Nat.mul_sub]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right (hN.symm ▸ dvd_mul_left u _) _) hu
  have hr := eleven_row hN hu' he
  obtain ⟨A,B,K,s,hB,hK,hs,hf,hc,hd⟩ := split_mid hj hn h1 h2
  have ht : K*A*(2*N-1)+3*(N-j)^2 = 3*N^2 := by
    rw [hd,show 2*N-j = (N-j)*2+j by omega]
    conv_rhs => rw [← Nat.sub_add_cancel hn]
    ring
  have hp := eleven_constraint (hj.trans hn) hf hc ht he
  rw [hr,mul_one] at hN
  exact no_eleven_residue (hN.symm ▸ eleven_period (hN ▸ hp)) he

lemma eleven_step {a i : ℕ} (ha : a = 1 ∨ a = 3) (hp : H = 2^i*a)
    (hf : A*B+1 = H*v) (hr : k*v^2*A = s*B^2+1)
    (hg : k*A^3 = s*H^2+d^2) (hn : 64 ≤ H*v) :
    11*(k*v^2) ≠ 5*B := by
  intro hx
  let N := H*v
  let e := v*B*d
  have hN : N = 2^i*(a*v) := by unfold N; rw [hp,mul_assoc]
  have he : k*v^2*A*(2*N-1)+e^2 = N^2 := by
    unfold N e
    rw [←hf,hr,show 2*(A*B+1)-1 = 2*(A*B)+1 by omega]
    linear_combination B^2*defect hf hr hg
  have hc : 11*e^2+5 = N^2+15*N := by
    have h0 : 11*(k*v^2*A)+5 = 5*N := by unfold N; rw [← mul_assoc,hx,mul_assoc,mul_comm B A,← hf];ring
    have h1 := Nat.sub_add_cancel (show 1 ≤ 2*N by unfold N;omega)
    nlinarith only [he,h0,congrArg (fun z => z*(2*N-1)) h0,
      congrArg (fun z => N*z) h1,h1]
  have hv : a*v ∣ 3*e := by
    unfold e
    rcases ha with rfl|rfl
    · exact ⟨3*B*d,by ring⟩
    · exact ⟨B*d,by ring⟩
  have hv' := eleven_row hN hv hc
  have hr' : 3*(k*v^2)*A = 3*s*B^2+3 := by rw [mul_assoc,hr];ring
  have hd : 3*(k*v^2)*A*(2*N-1)+3*e^2 = 3*N^2 := by linear_combination 3*he
  have hm := eleven_constraint (by omega : 4 ≤ H*v) hf hr' hd hc
  rw [hv',mul_one] at hN
  exact no_eleven_residue (H := N) (by rw [hN]; apply eleven_period; rw [←hN]; exact hm) hc

-- Binary quadratic form evaluated at (x,y). Its discriminant is -12 s.
-- The congruence version avoids subtraction in the natural numbers.
lemma angular_integrality {K A s B x y D : ℕ} (hr : K*A = s*B^2+3)
    (hd : x*K = y*B+D ∨ y*B = x*K+D) :
    K ∣ s*D^2+3*y^2 := by
  have he : s*D^2+3*y^2+K*(2*s*x*y*B) = K*(s*x^2*K+y^2*A) := by
    rcases hd with h | h
    · have hq := congrArg (fun r : ℕ => s*r^2) h
      have hp := congrArg (fun r : ℕ => 2*s*r*y*B) h
      nlinarith only [hq,hp,congrArg (fun r : ℕ => y^2*r) hr]
    · have hq := congrArg (fun r : ℕ => s*r^2) h
      have hp := congrArg (fun r : ℕ => 2*s*x*K*r) h
      nlinarith only [hq,hp,congrArg (fun r : ℕ => y^2*r) hr]
  exact (Nat.dvd_add_iff_left (dvd_mul_right K _)).mpr (he.symm ▸ dvd_mul_right K _)

lemma large_ratio {K A s B q t N D : ℕ} (hB : 0 < B)
    (ht : 0 < t) (hd : 0 < D) (hf : A*B+1=N) (hr : K*A=s*B^2+3)
    (hx : 2*q*K = 3*t*B+D ∨ 3*t*B = 2*q*K+D)
    (hk : 54*t^2 ≤ K) : B^3 < 2*N*D^2 := by
  have h1 := Nat.le_of_dvd (by positivity : 0 < s*D^2+3*(3*t)^2)
    (angular_integrality hr hx)
  have hs : K ≤ 2*s*D^2 := by nlinarith only [h1,hk]
  have hu : s*B^3 < K*N := by
    rw [← hf]
    nlinarith only [congrArg (fun r : ℕ => r*B) hr,hB]
  apply Nat.lt_of_mul_lt_mul_left (a := K)
  calc
    _ ≤ 2*s*D^2*B^3 := Nat.mul_le_mul_right _ hs
    _ = 2*D^2*(s*B^3) := by ring
    _ < 2*D^2*(K*N) := Nat.mul_lt_mul_of_pos_left hu (by positivity)
    _ = _ := by ring

lemma denominator_ratio {K A s B q t N D : ℕ} (hB : 0 < B)
    (ht : 0 < t) (htq : t ≤ q) (hd : 0 < D) (hf : A*B+1=N) (hr : K*A=s*B^2+3)
    (hx : 2*q*K = 3*t*B+D ∨ 3*t*B = 2*q*K+D)
    (hn : 32768*q^6 ≤ N) : B^3 < 2*N*D^3 := by
  by_cases h : 54*t^2 ≤ K
  · exact lt_of_lt_of_le (large_ratio hB ht hd hf hr hx h)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd (by decide)))
  have hq : 0 < q := ht.trans_le htq
  have hb : B ≤ 37*q^2*D := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*t by positivity)
    have h1 : 3*t*B ≤ 2*q*K+D := by omega
    have h2 : 2*q*K ≤ 2*q*(54*t^2) := Nat.mul_le_mul_left _ (by omega)
    have h3 : 2*q*(54*t^2) ≤ 108*t*q^2 := by
      nlinarith only [Nat.mul_le_mul_left (108*t*q) htq]
    have h4 : 108*t*q^2 ≤ 108*t*q^2*D := Nat.le_mul_of_pos_right _ hd
    have h5 : D ≤ 3*t*q^2*D := Nat.le_mul_of_pos_left _ (by positivity)
    nlinarith only [h1,h2,h3,h4,h5]
  have h6 : 37^3*q^6 < 2*N := by
    have := (show 0 < q^6 by positivity)
    omega
  calc
    _ ≤ (37*q^2*D)^3 := Nat.pow_le_pow_left hb 3
    _ = 37^3*q^6*D^3 := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right h6 (by positivity)

lemma angular_conic {N A B K j : ℕ} (hn : j ≤ N)
    (hf : A*B+1=N) (hc : K*A*(2*N-1)=3*j*(2*N-j)) :
    3*B*(N-j)^2+2*K*N^2+K = 3*B*N^2+3*K*N := by
  have h : K*A*(2*N-1)+3*(N-j)^2 = 3*N^2 := by
    rw [hc,show 2*N-j = (N-j)*2+j by omega]
    conv_rhs => rw [← Nat.sub_add_cancel hn]
    ring
  have h' : K*A*(2*N)+3*(N-j)^2 = 3*N^2+K*A := by
    calc
      _ = K*A*((2*N-1)+1)+3*(N-j)^2 := by rw [Nat.sub_add_cancel (show 1 ≤ 2*N by omega)]
      _ = _ := by rw [mul_add,mul_one]; omega
  nlinarith only [congrArg (fun x => B*x) h',
    congrArg (fun x => K*2*N*x) hf, congrArg (fun x => K*x) hf]

lemma angular_transfer {N B K q t p e X D : ℕ} (hK : 2*K < 3*B)
    (hp : p+t = q)
    (hc : 3*B*e^2+2*K*N^2+K = 3*B*N^2+3*K*N)
    (hd : q*e^2 ≤ p*N^2+X ∧ p*N^2 ≤ q*e^2+X)
    (hx : 2*q*K = 3*t*B+D ∨ 3*t*B = 2*q*K+D)
    (hn : 0 < N) :
    N^2*D ≤ 3*B*(X+2*q*N) := by
  have h1 := congrArg (fun z => q*z) hc
  have h2 := congrArg (fun z => 3*B*N^2*z) hp
  have h3 := Nat.mul_le_mul_left (q*N) hK.le
  have h4 := Nat.le_mul_of_pos_right (K*q) hn
  rcases hx with h | h
  · nlinarith only [h1,h2,h3,Nat.mul_le_mul_left (3*B) hd.2,
      congrArg (fun z => z*N^2) h,Nat.zero_le (B*q*N),Nat.zero_le (q*K)]
  · nlinarith only [h1,h2,h4,Nat.mul_le_mul_left (3*B) hd.1,
      congrArg (fun z => z*N^2) h,Nat.zero_le (K*q*N),Nat.zero_le (B*q*N)]

lemma angular_finish {N B q X D : ℕ} (hn : 32768*q^6 ≤ N) (hq : 0 < q)
    (hb : B^3 < 2*N*D^3) (ht : N^2*D ≤ 3*B*(X+2*q*N)) :
    N^5 < 432*X^3 := by
  have hN : 0 < N := lt_of_lt_of_le (by positivity : 0 < 32768*q^6) hn
  have h1 : N^5 < 54*(X+2*q*N)^3 := by
    apply Nat.lt_of_mul_lt_mul_right (a := N*D^3)
    calc
      _ = (N^2*D)^3 := by ring
      _ ≤ (3*B*(X+2*q*N))^3 := Nat.pow_le_pow_left ht _
      _ = 27*(X+2*q*N)^3*B^3 := by ring
      _ < 27*(X+2*q*N)^3*(2*N*D^3) := Nat.mul_lt_mul_of_pos_left hb (by positivity)
      _ = _ := by ring
  have hh : 2*q*N ≤ X := by
    by_contra! h
    have h2 : N^2 < 3456*q^3 := by
      apply Nat.lt_of_mul_lt_mul_right (a := N^3)
      calc
        _ = N^5 := by ring
        _ < _ := h1
        _ ≤ 54*(4*q*N)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith only [h]) _)
        _ = _ := by ring
    have h3 := Nat.pow_le_pow_right hq (by decide : 3 ≤ 6)
    have h4 := Nat.pow_le_pow_right hN (by decide : 1 ≤ 2)
    rw [pow_one] at h4
    omega
  calc
    _ < _ := h1
    _ ≤ 54*(2*X)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by ring

-- Exact resonance has three further tests. A square from the odd
-- part divides 9t. The denominator enters a congruence to order three.
lemma pell_square {N e u q p t : ℕ} (hn : u ∣ N) (hu : u ∣ 3*e)
    (he : 2*q*e^2+t = 2*p*N^2+3*t*N) :
    u^2 ∣ 9*t := by
  have hd : u^2 ∣ 2*q*(1+3*N)*(3*e)^2 :=
    dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hu 2) _
  apply (Nat.dvd_add_iff_left hd).mpr
  rw [show 9*t+2*q*(1+3*N)*(3*e)^2 = (81*t+18*p*(1+3*N))*N^2 by
    linear_combination 9*(1+3*N)*he]
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hn 2) _

lemma pell_lift {A B K s N q p t : ℕ}
    (hf : A*B+1=N) (hr : K*A=s*B^2+3) (ht : p+t=q)
    (hcp : q.Coprime p) (hk : 2*q*K=3*t*B) :
    ∃ w : ℕ, 27*(t*(N-1)) = 54*q+2*q^3*w := by
  have hco : q.Coprime t := by
    have h : (p+t).Coprime p := by rwa [ht]
    have hc : t.Coprime p := by
      rw [add_comm] at h
      exact Nat.coprime_add_self_left.mp h
    rw [← ht, Nat.coprime_add_self_left]
    exact hc.symm
  have hd : q ∣ 3*B := by
    apply hco.dvd_of_dvd_mul_right
    rw [mul_right_comm,← hk]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  obtain ⟨b,hb⟩ := hd
  have h1 : N-1 = A*B := by omega
  refine ⟨s*b^2,?_⟩
  rw [h1]
  nlinarith only [congrArg (fun z => 9*A*z) hk,congrArg (fun z => 18*q*z) hr,
    congrArg (fun z => 2*q*s*z^2) hb]

lemma pell_exact {B K N e p q t : ℕ} (hb : 0 < B)
    (hc : 3*B*e^2+2*K*N^2+K = 3*B*N^2+3*K*N)
    (hp : p+t=q) (hk : 2*q*K=3*t*B) :
    2*q*e^2+t = 2*p*N^2+3*t*N := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 3*B by positivity)
  nlinarith only [congrArg (fun z => 2*q*z) hc,congrArg (fun z => 6*B*N^2*z) hp,
    congrArg (fun z => 2*N^2*z) hk,congrArg (fun z => 3*N*z) hk,hk]

lemma angular_separation {K A s B q t p N e : ℕ}
    (hn : 32768*q^6 ≤ N) (ht : 0 < t) (hp : p+t=q)
    (hB : 0 < B) (hK : 2*K < 3*B)
    (hf : A*B+1=N) (hr : K*A=s*B^2+3)
    (hc : 3*B*e^2+2*K*N^2+K = 3*B*N^2+3*K*N)
    (hk : 2*q*K ≠ 3*t*B) :
    N^5 < 432*((q:ℤ)*e^2-p*(N:ℤ)^2).natAbs^3 := by
  have hq : 0 < q := by omega
  have hN : 0 < N := lt_of_lt_of_le (by positivity : 0 < 32768*q^6) hn
  let D := ((↑(2*q*K):ℤ)-↑(3*t*B)).natAbs
  have hd : 0 < D := by unfold D; omega
  have hx : 2*q*K = 3*t*B+D ∨ 3*t*B = 2*q*K+D := by unfold D; omega
  have hb := denominator_ratio hB ht (by omega) hd hf hr hx hn
  let X := ((↑(q*e^2):ℤ)-↑(p*N^2)).natAbs
  have ht' : q*e^2 ≤ p*N^2+X ∧ p*N^2 ≤ q*e^2+X := by unfold X; omega
  have hi := angular_finish hn hq hb (angular_transfer hK hp hc ht' hx hN)
  unfold X at hi
  push_cast at hi
  exact hi

/-- For the squared midpoint displacement, every rational direction has
a gap of order N^(-1/3), except for a single explicit conic.
The exceptional parameters obey a cubic congruence and an odd-part test. -/
theorem quadratic_directions {N j q p : ℕ} (hj : 4 ≤ j) (hn : j ≤ N) (hev : Even N)
    (h1 : 2*N-1 ∣ 3*j*(2*N-j)) (h2 : (2*N-1)*(2*N-2) ∣ j*(j-1)*(j-2))
    (hp : p < q) (hc : q.Coprime p) (ht : 32768*q^6 ≤ N) :
    N^5 < 432*((q:ℤ)*((N-j:ℕ):ℤ)^2-p*(N:ℤ)^2).natAbs^3 ∨
      (2*q*(N-j)^2+(q-p) = 2*p*N^2+3*(q-p)*N ∧
       Even (q-p) ∧ (∃ w : ℕ, 27*((q-p)*(N-1))=54*q+2*q^3*w) ∧
       ∀ u : ℕ, u ∣ N → u ∣ 3*j → u^2 ∣ 9*(q-p)) := by
  have hq : 0 < q := by omega
  have hN : 64 ≤ N := by
    have : 0 < q^6 := by positivity
    omega
  obtain ⟨A,B,K,s,hB,_,hs,hf,hr,hd⟩ := split_mid hj hn h1 h2
  have hK := mid_ratio hN hev hn hs hf hr hd
  have he := angular_conic hn hf hd
  have hsum := Nat.add_sub_of_le hp.le
  by_cases hk : 2*q*K = 3*(q-p)*B
  · have ht' := pell_exact hB he hsum hk
    refine Or.inr ⟨ht',?_,pell_lift hf hr hsum hc hk,?_⟩
    · obtain ⟨z,hz⟩ := hev
      have hpar : 2*(q*(N-j)^2)+(q-p) = 2*(p*N^2+3*(q-p)*z) := by
        nlinarith only [ht',congrArg (fun r => 3*(q-p)*r) hz]
      exact even_iff_two_dvd.mpr (by omega)
    · intro u hu hj'
      refine pell_square hu ?_ ht'
      rw [Nat.mul_sub]
      exact Nat.dvd_sub (dvd_mul_of_dvd_right hu _) hj'
  · exact Or.inl (angular_separation ht (by omega) hsum hB hK hf hr he hk)

/-- In particular the separation holds unconditionally for a reduced
fraction with numerator and denominator of different parity. -/
theorem opposite_parities {N j q p : ℕ} (hj : 4 ≤ j) (hn : j ≤ N) (hev : Even N)
    (h1 : 2*N-1 ∣ 3*j*(2*N-j)) (h2 : (2*N-1)*(2*N-2) ∣ j*(j-1)*(j-2))
    (hp : p < q) (hc : q.Coprime p) (ht : 32768*q^6 ≤ N)
    (ho : p%2 ≠ q%2) :
    N^5 < 432*((q:ℤ)*((N-j:ℕ):ℤ)^2-p*(N:ℤ)^2).natAbs^3 := by
  rcases quadratic_directions hj hn hev h1 h2 hp hc ht with h|⟨_,⟨k,hk⟩,_⟩
  · exact h
  · omega

/-- The parameter 11 gives an irrational direction with no exceptional
conic when the odd part of the row divides 3j. -/
theorem eleven_gap {N j h u : ℕ} (hj : 4 ≤ j) (hn : j ≤ N) (hev : Even N)
    (h1 : 2*N-1 ∣ 3*j*(2*N-j)) (h2 : (2*N-1)*(2*N-2) ∣ j*(j-1)*(j-2))
    (hN : N = 2^h*u) (hu : u ∣ 3*j) (ht : 32768*11^6 ≤ N) :
    N^5 < 432*(11*((N-j:ℕ):ℤ)^2-(N:ℤ)^2).natAbs^3 := by
  rcases quadratic_directions hj hn hev h1 h2 (p:=1) (q:=11) (by decide) (by decide) ht
    with h|⟨he,_⟩
  · simpa using h
  · have := no_eleven hj hn h1 h2 hN hu
    norm_num at he
    omega


-- Reducing X, X^3, X^147 modulo 2065. The orbit is closed
-- under squaring. In the exceptional case X=4 take 13 | X^3+1.
set_option maxHeartbeats 3800000 in
lemma seven_select {X : ℕ} (hx : Even X) (hc : X = 4 ∨ X = 2 ∨ X%2065 = 16 ∨ X%2065 = 256 ∨ X%2065 = 1521 ∨ X%2065 = 641 ∨ X%2065 = 2011 ∨ X%2065 = 851 ∨ X%2065 = 1451 ∨ X%2065 = 1166 ∨ X%2065 = 786 ∨ X%2065 = 361 ∨ X%2065 = 226 ∨ X%2065 = 1516 ∨ X%2065 = 1976 ∨ X%2065 = 1726 ∨ X%2065 = 1346 ∨ X%2065 = 711 ∨ X%2065 = 1661 ∨ X%2065 = 81 ∨ X%2065 = 366 ∨ X%2065 = 1796 ∨ X%2065 = 86 ∨ X%2065 = 1201 ∨ X%2065 = 1031 ∨ X%2065 = 1551 ∨ X%2065 = 1941 ∨ X%2065 = 921 ∨ X%2065 = 1591 ∨ X%2065 = 1656) :
    (X^2 = 4 ∨ X^2 = 2 ∨ X^2%2065 = 16 ∨ X^2%2065 = 256 ∨ X^2%2065 = 1521 ∨ X^2%2065 = 641 ∨ X^2%2065 = 2011 ∨ X^2%2065 = 851 ∨ X^2%2065 = 1451 ∨ X^2%2065 = 1166 ∨ X^2%2065 = 786 ∨ X^2%2065 = 361 ∨ X^2%2065 = 226 ∨ X^2%2065 = 1516 ∨ X^2%2065 = 1976 ∨ X^2%2065 = 1726 ∨ X^2%2065 = 1346 ∨ X^2%2065 = 711 ∨ X^2%2065 = 1661 ∨ X^2%2065 = 81 ∨ X^2%2065 = 366 ∨ X^2%2065 = 1796 ∨ X^2%2065 = 86 ∨ X^2%2065 = 1201 ∨ X^2%2065 = 1031 ∨ X^2%2065 = 1551 ∨ X^2%2065 = 1941 ∨ X^2%2065 = 921 ∨ X^2%2065 = 1591 ∨ X^2%2065 = 1656) ∧
    (∃ M d a : ℕ, M ∣ X^d+1 ∧ jacobiSym 2065 M = -1 ∧ d*a = 147 ∧ Odd a) := by
  constructor
  · rcases hc with rfl | rfl | hc
    · decide
    · decide
    right; right
    rw [Nat.pow_mod]
    rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  · have good (d : ℕ) (hd : 0 < d) (R : ℕ) (hr : (X%2065)^d % 2065 = R)
        (hk : jacobiSym (↑R+1) 2065 = -1) : jacobiSym 2065 (X^d+1) = -1 := by
      have ho : Odd (X^d+1) := Even.add_one (hx.pow_of_ne_zero hd.ne')
      have hp := jacobiSym.quadratic_reciprocity_one_mod_four
        (a := 2065) (by decide) ho
      have hg : X^d%2065 = R := by rwa [Nat.pow_mod]
      have hm : (↑(X^d+1):ℤ) % ↑(2065:ℕ) = ((↑R:ℤ)+1) % ↑(2065:ℕ) := by
        have h1 : (X^d+1)%2065 = (R+1)%2065 := by
          rw [Nat.add_mod,Nat.add_mod R,hg,show R%2065 = R by rw [← hg,Nat.mod_mod]]
        exact_mod_cast h1
      exact hp.trans ((jacobiSym.mod_left' hm).trans hk)
    rcases hc with rfl | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact ⟨13,3,49,by decide,by norm_num,by decide,by decide⟩
    · exact ⟨X^147+1,147,1,dvd_refl _,good 147 (by decide) 1058 (by rw [h];decide)
        (by norm_num),by decide,by decide⟩
    · exact ⟨X^3+1,3,49,dvd_refl _,good 3 (by decide) 2031 (by rw [h];decide)
        (by norm_num),by decide,by decide⟩
    · exact ⟨X^3+1,3,49,dvd_refl _,good 3 (by decide) 1156 (by rw [h];decide)
        (by norm_num),by decide,by decide⟩
    · exact ⟨X^1+1,1,147,dvd_refl _,good 1 (by decide) 1521 (by rw [h];decide)
        (by norm_num),by decide,by decide⟩
    · exact ⟨X^1+1,1,147,dvd_refl _,good 1 (by decide) 641 (by rw [h];decide)
        (by norm_num),by decide,by decide⟩
    · exact ⟨X^1+1,1,147,dvd_refl _,good 1 (by decide) 2011 (by rw [h];decide)
        (by norm_num),by decide,by decide⟩
    · exact ⟨X^147+1,147,1,dvd_refl _,good 147 (by decide) 1156 (by rw [h];decide)
        (by norm_num),by decide,by decide⟩
    · exact ⟨X^147+1,147,1,dvd_refl _,good 147 (by decide) 281 (by rw [h];decide)
        (by norm_num),by decide,by decide⟩
    · exact ⟨X^147+1,147,1,dvd_refl _,good 147 (by decide) 491 (by rw [h];decide)
        (by norm_num),by decide,by decide⟩
    · exact ⟨X^3+1,3,49,dvd_refl _,good 3 (by decide) 841 (by rw [h];decide)
        (by norm_num),by decide,by decide⟩
    · exact ⟨X^1+1,1,147,dvd_refl _,good 1 (by decide) 361 (by rw [h];decide)
        (by norm_num),by decide,by decide⟩
    · exact ⟨X^1+1,1,147,dvd_refl _,good 1 (by decide) 226 (by rw [h];decide)
        (by norm_num),by decide,by decide⟩
    · exact ⟨X^1+1,1,147,dvd_refl _,good 1 (by decide) 1516 (by rw [h];decide)
        (by norm_num),by decide,by decide⟩
    · exact ⟨X^1+1,1,147,dvd_refl _,good 1 (by decide) 1976 (by rw [h];decide)
        (by norm_num),by decide,by decide⟩
    · exact ⟨X^147+1,147,1,dvd_refl _,good 147 (by decide) 1051 (by rw [h];decide)
        (by norm_num),by decide,by decide⟩
    · exact ⟨X^3+1,3,49,dvd_refl _,good 3 (by decide) 911 (by rw [h];decide)
        (by norm_num),by decide,by decide⟩
    · exact ⟨X^3+1,3,49,dvd_refl _,good 3 (by decide) 1856 (by rw [h];decide)
        (by norm_num),by decide,by decide⟩
    · exact ⟨X^1+1,1,147,dvd_refl _,good 1 (by decide) 1661 (by rw [h];decide)
        (by norm_num),by decide,by decide⟩
    · exact ⟨X^1+1,1,147,dvd_refl _,good 1 (by decide) 81 (by rw [h];decide)
        (by norm_num),by decide,by decide⟩
    · exact ⟨X^1+1,1,147,dvd_refl _,good 1 (by decide) 366 (by rw [h];decide)
        (by norm_num),by decide,by decide⟩
    · exact ⟨X^147+1,147,1,dvd_refl _,good 147 (by decide) 1856 (by rw [h];decide)
        (by norm_num),by decide,by decide⟩
    · exact ⟨X^147+1,147,1,dvd_refl _,good 147 (by decide) 316 (by rw [h];decide)
        (by norm_num),by decide,by decide⟩
    · exact ⟨X^147+1,147,1,dvd_refl _,good 147 (by decide) 736 (by rw [h];decide)
        (by norm_num),by decide,by decide⟩
    · exact ⟨X^3+1,3,49,dvd_refl _,good 3 (by decide) 771 (by rw [h];decide)
        (by norm_num),by decide,by decide⟩
    · exact ⟨X^1+1,1,147,dvd_refl _,good 1 (by decide) 1551 (by rw [h];decide)
        (by norm_num),by decide,by decide⟩
    · exact ⟨X^1+1,1,147,dvd_refl _,good 1 (by decide) 1941 (by rw [h];decide)
        (by norm_num),by decide,by decide⟩
    · exact ⟨X^1+1,1,147,dvd_refl _,good 1 (by decide) 921 (by rw [h];decide)
        (by norm_num),by decide,by decide⟩
    · exact ⟨X^1+1,1,147,dvd_refl _,good 1 (by decide) 1591 (by rw [h];decide)
        (by norm_num),by decide,by decide⟩
    · exact ⟨X^147+1,147,1,dvd_refl _,good 147 (by decide) 1786 (by rw [h];decide)
        (by norm_num),by decide,by decide⟩


lemma seven_nonsquare {N e M : ℕ} (he : 7*e^2+1 = 5*N^2+3*N)
    (hd : M ∣ N+8) (hs : jacobiSym 2065 M = -1) : False := by
  obtain ⟨z,hz⟩ := hd
  have hi : (7:ℤ)*(e:ℤ)^2+1 = 5*(N:ℤ)^2+3*(N:ℤ) := by exact_mod_cast he
  have hj : (N:ℤ)+8 = (M:ℤ)*z := by exact_mod_cast hz
  have hp : (7*(e:ℤ))^2 = 2065+M*((35*(N:ℤ)-259)*z) := by
    linear_combination 7*hi+(35*(N:ℤ)-259)*hj
  have hm : (7*(e:ℤ))^2 % M = 2065 % (M:ℤ) := by rw [hp,Int.add_mul_emod_self_left]
  have := (jacobiSym.mod_left' hm).trans hs
  rw [jacobiSym.pow_left] at this
  nlinarith only [this,sq_nonneg (jacobiSym (7*(e:ℤ)) M)]

lemma seven_descent {N e : ℕ} (he : 7*e^2+1=5*N^2+3*N)
    (m : ℕ) (hm : 0 < m) (X : ℕ) (hx : Even X)
    (hc : X = 4 ∨ X = 2 ∨ X%2065 = 16 ∨ X%2065 = 256 ∨ X%2065 = 1521 ∨ X%2065 = 641 ∨ X%2065 = 2011 ∨ X%2065 = 851 ∨ X%2065 = 1451 ∨ X%2065 = 1166 ∨ X%2065 = 786 ∨ X%2065 = 361 ∨ X%2065 = 226 ∨ X%2065 = 1516 ∨ X%2065 = 1976 ∨ X%2065 = 1726 ∨ X%2065 = 1346 ∨ X%2065 = 711 ∨ X%2065 = 1661 ∨ X%2065 = 81 ∨ X%2065 = 366 ∨ X%2065 = 1796 ∨ X%2065 = 86 ∨ X%2065 = 1201 ∨ X%2065 = 1031 ∨ X%2065 = 1551 ∨ X%2065 = 1941 ∨ X%2065 = 921 ∨ X%2065 = 1591 ∨ X%2065 = 1656)
    (hN : N = 8*X^(147*m)) : False := by
  induction m using Nat.strong_induction_on generalizing X with
  | h m ih =>
    obtain ⟨hstep,M,d,a,hd,hj,ha,hoa⟩ := seven_select hx hc
    rcases Nat.even_or_odd m with ⟨k,hk⟩ | ho
    · apply ih k (by omega) (by omega) (X^2) (hx.pow_of_ne_zero (by decide)) hstep
      rw [← pow_mul,show 2*(147*k)=147*m by omega,hN]
    · have hdv : X^d+1 ∣ (X^d)^(a*m)+1 := by
        simpa using (hoa.mul ho).nat_add_dvd_pow_add_pow (x := X^d) (y := 1)
      rw [← pow_mul,← mul_assoc,ha] at hdv
      apply seven_nonsquare he _ hj
      rw [hN,show 8*X^(147*m)+8=8*(X^(147*m)+1) by ring]
      exact dvd_mul_of_dvd_right (dvd_trans hd hdv) _


set_option maxHeartbeats 1200000 in
lemma seven_exponent {h : ℕ} (hn : 2^h % 343 = 8) : h%147 = 3 := by
  have hi (k : ℕ) : (2^147)^k % 343 = 1 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ,Nat.mul_mod,ih,one_mul]
      decide
  have he : 2^h % 343 = 2^(h%147) % 343 := by
    conv_lhs => rw [← Nat.mod_add_div h 147,pow_add,pow_mul,Nat.mul_mod,hi,mul_one,Nat.mod_mod]
  rw [he] at hn
  have hb := Nat.mod_lt h (by decide : 0 < 147)
  generalize h%147 = r at *
  interval_cases r <;> first | exact absurd hn (by decide) | decide

theorem seven_pure {h e : ℕ} (hN : 8 < 2^h) (hm : 2^h % 343 = 8) :
    7*e^2+1 ≠ 5*(2^h)^2+3*2^h := by
  intro he
  have hr := seven_exponent hm
  have hu : 3 < h := by
    by_contra! hb
    exact (Nat.not_le_of_lt hN) (Nat.pow_le_pow_right (by decide) hb)
  apply seven_descent he (h/147) (by omega) 2 (by decide) (by decide)
  conv_lhs => rw [show h=3+147*(h/147) by omega,pow_add]
  rfl

theorem seven_reject {N j h u : ℕ} (hN : N=2^h*u) (hu : u ∣ 3*j)
    (hn : 8 < N)
    (he : 2*7*(N-j)^2+(7-5) = 2*5*N^2+3*(7-5)*N)
    (hmod : ∃ w : ℕ, 27*((7-5)*(N-1))=54*7+2*7^3*w)
    (hdiv : ∀ v : ℕ, v ∣ N → v ∣ 3*j → v^2 ∣ 9*(7-5)) : False := by
  have hs : 7*(N-j)^2+1 = 5*N^2+3*N := by omega
  have hd : u ∣ N := hN.symm ▸ dvd_mul_left u _
  have h : u^2 ∣ 18 := hdiv u hd hu
  have h0 : 0 < u := Nat.pos_of_dvd_of_pos hd (by omega)
  have h4 : u ≤ 4 := by nlinarith only [Nat.le_of_dvd (by decide : 0 < 18) h]
  have h3 : ¬3 ∣ N := by
    intro h3
    have h := congrArg (fun z : ℕ => z%3) hs
    rw [Nat.add_mod,Nat.add_mod (5*N^2),Nat.mul_mod 7,Nat.pow_mod (N-j),
      Nat.mul_mod 5,Nat.pow_mod N,Nat.mul_mod 3,Nat.mod_eq_zero_of_dvd h3] at h
    have hl := Nat.mod_lt (N-j) (by decide : 0 < 3)
    generalize (N-j)%3 = r at *
    interval_cases r <;> exact absurd h (by decide)
  have hu3 : ¬3 ∣ u := fun h => h3 (dvd_trans h hd)
  have hu1 : u = 1 := by interval_cases u <;> norm_num at *
  obtain ⟨w,hw⟩ := hmod
  have hm : N%343 = 8 := by omega
  rw [hu1,mul_one] at hN
  rw [hN] at hn hm hs
  exact seven_pure hn hm hs


/-- A second quadratic irrational limit. Since the Pell exceptional
case is ruled out by seven_reject, the quantitative gap is unconditional
under the index-three hypotheses and this explicit size threshold. -/
theorem seven_gap {N j h u : ℕ} (hj : 4 ≤ j) (hn : j ≤ N) (hev : Even N)
    (h1 : 2*N-1 ∣ 3*j*(2*N-j)) (h2 : (2*N-1)*(2*N-2) ∣ j*(j-1)*(j-2))
    (hN : N = 2^h*u) (hu : u ∣ 3*j) (ht : 32768*7^6 ≤ N) :
    N^5 < 432*(7*((N-j:ℕ):ℤ)^2-5*(N:ℤ)^2).natAbs^3 := by
  rcases quadratic_directions hj hn hev h1 h2 (p:=5) (q:=7) (by decide) (by decide) ht
    with h|⟨he,_,hm,hd⟩
  · exact h
  · exact False.elim (seven_reject hN hu (by omega) he hm hd)


lemma reduce_power {p P a i : ℕ} (h : 2^P % p=1) :
    (2^i*a)%p=(2^(i%P)*a)%p := by
  have h1 : 1%p=1 := by rw [←h,Nat.mod_mod]
  have hpow (t : ℕ) : (2^P)^t%p=1 := by
    induction t with
    | zero => rw [pow_zero,h1]
    | succ t ih => rw [pow_succ,Nat.mul_mod,ih,h,one_mul,h1]
  have he : 2^i%p=2^(i%P)%p := by
    conv_lhs => rw [←Nat.mod_add_div i P,pow_add,pow_mul,Nat.mul_mod,hpow,mul_one,Nat.mod_mod]
  rw [Nat.mul_mod,he,←Nat.mul_mod]

lemma residue_period {B K H i a m P : ℕ}
    (hp : H=2^i*a) (hd : B^3 ∣ K*H-(B+K)) (hb : B+K ≤ K*H)
    (hm : m ∣ B^3) (ht : 2^P%m=1) :
    (K*(2^(i%P)*a))%m=(B+K)%m := by
  have hg := Nat.mod_eq_zero_of_dvd (dvd_trans hm hd)
  have he : K*H%m=(B+K)%m := by
    conv_lhs => rw [← Nat.sub_add_cancel hb,Nat.add_mod,hg,zero_add,Nat.mod_mod]
  rw [hp,Nat.mul_mod,reduce_power ht] at he
  rw [Nat.mul_mod];exact he

lemma periodic_test {B K H d i a : ℕ} (P m p q : ℕ)
    (hp : H=2^i*a) (ha : a=1 ∨ a=3)
    (hd : B^3 ∣ K*H-(B+K)) (hb : B+K ≤ K*H)
    (he : (B-2*K)*H^2+3*K*H=B^3*d^2+K)
    (ht : 0 < P ∧ m ∣ B^3 ∧ 2^P%m=1 ∧ 0 < p ∧ 2^P%p=1 ∧ 0 < q ∧ 2^P%q=1)
    (check : ∀ r : Fin P, ∀ b : Fin 4, b.val=1 ∨ b.val=3 →
      let n := 2^r.val*b.val
      let f := fun t => ∀ z : Fin t, ((B-2*K)*n^2+3*K*n)%t ≠ (B^3*z.val^2+K)%t
      (K*n)%m=(B+K)%m → f p ∨ f q) : False := by
  obtain ⟨hP,hm,ht,hp0,hp1,hq0,hq1⟩ := ht
  have test {t : ℕ} (h0 : 0 < t) (h1 : 2^P%t=1) :
      ¬∀ z : Fin t, ((B-2*K)*(2^(i%P)*a)^2+3*K*(2^(i%P)*a))%t ≠
        (B^3*z.val^2+K)%t := by
    intro h
    apply h ⟨d%t,Nat.mod_lt d h0⟩
    have aux := congrArg (fun x : ℕ => x%t) he
    rw [hp,Nat.add_mod,Nat.mul_mod (B-2*K),Nat.pow_mod (2^i*a),Nat.mul_mod (3*K),
      reduce_power h1,Nat.add_mod (B^3*d^2),Nat.mul_mod (B^3),Nat.pow_mod d] at aux
    rw [Nat.add_mod,Nat.mul_mod (B-2*K),Nat.pow_mod (2^(i%P)*a),Nat.mul_mod (3*K),
        Nat.add_mod (B^3*_),Nat.mul_mod (B^3)]
    exact aux
  exact (check ⟨i%P,Nat.mod_lt i hP⟩ ⟨a,by omega⟩ ha (residue_period hp hd hb hm ht)).elim
    (test hp0 hp1) (test hq0 hq1)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
lemma period_choices {B K H d i a : ℕ}
    (hp : H=2^i*a) (ha : a=1 ∨ a=3)
    (hd : B^3 ∣ K*H-(B+K)) (hb : B+K ≤ K*H)
    (he : (B-2*K)*H^2+3*K*H=B^3*d^2+K)
    (h : B=13 ∧ K=3 ∨ B=15 ∧ K=4 ∨ B=17 ∧ K=7 ∨ B=19 ∧ K=5) : False := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact periodic_test 156 169 53 79 hp ha hd hb he (by decide +kernel) (by decide +kernel)
  · exact periodic_test 60 225 7 7 hp ha hd hb he (by decide +kernel) (by decide +kernel)
  · exact periodic_test 408 289 409 3061 hp ha hd hb he (by decide +kernel) (by decide +kernel)
  · exact periodic_test 342 361 571 7 hp ha hd hb he (by decide +kernel) (by decide +kernel)

-- In the case B=15, K=1 the initial value is 16 and the three
-- available exponents 3, 5 and 9 suffice.
set_option maxHeartbeats 2700000 in
lemma fifteen_select {X : ℕ} (hx : Even X) (hc : X%49185=16 ∨ X%49185=256 ∨ X%49185=16351 ∨ X%49185=34726 ∨ X%49185=26431 ∨ X%49185=23206 ∨ X%49185=41056 ∨ X%49185=25186 ∨ X%49185=44836 ∨ X%49185=26761 ∨ X%49185=17521 ∨ X%49185=21856) :
    (X^2%49185=16 ∨ X^2%49185=256 ∨ X^2%49185=16351 ∨ X^2%49185=34726 ∨ X^2%49185=26431 ∨ X^2%49185=23206 ∨ X^2%49185=41056 ∨ X^2%49185=25186 ∨ X^2%49185=44836 ∨ X^2%49185=26761 ∨ X^2%49185=17521 ∨ X^2%49185=21856) ∧
    (∃ M d a : ℕ, M ∣ X^d+1 ∧ jacobiSym 49185 M = -1 ∧ d*a = 45 ∧ Odd a) := by
  constructor
  · rw [Nat.pow_mod]
    rcases hc with h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide
  · have good (d : ℕ) (hd : 0 < d) (R : ℕ) (hr : (X%49185)^d % 49185 = R)
        (hk : jacobiSym (↑R+1) 49185 = -1) : jacobiSym 49185 (X^d+1) = -1 := by
      have ho : Odd (X^d+1) := Even.add_one (hx.pow_of_ne_zero hd.ne')
      have hp := jacobiSym.quadratic_reciprocity_one_mod_four
        (a := 49185) (by decide) ho
      have hg : X^d%49185 = R := by rwa [Nat.pow_mod]
      have hm : (↑(X^d+1):ℤ) % ↑(49185:ℕ) = ((↑R:ℤ)+1) % ↑(49185:ℕ) := by
        have h1 : (X^d+1)%49185 = (R+1)%49185 := by
          rw [Nat.add_mod,Nat.add_mod R,hg,show R%49185 = R by rw [← hg,Nat.mod_mod]]
        exact_mod_cast h1
      exact hp.trans ((jacobiSym.mod_left' hm).trans hk)
    rcases hc with h|h|h|h|h|h|h|h|h|h|h|h
    · exact ⟨X^3+1,3,15,dvd_refl _,good 3 (by decide) 4096 (by rw [h];decide) (by norm_num),by decide,by decide⟩
    · exact ⟨X^9+1,9,5,dvd_refl _,good 9 (by decide) 27991 (by rw [h];decide) (by norm_num),by decide,by decide⟩
    · exact ⟨X^5+1,5,9,dvd_refl _,good 5 (by decide) 33871 (by rw [h];decide) (by norm_num),by decide,by decide⟩
    · exact ⟨X^3+1,3,15,dvd_refl _,good 3 (by decide) 1621 (by rw [h];decide) (by norm_num),by decide,by decide⟩
    · exact ⟨X^3+1,3,15,dvd_refl _,good 3 (by decide) 20836 (by rw [h];decide) (by norm_num),by decide,by decide⟩
    · exact ⟨X^3+1,3,15,dvd_refl _,good 3 (by decide) 32086 (by rw [h];decide) (by norm_num),by decide,by decide⟩
    · exact ⟨X^5+1,5,9,dvd_refl _,good 5 (by decide) 38191 (by rw [h];decide) (by norm_num),by decide,by decide⟩
    · exact ⟨X^3+1,3,15,dvd_refl _,good 3 (by decide) 1081 (by rw [h];decide) (by norm_num),by decide,by decide⟩
    · exact ⟨X^9+1,9,5,dvd_refl _,good 9 (by decide) 22861 (by rw [h];decide) (by norm_num),by decide,by decide⟩
    · exact ⟨X^3+1,3,15,dvd_refl _,good 3 (by decide) 48061 (by rw [h];decide) (by norm_num),by decide,by decide⟩
    · exact ⟨X^3+1,3,15,dvd_refl _,good 3 (by decide) 33751 (by rw [h];decide) (by norm_num),by decide,by decide⟩
    · exact ⟨X^3+1,3,15,dvd_refl _,good 3 (by decide) 5401 (by rw [h];decide) (by norm_num),by decide,by decide⟩

lemma fifteen_nonsquare {N e M : ℕ} (he : 15*e^2+1 = 13*N^2+3*N)
    (hd : M ∣ N+16) (hs : jacobiSym 49185 M = -1) : False := by
  obtain ⟨z,hz⟩ := hd
  have hi : (15:ℤ)*(e:ℤ)^2+1 = 13*(N:ℤ)^2+3*(N:ℤ) := by exact_mod_cast he
  have hj : (N:ℤ)+16 = (M:ℤ)*z := by exact_mod_cast hz
  have hp : (15*(e:ℤ))^2 = 49185+M*((195*(N:ℤ)-3075)*z) := by
    linear_combination 15*hi+(195*(N:ℤ)-3075)*hj
  have hm : (15*(e:ℤ))^2 % M = 49185 % (M:ℤ) := by rw [hp,Int.add_mul_emod_self_left]
  have := (jacobiSym.mod_left' hm).trans hs
  rw [jacobiSym.pow_left] at this
  nlinarith only [this,sq_nonneg (jacobiSym (15*(e:ℤ)) M)]

lemma fifteen_descent {N e : ℕ} (he : 15*e^2+1=13*N^2+3*N)
    (m : ℕ) (hm : 0 < m) (X : ℕ) (hx : Even X)
    (hc : X%49185=16 ∨ X%49185=256 ∨ X%49185=16351 ∨ X%49185=34726 ∨ X%49185=26431 ∨ X%49185=23206 ∨ X%49185=41056 ∨ X%49185=25186 ∨ X%49185=44836 ∨ X%49185=26761 ∨ X%49185=17521 ∨ X%49185=21856)
    (hN : N = 16*X^(45*m)) : False := by
  induction m using Nat.strong_induction_on generalizing X with
  | h m ih =>
    obtain ⟨hstep,M,d,a,hd,hj,ha,hoa⟩ := fifteen_select hx hc
    rcases Nat.even_or_odd m with ⟨k,hk⟩ | ho
    · apply ih k (by omega) (by omega) (X^2) (hx.pow_of_ne_zero (by decide)) hstep
      rw [← pow_mul,show 2*(45*k)=45*m by omega,hN]
    · have hdv : X^d+1 ∣ (X^d)^(a*m)+1 := by
        simpa using (hoa.mul ho).nat_add_dvd_pow_add_pow (x := X^d) (y := 1)
      rw [← pow_mul,← mul_assoc,ha] at hdv
      apply fifteen_nonsquare he _ hj
      rw [hN,show 16*X^(45*m)+16=16*(X^(45*m)+1) by ring]
      exact dvd_mul_of_dvd_right (dvd_trans hd hdv) _

set_option maxRecDepth 3000 in
lemma fifteen_small {H d i a : ℕ} (hp : H=2^i*a) (ha : a=1 ∨ a=3)
    (hn : 64 ≤ H)
    (hd : 15^3 ∣ 1*H-(15+1)) (hb : 15+1 ≤ 1*H)
    (he : (15-2*1)*H^2+3*1*H=15^3*d^2+1) : False := by
  have hr := residue_period (P:=180) (m:=675) hp hd hb (by decide) (by decide)
  have check : ∀ r : Fin 180, ∀ b : Fin 4, b.val=1 ∨ b.val=3 →
      (1*(2^r.val*b.val))%675=(15+1)%675 → b.val=1 ∧ r.val=4 := by decide +kernel
  obtain ⟨ha1,hr1⟩ := check ⟨i%180,Nat.mod_lt i (by decide)⟩ ⟨a,by omega⟩ ha hr
  change a=1 at ha1
  change i%180=4 at hr1
  rw [ha1,mul_one] at hp
  have hi : 4 < i := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have hs : 15*(15*d)^2+1=13*H^2+3*H := by norm_num at he; nlinarith only [he]
  apply fifteen_descent hs (i/180) (by omega) 16 (by decide) (by decide)
  rw [hp,show (16:ℕ)=2^4 by decide,←pow_mul,←pow_add,show 4+4*(45*(i/180))=i by omega]

lemma neg_square32 {X W : ℕ} (h : 32 ∣ X^2+W) :
    W%32=0 ∨ W%32=7 ∨ W%32=15 ∨ W%32=16 ∨ W%32=23 ∨ W%32=28 ∨ W%32=31 := by
  have he := Nat.mod_eq_zero_of_dvd h
  rw [Nat.add_mod,Nat.pow_mod] at he
  have hl := Nat.mod_lt X (by decide : 0 < 32)
  generalize X%32 = r at *
  interval_cases r <;> norm_num at he <;> omega

set_option maxHeartbeats 600000 in
lemma seven_small {H k v s d A : ℕ} (hN : 64 ≤ H*v)
    (hK : k*v^2 = 1) (hf : A*7+1=H*v) (hr : k*v^2*A=s*7^2+1)
    (hq : 5*H^2+3*k*v*H=7^3*d^2+k)
    {i a : ℕ} (ha : a=1 ∨ a=3) (hp : H=2^i*a) : False := by
  have hk : k = 1 := Nat.eq_one_of_dvd_one ⟨v^2,hK.symm⟩
  have hv : v = 1 := by
    have : v^2 = 1 := Nat.eq_one_of_dvd_one ⟨k,by rw [mul_comm,hK]⟩
    nlinarith
  subst k
  subst v
  norm_num at hr hf hN hq
  have hs : 7*(7*d)^2+1 = 5*H^2+3*H := by nlinarith only [hq]
  have hm : H%343=8 := by omega
  rcases ha with rfl|rfl
  · rw [mul_one] at hp
    rw [hp] at hN hs hm
    exact seven_pure (by omega) hm hs
  · have hp3 : H%3 = 0 := by rw [hp,Nat.mul_mod_left]
    clear hr hq hm hN hf hp hK
    have h := congrArg (fun z : ℕ => z%3) hs
    rw [Nat.add_mod,Nat.add_mod (5*H^2),Nat.mul_mod 7,Nat.pow_mod (7*d),
      Nat.mul_mod 5,Nat.pow_mod H,Nat.mul_mod 3,hp3] at h
    have hl := Nat.mod_lt (7*d) (by decide : 0 < 3)
    generalize (7*d)%3 = r at *
    interval_cases r <;> exact absurd h (by decide)

set_option maxHeartbeats 1400000 in
lemma short_middle {H A B k v s d : ℕ} {a i : ℕ} (ha : a=1 ∨ a=3) (hp : H=2^i*a)
    (hv0 : Odd v) (hv : 32 ∣ H) (hn : 64 ≤ H*v)
    (hf : A*B+1=H*v) (hB : 2*(k*v^2) < B) (hr : k*v^2*A=s*B^2+1)
    (hg : k*A^3=s*H^2+d^2) : 23 ≤ B := by
  have he := eleven_step ha hp hf hr hg hn
  have ho := dvd_mul_of_dvd_left hv v
  have hk : 0 < k*v^2 := Nat.pos_of_mul_pos_right (show 0 < k*v^2*A by omega)
  have hodd : ¬2 ∣ B := by
    intro h
    have : 2 ∣ A*B := dvd_mul_of_dvd_right h _
    omega
  have hc := reciprocal hf hr hg (Nat.sub_add_cancel hB.le)
  have hd : 32 ∣ B^3*d^2+k := by
    rw [←hc]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_pow hv (by decide : 2 ≠ 0)) _)
      (dvd_mul_of_dvd_right hv _)
  have hm : 32 ∣ (v*B^2*d)^2+k*v^2*B := by
    rw [show (v*B^2*d)^2+k*v^2*B=v^2*B*(B^3*d^2+k) by ring]
    exact dvd_mul_of_dvd_right hd _
  have ht := neg_square32 hm
  by_contra! h

  have h21 : B=21 → k*v^2 ≠ 3 := by
    intro hj h3
    rw [hj,h3] at hr
    omega
  have hh : B=7 ∧ k*v^2=1 ∨ B=15 ∧ k*v^2=1 ∨ B=13 ∧ k*v^2=3 ∨
      B=15 ∧ k*v^2=4 ∨ B=17 ∧ k*v^2=7 ∨ B=19 ∧ k*v^2=5 := by
    clear hc hd hm ho hr hf hn hp ha hv hv0 hg
    have hb : B=1 ∨ B=3 ∨ B=5 ∨ B=7 ∨ B=9 ∨ B=11 ∨ B=13 ∨ B=15 ∨ B=17 ∨ B=19 ∨ B=21 := by omega
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  rcases hh with ⟨rfl,hK⟩|hh
  · rw [hK] at hc
    exact seven_small hn hK hf hr hc ha hp
  have hv1 : v=1 := by
    have hv2 := Nat.le_mul_of_pos_left (v^2) (show 0 < k from Nat.pos_of_mul_pos_right hk)
    have hv3 : v^2 ≤ 7 := by omega
    obtain ⟨t,ht⟩ := hv0
    by_contra h
    have := Nat.pow_le_pow_left (show 3 ≤ v by omega) 2
    omega
  have hu := dual hf hr
  subst v
  simp only [one_pow,mul_one] at hu hh hc hn
  have ht : B^3 ∣ k*H-(B+k) := ⟨s,by rw [mul_comm (B^3)];omega⟩
  have hs : B+k ≤ k*H := by omega
  rcases hh with ⟨rfl,rfl⟩|hh
  · exact fifteen_small hp ha hn ht hs hc
  exact period_choices hp ha ht hs hc hh

-- A balanced finite conjunction. The cutoff avoids visiting empty subtrees.
lemma on_block (p : ℕ → Bool) (n i : ℕ) (hi : i < n) (depth start : ℕ)
    (hl : start ≤ i) (hr : i < start+2^depth)
    (h : Nat.rec (motive := fun _ => ℕ → Bool)
      (fun a => cond (Nat.ble n a) true (p a))
      (fun j prev a => cond (Nat.ble n a) true (prev a && prev (Nat.add a (Nat.pow 2 j))))
      depth start = true) : p i = true := by
  induction depth generalizing start with
  | zero =>
    have hs : i = start := by simp at hr; omega
    subst start
    change cond (Nat.ble n i) true (p i) = true at h
    have hn : Nat.ble n i = false := Bool.eq_false_iff.mpr fun e =>
      (Nat.not_le_of_lt hi) (Nat.ble_eq.mp e)
    rwa [hn, Bool.cond_false] at h
  | succ j ih =>
    have hn : Nat.ble n start = false := by
      apply Bool.eq_false_iff.mpr
      intro e
      have := Nat.ble_eq.mp e
      omega
    simp only [hn, Bool.cond_false, Bool.and_eq_true] at h
    have hh : 2^(j+1) = 2^j+2^j := by ring
    by_cases lt : i < start+2^j
    · exact ih start hl lt h.1
    · exact ih (start+2^j) (by omega) (by omega) h.2

-- For each coefficient, a proposed floor is checked by two integer inequalities.
lemma floor_obstruction {a : ℕ} (hb : k*a^3 ≤ s*H^2)
    (ht : (a+1)^2 < v^2*(k*(a+1)^3-s*H^2))
    (hd : v*d < A) (hd0 : 0 < d)
    (hl : k*(A-1)^3 < s*H^2) (hg : k*A^3 = s*H^2+d^2) :
    False := by
  have he : a < A := by
    by_contra! h
    have hc := Nat.mul_le_mul_left k (Nat.pow_le_pow_left h 3)
    have : 0 < d^2 := by positivity
    omega
  have hA : a+1 = A := by
    by_contra h
    have hc := Nat.mul_le_mul_left k (Nat.pow_le_pow_left (by omega : a+1 ≤ A-1) 3)
    have he' : k*(a+1)^3-s*H^2 = 0 := by omega
    rw [he', mul_zero] at ht
    omega
  rw [hA, hg, Nat.add_sub_cancel_left, ← mul_pow] at ht
  exact (Nat.not_le_of_lt ht) (Nat.pow_le_pow_left hd.le 2)

lemma whole_block (p : ℕ → Bool) (i depth start : ℕ)
    (hl : start ≤ i) (hr : i < start+2^depth)
    (h : Nat.rec (motive := fun _ => ℕ → Bool) p
      (fun j prev a => prev a && prev (Nat.add a (Nat.pow 2 j))) depth start = true) :
    p i = true := by
  induction depth generalizing start with
  | zero =>
    have hs : i = start := by simp at hr; omega
    subst start
    exact h
  | succ j ih =>
    have hh : 2^(j+1) = 2^j+2^j := by ring
    have hp := Bool.and_eq_true_iff.mp h
    by_cases lt : i < start+2^j
    · exact ih start hl lt hp.1
    · exact ih (start+2^j) (by omega) (by omega) hp.2

lemma first_row {V : ℕ} (hv : V ≤ v)
    (hl : 1*(A-1)^3 < s*H^2)
    (hd0 : 0 < d) (hd : v*d < A) (hg : 1*A^3 = s*H^2+d^2)
    (step base i depth start : ℕ) (hi : s = base+step*i)
    (hlow : start ≤ i) (hhi : i < start+2^depth) (f : ℕ → ℕ)
    (h : Nat.rec (motive := fun _ => ℕ → Bool)
      (fun j =>
        let w := Nat.mul (Nat.add base (Nat.mul step j)) (Nat.mul H H)
        let a := f w
        let b := Nat.add a 1
        Nat.ble (Nat.pow a 3) w &&
          Nat.blt (Nat.mul b b) (Nat.mul (Nat.mul V V) (Nat.sub (Nat.pow b 3) w)))
      (fun j prev a => prev a && prev (Nat.add a (Nat.pow 2 j))) depth start = true) :
    False := by
  have good := whole_block _ i depth start hlow hhi h
  change (Nat.ble (f ((base+step*i)*(H*H))^3) ((base+step*i)*(H*H)) &&
    Nat.blt ((f ((base+step*i)*(H*H))+1)*(f ((base+step*i)*(H*H))+1))
      (V*V*((f ((base+step*i)*(H*H))+1)^3 -
        (base+step*i)*(H*H)))) = true at good
  rw [← hi, ← sq H, ← sq V, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, ← sq] at good
  apply floor_obstruction (a := f (s*H^2)) _ _ hd hd0 hl hg
  · rw [one_mul]; exact good.1
  · rw [one_mul]; exact good.2.trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hv 2))


lemma rectangle {R V j : ℕ} (hk : 0 < k) (hv : V ≤ v)
    (hw : k^2*s ≤ R) (hl : k*(A-1)^3 < s*H^2)
    (hd0 : 0 < d) (hd : v*d < A) (hg : k*A^3 = s*H^2+d^2)
    (f useK : ℕ → ℕ) (eligible : ℕ → Bool)
    (hK : useK k = 1) (hs : eligible s = true)
    (hj : s = (if k % 2 = 1 then 8 else if k % 8 = 4 then 3 else 7)+8*j)
    (x dx y dy : ℕ) (hx : x ≤ k) (hx' : k < x+2^dx) (hy : y ≤ j) (hy' : j < y+2^dy)
    (h : (let run := fun (p : ℕ → Bool) (n depth start : ℕ) =>
            Nat.rec (motive := fun _ => ℕ → Bool)
              (fun a => cond (Nat.ble n a) true (p a))
              (fun i prev a => cond (Nat.ble n a) true (prev a && prev (Nat.add a (Nat.pow 2 i))))
              depth start
          let row := fun w =>
            let odd := Nat.beq (Nat.mod w 2) 1
            let base := cond odd 8 (cond (Nat.beq (Nat.mod w 8) 4) 3 7)
            let good := fun i =>
              let t := Nat.add base (Nat.mul 8 i)
              let W := Nat.mul t (Nat.mul H H)
              let a := f (Nat.div W w)
              let b := Nat.add a 1
              cond (eligible t)
                (Nat.ble (Nat.mul w (Nat.pow a 3)) W &&
                  Nat.blt (Nat.mul b b) (Nat.mul (Nat.mul V V)
                    (Nat.sub (Nat.mul w (Nat.pow b 3)) W))) true
            cond (Nat.beq (useK w) 1)
              (run good (Nat.add (Nat.div (Nat.div R (Nat.mul w w)) 8) 1) dy y) true
          run row (Nat.add x (Nat.pow 2 dx)) dx x) = true) : False := by
  have row := on_block _ (x+2^dx) k hx' dx x hx hx' h
  dsimp only at row
  rw [hK] at row
  let base := cond (Nat.beq (Nat.mod k 2) 1) 8 (cond (Nat.beq (Nat.mod k 8) 4) 3 7)
  have hj' : base+8*j = s := by
    have h1 : cond (Nat.beq (Nat.mod k 2) 1) 8 (cond (Nat.beq (Nat.mod k 8) 4) 3 7) =
        if k % 2 = 1 then 8 else if k % 8 = 4 then 3 else 7 := by
      change cond (Nat.beq (k % 2) 1) 8 (cond (Nat.beq (k % 8) 4) 3 7) = _
      have a := Nat.mod_lt k (by decide : 0 < 2)
      have b := Nat.mod_lt k (by decide : 0 < 8)
      interval_cases k % 2 <;> interval_cases k % 8 <;> decide
    rw [hj, ← h1]
  have hjn : j < R / (k*k) / 8+1 := by
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [mul_comm j 8, mul_comm _ (k*k), ← sq]
    exact le_trans (Nat.mul_le_mul_left _ (by omega)) hw
  have good := on_block _ (R / (k*k) / 8+1) j hjn dy y hy hy' row
  change cond (eligible (base+8*j))
    (Nat.ble (k*f ((base+8*j)*(H*H) / k)^3) ((base+8*j)*(H*H)) &&
      Nat.blt ((f ((base+8*j)*(H*H) / k)+1)*(f ((base+8*j)*(H*H) / k)+1))
        (V*V*(k*(f ((base+8*j)*(H*H) / k)+1)^3 -
          (base+8*j)*(H*H)))) true = true at good
  rw [hj', hs, Bool.cond_true, ← sq H, ← sq V, Bool.and_eq_true, Nat.ble_eq,
    Nat.blt_eq, ← sq] at good
  exact floor_obstruction good.1
    (good.2.trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hv 2))) hd hd0 hl hg


-- These four families of rectangles cover the smaller columns (k ≥ 2).
lemma groups {R j : ℕ} (hk : 2 ≤ k) (hR : R ≤ 36607164) (hs : 0 < s)
    (hw : k^2*s ≤ R) (hj : 8*j ≤ s) :
    ∃ x dx y dy : ℕ, x ≤ k ∧ k < x+2^dx ∧ y ≤ j ∧ j < y+2^dy ∧
      ((2 ≤ x ∧ x < 32 ∧ dx = 0 ∧ dy = 14 ∧
         ∃ m, y = 16384*m ∧ m ≤ R / (x^2*131072)) ∨
        (dx = 3 ∧ y = 0 ∧ dy = 13 ∧ ∃ m, x = 8*m ∧ 4 ≤ m ∧ m < 16) ∨
        (dx = 7 ∧ y = 0 ∧ dy = 9 ∧ ∃ m, x = 128*m ∧ 1 ≤ m ∧ m < 4) ∨
        (dx = 13 ∧ y = 0 ∧ dy = 5 ∧ x = 512)) := by
  have bound {a : ℕ} (ha : a ≤ k) : (a^2*8)*j ≤ 36607164 := by
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left ha _) hj).trans (hw.trans hR)
  by_cases h₁ : k < 32
  · refine ⟨k, 0, 16384*(j / 16384), 14, le_rfl, by omega, by omega, by omega,
      Or.inl ⟨hk, h₁, rfl, rfl, j / 16384, rfl, ?_⟩⟩
    have hk0 : 0 < k := by omega
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [show j / 16384*(k^2*131072) = k^2*(8*(16384*(j / 16384))) by ring]
    exact (Nat.mul_le_mul_left _ (by omega : 8*(16384*(j / 16384)) ≤ s)).trans hw
  by_cases h₂ : k < 128
  · have h := bound (by omega : 32 ≤ k)
    exact ⟨8*(k / 8), 3, 0, 13, by omega, by omega, by omega, by omega,
      Or.inr (Or.inl ⟨rfl, rfl, rfl, k / 8, rfl, by omega, by omega⟩)⟩
  by_cases h₃ : k < 512
  · have h := bound (by omega : 128 ≤ k)
    exact ⟨128*(k / 128), 7, 0, 9, by omega, by omega, by omega, by omega,
      Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, k / 128, rfl, by omega, by omega⟩))⟩
  have h := bound (by omega : 512 ≤ k)
  have hb : k < 8192 := by
    by_contra! bad
    have hc := (Nat.pow_le_pow_left bad 2).trans
      ((Nat.le_mul_of_pos_right (k^2) hs).trans (hw.trans hR))
    omega
  exact ⟨512, 13, 0, 5, by omega, by omega, by omega, by omega,
    Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))⟩

-- Here k = 1. Partition the progressions into blocks of 16384 cells.
-- Each proposed floor starts from a dyadic estimate and uses integer Halley steps.
-- Only the checked inequalities matter for correctness.
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 4000 in
lemma one_table {V step base q c i : ℕ} (hv : V ≤ v)
    (hl : 1*(A-1)^3 < s*H^2) (hd0 : 0 < d) (hd : v*d < A)
    (hg : 1*A^3 = s*H^2+d^2)
    (hi : s = base+step*i) (hq : i / 16384 = q)
    (tab :
      (H = 9223372036854775808 ∧ V = 5423 ∧ step = 8 ∧ base = 8 ∧ c = 22340683707 ∧ q ≤ 55) ∨
      (H = 27670116110564327424 ∧ V = 7057 ∧ step = 24 ∧ base = 8 ∧ c = 67022051120 ∧ q ≤ 25) ∨
      (H = 27670116110564327424 ∧ V = 7057 ∧ step = 24 ∧ base = 24 ∧ c = 67022051120 ∧ q ≤ 25) ∨
      (H = 18446744073709551616 ∧ V = 6935 ∧ step = 8 ∧ base = 8 ∧ c = 35463624818 ∧ q ≤ 52) ∨
      (H = 55340232221128654848 ∧ V = 3614 ∧ step = 24 ∧ base = 8 ∧ c = 106390874453 ∧ q ≤ 30) ∨
      (H = 55340232221128654848 ∧ V = 3614 ∧ step = 24 ∧ base = 24 ∧ c = 106390874453 ∧ q ≤ 30) ∨
      (H = 36893488147419103232 ∧ V = 5421 ∧ step = 8 ∧ base = 8 ∧ c = 56294995343 ∧ q ≤ 68) ∨
      (H = 110680464442257309696 ∧ V = 2511 ∧ step = 24 ∧ base = 8 ∧ c = 168884986027 ∧ q ≤ 34) ∨
      (H = 110680464442257309696 ∧ V = 2511 ∧ step = 24 ∧ base = 24 ∧ c = 168884986027 ∧ q ≤ 34)) : False := by
  have hlo : 16384*q ≤ i := by omega
  have hhi : i < 16384*q+2^14 := by omega
  let guess := fun x : ℕ =>
    let t := cond (Nat.ble x (Nat.pow 2 132)) 17592186044416 4503599627370496
    let t := cond (Nat.ble x (Nat.pow (Nat.div t 16) 3)) (Nat.div t 16) t
    let t := cond (Nat.ble x (Nat.pow (Nat.div t 4) 3)) (Nat.div t 4) t
    let t := cond (Nat.ble x (Nat.pow (Nat.div t 2) 3)) (Nat.div t 2) t
    let step := fun r =>
      let y := Nat.pow r 3
      Nat.div (Nat.mul r (Nat.add y (Nat.mul 2 x))) (Nat.add (Nat.mul 2 y) x)
    let t := Nat.add (step t) 1
    let t := Nat.add (step t) 1
    let t := Nat.add (step t) 1
    let t := step t
    cond (Nat.ble (Nat.pow t 3) x) t (Nat.sub t 1)
  by_cases h0 : q = 0
  · rw [h0] at hlo hhi
    refine first_row hv hl hd0 hd hg step base i 14 _ hi hlo hhi guess ?_
    unfold guess
    rcases tab with ⟨rfl, rfl, rfl, rfl, rfl, _⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, _⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, _⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, _⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, _⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, _⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, _⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, _⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, _⟩ <;> decide +kernel
  let seed := c*(if q < 2 then 12600 else if q < 4 then 15875 else if q < 8 then 20001
    else if q < 16 then 25199 else if q < 32 then 31749 else if q < 64 then 40001 else 50397)
  let quick := fun x : ℕ =>
    let r := seed
    let y := Nat.pow r 3
    let r := Nat.add (Nat.div (Nat.mul r (Nat.add y (Nat.mul 2 x))) (Nat.add (Nat.mul 2 y) x)) 1
    let y := Nat.pow r 3
    let r := Nat.add (Nat.div (Nat.mul r (Nat.add y (Nat.mul 2 x))) (Nat.add (Nat.mul 2 y) x)) 1
    let y := Nat.pow r 3
    let t := Nat.div (Nat.mul r (Nat.add y (Nat.mul 2 x))) (Nat.add (Nat.mul 2 y) x)
    cond (Nat.ble (Nat.pow t 3) x) t (Nat.sub t 1)
  refine first_row hv hl hd0 hd hg step base i 14 _ hi hlo hhi quick ?_
  unfold quick seed
  have hq0 : 1 ≤ q := by omega
  clear hq hi hd hd0 hg hl hhi hlo h0 hv
  rcases tab with ⟨rfl, rfl, rfl, rfl, rfl, hq1⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, hq1⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, hq1⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, hq1⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, hq1⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, hq1⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, hq1⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, hq1⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, hq1⟩
  all_goals
    split_ifs <;> first | omega | (interval_cases q <;> decide +kernel)

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 4000 in
lemma many_table {V R j : ℕ} (hv : V ≤ v)
    (hk : 2 ≤ k) (hs : 0 < s)
    (hw : k^2*s ≤ R) (hl : k*(A-1)^3 < s*H^2)
    (hd0 : 0 < d) (hd : v*d < A) (hg : k*A^3 = s*H^2+d^2)
    (h4 : k % 4 ≠ 2) (h3 : 3 ∣ H → 3 ∣ k → 9 ∣ k) (hs3 : 3 ∣ H → s % 3 ≠ 1)
    (hj : s = (if k % 2 = 1 then 8 else if k % 8 = 4 then 3 else 7)+8*j)
    (tab :
      (H = 9223372036854775808 ∧ V = 5423 ∧ R = 7229044) ∨
      (H = 27670116110564327424 ∧ V = 7057 ∧ R = 9841485) ∨
      (H = 18446744073709551616 ∧ V = 6935 ∧ R = 6913378) ∨
      (H = 55340232221128654848 ∧ V = 3614 ∧ R = 11972157) ∨
      (H = 36893488147419103232 ∧ V = 5421 ∧ R = 8963431) ∨
      (H = 110680464442257309696 ∧ V = 2511 ∧ R = 13645877)) : False := by
  have hR : R ≤ 36607164 := by omega
  obtain ⟨x, dx, y, dy, hx, hx', hy, hy', area⟩ := groups hk hR hs hw (by omega : 8*j ≤ s)
  let guess := fun x : ℕ =>
    let t := cond (Nat.ble x (Nat.pow 2 132)) 17592186044416 4503599627370496
    let t := cond (Nat.ble x (Nat.pow (Nat.div t 16) 3)) (Nat.div t 16) t
    let t := cond (Nat.ble x (Nat.pow (Nat.div t 4) 3)) (Nat.div t 4) t
    let t := cond (Nat.ble x (Nat.pow (Nat.div t 2) 3)) (Nat.div t 2) t
    let step := fun r =>
      let y := Nat.pow r 3
      Nat.div (Nat.mul r (Nat.add y (Nat.mul 2 x))) (Nat.add (Nat.mul 2 y) x)
    let t := Nat.add (step t) 1
    let t := Nat.add (step t) 1
    let t := Nat.add (step t) 1
    let t := step t
    cond (Nat.ble (Nat.pow t 3) x) t (Nat.sub t 1)
  let useK := fun w : ℕ =>
    cond (Nat.beq (Nat.mod w 4) 2) 0
      (cond (Nat.beq (Nat.mod H 3) 0 && Nat.beq (Nat.mod w 3) 0)
        (cond (Nat.beq (Nat.mod w 9) 0) 1 0) 1)
  let useS := fun t : ℕ => cond (Nat.beq (Nat.mod H 3) 0) (!(Nat.beq (Nat.mod t 3) 1)) true
  have modif (a b n : ℕ) (h : a % n ≠ b) : Nat.beq (Nat.mod a n) b = false :=
    Bool.eq_false_iff.mpr fun e => h (Nat.beq_eq.mp e)
  have hK : useK k = 1 := by
    unfold useK
    rw [modif k 2 4 h4, Bool.cond_false]
    by_cases h : 3 ∣ H
    · rw [show Nat.beq (Nat.mod H 3) 0 = true from Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd h)]
      by_cases h' : 3 ∣ k
      · rw [show Nat.beq (Nat.mod k 3) 0 = true from Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd h'),
            show Nat.beq (Nat.mod k 9) 0 = true from
              Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd (h3 h h'))]
        rfl
      · rw [modif k 0 3 (by omega)]
        rfl
    · rw [modif H 0 3 (by omega)]; rfl
  have hS : useS s = true := by
    unfold useS
    by_cases h : 3 ∣ H
    · rw [modif s 1 3 (hs3 h)]
      cases Nat.beq (Nat.mod H 3) 0 <;> rfl
    · rw [modif H 0 3 (by omega)]; rfl
  refine rectangle (by omega : 0 < k) hv hw hl hd0 hd hg guess useK useS hK hS hj
    x dx y dy hx hx' hy hy' ?_
  clear hx hx' hy hy' hk hs hv hd0 hd hw hl hg h4 h3 hs3 hj hK hS hR
  unfold guess useK useS
  rcases area with ⟨hx, hxx, rfl, rfl, m, rfl, hm⟩ |
      ⟨rfl, rfl, rfl, m, rfl, hm, hmm⟩ | ⟨rfl, rfl, rfl, m, rfl, hm, hmm⟩ |
      ⟨rfl, rfl, rfl, rfl⟩
  · rcases tab with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    all_goals
      interval_cases x <;> norm_num at hm <;> first | (subst m; decide +kernel) | (interval_cases m <;> decide +kernel)
  · rcases tab with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    all_goals interval_cases m <;> decide +kernel
  · rcases tab with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    all_goals interval_cases m <;> decide +kernel
  · rcases tab with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide +kernel

lemma stride_eight (hv : Odd v) (hA : A % 2 = 1) (hs : 0 < s)
    (hp : (k % 2 = 1 ∧ 8 ∣ s) ∨ (4 ∣ k ∧ s % 2 = 1))
    (hr : k*v^2*A = s*B^2+1) :
    ∃ j : ℕ, s = (if k % 2 = 1 then 8 else if k % 8 = 4 then 3 else 7)+8*j := by
  rcases hp with ⟨ho, he⟩ | ⟨he, ho⟩
  · exact ⟨s / 8-1, by rw [if_pos ho]; omega⟩
  · have h₂ : k % 2 ≠ 1 := by omega
    have hB : B % 2 = 1 := by
      have ht := congrArg (fun n => n % 2) hr
      rw [Nat.mul_mod, Nat.mul_mod k, Nat.add_mod, Nat.mul_mod s, Nat.pow_mod B, ho,
          show k % 2 = 0 by omega] at ht
      rcases Nat.mod_two_eq_zero_or_one B with hb | hb
      · simp [hb] at ht
      · exact hb
    have sq8 (x : ℕ) (hx : x % 2 = 1) : x^2 % 8 = 1 := by
      rw [Nat.pow_mod]
      have h := Nat.mod_lt x (by decide : 0 < 8)
      rcases (show x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 by omega)
        with he | he | he | he <;> rw [he]
    obtain ⟨r, hr'⟩ := hv
    have ht := congrArg (fun n => n % 8) hr
    rw [Nat.mul_mod, Nat.mul_mod k, Nat.add_mod, Nat.mul_mod s, sq8 v (by omega), sq8 B hB] at ht
    refine ⟨s / 8, ?_⟩
    rw [if_neg h₂]
    have ha : A % 8 = 1 ∨ A % 8 = 3 ∨ A % 8 = 5 ∨ A % 8 = 7 := by omega
    rcases (show k % 8 = 0 ∨ k % 8 = 4 by omega) with h | h <;>
      rw [h] at ht ⊢ <;> rcases ha with h | h | h | h <;> rw [h] at ht <;> norm_num at ht ⊢ <;> omega

lemma mod_three (hh : 3 ∣ H) (hf : A*B+1 = H*v)
    (hg : (v*d)^2+s*(2*A*B+1) = A^2) : s % 3 ≠ 1 := by
  intro hs
  have hb : A*B % 3 = 2 := by have := dvd_mul_of_dvd_left hh v; omega
  have ha : A % 3 ≠ 0 := by
    intro he
    rw [Nat.mul_mod, he] at hb
    norm_num at hb
  have ht := congrArg (fun n => n % 3) hg
  rw [Nat.add_mod, Nat.mul_mod s, hs, show 2*A*B+1 = 2*(A*B)+1 by ring,
    Nat.add_mod _ 1, Nat.mul_mod 2, hb, Nat.pow_mod, Nat.pow_mod A] at ht
  have h₁ := Nat.mod_lt A (by decide : 0 < 3)
  have h₂ := Nat.mod_lt (v*d) (by decide : 0 < 3)
  interval_cases A % 3 <;> interval_cases (v*d) % 3 <;> norm_num at ht <;> omega

lemma full_three (hh : 3 ∣ H) (hf : A*B+1 = H*v)
    (hg : k*A^3 = s*H^2+d^2) (hk : 3 ∣ k) : 9 ∣ k := by
  have hc : Nat.Coprime 3 A :=
    ((adjacent hf).of_dvd_left (dvd_mul_right A B)).symm.of_dvd_left
      (dvd_mul_of_dvd_left hh v)
  have hm : 9 ∣ s*H^2 := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hh 2) _
  have h₁ : 3 ∣ s*H^2+d^2 := by rw [← hg]; exact dvd_mul_of_dvd_left hk _
  have hd : 3 ∣ d := Nat.prime_three.dvd_of_dvd_pow
    ((Nat.dvd_add_iff_right (dvd_trans (by decide : 3 ∣ 9) hm)).mpr h₁)
  have h₂ : 9 ∣ k*A^3 := by rw [hg]; exact Nat.dvd_add hm (pow_dvd_pow_of_dvd hd 2)
  exact ((hc.pow_left 2).pow_right 3).dvd_of_dvd_mul_right h₂

-- A modular power used only for Lucas certificates on the short rows.
lemma binary_power (a n t e : ℕ) (hn : 1 < n) (he : e < 2^t) :
    (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun _ prev u => cond (Nat.beq u 0) 1
        (let x := prev (Nat.div u 2)
         Nat.mod (Nat.mul (Nat.mul x x) (cond (Nat.beq (Nat.mod u 2) 0) 1 a)) n))
        t e) = a^e % n := by
  induction t generalizing e with
  | zero =>
    have : e = 0 := by simp at he; exact he
    simp [this, Nat.mod_eq_of_lt hn]
  | succ t ih =>
    rw [pow_succ] at he
    have h := ih (Nat.div e 2) (by change e / 2 < _; omega)
    by_cases h0 : e = 0
    · subst e; simp [Nat.mod_eq_of_lt hn]
    have h1 : Nat.beq e 0 = false := Bool.eq_false_iff.mpr (fun h => h0 (Nat.beq_eq.mp h))
    simp only [h1, Bool.cond_false, h]
    have ht : (cond (Nat.beq (Nat.mod e 2) 0) 1 a) = a^(e % 2) := by
      change cond (Nat.beq (e % 2) 0) 1 a = _
      rcases Nat.mod_two_eq_zero_or_one e with h' | h' <;> rw [h'] <;> simp
      rfl
    have aux := (Nat.mod_modEq (a^(e / 2)) n)
    have hpow : a^(e / 2)*a^(e / 2)*a^(e % 2) = a^e := by
      rw [← pow_add, ← pow_add, show e / 2+e / 2+e % 2 = e by omega]
    rw [ht]
    exact ((aux.mul aux).mul_right _).trans (by rw [hpow])

lemma cert_prime {p a : ℕ} (hp : 1 < p) (ha : a^(p-1) % p = 1)
    (ht : ∀ q : ℕ, Nat.Prime q → q ∣ p-1 → a^((p-1) / q) % p ≠ 1) :
    Nat.Prime p := by
  apply lucas_primality p (a : ZMod p)
  · have h : ((a^(p-1) : ℕ) : ZMod p) = (↑(1 : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (ha.trans (Nat.mod_eq_of_lt hp).symm)
    simpa using h
  · intro q hq hd he
    have hm : ((a^((p-1) / q) : ℕ) : ZMod p) = (↑(1 : ℕ) : ZMod p) := by
      simpa using he
    exact ht q hq hd (Eq.trans ((ZMod.natCast_eq_natCast_iff _ _ _).mp hm) (Nat.mod_eq_of_lt hp))

lemma peel_block {p n : ℕ} (hp : Nat.Prime p) (hn : 0 < n)
    {r : ℕ} (hr : r = Nat.gcd n (p^88)) :
    0 < r ∧ r*(n / r) = n ∧ 0 < n / r ∧
    (∀ q : ℕ, Nat.Prime q → q ∣ n → q = p ∨ q ∣ n / r) ∧
    (∀ d e : ℕ, d*e = n → Nat.Coprime d e → r ∣ d ∨ r ∣ e) := by
  have hrp : r ∣ p^88 := hr ▸ Nat.gcd_dvd_right _ _
  have hrd : r ∣ n := hr ▸ Nat.gcd_dvd_left _ _
  have hre := Nat.mul_div_cancel' hrd
  refine ⟨Nat.pos_of_dvd_of_pos hrd hn,hre,Nat.div_pos (Nat.le_of_dvd hn hrd)
    (Nat.pos_of_dvd_of_pos hrd hn),?_,?_⟩
  · intro q hq hqd
    rw [← hre] at hqd
    rcases hq.dvd_mul.mp hqd with h | h
    · exact Or.inl ((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow (h.trans hrp)) |>.resolve_left hq.ne_one)
    · exact Or.inr h
  · intro d e hde hco
    have h : r ∣ d*e := hde ▸ hrd
    by_cases hpd : p ∣ d
    · have hpe := hco.of_dvd_left hpd
      exact Or.inl (((hpe.pow_left 88).of_dvd_left hrp).dvd_of_dvd_mul_right h)
    · have hpd' := hp.coprime_iff_not_dvd.mpr hpd
      exact Or.inr (((hpd'.pow_left 88).of_dvd_left hrp).dvd_of_dvd_mul_left h)

-- The data read from the table can be arbitrary. At a nontrivial node the
-- selected p must pass either the small-prime test or the full Lucas test.
-- Removing gcd(n,p^88) allows the two sides of a coprime factorization to
-- be followed in parallel. A truncated or incomplete tree cannot pass.
lemma verify_tree
    (read : ℕ → ℕ → ℕ × ℕ) (root : ℕ → ℕ) (child next : ℕ → ℕ → ℕ → ℕ)
    (small : ℕ → Bool) (power : ℕ → ℕ → ℕ → ℕ)
    (hsmall : ∀ n, small n = true → Nat.Prime n)
    (hpow : ∀ a e p : ℕ, 1 < p → e < 2^88 → power a e p = a^e % p)
    (t : ℕ) :
    let verify := Nat.rec (motive := fun _ => ℕ → ℕ → (ℕ → Bool) → Bool)
      (fun _ _ _ => false)
      (fun _ prev n w test => cond (Nat.beq n 1) true
        (let entry := read n w
         let p := entry.1
         let u := entry.2
         let a := root u
         let z := Nat.sub p 1
         let good := cond (Nat.ble p 67108863) (small p)
           (Nat.ble 2 p && Nat.ble p (Nat.pow 2 88) && Nat.beq (power a z p) 1 &&
             prev z (child n p u) (fun q => !(Nat.beq (power a (Nat.div z q) p) 1)))
         good && test p &&
           prev (Nat.div n (Nat.gcd n (Nat.pow p 88))) (next n p u) test)) t
    let cover := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → (ℕ → Bool) → Bool)
      (fun _ _ _ _ => false)
      (fun _ prev n w b ok => cond (Nat.beq n 1) (ok b)
        (let entry := read n w
         let p := entry.1
         let v := next n p entry.2
         let r := Nat.gcd n (Nat.pow p 88)
         let m := Nat.div n r
         prev m v b ok && prev m v (Nat.mul b r) ok)) t
    ∀ n w test, 0 < n → verify n w test = true →
      (∀ q : ℕ, Nat.Prime q → q ∣ n → test q = true) ∧
      (∀ b ok, cover n w b ok = true →
        ∀ d e : ℕ, d*e = n → Nat.Coprime d e → ok (b*d) = true) := by
  induction t with
  | zero => intro verify cover n w test hn h; contradiction
  | succ t ih =>
    intro verify cover n w test hn h
    by_cases h1 : n = 1
    · subst n
      refine ⟨fun q hq hqd => (hq.ne_one (Nat.eq_one_of_dvd_one hqd)).elim, ?_⟩
      intro b ok hc d e hde _
      have hd : d = 1 := Nat.eq_one_of_dvd_one ⟨e,hde.symm⟩
      rw [hd, mul_one]; exact hc
    have hb : Nat.beq n 1 = false := Bool.eq_false_iff.mpr (fun he => h1 (Nat.beq_eq.mp he))
    let p := (read n w).1
    let u := (read n w).2
    let a := root u
    let z := Nat.sub p 1
    let r := Nat.gcd n (Nat.pow p 88)
    simp only [verify, hb, Bool.cond_false, Bool.and_eq_true] at h
    have hp : Nat.Prime p := by
      have good := h.1.1
      change cond (Nat.ble p 67108863) (small p) _ = true at good
      cases ht : Nat.ble p 67108863 with
      | true => rw [ht] at good; exact hsmall p good
      | false =>
        rw [ht, Bool.cond_false] at good
        simp only [Bool.and_eq_true] at good
        have hp0 : 1 < p := Nat.ble_eq.mp good.1.1.1
        have hp1 : p ≤ 2^88 := Nat.ble_eq.mp good.1.1.2
        have hz : 0 < z := Nat.sub_pos_of_lt hp0
        have hz1 : z < 2^88 := by change p-1 < _; omega
        apply cert_prime (a := a) hp0
        · change a^z % p = 1
          rw [← hpow a z p hp0 hz1]
          exact Nat.beq_eq.mp good.1.2
        intro q hq hd
        have hm := (ih z (child n p u) _ hz good.2).1 q hq hd
        have hle := Nat.div_le_self z q
        change a^(z / q) % p ≠ 1
        rw [← hpow a _ _ hp0 (lt_of_le_of_lt hle hz1)]
        intro he
        have ht' : Nat.beq (power a (Nat.div z q) p) 1 = true := Nat.beq_eq.mpr he
        change (!Nat.beq (power a (Nat.div z q) p) 1) = true at hm
        rw [ht'] at hm
        contradiction
    obtain ⟨hr, he, hm, hpr, hdv⟩ := peel_block (r := r) hp hn rfl
    obtain ⟨htest, hs⟩ := ih (n / r) (next n p u) test hm h.2
    constructor
    · intro q hq hd
      rcases hpr q hq hd with heq | hd'
      · rw [heq]; exact h.1.2
      · exact htest q hq hd'
    · intro b ok hc d e hde hco
      simp only [cover, hb, Bool.cond_false, Bool.and_eq_true] at hc
      rcases hdv d e hde hco with ⟨D,hD⟩ | ⟨E,hE⟩
      · have hmul : D*e = n / r := Nat.eq_of_mul_eq_mul_left hr
          (by rw [← mul_assoc, ← hD, hde, he])
        rw [hD, ← mul_assoc]
        exact hs (b*r) ok hc.2 D e hmul (hco.of_dvd_left ⟨r,by rw [hD,mul_comm]⟩)
      · have hmul : d*E = n / r := Nat.eq_of_mul_eq_mul_left hr
          (by rw [mul_left_comm, ← hE, hde, he])
        exact hs b ok hc.1 d E hmul (hco.of_dvd_right ⟨r,by rw [hE,mul_comm]⟩)

-- The kernel only needs to check the proposed inverse modulo b and its
-- incompatibility with k v². No correctness assumption on how it was found.
lemma divisor_test {m b v : ℕ} (f : ℕ → ℕ → ℕ)
    (hm : m = A*b) (hb : 2*(k*v^2) < b)
    (hr : k*v^2*A = s*b^2+1) (hs : 0 < s)
    (h : (let a := Nat.div m b
          let t := f b a
          Nat.ble b (2*v^2) || Nat.ble m (2*b^2) ||
            (Nat.beq (Nat.mod (Nat.mul t a) b) 1 && Nat.blt t b &&
              (!(Nat.beq (Nat.mod t (v^2)) 0) || Nat.ble b (Nat.mul 2 t)))) = true)
    (hk : 0 < k) : False := by
  have h0 : 0 < b := by omega
  have ha : m / b = A := by rw [hm, Nat.mul_div_cancel _ h0]
  have ht : 2*v^2 < b := lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hk)) hb
  have hl : 2*b^2 < m := by
    rw [hm]
    have hu : 2*b < A := by
      have hc := Nat.mul_le_mul_left b hb.le
      have he := Nat.le_mul_of_pos_left (b^2) hs
      apply Nat.lt_of_mul_lt_mul_left (a := k*v^2)
      rw [hr, show k*v^2*(2*b) = b*(2*(k*v^2)) by ring]
      rw [sq b] at he ⊢
      omega
    rw [sq, ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hu h0
  have h1 : Nat.ble b (2*v^2) = false :=
    Bool.eq_false_iff.mpr fun he => (Nat.not_le_of_lt ht) (Nat.ble_eq.mp he)
  have h2 : Nat.ble m (2*b^2) = false :=
    Bool.eq_false_iff.mpr fun he => (Nat.not_le_of_lt hl) (Nat.ble_eq.mp he)
  simp only [h1,h2,Bool.false_or,Bool.and_eq_true] at h
  let t := f b (Nat.div m b)
  have ht1 : t*A % b = 1 := by
    have h' : t*(m / b) % b = 1 := Nat.beq_eq.mp h.1.1
    rwa [ha] at h'
  have hco : Nat.Coprime b A :=
    ((adjacent hr.symm).of_dvd_left (show b ∣ s*b^2 by
      rw [sq]; exact dvd_mul_of_dvd_right (dvd_mul_right b b) _)).of_dvd_right
      (dvd_mul_left A _)
  have he : t = k*v^2 := by
    apply Nat.ModEq.eq_of_lt_of_lt _ (Nat.blt_eq.mp h.1.2) (by omega : k*v^2 < b)
    apply Nat.ModEq.cancel_left_of_coprime hco
    change A*t % b = A*(k*v^2) % b
    rw [mul_comm A t, ht1, mul_comm A, hr, Nat.add_mod, sq b, ← mul_assoc s b b,
      Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod]
    have hgt : 1 < b := by have := Nat.mod_lt (t*A) h0; omega
    exact (Nat.mod_eq_of_lt hgt).symm
  have last : (!(Nat.beq (t % (v^2)) 0) || Nat.ble b (2*t)) = true := h.2
  rw [he, Nat.mul_mod_left] at last
  have : b ≤ 2*(k*v^2) := Nat.ble_eq.mp last
  omega

lemma sieve_prime {n m R : ℕ} (hn : 2 ≤ n) (h : n < m^2)
    (hc : Nat.Coprime n R)
    (cover : ∀ i : Fin m, 2 ≤ i.val → Nat.gcd i.val R ≠ 1) : Nat.Prime n := by
  by_contra bad
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hs := Nat.minFac_sq_le_self (by omega : 0 < n) bad
  have hlt : n.minFac < m :=
    (Nat.pow_lt_pow_iff_left (n := 2) (by decide)).mp (lt_of_le_of_lt hs h)
  exact cover ⟨n.minFac,hlt⟩ hp.two_le (hc.of_dvd_left (Nat.minFac_dvd n)).gcd_eq_one


lemma test_gcd (m R : ℕ) (t : ℕ) (h : m ≤ 2^t)
    (cert : Nat.rec (motive := fun _ => ℕ → Bool)
      (fun n => Nat.ble n 1 || !(Nat.beq (Nat.gcd n R) 1))
      (fun j prev a => prev a && prev (Nat.add a (Nat.pow 2 j))) t 0 = true) :
    ∀ i : Fin m, 2 ≤ i.val → Nat.gcd i.val R ≠ 1 := by
  intro i hi he
  have chk := whole_block (fun n => Nat.ble n 1 || !(Nat.beq (Nat.gcd n R) 1))
    i.val t 0 (Nat.zero_le _) (by have := i.isLt; omega) cert
  have ho : Nat.ble i.val 1 = false :=
    Bool.eq_false_iff.mpr fun h => (Nat.not_le_of_lt hi) (Nat.ble_eq.mp h)
  rw [he, ho] at chk
  contradiction

-- Small-prime certificates use two checked products of primes below the cutoffs.
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
lemma small_prime :
    let ok := fun n : ℕ =>
      cond (Nat.ble 8192 n)
        (Nat.ble n 67108863 && Nat.beq (Nat.gcd n 0x444400e079f1f2b550fc47a5eff55819f4b7555520585896b48803944de393b7faa396d6b338dab060818be2db6beb79df80057fb0eeae56159df5aa8d546c661d701b36b12213ed38187dbac4988b1c659435c912124edcd97ba9ff047fbe0bfedf5d614d39f4d539309750a71e68578d140f2b8664e902bdcccfdd0f46b08b89cc112c0186173853ef96b03ddbfc25d1ae7395a7691bfc56ed0f129b2972439a553a9ca9158245e21a28762f3802296395053a0d996883d4c8d12dea0caa23b3dbe3286826d805be3e13b14dbc90f4ef3c55ec21d7fcff4a8a99a9154ffb5865e637f18f033e851ef079031d76325c5942883df6320085a2474f6054f5581907b2d53d585d345c4a4f65e16ad98237cfb5dd68f5f49e882fd041475105355d73b3eed1e3637909240272c18897d0deb4f05d9a72599f417374e6f5cf961256d06327e9893f964fa351dbbec4f8e2dc4eb9ebd1f2b7b5016b850dbb139dcc4f867ec107e21287c43ab27b6615bf6ad0eefb286ce008c6ab0092079b65b215912535989fd83496099d3e347162b79436521116f7a9caf39ad5b64e6a9d49123ac0529175bd265f5191bddc07e9c956e21a367cccaa69299968463157a5b1396c12af0fece7c6920420a35beb0c061e9a24ba604e09052be90c9eaad0c2c58420868e6b691e733621ba0eae08cb98fb59103b04870eeaa87376923e9919e90f35d60dccf69e307bdc6cbe352c763781d4a9850e683d4fc72d2128700e3747fe222ec762cfe9bf61a329175312e6a58fc0223d01068cd764f1136e59f6f7eaa681e8f15d1a355a99fef2d346aef3081ac5b56efda4f1449dc2a94427f5acd9d605e3f7644d5950f247b542cd0d1df78805dd741a8a04bd3ebaffa99e53c0dff3de7525363f93bf35fc41e4e75127853e85d2545d9502e4764492e9d512c4109270409aea7dfa44795e26288a9dfd9058fb04f95044b06d76703588533d2f4bbe803500a9af4f72e7db5b5d6ecf391a9b75ba3d6d4f044270183ae2640962adb3e5d91a4ee2eec23cc5820adf78665b126af3ea5931d0f0294bd9bb70ca0c0544cf143382d4857e7f7d5a312b9e3cfc25918cef104e63fd76f6cce0de58a0308be78aab3d5df4e9b466a37cb79435ea34dd950a9c2de255d2a1a769f1040d0edbffaaca189e987e869651dd70923733dc6c89ed8f5c83cfe77994e9733ecadbd1b3a3ca8c4c90355a0d6fcf118a0a0b0d686c99e181b1ade49e54522e1f8682ad4d58b3cf26e323bb210d8c5a1b3ef0deb396c7bcfaa22abadacf9d8de3295f79dd59e378cfa1c6103aa21a39f4bf78dc100a7e832e452b03c001e5c152eeb0bd58e8514fa26d1fecfb7033881d70f0edacb0307b174b05fb254538a2d82addee44a7232e6b8ebdfbf181a6acc58a7079abda2a0f6a81d112db3eee6fa38faf04ae36ac0c5ad7db82172802562a1fd5bd8da7fd02b8c6326297bf5ee3918d1bb823ed4ed35189b1ab0cdc39cef21123a0223d76fe92100d93e7d6acd584bc5db42daeb0f4b39b41cad8cc9d60fabc5620bef9f44662c5d3df4ed92a5ee97eaa66e6435851850f6c8b154e326d7a0fafba89dbd4ed2a2f76671291154003884022dfac5d83d84f687eee3c44f0f8b1d84e7f49979246a22d94f0b8ce5696a4fb20414d6c41f3ed62a3247566fda87a8b984f106f06877eb5eff083c117a1b4047da30e03d64d8573445bfc8eeaabb20069080cb160dc6dd1588b5b757a381891f5c7c101c7719d27c58438cdf9483bb15806aa55bd33a6ead713ab005c1c873ecc9fff1764a64cd4fbb76e84c6ab66c1bf67e9306cfe3e38eb4a963c9264aac25d08260aa2aaf7f8de06d37cac48277ca7a48c5d50d39aeffcb0ab06c9648f24365da150cba49363ce8c56cf78c6ca36e442c3ab0b447617f378afa81e6289b00452f62e4e232e32052ca1a93bda391edf2bf0a75f1f6ec1ba61168ecc07ca83b9d6316f6d3e35cc057e5564c52e333b48575d1b9cd36657ad77650de1015d2d36058475c047218a2e19af9d9c77a5022) 1)
        (cond (Nat.ble 128 n)
          (Nat.beq (Nat.gcd n 0x2bf2f5f313b1784cac2b5cf9532aa6cfa27dfc0f2) 1)
          (Nat.beq (Nat.mod (Nat.shiftRight 0x800228a20208828828208a20a08a28ac n) 2) 1))
    ∀ n, ok n = true → Nat.Prime n := by
  have hb : ∀ i : Fin 128,
      Nat.beq (Nat.mod (Nat.shiftRight 0x800228a20208828828208a20a08a28ac i.val) 2) 1 = true → Nat.Prime i.val := by
    decide +kernel
  intro ok n h
  by_cases h₀ : 8192 ≤ n
  · have hn := Nat.ble_eq.mpr h₀
    simp only [ok, hn, Bool.cond_true, Bool.and_eq_true] at h
    have ht := Nat.ble_eq.mp h.1
    exact sieve_prime (m := 8192) (by omega) (by norm_num; omega)
      (Nat.beq_eq.mp h.2) (test_gcd _ _ 13 (by decide) (by decide +kernel))
  · have hn : Nat.ble 8192 n = false := Bool.eq_false_iff.mpr (fun h => h₀ (Nat.ble_eq.mp h))
    simp only [ok, hn, Bool.cond_false] at h
    by_cases h₁ : 128 ≤ n
    · have he := Nat.ble_eq.mpr h₁
      rw [he, Bool.cond_true] at h
      exact sieve_prime (m := 128) (by omega) (by norm_num; omega)
        (Nat.beq_eq.mp h) (test_gcd _ _ 7 (by decide) (by decide +kernel))
    · have he : Nat.ble 128 n = false := Bool.eq_false_iff.mpr (fun h => h₁ (Nat.ble_eq.mp h))
      rw [he, Bool.cond_false] at h
      exact hb ⟨n,by omega⟩ h

-- Each hex numeral packs 64 odd values of v, with a one-byte bit count before
-- every entry. The small products in read only propose divisors.
-- The test checks primality independently and covers both placements
-- of every prime power. All numerical operations are kernel reductions.
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma row_interval (H st W d fuel : ℕ) (hv : Odd v) (ho : Odd st)
    (hlo : st ≤ v) (hk : 0 < k) (hs : 0 < s)
    (hf : A*B+1 = H*v)
    (hb : 2*(k*v^2) < B)
    (hr : k*v^2*A = s*B^2+1) :
    let read := fun n w : ℕ =>
      let pick := fun z bound => Nat.ble 2 z && Nat.ble z bound
      let g0 := Nat.gcd n 65231
      let g1 := Nat.gcd n 245945384599471
      let g2 := Nat.gcd n 0x17f9adaf7e658f5c6dceacd
      let g3 := Nat.gcd n 0x265b9276fd9145a97eb99228327031b0b8f8bfd53415c5f
      let g4 := Nat.gcd n 0x2c554eb3ec3392cbaf8162f5f4a6f956be90608f18a693b40951178197dfedc76a8b07f972b502541329387
      let g5 := Nat.gcd n 0x1da6384d2b3d36861712d1ea63c05990dfd646d9b1d9b0beb39984fac68ae445bd6374e80588cc0f1b11baeb8d42da4d085b186fc7ec3e678455cbc40e2deec9a029377a4222f9baa3f58c4619d7361f2fe1bfa7
      let g6 := Nat.gcd n 0x8afa12608f3613b6d1ed5efa68b719b39cb2501ae70e143881f1c56a89f1328622e999f92f5d5993496e5685b1f418e4da7e9668dd0904b4b5ef8bfd76d597bab1f243788a1dd20c72a6dbc294beadaae2fe855d51af6e298a90b5d2c1521c791e09a9c22de6cd59826ac28d3d14385cdc458cf9721370b0bb552313d9852cd7594cd2be46d9a6e80d3347a7ed7b4298543e019950cd4e0c0c92b9baa4ebf2a282c72ab5da2e857e5504db095c7
      let g7 := Nat.gcd n 0x3b3d7c475bc2ba8bb0012bd4d54de36bf02db24b53b985bf60c8135c76ad4c0e1a0c991251c4e98f709c5b072338344e6fcfe176aabd95a377e64b1924017d1e55145cc4be98864526e14e121335ba8909a7772807ead263a8c944c0e9b1b805215507dab18eb203a2be20ca45172f2c9b5e27ef683885a9e56bff041c9ce8d2c4207533f46a62873de25068c0cc46e7590a2933c923984b52a4c7d9e5619c0e30d395051a47e2283bbf58832f65c83a5cbe8ffcc3438211c547abf5f5bedfa94fd90cbfd6cefe95c8cc0eccf33876299b7987bd2e803f6fa34f20b3742e29656f3f7a4fdeb2bc8996ee7c92148c449d61c6aabcc1312bca6a825ea5dc0bb6bfff2e5db3360e2647025e0aa6fe0db72586f96980a156d4da57977210bb7e381cd7b84df6b7d42e2f5900a70a574e649465acca3daa31b526982ee90fdc3b3cb4515a3239a7b73a87454e803cbc5e958423b2b9b6f8aed5b34f3c24ed26e0a310e1be867aa500ac19
      let g8 := Nat.gcd n 0xb9b4898cf2388cef823ab0683575d773896d74e23a6c433105fb7e88fc141dd4f0f4e2da5f8e2a106a7fcd29871bf2626471a4d9b064eb6905fb6845f4d993ab8c4ae4db3a967c00cd2d0c291809b6794e3ade5bc516c2570ee0864fada69909e9dfc40fec1fd8c0dd1b1358e1a6b254d9f2a3c3865d1b1da8f60130441b15ed5214cac571710d731cebfa837d2592ba039e1429b673631ebf6dba5421264f5729f49c000da04897adbac8c37f4aa142f6409b860b015daa2935a14d9ad10d697a2116feb178146f13c2241838c0da56149e11bdf0aebfe986efca92a674c75031dc4ec9d22000d39bb79df79eb2b0f8a6a4036b7e3fb2e0bdbfce2bbae19b791d1e4a4a71412ed3bd99a77684e797f3cfac01b999207eca233fe2f280fb8cab49ee219577ad15ed8bb77fa7d183c8c01e59dea84def72dd0fdc1538855f30b594640abf2604b1a6f1ec30394fcb1aad30d9c749ba20461a943f57783826af8b91b7b35313c64d5fca0e0ab58adc6d5f8ca35dc19ae155a05fe0ce747bd0d0503cb139419930c540588262b1c393a24304ae310610fe443f739cb8c62cb21e7eeebe6ccc1bfa7721691886cdf7aa1f429beadefc3079efb46b0f5c6521d688d8c52081ee9d58728363a7ee6292efb04d4f601d12a236d2eef9982a4a43ba2b6a7501bfb5b4ccfbdc17ed355d0f9be0031adcd298db469110684d4ee13d5d9adf91d363e669a5d68675719adde771944785a0ce5c172ed26eda3efa5989ccc968404e181d5bd79163f6fec254c8609893a8d1609f2f243bd4fc1ca93e5a7c5e2e4284e276da839fbd15d393088556dad49ab44ff1aff615f6c466ecfc661108ac7ca8a30bdcac830e14679509339d6b6633371ebe4ffc8ac8dc4c78d2046b904a2684a3777d5f84e0f4dd7445fdaf3770b14f13319846947e1ca019855753dfc5cdd81efa0a9929b26a54f479981cbdabcfd8e97e04d15a4eabf9bf5f237a06eb781a06d37068bf4e6fcafc520dc2fdead0d217e6385c9fdfb9c467db71c7e53009a3998f47138ec86bfceed
      cond (Nat.beq (Nat.mod n 2) 0) (2, w) (
      cond (Nat.beq (Nat.mod n 3) 0) (3, w) (
      cond (Nat.beq (Nat.mod n 5) 0) (5, w) (
      cond (Nat.beq (Nat.mod n 7) 0) (7, w) (
      cond (Nat.beq (Nat.mod n 11) 0) (11, w) (
      cond (Nat.beq (Nat.mod n 13) 0) (13, w) (
      cond (Nat.beq (Nat.mod n 17) 0) (17, w) (
      cond (Nat.beq (Nat.mod n 19) 0) (19, w) (
      cond (Nat.beq (Nat.mod n 23) 0) (23, w) (
      cond (Nat.beq (Nat.mod n 29) 0) (29, w) (
      cond (Nat.beq (Nat.mod n 31) 0) (31, w) (
      cond (pick g0 43) (g0, w) (
      cond (pick g1 79) (g1, w) (
      cond (pick g2 149) (g2, w) (
      cond (pick g3 277) (g3, w) (
      cond (pick g4 523) (g4, w) (
      cond (pick g5 1009) (g5, w) (
      cond (pick g6 1993) (g6, w) (
      cond (pick g7 4001) (g7, w) (
      cond (pick g8 8191) (g8, w) (
      cond (Nat.beq (Nat.mod w 2) 0) (n, Nat.div w 2)
        (let r := Nat.pow 2 (Nat.mod (Nat.div w 2) 64)
         (Nat.add (Nat.mul 2 (Nat.add r (Nat.mod (Nat.div w 128) r))) 1,
           Nat.div (Nat.div w 128) r))))))))))))))))))))))
    let root := fun u : ℕ =>
      cond (Nat.beq (Nat.mod u 2) 0) 2
        (cond (Nat.beq (Nat.mod u 4) 1) 3
          (cond (Nat.beq (Nat.mod u 8) 3) 5
            (cond (Nat.beq (Nat.mod u 16) 7) 7 (Nat.add (Nat.mod (Nat.div u 16) 256) 2))))
    let skip := fun u : ℕ =>
      cond (Nat.beq (Nat.mod u 2) 0) (Nat.div u 2)
        (cond (Nat.beq (Nat.mod u 4) 1) (Nat.div u 4)
          (cond (Nat.beq (Nat.mod u 8) 3) (Nat.div u 8)
            (cond (Nat.beq (Nat.mod u 16) 7) (Nat.div u 16) (Nat.div u 4096))))
    let child := fun n p u : ℕ => cond (Nat.beq n p) (skip u) (Nat.div (skip u) 256)
    let next := fun _ p u : ℕ => cond (Nat.ble p 67108863) u
      (Nat.shiftRight (skip u) (Nat.add 8 (Nat.mod (skip u) 256)))
    let small := fun n : ℕ =>
        cond (Nat.ble 8192 n)
          (Nat.ble n 67108863 && Nat.beq (Nat.gcd n 0x444400e079f1f2b550fc47a5eff55819f4b7555520585896b48803944de393b7faa396d6b338dab060818be2db6beb79df80057fb0eeae56159df5aa8d546c661d701b36b12213ed38187dbac4988b1c659435c912124edcd97ba9ff047fbe0bfedf5d614d39f4d539309750a71e68578d140f2b8664e902bdcccfdd0f46b08b89cc112c0186173853ef96b03ddbfc25d1ae7395a7691bfc56ed0f129b2972439a553a9ca9158245e21a28762f3802296395053a0d996883d4c8d12dea0caa23b3dbe3286826d805be3e13b14dbc90f4ef3c55ec21d7fcff4a8a99a9154ffb5865e637f18f033e851ef079031d76325c5942883df6320085a2474f6054f5581907b2d53d585d345c4a4f65e16ad98237cfb5dd68f5f49e882fd041475105355d73b3eed1e3637909240272c18897d0deb4f05d9a72599f417374e6f5cf961256d06327e9893f964fa351dbbec4f8e2dc4eb9ebd1f2b7b5016b850dbb139dcc4f867ec107e21287c43ab27b6615bf6ad0eefb286ce008c6ab0092079b65b215912535989fd83496099d3e347162b79436521116f7a9caf39ad5b64e6a9d49123ac0529175bd265f5191bddc07e9c956e21a367cccaa69299968463157a5b1396c12af0fece7c6920420a35beb0c061e9a24ba604e09052be90c9eaad0c2c58420868e6b691e733621ba0eae08cb98fb59103b04870eeaa87376923e9919e90f35d60dccf69e307bdc6cbe352c763781d4a9850e683d4fc72d2128700e3747fe222ec762cfe9bf61a329175312e6a58fc0223d01068cd764f1136e59f6f7eaa681e8f15d1a355a99fef2d346aef3081ac5b56efda4f1449dc2a94427f5acd9d605e3f7644d5950f247b542cd0d1df78805dd741a8a04bd3ebaffa99e53c0dff3de7525363f93bf35fc41e4e75127853e85d2545d9502e4764492e9d512c4109270409aea7dfa44795e26288a9dfd9058fb04f95044b06d76703588533d2f4bbe803500a9af4f72e7db5b5d6ecf391a9b75ba3d6d4f044270183ae2640962adb3e5d91a4ee2eec23cc5820adf78665b126af3ea5931d0f0294bd9bb70ca0c0544cf143382d4857e7f7d5a312b9e3cfc25918cef104e63fd76f6cce0de58a0308be78aab3d5df4e9b466a37cb79435ea34dd950a9c2de255d2a1a769f1040d0edbffaaca189e987e869651dd70923733dc6c89ed8f5c83cfe77994e9733ecadbd1b3a3ca8c4c90355a0d6fcf118a0a0b0d686c99e181b1ade49e54522e1f8682ad4d58b3cf26e323bb210d8c5a1b3ef0deb396c7bcfaa22abadacf9d8de3295f79dd59e378cfa1c6103aa21a39f4bf78dc100a7e832e452b03c001e5c152eeb0bd58e8514fa26d1fecfb7033881d70f0edacb0307b174b05fb254538a2d82addee44a7232e6b8ebdfbf181a6acc58a7079abda2a0f6a81d112db3eee6fa38faf04ae36ac0c5ad7db82172802562a1fd5bd8da7fd02b8c6326297bf5ee3918d1bb823ed4ed35189b1ab0cdc39cef21123a0223d76fe92100d93e7d6acd584bc5db42daeb0f4b39b41cad8cc9d60fabc5620bef9f44662c5d3df4ed92a5ee97eaa66e6435851850f6c8b154e326d7a0fafba89dbd4ed2a2f76671291154003884022dfac5d83d84f687eee3c44f0f8b1d84e7f49979246a22d94f0b8ce5696a4fb20414d6c41f3ed62a3247566fda87a8b984f106f06877eb5eff083c117a1b4047da30e03d64d8573445bfc8eeaabb20069080cb160dc6dd1588b5b757a381891f5c7c101c7719d27c58438cdf9483bb15806aa55bd33a6ead713ab005c1c873ecc9fff1764a64cd4fbb76e84c6ab66c1bf67e9306cfe3e38eb4a963c9264aac25d08260aa2aaf7f8de06d37cac48277ca7a48c5d50d39aeffcb0ab06c9648f24365da150cba49363ce8c56cf78c6ca36e442c3ab0b447617f378afa81e6289b00452f62e4e232e32052ca1a93bda391edf2bf0a75f1f6ec1ba61168ecc07ca83b9d6316f6d3e35cc057e5564c52e333b48575d1b9cd36657ad77650de1015d2d36058475c047218a2e19af9d9c77a5022) 1)
          (cond (Nat.ble 128 n)
            (Nat.beq (Nat.gcd n 0x2bf2f5f313b1784cac2b5cf9532aa6cfa27dfc0f2) 1)
            (Nat.beq (Nat.mod (Nat.shiftRight 0x800228a20208828828208a20a08a28ac n) 2) 1))
    let power := fun a e n : ℕ =>
      (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
        (fun _ prev u => cond (Nat.beq u 0) 1
          (let x := prev (Nat.div u 2)
           Nat.mod (Nat.mul (Nat.mul x x) (cond (Nat.beq (Nat.mod u 2) 0) 1 a)) n))
          88 e)
    let f := fun b a : ℕ =>
      Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ)
        (fun _ _ x _ => x)
        (fun _ prev m n x y => cond (Nat.beq n 0) x
          (prev n (Nat.mod m n) y
            (Nat.mod (Nat.sub (Nat.add x b) (Nat.mod (Nat.mul (Nat.div m n) y) b)) b)))
        96 b (Nat.mod a b) 0 1
    let verify := Nat.rec (motive := fun _ => ℕ → ℕ → (ℕ → Bool) → Bool)
      (fun _ _ _ => false)
      (fun _ prev n w test => cond (Nat.beq n 1) true
        (let entry := read n w
         let p := entry.1
         let u := entry.2
         let a := root u
         let z := Nat.sub p 1
         let good := cond (Nat.ble p 67108863) (small p)
           (Nat.ble 2 p && Nat.ble p (Nat.pow 2 88) && Nat.beq (power a z p) 1 &&
             prev z (child n p u) (fun q => !(Nat.beq (power a (Nat.div z q) p) 1)))
         good && test p &&
           prev (Nat.div n (Nat.gcd n (Nat.pow p 88))) (next n p u) test)) fuel
    let cover := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → (ℕ → Bool) → Bool)
      (fun _ _ _ _ => false)
      (fun _ prev n w b ok => cond (Nat.beq n 1) (ok b)
        (let entry := read n w
         let p := entry.1
         let v := next n p entry.2
         let r := Nat.gcd n (Nat.pow p 88)
         let m := Nat.div n r
         prev m v b ok && prev m v (Nat.mul b r) ok)) fuel
    let fetch := fun W i : ℕ =>
      Nat.div (Nat.rec (motive := fun _ => ℕ) W
        (fun _ v => Nat.shiftRight v (Nat.add (Nat.mod v 256) 8)) i) 256
    let test := fun i : ℕ =>
      let v := Nat.add st (Nat.mul 2 i)
      let w := fetch W i
      let m := Nat.sub (Nat.mul H v) 1
      verify m w (fun _ => true) && cover m w 1
        (fun b =>
          let a := Nat.div m b
          let t := f b a
          Nat.ble b (Nat.mul 2 (Nat.pow v 2)) || Nat.ble m (Nat.mul 2 (Nat.pow b 2)) ||
            (Nat.beq (Nat.mod (Nat.mul t a) b) 1 && Nat.blt t b &&
              (!(Nat.beq (Nat.mod t (Nat.pow v 2)) 0) || Nat.ble b (Nat.mul 2 t))))
    Nat.rec (motive := fun _ => ℕ → Bool) test
      (fun j prev a => prev a && prev (Nat.add a (Nat.pow 2 j))) d 0 = true →
    st+2*2^d ≤ v := by
  intro read root skip child next small power f verify cover fetch test cert
  by_contra! hu
  obtain ⟨i,hi,hei⟩ : ∃ i, i < 2^d ∧ v = st+2*i := by
    clear cert
    obtain ⟨a,ha⟩ := hv
    obtain ⟨b,hb'⟩ := ho
    exact ⟨(v-st) / 2, by omega, by omega⟩
  have h := whole_block test i d 0 (Nat.zero_le _) (by simpa using hi) cert
  let m := Nat.sub (Nat.mul H v) 1
  have hm : m = A*B := by change H*v-1 = _; omega
  have hpos : 0 < m := by
    have ha : 0 < A := Nat.pos_of_mul_pos_left (show 0 < k*v^2*A by omega)
    have hb0 : 0 < B := by omega
    rw [hm]; positivity
  have hc : Nat.Coprime B A :=
    ((adjacent hr.symm).of_dvd_left (show B ∣ s*B^2 by
      rw [sq]; exact dvd_mul_of_dvd_right (dvd_mul_right B B) _)).of_dvd_right
      (dvd_mul_left A _)
  let ok := fun b =>
      let a := Nat.div m b
      let t := f b a
      Nat.ble b (Nat.mul 2 (Nat.pow v 2)) || Nat.ble m (Nat.mul 2 (Nat.pow b 2)) ||
        (Nat.beq (Nat.mod (Nat.mul t a) b) 1 && Nat.blt t b &&
          (!(Nat.beq (Nat.mod t (Nat.pow v 2)) 0) || Nat.ble b (Nat.mul 2 t)))
  have h' : (verify m (fetch W i) (fun _ => true) && cover m (fetch W i) 1 ok) = true := by
    unfold ok m
    rw [hei]
    exact h
  have proof := verify_tree read root child next small power
    small_prime (fun a e n hn he => binary_power a n 88 e hn he) fuel
  have checked := (proof m (fetch W i) (fun _ => true) hpos (Bool.and_eq_true_iff.mp h').1).2
  have hb' := checked 1 ok (Bool.and_eq_true_iff.mp h').2 B A (by rw [hm, mul_comm]) hc
  rw [one_mul] at hb'
  exact divisor_test f hm hb hr hs hb' hk

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
lemma rows_63_3 (hv : Odd v) (h : 3615 ≤ v)
    (hk : 0 < k) (hs : 0 < s) (hf : A*B+1 = 13835058055282163712*v)
    (hb : 2*(k*v^2) < B) (hr : k*v^2*A = s*B^2+1) :
    5023 ≤ v := by
  have go := fun i w ho hi =>
    row_interval 13835058055282163712 i w 6 32 hv ho hi hk hs hf hb hr
  have h:=go 3615 0x124c7e8b561a5c4a33288114ccd4778829817e701be79b13164a8748893ac5e57f1b1556819480d7333708471d39a34be1d8b6cb213a0620cb6b488c00ddd8ef461e9b813cd470a5f5887dc84014dc52c707a1350afb4e66c89779891b311bc926da93b64a6486f3205fb12492ac4104f905f80281a35f71915483c8e741a1526752a15b29cc1328e9770eecd0da99a0ea124a71f165b10fa067514047801ebb1c00e414211f9be3708ca8769c4344b9d63204f813c50148491a90a492608f0346fa5b234b487ccce2eb8ea01aceb1b82922e9c4bc6cc495161a8c7f1cb87e827043b415a257b03d18009f3727aaa2a693824cc17e8182d29783974816900ca89b0cf1218b9caa71f644aa6fb9d56b3914007b4de2bf55c88ce96241d04c4cb64a8da199c43f7988786e94f409e0081bec75373a2ac474433264b97f19d53232529969b600aa1a63753f49215269212004b6a1335cc8578e882c71baf231e7ce063f990fa46cb013daf5368b766ce1c8410c83a0e286928f02fe3a86c66cb42fd1aa4ea4d81327a11e00a51ce9bdb9d19271f4a47864c4d2d8f463a660142fb39d4f69b411ae72104cc645013d23a3e99e8ad6cbfceab111da8cdcd24f369880b36969af226c342161c44af3e98264a8ab746c1a (by decide) h (by decide +kernel)
  have h:=go 3743 0x31be796910ea7f1d169e2674e41d80d385d90f99ad7e6c27ccc8d0d413c014dbe61d770d00802a5d70c4dd8d029b96293949b323118d9f41914b6d6ad18811064a4611e5239b3a247b448734cc9884f925d33cb12f000c4bd80c677ea065c963f955a74405c4458ac425504990cf6c363e31e827802ac78d82d447c98d0bf00500ea34b54525c3c9441b2804f1ffbd192873a9713a44002c37194db7c469f3f386c4c3c7209f0b02fc8e69d09403fc13e7f40e86410d1191900238b02016c334273e73fab49859de9c31806978da8e45210062e3a09e2307f80385c8865f1d5222315804f019e1f204011e375522bc300279088eaa4846496eb9618a262e919002127cb8e7c8844d29b2e0df810708f87f909e920ed2423c04f3a59921200b7d4f96e3b340679d1dd1d02c20a99320e83fc80c1e365ab53b37fb52942fc56004f5bb3294ac13ed42ca662c6260830c8d207cf2743c7f8a49c76f88caae3a9031b8e801458b7099b230b4e64175cb23ef7464a9b1f14adcad59169d83b01b435c25995bd1f29047ba1d50a8da3e76a9ab52b005c1279741da713c3d903123 (by decide) h (by decide +kernel)
  have h:=go 3871 0x11f004cc96794c9d399a834a1002fc897827ca47fe6467c6c74c13f38fa1a5343ad38eaf90cb00413f40e30c0ed4412a362a712300413e5d4bdb6a900027c017430eae374137989a1809f0f7c91b378d9ca002ca921493b3302530fa1c62eaa106855812112984262009f072788a9f8e4fc93826c27c139c4a0090da219373b7fc67427c465fbb97ad62504f8f12b2371680a0749c75e28641a3c9025dd460d813c00f1436e0b7e7c62c8e83040140d78841c8684cab70a47c823c09a29d4a70179909a06891f72c4eb8c423eaf140ab2a04f937799241c342bca84aca4d844884f868be549b80f8c8c34601b1b06cc2be60b62206f808f0e89ef8c8c12cd4db8742f1cb53122327ce5db12438faee94cf18c94e853c665c8462a0dc03ec3020f3d917374c33910e4e3e08f005b38b05598c78da710048fb454b52f0408d0fb244f7a6edc7a10b0002f5a271eccc409e00b91f3e1add9fa24c3ad956cf980b7428c37c011ce43999a800ff42f99230278c3ed0a818d9c8b78ca5b2e4c01bbce8d013c0173b023ddb9e013c07e61193d193b204f00413f98fa60cd1809ee03f72b2a (by decide) h (by decide +kernel)
  have h:=go 3999 0x54b4fa1a212222a04ef144f9e961a46343fc54042be90b882b3124133191c0680122de82f69ce818f363f69945a40a572ad210c5847802f98862f63d4c32458894232b85e4449478739ccdab6d4fcc5d60f83a2be0bd47459d981016f7ea841b68f29210c012a5ee0fa7e6e540c4cb511138246005645f00c64d05222a11a231a18529b0fa538027b4963a4652327c1ffc4260411eb408e9303fc0144ed5c4f20a0013c8105aad1c6404f32b0475c58c44427c20fbb8b4ec807ea55891900057fcc75d0c53b0f51911f20cda109f229982504f8989b5af2e3c0cd88f8b98c9a823c930c1a7889f1b04798493624250d0a9586b9bad69059933111a642d6240ef8fa448969682fde43a2527409c1e3403200273c763b5bf49b5506bcfd4e1a9084d809e00a709842cce017e7af14c62178479c0d641e2d3304f827ccc129803c42af2338ed23a42427c660632918d0281ceebc840df842a403100407042348215a3c413e09bb195a606a28fe52c4819bf988c7c0152aaf5e4a13bc09c42a04a6838680168424eb1bd41 (by decide) h (by decide +kernel)
  have h:=go 4127 0x3c9a463880292db40bc902d51895c4209f005a2116cd99d052f9f5bbc264c480607f92c883e4e4ee8bbbabea79b3911f3a27c95b1683d332c0e2530cff1144c000b816ce55c9907d0f436060f98000827ea9265999c01ab2a2c6006638878ccbd6633613e44a4ba44654911c005e5f4520dcd4e009d0d042cd5a214a9219332726c3e580ff084cf10047719365ab683288211b2d02ce7400b6388a61ba29827cc5fafd3981801ef5fd02de19c139e6c5480211b78397262e70b2362872378907d1c77d0a94709971d0df119106a8ca4ae42640e786c19405b381800159fa3cf6b3dd0fa299121191b20023df23113b4d0328e02fc02782124099670c6e2b34351a1984a3256600aab761d1b9905941cd0c49433671380e664327c08da18486394e3629f53a86c36ff1291e209c51f0781326ddd18d3979cc14481c95a104a8d336c6a61973219e406022408b3b550df251908a86ad38b63d0516f655b1a975d10a00aa4dc301ba407ac3a0c15658a11b215f9b56509d305720a111f12a46905284dfa64e748a2289c1d302784ccd232c (by decide) h (by decide +kernel)
  have h:=go 4255 0x3b9b3aac7452f6155cef0d99914b0aa96085e7ce5047802692c7abb5928a62e8f15000dde78a96a5e09e08f52d4d971868c85f8508c9a06f92a48a72700f6413b22c74c8c461ec324003834b1b1b993700ca17293c86062460583213e215c4874186d9e4e910192c32004d8c9870af8640004fe7ddd526f4f1c848fbb4992a31ad3e7367a4e664c102138e81ec942d3520b3babeeaf747352a2926c1f61b3260c14023ee0ff1495d9674b484800b272ab5edcd1047813c3a80209f9fa473671823698d9fac9c13cc5820134a56be5660172320b22ab2a3074912a027b10752aeb8594aaafaf32a2af3a58600a475ef3373105f80749b91898a138494c9008fc017f3caecb3120114a106b484aa2da3706ca0a391d6394efa73600280861b08e4d09803a68ed4c4999330b05d0041947fbfa568e3f20e88ea7437c13e49004f003176c62ad4ec823c224d47ada367a33b03abc9599989d1905fb0b179415cd6a771039d09f13103ce46d55642d59a0c353156aadba137247a34a57021b340ba90f955dc539a81123d4bc8467d4355a220061edef3af21 (by decide) h (by decide +kernel)
  have h:=go 4383 0xdd5b75713c1d3422d1856bd8988008e7396d73f09f21887d86b1d0d39b47408f121551b944368c77ca004f00eb6296879b6645265c74a84c6fc3c1368e5a92363070d08f78899623f1f0400c13c6d4a6bdca0180268fdc35a980800847a161871821a2162aa748126cb5d031d4e47fc179ba53a99d1b33b6d08c90e290b0e013c015dd13f38ecf49cae392faf2a1781926632d3089d4031e838940884f06746081bac4b5750f86a72a693e22139c3122ad07f8c8c21fa759890edfed49c2211f44840501098b364c80162c701b6ac8cdef0356b99b14e70402828ad21015354fc8594953c21a91f33e217a98bde129c8133489624469d9b09f113827c0bf073d747f99b86cac1c36c846ceb19f236225c20e4f4129d5093286567a9d197b1cdb0c9c4298a12948e9a2e7cc9789b82b0dd7c0fe299930200894cf214ec340e04f0a902047df5263c04f00427cdb81443704f29033c5481a2d1c154284354f928489b170f2bd23b264e8459e384a4247005435aa223b3525eb9b4861b2c04f8003fd967bd48ed19330580e9589c93c6cc4000bff94f7a59827a07f949c37c01c64ec4a606291730c9982fc017376dd5b523d9b4f013e35221e3c5a3cb348 (by decide) h (by decide +kernel)
  have h:=go 4511 0x1c4c8b19db33793841ca13b003109d39090ccb6af5fb14a6c09e2f44a34460e9d1c0089d1b05fb540cb2ff77f5ab4812a4519c68da3078e4db9c0cc96a3fb5b5ad264366c4b4342802f82bf8ec414d30298efcc8c1c8e19d04f04f8d437d1d09f202074e038215af72595b0e9799026d21789b08f1e1208b0b306ca4ce5aa723223801a8948c06e664020d209f759b5194b0cc1c600b80c52606edc744698f073239a674ac903870036284e1a5c388a23790d42235027990022cbe3835400404405817e70983fd863042d0b4027c220af00513d58f0794e882b009427a14f991ea0ca4e7c884c49ca4f548150d99960985f98840ff06c9d1938d62a24bd3e6174da007001dd293accc4e4e2aa31e30b9900af04e0cf027a8b171258dc60cb95904fba458f98bcdc3e864a44b18c48cc48b9d1a288a67c6817efd69b6459b7128265a474a4cc95014c5eae4773a64368d452e4e1d3130b4d80167c26b28dfa493982fc0e10aff3e347dd28533b73660602225c482ff72206b6aa04441b400d604ac3fdc34d02790a8c3e4e0bf38135c83626823f36fb212506f9801396fe4332180ea8ad531f01b (by decide) h (by decide +kernel)
  have h:=go 4639 0x5b6322458604fdb26d019ab05f82fc01635506ab54736d14495c0d04a6e04f0b171182781673a908d9c7c4646cac4e93686013e0092185a5a03efe9f1d44d88da1c3e9621695a27cc817e0ff37816d19b8004d1123599611787e4e38948b38fa5a4223de7d0a7992d114d362e13e6319b75232689268420d1005b558726dcc40010c81f1eb9324c4bdc91908090a9b1b3a8485a8911d66b156369e00258c2bcadcbcc802f5d31eca413a350940a800a3ce8090df9a027c22574a579324a84002f928f47950db06c170e569959b51930255c328681f46413c858ea4ad0341b18d009f1420214220a4da09f12aa0bd129b2190c4802dde4587b7321a0624636002045adc6725df3688704f8b3cb11325393005b487cf90f4d813e43201e8e97874c6d005d85796ae514e2836e4250e978700a4234f1dc7dc17c8f99006f9b172aa4755690ab29d4a875211a7460d0769d02fc5203232c6f11d2d38029957deb55e4a2461b772800fb1390056445821b4995e42413e22c8b525881a8973a88c3b5793c5f93f67a368a1d7e4271d027a4c9c274560597a12508d1379904f2d51936 (by decide) h (by decide +kernel)
  have h:=go 4767 0x2c8eaa9ff5214a6e096742b8469b314540a0a42023d9942e00023f03ff9cc90cfc85c8c8b8113542310027870a20fb3f5589217ef8a53dd1b2f1d8ae0d78478b8a05e852606de10c9f837cb4388539acd9e06c66c0095345926ac8c100206c556a5935db82980503281f844260f471e9c1d0431963050d2b46e14007d807c85c64367a2d6872a752019ed65c89d77e3a7a802c8efe55b70ff1f04ad7dc628948ae9d04f0037285890e5eab806e48c3fc00fafb716dbaa040cae21b3672ceaccc40aee03285c23c42c93d7959cda30285c140929c2317b2a33302515e8c4596caacf8c3025936b4a0b068f9c9be256e3a1940d95790801ea9f1b1894dba6eb7a7341b6e751b816466665e3191444565f8920b93c79ca84e714eb1991e776d5fd323939e1b0fe6d0e305f0a9b12302f9146362431b002f50a4cecd0c80213e5f6480b53a10f005d2d088b56285842a64e000c0e4516e6808f2d865d584fb44a11dec24a538a9b330679a5106d148d09d55367b0f9a154f9518e105f811e72ab2f027b27188d7ef993c31007aae70854a6e002a1ffaff6e191286fd18e5192f008f020fde07dc9b8a8e77dad28678db452741709430a908548ce901694c9839904f00d09254f (by decide) h (by decide +kernel)
  have h:=go 4895 0x704f8bb0c9287f8b3488cf626d82d14a09aef5b6cf0467249ef352d09f174b49a40162ffc9b4a1a41804f0eda3e5409e18ed06c9c13e7099333c763e89417e18119444cc9b9fa00aa94de9b5bd307d142113637e2230056504d605f9a809299417e0a54fe65002e822dbee510700b52109f15976822a481afd49c0801fd191181914e4165e8256421905049a0e888192b2bd7b928e823c08f070e8000893f4b2c4f3f2086441fe3c4b58d85788800a480069b551866e392736ce813e8b5caebd182fc1feee69b2e0929904f0b931d47609f240145acb686a80537dfb5791291aa4aba6d42ad8f4c0148185eccc3220ff7b1804e4b464f82e46500427cb82a26cd303be40143b77e74e0a19379811dff8db1a053998abd31ce9a02fc8f823a1419c0602a88858745d622163b325a32932c300b0d8908f000981479c5c982f4dd0db98d96343cc87fbfa5c869e27249f698ca84054f46d527d0d80bf23865b46264005de3da90a6c13c6662013106b4d7e999f0b7da2464c016273c55b73260b66a5ae7d8b817e00b4276bc8dcf0df9c4604ba91999020ab684a11ea2c157628c0213600b65b5ac35417a10dbad48a12f3833911210fc1b30 (by decide) h (by decide +kernel)
  exact h

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
lemma rows_64_3 (hv : Odd v) (h : 1809 ≤ v)
    (hk : 0 < k) (hs : 0 < s) (hf : A*B+1 = 27670116110564327424*v)
    (hb : 2*(k*v^2) < B) (hr : k*v^2*A = s*B^2+1) :
    7057 ≤ v := by
  have go := fun i w ho hi =>
    row_interval 27670116110564327424 i w 6 32 hv ho hi hk hs hf hb hr
  have h:=go 1809 0x6a631a9c8c31f352e39009e444627380fb8d8c62ec16661d6320b1b582509bc0d9811305a11b306787d89f62c027813da4f16566e2be0d06781477d2b2c04f8409e7129c3068a14e4c5c37ec56e48e84dd095a4fb88047cc09e00909781f5ba5833df5b8f84e6953a01c45c08a54d06cd43b51c3a5a4a5389312d21300c1e71d7ca947d229f7a302391b36103b3eb4a65c5e1c10c8e5363063c687c1d285934fff064b833d26336535366a4c53a4f8f1200abc78ef3df9c007653e65b12b44ca4f84a31d30437bc725e4611f351a0db8ac00413e28e9f1e7a7a8a6d426a2284bc61a6c291e76e99480c64a97860253880e8cd194253560f837d02bf54c5d6cc88f934027840996d03a3a6d384e9c364a8cdc13e00b511e66dde9fb1a1109f45b744e744bb0ea06c85c2594d48874d1955f014bf399327259909f2c32321c9813cc2c4e00788b6f9999004f08067937110f04ff6274e9aaa04f84bcc6494994a9e14a2627c0f420eb6d1a8f334cb52e994320af00423d9590854ed2813ef07352d3c7519f83fc80e361fe3249234738ca8d54846005028ab996edb2734 (by decide) h (by decide +kernel)
  have h:=go 1937 0x1bf4e602931f9507d0c23c010d911b59c2c12d5a99005c1675f9998104f80213ff165a8cc23a828489f17208f005777627b98686401422b964b9312a46c12b20088b7c2d2007e78d847898c813c471a8ad32243838047985027e655ce6613136027a70b0d494801208c09f3889dd72f4b10ff05eb488bce10a47101da4a50f809f080e1a00407aba7bb45433813d08e1a52c1be43e9a194a8cd8004189676666aa2f569204f45acddae994700b091f4388c842327c701feb499b2227005f5e764e373802785979f2b99a8cf85be5d4e3a2b946c2659b2d0010ffbb2157da9cba909f40e36cbe77640c85ce15923490f0f99181437927232de4db41342959abe7f1f0386109802fc015ebac32cce4d0c01d4c4209f223dc7c3613a78470d417e2108185286e947029f704e3a9590562f90b2d147bbff04ac2c0d9116ad203482977317e3cc88810ef1444b5320016b3a2c0e98e6e1364e84f967186acfc2d54fe84992a004f0ec19245facdb7eea3e5f4255310d9122e4654b93a3e640ff42c67ab12d18d391a6200ca1904f0478c79d0a29c0162714d8dbd37670483b607f78f27 (by decide) h (by decide +kernel)
  have h:=go 2065 0x3b9324b8a955991061cda1b0e19d77ebc98667e6a33469428e1908308b58c8cce06cc0e02015e190b69d158a769b523c3102a3690b2929193423665702423858fda15dd343b44650c348692a1e0c633fff0642c30059d6da2cdd9a9a2e42274444f65928386009fd5240717560847c0844c131223f703f77436560968949c7c3017002758fb04dd0181336c6834d979892c54d6921be265d51ac84c40df3c29615e5a38473a13e2525fca9631c6cb8892ab4a3a09f027a2d2a1738f4cc84f84baba3643017996668f249cd85983682fc4e7484f069e65065992a0cf069d7711d1b0678704788835ee04ec11857c081ed11a51b0579b40c90827c0135b3baad4e413cd4d9364a0cf0016c48ea2e768004f10192109fea4c286a09c5f4e8d102dfcdb95249f3205f804f50393559c95b8cb5f480958d4c22a13ee91442924510e520257a09013e04f0dbc38c9a52bf9785f904dc0d1bf262607f8b75c272813bc5180e9200bb083348e4d48a1be8c1e6c2ba8ebc7e91f380252368680889898439d1d1b (by decide) h (by decide +kernel)
  have h:=go 2193 0x2625414080290b86684b890b01ddf0f8d9c20c4e7c843f2609e5c507c567a04f00483c6bf93bd3f4920f1908f0bb8ea93c08f01624f9286fc8008c557c70bf43013e1007ccd84f9ad066acf89052546039a5949091808f08004f0f0051b41993b76633e0cb02059668d850d08278f4d9091250802092122cd6c9bde070d30005a62278add9987f8219c27967a7c47c1fe570fdef46e2030017a94e7017e6e65599b013321701843213e0949ab7c48d4427094f0340edd1b8733ed7065200e0a067a4e925494902a4c1380d8db1c013c0164c165b66744810d323824e0ea192f8fe04bc8800427ea0ee86cd40f461cbd3e13e3dd5d2c2b111aa8309b83620fe6433c84013c0176b493eb93d204c714d09282459e6468808f2a78108426a1a43ea5861e7ccc2f2ca7d0f800b34f51cb72f2002e80ac8b19f9c83fc13e1b0474e7a921e6426e0671c4a58d29260058352bdcf4d8bfb9da71f64e99800847e27cda2dd9e12ce0d8c01a6843a3cf5b0eb7d9089424f1f49120ecd8c8fa0cb04f894005029114da9782fc1447ca4a400bbdf90408f4d0e240e26d5442cd00d30001a05659dbb30 (by decide) h (by decide +kernel)
  have h:=go 2321 0xc5589b1509f39b66b81f1d60cd38951a7701904f005d3f74246e9e020a429440511252b0e94da356651966d1814266551664e993258005215891f1c002850543b1e065a64700533b67a1aaeb221492504d4362063484e8578d13a00adefe14cd20dea3d72c49b46ce0ce865c320338e897890c7129f1c11e8d4409cb413f813c3a6a5e42005cc69cbd9a3013c674e46141230b845e238684e42033c0b80328a8c7409e7216027802d1967a3b754ec7d48bddcc93474f97ae7510ae6074b43559191a018b4fa2e0d968278431019270af80cf0e9c6a3a867c9549a01c9112b1ac349ce411e05ec1f625a9e5320daaf4ffffa851c13e66ebd2ee12a13e5f30e95d2071d09f2087f9a62d623035836e1c3313c53e3e419ec6f574abd2a4fca81ad4a17e4a0012a19802822953adcc4200a83657c353207cde938e87b7493b78843e6c284d89da668c99104f8a8690940030098a8164ae1f8c999047adecc92118f04847417e15f7ef6d1a987a14a689600a0483edf392592934b36c703301766bedd30fd0650be2519781ce2a8e6ad9f33209f04f87841f246c0104fd65bb0b35204fbec3ac2fd829a2b480278166569ca8380a (by decide) h (by decide +kernel)
  have h:=go 2449 0xbc34d56c0c5b893a02d4742fd0802f979858daa86323c549cc2be0f91a38590c63494867c2232a078802d3991f9c7e881c3d7513b1300a904281f0278522a2209efa02a75baa985eca4aea265c15c86d35c6d17113f6a8484941071e1cd6cccc7abf724147e2ba5e1204403230e18f589e2f23008ab0aa63a1ff503209e37380181664f1b96a9442966e33489e124d4a70c030a85fa2b44465df9a0624828733a86c6e0b545e429051b0ff0b70119d00d0c801540b2bacbf4713831f181217b29199d927383c90da068b803680027cfa4bdc6a9a8859b60023fce766c21ea904303425020f98183d92caf6c19f375d7cd8aa5084b83adaa04a420bf6656748c8711d6cdd325a27fb3a301811f271d001209482a93f342aa7a52baf1919a8679f1a44b7c79d3b20946d263c24c84e8cc121e23a9dc9c50664765cf910395a8c27c4c04f321540a1901821c57102524013e42600c1fe040c0410852a13a6243be651fc2e5893d3231998d970003071689996013c2703468529b187c827c01718adf65ff1d20e6018e1b223208 (by decide) h (by decide +kernel)
  have h:=go 2577 0x746e3312430043f4ea297666659e14287c05f801a4e84a43b1000023ca74e9a97827913791f5e5cc0e07d987c09e00b64d82699e9f9d455cfb312109f4dd66992b5d219721c0011053cc96e5e09e0d1c899d4364e93f0a4210cf48b7d1857bed7ec2f500a0e9b4360ff3722071597009f04d51d2753421eb51082a7325092330478cfdf4a56100f6951163084dc8da6427dfd2b46724f8e7cacd1f005490a315934d80161046866e8c60029d09571c7e7004eaff66288d310ca96322848aa6b218296f6294209e45062001b487ce2fbd18bc1943a724e2043af5dae3a19f1015e6464e483013cc017ff1a33db9f9009e6000bf8164cd1aa62d923ae0748405ada0c8afa92a909c1356c48948500533755ab39c1a7d920004c8828d665a09f36b38749c00587bc35e67e6a605a175240b494438268fa113942907001410f2d237470c60729c27cc58f7da7c00bb4ecd5daa31040c89f80219e1950f2dbd5b305632a2d18f18800724813230e8bcfce169019869de94921c61b044e04c0e68db86d5069e941f11099827c0145e71e7b7a7c709dc4631a24c1d6a11393508874809f3984d93833c5a944adee29b3f (by decide) h (by decide +kernel)
  have h:=go 2705 0x1e689d4fa0ebbe1f68d20a063623e674b020f086c708525e561afd7567248ffd95491009f2d4fd292b2b0107c68816221e50ecdd5a9f921063ad41f69524eb234f531114662b8fb8d0e5c5ea31e0f9d689c7833c0019768aadce027c02b9a0cc4c009e28733a4a1680e7587cc8f40104fceabd3b364a027811e0e170de1b4c14c4993491e172c4e4c8ea4b0278f448e94174cdf75e8959559d1090264c013de76659b966c27c8a1e771cbd88c0279a6bbeacb0cdd26a8a49202d82c13c09eb53e3ebc2fccc24007a74e739629b2ffbd0a98674b58fe6535498804f9959c4d9ada6241f04f1b28d9c1d1ec42cc49466818052ffc4467209e14f129129356eacd5e12a0e164ad10122f54949729f331c62640264609f0af800b5b0de33549270a0a56908848134a9a92b317a04e9a847a7380b972df5a4660f507cb329ba0f9b450016b873cdb503430044fcdb4b53037c72d75e314885c1da633c24139e0902d853e0c368d44a45802e2a21d8cd00238946bc56850c81f4605bf675c3e10278db13a5000c93a7750272604f93c250a22cd9c8702780645e984d7f25a0d59d80c8c80011ecc18d0669413e00be9ad648e58fcc13e7591b2663753d5927a02cd8206 (by decide) h (by decide +kernel)
  have h:=go 2833 0x1b971ca4f219b18026dc00795159c3958148ad27160e428420c20919a013f43bcea92b08f85a3a42c5669d9b40113f46f4c45443550bf200bb8e2e55b0d080b8b52944241c1b0ff3896311484210a221e2b38246b67c68082009e22931293892d28c91e1f6094ea207646f211f0cfa98ea424057bd1a50ed0b3e7604f02786c414946c3a08f200bbbd06f599f075c6c8fdde79d37396de0db8892e2368607000fb3e926948d31f4a2da1940162de7fe1cb2484783185d8942c58a128f804f2106eb720e130d1490af827c4209f11a33e485e004e5e730cfb1d0333ffd5a4441d752562a1b314528d85f8e2f5cacf8814df84a428c71b413ed3867cec9b8c094c48674d1c014f3fbd49209b827802302a776722246535e0fcfb94993804f3b0996277ab829407920c577549199b02f10ff7074d40f0f1204f9ceeba325609b7236006d417781ba505cc18fd6c274c49d2eecf8278b0000dad658eccc009e7eb542b13f1ba9743a0ae26427c7404f304796f58949d0bf008523c0022ba4061da29b06cb272b1f24eb694784c49cd88001c2d1a66e6208f02786c0e1703fc9cc09d79f911a0048386ee5767c8ff23b4f064ac66622941e (by decide) h (by decide +kernel)
  have h:=go 2961 0xe09945932521776da120210ccee7b990b8ae5290bb93e1f360ca1be17df3774e76683323be0f8326801164bd8fe38094ecc4de04a52c8c9984f4c7c470c96013c52664094c61a6859880c86a666a7c1291040f32ead0325c13ad9271d24e607c68d012a8491c5099b9bccc5c9920c8fe54f63e894d4100cc8a3b371b087609204f00108f124bdb9aa3091616ac62304b63475e81d304c6a08f005f62538345f13e36020cd0a1d204f20ecd85a71d3c300e600881925caeccc004d8d61a6694e3682c08a7cd18321713cb5b4e43f0466c1aa542adfe66ccc827c2be3617e32011e00a1d4fff5b868604f0b46e29ec59b3d082ca7018e89302cf5494dcb1b3026ce7500534b183c3b482708c79c4a8a82a7f6423a182d59d49105f986613232079955047a53078da91f10992c057b88a3a4690a9b04f4bad2959f55114322c8940072e85e995146726b44f82beef0e9b37851f292e7cb46e98f92b23e5a5236a3d922c5855cd8c56048490e6ab1d200b2475f60bf342509b80279f83089ea2813cc244cb242c1664ac4f90fa43a37b49f0bf229a8b4e42e0fe1b4b1264ac398cb56c017ee21eb1aa7b980013c8a52da373f (by decide) h (by decide +kernel)
  have h:=go 3089 0x4f88c29f242600b17b5f7da9a865bba709f005b8d40566a40bf320192c686060504f813cd25c084d8a021d08d99168427177c529c0578fd221e52ac949aa40c8f13d0c9202453a2634353f0e2053b72c069710a1b3fd1922cf1096900158ba80a84473b0000a96f316ac8d8862e04af5064c0c83fc13e220016a7960ab9589cea2b130ca73885af1702fc0175cb6bece0a9adc7fd483c7381dcc8f109749a51f4833c0a80009f828607b33d47234f001632e4c0ec866e09e5b71a309c04fa55bb4a527011b70053cc03ef729022c0c8b067f0f16e94cd9a00304f000ba3eacd99c8dce6d00542181a21ea437c890a9abbf969c11781911f121cce04f0e15b31ca91f04f9c48c864707873ee6b043543152df2a4203b70d845a2404f871e76c974b990a28c2bf916d4599330bb0f4318008e9a813e8cb0e9203d54f8aca74b413e0d08362a07257335ea9b00511c8b89abfd1943303b3f8cc1896823c271f324c24b84258cb8559b0c0d8954b1272a74829078848015c440699c25275301fe6fd3e0be60f3a190e9d0f94e96b27c6b30e18720eac751d464bfd1b2a775475005d4e3fa748297cc7a21c9d535838fa10010a01d959960014caaf58b72f (by decide) h (by decide +kernel)
  have h:=go 3217 0xc980023d0546f41ca1a002f125dcbb51d3328ccd69b019098d10a9827ad55b24236e3b07839904f1297546bf5e12133fad85e122720b0016243f5acdac850a29801ace32119c21e7c4a907938f0d1ab420e111966d0c11708e39b474f3005bdb8113d8493c01454dda07c47c6ec0133a7aecd53d750a30b12caab1f11f6643fc4608f6749929b5c042e451e483e04f8980c05813c213019ef34723456409e04d0173692b8c95a1a0c827800a1ee5fcdba8008f00413c2df84ecd14e00847f33e20a1649460011f851a3ca19a942a504e3c9e54e8d72cc971c50499074cd618846421648925e6a44bcb1433a320bf047688c5e6031a3213e00b3fca4c0c86a82a501ab1225247b0725200bff8291bf148362fc2be125409e03c00413df96946fe09fa7b3d0a51992b1f588f8c99ded3a34709e58538480ff10f19406ad6ec50d422702311c5204f05f8b870e990704027c01413e6d35bf3f6c24a16a6438c627623e40168b70ac7bf4166762bf624609e411e463dcd9b05e29f192b2aba33b04f9801de0ddbb8ed0932a656685515e43c65203d24fa1a23433e0050950c15728e04f4571b4e51a1d3d80228227c232c (by decide) h (by decide +kernel)
  have h:=go 3345 0x4f8e4f701888dcda084083404f83f388cfe227209f0e534a9117260259002259d7e353225a8c43b2c64b8e8ce5eb62c2f0da5420bf04047606a6db10ca49d9ca46d7cb5874e4024f0118426388ce86213013c8dc9d095e28f939023ba5362d7bf2969aea9939e8000aebd2fa6a98e48eb04e8d827c98554a73613e44b61d69fb66b152911259d2e853c259cfd97875343c9992c691813c17e04f141320042c6aca75c2ac81a33e81d2b12406f8665f4abc0e467eb269b40009e523597dba7180cffbe5a4cd258ea323d2331104e753c119a999f1b4822ab334a2bb82538030485fe6d485b484e6c0026fb0a6b3b3120ee4950e827deea4d97961005fa68c8cdeb1c26946c3e0ca62f31dc2109f64e98827c8c0a427eda86828c04f1ac53648383ca3a0acbcbc388c092790b2e04fb2641f5a5609e0bc4d4bde74aa74504fbbaaec98a30013e04836a6475344d979c6107539024e6c94c9e274c413e04afd2e80993a40e99490e8f34089c749753609e8c6978856d0cda990469c000b5437a2da81a0af6a4b7459d6008ea22074cb0c164c18f4eab2a0ef9d9941100427d00ed6ac7a7eda80e8e711231a37e002a22a247c414f20090864ceb73c19b44 (by decide) h (by decide +kernel)
  have h:=go 3473 0x4f2009e9caf66a76100504f98449003867a3b66625bd01280bc742fcc80e0521f29b18009c2e868a483622b2212e395e604a9240c00d3a5f7333008f005423de9a1e9ea09f005ba1f52fdea0124f9d1a70c32641c1be15061de938ea5309f7acceb04782147027a20c70989ac714e8e0bf00109f3aee74dbc34d49a991987809e43332237993638c0a13e7c4b372b868e00533299505df1398827c0104fe25314262494f02783875936802e98fb738e52009e1c2a0ff248aa1de532701be1c285661f4d7b1302e4c827800b372df7f72a4019a09d94b26ccc1a069290071129b84041e413a0c1c5d0dd3a23270160d6ceadccda2d585881406790478783003a59f630d4d033c008ff3862dce01be7bdfa3452571098a65e25149d1c48c60a46e621d3b0cdc748b6929d2d0cb24813c1334294a4084989901be3e8320ef993b2888906bfc3b3a6e4b63bf0ad049711106c1709f005def61bd9b06ea1501da79184fa4c06ce89027851e4c1d608f4e04b4314602790b0c8c2824048fa69b29f3df8d9c1005b8c2362ba39c000a5eb504ccb58c86411f67a0dd59f9860b (by decide) h (by decide +kernel)
  have h:=go 3601 0x4aaf39f1d011e68d4eb12cd9c918006aa485f3a6678887f8c00051d7da891e9980ae5c17050b4848d4d09884cd32813c4cf4ae02bc7c316ee6297788993a004e9d18053e598746bcb8813e0e548b441588a8a60ff64537cb510a6d0c9298f270221da710d12e7598d809e27b324388d401592f60f6c4745019e00b86827a0dcf89a26d4a3a57a2846cba366004f102a150c7cda1f453821da0ad38a866e6418d43a5a8c8225287ced8a1c5624a8f2e7d20683e601fe348cb521505f827cfceb468d4d5144565d50253630010b47579998b235213057800a0ad1565c9ec4342fc9288909375638216d287d18860af0a10bbd234ac940d483e8de9d2119b42588ca10bf005a4d81ed9a882bc27e64858a8b3a03a1b79b09f515da29034eb52b064a0445cced36c320319a271d19e99661c00614c8a35cf6b0f0e2a6980aeb271f008caad7a45c24e760052495c7c43e02783551fc212de9f004f39dce4e5475b55e9591097d9f1835714a64f400a7738e847989c5279b0b45126cd302e848c423d8d7a27994e041d63563ec86b994a403670c86788ce632b63a7c070427a61d9f0063c959d39 (by decide) h (by decide +kernel)
  have h:=go 3729 0x77bd151582f0213920406051103efe6f3a45082e99fd2823e2e01d81182798a863c0161066c6353a34a07a11c5146210cf12813ca77df560b8f46847181628212a98628c9d99e4f4275e94233a04f1ffbd18478c86b363291e2429773e888b0d709813ccc4c98da2f32b7b3d296b0d9a9027c1c11e8d82e5cb454f08688cb0eb8c366af8121f3321bc738ac8859de9c31806b199c08d0d09f648f1556fd342fc00179aee1c353e07f80385dc4e013e12c69272d31bdc741c401022d512d4b88e4e6c60a3e2044ac409eaed0075524223e2677f074180279cac4012c4c8ce388d7d9201559db3bd1c4e17e2b3274e3e36802a25e90b32d108cd99b5112d342007891606edcc809e554ca93b17a69636ad102b852a71b33267586a1f17002fedafaa5ea1b0dceead03a5f297a00485c7d0e2376f53ec9e8a6cc85e53680004f3cbbcddaa79c9fd8c8e027c1c79a0eaeb4842b3573265e4e594c539c97ddd08c0a92010fb6cd98013c3bd5212708082498fd16ac35c6608f32fe19b29027890172021943e9c26516adef1ffb3ced720750499005c8f4d9cf7a7a23f004b614b9665a99d4d (by decide) h (by decide +kernel)
  have h:=go 3857 0x69522e1840899002205988eb43486e68d1a59e929cd96892bd7b119827c381b5830d8c84460bc77317aa6344e78aa727c2bd21464dc7d232154e91d321def3e027835a4b992c686ae000a6aa2cd6a6009e09829530809d3d3abf6a4a35864c9c0104fa1e6142727a348810b1593e6004f07d7992502782fc010bf8095e01deaa998fbe6549206cdaea31f063d0032cb49fab940200a06bc420e409f20915df42b4df99f374449827878408b2941e01f26858996d0c8d89c481b12a52b1500db31a777a93808fe74ad638f98813d11f34a480a6cf411e1cec6c901fdd461618d862e9883f53b97684dc13e00bfb4975373a067aacd9f242488d8896642c03366c2fc4615f20087ea62e67a802e90c8b272fddfe4bca417e4a6d4362d9b29d466569900687397215fa07cc08bc641633049447bfa93e0326484de7e39c3ac60700fc2a9211041d1847914863baca31f20181bedd71b0241b3621849f06813e01e8e9391284f009e03f308c9e8cb90031d52507467cc00ff840a115ea40bf15ac750000051c313d66626a6329a84cb8bd8b44fabb020e6272c0104fb2e3363366cb0ea9023d4334fb1a4d9c0de53a09e64625c2b43 (by decide) h (by decide +kernel)
  have h:=go 3985 0x1d111b8d9c530a144009e100279db464502ff3953e9f7ab64010ff1a36691a9d24580085d6caa7298e653480217e300c10c767a47c51656e25067aee86d128a7d14d53569659d3f02784b9c746561103291682522e291ef58d85e04f027813c5005062160b09c3bddcc8d9ca4e1d0752e79d54e19d712725fa6a3341f82acdc30391851f7019e2b32ff50e8e813c33c4749409e0ff4de192e02781002f9f1b04f14875ea4dae8992f080209e388a9729fa0f09400cf1c6d199449a41a7889f15f140388e8d4c2a161b688cb9884cb5530ad595ce9b827c80209fce704f1dea6182d5b3192313093463609f28901b4a3ccc6d9e3ec3a0e3b9f008cea3134958e65f5bc64d8163440c7fd93a03654e6a0012b0f00ce4bcc09ca938f9c7691d21213e0ff2007c26d0c0558c68a48486f3eaaf220540eaa995b326604f00027bdb9e74dc149097a1d18469042b5889cfa7a464809d0d10f83604fa29664a900c906466b3c9959b90478303bc8fe94eefd24f0a013a2f259a589f8f004eaf51151d375ea9914197a9a943e0676a527cd9d08f1f3aba5082782715519d576ee1466e5e51a95351e094dc3a30dd63992a (by decide) h (by decide +kernel)
  have h:=go 4113 0x3092d518f803114231f49bff8e1492823c19e0758a91335a4213e4fe2a849c17e6d5511f626206fc2861d250027fe95c3b993460da08d69add694e92968250ae1795a720050a029d0950e96864cc9c9b0f87f8e490390b82d257b01366c6cfbfd96a253d9b118278980cb5464a77a11b3a00055ad491dc826e0a157386c80280ec11def4d01455494779f426a04f0007fa7a3b1c6e884ddb4b5578daa04e81a2466605d5426013e4a71b404ea86044ca709fe2126282700159fa3cf6b3dd0fb928e00ad9686accc0a72070ac81c6a32508f3910d9d80085f8e66741982306534192a050b215179b3e0a782fc003f466648233611e3561b390cf6ca57b987cc809e016dd0939013e1238d2960a7d4ea61f3b3183a720209c51f18882b1551323652f8e1c9d0f1778ca74fce96001067ac5580fd10961c0012dd20adcc41330d1b4bba1321942646cf0ab70c4f809e609f07f8e0649f53e6cf5801b464518ce8c59b87014023cbf48c57971166ce463ca1230b2e36506bf89b19490cd1bc55213253286424445409de289f18f252230ca522922546ca123200827e711d895a1a90200c422424f981802f50fd2f1c86c70d0073b279e0da341 (by decide) h (by decide +kernel)
  have h:=go 4241 0x229e90b9333e5c013ccc3b857aee0fa10e3e9b000e6e2cd9ba2182fc92b1d2762971b284929240c8cc13e2b638d3e13e363cc80b06427c29e2e0d611a54c4983997e50d8595815f02787413c464a75615823c4c0702d5bd665040c7823c9b51d3270f93eda5cf9688fa9b173d587400b947f5236e8e4167757dd5ee8e6a527f2905f99801ed52ebe8f514004107ee8b5d741b42094124ac3e027c52347cac1b93a088db199a02b3aaf1b08e9c0660b07f83366c88059c6413c4acda123d2bce8459d34a0d2adf4a1fbf8328c13e002ccc4f8b339411e00a8d51a4b60a095bee585e44643326228df3135052cda283a6cb60ca088533a310a8a333047a7f8cb89800139fd6c9997823c0240012df1fdda97324365188f82b09f2f29ce9298022f5918a72148651484a00ac9f6d21b87a09e115fd49310cc51eb54e3a09f05f8ff972d3980219f212100b76860cf0c28180900810d8c9182e11e00827bbd46366eac8c092361ac8a9627809f05f86d7740a4e2fb5a536047839723046c7366437c7a1edef3af1df171c82409e69842362a45536758146cb8b7aec65a4252b1b156111c3eb362944c66cf27c1d (by decide) h (by decide +kernel)
  have h:=go 4369 0x1df0df883d74a6809f005ccd21561bf41200285ff14607b6e7e333c6c196868ef93c29a4e6e46f8db80288b1a15aa30bc5e7c651fbf46c3a843c0062a63ea87ae450c0e4eb32a507c13e0df6ebaaa936330053f86f58bb382004b1b0559a1042144013599180818e54d27c4e262400c7bfab86a1f3368e4b57c85a166cbc1be00a5357df27a7a097ea35b0eda535032edfcb488bb24fa70009f87162d8d55290f743d8dd41f0e0ffb1d3a915dd2b8f017e3b5342b4af065005ba4f87f80a007f860727e2ccc9db0fe3a8641181d15f04fb3e72c53327090b40fb889030d4c2b899162687ec7d0d46cc82d3a4675373e6204f08a90f86d193908f2d12160485d8abb48214b1b66246002fab61fcc3d6390003b024b8a826600f2a9d21bc8db68ca313827c280cf961020c7ed49d748c980ec2aaacb503a8d46a9f25091366323d2997024010b4d951b425e5a32ac465000e817e3122186e742083a8b87eb6e4f3003662700361aa68666072e41294cc90a3393180f0f15f9a694830f92a6c0104fa6812b336619e9d4c00141d25dab78a72344c2308f1d97255a1009f1a910f1e2d1e59b934963c87438c6cc03f074a4442452c2aa582179f63d47627413cd2a636761dfcc6587c015228470027c0833a5afa61c346 (by decide) h (by decide +kernel)
  have h:=go 4497 0xaf8e0f1c4e65c019c3ab71a84b5ed2a4334e527472d689b2b085a6ced7812045ee26254c52520388a559e994a4c4b990b980236d5483c2222420380ff30043e0a11d3932083b6a74efa8284c830d5c3364204f36455894ac45e1231a0c1b16858881368516b001cfa069d719ab9f7d54bf684468d4ccec6a58c34a949d8104323531ac2973e75e7c1864d908f1adf971700679c000cf96b59c6d0340ff618c10b409f1d2c86e8d70f271f0a8463670f9b9d1d5709940109f082b90edd38206001ed1b2d051b343364dd631972634e84f66404f52533e72cab689e48a1fe128fc13e485017e03526451959cd60c7eaa54e1e52385f4a7419001060f3724f4c880f93104e099b16ae467fa19013c46cdf9b401734ee94b0fd2c00a5b80086c68566cdcd0971479714b70e27520c2d360059f09aca37ec9a6700b2364033ce68c6c17e006b7f94296f500c0444b8905fee440d6d5caa64ca5c5c0e219c2d225816136192420014a55c3353004b399180025da645c72f2791b483302211d5b91104e817e7c3e45239ba4682fc7a027cc4c11d7c528da9013cc2408f2114ff48fad9b225e5d211d19 (by decide) h (by decide +kernel)
  have h:=go 4625 0x43054da45931885561b93e98f1d3f3920383be081023c45dc0ecbf4e142aac9b1242c3508943e8b2da4e27cd417ea8ff52b2a3204f0a873153991f432211e00691861c3fc150423e30acc92868f15f654bbd5a47c470d1107bd66a6cf5e273833d003e367036d684e48004f0bea649cc0790130252a31c7327b124308c8dbdb990b94903a51971a332409075069e213000026a474f3730381571a9c888fde408fe8a9936536874ce66ca9980a1a54742fccdb33676d7407d8b5762735300ee3368940c9a82fc34fe5c94b40ac3602c651587c4c88fa4a9109c02fc04336834e6ce41be56fbd2a2a04f0e6008cfc0b1ced188a66b271e4b4852508f149870c82ca4f042cc288f9900859f721f0bf690f04e09e34027b547a8dc56213442900f98acdc0c12026bcd28f01a868af41206da3ac87418cc53882cd84f8f0ecaa4a487bb4a6a7a6320b004f839f1deccf6a7c609f0910058db530e3b337c2213e500d0d753c20b076b6013c0900f9874b1a4c08f29172109f4c9d0e05409f1010ccb6af5fb14ae3b2a39c128e84017d23da76664b0d0bf003453b6d4304751 (by decide) h (by decide +kernel)
  have h:=go 4753 0x49de3ab1f2fbcf81694db2138462206586498200978c3125766a17b32738c4958cc8366129af26271a44236738b9bf4ae243129bfd216c3732293c0011e2a37ad4b81ebc77a34c95ae1848c382e233304f91aa10ae559c8c44027835e41f2821016181c1343fa971c24c0bc4c37c83460c9b823cd7170a61c19f3f00043ffb592a71c9e93998443606358b490380277d6e2b30d0e6d18142e1c5a7010a9c3a3540542600e507b569102fc3023d11a2157684026804a0c7684cca96472c613620acf0c0a36dcea3702c8d8dccbc6322888acbf1241704f970edd12554532860643fc9ae17223187ce11d788189390005273a78b53302f9146e203304900427cbec9016ac7c37fdd0ac7ce0c8429c80004903ce166c6b8468a628a392963a74cce025472b5e22623b32d282789c09e08f48f794b744a1809c1a291f6b3e7585f3a8b8ea26400b2939721ba1930e0f0b85855ae453e663b887c5419f25ccea1027c560002b4b4584440c356249480b4a64c1cc8278068492b2985aa312b1005f82fc01635506ab572618021ffa7c7f01b23a20683d175375c64d4c80c9d0429b462c4c3200412cf44a7688386867ab119f31 (by decide) h (by decide +kernel)
  have h:=go 4881 0x24002e92a02ccc842d36c3ffcf979c17e58cc42544fe3bd07f3dcc9b14bb7875f3b864d5b5cf6a4868827360e50db86881d62258918e016a4213e62f272280523e4a442fcc891bf7a62885a3d4d853e500880cb0d309b1f58e3ef2d375b66759841a1a712dcc4dd58c7ebc747084f6f4a3a71462646c0c1208b9275a15e2d20667a523e70278027126f085ea119454c4a3ccc79bf45fd7f5e194101d2362e089cea1fc0e9700dbe501892000b0391966a8c40041565ceae51999803404f869fbaacb0e51c35284208f03407423c609c1d756b8e858149f040c2eb110b1d99631208f027810551f3820022ef8f75a98827c07f8380c983004396fd3d3d330a350fd039945e3f69bd1288c33093d54e4a72a4c7a3213005ad59779b7e6e140e8a11d1a42aa5d8c8233416fb4488f898174953d1fcda32090481766fadcc941004669ebc75f9a000097d654b52f2600bf81dbe14a19e905f8705b14961c0c023c13e0098c99201eed28b729d330b2664582a51236931b2e0bf2b4682024015ae7fc577a6e6002d3534fed4cd8397202d56e19293e (by decide) h (by decide +kernel)
  have h:=go 5009 0x40324db6a919310279ccca643fc660664d7e42485837c9d0f100448b7e31761731d470e15f4d5074a823c76c7a17a6713282017066c6ce0bf08022bae55334217ddaeac4881be253a1f260823c017935b6cac828e09f343404f1506f0e7c27c4c000827fc5f1e8d4d62aa7557722ce072989c814ca2827c818293beb8d9e095198d69014090743bcce98085950de20d9600df63e9f8312f54e8db2d299370d1f442d04d9b18dd96193c358a0a15569b3004f8a00c90a2505954e8bb3e6c401103185a9d991c016667c6e6f4d29d473f4aa111f437993866fcda64a07cb84ebee4e8805841901ad12e074242b0d34585475929a3a5e017790b0f048bad3b8ca3e64c00515cca263b35222ff42402656657ca9d3f5ce9912174c29d2d87cd400d23e32c07534947da979d18c9b52f32c821bd224a3809e3c1ea304f011e411267aea42004f1d1c34e5883a54022db3ea1b36cc1a93300779c312b0ce1d18146ed39a91fac646413dc894fd98074e027e0e7330a346922d2120014a016b1dc98befdb4b5d7884c5c13e2ec32c522dbb439ad9d41907b4ca2b1625cc42bec203242a52a3a3043cdcf82789d24b9218a91b2e (by decide) h (by decide +kernel)
  have h:=go 5137 0x10f44e05e441b14b6d89101e9752b100604a46ab2324c342ebc88921361fef5a5320f25c3c1769301b0f883debd48426563211e2132c99197324e0028f4a373307b350a303fc0109f6300982efc27cac013caa447c829e64512cea18f730fb9d5a268e5152ba62539ca08abd4a240c95244ca41dd6c271b3531931ca929000c7e5f65d3d3759232101c0300312277b50fce875e64fcf8128623a4ceb687992d45947413c14ff250f970b3681a23ae842c069d3026515729f74b88ce8e00a4c82460766a6473ad463892d0d7e3a85888c800bb56c6ac727204f56bc75c507238e518f060f269c74bed91f0704f01355b11840122db1e4d4c413c17e00384af499b23810414d1f34f8b664c449b9968e3252e40104f8629376ce2a300147144e0b7a64ebe7a2b806cea756751c2023025213e2e05f9d3a9e46e2ba468645ce1d04f133c74ecb986422ce18d233a054cd183604f1ccfa2b42d14f1146fa971ec427e04f08f99382b4a700a9254a8337ca73905f83fc53e4560ff1213f0310bc2fc0478ff750b8e080209e2cbfb76e4f005f8346bb8c62945422002612a814ddc6ec95012ac97d1d4ae3e9000c61f952b1e33466ba94895646445f7082d36 (by decide) h (by decide +kernel)
  have h:=go 5265 0x38970260025d227142fccc4017bd06401a999005a0dcbbd9980742b4d8e013c0108f0a3acf4dc3d43ab46000667e959971a1ac370b46541ee324a89930d419b1513254019300258e876a2fd0ca97e662f220478f6662d8cb1cda096c71f59c07d82c3b70b910a908f7462750817e4d6a225786243bc453965e29427c884128225062500cf07015113253f4004f9c4acbd1b3869e922c4758741eaed1a9503e6200c07b754e0fe64c06fc3083ceb4b0e1a58d45111d13ec602f5208e483aac890ec4d4e88eb88d8f013e666ed7e9cc030f1b4f5e4b98784f8a8dbf588af91c0042fc9443c8dc9dc7898e5808a70b768d14815d25169183a28e8358365c04fb0289a72921eca10d50da73412c591b0355119a9c76e2ea600c3a6c10300266409f188074e48b9df7af227208a4e1342253416df9186fa800c9cb1a5447d010fa5370e0084fc677a2d99e80144e517463a005c6c2fd94e0253d317173e73664b8eca94eb5fe77f98ca19027bfba62acb41be1de045ea4c0d372f6563caf6567ac97b4eac48c19e0e5ea3085f8f21211e40550cdb3847d55cb4fa953990873a69e642e043c864689000e0d5e3b5a453e2018802b89a4333dc93a20021b4378b330 (by decide) h (by decide +kernel)
  have h:=go 5393 0x3e2091c6d73ee340ec1bfa3088804410fb254b2c2c4541a56b4947500800827803b558d4f023e0e380013f272e5d1c9ebb19c8dc3c17ffbf4e409326e728993fcc61d6493136a650e980d93f4a4441ad5a11d202a410bc88cc010251e3997fcacac980010a8a8a79d9993089f7d5923ea66cbcab231df1e077cc8619d270578101ca8cfa1c08f33a24919492343a0278942771ca5813d69ab25460ae288d790827cc242ac6327b169b6354e5821d433399464f89f170e26ceb179005eb739b9b9816aa7a1db88e98009e00a7e0efc03d3f04580146f3c3717a7edcacd28d125d4d827a9063a744e83a84a4a509907041c13e413e70abab5b0cdcf8ebc6030e92b1111e6d73b1230e2410331815ee824efb93c3131c884ed8c98827c425cc44033c00e927ad0d4ece4cd4a31e1b873f0a8640347a8d19a6eb460d891f9b6558c54d8174246c9aa931f1e027958c3a4c464d9f82bd2dc1b27cd06521d3652b0589b857cefa54e94067802a5be5d2d4808a417623a6f636c5c4017ff67f48209b01c9a274cea2b1d220278d1306ace858e43f204365ae0d1b04f005f5b329c0f54c80209e04a7a7b53a (by decide) h (by decide +kernel)
  have h:=go 5521 0x3cc9f1585c2b47b019584633e6650450177832dff4823499513482fc4604f2268df40993500013f6b0dc5f767609f005b0d9688727804f32f8c094ad68e6427c850366ac3ca1901d58e9942e00c01319080727cc023c3800b87981ce5006a44d18da1d7d0a81e4c60084fad1c8e5cf5c88402790b1c00e5e2ec36a6420d8eb6b911199000258558d3fc4a11827901511b93b7da1119b837c6850f83d15110cf51244613b6f209f08a03f644bc847098617c6443ee0bf23893c64b146310b3e7c6a9e4cab0253851d5caf2408f980213e3531c277c96a61440ee5a400df3b4e748c1fe18f48b621c2a85108746427c23c9d36097cd817e241a2421013e0e7b08975a72ae0218049c2174b194c13e283980c00213ed92ba8354d9723500015debebcd447c7613879cd8de78d9b3dd46f92cca2b001639612f665eab5c1cbebfe9f350c1b2c257259426e886b9219647195aa328017bcfbdb3544843219b41b2a1327e1476b3ec1fe2d18a12a0c952820084fa09b563b93c179d9471da64b95364f568800a35fad1dd26cd0241209f0d179a52907573bdf53780464f8942d654e4204f204cc20a0e399734bccd19a847c0177f3823b53b (by decide) h (by decide +kernel)
  have h:=go 5649 0x575f753a448a13532180013e093250cd088014469d8dd099880242060cb6dcc2c49860c094e3a0164d2ac5f2104f1f0fc2c8c0460e983c0748e4429f2f4017169d72332033a2b4c1c8a3e3878c8f12f6c518979c0019eb5c1f51b9e1c2002d702abfb73b19b4c8a9bd98ca7d5e8e9a0e5d7836245f6268022bfae15ee51fa70600b667802f1f9c08b86d8f769f4645e5a874c48497006ae022b230c5c11b1578cde0bf414c18659d4863c565d2c92bb443e6009e1333213e0bf1d0df21f643c17e93a3208d2d21828bb879daf3832a33a09780008ffd0b020dd193a442fc3a8293c3a38902d23e71a7cbc15e65b1791ad8b4b4da580c0e4e3ebdb9629e302cd315e44002a53cd0cd4bc13cc19e5cba602d3e3004b7ad4293d340279f6044a31e0d9990b4a648013c70b8a57acfa44e8a60a5e9d1ce43e6867480ea95190df38fc2e16e2918f021191a18da6f425b5ce55e740cf0cab11a244d9d10031c4b18b52f02782fce6b5c326e0c612cac7c0278877f0525a64050408a9ecf452219c027daf1d0a42b178b3fa86642c07f81001011d0683c76758700afc8f8d92025c9294fa17c74322fa27591899930 (by decide) h (by decide +kernel)
  have h:=go 5777 0x620f3ced3e6f71d3d0dc78724e064e0767e481c2fc0310aa436b3a7a1854b16f424743536a2560b48809e0009f1f256b10434a304f902e4a41288c21001408ed1b6ecc809e19a5496209e3a19070ea4788bd66e9e863d09b98d58c8c057a087e4a1406af332ce3864c4f75c7c95cc9595833a74c1d0b4be2034a3aefdb4230427a253262504305047cb49d257ea87c3f3294db3436d18661347a34388c13d146d6ac417facaf4a20ecf3c9c88e6511f49c90cdc7ed384319322d4872907823e04487192a0162721052742666874421966423c7008f70acd15b8bcc88a1d1a7b05c95ae08d4a6eb03334253133510a755ee2074d5d5d59d04f132a64f0180a1eeca104f0478830c88ed27836e71110036b5784db53304a57a11c7631895556da1341e5f2ca4bf304a6e0ff223427c50481c341fa11a081813e71d8ea12a0533842d7605a338247ddd9190800461a8e0ccb467aee4e13e2a1e15d1a1d2a15f41b443150d0f83e49fce8dd319466800037df8afa18ecec32c211827901a193e67e7e7cef5a5abce8040d991a2228743129b0b8d69c1d65d7382b3a (by decide) h (by decide +kernel)
  have h:=go 5905 0xc0809f39e3f62e49921f5430016c5506223d38007e3e13e48b242766009227627c8003218938c63735a4c19a67c191df4843d290e707d9918ceb99d0c49052344030f79d68f907fe7cb578e1f48f432770f9d693804f1b033e4c755ce8799e1399391b40995920342a21722902e9c7876ff095393d085f900e68d4ea1e40048f351e665e0237e8c4bc4484dce476242bd09d535328a1c1ae24a40ff04f8fc36a65876d9f2f36325260e8e8a131b4303254412c08a9213d053e0c80db1f4cdbd939a0484a4752923239ccaea2d8b4004199bf9665a0f973a042650600be3c17f97a6873c322607ce97005f35163596366ccbf1b3869634317a5a750c9c1c6cd18d4280d368400d806371fc743124019190180acce1c2f240278015ad0cb45e9eba1e17e75e8421a0111a49c754a73618155a576ca1ea5b3ec4275097a3a52328c3fe191ee9c922a706f899243c8ce00b09efbcda9982fcd96946746b467c02f1bc913351668408611f33823c5065017dd391200047f2aef47110d04a187a578dbcf998002b63a035726411f3e10d9121231fd231b0ac327c182a6c19 (by decide) h (by decide +kernel)
  have h:=go 6033 0x9001779ff5edc9bb3d4c85f8ecd1a719e069d55acb364d0182b4d0874337675f6c9367a42a2e850f301e38099230d434f8c802fc85589026c602ba4585ee68ba53a2f7a6d288713e6604f082cda254828db98689909a934f5fea9232b3190bf3ce4d9a84b41c9c7409e0012b2b306f6998a5981521336c870197c74f9b264c145b4939070697db4ca38ac8b3c7424b58d45f59856cbea2a4e0ece95c524be1936000009fcecb12353c4abc3e8da6561a6ebc474286c42466158d17a1363ba7c1a720091684809e00a4002ea6a727a232c50e362053680d36320ec65058aaac235c242d4c540566a011cae746cc1fe6160017213e663346668dd5b9687de694eca798a8c710be653013e1586a43183945e48013c20eb1667c6c38f11185f8a02c657ad9674e9708da3926eef4e3c608f028013c1a09e51b5bdf9696a0002e9ed978cc9726d0e02c1c707d2426d8f02cc713f82c760b4ca19cf0ca02d710980a121c0896d08a7922d56781558fbe0f9a80bc6d4bfe212f1418a170007ff79062d9daa849d47d85fb3a64459304c005f4a595665a044884787c041e077c7ca06731d191a4ac8959ab1017a335 (by decide) h (by decide +kernel)
  have h:=go 6161 0xdd2329ae3615a686b5c4b5240240f09f30e2972ae73d5a54d494640302780013fb1def24a0a6813cb9a26cc51807fc802a7ea5b7b97220e024105492000ba8596bdab1a03814ddab42e766c5af73f4248c257ace8dbe80c84f91a66cd42c771b5e42908371e4ac9c00027c45919c9d9da6344c5869f3a584a84427aa353145000cac8a3727656b8d009e806a975e7cd0a19694af313c3a72600b1a6931b1e9b38a47c2709f161800b3305ea0e5e4e704f84487272d02b7d4ee6925ca33c00b14929148321a8fce6d3af2a4e641c200133e3836165a10643439d46926b6bf430c78022be67269c3bd481840d8a8182f06c74dca42d6b89b8c9ba518cb51c275a8626d14802bba0fbc4fcd009e02ae72b516b4282c7166427c405484eca2610d4ac1fd19b827dfa97464c0027c9f2649c1ca959d1e3694191804f83fc00ba2642977e966301b08f09f80209ff04c971bb3013c62e1ca4a4155321ac225218f61bcd1ae126864100cf2a9c0e93009f061cdb08b5ecf9d160802a8468f6ccfb853c5241fe58d3421536ec3ac244cf9800045e44c8b92f72cdeeb579f0119c813c0173bf1119c9e1965c88d1f108cd43f0a8404f13800b07e2e4c3b33 (by decide) h (by decide +kernel)
  have h:=go 6289 0x530644360af1e731d255854db0478981a7a30564267005e5931f5dcb1f00983ad85e64b46469b603e1b2e6dd3e9402c64bbd9368e66092302b03841faa09c9cfb039384f86fc8f47f7e753813c5a04dcea02226d8cc00144f8d9b678f8d90d8d00da0103b04f8e0642edd379d04f23b271de352144366600033d416b306a70501088660f29417e048c21b5e4e11813c9da01f2709f6183b2909f1a837cff2ccec4b50c71469c98d0d732d4776dd7013c005416e6cbbb3e027809f0531546680703a11e41fe3552b769580123c111cb94c04780480003495e08c9790099d4252308ef3e13e24509413e1c270042ca711a73e3265c9e255842e0085e3da2cd1d0c95f5688081971b070bc686cf073a3322199322e8a01f148f000bea525b2f714e40278606143ba844faa7cc0ce4d07b2b25f3212346330166379b284de4a35436c9068bb625254036684375a5213e527612a10212047930688cd485f101d1e2a3ea1068103cda51e209f3e2b43b7884e9cc78fb8038c978beccb004d351fcb7454b39c01670364a0df9e85f8c7132449d6b2350ea233146753f7d464a85c025a9c53249ce0de4139ec490105614b5226 (by decide) h (by decide +kernel)
  have h:=go 6417 0x5899574f252c1662e11e200820216e93256077e592b125389f97c76214b6109f0f4952733027b547a8d1481539d43413e124892ab43609d0c021a4518f83fce404f81436fd3ac17e038e427c17e3e7b4217e311370593b04661050704033c4961923204032b1d182df034e5d8146661bf0278830c971a2eb3a343864d5209e29000d973ebf6dd9a900d40519025926c63cc8658a568472f1b41f68f97187a6c4c60564567404f001a25801cecec424711e192603f76dad319ecab3c40175c038766a02c468e4155e13a05674ccc86654d807413c6600fb29833c4eca629a544ea01269f85b38264c542e3617e04f6a02ea94a1df00092e7e4199c907f80271f2d2b33b0c8c13ce9084e6e363406000cf7dcf109a9f14cb4dbf9cd961db423603c48003c19e00a7821056af778fa7b2f8c92fd3654c0114898d9997200240bd7b79e9a0364c80009e8406691ba60b066c3fd376acec50411ec321929391f5d0f8e0f686279f1592e002752401814a72271f38e62110e900cca173b4990098c4e702f4d1840cadd4a2d30232344651d11a70a8094bc0c9d847c120b89027e60c0569dac04f8013 (by decide) h (by decide +kernel)
  have h:=go 6545 0x7cd9904f005e56594c72a2402784c09e4000d78de6a351414e302791fb5089723e7ecf25a34763209e0ece2411f004d2b8d924d0d40c7abd52d54507ce0e4ef99283d23e6a41e4e87f0cf88cc049c0211e04e8a61790813c09e08f143985ad4ac4da64674fd228b9657d6991021eca11f027879d472bcb804f98160c12a977311f0bf047928994294a13e2a3187f0d31243e42eea2f3a33039284d21c288686bb030171dda0ba2266c27c4c384587489112fd3a034001c945b6058a2625e23300c4992c800f523358f9bbd1ec582620e014b95b9796b4027cf573689c4003617e264aa4bd9109801118c3dc3827272f943e15e2b45cecec339b43a105a4d8d23f7cc809e2707f90b2127280278029f81c93341f3296704f84523a5010279d70264ac003c8f46a354b91b4270799401426d6399a090355153900604ca0605e2acd5d6f6850e2254063e09e098d14a3621e100507923d3530230a109c201b0a9217c079894e81a1d0251e2290d80b41d198813c6e553e4c08088937403a525c5198023c0804fcc9148461600c7c99d8813e330240db8027f5cd94dd192891c2904f158494cb84fe4549a027a468ca669933 (by decide) h (by decide +kernel)
  have h:=go 6673 0x5f8ad40658969349bd4f2c864c400b16cc2ddaa3227f1aa307813ed9ec4d6a16993e5b427423c0364aad40009e1a6ceda39938165eb4f70a947bab4fa48003fe52884a3fc3a3209f00092fb14cc3908a3ab4a3e4981b0cf31301570c8827c54bc7029d8b78c99027c015791b8acc998ca6013c271246525ca0032224232587ec9b66c8e426083a1b4267c466021e3209e13b452a3d081cd2966987cc9c7b1360e1109f1bba2068d874e0cf058d2200109f62edb311e9e93023a50c0d4ec3705f833cc10afc210edde3e5ce09f6dd0a4e331b1048fdb21ec4b53b86589b0d0979203fcbe8e1f2f08746502e8dd59a9a4164a07603e0671d47200a39c71faecc8c012169cd083812f87d387cbd32c25a423ec23b66a1d6814ea118019da5b8f6ecc7417e21ac52b8ac101111c4c875c6a47f07ea6c6cc99345a5084f82fc01c1a37c08dce248cd43a4d5b25a4a8648e8012a1e66817494d0ef9a0a654acb8993ac8d3a4a11f354a742529f59feaa9212667527d18380091160bc8ccf9f46661684c04e0a665ea02a253a210030ad6d1b5343bccea8dec148cd827c11e6047b8cd63b729ae243fc6943658180920bf212191180c9c913fd9480b192f (by decide) h (by decide +kernel)
  have h:=go 6801 0x52c2a361f240e7c21b3e392a73869f19041b50cb04fce5b5e748cc8ea1904f8e6c5f1896a57850a00315ab37027827c2a89dd1276609f205c0673ad992204781ba6d2923351a082fda3750a53d8c9e180f19360d0961827de163139603044c586250f955c75c7c3aa5496bccc972a9c9f70678a48464007480c63ea8a47071f36000c490254d9f9a800704fa9a53a128001ec78550dcc58d300a4ec5ba73614d22127fe42a093686401652306c33d35200936d1d2ccb88265a60624a400165c8e96a601a33ce5e88c802e2ddca0f7a6a08f3802c3d2b5639414c2206468c8666844ff50999ff6ea75e3b23842328c1f37ff2ffff909cec2846423c02e1250f0860a2f50dcf499426323e861bf004f01f7ab5bd132983982c0b8e4291e2709c42d3e11a53806798140c7a7427c465e4152f6b791c86a751c6033609e0011fcd9a9633561a3fa1607868f7337cf3eead1d421411ebcc6b68422f407461909f067802796d0249eae9047930c0607081ddd10a074c8ec64880c9592ba6c212dd8a8f9e100536b6ad76fcd470895067465217e43137274ac20306511716e19af90ca69a822333376ca211c (by decide) h (by decide +kernel)
  have h:=go 6929 0x14f2d1d2171f1ed294540011f182e50666ff4956126a127313800b1fc0c960c33c01fe625809ca8570cdb04f8a043e2e2af8d04f37153291cc8013f72d4d77cda35365e75005b84f0ae768eb2a1b0fdab548a08da32482419e4226461ccaa48c1c85ca559787a53a33052c64b150f8e9e98420917081890095a11e06a675c011d6a422b9480c0174b53100e53c110a6808f0805d628f8e03a91423433ac4525fc884cd2e6d715ce1084e726008efaa37243df15c90700543493e1de9b182ce7c0a78a4df6109c70c010bf0a6a9e11e87f93066734607a146e24f0a6f46c60c14186470c64c00b6ebef4353e5de1e2901be7cc81fe60f8e8a199361bf0ca50c711f3417de518239aecc4e8956cf56b5870c9b9005d88828b580b3b480217e66a3ac0ee3a2aa38cb005f9ab7d98e0a6027c20e2468a557bfa5fc38435706510cb10f832973052891118f8a9b1b4c3dc8464e471569e9005a106a32ed24e4192ead568bc366a2a732e009269958d7996a00ede46ac7c05f8b8af4a522cd489d823c27464fd1f4369813c52eeee7dfc33a39464fc6565cd46426343200d03a21f659d1b2f42efa8b7dc0c98a04cf8ac23ce3264f4023e98e64252600a082d2db531 (by decide) h (by decide +kernel)
  exact h

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
lemma rows_65_1 (hv : Odd v) (h : 2711 ≤ v)
    (hk : 0 < k) (hs : 0 < s) (hf : A*B+1 = 18446744073709551616*v)
    (hb : 2*(k*v^2) < B) (hr : k*v^2*A = s*B^2+1) :
    6935 ≤ v := by
  have go := fun i w ho hi =>
    row_interval 18446744073709551616 i w 6 32 hv ho hi hk hs hf hb hr
  have h:=go 2711 0x44f32172ab95e6840053f4b99c3b3508181fe23c5c4a5215ddd296ce3e13e3d027802614ac0d63f40d12c8143424d8479ce69f380cc16b2c9b47d9b294b8550d4354e5e41f0d7ad31397170f0750b99894d48b00c8b8bdf07e9413a5c4231347fca9d31203e9dfab245061900cf12b9841f67444998200b8c3ae54766443383cebc6a710fe52626cc132db2892535302975181092283b231f4f0691c0ab210c96e19d38478a0268bd18db9cda4a0e013ce1ce4e871f1b6c524c92c01d491a373ae662e7e64d411e05eab3625a653443638080252b2d992d1df2150aa90a81dcdce0c490813c3058f911f3f291f39001d367beb73437c4e4f2d972534243de4f8e806246d0e18154459d6400e95b5af8a558d44a1375f75672d206a98b95a84fa171c9003874bb243b331cf5f0578466ab5762bdc506009657768b73147e9c959ac606ad3c38a49188f94186c3c76b20015909c5926257024454e7c442e1d0bf050001944fa3b338dd152903609b04f110cb2e528e05fa28d7f680a1370279027878d881f463a185f5e358a29 (by decide) h (by decide +kernel)
  have h:=go 2839 0x58de4938e96226c538c882428423c9c1dcaa151ad4d8c75a858c813cf581d2234da7a0b1240bf7eba7296b69852a2b5e4c95558fa2f032fe2ad29b03d59e823c5750456543561b516b846600b932881139cb0fdb829800209fd9b5bf5b9d13004b6571cb546c3fd4352925c851b000bbaa200b72f60af1942ecc29c79388e9e0579e6ac7ce00a076ac914fa4fb238695947c09f0720b9f9371fa6074bd49cad5a426ce0b323a386003591d0b5d990919e92839cd19a13813c2c09194223e2556c5ed4c7e9a6cd90dc1d608306cc092ecaa11e50eb46b41f3ce9aad8068ca9312303732c9900217f7f1a17b54c257f689e0b4c9887874a2b04f160880cb0c138e19170678cdca8d14a441994fd232163722dce7c6831afa3e3aaee320b1c4b50a43c71ba9c94d03ca3394c1ee250e813d3c44740278b8f9b2b2e0e24048849501623d0a14a49b0ff1c840c09866c5a40002bdad67cdcbc23c1aa12e08f0f1497acd5b6387437387004742a41ad04f900459f4122e51988254135fbba946c81f46684232802608f220bb4500608f302e5d294068dc7a2c98e9c2d (by decide) h (by decide +kernel)
  have h:=go 2967 0x300e6423f884538c991d5a6cdc11ba7f327c0bf0af84e58a30dc3c7e23421e7cc006fab5be1495aca4c80c03f864011f052640111a2809e6233623296f6089503e606879fd903219103e6d02798a40cd99187a664c03dc6490207c3295428a04f292121251df661e647b168a8bb40bc7113d5a7c703be11c8a8cbcc3ed934f0fa64d013c1a013c84d000076474b32e303ab897e319f46e11e9d9809c3f4c9d0f585152044212e1b2152953653f211b00640055be167e4c539212cc4f6f2d29fea3444042448005c5561fa3946a0026d7b0f67260a94b7a71d0278307d0878d3e76444e7d715ae94cdf1a36b1c41273204535251c27d232ecc65426649341d06c83df46321005bf57799b99027900ada9b12f306dd02909f16837c1899909f18163c4758756161eb391939034c8b55da8cc417e08f35ba195a5328a3a61dab3d40e992848bd611f27033bb94e65f1d341bb728c1c009e008479b1fd8b6e8e13e608b424809f4270da07cd85f90c04f813ce1976d29d84f834fce8bd39d3b26080013d378c76c134047af6e112f2c06e9d5ad44666ff44536317a539 (by decide) h (by decide +kernel)
  have h:=go 3095 0xdae3d4ad221802e8430a3c3d3871cd1918073ee557f4142538027908823ce0c64231bddae2c488641245e343500c6266dcfc0de71a46420028778d25a97106f0d18e00ff5a3992333f7f929205ad858b413c56262c3013ffabf92dca3023c0ec1d44c65a019d24f151019e42c4095d3638082d41a62482aace8750d8583aa320b117a531306fa39044af3009f3313106b492a6d08056cc8a3c3aa43d8f52099830863747cbc9093449a7080806213cdb214994870949523c65b744fcf3a74cc183c4006f8ed6c7f8499847c82eac8ca530daf285e4a002e0a33d2dcbc6aa19060272cd4fede366240177d0e45b318207d1c14f191621803e6c7811669d1a2af184ea66484c8827df5e662c0c872605188f1db1b325630100bf027c1cfcb8afa87a98c016a5debdb486705ed1b430413e420d3b17a8dc11ef9f1b3f04f804f05f8a8b8485a93f062b547a04f4fdb2d5953802903d68b32f03643e63c365671db191933e543fce2405f8716c074a86738f8b48011e44f97217ab9b642 (by decide) h (by decide +kernel)
  have h:=go 3223 0x6602c09e06f350912674f0c94d4c85f9c5a04f02080b46057e579a55da103fda7d7a86d183d3b9f04f34100943fc940df027813c5004f002981fa56a7054e329b5910970421e1e4324c002c9c2108cc315091cd0049d86d1b4008908b5e354a74d801c59d1a00d540947813c5d123e4a8644001df44a11c0dd1cc016381b2607617e4204f9e8f0781fe1ac8c9d16e253e6778da458463022b698a70e74dc13e6dcfc42c5a46adb5a5ec5017ecf21b6c7707cecc09e60b1e027904f8e6f972f3c5811944237468c8235062d4428112ee630c19d3508f934d9f241c1fe09f1021171496830d58076691893874c138b805611e0844e9f81619309484e35bfe62422a80cb89210d382ffad2432006a4fe336666fce67d83c1f2d446b2458e833cba9346c4b4303811024d85f9c5c4e19b36279097100c0bf18f44657972349b00413d5ce5df6a940ff31eb61d29119fa10ff583a919e80021be3571474767c4305033cc7a2258b40e9e3968f04f10089624292ac9f331ee1915a528d02bd0a29082104424404f0044788b0b588ee7d3c23e00b259ab66a7204f54d8dbb12d202bd28ad0850d9c8400aa35229a98049581d1b (by decide) h (by decide +kernel)
  have h:=go 3351 0xdf276ba4b4ac06784009794a56b06cc06fa723006df426a070508fc6777c5654e0084f9152cc3109f453b4a9280ce5928c4880039ccc8c9b453630e0c673005fe6f60da82791842400213599909a2a19c58d4f8e1800b420047f382745f1523464a1d31028a414f56ac851c838c4231b25e28646836b1d40087bca859a19020159688a92305f802cb3bb0b33830abee9478005cf686bdb93241f70d4e3eaa44055322458712e009cad69728bc6c60747b13684ba9b2e7331b3f41264b87834fb0d900d90f83c4380d08f2556a12404a61d182c5ce4fb0d125028328e0bf06890b0834a026e90d68da3bfd14260aaf9d56b2ebcd9b02fc16a9944c10056e7906333126b62e2b3fa4c9a813ca468c9210a00a95c034b42060c0e7641b30b511ac6874b3342588caf11d54b2361c44f030023a2ccb577094c34a11776938e8396857624440027cd5801b9908ced0967894051a92501932e27599151f585a66496ee02d809242700b549087f89c2cf895611e45a000825f17efa09b0b551f434e0d471f440009f04fa63604a09e45 (by decide) h (by decide +kernel)
  have h:=go 3479 0x4f166ff13953e38a8c37c6f408590410485a90bf5cd6d1a1810140ff204f0f013cbcf9252777773eb3ab5098986488016a13cfc6a8461124286ce153992b2228937303613e817b29eb84c9d1964c83d61d62f02871c9cd84c9884d6125ad232204122682fc314e974464604621b32249ce1463e67627d0d04ac8fb31014b9e25a744898b4f4981071e46b9766a2d80e8bd90ca317556e49431e6d1a804f619cd920c0c63280e8d1802e853f47b5535328c6a4acd528251f0ea13cdc9909f1e8088191404fde2e9eece2aa08b51f4c3cc0848b140f1d2482870d72c544d59784824802cbd7f8b32e02780033d8fb41a07a8e0801bd56248600bfa567d076687762224b1253027b92f0818866cfd3213e5bda7cdc33cc02a04f305fa32e1f3572ac03236562ba1782325800219ee21ce85b9d00c03e35a440053df196182123e0b472e6d8d839105508f9047927890942468c93b00656641ba664a3859a0650d1c891e6c23c11e373193005813c0220594f478b58f992b5ea8cdd66cb480027c24f8bfb73a (by decide) h (by decide +kernel)
  have h:=go 3607 0x1cebf10a4842fc711d7ad0b1c9ea844843a5a1aa0a3b66c64bc11608d9d4e7a34e284846c0250232d2a42327b4758c0596b035b14ba122109f2006451206579406039b170c84d8c934e8a4d821c0fa0bf00427c48416177ac21fbef9579102fcaec43a4c2e07f6ada32227390ce86427c46673b2370f1841eead2c8c4a6cef287c27cf821d391310bca6590c9885055aec8a2721d054236801cc9e145b741b044a527710b63e6c3c9d9f34f3258261f8948f01ee74ab2cb326440148190a599702fc57911f001732ff7deddc1c3a8e42dbb3ec11254eb45ae09417e11f534992e188a3fea237dce64f82ebda94700234120a542161c00e5d0af893a5e405a0a51d002fe9110c35a2413c66041199300431a6329761a027df3e9d4fbd3674731d2815ee29194c092108809ee7460385a81f1e113f62906b0d29a94922518e1339646ab42704f1703e8428078ba1611f531b74e86f51a12b5612dfb13d2db1971d13ba9340602888103031747e861d82ca6cf70c87f8d4a3ac4a750fbe84e01c8fff5e428282a28023cd82225290802cd9d755726606bb8271d (by decide) h (by decide +kernel)
  have h:=go 3735 0x13d43e002aa94d06df5a1809f4262081158effc9be29d330b24a1bee1e0e9e149ccb2340d96009488a208f50499000301fc0532540cfc6c25671299027ae5a3ae2707847409f04fa1d8954a69678c82c0051658654aba74b9390d968c81cf82650da0ff0279b3669f3738e53612f2403424d836c4f98936038b5e1165cc4e8eb99331099126808c00b8eac847394b202164523e1a830c8d198e664bf26284d4b41689f3c8c9782fccc2c0043fd83347f1cb8fc238d1b1a09f06798112d4bba77829e60c811f29832600a704f0bc8c8bc650bb3823abd12a2209e6db42494456708f860580b380f8cc265a3200a9b8d39b5356729eff293ff542764005e4ea7332d04f9c2608f71367589c09e1ef576af2e1d28d84f801afe57576e9e0d282168f097ae4ae9a9ce9d1e1e0868d0b5a8cc409eb0da02bc13c729d96cab0815909b0e20d4a6a0365c6c08f92b1102bb97e58921005eb3286f6a64b879f0844638bd888a8597353a02790096c21548990d99813c1fe0583a3334d1e6458c850e323a3668554840600aadcf82b1051d26025004f99aa14a589ba10981d4264a42fc212 (by decide) h (by decide +kernel)
  have h:=go 3863 0x30d098a909514923ec4b400494882666e2a1468a608f004111597013c88102db9ed2e504e2aec4a624a0050aada14a37b097b8f87c9425028110af3a2604f0a9987a2a71f191008c13dd9c64e9359f46c6c71d320697363c464a887389f1a3915857e317d20427e16fa68c6d3a370947009e00bef212ace3b6a8d42a2e02c8fc8f90509f847cb27085142023c24f4a0ed3a4d9528641b6e93254b3ee7d96a23a606405059d4e993c64b5e1a8fab47cea7c99427e30da28e152866a76542c19b14668661c620bc2fc601a3610894474bd2ce8ea31e142a14fa5a64b817e0ede1f26547b29423c4e700335bdf03308fb4290958034ac1112bb3a11e086c969d04e08c138d823c8aaa84e963a74dbdfd2838359b508d68345131a842b3320c8a827c90a1802ff265e76a64fac32e6e65804648d0c42f8e8c3a20bf091c01510d000bfdb92b3dc14520082785c57f999cbfd784bd82a84c550acf8279038d75a8252f3223e21173aad38278a80ff390e894d5df4a8202e4cb0d30c1c6463c64104809009e35632469478275e1b29 (by decide) h (by decide +kernel)
  have h:=go 3991 0x8030eb86c0bd27ad023dcab63e40376858266cb8e40088d92b9932076c3e13e1beb054a0b3809970478a41e8b1187f82a29ae1b8d83256545c7c2fce929467823dcb231d02783e30caf45290a0827c89e6598415cd8a230f39f07c3c4a13e1041e9a24b65e4c998163836ac84019ad08d9f00c8c064fa2461b64760b04e434a4e843c09f0f102013ce661b000c9f68a19b988001a45c11cdd9a140a50d59009139f708aa3e5e74c4c9433791d0bf1d284800ea81d067217e47141d4846824e4fa848384b82fcc11a1713a23ece941c6284067b1f62f0e97063f262f624c46027c43807ed437939d631090c1e99af29c1e061549d13824cb1573a3a09f63e73e484a454e32e48527b2a8c48c544d833cd7d3ea4f0841710ead2600009e36c337666e600bdb65f8e3935044e740df76ff4d5e86379e2360084fb0dcfb36ea80bf013e36f33969d0f6348419c9f6e8c328c71281150d19538e97be74ad312204f0042fc88413bb7a94034ce847a4a874a781cea845aa85884dc11e04f7e7456b5c7a09ea1f9e11b0bc4f2a02af4f9b60a9bffe32c8013f31add1ed8a74ec05eb3e324c952754a4840128017350c135 (by decide) h (by decide +kernel)
  have h:=go 4119 0x9f3a1b2124e8e9d9bc733b81c365c0e6abf2f2139004a560b566663eb9b3fd2a22919a589aa91824388af2b1f233b304781412feb517d0b8d9a823e2cb784a38c5005867bc1d99799f39fb62cea5d193f0a7bcd3b98b919abad4de4a3c47c46413c4840104f7e93a3ade9f180268b1655a9800300609f083891b98bc13f67421427cc005f92c05fc2b3204f801e353c1ed58f8802419657332e260bf0a89726c27ce75d5a74e8c08f02000af005bb7ed90441452785322e73b3661f08f1738414e2476b1e9d49c6e410cb94c2823617eaea326ab743209e3450be62211a4a93a3474f5cf2b1253899510b32aa8231400088d83b936ad34664d20d2cae0d9a9827c02c00013ca519af6a701e5c3acc825321d307c798fe6427c954e253a00109f1573b81a809e480479018278ab006a6f52804f94a6874a0136adadb03cb0e9c65802b4c9ef19a18778f4ae1f1cd67427c9e266c3c1221f4636481fcc903c36611b0b99c08f95242c00b2c63f66727c23666c5c4efbd4e3a1c7329813c015cdb2e457ab005600e8386b51829cc3254a7028b75ab73d38ea93d05cbfe563e002d95b4ab6eccc0039005ff29ece3b33 (by decide) h (by decide +kernel)
  have h:=go 4247 0xa07015e4217eb947cabab01b0fc09e048988c33c6a0ff49d6895c58684447c4283a601204f0b35d5b4a110884c409e00a7eca3866088369a662c3219e0085fa5e93276eb80604cb86c8021ff7ff2ff5bd3e4304b9365c25ab3b1d0bf22133e275071e74c40ff840827c22601c0c781279599409e24001475827c4e00f9bba43213e332886bd4c1310741a04f8103222a24ccb90274da098987ad490027cda17d3adb993b04f8c14ca244558d847a23cf4a7629966c1907c475647074b8d18e7463a0df2428001ccf10faa8a9b2e38952f13646600a044a260e4cc862ceefe4d959ce708013c82546d141920b715f3e1f1a1c11f8471ecb5b259989fc457ceb9d32000eef49b670fe129759c6d2c13e00bc2a7b8d99db011e00827bf76534dc14f443427c148365ee661090858b4ac46fd0b8e4609f29239d2979dce65c346f0d389e7e46cccc0109fe50a9bf7c928ac0638a50cf15023d051d53e91474f433c012aaad48b366328dac57b3169a82b0c82793de0a7794c7d459318f847aae66ce0ebc56423ac8d59b27456e31315dfc4e3e000b1adf861a99248a09d1b (by decide) h (by decide +kernel)
  have h:=go 4375 0xd32e2df95199004851470d05d94cab55b9b420ff06813c2f302545446df10a47ccc8f20a2d8204e9d922888c65110a858bfd08e3613ab2159af5c179c82fdc582463244f9e0bc4754827a8775274308f808b27c280279cbcffb4a5e179a06ad3acc9902093a0c80740c7723476914755d52753553a8604f0d63c950bc08cfc27c056344e09bd468264ebc928f1003b923ee332f05623609e240279a9984a12fd467e36c1b409ea817129f005df1525354748cd0acbf53aaeb094d0ce831d070248a75773752536227607cbe26f25cca0873aa3bf4abbe86cf43558230717dcea510f94e81d1bd6cd98187090c0ff89f26abbb4b25e611ad32306bce9408a7d14ea2ae1291020a5ffa96a7e04f2ee73f2b2d009e12a51f283382817e4b23b7625a672b017eb49c810017e69eb428b013e04f0e242c1e82e9a6a3ad852678a4e1f88cd5c0d1d173a5baf366854132b2009d536171365668b9b5daf3a566802a7a423842b202ec409c813c1ae1ed764e8868aab01b03dd895a6895e2bed264861e9b09f11013c09e5675bab0bf3241c00379176572641727e4ee80107cdc8008b04612cdc6a43ad99446931f7c1f08f44129a1adb93a07664b4dd13607f826 (by decide) h (by decide +kernel)
  have h:=go 4503 0x19644f8388009e48cdd293986c3c8c6803a64bd3952b6474d9917e1cd29cb59b330670369646538c9c860e36ae104e3e156309a9216527a65421c2134001607b2d24523426e324685d94281d22374e8c85497aa4f52a5c412e008c51c6cccec97268cada1ffd4a7a4e0913a5947576658c835063b4e4284de7c00b8930571769073312e6a5e01236781564c4c84fd3bc624a08f310cf4e268a84fccec99d1a23f227d690a0084f82a5ddbb90eb9b4f200827f871d2599c900592245830410e4c4348f8daec99c06625334327c41674d8d02894277300b8d9c06f9a01c0aee771f3f31c0c94edacd9e9c802fc015eb56740ed04e60a34a112b8f2407f92eb792f2c3102073a4f9eb0ce88411d201a4a1fe9b2c6321a88255a311bca74074b1a29e1a3178da67864eb1a8ac1da31b20bf0886fc33ce14e54d81d9283828c01b6206864cc1e352cb48000027f59e2a8cf43e00af48531a1fe34706aa10cf0c56013c27e62101a951dc607427c761ce1e8d0346cbc823c2253161813f23c9dc66889d63284380bf30046c84475768043f00017efa4ccdd00108f6193b2333a (by decide) h (by decide +kernel)
  have h:=go 4631 0x107823c38bd53213e21356e129f5d9b300f4f42543e0c06015adb213ab3d375496db16283865e0a320208f3c42d19498a6a68e108ca33322242452468f274217e09f19027890983994c048f88c01f0d84f88497047b5b69f64c5c9af32e722105006540f6281ddb09407073526e5f11b404789c213ac7c703f264fc8ea3be167d1082e410a1e204f088c6c9d5ba46598d423cc2291e37c17a94424cb8c017a7e0d0db99813c010bc09416e74ee69b04f38f5ba93d211b3e6cb4fb88cda0800b9b86308d4c55be650b90055c0509356743284ea5cc7d87286ccdce0a3039f11c398d98839a74262582946747874e86789cfa95a806b9b6a4bc8c2181d11f0683a109f2384429f487411e04f0d80233908e017e3a7e50a12f0eee29505f9968f3c20cf0886bcce8340ce31b389cc97013c0173d8f7c23d3f39576e84e4698b665043969719d45aa7e6107cd4380299c1cf9b9362042281c231c1a255c5e640a4c809e0403712cdb0faf538e827a4293a740a874e80f0e01e43ab7684c58491d6c061b2e00479641508940d9e86002a8c4f896e1c1995351f1f (by decide) h (by decide +kernel)
  have h:=go 4759 0x2fdf9d1de4f9b373054da436053894a87c82fd03c8b2d2e09f90899cbc6d0285519a0e993286407f805321b88d1bf13929ecd8c101f268643270dab485f88ce011e0402f8b42a0df2b65d18ef8cc8031d053c4a6375d6ab2107f9088047c0166477aa1ca03d7ccd77196e1e1bb2732a418726dc13e2911f9ae4fc42f466117d6946d41e4fb0d8417ee361b27047939648c9811b66d38f93f8632f112011467ce9e3a5cf7c87d7226dc6041139a1a009b312c3500593a90af6e9083be42ec4250b013e7d71b090c09e000753e8967682e00bb1869161d9b000617e77aaa50bc54370286d33a3b83698c48109178c8c3864b009e32e769d8b060f6001b81a6ea2f21a5978636c5e44601c20646a23f6691dfed1b400956762dc6ca805bd322080ec6aceb019193201298c2c488f881da1a9b2f0327a0492445d01619e1a12f59d1838905aaa7c98801bc7a634bc82c7a0d07a6ac7ce90bb94bd8a052a1a11a634a88068cff64850f82bc1cb29329bba90c509941 (by decide) h (by decide +kernel)
  have h:=go 4887 0x329cccc3162808f842646052a91f352f4dcc000eee8beb8bd3a212b1b71e30d98813cc7e730a590490a210026c00b9598b4a5da4042e336875dc8a614f231cce7c664ca986fc0013e3691264e5142fc302a09e405bcf90a8d9d013c6fb546a9c367404f08853ec502c6a00871db073a0a1056178adc8273591904f31a90684f89eec865cc3a1782fdf040849413c37d5094a044e1a5515dd10c4f005f8015cab6a337082001b52a075b9715bac39590196a41f43c09f30e61d1d20da3113e52660278a2f28c9c1ba83e0d8758c87f91210219df5d08e1cc14460e65c38900ff2b440209f1f7f084ac936d58748084e770ac12fe4a72257ba9d448c972095252813e2b07f90bd992449da3ed94064b811e0a7da32606a5cf8c83459e9d61a5407b800ad88c2bc640c5b854999c20aa0e90124d0741b0016acb8a3676ac65089c23e163001558e95ceecd8005254271b32e2d2b2a367501b342c1d07d4ae6213424d18fc6246f00d5abb9e9b0cc4dc325c5c6428d009e4ed4364a96af74d8a25353ed1f6e7210c8914c2741e21c16d127191921 (by decide) h (by decide +kernel)
  have h:=go 5015 0xe0bf7b75825e6040175413916ba163688037c5b42656581891b0bf282e7559f397dd949b1e5470888d84f829184ceda7201fc9216d29b02f327e4929b58c33627264fc09e9816a32623141962f2420e0968f44cc988410cb1444d85f8e41b5f518d85716f5a827c5c08f0310c849c219d905320b446c7a001bdfc36c0f4ccfe4c002b78ad6b3e1293447a3db05527ee64fcbadc908d8445c5251a71b3334e8991864f19611f129c0e4f76c4275105c0df04faf7ad0a2803399118580813c20d221fb6e95ab8b04a6e4a7f1d61d027815968c98fa79d843c262487a2323e09f4e1b3e0ce4f9bd194d0014cd21c8ccb827d9063aa4a1bc26413c0108fa1340e33563800ad99fc4350d88023d7ec19728d012ca7460c09ee063247864e017e00beb714c353a332497f36c1c664e8af50fd494d9584693a3e8782933244f063e3e03df3600413c71b58ccd94c8b78cea1e000fc950c6725edbd32cee65b72a70dc64852d5a71d35091627e0084fefbfebf6ea674ed1211d5becd80113f933adf0729e1ac1b43029b64abc21320c51a043e6cc9ab91d721e2f683f0044986f88da16992a3058d7868c5a36c1804f97904aeed842c09e37 (by decide) h (by decide +kernel)
  have h:=go 5143 0x2e63211e71311cf3a987443589183abc63283fc2b01d390da99486890e13a09e26267274184751904f08f8b8005eebfe683bf36232ba16079003661670665a5dc4e83013e5f1ce9c92e109f000073d446e333307f827c3648c450c891023c005150b335b9e013c37f35f5e1825f0a6af6e44d49c1016ec4e10100413cce3d686ecf4c260e0e71d9b6207a3c60076f27ce6e7e0bf6fe811b466193d066cd8efab0a109c9a612f918920e5fcd2b0852aa213e4547519965c6d86e31085f8f4c88a00a5194a18e500c5d34709636178011ea2daa6ec0e65040278121d710c5b9c23666608aa1087f98bc89fd917364a09f0057352af7189288608f0022c3e98667800283217e25338c5f3a3e24d9b433464ac823c8cb364a8063203bbd186084a327876742d0818e437a64624a09f0042ff6b70a0b824a7166d994a7423264d626230e4a32d29a275e80c94a0c4d98dd2d4a642f9503948118b4e9945047900423d4fa8325ca4be546c3f28e96343974a083fb4b13b6899908f1090609f3cf104a64d6e9b40332c5891d1b73a1e506261c9284007c590b0401811caaf08f06008f25ab1d (by decide) h (by decide +kernel)
  have h:=go 5271 0x1800b7313a867372651483366c13c09e0af1f80cf62bcd9211288db0e070415fdca9463d3a640ff003bb5ad2d5cfba9468c0a1c4580211ee3d661356aa1b5d0678624c4023c7600df3754099d2a9149281e52c4a3c1980223ffb32083541081883a81b1a06b13e8681fe65f0e91827c9131b949613663a0c070a8e8fb877cacca016de0db81ea3a64a20837589119af1f0640bb80c8d85f800e3244772221e1d384ed194a244abcda068bd45029891ae67742b2107e098a01005c7a0f7f57a6c5df7ccd79efbe4e781811a8217a1bb0dd00413d1f7047dbf3e1c09f2561c53666ded54f8c5e108c4ecc7fd9d4f2e4e84e03ca3494465e4a6a641070312d5474e02782fc740df0015b85e1f908a88403199bb78acdec6cd46d46f29782023361bc44ea44d468cd82da644326cb0eee99962d2965500413c7d283cb7a9e991344c214658400413c268c08ccec8a122228aea33e74c9710e45dea4841fe006cc67062ecf1a16425e0d1b08f577194e295de128e93004a871fe30f4e521ab1388d651bd34752013c010dcaf95aa19f83fc8409a484b447c00484f102b53a29481b18 (by decide) h (by decide +kernel)
  have h:=go 5399 0x19d19d0692fbd2a423d75934a510316341631a900250240ea7967c7891d90aa2d262219452b04f16884a03b582b2b0cf4084f4edd9c254008021fe0d4521c767e0042fc9887b8ee09f03fc0148d42fe6e741bec533209e2d7e05dc0c857c02799288aace459de8962c4a1ff888dc4004f0881322897e5c3a5ea9008f29eee959630fd6a5587e8b293b33b38918ea852ec139a8a4c4813cab2a3a520ff67873fbf43690d36987565a815b89c26f0741a0f86e84908c96827d8decf9210388d183c26c6108d107df4ab60843a6c0c2328948b317058d6360e0a419f28911f2f1999646aa8365e09e004c3bf4c4ec890823cfa9ecd85a08affa7123b426826b75ed6848428a7c19147f3ec13319300c828003fd9a6e6a5a407c0f86299d31202a2991451ea070eed285d636813dd009d3a1b0295383e4496f9380c99704f815b32440f4cc87f88c3a5f168de386cd076aa82b6aecca3627b1904f0030da95f1cfd4813e0890d28522e9e7cbecc953b766c4346df07d6bd873d1f3da1204f9e4cc809e09f24965357a91f673f3e3a636eb064f813e7760e9195399295c4896252d94ab1f (by decide) h (by decide +kernel)
  have h:=go 5527 0x17e0219b562ae99d42178a84f8f879f340c01763dde1ee4d813e008791cbb5c82a994e0813c4081e6abc40c364c04799ba26c9802935745e4a1f932813c484295b34e1f464cce5c3c501be0bf485939c16262cf8cba304aab4a6886cc35d68278bc11e8afa42b2a0d6ee1d700325e90c3e92f6250c0a01d6206d61970005f8f778753950027a880d548d031d400b7149413c4e8a5c7c5c23ea4651293e01ef4786f9ffa6c27c38893ec40efcc8300045ad2ed671a93ea51cdf6f0a58f54e8ebd003193690dae8990c59f3e5c128887867aeb19696e904060a311b2deacdc49a9dc3232159298b5231236791904f151d684e85129e4c580254a7223e14a5f8d889b4da11034bcf8e03fc0110eba2999c1dfb8684742ae51b1a11a3cfbacd4a8cd817e400543691a70828a13a32d053a867e0ca128498149d095324650e1b235e6a5a0bb46a2fcc9907685aadc4467d801662485ece8aa50480811737be288fdc784765e32d6251be291cc5c4e04f04f94d6274cc0faf425e11e2e300585e2141a988006c7d3d0db9817f62adb12317c4d8ad836e8f63286340a7513863e61ed2623e001b12826b3496604f005d8a8e3fc7a8e04f04799c4951c80241d37203d1cf5e6e4fe1fc742e (by decide) h (by decide +kernel)
  have h:=go 5655 0x98d09f30f1259c7464847c224017d52ad983f3532d2a29420697ba10fee325edab4eb823c2253678da167d8440be8152a24c74bc158647cf386bf61b1f4a76f1214d527c9c51f440849eda2f2401d98cf8e93434440326a78b9f3869b840fb1d1b0f0cf398909b9133a34b860ef630d8c4636807ad9b0ff2fcd0e84f91df1781609e6469982fc09eac6b528b6ca14b686b981804fbcdc3a46baa809cf4cad29b0342e00494c10d669044244ba4d28278d1095a4fb9c4a04f2253929c2d03640191cdc6b9c017412a18f7a8e4e7122839a32a450c951c09e7acce94013c25d6843fd277a657a8027c3854900235d1918608f0a0846b09d98943fce12a9652179305f8546592d291e621c3e2f14f968c9d0ea1b001366446b39493852f92756889708e213524ba7364bfd2a22e4eab30dba28e8867c64809e1f1a10e90538e8006d2877bd34137027cafcb893f45192639500aebc1a78f20426e396e7d86c2355a523ff42620b0a8b4e384a6025a32cb7b05399033dc2c88494c50d4fb71990c017e008a7f7f401c6e8abde1b64777f5237a8fa5004f81073fa876e58e8c883cea19 (by decide) h (by decide +kernel)
  have h:=go 5783 0xed2609ee5ad8527217c89f0591b46011c93a96e24e990ed7d083025aec4e406b7aa456cc817996460028d1e674684e5521611f80bfdda62781426d0f344d97013ce3ac46e016327c06747cdbfc7cbcaba6413c047850d1f461fc675c36a378e8df81877c52804047c646d0c5adb5791bd70c86f9c41664a19102bd5d9b314e023c2e19a4814b5403e6854dccfa8fa1b31009ee50f428c73676009e1d832e2902c1915dc1aaf34609f12c721282b3ea92b3fe1a3381fb993b0d90b18982eb9dd692023c3aef3ca72f0c1cabd2da8f67ce8e105827c1c3cc87c193c90da08f22820004f2703495efcf830383fdfbe646fc11e3b394858a8071d508e0002b37ea5ddd9a25f568f9686cb49a69b06075d8f8825427c6a21acc8b028a47d87515c64863e9ab46a4e1ac8ad214cc0d8a9bea6c23cc4c749cd2a0793eaaf9d45320065d0ec50766e0027c64bb5dbd3510479066fd49697098a9497a68c372600827835b9d09da093042848faf3228eee31018f0d5409e9cc8eba888d09f9c85105090000211ff061122e4f40183674c6b4ef5c8fa382e112328c325c09f3815300162761b43534 (by decide) h (by decide +kernel)
  have h:=go 5911 0x36432132648a131b48af39d7d094125599b4a01bb0b38067985fef34bcc800011f1f8a76668f0599eb57799e84cf06d208897419e2220bf02787ac2d002a2705f2d4742372b8d8361cbd00c8f0848605257daabb61a21005ce097018fcd4e07c2e5209e2e0014649b896a5e813cb563648704ceb241e0e990ea49bab52b3529c1c0140648071c9a1c8c6b2356941b43f41af09417e017e104fd8e6be515402d40e4f7f0643210134fa52cd96900bc51b10004586a4716c6aecf57a763ee1db9b32304f82fc11644d39e986d292f6233bb2a9400a9b0ad3286052486af7be3268b05b335a4005c71f401325876d3b2947c1f29d4400365a10104c4e30aa48dc578fa1ab63d41350960d950a098fc4caad04c5afb1da2ece970d007e5209e7cd1b3f001625bd8f665e399ef271d208f2b2d3e14a13fceb1f0d85c19034c8d009f12207494e11f5db171b13239ed2475a128353a6c64f7e3611e8dd6529d957b9210cf296ca13f226bb9f1c22067423c0139f656f17ea61c0c0900052a122dae4c480213ffbbc9db53a6669970054e0c9619fa494d4c811d04a740704a942331a2ac7c6cd36802e811c931b454e2eea1528e84f88fb88f9499f3b (by decide) h (by decide +kernel)
  have h:=go 6039 0x23dfbacd2d2d2ec82949d910b89d986b71793840403b92e9dc44013c204e6bc25440827c20c7b07d21d1356c4f31952c2203bc4624604f0278181ad49b21077c94d70874d4e97456ebc90ce40ea5cf232e3662619643675474221d7371a1026c43bc036869af3219e08c13ce1048f840eea9c74c2be04f0f9590a4f053cc855e4208007f1eab15f9b15383a005d65fc8bb7476fc43e0c9e62b4a5ce846644c093bcc2d2945930bf6034743eb24529e09e00b4915e0b1f9f100109fd626a93727c70005d44c656767004f72f8748ce705c85827809f5351945e8cec547c0cf005d6eae219a91067802ff1e9233bd4320f19607df1f3000605b512ac7c09e00876e60b379a29b4e30027916243e5e64003c8102bb535398e166c7905f8c21ed49584a2a8c0e272333246f042367e7321fe329e89c7d63a2900aad085f802cfe36bf6aa49801b4a61d4a4cc09e00a6b154c66f93369a4b14647e6e4f99008f7c3f13b12f0014f8153ab73028993d5827805427d081966457cf276d38a1994e0c8357a5200af03e2e3e4e71cabc8602cac8d461a31e3029ea9479a808fb005077730a1ea599f1d1f07432e6400b12e12f14c74a (by decide) h (by decide +kernel)
  have h:=go 6167 0x13e642a107714a388a2410a5f83e09e3d4028c25235785fba566d0417e554ff9cc43240f8d14050772563e297564a3874b9413312532bb9cc4bc982701eba12260085fd85e7da388e860a18e84f8d93ca7cda3023c01424eb32373b11f0d0da12416458f84f89871747427c22a2b2f51809e280a7744e7e39d3046547423c5c204666b9d506e4f209c79b2f9d09f31c53e7260008f86f360333915bb753a20005f888b9f2807fa491508778d9c980169f374dac25194314549199bef253404fbfcc9a728279b211c5971139c833026c13d4158f9e16ac9ba94ecd7527404f12483e89c64483a3080996a6a47023cc6201d452af33213e14989939545e8902fd1a2aa5402190a49df6c509a94fea91f6ecd9093b04f0010bf7356621aa2a52f1f007650982b34c87f8ea8c9a1d94f8fa920d8642c49cf98910c02eb4589cacc5766549470e26fa45691840104f1fcb50da9e047c024e4e1320d0171d43e3c0fb29f70f1c150df56f64684e409ea8b0c79c6ad0dca3942793e2814fb8d4b1cba930de8bcd03be35d5a64c519b9453a275a249d3308f3f5a74e96a084f8c13e42a4fc2f75640c2c7a319 (by decide) h (by decide +kernel)
  have h:=go 6295 0x1faf3a5139d2b2002e1ef2ad4b809e78719140f197dc5415262e3aa3af240c6d936360cf02045c3e746cdab149d7a26325dea970e83a66fa5509ce599f3125cb320c9043cde564440d59d04f13129104d03213e33211182523e48538ce25250df0068c21283802f4e9bcbec86761382cc827c070d294c177d2456c42a91aa32c33aa5a70029099b1d22a2c3051a49a6676239b88c1d04f800501c7de761e94cc4de3144c0c41a6af62d1b3539381c95a04266615f5ea4db0501f6d3b12664ac82a3258dcd4e624853b3a38730180029a4f03ad4bcc11e0b8940626206c44aac7da6664492dac637d24a54e413eff46129493392741b6101974427d05ec214fa68113d0a04f14190413a5ec1f2061b33200bf611cc55e9a944547521f0919184a3e09f0010bf47041343b490366cfed799d126e6789b0192047caa7a028e9a813c016dbda581bf3f0029005fc8577e6fcd515d60858806346460b11f178f1024563fa0f9a21b79b2efc7c5a6cc8047c9971d2d067800b62475173b64421ae3f51e3656000bb3b23338e19d0009a5b59e6a5c115d519aac9d31 (by decide) h (by decide +kernel)
  have h:=go 6423 0xda0cedea192904f827dcd064b801e20a5642409e1486a3294920c421ecb1f4840666cf884a2892b5252417ecc34eba91939361f0da1c321c8dd2f871934300460b8a09b9890855de5e120ae4ca06dea3cd88ea2023c8369360b8da2a6118c75b20d9320360e68e88f886be52a4170704f84dd8b5663fe0a690017861cd81a19c17f7194e1f1264f251c07d5ea56206705412a203003e81c86353022d2343b8d365e00cf06b9960b3117339d704d193007d40fb0e840044e1f873b33689390284ad330f9e80085ffbffb13ef4f4c017147cf13bb7ab329204f7a30055f07074fd4789d2589b7053e368a1c074346c65870cb90c13f8280c91b3876caf17a88cd467eb8a42fc521e432924406fd399ab00027cdc971ee829223a92cc8c813c17e32ee6cc44c9deab4802cee320d26525982645c9181539822abbb3a1816a860c03a5e249ec4a3804226098b1310824274cb4e7782466a04f07ade942910ac15b1088c4facc75e4a45b5ae2b125005f813c824295f616bc27c5e19f98908f117dda95e2a6cc4437de95b890387b614a4208f0ed3a949c802cb10214eecd01e39d6aaf81d6a3a (by decide) h (by decide +kernel)
  have h:=go 6551 0x1005dbaade67b90b2a52086874b589186e591a9da05e6ce5300357d89e95bf3a0474e7a921e642c761d20e8c591023c0104fd971f3b3047393c08598a234c9c006cd1193373c32820bf00359ee6f217e800e00745de4036b51d114999001403c89f4a40061ed7d09118497a7c82d8b413e0009fd434975ae54491ad9c0c0021cf4a533e824ea1013c1d2012d2b60d196b79328170c7400a498f235dc54c018305323e3b93246a649c13e1813ceeb366a458c74a92120088fea8335f5d9e813c1a110f13936eba0c9532152bbb4e468c8523b10e7cbc00669d1a05f987a73af04f1cb84813a612c4b568f80684f98b1dfa5a921406f09792648cdcc11e0d1bbd599393e58a73e13ed8e669cf83c8242327ae9b0cdca4a6010185723260bf35019e00bedad29ad0d081aeb7ab4ffe6cd0c2c1d677947cc0c0a0cf02cb1e69c31161104f088927465c0cc822e05f817e0e0bfd7d28ff72a609f7ce6e55951001241f1705619c13a6369427c54027c0903498c017816f8d9da200007c3c402514d4200be95bc473f36067802f235899a9c9009e7123c04f2d94025e8bc23ce1436421c106e9b3247c642d0005451aadc3e66112323ba4c8a5a70590ff255f49b31 (by decide) h (by decide +kernel)
  have h:=go 6679 0x13c863be7425c57aceb144a7425b1b453d319240f098b8d51f722205b06413c46649150f8f102780211ea8d5ad6bd4b05f800b297dae353c30bf2cc5fccfb4676481cc0122664ca5619b97ff93e09e2726993b2320046d3e94799c23617e70055f7f8d66a2371e71afd35e129d033cb2e361213905f8644254fa9c0749793a82664d9c4219e63103c7402c42404f8ae59aaf2c266039ce524b6524a212b943f4a13e1eec7d2c19e72419e260ec19671246c1d249f5409f31011e00827d50670ed5181161fe43a4ae9f460406a750d5211057813cc3c0cf3b9c73ae2d260fcdabc88c9c73617919c01404f1021b9834b9c9f1c19732564411e09f05f93df2aac3fca0002d8545019971173b95579220c56569624c1f6c4a98911cdc71800c4a4f381d66e830569b9c6df8f8e1a3cc4005278e47ae4c017e50d4cd6a02a4ea1800856348f2bf3375e0b4ffefd4666739ad91ab522135000cf2c98587a662600e858e251990176b423409f3166d1d4584c2d9acd5931c34c913901d33be556447ed32ce59f8d52704f79a6cc48c804f6f89d4e5a08a21f1902aa5a960b28 (by decide) h (by decide +kernel)
  have h:=go 6807 0xa95368014cb3548dea3a1c8429c74803232cc42013c204ba136bc7cc1be00bec9ffbb53e0bbd5b58ba24d86e1bcac54caef3e681c23e43057411d4c48c992164a0e4fa53624995a1aac988101fe00a2214d981f9f903d5cdd45941514ca09f182e74e41026b41791beea6d0c07f833d2b8325637308377d59090056b62ca67b394fa218402786417e000062ff39d9d8630ae2bc13c5c21c4fab61c5009e14378528accb91363280213fde004db5390e6830423e55b9b002113b42dca2a510b4e646409e117225292e3a3da11450ae5a6e6516a8847cf539d0604ebe13b281dc45e7a60085780569abb93d2fc5d06782438f6741b73a56eb05ce80eb23e68e0768f0ac27c6073cce1fb109c274649624c2b0d0860a131fc9413c32864e9422ac0b8a60c8694b9ec4d500176c0e32bf327821904f3447f894f8248684d64c958600a0470dc673bfcfa41c04f072826b4f373f380839962508e809f02254859a44f8c9044f2d3a98b1777f3fa7036761fbde8dcc481541d90b5c500bf160461b12d09f420628b505e455257564008f0862ad1797029de8c13c0163df462b753 (by decide) h (by decide +kernel)
  exact h

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
lemma rows_65_3 (hv : Odd v) (h : 905 ≤ v)
    (hk : 0 < k) (hs : 0 < s) (hf : A*B+1 = 55340232221128654848*v)
    (hb : 2*(k*v^2) < B) (hr : k*v^2*A = s*B^2+1) :
    8329 ≤ v := by
  have go := fun i w ho hi =>
    row_interval 55340232221128654848 i w 6 32 hv ho hi hk hs hf hb hr
  have h:=go 905 0x180705f857c272c5186eb293203009e623362329207cda04f314813ca4848494e077c23915197804f21308f4ecc04e1fa64e9b29f908d9096627b79694ff51a20009b5ec3d9c9811139f5c56ba53327d232ecc6542661005bf57799b99037c1899909f181034c8b55da8cc54245eb08f93804f00423cd8fec5b747013e04f3865db4a760027a6f18ed826866ff44536317a5390ee550a9a6d3d058920197f15694d81eacf417265102273961fb705307fa86a524b90a3602bcf3563e51f027c1c82e7e4dc7e986003591d0b5d9902465088f89492ecaa11e32c9900217f7f1a17b54c110196184883329fa4642c6eaee320b260f712874389012081823c1a70e008e854835a09f2fddd4a3640fa3304798172e94a03420029fa5cce1d9a857774a5b38f84f8f4d093611e739a7ce12e154350d539791601917203e9dfab2440171875ca8ecc8d98265b65124a6a9e0d238156421939cda4a0e2373ae662e7e64d41004a565b325a409e182c7cdf1393cb65c94d0c0abeeace5a4039ebe0af08d1fa72566b181ab4f0e2c9312b81222a73e1b04d82788809e409e1e (by decide) h (by decide +kernel)
  have h:=go 1033 0x6f93b5d25a5637d3918036fa135700427c8a966188007399919368a6c21200109accc84d150cbe2a468c943a624bc50c8d0159688a92300173da1af6e4c8e25c01395ad2e7331b3f41264b88701a58b9c9f61a24a050651d55f3aad65d79b3626b62e2b3fa4c9a840c74b3342588c45dda4e3a233b4259e2524b77016c0492138000412f8bf7d04d8013e09f4c6c09413c8a64a6a642fce2d07fb4faf50da300278014c0fd2b53800164e108466188038b3a348644001df44a11c0dd1c1fe1ac8c9d16e253e04f9b73f10b169813cc163c11a8316a211c1fe09f1021171496830d580b0c984a421a705ff5a4888d648b1d022049b0bf38b817e31e88caf2e119fa10ff583a919e833cc7a2258b40e9e0f70c8ad2946815e851423e00b259ab66a721002a8d48a6a603005d08614787a7004f2111904800a1de3496a5c67eff2524008f03b07513102574d8e0ea8c82c45e94c4056cc8a3c3aa43d8f52093449a7080384a4a91e01be3b5b1fe1266002e0a33d2dcbc802efa1c8b663040fa3822cd3a3460505f813e0e7e5c57d43d4c209f21068b8485a93f062b547a06c87cc786cac17e1c5b01d2a (by decide) h (by decide +kernel)
  have h:=go 1161 0x9ea1f001554a68cc2c9286fb8783a78823d41264009eb968eb89c00ae7c13286c0d09360db13e6249a023002e3ab211ce52ccc73325f931426a0043fd83347f1cb8fcc19023e53064c19c11d5e8951104f36da124a22b38c802a6e34e6d4d413e7098e946c27c00d7f2babb74f3c10d1a16b51988e20d4a6a0365c4017acca1bda9912d842a91321b33321438c8ea60242fc212727aa11210e96d0908d804a0465a5484191448195e5010e07d05f80213e2420b0bbd611703fb56d191139c9841eead2c8c4a6c14156bb2289c225293b885b1f3603dce95659664c8005ccbfdf7b77070ea382fc23ea69325c011a091016829477448278cc082332398e940af714870b503e3c4ce591aad09dea34256ac25bf627a44081818ba3f430ec1c8fff5e4210059b3aeaae4cdf1c5461be37a042c820ff204f0f186488016a13cfc6a845126e606c0a1c7273613262ba232302310d9904ac8fb3100b603a2f64328c4606352566a941288b51f4c3c4905100597aff1665c600bfa567d07668cfd3213e5bda7cddcab00c8d80c03e35a444247c168e5cdb1b2468c93b0065664722479b08f0478dc0b29e8f16b1f32 (by decide) h (by decide +kernel)
  have h:=go 1289 0x13e74364249d1d3b39004a560b56666608f028802c33de0eccbdd6a6f251e3004d162cab53004f841c48dcc5e09f003c6a783dab1f09726c27ce75d5a74e8c4f0a645dc48ed63d3a938dc82197299a4a93a340111b07726d5a6800013ca519af6a70c7f3213e4aa7129d009f294d0e940778f4ae1f240fe6481e1b3011b3362e05600e8380b97fcac7c802ff94f671d99a01bb42c13365cce0265c11e292a2e3e17e7494a33c04f913ccb3082b9b14402c706d590b0582721a5270279ccc365029435640a12003aa07419c85f91f84b82fcc11863f262f624c12183ccb1573a3a527b2a8c48c000278db0cdd99b8de788d80213ec373ecdbaa1c4a04502780217e44209ddbd4a047813df9d15ad71ebd3e6d82a6fff8cb20132549d5292109514923ec4b409e440816dcf697282155b42946f612f71f1987a2a71f0697363c464a82df4d18dd45c0591f91f20a13f7a50769d26ca8c80a7e30da28e1528661a3610894474bc17e0ede1f264ac01a5608811e45554274b1d3ad068a26350856600bfc9979da99082fc2440104f0b8aff33392979911f1080b932c344809 (by decide) h (by decide +kernel)
  have h:=go 1417 0x32c89f07102f4e54ad91d3664e43073293d32a10e109a217650a074825c0118a38d999d89d2ca3abb32c6473312e6a5e012367808f310cf4e268a84fd00427c152eeddc875cda7988691f1b051284ee60171b38005f802bd6ace81da083fc975bc979607fa6cb18c86a209568c62f1b4cf0c9d6350df8679c29ca81e352cb481c1aa8433c31587387a340d1b2f4eb19421c400423d864ec8cce83fc1a664790516c10274ec4eac8566bd705e7211f01164f8500824e83201d031dc8d1c27c056344e09bd46820ac46c13c480133a0c741c0e75477e9577d0d9e94e81d1bd6cd9828114fa29d454013c254a3e50672b017eb49c13e04f0e242c1e82e9a6a3adb42a09959000a9e908e2ac06c0f762569a013c09e5675bab0bf32410011608c259b8d4d6dc9d03b325a17eb947cabab01b0fcd0888f885074c009e00a7eca3866088369a4010ffbff97fade9f133e275071e74c4c03800a3ac13e2704f81004f9b42fa75b7327629966c1906f921438952f13646739c20e2be7c3e343823f08e3d96b64b33bd26d9c3f84a5d671b4b443427c148365e304f9491ce94bcc0109fe50a9bf7c928a19e0095556a459b32631f08f55ccd9c18aefe271f (by decide) h (by decide +kernel)
  have h:=go 1545 0x329cccc3162830003bba2fae2f4e880136005cacc5a52ed2037e0009f1b48932728a04f1bed51aa70d9d056178adc82705fbe08109280bf002b956d466e104cb520fa1e013c5179464e408460e65c3849b6ac3a40825494a04f8ac11e0a7da32603dc0056c4649341d06cc005563a573bb362c1d07d4ae621341370c9717190a34353ed1f6e7210c9a24e323242053894a87cce5e368142a8cd321b88d1bf13864e1b5690bf119c037cad97463be3307f908861c9b704f8a541e4fb0d8236cda71f7be43eb9136e300ef90bb10942c7005d8c348b0ecd83699d1dc1b4c6204f1973b4ec58601c2559d8b71b2a01298c2c48901619e1a2006f1e98d2f20b1e8a54342340af072f54c84f884180c02b5b6427567a411e7885a3294793a10bf04f8c823dadb4fb262e1ddb09407073526e1f9327e4751df0b3e8831b2756e91966353005e9f83436e6642367cd969f7119b41200ab80a126ace86508c0e7c470e636626b9b6a4bc8c11e04f0d877714a82fccb479e0338c6ce27325c98b6650439697102013c0802a1d3a03c008f2c82a11281b3d (by decide) h (by decide +kernel)
  have h:=go 1673 0xc005b989d4339b9328a44a236c380ff003bb5ad2d0e22c0108f71eb309ab550dae81e52c4a3c41d40d8d027c9131b949616de0db81ea3a6405dc0646ce13b4652891733ba159083f04c50030235042f43761bb7b553e317842313b320806f800adc2f0fc845441b51bca5e0808cd8d961ddd332c5a400413c268c08ccec8722ef524252bbc251d04f004372be56a867e5290363021ac48c1d24384e827898005eebfe683bf362ee2741807f827c3604f0dfcd7d786040104f338f5a1bb3d7a3c60076f27ce6e7e6984be462485971b61b8c4217e3d0023d45b54dd81cca09822a8421fe62f3047801161f4c333c126cda19a325684a327876742d04f80217fb5b8505c12538a689d7a0325208f200847a9f5064b9496899908f10a4746dce8794060472abc23c181005d504e45ae858da2397dd949b1e543f9242da53605e64fc8c50658bc901b5f518d8433b20a641688d8f688f47b60aa4fdcc9f9a744c8c2882e06f827d7bd685140813c20d22027815968c9813e9c367c19c9f37a329ade13209e00847d09a0719ab02594e8c19924bf9b60e33274489e0c7c7c003f254319c97848b13f00427f7dff5fb7530d60da186ae475c878c1635e1a (by decide) h (by decide +kernel)
  have h:=go 1801 0x131a13e61e200bea956cc1f9ab6ad3ae08f0894d9e02b0c8f9e70d7ec363e9403b319f1d081f63a36b860ef630d8c4636800bf027ab1ad4a2db2852d7550139e995a536425693ee712ee35ce00ba0950c7bd473813cf599d2824008d746461fe70954b290bd8870f8bc53e5aa5f24ead110e8867c640036943bde9a09b8e5b9f61b12d1965bd829cc817e008a7f7f401c6e8a883cea190c01763dde1ee4d811e66e89b26214ad9a70fa3266705898b023d15f485654181403ac4016e29282789f00f7a3c37cffd3613e1c449f6237dbc2963d53a3af40094443c33d758cb4b74825316a4624623e14a5f8d889b4da11dfb86847417e400543691a70828a99232870d91af3533ec00b312423b2f196b1281f5e84bc23c5c5fd8ab6c48fda4c47c00362504d669272009074dc80f473d4bef4a908f5d64d29440ea7967c7842501dac15958010bf2621ee3b827cfc0bb8190ffc446e2061fad4ab0fd165276409e55951d2909bc1d06881c468c1e0611944a4598b8666591aaa0d9790479f53d9b0b48514f832001fecd37352d1758da04f740274e827c0ad99221daaa0adabb328d85d3cf97d992aa1204f9e4cc809e09f24827ceec1d23 (by decide) h (by decide +kernel)
  have h:=go 1929 0x8f7eeb34b4b420209cd784a8804d5b13cc654b1083be4a6b843a6ac4c32c86d35e6433c119857c09e1f2b2149e15383a005d65fc8bb74726049de61694900109fd626a93727c7382c833c017f8f4919dea1816d44ab1f32001e40815da9a84a2a8c0e2723330155a10bf0059fc6d7ed5489628c8fcdc9f3228993d5827805427d082bc0f8b8f939814f54a3c197320058970978a63a512accda500dd859c0b33d6aef33d099e0da4585a00544e0be5a8e84212181495f6aaed86880028c93712d4bc7524dd5a959a94e0da1fa0d784a20269f4a59b2d5e9d8fb876e6cc8eecaa5002a6c2b4ca18171c7d004c9604045b1ea09a84b06ca85046803f2904f3e68d9f904795969f0a404f89103a4a0d4e9b19226bb9f1c000a54245b5c9894d4c811d04a740704a945dd42a51d0be44f82c8da3001adea915b3205e6591a42c23f017fbb4c4f00ce8f9b7f8f97a8de3a37e061df14a03d70c86f9c4166419a4814b5403e68009e1d832e292b3ea92b3fe1a338047875de794e5e09f071000279381a4af7e7c7290b154bead1f2d0d96886b322c4e1ac8ad213a4e69503c9f557cea28823c8337ea4b49820e428828480170891946192e (by decide) h (by decide +kernel)
  have h:=go 2057 0xda0cedea1929204f0a435194909451256a4a4c872374be1c64d057265036f51e6c475101cd1d11f10d7ca54825fdc65387d9c1504a880019e0d732c166210011387e1cecccc017147cf13bb7ab32921c074346c65870cb90c67eb8a42fc524b8f7414910993bd569012302a7304557767404226098b13013c1eb7a50a48b6b5c5624a19f98908f070f6c294841e39d6aaf81d6a3a0279e1c64503c65f715054819e040c977aa5c3a0e999043cde5644422304a47ce00bd3a6f2fb219daefa48ad8848a8b0c146926999d94cc4de3144c15f5ea4db0504853b3a38608f05c4a03131413eff4612948113d0a04f141005fb08e62af4d413e00217e8e082687692408f954f4051d35200bf90aefcdf9a8f1024563fa0f9a033c005b123a8b9db220009a5b59e6a5c107714a3830948d5e17ee959b41050772563e6577398979302863a13e364f29f368c2c8b1f09f13053ba273f1ce98365f3a13e638a7ce4017e222e7ca051524666fbc94d019813609ea0ac7cf064483a30815e66427c2931327253faa47dbb36424ed59a643fc75464d060175a2c4e5662100413c7f2d436a7805c750f8f013d51618f38d5a1b9470ef8d7569931466e609f215 (by decide) h (by decide +kernel)
  have h:=go 2185 0x152a6d0029966a91bd47009e100bbd5b58ba24d86e57411d4c48c810a8a6504f8c173a721fe0cf4ae0c958dcc2013c3221c4fab61c5080213fde004db5392169cc8c9945aa211f30042bc02b4d5dc9ebac173a03ac8f9a04e8c92c498561a284558177821904f3447f894f8e0278394135a79b9f809f02254843f7bd1b989027d0818a2d417829de8c13c0163df462b7533d319240f098c922a1f1e30bf2cc5fccfb46765ffe4f82789d9c23617e70055f7f8d66a24e417e1903c7402c424739492d94928760cb3892304587f90e857813cc3c64e39b0bc8ce0cb992b2222e772aaf2439b8e3001894800a4f1c8f5c983af05a7ff7ea3331300742c7128cc8985b359ab263f699672cfc6a93804510f8c90d0e96b1230474e7a921e642c76727810b314469903801d1701e44fa52004f80027f50d25d6b951246b604f074804b4ac060c14c8f91631d2a484854aeed39182fcc3d39d78278e4280de12f24c919b879048464067802fb6b4a6b4342302a4e8cb8199045c4004907c5c1586700d263005e05be3676880cf005e46b13353908f3850d908002a28d56e1f33 (by decide) h (by decide +kernel)
  have h:=go 2313 0x1c4498fa09be6a73a0d38db03646d640947c0041dd036665a06c8ed097005bcddc986ea804f6f81926286c2fc880002c738733b7350014e2a1e04f4c9dc20fb01903ec6a2eb1b04f0050b82c2cbd5100211f83238ff1f9e82bd532df568b427c1a3262c118401817a56edcd44e7020e16b2b2170904f0c930060281e052884cc124283203004f35050949ce2c655f4191979813c0a023c37888744e9f3b0208047833d764852d63c0af80cf388833a1d6a12928bce0289332cda864c020f26423a04c1809f3375e9770950b90cd1c6427c6489473a065303fcd316b313943b3469c24f98393775cd90117e63619e276104af303a09e2046affe156224ae1ac8ca66ab92864002f62e4ce39468318a67989bedd19d0fd84427e2654712d636f4609e35325d4daa6cf9526e09f76d6a65e1712b8332342f7c6c5c8c78242c4205c8e8d1a43a606f924a31d0a783fc361b74c4a2728d99057843e8191960479ca44713868193f154e45180103666bd40ee311904f00413c0137726ad80e234e8d0fd86c2fdd2c365aa65240e1370d8bd8b1248b98028458e66d5110b86684b891c6260cee9f1d (by decide) h (by decide +kernel)
  have h:=go 2441 0x71fc48b4203827c436b64e8666508ce00b6decd7d8fcf017e401c400b13226163e590ac4e6608f391df736580bf027923da273504709a51cfb1358e26514827c017f3b1c4d4e48aba3a324117d3658d290279900188c64cccf8260a24cb8128ea405a8e7e23a5d016003f3357a6a7047563e86c17e62c7aa32a4f4991cb690fa803e8625d0c8a04fe00f705ef53c0084f947184c393a05f9874627280af8009ed55eae4e8c13e0d423eee8e3f4230772855a24147926181ad409582281b3432f4db29f7ecb51c93fd3148e153786e5e441097886c7cfcfe2a504e1694e022d446d51f9466a13e08f471b694cc11607b9bd9a7710027900027b884c6ed5143fc1be5d097ab361a1f9eb42e148cd831e2047c43bf2bbb420c1681373a4e968a8b4b6258c9b1991d973ec4c4eb32ece7e72b35017990cf2a045b8628619ff0827212635d67536acc64e81c0c90dc61d2fc3a0dd38cac48809e712069b3b8e2f28a9a6100309a407666855802338cc7cbccc05920c1960ff14348808c5ef93ab3704f9f1ac3e413e00b8c56fb2ff8ec987300c70db131027813c3c08f04f81ca3352700e2d323025b1b09f24b16eb4fc2889d01a (by decide) h (by decide +kernel)
  have h:=go 2569 0xd3f361fed0c99527c4654013c89bc8faf63260703eccc46648de3c8c8c484c768fe9cb013c90240d93823c11e38e8dd621e20df90b810a3a64700427d9054317ae4a3013cb71c85054160654af68d07cdd9c6ba55c94a3324646895bf06c3007f9b91038adc6642323c5d65a8a5482325a4c78e90164806a8b4bbe49468dc1b0a216a71bd1272b5064323a3617102a26a51f4be1957b71d3989800a74255c71fb1e013abfd98a2343fc7c08f4fed12b42d07f9848cc0129c93255d8279100b2368ce032304f1f81bda2513626cc409e08f00535913d5aa390056313fe66e451d430029cd93c93564c6fd81b007c3fcf3fba664b017e002dba49486e7a04f382fc01787488d0e53c1734965ec4a0686742f54e5268e0f335d465150074ee8c74c356e7470e3736803ced499800a0801af66b25368483566cb39a752680059ffc09b6e5bda46900ff0205fc12360020f52fdfbb35109f827ca38484c81fe4de85d8979980c6534b5018f9a04de7b363c17e0325d2d8a31756a7422d88498837cc3df364c128708c9446cbc13e00854281b330d00ce4dea97d1b57293e2ee12c0624701d38200827016537865d489cf993b75f4a09e1be216bd1413e1564a326 (by decide) h (by decide +kernel)
  have h:=go 2697 0x48ffd954b13027c9c2df04a4c4bec4795a423f61b606c30436196641761b3e3813c0155cb34c37401a0bc138e823c0242594c821d2dadf5969084f805734198b1a0478868ce9210c0840b3df2e82742120d26a07fed692b238c8afe56a4c42e0fbad442604f02cb04b4bc19e0e80a8c2fc6a6410800211e83f5da8b99690347a02f642d97c64fccdd26a8a427c6242413d3a7a4a4cc11e6409e221e6ad185f8980947f25520e23472e62d0528206919b02fc80494d79608679f0e37362a43f751e2fd74c0172832a3f726a181c06d3641e220ec71fa6a8e969000278a908f1999b93e9c48b64621b27f0686e33213e82c3268070504d5cb568278b4dd2f3ab6e9272b3a213069c37e07e212f2a2d1a2041be04f01231cd1f09f2874d9c05e558c161c9cc409e009f0ef44cce03027a6ec3a52c17e131be94973591654c10f85c2333211e44812090278ef9d6aca800166446ef0e4d058ecb5594115a53a248547c6883fddda1dac99b3a027a016814bb1551a09156aa95b1d109a047928bfa72ec8233f515fcd2d04f17d0da0906f835528dfc53c343058be7469104cfb29d0d97847da42a9c642f (by decide) h (by decide +kernel)
  have h:=go 2825 0x343591a0c33a13454a964b55fe3a66608f21bfc7cac3862460d88a4c13c56d125bc6a2095cc800ee814e5aa016c0628c51218022be66ab4b66010653486378d49c90c185272c41a63a721bf30904aa712a832ce9a003331c9ba12000874d8c827c09e13ea42646052a4329864bd9802868026c2e3963e0747800536d1c017662115f6575609e31003d215620e87c67508c346582fc4a162c509427c58013c841badc8384c364904f46418009e1005710d83664271013d092d20eba92b150db1a8f28cbbb3004a64417edad1b2513de3ec14806cc4e8986234ac8013d9804f87323e7204f2ca5a3d626090b04c164005e9b619304acfa12020c0a851fbc2dd9c81834fc4329c9d370dc551b97ea3a664653f2564009b7236006d417781bb93cc985734d8939948e3da92342a19730e8b20e7c3d81f2f6008009e0bf6165a170761bf2006702c208ecfc0ff78bc91938df802fe92f479e9e25e26ce6bb3ab33200070b4699bb1a872d0884e44070b81fe4e604ebdc88430194618c0d99125b99170820e54cf299101c6d18757363fe191861d10a38e001f61bf140000b02b83cccc48525e561afd756e3e (by decide) h (by decide +kernel)
  have h:=go 2953 0x13cd2d82252c027920815423302add8eae8cd969c76595190033f248ca4e1610f90a101f214fe43e3e0ae7a30b50e97304f5486fae6cc4e4df15cbc9009ece3d8a9dc4a728d326dc380410323f953d8fa2563907f86479c0d698884f9f4b601d2f047823c1510d98ab78c9485cd17b1c016a6c3fc07fdc94f421c1a46228aec28cac0b6d5cb603a909b80b5e6a7864b426c713829c1d0901084bdb056c33c17cba8413c19538a5082401a02d0cc58a351935241623636023c0143a9ffeb70d91c1fe4a6c7c901dbed4e3a1031200219fbc7c83ee5049c231e712a62e3813cc3e10e2d46e8a6c230af1318024c1a44fb89266704811f6a41a109f2d7ba14b0c13eaef55d626697c32a946aa7310e2400a14ae62370509b4fc1ad977b426a3e11b04f7dc411ee2194d40f7216d04eb8d994009256d08ebafb6a7002ae2d189aa404319097ecd96013c833f3272b87931f1a1afa9f7c21bd50009e401c0f9480d0e7cd3c325c27c87d26213211222e60f48505a4804f78f3b29290679c6fd0b8a89c62feca4911998fa1a20084faaaea25c915091d287ad08037ba211a (by decide) h (by decide +kernel)
  have h:=go 3081 0x604f5b79a107d0e9f19c01374ffa66e6c1c01429a8fcdc8410752c80283cb54b30c1200b533e0fb3322ee46d5690978dca94884c982d6c2c5ac441ca6bdd8a25225e9a46212ac75c8fec4ca4b6e4e8cd48959c005680c2b311f1e02fe191408666959da219b545088848a6cdaebc9009e20632d69599833c2c027c017b0459e9b9f00bcc8c339d2b285f32868eaa36931c6fb54c9f94d9e0953df68cd41e7b46004197174b54609be650c8305f85433f878b74a66dc720c0ad757d9fa8270420b4da32105f8a333a461273242f61197053c6a72494a413c2be6008af84d00e61dab97804746536a65c04f8bc96c5a8a4e60d3802a6b9212dc7346d1852c59d2fc325a430502bcc8dad2251d7323470ca8519f2019fb3566c88831d908e593e624922c2800da090ce81909f0803a8f08d0f023c271f3217e33125c212c65c2ad8e805fbac88f800eb26c75810005f8187f3dd998014072a95ed9f0b0017e0e9a88cb00190e399910a94000d364807d76645889b0541325899ea2309f131826df929021ca614b584c74d4857ccafbb795a1b940af0291f (by decide) h (by decide +kernel)
  have h:=go 3209 0x11f66413c015904b359800a75800f2f925b431b3230047423c46600ac5a4be03d355799900688020d69bc95e99ba1e43f924fcdc64f42fccaa91e26b4692acc994660bc824e3804f4a823eb11849b41242db0abe065426e9f259ebc7133896fd225680d9a1803b3a09e2722c19b0680008fc6b394199b85c98ea6a99142327c04f082fc40496512bc27c585049b0004cd5a7920c94d405cda4ae32c5f016e4c01432c5f98ed1c1f536827c7b9484f0c3b9991a2213a0a724ace9a9005f42560b592d5428c09f4b40d9110c4b8a51f1b99a940088f9330ceb87eae65f92d28f03fbc23bbd8e98182b0c847895700640610015d853210ecd0367193b0f85c2e5968446d4c3d2f239119b053feea51f04f8014e7c5999f84f928700426f48753d3612673ca75a06d1a9bc10eac33c3862aa515c08324cb104f198b1ac11ec84a480295b6a50d4c017e00564bc5cd6a38ca587306027c01413e6d35bf72203fdbe1746e7c4f9e013c29d7212700160f167fe5c53804f204884886473a7053672604f215327e8dffa192c0a4a86f84460227d8acc926ccc13e009df9e256a7200189b1cd676601877090c2dcd991cd2f484b96d09a065bba709f005b8d40566cac075ae271d (by decide) h (by decide +kernel)
  have h:=go 3337 0x1b12519ce2e16aeefb277765cb44c12701db432d25035f8f292026850d2b109c408acda4904219e10825b7a6504889197f035870c047cd9e3644408e250059d7a6d7b93d0838363034074c800453706a677c8650126e65900564181c14829a0682d4a9bfe84ccc8022bff0e6c163d4223e8da91ff3169a805655a71f0e17ac68c88699991610fd97d790901e0a7474040a8d5a947c94e156a0ca522ca064b3aa41e365e751dec751890ca9a9d1f30c5b18ca3e5668708e891064bd49ba93fcf23e62c78693ad05a9bf323290031ba4a3806401562a4cfaf4ec2020edd6a7c3fc8b004f3830e6ca178a8f8b9913be211f225951f10c47cc828d90528f8014488d51813e0b0988c24a3abf3b433c60f970cdecb96979a5e567c409e1100278480045a990c5d866a10910746c09e65f462968624839f15fa19931004f08980e359af6c91b3728b908ab4464214e8fecb9d79b1320b200a15f27c665e0848eb3230e94cc97f0ca4df325a3b3123b23642fd82851c1fe397ce9190e0b (by decide) h (by decide +kernel)
  have h:=go 3465 0x266176323eb0b5444648c13ef863204f8c00270ba0bf13955a0f5609eb02327c72bcc0952c50042eaa73861b31000c4a399a1bf340df94eaf04f46419402104790c9f346d49c6c2b22252dab2020fa13a360e41800217f0db4e53df9f027874190a60993703e11d4a3ec788e80274fe059d17e4c9bd1945441ba09c111311ae606409e14f0d802a6c2fcc0786409f42ff3fcc664dc1fe491543bca658f101abe56027a5033a8209f020541a1db1c9b2d285ec2343e4edd7745625094737d15c8672139200a01aeb0665e612d0c8d09bd9f04f209d14e7c04f7841908f17047ca01ae2306790479c4601df1b192a50e7c0797fd7894700006183dfb94736047882374ad510f9e82fc1bcba50a4c5a30fb23423c6a33799718b3a40959f22526c434d399b430600a14bb0a97668002a3015ef6e6003b323efd945e52d1d495b6e92178464eb323007e3fcf0650c2c344099b6e48c8008690a42bc5201b7941f215620dc05cd820af468609f5b1fc9b12d0dea06413c0172825dc9aaa800652fe94d4b49826418fb427327241bde5e6f54539eb63d3a7b865dd74e468c59c0ea08b9b2d (by decide) h (by decide +kernel)
  have h:=go 3593 0x43c89d5a8d051d931948001300923cc7698e809e177443e5246fd363029ff5e16911629c75340c96683467911b0a43c4642467425a700061bdfbbac3390179905851c5a1f354696c09e110278100066004082b7cd4bc067802e1a09e83764207dc83eece0f989040c2a940632c6c04f102a150c7cda1f11f290555dd2847ba573a7c3bf328c15250200b5c299dd8fce81fe11f39932eb4e004faea9dd5bcb936821c8f3b4a47b6f273d0920564948827c1a181dbf11d470da14c4e288f04f0c17ea4ffc9d202060802b5f99462114e99bb58d5a890cd995363a417e622242e274dce212b528fb833c010e988799ba4994f4b219016a6c2c1fb9909f2d031d59e9cc09e4223a2b0d400351556139ddf7994604f34174d9292c383e349d2149c604f1704002fba47b666469da9280f46f293900300fb81274b811e09f000f113cbb1ba5af40e9482782b5b3bf4ebdde466640086d3ad4df0923a88037d3bde46506a81ce87a192d04f8c1d9f2f64879b4404f389d11928bd91b851325441fa43eec064bc248191d4e1525361b386433c13e30331e38b408837fb73eb3064c023d8858aa548283e82408110f16564033b469c1d (by decide) h (by decide +kernel)
  have h:=go 3721 0x18d46413ce263200a2ff7306686b313a683fc015e04578cce41175e95880658834e11e2a3f3011a10a740a26d087fb0aa41e204411a3e38780851d04f118030597e538a04084d8b916e272224e99840609f15ec2e86c5430c50e2974dfc2138232047c3af325e700468bbe65bc138da310de39c56c4c10313a3a986ac946a4e603122045a02af6e9c4a6e0ff679f095b889b1004056cc8d648465c938a7c193017e4ac1b28787e118a789828320a5242606519087599311dd98291c09007908e90046feaff6df6a740001676f2665813afc9ceafd9d627809f337e6c557fa80fedb1d5c09e554ca93b38d0c017a470951a999813c24532752a41a31f35201eb0e8e82158755901c73535390013d3ca2851430f050b005a1f7f2d9a406785083442b84374464ace00b5ae437dc86720701b4a87cc802e4e6c38d4d027d3d82461fe884f0850d0928f98106124c7e8b561ae63704f833c016fc1318b70d3859665860a19f508c2192e5bde3ff679dae40eb22900477c1b6b52f41898ef8bb0349ce84f7b6a6d0e6c4fc7a001a7147d0d4bcd32cf8ce53e09e3a228cd8e0ec2ad34 (by decide) h (by decide +kernel)
  have h:=go 3849 0x1c0a1146884e1d6163204f1209dd382a43e8009ec82ce88fbb053a88af1507369ff6b1b3d00019fea09cc35380ff200bf27fc176e7e60732754642bc1fe488757ed4946b0cb8dc8002fea02009c3f3e0479ffa6dd0f3002783ebccb14900405d6b299f9a198fbe65487f8c4c82000413c16f2a2cdc7a6401004b79999908eec8d92115326c889304f388c2d9a1383a1143ef252102d519186e21900680c4611d1e047b5a9762052ba5994824696bab0882be04622420bbf3e86ccac8ff04192a061c879790833d566cfb8a413da249d66e26427a9ae1b430f19a3ac44b0b864d417e710c93e8b009e09f5dd0d87f91f998d9ab5ac4c1809b1ac55549902567a9d884200847976ea7e521a1a04b6a4a3c3b1e7d005188475fbb492d58dae9191bafb52f48304f9d79cb189e8075182be41eab356b986501a11cf8ece74b0252e25b41a232d4a234a24587f9db348ee9e6d1817e1fd9c522bc64f011e81ec09ca017e736cea5b4d9ba20413188668c13720bf512b21280c7f92a52049b4de4b99701885431b4093270945442d62420190558478a8787b9d9ce284c0023cb848f8283322c546e7c23c4840734a5488d2d64514eb8924 (by decide) h (by decide +kernel)
  have h:=go 3977 0xdefc9d1a24e0664689cc017e245963727a640c6a46111004861117d504d409e12b942e2a315d664f0be64c922ea9128fb1f8e758740eff0aad22482bd77b284a8e5270e8c426722092586c94a1f200c751020194ce02bf4c05f808f3fc4d988d90ca002167c8d334306221e947809e6534664a013e4a332a43e109d902c8867d685409e171d420670d9d2a2bf42e15f16217cc87f97cd08c38bcea80600b44b7542efce40f76ec2c5aee6ce1843524b21c3662a0446c79b25093a21340325616b25ab70ec6ccc3be0e3362ba95224381f72a32041aa84f11b9d302a7d4ea43e188e8558f1ccc3a8b80a8cc50a0c363204f4d506942938ed23a42427c1fe0bf26857980282cf7ac18284429fa46384255361dec74bc8ea06c13c4a7dd9b1802d869c48e7a980ff3284a495170775ba3112f42640bb83e86ce0cf273c592979ca496c298941c0e28fa48940045c21c95be7d6751017c64007dea9db3dea3997730afcb63a1a36bccb0756a965e4c88c04f601da4e153aba50827862b027ad7874a9168f039f144b3ae33013e1021a272c0c250944ede5526e651d2d169b33a94ecb1ac09a9e0ca61b (by decide) h (by decide +kernel)
  have h:=go 4105 0xc54899ad625261483236149541c0274e600ff1f8064ac4bc17e1d99cd495808f270c023f0822e4445d7ce4e409004d36c60e766829e0f536f268bc17e19b4a32608023f3aaab3804092a482fc00e35140a727440809f306f82fc7ac9d4106f8002476b2b59871b4c267591a08b0c04f49c337335c05fad7910a0094c767737541def0460f94f98af241f091b1f2f4c19904f10813c4b14b2d2b6f4475baa1e02f3821a1a85813c00d83cd10cce008556d5e99821360af95ef4751496b81f0e99a8cc413e5189f15797a83e6c8bcc81b59d722120773b0d80c9549e8e4486cb405f8411854f809e26183d020ff26b8d9c9951d3ae0084fffd5f390f564092c740ff13b0786d013e0bac6ca866d44877c004b616b95b0510607c64e3a4073f8559112e6ae5ab9cdc567472458635ff952ccec983e1975a4a75e0aad31005e3a78102784c3bdeb566729d3204fbc36f25a564002ed7b62bb31013a6c2bc46634a59f1d070d08f0e84753a808f3059a18005865be6378288ea418e4e90886842a4e4331851f2ee74c082b4cc2ff4dc427257c9b60ff0028241d366a01c1ecf464080018fbca14033686890021428dcf67a8a4ed8349b45a42ff38e8010a54d713945 (by decide) h (by decide +kernel)
  have h:=go 4233 0x700021e2251a09b03ab885b5680a537638d3e13e363c6fc7e5f0a1d620ceb190006b14fa1a5e9a0732fca1b0b09f1c13789264b10760e9e1340c93fb6d979a027ce4899b716023c4aa8c6c70a148d14304f802ce99cda39420a790046f91d45b9ea4016fd11499982413e359542540a61349c7c7e21bcb1220012ec7dab5d9896a8cab924e9602fcb8ea46af6cf4a848c0a8000fe2feb33d1efa8f8c800b0354ba8dc53c7c6d531b06d15c64165e0a75424c82783817d7c8413c13dd3e7e9d032cbf864ac2db2e162424c79562948c14b368a0e9b2d832c8a663be4a9c8c13e4504c4617e366c2451a620326e2104f38a80024e8304665a7082cc50c7c1a399886ce6b4e988e5dc35a952084d58312225b167484e0c0104f8f96ce1cfd019f891f3f626cc00d624619e0084f82c53d1b95e081373ba478567382c13e183c82d22e38ef1782f1f04e9c9f1a407eb1597d8595a4027813c008f1ead68e1a6013c17ca4569a6b4a51454a65208f05200219e7f6a431df9f100158c74d26e6416b80cac3c488cdc09e698423662e354dc7468587b21071c80213f1c70671ba6113eaa08f69a0755271b2b50c1520847389058f195628902d2e921691813f605188399c0b3f00166c3251a999d1d44 (by decide) h (by decide +kernel)
  have h:=go 4361 0x480293404e6b935485996933f6ab3407a83290d172550df18a9e0008b22f3adb0cddfb03607f890005e2a3b2332e25861cf8e827c1bedd75552c7424660a714d4c86877548d84f8034c9d00a86d30e033c9c8642be2f86a16a2e02782fc9b859f3436c994a97774a66c0b70df80054d4236374d08f9926dce9719850a283fc408d7f68b49bf431764d8b9c8f9698003fea038b4373b3a149a4a3e0bf1da9a15a5783213e4d00168332281c8c2994405f802f2a971131fa0854d2fccc49411ec3eec52526a0f3128f13d0ca0070f553a6dc2fc2a258daaaefdc0a73729d0a756f079934017e1002a184632664b8c7ba0138fb8482780248b32302c34b04798b8cd4800e74f871665c0d827ce3b17d7c0a193f4015e1404f38e06020bebd541483a02d22c78c652aaeb490f4a65c090042d71da0b4ca00abc895e71869409e3aefdabc571c5288730010ce17d9cf4ece091316305364a5200478720920600b8b4e6806e1a90afb66ad23307a1a3e3e604f00521dd3a11ea1009f1a910f1e2d1e59b994417e008cf96ea5c9d99add0c8f8990c40b636eb480e4911b40ad6919bbb54c8278fb3326c3b1a14a3fb8f9902fc00a561ec04c13f25f09e52ee036661966a627210005e2ad8a33e7f1428e7027bbb9382f31 (by decide) h (by decide +kernel)
  have h:=go 4489 0x8d90d432eea681f4900013f562b4867676002e564ea366cc705114928ec264bc986879b1e295f8e9d10bc44c89218a52f10828013e0064cd3a1341422847c418f942119c83fc0104fdf1a044dd15c122620fe5ae69b7423419321210e7cc970c1d5c249009e4e8a8fa13e3ab6e642b56c751b5cc674c8b088dac8c252e04796d126aca8802e7c860bdc86a60e1249c212e6b50b468696860082785ec9c367e84febc529b1065849cca30002a73bce28f4d4b7c94663fa46621c599ab1d0ffd3d38eb88a3a17e232bd8d8e1c190171f6047a7cd823e482012a4b10278407244a56cf1b119900278540bf7b0cd4e158996dde6289437f8e7470784368010530702dd10d09636326370ea9829906270b55ad2a76299e627843c7947324658cc11e665df5c5262409e485cee28d42c426c3bf88bc3508149f180192b03b35d35ca34721f9a42d827f3567641cb9b152057a14b4149206b81cc62057a467e08f309066acb8d29208407797900ec66928e000b1b095fa609a033c46636443fd4e8a80d8171f106d0035090b79dea42990c887906cd3674c0278dd61272d44a4d941108f18818034c1feac57d19fa53a (by decide) h (by decide +kernel)
  have h:=go 4617 0x13003609c42e669f4a252151c2887492920614c819336541501bee432502ee742304e0df0d8a664bcb253648e8d95827c088c84940648d8b860d80232413426c039f3e228b9510973adc4652b37f32b4b0128d9d1c51fd855a206710214415a939ed8da49ae1a2d49015030e941f42da894680009a91d3cdc27c7a00211f478cfe04c54107ccd8a0064a804393e321dbf28c6c15f364c3e4ad7407d8b5762763904f86079f601dd28d08b3aa3a027a81fd09fd0948166405a5c6c26942e21a128b1a878e8c36c18a0c566a4df19620c49c8444c7589185574d38e1870c8c34a4f042cc288fb1b02aa5083409f020b0a28168f202fc0109f4ab9a46dd242be377f0640b0019005cdac48477cc0104f5bfa261aa3929a28c37c62a884f53878f8c73e8a4d0848e242b22737cc53e3e09f005853d355b9d15acb4a91ed0e9a27473aae6f3a5c071320b09f802e44e50fb53b15fa2548e9602ece21cca4c436b1d6ecd552bce019e20411f7a68be5bb4a90b04f05f839ea274058685f801a29db6a1823b9589c84f8b0b3e466650009e00827f0a37b5dc14a01dc3539287119a902b7217411b2f (by decide) h (by decide +kernel)
  have h:=go 4745 0x323440231d0a4005c0ac8f837243d0009e00136ab62e3813c1db38565e537fa42d86e6452c808e4a6a30bf1511bbfd5a88427c2e55894a09953731191813c1af20fb16007d381490100c04f1e724949c0050b5ea50dc3221957ed621291814c2578280639e0080882b5658233711f0d2bd884a89c010dfc3aebf9d8929210158746c4cf4bd58fa86b68ad1002fdd426512119766ab172b3217e43256a1b2b93216b04b6e841f304f84998b28468332832200b042eb868229c92943a09e600b6427c000b08ba6665866295fb2af35cc87821a9b04f0b66dd588004f10d4da25330430d845d093433f8748fa8e96827c011a1e77cd4e49853fcd491a8b5a54f975119a3f261f29783b4dd368419987d81a59a3353824848aaf62c0671482c4891ebf46e1e704f8766324e9dc32d0345c2d35261ce1421b2392a2004f93ea34b45f1d2ec9b5064c89bf733217c64f85845851216e0084f8a73d6fd21a7b390618811f6f6d330714f4e40f19d191818cacf4a4461942c5288cc09e0a12f425a04f6de4805f31836808ab7232121311528a292dc23a6ccc0011ffa886fae4fd13dd46c3a5f69ea17dc4ba139 (by decide) h (by decide +kernel)
  have h:=go 4873 0x1621424284fb1a0af811e0e14df3dad5141ffd918d903ac44b16270471bed5b4e474d868ec8477c9010e5b0e4c04725905b6cfb0e90b326acf01a30ff4d7ae4e80499304c9804f0ba0017eb1953723dc65147d2360b9208f0a185ecc834e96333a0658adf2d1d65e9ee2b3616185d3841884e6e1840fc752241367002366148f32a53a8ccd827338c684f926092709f209c04ca17093ca3a0e813ccc904670d3326706323624f459d6ab4b40ca7453ac190bb90a3301fcd21b4ae7d08174012b9908f0d1e74923e8e45e60f9af274bc916928608d159a4166aac231813c2640045df1eeb56351708dba7e83a5e40108fc86ae61ab1f248dc27417264c4777f3e940fd0ace038da3a23223913c1d1666d5ccb7f396a6002c563378ccbc05f881027ebc82126ed30002b48e28b52e03f8ceb0e82e92a7a3f9b4c6c99232e06c2757e231e009e593852d7b4d9e8d23849e8bc9f33013e6140d597aa6654c8661bf18a2c74c4bc00b064602fc6cd8aa42a300144d98caccc8005eb8b212eeccf4ca3995475795b8a484a1d610f900400147ac9d061016825a17448cd0cdb648f8a071d3605f80b9ef5bfd902544 (by decide) h (by decide +kernel)
  have h:=go 5001 0x6a13213e30279f393bb93695a4a6b46761496acac7d31ae6b75ce95c993e28221373a128070195dceda56849b443a8991504c813e38020fc94239c8d62d3a8e13272d55f104d9b004f48f364e541084ea279909f2392d9c90523e09f2060a4efae36c800bf0015b077b2d4ecd4c8646087aa1faf15d78d69f9837d3baf0940c5b891715259a2d510b41366c63765865900802e5383dd9fc53a2088342369369b01908788c43daf1f3612b482acc412849cf6a4e83896121897b80c444e07edd0805e8f9902fcc854e04f703435e730cb872e256013e6126933d652519874d85500840a4642626194cd084067005c993bb6d4dc13e432443648367270458c86c1226b50c50d899843f0991b0479005ee34c57727e6720d04f3827c09e11f0a1bd1a882543a801bd2d5d05dfa63802eb4fef18e4d4802f1530483563626999670042fd20757ecd484a32fd68f900105ab0ca2a19c0b41d08d42365c09f020004f3bb7f0b4bca6195c5a420050278bf68e928f5a90d5ccda2f0c0e400427fbe70c053c745331083f424994a547587009e3413209e5938ea190df1f00751a659e5e890bd526c13c011b33a272c15666e9940142e43a1470d283119d651306c2d3a (by decide) h (by decide +kernel)
  have h:=go 5129 0xe009c8c85e9c9a1c424442e41d00ece9598760282b233150d8bab884b92146404e4ca00051e946e660f66a164a304a8da3d992c02b4faec488c0131d7f209619b86631a7c44434789c1521b1571592c86e56dc4b8c609b04f0f1c7520018424a8262a304a81828c409e615395e2a22f04577b553969e03818c6f35ead8678706f84c37e43e3211f200a92cc2311050c91609e853e52999328ab94fba5c46c7c401461b0559c75f3e884d3cf520f102787c806ac2f043c36857c6cb8c1d2362ab4d862002f6cc227f7668912911531d5a9a91724e9a94421029444359320304c015cb0273b735209e7293d1023341953fc9a9628083065869c80209f0c526ed9c564a03f99121c0bf73e4e1474b8aeabc4a880c1f874292279a8db110ee559a9730c8459c31a4617e4740258518e9808f0a1005d264653578247d1453e00aab18def90427c9ac1620be89f29330496b07a131698b330bf011e3fdd42e63c30037b1056fdcb1c93d0324e3c00c209a2765a4a6401294626264cc2f0456b154c88527a6460b0d0cf4072be8fc3513c58d90f0d94900c936daa465c6c18080df2f2529bde978966c300800dca33513d34 (by decide) h (by decide +kernel)
  have h:=go 5257 0x1d0ad36c4004f00423c28eb3d370f50eb2f1443427d0165441c3435d5508badca11c3002324c3e353704f58e1918f4f2fd7a2b15e6dc09e6a2b85284d5fb43c1d9d706809f1ca6648c13e3598ca261b5e2a539bc7cc809e418b9d263802682ccb9a989a8ba108e00678380a889929f88f935cf2fd38e43d199a40088d0616f4e6c1910994f15d919b382a6c53dfd0cd567cbc8a6c85432c60600855adf26a603da9ec5b5449d35333058c2124100142ad059998963d474b5995c8ce482fc224c064af8c49c02693e56792cf9b8618349e951eac2d69f36331e13ec1d80d69a80d89e6617c2eebc4bc6ced187ad1e11e17d11d2f4a212991d26c98e3b717530061d71d8d5275492e992f0931e4ac4888b9df7af09f17917d1125e444303285c182652d79b3929bb80b3ac014b85d2e6eec0ccae0002653cef22fcd410faca5e4223ae42e68ca9702c7a4aa33f9f5a742387bf5a54e99350010bfab9361edc44d1f50092103bcf9365e033c0029d09dd3ba250df2f9990bf32580b06d8649a130bf188150d9d800ba8c9aa46e64700145db244ed8e786002832d905999075da69d884df99460d9c0140de6ac6a6440043686f16613e3d2023c23e20200827a379be6d439c90a88008b09add725c00291ef1bc1c135 (by decide) h (by decide +kernel)
  have h:=go 5385 0x22f2b4a09e45e32740bf3bc899312d1c1769d1c763391b83fc56827c20738666284250609f3ab4d973993951eca4e6253606f36864e747c86fc92990184c914c28447c95fc8a554815f10e09d59783b18c9c1f0c0e646ef1156481d7049056488c11b04f0056a5fc0334d0c78fd221090044d24a6664e4246241e6b94a4f5e851a2583ca4a48417e92dbc53863367a64cf93638002c36657d0f4cc827d1b29d2609f0002783f36826e86119d86944103a6809f382663a502b4731598f99312404822c00a379e1b8bd6436e5669587892ea6c13d4831d09f239064f1d1b23203af2f0980005793a2ce06e7272634156410d3e622b19d38011e42616766746d6d0e62d44222ee42b700c97013c48ee3e4c6182c27819a31e69bad18c3e10257eb47ce04d260067c333e47692087a58f1f25214d21403e70df0db32c9914f1f11ef4d8c23ecca637b1109a10644a113ae44a6c005d911465a9710012585b7ab93310016efbeb76a6670df48f84002fcea180a9d149d198e0604f5e1db58b8295516267e55a2b3104f0c260c008c901dece19d0582d7939010043cb28233d33 (by decide) h (by decide +kernel)
  have h:=go 5513 0x13c89a37d0265c74708f3e5baf29121e2beebf4e86611f020e83c38d68278bc3a836c6057903d2bb52f91b5e300597b4941bb3408faa066f71a5e43132e579092d0011e43bcb33108234400601cf87c6c1ea32a507987cd023d5cf364231c26e52e6cad0813da248027c11e05f839caf4eebb956615634ff1284609e72291faa1183c70c32752605004f258afe8bcbc3305b4e56775fd2c64373b86ae8c20305f981a0c8cb89466109bd3b466a4462605617e2d0b0d0d1f78a9d6ec7ec8e320b2680cb0278948632b3d362526befa16c0b274cc9a6641a6d9d626a193a68c6cce08f2d283e5b5168029d1c90199d25a848fc64ccc59c239c3a0c3ede6f3846c2b7ba8df25994c5e002c72c25ecc2fc78ed5dd4204f8ac27cc9004d181684e510e4427c748176d746c3a3c58eb0d3e354705da94bdc42840029ae8c499971905f827d016f8a4f43326c291e54d93d5a712883c3be5db1b2f02780136be5303b3c001486c5c05ac93815b9e846832343423de02ac2cd239a48190a841512bcf41436844aed9b75a7a08f076d30b4ac46359ea7ba72e209f08b2abe0297e7321a20be6c3fcc0e8e467c12073a81d (by decide) h (by decide +kernel)
  have h:=go 5641 0x4f0201f6a1d1641a92f16c14930160c5ad35c47ce819e38198b14c7c0828a0027d3e575a9703be9b667325473799c95946c74dc374da5644209f0057dccfa03b3d0c7a00f1b5adf41d4004f80ff0478a91b064de7bed69984308b939002fc5bb36445622a30024c49367582985799bcc53250c8d33a51d248190151190989005379cd7b32f13f04f911a1ad5322a0ccaab3ace5c22c846c974164a480a466a314a69c07c0f210658919018ca17208f4de6e4e56002e50f517379bf328829fad85fad784a4ec30043449566662e7427d424cb17023cd07884af973749d87443642286138407c68987826cac8c15a12b2221204f0c98025bd6a149eb8e582836293b325a09e1369a9c13c31d3bd2e13e37b625283f60b18cf69494827cdc78e28acc84fa8663a6c3f871f4070eb760da102a24da71f2a70741ee6d823c761ccb06ad2c3909b000b14c8490943370c99ad591e93f2ac651881c31558f1a73e7268d99b61d3473ca180b9b30178b3fa86646302726cfd4e6a44c83ab4da968695a03ddce630698f9c3ef8cb00513660c5bb47047836268c9880209f28ba7827611e4a1e8a91fadf8d09a92024afe13a37c2a29362464be0bc8804fb5079f26 (by decide) h (by decide +kernel)
  have h:=go 5769 0x9f13f9a713a643016cd8d02fd6080139e9f74e84609f21c38619b6e6bffc1ca73d20029349ed9b9342f794940f8325e4701b023c372367009f668974e058c9a9a369a0326064973c847d1199960085fd9a0fbe3115603606020b5ddd88cf0c03fc1ce2f0f69eed1013e604324260084f8e505036f5be8fa9013c0107c41a68c10af2610cc1c295342140bad4c4ed598655ae992a588ad2943e04f0e5aa2929700ff0854e6511f49c27c6200237f19131663d3d00051df6d45a98827c017daa0b466745376b25111013cc2173a24da227690988be86c27c08eb467410f5c04d827bba83a887000af86a2ef7b93d6a214eabdc40eb8e871ffc950f94109f4621b46b228a525616c16870c984fa599325a694fa3000b815a700bf1449b0a04ff35f970ddad30f39f72b4532646e1067c6dae46413c22464d027e64484b74626a04f02004f214220b12d465734ee8488129c848bb29c33c1606b83bc247ea5f56a027020f05619d18e9c01501abcad793c4a74b1f2051a2ac58d5a766713209eb6a742704837e757d5b993539dc74d90c8278b6a27d38018c94c82780217f531c3c66ac06ceb45240de7a1d5ea7e84cea24db0186c13c0cb3e2d523004b71c75665e6604f6076094bc8fb63a19e26 (by decide) h (by decide +kernel)
  have h:=go 5897 0x16c7c4ad0c6c894e5d320f80004f99f997239522b91f55858ed19a860775d8d802791e7b2ad08e20f1b2264a011e0d76232623e91b08b240b5cd8026f253013f82fef498b234da093015d0b5e4c9549b2459d0971801b6dbc4042a4b3f200bb3098accb80ad00ca51ced09bb20ff95e631c664e4cc9840123435564208f047827c500083a256caddfc6ccd4bebdad04f15a84b0056fe0963f82842e44b293949b3111f4a125e5d098800d700e8278b571a64772992bc79e90a5815a9f4342410c8f1190bf6fa8da525acda39ca0e983249104f10263e88d82b10981000afabb05819b06c11a8260088f9ba350587e8464765a53bc96539d13ca26a91f6dc8ce4859e32326bd27c04f1bb7484fc12e929585cc862cdad82b6625300a0e94e4640043176eadcbcb2081daf377c69cf00e1cf827cda2e382726c680ec659c0a13e4fc0a055e3ada225ed4c7b7a13337c4c921e17e304fd78942526cb885a650323ce8b1e65b8bf564b19cc14e1207004f5095094a409e00b9f8c94c6e1faa04d1fc33e54243e4280267d75f78a2a70411e07a5c496a9fa6669c60509f8a8f165a7d7367e5d132bd32a50226321be21b8ee6280618f215027902d14aca8806 (by decide) h (by decide +kernel)
  have h:=go 6025 0x438b361feab807cec4c16844abb1a5362a46c12b08886d21cc168bba74f08334714bc18d999906d7a127f1604fc8726e2d0b4879d467c9b478ce65109ff0d4a3a0bf0fe1485150eb5c8c33dc616c2d436c05c420e28f8278f8f3c9d42ad6aa4d083f41ccbc9011e4016411623e5e4a3b46fd0b9193f10d3b300027bc72d1999c96928095b12148a6b189002708c8c74845b8a31e513cd800af3fa9c1da48789f7cb423cc5e1ee323470ad5b1b080eb82b0857b6a8483e7c9f44c1f4a0278029000ba9ab8f8d674ffb1a7517b013ec999b2769cdd18278531ed4a08472b9d61f77045918e09930263da7dc10985297271f48ab1a8c7813c0ec642bdcc9b9042a1558278b4c17e4ff9b26188bb04c48973acfa02d509e1533a92672b1d58d8cd8684909b09f79f48b39200827a4cecedb93c5174895820260064a4fc437345c3c14fef0625e0df04f86d9ce4063242a26c48c1e172d31806d1590897a1d1e781f2f0178da97fc421fe3c20df21424c8d360e938dfa7596942848b710f920112211e712047c025a244c286057270d83887213030016c5506223d71ea8e350b0e1979a8de73192f (by decide) h (by decide +kernel)
  have h:=go 6153 0x74a2a21188c831b955a421cee10ba8cd97255c7d2d2cb3e6408f071f566c01b5f44d94ad684b80030dd8986b932320bf36273e56c951b055fab46270013cc0174d84028ed0c0b19d15f3e26213a04f3019ed1396bec78949428e95fb4ca41c43c644489401bf32943fb1bc59b432699509c46f2233805f81009f00179568f06a1e880228c13ccef8852263aa44802e3042071c1392a9ba19784ea303d3f094dccd4a66a4682790f0058a4948a41918e4278e11f1eb3e625675f2bac3ea33590b1556305a5618f00457cce4d3877ac98e00aca546e8e46fc80425813c00d16fb930f5ca073023a286738904ecb56cc809e0a013e00b5474615a9d813c3abfe6c27c6c039907c6d22d17327443c6330788f80037ff5a2c0ce95ccb10009f27c9962b255ae4e883b139c54da4809e71234e6611ddab450e293291b8bd2f35443a0f979086074328bc13c640b303220e9c94cc23ce4d2ea30b0c010bfe20a9f1a9d9c041fd03a13e09adacbd0498959323a00177f0005b7310cda51a110a78a9b00237f7789aa20e9100217e6de0244769404f72e73f47cb9b3c14d0819e27ace87c48de714a404136cf86273139b013c80213e5897193779a06574e2427c6e4ea532027813c01125b87297e9653a9b04f10573cb4fc17e0e (by decide) h (by decide +kernel)
  have h:=go 6281 0x1802f509b0b32f2df99128e827c7b1084290c9c018119ac5a031e9c19cac46ca494860a39f6072709f0df939080278406aafd2828dca5360c80c0974d82d08809e00084c9708b73e27a93e2eb809b0520cd2c4d2751c00067a82d660d5c7a96532ce1d18f3005cb54634b7e867633b91caacd86f841027825223e04f51412948ca88d2103fce4f70eb1610e2e801b293f1aaf71d3406a23d5d4fcc4e724a77423b836589fcf365a11047cf9d3613e5418a34733ae8df5e898b02b5282b8d1998589a0ff00225f4de6a94660904f80289a4c286e764e008594e234e7c64cb82fcb86600b83ba65239b57329880209f8efd39668ec00423cd03b12b73a0a78d6332aca827e422917e7eac3ec909b1802ac14905a980c067b162444c10c0167bacc60e49678000986d8705cbc39a14930acc750642e5e52c9b614bc153262f254d04f840009f1392e62e5281fe42dccd939386d3e3404f00447ee1e9d24ed1cca39ed78279176b3e8a6700413c91c26637416e1ec853d7ee84d9064d46081c46c6a73802ce06c941bf641009e1c493a149082417e2990dab6c27e9d100c265a4211f712724b3ea85d466d8cc39880888c900cbecb6564a7495a32b0a950903c27cc398b4284ecef83992e (by decide) h (by decide +kernel)
  have h:=go 6409 0x1d4d803a101329dd324a9da02549027b547a8d316813ca7c8fa3833e748dcbb0e467466043b9e70c4484109d0a761f61b18f99707369c5e8e89bba99f080e4c4be1dcc4b15332850da64d9f6000cf692cdd40fd54ce008fcb984cef1a820cf711ca1251fdcc86070509899ce044e0ff002a31ec103d422f2209e7011e71a81c56aabc85900027d18cc7eef500e02338f137a8192a3b953e63ab4959a87208f0c1f85b4aaf75253348a1901802c194e2536566002ebe18ae66684c94ea00b47d384fbb49524190589ae46c61608225abd325a387923002b4d6c60d51c23c15e08f43b73e7a013c005919b5a5b94160b02284eeac23c76196faa91d06f9c62b6139682fc09e01f60cd9b608f0df8d88fcf964f84a70d6008c25a897e8a884c6a1d0bf0509d03229ec26f09cecfdc0fddd0d85a0d93200027a1019a46ee5101f137cb144e6de0712811016e9f8068c16646411eafa0e9522266d888971207ae1566fa25842fbcc947c26f1b8ca19b8329f08f05467d2b4f6203e54678702788aa6a32d42be008d839b69c9e9100cb34cb4da4a3da34b2419e0369b28468474e51906bcd9f5d36c9b579099a37318ac8a748cd47166413c802c9cf276d5413d8094eb799d32027833010a72c (by decide) h (by decide +kernel)
  have h:=go 6537 0x4c1839d07d64824629e840b233e33307f86904909608f2109518d0c755009e1802e47d52f3e24a5827911a1ae55b86b34324b0ca237b422344e42f8c2b247cec89508f1f9448ea29a21f882f23027827c613ea5481328ebe69b44f50f9713102391d9e38df9e033dd252858a477e6400581e54ad500c0a9278ea6a89b2d45cf3e800aecadc8668e3d7c42303fd0c85f957dff2f410d605a18c49820c932da9ec7cd007c8f86e49d2e3305a9d5c15a74380bf508e3f53d366e2be48e966a4ac27e504629ca0ce11e0ac545c0b2f420de4362e6401705b5c651e9d0310b956b37354e740bc4c4c1da1138d813c0108f24d9935aa221c47b4a3c00c088651c7cc8a22a620929f8ba033c01749de26373d074c84e066274c9e90793d8ecd97add87d497c674e6c09f0815300597aef2b6e4f6651809e0e22120c8c880283c91e9ab1a16c59d6252e4549c000451b277b708f1e12a71932932161b1629f1b0278dcaa7d8a8eef545ab2227016c17e0023bfe51132dba531a403e03c6613ab6ebc29098266d878e65e6042ce5cf9b9c0eef47372a84d4d7064404c425a2a10c830727258d31e12609244948a0250da19d413e28 (by decide) h (by decide +kernel)
  have h:=go 6665 0x268b9b11f12911effe579210c001fe18fe2c667c628d9a9d11a5804f2e30396bd2c86d0ca3fc3ac3a585ca46e5e3660e258c6114a058e34d42df979d3110d3929620274bbad1909518995649884c4355c34e934c84d195a6427c8a9e539daaf4c82c15e815e12b717013c8136ce151a00b1b7533772964a3d759b21597040170e33ecd4c4e6331642424e6b71e9c8c016cdb236c94b13a05f951b71185611a2691f4f52135704fb6e85271998e8036fe942fdba6046824cde36300bf2424d91060057202e6ccc64c4d25e21b608f23e7227e951f03ae4336869b57f5292a0ea4dce10e12097c3e9cc460018aa8d88cb2c93a8708131c5342515835b1498a0946c62a1cd994262a9d1b0eecca2d3f69931b489498900108f5c1911333b4c91960085fa38fe4c1da886fc17e00b552a9e1efd354e0361c1c6c55f270294dbf5e586a6141622e0e1c6ca8a7d67faaa48484f900ea4fa3188004781a3fd29584f853ce3ce84c4810813c2f0af2c4c023c3729c8eb66ccca19bda68cb911b6b3307d240303613e60a0002e6d27c665ac0163487dc9b995e8294d05783fc80213e35d92a5b72579f586413de064857e69f4e2708623ec08658d8e6554362c0520bf38663cf0f31 (by decide) h (by decide +kernel)
  have h:=go 6793 0xad37538e023c005f68018ee4928c002d8c03819924251a315e6064edc071d3733d38a1725199340278dcd68daef3a7640004fa1928bed744a31e863a864827c0146b096b1c9f89896e5b48e7466cbb71095a400029f6814e5e9904e4809cb90109a19d9ab08484c804f04f8900e0b70aab260e5190436413e600847a66d700d52c09e422d419b600a579a6ccd231017e679bb69cc408f039e894a00d049d1a04f8016aeba333a449152a61ddb9285f97611f3d0c4b93613e2808c80ab42fc56702a9896a906d8c66d1d0b6946b8e7815a727023e1264c9cc0a384456626e24bc8482790055bd296ce520256bb4988df0d9b8508c847805c24a32005f9813c23e2b7988a10ff397ba94f8986646fc5f5cf97927530e2ffde2bea69b366d64778846c27c6ec15dcd8d0679a7f08c94b4573a96464b08007c8ec699b99827c82fcd28a884e468fe85871198e7fdd96920a08f5e635b4211787f934e1a3ce419b2a000afd7be52fcc8303847c3a04f02790f13643ae004c67ab6ca1a6047c13e1b3621904f00413e28381b6aae04c15d8d91013d0b7da527013e04f1427e6b4e884121899b4308db62343809f53979eb42d750973a957ac426e005 (by decide) h (by decide +kernel)
  have h:=go 6921 0x1c0149e1bb599901040c96f528e231a8d1d0343256434c1a57e73260800049d0be3365e789394ea6344c7c064fc79b9d40104fa5302024fd5007c3191a0f669da12463ccb8be89d0df1b009f45b1944c724190e8f03fd6b88fb9eee48d04027827d2399d3230a784d66c99cc55102a49019e165da212a04f2009b99542cd1bcca68000d455f2b52f2009b9a03acce90d0a28489e64653f2cfb0d20429361270936c4fd0a8ce8200b317c557304e013e05458538a14f9f811eb22709f161c0f71943c537a36c38439e8fb0f004f1d08e07003eb0b3aa1f9c2923f43443365c027c017f0a2233768002fc965ad39529dc14a874316c1926c325a5e96a301d04fa98e68ebc49087e09f083891a71702fc0080eb3b19d8fe9a9530029f1a232573a9e864f400413dfab8e2650d0023e815bb2b9b4675292043199162586b858008dc3c2fe7bebe651017e75c740159796249f40fa7c2fc4d66534c11ee7b324a4e6aba49c8c002e864f46609e3a04ee754dd7a952b8ca290ec6d2b9ed1a0d43fcbec453b15a704c82c662fa2341102fc38a73e4c8fa9b09f2360c25e80255e6c57c010813cf59a70d04ca1f81b2b027840348d509343260c (by decide) h (by decide +kernel)
  have h:=go 7049 0x1a451d258c6a7322ce0d9ee7b253004fb7c46d128d288a30ea1b2f0e783dd520da1d3804f64533e09e4bae09d28e1059004d84ed135663712e9948139acd9ab00027e979f8c6f1e91d4f0279802ebd52086e7e09e009e303fc5c9d001c78523c705f997c888f5b86d0c823c00e1b10ed6e7a2659b186c85047884801c4a5251e381d49468004c2177a66c6245e6c746ce4956e080430401d64626727c1284600013ecefaff370f1cea70004d6a62c6a181966971726085cc73e09e54362467ed98c7c00832e310029313db3e3c639988ebdcc583355d918910b9ccbb5b03ab479e1c48804a46c54600847a0a567941150d9787a543a42da7c1b23a875b90a3057dd92c252707f9a49e14ab4c74f8c866427cff012504f23827c802c45bea7b73f0ca1904f002bc2c84cd28c00f29affcbc8a721b21b40119937ecd50c63ae1ab409f17870527cf01f1526c34b9b6438129d3a21d0802a0d95f0d434330724d8e800b08564ccef9b3ac8c60bf028cc5a7d0d060b41ecaa42b5e88a8c400027a6179a9902fd01613e62b332f311590ac98ca1738073511492813ced0262dfabb23435c6e74520c878e08509c6363477f44849f4ca3813c01b4aa42b (by decide) h (by decide +kernel)
  have h:=go 7177 0x802eee027172600bf0cec94aa4bc13eb2e4ea26566194cf708f98a590c8a7866bf14dc193ea44a329caac8c7be2848088043c8501622084308a90454f000413c6378dd7bf3e053dfdd590a8086d96c6c4a4547254b08f800308cc373a7660ff04738f950658112c61e54702784c9ec1d640119befb2af530241204f3320ff131ccd45e57242366c601c0278038c919a29310a8c0d980328c85fa48034acf40b01b4ad220bd603575251d343d1e1fe55ff4266542c3630d9c3211e00bfa0e559cae5ad1df9d088f89408a40f83a4c00e7608f435350fab009c04f1699c33a2558025e8ef0fa6023c07f802b0f81c19a40416c9b5617e2f22c242ad804cb8c20a274108d8e952cc84f8c0a7aff182da2ac2d2510a29a742f00108f480b562bb3c31d14dbbfab509a827cfc3446916013d23b7ead1e4327c6022c4d99fca90a2b09b3669b591aa043e5ee00b9128efdaf0c811a5023e00867c7899eb2f52415a75196f7a10d084827801c78b31a47a9266fdd5a62d55284ec9c265a73e6c3fc72a9dab45a401f8ba00b8337f92245490278a7255d6969ba4cb4800db31a1d9104f62553e827c8419987d0056b12aef72900cb728c6c52a2d2918900da8db87034e1745e4202855271d (by decide) h (by decide +kernel)
  have h:=go 7305 0x26886c13ce1a8f9c023c305f8840c09e06125fd5652bd64f9b98a566c1bc0f569c0267c7c6409e109904fa1c8605b1823684023c017d74ba807454504f860bf2242e98d8010573bbcd50813efd1649c27c6a62bc610b9883e68604f0900023248405ab234f4bef0f92fe246a8f88520e90b120012db64b1e619a9223f54e3c04f20581c8cac23e47c0364a4a75b28c7c3922f0d84250e32e4b97b2b357721905c59f5a666600b6abd896668f8d4c13e21372d2d18eb3129a46b495c6a246c0f827da895a98e64d423ebb162962181453a3874c3896bbe6cc5d746432f6eab3205f802ed5734ae4140516e2161c28221be34fb2abd8f83a48211a3001402fabf97a6e35066c2fc89c09e7f9f75303a8f9f9dff46847426529560bc1d32208f394cd9290e00b99f735cd88e84a3aa4274407005ca8df9f6bfc5ba54d119002509567cc809e1ac1b62614f184ada567752761140084e40507c6427c482e2ec8fe14c971624cb99db84af37260084109c19c9a89f9d479ff8c4c41e574d3103f742721cd059d1d013e09f3ac0845e7611f1c0cc3eca8c53f9a988719b65f2c4204f8fc09e73827c904a3a4687092d0c809e26 (by decide) h (by decide +kernel)
  have h:=go 7433 0x13c13ae8413d4278469464017ca6bde1b9b11d091d1b0a7802a9b35e13b11f24811e0e167c3fc0101d47200e6588bc99397f213868c97815f4de474943bed6b67c905ef3617e00867d709da1ddad960d93f8fa368c413e04dbb94958df8e03ba7e04c7c2fc94600867a79e9e65c14101c443db1d78a66ef10fa89810ca138845bc3254e06f2536200a0f58c6b5c538698174f054913ada19483004c611159bb1ab7669f74967cf0b3a84071322be3fc8eb1d130426fb3a1bef03b428f48406637dba4a827238e46c5dca485756c4a1ac32c09e253027b8627cacb899011f61e40130089d9d7e6653c635ad2104780115e606662b7fa5502094da64cf948e5074e8e013c53526565449eca15aff6b327045d0c3edfd21d35726209468128aaeac49019e0015b2dfcd6de25a7523b58d833f26a5c7cca29aa3208cdb028cd4a44413c822352bfea9e1d0e9a907b264074e15f004ddd76e5b9f88f91e1e05f8b4a0885f8e99d29ce144d935609e2a09f1894d8e5190d890058f379ff1d9b800b4abee31a80b1943304533e8789c1d311391911428c41a4c1e413a04794546cede529257f5e7c2fc7a00013f3a80176a43f194d20588a8738e96a0f61f2c3a84a644361b460f08faba4e4af2b41f19711df7bad38 (by decide) h (by decide +kernel)
  have h:=go 7561 0x9158c6413ce1864f0eacfa7dd0f2a0c783bca4af2c0604f0a9cc14c7c04252a70e990748b0b68c465c4d3f3633264acfa3360538d95a37e6c3353f536331d47240e604d88d8ab81793b1bb4d2646b275874a815ef93345252c2fcea009bca0199ca333f5cc15edd9df567c5c7368d79130595af5468a473de46bd036c6241e1db5e9c67a832805b386409f13013c0104fd5108b3f434b2104808f0044fd76e5cb6a8c1f5834a13e29209f321f4d948af800aff8245668a0cfa812d431a91f2628da2573256601de0bc8441b3a5a70d023d89ccf179d009e5cf542b0d0d1f4308560fb310986a86d874c893b69788fbea19f46047c82943ed13425302027ef85c96ddb2d05dbda062e274a8c752217a1abb3287c25802f82d1219c50f34ea824c86c5c5e44ac88f99004d05c48a726c7033fd3d09d6f7d39a30043b83073569567d149a8a470b1c847b06d10879f3d79f0e94b4f09980294ccb58d4e009e01fa29f2a2e383226886d59a966a6c0097196ac13474b6e463ec6c78278d837942343a0128e80104f066936d1ea904f86fd52ab939a1c13e486457f934b4812a449acc0d697902784480232a0782de0e59f4604f9c239f243f7186af12f9b34 (by decide) h (by decide +kernel)
  have h:=go 7689 0x31567c27c19e708f90c9026a16979380002284675d981862e10cd1a56641a1a1ad645e04a7e8064ae64d69107fab35fe5ab479c13050984e44053c207e3db154d0950989842abd4fa189e1060c868d7d198054b328dfc64a640a72643fce62d042c72138a6e8cd805f9850810235b9755a4a66709c4204804f3090acf3a13b14559a304f93246451afe59036ea40b604209f994600ff566708312d3f762a9764b129a8c4a6e60cc9c1665c8413f1db192122763908eb5c5440162fdf9100e3a602bc00427d807f418ed24cbe872d9d7aa33660b1003c14db893ec869db9b1543aed128c88f639d181e3005ac72688a413836173a431247004ae9bad48279cb350a0103628e564404f009e1d047802fec741cbc140248c0284c54cd193c20008fc61e12b3385dca75eaf3a2ea1d403137d94e0204539c82a2c44c0162bc5a666c59db0a5401be552618bd5e0c9f9799a8e7786cb409e2728e84f8fe6854a58001fc07b96e5c600b85778c76e1b1165145582b0d9a013c081ad0a3a71f22a01b15f12a01a080a939f61b0af9708d0a28396dbd0a81e56390509c31f57351d2f0278fc4ca4ce7421fe48 (by decide) h (by decide +kernel)
  have h:=go 7817 0x9d20464987e159ebf214e04e7c62d200c85262e25e69f19246c320c80a3d08e0226cc4e493c0fce6cd99813c01700d2fc377cc409d54eea13213e266d263e42d36684a750977e643fd6e59252ad442a200890237a225804dec52264126056b2693cd92119b104089e8ce2787e74154e6b4e40823c3228664ac11013a99a05529b998091f5e987cc4b0884fa900ca327be5d1a60993cbce9e88a8a5d27c366adcd32070e4fc58194102dacf566f0a84d813e04f03a6976420041afb1a6688013c020b46500d58c8b1802fb06a519982235c012e689f59b90490516cfec42a0279c398db0949a86a2a4209e270278ce9108278cb02c13cc010ffb9391e672aa72f623238b68ba0095f457a27a880c5ce800d743c73108e981f1f254b8a474cd1a86593806c2e02e641b1c159e7522c23cc6609f6c5c41311eea52a30def9a7edb54264095d24ac7c17e0d4ca7ca159ec8413ccd44f9d80dd4eacbac1f330041c0dca506b8e988444ee3e100665e88a539403fd4b5364492c8c83040000fb774cc23c79a2427d2c1cf861044413c4b09d3125b4d88f9fdba4a7641e44518c4dc64dd57a64007bf2fd59ec52d1ab9813c854344a0d8d98004230aeb54ba4ea2248023e6b21a7217e43 (by decide) h (by decide +kernel)
  have h:=go 7945 0xf704e8383618904f844a8b4642fffe326a101009f05faa6e42735045d10b4a5c6cc821bb6a5b68c978194209f7c10e94dce6c908ca6b39c603549ae63e741ca47d8e4344a8dcbfa82a42bc6a7365591910cb71348c1b3004ab0ec35b98813cb6ad4273778ea647334f3eb5d8b4a6656cba3219c6d1918163acaea29909c7ac550012034fa96e84462203e38b7c07e0ed3ac190c80027f70394ff7a8461bf22333e1512b7ba7c1d8c9830566c6773202780553a9cd31849c27c500105425ea00125678c09d36e2574b19397097385945f6842fcfec64e0edc36827d87b9d3a526d3609e2401e2bf0c4243591904f290b30047a3e3203b3e660cf32f1142491a787f2fd4c11e002c113384ced0152a8f2d16e9b320478e61c8cbe13a76544ca850f09546d059ce4e6408f00c39164660638586ca62a5804f15299448a191a8c6c4d8bb52d519466a04c9b150807b4a88b18421c82fcce06669f2f5490a95b1a54b8e09f204f11a9a690a7903eb266505afc6531cc7c0b4e0180989daa2e3c663faed9d3f30df81e51f6080e9e813cc0ea0fa21b9428480733a7f5cd971cbbb67565c4cf88f9149c73609e78d769cf0c33098b805235280c992f0085492841a (by decide) h (by decide +kernel)
  have h:=go 8073 0x27c98e06922230ca267b35626c6ea8eb0d22b53b0b7368b4152ed856c4a5516215278bb646271fc84e9d7265c6ed992e3e8d14b6d8b8549c809f0685fa21e5e899494f24015efe9dca90ce8fd03680151fa68edd1188e643fc30f4d9b930146fcb423040fb31b104f88110aaa5b23b430cfbe9413c4e1c1036ae9f194ac990832a2208bc804bb5420407f9b76b48813cce638947c53c7a10be86c54f1af023ec54d3c3f14bf6464b9041c9d1a027981f88c985559d1e7a9097827c1da0a52704f30c68c8a2e7a1eded0d59bdcc4630f81ef68c1b224b210ff359e8d9e96d0c847956bea74208ea81c016da09de7766c40109fb7c8efdaca473ea07209052ea11bf0c64eeb508e196d399493b86b0ed4fa812137042e6a98a5325ee58c3832d026b129f14cd9655900278ea6246bcb41d4988067828fefee7e9a608f14b24f95297e08daaf554a6c3d6284b7193660638192316763a6808f6918705e58a5c4ea24de0a704f212e22e378f6d5e647abcea0998c9705406d0c0d8c9b1726f9905850664400d55dbe353829a67ab87c006760f1eb7490c4d3e85109e50c87f82fc00e9f4aad3e1b0023dbfc363572674f413e40ec284a098665cc00deaf01cc20b95009ebd288b6210881ad4a (by decide) h (by decide +kernel)
  have h:=go 8201 0x34cea3276c7e8106d158006158c229bd36604e1012b009400bc5e3416dd287603755152632f58a8c8636c7d87437e1ae0c90c93672b5d32004860b8d55051c13e806aaab48c10464fa667132624688f1387fa5d61f41081809e10d3211a0a91f338c6dc64057c1c81c27ceaf4410bf0049eb7be6609e440004b0d433b504d8eaea872bc9013e165419687f8e071bc463264590552400c666c5c00056be1bf5b998a618d523c40100837d548f272747c3246c2f3082811e612027ba01d097353e763b4a128278140c9d07dc822c4840019e761fac132027a99488c2811f0551b46bbb367609f1022648c9c264440a9388508d3bc90d9807f39f08f04c15751f02fa82735380009f2c575643b40121991c113a13027d804297edc949c827cbbb619785f8e45ed9d1e21e8af3604e7752b12406528db0e827c009c7c3179ea3f04f800e0fef935edd329628f9ea736e0129b00de61f0111b09f1e1c005bf2ae843963b2533395a5279192b875282adafad1e4263423c3ec34fa2562147d524f53a365e8288eb8024bf6ab334550207662d04e0b7b32300bf02062f1b0c0968e7713a91c30279c0cd1d2e (by decide) h (by decide +kernel)
  exact h

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
lemma rows_66_1 (hv : Odd v) (h : 1357 ≤ v)
    (hk : 0 < k) (hs : 0 < s) (hf : A*B+1 = 36893488147419103232*v)
    (hb : 2*(k*v^2) < B) (hr : k*v^2*A = s*B^2+1) :
    8013 ≤ v := by
  have go := fun i w ho hi =>
    row_interval 36893488147419103232 i w 6 32 hv ho hi hk hs hf hb hr
  have h:=go 1357 0x29e608f1e5bb4e7216101f438305d7b5391105fac511f2704281b1573d598c3bd482805d1843cd96ac6cc8ab70b179a07040a4ccb0c1c00cd10795aa8fc75149b05f108fb4482782fc010bf62b94bb35b0279dba295885e1c88d1519a66580222a3344a3bad5fea8cf9ab00c68c73ee62c5018a00c8d291a15e6cc602b370014c32fd72f4c8b710fa0700e0a0160d8a84572a709f1ea3f4e8409f6434355b87f3e806175b50813e2d61c1971e33e25343322f958ab474c8376647b94a84c284b4e8864e71764682f67929d5c099316a573e151cf85e60bf2bf08e95040c6a1390463404f2e3192f0ca5531a09e2c5294d4eb7c484c877dd2c6422067954d48c9819e2a11a0054ed57d38cf9ab2417907624c13e292e7d1c82919f200bbf452d9dd9a01f6ac2b2d571527442049ea9213a428c8361910ea43864453c0cd93083a1f1030e8278e4948bb95310b179005db4f235761fe3f00e32a2e600ae85499e7a8dc11e422250882787d330a12312236d3e3e13e280c2a0138e9c49a2464813c850ebdd9d28f930f727db632333 (by decide) h (by decide +kernel)
  have h:=go 1485 0x133240421230014d67ab66e5e90a7b79408cac58bee15842df61c524044ac3802e26f356666a86e1230bd4ee4b9964525b9901828ac07c6219e3055ce185e8a66139c820cba307413e50f245ad2e37f8daa0b1b2c185193c9ac22f46e10ab84f8f016254a09e02a0a2bd1520613661e0c9769631a4e04f1932e958eb8d9f00983b7a264a57eac93a1e40782150647e40f3c02ccdb29c882be40024f26214fd00cd4ae9a522200bc432a1373008484c403fe789b33b74c00000bb9f0b730027948e1a120f5670da496dcca604f1425df512db1074c480209ed6c807db867920150e9d01e06af8fb0e915b6746518d3cba5084f8d0a38361fe88d649cf0c03833c820abcc4b41be384069d15827cebe113c5b4d86f924291a3287009e3c68d2cc9a76e00ca7815f001302e22599e06072641672279906dc033611e08f06204d332c164800463a30063c81504f84fd3a0278c890e328d0d3a179cd954a05f8a4244d38602371c6c703091a5cb50522890daa599293be78c87f82835e54feb12405186409f129005df050bdeecd4abbb014de8996360ce4414 (by decide) h (by decide +kernel)
  have h:=go 1613 0x5501941fe283d1ec265179b1387d1a5a14e0f9814c010d3bed599789429b17200013d5ddfcacce813e726c077d40c9d98bbc57af094001f4fbe599587027928f0e719daf99a61cc2b272bbd3a6409f0546c119510016f48e46cc2fc7c13493a1fe251591402e09f0a05adcacbc88a31ad78a0426a8a999ab16c2a335221208914263e3d634293767005a190c70dcd8614642fde5b1d0e03736ca6d4528cd009e628b4f06262550b152d2155228da1c54f7bc75094a89d0bf4780a94f019e0e2b8ad716909cce0f280191407767458de2d9d1a5c772558ee674c9b821d04f3809936371c29629e6d0b66d084467a3071fa2685027a4b0cb89464e00b6d090e27a6e002f527d57c76680f1aea71d027801941c9eb5119cea68720ff0c683427c0e03fd2e8646167a46904b666bf5babbd4672013c84cc0d53680f8c9783398c8c36109fd6632e2f30011f075f4d4c8961094a3abc0fc45ac95f084ec86a4cb8410c97b251d60524422e9252553046684c09e15247dc7aa4882fc0971fa92a503c13c852a6c1086d1813e877252a2a36c35211c (by decide) h (by decide +kernel)
  have h:=go 1741 0x18024f88acda826c1668191924906864e0f61929110f2a7fa866e8e711498b033d5d37f2c52332428d29c7886cca84a710cc52662a46822bd47c1c40677e6423804f04f90033d2bf6d6e9808f1a2a6cb12d5bd9f92dab732666fa47c23cc5009ed9d5cd69af55a9450279c6316ac63004f084921fd54e11e2a38b1d74a109809f56d990a4005aff6038d4c084800144ac6f0541420a7c6dd790a0e27f949010783ba90c4329ce4c0a43729d1513258754e2746c09e6c729b2615b4c47a589d18b3c2ab8322e04f084c33c840e09f02a473db60c423c98dc7a11494c4cc9782e5da31b039fbe2d131a5e42e78868973a6025732d63611179b016d46c1b6533b42361da4ef048d817062d07d21f0dd0a1004f150993c73e74db0e92763d5a1c81466c20c32cc6e43756702084ea96d27cbc74f885924cb8c1fa24254ad8ea46a3e19b6c7fce97199f521f1f38082679c0e8e91fc3086a8c6cc5e6c4fd08e3e8c0e3c5ba3390f1149d89793a3ca23e7230fa234bacd1891f3e6462dbd32b21161161478343e5a2992c (by decide) h (by decide +kernel)
  have h:=go 1869 0x88068af0ff170020e646402c549471c734f82796823a91f9c01422bd899e1007514916785d497df13a7ad83d89fd1b9f31518a4a59bf325e1003d2cfacb53133196d4e979498342d4a10063d69e299796000b9a5816d4f14e411e7bf1b4139d303aa8d368da64f4216cb20bc9ed44a7a4c83926c7c01813c01ae495c4b1c0014d25d4602782a7120005c6e1e6ba250aa2dde89571392023c2cd0d1aaa10d1b19390a2d1d4750e968abc50a1b20084f88e902637e7e4e006f063c9dd51cfc17e5222eebdc6245e1b05d0f83631a8d9583fc2e5cfaf0874e4e36ece8c1674c07744f8048d85f8e09038a5080d6c210d9a0b2cca4d5265427fbe568a4193125173235264a9005b156c70d4c02060b9c1d181c343fd07af539a80df68ea91940006853128fcc30bf227a6551b810cad0d409e1de90a625a181dd28e513a07f326a04f136236486095994a40df9e23012b421920b0ca9767d2aa78da200055a84378dc3305f9ca792ac23c6e066912ac7df366485c6d2978630fe4217e2b0e705f80209e9a3721d905581cfdc32d683c233a25acdcf8e8b1ae70c0a359f71209e633 (by decide) h (by decide +kernel)
  have h:=go 1997 0x2f273a09e25058a4f83493ecac650813ee5ca2326023cc9c0364e21222a2c7c38736802aec0310b94620061852c33530614e741804f274ec91e22a4e8961369d666d1784780f00123ea5c812c93801fe90b24217e340c8b02d0c89cdb1c870aded190183848eb28d08750da21c30c2211f25fdb09c7823d124b35652624b8c8d15720a11b64c16343f9aac211a3c84860d368d46404f288530a92a1f39893c32236564003ae139128e85a704f14013c5c7b15734b362030dcc886410a6a511f13801409e54d1856958bb0c91277139800ff0049c3e7b3547c00023c48ab009c9d05ea5d491bc494d498b0d08d992ae68c4840478e0622979393942235e08a7200005130f4d4e51aab89880a4f85f8d473996951cb3ae24f08ad92421bfcf827901ae06413c016b846e4d531dc8643fc2e7ed393dc75409cc93fba5191784ef38f83c5d741de4b325814f0a88b4ee218f9f1c90265874c1609e4a8269d8e0e4cba361be2a0eb7e158fb13e6613e09f76cbb2b4dcf68b1284f8a180280496746e62008af2b47d4459d4b21b62e0cb990ec884f8c8bf38460c928549cca1a050c84785b2064e419e07b42272a (by decide) h (by decide +kernel)
  have h:=go 2125 0xc1fe186291a0c7f364a12c542e24250cf270cdba9743a76338c991900620f18e9974a02e55a1013ca06e48c2b02780bf50b7a13453f994270484b8c1e81d1a453a62002eed4d58db991ce3778eb12001532a66a490b3219abeab548b5414e6c231fc8c6c09e4e13f12e5c4b50082492f049d61a1f482cc260f60d930c07c9d6244002ea229c7b5469a24787c34bc2d3814d8dbb836c66ce603ca68986ccc959b85e312608f981437090b745b6496767e101037b53a301fe363d91aa5a1391a259b276aa730090508b48fc560ba8f4a3813051319e459b1270ecb684614c96b8998109f7674c441ca51b83fc5a6724eb813c29e35482da1413e2804f91851924027802db438657276731a2421210904917fa0f8e047a7ffe14e515e4e84b578e8431956199d4100104fffabeea6fcf809e63d52349899931a9364da72b7559170b1645c1527ed5da7c1aee23313df1944d4cf9690e8c82c67beb9c62e29250252387e3218877d9da62440e880ead8ccb949d1c09e13027bffe90a28293984399b0f98b6621a7bc72929a027c01794e173b53b (by decide) h (by decide +kernel)
  have h:=go 2253 0x140f10ee4d3e601148151891013c0244084d8dc646ccc2dee4683e64d0132a5cc11d3132204f0b5ad28acc9c01422bb30758a726745d0b1141f4fbd743e640ad92343809f2974324898393f02725200821f208aecc880086cf2be058a720fa322050d950008ea999ccff889e11d98dcbb192b027808aa95a563f0dd08d00bf1506894a48f8bb7abc91a9166c1a04f4e11c9498341e21070c6244c9480542611e841d09ce0e1ff7f72fb151b3a001889597d13a1a9c0a6c5409e9a03c56e29629510c0dca68480005f85013e037c0ff8849b827d5fb8fcc80da3b2479f4f6e264b811e00ae86d72353a00054e0735665e04f00427c1e5af837c9d0ead04321b17057d69ac4880d76325e6a41d3625dd0e8c800750d70a1a98142d16a964647cd439cb33faf2640585f80e0a8c2841f48060e650c8fbb3ae07409e21b76949595f8cd4879f919a178aa8c8ccc961fc86a71b04f9f086dca82dba744380057d9c0ca0cce84163918d9023e054776d23070842714a3a4d878ead4b1b5527813ee5e34ab04f1b2534064641ebc2561e (by decide) h (by decide +kernel)
  have h:=go 2381 0x4824ad4364bb704e62027857f682f2d0bf751563e11f27664d5ca0fc294530d1eca36368b87c98e950f83ab5231b48025788422dcc88024ff1b9557db8682403195217b6b494802f6a464b346217e346689c9c325ac1b41c90f9b833cd55e464c417e15eb3a150953c4a0e0009319ea66a182567023074910582d6fa4eb1ba608f01ea2c74d6dc1473f88d84b30f96847bffd9f6a12647080d0bf07f802858a3eb309f2882b1b2ac13c5448592250449c810003d0dd08230cd0e002990a630d4d192466018c8521ea32891a1f0bdc13e8a88425204f02790f139204f0e18ecc8c5c9d2b1f7aa140140c1170cd1802784190384769d56dbb461a33ab633ba24a4cc1288e5c75977152f1e3a17e231d8dc938eb807027813d310803c3e7e19d942c8484f991d7a936c33e38a4e4e660e4c2104a487e3a6600e8b928f04c1404f02009f1e54a46506575ce84f89c17e4221e5a5531b636606375bc8c7cc82eb4e8fb50c3aa3fed098383fccc244f96185cd99d2c79b33 (by decide) h (by decide +kernel)
  have h:=go 2509 0x1731555b1232b98ceb4571911a8512c420d536e330bf02cf328197187c3b6f475c17da362e6be9b04f3575674ec23e537e81565a823c867b52d071b0e371b1773d9981d324e4327a7457c502cf332844255b13518c93d08118e0ee39f42b2c47cd476ba2a5e425ed1b1539982c13c46025ba2e62485623200d3e546c93bd232f5ae5211b53213e385d39911f30005c245d6a9e7221a0820e6b8aa68a900bf084c13c00ce49964dc9d925aa61eade126468ff3209e027c68474cf69591009f30a1da459d43c18a5c6c6c19ed46c0f0884d147e4f9998d8278e08fb368830c95813cc8d08485b34df672dd5405fa21a7ab0d999736768b46270618874683fc284cdd595b0e0c868279a9330479a6743a09e34087c7938e804f027874208f1020459447e58a920e4c7c008278eb7c959a728a4e4af1f300427d5f2b3ecedc590a8b21a135b095c5c787867b4aa6cbc154612985074c14e534a4f54c8cd023ccc38a6565a4100a2876546ccc2a4c04e02d125360fdd2858c972c2042000df1c7b461a9c9998c94e65c210d409e00ab21eec6672833c85d30a5ad5cca1100c15f017e1d6608 (by decide) h (by decide +kernel)
  have h:=go 2637 0x23c0436cf940d2b3a4dc642b00ff072ff18fbee51543aa646a32c40449cbe29d67c4ce97961f0d8774a84c48412d681b5d8c365811a39518f2fbab39684f8b40b8658024dca5cf3b46339068c791d421f31727520bf14814f5a95d35e5c2768e982c7a2d3504f80282f8478d43c009eca3049ca80e170734d9484f801432a2e00bbbc38f6639bf25490206410b48809e7994f5252db28e952ea93a35061cdb592f495788a0c05a45a9c3c4abce49803016184295d9f084e0ac661d188c524204f0b3058478648023b14a4b34621c449fc11f43e680a71b01908f027802300ffe73434c20fc72ad9566cc800818e7016a5a600827b031987f7e806ba81da62f741d392b169b33132809048a7a4b510b1410202fc9e582a6ebbd0b221611419e1fea5273b3ae2f694a0057290ff24823c1c08f0200ce5d2ccb13fb989d45393501f2019b30200801769ca4b78c9892b33beb484e710d1a628a025a53e0d9382a7464dff047cae8f9a1cda19e8a6548678a413e74a4424a212cc28002e9de7210e4c666d1ca74ad083a435b5a5386950fcb5148e232b119421fc9883668c3c3358 (by decide) h (by decide +kernel)
  have h:=go 2765 0x9f00409055735390c8db268c888b739f43a002029cf2b32d21bf0e247888308d48f813cbc49d09411432938f90c2f1bfb5e38c4082f8c8d9013d5290846adb9d6a1e2b4527a0bf071d6d90a1b0a850946b8a09cd858d2cab8149588ad64a877bd949c11c06d005b7726ed9a2327fcb2fd43328370ec264182182ccb98f83a66114ec4a3817fdf74e1fe2d331e1342749847c1ce43e13800469fa0bb73b1b234702147571c192c027b029d092810a3a13ea4159287cc3bc420279fd304ad0c8056e4a3a0bae3a0d11058a11b0c6028468d4e6346881c01463c9046a62c16106c6949dc012224244d4ec9c4a9204f2421a6429027827c36c01318c95ccf4cc80217fa12134670bc369a0ef19a31d09f39c8358142f380ff00111f61fba3fbb4858a859cc489524f468417235a7204f6c3e755a2d1e9e9d0ff04e09f009068e3a9d1101933338023404f79a9a93058da1b05bc7a56458e88d8986b460d90fd8a11b4ac99886d092c20950431879484481c13c9a6633e9c74b1a973e9e52255a6e15e72347121d3106899a593d325e4c05027c13e491835215e43 (by decide) h (by decide +kernel)
  have h:=go 2893 0x8142270b72f098290d094d7b1182fc2ac4f84ce68dc4956930b3b108d138ffae194304f813c1b5193004784e8c90891d8850e6894cdf62d565c68dad92b2105f95a41f2405f823cd6e865694ca48027900a9c09b0a019ddca732f8eb1c013c5df36011afd3a0004f00423cd8fec5b77261b0e7ca768c8e9a04834d94b21fe46748c6827b5b5d4a68149be8dc4013e349158bd17000bd19bc85b9330c010f361da1a19c80d9552f459d19a027db28f47cefcf9e0180c7d87409e0379f65697af9b829c953a8cd4907f99324eacc0c15d72975289f361d95553b9128baf9b06482040bf6b21950e71d2009e0e3801b1121158e4d811ea521b0bf17b238c8a00755d2b60874c541cea5a6932c621ddb42d5dada53504f61287413dc7a553a49200827da43b68d4f55c2984e40265a7a91b6ac5f09ccc09ee391b419b484f08016199d973b32331984b159284122e2bf853264000a5ae5b96d86702467a4a0e734609e41200b519fcf876664c100bf269ee65e58e46eb6365e500eaba7c6c09e40f6fe856622da1d0838659320042fefe342f6a17e59027954c25194801417e0066b1d78cce02006e58f9526413a (by decide) h (by decide +kernel)
  have h:=go 3021 0x3fcd93c658a44da46941e084810200bbe8722d98c103e17e542646888aa14efba542b188c3775ae8798a6071b1f360c97000d18e00ff131e0942b20007510924087861404f827c39fcf98b896027c3c41be02fc402018ea2d15a309f1f48593f8c0a8546609fc8ea409f321b6749dabde840f09f0b932820bf10f03e486140934948c002b46abc665a0bf295c8e9300df2488d9219800b797edc3337317d93159098022bebf69f76609e473211fc4229c651a8130cd38184a94d40ae56b315054e9b92f33765e1204f8c411b037c64910742e07ea3569d013c23e07413c4c79b568b09848a1484f8b0863c6c13c4a40319712403ae84232f7e74cc09e544b230a0802d1b6bdeccada6d110586508f92aa6ce0323ffd5e426024b6d482a0119d027c23e0007fe2759a204086c0009f2d902f1aa61ddfe363445e3203000569e1952cb5465e4d9938f8f0c206d5363695c6c4005f372cf81c9b05ed049d10108ed1dcc494ec94fa1a0261cc8c489a2684682fc52cc09b04f00027e0c69919ab7a25451aaba6264a94b7a704f15185c0ca1b29000c5689892138 (by decide) h (by decide +kernel)
  have h:=go 3149 0x308c8c346001ceb0f013d35b684946d79910f119615a685ec4c307285209e83a87cfc9639a27b081129b9dd4cb98354e4a6c00229bb5f49ea3514c368a6859c8cd9c683a523126207b1a12909c093b46c6445cc89558e06660f355bb87422c13c0e66508947e03e3a6261961920043e2e62ccb91c176654e82539b98b3b27c7589dd0423a9f98e86788c5983600427d19ce66dced593eca827c200ebf6d48f00bf3ba992331ed1183f73e8340b8cc4e23ff1b3419b43e80211e9adea1bbd5471cd194364d47d0cc48c0001089e8ae4c08238054a962a7ce0b4d108d0f818fe06baf4fc949e1047899068ca40192ad3a2335ea933382e51f0561b30029e435629ca8c0e85444123952668204ba52dc12213115c29d10132168cffa1cbc8433cfd3d5fb5993600161a4b87ac134049e84ad205e8ff6ad0889421250701c26a11480e979837d1c82257a334954dc21e4612eda37cf0e97033cef7d0e941a5a2acae7be3a6c04f28dcc9477d108651c13e11a26c9013e7005e15aedff1152023e0e3c1d210ff209e24e7ef4780106ce4659ca92395ab023c41f190ca326ce08f2fb1b63131382e25f2f24 (by decide) h (by decide +kernel)
  have h:=go 3277 0x4fe85d8f569693040df345ebeff61f37200864d1496a5e57545d3b2fe751b013c47099230072e68c79d609d09f11858e3c847486ea81497d9e94e0d8509d5008e97b6279a158d882939e019947218920700485d65e66647c6a602be7cac278b46e00a58ca8ab54a30037d5fe8d761a85d57a3d124c743c4f95ac32919d0abef4a81f46f465d6c90e566e00295cebb1997173276955e8d3e8e410502847013cd8433698664e0068909f0fb84b9005c070896539294a1209e1ad26d8cc0053ea5e1da978b0f3a9d823383c23c00104f3ed9b33354147b2a71c5e7ca1cfc9b2c403119436bb7e94a38cd732c026c500014ea607c87d580d5ad2ef47d0082bc64c364a38484345a7ed73278027c013ba5dab2a0a10484d30d93e54082b07c6c19b3627fd3f7969d420c016653f1b13132583d65595b14ebca4ec8004fc364e3db73a1f7c7427c4606226d2fa96a1353ac996272031b2e282d2404f8382496e2948a7a253a1d2c335a3e46b67c1921e7c4266e64b8303fd158f9c18c80c013c93e52a70b5ea44fb8e2431374209276aa0bf33264bb5e1902fcfda64634326c1c57e9ced23a0c81d45 (by decide) h (by decide +kernel)
  have h:=go 3405 0x80004f6a1bd6cdcf000423c0063896a1d983053209e273005fd2b3e83b71c833c027884e3a64ef19b023c4802fdffb912d2d013de6ca252869be3e11e13f18857caf06512173364a21f28ac07c62898ed7fe296f25e094f0c74a9a51e2006b5d2ced47e6eb3f3420c402a19b08f00027b6a7768d55cfbb361fe108842720707a7c6c23e05cd6a5a5a6cd442c479f24c4ec8537ec5b9a44d39d9318a190743df2e246f46a8b33e109811b742e74b4e89f012d48937d19bb4dc6c541c42181091800aa8c27061fa223dd3aaf71d2b3df451b982ca80af47413db1a9ca50013c8c2f7ec58c0903813cb0929384424850433c291b23d03e6a5016209e227d3b23a06061c83f71a200aa16af0661f92d410b0e302c835de525419ba14b05a6453c784802e0a015e2b867876cc8a1536664cddaa362bbc789441d0168fa5a88415ef36e9969739323a833c4cfb232c011bb1637394520814112908762382a9232719642360028e95c533b31031e104e08538f42d792f1a94e86f0c460d8204125fbe2d427c7c23467c197ed7a10ba4e96b813c8542aa36223f3e173994224a844ebc313a660d8328c1d (by decide) h (by decide +kernel)
  have h:=go 3533 0x57d74091a97901682958849e686c6021e43e09e4521b51b6190655cfa5365129a830048bd1e26664731d2815ee11f1b027c7b2649a78a33b04f9b44e354968448913a9d274a9c11f5608e98b25e5949d0f84e6c417e047624a5809e2e07d088ac04f05e5480b4a64260e20bcd15b7d1731258b230f00264d8b9004ca8ebe665c409e04c00df046881262613e183c13c36e479c0d376d24d1ff8f8f18701c404089765a5f7b1cfc9934f951618c2d6f6f6ed51550e250700039d03b80579216baa1182791889c101d41ca512027c8810e2525cb46ff2b071ce99076d0a9c74c2248521e049f9f09f12adf66c057d40bcd40e4c120145da51c03302746813e00bcf222d6a8f0200a95a83a6a62003e166eaccac9228463eb1d2e2008479103c5d8f4f866f094b621a5a243c00813e55394f0bf4d409e15bdc9ca8019dc2445823c13ecc7ce99900141bae56aed5c851525bc25fea87cc01b4921c8347c0d0d4959aa50c5282fc0019f3c80db66880ff19a9a18408e9d00b3d5523c08f20155196a3131e88515a26f27527e0cf005bc5cd75822a1174fcfe68e74b409e182bd78c0fc67994a (by decide) h (by decide +kernel)
  have h:=go 3661 0xc95d034c68c8998165e8523c6d9227c6c3ecdd55e4219bbacbc13c5804f60e73ed7d367049a5c64bec464cc55f05eb480f0434685ad4613e3e027ac3680af04f23c257c21d1c1c41a94d406dc664e1502507daf2653236a15b1bb72c6c27c4f5cea4f45be65047c1a4cd02eb43e32e12c17e07d6c2602653e8b1057caa47178c667e0c852646a27847c29286cd8c36417ec8607f5c0c9d100413c91cc53b73b0c813c2e17e1385c5b1aa102fc52002e354130ccbda3b1d0cc4c13c6a4c805f856482263a3043cc5848584c8d1149c54401763c708cd043b9542a181ccd7e360d84cd32893c4c04f224f386b23270001c2fc01613bbdd6e1d937b50863a64b4c0aa9d1b0346362a91de78d9ead13a53e2904f1616928d18e2c35ccfd064a4a6d27ad49032620bf34def8b1631552a30286dba71f400e2942846cb800027c18660d99b9c49b236ca4a4903900520642966c6400157cb965b970189d4acadbdca4e417e46581717979200b55fcd30766c08f200b26427ab53d0d6d428522ca84a7a4947017e0d25d0b15852a10b21f (by decide) h (by decide +kernel)
  have h:=go 3789 0x2bc01102b08c67e7c30ccdab07dcdbe46ed1222e68493ea288c969304061314d2bc94a800cb0b990b0ac8bb33f992a2f5d1be839b2c34c24f29207d61973732c02324691811e6596a7d4d8c9d882fce17204f266c8425604f01d0b13ed1da1413394918360cf37d51211fc3278ec71b0c47321714bcc88f98945490468aa6877b86d1064a8e30bc2639475162f242548db3878712cbad2d82426a1179e6f5fb7c1d395d71968a91b0b816c8d8b800bf8c1fccec74f4a8c5668146382b5e6ce0bd69ccc802dc5f08b6a62f121b6ee7d9299187330e8e0f59a7c641316918db96d9f2409b09f0ad0753470f304e3592939b8000bf5216d981e87c30d4ea70f0a9f0eceb192b06f83c29270a93640b92b490097213c3ae3f94c6510005b905f4d67e6a001c7a20a037310ec6740233213e3806f29d18597274180abe655778e10a4e80053e34675a978929a7c2fc7c76657a20357091633c2366c4001ff3c599467c70e46a0642886d69116342bc163499ce42842ed67c23d4ff1d391309c4a3fe2820ff2ec0d92a71710ac563e8c5f92e8513701d32050065868629764e45f7466a1809033210 (by decide) h (by decide +kernel)
  have h:=go 3917 0x833ccf9ccf95b5f8c8b64c9f2f5ca364e87829e641670c83eb53555d49c813c1c60843fc6404f5723e4e13e351d7a7eb59898813cc2a8dfce9f454d0991cc5436c3c15044876263a607d0a817e33f1b35389430a8030e5262609e155312930726432fd4565c3a81b4303fe40017f513b7035455886a11313ea989c833c49cd92c4b41be20f50f3694d0af94841a08fc759dfe5098867054c02b12b0b0fa65649e366608f07996465008f005cc892f7727847d1b4d30493824e751c80280b2672dd3c4ca1998c0a22d5df73b3b44819700339f4dd668ba65580d064630424b09b1be1b01dac8d0c9c05857c1c0f6f816e1e6119b0c8804609eece328f4d3b26a8c52926ce0072c8aad11982a41f98a12193716aa64e80c64b8ecff4e89c2e5a73c3233c43e58481c19900f8d847cb2708522b0802a801b276e6617cae8e8ec6d049d0ad63a21b002806dd68475d503689686cb0596640233252601d4eca85833628c13c82e12c201a36108944758cc09e6f9f1b4520c6068d22790991c1ea80a3a92c82c18a41d6358847407f9cc895912e (by decide) h (by decide +kernel)
  have h:=go 4045 0x121faa7c7404784013c013332c5cd4e0584433c3a04f235f5a3290c0e00213e2ae77035013cc980f2ed286f813c6864162d2926cd99069bd234104602f074b88f90063a8c17e4005fb3a86b53d0806c6c2cffe526e04f58c5e9433e0e9f1a4afe2f5b327cd6361733811f04f1b80b3b4362e5796a4f411e7381a0005e7facdc6a0e99d482fdd0e8c3e61d2286ce68cbc9802fc4a420e1a090b98c81fea099bab3f36c8a17310a56ccaa1b3259841a94736ce19436601dcdc7954a582a1bf1cd8748809093e0d85961f704f8a41fe0ff10c994e6ad399b5985ad399009e04f0f45444abbe4e66ac1801bc3c770d4cc17e0058efcc4d4e0a68e955a08c1d0e013e44f32cc20ae6c43fca280209ee4dfae37678cc6b954688c19e185006782fc3a6ca90532e79d7a632883d732c01709ab76dac828dad2a38c8004704df0b543330057da918b334251aa1640f74ab38000c9f68a19ba3420ed3af34b949944c13c015a76072374b268e587c7804f90984bc8966484e2dcc6d1b86c320f66a1033c4e00361d10a1e7e680a50e7c1d0015d34f836a5e17e610e78ab0af3d2a315fc6c808ba1e1a01fb50de4e7457c74600dd0e8f149154aea89d2f (by decide) h (by decide +kernel)
  have h:=go 4173 0x85d8ac89793813d5f86a599ebd2a01c80c64006c53e96c2f535b8f5aa6364a2c6da31f7023313b6ff908e8c4cca181f24d83e787324e6637e1b409e5985233dfb1368d05d0a243e7e1df0030364816694286c2953c43e1064c00043fc0c27f14209f800146241703b33047802d1d7a60c3f4004790858dac64f8da0ff027874b7f4f85f91393824cb6e64871982bce08c4447d8d31da8b3e0f26918c3e732503ba9254f80d89be95d7899994800051ae65332c22d983a09e2830acb9f5e464cc18720094ac16acd8dc90056263eada99986b99423c002002793332d24017f2b56467a6e4010495d6d5d86acda300cd69b1b2000df5811836dce811e0e604f05f8788f88c827827c624dec9a5640417ede2b2162c22650c806089d894f02325e09e047839a5ed6fd3d49035b1e2e0bf21123f20e8c9005888e7db393304f9c5a18a52c04fa1c2f918a94b21440103215d2c64b8e1c6742464a0cf549cc6b12d1b32e0a98592fc46c4c720904eb8ca47854a657f2c3fec69d423011e940fe9cb8d25f5e565008f9b85ffecf8e27e0ca00affeebbb543 (by decide) h (by decide +kernel)
  have h:=go 4301 0x51d04e0da9ef004e9063708a52400df0052e5e98b5f6b47d3c0035c037930c1362702f24bc240279c90c9850f67c748716b20bda691f3a0a4cf149c3f11a3804f82a95085fa01050a4b42a0995b12381a334c3e1fe3300602a7a4213e29159104f4190795e767122cfec0b4ad2513a514631f322063c249f32564ae468587c23e604f005ae4404b729a181c1908005642103066606fbe498983537f4947530059d056c4e4d008865ce488d0c02e89910d948a90896732283d56b7baccb63412c38633c8cb8338190ac2555a6a04f003881adf35390bf04fa31a4e401499c782ccbc9b175148f84f98115c6bb135fa011bb195590392900f8b495c4a36e01a4c416f02632e561fe00fb124995804f4e91dcd960550d14940da4e6c600a0439d65c99027823c00c1ec82b343398b38c8e900483a2309b86461e1e908f31883a8f85a8cc427e652a852959b2689a98cc222293f6e57c94f729b30351e24e425e85f626d18802fcb9274b7a8e1685334fa8e0f9981585c5531ae7005a8d4f1b728a0f88eac8e0ea310f1972b536c9f342018a16564a3a6a18d4bc08c412a8650c89c264f009e3e58a3bc699981821b1b (by decide) h (by decide +kernel)
  have h:=go 4429 0x554e6a2d0ee32680005781e901d9b22cda503fc975bc9785f8e44d0b46ce2205c6c841c4d59bc97bec993405fb8d1c4a8a88531908d90050b95f6b50331583b46c3e002c54f7ea43f3504790b8c908932e0aae01f0c504b858e7d5a17830309faa707cc7f8881728a13a9327a40401ea47cc016dc690fdb9999664c8c3c002ba5682d99715e66c3dba425c74d133ec1113668112a7c2559e4acdc40a0bf30046c844757690c169360b816569904f1438485791e9e49b13b6f173200539d264c728e6931b42ae02a4cce620409f5f328309c34a047bc09027280014964286110cd8c13e4358bcd97964f1913966494d4433f2161687f040ca19a1f1502f2305f823c44b0aa4d809e004b7d06a6e72a5c1b04f048e2932cf1064ac146191871a451d57549d4d54ea466651966ab68e9880022089efd4e9274d1a9a52e04ea50dc202004f353b694323ce060a36e00b3f2dda6a464c8570e0214247a575587fc5e7a214868cdaa5099047c005cfe2197a7151413e8ac446be8c69a74639047b54c6d1689d4b416a949ea33b7090a2d28d8a8075fd183ad4822377f842fce650e548839732ad4cc1d2a390e9908271206bc1aabc84789c928af8a047c0c787047d7191c86e09e5e (by decide) h (by decide +kernel)
  have h:=go 4557 0x203bb8fcdcbc2181d11f0683a109f24a73fbd185dd2113b4ea292715d2f8b4a5fba1d02bdad04467a418b86947c1feafed12b3c1a7d002be6600b430c4a9aa182773accc440279732ad4b170c0d9a3cc20e981318e29582a39f374c5b32821cb58c823c09e59127d8d167b9a102fc52647342b3c1d608f1f027c01662231598da3214f200a4f59ab23d34323743e363c0728d3667119b009f0d17d292b28bcd80c921de3a90232278b48c78e00b88f98a76e6a72a2a321fe290ca39400c49813c494e852f5c119f9c86709f524c4082002b107d9f1da3931e0dc9d1902c07448a1465264c95406413c01286b5d25da781c09e17013ddd58eac98c8a468720011298b0d54398f0362aed6f889191540e7586128278b09c62e4a3a19c1809494e8d00020a630f25e9a027d613a464c1ebe795a1d69d3508f005e494c53303c22281b068d56888579f00851d806f1f2bdbb6acd4a9e3639e654fbd69f9c867e22d502264649d312d76a76849f10c11e171774e9561082884138e12953a17e0676296a0004f05f81f247709cad1990d29e82fc8e32617961027998649c01032ba203a19d9c014ddda89b733200ab5b7537761a9b246db9c410ce802147 (by decide) h (by decide +kernel)
  have h:=go 4685 0x4fa96bd27285092e4ba8c98e2636e009f362a385a9fca31d909005d183c86ccd009ec94d156958ffa31182749af0fa02f3efd2c12a74c413e4dc80f938b368eb0e116923e8742559d8b71b7179856b9363c15627c04f1307ab0128e1ce2e407c23313f8f4e58c64c80478124234d80134144c8b9443526d56312ae33a7608f1513a949c200babf073edcd0e04c304bc9cb1007c28b481c9963ea511ae1d92764f4e980600a3adfcfb533330c829478c2fb3632c62344c89f49f1a1425e0a4624173276f1b10d3053a4d85e08f9682fdf37938c5c6440898fc19f11110422752023047802f3c7ba8667e26538a9a9d61a24719c6a48817e46c6013e185079bcf8323bb61280e0e6a427c88712c8aa95870e9b1d28745564404f020767a404e402fc6505a90264cc13c022ad03285c09ed9ee7c90944b1095919827dee3f0979805799452c141d33009e787d12a2c64389b2c49b2c0229362e1f132206c0c0a6850f991479f71019aea768c84b36b84a3a38221f01d (by decide) h (by decide +kernel)
  have h:=go 4813 0x474868413cfe1e53a0823c3f90f9203bc6c3d1368c33371197005deb5c789fa480e534b14d365c0d032005ae816d36f51c1fe4c51b09f0478f02062004446b08cc300af190316e15217e4038082b9e469d10800b565c51b3b563209e4f0012c17bd4d430338912793a4eb53fa370e52d2939740b3e121036c669fb09f12532586d3dcea14f150a0047d8754249529b22009e60b1c0af82fcc3e09f005cdf81b9b9d3ed58a779e07c13c7c74ef49d0f04946075792013c1c028f744af2508a839f1c20ad3e100d28031e566675696800bf552d669d9a11eebb1590014c46c64e00827a02ec3bb91001fef36579691b2e95a39244c8017c3696038fd246b264060a5c46dc3844f999c82413e09f0278a019e00a57c913373a6311910c83fc82fc3cd0d655591d2929ea51a1c314a4a947800847e2afccd988f0de975f4065158ef93217e23181618832c82f5d9e986516a774788d9c057cac931083870da013f8632f12272c28da89ee7cb827e41383a0ff8d2f67e74bc77c962d1e7ce99aefe1fb691b2b083400b63b954333c12a4448a0fcf8c0f92fc9897a23 (by decide) h (by decide +kernel)
  have h:=go 4941 0x5358118a1a73a666169b001abf79bb5ca317a81904f1221185082b5a74c409e09f03a6ab614276152d20025d6812d506637f0e82780223ed06e5e66b08cafa305b3ad4b8ecc9c45a51e4474d84f82c7fa73c1e6a360cbbb83279bf8e9811eae118e1172214b123013e0b774214807b84a62442565a3c951b2d07f8a0e88d1498ae4c861fe86c4e45a86844c420f9d3a31d15f210300528cd4cedcc86d067504f2ba936313a6115f11951567e704a8741d23ae740680279845aa72a14f13eea7c0e526e3e83281917e0e42da8567cd86fe053db0995870867c9e8c96042e33691028ea32c340002da30576cccd6a73635b68ab4d2319752327a5df3b2346251e91e8475a5e04f08853ece2d4cf174f8e8003142882cc9810a12070b2963f50d2d24ad053a66464b0e252a89c2200167d49f9cd989cc8d0bf056990d540f0bf61d9a1324e207413cbe94253c20008f8d031e8721e9203e7694923c07a4ac1fe05a8ea012057752b2309f1c54d812cd461e86fc90c346050c74f49c9a6a588589a73a05f80209e4c6bc7d9fa4813c08013ce00680e0a830f51431815beca53df7e7a6aef9b0019ae65924ed2c027985000019e94289b1ba3e (by decide) h (by decide +kernel)
  have h:=go 5069 0x24582786200278924742ea264e801809f02781f3059eeed692926a75080005fd4a1ffe3963e3659c518e89d13285c8c9603d111004fcf59845ad1d44b789a05891827954ac4a85c66cf4333d625ff54e46722c369087f8145ab58a3153f99604f141485863c0634035069a52aa1c8a42109018ce53a11e27003e31a820409e4260df51d83e5879d3920c13e79e20951aa0786d304094e64c0cbe13b82e632706261c9284008f082ed3310bd424983322260d4bd0a1c44687f813cc16aa12b528e24a4097dd88c9ecc9991e26c532464b4752646a51b2a14da8a935132c04f87b0d14856409e00b6bbf4421fa101b66c00607a66307ae4b051cd548e9182c42b65fae4a7400504797f587a94ae327ee2504f86c0c253d38f83948216d092b0c1be14105a3cdd1289c6c4686276748c6c98af7ba30ead42722278ea859f426061a07e9d83a581183e21591209f0c23f292b4d7e93636184cefa7210ba8f0e13d709a6e8d86548dcaf0a51991f3221a5a158e84f90946649523f84560934c567204f02b2d1b15027c201eaec7e6cca000bf68ec74948d05feac221d822057909779eea917132f (by decide) h (by decide +kernel)
  have h:=go 5197 0xf8990607e67d19a08d9797e4414e3c0ccb90b44ba74ccfcc36c87017e10990e4ccfb1002bc21e04f14100413d7f1b6f6a744b0f206c5890f414a103fcc82024613e371befad588b1919a930e8d931ecb326c32e87c00847fb988319a7237e6d16c15cb5e5b3a94487825179f85a1395927a108f1947484f886da6ce8119293b21169217b0d0a37992b005bda11c1278da00b240c5cff11d38ad44b56e664f998c206c0c9572b0d4eb7b3232102d136389d3eba707c17e4268e918700027c2f062999e3fec3a2a1e1198107f9a4ab22f2f06fde157ff15303004743cdc5b85a27519445e47c84684c0c63cfd939960c006f813c3a7241840049301d8d3639d0459313009ee51ea3281f549f56e2407f827c13e28452ca13e2c980483bca48011e30348a70b013e667d9293800bd11a77b6e64fbc320f40644fe9b41290a8afa2d310f764d84f82fd0d065d96b26ff5e4968d19d9925a6ceca4a417edfd02368cc3290000a91eb128d9cd970ef287cc9327d1a077b498c11645a51b1955e9698a3a5e9789b40d0011ea2daa6ec0e65c8ca4684f8d37b6189d02293a7584ce981822a8421fe663304f802d5f9eeb338 (by decide) h (by decide +kernel)
  have h:=go 5325 0x15f037e160ce99009f1bb82127200b7675881a9887009f643325463db05cbe2c4909d00553a9d90c4843704793c5c74fb66ce915e65474d60466a0bf003654418887050c2adf2513a0eae00da1813c6b151f0982150d09280bf623561a34b05c3a31daaa6286d3ff274b49b61072faf79929d86406027c19e4e93a33331338ad5bd41934100b3e305f8a827c0179db4d35d9d84a91f170f51b0ad97f9b3402780228f28aa727674f8ad85e486b3243ddb4f970478656ce92033d0bdcf92020b7122e57e8779f434b386907989bda73427011e18005f848e0af3290f926351f363e5464a47c4688c13c6ede7413c620aa909c24c9f310e22c0108f71eb309ab550db30d4582785e7829cd496358d83a74a7c51a0bf1718691a7af39e1b37272d13629242406915b184074d81ac4fa43a409ef2435169704785bd612ba58cea025632d52d19c84d404f84000588aa4833e2b1b4205fa7b85092827a91c027c212d2a004795271923009e11f0e82599f4c55365c09f427100b4ac211361fee4811a6282602609e008b00cb589fa70c8907db6f23a640643feac7c00a1811a8217a1bb1c7846ccd88c50ee6cdcc0766508f8a1d13369c9f9f2e (by decide) h (by decide +kernel)
  have h:=go 5453 0x23039b182591971c0cdc1b34f1da6b7643a05c4d817e04f09440310478446d0942903127cdd325c1c1070d604c4de4840cc412b362730db987807c6413c0104f454bacb3563304b43423d040382d3700172b30fc6ac1a8104050ffaebc82ea4a7402fd75e364802113a307a2976ec6095109831e1f1b22e886c1c0350e211c0692a109f2aa89b3cfdca8c91b9915a6e9171b48b452531009e661e987cb810cebca48031e114223516a367a04f201ac94acbd8ba0fb6e7992e0004b73eec4e4c8cc8e91d1e162c286426d098808f2d13d1813e37067876bb149495205ea91f7924d18c98786af3624c00217fcc4ff16df9f12999892901927d25292304f312cba92fb0e9e853632c0115e13e42c14b6cd0db485a459093c361a2f6b58283386c729492869f24ac9de8c273b3891204c84fa21445af4c0e70d85fad979f38380280fb450d4c8195390b1598142724c083ce00540ad5a67a6a6098144a400010f344f16e6028ea2a74f0fa9cdc3a7451b880a078fbd89180169bbd8f5a453718f327974f951367673b8ea33f4e819016ee938e4c58068a20c4b463a14ab1e (by decide) h (by decide +kernel)
  have h:=go 5581 0x9eaa15239763213e4531bee211c484b3ecfb45253404f89e30ef6d19381230da25eb9298b05847904f832d9f3f5eeca4636736a7c57e6cac23e441aa387747cf017e4d45c80d652644b08e97847ebc3b1289326c00320ad9f434e05f0e82de775f8ca10878c9ae5cfc7627504445162d7e51b321e47110c5715d09c968f42c443dbc56c4d9a61aa91ae5b436a46741bf0119a1e9f1b63d3bb3d28ca9a1b3471dfd1e23561a6661a3214f2365800185fa67fcc8521a124580142d287e8ecf4db36a5013c01d3a542182d51a60b1b303208047ed2eea52561005c2080abf7a70601c2b14d23442823d4246ca7db3ad9d41b0d096c4d38d0b99567260df8e9f7e1d09b0718427ab81b2f2483bc169086583a2f0baa9f760ea4011e00950ec9997a7cb8c34219e7f78427809f25607427c608ae9a9d26d4743509577d38e91de6d18e6c47c6c30c879d1d17aeb118e8404536c992704f9848801f9b21cf73d590fa383bf3221b33828cc8301fe39ce43cea3672059bb4e1da36604bcd7f27212b454528dbc494d890b5cd8d9298b5231627059264180ea0da06817e0087f821d145b414a1b9a2118 (by decide) h (by decide +kernel)
  have h:=go 5709 0x1d41b6f9809169b1200b8e41eacc3309f802e30456c6dfa089fb5d2f1c72d29c20bf13e551b5ae75c84e7027bccc08cbc23e51c6237158ce3312f0799b33390c593f8889c35915ac4ab454c83557fa13538973e9d9731434e428e749cd2a0793eaaf9d0ff2909fae056395aa5372e9721007813e796c5ab2a0cf671fad24133176aa9240600b757f44db9a9356f1907542423c7eb7466240f9b04f722b94e78ffea2361d0060ac4e8016cadbbcc5052c47c2b78aa5159a68f5e5a440ff55cca25ee1e64fc8020be36d09e9987869e9c244e7cd42339d06426cb0380209e520b11b53e394258d490864b9f407f36a4d42b9120b480248ce0005747345edcc01167894701d326d2c49166a4476a5684320bbe3e09e2411f1d03105e560fab55ab21001a7a5460d4b8777f11b8a93e623b66128711292002a01a844393406f99ba64c94875dea055a15f1a0df9d0848c9413e00bdce4548394c732a22e117522192ed313d230bc4ab20116699959082b4cd2b2d8919a212b49f7398a409e44a7253809e3a34ee8d183e432b53e3804f005087b1647278e0057451b36a600024664eb2dc27c78b1d3223a73e5825a3213e1a164ebcfd111c859e7bb42f3a (by decide) h (by decide +kernel)
  have h:=go 5837 0x19e0408021febc7d2cdb9d833c014fb7eeb393b08f9c0a8b0dc231b6f419634be6d69ab2fc9d4813e9225a3437bd0db0583221d380c7823c3209e5829b4402789dc28aca8e004fde3b6cd8c06d10844e8f2f22402a00ab23820b72f3288e9e16928d6329483c5b01366ca3609e3919949d48af34666324545c30558b6e3e88734a0a944006621f1900104f0a954853b3c0e029301e220ca50fb1e58d87f8fcd834b6564200004ff08aa539e9f08fc0161ef430c767c0004c6078cd4bc0039d1be003946a730f341d31a326830232c3bd4d971004251e632766409f332df951819047818545b74684703c6b420db90014f93c1f686e7c21b8508aa4d970761f42fec64b429f874a3a439da99f0f19b354808281be05690845ef42504951f3747b3a9598028078739aa69001383c354d4c478b26298a53262402609eae362309f088631f6a6aea10c9b08a69b191a1fe330efa52d34afff1e8d088006931a113c741398e4a66702bc1c9e448f92fd91d0d39d04f60e8d9b8a89b18b174e18013c09eeac67c23c7cf8e1430451d2d0d1ecbb3cb95a660413e991d20004f2703495efdc862d94e85c31d02832800a5870af21 (by decide) h (by decide +kernel)
  have h:=go 5965 0x120fa5b7eda3b272429208f30903fc916c2011e16fb2b49fac314f88e46c953a46a17dd59a136248811c327fd28392864011ec80059971904010145a9c1d06c11e8f8320928e8a787a6d09d05c054254447f507ed7e6c244cec09e09f3be691f86ba14a3ff27433f996bcd8ce80c93524a00128cecedad236c951ca410e271e0ff3fee3e7750f9c908f813d77464c484328ab624ab5632c802d5d7ee3dda5040c03cb1a8bdc500df000f6fbed373902780013c9c82eecc44209f05f82038e71042f2424ee750c934010879a64b58e173ac3a013c207899b00047c27686c6a98eb7329d0d2888c43d0818429e037c42183029e22629b58a80802c0b8eab32d1a8804f3f4225342040e8011a32003f0344e6a29d34044d36c3614ea02744001aa4898911991a8cb0278b4e13f4e8d86fde42ba5270060ff3cbe36312d5aa8a9784128d0526d1817e6cf6f232a6a8f0a31639b30013c5fd992456b0dd23409980b1ded5325d56214212b0d70c488e6b3a7c7013e0bf0d92e8f2a9c6b1b3300109f1a6cb3dab1eb2700375f637d17e7ce63160ee8929 (by decide) h (by decide +kernel)
  have h:=go 6093 0x665192803205f8d88c0afba266e0413a0faa75d4366418098862288a12844c96f4c83a24e8e810d893868a1238451f4a589b532c301b37d59d10c14103072b3268022159a1ab228c0752d5e854d8c8c676a97a598073822e9427c01623e58a6dfac9be03a616e2f314741b4d3bcde64aefc4d10223ec7c40dfa38ccef231b54de5291c282847532e19d340ba3f4d2f24009e00713ce818dcf8423b538d8008da3ab2331bbfb15fb3cd9a900447c7010306a74b0975292778f991597e4d5e44a924e8300bf0c95904e74849f1c1da40f90013c04c993a3af89505311bc1d1e01fe11f31080083be9ecccb593827c79c64b011e6a67d2b2a0478386da29ab4809032a50021dc863cbb4a0c5c75c09ee1595528625f7d28a9d102c4ecf07f2561e0679085891669299220e113e8021be293d874df25689c69a6470b6c653b4992a2924542c3e1fe4207593b696f993a68ea2603478d3970182409e04f72413ab113e27d40046cfb1f0768313a789f7cb423c16bf2544a023e2b4d79c2b437cafa64f81bc3a11a5d6874595629d33e664be243609e5239e45ed4909288a0fe1b27 (by decide) h (by decide +kernel)
  have h:=go 6221 0x11e1b4ceade99381278359095ac5e1ab68f25a4830307f94909d295149b3f0a19901830c01718ea30ccd8afe0d08d95a5c7427c4c6f2a29522c49d0decc4dc00c3de3976b1d936aa04f07128f42409f44eb1292e15d528806ca88bc7d5a982105827e2e86d1025a190cf6e91936048598a5889b4d9d35a2c8cc0c4249ed7918c2c85e628946ac640086f8b935b47915502ffc6c60800717da8fb73225978e90ee64b82367456f5abca4e10878012ba20e4d4f005f8027c42f24952aa89fa662788949b074887827adc81bc75158cc11e4a6cb3a5a25d08b2f30ea7cdca07b8013c4a274e8148f121dec4e10023c09e14a6d526c8b51b0a9d109708fcd657a84fc99f3f011e41ae7d14813c0784fb802d72790c6eac001dc723609e6cb92129f9fd8c8c49a992f05f802b3669adef4f871747427c204f1b9027591fb1488321e04f800b834a5400207e2b6b3f17d2345211f2b273e4ec35a7d5af4d9700085fddc68acdd9e04ac6d88751f1e4328463c67c7a93b95a64fcf341d0334ed11e13e461292a12170ecc59c8a2a48ccdf792b1c18600a7d620f34453f11b83e93cb8278d85cff20b456e326ad301234017ae852c6dd2c13e102788024d6f17b3329936047ab861d4856f43320408992d (by decide) h (by decide +kernel)
  have h:=go 6349 0x47cccab864a49629d0071c15373ca6593cc9d931fc8d9687509a06782fd18b484c4c9ca369c4208b03a09e09c0077a457e7ae84e0d4cb13d1a53e62208110a30a3e60cb4f552380002fe3666617060278393088d5c8fd1432a25a52d885919d8065aa71628d273706f464ec3e036c7c592136607341b5a07884bc09e18f0de89660084787af084b94b6861849df5668cd8a932e271e046d519e2f7cec4e80232066c80ba0c3faf44a640166485eab935200b6666f7edcc827044429437c6219c67c8c2130a2724e3e85c32c6f800a9353033082903432667200827c35543df7e884bea780c48d827c22600b741c06f1229d07f801df582ae47a7c08f00573e14f8727804f004a70a94c9f9f026d9f111a17e1a13eb6a40515941815094382ba86724d0ca878d26cbc8028899e135e19b827ca761d08f18297d3b31d369c4a3b09c48587feee0aff1e1a698e32a2ce32c00e5a48060e887c7c13e8f1fa32600250e563e979a7c0c95d2868559a4230013c01718b2a599d023c17e75c653e6cb0232ee0d4e8278ec8ec640084fbc8063807ea211e5179b1060c9b065f3c7c75d726582d2c28d9b89b094ae1f24016600214e311b9e9b00cf06999d1e8cbf3f (by decide) h (by decide +kernel)
  have h:=go 6477 0x1f86c13d0ef9d373d74d866e52546670042fdf82d98ccec64dcad7919c75cdcca386f5f10bc84eceb87d90a3a62105fa34c0f21a53963d76ea9892800b9e9e5cd9980b4487bbaa52b027886d07c9817e209f08b34df41428aa24c685f9d38c972e8188d4108d86440104fe58acdda9d08f4f529c9921336de9904f1080995082789457cc20066075071b88a0bf011e3f2a7ccc09e0f94ea72a3a832aa78e027d1c99e6908fffc8a4d4e6043f8b39e6ec7250486843fc50254802ac2100fec815ae24d9a9a1104f179a72982f0ea600bf44db8bb12f10af0251c21019928e903c3a5f943f6cc650571a4d8aec365a09f04780211f3611e866a02c03221904f9848b7d06318919920b23593209e24332916fa324270484012a3d5d99a0d43fc0177e45b96e724087580e8df86fa3a8ec9da48284808f133a32053dd8ac7c827c010df5ba08ea9a4b526ac6f0b66cd3b5a76601227c6c5c23622893e5a09fb2a5a88d4faffeb7a1a6cd1c408ee1ab815c13a07f91ce10928df910f87dac8cd4e404f0709a2040b7421f126251c600df0a827d306645ce84f9e027f050190cf18389b3a30e1359531a923 (by decide) h (by decide +kernel)
  have h:=go 6605 0x10d73e4e62829340be84b1189291f8d06868279eff5359a806fc47c650954da3b305fbe1774a5640092ad9536e190dcf9152c8d2b0c70d8908a69d3419c4c8a833d51f0fa2704cab8278f928278f8c0109f0b97983371882352209f017992430054e7922661897453a81b0ef86f5a89ca8801a4de393c9e39d854dca30df142f1f82704f1402fc17e00baa82b2ba0a6000ab425fdb76640cf200b47d5b952fd0c0059e84b83303973a8a1c487fb850c971572e15c63ea4c4275c48b5a62b2acf0617df158f9cd24c346454240c0efb29494cc345076934ec3e04f02780281d93d19a31012c3a51f04781d38825a5e53aac4622104fa9ada4acbf173c00029b054b3298327e4e00b203a7cb763907003ac36181c8787a420f8ce409e9ebca4414802962234c1e6b42033a0db94893a5e6008b9c33517a6804b4d2b0e2572ab3e802dd8d9319a2823c96890b714745bdba60c1a1f08b23093a63a360026d08b3d4c3355ae14b2d3ec5cc8823c7709d39a32720ff1f503ee0ff2390711180f203435529510708cd9190a47621cfb198413e130c7b4d03a1209d3831bdc75878c2aa36326a711b3d332580201813f3d10cfe20a335b348c3591b2f (by decide) h (by decide +kernel)
  have h:=go 6733 0xe4015b0f6aadcba683e9ad990eb32b10293510241181be28a1217e4326884544c27c9e23eebc32e0e33270f9d320cc474ac8641a50eb0b5709f7b5679544530b02e352361f029e6c00d425626739f0020230e5d729041b5ad38f0e6cc827823240131533259866802e9232e31c86847a74280023de47b9acd3cc11e122120c02c50fb53192c20094b000ba7a660cf3dcfa4b10bc4878a54364a6013c28eee812ec03a1311199927d4c8278d86db92309f4d28d9d842122341d9b30b1b43180bf218300427d657926f90d086f11d600b29385884869a08ca928d19c827c3409f047813c5043bda3310ab171849df65b0a2cf9c02c13596a2305fa01a0eb00f08f173874c49a64ec8d11822d844adc6416338674388436bcd8e615011e5a5209f6a52e111072206ad2308021fe500e8a33d4038811732d3fce4d8282f64b480aff93a666365a24d4741920e767c1c10a09a50664e81ba75180408d83246c26495cc95137cc87f9004b95805f3d53076fc9383e43032bc3d3a921fa4a901210e85f913181cca673f903e6ca078800341533e7680102ad00b48c20cd1158948dfbf99463161908f005dab52da73f54 (by decide) h (by decide +kernel)
  have h:=go 6861 0xe0537c9c8061607511733e62424693e2373660eabc43600c851928423a21b106321660057a159123f50144993d5e3a16813ece9d32b08cd492e7ebe96938388d3ac3c869e89c2fc5018b58a9ca57971a01a1ab7a102b34905cd136251a17d627208f0042fffb79f4dca323b2a0a07c2231e064e15274ecd1b43011f0716350017a6f8d803f4302798490c8d46343474c0c2a13be9c901fe4fe22523e42a542011e00b0a6f34667600228cf9b9ac37994149c7d0daf0980c673ec7bd1d3213a15254a8d42c01368e3c899286431d310127466a488bf97c4a3adcd01d190d89942e005f3ddb999fd30750d03a6457ce260069a4f6c0484448a089ac50df34d9613041054dc8179203af32c34d641b0190041fff3e802d4908903912882eb8e8dac68c8bfec6cb4c20ddf56890b169d101b3e13d7d6fd30c2013ce1e42243e86813c840a7dd794ec1a74d005df47848366ac6500802e0f823543d0e016d9a65e4208f130da1252081171e2e95b867908021411a08f15813c22e44a5213e3b7c483e199474b809e8ba07cffccf56a1a5441aaec74c982c4f1f20d3b4a6409f37a31a4e4f19d41 (by decide) h (by decide +kernel)
  have h:=go 6989 0xa12e001f671dcd64dcca6a6ad9f1e94c961d6cc86280dec76c26d24a73dca71e472c76b5e6ca9d4dd36c7828f998c959a9f9113a643ff1b05d65736813c106c8621c6d401af9baa4808bf31b0cf38b011e013c3a88dcef638d847833c88c260d36f599d75338166e4899b1f41fcac13c801ea3200546bc21b341208f0898a2a0a24d73a0347ab9b430586a0468f2654c8479c09e124d73241e98ecc09f094aa1145448cfc3a9ed13112ea7ce1d981d73f957a93600604f2c3232483f61109f89b170278a7b3d2c6d73e7cd0c942c0f1116c646411e007df4d2251f9f8e0282704f24854e413c60ac13939471ac9413c541930120d91027c11e04f05412eb74a0a49d5a5328875f58a11d3823c0172e11ba0e50880209f9ae9ff661da296d949f0cd9838915f3d1c21048c7f604cac009f37ce3e4cc3da085c09e2d03a564a4315509a9802fe968ea8ecd4e0ff7959315b893a006bacbb9200b7fa46c9c82795c9dcbf9d1e02784e8c84797aaca748200a7873428e124e9c8a51d43a17367c27c13e05532880bf0c0161dcb66668050e8285fa59f314cb4d80011e436ddd1ba682a55925e09e2f370476c2c88920e8423c8a02776c162dc1884e00ea93e13e26 (by decide) h (by decide +kernel)
  have h:=go 7117 0x13c1c4b5fa6c6d41c36802748110b342204f2058cfcb2257618366a8200e84f9a489baad0c95be0f8b49090f04f3965cb5e88b369a20e16b2b62509f58e106b4e72514a28de06c27c68a12511f24026858d4823b1d376ae4752e86325e206642d3cab25355a29960bf12801411e33d4c91a4c985f82c5ba76a1cea6088836cc884a51cd0a9a992e009e1f132128fc6ed96901e411f1d27d081a013ce42c604f0dcf2108f1b0fa0cb82fc4c109e095891235321168da2494e4e14f5b2709013c24bbe1d697a0b89b064d2c38254cba529bb59c6d102235482fcf869c5314e81fe0bf04f8fc08ffe24a4264e3e36e7a38e9b0450508c3c50da366d683e604141a646c255ba10fa325a54fcfea7e8d1f6390ca190cf10929d0e8c6dde84709c2b66470e00b2a14c29bb36200943159ec3b344922a7549a78b4e7611e8d4a3a5366046c642ec26517109c1c689609ea666cbcb64a93f8cfa12d727d2038b94908d903e6a70279cbd39466188da46b068a0f9b00004fa9643693b3b3833c260cf4f299625299c8e8c9cab33621f104f213ac7d8acd8507cd2b122689624d328f9ed09e8720b (by decide) h (by decide +kernel)
  have h:=go 7245 0x1a440462f7c9d584f911a783c0ad11857dde40256542002011e5c1726813e09d93a9c70c9d023cbbfc31785cce65528d06fc13e0623070714951080bf7516ccb4b5f158fa070860f481a0278c0a85fa575b9406f37bd5a0184426e1b790eac7c09edd4cc9ca027ce73f324a08b13e4c913080b2b89b0642e4e354c7c13c00c391aec05055c827dbc26490fb61d661e1b146967906d11a76ad07e9c7d107ccd8f88b928fa70cc2701f7e3c38107c981fe2b2200acb011e121607f95413a670fbd5a0aafa3a005bb17a50dd14d40065f42a52422ce3e385d84645c09e1202c8ca037873e3271b87c204631f6be39a3a9009f00500106002c3435459d4eb799827384a758941c0010bf7219bdb38003296f574e85fa456505a8004293271f29b310b0d0d61ca4bb66760bf3481e879c6d4880447752838002b4b5d19578e7052d23638b36583aa323f6990ac17e3819f8d9b822ed1013c0109f96c9261acc5a79ce1c13a25a6374750409e0c5d7521583f4ca73882119a013ce861689cb42fce0ad324a7047b245ba72d5500ee6c48813e60164fc1915f108379d0a1b00637c0922f21 (by decide) h (by decide +kernel)
  have h:=go 7373 0x220f7fab200279cc86d0501938000304f72a4bcb282868768e8784742d12d5bcade6c2529caa879128e1398c0a91f23ab4e903674b8e6673213e260279c2603076c524015f28b21eb50278ec980a2371c1ab83594209e4408c857d7a092c307f802fb102a5a9e8d0fcf5a170a46c74400457cece70f1c9f0d488c2c17e00b722a45b357e2316ab06405f8640e91edd791bfeac8e07c1f04f1e390016e3a88f56187caa7b23400d467cc45ce2a9013c802ccfb21cccf40e1d59d78a199360008240e604f091ccc1c418158a50c94e4dc09e040555e772f0c9583d9088e8fe6cc427e134882b1c625dc4bdac50b32cacfcc0b990cc451b109d827cdb800ad5a9b49d14064c42a601243a97464bce202c4c99d297800447529000d21f27b23a5c5889b08f2252a1242329871d4460b51306e9c6562c4c002f936e875d99086587c27c4c2cd4c8b33926c3890c1a24254f7495704f0ecb615854d11a0981409e5da5da4c4c0e08f6b233e527314853640027c20db832d2394f9713824cb6e66a2c26024ab7ab20204f6e6ca15b1887000dd96399726c0526fa31d (by decide) h (by decide +kernel)
  have h:=go 7501 0x39c9c3a3459a0650d06aa8a423c09f21113f6743d0823302efcb65eb1146cd8c90595159909f12d03e7411f02788f8c972518ca10718d98013cb2a1d2305f987d32d896823c11e09613a1a1c5b60d8e000bbdcfbc27a6427f0240a153a67cec09e11f3b66e3a6a04e860ad3acc99013cc0a10c7f90b4e58a4a743ef123185a6cbc5084a15f02426209f070994cae121210d7e1f5792009f122b83b12f00213e51c6130e427c8e40013f96113103d3d16499701be6f0b42909e8436e83d1c52cc43692c394a3bde8e97d99412009167c766a5e4010741116430382b3535d8f0a90bd86cd846f6bab481771084e8d325a9d90e886c1fe58586bb9b760c769204f200714c2656e786cd94e838d72642b543e949b05f8417e1f2b0a87fadf361af47e11f2428d9110043ffb6d45ecce4002a37dac2ecc009e6868f420f4b9d9c801af6d7dcb9374d14d91dab8cc570f440809914b5b3e5e1e567dc26e02535277a7a74de8c9887f802fa8bee999c31111fdc03216395bd09634943ca2e2a02fc13e1d39feb1949082fc13eb7c07cc411e3e17825a17800b23fa8deddf939f4733aed3a2cea4fc7e9829676132c81d (by decide) h (by decide +kernel)
  have h:=go 7629 0x2fc1fe600f53169da4930249fe8656e990d19b027c010a85036661b2204c0604199684747166413c4878d1e7a3e8c48d0f183fc0168530838e5046849d0084c41c2045e8b74b214f39598d272d2c5be7c2323a5e4200b53040e69e29f04387668c42720fa569d141d4a6e4963051d5e5009f2004e8b712294a88c1dd0ab4b6e64cc0e665c244200a9b38966d8bc962a0d8d99906013c84523b7d423a823dc246db79c84a159d526a4765422100fdef0da138fe245a04f8b49ef428c1e1c1edef6cf9499803409e31b0f5989781fa412ac2336ee74a0a355266d0d002b19d535aa2a11c005032ce23333013e11f0e8185c69c75157ed194e54b0211f09827ce878707fc298cf239533208200827ee734a599c82fc0080e8555a96f7b295321854a366356929c8050e71af0940038c311c3b93f7328a01cd33a3822f87c4a2e8ed79d06f8c1cd2af05492abd25c11eebc324a471399438a9e242bb49d4268100380c868999915a63a09e09f1800008f29ef70339953294111728fe9c6cbd2c6360034e301d4231530f8cd4705a64b1eb86463c016e2670cd53162a8fa60e3e23202080e209789c242e2f9b18 (by decide) h (by decide +kernel)
  have h:=go 7757 0x570f8617efd41a93c2488c44e9093a2426149e13494f480605f82f96cd49686ef3a81b4e7309b1c24dec02bc88e381827ecabb63b7420014efd3123730117be46a2464b85d5677cec6cb1bf46406068f717e1945245a08a179104586c4a3dc9cc5c1e66ba8ca71798c0e9a9c84074c27497c3262111c0b25210da86646a90f0e846cbde6d1d85ac6dc34604f04f6335edd2650ce1865b500c27320c6056189993b53834d4d2911f83a665ec65293f2a13136aeca4f2a93666705f813c1fe04f1d027b40c4270763274005dce2a6ae4bc0accc474a464c1fe00faac4d8af922d102be08f0042ff7f3b66cd40b7a65c00f4b121237463ee475868ce28360055094d0ca4f8a474e9f15f1f8a6836b13281487f904e412b8a81f193a1f310fe190ff088f6d59e9b6dab54c3e993305790ce4217474d8cb968461cdab2742d2608607447c8dccea4f883c642bc7e9346724307e4613e29011e0f1211685e04752ab6009dfb0d8aed3c01c5a9470c1bce75248a013e9d9412939ce2be728c13c6430c13d5ae24ac1f65450db0b1f56e624253a000e61bb90d5189908e64a3c3669b3a518d5a681379ddf5e48665c51292652135 (by decide) h (by decide +kernel)
  have h:=go 7885 0xaed4230e30233167591b1821c1f4e13e286c185a8e412d42c017ffa43ea9053cc047802626f19333e380282448485d9a9c6f098a4842003e7a40999790016c39721b7828f92a6009f44f07494951f725be3b9d36768c229c11b129a833c1bc484959ba65c32182fc6c8649c2aecb5667a4f998fc328d0e08e11091a992b0188bc9478827c017a5858c667a608f7c25995860c674e890f2266ca707413e0733209e2e7a3b695879f5a8fa03d4426201ab424312757683a881c00821e41d99902229f703c00229e44faf64768fc91aae8c2b35099921ed74a360278d40e1fce7d118609f0a060c0a3231c6cc4e0c3ea9c48c27ce0d4b24f8678a06918d811e265178da09f047b76cc88e81b147d22104fa01e8d4c55e74f8800827a98b6be6b151004f9869474a5a3d00ebb2b09f31320650cb0594a66e48c3c8c8278e46fcc09e41181805c172140755d080a934385306c6871e3619e644674ead463849192707c27cd80a2be626802e08e46ed5409420268b49080288f12d330ac7d0a39d69e0f8e1857ccce2642b0cde28565580f9aa40c26c87408d74941e0641872dc42e233830049802c41debe7114e483e6413c127832 (by decide) h (by decide +kernel)
  exact h

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
lemma rows_66_3 (hv : Odd v) (h : 453 ≤ v)
    (hk : 0 < k) (hs : 0 < s) (hf : A*B+1 = 110680464442257309696*v)
    (hb : 2*(k*v^2) < B) (hr : k*v^2*A = s*B^2+1) :
    10053 ≤ v := by
  have go := fun i w ho hi =>
    row_interval 110680464442257309696 i w 6 32 hv ho hi hk hs hf hb hr
  have h:=go 453 0x3d1ec26605200013d5ddfcacce8001f4fbe5995827c151b046542b22805d15333562d85466ace00b43218e1b9b013cc5169e0c4c54a89d0bf4780a94f0e67079bc5b3a346e3852c53cda16cda127005b6848713d37027801941c9eb5119cea683fd2e8646167a46904c0d53680f8c9798008f83afa6a64435265c20864bc9813c2aa0782790a54d8210da313324042123162fb85610a1b848c2f53b92e659155738617a29984e726ff1b5416365805895282780a828af450278c9974ac75c6cf901e0854191f903cf0cd4ae9a52200000bb9f0b7304bbea25b620e988357c7d874a38361fe88d649cf01be384069d15813c78d1a59934edc0194f2641604d332c164809f09fa7404f190489a70c0a2436a9664a414619027c4a19c8828305d7b53911402e8c21e6cb452665861a2413c17e0085fb15ca5d9ad8cd332c0111519a1a31cfb98b14000a6197eb97a6402c1b1530bada8409f1686ecc8f7295098352b9f0a8e7c2f8c6809e5c6325e3bee963211002a76abe9c67cd5005dfa296ceecd0e90a320d883a1f1030e8278e4038ca8b8942209e1f0c2a0138e9d7bb3a51f (by decide) h (by decide +kernel)
  have h:=go 581 0x2c527c1a49f656328421222a2c7d8539d06023c0786458168644e6d8e4e1861108f9892e3234343f9aac2139893c322365604f171ec55cd2cd88000501fe009387cf66a8f898b0d08d91af0453900e732d2a39675c49e3b90c87f85cfda727b8ea8175d07792cc96182c13c9504d3b1c04f827ddb2ecad370045795a3e5f9c23064942a4e650c1100d15e1fe2e71cd3e09e5a08ea47ed83d89fd1b9f3133196d4e9794800b9a5816d4f14e4216cb20bc9ed44a7a04f006b925712c70e24000b8dc3cd744a134346aa84346c64e480213e23a4098df9f91786c1738dbb3a3059d3014a101ad8421b3425173235264a82e7074600034298947e6185f910303982566529000055a84378dc337cd992171b4a5e0e7ee196b41e119d0a359f71209e633249069c45262d425388662933152341027827c8019e95fb6b74c37d23e11e62804f0848c04fab6cc85214f8dbaf21302813cd8e5364c04f084c8e7b6c18847931b81cfdf16898d2f02da8d83618b41f487c93b1ead0e40a3361d3e2164932e30333ea43e3e47f0c21aa31b3112f27479447ce461f441611614 (by decide) h (by decide +kernel)
  have h:=go 709 0xad4364bb704e6211f27664d5ca0fc29450756a463640305f8d19a272720bf0af59d0a92b381183a7f11b09661f2d0bf07f802858a3eb309f289023248cc03190a409e04f21e1f7aa140140c1170cd1823b4eab6dda30d111cb8eb2ee2a700e75ea4db0cf8e293900745c947813e3ca948ca03cb4aa636c6cc1a861d51ff684c0281e21dc9a7cc0810132a5cc11d313233a2e85813e52e8649080086cf2be058a724766372ec64ac05f8a8344a5209e9c2392930a84c23d083a139c1c0a6c54005f85091e7d3db8992e02780213e0f2d7c1be4e875680d76325e6a41d36285a2d52c8c8f9a830732864afc66a43cfc8cd013e7c21b72a0b6e9d10811f02a4d878ead4b1b552780f5e12b0f04b150b8909401813c05fa85bd09a000bbb535636e649953352485990cc09e4e13f12e5c4b500603e4eb1223814d8dbb836c6611f302837b53a30120a11691f8ac98cf22cd89388394a3707f8b413e461464902412b578e8431956199d41263526c9b4e567be3289a99f2d250252387e32189c09e136cc434f78e52534 (by decide) h (by decide +kernel)
  have h:=go 837 0xc8db268c8886fc3891e0450ca4e3e404f54a4213adb2143622b592a1def652701d84c83017fdf74e1fe2d0008d3f4176e7636468e0428e84fa90564a1f02eb8e8346a731a3440e0091121226a764e254960098c64ae67a6613e73906b0285e70a927a3420b91ad3904f8048982c6d0d90fd8a11b08903827934cc67d38e960d1334b27a64bc11e021b67ca08d465880893908257dd59cb427c5a31e475087c4ed1d3058f45a6a070b839a6ca427c00a19510279e653d494c05a45a9c3c4abce4ac661d188c524011d8a5259a3108f027802300ffe73434c300413d818cc3fbf40090482fc9e582a6ebbd0b22023c1c726a03e40336604accefad2127054e8c827ce9488494a74ad083a56232843f93106cd187866b0144b108354db8ccd7d3609e6aeace9d8e371b17167999422128ee39f42b2c47cd4e660b04f11be546c93bd232f3910d0410735c553454824b54c3d5bc24c804f985019ed46c0f0884d009e64684242d9a6fb396eaa0c310e8d023cd33a1d04f1a0411e20408b288fcb1524c0109f57cacfb3b71642a20aa3094c283a604100a2876546ccc81009e00ab21eec667215f017e1d (by decide) h (by decide +kernel)
  have h:=go 965 0xc0039d61e2c2b4d0bd898eea65cc1aa7253671a0e948c499912ab1c0ccc1e6a62619619316764f8e8b306c0084fa339ccdb9dab27d9405f9dd4c918cda1f40108f4d6f50ddeaa00002113d15c98018fe06baf4fc949e12ad3a2335ea933303a1511048e5499a08cffa1cbc84127a12b4801c26a11480e9784bb68df3c3a5c04f28dcc9477d108651c23e0e047883e3219464d81fe6c9e32c5240177d0e45b318207c2fca831186eeb5d0f312e001a31c087861420df017e2004f990db3a4e6140934948c06f92446c90c0115f5fb4fbb304f23815cad662a0a9d374883a1703f51ab4e89848a1484f8b075d08465efce99a0b0ca11f2554d9c027c23e0007fe2759a21178c80c13664e3e3c17b412744004c39918917a25451aaba6264520018ad131242708684a6bd88c59d884689c7fd70ca1891d8850e02fcad20f921c09b0a004f00423cd8fec5b7726231a09ed6d7529a000bd19bc85b93304fb651e8f9df9f3c5f3705392a7519a8ecaaa9dc89409e0e64719140eeda16aed6d29aab85309c804cb48016199d973b3200052d72dcb6c33826080755d3e36659320042fefe342f6a17e5905f8019ac75e3338 (by decide) h (by decide +kernel)
  have h:=go 1093 0x1016829588436a36c32731d2815ee11f1b0448913a9d2720bf023b1252c2d2990983882f342009951d7cccb9262613e183c13c36e479c0d376d2404089765a5f7b1cfc003901d41ca512076d0a9c756fb3602bea05e6a06604e8d000f859bab32b19bc252d8869680320028375cad5dab90a29a92b354a18a4059eaa91e067802de2e6bac1150880004f6a1bd6cdcf0c017f4acfa0edc7202fdffb912d2d0af95e0ca243b5ff8a5bc978253c59f9a106200383d3e36429bf62dcd2269cec426046dd0b9d2d3a212300155184e0c3f4402bd1d04f6c6a729400279612527088490a0a7889f4ec8e81812d410b0e1200b8280578ae19e6f1e25107405a3e96a23ec8cb0046ec58dce5149c65908da7040204125fbe2d427c7ce04f21506c19460e8df345ebeff61f3702788e132461638f211d6c4f342b1b105273c3e353015f3e561755e8f4493237a32eb64872b3704140a11c7097200b80e112ca725285879d4ec11af3e50e7e4d96335ccb009b1410578c986c942426986c9f2a0c01640027e1b271edb9d1d64cb13900492dc52914f44a7443cf884cdcc97013c93e52a70b417e7ed3231a1936 (by decide) h (by decide +kernel)
  have h:=go 1221 0xd7e322d9327cbdc320fad4d55752723af4fd6b3131cc5436c3c712861504f0aa9894987fc8002fea276e06a8a0df107a879b4a6819c15300ac4ac11e00b99125eee4f0cc605116aefb9d9d92c26c6f86c076b234307b7c0b70f308cd8072c8aad119d9fe9d1385cb419900f8d85f2ba3a3b1b4127401b75a11d300e1a36108944758cce0f54051d4964160c52015e00881584633f3e68493ea288c9695001961732161a61279490082fce1733949183652f3223e62539475162f2408bcf37afdbe0e9c800bf8c1fccec74f4a8c4016e2f845b5311eb34f8c8e1e609c6b252737153e1d9d6325604b909e1d71fca632881d8ce80466427c70157ccaaef1c2149d0357091633c2366c58d0af058d267390a1107f97606c941401961a03321036c913e3604f60e73ed7d36707821a342d6a309f1f0e20d4a6a036e336e58d84f89eb9d49eb84b05f81f5e3199f83214905fb2181fd70327417e1385da3b1d0cc4c13c6a48584c8d11060702791279c359193826f6a10c74c9693a53e2904f1614da4f5a92064c50038a50a11b2e240e062752b2b6f72939047900593213d5a9e82fc1a4ba162b (by decide) h (by decide +kernel)
  have h:=go 1349 0x18dc22949013817925e1210e2d6417b4d23e74d0a82656c4802a7a4213e294944e94518c7cc823e604f005ae4404b729a1032600b3a0ad89c9a148a90896732283d56b7baccb63027801c40d6f9a9c9362ea291f725201f1692804f4e91dcd96027823c00c1ec82b34330f0f48478d9344d4c66111149f9005f9724e96f51c2635ce00b51a9e36e514806104aa19432270993c21762b225e4edc7ad531b25189994303ff626d1a0ba14487cfc2953c43e1064c011e00b475e9830fd0107f813c3a65b732438cc15e70732503ba92522d983a09e2839004a560b566c6e002002793332d019ad3636c09e0bf0f105fb78ac858b08994304f023c1cd2f6b7e9ea491f90746413e870be462a52c851019ea9398d625a72093011e940fe9cb93f0650057ff75ddaa182780266658b9a9c0607320b16949366cc82fc800bf6750d6a7a692bf8bd6cc9f350479ce068c3a450d9cd1978b98c81fea099bab3f36ce1943637e39b0e9103fc1fe219329cd430037878ee1a99827c89e6598415cd887f94419e18507ae65802e1356edb59051b5a251aa1640f74ab383289827802b4ec0e46e9612f2259921001b0e8850f3f340bf30873c558579e9518c01ba1d1e (by decide) h (by decide +kernel)
  have h:=go 1477 0xa125c975193013d929a2ad2b04f937203e4e12acec5b8db8bc3d58094700478120478a89d4a4e803e145a4018028eb7f3ed4cd8c46898b993b78d88698102023c0179e3dd4333f1329c0bf236303bb61280e0e6a427c8804f02009e0112512c425646013cf0fa254581f132206ccd753b464200203bb8fcdcbc938ae97c5a520ff57f68959e0d3e800279732ad4b17262d99410e5ac64647342b3c1d608f1f191ba1f1b28bcd80c9c01711f314edcd413c494e852f5c119f8800ac41f67c768e55406413c01286b5d25da7ac98c8a468720011298b0d549c62e4a3a0008298c3c97a6811e00bc9298a6607801bc7caf6edab35324e9896bb53b424f8144209c7091dc272b466434a7a4e008195d101d0cecd9236dce208674010a383fc975bc9785f8e53566f25efb264d080285cafb5a819823c85c648418184fd5383e62600b6e3487edcccaf3361edd212e102816569904f141a4c6d0ab80a9330014964286110cd8433f2161687f040ca1813c0096fa0d4dce41461918700011044f7ea7493a013cd4eda50c8f385091e95d561ff179e827d15888d7d18d34e8ce12145a51b154a91072e655a9983a5471e2724a2be28 (by decide) h (by decide +kernel)
  have h:=go 1605 0x9e2491d0ba8993a3059eeed692926a75084e89942e464b013caa562542e3367a54fe65813c5063394e84789c1bea3b07cb0f3a72c0cbe13b82e63270a124c1991132a12b528e24a4752646a51b2a204f005b5dfa210fd088c16215b2fd7253a712827c361837c284c57bdd18756a13908c1f10ac883099df4e42434b42b1d027815968d8a88d05feac225358118a1a73a668461420ad69d3120025d6812d506664e22d28f3bb83279bf8e98009f05bba10a41fe283a234520f9d3a31d1b419d413caea4d88eb9d01a1f41940c870867c9e8c960000b68c15db333251e91e8475a5e000c50a20b32607129544e11281e17ec3b34264480f9da524813e38a9b0259a8c3d05f80209e4c6bc7d9fa486302b7d94a7befcf400019e94289b1ba3e0778d87a26d18660d032005ae816d36f51c801111ac2330c0ae791a7442671224f2749d3f613e24a64b14249529b2204f802e6fc0dcdce824a303abc9022a0e7c70005faa96b34ecd0e00827a02ec3bb91006b26406013e09f0278a01fe417e1e314a4a947877c990bf11857cac931083870da004fc82707577f0fdb48d95941f9f181f (by decide) h (by decide +kernel)
  have h:=go 1733 0x4b232e3819b83669e3b4d208f088da128386b02603e3209e00827a2a5d659ab000b95987e3560d405faebc6c90c18f0f8d83495084f95544d9e004f330f4c3e5c04f201ac94acbccc8e91d1e067876bb149498786af3624c649f494a48db3436d216916424f034f92564ef46139d9c01407da286a647002a056ad33d351475153a787d4e6e005a6ef63d6914dc0b7749c702be06fc2c19d320e013ec8664a811e4f171d3ed9b3a0ab7c944e83ab80368617ec46ac346960b87463b550c80c100b3e305f8a83d46c2b65fe6cd0d66487bb69f2e0416e245cafd0ef3e869600bf0919291f11a230e22c0108f71eb309ab550db309d29f14682fc5c480d22b63080e9b04785bd612ba58cea0000b11549067c56368411e549c648c13e84e2016958c8907db6f23a641811a8217a1bb1c78e899b4e4fcf9717e4414e3c0bf084c80209ebf8db7b53a1befad588b1919aa37e6d16c15cb5e5b3a94436d367408c016f6847061036064ab9586a9d3eba707dff61d150f08cc0c011d0f3716e1689d4601be04f0e845931307f827c13e280478c0d229c2c7de1907a03227f4da09925a6ceca4a523d6251b39b2e22c8b4a360047a8b6a9bb03997231822a8421fe6633 (by decide) h (by decide +kernel)
  have h:=go 1861 0x10043fd78fa59b73b161b84636f7a1b60b06443a7070027ef1db66c603688802ac8e082dcbcb6026cd946c13c72734a0a94401c051b0696cac8400098c0f19a978c08cb0ef5365c11e0615720029f2783ed0dcf829f874a3a5037c0ad21200270786a9a9898c7da9aba84326c4003498d21a73a09ec1d1b377c70a18228e969000279381a4af7ee430ea0db7cc048b4d84fdae978e39694e023e51c6237159386b22b5894e939a540f27d55f3a1fe5204f9e5b16aca81802dd5fd136e6a40f9b04f722b94e780ac4e8016cadbbcc5052c1feab9944bdc3cc9f84673a0c84d96064b9f407f36a4d41167894702ef8f8278900069e9518352e2002a01a84439341bf3a1091929185e25590212b49f7398a48656a7c700048cc9d65b84f8f1111c859e7bb42f3a484b3ecfb45253460b08f209f065b3e7e11f220d51c3ba3e7811faf0ec4a24c9b3817c3a0b79dd7e32843c8e2218ae2ba1390df808cd0f4f8db1e9868c853c8d961b66d4a027803a74a8408fda5dd4a4ac2b14d234424b6269c685ccab392483bc1690ae30d08679fde109e04abbe9c745ebac463a400fcd90e7b9eac87d1ccc830979afe4e424a62d48c589c17e0087f821d145b414a (by decide) h (by decide +kernel)
  have h:=go 1989 0x93c1ac84ad62f0ff29213a52a29367e57f06846ecc4dc00c3de3976b1d936aa09f44eb1292e15d528812d0c867b748c9b188493daf230bff1b1808d9d15bd6af29387924a95544fd3313c12e8459798753e6e4877b1384023f3595ea13f267cfc00382fc0159b34d6f7a7c13e002e0d29530d69f56bd365c63c67c7a93b95a64fc51524666fbc958e05cff20b456e326a126b78bd9994c9b3328c9401902fc6c284a115091c228fa52c08192d5e854d8c8c676a97a59be03a616e2f31474333bc8c6c2e8fd34bc900046d1d591ac25d4a49de3e640bf0c95904e74849f2623783a3cc9c13e3ce325836d14d5a4025f7d28a9d102c4ec91669299222db194ed264a8eb276d2df3274d009e04f72413ab113e27d41f92a25011f15aeb43a2c4a2283f86c9c1fe48b61008f0b7d95a4fd609220470c9ff4a0e4a1810140928e8a787a6d09d013c13e77cd23f0d7429400128cecedad236c951c847c09ebba3262103013c0009e4e4177662212773a864027840206401605c755996874008d190053a809d101c27e9d1b07f9e5f1b1896b5478518b1cd9830163bdaa64baac428409f05f86d93801bafb1be8bf3e (by decide) h (by decide +kernel)
  have h:=go 2117 0x2fa12c4624a60bf7c2ee94ac31c3624229a74d0132ae09e3e4a09e3e30054e79226618900349bc72793c73b05f82fc0175505657414c00167a12e0cc0e5cea284eb8916b4c56559e5090303beca525330d1480961d28f827d4d6d2565f8b9e03801d61b19c813d3d79499d06dca449d2f72ab3e802dd8d9319a2849d31d1b208f1dc274e68c9c9a1aa94a8838466c18f69a0742413a706a711b3d3325807e1b04f43be74dc64dcad7919c75cdcca38417e8d303c8694e45a243ddd5295931a17e74e325c23d3d4a726484cc57cc20066075071b88a7506554f1c04fa3928243421fe28342209e2f34e5305e1d4c21019928e827c11e00847cd847a19a816fa0c63123332916fa3240ff005df916e5b9c93b4905090104f8021beb7411d53496a42e11b11449f2d71023b86ae05704e8e404f0709a2040b74204fa60cc8b9d09f3c26b2a635246e0a9b9e532c9e64ecc9ca369c426a6589e8d29f3100017f1b3330b8032d538b146939b9cd06d681e212f6861849df5668cd80232066c80802d999bdfb73230a2724e3e7200827c35543df7e88600b741c06f1229d013c0129c2a5327e7c4d0ca878d26cbd4be9d98e9b4e251db8cb00396920012872b1f009e00b8c5952cce88ec640084fbc8063807ea2eb932c1696146cdcc00429c62373d36 (by decide) h (by decide +kernel)
  have h:=go 2245 0x1356cf8f4a64b11cb1dad79b2a1ff8d82e45f98d8679c58c260d0f519002a35e10d9a0a4d73a0349953211e702784935cc907a63b33b303ae7f2af526c3f61109f89b171116c646413c60ac1393827c11e04f0547047802e5c23741ca138915f3d1c21048c7f604cac01d2b25218aa84d401813c2746423cbd5653a405cd9f09f04f8154ca2265a6c0008f21b6ee8dd34920e8423c8a0e0537c9c81d57886c0190a32144993d5e3a168388d3ac3c680686ade840acd241476541408f8390c8d46343474c0047802c29bcd199d818ce7d8f7a3a64024e8cd49106c4ca170069a4f6c0484448a09054dc817920022c68c8bfec6cb4c2013ce1e29f75e53b069d3405b66997908042823411e2b027a2e81f3ff33d5a8609f37a31a4e4f19d4110241181be287ce9906623a57544530b099ce7c00808c3975ca4120098a9992cc33304784880252c002e9e999804f0a0db724613e9a51b3b300427d657926f90d08ce413e1a3093becb61459f38601e11e2e70e9895b8c82c09f6a52e111c408b9969fe726c24d474190102360c83b7e49c1f303994ce7f207cd820cd1158948dfbf9946 (by decide) h (by decide +kernel)
  have h:=go 2373 0x279cc86d050193812d5bcade6c2529c91d5a7481b3a5c03076c524046e3835706b28413c88343f3d685c291b1d05f802dc8a916cd5f88c5aacffab2381f07c13c7804f200b33ec87333d240e418158a50c94e4dc1ec844747f3662605cc866228d884ecc0248752e8c9780d21f27b23a5c1ba71958b130b35322c605398a429b2027049027b73650ad8c5a440462f7c9d584f9104004023cb82e4d19ccaa51a017eea2d99696813c60542fd2badca0013dba9993943080b209f6f099245683f4e3e883e66fc787020f9303fcaa09d3387dead048459c7c7037873e32a8b3a9d6f3304e70f574e85fa456505a800bf3481e879c6d488052d23638b365809e0084fcb64930d662d3c1fa6539c4108cd0e08f648b74e5a9f8322be211be0491790a8386d004e9022166848200e84f9a489baad0c41c2d656c4a09a1635208ec74dd68a6582fc4a932617e0b16e9da873a98013c3e264250279c858213c12b12204f092ef875a5ed671b44088d520bf3e1a71938f8db9e8e3a6c4141a646c3286433c424a743a3802ca8530a6ecd823d1a9474a6cc0d12c13d4ccd979c09e72f4e51981c19e13395666c43ed12c49a651f3da13d (by decide) h (by decide +kernel)
  have h:=go 2501 0x9223113a420bf05f2d9a92d24dec02bc8845ef91a89192e1a3dc5f86514b83ccd75194e2f088e05929085ac6dc3418c0ac3133276a706d5d949e5526ccc00bb9c54d5c97857c11e0085fefe76cd9a819c506c00aa129a1c824db6d5aa61f4c99b9b564e85a4c4307e4613e2900716a51c39c57ce518278c8db0b1f56e624253a1b34d9d28c6ad340bf07f9803d4c5a7609f0042a140d9986c8838b3209e243c68f3d1a1274021310708117a2dd2c90802d4c1039a78a7c4963051d5e5007332e12213320c411ee1236e3f8916813e2d330069b773a5051aa933013e11f0e8423e13200827ee734a599c8050e71af09445f0f8945d1daf3a2389cca1c2b4c7413c13e304b18d800d38c07508c54c58aa3e9838f88c8b8be6c6035545211e2efcb65eb1146cd823e04f11f192e05f987d32d896800bbdcfbc27a6404e860ad3acc990fbc48c6169b2f132995c242400213e51c6130e427c8ef421b741e8e296621b49200811bdaead2007f96161aee6dd831da4b5c990ad50fa526c11f2428d91013cd0d1e841e973b0809914b5b3e5e1fe00bea2fba66701e5171505f827d6f80f9899d769d167527e3f4c14b (by decide) h (by decide +kernel)
  have h:=go 2629 0x8b04f16d2d1991371190bf227257b41a5743c2338000596ae3a95e9a938c9906400417a34f0519672449c052c40400e1d2ec90ed8dc08218e68f84f943a6c47c8a027ce05c8b1c7c6210f70c02c29909b69d2011eebb84229e3205f80436eaf2c3a4493a3600213e85d300b5391b04d82782476ea7581c0279dc83a11e30305b814008f025ab4656185f5e358a0acc092b463a72049906c13e00b3bd61f41f9f869a3e7c75316e708392a86511a183bc6c27c44027c6a0ff56582a73248d5294bceb518e973e64c1316253a7490e52663993e520ff21124139959d5b3ee3801da5e95701509aaef250bef5216334ad9d3a360028d3fa119970581952bda341f71e0cc432ebc3d7eeacf50033efbb74dcc08707d384f8a1b0616a39c0141224242ecd4800b61cb90dbc147c9531da308a7046c4a6a182fc6c8649c4708848d4c959823df09665618027c0e66413c5c01ab424312757683a8800229e44faf64768fc0e1fce7d119c187d5389184f9c28bc6d04f823dbb66447200209ea62daf9ac544320650cb059481805c171c78d86799119d3ab5189420268b490c2be66713215811ae9283c600b1077af9c4539 (by decide) h (by decide +kernel)
  have h:=go 2757 0x27c00dd806f3b723d9b4fa1231e70427459e5abd69305792160982d891802e2e649acd88e3a8a60959f4213e2d3818389042a490510149f62049b2f0a792ae61eb73c01f445d0d6f56fd5cf86e27051884f54f23a34e6cd1207878f02fc0172481ab4f43f0103045590900520c77e332f3511b11800f4927f5669610f108dd08c97017632c34000be08b354d4cc3890e40fc3e19e7056419e670d2aa0da34a02cb420839533ca644071b64a273e38523e389516eba529200804fabdf8a9896823cbd44742f2f0279d0d24a4e4010ff84ce17b33922f9e423668d2ecd63494f46784802d4dfca2bb35185711383e005670488393a200a2be1021ba41b2910a71f277e449c2049fd70a478611510bb425afa90af3264478430969d19f352112723078827c00c1206626a90019e0e80a8c2fce3a267a3f73b365611888cb79365809f0478057f45a7040a6c28c5d3c6cdc902cb8fa2204f802ada4f776e7639b3209e893cc523b0653c39144c6013e04009ecef70ebcb0e020423362d18d959908ecaaf2301b4d907827c5e9e58ca71d (by decide) h (by decide +kernel)
  have h:=go 2885 0x54243c1864f35e11906f8649dcaf3dca8d14e7005ddf71bea219f81c4cb01326c2864af8c41d1d84c0058337ef34f4e15981d47f78fa320e68d90590a530300e4d68e809e2550917ac23e148dfb4a314f53a643be6429899c27355be8615e3e1034a1d1d30ee6c59ab281826887c78802d49a2aa2f4d19f9974a3a4016aec9d0b7a6806a51f09f13041e1c5a100415d09ce29d2cf32846660b07c7c19e71bf42e62e3984b50e90847c58750a4a4d64a4f8279dbd109f9b7fa4a6412466401020c2f0a09b3507599013c96c2a6e2fc84280c368ccc7c80d83272f3928569304be6c48ee745882a90d2fa3b0389378590eb74d9c0c3710803c63083aa6248023ce246cbb26f4a37e2a22e99475bef29340cf38a2ceb4a985236802caeee27b746c83d801ae884a1984f928021d36c3a6cc3c23c4071a80d8017181ab8b74906a641d5894f494e90f26ac966ca018b9ea674484a6a4c743b138278bc0f08858bebc273609483e30e977b0753102a2c0f39b230c0ee6468823d0852d3a6327c6b027800acbd55eebf50b0b48b00d3fa38a1328e29ea4277583260757099191727b462009d303fb069447c4e6059f231d (by decide) h (by decide +kernel)
  have h:=go 3013 0x65bf9b7ad254c9ed3636001af86da67b406d3a302fc7be1d40009eb7ca7b66b408f0700ac3a903c0773211e4152a4678b2732c2d7b2a6c9cca3080cb01fbb9b8e374780d8a8ff3ed28c448fc343f901d1d332808b3cec8b8d85837c5e8ff14c970cf8f4be201d2f027802ddc9dc76a1b0e85489a2a20084f8773a52395979b62153f0f8c818240e054509802e0ae7892bd3a3200a12cae54904e8813c3036cd95a4c4c922865cf0c9e03b46d5acafab4d4549da9312201fe008a7b1360cc6e8e8729852d6131d0bf2100770232d09b2f603474146a28200b06c3a3b30c85ba350310719427272ecbd184026f320b1778a094624cb46088f85e4208a771c5a4826c37a71d2ada897e286cb877d987991ec8c0a3536b03a98989b802027c13ee863a3333813dc434fc62cd9eaa4ccd4b1be74c4382011e08f054436e3656f19290b9a2f609f228fce1b1746dd8746835b665683654717e6521e20b4609ea68176628a04f2728cefc68d9d03fc902c04f0a0e9d04f31b28cbf45a3c0cf334e9945002d0cc58a351971d07f8004b44b4acce4e6f62ce8f857c9b15f3801c7aade0d556c2c57c813c8d200a5100b89918d803 (by decide) h (by decide +kernel)
  have h:=go 3141 0x3660702920712802e48b9b33e0e9a9d4804f2b011b26022049b0bf383000209ed59559ce4e89888f85f802db6f4d59b3c4db19551c138da8d9814e24da004fea73701be0480314a115f047e4950180213e952884db9d92606e42c8417e00564bc5cd6a38cb27860a59b07404f2186060f00e3d2745a04f0a75c85c586553a3005623310047990c8b306c2965ca582ebe25242054ccf989100154d09d09f02538d39f9827c13e44677ab3b608f18fd364e492284c4eee7524269d320479c18c81282adc1169bd5519c211cccd8e033cc011964730a58e8c18f69d38d5951004e1463c548d1d43830ad7ab6a2cef169f02453a2634353f0e2053b4ac40059e9182f6914ed264d001c62f0daed007dd9d351dacacd163ae47f626e2e32036d22b18eecd8e43a0a67f808cd0005f1189939f9998aee32344392430d910fea36a063654660cf30d01a2a8fd2650980d0ab82b738a4520360d145197a60085fc2ae77999e2c8e89483be64c409e00ae1e7a96e4f0160cdb90f887a3f168ebc213700179755c59969109788474200be7bfe613b36319f92143e062242d8a1d0bcc827c2a1e80740c3989ccc09e012 (by decide) h (by decide +kernel)
  have h:=go 3269 0x81001c06461b059c8ec7d3a17e3e4105540b4e95e66f0c1b642346a53548daa5083e40172394915bf350d24093af5d519ab2ac9f09f5392f293f3eda74643d9b526e0bac652f7817a969f0c1d84ac8b1d46408f00283237f357ff9a35154dc752907feb4d8df90a87dd46cc060a10291e503c33c01750f7d90c14c26266c3cbc983249d33532370f9d9cbc2b46100fdd0e8874908d972f3469b3631c406960919f343909b6a72032001286b9a83b380c2f1fab03387cd9cb1f88a5da4cc1c240087fbbc85b95c8e9a2c447435538b4cc8704f860e1563e94919c017901ea1b904e4e000cf15018a43b3e32167981692abccc80e1f0808091b193fceba134057c000cfa23b0e9e99c17e1f867cb4cd12188f47b03561a1a5afc396844411e0ff221163438a8071b628a9d0979f983b7e96bc9421e141978bcb00008fc6b39419b1d866c39b1b050f2a947800413ca2b4231bf3e200a9f494b665e306ba9c5d8ca3104f8026325515343813c014d18b9998c1e960022e2f4bdafccc13e4634929a6c8f9f86b7cc7c7400a06e59b1e19b2d05f80027c4c3b1a0009a9ee32a847636cd54678523a445611107f8ade5152e3300364e88f9c629f3c (by decide) h (by decide +kernel)
  have h:=go 3397 0x1300413f6bcbfdf7a841c01485ef0edc9b109e6dc63e43e640e2237e250326007d32d0d611f1262c952ce009f49be8293220227235aa876253ce121fe648b0c727a4b163b5808f07fb5e5909884fc6f1a749481e085bd022cad1d9091f05a39736c1c1cdf84cf9010c783670d2725d196991aeab3409d07400b743da47768e83b4e863e1d2d00e469d1c2002aebc1d00f4d93a265c0166b894052e3a7813ccddacfb318027c01742d2fc83b3f027a31db94949af31f0c4dcaacd460fd462af6a132000ca5fd29ab18b09b0d490aaa13302780ee5a72827039b6bfc8c169c80b247ce84b42646604f839ecb74f49e0a5029f2b94977ad19c209f511db6b42f380eda19684f8c81fe0bf0d8c364f91979a53308f21fdc3a4e3809e0e7f3497f9bd45270da0647b81ac39c3a0e33d084f89e02c384832b02e34f184ed089366682fe4f62b4041f393894e485892860240182fc9880c92013cd67e364c2972c946ce0a2ace8fa6432b1d62360027e4b9d2dcc80008fd30d676d602d10931cca021b42628fb9b09f0c28d19d13e43b8d66413c0d054cc554013cb4e0b112e2b3190406d23c2ee9ea4827c3f23c9796027ce00402e9106ed046806583c11f526a0d8c6d3e052131240cfa31c (by decide) h (by decide +kernel)
  have h:=go 3525 0x1c4413d087bf1e704fde72b411191173a03c3f73213e5a063ab09f2506fa9b09f122b5f08ac7405e2f4a48162c3609e7139f6659484f8d8678f467a64f8b0c6f9b6f29da7924c1c660142fb39d4f69b48809d751f1d3113d97cc4996cefd3af7791b1b813e04f071b21637065a2415b12813c09e1b2359cea1c3a7c91f72827ed29eaa193a82b0c961c0369157108c4674b158e8304016b77d65a209b013c1c6df3d2b0f3980286ffacd6d927c45cc641e727cbcc1fc3611e115a81e39813c4c1fc1d0d0bc74bd11dd1d1a34fe3e1beca1109cf85d5236870c00427d8a36c3b720532a20bf158d14e15010baa9ce186d8d49bbb46043192e2936754a671198842a77d579202bc54e64849c12411e009c5cf912ecfc91060db05992e3e358097ba7197327e60daf0e8f2b2f5d4bd1237ac6d9b92e4b760651480213e57859c0105219019e1308f9b5e46efa26e410ca6800aedfca20761a1c0870f8e1c3cc85f8022a640ff248aa1de532cc8042fbe8a62be08cdc0029aa45b668c012ce694713f74f81bf3ee32000d8755a6ccb8802d3f477adcc1200a27a12143600004ff12ecf3339 (by decide) h (by decide +kernel)
  have h:=go 3653 0x33b13e50a2434c5229462a4f9a978fea1b288e980fef04ac1006008500caa6a64d1bf52a6aa094ccd10a113830997822c27cadce6cc7cc4d8576c32f19906a74e741d1211c007df211cae3dc14ac495a341395b83a3e403013c1fe0583a30d4c802e4e6c38d58e0e0bbf323a09f00104e9346af4fc7d23680027c7e3cf86a9a04f06c52849c8f57908478a013ec1c7c5252a07b2008f8cc9cccfcc623b215869587185002904f18111e5a4eb1f361a031065b5a895e406528110f0afeb8a1e6831d9003507460c9ed1d6301615e3a573a2a98dc1b3028e954abad03231c9c01401af98b58e741052c1eb48cc00f164f5aee4d009ec5e312f834d9d813f1f1a1c3cf41bc4fc988cb02d24ce77732b2f15f03daa12728e9c827c7260f9204e00a5a307e02453f1dd4cfbf1e148923ba1b1f000009e1b9ca75b9e833d8969d0f98f4a7c463642545e858cce0096705775c99813c1bd13979621c4c584f89464ec3f8a44a00278402c250e926be466a10d89f535d046680cb0c8b0526795a02a21ad3b09f384804f991a6c2604f80290b7c1b6ef8ce854817e2a5030bd8b608d111e408a44ee1b3209f30e0cf12893c9dd68278b45f1cf8ff802e4463269ba992aec07c1f (by decide) h (by decide +kernel)
  have h:=go 3781 0x3820194993600a4acd0aab4250178469ce1561a8413c22a305f88b923af1103286c11e00be86cde37280f8d1b2d5c6caca6c650050937365fc34a087f9ceb70cd989827cebce58c4f403ac94013c205f49b04f30578cc6dc658022df4db2dcb9ca8d70b3b7b5217ec6ace9fa74a1f655b664c4f23d8a470a71a94f000092b0dccde4cc9f900027a8f962e0b8e844e0938022bef38e71a1fa08f2dd02d9608e9a198243af3118d11920b3a01f7c7c5c37e3e8d761b8aaef6dc89eca86cbce2d8c09d11b900539affe666427e15c4c913ed2a54b5fc74c4ca89cfa7fa3262c6a3209e705f8cc004f5c565665a4047b5d86c9c1e11d027c13e876255227a824c867b61b1f1813c94482fc284f8d0d0ba0cacd58fd7e2d139d26a94e6cca39920b273ca2343e4c0fb693910c1cca29f595264fcc443776cfa08f1f13a8fa107499cfe84a42409e10586847ae62f28f21ad1cfc48d80210a9d6172940bf7d433e8294a7f3aac4884114d0b77c674a7227ecea70f14b103e2cf19633702be3a1842566a7bd32b0c765ab3d027802aefdce1b44944519c51cdce3e18a297d085f80223e3ec4c05786c40002bcb354d56b569cfa7047ca25101796143efc559009069f027ceaefb17a21cc489139000cf791f094a46d804fab22 (by decide) h (by decide +kernel)
  have h:=go 3909 0x4f005384c21668ec00427ca7affecc08f23986699f03263a6402f2a4b10069b3504f240178f752751e4a4800717aa50ccb413eb8ec7c8d98e9db202413e00803692e6bc75246a2181cb33208eac8c979b181f1ca337644e420ba50c2f263013e1435147f29644e90338aee1b5244edc3928b9e88a4dc7c6cfa35130b031e000847ed1c7e2d5930652a13e632967ce017e44bc13e8b0c0106301e5997876387c1b2b98518c01290a9cad528088658c0abd89d3b07e9a05363a09e2502028cd3c8551793900443cb3c5b9803fec4a9441d2dc8ea20b1acda563c56642d645a738d1b08932883ab7652d1b3046709019be70016a8fb368823a2ba7c86953862d1f1b7774704e3e60502439daea49800bc278c413c624916a4e948c00423e409a3cbe474211f68c3bc5e6fb825442351967ab87cb8979c3055e1397037211d31b2f0cc922647817e893ca2bd17813c5b22d17a634e42287de4ae263521919a328a88029a0115677e6a9859e9cbeea529b027813c34af21330813c013462ff4428e8e4e02cbe5d856ccb1d32302420f2c49898e36c90023725b4354a351d36f5e1299e84c54813e2f1df99134a1a13010908f457be2934 (by decide) h (by decide +kernel)
  have h:=go 4037 0x32f3453563ef54f9e86b45c54ca8e9d700427ffeaf9c87acba6a15d2abc614d09d11c2444208640bf718aa126707c5234096695a05d95587e72148c21af2941bcd85fa0c75eaf400a8d49f1c001da276db4e92d19443de824f8b87a5a2c1b480813cc2e08f001217a559af70133aa8a6d1b0cf113284c8c354c7cc519f14737b8fcda9942315d6e463f316c84302728744681b2d3000b0cb7cc6f0511d64c3979390e5a99300215f485c415a344c91959ba4539890f13494743fcdc3b364a27778d2f1134e52780c749d19713f8ecb3a4e6105023c158f939414e723cc40270278489001b2c2d127316d3c193424c1642be00a45be305c9f100c1fe3f6be5213e1d8112a710e116c7c841251d180211f7295ac66a2e076c73969309cf8e8b8190bf1c011f0b021d430327407a89f04f13013caa34fa270d0f32af2005681cb5f1a560df7ba31d057c40036051534196438d794da3e6e5c8b8ead2105f813c188bfc2d3c34813e17e22cb529e9f22e87fd4c8278e4005a992c5d9978551a7d0e027c0378d92013db750a56b2b40d6a4344b94aa6726de8f3f07f80211f770567ae51813e00b273e9bda9d998022cd6656ac33b2302322e835509e2373a17e3d (by decide) h (by decide +kernel)
  have h:=go 4165 0x11df437e6e5e4dfe9460f218dfa109005ee6a307400a002dff1453338f5d2a308393afec642b73dbd188c064b809e00014152c9d9d9448c83b546a4c4e444dc569186383cc84f8a59f79d0028da40f19a1863cb0baa50a461a213a3a4ac6d5085d864cc14f8dde3490d5c31f56e57e84e0b0535ad148a978d14e4a0e0166a2701f331407690c6cb96e1425bb3d2332372cdb3572ee5e8e8802f56aace353207355f97846bcf1bb0b08c05796e9da72a02785fd1e2b2c6e788950ea72715a4b49413c01729e733b50f0292a83804e9c27c7a71fc95fb1c96742780bf0ecce6a58bc09e007a74e03668f013e490b847852e88c952009a6d8c1cedc726600bb180021dd9d1d6c6dc3404f28053e78c36704c0b0d53acf0a06c7450ef9477362a13e1e749868f258809e77d8e91913be68a48480605fad7910a0094c76773709f308ef782307ca7c27c7c0bf6b40595950e82ecd77c465c9c4a552c0eb1935338c3a92f8ca526e16e699191f1a485a38c969944210b10344b8e52f1af465ed1543b0ba6e849d1249ca701f300016e1a96a5ecc9a41a595c1b47009f05f8777a3527f44a5512a93d1c890db8c8900586e705a7433a (by decide) h (by decide +kernel)
  have h:=go 4293 0xc7a34c1f8d79b63c541f6a6c489bde23a0d841a0cca433c5c2b34eb00550a4609ba3101d1a4e9ec64c4d2152a57453949b902785559f6125ce4679362d5e118c47d4fa59810c800591e2880d51443c6433c424057e6c55ea8efa8a63a704f951c3a1fe55b9b43300239d1c30f4d84f912845091304794e86c27c5e1802e68d33a6668027c6a443c78b47966e665525d13203611e02783857db814f0e672d6ceae8f4217e08b0c1bf0cee6d1ab5b3606e0f46d823e0e03bd3a39db40009f04fa31a5c15efc12b2b290a7aa6c6897c2794bb80d86790009e6700580176386e8a31611e8439a3b7ec7d1dc164faa3a742e125674eb8f05626ee027c1fe211149813e2070e62134ab2822bb9296a6424e9c813c0800147fdb6df7a64417e3859b2504f801b6802870dea094e86d165990b4c9ac88b9a9f3ae4322161b01e84bb4464c52086580281b3fe407e92581567d79119c3fca2d794027c0059f3adc8f45430004e4ccba2e417a6d1809e4a4923f221428ec65403fb4a148b261c487582c467cc972a1d0e7c4a20134a56be56c682f71b090382e7ace6552d4d1e922ad9bc32626e706d5240e00b39c33c6e59b4ca3033d1e03609e05c0cf629c85d942c3c884bc80213f7a2bf666723074c9d334c971285d8a9c1e1b3330056f6ed30dc0d02274c272b069c2fd3599d40 (by decide) h (by decide +kernel)
  have h:=go 4421 0x1dc62140e9280667c74275d5928fb48fe8dc884c005de4a47ee3f3a34258db878c80650f5cc8a09f870782addb1900c005304cc56703664fc2be600213c46673b4257bc744a6464170ca0970a92ac444855209d843a3268882f17afced4129d00ff13899ab4b40129d180816f8cfe2a2e17eba43292043c15e04f32317420d82da7a13004f80234c8f2e73f210fa89105c013901c674fe4b494996488b8405437c81be2558a01f106d0035090b79deb2608ae32cc10a6a437381521ba124e4569185e88cc13e404aa30b090849a2522027813c017494ac788fd38819cc4a880346a539e604f99827c17e0084ff9070e0d5448e90c7e8166cc058536c327027aafad21b1b39013e8b69b24208f001ae027acce84fe0cf005b83954ddea591dd8e94740b83f463a08f03fc1ce6c73f95dfa702fc014f4d664373b36c994a97774ac6e49b08251d200a10eb6a8e4c817e00b3075af87828215f020318504a0f01389d6188480626b1c7d877a74a6e1ea32a18ccb2d073e882405c4c8b49e32624a6a0f31284f8ac017ec2cb425209f23592125089b8d563e074f92ae61a131118a89d7b1283819d95d94ed4d478d4e291e (by decide) h (by decide +kernel)
  have h:=go 4549 0xaf02449c183005a33a025b992383d2336da23330c7b02c13c4ec017ec8e0b1a97b811a50101bdf97e9acf14f4440650484f84af6798a589fc14a1fd9d93a32841136f2d8e2d990dc77cc0104f5bfa261a84f9500e5cd8b9802e988d15ab04e40bf2db06c9cb044c87582c33c62aef4e82dcc5979560da53aec6e7cc6ca4cdc1e874f0ca3200109150a99e1ca75080c21906057e8952e2214f1781900eee949e804f5bd0ef5e5c0cf10208fbd345f2ddb271827c21872ad2f0813ce1870e96b15d91a5084972a28af96cc4527a03b86a7250e236396064d89c2e8a8d1014f8d907f83fc3cd6e9b1611b14991c0011f5886d45b9e08068432c70ff1099437b999131a4638392eb12b8ad29d1027808e04a54401615864437313027c1cc5e1724ddc17e500ab258d790a7284991b25dc7585296a73415e27598f240005f96858e378864ea497200ddf94d960d30862bc8417e636325fb262840173e4305ee40ff2101bf0005fc78cf90c21a63f1ee013d92acacc504027ab4e0f80ff0242c35e8caa3ce9916f928cc7f48dc6c09f210a582bff8328049d47d30f02fdb9284f8a419e007abbabbadcf011e0085f8648b7f6fa0265609aa653009992e07f92eb792f0b8362e741a (by decide) h (by decide +kernel)
  have h:=go 4677 0xd5f15b62c4c31d28d8d12086d8648008278223b0adb494653553e89de6cb8d2bd396a0945a33a0420df523d236663cda5eac06af65278e1b64200427f3e38b86aa0412827c190cf993827c3b31962b98b3a0596ad8b88a3346057a450cb900414f4575d27466a0718b2bd37c7cccff5342d41a84c1903e6d61a4b0165817b297a6f49d0cb7221f4d54e86294687d9c53da843934da908b124030c0a747813e1c2a0310e87d266a4cc7fa6a13c926cc00f7bf276227596191830983913dd46c13e2a3eecd8cfb61d39a8459a13e3c4af1dd2ddccd052787208de7dc4873204db30c78bc09e7461a326305d7191c0279200615053895ea282fb48d0e0f7ac7c2c5b8c627403246c27c4804f491030b61b46cfc067840c40307fb12db27fc14620eb82333627c850ca29204f0a3366da7486c225372d5a255a2829539cb3863a3842cf22f3b249a7413cbb6cfe01c753869147413c8a09b37ba71e2968329026da1340ca5e6500cc9690fb9901b30019f6292cc13c760029ab51f4bb31000027c50adcb871bfe4ee04f17a9c0ca00827b120b905f8eac08f0278755427350005ab58426d65d754a9614d328c6ce2836e4250ea324c6b34f551d3802140 (by decide) h (by decide +kernel)
  have h:=go 4805 0x1d8c82c09f0d0be64a6fe7cfc13e45b6364a46d2e772166cbc90a346028cd6b13a003694e67c486d70ca28668e9223231792d0836236016ae704c99002027b24a87dcc9808e327c2fdce28f9e08e71e2b1be32337009e593852d7b4d85f92885a65c00009f30612666a2f00d5abb9e9b03532c6a27f03d3a661bf18a2c74c43fc784dc538a5bbcc990e6c0420e00ff000dba52b359d6a4e108464c1d1b3005b1e4616720766518a8d1d05fa5baf36790e5194acd968279cc13e40327ce537a3600432c28e5bd200dab8086f3a341340c4b0ad94668808f3472919516b6885b5236a56743fd1e5494a00d567871a4fcd591384ac4a34d13f42301204f0b107e991738562335a12813c1af20fb31804a99fd090100470387e8bd330678021ff3d36621ba28b62c89c7401ab11b5b8fd19bbddb3ac016c0c7a7b5412a415f7ec3a117d26cec202098264dfa32e2e67c2ca36e427cc817e66d6b0bcb1435b456989017eea132827c6276669b9591047fd1d1b06b9970058de54436ec964ce69d508464bd98b28468332871b905dc295c4941e88b2174d673e0385c139a926e2a7c744353609e16cdbab077c9a8cc3217e21 (by decide) h (by decide +kernel)
  have h:=go 4933 0xdaf3209e04f17137b40b5e071052d3f009e4600364f209504f00108604acc2fca8282f08db7403b994651c23eb493231ec0d4a825267422088d971930606106070e6d9e40ca189c1c342bc13e661cca9c47199a24a095325d52328e847c17e1d04f8029acfe2c6e7602b1642382170e80165e8862d50d06e7d3b8802be00b46574e350f106f80211f5cb536928a0ff70d196250cc1608f05f86c0e00a52ff283536263a1f08492af0724a517074c57a86400b06a6ad9aa19796d0847bd874f2f4305f952e3a8a5aa55a863c926f6bcc88f8dc17e0084fd5524adb946057802fc38fc51434045a2429b7d9b3005f8e20545abe664f817e3b226ab2a20940122258aab93c102e814e4bfa134027a451375a56218036d05a9166808f00427c75359fbbf493552d3e3658acea702782d200a9ed47bfdf9a827be720aaea4a54a84163d2ceb5aa51f39017e00572ada8cdc322b14850b009e2b2000b0034f2e3b380c207e3a91209b71e90d5af0b48418cac94aa18e999cc7b3363c403140e3a46c2e942bc7c3e6c7d571daa9fcb2429864c17e1939998494249d25eab45a205320b195a7cdf034a415e0e00108f18fb59adcea508b89111f00427c329c2b210da0e6e36a69151484f901e321d3986721cb89b46 (by decide) h (by decide +kernel)
  have h:=go 5061 0x3fd36002658a0a6a82002f5917686619253c08ab1f3833c2199d280c8181d0784a833e32459b0c947c17eaf3324211f0b62119303fc0167fe42e8e4f52228750d9808f3865eb8647df8b2b80b3e324997036c1620be89f62d3423494fbe88f9a82fce055d8036869188acd0c0037cf71cccc1b7848413c00d830ea531eab95c4e41597d464d429e3261e85197987d2965a44243d80184f80ef4b6d52c09e008cfe20acfac44d5aaa1c00f9ede205e19d019227ddc95366433058904423a31bb99a1274416d6e3d79331c0ca149a1ab63730058ade14d998b5c03a86409e8ff1a32650d0d85f823c5e579ea9d0f013ddc068a4a411e251529c13c6a23f3215c674f2d3c851ce0008a783e3bab3942206783918dafdede8c70daa804f21302783829e305322a4cd9b93ffc463466e2209d0483910215518732ececf79cf827e26251e8018d1640cf547483802ea08d686ad701285389ca24677398159094253f9970052175b8a33929ef447a309f025f54680002dfdfded8eccc000cbb7bc2be8672200a3442cbaeeefa6d1c13e0085f8e33da8ef52017e64c32a3919281f05119b053c6e51dd171b5c3d143a6241f1e05c908528f2858a8d8d89902fe10a0934b7ea91f (by decide) h (by decide +kernel)
  have h:=go 5189 0xeef9f04f6f899371aa4ea925d32c6616223305910001c9ce5599600da32e1b04f92ec5294a85ed24620046559b930058f611f353333c7a515909d9ee713c51da1373802f1e9e8f6a663fbceaa719296262e15e1082fce3b90232b0ed58f8c6f365e119653ee71258120004f8e76e6e3b4129fc75905b3a5e4c542d46b26366816a242a908ce002d8753d0a9927a77c35f15a634bcbd03609e0cf0b613e8a04f6f8994a8636c580653cc5175d2d223d1d51b10cb3a93820f19b55dc126c4e836a65207009e7518674a11bcd28b58910f5046ea051a336027b448c800bde5f6d665c23bf0d4a2acb4e700cd7a1041129e5539100c9619e846d0e2001d91f40338fa1b430e43c4647891bc82162222ad904624604f027829a9b3104f00a9eaf4a5e400b8876bd72601092a098a8c12a0608af94d03e63563a4c6042d3e6c99353987a6d0601c94d820620cf111b9a97c69c8c7707c2bc4c4178ea43866d707d0f060084ff48e4236f85e654400427dca1a30eee10f4a445186b4b246cc86c7e474f08f95fba46923ae218b73846c3520af1c2951949b5f1fcac8427d1ef9d3a417813c0164b7a5f63f3f4929a104f2359fd5a08000bca937313937 (by decide) h (by decide +kernel)
  have h:=go 5317 0x1802e0bf569c3d3904780209e98b25166a1b36ae17e2f14e9e1b83a7846bb5a9408f23103cb6a11c00142ffa8ad6e0588d18968128d094649313e3af1fc6af038ce9c98609f0c02cb3258d2306ce1518e81ee6420e1066f0f8e021e963c7dc5472d7a5cb6b4e9f3944685f9878e1011e1a2c5fcea20cd96841be38198279fced4470d3c06468c9084008c1c492f26323427cad2f25200d92a6823c233b04c6920ca0004f062c3593eb20b72835ccb015e5f28b4844e17ca413cdc3346820c008c901dece184791cc58d42a4010f2ca08cf5c700978da08b253378d88f80cd9b3862ab49f43e6806828604f091c4e7e22d2360668c8c83a9320d09941124f2463934fac64da41036db32c494001764c87179493a3817c3a00b1d19a9005afaca30bc137069482b66ccc866019e0e02a2264a7e23e09f2d101c9ec5592043c08190cc973a52a4c4c017874aa01b999004432102676528fa21d125bb561136539e100cb03c11013c8b25201809b04788b06171ff00413e9ecba1710d2f82ee9f4874e1d1de7b322be364b08743fdf69f467641e6e30ad25184ea6a47824faa647000ace656c8a0d377d62d22 (by decide) h (by decide +kernel)
  have h:=go 5445 0x2fc800a86d234e1052408345c0e91b2b122e741820084278c95c98ac2a6db8aba549a11814e79887ce4d4e9422a2b224802dd151b8d4c85d64f8323d827fa226ca34328011eaf7a7c8c78b1d661e125c295372a8b853dfa6893b159813c00faf77b6b115146b265574f694c09983e14908cd99980707f872fa529498bd50b288da4121e100c10050589a09f00427c8de12f5bf5b1c2734b597511f383bb7b3b5b71e9d380030be560278b80479f7a6dc8b100415cab6b59559b4205f8c462caf3d9327e87d0e8013fdb911ac149067910ea8d14a1d89a77925129a004f002ae2528353b6cfa3ec2e6516a02d00555fde02271d15844bed4a490c13e7569b2e732c7aca8a45562253685d0f0b205666061324530a111f257f22965978bbc94a555426644fe1121bb4a9f5a3929a904e98747490391ed9246153484d483f3ea7c501f24967d2077e5538d9cd4789d08409e08f02782a04fb1bd9f0983fce0340c93800a7e0c7db52f4890d9078da2c683e918c820f99b1b26c91b06890a5b062118296871af2304580146f3c3717acc8e09f7221944916956002ec137b7eed1dfbd6479a31463de34692603fc1af06bbffdbd45 (by decide) h (by decide +kernel)
  have h:=go 5573 0x1b7064a802f6804fd9a414111fd2e272b000ec141b149d9963104f977a88c2fc661d41bd88327e8e11a100103a005396c29668409f371ee21327a33f13864b823e41e7ba94b021a0db4a4204f46467d5950732c1ab4b0e4217e434fca8aad4f88a9911f2499c1460af086a383131249ca1d02064163c747801f36337d212e000ce62be6cdc49c98bec3a288964e6c13f004dfd6616792f953a9100176597b42ecd409e002c7e5c8bac14225ec736369254424ef36171a1aac123ab229d3b04f902a8015ed0d8fa29c79b142c409824a7c0dc0cad6910f07a23074cfa362de127cc00047e2fa62e4c07b0c3d5e43447a3c09f1189907506d8c0af207a576a5f236cc4084903e0f9307ad652624443132e5790963111ec64ee107cb9bb0968c13c52ccf1b6487ce5d5a59624a6d471a9c06c909b0e983ad452484c50813da258902bc1a127b9f70e72f559d09cb2056ec3fa13708ac9d18302f214f8d282121be09f6cf9915a082fc2053609ea9927d1404f6e08d9189353b864640b413e6126279d19b943e5f420b881904782fc21933f51e368e604f621b7a92d20bf089afbe85b02c9d0ff20000b2bc7e7332f00c08e5560041938 (by decide) h (by decide +kernel)
  have h:=go 5701 0x66e6d0c6bc9c04fa63a6c91f1a9c010cefd72b942428594e8176d549c83fc08000309f754d6f17d0a21005d46509cd70ce5dac58538890d96d3a504f158014caabd3ef2951a5a53e9200238a4cc5ad6f740b52d195cd3ba12204ac7a60085f9e770f7b947407d4c2ec64467e484c0e0263e6d693982fc3fd23e54279d859891008f30a1afafe4acc4c84d4ee0b32329ac7c8c85a6cbc86f4f9b1e080074b7fb9b98845c29b156ae3afe1912d4413e00a5076421b8d5ba152023685ad1a2b28ce80802c884fad999f31e88b71b4540014dde8e4739c6325494e694aa4782d84f85fa9ec10acf086d501090b140004ad57f61f4e24a7460ad24a12c203e1b280bf00401f88c2768f80054f6fa7e766200d3200145fc9f043f490279802ac5ecf9a9e8ff9bf6bc84c31f8f9240480c43e04f9c80209ec4ba4c354c09f2e84695326450ac454600498926ceb0594085d1d1cf05097b234ce95c444903202a23216352058e928278a8132a802c455d2b77a8a619992c4e8cacc5be050970ba50bf00423c1babe06abae00b7c8ec85d0cdc2e308449fda4627209f005bca1c5b339014b4c9478e004fc4a2c6a518651094f850b0ff98982798323cb5a7c08f341e212be5dc78450efa8b427c602504eba40714af9151f4d53f72251c (by decide) h (by decide +kernel)
  have h:=go 5829 0x759b51b3b6874d02be23d8e8478c01fe0408c04dac44c9598dfea4bbe2366404f005c892d94d4ec384f84be6a4109b92dca74997325cabb53ac38070e7c13e6d38cc0999bcbd8833a6ac9165be4a444bc2d71d5d8a938d1c8e8c17d668c27c3a2a13a02278caac4963a6461ad97ab417c7c395ed075c1eec7c5d21503e0a86c624f0afb98aa05a704005d7c0e1fdc9b032943ec796361a047c005ce72ce0fe0a21af43b4ac2333048191692d8c192f2e8995e99509f1a80d0650e98992f24006287aab36341524f4ee00be2958a8dd38d4601357fa9c743a200211ec981526767e3016cdb0f1a221f62f1d12813ecabc7d64cc52d1d0d3528af3e4d48759047be9a6cf9403c939f1e94e6a09f00000d3366a70953ce87f802655268672a0256e96ad840a6cdc34536e000bf9b09706dd40c1448456e0625a33e30042fdfa43f6cce8c0112e5d56b7323977968948813e6043213e2e3348b8935e4e63e8b1f6289c8e783aedfa32626a23c4c13e678ce9c9e46cf0a1263a358365a8f9b0daf695a7cdc19d5460d8c587231b01c227469e840f8700192e047bab548f5623a76526ba366c1b2d228bfbcbc2f06cd9842e48d69184c144da789c13c50023c805c5f705a91e (by decide) h (by decide +kernel)
  have h:=go 5957 0x72262a951104f874131f26443c9c7a31a09e49b1b40011f969e7066cac016f0b43f6a603b5bb6ac2108f9c728153a3787508c8ea8c8a1192e067ac2c00804061fabf4c022563e360634fc856de5cd9d29c93aed205bab37180752342462b9329bdce7af3500dc0b4e3e1c83bd48459506791a19f2364bf3ea2ca4cacd80751fa9481764c548cea538d9d980733e3a3e03e759548622e24139d013c3e5715796191a11c044e5467053968ca15ee2751a10e2c64648fff9fb319b2e001ac9d1c015706563e2cd5d2a009f4ba8b3749704fef31a49faab3c26417ea3b669cc823e983cf52e5665438ca78f9614a17e09f0030b12416abc647485d578242253d0cad43f5792aef63a20e84951a09fc17f7a4c591a6dc8c09f2d10d83b58d9d019527d924c961dd83accad4cf9a088d0d5e91008ccd6868d44000745cb05c97860b3a0036a78ac0b94736aecd8c81760052084368d5c7b085808023c5aa1d843cc040a73b6c746c8027fc98b93b325fdd210b49355a6e7322ed1982993100409f93dd90b148c66bf405e4ca0f27d986ce8ccc20097e021d37320278f33c02f2c12ad1d3939b2c13bc1251c009e0ec4772f30 (by decide) h (by decide +kernel)
  have h:=go 6085 0x37e00a20ac72661be4638765dc49498ce69d6027839b93a084bc15a2400d8a7aa16d4d80e5e5a9642c87ce003b4d9584210408ce6246ba8219e4904fa30f64ac622467e1fe9c4012a33489f41443a0f97b12a56aca3c38325c04f07477aa59e4cec13c3601656c5a00209f108f5c4e596cca73827d38748718b1f3f6c64a94aa664969c82757508e099fb35288433694684e2638026d77be8551ce8f086413cee7b47cf1a2684a1a1c78ed8c9a50a84e964d2857cf0e2b4e0bccf9fce79b2e27661adc5e1488b86c00827a90eacc9da810c8881027844b4368eac13c5a4c91d925216024d1ba24d87a194002798b45d094860088468eed7a6c42cb7938a753e684318bf2d14f83a73d023c78bb5ab4b809e1a16e8ca0518643fdcd20f9b90047ff1ba08537a7c013800827a80fe878f5080f970576e4236436821a0a0908f013c0f554a51608fcd6441f0e007bf4b994766e870c7d9004c97067911c9f0ff18ce751413e5e10e843ae84f18391285af2601a01b1809f3802c4f986b33c24fdca84781eff89697b48cd038eae1585c43e6a9904c8c71cc971c802d1a31005c9c1000ec397cd2a09c023c84587064ab26236323eecdb07f813c6669ecee240db3ca1941027813c80069f34 (by decide) h (by decide +kernel)
  have h:=go 6213 0x9e4f77ce2d2e0e25dbd290813cb9ad42d67d84234704f86bca0adc493a7e1ce950da523e60180f54a9111b3c06c65802cf7598c1c92c2fc921aefd0a04f151cb09548e191e35a11f200bc5a2dbebf34074151c18c213026008ed89199c9a8a84049ed6b08cd56486ea93007426a6700413c91c2663709f27013cc0107e36f55da0023da0a64609e336dfda16b0b49969c80088ff0c07ad9e4603e9c413e1168965158d18d989005c4a2f1f17e49e03686d78489d59a18046135a440019ade17338b932800d22914b21b13e70578325e457de1939661ac294351b300301ffab489411709f66e3218e48429aa023e9ea119099255c7d2d2cb3ec6c68450042fd12b5bf6a9009f72c132929397594ef8d62c030a759c3ba9d340a410ca1c3170264a488c4002317919320de211ba87cd43fc013484e5999bbec78949428e95fb4cb26013c64124641e2378ea4040c51df1f56322c74dc35b31183ab0832e1e0e3a600ff4922a10ef1b478cdf02d2d6e232442651c13c80217fd7a7bbb5461f80d1b0e84f9000e971e2cce42fcd25524568e78468a0af0050b814f48fcfc9004af32275b999ce0b0c78022be67269c3bd665056d094e998a5386e67381a67312944f86941c11f19600bd17c24f1da4827c016a8e8c2b563f (by decide) h (by decide +kernel)
  have h:=go 6341 0xaf33573e036367010d19f04f1304f883d1fd8961b43cc83418119448f5bc99278013c3a029ad865f52a300bf2a129a5626409f1f579d395132324a4e443c802308f0d549b00081254414a19a740d93200027a1019a46ee0ff2f07144d3e945e6cd48b6b5c5628a0200bd8fab0b757d30fa5b823b7098863abd5a00e2a8eb3851a5c11f20cff85258d171b08f429e74dcd51607f8800c8075c7820a12fc3292144885292132235d190a9919a98019d2bd7057a6ca797b6ad42bb949d3644c8d4e1252f2e1de22b12af7527613dc42e1d067842623687274f0a2335371b8d9dc991e7e9f44622211e28844223804f82fc2bf0f9898fa2e4a044e466c09f0043e5162667043383dfdba841a293dc64bdedcc9a833b8a4be54cc9a2dea0271b5780e97e4608cc8102027cced831b2a5a3813ddd70464c9d3112b4fdac8b4eccc01610312d87043e182b73b1d4643fc23e484041a143648021feda9c3aa3d48813efeb4ea0db1d09f1cc011bf23e4b441c3473800827da7f07999e98ef63a2be271371908f28c6be34f9c4963972526461e29e078cae3666633e5a1f4b210e65cacb02b5282b8d1b1b9286c74b846cb4cc11e1690b09f00413c6133f29cb2a81f948c112a54000560de851a9902044e3c7d4b933 (by decide) h (by decide +kernel)
  have h:=go 6469 0x67167464ce009f2344a08f2803789cac990911481187c984780217eef02ea35536304d8014b80150aa0a49ff6b54a482326400c9c548f1800a42098b5c9a040eefe4e44c801fe9f14f1c9b32706ea3c6d8941125a947079195da21d31007194eb17465e31d252bbff744acec64e9d033c8369d3a02791a9ad4891cd9e8482845ae2327011e182293409e200ef823c22008f08606985665005c35d50663f4a03dcc751cd7d293820f1904f36a762b4f8094994e0f80084faf574d5ef4f500427d5cb8676ae3e0290645817e00461397d6e70caca551e753a507c2929a463e92615fd9762c504bea6599d0c97093c017ebe2746b1b73a55309ed6645051d60a1f5253813f8a160b7317847ab23825896209f2cd9315960bb95236b18e98264b4e80e215815c4e444cac5062c58accc010f6351f5d9b835723a3464ac98fb039931339c38593402f195eb41dc8d0000a11f047a30a28c470112cd085782fc6804f212f37462604b702a502105fb6b0c9096e80d8c101837d584440149e66f6cd191ca3d0938440bf03a414f3c144680952a7d1271f5270ea11813dd906410732740444444640265b90af1f887c394c0177c0099b546e00033ebcc849b739 (by decide) h (by decide +kernel)
  have h:=go 6597 0x1a46e53869f9d3225b99284a9280bf1240cb0c3d91a58edd5511a70465193d5111c2213e566327c868e5096911813cea6ca52b0fb274704f8a8818532324033f4a56c868cdcbc3628c1e3823d365cf94a09f2b3904254413e11d1209e4c6d8f57c526528802f071991a812cf0e1a6489d1185a7324044942b8ec7c71bda0d09558d2a4e02206684b013ae5f1f74a8e961200b3bbc83a36c0163487dc9b995e82909f2d11970b4617c64c4e00943931a17a6a3e232c00724f8e818290c6594d941992d05f9c331e787b8d93c89e4e3a58c0e0ad183cbcccc1fe61e223c3211e4d438467e408f991a4028dfc79889497a93d17319027c7a9072c509390be30ad8a0445091b2e8d979edccb167a855e6c04f04f8c27d4a9026592d488b106d32a7130ca1a321d08e4445dd9b1c383bf32002c0f2a56ae450904f8594686423cc4ad120df484e151067802d52294239069e7d5532036941e1c228421202152bbb4e8980cc5b3daad2a04f93da90929afba475a901a6ce684a3b221ec0a95daaa0a79dd9770c2284cb09c44330e3a89a36585979b4c36dd939b0637e73d692227d41f6259b2f39a3754a13e0b89280547c22 (by decide) h (by decide +kernel)
  have h:=go 6725 0x1a87b251b30274d88f8997fc9d060ec8e1bab220d0d0d6e45ca3dbf402a92da5e5066434034f299608809e040623531a344b28f6b39037a35e000413c9f5bf5b704033048d1fd0b0e62768900209f174c3ee9fa4bdba22743c071ceb0004ffc3c3006ea072560155916b0293d04f931bf4a22c3004d7375ab53013f0686b159ef9afac529a2b4fa43a04f2e8aa95bc089a94556122d3b4c1e5e052d90af02cac132fb25642016184b444815e296f929b42119f3fefba72eb212b21c3e9409f0c02bc212d002e00d99a8e4c83727674c053a8d13954aad4e4a09e42014bc9f1a00e9700045c9f1f04f8006d7b6393d3c270a21068ba464ba05232e712c6308a507189c5176ca5c4c71e95225e13e3102be0b11e7ca93b97256422638ce9de9692833c02400085f889274d99d2007103069bbf330f91a6a479b38546802c6dd4cddc84f96009e070b38bcb0200b8719f66ac6a71126746ca1d4212f2237f92100250f47733445426740b9325619e604f73e9a4e7015e04f304017e047c23519310e08014968555a6cb8c49d8a413c52115a3c4e4040305fb48e08c941405195a22 (by decide) h (by decide +kernel)
  have h:=go 6853 0x382d47cd2f28090b3228af733c73b11881084c4c84899390466646413e1071234e632099403d85a4e04f05f86c90032476b1da9985761fe474e9613691f3e3c21bca8c009fd9c8367a9803e45a8c7c0191d722f0d9793016522923725f2115f04f9bc383a964200bbd97405bb392eecd84f88813e00bff0dd56a29e46389002f275e2e5bd40096419f0f81b302046ef56b0478c9493446916c58d3627ef842214c84c900486b12eb519fccb9203325a74709813c98c39949992349882c8c57466e70fd3ac033c60b32280cd15b6bb4f0bbd5b58ba24d813e440d46a19b247c13c7608f0017da0063b924b92c8f10efcbc91e868fba388027361217a757516561100e56a21413e1b7694b55064f882447d16476a4d0e386404f5a9cd9b84b360ab0ff160904121819646ab89cd41be677849c17e3a7a001b0c597c6dccc09e6bd9b80626215f000e489154bf3d05f920dd1d7626660967c1665274ccc23e29771284f8e0b7c6aaac811fe650016f2ea219ba39203fd35c0465c06824eb87c13e005abae8cce912454b2b84f83dba3a4ca4687f86ccee65c01727d79b472924e756bb169300df270e7571a993b001827c8daf1f2614a5ec2d202000b984754b70c023a961900413db286143741 (by decide) h (by decide +kernel)
  have h:=go 6981 0x293e77a8d444428d1da2413ce242dee8e3f11da991a72a745a469cd409e1d2028ca10018480aa6a5a58932005ecfdd0a47e906463d047f383668627a89282780bd003ac1e9733719a2f846d2086cb49009e1626b8db0279d96c4e99ee655d10d95900036080cccb48028632627b9324cd000b8a67f8c9c842abb461013802f11ecc71b9c03fc01220bae9d4110423e6478e9c2fc6a7382c80004f4c2f3571b84f801624eee0dce4ee6efcab0d1a7ce009e047c2ab0f172348a545ef8bd10828cdc13c8849d70478d095b1d413ece1089d01149d42d4a3cb1e281d04f1181907d1f32f8e9a1c4259e94b0c6cd4c005dbd8e413d36282d6a9c7809ea6e544623244f037c36ce260f979c6be9e15b9b50c9e2760328648e2cc803a02bc83fce8cac47f1ca96445cc1edd0847dc3a5a09f068a4a8c7449d1c017c186b59981ba0e6a188cb8d9c02119b5c0d0a4856bf14a4df326aa359b743cc8f31282e6c2b200001a8abe56ac66ec0b0bf0278ac005c812da6d7068ca1a4017ee3c10fdf9c013dcc4c8494200b317c557305c7a1ff76c9a9542f3a7817e61904425004f027b5a06cbc9e8a6c6009e00a900f8eb74441b4e30ca826479a1a23e4ab8a308dd3a92640145a24567f0cec413e12 (by decide) h (by decide +kernel)
  have h:=go 7109 0x20056f4a559d0499400260eca47928168e8d866f687c6232a5c4e9d68d96897df4ac14c90aa553e94b87b33ec749c36ef29470354befa3126388cdb0e7f115b7a87528a9c59eaee286cd1bed4917de1884e7240044918f08f367da5a6cb409e0b8afaacb011e6db66d625a640104f52a057b2b9290001d939bf26b60c36884c80d5505da2e4dc1a1cfb0d8206ed4a3ce3232e70b0d2d0bf01d8f4617e63839827c1a17f1a008cedfa886661f4015ac4abbdc8a795457463e316245a82d4995a5dd369a0651c9c8a221f225cea215cc0e85f1b15665f369cbd827cce1a6c2e11a9d4ce9891e15c4e3cc1611e1c8452f9899451bbb538c4412a660e405271d047ac281f2402786006e62cb8a31b00d1e008d2746827de1be8a5fc5d54a1813c2626538aca95a0027813c346482ec0f604f0050e21c7b34a04aaf74c488002ad398fcd97823c4e2a3ef5664e53d59907332c5a40174ce76bc782701d181280f25932aaa484c809d2994074c009edae04200423c250e0cb75e0800b79489133342c05aa90cf0278d811e500e0abf5f8a528a00219f481aaef761f004f205424bc443d595da0331108d788a74421fe698b5825300413740cb304d885224e8422 (by decide) h (by decide +kernel)
  have h:=go 7237 0x23c09e6717e96a8e30ea809396894901bbc1f08f26d8a13b37950d4b643f7a73c4cb993a0736acc80578408021fec107bb67071d255249b476dc26d475d3a94818f4756397116942550fe28da2f585a04f37523b159e823c13e0728cd4b8f4bdb1d04f3f8874e193e17ad2f9c6cd00bd99081135539a3729215e0094b3faaccd4e82751263413cc88813db5b6aa413cb3065208d33613e389ed29d841022b6787b81d250407f84011ee7e575632603682c257fc979903c94ec6817401458fa6139e39942b2f8b04f0278dd767cfc2fda25430a4209e3e501d49418881be9626b16e2913a07d1a10682ac06c546edf3aa7d969a02f3213e00013e1775f96ab07270b6a3f5e580c8e7b163250084ed04d24538f8488fd48010ff0b8ec1b35313f005b6d0645a825f695aa81c852a3d7d724d9e3aa33a809e0e384dffeaf554a479a5070045cd8326563235e94096d40f4a9804f0059929cd5986e4501b1c7468c86642fcc1846ca50034273bab491660346ef9e32621588c88484e6c4dcc83e46c164a03d40e8d01a84f2b0849f54f86782dfc92f42009e7564b212c23f00433c399e006ba25c4ac800a58be4acc6c3a52a412f6cc20bc940e53609ebbb6d527a11f3827c0178c56f81ba7023c02470017bbdb65b7350c406e9c789801cec11e86ac72d6c9f53cb336e3500c084f5bf3fe82761fe09f01fe29 (by decide) h (by decide +kernel)
  have h:=go 7365 0x13c7884fc0598013c5352656c5ccfd32c303be2b5ce9e6e4c9d013c00c4358f599c344b2e57455e5c35601f8fa9b2d3b58d833f26a5c7ccb92829592423a4011832cc5997077bc29c9169f333ab4751a0fab31382050d9d34d88025961f29aacbf20c82ddf6a4c4eb6832802208f01e54fa0fad9d13268cc86adef52504010b8a6d59df90d4e90710e6f4611ea456a3450517aa5ff5325e4031de0d0a1b0c9e6e97909991d973ec4c013c261941ec3e58750958d88c7c85080217e04cab57f86821a93235064294559e94084ca9acce4680209e26041f66a23290e80128fa2493945723a770f23a226851a284fb5eead494013c7f6f254540019998ee6658a62e7c9fda63fb4c7210c8d6c29ed5b3242060087fc3c639199f013cc0a31793ac015130d0a1cb8d995b24819609f25cb0e9e9b5ca8d4959d3e6c27d32bb751f04f7d6194d39804f27dcd969e135089b874b4c23b0697d12a6248de2329a0715a70147590a1d04f5c7136b69059a74402797d2eb58bba4da087245e1b1c4c04f23d9971300c8c827b52b1f41e09b93a0c01673a93eb8d9811511f04f00fc3e74cc4a691ad0bf190278e9384b4d264e484125311b04f0d74fd5efc4754c018019ff4a04e0fa37 (by decide) h (by decide +kernel)
  have h:=go 7493 0x27996ffc2acb8b75c6270715426a08f90529c487024c3e3800508f2793a09f550c9e860f4b691d272f0534e584b13860cda4800827b9b543f9d9e2952ec00dec70211b730c9b5b755554e9cc50884e809e041420cf8719945a11232cd9e21d2c29b4538e8d8ffbd701f3858695e5a2545ce64f817e04f005d27805d9a3827c005e6c4966611e4731009f6564647b4e82780209e2463e5376b81ccaa1d7110ef929531b27031e1d31b44e72d8907c7dd3e65ae5b84ad1b823cc58dca72b7e4a8411f30054b88751a9f30019d1a1f0bf004d5798cb5381da475005a0d79319a284e6e378c864b423d817f99784533e824069a9e76b64a8c704698481d67393e018365a00c349347e0d1d2e0278e39ef5a56746549d027c1c95d16eeae1af1001fe17058d1007aa20331245acdd938e84f8386cb8acb5bac6437c0035cd4959ea7b3cd94a09fd34e6c2be93029f6367a9d410d4b6d2adb247cd817e03fbd2a2a0af92dd34a2f40d9e95116e4e823068f902d08880044680499f3b8d1f4a5d6e756a8c8c59a85ad50837f5139a190052612726dcd4c015bcdbb2d70dcca187841914447f74f77a8c008f2150027823d64c9d3404f830024a6bc993c6890023d329a2dc3c03802fd2fdcb33400f71d18 (by decide) h (by decide +kernel)
  have h:=go 7621 0x4b7c9d438002cb11626ccbc0ab8405784a1393247db215990e00b82c9bbd0f4e481b1472b713857c9e3f252708fb71dd4a4b58f9e8fee27c30f27270990cf10b2003a9ca0064c4050a82a161a84c6222e291e39fc5b4addedb4a76a724c9c23c504a19a6a76251141323312402783fc0a70a833c980b9ce56d6529212fe3d1f64221330cfe1d2be09098998f735d974331370d35275e0055a70db354c0af9708d0a33f1aa03cf82b24932f02788e91d165756a1ff5155811e00a3903ecb73a204f6df8bfb130330045960ab4bd382a636430164e177b852f213a7a495a1252f56b908ecf2c230338e86adadeb465b6674cc7a61538278a03c1732908029e9337053e39367a11e101f94740d0c9f127060e0ff04f88108b8a4b41862c34485f91c2f4a2829d4722bb1b7e7328b88008628cdeb7321b980758ad75a0b4f95e0fb57e84363167a70053bbc8047268046e5276acce99047802e536d996a1e1c3b9991b19110028750e6b33c2130688f99bad94a540ffb02af18e47cdd61a9802c3347a5a9f89ada28c746412fd89b04f0084d9b279b3a13c1d62f4ba196323c98004f05753cb4c127665274e01299847847c70e8a533 (by decide) h (by decide +kernel)
  have h:=go 7749 0x13e4224002d00285748670135c8a91d280547ceb28e989091b3e34ef827d2901a38a4ec37e00a3d79794edf493aa225fcd8b004f6f32c958b4174c72961cca371d887afa32341e8cd5c676257eb8658d017e0088fd427acd98479402fdc2da2a4a092ddc05b0124858f013d48f8aa486ca8d0067b3a97f42aa13640107d57e8b9304bb08e27200479e8f1c04f802ffc7f3566763303b4aa23c222f3d1403368c444e223f5fc26cb4bc13c2ac98f89431e271f0279295167d16b8c94cb38b1904f1e1991a1a6f896349ea0009e6efc423fd084f4b52a816200b7e520a1a98813161f1b339f13e209f1686383c540c3f8757c243119d9c1dfa756f147a53b000440ac5791433838021661535a81d4da2872d31d1901b6be0573a064c409fe8437d294a8e01fe4de85d89786aebe1b09f3b0193530c11e09f07f8c91ef05938f93041020b38ecd8dab3d2d3477eda11034e90d618cc5385b9702fc119ccb1f0bf3f66105e841bf020757b2d1a08c09e6123013c1c9053d9f3b4010ab3e3a5f4d59abf3d509169884c4835e0752420036afeef5bd311f0ab20f391a553e7d1a62d22c27c3be7bd7a1800213e3eb1ba8767c6f3c729f7c69f35 (by decide) h (by decide +kernel)
  have h:=go 7877 0x27c0111a7ed99e1b0a14e1c3413bbe1696823c00582267099db221270c140949510d09f1b2e015941cda5b4344bc13e09f06c66090c9160085f8c7308d996ee7578c70b0d94c542fc72000835ac9767a6812622a11d20bf04f982ca809936c326ba43200453cea90d46aa0431aa9f45650a1203413cb4ac1281545791823c47103ed8b9d3b09ba0a593d8233423c069a624367aad4005f8d51d08ff874e9d2368711f1f05ff3a8a0319e85a110417e19e9b09f1a020404f128a5d1143432458d12799785ec1d1b43004f0042ff0f5467b745332821159090795260c495804d1584d8965e214a3be061f6c46941a30f0e709dd44edd04241360b923619027c4c013321021dfd44b5ca308f9a4df3a23ea6b87d24a60c908da77e92774b3361674604aa15027905864511b81528ea96ae47e71a4e9cd3d909f0137b1489904b1a1898f1086fb26ded4a233b084a19e281898bd1500c6577713fb5b3682a159b1134e8cf259a349033020efe5056271b25a69a0ce2d18e6a4ed5a0182fc1ad90383323f115c6333623e6dc8d12a1a80527ebe5d4f949e28866c23cf47a330c79b3d78e1cd9a9c4b420821275e7c75d48c811e3804fbc10c90835632c3542521102784e83ac4e300217fcaeee4cc046991cfa874c1235e256722e3e6a445cd62df32ea339 (by decide) h (by decide +kernel)
  have h:=go 8005 0xe60a20b5213827dd34bca472c0a7431c017893910805cb40063ccfb0eaf649f4060e84c4e87a823be6742425003a66850f8b694d1cb187065a04d6250bf25813c0104f2d87888dff4d3ab40df0042fd739d4e8ee75b3ab81c01606dc4caecdcc00dfeebe9a97827e84ba0d0a42e12849b8cb0478f06fc0109a2211c8db3f099706648018c68a7b318dd202b197f0ba74d02fc010ff6c606dda8bc1a15a4dba32909f632190f9c014b460f813c004a0c9af353b77b0d2164694823c00327f6fcdb9e1d38c95a57797ad122294f041b7d5e3e1dd542931e43ea800fa5027c81d850b8b522dc08f834098ca116325511278f84783fc627653e3e0f000827fab295bdd9e1837586c74982000047d79143e0f4f0c48a646c490e062600a9e15e7aecd813c01750a46867f7c6531c484f8522d046c801d4a047a1584d49eaa4fa0b84804f071cc2681b68a9c5f33363009f07f827c13e007dd44e38004b6d53219011f005c4e715047aae1813c0013eda2ed066251005f8548b6cd3a04f317800851d353f58a6c08f300527ce2b9b9f27506cefa4430a26504c19e08f47090293a4a6e148c7123a66d7932ce04f7de7aa9450e08f303602589f27b3258616fc42005154e8cb549604e9b712ba58cb8f89e264e9f3213e36517da10bf3fb1963c280b0d5cff064e6e08f211f0ac9119b1209ff231f1516214 (by decide) h (by decide +kernel)
  have h:=go 8133 0x8932eeca8c8624fa652cceeadc7d6939384c8520368b417e705f802cbc46138e4756128674184ecc14e8789c813ac3a0022d125e5a9726fccb802e6124a0d514c0d1e2ababb40bea93da7390a3bbcac3a33a6645602746213819900217f4a6a43b1fa8902798d326ca4e00bcb541579219daa2d9f37cd2f0763284037987c0446c27c17e492042c368e8e04f05e0661139291004550802952729a8414b371dc3edd5cf989c00140524cb6209e101c4d756af6366c90d27fd766c2d0cb995baa63979a900457d600f3ecce431e3c4e3a413e6151a24fa41b2400024a0bb563d34002d043eee1d9093c32680d8c84229316a85c326ce2534d29378211e432901821b116243d59b004f300347d1a296db170a963d0a7428487c4e80084ff5c652f393d04f838d093d386e3b8d79d821f0de42fb12f047a18fc8c98047840c6af8fa22076527208f38bc7586489b023c07fa0059f3326182170478a800346378d31c86a82fdb6f72529004bf51a4063266323e89c0780929b13f3f355ed27c94e41be302bd0a65c74f17092de788ca009e7dd25abd5846d00745c845f75097944aa3e21f09483e87226cb860f4005cbffbf3b748a0cf00427cbae9f9dca30aee24b65c9d2f (by decide) h (by decide +kernel)
  have h:=go 8261 0x6f9cd8278307bb5ac8634b9b40032df204dc8423ab0018f0284282c47b963660cb24eb0d1d649eadb04c4ace413ec508a314332720c670e8389441b395390a9c0750c256b54ac807a8322092200292317d5312305f91cb3aa07b48cf8827c0108f5079bac55cb5233000532922cdc6e724d754b48cce413e1aa1ca893879425d0a557d94b5963692002ae19f367260406784c89514a9daba909b80125715a44410c3aa7be4c99159106fc8a696cde8da42018ca4f4f421fe3b116fc7407823e00b80f7ad1a9db31ec52e82a4b41a675193b63f4083617e526001856308a6f5c7600218cf15330bce41246a2aa91d034034580278811d09dd381b8e92400109f84bd07472e39687d6c813c1ac274a08fce6c27c0a064e081cf31fb3e62b367a0bf084c2eccfb03a4856c7a72113a6e4615fcf9890802961d092bb3703b9970d7e365e09f05d8642538e067af951c7514f884d529d1e2362cd6bc88d0be64602ce550b9df40f251f276ca8a939c034e884c01403bdb577bab3cfa59875e35f1a4c1d8e3f4d51d0bc1c30842fd1be36725914d4600795121ef27c13c5450c6aa5b21e42680af204f011e2d (by decide) h (by decide +kernel)
  have h:=go 8389 0xcc124023744b48c911e1eac95cc9980aad0809e27013ea96ad2b1e58ea09c76244610013cdbbec13ab120ea20184e1ab444013c0126ebf9ad4ec9823dc4e64a011394a50800433698701bef1191294e674f08029fd59d2d58d023c83ee2513abe150c32476888ca019c10ced3b8a5ce2972421c8284e09a179d48b2c0817b218483836874027aabc875a5a41c6cd9488d97165110827827c922d04d093611e739a7d1d82fc6030f920efa297da70969b3b4b3c89427cf7773ad4405cf6e1b13dc87ce88104774ac900c5991fccf3e622335423890b4dfe99c0ed4c7709d44089c0a91d3b4a5b31903bc865a8382019973979f4e6600e60a4e4ad35f08a8804f4c1e58d2938c07413d270a80c50807a05523a4ba3209eca8c92a3d02798fe33a4e515da16a91184e70381c2c2cb8b7786b949d83f17023c441c015298985b73556699476032287435ec0bb5822a9755847a77baa74435017a94ae8d3b627e5c0a25204874668b3256d48f07042975e14c80d919a8e3e9410106847a52371884cc58d00285425c86e587d46aa73135b353931913c0d8e0db06ccfb9c1686c4016f5dad8cd8cc27d36c0166662601ca38000ff4a3534333707f90278203476741a42c2c038fae2d20 (by decide) h (by decide +kernel)
  have h:=go 8517 0x4f04260159614d1a1105f81325034416908704241f55d57c9be74e5d3676a5c50c7d98f1ee97d3b05f9199961b474cc834264bf93238bf11972419e2044dd9697951524d0ace2504f15867152929010802773e5086e4e4c088982789015e0e09087463b32c5e0006cdefb999706643a8e25276f94506bd9b379f3c17981dd809b2c0354d88029dda71bb94834130c96de53a6628f56a75239b31126d3734664a811e1fc3289000aaa82fc4df9985a26d04f800342f79351441460f6316260678c80734625f425054db4ec5812aa8a95b468474ecc00413f8f24ea2bf4221d8da0cd9d2989c13e13705a215fa27d0609f44204e9b67ac0e821e7518430cda481325a73bf73831244e509f545c8589341d13f4ea470af80e348c995ab0918a16ac5672890cea15cb1f71b02dd3617ec1e142744348ea00b1024ab2ed1cc00e2809a71c84f9000044abfbf5bb199ddc5376c9361e465051ec66c2c13c5a44a4c885e480af71919216f62744488278c82d6dc291e2552752a3f72934027900c33e4cb52140082194373e46c6611f527553c6d8cc209f0d14d9385c7c2a4c726cc42501cabfe98e949d802bd988246541141b2349514990b238231b1f4aa938eb6da6c13c016149fc70c153 (by decide) h (by decide +kernel)
  have h:=go 8645 0x7f833c0e10c8948676ad2f086b0c85f898e4317a245c59ed05354ae32ba17eb3e30000bac7726d98681f04ea176a29ccc924d075311800b936bdb1a8ed464e940bf3827c1564d39d023de690fc5c93e7408f3988a55997c64fdc0104f0e10503727a45e7f963109f190f846c3fc6051b26ce327eac4e252f56749cc04836c94664c0e11f0059e796cef7e8de65606b849d5ffd264d013465ab7a5271809b4604f001747dbb633828615f0059dbcd0f4e1a1118929184f8a411e70a9a9dc5a09f1021fa75c4a60b231868cb05f9140d5867c6420009fb4db478deb91023e8fcc45684f8e1947146cbdc4662b5c320b02bd1574fc944d8465646a40a2e6451364a5963051c23e0084fe53043404111f2b800b176d9c8dc908ca21e609f2fc328b413e369cece8cc04a6b93a0679e569db3083aeea642b204f1815d71fca72c54805710d80e8da5b09d103300433e223906ccf44f283ab1b003a2b3e0300366d2e31b5383b2209eb0bf7526eee6a237004e9fa1d99fa7000390c21a6e5c3bc94298d6291ed8f057aad4694e8c1bafc95b020b293e02789d8e4a38934027802d676f71dc9e88ccae929002bc01741335945494333800971c274476f6289bea4d04fbf64cc0c70782a570fe25608c30219002ab565ba394607c934e0ea84b258e412960e66013 (by decide) h (by decide +kernel)
  have h:=go 8773 0x111a27a127ca14797086fe0526217232e9d41b35632806adac4ab2104f9c17e44613bba8d540161b13d21c521f901b2a403a863f361549b81f4ee3d390041ef862661a983f4727efd7426c4b492aa2f2500156bb8a43730027802e15d7274924b928027983a09af2e2a82a7c699002d41d1acc4489f8d8b8b8ad231a46232c489c80089134c10c649f97556ea47413c09e39fa116b1d823ce133259611810800b53f0916df9a0782ee24e12c5c0593cf5afab366838713a18905199138a3ae0087ff58166ce91564b0d2335b272a09c9826f652a30424304b0f712e54c3a25590c0585aafc109694aac94dc80027ca1c7cdb7d419b4e646b11cad195dcd87e14f004cfdb274286a43b2856c6642b520f9df401b97a1fa74e4de6a0845799f32002809f28b6a955e93a7c013d8251d10132700604f0b1027809bd27ebbe7d0417e008278c4cbdad6827bead807e39d01a072cd463672002e7b0e89667082457c2ac8c17e7121623e9399b09b9da0da6600011f1047df87676f8b089c0b19273507c9b961ee5488413e8e04f04863e3b78213d04f96e63815ae127648132c09e00b13cb55af82b070047a46b0b59ba4ea31cf0ca0f43209e8d5eeab5304f1c6da1098e23187e3ee6cc10f90fb07358a579d983a46ec32a8b49584fa774d98d9b9bfec3a33fcb2963b (by decide) h (by decide +kernel)
  have h:=go 8901 0x23bc3e813c528bf4427db7ccb4dc17e00887805d6a7240113b1bde72c9390a603e0c909a2948c84e212302b1139169bd4a5121281e1c09e3f95cb6e52411e1029b44a07cf7d2842f3e682e59bd4a63993120083f2dee6a18808f06d4294a402e36340b93bc306c5ebdc169a0df9f302e2f62f07f8258a4a09e343005037003c726671db1ab5f62129b1990612e5dcf520f2684e4c0111cc96cd427c08220136752400bf5e9f3e48e40c910f623402858c94d001738d1a36619e0091b5004f3263524e567121c64d3c326009e2594eba0a3fa7417d34db802ce2871c6ac964129da3db53970679bd32a444016fda26fb7310005e8da0481d8c5d3e9604f671f9d5e8bc2beef069293bb9a6c1225c11a15c91a6114370f88f9c2c0a74319f31d8781bdd3327e04f3004e38f329768046e4cea5e4800293ec849a971c17e91bacc626404f53231d0678048484c49c23c520da1b05d64d3609e00459ea6577aa208f2002527195333d405a899289ca907128a5460088427c8a6073209e722a42bcfc25a3e5763465027900e7c28e822208f80142a553e1221361fe3c0c48d84f80ccd4a760804c40e83a9fa5fa100bf002a43eb5b53b114e8faebcdb18a62c13cc23e5216650409e04f7073094d0806 (by decide) h (by decide +kernel)
  have h:=go 9029 0x5dca21613bea8ce08009418b8573f364e7a75801aefb868a90450070d10386a20061ab8210ea0813c340c1212b0c5fb7317092b484f8027841168c28208d00ce53ab232220f190029a0b6e19da28c1a32e1b04791a910f735caebeee2aa905f9cef06acb59c0107710ddfa19d8060f0f37969acca335245ebd3e324010160f952904f171c0c2022091939550ee21926f3284646a1ffc42b2d77a4743fc4613e9b000ad10e935410e7fb8e817e2c04f19595184e00504f9bc3da746c2a34007f9621c04e560cf9ca76363cbd737c6960ec48cd173549ab48017e00a18b38366724c117522b24f992cda50e1813e87953f201a1c825a4e5f8d672d08c2066deea109f4f3a1a94000104f15a7a2e2a2a08027c240cf0033c048709d9f02fcbba92d7a2f2302bd71c39a8f4e831ef0367d9e4cd0173ecf8d81802d71d7d6ccd42daef4288165b8460e1a84c0c51ecc95a6733e7260441b190c01613775b6e4d8472aa104f322e49d1911f10bbd669483c004eaa392679816d3a3013ce628a7aa7331b219484262009ff367118263b28575321e1c64b4c0152e431c6a62045050b226cc94dc13d0eb8ca42a4b48daa1282330027ab080b5bb386440 (by decide) h (by decide +kernel)
  have h:=go 9157 0x3b31998b6182c04783fc98d28231b55af200014a465d16e189bccb0ac27c1473b294734c64a1a3a8ea344802804f0fc992222a2d52e56921d221b4827dc2104f689a12764010bf20c53433a7d442a027e1db3d281b821dec9b5177c4d185992a579c87f8002ff3763d06a8410af8958e282294ec09e40158b8c606ac821a29f4a39b8d411e1d0c049b4e13a70d92a30e400af6d7558e4c12f936880645804311e8ea2d6a32c478024f16b3690cd81a9d002c4a46066906638538569301c1c6c64d0aaf25791942553d1051c38475221c0009e112bd24e4f4982c616000f1d5044678f49468e582666a41131893e3a1f50d980ac824a874e2589546c91c802bd2f9e477e72fdba1520bab8a4dc9e7ef27c4a4929b950fb6d315c29b3707f8025697b8dafc27c9604f06f8bcc1b5270d9c9b0cf62463ebbe369817e640b2a3f9f45c51d2f03c1190bf128d8832c13e27293ec4e8203000dd7930b707527d192153605f89017e00bb7104a7bb3e1df661e647b0278e8dfafd463a6009c7a72def129d04f9904f88582c8f10ca912e36622815c589919c813c659278b4b428019401311cedd6e8a09f047808014d684f91c936f10d0bb3e8d03873621a6599bc6c420df80282299a46e7608b3794888c1833611e02f91f3a (by decide) h (by decide +kernel)
  have h:=go 9285 0xf964f80d85306d86340552b1e067980012f38773d3f464ea94151d4a09e400d07c641c022a6413c04e08f005dea9c1bfbf4128d8d82787e26451db2ae6fb9640278f56005a6b264f94dd625654a64c0fe31d1936d08621424312244246f29688cbe320059f21e36768808f1b29913f170a026dc0e0fd7deaddef527372417eba147c3fc6e80090dca7c53f3504fb51bceaf1c0e7d086646badd6939166a8d0e1a36d4aad12000a2b0fb61bbd3e3e8c600ac135320e7bf694a98656c1b197d90acdce06380119b38f25e9a823d7121d2310067409f1286939f40e042d0d92d23509704f8000bf355682335405f96d08da4d8d86791853bc6947011e30e698625a1df01a73e58f361d3ffdd0d4dea12f21e3ea562c1a1d380aa4449707d65766f2ea4e037ca594c8d15975c9f0df214190e531ac19ec099b32610b3eacc150d778da288fc016cfce661c9e1047a4293a4c554ea1ad86a23d69f0340c82797911f3a29b0c232bc010e3f9484f8bc134a8290808e9987047a45154a5c04f200b1cd40e5bd410700151fb0dd9d9c92c150b1504faa4e4342a81613813c8680afb06c39af2e33c8e94e890284d88028f4a3a65f39b522d3cf9b00085f8c6762047e7c08f20e28c279574ea1208f200a6fdf1f0e505a9d398ae4fc1f36 (by decide) h (by decide +kernel)
  have h:=go 9413 0x14a49b55920e0f0eb0e1de5f0b9792070759907417e40104f2ae5764efd300366d25e92ede8cf03132b5292205253f32c42fc6665c632038063b932384cc8dc0b212008a8881b662c27d2c27cae19e25b7424831742457c35c5a9590c451cfb870d6ba6427c0104feb627fbbb5e0d1454f964993023f7c5d62f9f9d380dfc1ea580f2c09f99001e6f4b133d129609f4d01921067802c8b32819b1e99048a171b1b1517b38bc4e76013c2abc253b59b3d027924d3b41c36a7536964154d55649a65c70722093e3266453c789478478025a63cb335314ead10058f0f1f2f7e6c6302b718decd1e9d027c834c68acb4b0536ea2642a11b42e2e586b263044e5803bc6d86c23d9b152420b17b948478719133c6e9448c84a70d43020851f47c6c6a74c9a84ccc89fb26cb4ee03621a0611d46360e8ceb87990ac1b9a3737e64b0086b91f09f15823cb8bb06acb417e827fbab00938528a600a2dc6d689473924d31e53f47ca5382a4b3209ebabea33c2480c41b0dafb63425e51997a562112d1a112e868a924d329608f09c86c17e409e0436af2f3e0334b8a91f89dcc42347199002a768ad4bb4438611f1518a94c83632741a172a0d46c7a5624 (by decide) h (by decide +kernel)
  have h:=go 9541 0x903f9920786c321014d809e64249b3c50909f0d7d294c8cca5e44c76206ce0717cdaac41b2e74989f559ea9494e8d8f0990d358dce6d0b530200bd07dc3668d182978c98ad9e4d59f9005a10c76332f09c166390e3a87c90431f07037da8754d4c97823c0279f9cc98023c0041f5ac3353b325ba10bd4e80fa65094966524591b65b2eac74c04fa2a27274a71d2b259ab6ccb0e000ba0ebb9b32f39b592d4b129afa7a74543d29a3002e83c926a5c429442cb14cc990a226d61a98d2f12ce217e427d83460e7a1602fc7cc8005dbb60393732070da558e841e49f2649409e1b53298a12779d4c0104f2ad394372aa09e19c4c6c9c09e029cc9190034ffe8d2dd0c290a402fcee4422d0a9f42844a8d8ff34075191d6fb36173674c50b8687da59f58e1b42ad2209e7ced7cbcf2f3a9e04f603f5a9290737a51afba74c9c45372b264808c9d8b7342ac45bd09a12fa1d1c3c0bc0c8af827026ceceb9f3203a62c684f8bc0c8ef8fc09e7932232614e8f4e0a972557a1429600a9b21db1d48b04e952c11e04320cebcc092d72a2f62608f5c75518940d9cb8940177bec76734943000413e665f509cfa3e7548005890aa48726258d4e05c7833687449aab3624543e1cf064364ca0847c813c010df74ba2f53465ef6a47f39fcac9b46 (by decide) h (by decide +kernel)
  have h:=go 9669 0x400f5c2d2500e6f2578861dff4328e685b9b006b902f39380df63372c5e660bf0b72a4e500ff3385d25c64650c82780193ebc8335e0cf00413f028e6ecc13c9e07632027aee26d1d3e344a4666ca593c64007cb2bce0dc46ff8ab112d1d5f032146968b28e8813c501774a8c86d508eda3e9004f005f279f04e4ece2496d47d00df8ef83a1fe5a165994c3639e0e830023c014e3b2dd6e7808f5160118506704bc3e4066efa00bc8cddc72a561f64e9b903828461019c01760238343b3b5d3da95e373a5e49e04f0602e580488ea04f286964e80429ddc25e13197533a3448b6b4ef552b4a64fe548b01d4db93aadcca391b27cf5784c047c0050e153e42a3a306f173213e27183ff4e03e31287d9c31b4fb1d06f80013e5ba88f6adf9993ae1ce59a251f230075c2118a560c465298bfd9b70fbec4d21707fb7c2e8dcf89f0bf248064ca061325443e79d55d7bd39b188d9f0bf12101e9518894db893b011c69d1c6ee1942e600b6cab54cd7b1bf58a71f6c3a005661131d3454b61dac6c3fc4e49b9325b581b310d43628478c83fc0009fba5887d769a001c07cb48bfd0cc8d89946138ca11214366da9c06d3a872a17e481206ce0344a47470818f5a8c220bf017512565641b264193802f861cec3bd63c (by decide) h (by decide +kernel)
  have h:=go 9797 0x4e1997a6c8cbdb4509cbcdcd999422caa210bf1e38a65e865d58a16840af73200413e6ddca0dca72a739a73842b149c0278613000056d1d332c06aa6daf207b699002bd6513f6e861153235ac0d860124d956a52504fab00c85f8671328604f005181d7f3bb3d0e09f1d70c4313405a8393f99f094d84038f0e423b45325c609f71b8d80104f0f2348672c09ed8eb718a2131230d4e8279148765e429ea0c9804f8c54323471864f40028946d2ccb0005a0f231adcc068c7352827bbddd0a183fc025cfa0004fcf7188e72bc0bf2300ea77abe5ef51cdb3884409e2a6db2216f20ebec8da08210e54ab6a3664b16742ade51fa7390279fd8c82784b6ca748176404ea39a8aace81526a5162500ace0e008c7e25c53599d8ba13b5ee640b48fa6569c802f88a59445cb0758e35185cc74d0607e3e4c79d2e000d94a11471453805f9fadd2ad93f50a0a600a5831eb8cf24f46013c21a121e11e25de1262765f888956401926d60af2504f80bf04f82c39c0156e02cbcf4e8e478142bf6dd3a726302d22c13c582324b4ae2134d0191878510121708fbe2a6d0005fa5512f989cf412b531946685c0171737972f530185e09471102844e8980ff048da3ad1c9f600a2cf9205ca40d646c41d83228cc6a3c9b75bfb0a839dfc56ed136864c34603e4016327443125 (by decide) h (by decide +kernel)
  have h:=go 9925 0x5f74841c4c96823c09e11006c4c87f80213f2e3b9d6b5cd63324162c0d238bf4eba14da114e4c8864355ace310903205ead374d3a73a4a442111f4982e6e4b157a564008f70543e89c003a0f1fa2fe1b1da4cd07d93d3aa5813a8c002b62d6b6390ccc1a06530f803d7b9629629d3700011f70c5348e4e99ad36009e261b6dcf85203e5e4005ac41245ef51d14e927eb4841d3e21188093e86c8515a2b3606786a63235064d8b1736005e32fcb93d46000f49ed5d9bb1a85f66dcf824a179c009619ab1f065996267c3ab342e45f4a0bd71d34027bfa30549a3993c2916d4f73fda569027d2925536c017462bffb546794d11804f8a8c802d782f459cb1d8f3c323710057ad465a727372119002c0fd9a33b48272ba7c68dd4d372d2273d0c91bd332134047a13f1f0d807d8f880118e045665ac58ac52d69366013e249890a2918d4bd0c85674c8425a2f0c0189b48d1a3801ea32c0266a2674000df5752c6a60002eb613941b8681407909a254addf3936c2e365b18784781d01417140a455d5f870d79a800237efbeb9366740bf0ea4c404016891d8f6ae355df9908f0b0c7409f22823c0013e2e6649776dea946bc6773224a79197040c27d676efcc8584e9055ad21 (by decide) h (by decide +kernel)
  exact h

lemma size_at_height {V R : ℕ} (hv : V ≤ v)
    (hw : 8*(k^2*s)*v^3 < H) (hr : H ≤ 8*(R+1)*V^3) :
    k^2*s ≤ R := by
  by_contra! bad
  have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 8 bad) (Nat.pow_le_pow_left hv 3)
  exact (Nat.not_le_of_lt hw) (hr.trans hm)

set_option maxHeartbeats 1200000 in
lemma window_exclusion {V R j : ℕ} (hv : V ≤ v)
    (hk : 0 < k) (hs : 0 < s)
    (hp : (k % 2 = 1 ∧ 8 ∣ s) ∨ (4 ∣ k ∧ s % 2 = 1))
    (hw : k^2*s ≤ R) (hl : k*(A-1)^3 < s*H^2)
    (h3 : 3 ∣ H → s % 3 ≠ 1) (h9 : 3 ∣ H → 3 ∣ k → 9 ∣ k)
    (hj : s = (if k % 2 = 1 then 8 else if k % 8 = 4 then 3 else 7)+8*j)
    (hd0 : 0 < d) (hd : v*d < A) (hg : k*A^3 = s*H^2+d^2)
    (tab :
      (H = 9223372036854775808 ∧ V = 5423 ∧ R = 7229044) ∨
      (H = 27670116110564327424 ∧ V = 7057 ∧ R = 9841485) ∨
      (H = 18446744073709551616 ∧ V = 6935 ∧ R = 6913378) ∨
      (H = 55340232221128654848 ∧ V = 3614 ∧ R = 11972157) ∨
      (H = 36893488147419103232 ∧ V = 5421 ∧ R = 8963431) ∨
      (H = 110680464442257309696 ∧ V = 2511 ∧ R = 13645877)) : False := by
  by_cases he : k = 1
  · subst k
    have h8 : 8 ∣ s := by rcases hp with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
    norm_num at hw hj
    rcases tab with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact one_table (step := 8) (base := 8) (c := 22340683707) (i := j)
        hv hl hd0 hd hg hj rfl
            (Or.inl (⟨rfl, rfl, rfl, rfl, rfl, by omega⟩))
    · have hm := h3 (by decide)
      by_cases he : s % 24 = 8
      · exact one_table (step := 24) (base := 8) (c := 67022051120) (i := s / 24)
          hv hl hd0 hd hg (by omega) rfl
            (Or.inr (Or.inl (⟨rfl, rfl, rfl, rfl, rfl, by omega⟩)))
      · exact one_table (step := 24) (base := 24) (c := 67022051120) (i := s / 24-1)
          hv hl hd0 hd hg (by omega) rfl
            (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl, rfl, rfl, by omega⟩))))
    · exact one_table (step := 8) (base := 8) (c := 35463624818) (i := j)
        hv hl hd0 hd hg hj rfl
            (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl, rfl, rfl, by omega⟩)))))
    · have hm := h3 (by decide)
      by_cases he : s % 24 = 8
      · exact one_table (step := 24) (base := 8) (c := 106390874453) (i := s / 24)
          hv hl hd0 hd hg (by omega) rfl
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl, rfl, rfl, by omega⟩))))))
      · exact one_table (step := 24) (base := 24) (c := 106390874453) (i := s / 24-1)
          hv hl hd0 hd hg (by omega) rfl
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl, rfl, rfl, by omega⟩)))))))
    · exact one_table (step := 8) (base := 8) (c := 56294995343) (i := j)
        hv hl hd0 hd hg hj rfl
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl, rfl, rfl, by omega⟩))))))))
    · have hm := h3 (by decide)
      by_cases he : s % 24 = 8
      · exact one_table (step := 24) (base := 8) (c := 168884986027) (i := s / 24)
          hv hl hd0 hd hg (by omega) rfl
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl, rfl, rfl, by omega⟩)))))))))
      · exact one_table (step := 24) (base := 24) (c := 168884986027) (i := s / 24-1)
          hv hl hd0 hd hg (by omega) rfl
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, rfl, rfl, rfl, rfl, by omega⟩)))))))))
  · have h4 : k % 4 ≠ 2 := by rcases hp with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    exact many_table hv (by omega : 2 ≤ k) hs hw hl hd0 hd hg h4
      h9 h3 hj tab


-- Scaling (H,A,d) by (8,4,8) makes the same table serve heights three
-- apart. Only the bound on v*d has to be adjusted.
lemma triple_scale {V : ℕ} (hk : 0 < k) (hV : 0 < V) (hv : 2*V ≤ v)
    (hd : v*d < A) (hg : k*A^3 = s*H^2+d^2) :
    k*(4*A-1)^3 < s*(8*H)^2 ∧ V*(8*d) < 4*A ∧
    k*(4*A)^3 = s*(8*H)^2+(8*d)^2 := by
  have ht : V*(8*d) < 4*A := by
    have hn := (Nat.mul_le_mul_right d hv).trans_lt hd
    rw [show V*(8*d) = 4*(2*V*d) by ring]
    exact Nat.mul_lt_mul_of_pos_left hn (by decide)
  have he : k*(4*A)^3 = s*(8*H)^2+(8*d)^2 := by
    calc
      _ = 64*(k*A^3) := by ring
      _ = _ := by rw [hg]; ring
  refine ⟨?_, ht, he⟩
  have hh : 8*d < 4*A := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hV) ht
  have h1 : (4*A-1)^3+(4*A)^2 ≤ (4*A)^3 := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show 1 ≤ 4*A by omega)
    rw [hm, Nat.add_sub_cancel_left]
    rw [show (1+m)^3 = m^3+(1+m)^2+(2*m^2+m) by ring]
    omega
  have h2 := Nat.mul_le_mul_left k h1
  rw [Nat.left_distrib, he] at h2
  have h3 := lt_of_lt_of_le (Nat.pow_lt_pow_left hh (by decide : 2 ≠ 0))
    (Nat.le_mul_of_pos_left ((4*A)^2) hk)
  omega

set_option maxHeartbeats 1600000 in
lemma advance {h a : ℕ} (hh : 62 ≤ h) (ha : a = 1 ∨ a = 3)
    (hhv : H = 2^(h-1)*a) (hv : Odd v) (hn : 10^23 < 2*(H*v))
    (hk : 0 < k) (hs : 0 < s)
    (hp : (k % 2 = 1 ∧ 8 ∣ s) ∨ (4 ∣ k ∧ s % 2 = 1))
    (hw : 8*(k^2*s)*v^3 < H) (ho : A % 2 = 1)
    (hl : k*(A-1)^3 < s*H^2)
    (hf : A*B+1 = H*v) (hr : k*v^2*A = s*B^2+1)
    (hb : 2*(k*v^2) < B) (hd0 : 0 < d) (hd : v*d < A) (hg : k*A^3 = s*H^2+d^2) :
    67 ≤ h := by
  by_contra! bad
  have hcases : h = 62 ∨ h = 63 ∨ h = 64 ∨ h = 65 ∨ h = 66 := by omega
  have ho' : v % 2 = 1 := Nat.odd_iff.mp hv
  obtain ⟨j,hj⟩ := stride_eight hv ho hs hp hr
  have h3 := fun hh => mod_three hh hf (defect hf hr hg)
  have h9 := fun hh => full_three hh hf hg
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> rcases ha with rfl | rfl
  · have e : H = 2305843009213693952 := by rw [hhv]; decide
    rw [e] at hn hw hl hf hg h3 h9
    have hv' : 21685 ≤ v := by omega
    have bound : k^2*s ≤ 6913378 := size_at_height hv' hw (by decide)
    obtain ⟨hl',hd',hg'⟩ := triple_scale (V := 6935) hk (by decide) (by omega) hd hg
    exact window_exclusion (H := 18446744073709551616) (le_refl 6935) hk hs hp bound hl'
      (fun h => h3 (by omega)) (fun h => h9 (by omega)) hj (by positivity) hd' hg'
      (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))
  · have e : H = 6917529027641081856 := by rw [hhv]; decide
    rw [e] at hn hw hl hf hg h3 h9
    have hv' : 7229 ≤ v := by omega
    have bound : k^2*s ≤ 11972157 := size_at_height hv' hw (by decide)
    obtain ⟨hl',hd',hg'⟩ := triple_scale (V := 3614) hk (by decide) (by omega) hd hg
    exact window_exclusion (H := 55340232221128654848) (le_refl 3614) hk hs hp bound hl'
      (fun h => h3 (by omega)) (fun h => h9 (by omega)) hj (by positivity) hd' hg'
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))
  · have e : H = 4611686018427387904 := by rw [hhv]; decide
    rw [e] at hn hw hl hf hg h3 h9
    have hv' : 10843 ≤ v := by omega
    have bound : k^2*s ≤ 8963431 := size_at_height hv' hw (by decide)
    obtain ⟨hl',hd',hg'⟩ := triple_scale (V := 5421) hk (by decide) (by omega) hd hg
    exact window_exclusion (H := 36893488147419103232) (le_refl 5421) hk hs hp bound hl'
      (fun h => h3 (by omega)) (fun h => h9 (by omega)) hj (by positivity) hd' hg'
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))))
  · have e : H = 13835058055282163712 := by rw [hhv]; decide
    rw [e] at hn hw hl hf hg h3 h9
    have hv' : 3615 ≤ v := by omega
    have hv' := rows_63_3 hv hv' hk hs hf hb hr
    have bound : k^2*s ≤ 13645877 := size_at_height hv' hw (by decide)
    obtain ⟨hl',hd',hg'⟩ := triple_scale (V := 2511) hk (by decide) (by omega) hd hg
    exact window_exclusion (H := 110680464442257309696) (le_refl 2511) hk hs hp bound hl'
      (fun h => h3 (by omega)) (fun h => h9 (by omega)) hj (by positivity) hd' hg'
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl,rfl,rfl⟩))))))
  · have e : H = 9223372036854775808 := by rw [hhv]; decide
    rw [e] at hn hw hl hf hg h3 h9
    have hv' : 5423 ≤ v := by omega
    have bound : k^2*s ≤ 7229044 := size_at_height hv' hw (by decide)
    exact window_exclusion (by omega : 5423 ≤ v) hk hs hp bound hl h3 h9 hj hd0 hd hg
      (Or.inl ⟨rfl,rfl,rfl⟩)
  · have e : H = 27670116110564327424 := by rw [hhv]; decide
    rw [e] at hn hw hl hf hg h3 h9
    have hv' : 1809 ≤ v := by omega
    have hv' := rows_64_3 hv hv' hk hs hf hb hr
    have bound : k^2*s ≤ 9841485 := size_at_height hv' hw (by decide)
    exact window_exclusion (by omega : 7057 ≤ v) hk hs hp bound hl h3 h9 hj hd0 hd hg
      (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))
  · have e : H = 18446744073709551616 := by rw [hhv]; decide
    rw [e] at hn hw hl hf hg h3 h9
    have hv' : 2711 ≤ v := by omega
    have hv' := rows_65_1 hv hv' hk hs hf hb hr
    have bound : k^2*s ≤ 6913378 := size_at_height hv' hw (by decide)
    exact window_exclusion (by omega : 6935 ≤ v) hk hs hp bound hl h3 h9 hj hd0 hd hg
      (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))
  · have e : H = 55340232221128654848 := by rw [hhv]; decide
    rw [e] at hn hw hl hf hg h3 h9
    have hv' : 905 ≤ v := by omega
    have hv' := rows_65_3 hv hv' hk hs hf hb hr
    have bound : k^2*s ≤ 11972157 := size_at_height hv' hw (by decide)
    exact window_exclusion (by omega : 3614 ≤ v) hk hs hp bound hl h3 h9 hj hd0 hd hg
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))
  · have e : H = 36893488147419103232 := by rw [hhv]; decide
    rw [e] at hn hw hl hf hg h3 h9
    have hv' : 1357 ≤ v := by omega
    have hv' := rows_66_1 hv hv' hk hs hf hb hr
    have bound : k^2*s ≤ 8963431 := size_at_height hv' hw (by decide)
    exact window_exclusion (by omega : 5421 ≤ v) hk hs hp bound hl h3 h9 hj hd0 hd hg
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))))
  · have e : H = 110680464442257309696 := by rw [hhv]; decide
    rw [e] at hn hw hl hf hg h3 h9
    have hv' : 453 ≤ v := by omega
    have hv' := rows_66_3 hv hv' hk hs hf hb hr
    have bound : k^2*s ≤ 13645877 := size_at_height hv' hw (by decide)
    exact window_exclusion (by omega : 2511 ≤ v) hk hs hp bound hl h3 h9 hj hd0 hd hg
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl,rfl,rfl⟩))))))

def H1 : Prop :=
∀ h v B : ℕ,
    let a : ℕ := 1
    let H := 2^(h-1)*a
    let A := (H*v-1) / B
    let K := ((A : ZMod B)⁻¹).val
    let k := K / v^2
    let s := (K*A-1) / B^2
    let u := k*s*v / 4
    let P := k^2*s*v^3
    let N := H*v
    let C := K*A
    67 ≤ h → Odd v → 3*(a*v)^3 < 2^h → 10^23 < 2*(H*v) →
    B ∣ H*v-1 → A % 2 = 1 → 0 < k → 0 < s →
    ((k % 2 = 1 ∧ 8 ∣ s) ∨ (4 ∣ k ∧ s % 2 = 1)) →
    K = k*v^2 → K*A = s*B^2+1 → 8*P < H → 2*K < B → B < P → 23 ≤ B → 11*K ≠ 5*B →
    H < k^4*s^3*v^6 → H < 8*k^5*s^2*v^8 → k*H^5 < 512*P^12 →
    H^4 < 256*k^17*s^10*v^24 → H^7 < 131072*P^16 →
    H^3 < 2^33*k^14*s^6*v^22 → H^17 < 2^115*P^38 →
    N^14 < 2^41*C^17 → N^19 < 2^68*C^23 →
    N^5 < 2*(N^2+C-2*N*C)^3 →
    s*B^3+B+K = k*H*v^3 →
    (∀ x : ℕ, s^2*k*a*2^((h-1) % 3) ≠ x^3) →
    (∀ r : ℕ, B*(B-2*K) ≠ r^2) →
    (∀ w r L t c : ℕ, w*L = H → w^2*r^3 = k → Odd r → Nat.Coprime r L →
      (0 < c ∧ c ≤ 21 ∧ 2730 % c = 0 ∧ c ≠ 14) → s ≠ c*t^2) →
    (∃ X Y R T : ℕ, X*Y = s ∧ Nat.Coprime R T ∧
      B*X+v^2 < R ∧ B*Y+v^2 < T ∧ R*T+1 = 2*(H*v)) →
    ∀ z : ℕ, let p := u+z
    0 < z → k*s < 18*z^3 → s^2 ≤ 144*v^2*z^3 →
    k*s^2 ≤ 288*z^4 → k*s^6 ≤ 50096498540544*v^4*z^9 →
    (6*K ≤ B → 3*(z*B) < P) →
    (∃ g q x y : ℕ, v < g ∧ v < q ∧ v*s ≤ g^2 ∧ v*s ≤ q^2 ∧
      Nat.Coprime g q ∧ g*q = A ∧ g*x = p ∧ p < q*y ∧ 4*(x*y) = k*s ∧ x^2 ∣ k*z) →
    (∀ b m : ℕ, ((∃ p, b=2*p ∧ 0 < p ∧ 2*p < m ∧ 3 < m ∧ Odd m ∧ m.Coprime p ∧ 2^96*m^24 < 2*N) ∨ Odd b ∨ b = 2 ∧ m = 3) → b ≤ m →
      let D := ((m : ℤ)*Int.ofNat (C+2*(v*p*B))-b*N).natAbs
      N^4 ≤ 14*m*D^5+200*m^5*N^3*(2*D+m)) →
    s*z*B^2+z ≠ K*p*s*B+k*v^3*p^2

def H2 : Prop :=
∀ h v B : ℕ,
    let a : ℕ := 3
    let H := 2^(h-1)*a
    let A := (H*v-1) / B
    let K := ((A : ZMod B)⁻¹).val
    let k := K / v^2
    let s := (K*A-1) / B^2
    let u := k*s*v / 4
    let P := k^2*s*v^3
    let N := H*v
    let C := K*A
    67 ≤ h → Odd v → 3*(a*v)^3 < 2^h → 10^23 < 2*(H*v) →
    B ∣ H*v-1 → A % 2 = 1 → 0 < k → 0 < s →
    ((k % 2 = 1 ∧ 8 ∣ s) ∨ (4 ∣ k ∧ s % 2 = 1)) →
    K = k*v^2 → K*A = s*B^2+1 → 8*P < H → 2*K < B → B < P → 23 ≤ B → 11*K ≠ 5*B →
    H < k^4*s^3*v^6 → H < 8*k^5*s^2*v^8 → k*H^5 < 512*P^12 →
    H^4 < 256*k^17*s^10*v^24 → H^7 < 131072*P^16 →
    H^3 < 2^33*k^14*s^6*v^22 → H^17 < 2^115*P^38 →
    N^14 < 2^41*C^17 → N^19 < 2^68*C^23 →
    N^5 < 2*(N^2+C-2*N*C)^3 →
    s*B^3+B+K = k*H*v^3 →
    (∀ x : ℕ, s^2*k*a*2^((h-1) % 3) ≠ x^3) →
    (∀ r : ℕ, B*(B-2*K) ≠ r^2) →
    (∀ w r L t c : ℕ, w*L = H → w^2*r^3 = k → Odd r → Nat.Coprime r L →
      (0 < c ∧ c ≤ 21 ∧ 2730 % c = 0 ∧ c ≠ 14) → s ≠ c*t^2) →
    (∃ X Y R T : ℕ, X*Y = s ∧ Nat.Coprime R T ∧
      B*X+v^2 < R ∧ B*Y+v^2 < T ∧ R*T+1 = 2*(H*v)) →
    ∀ z : ℕ, let p := u+z
    0 < z → k*s < 18*z^3 → s^2 ≤ 144*v^2*z^3 →
    k*s^2 ≤ 288*z^4 → k*s^6 ≤ 50096498540544*v^4*z^9 →
    (6*K ≤ B → 3*(z*B) < P) →
    (∃ g q x y : ℕ, v < g ∧ v < q ∧ v*s ≤ g^2 ∧ v*s ≤ q^2 ∧
      Nat.Coprime g q ∧ g*q = A ∧ g*x = p ∧ p < q*y ∧ 4*(x*y) = k*s ∧ x^2 ∣ k*z) →
    (∀ b m : ℕ, ((∃ p, b=2*p ∧ 0 < p ∧ 2*p < m ∧ 3 < m ∧ Odd m ∧ m.Coprime p ∧ 2^96*m^24 < 2*N) ∨ Odd b ∨ b = 2 ∧ m = 3) → b ≤ m →
      let D := ((m : ℤ)*Int.ofNat (C+2*(v*p*B))-b*N).natAbs
      N^4 ≤ 14*m*D^5+200*m^5*N^3*(2*D+m)) →
    s*z*B^2+z ≠ K*p*s*B+k*v^3*p^2

set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → OMA.R_Erdos699_erdos_699_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro r₁ r₂ h a v k s A B d H hh ha hv hv3 hn hk hs hp hw ho hl hf hb hr hd0 hd hg
  have hnext := advance hh ha rfl hv hn hk hs hp hw ho hl hf hr hb hd0 hd hg
  have hv0 : 0 < v := hv.pos
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 61 ≤ h-1)
  have hH : 2^61 ≤ H := le_trans hpow (Nat.le_mul_of_pos_right _ (by omega : 0 < a))
  obtain ⟨hbd,hAdef,hKdef,hkdef,hsdef⟩ := recover hv0 hf hb hr
  obtain ⟨z,hz0,he,hz⟩ := small_shift hv hk hs hp hf hb hr hg
  obtain ⟨u,hu⟩ := dvd_mul_of_dvd_left (four_ks hp) v
  have hud : k*s*v / 4 = u := by rw [hu]; exact Nat.mul_div_cancel_left _ (by decide)
  have hq := quad hu rfl hr he hz
  have ht := dual hf hr
  have hn' := fun h : 3*(k*v^2) ≤ B => narrow hv0 hk hs h hr he hz
  have hB := upper_B hv0 hk hs hp hr he hz0 hz
  obtain ⟨h₁,h₂,h₅,hks,hss,hf'⟩ := both_bounds hv0 hk hs hH hu hz0 hb ht hn' hq
  obtain ⟨hs2,hs6,h₄,h₇,h₃,h₁₇⟩ := last_bounds hv0 hk hs hH hu hz0 hb ht hf' hq h₂ hss
  obtain ⟨hedge,hedge3,hcentre,_,_,_,hdir⟩ := column_bounds hv hk hs hp hf hb hr hg
  have hN : 64 ≤ H*v := le_trans (by omega : 64 ≤ H) (Nat.le_mul_of_pos_right _ hv0)
  have hev : Even (H*v) := by
    have hp2 := Nat.pow_dvd_pow 2 (by omega : 1 ≤ h-1)
    rw [pow_one] at hp2
    exact even_iff_two_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp2 _) _)
  have hdir' : ∀ b m : ℕ, ((∃ p, b=2*p ∧ 0 < p ∧ 2*p < m ∧ 3 < m ∧ Odd m ∧ m.Coprime p ∧ 2^96*m^24 < 2*(H*v)) ∨ Odd b ∨ b = 2 ∧ m = 3) → b ≤ m →
      let D := ((m : ℤ)*Int.ofNat (k*v^2*A+2*(v*(u+z)*B))-b*(H*v)).natAbs
      (H*v)^4 ≤ 14*m*D^5+200*m^5*(H*v)^3*(2*D+m) := by
    have he' := (shift_product hu rfl he hz).1
    have hj : k*v^2*A+2*(v*(u+z)*B)+v*B*d = H*v := by
      rw [hr,←hf,he']; ring
    have hj' : k*v^2*A+2*(v*(u+z)*B) = H*v-v*B*d := by omega
    rw [hj']
    intro b m ho hm
    refine hdir b m hN hev ?_ hm
    rcases ho with hot | ho
    · exact Or.inl hot
    right
    rcases ho with ho | ⟨h₂,h₃⟩
    · exact Or.inl ho
    right
    refine ⟨h₂,h₃,?_⟩
    rw [←hj']
    have hA0 : 0 < k*v^2*A := by omega
    refine ⟨lt_of_lt_of_le hA0 (Nat.le_add_right _ _),?_⟩
    rcases ha with h1 | h3
    · left
      refine ⟨h,v,hv0,hv,⟨k*v*A+2*((u+z)*B),by ring⟩,?_⟩
      unfold H
      rw [h1,← Nat.sub_add_cancel (by omega : 1 ≤ h)]
      simp only [Nat.add_sub_cancel_right,pow_succ]
      ring
    · right
      unfold H
      rw [h3]
      exact ⟨2*(2^(h-1)*v),by ring⟩
  have hel := eleven_step (i := h-1) ha rfl hf hr hg hN
  have hmid := short_middle (i:=h-1) ha rfl hv (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega : 5 ≤ h-1)) _) hN hf hb hr hg
  have hcube := no_scaled_cube (h := h) (a := a) hs hb ht
  have hsq := nonsquare hk hs hv0 hf hb hr hg
  have hnorm := norm_exclusion (e := h-1) (a := a) (by omega) (by omega) rfl hk hs ho hf hb hr hg
  obtain ⟨haP,hpP⟩ := shift_product hu rfl he hz
  obtain ⟨g,q,x,y,hg0,hq0,hx,hy,hco,hA',hxg,hyq,hxy,hLin⟩ :=
    split_shift hv0 hs (by omega) (by omega : 0 < u+z) hf hr hu haP hpP
  have hr' : k*v^2*(g*q) = s*B^2+1 := by rw [hA',hr]
  have hAeq : g*q = s*B+v*(g*x+q*y) := by
    rw [hA',hxg,hyq,haP]; ring
  obtain ⟨hgv,hqv,hgw,hqw,hxd⟩ := weighted_pair hv0 hs (by omega) (by omega : 0 < g)
    (by omega : 0 < q) hx hy hu hAeq hxy hxg hr'
  have hout := outer_pair hv0 hk hs hgv hqv hxy hLin hr'
  have hw' : 8*(k^2*s*v^3) < H := by rwa [← mul_assoc]
  have hqy : u+z < q*y := by omega
  change (2^(h-1)*a*v-1) / B = A at hAdef
  rcases ha with rfl | rfl
  · have t := r₁ h v B
    dsimp only at t
    rw [hAdef,hKdef,hkdef,hsdef,hud] at t
    exact t hnext hv hv3 hn hbd ho hk hs hp rfl hr hw' hb hB hmid hel h₁ h₂ h₅ h₄ h₇ h₃ h₁₇
      hedge hedge3 hcentre ht hcube hsq hnorm hout z hz0 hks hss hs2 hs6 hf'
      ⟨g,q,x,y,hgv,hqv,hgw,hqw,hco,hA',hxg,hqy,hxy,hxd⟩ hdir' hq
  · have t := r₂ h v B
    dsimp only at t
    rw [hAdef,hKdef,hkdef,hsdef,hud] at t
    exact t hnext hv hv3 hn hbd ho hk hs hp rfl hr hw' hb hB hmid hel h₁ h₂ h₅ h₄ h₇ h₃ h₁₇
      hedge hedge3 hcentre ht hcube hsq hnorm hout z hz0 hks hss hs2 hs6 hf'
      ⟨g,q,x,y,hgv,hqv,hgw,hqw,hco,hA',hxg,hqy,hxy,hxd⟩ hdir' hq

end OMA.R_Erdos699_erdos_699_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
