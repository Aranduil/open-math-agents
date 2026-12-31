import OMAStatements.S_oeis_a110668_c2
import Mathlib

/-!
Proof for the corrected edition of A110668.

Row m of the array is row 0 divided by (1-x)^m. The row r0(n) = n * per(n), per = 1, 1, 0, -1,
-1, 0 repeated, has the series x(1-2x)/(1-t)^2 with t = x(1-x). Expanding 1/(1-t)^2 up to t^n,
the coefficient of x^n of r0/(1-x)^n is a sum over j of (j+1) times the coefficient of x^(n-j-1)
of (1-2x)/(1-x)^(n-j), and that coefficient is binom(2d,d) - 2 binom(2d-1,d) = 0 for
d = n-j-1 > 0 and 1 for d = 0. So the diagonal of the array on r0 is n. A row with that diagonal
is unique, since a(n,n) is r(n) plus a combination of earlier entries of r. The g.f. of row 3
follows.
-/

namespace OMA.P_oeis_a110668_c2
open OMA.S_oeis_a110668_c2
open PowerSeries Finset

/-- The periodic sequence 1, 1, 0, -1, -1, 0. -/
def per (n : ℕ) : ℤ :=
  if n % 6 = 0 then 1 else if n % 6 = 1 then 1 else if n % 6 = 2 then 0
  else if n % 6 = 3 then -1 else if n % 6 = 4 then -1 else 0

/-- The first row n * per n. -/
def r0 (n : ℕ) : ℤ := (n : ℤ) * per n

theorem per_rec (n : ℕ) : per (n + 2) = per (n + 1) - per n := by
  have h : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
  unfold per
  rcases (by omega : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5)
    with h | h | h | h | h | h <;>
  · have h1 : (n + 1) % 6 = (n % 6 + 1) % 6 := by omega
    have h2 : (n + 2) % 6 = (n % 6 + 2) % 6 := by omega
    rw [h1, h2, h]
    norm_num

theorem arr_z (r : ℕ → ℤ) (n : ℕ) : arr r 0 n = r n := by rw [arr]

theorem arr_sz (r : ℕ → ℤ) (m : ℕ) : arr r (m + 1) 0 = 0 := by rw [arr]

theorem arr_ss (r : ℕ → ℤ) (m n : ℕ) :
    arr r (m + 1) (n + 1) = arr r m (n + 1) + arr r (m + 1) n := by rw [arr]

/-- The series of all ones. -/
noncomputable def I : ℤ⟦X⟧ := mk 1

theorem hI : I * (1 - X) = 1 := mk_one_mul_one_sub_eq_one ℤ

/-- Row m of the array as a series. -/
noncomputable def R (r : ℕ → ℤ) (m : ℕ) : ℤ⟦X⟧ := mk fun n => arr r m n

theorem arr_zero (r : ℕ → ℤ) (h : r 0 = 0) : ∀ m, arr r m 0 = 0
  | 0 => by rw [arr_z, h]
  | m + 1 => arr_sz r m

theorem R_succ (r : ℕ → ℤ) (h : r 0 = 0) (m : ℕ) : R r (m + 1) * (1 - X) = R r m := by
  ext n
  rw [mul_sub, mul_one, map_sub]
  rcases n with _ | n
  · rw [coeff_zero_mul_X]
    simp [R, arr_zero r h]
  · rw [coeff_succ_mul_X]
    simp only [R, coeff_mk]
    rw [arr_ss]
    ring

theorem R_eq (r : ℕ → ℤ) (h : r 0 = 0) (m : ℕ) : R r m = R r 0 * I ^ m := by
  induction m with
  | zero => rw [pow_zero, mul_one]
  | succ m ih =>
    have := R_succ r h m
    calc R r (m + 1) = R r (m + 1) * (I * (1 - X)) := by rw [hI, mul_one]
      _ = (R r (m + 1) * (1 - X)) * I := by ring
      _ = R r 0 * I ^ (m + 1) := by rw [this, ih]; ring

/-- The first row has the generating function x(1-2x)/(1-x+x^2)^2. -/
theorem R0_eq : R r0 0 * (1 - X * (1 - X)) ^ 2 = X * (1 - 2 * X) := by
  have e : (1 - X * (1 - X) : ℤ⟦X⟧) ^ 2 * 1
      = 1 - 2 * X + 3 * (X * X) - 2 * (X * X * X) + X * X * X * X := by ring
  have e2 : R r0 0 * (1 - X * (1 - X)) ^ 2
      = R r0 0 - 2 * (R r0 0 * X) + 3 * (R r0 0 * X * X) - 2 * (R r0 0 * X * X * X)
        + R r0 0 * X * X * X * X := by
    rw [← mul_one ((1 - X * (1 - X) : ℤ⟦X⟧) ^ 2), e]
    ring
  have e3 : (X * (1 - 2 * X) : ℤ⟦X⟧) = 1 * X - 2 * (1 * X * X) := by ring
  have hc : ∀ n, coeff n (R r0 0) = (n : ℤ) * per n := fun n => by
    simp [R, arr_z, r0]
  have hcc : constantCoeff (R r0 0) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hc]
    simp
  have h2 : ∀ (c : ℤ) (f : ℤ⟦X⟧) (n : ℕ), coeff n ((c : ℤ⟦X⟧) * f) = c * coeff n f := by
    intro c f n
    rw [show ((c : ℤ) : ℤ⟦X⟧) = C c by simp, coeff_C_mul]
  rw [e2, e3]
  ext n
  have t2 := h2 2
  have t3 := h2 3
  push_cast at t2 t3
  rcases n with _ | _ | _ | _ | n
  · simp [t2, t3, coeff_zero_mul_X, hc, hcc]
  · simp [t2, t3, coeff_zero_mul_X, coeff_succ_mul_X, hc, hcc, per, coeff_one, coeff_X]
  · simp [t2, t3, coeff_zero_mul_X, coeff_succ_mul_X, hc, hcc, per, coeff_one, coeff_X]
  · simp [t2, t3, coeff_zero_mul_X, coeff_succ_mul_X, hc, hcc, per, coeff_one, coeff_X]
  · simp only [map_add, map_sub, t2, t3, coeff_succ_mul_X, hc, coeff_one]
    have p2 := per_rec n
    have p3 := per_rec (n + 1)
    have p4 := per_rec (n + 2)
    simp only [show n + 1 + 1 = n + 2 from rfl, show n + 2 + 1 = n + 3 from rfl,
      show n + 3 + 1 = n + 4 from rfl, show n + 1 + 2 = n + 3 from rfl,
      show n + 2 + 2 = n + 4 from rfl] at p3 p4 ⊢
    simp
    push_cast
    rw [p4, p3, p2]
    ring

theorem cen (d : ℕ) : coeff d ((1 - 2 * X) * I ^ (d + 1)) = if d = 0 then 1 else 0 := by
  have h2 : ∀ (f : ℤ⟦X⟧) (n : ℕ), coeff n (2 * f) = 2 * coeff n f := by
    intro f n
    rw [show (2 : ℤ⟦X⟧) = C 2 by simp, coeff_C_mul]
  rw [I, mk_one_pow_eq_mk_choose_add, sub_mul, one_mul, map_sub, mul_assoc, h2]
  rcases d with _ | m
  · simp
  · rw [coeff_succ_X_mul, coeff_mk, coeff_mk, if_neg (by omega)]
    have h := Nat.choose_succ_succ (2 * m + 1) m
    have hs := Nat.choose_symm_half m
    rw [show m + 1 + (m + 1) = (2 * m + 1) + 1 by ring, show m + 1 + m = 2 * m + 1 by ring, h, hs]
    push_cast
    ring

theorem Q_eq (t : ℤ⟦X⟧) (N : ℕ) :
    (1 - t) ^ 2 * ∑ j ∈ range N, ((j : ℤ⟦X⟧) + 1) * t ^ j
      = 1 - ((N : ℤ⟦X⟧) + 1) * t ^ N + (N : ℤ⟦X⟧) * t ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- The diagonal of the array built on r0. -/
theorem diag0 (n : ℕ) : coeff n (R r0 0 * I ^ n) = (n : ℤ) := by
  have hq := Q_eq (X * (1 - X)) (n + 1)
  have hI' : ∀ j, ((1 - X : ℤ⟦X⟧)) ^ j * I ^ j = 1 := fun j => by
    rw [← mul_pow, mul_comm, hI, one_pow]
  have key : R r0 0 * I ^ n =
      (∑ j ∈ range (n + 1), ((j : ℤ⟦X⟧) + 1) * (X ^ (j + 1) * ((1 - 2 * X) * I ^ (n - j))))
      + X ^ (n + 1) * (R r0 0 * (1 - X) ^ (n + 1) * I ^ n *
          (((n + 1 : ℕ) : ℤ⟦X⟧) + 1 - ((n + 1 : ℕ) : ℤ⟦X⟧) * (X * (1 - X)))) := by
    have e1 : (∑ j ∈ range (n + 1), ((j : ℤ⟦X⟧) + 1) * (X ^ (j + 1) * ((1 - 2 * X) * I ^ (n - j))))
        = X * (1 - 2 * X) * I ^ n * ∑ j ∈ range (n + 1), ((j : ℤ⟦X⟧) + 1) * (X * (1 - X)) ^ j := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hj' : j ≤ n := by
        have := mem_range.mp hj
        omega
      have : I ^ n = I ^ j * I ^ (n - j) := by rw [← pow_add]; congr 1; omega
      rw [this, mul_pow]
      linear_combination (-((j : ℤ⟦X⟧) + 1) * X ^ (j + 1) * (1 - 2 * X) * I ^ (n - j)) * hI' j
    rw [e1, ← R0_eq]
    simp only [mul_pow] at hq ⊢
    generalize (1 - X : ℤ⟦X⟧) = W at hq ⊢
    linear_combination (-(R r0 0 * I ^ n)) * hq
  rw [key, map_add, coeff_X_pow_mul', if_neg (by omega), add_zero, map_sum]
  have h2 : ∀ (c : ℕ) (f : ℤ⟦X⟧) (k : ℕ), coeff k (((c : ℤ⟦X⟧) + 1) * f) = ((c : ℤ) + 1) * coeff k f := by
    intro c f k
    rw [show ((c : ℤ⟦X⟧) + 1) = C ((c : ℤ) + 1) by simp, coeff_C_mul]
  rcases n with _ | k
  · simp [h2, coeff_X_pow_mul']
  · rw [sum_eq_single k]
    · rw [h2, coeff_X_pow_mul', if_pos (le_refl _), Nat.sub_self,
        show k + 1 - k = 0 + 1 by omega, cen, if_pos rfl]
      push_cast
      ring
    · intro j hj hjk
      have hj' := mem_range.mp hj
      by_cases hlt : j < k
      · rw [h2, coeff_X_pow_mul', if_pos (by omega),
          show k + 1 - j = (k + 1 - (j + 1)) + 1 by omega, cen, if_neg (by omega), mul_zero]
      · rw [h2, coeff_X_pow_mul', if_neg (by omega), mul_zero]
    · intro h
      exact absurd (mem_range.mpr (by omega)) h

theorem diag_r0 : Diagonal r0 := by
  intro n
  have h := R_eq r0 (by simp [r0]) n
  have := diag0 n
  rw [← h] at this
  simpa [R, arr_z] using this

/-- Linearity: the array of a difference vanishes left of the first nonzero entry. -/
theorem arr_congr (r s : ℕ → ℤ) (n : ℕ) (h : ∀ k < n, r k = s k) :
    ∀ m k, k < n → arr r m k = arr s m k := by
  intro m
  induction m with
  | zero => intro k hk; rw [arr_z, arr_z]; exact h k hk
  | succ m ih =>
    intro k
    induction k with
    | zero => intro _; rw [arr_sz, arr_sz]
    | succ k ihk =>
      intro hk
      rw [arr_ss, arr_ss, ih (k + 1) hk, ihk (by omega)]

theorem arr_diff (r s : ℕ → ℤ) (n : ℕ) (h : ∀ k < n + 1, r k = s k) :
    ∀ m, arr r m (n + 1) - arr s m (n + 1) = r (n + 1) - s (n + 1) := by
  intro m
  induction m with
  | zero => rw [arr_z, arr_z]
  | succ m ih =>
    rw [arr_ss, arr_ss, arr_congr r s (n + 1) h (m + 1) n (by omega)]
    linarith

theorem uniq (r s : ℕ → ℤ) (hr : Diagonal r) (hs : Diagonal s) : ∀ n, r n = s n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · have h1 := hr 0
      have h2 := hs 0
      rw [arr_z] at h1 h2
      rw [h1, h2]
    · have := arr_diff r s n ih (n + 1)
      rw [hr (n + 1), hs (n + 1)] at this
      linarith

theorem main' :
    (∃ r : ℕ → ℤ, Diagonal r) ∧
    ∀ r : ℕ → ℤ, Diagonal r →
      G r * (((PowerSeries.X : PowerSeries ℚ) ^ 2 - PowerSeries.X + 1) ^ 2 *
        (PowerSeries.X - 1) ^ 3) = PowerSeries.X * (2 * PowerSeries.X - 1) := by
  refine ⟨⟨r0, diag_r0⟩, fun r hr => ?_⟩
  have hrr : r = r0 := funext (uniq r r0 hr diag_r0)
  subst hrr
  have h3 := R_eq r0 (by simp [r0]) 3
  have hG : G r0 = PowerSeries.map (Int.castRingHom ℚ) (R r0 3) := by
    ext n
    simp [G, R]
  have hz : R r0 3 * ((X ^ 2 - X + 1) ^ 2 * (X - 1) ^ 3) = X * (2 * X - 1) := by
    have hI3 : I ^ 3 * (1 - X) ^ 3 = 1 := by rw [← mul_pow, hI, one_pow]
    rw [h3]
    linear_combination (-(R r0 0 * (1 - X * (1 - X)) ^ 2)) * hI3 - R0_eq
  have := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hz
  rw [hG]
  simpa [map_ofNat] using this

end OMA.P_oeis_a110668_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a110668_c2.main := OMA.P_oeis_a110668_c2.main'
