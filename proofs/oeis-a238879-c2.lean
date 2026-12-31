import OMAStatements.S_oeis_a238879_c2
import Mathlib

namespace OMA.OEISA238879C2

open OMA.S_oeis_a238879_c2 Finset

theorem L (p q : ℕ) (h : q < p) : T p q = 0 := by
  rw [T, if_neg (by omega), if_pos h]

theorem R (p q : ℕ) (h : p ≤ q + 2) : T p (q + 2) = (if 2 ≤ p then T (p - 2) (q + 2) else 0) +
    q % 2 * (if 1 ≤ p then T (p - 1) (q + 1) else 0) + T p q := by
  rw [T]
  simp [show ¬ q + 2 < p by omega]

theorem Z (p q : ℕ) (h : (p + q) % 2 = 1) : T p q = 0 := by
  have e1 : 2 ≤ p → T (p - 2) q = 0 := fun _ => Z _ _ (by omega)
  have e2 : 1 ≤ p → 1 ≤ q → T (p - 1) (q - 1) = 0 := fun _ _ => Z _ _ (by omega)
  have e3 : 2 ≤ q → T p (q - 2) = 0 := fun _ => Z _ _ (by omega)
  rw [T]
  split_ifs <;> (try simp (disch := omega) [e1, e2, e3]) <;> omega
termination_by p + q

theorem C (q j : ℕ) (h : j ≤ q + 1) : ∑ p ∈ range (j + 2), T p q +
    q % 2 * ∑ p ∈ range (j + 1), T p (q + 1) = T (j + 1) (q + 2) + T j (q + 2) := by
  induction j with
  | zero =>
    simp [sum_range_succ, R 1 q (by omega), R 0 q (by omega)]
    ring
  | succ j ih =>
    have := ih (by omega)
    rw [R (j + 2) q (by omega)]
    simp [sum_range_succ] at this ⊢
    linarith

theorem B : ∀ i m : ℕ, i ≤ m + 1 →
    T (2 * i) (2 * m) + (m + i).choose (m + 1) = (m + i).choose i ∧
    T (2 * i + 1) (2 * m + 1) = (i + m + 1) * T (2 * i) (2 * m)
  | 0, 0, _ => by simp [T]
  | 0, m + 1, _ => by
    have a := B 0 m (by omega)
    simp at a
    have b : T 0 (2 * m + 2) = 1 := by simp [R 0 (2 * m), a.1]
    have c : T 1 (2 * m + 3) = m + 2 := by
      rw [show 2 * m + 3 = 2 * m + 1 + 2 by ring, R 1 (2 * m + 1) (by omega)]
      simp [b, a.1, a.2]
      omega
    simp [mul_add, b, c]
  | i + 1, 0, _ => by
    obtain rfl : i = 0 := by omega
    simp (disch := omega) [L]
  | i + 1, m + 1, _ => by
    rcases (show i ≤ m + 1 by omega).eq_or_lt with rfl | hi
    · simp (disch := omega) [L]
    · have a := B i (m + 1) (by omega)
      have b := B (i + 1) m (by omega)
      have r1 : T (2 * i + 2) (2 * m + 2) = T (2 * i) (2 * m + 2) + T (2 * i + 2) (2 * m) := by
        rw [R (2 * i + 2) (2 * m) (by omega)]
        simp
      have r2 : T (2 * i + 3) (2 * m + 3) = T (2 * i + 1) (2 * m + 3) + T (2 * i + 2) (2 * m + 2) +
          T (2 * i + 3) (2 * m + 1) := by
        rw [show 2 * m + 3 = 2 * m + 1 + 2 by ring, R (2 * i + 3) (2 * m + 1) (by omega)]
        simp
      have p1 := Nat.choose_succ_succ' (m + i + 1) (m + 1)
      have p2 := Nat.choose_succ_succ' (m + i + 1) i
      ring_nf at a b r1 r2 p1 p2 ⊢
      refine ⟨by omega, ?_⟩
      rw [r2, a.2, b.2, r1]
      ring
termination_by i m => i + m

theorem M : (∀ n : ℕ, a (2 * n) = catalan (n + 1)) ∧
    ∀ n : ℕ, a (2 * n + 1) = A002054 (n + 1) := by
  have row : ∀ q, a q + q % 2 * a (q + 1) = T (q + 2) (q + 2) := fun q => by
    simpa (disch := omega) [a, sum_range_succ, L, Z] using C q (q + 1) le_rfl
  have d : ∀ n, a (2 * n) = T (2 * (n + 1)) (2 * (n + 1)) := fun n => by
    simpa [mul_add] using row (2 * n)
  have c : ∀ n, (n + 2) * catalan (n + 1) = (2 * n + 2).choose (n + 1) := fun n =>
    succ_mul_catalan_eq_centralBinom (n + 1)
  have e : ∀ n, a (2 * n) = catalan (n + 1) := fun n => by
    have b := congrArg ((n + 2) * ·) (B (n + 1) (n + 1) (by omega)).1
    have s := Nat.choose_succ_right_eq (2 * n + 2) (n + 1)
    rw [show 2 * n + 2 - (n + 1) = n + 1 by omega] at s
    have t := c n
    rw [d]
    refine Nat.eq_of_mul_eq_mul_left (show 0 < n + 2 by omega) ?_
    ring_nf at b s t ⊢
    linarith
  refine ⟨e, fun n => ?_⟩
  have h : a (2 * n + 1) + a (2 * (n + 1)) = T (2 * (n + 1) + 1) (2 * (n + 1) + 1) := by
    simpa [mul_add, Nat.add_mod] using row (2 * n + 1)
  rw [(B (n + 1) (n + 1) (by omega)).2, ← d, e n] at h
  have r : a (2 * (n + 1)) = T (2 * (n + 1)) (2 * (n + 2)) := by
    simpa (disch := omega) [a, sum_range_succ, L, Z, mul_add] using
      C (2 * n + 2) (2 * n + 2) (by omega)
  have v := (B (n + 1) (n + 2) (by omega)).1
  rw [← r, show n + 2 + (n + 1) = 2 * n + 3 by ring] at v
  have k : (n + 1 + (n + 1) + 1) * catalan (n + 1) = (2 * n + 3).choose (n + 1) := by
    refine Nat.eq_of_mul_eq_mul_left (show 0 < n + 2 by omega) ?_
    have m := Nat.choose_mul_succ_eq (2 * n + 2) (n + 1)
    rw [show 2 * n + 2 + 1 - (n + 1) = n + 2 by omega, ← c] at m
    linarith
  show _ = (2 * n + 3).choose n
  rw [← Nat.choose_symm_of_eq_add (show 2 * n + 3 = n + 2 + 1 + n by ring)]
  omega

end OMA.OEISA238879C2

theorem OMA.solution : type_of% @OMA.S_oeis_a238879_c2.main := by
  exact OMA.OEISA238879C2.M
