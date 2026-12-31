import OMAStatements.S_mo_451789
import Mathlib

namespace OMA.P451789

open OMA.S_mo_451789

theorem partA (R : Type) [Ring R] (x y : R) (m : ℕ) :
    (ad x)^[m] y = ∑ i ∈ Finset.range (m + 1),
      (-1) ^ i * (m.choose i : R) * x ^ (m - i) * y * x ^ i := by
  set L : Module.End ℤ R := LinearMap.mulLeft ℤ x
  set Rt : Module.End ℤ R := LinearMap.mulRight ℤ x
  have hc : Commute (-Rt) L := ((LinearMap.commute_mulLeft_right (R := ℤ) x x).symm).neg_left
  have had : (ad x) = ⇑(-Rt + L) := by
    funext z; simp [ad, L, Rt]; abel
  have hL : ∀ k (z : R), (L ^ k) z = x ^ k * z := by
    intro k z; rw [Module.End.coe_pow]
    induction k generalizing z with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih]; simp [L, pow_succ', mul_assoc]
  have hR : ∀ k (z : R), ((-Rt) ^ k) z = (-1) ^ k * z * x ^ k := by
    intro k z; rw [Module.End.coe_pow]
    induction k generalizing z with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [Rt, pow_succ, mul_assoc]
  rw [had, ← Module.End.coe_pow, hc.add_pow, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Module.End.mul_apply, Module.End.mul_apply, hR, hL]
  rw [show ((m.choose i : ℕ) : Module.End ℤ R) y = (m.choose i : R) * y by
    rw [Module.End.natCast_apply, nsmul_eq_mul]]
  rw [← mul_assoc (x ^ (m - i)), ← (Nat.cast_commute (m.choose i) (x ^ (m - i))).eq]
  simp only [mul_assoc]

theorem partB (R : Type) [Ring R] (p : ℕ) [hp : Fact p.Prime] [CharP R p] (x y : R) :
    (ad x)^[p] y = ad (x ^ p) y := by
  rw [partA, Finset.sum_eq_add 0 p (Nat.Prime.ne_zero hp.out).symm]
  · simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, Nat.sub_zero,
      Nat.choose_self, Nat.sub_self, neg_one_pow_char R p, ad]
    noncomm_ring
  · intro c hc h
    have h1 : p ∣ p.choose c := hp.out.dvd_choose_self (by omega)
      (by have := Finset.mem_range.1 hc; omega)
    rw [(CharP.cast_eq_zero_iff R p _).2 h1]
    simp
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

theorem partC (R : Type) [Ring R] (p : ℕ) [hp : Fact p.Prime] [CharP R p] (x : R) :
    ∀ k : ℕ, ∀ y : R, (ad x)^[p ^ k] y = ad (x ^ (p ^ k)) y := by
  intro k
  induction k with
  | zero => intro y; simp
  | succ k ih =>
    intro y
    have e : (ad x)^[p ^ k] = ad (x ^ (p ^ k)) := funext ih
    rw [pow_succ, Function.iterate_mul, e, partB, ← pow_mul]

end OMA.P451789

open OMA.S_mo_451789 in
theorem OMA.solution : type_of% @OMA.S_mo_451789.main := by
  exact ⟨OMA.P451789.partA, OMA.P451789.partB, fun R _ p _ _ x y k => OMA.P451789.partC R p x k y⟩
