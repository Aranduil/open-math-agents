import OMAStatements.S_mo_499443
import Mathlib

namespace OMA.S_mo_499443

theorem deg_le_iff {R : Type} [CommRing R] (r : R) (k : ℕ) : deg r ≤ k ↔ r ^ k = 0 := by
  unfold deg
  by_cases h : IsNilpotent r
  · rw [if_pos h]
    constructor
    · intro hk
      have : nilpotencyClass r ≤ k := by exact_mod_cast hk
      exact pow_eq_zero_of_le this (pow_nilpotencyClass h)
    · intro hk
      have : nilpotencyClass r ≤ k := Nat.sInf_le hk
      exact_mod_cast this
  · rw [if_neg h]
    constructor
    · intro hk
      exact absurd hk (by simp)
    · intro hk
      exact absurd ⟨k, hk⟩ h

theorem deg_eq_of {R : Type} [CommRing R] (a b : R) (h : ∀ k : ℕ, a ^ k = 0 ↔ b ^ k = 0) :
    deg a = deg b := by
  have key : ∀ a b : R, (∀ k : ℕ, a ^ k = 0 ↔ b ^ k = 0) → deg a ≤ deg b := by
    intro a b h
    induction hb : deg b using ENat.recTopCoe with
    | top => exact le_top
    | coe k =>
      rw [deg_le_iff, h]
      rw [← deg_le_iff, hb]
  exact le_antisymm (key a b h) (key b a fun k => (h k).symm)

theorem main_aux :
    ∀ (R : Type) [CommRing R],
      (∀ x y : R, de x y = 0 ↔ x = y) ∧ (∀ x y : R, de x y = de y x) ∧
        ∀ x y z : R, de x z ≤ de x y + de y z := by
  intro R _
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    unfold de
    rw [tsub_eq_zero_iff_le]
    have := deg_le_iff (x - y) 1
    simp only [Nat.cast_one, pow_one, sub_eq_zero] at this
    exact this
  · intro x y
    unfold de
    congr 1
    apply deg_eq_of
    intro k
    have : (x - y) = -(y - x) := by ring
    rw [this, neg_pow]
    simp
  · intro x y z
    unfold de
    have hxz : x - z = (x - y) + (y - z) := by ring
    rw [hxz]
    generalize x - y = a
    generalize y - z = b
    induction ha : deg a using ENat.recTopCoe with
    | top => simp
    | coe m =>
      induction hb : deg b using ENat.recTopCoe with
      | top => simp
      | coe n =>
        have hm := (deg_le_iff a m).1 (le_of_eq ha)
        have hn := (deg_le_iff b n).1 (le_of_eq hb)
        have : (a + b) ^ ((m - 1) + (n - 1) + 1) = 0 :=
          (Commute.all a b).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero hm hn (by omega)
        have h2 := (deg_le_iff (a + b) _).2 this
        rw [tsub_le_iff_right]
        calc deg (a + b) ≤ (((m - 1) + (n - 1) + 1 : ℕ) : ℕ∞) := h2
          _ = ((m : ℕ∞) - 1) + ((n : ℕ∞) - 1) + 1 := by
            rw [Nat.cast_add, Nat.cast_add, ENat.natCast_sub, ENat.natCast_sub]; simp

end OMA.S_mo_499443

theorem OMA.solution : type_of% @OMA.S_mo_499443.main := OMA.S_mo_499443.main_aux
