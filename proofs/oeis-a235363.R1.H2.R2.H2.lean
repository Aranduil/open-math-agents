import OMAReductions.R_oeis_a235363_R1_H2_R2
import Mathlib
open Units (mk0)

/-! Giuga's second lemma. For a prime `p ∣ m = 2 n + 1`, `1 + Σ k ^ (2 n) ≡ 1 + (m / p) Σ_{x ∈ (ZMod p)ˣ}
x ^ (2 n) (mod p)`; when `p - 1 ∣ 2 n` the unit power sum is `-1`, so `m ∣ 1 + Σ` forces
`p ∣ m / p - 1`. -/

namespace OMA.Helpers.A235363R2H2

open Finset

theorem sum_zmod_eq_units (p e : ℕ) [Fact p.Prime] (he : 0 < e) :
    ∑ x : ZMod p, x ^ e = ∑ x : (ZMod p)ˣ, ((x : ZMod p) ^ e) := by
  classical
  rw [← sum_erase_add _ _ (mem_univ (0 : ZMod p)), zero_pow he.ne', add_zero]
  refine sum_bij' (fun x hx => mk0 x (ne_of_mem_erase hx))
    (fun u _ => (u : ZMod p)) (by simp) (by simp) (by simp) (by simp) (by simp)

theorem range_sum (p e : ℕ) [Fact p.Prime] :
    ∑ j ∈ range p, ((j : ZMod p)) ^ e = ∑ x : ZMod p, x ^ e := by
  refine sum_nbij' (fun j => (j : ZMod p)) (fun x => x.val) (by simp)
    (fun x _ => mem_range.2 (ZMod.val_lt x))
    (fun a ha => ZMod.val_natCast_of_lt (mem_range.1 ha))
    (fun x _ => ZMod.natCast_zmod_val x) (fun _ _ => rfl)

theorem range_mul_sum (p e : ℕ) [Fact p.Prime] : ∀ q : ℕ,
    ∑ k ∈ range (p * q), ((k : ZMod p)) ^ e = q * ∑ j ∈ range p, ((j : ZMod p)) ^ e := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
    push_cast; ring

theorem S_cast (n p : ℕ) [Fact p.Prime] (hn : 1 ≤ n) (hp : p ∣ 2 * n + 1) :
    (((1 + ∑ k ∈ Icc 1 (2 * n), k ^ (2 * n) : ℕ)) : ZMod p) =
      1 + (((2 * n + 1) / p : ℕ) : ZMod p) * ∑ x : (ZMod p)ˣ, ((x : ZMod p) ^ (2 * n)) := by
  push_cast
  congr 1
  have h1 : ∑ k ∈ Icc 1 (2 * n), ((k : ZMod p)) ^ (2 * n) =
      ∑ k ∈ range (2 * n + 1), ((k : ZMod p)) ^ (2 * n) := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [Nat.cast_zero, zero_pow (by omega : 2 * n ≠ 0), zero_add]
    rfl
  obtain ⟨q, hq⟩ := hp
  rw [h1, hq, range_mul_sum, range_sum, sum_zmod_eq_units p _ (by omega),
    Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos]

end OMA.Helpers.A235363R2H2

open OMA.Helpers.A235363R2H2 in
theorem OMA.solution : OMA.R_oeis_a235363_R1_H2_R2.H2 := by
  intro n hn _ _ hc h hS
  push_neg at h
  obtain ⟨p, hp, hpm, hnd⟩ := h
  have := Fact.mk hp
  have hdvd := hpm.trans (Nat.dvd_of_mod_eq_zero hS)
  rw [← ZMod.natCast_eq_zero_iff, S_cast n p hn hpm, FiniteField.sum_pow_units, ZMod.card,
    if_pos (hc p hp hpm)] at hdvd
  have hq : 1 ≤ (2 * n + 1) / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpm) hp.pos
  apply hnd
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hq]
  push_cast
  linear_combination -hdvd

