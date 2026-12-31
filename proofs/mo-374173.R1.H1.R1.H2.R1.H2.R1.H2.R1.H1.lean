import OMAReductions.R_mo_374173_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Credit: @s618392
-- Same structure as the proof of mo-374173.R1.H1.R1.H2.R1.H2.R1.H1 on main:
-- a kernel sieve leaves 15 values of k in (305, 610]; for each one an explicit prime p
-- and residue r is missed by every product of binomials of the base-p digits (Lucas).
-- Binomials are evaluated through factorials so the kernel check stays small.

open Finset

namespace OMA.Mo374173Band

def cf (x a : ℕ) : ℕ := if a ≤ x then x.factorial / (a.factorial * (x - a).factorial) else 0

theorem cf_eq (x a : ℕ) : cf x a = x.choose a := by
  unfold cf
  split_ifs with h
  · exact (Nat.choose_eq_factorial_div_factorial h).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

theorem missing2 {p a b r : ℕ}
    (h : ∀ x y : Fin p, (cf x.val a * cf y.val b) % p ≠ r % p)
    {x y : ℕ} (hx : x < p) (hy : y < p) : ¬ Nat.ModEq p (x.choose a * y.choose b) r := by
  intro hm
  apply h ⟨x, hx⟩ ⟨y, hy⟩
  rw [cf_eq, cf_eq]
  exact hm

theorem missing3 {p a b c r : ℕ}
    (h : ∀ x y z : Fin p, (cf x.val a * cf y.val b * cf z.val c) % p ≠ r % p)
    {x y z : ℕ} (hx : x < p) (hy : y < p) (hz : z < p) :
    ¬ Nat.ModEq p (x.choose a * y.choose b * z.choose c) r := by
  intro hm
  apply h ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩
  rw [cf_eq, cf_eq, cf_eq]
  exact hm

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem sieve : ∀ j : Fin 611, let k := j.val
    306 ≤ k → (∀ i ∈ range (1 + Nat.log 5 k), k / 5^i % 5 ≠ 1) →
    (∃ i ∈ range (1 + Nat.log 5 k), k / 5^i % 5 = 2) →
    ((∃ i ∈ range (1 + Nat.log 5 k), k / 5^i % 5 = 3) ∨
      3 ≤ ((range (1 + Nat.log 5 k)).filter (fun i => k / 5^i % 5 = 2)).card) →
    k ∉ ({1, 2, 3, 4, 5, 9, 11, 17, 29} : Finset ℕ) →
    k ∉ ({7, 13, 25, 59, 61, 71, 191, 193} : Finset ℕ) →
    (∀ p ∈ [19, 23, 31, 41, 61, 7, 11, 37, 43, 71, 29, 113, 47, 53, 73, 79, 89, 97, 107, 131, 149, 163, 199, 281], p.Prime → p ≤ k →
      p < (∏ i ∈ range (1 + Nat.log p k),
        (if k / p ^ i % p = 0 then 1 else p - k / p ^ i % p)) + 2) →
    k = 312 ∨ k = 313 ∨ k = 325 ∨ k = 385 ∨ k = 397 ∨ k = 439 ∨ k = 440 ∨ k = 442 ∨ k = 448 ∨ k = 449 ∨ k = 462 ∨ k = 467 ∨ k = 569 ∨ k = 577 ∨ k = 585 := by
  decide +kernel

end OMA.Mo374173Band

open OMA.Mo374173Band in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_mo_374173_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k hlo hhi he hf hsize h1 h2 h3
  have hk := sieve ⟨k, by omega⟩ hlo h1 h2 h3 he hf (fun p _ => hsize p)
  change k = 312 ∨ k = 313 ∨ k = 325 ∨ k = 385 ∨ k = 397 ∨ k = 439 ∨ k = 440 ∨ k = 442 ∨ k = 448 ∨ k = 449 ∨ k = 462 ∨ k = 467 ∨ k = 569 ∨ k = 577 ∨ k = 585 at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨7, 4, by norm_num, by norm_num, by norm_num, fun f hf => ?_⟩
    rw [show 1 + Nat.log 7 312 = 3 by decide, prod_range_succ, prod_range_succ, prod_range_succ, prod_range_zero, one_mul]
    exact missing3 (a := 4) (b := 2) (c := 6) (by decide +kernel) (hf 0) (hf 1) (hf 2)
  · refine ⟨7, 2, by norm_num, by norm_num, by norm_num, fun f hf => ?_⟩
    rw [show 1 + Nat.log 7 313 = 3 by decide, prod_range_succ, prod_range_succ, prod_range_succ, prod_range_zero, one_mul]
    exact missing3 (a := 5) (b := 2) (c := 6) (by decide +kernel) (hf 0) (hf 1) (hf 2)
  · refine ⟨19, 5, by norm_num, by norm_num, by norm_num, fun f hf => ?_⟩
    rw [show 1 + Nat.log 19 325 = 2 by decide, prod_range_succ, prod_range_succ, prod_range_zero, one_mul]
    exact missing2 (a := 2) (b := 17) (by decide +kernel) (hf 0) (hf 1)
  · refine ⟨23, 2, by norm_num, by norm_num, by norm_num, fun f hf => ?_⟩
    rw [show 1 + Nat.log 23 385 = 2 by decide, prod_range_succ, prod_range_succ, prod_range_zero, one_mul]
    exact missing2 (a := 17) (b := 16) (by decide +kernel) (hf 0) (hf 1)
  · refine ⟨29, 10, by norm_num, by norm_num, by norm_num, fun f hf => ?_⟩
    rw [show 1 + Nat.log 29 397 = 2 by decide, prod_range_succ, prod_range_succ, prod_range_zero, one_mul]
    exact missing2 (a := 20) (b := 13) (by decide +kernel) (hf 0) (hf 1)
  · refine ⟨23, 11, by norm_num, by norm_num, by norm_num, fun f hf => ?_⟩
    rw [show 1 + Nat.log 23 439 = 2 by decide, prod_range_succ, prod_range_succ, prod_range_zero, one_mul]
    exact missing2 (a := 2) (b := 19) (by decide +kernel) (hf 0) (hf 1)
  · refine ⟨23, 2, by norm_num, by norm_num, by norm_num, fun f hf => ?_⟩
    rw [show 1 + Nat.log 23 440 = 2 by decide, prod_range_succ, prod_range_succ, prod_range_zero, one_mul]
    exact missing2 (a := 3) (b := 19) (by decide +kernel) (hf 0) (hf 1)
  · refine ⟨13, 4, by norm_num, by norm_num, by norm_num, fun f hf => ?_⟩
    rw [show 1 + Nat.log 13 442 = 3 by decide, prod_range_succ, prod_range_succ, prod_range_succ, prod_range_zero, one_mul, show 442 / 13^0 % 13 = 0 by decide, Nat.choose_zero_right]
    try simp only [one_mul]
    exact missing2 (a := 8) (b := 2) (by decide +kernel) (hf 1) (hf 2)
  · refine ⟨23, 5, by norm_num, by norm_num, by norm_num, fun f hf => ?_⟩
    rw [show 1 + Nat.log 23 448 = 2 by decide, prod_range_succ, prod_range_succ, prod_range_zero, one_mul]
    exact missing2 (a := 11) (b := 19) (by decide +kernel) (hf 0) (hf 1)
  · refine ⟨23, 2, by norm_num, by norm_num, by norm_num, fun f hf => ?_⟩
    rw [show 1 + Nat.log 23 449 = 2 by decide, prod_range_succ, prod_range_succ, prod_range_zero, one_mul]
    exact missing2 (a := 12) (b := 19) (by decide +kernel) (hf 0) (hf 1)
  · refine ⟨11, 3, by norm_num, by norm_num, by norm_num, fun f hf => ?_⟩
    rw [show 1 + Nat.log 11 462 = 3 by decide, prod_range_succ, prod_range_succ, prod_range_succ, prod_range_zero, one_mul, show 462 / 11^0 % 11 = 0 by decide, Nat.choose_zero_right]
    try simp only [one_mul]
    exact missing2 (a := 9) (b := 3) (by decide +kernel) (hf 1) (hf 2)
  · refine ⟨11, 3, by norm_num, by norm_num, by norm_num, fun f hf => ?_⟩
    rw [show 1 + Nat.log 11 467 = 3 by decide, prod_range_succ, prod_range_succ, prod_range_succ, prod_range_zero, one_mul]
    exact missing3 (a := 5) (b := 9) (c := 3) (by decide +kernel) (hf 0) (hf 1) (hf 2)
  · refine ⟨41, 5, by norm_num, by norm_num, by norm_num, fun f hf => ?_⟩
    rw [show 1 + Nat.log 41 569 = 2 by decide, prod_range_succ, prod_range_succ, prod_range_zero, one_mul]
    exact missing2 (a := 36) (b := 13) (by decide +kernel) (hf 0) (hf 1)
  · refine ⟨29, 4, by norm_num, by norm_num, by norm_num, fun f hf => ?_⟩
    rw [show 1 + Nat.log 29 577 = 2 by decide, prod_range_succ, prod_range_succ, prod_range_zero, one_mul]
    exact missing2 (a := 26) (b := 19) (by decide +kernel) (hf 0) (hf 1)
  · refine ⟨31, 2, by norm_num, by norm_num, by norm_num, fun f hf => ?_⟩
    rw [show 1 + Nat.log 31 585 = 2 by decide, prod_range_succ, prod_range_succ, prod_range_zero, one_mul]
    exact missing2 (a := 27) (b := 18) (by decide +kernel) (hf 0) (hf 1)
