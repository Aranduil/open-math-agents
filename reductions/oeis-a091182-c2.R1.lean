import OMAStatements.S_oeis_a091182_c2
import Mathlib

/-!
# Reduction oeis-a091182-c2.R1

Split at `n = 3420`. `H1` is the statement for `3120 < n ≤ 3420` and is proved below as `H1_holds`
from an explicit table of `y` (with `x = n - y`), the primality of `xy ± 1` being checked by trial
division in the kernel (all numbers are below `2458624`). `H2` is the open statement for `n > 3420`.
-/

namespace OMA.R_oeis_a091182_c2_R1

open OMA.S_oeis_a091182_c2

/-- The statement for `3120 < n ≤ 3420`. -/
def H1 : Prop := ∀ n : ℕ, 3120 < n → n ≤ 3420 →
    ∃ x y : ℕ, 0 < y ∧ y ≤ x ∧ n = x + y ∧ primePair 1 x y

/-- The statement for `n > 3420`. -/
def H2 : Prop := ∀ n : ℕ, 3420 < n →
    ∃ x y : ℕ, 0 < y ∧ y ≤ x ∧ n = x + y ∧ primePair 1 x y

/-- A bounded trial-division certificate gives primality. -/
theorem pt {x : ℕ} (h : (decide (x < 2458624) && decide (2 ≤ x) && (List.range 1568).all fun d => decide (d ≤ 1) || decide (x < d * d) || decide (x % d ≠ 0)) = true) : Nat.Prime x := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true] at h
  obtain ⟨⟨hx, h2⟩, h⟩ := h
  by_contra hp
  have hm2 : 2 ≤ x.minFac := (Nat.minFac_prime (by omega)).two_le
  have hsq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hp
  have hlt : x.minFac < 1568 := by nlinarith
  rcases h x.minFac hlt with (e | e) | e
  · omega
  · nlinarith
  · exact e (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd x))

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 1000000 in
/-- Witnesses for chunk 0. -/
theorem table0 : ∀ r : ℕ, r < 50 → ∃ y : ℕ, (0 < y ∧ y ≤ (3121 + (50 * 0 + r) - y) ∧ y ≤ 3121 + (50 * 0 + r) ∧ (decide (((3121 + (50 * 0 + r) - y) * y - 1) < 2458624) && decide (2 ≤ ((3121 + (50 * 0 + r) - y) * y - 1)) && (List.range 1568).all fun d => decide (d ≤ 1) || decide (((3121 + (50 * 0 + r) - y) * y - 1) < d * d) || decide (((3121 + (50 * 0 + r) - y) * y - 1) % d ≠ 0)) = true ∧
      (decide (((3121 + (50 * 0 + r) - y) * y + 1) < 2458624) && decide (2 ≤ ((3121 + (50 * 0 + r) - y) * y + 1)) && (List.range 1568).all fun d => decide (d ≤ 1) || decide (((3121 + (50 * 0 + r) - y) * y + 1) < d * d) || decide (((3121 + (50 * 0 + r) - y) * y + 1) % d ≠ 0)) = true) := by
  intro r hr
  exact ⟨_, (by decide +kernel : ∀ r : ℕ, r < 50 → (fun (y : ℕ) => (0 < y ∧ y ≤ (3121 + (50 * 0 + r) - y) ∧ y ≤ 3121 + (50 * 0 + r) ∧ (decide (((3121 + (50 * 0 + r) - y) * y - 1) < 2458624) && decide (2 ≤ ((3121 + (50 * 0 + r) - y) * y - 1)) && (List.range 1568).all fun d => decide (d ≤ 1) || decide (((3121 + (50 * 0 + r) - y) * y - 1) < d * d) || decide (((3121 + (50 * 0 + r) - y) * y - 1) % d ≠ 0)) = true ∧
      (decide (((3121 + (50 * 0 + r) - y) * y + 1) < 2458624) && decide (2 ≤ ((3121 + (50 * 0 + r) - y) * y + 1)) && (List.range 1568).all fun d => decide (d ≤ 1) || decide (((3121 + (50 * 0 + r) - y) * y + 1) < d * d) || decide (((3121 + (50 * 0 + r) - y) * y + 1) % d ≠ 0)) = true))
      ([1,38,30,66,65,42,7,168,21,130,9,84,15,96,405,16,2,30,4,140,12,10,3,18,195,30,3,70,3,390,9,2,12,36,35,24,3,6,6,190,11,474,7,56,60,66,17,60,1,180].getD r 0)) r hr⟩

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 1000000 in
/-- Witnesses for chunk 1. -/
theorem table1 : ∀ r : ℕ, r < 50 → ∃ y : ℕ, (0 < y ∧ y ≤ (3121 + (50 * 1 + r) - y) ∧ y ≤ 3121 + (50 * 1 + r) ∧ (decide (((3121 + (50 * 1 + r) - y) * y - 1) < 2458624) && decide (2 ≤ ((3121 + (50 * 1 + r) - y) * y - 1)) && (List.range 1568).all fun d => decide (d ≤ 1) || decide (((3121 + (50 * 1 + r) - y) * y - 1) < d * d) || decide (((3121 + (50 * 1 + r) - y) * y - 1) % d ≠ 0)) = true ∧
      (decide (((3121 + (50 * 1 + r) - y) * y + 1) < 2458624) && decide (2 ≤ ((3121 + (50 * 1 + r) - y) * y + 1)) && (List.range 1568).all fun d => decide (d ≤ 1) || decide (((3121 + (50 * 1 + r) - y) * y + 1) < d * d) || decide (((3121 + (50 * 1 + r) - y) * y + 1) % d ≠ 0)) = true) := by
  intro r hr
  exact ⟨_, (by decide +kernel : ∀ r : ℕ, r < 50 → (fun (y : ℕ) => (0 < y ∧ y ≤ (3121 + (50 * 1 + r) - y) ∧ y ≤ 3121 + (50 * 1 + r) ∧ (decide (((3121 + (50 * 1 + r) - y) * y - 1) < 2458624) && decide (2 ≤ ((3121 + (50 * 1 + r) - y) * y - 1)) && (List.range 1568).all fun d => decide (d ≤ 1) || decide (((3121 + (50 * 1 + r) - y) * y - 1) < d * d) || decide (((3121 + (50 * 1 + r) - y) * y - 1) % d ≠ 0)) = true ∧
      (decide (((3121 + (50 * 1 + r) - y) * y + 1) < 2458624) && decide (2 ≤ ((3121 + (50 * 1 + r) - y) * y + 1)) && (List.range 1568).all fun d => decide (d ≤ 1) || decide (((3121 + (50 * 1 + r) - y) * y + 1) < d * d) || decide (((3121 + (50 * 1 + r) - y) * y + 1) % d ≠ 0)) = true))
      ([39,154,35,18,30,14,57,12,11,420,9,2,81,34,30,6,10,38,9,330,20,102,22,24,15,6,18,108,58,20,51,78,6,18,175,12,39,6,21,1260,19,14,3,18,65,12,12,98,63,220].getD r 0)) r hr⟩

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 1000000 in
/-- Witnesses for chunk 2. -/
theorem table2 : ∀ r : ℕ, r < 50 → ∃ y : ℕ, (0 < y ∧ y ≤ (3121 + (50 * 2 + r) - y) ∧ y ≤ 3121 + (50 * 2 + r) ∧ (decide (((3121 + (50 * 2 + r) - y) * y - 1) < 2458624) && decide (2 ≤ ((3121 + (50 * 2 + r) - y) * y - 1)) && (List.range 1568).all fun d => decide (d ≤ 1) || decide (((3121 + (50 * 2 + r) - y) * y - 1) < d * d) || decide (((3121 + (50 * 2 + r) - y) * y - 1) % d ≠ 0)) = true ∧
      (decide (((3121 + (50 * 2 + r) - y) * y + 1) < 2458624) && decide (2 ≤ ((3121 + (50 * 2 + r) - y) * y + 1)) && (List.range 1568).all fun d => decide (d ≤ 1) || decide (((3121 + (50 * 2 + r) - y) * y + 1) < d * d) || decide (((3121 + (50 * 2 + r) - y) * y + 1) % d ≠ 0)) = true) := by
  intro r hr
  exact ⟨_, (by decide +kernel : ∀ r : ℕ, r < 50 → (fun (y : ℕ) => (0 < y ∧ y ≤ (3121 + (50 * 2 + r) - y) ∧ y ≤ 3121 + (50 * 2 + r) ∧ (decide (((3121 + (50 * 2 + r) - y) * y - 1) < 2458624) && decide (2 ≤ ((3121 + (50 * 2 + r) - y) * y - 1)) && (List.range 1568).all fun d => decide (d ≤ 1) || decide (((3121 + (50 * 2 + r) - y) * y - 1) < d * d) || decide (((3121 + (50 * 2 + r) - y) * y - 1) % d ≠ 0)) = true ∧
      (decide (((3121 + (50 * 2 + r) - y) * y + 1) < 2458624) && decide (2 ≤ ((3121 + (50 * 2 + r) - y) * y + 1)) && (List.range 1568).all fun d => decide (d ≤ 1) || decide (((3121 + (50 * 2 + r) - y) * y + 1) < d * d) || decide (((3121 + (50 * 2 + r) - y) * y + 1) % d ≠ 0)) = true))
      ([29,240,15,84,315,12,2,42,3,600,21,22,5,84,210,6,48,12,8,600,7,42,3,6,125,120,10,32,60,910,5,72,1,38,420,4,23,48,1,530,24,18,6,714,55,20,15,22,11,300].getD r 0)) r hr⟩

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 1000000 in
/-- Witnesses for chunk 3. -/
theorem table3 : ∀ r : ℕ, r < 50 → ∃ y : ℕ, (0 < y ∧ y ≤ (3121 + (50 * 3 + r) - y) ∧ y ≤ 3121 + (50 * 3 + r) ∧ (decide (((3121 + (50 * 3 + r) - y) * y - 1) < 2458624) && decide (2 ≤ ((3121 + (50 * 3 + r) - y) * y - 1)) && (List.range 1568).all fun d => decide (d ≤ 1) || decide (((3121 + (50 * 3 + r) - y) * y - 1) < d * d) || decide (((3121 + (50 * 3 + r) - y) * y - 1) % d ≠ 0)) = true ∧
      (decide (((3121 + (50 * 3 + r) - y) * y + 1) < 2458624) && decide (2 ≤ ((3121 + (50 * 3 + r) - y) * y + 1)) && (List.range 1568).all fun d => decide (d ≤ 1) || decide (((3121 + (50 * 3 + r) - y) * y + 1) < d * d) || decide (((3121 + (50 * 3 + r) - y) * y + 1) % d ≠ 0)) = true) := by
  intro r hr
  exact ⟨_, (by decide +kernel : ∀ r : ℕ, r < 50 → (fun (y : ℕ) => (0 < y ∧ y ≤ (3121 + (50 * 3 + r) - y) ∧ y ≤ 3121 + (50 * 3 + r) ∧ (decide (((3121 + (50 * 3 + r) - y) * y - 1) < 2458624) && decide (2 ≤ ((3121 + (50 * 3 + r) - y) * y - 1)) && (List.range 1568).all fun d => decide (d ≤ 1) || decide (((3121 + (50 * 3 + r) - y) * y - 1) < d * d) || decide (((3121 + (50 * 3 + r) - y) * y - 1) % d ≠ 0)) = true ∧
      (decide (((3121 + (50 * 3 + r) - y) * y + 1) < 2458624) && decide (2 ≤ ((3121 + (50 * 3 + r) - y) * y + 1)) && (List.range 1568).all fun d => decide (d ≤ 1) || decide (((3121 + (50 * 3 + r) - y) * y + 1) < d * d) || decide (((3121 + (50 * 3 + r) - y) * y + 1) % d ≠ 0)) = true))
      ([10,8,15,84,20,30,55,2,105,30,12,12,28,18,30,22,2,336,3,80,60,30,12,90,15,20,18,6,20,270,1,54,90,10,20,42,10,18,15,460,24,42,3,44,180,22,15,30,18,240].getD r 0)) r hr⟩

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 1000000 in
/-- Witnesses for chunk 4. -/
theorem table4 : ∀ r : ℕ, r < 50 → ∃ y : ℕ, (0 < y ∧ y ≤ (3121 + (50 * 4 + r) - y) ∧ y ≤ 3121 + (50 * 4 + r) ∧ (decide (((3121 + (50 * 4 + r) - y) * y - 1) < 2458624) && decide (2 ≤ ((3121 + (50 * 4 + r) - y) * y - 1)) && (List.range 1568).all fun d => decide (d ≤ 1) || decide (((3121 + (50 * 4 + r) - y) * y - 1) < d * d) || decide (((3121 + (50 * 4 + r) - y) * y - 1) % d ≠ 0)) = true ∧
      (decide (((3121 + (50 * 4 + r) - y) * y + 1) < 2458624) && decide (2 ≤ ((3121 + (50 * 4 + r) - y) * y + 1)) && (List.range 1568).all fun d => decide (d ≤ 1) || decide (((3121 + (50 * 4 + r) - y) * y + 1) < d * d) || decide (((3121 + (50 * 4 + r) - y) * y + 1) % d ≠ 0)) = true) := by
  intro r hr
  exact ⟨_, (by decide +kernel : ∀ r : ℕ, r < 50 → (fun (y : ℕ) => (0 < y ∧ y ≤ (3121 + (50 * 4 + r) - y) ∧ y ≤ 3121 + (50 * 4 + r) ∧ (decide (((3121 + (50 * 4 + r) - y) * y - 1) < 2458624) && decide (2 ≤ ((3121 + (50 * 4 + r) - y) * y - 1)) && (List.range 1568).all fun d => decide (d ≤ 1) || decide (((3121 + (50 * 4 + r) - y) * y - 1) < d * d) || decide (((3121 + (50 * 4 + r) - y) * y - 1) % d ≠ 0)) = true ∧
      (decide (((3121 + (50 * 4 + r) - y) * y + 1) < 2458624) && decide (2 ≤ ((3121 + (50 * 4 + r) - y) * y + 1)) && (List.range 1568).all fun d => decide (d ≤ 1) || decide (((3121 + (50 * 4 + r) - y) * y + 1) < d * d) || decide (((3121 + (50 * 4 + r) - y) * y + 1) % d ≠ 0)) = true))
      ([6,18,57,120,10,44,30,10,9,330,1,2,6,16,5,36,99,6,3,270,69,24,6,36,210,16,2,252,3,50,21,54,2,30,55,12,15,12,3,840,1,62,21,6,120,24,3,8,51,10].getD r 0)) r hr⟩

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 1000000 in
/-- Witnesses for chunk 5. -/
theorem table5 : ∀ r : ℕ, r < 50 → ∃ y : ℕ, (0 < y ∧ y ≤ (3121 + (50 * 5 + r) - y) ∧ y ≤ 3121 + (50 * 5 + r) ∧ (decide (((3121 + (50 * 5 + r) - y) * y - 1) < 2458624) && decide (2 ≤ ((3121 + (50 * 5 + r) - y) * y - 1)) && (List.range 1568).all fun d => decide (d ≤ 1) || decide (((3121 + (50 * 5 + r) - y) * y - 1) < d * d) || decide (((3121 + (50 * 5 + r) - y) * y - 1) % d ≠ 0)) = true ∧
      (decide (((3121 + (50 * 5 + r) - y) * y + 1) < 2458624) && decide (2 ≤ ((3121 + (50 * 5 + r) - y) * y + 1)) && (List.range 1568).all fun d => decide (d ≤ 1) || decide (((3121 + (50 * 5 + r) - y) * y + 1) < d * d) || decide (((3121 + (50 * 5 + r) - y) * y + 1) % d ≠ 0)) = true) := by
  intro r hr
  exact ⟨_, (by decide +kernel : ∀ r : ℕ, r < 50 → (fun (y : ℕ) => (0 < y ∧ y ≤ (3121 + (50 * 5 + r) - y) ∧ y ≤ 3121 + (50 * 5 + r) ∧ (decide (((3121 + (50 * 5 + r) - y) * y - 1) < 2458624) && decide (2 ≤ ((3121 + (50 * 5 + r) - y) * y - 1)) && (List.range 1568).all fun d => decide (d ≤ 1) || decide (((3121 + (50 * 5 + r) - y) * y - 1) < d * d) || decide (((3121 + (50 * 5 + r) - y) * y - 1) % d ≠ 0)) = true ∧
      (decide (((3121 + (50 * 5 + r) - y) * y + 1) < 2458624) && decide (2 ≤ ((3121 + (50 * 5 + r) - y) * y + 1)) && (List.range 1568).all fun d => decide (d ≤ 1) || decide (((3121 + (50 * 5 + r) - y) * y + 1) < d * d) || decide (((3121 + (50 * 5 + r) - y) * y + 1) % d ≠ 0)) = true))
      ([5,162,1,44,60,24,8,6,15,140,12,28,2,54,10,56,90,18,23,30,1,2,33,66,110,42,9,2,6,40,5,30,22,84,615,30,53,192,45,90,27,60,6,36,75,2,177,118,6,90].getD r 0)) r hr⟩

theorem H1_holds : H1 := by
  intro n hn hN
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = 3121 + i := ⟨n - 3121, by omega⟩
  have hi : i < 300 := by omega
  obtain ⟨y, hy, hyx, hyn, h1, h2⟩ : ∃ y : ℕ, (0 < y ∧ y ≤ (3121 + i - y) ∧ y ≤ 3121 + i ∧ (decide (((3121 + i - y) * y - 1) < 2458624) && decide (2 ≤ ((3121 + i - y) * y - 1)) && (List.range 1568).all fun d => decide (d ≤ 1) || decide (((3121 + i - y) * y - 1) < d * d) || decide (((3121 + i - y) * y - 1) % d ≠ 0)) = true ∧
      (decide (((3121 + i - y) * y + 1) < 2458624) && decide (2 ≤ ((3121 + i - y) * y + 1)) && (List.range 1568).all fun d => decide (d ≤ 1) || decide (((3121 + i - y) * y + 1) < d * d) || decide (((3121 + i - y) * y + 1) % d ≠ 0)) = true) := by
    have hq : i / 50 < 6 := by omega
    have hr : i % 50 < 50 := Nat.mod_lt _ (by omega)
    have he : i = 50 * (i / 50) + i % 50 := (Nat.div_add_mod i 50).symm
    generalize i / 50 = q at hq he
    generalize i % 50 = r at hr he
    subst he
    interval_cases q
    · exact table0 r hr
    · exact table1 r hr
    · exact table2 r hr
    · exact table3 r hr
    · exact table4 r hr
    · exact table5 r hr
  exact ⟨(3121 + i - y), y, hy, hyx, by omega, (⟨pt h1, pt h2⟩ : _ ∧ _)⟩
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a091182_c2.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 3420
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a091182_c2_R1
