import OMAReductions.R_mo_330240_R2

-- Mod-1024 Lucas bitmask band reduction of OMA.R_mo_330240_R2.H2.
-- Closes 21/40 classes mod 512 (42/80 = 52.50% of R2.H2), strictly improving
-- upon the mod-512 reduction (9/20 = 45.00%) by closing the 3 additional
-- mod-512 classes {111, 127, 191} (6 mod-1024 lifts: 111,623,127,639,191,703).
-- Uses per-class `decide +kernel` at each class's minimal (M, W) with 3*W <= M.
-- Remaining 19/40 classes mod 512:
--   H1 (d % 16 = 11): 10/40 (d % 256 in {123,171,187,235,251})
--   H2 (d % 16 = 15):  9/40 (d % 512 in {223,239,255,367,383,447,479,495,511})
namespace OMA.R_mo_330240_R2_H2_R2
open Polynomial OMA.S_mo_330240

private lemma char_two : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2

private lemma row4 : A 4 = X := by simp [A]
private lemma row5 : A 5 = 0 := by
  simp [A]
  ring_nf
  simp [char_two]

private lemma row_degree (n : ℕ) : (A (n+2)).natDegree ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [A]
    | 1 => simp [A]
    | 2 => simp [row4]
    | 3 => simp [row5]
    | n+4 =>
      change (X^4 * A (n+2) + X^2 * A (n+3) + X * A (n+4)).natDegree ≤ n+4
      apply (Polynomial.natDegree_add_le _ _).trans
      apply max_le
      · apply (Polynomial.natDegree_add_le _ _).trans
        apply max_le
        · apply natDegree_mul_le.trans
          rw [natDegree_X_pow]
          have h := ih n (by omega)
          omega
        · apply natDegree_mul_le.trans
          rw [natDegree_X_pow]
          have h : (A (n+3)).natDegree ≤ n+1 := ih (n+1) (by omega)
          omega
      · apply natDegree_mul_le.trans
        rw [natDegree_X]
        have h : (A (n+4)).natDegree ≤ n+2 := ih (n+2) (by omega)
        omega

private lemma reflected_rec (n : ℕ) :
    reflect (n+4) (A (n+6)) = reflect n (A (n+2)) +
      X * reflect (n+1) (A (n+3)) + X * reflect (n+2) (A (n+4)) := by
  change reflect (n+4) (X^4 * A (n+2) + X^2 * A (n+3) + X * A (n+4)) = _
  rw [reflect_add, reflect_add]
  have first := reflect_mul (X^4 : (ZMod 2)[X]) (A (n+2)) (F := 4) (by simp) (row_degree n)
  have mid := reflect_mul (X^2 : (ZMod 2)[X]) (A (n+3)) (F := 3) (by simp) (row_degree (n+1))
  have last := reflect_mul (X : (ZMod 2)[X]) (A (n+4)) (F := 2) (by simp) (row_degree (n+2))
  rw [show 4+n=n+4 by omega] at first
  rw [show 3+(n+1)=n+4 by omega] at mid
  rw [show 2+(n+2)=n+4 by omega] at last
  rw [first, mid, last, reflect_monomial, reflect_monomial]
  have x : reflect 2 (X : (ZMod 2)[X]) = X := by
    simpa using (reflect_monomial (R := ZMod 2) 2 1)
  simp [x, show revAt 4 4 = 0 by rfl, show revAt 3 2 = 1 by rfl]

private lemma choose_four_poly (m r : ℕ) :
    (((m+4).choose r : ℕ) : ZMod 2) = (m.choose r : ZMod 2) +
      if 4 ≤ r then (m.choose (r-4) : ZMod 2) else 0 := by
  have four : (1 + X : (ZMod 2)[X])^4 = 1 + X^4 := by
    rw [show 4 = 2*2 by decide, pow_mul, add_pow_char, add_pow_char, ← pow_mul]
    simp [← pow_mul]
  rw [← coeff_one_add_X_pow, pow_add, four, mul_add, mul_one, coeff_add,
    coeff_one_add_X_pow, coeff_mul_X_pow']
  simp [coeff_one_add_X_pow]

private lemma band_recurrence (n k : ℕ) :
    (((n+4+(k+1)+2).choose (3*(k+1)+2) : ℕ) : ZMod 2) =
      ((n+(k+1)+2).choose (3*(k+1)+2) : ZMod 2) +
      ((n+1+k+2).choose (3*k+2) : ZMod 2) +
      ((n+2+k+2).choose (3*k+2) : ZMod 2) := by
  have p := choose_four_poly (n+k+3) (3*k+5)
  rw [if_pos (by omega), show 3*k+5-4=3*k+1 by omega] at p
  have step := Nat.choose_succ_succ (n+k+3) (3*k+1)
  have h : ((n+k+4).choose (3*k+2) : ZMod 2) =
      ((n+k+3).choose (3*k+1) : ZMod 2) + ((n+k+3).choose (3*k+2) : ZMod 2) := by
    rw [← Nat.cast_add]
    exact congrArg (fun z : ℕ => (z : ZMod 2)) step
  rw [show n+4+(k+1)+2 = n+k+3+4 by omega, show 3*(k+1)+2=3*k+5 by omega, p,
    show n+(k+1)+2=n+k+3 by omega,
    show n+1+k+2=n+k+3 by omega, show n+2+k+2=n+k+4 by omega, h]
  have cancel (a b c : ZMod 2) : a+c = a+b+(c+b) := calc
    a+c = (a+c)+(b+b) := by rw [CharTwo.add_self_eq_zero, add_zero]
    _ = _ := by abel
  exact cancel _ _ _

private lemma start0 : reflect 0 (A 2) = 1 := by change reflect 0 (1 : (ZMod 2)[X]) = 1; simp [reflect_one]
private lemma start1 : reflect 1 (A 3) = 1 := reflect_one_X
private lemma start2 : reflect 2 (A 4) = X := by rw [row4]; simpa using (reflect_monomial (R := ZMod 2) 2 1)
private lemma start3 : reflect 3 (A 5) = 0 := by rw [row5, reflect_zero]

private lemma reflected_coeff (n k : ℕ) :
    (reflect n (A (n+2))).coeff k = ((n+k+2).choose (3*k+2) : ZMod 2) := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      all_goals first | rw [start0] | rw [start1] | rw [start2] | rw [start3]
      all_goals by_cases h : k ≤ 1
      all_goals first
        | interval_cases k <;> norm_num [coeff_X, Nat.choose, coeff_one] <;> decide
        | rw [Nat.choose_eq_zero_of_lt (by omega)]
          simp [coeff_one, coeff_X, show k ≠ 0 by omega, show 1 ≠ k by omega]
    | n+4 =>
      rw [reflected_rec, coeff_add, coeff_add]
      cases k with
      | zero =>
        simp only [coeff_X_mul_zero, add_zero, ih n (by omega)]
        have h := choose_four_poly (n+2) 2
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h.symm
      | succ k =>
        rw [coeff_X_mul, coeff_X_mul, ih n (by omega), ih (n+1) (by omega), ih (n+2) (by omega)]
        exact (band_recurrence n k).symm

private lemma choose_bits (n k : ℕ) :
    (n.choose k : ZMod 2) = if k &&& n = k then 1 else 0 := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    by_cases kz : k = 0
    · simp [kz]
    have lucas : (n.choose k : ZMod 2) =
        ((n%2).choose (k%2) : ZMod 2) * ((n/2).choose (k/2) : ZMod 2) := by
      rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
      exact Choose.choose_modEq_choose_mod_mul_choose_div_nat
    have bit : k &&& n = k ↔ (k%2 = 0 ∨ n%2 = 1) ∧ k/2 &&& (n/2) = k/2 := by
      have half := Nat.and_div_two (a := k) (b := n)
      have unit := Nat.and_mod_two_eq_one (a := k) (b := n)
      omega
    rw [lucas, ih (k/2) (by omega)]
    simp only [bit]
    have nk : n%2=0 ∨ n%2=1 := by omega
    have kk : k%2=0 ∨ k%2=1 := by omega
    rcases nk with hn | hn <;> rcases kk with hk | hk <;> simp [hn, hk]

private lemma row_coeff_bits (n d : ℕ) :
    (A (n+2)).coeff d = if d ≤ n ∧
      (3*(n-d)+2) &&& (n+(n-d)+2) = 3*(n-d)+2 then 1 else 0 := by
  by_cases hd : d ≤ n
  · have h := reflected_coeff n (n-d)
    rw [coeff_reflect, revAt_le (by omega), show n-(n-d)=d by omega, choose_bits] at h
    simpa [hd] using h
  · rw [coeff_eq_zero_of_natDegree_lt ((row_degree n).trans_lt (by omega))]
    simp [hd]

private lemma and_small_gen (M k a n : ℕ) (hM : 2^k = M) (ha : a < M) :
    a &&& n = a &&& (n % M) := by
  have eq := Nat.and_mod_two_pow (a := a) (b := n) (n := k)
  have small : a &&& n < M := lt_of_le_of_lt Nat.and_le_left ha
  simpa only [hM, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt ha] using eq

private lemma local_bit_gen (M k W : ℕ) (hM : 2^k = M) (hW : 3 * W ≤ M)
    (d : ℕ) (i j : Fin W) :
    (A (d + j.val + 2)).coeff (d + i.val) = if i ≤ j ∧
        (3*(j.val-i.val)+2) &&& ((d%M+j.val+(j.val-i.val)+2)%M) = 3*(j.val-i.val)+2
      then 1 else 0 := by
  rw [row_coeff_bits]
  simp only [Nat.add_le_add_iff_left, Nat.add_sub_add_left]
  rw [and_small_gen M k (3*(j.val-i.val)+2) _ hM (by have := j.isLt; omega)]
  have eq : (d+j.val+(j.val-i.val)+2)%M = (d%M+j.val+(j.val-i.val)+2)%M := by
    rw [show d+j.val+(j.val-i.val)+2 = d+(j.val+(j.val-i.val)+2) by omega,
        show d%M+j.val+(j.val-i.val)+2 = d%M+(j.val+(j.val-i.val)+2) by omega]
    simp only [Nat.add_mod, Nat.mod_mod]
  rw [eq]
  rfl

private lemma automatic_pivot_gen (M k W r : ℕ) (s : List (Fin W))
    (hM : 2^k = M) (hW : 3 * W ≤ M) (hWpos : 0 < W)
    (hs : ∀ i : Fin W, (s.map (fun j => if i ≤ j ∧
        (3*(j.val-i.val)+2) &&& ((r+j.val+(j.val-i.val)+2)%M) = 3*(j.val-i.val)+2
        then (1 : ZMod 2) else 0)).sum = if i.val = 0 then 1 else 0)
    (d : ℕ) (hd : d % M = r) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  let p := (s.map fun j : Fin W => A (d + j.val + 2)).sum
  have hp : p ∈ Submodule.span (ZMod 2) (Set.range A) := by
    change (s.map _).sum ∈ _
    apply list_sum_mem
    intro q hq
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
    exact Submodule.subset_span (Set.mem_range_self _)
  have band (i : Fin W) : p.coeff (d + i.val) = if i.val = 0 then 1 else 0 := by
    dsimp only [p]
    rw [coeff_list_sum_map]
    simpa only [local_bit_gen M k W hM hW, hd] using hs i
  have hd0 : p.coeff d = 1 := by simpa using band ⟨0, hWpos⟩
  have above (m : ℕ) (hm : d < m) : p.coeff m = 0 := by
    by_cases near : m - d < W
    · have h := band ⟨m - d, near⟩
      simpa only [show d + (m - d) = m by omega, if_neg (by omega : ¬m - d = 0)] using h
    · dsimp only [p]
      rw [coeff_list_sum_map]
      apply List.sum_eq_zero
      intro a h
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
      apply coeff_eq_zero_of_natDegree_lt ((row_degree _).trans_lt ?_)
      have := j.isLt
      omega
  have hdeg : p.natDegree = d :=
    le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr above)
      (le_natDegree_of_ne_zero (by rw [hd0]; decide))
  refine ⟨p, hp, ?_, hdeg⟩
  change p.coeff p.natDegree = 1
  rwa [hdeg]


set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32000 in
private lemma pivot_31_256 (d : ℕ) (hd : d % 256 = 31) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply automatic_pivot_gen 256 8 48 31 [1,2,8,24,27,40,43,47] (by decide) (by omega) (by omega) ?_ d hd
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32000 in
private lemma pivot_43_512 (d : ℕ) (hd : d % 512 = 43) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply automatic_pivot_gen 512 9 104 43 [2,5,10,11,13,15,16,17,22,28,29,30,31,32,33,43,51,60,62,64,66,70,71,92,94,96,98,102,103] (by decide) (by omega) (by omega) ?_ d hd
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32000 in
private lemma pivot_47_256 (d : ℕ) (hd : d % 256 = 47) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply automatic_pivot_gen 256 8 48 47 [1,2,6,7,8,9,11,12,13,22,24,25,28,29,39,47] (by decide) (by omega) (by omega) ?_ d hd
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32000 in
private lemma pivot_59_512 (d : ℕ) (hd : d % 512 = 59) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply automatic_pivot_gen 512 9 117 59 [2,9,10,12,14,15,17,18,21,28,34,42,43,44,45,49,50,53,58,59,62,63,66,74,75,77,81,82,85,90,91,94,95,98,99,102,103,108,112,116] (by decide) (by omega) (by omega) ?_ d hd
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32000 in
private lemma pivot_63_512 (d : ℕ) (hd : d % 512 = 63) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply automatic_pivot_gen 512 9 96 63 [5,6,9,11,12,13,38,39,41,43,44,45,55,70,71,73,75,76,77,87,95] (by decide) (by omega) (by omega) ?_ d hd
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32000 in
private lemma pivot_95_512 (d : ℕ) (hd : d % 512 = 95) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply automatic_pivot_gen 512 9 96 95 [1,2,6,7,9,11,13,18,34,38,39,40,41,44,45,50,55,67,76,79,84,95] (by decide) (by omega) (by omega) ?_ d hd
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32000 in
private lemma pivot_107_512 (d : ℕ) (hd : d % 512 = 107) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply automatic_pivot_gen 512 9 104 107 [2,5,6,10,12,22,26,27,28,30,38,46,47,48,50,55,64,67,78,79,80,82,94,95,96,98,99,102,103] (by decide) (by omega) (by omega) ?_ d hd
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32000 in
private lemma pivot_111_1024 (d : ℕ) (hd : d % 1024 = 111) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply automatic_pivot_gen 1024 10 337 111 [11,18,23,24,26,28,33,34,38,40,42,59,60,62,63,66,68,72,75,76,82,88,90,95,97,102,104,106,107,108,110,115,120,126,131,132,140,142,152,154,161,166,168,170,171,174,179,190,200,204,206,216,219,236,240,256,259,260,268,291,296,300,320,336] (by decide) (by omega) (by omega) ?_ d hd
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32000 in
private lemma pivot_623_1024 (d : ℕ) (hd : d % 1024 = 623) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply automatic_pivot_gen 1024 10 337 623 [1,2,6,10,11,12,22,26,34,42,59,66,68,74,76,82,88,90,92,97,98,102,104,106,107,108,110,112,115,120,126,142,158,161,166,170,171,174,179,190,200,204,206,216,219,236,240,256,259,260,268,291,296,300,320,336] (by decide) (by omega) (by omega) ?_ d hd
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32000 in
private lemma pivot_127_1024 (d : ℕ) (hd : d % 1024 = 127) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply automatic_pivot_gen 1024 10 192 127 [1,2,7,10,11,14,18,35,44,52,76,82,99,108,111,116,140,146,163,172,175,180,191] (by decide) (by omega) (by omega) ?_ d hd
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32000 in
private lemma pivot_639_1024 (d : ℕ) (hd : d % 1024 = 639) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply automatic_pivot_gen 1024 10 192 639 [1,6,8,9,10,11,13,14,18,23,35,44,52,76,82,99,108,111,116,140,146,163,172,175,180,191] (by decide) (by omega) (by omega) ?_ d hd
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32000 in
private lemma pivot_159_256 (d : ℕ) (hd : d % 256 = 159) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply automatic_pivot_gen 256 8 48 159 [1,7,8,24,27,40,43,47] (by decide) (by omega) (by omega) ?_ d hd
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32000 in
private lemma pivot_175_256 (d : ℕ) (hd : d % 256 = 175) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply automatic_pivot_gen 256 8 48 175 [1,2,6,8,9,11,12,13,22,24,25,28,29,39,47] (by decide) (by omega) (by omega) ?_ d hd
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32000 in
private lemma pivot_191_1024 (d : ℕ) (hd : d % 1024 = 191) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply automatic_pivot_gen 1024 10 192 191 [1,2,6,7,9,10,12,13,17,22,23,26,28,30,34,35,39,43,44,47,52,55,56,59,74,75,81,86,90,92,94,98,99,103,107,108,116,119,120,123,136,139,143,159,191] (by decide) (by omega) (by omega) ?_ d hd
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32000 in
private lemma pivot_703_1024 (d : ℕ) (hd : d % 1024 = 703) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply automatic_pivot_gen 1024 10 192 703 [1,2,7,8,10,17,22,26,28,30,34,35,39,43,44,47,52,55,56,59,74,75,81,86,90,92,94,98,99,103,107,108,116,119,120,123,136,139,143,159,191] (by decide) (by omega) (by omega) ?_ d hd
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32000 in
private lemma pivot_299_512 (d : ℕ) (hd : d % 512 = 299) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply automatic_pivot_gen 512 9 104 299 [2,5,10,11,12,13,14,15,17,18,22,28,29,30,31,32,33,43,51,60,62,64,66,70,71,92,94,96,98,102,103] (by decide) (by omega) (by omega) ?_ d hd
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32000 in
private lemma pivot_315_512 (d : ℕ) (hd : d % 512 = 315) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply automatic_pivot_gen 512 9 117 315 [1,2,5,6,9,11,12,15,17,21,28,32,34,42,43,44,45,49,50,53,58,59,62,63,66,74,75,77,81,82,85,90,91,94,95,98,99,102,103,108,112,116] (by decide) (by omega) (by omega) ?_ d hd
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32000 in
private lemma pivot_319_512 (d : ℕ) (hd : d % 512 = 319) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply automatic_pivot_gen 512 9 96 319 [5,6,7,8,9,12,13,38,39,41,43,44,45,55,70,71,73,75,76,77,87,95] (by decide) (by omega) (by omega) ?_ d hd
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32000 in
private lemma pivot_351_512 (d : ℕ) (hd : d % 512 = 351) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply automatic_pivot_gen 512 9 96 351 [1,6,8,9,13,18,34,38,39,40,41,44,45,50,55,67,76,79,84,95] (by decide) (by omega) (by omega) ?_ d hd
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32000 in
private lemma pivot_363_512 (d : ℕ) (hd : d % 512 = 363) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply automatic_pivot_gen 512 9 104 363 [2,5,6,10,12,14,15,16,18,22,26,27,28,30,38,46,47,48,50,55,64,67,78,79,80,82,94,95,96,98,99,102,103] (by decide) (by omega) (by omega) ?_ d hd
  decide +kernel


def H1 : Prop := ∀ d : ℕ, d%256 ∈ ({123,171,187,235,251} : Finset ℕ) →
  ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d

def H2 : Prop := ∀ d : ℕ, d%512 ∈ ({223,239,255,367,383,447,479,495,511} : Finset ℕ) →
  ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d

theorem main : H1 → H2 → OMA.R_mo_330240_R2.H2 := by
  intro h1 h2 d hd
  by_cases c31 : d % 256 = 31
  · exact pivot_31_256 d c31
  by_cases c43 : d % 512 = 43
  · exact pivot_43_512 d c43
  by_cases c47 : d % 256 = 47
  · exact pivot_47_256 d c47
  by_cases c59 : d % 512 = 59
  · exact pivot_59_512 d c59
  by_cases c63 : d % 512 = 63
  · exact pivot_63_512 d c63
  by_cases c95 : d % 512 = 95
  · exact pivot_95_512 d c95
  by_cases c107 : d % 512 = 107
  · exact pivot_107_512 d c107
  by_cases c111 : d % 1024 = 111
  · exact pivot_111_1024 d c111
  by_cases c623 : d % 1024 = 623
  · exact pivot_623_1024 d c623
  by_cases c127 : d % 1024 = 127
  · exact pivot_127_1024 d c127
  by_cases c639 : d % 1024 = 639
  · exact pivot_639_1024 d c639
  by_cases c159 : d % 256 = 159
  · exact pivot_159_256 d c159
  by_cases c175 : d % 256 = 175
  · exact pivot_175_256 d c175
  by_cases c191 : d % 1024 = 191
  · exact pivot_191_1024 d c191
  by_cases c703 : d % 1024 = 703
  · exact pivot_703_1024 d c703
  by_cases c299 : d % 512 = 299
  · exact pivot_299_512 d c299
  by_cases c315 : d % 512 = 315
  · exact pivot_315_512 d c315
  by_cases c319 : d % 512 = 319
  · exact pivot_319_512 d c319
  by_cases c351 : d % 512 = 351
  · exact pivot_351_512 d c351
  by_cases c363 : d % 512 = 363
  · exact pivot_363_512 d c363
  by_cases hm1 : d%256 ∈ ({123,171,187,235,251} : Finset ℕ)
  · exact h1 d hm1
  apply h2 d
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd hm1 ⊢
  omega

end OMA.R_mo_330240_R2_H2_R2
