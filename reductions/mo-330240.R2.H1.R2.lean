import OMAReductions.R_mo_330240_R2

/-!
Reduce `OMA.R_mo_330240_R2.H1` (the 7 even residue classes mod 64:
`{14, 26, 30, 42, 46, 58, 62}`) by extending the Lucas bitmask band method
from mod 128 (`W = 42`) to mod 256 (`W = 82`), mod 512 (`W = 117, 162`), and mod 1024 (`W = 202, 337`).

Unconditionally certified monic pivots (30 of 112 lifts of `H1` mod 1024 = 26.79%):
- mod 256 (`W = 82`): `r ∈ {14, 30, 142, 158}` (8 of 56 lifts mod 512)
- mod 512 (`W = 117`): `r ∈ {78, 334}` (2 of 56 lifts mod 512)
- mod 512 (`W = 162`): `r ∈ {46, 302}` (2 of 56 lifts mod 512)

The remaining problem splits cleanly into:
- mod 1024 (`W = 202`): `r ∈ {26, 282, 538, 794}` (i.e. all of `d % 256 = 26`)
- mod 1024 (`W = 337`): `r ∈ {62, 574}` (i.e. all of `d % 512 = 62`)
- `H1`: remaining lifts of `{26, 42, 58}` (mod 64) excluding `d % 256 = 26`
- `H2`: remaining lifts of `{14, 30, 46, 62}` (mod 64) excluding solved mod 256/512/1024 lifts
-/

namespace OMA.R_mo_330240_R2_H1_R2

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

private lemma and_small_pow2 (k a n : ℕ) (ha : a < 2^k) : a &&& n = a &&& (n % 2^k) := by
  have eq := Nat.and_mod_two_pow (a := a) (b := n) (n := k)
  have small : a &&& n < 2^k := lt_of_le_of_lt Nat.and_le_left ha
  simpa only [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt ha] using eq

private lemma band_pivot (k : ℕ) (W : ℕ) (hWpos : 0 < W) (hW : 3 * (W - 1) + 2 < 2^k)
    (d : ℕ) (s : List ℕ) (hs : ∀ j ∈ s, j < W)
    (cert : ∀ i : ℕ, i < W →
      (s.map (fun j => if i ≤ j ∧
        (3*(j-i)+2) &&& ((d % 2^k + j + (j-i) + 2) % 2^k) = 3*(j-i)+2
        then (1 : ZMod 2) else 0)).sum = if i = 0 then 1 else 0) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  let p := (s.map fun j : ℕ => A (d + j + 2)).sum
  have hp : p ∈ Submodule.span (ZMod 2) (Set.range A) := by
    change (s.map _).sum ∈ _
    apply list_sum_mem
    intro q hq
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
    exact Submodule.subset_span (Set.mem_range_self _)
  have band (i : ℕ) (hi : i < W) : p.coeff (d + i) = if i = 0 then 1 else 0 := by
    dsimp only [p]
    rw [coeff_list_sum_map]
    have hmap : s.map (fun j => (A (d + j + 2)).coeff (d + i)) =
        s.map (fun j => if i ≤ j ∧
          (3*(j-i)+2) &&& ((d % 2^k + j + (j-i) + 2) % 2^k) = 3*(j-i)+2
          then (1 : ZMod 2) else 0) := by
      apply List.map_congr_left
      intro j hj
      have hjW : j < W := hs j hj
      rw [row_coeff_bits]
      simp only [Nat.add_le_add_iff_left, Nat.add_sub_add_left]
      rw [and_small_pow2 k (3*(j-i)+2) _ (by omega)]
      have eq : (d + j + (j-i) + 2) % 2^k = (d % 2^k + j + (j-i) + 2) % 2^k := by
        rw [Nat.add_mod, Nat.add_mod, Nat.add_mod, Nat.mod_mod]
        simp [Nat.add_mod]
      rw [eq]
    rw [hmap]
    exact cert i hi
  have hd0 : p.coeff d = 1 := by simpa using band 0 hWpos
  have above (m : ℕ) (hm : d < m) : p.coeff m = 0 := by
    by_cases near : m - d < W
    · have h := band (m - d) near
      simpa only [show d + (m - d) = m by omega, if_neg (by omega : ¬ m - d = 0)] using h
    · dsimp only [p]
      rw [coeff_list_sum_map]
      apply List.sum_eq_zero
      intro a h
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
      have hjW : j < W := hs j hj
      apply coeff_eq_zero_of_natDegree_lt ((row_degree _).trans_lt ?_)
      omega
  have hdeg : p.natDegree = d :=
    le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr above)
      (le_natDegree_of_ne_zero (by rw [hd0]; decide))
  refine ⟨p, hp, ?_, hdeg⟩
  change p.coeff p.natDegree = 1
  rwa [hdeg]

private lemma cert_bool_to_zmod (M r : ℕ) (s : List ℕ) (i : ℕ)
    (h : ((s.foldl (fun acc j => if i ≤ j ∧ (3*(j-i)+2) &&& ((r + j + (j-i) + 2) % M) = 3*(j-i)+2 then !acc else acc) false) == (i == 0)) = true) :
    (s.map (fun j => if i ≤ j ∧ (3*(j-i)+2) &&& ((r + j + (j-i) + 2) % M) = 3*(j-i)+2
      then (1 : ZMod 2) else 0)).sum = if i = 0 then 1 else 0 := by
  have aux : ∀ (l : List ℕ) (acc : Bool),
      ((l.map (fun j => if i ≤ j ∧ (3*(j-i)+2) &&& ((r + j + (j-i) + 2) % M) = 3*(j-i)+2
        then (1 : ZMod 2) else 0)).sum + (if acc then 1 else 0)) =
      (if l.foldl (fun a j => if i ≤ j ∧ (3*(j-i)+2) &&& ((r + j + (j-i) + 2) % M) = 3*(j-i)+2 then !a else a) acc then 1 else 0) := by
    intro l
    induction l with
    | nil => intro acc; simp only [List.map_nil, List.sum_nil, zero_add, List.foldl_nil]; cases acc <;> rfl
    | cons j js ih =>
      intro acc
      simp only [List.map_cons, List.sum_cons, List.foldl_cons]
      by_cases hc : i ≤ j ∧ (3*(j-i)+2) &&& ((r + j + (j-i) + 2) % M) = 3*(j-i)+2
      · simp only [if_pos hc]
        rw [show (1 : ZMod 2) + (List.map _ js).sum + (if acc then 1 else 0) =
            (List.map _ js).sum + ((1 : ZMod 2) + (if acc then 1 else 0)) by ring]
        rw [show (1 : ZMod 2) + (if acc then 1 else 0) = (if !acc then 1 else 0) by cases acc <;> decide]
        exact ih (!acc)
      · simp only [if_neg hc, zero_add]
        exact ih acc
  have h0 := aux s false
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h0
  rw [h0]
  have hbeq : s.foldl (fun acc j => if i ≤ j ∧ (3*(j-i)+2) &&& ((r + j + (j-i) + 2) % M) = 3*(j-i)+2 then !acc else acc) false = (i == 0) := by
    exact eq_of_beq h
  rw [hbeq]
  by_cases hi : i = 0 <;> simp [hi]

private lemma pivot_mod256_14 (d : ℕ) (hd : d % 256 = 14) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply band_pivot 8 82 (by decide) (by decide) d [2,3,6,7,10,13,14,15,18,24,25,29,31,32,36,41,43,45,47,59,63,73,81]
  · decide
  · intro i hi
    rw [show 2^8 = 256 by decide, hd]
    apply cert_bool_to_zmod
    have hb : (List.range 82).all (fun i =>
        (([2,3,6,7,10,13,14,15,18,24,25,29,31,32,36,41,43,45,47,59,63,73,81].foldl (fun acc j => if i ≤ j ∧ (3*(j-i)+2) &&& ((14 + j + (j-i) + 2) % 256) = 3*(j-i)+2 then !acc else acc) false) == (i == 0))) = true := by
      decide +kernel
    exact (List.all_eq_true.mp hb) i (List.mem_range.mpr hi)

private lemma pivot_mod256_30 (d : ℕ) (hd : d % 256 = 30) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply band_pivot 8 82 (by decide) (by decide) d [2,3,6,8,9,10,12,13,18,23,24,26,27,30,31,34,35,42,43,46,50,55,56,59,60,61,63,64,67,68,73,77,81]
  · decide
  · intro i hi
    rw [show 2^8 = 256 by decide, hd]
    apply cert_bool_to_zmod
    have hb : (List.range 82).all (fun i =>
        (([2,3,6,8,9,10,12,13,18,23,24,26,27,30,31,34,35,42,43,46,50,55,56,59,60,61,63,64,67,68,73,77,81].foldl (fun acc j => if i ≤ j ∧ (3*(j-i)+2) &&& ((30 + j + (j-i) + 2) % 256) = 3*(j-i)+2 then !acc else acc) false) == (i == 0))) = true := by
      decide +kernel
    exact (List.all_eq_true.mp hb) i (List.mem_range.mpr hi)

private lemma pivot_mod256_142 (d : ℕ) (hd : d % 256 = 142) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply band_pivot 8 82 (by decide) (by decide) d [2,3,6,9,10,11,13,14,15,18,24,27,32,36,43,45,47,59,63,73,81]
  · decide
  · intro i hi
    rw [show 2^8 = 256 by decide, hd]
    apply cert_bool_to_zmod
    have hb : (List.range 82).all (fun i =>
        (([2,3,6,9,10,11,13,14,15,18,24,27,32,36,43,45,47,59,63,73,81].foldl (fun acc j => if i ≤ j ∧ (3*(j-i)+2) &&& ((142 + j + (j-i) + 2) % 256) = 3*(j-i)+2 then !acc else acc) false) == (i == 0))) = true := by
      decide +kernel
    exact (List.all_eq_true.mp hb) i (List.mem_range.mpr hi)

private lemma pivot_mod256_158 (d : ℕ) (hd : d % 256 = 158) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply band_pivot 8 82 (by decide) (by decide) d [2,3,6,7,9,11,12,14,15,26,28,30,34,35,41,42,43,46,50,55,56,59,60,61,63,64,67,68,73,77,81]
  · decide
  · intro i hi
    rw [show 2^8 = 256 by decide, hd]
    apply cert_bool_to_zmod
    have hb : (List.range 82).all (fun i =>
        (([2,3,6,7,9,11,12,14,15,26,28,30,34,35,41,42,43,46,50,55,56,59,60,61,63,64,67,68,73,77,81].foldl (fun acc j => if i ≤ j ∧ (3*(j-i)+2) &&& ((158 + j + (j-i) + 2) % 256) = 3*(j-i)+2 then !acc else acc) false) == (i == 0))) = true := by
      decide +kernel
    exact (List.all_eq_true.mp hb) i (List.mem_range.mpr hi)

private lemma pivot_mod512_46 (d : ℕ) (hd : d % 512 = 46) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply band_pivot 9 162 (by decide) (by decide) d [2,3,8,11,12,14,19,22,23,25,28,29,34,35,39,47,48,52,55,56,58,61,62,67,68,69,73,75,76,77,83,87,88,89,90,94,99,104,105,115,121,128,131,132,141,144,147,148,157,161]
  · decide
  · intro i hi
    rw [show 2^9 = 512 by decide, hd]
    apply cert_bool_to_zmod
    have hb : (List.range 162).all (fun i =>
        (([2,3,8,11,12,14,19,22,23,25,28,29,34,35,39,47,48,52,55,56,58,61,62,67,68,69,73,75,76,77,83,87,88,89,90,94,99,104,105,115,121,128,131,132,141,144,147,148,157,161].foldl (fun acc j => if i ≤ j ∧ (3*(j-i)+2) &&& ((46 + j + (j-i) + 2) % 512) = 3*(j-i)+2 then !acc else acc) false) == (i == 0))) = true := by
      decide +kernel
    exact (List.all_eq_true.mp hb) i (List.mem_range.mpr hi)

private lemma pivot_mod512_78 (d : ℕ) (hd : d % 512 = 78) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply band_pivot 9 117 (by decide) (by decide) d [3,10,11,12,15,18,27,31,34,36,39,41,47,57,60,63,66,67,71,73,75,76,79,99,100,115,116]
  · decide
  · intro i hi
    rw [show 2^9 = 512 by decide, hd]
    apply cert_bool_to_zmod
    have hb : (List.range 117).all (fun i =>
        (([3,10,11,12,15,18,27,31,34,36,39,41,47,57,60,63,66,67,71,73,75,76,79,99,100,115,116].foldl (fun acc j => if i ≤ j ∧ (3*(j-i)+2) &&& ((78 + j + (j-i) + 2) % 512) = 3*(j-i)+2 then !acc else acc) false) == (i == 0))) = true := by
      decide +kernel
    exact (List.all_eq_true.mp hb) i (List.mem_range.mpr hi)

private lemma pivot_mod512_302 (d : ℕ) (hd : d % 512 = 302) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply band_pivot 9 162 (by decide) (by decide) d [7,8,9,10,12,13,15,18,19,22,24,25,27,28,29,41,43,44,45,48,51,52,55,56,58,61,62,64,69,73,75,76,83,87,88,89,90,94,99,104,105,115,121,128,131,132,141,144,147,148,157,161]
  · decide
  · intro i hi
    rw [show 2^9 = 512 by decide, hd]
    apply cert_bool_to_zmod
    have hb : (List.range 162).all (fun i =>
        (([7,8,9,10,12,13,15,18,19,22,24,25,27,28,29,41,43,44,45,48,51,52,55,56,58,61,62,64,69,73,75,76,83,87,88,89,90,94,99,104,105,115,121,128,131,132,141,144,147,148,157,161].foldl (fun acc j => if i ≤ j ∧ (3*(j-i)+2) &&& ((302 + j + (j-i) + 2) % 512) = 3*(j-i)+2 then !acc else acc) false) == (i == 0))) = true := by
      decide +kernel
    exact (List.all_eq_true.mp hb) i (List.mem_range.mpr hi)

private lemma pivot_mod512_334 (d : ℕ) (hd : d % 512 = 334) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply band_pivot 9 117 (by decide) (by decide) d [7,9,10,11,12,18,27,31,34,35,39,41,47,57,60,63,66,67,71,73,75,76,79,99,100,115,116]
  · decide
  · intro i hi
    rw [show 2^9 = 512 by decide, hd]
    apply cert_bool_to_zmod
    have hb : (List.range 117).all (fun i =>
        (([7,9,10,11,12,18,27,31,34,35,39,41,47,57,60,63,66,67,71,73,75,76,79,99,100,115,116].foldl (fun acc j => if i ≤ j ∧ (3*(j-i)+2) &&& ((334 + j + (j-i) + 2) % 512) = 3*(j-i)+2 then !acc else acc) false) == (i == 0))) = true := by
      decide +kernel
    exact (List.all_eq_true.mp hb) i (List.mem_range.mpr hi)

private lemma pivot_mod1024_26 (d : ℕ) (hd : d % 1024 = 26) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply band_pivot 10 202 (by decide) (by decide) d [2,3,7,10,11,14,16,18,22,23,24,27,28,29,32,33,35,38,43,45,47,48,52,54,59,60,61,63,72,81,85,92,93,96,97,99,103,109,120,125,129,132,148,153,157,161,164,168,173,181,184,189,193,197,201]
  · decide
  · intro i hi
    rw [show 2^10 = 1024 by decide, hd]
    apply cert_bool_to_zmod
    have hb : (List.range 202).all (fun i =>
        (([2,3,7,10,11,14,16,18,22,23,24,27,28,29,32,33,35,38,43,45,47,48,52,54,59,60,61,63,72,81,85,92,93,96,97,99,103,109,120,125,129,132,148,153,157,161,164,168,173,181,184,189,193,197,201].foldl (fun acc j => if i ≤ j ∧ (3*(j-i)+2) &&& ((26 + j + (j-i) + 2) % 1024) = 3*(j-i)+2 then !acc else acc) false) == (i == 0))) = true := by
      decide +kernel
    exact (List.all_eq_true.mp hb) i (List.mem_range.mpr hi)

private lemma pivot_mod1024_282 (d : ℕ) (hd : d % 1024 = 282) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply band_pivot 10 202 (by decide) (by decide) d [3,7,10,11,14,15,17,18,19,22,24,27,28,31,33,35,38,43,45,47,48,54,59,60,63,65,71,81,84,88,89,92,93,96,97,99,120,125,129,132,148,153,157,161,164,168,173,181,184,189,193,197,201]
  · decide
  · intro i hi
    rw [show 2^10 = 1024 by decide, hd]
    apply cert_bool_to_zmod
    have hb : (List.range 202).all (fun i =>
        (([3,7,10,11,14,15,17,18,19,22,24,27,28,31,33,35,38,43,45,47,48,54,59,60,63,65,71,81,84,88,89,92,93,96,97,99,120,125,129,132,148,153,157,161,164,168,173,181,184,189,193,197,201].foldl (fun acc j => if i ≤ j ∧ (3*(j-i)+2) &&& ((282 + j + (j-i) + 2) % 1024) = 3*(j-i)+2 then !acc else acc) false) == (i == 0))) = true := by
      decide +kernel
    exact (List.all_eq_true.mp hb) i (List.mem_range.mpr hi)

private lemma pivot_mod1024_538 (d : ℕ) (hd : d % 1024 = 538) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply band_pivot 10 202 (by decide) (by decide) d [2,3,7,10,11,13,14,16,17,18,22,23,27,28,32,35,38,43,45,47,48,52,54,59,60,61,63,72,81,85,92,93,96,97,99,103,109,120,125,129,132,148,153,157,161,164,168,173,181,184,189,193,197,201]
  · decide
  · intro i hi
    rw [show 2^10 = 1024 by decide, hd]
    apply cert_bool_to_zmod
    have hb : (List.range 202).all (fun i =>
        (([2,3,7,10,11,13,14,16,17,18,22,23,27,28,32,35,38,43,45,47,48,52,54,59,60,61,63,72,81,85,92,93,96,97,99,103,109,120,125,129,132,148,153,157,161,164,168,173,181,184,189,193,197,201].foldl (fun acc j => if i ≤ j ∧ (3*(j-i)+2) &&& ((538 + j + (j-i) + 2) % 1024) = 3*(j-i)+2 then !acc else acc) false) == (i == 0))) = true := by
      decide +kernel
    exact (List.all_eq_true.mp hb) i (List.mem_range.mpr hi)

private lemma pivot_mod1024_794 (d : ℕ) (hd : d % 1024 = 794) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply band_pivot 10 202 (by decide) (by decide) d [3,7,10,11,13,14,15,18,19,22,27,28,29,31,35,38,43,45,47,48,54,59,60,63,65,71,81,84,88,89,92,93,96,97,99,120,125,129,132,148,153,157,161,164,168,173,181,184,189,193,197,201]
  · decide
  · intro i hi
    rw [show 2^10 = 1024 by decide, hd]
    apply cert_bool_to_zmod
    have hb : (List.range 202).all (fun i =>
        (([3,7,10,11,13,14,15,18,19,22,27,28,29,31,35,38,43,45,47,48,54,59,60,63,65,71,81,84,88,89,92,93,96,97,99,120,125,129,132,148,153,157,161,164,168,173,181,184,189,193,197,201].foldl (fun acc j => if i ≤ j ∧ (3*(j-i)+2) &&& ((794 + j + (j-i) + 2) % 1024) = 3*(j-i)+2 then !acc else acc) false) == (i == 0))) = true := by
      decide +kernel
    exact (List.all_eq_true.mp hb) i (List.mem_range.mpr hi)

private lemma pivot_mod1024_62 (d : ℕ) (hd : d % 1024 = 62) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply band_pivot 10 337 (by decide) (by decide) d [2,3,6,10,11,14,23,24,25,26,28,30,39,45,46,47,48,50,52,58,59,61,62,63,71,76,78,82,88,93,95,96,98,103,104,108,112,114,117,123,124,125,127,131,132,140,141,147,148,153,155,157,159,161,163,164,167,169,171,176,178,179,188,194,199,200,201,203,204,207,211,217,219,223,227,231,235,236,237,242,243,245,249,258,263,264,265,269,271,274,279,281,283,284,285,287,289,291,292,300,301,304,305,329,332,336]
  · decide
  · intro i hi
    rw [show 2^10 = 1024 by decide, hd]
    apply cert_bool_to_zmod
    have hb : (List.range 337).all (fun i =>
        (([2,3,6,10,11,14,23,24,25,26,28,30,39,45,46,47,48,50,52,58,59,61,62,63,71,76,78,82,88,93,95,96,98,103,104,108,112,114,117,123,124,125,127,131,132,140,141,147,148,153,155,157,159,161,163,164,167,169,171,176,178,179,188,194,199,200,201,203,204,207,211,217,219,223,227,231,235,236,237,242,243,245,249,258,263,264,265,269,271,274,279,281,283,284,285,287,289,291,292,300,301,304,305,329,332,336].foldl (fun acc j => if i ≤ j ∧ (3*(j-i)+2) &&& ((62 + j + (j-i) + 2) % 1024) = 3*(j-i)+2 then !acc else acc) false) == (i == 0))) = true := by
      decide +kernel
    exact (List.all_eq_true.mp hb) i (List.mem_range.mpr hi)

private lemma pivot_mod1024_574 (d : ℕ) (hd : d % 1024 = 574) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply band_pivot 10 337 (by decide) (by decide) d [2,6,8,9,10,11,14,19,23,24,25,26,27,29,30,31,35,41,43,46,47,51,52,53,57,58,59,61,62,63,66,72,73,75,78,79,82,83,88,89,91,93,96,98,99,104,107,109,112,115,121,123,124,125,127,130,131,132,135,136,143,144,146,147,148,151,156,167,169,171,172,173,177,178,179,188,194,199,200,201,203,204,207,211,217,219,223,227,231,235,236,237,242,243,245,249,258,263,264,265,269,271,274,279,281,283,284,285,287,289,291,292,300,301,304,305,329,332,336]
  · decide
  · intro i hi
    rw [show 2^10 = 1024 by decide, hd]
    apply cert_bool_to_zmod
    have hb : (List.range 337).all (fun i =>
        (([2,6,8,9,10,11,14,19,23,24,25,26,27,29,30,31,35,41,43,46,47,51,52,53,57,58,59,61,62,63,66,72,73,75,78,79,82,83,88,89,91,93,96,98,99,104,107,109,112,115,121,123,124,125,127,130,131,132,135,136,143,144,146,147,148,151,156,167,169,171,172,173,177,178,179,188,194,199,200,201,203,204,207,211,217,219,223,227,231,235,236,237,242,243,245,249,258,263,264,265,269,271,274,279,281,283,284,285,287,289,291,292,300,301,304,305,329,332,336].foldl (fun acc j => if i ≤ j ∧ (3*(j-i)+2) &&& ((574 + j + (j-i) + 2) % 1024) = 3*(j-i)+2 then !acc else acc) false) == (i == 0))) = true := by
      decide +kernel
    exact (List.all_eq_true.mp hb) i (List.mem_range.mpr hi)

def H1 : Prop := ∀ d : ℕ, d % 64 ∈ ({26, 42, 58} : Finset ℕ) →
  d % 256 ≠ 26 →
  ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d

def H2 : Prop := ∀ d : ℕ, d % 64 ∈ ({14, 30, 46, 62} : Finset ℕ) →
  d % 256 ∉ ({14, 30, 142, 158} : Finset ℕ) →
  d % 512 ∉ ({46, 78, 302, 334} : Finset ℕ) →
  d % 1024 ∉ ({62, 574} : Finset ℕ) →
  ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d

theorem main : H1 → H2 → OMA.R_mo_330240_R2.H1 := by
  intro h1 h2 d hd
  by_cases h14 : d % 64 ∈ ({14, 30, 46, 62} : Finset ℕ)
  · by_cases h256 : d % 256 ∈ ({14, 30, 142, 158} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h256
      rcases h256 with h | h | h | h
      · exact pivot_mod256_14 d h
      · exact pivot_mod256_30 d h
      · exact pivot_mod256_142 d h
      · exact pivot_mod256_158 d h
    · by_cases h512 : d % 512 ∈ ({46, 78, 302, 334} : Finset ℕ)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h512
        rcases h512 with h | h | h | h
        · exact pivot_mod512_46 d h
        · exact pivot_mod512_78 d h
        · exact pivot_mod512_302 d h
        · exact pivot_mod512_334 d h
      · by_cases h1024 : d % 1024 ∈ ({62, 574} : Finset ℕ)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1024
          rcases h1024 with h | h
          · exact pivot_mod1024_62 d h
          · exact pivot_mod1024_574 d h
        · exact h2 d h14 h256 h512 h1024
  · by_cases h26 : d % 256 = 26
    · have hcases : d % 1024 = 26 ∨ d % 1024 = 282 ∨ d % 1024 = 538 ∨ d % 1024 = 794 := by omega
      rcases hcases with h | h | h | h
      · exact pivot_mod1024_26 d h
      · exact pivot_mod1024_282 d h
      · exact pivot_mod1024_538 d h
      · exact pivot_mod1024_794 d h
    · exact h1 d (by simp only [Finset.mem_insert, Finset.mem_singleton] at hd h14 ⊢; tauto) h26

end OMA.R_mo_330240_R2_H1_R2
