import OMAReductions.R_minc_integer_regular_minimum_permanent_R1

-- Credit: @PythonProgrammer77
-- Minc 24 at (8,5), (8,6), (9,5), (9,6), (9,7).
-- This file proves the sign formula for permanents by cancelling all
-- nonsurjections. It checks five explicit circulant competitors, including
-- their exact permanents, in the Lean kernel. For a hypothetical nonbinary
-- minimizer the proof uses H1 with ONE cardinality per case, on both axes.
-- H1 is the integer-cost consequence of the partial capacity inequality
-- (Mani and Mittal, 2612.02252, Proposition 3.1, and our earlier #399864).
-- H2 is a finite search on the surviving profiles. I give computer-assisted
-- arguments for H1 and H2 separately. Both are left as hypotheses in Lean.
-- H3 contains the remaining instances with the row budgets imposed.
-- The step R1.H2 is due to @PaulClark4AWC. A different R1.H2.R1 was
-- proposed in #382475, so this new reduction uses R2.

open scoped Classical
open Finset
open OMA.S_minc_integer_regular_minimum_permanent
namespace OMA.R_minc_integer_regular_minimum_permanent_R1_H2_R2

lemma bitEquiv_exists (n : ℕ) :
    Function.Bijective (fun (s : Fin (2^n)) (i : Fin n) => s.val.testBit i.val) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨?_, by simp⟩
  intro x y h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < n
  · exact congrFun h ⟨j,hj⟩
  · have hu : 2^n ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt (x.isLt.trans_le hu),
      Nat.testBit_eq_false_of_lt (y.isLt.trans_le hu)]

lemma sign_sum (n : ℕ) (f : Fin n → Fin n) :
    (∑ x : Fin n → Bool, ∏ i, ((if x i then (1:ℤ) else -1) *
                         (if x (f i) then (1:ℤ) else -1))) =
    if Function.Bijective f then (2:ℤ)^n else 0 := by
  classical
  split_ifs with hf
  · have h1 (x : Fin n → Bool) :
        (∏ i, ((if x i then (1:ℤ) else -1) * (if x (f i) then (1:ℤ) else -1))) = 1 := by
      let p := Equiv.ofBijective f hf
      rw [prod_mul_distrib, show (∏ i, if x (f i) then (1:ℤ) else -1) =
          ∏ i, if x i then (1:ℤ) else -1 from p.prod_comp (fun i => if x i then (1:ℤ) else -1)]
      rw [← prod_mul_distrib]
      apply prod_eq_one
      intro i _
      cases x i <;> decide
    simp_rw [h1]
    simp
  · have hs : ¬ Function.Surjective f := fun h => hf ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨h,rfl⟩)
    obtain ⟨j,hj⟩ := not_forall.mp hs
    have hne (i) : f i ≠ j := fun hi => hj ⟨i,hi⟩
    let g := fun (x : Fin n → Bool) (i : Fin n) => if i = j then !(x i) else x i
    have invol : Function.Involutive g := by
      intro x
      funext i
      by_cases h : i = j <;> simp [g, h]
    let L := fun (x : Fin n → Bool) (i : Fin n) =>
      ((if x i then (1:ℤ) else -1) * (if x (f i) then (1:ℤ) else -1))
    have hflip (x) : (∏ i, L (g x) i) = -(∏ i, L x i) := by
      rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase univ (L x) (mem_univ j)]
      have hp : (∏ i ∈ univ.erase j, L (g x) i) = (∏ i ∈ univ.erase j, L x i) := by
        apply prod_congr rfl
        intro i hi
        simp [L, g, (mem_erase.mp hi).1, hne]
      rw [hp, show L (g x) j = - L x j by
        simp [L, g, hne]; cases x j <;> cases x (f j) <;> decide, neg_mul]
    have hh : (∑ x, ∏ i, L (g x) i) = ∑ x, ∏ i, L x i :=
      Equiv.sum_comp (Equiv.ofBijective g invol.bijective) (fun x => ∏ i, L x i)
    simp_rw [hflip, sum_neg_distrib] at hh
    change (∑ x, ∏ i, L x i) = 0
    omega
lemma sign_formula {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    (2:ℤ)^n * (A.permanent : ℤ) =
      (List.ofFn fun s : Fin (2^n) =>
        (List.ofFn fun i : Fin n =>
          (List.ofFn fun j : Fin n =>
            ((if s.val.testBit i.val then (1:ℤ) else -1) *
            (if s.val.testBit j.val then (1:ℤ) else -1)) * (A i j : ℤ)).sum).prod).sum := by
  let W := fun (x : Fin n → Bool) (i j : Fin n) =>
    ((if x i then (1:ℤ) else -1) * (if x j then (1:ℤ) else -1))
  let L := fun (f : Fin n → Fin n) => ∏ i, (A i (f i) : ℤ)
  let C := fun (x : Fin n → Bool) => ∏ i, ∑ j, W x i j * (A i j : ℤ)
  simp only [List.sum_ofFn, List.prod_ofFn]
  rw [show (∑ s : Fin (2^n), C (fun i => s.val.testBit i.val)) = ∑ x, C x
    from Equiv.sum_comp (Equiv.ofBijective _ (bitEquiv_exists n)) C]
  have ex (x) : C x = ∑ f : Fin n → Fin n, (∏ i, W x i (f i)) * L f := by
    unfold C L
    rw [Fintype.prod_sum]
    simp_rw [prod_mul_distrib]
  simp_rw [ex]
  rw [sum_comm]
  have he (f : Fin n → Fin n) :
      (∑ x, (∏ i, W x i (f i)) * L f) =
        if Function.Bijective f then (2:ℤ)^n * L f else 0 := by
    rw [← sum_mul, show (∑ x, ∏ i, W x i (f i)) =
      if Function.Bijective f then (2:ℤ)^n else 0 from sign_sum n f]
    split <;> simp
  simp_rw [he]
  rw [OMA.R_minc_integer_regular_minimum_permanent_R1.permanent_eq_rows]
  push_cast
  rw [mul_sum]
  apply Fintype.sum_of_injective (fun p : Equiv.Perm (Fin n) => (p : Fin n → Fin n))
    (by intro p q h; exact Equiv.ext (congrFun h)) _ _
  · intro f hf
    rw [if_neg (fun h => hf ⟨Equiv.ofBijective f h,rfl⟩)]
  · intro p
    rw [if_pos p.bijective]

lemma checked_witness {n d v : ℕ} (a : Fin n → Fin n → ℕ)
    (hr : ∀ i, (List.ofFn (a i)).sum = d)
    (hc : ∀ j, (List.ofFn (fun i => a i j)).sum = d)
    (hb : ∀ i j, a i j = 0 ∨ a i j = 1)
    (hv : (List.ofFn fun s : Fin (2^n) =>
        (List.ofFn fun i : Fin n =>
          (List.ofFn fun j : Fin n =>
            ((if s.val.testBit i.val then (1:ℤ) else -1) *
            (if s.val.testBit j.val then (1:ℤ) else -1)) * (a i j : ℤ)).sum).prod).sum =
        (2:ℤ)^n * (v:ℤ)) :
    ∃ B : Matrix (Fin n) (Fin n) ℕ, IsLineRegular n d B ∧ IsZeroOne n B ∧
      B.permanent = v := by
  refine ⟨Matrix.of a, ⟨?_,?_⟩, hb, ?_⟩
  · intro i
    simpa only [List.sum_ofFn, Matrix.of_apply] using hr i
  · intro j
    simpa only [List.sum_ofFn, Matrix.of_apply] using hc j
  have h : (2:ℤ)^n * ((Matrix.of a).permanent : ℤ) = (2:ℤ)^n * (v : ℤ) :=
    (sign_formula (Matrix.of a)).trans hv
  exact_mod_cast (mul_left_cancel₀ (show (2:ℤ)^n ≠ 0 by positivity) h)

set_option maxHeartbeats 2000000 in
lemma cyclic_8_5 :
    ∃ B : Matrix (Fin 8) (Fin 8) ℕ, IsLineRegular 8 5 B ∧ IsZeroOne 8 B ∧
      B.permanent = 1249 := by
  apply checked_witness (fun i j => if (j.val + 8 - i.val) % 8 ∈ ([0, 1, 2, 3, 5] : List ℕ)
    then 1 else 0)
  · intro i
    fin_cases i <;> decide +kernel
  · intro j
    fin_cases j <;> decide +kernel
  · intro i j
    split <;> simp
  · decide +kernel

set_option maxHeartbeats 2000000 in
lemma cyclic_8_6 :
    ∃ B : Matrix (Fin 8) (Fin 8) ℕ, IsLineRegular 8 6 B ∧ IsZeroOne 8 B ∧
      B.permanent = 4738 := by
  apply checked_witness (fun i j => if (j.val + 8 - i.val) % 8 ∈ ([0, 1, 2, 3, 4, 5] : List ℕ)
    then 1 else 0)
  · intro i
    fin_cases i <;> decide +kernel
  · intro j
    fin_cases j <;> decide +kernel
  · intro i j
    split <;> simp
  · decide +kernel

set_option maxHeartbeats 2000000 in
lemma cyclic_9_5 :
    ∃ B : Matrix (Fin 9) (Fin 9) ℕ, IsLineRegular 9 5 B ∧ IsZeroOne 9 B ∧
      B.permanent = 2681 := by
  apply checked_witness (fun i j => if (j.val + 9 - i.val) % 9 ∈ ([0, 1, 3, 4, 6] : List ℕ)
    then 1 else 0)
  · intro i
    fin_cases i <;> decide +kernel
  · intro j
    fin_cases j <;> decide +kernel
  · intro i j
    split <;> simp
  · decide +kernel

set_option maxHeartbeats 2000000 in
lemma cyclic_9_6 :
    ∃ B : Matrix (Fin 9) (Fin 9) ℕ, IsLineRegular 9 6 B ∧ IsZeroOne 9 B ∧
      B.permanent = 12006 := by
  apply checked_witness (fun i j => if (j.val + 9 - i.val) % 9 ∈ ([0, 1, 2, 3, 4, 6] : List ℕ)
    then 1 else 0)
  · intro i
    fin_cases i <;> decide +kernel
  · intro j
    fin_cases j <;> decide +kernel
  · intro i j
    split <;> simp
  · decide +kernel

set_option maxHeartbeats 2000000 in
lemma cyclic_9_7 :
    ∃ B : Matrix (Fin 9) (Fin 9) ℕ, IsLineRegular 9 7 B ∧ IsZeroOne 9 B ∧
      B.permanent = 43387 := by
  apply checked_witness (fun i j => if (j.val + 9 - i.val) % 9 ∈ ([0, 1, 2, 3, 4, 5, 6] : List ℕ)
    then 1 else 0)
  · intro i
    fin_cases i <;> decide +kernel
  · intro j
    fin_cases j <;> decide +kernel
  · intro i j
    split <;> simp
  · decide +kernel

/-- The partial capacity bound, cleared of rational powers. The integer t
counts any lower bound for the equal-cell pairs on r chosen rows. -/
def H1 : Prop := ∀ n d : ℕ, 3 ≤ d → d < n →
    ∀ (A : Matrix (Fin n) (Fin n) ℕ), IsLineRegular n d A →
    ∀ r t : ℕ, r < n → ∀ S : Finset (Fin n), S.card = r →
    t ≤ (∑ i ∈ S, ∑ j, (A i j).choose 2) →
    (d^n * (n-r).factorial * ((d-1)^(d-1))^r)^d *
      ((d-2)^(d-2) * d^d)^t ≤
    (A.permanent * (n-r)^(n-r) * (d^(d-1))^r)^d *
      ((d-1)^(2*(d-1)))^t

/-- The five finite lower bounds, with a budget only on short sets of rows
and columns. The comparator constants are verified in this file. -/
def H2 : Prop := ∀ n d r b v : ℕ,
    ((n,d,r,b,v) = (8,5,4,3,1249) ∨
     (n,d,r,b,v) = (8,6,3,3,4738) ∨
     (n,d,r,b,v) = (9,5,5,4,2681) ∨
     (n,d,r,b,v) = (9,6,5,5,12006) ∨
     (n,d,r,b,v) = (9,7,3,4,43387)) →
    ∀ (A : Matrix (Fin n) (Fin n) ℕ), IsLineRegular n d A → ¬ IsZeroOne n A →
    (∀ S : Finset (Fin n), S.card = r → (∑ i ∈ S, ∑ j, (A i j).choose 2) ≤ b) →
    (∀ S : Finset (Fin n), S.card = r → (∑ i ∈ S, ∑ j, (A j i).choose 2) ≤ b) →
    v < A.permanent

/-- The other dimensions and degrees under all the partial capacity tests. -/
def H3 : Prop := ∀ n d : ℕ, 3 ≤ d → d < n →
    ¬ ((n = 8 ∨ n = 9) ∧ 5 ≤ d ∧ d+2 ≤ n) →
    ∀ (A : Matrix (Fin n) (Fin n) ℕ), IsLineRegular n d A → ¬ IsZeroOne n A →
    (∀ r t : ℕ, r < n → ∀ S : Finset (Fin n), S.card = r →
      t ≤ (∑ i ∈ S, ∑ j, (A i j).choose 2) →
      (d^n * (n-r).factorial * ((d-1)^(d-1))^r)^d *
      ((d-2)^(d-2) * d^d)^t ≤
      (A.permanent * (n-r)^(n-r) * (d^(d-1))^r)^d *
      ((d-1)^(2*(d-1)))^t) →
    ∃ B : Matrix (Fin n) (Fin n) ℕ, IsLineRegular n d B ∧ IsZeroOne n B ∧
      B.permanent ≤ A.permanent

lemma caps (cap : ∀ n d : ℕ, 3 ≤ d → d < n →
    ∀ (A : Matrix (Fin n) (Fin n) ℕ), IsLineRegular n d A →
    ∀ r t : ℕ, r < n → ∀ S : Finset (Fin n), S.card = r →
    t ≤ (∑ i ∈ S, ∑ j, (A i j).choose 2) →
    (d^n * (n-r).factorial * ((d-1)^(d-1))^r)^d *
      ((d-2)^(d-2) * d^d)^t ≤
    (A.permanent * (n-r)^(n-r) * (d^(d-1))^r)^d *
      ((d-1)^(2*(d-1)))^t) (n d r b v : ℕ)
    (hd : 3 ≤ d) (hn : d < n) (hr : r < n)
    (num : (v * (n-r)^(n-r) * (d^(d-1))^r)^d *
      ((d-1)^(2*(d-1)))^(b+1) <
      (d^n * (n-r).factorial * ((d-1)^(d-1))^r)^d *
      ((d-2)^(d-2) * d^d)^(b+1))
    (A : Matrix (Fin n) (Fin n) ℕ) (ha : IsLineRegular n d A)
    (hc : A.permanent ≤ v) (S : Finset (Fin n)) (hs : S.card = r) :
    (∑ i ∈ S, ∑ j, (A i j).choose 2) ≤ b := by
  by_contra! h
  have H := cap n d hd hn A ha r (b+1) hr S hs h
  apply (not_le_of_gt num)
  exact H.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)) _))

lemma finite_case
    (cap : ∀ n d : ℕ, 3 ≤ d → d < n →
    ∀ (A : Matrix (Fin n) (Fin n) ℕ), IsLineRegular n d A →
    ∀ r t : ℕ, r < n → ∀ S : Finset (Fin n), S.card = r →
    t ≤ (∑ i ∈ S, ∑ j, (A i j).choose 2) →
    (d^n * (n-r).factorial * ((d-1)^(d-1))^r)^d *
      ((d-2)^(d-2) * d^d)^t ≤
    (A.permanent * (n-r)^(n-r) * (d^(d-1))^r)^d *
      ((d-1)^(2*(d-1)))^t)
    (small : ∀ n d r b v : ℕ,
    ((n,d,r,b,v) = (8,5,4,3,1249) ∨
     (n,d,r,b,v) = (8,6,3,3,4738) ∨
     (n,d,r,b,v) = (9,5,5,4,2681) ∨
     (n,d,r,b,v) = (9,6,5,5,12006) ∨
     (n,d,r,b,v) = (9,7,3,4,43387)) →
    ∀ (A : Matrix (Fin n) (Fin n) ℕ), IsLineRegular n d A → ¬ IsZeroOne n A →
    (∀ S : Finset (Fin n), S.card = r → (∑ i ∈ S, ∑ j, (A i j).choose 2) ≤ b) →
    (∀ S : Finset (Fin n), S.card = r → (∑ i ∈ S, ∑ j, (A j i).choose 2) ≤ b) →
    v < A.permanent)
    (n d r b v : ℕ)
    (mem : (n,d,r,b,v) = (8,5,4,3,1249) ∨
     (n,d,r,b,v) = (8,6,3,3,4738) ∨
     (n,d,r,b,v) = (9,5,5,4,2681) ∨
     (n,d,r,b,v) = (9,6,5,5,12006) ∨
     (n,d,r,b,v) = (9,7,3,4,43387))
    (hd : 3 ≤ d) (hn : d < n) (hr : r < n)
    (num : (v * (n-r)^(n-r) * (d^(d-1))^r)^d *
      ((d-1)^(2*(d-1)))^(b+1) <
      (d^n * (n-r).factorial * ((d-1)^(d-1))^r)^d *
      ((d-2)^(d-2) * d^d)^(b+1))
    (w : ∃ B : Matrix (Fin n) (Fin n) ℕ, IsLineRegular n d B ∧ IsZeroOne n B ∧
      B.permanent = v)
    (A : Matrix (Fin n) (Fin n) ℕ) (ha : IsLineRegular n d A) (bad : ¬ IsZeroOne n A) :
    ∃ B : Matrix (Fin n) (Fin n) ℕ, IsLineRegular n d B ∧ IsZeroOne n B ∧
      B.permanent ≤ A.permanent := by
  obtain ⟨B,hB,hZ,hP⟩ := w
  refine ⟨B,hB,hZ,?_⟩
  rw [hP]
  by_contra! h
  have hr1 := caps cap n d r b v hd hn hr num A ha h.le
  have ht : IsLineRegular n d A.transpose := ⟨ha.2,ha.1⟩
  have hc := caps cap n d r b v hd hn hr num A.transpose ht
    (by rw [Matrix.permanent_transpose]; exact h.le)
  exact (not_lt.mpr h.le) (small n d r b v mem A ha bad hr1 hc)

theorem main : H1 → H2 → H3 → OMA.R_minc_integer_regular_minimum_permanent_R1.H2 := by
  intro cap small rest n d hd hn A ha
  by_cases h : IsZeroOne n A
  · exact ⟨A, ha, h, le_rfl⟩
  by_cases c : (n = 8 ∨ n = 9) ∧ 5 ≤ d ∧ d+2 ≤ n
  · have cc : (n = 8 ∧ d = 5) ∨ (n = 8 ∧ d = 6) ∨ (n = 9 ∧ d = 5) ∨ (n = 9 ∧ d = 6) ∨ (n = 9 ∧ d = 7) := by omega
    rcases cc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact finite_case cap small 8 5 4 3 1249 (by decide) hd hn
        (by decide) (by decide +kernel) cyclic_8_5 A ha h
    · exact finite_case cap small 8 6 3 3 4738 (by decide) hd hn
        (by decide) (by decide +kernel) cyclic_8_6 A ha h
    · exact finite_case cap small 9 5 5 4 2681 (by decide) hd hn
        (by decide) (by decide +kernel) cyclic_9_5 A ha h
    · exact finite_case cap small 9 6 5 5 12006 (by decide) hd hn
        (by decide) (by decide +kernel) cyclic_9_6 A ha h
    · exact finite_case cap small 9 7 3 4 43387 (by decide) hd hn
        (by decide) (by decide +kernel) cyclic_9_7 A ha h
  · exact rest n d hd hn c A ha h (cap n d hd hn A ha)

end OMA.R_minc_integer_regular_minimum_permanent_R1_H2_R2
