import OMAStatements.S_oeis_a221466
open Finset

-- Problem: A221466: Number of 0..n arrays of length 7 with each element unequal to at least one neighbor, starting with 0.
-- Upstream: formal-conjectures statements/oeis-a221466.lean:0 (declaration OMA.S_oeis_a221466.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Proof idea: sum out x6, x5, ..., x1 in turn. Each sum has the form (if P and (w <> y or y <> x) then (if y = x then A else B) else 0),
-- which lemma K evaluates in one step; the constants are the values at x = y and x <> y.

open PowerSeries

open OMA.S_oeis_a221466

theorem bnd {n x : ℕ} (h : x ∈ range (n + 1)) : x ≤ n := mem_range_succ_iff.1 h

theorem G1 (n y A B : ℕ) (hy : y ≤ n) :
    ∑ x ∈ range (n + 1), (if y = x then A else B) = A + n * B := by
  have hmem : y ∈ range (n + 1) := mem_range.mpr (by omega)
  rw [← add_sum_erase (range (n + 1)) _ hmem, if_pos (rfl : y = y)]
  have h2 : ∑ x ∈ (range (n + 1)).erase y, (if y = x then A else B) =
      ∑ _x ∈ (range (n + 1)).erase y, B :=
    sum_congr rfl (fun x hx => if_neg (fun h => ne_of_mem_erase hx h.symm))
  rw [h2, sum_const, card_erase_of_mem hmem, card_range, smul_eq_mul,
    Nat.add_sub_cancel]

theorem K (n w y : ℕ) (hy : y ≤ n) (P : Prop) [Decidable P] (A B : ℕ) :
    ∑ x ∈ range (n + 1), (if P ∧ (w ≠ y ∨ y ≠ x) then (if y = x then A else B) else 0) =
      if P then (if w = y then 0 else A) + n * B else 0 := by
  by_cases hP : P
  · simp only [hP, true_and, if_true]
    refine Eq.trans (sum_congr rfl fun x _ => ?_) (G1 n y (if w = y then 0 else A) B hy)
    split_ifs <;> omega
  · simp [hP]

theorem formula (n : ℕ) : a n = n ^ 6 + 4 * n ^ 5 + 3 * n ^ 4 := by
  unfold a
  rw [card_filter]
  simp only [sum_product]
  refine Eq.trans (sum_congr rfl fun x1 _ => sum_congr rfl fun x2 _ => sum_congr rfl fun x3 _ =>
    sum_congr rfl fun x4 _ => sum_congr rfl fun x5 h5 => Eq.trans (sum_congr rfl fun x6 _ =>
      (by simp only [ok]; split_ifs <;> omega))
      (K n x4 x5 (bnd h5) (x1 ≠ 0 ∧ (x1 ≠ x2 ∨ x2 ≠ x3) ∧ (x2 ≠ x3 ∨ x3 ≠ x4) ∧ (x3 ≠ x4 ∨ x4 ≠ x5)) 0 1)) ?_
  refine Eq.trans (sum_congr rfl fun x1 _ => sum_congr rfl fun x2 _ => sum_congr rfl fun x3 _ =>
    sum_congr rfl fun x4 h4 => Eq.trans (sum_congr rfl fun x5 _ => (by split_ifs <;> omega))
      (K n x3 x4 (bnd h4) (x1 ≠ 0 ∧ (x1 ≠ x2 ∨ x2 ≠ x3) ∧ (x2 ≠ x3 ∨ x3 ≠ x4)) n n)) ?_
  refine Eq.trans (sum_congr rfl fun x1 _ => sum_congr rfl fun x2 _ => sum_congr rfl fun x3 h3 =>
    Eq.trans (sum_congr rfl fun x4 _ => (by split_ifs <;> omega))
      (K n x2 x3 (bnd h3) (x1 ≠ 0 ∧ (x1 ≠ x2 ∨ x2 ≠ x3)) (n * n) (n + n * n))) ?_
  refine Eq.trans (sum_congr rfl fun x1 _ => sum_congr rfl fun x2 h2 =>
    Eq.trans (sum_congr rfl fun x3 _ => (by split_ifs <;> omega))
      (K n x1 x2 (bnd h2) (x1 ≠ 0) (n * (n + n * n)) (n * n + n * (n + n * n)))) ?_
  refine Eq.trans (sum_congr rfl fun x1 h1 =>
    Eq.trans (sum_congr rfl fun x2 _ => (by split_ifs <;> omega))
      (K n 0 x1 (bnd h1) (x1 ≠ 0) (n * (n * n + n * (n + n * n)))
        (n * (n + n * n) + n * (n * n + n * (n + n * n))))) ?_
  refine Eq.trans (Eq.trans (sum_congr rfl fun x1 _ => (by simp only [true_and]; split_ifs <;> omega))
    (K n 0 0 (Nat.zero_le n) True 0 ((n * (n * n + n * (n + n * n))) +
      n * (n * (n + n * n) + n * (n * n + n * (n + n * n)))))) ?_
  rw [if_pos trivial, if_pos (rfl : (0 : ℕ) = 0)]
  ring


set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a221466.main := by
  have e := formula
  generalize a = f at *
  constructor
  · intro n h
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' h
    simp [e]
    ring
  
  ring_nf
  ext (_|_|_|_|_|_|_|n) <;>
    simp [← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',e] <;> ring
