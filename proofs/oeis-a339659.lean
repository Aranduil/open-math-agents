import OMAStatements.S_oeis_a339659
import Mathlib

namespace OMA.A339659Proof

open OMA.S_oeis_a339659 Polynomial

/-! ### `A304787 5 = 67` -/

/-- `(1 + Y)^c = 1 + c Y + Y^2 S` for some polynomial `S`. -/
theorem split (Y : ℕ[X]) (c : ℕ) : ∃ S : ℕ[X], (1 + Y) ^ c = 1 + C c * Y + Y ^ 2 * S := by
  induction c with
  | zero => exact ⟨0, by simp⟩
  | succ c ih =>
    obtain ⟨S, hS⟩ := ih
    refine ⟨C c + S + Y * S, ?_⟩
    rw [pow_succ, hS, map_add, map_one]
    ring

/-- Multiplying by `(1 + X^j)^c` does not change the coefficients below degree `j`. -/
theorem coeff_lt (p : ℕ[X]) (j c m : ℕ) (hm : m < j) : (p * (1 + X ^ j) ^ c).coeff m = p.coeff m := by
  obtain ⟨S, hS⟩ := split (X ^ j) c
  rw [hS, show p * (1 + C c * X ^ j + (X ^ j) ^ 2 * S) = p + X ^ j * (C c * p + X ^ j * (p * S)) by ring,
    coeff_add, coeff_X_pow_mul', if_neg (show ¬ (j ≤ m) by omega), add_zero]

/-- For `j ≤ m < 2j`, multiplying by `(1 + X^j)^c` adds `c` times the coefficient of degree `m - j`. -/
theorem coeff_ge (p : ℕ[X]) (j c m k : ℕ) (hk : k + j = m) (hm : m < 2 * j) :
    (p * (1 + X ^ j) ^ c).coeff m = p.coeff m + c * p.coeff k := by
  obtain ⟨S, hS⟩ := split (X ^ j) c
  rw [hS, show p * (1 + C c * X ^ j + (X ^ j) ^ 2 * S) = p + C c * (p * X ^ j) + X ^ j * X ^ j * (p * S) by ring,
    coeff_add, coeff_add, coeff_C_mul, coeff_mul_X_pow', if_pos (show j ≤ m by omega), ← pow_add,
    coeff_X_pow_mul', if_neg (show ¬ (j + j ≤ m) by omega), add_zero, show m - j = k by omega]

theorem prod5 (f : ℕ → ℕ[X]) : ∏ j ∈ Finset.Icc 1 5, f j = f 1 * f 2 * f 3 * f 4 * f 5 := by
  rw [Finset.prod_Icc_succ_top (show 1 ≤ 4 + 1 by norm_num), Finset.prod_Icc_succ_top (show 1 ≤ 3 + 1 by norm_num),
    Finset.prod_Icc_succ_top (show 1 ≤ 2 + 1 by norm_num), Finset.prod_Icc_succ_top (show 1 ≤ 1 + 1 by norm_num),
    Finset.Icc_self, Finset.prod_singleton]

/-- The product defining `A304787 5`, with the Catalan exponents 1, 2, 5, 14, 42. -/
theorem prod5' : (∏ j ∈ Finset.Icc 1 5, (1 + X ^ j : ℕ[X]) ^ (Nat.choose (2 * j) j / (j + 1))) =
    (1 + X ^ 1) ^ 1 * (1 + X ^ 2) ^ 2 * (1 + X ^ 3) ^ 5 * (1 + X ^ 4) ^ 14 * (1 + X ^ 5) ^ 42 := by
  rw [prod5]
  rfl

theorem q0 : ((1 + X ^ 1 : ℕ[X]) ^ 1 * (1 + X ^ 2) ^ 2) =
    1 + X + X ^ 2 + X ^ 2 + X ^ 3 + X ^ 3 + X ^ 4 + X ^ 5 := by ring

/-- `A304787 5 = 42 + 14 + 10 + 1 = 67`. -/
theorem A304787_five : A304787 5 = 67 := by
  unfold A304787
  rw [prod5', coeff_ge _ 5 42 5 0 (by norm_num) (by norm_num), coeff_ge _ 4 14 5 1 (by norm_num) (by norm_num),
    coeff_lt _ 4 14 0 (by norm_num), coeff_ge _ 3 5 5 2 (by norm_num) (by norm_num), coeff_lt _ 3 5 1 (by norm_num),
    coeff_lt _ 3 5 0 (by norm_num), q0]
  simp only [coeff_add, coeff_one, coeff_X, coeff_X_pow]
  decide

/-! ### 71 graphical partitions with 6 parts -/

abbrev gr (E : List ℕ) : SimpleGraph (Fin 6) := SimpleGraph.fromRel fun a b => a.val * 6 + b.val ∈ E
abbrev deg (E : List ℕ) : Multiset ℕ := Finset.univ.val.map fun v => (gr E).degree v
-- Edge lists for the 71 graphs: an undirected edge {a, b} with a < b is encoded as 6*a + b.
-- The degree multiset of each entry is computed by deg, so it is not listed separately.
def W : List (List ℕ) := [
  [1,2,3,4,5],
  [3,4,5,8],
  [1,3,4,5,8],
  [1,2,3,4,5,8],
  [4,5,8,9],
  [1,4,5,8,9],
  [2,4,5,8,9],
  [1,2,4,5,8,9],
  [2,3,4,5,8,9],
  [1,2,3,4,5,8,9],
  [2,3,5,8,9,10],
  [1,2,3,5,8,9,10],
  [2,3,4,5,8,9,10],
  [1,2,3,4,5,8,9,10],
  [2,3,4,5,8,9,10,11],
  [1,2,3,4,5,8,9,10,11],
  [4,5,8,9,15],
  [1,2,4,5,8,9,15],
  [1,2,3,4,5,8,9,15],
  [5,10,15],
  [1,2,3,4,5,10,15],
  [1,2,5,8,10,15],
  [3,4,5,8,10,15],
  [1,2,3,4,5,8,10,15],
  [2,3,5,8,9,10,15],
  [1,2,3,5,8,9,10,15],
  [2,4,5,8,9,10,15],
  [1,2,4,5,8,9,10,15],
  [2,3,4,5,8,9,10,15],
  [1,2,3,4,5,8,9,10,15],
  [2,3,4,5,10,11,15],
  [1,2,3,4,5,10,11,15],
  [3,4,5,8,10,11,15],
  [2,3,4,5,8,10,11,15],
  [1,2,3,4,5,8,10,11,15],
  [2,3,4,5,8,9,10,11,15],
  [1,2,3,4,5,8,9,10,11,15],
  [1,2,3,4,5,9,10,15,16],
  [1,2,3,5,8,9,10,15,16],
  [3,4,5,8,9,10,15,16],
  [1,3,4,5,8,9,10,15,16],
  [1,2,3,4,5,8,9,10,15,16],
  [4,5,9,11,15,16],
  [1,2,3,4,5,9,11,15,16],
  [1,2,4,5,8,9,11,15,16],
  [3,4,5,8,9,11,15,16],
  [1,2,3,4,5,8,9,11,15,16],
  [2,3,4,5,9,10,11,15,16],
  [1,2,3,4,5,9,10,11,15,16],
  [2,3,4,5,8,9,10,11,15,16],
  [1,2,3,4,5,8,9,10,11,15,16],
  [3,4,5,9,10,11,15,16,17],
  [1,3,4,5,9,10,11,15,16,17],
  [1,2,3,4,5,9,10,11,15,16,17],
  [1,2,3,4,5,8,9,10,11,15,16,17],
  [1,2,3,5,8,9,10,15,16,22],
  [1,2,3,4,5,8,9,10,15,16,22],
  [1,2,3,5,8,9,11,15,16,22],
  [1,2,3,4,5,8,9,11,15,16,22],
  [2,3,4,5,8,9,10,11,15,16,22],
  [1,2,3,4,5,8,9,10,11,15,16,22],
  [1,2,3,4,5,8,9,10,11,17,22],
  [1,2,3,4,5,10,11,15,17,22],
  [2,3,4,5,8,9,10,11,15,17,22],
  [1,2,3,4,5,8,9,10,11,15,17,22],
  [1,2,3,4,5,9,10,11,15,16,17,22],
  [1,2,3,4,5,8,9,10,11,15,16,17,22],
  [2,3,4,5,8,9,10,11,16,17,22,23],
  [1,2,3,4,5,8,9,10,11,16,17,22,23],
  [1,2,3,4,5,8,9,10,11,15,16,17,22,23],
  [1,2,3,4,5,8,9,10,11,15,16,17,22,23,29]]
theorem W_shape : ∀ E ∈ W, (deg E).card = 6 ∧ (∀ x ∈ deg E, 1 ≤ x) ∧ Even (deg E).sum := by decide +kernel
def T : Finset (Multiset ℕ) := (W.map deg).toFinset
theorem T_card : T.card = 71 := by decide +kernel
theorem sub : (T : Set (Multiset ℕ)) ⊆
    {m : Multiset ℕ | Multiset.card m = 6 ∧ (∀ x ∈ m, 1 ≤ x) ∧ Even m.sum ∧ IsGraphical 6 m} := by
  intro m hm
  rw [Finset.mem_coe, T, List.mem_toFinset, List.mem_map] at hm
  obtain ⟨E, hE, rfl⟩ := hm
  obtain ⟨h1, h2, h3⟩ := W_shape E hE
  rw [Set.mem_ofPred_eq]
  exact ⟨h1, h2, h3, gr E, inferInstance, rfl⟩

/-- The set counted by `colSum 6` is finite: every degree is at most 5. -/
theorem fin6 : {m : Multiset ℕ | Multiset.card m = 6 ∧ (∀ x ∈ m, 1 ≤ x) ∧ Even m.sum ∧ IsGraphical 6 m}.Finite := by
  apply (Set.finite_range fun f : Fin 6 → Fin 6 => Finset.univ.val.map fun v => (f v : ℕ)).subset
  rintro m ⟨-, -, -, G, inst, hG⟩
  exact ⟨fun v => ⟨G.degree v, by simpa using G.degree_lt_card_verts v⟩, by simpa using hG⟩

/-- Column 6 of A339659 sums to at least 71. -/
theorem col6 : 71 ≤ colSum 6 := by
  unfold colSum
  calc 71 = T.card := T_card.symm
    _ = (T : Set (Multiset ℕ)).ncard := (Set.ncard_coe_finset T).symm
    _ ≤ _ := Set.ncard_le_ncard sub fin6

end OMA.A339659Proof

/-- The conjecture fails at column 6: its sum is at least 71 (it is 71), while `A304787(5) = 67`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a339659.main) := by
  intro h
  have h6 := h 6 (by norm_num)
  rw [show (6 : ℕ) - 1 = 5 from rfl, OMA.A339659Proof.A304787_five] at h6
  have h71 := OMA.A339659Proof.col6
  omega
