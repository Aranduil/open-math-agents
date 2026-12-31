import OMAStatements.S_oeis_a183767_c2
import Mathlib

/-
Route. Conjecture 1: an array is determined by its top row, its left column and the set of its odd 2 x 2
subblocks, and all choices occur (the idea of the earlier proofs of oeis-a183767); the arrays wanted are those
with exactly 2n odd subblocks. Conjecture 2: the coefficient of X^k in T_m(1 + X) is
2^k (C(m+k, 2k) + C(m+k-1, 2k)) / 2, by the three-term recurrence of T and Pascal's rule.
-/

namespace OMA.P_oeis_a183767_c2

open OMA.S_oeis_a183767_c2 Finset Polynomial

/-- `d m k = C(m+k, 2k) + C(m+k-1, 2k)`. -/
def d (m k : ℕ) : ℕ := (m + k).choose (2 * k) + (m + k - 1).choose (2 * k)

theorem pascal2 (N j : ℕ) :
    (N + 2).choose (j + 2) + N.choose (j + 2) = 2 * (N + 1).choose (j + 2) + N.choose j := by
  have h1 : (N + 2).choose (j + 2) = (N + 1).choose (j + 1) + (N + 1).choose (j + 2) :=
    Nat.choose_succ_succ (N + 1) (j + 1)
  have h2 : (N + 1).choose (j + 2) = N.choose (j + 1) + N.choose (j + 2) :=
    Nat.choose_succ_succ N (j + 1)
  have h3 : (N + 1).choose (j + 1) = N.choose j + N.choose (j + 1) := Nat.choose_succ_succ N j
  omega

theorem d_zero (m : ℕ) : d m 0 = 2 := by simp [d]

theorem d_rec (m k : ℕ) : d (m + 2) (k + 1) + d m (k + 1) = 2 * d (m + 1) (k + 1) + d (m + 1) k := by
  unfold d
  have h1 := pascal2 (m + k + 1) (2 * k)
  have h2 := pascal2 (m + k) (2 * k)
  have t1 : (m + 2 + (k + 1)).choose (2 * (k + 1)) = (m + k + 1 + 2).choose (2 * k + 2) := by
    congr 1; omega
  have t2 : (m + 2 + (k + 1) - 1).choose (2 * (k + 1)) = (m + k + 2).choose (2 * k + 2) := by
    congr 1; omega
  have t3 : (m + (k + 1)).choose (2 * (k + 1)) = (m + k + 1).choose (2 * k + 2) := by
    congr 1
  have t4 : (m + (k + 1) - 1).choose (2 * (k + 1)) = (m + k).choose (2 * k + 2) := by
    congr 1
  have t5 : (m + 1 + (k + 1)).choose (2 * (k + 1)) = (m + k + 1 + 1).choose (2 * k + 2) := by
    congr 1; omega
  have t6 : (m + 1 + (k + 1) - 1).choose (2 * (k + 1)) = (m + k + 1).choose (2 * k + 2) := by
    congr 1; omega
  have t7 : (m + 1 + k).choose (2 * k) = (m + k + 1).choose (2 * k) := by
    congr 1; omega
  have t8 : (m + 1 + k - 1).choose (2 * k) = (m + k).choose (2 * k) := by
    congr 1; omega
  have t9 : (m + k + 1 + 1).choose (2 * k + 2) = (m + k + 2).choose (2 * k + 2) := rfl
  rw [t1, t2, t3, t4, t5, t6, t7, t8]
  omega

theorem cheb_coeff (m k : ℕ) :
    ((Chebyshev.T ℚ (m : ℤ)).comp (1 + X)).coeff k = (2 : ℚ) ^ k * (d m k : ℚ) / 2 := by
  induction m using Nat.strong_induction_on generalizing k with
  | _ m ih =>
    match m with
    | 0 =>
      simp only [Nat.cast_zero, Chebyshev.T_zero, one_comp, coeff_one]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [d]
      · have h1 : (0 + k).choose (2 * k) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have h2 : (0 + k - 1).choose (2 * k) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp only [d]
        rw [h1, h2]
        simp [hk.ne']
    | 1 =>
      simp only [Nat.cast_one, Chebyshev.T_one, X_comp]
      match k with
      | 0 => simp [d]
      | 1 => simp [d, coeff_X, coeff_one]
      | (j + 2) =>
        have h1 : (1 + (j + 2)).choose (2 * (j + 2)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have h2 : (1 + (j + 2) - 1).choose (2 * (j + 2)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp only [d]
        rw [h1, h2]
        simp [coeff_X, coeff_one]
    | (m + 2) =>
      have hT : Chebyshev.T ℚ ((m + 2 : ℕ) : ℤ)
          = 2 * X * Chebyshev.T ℚ ((m + 1 : ℕ) : ℤ) - Chebyshev.T ℚ ((m : ℕ) : ℤ) := by
        have h := Chebyshev.T_add_two ℚ (m : ℤ)
        push_cast
        exact h
      have hcomp : (Chebyshev.T ℚ ((m + 2 : ℕ) : ℤ)).comp (1 + X)
          = C 2 * (Chebyshev.T ℚ ((m + 1 : ℕ) : ℤ)).comp (1 + X)
            + C 2 * ((Chebyshev.T ℚ ((m + 1 : ℕ) : ℤ)).comp (1 + X) * X)
            - (Chebyshev.T ℚ ((m : ℕ) : ℤ)).comp (1 + X) := by
        rw [hT]
        simp only [sub_comp, mul_comp, X_comp]
        have h2 : (2 : ℚ[X]).comp (1 + X) = C 2 := by
          rw [show (2 : ℚ[X]) = C 2 from rfl, C_comp]
        rw [h2]
        ring
      rw [hcomp]
      match k with
      | 0 =>
        rw [coeff_sub, coeff_add, coeff_C_mul, coeff_C_mul, coeff_mul_X_zero,
          ih (m + 1) (by omega) 0, ih m (by omega) 0, d_zero, d_zero, d_zero]
        norm_num
      | (j + 1) =>
        rw [coeff_sub, coeff_add, coeff_C_mul, coeff_C_mul, coeff_mul_X,
          ih (m + 1) (by omega) (j + 1), ih (m + 1) (by omega) j, ih m (by omega) (j + 1)]
        have h := d_rec m j
        have hq : (d (m + 2) (j + 1) : ℚ) + d m (j + 1) = 2 * d (m + 1) (j + 1) + d (m + 1) j := by
          exact_mod_cast h
        rw [pow_succ]
        linear_combination (-(2 : ℚ) ^ j) * hq

theorem half_central (r : ℕ) (hr : 1 ≤ r) : (2 * r).choose r = 2 * (2 * r - 1).choose r := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have e : 2 * (s + 1) = (2 * s + 1) + 1 := by omega
  have h1 : (2 * s + 1 + 1).choose (s + 1) = (2 * s + 1).choose s + (2 * s + 1).choose (s + 1) :=
    Nat.choose_succ_succ (2 * s + 1) s
  have h2 : (2 * s + 1).choose s = (2 * s + 1).choose (s + 1) :=
    Nat.choose_symm_of_eq_add (by omega)
  rw [e, h1, h2]
  have e' : 2 * s + 1 + 1 - 1 = 2 * s + 1 := by omega
  rw [e']
  ring

theorem conj2_of_conj1 (n : ℕ) (hn : 1 ≤ n) (h1 : a n = 2 ^ n * (4 * n).choose (2 * n)) :
    (a n : ℚ) = 4 / 3 * ((Chebyshev.T ℚ (3 * (n : ℤ))).comp (1 + X)).coeff n := by
  have hc := cheb_coeff (3 * n) n
  push_cast at hc
  rw [hc, h1]
  have hd : d (3 * n) n = (4 * n).choose (2 * n) + (4 * n - 1).choose (2 * n) := by
    unfold d
    rw [show 3 * n + n = 4 * n by omega]
  have hh := half_central (2 * n) (by omega)
  rw [show 2 * (2 * n) = 4 * n by omega] at hh
  rw [hd]
  have hq : ((4 * n).choose (2 * n) : ℚ) = 2 * ((4 * n - 1).choose (2 * n) : ℚ) := by exact_mod_cast hh
  push_cast
  linear_combination (2 : ℚ) ^ n / 3 * hq

/-- The data that determine an array: top row, left column, set of odd subblocks. -/
def enc (n : ℕ) (B : Fin (n + 1) → Fin 5 → ZMod 2) :
    (Fin 5 → ZMod 2) × (Fin n → ZMod 2) × Finset (Fin n × Fin 4) :=
  (B 0, fun i => B i.succ 0, univ.filter fun p => subblockParity n B p = 1)

theorem block_eq (n : ℕ) (B : Fin (n + 1) → Fin 5 → ZMod 2) (i : Fin n) (j : Fin 4) :
    subblockParity n B (i, j)
      = B i.castSucc j.castSucc + B i.succ j.castSucc + B i.castSucc j.succ + B i.succ j.succ := rfl

theorem enc_injective (n : ℕ) : Function.Injective (enc n) := by
  intro A B h
  have htop : A 0 = B 0 := congrArg Prod.fst h
  have hleft : (fun i : Fin n => A i.succ 0) = fun i : Fin n => B i.succ 0 :=
    congrArg (fun t => t.2.1) h
  have hodd : (univ.filter fun p => subblockParity n A p = 1)
      = univ.filter fun p => subblockParity n B p = 1 := congrArg (fun t => t.2.2) h
  have bit : ∀ x y : ZMod 2, (x = 1 ↔ y = 1) → x = y := by decide
  have hpar : ∀ p, subblockParity n A p = subblockParity n B p := by
    intro p
    apply bit
    have := Finset.ext_iff.1 hodd p
    simpa using this
  funext i
  induction i using Fin.induction with
  | zero => exact htop
  | succ i ih =>
    funext j
    induction j using Fin.induction with
    | zero => exact congrFun hleft i
    | succ j ihj =>
      have hS := hpar (i, j)
      rw [block_eq, block_eq] at hS
      have h1 := congrFun ih j.castSucc
      have h3 := congrFun ih j.succ
      linear_combination hS - h1 - ihj - h3

theorem enc_bijective (n : ℕ) : Function.Bijective (enc n) := by
  refine (Fintype.bijective_iff_injective_and_card (enc n)).2 ⟨enc_injective n, ?_⟩
  simp only [Fintype.card_pi, Fintype.card_prod, Fintype.card_finset, ZMod.card, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [← pow_mul, ← pow_add, ← pow_add]
  congr 1
  ring

theorem split_count (n : ℕ) (B : Fin (n + 1) → Fin 5 → ZMod 2) :
    (univ.filter fun p : Fin n × Fin 4 => subblockParity n B p = 0).card
      + (univ.filter fun p : Fin n × Fin 4 => subblockParity n B p = 1).card = n * 4 := by
  have bit : ∀ x : ZMod 2, ¬ x = 1 ↔ x = 0 := by decide
  have h := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin n × Fin 4))) (fun p => subblockParity n B p = 1)
  simp only [bit, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h
  omega

theorem rawCount_eq (n : ℕ) : rawCount n = 2 ^ 5 * (2 ^ n * (4 * n).choose (2 * n)) := by
  have h1 : rawCount n = ((univ : Finset ((Fin 5 → ZMod 2) × (Fin n → ZMod 2) × Finset (Fin n × Fin 4))).filter
      fun t => t.2.2.card = 2 * n).card := by
    unfold rawCount
    apply Finset.card_bijective (enc n) (enc_bijective n)
    intro B
    have hs := split_count n B
    simp only [mem_filter, mem_univ, true_and, enc]
    omega
  have h2 : ((univ : Finset ((Fin 5 → ZMod 2) × (Fin n → ZMod 2) × Finset (Fin n × Fin 4))).filter
      fun t => t.2.2.card = 2 * n)
      = (univ : Finset (Fin 5 → ZMod 2)) ×ˢ ((univ : Finset (Fin n → ZMod 2)) ×ˢ
          Finset.powersetCard (2 * n) (univ : Finset (Fin n × Fin 4))) := by
    ext t
    simp [Finset.mem_powersetCard]
  rw [h1, h2, Finset.card_product, Finset.card_product, Finset.card_powersetCard]
  simp only [Finset.card_univ, Fintype.card_pi, ZMod.card, Finset.prod_const, Fintype.card_fin,
    Fintype.card_prod]
  rw [show n * 4 = 4 * n by ring]

theorem c1 (n : ℕ) (_hn : 1 ≤ n) : a n = 2 ^ n * (4 * n).choose (2 * n) := by
  unfold a
  rw [rawCount_eq]
  norm_num

end OMA.P_oeis_a183767_c2

open OMA.P_oeis_a183767_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a183767_c2.main :=
  ⟨c1, fun n hn => conj2_of_conj1 n hn (c1 n hn)⟩
