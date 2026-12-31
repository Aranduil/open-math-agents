import OMAStatements.S_oeis_a265159_c2
import Mathlib

namespace OMA.OEISA265159C2

open OMA.S_oeis_a265159_c2

open OMA.S_oeis_a265159_c2

open PowerSeries

abbrev P3 (m : ℕ) : Prop := 2 ∉ Nat.digits 3 m

theorem P3_zero : P3 0 := by
  show 2 ∉ Nat.digits 3 0
  rw [Nat.digits_zero]
  exact List.not_mem_nil

theorem P3_step (x : ℕ) (hx : 0 < x) : P3 x ↔ (x % 3 ≠ 2 ∧ P3 (x / 3)) := by
  show 2 ∉ Nat.digits 3 x ↔ (x % 3 ≠ 2 ∧ 2 ∉ Nat.digits 3 (x / 3))
  rw [Nat.digits_def' (by norm_num) hx, List.mem_cons, not_or]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 h.symm, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 h.symm, h2⟩

theorem P3_3m (m : ℕ) : P3 (3 * m) ↔ P3 m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    exact Iff.rfl
  · rw [P3_step (3 * m) (by omega)]
    have e1 : 3 * m % 3 = 0 := by omega
    have e2 : 3 * m / 3 = m := by omega
    rw [e1, e2]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by omega, h⟩

theorem P3_3m1 (m : ℕ) : P3 (3 * m + 1) ↔ P3 m := by
  rw [P3_step (3 * m + 1) (by omega)]
  have e1 : (3 * m + 1) % 3 = 1 := by omega
  have e2 : (3 * m + 1) / 3 = m := by omega
  rw [e1, e2]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨by omega, h⟩

theorem P3_3m2 (m : ℕ) : ¬ P3 (3 * m + 2) := by
  rw [P3_step (3 * m + 2) (by omega)]
  have e1 : (3 * m + 2) % 3 = 2 := by omega
  rw [e1]
  exact fun h => h.1 rfl

theorem count3 (m : ℕ) : Nat.count P3 (3 * m) = 2 * Nat.count P3 m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have e : 3 * (m + 1) = 3 * m + 1 + 1 + 1 := by ring
    have h2 : ¬ P3 (3 * m + 1 + 1) := P3_3m2 m
    rw [e, Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ, ih]
    by_cases h : P3 m
    · rw [if_pos ((P3_3m m).2 h), if_pos ((P3_3m1 m).2 h), if_neg h2, if_pos h]
      omega
    · rw [if_neg (fun h' => h ((P3_3m m).1 h')), if_neg (fun h' => h ((P3_3m1 m).1 h')),
        if_neg h2, if_neg h]
      omega

theorem P3_pow (k : ℕ) : P3 (3 ^ k) := by
  induction k with
  | zero => exact (P3_3m1 0).2 P3_zero
  | succ k ih =>
    rw [pow_succ, mul_comm]
    exact (P3_3m _).2 ih

theorem P3_inf : (Set.ofPred P3).Infinite :=
  Set.infinite_of_injective_forall_mem (Nat.pow_right_injective (by norm_num : 2 ≤ 3)) P3_pow

noncomputable def cc (j : ℕ) : ℕ := Nat.nth P3 j

theorem cc_even (j : ℕ) : cc (2 * j) = 3 * cc j := by
  have hP : P3 (cc j) := Nat.nth_mem_of_infinite P3_inf j
  have hc : Nat.count P3 (cc j) = j := Nat.count_nth_of_infinite P3_inf j
  have h := Nat.nth_count ((P3_3m _).2 hP)
  rw [count3, hc] at h
  exact h

theorem cc_odd (j : ℕ) : cc (2 * j + 1) = 3 * cc j + 1 := by
  have hP : P3 (cc j) := Nat.nth_mem_of_infinite P3_inf j
  have hc : Nat.count P3 (cc j) = j := Nat.count_nth_of_infinite P3_inf j
  have h := Nat.nth_count ((P3_3m1 _).2 hP)
  rw [Nat.count_succ, count3, hc, if_pos ((P3_3m _).2 hP)] at h
  exact h

theorem key (j t : ℕ) : 2 * cc (2 ^ t * (2 * j + 1) - 1) + 1 = 3 ^ t * (6 * cc j + 1) := by
  induction t with
  | zero =>
    have e : 2 ^ 0 * (2 * j + 1) - 1 = 2 * j := by simp
    rw [e, cc_even]
    ring
  | succ t ih =>
    have hq : 0 < 2 ^ t * (2 * j + 1) := by positivity
    have e0 : 2 ^ (t + 1) * (2 * j + 1) = 2 * (2 ^ t * (2 * j + 1)) := by ring
    have e : 2 ^ (t + 1) * (2 * j + 1) - 1 = 2 * (2 ^ t * (2 * j + 1) - 1) + 1 := by
      rw [e0]
      omega
    rw [e, cc_odd]
    calc 2 * (3 * cc (2 ^ t * (2 * j + 1) - 1) + 1) + 1
        = 3 * (2 * cc (2 ^ t * (2 * j + 1) - 1) + 1) := by ring
      _ = 3 * (3 ^ t * (6 * cc j + 1)) := by rw [ih]
      _ = 3 ^ (t + 1) * (6 * cc j + 1) := by ring

theorem part1 (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : 1 ≤ k) :
    2 * A n k = A055246 n * 3 ^ (k + 1) + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
  have hA : A (j + 1) (t + 1) = 5 + 9 * cc (2 ^ t * (2 * j + 1) - 1) := by
    have e : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    show 5 + 9 * Nat.nth P3 (2 ^ (t + 1 - 1) * (2 * (j + 1) - 1) - 1) = _
    rw [Nat.add_sub_cancel, e]
    rfl
  have hB : A055246 (j + 1) = 1 + 6 * cc j := rfl
  have h9 : (1 + 6 * cc j) * 3 ^ (t + 1 + 1) = 9 * (3 ^ t * (6 * cc j + 1)) := by ring
  have hk := key j t
  rw [hA, hB, h9]
  omega

noncomputable def Fser (n : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk (fun k => if k = 0 then (0 : ℤ) else (A n k : ℤ))

theorem coeff_Fser_zero (n : ℕ) : coeff 0 (Fser n) = 0 := by
  unfold Fser
  rw [coeff_mk, if_pos rfl]

theorem coeff_Fser_succ (n k : ℕ) : coeff (k + 1) (Fser n) = (A n (k + 1) : ℤ) := by
  unfold Fser
  rw [coeff_mk, if_neg (Nat.succ_ne_zero k)]

theorem coeff_one_zero : coeff 0 (1 : ℤ⟦X⟧) = 1 := by
  rw [coeff_one, if_pos rfl]

theorem coeff_one_succ (x : ℕ) : coeff (x + 1) (1 : ℤ⟦X⟧) = 0 := by
  rw [coeff_one, if_neg (Nat.succ_ne_zero x)]

theorem part2 (n : ℕ) (hn : 1 ≤ n) :
    (1 - X) * (1 - 3 * X) * Fser n =
      X * (((A265100 (2 * n - 1) : ℤ) : ℤ⟦X⟧) -
        (((A265100 (2 * n - 1) : ℤ) : ℤ⟦X⟧) + 1) * X) := by
  have hc0 : A265100 (2 * n - 1) = A n 1 := by
    show 9 * A005836 (2 * n - 1) + 5 = 5 + 9 * A005836 (2 ^ (1 - 1) * (2 * n - 1))
    rw [Nat.sub_self, pow_zero, one_mul]
    omega
  have hc : (A265100 (2 * n - 1) : ℤ) = (A n 1 : ℤ) := by rw [hc0]
  have h : ∀ k : ℕ, 1 ≤ k → (2 : ℤ) * (A n k : ℤ) = (A055246 n : ℤ) * 3 ^ (k + 1) + 1 := by
    intro k hk
    exact_mod_cast part1 n hn k hk
  have eL : (1 - X) * (1 - 3 * X) * Fser n
      = Fser n - (4 : ℕ) • (Fser n * X) + (3 : ℕ) • (Fser n * X * X) := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have eR : X * (((A265100 (2 * n - 1) : ℤ) : ℤ⟦X⟧) -
        (((A265100 (2 * n - 1) : ℤ) : ℤ⟦X⟧) + 1) * X)
      = (A265100 (2 * n - 1) : ℤ) • ((1 : ℤ⟦X⟧) * X)
        - ((A265100 (2 * n - 1) : ℤ) + 1) • ((1 : ℤ⟦X⟧) * X * X) := by
    simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one]
    ring
  rw [eL, eR]
  ext k
  simp only [map_add, map_sub, map_nsmul, map_zsmul]
  rcases k with _ | _ | _ | m
  · simp only [coeff_zero_mul_X, coeff_Fser_zero, smul_zero, sub_zero, add_zero]
  · simp only [coeff_succ_mul_X, coeff_zero_mul_X, coeff_Fser_zero, coeff_Fser_succ,
      coeff_one_zero, smul_zero, sub_zero, add_zero, smul_eq_mul, mul_one]
    exact hc.symm
  · have h1 := h 1 le_rfl
    have h2 := h 2 (by norm_num)
    norm_num at h1 h2
    simp only [coeff_succ_mul_X, coeff_Fser_zero, coeff_Fser_succ,
      coeff_one_zero, coeff_one_succ, smul_zero, add_zero, smul_eq_mul, mul_one,
      nsmul_eq_mul, Nat.cast_ofNat]
    rw [hc]
    linarith
  · have h1 := h (m + 1) (by omega)
    have h2 := h (m + 1 + 1) (by omega)
    have h3 := h (m + 1 + 1 + 1) (by omega)
    have p3 : (3 : ℤ) ^ (m + 1 + 1 + 1) = 3 * 3 ^ (m + 1 + 1) := by ring
    have p4 : (3 : ℤ) ^ (m + 1 + 1 + 1 + 1) = 9 * 3 ^ (m + 1 + 1) := by ring
    rw [p3] at h2
    rw [p4] at h3
    simp only [coeff_succ_mul_X, coeff_Fser_succ, coeff_one_succ,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    linarith

theorem main' : 
    (∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k → 2 * A n k = A055246 n * 3 ^ (k + 1) + 1) ∧
    (∀ n : ℕ, 1 ≤ n →
      (1 - X) * (1 - 3 * X) * PowerSeries.mk (fun k => if k = 0 then (0 : ℤ) else (A n k : ℤ)) =
        X * (((A265100 (2 * n - 1) : ℤ) : ℤ⟦X⟧) -
          (((A265100 (2 * n - 1) : ℤ) : ℤ⟦X⟧) + 1) * X))
    := by
  exact ⟨part1, part2⟩

end OMA.OEISA265159C2

theorem OMA.solution : type_of% @OMA.S_oeis_a265159_c2.main := by
  exact OMA.OEISA265159C2.main'
