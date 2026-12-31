import OMAStatements.S_oeis_a197184
import Mathlib

namespace A197184Proof
open Polynomial

theorem coeffL (p : ℚ[X]) (k : ℕ) :
    ((X + 2) * p - p.comp (X - 1)).coeff (k + 1)
      = p.coeff k + 2 * p.coeff (k + 1) - (p.comp (X - 1)).coeff (k + 1) := by
  have h2 : (2 : ℚ[X]) * p = C 2 * p := by rw [(map_ofNat C 2 : (C 2 : ℚ[X]) = 2)]
  rw [coeff_sub, add_mul, coeff_add, coeff_X_mul, h2, coeff_C_mul]

theorem compcoeff (p : ℚ[X]) (k N : ℕ) (hN : 0 < N) (h : p.natDegree < k + N) :
    (p.comp (X - 1)).coeff k
      = ∑ i ∈ Finset.range N, ((i + k).choose k : ℚ) * p.coeff (i + k) * (-1) ^ i := by
  have hx : (X - 1 : ℚ[X]) = X + C (-1) := by simp [sub_eq_add_neg]
  rw [hx, ← taylor_apply, taylor_coeff, eval_eq_sum_range' (n := N)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [hasseDeriv_coeff]
  · have := natDegree_hasseDeriv_le p k
    omega

/-- The coefficient of x^(k+1) of the identity, with five terms of the shift expanded. -/
theorem eqn (p : ℚ[X]) (a : ℚ) (n : ℕ)
    (h : (X + 2) * p - p.comp (X - 1) = X ^ n - C a) (k : ℕ) (hk : p.natDegree < k + 6) :
    p.coeff k + 2 * p.coeff (k + 1)
      - (p.coeff (k + 1) - ((k : ℚ) + 2) * p.coeff (k + 2)
          + ((k : ℚ) + 2) * (k + 3) / 2 * p.coeff (k + 3)
          - ((k : ℚ) + 2) * (k + 3) * (k + 4) / 6 * p.coeff (k + 4)
          + ((k : ℚ) + 2) * (k + 3) * (k + 4) * (k + 5) / 24 * p.coeff (k + 5))
      = if k + 1 = n then 1 else 0 := by
  have e := coeffL p k
  rw [h, compcoeff p (k + 1) 5 (by omega) (by omega)] at e
  have r : (X ^ n - C a : ℚ[X]).coeff (k + 1) = if k + 1 = n then 1 else 0 := by
    simp [coeff_X_pow]
  rw [r] at e
  rw [e]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have f (j : ℕ) : ((j+(k+1)).choose (k+1) : ℚ) =
      ((k+2).ascFactorial j : ℚ) / (j.factorial : ℚ) := by
    rw [Nat.add_comm j, Nat.choose_symm_add, Nat.ascFactorial_eq_factorial_mul_choose (k+1) j]
    push_cast
    field_simp
  simp only [f]
  norm_num [Nat.factorial, Nat.ascFactorial_succ, Nat.add_comm _ (k+1)]
  ring_nf

theorem deg_lt (p : ℚ[X]) (a : ℚ) (n : ℕ) (hn : 1 ≤ n)
    (h : (X + 2) * p - p.comp (X - 1) = X ^ n - C a) : p.natDegree < n := by
  by_contra hc
  have hd : n ≤ p.natDegree := by omega
  have hp : p ≠ 0 := by
    rintro rfl
    simp at hd
    omega
  have e := coeffL p p.natDegree
  have r : (X ^ n - C a : ℚ[X]).coeff (p.natDegree + 1) = 0 := by
    have : ¬ (p.natDegree + 1 = n) := by omega
    simp [coeff_X_pow, this]
  have c0 : (p.comp (X - 1)).coeff (p.natDegree + 1) = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    have h1 := natDegree_comp_le (p := p) (q := (X - 1 : ℚ[X]))
    have h2 : (X - 1 : ℚ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℚ)
    rw [h2] at h1
    omega
  have c1 : p.coeff (p.natDegree + 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  rw [h, r, c0, c1] at e
  have : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  apply this
  rw [leadingCoeff]
  linarith

theorem exists_aux : ∀ d : ℕ, ∀ q : ℚ[X], q.natDegree ≤ d →
    ∃ (p : ℚ[X]) (a : ℚ), (X + 2) * p - p.comp (X - 1) = q - C a := by
  intro d
  induction d with
  | zero =>
    intro q hq
    refine ⟨0, q.coeff 0, ?_⟩
    have := eq_C_of_natDegree_le_zero hq
    simp
    rw [← this]
    simp
  | succ d ih =>
    intro q hq
    set w : ℚ[X] := (X + 2) * X ^ d - (X ^ d : ℚ[X]).comp (X - 1) with hw
    have hwc : w.coeff (d + 1) = 1 := by
      rw [hw, coeffL]
      simp only [pow_comp, X_comp]
      have hd : ((X-1 : ℚ[X])^d).natDegree ≤ d := by compute_degree
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd (Nat.lt_succ_self d))]
      simp [coeff_X_pow]
    have hwd : w.natDegree ≤ d + 1 := by
      rw [hw,pow_comp,X_comp]
      compute_degree <;> omega
    have hq' : (q - C (q.coeff (d + 1)) * w).natDegree ≤ d := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [coeff_sub, coeff_C_mul]
      rcases Nat.lt_or_ge (d + 1) N with h1 | h1
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h1),
          coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hwd h1)]
        simp
      · have : N = d + 1 := by omega
        subst this
        rw [hwc]; ring
    obtain ⟨p1, a, h1⟩ := ih _ hq'
    refine ⟨p1 + C (q.coeff (d + 1)) * X ^ d, a, ?_⟩
    simp only [add_comp,mul_comp,C_comp]
    rw [hw] at h1
    linear_combination h1

theorem div2 (m : ℕ) : (((m * (m + 5) / 2 : ℕ) : ℚ)) = (m : ℚ) * (m + 5) / 2 := by
  have e : 2 ∣ m * (m + 5) := by
    rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
    · exact dvd_mul_of_dvd_left (dvd_mul_right 2 r) _
    · exact dvd_mul_of_dvd_right (by omega) _
  rw [Nat.cast_div e (by norm_num : (2 : ℚ) ≠ 0)]
  push_cast
  rfl

end A197184Proof

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_oeis_a197184.main := by
  intro n hn
  refine ⟨?_, ?_⟩
  · exact A197184Proof.exists_aux n (X ^ n) (by rw [natDegree_X_pow])
  intro p a h
  have hd := A197184Proof.deg_lt p a n hn h
  have hz : ∀ i, n ≤ i → p.coeff i = 0 := fun i hi =>
    coeff_eq_zero_of_natDegree_lt (by omega)
  have E := A197184Proof.eqn p a n h
  have h1 : p.coeff (n - 1) = 1 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
    have e := E m (by omega)
    simp (disch := omega) only [if_pos,if_neg,hz,Nat.reduceSubDiff] at e ⊢
    push_cast at e ⊢
    linear_combination e
  have h2 : 2 ≤ n → p.coeff (n - 2) = -1 := by
    intro hn2
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn2
    have e := E m (by omega)
    simp only [Nat.reduceSubDiff] at h1
    simp (disch := omega) only [if_neg,hz,Nat.reduceSubDiff,h1] at e ⊢
    linear_combination e
  have h3 : 3 ≤ n → p.coeff (n - 3) = -((n : ℚ) - 2) := by
    intro hn3
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn3
    have e := E m (by omega)
    simp only [Nat.reduceSubDiff] at h1 h2
    simp (disch := omega) only [if_neg,hz,Nat.reduceSubDiff,h1,h2] at e ⊢
    push_cast at e ⊢
    linear_combination e
  have h4 : 4 ≤ n → p.coeff (n - 4) = (OMA.S_oeis_a197184.A055998 (n - 2) : ℚ) := by
    intro hn4
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn4
    have e := E m (by omega)
    simp only [Nat.reduceSubDiff] at h1 h2 h3
    simp (disch := omega) only [if_neg,hz,Nat.reduceSubDiff,h1,h2,h3,OMA.S_oeis_a197184.A055998,A197184Proof.div2] at e ⊢
    push_cast at e ⊢
    linear_combination e
  have h5 : 5 ≤ n → p.coeff (n - 5) = -((n : ℚ) - 2) * ((n : ℚ) ^ 2 - 4 * n + 21) / 6 := by
    intro hn5
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn5
    have e := E m (by omega)
    simp only [Nat.reduceSubDiff] at h1 h2 h3 h4
    simp (disch := omega) only [if_neg,hz,Nat.reduceSubDiff,h1,h2,h3,h4,OMA.S_oeis_a197184.A055998,A197184Proof.div2] at e ⊢
    push_cast at e ⊢
    linear_combination e
  have h6 : 6 ≤ n →
      p.coeff (n - 6) = ((n : ℚ) - 5) * ((n : ℚ) - 2) * ((n : ℚ) ^ 2 - 19 * n - 24) / 24 := by
    intro hn6
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn6
    have e := E m (by omega)
    simp only [Nat.reduceSubDiff] at h1 h2 h3 h4 h5
    simp (disch := omega) only [if_neg,Nat.reduceSubDiff,h1,h2,h3,h4,h5,OMA.S_oeis_a197184.A055998,A197184Proof.div2] at e ⊢
    push_cast at e ⊢
    linear_combination e
  exact ⟨hd, h1, h2, h3, h4, h5, h6⟩
