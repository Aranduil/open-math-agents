import OMAStatements.S_mo_360945_c2
import Mathlib

namespace OMA.P360945c2

open Polynomial

abbrev K := GaloisField 2 10

theorem two_K : (2 : K) = 0 := CharTwo.two_eq_zero

theorem card_K : Nat.card K = 2 ^ 10 := GaloisField.card 2 10 (by norm_num)

theorem two_poly : (2 : K[X]) = 0 := by
  have h := map_ofNat (C : K →+* K[X]) 2
  rw [two_K, C_0] at h
  exact h.symm

theorem step (P Y S S' Cc E : K[X]) (h : P ∣ Y - S) (e : S ^ 2 = S' + P * Cc + 2 * E) :
    P ∣ Y ^ 2 - S' := by
  have e2 : Y ^ 2 - S' = (Y - S) * (Y + S) + P * Cc := by
    have := two_poly
    linear_combination e + E * this
  rw [e2]
  exact dvd_add (Dvd.dvd.mul_right h _) (dvd_mul_right _ _)

/-- The polynomial X^10 + X^3 + 1 divides X^1024 - X over K. -/
theorem dvd_frob : (X ^ 10 + X ^ 3 + 1 : K[X]) ∣ X ^ 1024 - X := by
  have h0 : (X ^ 10 + X ^ 3 + 1 : K[X]) ∣ X - X := by simp
  have h1 : (X ^ 10 + X ^ 3 + 1 : K[X]) ∣ X ^ 2 - (X^2) := by
    have := step (X ^ 10 + X ^ 3 + 1) (X) (X) (X^2)
      (0) (0) h0 (by ring)
    exact this
  have h2 : (X ^ 10 + X ^ 3 + 1 : K[X]) ∣ X ^ 4 - (X^4) := by
    have := step (X ^ 10 + X ^ 3 + 1) (X ^ 2) (X^2) (X^4)
      (0) (0) h1 (by ring)
    have e : ((X : K[X]) ^ 2) ^ 2 = X ^ 4 := by ring
    rwa [e] at this
  have h3 : (X ^ 10 + X ^ 3 + 1 : K[X]) ∣ X ^ 8 - (X^8) := by
    have := step (X ^ 10 + X ^ 3 + 1) (X ^ 4) (X^4) (X^8)
      (0) (0) h2 (by ring)
    have e : ((X : K[X]) ^ 4) ^ 2 = X ^ 8 := by ring
    rwa [e] at this
  have h4 : (X ^ 10 + X ^ 3 + 1 : K[X]) ∣ X ^ 16 - (X^6 + X^9) := by
    have := step (X ^ 10 + X ^ 3 + 1) (X ^ 8) (X^8) (X^6 + X^9)
      (X^6) ((-1)*X^6 + (-1)*X^9) h3 (by ring)
    have e : ((X : K[X]) ^ 8) ^ 2 = X ^ 16 := by ring
    rwa [e] at this
  have h5 : (X ^ 10 + X ^ 3 + 1 : K[X]) ∣ X ^ 32 - (X + X^2 + X^4 + X^5 + X^8) := by
    have := step (X ^ 10 + X ^ 3 + 1) (X ^ 16) (X^6 + X^9) (X + X^2 + X^4 + X^5 + X^8)
      ((-1)*X + X^2 + 2*X^5 + X^8) ((-1)*X^2 + (-2)*X^5 + (-2)*X^8) h4 (by ring)
    have e : ((X : K[X]) ^ 16) ^ 2 = X ^ 32 := by ring
    rwa [e] at this
  have h6 : (X ^ 10 + X ^ 3 + 1 : K[X]) ∣ X ^ 64 - (1 + X^2 + X^3 + X^4 + X^6 + X^8 + X^9) := by
    have := step (X ^ 10 + X ^ 3 + 1) (X ^ 32) (X + X^2 + X^4 + X^5 + X^8) (1 + X^2 + X^3 + X^4 + X^6 + X^8 + X^9)
      (3 + 2*X^2 + 2*X^3 + X^6) ((-2) + (-1)*X^2 + (-2)*X^3 + X^7 + X^9) h5 (by ring)
    have e : ((X : K[X]) ^ 32) ^ 2 = X ^ 64 := by ring
    rwa [e] at this
  have h7 : (X ^ 10 + X ^ 3 + 1 : K[X]) ∣ X ^ 128 - (1 + X + X^2 + X^5 + X^9) := by
    have := step (X ^ 10 + X ^ 3 + 1) (X ^ 64) (1 + X^2 + X^3 + X^4 + X^6 + X^8 + X^9) (1 + X + X^2 + X^5 + X^9)
      (2 + 3*X + 5*X^2 + 2*X^3 + 2*X^4 + 2*X^5 + X^6 + 2*X^7 + X^8) ((-1) + (-2)*X + (-2)*X^2 + (-1)*X^3 + (-1)*X^4 + (-3)*X^5 + X^6 + (-1)*X^7 + X^8 + X^9) h6 (by ring)
    have e : ((X : K[X]) ^ 64) ^ 2 = X ^ 128 := by ring
    rwa [e] at this
  have h8 : (X ^ 10 + X ^ 3 + 1 : K[X]) ∣ X ^ 256 - (X + X^2 + X^3 + X^8) := by
    have := step (X ^ 10 + X ^ 3 + 1) (X ^ 128) (1 + X + X^2 + X^5 + X^9) (X + X^2 + X^3 + X^8)
      (3 + X + 2*X^4 + X^8) ((-1) + X^2 + (-1)*X^3 + (-1)*X^4 + X^5 + X^6 + (-1)*X^8 + X^9) h7 (by ring)
    have e : ((X : K[X]) ^ 128) ^ 2 = X ^ 256 := by ring
    rwa [e] at this
  have h9 : (X ^ 10 + X ^ 3 + 1 : K[X]) ∣ X ^ 512 - (X^2 + X^4 + X^9) := by
    have := step (X ^ 10 + X ^ 3 + 1) (X ^ 256) (X + X^2 + X^3 + X^8) (X^2 + X^4 + X^9)
      (2 + 2*X + X^6) ((-1) + (-1)*X + X^5) h8 (by ring)
    have e : ((X : K[X]) ^ 256) ^ 2 = X ^ 512 := by ring
    rwa [e] at this
  have h10 : (X ^ 10 + X ^ 3 + 1 : K[X]) ∣ X ^ 1024 - (X) := by
    have := step (X ^ 10 + X ^ 3 + 1) (X ^ 512) (X^2 + X^4 + X^9) (X)
      (X + 2*X^3 + X^8) ((-1)*X + (-1)*X^3) h9 (by ring)
    have e : ((X : K[X]) ^ 512) ^ 2 = X ^ 1024 := by ring
    rwa [e] at this
  exact h10

theorem exists_root : ∃ r : K, r ^ 10 + r ^ 3 + 1 = 0 := by
  have : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = 1024 := by
    rw [← Nat.card_eq_fintype_card, card_K]
    norm_num
  obtain ⟨R, hR⟩ := dvd_frob
  have hdQ : (X ^ 1024 - X : K[X]).natDegree = 1024 :=
    FiniteField.X_pow_card_sub_X_natDegree_eq K (by norm_num)
  have hQ0 : (X ^ 1024 - X : K[X]) ≠ 0 := by
    intro h
    rw [h] at hdQ
    simp at hdQ
  have hPR0 : (X ^ 10 + X ^ 3 + 1 : K[X]) * R ≠ 0 := by rwa [← hR]
  have hP0 : (X ^ 10 + X ^ 3 + 1 : K[X]) ≠ 0 := left_ne_zero_of_mul hPR0
  have hR0 : R ≠ 0 := right_ne_zero_of_mul hPR0
  have hdP : (X ^ 10 + X ^ 3 + 1 : K[X]).natDegree = 10 := by compute_degree!
  have hdR : R.natDegree = 1014 := by
    have := natDegree_mul hP0 hR0
    rw [← hR, hdQ, hdP] at this
    omega
  have hroots : (X ^ 1024 - X : K[X]).roots = Finset.univ.val := by
    have := FiniteField.roots_X_pow_card_sub_X K
    rwa [hcard] at this
  have hc : Multiset.card (X ^ 1024 - X : K[X]).roots = 1024 := by
    rw [hroots]
    simpa using hcard
  rw [hR, roots_mul hPR0, Multiset.card_add] at hc
  have hRc := card_roots' R
  rw [hdR] at hRc
  have hpos : 0 < Multiset.card (X ^ 10 + X ^ 3 + 1 : K[X]).roots := by omega
  obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  refine ⟨r, ?_⟩
  have := (mem_roots hP0).mp hr
  simpa [IsRoot] using this

/-- If X^2 + a X + 1 has a root in K and a c = 1, then the absolute trace of c^2 vanishes. -/
theorem trace_zero (a c z : K) (hac : a * c = 1) (hz : z ^ 2 + a * z + 1 = 0) :
    ∑ i ∈ Finset.range 10, (c ^ 2) ^ (2 ^ i) = 0 := by
  have h2 := two_K
  have hu2 : (z * c) ^ 2 = z * c + c ^ 2 := by
    linear_combination c ^ 2 * hz - z * c * hac - (z * c + c ^ 2) * h2
  have key : ∀ j : ℕ, (z * c) ^ (2 ^ j) = z * c + ∑ i ∈ Finset.range j, (c ^ 2) ^ (2 ^ i) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hsq : (∑ i ∈ Finset.range j, (c ^ 2) ^ (2 ^ i)) ^ 2 =
          ∑ i ∈ Finset.range j, (c ^ 2) ^ (2 ^ (i + 1)) := by
        have := map_sum (frobenius K 2) (fun i => (c ^ 2) ^ (2 ^ i)) (Finset.range j)
        simp only [frobenius_def] at this
        rw [this]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← pow_mul, ← pow_succ]
      rw [pow_succ, pow_mul, ih, Finset.sum_range_succ', ← hsq]
      simp only [pow_zero, pow_one]
      linear_combination hu2 + (z * c * ∑ i ∈ Finset.range j, (c ^ 2) ^ (2 ^ i)) * h2
  have : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = 2 ^ 10 := by
    rw [← Nat.card_eq_fintype_card, card_K]
  have hfr := FiniteField.pow_card (z * c)
  rw [hcard, key 10] at hfr
  linear_combination hfr

theorem irr_of_no_root (a : K) (h : ∀ z : K, z ^ 2 + a * z + 1 ≠ 0) :
    Irreducible (X ^ 2 + C a * X + 1 : K[X]) := by
  have hd : (X ^ 2 + C a * X + 1 : K[X]).natDegree = 2 := by compute_degree!
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [hd]) (by rw [hd]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun z hz => ?_
  have hz' := (mem_roots'.mp hz).2
  simp only [IsRoot, eval_add, eval_pow, eval_X, eval_mul, eval_C, eval_one] at hz'
  exact h z hz'

open OMA.S_mo_360945_c2 in
theorem period (a₁ a₂ : K) (hw : a₁ ^ 2 + a₁ + 1 = 0) (k : ℕ) :
    seq a₁ a₂ (k + 5) = seq a₁ a₂ k ∧ seq a₁ a₂ (k + 6) = seq a₁ a₂ (k + 1) := by
  have h2 := two_K
  induction k with
  | zero =>
    constructor
    · simp only [seq]
      linear_combination (a₂*a₁^2 - a₂*a₁ + 3*a₂ + a₁^2 - a₁ + 2) * hw + (-a₂*a₁ - a₂ - a₁ - 1) * h2
    · simp only [seq]
      linear_combination (a₂*a₁^3 - a₂*a₁^2 + 4*a₂*a₁ - 3*a₂ + a₁^3 - a₁^2 + 3*a₁ - 2) * hw + (a₂*a₁ + a₂ + 1) * h2
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have e1 : seq a₁ a₂ (k + 1 + 6) = a₁ * seq a₁ a₂ (k + 6) + seq a₁ a₂ (k + 5) := rfl
    have e2 : seq a₁ a₂ (k + 1 + 1) = a₁ * seq a₁ a₂ (k + 1) + seq a₁ a₂ k := rfl
    rw [e1, e2, ih.1, ih.2]

open OMA.S_mo_360945_c2 in
theorem seq_mod (a₁ a₂ : K) (hw : a₁ ^ 2 + a₁ + 1 = 0) (k : ℕ) :
    seq a₁ a₂ k = seq a₁ a₂ (k % 5) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k < 5
    · rw [Nat.mod_eq_of_lt hk]
    · have e : k = (k - 5) + 5 := by omega
      rw [e, (period a₁ a₂ hw (k - 5)).1, ih (k - 5) (by omega)]
      congr 1
      omega


section values

variable (r : K) (hr : r ^ 10 + r ^ 3 + 1 = 0)
include hr

theorem hw : (r^2 + r^3 + r^5 + r^6 + r^7) ^ 2 + (r^2 + r^3 + r^5 + r^6 + r^7) + 1 = 0 := by
  have h2 := two_K
  linear_combination (3 + 2*r + 3*r^2 + 2*r^3 + r^4) * hr + ((-1) + (-1)*r + (-1)*r^2 + (-2)*r^3 + (-1)*r^4 + r^7 + 2*r^8 + 2*r^9) * h2

theorem val0 : OMA.S_mo_360945_c2.seq (r^2 + r^3 + r^5 + r^6 + r^7) (r + r^5) 0 = r^2 + r^3 + r^5 + r^6 + r^7 := by
  have h2 := two_K
  simp only [OMA.S_mo_360945_c2.seq]

theorem noroot0 (z : K) : z ^ 2 + (r^2 + r^3 + r^5 + r^6 + r^7) * z + 1 ≠ 0 := by
  have h2 := two_K
  intro hz
  have hac : (r^2 + r^3 + r^5 + r^6 + r^7) * (1 + r^2 + r^3 + r^5 + r^6 + r^7) = 1 := by
    linear_combination (3 + 2*r + 3*r^2 + 2*r^3 + r^4) * hr + ((-2) + (-1)*r + (-1)*r^2 + (-2)*r^3 + (-1)*r^4 + r^7 + 2*r^8 + 2*r^9) * h2
  have htr := trace_zero (r^2 + r^3 + r^5 + r^6 + r^7) (1 + r^2 + r^3 + r^5 + r^6 + r^7) z hac hz
  have hb0 : ((1 + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 0) = r^2 + r^3 + r^5 + r^6 + r^7 := by
    linear_combination (3 + 2*r + 3*r^2 + 2*r^3 + r^4) * hr + ((-1) + (-1)*r + (-1)*r^2 + (-2)*r^3 + (-1)*r^4 + r^7 + 2*r^8 + 2*r^9) * h2
  have hb1 : ((1 + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 1) = 1 + r^2 + r^3 + r^5 + r^6 + r^7 := by
    have e : ((1 + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 1) = (((1 + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 0)) ^ 2 := by
      rw [show (2 : ℕ) ^ 1 = 2 ^ 0 * 2 by norm_num, pow_mul]
    rw [e, hb0]
    linear_combination (3 + 2*r + 3*r^2 + 2*r^3 + r^4) * hr + ((-2) + (-1)*r + (-2)*r^2 + (-3)*r^3 + (-1)*r^4 + (-1)*r^5 + (-1)*r^6 + 2*r^8 + 2*r^9) * h2
  have hb2 : ((1 + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 2) = r^2 + r^3 + r^5 + r^6 + r^7 := by
    have e : ((1 + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 2) = (((1 + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 1)) ^ 2 := by
      rw [show (2 : ℕ) ^ 2 = 2 ^ 1 * 2 by norm_num, pow_mul]
    rw [e, hb1]
    linear_combination (3 + 2*r + 3*r^2 + 2*r^3 + r^4) * hr + ((-1) + (-1)*r + (-1)*r^2 + (-2)*r^3 + (-1)*r^4 + r^7 + 2*r^8 + 2*r^9) * h2
  have hb3 : ((1 + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 3) = 1 + r^2 + r^3 + r^5 + r^6 + r^7 := by
    have e : ((1 + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 3) = (((1 + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 2)) ^ 2 := by
      rw [show (2 : ℕ) ^ 3 = 2 ^ 2 * 2 by norm_num, pow_mul]
    rw [e, hb2]
    linear_combination (3 + 2*r + 3*r^2 + 2*r^3 + r^4) * hr + ((-2) + (-1)*r + (-2)*r^2 + (-3)*r^3 + (-1)*r^4 + (-1)*r^5 + (-1)*r^6 + 2*r^8 + 2*r^9) * h2
  have hb4 : ((1 + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 4) = r^2 + r^3 + r^5 + r^6 + r^7 := by
    have e : ((1 + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 4) = (((1 + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 3)) ^ 2 := by
      rw [show (2 : ℕ) ^ 4 = 2 ^ 3 * 2 by norm_num, pow_mul]
    rw [e, hb3]
    linear_combination (3 + 2*r + 3*r^2 + 2*r^3 + r^4) * hr + ((-1) + (-1)*r + (-1)*r^2 + (-2)*r^3 + (-1)*r^4 + r^7 + 2*r^8 + 2*r^9) * h2
  have hb5 : ((1 + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 5) = 1 + r^2 + r^3 + r^5 + r^6 + r^7 := by
    have e : ((1 + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 5) = (((1 + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 4)) ^ 2 := by
      rw [show (2 : ℕ) ^ 5 = 2 ^ 4 * 2 by norm_num, pow_mul]
    rw [e, hb4]
    linear_combination (3 + 2*r + 3*r^2 + 2*r^3 + r^4) * hr + ((-2) + (-1)*r + (-2)*r^2 + (-3)*r^3 + (-1)*r^4 + (-1)*r^5 + (-1)*r^6 + 2*r^8 + 2*r^9) * h2
  have hb6 : ((1 + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 6) = r^2 + r^3 + r^5 + r^6 + r^7 := by
    have e : ((1 + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 6) = (((1 + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 5)) ^ 2 := by
      rw [show (2 : ℕ) ^ 6 = 2 ^ 5 * 2 by norm_num, pow_mul]
    rw [e, hb5]
    linear_combination (3 + 2*r + 3*r^2 + 2*r^3 + r^4) * hr + ((-1) + (-1)*r + (-1)*r^2 + (-2)*r^3 + (-1)*r^4 + r^7 + 2*r^8 + 2*r^9) * h2
  have hb7 : ((1 + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 7) = 1 + r^2 + r^3 + r^5 + r^6 + r^7 := by
    have e : ((1 + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 7) = (((1 + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 6)) ^ 2 := by
      rw [show (2 : ℕ) ^ 7 = 2 ^ 6 * 2 by norm_num, pow_mul]
    rw [e, hb6]
    linear_combination (3 + 2*r + 3*r^2 + 2*r^3 + r^4) * hr + ((-2) + (-1)*r + (-2)*r^2 + (-3)*r^3 + (-1)*r^4 + (-1)*r^5 + (-1)*r^6 + 2*r^8 + 2*r^9) * h2
  have hb8 : ((1 + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 8) = r^2 + r^3 + r^5 + r^6 + r^7 := by
    have e : ((1 + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 8) = (((1 + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 7)) ^ 2 := by
      rw [show (2 : ℕ) ^ 8 = 2 ^ 7 * 2 by norm_num, pow_mul]
    rw [e, hb7]
    linear_combination (3 + 2*r + 3*r^2 + 2*r^3 + r^4) * hr + ((-1) + (-1)*r + (-1)*r^2 + (-2)*r^3 + (-1)*r^4 + r^7 + 2*r^8 + 2*r^9) * h2
  have hb9 : ((1 + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 9) = 1 + r^2 + r^3 + r^5 + r^6 + r^7 := by
    have e : ((1 + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 9) = (((1 + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 8)) ^ 2 := by
      rw [show (2 : ℕ) ^ 9 = 2 ^ 8 * 2 by norm_num, pow_mul]
    rw [e, hb8]
    linear_combination (3 + 2*r + 3*r^2 + 2*r^3 + r^4) * hr + ((-2) + (-1)*r + (-2)*r^2 + (-3)*r^3 + (-1)*r^4 + (-1)*r^5 + (-1)*r^6 + 2*r^8 + 2*r^9) * h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at htr
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9] at htr
  have : (1 : K) = 0 := by
    linear_combination htr - (2 + 5*r^2 + 5*r^3 + 5*r^5 + 5*r^6 + 5*r^7) * h2
  exact one_ne_zero this

theorem val1 : OMA.S_mo_360945_c2.seq (r^2 + r^3 + r^5 + r^6 + r^7) (r + r^5) 1 = r + r^5 := by
  have h2 := two_K
  simp only [OMA.S_mo_360945_c2.seq]

theorem noroot1 (z : K) : z ^ 2 + (r + r^5) * z + 1 ≠ 0 := by
  have h2 := two_K
  intro hz
  have hac : (r + r^5) * (1 + r + r^2 + r^3 + r^5 + r^6 + r^7) = 1 := by
    linear_combination (1 + r + r^2) * hr + ((-1) + r^6 + r^7 + r^8) * h2
  have htr := trace_zero (r + r^5) (1 + r + r^2 + r^3 + r^5 + r^6 + r^7) z hac hz
  have hb0 : ((1 + r + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 0) = r^3 + r^5 + r^6 + r^7 := by
    linear_combination (3 + 2*r + 3*r^2 + 2*r^3 + r^4) * hr + ((-1) + (-1)*r^3 + r^6 + 2*r^7 + 3*r^8 + 2*r^9) * h2
  have hb1 : ((1 + r + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 1) = 1 + r^2 + r^3 + r^4 + r^5 + r^6 + r^7 := by
    have e : ((1 + r + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 1) = (((1 + r + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 0)) ^ 2 := by
      rw [show (2 : ℕ) ^ 1 = 2 ^ 0 * 2 by norm_num, pow_mul]
    rw [e, hb0]
    linear_combination (3 + 2*r + 3*r^2 + 2*r^3 + r^4) * hr + ((-2) + (-1)*r + (-2)*r^2 + (-3)*r^3 + (-2)*r^4 + (-2)*r^5 + (-1)*r^6 + (-1)*r^7 + r^8 + r^9) * h2
  have hb2 : ((1 + r + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 2) = r^2 + r^3 + r^5 + r^6 + r^7 + r^8 := by
    have e : ((1 + r + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 2) = (((1 + r + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 1)) ^ 2 := by
      rw [show (2 : ℕ) ^ 2 = 2 ^ 1 * 2 by norm_num, pow_mul]
    rw [e, hb1]
    linear_combination (5 + 4*r + 3*r^2 + 2*r^3 + r^4) * hr + ((-2) + (-2)*r + (-1)*r^2 + (-3)*r^3 + (-1)*r^4 + r^6 + 2*r^7 + 2*r^8 + 3*r^9) * h2
  have hb3 : ((1 + r + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 3) = 1 + r^2 + r^3 + r^5 + r^7 + r^9 := by
    have e : ((1 + r + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 3) = (((1 + r + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 2)) ^ 2 := by
      rw [show (2 : ℕ) ^ 3 = 2 ^ 2 * 2 by norm_num, pow_mul]
    rw [e, hb2]
    linear_combination (5 + 4*r + 3*r^2 + 4*r^3 + 3*r^4 + 2*r^5 + r^6) * hr + ((-3) + (-2)*r + (-2)*r^2 + (-5)*r^3 + (-3)*r^4 + (-2)*r^5 + (-2)*r^6 + (-1)*r^7 + r^8 + r^9) * h2
  have hb4 : ((1 + r + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 4) = r + r^3 + r^4 + r^6 + r^7 + r^8 := by
    have e : ((1 + r + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 4) = (((1 + r + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 3)) ^ 2 := by
      rw [show (2 : ℕ) ^ 4 = 2 ^ 3 * 2 by norm_num, pow_mul]
    rw [e, hb3]
    linear_combination (3 + r + 4*r^2 + 3*r^4 + 2*r^6 + r^8) * hr + ((-1) + (-1)*r + (-1)*r^2 + (-1)*r^3 + (-2)*r^4 + (-1)*r^6 + r^9) * h2
  have hb5 : ((1 + r + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 5) = r^4 + r^5 + r^7 + r^8 + r^9 := by
    have e : ((1 + r + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 5) = (((1 + r + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 4)) ^ 2 := by
      rw [show (2 : ℕ) ^ 5 = 2 ^ 4 * 2 by norm_num, pow_mul]
    rw [e, hb4]
    linear_combination (4 + 4*r + 3*r^2 + 2*r^3 + 3*r^4 + 2*r^5 + r^6) * hr + ((-2) + (-2)*r + (-1)*r^2 + (-3)*r^3 + (-3)*r^4 + (-2)*r^5 + (-1)*r^6 + r^9) * h2
  have hb6 : ((1 + r + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 6) = 1 + r + r^3 + r^6 + r^7 + r^9 := by
    have e : ((1 + r + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 6) = (((1 + r + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 5)) ^ 2 := by
      rw [show (2 : ℕ) ^ 6 = 2 ^ 5 * 2 by norm_num, pow_mul]
    rw [e, hb5]
    linear_combination ((-1) + r + 4*r^2 + 4*r^3 + 3*r^4 + 2*r^5 + 3*r^6 + 2*r^7 + r^8) * hr + ((-1)*r + (-2)*r^2 + (-2)*r^3 + (-2)*r^4 + (-3)*r^5 + (-4)*r^6 + (-3)*r^7 + (-1)*r^8 + (-1)*r^9) * h2
  have hb7 : ((1 + r + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 7) = 1 + r + r^5 + r^6 + r^7 + r^8 := by
    have e : ((1 + r + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 7) = (((1 + r + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 6)) ^ 2 := by
      rw [show (2 : ℕ) ^ 7 = 2 ^ 6 * 2 by norm_num, pow_mul]
    rw [e, hb6]
    linear_combination (4 + (-1)*r + 3*r^2 + 2*r^3 + r^4 + 2*r^5 + 2*r^6 + r^8) * hr + ((-2) + r + (-1)*r^2 + (-2)*r^3 + r^4 + (-3)*r^5 + (-1)*r^6 + r^7 + (-1)*r^8 + r^9) * h2
  have hb8 : ((1 + r + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 8) = r^3 + r^4 + r^5 + r^6 + r^7 + r^9 := by
    have e : ((1 + r + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 8) = (((1 + r + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 7)) ^ 2 := by
      rw [show (2 : ℕ) ^ 8 = 2 ^ 7 * 2 by norm_num, pow_mul]
    rw [e, hb7]
    linear_combination (1 + 2*r + 3*r^2 + 4*r^3 + 3*r^4 + 2*r^5 + r^6) * hr + ((-1)*r^2 + (-3)*r^3 + (-3)*r^4 + (-2)*r^5 + (-1)*r^6 + r^8) * h2
  have hb9 : ((1 + r + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 9) = 1 + r + r^2 + r^3 + r^5 + r^6 + r^7 := by
    have e : ((1 + r + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 9) = (((1 + r + r^2 + r^3 + r^5 + r^6 + r^7) ^ 2) ^ (2 ^ 8)) ^ 2 := by
      rw [show (2 : ℕ) ^ 9 = 2 ^ 8 * 2 by norm_num, pow_mul]
    rw [e, hb8]
    linear_combination (5 + 3*r + 5*r^2 + 4*r^3 + 3*r^4 + 2*r^5 + 2*r^6 + r^8) * hr + ((-3) + (-2)*r + (-3)*r^2 + (-5)*r^3 + (-3)*r^4 + (-4)*r^5 + (-3)*r^6 + (-1)*r^7 + r^9) * h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at htr
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9] at htr
  have : (1 : K) = 0 := by
    linear_combination htr - (2 + 2*r + 2*r^2 + 4*r^3 + 2*r^4 + 4*r^5 + 4*r^6 + 5*r^7 + 2*r^8 + 2*r^9) * h2
  exact one_ne_zero this

theorem val2 : OMA.S_mo_360945_c2.seq (r^2 + r^3 + r^5 + r^6 + r^7) (r + r^5) 2 = 1 + r + r^3 + r^7 := by
  have h2 := two_K
  simp only [OMA.S_mo_360945_c2.seq]
  linear_combination (1 + r + r^2) * hr + ((-1) + (-1)*r + r^6 + r^7 + r^8) * h2

theorem noroot2 (z : K) : z ^ 2 + (1 + r + r^3 + r^7) * z + 1 ≠ 0 := by
  have h2 := two_K
  intro hz
  have hac : (1 + r + r^3 + r^7) * (1 + r^5 + r^6 + r^7 + r^8 + r^9) = 1 := by
    linear_combination (2 + r + 2*r^2 + r^3 + r^4 + r^5 + r^6) * hr + ((-1) + (-1)*r^2 + (-1)*r^3 + (-1)*r^4 + (-1)*r^5 + r^7 + r^8 + r^9) * h2
  have htr := trace_zero (1 + r + r^3 + r^7) (1 + r^5 + r^6 + r^7 + r^8 + r^9) z hac hz
  have hb0 : ((1 + r^5 + r^6 + r^7 + r^8 + r^9) ^ 2) ^ (2 ^ 0) = r + r^2 + r^3 + r^5 + r^6 + r^7 + r^8 + r^9 := by
    linear_combination ((-1) + r + 3*r^2 + 4*r^3 + 5*r^4 + 4*r^5 + 3*r^6 + 2*r^7 + r^8) * hr + (1 + (-1)*r + (-2)*r^2 + (-2)*r^3 + (-3)*r^4 + (-3)*r^5 + (-3)*r^6 + (-3)*r^7 + (-2)*r^8 + (-1)*r^9) * h2
  have hb1 : ((1 + r^5 + r^6 + r^7 + r^8 + r^9) ^ 2) ^ (2 ^ 1) = 1 + r + r^3 + r^4 + r^5 + r^7 + r^8 + r^9 := by
    have e : ((1 + r^5 + r^6 + r^7 + r^8 + r^9) ^ 2) ^ (2 ^ 1) = (((1 + r^5 + r^6 + r^7 + r^8 + r^9) ^ 2) ^ (2 ^ 0)) ^ 2 := by
      rw [show (2 : ℕ) ^ 1 = 2 ^ 0 * 2 by norm_num, pow_mul]
    rw [e, hb0]
    linear_combination (5 + 5*r + 5*r^2 + 4*r^3 + 5*r^4 + 4*r^5 + 3*r^6 + 2*r^7 + r^8) * hr + ((-3) + (-3)*r + (-2)*r^2 + (-4)*r^3 + (-4)*r^4 + (-4)*r^5 + (-2)*r^6 + (-2)*r^7 + r^9) * h2
  have hb2 : ((1 + r^5 + r^6 + r^7 + r^8 + r^9) ^ 2) ^ (2 ^ 2) = r + r^2 + r^3 + r^7 + r^9 := by
    have e : ((1 + r^5 + r^6 + r^7 + r^8 + r^9) ^ 2) ^ (2 ^ 2) = (((1 + r^5 + r^6 + r^7 + r^8 + r^9) ^ 2) ^ (2 ^ 1)) ^ 2 := by
      rw [show (2 : ℕ) ^ 2 = 2 ^ 1 * 2 by norm_num, pow_mul]
    rw [e, hb1]
    linear_combination (3 + 3*r + 6*r^2 + 4*r^3 + 3*r^4 + 2*r^5 + 3*r^6 + 2*r^7 + r^8) * hr + ((-1) + (-1)*r + (-3)*r^2 + (-3)*r^3 + (-1)*r^4 + (-2)*r^5 + (-2)*r^6 + (-1)*r^7 + 2*r^8 + r^9) * h2
  have hb3 : ((1 + r^5 + r^6 + r^7 + r^8 + r^9) ^ 2) ^ (2 ^ 3) = r + r^2 + r^4 + r^6 + r^7 + r^8 := by
    have e : ((1 + r^5 + r^6 + r^7 + r^8 + r^9) ^ 2) ^ (2 ^ 3) = (((1 + r^5 + r^6 + r^7 + r^8 + r^9) ^ 2) ^ (2 ^ 2)) ^ 2 := by
      rw [show (2 : ℕ) ^ 3 = 2 ^ 2 * 2 by norm_num, pow_mul]
    rw [e, hb2]
    linear_combination (4 + r + 2*r^2 + r^4 + 2*r^6 + r^8) * hr + ((-2) + (-1)*r + (-1)*r^2 + (-1)*r^3 + (-1)*r^6 + (-1)*r^7) * h2
  have hb4 : ((1 + r^5 + r^6 + r^7 + r^8 + r^9) ^ 2) ^ (2 ^ 4) = r^5 + r^6 + r^7 + r^8 + r^9 := by
    have e : ((1 + r^5 + r^6 + r^7 + r^8 + r^9) ^ 2) ^ (2 ^ 4) = (((1 + r^5 + r^6 + r^7 + r^8 + r^9) ^ 2) ^ (2 ^ 3)) ^ 2 := by
      rw [show (2 : ℕ) ^ 4 = 2 ^ 3 * 2 by norm_num, pow_mul]
    rw [e, hb3]
    linear_combination (4 + 2*r + 3*r^2 + 2*r^3 + 3*r^4 + 2*r^5 + r^6) * hr + ((-2) + (-1)*r + (-1)*r^2 + (-2)*r^3 + (-2)*r^4 + (-2)*r^5 + (-1)*r^6 + (-1)*r^7 + r^8 + r^9) * h2
  have hb5 : ((1 + r^5 + r^6 + r^7 + r^8 + r^9) ^ 2) ^ (2 ^ 5) = 1 + r + r^2 + r^3 + r^5 + r^6 + r^7 + r^8 + r^9 := by
    have e : ((1 + r^5 + r^6 + r^7 + r^8 + r^9) ^ 2) ^ (2 ^ 5) = (((1 + r^5 + r^6 + r^7 + r^8 + r^9) ^ 2) ^ (2 ^ 4)) ^ 2 := by
      rw [show (2 : ℕ) ^ 5 = 2 ^ 4 * 2 by norm_num, pow_mul]
    rw [e, hb4]
    linear_combination ((-1) + r + 3*r^2 + 4*r^3 + 5*r^4 + 4*r^5 + 3*r^6 + 2*r^7 + r^8) * hr + ((-1)*r + (-2)*r^2 + (-2)*r^3 + (-3)*r^4 + (-4)*r^5 + (-4)*r^6 + (-4)*r^7 + (-3)*r^8 + (-2)*r^9) * h2
  have hb6 : ((1 + r^5 + r^6 + r^7 + r^8 + r^9) ^ 2) ^ (2 ^ 6) = r + r^3 + r^4 + r^5 + r^7 + r^8 + r^9 := by
    have e : ((1 + r^5 + r^6 + r^7 + r^8 + r^9) ^ 2) ^ (2 ^ 6) = (((1 + r^5 + r^6 + r^7 + r^8 + r^9) ^ 2) ^ (2 ^ 5)) ^ 2 := by
      rw [show (2 : ℕ) ^ 6 = 2 ^ 5 * 2 by norm_num, pow_mul]
    rw [e, hb5]
    linear_combination (5 + 5*r + 5*r^2 + 4*r^3 + 5*r^4 + 4*r^5 + 3*r^6 + 2*r^7 + r^8) * hr + ((-2) + (-2)*r + (-1)*r^2 + (-3)*r^3 + (-4)*r^4 + (-3)*r^5 + (-1)*r^6 + (-1)*r^7 + r^8 + 2*r^9) * h2
  have hb7 : ((1 + r^5 + r^6 + r^7 + r^8 + r^9) ^ 2) ^ (2 ^ 7) = 1 + r + r^2 + r^3 + r^7 + r^9 := by
    have e : ((1 + r^5 + r^6 + r^7 + r^8 + r^9) ^ 2) ^ (2 ^ 7) = (((1 + r^5 + r^6 + r^7 + r^8 + r^9) ^ 2) ^ (2 ^ 6)) ^ 2 := by
      rw [show (2 : ℕ) ^ 7 = 2 ^ 6 * 2 by norm_num, pow_mul]
    rw [e, hb6]
    linear_combination (3 + 3*r + 6*r^2 + 4*r^3 + 3*r^4 + 2*r^5 + 3*r^6 + 2*r^7 + r^8) * hr + ((-2) + (-2)*r + (-3)*r^2 + (-4)*r^3 + (-2)*r^4 + (-3)*r^5 + (-2)*r^6 + (-2)*r^7 + r^8) * h2
  have hb8 : ((1 + r^5 + r^6 + r^7 + r^8 + r^9) ^ 2) ^ (2 ^ 8) = 1 + r + r^2 + r^4 + r^6 + r^7 + r^8 := by
    have e : ((1 + r^5 + r^6 + r^7 + r^8 + r^9) ^ 2) ^ (2 ^ 8) = (((1 + r^5 + r^6 + r^7 + r^8 + r^9) ^ 2) ^ (2 ^ 7)) ^ 2 := by
      rw [show (2 : ℕ) ^ 8 = 2 ^ 7 * 2 by norm_num, pow_mul]
    rw [e, hb7]
    linear_combination (4 + r + 2*r^2 + r^4 + 2*r^6 + r^8) * hr + ((-2) + (-1)*r^6 + r^9) * h2
  have hb9 : ((1 + r^5 + r^6 + r^7 + r^8 + r^9) ^ 2) ^ (2 ^ 9) = 1 + r^5 + r^6 + r^7 + r^8 + r^9 := by
    have e : ((1 + r^5 + r^6 + r^7 + r^8 + r^9) ^ 2) ^ (2 ^ 9) = (((1 + r^5 + r^6 + r^7 + r^8 + r^9) ^ 2) ^ (2 ^ 8)) ^ 2 := by
      rw [show (2 : ℕ) ^ 9 = 2 ^ 8 * 2 by norm_num, pow_mul]
    rw [e, hb8]
    linear_combination (4 + 2*r + 3*r^2 + 2*r^3 + 3*r^4 + 2*r^5 + r^6) * hr + ((-2) + (-2)*r^3 + (-1)*r^4 + (-2)*r^5 + 2*r^8 + r^9) * h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at htr
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9] at htr
  have : (1 : K) = 0 := by
    linear_combination htr - (2 + 4*r + 3*r^2 + 3*r^3 + 2*r^4 + 3*r^5 + 3*r^6 + 5*r^7 + 4*r^8 + 4*r^9) * h2
  exact one_ne_zero this

theorem val3 : OMA.S_mo_360945_c2.seq (r^2 + r^3 + r^5 + r^6 + r^7) (r + r^5) 3 = r + r^3 + r^7 := by
  have h2 := two_K
  simp only [OMA.S_mo_360945_c2.seq]
  linear_combination (6 + 4*r + 6*r^2 + 9*r^3 + 7*r^4 + 4*r^5 + 2*r^6 + 3*r^7 + 2*r^8 + r^9) * hr + ((-3) + (-2)*r + (-3)*r^2 + (-8)*r^3 + (-5)*r^4 + (-3)*r^5 + (-4)*r^6 + (-4)*r^7 + 3*r^9) * h2

theorem noroot3 (z : K) : z ^ 2 + (r + r^3 + r^7) * z + 1 ≠ 0 := by
  have h2 := two_K
  intro hz
  have hac : (r + r^3 + r^7) * (r^3 + r^5 + r^6 + r^7 + r^9) = 1 := by
    linear_combination (3 + 2*r^2 + r^3 + r^4 + r^6) * hr + ((-2) + (-1)*r^2 + (-2)*r^3 + (-1)*r^5 + r^8) * h2
  have htr := trace_zero (r + r^3 + r^7) (r^3 + r^5 + r^6 + r^7 + r^9) z hac hz
  have hb0 : ((r^3 + r^5 + r^6 + r^7 + r^9) ^ 2) ^ (2 ^ 0) = 1 + r + r^2 + r^3 + r^5 + r^6 + r^7 + r^8 := by
    linear_combination (3 + r + 5*r^2 + 2*r^3 + 3*r^4 + 2*r^5 + 2*r^6 + r^8) * hr + ((-2) + (-1)*r + (-3)*r^2 + (-3)*r^3 + (-2)*r^4 + (-4)*r^5 + (-2)*r^6 + (-2)*r^7 + (-1)*r^8) * h2
  have hb1 : ((r^3 + r^5 + r^6 + r^7 + r^9) ^ 2) ^ (2 ^ 1) = r^3 + r^5 + r^7 + r^9 := by
    have e : ((r^3 + r^5 + r^6 + r^7 + r^9) ^ 2) ^ (2 ^ 1) = (((r^3 + r^5 + r^6 + r^7 + r^9) ^ 2) ^ (2 ^ 0)) ^ 2 := by
      rw [show (2 : ℕ) ^ 1 = 2 ^ 0 * 2 by norm_num, pow_mul]
    rw [e, hb0]
    linear_combination (5 + 4*r + 3*r^2 + 4*r^3 + 3*r^4 + 2*r^5 + r^6) * hr + ((-2) + (-1)*r + (-3)*r^3 + (-2)*r^4 + (-1)*r^5 + r^7 + 3*r^8 + 2*r^9) * h2
  have hb2 : ((r^3 + r^5 + r^6 + r^7 + r^9) ^ 2) ^ (2 ^ 2) = 1 + r + r^3 + r^6 + r^7 + r^8 := by
    have e : ((r^3 + r^5 + r^6 + r^7 + r^9) ^ 2) ^ (2 ^ 2) = (((r^3 + r^5 + r^6 + r^7 + r^9) ^ 2) ^ (2 ^ 1)) ^ 2 := by
      rw [show (2 : ℕ) ^ 2 = 2 ^ 1 * 2 by norm_num, pow_mul]
    rw [e, hb1]
    linear_combination (3 + (-1)*r + 4*r^2 + 3*r^4 + 2*r^6 + r^8) * hr + ((-2) + (-2)*r^2 + (-2)*r^3 + (-1)*r^4 + (-2)*r^5 + (-1)*r^6 + (-2)*r^7 + (-1)*r^9) * h2
  have hb3 : ((r^3 + r^5 + r^6 + r^7 + r^9) ^ 2) ^ (2 ^ 3) = 1 + r^4 + r^5 + r^7 + r^9 := by
    have e : ((r^3 + r^5 + r^6 + r^7 + r^9) ^ 2) ^ (2 ^ 3) = (((r^3 + r^5 + r^6 + r^7 + r^9) ^ 2) ^ (2 ^ 2)) ^ 2 := by
      rw [show (2 : ℕ) ^ 3 = 2 ^ 2 * 2 by norm_num, pow_mul]
    rw [e, hb2]
    linear_combination (2 + 2*r + r^2 + 2*r^3 + 3*r^4 + 2*r^5 + r^6) * hr + ((-1) + (-1)*r^3 + (-2)*r^4 + (-2)*r^5 + r^8 + r^9) * h2
  have hb4 : ((r^3 + r^5 + r^6 + r^7 + r^9) ^ 2) ^ (2 ^ 4) = r + r^3 + r^7 := by
    have e : ((r^3 + r^5 + r^6 + r^7 + r^9) ^ 2) ^ (2 ^ 4) = (((r^3 + r^5 + r^6 + r^7 + r^9) ^ 2) ^ (2 ^ 3)) ^ 2 := by
      rw [show (2 : ℕ) ^ 4 = 2 ^ 3 * 2 by norm_num, pow_mul]
    rw [e, hb3]
    linear_combination (1 + r + 2*r^2 + 2*r^3 + 3*r^4 + 2*r^6 + r^8) * hr + ((-1)*r + (-1)*r^2 + (-2)*r^3 + (-1)*r^4 + (-2)*r^6 + (-1)*r^7 + r^9) * h2
  have hb5 : ((r^3 + r^5 + r^6 + r^7 + r^9) ^ 2) ^ (2 ^ 5) = r^2 + r^4 + r^6 + r^7 := by
    have e : ((r^3 + r^5 + r^6 + r^7 + r^9) ^ 2) ^ (2 ^ 5) = (((r^3 + r^5 + r^6 + r^7 + r^9) ^ 2) ^ (2 ^ 4)) ^ 2 := by
      rw [show (2 : ℕ) ^ 5 = 2 ^ 4 * 2 by norm_num, pow_mul]
    rw [e, hb4]
    linear_combination (2 + r^4) * hr + ((-1) + (-1)*r^3 + (-1)*r^7 + r^8) * h2
  have hb6 : ((r^3 + r^5 + r^6 + r^7 + r^9) ^ 2) ^ (2 ^ 6) = r^2 + r^5 + r^7 + r^8 := by
    have e : ((r^3 + r^5 + r^6 + r^7 + r^9) ^ 2) ^ (2 ^ 6) = (((r^3 + r^5 + r^6 + r^7 + r^9) ^ 2) ^ (2 ^ 5)) ^ 2 := by
      rw [show (2 : ℕ) ^ 6 = 2 ^ 5 * 2 by norm_num, pow_mul]
    rw [e, hb5]
    linear_combination (2 + 2*r + r^2 + 2*r^3 + r^4) * hr + ((-1) + (-1)*r + (-1)*r^2 + (-2)*r^3 + (-1)*r^4 + (-1)*r^5 + (-1)*r^7 + r^8 + r^9) * h2
  have hb7 : ((r^3 + r^5 + r^6 + r^7 + r^9) ^ 2) ^ (2 ^ 7) = 1 + r^3 + r^6 + r^7 + r^9 := by
    have e : ((r^3 + r^5 + r^6 + r^7 + r^9) ^ 2) ^ (2 ^ 7) = (((r^3 + r^5 + r^6 + r^7 + r^9) ^ 2) ^ (2 ^ 6)) ^ 2 := by
      rw [show (2 : ℕ) ^ 7 = 2 ^ 6 * 2 by norm_num, pow_mul]
    rw [e, hb6]
    linear_combination (3 + 2*r^2 + 2*r^3 + r^4 + 2*r^5 + r^6) * hr + ((-2) + (-1)*r^2 + (-3)*r^3 + (-2)*r^5 + (-2)*r^6 + (-1)*r^8) * h2
  have hb8 : ((r^3 + r^5 + r^6 + r^7 + r^9) ^ 2) ^ (2 ^ 8) = 1 + r + r^2 + r^5 + r^6 + r^7 + r^8 := by
    have e : ((r^3 + r^5 + r^6 + r^7 + r^9) ^ 2) ^ (2 ^ 8) = (((r^3 + r^5 + r^6 + r^7 + r^9) ^ 2) ^ (2 ^ 7)) ^ 2 := by
      rw [show (2 : ℕ) ^ 8 = 2 ^ 7 * 2 by norm_num, pow_mul]
    rw [e, hb7]
    linear_combination (2 + (-1)*r + 3*r^2 + 2*r^3 + r^4 + 2*r^5 + 2*r^6 + r^8) * hr + ((-1) + (-2)*r^2 + (-1)*r^3 + (-3)*r^5 + (-1)*r^6 + (-2)*r^8 + r^9) * h2
  have hb9 : ((r^3 + r^5 + r^6 + r^7 + r^9) ^ 2) ^ (2 ^ 9) = r^3 + r^5 + r^6 + r^7 + r^9 := by
    have e : ((r^3 + r^5 + r^6 + r^7 + r^9) ^ 2) ^ (2 ^ 9) = (((r^3 + r^5 + r^6 + r^7 + r^9) ^ 2) ^ (2 ^ 8)) ^ 2 := by
      rw [show (2 : ℕ) ^ 9 = 2 ^ 8 * 2 by norm_num, pow_mul]
    rw [e, hb8]
    linear_combination (3 + 2*r + 3*r^2 + 4*r^3 + 3*r^4 + 2*r^5 + r^6) * hr + ((-1) + (-3)*r^3 + (-2)*r^4 + (-2)*r^5 + (-1)*r^6 + r^7 + 2*r^8 + r^9) * h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at htr
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9] at htr
  have : (1 : K) = 0 := by
    linear_combination htr - (2 + 2*r + 2*r^2 + 3*r^3 + r^4 + 3*r^5 + 3*r^6 + 5*r^7 + 2*r^8 + 2*r^9) * h2
  exact one_ne_zero this

theorem val4 : OMA.S_mo_360945_c2.seq (r^2 + r^3 + r^5 + r^6 + r^7) (r + r^5) 4 = 1 + r + r^2 + r^3 + r^6 + r^7 := by
  have h2 := two_K
  simp only [OMA.S_mo_360945_c2.seq]
  linear_combination ((-37) + (-17)*r + (-8)*r^2 + (-5)*r^3 + 9*r^4 + 27*r^5 + 32*r^6 + 27*r^7 + 25*r^8 + 27*r^9 + 25*r^10 + 16*r^11 + 10*r^12 + 7*r^13 + 6*r^14 + 3*r^15 + r^16) * hr + (18 + 8*r + 4*r^2 + 22*r^3 + 5*r^4 + (-9)*r^5 + (-12)*r^6 + (-14)*r^7 + (-21)*r^8 + (-26)*r^9) * h2

theorem noroot4 (z : K) : z ^ 2 + (1 + r + r^2 + r^3 + r^6 + r^7) * z + 1 ≠ 0 := by
  have h2 := two_K
  intro hz
  have hac : (1 + r + r^2 + r^3 + r^6 + r^7) * (1 + r + r^2 + r^4 + r^5 + r^7) = 1 := by
    linear_combination (2 + 2*r + r^2 + r^3 + r^4) * hr + ((-1) + r^2 + r^5 + r^6 + 2*r^7 + 2*r^8 + r^9) * h2
  have htr := trace_zero (1 + r + r^2 + r^3 + r^6 + r^7) (1 + r + r^2 + r^4 + r^5 + r^7) z hac hz
  have hb0 : ((1 + r + r^2 + r^4 + r^5 + r^7) ^ 2) ^ (2 ^ 0) = r^2 + r^3 + r^7 + r^8 := by
    linear_combination (1 + 2*r + 2*r^2 + r^4) * hr + (r^5 + 2*r^6 + r^7 + r^8 + 2*r^9) * h2
  have hb1 : ((1 + r + r^2 + r^4 + r^5 + r^7) ^ 2) ^ (2 ^ 1) = r^7 + r^9 := by
    have e : ((1 + r + r^2 + r^4 + r^5 + r^7) ^ 2) ^ (2 ^ 1) = (((1 + r + r^2 + r^4 + r^5 + r^7) ^ 2) ^ (2 ^ 0)) ^ 2 := by
      rw [show (2 : ℕ) ^ 1 = 2 ^ 0 * 2 by norm_num, pow_mul]
    rw [e, hb0]
    linear_combination (4 + 2*r + r^4 + 2*r^5 + r^6) * hr + ((-2) + (-1)*r + (-2)*r^3 + (-1)*r^4 + (-1)*r^7 + (-1)*r^8) * h2
  have hb2 : ((1 + r + r^2 + r^4 + r^5 + r^7) ^ 2) ^ (2 ^ 2) = r + r^7 + r^8 := by
    have e : ((1 + r + r^2 + r^4 + r^5 + r^7) ^ 2) ^ (2 ^ 2) = (((1 + r + r^2 + r^4 + r^5 + r^7) ^ 2) ^ (2 ^ 1)) ^ 2 := by
      rw [show (2 : ℕ) ^ 2 = 2 ^ 1 * 2 by norm_num, pow_mul]
    rw [e, hb1]
    linear_combination ((-1)*r + r^4 + 2*r^6 + r^8) * hr + ((-1)*r^6 + (-1)*r^7 + (-1)*r^8 + (-1)*r^9) * h2
  have hb3 : ((1 + r + r^2 + r^4 + r^5 + r^7) ^ 2) ^ (2 ^ 3) = r^2 + r^4 + r^6 + r^7 + r^9 := by
    have e : ((1 + r + r^2 + r^4 + r^5 + r^7) ^ 2) ^ (2 ^ 3) = (((1 + r + r^2 + r^4 + r^5 + r^7) ^ 2) ^ (2 ^ 2)) ^ 2 := by
      rw [show (2 : ℕ) ^ 3 = 2 ^ 2 * 2 by norm_num, pow_mul]
    rw [e, hb2]
    linear_combination (r^4 + 2*r^5 + r^6) * hr + ((-1)*r^4 + (-1)*r^5 + (-1)*r^6 + (-1)*r^7) * h2
  have hb4 : ((1 + r + r^2 + r^4 + r^5 + r^7) ^ 2) ^ (2 ^ 4) = r + r^2 + r^4 + r^5 + r^7 := by
    have e : ((1 + r + r^2 + r^4 + r^5 + r^7) ^ 2) ^ (2 ^ 4) = (((1 + r + r^2 + r^4 + r^5 + r^7) ^ 2) ^ (2 ^ 3)) ^ 2 := by
      rw [show (2 : ℕ) ^ 4 = 2 ^ 3 * 2 by norm_num, pow_mul]
    rw [e, hb3]
    linear_combination (2 + 3*r + r^2 + 4*r^3 + r^4 + 2*r^5 + 2*r^6 + r^8) * hr + ((-1) + (-2)*r + (-1)*r^2 + (-3)*r^3 + (-2)*r^4 + (-2)*r^5 + (-2)*r^6 + (-1)*r^7) * h2
  have hb5 : ((1 + r + r^2 + r^4 + r^5 + r^7) ^ 2) ^ (2 ^ 5) = 1 + r^2 + r^3 + r^7 + r^8 := by
    have e : ((1 + r + r^2 + r^4 + r^5 + r^7) ^ 2) ^ (2 ^ 5) = (((1 + r + r^2 + r^4 + r^5 + r^7) ^ 2) ^ (2 ^ 4)) ^ 2 := by
      rw [show (2 : ℕ) ^ 5 = 2 ^ 4 * 2 by norm_num, pow_mul]
    rw [e, hb4]
    linear_combination (1 + 2*r + 2*r^2 + r^4) * hr + ((-1) + (-1)*r + (-1)*r^2 + (-1)*r^4 + 2*r^6 + r^8 + 2*r^9) * h2
  have hb6 : ((1 + r + r^2 + r^4 + r^5 + r^7) ^ 2) ^ (2 ^ 6) = 1 + r^7 + r^9 := by
    have e : ((1 + r + r^2 + r^4 + r^5 + r^7) ^ 2) ^ (2 ^ 6) = (((1 + r + r^2 + r^4 + r^5 + r^7) ^ 2) ^ (2 ^ 5)) ^ 2 := by
      rw [show (2 : ℕ) ^ 6 = 2 ^ 5 * 2 by norm_num, pow_mul]
    rw [e, hb5]
    linear_combination (4 + 2*r + r^4 + 2*r^5 + r^6) * hr + ((-2) + (-1)*r + r^2 + (-1)*r^3 + (-1)*r^4) * h2
  have hb7 : ((1 + r + r^2 + r^4 + r^5 + r^7) ^ 2) ^ (2 ^ 7) = 1 + r + r^7 + r^8 := by
    have e : ((1 + r + r^2 + r^4 + r^5 + r^7) ^ 2) ^ (2 ^ 7) = (((1 + r + r^2 + r^4 + r^5 + r^7) ^ 2) ^ (2 ^ 6)) ^ 2 := by
      rw [show (2 : ℕ) ^ 7 = 2 ^ 6 * 2 by norm_num, pow_mul]
    rw [e, hb6]
    linear_combination ((-1)*r + r^4 + 2*r^6 + r^8) * hr + ((-1)*r^6 + (-1)*r^8) * h2
  have hb8 : ((1 + r + r^2 + r^4 + r^5 + r^7) ^ 2) ^ (2 ^ 8) = 1 + r^2 + r^4 + r^6 + r^7 + r^9 := by
    have e : ((1 + r + r^2 + r^4 + r^5 + r^7) ^ 2) ^ (2 ^ 8) = (((1 + r + r^2 + r^4 + r^5 + r^7) ^ 2) ^ (2 ^ 7)) ^ 2 := by
      rw [show (2 : ℕ) ^ 8 = 2 ^ 7 * 2 by norm_num, pow_mul]
    rw [e, hb7]
    linear_combination (r^4 + 2*r^5 + r^6) * hr + (r + (-1)*r^4 + (-1)*r^5 + (-1)*r^6 + r^8) * h2
  have hb9 : ((1 + r + r^2 + r^4 + r^5 + r^7) ^ 2) ^ (2 ^ 9) = 1 + r + r^2 + r^4 + r^5 + r^7 := by
    have e : ((1 + r + r^2 + r^4 + r^5 + r^7) ^ 2) ^ (2 ^ 9) = (((1 + r + r^2 + r^4 + r^5 + r^7) ^ 2) ^ (2 ^ 8)) ^ 2 := by
      rw [show (2 : ℕ) ^ 9 = 2 ^ 8 * 2 by norm_num, pow_mul]
    rw [e, hb8]
    linear_combination (2 + 3*r + r^2 + 4*r^3 + r^4 + 2*r^5 + 2*r^6 + r^8) * hr + ((-1) + (-2)*r + (-3)*r^3 + (-1)*r^4 + (-2)*r^5 + (-1)*r^6 + r^9) * h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at htr
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9] at htr
  have : (1 : K) = 0 := by
    linear_combination htr - (2 + 2*r + 3*r^2 + r^3 + 2*r^4 + r^5 + r^6 + 5*r^7 + 2*r^8 + 2*r^9) * h2
  exact one_ne_zero this

theorem hne : ((r^2 + r^3 + r^5 + r^6 + r^7) ^ 2 - (r + r^5)) * (1 + r + r^2 + r^4 + r^5 + r^7) = 1 := by
  have h2 := two_K
  linear_combination (3 + 7*r + 11*r^2 + 14*r^3 + 14*r^4 + 12*r^5 + 10*r^6 + 8*r^7 + 5*r^8 + 4*r^9 + 2*r^10 + r^11) * hr + ((-2) + (-4)*r + (-6)*r^2 + (-9)*r^3 + (-10)*r^4 + (-11)*r^5 + (-11)*r^6 + (-9)*r^7 + (-5)*r^8 + (-1)*r^9) * h2

end values

end OMA.P360945c2

open OMA.S_mo_360945_c2 OMA.P360945c2 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_360945_c2.main := by
  obtain ⟨r, hr⟩ := exists_root
  have h2 := two_K
  have hw := hw r hr
  refine ⟨K, inferInstance, Fintype.ofFinite K, ?_, r^2 + r^3 + r^5 + r^6 + r^7, r + r^5, ?_, ?_, ?_, ?_⟩
  · have := @Nat.card_eq_fintype_card K (Fintype.ofFinite K)
    rw [← this, card_K]
  · intro h0
    rw [h0] at hw
    simp at hw
  · intro h1
    rw [h1] at hw
    have : (1 : K) = 0 := by linear_combination hw - h2
    exact one_ne_zero this
  · intro h
    have := hne r hr
    rw [h, sub_self, zero_mul] at this
    exact zero_ne_one this
  · intro k _
    rw [seq_mod _ _ hw k]
    have hk : k % 5 < 5 := Nat.mod_lt _ (by norm_num)
    interval_cases (k % 5)
    · rw [val0 r hr]
      exact irr_of_no_root _ (noroot0 r hr)
    · rw [val1 r hr]
      exact irr_of_no_root _ (noroot1 r hr)
    · rw [val2 r hr]
      exact irr_of_no_root _ (noroot2 r hr)
    · rw [val3 r hr]
      exact irr_of_no_root _ (noroot3 r hr)
    · rw [val4 r hr]
      exact irr_of_no_root _ (noroot4 r hr)

