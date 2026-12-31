import OMAStatements.S_mo_229254_c2
import Mathlib

open OMA.S_mo_229254_c2

namespace Mo229254

open Polynomial OMA.S_mo_229254_c2

/-- Coordinates of `g` (degree `< n`, no constant term): `poly n (coords n g) = (X - 1)^n + g`. -/
noncomputable def coords (n : ℕ) (g : ℂ[X]) (j : Fin (n - 1)) : ℂ :=
  (-1 : ℂ) ^ (j.val + 1) * g.coeff (n - (j.val + 1))

/-- The linear part of `h`, read as a linear functional on polynomials through `coords`. -/
noncomputable def lin (n : ℕ) (h : MvPolynomial (Fin (n - 1)) ℂ) : ℂ[X] →ₗ[ℂ] ℂ where
  toFun g := ∑ j, MvPolynomial.coeff (Finsupp.single j 1) h * coords n g j
  map_add' g g' := by
    simp only [coords, coeff_add, mul_add, Finset.sum_add_distrib]
  map_smul' c g := by
    simp only [coords, coeff_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

private theorem middle_coeff {n m : ℕ} (a : Fin (n - 1) → ℂ)
    (hm : 1 ≤ m) (hmn : m < n) (j : Fin (n - 1)) (hj : j.val + 1 = n - m) :
    (poly n a).coeff m = (-1) ^ (j.val + 1) * (a j + (n.choose (j.val + 1) : ℂ)) := by
  rw [poly, coeff_add, coeff_add, coeff_X_pow, if_neg hmn.ne, zero_add, coeff_C,
    if_neg (by omega : m ≠ 0), add_zero, finsetSum_coeff, Finset.sum_eq_single j]
  · rw [coeff_C_mul_X_pow, if_pos (by omega : m = n - (j.val + 1))]
  · intro i _ hi
    rw [coeff_C_mul_X_pow, if_neg]
    intro he
    apply hi
    apply Fin.ext
    omega
  · simp

private theorem outer_coeff {n m : ℕ} (a : Fin (n - 1) → ℂ) (hm : m = 0 ∨ n ≤ m) :
    (poly n a).coeff m = (X ^ n : ℂ[X]).coeff m + (C ((-1 : ℂ) ^ n)).coeff m := by
  rw [poly, coeff_add, coeff_add, finsetSum_coeff, Finset.sum_eq_zero, add_zero]
  intro j _
  rw [coeff_C_mul_X_pow, if_neg]
  omega

private theorem shifted_data {n : ℕ} (g : ℂ[X]) (hg : g.degree < n) (hg0 : g.coeff 0 = 0) :
    ((X - 1) ^ n + g).Monic ∧ ((X - 1) ^ n + g).natDegree = n ∧
      ((X - 1) ^ n + g).coeff 0 = (-1) ^ n := by
  have hd : (X - 1 : ℂ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℂ)
  have hmon : (X - 1 : ℂ[X]).Monic := by simpa using monic_X_sub_C (1 : ℂ)
  have hdeg : ((X - 1 : ℂ[X]) ^ n).natDegree = n := by rw [natDegree_pow, hd, mul_one]
  have hlt : g.degree < ((X - 1 : ℂ[X]) ^ n).degree := by
    rw [degree_eq_natDegree (hmon.pow n).ne_zero, hdeg]
    exact hg
  refine ⟨?_, (natDegree_add_eq_left_of_degree_lt hlt).trans hdeg, ?_⟩
  · rw [Monic, leadingCoeff_add_of_degree_lt' hlt]
    exact (hmon.pow n).leadingCoeff
  · rw [coeff_add, hg0, add_zero, coeff_zero_eq_eval_zero]
    simp

private theorem shifted_coeff (n m : ℕ) :
    ((X - 1 : ℂ[X]) ^ n).coeff m = (-1) ^ (n - m) * (n.choose m : ℂ) := by
  simpa [sub_eq_add_neg] using coeff_X_add_C_pow (-1 : ℂ) n m

theorem poly_coords {n : ℕ} (hn : 1 ≤ n) (g : ℂ[X]) (hg : g.degree < n) (hg0 : g.coeff 0 = 0) :
    poly n (coords n g) = (X - 1) ^ n + g := by
  ext m
  by_cases hm : m = 0
  · subst m
    rw [outer_coeff _ (Or.inl rfl), (shifted_data g hg hg0).2.2, coeff_X_pow,
      if_neg (by omega : 0 ≠ n), zero_add, coeff_C_zero]
  by_cases hmn : m < n
  · let j : Fin (n - 1) := ⟨n - m - 1, by omega⟩
    have hj : j.val + 1 = n - m := by dsimp [j]; omega
    rw [middle_coeff _ (by omega : 1 ≤ m) hmn j hj, coeff_add, coords, hj,
      Nat.sub_sub_self hmn.le, Nat.choose_symm hmn.le]
    rw [shifted_coeff, mul_add, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul, add_comm]
  · rw [outer_coeff _ (Or.inr (by omega)), coeff_C, if_neg hm, add_zero, coeff_add,
      coeff_eq_zero_of_degree_lt (hg.trans_le (WithBot.coe_le_coe.mpr (by omega : n ≤ m))), add_zero]
    rw [shifted_coeff, coeff_X_pow]
    by_cases he : m = n
    · simp [he]
    · simp [he, Nat.choose_eq_zero_of_lt (by omega : n < m)]

theorem poly_monic (n : ℕ) (hn : 1 ≤ n) (a : Fin (n - 1) → ℂ) :
    (poly n a).Monic ∧ (poly n a).natDegree = n ∧ (poly n a).coeff 0 = (-1) ^ n := by
  let g := poly n a - (X - 1) ^ n
  have hg : g.degree < n := by
    rw [degree_lt_iff_coeff_zero]
    intro m hm
    dsimp [g]
    rw [coeff_sub, outer_coeff _ (Or.inr hm), coeff_C, if_neg (by omega : m ≠ 0), add_zero]
    rw [shifted_coeff, coeff_X_pow]
    by_cases he : m = n
    · simp [he]
    · simp [he, Nat.choose_eq_zero_of_lt (by omega : n < m)]
  have hg0 : g.coeff 0 = 0 := by
    dsimp [g]
    rw [coeff_sub, outer_coeff _ (Or.inl rfl), coeff_X_pow, if_neg (by omega : 0 ≠ n),
      zero_add, coeff_C_zero, coeff_zero_eq_eval_zero]
    simp
  simpa [g] using shifted_data g hg hg0

private theorem root_data (p : ℂ[X]) (n : ℕ) (hp : p.Monic) (hd : p.natDegree = n)
    (hc : p.coeff 0 = (-1) ^ n) : p.roots.card = n ∧ p.roots.prod = 1 := by
  have hs := IsAlgClosed.splits p
  refine ⟨hs.natDegree_eq_card_roots.symm.trans hd, ?_⟩
  have he := hs.coeff_zero_eq_prod_roots_of_monic hp
  rw [hc, hd] at he
  exact mul_left_cancel₀ (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)) (he.symm.trans (mul_one _).symm)

theorem roots_poly (n : ℕ) (hn : 1 ≤ n) (a : Fin (n - 1) → ℂ) :
    Multiset.card (poly n a).roots = n ∧ (poly n a).roots.prod = 1 := by
  obtain ⟨hp, hd, hc⟩ := poly_monic n hn a
  exact root_data _ n hp hd hc

private theorem complement_roots {n k : ℕ} (hn : 1 ≤ n) (a : Fin (n - 1) → ℂ)
    (ha : a ∈ V n k) : a ∈ V n (n - k) := by
  obtain ⟨s, hs, hc, hp⟩ := ha
  obtain ⟨hd, hr⟩ := roots_poly n hn a
  refine ⟨(poly n a).roots - s, tsub_le_self, ?_, ?_⟩
  · rw [Multiset.card_sub hs, hd, hc]
  · rw [← Multiset.sub_add_cancel hs, Multiset.prod_add, hp, mul_one] at hr
    exact hr

theorem V_symm {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) : V n k = V n (n - k) := by
  ext a
  constructor
  · exact complement_roots (by omega) a
  · intro ha
    have h := complement_roots (by omega : 1 ≤ n) a ha
    rwa [Nat.sub_sub_self (by omega : k ≤ n)] at h

theorem mem_V_of_factor {n k : ℕ} (_hk : 1 ≤ k) (_hkn : k ≤ n - 1) (a : Fin (n - 1) → ℂ)
    (α β : ℂ[X]) (hα : α.degree < k) (hα0 : α.coeff 0 = 0)
    (hβ : β.degree < (n - k : ℕ)) (hβ0 : β.coeff 0 = 0)
    (h : poly n a = ((X - 1) ^ k + α) * ((X - 1) ^ (n - k) + β)) : a ∈ V n k := by
  obtain ⟨hm, hd, hc⟩ := shifted_data α hα hα0
  have hm' := (shifted_data β hβ hβ0).1
  refine ⟨((X - 1) ^ k + α).roots, ?_, root_data _ k hm hd hc⟩
  rw [h, roots_mul (mul_ne_zero hm.ne_zero hm'.ne_zero)]
  exact Multiset.le_add_right _ _

private theorem curve_expansion {σ : Type} [Fintype σ] [DecidableEq σ]
    (p : σ → ℂ[X]) (r : ℕ) (hp : ∀ j, X ^ r ∣ p j) (h : MvPolynomial σ ℂ) :
    ∃ q : ℂ[X], MvPolynomial.aeval p h = C (MvPolynomial.constantCoeff h) +
      ∑ j, C (MvPolynomial.coeff (Finsupp.single j 1) h) * p j + X ^ (2 * r) * q := by
  induction h using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, ?_⟩
    have hn (j : σ) : (0 : σ →₀ ℕ) ≠ Finsupp.single j 1 := by
      intro he
      have hc := congrArg (fun f : σ →₀ ℕ => f j) he
      simp at hc
    simp [MvPolynomial.coeff_C, hn]
  | add a b ha hb =>
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    refine ⟨u + v, ?_⟩
    simp only [map_add, hu, hv, MvPolynomial.coeff_add, add_mul, Finset.sum_add_distrib, mul_add]
    abel
  | mul_X a i ha =>
    obtain ⟨u, hu⟩ := ha
    have hs : X ^ (2 * r) ∣ ∑ j, C (MvPolynomial.coeff (Finsupp.single j 1) a) * p j * p i := by
      apply Finset.dvd_sum
      intro j _
      rw [mul_assoc, two_mul, pow_add]
      exact dvd_mul_of_dvd_right (mul_dvd_mul (hp j) (hp i)) _
    obtain ⟨v, hv⟩ := hs
    refine ⟨v + u * p i, ?_⟩
    rw [map_mul, MvPolynomial.aeval_X, hu, add_mul, add_mul, Finset.sum_mul, hv]
    have he : ∑ j, C (MvPolynomial.coeff (Finsupp.single j 1) (a * MvPolynomial.X i)) * p j =
        C (MvPolynomial.constantCoeff a) * p i := by
      rw [Finset.sum_eq_single i]
      · simp [MvPolynomial.coeff_mul_X', MvPolynomial.constantCoeff_eq]
      · intro j _ hj
        simp [MvPolynomial.coeff_mul_X', Ne.symm hj]
      · simp
    rw [he, map_mul, MvPolynomial.constantCoeff_X, mul_zero, map_zero, zero_add]
    ring

private theorem curve_coeff {σ : Type} [Fintype σ] [DecidableEq σ]
    (p : σ → ℂ[X]) (r : ℕ) (hp : ∀ j, X ^ r ∣ p j) (h : MvPolynomial σ ℂ)
    (H : ∀ t : ℂ, MvPolynomial.eval (fun j => (p j).eval t) h = 0)
    (m : ℕ) (hm : 0 < m) (hm' : m < 2 * r) :
    ∑ j, MvPolynomial.coeff (Finsupp.single j 1) h * (p j).coeff m = 0 := by
  have hz : MvPolynomial.aeval p h = 0 := by
    apply Polynomial.funext
    intro t
    rw [eval_zero, ← H t]
    clear H
    induction h using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp [ha, hb]
    | mul_X a i ha => simp [ha]
  obtain ⟨q, hq⟩ := curve_expansion p r hp h
  rw [hz] at hq
  have hc := congrArg (fun f : ℂ[X] => f.coeff m) hq.symm
  simpa [coeff_add, coeff_C, hm.ne', coeff_X_pow_mul', hm'.not_ge, coeff_sum, coeff_C_mul] using hc

/-- 2a. Along a line through the origin. -/
theorem linear_of_line {σ : Type} [Fintype σ] [DecidableEq σ] (h : MvPolynomial σ ℂ) (c : σ → ℂ)
    (H : ∀ t : ℂ, MvPolynomial.eval (fun j => t * c j) h = 0) :
    ∑ j, MvPolynomial.coeff (Finsupp.single j 1) h * c j = 0 := by
  let p (j : σ) : ℂ[X] := C (c j) * X
  have hp : ∀ j, X ^ 1 ∣ p j := fun j => by simp [p]
  have hv : ∀ t : ℂ, MvPolynomial.eval (fun j => (p j).eval t) h = 0 := by
    intro t
    convert H t using 3
    funext j
    simp [p]
    ring
  simpa [p, coeff_C_mul_X] using curve_coeff p 1 hp h hv 1 (by decide) (by decide)

/-- 2b. Along the curve `t^2 c + t^3 d`: products of two or more coordinates start at `t^4`. -/
theorem linear_of_cusp {σ : Type} [Fintype σ] [DecidableEq σ] (h : MvPolynomial σ ℂ) (c d : σ → ℂ)
    (H : ∀ t : ℂ, MvPolynomial.eval (fun j => t ^ 2 * c j + t ^ 3 * d j) h = 0) :
    ∑ j, MvPolynomial.coeff (Finsupp.single j 1) h * c j = 0 ∧
      ∑ j, MvPolynomial.coeff (Finsupp.single j 1) h * d j = 0 := by
  let p (j : σ) : ℂ[X] := C (c j) * X ^ 2 + C (d j) * X ^ 3
  have hp : ∀ j, X ^ 2 ∣ p j := by
    intro j
    refine ⟨C (c j) + C (d j) * X, ?_⟩
    dsimp [p]
    ring
  have hv : ∀ t : ℂ, MvPolynomial.eval (fun j => (p j).eval t) h = 0 := by
    intro t
    convert H t using 3
    funext j
    simp [p]
    ring
  constructor
  · simpa [p, coeff_C_mul_X_pow] using curve_coeff p 2 hp h hv 2 (by decide) (by decide)
  · simpa [p, coeff_C_mul_X_pow] using curve_coeff p 2 hp h hv 3 (by decide) (by decide)

/-! ### Part 3: the vectors killed by the linear part -/

private theorem degree_bound (a b : ℕ) :
    ((X - 1 : ℂ[X]) ^ a * X ^ b).degree ≤ ↑(a + b) := by
  apply (degree_mul_le _ _).trans
  rw [degree_pow, degree_X_pow, show (X - 1 : ℂ[X]).degree = 1 by simpa using degree_X_sub_C (1 : ℂ)]
  simp

private theorem scale_bound {g : ℂ[X]} {a : ℕ} (hg : g.degree ≤ ↑a) (t : ℂ) :
    (C t * g).degree ≤ ↑a := by
  apply (degree_mul_le _ _).trans
  exact (add_le_add degree_C_le hg).trans (zero_add _).le

/-- 3a. `α = 0`, `β = t X^j`. -/
theorem lin_first {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) (h : MvPolynomial (Fin (n - 1)) ℂ)
    (hV : ∀ a ∈ V n k, MvPolynomial.eval a h = 0) (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ n - k - 1) :
    lin n h ((X - 1) ^ k * X ^ j) = 0 := by
  let g : ℂ[X] := (X - 1) ^ k * X ^ j
  change ∑ m, MvPolynomial.coeff (Finsupp.single m 1) h * coords n g m = 0
  apply linear_of_line
  intro t
  have he : (fun m => t * coords n g m) = coords n (C t * g) := by
    funext m
    simp only [coords, coeff_C_mul]
    ring
  rw [he]
  apply hV
  apply mem_V_of_factor hk hkn _ 0 (C t * X ^ j)
  · simp
  · simp
  · exact (degree_C_mul_X_pow_le j t).trans_lt (by exact_mod_cast (show j < n - k by omega))
  · simp [coeff_zero_eq_eval_zero, show j ≠ 0 by omega]
  · have hg : (C t * g).degree < n :=
      (scale_bound (degree_bound k j) t).trans_lt (by exact_mod_cast (show k + j < n by omega))
    rw [poly_coords (by omega) _ hg]
    · rw [add_zero, mul_add, ← pow_add, show k + (n - k) = n by omega]
      dsimp [g]
      ring
    · simp [g, coeff_zero_eq_eval_zero, show j ≠ 0 by omega]

/-- 3b. `α = t X^i`, `β = -t (X-1)^(n-2k) X^i + t^2 X^j`. -/
theorem lin_second {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) (h : MvPolynomial (Fin (n - 1)) ℂ)
    (hV : ∀ a ∈ V n k, MvPolynomial.eval a h = 0) (i j : ℕ) (hi : 1 ≤ i) (hi' : i ≤ k - 1)
    (hj : 1 ≤ j) (hj' : j ≤ n - k - 1) :
    lin n h (X ^ (i + j)) = 0 := by
  let g : ℂ[X] := (X - 1) ^ k * X ^ j - (X - 1) ^ (n - 2 * k) * X ^ (2 * i)
  let d : ℂ[X] := X ^ (i + j)
  have hg : g.degree ≤ ↑(n - 1) := by
    apply (degree_sub_le _ _).trans
    apply max_le
    · exact (degree_bound k j).trans (by exact_mod_cast (show k + j ≤ n - 1 by omega))
    · exact (degree_bound (n - 2 * k) (2 * i)).trans
        (by exact_mod_cast (show n - 2 * k + 2 * i ≤ n - 1 by omega))
  have hd : d.degree ≤ ↑(n - 1) := by
    dsimp [d]
    rw [degree_X_pow]
    exact_mod_cast (show i + j ≤ n - 1 by omega)
  have hc : ∀ t : ℂ, MvPolynomial.eval
      (fun m => t ^ 2 * coords n g m + t ^ 3 * coords n d m) h = 0 := by
    intro t
    let f := C (t ^ 2) * g + C (t ^ 3) * d
    have he : (fun m => t ^ 2 * coords n g m + t ^ 3 * coords n d m) = coords n f := by
      funext m
      simp only [f, coords, coeff_add, coeff_C_mul]
      ring
    rw [he]
    apply hV
    apply mem_V_of_factor hk (by omega) _ (C t * X ^ i)
      (C (-t) * ((X - 1) ^ (n - 2 * k) * X ^ i) + C (t ^ 2) * X ^ j)
    · exact (degree_C_mul_X_pow_le i t).trans_lt (by exact_mod_cast (show i < k by omega))
    · simp [coeff_zero_eq_eval_zero, show i ≠ 0 by omega]
    · apply (degree_add_le _ _).trans_lt
      apply max_lt
      · exact (scale_bound (degree_bound (n - 2 * k) i) (-t)).trans_lt
          (by exact_mod_cast (show n - 2 * k + i < n - k by omega))
      · exact (degree_C_mul_X_pow_le j (t ^ 2)).trans_lt
          (by exact_mod_cast (show j < n - k by omega))
    · simp [coeff_zero_eq_eval_zero, show i ≠ 0 by omega, show j ≠ 0 by omega]
    · have hf : f.degree < n := by
        apply (degree_add_le _ _).trans_lt
        exact (max_le (scale_bound hg _) (scale_bound hd _)).trans_lt
          (by exact_mod_cast (show n - 1 < n by omega))
      rw [poly_coords (by omega) _ hf]
      · rw [show n - k = n - 2 * k + k by omega, pow_add,
          show (X - 1 : ℂ[X]) ^ n = (X - 1) ^ (n - 2 * k) * (X - 1) ^ k * (X - 1) ^ k by
            rw [← pow_add, ← pow_add, show n - 2 * k + k + k = n by omega]]
        dsimp [f, g, d]
        rw [pow_add X i j, two_mul i, pow_add]
        simp only [map_neg, map_pow]
        ring
      · simp [f, g, d, coeff_zero_eq_eval_zero, show i ≠ 0 by omega, show j ≠ 0 by omega,
          show 2 * i ≠ 0 by omega]
  exact (linear_of_cusp h (coords n g) (coords n d) hc).2

/-- 3c. The span argument. -/
theorem lin_eq_zero {n k : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) (hn : 3 ≤ n - k)
    (h : MvPolynomial (Fin (n - 1)) ℂ) (hV : ∀ a ∈ V n k, MvPolynomial.eval a h = 0) :
    ∀ m : ℕ, 1 ≤ m → m ≤ n - 1 → lin n h (X ^ m) = 0 := by
  have mid (m : ℕ) (hm : 2 ≤ m) (hm' : m ≤ n - 2) : lin n h (X ^ m) = 0 := by
    let i := min (k - 1) (m - 1)
    have hi : i = min (k - 1) (m - 1) := rfl
    have he := lin_second (by omega : 1 ≤ k) hkn h hV i (m - i)
      (by omega) (by omega) (by omega) (by omega)
    rwa [show i + (m - i) = m by omega] at he
  have edge (j a : ℕ) (hj : 1 ≤ j) (hj' : j ≤ n - k - 1)
      (ha : a ≤ k) (hmid : ∀ b : ℕ, b ≤ k → b ≠ a → 2 ≤ b + j ∧ b + j ≤ n - 2)
      (hne : ((-1 : ℂ) ^ (k - a) * (k.choose a : ℂ)) ≠ 0) :
      lin n h (X ^ (a + j)) = 0 := by
    have he := lin_first (by omega : 1 ≤ k) (by omega) h hV j hj hj'
    have hs : ∀ b : ℕ, lin n h
        (X ^ b * (-1) ^ (k - b) * (k.choose b : ℂ[X]) * X ^ j) =
        ((-1 : ℂ) ^ (k - b) * (k.choose b : ℂ)) * lin n h (X ^ (b + j)) := by
      intro b
      rw [← smul_eq_mul ((-1 : ℂ) ^ (k - b) * (k.choose b : ℂ)) (lin n h (X ^ (b + j))),
        ← map_smul, smul_eq_C_mul, map_mul C, map_pow C, map_neg C, map_one C,
        map_natCast C, pow_add X b j]
      congr 1
      ring
    rw [sub_eq_add_neg, add_pow, Finset.sum_mul, map_sum, Finset.sum_eq_single a] at he
    · rw [hs] at he
      exact (mul_eq_zero.mp he).resolve_left hne
    · intro b hb hba
      have hb' := hmid b (by simpa using hb) hba
      rw [hs, mid _ hb'.1 hb'.2, mul_zero]
    · simp [ha]
  intro m hm hm'
  by_cases h1 : m = 1
  · subst m
    simpa using edge 1 0 (by omega) (by omega) (by omega) (by intros; omega) (by simp)
  by_cases h2 : m = n - 1
  · subst m
    rw [show n - 1 = k + (n - k - 1) by omega]
    exact edge (n - k - 1) k (by omega) le_rfl le_rfl (by intros; omega) (by simp)
  exact mid m (by omega) (by omega)

/-- 3d. -/
theorem coeff_eq_zero_of_lin {n : ℕ} (h : MvPolynomial (Fin (n - 1)) ℂ)
    (H : ∀ m : ℕ, 1 ≤ m → m ≤ n - 1 → lin n h (X ^ m) = 0) (j : Fin (n - 1)) :
    MvPolynomial.coeff (Finsupp.single j 1) h = 0 := by
  have hj : j.val < n - 1 := j.isLt
  have he := H (n - (j.val + 1)) (by omega) (by omega)
  change ∑ i, MvPolynomial.coeff (Finsupp.single i 1) h * coords n (X ^ (n - (j.val + 1))) i = 0 at he
  rw [Finset.sum_eq_single j] at he
  · simp [coords, coeff_X_pow] at he
    exact he
  · intro i _ hij
    have hi : i.val < n - 1 := i.isLt
    have hne : n - (i.val + 1) ≠ n - (j.val + 1) := by
      intro e
      exact hij (Fin.ext (by omega))
    simp [coords, coeff_X_pow, hne]
  · simp

theorem exists_one {n : ℕ} (hn : 2 ≤ n) :
    ∃ h : MvPolynomial (Fin (n - 1)) ℂ, (∀ a ∈ V n 1, MvPolynomial.eval a h = 0) ∧
      ∃ j, MvPolynomial.coeff (Finsupp.single j 1) h ≠ 0 := by
  let h : MvPolynomial (Fin (n - 1)) ℂ :=
    ∑ j, MvPolynomial.C ((-1 : ℂ) ^ (j.val + 1)) * MvPolynomial.X j
  refine ⟨h, ?_, ?_⟩
  · intro a ha
    obtain ⟨s, hs, hc, hp⟩ := ha
    obtain ⟨x, rfl⟩ := Multiset.card_eq_one.mp hc
    have hx : x = 1 := by simpa using hp
    subst x
    have hr : (poly n a).eval 1 = 0 :=
      (mem_roots (poly_monic n (by omega) a).1.ne_zero).mp
        (Multiset.mem_of_le hs (by simp))
    have hzero : (poly n (fun _ => 0)).eval 1 = 0 := by
      have he : poly n (fun _ => 0) = (X - 1) ^ n := by
        have hcoord : coords n 0 = fun _ => 0 := by funext j; simp [coords]
        rw [← hcoord, poly_coords (by omega) 0 (by simp) (by simp), add_zero]
      rw [he]
      simp [zero_pow (by omega : n ≠ 0)]
    have he : MvPolynomial.eval a h = (poly n a).eval 1 - (poly n (fun _ => 0)).eval 1 := by
      simp only [h, poly, MvPolynomial.eval_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        eval_add, eval_pow, eval_X, one_pow, eval_finsetSum, eval_mul, eval_C, mul_one,
        zero_add, mul_add, Finset.sum_add_distrib]
      ring
    rw [he, hr, hzero, sub_zero]
  · let j : Fin (n - 1) := ⟨0, by omega⟩
    refine ⟨j, ?_⟩
    dsimp only [h]
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single j]
    · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_same, mul_one]
      exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    · intro i _ hi
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, if_neg, mul_zero]
      intro he
      apply hi
      by_contra hne
      have hv := congrArg (fun f : Fin (n - 1) →₀ ℕ => f i) he
      simp [Finsupp.single_eq_of_ne hne] at hv
    · simp

private theorem pair_coeff (x y z w : ℂ) (hxy : x * y = 1) (hzw : z * w = 1) :
    let p := (X - C x) * (X - C y) * ((X - C z) * (X - C w))
    p.coeff 3 = p.coeff 1 := by
  dsimp
  have hpair (u v : ℂ) (huv : u * v = 1) :
      (X - C u) * (X - C v) = X ^ 2 - C (u + v) * X + 1 := by
    rw [map_add, ← map_one C, ← huv, map_mul]
    ring
  rw [hpair x y hxy, hpair z w hzw]
  let b := C (x + y)
  let c := C (z + w)
  have he : (X ^ 2 - b * X + 1) * (X ^ 2 - c * X + 1) =
      X ^ 4 - (b + c) * X ^ 3 + (b * c + 2) * X ^ 2 - (b + c) * X + 1 := by ring
  rw [he]
  simp [b, c, ← map_add, ← map_mul, ← map_ofNat C, coeff_X_pow, coeff_one]

theorem exists_four_two :
    ∃ h : MvPolynomial (Fin (4 - 1)) ℂ, (∀ a ∈ V 4 2, MvPolynomial.eval a h = 0) ∧
      ∃ j, MvPolynomial.coeff (Finsupp.single j 1) h ≠ 0 := by
  refine ⟨MvPolynomial.X 0 - MvPolynomial.X 2, ?_, 0, ?_⟩
  · intro a ha
    obtain ⟨s, hs, hc, hp⟩ := ha
    let u := (poly 4 a).roots - s
    have hu : u.card = 2 := by rw [Multiset.card_sub hs, (roots_poly 4 (by decide) a).1, hc]
    have hu' : u.prod = 1 := by
      have hr := (roots_poly 4 (by decide) a).2
      rw [← Multiset.sub_add_cancel hs, Multiset.prod_add, hp, mul_one] at hr
      exact hr
    have hsum : (poly 4 a).roots = u + s := (Multiset.sub_add_cancel hs).symm
    obtain ⟨x, y, h1⟩ := Multiset.card_eq_two.mp hu
    obtain ⟨z, w, h2⟩ := Multiset.card_eq_two.mp hc
    rw [h1, h2] at hsum
    rw [h1] at hu'
    rw [h2] at hp
    have hpair (v r : ℂ) :
        (Multiset.map (fun q : ℂ => X - C q) ({v, r} : Multiset ℂ)).prod =
          (X - C v) * (X - C r) := by simp
    have he : (poly 4 a).coeff 3 = (poly 4 a).coeff 1 := by
      rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (poly_monic 4 (by decide) a).1, hsum,
        Multiset.map_add, Multiset.prod_add, hpair, hpair]
      exact pair_coeff x y z w (by simpa using hu') (by simpa using hp)
    rw [middle_coeff a (by decide : 1 ≤ 3) (by decide) 0 (by decide),
      middle_coeff a (by decide : 1 ≤ 1) (by decide) 2 (by decide)] at he
    norm_num [show Nat.choose 4 1 = 4 by decide, show Nat.choose 4 3 = 4 by decide] at he
    rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_X]
    exact sub_eq_zero.mpr he
  · rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X_same, MvPolynomial.coeff_X, if_neg]
    · simp
    · intro he
      have hv := congrArg (fun f : Fin (4 - 1) →₀ ℕ => f 0) he
      norm_num [Finsupp.single_apply] at hv
      exact (by decide : (2 : Fin (4 - 1)) ≠ 0) hv

theorem hform (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    (∃ h : MvPolynomial (Fin (n - 1)) ℂ, (∀ a ∈ V n k, MvPolynomial.eval a h = 0) ∧
      ∃ j, MvPolynomial.coeff (Finsupp.single j 1) h ≠ 0) ↔
    (k = 1 ∨ k = n - 1 ∨ (n = 4 ∧ k = 2)) := by
  constructor
  · rintro ⟨h, hV, j, hj⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    apply hj
    rcases le_total (2 * k) n with hle | hle
    · have h4 : 3 ≤ n - k := by
        by_contra h5
        exact h3 (by omega) (by omega)
      exact coeff_eq_zero_of_lin h (lin_eq_zero (by omega) hle h4 h hV) j
    · have hV' : ∀ a ∈ V n (n - k), MvPolynomial.eval a h = 0 := by
        rw [← V_symm hk hkn]
        exact hV
      have h4 : 3 ≤ n - (n - k) := by
        by_contra h5
        exact h3 (by omega) (by omega)
      exact coeff_eq_zero_of_lin h (lin_eq_zero (by omega) (by omega) h4 h hV') j
  · rintro (rfl | h | ⟨rfl, rfl⟩)
    · exact exists_one hn
    · have h1 : n - k = 1 := by omega
      rw [V_symm hk hkn, h1]
      exact exists_one hn
    · exact exists_four_two

/-- The clause of the statement about `P`, from the four properties of `P`. -/
theorem linear_term_iff (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n - 1)
    (P : MvPolynomial (Fin (n - 1)) ℂ)
    (hPV : ∀ a, a ∈ V n k ↔ MvPolynomial.eval a P = 0)
    (hdvd : ∀ h : MvPolynomial (Fin (n - 1)) ℂ, (∀ a ∈ V n k, MvPolynomial.eval a h = 0) → P ∣ h)
    (hP0 : MvPolynomial.constantCoeff P = 0) :
    (∃ j : Fin (n - 1), MvPolynomial.coeff (Finsupp.single j 1) P ≠ 0) ↔
      (k = 1 ∨ k = n - 1 ∨ (n = 4 ∧ k = 2)) := by
  rw [← hform n k hn hk hkn]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨P, fun a ha => (hPV a).1 ha, j, hj⟩
  · rintro ⟨h, hV, j, hj⟩
    refine ⟨j, fun hPj => hj ?_⟩
    obtain ⟨r, rfl⟩ := hdvd h hV
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx' : x.1 + x.2 = Finsupp.single j 1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    have hP0' : MvPolynomial.coeff 0 P = 0 := by
      simpa [MvPolynomial.constantCoeff_eq] using hP0
    have hval : ∀ i, x.1 i + x.2 i = (Finsupp.single j 1 : Fin (n - 1) →₀ ℕ) i := fun i => by
      rw [← hx', Finsupp.add_apply]
    by_cases hx1 : x.1 j = 0
    · have h0 : x.1 = 0 := by
        ext i
        have hi := hval i
        by_cases hij : i = j
        · rw [hij, hx1, Finsupp.zero_apply]
        · rw [Finsupp.single_eq_of_ne hij] at hi
          rw [Finsupp.zero_apply]
          omega
      rw [h0, hP0', zero_mul]
    · have h1 : x.1 = Finsupp.single j 1 := by
        ext i
        have hi := hval i
        by_cases hij : i = j
        · subst hij
          rw [Finsupp.single_eq_same] at hi ⊢
          omega
        · rw [Finsupp.single_eq_of_ne hij] at hi ⊢
          omega
      rw [h1, hPj, zero_mul]

end Mo229254

namespace OMA.P_mo_229254_c2

open Polynomial

lemma coeff_poly (n : ℕ) (a : Fin (n - 1) → ℂ) (m : ℕ) :
    (poly n a).coeff m = (if m = n then 1 else 0) +
      (∑ j : Fin (n - 1), if m = n - (j.val + 1) then
        (-1 : ℂ) ^ (j.val + 1) * (a j + (n.choose (j.val + 1) : ℂ)) else 0) +
      (if m = 0 then (-1 : ℂ) ^ n else 0) := by
  simp only [poly, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow, coeff_C]

lemma coeff_poly_top (n : ℕ) (hn : 1 ≤ n) (a : Fin (n - 1) → ℂ) : (poly n a).coeff n = 1 := by
  rw [coeff_poly]
  have h1 : ∀ j : Fin (n - 1), ¬ (n = n - (j.val + 1)) := fun j => by have := j.2; omega
  have h2 : n ≠ 0 := by omega
  simp [h1, h2]

lemma coeff_poly_zero (n : ℕ) (hn : 1 ≤ n) (a : Fin (n - 1) → ℂ) :
    (poly n a).coeff 0 = (-1 : ℂ) ^ n := by
  rw [coeff_poly]
  have h1 : ∀ j : Fin (n - 1), ¬ (0 = n - (j.val + 1)) := fun j => by have := j.2; omega
  have h2 : (0:ℕ) ≠ n := by omega
  simp [h1, h2]

lemma coeff_poly_mid (n : ℕ) (a : Fin (n - 1) → ℂ) (j : Fin (n - 1)) :
    (poly n a).coeff (n - (j.val + 1)) =
      (-1 : ℂ) ^ (j.val + 1) * (a j + (n.choose (j.val + 1) : ℂ)) := by
  have hj := j.2
  rw [coeff_poly, Finset.sum_eq_single j]
  · have h2 : n - (j.val + 1) ≠ n := by omega
    have h3 : n - (j.val + 1) ≠ 0 := by omega
    simp [h2, h3]
  · intro b _ hb; have : ¬ (n - (j.val + 1) = n - (b.val + 1)) := by
      intro h; apply hb; ext; have := b.2; omega
    simp [this]
  · simp

lemma natDegree_poly (n : ℕ) (hn : 1 ≤ n) (a : Fin (n - 1) → ℂ) : (poly n a).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]; intro m hm
    rw [coeff_poly]
    have h1 : ∀ j : Fin (n - 1), ¬ (m = n - (j.val + 1)) := fun j => by
      have := j.2; omega
    have h2 : m ≠ n := by omega
    have h3 : m ≠ 0 := by omega
    simp [h1, h2, h3]
  · rw [coeff_poly_top n hn]; exact one_ne_zero

lemma monic_poly (n : ℕ) (hn : 1 ≤ n) (a : Fin (n - 1) → ℂ) : (poly n a).Monic := by
  rw [Monic, leadingCoeff, natDegree_poly n hn, coeff_poly_top n hn]

lemma card_roots_poly (n : ℕ) (hn : 1 ≤ n) (a : Fin (n - 1) → ℂ) :
    Multiset.card (poly n a).roots = n := by
  have := splits_iff_card_roots.mp (IsAlgClosed.splits (poly n a))
  rwa [natDegree_poly n hn] at this

/-- Vieta for `poly`. -/
lemma esymm_roots_poly (n : ℕ) (hn : 1 ≤ n) (a : Fin (n - 1) → ℂ) (j : Fin (n - 1)) :
    (poly n a).roots.esymm (j.val + 1) = a j + (n.choose (j.val + 1) : ℂ) := by
  have hj := j.2
  have h := coeff_eq_esymm_roots_of_card (p := poly n a)
    (by rw [card_roots_poly n hn, natDegree_poly n hn]) (k := n - (j.val + 1))
    (by rw [natDegree_poly n hn]; omega)
  rw [coeff_poly_mid, (monic_poly n hn a).leadingCoeff, natDegree_poly n hn,
    show n - (n - (j.val + 1)) = j.val + 1 by omega, one_mul] at h
  have hu : ((-1 : ℂ) ^ (j.val + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact (mul_left_cancel₀ hu h).symm

lemma esymm_roots_poly_top (n : ℕ) (hn : 1 ≤ n) (a : Fin (n - 1) → ℂ) :
    (poly n a).roots.esymm n = 1 := by
  have h := coeff_eq_esymm_roots_of_card (p := poly n a)
    (by rw [card_roots_poly n hn, natDegree_poly n hn]) (k := 0) (Nat.zero_le _)
  rw [coeff_poly_zero n hn, (monic_poly n hn a).leadingCoeff, natDegree_poly n hn,
    Nat.sub_zero, one_mul] at h
  have hu : ((-1 : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h' : (-1 : ℂ) ^ n * (poly n a).roots.esymm n = (-1 : ℂ) ^ n * 1 := by rw [mul_one]; exact h.symm
  exact mul_left_cancel₀ hu h'


end OMA.P_mo_229254_c2

namespace OMA.P_mo_229254_c2

open MvPolynomial

/-- `∏_{|T| = k} (∏_{i ∈ T} x_i - 1)` in `n` variables. -/
noncomputable def Qsym (n k : ℕ) : MvPolynomial (Fin n) ℂ :=
  ∏ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (∏ i ∈ T, X i - 1)

lemma Qsym_isSymmetric (n k : ℕ) : (Qsym n k).IsSymmetric := by
  intro e
  simp only [Qsym, map_prod, map_sub, map_one, rename_X]
  refine Finset.prod_nbij' (fun T => T.map e.toEmbedding) (fun T => T.map e.symm.toEmbedding)
    ?_ ?_ ?_ ?_ ?_
  · intro T hT; simp only [Finset.mem_powersetCard] at hT ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_map]; exact hT.2⟩
  · intro T hT; simp only [Finset.mem_powersetCard] at hT ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_map]; exact hT.2⟩
  · intro T _; simp [Finset.map_map]
  · intro T _; simp [Finset.map_map]
  · intro T _; simp [Finset.prod_map]

/-- `Qsym` written in the elementary symmetric polynomials. -/
noncomputable def Qhat (n k : ℕ) : MvPolynomial (Fin n) ℂ :=
  (esymmAlgEquiv (Fin n) ℂ (Fintype.card_fin n)).symm ⟨Qsym n k, Qsym_isSymmetric n k⟩

lemma aeval_Qhat (n k : ℕ) :
    aeval (fun i : Fin n => esymm (Fin n) ℂ (i + 1)) (Qhat n k) = Qsym n k := by
  have h := congrArg Subtype.val
    ((esymmAlgEquiv (Fin n) ℂ (Fintype.card_fin n)).apply_symm_apply
      ⟨Qsym n k, Qsym_isSymmetric n k⟩)
  rw [esymmAlgEquiv_apply, esymmAlgHom_apply] at h
  exact h

lemma eval_aeval_mv {m l : ℕ} (x : Fin l → ℂ) (g : Fin m → MvPolynomial (Fin l) ℂ)
    (p : MvPolynomial (Fin m) ℂ) :
    eval x (aeval g p) = eval (fun i => eval x (g i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]

lemma eval_Qhat (n k : ℕ) (f : Fin n → ℂ) :
    eval (fun i : Fin n => (Finset.univ.val.map f).esymm (i + 1)) (Qhat n k) =
      ∏ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (∏ i ∈ T, f i - 1) := by
  have h := congrArg (eval f) (aeval_Qhat n k)
  rw [eval_aeval_mv] at h
  have e : (fun i : Fin n => eval f (esymm (Fin n) ℂ (i + 1))) =
      fun i : Fin n => (Finset.univ.val.map f).esymm (i + 1) := by
    funext i
    have := aeval_esymm_eq_multiset_esymm (σ := Fin n) (R := ℂ) (S := ℂ) (i + 1) f
    rw [← this]; rfl
  rw [e] at h
  rw [h, Qsym]; simp [map_prod]

/-- `Qsym` in the coordinates `a` of the question. -/
noncomputable def Qa (n k : ℕ) : MvPolynomial (Fin (n - 1)) ℂ :=
  aeval (fun i : Fin n => if h : i.val < n - 1 then X ⟨i.val, h⟩ + C (n.choose (i.val + 1) : ℂ)
    else 1) (Qhat n k)

lemma eval_Qa (n k : ℕ) (hn : 1 ≤ n) (a : Fin (n - 1) → ℂ) (f : Fin n → ℂ)
    (h1 : ∀ j : Fin (n - 1), a j + (n.choose (j.val + 1) : ℂ) =
      (Finset.univ.val.map f).esymm (j.val + 1))
    (h2 : (Finset.univ.val.map f).esymm n = 1) :
    eval a (Qa n k) =
      ∏ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (∏ i ∈ T, f i - 1) := by
  rw [Qa, eval_aeval_mv, ← eval_Qhat]
  refine congrArg (fun g => eval g (Qhat n k)) (funext fun i => ?_)
  by_cases h : i.val < n - 1
  · simp only [h, dite_true, map_add, eval_X, eval_C]
    exact h1 ⟨i.val, h⟩
  · simp only [h, dite_false, map_one]
    have : i.val + 1 = n := by have := i.2; omega
    rw [this, h2]

/-- A list of the roots. -/
lemma exists_enum (n : ℕ) (r : Multiset ℂ) (hr : Multiset.card r = n) :
    ∃ f : Fin n → ℂ, Finset.univ.val.map f = r := by
  have hl : r.toList.length = n := by rw [Multiset.length_toList, hr]
  refine ⟨fun i => r.toList.get (Fin.cast hl.symm i), ?_⟩
  rw [Fin.univ_val_map]
  conv_rhs => rw [← Multiset.coe_toList r]
  congr 1
  apply List.ext_get (by simp [hl])
  intro i h1 h2
  simp

lemma exists_sub_iff {n k : ℕ} (f : Fin n → ℂ) :
    (∃ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ T, f i = 1) ↔
      ∃ s : Multiset ℂ, s ≤ Finset.univ.val.map f ∧ Multiset.card s = k ∧ s.prod = 1 := by
  constructor
  · rintro ⟨T, hT, hp⟩
    rw [Finset.mem_powersetCard] at hT
    refine ⟨T.val.map f, Multiset.map_le_map (Finset.val_le_iff.mpr hT.1), ?_, ?_⟩
    · rw [Multiset.card_map]; exact hT.2
    · rw [← hp, Finset.prod_eq_multiset_prod]
  · rintro ⟨s, hs, hc, hp⟩
    have hm : s ∈ Multiset.powersetCard k (Finset.univ.val.map f) :=
      Multiset.mem_powersetCard.mpr ⟨hs, hc⟩
    rw [Multiset.powersetCard_map, Multiset.mem_map] at hm
    obtain ⟨t, ht, rfl⟩ := hm
    rw [Multiset.mem_powersetCard] at ht
    have hnd : t.Nodup := Multiset.nodup_of_le ht.1 Finset.univ.nodup
    refine ⟨⟨t, hnd⟩, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]; exact ⟨Finset.subset_univ _, ht.2⟩
    · rw [← hp, Finset.prod_eq_multiset_prod]

lemma mem_V_iff_Qa (n k : ℕ) (hn : 1 ≤ n) (a : Fin (n - 1) → ℂ) :
    a ∈ V n k ↔ eval a (Qa n k) = 0 := by
  obtain ⟨f, hf⟩ := exists_enum n _ (card_roots_poly n hn a)
  rw [eval_Qa n k hn a f (fun j => by rw [hf, esymm_roots_poly n hn]) (by rw [hf, esymm_roots_poly_top n hn]),
    Finset.prod_eq_zero_iff]
  simp only [sub_eq_zero]
  rw [exists_sub_iff, hf]
  rfl

lemma esymm_map_univ (n m : ℕ) (f : Fin n → ℂ) :
    (Finset.univ.val.map f).esymm m = eval f (esymm (Fin n) ℂ m) := by
  rw [← aeval_esymm_eq_multiset_esymm (σ := Fin n) (R := ℂ) (S := ℂ) m f]; rfl

lemma esymm_ones (n m : ℕ) :
    (Finset.univ.val.map (fun _ : Fin n => (1 : ℂ))).esymm m = (n.choose m : ℂ) := by
  rw [esymm_map_univ]
  simp [esymm, Finset.card_powersetCard]

lemma esymm_map_univ_top (n : ℕ) (f : Fin n → ℂ) :
    (Finset.univ.val.map f).esymm n = ∏ i, f i := by
  have gen : ∀ s : Multiset ℂ, s.esymm (Multiset.card s) = s.prod := by
    intro s; rw [Multiset.esymm, Multiset.powersetCard_self]; simp
  have hc : Multiset.card (Finset.univ.val.map f) = n := by simp
  have := gen (Finset.univ.val.map f)
  rw [hc] at this
  rw [this, Finset.prod_eq_multiset_prod]

lemma Qa_eval_zero (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n) : eval 0 (Qa n k) = 0 := by
  rw [eval_Qa n k hn 0 (fun _ => 1) (fun j => by rw [esymm_ones]; simp)
    (by rw [esymm_ones]; simp)]
  rw [Finset.prod_eq_zero_iff]
  obtain ⟨T, hT⟩ := (Finset.powersetCard_nonempty (s := (Finset.univ : Finset (Fin n)))).mpr
    (by simpa using hk)
  exact ⟨T, hT, by simp⟩

lemma Qa_ne_zero (n k : ℕ) (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hk : k ≤ n - 1) : Qa n k ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : m + 1 - 1 = m := by omega
  set c : ℂ := ((2 : ℂ) ^ m)⁻¹ with hc
  let f : Fin (m + 1) → ℂ := fun i => if i = 0 then c else 2
  have h2m : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero
  have hprodT : ∀ T : Finset (Fin (m + 1)), ∏ i ∈ T, f i =
      c ^ (T.filter (· = 0)).card * 2 ^ (T.filter (fun i => ¬ i = 0)).card := by
    intro T; simp only [f]; rw [Finset.prod_ite]; simp [Finset.prod_const]
  have hall : ∏ i, f i = 1 := by
    rw [hprodT]
    have h1 : (Finset.univ.filter (fun i : Fin (m + 1) => i = 0)).card = 1 := by
      rw [Finset.filter_eq' Finset.univ (0 : Fin (m + 1))]; simp
    have h2 : (Finset.univ.filter (fun i : Fin (m + 1) => ¬ i = 0)).card = m := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (m + 1))))
        (fun i : Fin (m + 1) => i = 0)
      simp only [Finset.card_univ, Fintype.card_fin] at this; omega
    rw [h1, h2, pow_one, hc, inv_mul_cancel₀ h2m]
  intro hQ
  have h0 := congrArg (eval (fun j : Fin (m + 1 - 1) =>
    (Finset.univ.val.map f).esymm (j.val + 1) - ((m + 1).choose (j.val + 1) : ℂ))) hQ
  rw [eval_Qa (m + 1) k (by omega) _ f (fun j => by ring)
    (by rw [esymm_map_univ_top, hall]), map_zero, Finset.prod_eq_zero_iff] at h0
  obtain ⟨T, hT, hT1⟩ := h0
  rw [Finset.mem_powersetCard] at hT
  rw [sub_eq_zero, hprodT] at hT1
  have hsum := Finset.card_filter_add_card_filter_not (s := T) (fun i : Fin (m + 1) => i = 0)
  have hle : (T.filter (· = 0)).card ≤ 1 := by
    calc (T.filter (· = 0)).card ≤ ({0} : Finset (Fin (m + 1))).card := by
          apply Finset.card_le_card; intro i; simp
      _ = 1 := by simp
  rcases Nat.lt_or_ge (T.filter (· = 0)).card 1 with ha | ha
  · have ha0 : (T.filter (· = 0)).card = 0 := by omega
    rw [ha0, pow_zero, one_mul] at hT1
    have : ((2 ^ (T.filter (fun i => ¬ i = 0)).card : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by
      push_cast; exact hT1
    have := Nat.pow_eq_one.mp (Nat.cast_injective this)
    omega
  · have ha1 : (T.filter (· = 0)).card = 1 := by omega
    rw [ha1, pow_one, hc, inv_mul_eq_one₀ h2m] at hT1
    have : ((2 ^ m : ℕ) : ℂ) = ((2 ^ (T.filter (fun i => ¬ i = 0)).card : ℕ) : ℂ) := by
      push_cast; exact hT1
    have := Nat.pow_right_injective (le_refl 2) (Nat.cast_injective this)
    omega

theorem partF (n k : ℕ) (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hk : k ≤ n - 1) :
    ∃ P : MvPolynomial (Fin (n - 1)) ℂ,
      P ≠ 0 ∧ (∀ a, a ∈ V n k ↔ MvPolynomial.eval a P = 0) ∧
      (∀ h : MvPolynomial (Fin (n - 1)) ℂ, (∀ a ∈ V n k, MvPolynomial.eval a h = 0) → P ∣ h) ∧
      MvPolynomial.constantCoeff P = 0 := by
  classical
  let _ : NormalizationMonoid (MvPolynomial (Fin (n - 1)) ℂ) :=
    (UniqueFactorizationMonoid.strongNormalizationMonoid).toNormalizationMonoid
  have hQ := Qa_ne_zero n k hn hk1 hk
  set Q := Qa n k with hQdef
  have hz : ∀ x, eval x (UniqueFactorizationMonoid.radical Q) = 0 ↔ eval x Q = 0 := by
    intro x; constructor
    · intro h
      obtain ⟨c, hc⟩ := UniqueFactorizationMonoid.radical_dvd_self (a := Q)
      rw [hc, map_mul, h, zero_mul]
    · intro h
      obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hQ
      rw [← hu, map_mul] at h
      have hp : eval x (UniqueFactorizationMonoid.normalizedFactors Q).prod = 0 := by
        rcases mul_eq_zero.mp h with h | h
        · exact h
        · exact absurd h ((u.isUnit.map (eval x)).ne_zero)
      rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hp
      obtain ⟨p, hp, hp0⟩ := hp
      have hd : p ∣ UniqueFactorizationMonoid.radical Q := by
        unfold UniqueFactorizationMonoid.radical
        exact Finset.dvd_prod_of_mem id (UniqueFactorizationMonoid.mem_primeFactors.mpr hp)
      obtain ⟨c, hc⟩ := hd
      rw [hc, map_mul, hp0, zero_mul]
  refine ⟨UniqueFactorizationMonoid.radical Q, UniqueFactorizationMonoid.radical_ne_zero,
    fun a => by rw [hz, hQdef, ← mem_V_iff_Qa n k (by omega)], ?_, ?_⟩
  · intro h hh
    have hmem : h ∈ vanishingIdeal ℂ (zeroLocus ℂ (Ideal.span {Q})) := by
      rw [mem_vanishingIdeal_iff]; intro x hx
      rw [mem_zeroLocus_iff] at hx
      have := hx _ (Ideal.mem_span_singleton_self _)
      have h' : eval x Q = 0 := this
      exact hh x ((mem_V_iff_Qa n k (by omega) x).mpr h')
    rw [vanishingIdeal_zeroLocus_eq_radical] at hmem
    obtain ⟨m, hm⟩ := hmem
    rw [Ideal.mem_span_singleton] at hm
    exact UniqueFactorizationMonoid.isRadical_radical m h
      (UniqueFactorizationMonoid.radical_dvd_self.trans hm)
  · rw [← eval_zero']
    exact (hz _).mpr (Qa_eval_zero n k (by omega) (by omega))

/-! ### Linear-term part

The linear-term clause comes from `Mo229254.linear_term_iff` above (the short route,
plans/mo-229254-c2/short/HForm.lean on claude/project-thread-w5m9bz, commit aec5cd4b5). -/

theorem linear_term_iff (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n - 1)
    (P : MvPolynomial (Fin (n - 1)) ℂ)
    (hPV : ∀ a, a ∈ V n k ↔ MvPolynomial.eval a P = 0)
    (hdvd : ∀ h : MvPolynomial (Fin (n - 1)) ℂ, (∀ a ∈ V n k, MvPolynomial.eval a h = 0) → P ∣ h)
    (hP0 : MvPolynomial.constantCoeff P = 0) :
    (∃ j : Fin (n - 1), MvPolynomial.coeff (Finsupp.single j 1) P ≠ 0) ↔
      (k = 1 ∨ k = n - 1 ∨ (n = 4 ∧ k = 2)) :=
  Mo229254.linear_term_iff n k hn hk hkn P hPV hdvd hP0

/-! ### Assembly -/

theorem assemble : ∀ n k : ℕ, 2 ≤ n → 1 ≤ k → k ≤ n - 1 →
    ∃ P : MvPolynomial (Fin (n - 1)) ℂ,
      P ≠ 0 ∧
      (∀ a, a ∈ V n k ↔ MvPolynomial.eval a P = 0) ∧
      (∀ h : MvPolynomial (Fin (n - 1)) ℂ, (∀ a ∈ V n k, MvPolynomial.eval a h = 0) → P ∣ h) ∧
      MvPolynomial.constantCoeff P = 0 ∧
      ((∃ j : Fin (n - 1), MvPolynomial.coeff (Finsupp.single j 1) P ≠ 0) ↔
        (k = 1 ∨ k = n - 1 ∨ (n = 4 ∧ k = 2))) := by
  intro n k hn hk1 hk
  obtain ⟨P, hP0, hPV, hPd, hPc⟩ := partF n k hn hk1 hk
  exact ⟨P, hP0, hPV, hPd, hPc, linear_term_iff n k hn hk1 hk P hPV hPd hPc⟩

end OMA.P_mo_229254_c2

theorem OMA.solution : type_of% @OMA.S_mo_229254_c2.main := OMA.P_mo_229254_c2.assemble
