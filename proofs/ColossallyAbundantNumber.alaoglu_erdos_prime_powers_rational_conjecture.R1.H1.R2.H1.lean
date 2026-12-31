import OMAReductions.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1_H1_R2

/-
Proof of Lindemann's theorem (`w ≠ 0` algebraic over `ℚ` implies `Complex.exp w`
transcendental over `ℚ`) for
`ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture.R1.H1.R2.H1`.

Following Hermite, Lindemann, and Baker's Galois-invariant product method:
1. Embed the splitting field `P.SplittingField` of `P = minpoly ℚ w` into `ℂ`.
2. From an algebraic relation for `Complex.exp w`, take the product over the Galois
   group to obtain a nonempty Galois-invariant exponential relation
   `∑ β ∈ B, C β * exp (ι β) = 0` with nonzero integer coefficients `C β`.
3. Clear denominators with `a > 0` so every `a * β` is integral over `ℤ`.
4. For a sufficiently large prime `p`, construct Baker polynomials `h_r` and split
   `K_r = A_r + p * U_r` using Hasse derivatives, proving `∏ r ∈ B, K_r` is a nonzero
   rational integer (hence `1 ≤ ∏ ‖ι (K_r)‖`).
5. Bound each `‖ι (K_r)‖ < 1` via a real-parameter FTC identity on `[0, 1]`, yielding a
   contradiction.
-/

-- Step ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture.R1.H1.R2.H1: hypothesis H1 of reduction ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture.R1.H1.R2
-- Credit: @csjune
-- H1 := ∀ w : ℂ, w ≠ 0 → IsAlgebraic ℚ w → Transcendental ℚ (Complex.exp w)

namespace OMA.P_ColossallyAbundantNumber_R1_H1_R2_H1

open Polynomial IntermediateField Complex Finset
open scoped BigOperators

/-- An element of a finite Galois extension of `ℚ` that is fixed by all Galois automorphisms
and integral over `ℤ` is an integer. -/
private lemma fixed_integral_mem_int {L : Type*} [Field L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] [IsGalois ℚ L] {x : L}
    (hfix : ∀ σ : L ≃ₐ[ℚ] L, σ x = x) (hint : IsIntegral ℤ x) :
    ∃ z : ℤ, (z : L) = x := by
  have hx_mem : x ∈ IntermediateField.fixedField (⊥ : IntermediateField ℚ L).fixingSubgroup := by
    rw [IntermediateField.mem_fixedField_iff]
    intro σ _
    exact hfix σ
  rw [IsGalois.fixedField_fixingSubgroup] at hx_mem
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hx_mem
  have hq_int : IsIntegral ℤ q := by
    rw [← isIntegral_algebraMap_iff (algebraMap ℚ L).injective, hq]
    exact hint
  obtain ⟨z, hz⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hq_int
  refine ⟨z, ?_⟩
  rw [← hq, ← hz]
  simp

/-- Clearing denominators of a monic rational polynomial yields a positive integer `a`
such that `a * x` is integral over `ℤ` for every root `x` in any `ℚ`-algebra. -/
private lemma exists_pos_nat_mul_isIntegral {L : Type*} [Field L] [Algebra ℚ L]
    (P : ℚ[X]) (hP : P.Monic) :
    ∃ a : ℕ, 0 < a ∧ ∀ x : L, Polynomial.aeval x P = 0 → IsIntegral ℤ ((a : L) * x) := by
  let d := P.natDegree
  let a : ℕ := ∏ i ∈ Finset.range d, (P.coeff i).den
  have ha : 0 < a := Finset.prod_pos fun i _ => (P.coeff i).den_pos
  refine ⟨a, ha, fun x hx => ?_⟩
  let c : ℕ → ℤ := fun i =>
    (P.coeff i).num * ((a / (P.coeff i).den : ℕ) : ℤ) * (a : ℤ) ^ (d - i - 1)
  let Q : ℤ[X] := Polynomial.X ^ d + ∑ i ∈ Finset.range d, Polynomial.C (c i) * Polynomial.X ^ i
  have hQ_monic : Q.Monic := by
    apply Polynomial.monic_X_pow_add
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hid : i < d := Finset.mem_range.mp hi
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
  have hc_rat : ∀ i ∈ Finset.range d, (c i : ℚ) = P.coeff i * (a : ℚ) ^ (d - i) := by
    intro i hi
    have hid : i < d := Finset.mem_range.mp hi
    let r : ℚ := P.coeff i
    have hdvd : r.den ∣ a := Finset.dvd_prod_of_mem _ hi
    have hden_ne : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_pos.ne'
    have hmul : ((a / r.den : ℕ) : ℚ) * (r.den : ℚ) = (a : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hnum : (r.num : ℚ) = r * (r.den : ℚ) := by
      have hnd := Rat.num_div_den r
      exact (div_eq_iff hden_ne).mp hnd
    have hsub : d - i = (d - i - 1) + 1 := by omega
    change ((r.num * ((a / r.den : ℕ) : ℤ) * (a : ℤ) ^ (d - i - 1) : ℤ) : ℚ) = r * (a : ℚ) ^ (d - i)
    push_cast
    rw [hnum, hsub, pow_succ]
    calc
      r * (r.den : ℚ) * ((a / r.den : ℕ) : ℚ) * (a : ℚ) ^ (d - i - 1)
        = r * (((a / r.den : ℕ) : ℚ) * (r.den : ℚ)) * (a : ℚ) ^ (d - i - 1) := by ring
      _ = r * (a : ℚ) * (a : ℚ) ^ (d - i - 1) := by rw [hmul]
      _ = r * ((a : ℚ) ^ (d - i - 1) * (a : ℚ)) := by ring
  have hQ_eval : Polynomial.aeval ((a : L) * x) Q = 0 := by
    have hP_expand : P = Polynomial.X ^ d + ∑ i ∈ Finset.range d, Polynomial.C (P.coeff i) * Polynomial.X ^ i := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
      rw [Finset.sum_range_succ, hP.coeff_natDegree, map_one, one_mul, add_comm]
    have hP_eval : x ^ d + ∑ i ∈ Finset.range d, (algebraMap ℚ L (P.coeff i)) * x ^ i = 0 := by
      have h0 := hx
      nth_rw 1 [hP_expand] at h0
      simpa only [map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C] using h0
    have hQ_eq : Polynomial.aeval ((a : L) * x) Q =
        (a : L) ^ d * (x ^ d + ∑ i ∈ Finset.range d, (algebraMap ℚ L (P.coeff i)) * x ^ i) := by
      dsimp only [Q]
      simp only [map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C]
      rw [mul_add, Finset.mul_sum, mul_pow]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hid : i < d := Finset.mem_range.mp hi
      have hci : (algebraMap ℤ L (c i)) = algebraMap ℚ L (c i : ℚ) := by simp
      rw [hci, hc_rat i hi, map_mul, map_pow, map_natCast, mul_pow]
      have hexp : (a : L) ^ (d - i) * (a : L) ^ i = (a : L) ^ d := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hid)]
      calc
        algebraMap ℚ L (P.coeff i) * (a : L) ^ (d - i) * ((a : L) ^ i * x ^ i)
          = algebraMap ℚ L (P.coeff i) * ((a : L) ^ (d - i) * (a : L) ^ i) * x ^ i := by ring
        _ = (a : L) ^ d * (algebraMap ℚ L (P.coeff i) * x ^ i) := by rw [hexp]; ring
    rw [hQ_eq, hP_eval, mul_zero]
  exact ⟨Q, hQ_monic, hQ_eval⟩

/-- A nonzero algebraic complex number is a root of a polynomial over `ℤ` of degree `≥ 1`
with nonzero constant and leading coefficients. -/
private lemma exists_int_poly_nonzero_const_lead {z : ℂ} (hz : z ≠ 0) (halg : IsAlgebraic ℚ z) :
    ∃ Q : ℤ[X], Q.coeff 0 ≠ 0 ∧ 1 ≤ Q.natDegree ∧ Q.coeff Q.natDegree ≠ 0 ∧ Polynomial.aeval z Q = 0 := by
  obtain ⟨p, hp0, hpeval⟩ := halg
  let D : ℕ := ∏ i ∈ Finset.range (p.natDegree + 1), (p.coeff i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (p.coeff i).den_pos
  let q₀ : ℤ[X] := ∑ i ∈ Finset.range (p.natDegree + 1),
    Polynomial.C ((p.coeff i).num * ((D / (p.coeff i).den : ℕ) : ℤ)) * Polynomial.X ^ i
  have hq₀_map : q₀.map (algebraMap ℤ ℚ) = Polynomial.C (D : ℚ) * p := by
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    have hcoeff : q₀.coeff n =
        if n < p.natDegree + 1 then (p.coeff n).num * ((D / (p.coeff n).den : ℕ) : ℤ) else 0 := by
      dsimp only [q₀]
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hn : n < p.natDegree + 1
      · rw [if_pos hn, Finset.sum_eq_single n]
        · simp
        · intro i _ hne; exact if_neg hne.symm
        · intro hnot; exact (hnot (Finset.mem_range.mpr hn)).elim
      · rw [if_neg hn]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hid : i < p.natDegree + 1 := Finset.mem_range.mp hi
        exact if_neg (by omega)
    rw [hcoeff]
    split_ifs with hn
    · let r : ℚ := p.coeff n
      have hdvd : r.den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hn)
      have hden_ne : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_pos.ne'
      have hmul : ((D / r.den : ℕ) : ℚ) * (r.den : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hnum : (r.num : ℚ) = r * (r.den : ℚ) := (div_eq_iff hden_ne).mp (Rat.num_div_den r)
      change ((r.num * ((D / r.den : ℕ) : ℤ) : ℤ) : ℚ) = (D : ℚ) * r
      push_cast
      rw [hnum]
      calc
        r * (r.den : ℚ) * ((D / r.den : ℕ) : ℚ)
          = (((D / r.den : ℕ) : ℚ) * (r.den : ℚ)) * r := by ring
        _ = (D : ℚ) * r := by rw [hmul]
    · have hcoeff0 : p.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hcoeff0]
  have hq₀_ne : q₀ ≠ 0 := by
    intro h0
    have : Polynomial.C (D : ℚ) * p = 0 := by rw [← hq₀_map, h0, Polynomial.map_zero]
    rcases mul_eq_zero.mp this with hC | hp
    · exact (by exact_mod_cast hD_pos.ne' : (D : ℚ) ≠ 0) (Polynomial.C_eq_zero.mp hC)
    · exact hp0 hp
  have hq₀_eval : Polynomial.aeval z q₀ = 0 := by
    have h1 : Polynomial.aeval z (q₀.map (algebraMap ℤ ℚ)) = Polynomial.aeval z q₀ := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
      congr 1
    rw [← h1, hq₀_map, map_mul, hpeval, mul_zero]
  suffices hred : ∀ n : ℕ, ∀ q : ℤ[X], q.natDegree ≤ n → q ≠ 0 → Polynomial.aeval z q = 0 →
      ∃ Q : ℤ[X], Q.coeff 0 ≠ 0 ∧ 1 ≤ Q.natDegree ∧ Q.coeff Q.natDegree ≠ 0 ∧ Polynomial.aeval z Q = 0 by
    exact hred q₀.natDegree q₀ le_rfl hq₀_ne hq₀_eval
  intro n
  induction n with
  | zero =>
    intro q hdeg hq0 hqev
    have hq_const : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    rw [hq_const, Polynomial.aeval_C] at hqev
    have hc0 : q.coeff 0 = 0 := by simpa using hqev
    rw [hq_const, hc0, map_zero] at hq0
    exact (hq0 rfl).elim
  | succ n ih =>
    intro q hdeg hq0 hqev
    by_cases hc0 : q.coeff 0 = 0
    · have hX : q = Polynomial.X * q.divX := by
        have h := Polynomial.X_mul_divX_add q
        rw [hc0, map_zero, add_zero] at h
        exact h.symm
      have hdiv_ne : q.divX ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hX
        exact hq0 hX
      have hdiv_ev : Polynomial.aeval z q.divX = 0 := by
        rw [hX, map_mul, Polynomial.aeval_X] at hqev
        exact (mul_eq_zero.mp hqev).resolve_left hz
      have hdiv_deg : q.divX.natDegree ≤ n := by
        have h1 : q.natDegree = q.divX.natDegree + 1 := by
          conv_lhs => rw [hX]
          rw [Polynomial.natDegree_X_mul hdiv_ne]
        omega
      exact ih q.divX hdiv_deg hdiv_ne hdiv_ev
    · have hdeg_pos : 1 ≤ q.natDegree := by
        by_contra hlt
        have h0 : q.natDegree = 0 := by omega
        have hq_const : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
        rw [hq_const, Polynomial.aeval_C] at hqev
        exact hc0 (by simpa using hqev)
      exact ⟨q, hc0, hdeg_pos, Polynomial.leadingCoeff_ne_zero.mpr hq0, hqev⟩

/-- Given finitely many nonzero complex numbers, there exists a real `t` such that
`z.re + t * z.im ≠ 0` for all of them. -/
private lemma exists_real_avoiding_lines {ι : Type*} [Fintype ι] (v : ι → ℂ)
    (hv : ∀ i, v i ≠ 0) :
    ∃ t : ℝ, ∀ i, (v i).re + t * (v i).im ≠ 0 := by
  let bad : Finset ℝ := Finset.univ.image fun i => -(v i).re / (v i).im
  obtain ⟨t, _, ht⟩ := Set.infinite_univ.exists_notMem_finset bad
  refine ⟨t, fun i h0 => ?_⟩
  by_cases him : (v i).im = 0
  · rw [him, mul_zero, add_zero] at h0
    exact hv i (Complex.ext h0 him)
  · apply ht
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
    field_simp
    linarith

/-- `hasseDeriv` commutes with `Polynomial.map` along any ring homomorphism. -/
private lemma hasseDeriv_map_ringHom {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) (k : ℕ) (p : R[X]) :
    Polynomial.hasseDeriv k (p.map φ) = (Polynomial.hasseDeriv k p).map φ := by
  ext n
  simp [Polynomial.hasseDeriv_coeff, Polynomial.coeff_map, map_mul, map_natCast]

private lemma hasseDeriv_X_sub_C_one {R : Type*} [CommRing R] (c : R) :
    Polynomial.hasseDeriv 1 (Polynomial.X - Polynomial.C c) = 1 := by
  ext n
  rw [Polynomial.hasseDeriv_coeff]
  rcases n with _ | n
  · simp [Polynomial.coeff_X, Polynomial.coeff_one]
  · simp [Polynomial.coeff_X, Polynomial.coeff_one]

private lemma hasseDeriv_X_sub_C_ge_two {R : Type*} [CommRing R] (c : R) {j : ℕ} (hj : 2 ≤ j) :
    Polynomial.hasseDeriv j (Polynomial.X - Polynomial.C c) = 0 := by
  ext n
  rw [Polynomial.hasseDeriv_coeff]
  have h1 : (Polynomial.X : R[X]).coeff (n + j) = 0 := by
    rw [Polynomial.coeff_X, if_neg (by omega)]
  have h2 : (Polynomial.C c).coeff (n + j) = 0 := by
    rw [Polynomial.coeff_C, if_neg (by omega)]
  simp [Polynomial.coeff_sub, h1, h2]

/-- Evaluating the `k`-th Hasse derivative of `(X - C c) * q` at `c`. -/
private lemma eval_hasseDeriv_X_sub_C_mul {R : Type*} [CommRing R] (c : R) (q : R[X]) (k : ℕ) :
    Polynomial.eval c (Polynomial.hasseDeriv k ((Polynomial.X - Polynomial.C c) * q)) =
      if k = 0 then 0 else Polynomial.eval c (Polynomial.hasseDeriv (k - 1) q) := by
  rw [Polynomial.hasseDeriv_mul, Polynomial.eval_finsetSum]
  rcases k with _ | k
  · simp
  · rw [if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel]
    have hmem : (1, k) ∈ Finset.HasAntidiagonal.antidiagonal (k + 1) := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      omega
    rw [Finset.sum_eq_single (1, k)]
    · rw [Polynomial.eval_mul, hasseDeriv_X_sub_C_one, Polynomial.eval_one, one_mul]
    · intro ij hij hne
      have hsum : ij.1 + ij.2 = k + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      rcases ij with ⟨i, j⟩
      rcases i with _ | _ | i
      · simp [Polynomial.eval_mul]
      · exfalso
        apply hne
        exact Prod.ext rfl (by dsimp at hsum; omega)
      · simp [hasseDeriv_X_sub_C_ge_two c (by omega : 2 ≤ i + 2)]
    · intro hnot
      exact (hnot hmem).elim

/-- Evaluating the `k`-th Hasse derivative of `(X - C c) ^ e * q` at `c`. -/
private lemma eval_hasseDeriv_X_sub_C_pow_mul {R : Type*} [CommRing R] (c : R) (q : R[X]) :
    ∀ e k : ℕ,
      Polynomial.eval c (Polynomial.hasseDeriv k ((Polynomial.X - Polynomial.C c) ^ e * q)) =
        if k < e then 0 else Polynomial.eval c (Polynomial.hasseDeriv (k - e) q) := by
  intro e
  induction e with
  | zero =>
    intro k
    simp
  | succ e ih =>
    intro k
    rw [pow_succ', mul_assoc, eval_hasseDeriv_X_sub_C_mul]
    rcases k with _ | k
    · simp
    · rw [if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel, ih k]
      by_cases hke : k < e
      · rw [if_pos hke, if_pos (by omega)]
      · rw [if_neg hke, if_neg (by omega)]
        have hsub : k + 1 - (e + 1) = k - e := by omega
        rw [hsub]

/-- Chain rule for iterated derivatives of `q(a * X)`. -/
private lemma iterate_derivative_comp_C_mul_X {R : Type*} [CommRing R] (a : R) (q : R[X]) :
    ∀ k : ℕ,
      Polynomial.derivative^[k] (q.comp (Polynomial.C a * Polynomial.X)) =
        Polynomial.C (a ^ k) * (Polynomial.derivative^[k] q).comp (Polynomial.C a * Polynomial.X) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul, Polynomial.derivative_comp,
      Polynomial.derivative_C_mul_X, Function.iterate_succ_apply', pow_succ, map_mul]
    ring

/-- Polynomial degree bound after substituting `C a * X`. -/
private lemma natDegree_comp_C_mul_X_le {R : Type*} [CommRing R] (a : R) (q : R[X]) :
    (q.comp (Polynomial.C a * Polynomial.X)).natDegree ≤ q.natDegree := by
  calc
    (q.comp (Polynomial.C a * Polynomial.X)).natDegree
      ≤ q.natDegree * (Polynomial.C a * Polynomial.X).natDegree := Polynomial.natDegree_comp_le
    _ ≤ q.natDegree * 1 := by
      apply Nat.mul_le_mul_left
      calc
        (Polynomial.C a * Polynomial.X).natDegree
          ≤ (Polynomial.C a).natDegree + Polynomial.X.natDegree := Polynomial.natDegree_mul_le
        _ ≤ 0 + 1 := add_le_add (by rw [Polynomial.natDegree_C]) Polynomial.natDegree_X_le
        _ = 1 := zero_add 1
    _ = q.natDegree := Nat.mul_one _

private lemma hasDerivAt_eval_real_mul (p : ℂ[X]) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => p.eval ((x : ℂ) * z)) (p.derivative.eval ((t : ℂ) * z) * z) t := by
  have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) * z) z t := by
    simpa using Complex.ofRealCLM.hasDerivAt.mul_const z
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have h := ihp.fun_add ihq
    simpa only [Polynomial.eval_add, Polynomial.derivative_add, add_mul] using h
  | monomial n a =>
    rcases n with _ | n
    · simpa using hasDerivAt_const t a
    · have hpow : HasDerivAt (fun x : ℝ => a * ((x : ℂ) * z) ^ (n + 1))
          (a * (↑(n + 1) * ((t : ℂ) * z) ^ n * z)) t :=
        (hlin.pow (n + 1)).const_mul a
      have heq_f : (fun x : ℝ => (Polynomial.monomial (n + 1) a).eval ((x : ℂ) * z)) =
          (fun x : ℝ => a * ((x : ℂ) * z) ^ (n + 1)) := by
        ext x; simp [Polynomial.eval_monomial]
      have heq_d : (Polynomial.monomial (n + 1) a).derivative.eval ((t : ℂ) * z) * z =
          a * (↑(n + 1) * ((t : ℂ) * z) ^ n * z) := by
        rw [Polynomial.derivative_monomial, Polynomial.eval_monomial]
        push_cast
        ring
      rw [heq_f, heq_d]
      exact hpow

/-- Real-parameter FTC telescoping identity for a complex polynomial `g` of degree `≤ N`. -/
private lemma ftc_poly_exp (g : ℂ[X]) (N : ℕ) (hdeg : g.natDegree ≤ N) (z : ℂ) :
    (∑ k ∈ Finset.range (N + 1), (Polynomial.derivative^[k] g).eval z) -
      Complex.exp z * (∑ k ∈ Finset.range (N + 1), (Polynomial.derivative^[k] g).eval 0) =
      - ∫ t in (0 : ℝ)..1, z * Complex.exp ((1 - (t : ℂ)) * z) * g.eval ((t : ℂ) * z) := by
  let S : ℝ → ℂ := fun t =>
    ∑ k ∈ Finset.range (N + 1), (Polynomial.derivative^[k] g).eval ((t : ℂ) * z)
  let E : ℝ → ℂ := fun t => Complex.exp ((1 - (t : ℂ)) * z)
  let F : ℝ → ℂ := fun t => E t * S t
  have hE_deriv : ∀ t : ℝ, HasDerivAt E (E t * (-z)) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => (1 - (x : ℂ)) * z) (-z) t := by
      have hof : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have hsub : HasDerivAt (fun x : ℝ => (1 : ℂ) - (x : ℂ)) (0 - 1) t :=
        (hasDerivAt_const t (1 : ℂ)).sub hof
      simpa using hsub.mul_const z
    simpa only [E] using h1.cexp
  have hS_deriv : ∀ t : ℝ, HasDerivAt S
      (∑ k ∈ Finset.range (N + 1), (Polynomial.derivative^[k + 1] g).eval ((t : ℂ) * z) * z) t := by
    intro t
    have hterm : ∀ k ∈ Finset.range (N + 1),
        HasDerivAt (fun x : ℝ => (Polynomial.derivative^[k] g).eval ((x : ℂ) * z))
          ((Polynomial.derivative^[k + 1] g).eval ((t : ℂ) * z) * z) t := by
      intro k _
      simpa only [Function.iterate_succ_apply'] using
        hasDerivAt_eval_real_mul (Polynomial.derivative^[k] g) z t
    exact HasDerivAt.fun_sum hterm
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (-(z * E t * g.eval ((t : ℂ) * z))) t := by
    intro t
    have hmul := (hE_deriv t).mul (hS_deriv t)
    have hzero : Polynomial.derivative^[N + 1] g = 0 :=
      Polynomial.iterate_derivative_eq_zero (by omega)
    have htel : (∑ k ∈ Finset.range (N + 1), (Polynomial.derivative^[k + 1] g).eval ((t : ℂ) * z)) -
        (∑ k ∈ Finset.range (N + 1), (Polynomial.derivative^[k] g).eval ((t : ℂ) * z)) =
        -g.eval ((t : ℂ) * z) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_range_sub (fun k => (Polynomial.derivative^[k] g).eval ((t : ℂ) * z)),
        hzero, Polynomial.eval_zero, Function.iterate_zero_apply, zero_sub]
    have hval : E t * (-z) * S t +
        E t * (∑ k ∈ Finset.range (N + 1), (Polynomial.derivative^[k + 1] g).eval ((t : ℂ) * z) * z) =
        -(z * E t * g.eval ((t : ℂ) * z)) := by
      rw [← Finset.sum_mul]
      have hfac : E t * (-z) * S t +
          E t * ((∑ k ∈ Finset.range (N + 1), (Polynomial.derivative^[k + 1] g).eval ((t : ℂ) * z)) * z) =
          z * E t * ((∑ k ∈ Finset.range (N + 1), (Polynomial.derivative^[k + 1] g).eval ((t : ℂ) * z)) - S t) := by
        ring
      rw [hfac]
      dsimp only [S]
      rw [htel]
      ring
    rwa [hval] at hmul
  have hcont : Continuous fun t : ℝ => -(z * E t * g.eval ((t : ℂ) * z)) := by
    have h1 : Continuous E :=
      Complex.continuous_exp.comp ((continuous_const.sub Complex.continuous_ofReal).mul continuous_const)
    have h2 : Continuous fun t : ℝ => g.eval ((t : ℂ) * z) :=
      g.continuous.comp (Complex.continuous_ofReal.mul continuous_const)
    exact ((continuous_const.mul h1).mul h2).neg
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hF_deriv t) (hcont.intervalIntegrable 0 1)
  have hF1 : F 1 = ∑ k ∈ Finset.range (N + 1), (Polynomial.derivative^[k] g).eval z := by
    simp [F, E, S]
  have hF0 : F 0 = Complex.exp z * ∑ k ∈ Finset.range (N + 1), (Polynomial.derivative^[k] g).eval 0 := by
    simp [F, E, S]
  rw [hF1, hF0, intervalIntegral.integral_neg] at hint
  exact hint.symm

/-- Elementary growth lemma: there are arbitrarily large primes `p` such that
`C₀ * R ^ p < (p - 1)!`. -/
private lemma exists_prime_large_factorial_bound (C₀ R : ℝ) (_hC₀ : 0 ≤ C₀) (hR : 1 ≤ R) (D : ℕ) :
    ∃ p : ℕ, p.Prime ∧ D < p ∧ C₀ * R ^ p < ((p - 1).factorial : ℝ) := by
  let K : ℕ := Nat.ceil (2 * R) + 1
  have hKR : 2 * R ≤ (K : ℝ) := by
    have h1 : 2 * R ≤ (Nat.ceil (2 * R) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 * R) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.le_succ _
    linarith
  have hR_pos : 0 < R := by linarith
  have hstep : ∀ t : ℕ,
      (K.factorial : ℝ) * (2 : ℝ) ^ t * R ^ (K + t) ≤ ((K + t).factorial : ℝ) * R ^ K := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hle : 2 * R ≤ ((K + t + 1 : ℕ) : ℝ) := by
        have : (K : ℝ) ≤ ((K + t + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K ≤ K + t + 1)
        linarith
      calc
        (K.factorial : ℝ) * (2 : ℝ) ^ (t + 1) * R ^ (K + (t + 1))
          = ((K.factorial : ℝ) * (2 : ℝ) ^ t * R ^ (K + t)) * (2 * R) := by
            rw [pow_succ, show K + (t + 1) = (K + t) + 1 by omega, pow_succ]
            ring
        _ ≤ (((K + t).factorial : ℝ) * R ^ K) * ((K + t + 1 : ℕ) : ℝ) := by
            apply mul_le_mul ih hle (by positivity) (by positivity)
        _ = ((K + (t + 1)).factorial : ℝ) * R ^ K := by
            rw [show K + (t + 1) = (K + t) + 1 by omega, Nat.factorial_succ]
            push_cast
            ring
  let T : ℕ := Nat.ceil (C₀ * R ^ (K + 1)) + 1
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max D (K + T + 1) + 1)
  have hp_D : D < p := lt_of_le_of_lt (le_max_left _ _) (Nat.lt_of_succ_le hp_ge)
  have hp_KT : K + T + 1 < p := lt_of_le_of_lt (le_max_right _ _) (Nat.lt_of_succ_le hp_ge)
  refine ⟨p, hp_prime, hp_D, ?_⟩
  let t : ℕ := p - 1 - K
  have hKt : K + t = p - 1 := by omega
  have htT : T ≤ t := by omega
  have hT_gt : C₀ * R ^ (K + 1) < (T : ℝ) := by
    have h1 : C₀ * R ^ (K + 1) ≤ (Nat.ceil (C₀ * R ^ (K + 1)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (C₀ * R ^ (K + 1)) : ℝ) < (T : ℝ) := by
      exact_mod_cast Nat.lt_succ_self _
    linarith
  have ht_lt_pow : (T : ℝ) < (2 : ℝ) ^ t := by
    have h1 : T ≤ t := htT
    have h2 : t < 2 ^ t := Nat.lt_two_pow_self
    exact_mod_cast lt_of_le_of_lt h1 h2
  have hKfac_ge : (1 : ℝ) ≤ (K.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos K
  have hstrict : C₀ * R ^ (K + 1) < (K.factorial : ℝ) * (2 : ℝ) ^ t := by
    have h1 : C₀ * R ^ (K + 1) < (2 : ℝ) ^ t := lt_trans hT_gt ht_lt_pow
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) t]
  have hR_Kt_pos : 0 < R ^ (K + t) := pow_pos hR_pos _
  have hRK_pos : 0 < R ^ K := pow_pos hR_pos _
  have hprod_lt : C₀ * R ^ p * R ^ K < ((p - 1).factorial : ℝ) * R ^ K := by
    have hexp : R ^ p * R ^ K = R ^ (K + 1) * R ^ (K + t) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    calc
      C₀ * R ^ p * R ^ K = (C₀ * R ^ (K + 1)) * R ^ (K + t) := by rw [mul_assoc, hexp, ← mul_assoc]
      _ < ((K.factorial : ℝ) * (2 : ℝ) ^ t) * R ^ (K + t) := mul_lt_mul_of_pos_right hstrict hR_Kt_pos
      _ ≤ ((K + t).factorial : ℝ) * R ^ K := hstep t
      _ = ((p - 1).factorial : ℝ) * R ^ K := by rw [hKt]
  exact lt_of_mul_lt_mul_right hprod_lt hRK_pos.le

private noncomputable def bakerH {L : Type*} [CommRing L] [DecidableEq L]
    (B : Finset L) (a p : ℕ) (r : L) : L[X] :=
  (Polynomial.X - Polynomial.C ((a : L) * r)) ^ (p - 1) *
    ∏ j ∈ B.erase r, (Polynomial.X - Polynomial.C ((a : L) * j)) ^ p

private noncomputable def bakerG {L : Type*} [CommRing L] [DecidableEq L]
    (B : Finset L) (a p : ℕ) (r : L) : L[X] :=
  (bakerH B a p r).comp (Polynomial.C (a : L) * Polynomial.X)

private noncomputable def bakerA {L : Type*} [CommRing L] [DecidableEq L]
    (B : Finset L) (C : L → ℤ) (a p : ℕ) (r : L) : L :=
  (-(C r : L)) * (a : L) ^ (p - 1) * ∏ j ∈ B.erase r, ((a : L) * r - (a : L) * j) ^ p

private noncomputable def bakerU {L : Type*} [CommRing L] [DecidableEq L]
    (B : Finset L) (C : L → ℤ) (a p : ℕ) (r : L) : L :=
  -∑ s ∈ B, (C s : L) * ∑ k ∈ (Finset.range (B.card * p)).filter (fun k => p ≤ k),
      (a : L) ^ k * ((k.factorial / p.factorial : ℕ) : L) *
        Polynomial.eval ((a : L) * s) (Polynomial.hasseDeriv k (bakerH B a p r))

private noncomputable def bakerK {L : Type*} [CommRing L] [DecidableEq L]
    (B : Finset L) (C : L → ℤ) (a p : ℕ) (r : L) : L :=
  bakerA B C a p r + (p : L) * bakerU B C a p r

private lemma natDegree_X_sub_C_le_one {R : Type*} [CommRing R] (c : R) :
    (Polynomial.X - Polynomial.C c).natDegree ≤ 1 := by
  calc
    (Polynomial.X - Polynomial.C c).natDegree
      ≤ max Polynomial.X.natDegree (Polynomial.C c).natDegree := Polynomial.natDegree_sub_le _ _
    _ ≤ max 1 0 := max_le_max Polynomial.natDegree_X_le (by rw [Polynomial.natDegree_C])
    _ = 1 := rfl

private lemma pred_mul_add_eq {m p : ℕ} (hm : 0 < m) : (m - 1) * p + p = m * p := by
  cases m with
  | zero => omega
  | succ k => simp [Nat.add_mul]

private lemma bakerH_natDegree_le {L : Type*} [CommRing L] [DecidableEq L]
    (B : Finset L) (a p : ℕ) {r : L} (hr : r ∈ B) (hp : 0 < p) :
    (bakerH B a p r).natDegree ≤ B.card * p - 1 := by
  have hm_pos : 0 < B.card := Finset.card_pos.mpr ⟨r, hr⟩
  have hprod_deg : (∏ j ∈ B.erase r, (Polynomial.X - Polynomial.C ((a : L) * j)) ^ p).natDegree ≤
      (B.card - 1) * p := by
    calc
      (∏ j ∈ B.erase r, (Polynomial.X - Polynomial.C ((a : L) * j)) ^ p).natDegree
        ≤ ∑ j ∈ B.erase r, ((Polynomial.X - Polynomial.C ((a : L) * j)) ^ p).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _j ∈ B.erase r, p := by
          refine Finset.sum_le_sum fun j _ => ?_
          calc
            ((Polynomial.X - Polynomial.C ((a : L) * j)) ^ p).natDegree
              ≤ p * (Polynomial.X - Polynomial.C ((a : L) * j)).natDegree := Polynomial.natDegree_pow_le
            _ ≤ p * 1 := Nat.mul_le_mul_left p (natDegree_X_sub_C_le_one _)
            _ = p := Nat.mul_one p
      _ = (B.erase r).card * p := by simp
      _ = (B.card - 1) * p := by rw [Finset.card_erase_of_mem hr]
  dsimp only [bakerH]
  calc
    ((Polynomial.X - Polynomial.C ((a : L) * r)) ^ (p - 1) *
        ∏ j ∈ B.erase r, (Polynomial.X - Polynomial.C ((a : L) * j)) ^ p).natDegree
      ≤ ((Polynomial.X - Polynomial.C ((a : L) * r)) ^ (p - 1)).natDegree +
          (∏ j ∈ B.erase r, (Polynomial.X - Polynomial.C ((a : L) * j)) ^ p).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ (p - 1) + (B.card - 1) * p := by
        apply add_le_add _ hprod_deg
        calc
          ((Polynomial.X - Polynomial.C ((a : L) * r)) ^ (p - 1)).natDegree
            ≤ (p - 1) * (Polynomial.X - Polynomial.C ((a : L) * r)).natDegree := Polynomial.natDegree_pow_le
          _ ≤ (p - 1) * 1 := Nat.mul_le_mul_left (p - 1) (natDegree_X_sub_C_le_one _)
          _ = p - 1 := Nat.mul_one _
    _ = B.card * p - 1 := by
        have h1 : (B.card - 1) * p + p = B.card * p := pred_mul_add_eq hm_pos
        omega

private lemma bakerK_eq_deriv {L : Type*} [CommRing L] [DecidableEq L]
    (B : Finset L) (C : L → ℤ) (a p : ℕ) (hp : 0 < p) {r : L} (hr : r ∈ B) :
    (((p - 1).factorial : ℕ) : L) * bakerK B C a p r =
      -∑ s ∈ B, (C s : L) * ∑ k ∈ Finset.range (B.card * p),
          Polynomial.eval s (Polynomial.derivative^[k] (bakerG B a p r)) := by
  have hm_pos : 0 < B.card := Finset.card_pos.mpr ⟨r, hr⟩
  have hderiv_eval : ∀ (s : L) (k : ℕ),
      Polynomial.eval s (Polynomial.derivative^[k] (bakerG B a p r)) =
        (a : L) ^ k * (k.factorial : L) *
          Polynomial.eval ((a : L) * s) (Polynomial.hasseDeriv k (bakerH B a p r)) := by
    intro s k
    dsimp only [bakerG]
    rw [iterate_derivative_comp_C_mul_X, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hfac := congrFun (Polynomial.factorial_smul_hasseDeriv (R := L) k) (bakerH B a p r)
    rw [← hfac]
    simp [nsmul_eq_mul]
    ring
  have hlt_eval : ∀ s ∈ B, ∀ k < p,
      Polynomial.eval ((a : L) * s) (Polynomial.hasseDeriv k (bakerH B a p r)) =
        if s = r ∧ k = p - 1 then ∏ j ∈ B.erase r, ((a : L) * r - (a : L) * j) ^ p else 0 := by
    intro s hs k hk
    by_cases hsr : s = r
    · subst hsr
      dsimp only [bakerH]
      rw [eval_hasseDeriv_X_sub_C_pow_mul]
      by_cases hkp : k < p - 1
      · rw [if_pos hkp, if_neg (by omega)]
      · have hkeq : k = p - 1 := by omega
        rw [if_neg hkp, if_pos ⟨rfl, hkeq⟩, hkeq, Nat.sub_self]
        simp [Polynomial.eval_prod]
    · have hs_er : s ∈ B.erase r := Finset.mem_erase.mpr ⟨hsr, hs⟩
      have hfac : bakerH B a p r =
          (Polynomial.X - Polynomial.C ((a : L) * s)) ^ p *
            ((Polynomial.X - Polynomial.C ((a : L) * r)) ^ (p - 1) *
              ∏ j ∈ (B.erase r).erase s, (Polynomial.X - Polynomial.C ((a : L) * j)) ^ p) := by
        dsimp only [bakerH]
        rw [← Finset.mul_prod_erase (B.erase r) _ hs_er]
        ring
      rw [hfac, eval_hasseDeriv_X_sub_C_pow_mul, if_pos hk, if_neg (fun h => hsr h.1)]
  have hsum_split : ∀ s ∈ B,
      ∑ k ∈ Finset.range (B.card * p), Polynomial.eval s (Polynomial.derivative^[k] (bakerG B a p r)) =
        (if s = r then (a : L) ^ (p - 1) * (((p - 1).factorial : ℕ) : L) *
          ∏ j ∈ B.erase r, ((a : L) * r - (a : L) * j) ^ p else 0) +
        ∑ k ∈ (Finset.range (B.card * p)).filter (fun k => p ≤ k),
          (a : L) ^ k * (k.factorial : L) *
            Polynomial.eval ((a : L) * s) (Polynomial.hasseDeriv k (bakerH B a p r)) := by
    intro s hs
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (B.card * p)) (fun k => k < p)]
    have hfilt_not : (Finset.range (B.card * p)).filter (fun k => ¬ k < p) =
        (Finset.range (B.card * p)).filter (fun k => p ≤ k) := by
      ext k; simp [not_lt]
    rw [hfilt_not]
    congr 1
    · by_cases hsr : s = r
      · subst hsr
        rw [if_pos rfl]
        have hmem_pm1 : p - 1 ∈ (Finset.range (B.card * p)).filter (fun k => k < p) := by
          rw [Finset.mem_filter, Finset.mem_range]
          have : p ≤ B.card * p := Nat.le_mul_of_pos_left p hm_pos
          omega
        rw [Finset.sum_eq_single (p - 1)]
        · rw [hderiv_eval, hlt_eval s hs (p - 1) (by omega), if_pos ⟨rfl, rfl⟩]
        · intro k hk hne
          have hkp : k < p := (Finset.mem_filter.mp hk).2
          rw [hderiv_eval, hlt_eval s hs k hkp, if_neg (fun h => hne h.2), mul_zero]
        · intro hnot; exact (hnot hmem_pm1).elim
      · rw [if_neg hsr]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkp : k < p := (Finset.mem_filter.mp hk).2
        rw [hderiv_eval, hlt_eval s hs k hkp, if_neg (fun h => hsr h.1), mul_zero]
    · refine Finset.sum_congr rfl fun k _ => hderiv_eval s k
  have hp_fac : (((p - 1).factorial : ℕ) : L) * (p : L) = (p.factorial : L) := by
    have h1 : p * (p - 1).factorial = p.factorial := Nat.mul_factorial_pred hp.ne'
    have h2 : (p - 1).factorial * p = p.factorial := by linarith
    rw [← Nat.cast_mul, h2]
  have h1 : ∑ s ∈ B, (C s : L) * ∑ k ∈ Finset.range (B.card * p),
        Polynomial.eval s (Polynomial.derivative^[k] (bakerG B a p r)) =
      (C r : L) * ((a : L) ^ (p - 1) * (((p - 1).factorial : ℕ) : L) *
        ∏ j ∈ B.erase r, ((a : L) * r - (a : L) * j) ^ p) +
      ∑ s ∈ B, (C s : L) * ∑ k ∈ (Finset.range (B.card * p)).filter (fun k => p ≤ k),
        (a : L) ^ k * (k.factorial : L) *
          Polynomial.eval ((a : L) * s) (Polynomial.hasseDeriv k (bakerH B a p r)) := by
    rw [Finset.sum_congr rfl fun s hs => by rw [hsum_split s hs, mul_add]]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single r]
    · rw [if_pos rfl]
    · intro s _ hne; rw [if_neg hne, mul_zero]
    · intro hnot; exact (hnot hr).elim
  have hU : (p.factorial : L) * bakerU B C a p r =
      -∑ s ∈ B, (C s : L) * ∑ k ∈ (Finset.range (B.card * p)).filter (fun k => p ≤ k),
          (a : L) ^ k * (k.factorial : L) *
            Polynomial.eval ((a : L) * s) (Polynomial.hasseDeriv k (bakerH B a p r)) := by
    dsimp only [bakerU]
    rw [mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    let Ss : L := ∑ k ∈ (Finset.range (B.card * p)).filter (fun k => p ≤ k),
      (a : L) ^ k * ((k.factorial / p.factorial : ℕ) : L) *
        Polynomial.eval ((a : L) * s) (Polynomial.hasseDeriv k (bakerH B a p r))
    change (p.factorial : L) * ((C s : L) * Ss) = _
    rw [show (p.factorial : L) * ((C s : L) * Ss) = (C s : L) * ((p.factorial : L) * Ss) by ring]
    congr 1
    dsimp only [Ss]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hpk : p ≤ k := (Finset.mem_filter.mp hk).2
    have hdvd : p.factorial ∣ k.factorial := Nat.factorial_dvd_factorial hpk
    have hmul : (p.factorial : L) * ((k.factorial / p.factorial : ℕ) : L) = (k.factorial : L) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
    calc
      (p.factorial : L) * ((a : L) ^ k * ((k.factorial / p.factorial : ℕ) : L) *
          Polynomial.eval ((a : L) * s) (Polynomial.hasseDeriv k (bakerH B a p r)))
        = (a : L) ^ k * ((p.factorial : L) * ((k.factorial / p.factorial : ℕ) : L)) *
          Polynomial.eval ((a : L) * s) (Polynomial.hasseDeriv k (bakerH B a p r)) := by ring
      _ = (a : L) ^ k * (k.factorial : L) *
          Polynomial.eval ((a : L) * s) (Polynomial.hasseDeriv k (bakerH B a p r)) := by rw [hmul]
  dsimp only [bakerK]
  rw [mul_add, ← mul_assoc, hp_fac, hU, h1]
  dsimp only [bakerA]
  ring

private lemma baker_gal_and_int {L : Type*} [Field L] [Algebra ℚ L] [DecidableEq L]
    (B : Finset L) (C : L → ℤ) (a p : ℕ)
    (hB_gal : ∀ (τ : L ≃ₐ[ℚ] L) (β : L), τ β ∈ B ↔ β ∈ B)
    (hC_gal : ∀ (τ : L ≃ₐ[ℚ] L) (β : L), C (τ β) = C β)
    (ha_B_int : ∀ β ∈ B, IsIntegral ℤ ((a : L) * β)) :
    (∀ r ∈ B, IsIntegral ℤ (bakerA B C a p r)) ∧
    (∀ r ∈ B, IsIntegral ℤ (bakerU B C a p r)) ∧
    (∀ (τ : L ≃ₐ[ℚ] L) (r : L), r ∈ B → τ (bakerA B C a p r) = bakerA B C a p (τ r)) ∧
    (∀ (τ : L ≃ₐ[ℚ] L) (r : L), r ∈ B → τ (bakerU B C a p r) = bakerU B C a p (τ r)) := by
  have hB_symm : ∀ (τ : L ≃ₐ[ℚ] L) (β : L), τ.symm β ∈ B ↔ β ∈ B := by
    intro τ β
    simpa using (hB_gal τ (τ.symm β)).symm
  have hh_gal : ∀ (τ : L ≃ₐ[ℚ] L) (r : L), r ∈ B →
      (bakerH B a p r).map τ.toRingHom = bakerH B a p (τ r) := by
    intro τ r _
    dsimp only [bakerH]
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, map_mul, map_natCast, Polynomial.map_prod]
    congr 1
    refine Finset.prod_bij (fun j _ => τ j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_erase] at hj ⊢
      exact ⟨fun h => hj.1 (τ.injective h), (hB_gal τ j).mpr hj.2⟩
    · intro j₁ _ j₂ _ h; exact τ.injective h
    · intro j hj
      rw [Finset.mem_erase] at hj
      refine ⟨τ.symm j, Finset.mem_erase.mpr ⟨fun h => hj.1 ?_, (hB_symm τ j).mpr hj.2⟩, τ.apply_symm_apply j⟩
      have := congrArg τ h
      simpa using this
    · intro j _
      simp [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    dsimp only [bakerA]
    refine IsIntegral.mul (IsIntegral.mul (IsIntegral.neg (isIntegral_intCast (C r)))
      (IsIntegral.pow (isIntegral_natCast a) _)) ?_
    refine IsIntegral.prod (fun j => ((a : L) * r - (a : L) * j) ^ p) fun j hj => ?_
    exact IsIntegral.pow ((ha_B_int r hr).sub (ha_B_int j (Finset.mem_of_mem_erase hj))) _
  · intro r hr
    dsimp only [bakerU]
    let O := integralClosure ℤ L
    let emb : O →+* L := O.subtype
    let liftB : ∀ j : L, j ∈ B → O := fun j hj => ⟨(a : L) * j, ha_B_int j hj⟩
    let h_int : O[X] :=
      (Polynomial.X - Polynomial.C (liftB r hr)) ^ (p - 1) *
        ∏ j ∈ (B.erase r).attach, (Polynomial.X - Polynomial.C (liftB j.1 (Finset.mem_of_mem_erase j.2))) ^ p
    have hh_map : h_int.map emb = bakerH B a p r := by
      dsimp only [h_int, bakerH]
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C, Polynomial.map_prod]
      congr 1
      rw [← Finset.prod_attach (B.erase r)]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [emb, liftB]
    refine IsIntegral.neg (IsIntegral.sum _ fun s hs => ?_)
    refine IsIntegral.mul (isIntegral_intCast (C s)) (IsIntegral.sum _ fun k _ => ?_)
    refine IsIntegral.mul (IsIntegral.mul (IsIntegral.pow (isIntegral_natCast a) _)
      (isIntegral_natCast _)) ?_
    have hev : Polynomial.eval ((a : L) * s) (Polynomial.hasseDeriv k (bakerH B a p r)) =
        emb (Polynomial.eval (liftB s hs) (Polynomial.hasseDeriv k h_int)) := by
      rw [← hh_map, hasseDeriv_map_ringHom]
      change Polynomial.eval (emb (liftB s hs)) ((Polynomial.hasseDeriv k h_int).map emb) = _
      exact Polynomial.eval_map_apply emb (liftB s hs)
    rw [hev]
    exact (Polynomial.eval (liftB s hs) (Polynomial.hasseDeriv k h_int)).2
  · intro τ r _
    dsimp only [bakerA]
    rw [map_mul, map_mul, map_neg, map_intCast, map_pow, map_natCast, map_prod, hC_gal]
    congr 1
    refine Finset.prod_bij (fun j _ => τ j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_erase] at hj ⊢
      exact ⟨fun h => hj.1 (τ.injective h), (hB_gal τ j).mpr hj.2⟩
    · intro j₁ _ j₂ _ h; exact τ.injective h
    · intro j hj
      rw [Finset.mem_erase] at hj
      refine ⟨τ.symm j, Finset.mem_erase.mpr ⟨fun h => hj.1 ?_, (hB_symm τ j).mpr hj.2⟩, τ.apply_symm_apply j⟩
      have := congrArg τ h
      simpa using this
    · intro j _
      simp [map_pow, map_sub, map_mul]
  · intro τ r hr
    dsimp only [bakerU]
    rw [map_neg, map_sum]
    congr 1
    refine Finset.sum_bij (fun s _ => τ s) ?_ ?_ ?_ ?_
    · intro s hs; exact (hB_gal τ s).mpr hs
    · intro s₁ _ s₂ _ h; exact τ.injective h
    · intro s hs; exact ⟨τ.symm s, (hB_symm τ s).mpr hs, τ.apply_symm_apply s⟩
    · intro s _
      rw [map_mul, map_intCast, hC_gal, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_mul, map_pow, map_natCast, map_natCast]
      congr 1
      have hev : τ (Polynomial.eval ((a : L) * s) (Polynomial.hasseDeriv k (bakerH B a p r))) =
          Polynomial.eval (τ ((a : L) * s)) ((Polynomial.hasseDeriv k (bakerH B a p r)).map τ.toRingHom) := by
        simpa using (Polynomial.eval_map_apply (f := τ.toRingHom) (x := (a : L) * s)
          (p := Polynomial.hasseDeriv k (bakerH B a p r))).symm
      rw [hev, ← hasseDeriv_map_ringHom, hh_gal τ r hr, map_mul, map_natCast]

private lemma baker_prod_lower_bound {L : Type*} [Field L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] [IsGalois ℚ L] [DecidableEq L]
    (ι : L →ₐ[ℚ] ℂ) (B : Finset L) (C : L → ℤ) (a p : ℕ)
    (d_int : ℤ) (hd_ne : d_int ≠ 0)
    (hd_eq : (d_int : L) = ∏ r ∈ B, ∏ j ∈ B.erase r, ((a : L) * r - (a : L) * j))
    (hC_ne : ∀ r ∈ B, C r ≠ 0)
    (hB_gal : ∀ (τ : L ≃ₐ[ℚ] L) (β : L), τ β ∈ B ↔ β ∈ B)
    (hC_gal : ∀ (τ : L ≃ₐ[ℚ] L) (β : L), C (τ β) = C β)
    (ha_pos : 0 < a) (ha_B_int : ∀ β ∈ B, IsIntegral ℤ ((a : L) * β))
    (hp_prime : p.Prime)
    (hp_C : (∏ r ∈ B, (-C r)).natAbs < p) (hp_a : a < p) (hp_d : d_int.natAbs < p) :
    (1 : ℝ) ≤ ∏ r ∈ B, ‖ι (bakerK B C a p r)‖ := by
  have hB_symm : ∀ (τ : L ≃ₐ[ℚ] L) (β : L), τ.symm β ∈ B ↔ β ∈ B := by
    intro τ β
    simpa using (hB_gal τ (τ.symm β)).symm
  obtain ⟨hA_int, hU_int, hA_gal, hU_gal⟩ :=
    baker_gal_and_int B C a p hB_gal hC_gal ha_B_int
  let Z₁ : L := ∏ r ∈ B, bakerA B C a p r
  let Z₂ : L := ∑ T ∈ B.powerset.erase B,
    (p : L) ^ ((B \ T).card - 1) * (∏ r ∈ T, bakerA B C a p r) * (∏ r ∈ B \ T, bakerU B C a p r)
  have hprod_K : ∏ r ∈ B, bakerK B C a p r = Z₁ + (p : L) * Z₂ := by
    dsimp only [bakerK, Z₁, Z₂]
    rw [Finset.prod_add]
    have hB_pow : B ∈ B.powerset := Finset.mem_powerset_self B
    rw [← Finset.add_sum_erase B.powerset _ hB_pow]
    congr 1
    · simp
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hT_sub : T ⊆ B := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT)
      have hT_ne : T ≠ B := (Finset.mem_erase.mp hT).1
      have hdiff_pos : 1 ≤ (B \ T).card := by
        rw [Finset.one_le_card, Finset.sdiff_nonempty]
        intro hsub
        exact hT_ne (Finset.Subset.antisymm hT_sub hsub)
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      have hpow : (p : L) * (p : L) ^ ((B \ T).card - 1) = (p : L) ^ (B \ T).card := by
        rw [← pow_succ', Nat.sub_add_cancel hdiff_pos]
      calc
        (∏ r ∈ T, bakerA B C a p r) * ((p : L) ^ (B \ T).card * ∏ r ∈ B \ T, bakerU B C a p r)
          = (p : L) ^ (B \ T).card * (∏ r ∈ T, bakerA B C a p r) * (∏ r ∈ B \ T, bakerU B C a p r) := by ring
        _ = (p : L) * ((p : L) ^ ((B \ T).card - 1) * (∏ r ∈ T, bakerA B C a p r) *
              (∏ r ∈ B \ T, bakerU B C a p r)) := by rw [← hpow]; ring
  let C_prod : ℤ := ∏ r ∈ B, (-C r)
  have hZ₁_eq : Z₁ = ((C_prod * (a : ℤ) ^ (B.card * (p - 1)) * d_int ^ p : ℤ) : L) := by
    dsimp only [Z₁, bakerA]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const]
    have h1 : (∏ r ∈ B, -(C r : L)) = (C_prod : L) := by
      dsimp only [C_prod]
      simp
    have h2 : ((a : L) ^ (p - 1)) ^ B.card = (a : L) ^ (B.card * (p - 1)) := by
      rw [← pow_mul, mul_comm]
    have h3 : ∏ r ∈ B, ∏ j ∈ B.erase r, ((a : L) * r - (a : L) * j) ^ p = (d_int : L) ^ p := by
      rw [hd_eq]
      simp [Finset.prod_pow]
    rw [h1, h2, h3]
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  have hZ₂_int : IsIntegral ℤ Z₂ := by
    refine IsIntegral.sum _ fun T hT => ?_
    have hT_sub : T ⊆ B := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT)
    refine IsIntegral.mul (IsIntegral.mul (IsIntegral.pow (isIntegral_natCast p) _) ?_) ?_
    · exact IsIntegral.prod (fun r => bakerA B C a p r) fun r hr => hA_int r (hT_sub hr)
    · exact IsIntegral.prod (fun r => bakerU B C a p r) fun r hr => hU_int r (Finset.mem_sdiff.mp hr).1
  have hZ₂_fix : ∀ τ : L ≃ₐ[ℚ] L, τ Z₂ = Z₂ := by
    intro τ
    dsimp only [Z₂]
    rw [map_sum]
    refine Finset.sum_bij (fun T _ => T.image τ) ?_ ?_ ?_ ?_
    · intro T hT
      have hT_sub : T ⊆ B := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT)
      have hT_ne : T ≠ B := (Finset.mem_erase.mp hT).1
      rw [Finset.mem_erase, Finset.mem_powerset]
      refine ⟨?_, fun x hx => ?_⟩
      · intro heq
        apply hT_ne
        ext x
        constructor
        · exact fun hx => hT_sub hx
        · intro hx
          have hmem : τ x ∈ T.image τ := by rw [heq]; exact (hB_gal τ x).mpr hx
          obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hmem
          exact τ.injective hyx ▸ hy
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        exact (hB_gal τ y).mpr (hT_sub hy)
    · intro T₁ _ T₂ _ h
      ext x
      constructor
      · intro hx
        have : τ x ∈ T₂.image τ := h ▸ Finset.mem_image_of_mem τ hx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
        exact τ.injective hyx ▸ hy
      · intro hx
        have : τ x ∈ T₁.image τ := h.symm ▸ Finset.mem_image_of_mem τ hx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
        exact τ.injective hyx ▸ hy
    · intro S hS
      have hS_sub : S ⊆ B := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS)
      have hS_ne : S ≠ B := (Finset.mem_erase.mp hS).1
      refine ⟨S.image τ.symm, ?_, ?_⟩
      · rw [Finset.mem_erase, Finset.mem_powerset]
        refine ⟨?_, fun x hx => ?_⟩
        · intro heq
          apply hS_ne
          ext x
          constructor
          · exact fun hx => hS_sub hx
          · intro hx
            have hmem : τ.symm x ∈ S.image τ.symm := by rw [heq]; exact (hB_symm τ x).mpr hx
            obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hmem
            exact τ.symm.injective hyx ▸ hy
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          exact (hB_symm τ y).mpr (hS_sub hy)
      · ext x
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          simpa using hy
        · intro hx
          exact ⟨τ.symm x, ⟨x, hx, rfl⟩, τ.apply_symm_apply x⟩
    · intro T hT
      have hT_sub : T ⊆ B := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT)
      have hdiff_eq : B \ T.image τ = (B \ T).image τ := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_image]
        constructor
        · rintro ⟨hxB, hxT⟩
          refine ⟨τ.symm x, ⟨(hB_symm τ x).mpr hxB, fun hmem => hxT ⟨τ.symm x, hmem, τ.apply_symm_apply x⟩⟩,
            τ.apply_symm_apply x⟩
        · rintro ⟨y, ⟨hyB, hyT⟩, rfl⟩
          exact ⟨(hB_gal τ y).mpr hyB, fun ⟨z, hz, hzy⟩ => hyT (τ.injective hzy ▸ hz)⟩
      rw [map_mul, map_mul, map_pow, map_natCast, map_prod, map_prod, hdiff_eq,
        Finset.card_image_of_injective _ τ.injective]
      congr 1
      · congr 1
        rw [Finset.prod_image (fun x _ y _ h => τ.injective h)]
        exact Finset.prod_congr rfl fun r hr => hA_gal τ r (hT_sub hr)
      · rw [Finset.prod_image (fun x _ y _ h => τ.injective h)]
        exact Finset.prod_congr rfl fun r hr => hU_gal τ r (Finset.mem_sdiff.mp hr).1
  obtain ⟨z₂, hz₂_eq⟩ := fixed_integral_mem_int hZ₂_fix hZ₂_int
  let z₁ : ℤ := C_prod * (a : ℤ) ^ (B.card * (p - 1)) * d_int ^ p
  let Z_tot : ℤ := z₁ + (p : ℤ) * z₂
  have hprod_K_int : ∏ r ∈ B, bakerK B C a p r = (Z_tot : L) := by
    rw [hprod_K, hZ₁_eq, ← hz₂_eq]
    dsimp only [Z_tot, z₁]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
  have hC_prod_ne : C_prod ≠ 0 := by
    dsimp only [C_prod]
    rw [Finset.prod_ne_zero_iff]
    intro r hr
    exact neg_ne_zero.mpr (hC_ne r hr)
  have hZ_tot_ne : Z_tot ≠ 0 := by
    intro h0
    have hp_dvd_z1 : (p : ℤ) ∣ z₁ := ⟨-z₂, by linarith⟩
    have hp_prime_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp_prime)
    have hndvd_nat : ∀ k : ℤ, k ≠ 0 → k.natAbs < p → ¬ ((p : ℤ) ∣ k) := by
      intro k hk0 hlt hdvd
      have hdvd_nat : p ∣ k.natAbs := by
        simpa using Int.natAbs_dvd_natAbs.mpr hdvd
      exact not_le_of_gt hlt (Nat.le_of_dvd (Int.natAbs_pos.mpr hk0) hdvd_nat)
    dsimp only [z₁] at hp_dvd_z1
    rcases hp_prime_int.dvd_mul.mp hp_dvd_z1 with h1 | hd_dvd
    · rcases hp_prime_int.dvd_mul.mp h1 with hC_dvd | ha_dvd
      · exact hndvd_nat C_prod hC_prod_ne hp_C hC_dvd
      · exact hndvd_nat (a : ℤ) (by exact_mod_cast ha_pos.ne') (by simpa using hp_a)
          (hp_prime_int.dvd_of_dvd_pow ha_dvd)
    · exact hndvd_nat d_int hd_ne hp_d (hp_prime_int.dvd_of_dvd_pow hd_dvd)
  have h1 : ∏ r ∈ B, ‖ι (bakerK B C a p r)‖ = ‖(Z_tot : ℂ)‖ := by
    rw [← norm_prod, ← map_prod, hprod_K_int, map_intCast]
  rw [h1, Complex.norm_intCast]
  have habs : (1 : ℤ) ≤ |Z_tot| := Int.one_le_abs hZ_tot_ne
  exact_mod_cast habs

private lemma baker_each_upper_bound {L : Type*} [Field L] [Algebra ℚ L] [DecidableEq L]
    (ι : L →ₐ[ℚ] ℂ) (B : Finset L) (C : L → ℤ) (a p : ℕ) (M : ℝ)
    (ha_pos : 0 < a) (hp_pos : 0 < p) (hM_ge1 : 1 ≤ M) (hM_bound : ∀ s ∈ B, ‖ι s‖ ≤ M)
    (hrel : ∑ β ∈ B, (C β : ℂ) * Complex.exp (ι β) = 0) {r : L} (hr : r ∈ B) :
    ‖ι (bakerK B C a p r)‖ * ((p - 1).factorial : ℝ) ≤
      ((∑ s ∈ B, |(C s : ℝ)|) * M * Real.exp M) * ((2 * (a : ℝ) * M) ^ B.card) ^ p := by
  have hm_pos : 0 < B.card := Finset.card_pos.mpr ⟨r, hr⟩
  let gC : ℂ[X] := (bakerG B a p r).map ι.toRingHom
  have hg_deg : (bakerG B a p r).natDegree ≤ B.card * p - 1 :=
    le_trans (natDegree_comp_C_mul_X_le _ _) (bakerH_natDegree_le B a p hr hp_pos)
  have hgC_deg : gC.natDegree ≤ B.card * p - 1 :=
    le_trans Polynomial.natDegree_map_le hg_deg
  have hmp_sub : B.card * p - 1 + 1 = B.card * p := by
    have : 1 ≤ B.card * p := Nat.mul_pos hm_pos hp_pos
    omega
  have hK_int_eq : (((p - 1).factorial : ℕ) : ℂ) * ι (bakerK B C a p r) =
      ∑ s ∈ B, (C s : ℂ) *
        ∫ t in (0 : ℝ)..1, ι s * Complex.exp ((1 - (t : ℂ)) * ι s) * gC.eval ((t : ℂ) * ι s) := by
    have h1 := congrArg ι (bakerK_eq_deriv B C a p hp_pos hr)
    simp only [map_mul, map_natCast, map_neg, map_sum, map_intCast] at h1
    have h2 : ∀ s : L, ∀ k : ℕ,
        ι (Polynomial.eval s (Polynomial.derivative^[k] (bakerG B a p r))) =
          Polynomial.eval (ι s) (Polynomial.derivative^[k] gC) := by
      intro s k
      have hdm : ∀ q : L[X], (Polynomial.derivative^[k] q).map ι.toRingHom =
          Polynomial.derivative^[k] (q.map ι.toRingHom) := by
        intro q
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            ← Polynomial.derivative_map, ih]
      rw [← hdm (bakerG B a p r)]
      simpa using (Polynomial.eval_map_apply (f := ι.toRingHom) (x := s)
        (p := Polynomial.derivative^[k] (bakerG B a p r))).symm
    simp_rw [h2] at h1
    have hftc_sum :
        ∑ s ∈ B, (C s : ℂ) *
            ((∑ k ∈ Finset.range (B.card * p), (Polynomial.derivative^[k] gC).eval (ι s)) -
              Complex.exp (ι s) * (∑ k ∈ Finset.range (B.card * p), (Polynomial.derivative^[k] gC).eval 0)) =
          ∑ s ∈ B, (C s : ℂ) * ∑ k ∈ Finset.range (B.card * p), (Polynomial.derivative^[k] gC).eval (ι s) := by
      have hsplit : ∀ s ∈ B, (C s : ℂ) *
          ((∑ k ∈ Finset.range (B.card * p), (Polynomial.derivative^[k] gC).eval (ι s)) -
            Complex.exp (ι s) * (∑ k ∈ Finset.range (B.card * p), (Polynomial.derivative^[k] gC).eval 0)) =
          (C s : ℂ) * (∑ k ∈ Finset.range (B.card * p), (Polynomial.derivative^[k] gC).eval (ι s)) -
          ((C s : ℂ) * Complex.exp (ι s)) * (∑ k ∈ Finset.range (B.card * p), (Polynomial.derivative^[k] gC).eval 0) := by
        intro s _; ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul, hrel, zero_mul, sub_zero]
    rw [h1, ← hftc_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hftc := ftc_poly_exp gC (B.card * p - 1) hgC_deg (ι s)
    rw [hmp_sub] at hftc
    rw [hftc]
    ring
  have hgC_bound : ∀ s ∈ B, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ‖gC.eval ((t : ℂ) * ι s)‖ ≤ ((2 * (a : ℝ) * M) ^ B.card) ^ p := by
    intro s hs t ht0 ht1
    have hfactor : ∀ j ∈ B, ‖(a : ℂ) * ((t : ℂ) * ι s) - (a : ℂ) * ι j‖ ≤ 2 * (a : ℝ) * M := by
      intro j hj
      have hts : ‖(t : ℂ) * ι s‖ ≤ M := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
        calc
          t * ‖ι s‖ ≤ 1 * M := mul_le_mul ht1 (hM_bound s hs) (norm_nonneg _) zero_le_one
          _ = M := one_mul M
      calc
        ‖(a : ℂ) * ((t : ℂ) * ι s) - (a : ℂ) * ι j‖
          ≤ ‖(a : ℂ) * ((t : ℂ) * ι s)‖ + ‖(a : ℂ) * ι j‖ := norm_sub_le _ _
        _ = (a : ℝ) * ‖(t : ℂ) * ι s‖ + (a : ℝ) * ‖ι j‖ := by simp
        _ ≤ (a : ℝ) * M + (a : ℝ) * M :=
            add_le_add (mul_le_mul_of_nonneg_left hts (Nat.cast_nonneg a))
              (mul_le_mul_of_nonneg_left (hM_bound j hj) (Nat.cast_nonneg a))
        _ = 2 * (a : ℝ) * M := by ring
    have hev : gC.eval ((t : ℂ) * ι s) =
        ((a : ℂ) * ((t : ℂ) * ι s) - (a : ℂ) * ι r) ^ (p - 1) *
          ∏ j ∈ B.erase r, ((a : ℂ) * ((t : ℂ) * ι s) - (a : ℂ) * ι j) ^ p := by
      dsimp only [gC, bakerG, bakerH]
      rw [Polynomial.map_comp, Polynomial.eval_comp, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, map_natCast]
      simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_prod,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_prod]
    rw [hev, norm_mul, norm_pow, norm_prod]
    have hbase_ge1 : (1 : ℝ) ≤ 2 * (a : ℝ) * M := by
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_pos
      nlinarith
    calc
      ‖(a : ℂ) * ((t : ℂ) * ι s) - (a : ℂ) * ι r‖ ^ (p - 1) *
          ∏ j ∈ B.erase r, ‖((a : ℂ) * ((t : ℂ) * ι s) - (a : ℂ) * ι j) ^ p‖
        ≤ (2 * (a : ℝ) * M) ^ (p - 1) * ∏ _j ∈ B.erase r, (2 * (a : ℝ) * M) ^ p := by
          apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hfactor r hr) _)
          · refine Finset.prod_le_prod (fun j _ => norm_nonneg _) fun j hj => ?_
            rw [norm_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) (hfactor j (Finset.mem_of_mem_erase hj)) _
          · exact Finset.prod_nonneg fun j _ => norm_nonneg _
          · positivity
      _ = (2 * (a : ℝ) * M) ^ (B.card * p - 1) := by
          rw [Finset.prod_const, ← pow_mul, ← pow_add, Finset.card_erase_of_mem hr]
          congr 1
          have h1 : (B.card - 1) * p + p = B.card * p := pred_mul_add_eq hm_pos
          have h2 : p * (B.card - 1) = (B.card - 1) * p := Nat.mul_comm p (B.card - 1)
          omega
      _ ≤ (2 * (a : ℝ) * M) ^ (B.card * p) := pow_le_pow_right₀ hbase_ge1 (Nat.sub_le _ _)
      _ = ((2 * (a : ℝ) * M) ^ B.card) ^ p := by rw [pow_mul]
  have hnorm_eq : ‖ι (bakerK B C a p r)‖ * ((p - 1).factorial : ℝ) =
      ‖(((p - 1).factorial : ℕ) : ℂ) * ι (bakerK B C a p r)‖ := by
    rw [norm_mul, Complex.norm_natCast, mul_comm]
  rw [hnorm_eq, hK_int_eq]
  calc
    ‖∑ s ∈ B, (C s : ℂ) *
        ∫ t in (0 : ℝ)..1, ι s * Complex.exp ((1 - (t : ℂ)) * ι s) * gC.eval ((t : ℂ) * ι s)‖
      ≤ ∑ s ∈ B, ‖(C s : ℂ) *
          ∫ t in (0 : ℝ)..1, ι s * Complex.exp ((1 - (t : ℂ)) * ι s) * gC.eval ((t : ℂ) * ι s)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ s ∈ B, |(C s : ℝ)| * (M * Real.exp M * ((2 * (a : ℝ) * M) ^ B.card) ^ p) := by
        refine Finset.sum_le_sum fun s hs => ?_
        rw [norm_mul, Complex.norm_intCast]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have hbound_int : ‖∫ t in (0 : ℝ)..1,
            ι s * Complex.exp ((1 - (t : ℂ)) * ι s) * gC.eval ((t : ℂ) * ι s)‖ ≤
            (M * Real.exp M * ((2 * (a : ℝ) * M) ^ B.card) ^ p) * |(1 : ℝ) - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
          rw [Set.uIoc_of_le zero_le_one] at ht
          have ht0 : 0 ≤ t := le_of_lt ht.1
          have ht1 : t ≤ 1 := ht.2
          rw [norm_mul, norm_mul, Complex.norm_exp]
          have hre : (((1 - (t : ℂ)) * ι s).re) ≤ M := by
            have hre_eq : ((1 - (t : ℂ)) * ι s).re = (1 - t) * (ι s).re := by simp
            rw [hre_eq]
            have h1t : 0 ≤ 1 - t := by linarith
            have h1t_le : 1 - t ≤ 1 := by linarith
            have hs_re : (ι s).re ≤ ‖ι s‖ := Complex.re_le_norm (ι s)
            calc
              (1 - t) * (ι s).re ≤ (1 - t) * M :=
                mul_le_mul_of_nonneg_left (le_trans hs_re (hM_bound s hs)) h1t
              _ ≤ 1 * M := mul_le_mul_of_nonneg_right h1t_le (by linarith)
              _ = M := one_mul M
          have hexp_le : Real.exp (((1 - (t : ℂ)) * ι s).re) ≤ Real.exp M :=
            Real.exp_le_exp.mpr hre
          have h1 : ‖ι s‖ * Real.exp (((1 - (t : ℂ)) * ι s).re) ≤ M * Real.exp M :=
            mul_le_mul (hM_bound s hs) hexp_le (Real.exp_pos _).le (by linarith)
          exact mul_le_mul h1 (hgC_bound s hs t ht0 ht1) (norm_nonneg _) (by positivity)
        simpa using hbound_int
    _ = ((∑ s ∈ B, |(C s : ℝ)|) * M * Real.exp M) * ((2 * (a : ℝ) * M) ^ B.card) ^ p := by
        rw [← Finset.sum_mul]
        ring

private lemma baker_contradiction {L : Type*} [Field L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] [IsGalois ℚ L] [DecidableEq L]
    (ι : L →ₐ[ℚ] ℂ) (B : Finset L) (hB_ne : B.Nonempty)
    (C : L → ℤ) (hC_ne : ∀ r ∈ B, C r ≠ 0)
    (hrel : ∑ β ∈ B, (C β : ℂ) * Complex.exp (ι β) = 0)
    (hB_gal : ∀ (τ : L ≃ₐ[ℚ] L) (β : L), τ β ∈ B ↔ β ∈ B)
    (hC_gal : ∀ (τ : L ≃ₐ[ℚ] L) (β : L), C (τ β) = C β)
    (a : ℕ) (ha_pos : 0 < a) (ha_B_int : ∀ β ∈ B, IsIntegral ℤ ((a : L) * β)) :
    False := by
  have hB_symm : ∀ (τ : L ≃ₐ[ℚ] L) (β : L), τ.symm β ∈ B ↔ β ∈ B := by
    intro τ β
    simpa using (hB_gal τ (τ.symm β)).symm
  let Δ : L := ∏ r ∈ B, ∏ j ∈ B.erase r, ((a : L) * r - (a : L) * j)
  have hΔ_ne : Δ ≠ 0 := by
    dsimp only [Δ]
    rw [Finset.prod_ne_zero_iff]
    intro r _
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    have hne : j ≠ r := (Finset.mem_erase.mp hj).1
    have haL : (a : L) ≠ 0 := by
      intro h0
      have h1 := congrArg ι h0
      simp only [map_natCast, map_zero] at h1
      exact ha_pos.ne' (Nat.cast_eq_zero.mp h1)
    rw [← mul_sub]
    exact mul_ne_zero haL (sub_ne_zero.mpr hne.symm)
  have hΔ_int : IsIntegral ℤ Δ := by
    refine IsIntegral.prod (fun r => ∏ j ∈ B.erase r, ((a : L) * r - (a : L) * j)) fun r hr => ?_
    exact IsIntegral.prod (fun j => (a : L) * r - (a : L) * j) fun j hj =>
      (ha_B_int r hr).sub (ha_B_int j (Finset.mem_of_mem_erase hj))
  have hΔ_fix : ∀ τ : L ≃ₐ[ℚ] L, τ Δ = Δ := by
    intro τ
    dsimp only [Δ]
    rw [map_prod]
    refine Finset.prod_bij (fun r _ => τ r) ?_ ?_ ?_ ?_
    · intro r hr; exact (hB_gal τ r).mpr hr
    · intro r₁ _ r₂ _ h; exact τ.injective h
    · intro r hr
      exact ⟨τ.symm r, (hB_symm τ r).mpr hr, τ.apply_symm_apply r⟩
    · intro r _
      rw [map_prod]
      refine Finset.prod_bij (fun j _ => τ j) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_erase] at hj ⊢
        exact ⟨fun h => hj.1 (τ.injective h), (hB_gal τ j).mpr hj.2⟩
      · intro j₁ _ j₂ _ h; exact τ.injective h
      · intro j hj
        rw [Finset.mem_erase] at hj
        refine ⟨τ.symm j, Finset.mem_erase.mpr ⟨fun h => hj.1 ?_, (hB_symm τ j).mpr hj.2⟩, τ.apply_symm_apply j⟩
        have := congrArg τ h
        simpa using this
      · intro j _
        simp [map_sub, map_mul]
  obtain ⟨d_int, hd_eq⟩ := fixed_integral_mem_int hΔ_fix hΔ_int
  have hd_ne : d_int ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hd_eq
    exact hΔ_ne hd_eq.symm
  let M : ℝ := (∑ s ∈ B, ‖ι s‖) + 1
  have hM_ge1 : 1 ≤ M := by
    have : 0 ≤ ∑ s ∈ B, ‖ι s‖ := Finset.sum_nonneg fun s _ => norm_nonneg _
    linarith
  have hM_bound : ∀ s ∈ B, ‖ι s‖ ≤ M := by
    intro s hs
    have h1 : ‖ι s‖ ≤ ∑ u ∈ B, ‖ι u‖ :=
      Finset.single_le_sum (fun u _ => norm_nonneg (ι u)) hs
    linarith
  let C₀ : ℝ := (∑ s ∈ B, |(C s : ℝ)|) * M * Real.exp M
  have hC₀_nonneg : 0 ≤ C₀ := by
    have : 0 ≤ ∑ s ∈ B, |(C s : ℝ)| := Finset.sum_nonneg fun s _ => abs_nonneg _
    positivity
  let R : ℝ := (2 * (a : ℝ) * M) ^ B.card
  have hR_ge1 : 1 ≤ R := by
    have hbase : 1 ≤ 2 * (a : ℝ) * M := by
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_pos
      nlinarith
    exact one_le_pow₀ hbase
  let D : ℕ := max (max (∏ r ∈ B, (-C r)).natAbs a) d_int.natAbs
  obtain ⟨p, hp_prime, hp_D, hp_bound⟩ :=
    exists_prime_large_factorial_bound C₀ R hC₀_nonneg hR_ge1 D
  have hp_C : (∏ r ∈ B, (-C r)).natAbs < p :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hp_D
  have hp_a : a < p :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hp_D
  have hp_d : d_int.natAbs < p := lt_of_le_of_lt (le_max_right _ _) hp_D
  have hlower := baker_prod_lower_bound ι B C a p d_int hd_ne hd_eq hC_ne hB_gal hC_gal
    ha_pos ha_B_int hp_prime hp_C hp_a hp_d
  have hlt_one : ∀ r ∈ B, ‖ι (bakerK B C a p r)‖ < 1 := by
    intro r hr
    have h1 := baker_each_upper_bound ι B C a p M ha_pos hp_prime.pos hM_ge1 hM_bound hrel hr
    have hfac_pos : (0 : ℝ) < ((p - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (p - 1)
    have hlt : ‖ι (bakerK B C a p r)‖ * ((p - 1).factorial : ℝ) < 1 * ((p - 1).factorial : ℝ) := by
      rw [one_mul]
      exact lt_of_le_of_lt h1 hp_bound
    exact lt_of_mul_lt_mul_right hlt hfac_pos.le
  have hprod_lt_one : ∏ r ∈ B, ‖ι (bakerK B C a p r)‖ < 1 := by
    obtain ⟨r₀, hr₀⟩ := hB_ne
    have h1 : ∏ r ∈ B, ‖ι (bakerK B C a p r)‖ =
        ‖ι (bakerK B C a p r₀)‖ * ∏ r ∈ B.erase r₀, ‖ι (bakerK B C a p r)‖ :=
      (Finset.mul_prod_erase B _ hr₀).symm
    rw [h1]
    have hrest : ∏ r ∈ B.erase r₀, ‖ι (bakerK B C a p r)‖ ≤ 1 := by
      have hle : ∏ r ∈ B.erase r₀, ‖ι (bakerK B C a p r)‖ ≤ ∏ _r ∈ B.erase r₀, (1 : ℝ) :=
        Finset.prod_le_prod (fun r _ => norm_nonneg _) fun r hr =>
          (hlt_one r (Finset.mem_of_mem_erase hr)).le
      simpa using hle
    calc
      ‖ι (bakerK B C a p r₀)‖ * ∏ r ∈ B.erase r₀, ‖ι (bakerK B C a p r)‖
        ≤ ‖ι (bakerK B C a p r₀)‖ * 1 := mul_le_mul_of_nonneg_left hrest (norm_nonneg _)
      _ = ‖ι (bakerK B C a p r₀)‖ := mul_one _
      _ < 1 := hlt_one r₀ hr₀
  linarith

/-- Main Lindemann theorem: for nonzero algebraic `w : ℂ`, `Complex.exp w` is transcendental over `ℚ`. -/
private theorem lindemann_exp_transcendental (w : ℂ) (hw0 : w ≠ 0) (hw_alg : IsAlgebraic ℚ w) :
    Transcendental ℚ (Complex.exp w) := by
  classical
  intro hexp_alg
  let P : ℚ[X] := minpoly ℚ w
  have hw_int : IsIntegral ℚ w := hw_alg.isIntegral
  have hP_monic : P.Monic := minpoly.monic hw_int
  have hP_irred : Irreducible P := minpoly.irreducible hw_int
  have hP_sep : P.Separable := hP_irred.separable
  let _ : Polynomial.IsSplittingField ℚ P.SplittingField P :=
    Polynomial.IsSplittingField.splittingField P
  let _ : IsGalois ℚ P.SplittingField :=
    IsGalois.of_separable_splitting_field hP_sep
  let ι : P.SplittingField →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hroots_w : ∃ w₀ : P.SplittingField, ι w₀ = w ∧ Polynomial.aeval w₀ P = 0 := by
    have hsplit : (P.map (algebraMap ℚ P.SplittingField)).Splits := Polynomial.SplittingField.splits P
    have heqL := hsplit.eq_prod_roots
    have hmap := congrArg (Polynomial.map ι.toRingHom) heqL
    have hcomp : (P.map (algebraMap ℚ P.SplittingField)).map ι.toRingHom = P.map (algebraMap ℚ ℂ) := by
      rw [Polynomial.map_map]
      congr 1
      ext q
      exact ι.commutes q
    rw [hcomp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
      Multiset.map_map] at hmap
    have heval := congrArg (Polynomial.eval w) hmap
    have hP_eval_w : Polynomial.eval w (P.map (algebraMap ℚ ℂ)) = 0 := by
      have h0 : Polynomial.aeval w P = 0 := minpoly.aeval ℚ w
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at h0
      exact h0
    rw [hP_eval_w, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod] at heval
    have hlc_ne : ι ((P.map (algebraMap ℚ P.SplittingField)).leadingCoeff) ≠ 0 := by
      have h1 : (P.map (algebraMap ℚ P.SplittingField)).leadingCoeff = 1 :=
        (hP_monic.map (algebraMap ℚ P.SplittingField)).leadingCoeff
      rw [h1, map_one]
      exact one_ne_zero
    have hprod0 : (Multiset.map (Polynomial.eval w)
        (Multiset.map ((Polynomial.map ι.toRingHom) ∘ fun x => Polynomial.X - Polynomial.C x)
          (P.map (algebraMap ℚ P.SplittingField)).roots)).prod = 0 :=
      (mul_eq_zero.mp heval.symm).resolve_left hlc_ne
    rw [Multiset.prod_eq_zero_iff] at hprod0
    simp only [Multiset.mem_map, Function.comp_apply] at hprod0
    obtain ⟨_, ⟨w₀, hw₀_mem, rfl⟩, hw₀_ev⟩ := hprod0
    have hsub0 : w - ι w₀ = 0 := by
      simpa [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using hw₀_ev
    have hiw₀ : ι w₀ = w := (sub_eq_zero.mp hsub0).symm
    have haev : Polynomial.aeval w₀ P = 0 := by
      have hne0 : P.map (algebraMap ℚ P.SplittingField) ≠ 0 :=
        (hP_monic.map (algebraMap ℚ P.SplittingField)).ne_zero
      have hrt := (Polynomial.mem_roots hne0).mp hw₀_mem
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      exact hrt
    exact ⟨w₀, hiw₀, haev⟩
  obtain ⟨w₀, hw₀_eq, hw₀_root⟩ := hroots_w
  obtain ⟨Q, hQ0, hQdeg, hQlead, hQeval⟩ :=
    exists_int_poly_nonzero_const_lead (Complex.exp_ne_zero w) hexp_alg
  let dQ := Q.natDegree
  let G := P.SplittingField ≃ₐ[ℚ] P.SplittingField
  let E : (G → Fin (dQ + 1)) → P.SplittingField :=
    fun f => ∑ σ : G, ((f σ : ℕ) : P.SplittingField) * σ w₀
  let W : (G → Fin (dQ + 1)) → ℤ := fun f => ∏ σ : G, Q.coeff (f σ : ℕ)
  let C : P.SplittingField → ℤ := fun β => ∑ f ∈ Finset.univ.filter (fun f => E f = β), W f
  let B : Finset P.SplittingField := (Finset.univ.image E).filter (fun β => C β ≠ 0)
  have hrel : ∑ β ∈ B, (C β : ℂ) * Complex.exp (ι β) = 0 := by
    have hQ_id : ∑ k : Fin (dQ + 1), (Q.coeff (k : ℕ) : ℂ) * Complex.exp (((k : ℕ) : ℂ) * ι w₀) = 0 := by
      have h1 : Polynomial.aeval (Complex.exp w) Q =
          ∑ k ∈ Finset.range (dQ + 1), (Q.coeff k : ℂ) * Complex.exp w ^ k := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
        rfl
      rw [h1] at hQeval
      rw [Fin.sum_univ_eq_sum_range (fun k => (Q.coeff k : ℂ) * Complex.exp ((k : ℂ) * ι w₀))]
      rw [← hQeval]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hw₀_eq, ← Complex.exp_nat_mul]
    have hprod0 : ∏ σ : G, ∑ k : Fin (dQ + 1),
        (Q.coeff (k : ℕ) : ℂ) * Complex.exp (((k : ℕ) : ℂ) * ι (σ w₀)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (AlgEquiv.refl : G)) ?_
      change ∑ k : Fin (dQ + 1), (Q.coeff (k : ℕ) : ℂ) * Complex.exp (((k : ℕ) : ℂ) * ι w₀) = 0
      exact hQ_id
    rw [Fintype.prod_sum] at hprod0
    have hexpand : ∀ f : G → Fin (dQ + 1),
        ∏ σ : G, ((Q.coeff (f σ : ℕ) : ℂ) * Complex.exp (((f σ : ℕ) : ℂ) * ι (σ w₀))) =
        (W f : ℂ) * Complex.exp (ι (E f)) := by
      intro f
      rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
      congr 1
      · simp [W]
      · congr 1
        simp [E, map_sum, map_mul, map_natCast]
    simp_rw [hexpand] at hprod0
    have hfib : ∑ β ∈ Finset.univ.image E, (C β : ℂ) * Complex.exp (ι β) = 0 := by
      rw [← hprod0]
      symm
      rw [← Finset.sum_fiberwise_of_maps_to (fun f _ => Finset.mem_image_of_mem E (Finset.mem_univ f))]
      refine Finset.sum_congr rfl fun β _ => ?_
      simp only [C, Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun f hf => ?_
      rw [(Finset.mem_filter.mp hf).2]
    have hB_eq : ∑ β ∈ B, (C β : ℂ) * Complex.exp (ι β) =
        ∑ β ∈ Finset.univ.image E, (C β : ℂ) * Complex.exp (ι β) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun β _ hnot => ?_
      have hc0 : C β = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨‹_›, hne⟩)
      simp [hc0]
    rw [hB_eq, hfib]
  have hE_gal : ∀ (τ : G) (f : G → Fin (dQ + 1)), τ (E f) = E (fun σ => f (τ⁻¹ * σ)) := by
    intro τ f
    dsimp only [E]
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
    simp only [Equiv.coe_mulLeft, map_mul, map_natCast, inv_mul_cancel_left]
    rfl
  have hW_gal : ∀ (τ : G) (f : G → Fin (dQ + 1)), W (fun σ => f (τ⁻¹ * σ)) = W f := by
    intro τ f
    dsimp only [W]
    exact Fintype.prod_equiv (Equiv.mulLeft τ⁻¹) _ _ fun σ => rfl
  have hC_gal : ∀ (τ : G) (β : P.SplittingField), C (τ β) = C β := by
    intro τ β
    dsimp only [C]
    let e : (G → Fin (dQ + 1)) ≃ (G → Fin (dQ + 1)) :=
      { toFun := fun f σ => f (τ⁻¹ * σ)
        invFun := fun f σ => f (τ * σ)
        left_inv := fun f => by ext σ; simp
        right_inv := fun f => by ext σ; simp }
    symm
    refine Finset.sum_bij (fun f _ => e f) ?_ ?_ ?_ ?_
    · intro f hf
      rw [Finset.mem_filter] at hf ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      change E (fun σ => f (τ⁻¹ * σ)) = τ β
      rw [← hE_gal τ f, hf.2]
    · intro f₁ _ f₂ _ h
      exact e.injective h
    · intro g hg
      rw [Finset.mem_filter] at hg
      refine ⟨e.symm g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply g⟩
      apply τ.injective
      rw [hE_gal τ (e.symm g)]
      change E (e (e.symm g)) = τ β
      rw [e.apply_symm_apply, hg.2]
    · intro f _
      exact (hW_gal τ f).symm
  have hB_gal : ∀ (τ : G) (β : P.SplittingField), τ β ∈ B ↔ β ∈ B := by
    intro τ β
    simp only [B, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, hC_gal]
    constructor
    · rintro ⟨⟨f, hf⟩, hc⟩
      refine ⟨⟨fun σ => f (τ * σ), ?_⟩, hc⟩
      apply τ.injective
      rw [hE_gal τ]
      simpa using hf
    · rintro ⟨⟨f, hf⟩, hc⟩
      exact ⟨⟨fun σ => f (τ⁻¹ * σ), by rw [← hE_gal τ f, hf]⟩, hc⟩
  have hB_ne : B.Nonempty := by
    have hv_ne : ∀ σ : G, ι (σ w₀) ≠ 0 := by
      intro σ h0
      have hw0' : w₀ = 0 := σ.injective (ι.injective (by simpa using h0))
      rw [hw0', map_zero] at hw₀_eq
      exact hw0 hw₀_eq.symm
    obtain ⟨t, ht⟩ := exists_real_avoiding_lines (fun σ : G => ι (σ w₀)) hv_ne
    let ell : ℂ → ℝ := fun z => z.re + t * z.im
    have hell_add : ∀ x y : ℂ, ell (x + y) = ell x + ell y := by
      intro x y; dsimp only [ell]; simp; ring
    have hell_nat_mul : ∀ (n : ℕ) (x : ℂ), ell ((n : ℂ) * x) = (n : ℝ) * ell x := by
      intro n x; dsimp only [ell]; simp; ring
    have hell_E : ∀ f : G → Fin (dQ + 1), ell (ι (E f)) = ∑ σ : G, ((f σ : ℕ) : ℝ) * ell (ι (σ w₀)) := by
      intro f
      dsimp only [E]
      rw [map_sum]
      have hsum : ∀ (s : Finset G) (g : G → ℂ), ell (∑ σ ∈ s, g σ) = ∑ σ ∈ s, ell (g σ) := by
        intro s g
        induction s using Finset.induction_on with
        | empty => simp [ell]
        | insert a s ha ih => rw [Finset.sum_insert ha, hell_add, ih, Finset.sum_insert ha]
      rw [hsum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [map_mul, map_natCast, hell_nat_mul]
    let fstar : G → Fin (dQ + 1) := fun σ =>
      if 0 < ell (ι (σ w₀)) then ⟨dQ, Nat.lt_succ_self dQ⟩ else ⟨0, Nat.succ_pos dQ⟩
    have hmax_unique : ∀ f : G → Fin (dQ + 1), E f = E fstar → f = fstar := by
      intro f hEq
      by_contra hne
      have hex : ∃ σ₀ : G, f σ₀ ≠ fstar σ₀ := by
        by_contra hall
        apply hne
        ext σ
        by_contra hneq
        exact hall ⟨σ, fun h => hneq (congrArg Fin.val h)⟩
      obtain ⟨σ₀, hσ₀⟩ := hex
      have hle : ∀ σ : G, ((f σ : ℕ) : ℝ) * ell (ι (σ w₀)) ≤ ((fstar σ : ℕ) : ℝ) * ell (ι (σ w₀)) := by
        intro σ
        dsimp only [fstar]
        split_ifs with hpos
        · have hf_le : ((f σ : ℕ) : ℝ) ≤ (dQ : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (f σ).isLt
          exact mul_le_mul_of_nonneg_right hf_le hpos.le
        · have hneg : ell (ι (σ w₀)) < 0 := lt_of_le_of_ne (not_lt.mp hpos) (ht σ)
          have hf_ge : (0 : ℝ) ≤ ((f σ : ℕ) : ℝ) := Nat.cast_nonneg _
          change ((f σ : ℕ) : ℝ) * ell (ι (σ w₀)) ≤ ((0 : ℕ) : ℝ) * ell (ι (σ w₀))
          rw [Nat.cast_zero]
          exact mul_le_mul_of_nonpos_right hf_ge hneg.le
      have hlt : ((f σ₀ : ℕ) : ℝ) * ell (ι (σ₀ w₀)) < ((fstar σ₀ : ℕ) : ℝ) * ell (ι (σ₀ w₀)) := by
        dsimp only [fstar] at hσ₀ ⊢
        split_ifs at hσ₀ ⊢ with hpos
        · have hf_lt : ((f σ₀ : ℕ) : ℝ) < (dQ : ℝ) := by
            have hle1 : (f σ₀ : ℕ) ≤ dQ := Nat.le_of_lt_succ (f σ₀).isLt
            have hne1 : (f σ₀ : ℕ) ≠ dQ := fun h => hσ₀ (Fin.ext h)
            exact_mod_cast lt_of_le_of_ne hle1 hne1
          exact mul_lt_mul_of_pos_right hf_lt hpos
        · have hneg : ell (ι (σ₀ w₀)) < 0 := lt_of_le_of_ne (not_lt.mp hpos) (ht σ₀)
          have hf_pos : (0 : ℝ) < ((f σ₀ : ℕ) : ℝ) := by
            have hne0 : (f σ₀ : ℕ) ≠ 0 := fun h => hσ₀ (Fin.ext h)
            exact_mod_cast Nat.pos_of_ne_zero hne0
          change ((f σ₀ : ℕ) : ℝ) * ell (ι (σ₀ w₀)) < ((0 : ℕ) : ℝ) * ell (ι (σ₀ w₀))
          rw [Nat.cast_zero]
          exact mul_lt_mul_of_neg_right hf_pos hneg
      have hsum_lt : ell (ι (E f)) < ell (ι (E fstar)) := by
        rw [hell_E f, hell_E fstar]
        exact Finset.sum_lt_sum (fun σ _ => hle σ) ⟨σ₀, Finset.mem_univ σ₀, hlt⟩
      rw [hEq] at hsum_lt
      exact lt_irrefl _ hsum_lt
    have hC_fstar : C (E fstar) = W fstar := by
      dsimp only [C]
      rw [Finset.sum_eq_single fstar]
      · intro f hf hne
        exact (hne (hmax_unique f (Finset.mem_filter.mp hf).2)).elim
      · intro hnot
        exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)).elim
    have hW_ne : W fstar ≠ 0 := by
      dsimp only [W]
      rw [Finset.prod_ne_zero_iff]
      intro σ _
      dsimp only [fstar]
      split_ifs
      · exact hQlead
      · exact hQ0
    exact ⟨E fstar, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem E (Finset.mem_univ _), hC_fstar.symm ▸ hW_ne⟩⟩
  obtain ⟨a, ha_pos, ha_int⟩ := exists_pos_nat_mul_isIntegral (L := P.SplittingField) P hP_monic
  have ha_B_int : ∀ β ∈ B, IsIntegral ℤ ((a : P.SplittingField) * β) := by
    intro β hβ
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hβ).1
    dsimp only [E]
    rw [Finset.mul_sum]
    refine IsIntegral.sum _ fun σ _ => ?_
    have hmul : (a : P.SplittingField) * (((f σ : ℕ) : P.SplittingField) * σ w₀) =
        ((f σ : ℕ) : P.SplittingField) * ((a : P.SplittingField) * σ w₀) := by ring
    rw [hmul]
    refine IsIntegral.mul (isIntegral_natCast _) (ha_int (σ w₀) ?_)
    have hmap := Polynomial.aeval_algHom_apply σ.toAlgHom w₀ P
    simpa [hw₀_root] using hmap
  have hC_ne : ∀ r ∈ B, C r ≠ 0 := fun r hr => (Finset.mem_filter.mp hr).2
  exact baker_contradiction ι B hB_ne C hC_ne hrel hB_gal hC_gal a ha_pos ha_B_int

end OMA.P_ColossallyAbundantNumber_R1_H1_R2_H1

theorem OMA.solution : OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1_H1_R2.H1 :=
  OMA.P_ColossallyAbundantNumber_R1_H1_R2_H1.lindemann_exp_transcendental
