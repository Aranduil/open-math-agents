import OMAStatements.S_mo_263236
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.Tactic

/-!
# Exact odd-block valuations and cancellation in the dyadic convolution

The even and odd denominators give a coefficient convolution. We compute the
exact order of each odd-block coefficient by pairing reflected denominators.
A negative minimum term order survives in the sum if an odd number of terms
attain it. In the upper half of degrees, for n ≥ 8, the term using all even
denominators already has negative order. Thus every remaining integral value
there requires an even number of terms at the minimum. The hypotheses ask
for finiteness only among the corresponding remaining lower- and upper-half
cases.

The dyadic split is related to Leonetti and Sanna (arXiv:1605.07424).
Desk note #798899 by jh005479-sudo develops a related minimum-term parity
criterion for individual dyadic bands. The criterion here instead uses the
exact odd-block orders and every term of the even-odd convolution.
-/

namespace OMA.R_mo_263236_R4

open Finset Polynomial

private noncomputable def falling (R : Type*) [CommRing R] (k : ℕ) : R[X] :=
  ∏ i ∈ range k, (X - C (i : R))

private theorem X_mul_falling (R : Type*) [CommRing R] (k : ℕ) :
    X * falling R k = falling R (k+1) + C (k : R) * falling R k := by
  have h : falling R (k+1) = falling R k * (X - C (k : R)) := by
    simp only [falling, prod_range_succ]
  rw [h]
  ring

private theorem pow_eq_sum_falling (R : Type*) [CommRing R] (r : ℕ) :
    (X : R[X])^r = ∑ j ∈ range (r+1), C (Nat.stirlingSecond r j : R) * falling R j := by
  induction r with
  | zero => simp [falling]
  | succ r hr =>
    let f (j : ℕ) : R[X] := C (Nat.stirlingSecond r j : R) * falling R (j+1)
    let g (j : ℕ) : R[X] := C ((j : R) * Nat.stirlingSecond r j) * falling R j
    calc
      (X : R[X])^(r+1) = ∑ j ∈ range (r+1), (f j + g j) := by
        rw [pow_succ', hr, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        dsimp only [f, g]
        rw [mul_left_comm X, X_mul_falling, mul_add, C_mul]
        ring
      _ = (∑ j ∈ range (r+1), f j) + ∑ j ∈ range (r+2), g j := by
        rw [sum_add_distrib, sum_range_succ _ (r+1)]
        simp [g, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self r)]
      _ = (∑ j ∈ range (r+1), (f j + g (j+1))) := by
        rw [sum_range_succ' g (r+1)]
        simp only [g, Nat.cast_zero, zero_mul, map_zero, add_zero]
        rw [sum_add_distrib]
      _ = ∑ j ∈ range (r+2), C (Nat.stirlingSecond (r+1) j : R) * falling R j := by
        rw [sum_range_succ' (fun j => C (Nat.stirlingSecond (r+1) j : R) * falling R j) (r+1)]
        simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, map_zero, zero_mul, add_zero]
        refine sum_congr rfl fun j _ => ?_
        dsimp only [f, g]
        rw [← add_mul, ← C_add, Nat.stirlingSecond_succ_succ]
        push_cast
        ring

private theorem falling_monic {R : Type*} [CommRing R] (k : ℕ) : (falling R k).Monic := by
  unfold falling
  exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (i : R)

private theorem falling_eval_nat {R : Type*} [CommRing R] (n k : ℕ) :
    (falling R k).eval (n : R) = (n.descFactorial k : R) := by
  by_cases h : k ≤ n
  · simp only [falling, eval_prod, eval_sub, eval_X, eval_C,
      Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    apply prod_congr rfl
    intro i hi
    rw [Nat.cast_sub ((mem_range.mp hi).le.trans h)]
  · have hn : n < k := Nat.lt_of_not_ge h
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hn, Nat.cast_zero]
    unfold falling
    rw [eval_prod]
    exact prod_eq_zero (mem_range.mpr hn) (by simp)

private theorem sum_descFactorial (d j : ℕ) :
    (j+1) * (∑ i ∈ range d, i.descFactorial j) = d.descFactorial (j+1) := by
  induction d with
  | zero => simp
  | succ d hd =>
    rw [sum_range_succ, Nat.mul_add, hd, Nat.succ_descFactorial_succ, Nat.descFactorial_succ d j,
      ← Nat.add_mul]
    by_cases hj : j ≤ d
    · rw [show d-j+(j+1)=d+1 by omega]
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : d < j)]

private theorem sum_pow_eq_falling_eval (d r : ℕ) :
    (∑ i ∈ range d, (i : ℚ)^r) =
      (∑ j ∈ range (r+1), (Nat.stirlingSecond r j : ℚ) *
        ((d.descFactorial (j+1) : ℚ) / (j+1))) := by
  have expand (i : ℕ) : (i : ℚ)^r = ∑ j ∈ range (r+1),
      (Nat.stirlingSecond r j : ℚ) * (i.descFactorial j : ℚ) := by
    simpa only [eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, falling_eval_nat] using
      congrArg (fun p : ℚ[X] => p.eval (i : ℚ)) (pow_eq_sum_falling ℚ r)
  simp_rw [expand]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum]
  congr 1
  have h := congrArg (fun n : ℕ => (n : ℚ)) (sum_descFactorial d j)
  push_cast at h
  apply (eq_div_iff (by positivity : (j:ℚ)+1 ≠ 0)).mpr
  linarith only [h]

private theorem falling_dvd_of_roots {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (k : ℕ) (p : R[X]) (hRoots : ∀ i : ℕ, i < k → p.eval (i : R) = 0) :
    falling R k ∣ p := by
  induction k generalizing p with
  | zero => simp [falling]
  | succ k ih =>
    have hLast : X - C (k : R) ∣ p := dvd_iff_isRoot.mpr (hRoots k (Nat.lt_succ_self k))
    obtain ⟨q, rfl⟩ := hLast
    have hq : ∀ i : ℕ, i < k → q.eval (i : R) = 0 := by
      intro i hi
      have h := hRoots i (hi.trans (Nat.lt_succ_self k))
      simp only [eval_mul, eval_sub, eval_X, eval_C] at h
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (fun hh => hi.ne (Nat.cast_inj.mp hh)))
    obtain ⟨u, rfl⟩ := ih q hq
    refine ⟨u, ?_⟩
    simp only [falling, prod_range_succ, mul_left_comm, mul_assoc]

/-- Reduction of a coefficient polynomial to a falling factorial forces its
    quotient by the known roots to have residue one throughout the base ring. -/
private theorem falling_factor_with_unit_residue {R S : Type*} [CommRing R] [IsDomain R]
    [CharZero R] [CommRing S] [IsDomain S] (residue : R →+* S) (k : ℕ) (p : R[X])
    (hRoots : ∀ i : ℕ, i < k → p.eval (i : R) = 0)
    (hReduction : p.map residue = (falling R k).map residue) :
    ∃ q : R[X], p = falling R k * q ∧ q.map residue = 1 := by
  obtain ⟨q, rfl⟩ := falling_dvd_of_roots k p hRoots
  refine ⟨q, rfl, ?_⟩
  apply mul_left_cancel₀ ((falling_monic k).map residue).ne_zero
  simpa only [Polynomial.map_mul, mul_one] using hReduction

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

private theorem twice_add_one_lt_power (m : ℕ) (hm : 0 < m) : 2*m+1 < 2^(2*m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m.eq_zero_or_pos with rfl | hpos
    · decide
    have h := ih hpos
    rw [show 2*(m+1)=2*m+2 by omega, pow_add]
    norm_num at *
    omega

private theorem norm_power_div_succ (m j : ℕ) (hm : 0 < m) (hj : j ≤ 2*m) :
    ‖(2:ℚ_[2])^(2*m-1) / (j+1 : ℚ_[2])‖ ≤ 1 := by
  have hv : padicValNat 2 (j+1) < 2*m := by
    by_contra! h
    have hp : 2^padicValNat 2 (j+1) ≤ j+1 := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    have hh := (Nat.pow_le_pow_right (by decide : 0<2) h).trans hp
    have ht := twice_add_one_lt_power m hm
    omega
  have hTwo : (2:ℚ_[2]) ≠ 0 := by exact_mod_cast (by decide : (2:ℕ) ≠ 0)
  have hJ : ((j+1 : ℕ) : ℚ_[2]) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero j)
  have hVtwo : Padic.valuation (2:ℚ_[2]) = 1 := by
    change Padic.valuation ((2:ℕ) : ℚ_[2]) = 1
    rw [Padic.valuation_natCast, padicValNat_self]
    norm_num
  rw [← Nat.cast_succ, Padic.norm_eq_zpow_neg_valuation (div_ne_zero (pow_ne_zero _ hTwo) hJ),
    div_eq_mul_inv, Padic.valuation_mul (pow_ne_zero _ hTwo) (inv_ne_zero hJ),
    Padic.valuation_inv, Padic.valuation_pow, hVtwo, Padic.valuation_natCast]
  apply (zpow_le_one_iff_right₀ (by norm_num : (1:ℝ)<2)).mpr
  omega

/-- Summing a monomial of degree at most `2m` costs fewer than `2m` powers
    of two at the level of polynomial coefficients. -/
private theorem even_weightedPowerSum (m r : ℕ) (hm : 0 < m) (hr : r ≤ 2*m) :
    ∃ p : (ℤ_[2])[X], p.map PadicInt.toZMod = 0 ∧ ∀ d : ℕ,
      ((p.eval (d : ℤ_[2]) : ℤ_[2]) : ℚ_[2]) =
        (2 : ℚ_[2])^(2*m) * ∑ i ∈ range d, (i : ℚ_[2])^r := by
  let c (j : ℕ) : ℤ_[2] :=
    ⟨(2:ℚ_[2])^(2*m-1) / (↑(min j r)+1),
      norm_power_div_succ m (min j r) hm ((min_le_right _ _).trans hr)⟩
  refine ⟨C (2:ℤ_[2]) * ∑ j ∈ range (r+1),
    C ((Nat.stirlingSecond r j : ℤ_[2]) * c j) * falling ℤ_[2] (j+1), ?_, ?_⟩
  · rw [Polynomial.map_mul, Polynomial.map_C, map_ofNat, show (2:ZMod 2)=0 by decide,
      C_0, zero_mul]
  intro d
  have h := congrArg (fun x : ℚ => (x : ℚ_[2])) (sum_pow_eq_falling_eval d r)
  push_cast at h
  rw [h]
  simp only [eval_mul, eval_C, eval_finsetSum, falling_eval_nat, PadicInt.coe_mul,
    PadicInt.coe_sum, PadicInt.coe_natCast]
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ r := by simpa using mem_range.mp hj
  have hc : (c j : ℚ_[2]) = (2:ℚ_[2])^(2*m-1) / (j+1) := by
    change (2:ℚ_[2])^(2*m-1) / (↑(min j r)+1) = _
    rw [min_eq_left hj']
  rw [hc]
  have hp : (2:ℚ_[2])^(2*m) = (2:ℚ_[2])^(2*m-1)*2 := by
    rw [← pow_succ, show (2*m-1)+1=2*m by omega]
  rw [hp]
  change (2:ℚ_[2]) * _ = _
  ring

private theorem pair_pow_expand {R : Type*} [CommRing R] (c b x : R) (q : ℕ) :
    ((c+4*(-x^2+b*x))^q) = c^q + ∑ t ∈ range q, ∑ h ∈ range (t+2),
      ((q.choose (t+1) : R) * ((t+1).choose h : R) * c^(q-(t+1)) *
        (-1)^h * b^(t+1-h)) * ((2:R)^(2*(t+1))*x^(t+1+h)) := by
  have inner (j : ℕ) : (-x^2+b*x)^j = ∑ h ∈ range (j+1),
      (-1:R)^h * b^(j-h) * x^(j+h) * (j.choose h : R) := by
    rw [add_pow]
    refine sum_congr rfl fun h hh => ?_
    have hj : h ≤ j := Nat.le_of_lt_succ (mem_range.mp hh)
    rw [show -x^2=(-1:R)*x^2 by ring, mul_pow, mul_pow b x, ← pow_mul]
    rw [show j+h=2*h+(j-h) by omega, pow_add]
    ring
  rw [show c+4*(-x^2+b*x)=4*(-x^2+b*x)+c by ring, add_pow, sum_range_succ', add_comm]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  refine congrArg (c^q + ·) (sum_congr rfl fun t _ => ?_)
  rw [mul_pow, inner, mul_sum, sum_mul, sum_mul]
  refine sum_congr rfl fun h _ => ?_
  rw [pow_mul]
  ring

/-- The power sums of products of reflected odd integers are given by
    2-integral coefficient polynomials whose mod-two reductions equal `X`. -/
private theorem paired_powerSum (q : ℕ) : ∃ p : (ℤ_[2])[X], p.map PadicInt.toZMod = X ∧ ∀ d : ℕ,
    ((p.eval (d : ℤ_[2]) : ℤ_[2]) : ℚ_[2]) =
      ∑ i ∈ range d, (((2:ℚ_[2])*i+1)*(4*d-(2*i+1)))^q := by
  classical
  let W (t h : ℕ) : (ℤ_[2])[X] :=
    (even_weightedPowerSum (t+1) (t+1+min h (t+1)) (by omega)
      (by have hh := min_le_right h (t+1); omega)).choose
  have hW (t h : ℕ) (hh : h ≤ t+1) : (W t h).map PadicInt.toZMod = 0 ∧
      ∀ d : ℕ, (((W t h).eval (d : ℤ_[2]) : ℤ_[2]) : ℚ_[2]) =
        (2 : ℚ_[2])^(2*(t+1)) * ∑ i ∈ range d, (i : ℚ_[2])^(t+1+h) := by
    have h₀ := (even_weightedPowerSum (t+1) (t+1+min h (t+1)) (by omega)
      (by have hh := min_le_right h (t+1); omega)).choose_spec
    refine ⟨h₀.1, fun d => ?_⟩
    calc
      _ = (2:ℚ_[2])^(2*(t+1)) * ∑ i ∈ range d, (i:ℚ_[2])^(t+1+min h (t+1)) := h₀.2 d
      _ = _ := by rw [min_eq_left hh]
  let S (t h : ℕ) : (ℤ_[2])[X] :=
    C (q.choose (t+1) : ℤ_[2]) * C ((t+1).choose h : ℤ_[2]) * (4*X-1)^(q-(t+1)) *
      (-1)^h * (2*X-1)^(t+1-h)
  refine ⟨X*(4*X-1)^q + ∑ t ∈ range q, ∑ h ∈ range (t+2), S t h * W t h, ?_, ?_⟩
  · have hsum : (∑ t ∈ range q, ∑ h ∈ range (t+2), (S t h * W t h).map
          PadicInt.toZMod) = 0 := by
      apply sum_eq_zero
      intro t _
      apply sum_eq_zero
      intro h hh
      rw [Polynomial.map_mul, (hW t h (by have := mem_range.mp hh; omega)).1,
        mul_zero]
    simp only [Polynomial.map_add, Polynomial.map_sum, hsum, add_zero]
    have hfour : (4 : (ℤ_[2])[X]).map PadicInt.toZMod = 0 := by
      change (C (4:ℤ_[2])).map PadicInt.toZMod = 0
      rw [Polynomial.map_C, map_ofNat, show (4:ZMod 2)=0 by decide, C_0]
    have hneg : -(1 : (ZMod 2)[X]) = 1 := by
      simpa only [map_neg, map_one] using congrArg (C : ZMod 2 → (ZMod 2)[X])
        (by decide : -(1:ZMod 2) = 1)
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_one, hfour, zero_mul, zero_sub, hneg, one_pow, mul_one]
  intro d
  have point (i : ℕ) : ((2:ℚ_[2])*i+1)*(4*d-(2*i+1)) =
      (4*d-1)+4*(-(i:ℚ_[2])^2+(2*d-1)*i) := by ring
  simp_rw [point, pair_pow_expand]
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_comm]
  simp_rw [sum_comm (s := range d), ← mul_assoc, ← mul_sum]
  simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_one, eval_ofNat,
    eval_finsetSum, PadicInt.coe_sum, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_natCast,
    PadicInt.coe_pow, PadicInt.coe_sub, PadicInt.coe_one]
  congr 1
  refine sum_congr rfl fun t _ => sum_congr rfl fun h hh => ?_
  rw [(hW t h (by have := mem_range.mp hh; omega)).2 d]
  simp only [S, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one, eval_ofNat, eval_neg,
    PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_pow, PadicInt.coe_sub, PadicInt.coe_neg,
    PadicInt.coe_one, show ((2:ℤ_[2]):ℚ_[2])=2 from rfl, show ((4:ℤ_[2]):ℚ_[2])=4 from rfl]
  ring

/-- Newton's recurrence for `k! e_k`, in which all weights are integers. -/
private noncomputable def scaledNewton {R : Type*} [CommRing R] (moments : ℕ → R) : ℕ → R
  | 0 => 1
  | k+1 => (-1)^(k+2) * ∑ i : Fin (k+1),
    (-1)^(i:ℕ) * (k.descFactorial (k-i) : R) * scaledNewton moments i * moments (k+1-i)
termination_by k => k
decreasing_by exact i.isLt

private theorem scaledNewton_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (moments : ℕ → R) (k : ℕ) : f (scaledNewton moments k) = scaledNewton (f ∘ moments) k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [scaledNewton]
    | succ k =>
      simp only [scaledNewton, map_mul, map_pow, map_neg, map_one, map_sum, map_natCast,
        Function.comp_apply]
      congr 1
      exact sum_congr rfl fun i _ => by rw [ih i i.isLt]

private lemma sum_antidiagonal_lt_as_fin {R : Type*} [AddCommMonoid R]
    (k : ℕ) (f : ℕ → ℕ → R) :
    (∑ a ∈ antidiagonal k with a.1 < k, f a.1 a.2) = ∑ i : Fin k, f i (k-i) := by
  rw [sum_filter, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => if i < k then f i j else 0),
    sum_range_succ,
    if_neg (lt_irrefl k), add_zero, Fin.sum_univ_eq_sum_range (fun i : ℕ => f i (k-i)) k]
  exact sum_congr rfl fun j hj => if_pos (mem_range.mp hj)

private noncomputable def elementary {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (values : ι → R) (k : ℕ) : R :=
  MvPolynomial.aeval values (MvPolynomial.esymm ι R k)

private theorem scaledNewton_eq_elementary {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {ι : Type*} [Fintype ι] (values : ι → R) (k : ℕ) :
    scaledNewton (fun q => ∑ j, values j ^ q) k = (k.factorial : R)*elementary values k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [scaledNewton, elementary]
    | succ k =>
      have hn := congrArg (MvPolynomial.aeval values)
        (MvPolynomial.mul_esymm_eq_sum ι R (k+1))
      simp only [map_mul, map_pow, map_neg, map_one, map_sum, map_natCast, MvPolynomial.psum,
        MvPolynomial.aeval_X] at hn
      change ((k+1:ℕ):R) * elementary values (k+1) = (-1:R)^(k+2) *
        ∑ a ∈ antidiagonal (k+1) with a.1 < k+1,
          (-1:R)^a.1 * elementary values a.1 * ∑ j, values j ^ a.2 at hn
      rw [sum_antidiagonal_lt_as_fin (R := R) (k+1)
        (fun i q => (-1:R)^i * elementary values i * ∑ j : ι, values j ^ q)] at hn
      calc
        scaledNewton (fun q => ∑ j, values j ^ q) (k+1) = (-1:R)^(k+2) *
            ∑ i : Fin (k+1), (k.factorial:R) *
              ((-1:R)^(i:ℕ) * elementary values i * ∑ j, values j ^ (k+1-i)) := by
          rw [scaledNewton]
          apply congrArg (fun z : R => (-1:R)^(k+2)*z)
          refine sum_congr (rfl : (univ : Finset (Fin (k+1))) = _) fun i _ => ?_
          rw [ih i i.isLt]
          have hle : (i:ℕ) ≤ k := Nat.le_of_lt_succ i.isLt
          have h : (k.descFactorial (k-i) : R) * ((i:ℕ).factorial : R) = (k.factorial : R) := by
            have hk := Nat.factorial_mul_descFactorial (n := k) (k := k-i) (by omega)
            rw [show k-(k-i)=(i:ℕ) by omega, Nat.mul_comm] at hk
            exact_mod_cast hk
          linear_combination (norm := ring) h * ((-1:R)^(i:ℕ) * elementary values i *
            ∑ j, values j ^ (k+1-i))
        _ = (k.factorial:R) * (((k+1:ℕ):R)*elementary values (k+1)) := by
          rw [← mul_sum, hn]
          ring
        _ = ((k+1).factorial:R) * elementary values (k+1) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
          ring

private theorem elementary_one {R : Type*} [CommRing R] (d k : ℕ) :
    elementary (fun _ : Fin d => (1:R)) k = (d.choose k : R) := by
  classical
  simp only [elementary, MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.aeval_X,
    prod_const_one, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]

private theorem scaledNewton_X_int (k : ℕ) : scaledNewton (fun _ => (X : ℤ[X])) k = falling ℤ k := by
  apply eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective : Function.Injective (fun n : ℕ =>
    (n : ℤ)))).mono ?_
  rintro _ ⟨d, rfl⟩
  change (scaledNewton (fun _ => (X : ℤ[X])) k).eval (d:ℤ) = (falling ℤ k).eval (d:ℤ)
  have h := scaledNewton_map (evalRingHom (d:ℤ)) (fun _ => (X:ℤ[X])) k
  change (scaledNewton (fun _ => (X : ℤ[X])) k).eval (d:ℤ) =
    scaledNewton (fun _ => X.eval (d:ℤ)) k at h
  rw [eval_X] at h
  rw [h, falling_eval_nat, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  simpa [elementary_one] using scaledNewton_eq_elementary (fun _ : Fin d => (1:ℤ)) k

private theorem scaledNewton_X_residue (k : ℕ) : scaledNewton (fun _ => (X : (ZMod 2)[X])) k =
    (falling ℤ_[2] k).map PadicInt.toZMod := by
  let reduction : ℤ[X] →+* (ZMod 2)[X] := Polynomial.mapRingHom (Int.castRingHom (ZMod 2))
  have h := scaledNewton_map reduction (fun _ => (X:ℤ[X])) k
  rw [scaledNewton_X_int] at h
  simpa [reduction, falling, Polynomial.map_prod, Polynomial.map_sub, Function.comp_def] using h.symm

private noncomputable def pairValues (d : ℕ) (i : Fin d) : ℚ_[2] :=
  let a := (2:ℚ_[2])*((i : ℕ) : ℚ_[2])+1
  a*(4*d-a)

/-- Pair-product coefficients have the same 2-adic orders as binomial coefficients. -/
private theorem pair_elementary_order (d k : ℕ) (hk : k ≤ d) :
    elementary (pairValues d) k ≠ 0 ∧
      Padic.valuation (elementary (pairValues d) k) = padicValNat 2 (d.choose k) := by
  classical
  let M (j : ℕ) := (paired_powerSum j).choose
  let J := scaledNewton M k
  have hEval (n : ℕ) : ((J.eval (n : ℤ_[2]) : ℤ_[2]) : ℚ_[2]) =
      (k.factorial : ℚ_[2])*elementary (pairValues n) k := by
    let f := PadicInt.Coe.ringHom.comp (evalRingHom (n:ℤ_[2]))
    have hm (j : ℕ) : f (M j) = ∑ i : Fin n, pairValues n i ^ j := by
      change (((M j).eval (n:ℤ_[2]) : ℤ_[2]) : ℚ_[2]) = _
      exact ((paired_powerSum j).choose_spec.2 n).trans
        (Fin.sum_univ_eq_sum_range (fun i : ℕ => (((2:ℚ_[2])*i+1)*(4*n-(2*i+1)))^j) n).symm
    change f (scaledNewton M k) = _
    rw [scaledNewton_map, show f ∘ M = (fun j => ∑ i : Fin n, pairValues n i ^ j) from funext hm,
      scaledNewton_eq_elementary]
  have hRoots (n : ℕ) (hn : n < k) : J.eval (n : ℤ_[2]) = 0 := by
    have he : elementary (pairValues n) k = 0 := by
      unfold elementary MvPolynomial.esymm
      rw [powersetCard_eq_empty.mpr (by simpa using hn), sum_empty, map_zero]
    exact PadicInt.coe_eq_zero.mp (by rw [hEval, he, mul_zero])
  have hMod : J.map PadicInt.toZMod = (falling ℤ_[2] k).map PadicInt.toZMod := by
    have h := scaledNewton_map (Polynomial.mapRingHom PadicInt.toZMod) M k
    have hm : Polynomial.mapRingHom PadicInt.toZMod ∘ M = fun _ => (X : (ZMod 2)[X]) :=
      funext fun j => (paired_powerSum j).choose_spec.1
    rw [hm, scaledNewton_X_residue] at h
    exact h
  obtain ⟨u, hJ, hu⟩ := falling_factor_with_unit_residue PadicInt.toZMod k J hRoots hMod
  let u₀ := u.eval (d:ℤ_[2])
  have hu₀ : PadicInt.toZMod u₀ = 1 := by
    rw [← eval_map_apply, hu, eval_one]
  have huUnit : IsUnit u₀ := by
    by_contra! h
    have hmem : u₀ ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
      simpa only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using h
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, hu₀] at hmem
    exact one_ne_zero hmem
  have huNe : (u₀:ℚ_[2]) ≠ 0 := PadicInt.coe_ne_zero.mpr huUnit.ne_zero
  have hvu : Padic.valuation (u₀:ℚ_[2]) = 0 := by
    have h : ‖(u₀:ℚ_[2])‖ = 1 := PadicInt.isUnit_iff.mp huUnit
    rw [Padic.norm_eq_zpow_neg_valuation huNe] at h
    have hz := (zpow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).injective
      (h.trans (zpow_zero (2:ℝ)).symm)
    omega
  have hEq : (k.factorial : ℚ_[2])*elementary (pairValues d) k =
      (d.descFactorial k : ℚ_[2])*(u₀:ℚ_[2]) := by
    rw [← hEval d, hJ, eval_mul, falling_eval_nat]
    simp [u₀]
  have hd : d.descFactorial k ≠ 0 := (Nat.descFactorial_pos.mpr hk).ne'
  have hd' : (d.descFactorial k : ℚ_[2]) ≠ 0 := by exact_mod_cast hd
  have hFact : (k.factorial : ℚ_[2]) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero k)
  have he : elementary (pairValues d) k ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hEq
    exact (mul_ne_zero hd' huNe) hEq.symm
  have hv := congrArg Padic.valuation hEq
  rw [Padic.valuation_mul hFact he, Padic.valuation_mul hd' huNe, hvu, add_zero,
    Padic.valuation_natCast, Padic.valuation_natCast, Nat.descFactorial_eq_factorial_mul_choose,
    padicValNat.mul (Nat.factorial_ne_zero k) (Nat.choose_pos hk).ne', Nat.cast_add] at hv
  exact ⟨he, by omega⟩

private theorem elementary_powerset {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (a : ι → R) (k : ℕ) : elementary a k = ∑ s ∈ (univ : Finset ι).powersetCard k, ∏ i ∈ s, a i := by
  classical
  simp only [elementary, MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.aeval_X]

private theorem product_by_elementary {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (a : ι → R) (P Q : R[X]) :
    ∏ i, (P+C (a i)*Q) = ∑ j ∈ range (Fintype.card ι+1),
      C (elementary a j)*Q^j*P^(Fintype.card ι-j) := by
  classical
  have hf : ∀ s : Finset ι, s ∈ (univ : Finset ι).powerset → s.card ∈ range (Fintype.card ι+1) := by
    intro s _
    exact mem_range.mpr (Nat.lt_succ_of_le (card_le_univ s))
  simp_rw [add_comm P (C (a _)*Q)]
  rw [Finset.prod_add]
  rw [← sum_fiberwise_of_maps_to hf]
  refine sum_congr rfl fun j _ => ?_
  rw [elementary_powerset, map_sum, sum_mul, sum_mul, powersetCard_eq_filter]
  refine sum_congr rfl fun s hs => ?_
  obtain ⟨_, hsCard⟩ := mem_filter.mp hs
  rw [prod_mul_distrib, ← map_prod, prod_const, prod_const, card_sdiff_of_subset (subset_univ _),
    card_univ, hsCard]

private theorem paired_product {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (a : ι → R) (L : R) :
    ∏ i, (1+C L*X+C (a i)*X^2) = ∑ j ∈ range (Fintype.card ι+1),
      C (elementary a j)*X^(2*j)*(1+C L*X)^(Fintype.card ι-j) := by
  simpa only [pow_mul] using product_by_elementary a (1+C L*X) (X^2)

private theorem choose_three_parts (d a b c : ℕ) :
    d.choose a * (d-a).choose (b+c) * (b+c).choose b =
      d.choose (a+b) * (a+b).choose b * (d-a-b).choose c := by
  have hb : b ≤ b+c := by omega
  have ha : a ≤ a+b := by omega
  rw [Nat.mul_assoc, Nat.choose_mul hb, show b+c-b=c by omega, ← Nat.mul_assoc]
  have hab := Nat.choose_mul (n := d) ha
  rw [show a+b-a=b by omega] at hab
  rw [← hab, show (a+b).choose a=(a+b).choose b by
    rw [← Nat.choose_symm ha, show a+b-a=b by omega]]

private theorem linearPow_coeff {R : Type*} [CommRing R] (L : R) (m k : ℕ) :
    ((1+C L*X)^m).coeff k = (m.choose k : R)*L^k := by
  rw [add_comm, add_pow, finsetSum_coeff]
  simp only [one_pow, mul_one, mul_pow, ← (C : R →+* R[X]).map_pow, coeff_mul_natCast,
    coeff_C_mul_X_pow]
  rw [sum_eq_single k]
  · simp [mul_comm]
  · intro j _ hj
    simp [Ne.symm hj]
  · intro hk
    have hmk : m < k := by simpa using hk
    simp [Nat.choose_eq_zero_of_lt hmk]

private theorem paired_product_coeff {R : Type*} [CommRing R] (d h r : ℕ)
    (a : Fin d → R) (L : R) (hh : h ≤ d) (hr : r ≤ 1) :
    (∏ i, (1+C L*X+C (a i)*X^2)).coeff (2*h+r) =
      ∑ j ∈ range (h+1), (elementary a j) * ((d-j).choose (2*(h-j)+r) : R) * L^(2*(h-j)+r) := by
  rw [paired_product a L, finsetSum_coeff]
  simp only [Fintype.card_fin]
  have hs : range (h+1) ⊆ range (d+1) := range_subset_range.mpr (Nat.succ_le_succ hh)
  refine (sum_subset hs (f := fun j =>
    (C (elementary a j)*X^(2*j)*(1+C L*X)^(d-j)).coeff (2*h+r)) ?_).symm.trans ?_
  · intro j _ hj
    have hj' : h < j := by simpa using hj
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_neg (by omega), mul_zero]
  · refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ h := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega), linearPow_coeff,
      show 2*h+r-2*j=2*(h-j)+r by omega, mul_assoc]

private lemma val_sum_unique_minimum {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (f : ι → ℚ_[2]) {key : ι} (hk : key ∈ S) (hn : f key ≠ 0)
    (hmin : ∀ i ∈ S, i ≠ key → f i = 0 ∨ (f key).valuation < (f i).valuation) :
    (∑ i ∈ S, f i) ≠ 0 ∧ (∑ i ∈ S, f i).valuation = (f key).valuation := by
  have hAdd {s t : ℚ_[2]}
      (hs : s = 0 ∨ (f key).valuation < s.valuation)
      (ht : t = 0 ∨ (f key).valuation < t.valuation) :
      s+t = 0 ∨ (f key).valuation < (s+t).valuation := by
    rcases hs with rfl | hs
    · simpa using ht
    rcases ht with rfl | ht
    · simpa using (Or.inr hs : s = 0 ∨ (f key).valuation < s.valuation)
    by_cases h : s+t = 0
    · exact Or.inl h
    · exact Or.inr ((lt_min hs ht).trans_le (Padic.le_valuation_add h))
  have hSum (T : Finset ι) (hT : ∀ i ∈ T, f i = 0 ∨ (f key).valuation < (f i).valuation) :
      ∑ i ∈ T, f i = 0 ∨ (f key).valuation < (∑ i ∈ T, f i).valuation := by
    induction T using Finset.cons_induction with
    | empty => exact Or.inl (by simp)
    | cons i T hi ih =>
      rw [sum_cons]
      exact hAdd (hT i (by simp)) (ih (fun j hj => hT j (by simp [hj])))
  rw [← sum_erase_add _ _ hk]
  set rest := ∑ i ∈ S.erase key, f i
  have ht : rest = 0 ∨ (f key).valuation < rest.valuation :=
    hSum _ fun i hi => hmin i (mem_erase.mp hi).2 (mem_erase.mp hi).1
  rcases ht with ht | ht
  · simpa [ht] using hn
  have hneg (z : ℚ_[2]) : (-z).valuation = z.valuation := by
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    rw [neg_eq_neg_one_mul, Padic.valuation_mul (by norm_num) hz,
      show Padic.valuation (-1:ℚ_[2])=0 by
        rw [show (-1:ℚ_[2])=((-1:ℤ):ℚ_[2]) by simp, Padic.valuation_intCast]; simp,
      zero_add]
  have hs : rest+f key ≠ 0 := by
    intro hs
    have he := eq_neg_of_add_eq_zero_left hs
    rw [he,hneg] at ht
    omega
  have lower := (min_eq_right ht.le).symm.trans_le (Padic.le_valuation_add hs)
  have hrestore : rest + f key + -rest = f key := by ring
  have upper := Padic.le_valuation_add (show rest+f key+-rest ≠ 0 by rwa [hrestore])
  rw [hrestore, hneg] at upper
  exact ⟨hs, by omega⟩

private lemma choose_penalty (l r : ℕ) (hl : 0 < l) (hr : r ≤ 1) :
    padicValNat 2 ((2*l+r).choose l) < 2*l := by
  by_contra! h
  have hv := Nat.pow_factorization_choose_le (p := 2) (k := l) (by omega : 0 < 2*l+r)
  rw [Nat.factorization_def _ (by decide : Nat.Prime 2)] at hv
  have hp := (Nat.pow_le_pow_right (by decide : 0<2) h).trans hv
  have ht := twice_add_one_lt_power l hl
  omega

private lemma nat_penalty (l : ℕ) (hl : 0 < l) : padicValNat 2 (l+1) < 2*l := by
  by_contra! h
  have hv : 2^padicValNat 2 (l+1) ≤ l+1 := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have hp := (Nat.pow_le_pow_right (by decide : 0<2) h).trans hv
  have ht := twice_add_one_lt_power l hl
  omega

private lemma paired_choose_order (d h j r : ℕ) (hj : j < h) (hr : r ≤ 1)
    (hd : h+r ≤ d) (hterm : 2*(h-j)+r ≤ d-j) :
    padicValNat 2 (d.choose h) + padicValNat 2 ((d-h).choose r) <
      padicValNat 2 (d.choose j) + padicValNat 2 ((d-j).choose (2*(h-j)+r)) + 4*(h-j) := by
  let l := h-j
  have hl : 0 < l := by dsimp [l]; omega
  have hsum : j+l=h := by dsimp [l]; omega
  have ht : l+r ≤ d-h := by dsimp [l] at *; omega
  have hterm' : 2*l+r ≤ d-j := hterm
  have hp := choose_three_parts d j l (l+r)
  rw [Nat.sub_sub, hsum, show l+(l+r)=2*l+r by omega] at hp
  have hval := congrArg (padicValNat 2) hp
  have hdj : d.choose j ≠ 0 := Nat.choose_ne_zero (by omega)
  have hdh : d.choose h ≠ 0 := Nat.choose_ne_zero (by omega)
  have hhl : h.choose l ≠ 0 := Nat.choose_ne_zero (by dsimp [l]; omega)
  have hlr : (2*l+r).choose l ≠ 0 := Nat.choose_ne_zero (by omega)
  rw [padicValNat.mul (mul_ne_zero hdj (Nat.choose_ne_zero hterm')) hlr,
    padicValNat.mul hdj (Nat.choose_ne_zero hterm'),
    padicValNat.mul (mul_ne_zero hdh hhl) (Nat.choose_ne_zero ht), padicValNat.mul hdh hhl] at hval
  have hk := choose_penalty l r hl hr
  have hn := nat_penalty l hl
  have hlead : padicValNat 2 ((d-h).choose r) ≤
      padicValNat 2 ((d-h).choose (l+r)) + padicValNat 2 (l+1) := by
    rcases (by omega : r=0 ∨ r=1) with rfl | rfl
    · simp
    · have h₀ := Nat.choose_mul (n := d-h) (k := l+1) (s := 1) (by omega)
      simp only [Nat.choose_one_right, Nat.add_sub_cancel] at h₀
      have h₁ := congrArg (padicValNat 2) h₀
      rw [padicValNat.mul (Nat.choose_ne_zero ht) (by omega),
        padicValNat.mul (by omega) (Nat.choose_ne_zero (by omega))] at h₁
      rw [Nat.choose_one_right]
      omega
  change _ < padicValNat 2 (d.choose j) + padicValNat 2 ((d-j).choose (2*l+r)) + 4*l
  omega

/-- The leading paired term controls every coefficient of the complete even block. -/
private theorem paired_coefficient_order (d h r : ℕ) (hd : 0 < d) (hr : r ≤ 1) (hh : h+r ≤ d) :
    let L : ℚ_[2] := ((4*d : ℕ) : ℚ_[2])
    let b := (∏ i : Fin d, (1+C L*X+C (pairValues d i)*X^2)).coeff (2*h+r)
    b ≠ 0 ∧ b.valuation = (padicValNat 2 (d.choose h) : ℤ) +
      padicValNat 2 ((d-h).choose r) + (r:ℤ)*L.valuation := by
  dsimp only
  let L : ℚ_[2] := ((4*d : ℕ) : ℚ_[2])
  let f (j : ℕ) : ℚ_[2] := elementary (pairValues d) j *
    ((d-j).choose (2*(h-j)+r) : ℚ_[2]) * L^(2*(h-j)+r)
  have hL : L ≠ 0 := by
    dsimp [L]
    exact_mod_cast (by omega : 4*d ≠ 0)
  have hLv : 2 ≤ L.valuation := by
    dsimp [L]
    rw [Padic.valuation_natCast, padicValNat.mul (by decide : (4:ℕ)≠0) hd.ne']
    have hv : padicValNat 2 4 = 2 := padicValNat.prime_pow (p := 2) 2
    rw [hv, Nat.cast_add]
    omega
  have hTerm (j : ℕ) (hj : j ≤ h) (ht : 2*(h-j)+r ≤ d-j) : f j ≠ 0 ∧
      (f j).valuation = (padicValNat 2 (d.choose j) : ℤ) +
        padicValNat 2 ((d-j).choose (2*(h-j)+r)) + ((2*(h-j)+r:ℕ):ℤ)*L.valuation := by
    have he := pair_elementary_order d j (by omega)
    have hc : ((d-j).choose (2*(h-j)+r) : ℚ_[2]) ≠ 0 := by
      exact_mod_cast Nat.choose_ne_zero ht
    have hp := pow_ne_zero (2*(h-j)+r) hL
    refine ⟨mul_ne_zero (mul_ne_zero he.1 hc) hp, ?_⟩
    dsimp only [f]
    rw [Padic.valuation_mul (mul_ne_zero he.1 hc) hp, Padic.valuation_mul he.1 hc,
      he.2, Padic.valuation_natCast, Padic.valuation_pow]
  have hf := hTerm h (by omega) (by omega)
  simp only [Nat.sub_self, mul_zero, zero_add] at hf
  rw [paired_product_coeff d h r (pairValues d) L (by omega) hr]
  change (∑ j ∈ range (h+1), f j) ≠ 0 ∧ _
  have hMin := val_sum_unique_minimum (range (h+1)) f (mem_range.mpr (by omega : h<h+1)) hf.1
  refine (hMin ?_).imp_right (fun hx => hx.trans hf.2)
  intro j hj hne
  have hj' : j < h := by have := mem_range.mp hj; omega
  by_cases ht : 2*(h-j)+r ≤ d-j
  · right
    rw [hf.2,(hTerm j hj'.le ht).2]
    have hc := paired_choose_order d h j r hj' hr hh ht
    have hg := mul_le_mul_of_nonneg_left hLv (show 0 ≤ (2:ℤ)*((h-j:ℕ):ℤ) by positivity)
    have hc' : ((padicValNat 2 (d.choose h) : ℤ) +
        padicValNat 2 ((d-h).choose r)) < (padicValNat 2 (d.choose j) : ℤ) +
          padicValNat 2 ((d-j).choose (2*(h-j)+r)) + 4*((h-j:ℕ):ℤ) := by exact_mod_cast hc
    push_cast
    simp only [padicValRat.of_nat]
    nlinarith only [hc', hg]
  · left
    change elementary (pairValues d) j * ((d-j).choose (2*(h-j)+r) : ℚ_[2]) * _ = 0
    simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge ht)]

private theorem elementary_eq_linearCoeff {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (a : ι → R) (k : ℕ) : (∏ i, (1+C (a i)*X)).coeff k = elementary a k := by
  classical
  rw [product_by_elementary a 1 X, finsetSum_coeff]
  simp only [one_pow, mul_one, coeff_C_mul_X_pow]
  rw [sum_eq_single k]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · intro hk
    have hd : Fintype.card ι < k := by simpa using hk
    have hempty : (univ : Finset ι).powersetCard k = ∅ := powersetCard_eq_empty.mpr (by simpa)
    simp [elementary_powerset, hempty]

private theorem elementary_eq_reversedCoeff {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (a : ι → R) (k : ℕ) (hk : k ≤ Fintype.card ι) :
    (∏ i, (C (a i)+X)).coeff k = elementary a (Fintype.card ι-k) := by
  classical
  have hform : (∏ i, (C (a i)+X)) = ∏ i, (X+C (a i)*1) := by
    simp only [mul_one, add_comm]
  rw [hform, product_by_elementary a X 1, finsetSum_coeff]
  simp only [one_pow, mul_one, coeff_C_mul_X_pow]
  rw [sum_eq_single (Fintype.card ι-k)]
  · simp [Nat.sub_sub_self hk]
  · intro j hj hne
    have hj' : j ≤ Fintype.card ι := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [if_neg (by omega)]
  · intro hbad
    exact False.elim (hbad (mem_range.mpr (by omega)))

private noncomputable def oddAsPadic (i : ℕ) : ℚ_[2] := ((2*i+1 : ℕ) : ℚ_[2])

private noncomputable def oddIntegerProduct (m : ℕ) : (ℚ_[2])[X] :=
    ∏ i ∈ range m, (1+C (oddAsPadic i)*X)

private theorem oddIntegerProduct_pairs (d : ℕ) :
    oddIntegerProduct (2*d) = ∏ i : Fin d,
      (1+C ((4*d : ℕ):ℚ_[2])*X+C (pairValues d i)*X^2) := by
  classical
  let g (i : ℕ) : (ℚ_[2])[X] := 1+C (oddAsPadic i)*X
  change ∏ i ∈ range (2*d), g i = _
  rw [two_mul, prod_range_add]
  have hReflect : (∏ i ∈ range d, g (d+i)) = ∏ i ∈ range d, g (2*d-1-i) := by
    rw [← prod_range_reflect (fun i => g (d+i)) d]
    refine prod_congr rfl fun i hi => ?_
    congr 1
    have := mem_range.mp hi
    omega
  rw [hReflect, ← prod_mul_distrib]
  rw [← Fin.prod_univ_eq_prod_range (fun i : ℕ => g i * g (2*d-1-i)) d]
  refine prod_congr rfl fun i _ => ?_
  have hi : (i:ℕ) < d := i.isLt
  have ha : oddAsPadic i + oddAsPadic (2*d-1-i) = ((4*d : ℕ):ℚ_[2]) := by
    unfold oddAsPadic
    norm_cast
    omega
  have hb : oddAsPadic i * oddAsPadic (2*d-1-i) = pairValues d i := by
    unfold pairValues
    simp only [oddAsPadic, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [Nat.cast_sub (by omega : (i:ℕ)≤2*d-1), Nat.cast_sub (by omega : 1≤2*d)]
    push_cast
    ring
  simp only [g]
  rw [show (1+C (oddAsPadic i)*X)*(1+C (oddAsPadic (2*d-1-i))*X) =
      1+C (oddAsPadic i+oddAsPadic (2*d-1-i))*X+
        C (oddAsPadic i*oddAsPadic (2*d-1-i))*X^2 by rw [map_add, map_mul]; ring, ha, hb]

private theorem oddIntegerProduct_even_even (d h : ℕ) (hh : h ≤ d) :
    (oddIntegerProduct (2*d)).coeff (2*h) ≠ 0 ∧
      ((oddIntegerProduct (2*d)).coeff (2*h)).valuation = padicValNat 2 (d.choose h) := by
  rcases d.eq_zero_or_pos with rfl | hd
  · obtain rfl : h = 0 := by omega
    simp [oddIntegerProduct]
  rw [oddIntegerProduct_pairs]
  simpa using paired_coefficient_order d h 0 hd (by decide) (by omega)

private theorem oddIntegerProduct_even_odd (d h : ℕ) (hh : h < d) :
    (oddIntegerProduct (2*d)).coeff (2*h+1) ≠ 0 ∧
      ((oddIntegerProduct (2*d)).coeff (2*h+1)).valuation =
        (2:ℤ)+2*(padicValNat 2 d : ℤ)+padicValNat 2 ((d-1).choose h) := by
  have hd : 0 < d := by omega
  have hNat := Nat.choose_mul_succ_eq (d-1) h
  rw [show d-1+1=d by omega] at hNat
  have hv := congrArg (padicValNat 2) hNat
  rw [padicValNat.mul (Nat.choose_ne_zero (by omega)) hd.ne',
    padicValNat.mul (Nat.choose_ne_zero hh.le) (by omega)] at hv
  have hp : padicValNat 2 (4*d) = 2+padicValNat 2 d := by
    rw [padicValNat.mul (by decide : (4:ℕ) ≠ 0) hd.ne']
    rw [show padicValNat 2 4 = 2 from padicValNat.prime_pow (p := 2) 2]
  obtain ⟨hn, hv'⟩ := paired_coefficient_order d h 1 hd (by decide) (by omega)
  rw [oddIntegerProduct_pairs]
  refine ⟨hn, ?_⟩
  simp only [Nat.choose_one_right, Nat.cast_one, one_mul, Padic.valuation_natCast, hp, Nat.cast_add]
    at hv'
  omega

private theorem oddAsPadic_order (j : ℕ) : oddAsPadic j ≠ 0 ∧ (oddAsPadic j).valuation = 0 := by
  unfold oddAsPadic
  refine ⟨?_, ?_⟩
  · exact_mod_cast (by omega : 2*j+1 ≠ 0)
  · rw [Padic.valuation_natCast, padicValNat.eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2*j+1)]
    rfl

private lemma oddIntegerProduct_succ_coeff (m k : ℕ) :
    (oddIntegerProduct (m+1)).coeff (k+1) = (oddIntegerProduct m).coeff (k+1) +
      (oddIntegerProduct m).coeff k * oddAsPadic m := by
  unfold oddIntegerProduct
  rw [prod_range_succ, mul_add, mul_one, coeff_add, ← mul_assoc, coeff_mul_X, coeff_mul_C]

private lemma steady_sum {x y : ℚ_[2]} (hx : x≠0)
    (hy : y=0 ∨ x.valuation<y.valuation) : x+y≠0 ∧ (x+y).valuation=x.valuation := by
  let f : Fin 2 → ℚ_[2] := ![x,y]
  have h := val_sum_unique_minimum (univ : Finset (Fin 2)) f (key := 0) (mem_univ _)
    (by simpa [f] using hx) (by
      intro i _ hi
      fin_cases i
      · exact False.elim (hi rfl)
      · simpa [f] using hy)
  simpa [f, Fin.sum_univ_two] using h

private lemma oddIntegerProduct_zero (m : ℕ) : (oddIntegerProduct m).coeff 0 = 1 := by
  induction m with
  | zero => simp [oddIntegerProduct]
  | succ m ih =>
    unfold oddIntegerProduct at *
    rw [prod_range_succ, mul_add, mul_one, coeff_add, ← mul_assoc, coeff_mul_X_zero, add_zero, ih]

private lemma oddIntegerProduct_degree_bound (m k : ℕ) (hk : m < k) :
    (oddIntegerProduct m).coeff k = 0 := by
  classical
  rw [oddIntegerProduct, ← Fin.prod_univ_eq_prod_range, elementary_eq_linearCoeff, elementary_powerset]
  have hempty : (univ : Finset (Fin m)).powersetCard k = ∅ := powersetCard_eq_empty.mpr (by simpa)
  rw [hempty, sum_empty]

private theorem oddIntegerProduct_odd_even (d h : ℕ) (hh : h ≤ d) :
    (oddIntegerProduct (2*d+1)).coeff (2*h) ≠ 0 ∧
      ((oddIntegerProduct (2*d+1)).coeff (2*h)).valuation = padicValNat 2 (d.choose h) := by
  rcases h.eq_zero_or_pos with rfl | hpos
  · simp [oddIntegerProduct_zero]
  have hnext : 2*h-1+1=2*h := by omega
  have hprev : 2*(h-1)+1=2*h-1 := by omega
  have hcoeff := oddIntegerProduct_succ_coeff (2*d) (2*h-1)
  rw [hnext, ← hprev] at hcoeff
  rw [hcoeff]
  obtain ⟨he, hve⟩ := oddIntegerProduct_even_even d h hh
  obtain ⟨ho, hvo⟩ := oddIntegerProduct_even_odd d (h-1) (by omega)
  obtain ⟨hu, hvu⟩ := oddAsPadic_order (2*d)
  refine (steady_sum he (Or.inr ?_)).imp_right (fun hv => hv.trans hve)
  rw [hve, Padic.valuation_mul ho hu, hvo, hvu, add_zero]
  have hchoose := Nat.add_one_mul_choose_eq (d-1) (h-1)
  rw [show d-1+1=d by omega, show h-1+1=h by omega] at hchoose
  have hval := congrArg (padicValNat 2) hchoose
  rw [padicValNat.mul (by omega : d ≠ 0) (Nat.choose_ne_zero (by omega)),
    padicValNat.mul (Nat.choose_ne_zero hh) hpos.ne'] at hval
  omega

private theorem oddIntegerProduct_odd_odd (d h : ℕ) (hh : h ≤ d) :
    (oddIntegerProduct (2*d+1)).coeff (2*h+1) ≠ 0 ∧
      ((oddIntegerProduct (2*d+1)).coeff (2*h+1)).valuation = padicValNat 2 (d.choose h) := by
  rw [oddIntegerProduct_succ_coeff, add_comm]
  obtain ⟨he, hve⟩ := oddIntegerProduct_even_even d h hh
  obtain ⟨hu, hvu⟩ := oddAsPadic_order (2*d)
  have hev := (Padic.valuation_mul he hu).trans (by rw [hve, hvu, add_zero])
  refine (steady_sum (mul_ne_zero he hu) ?_).imp_right (fun hv => hv.trans hev)
  by_cases hlt : h < d
  · right
    obtain ⟨_, hvo⟩ := oddIntegerProduct_even_odd d h hlt
    rw [hev, hvo]
    have hchoose := Nat.choose_mul_succ_eq (d-1) h
    rw [show d-1+1=d by omega] at hchoose
    have hval := congrArg (padicValNat 2) hchoose
    rw [padicValNat.mul (Nat.choose_ne_zero (by omega)) (by omega : d ≠ 0),
      padicValNat.mul (Nat.choose_ne_zero hh) (by omega)] at hval
    omega
  · left
    exact oddIntegerProduct_degree_bound (2*d) (2*h+1) (by omega)

private noncomputable def oddReciprocalProduct (m : ℕ) : (ℚ_[2])[X] :=
    ∏ i ∈ range m, (1+C (oddAsPadic i)⁻¹*X)

private lemma oddProduct_unit (m : ℕ) :
    (∏ i ∈ range m, oddAsPadic i) ≠ 0 ∧ (∏ i ∈ range m, oddAsPadic i).valuation = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ]
    obtain ⟨hn, hv⟩ := oddAsPadic_order m
    exact ⟨mul_ne_zero ih.1 hn, by rw [Padic.valuation_mul ih.1 hn, ih.2, hv, add_zero]⟩

private lemma oddReciprocalProduct_reverse (m k : ℕ) (hk : k ≤ m) :
    (∏ i ∈ range m, oddAsPadic i) * (oddReciprocalProduct m).coeff k =
      (oddIntegerProduct m).coeff (m-k) := by
  classical
  rw [← coeff_C_mul, oddReciprocalProduct, map_prod, ← prod_mul_distrib]
  have hf : (∏ i ∈ range m, C (oddAsPadic i)*(1+C (oddAsPadic i)⁻¹*X)) =
      ∏ i ∈ range m, (C (oddAsPadic i)+X) := by
    apply prod_congr rfl
    intro i _
    rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (oddAsPadic_order i).1, map_one, one_mul]
  rw [hf, oddIntegerProduct, ← Fin.prod_univ_eq_prod_range, ← Fin.prod_univ_eq_prod_range,
    elementary_eq_reversedCoeff _ _ (by simpa), elementary_eq_linearCoeff]
  simp

private lemma oddReciprocalProduct_order_of_reverse (m k : ℕ) (hk : k ≤ m) (v : ℤ)
    (hv : (oddIntegerProduct m).coeff (m-k) ≠ 0 ∧
      ((oddIntegerProduct m).coeff (m-k)).valuation = v) :
    (oddReciprocalProduct m).coeff k ≠ 0 ∧ ((oddReciprocalProduct m).coeff k).valuation = v := by
  have hrev := oddReciprocalProduct_reverse m k hk
  have hneq : (oddReciprocalProduct m).coeff k ≠ 0 := by
    intro hz
    exact hv.1 (by rw [← hrev, hz, mul_zero])
  have heq := congrArg Padic.valuation hrev
  rw [Padic.valuation_mul (oddProduct_unit m).1 hneq, (oddProduct_unit m).2, zero_add, hv.2] at heq
  exact ⟨hneq, heq⟩

/-- Every coefficient of a finite product of reciprocal odd integers has an exact 2-adic order. -/
private theorem odd_reciprocal_coefficient_order (m k : ℕ) (hk : k ≤ m) :
    (oddReciprocalProduct m).coeff k ≠ 0 ∧
      ((oddReciprocalProduct m).coeff k).valuation =
        if m%2=0 ∧ k%2=1 then
          (2:ℤ)+2*(padicValNat 2 (m/2) : ℤ)+padicValNat 2 ((m/2-1).choose (k/2))
        else padicValNat 2 ((m/2).choose (k/2)) := by
  apply oddReciprocalProduct_order_of_reverse m k hk
  let d := m/2
  let h := k/2
  have hm : m%2 = 0 ∨ m%2 = 1 := by omega
  have hc : k%2 = 0 ∨ k%2 = 1 := by omega
  rcases hm with hm | hm <;> rcases hc with hc | hc
  · rw [if_neg (by omega)]
    have hm' : m=2*d := by dsimp [d]; omega
    have hk' : m-k=2*(d-h) := by dsimp [d, h]; omega
    have hs : h ≤ d := by dsimp [d, h]; omega
    rw [← Nat.choose_symm hs, hk', hm']
    exact oddIntegerProduct_even_even d (d-h) (by omega)
  · rw [if_pos ⟨hm,hc⟩]
    have hm' : m=2*d := by dsimp [d]; omega
    have hk' : m-k=2*(d-1-h)+1 := by dsimp [d, h]; omega
    have hs : h ≤ d-1 := by dsimp [d, h]; omega
    rw [← Nat.choose_symm hs, hk', hm']
    simpa only [show 2*d/2=d by omega] using
      oddIntegerProduct_even_odd d (d-1-h) (by dsimp [d, h] at *; omega)
  · rw [if_neg (by omega)]
    have hm' : m=2*d+1 := by dsimp [d]; omega
    have hk' : m-k=2*(d-h)+1 := by dsimp [d, h]; omega
    have hs : h ≤ d := by dsimp [d, h]; omega
    rw [← Nat.choose_symm hs, hk', hm']
    exact oddIntegerProduct_odd_odd d (d-h) (by omega)
  · rw [if_neg (by omega)]
    have hm' : m=2*d+1 := by dsimp [d]; omega
    have hk' : m-k=2*(d-h) := by dsimp [d, h]; omega
    have hs : h ≤ d := by dsimp [d, h]; omega
    rw [← Nat.choose_symm hs, hk', hm']
    exact oddIntegerProduct_odd_even d (d-h) (by omega)

private lemma int_residue_norm (u : ℤ_[2]) : PadicInt.toZMod u = 0 ↔ ‖u‖ < 1 := by
  have hker : (PadicInt.toZMod u = 0) ↔ u ∈ RingHom.ker (PadicInt.toZMod : ℤ_[2] →+* ZMod 2) :=
    RingHom.mem_ker.symm
  rw [hker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton,
    ← PadicInt.norm_lt_one_iff_dvd]

private theorem equal_order_sum_odd {ι : Type*} (S : Finset ι) (f : ι → ℚ_[2]) (v : ℤ)
    (hlo : ∀ i ∈ S, f i ≠ 0 ∧ v ≤ (f i).valuation)
    (hodd : Odd (S.filter fun i => (f i).valuation = v).card) :
    (∑ i ∈ S, f i) ≠ 0 ∧ (∑ i ∈ S, f i).valuation = v := by
  classical
  let t : ℚ_[2] := 2^(-v)
  have ht : t ≠ 0 := zpow_ne_zero _ (by norm_num : (2 : ℚ_[2]) ≠ 0)
  have htwo : (2 : ℚ_[2]).valuation = 1 := Padic.valuation_p
  have htv : t.valuation = -v := by rw [show t=(2:ℚ_[2])^(-v) from rfl, Padic.valuation_zpow, htwo, mul_one]
  have hv (i : ι) (hi : i ∈ S) : (t*f i).valuation = (f i).valuation-v := by
    rw [Padic.valuation_mul ht (hlo i hi).1, htv]
    omega
  let z (i : ι) : ℤ_[2] := if hi : i ∈ S then
    ⟨t*f i, (Padic.norm_le_one_iff_val_nonneg _).mpr (by rw [hv i hi]; exact sub_nonneg.mpr (hlo i hi).2)⟩
    else 0
  have hz (i : ι) (hi : i ∈ S) : (z i : ℚ_[2]) = t*f i := by simp [z, hi]
  have hzv (i : ι) (hi : i ∈ S) : ‖z i‖ = (2 : ℝ)^(-((f i).valuation-v)) := by
    rw [PadicInt.norm_def, hz i hi, Padic.norm_eq_zpow_neg_valuation (mul_ne_zero ht (hlo i hi).1), hv i hi]
    norm_num
  have hres (i : ι) (hi : i ∈ S) : PadicInt.toZMod (z i) = if (f i).valuation = v then (1 : ZMod 2) else 0 := by
    by_cases heq : (f i).valuation = v
    · rw [if_pos heq]
      have hn : PadicInt.toZMod (z i) ≠ 0 := by
        change ¬ (PadicInt.toZMod (z i) = 0)
        rw [int_residue_norm, hzv i hi, heq, sub_self, neg_zero, zpow_zero]
        exact lt_irrefl _
      exact (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ hn
    · rw [if_neg heq, int_residue_norm, hzv i hi, ← zpow_zero (2:ℝ),
        zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ)<2)]
      have := (hlo i hi).2
      omega
  let Z := ∑ i ∈ S, z i
  have hZ : (Z : ℚ_[2]) = t * ∑ i ∈ S, f i := by
    change (PadicInt.Coe.ringHom (∑ i ∈ S, z i)) = _
    rw [map_sum, mul_sum]
    exact sum_congr rfl hz
  have hmap : PadicInt.toZMod Z = (1 : ZMod 2) := by
    change PadicInt.toZMod (∑ i ∈ S, z i) = _
    rw [map_sum, sum_congr rfl hres, ← sum_filter]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    obtain ⟨w, hw⟩ := hodd
    rw [hw]
    have htwoZ : (2 : ZMod 2) = 0 := by decide
    push_cast
    rw [htwoZ, zero_mul, zero_add]
  have hZn : Z ≠ 0 := by
    intro h
    rw [h, map_zero] at hmap
    exact zero_ne_one hmap
  have hn : ∑ i ∈ S, f i ≠ 0 := by
    intro h
    rw [h, mul_zero] at hZ
    exact hZn (PadicInt.coe_eq_zero.mp hZ)
  have hnorm : ‖Z‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt ?_)
    rw [← int_residue_norm, hmap]
    exact one_ne_zero
  rw [PadicInt.norm_def, hZ,
    Padic.norm_eq_zpow_neg_valuation (mul_ne_zero ht hn), ← zpow_zero (2:ℝ)] at hnorm
  simp only [Nat.cast_ofNat] at hnorm
  have horder := (zpow_right_inj₀ (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)).mp hnorm
  rw [Padic.valuation_mul ht hn, htv] at horder
  exact ⟨hn, by omega⟩


open OMA.S_mo_263236 (H)
private def odd (i : ℕ) : ℚ := ((2*i+1 : ℕ) : ℚ)

private lemma odd_pos (i : ℕ) : 0 < odd i := by unfold odd; positivity

private lemma odd_order (i : ℕ) : padicValRat 2 (odd i) = 0 := by
  rw [odd, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2*i+1)]
  rfl

open Polynomial

private noncomputable def linear (a : ℚ) : ℚ[X] := 1 + C a * X

/-- The product whose coefficient at `k` is `a^k * H(n,k)`. -/
private noncomputable def reciprocalProduct (a : ℚ) (n : ℕ) : ℚ[X] :=
  ∏ i ∈ range n, linear (a / ((i+1 : ℕ) : ℚ))

private noncomputable def oddProduct (a : ℚ) (n : ℕ) : ℚ[X] :=
  ∏ i ∈ range n, linear (a / odd i)

private lemma succ_range_eq_Icc (n : ℕ) :
    (range n).map ⟨Nat.succ, Nat.succ_injective⟩ = Icc 1 n := by
  ext i
  simp only [mem_map, mem_range, Function.Embedding.coeFn_mk, mem_Icc]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro hi
    exact ⟨i-1, by omega, by omega⟩

private theorem reciprocalProduct_coeff (a : ℚ) (n k : ℕ) :
    (reciprocalProduct a n).coeff k =
      a^k * (∑ s ∈ (Icc 1 n).powersetCard k, ∏ i ∈ s, (1/(i:ℚ))) := by
  have hp : reciprocalProduct a n = ∏ i ∈ Icc 1 n, linear (a/(i:ℚ)) := by
    rw [← succ_range_eq_Icc n, prod_map]
    rfl
  have hf (s : Finset ℕ) :
      (∏ i ∈ s, C (a/(i:ℚ))*X).coeff k =
        if s.card = k then a^k*(∏ i ∈ s, (1/(i:ℚ))) else 0 := by
    rw [prod_mul_distrib, ← map_prod, prod_const, coeff_C_mul_X_pow]
    by_cases hs : s.card = k
    · simp only [hs, if_true, div_eq_mul_inv, one_mul, prod_mul_distrib, prod_const]
    · simp [hs, Ne.symm hs]
  rw [hp]
  simp_rw [linear]
  rw [prod_one_add, finsetSum_coeff]
  simp_rw [hf]
  rw [← sum_filter, ← powersetCard_eq_filter, mul_sum]

private lemma linear_zero (a : ℚ) : (linear a).coeff 0 = 1 := by simp [linear]

private lemma prod_coeff_zero {p q : ℚ[X]} : (p*q).coeff 0 = p.coeff 0*q.coeff 0 := by
  rw [coeff_mul]
  simp

private lemma reciprocalProduct_zero (a : ℚ) (n : ℕ) : (reciprocalProduct a n).coeff 0 = 1 := by
  rw [reciprocalProduct_coeff]
  simp

private lemma oddProduct_zero (a : ℚ) (n : ℕ) : (oddProduct a n).coeff 0 = 1 := by
  unfold oddProduct
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ, prod_coeff_zero, ih, linear_zero, mul_one]

private lemma reciprocalProduct_succ (a : ℚ) (n : ℕ) :
    reciprocalProduct a (n+1) = reciprocalProduct a n * linear (a / ((n+1 : ℕ) : ℚ)) := by
  exact prod_range_succ _ _

private lemma oddProduct_succ (a : ℚ) (n : ℕ) :
    oddProduct a (n+1) = oddProduct a n * linear (a / odd n) := by
  exact prod_range_succ _ _

private theorem reciprocalProduct_double (a : ℚ) (n : ℕ) :
    reciprocalProduct (2*a) (2*n) = reciprocalProduct a n * oddProduct (2*a) n := by
  induction n with
  | zero => simp [reciprocalProduct, oddProduct]
  | succ n ih =>
    have hd : (2*a) / ((2*n+1+1 : ℕ) : ℚ) = a / ((n+1 : ℕ) : ℚ) := by
      push_cast
      have hn : (n:ℚ)+1 ≠ 0 := by positivity
      field_simp
      ring
    rw [show 2*(n+1)=(2*n+1)+1 by omega, reciprocalProduct_succ, reciprocalProduct_succ,
      ih, hd, reciprocalProduct_succ, oddProduct_succ]
    change reciprocalProduct a n * oddProduct (2*a) n * linear ((2*a) / odd n) * _ = _
    ac_rfl

private theorem reciprocalProduct_double_add_one (a : ℚ) (n : ℕ) :
    reciprocalProduct (2*a) (2*n+1) = reciprocalProduct a n * oddProduct (2*a) (n+1) := by
  rw [reciprocalProduct_succ, reciprocalProduct_double, oddProduct_succ, mul_assoc]
  rfl


local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

private theorem H_pos (n j : ℕ) (hj : j ≤ n) : 0 < H n j := by
  have hcard : (Icc 1 n).card = n := by simp
  unfold H
  apply sum_pos
  · intro s hs
    apply prod_pos
    intro i hi
    have hi' := mem_Icc.mp ((mem_powersetCard.mp hs).1 hi)
    have hip : 0 < (i:ℚ) := by exact_mod_cast (by omega : 0 < i)
    positivity
  · apply powersetCard_nonempty.mpr
    rwa [hcard]

private theorem H_full (n : ℕ) : H n n = ((n.factorial : ℕ) : ℚ)⁻¹ := by
  have hcard : (Icc 1 n).card = n := by simp
  unfold H
  have hsingle : (Icc 1 n).powersetCard n = {Icc 1 n} := by
    simpa only [hcard] using powersetCard_self (Icc 1 n)
  rw [hsingle, sum_singleton]
  simp only [one_div]
  rw [prod_inv_distrib]
  have hp : (∏ i ∈ Icc 1 n, (i : ℚ)) = (n.factorial : ℚ) := by
    rw [← succ_range_eq_Icc, Finset.prod_map]
    exact_mod_cast prod_range_add_one_eq_factorial n
  rw [hp]

private theorem H_outside (n j : ℕ) (hj : n < j) : H n j = 0 := by
  unfold H
  have he : (Icc 1 n).powersetCard j = ∅ := powersetCard_eq_empty.mpr (by simpa)
  rw [he, sum_empty]

private theorem oddProduct_padically (m k : ℕ) :
    (((oddProduct 1 m).coeff k : ℚ) : ℚ_[2]) = (oddReciprocalProduct m).coeff k := by
  let f : ℚ →+* ℚ_[2] := Rat.castHom _
  have hmap : (oddProduct 1 m).map f = oddReciprocalProduct m := by
    rw [oddProduct, oddReciprocalProduct, Polynomial.map_prod]
    refine prod_congr rfl fun i _ => ?_
    simp [linear, odd, oddAsPadic, f, Polynomial.map_add, Polynomial.map_mul]
  rw [← hmap, coeff_map]
  rfl

private def oddOrder (m k : ℕ) : ℤ :=
  if m%2=0 ∧ k%2=1 then
    (2:ℤ)+2*(padicValNat 2 (m/2) : ℤ)+padicValNat 2 ((m/2-1).choose (k/2))
  else padicValNat 2 ((m/2).choose (k/2))

private theorem oddProduct_outside (m k : ℕ) (hk : m < k) : (oddProduct 1 m).coeff k = 0 := by
  have hz : (oddReciprocalProduct m).coeff k = 0 := by
    rw [oddReciprocalProduct, ← Fin.prod_univ_eq_prod_range, elementary_eq_linearCoeff,
      elementary_powerset]
    have hempty : (univ : Finset (Fin m)).powersetCard k = ∅ := powersetCard_eq_empty.mpr (by simpa)
    rw [hempty, sum_empty]
  exact_mod_cast (oddProduct_padically m k).trans hz

private def evenCount (n : ℕ) := n/2
private def oddCount (n : ℕ) := n-n/2

private def eligible (n k : ℕ) : Finset ℕ :=
  Icc (k-oddCount n) (min k (evenCount n))

private noncomputable def mixedTerm (n k j : ℕ) : ℚ :=
  (1/2:ℚ)^j * H (evenCount n) j * (oddProduct 1 (oddCount n)).coeff (k-j)

private def mixedOrder (n k j : ℕ) : ℤ :=
  padicValRat 2 (H (evenCount n) j) - (j : ℤ) + oddOrder (oddCount n) (k-j)

private theorem mixedTerm_order (n k j : ℕ) (hj : j ∈ eligible n k) :
    mixedTerm n k j ≠ 0 ∧ padicValRat 2 (mixedTerm n k j) = mixedOrder n k j := by
  have hj' := mem_Icc.mp hj
  have hj₁ : j ≤ evenCount n := by omega
  have hj₂ : k-j ≤ oddCount n := by omega
  have hH := (H_pos _ _ hj₁).ne'
  have ho := odd_reciprocal_coefficient_order (oddCount n) (k-j) hj₂
  have hb : (oddProduct 1 (oddCount n)).coeff (k-j) ≠ 0 := by
    intro h
    exact ho.1 (by rw [← oddProduct_padically, h, Rat.cast_zero])
  have hbo : padicValRat 2 ((oddProduct 1 (oddCount n)).coeff (k-j)) =
      oddOrder (oddCount n) (k-j) := by
    simpa only [← oddProduct_padically, Padic.valuation_ratCast, oddOrder] using ho.2
  have htwo : padicValRat 2 (1/2:ℚ) = -1 := by
    rw [one_div, padicValRat.inv, show padicValRat 2 (2:ℚ) = 1 from padicValRat.self (by decide)]
  have hp : (1/2:ℚ)^j ≠ 0 := by positivity
  refine ⟨mul_ne_zero (mul_ne_zero hp hH) hb, ?_⟩
  rw [mixedTerm, padicValRat.mul (mul_ne_zero hp hH) hb, padicValRat.mul hp hH,
    padicValRat.pow, htwo, hbo, mixedOrder]
  ring

private theorem H_eq_mixed_sum (n k : ℕ) : H n k = ∑ j ∈ eligible n k, mixedTerm n k j := by
  have he : reciprocalProduct 1 n =
      reciprocalProduct (1/2) (evenCount n) * oddProduct 1 (oddCount n) := by
    unfold evenCount oddCount
    have htwo : (2:ℚ)*(1/2)=1 := by norm_num
    rcases (by omega : n%2=0 ∨ n%2=1) with hm | hm
    · have hn : 2*(n/2)=n := by omega
      have hm' : n-n/2=n/2 := by omega
      rw [hm']
      simpa only [htwo, hn] using reciprocalProduct_double (1/2) (n/2)
    · have hn : 2*(n/2)+1=n := by omega
      have hm' : n-n/2=n/2+1 := by omega
      rw [hm']
      simpa only [htwo, hn] using reciprocalProduct_double_add_one (1/2) (n/2)
  have hc : (reciprocalProduct 1 n).coeff k =
      (reciprocalProduct (1/2) (evenCount n) * oddProduct 1 (oddCount n)).coeff k :=
    congrArg (fun P : ℚ[X] => P.coeff k) he
  rw [reciprocalProduct_coeff, one_pow, one_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
      (fun x => (reciprocalProduct (1/2) (evenCount n)).coeff x.1 *
        (oddProduct 1 (oddCount n)).coeff x.2) k] at hc
  have hs : eligible n k ⊆ range (k+1) := by
    intro j hj
    have := mem_Icc.mp hj
    exact mem_range.mpr (by omega)
  have ht (j : ℕ) : (reciprocalProduct (1/2) (evenCount n)).coeff j *
      (oddProduct 1 (oddCount n)).coeff (k-j) = mixedTerm n k j := by
    rw [reciprocalProduct_coeff]
    rfl
  simp_rw [ht] at hc
  refine hc.trans (sum_subset hs ?_).symm
  intro j hj hnot
  have hj' : j ≤ k := by simpa using hj
  simp only [eligible, mem_Icc, not_and_or, not_le] at hnot
  rcases hnot with h | h
  · rw [mixedTerm, oddProduct_outside _ _ (by omega : oddCount n < k-j), mul_zero]
  · have heven : evenCount n < j := (min_lt_iff.mp h).resolve_left (not_lt.mpr hj')
    rw [mixedTerm, H_outside _ _ heven, mul_zero, zero_mul]

private theorem H_order_of_odd_minimum (n k : ℕ) (v : ℤ)
    (hmin : ∀ j ∈ eligible n k, v ≤ mixedOrder n k j)
    (hodd : Odd ((eligible n k).filter fun j => mixedOrder n k j = v).card) :
    padicValRat 2 (H n k) = v := by
  let f (j : ℕ) : ℚ_[2] := mixedTerm n k j
  have hval (j : ℕ) (hj : j ∈ eligible n k) : (f j).valuation = mixedOrder n k j := by
    rw [show f j=(mixedTerm n k j:ℚ_[2]) from rfl, Padic.valuation_ratCast, (mixedTerm_order n k j hj).2]
  have hlo (j : ℕ) (hj : j ∈ eligible n k) : f j ≠ 0 ∧ v ≤ (f j).valuation := by
    refine ⟨?_, by rw [hval j hj]; exact hmin j hj⟩
    change ((mixedTerm n k j : ℚ) : ℚ_[2]) ≠ 0
    exact_mod_cast (mixedTerm_order n k j hj).1
  have heq : (eligible n k).filter (fun j => (f j).valuation = v) =
      (eligible n k).filter (fun j => mixedOrder n k j = v) := by
    apply filter_congr
    intro j hj
    rw [hval j hj]
  have hsum := (equal_order_sum_odd (eligible n k) f v hlo (by rwa [heq])).2
  have hcast : ((H n k : ℚ) : ℚ_[2]) = ∑ j ∈ eligible n k, f j := by
    rw [H_eq_mixed_sum, Rat.cast_sum]
  rwa [← hcast, Padic.valuation_ratCast] at hsum

private lemma choose_order_bound (d j : ℕ) : padicValNat 2 (d.choose j) ≤ d := by
  rcases d.eq_zero_or_pos with rfl | hd
  · rcases j.eq_zero_or_pos with rfl | hj
    · simp
    · have hz : (0:ℕ).choose j=0 := Nat.choose_eq_zero_of_lt hj
      simp [hz]
  have hp := Nat.pow_factorization_choose_le (p := 2) (k := j) hd
  rw [Nat.factorization_def _ (by decide : Nat.Prime 2)] at hp
  by_contra! hb
  have hlarge := (Nat.pow_le_pow_right (by decide : 0<2) hb.le).trans hp
  exact (Nat.lt_two_pow_self (n := d)).not_ge hlarge

private lemma twice_order_bound (d : ℕ) : 2 * padicValNat 2 d ≤ d := by
  rcases d.eq_zero_or_pos with rfl | hd
  · simp
  have hpow (a : ℕ) : 2*a ≤ 2^a := by
    induction a with
    | zero => norm_num
    | succ a ih =>
      rcases a.eq_zero_or_pos with rfl | ha
      · norm_num
      · rw [pow_succ]
        omega
  exact (hpow _).trans (Nat.le_of_dvd hd pow_padicValNat_dvd)

private lemma oddOrder_bound (m k : ℕ) (hk : k ≤ m) : oddOrder m k ≤ (m:ℤ)+1 := by
  unfold oddOrder
  by_cases h : m%2=0 ∧ k%2=1
  · rw [if_pos h]
    have hm : 0 < m/2 := by omega
    have h₀ := twice_order_bound (m/2)
    have h₁ := choose_order_bound (m/2-1) (k/2)
    omega
  · rw [if_neg h]
    have h₀ := choose_order_bound (m/2) (k/2)
    omega

private lemma upper_has_negative_term (n k : ℕ) (hn : 8 ≤ n) (hk : evenCount n < k)
    (hkn : k ≤ n) : ∃ j ∈ eligible n k, mixedOrder n k j < 0 := by
  unfold evenCount at hk
  have hel : evenCount n ∈ eligible n k := by
    simp only [eligible, mem_Icc, le_min_iff, le_refl, and_true, evenCount, oddCount]
    omega
  refine ⟨evenCount n, hel, ?_⟩
  rw [mixedOrder, H_full, padicValRat.inv, padicValRat.of_nat]
  have hs : (2:ℕ)^3 ∣ (evenCount n).factorial := by
    refine (by decide : (2:ℕ)^3 ∣ (4:ℕ).factorial).trans (Nat.factorial_dvd_factorial ?_)
    unfold evenCount
    omega
  have hv := (Nat.pow_dvd_iff_le_padicValNat (by decide : (2:ℕ)≠1) (Nat.factorial_ne_zero _)).mp hs
  have ho := oddOrder_bound (oddCount n) (k-evenCount n) (by unfold oddCount evenCount; omega)
  unfold evenCount oddCount at *
  omega

/-- The lower-half cases which survive the test by an odd number of minimum terms. -/
def H1 : Prop :=
  {p : ℕ × ℕ | 8 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.2 ≤ evenCount p.1 ∧
    0 ≤ padicValRat 2 (H p.1 p.2) ∧
    ¬ ∃ v : ℤ, v < 0 ∧ (∀ j ∈ eligible p.1 p.2, v ≤ mixedOrder p.1 p.2 j) ∧
      Odd ((eligible p.1 p.2).filter fun j => mixedOrder p.1 p.2 j = v).card}.Finite

/-- The upper-half cases where an even number of terms tie at a negative minimum. -/
def H2 : Prop :=
  {p : ℕ × ℕ | 8 ≤ p.1 ∧ evenCount p.1 < p.2 ∧ p.2 ≤ p.1 ∧
    0 ≤ padicValRat 2 (H p.1 p.2) ∧
    ∃ v : ℤ, v < 0 ∧ (∀ j ∈ eligible p.1 p.2, v ≤ mixedOrder p.1 p.2 j) ∧
      ((eligible p.1 p.2).filter fun j => mixedOrder p.1 p.2 j = v).Nonempty ∧
      Even ((eligible p.1 p.2).filter fun j => mixedOrder p.1 p.2 j = v).card}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_mo_263236.main := by
  intro h1 h2
  have hsmall : ((Set.Iio 8 : Set ℕ) ×ˢ (Set.Iio 8 : Set ℕ)).Finite :=
    (Set.finite_Iio _).prod (Set.finite_Iio _)
  apply (hsmall.union (h1.union h2)).subset
  rintro ⟨n,k⟩ ⟨hk,hkn,hv⟩
  by_cases hn : 8 ≤ n
  · right
    have hexclude (v : ℤ) (hv' : v < 0) (hmin : ∀ j ∈ eligible n k, v ≤ mixedOrder n k j) :
        ¬ Odd ((eligible n k).filter fun j => mixedOrder n k j = v).card := by
      intro hodd
      have horder := H_order_of_odd_minimum n k v hmin hodd
      exact (not_lt_of_ge (show 0 ≤ padicValRat 2 (H n k) from hv)) (horder.trans_lt hv')
    by_cases hhalf : k ≤ evenCount n
    · exact Or.inl ⟨hn,hk,hhalf,hv,fun ⟨v,hneg,hmin,hodd⟩ => hexclude v hneg hmin hodd⟩
    · right
      have hh : evenCount n < k := Nat.lt_of_not_ge hhalf
      obtain ⟨j,hj,hneg⟩ := upper_has_negative_term n k hn hh hkn
      have himg : ((eligible n k).image fun i => mixedOrder n k i).Nonempty :=
        ⟨_, mem_image_of_mem _ hj⟩
      let v := ((eligible n k).image fun i => mixedOrder n k i).min' himg
      have hmin : ∀ i ∈ eligible n k, v ≤ mixedOrder n k i :=
        fun i hi => min'_le _ _ (mem_image_of_mem _ hi)
      have hnv : v < 0 := (hmin j hj).trans_lt hneg
      obtain ⟨i,hi,hi'⟩ := mem_image.mp (min'_mem _ himg)
      exact ⟨hn,hh,hkn,hv,v,hnv,hmin,⟨i,mem_filter.mpr ⟨hi,hi'⟩⟩,
        Nat.not_odd_iff_even.mp (hexclude v hnv hmin)⟩
  · left
    exact ⟨by simpa using hn, by simpa using (by omega : k < 8)⟩

end OMA.R_mo_263236_R4
