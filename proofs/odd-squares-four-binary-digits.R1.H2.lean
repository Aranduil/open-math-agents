import OMAReductions.R_odd_squares_four_binary_digits_R1
-- Credit: @Qwert-ly
import Mathlib

noncomputable section
namespace Four
open PowerSeries Finset

lemma step (x : ℚ) (j : ℕ) :
    (j+1 : ℚ) * Ring.choose x (j+1) = (x-j) * Ring.choose x j := by
  have e := Ring.choose_smul_choose x (show j ≤ j+1 by omega)
  rw [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    Nat.add_sub_cancel_left, Ring.choose_one_right, mul_comm (Ring.choose x j)] at e
  exact e

lemma exch (x : ℚ) (j k : ℕ) :
    Ring.choose x j * Ring.choose (x-j) k = Ring.choose x k * Ring.choose (x-k) j := by
  have e := Ring.choose_smul_choose x (Nat.le_add_right j k)
  have f := Ring.choose_smul_choose x (Nat.le_add_left k j)
  rw [Nat.add_sub_cancel_left, Nat.choose_symm_add] at e
  rw [Nat.add_sub_cancel] at f
  exact e.symm.trans f

-- Scaled half-integral binomial coefficients, with the central binomial base case.
def B : ℕ → ℕ → ℤ
  | 0, j => (-1)^j * Nat.centralBinom j
  | _+1, 0 => 1
  | k+1, j+1 => 4 * B k j + B k (j+1)

lemma Bval (k j : ℕ) : (B k j : ℚ) = 4^j * Ring.choose (k-1/2 : ℚ) j := by
  induction k generalizing j with
  | zero =>
    induction j with
    | zero => simp [B]
    | succ j ih =>
      have c : ((j:ℚ)+1) * Nat.centralBinom (j+1) =
          2 * (2*j+1) * Nat.centralBinom j := by exact_mod_cast Nat.succ_mul_centralBinom_succ j
      simp only [B, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
        Nat.cast_zero] at ih ⊢
      apply mul_left_cancel₀ (show (j:ℚ)+1 ≠ 0 by positivity)
      rw [pow_succ, pow_succ]
      linear_combination -(-1:ℚ)^j * c - (2 * (2*j+1)) * ih -
        4^j * 4 * step (0-1/2) j
  | succ k ih =>
    cases j with
    | zero => simp [B]
    | succ j =>
      rw [B, Int.cast_add, Int.cast_mul, Int.cast_ofNat, ih, ih, Nat.cast_succ,
        show (k:ℚ)+1-1/2 = k-1/2+1 by ring, Ring.choose_succ_succ, pow_succ]
      ring

def W (u s k : ℕ) : PowerSeries ℤ :=
  mk fun j => if j ≤ u then (Nat.choose (u+s-j) s : ℤ) * B k j else 0

def F : PowerSeries ℤ := mk (B 1)

-- Vandermonde expansion of the numerator before truncation.
def A (x y : ℚ) (s : ℕ) : PowerSeries ℚ :=
  ∑ i ∈ antidiagonal s, C (Ring.choose x i.1 * Ring.choose y i.2) *
    PowerSeries.binomialSeries ℚ (y - i.2)

lemma Ac (x y : ℚ) (s j : ℕ) :
    coeff j (A x y s) = Ring.choose (x+y-j) s * Ring.choose y j := by
  rw [A, map_sum, sub_eq_add_neg (x+y), add_assoc, Ring.add_choose_eq s (Commute.all _ _),
    sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [coeff_C_mul, binomialSeries_coeff, smul_eq_mul, mul_one, mul_assoc,
    exch y i.2 j, ← sub_eq_add_neg]
  ring

def D (x y : ℚ) (s : ℕ) : PowerSeries ℚ :=
  ∑ i ∈ antidiagonal s, C (Ring.choose x i.1 * Ring.choose y i.2) *
    PowerSeries.binomialSeries ℚ (i.1 : ℚ)

lemma AD (x : ℚ) (s : ℕ) :
    A x (s+1/2) s = PowerSeries.binomialSeries ℚ (1/2 : ℚ) * D x (s+1/2) s := by
  rw [A, D, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_antidiagonal.mp hi
  rw [show (s:ℚ)+1/2-i.2 = 1/2+i.1 by rw [← h, Nat.cast_add]; ring,
    binomialSeries_add, mul_left_comm]

lemma Dc (x y : ℚ) (s j : ℕ) (hj : j ≤ s) :
    coeff j (D x y s) = Ring.choose (x+y-j) (s-j) * Ring.choose x j := by
  rw [D, map_sum, show x+y-j = (x-j)+y by ring,
    Ring.add_choose_eq _ (Commute.all _ _), sum_mul]
  simp only [coeff_C_mul, binomialSeries_coeff, smul_eq_mul, mul_one, Ring.choose_natCast]
  symm
  let f := fun i : ℕ × ℕ => (i.1+j,i.2)
  have inj : Function.Injective f := by
    intro a b h
    simpa [f,Prod.ext_iff] using h
  have sub : (antidiagonal (s-j)).image f ⊆ antidiagonal s := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    have := mem_antidiagonal.mp hk
    apply HasAntidiagonal.mem_antidiagonal.mpr
    dsimp [f]
    omega
  rw [← sum_subset sub, sum_image inj.injOn]
  · refine sum_congr rfl fun i _ => ?_
    have h := Ring.choose_smul_choose x (Nat.le_add_left j i.1)
    rw [nsmul_eq_mul, Nat.add_sub_cancel] at h
    dsimp [f]
    linear_combination -Ring.choose y i.2 * h
  · intro i hi hn
    have lt : i.1 < j := by
      by_contra! e
      apply hn
      exact mem_image.mpr ⟨(i.1-j,i.2), HasAntidiagonal.mem_antidiagonal.mpr (by
        have := mem_antidiagonal.mp hi
        dsimp
        omega), by simp [f,Nat.sub_add_cancel e]⟩
    simp [Nat.choose_eq_zero_of_lt lt]

abbrev p (u s : ℕ) := W u s (s+1)
abbrev q (u s : ℕ) := W s u u

lemma Fmap : PowerSeries.map (Int.castRingHom ℚ) F =
    rescale 4 (PowerSeries.binomialSeries ℚ (1/2 : ℚ)) := by
  ext j
  simp [F, coeff_map, coeff_rescale, Bval, show (1:ℚ)-2⁻¹ = 2⁻¹ by norm_num, mul_comm]

lemma qmap (u s : ℕ) : PowerSeries.map (Int.castRingHom ℚ) (q u s) =
    rescale 4 (D (u-1/2) (s+1/2) s) := by
  ext j
  rw [coeff_map, coeff_rescale, q, W, coeff_mk]
  by_cases h : j ≤ s
  · rw [if_pos h, Dc _ _ _ _ h,
      show (u:ℚ)-1/2+(s+1/2)-j = ↑(s+u-j : ℕ) by
        rw [Nat.cast_sub (by omega), Nat.cast_add]; ring, Ring.choose_natCast,
      show s+u-j = u+(s-j) by omega, Nat.choose_symm_add]
    simp only [map_mul, Int.coe_castRingHom, Int.cast_natCast, Bval]
    ring
  · have z : coeff j (D (u-1/2) (s+1/2) s) = 0 := by
      rw [D, map_sum]
      refine sum_eq_zero fun i hi => ?_
      have := mem_antidiagonal.mp hi
      rw [coeff_C_mul, binomialSeries_coeff, Ring.choose_natCast,
        Nat.choose_eq_zero_of_lt (show i.1 < j by omega)]
      simp
    rw [z, if_neg h, map_zero, mul_zero]

lemma pade (u s : ℕ) : X^(u+s+1) ∣ p u s - F * q u s := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  apply (Int.cast_injective (α := ℚ))
  change Int.castRingHom ℚ _ = _
  rw [← coeff_map, map_sub, map_mul, Fmap, qmap, ← map_mul, ← AD,
    map_sub, coeff_map, coeff_rescale, Ac, p, W, coeff_mk,
    show (u:ℚ)-1/2+(s+1/2)-j = ↑(u+s-j : ℕ) by
      rw [Nat.cast_sub (by omega), Nat.cast_add]; ring, Ring.choose_natCast]
  by_cases h : j ≤ u
  · simp [h, Bval, show (s:ℚ)+1-2⁻¹ = s+2⁻¹ by ring]
    ring
  · simp [h,Nat.choose_eq_zero_of_lt (show u+s-j < s by omega)]

lemma Fs : F^2 = 1+4*X := by
  have e : PowerSeries.map (Int.castRingHom ℚ) (F^2) =
      PowerSeries.map (Int.castRingHom ℚ) (1+4*X) := by
    rw [map_pow, Fmap, sq, ← map_mul, ← binomialSeries_add,
      show (1/2:ℚ)+1/2 = ↑(1:ℕ) by norm_num, binomialSeries_nat]
    simp [rescale_X]
    rw [map_ofNat, map_ofNat]
  ext j
  have h := congrArg (coeff j) e
  rw [coeff_map, coeff_map] at h
  exact Int.cast_injective (α := ℚ) h


def pol (u s k : ℕ) := trunc (u+1) (W u s k)

lemma coePol (u s k : ℕ) : (pol u s k : PowerSeries ℤ) = W u s k := by
  ext j
  rw [pol, Polynomial.coeff_coe, coeff_trunc, W, coeff_mk]
  split_ifs <;> first | rfl | omega

lemma Bne (k j : ℕ) : B k j ≠ 0 := by
  have ne : Ring.choose ((k:ℚ)-1/2) j ≠ 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      intro h
      have e := step ((k:ℚ)-1/2) j
      rw [h, mul_zero, eq_comm] at e
      have t := (mul_eq_zero.mp e).resolve_right ih
      have w : (2:ℚ)*k = 2*j+1 := by linarith
      norm_cast at w
      omega
  intro h
  have := Bval k j
  rw [h, Int.cast_zero] at this
  exact mul_ne_zero (by norm_num) ne this.symm

lemma polDeg (u s k : ℕ) : (pol u s k).natDegree = u := by
  apply le_antisymm (Nat.le_of_lt_succ (natDegree_trunc_lt _ _))
  apply Polynomial.le_natDegree_of_ne_zero
  simp [coeff_trunc, W, Bne]

abbrev P (u s : ℕ) := pol u s (s+1)
abbrev Q (u s : ℕ) := pol s u u

lemma liftDvd {a : Polynomial ℤ} {l : ℕ} (h : X^l ∣ (a : PowerSeries ℤ)) :
    Polynomial.X^l ∣ a := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro j hj
  simpa only [Polynomial.coeff_coe] using X_pow_dvd_iff.mp h j hj

-- Adjacent approximants have determinant of degree exactly the order of contact.
lemma det (r s : ℕ) (y : ℤ) (hy : y ≠ 0) :
    (P (r+1) s * Q r s - P r s * Q (r+1) s).eval y ≠ 0 := by
  let d := P (r+1) s * Q r s - P r s * Q (r+1) s
  let l := r+1+s
  have deg : d.natDegree = l := by
    have degm (i j : ℕ) : (P i s * Q j s).natDegree = i+s := by
      have pn : P i s ≠ 0 := by
        intro h
        have e := congrArg (fun v : Polynomial ℤ => v.coeff i) h
        simp [P,pol,coeff_trunc,W,Bne] at e
      have qn : Q j s ≠ 0 := by
        intro h
        have e := congrArg (fun v : Polynomial ℤ => v.coeff s) h
        simp [Q,pol,coeff_trunc,W,Bne] at e
      rw [Polynomial.natDegree_mul pn qn, P,Q,polDeg,polDeg]
    unfold d
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [degm,degm]; omega), degm]
  have hd : d ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at deg
    unfold l at deg
    omega
  have dvd : Polynomial.X^l ∣ d := by
    apply liftDvd
    have a : X^l ∣ p (r+1) s - F * q (r+1) s :=
      dvd_trans (pow_dvd_pow _ (by unfold l; omega)) (pade (r+1) s)
    have b : X^l ∣ p r s - F * q r s := by
      rw [show l = r+s+1 by unfold l; omega]
      exact pade r s
    simp only [d, Polynomial.coe_sub, Polynomial.coe_mul, P, Q, coePol]
    convert dvd_sub (dvd_mul_of_dvd_left a (q r s)) (dvd_mul_of_dvd_left b (q (r+1) s)) using 1
    unfold p q
    ring
  obtain ⟨v,hv⟩ := dvd
  have vn : v ≠ 0 := by intro h; simp [h] at hv; exact hd hv
  have vd : v.natDegree = 0 := by
    rw [hv, Polynomial.natDegree_mul (by simp) vn, Polynomial.natDegree_X_pow] at deg
    omega
  have ve := Polynomial.eq_C_of_natDegree_eq_zero vd
  change d.eval y ≠ 0
  rw [hv, ve, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  apply mul_ne_zero (pow_ne_zero _ hy)
  intro h
  apply vn
  rw [ve,h,map_zero]


lemma signAux (x y : ℤ) (l : ℕ) (h : (2:ℤ)^(l+1) ∣ x^2-y^2)
    (e : (x+y)%4 = 2) : (2:ℤ)^l ∣ x-y := by
  let v := (x+y)/2
  have hv : x+y = 2*v := by unfold v; omega
  have ho : Odd v := by rw [Int.odd_iff]; unfold v; omega
  rw [sq_sub_sq, hv, pow_succ', mul_assoc] at h
  exact ((Int.isCoprime_two_left.mpr ho).pow_left).dvd_of_dvd_mul_left
    ((mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)).mp h)

lemma sign (x y : ℤ) (l : ℕ) (h : (2:ℤ)^(l+1) ∣ x^2-y^2)
    (ho : Odd x) : ∃ z : ℤ, |z| = |x| ∧ (2:ℤ)^l ∣ z-y := by
  have t := dvd_trans (dvd_pow_self (2:ℤ) (Nat.succ_ne_zero l)) h
  rw [sq_sub_sq] at t
  have d := (show Prime (2:ℤ) by norm_num).dvd_mul.mp t
  rw [Int.odd_iff] at ho
  by_cases e : (x+y)%4 = 2
  · exact ⟨x,rfl,signAux x y l h e⟩
  · exact ⟨-x,abs_neg _,signAux (-x) y l (by simpa using h) (by omega)⟩

def T (l : ℕ) := trunc l F

lemma tailDvd (l : ℕ) : X^l ∣ (T l : PowerSeries ℤ) - F := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [map_sub, T, Polynomial.coeff_coe, coeff_trunc, if_pos hj, sub_self]

lemma evalDvd (l : ℕ) (a : Polynomial ℤ) (y : ℤ)
    (h : X^l ∣ (a : PowerSeries ℤ)) : y^l ∣ a.eval y := by
  simpa using map_dvd (Polynomial.evalRingHom y) (liftDvd h)

lemma approx (u s l : ℕ) (y z : ℤ) (hl : l ≤ u+s+1)
    (d : ℤ) (hd : d ∣ y^l) (hz : d ∣ z-(T l).eval y) :
    d ∣ (P u s).eval y - z*(Q u s).eval y := by
  have e : X^l ∣ ((P u s - T l * Q u s : Polynomial ℤ) : PowerSeries ℤ) := by
    simp only [Polynomial.coe_sub,Polynomial.coe_mul,P,Q,coePol]
    have a := dvd_trans (pow_dvd_pow X hl) (pade u s)
    convert dvd_sub a (dvd_mul_of_dvd_left (tailDvd l) (q u s)) using 1
    unfold p q
    ring
  have v := dvd_trans hd (evalDvd _ _ y e)
  rw [Polynomial.eval_sub, Polynomial.eval_mul] at v
  rw [show (P u s).eval y - z*(Q u s).eval y =
      ((P u s).eval y - (T l).eval y * (Q u s).eval y) -
      (z - (T l).eval y)*(Q u s).eval y by ring]
  exact dvd_sub v (dvd_mul_of_dvd_left hz _)

lemma rootApprox (l : ℕ) (y : ℤ) : y^l ∣ (T l).eval y ^ 2 - (1+4*y) := by
  have e : X^l ∣ ((T l ^ 2 - (1+4*Polynomial.X) : Polynomial ℤ) : PowerSeries ℤ) := by
    have h := dvd_mul_of_dvd_right (tailDvd l) ((T l : PowerSeries ℤ)+F)
    rw [← sq_sub_sq, Fs] at h
    simpa [show (4 : Polynomial ℤ) = 1+1+1+1 by norm_num, show (4 : PowerSeries ℤ) = 1+1+1+1 by norm_num] using h
  simpa using evalDvd _ _ y e

lemma binBound (a : ℚ) (n j : ℕ)
    (h : ∀ i : ℕ, i < j → |a-i| ≤ (n:ℚ)-i) :
    |Ring.choose a j| ≤ n.choose j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e := step (n:ℚ) j
    rw [Ring.choose_natCast, Ring.choose_natCast] at e
    apply le_of_mul_le_mul_left _ (show (0:ℚ) < j+1 by positivity)
    rw [e, ← abs_of_pos (show (0:ℚ) < j+1 by positivity), ← abs_mul, step, abs_mul]
    exact mul_le_mul (h j (by omega)) (ih fun i hi => h i (by omega))
      (abs_nonneg _) (le_trans (abs_nonneg _) (h j (by omega)))

lemma ratio (u s j : ℕ) (hu : 3*s ≤ u+1) (hj : s ≤ j) (hl : j ≤ u) :
    u.choose s ≤ 4^(u-j) * j.choose s := by
  induction hl using Nat.decreasingInduction with
  | self => simp
  | of_succ j hj' ih =>
    by_cases t : 2*j ≤ u
    · have b := Nat.choose_le_two_pow u s
      have c : 2^u ≤ 4^(u-j) := by
        rw [show 4 = 2^2 by rfl, ← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      exact b.trans (c.trans (Nat.le_mul_of_pos_right _ (Nat.choose_pos hj)))
    · refine (ih (by omega)).trans ?_
      rw [show u-j = u-(j+1)+1 by omega, pow_succ, mul_assoc]
      apply Nat.mul_le_mul_left
      apply Nat.le_of_mul_le_mul_right _ (show 0 < j+1-s by omega)
      rw [← Nat.choose_mul_succ_eq, mul_assoc, mul_left_comm]
      exact Nat.mul_le_mul_left _ (by omega)

lemma pBound (u s j : ℕ) (hu : 3*s ≤ u+1) (hl : j ≤ u) :
    |Ring.choose ((s:ℚ)+1/2) j| * u.choose s ≤ (s+1:ℚ)*4^(u-j) := by
  have sm (i : ℕ) (hi : i ≤ s) :
      |Ring.choose ((s:ℚ)+1/2) i| ≤ (↑((s+1).choose i) : ℚ) := by
    apply binBound
    intro k hk
    have h : (k:ℚ) ≤ s := by exact_mod_cast (by omega : k ≤ s)
    rw [abs_of_nonneg (by linarith), Nat.cast_add, Nat.cast_one]
    linarith
  by_cases h : s ≤ j
  · have e := Ring.choose_smul_choose ((s:ℚ)+1/2) h
    rw [nsmul_eq_mul, add_sub_cancel_left] at e
    have a := sm s le_rfl
    rw [Nat.choose_succ_self_right, Nat.cast_succ] at a
    have b : |Ring.choose (1/2:ℚ) (j-s)| ≤ ↑((j-s).choose (j-s)) := by
      suffices ∀ n : ℕ, |Ring.choose (1/2:ℚ) n| ≤ 1 by simpa using this (j-s)
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        apply le_of_mul_le_mul_left _ (show (0:ℚ) < n+1 by positivity)
        rw [← abs_of_pos (show (0:ℚ) < n+1 by positivity), ← abs_mul, step, abs_mul]
        exact mul_le_mul (by rw [abs_of_pos (show (0:ℚ) < n+1 by positivity)]; apply abs_le.mpr; constructor <;> linarith)
          ih (abs_nonneg _) (abs_nonneg _)
    have w : (u.choose s : ℚ) ≤ 4^(u-j) * j.choose s := by exact_mod_cast ratio u s j hu h hl
    apply (mul_le_mul_of_nonneg_left w (abs_nonneg _)).trans
    rw [mul_comm _ (4^_ * _), mul_assoc, ← abs_of_nonneg (Nat.cast_nonneg (α := ℚ) (j.choose s)),
      ← abs_mul, e, abs_mul, mul_comm ((4:ℚ) ^ (u-j))]
    simp only [Nat.choose_self,Nat.cast_one] at b
    gcongr
    exact (mul_le_mul a b (abs_nonneg _) (by positivity)).trans (by simp)
  · have a := (sm j (by omega)).trans (by exact_mod_cast Nat.choose_le_two_pow (s+1) j :
        (↑((s+1).choose j) : ℚ) ≤ 2^(s+1))
    have b : (u.choose s : ℚ) ≤ 2^u := by exact_mod_cast Nat.choose_le_two_pow u s
    apply (mul_le_mul a b (by positivity) (by positivity)).trans
    rw [← pow_add, show (4:ℚ) = 2^2 by norm_num, ← pow_mul]
    exact (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show s+1+u ≤ 2*(u-j) by omega)).trans
      (le_mul_of_one_le_left (by positivity) (by simp))


lemma geom (s u : ℕ) (z : ℚ) (hz : 0 ≤ z) (ht : z < 1) :
    (∑ i ∈ range (u+1), (↑((i+s).choose s) : ℚ)*z^i) ≤ (1/(1-z))^(s+1) := by
  have he : ‖(z:ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by exact_mod_cast hz)]
    exact_mod_cast ht
  have a := hasSum_choose_mul_geometric_of_norm_lt_one s he
  have hz' : (0:ℝ) ≤ z := by exact_mod_cast hz
  have e := a.summable.sum_le_tsum (range (u+1)) (fun i _ => by positivity)
  rw [a.tsum_eq] at e
  rw [div_pow,one_pow]
  exact_mod_cast e

lemma evalBound (u s k h : ℕ) (z M c : ℚ) (hz : 0 ≤ z) (ht : z < 1)
    (hm : 0 ≤ M) (hc : 0 ≤ c)
    (bound : ∀ j ≤ u, |Ring.choose ((k:ℚ)-1/2) j| * c ≤
      M * (z * 2^(h+2))^(u-j)) :
    (↑|(pol u s k).eval (2^h)| : ℚ)*c ≤ (2^(h+2):ℚ)^u * M * (1/(1-z))^(s+1) := by
  have ev : (pol u s k).eval (2^h) =
      ∑ j ∈ range (u+1), coeff j (W u s k) * ((2:ℤ)^h)^j :=
    eval₂_trunc_eq_sum_range _ (RingHom.id ℤ) _ _
  rw [ev, Int.cast_abs, Int.cast_sum]
  apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hc).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (geom s u z hz ht) (by positivity))
  rw [sum_mul, mul_sum, ← sum_range_reflect]
  refine sum_le_sum fun i hi => ?_
  have hi' : i ≤ u := by simpa using hi
  rw [show u+1-1-i = u-i by omega]
  let j := u-i
  have hj : j ≤ u := by unfold j; omega
  have e : j+i = u := by unfold j; omega
  have b := bound j hj
  rw [show u-j = i by omega] at b
  change |(↑(coeff j (W u s k) * ((2:ℤ)^h)^j) : ℚ)| * c ≤ _
  rw [W, coeff_mk, if_pos hj, show u+s-j = i+s by omega, Int.cast_mul,
    Int.cast_mul, Int.cast_natCast,Bval, Int.cast_pow,Int.cast_pow, Int.cast_ofNat,
    abs_mul,abs_mul,abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_pos (show (0:ℚ) < 4^j by positivity),
    abs_of_pos (show (0:ℚ) < (2^h)^j by positivity)]
  calc
    _ = (↑((i+s).choose s)*(2^(h+2):ℚ)^j) * (|Ring.choose ((k:ℚ)-1/2) j| * c) := by
      rw [pow_add,mul_pow]; ring
    _ ≤ (↑((i+s).choose s)*(2^(h+2):ℚ)^j) * (M*(z*2^(h+2))^i) :=
      mul_le_mul_of_nonneg_left b (by positivity)
    _ = _ := by rw [← e, pow_add (2^(h+2):ℚ), mul_pow z]; ring


lemma lowStep (s : ℕ) (hs : 1 ≤ s) :
    5 * (3*s).choose s ≤ (3*(s+1)).choose (s+1) := by
  let a := (3*s).choose s
  let b := (3*s+1).choose s
  let c := (3*s+2).choose s
  let d := (3*s+3).choose s
  let e := (3*s+3).choose (s+1)
  have ab : a*(3*s+1) = b*(2*s+1) := by
    simpa only [show 3*s+1-s = 2*s+1 by omega] using Nat.choose_mul_succ_eq (3*s) s
  have bc : b*(3*s+2) = c*(2*s+2) := by
    simpa only [show 3*s+1+1-s = 2*s+2 by omega] using Nat.choose_mul_succ_eq (3*s+1) s
  have cd : c*(3*s+3) = d*(2*s+3) := by
    simpa only [show 3*s+2+1-s = 2*s+3 by omega] using Nat.choose_mul_succ_eq (3*s+2) s
  have de : e*(s+1) = d*(2*s+3) := by
    simpa only [show 3*s+3-s = 2*s+3 by omega] using Nat.choose_succ_right_eq (3*s+3) s
  have r : e = 3*c := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < s+1 by omega)
    rw [de, ← cd]
    ring
  have h1 : 4*a ≤ 3*b := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*s+1 by omega)
    rw [mul_assoc, mul_assoc 3, ← ab]
    nlinarith
  have h2 : 5*b ≤ 4*c := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*s+2 by omega)
    rw [mul_assoc, mul_assoc 4, ← bc]
    nlinarith
  rw [show 3*(s+1) = 3*s+3 by ring]
  change 5*a ≤ e
  omega

lemma low (s : ℕ) : 5^s ≤ 2 * (3*s).choose s := by
  induction s with
  | zero => decide
  | succ s ih =>
    by_cases h : s = 0
    · subst s; decide
    have := lowStep s (by omega)
    rw [pow_succ]
    omega

lemma high (u s : ℕ) (hs : s ≤ u) (hu : 3*u ≤ 10*s) :
    (u.choose s : ℚ) ≤ 2^(3*s) := by
  have b : (1/2:ℚ)^s * (u.choose s : ℚ) ≤ (3/2:ℚ)^u := by
    rw [show (3/2:ℚ) = 1/2+1 by norm_num, add_pow]
    simp only [one_pow,mul_one]
    exact single_le_sum (f := fun i => (1/2:ℚ)^i * u.choose i) (fun _ _ => by positivity)
      (mem_range.mpr (by omega : s < u+1))
  have e : (3/2:ℚ)^u ≤ 2^(2*s) := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
    rw [← pow_mul, ← pow_mul, mul_comm u, show 2*s*3 = 6*s by ring]
    apply (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 3/2) hu).trans
    rw [pow_mul,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < (1/2)^s by positivity)
  apply (b.trans e).trans
  rw [show 3*s = s+2*s by omega, pow_add, ← mul_assoc, ← mul_pow]
  norm_num

lemma linPow (s : ℕ) : (s+1)^4 ≤ 2^(s+7) := by
  induction s with
  | zero => decide
  | succ s ih =>
    by_cases h : s ≤ 5
    · interval_cases s <;> decide
    rw [show s+1+7 = s+7+1 by omega, pow_succ 2]
    apply le_trans _ (Nat.mul_le_mul_right 2 ih)
    have t : 7*(s+1+1) ≤ 8*(s+1) := by omega
    have w := Nat.pow_le_pow_left t 4
    rw [mul_pow,mul_pow] at w
    omega


lemma Psize (u s h d : ℕ) (hh : 5 ≤ h) (hu : 3*s ≤ u+1)
    (hl : 5^s ≤ 4*u.choose s) (hd : (h+2)*u+4 ≤ d+2*s) :
    |(P u s).eval (2^h)| ≤ (2:ℤ)^d := by
  have hb := evalBound u s (s+1) h (1/32) (s+1) (u.choose s) (by norm_num)
    (by norm_num) (by positivity) (by positivity) (by
      intro j hj
      rw [Nat.cast_succ,show (s:ℚ)+1-1/2 = s+1/2 by ring]
      apply (pBound u s j hu hj).trans
      have w : (128:ℚ) ≤ 2^(h+2) :=
        pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show 7 ≤ h+2 by omega)
      gcongr
      linarith)
  let N : ℚ := ↑|(P u s).eval ((2:ℤ)^h)|
  have hn : 0 ≤ N := by unfold N; positivity
  have hh' : N*5^s ≤ 2^((h+2)*u+2) * (s+1) * (32/31:ℚ)^(s+1) := by
    have he : (5:ℚ)^s ≤ 4*(u.choose s : ℚ) := by exact_mod_cast hl
    apply (mul_le_mul_of_nonneg_left he hn).trans
    rw [mul_left_comm, pow_add, pow_mul,show (32/31:ℚ) = 1/(1-1/32) by norm_num]
    unfold N P
    linarith
  have w : ((s:ℚ)+1)^4 ≤ 2^(s+7) := by exact_mod_cast linPow s
  have f : ((s:ℚ)+1)^16 ≤ 2^((s+7)*4) := by
    rw [show 16 = 4*4 by rfl,pow_mul,pow_mul]
    gcongr
  have g : (32/31:ℚ)^16 ≤ 2 := by norm_num
  have a : (2:ℚ)^37 ≤ 5^16 := by norm_num
  have t : N ≤ 2^d := by
    apply le_of_pow_le_pow_left₀ (by decide : (16:ℕ) ≠ 0) (by positivity)
    apply le_of_mul_le_mul_right _ (show (0:ℚ) < (2^37)^s by positivity)
    calc
      _ ≤ (N*5^s)^16 := by rw [mul_pow, pow_right_comm (5:ℚ)]; gcongr
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hh' 16
      _ ≤ ((2:ℚ)^((h+2)*u+2))^16 * 2^((s+7)*4) * 2^(s+1) := by
        rw [mul_pow,mul_pow,pow_right_comm (32/31:ℚ)]
        gcongr
      _ ≤ _ := by
        simp only [← pow_mul, ← pow_add]
        apply pow_le_pow_right₀ (by norm_num)
        omega
  unfold N at t
  exact_mod_cast t

lemma Qsize (u s h d v : ℕ) (hh : 5 ≤ h) (hu : 2*s ≤ u)
    (hv : (u.choose s : ℚ) ≤ 2^v) (hd : 64*((h+2)*s+v)+u+1 ≤ 64*d) :
    |(Q u s).eval (2^h)| ≤ (2:ℤ)^d := by
  have b := evalBound s u u h (1/128) (2^v) 1 (by norm_num) (by norm_num)
    (by positivity) (by norm_num) (by
      intro j hj
      rw [mul_one]
      have w : (128:ℚ) ≤ 2^(h+2) :=
        pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show 7 ≤ h+2 by omega)
      apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith)))
      apply le_trans _ hv
      have e : u.choose j ≤ u.choose s := by
        induction hj using Nat.decreasingInduction with
        | self => exact le_rfl
        | of_succ k hk ih => exact (Nat.choose_le_succ_of_lt_half_left (by omega)).trans ih
      apply le_trans _ (Nat.cast_le.mpr e)
      apply binBound
      intro i hi
      have p : (i:ℚ)+1 ≤ u := by exact_mod_cast (by omega : i+1 ≤ u)
      rw [abs_of_nonneg (by linarith)]
      linarith)
  rw [mul_one,← pow_mul,← pow_add,show (1/(1-1/128):ℚ) = 128/127 by norm_num] at b
  have g : (128/127:ℚ)^64 ≤ 2 := by norm_num
  have t : (2:ℚ)^((h+2)*s+v)*(128/127)^(u+1) ≤ 2^d := by
    apply le_of_pow_le_pow_left₀ (by decide : (64:ℕ) ≠ 0) (by positivity)
    rw [mul_pow,pow_right_comm (128/127:ℚ)]
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) g (u+1))
      (by positivity)).trans
    rw [← pow_mul,← pow_add,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  exact_mod_cast b.trans t


structure Params (h b m r s v : ℕ) : Prop where
  pos : 1 ≤ r
  wide : 3*s ≤ r
  small : (r.choose s : ℚ) ≤ 2^v
  lower : 5^s ≤ 4*(r-1).choose s
  sizeP : (h+2)*r+7 ≤ min b (h*(r+s)) + 2*s
  sizeQ : 64*((h+2)*s+v+m+3)+r+1 ≤ 64*min b (h*(r+s))

lemma params (h b m : ℕ) (hh : 5 ≤ h) (hm : 490 ≤ m)
    (ht : 2*h ≤ m+1) (hb : 5*m+6 < 3*b) (hk : 2*m ≤ b+h) :
    ∃ r s v, Params h b m r s v := by
  by_cases t : m ≤ 14*h
  · let r := (m+9)/h+1
    have r1 : m+9 < h*r := by
      rw [show h*r = ((m+9)/h+1)*h by unfold r; ring]
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < h)).mp (by omega)
    have r2 : h*r ≤ m+9+h := by
      unfold r
      rw [mul_add,mul_one,mul_comm h]
      exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
    have r3 : 3 ≤ r := by
      by_contra! e
      have := Nat.mul_le_mul_left h (show r ≤ 2 by omega)
      omega
    have r4 : r ≤ 15 := by
      by_contra! e
      have := Nat.mul_le_mul_left h (show 16 ≤ r by omega)
      omega
    have w : 2*r+5 ≤ h := by
      omega
    refine ⟨r,1,4,by
      constructor
      · omega
      · omega
      · rw [Nat.choose_one_right]; norm_cast; omega
      · rw [Nat.choose_one_right]; omega
      · rw [add_mul,mul_add h r,mul_one]
        omega
      · rw [mul_add h r, mul_one, mul_one]
        omega⟩
  let s := 3*b/(13*h)
  let r := 10*s/3
  have s1 : 13*h*s ≤ 3*b := by
    rw [mul_comm]
    exact Nat.div_mul_le_self _ _
  have s2 : 3*b < 13*h*(s+1) := by
    rw [mul_comm (13*h)]
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 13*h)).mp (by unfold s; omega)
  have hs : 6 ≤ s := by
    by_contra! e
    have := Nat.mul_le_mul_left (13*h) (show s+1 ≤ 6 by omega)
    omega
  have eq : 31*s+20*h+19 ≤ 7*(h*s) := by
    by_cases h1 : 10 ≤ h
    · nlinarith
    by_cases h2 : 6 ≤ h
    · have : 16 ≤ s := by
        by_contra! e
        have := Nat.mul_le_mul_left (13*h) (show s+1 ≤ 16 by omega)
        omega
      nlinarith
    · have : h = 5 := by omega
      subst h
      omega
  have rp : 3*r ≤ 10*s ∧ 10*s ≤ 3*r+2 ∧ 3*s+1 ≤ r := by unfold r; omega
  have a := Nat.mul_le_mul_left h rp.1
  have c := Nat.mul_le_mul_left h rp.2.1
  have q1 : h*(r+s) ≤ b := by nlinarith
  have p1 : 2*r+7 ≤ h*s+2*s := by
    by_cases e : 6 ≤ h
    · nlinarith
    · have : h = 5 := by omega
      subst h
      omega
  refine ⟨r,s,3*s,by
    constructor
    · omega
    · omega
    · exact high r s (by omega) rp.1
    · have := Nat.choose_le_choose s (show 3*s ≤ r-1 by omega)
      have := low s
      omega
    · rw [min_eq_right q1]
      nlinarith
    · rw [min_eq_right q1]
      nlinarith⟩


lemma vanish (h b m r s v u : ℕ) (hh : 5 ≤ h) (hp : Params h b m r s v)
    (hu : r-1 ≤ u) (hu' : u ≤ r)
    (z : ℤ) (hz : |z| < 2^(m+1))
    (hd : (2:ℤ)^(min b (h*(r+s))-1) ∣ z - (T (r+s)).eval (2^h)) :
    (P u s).eval (2^h) = z * (Q u s).eval (2^h) := by
  obtain ⟨hr,hw,hv,hl,hp,hq⟩ := hp
  let d := min b (h*(r+s))
  change (h+2)*r+7 ≤ d+2*s at hp
  change 64*((h+2)*s+v+m+3)+r+1 ≤ 64*d at hq
  have q1 := Qsize u s h (d-m-3) v hh (by omega)
    (le_trans (Nat.cast_le.mpr (Nat.choose_le_choose s hu')) hv) (by omega)
  have p1 := Psize u s h (d-3) hh (by omega)
    (hl.trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose s hu))) (by
      have := Nat.mul_le_mul_left (h+2) hu'
      omega)
  have hdiv : (2:ℤ)^(d-1) ∣ ((2:ℤ)^h)^(r+s) := by
    rw [← pow_mul]
    exact pow_dvd_pow _ (by unfold d; omega)
  have a := approx u s (r+s) (2^h) z (by omega) _ hdiv hd
  have g : |z*(Q u s).eval (2^h)| < 2^(d-2) := by
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left q1 (abs_nonneg z)).trans_lt
    apply (mul_lt_mul_of_pos_right hz (by positivity : (0:ℤ) < 2^(d-m-3))).trans_le
    rw [← pow_add,show m+1+(d-m-3) = d-2 by omega]
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs a
  have i := abs_sub ((P u s).eval ((2:ℤ)^h)) (z * (Q u s).eval ((2:ℤ)^h))
  have j : (2:ℤ)^(d-1) = 2^(d-2)*2 := by
    rw [← pow_succ,show d-2+1 = d-1 by omega]
  have k : (2:ℤ)^(d-3) ≤ 2^(d-2) := pow_le_pow_right₀ (by decide) (by omega)
  have t : (0:ℤ) < 2^(d-1) := by positivity
  rw [← Int.ofNat_lt,Int.natCast_natAbs,Int.natCast_natAbs,abs_of_pos t]
  linarith only [i,j,g,k,p1]

lemma big (n h b m : ℕ) (hn : Odd n) (hh : 5 ≤ h) (hm : 490 ≤ m)
    (ht : 2*h ≤ m+1) (hb : 5*m+6 < 3*b) (hk : 2*m ≤ b+h) (he : b < 2*m)
    (hn' : n < 2^(m+1)) (e : n^2 = 1+2^(h+2)+2^b+2^(2*m)) : False := by
  obtain ⟨r,s,v,hp⟩ := params h b m hh hm ht hb hk
  let d := min b (h*(r+s))
  have hr := hp.pos
  have hd : 1 ≤ d := by have := hp.sizeQ; unfold d; omega
  have eq : (n:ℤ)^2 = 1+4*2^h+2^b+2^(2*m) := by
    have eq' : (n:ℤ)^2 = 1+2^(h+2)+2^b+2^(2*m) := by exact_mod_cast e
    rw [eq',pow_add]
    ring
  have dd : (2:ℤ)^(d-1+1) ∣ (n:ℤ)^2 - (T (r+s)).eval (2^h)^2 := by
    rw [Nat.sub_add_cancel hd,eq]
    have a := rootApprox (r+s) (2^h)
    rw [← pow_mul] at a
    have c := dvd_trans (pow_dvd_pow (2:ℤ) (show d ≤ h*(r+s) by unfold d; omega)) a
    have f := dvd_add (pow_dvd_pow (2:ℤ) (show d ≤ b by unfold d; omega))
      (pow_dvd_pow (2:ℤ) (show d ≤ 2*m by unfold d; omega))
    rw [show 1+4*(2:ℤ)^h+2^b+2^(2*m) - (T (r+s)).eval (2^h)^2 =
        (2^b+2^(2*m)) - ((T (r+s)).eval (2^h)^2 - (1+4*2^h)) by ring]
    exact dvd_sub f c
  obtain ⟨z,hz,hdz⟩ := sign _ _ _ dd (by exact_mod_cast hn)
  have ht' : |z| < 2^(m+1) := by rw [hz,abs_of_nonneg (by positivity)]; exact_mod_cast hn'
  have a := vanish h b m r s v r hh hp (by omega) le_rfl z ht' hdz
  have c := vanish h b m r s v (r-1) hh hp le_rfl (by omega) z ht' hdz
  apply det (r-1) s (2^h) (by positivity)
  rw [Nat.sub_add_cancel hr,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,a,c]
  ring


-- For L = 2^k the unit has coordinates (2L+1, 1) and discriminant 4L(L+1).
lemma pellStep (L C x y : ℤ) (hL : 1 ≤ L) (hc : 0 < C) (hx : 0 ≤ x) (hy : 0 < y)
    (eq : x^2 = C + 4*L*(L+1)*y^2) (h : C < 4*L*y^2) :
    ∃ a t : ℤ, |t| < y ∧ a^2 = C + 4*L*(L+1)*t^2 := by
  refine ⟨(2*L+1)*x - 4*L*(L+1)*y,(2*L+1)*y-x,?_,?_⟩
  · have a : 2*L*y < x := by
      apply lt_of_pow_lt_pow_left₀ 2 hx
      nlinarith only [eq,hc,show 0 < L*y^2 by positivity]
    have b : x < (2*L+2)*y := by
      apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
      nlinarith only [eq,h,sq_nonneg y]
    rw [abs_lt]
    constructor <;> linarith
  · linear_combination eq

lemma pell (L C n y : ℕ) (hL : 1 ≤ L) (hc : 0 < C)
    (eq : n^2 = C + 4*L*(L+1)*y^2) :
    ∃ x t : ℕ, 4*L*t^2 ≤ C ∧ x^2 = C + 4*L*(L+1)*t^2 := by
  induction y using Nat.strong_induction_on generalizing n with
  | h y ih =>
    by_cases h : 4*L*y^2 ≤ C
    · exact ⟨n,y,h,eq⟩
    have hy : 0 < y := by by_contra! e; interval_cases y; simp at h
    obtain ⟨a,t,ht,he⟩ := pellStep L C n y (by exact_mod_cast hL) (by exact_mod_cast hc)
      (by positivity) (by positivity) (by exact_mod_cast eq) (by exact_mod_cast lt_of_not_ge h)
    apply ih t.natAbs (by rw [← Int.ofNat_lt, Int.natCast_natAbs]; exact ht) a.natAbs
    have e : (↑a.natAbs : ℤ)^2 = C + 4*(L:ℤ)*(L+1)*(↑t.natAbs : ℤ)^2 := by
      simpa only [Int.natCast_natAbs,sq_abs] using he
    exact_mod_cast e

lemma notSquare (a x : ℕ) (ha : 4 ≤ a) (e : x^2 = 1+2^a) : False := by
  let y := 2^(a-2)
  have hy : 4 ≤ y := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ a-2 by omega)
  have hp : 2^a = 4*y := by
    unfold y
    rw [show 4 = 2^2 by rfl,← pow_add,Nat.add_sub_cancel' (by omega : 2 ≤ a)]
  have hx : Odd x := by
    by_contra t
    rw [Nat.odd_iff] at t
    rw [sq] at e
    have f := Nat.mul_mod x x 2
    rw [show x%2 = 0 by omega,e] at f
    omega
  have h := OMA.R_odd_squares_four_binary_digits_R1.root_bound x (a-1) hx
    (by nlinarith) (by rw [e,Nat.add_sub_cancel_left,← pow_succ',Nat.sub_add_cancel (by omega)])
  have p : 2^(a-1) = 2*y := by
    unfold y
    rw [← pow_succ',show a-2+1 = a-1 by omega]
  nlinarith


-- Scale each putative square by 2^(2*(u-m)). A single pair of consecutive
-- squares then certifies a whole interval of m for each fixed gap k.
def top (u k : ℕ) := 2^(2*u) + 2^(2*u-k)

def good (u e k : ℕ) : Prop :=
  ∃ w : ℕ, w^2 ≤ top u k ∧ top u k + 2^e < (w+1)^2

def check (u e : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | k, w :: ws =>
    decide (w^2 ≤ top u k) && decide (top u k + 2^e < (w+1)^2) && check u e (k+1) ws

lemma checked (u e k : ℕ) (ws : List ℕ) (h : check u e k ws)
    (i : ℕ) (hi : k ≤ i) (hi' : i < k + ws.length) : good u e i := by
  induction ws generalizing k with
  | nil => simp at hi'; omega
  | cons w ws ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [List.length_cons] at hi'
    rcases hi.eq_or_lt with rfl | lt
    · exact ⟨w,h.1⟩
    · exact ih (k+1) h.2 (by omega) (by omega)

lemma box (u e n a b m : ℕ) (hm : m ≤ u) (he : a+1+2*u ≤ e+2*m)
    (hb : b < 2*m) (g : good u e (2*m-b))
    (eq : n^2 = 1+2^a+2^b+2^(2*m)) : False := by
  obtain ⟨w,hw,hg⟩ := g
  let v := u-m
  have et : (n*2^v)^2 = top u (2*m-b) + (1+2^a)*2^(2*v) := by
    rw [mul_pow,eq,← pow_mul, mul_comm v 2,add_mul,add_mul,← pow_add,← pow_add,
      show b+2*v = 2*u-(2*m-b) by unfold v; omega,
      show 2*m+2*v = 2*u by unfold v; omega,top]
    ring
  have eb : (1+2^a)*2^(2*v) ≤ 2^e := by
    have ha : 1+2^a ≤ 2^(a+1) := by
      rw [pow_succ]
      have : 0 < 2^a := by positivity
      omega
    apply (Nat.mul_le_mul_right _ ha).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold v; omega)
  have h : w < n*2^v := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    have : 0 < (1+2^a)*2^(2*v) := by positivity
    omega
  have := Nat.pow_le_pow_left (show w+1 ≤ n*2^v from h) 2
  omega


lemma tiny : ∀ a : Fin 7, ∀ k : Fin 5, ∀ y : Fin 3,
    4 ≤ a.val → 1 ≤ k.val → 1 ≤ y.val → 4*2^k.val*y.val^2 ≤ 1+2^a.val →
    let w := 1+2^a.val + 4*2^k.val*(2^k.val+1)*y.val^2
    Nat.sqrt w ^ 2 ≠ w := by decide +kernel

lemma descent (n a b m k : ℕ) (ha : 4 ≤ a) (hk : 1 ≤ k) (hm : 3*k+7 ≤ m)
    (eb : b+k = 2*m)
    (e : n^2 = 1+2^a+2^b+2^(2*m)) : k+2 ≤ a ∧ 7 ≤ a := by
  have d : n^2 = 1+2^a+4*2^k*(2^k+1)*(2^(m-k-1))^2 := by
    rw [← pow_mul, show 4 = 2^2 by rfl,← pow_add,mul_right_comm _ (2^k+1),
      ← pow_add,show 2+k+(m-k-1)*2 = b by omega, mul_add,← pow_add,eb,e]
    ring
  obtain ⟨x,t,ht,he⟩ := pell (2^k) (1+2^a) n (2^(m-k-1)) (by change 0 < 2^k; positivity) (by positivity) d
  have tp : 1 ≤ t := by
    by_contra! f
    have : t = 0 := by omega
    rw [this] at he
    exact notSquare a x ha (by simpa using he)
  have kp : 8 ≤ 4*2^k := by
    have : 2 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    omega
  have kt : k+2 ≤ a := by
    by_contra! f
    have p := Nat.pow_le_pow_right (by decide : 0 < 2) f
    rw [pow_succ, pow_add 2 k, mul_comm (2^k)] at p
    have := Nat.le_mul_of_pos_right (4*2^k) (show 0 < t^2 by positivity)
    have : 2 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ a by omega)
    omega
  refine ⟨kt,?_⟩
  by_contra! f
  have : 2^a ≤ 64 := Nat.pow_le_pow_right (by decide : 0 < 2) (show a ≤ 6 by omega)
  have ty : t < 3 := by nlinarith
  have z := tiny ⟨a,f⟩ ⟨k,by omega⟩ ⟨t,ty⟩ ha hk tp ht
  dsimp only at z
  rw [← he,Nat.sqrt_eq'] at z
  exact z rfl


-- Witness lists are ordered by k starting at 1. The kernel checks both inequalities.
lemma test11 (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 1) : good 11 11 i := by
  refine checked 11 11 1 [
    2508] (by decide +kernel) i hi ?_
  exact lt_of_le_of_lt hi' (by decide +kernel)

lemma test12 (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 1) : good 12 10 i := by
  refine checked 12 10 1 [
    5016] (by decide +kernel) i hi ?_
  exact lt_of_le_of_lt hi' (by decide +kernel)

lemma test15 (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 2) : good 15 14 i := by
  refine checked 15 14 1 [
    40132,
    36635] (by decide +kernel) i hi ?_
  exact lt_of_le_of_lt hi' (by decide +kernel)

lemma test16 (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 3) : good 16 12 i := by
  refine checked 16 12 1 [
    80264,
    73271,
    69511] (by decide +kernel) i hi ?_
  exact lt_of_le_of_lt hi' (by decide +kernel)

lemma test20 (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 4) : good 20 18 i := by
  refine checked 20 18 1 [
    1284238,
    1172343,
    1112182,
    1080847] (by decide +kernel) i hi ?_
  exact lt_of_le_of_lt hi' (by decide +kernel)

lemma test25 (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 6) : good 25 22 i := by
  refine checked 25 22 1 [
    41095618,
    37514995,
    35589849,
    34587116,
    34074686,
    33815559] (by decide +kernel) i hi ?_
  exact lt_of_le_of_lt hi' (by decide +kernel)

lemma test30 (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 7) : good 30 25 i := by
  refine checked 30 25 1 [
    1315059792,
    1200479854,
    1138875187,
    1106787738,
    1090389976,
    1082097917,
    1077927967] (by decide +kernel) i hi ?_
  exact lt_of_le_of_lt hi' (by decide +kernel)

lemma test36 (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 9) : good 36 29 i := by
  refine checked 36 29 1 [
    84163826697,
    76830710679,
    72888011999,
    70834415279,
    69784958518,
    69254266721,
    68987389942,
    68853563647,
    68786552863] (by decide +kernel) i hi ?_
  exact lt_of_le_of_lt hi' (by decide +kernel)

lemma test45 (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 12) : good 45 38 i := by
  refine checked 45 38 1 [
    43091879268930,
    39337323868137,
    37318662143705,
    36267220623322,
    35729898761584,
    35458184561525,
    35321543650331,
    35253024587456,
    35218715066348,
    35201547765758,
    35192960975103,
    35188666794015] (by decide +kernel) i hi ?_
  exact lt_of_le_of_lt hi' (by decide +kernel)

lemma test54 (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 15) : good 54 43 i := by
  refine checked 54 43 1 [
    22063042185692345,
    20140709820486303,
    19107155017577317,
    18568816959140891,
    18293708165931054,
    18154590495501121,
    18084630348969900,
    18049548588777918,
    18031982113970189,
    18023192456068480,
    18018796019253208,
    18016597398536189,
    18015497987557375,
    18014948256907519,
    18014673385291807] (by decide +kernel) i hi ?_
  exact lt_of_le_of_lt hi' (by decide +kernel)

lemma test63 (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 18) : good 63 47 i := by
  refine checked 63 47 1 [
    11296277599074481128,
    10312043428088987146,
    9782863368999586659,
    9507234283080136621,
    9366378580956700130,
    9295150333696574040,
    9259330738672589062,
    9241368877454294370,
    9232374842352737269,
    9227874537507061983,
    9225623561857642502,
    9224497868050529024,
    9223934969629376432,
    9223653507536650235,
    9223512773269405695,
    9223442405330520063,
    9223407221159756031,
    9223389629024043039] (by decide +kernel) i hi ?_
  exact lt_of_le_of_lt hi' (by decide +kernel)

lemma test75 (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 22) : good 75 58 i := by
  refine checked 75 58 1 [
    46269553045809074700688,
    42238129881452491354012,
    40070608359422306956337,
    38941631623496239601223,
    38364686667598643732590,
    38072935766821167269940,
    37926218705602924799324,
    37852646922052789739749,
    37815807354276811855937,
    37797374105628925885792,
    37788154109368903692277,
    37783543267534966883199,
    37781237635601925865499,
    37780084766870119362560,
    37779508319311485729536,
    37779220092233810182064,
    37779075977870360707067,
    37779003920482480291839,
    37778967891737000820735,
    37778949877351376226303,
    37778940870155342708991,
    37778936366556520644639] (by decide +kernel) i hi ?_
  exact lt_of_le_of_lt hi' (by decide +kernel)

lemma test87 (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 26) : good 87 64 i := by
  refine checked 87 64 1 [
    189520089275633969974021258,
    173007379994429404586036832,
    164129211840193769293159975,
    159504923129840597406611596,
    157141756590484044728690863,
    155946744900899501137674937,
    155345791818149579978032712,
    155044441792728226774013028,
    154893546923117821361921619,
    154818044336656080428206142,
    154780279231975029523568656,
    154761393223823224353586528,
    154751949355425488345087989,
    154747227205100008909049343,
    154744866075899845548179567,
    154743685497789686505734147,
    154743095205356997456146432,
    154742800058296239275375360,
    154742652484554755361734576,
    154742578697631237022941179,
    154742541804156283736031231,
    154742523357415508560445439,
    154742514134044296339275775,
    154742509522358484070303743,
    154742507216515526396215551,
    154742506063594034674270239] (by decide +kernel) i hi ?_
  exact lt_of_le_of_lt hi' (by decide +kernel)

lemma test102 (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 31) : good 102 76 i := by
  refine checked 102 76 1 [
    6210194285383973928108728585350,
    5669105827657462729475254917143,
    5378186013579469432198266069835,
    5226657321118616695819848799426,
    5149221079956981177669742226775,
    5110062936912674853279332351919,
    5090370906297125436720175927967,
    5080496268664118534930858911890,
    5075551745576724770387447634234,
    5073077676823546443471458871724,
    5071840189873357767428297735977,
    5071221333158239415618323353727,
    5070911876478582402091843239968,
    5070757141056717091931728898816,
    5070679771575086138922748084140,
    5070641086391572447419896545278,
    5070621743689138092643006287359,
    5070612072310251168575499796591,
    5070607236613890223693318586371,
    5070604818763980374767736553472,
    5070603609838593105462271399936,
    5070603005375791384508676177280,
    5070602703144363502445388627928,
    5070602552028642806015713083389,
    5070602476470780768951191207935,
    5070602438691849328206487224319,
    5070602419802383502281021718527,
    5070602410357650562930010243071,
    5070602405635284086657434781695,
    5070602403274100846871879614719,
    5070602402093509226566785171487] (by decide +kernel) i hi ?_
  exact lt_of_le_of_lt hi' (by decide +kernel)

lemma test117 (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 36) : good 117 83 i := by
  refine checked 117 83 1 [
    203495646343462057676266818284767916,
    185765259760679738719445153124949433,
    176232399292972054354272782576385539,
    171267107098414831888624805459611915,
    168729676348030359229882113286971344,
    167446542316754529592257162507686475,
    166801273857544206310446724807640534,
    166477701731585836152614384824836810,
    166315679599058117276055884078582319,
    166234609314153969859672764308673345,
    166194059341770187323090460212513578,
    166173780644929189170981219654931653,
    166163640368450188151745519287304084,
    166158569998146505668418892556411135,
    166156034754972422600220609221099585,
    166154767118879045957055169995692032,
    166154133297205677019726030024211808,
    166153816385462310291881977334726645,
    166153657929363954849982663438221311,
    166153578701258108920389191384174079,
    166153539087191018879787709233102959,
    166153519280153932087580300977111043,
    166153509376634503248130494559944704,
    166153504424874567467522886316507136,
    166153501948994544236992633501641728,
    166153500711054518786670173366517440,
    166153500092084502602744519672725484,
    166153499782599493646090575644983294,
    166153499627856988951590822926614527,
    166153499550485736550297751215144959,
    166153499511800110336140416499318783,
    166153499492457297225684049423630335,
    166153499482785890669611440955998207,
    166153499477950187391364030489692159,
    166153499475532335752187548698411263,
    166153499474323409932586113663238175] (by decide +kernel) i hi ?_
  exact lt_of_le_of_lt hi' (by decide +kernel)

lemma test135 (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 42) : good 135 97 i := by
  refine checked 135 97 1 [
    53345162715060517647487288812442200717805,
    48697248254703629426870230220786744171016,
    46198266080256866216646484315704010930006,
    44896644523206857690611661002404506021989,
    44231472276578070489958216705499816249976,
    43895106389083299405432661608414963394749,
    43725953134112068419045746227974120225581,
    43641130642724837432390945295522020748867,
    43598657512815491095214393675895883672630,
    43577405424049578274894057126932865489114,
    43566775492089003985624225601949159604483,
    43561459553384317366037700845222403397328,
    43558801340747006122851177408051041995563,
    43557472173594117581942002170307840725765,
    43556807574807490750112231383655929871955,
    43556475271611428623366270483350692171774,
    43556309119062684996659060414666980197407,
    43556226042550631869155109066434581757960,
    43556184504235184580193855324349087569920,
    43556163735062605704826504186212930026848,
    43556153350472602453223069249202542346229,
    43556148158176672373166650419343797387263,
    43556145562028475219477920365922144514047,
    43556144263954318614206319510554446660479,
    43556143614917225804462196916654369144859,
    43556143290398675772812865926992347791360,
    43556143128139399850293859365086949277696,
    43556143047009761662360767861878500818944,
    43556143006444942511725824685274438807552,
    43556142986162532922241253694542960392960,
    43556142976021328123957193342797423312816,
    43556142970950725723929719452108150800379,
    43556142968415424523694621577969194237951,
    43556142967147773923521732408689861591039,
    43556142966513948623421452765996322390015,
    43556142966197035973367854180135908409343,
    43556142966038579648340190196077268303871,
    43556142965959351485826142031265837219839,
    43556142965919737404569063905664593575935,
    43556142965899930363940511332065089685503,
    43556142965890026843626231667565617217791,
    43556142965885075083469090990890950852639] (by decide +kernel) i hi ?_
  exact lt_of_le_of_lt hi' (by decide +kernel)

lemma test156 (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 49) : good 156 112 i := by
  refine checked 156 112 1 [
    111872914678214594705463262707590786119747248775,
    102125531571848225859819757047983362111735079542,
    96884786106742847499972607875647297929884102929,
    94155087855132308019581626094514614613026342916,
    92760120547770253684156854080372350648271648484,
    92054710154078819514701917157410657313225486444,
    91699970067109392509138624793488382179318381991,
    91522084409651678271013535708394596857528784637,
    91433011800316032781311056126192404235823905052,
    91388442939856421178350621691861512726227589037,
    91366150356785438886459815969578883962861073646,
    91355002025299027932820696402959853729513606339,
    91349427349350265384549592403649058823080411457,
    91346639883797250875204833735465428793720749472,
    91345246119122678841579366270696800642830195039,
    91344549228810450760349820876699870789420867628,
    91344200781660547966113541866739686854954568288,
    91344026557587142725662375288891416002869854154,
    91343939445425825812722704081169337695433003007,
    91343895889314013679088312907124818631664337951,
    91343874111250319179981666122103610086479888392,
    91343863222216524820731187260227683378295128064,
    91343857777699140863478559651234357211924785920,
    91343855055440327190420011374198278922918952876,
    91343853694310889930279505188155543560881438718,
    91343853013746163694306047404523856155348041727,
    91343852673463798674843467755210825851618779135,
    91343852503322615689743209043074221749450049279,
    91343852418252024078350836690372659894135291959,
    91343852375716728242944089668018158474016849921,
    91343852354449080317813075933234301895318700032,
    91343852343815256353390659008427512667316420608,
    91343852338498344370715223031481251634508857344,
    91343852335839888379261448164348760615372677120,
    91343852334510660383505546511114719492866831872,
    91343852333846046385620342129580380592472588128,
    91343852333513739386675926550083835378001772534,
    91343852333347585887203265413153213057261895679,
    91343852333264509137466821507892313746961334271,
    91343852333222970762598571221062966964134084607,
    91343852333202201575164438994098569279526928383,
    91343852333191816981447371109728939362515681279,
    91343852333186624684588836724822266635156979711,
    91343852333184028536159569421688465829242339327,
    91343852333182730461944935742451449315723444223,
    91343852333182081424837618895915412031323258879,
    91343852333181756906283960470918011132212938751,
    91343852333181594647007131257986965118430216447,
    91343852333181513517368716651413355720481964063] (by decide +kernel) i hi ?_
  exact lt_of_le_of_lt hi' (by decide +kernel)

lemma test180 (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 57) : good 180 128 i := by
  refine checked 180 128 1 [
    1876916054105976749726013538509995458340801458109119301,
    1713382102295717204466981785061539230554795564265847335,
    1625456983626623808962100436413035857186018449814248855,
    1579660246444531440223053170618908104519499368800503132,
    1556256578615979864433895318786888287253793473303783259,
    1544421756072373636023169239763984598445963642779939797,
    1538470205009428773754600682103309981312975227448755453,
    1535485778910958691115300627503449164711681646074064141,
    1533991388504450950235136351817253223423732593030503060,
    1533243647105646187096162903858646041094669126442617750,
    1532869639624266373852935807841874365283856210563634601,
    1532682601658879256218966312822880505348455348493440559,
    1532589074116356862013911574467979448071525848393069768,
    1532542308204681378139500539823990359404872457578361699,
    1532518924713682913423806809066594694893701033498251526,
    1532507232834386355463753180409703099406204411113888260,
    1532501386861287851905847572423334942137933462355990518,
    1532498463866375932331266413294793686826004163036449579,
    1532497002366829291638424354473859511093221704990351365,
    1532496271616533299321019308718421021144257037317687904,
    1532495906241254634951495288570414640800651767212670922,
    1532495723553582635686768406601288053217267075278471167,
    1532495632209738469281006306637643477565619909133607167,
    1532495586537814344384349661547381352318058622894473281,
    1532495563701851771512524198914806195918317047774183424,
    1532495552283870357470730527411936111871203651247325184,
    1532495546574879618548362624718207150850992207220960000,
    1532495543720384241111810802648809522322421357981204396,
    1532495542293136550399692910935107235538444926435983358,
    1532495541579512704545173468283708936640811078776782847,
    1532495541222700781493298622556273461506971219276988415,
    1532495541044294819936207418566734200362303728887295999,
    1532495540955091839149873371287335758622508153573475199,
    1532495540910490348754759236326082656176400324540497947,
    1532495540888189603556715391015018049711237297552228352,
    1532495540877039230957571773901870034562120585102491648,
    1532495540871464044657969541730891324245177386185785344,
    1532495540868676451508160819741800696555703192382341120,
    1532495540867282654933254557271355052472539648728891392,
    1532495540866585756645800950667157146358141790430650368,
    1532495540866237307502074028522814422093587655314896384,
    1532495540866063082930210537740082117135827888221716320,
    1532495540865975970644278784921075728947621842535841782,
    1532495540865932414501312906654662475925817843251150847,
    1532495540865910636429829967057228334682944420010000383,
    1532495540865899747394088497142454385378509080053678079,
    1532495540865894302876217762156053191055541031437074431,
    1532495540865891580617282394655599038976369322274848767,
    1532495540865890219487814710903558574207361535205965823,
    1532495540865889538923080869027084994640502157140295679,
    1532495540865889198640713948088734868061483596798492671,
    1532495540865889028499530487619531470573077098778329087,
    1532495540865888943428938757384922688279149545303179263,
    1532495540865888900893642892267616526244754692448993279,
    1532495540865888879625994959708963002505699496992704511,
    1532495540865888868992170993429636129955707457007255807,
    1532495540865888863675259010289972666010595326450204703] (by decide +kernel) i hi ?_
  exact lt_of_le_of_lt hi' (by decide +kernel)

lemma test207 (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 66) : good 207 146 i := by
  refine checked 207 146 1 [
    251915408428829270569050159636052095708821021406493168760814142,
    229966252965994747314069746208344135707932840140240017318018102,
    218165143304098647949599158683166142334039869700150503449145809,
    212018409289705087931306009783666199629393736977837615766394035,
    208877222166890201898065435877411862105015519368062442924061438,
    207288779173804192994128730720609269030409570904527123581324112,
    206489975512059748591168533099156526971549991948455193446266717,
    206089412621739189823349436260487259051099685595361008795876322,
    205888838936632724428001066911120398848609769916102755444960702,
    205788478784953607203909902473789904791921123062872876831180270,
    205738280350547806365339650258380960569841255660540635590238813,
    205713176539783804796039529015624287843361525184237814776787758,
    205700623485521025656716715917995010270854180864590275299682967,
    205694346671108093537792629509949505933225413385944089241922688,
    205691208192073571152164051023848140645485754227387211850032633,
    205689638934598336904545338227364459156858905163284031520272154,
    205688854301371106636803331084975470116764891932594574583144653,
    205688461983635073231384321355136202874529810081293843812909572,
    205688265824486450087558714357348058970123013444091222210640704,
    205688167744841986671211154260317061205422139796791284689426430,
    205688118705002216972659087834625421106199581114469584012839723,
    205688094185077947622129775196205084376364677213081367454351365,
    205688081925114716821094460030575826832876475115479202533364480,
    205688075795132827389076970330458489457697361735704987666742867,
    205688072730141814165186121523365353176479387735918356293746686,
    205688071197646290426269277889471785016506782695720352274202623,
    205688070431398524275067889609794404020573440598902445178884223,
    205688070048274640129031439897379595990880678126911920734732320,
    205688069856712697788404274403416448590330934679364823848845312,
    205688069760931726551188456278919472889225615070648813005176832,
    205688069713041240915854988345032576150161133212747187877795840,
    205688069689095998094006864656772080752525183337180837183487328,
    205688069677123376682037455381886640695469454034106922408345589,
    205688069671137065975791413886701881252201618778288278569222143,
    205688069668143910622603058924667336511233326146320050860064767,
    205688069666647332945992547890038690990209299794487076137205759,
    205688069665899044107683208984321420955099023730834694767493119,
    205688069665524899688527518684362036120523907923904732447378943,
    205688069665337827478949418322607154624185054042309890592997487,
    205688069665244291374160304338785916403153265413454033955323907,
    205688069665197523321765731396139347899034338465212517215895552,
    205688069665174139295568440937132076295400686556156724730920960,
    205688069665162447282469794710707443655293634708334442547511296,
    205688069665156601275920471348264878125617967463029600119947264,
    205688069665153678272645809604736033058368400404019988814364672,
    205688069665152216771008478717394719949139908752174789940674560,
    205688069665151486020189813269829840750624639050260705229910016,
    205688069665151120644780480545073845490391736124629993184557824,
    205688069665150937957075814182452458945031466129936744942927792,
    205688069665150846613223481001080918443540376310469463417815035,
    205688069665150800941297314410379936385592092671561760260489215,
    205688069665150778105334231115025642404817266166858905827672063,
    205688069665150766687352689467347544676479681742825791990792191,
    205688069665150760978361918643508258127823346737842633928867839,
    205688069665150758123866533231588555432373293537103632175988735,
    205688069665150756696618840525628689229367795512171554064564223,
    205688069665150755982994994172648752414044928643564780505792511,
    205688069665150755626183070996158783077928465745226198826352639,
    205688069665150755447777109407913798177756476930048107852333055,
    205688069665150755358574128613791305669642043180956862155587583,
    205688069665150755313972638216730059401077716471035689232760831,
    205688069665150755291671893018199436263168775657231215249981439,
    205688069665150755280521520418934124693307610885618006377906175,
    205688069665150755274946334119301468908150354908633658971654143,
    205688069665150755272158740969485141015515058522347049525969151,
    205688069665150755270764944394576977069183243229755135867486239] (by decide +kernel) i hi ?_
  exact lt_of_le_of_lt hi' (by decide +kernel)

lemma test237 (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 76) : good 237 166 i := by
  refine checked 237 166 1 [
    270492110140076115165401436355105753405412056414551020468776397398673625,
    246924383918152609955428350156964516294739339041681731992840345128942104,
    234253038904564268925336460713328251764795586980561934648004113008756889,
    227653033512306485537440901647275590597213355156759609128819089189725468,
    224280209521529917793757043190367253215875843314570694811177622300502713,
    222574631844813727204363804614751830920018684130084283531684365395794677,
    221716922944034368449262731021292702131937284461919593393267271579260047,
    221286821815554859733205461479707328662288285616989455522964286563109658,
    221071457461062241945411222259092462943313754213936499602898036141940202,
    220963696568741389954505758613869284564063727141657589448838843332638880,
    220909796410220561005918606447956043889133429243399226884782339871124242,
    220882841398661471127359431861337347327632030342745447288202240244589822,
    220869362659280583678993804401077796751125702199571059212943736040064366,
    220862622981123932456432070943769408648640277572177622344640844993999773,
    220859253064920818631118409693575770035692411110130455606128454237202976,
    220857568087537034975253025358947241087859182940667613834650516009961618,
    220856725594024457741099714248457460278432628042866983565409780381612438,
    220856304346062981681840175256866098242931681419062040135644638694327959,
    220856093721780944780300253661153892641439445959835030958842662260624892,
    220855988409564601360129953064618212117029607075389663369728009334948889,
    220855935753437598376266727101726910015338835933886523930467764666171904,
    220855909425369389061962087583883205176351710999945224150849472021134144,
    220855896261334107448725447189525584073840929557185249562240197623726078,
    220855889679316172403024663799020381226592736030083679383185990151592287,
    220855886388307131320395983423983972938117171685968206201929446767722540,
    220855884742802592389136111956204304840159862960074408044824873632317440,
    220855883920050318326019673513451291638043459634621163884435152962557120,
    220855883508674180145089813628758740219631306698347309257054902502293396,
    220855883302986110767281971647320889340984166566246041120897865877553151,
    220855883200142076006542322412671247569195661873480345339613493036384255,
    220855883148720058608213565705094019654892913069762145562775194341229055,
    220855883123009049904559454325083587939491682962398959135244706247606403,
    220855883110153545551609965378065578141586000110866125077763466092085249,
    220855883103725793374854612590246207319970370162751907828736694983589888,
    220855883100511917286406784117751784498793468105936582298258712747704320,
    220855883098904979242165331861857495494399699703095378275990187005663232,
    220855883098101510220040221228998469938599847841365730202131318576250208,
    220855883097699775708976569786340972940405224729821520620280651349753845,
    220855883097498908453444470033455226641622494440928395098565564392538111,
    220855883097398474825678351649123103824233306556598248559347426949857279,
    220855883097348258011795275329984729971279698422270648783027091915407359,
    220855883097323149604853732888672464930330695993660000042444980793901055,
    220855883097310595401382960597580562880812214587316732342987985627758591,
    220855883097304318299647574184425669473738737510926055398782794031173119,
    220855883097301179748779880910945987174616784713774759721995520314441839,
    220855883097299610473346034257480587126158672854753722917716753844797443,
    220855883097298825835629110926566497377205229073168557309089919935709184,
    220855883097298433516770649260064105071547397220986900207094686575230976,
    220855883097298237357341418426551572060923202179752501519642063282372608,
    220855883097298139277626803009729971341162284677249871946545989775523840,
    220855883097298090237769495301302837427669620905139757390748405584625664,
    220855883097298065717840841447085187082520237760696569894048831652233216,
    220855883097298053457876514519975341062844783373481264806437799441727488,
    220855883097298047327894351056420162841231865476075599579746840776458240,
    220855883097298044262903269324642509927481608851417065689671234396089344,
    220855883097298042730407728458753667519870531120098098662199803642904256,
    220855883097298041964159958025809242328381004899691093282449294400421868,
    220855883097298041581036072809337028735715244950800698020394542940815358,
    220855883097298041389474130201100921690152115766683775733112818204934143,
    220855883097298041293693158896982868105062988872207383236257184235913215,
    220855883097298041245802673244923841296941534849364704125881776307437567,
    220855883097298041221857430418894327888986585194042243852251687351746559,
    220855883097298041209884809005879571184035554705405733535456610719105023,
    220855883097298041203898498299372192831316650545843658332017884875718655,
    220855883097298041200905342946118503654896351237251665719032452636213247,
    220855883097298041199408765269491659066670989775752930659722497632501759,
    220855883097298041198660476431178236772554506093202878441863120215343103,
    220855883097298041198286332012021525625495313513977681160882320253648895,
    220855883097298041198099259802443170051965479539877539727379141050236927,
    220855883097298041198005723697653992265200503131705583312374356466728959,
    220855883097298041197958955645259403371818000072339133680308665407504383,
    220855883097298041197935571619062108925126744828835791008134995183271935,
    220855883097298041197923879605963461701781116278629090208012953897156607,
    220855883097298041197918033599414138090108301771411982441943131710556159,
    220855883097298041197915110596139476284271894459774989217406020231364863,
    220855883097298041197913649094502145381353690789449382769761914395295775] (by decide +kernel) i hi ?_
  exact lt_of_le_of_lt hi' (by decide +kernel)

lemma test270 (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 87) : good 270 187 i := by
  refine checked 270 187 1 [
    2323509533755313787172257599713209306995370823409207302873642431928005394373163941,
    2121064307026827600991217563190798128236729116057358039499772376956318481186638297,
    2012218282167438400328938329120267345285302660413273794031333874092198005534358558,
    1955524667541096737824011312215602378228232938265430949084042078340756055300812481,
    1926552330069997609619509946944573709583075150065002748988009566055398876928482056,
    1911901529385430211109216098612985985915203680095332414984351458338904469931464534,
    1904533866028759301579195330096193670600280227773987222011401196040144349679237634,
    1900839325467174933295969484607861488512103230497753786895956375529056447462725938,
    1898989359748635045151961233748378733963248952431678906430328104104518371009933744,
    1898063700732023371472370322180477738443142649866573811825914994576303281153285257,
    1897600701895831019334386554263731869098737456761459406683648219649670956261445266,
    1897369160109611833334514021363168627191145134888342733911441016968896660484742504,
    1897253378619947395578139504178500008395639884264385929095345692360265999511060465,
    1897195485225410630446577379098082930222339094081730334946542540230068682697424405,
    1897166537865645361700402115074874627202631316866794722243803136247638820336306504,
    1897152064020129660815039826483474122923565306766897019652362235704619124699274694,
    1897144827055962438044314615544140020686174383166892360983208967155135644238692899,
    1897141208563526345359501259654296582809029269714324666755266254139749453927832149,
    1897139399314720161414742989070320469036154949523701575046753512837914682866060066,
    1897138494689670032882070533445100391537266174105057621258861913017576382607994630,
    1897138042376983209205696590949747887278030317389504476912960854446865374791071954,
    1897137816220599357481254567529332045832177022676816391038575705899276342915026431,
    1897137703142397321643251585123974994704890483108700817366839930580960844328207385,
    1897137646603293776229777324996375308411336333520740550188266559972933918561669120,
    1897137618333741371649356093151538531594724568414501255466142691933482441309673988,
    1897137604198965011390716213088984147165802237650722672558164268596272267730616310,
    1897137597131576791769287927185741427348709857114788016466210610813880685865359359,
    1897137593597882672085546569036507748634952638894294861017297727047637408076008235,
    1897137591831035609775419070071284931474323975711686728207455032200570253084721157,
    1897137590947612078003291113604621648618429729543344345864851931743188235204526080,
    1897137590505900311962961083373851990045892536033598763381821949391246119929850240,
    1897137590285044428904229555227679525332913610375007854380632908581192766920326953,
    1897137590174616487365222162892967867722888656095244762886479087378222138066468863,
    1897137590119402516593308059659714618054617095076067282972060947899291651341811711,
    1897137590091795531206748406276552254935915393946833368842067377996896706956378111,
    1897137590077992038513317929143329465921828122754031119328253430412495496459325567,
    1897137590071090292166565027966306710440650949018484014386626965564703851346395168,
    1897137590067639418993179161725192372567722794404227733962190063777542048145473536,
    1897137590065913982406483874691484448612073052003458521652211591155466593537884160,
    1897137590065051264113135642696342796006189167869063701146552627702772098913009664,
    1897137590064619904966461379579200046812074647984790469167607119317321219435053056,
    1897137590064404225393124211240735691462954515515375847051319608778306303559723776,
    1897137590064296385606455617876530268596720015139719003613437706384282364846014380,
    1897137590064242465713121318895684245865226816915511701224112677142785109828567038,
    1897137590064215505766454168830575406674829063356670627432457623218062678588129279,
    1897137590064202025793120593654349530123460252035860396131678313509374559153815551,
    1897137590064195285806453806030318727608732469498894689476085939294258736633217023,
    1897137590064191915813120412209323860291607622356120042467774612031974571161681919,
    1897137590064190230816453715296581560118104945859265814802105926847505529293373439,
    1897137590064189388318120366839649193402618542634860230461205772491650548136701951,
    1897137590064188967068953692611042705887691574560586352605277389900221974564569983,
    1897137590064188756444370355496704386090932148880672083748635833946702616169807899,
    1897137590064188651132078686939526457182728450626613172024732237720853237408464896,
    1897137590064188598475932852660935300476170605145632341237208050188414775019438080,
    1897137590064188572147859935521639174059777683316600840786843273446308085548187648,
    1897137590064188558983823476951990973835802722629943164131859016127790883958423552,
    1897137590064188552401805247667166839469870617343578012301210020456175703326457856,
    1897137590064188549110796133024754763723418408464636254023133005895339258811514880,
    1897137590064188547465291575703548723709320764966225566295035956937171147956420608,
    1897137590064188546642539297042945703167054058452285268658926495476588022786424832,
    1897137590064188546231163157712644192762116234004131381194756992805663992240930816,
    1897137590064188546025475088047493437526196203982258502775756106273136647360839680,
    1897137590064188545922631053214918059899873409521873079891353198931118240938579968,
    1897137590064188545871209035798630371084621317429318122530029450456609304034147712,
    1897137590064188545845498027090486526676472597667450082369537417670409770883874776,
    1897137590064188545832642522736414604472267569357618421919327663534064971724881917,
    1897137590064188545826214770559378643370132388095478181601731077266830218198253567,
    1897137590064188545823000894470860662819056630687601958919809759988040865973010431,
    1897137590064188545821393956426601672543516710289462321948068333206677397623013375,
    1897137590064188545820590487404472177405746239666842122054502426267293990592184319,
    1897137590064188545820188752893407429836860876749644426755795674221275684513251327,
    1897137590064188545819987885637875056052418163389573680268461348530540982789210111,
    1897137590064188545819887452010108869160196798734170332315298948265286757500583935,
    1897137590064188545819837235196225775714086114412626664661343938777318490342686719,
    1897137590064188545819812126789284228991030771753394332415022981694452888646975487,
    1897137590064188545819799572585813455629503100299163041687026640068293948333883391,
    1897137590064188545819793295484078068948739264540893615171819503484032221756522495,
    1897137590064188545819790156933210375608357346653970456626413693749105704168325119,
    1897137590064188545819788587657776528938166387708561766031760228520943520525058047,
    1897137590064188545819787803020059605603070908235370642903945855816687696081846271,
    1897137590064188545819787410701201143935523168498653386882416759442016100528685055,
    1897137590064188545819787214541771913101749298630264335257246733749044381897195519,
    1897137590064188545819787116462057297684862363696062203541060351526149542364971007,
    1897137590064188545819787067422199989976418896228959236207066818070599877544394751,
    1897137590064188545819787042902271336122197162495407277171094965756799483870447615,
    1897137590064188545819787030642307009195086295628631178810865268203392896717553919,
    1897137590064188545819787024512324845731530862195243099920189476577563005562126367] (by decide +kernel) i hi ?_
  exact lt_of_le_of_lt hi' (by decide +kernel)

lemma test306 (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 99) : good 306 209 i := by
  refine checked 306 209 1 [
    159670359350772492513964011348091087243967067358962185458026577048459030325509144801789300003,
    145758429302290040654198665874004661902636251191637459837027176935545150356112044192430378825,
    138278587429159166808117532255558923180433835454988876634534703815727553960423952222711799891,
    134382631897764531598822636632000920246881326299520206298595230111382675222895312819303415065,
    132391668026931793985823523610778227317131353034231665296857570917489438410287349829363568062,
    131384872670124891769671344443831772326593862963012782153703837845368018925181688577553055659,
    130878570699487465531815121548145221588966404267595295968973751618043274959864219667117329292,
    130624683805315460160274726800075847642517809202620837058852575800639874233445601353370703676,
    130497555129157860793074509587345570486304619465605129239860852954857436309101758780417853231,
    130433944325900346246103838421858164740309434186235412565797807151699839506093653470754721213,
    130402127288147830828536543020557723787072485946890915599005326741823381348863261520033722876,
    130386215857756329590821445596932073483506955122159050460621909249830275295769353014628862285,
    130378259414370874835975746927557006118319979710540201327793353832029112284172107030955379235,
    130374281010591837535020667493754562585612742683252783034984417896974548928307822191411345081,
    130372291763175879526997088548733041842167895537412744326120611341533454249031298523565632139,
    130371297128085682862082700154944576678703950404544483116908241463948522507512490332827616238,
    130370799807694954131276119559950314132670119280876409606001742705043932007185229119941021235,
    130370551146788172668055348369376129424789384430876603303039471956842376292062365188071325536,
    130370426816156926474690595684836989739994658396685264667031936137791355387967032572099274959,
    130370364650796839364155801054591686289429654128452232824037860265447795783733122007813477638,
    130370333568105679786873487920445708084867754759750749151788062534040047271078990067882822633,
    130370318026757320990409620809425674521183574670073228430518882100120098606184317287828298084,
    130370310256082446839932136595322123324468444739416166778224741387394193706339164993622978304,
    130370306370744836076595772675548724290697652290050067212154424288226781206263939708393355474,
    130370304428075987272898655992707001044531275959487959430048385553979361485044626990127542271,
    130370303456741552015542297811746464799033147205015579990448515062667987478636051064615346381,
    130370302971074331672987097991526219967601101185613559179121344999900823818204286567162576900,
    130370302728240720823240234052748912167003363624958304464802544447435796828042586493545775360,
    130370302606823915228749484970414418710077160630246285162372161067073218392789127825773821344,
    130370302546115512389099781012788330484316148340204623679296830123510683855606326157215006719,
    130370302515761310958673846662582778220666015702316931934575482136485907100569609519645480959,
    130370302500584210240810608892472150324378679503263120484927178850201291113512878446557006635,
    130370302492995659881216422358394907843978572297255477083403235854038247449898887063736942597,
    130370302489201384701253687179067058771803385042467705802569271247139480705262653126651412480,
    130370302487304247111230909111326609065356979085193690911010956440402261533883835034402723840,
    130370302486355678316209167457936725642998372476186193754897951558743679152641393740425982616,
    130370302485881393918695708476361803379967001199772034260629701069633939415328205093558288370,
    130370302485644251719938331946854338871792271154558238744060717191371157056794660618572398591,
    130370302485525680620559481922420604743703141585884186070220106721357629933851798467921313791,
    130370302485466395070870016470283737082428510233393321705042579826020316373962458492992258047,
    130370302485436752296025273634235303086392474736086197927797902720714631740806279544717713663,
    130370302485421930908602899688716086045013376634785021571739452053541441408954592011418075201,
    130370302485414520214891712084082727513232132446299487858390732400859890647090749408731463680,
    130370302485410814868036118123797610744537158436388837629806193839156300305111417563302068224,
    130370302485408962194608321104162942984484654936115397252259295050039511696226795381311143936,
    130370302485408035857894422584472581760531657997599005129714612257843179535680883671276978176,
    130370302485407572689537473322159144312573411848177123191165831733668521510431108245606809600,
    130370302485407341105358998690385361379598844180541664765587569481222702231088777196071807744,
    130370302485407225313269761374344203860862698239382356690333402683804874039907342629040291756,
    130370302485407167417225142716285058588432409622078501749790428633248888596921737938229788670,
    130370302485407138469202833387245844323951711386759423280377452586075105342325950745331892223,
    130370302485407123995191678722723826784644973785559833699209023862636389495791451409639014399,
    130370302485407116758186101390462215413225007863840868497424753026687395710161288410274201599,
    130370302485407113139683312724331259077073375622672323565659532062514689548666949088231555071,
    130370302485407111330431918391265743246387147182007126801049516264471655029917378883757277183,
    130370302485407110425806221224732975915391429881653840004561515295225574453253762872900321279,
    130370302485407109973493372641466589895980420461471967335334123825388250352270958448676495359,
    130370302485407109747336948349833396297796628058879716537044875004458517046725379805077833471,
    130370302485407109634258736204016799351585159934458261628740149155027430515641659913286975543,
    130370302485407109577719630131108500841699532891466201685642609224637399864527959139236708353,
    130370302485407109549450077094654351577561746124774838577900651052282146083833529717097496576,
    130370302485407109535315300576427276943194109430130323738236763169846757500062258187185684480,
    130370302485407109528247912317313739625435605254983357996738515561506160024643988915851624448,
    130370302485407109524714218187756970966412681710453698045545556282047827646015764644371628032,
    130370302485407109522947371122978586636865302073949823799834710328683239565841522826869211136,
    130370302485407109522063947590589394472082632789638125609450269842990413367960520721988321280,
    130370302485407109521622235824394798389689053280967336247375741981566157643936689891267575808,
    130370302485407109521401379941297500348491702310003206499617894491043917927449584385038221312,
    130370302485407109521290951999748851327892886520363957859058824023934563705811689390206877696,
    130370302485407109521235738028974526817593443549505037597109252005930864704172213241661358080,
    130370302485407109521208131043587364562443713295065753480716956787818389318150850118216941568,
    130370302485407109521194327550893783434868845975593655426166431874859698852277700683399944192,
    130370302485407109521187425804546992871081411767794492399802575092201640888430251296367312256,
    130370302485407109521183974931373597589187694526879132386848498119302546281566900722776145880,
    130370302485407109521182249494786899948240835872167507755428422487457309141623830564378247165,
    130370302485407109521181386776493551127767406536248209283482625385185371433739885717080768511,
    130370302485407109521180955417346876717530691866147688508450787012462023210471740720132653055,
    130370302485407109521180739737773539512412334530562210236170132870703498058400116311924408319,
    130370302485407109521180631897986870909853155862635666628838622060975021947491665034585571327,
    130370302485407109521180577978093536608573566528638943707375070721398480411473873240632328191,
    130370302485407109521180551018146869457933771861632219467193846067932133761218410006462857215,
    130370302485407109521180537538173535882613874528126766652240871495279441464015827080283422719,
    130370302485407109521180530798186869094953925861373517571048793647473215572206671605570469887,
    130370302485407109521180527428193535701123951527996762362023857083200132690476483967264489471,
    130370302485407109521180525743196869004208964361308352090404164390971098765652032185618661375,
    130370302485407109521180524900698535655751470777964138787817511942333458682249597368265605119,
    130370302485407109521180524479449368981522723986292030094829984192383857860300781548468174847,
    130370302485407109521180524268824785644408350590455975237912669936001362254264468263353188351,
    130370302485407109521180524163512493975851163892537947681848125212458190652480834555437121535,
    130370302485407109521180524110856348141572570543578933871914380951848623901897648344945131519,
    130370302485407109521180524084528275224433273869099426958972140846834345289183212889291358207,
    130370302485407109521180524071364238765863625531859673500507178800649832173470284572453240831,
    130370302485407109521180524064782220536578801363239796770776237279138232163274892766605213695,
    130370302485407109521180524061491211421936389278929858405786151393777596295092464951801937919,
    130370302485407109521180524059845706864615183236774889223259954669946069395230068066427731967,
    130370302485407109521180524059022954585954580215697404631989067862742503703856073879247142911,
    130370302485407109521180524058611578446624278705158662336351677347818770297808377849533433855,
    130370302485407109521180524058405890376959127949889291188532495312526415954694355100645720319,
    130370302485407109521180524058303046342126552572254605614622782600422616873114800042694148127] (by decide +kernel) i hi ?_
  exact lt_of_le_of_lt hi' (by decide +kernel)

lemma test348 (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 113) : good 348 239 i := by
  refine checked 348 239 1 [
    702237666869386903228293378110488669943727439470358199339940791420882680262588427747956168498208502613681,
    641052351456935754256684764176057630129520471093374892737070299956604846807965679122631892801800832839749,
    608155659003202906336740872562535105803202181499927045313643619395170564819042460765812417503888233508826,
    591021065370936400615118660033469992450313771468333042220687077447662620081484676086372070613829195341334,
    582264713665086364049122838052634951102395373381893499840124312228472680855132567019138770249176799435142,
    577836780858686060939548660791919381574080995840456250347653559107115772280795569457814664973957105777157,
    575610041243159048623178951237169782971682673430565507840187283335089100252520996936528830367783001383919,
    574493434874030829928008570861220347846750914173772116639658639717487898323150773460767243932876438573456,
    573934317043394629762637457376140985025680544254463003581497039904540316968954881124326937437980670495791,
    573654553772059394951262569924555846768854377216148961615021086581827298802811939194929582129465419163530,
    573514620960178280265630756673733098849973856996675661186277507569587874100740172804546650696467771167123,
    573444641749258264094284974709008848430214315661529913998115672114279348168710244717475812447861775394348,
    573409648941186068311475402038302538192748768583837400264835308088034626130361403528565773772907921969225,
    573392151736325910341078038087440517689335736264124405797111499506793251831228359611489053910980828165661,
    573383402933668433576436167069721105353431761996116051286320726285734781429249706843266534759210062680494,
    573379028482280172521956224627569755676260113053209113358689322721822788810020925737995025358566810381122,
    573376841244070827149364248837911050838778641887010014695093995762862348507246792790439472799091930778754,
    573375747621837308978072356008301981493794506566232661809274992078589060711765609344179438074734318113977,
    573375200809938333299376824509576800280949351453137926707206650981759407168339759947093143566615961566083,
    573374927403793290659035750582429289724510161893676772431278420486058149566894538563109624754797198279217,
    573374790700671880557025157844751734751303474358351672031671775751070607138384188389647916206402059432045,
    573374722349098953300360858644730184305893286318426630179037191096827516094317389925693398154981509530905,
    573374688173309434119339083301184825614203665141530294728864715977641706116112119328316150142162548970758,
    573374671085413910640496429725012162235460826736378413955896469524113513586945076625065204191804954796009,
    573374662541465957928972241521695727612415661972635450017620598427586765042922154007671509939375346600738,
    573374658269491933830181942073490873298393681577467620586955125315504534248324442121327509023131087650822,
    573374656133504909845029429763637657484645282985776191865330465577069733419668746499046784308241485411516,
    573374655065511394868513794056132727456620479581380533288896216575306893758610887357471150336175335538659,
    573374654531514636634271126450968018868871076396489260234627565121458109884922865905727640132096524131327,
    573374654264516257330653579602624140493391562798964265626180687520712732535218541666250555699477648246835,
    573374654131017067632220752841023262054995567390795462744125140397710519666524831598968432883085511491585,
    573374654064267472771348326116367018223618273265848962832045971561633206629901554281252482356505573196800,
    573374654030892675337998109416887623928649562666479477381216627070636955986402425288240779267748751472257,
    573374654014205276620594500232711693532984796876282232379580879647761616055834736915619801696105587015677,
    573374654005861577261710570431996118128932200177933209895244292310229285245409144151878383396986499235839,
    573374654001689727582223074229479108888578643114440950767622289164489036602687260806132437447049755151103,
    573374653999603802742467943302680509010473504473306777400111213015382004204011522030810592073151779176805,
    573374653998560840322587532132896149022770525710737199854695316045049951187571386310848084132548124344320,
    573374653998039359112646615121407699487485393964882078121138296719217464612827256556037066586104696668160,
    573374653997778618507675978759014406768325537495475859279835994767592067745527874722979014141289261850624,
    573374653997648248205190616113655493350096426610684365964159960558447375437257235779580262132502868511328,
    573374653997583063053947923674935469867473343005626576528666075548590624596131977459777015373679200042954,
    573374653997550470478326574676565316431678890099913499211097369447609131629968431364744164714523035435007,
    573374653997534174190515899482627704290022713488446007254499079533990905899835760712276370218248298299391,
    573374653997526026046610561711970764363237609845207654892033980776380811512938058507893977912800104677375,
    573374653997521951974657892783220260935853644464480843319562749399815347816863601111567396683392750747647,
    573374653997519914938681558307989500856163538418749093193134493090555168759781511962539195296664413806847,
    573374653997518896420693391067660243724818920811342202607200375957482692787479073310473209782353449189441,
    573374653997518387161699307446817145886271716643291137253774094196060736355124669913082586069318053658624,
    573374653997518132532202265636225979648779390190902153789469353813632977666177219293367716324960385368064,
    573374653997518005217453744730887992200478545806707231138859210130414799303725919255866677010215552942080,
    573374653997517941560079484278208397393939453316870966056244693563501454565316826563351209997999806611456,
    573374653997517909731392354051865949720072739496488295572148197857791364905526710893927962894859112546304,
    573374653997517893817048788938694063315490090692302096218969906052263955590264367851572784649690035175424,
    573374653997517885859877006382107954471286443316694189311419157332506465354228780941085174893861861845760,
    573374653997517881881291115103814858638706538885509522649505995789514370272806904143918985795064687493036,
    573374653997517879891998169464668300369797066484071759591465294912365516560040187768463812664418044477438,
    573374653997517878897351696645095018647187450236891489202542705283642557342048266399731865084696710873087,
    573374653997517878400028460235308377138843922101686002864589449526276964400735586081507077964013372440575,
    573374653997517878151366842030415056222912478031179421418675281268659763073661352940181476128815358935039,
    573374653997517878027036032927968395724506835995200171065100743277219638881033712069814148953729904148479,
    573374653997517877964870628376745065465194034977029055972986227219854455597475959682939659387885676658687,
    573374653997517877933787926101133400333010139467898125947138046976262178619789810111046884344457504751615,
    573374653997517877918246574963327567766286317963321317814146337494551318167021950820361433976542053007359,
    573374653997517877910475899394424651482766438773530077967618591812943794870909521162486509464001544683519,
    573374653997517877906590561609973193340967007069258749099344872974355333383077530337351831543337839500287,
    573374653997517877904647892717747464270057418189779157428955317897790343107674619676147746898494233772255,
    573374653997517877903676558271634599734600155493203379784697337175462085015658563197472186618931417448454,
    573374653997517877903190891048578167466870907080706495510302542359570506097141525571019491715678033936384,
    573374653997517877902948057437049951333006128608405804510038693380603353028014459519870645924398440120320,
    573374653997517877902826640631285843266073700805742396794140155941196997948266127823195645816527831171072,
    573374653997517877902765932228403789232607477262782427382249233976867196066756054574366321042293908307968,
    573374653997517877902735578026962762215874363080895376287818359682652397827424577633238230776770539290624,
    573374653997517877902720400926242248707507805387350084143481569207420869231468796150171964296729743851520,
    573374653997517877902712812375881991953324526389926996422032835637760115670462653038847789209218252275712,
    573374653997517877902709018100701863576232886853552842148988384269916746962458050688654755173289466789888,
    573374653997517877902707120963111799387687067075950112409386137440241596550112308352165103264965133860864,
    573374653997517877902706172394316767293414157184794834388815008738965627569795069585726943803952825630720,
    573374653997517877902705698109919251246277702238628717090836943066718041228655544889478899473648768253952,
    573374653997517877902705460967720493222709474765398538869924784900191847169409954536412557255658289758208,
    573374653997517877902705342396621114210925361028746669866487924484328149864376877149058171270592109871104,
    573374653997517877902705283111071424705033304160411540391524298943246151136352602251477470201183605841920,
    573374653997517877902705253468296579952087275726241676910731187339417614252631635045311467102528289633792,
    573374653997517877902705238646909157575614261509156170484506806829181461430739957039584580469121339096928,
    573374653997517877902705231236215446387377754400613273599937660396982913924773321065647669388511599919094,
    573374653997517877902705227530868590793259500846341789239788848136613522398033179039609284845619359252479,
    573374653997517877902705225678195162996200374069206038080248382245361297191223698917284915065825045512191,
    573374653997517877902705224751858449097670810680638160255611634359468302226959081191354223891628171460607,
    573374653997517877902705224288690092148406028986354220782076631681455084154611799738766475245053221535743,
    573374653997517877902705224057105913673773638139212250905004973158681794970884415468388215595846420398079,
    573374653997517877902705223941313824436457442715641265931393104601353480342132287397593141369631913541631,
    573374653997517877902705223883417779817799345003855773435818160498703905518534114372096012147355474198527,
    573374653997517877902705223854469757508470296147963027185838435991382763729429500611047786257829156880383,
    573374653997517877902705223839995746353805771720016654060300510623723104240550811918351912587081998663679,
    573374653997517877902705223832758740776473509506043467497394532161393502347529872118948929894414047772671,
    573374653997517877902705223829140237987807378399056874215907288985603758363874003355982163874281682894847,
    573374653997517877902705223827330986593474312845563577575155103911552650612759719258682273044581553537023,
    573374653997517877902705223826426360896307780068816929254776870502988037797380989781078177030924958433279,
    573374653997517877902705223825974048047724513680443605094587218580820966654736228185037588418907772813311,
    573374653997517877902705223825747891623432880486256943014492258815266239899674998172707658592166051053567,
    573374653997517877902705223825634813411287063889163611974444745481371078726209670862965284752432419569663,
    573374653997517877902705223825578274305214155590616946454420980451644048690493329132199745595202475130879,
    573374653997517877902705223825550004752177701441343613694409095846085671310389238747843387956525166231551,
    573374653997517877902705223825535869975659474366706947314403153020632767029775713675921812122080733298687,
    573374653997517877902705223825528802587400360829388614124400181477237885991828581170025174951070797922303,
    573374653997517877902705223825525268893270804060729447529398695672873338248444922424592894052117491220479,
    573374653997517877902705223825523502046206025676399864231897952762524287570650569928755763024278576955391,
    573374653997517877902705223825522618622673636484235072583147581305308068030227762900056949865768532574207,
    573374653997517877902705223825522176910907441888152676758772395576189534709634951690512481375365860818943,
    573374653997517877902705223825521956055024344590111478846584802711502662161743194161941481652377612206079,
    573374653997517877902705223825521845627082795941090879890491006279127324415898477416706290421436759672831,
    573374653997517877902705223825521790413112021616580580412444108062931680175001409548851271963604651344127,
    573374653997517877902705223825521762806126634454325430673420658954831864212559198241114407024098176663583] (by decide +kernel) i hi ?_
  exact lt_of_le_of_lt hi' (by decide +kernel)

lemma test396 (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 129) : good 396 272 i := by
  refine checked 396 272 1 [
    197662330927406085107629220225214782635170038602990094094859926616738921393726553422923738286736733196444897392965323004,
    180440195696652256339922377213060048985624062689840891597502864763553581382716790153028170745794552591305134115937316888,
    171180599954380189988844549628401548936914742910520058577420904556221489233240753899079430835398109807222527690353236338,
    166357640610791420692915088785610891786417900971288711395674568280475572954179144182406926471934708240942967774210988455,
    163892946718316968713029728791610749197441255075803398168137901643909237591391580264315566444109635550962591447605754124,
    162646594434759093732404398070293542006241550558158627075651054253052081132784864440025772044605355525387380575397542107,
    162019822953337932845090565201541395740281718471008385955216488951925538477221021181261087650005623961594037104602145068,
    161705526201592597331085547684275155674827272764421184023693313585345803227870384074987932992127547662791505876536906378,
    161548148523235760383757918020247191641818638432101944683689453624413888400269971405442377731798794768192330354571515983,
    161469402162952178229917794417697131672228123215777452077932538050598186272561380175417384912093184869682166767674538171,
    161430014577986884866566146800052954843930488095093735130021131648484793611769901979331229440256553771388647869013852200,
    161410317181222943230701405921567055582487604365707941376661875415835539865128664534988578759284885451389380250848240439,
    161400467581385781467454425875281421329474971593071255114162463510638952981822784196827480073147125312857379895665475796,
    161395542556055266925763518724138559853101480359919323773273813919150712189656623745536671901918399840551730886400355123,
    161393079987031007528114038623177559201150398571542879882143744102511308804478443763100363299360240697791803763060449916,
    161391848688428374850996786083859128686231391381277628807559732167614043484753404436174163052182577087640731252117434178,
    161391233035604338705313848095567640547134513839341813126916218778252499890233631967531900412859608019254971480964068422,
    161390925208311628922451915582821244273154105845116209751514433483453174748308555336958783945876511141946461708014664083,
    161390771294445099633709628682991278227914822537945905350881937554167755330575875151577464300139207217507352538300418872,
    161390694337456791206283236844918980712810413749240277682564315444553723172886190975193361310330780760255124793620926199,
    161390655858948876023840198884880976838401400225155974158283450158749718586734951492291179646880660264562445100202915234,
    161390636619691478187565459234986067515006263283129163369313164363600792844894656343240410084065432234882043081170920304,
    161390627000061919207805938821576035143808965336511796166899475567889599363438656302898698755061442055071612370584175152,
    161390622190246924702475785265066115727592685720165921680321761966026144104289452468002429722385736798019152588694848493,
    161390619785339373695942503184957205679849434757900540625284175887232806424529252367520528354545241706911417531665230031,
    161390618582885584754208109948791012024063132415312600820607129187101812741653490677091304430599728593711363015444873600,
    161390617981658686923723887672842829751294434514342640172205053436622816709765726821857390348066040257768477498338703957,
    161390617681045237168577509169297440942421850094689659191744827891979139799880845203202274227478362315841091637777679871,
    161390617530738512081028251707243769927022161793072424676423019982800345483818960981045649961819287785264155128670194866,
    161390617455585149484759605752535669748480479483912633944447583144395178563964685822811143121868089163982452030469554176,
    161390617418008468173501778447872425833361815330385465436484658406331194752557972041857551995320615792003636409629815996,
    161390617399220127514591988711039895706237435803389946038790192406577851323058588964457558680535593760980348043440160739,
    161390617389825957184316874821164202385781352634596190506680132433334370818496255577822168372250916625984760467169067007,
    161390617385128872018974263120819723509494212188493260137180177122856018939996976253065688505042785192851383441703338807,
    161390617382780329436251693581790604123354989275745387634516152903473500414966995895691989067982857776100919288218517520,
    161390617381606058144877592890061171706538765851071576071869813728354997158483639066831186498672684568333465569529692160,
    161390617381018922499187338563642655725100533231606976604315947280888971460815355846951894864663919408486378651839267072,
    161390617380725354676341410405294937592112202857863146990897223071031204448633845571287424130977020195962804128060538272,
    161390617380578570764918246077336462215174273653594147915484765270978271983968607863149742807521299019972435663430615039,
    161390617380505178809206613851161070289734810483077320773756106163515231544020741140747381993056429862054167655490781183,
    161390617380468482831350785222524335747852509560134269402779650536975982529088947985623173723993344500193163052915775487,
    161390617380450134842422867779318708829630723677287644540375007296609451477080476961312042941313278501187147257945787179,
    161390617380440960847958908275494080458388422744650983115363778694290525765086320146775856569104047369880049668598005765,
    161390617380436373850726928328026312544695514138545597646101040035305479287682370373583416577292030679681666460527099904,
    161390617380434080352110938305403565155826257032798175237907438525169550930084445694534562150535842324460768531681640448,
    161390617380432933602802943281869975603385319870782285786383783407914224668658510336293025615382493972701361531765022720,
    161390617380432360228148945767047626862663198148930234515073850379696368275097024855050723060438183129082955093967358560,
    161390617380432073540821947008872564001176714504223361994754067585846008349211865786146415594658551705203579190564093898,
    161390617380431930197158447629594060447652115798603486482373475509476017745096782595980320421630851775605338469381963775,
    161390617380431858525326697939907065640194477076561785471744956420836983965176926188682252865890560485057614324462256127,
    161390617380431822689410823095051632478791822854681099972648182891054593338501129447111657645347363736570441390545174527,
    161390617380431804771452885672620931958672037026206811702132543024580555348801333884885239011962873106302769492396081151,
    161390617380431795812473916961404835713757529432296307840067706438585625546616953434529302158594629626361214774410756095,
    161390617380431791332984432605796601095086621965386481809012883541371529200912422398631535721451979906451747827450122367,
    161390617380431789093239690427992437161697754814438395997439789635403374028716092256676015565673396159722906993620418592,
    161390617380431787973367319339090343538989967884590493733761811904716991367986561117135760343911064599727298822186991616,
    161390617380431787413431133794639293813632736081073006992589964074523366498206942947655764905370984376098656921692667904,
    161390617380431787133463041022413768222453285594665870873438325259410550786483944806176785937718092973911603835677179904,
    161390617380431786993478994636301005244738351705300203520942014606999699766595785887807287476090286868984078141111664640,
    161390617380431786923486971443244623710349582599076844883241353654599357048585188137840992864060483164471177276970500096,
    161390617380431786888490959846716432931772372505580034306750098919977793015183430648681741585897393719537587199000182784,
    161390617380431786870992954048452337539638061073735346201934515756577579903945499409412283840092462110205248423044235264,
    161390617380431786862243951149320289842859478761538931445114269634419605208675624735276826400007086523675792057980414720,
    161390617380431786857869449699754265994292330956372206390567287239296712030358729161937566422067534157270853045358428076,
    161390617380431786855682198974971254069964292891521714444255362995858109134057566055163459022951620523406201334131589118,
    161390617380431786854588573612579748107789157818529686116339265336123746127937210458529724086638164530497712461004668927,
    161390617380431786854041760931383995126698811271891976363691116712184577675236573060680429351280192107080465261512359935,
    161390617380431786853768354590786118636152943246037697590194509213000969016457637189090818876894036125813177760329236479,
    161390617380431786853631651420487180390879835544976702229153071136768655117083702159676305722401101330667822384530063359,
    161390617380431786853563299835337711268243238272412740555059068388262745342165953770485205329227742497353808898611478527,
    161390617380431786853529124042762976706924928780622393719618746070321149069307551344569939983832596555599945543110885375,
    161390617380431786853512036146475609426265771320850128802300254673416790189141988947191041150188845072563913113154355199,
    161390617380431786853503492198331925785936191912494723468741426415229795513451807561572108452700497035232091795200409599,
    161390617380431786853499220224260083965771402038699702583237116646171166235495703085677234843191468988349512410067632127,
    161390617380431786853497084237224163055689007059397862585803737851646640095088751934914315693293181026334186872160444415,
    161390617380431786853496016243706202600647809559145860198416742476885083084977908447948469154884162198165721153722648319,
    161390617380431786853495482246947222373127210806369588407555668295129419711876876828646884593859826320190543908290166839,
    161390617380431786853495215248567732259366911429318884862833237080657859135431362562801106421285337275480996114144952321,
    161390617380431786853495081749377987202486761740627891178149047942523645665624406317424430790829216461056040157432512512,
    161390617380431786853495014999783114674046686896240983857726209990731930515436072229322016330663845262969740169417064448,
    161390617380431786853494981624985678409826649474037177577994605169154920821534590420504711188234887394232267926063284224,
    161390617380431786853494964937586960277716630762932686283248756296946127943008758228227961795044843689240228387115499520,
    161390617380431786853494956593887601211661621407379793597155820245486659495617911485537991349969805829206996186984087552,
    161390617380431786853494952422037921678634116729603185494429349315918157269861235724482035747439017281259564830994464768,
    161390617380431786853494950336113081912120364390714841003146113125174214156463926030517181420816147399910685143847665664,
    161390617380431786853494949293150662028863488221270658647524494848312319599635070890674393384870448781975481387549982720,
    161390617380431786853494948771669452087235050136548564942218685664508891571188036080100266431077171706762103455788040192,
    161390617380431786853494948510928847116420831094187517457692031061264057369456359718720314380517693496727430875723071488,
    161390617380431786853494948380558544631013721573006993557460266256805860221713480905765903044358777882244767702900015104,
    161390617380431786853494948315373393388310166812416731567852274478867816636122781229567436902626592623717312177813585920,
    161390617380431786853494948282780817766958389432121600563175251245971558590397616310080994757605701466142079350506258432,
    161390617380431786853494948266484529956282500741974035058368482793541620504302580078246359672088854172090339907346628608,
    161390617380431786853494948258336386050944556396900252305348034358331199195446948519088112158020367335850158582769516544,
    161390617380431786853494948254262314098275584224363360928683544088477125474567104378671496349651300275376704914016133120,
    161390617380431786853494948252225278121941098138094915240312732440487872847514175218250407987819647353920414189807990272,
    161390617380431786853494948251206760133773855094960692396117684988227692592334458865486242761890364360308474962969100128,
    161390617380431786853494948250697501139690233573393580974017750855031213979331287745965701646347149144646694021831327734,
    161390617380431786853494948250442871642648422812610025262967181186666377551476373950420809807765246908897492861641031679,
    161390617380431786853494948250315556894127517432218247407441745702042310057210584993702207736376015734267769876929052671,
    161390617380431786853494948250251899519867064742022358479678990297119863989993107500606367558669866832792184691892420607,
    161390617380431786853494948250220070832736838396924414015797603179006037876363223000374312671315538641017718289763139583,
    161390617380431786853494948250204156489171725224375441783856907266035974049542994311837251526388264808309255025490657279,
    161390617380431786853494948250196199317389168638100955667886558721072654443631558357963462528409000920054458176201818111,
    161390617380431786853494948250192220731497890344963712609901384301471422717550509978625253423015074790740011234600419327,
    161390617380431786853494948250190231438552251198395091080908797054890913873728653188355820218713864749509537232976871423,
    161390617380431786853494948250189236792079431625110780316412503422405686206622391643071021453661801305966426549261434879,
    161390617380431786853494948250188739468843021838468624934164356603864329061770427582891101530410355393614832655403057151,
    161390617380431786853494948250188490807224816945147547243040283194018964661519737230916761433603272691688017304064360447,
    161390617380431786853494948250188366476415714498487008397478246488952611004438214974458496351404390629523603931491467263,
    161390617380431786853494948250188304311011163275156738974697228136383516311658409576111590051856114323795739434003988479,
    161390617380431786853494948250188273228308887663491604263306718960089989499208745809408693462469767340164716934088097791,
    161390617380431786853494948250188257686957749857659036907611464371940981226468973659174884307873541639144223646540627967,
    161390617380431786853494948250188249916282180954742753229763837077865915873470352517337389515599665736143580309019951103,
    161390617380431786853494948250188246030944396503284611390840023430828242892813858179738494565718787021497015568779182079,
    161390617380431786853494948250188244088275504277555540471378116607309371326446315069269010202342362473384216943533228031,
    161390617380431786853494948250188243116941058164691005011647163195549926774252719528616758798545153901630069131221925887,
    161390617380431786853494948250188242631273835108258737281781686489670202305903465761936255791119300541328511920655826943,
    161390617380431786853494948250188242388440223580042603416848948136730339523665724879507409961024561592571606716834119679,
    161390617380431786853494948250188242267023417815934536484382578960260407995531075938520838464381739051041621743734095871,
    161390617380431786853494948250188242206315014933880503018149394372025442197209806843084515570661464513488746074192478207,
    161390617380431786853494948250188242175960813492853486285032802077907959289485686139130594837451611428015337432399478783,
    161390617380431786853494948250188242160783712772339977918474505930849217833482754248094694649259255931104390408338145279,
    161390617380431786853494948250188242153195162412083223735195357857319847104946070417812009599766220944105356220340109311,
    161390617380431786853494948250188242149400887231954846643555783820555161740543924031479483336170489140969948957327228927,
    161390617380431786853494948250188242147503749641890658097735996802172819058309399720515424269660319661993272783564570623,
    161390617380431786853494948250188242146555180846858563824826103292981647717183774785583945752727159028152691561118842879,
    161390617380431786853494948250188242146080896449342516688371156538386062046618871623255844248341059737644340166004836351,
    161390617380431786853494948250188242145843754250584493120143683161088269211335897368376202934668130348993149272475042047,
    161390617380431786853494948250188242145725183151205481336029946472439372793694279572507484637461695718818300026716946463] (by decide +kernel) i hi ?_
  exact lt_of_le_of_lt hi' (by decide +kernel)

lemma test450 (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 147) : good 450 308 i := by
  refine checked 450 308 1 [
    3560767999639398847710117823874457386588796156164806989890237944120648006867858118224660136538290896043962281309447799244223491062046484,
    3250521592408409910184038710362425668832752612004679315272786507415519094772620112271143930303155936069870336018353848255879191472422923,
    3083715544670418272842589962950236618630542971910200779098667904016407339578677648544206746841058234124416302813634897173772369889256382,
    2996832833059980539292593014394365455804650861774877859956516870154350666354782238833194440896906458529641989842584134457754102828285400,
    2952432855077059422204483681064447972852654407393820943823692771743098996983629184719889445478374924478791639469920402397566623104284919,
    2929980568357844972079259960616057661709079019619077216881318909652890116790889747258871567944173979783100407962405355857468195074799780,
    2918689657117145796364083235961022734903609668548575171473678965244021457234077373168572052775008570205254605939940499542038637772225883,
    2913027790180969595127293275987080703749408987952701233960522228885598679972674945748701843484373387249695342172854085524334861467444009,
    2910192725966552456530473170933690417282885764635957684671913993697089574812425271670389525795011749348804226862180971022438063302327997,
    2908774157651232762875441717622700430234382313878076817728560144723611969766313510855415321475558938434934105939714439297170246025421426,
    2908064613999341887108180289580276088560822435827395824715519253939865283265503741831715952881300550127314599844038152426678729163202219,
    2907709777244436861648013608927787723460385402314460735367798472304660501696009952338613605780522645526459809798717047601132271294107867,
    2907532342627811300787857486007930210354166366597105837567641763274765741045781272851548592378252481329149886968914974139046145497162363,
    2907443621258838118612409087164662458735853766453660713451347402863429642143646344887589275854109763597275176646088291168136528502640338,
    2907399259559078003615694466087768752107216583805965058883562882901072434840539860511453272076067606184660635554181242991327036344539040,
    2907377078455366010267333062217046671715128664008587717849473203731888632988278180242645213435325673687915918630823439571455469372872643,
    2907365987840050335150369497096388183141442003991349105453217483785033222439764656284655770077593502616982926849069224249984605874002453,
    2907360442516527366163581936853927952928102627663241542431065362277172480065334784511943060844579701534971571496924881420341916029551123,
    2907357669850799572335437007987675617840095809551975611101712016955470198153110838827199504495486375544744785914019494933528455848347233,
    2907356283516944094777937827303571570006113104643870372628046405439527341911267529639972921846508700282144277575764551712606336387790862,
    2907355590349768460424612342307537926219492190900042105655545491587862834254362521704226410484678584701791384707444617344017277321106651,
    2907355243766118669302590608605388845582017689178416224256828211143117092708913930030291141689877272924457807962616579359681041231233406,
    2907355070474278280248775609536199682141742329461644404478659129386779203881450379875489388550715324381031483864349156343135503693614640,
    2907354983828354212347859028443409293834764754519510603784747574996202483126764198083971187657660583984417023512084432198750846858020898,
    2907354940505391210053797461416285988682984402669612824972765119976997388420757401848066833190119039916466788756370572825728425072925571,
    2907354918843909466820853233019381115024442051843682929805719273096816784038555924760512111041968020029036824268299252548912960447220761,
    2907354908013168534682901179379587486339166780390020092958255140951723475807381206688008805373337979082600699060873080398954869738175328,
    2907354902597798053483554970421785310870134388969991158357525073381604568196763729923532620163315581873506479262952957069983382506675727,
    2907354899890112809101289295748711194343751251419586503249641878166676822191783216040550932022621591357502015924953820095724432343433379,
    2907354898536270185964508312781168765905373306878652457838693477584126660343742363160076449974787916736775009447467677484630199075426400,
    2907354897859348874159705784504338443338145511838096332154480772769325612507986090058519271851516346441344773542106551211546639662579349,
    2907354897520888218198201511119495034136861018628646205325033598004439418763422341453061170031865519532313351795341850924061833062586367,
    2907354897351657890202673622109445833696397848623381275548851742532152948521920289487784702640644909441754165415551222948718064691065544,
    2907354897267042726201215739524261805283249957008522670739226453720292027904739924910510448286658801367723781109199196239922948503240705,
    2907354897224735144199563313711535864749301133424489832017935686714383680237420103771570339939303900418294105981569228767939072271134464,
    2907354897203581353198506229675127654240588172882048296561334531791610092134534359256852455708377701960189945969522159347541465127450834,
    2907354897193004457697919969874410769093310101499572526423889940673423509212487688314204275517263728672783356064682621577617763395960831,
    2907354897187716009947612410528423947817379792523792022061111082902285537676611618791306761899354451163760054606123741898216966588260351,
    2907354897185071786072455023494023419537709209884782957812488135298622972903767752836651528367857528688474952023245291821640265850962331,
    2907354897183749674134875428136471373116680985274273199974342264577492560398512732431467890219351184622392983780941470167548482268692488,
    2907354897183088618166085404997607403977022817613083972537069812792670536125243825683889061675256282454388274868020935554502494328455168,
    2907354897182758090181690337063153432880051992189262275693127329811053530960875401705597673653458922438713439518618212962197056898207744,
    2907354897182592826189492789004670950694174178109758243506951289348908709665586014678735016665289420858435583426362125043414257222277636,
    2907354897182510194193394011452615835441186299981946756350989246611214697119932351052461172179236670189229190996270384192218874559594486,
    2907354897182468878195344621795884809274592509302755974773376676541691096097228122599200707327215257924389030293032762009099719684390911,
    2907354897182448220196319926747343429056259699953930551746443049557773349133053017294976872678773064544737409855036274462045357940408319,
    2907354897182437891196807579168028772163332947889034235489980698457404695229030320745866051047066290750783178039367457965943150389647359,
    2907354897182432726697051405364610452020929313897943164084868533847829106820940188831250633863181356176294671897042081904407441756392235,
    2907354897182430144447173318459461044025742411023859148551344494827773086658488311394577761259510046332964136357488153850919482506084357,
    2907354897182428853322234275006026278047152685443572801887849760184609261549880819934072464294185716724509600170519918201566188881838080,
    2907354897182428207759764753279093879562608753783417328964543981943390037457258135722528368218300665281690331922516046337528446572298240,
    2907354897182427884978529992415573926446524520694061365746579499113822958242998158462324489404385141489478722677658885193054834921046016,
    2907354897182427723587912611983800511420029337329341933466216604964293786335904010088567715606785748648136768493405979711174654729295872,
    2907354897182427642892603921767910444289668478941319117910402150077709181112771118627858713738286808255050636626492712882832469091414680,
    2907354897182427602544949576659964570820209733070810343185113190081714214284102755360827557112569352047084187773669226818108221672128498,
    2907354897182427582371122404105991424109410780966421415073939091869245672515506091288075450163414371667529764269037760286623212626771967,
    2907354897182427572284208817829004798259993910121942040954759115074773779575454774487969851546252503228804269020572461503831157866758143,
    2907354897182427567240752024690511472211781126001630967019713329363645762068736887579102064240301292924961689359159481131077676482691071,
    2907354897182427564719023628121264805906798646766957563413381791505629328407150916595301744053964144568884956436241885012089588544438271,
    2907354897182427563458159429836641471934088385355991392460520774366760559208250070257512551648839960708460505629276532875030106399571967,
    2907354897182427562827727330694329804742678499202100939385417317874955104483677584027747439078287525384761044421643983463339973155098623,
    2907354897182427562512511281123173971095709867263053870909291210664721368006882456050600294162592614074603546133787839436779374065484831,
    2907354897182427562354903256337596054259409629078004876181721294570554467287010907092712693514947162957120197239703777442443284688404488,
    2907354897182427562276099243944807095838055529431599013694951712432712598781041839801183337821169168034420424992721010937092175281782784,
    2907354897182427562236697237748412616626577484469925741170744776782540071238321573937175229891874174169700786781287324373314803886718976,
    2907354897182427562216996234650215377020638213204471519588426274242320660550372874983484756364159928474868885478500638021037266793660416,
    2907354897182427562207145733101116757217618515375590012467212076972200137402981979452812317461260725995471333862553622884748736279347200,
    2907354897182427562202220482326567447316096150912110659824091093421983729994148714891248916444455728181401940966290895664054844841263104,
    2907354897182427562199757856939292792365331839793111333731902111866192309657912168081425392829979992248446107961915797762244866889220096,
    2907354897182427562198526544245655464889948902011796758243150496324139022810209483484590126151512639771168895708462129193277069596819456,
    2907354897182427562197910887898836801152257237565685742388110407072199638651258359317082802918234609449965764810552212891735061360721920,
    2907354897182427562197603059725427469283411356453766802432924292039767593067357391882096183834842502521359973496268009699666985536711424,
    2907354897182427562197449145638722803348988403675591474448414716917406710859219249341295072222070901935510311267438696586247160620646316,
    2907354897182427562197372188595370470381776924230949845954430799954123896021093099929379839570478304103903991719680000185257734755581950,
    2907354897182427562197333710073694303898171183744740540582006559121886125308514485258582570680613723115777886289371140221759155385401343,
    2907354897182427562197314470812856220656368313310663765114436368118109302896346134128291399077953736527498417719451742639895211807866879,
    2907354897182427562197304851182437179035466878045882346685311754969305301647229677763962350916502065841526425306512133376950569334210559,
    2907354897182427562197300041367227658225016160401555879796914568983174265289530564400694420232622034156343770657873055345889328970596351,
    2907354897182427562197297636459622897819790801576408706934257256137176470899597934551121160612985024739973215444262013124521759137071103,
    2907354897182427562197296434005820517617178122163089135648313919750944502492136119850266776905361967804567483015291380437055208748482559,
    2907354897182427562197295832778919327515871782456242853791688581567020250215315746120312280286050716533790866492784594988545470072094719,
    2907354897182427562197295532165468732465218612602773088809962494977356057024887493731014409998639021681410123540387691602813722665418751,
    2907354897182427562197295381858743434939892027676026550305746097308098443662450638789105469887196510547509867655959336853661599362187263,
    2907354897182427562197295306705380786177228735212650367050299559879863257788899252585563517405378882997641185638746133199414267048099839,
    2907354897182427562197295269128699461795897088980961546921741706517344070053974410232424110409925700454005923176896390529064368264314879,
    2907354897182427562197295250340358799605231265865116954732254133673984077486966463046984604205060482517393376368169330295240655351345151,
    2907354897182427562197295240946188468509898354307194613106208185711778981528575078115043938548530400073748521239563844326831416491901823,
    2907354897182427562197295236249103302962231898528233430910359671345545158630657404084642944847076888381945067129352937353532120280072219,
    2907354897182427562197295233900560720188398670638752836966729029066145428452018055587131603686220002155904542078969249182089640815886336,
    2907354897182427562197295232726289428801482056694012539283487111652374858680278251456397824641779899852519122152642370069902696676065280,
    2907354897182427562197295232139153783108023749721642390264009503876971897623803316669111358330247043078818814649376654266263886352089088,
    2907354897182427562197295231845585960261294596235457315709806537722140998052914591063560099767988676933414722929489094932034502914998272,
    2907354897182427562197295231698802048837930019492364778421589014077943193506807413703878947734091042376942687750859134755242015557943296,
    2907354897182427562197295231625410093126247731120818509774701242114148702543588121384320926478806928847247734728312367420150669985710080,
    2907354897182427562197295231588714115270406586935045375450562603596827559889437049314551171472813150096970969595771479865063718831259648,
    2907354897182427562197295231570366126342486014842158808288319596204311014269226156802160934991632342985154695528813307555466607908093952,
    2907354897182427562197295231561192131878525728795715524707154670474588747885836871426588517896046461590037014451990875952278299272544256,
    2907354897182427562197295231556605134646545585772493882916561352101361616300821268958957864745698464132045779006722393577579957064826880,
    2907354897182427562197295231554311636030555514260883062021261979037656550909983227780181412033784927800363311445371156748917351129284608,
    2907354897182427562197295231553164886722560478505077651573611614036531143314981647204552902270380678557278021316015954535649169461215232,
    2907354897182427562197295231552591512068562960627174946349786261918650220792585216920178576302658859081852819178043415617338928546185216,
    2907354897182427562197295231552304824741564201688223593737873543455380204850163091778851395518023297557598135967467781472467912679751680,
    2907354897182427562197295231552161481078064822218747917431917173622662808208646051708402800671853137839701343467624419449500441371475968,
    2907354897182427562197295231552089809246315132484010079278938986056033512720311037298232252134847623740668843199169076727995629790298112,
    2907354897182427562197295231552053973330440287616641160202449891610151215684249406499410415087807590693488849398446143005689431170482176,
    2907354897182427562197295231552036055372502865182956700664205344221568154843245060201565355869646109240777576873728129687391817346580480,
    2907354897182427562197295231552027096393534153966114470895083070485866146341999504328034291086904109040928454241813395055612373466185728,
    2907354897182427562197295231552022616904049798357693356010521933607662522571190880710116624902117682417478875400533771826771928738158592,
    2907354897182427562197295231552020377159307620553482798568241365165972555805740107480869758361370598517978875856946730744139892733771136,
    2907354897182427562197295231552019257286936531651377519847101080944480533703003105511174316728908587176673329086714319649524154703544280,
    2907354897182427562197295231552018697350750987200324880486530938833572762971631700687558593822155463940055200893525631065610509854179325,
    2907354897182427562197295231552018417382658214974798560806245867778078437685945272316058731846148372902995239587605320964717137742528511,
    2907354897182427562197295231552018277398611828862035400966103332250321165063101876640385800727487195026370089818900193830813176048910335,
    2907354897182427562197295231552018207406588635805653821046032064486440001256680133430068585135492197998107792053934702164093984015646719,
    2907354897182427562197295231552018172410577039277463031085996430604498787479719250481789789831328597461435971126089138670929723667775487,
    2907354897182427562197295231552018154912571241013367636105978613663528022622801306171870345302205271687458237485174454305038569719201791,
    2907354897182427562197295231552018146163568341881319938615969705193042600702232958307965611318383227424058082974762736691721004589776895,
    2907354897182427562197295231552018141789066892315296089870965250957799879868921440448776991396657109948255079810104984055526133459845119,
    2907354897182427562197295231552018139601816167532284165498463023840178516984008845537373618203340277374327833752042721783551789312770047,
    2907354897182427562197295231552018138508190805140778203312211910281367834924488339086219665798568417628357772979281942597033779288604671,
    2907354897182427562197295231552018137961378123945025222219086353501962493740462033611779623144154126890621132953869603295884363438227455,
    2907354897182427562197295231552018137687971783347148731672523575112259823109882367812343835203939891305564910506018004006429840134635519,
    2907354897182427562197295231552018137551268613048210486399242185917408487784950906647071999580581000958989823670132416675494223054635007,
    2907354897182427562197295231552018137482917027898741363762601491319982820120074768998047596355588612647190536348802997303913275459633151,
    2907354897182427562197295231552018137448741235324006802444281144021269986287034098406938273389764182706662956712242046343524385623638015,
    2907354897182427562197295231552018137431653339036639521785120970371913569370363112669734331568519908790242182899981312438671570286673919,
    2907354897182427562197295231552018137423109390892955881455540883547235360911989957190720040573314757095492549995355106116829474212282367,
    2907354897182427562197295231552018137418837416821114061290750840134896256682793963798609815054566427563982922043417946268148117098463231,
    2907354897182427562197295231552018137416701429785193151208355818428726704568193613189403932289905824377194405192543340066191562900504575,
    2907354897182427562197295231552018137415633436267232696167158307575641928510892849406513298406253913178541721048379528882599842094776319,
    2907354897182427562197295231552018137415099439508252468646559552149099540482242320395496058339097555177900772546615996080999436415664127,
    2907354897182427562197295231552018137414832441128762354886260174435828346467917019110094457524186775577251646688313822854104199213350911,
    2907354897182427562197295231552018137414698941939017298006110485579192749460754359272420411921398235626844920857307634531177334766043135,
    2907354897182427562197295231552018137414632192344144769566035641150874950957173027054840077821170678114121017216340764941974655173918719,
    2907354897182427562197295231552018137414598817546708505345998218936716051705382360371364082946348577473378930214491386290392324047372287,
    2907354897182427562197295231552018137414582130147990373235979507829636602079487026885954628552760446681912852918225211000350138215432191,
    2907354897182427562197295231552018137414573786448631307180970152276096877266539360107332037116922111168406055821256751864265568677789695,
    2907354897182427562197295231552018137414569614598951774153465474499327014860065526709041275339241875882209217660563679423457324559237119,
    2907354897182427562197295231552018137414567528674112007639713135610942083656828610007651027935461491356749938677164932484861701388238847,
    2907354897182427562197295231552018137414566485711692124382836966166749618055210151656394687604836232373430084209702506336016013115523071,
    2907354897182427562197295231552018137414565964230482182754398881444653385254400922480626213282339836201622603232030530091706199631200255,
    2907354897182427562197295231552018137414565703489877211940179839083605268853996307892706900081795696445681974307209351177079550530027519,
    2907354897182427562197295231552018137414565573119574726533070317903081210653794000598738474471699641150202437735802464021648290386935807,
    2907354897182427562197295231552018137414565507934423483829515557312819181553692846951752069414195617148085363922849946019403176416919551,
    2907354897182427562197295231552018137414565475341847862477738177017688167003642270128258318822329606058432500634561418412148248457250815,
    2907354897182427562197295231552018137414565459045560051801849486870122659728616981716511306510618100741457487394964087456987691733745919,
    2907354897182427562197295231552018137414565450897416146463905141796339906091104337510637766100817723139932835376302155191524140186075167] (by decide +kernel) i hi ?_
  exact lt_of_le_of_lt hi' (by decide +kernel)

lemma test489 (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 160) : good 489 305 i := by
  refine checked 489 305 1 [
    1957552909708103404033925189356477758098497086814509415389539148756026709481604353451906158994797318431149283389648685257358516611384058682943560584,
    1786993143595003192269151181082193223023052667163990356232229295121883647348726776119860667540602638209070062612398161153887714188925253156993452062,
    1695290549059363018303965292391567097917415215497850751362879872629163081075812725686214398456946742476272539606245717279446420175714727160412742329,
    1647526273225170434900240636398317680557197928450728566132186616241307466766028447870749609326235922810367051899169669839938632352935283218653574966,
    1623117127192560355611764945246399809497042752837980357913934546507289997534091519457672715400345008110448631951555955714650705435399900976455302064,
    1610773852033591882255162195293211605694812909509590915098107370279109345727806967707975555863612057203530422487396992115592695706420906420164972775,
    1604566607934924139039694490556728803471805598561987859056261539907352680747855991615053422296095725459364933102772708572026742579212859731391038718,
    1601453963669301034578186953902747358862896151370919653724068803602518125550516360400543827484197681317143664716280048167296670995886411329894464382,
    1599895370634679397205356018760399120232779205070770124967136139859679981337844720162334503023427054513774521738192892131186581000841793378793103592,
    1599115504455935090001119372639176347527910611566994798530549609824888367249978533325689573150061069299010484342537326638121399299002753389008562046,
    1598725428708100757843527469800844206978500104798940642304013273514245189410702675985004435607892842591183979857084232351852566995813757513337824808,
    1598530355139110568795532174554596082930258848575540680483943036168611661205416355710062611815421608489413834975215367962180909795634289876428877955,
    1598432809427035678328712567848043244815557775600347696717274823821938268141162931925331695004086946424262320129739056964081785797781761516641884195,
    1598384034338626569011003638930616144275128502983282516960456240951419784627704881341712990217436659436107289396169238642646019479271949095239254042,
    1598359646236269491896624317974418925556636968068539281615822957314506715003802838512779985535859250284559970120164259162160490590771016737310510803,
    1598347452045545370855449052078303834716432107564679233447777646189671274367846596543046980638164938188642122357399522625233087497832656947347547894,
    1598341354915295983163478557740154138408109049526213871979574316906512382035492163670947507084922812943620106880910418712803073373733124218876723132,
    1598338306341449341076684979840506583931702812818596777739522824373612529821673579874560354270925818490642419183234320674437959486067231146479302690,
    1598336782052345518416830501270420166359015124420144596719547858231544574639392083638521454985666427210016389141406105426680628704516007048439307356,
    1598336019907248479863240620875537376917968678978873469094501489117840184218458134234930477268008806334883282552506228710623360730615875366690908615,
    1598335638834563678553085476312170568626224624338312915048133699508494589908013513734111055105429251886817268471427732380644939181198791576903352242,
    1598335448298187207361237221380720801425658887771493221409136521158383448151473328276343391093315207867419208157604684663963992714160006767373108482,
    1598335353029990454127566590336056750454320453311567360463006322002950299576799442254336444905005971919687893240797609832826616634951946859932527213,
    1598335305395889948100850419556195418081634438209890078359130196252671614620600838793513230437879174666410558670088409226798625191360526849526956801,
    1598335281578839162734966591666018580886584847506442518558745379966812167109703952446384257199852624228882358986080271608741106312422623530199052504,
    1598335269670313636963886301009165980568319085224416600026755572698588253331135039988919827089558160576331024718341685662569703100333401960709972247,
    1598335263716050840806310693866900201446088714965088054276938972622274898358803133200641829688130008385856266891928037570597094157491599209534812284,
    1598335260738919434409513916387816350223413824480135059271005090006270943796390644871750295602000717193461854371646097280265038224592736430007389217,
    1598335259250353729131613270614475060973505511271193293478426827576050353704309241960431214446013294984185267539423724495539715371931008533568270406,
    1598335258506070875972787381774753107740193047515543570811802538187818636146953416706852296384191248245813722379131482216135967703414505635380469757,
    1598335258133929449263405545654804119584369157457126987968134161779847789785212005839904127844863497724797668431855835699320575350972771847536461432,
    1598335257947858735876222404643329474515484372877732124240066605251875605299474907849810284079917783585450887831697425261945977918159356369962205186,
    1598335257854823379174507778396407345716413894763799193525898583619610770223567255356017649834323804979355616938440544304326242940484973835989592588,
    1598335257808305700821619701337236358685885258488961390604742881672539109301808304752145677063359844478071514857660563532794269872807805505555660754,
    1598335257785046861644667971823671669379753933684981288192200634863306188725227630222313070669172848294632179878450920488734808156813179865513138175,
    1598335257773417442056065184320888061387330805546597311900600457236536017011375603865151508629090655121235316721549399954558885212969703411770471112,
    1598335257767602732261732059882995133507324730665869383548250000421853976118424235022355038158082713351247615947639695397812764079912661761363279873,
    1598335257764695377364557564992423287590253669030521860692247374654523026940777309030692043707057435041328457590332880996094314522739572399741171712,
    1598335257763241699915968334379231006511686207387282269678436382911437934394365011662442181694510635942960856455040967700469914484048489736690452119,
    1598335257762514861191673223280658274864173878248711805959560712380276454988149364842592403170077645349380604748672261434851887595324175552627081212,
    1598335257762151441829525543783377761066082987148027960799805055182510384788570725291293229310381146311697440287233105209588715352465974883761258495,
    1598335257761969732148451673047738967148794162845763701307970254528291939172132263149619792444836724371670372742161818596172754391712443071225423615,
    1598335257761878877307914729933169935932506443866763616554081297461580293286816131804178283933111429243105417796979833768259432313576223904280609292,
    1598335257761833449887646256439198011759566449902810458744419726264684281723475819200347125096914758234454720867522426634103736820145244487192412160,
    1598335257761810736177512019208040197531849255831284822312992491166173905698814466920325830874938509252794332913885313214161222457244980311012409344,
    1598335257761799379322444900471418327382672839089267766579994698518674406029677140725254150813655836880044070942096499162645095119701459364641769472,
    1598335257761793700894911341072846651549254423237462307642090193349861224325828154546673282104808483266386052616451664958768705627999368726110530818,
    1598335257761790861681144561365995628442837569372081173940642831530994566962282065792292599708369160101646492960876290677143470157149369928744173563,
    1598335257761789442074261171510678820592202219195861109598519088910710599642519195934460881451326901501891288626725911743630801522288183916642697215,
    1598335257761788732270819476582547592592527811827036216000435427808555481714617394472256782110419888164107388719413641215017205405037230337829109759,
    1598335257761788377369098629118363772574101424888715992962865913088060765984145752417048150007020434698227533210443676807027872703706142765881671679,
    1598335257761788199918238205386242311060240935583112804774227657287415115160019291082740394256861785815762411774515003103742612777033136746379893087,
    1598335257761788111192807993520174192427148866968329674936167454614245511686236082422483507457609419023695824897830639937322837479221440428518670380,
    1598335257761788066830092887587138286141562376670083880259167371877356133309221483832318664961864671299029159825250044033802666828103281276711075840,
    1598335257761788044648735334620619871256509017523202569753420496058776847099975345533215108773639367369489566546768944525488761941825323029726494720,
    1598335257761788033558056558137360548378417309450316704242766057148716757970383963516297545373739850497078953298189635304977188416824301617233788928,
    1598335257761788028012717169895730858080480198289011768052247425894918909167986050656369364201616580188908638800453718189718246623173037314659844096,
    1598335257761788025240047475774916005716788828427143711489346987124753285045020446231177213306647697702301009644864149696807386845289787431830768640,
    1598335257761788023853712628714508577731262439925905775139881078179656776372116090792095316219332922890237044106245581474856620469818703479136319820,
    1598335257761788023160545205184304863287579069782710828579256025220330459041549530258651994578083648970337646359726925931330964736199924602669891577,
    1598335257761788022813961493419203005953007340737969360531359452106875954076884248218555802545791655067176768328417810371866879952725315294028890111,
    1598335257761788022640669637536652077257538965222312627794126276140188761157368429011646154828328317954761156455711489405883708310861813225478946815,
    1598335257761788022554023709595376612902759149716162761744514856085416166602804952519487418697058477064808178878156441195898423049153897914030882815,
    1598335257761788022510700745624738880723607835026007453799126236825305243178463253344480457989381308568494633940244195843439258390112850192979984383,
    1598335257761788022489039263639420014633591825946659706096244424735210202851596976894900937088880792858351722666380564859229539559182296405090762751,
    1598335257761788022478208522646760581588473733473418308812251421181170485274748013908424136793420129192097410690320582581182620272127778156770820095,
    1598335257761788022472793152150430865065887165253405729312116242290154789288001788752278128476426824330210102149781141675048063935631992861333930495,
    1598335257761788022470085466902266006804587000647551469347513901974054508514427264232747813468719865991550322160786180518356961451978155905465188483,
    1598335257761788022468731624278183577673935198220662346811579033899344575747512026822422672290395770245300421185908936306507735914633416610045493249,
    1598335257761788022468054702966142363108608866976227287405203174107948200745887711548846939108513424479718314337315788203475440254087100049473404928,
    1598335257761788022467716242310121755825945593846262133167413137614380103525142041921726404180202369234295745047161521929015254686829299884842024960,
    1598335257761788022467547011982111452184613930404342649914867592698208632789111849379514751679622708945924944334066928603018302076298313404107456512,
    1598335257761788022467462396818106300363948091964148681755182188570286048802723166209860080317408329370398705659446977474918194974532478669168836608,
    1598335257761788022467420089236103724453615171064243141041986328588554295519065521967097129026167168410087709486064691248762356749602180051289243648,
    1598335257761788022467398935445102436498448710194338231527050109118206897412637135939569439281772083454856351131245547476311777276016774172974776320,
    1598335257761788022467388358549601792520865479654397741979997427013157954725525084669061251506930669182285607525989393624135505866468004495383068672,
    1598335257761788022467383070101851470532073864358180488509074942868164064565026098559595098183891455936741723572640817751192670143873900694761504768,
    1598335257761788022467380425877976309537678056703510109599264665022549688791982303397555759947365420675902905076337814736664657403404374714483693568,
    1598335257761788022467379103766038729040480152874534482100772267156463133733692010041115369595690751257079790623880634524792797585166025332046691680,
    1598335257761788022467378442710069938791881200959636558840629253487600013224283536887965724631533790561641249148891129201644327439511767657773793269,
    1598335257761788022467378112182085543667581725002085069832833542969213492076098315251274256017378989121279776062721543097396260936779978830627471359,
    1598335257761788022467377946918093346105431987023283693484504636789031491260083563987726324716657920336779700706468463436162401334782398718097227775,
    1598335257761788022467377864286097247324357118033876597349232420968693305789276666472130180385308393206639863784913092005417485710291041012187922431,
    1598335257761788022467377822970099197933819683539171447291319372375962416787883463896811359870314121851376555195018177604856847785907106783082577919,
    1598335257761788022467377802312100173238550966291818471764793612908956523220653189986451112065603076766700517406087477773155276694288984761109053439,
    1598335257761788022467377791983100660890916607668141883877138424382793464170400105604555697468958572814615590741543235713059921815505256633363070975,
    1598335257761788022467377786818600904717099428356303564902212752921546906578613510398049157333628387478853873517092875864035336849673393014111731711,
    1598335257761788022467377784236351026630190838700384399156975397891382370766055128771046177786281850470130741784204219849594527576121413813518991359,
    1598335257761788022467377782945226087586736543872424814719913090551414788605609658105374760483884538255444416195459683152223968799311177488814571519,
    1598335257761788022467377782299663618065009396458445022110271029425209668961845351703717507430654410892380781166109196727572648464116260310850994175,
    1598335257761788022467377781976882383304145822751455125707672271998051776999077805597461111988550171855901434781255479918016290302474671902993416191,
    1598335257761788022467377781815491765923714035897960177481928461568458997982472684300698174186753095056297702987143293020381124193732383505488281599,
    1598335257761788022467377781734796457233498142471212703362945448424659150215364786589248295534184234405826425389603811798607541937470675115833753599,
    1598335257761788022467377781694448802888390195757838966301926164870508361767109503467486288178546713151632384034327688107761026429582538360005605375,
    1598335257761788022467377781674274975715836222401152097771034578847870251401806528340062271794460240996509381513631852276476309163059139922492391871,
    1598335257761788022467377781664188062129559235722808663505493299775160517183861207384710292213483897187468087142027594449960804734120767684530405389,
    1598335257761788022467377781659144605336420742383636946372698788723457980316065088559123782299216675868893329472099862311094803464458005789779427328,
    1598335257761788022467377781656622876939851495714051087806295565318769794442461164559352831401570081295944402740315653704517933365569996992219709440,
    1598335257761788022467377781655362012741566872379258158523092461646716472145732736412722923728922510336036049865744845928741082432924935582231035904,
    1598335257761788022467377781654731580642424560711861693881490536818262503657386905802721860806805652975846088234480563935339014267581614317702742016,
    1598335257761788022467377781654416364592853404878163461560689481155928692578218586363549801945569330892957497018252553132109612627653930019673079808,
    1598335257761788022467377781654258756568067826961314345400288930012735080329885575610420890648815493321722965797226936493814324399221399936135331840,
    1598335257761788022467377781654179952555675038002889787320088648613131597528531857475470714531893255006271662156890894892363612061190997735672643584,
    1598335257761788022467377781654140550549478643523677508279988506456328186958558195218399196356044380916414190938442649461920757450272477328709779456,
    1598335257761788022467377781654120849546380446284071368759938435013676064381247163292464329738741577007243336743295418550627231847688185148277260288,
    1598335257761788022467377781654110999044831347664268298999913399201287398769510597130147119547741654820196234532196894541132103557320788356093706240,
    1598335257761788022467377781654106073794056798354366764119900881272327414882872051499151070231654072604007121464885888959818655397146350543609790464,
    1598335257761788022467377781654103611168669523699415996679894622302156010169360213046193684518463314832177406542867385720257486231197913587380125696,
    1598335257761788022467377781654102379855975886371940612959891492815647454620056152410350151398081186607445163497527063418905418616383368175202336768,
    1598335257761788022467377781654101764199629067708202921099889928072037463547267086740087174771943434201264246080369094526668342580962209009646960640,
    1598335257761788022467377781654101456371455658376334075169889145700143539686338295066870383942387885804831282210867528136263522572490999288555372544,
    1598335257761788022467377781654101302457368953710399652204888754514174345674740334520740662898488443543293073212473520703877539391345565019706228736,
    1598335257761788022467377781654101225500325601377432440722388558921184190648657963070295470969258305394820274350689138584499654171642929857846837248,
    1598335257761788022467377781654101187021803925210948834981138461124687723630545929550727792152823132065923793504565531381028363112646325079942103040,
    1598335257761788022467377781654101167782543087127707032110513412226439142745222200842357682031650519337781262999622802300473864840628849923875405824,
    1598335257761788022467377781654101158162912668086086130675200887777314765458493408501026059292825456457782766510672072460132744315211212782666776576,
    1598335257761788022467377781654101153353097458565275679957544625552752555104112280333573606003853235888801253117575724473651321429677781024818249728,
    1598335257761788022467377781654101150948189853804870454598716494440471444499167533250650718879477203322064872966434661996171032484270863312025021440,
    1598335257761788022467377781654101149745736051424667841919302428884330887839756613959390110197316706468135269881286203296663260905040597930028826304,
    1598335257761788022467377781654101149144509150234566535579595396106260609170816517876310014576243337898530114193076278914254001747435419099239284716,
    1598335257761788022467377781654101148843895699639515882409741879717225469751537810725407518945708373578067447700907241318952595502715525085347708926,
    1598335257761788022467377781654101148693588974341990555824815121522707900020696292372615659175441321408921092278849809714536081548386277795834101759,
    1598335257761788022467377781654101148618435611693227892532351742425449115149974992001884576301557902822119159022083253966168669780043082313817391103,
    1598335257761788022467377781654101148580858930368846560886120052876819722713289206517935246617428720403161003507047439637386712437678560767666814975,
    1598335257761788022467377781654101148562070589706655895063004208102505026494615029951314634713567260912292628527839138800838863056898283937577566207,
    1598335257761788022467377781654101148552676419375560562151446285715347678385195120711842841996187314096511116732808982519712307208477418370063400959,
    1598335257761788022467377781654101148547979334210012895695667324521769004330464460853066573946135036421033529758936976982834194809680400905911926783,
    1598335257761788022467377781654101148545630791627239062467777843924979667303093954613918346998268321516398028502911689123991220406000383142202966015,
    1598335257761788022467377781654101148544456520335852145853833103626584998789407407416904210293624820047356100932626717266803102454885639144748351487,
    1598335257761788022467377781654101148543869384690158687546860733477387664532563810299037136133625533308654092911916148524371679392234038634909532159,
    1598335257761788022467377781654101148543575816867311958393374548402788997404141930860263597601706505938257827842668843345709663539162738160685809663,
    1598335257761788022467377781654101148543429032955888593816631455865489663839930970920916827972767146252798380043322185541518709119694219982307065855,
    1598335257761788022467377781654101148543355641000176911528259909596839997057825485896253443067552504910003327327468105334083448985164682296995872767,
    1598335257761788022467377781654101148543318945022321070384074136462515163666772742120174250592258943863589468765495877403827773649005836103959183359,
    1598335257761788022467377781654101148543300597033393149811981249895352746971246369916197779348940603246628456433498466482040037221490986457176735743,
    1598335257761788022467377781654101148543291423038929189525934806611771538623483183735225324975863542914709429504746936781978020887598216594635882495,
    1598335257761788022467377781654101148543286836041697209382911584969980934449601590624993043101470540242890285849682965872154579011833434353380098047,
    1598335257761788022467377781654101148543284542543081219311399974149085632362660794064940388492310420780515806474478928902294700061898373773981122559,
    1598335257761788022467377781654101148543283395793773224275644168738637981319190395783679932769739456517712339899958897538627714885811667353179521023,
    1598335257761788022467377781654101148543282822419119226757766266033414155797455196642741172803956248253406549890969378637109960097725269014202023935,
    1598335257761788022467377781654101148543282535731792227998827314680802243036587597072194659794940212588027640706042243381430017056825902175593955327,
    1598335257761788022467377781654101148543282392388128728619357839004496286656153797286902120033901086872031682568470581802359779112556501040638197759,
    1598335257761788022467377781654101148543282320716296978929623101166343308465936897394251029339248747043207077613407727525017093532953661569450901503,
    1598335257761788022467377781654101148543282284880381104084755732247266819370828447447924278788389382886088118664307044514393859091096055923580338175,
    1598335257761788022467377781654101148543282266962423166662322047787728574823274222474760602212076402246851975071864389041094268957129562725032132607,
    1598335257761788022467377781654101148543282258003444197951105205557959452549497109988178688598699087287064737246169982812447480661883938044599336959,
    1598335257761788022467377781654101148543282253523954713595496784443074891412608553744887712960705223647128826825954510075124838207195161748186333183,
    1598335257761788022467377781654101148543282251284209971417692573885632610844164275623242220433881990287150298739004706300713704903084236431442313215,
    1598335257761788022467377781654101148543282250164337600328790468606911470559942136562419472993513798222158391476319287562070685231837133708499877887,
    1598335257761788022467377781654101148543282249604401414784339415967550900417831067032008098979090558343411777040173948979889812141415671609331548159,
    1598335257761788022467377781654101148543282249324433322012113889647870615346775532266802411898319152442475804620900622385584534782505462785128792063,
    1598335257761788022467377781654101148543282249184449275626001126488030472811247764884199568339543503001617152110963794762628185899625488918098477055,
    1598335257761788022467377781654101148543282249114457252432944744908110401543483881192898146555558191658590159280920339869699083907329284619441799167,
    1598335257761788022467377781654101148543282249079461240836416554118150365909601939347247435662416164331427246222129852152871801023467128128651919359,
    1598335257761788022467377781654101148543282249061963235038152458723170348092660968424422080215557807753933435531792418226867476609607536297869574143,
    1598335257761788022467377781654101148543282249053214232139020411025680339184190482963009402492056793736708441646388153746967643659695611986128797695,
    1598335257761788022467377781654101148543282249048839730689454387176935334729955240232303063630288327795976422568627134627793309498994117731170664447,
    1598335257761788022467377781654101148543282249046652479964671375252562832502837618866949894199399605092580532495981903348400037997206987578919618559,
    1598335257761788022467377781654101148543282249045558854602279869290376581389278808184273309483954121307625117326218107278751876140954326746601095423,
    1598335257761788022467377781654101148543282249045012041921084116309283455832499402842935017126231098806833042207975914136439913686488222391393583135] (by decide +kernel) i hi ?_
  exact lt_of_le_of_lt hi' (by decide +kernel)

lemma finiteRange (n a b m : ℕ) (hm : m < 490) (ha : 4*a ≤ 2*m+10) (hb : b < 2*m)
    (hg : 5*m+6 < 3*b) (eq : n^2 = 1+2^a+2^b+2^(2*m)) : False := by
  by_cases t11 : m ≤ 11
  · exact box 11 11 n a b m t11 (by omega) hb (test11 _ (by omega) (by omega)) eq
  by_cases t12 : m ≤ 12
  · exact box 12 10 n a b m t12 (by omega) hb (test12 _ (by omega) (by omega)) eq
  by_cases t15 : m ≤ 15
  · exact box 15 14 n a b m t15 (by omega) hb (test15 _ (by omega) (by omega)) eq
  by_cases t16 : m ≤ 16
  · exact box 16 12 n a b m t16 (by omega) hb (test16 _ (by omega) (by omega)) eq
  by_cases t20 : m ≤ 20
  · exact box 20 18 n a b m t20 (by omega) hb (test20 _ (by omega) (by omega)) eq
  by_cases t25 : m ≤ 25
  · exact box 25 22 n a b m t25 (by omega) hb (test25 _ (by omega) (by omega)) eq
  by_cases t30 : m ≤ 30
  · exact box 30 25 n a b m t30 (by omega) hb (test30 _ (by omega) (by omega)) eq
  by_cases t36 : m ≤ 36
  · exact box 36 29 n a b m t36 (by omega) hb (test36 _ (by omega) (by omega)) eq
  by_cases t45 : m ≤ 45
  · exact box 45 38 n a b m t45 (by omega) hb (test45 _ (by omega) (by omega)) eq
  by_cases t54 : m ≤ 54
  · exact box 54 43 n a b m t54 (by omega) hb (test54 _ (by omega) (by omega)) eq
  by_cases t63 : m ≤ 63
  · exact box 63 47 n a b m t63 (by omega) hb (test63 _ (by omega) (by omega)) eq
  by_cases t75 : m ≤ 75
  · exact box 75 58 n a b m t75 (by omega) hb (test75 _ (by omega) (by omega)) eq
  by_cases t87 : m ≤ 87
  · exact box 87 64 n a b m t87 (by omega) hb (test87 _ (by omega) (by omega)) eq
  by_cases t102 : m ≤ 102
  · exact box 102 76 n a b m t102 (by omega) hb (test102 _ (by omega) (by omega)) eq
  by_cases t117 : m ≤ 117
  · exact box 117 83 n a b m t117 (by omega) hb (test117 _ (by omega) (by omega)) eq
  by_cases t135 : m ≤ 135
  · exact box 135 97 n a b m t135 (by omega) hb (test135 _ (by omega) (by omega)) eq
  by_cases t156 : m ≤ 156
  · exact box 156 112 n a b m t156 (by omega) hb (test156 _ (by omega) (by omega)) eq
  by_cases t180 : m ≤ 180
  · exact box 180 128 n a b m t180 (by omega) hb (test180 _ (by omega) (by omega)) eq
  by_cases t207 : m ≤ 207
  · exact box 207 146 n a b m t207 (by omega) hb (test207 _ (by omega) (by omega)) eq
  by_cases t237 : m ≤ 237
  · exact box 237 166 n a b m t237 (by omega) hb (test237 _ (by omega) (by omega)) eq
  by_cases t270 : m ≤ 270
  · exact box 270 187 n a b m t270 (by omega) hb (test270 _ (by omega) (by omega)) eq
  by_cases t306 : m ≤ 306
  · exact box 306 209 n a b m t306 (by omega) hb (test306 _ (by omega) (by omega)) eq
  by_cases t348 : m ≤ 348
  · exact box 348 239 n a b m t348 (by omega) hb (test348 _ (by omega) (by omega)) eq
  by_cases t396 : m ≤ 396
  · exact box 396 272 n a b m t396 (by omega) hb (test396 _ (by omega) (by omega)) eq
  by_cases t450 : m ≤ 450
  · exact box 450 308 n a b m t450 (by omega) hb (test450 _ (by omega) (by omega)) eq
  by_cases t489 : m ≤ 489
  · exact box 489 305 n a b m t489 (by omega) hb (test489 _ (by omega) (by omega)) eq
  omega

lemma upper (n a b m : ℕ) (ha : a < b) (hb : b < 2*m) (hm : 0 < m)
    (e : n^2 = 1+2^a+2^b+2^(2*m)) : n < 2^(m+1) := by
  have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) ha.le
  have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) hb.le
  have h3 : 2 ≤ 2^(2*m) := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ 2*m by omega)
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [pow_succ 2 m,mul_pow,← pow_mul,mul_comm m]
  omega

lemma three (n b m : ℕ) (hn : 111 < n) (ho : Odd n) (hb : m+5 ≤ b)
    (ht : b < 2*m) (hn' : n < 2^(m+1)) (e : n^2 = 1+2^3+2^b+2^(2*m)) : False := by
  have d : (2:ℤ)^(m+2+1) ∣ (n:ℤ)^2-3^2 := by
    have e' : (n:ℤ)^2 = 1+2^3+2^b+2^(2*m) := by exact_mod_cast e
    rw [e', show (1:ℤ)+2^3+2^b+2^(2*m)-3^2 = 2^b+2^(2*m) by ring]
    exact dvd_add (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))
  obtain ⟨z,hz,h⟩ := sign _ _ _ d (by exact_mod_cast ho)
  have l : |z| < 2^(m+1) := by rw [hz,abs_of_nonneg (by positivity)]; exact_mod_cast hn'
  have u : 111 < |z| := by rw [hz,abs_of_nonneg (by positivity)]; exact_mod_cast hn
  have v := abs_sub z 3
  have f : z-3 = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h
    rw [← Int.ofNat_lt,Int.natCast_natAbs,Int.natCast_natAbs,
      abs_of_pos (by positivity : (0:ℤ) < 2^(m+2)),pow_succ]
    norm_num at v
    omega
  rw [sub_eq_zero.mp f] at u
  norm_num at u

end Four
end

theorem OMA.solution : OMA.R_odd_squares_four_binary_digits_R1.H2 := by
  intro n a b m hn ho ha hg ht hb hc e
  by_cases hm : m < 490
  · exact Four.finiteRange n a b m hm hc hb ht e
  have hn' := Four.upper n a b m (by omega) hb (by omega) e
  by_cases h : a = 3
  · subst a
    exact Four.three n b m hn ho (by omega) hb hn' e
  obtain ⟨hk,ha'⟩ := Four.descent n a b m (2*m-b) (by omega) (by omega)
    (by omega) (by omega) e
  apply Four.big n (a-2) b m ho (by omega) (by omega) (by omega) ht (by omega) hb hn'
  rwa [Nat.sub_add_cancel (by omega : 2 ≤ a)]

