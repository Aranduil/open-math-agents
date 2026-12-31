import OMAStatements.S_oeis_a320949

open Finset PowerSeries fwdDiff Function

-- The truncated sum of differences solves J(x+1) = 2J(x) - f(x).
private def J (d : ℕ) (f : ℤ → ℤ) (x : ℤ) := ∑ i ∈ range d, Δ_[1] ^[i] f x

private lemma Jrec (d : ℕ) (f : ℤ → ℤ) (x : ℤ) :
    J (d+1) f x = f x + J d (Δ_[1] f) x := by
  simp [J, sum_range_succ', iterate_succ_apply, add_comm]

private lemma Jneg (d : ℕ) (f : ℤ → ℤ) (x : ℤ) : J d (-f) x = -J d f x := by
  induction d generalizing f with
  | zero => simp [J]
  | succ d ih =>
    have e : Δ_[1] (-f) = -Δ_[1] f := by funext y; simp [fwdDiff]; abel
    rw [Jrec,Jrec,e,ih,Pi.neg_apply,neg_add]

private lemma Jstep {d : ℕ} {f : ℤ → ℤ} (h : Δ_[1] ^[d] f = 0) (x : ℤ) :
    J d f (x+1) = 2*J d f x - f x := by
  have a : J d f (x+1) - J d f x = J d (Δ_[1] f) x := by
    unfold J
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← iterate_succ_apply,iterate_succ_apply']
    rfl
  have b := Jrec d f x
  unfold J at b
  rw [sum_range_succ,h,Pi.zero_apply] at b
  unfold J at *
  omega

-- Reflect across the chosen point, lowering the degree at each step.
private lemma mirror (d : ℕ) (f g : ℤ → ℤ) (x y : ℤ) (h : Δ_[1] ^[d] f = 0)
    (e : ∀ z, f (x+z) = g (y-z)) : 3 ∣ J d f x + J d g y + f x := by
  induction d generalizing f g x y with
  | zero =>
    change f = 0 at h
    simp [J,h]
  | succ d ih =>
    rw [iterate_succ_apply] at h
    have s (z : ℤ) : Δ_[1] f (x-1+z) = (-Δ_[1] g) (y-z) := by
      simp only [Pi.neg_apply, fwdDiff]
      rw [show x-1+z+1 = x+z by ring,show x-1+z = x+(z-1) by ring,e,e,
        show y-(z-1) = y-z+1 by ring]
      ring
    have t := ih _ _ _ _ h s
    have u := Jstep h (x-1)
    rw [Jneg] at t
    rw [sub_add_cancel] at u
    have v := e 0
    simp only [add_zero,sub_zero] at v
    rw [Jrec,Jrec]
    omega
private noncomputable def binomPoly (m : ℕ) : Polynomial ℚ :=
  Polynomial.C ((m.factorial : ℚ)⁻¹) * ∏ j ∈ range m, (Polynomial.X - Polynomial.C (j : ℚ))

private lemma natDegree_binomPoly_le (m : ℕ) : (binomPoly m).natDegree ≤ m :=
  (Polynomial.natDegree_C_mul_le _ _).trans <|
    (Polynomial.natDegree_prod_le _ _).trans (by
      simp only [Polynomial.natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one, le_refl])

private lemma eval_binomPoly (m n : ℕ) : (binomPoly m).eval (n : ℚ) = (n.choose m : ℚ) := by
  unfold binomPoly
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  by_cases h : n < m
  · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero,
      prod_eq_zero (mem_range.mpr h) (sub_self _), mul_zero]
  · have hle : m ≤ n := not_lt.mp h
    have hprod : ∏ j ∈ range m, ((n : ℚ) - (j : ℚ)) = (n.descFactorial m : ℚ) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      refine prod_congr rfl fun j hj => ?_
      rw [Nat.cast_sub (le_trans (le_of_lt (mem_range.mp hj)) hle)]
    rw [hprod, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
      inv_mul_cancel_left₀ (by positivity : (m.factorial : ℚ) ≠ 0)]

private def g (k : ℕ) (x : ℤ) : ℤ := (x^2).toNat.choose k

private lemma vanishes {k d : ℕ} (hd : 2*k < d) : Δ_[1] ^[d] (g k) = 0 := by
  let P := (binomPoly k).comp (Polynomial.X^2)
  have he (x : ℤ) : P.eval (x : ℚ) = (g k x : ℚ) := by
    have w : ((x^2).toNat : ℚ) = (x : ℚ)^2 := by
      exact_mod_cast Int.toNat_of_nonneg (sq_nonneg x)
    simp only [P,Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X,← w,
      eval_binomPoly,g,Int.cast_natCast]
  have h : P.natDegree < d := by
    refine Polynomial.natDegree_comp_le.trans_lt ?_
    rw [Polynomial.natDegree_X_pow]
    have := natDegree_binomPoly_le k
    omega
  have e (i : ℕ) (x : ℤ) : Δ_[1] ^[i] P.eval (x : ℚ) = ((Δ_[1] ^[i] (g k) x : ℤ) : ℚ) := by
    induction i generalizing x with
    | zero => exact he x
    | succ i ih =>
      rw [iterate_succ_apply',iterate_succ_apply']
      simp only [fwdDiff, Int.cast_sub]
      rw [← ih,← ih]
      push_cast
      rfl
  funext x
  have t := e d x
  rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt h,Pi.zero_apply] at t
  exact_mod_cast t.symm

private noncomputable def F (n : ℕ) := (1+X : PowerSeries ℤ)^(n^2)

private lemma coeffD (i k n : ℕ) : coeff k (Δ_[1] ^[i] F n) = Δ_[1] ^[i] (g k) (n : ℤ) := by
  induction i generalizing n with
  | zero =>
    have a := Polynomial.coeff_X_add_one_pow ℤ (n^2) k
    rw [← Polynomial.coeff_coe, Polynomial.coe_pow,Polynomial.coe_add,Polynomial.coe_one,
      Polynomial.coe_X,add_comm] at a
    have w : ((n : ℤ)^2).toNat = n^2 := by rw [← Nat.cast_pow]; exact Int.toNat_natCast _
    simpa [F,g,w] using a
  | succ i ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    simp [fwdDiff,ih]

private noncomputable abbrev liftQ := PowerSeries.map (Int.castRingHom ℚ)

private def SumAt (B : PowerSeries ℚ) (f : ℕ → PowerSeries ℤ) (S : PowerSeries ℤ) : Prop :=
  ∀ k, HasSum (fun n : ℕ => ((coeff k (liftQ (f n) * B^(n+1)) : ℚ) : ℝ))
    ((coeff k (liftQ S) : ℚ) : ℝ)

-- Shifting the summand once cancels B against 1+A. The difference
-- therefore has a sum with integral coefficients again.
private lemma sumD {B : PowerSeries ℚ} {A S : PowerSeries ℤ} {f : ℕ → PowerSeries ℤ}
    (hB : B * liftQ (1+A) = 1) (h : SumAt B f S) :
    SumAt B (Δ_[1] f) (A*S - f 0) := by
  intro k
  let t (n : ℕ) := liftQ (f n) * B^(n+1)
  let P := liftQ (1+A)
  have e (n : ℕ) : P * t n = liftQ (f n) * B^n := by
    change P * (liftQ (f n) * B^(n+1)) = _
    rw [pow_succ,mul_comm P,← mul_assoc, mul_assoc _ B P,hB,mul_one]
  have u : HasSum (fun n => ((coeff k (P * t n) : ℚ) : ℝ))
      ((coeff k (P * liftQ S) : ℚ) : ℝ) := by
    simpa only [coeff_mul,Rat.cast_sum,Rat.cast_mul,t] using
      hasSum_sum fun a (_ : a ∈ antidiagonal k) => (h a.2).mul_left ((coeff a.1 P : ℚ) : ℝ)
  have b := ((hasSum_nat_add_iff' 1).mpr u).sub (h k)
  have v : liftQ (A*S - f 0) = P*liftQ S - liftQ (f 0) - liftQ S := by
    simp only [P,map_sub,map_mul,map_add,map_one]; ring
  rw [v]
  simpa only [sum_range_one,e,pow_zero,mul_one,t, fwdDiff, map_sub, sub_mul,
    Rat.cast_sub] using b

private noncomputable def remS (A : PowerSeries ℤ) (i : ℕ) :=
  i.rec (motive := fun _ => PowerSeries ℤ) 1 (fun j S => A*S - Δ_[1] ^[j] F 0)

private lemma rem_step (A : PowerSeries ℤ) (i : ℕ) :
    remS A (i+1) = A*remS A i - Δ_[1] ^[i] F 0 := rfl

private lemma zeroAt {B : PowerSeries ℚ} {S : PowerSeries ℤ} {d k : ℕ}
    (h : SumAt B (Δ_[1] ^[d] F) S) (hd : 2*k < d) : coeff k S = 0 := by
  have e (n : ℕ) : coeff k (liftQ (Δ_[1] ^[d] F n) * B^(n+1)) = 0 := by
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have : p.1 + p.2 = k := by simpa using hp
    rw [coeff_map, coeffD, vanishes (by omega : 2*p.1 < d), Pi.zero_apply,map_zero,zero_mul]
  have t := h k
  simp only [e,Rat.cast_zero] at t
  simpa [liftQ] using t.unique hasSum_zero

private lemma mult3 {A T : PowerSeries ℤ} {k : ℕ} (hA : coeff 0 A = 1)
    (hT : coeff 0 T = 0) (ih : ∀ j < k, 0 < j → 3 ∣ coeff j A) :
    3 ∣ coeff k (A*T) - coeff k T := by
  rw [← map_sub,← sub_one_mul,coeff_mul]
  refine Finset.dvd_sum fun p hp => ?_
  have : p.1 + p.2 = k := by simpa using hp
  by_cases u : p.2 = 0
  · simp [u,hT]
  by_cases v : p.1 = 0
  · rw [v,map_sub,hA,coeff_zero_one,sub_self,zero_mul]; exact dvd_zero _
  rw [map_sub,coeff_one,if_neg v,sub_zero]
  exact dvd_mul_of_dvd_left (ih _ (by omega) (by omega)) _

theorem OMA.solution : type_of% @OMA.S_oeis_a320949.main := by
  intro a ha B hB h
  let A := PowerSeries.mk a
  have eqA : liftQ (1 + A) = 1 + PowerSeries.mk (fun n => (a n : ℚ)) := by
    rw [map_add,map_one]
    congr 1
  have hb : B * liftQ (1 + A) = 1 := by rwa [eqA]
  have H (i : ℕ) : SumAt B (Δ_[1] ^[i] F) (remS A i) := by
    induction i with
    | zero =>
      intro j
      change HasSum (fun n : ℕ => ((coeff j (liftQ (F n) * B ^ (n+1)) : ℚ) : ℝ))
        ((coeff j (liftQ 1) : ℚ) : ℝ)
      by_cases e : j = 0 <;> simpa [F,liftQ,coeff_one,e] using h j
    | succ i ih =>
      rw [iterate_succ_apply',rem_step]
      exact sumD hb ih
  have ha0 : coeff 0 A = 1 := by simp [A,ha]
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have ih' : ∀ j < k, 0 < j → 3 ∣ coeff j A := by simpa [A] using ih
    have r (i : ℕ) : 3 ∣ coeff k (remS A (i+1)) + J (i+1) (g k) 0 - coeff k A := by
      induction i with
      | zero =>
        rw [rem_step, show remS A 0 = 1 from rfl,mul_one,map_sub,coeffD]
        simp [J]
      | succ i hi =>
        have t := mult3 ha0 (zeroAt (H (i+1)) (by omega : 2*0 < i+1)) ih'
        rw [rem_step,map_sub,coeffD,Nat.cast_zero]
        unfold J at hi ⊢
        rw [sum_range_succ]
        omega
    have s := r (2*k)
    rw [zeroAt (H _) (by omega : 2*k < 2*k+1)] at s
    have m := mirror (2*k+1) (g k) (g k) 0 0 (vanishes (by omega)) (by intro z; simp [g])
    rw [show g k 0 = 0 by simp [g,Nat.choose_eq_zero_of_lt hk]] at m
    have e : coeff k A = a k := coeff_mk _ _
    omega
