import OMAStatements.S_oeis_a193550

open OMA.S_oeis_a193550 PowerSeries
noncomputable section
private abbrev Z := PowerSeries ℤ
private abbrev r := PowerSeries.map (Int.castRingHom ℚ)

private lemma coeff_zero_invOne (f : PowerSeries ℚ) : PowerSeries.coeff 0 (invOne f) = 1 := by
  simp [invOne, invOneCoeffs]

private lemma mul_invOne (f : PowerSeries ℚ) (hf0 : PowerSeries.coeff 0 f = 1) :
    f * invOne f = 1 := by
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a f * PowerSeries.coeff b (invOne f))]
  cases n with
  | zero => simp [hf0, coeff_zero_invOne]
  | succ n =>
      rw [if_neg (by omega), Finset.sum_range_succ', Nat.sub_zero, hf0, one_mul]
      simp only [invOne, PowerSeries.coeff_mk, invOneCoeffs]
      rw [Fin.sum_univ_eq_sum_range (fun k => PowerSeries.coeff (k + 1) f * invOneCoeffs f (n - k))]
      simp only [Nat.succ_sub_succ]
      ring
-- Work with the integer tails, solving their equations one degree at a time.
private def w (k : ℕ) := ((2:ℤ)*k+1)^2

private def t : ℕ → ℕ → ℤ
  | 0, _ => 1
  | n+1,k => w k*(t n k+∑ i : Fin n, t (i.val+1) k * t (n-(i.val+1)) (k+1))
termination_by n _ => n
decreasing_by all_goals omega

private def T (k : ℕ) : Z := mk fun n => t n k
private lemma ct (k : ℕ) : constantCoeff (T k)=1 := by simp [T,t]
private lemma step (k : ℕ) : T k - 1 = X*(C (w k)*(T k + (T k - 1)*T (k+1))) := by
  ext n
  cases n with
  | zero => simp [ct]
  | succ n =>
    rw [map_sub,coeff_one,if_neg (by omega),sub_zero,coeff_succ_X_mul,coeff_C_mul,map_add,
      coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ']
    simp only [map_sub,coeff_one,T,coeff_mk,Nat.succ_ne_zero,↓reduceIte,sub_zero]
    rw [t.eq_2, Fin.sum_univ_eq_sum_range (fun i => t (i+1) k * t (n-(i+1)) (k+1))]
    simp [t.eq_1]

private lemma approx (d k : ℕ) : (X:PowerSeries ℚ)^(d+1) ∣ r (T k)-cfTail d k := by
  induction d generalizing k with
  | zero =>
    rw [cfTail,pow_one,X_dvd_iff]
    rw [map_sub,← coeff_zero_eq_constantCoeff_apply,r,coeff_map,coeff_zero_eq_constantCoeff_apply,ct,map_one,map_one,sub_self]
  | succ d ih =>
    let f := cfTail d (k+1)
    let b : ℚ := ((2*k+1:ℕ):ℚ)^2
    let D := 1-C b*X*(1+f)
    have h0 : constantCoeff D=1 := by simp [D]
    have hi := mul_invOne D (by simpa using h0)
    have e := congrArg r (step k)
    simp only [map_sub,map_add,map_one,map_mul,r,PowerSeries.map_X,PowerSeries.map_C,
      Int.coe_castRingHom,w] at e
    push_cast at e
    change _ ∣ r (T k) - (1-C b*X*f)*invOne D
    apply (isUnit_iff_constantCoeff.mpr (h0.symm ▸ isUnit_one : IsUnit (constantCoeff D))).dvd_mul_left.mp
    obtain ⟨a,ha⟩ := ih (k+1)
    refine ⟨C b*(r (T k)-1)*a,?_⟩
    rw [mul_sub, mul_left_comm D,hi,mul_one,pow_succ X (d+1)]
    have eb : b=(2*(k:ℚ)+1)^2 := by unfold b;push_cast;rfl
    change r (T (k+1))-f=X^(d+1)*a at ha
    unfold D
    rw [eb]
    unfold r at *
    linear_combination e + C ((2*(k:ℚ)+1)^2)*X*(PowerSeries.map (Int.castRingHom ℚ) (T k)-1)*ha

-- All odd squares are 1 modulo 4. Consequently all tails agree modulo 4.
private lemma congruent (n k j : ℕ) : (t n k : ZMod 4)=t n j := by
  have odd (i : ℕ) : (w i : ZMod 4)=1 := by
    have h : ∀ x : ZMod 4, (2*x+1)^2=1 := by decide
    unfold w
    push_cast
    exact h _
  induction n using Nat.strong_induction_on generalizing j k with
  | h n ih =>
    cases n with
    | zero => simp [t]
    | succ n =>
      rw [t.eq_2,t.eq_2,Int.cast_mul,Int.cast_mul,odd,odd,Int.cast_add,Int.cast_add,
        ih n (by omega) k j,Int.cast_sum,Int.cast_sum]
      congr 2
      apply Finset.sum_congr rfl
      intro i _
      rw [Int.cast_mul,Int.cast_mul,ih (i.val+1) (by omega) k j,
        ih (n-(i.val+1)) (by omega) (k+1) (j+1)]

private lemma delta : ∃ A : Z, T 1 - T 0 = 4*A := by
  have H (n : ℕ) : (4:ℤ) ∣ t n 1-t n 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
    rw [Int.cast_sub,congruent n 1 0,sub_self]
  choose a ha using H
  refine ⟨mk a,?_⟩
  ext n
  change coeff n (T 1-T 0)=coeff n (C (4:ℤ)*mk a)
  simpa only [T,map_sub,coeff_mk,coeff_C_mul] using ha n

-- Solve Y*(F+Y)=H by triangular recursion when F(0)=1 and H(0)=0.
private def y (F H : Z) : ℕ → ℤ
  | 0 => 0
  | n+1 => coeff (n+1) H - ∑ i : Fin n, y F H (i.val+1) *
        (coeff (n-i.val) F + y F H (n-i.val))
termination_by n => n
decreasing_by all_goals omega

private lemma solve (F H : Z) (hf : constantCoeff F=1) (hh : constantCoeff H=0) :
    ∃ Y : Z, Y*(F+Y)=H := by
  refine ⟨mk (y F H),?_⟩
  ext n
  cases n with
  | zero => simp [y,hh]
  | succ n =>
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ',
      Finset.sum_range_succ]
    simp only [map_add,coeff_mk,Nat.succ_sub_succ,Nat.sub_self,y.eq_1,
      coeff_zero_eq_constantCoeff,hf,zero_mul,add_zero,mul_one]
    rw [y.eq_2,Fin.sum_univ_eq_sum_range (fun i => y F H (i+1)*
      (coeff (n-i) F + y F H (n-i)))]
    ring
theorem OMA.solution : type_of% @OMA.S_oeis_a193550.main := by
  obtain ⟨A,hA⟩ := delta
  obtain ⟨Y,hY⟩ := solve (T 0) ((T 0-1)*A) (ct _) (by simp [ct])
  have s := step 0
  rw [show w 0=1 by norm_num [w],map_one,one_mul] at s
  have e : (X:Z)*(T 0+2*Y)^2=T 0-1 := by
    linear_combination 4*X*hY - s - X*(T 0-1)*hA
  have h : r (T 0)=a193550 := by
    ext n
    rw [a193550,coeff_mk,← sub_eq_zero,← map_sub]
    exact X_pow_dvd_iff.mp (approx n 0) n (by omega)
  refine ⟨T 0+2*Y,?_⟩
  rw [← h]
  simpa only [r,map_mul,map_pow,map_sub,map_one,PowerSeries.map_X] using congrArg r e

end
