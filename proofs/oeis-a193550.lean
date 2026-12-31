import OMAStatements.S_oeis_a193550

-- Source: https://oeis.org/A193550 (Paul D. Hanna)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/41768
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7e54daa468e9a06d8d26b3627efd4d5af979854/proofs/oeis-a193550.lean

open OMA.S_oeis_a193550 PowerSeries
noncomputable section
private abbrev Z := PowerSeries ℤ
private abbrev r := PowerSeries.map (Int.castRingHom ℚ)

private lemma mul_invOne (f : PowerSeries ℚ) (hf : constantCoeff f = 1) :
    f * invOne f = 1 := by
  ext n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  cases n with
  | zero => simp [invOne,invOneCoeffs,hf]
  | succ n =>
    rw [Finset.sum_range_succ',coeff_one,if_neg (by omega),Nat.sub_zero,
      coeff_zero_eq_constantCoeff,hf,one_mul]
    simp only [invOne,coeff_mk,invOneCoeffs,Nat.succ_sub_succ]
    rw [Fin.sum_univ_eq_sum_range (fun k => coeff (k+1) f * invOneCoeffs f (n-k))]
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

/-- All differences of tails acquire another factor of X. Multiplication
by the explicit inverse closes the factored identity directly. -/
private lemma approx (d k : ℕ) : (X:PowerSeries ℚ)^(d+1) ∣ r (T k)-cfTail d k := by
  induction d generalizing k with
  | zero =>
    rw [cfTail,pow_one,X_dvd_iff,map_sub,←coeff_zero_eq_constantCoeff_apply,r,coeff_map]
    simp [ct]
  | succ d ih =>
    let f := cfTail d (k+1)
    let b : ℚ := ((2*k+1:ℕ):ℚ)^2
    let D := 1-C b*X*(1+f)
    have h := mul_invOne D (by simp [D])
    have e := congrArg r (step k)
    simp only [r,map_sub,map_add,map_one,map_mul,map_X,map_C,Int.coe_castRingHom,w] at e
    push_cast at e
    obtain ⟨a,ha⟩ := ih (k+1)
    change _ ∣ r (T k) - (1-C b*X*f)*invOne D
    refine ⟨C b*(r (T k)-1)*a*invOne D,?_⟩
    rw [pow_succ X (d+1)]
    change r (T (k+1))-f=X^(d+1)*a at ha
    have eb : b=(2*(k:ℚ)+1)^2 := by unfold b;push_cast;rfl
    rw [← eb] at e
    change (1-C b*X*(1+f))*invOne D=1 at h
    linear_combination invOne D * e - r (T k)*h + C b*X*(r (T k)-1)*invOne D*ha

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

/-- Normalize by the unit F. With u = H/F² the Catalan series at −u
solves the reduced equation for the correction. -/
private lemma solve (F H : Z) (hf : constantCoeff F=1) (hh : constantCoeff H=0) :
    ∃ Y : Z, Y*(F+Y)=H := by
  let J := Ring.inverse F
  have h : F*J=1 := Ring.mul_inverse_cancel _ (isUnit_iff_constantCoeff.mpr (by rw [hf];simp))
  let u := -(H*J^2)
  have hz : HasSubst u := HasSubst.of_constantCoeff_zero' (by simp [u,hh])
  let q : Z →ₐ[ℤ] Z := substAlgHom hz
  let s := q.toRingHom.comp (PowerSeries.map (Nat.castRingHom ℤ))
  have e := congrArg s catalanSeries_sq_mul_X_add_one
  have sx : s X=u := by
    change q (PowerSeries.map _ X)=u
    rw [PowerSeries.map_X]
    exact substAlgHom_X hz
  rw [map_add,map_mul,map_pow,map_one,sx] at e
  refine ⟨H*J*s catalanSeries,?_⟩
  dsimp [u] at e
  linear_combination H * s catalanSeries * h - H * e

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
