import OMAStatements.S_oeis_a230961

open OMA.S_oeis_a230961 PowerSeries
noncomputable section

-- The uncontracted continued fraction has partial denominators 4k+2.
private def b (k m : ℕ) : ℚ :=
  (-1)^m * ((m+k).factorial : ℚ) / (4^m * m.factorial * (2*(m+k)).factorial)
private def F (k : ℕ) := mk fun n => if n%2=0 then b k (n/2) else 0

private lemma ratio (k m : ℕ) :
    b k m = (4*((k:ℚ)+m)+2)*b (k+1) m := by
  unfold b
  rw [show m+(k+1)=m+k+1 by omega,show 2*(m+k+1)=2*(m+k)+2 by omega]
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  field_simp
  ring

private lemma nextB (k m : ℕ) : b (k+1) m = -(4*((m:ℚ)+1))*b k (m+1) := by
  unfold b
  rw [show m+(k+1)=m+1+k by omega,pow_succ,pow_succ,Nat.factorial_succ m]
  push_cast
  field_simp

private lemma step (k : ℕ) :
    F k = C (4*(k:ℚ)+2)*F (k+1) - X^2*F (k+2) := by
  ext n
  rw [map_sub,coeff_C_mul,coeff_X_pow_mul']
  by_cases hn : n % 2 = 0
  · obtain ⟨m,rfl⟩ : ∃ m,n=2*m := ⟨n/2,by omega⟩
    cases m with
    | zero => simp [F,ratio k 0]
    | succ m =>
      rw [if_pos (by omega),show 2*(m+1)-2=2*m by omega]
      simp [F]
      rw [ratio k (m+1),nextB (k+1) m]
      push_cast
      ring
  split
  · simp [F,hn,show (n-2)%2 ≠ 0 by omega]
  simp [F,hn]

private def A (k : ℕ) := F (2*k+1)
private def T (k : ℕ) :=
  C (4*(k:ℚ)+3)*(C (8*(k:ℚ)-2)*F (2*k)-X^2*A k)
private lemma more (k : ℕ) : T (k+1) = C (4*(k:ℚ)+7)*A k := by
  unfold T A
  rw [show 2*(k+1)=2*k+2 by omega,step (2*k+1)]
  push_cast
  ring_nf

private lemma contracted (k : ℕ) :
    T k = (C (2*(4*(k:ℚ)+1))*(C (32*(k:ℚ)^2+16*(k:ℚ)-6)-X^2))*A k -
      C (4*(k:ℚ)-1)*X^4*A (k+1) := by
  have h := step (2*k)
  have g := step (2*k+1)
  unfold T A
  rw [show 2*(k+1)=2*k+2 by omega]
  simp only [map_mul,map_pow,map_add,map_sub,map_ofNat,map_one,Nat.cast_mul,
    Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,map_natCast] at h g ⊢
  linear_combination (4*(k:ℚ⟦X⟧)+3)*(8*k-2)*h + (4*(k:ℚ⟦X⟧)-1)*X^2*g

-- The cross-multiplication error gains four powers of X per level.
private lemma exactCF (Q : ℕ → ℚ⟦X⟧) (h : IsCF230961 Q) : Q 0*A 0 = T 0 := by
  have v (m k : ℕ) : X^m ∣ Q k*A k - T k := by
    induction m generalizing k with
    | zero => simp
    | succ m ih =>
      have u : IsUnit (Q (k+1)) := by
        rw [isUnit_iff_constantCoeff,← coeff_zero_eq_constantCoeff_apply,(h _).1,isUnit_iff_ne_zero]
        push_cast
        apply mul_ne_zero (by positivity)
        nlinarith [Nat.cast_nonneg (α:=ℚ) k]
      apply u.dvd_mul_left.mp
      have e : Q (k+1)*(Q k*A k - T k) = C (4*(k:ℚ)-1)*X^4*(Q (k+1)*A (k+1)-T (k+1)) := by
        have z := (h k).2
        rw [map_mul C (4*(k:ℚ)-1)] at z
        rw [more]
        linear_combination A k*z - Q (k+1)*contracted k
      obtain ⟨r,a⟩ := ih (k+1)
      rw [e,a,pow_succ X m]
      exact ⟨C (4*(k:ℚ)-1)*X^3*r,by ring⟩
  ext n
  exact sub_eq_zero.mp (by rw [← map_sub]; exact X_pow_dvd_iff.mp (v (n+1) 0) n (by omega))

private def c := rescale (1/2:ℚ) cosPS
private def s := rescale (1/2:ℚ) sinPS

private lemma f0 : F 0 = c := by
  ext n
  rw [c,coeff_rescale,cosPS,F,coeff_mk,coeff_mk]
  split
  · obtain ⟨m,rfl⟩ : ∃ m,n=2*m := ⟨n/2,by omega⟩
    simp [b,pow_mul]
    field_simp
    ring
  simp

private lemma f1 : X*F 1 = s := by
  ext n
  rw [s,coeff_rescale,sinPS,coeff_mk]
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul,F,coeff_mk]
    by_cases e : n%2=0
    · obtain ⟨m,rfl⟩ : ∃ m,n=2*m := ⟨n/2,by omega⟩
      rw [if_pos (by omega),if_pos (by omega),show (2*m+1)/2=m by omega,show 2*m/2=m by omega,b,
        show 2*(m+1)=2*m+2 by omega,Nat.factorial_succ m,Nat.factorial_succ (2*m+1),pow_succ,pow_mul,
        show (1/2:ℚ)^2=1/4 by norm_num,div_pow,one_pow]
      push_cast
      field_simp
      ring
    simp [e,show (n+1)%2≠1 by omega]

private lemma deriv_cosPS : PowerSeries.derivative ℚ cosPS = -sinPS := by
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_derivative, map_neg]
  simp only [cosPS, sinPS, PowerSeries.coeff_mk]
  by_cases h : n % 2 = 1
  · have h1 : (n + 1) % 2 = 0 := by omega
    have hd : (n + 1) / 2 = n / 2 + 1 := by omega
    simp only [h, h1, if_true, hd, pow_succ, Nat.factorial_succ]
    have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
    have hfn : ((Nat.factorial n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    push_cast; field_simp [hn1, hfn]
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    simp [h, h1]

private lemma deriv_sinPS : PowerSeries.derivative ℚ sinPS = cosPS := by
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_derivative]
  simp only [cosPS, sinPS, PowerSeries.coeff_mk]
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 = 1 := by omega
    have hd : (n + 1) / 2 = n / 2 := by omega
    simp only [h, h1, if_true, hd, Nat.factorial_succ]
    have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
    have hfn : ((Nat.factorial n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    push_cast; field_simp [hn1, hfn]
  · have h1 : (n + 1) % 2 ≠ 1 := by omega
    simp [h, h1]

private lemma deriv_rescale (a : ℚ) (f : PowerSeries ℚ) :
    PowerSeries.derivative ℚ (PowerSeries.rescale a f) =
      C a * PowerSeries.rescale a (PowerSeries.derivative ℚ f) := by
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
      PowerSeries.coeff_rescale, PowerSeries.coeff_derivative, pow_succ]
  ring


-- The two errors in the half-angle identities satisfy a homogeneous
-- first-order system and both have zero constant coefficient.
private lemma half : (1+sinPS)*(c-s)=cosPS*(c+s) := by
  let U := (1+sinPS)*(c-s)-cosPS*(c+s)
  let V := cosPS*(c-s)-(1-sinPS)*(c+s)
  have dc : derivative ℚ c = -C (1/2:ℚ)*s := by
    rw [c,deriv_rescale,deriv_cosPS,map_neg,neg_mul,mul_neg];rfl
  have ds : derivative ℚ s = C (1/2:ℚ)*c := by rw [s,deriv_rescale,deriv_sinPS];rfl
  have k : 1-2*C (1/2:ℚ) = 0 := by rw [show (2:ℚ⟦X⟧)=C (2:ℚ) by rw [map_ofNat],← map_mul];norm_num
  have a : derivative ℚ U = C (1/2:ℚ)*V := by
    simp only [U,V,map_sub,map_add,Derivation.leibniz,smul_eq_mul,Derivation.map_one_eq_zero,
      deriv_cosPS,deriv_sinPS,dc,ds]
    linear_combination (cosPS*(c-s)+sinPS*(c+s))*k
  have b : derivative ℚ V = -(C (1/2:ℚ)*U) := by
    simp only [U,V,map_sub,Derivation.leibniz,smul_eq_mul,Derivation.map_one_eq_zero,
      deriv_cosPS,deriv_sinPS,dc,ds,map_add]
    linear_combination (cosPS*(c+s)-sinPS*(c-s))*k
  have e (n : ℕ) : coeff n U = 0 ∧ coeff n V = 0 := by
    induction n with
    | zero =>
      have z : constantCoeff s=0 := by rw [← coeff_zero_eq_constantCoeff_apply,s,coeff_rescale];simp [sinPS]
      simp [U,V,z,cosPS,sinPS]
    | succ n ih =>
      have t := congrArg (coeff n) a
      have r := congrArg (coeff n) b
      rw [coeff_derivative,coeff_C_mul,ih.2,mul_zero] at t
      rw [coeff_derivative,map_neg,coeff_C_mul,ih.1,mul_zero,neg_zero] at r
      exact ⟨(mul_eq_zero.mp t).resolve_right (by positivity),(mul_eq_zero.mp r).resolve_right (by positivity)⟩
  exact sub_eq_zero.mp (show U=0 from PowerSeries.ext fun n => by rw [(e n).1,map_zero])

theorem OMA.solution : type_of% @OMA.S_oeis_a230961.main := by
  intro Q E h r
  have a := exactCF Q h
  simp only [A,T,map_ofNat,Nat.cast_zero,mul_zero,zero_add,zero_sub,map_neg,f0] at a
  have u : (Q 0 + 3*X^2)*s + 6*X*c = 0 := by
    rw [← f1]
    linear_combination X*a
  have s0 : s ≠ 0 := by
    intro e
    have := congrArg (coeff 1) e
    norm_num [s,coeff_rescale,sinPS] at this
  have c0 : cosPS ≠ 0 := by
    intro e
    have := congrArg (coeff 0) e
    simp [cosPS] at this
  apply mul_left_cancel₀ (mul_ne_zero s0 c0)
  simp only [map_ofNat]
  linear_combination s*(Q 0+6*X+3*X^2)*r + (1+sinPS-cosPS)*u - 6*X*half

end
