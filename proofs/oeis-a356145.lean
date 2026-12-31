import OMAStatements.S_oeis_a356145

open OMA.S_oeis_a356145 PowerSeries
noncomputable section
variable {K : Type} [CommRing K] [Algebra ℚ K]

private lemma u (n : ℕ) : IsUnit ((n:K)+1) := by
  simpa using (isUnit_iff_ne_zero.mpr (by positivity : (n:ℚ)+1 ≠ 0)).map (algebraMap ℚ K)
private lemma invFac_mul_fac (n : ℕ) :
    (Nat.factorial n : K) * invFac n = 1 := by
  unfold invFac
  rw [← map_natCast (algebraMap ℚ K), ← map_mul]
  have hne : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [mul_inv_cancel₀ hne, map_one]

private lemma invFac_succ_mul (n : ℕ) :
    invFac (n + 1) * ((n : K) + 1) = invFac n := by
  unfold invFac
  have h1 : ((n : K) + 1) = algebraMap ℚ K ((n : ℚ) + 1) := by simp
  rw [h1, ← map_mul]
  congr 1
  rw [Nat.factorial_succ]
  have hfac : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hfac, hn1]

private lemma choose_mul_invFac (n j : ℕ) (hj : j ≤ n) :
    (Nat.choose n j : K) * invFac n = invFac j * invFac (n - j) := by
  have hq : (Nat.choose n j : ℚ) * (Nat.factorial n : ℚ)⁻¹ =
      (Nat.factorial j : ℚ)⁻¹ * (Nat.factorial (n - j) : ℚ)⁻¹ := by
    have hch : (Nat.choose n j : ℚ) * (Nat.factorial j : ℚ) * (Nat.factorial (n - j) : ℚ) =
        (Nat.factorial n : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
    have hfn : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hfj : (Nat.factorial j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hfnj : (Nat.factorial (n - j) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
    field_simp [hfn, hfj, hfnj]
    linarith
  unfold invFac
  rw [← map_natCast (algebraMap ℚ K), ← map_mul, ← map_mul, hq]

private lemma A_eq_X_mul_U (a : ℕ → K) :
    A_series a = X * U_series a := by
  apply ext; intro n
  cases n with
  | zero => simp [A_series]
  | succ m => simp [A_series, U_series, coeff_succ_X_mul]

private lemma U_mul_xDivA (a : ℕ → K) (ha : a 0 = 1) :
    U_series a * xDivA a ha = 1 :=
  ((isUnit_iff_constantCoeff (φ := U_series a)).mpr (by
    unfold U_series
    rw [constantCoeff_mk, invFac, Nat.factorial_one, Nat.cast_one, inv_one,
      map_one, one_mul, ha]
    exact isUnit_one)).mul_val_inv

private lemma derivative_A_series (a : ℕ → K) :
    derivative K (A_series a) = mk fun n => invFac n * a n := by
  apply ext; intro n
  rw [coeff_derivative, A_series, coeff_mk, coeff_mk]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  rw [mul_right_comm, invFac_succ_mul]


private def F (a : ℕ → K) (k : ℕ) := A_series fun j => kurkovR a (j+1) k

private lemma fc (a : ℕ → K) (k n : ℕ) :
    coeff n (F a k)=invFac n*kurkovR a n k := by
  cases n <;> simp [F,A_series,kurkovR]

private lemma df (a : ℕ → K) (k n : ℕ) :
    coeff n (derivative K (F a k))=invFac n*kurkovR a (n+1) k := by
  rw [F,derivative_A_series,coeff_mk]

-- Kurkov's recursion expressed as a differential system.
private lemma equation (a : ℕ → K) (k : ℕ) :
    derivative K (F a k)*(1+F a 1) = C (a k)+F a (k+1) := by
  ext n
  rw [mul_add,mul_one,map_add,df,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ,map_add,coeff_C,fc]
  simp only [df,fc,Nat.sub_self,kurkovR.eq_1,mul_zero,add_zero]
  cases n with
  | zero => simp [invFac,kurkovR]
  | succ n =>
    rw [kurkovR, Fin.sum_univ_eq_sum_range
      (fun j => ((n+1).choose j:K)*kurkovR a (j+1) k*kurkovR a (n+1-j) 1)]
    rw [if_neg (by omega),zero_add,mul_sub,sub_add_eq_add_sub,sub_eq_iff_eq_add,add_right_inj]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have e := choose_mul_invFac (K:=K) (n+1) j (by have := Finset.mem_range.mp hj;omega)
    linear_combination -(kurkovR a (j+1) k*kurkovR a (n+1-j) 1)*e

private lemma sub (a : ℕ → K) : HasSubst (A_series a) :=
  HasSubst.of_constantCoeff_zero' (by simp [A_series])
private abbrev compA (a : ℕ → K) := substAlgHom (R:=K) (sub a)
private def H (a : ℕ → K) (k : ℕ) := A_series fun i => a (i+k)
private def err (a : ℕ → K) (k : ℕ) := compA a (F a k)-H a k

private lemma h1 (a : ℕ → K) (ha : a 0=1) : derivative K (A_series a) = 1+H a 1 := by
  ext n
  rw [derivative_A_series]
  cases n <;> simp [H,A_series,invFac,ha]

private lemma hd (a : ℕ → K) (k : ℕ) : derivative K (H a k) = C (a k) + H a (k+1) := by
  ext n
  rw [H,derivative_A_series]
  cases n <;> simp [H,A_series,invFac,add_assoc,add_comm]

private lemma diff (a : ℕ → K) (ha : a 0=1) (k : ℕ) :
    derivative K (err a k) = err a (k+1) - compA a (derivative K (F a k))*err a 1 := by
  have e := congrArg (compA a) (equation a k)
  rw [map_mul,map_add,map_one,map_add,show compA a (C (a k))=C (a k) from (compA a).commutes _] at e
  have d : derivative K (compA a (F a k)) =
      compA a (derivative K (F a k)) * derivative K (A_series a) := by
    rw [compA,coe_substAlgHom,derivative_subst (sub a)]
  rw [err,map_sub,d,h1 a ha,hd,err,err]
  linear_combination e

private lemma exactF (a : ℕ → K) (ha : a 0=1) (k : ℕ) : compA a (F a k) = H a k := by
  suffices h : ∀ n k, coeff n (err a k) = 0 from
    sub_eq_zero.mp (PowerSeries.ext fun n => (h n k).trans (map_zero _).symm)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro j
    cases n with
    | zero =>
      rw [err,map_sub,F,A_eq_X_mul_U,map_mul,compA,substAlgHom_X]
      simp [H,A_series]
    | succ n =>
      have e := congrArg (coeff n) (diff a ha j)
      rw [coeff_derivative,map_sub,ih n (by omega),coeff_mul,Finset.sum_eq_zero,sub_zero] at e
      · exact (u (K:=K) n).mul_left_inj.mp (by rw [e,zero_mul])
      · intro p hp
        have ht : p.1+p.2 = n := by simpa using hp
        rw [ih p.2 (by omega),mul_zero]

-- Coefficient change of variables for P = X Q, with V inverse to Q.
private lemma vanish {P Q V : PowerSeries K} (e : P=X*Q) (v : Q*V=1) (n : ℕ) :
    coeff (n+1) (derivative K P*V^(n+2))=0 := by
  have h := congrArg (derivative K) v
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.map_one_eq_zero] at h
  have d : derivative K V = -V^2*derivative K Q := by
    linear_combination V*h - derivative K V*v
  have b : derivative K (V^(n+1)) =
      -C ((n:K)+1)*(derivative K Q*V^(n+2)) := by
    rw [Derivation.leibniz_pow,d]
    simp only [smul_eq_mul,Nat.add_sub_cancel,map_add,map_one,map_natCast,pow_succ]
    ring
  have z := congrArg (coeff n) b
  rw [coeff_derivative,neg_mul,map_neg,coeff_C_mul] at z
  have a : derivative K P*V^(n+2)=V^(n+1)+X*(derivative K Q*V^(n+2)) := by
    rw [e,Derivation.leibniz,derivative_X,smul_eq_mul,smul_eq_mul,pow_succ V (n+1)]
    linear_combination V^(n+1)*v
  rw [a,map_add,coeff_succ_X_mul]
  apply (u (K:=K) n).mul_left_inj.mp
  linear_combination z

private lemma changeVar {P Q V : PowerSeries K} (s : HasSubst P) (e : P=X*Q) (v : Q*V=1)
    (n : ℕ) (Y : PowerSeries K) :
    coeff n (substAlgHom s Y * (derivative K P * V^(n+1))) = coeff n Y := by
  have c (z : K) : substAlgHom s (C z) = C z := (substAlgHom s).commutes z
  induction n generalizing Y
  all_goals
    obtain ⟨T,r⟩ := X_dvd_iff.mpr (show constantCoeff (Y-C (constantCoeff Y))=0 by simp)
    rw [sub_eq_iff_eq_add.mp r,map_add,map_mul (substAlgHom s),substAlgHom_X,c,add_mul,map_add,map_add,coeff_C_mul]
  · have h := congrArg constantCoeff v
    rw [map_mul,map_one] at h
    simp [e,Derivation.leibniz,smul_eq_mul,h]
  rename_i n ih
  rw [vanish e v,mul_zero,add_zero,coeff_succ_X_mul,coeff_C,if_neg (by omega),add_zero,
    show P*substAlgHom s T*(derivative K P*V^(n+1+1)) =
      X*(substAlgHom s T*(derivative K P*V^(n+1))) by
        rw (occs:=.pos [1]) [e]
        rw [pow_succ V (n+1)]
        linear_combination X*substAlgHom s T*derivative K P*V^(n+1)*v,
    coeff_succ_X_mul,ih]

private lemma bell (a : ℕ → K) (n k : ℕ) :
    (n.factorial:K)*coeff n (compA a (F a k)) =
      ∑ j ∈ Finset.range n, bellS a n (j+1)*kurkovR a (j+1) k := by
  rw [compA,coe_substAlgHom,coeff_subst' (sub a)]
  simp only [smul_eq_mul]
  rw [finsum_eq_sum_of_support_subset _ (s:=Finset.range (n+1)),Finset.sum_range_succ']
  · simp only [fc,kurkovR.eq_1,mul_zero,zero_mul,add_zero,Finset.mul_sum,bellS]
    apply Finset.sum_congr rfl
    intros
    ring
  · intro i hi
    change coeff i (F a k)*coeff n (A_series a ^ i) ≠ 0 at hi
    simp only [Finset.mem_coe,Finset.mem_range]
    by_contra! h
    simp [A_eq_X_mul_U,mul_pow,coeff_X_pow_mul',show ¬ i ≤ n by omega] at hi

theorem OMA.solution : type_of% @OMA.S_oeis_a356145.main := by
  intro K _ _ a ha
  constructor
  · intro n k hn _
    rw [← bell,exactF _ ha,H,A_series,coeff_mk,if_neg (by omega),← mul_assoc,
      invFac_mul_fac,one_mul,show n-1+k=n+k-1 by omega]
  · rintro (_|n) h
    · omega
    have e : derivative K (derivative K (A_series a)) =
        compA a (derivative K (F a 1))*derivative K (A_series a) := by
      rw (occs:=.pos [1]) [h1 a ha]
      rw [map_add,Derivation.map_one_eq_zero,zero_add,← exactF a ha 1,
        compA,coe_substAlgHom,derivative_subst (sub a)]
    rw [invEulerian,Nat.add_sub_cancel,e,mul_assoc]
    exact (show (n.factorial:K)*coeff n (compA a (derivative K (F a 1))*
        (derivative K (A_series a)*xDivA a ha^(n+1))) = kurkovR a (n+1) 1 by
      rw [compA,changeVar (sub a) (A_eq_X_mul_U a) (U_mul_xDivA a ha),df,← mul_assoc,
        invFac_mul_fac,one_mul]).symm

end
