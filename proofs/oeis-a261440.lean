import OMAStatements.S_oeis_a261440

open OMA.S_oeis_a261440 PowerSeries Finset

noncomputable section
private abbrev S := ℚ⟦X⟧
private abbrev D := derivative ℚ
private def T : S := 1+X+X^2

-- The k-th iterate is independent of the seed below degree k.
private lemma fixedPoint (n : ℕ) : ∃! P, Native n P := by
  let f (p : S) := 1+X*p^n+X^2*p^(2*n)
  have step {p q : S} {k : ℕ} (h : X^k ∣ p-q) : X^(k+1) ∣ f p-f q := by
    rw [show f p-f q = X*((p^n-q^n)+X*(p^(2*n)-q^(2*n))) by unfold f;ring,pow_succ']
    exact mul_dvd_mul_left _ (dvd_add (h.trans (sub_dvd_pow_sub_pow _ _ _))
      (dvd_mul_of_dvd_right (h.trans (sub_dvd_pow_sub_pow _ _ _)) _))
  have st (k : ℕ) (p q : S) : X^k ∣ f^[k] p-f^[k] q := by
    induction k with
    | zero => simp
    | succ k ih => simpa only [Function.iterate_succ_apply'] using step ih
  let p : S := PowerSeries.mk fun i => coeff i (f^[i+1] 0)
  have appr (k : ℕ) (q : S) : X^k ∣ p-f^[k] q := by
    rw [X_pow_dvd_iff]
    intro i hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ k by omega)
    rw [map_sub,show coeff i p = _ from coeff_mk _ _,Function.iterate_add_apply f (i+1) j,← map_sub]
    exact X_pow_dvd_iff.mp (st (i+1) _ _) i (by omega)
  refine ⟨p,?_,fun q h => ?_⟩
  · change p = f p
    ext k
    have s := step (appr k 0)
    have u := appr (k+1) 0
    rw [Function.iterate_succ_apply'] at u
    have e := X_pow_dvd_iff.mp (dvd_sub u s) k (by omega)
    simpa [sub_eq_zero] using e
  change q = f q at h
  ext k
  have t := appr (k+1) q
  rw [Function.iterate_fixed h.symm] at t
  exact (sub_eq_zero.mp (by simpa only [map_sub] using X_pow_dvd_iff.mp t k (by omega))).symm

private lemma tri (N k : ℕ) : coeff k (T^N) = signedSum N k := by
  have b (m r : ℕ) : coeff r ((1+X:S)^m) = (m.choose r : ℚ) := by
    rw [show (1+X:S)^m = (((1:Polynomial ℚ)+Polynomial.X)^m).toPowerSeries by simp,
      Polynomial.coeff_coe,Polynomial.coeff_one_add_X_pow]
  rw [show T=(-X)+(1+X)^2 by unfold T;ring,add_pow,map_sum,signedSum]
  let f (j : ℕ) := (-1:ℚ)^j*(N.choose j : ℚ)*((2*N-2*j).choose (k-j):ℚ)
  have e (j : ℕ) :
      coeff k ((-X:S)^j*((1+X)^2)^(N-j)*(N.choose j:S)) = if j ≤ k then f j else 0 := by
    rw [show (-X:S)^j*((1+X)^2)^(N-j)*(N.choose j:S) =
      X^j*(C ((-1:ℚ)^j*(N.choose j:ℚ))*(1+X)^(2*N-2*j)) by
        rw [← Nat.mul_sub,pow_mul,neg_pow];simp;ring,
      coeff_X_pow_mul',coeff_C_mul,b]
  simp_rw [e]
  rw [← sum_filter,show (range (N+1)).filter (· ≤ k) = (range (k+1)).filter (· ≤ N) by
    ext; simp only [mem_filter,mem_range];omega]
  exact sum_subset (filter_subset _ _) fun j hj h => by
    have r : N < j := by simp [hj] at h;omega
    simp [f,Nat.choose_eq_zero_of_lt r]

variable {p : S} {n : ℕ}

private lemma ct (h : Native n p) : constantCoeff p=1 := by
  conv_lhs => rw [h]
  simp

private lemma dlog (h : constantCoeff p = 1) : p * D (logOf p) = D p := by
  have z : (1+X:S)*D (PowerSeries.log ℚ) = 1 := by
    rw [add_mul,one_mul,deriv_log]
    ext i
    cases i <;> simp [coeff_succ_X_mul,coeff_one,pow_succ]
  have g : HasSubst (p-1) := HasSubst.of_constantCoeff_zero' (by simp [h])
  have t := congrArg (subst (p-1)) z
  rw [subst_mul g,subst_add g,show subst (p-1) (1:S) = 1 by rw [← coe_substAlgHom g,map_one],
    subst_X g,add_sub_cancel] at t
  rw [logOf_eq,derivative_subst g,← mul_assoc,t,one_mul,map_sub,D.map_one_eq_zero,sub_zero]

private lemma explog (h : constantCoeff p=1) : (exp ℚ).subst (logOf p) = p := by
  have a := constantCoeff_logOf h
  have g := HasSubst.of_constantCoeff_zero' a
  let u := (exp ℚ).subst (logOf p)
  have z : constantCoeff u = 1 := by
    have r : constantCoeff ((exp ℚ-1).subst (logOf p):S) = 0 :=
      constantCoeff_subst_eq_zero a _ (by simp)
    rw [subst_sub g,show subst (logOf p) (1:S)=1 by rw [← coe_substAlgHom g,map_one],map_sub,map_one,sub_eq_zero] at r
    exact r
  have e : D u = u*D (logOf p) := by rw [show u = _ from rfl,derivative_subst g,derivative_exp]
  have k := PowerSeries.inv_mul_cancel p (by simp [h])
  have q : u*p⁻¹ = 1 := by
    apply PowerSeries.derivative.ext
    · rw [D.leibniz,e,derivative_inv',D.map_one_eq_zero,← dlog h]
      simp only [smul_eq_mul]
      linear_combination -u*D (logOf p)*p⁻¹*k
    simp [z,constantCoeff_inv,h]
  calc
    u = u*(p⁻¹*p) := by rw [k,mul_one]
    _ = p := by rw [← mul_assoc,q,one_mul]

private def B (n : ℕ) (p : S) := 1 + C (n:ℚ)*(X*D (logOf p))
private lemma dpow (h : constantCoeff p=1) (m : ℕ) :
    D (p^m) = C (m:ℚ)*(p^m * D (logOf p)) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [D.leibniz_pow,← dlog h,pow_succ]
    simp only [nsmul_eq_mul,smul_eq_mul,map_natCast,Nat.succ_sub_one]
    ring

private lemma evolve (h : Native n p) (hn : 0 < n) :
    B n p = 1+C (n:ℚ)*(X*(p^(n-1)*B n p + C 2*(X*(p^(n+(n-1))*B n p)))) := by
  have t := ct h
  let y := X*p^n
  have e : p = 1+y+y^2 := by rw [show y^2=X^2*p^(2*n) by unfold y;rw [mul_pow,← pow_mul,Nat.mul_comm]];exact h
  have s : D y = p^n*B n p := by
    unfold y B
    rw [D.leibniz,dpow t,derivative_X];simp only [smul_eq_mul];ring
  have g := congrArg D e
  rw [map_add,map_add,D.map_one_eq_zero,D.leibniz_pow,s,← dlog t] at g
  simp only [nsmul_eq_mul,smul_eq_mul,Nat.reduceSub,pow_one,y] at g
  have ne : p ≠ 0 := by intro r;simp [r] at t
  apply mul_left_cancel₀ ne
  have q : p*p^(n-1)=p^n := by rw [← pow_succ',Nat.sub_add_cancel hn]
  rw [pow_add,map_ofNat]
  change p*(1+C (n:ℚ)*(X*D (logOf p))) = _
  linear_combination C (n:ℚ)*X*g - C (n:ℚ)*X*B n p*(1+2*X*p^n)*q

private lemma trD (k N : ℕ) :
    coeff (k+1) (T^(N+1))*(k+1:ℚ) = (N+1:ℚ)*coeff k (T^N+C 2*(X*T^N)) := by
  rw [← coeff_derivative,← Nat.cast_succ,← coeff_C_mul]
  congr 1
  have r : D T = 1+2*X := by
    unfold T
    rw [map_add,map_add,D.leibniz_pow]
    simp [smul_eq_mul]
  rw [D.leibniz_pow,r]
  simp only [nsmul_eq_mul,smul_eq_mul,map_natCast,map_ofNat,Nat.succ_sub_one]
  ring

-- B supplies the weight at height zero. At positive heights the two
-- sides obey the same three-term recursion by stripping off one factor.
private lemma weighted (h : Native n p) (hn : 0 < n) (k m : ℕ) :
    coeff k (p^m*B n p) = coeff k (T^(n*k+m)) := by
  induction k using Nat.strong_induction_on generalizing m with
  | _ k ih =>
    cases k with
    | zero => simp [coeff_zero_eq_constantCoeff_apply,ct h,B,T]
    | succ k =>
      have a (m : ℕ) := ih k (by omega) m
      have b (m : ℕ) : coeff k (X*(p^(n+m)*B n p)) = coeff k (X*T^(n*k+m)) := by
        cases k with
        | zero => simp
        | succ k =>
          rw [coeff_succ_X_mul,coeff_succ_X_mul,ih _ (by omega),Nat.mul_succ,add_assoc]
      induction m with
      | zero =>
        rw [pow_zero,one_mul,add_zero,evolve h hn,map_add,coeff_one,if_neg (by omega),
          zero_add,coeff_C_mul,coeff_succ_X_mul,map_add,coeff_C_mul,a,b]
        have e := trD k (n*k+(n-1))
        rw [show n*k+(n-1)+1=n*(k+1) by rw [Nat.mul_succ];omega,map_add,coeff_C_mul] at e
        push_cast at e
        rw [Nat.cast_sub hn] at e
        push_cast at e
        apply mul_right_cancel₀ (show (k:ℚ)+1 ≠ 0 by positivity)
        linear_combination -e
      | succ m r =>
        have l : p^(m+1)*B n p = p^m*B n p + X*(p^(n+m)*B n p) +
            X*(X*(p^(n+(n+m))*B n p)) := by
          rw [pow_succ',pow_add,pow_add]
          conv_lhs => lhs;lhs;rw [h]
          rw [two_mul,pow_add]
          ring
        have t (N : ℕ) : T^(N+1) = T^N + X*T^N + X*(X*T^N) := by
          rw [pow_succ']
          conv_lhs => lhs;unfold T
          ring
        rw [l,← add_assoc _ m 1,t]
        simp only [map_add,coeff_succ_X_mul,r,a,b]
        simp only [Nat.mul_succ,add_assoc]

private lemma powerEval (h : Native n p) (hn : 0 < n) (m k : ℕ) (hm : 0 < m) :
    coeff k (p^m) = (m:ℚ)/((n*k+m:ℕ):ℚ)*signedSum (n*k+m) k := by
  have e : C (m:ℚ)*(p^m*B n p) = C (m:ℚ)*p^m+C (n:ℚ)*(X*D (p^m)) := by
    rw [dpow (ct h)]
    unfold B
    ring
  have v : coeff k (X * D (p^m)) = coeff k (p^m)*(k:ℚ) := by
    cases k <;> simp only [coeff_zero_X_mul,Nat.cast_zero,mul_zero,coeff_succ_X_mul,D,coeff_derivative,Nat.cast_succ]
  have t := congrArg (coeff k) e
  rw [coeff_C_mul,weighted h hn,tri,map_add,coeff_C_mul,coeff_C_mul,v] at t
  rw [div_mul_eq_mul_div,eq_div_iff (by positivity),t]
  push_cast
  ring

private lemma logEval (h : Native n p) (hn : 0 < n) :
    logarithmicSeries n = logOf p := by
  ext k
  rw [logarithmicSeries,coeff_mk]
  split
  · subst k;rw [coeff_zero_eq_constantCoeff_apply,constantCoeff_logOf (ct h)]
  rename_i hk
  have t := weighted h hn k 0
  rw [pow_zero,one_mul,add_zero,B,map_add,coeff_one,if_neg hk,zero_add,coeff_C_mul,tri] at t
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [coeff_succ_X_mul,coeff_derivative] at t
  rw [← t]
  push_cast
  field_simp

-- Delete the first step. Length is the induction parameter even when
-- a step raises the height.
private abbrev W (n l d : ℕ) := {w : List ℕ // w.length=l ∧ IsPath n d w}

private def splitW (n l d : ℕ) : W n (l+1) d ≃
    Σ i : Fin 3, {_t : W n l (d+n*i.val-1) // 0 < d+n*i.val} where
  toFun
    | ⟨[],h,_⟩ => by simp at h
    | ⟨r::t,h,p⟩ => ⟨⟨r,Nat.lt_succ_of_le p.1⟩,⟨⟨t,by simpa using h,p.2.2⟩,p.2.1⟩⟩
  invFun t := ⟨t.1.val :: t.2.val.val,by simp [t.2.val.prop.1],
    ⟨Nat.le_of_lt_succ t.1.isLt,t.2.prop,t.2.val.prop.2⟩⟩
  left_inv
    | ⟨[],h,_⟩ => by simp at h
    | ⟨r::t,_,_⟩ => rfl
  right_inv t := rfl

private instance (n d : ℕ) : Subsingleton (W n 0 d) := by
  refine ⟨fun x y => Subtype.ext ?_⟩
  rw [List.length_eq_zero_iff.mp x.prop.1,List.length_eq_zero_iff.mp y.prop.1]

private instance (n l d : ℕ) : Finite (W n l d) := by
  induction l generalizing d with
  | zero => infer_instance
  | succ l ih =>
    let inst (i : Fin 3) : Finite (W n l (d+n*i.val-1)) := ih _
    exact Finite.of_equiv _ (splitW n l d).symm

private lemma pathStep (n l d : ℕ) : pathCount n (l+1) d = ∑ i : Fin 3,
    if 0 < d+n*i.val then pathCount n l (d+n*i.val-1) else 0 := by
  rw [pathCount,Nat.card_congr (splitW n l d),Nat.card_sigma]
  refine sum_congr rfl fun i _ => ?_
  split
  · rename_i a
    exact Nat.card_congr ⟨Subtype.val,fun t => ⟨t,a⟩,fun _ => rfl,fun _ => rfl⟩
  rename_i a
  exact Nat.card_eq_zero.mpr (.inl ⟨fun t => a t.prop⟩)

private lemma paths (h : Native n p) (hn : 0 < n) (d k : ℕ) :
    (pathCount n (n*k+d) d : ℚ) = coeff k (p^(d+1)) := by
  let Q := expand n hn.ne' p
  let R := X*Q
  have e : Q = 1+R^n+R^(2*n) := by
    have t := congrArg (expand n hn.ne') (show p=1+X*p^n+X^2*p^(2*n) from h)
    simp only [map_add,map_one,map_pow,map_mul,expand_X] at t
    unfold R Q
    rw [mul_pow,mul_pow,show 2*n=n*2 by omega,pow_mul]
    rw [Nat.mul_comm n 2]
    exact t
  have z : constantCoeff Q=1 := by simp [Q,ct h]
  have v (l d : ℕ) : (pathCount n l d : ℚ) = coeff l (Q*R^d) := by
    induction l generalizing d with
    | zero =>
      cases d with
      | zero =>
        let inst : Nonempty (W n 0 0) := ⟨⟨[],rfl,rfl⟩⟩
        rw [show pathCount n 0 0 = 1 from Nat.card_unique (α:=W n 0 0)]
        simp [coeff_zero_eq_constantCoeff_apply,z]
      | succ d =>
        have u : pathCount n 0 (d+1) = 0 := by
          refine Nat.card_eq_zero.mpr (.inl ⟨?_⟩)
          rintro ⟨w,hw,hp⟩
          rw [List.length_eq_zero_iff.mp hw,IsPath] at hp
          omega
        simp [u,R,coeff_zero_eq_constantCoeff_apply]
    | succ l ih =>
      have t (s : ℕ) : ((if 0 < s then pathCount n l (s-1) else 0:ℕ):ℚ) = coeff (l+1) (R^s) := by
        cases s with
        | zero => simp [coeff_one]
        | succ s =>
          rw [if_pos (by omega),Nat.succ_sub_one,ih,pow_succ']
          change _ = coeff _ (X*Q*_)
          rw [mul_assoc,coeff_succ_X_mul]
      rw [pathStep,Nat.cast_sum]
      simp_rw [t]
      rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
      simp only [Fin.val_zero,Fin.val_succ,mul_zero,add_zero,← map_add]
      congr 1
      rw [e,pow_add,pow_add,show n*(0+1+1)=2*n by omega]
      ring
  rw [v,show Q*R^d=X^d*expand n hn.ne' (p^(d+1)) by
    rw [map_pow,pow_succ];unfold R Q;rw [mul_pow];ring,
    add_comm,coeff_X_pow_mul',if_pos (by omega),Nat.add_sub_cancel_left,coeff_expand_mul]

theorem OMA.solution : type_of% @OMA.S_oeis_a261440.main := by
  refine ⟨fixedPoint,fun n p h => ⟨?_,fun hn => ?_⟩⟩
  · intro k
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · have q : p=T := by simpa [Native,T] using h
      simp [q,← tri]
    simpa [one_div] using powerEval h hn 1 k (by decide)
  refine ⟨powerEval h hn,fun k => ?_,fun m k hm => ?_,fun k hk => ?_,?_⟩
  · simpa using paths h hn 0 k
  · simpa [Nat.add_sub_assoc hm,Nat.sub_add_cancel hm] using paths h hn (m-1) k
  · rw [← logEval h hn,logarithmicSeries,coeff_mk,if_neg hk.ne']
  rw [logEval h hn,explog (ct h)]

end
