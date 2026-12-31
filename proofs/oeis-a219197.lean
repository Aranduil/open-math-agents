import OMAStatements.S_oeis_a219197

-- Credit: @CubeJerry
-- Following the Fibonacci-polynomial and ternary-series approach of
-- the earlier proofs by @luciusacarr and @CubeJerry.
open OMA.S_oeis_a219197 PowerSeries
noncomputable section
private abbrev Z := PowerSeries ℤ
private abbrev S := PowerSeries (ZMod 4)
private abbrev E := expand (R:=ZMod 4) 2 (by decide)
private abbrev m := PowerSeries.map (Int.castRingHom (ZMod 4))

-- Fibonacci polynomials convert the finite binomial sum to a single diagonal.
private def fib (n : ℕ) : Z := mk fun k => ((n-k).choose k : ℤ)

@[simp] private lemma fibCoeff (n k : ℕ) :
    coeff k (fib n) = ((n-k).choose k : ℤ) := coeff_mk ..

private lemma plus (n : ℕ) : fib (n+2) = fib (n+1)+X*fib n := by
  ext k
  cases k with
  | zero => simp [fib]
  | succ k =>
    rw [map_add,coeff_succ_X_mul,fibCoeff,fibCoeff,fibCoeff]
    by_cases h : k ≤ n
    · rw [show n+2-(k+1)=n-k+1 by omega,show n+1-(k+1)=n-k by omega,
        Nat.choose_succ_succ,Nat.cast_add,add_comm]
    · rw [Nat.choose_eq_zero_of_lt (by omega : n+2-(k+1)<k+1),
        Nat.choose_eq_zero_of_lt (by omega : n+1-(k+1)<k+1),
        Nat.choose_eq_zero_of_lt (by omega : n-k<k)]
      simp

private lemma fibAdd (i j : ℕ) :
    fib (i+j+2)=fib (i+1)*fib (j+1)+X*fib i*fib j := by
  have z : fib 0 = 1 := by ext k; cases k <;> simp [fib]
  have u : fib 1 = 1 := by ext k; cases k <;> simp [fib]
  induction j using Nat.twoStepInduction with
  | zero => simp [z,u,plus]
  | one => rw [plus,plus,plus 0,u,z]; ring
  | more j ha hb =>
    rw [show i+(j+2)=i+j+2 by omega,plus,show i+j+2+1=i+(j+1)+2 by omega,hb,ha,
      show j+2+1=j+1+2 by omega,plus (j+1),plus j]
    ring

private def G : Z := mk 1
private def J : Z := G*(1+X:Z).invOfUnit 1
private lemma Ginv : G*(1-X)=1 := mk_one_mul_one_sub_eq_one ℤ
private lemma Je : J*(1+X)=G := by
  rw [J,mul_assoc,invOfUnit_mul _ _ (by simp),mul_one]

private lemma gp (q k : ℕ) : coeff k (G^(q+1)) = ((q+k).choose k:ℤ) := by
  rw [G,mk_one_pow_eq_mk_choose_add,coeff_mk]
  exact congrArg Nat.cast Nat.choose_symm_add

private lemma diag (q n : ℕ) :
    coeff n (fib (q+n)^2)=coeff n (J*G^(2*q)) := by
  induction n with
  | zero => simp [fib,J,G]
  | succ n ih =>
    have h := congrArg (coeff (n+1)) (fibAdd (q+n) (q+n))
    rw [map_add,mul_assoc,← sq,← sq,coeff_succ_X_mul,ih,fibCoeff,
      show q+n+(q+n)+2-(n+1)=2*q+(n+1) by omega] at h
    have e : (J*G^(2*q))*(1+X)=G^(2*q+1) := by
      rw [mul_right_comm,Je,pow_succ']
    have b := congrArg (coeff (n+1)) e
    rw [mul_add,mul_one,map_add,mul_comm _ X,coeff_succ_X_mul,gp] at b
    rw [← Nat.add_assoc q]
    linarith

-- The kernel below extracts coefficients after substituting X(1-X)^2.
private def P : Z := X*(1-X)^2
private lemma hp : HasSubst P := HasSubst.of_constantCoeff_zero' (by simp [P])
private def K (n : ℕ) : Z := (1-C 3*X)*G^(2*n+1)

private lemma vanish (n : ℕ) : coeff (n+1) (K (n+1))=0 := by
  rw [K,sub_mul,one_mul,mul_assoc,map_sub,coeff_C_mul,coeff_succ_X_mul,gp,gp,sub_eq_zero]
  have e := Nat.add_one_mul_choose_eq (2*(n+1)+n) n
  have b : (2*(n+1)+(n+1)).choose (n+1)=3*(2*(n+1)+n).choose n := by
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < n+1)
    rw [← Nat.add_assoc,← e, show 2*(n+1)+n+1=3*(n+1) by omega]
    ring
  exact_mod_cast b

private lemma kernelStep (n : ℕ) : P*K (n+1)=X*K n := by
  rw [P,K,K,show 2*(n+1)+1=2*n+1+2 by omega,pow_add]
  have e : (G*(1-X))^2=1 := by rw [Ginv,one_pow]
  linear_combination X*(1-C 3*X)*G^(2*n+1)*e

private lemma changeVar (n : ℕ) (Y : Z) :
    coeff n (substAlgHom hp Y * K n) = coeff n Y := by
  have c (z : ℤ) : substAlgHom hp (C z) = C z := (substAlgHom hp).commutes z
  induction n generalizing Y
  all_goals
    obtain ⟨T,e⟩ := X_dvd_iff.mpr (show constantCoeff (Y-C (constantCoeff Y))=0 by simp)
    rw [sub_eq_iff_eq_add.mp e,map_add,map_mul (substAlgHom hp),substAlgHom_X,c,add_mul,
      map_add,map_add,coeff_C_mul]
  · simp [P,K,G]
  rename_i n ih
  rw [vanish,mul_zero,add_zero,coeff_succ_X_mul,coeff_C,if_neg (by omega),add_zero,
    mul_right_comm,kernelStep,mul_assoc,mul_comm (K n),coeff_succ_X_mul,ih]

private def A (j : ℕ) : Z := J*(1-X)*G^(2*j)*(1-C 3*X:Z).invOfUnit 1
private lemma Az (j : ℕ) : A j*(1-C 3*X)=J*(1-X)*G^(2*j) := by
  rw [A,mul_assoc,invOfUnit_mul _ _ (by simp),mul_one]

private lemma identity (j : ℕ) :
    A j*(1-4*(G-1)^2)=G^(2*(j+1)) := by
  have e : 1-4*(G-1)^2 = (1-C 3*X)*(1+X)*G^2 := by
    have eq : (C 3:Z)=3 := by simp
    rw [eq]
    have := Ginv
    grind
  rw [e,← mul_assoc,← mul_assoc,Az,show 2*(j+1)=2*j+2 by omega,pow_add]
  calc
    _ = (J*(1+X))*(G*(1-X))*G^(2*j)*G := by ring
    _ = _ := by rw [Je,Ginv];ring

private def U := P.substInvOfIsUnit (by
  have e : coeff (0+1) P=1 := by rw [P,coeff_succ_X_mul];simp
  rw [e];exact isUnit_one)
private lemma hu : HasSubst U := HasSubst.substInvOfIsUnit _ _
private abbrev subU : Z →ₐ[ℤ] Z := substAlgHom hu

private lemma algebraic (j : ℕ) (B : Z)
    (h : ∀ n, coeff n (B^2) = coeff n (fib (j+n+n)^2)) :
    ∃ g c : Z, g = 1+X*g^3 ∧ c^2*(1-4*(g-1)^2)=1 ∧ B=g^(j+1)*c := by
  have h1 : U.subst P = X := subst_substInvOfIsUnit_left P (by simp [P]) _
  have h2 : subU P = X := by
    rw [subU,coe_substAlgHom,U,subst_substInvOfIsUnit_right P (by simp [P])]
  have d : B^2=subU (A j) := by
    ext n
    rw [h,diag,← changeVar n (subU (A j))]
    have hf : substAlgHom hp (subU (A j))=A j := by
      rw [subU,coe_substAlgHom,coe_substAlgHom,subst_comp_subst_apply hu hp,h1,X_subst]
    rw [hf,K,← mul_assoc,Az, Nat.mul_add 2 j n,pow_add G (2*j),pow_succ]
    congr 1
    linear_combination -J*G^(2*j)*G^(2*n)*Ginv
  have q := congrArg subU (identity j)
  have z := congrArg subU Ginv
  unfold P at h2
  simp only [map_pow,map_mul,map_sub,map_one,map_ofNat,← d] at q z h2
  refine ⟨subU G,B*(1-subU X)^(j+1),?_,?_,?_⟩
  · rw [← h2]
    linear_combination (1-subU X*subU G*(subU G*(1-subU X)+1))*z
  · rw [mul_pow,mul_right_comm,q,mul_comm 2,pow_mul,
      ← mul_pow,← mul_pow,z,one_pow,one_pow]
  · rw [mul_left_comm,← mul_pow,z,one_pow,mul_one]

private lemma four : (4:S) = 0 := by
  change C (4 : ZMod 4) = 0
  rw [show (4 : ZMod 4) = 0 from by decide,map_zero]

private lemma expandG (g q x : S) (hg : g=1+x*g^3) (hq : q=1+x^2*q^3)
    (h4 : q^2=g^4) : q=(2*g-1)*g^2 := by
  have a : (2*g-1)*q=g^2 := by
    linear_combination g^2*hq + x^2*g^2*q*h4 - q*(x*g^3+g-1)*hg
  have := four
  grind

set_option maxHeartbeats 2000000 in
private lemma key (g c x q r : S)
    (hg : g=1+x*g^3) (hc : 2*c=2) (h : q=(2*g-1)*g^2)
    (h2 : r=(2*q-1)*q^2) :
    g^2*c=q^2*(c+2*(g-1)^2)+x^2*(r^2*(c+2*(g-1)^2+2*(q-1)^2))+2*(x*q^3)+2*(x^2*r^3) := by
  have := four
  grind

private lemma frobenius_two (f : PowerSeries (ZMod 2)) :
    f ^ 2 = expand 2 (by norm_num) f := by
  have hf : frobenius (ZMod 2) 2 = RingHom.id (ZMod 2) := by
    ext a
    change a ^ 2 = a
    have hall : ∀ a : ZMod 2, a ^ 2 = a := by decide
    exact hall a
  have h := MvPowerSeries.map_frobenius_expand (R := ZMod 2)
    (σ := Unit) 2 (by norm_num) (f := f)
  rw [hf] at h
  simpa only [PowerSeries.expand, MvPowerSeries.map_id, RingHom.id_apply] using h.symm
private abbrev map2 : Z →+* PowerSeries (ZMod 2) :=
  PowerSeries.map (Int.castRingHom (ZMod 2))
private lemma four_zero_two : (4 : PowerSeries (ZMod 2)) = 0 := by
  change C (4 : ZMod 2) = 0
  rw [show (4 : ZMod 2) = 0 from by decide, map_zero]

private lemma neg_one_two : (-1 : PowerSeries (ZMod 2)) = 1 := by
  have h : (-1 : ZMod 2) = 1 := by decide
  simpa only [map_neg, map_one] using
    congrArg (C : ZMod 2 →+* PowerSeries (ZMod 2)) h

private lemma root_mod_two (c y : Z) (h : c ^ 2 * (1 - 4 * y ^ 2) = 1) : map2 c = 1 := by
  let : NoZeroDivisors (ZMod 2) := ⟨by decide⟩
  have hmap := congrArg map2 h
  simp only [map_mul, map_pow, map_sub, map_one, map_ofNat, four_zero_two,
    zero_mul, sub_zero, mul_one] at hmap
  rcases sq_eq_one_iff.mp hmap with hc | hc
  · exact hc
  · exact hc.trans neg_one_two

private lemma exists_integral_half (f : Z) (hf : map2 f = 0) : ∃ d : Z, f = 2 * d := by
  classical
  have hn (n : ℕ) : (2 : ℤ) ∣ coeff n f := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (coeff n f) 2).mp
    have hh := congrArg (coeff n) hf
    simpa only [map2, coeff_map, Int.coe_castRingHom, map_zero] using hh
  choose d hd using hn
  refine ⟨PowerSeries.mk d, ?_⟩
  ext n
  change coeff n f = coeff n (C (2 : ℤ) * PowerSeries.mk d)
  simpa only [coeff_C_mul, coeff_mk] using hd n

private lemma liftSq (f : Z) : (E (m f))^2 = (m f)^4 ∧ 2*E (m f)=2*(m f)^2 := by
  obtain ⟨v,hv⟩ := exists_integral_half (f^2-expand 2 (by decide) f)
    (by rw [map_sub,map_pow,map_expand,frobenius_two,sub_self])
  have hv' := congrArg m hv
  simp only [m,map_sub,map_mul,map_pow,map_ofNat,map_expand] at hv'
  have := four
  unfold E m
  grind

private lemma rootShift (c y : Z) (e : c^2*(1-4*y^2)=1) :
    2*m c=2 ∧ E (m c)=m c+2*(m y)^2 := by
  obtain ⟨d,hd⟩ := exists_integral_half (c-1) (by rw [map_sub,map_one,root_mod_two c y e,sub_self])
  rw [sub_eq_iff_eq_add.mp hd] at e ⊢
  have hd' : d+d^2-y^2-4*(d+d^2)*y^2=0 := by
    apply mul_left_cancel₀ (show (4:Z) ≠ 0 from fun h => (by decide : (4:ℤ) ≠ 0) (congrArg constantCoeff h))
    linear_combination e
  have hf := congrArg m hd'
  simp only [map_add,map_pow,map_zero,map_sub,map_ofNat,map_one,map_mul] at hf ⊢
  have := four
  have h := (liftSq d).2
  grind

private lemma shift (f c : Z) (hf : f=1+X*f^3)
    (hc : c^2*(1-4*(f-1)^2)=1) :
    let b := m f^2*m c
    b=E b+E (X*E b)+2*(X*E ((m f)^3))+2*E (X*E ((m f)^3)) := by
  have a := congrArg m hf
  simp only [map_add,map_pow,map_mul,map_one,PowerSeries.map_X] at a
  have t := congrArg E a
  simp only [map_add,map_pow,map_mul,map_one,expand_X] at t
  have h := expandG _ _ _ a t (liftSq f).1
  have r := congrArg E h
  obtain ⟨l,w⟩ := rootShift c (f-1) hc
  rw [map_sub,map_one] at w
  have v := congrArg E w
  simp only [map_add,map_mul,map_sub,map_pow,map_one,map_ofNat] at v r
  rw [w] at v
  dsimp only
  simp only [map_mul,map_pow,expand_X,v,w]
  exact key _ _ _ _ _ a l h r

private theorem coeff_two_mul (n : ℕ) (f : S) :
    coeff n (2 * f) = 2 * coeff n f := by
  change coeff n (C (2 : ZMod 4) * f) = _
  exact coeff_C_mul _ _ _

private theorem coeff_E_even (n : ℕ) (f : S) : coeff (2 * n) (E f) = coeff n f :=
  coeff_expand_mul _ _ _ _

private theorem coeff_E_odd (n : ℕ) (f : S) : coeff (2 * n + 1) (E f) = 0 := by
  apply coeff_expand_of_not_dvd
  omega

private theorem coeff_X_E_even (n : ℕ) (f : S) :
    coeff (2 * n) (X * E f) = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, coeff_succ_X_mul,
      coeff_E_odd]

private theorem coeff_X_E_odd (n : ℕ) (f : S) :
    coeff (2 * n + 1) (X * E f) = coeff n f := by
  rw [coeff_succ_X_mul, coeff_E_even]

private lemma avoid (b d : S) (hz : coeff 0 b = 1)
    (hb : b=E b+E (X*E b)+2*(X*E d)+2*E (X*E d)) : ∀ i, coeff i b ≠ 3 := by
  have ho (n : ℕ) : coeff (2*n+1) b=2*coeff n d := by
    simpa only [map_add,coeff_two_mul,coeff_E_odd,coeff_X_E_odd,zero_add,mul_zero,add_zero]
      using congrArg (coeff (2*n+1)) hb
  have t : ∀ z : ZMod 4, 2*z ≠ 3 := by decide
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i=0
    · rw [hi,hz];decide
    obtain ⟨k,rfl|rfl|rfl⟩ : ∃ k, i=2*k+1 ∨ i=2*(2*k) ∨ i=2*(2*k+1) := by
      by_cases h : i%2=1
      · exact ⟨i/2,by omega⟩
      exact ⟨i/4,by omega⟩
    · rw [ho];exact t _
    · have h := congrArg (coeff (2*(2*k))) hb
      simp only [map_add,coeff_two_mul,coeff_E_even,coeff_X_E_even,mul_zero,add_zero] at h
      rw [h];exact ih _ (by omega)
    · have h := congrArg (coeff (2*(2*k+1))) hb
      simp only [map_add,coeff_two_mul,coeff_E_even,coeff_X_E_even,coeff_X_E_odd,
        ho,mul_zero,add_zero] at h
      have f := ih k (by omega)
      have z : 4*coeff k d=0 := by rw [show (4:ZMod 4)=0 by decide,zero_mul]
      have e : coeff (2*(2*k+1)) b=coeff k b := by linear_combination h+z
      rwa [e]

theorem OMA.solution : type_of% @OMA.S_oeis_a219197.main := by
  intro a h0 ha n hn
  let B : Z := PowerSeries.mk a
  have e (k : ℕ) : coeff k (B^2) = coeff k (fib (1+k+k)^2) := by
    rw [sq,sq,coeff_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [B,coeff_mk]
    rw [show (∑ i ∈ Finset.range (k+1), a i*a (k-i)) = (A199033 k : ℤ) by
      simpa only [mul_comm] using ha k,A199033]
    push_cast
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [fibCoeff,fibCoeff,show 1+k+k-(k-i)=k+i+1 by omega,
      show 1+k+k-i=2*k-i+1 by omega,mul_comm]
  obtain ⟨g,c,hg,hc,hb⟩ := algebraic 1 B e
  have h : m B=m g^2*m c := by rw [hb,map_mul,map_pow]
  have hz : coeff 0 (m g^2*m c)=1 := by
    rw [← h]
    simp [m,B,h0]
  have no := avoid _ _ hz (shift g c hg hc) n
  rw [← h] at no
  apply no
  simp only [B,m,coeff_map,coeff_mk,Int.coe_castRingHom]
  exact (ZMod.intCast_eq_intCast_iff' (a n) 3 4).mpr (by simpa using hn)

end
