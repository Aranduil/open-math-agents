import OMAStatements.S_oeis_a297705

open PowerSeries OMA.S_oeis_a297705
noncomputable section
private abbrev S := PowerSeries ℚ

-- Convert the hypergeometric sum to a sum of ballot numbers.
private lemma rf_neg_eq_zero {n k j : ℕ} (hk : k ≤ n) (hj : n - k < j) :
    rf ((k : ℚ) - n) j = 0 := by
  unfold rf
  refine Finset.prod_eq_zero (Finset.mem_range.mpr hj) ?_
  rw [Nat.cast_sub hk]; ring

private lemma rf_neg_eq {n k j : ℕ} (hk : k ≤ n) (hj : j ≤ n - k) :
    rf ((k : ℚ) - n) j * (((n - k - j).factorial : ℚ)) = (-1 : ℚ) ^ j * (((n - k).factorial : ℚ)) := by
  induction j with
  | zero => simp [rf]
  | succ j ih =>
    unfold rf at ih ⊢
    rw [Finset.prod_range_succ]
    have hfac : (((n - k - j).factorial : ℚ)) = ((n - k - j : ℕ) : ℚ) * (((n - k - (j + 1)).factorial : ℚ)) := by
      have hs : n - k - j = (n - k - (j + 1)) + 1 := by omega
      rw [hs, Nat.factorial_succ]; push_cast; ring
    have hcast : ((n - k - j : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) - (j : ℚ) := by
      rw [Nat.cast_sub (by omega : j ≤ n - k), Nat.cast_sub hk]
    have hih := ih (by omega)
    rw [hfac, hcast] at hih
    rw [pow_succ]
    linear_combination -hih

private lemma rf_nat_add_one (a j : ℕ) :
    rf ((a : ℚ) + 1) j * (a.factorial : ℚ) = ((a + j).factorial : ℚ) := by
  induction j with
  | zero => simp [rf]
  | succ j ih =>
    unfold rf at ih ⊢
    rw [Finset.prod_range_succ, mul_right_comm, ih]
    have hs : a + (j + 1) = (a + j) + 1 := by omega
    rw [hs, Nat.factorial_succ]; push_cast; ring

private lemma rf_nat_add_two (k j : ℕ) :
    rf ((k : ℚ) + 2) j * ((k + 1).factorial : ℚ) = ((k + 1 + j).factorial : ℚ) := by
  have h := rf_nat_add_one (k + 1) j
  have hc : ((k + 1 : ℕ) : ℚ) + 1 = (k : ℚ) + 2 := by push_cast; ring
  rwa [hc] at h

/-- Catalan ballot coefficient `m * (m + 2j - 1)! / ((m + j)! j!)` for `m ≥ 1`. -/
private def catBallot (m j : ℕ) : ℚ :=
  if m+j = 0 then 1
  else (m : ℚ) * ((m + 2 * j - 1).factorial : ℚ) / (((m + j).factorial : ℚ) * (j.factorial : ℚ))

private lemma a_eq_ballot_sum (n : ℕ) :
    a n = ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - k + 1),
      catBallot (k + 1) j * (4 : ℚ) ^ j * (((n + j).choose (k + 2 * j) : ℕ) : ℚ) := by
  unfold a hyp
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [Finset.mul_sum]
  have hsub : Finset.range (n - k + 1) ⊆ Finset.range (n + 1) := Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub (fun j hj hnot => by
    rw [Finset.mem_range] at hj hnot
    rw [rf_neg_eq_zero (by omega) (by omega)]; simp)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  unfold catBallot
  rw [if_neg (by omega)]
  have hsub1 : k + 1 + 2 * j - 1 = k + 2 * j := by omega
  rw [hsub1]
  have h2 : rf ((k : ℚ) - n) j = (-1 : ℚ) ^ j * ((n - k).factorial : ℚ) / ((n - k - j).factorial : ℚ) := by
    rw [eq_div_iff (by positivity)]; exact rf_neg_eq (by omega) (by omega)
  have h3 : rf ((n : ℚ) + 1) j = ((n + j).factorial : ℚ) / (n.factorial : ℚ) := by
    rw [eq_div_iff (by positivity)]; exact rf_nat_add_one n j
  have h5 : rf ((k : ℚ) + 2) j = ((k + 1 + j).factorial : ℚ) / ((k + 1).factorial : ℚ) := by
    rw [eq_div_iff (by positivity)]; exact rf_nat_add_two k j
  rw [Nat.cast_choose ℚ (show k ≤ n by omega),
    Nat.cast_choose ℚ (show k + 2 * j ≤ n + j by omega), h2, h3, h5,
    show n + j - (k + 2 * j) = n - k - j by omega, Nat.factorial_succ k]
  push_cast
  rw [show (-4 : ℚ) ^ j = (-1 : ℚ) ^ j * 4 ^ j by rw [← mul_pow]; norm_num]
  field_simp
  ring_nf
  rw [show (-1 : ℚ) ^ (j * 2) = 1 by rw [mul_comm, pow_mul]; norm_num]
private def cCoeff : ℕ → ℚ
  | 0 => 1
  | j + 1 => ∑ i : Fin (j + 1), cCoeff i.val * cCoeff (j - i.val)
termination_by j => j
decreasing_by all_goals omega

private noncomputable def C_s : PowerSeries ℚ := PowerSeries.mk cCoeff

private lemma C_s_eq : C_s = 1 + X * C_s ^ 2 := by
  ext j
  rw [C_s, coeff_mk, map_add]
  cases j with
  | zero =>
    rw [coeff_one, if_pos rfl, coeff_zero_X_mul, add_zero, cCoeff]
  | succ j =>
    rw [coeff_one, if_neg (Nat.succ_ne_zero j), zero_add, coeff_succ_X_mul, sq, coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a (mk cCoeff) * coeff b (mk cCoeff)) j]
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [coeff_mk]
    rw [cCoeff]

private lemma C_s_const : constantCoeff C_s = 1 := by
  rw [← coeff_zero_eq_constantCoeff, C_s, coeff_mk, cCoeff]

private lemma ballot (m j : ℕ) :
    catBallot (m+1) (j+1) = catBallot m (j+1) + catBallot (m+2) j := by
  simp only [catBallot,show m+1+(j+1)≠0 by omega,show m+(j+1)≠0 by omega,
    show m+2+j≠0 by omega,↓reduceIte]
  rw [show m+1+2*(j+1)-1=m+2*j+1+1 by omega,
    show m+2*(j+1)-1=m+2*j+1 by omega,show m+2+2*j-1=m+2*j+1 by omega,
    show m+1+(j+1)=m+(j+1)+1 by omega,show m+2+j=m+(j+1)+1 by omega,
    Nat.factorial_succ (m+2*j+1),Nat.factorial_succ (m+(j+1)),Nat.factorial_succ j]
  push_cast
  field_simp
  ring

private lemma power (n m : ℕ) : coeff n (C_s^m) = catBallot m n := by
  induction n generalizing m with
  | zero =>
    simp only [coeff_zero_eq_constantCoeff,map_pow,C_s_const,one_pow]
    cases m with
    | zero => simp [catBallot]
    | succ m =>
      simp [catBallot,Nat.factorial_succ]
      field_simp
  | succ n ih =>
    induction m with
    | zero => simp [catBallot]
    | succ m im =>
      have h : C_s^(m+1)=C_s^m+X*C_s^(m+2) := by
        rw [pow_succ,pow_add]
        linear_combination C_s^m*C_s_eq
      rw [h,map_add,coeff_succ_X_mul,im,ih,ballot]

private def sub (D : S) : S →ₐ[ℚ] S :=
  substAlgHom (HasSubst.of_constantCoeff_zero' (by simp : constantCoeff (X*D)=0))
private lemma sx (D : S) : sub D X=X*D := substAlgHom_X _

-- This finite expansion is used twice, first for the Catalan series
-- and then for the outer geometric series.
private lemma expansion (D Y H : S) (n : ℕ) :
    coeff n (Y*sub D H) =
      ∑ j ∈ Finset.range (n+1), coeff j H*coeff (n-j) (Y*D^j) := by
  have c (x : ℚ) : sub D (C x) = C x := (sub D).commutes x
  induction n generalizing Y H
  all_goals
    obtain ⟨W,e⟩ := X_dvd_iff.mpr (show constantCoeff (H-C (constantCoeff H))=0 by simp)
    rw [sub_eq_iff_eq_add.mp e,map_add,map_mul (sub D),sx,c,mul_add,map_add,
      show Y*(X*D*sub D W)=X*(Y*D*sub D W) by ring]
  · simp [mul_comm]
  rename_i n ih
  rw [Finset.sum_range_succ',coeff_succ_X_mul,ih,mul_comm Y (C _),coeff_C_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [map_add,coeff_succ_X_mul,coeff_C,if_neg (by omega),add_zero,Nat.succ_sub_succ,
      pow_succ',mul_assoc]
  · simp

private def G : S := mk 1
private def D : S := C 4*G^2
private def Q : S := G*sub D C_s
private lemma inverse : G*(1-X)=1 := mk_one_mul_one_sub_eq_one ℚ

private lemma gf : mk a=Q*sub Q G := by
  ext n
  rw [coeff_mk,a_eq_ballot_sum,expansion]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hn := Finset.mem_range.mp hk
  rw [G,coeff_mk,Pi.one_apply,one_mul,← pow_succ',Q,mul_pow,← map_pow,expansion]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := Finset.mem_range.mp hj
  have e : G^(k+1)*D^j = C ((4:ℚ)^j)*G^(k+2*j+1) := by
    rw [D,mul_pow,map_pow,← pow_mul,show k+2*j+1=k+1+2*j by omega,pow_add]
    ring
  rw [power,e,coeff_C_mul,G,mk_one_pow_eq_mk_choose_add,coeff_mk,
    show k+2*j+(n-k-j)=n+j by omega]
  ring

private lemma quadratic (x q y : S) (h : (1-x)*q=1+4*x*q^2) (e : y*(1-x*q)=q) :
    (1-3*x-(6*x+4*x^2)*y)^2=1-18*x+x^2 := by
  grind

private def B : S := 1-3*X-(6*X+4*X^2)*mk a

private lemma gfB : B^2=1-18*X+X^2 := by
  apply quadratic X Q
  · have h := congrArg (sub D) C_s_eq
    rw [map_add,map_one,map_mul,sx,map_pow] at h
    rw [Q,← mul_assoc,mul_comm _ G,inverse,one_mul]
    have e : D=4*G^2 := by rw [D,map_ofNat]
    rw (occs:=.pos [2]) [e] at h
    linear_combination h
  · have h := congrArg (sub Q) inverse
    rw [map_mul,map_sub,map_one,sx] at h
    rw [gf,mul_assoc,h,mul_one]

private lemma differential :
    2*((1-18*X+X^2)*derivative ℚ B) = 2*((X-9)*B) := by
  have h := congrArg (derivative ℚ) gfB
  have de : derivative ℚ (18:S)=0 := by rw [← map_ofNat C,derivative_C]
  simp only [derivative_pow, map_add,map_sub,Derivation.leibniz,derivative_X,derivative_one,
    de,smul_eq_mul,Nat.cast_ofNat,Nat.reduceSub,pow_one] at h
  linear_combination B*h-2*derivative ℚ B*gfB

theorem OMA.solution : type_of% @OMA.S_oeis_a297705.main := by
  refine ⟨gfB,?_⟩
  intro n
  have e := congrArg (coeff (n+4)) differential
  simp (disch:=omega) [add_mul,sub_mul,mul_assoc,← map_ofNat C,coeff_X_pow_mul',
    coeff_derivative] at e
  simp (disch:=omega) [B,add_mul,mul_assoc,← map_ofNat C,coeff_X_pow_mul',
    Nat.add_sub_assoc] at e
  linarith
end
