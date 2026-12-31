import OMAStatements.S_oeis_a079641

open OMA.S_oeis_a079641 PowerSeries Finset
noncomputable section
private abbrev R := Polynomial ℚ
private abbrev x : R := Polynomial.X
private abbrev S := PowerSeries R

-- A polynomial triangle with a two-term horizontal relation.
private def f : ℕ → ℕ → R
  | k,0 => if k=0 then 1 else 0
  | 0,r+1 => (x+r)*f 0 r
  | k+1,r+1 => f k r+(x+r+(k+1:R))*f (k+1) r

private lemma link (k r : ℕ) :
    (x+k)*(k+1:R)*f (k+1) r = (r-k:R)*f k r := by
  induction r generalizing k with
  | zero => cases k <;> simp [f]
  | succ r ih =>
    cases k with
    | zero =>
      have h := ih 0
      simp only [f,Nat.cast_zero,Nat.cast_succ] at h ⊢
      linear_combination (x+r+1)*h
    | succ k =>
      rw [f.eq_3,f.eq_3]
      have a := ih k
      have b := ih (k+1)
      push_cast at a b ⊢
      linear_combination a+(x+r+k+2)*b

private def g (k r : ℕ) := f k r+2*(k+1:R)*f (k+1) r

private lemma zeroStep (r : ℕ) : r*f 0 r+f 0 (r+1) = x*g 0 r := by
  have h := link 0 r
  rw [f.eq_2,g]
  push_cast at h ⊢
  linear_combination -2*h

private lemma nextStep (k r : ℕ) :
    r*f (k+1) r+f (k+1) (r+1) = g k r+(x+(k+1:R))*g (k+1) r := by
  rw [f.eq_3,g,g]
  have h := link (k+1) r
  push_cast at h ⊢
  linear_combination -2*h

private lemma stirling2_gt (n k : ℕ) (hk : n < k) : stirling2 n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k' => rfl
  | succ n' ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [stirling2, ih (k' + 1) (by omega), ih k' (by omega), mul_zero, add_zero]

private lemma unsignedStirling1_gt (n k : ℕ) (hk : n < k) : unsignedStirling1 n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k' => rfl
  | succ n' ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [unsignedStirling1, ih (k' + 1) (by omega), ih k' (by omega), mul_zero, add_zero]

private lemma rising (r i : ℕ) :
    (f 0 r).coeff i = (unsignedStirling1 r i : ℚ) := by
  induction r generalizing i with
  | zero => cases i <;> simp [f,unsignedStirling1,Polynomial.coeff_one]
  | succ r ih =>
    cases i <;> simp [f,x,add_mul,Polynomial.coeff_X_mul,ih,unsignedStirling1,add_comm]
    cases r <;> simp [unsignedStirling1]

private def M (v : ℕ → R) : S := mk fun n => ∑ j ∈ range (n+1), stirling2 n j*v j
private abbrev U (k : ℕ) := M (f k)
private abbrev V (k : ℕ) := M (g k)

private lemma row (n : ℕ) : coeff n (U 0)=rowPoly n := by
  ext j
  simp only [U,M,coeff_mk,rowPoly,Polynomial.finsetSum_coeff,Polynomial.coeff_natCast_mul,
    rising,Polynomial.coeff_C_mul_X_pow,Finset.sum_ite_eq,mem_range,Nat.cast_mul]
  split
  · rfl
  · apply sum_eq_zero
    intro i hi
    rw [unsignedStirling1_gt i j (by have := mem_range.mp hi;omega),Nat.cast_zero,mul_zero]

private lemma Mlin (a b : ℕ → R) (c : R) :
    M (fun i => a i+c*b i) = M a + C c * M b := by
  apply PowerSeries.ext; intro n
  rw [map_add,coeff_C_mul,M,M,M,coeff_mk,coeff_mk,coeff_mk,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

private lemma Mstep (a : ℕ → R) :
    M a = C (a 0) + X*M (fun r => (r:R)*a r + a (r+1)) := by
  apply PowerSeries.ext; intro n
  cases n with
  | zero => simp [M,stirling2]
  | succ n =>
    rw [map_add,coeff_C,if_neg (by omega),zero_add,coeff_succ_X_mul,M,M,coeff_mk,coeff_mk,
      sum_range_succ',stirling2.eq_3,Nat.cast_zero,zero_mul,add_zero]
    let b (j : ℕ) := (stirling2 n j:R)*(j:R)*a j
    have z := sum_range_succ' b (n+1)
    rw [sum_range_succ] at z
    have e : b (n+1) = 0 := by simp [b,stirling2_gt n (n+1) (by omega)]
    have h : b 0=0 := by simp [b]
    rw [e,h,add_zero,add_zero] at z
    have t (i : ℕ) : (stirling2 (n+1) (i+1):R)*a (i+1) =
        b (i+1)+stirling2 n i*a (i+1) := by
      rw [stirling2.eq_4]
      unfold b
      push_cast
      ring
    rw [sum_congr rfl (fun i _ => t i),sum_add_distrib,← z,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold b;ring

private lemma vrel (k : ℕ) : V k=U k + C (2*(k+1:R))*U (k+1) :=
  Mlin _ _ _

private def L : ℕ → S
  | 0 => 1
  | k+1 => X*V k

private lemma urel (k : ℕ) : U k=L k+X*(C (x+k)*V k) := by
  rw [U,Mstep]
  cases k with
  | zero =>
    have e : M (fun i => x*g 0 i) = C x*V 0 := by
      apply PowerSeries.ext;intro n
      rw [coeff_C_mul,M,V,M,coeff_mk,coeff_mk,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    simp only [L,show f 0 0 = 1 from rfl,map_one,Nat.cast_zero,add_zero,zeroStep,e]
  | succ k =>
    simp only [L,f.eq_1,Nat.succ_ne_zero,↓reduceIte,map_zero,zero_add,nextStep,Nat.cast_succ]
    rw [Mlin,mul_add]

private lemma deep (m : ℕ) : ∀ k, m ≤ k → (X:S)^m ∣ U k ∧ (X:S)^m ∣ V k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have p (k : ℕ) (h : m+1 ≤ k) : (X:S)^(m+1) ∣ U k := by
      cases k with
      | zero => omega
      | succ k =>
        rw [urel,L,← mul_add,pow_succ']
        exact mul_dvd_mul_left _ (dvd_add (ih k (by omega)).2
          (dvd_mul_of_dvd_right (ih (k+1) (by omega)).2 _))
    intro k hk
    rw [vrel]
    exact ⟨p k hk,dvd_add (p k hk) (dvd_mul_of_dvd_right (p (k+1) (by omega)) _)⟩

private lemma inv (f : S) : (1-X*f)*invOneSub f=1 := by
  apply PowerSeries.ext;intro n
  rw [sub_mul,one_mul,map_sub,mul_assoc]
  cases n with
  | zero => simp [invOneSub,invOneSubAux]
  | succ n =>
    rw [coeff_one,if_neg (by omega),coeff_succ_X_mul,coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sub_eq_zero]
    simp only [invOneSub,coeff_mk,invOneSubAux]

private abbrev B (m d : ℕ) := stieltjesFold m d 1

private lemma boundStep {i d n : ℕ} {l u : S}
    (h : X^n ∣ l-u+X*(C (stieltjesNum i)*B (i+1) d)*u) :
    X^n ∣ B i (d+1)*l-u := by
  let f := C (stieltjesNum i)*B (i+1) d
  have hu : IsUnit (1-X*f) := by rw [isUnit_iff_constantCoeff];simp
  apply hu.dvd_mul_left.mp
  change X^n ∣ (1-X*f)*(invOneSub f*l-u)
  rw [mul_sub,← mul_assoc,inv,one_mul,sub_mul,one_mul,sub_sub_eq_add_sub]
  rwa [add_sub_right_comm]

-- The adjacent tails are compared by cross multiplication, so no
-- normalization of the series by factorials or powers of X is needed.
private lemma approx (d : ℕ) : ∀ k,
    X^(k+d+1) ∣ B (2*k) d * L k-U k ∧
    X^(k+d+1) ∣ B (2*k+1) d * U k-V k := by
  induction d with
  | zero =>
    intro k
    simp only [B,stieltjesFold,one_mul,add_zero]
    constructor
    · rw [urel,sub_add_cancel_left,pow_succ']
      exact dvd_neg.mpr (mul_dvd_mul_left _ (dvd_mul_of_dvd_right (deep k k le_rfl).2 _))
    · rw [vrel,sub_add_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right (deep _ _ le_rfl).1 _)
  | succ d ih =>
    intro k
    constructor
    · apply boundStep
      have e : stieltjesNum (2*k) = x+k := by
        simp [stieltjesNum,x,show 2*k%2=0 by omega,show 2*k/2=k by omega]
      obtain ⟨a,h⟩ := (ih k).2
      refine ⟨C (x+k)*a,?_⟩
      rw [e,show k+(d+1)+1=k+d+1+1 by omega,pow_succ X (k+d+1)]
      linear_combination X*C (x+k)*h - urel k
    · apply boundStep
      have e : stieltjesNum (2*k+1) = 2*(k+1:R) := by
        rw [stieltjesNum,if_neg (by omega)]
        push_cast
        simp [map_mul,map_ofNat]
        ring
      obtain ⟨a,h⟩ := (ih (k+1)).1
      rw [L,show 2*(k+1)=2*k+1+1 by omega,show k+1+d+1=k+(d+1)+1 by omega] at h
      refine ⟨C (2*(k+1:R))*a,?_⟩
      rw [e]
      linear_combination C (2*(k+1:R))*h - vrel k

theorem OMA.solution : type_of% @OMA.S_oeis_a079641.main := by
  intro n N h
  have a := X_pow_dvd_iff.mp (approx N 0).1 n (by omega)
  rw [L,mul_one,map_sub,sub_eq_zero,row] at a
  exact a

end
