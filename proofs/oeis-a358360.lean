import OMAStatements.S_oeis_a358360

open OMA.S_oeis_a358360 Polynomial Finset

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private abbrev v := padicValNat 3
private def termD (n j : ℕ) :=
  n.choose j * (n-j).choose (n-2*j) * 2^j * 3^(n-2*j)

private lemma linearP (c n k : ℕ) (h : k ≤ n) :
    ((C c * X + 1 : ℕ[X])^n).coeff k = n.choose k * c^k := by
  rw [add_pow,finsetSum_coeff]
  simp only [one_pow,mul_one,mul_pow,← C_pow,← C_eq_natCast,coeff_mul_C,coeff_C_mul_X_pow]
  rw [sum_eq_single_of_mem k (mem_range.mpr (by omega))]
  · simp [mul_comm]
  intro i _ hi
  simp [Ne.symm hi]

private lemma expansionD (n) : D n = ∑ j ∈ range (n/2+1),termD n j := by
  have g : D n = (((C 2*X+1) * (X+1) : ℕ[X])^n).coeff n := by
    rw [mul_pow,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => ((C 2*X+1 : ℕ[X])^n).coeff i * ((X+1 : ℕ[X])^n).coeff j) n]
    refine sum_congr rfl fun k hk => ?_
    have h : k ≤ n := by simpa using hk
    rw [linearP _ _ _ h,coeff_X_add_one_pow,Nat.choose_symm h]
    simp
    ring
  have e : (C 2*X+1)*(X+1 : ℕ[X]) = C 2*X^2 + (C 3*X+1) := by simp;ring
  rw [g,e,add_pow,finsetSum_coeff]
  symm
  apply sum_subset_zero_on_sdiff (range_mono (show n/2+1 ≤ n+1 by omega))
  · intro j hj
    simp only [mem_sdiff,mem_range] at hj
    rw [mul_pow,← pow_mul,← C_pow,← C_eq_natCast,coeff_mul_C,mul_assoc,coeff_C_mul,
      coeff_X_pow_mul',if_neg (by omega)]
    simp
  · intro j hj
    rw [mem_range] at hj
    rw [mul_pow,← pow_mul,← C_pow,← C_eq_natCast,coeff_mul_C,mul_assoc,coeff_C_mul,
      coeff_X_pow_mul',if_pos (by omega),linearP _ _ _ (by omega)]
    rw [Nat.cast_id]
    unfold termD
    ring

private abbrev F (n : ℕ) := v n.factorial
private lemma valC {n k : ℕ} (h : k ≤ n) :
    v (n.choose k) + F k + F (n-k) = F n := by
  have a := (Nat.choose_pos h).ne'
  have e := congrArg (padicValNat 3) (Nat.choose_mul_factorial_mul_factorial h)
  rwa [padicValNat.mul (by positivity) (by positivity),padicValNat.mul a (by positivity)] at e

private lemma valTerm {n j : ℕ} (h : j ≤ n/2) :
    termD n j ≠ 0 ∧ v (termD n j) + 2*F j + F (n-2*j) = F n + (n-2*j) := by
  have u : j ≤ n := by omega
  have l : n-2*j ≤ n-j := by omega
  have a := (Nat.choose_pos u).ne'
  have b := (Nat.choose_pos l).ne'
  unfold termD
  refine ⟨by positivity,?_⟩
  have y := valC l
  rw [show n-j-(n-2*j)=j by omega] at y
  have z := valC u
  unfold v at *
  rw [padicValNat.mul (by positivity) (by positivity),padicValNat.mul (by positivity) (by positivity),
    padicValNat.mul a b,padicValNat.pow,padicValNat.pow,padicValNat_self,
    padicValNat.eq_zero_of_not_dvd (show ¬3 ∣ 2 by decide)]
  omega

-- All terms except the last contain an extra factor of three.
private lemma mainD (n : ℕ) : a n + 2*F (n/2) = F n + n%2 := by
  obtain ⟨nz,e⟩ := valTerm (n:=n) le_rfl
  have z : F (n-2*(n/2))=0 := by
    rcases (show n-2*(n/2)=0 ∨ n-2*(n/2)=1 by omega) with t|t <;> simp [t,F,v]
  let k := v (termD n (n/2))
  let s := ∑ j ∈ range (n/2),termD n j
  have d : 3^(k+1) ∣ s := by
    apply dvd_sum
    intro j hj
    rw [mem_range] at hj
    obtain ⟨u,w⟩ := valTerm (n:=n) hj.le
    have b : 2*F (n-2*j) < n-2*j :=
      sub_one_mul_padicValNat_factorial_lt_of_ne_zero (p:=3) (by omega)
    have c : F j ≤ F (n/2) := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp
      (dvd_trans pow_padicValNat_dvd (Nat.factorial_dvd_factorial hj.le))
    apply (padicValNat_dvd_iff_le u).mpr
    change v (termD n (n/2))+1 ≤ v (termD n j)
    omega
  have ne : s + termD n (n/2) ≠ 0 := by omega
  have l : k ≤ v (s+termD n (n/2)) := (padicValNat_dvd_iff_le ne).mp
    (dvd_add (dvd_trans (Nat.pow_dvd_pow 3 (Nat.le_succ _)) d) pow_padicValNat_dvd)
  have u : ¬ k+1 ≤ v (s+termD n (n/2)) := fun h =>
    pow_succ_padicValNat_not_dvd (p:=3) nz ((Nat.dvd_add_right d).mp
      ((padicValNat_dvd_iff_le ne).mpr h))
  rw [a,expansionD,sum_range_succ]
  change v (s+termD n (n/2)) + _ = _
  unfold k at *
  omega

private lemma succF (m : ℕ) : F (m+1)=v (m+1)+F m := by
  unfold F v
  rw [Nat.factorial_succ,padicValNat.mul (by omega) (by positivity)]

private lemma evenD (m) : a (2*m) = A000989 m := by
  have h := mainD (2*m)
  have t := valC (n:=2*m) (k:=m) (by omega)
  rw [show 2*m-m=m by omega] at t
  change _ = v _
  rw [show 2*m/2=m by omega] at h
  omega

private lemma oddD (m) : a (2*m+1)=a (2*m)+1+v (2*m+1) := by
  have h := mainD (2*m+1)
  have t := mainD (2*m)
  rw [succF,show (2*m+1)/2=2*m/2 by omega] at h
  omega

private lemma doubleV {k : ℕ} (h : k ≠ 0) : v (2*k)=v k := by
  simp [v,padicValNat.mul (show 2 ≠ 0 by decide) h,
    padicValNat.eq_zero_of_not_dvd (show ¬3 ∣ 2 by decide)]

private lemma stepD (m) : a (2*(m+1))+1+v (m+1) = a (2*m+1) := by
  have h := mainD (2*(m+1))
  have t := mainD (2*m+1)
  rw [show 2*(m+1)/2=m+1 by omega,succF] at h
  have u : F (2*(m+1))=v (m+1)+F (2*m+1) := by
    rw [← doubleV (Nat.succ_ne_zero m),show 2*(m+1)=2*m+1+1 by omega,succF]
  rw [show (2*m+1)/2=m by omega] at t
  omega

private lemma auxD (m : ℕ) : A254046 (m+1)=1+v (2*m+1) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [A254046]
    split
    · rw [show (m+1+1)/3=(m-1)/3+1 by omega,ih _ (by omega),
        show 2*m+1=3*(2*((m-1)/3)+1) by omega]
      unfold v
      rw [padicValNat.mul (by decide) (by omega),padicValNat_self]
    simp [v,padicValNat.eq_zero_of_not_dvd (show ¬3 ∣ 2*m+1 by omega)]

private lemma altD (n) :
    (a n:ℤ) = ∑ k ∈ Icc 1 n,(-1:ℤ)^(k+1)*A051064 k := by
  induction n with
  | zero =>
    have := mainD 0
    simp [F,v] at this
    simp [this]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega),← ih,A051064,padicValNat.mul (by decide) (by omega),
      padicValNat_self]
    rcases Nat.even_or_odd n with ⟨m,rfl⟩|⟨m,rfl⟩
    · rw [← two_mul,oddD,show 2*m+1+1=2*(m+1) by omega,pow_mul]
      simp [v,add_assoc]
    rw [show 2*m+1+1=2*(m+1) by omega,pow_succ,pow_mul]
    have h := stepD m
    have t := doubleV (k:=m+1) (by omega)
    simp
    unfold v at *
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a358360.main := by
  refine ⟨altD,?_,?_,evenD,fun n => by rw [oddD,evenD,auxD,add_assoc]⟩
  · intro n
    have h := mainD n
    unfold F v at h
    have b := Nat.log_le_self 3 n
    have c := Nat.log_le_self 3 (n/2)
    rw [padicValNat_factorial (b:=n+1) (by omega),padicValNat_factorial (b:=n+1) (by omega)] at h
    rw [sum_range_eq_add_Ico _ (by omega),pow_zero,Nat.div_one]
    apply Nat.add_right_cancel (m:=2 * ∑ k ∈ Ico 1 (n+1),n/2/3^k)
    rw [h,add_comm _ (n%2),add_assoc, mul_sum,← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [Nat.div_div_eq_div_mul,mul_comm 2 (3^k),← Nat.div_div_eq_div_mul]
    omega
  intro n
  rcases Nat.even_or_odd n with ⟨m,rfl⟩|⟨m,rfl⟩
  · have u := Nat.ModEq.pow m (show 4 ≡ 1 [MOD 3] by decide)
    rw [one_pow,Nat.ModEq] at u
    rw [← two_mul,evenD,show (2*m+1)/2=m by omega,A168570,pow_succ,pow_mul]
    rw [show 2^2=4 by rfl,padicValNat.eq_zero_of_not_dvd (show ¬3 ∣ 4^m*2-1 by omega),add_zero]
  rw [show 2*m+1+1=2*(m+1) by omega,show 2*(m+1)/2=m+1 by omega,
    ← evenD,← stepD,A168570,pow_mul]
  have e := padicValNat.pow_sub_pow (p:=3) (show Odd 3 from ⟨1,rfl⟩)
    (show 1 < 4 by decide) (by decide) (by decide) (Nat.succ_ne_zero m)
  rw [one_pow,show 4-1=3 by rfl,padicValNat_self] at e
  rw [show 2^2=4 by rfl,e,add_assoc]
