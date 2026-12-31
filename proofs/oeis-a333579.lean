import OMAStatements.S_oeis_a333579

/-! A333579 (Peter Bala). As in A333715 and A362730, compare consecutive
powers by extracting an exponential correction. The logarithmic
derivative here is periodic modulo six. The linear correction vanishes
at multiples of p and the quadratic one has only even degrees, giving
the extra power of p in the first congruence. -/

namespace PeriodSix
open Finset hiding mk
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]
/-- `D p e x` : the rational `x` lies in `p^e * ℤ_(p)`. -/
private def D (p e : ℕ) (x : ℚ) : Prop :=
  ∃ a : ℤ, ∃ b : ℕ, ¬ p ∣ b ∧ x * (b : ℚ) = (p : ℚ) ^ e * (a : ℚ)

private lemma D.zero (e : ℕ) : D p e 0 := ⟨0, 1, hp.out.not_dvd_one, by simp⟩

private lemma D.add {e : ℕ} {x y : ℚ} (hx : D p e x) (hy : D p e y) : D p e (x + y) := by
  obtain ⟨a, b, hb, h⟩ := hx
  obtain ⟨a', b', hb', h'⟩ := hy
  refine ⟨a * b' + a' * b, b * b', ?_, ?_⟩
  · intro hd
    rcases (Nat.Prime.dvd_mul hp.out).mp hd with h1 | h1
    · exact hb h1
    · exact hb' h1
  · push_cast
    linear_combination (b' : ℚ) * h + (b : ℚ) * h'

private lemma D.mul0 {e : ℕ} {x y : ℚ} (hx : D p e x) (hy : D p 0 y) : D p e (x * y) := by
  obtain ⟨a, b, hb, h⟩ := hx
  obtain ⟨a', b', hb', h'⟩ := hy
  refine ⟨a * a', b * b', ?_, ?_⟩
  · intro hd
    rcases (Nat.Prime.dvd_mul hp.out).mp hd with h1 | h1
    · exact hb h1
    · exact hb' h1
  · push_cast
    linear_combination (y * (b' : ℚ)) * h + ((p : ℚ) ^ e * (a : ℚ)) * h'

private lemma D.one : D p 0 (1 : ℚ) := ⟨1, 1, hp.out.not_dvd_one, by simp⟩



private lemma D.sum {ι : Type*} {e : ℕ} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, D p e (f i)) :
    D p e (∑ i ∈ s, f i) :=
  Finset.sum_induction f (D p e) (fun _ _ ha hb => ha.add hb) (D.zero e) h

private lemma D.dvd {e : ℕ} {z : ℤ} (h : D p e (z : ℚ)) : (p : ℤ) ^ e ∣ z := by
  obtain ⟨a, b, hb, h⟩ := h
  have h2 : z * (b : ℤ) = (p : ℤ) ^ e * a := by exact_mod_cast h
  have hc : IsCoprime ((p : ℤ) ^ e) (b : ℤ) := by
    have h3 : Nat.Coprime (p ^ e) b :=
      Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hb)
    have h4 := Nat.isCoprime_iff_coprime.mpr h3
    simpa using h4
  exact hc.dvd_of_dvd_mul_right ⟨a, h2⟩

omit hp in
private lemma D.eq {p e : ℕ} {x y : ℚ} (h : D p e x) (z : x = y) : D p e y := z ▸ h

private lemma D.int (z : ℤ) : D p 0 (z:ℚ) := ⟨z,1,hp.out.not_dvd_one,by simp⟩

open PowerSeries

private noncomputable def th {R : Type} [CommRing R] (f : R⟦X⟧) := X*d⁄dX R f

private lemma ct {R : Type} [CommRing R] (n : ℕ) (f : R⟦X⟧) :
    coeff n (th f) = n * coeff n f := by
  cases n <;> simp [th, coeff_derivative, mul_comm]

private lemma th_exp {R : Type} [CommRing R] (p : ℕ) (h : p ≠ 0) (f : R⟦X⟧) :
    th (expand p h f) = p • expand p h (th f) := by
  ext n
  rw [ct, map_nsmul, coeff_expand, coeff_expand]
  split_ifs with e
  · obtain ⟨m,rfl⟩ := e
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero h), ct, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
  · simp

private lemma unique_eq (F G V : ℚ⟦X⟧)
    (hF : th F = F * V) (hG : th G = G * V)
    (h0 : constantCoeff F = constantCoeff G) (hV : coeff 0 V = 0) : F = G := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 0
    · subst n; simpa using h0
    apply mul_left_cancel₀ (Nat.cast_ne_zero (R := ℚ) |>.mpr h)
    rw [← ct, ← ct, hF, hG, coeff_mul, coeff_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    by_cases l : x.1 < n
    · rw [ih _ l]
    · rw [show x.2 = 0 by omega, hV, mul_zero, mul_zero]

open OMA.S_oeis_a333579

private def P := PowerSeries.map (Int.castRingHom ℚ) f

private lemma pe : (1-X+X^2)*P = 1+X+X^2 := by
  have u : IsUnit (1-X+X^2 : ℤ⟦X⟧) := isUnit_iff_constantCoeff.mpr (by simp)
  have e : (1-X+X^2)*f = 1+X+X^2 := by
    rw [f, mul_left_comm, Ring.mul_inverse_cancel _ u, mul_one]
  simpa [P] using congrArg (PowerSeries.map (Int.castRingHom ℚ)) e

private lemma p0 : constantCoeff P = 1 := by simpa using congrArg constantCoeff pe

private def ell (k : ℕ) : ℚ := if 2 ∣ k then 0 else if 3 ∣ k then -4 else 2
private def L := mk ell
private def psi (p : ℕ) := mk fun k => if p ∣ k then 0 else ell k/k

private lemma th_P (n : ℕ) : th (P^n) = P^n * (n • L) := by
  have a : (1-X^6) * L = 2*X-4*X^3+2*X^5 := by
    ext k
    rw [sub_mul,one_mul,map_sub,coeff_X_pow_mul',map_add,map_sub,
      ← map_ofNat (C (R:=ℚ)) 2,← map_ofNat (C (R:=ℚ)) 4]
    simp only [L,coeff_mk,ell,coeff_C_mul,coeff_X,coeff_X_pow]
    split_ifs <;> norm_num
    all_goals omega
  have b : th P = P * L := by
    have z : (1-X^6:ℚ⟦X⟧) ≠ 0 := fun h => by simpa using congrArg constantCoeff h
    apply mul_left_cancel₀ z
    unfold th
    have h := congrArg (d⁄dX ℚ) pe
    simp [Derivation.leibniz] at h
    linear_combination -P*a + X*(1-X^2)*((1+X+X^2)*h-(1+2*X)*pe)
  induction n with
  | zero => simp [th]
  | succ n ih =>
    rw [pow_succ,succ_nsmul]
    simp only [th,Derivation.leibniz,smul_eq_mul] at ih b ⊢
    linear_combination P*ih + P^n*b

private lemma th_psi {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    th (psi p) = L - expand p hp.ne_zero L := by
  ext k
  rw [ct,map_sub,coeff_expand,psi,L,coeff_mk,coeff_mk,coeff_mk]
  by_cases h : p ∣ k
  · obtain ⟨i,rfl⟩ := h
    have z : ¬2 ∣ p := fun f => (hp.eq_one_or_self_of_dvd 2 f).elim (by omega) (by omega)
    have w : ¬3 ∣ p := fun f => (hp.eq_one_or_self_of_dvd 3 f).elim (by omega) (by omega)
    simp [Nat.mul_div_cancel_left _ hp.pos,ell,Nat.prime_two.dvd_mul,Nat.prime_three.dvd_mul,z,w]
  have n : k ≠ 0 := fun v => h (v ▸ dvd_zero _)
  rw [if_neg h,if_neg h,sub_zero]
  field_simp

private lemma valid (p n : ℕ) : HasSubst (n • psi p) :=
  HasSubst.of_constantCoeff_zero (by
    change constantCoeff (n • psi p) = 0
    simp [psi, -nsmul_eq_mul])

/-- Integrating the odd terms not indexed by multiples of p gives exactly
the correction between two consecutive powers. -/
private lemma split_pow {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (n : ℕ) :
    P^(p*n) = expand p hp.ne_zero (P^n) * (exp ℚ).subst ((p*n) • psi p) := by
  let E := (exp ℚ).subst ((p*n) • psi p)
  let H := expand p hp.ne_zero (P^n)
  let J := expand p hp.ne_zero L
  have d : th E = E * ((p*n) • (L - J)) := by
    rw [show L - J = th (psi p) from (th_psi hp h5).symm]
    unfold E th
    rw [derivative_subst (valid p _), derivative_exp, map_nsmul]
    simp only [nsmul_eq_mul]; ring
  have b : th H = H * ((p*n) • J) := by
    unfold H J
    rw [th_exp, th_P, map_mul, map_nsmul]
    simp only [nsmul_eq_mul, Nat.cast_mul]; ring
  refine unique_eq _ (H*E) _ (th_P _) ?_ ?_ (by simp [L,ell,-nsmul_eq_mul])
  · simp only [th, Derivation.leibniz, smul_eq_mul, nsmul_eq_mul] at d b ⊢
    linear_combination H*d+E*b
  · have h : constantCoeff E = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, show E = _ from rfl, coeff_subst' (valid p _)]
      rw [finsum_eq_single _ 0 (by
        intro i hi
        rw [coeff_zero_eq_constantCoeff_apply, map_pow]
        simp [psi, hi, -nsmul_eq_mul])]
      simp
    simp [h,H,p0]

private def W (p c : ℕ) : ℚ⟦X⟧ := (exp ℚ).subst (c • psi p)

private lemma firstD (i : ℕ) : D p 0 (coeff i (psi p)) := by
  rw [psi,coeff_mk]
  split_ifs with h
  · exact D.zero _
  have n : (i:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun a => h (a ▸ dvd_zero _)
  refine ⟨if 2 ∣ i then 0 else if 3 ∣ i then -4 else 2,i,h,?_⟩
  rw [div_mul_cancel₀ _ n,pow_zero,one_mul]
  unfold ell
  split_ifs <;> norm_num

private lemma psi_int (k i : ℕ) : D p 0 (coeff i (psi p ^ k)) := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero,coeff_one]
    split
    · exact D.one
    · exact D.zero 0
  | succ k ih =>
    rw [pow_succ,coeff_mul]
    exact D.sum _ _ fun _ _ => (ih _).mul0 (firstD _)

/-- Extract the positive-degree terms of the exponential correction. -/
private lemma exp_bound {c k i : ℕ}
    (f : ∀ j : ℕ, 0 < j → D p k ((c:ℚ)^j/j.factorial * coeff i (psi p ^ j))) :
    D p k (coeff i (W p c - 1)) := by
  classical
  have hs := valid p c
  let g (j : ℕ) := coeff j (exp ℚ) • coeff i ((c • psi p)^j)
  have hf : (Function.support g).Finite := coeff_subst_finite' hs (exp ℚ) i
  let s := insert 0 hf.toFinset
  have h : Function.support g ⊆ ↑s := fun _ hi =>
    mem_insert_of_mem (Set.Finite.mem_toFinset hf |>.mpr hi)
  have a : g 0 = coeff i 1 := by simp [g]
  rw [map_sub,W,coeff_subst' hs,finsum_eq_sum_of_support_subset g h,
    ← add_sum_erase s g (mem_insert_self _ _),a,add_sub_cancel_left]
  apply D.sum
  intro j hj
  refine (f j (Nat.pos_of_ne_zero (mem_erase.mp hj).1)).eq ?_
  simp only [g,coeff_exp,Algebra.algebraMap_self_apply,smul_eq_mul,nsmul_eq_mul,
    ← map_natCast (C (R:=ℚ)),mul_pow (C _),← map_pow,coeff_C_mul]
  ring

private lemma extra (h5 : 5 ≤ p) {i : ℕ} (di : p ∣ i) (hi : i ≤ p) :
    coeff i (psi p^2) = 0 := by
  have odd : ¬2 ∣ p := fun d => (hp.out.eq_one_or_self_of_dvd 2 d).elim (by omega) (by omega)
  have z : i=0 ∨ i=p := by
    by_cases h : i=0
    · exact .inl h
    exact .inr (le_antisymm hi (Nat.le_of_dvd (by omega) di))
  rw [sq,coeff_mul]
  refine sum_eq_zero fun ⟨a,b⟩ h => ?_
  have q : a+b=i := HasAntidiagonal.mem_antidiagonal.mp h
  rcases show 2 ∣ a ∨ 2 ∣ b by omega with v|v <;> simp [psi,ell,v]

private def order (r : ℕ) := if r=1 then 3 else 2*r

private lemma wbound (h5 : 5 ≤ p) {r i : ℕ} (hr : 1 ≤ r) (di : p ∣ i) (hi : i ≤ p^r) :
    D p (order r) (coeff i (W p (p^r) - 1)) := by
  apply exp_bound
  intro j hj
  by_cases one : j=1
  · rw [one,pow_one (psi p),psi,coeff_mk,if_pos di,mul_zero]
    exact D.zero _
  by_cases low : j=2 ∧ r=1
  · rw [low.1,extra h5 di (by simpa [low.2] using hi),mul_zero]
    exact D.zero _
  apply D.mul0 _ (psi_int _ _)
  obtain ⟨v,u,hu,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd j.factorial_ne_zero p hp.out.ne_one
  have q := lt_of_le_of_lt (Nat.mul_le_mul_right _ (show 4 ≤ p-1 by omega))
    (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hj.ne')
  have hv := (padicValNat_dvd_iff_le j.factorial_ne_zero).mp (show p^v ∣ j.factorial from ⟨u,e⟩)
  have le : v+order r ≤ r*j := by
    have t := Nat.le_mul_of_pos_left (j-2) hr
    rw [Nat.mul_sub] at t
    have := Nat.mul_le_mul_left r (show 2 ≤ j by omega)
    unfold order
    split
    · subst r; simp; omega
    omega
  refine ⟨(p:ℤ)^(r*j-(v+order r)),u,hu,?_⟩
  have nu : (u:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun z => hu (z ▸ dvd_zero _)
  have np : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [e]
  push_cast
  field_simp
  simp only [← pow_mul,← pow_add]
  congr 1
  omega

private lemma master (h5 : 5 ≤ p) (s : ℕ) :
    (p:ℤ)^(order (s+1)) ∣ a (p^(s+1)) - a (p^s) := by
  let H := expand p hp.out.ne_zero (P^(p^s))
  have low : coeff (p^(s+1)) H = coeff (p^s) (P^(p^s)) := by
    rw [pow_succ',show H = _ from rfl,coeff_expand_mul]
  have eq : P^(p^(s+1)) = H * W p (p^(s+1)) := by
    rw [pow_succ',split_pow hp.out h5]
    rfl
  apply D.dvd
  have aq (m : ℕ) : (a m:ℚ) = coeff m (P^m) := by
    rw [P,← map_pow,coeff_map,eq_intCast,a]
  rw [Int.cast_sub,aq,aq,← low,eq,← map_sub,← mul_sub_one,coeff_mul]
  apply D.sum
  rintro ⟨j,i⟩ h
  have e : j+i=p^(s+1) := HasAntidiagonal.mem_antidiagonal.mp h
  rw [show H = _ from rfl,coeff_expand]
  split_ifs with u
  · have di : p ∣ i := (Nat.dvd_add_right u).mp (by rw [e]; exact dvd_pow_self _ (by omega))
    rw [P,← map_pow,coeff_map,eq_intCast]
    rw [mul_comm]
    exact (wbound h5 (r:=s+1) (by omega) di (by omega)).mul0 (D.int _)
  rw [zero_mul]; exact D.zero _

private lemma a_one : a 1 = 2 := by
  have h := congrArg (coeff 1) pe
  simp [add_mul,sub_mul,coeff_X_pow_mul',p0] at h
  rw [a,pow_one]
  rw [P,coeff_map,eq_intCast] at h
  exact_mod_cast (show ((coeff 1 f:ℤ):ℚ) = 2 by linarith)

end
end PeriodSix

open PeriodSix in
theorem OMA.solution : type_of% @OMA.S_oeis_a333579.main := by
  constructor
  · intro p hp h5
    have := Fact.mk hp
    simpa [order,a_one] using master h5 0
  · rintro p (_|s) hp h5 hs
    · omega
    have := Fact.mk hp
    simpa [order,show s ≠ 0 by omega] using master h5 s
