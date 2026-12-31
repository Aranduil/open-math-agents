import OMAStatements.S_oeis_a350383

-- Credit: @yongukpark

/-! Following A333579, use the Euler derivative to compare powers
by a formal exponential. Invariance of the logarithmic derivative
makes the linear correction vanish at multiples of p. This condition
is stable under products and inverses. -/

namespace PeriodicLog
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

private abbrev φ := PowerSeries.map (Int.castRingHom ℚ)

/-- An integral unit with logarithmic derivative invariant under
taking every p-th coefficient. -/
private def Good (p : ℕ) (P : ℚ⟦X⟧) : Prop :=
  ∃ (F L : ℤ⟦X⟧), IsUnit F ∧ φ F = P ∧ constantCoeff L = 0 ∧
    (∀ i, coeff (p*i) L = coeff i L) ∧ th P = P * φ L

private def psi (p : ℕ) (L : ℤ⟦X⟧) : ℚ⟦X⟧ :=
  mk fun i => if p ∣ i then 0 else (coeff i L:ℤ)/ (i:ℚ)

private lemma valid (p : ℕ) (L : ℤ⟦X⟧) (n : ℕ) : HasSubst (n • psi p L) :=
  HasSubst.of_constantCoeff_zero (by
    change constantCoeff (n • psi p L) = 0
    simp [psi,-nsmul_eq_mul])

private lemma th_psi (L : ℤ⟦X⟧) (hl : ∀ i, coeff (p*i) L = coeff i L) :
    th (psi p L) = φ L - expand p hp.out.ne_zero (φ L) := by
  ext k
  rw [ct,map_sub,coeff_expand,psi,coeff_mk,coeff_map,coeff_map]
  by_cases h : p ∣ k
  · obtain ⟨i,rfl⟩ := h
    simp [Nat.mul_div_cancel_left _ hp.out.pos,hl]
  have n : k ≠ 0 := fun v => h (v ▸ dvd_zero _)
  rw [if_neg h,if_neg h,eq_intCast,sub_zero]
  field_simp

private def W (p : ℕ) (L : ℤ⟦X⟧) (c : ℕ) : ℚ⟦X⟧ := (exp ℚ).subst (c • psi p L)

private lemma split_pow {F L : ℤ⟦X⟧} (hp2 : p ≠ 2)
    (hf : IsUnit F) (lz : constantCoeff L = 0)
    (hl : ∀ i, coeff (p*i) L = coeff i L) (d : th (φ F) = φ F * φ L) (n : ℕ) :
    φ F^(p*n) = expand p hp.out.ne_zero (φ F^n) * W p L (p*n) := by
  let P := φ F
  let E := W p L (p*n)
  let H := expand p hp.out.ne_zero (P^n)
  let J := expand p hp.out.ne_zero (φ L)
  have hP (k : ℕ) : th (P^k) = P^k * (k • φ L) := by
    change th P = P * φ L at d
    induction k with
    | zero => simp [th]
    | succ k ih =>
      rw [pow_succ,succ_nsmul]
      simp only [th,Derivation.leibniz,smul_eq_mul] at ih d ⊢
      linear_combination P*ih + P^k*d
  have a : th E = E * ((p*n) • (φ L-J)) := by
    rw [show φ L-J = th (psi p L) from (th_psi L hl).symm]
    unfold E W th
    rw [derivative_subst (valid p L _),derivative_exp,map_nsmul]
    simp only [nsmul_eq_mul]; ring
  have b : th H = H * ((p*n) • J) := by
    unfold H J
    rw [th_exp,hP,map_mul,map_nsmul]
    simp only [nsmul_eq_mul,Nat.cast_mul]; ring
  refine unique_eq _ (H*E) _ (hP _) ?_ ?_ (by simp [φ,lz,-nsmul_eq_mul])
  · simp only [th,Derivation.leibniz,smul_eq_mul,nsmul_eq_mul] at a b ⊢
    linear_combination H*a+E*b
  · have h : constantCoeff E = 1 := by
      unfold E W
      rw [← coeff_zero_eq_constantCoeff_apply,coeff_subst' (valid p L _)]
      rw [finsum_eq_single _ 0 (by
        intro i hi
        rw [coeff_zero_eq_constantCoeff_apply, map_pow]
        simp [psi,hi,-nsmul_eq_mul])]
      simp
    have u : constantCoeff P ^ p = constantCoeff P := by
      unfold P
      rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply]
      rcases Int.isUnit_iff.mp (hf.map constantCoeff) with e|e
      · simp [e]
      · simp [e,(hp.out.odd_of_ne_two hp2).neg_one_pow]
    change constantCoeff (P^(p*n)) = _
    simp [h,H,pow_mul,u]

variable {L : ℤ⟦X⟧}

private lemma firstD (i : ℕ) : D p 0 (coeff i (psi p L)) := by
  rw [psi,coeff_mk]
  split_ifs with h
  · exact D.zero _
  have z : (i:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun a => h (a ▸ dvd_zero _)
  exact ⟨coeff i L,i,h,by rw [div_mul_cancel₀ _ z,pow_zero,one_mul]⟩

private lemma psi_int (k i : ℕ) : D p 0 (coeff i (psi p L ^ k)) := by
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
    (f : ∀ j : ℕ, 0 < j → D p k ((c:ℚ)^j/j.factorial * coeff i (psi p L ^ j))) :
    D p k (coeff i (W p L c - 1)) := by
  classical
  have hs := valid p L c
  let g (j : ℕ) := coeff j (exp ℚ) • coeff i ((c • psi p L)^j)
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

private lemma wbound (hp2 : p ≠ 2) {r i : ℕ} (hr : 1 ≤ r) (di : p ∣ i) :
    D p (2*r) (coeff i (W p L (p^r) - 1)) := by
  apply exp_bound
  intro j hj
  by_cases one : j=1
  · rw [one,pow_one (psi p L),psi,coeff_mk,if_pos di,mul_zero]
    exact D.zero _
  apply D.mul0 _ (psi_int _ _)
  obtain ⟨v,u,hu,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd j.factorial_ne_zero p hp.out.ne_one
  have q := lt_of_le_of_lt (Nat.mul_le_mul_right _ (show 2 ≤ p-1 by have := hp.out.two_le; omega))
    (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hj.ne')
  have hv := (padicValNat_dvd_iff_le j.factorial_ne_zero).mp (show p^v ∣ j.factorial from ⟨u,e⟩)
  have le : v+2*r ≤ r*j := by
    have t := Nat.le_mul_of_pos_left (j-2) hr
    rw [Nat.mul_sub] at t
    have := Nat.mul_le_mul_left r (show 2 ≤ j by omega)
    omega
  refine ⟨(p:ℤ)^(r*j-(v+2*r)),u,hu,?_⟩
  have nu : (u:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun z => hu (z ▸ dvd_zero _)
  have np : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [e]
  push_cast
  field_simp
  simp only [← pow_mul,← pow_add]
  congr 1
  omega

private lemma master (hp2 : p ≠ 2) {P : ℚ⟦X⟧} (hP : Good p P) (k s : ℕ) :
    ∃ z : ℤ, coeff (p*k) (P^(p^(s+1))) - coeff k (P^(p^s)) = (p:ℚ)^(2*(s+1))*z := by
  obtain ⟨F,L,hf,rfl,lz,hl,d⟩ := hP
  let H := expand p hp.out.ne_zero (φ F^(p^s))
  have low : coeff (p*k) H = coeff k (φ F^(p^s)) := coeff_expand_mul _ _ _ _
  have eq : φ F^(p^(s+1)) = H * W p L (p^(s+1)) := by
    rw [pow_succ',split_pow hp2 hf lz hl d]
  have u : D p (2*(s+1)) (coeff (p*k) (φ F^(p^(s+1))) - coeff k (φ F^(p^s))) := by
    rw [← low,eq,← map_sub,← mul_sub_one,coeff_mul]
    apply D.sum
    rintro ⟨j,i⟩ h
    have e : j+i=p*k := HasAntidiagonal.mem_antidiagonal.mp h
    rw [show H = _ from rfl,coeff_expand]
    split_ifs with v
    · have di : p ∣ i := (Nat.dvd_add_right v).mp (by rw [e]; exact dvd_mul_right p _)
      rw [← map_pow,coeff_map,eq_intCast,mul_comm (G:=ℚ)]
      exact (wbound hp2 (r:=s+1) (by omega) di).mul0 (D.int _)
    rw [zero_mul]; exact D.zero _
  rw [← map_pow,← map_pow,coeff_map,coeff_map,eq_intCast,eq_intCast,← Int.cast_sub] at u ⊢
  obtain ⟨z,hz⟩ := u.dvd
  exact ⟨z,by rw [hz];push_cast;ring⟩

omit hp in
private lemma Good.mul {A B : ℚ⟦X⟧} (a : Good p A) (b : Good p B) : Good p (A*B) := by
  obtain ⟨F,L,hf,rfl,lz,hl,d⟩ := a
  obtain ⟨G,M,hg,rfl,mz,hm,e⟩ := b
  refine ⟨F*G,L+M,hf.mul hg,map_mul _ _ _,by simp [lz,mz],fun i => by simp [hl,hm],?_⟩
  rw [map_add]
  simp only [th,Derivation.leibniz,smul_eq_mul] at d e ⊢
  linear_combination φ G*d + φ F*e

omit hp in
private lemma Good.pow {A : ℚ⟦X⟧} (a : Good p A) (n : ℕ) : Good p (A^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ⟨1,0,isUnit_one,map_one _,by simp,by simp,by simp [th]⟩
  | succ n ih => rw [pow_succ]; exact ih.mul a

omit hp in
private lemma Good.quot {A B C : ℚ⟦X⟧} (a : Good p A) (b : Good p B) (e : B*C=A) :
    Good p C := by
  obtain ⟨F,L,hf,rfl,lz,hl,d⟩ := a
  obtain ⟨G,M,hg,rfl,mz,hm,f⟩ := b
  obtain ⟨I,u⟩ := hg.exists_right_inv
  have v := congrArg φ u
  rw [map_mul,map_one] at v
  have hi : IsUnit I := isUnit_of_mul_isUnit_right (u ▸ isUnit_one)
  have z : φ G ≠ 0 := (hg.map φ).ne_zero
  refine ⟨I*F,L-M,hi.mul hf,?_,by simp [lz,mz],fun i => by simp [hl,hm],?_⟩
  · rw [map_mul,← e,← mul_assoc,mul_comm (φ I),v,one_mul]
  rw [map_sub]
  apply mul_left_cancel₀ z
  rw [← e] at d
  simp only [th,Derivation.leibniz,smul_eq_mul] at d f ⊢
  linear_combination d-C*f

private lemma base {d : ℕ} (hd : 0 < d) (lt : d < p) : Good p (X^d-1) := by
  let l := fun i : ℕ => if i=0 ∨ ¬ d ∣ i then (0:ℤ) else -(d:ℤ)
  have co := (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd lt)).symm
  have hp0 := hp.out.ne_zero
  refine ⟨X^d-1,mk l,isUnit_iff_constantCoeff.mpr (by simp [hd.ne']),?_,by simp [l],?_,?_⟩
  · simp [φ]
  · intro i
    simp [l,hp0,co.dvd_mul_left]
  ext i
  rw [ct,map_sub,coeff_X_pow,coeff_one,sub_mul,one_mul,map_sub,coeff_X_pow_mul']
  simp only [φ,coeff_map,eq_intCast,coeff_mk]
  by_cases h : d ≤ i
  · rw [if_pos h]
    have b := Nat.dvd_sub_iff_left h (dvd_refl d)
    by_cases e : i=d
    · simp [l,e,hd.ne']
    · simp [l,e,show i ≠ 0 by omega,show i-d ≠ 0 by omega,b]
  · have u : d ∣ i → i=0 := fun v => by by_contra w; exact h (Nat.le_of_dvd (by omega) v)
    rw [if_neg h]
    by_cases e : i=0
    · simp [e,l]
    simp [l,e,mt u e,show i ≠ d by omega]

private lemma transfer {P : ℚ⟦X⟧} (a : Good p P) (hp2 : p ≠ 2) (k n r : ℕ) (hr : 0 < r) :
    ∃ z : ℤ, coeff (k*(n*p^r)) (P^(n*p^r)) - coeff (k*(n*p^(r-1))) (P^(n*p^(r-1))) =
      (p:ℚ)^(2*r)*z := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [Nat.succ_sub_one,show k*(n*p^(s+1))=p*(k*(n*p^s)) by ring,pow_mul P n,pow_mul P n]
  exact master hp2 (a.pow n) _ s

private lemma concrete (hp2 : p ≠ 2) {d : ℕ} (hd : 0 < d) (lt : d < p)
    (G : ℤ⟦X⟧) (e : (X^d-1)*G=X-1) (n r : ℕ) (hr : 0 < r) :
    (p:ℤ)^(2*r) ∣ coeff (n*p^r) (G^(n*p^r)) - coeff (n*p^(r-1)) (G^(n*p^(r-1))) := by
  have a : Good p (φ G) := (base (by decide : 0<1) hp.out.one_lt).quot (base hd lt)
    (by simpa [φ] using congrArg φ e)
  obtain ⟨z,hz⟩ := transfer a hp2 1 n r hr
  rw [one_mul,one_mul,← map_pow,← map_pow,coeff_map,coeff_map,eq_intCast,eq_intCast] at hz
  exact ⟨z,by exact_mod_cast hz⟩

open OMA.S_oeis_a350383

private lemma unit_good : Good p 1 := by
  simpa only [pow_zero] using (base (by decide : 0<1) hp.out.one_lt).pow 0

private lemma Good.inv {A : ℚ⟦X⟧} (a : Good p A) : Good p A⁻¹ := by
  have b := a
  obtain ⟨F,_,u,e,_⟩ := b
  have z : constantCoeff A ≠ 0 := by rw [← e]; exact ((u.map φ).map constantCoeff).ne_zero
  exact unit_good.quot a (PowerSeries.mul_inv_cancel _ z)

private lemma cycl (d : ℕ) (hd : 0 < d) (lt : d < p) : Good p (cyc d) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have a : Good p (∏ i ∈ Nat.properDivisors d, cyc i) := by
      refine prod_induction _ _ (fun _ _ => Good.mul) unit_good ?_
      intro i hi
      obtain ⟨v,l⟩ := Nat.mem_properDivisors.mp hi
      exact ih i l (Nat.pos_of_dvd_of_pos v hd) (by omega)
    apply (base hd lt).quot a
    have h := congrArg (Polynomial.coeToPowerSeries.ringHom (R:=ℚ))
      (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hd ℚ)
    rw [← Nat.cons_self_properDivisors hd.ne',prod_cons,map_mul,map_prod] at h
    rw [mul_comm]
    simpa [cyc,Polynomial.coeToPowerSeries.ringHom_apply] using h

private lemma factors (S : Multiset ℕ) (hs : ∀ d ∈ S, 0 < d) (hlt : S.sum < p) :
    Good p (S.map cyc).prod := by
  refine Multiset.prod_induction _ _ (fun _ _ => Good.mul) unit_good ?_
  intro x hx
  obtain ⟨d,hd,rfl⟩ := Multiset.mem_map.mp hx
  exact cycl d (hs d hd) (lt_of_le_of_lt (Multiset.le_sum_of_mem hd) hlt)

omit hp in
private lemma comp (G H : Multiset ℕ) (m : ℤ) (n : ℕ) :
    fpow G H (m*n) = fpow G H m ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [fpow]
  unfold fpow
  by_cases u : 0 ≤ m
  · rw [if_pos (mul_nonneg u (by positivity)),if_pos u,Int.toNat_mul,Int.toNat_natCast,pow_mul] <;> omega
  rw [if_neg (not_le.mpr (mul_neg_of_neg_of_pos (lt_of_not_ge u) (by positivity))),
    if_neg u,← neg_mul,Int.toNat_mul,Int.toNat_natCast,pow_mul] <;> omega

end
end PeriodicLog

open OMA.S_oeis_a350383 PowerSeries PeriodicLog in
theorem OMA.solution : type_of% @OMA.S_oeis_a350383.main := by
  constructor
  · intro p hp h5 n r hn hr
    have := Fact.mk hp
    let D := (1+X+X^2:ℤ⟦X⟧)
    let G := PowerSeries.invOfUnit D 1
    have e : (X^3-1)*G = X-1 := by
      have u : D*G = 1 := PowerSeries.mul_invOfUnit _ _ (by simp [D])
      rw [show X^3-1=(X-1)*D by unfold D; ring,mul_assoc,u,mul_one]
    exact concrete (p:=p) (by omega) (by decide : 0<3) (by omega) G e n r hr
  intro k hk m G H hg hh
  refine ⟨G.sum+H.sum+2,?_⟩
  intro p hp lt n r hn hr
  have := Fact.mk hp
  have a : Good p (f G H) := (factors G hg (by omega)).mul (factors H hh (by omega)).inv
  have b : Good p (fpow G H m) := by
    unfold fpow
    split
    · exact a.pow _
    · exact a.inv.pow _
  rw [gen,gen,PeriodicLog.comp,PeriodicLog.comp]
  exact transfer b (by omega) k n r hr
