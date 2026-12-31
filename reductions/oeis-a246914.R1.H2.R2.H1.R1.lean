import OMAReductions.R_oeis_a246914_R1_H2_R2
import Mathlib

/-! Eliminate both prime searches in A246914's largest-prime, exponent-one case.
An Euler product bound puts the multiplier in an interval containing exactly one
integer. The resulting linear equation fixes both candidate primes from the cofactor. -/
-- Credit: @ordinarybob
namespace OMA.R_oeis_a246914_R1_H2_R2_H1_R1

open Finset ArithmeticFunction
open scoped sigma
private def R (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
private lemma rpos {p : ℕ} (hp : 1 < p) : 0  <  R p := by
  unfold R;have h : (1:ℚ) < p := by exact_mod_cast hp
  positivity
private lemma rone {p : ℕ} (hp : 1 < p) : 1  ≤  R p := by
  unfold R;have h : (1:ℚ) < p := by exact_mod_cast hp
  rw [le_div_iff₀ (by linarith)];linarith
private lemma geo_le (p e : ℕ) (hp : 1 < p) : (∑ i ∈ range (e+1),(p:ℚ)^i)  ≤  (p:ℚ)^e*R p := by
  have hp' : (1:ℚ) < p := by exact_mod_cast hp
  have h:=geom_sum_mul (p:ℚ) (e+1)
  rw [pow_succ] at h
  unfold R;rw [←mul_div_assoc,le_div_iff₀ (by linarith)];linarith

lemma telescopes (a : ℕ) : ∏ j∈Icc 3 (a+2),R j=((a:ℚ)+2)/2 := by
  induction a with
  | zero => norm_num
  | succ a ih =>
    have h : Icc 3 (a.succ+2)=insert (a+3) (Icc 3 (a+2)) := by
      ext x;simp only [mem_Icc,mem_insert];omega
    rw [h,prod_insert (by simp only [mem_Icc];omega),ih]
    unfold R;push_cast
    have nz : (a:ℚ)+3-1≠0 := by have := Nat.cast_nonneg (α:=ℚ) a; linarith
    field_simp;ring

lemma abundance_upper {m L : ℕ} (hm : 0 < m) (odd : m%2=1) (hL : 2 ≤ L)
    (lim : ∀ r∈m.primeFactors,r ≤ L) : 2*(σ 1 m)  ≤  m*L := by
  have hs:=sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k:=1) hm.ne'
  simp only [Nat.mul_one] at hs
  have hprod : ((σ 1 m:ℕ):ℚ)= ∏ p∈m.primeFactors,∑ i ∈ range (m.factorization p+1),(p:ℚ)^i := by exact_mod_cast hs
  have hmprod : (m:ℚ)=∏ p ∈ m.primeFactors,(p:ℚ)^m.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hm.ne'
  have le : ((σ 1 m:ℕ):ℚ)  ≤  (∏ p∈m.primeFactors,R p)*m := by
    rw [hprod,hmprod,mul_comm,←prod_mul_distrib]
    apply prod_le_prod (fun p _ => by positivity)
    intro p hp;exact geo_le _ _ (Nat.prime_of_mem_primeFactors hp).one_lt
  have sub : m.primeFactors ⊆ Icc 3 L := by
    intro p pm
    have hp:=(Nat.prime_of_mem_primeFactors pm).two_le
    have d:=Nat.dvd_of_mem_primeFactors pm
    have neq : p≠2 := by intro e;rw [e] at d;have :=Nat.mod_eq_zero_of_dvd d;omega
    exact mem_Icc.mpr ⟨by omega,lim p pm⟩
  have b:=prod_le_prod_of_subset_of_one_le (f:=R) sub
    (fun p pm => (rpos (Nat.prime_of_mem_primeFactors pm).one_lt).le)
    (fun p pm _ => rone (by have :=(mem_Icc.mp pm).1;omega))
  obtain ⟨a,rfl⟩ : ∃ a,L=a+2 := ⟨L-2,by omega⟩
  rw [telescopes] at b
  have l:=le.trans (mul_le_mul_of_nonneg_right b (Nat.cast_nonneg _))
  have res : (2:ℚ)*(σ 1 m:ℕ)  ≤  (m:ℚ)*(a+2) := by linarith only [l]
  exact_mod_cast res

private lemma coefficient {p q m s : ℕ} (pp : p.Prime) (_qpr : q.Prime)
    (hf : 2*p+1=m*q) (high : 5*p+3 ≤ s*(1+q))
    (hd : (p:ℤ) ∣ (m+1:ℤ)*(s:ℤ)-3*m) :
    ∃ k : ℕ,5 ≤ k ∧ s*(1+q)=p*k+3 := by
  obtain ⟨z,hz⟩:=hd
  let j : ℤ := (q:ℤ)*z-2*((s:ℤ)-3)
  have fz : 2*(p:ℤ)+1=(m:ℤ)*q := by exact_mod_cast hf
  have eq : (s:ℤ)*(1+q)=(p:ℤ)*j+3 := by
    dsimp [j];linear_combination (q:ℤ)*hz+((s:ℤ)-3)*fz
  have lb : (5:ℤ)*p+3  ≤  (s:ℤ)*(1+q) := by exact_mod_cast high
  have pos : (0:ℤ) < p := by exact_mod_cast pp.pos
  have j5 : 5 ≤ j := by
    by_contra! small
    have :=mul_lt_mul_of_pos_left small pos;linarith
  have cast : (j.toNat:ℤ)=j := Int.toNat_of_nonneg (by omega)
  refine ⟨j.toNat,by omega,?_⟩
  rw [←cast] at eq;exact_mod_cast eq

lemma unique_multiplier {p q m s k : ℕ} (hm : 3 ≤ m) (hq : 2 ≤ q) (hs : 3 ≤ s) (hk : 5 ≤ k)
    (hf : 2*p+1=m*q) (eq : s*(1+q)=p*k+3)
    (bound : 2*s+m  ≤  m*q) (bound2 : 2*s  ≤  m*m) :
    k=2*s/m+1 ∧ 0 < k*m-2*s ∧ (k*m-2*s)*q=2*s+k-6 := by
  have fz : 2*(p:ℤ)+1=(m:ℤ)*q := by exact_mod_cast hf
  have ez : (s:ℤ)*(1+q)=(p:ℤ)*k+3 := by exact_mod_cast eq
  have bz : 2*(s:ℤ)+m  ≤  (m:ℤ)*q := by exact_mod_cast bound
  have b2 : 2*(s:ℤ)  ≤  (m:ℤ)*m := by exact_mod_cast bound2
  have mm : (3:ℤ) ≤ m := by exact_mod_cast hm
  have qq : (2:ℤ) ≤ q := by exact_mod_cast hq
  have ss : (3:ℤ) ≤ s := by exact_mod_cast hs
  have rel : ((k:ℤ)*m-2*s)*q=2*s+k-6 := by linear_combination -(k:ℤ)*fz-2*ez
  have ident : ((k:ℤ)*m-2*s)*((m:ℤ)*q-1)=2*s*(m+1)-6*m := by linear_combination (m:ℤ)*rel
  have pos : 0  <  (m:ℤ)*q-1 := by nlinarith [mul_le_mul_of_nonneg_right qq (show (0:ℤ) ≤ m by omega)]
  have dpos : 0  <  (k:ℤ)*m-2*s := by
    by_contra! no;have neg:=mul_nonpos_of_nonpos_of_nonneg no pos.le
    have lo:=mul_le_mul_of_nonneg_right ss (show (0:ℤ) ≤ m+1 by omega)
    nlinarith only [neg,lo,ident,mm]
  have dlt : (k:ℤ)*m-2*s  <  m := by
    by_contra! no;have ng:=mul_le_mul_of_nonneg_right no pos.le
    have up:=mul_le_mul_of_nonneg_right bz (show (0:ℤ) ≤ m by omega)
    nlinarith only [ng,up,b2,ident,mm]
  have st : 2*s < k*m := by exact_mod_cast (show 2*(s:ℤ) < (k:ℤ)*m by omega)
  have hi : k*m < 2*s+m := by exact_mod_cast (show (k:ℤ)*m < 2*s+m by omega)
  have prev : (k-1)*m ≤ 2*s := by
    have pre : (k-1)*m+m=k*m := by rw [←Nat.succ_mul,show (k-1).succ=k by omega]
    omega
  have l:=(Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr prev
  have u:=(Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr st
  have nn : 6 ≤ 2*s+k := by omega
  refine ⟨by omega,by omega,?_⟩
  zify [st.le,nn];exact rel

private def coef (m : ℕ) := 2*(σ 1 m)/m+1
private def gap (m : ℕ) := coef m*m-2*(σ 1 m)
private def num (m : ℕ) := 2*(σ 1 m)+coef m-6
private def topPrime (m : ℕ) := num m/gap m
private def lowerPrime (m : ℕ) := (m*topPrime m-1)/2

private lemma gcd_profile {m q s k : ℕ} (eq : 2*s*(q+1)+k=k*m*q+6) :
    ((k=5 ∨ k=7) → Nat.gcd m s=1) ∧ (6 ≤ k → Nat.gcd m s ∣ k-6) := by
  let g:=Nat.gcd m s
  have gM : g ∣ k*m*q := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _) _
  have gS : g ∣ 2*s*(q+1) := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _) _
  have tail (h : 6 ≤ k) : g ∣ k-6 := by
    have id : 2*s*(q+1)+(k-6)=k*m*q := by omega
    exact (Nat.dvd_add_right gS).mp (id.symm ▸ gM)
  constructor
  · rintro (rfl|rfl)
    · have id : 5*m*q+1=2*s*(q+1) := by omega
      exact Nat.dvd_one.mp ((Nat.dvd_add_right gM).mp (id.symm ▸ gS))
    · exact Nat.dvd_one.mp (tail (by decide))
  · exact tail

theorem restrict {p q m : ℕ} (pp : p.Prime) (hq : q.Prime) (hm : 3 ≤ m)
    (top : ∀ r∈m.primeFactors,r < q) (hf : 2*p+1=m*q) (high : 5*p+3 ≤ (σ 1 m)*(1+q))
    (hd : (p:ℤ) ∣ (m+1:ℤ)*(σ 1 m : ℕ)-3*m) :
    m%2=1 ∧ 5 ≤ coef m ∧ coef m%2=1 ∧ 0 < gap m ∧ gap m ∣ num m ∧
    topPrime m=q ∧ lowerPrime m=p ∧
    ((coef m=5 ∨ coef m=7) → Nat.gcd m (σ 1 m)=1) ∧
    (6 ≤ coef m → Nat.gcd m (σ 1 m) ∣ coef m-6) := by
  have q2:=hq.two_le
  have qodd : q%2=1 := by
    by_contra no
    have dv : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
    have dd : 2 ∣ m*q := dvd_mul_of_dvd_right dv _
    rw [←hf] at dd;have :=Nat.mod_eq_zero_of_dvd dd;omega
  have modd : m%2=1 := by
    by_contra no
    have dv : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    have dd : 2 ∣ m*q := dvd_mul_of_dvd_left dv _
    rw [←hf] at dd;have :=Nat.mod_eq_zero_of_dvd dd;omega
  have pneq : p≠2 := by
    intro ep;have :=Nat.mul_le_mul hm q2;omega
  obtain ⟨a,ha⟩:=pp.odd_of_ne_two pneq
  have po : p%2=1 := by omega
  obtain ⟨k,hk,ks⟩:=coefficient pp hq hf high hd
  have ko : k%2=1 := by
    have he:=congrArg (fun z : ℕ => z%2) ks
    change ((σ 1 m)*(1+q))%2=(p*k+3)%2 at he
    have hqe : (1+q)%2=0 := by omega
    rw [Nat.mul_mod,hqe,mul_zero,Nat.zero_mod,Nat.add_mod,Nat.mul_mod,po] at he
    omega
  have sm : m  ≤  σ 1 m := by
    rw [sigma_one_apply]
    exact single_le_sum (f:=fun j : ℕ => j) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self m (by omega))
  have bound:=abundance_upper (by omega : 0 < m) modd (by omega : 2 ≤ q-1)
      (fun r hr => by have :=top r hr;omega)
  have bound2:=abundance_upper (by omega : 0 < m) modd (by omega : 2 ≤ m)
      (fun r hr => Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hr))
  have mq : m*(q-1)+m=m*q := by rw [←Nat.mul_succ,show (q-1).succ=q by omega]
  have ⟨ck,pos,den⟩:=unique_multiplier hm q2 (by omega : 3 ≤ σ 1 m) hk hf ks (by omega) bound2
  change k=coef m at ck
  subst k
  change 0 < gap m at pos
  change gap m*q=num m at den
  have qeq : topPrime m=q := by unfold topPrime;rw [←den,Nat.mul_div_cancel_left _ pos]
  have peq : lowerPrime m=p := by unfold lowerPrime;rw [qeq,←hf];omega
  have eq : 2*(σ 1 m)*(q+1)+coef m=coef m*m*q+6 := by
    nlinarith only [ks,congrArg (fun x : ℕ => x*coef m) hf]
  refine ⟨modd,hk,ko,pos,⟨q,den.symm⟩,qeq,peq,?_⟩
  exact gcd_profile eq

/-- For multipliers five and seven the cofactor is coprime to its divisor sum. -/
def H1 : Prop := ∀ m : ℕ, 3 ≤ m → m % 2 = 1 → (coef m = 5 ∨ coef m = 7) →
    Nat.gcd m (σ 1 m) = 1 → 0 < gap m → gap m ∣ num m →
    (∀ r ∈ m.primeFactors, r < topPrime m) → ¬ ((topPrime m).Prime ∧ (lowerPrime m).Prime)

/-- All larger multipliers are odd and the common divisor divides their difference from six. -/
def H2 : Prop := ∀ m : ℕ, 3 ≤ m → m % 2 = 1 → 9 ≤ coef m → coef m % 2 = 1 →
    Nat.gcd m (σ 1 m) ∣ coef m - 6 → 0 < gap m → gap m ∣ num m →
    (∀ r ∈ m.primeFactors, r < topPrime m) → ¬ ((topPrime m).Prime ∧ (lowerPrime m).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a246914_R1_H2_R2.H1 := by
  intro h1 h2 p q m hp hq hm hl hf hh hd
  obtain ⟨od, ge, ko, pos, dv, qEq, pEq, gs, gb⟩ := restrict hp hq hm hl hf hh hd
  have order : ∀ r ∈ m.primeFactors, r < topPrime m := by simpa only [qEq] using hl
  have both : (topPrime m).Prime ∧ (lowerPrime m).Prime := by simpa only [qEq, pEq] using And.intro hq hp
  by_cases small : coef m = 5 ∨ coef m = 7
  · exact h1 m hm od small (gs small) pos dv order both
  · have hi : 9 ≤ coef m := by omega
    exact h2 m hm od hi ko (gb (by omega)) pos dv order both

end OMA.R_oeis_a246914_R1_H2_R2_H1_R1
