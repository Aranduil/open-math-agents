import OMAReductions.R_oeis_a046061_R1
import Mathlib

/-! Removing a complete prime power from a six-perfect number determines the
removed prime and its exponent from the remaining cofactor. The two cases
correspond to reduced denominator one and reduced denominator greater than one. -/
-- Credit: @ordinarybob
namespace OMA.R_oeis_a046061_R1_H1_R1
open Finset ArithmeticFunction
open scoped sigma
private def G (p e : ℕ) := ∑ j ∈ range e, p^j
private def common (m : ℕ) := Nat.gcd (σ 1 m) (6*m)
private def U (m : ℕ) := (σ 1 m)/common m
private def V (m : ℕ) := (6*m-σ 1 m)/common m
private def candidate (m : ℕ) := 1+(U m-1)/V m

private theorem geometric_succ (p e : ℕ) : G p (e+1)=G p e + p^e := sum_range_succ _ _
private theorem geometric_forward (p e : ℕ) : G p (e+1)=p*G p e+1 := by
  unfold G;rw [Finset.sum_range_succ', Finset.mul_sum];simp [pow_succ',add_comm]
private theorem geometric_index {p : ℕ} (hp : p.Prime) (e : ℕ) : G p e*(p-1)+1=p^e := by
  induction e with
  | zero => simp [G]
  | succ e ih =>
    rw [geometric_forward,pow_succ']
    have h := Nat.sub_add_cancel hp.one_le
    nlinarith only [ih,h,congrArg (fun z : ℕ => p*z) ih]
private theorem geo_coprime {p e : ℕ} (hp : p.Prime) (he : 0 < e) : (p^e).Coprime (G p e) := by
  apply Nat.Coprime.pow_left
  apply hp.coprime_iff_not_dvd.mpr
  cases e with
  | zero => omega
  | succ j =>
    rw [geometric_forward]
    intro dv
    have v : p∣p*G p j := dvd_mul_right _ _
    have one := (Nat.dvd_add_right v).mp dv
    exact hp.not_dvd_one one

private theorem profile {p m e : ℕ} (hp : p.Prime) (hm : 0 < m) (he : 0 < e)
    (hs : (σ 1 m)*(G p e+p^e)=6*m*p^e) :
    σ 1 m  <  6*m ∧ U m=p^e ∧ V m=G p e ∧ 0 < V m ∧
      V m ∣ U m-1 ∧ candidate m=p := by
  have wp : 0 < p^e := Nat.pow_pos hp.pos
  have tg : 0 < G p e := by cases e with | zero => omega | succ e => rw [geometric_forward]; omega
  have cop := Nat.coprime_add_self_right.mpr (geo_coprime hp he)
  have v : p^e ∣ (σ 1 m)*(G p e+p^e) := hs.symm ▸ dvd_mul_left _ _
  obtain ⟨c,hc⟩ := cop.dvd_of_dvd_mul_right v
  have cm : 6*m=c*(G p e+p^e) := by
    apply Nat.eq_of_mul_eq_mul_right wp
    rw [←hs,hc];ring
  have cp : 0 < c := by
    apply Nat.pos_of_ne_zero
    intro z
    rw [z,zero_mul] at cm
    omega
  have gc : common m=c := by
    unfold common
    rw [hc,cm,mul_comm (p^e) c,Nat.gcd_mul_left, cop.gcd_eq_one,mul_one]
  have diff : 6*m=(σ 1 m)+c*G p e := by rw [hc,cm];ring
  have UU : U m=p^e := by unfold U;rw [gc,hc,Nat.mul_div_cancel _ cp]
  have VV : V m=G p e := by
    unfold V;rw [gc,diff,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ cp]
  have idx := geometric_index hp e
  have bal : U m-1=V m*(p-1) := by rw [UU,VV];omega
  refine ⟨by have := Nat.mul_pos cp tg;omega,UU,VV,VV ▸ tg,⟨p-1,bal⟩,?_⟩
  unfold candidate;rw [bal,Nat.mul_div_cancel_left _ (VV ▸ tg)]
  have := hp.one_le;omega

/-- The cofactor profile also suffices for an actual six-perfect extension. -/
theorem reconstruct {m p e : ℕ} (hm : 0 < m) (hp : p.Prime) (co : m.Coprime p)
    (h : σ 1 m  <  6*m) (hu : U m=p^e) (hv : V m=G p e) :
    σ 1 (m*p^e) = 6*(m*p^e) := by
  have gs := Nat.gcd_dvd_left (σ 1 m) (6*m)
  have gd := Nat.dvd_sub (Nat.gcd_dvd_right (σ 1 m) (6*m)) gs
  have s : p^e*common m=σ 1 m := by rw [←hu];exact Nat.div_mul_cancel gs
  have d : G p e*common m=6*m-σ 1 m := by rw [←hv];exact Nat.div_mul_cancel gd
  have eq : 6*m=G p e*common m + p^e*common m := by omega
  rw [isMultiplicative_sigma.map_mul_of_coprime (co.pow_right e),sigma_one_apply_prime_pow hp]
  change (σ 1 m)*G p (e+1)=_
  rw [geometric_succ,←s,←Nat.mul_assoc,eq];ring

private theorem stripped {n p : ℕ} (hn : 0 < n) (sn : σ 1 n=6*n) (pp : p.Prime) (pn : p∣n) :
    let m := ordCompl[p] n
    let e := n.factorization p
    0 < m ∧ 0 < e ∧ σ 1 m < 6*m ∧ U m=p^e ∧ V m=G p e ∧ 0 < V m ∧ V m∣U m-1 ∧ candidate m=p := by
  intro m e
  have hm : 0 < m := Nat.ordCompl_pos p hn.ne'
  have he : 0 < e := pp.factorization_pos_of_dvd hn.ne' pn
  have co : m.Coprime p := (Nat.coprime_ordCompl pp hn.ne').symm
  have factor : m*p^e=n := by rw [mul_comm];exact Nat.ordProj_mul_ordCompl_eq_self n p
  rw [←factor,isMultiplicative_sigma.map_mul_of_coprime (co.pow_right e),sigma_one_apply_prime_pow pp] at sn
  change (σ 1 m)*G p (e+1)=6*(m*p^e) at sn
  rw [geometric_succ,←Nat.mul_assoc] at sn
  exact ⟨hm,he,profile pp hm he sn⟩

/-- The largest prime occurs once precisely in the reduced-denominator-one
case. The candidate is the reduced numerator itself. -/
def H1 : Prop := ∃ B : ℕ, ∀ m : ℕ, 0 < m → σ 1 m < 6*m →
    V m = 1 → (U m).Prime → (∀ r ∈ m.primeFactors, r < U m) → U m ≤ B

/-- In the remaining case the reduced numerator must be a power of the
single prime computed by dividing u-1 by v. -/
def H2 : Prop := ∃ B : ℕ, ∀ m : ℕ, 0 < m → σ 1 m < 6*m → 1 < V m →
    V m ∣ U m-1 → (candidate m).Prime → (∀ r ∈ m.primeFactors, r < candidate m) →
    (∃ e : ℕ, 2 ≤ e ∧ U m=(candidate m)^e) → candidate m ≤ B

theorem bound_all : H1 → H2 → ∃ B : ℕ, ∀ n : ℕ, (0 < n ∧ σ 1 n=6*n) →
    ∀ p ∈ n.primeFactors, p ≤ B := by
  rintro ⟨B1,h1⟩ ⟨B2,h2⟩
  refine ⟨max B1 B2,?_⟩
  rintro n ⟨hn,sn⟩ p pin
  let q := n.primeFactors.max' ⟨p,pin⟩
  have qin : q ∈ n.primeFactors := Finset.max'_mem _ _
  have biggest (r) (hr : r ∈ n.primeFactors) : r ≤ q := Finset.le_max' _ _ hr
  have qp := Nat.prime_of_mem_primeFactors qin
  let m := ordCompl[q] n
  let e := n.factorization q
  obtain ⟨hm,he,deficit,uu,vv,_,div,cp⟩ := stripped hn sn qp (Nat.dvd_of_mem_primeFactors qin)
  change U m=q^e at uu
  change V m=G q e at vv
  change candidate m=q at cp
  have lower (r) (hr : r∈m.primeFactors) : r < q := by
    have sub := Nat.primeFactors_mono (Nat.ordCompl_dvd n q) hn.ne'
    have le := biggest r (sub hr)
    have ne : r≠q := by
      intro eq;subst r; exact Nat.not_dvd_ordCompl qp hn.ne' (Nat.dvd_of_mem_primeFactors hr)
    omega
  apply (biggest p pin).trans
  by_cases single : e=1
  · have v1 : V m=1 := by simp [vv,single,G]
    have u1 : U m=q := by simp [uu,single]
    rw [←u1]
    exact (h1 m hm deficit v1 (u1 ▸ qp) (fun r hr => u1 ▸ lower r hr)).trans (le_max_left _ _)
  · have higher : 2 ≤ e := by change 0 < e at he;omega
    have vh : 1 < V m := by
      obtain ⟨a,eq⟩ : ∃ a, e=a+2 := ⟨e-2,by omega⟩
      rw [vv,eq,geometric_forward,geometric_forward]
      exact Nat.succ_lt_succ (Nat.mul_pos qp.pos (Nat.succ_pos _))
    rw [←cp]
    exact (h2 m hm deficit vh div (cp ▸ qp) (fun r hr => cp ▸ lower r hr)
      ⟨e,higher,by simpa [cp] using uu⟩).trans (le_max_right _ _)

theorem main : H1 → H2 → OMA.R_oeis_a046061_R1.H1 := by
  intro ha hb
  obtain ⟨B,bound⟩ := bound_all ha hb
  refine ⟨B,?_⟩
  intro n hn p hp
  obtain ⟨positive,total⟩ := hn
  exact bound n ⟨positive,by simpa [sigma_one_apply] using total⟩ p hp

end OMA.R_oeis_a046061_R1_H1_R1
