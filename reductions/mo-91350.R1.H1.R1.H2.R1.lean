import OMAReductions.R_mo_91350_R1_H1_R1
import Mathlib

/-!
# Removing a prime from the least exchange index

Source: https://mathoverflow.net/questions/91350
Source: https://github.com/lefttosolve2/open-math-agents/pull/114900
Source: https://github.com/lefttosolve2/open-math-agents/pull/403013
Credit: @jdehorty, Number Rosette framework https://doi.org/10.5281/zenodo.24490947

This is a reduction of the squarefree exchange step. The question
is by pedja, with contributions by Zander and Tony Reix. @JeremyDevs
formalized it. @KoaOkano proved the initial split. This argument uses
@jdehorty's merged squarefree reduction and classical Lucas identities.
OpenAI Codex assisted with formalization and verification.

Write L_n for 2 F_(n+1) - F_n. For a hypothetical hit on B, take
the least divisor d of 2^(p-1)+1 for which B divides L_d. The
Number Rosette tracks exactly which labels fail to return when a
prime r is removed from d=rk. These lost factors form Y, while
X=gcd(B,L_k) has already returned. The whole r-part of d must
divide the period bound of every lost factor, hence constrains Y
and its complementary factor simultaneously. The quotient L_d/L_k
is congruent to r modulo L_k squared.

The two exclusions for X=1 and X>1 are open. The final equivalence
also shows how to reconstruct a counterexample from either failure.
-/

namespace OMA.R_mo_91350_R1_H1_R1_H2_R1

open OMA.R_mo_91350_R1_H1_R1

/-- A recurrence for Lucas numbers sampled at multiples of one odd k.
Use the paired roots from the parent argument in characteristic zero. -/
theorem lucas_stride {k : ℕ} (ok : Odd k) (j : ℕ) :
    let L := fun i : ℕ => 2*Nat.fib (i+1)-Nat.fib i
    L ((j+2)*k) = L k * L ((j+1)*k) + L (j*k) := by
  intro L
  let a : ℝ := (1+Real.sqrt 5)/2
  let b : ℝ := (1-Real.sqrt 5)/2
  have s : a+b=1 := by dsimp [a,b];ring
  have t : a*b= -1 := by
    dsimp [a,b]
    linear_combination (-1/4:ℝ) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  obtain ⟨aa,bb,_,_,_⟩ := root_facts s t
  have luc (n : ℕ) : (L n:ℝ)=a^n+b^n := by
    have le : Nat.fib n ≤ 2*Nat.fib (n+1) := by have := Nat.fib_le_fib_succ (n:=n);omega
    dsimp [L]
    rw [Nat.cast_sub le,Nat.cast_mul,Nat.cast_ofNat,fib_expansion aa,fib_expansion bb]
    linear_combination -(Nat.fib n:ℝ)*s
  have e : a^k*b^k= -1 := by rw [← mul_pow,t,ok.neg_one_pow]
  apply (Nat.cast_injective (R:=ℝ))
  rw [Nat.cast_add,Nat.cast_mul,luc,luc,luc,luc,
    show (j+2)*k=j*k+k+k by ring,show (j+1)*k=j*k+k by ring]
  simp only [pow_add]
  linear_combination -(a^(j*k)+b^(j*k))*e

/-- In particular L_k divides L_(rk) for odd r, and the quotient
is congruent to r modulo L_k squared. -/
theorem quotient_shape {r k : ℕ} (ok : Odd k) (orr : Odd r) :
    let L := fun i : ℕ => 2*Nat.fib (i+1)-Nat.fib i
    L k ∣ L (r*k) ∧ ∃ v : ℕ, L (r*k) / L k = r + v * L k ^ 2 := by
  intro L
  let P := L k
  have recn (j : ℕ) : L ((j+2)*k)=P*L ((j+1)*k)+L (j*k) := lucas_stride ok j
  have paired (j : ℕ) :
      (∃ u : ℕ, L ((2*j)*k) = 2 + u*P^2) ∧
      (∃ v : ℕ, L ((2*j+1)*k)=P*(2*j+1+v*P^2)) := by
    induction j with
    | zero =>
      constructor
      · exact ⟨0,by simp [L]⟩
      · exact ⟨0,by simp [P]⟩
    | succ j ih =>
      obtain ⟨⟨u,eu⟩,⟨v,ev⟩⟩ := ih
      let z := 2*j+1+v*P^2+u
      have even : L ((2*(j+1))*k)=2+z*P^2 := by
        rw [show 2*(j+1)=2*j+2 by omega,recn (2*j),eu,ev]
        dsimp [z];ring
      refine ⟨⟨z,even⟩,⟨z+v,?_⟩⟩
      calc
        _ = P*L ((2*(j+1))*k)+L ((2*j+1)*k) := by
          rw [show 2*(j+1)+1=2*j+1+2 by omega,recn (2*j+1),
            show 2*(j+1)=2*j+1+1 by omega]
        _ = _ := by rw [even,ev];ring
  obtain ⟨j,rfl⟩ := orr
  obtain ⟨v,hv⟩ := (paired j).2
  have pos : 0 < P := (lucas_bound (j:=k) (by have := Nat.odd_iff.mp ok;omega)).1
  refine ⟨⟨_,hv⟩,v,?_⟩
  rw [hv]
  exact Nat.mul_div_cancel_left _ pos

/-- The only primes that can occur in this exchange index have
the divisibility supplied by the eighth-root argument in the parent. -/
theorem avoid_p {p : ℕ} (pp : p.Prime) (hp : 5 ≤ p) : ¬ p ∣ 2^(p-1)+1 := by
  intro d
  have pos : 0 < (2:ℕ)^(p-1) := by positivity
  have h := Nat.dvd_sub d (fermat_diff pp hp)
  rw [show 2^(p-1)+1-(2^(p-1)-1)=2 by omega] at h
  exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2 < p)) h

theorem min_exchange {p W q k : ℕ} (pp : p.Prime) (hp : 5 ≤ p)
    (hp4 : p%4=1) (hw : 3*W=2^p+1) (hw2 : W%2=1) (hw3 : ¬ 3 ∣ W)
    (pr : q.Prime) (div : q ∣ W) (kd : k ∣ 2^(p-1)+1)
    (hit : q ∣ 2*Nat.fib (k+1)-Nat.fib k) : 97 ≤ k := by
  obtain ⟨lo,_,dv,pm,qo⟩ := factor_data pp hp hp4 hw hw2 hw3 pr div
  have ev : 2 ∣ 2^(p-1) := dvd_pow_self _ (by omega)
  have odd : Odd (2^(p-1)+1) := Nat.odd_iff.mpr (by omega)
  have ok := (odd.coprime_two_right.of_dvd_left kd).odd_of_right
  let j := Nat.gcd ((q-1)/2) k
  have jm : j ∣ (q-1)/2 := Nat.gcd_dvd_left _ _
  have jk : j ∣ k := Nat.gcd_dvd_right _ _
  have hd := (odd_compression pr lo ok (dvd_refl j) jk).mp hit
  let t := ((q-1)/2)/p
  have per : p*t=(q-1)/2 := Nat.mul_div_cancel' pm
  have eq : q=2*p*t+1 := by rw [mul_assoc,per];omega
  have cop := pp.coprime_iff_not_dvd.mpr (avoid_p pp hp)
  have jt : j ∣ t := (cop.symm.of_dvd_left (jk.trans kd)).dvd_of_dvd_mul_left
    (jm.trans per.symm.dvd)
  have kp : 0<k := by have := Nat.odd_iff.mp ok;omega
  exact (exchange_floor hp hp4 pr dv eq jt (jk.trans kd) hd).trans (Nat.le_of_dvd kp jk)

/-- The lcm of the local exchange indices consumes at most a
1/(2p) fraction of the cofactor, even for a single prime. -/
theorem exchange_budget {p W B : ℕ} (pp : p.Prime) (hp : 5 ≤ p)
    (hp4 : p%4=1) (hw : 3*W=2^p+1) (hw2 : W%2=1) (hw3 : ¬ 3 ∣ W)
    (sf : Squarefree B) (big : 1<B) (sub : B ∣ W) :
    let J := B.primeFactors.lcm (fun q => Nat.gcd ((q-1)/2) (2^(p-1)+1))
    J ∣ 2^(p-1)+1 ∧ 2*p*J < B := by
  intro J
  let S := B.primeFactors
  let t := fun q : ℕ => ((q-1)/2)/p
  have nz : B ≠ 0 := by omega
  obtain ⟨q,pr,di⟩ := Nat.exists_prime_and_dvd (show B ≠ 1 by omega)
  have ne : S.Nonempty := ⟨q,Nat.mem_primeFactors.mpr ⟨pr,di,nz⟩⟩
  have eql : B = ∏ q ∈ S, q := by
    refine (Nat.prod_primeFactors_pow_factorization nz).trans ?_
    apply Finset.prod_congr rfl
    intro z h
    rw [Nat.factorization_eq_one_of_squarefree sf (Nat.prime_of_mem_primeFactors h)
      (Nat.dvd_of_mem_primeFactors h),pow_one]
  have factor (z : ℕ) (h : z ∈ S) : 0 < 2*p*t z ∧ 2*p*t z < z ∧ p*t z=(z-1)/2 := by
    obtain ⟨zp,dz,_⟩ := Nat.mem_primeFactors.mp h
    obtain ⟨lo,_,_,pm,zo⟩ := factor_data pp hp hp4 hw hw2 hw3 zp (dz.trans sub)
    have e : p*t z=(z-1)/2 := Nat.mul_div_cancel' pm
    rw [mul_assoc,e];omega
  have budget : (2*p)^S.card * (∏ z ∈ S, t z) < B := by
    have eq : (∏ z ∈ S, 2*p*t z)=(2*p)^S.card * (∏ z ∈ S, t z) := by
      rw [Finset.prod_mul_distrib,Finset.prod_const]
    rw [← eq,eql]
    exact Finset.prod_lt_prod_of_nonempty (fun z h => (factor z h).1)
      (fun z h => (factor z h).2.1) ne
  have div : J ∣ ∏ z ∈ S, t z := by
    apply Finset.lcm_dvd
    intro z h
    have cop := pp.coprime_iff_not_dvd.mpr (avoid_p pp hp)
    have jd := Nat.gcd_dvd_right ((z-1)/2) (2^(p-1)+1)
    have m := (Nat.gcd_dvd_left ((z-1)/2) (2^(p-1)+1)).trans (factor z h).2.2.symm.dvd
    exact ((cop.symm.of_dvd_left jd).dvd_of_dvd_mul_left m).trans (Finset.dvd_prod_of_mem t h)
  have pos : 0 < ∏ z ∈ S, t z := by
    refine Finset.prod_pos (fun z h => ?_)
    exact Nat.pos_of_ne_zero (fun e => by have l := (factor z h).1;rw [e,mul_zero] at l;omega)
  have le : 2*p ≤ (2*p)^S.card := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<2*p)
      (Finset.card_pos.mpr ne : 1≤S.card)
  exact ⟨Finset.lcm_dvd (fun _ _ => Nat.gcd_dvd_right _ _),
    (Nat.mul_le_mul le (Nat.le_of_dvd pos div)).trans_lt budget⟩

/-- Universal congruences on the surviving prime factors may be
multiplied without losing the full modulus. -/
theorem product_congr {Y v : ℕ} (yn : Y ≠ 0)
    (all : ∀ q : ℕ, q.Prime → q ∣ Y → v ∣ q-1) : v ∣ Y-1 := by
  have eq : (Y:ZMod v)=1 := by
    have z := congrArg (fun n : ℕ => (n:ZMod v)) (Nat.prod_primeFactors_pow_factorization yn)
    simp only [Nat.cast_prod,Nat.cast_pow] at z
    rw [z]
    apply Finset.prod_eq_one
    intro q h
    have pr := Nat.prime_of_mem_primeFactors h
    have d := all q pr (Nat.dvd_of_mem_primeFactors h)
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub pr.pos,Nat.cast_one,sub_eq_zero] at d
    rw [d,one_pow]
  rwa [← ZMod.natCast_eq_zero_iff,Nat.cast_sub (Nat.pos_of_ne_zero yn),Nat.cast_one,sub_eq_zero]

/-- If the return is lost when r is removed, then the *whole*
r-part of the index divides the local period bound. -/
theorem loss {p W q r k a : ℕ} (pp : p.Prime) (hp : 5 ≤ p)
    (hp4 : p%4=1) (hw : 3*W=2^p+1) (hw2 : W%2=1) (hw3 : ¬ 3 ∣ W)
    (pr : q.Prime) (div : q ∣ W) (rp : r.Prime)
    (fd : r*k ∣ 2^(p-1)+1) (power : r^a ∣ r*k)
    (hit : q ∣ 2*Nat.fib (r*k+1)-Nat.fib (r*k))
    (miss : ¬ q ∣ 2*Nat.fib (k+1)-Nat.fib k) :
    2*p*r^a ∣ q-1 := by
  obtain ⟨lo,_,_,pm,qo⟩ := factor_data pp hp hp4 hw hw2 hw3 pr div
  have ev : 2 ∣ 2^(p-1) := dvd_pow_self _ (by omega)
  have odd : Odd (2^(p-1)+1) := Nat.odd_iff.mpr (by omega)
  have od := (odd.coprime_two_right.of_dvd_left fd).odd_of_right
  have ok := (od.coprime_two_right.of_dvd_left (dvd_mul_left k r)).odd_of_right
  let g := Nat.gcd ((q-1)/2) (r*k)
  have gd : g ∣ r*k := Nat.gcd_dvd_right _ _
  have gh := (odd_compression pr lo od (dvd_refl g) gd).mp hit
  have no : ¬ g ∣ k := fun d => miss (odd_multiple pr lo ok d gh)
  obtain ⟨v,hv⟩ := gd
  have cop : r.Coprime v := by
    rw [rp.coprime_iff_not_dvd]
    rintro ⟨w,ew⟩
    apply no
    refine ⟨w,Nat.eq_of_mul_eq_mul_left rp.pos ?_⟩
    calc
      r*k = g*(r*w) := by rw [← ew];exact hv
      _ = r*(g*w) := by ring
  have rg := (cop.pow_left a).dvd_of_dvd_mul_right (power.trans hv.dvd)
  have pfree := pp.coprime_iff_not_dvd.mpr (avoid_p pp hp)
  have pd := pfree.of_dvd_right (power.trans fd)
  have dv := pd.mul_dvd_of_dvd_of_dvd pm (rg.trans (Nat.gcd_dvd_left _ _))
  rw [mul_assoc,show q-1=2*((q-1)/2) by omega]
  exact Nat.mul_dvd_mul_left 2 dv

/-- Start with the least successful divisor d of the long exchange
index. Dropping a prime r from d yields a genuine loss at some prime
factor of B. The full r-part resurfaces in a congruence on Y, and in
a second congruence on the complementary factor W/Y. -/
theorem smallest_drop {p W B : ℕ} (pp : p.Prime) (hp : 5 ≤ p)
    (hp4 : p%4=1) (hw : 3*W=2^p+1) (hw2 : W%2=1) (hw3 : ¬ 3 ∣ W)
    (sf : Squarefree B) (big : 1<B) (sub : B ∣ W) :
    let J := B.primeFactors.lcm (fun q => Nat.gcd ((q-1)/2) (2^(p-1)+1))
    B ∣ 2*Nat.fib (J+1)-Nat.fib J →
    ∃ r k : ℕ, r.Prime ∧ 16 ∣ r-1 ∧ 97 ≤ r*k ∧ r*k ∣ 2^(p-1)+1 ∧ 2*p*(r*k) < B ∧
      let P := 2*Nat.fib (k+1)-Nat.fib k
      let Q := (2*Nat.fib (r*k+1)-Nat.fib (r*k)) / P
      let X := Nat.gcd B P
      let Y := B/X
      1 < Y ∧ (X=1 → 1<W/B) ∧ (1<X → 97≤k) ∧
      (∀ a : ℕ, r^a ∣ r*k → 2*p*r^a ∣ Y-1 ∧ r^a ∣ 3*(W/B)*X+1) ∧
      (∃ v : ℕ, Q=r+v*P^2) ∧ Y ∣ Q := by
  classical
  intro J hit
  obtain ⟨js,lim⟩ := exchange_budget pp hp hp4 hw hw2 hw3 sf big sub
  let pred := fun d : ℕ => d ∣ 2^(p-1)+1 ∧ B ∣ 2*Nat.fib (d+1)-Nat.fib d
  have ex : ∃ d, pred d := ⟨J,js,hit⟩
  let d := Nat.find ex
  obtain ⟨fd,cover⟩ := (Nat.find_spec ex : pred d)
  have le : d ≤ J := Nat.find_min' ex ⟨js,hit⟩
  have cap : 2*p*d < B := (Nat.mul_le_mul_left (2*p) le).trans_lt lim
  obtain ⟨q,pr,di⟩ := Nat.exists_prime_and_dvd (show B ≠ 1 by omega)
  have low := min_exchange pp hp hp4 hw hw2 hw3 pr (di.trans sub) fd (di.trans cover)
  obtain ⟨r,rp,rd⟩ := Nat.exists_prime_and_dvd (show d≠1 by omega)
  obtain ⟨k,ek⟩ := rd
  have r16 : 16 ∣ r-1 :=
    exchange_prime (n:=p-1) (a:=2) (by omega) (by omega) (by norm_num;omega)
      rp ((dvd_mul_right r k).trans (ek.symm.dvd.trans fd))
  have r2 := rp.two_le
  have kd : k ∣ 2^(p-1)+1 := (dvd_mul_left k r).trans (ek.symm.dvd.trans fd)
  have kp : 0 < k := by
    by_contra! no
    rw [Nat.eq_zero_of_le_zero no,mul_zero] at ek
    omega
  have less : k < d := by
    have dbl := Nat.mul_le_mul_right k r2
    omega
  let P := 2*Nat.fib (k+1)-Nat.fib k
  let Q := (2*Nat.fib (r*k+1)-Nat.fib (r*k)) / P
  let X := Nat.gcd B P
  let Y := B/X
  have no : ¬ B ∣ P := fun small => Nat.find_min ex less ⟨kd,small⟩
  have bn : B ≠ 0 := by omega
  have heavy : 1 < Y := large_quotient bn no
  have xy : X*Y=B := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have yb : Y ∣ B := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have total : W = (W/B)*X*Y := by rw [mul_assoc,xy,Nat.div_mul_cancel sub]
  have ev : 2 ∣ 2^(p-1) := dvd_pow_self _ (by omega)
  have odd : Odd (2^(p-1)+1) := Nat.odd_iff.mpr (by omega)
  have ok := (odd.coprime_two_right.of_dvd_left kd).odd_of_right
  obtain ⟨factor,shape⟩ := quotient_shape ok (rp.odd_of_ne_two (by omega))
  change d ∣ 2^(p-1)+1 at fd
  change B ∣ 2*Nat.fib (d+1)-Nat.fib d at cover
  change 97 ≤ d at low
  rw [ek] at fd cover low cap
  have powers (a : ℕ) (da : r^a ∣ r*k) :
      2*p*r^a ∣ Y-1 ∧ r^a ∣ 3*(W/B)*X+1 := by
    have pow : 2*p*r^a ∣ Y-1 := by
      apply product_congr (by omega : Y ≠ 0)
      intro z zp dz
      obtain ⟨db,miss⟩ := (leftover_iff sf zp).mp dz
      exact loss pp hp hp4 hw hw2 hw3 zp (db.trans sub) rp fd da (db.trans cover) miss
    refine ⟨pow,?_⟩
    have ew : 2*(2^(p-1)+1) = 3*W+1 := by
      have h : 2^p = 2^(p-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel pp.pos]
      omega
    have dw : r^a ∣ 3*W+1 := ew ▸ dvd_mul_of_dvd_right (da.trans fd) 2
    have off : r^a ∣ 3*(W/B)*X*(Y-1) :=
      dvd_mul_of_dvd_right ((dvd_mul_left (r^a) (2*p)).trans pow) _
    have e : 3*(W/B)*X+1+3*(W/B)*X*(Y-1)=3*W+1 := by
      calc
        _ = 3*(W/B)*X*((Y-1)+1)+1 := by ring
        _ = 3*((W/B)*X*Y)+1 := by rw [Nat.sub_add_cancel (by omega : 1≤Y)];ring
        _ = _ := by rw [← total]
    exact (Nat.dvd_add_iff_left off).mpr (dw.trans e.symm.dvd)
  refine ⟨r,k,rp,r16,low,fd,cap,heavy,?_,?_,powers,shape,?_⟩
  · intro one
    change X=1 at one
    have a1 := (powers 1 (by rw [pow_one];exact dvd_mul_right r k)).2
    rw [pow_one,one,mul_one] at a1
    have pos : 0 < W/B := Nat.pos_of_ne_zero (fun z => by
      rw [z,zero_mul,zero_mul] at total;omega)
    by_contra! no
    rw [show W/B=1 by omega] at a1
    have := Nat.le_of_dvd (by decide : 0 < 3*1+1) a1
    omega
  · intro many
    change 1<X at many
    obtain ⟨z,zp,dz⟩ := Nat.exists_prime_and_dvd (show X≠1 by omega)
    exact min_exchange pp hp hp4 hw hw2 hw3 zp
      ((dz.trans (Nat.gcd_dvd_left _ _)).trans sub) kd (dz.trans (Nat.gcd_dvd_right _ _))
  · have cop : Y.Coprime P := by
      by_contra contra
      obtain ⟨z,zp,dz,h⟩ := Nat.Prime.not_coprime_iff_dvd.mp contra
      exact ((leftover_iff sf zp).mp dz).2 h
    exact cop.dvd_of_dvd_mul_left
      ((yb.trans cover).trans (Nat.mul_div_cancel' factor).symm.dvd)

/-- The quotient exclusion is exact: if it fails, the two divisibilities
recombine and every prime of B returns at the original exchange index. -/
theorem reconstruct {p W B r k : ℕ} (pp : p.Prime) (hp : 5 ≤ p)
    (hp4 : p%4=1) (hw : 3*W=2^p+1) (hw2 : W%2=1) (hw3 : ¬ 3 ∣ W)
    (sf : Squarefree B) (big : 1<B) (sub : B ∣ W) (fd : r*k ∣ 2^(p-1)+1) :
    let P := 2*Nat.fib (k+1)-Nat.fib k
    let Q := (2*Nat.fib (r*k+1)-Nat.fib (r*k)) / P
    let J := B.primeFactors.lcm (fun q => Nat.gcd ((q-1)/2) (2^(p-1)+1))
    B / Nat.gcd B P ∣ Q → B ∣ 2*Nat.fib (J+1)-Nat.fib J := by
  intro P Q J rest
  have ev : 2 ∣ 2^(p-1) := dvd_pow_self _ (by omega)
  have odd : Odd (2^(p-1)+1) := Nat.odd_iff.mpr (by omega)
  have od := (odd.coprime_two_right.of_dvd_left fd).odd_of_right
  have ok := (od.coprime_two_right.of_dvd_left (dvd_mul_left k r)).odd_of_right
  have orr := (od.coprime_two_right.of_dvd_left (dvd_mul_right r k)).odd_of_right
  have dv := (quotient_shape ok orr).1
  have both := Nat.mul_dvd_mul (Nat.gcd_dvd_right B P) rest
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at both
  have total := both.trans (Nat.mul_div_cancel' dv).dvd
  have lo (q : ℕ) (pr : q.Prime) (d : q ∣ B) := (factor_data pp hp hp4 hw hw2 hw3 pr (d.trans sub)).1
  apply (pool_iff sf (by omega : B ≠ 0) lo odd).mp
  intro q pr d
  exact odd_multiple pr (lo q pr d) odd fd (d.trans total)

/-- If dropping r loses the whole exchange cofactor B, every
r-power in the index constrains B and W/B simultaneously. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p%4=1 →
    let W := (2^p+1)/3
    let R := W / Nat.gcd W (2*Nat.fib (p+1)-Nat.fib p)
    let D := R.primeFactors.lcm (fun q => Nat.gcd ((q-1)/2) (2^(p-1)-1))
    let B := R / Nat.gcd R (2*Nat.fib (D+1)-Nat.fib D)
    ¬ W.Prime → Squarefree W → 2^((p-5)/4)<R → 1<B → 1<W/B →
    ∀ r k : ℕ, r.Prime → 16 ∣ r-1 → 97 ≤ r*k → r*k ∣ 2^(p-1)+1 → 2*p*(r*k)<B →
      let P := 2*Nat.fib (k+1)-Nat.fib k
      let Q := (2*Nat.fib (r*k+1)-Nat.fib (r*k))/P
      Nat.gcd B P=1 →
      (∀ a : ℕ, r^a ∣ r*k → 2*p*r^a ∣ B-1 ∧ r^a ∣ 3*(W/B)+1) →
      (∃ v : ℕ, Q=r+v*P^2) → ¬ B ∣ Q

/-- If a nontrivial part X still returns at the smaller index k, the
quotient test is only on Y=B/X. Both pieces are then proper factors. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p%4=1 →
    let W := (2^p+1)/3
    let R := W / Nat.gcd W (2*Nat.fib (p+1)-Nat.fib p)
    let D := R.primeFactors.lcm (fun q => Nat.gcd ((q-1)/2) (2^(p-1)-1))
    let B := R / Nat.gcd R (2*Nat.fib (D+1)-Nat.fib D)
    ¬ W.Prime → Squarefree W → 2^((p-5)/4)<R → 1<B →
    ∀ r k : ℕ, r.Prime → 16 ∣ r-1 → 97 ≤ k → r*k ∣ 2^(p-1)+1 → 2*p*(r*k)<B →
      let P := 2*Nat.fib (k+1)-Nat.fib k
      let Q := (2*Nat.fib (r*k+1)-Nat.fib (r*k))/P
      let X := Nat.gcd B P
      let Y := B/X
      1<X → 1<Y →
      (∀ a : ℕ, r^a ∣ r*k → 2*p*r^a ∣ Y-1 ∧ r^a ∣ 3*(W/B)*X+1) →
      (∃ v : ℕ, Q=r+v*P^2) → ¬ Y ∣ Q

/-- Recover the upstream admissibility restrictions from an actual
exchange hit. No guessed prime assignment is needed. -/
theorem exchange_iff : OMA.R_mo_91350_R1_H1_R1.H2 ↔
    ∀ p : ℕ, p.Prime → p%4=1 →
      let W := (2^p+1)/3
      let R := W / Nat.gcd W (2*Nat.fib (p+1)-Nat.fib p)
      let D := R.primeFactors.lcm (fun q => Nat.gcd ((q-1)/2) (2^(p-1)-1))
      let B := R / Nat.gcd R (2*Nat.fib (D+1)-Nat.fib D)
      let J := B.primeFactors.lcm (fun q => Nat.gcd ((q-1)/2) (2^(p-1)+1))
      ¬ W.Prime → Squarefree W → 2^((p-5)/4)<R → 1<B →
      ¬ B ∣ 2*Nat.fib (J+1)-Nat.fib J := by
  constructor
  · intro prior p pp hp4 W R D B J comp sf size big hit
    obtain ⟨hp,hw,hw2,hw3⟩ := wag_data pp hp4
    have rw' : R ∣ W := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
    have bw : B ∣ W := (show B ∣ R from Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)).trans rw'
    have ev : 2 ∣ 2^(p-1) := dvd_pow_self _ (by omega)
    have odd : Odd (2^(p-1)+1) := Nat.odd_iff.mpr (by omega)
    have lo (q : ℕ) (pr : q.Prime) (d : q ∣ B) :=
      (factor_data pp hp hp4 hw hw2 hw3 pr (d.trans bw)).1
    apply prior p pp hp4 comp sf size big _ hit
    intro q pr dq
    have ret := (pool_iff (sf.squarefree_of_dvd bw) (by omega : B≠0) lo odd).mpr hit q pr dq
    exact swap_support pp hp hp4 hw hw2 hw3 pr (dq.trans bw) ret
  · intro clear p pp hp4 W R D B J comp sf size big _
    exact clear p pp hp4 comp sf size big

/-- The two exclusions together recover the exact exchange step,
and every violation of either one gives an upstream counterexample. -/
theorem exact_exchange : OMA.R_mo_91350_R1_H1_R1.H2 ↔ (H1 ∧ H2) := by
  rw [exchange_iff]
  constructor
  · intro clear
    constructor
    · intro p pp hp4 W R D B comp sf size big _ r k _ _ _ fd _ P Q cop _ _ hit
      obtain ⟨hp,hw,hw2,hw3⟩ := wag_data pp hp4
      have rw' : R ∣ W := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
      have bw : B ∣ W := (show B ∣ R from Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)).trans rw'
      have rest : B / Nat.gcd B P ∣ Q := by rw [cop,Nat.div_one];exact hit
      exact clear p pp hp4 comp sf size big
        (reconstruct pp hp hp4 hw hw2 hw3 (sf.squarefree_of_dvd bw) big bw fd rest)
    · intro p pp hp4 W R D B comp sf size big r k _ _ _ fd _ P Q X Y _ _ _ _ hit
      obtain ⟨hp,hw,hw2,hw3⟩ := wag_data pp hp4
      have rw' : R ∣ W := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
      have bw : B ∣ W := (show B ∣ R from Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)).trans rw'
      exact clear p pp hp4 comp sf size big
        (reconstruct pp hp hp4 hw hw2 hw3 (sf.squarefree_of_dvd bw) big bw fd hit)
  · rintro ⟨whole,part⟩ p pp hp4 W R D B J comp sf size big hit
    obtain ⟨hp,hw,hw2,hw3⟩ := wag_data pp hp4
    have rw' : R ∣ W := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
    have bw : B ∣ W := (show B ∣ R from Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)).trans rw'
    obtain ⟨r,k,rp,sixteen,low,fd,cap,heavy,proper,large,powers,shape,rest⟩ :=
      smallest_drop pp hp hp4 hw hw2 hw3 (sf.squarefree_of_dvd bw) big bw hit
    let P := 2*Nat.fib (k+1)-Nat.fib k
    let Q := (2*Nat.fib (r*k+1)-Nat.fib (r*k))/P
    let X := Nat.gcd B P
    by_cases one : X=1
    · have cut : B / Nat.gcd B P=B := by rw [show Nat.gcd B P=1 from one,Nat.div_one]
      have final : B ∣ Q := cut ▸ (show B / Nat.gcd B P ∣ Q from rest)
      apply whole p pp hp4 comp sf size big (proper one) r k rp sixteen low fd cap one _ shape final
      intro a d
      have h : 2*p*r^a ∣ B/X-1 ∧ r^a ∣ 3*(W/B)*X+1 := powers a d
      rwa [one,Nat.div_one,mul_one] at h
    · have pos : 0<X := Nat.gcd_pos_of_pos_left _ (by omega : 0<B)
      have gt : 1<X := by omega
      exact part p pp hp4 comp sf size big r k rp sixteen (large gt) fd cap gt heavy powers shape rest

theorem main : H1 → H2 → OMA.R_mo_91350_R1_H1_R1.H2 := by
  intro whole part
  exact exact_exchange.mpr ⟨whole,part⟩

end OMA.R_mo_91350_R1_H1_R1_H2_R1
