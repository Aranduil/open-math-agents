import OMAReductions.R_mo_91350_R1_H2_R1
import Mathlib

/-!
# One less power of the prime in the direct Wagstaff obstruction

Source: https://mathoverflow.net/questions/91350
Source: https://github.com/lefttosolve2/open-math-agents/pull/114900
Source: https://github.com/lefttosolve2/open-math-agents/pull/402711
Credit: @jdehorty, Number Rosette framework https://doi.org/10.5281/zenodo.24490947

The question is by pedja, with contributions by Zander and Tony Reix.
@JeremyDevs formalized it and @KoaOkano supplied the local split.
This file uses @jdehorty's merged repeated-prime reduction. The study
of Fibonacci quotients via finite sums is classical. See for example
H. C. Williams, Discrete Mathematics 92 (1991), 431-440, and
https://arxiv.org/abs/0911.3060 for higher congruences.
OpenAI Codex assisted with formalization and verification.

The Number Rosette tracks two inverse labels at the same prime power.
Their sum at q determines whether the squared label returns at q-1.
The base-two return lets us remove the constant term of the binomial
expansion. Every remaining coefficient is divisible by q. Dividing
in the integers before changing rings lowers the required precision
by one power. The lowest test is a reciprocal sum in the prime field.
Only if all those sums vanish and a cube divides R do we need the
products of correction factors. Neither new exclusion is proved here.
-/

namespace OMA.R_mo_91350_R1_H2_R1_H1_R1

open OMA.R_mo_91350_R1_H2_R1

/-- Over the split local ring, the symmetric trace at q is 1 exactly
when the squared root label returns at q-1. Reduction to the prime
field is essential for cancelling the two possible extra factors. -/
theorem lucas_at_prime {q k : ℕ} (pr : q.Prime) (hk : 0 < k) (lo : 5<q)
    {a b : ZMod (q^k)} (s : a+b=1) (t : a*b= -1) (u : IsUnit (a-b)) :
    q^k ∣ Nat.fib (q-1) ↔ a^q+b^q=1 := by
  have : Fact q.Prime := ⟨pr⟩
  let f := ZMod.castHom (show q ∣ q^k from dvd_pow_self _ hk.ne') (ZMod q)
  let A := a^(q-1)
  let B := b^(q-1)
  have even : Even (q-1) := Nat.even_iff.mpr (by have := pr.eq_two_or_odd;omega)
  have inv : A*B=1 := by dsimp [A,B];rw [← mul_pow,t,even.neg_one_pow]
  have nz : f a ≠ 0 := by
    intro z
    have h := congrArg f t
    rw [map_mul,z,zero_mul,map_neg,map_one] at h
    exact one_ne_zero (neg_eq_zero.mp h.symm)
  have red : f A=1 := by dsimp [A];rw [map_pow,ZMod.pow_card_sub_one_eq_one nz]
  have red' : f B=1 := by
    have h := congrArg f inv
    rwa [map_mul,red,one_mul,map_one] at h
  have unit : IsUnit (A+1) := by
    apply lift_unit pr hk _ f
    rw [map_add,red,map_one,one_add_one_eq_two,← Nat.cast_two,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have diff : IsUnit (a-b*B) := by
    apply lift_unit pr hk _ f
    rw [map_sub,map_mul,red',mul_one,← map_sub]
    exact (u.map f).ne_zero
  have idn : a^q+b^q-1 = (A-1)*(a-b*B) := by
    have ea : a^q=A*a := by dsimp [A];rw [← pow_succ,Nat.sub_add_cancel pr.pos]
    have eb : b^q=B*b := by dsimp [B];rw [← pow_succ,Nat.sub_add_cancel pr.pos]
    rw [ea,eb]
    linear_combination b*inv+s
  rw [fib_iff_return s t u even,← pow_mul,mul_comm 2,pow_mul]
  change A^2=1 ↔ _
  constructor
  · intro h
    have e : A-1=0 := unit.mul_right_cancel (by rw [zero_mul];linear_combination h)
    apply sub_eq_zero.mp
    rw [idn,e,zero_mul]
  · intro h
    have e : A-1=0 := diff.mul_right_cancel (by rw [← idn,h,sub_self,zero_mul])
    rw [sub_eq_zero.mp e,one_pow]

theorem binomial_pair {R : Type} [CommRing R] {z : R} (hz : z^2=5) (q : ℕ) (odd : Odd q) :
    (z+1)^q+(-z+1)^q =
      2*(1 + ∑ i ∈ Finset.Ico 1 q, if Even i then (q.choose i : R)*5^(i/2) else 0) := by
  let h := fun i => if Even i then (q.choose i : R)*5^(i/2) else 0
  have each (i : ℕ) : z^i*1^(q-i)*(q.choose i : R)+(-z)^i*1^(q-i)*(q.choose i : R)=2*h i := by
    unfold h
    by_cases e : Even i
    · rw [if_pos e,e.neg_pow,one_pow,mul_one,← hz,← pow_mul,
        show 2*(i/2)=i by have := Nat.even_iff.mp e;omega]
      ring
    · rw [if_neg e,(Nat.not_even_iff_odd.mp e).neg_pow];ring
  have qp : 1 ≤ q := by have := Nat.odd_iff.mp odd;omega
  have last : h q=0 := if_neg (Nat.not_even_iff_odd.mpr odd)
  have first : (∑ i ∈ Finset.range 1, h i)=1 := by simp [h]
  rw [add_pow,add_pow,← Finset.sum_add_distrib]
  calc
    _ = ∑ i ∈ Finset.range (q+1), 2*h i := Finset.sum_congr rfl (fun i _ => each i)
    _ = 2*(1 + ∑ i ∈ Finset.Ico 1 q, h i) := by
      rw [← Finset.mul_sum, Finset.sum_range_succ,last,add_zero,
        ← Finset.sum_range_add_sum_Ico h qp,first]

/-- At a genuine Wagstaff factor the base-two congruence makes the
constant term disappear, leaving only the proper even coefficients. -/
theorem binomial_test {q k : ℕ} (pr : q.Prime) (hk : 0 < k) (lo : 5<q)
    (split : IsSquare (5:ZMod q)) (base : (2 : ZMod (q^k))^(q-1)=1) :
    q^k ∣ Nat.fib (q-1) ↔
      (∑ i ∈ Finset.Ico 1 q,
        if Even i then (q.choose i : ZMod (q^k))*5^(i/2) else 0)=0 := by
  obtain ⟨a,b,s,t,u⟩ := split_roots pr hk lo split
  let z := a-b
  have hz : z^2=5 := by dsimp [z];linear_combination (a+b+1)*s-4*t
  have h := binomial_pair hz q (pr.odd_of_ne_two (by omega))
  have ea : z+1=2*a := by dsimp [z];linear_combination -s
  have eb : -z+1=2*b := by dsimp [z];linear_combination -s
  have et : (2 : ZMod (q^k))^q=2 := by
    calc
      _ = (2 : ZMod (q^k))^(q-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel pr.pos]
      _ = _ := by rw [base,one_mul]
  rw [ea,eb,mul_pow,mul_pow,et,← mul_add] at h
  have two : IsUnit (2 : ZMod (q^k)) := by
    simpa using (ZMod.isUnit_natCast_iff_not_dvd_pow pr hk).mpr
      (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<q))
  rw [lucas_at_prime pr hk lo s t u,two.mul_left_cancel h,add_eq_left]

/-- In the binomial sum every nonconstant even coefficient has
a factor of q. Remove it in the integers before reducing. -/
theorem lower_one {q k : ℕ} (pr : q.Prime) (hk : 0 < k) (lo : 5<q)
    (split : IsSquare (5:ZMod q)) (base : (2 : ZMod (q^(k+1)))^(q-1)=1) :
    q^(k+1) ∣ Nat.fib (q-1) ↔
      q^k ∣ ∑ i ∈ Finset.Ico 1 q, if Even i then (q.choose i / q)*5^(i/2) else 0 := by
  let A := ∑ i ∈ Finset.Ico 1 q, if Even i then (q.choose i/q)*5^(i/2) else 0
  have conv : (↑(q*A) : ZMod (q^(k+1))) =
      ∑ i ∈ Finset.Ico 1 q, if Even i then (q.choose i:ZMod (q^(k+1)))*5^(i/2) else 0 := by
    dsimp [A]
    rw [Finset.mul_sum,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i mem
    obtain ⟨ipos,ilt⟩ := Finset.mem_Ico.mp mem
    by_cases e : Even i
    · have dv := pr.dvd_choose_self (by omega : i ≠ 0) ilt
      rw [if_pos e,if_pos e,← mul_assoc,Nat.mul_div_cancel' dv,
        Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    · simp [e]
  rw [binomial_test pr (by omega : 0<k+1) lo split base,← conv,ZMod.natCast_eq_zero_iff,
    pow_succ' q k,Nat.mul_dvd_mul_iff_left pr.pos]

/-- All divisions below have unit denominators. -/
theorem binomial_product {q k : ℕ} (pr : q.Prime) (hk : 0 < k) {n : ℕ} (lt : n<q) :
    (↑((q-1).choose n) : ZMod (q^k)) =
      ∏ j ∈ Finset.Ico 1 (n+1), ((q:ZMod (q^k))*(j:ZMod (q^k))⁻¹-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have u : IsUnit (↑(n+1) : ZMod (q^k)) :=
      (ZMod.isUnit_natCast_iff_not_dvd_pow pr hk).mpr
        (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) lt)
    have e := congrArg (fun x : ℕ => (x:ZMod (q^k))) (Nat.choose_succ_right_eq (q-1) n)
    simp only [Nat.cast_mul] at e
    have z : q-1-n=q-(n+1) := by omega
    rw [z,Nat.cast_sub (by omega : n+1 ≤ q)] at e
    rw [Finset.prod_Ico_succ_top (by omega : 1≤n+1),← ih (by omega)]
    apply u.mul_right_cancel
    rw [e,mul_assoc,sub_mul,one_mul,mul_assoc,ZMod.inv_mul_of_unit _ u,mul_one]

theorem proper_even {q k i : ℕ} (pr : q.Prime) (hk : 0 < k) (ip : 0 < i) (lt : i < q) :
    (↑(q.choose i/q) : ZMod (q^k)) =
      (i:ZMod (q^k))⁻¹ * ∏ j ∈ Finset.Ico 1 i, ((q:ZMod (q^k))*(j:ZMod (q^k))⁻¹-1) := by
  have e : (q.choose i/q)*i=(q-1).choose (i-1) := by
    apply Nat.mul_left_cancel pr.pos
    rw [← mul_assoc,Nat.mul_div_cancel' (pr.dvd_choose_self ip.ne' lt)]
    have d := Nat.add_one_mul_choose_eq (q-1) (i-1)
    rw [Nat.sub_add_cancel pr.pos,Nat.sub_add_cancel ip] at d
    exact d.symm
  have h := congrArg (fun x : ℕ => (x:ZMod (q^k))) e
  rw [Nat.cast_mul,binomial_product pr hk (by omega : i-1<q),Nat.sub_add_cancel ip] at h
  have u := (ZMod.isUnit_natCast_iff_not_dvd_pow pr hk).mpr (Nat.not_dvd_of_pos_of_lt ip lt)
  rw [← h,mul_left_comm,ZMod.inv_mul_of_unit _ u,mul_one]

/-- The higher test only needs one lower level of the residue ring. -/
theorem weighted_iff {q k : ℕ} (pr : q.Prime) (hk : 0 < k) (lo : 5<q)
    (split : IsSquare (5:ZMod q)) (base : (2 : ZMod (q^(k+1)))^(q-1)=1) :
    q^(k+1) ∣ Nat.fib (q-1) ↔
    (∑ i ∈ Finset.Ico 1 q, if Even i then
      ((i:ZMod (q^k))⁻¹ * ∏ j ∈ Finset.Ico 1 i, ((q:ZMod (q^k))*(j:ZMod (q^k))⁻¹-1)) *
        5^(i/2) else 0) = 0 := by
  rw [lower_one pr hk lo split base,← ZMod.natCast_eq_zero_iff,Nat.cast_sum]
  apply iff_of_eq
  apply congrArg (fun x : ZMod (q^k) => x=0)
  apply Finset.sum_congr rfl
  intro i mem
  obtain ⟨ip,lt⟩ := Finset.mem_Ico.mp mem
  by_cases ev : Even i
  · rw [if_pos ev,if_pos ev,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,proper_even pr hk ip lt]
  · simp [ev]

/-- Pair away the odd binomial terms. Every reciprocal in this
formula is taken at an integer strictly between zero and q. -/
theorem half_test {q k : ℕ} (pr : q.Prime) (hk : 0 < k) (lo : 5<q)
    (split : IsSquare (5:ZMod q)) (base : (2 : ZMod (q^(k+1)))^(q-1)=1) :
    q^(k+1) ∣ Nat.fib (q-1) ↔
    (∑ n ∈ Finset.Icc 1 ((q-1)/2),
      ((↑(2*n):ZMod (q^k))⁻¹ * ∏ j ∈ Finset.Ico 1 (2*n),
        ((q:ZMod (q^k))*(j:ZMod (q^k))⁻¹-1)) * 5^n) = 0 := by
  rw [weighted_iff pr hk lo split base,← Finset.sum_filter]
  apply iff_of_eq
  apply congrArg (fun x : ZMod (q^k) => x=0)
  symm
  apply Finset.sum_bij (fun n _ => 2*n)
  · intro n mem
    obtain ⟨left,right⟩ := Finset.mem_Icc.mp mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,
      Nat.even_iff.mpr (by omega)⟩
  · intro a ha b hb e
    omega
  · intro i mem
    obtain ⟨h,even⟩ := Finset.mem_filter.mp mem
    obtain ⟨l,r⟩ := Finset.mem_Ico.mp h
    have he := Nat.even_iff.mp even
    exact ⟨i/2,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  · intro n _
    rw [Nat.mul_div_cancel_left n (by decide : 0<2)]

/-- At the first possible loss of precision the product of corrections
is just -1, leaving an unweighted reciprocal sum in the prime field. -/
theorem square_test {q : ℕ} (pr : q.Prime) (lo : 5<q)
    (split : IsSquare (5:ZMod q)) (base : (2 : ZMod (q^2))^(q-1)=1) :
    q^2 ∣ Nat.fib (q-1) ↔
      (∑ n ∈ Finset.Icc 1 ((q-1)/2), (↑(2*n) : ZMod q)⁻¹ * 5^n) = 0 := by
  have t := half_test pr (by decide : 0<1) lo split base
  rw [pow_one] at t
  have flip :
      (∑ n ∈ Finset.Icc 1 ((q-1)/2),
        ((↑(2*n):ZMod q)⁻¹ * ∏ j ∈ Finset.Ico 1 (2*n),
          ((q:ZMod q)*(j:ZMod q)⁻¹-1)) * 5^n) =
        -(∑ n ∈ Finset.Icc 1 ((q-1)/2), (↑(2*n) : ZMod q)⁻¹ * 5^n) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n mem
    have pos := (Finset.mem_Icc.mp mem).1
    have odd : Odd (2*n-1) := Nat.odd_iff.mpr (by omega)
    simp only [ZMod.natCast_self,zero_mul,zero_sub,Finset.prod_const,Nat.card_Ico,
      odd.neg_one_pow,mul_neg,mul_one,neg_mul]
  rw [flip,neg_eq_zero] at t
  exact t

/-- Obtain the two ingredients for the lower-level test from
one and the same prime-power divisor. -/
theorem allowed {p W R q k : ℕ} (pp : p.Prime) (hp4 : p%4=1) (hw : W=(2^p+1)/3)
    (sub : R ∣ W)
    (direct : ∀ q : ℕ, q.Prime → q ∣ R →
      let t := ((q-1)/2)/p
      let s := ((W/q-1)/2)/p
      let b := Nat.gcd t (3*s)
      3 ≤ b ∧ Odd b ∧ q ∣ 2*Nat.fib (p*b+1)-Nat.fib (p*b))
    (pr : q.Prime) (hk : 0 < k) (dv : q^k ∣ R) :
    5<q ∧ IsSquare (5:ZMod q) ∧ (2:ZMod (q^k))^(q-1)=1 := by
  subst W
  obtain ⟨hp,eq,hw2,hw3⟩ := wag_data pp hp4
  have qR := (dvd_pow_self q hk.ne').trans dv
  obtain ⟨lo,lt,_,_,_⟩ := factor_data pp hp hp4 eq hw2 hw3 pr (qR.trans sub)
  have pow : q^k ∣ 2^p+1 := eq ▸ dvd_mul_of_dvd_right (dv.trans sub) 3
  obtain ⟨_,odd,hit⟩ := direct q pr qR
  exact ⟨lo,lucas_split pr lo ((pp.odd_of_ne_two (by omega)).mul odd) hit,
    base_two pr (by omega) hk pp.pos lt pow⟩

/-- When no cube divides R, all that remains of the precision test
is a half-length reciprocal sum over a prime field. This includes the
case that R is squarefree and all repetition was in K. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p%4=1 →
    let W := (2^p+1)/3
    let K := Nat.gcd W (2*Nat.fib (p+1)-Nat.fib p)
    let R := W/K
    ¬ Squarefree W → K.Coprime R → 2^((p-5)/4)<R →
    (∀ q : ℕ, q.Prime → q ∣ R →
      let t := ((q-1)/2)/p
      let s := ((W/q-1)/2)/p
      let b := Nat.gcd t (3*s)
      3 ≤ b ∧ Odd b ∧ q ∣ 2*Nat.fib (p*b+1)-Nat.fib (p*b)) →
    (∀ q : ℕ, q.Prime → ¬ q^3 ∣ R) →
    ∃ q : ℕ, q.Prime ∧ q^2 ∣ R ∧
      (∑ n ∈ Finset.Icc 1 ((q-1)/2), (↑(2*n):ZMod q)⁻¹ * 5^n) ≠ 0

/-- A cube divides R and all first-level sums vanish. A deeper
obstruction still costs one less power of q than the original test. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p%4=1 →
    let W := (2^p+1)/3
    let K := Nat.gcd W (2*Nat.fib (p+1)-Nat.fib p)
    let R := W/K
    ¬ Squarefree W → K.Coprime R → 2^((p-5)/4)<R →
    (∀ q : ℕ, q.Prime → q ∣ R →
      let t := ((q-1)/2)/p
      let s := ((W/q-1)/2)/p
      let b := Nat.gcd t (3*s)
      3 ≤ b ∧ Odd b ∧ q ∣ 2*Nat.fib (p*b+1)-Nat.fib (p*b)) →
    (∃ q : ℕ, q.Prime ∧ q^3 ∣ R) →
    (∀ q : ℕ, q.Prime → q^2 ∣ R →
      (∑ n ∈ Finset.Icc 1 ((q-1)/2), (↑(2*n):ZMod q)⁻¹ * 5^n) = 0) →
    ∃ q k : ℕ, q.Prime ∧ 2 ≤ k ∧ q^(k+1) ∣ R ∧
      (∑ n ∈ Finset.Icc 1 ((q-1)/2),
        ((↑(2*n):ZMod (q^k))⁻¹ * ∏ j ∈ Finset.Ico 1 (2*n),
          ((q:ZMod (q^k))*(j:ZMod (q^k))⁻¹-1)) * 5^n) ≠ 0

/-- Both directions, including the case of a first-level failure
when cubes are present. -/
theorem exact_precision : OMA.R_mo_91350_R1_H2_R1.H1 ↔ (H1 ∧ H2) := by
  constructor
  · intro old
    constructor
    · intro p pp hp4 W K R ns cop size direct noCube
      have sub : R ∣ W := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
      obtain ⟨q,k,pr,hk,dv,miss⟩ := old p pp hp4 ns cop size direct
      have two : k=2 := by
        by_contra ne
        exact noCube q pr ((pow_dvd_pow q (show 3≤k by omega)).trans dv)
      subst k
      obtain ⟨lo,split,base⟩ := allowed pp hp4 rfl sub direct pr (by decide : 0<2) dv
      exact ⟨q,pr,dv,mt (square_test pr lo split base).mpr miss⟩
    · intro p pp hp4 W K R ns cop size direct _ first
      have sub : R ∣ W := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
      obtain ⟨q,k,pr,hk,dv,miss⟩ := old p pp hp4 ns cop size direct
      have high : 3≤k := by
        by_contra! low
        have two : k=2 := by omega
        subst k
        obtain ⟨lo,split,base⟩ := allowed pp hp4 rfl sub direct pr (by decide : 0<2) dv
        exact miss ((square_test pr lo split base).mpr (first q pr dv))
      obtain _|j := k
      · omega
      obtain ⟨lo,split,base⟩ := allowed pp hp4 rfl sub direct pr (Nat.succ_pos j) dv
      exact ⟨q,j,pr,by omega,dv,mt (half_test pr (by omega : 0<j) lo split base).mpr miss⟩
  · rintro ⟨simple,deep⟩ p pp hp4 W K R ns cop size direct
    have sub : R ∣ W := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
    by_cases all : ∀ q : ℕ, q.Prime → q^2 ∣ R →
        (∑ n ∈ Finset.Icc 1 ((q-1)/2), (↑(2*n):ZMod q)⁻¹ * 5^n) = 0
    · by_cases cube : ∃ q : ℕ, q.Prime ∧ q^3 ∣ R
      · obtain ⟨q,k,pr,hk,dv,off⟩ := deep p pp hp4 ns cop size direct cube all
        obtain ⟨lo,split,base⟩ := allowed pp hp4 rfl sub direct pr (Nat.succ_pos k) dv
        exact ⟨q,k+1,pr,by omega,dv,mt (half_test pr (by omega : 0<k) lo split base).mp off⟩
      · obtain ⟨q,pr,dv,off⟩ := simple p pp hp4 ns cop size direct
          (fun z zp dz => cube ⟨z,zp,dz⟩)
        exact (off (all q pr dv)).elim
    · push Not at all
      obtain ⟨q,pr,dv,off⟩ := all
      obtain ⟨lo,split,base⟩ := allowed pp hp4 rfl sub direct pr (by decide : 0<2) dv
      exact ⟨q,2,pr,le_rfl,dv,mt (square_test pr lo split base).mp off⟩

theorem main : H1 → H2 → OMA.R_mo_91350_R1_H2_R1.H1 := by
  intro one two
  exact exact_precision.mpr ⟨one,two⟩

end OMA.R_mo_91350_R1_H2_R1_H1_R1
