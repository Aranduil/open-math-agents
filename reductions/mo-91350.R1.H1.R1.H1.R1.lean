import OMAReductions.R_mo_91350_R1_H1_R1
import Mathlib

/-!
# Removing the triple return in the squarefree Wagstaff case

Source: https://mathoverflow.net/questions/91350
Source: https://github.com/lefttosolve2/open-math-agents/pull/114900
Source: https://github.com/lefttosolve2/open-math-agents/pull/403013
Credit: @jdehorty, Number Rosette framework https://doi.org/10.5281/zenodo.24490947

The question is by pedja. Zander supplied the doubled recurrence and
Tony Reix its prime direction. @JeremyDevs formalized the question and
@KoaOkano proved the original local split. This file builds directly
on @jdehorty's squarefree reduction and the classical Lucas identities.
OpenAI Codex assisted with formalization and verification.

Write W=1+2pU and let L_n be the Lucas numbers. Removing gcd(W,L_p)
left R in the upstream step. On the Number Rosette one can first ask
which remaining labels return after three turns of length p. The odd
triple formula removes exactly gcd(R,L_p^2+3) at this stage.

The remaining primes see a common multiplier T dividing U with
2pT < U. Each contributes c = gcd((q-1)/(2p),U) to T. The full
modulus 2pc gives a simultaneous response condition on the other
factors of W. It applies also when c is composite or divisible by 3.

Both arithmetic exclusions remain open. The theorem exact_descent
proves their joint equivalence to the imported direct-return step.
-/

namespace OMA.R_mo_91350_R1_H1_R1_H1_R1

open OMA.R_mo_91350_R1_H1_R1

/-- The Lucas triple-index identity at an odd index, with no
primality assumption on the base or on any Lucas value. -/
theorem triple {p : ℕ} (hp : Odd p) :
    2*Nat.fib (3*p+1)-Nat.fib (3*p) =
      (2*Nat.fib (p+1)-Nat.fib p)*((2*Nat.fib (p+1)-Nat.fib p)^2+3) := by
  let a : ℝ := (1+Real.sqrt 5)/2
  let b : ℝ := (1-Real.sqrt 5)/2
  have s : a+b=1 := by dsimp [a,b];ring
  have t : a*b= -1 := by
    dsimp [a,b]
    linear_combination (-1/4:ℝ) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  obtain ⟨aa,bb,_,_,_⟩ := root_facts s t
  have luc (n : ℕ) : (↑(2*Nat.fib (n+1)-Nat.fib n):ℝ)=a^n+b^n := by
    have le : Nat.fib n ≤ 2*Nat.fib (n+1) := by
      have := Nat.fib_le_fib_succ (n:=n)
      omega
    rw [Nat.cast_sub le,Nat.cast_mul,Nat.cast_ofNat,fib_expansion aa,fib_expansion bb]
    linear_combination -(Nat.fib n:ℝ)*s
  have e : a^p*b^p= -1 := by rw [← mul_pow,t,hp.neg_one_pow]
  apply (Nat.cast_injective (R:=ℝ))
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,luc,luc,mul_comm 3 p,pow_mul,pow_mul]
  linear_combination -3*(a^p+b^p)*e

/-- Write W=1+2pU. Then the full direct exponent is 3pU.
The distinguished factor 3 can be removed before pooling. -/
theorem grid {p W : ℕ} (pp : p.Prime) (hp : 5 ≤ p)
    (hw : 3*W=2^p+1) (hw2 : W%2=1) :
    let U := (W-1)/(2*p)
    W = 2*p*U+1 ∧ 2^(p-1)-1=3*p*U ∧ Odd (2^(p-1)-1) ∧ Odd U := by
  intro U
  have two : 2^p=2^(p-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel pp.pos]
  have e : 2^(p-1)-1=3*((W-1)/2) := by omega
  have d := fermat_diff pp hp
  rw [e] at d
  have dm : p ∣ (W-1)/2 := (pp.dvd_mul.mp d).resolve_left
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have div : p*U=(W-1)/2 := by
    dsimp [U];rw [← Nat.div_div_eq_div_mul,Nat.mul_div_cancel' dm]
  have op : Odd (2^(p-1)-1) := by
    have h : 2 ∣ 2^(p-1) := dvd_pow_self _ (by omega)
    have z : 0 < (2:ℕ)^(p-1) := by positivity
    exact Nat.odd_iff.mpr (by omega)
  have k : 2^(p-1)-1=3*p*U := by rw [e,mul_assoc,div]
  have ud : U ∣ 2^(p-1)-1 := k.symm ▸ (dvd_mul_left U (3*p))
  exact ⟨by rw [mul_assoc,div];omega,k,op,(op.coprime_two_right.of_dvd_left ud).odd_of_right⟩

/-- A prime of R in the triple layer is 1 modulo 6p. -/
theorem triple_layer {p q : ℕ} (pp : p.Prime) (hp : 5 ≤ p) (pr : q.Prime)
    (lo : 5 < q) (mp : p ∣ (q-1)/2) (miss : ¬ q ∣ 2*Nat.fib (p+1)-Nat.fib p)
    (hit : q ∣ (2*Nat.fib (p+1)-Nat.fib p)^2+3) : 6*p ∣ q-1 := by
  have odd := pp.odd_of_ne_two (by omega)
  have o3 := (show Odd 3 by decide).mul odd
  have full : q ∣ 2*Nat.fib (3*p+1)-Nat.fib (3*p) := by
    rw [triple odd]; exact dvd_mul_of_dvd_right hit _
  have d3 : 3 ∣ (q-1)/2 := by
    by_contra no
    have c := (Nat.prime_three.coprime_iff_not_dvd.mpr no).symm
    have g : Nat.gcd ((q-1)/2) (3*p) ∣ p := by
      have dc := c.of_dvd_left (Nat.gcd_dvd_left ((q-1)/2) (3*p))
      exact dc.dvd_of_dvd_mul_left (Nat.gcd_dvd_right _ _)
    exact miss ((odd_compression pr lo o3 g (dvd_mul_left p 3)).mp full)
  have cop := Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬ 3 ∣ p from fun d =>
    (by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp d; omega))
  have d := cop.mul_dvd_of_dvd_of_dvd d3 mp
  have qo := pr.eq_two_or_odd
  rw [show 6*p=2*(3*p) by ring,show q-1=2*((q-1)/2) by omega]
  exact Nat.mul_dvd_mul_left _ d

/-- The full common multiplier c captures every direct order after
the fixed factor 3p. The modulus of the response test will be 2pc. -/
theorem local_period {p q U : ℕ} (pm : p ∣ (q-1)/2)
    (e : 2^(p-1)-1=3*p*U) :
    let t := ((q-1)/2)/p
    let c := Nat.gcd t U
    Nat.gcd ((q-1)/2) (2^(p-1)-1) ∣ 3*p*c ∧
      3*p*c ∣ 2^(p-1)-1 := by
  intro t c
  have mt : p*t=(q-1)/2 := Nat.mul_div_cancel' pm
  constructor
  · have d : Nat.gcd ((q-1)/2) (2^(p-1)-1) ∣ 3*p*t := by
      rw [mul_assoc,mt];exact (Nat.gcd_dvd_left _ _).trans (dvd_mul_left _ _)
    have du : Nat.gcd ((q-1)/2) (2^(p-1)-1) ∣ 3*p*U :=
      (Nat.gcd_dvd_right _ _).trans e.dvd
    have both := Nat.dvd_gcd d du
    rw [Nat.gcd_mul_left] at both
    exact both
  · rw [e]; exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right _ _)

/-- The least common multiple only uses part of the factor budget.
For a composite squarefree W there are at least two factors 2p to
remove from the product, even if the chosen support is a proper subset. -/
theorem common_bound {p W U Y : ℕ} (pp : p.Prime) (hp : 5 ≤ p)
    (hp4 : p%4=1) (hw : 3*W=2^p+1) (hw2 : W%2=1) (hw3 : ¬ 3 ∣ W)
    (sf : Squarefree W) (comp : ¬ W.Prime) (sub : Y ∣ W)
    (gridW : W=2*p*U+1) (ou : Odd U) :
    let T := Y.primeFactors.lcm (fun q => Nat.gcd (((q-1)/2)/p) U)
    T ∣ U ∧ 2*p*T < U := by
  intro T
  let S := W.primeFactors
  let t := fun q : ℕ => ((q-1)/2)/p
  have nz : W ≠ 0 := by omega
  have eql : W = ∏ q ∈ S, q := by
    refine (Nat.prod_primeFactors_pow_factorization nz).trans ?_
    apply Finset.prod_congr rfl
    intro q h
    rw [Nat.factorization_eq_one_of_squarefree sf (Nat.prime_of_mem_primeFactors h)
      (Nat.dvd_of_mem_primeFactors h),pow_one]
  have card : 2 ≤ S.card := by
    by_contra! no
    have nonempty : S.Nonempty := by
      obtain ⟨q,pr,dq⟩ := Nat.exists_prime_and_dvd (show W ≠ 1 by
        have high : 2^2 ≤ 2^p := Nat.pow_le_pow_right (by decide) (by omega)
        omega)
      exact ⟨q,Nat.mem_primeFactors.mpr ⟨pr,dq,nz⟩⟩
    have cardpos := Finset.card_pos.mpr nonempty
    obtain ⟨q,eq⟩ := Finset.card_eq_one.mp (show S.card=1 by omega)
    have qp := Nat.prime_of_mem_primeFactors (show q ∈ S by rw [eq];simp)
    rw [eq,Finset.prod_singleton] at eql
    exact comp (eql.symm ▸ qp)
  have factor (q : ℕ) (h : q ∈ S) : 0 < 2*p*t q ∧ 2*p*t q < q := by
    obtain ⟨pr,dq,_⟩ := Nat.mem_primeFactors.mp h
    obtain ⟨lo,_,_,pm,qo⟩ := factor_data pp hp hp4 hw hw2 hw3 pr dq
    have e : p*t q=(q-1)/2 := Nat.mul_div_cancel' pm
    rw [mul_assoc,e];omega
  have budget : (2*p)^S.card * (∏ q ∈ S, t q) < W := by
    have eq : (∏ q ∈ S, 2*p*t q)=(2*p)^S.card * (∏ q ∈ S, t q) := by
      rw [Finset.prod_mul_distrib,Finset.prod_const]
    rw [← eq,eql]
    exact Finset.prod_lt_prod_of_nonempty (fun q h => (factor q h).1)
      (fun q h => (factor q h).2) (Finset.card_pos.mp (by omega : 0<S.card))
  have div : T ∣ ∏ q ∈ S, t q := by
    apply Finset.lcm_dvd
    intro q h
    have mem : q ∈ S := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors h,(Nat.dvd_of_mem_primeFactors h).trans sub,nz⟩
    exact (Nat.gcd_dvd_left _ _).trans (Finset.dvd_prod_of_mem t mem)
  have prodpos : 0 < ∏ q ∈ S, t q := by
    refine Finset.prod_pos (fun q h => ?_)
    exact Nat.pos_of_ne_zero (fun z => by have e := (factor q h).1;rw [z,mul_zero] at e;omega)
  have top := (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega : 0 < 2*p) card)
    (Nat.le_of_dvd prodpos div)).trans_lt budget
  rw [sq,mul_assoc] at top
  have lim := Nat.le_of_mul_le_mul_left
    (show 2*p*(2*p*T) ≤ 2*p*U by omega) (by omega : 0<2*p)
  have even : 2 ∣ 2*p*T := dvd_mul_of_dvd_left (dvd_mul_right 2 p) T
  have ot := Nat.odd_iff.mp ou
  exact ⟨Finset.lcm_dvd (fun _ _ => Nat.gcd_dvd_right _ _),by omega⟩

/-- If q misses both early layers, its remaining multiplier c is not 1.
The complete modulus 2pc, including all of its prime powers, controls
the product of the other factors. -/
theorem full_response {p W q U : ℕ} (pp : p.Prime) (hp : 5 ≤ p)
    (hp4 : p%4=1) (hw : 3*W=2^p+1) (hw2 : W%2=1) (hw3 : ¬ 3 ∣ W)
    (sf : Squarefree W) (pr : q.Prime) (div : q ∣ W)
    (gridW : W=2*p*U+1) (e : 2^(p-1)-1=3*p*U)
    (odd : Odd (2^(p-1)-1)) (ou : Odd U)
    (miss : ¬q ∣ 2*Nat.fib (p+1)-Nat.fib p)
    (miss3 : ¬q ∣ (2*Nat.fib (p+1)-Nat.fib p)^2+3)
    (hit : q ∣ 2*Nat.fib (2^(p-1)-1+1)-Nat.fib (2^(p-1)-1)) :
    let c := Nat.gcd (((q-1)/2)/p) U
    1<c ∧ Odd c ∧
    ∀ x ∈ W.primeFactors, ∀ m : ℕ, ¬ 2*p*c ∣ x^m-1 →
      ∃ y ∈ W.primeFactors, y ≠ q ∧ y ≠ x ∧ ¬ 2*p*c ∣ y^m-1 := by
  intro c
  obtain ⟨lo,_,_,pm,qo⟩ := factor_data pp hp hp4 hw hw2 hw3 pr div
  have cu : c ∣ U := Nat.gcd_dvd_right _ _
  have oc := (ou.coprime_two_right.of_dvd_left cu).odd_of_right
  have different : c ≠ 1 := by
    intro one
    obtain ⟨low,high⟩ := local_period pm e
    have h : q ∣ 2*Nat.fib (3*p*c+1)-Nat.fib (3*p*c) :=
      (odd_compression pr lo odd low high).mp hit
    rw [one,mul_one,triple (pp.odd_of_ne_two (by omega))] at h
    exact (pr.dvd_mul.mp h).elim miss miss3
  have large : 1 < c := by have := Nat.odd_iff.mp oc;omega
  have fixed (z : ℕ) (pos : 0 < z) (d : 2*p*c ∣ z-1) : (z:ZMod (2*p*c))=1 := by
    rwa [← sub_eq_zero,← Nat.cast_one,← Nat.cast_sub pos,ZMod.natCast_eq_zero_iff]
  have w1 : 2*p*c ∣ W-1 := by
    rw [gridW,Nat.add_sub_cancel]
    exact Nat.mul_dvd_mul_left _ cu
  have q1 : 2*p*c ∣ q-1 := by
    have d : p*c ∣ (q-1)/2 :=
      (Nat.dvd_div_iff_mul_dvd pm).mp (Nat.gcd_dvd_left _ _)
    rw [show q-1=2*((q-1)/2) by omega,mul_assoc]
    exact Nat.mul_dvd_mul_left 2 d
  exact ⟨large,oc,response sf (by omega) (fixed W (by omega) w1) (fixed q pr.pos q1)⟩

/-- A counterexample on the full direct index produces a *proper*
divisor T of U, simultaneously capturing all remaining periods.
Conversely even an arbitrary divisor T with this Lucas hit suffices
to reconstruct the full hit. -/
theorem descend {p W U R : ℕ} (pp : p.Prime) (hp : 5 ≤ p)
    (hp4 : p%4=1) (hw : 3*W=2^p+1) (hw2 : W%2=1) (hw3 : ¬ 3 ∣ W)
    (sf : Squarefree W) (comp : ¬ W.Prime) (sub : R ∣ W)
    (gridW : W=2*p*U+1) (e : 2^(p-1)-1=3*p*U) (om : Odd (2^(p-1)-1)) (ou : Odd U) :
    let L := 2*Nat.fib (p+1)-Nat.fib p
    let Y := R / Nat.gcd R (L^2+3)
    (∀ q : ℕ, q.Prime → q ∣ R → q ∣ 2*Nat.fib (2^(p-1)-1+1)-Nat.fib (2^(p-1)-1)) ↔
      ∃ T : ℕ, T ∣ U ∧ 2*p*T<U ∧
        (∀ q : ℕ, q.Prime → q ∣ Y → Nat.gcd (((q-1)/2)/p) U ∣ T) ∧
        Y ∣ 2*Nat.fib (3*p*T+1)-Nat.fib (3*p*T) := by
  intro L Y
  have yr : Y ∣ R := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have yw := yr.trans sub
  have rsf := sf.squarefree_of_dvd sub
  have ysf := sf.squarefree_of_dvd yw
  have yn : Y ≠ 0 := by intro z;rw [z,zero_dvd_iff] at yw;omega
  constructor
  · intro all
    let T := Y.primeFactors.lcm (fun q => Nat.gcd (((q-1)/2)/p) U)
    obtain ⟨tu,small⟩ := common_bound pp hp hp4 hw hw2 hw3 sf comp yw gridW ou
    have part (q : ℕ) (pr : q.Prime) (d : q ∣ Y) : Nat.gcd (((q-1)/2)/p) U ∣ T :=
      Finset.dvd_lcm (f:=fun q => Nat.gcd (((q-1)/2)/p) U) (Nat.mem_primeFactors.mpr ⟨pr,d,yn⟩)
    refine ⟨T,tu,small,part,(prime_assembly ysf).mpr ?_⟩
    intro q pr d
    obtain ⟨lo,_,_,pm,_⟩ := factor_data pp hp hp4 hw hw2 hw3 pr (d.trans yw)
    have low := (local_period pm e).1.trans (Nat.mul_dvd_mul_left (3*p) (part q pr d))
    have high := (Nat.mul_dvd_mul_left (3*p) tu).trans e.symm.dvd
    exact (odd_compression pr lo om low high).mp (all q pr (d.trans yr))
  · rintro ⟨T,tu,_,_,hit⟩ q pr dq
    have lo := (factor_data pp hp hp4 hw hw2 hw3 pr (dq.trans sub)).1
    by_cases early : q ∣ L^2+3
    · have h : q ∣ 2*Nat.fib (3*p+1)-Nat.fib (3*p) := by
        rw [triple (pp.odd_of_ne_two (by omega))]
        exact dvd_mul_of_dvd_right early _
      exact odd_multiple pr lo om ((dvd_mul_right (3*p) U).trans e.symm.dvd) h
    · have yq : q ∣ Y := (leftover_iff rsf pr).mpr ⟨dq,early⟩
      exact odd_multiple pr lo om ((Nat.mul_dvd_mul_left (3*p) tu).trans e.symm.dvd)
        (yq.trans hit)

/-- The remaining primes all return at the fixed index 3p.
The exponent in the test has been replaced by a quadratic expression. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p%4=1 →
    let W := (2^p+1)/3
    let L := 2*Nat.fib (p+1)-Nat.fib p
    let R := W / Nat.gcd W L
    ¬ W.Prime → Squarefree W → 2^((p-5)/4)<R →
    (∀ q : ℕ, q.Prime → q ∣ R → 6*p ∣ q-1) →
    ¬ R ∣ L^2+3

/-- After both early layers, only a proper divisor of U is needed.
The cofactor test uses the full modulus 2pc at each surviving prime. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p%4=1 →
    let W := (2^p+1)/3
    let U := (W-1)/(2*p)
    let L := 2*Nat.fib (p+1)-Nat.fib p
    let R := W / Nat.gcd W L
    let C := Nat.gcd R (L^2+3)
    let Y := R / C
    ¬ W.Prime → Squarefree W → 2^((p-5)/4)<R → 1<Y →
    (∀ q : ℕ, q.Prime → q ∣ C → 6*p ∣ q-1) →
    (∀ q : ℕ, q.Prime → q ∣ Y →
      let c := Nat.gcd (((q-1)/2)/p) U
      1<c ∧ Odd c ∧ ∀ x ∈ W.primeFactors, ∀ m : ℕ, ¬ 2*p*c ∣ x^m-1 →
        ∃ y ∈ W.primeFactors, y ≠ q ∧ y ≠ x ∧ ¬ 2*p*c ∣ y^m-1) →
    ∀ T : ℕ, 1<T → T ∣ U → 2*p*T<U →
      (∀ q : ℕ, q.Prime → q ∣ Y → Nat.gcd (((q-1)/2)/p) U ∣ T) →
      ¬ Y ∣ 2*Nat.fib (3*p*T+1)-Nat.fib (3*p*T)

/-- Remove the redundant support hypothesis in the upstream goal:
it is recovered from the Lucas hit itself. -/
theorem direct_iff : OMA.R_mo_91350_R1_H1_R1.H1 ↔
    ∀ p : ℕ, p.Prime → p%4=1 →
      let W := (2^p+1)/3
      let L := 2*Nat.fib (p+1)-Nat.fib p
      let R := W / Nat.gcd W L
      ¬ W.Prime → Squarefree W → 2^((p-5)/4)<R →
      ¬ (∀ q : ℕ, q.Prime → q ∣ R →
        q ∣ 2*Nat.fib (2^(p-1)-1+1)-Nat.fib (2^(p-1)-1)) := by
  constructor
  · intro step p pp hp4 W L R comp sf size all
    obtain ⟨hp,hw,hw2,hw3⟩ := wag_data pp hp4
    obtain ⟨_,_,om,_⟩ := grid pp hp hw hw2
    have sub : R ∣ W := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
    have lo (q : ℕ) (pr : q.Prime) (d : q ∣ R) : 5<q :=
      (factor_data pp hp hp4 hw hw2 hw3 pr (d.trans sub)).1
    have rn : R ≠ 0 := (lt_of_le_of_lt (Nat.zero_le _) size).ne'
    apply step p pp hp4 comp sf size _ ((pool_iff (sf.squarefree_of_dvd sub) rn lo om).mp all)
    intro q pr d
    obtain ⟨dq,miss⟩ := (leftover_iff sf pr).mp d
    exact direct_support pp hp hp4 hw hw2 hw3 sf pr dq miss (all q pr d)
  · intro reject p pp hp4 W R D comp sf size _ hit
    obtain ⟨hp,hw,hw2,hw3⟩ := wag_data pp hp4
    obtain ⟨_,_,om,_⟩ := grid pp hp hw hw2
    have sub : R ∣ W := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
    have lo (q : ℕ) (pr : q.Prime) (d : q ∣ R) : 5<q :=
      (factor_data pp hp hp4 hw hw2 hw3 pr (d.trans sub)).1
    have rn : R ≠ 0 := (lt_of_le_of_lt (Nat.zero_le _) size).ne'
    exact reject p pp hp4 comp sf size ((pool_iff (sf.squarefree_of_dvd sub) rn lo om).mpr hit)

/-- Neither of the new obligations needs an assumption stronger than
the original one. Both directions are verified against its actual type. -/
theorem exact_descent : OMA.R_mo_91350_R1_H1_R1.H1 ↔ (H1 ∧ H2) := by
  rw [direct_iff]
  constructor
  · intro reject
    constructor
    · intro p pp hp4 W L R comp sf size _ short
      obtain ⟨hp,hw,hw2,hw3⟩ := wag_data pp hp4
      obtain ⟨_,e,om,_⟩ := grid pp hp hw hw2
      have sub : R ∣ W := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
      apply reject p pp hp4 comp sf size
      intro q pr d
      have lo := (factor_data pp hp hp4 hw hw2 hw3 pr (d.trans sub)).1
      have hit : q ∣ 2*Nat.fib (3*p+1)-Nat.fib (3*p) := by
        rw [triple (pp.odd_of_ne_two (by omega))]
        exact dvd_mul_of_dvd_right (d.trans short) _
      exact odd_multiple pr lo om ((dvd_mul_right (3*p) _).trans e.symm.dvd) hit
    · intro p pp hp4 W U L R C Y comp sf size _ _ _ T _ tu bound common hit
      obtain ⟨hp,hw,hw2,hw3⟩ := wag_data pp hp4
      obtain ⟨gw,e,om,ou⟩ := grid pp hp hw hw2
      have sub : R ∣ W := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
      exact reject p pp hp4 comp sf size
        ((descend pp hp hp4 hw hw2 hw3 sf comp sub gw e om ou).mpr ⟨T,tu,bound,common,hit⟩)
  · rintro ⟨short,long⟩ p pp hp4 W L R comp sf size all
    obtain ⟨hp,hw,hw2,hw3⟩ := wag_data pp hp4
    obtain ⟨gw,e,om,ou⟩ := grid pp hp hw hw2
    let U := (W-1)/(2*p)
    let C := Nat.gcd R (L^2+3)
    let Y := R/C
    have sub : R ∣ W := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
    have rsf := sf.squarefree_of_dvd sub
    have early (q : ℕ) (pr : q.Prime) (d : q ∣ R) (h : q ∣ L^2+3) : 6*p ∣ q-1 := by
      obtain ⟨dw,miss⟩ := (leftover_iff sf pr).mp d
      obtain ⟨lo,_,_,pm,_⟩ := factor_data pp hp hp4 hw hw2 hw3 pr dw
      exact triple_layer pp hp pr lo pm miss h
    have no : ¬ R ∣ L^2+3 := fun h =>
      short p pp hp4 comp sf size (fun q pr d => early q pr d (d.trans h)) h
    have rn : R ≠ 0 := (lt_of_le_of_lt (Nat.zero_le _) size).ne'
    have big : 1<Y := large_quotient rn no
    have info (q : ℕ) (pr : q.Prime) (d : q ∣ Y) :
        let c := Nat.gcd (((q-1)/2)/p) U
        1<c ∧ Odd c ∧ ∀ x ∈ W.primeFactors, ∀ m : ℕ, ¬ 2*p*c ∣ x^m-1 →
          ∃ y ∈ W.primeFactors, y ≠ q ∧ y ≠ x ∧ ¬ 2*p*c ∣ y^m-1 := by
      obtain ⟨dr,miss3⟩ := (leftover_iff rsf pr).mp d
      obtain ⟨dw,miss⟩ := (leftover_iff sf pr).mp dr
      exact full_response pp hp hp4 hw hw2 hw3 sf pr dw gw e om ou miss miss3 (all q pr dr)
    obtain ⟨T,tu,bound,common,hit⟩ := (descend pp hp hp4 hw hw2 hw3 sf comp sub gw e om ou).mp all
    obtain ⟨q,pr,d⟩ := Nat.exists_prime_and_dvd (show Y ≠ 1 by omega)
    have cpos := (info q pr d).1
    have tp : 0<T := Nat.pos_of_ne_zero (fun z => by
      rw [z,zero_dvd_iff] at tu
      have val := Nat.odd_iff.mp ou
      omega)
    have heavy := cpos.trans_le (Nat.le_of_dvd tp (common q pr d))
    apply long p pp hp4 comp sf size big _ info T heavy tu bound common hit
    intro x px dx
    exact early x px (dx.trans (Nat.gcd_dvd_left _ _)) (dx.trans (Nat.gcd_dvd_right _ _))

theorem main : H1 → H2 → OMA.R_mo_91350_R1_H1_R1.H1 := by
  intro small large
  exact exact_descent.mpr ⟨small,large⟩

end OMA.R_mo_91350_R1_H1_R1_H1_R1
