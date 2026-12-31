import OMAStatements.S_mo_395593

-- Reduction mo-395593.R1 of Belyi functions with prescribed image of a given point
-- Credit: @TheWaler
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_395593_R1

/-!
A descent on positive rational numbers below one. In the two residual
intervals each hypothesis asks for *some* smaller input, with no prescribed
source. Power targets, their complements, the unit fractions and the first
two balanced cases are handled here.

The reflection is due to Harry-Jing (Left to Solve board, 3102943).
The signed odd targets use Harry-Jing's family (3102988).
The passage to all integers uses perturbedmuffin's idea (3109120).
The degree-15 and degree-7 maps are from the searches recorded in
3403857 and 3403625. All certificates below are checked symbolically.
-/

/-- Find one shorter rational input for each unbalanced primitive ratio.
The special targets with numerator one are already covered. -/
def H1 : Prop :=
  ∀ x : ℚ, 0 < x → x < 1/3 → 7 ≤ x.den → x.num ≠ 1 →
    (∀ z : ℚ, ∀ n : ℕ, 2 ≤ n → z^n ≠ x ∧ z^n ≠ 1-x) →
    ∃ y : ℚ, 0 < y ∧ y < 1 ∧ y.den < x.den ∧
      ∃ f : RatFunc ℚ, OMA.S_mo_395593.isMarkedBelyi f ∧ f.denom.eval y ≠ 0 ∧
        f.num.eval y = x * f.denom.eval y

/-- The balanced case. The two fractions of smallest denominator are
handled directly by maps of degrees 15 and 7 from the harmonic class. -/
def H2 : Prop :=
  ∀ x : ℚ, 1/3 < x → x < 1/2 → 8 ≤ x.den →
    (∀ z : ℚ, ∀ n : ℕ, 2 ≤ n → z^n ≠ x ∧ z^n ≠ 1-x) →
    ∃ y : ℚ, 0 < y ∧ y < 1 ∧ y.den < x.den ∧
      ∃ f : RatFunc ℚ, OMA.S_mo_395593.isMarkedBelyi f ∧ f.denom.eval y ≠ 0 ∧
        f.num.eval y = x * f.denom.eval y

open Polynomial Filter Topology
open OMA.S_mo_395593

set_option maxHeartbeats 3000000 in
/-- Homogeneous substitution computed by Horner recursion. The two evaluation
rules apply in the finite chart and to the highest possible coefficient. -/
theorem homogeneousSubst {A B P : ℚ[X]} {d n : ℕ}
    (ha : A.natDegree ≤ d) (hb : B.natDegree ≤ d) (hp : P.natDegree ≤ n) :
    ∃ R : ℚ[X], R.natDegree ≤ n*d ∧
      (∀ z : ℂ, aeval z R = if aeval z B = 0
        then aeval z A ^ n * (P.coeff n : ℂ)
        else aeval z B ^ n * aeval (aeval z A / aeval z B) P) ∧
      (R.coeff (n*d) : ℂ) = if (B.coeff d : ℂ) = 0
        then (A.coeff d : ℂ) ^ n * (P.coeff n : ℂ)
        else (B.coeff d : ℂ) ^ n * aeval ((A.coeff d : ℂ) / (B.coeff d : ℂ)) P := by
  induction n generalizing P with
  | zero =>
    have e := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)
    refine ⟨C (P.coeff 0), by simp, ?_, ?_⟩
    · intro z
      simp [show ∀ t : ℂ, aeval t P = (P.coeff 0 : ℂ) from fun t => by
        conv_lhs => rw [e]
        simp]
    · simp [show ∀ t : ℂ, aeval t P = (P.coeff 0 : ℂ) from fun t => by
        conv_lhs => rw [e]
        simp]
  | succ n ih =>
    obtain ⟨R, hd, hr, hc⟩ := ih (P := P.divX) (by
      rw [natDegree_divX_eq_natDegree_tsub_one]
      omega)
    have step (a b : ℂ) :
        (if b = 0 then a ^ n * (P.divX.coeff n : ℂ)
         else b ^ n * aeval (a / b) P.divX) * a + (P.coeff 0 : ℂ) * b ^ (n+1)
        = if b = 0 then a ^ (n+1) * (P.coeff (n+1) : ℂ)
          else b ^ (n+1) * aeval (a / b) P := by
      by_cases H : b = 0
      · simp [H, coeff_divX, pow_succ]
        ring
      · rw [if_neg H, if_neg H]
        have e := congrArg (aeval (a/b) : ℚ[X] →ₐ[ℚ] ℂ) (P.divX_mul_X_add)
        simp only [map_add, map_mul, aeval_X, aeval_C, eq_ratCast] at e
        rw [← e, pow_succ]
        field_simp
    refine ⟨R*A + C (P.coeff 0) * B^(n+1), ?_, ?_, ?_⟩
    · apply natDegree_add_le_of_degree_le  -- degree bound
      · rw [Nat.succ_mul]
        exact natDegree_mul_le.trans (Nat.add_le_add hd ha)
      · exact (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (Nat.mul_le_mul_left _ hb))
    · intro z
      simp only [map_add, map_mul, map_pow, aeval_C, eq_ratCast, hr]
      exact step _ _
    · rw [coeff_add, coeff_C_mul, coeff_pow_of_natDegree_le hb,
        show (R*A).coeff ((n+1)*d) = R.coeff (n*d) * A.coeff d from by
          rw [Nat.succ_mul, coeff_mul_add_eq_of_natDegree_le hd ha]]
      push_cast
      rw [hc]
      exact step _ _

theorem fractionDeriv (P Q : ℚ[X]) (z : ℂ) (h : aeval z Q ≠ 0) :
    HasDerivAt (fun y : ℂ => aeval y P / aeval y Q)
      (aeval z (P.derivative * Q - P * Q.derivative) / (aeval z Q)^2) z := by
  simp only [map_sub, map_mul]
  exact (P.hasDerivAt_aeval z).div (Q.hasDerivAt_aeval z) h

theorem evalAtRat (P : ℚ[X]) (x : ℚ) :
    aeval (x : ℂ) P = ((P.eval x : ℚ) : ℂ) := by
  rw [aeval_def]
  simpa using (eval₂_at_apply (p := P) (algebraMap ℚ ℂ) x)

set_option maxHeartbeats 3000000 in
theorem markAtTop {P Q : ℚ[X]} {d : ℕ} (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d)
    (hne : (P.coeff d : ℂ) ≠ 0 ∨ (Q.coeff d : ℂ) ≠ 0)
    (hm : (P.coeff d : ℂ) = 0 ∨ (Q.coeff d : ℂ) = 0 ∨ (P.coeff d : ℂ) = (Q.coeff d : ℂ)) :
    P.degree ≠ Q.degree ∨ P.leadingCoeff = Q.leadingCoeff := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  have hd := natDegree_eq_of_degree_eq (not_ne_iff.mp h)
  by_cases he : P.natDegree = d
  · have e : Q.natDegree = d := hd.symm.trans he
    have eqP : P.coeff d = P.leadingCoeff := he ▸ P.coeff_natDegree
    have eqQ : Q.coeff d = Q.leadingCoeff := e ▸ Q.coeff_natDegree
    rw [eqP, eqQ] at hm hne
    rcases hm with a | a | a
    · have u : P = 0 := leadingCoeff_eq_zero.mp (by exact_mod_cast a)
      have v : Q = 0 := degree_eq_bot.mp (by rw [← not_ne_iff.mp h, u, degree_zero])
      simp [u, v]
    · have v : Q = 0 := leadingCoeff_eq_zero.mp (by exact_mod_cast a)
      have u : P = 0 := degree_eq_bot.mp (by rw [not_ne_iff.mp h, v, degree_zero])
      simp [u, v]
    · exact_mod_cast a
  · have a := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne hp he)
    have b := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne hq (hd ▸ he))
    simp [a, b] at hne

set_option maxHeartbeats 3000000 in
theorem topOfMap {f : RatFunc ℚ} (hf : isMarkedBelyi f) :
    let d := max f.num.natDegree f.denom.natDegree
    ((f.num.coeff d : ℂ) ≠ 0 ∨ (f.denom.coeff d : ℂ) ≠ 0) ∧
    ((f.num.coeff d : ℂ) = 0 ∨ (f.denom.coeff d : ℂ) = 0 ∨
      (f.num.coeff d : ℂ) = (f.denom.coeff d : ℂ)) := by
  have pn := RatFunc.num_ne_zero (show f ≠ 0 from by simpa using hf.1 0)
  have qn := RatFunc.denom_ne_zero f
  dsimp only
  rcases lt_trichotomy f.num.natDegree f.denom.natDegree with h | h | h
  · rw [max_eq_right h.le, coeff_eq_zero_of_natDegree_lt h, coeff_natDegree]
    simp [leadingCoeff_ne_zero.mpr qn]
  · have e : f.num.degree = f.denom.degree := by
      rw [degree_eq_natDegree pn, degree_eq_natDegree qn, h]
    have l := Or.resolve_left hf.2.2.2.1 (not_not.mpr e)
    rw [max_eq_left h.ge, coeff_natDegree, h, coeff_natDegree, l]
    simp [leadingCoeff_ne_zero.mpr qn]
  · rw [max_eq_left h.le, coeff_eq_zero_of_natDegree_lt h, coeff_natDegree]
    simp [leadingCoeff_ne_zero.mpr pn]

theorem markedRegular {f : RatFunc ℚ} (hf : isMarkedBelyi f) (z : ℂ)
    (hp : aeval z f.num ≠ 0) (hq : aeval z f.denom ≠ 0)
    (he : aeval z f.num ≠ aeval z f.denom) :
    z ≠ 0 ∧ z ≠ 1 ∧ ∃ r : ℂ, r ≠ 0 ∧ HasDerivAt
      (fun y : ℂ => aeval y f.num / aeval y f.denom) r z := by
  have hm : ¬hasMarkedImage f z := by simp [hasMarkedImage, hp, hq, he]
  exact ⟨fun u => hm (u.symm ▸ hf.2.1), fun u => hm (u.symm ▸ hf.2.2.1),
    _, div_ne_zero (mt (hf.2.2.2.2 z) hm) (pow_ne_zero _ hq), fractionDeriv _ _ _ hq⟩

set_option maxHeartbeats 3000000 in
/-- Transfer certificates from an unreduced polynomial pair to the reduced pair
used by RatFunc. The common factor cannot vanish anywhere in the finite chart. -/
theorem pairCertificate {P Q : ℚ[X]} {a b : ℚ}
    (hb : b ≠ 0) (hb' : b ≠ 1)
    (hfin : ∀ z : ℂ, aeval z P ≠ 0 ∨ aeval z Q ≠ 0)
    (hinf : P.degree ≠ Q.degree ∨ P.leadingCoeff = Q.leadingCoeff)
    (hreg : ∀ z : ℂ, aeval z P ≠ 0 → aeval z Q ≠ 0 → aeval z P ≠ aeval z Q →
      z ≠ 0 ∧ z ≠ 1 ∧ ∃ r : ℂ, r ≠ 0 ∧ HasDerivAt
        (fun y : ℂ => aeval y P / aeval y Q) r z)
    (hQ : aeval (a : ℂ) Q ≠ 0)
    (hP : aeval (a : ℂ) P = (b : ℂ) * aeval (a : ℂ) Q) :
    ∃ f : RatFunc ℚ, isMarkedBelyi f ∧ f.denom.eval a ≠ 0 ∧
      f.num.eval a = b * f.denom.eval a := by
  let f := algebraMap ℚ[X] (RatFunc ℚ) P / algebraMap ℚ[X] (RatFunc ℚ) Q
  have qn : Q ≠ 0 := by intro u; simp [u] at hQ
  obtain ⟨L, hl⟩ := (RatFunc.denom_dvd (x := f) qn).mpr ⟨P, rfl⟩
  have pl : P = f.num * L := by
    have e := (RatFunc.num_mul_eq_mul_denom_iff (x := f) (p := P) qn).mpr rfl
    rw [hl] at e
    apply mul_right_cancel₀ (RatFunc.denom_ne_zero f)
    rw [← e]
    ring
  have ln : L ≠ 0 := by intro h; simp [h, hl] at qn
  have hlz (z : ℂ) : aeval z L ≠ 0 := by
    intro h
    simpa [pl, hl, h] using hfin z
  have hfn (z : ℂ) (np : aeval z f.num ≠ 0) (nq : aeval z f.denom ≠ 0)
      (ne : aeval z f.num ≠ aeval z f.denom) :
      z ≠ 0 ∧ z ≠ 1 ∧ aeval z (f.num.derivative*f.denom - f.num*f.denom.derivative) ≠ 0 := by
    obtain ⟨h0,h1,r,hr,hd⟩ := hreg z
      (by rw [pl, map_mul]; exact mul_ne_zero np (hlz z))
      (by rw [hl, map_mul]; exact mul_ne_zero nq (hlz z))
      (by rw [pl, hl, map_mul, map_mul]; exact fun e => ne (mul_right_cancel₀ (hlz z) e))
    have h' : HasDerivAt (fun y : ℂ => aeval y f.num / aeval y f.denom) r z := by
      apply hd.congr_of_eventuallyEq
      filter_upwards with y
      rw [pl, hl, map_mul, map_mul, mul_div_mul_right _ _ (hlz y)]
    refine ⟨h0, h1, fun e => hr ?_⟩
    rw [h'.unique (fractionDeriv _ _ _ nq), e, zero_div]
  have qm : aeval (a : ℂ) f.denom ≠ 0 := by
    rw [hl, map_mul] at hQ
    exact (mul_ne_zero_iff.mp hQ).1
  have pm : aeval (a : ℂ) f.num = (b : ℂ) * aeval (a : ℂ) f.denom := by
    rw [pl, hl, map_mul, map_mul, ← mul_assoc] at hP
    exact mul_right_cancel₀ (hlz _) hP
  have b0 : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  have b1 : (b : ℂ) ≠ 1 := by exact_mod_cast hb'
  have pn : aeval (a : ℂ) f.num ≠ 0 := by rw [pm]; exact mul_ne_zero b0 qm
  have wsp := (hfn a pn qm (by rw [pm]; exact fun h => b1 ((mul_left_eq_self₀.mp h).resolve_right qm))).2.2
  have hi : infinityHasMarkedImage f := by
    unfold infinityHasMarkedImage
    refine or_iff_not_imp_left.mpr fun h => ?_
    rw [pl, hl, degree_mul, degree_mul, not_ne_iff.mp h, leadingCoeff_mul, leadingCoeff_mul] at hinf
    exact mul_right_cancel₀ (leadingCoeff_ne_zero.mpr ln) (hinf.resolve_left (not_not.mpr rfl))
  refine ⟨f, ⟨?_, ?_, ?_, hi, ?_⟩, ?_, ?_⟩
  · intro c e
    rw [e, RatFunc.num_C, RatFunc.denom_C] at wsp; simp at wsp
  · by_contra h
    simp only [hasMarkedImage, not_or] at h
    exact (hfn 0 h.2.1 h.1 h.2.2).1 rfl
  · by_contra h
    simp only [hasMarkedImage, not_or] at h
    exact (hfn 1 h.2.1 h.1 h.2.2).2.1 rfl
  · intro z hz
    by_contra h
    simp only [hasMarkedImage, not_or] at h
    exact (hfn z h.2.1 h.1 h.2.2).2.2 hz
  · rw [evalAtRat] at qm
    exact_mod_cast qm
  · rw [evalAtRat, evalAtRat] at pm
    exact_mod_cast pm

set_option maxHeartbeats 3000000 in
/-- The homogeneous output pair never vanishes simultaneously. An unmarked
output forces an unmarked input, even on the charts at infinity. -/
theorem pullMarked {g : RatFunc ℚ} (hg : isMarkedBelyi g)
    {x y u v : ℂ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    let n := max g.num.natDegree g.denom.natDegree
    u = (if y = 0 then x^n * (g.num.coeff n : ℂ) else y^n * aeval (x/y) g.num) →
    v = (if y = 0 then x^n * (g.denom.coeff n : ℂ) else y^n * aeval (x/y) g.denom) →
    (u ≠ 0 ∨ v ≠ 0) ∧ (u ≠ 0 → v ≠ 0 → u ≠ v →
      x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ aeval (x/y) g.num ≠ 0 ∧
      aeval (x/y) g.denom ≠ 0 ∧ aeval (x/y) g.num ≠ aeval (x/y) g.denom) := by
  intro n hu hv
  by_cases hy : y = 0
  · rw [if_pos hy] at hu hv
    have hx := pow_ne_zero n (hxy.resolve_right (not_not.mpr hy))
    obtain ⟨hne, hm⟩ := topOfMap hg
    rw [hu, hv]
    refine ⟨hne.imp (mul_ne_zero hx) (mul_ne_zero hx), fun a b c => ?_⟩
    rcases hm with hp | hq | he
    · exact (a (by rw [hp,mul_zero])).elim
    · exact (b (by rw [hq,mul_zero])).elim
    · exact (c (by rw [he])).elim
  · rw [if_neg hy] at hu hv
    rw [hu, hv]
    have ne := aeval_ne_zero_of_isCoprime (RatFunc.isCoprime_num_denom g) (x/y)
    refine ⟨ne.imp (mul_ne_zero (pow_ne_zero n hy)) (mul_ne_zero (pow_ne_zero n hy)),
      fun a b c => ?_⟩
    have e : aeval (x/y) g.num ≠ aeval (x/y) g.denom := fun eq => c (by rw [eq])
    have hp := (mul_ne_zero_iff.mp a).2
    have hq := (mul_ne_zero_iff.mp b).2
    obtain ⟨h0,h1,_⟩ := markedRegular hg _ hp hq e
    exact ⟨fun hx => h0 (by rw [hx,zero_div]), hy, fun h => h1 (by rw [h, div_self hy]),
      hp,hq,e⟩

set_option maxHeartbeats 3000000 in
/-- Composition, including both the mark and the critical-value conditions. -/
theorem joinMaps {a b c : ℚ} (hc : c ≠ 0) (hc' : c ≠ 1)
    (h1 : ∃ f : RatFunc ℚ, isMarkedBelyi f ∧ f.denom.eval a ≠ 0 ∧
      f.num.eval a = b * f.denom.eval a)
    (h2 : ∃ g : RatFunc ℚ, isMarkedBelyi g ∧ g.denom.eval b ≠ 0 ∧
      g.num.eval b = c * g.denom.eval b) :
    ∃ f : RatFunc ℚ, isMarkedBelyi f ∧ f.denom.eval a ≠ 0 ∧
      f.num.eval a = c * f.denom.eval a := by
  obtain ⟨f,hf,fq,fp⟩ := h1
  obtain ⟨g,hg,gq,gp⟩ := h2
  let n := max g.num.natDegree g.denom.natDegree
  let d := max f.num.natDegree f.denom.natDegree
  have ha : f.num.natDegree ≤ d := le_max_left _ _
  have hb : f.denom.natDegree ≤ d := le_max_right _ _
  obtain ⟨P,dp,hp,lp⟩ := homogeneousSubst ha hb (show g.num.natDegree ≤ n from le_max_left _ _)
  obtain ⟨Q,dq,hq,lq⟩ := homogeneousSubst ha hb (show g.denom.natDegree ≤ n from le_max_right _ _)
  have liftAt (z : ℂ) := pullMarked hg
    (aeval_ne_zero_of_isCoprime (RatFunc.isCoprime_num_denom f) z) (hp z) (hq z)
  have H : aeval (a : ℂ) f.denom ≠ 0 := by rw [evalAtRat]; exact_mod_cast fq
  have E : aeval (a : ℂ) f.num / aeval (a : ℂ) f.denom = (b : ℂ) := by
    apply (div_eq_iff H).mpr
    rw [evalAtRat,evalAtRat]
    exact_mod_cast fp
  apply pairCertificate (P := P) (Q := Q) hc hc' (fun z => (liftAt z).1)
  · obtain ⟨hne, hm⟩ := topOfMap hf
    obtain ⟨hn, h⟩ := pullMarked hg hne lp lq
    apply markAtTop dp dq hn
    by_contra! h'
    obtain ⟨hp',hq',he',_⟩ := h h'.1 h'.2.1 h'.2.2
    exact he' ((hm.resolve_left hp').resolve_left hq')
  · intro z hu hv he
    obtain ⟨a0,a1,ae,b0,b1,be⟩ := (liftAt z).2 hu hv he
    obtain ⟨h0,h1,r,hr,dr⟩ := markedRegular hf z a0 a1 ae
    obtain ⟨_,_,s,hs,ds⟩ := markedRegular hg _ b0 b1 be
    refine ⟨h0, h1, s*r, mul_ne_zero hs hr, ?_⟩
    apply (ds.comp z dr).congr_of_eventuallyEq
    filter_upwards [(f.denom.hasDerivAt_aeval z).continuousAt.eventually_ne a1] with y hy
    simp only [hp y, hq y, if_neg hy, Function.comp_apply]
    exact mul_div_mul_left _ _ (pow_ne_zero n hy)
  · rw [hq, if_neg H, E, evalAtRat g.denom]
    exact mul_ne_zero (pow_ne_zero _ H) (by exact_mod_cast gq)
  · rw [hp, hq, if_neg H, if_neg H, E, evalAtRat g.num, evalAtRat g.denom, gp]
    push_cast
    ring

set_option maxHeartbeats 3000000 in
theorem scaledPair {P Q S : ℚ[X]} {a b k : ℚ} (hb : b ≠ 0) (hb' : b ≠ 1)
    (hfin : ∀ z : ℂ, aeval z P ≠ 0 ∨ aeval z Q ≠ 0)
    (hinf : P.degree ≠ Q.degree ∨ P.leadingCoeff = Q.leadingCoeff)
    (h0 : aeval (0 : ℂ) P = 0 ∨ aeval (0 : ℂ) Q = 0 ∨ aeval (0 : ℂ) P = aeval (0 : ℂ) Q)
    (h1 : aeval (1 : ℂ) P = 0 ∨ aeval (1 : ℂ) Q = 0 ∨ aeval (1 : ℂ) P = aeval (1 : ℂ) Q)
    (hk : k ≠ 0)
    (he : (P.derivative * Q - P * Q.derivative) * S = Polynomial.C k * P * Q)
    (hQ : Q.eval a ≠ 0) (hP : P.eval a = b * Q.eval a) :
    ∃ f : RatFunc ℚ, isMarkedBelyi f ∧ f.denom.eval a ≠ 0 ∧
      f.num.eval a = b * f.denom.eval a := by
  refine pairCertificate (P := P) (Q := Q) hb hb' hfin hinf ?_ ?_ ?_
  · intro z np nq ne
    have hw : aeval z (P.derivative * Q - P * Q.derivative) ≠ 0 := by
      apply_fun aeval z at he
      rw [map_mul, map_mul, map_mul, aeval_C, eq_ratCast] at he
      exact (mul_ne_zero_iff.mp (he.symm ▸
        mul_ne_zero (mul_ne_zero (show (k : ℂ) ≠ 0 by exact_mod_cast hk) np) nq)).1
    refine ⟨?_, ?_, _, div_ne_zero hw (pow_ne_zero _ nq), fractionDeriv P Q z nq⟩
    · intro e; subst z
      exact ne ((h0.resolve_left np).resolve_left nq)
    · intro e; subst z
      exact ne ((h1.resolve_left np).resolve_left nq)
  · rw [evalAtRat]; exact_mod_cast hQ
  · rw [evalAtRat,evalAtRat]; exact_mod_cast hP

theorem powerSlope (P : ℚ[X]) (n : ℕ) :
    (P^n).derivative * P = (n : ℚ[X]) * P^n * P.derivative := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_pow_succ, pow_succ, map_add, map_one, map_natCast, Nat.cast_succ]
    ring

set_option maxHeartbeats 3000000 in
theorem threePoleSlope (S A B D : ℚ[X]) (m p q r : ℕ) (k : ℚ)
    (h : (m : ℚ[X]) * S.derivative * A * B * D -
      S * (p * A.derivative * B * D + q * B.derivative * A * D + r * D.derivative * A * B)
         = C k) :
    ((S^m).derivative * (A^p*B^q*D^r) - S^m * (A^p*B^q*D^r).derivative) * (S*A*B*D)
      = C k * S^m * (A^p*B^q*D^r) := by
  rw [← h, derivative_mul, derivative_mul]
  linear_combination
    (A^p*B^q*D^r*A*B*D) * powerSlope S m -
    (S^m*B^q*D^r*S*B*D) * powerSlope A p -
    (S^m*A^p*D^r*S*A*D) * powerSlope B q -
    (S^m*A^p*B^q*S*A*B) * powerSlope D r

theorem cycle (a : ℚ) (ha : a ≠ 0) (ha' : a ≠ 1) :
    ∃ f : RatFunc ℚ, isMarkedBelyi f ∧ f.denom.eval a ≠ 0 ∧
      f.num.eval a = 1/(1-a) * f.denom.eval a := by
  have e := sub_ne_zero.mpr (Ne.symm ha')
  apply scaledPair (P := 1) (Q := 1-X) (S := 1-X) (k := 1)
  · exact div_ne_zero one_ne_zero e
  · rw [Ne, div_eq_one_iff_eq e]; exact fun h => ha (by linarith)
  · simp
  · left; rw [← neg_sub X 1,degree_neg, show ((X - 1 : ℚ[X])).degree = 1 by simpa using degree_X_sub_C (1 : ℚ),degree_one]; exact zero_ne_one
  · simp
  · simp
  · norm_num
  · simp
  · simpa using e
  · simp [inv_mul_cancel₀ e]

theorem cycleBack (a : ℚ) (ha : a ≠ 0) (ha' : a ≠ 1) :
    ∃ f : RatFunc ℚ, isMarkedBelyi f ∧ f.denom.eval a ≠ 0 ∧
      f.num.eval a = (a-1)/a * f.denom.eval a := by
  apply scaledPair (P := X-1) (Q := X) (S := (X-1)*X) (k := 1)
  · exact div_ne_zero (sub_ne_zero.mpr ha') ha
  · rw [Ne, div_eq_one_iff_eq ha]; intro h; linarith
  · intro z
    by_cases h : z = 0 <;> simp [h]
  · right; rw [leadingCoeff_X]; simpa using leadingCoeff_X_sub_C (1 : ℚ)
  · simp
  · simp
  · norm_num
  · simp
  · simpa using ha
  · simp [div_mul_cancel₀ _ ha]

theorem recip (a : ℚ) (ha : a ≠ 0) (ha' : a ≠ 1) :
    ∃ f : RatFunc ℚ, isMarkedBelyi f ∧ f.denom.eval a ≠ 0 ∧
      f.num.eval a = a⁻¹ * f.denom.eval a := by
  apply scaledPair (P := 1) (Q := X) (S := X) (k := -1)
  · exact inv_ne_zero ha
  · exact inv_ne_one.mpr ha'
  · simp
  · left; simp
  · simp
  · simp
  · norm_num
  · simp
  · simpa using ha
  · simp [inv_mul_cancel₀ ha]

theorem denominatorChoice {a : ℚ} (ha : a ≠ 0) : Odd a.den ∨ Odd (a⁻¹).den := by
  rw [Rat.den_inv, if_neg (Rat.num_ne_zero.mpr ha)]
  by_contra! h
  obtain ⟨h₁,h₂⟩ := h
  rw [Nat.odd_iff] at h₁ h₂
  have h3 : 2 ∣ a.num.natAbs.gcd a.den := Nat.dvd_gcd (by omega) (by omega)
  rw [a.reduced.gcd_eq_one] at h3
  norm_num at h3

theorem signedChoice (r : ℤ) (t : ℚ) :
    ∃ d : ℚ, d^2 = t^2 ∧ (r.natAbs : ℚ) * d = (r : ℚ) * t := by
  by_cases h : 0 ≤ r
  · have h' : (r.natAbs : ℚ) = (r : ℚ) := by rw [← Int.cast_natCast, Int.natAbs_of_nonneg h]
    exact ⟨t, rfl, by rw [h']⟩
  · have h' : (r.natAbs : ℚ) = -(r : ℚ) := by
      rw [← Int.cast_natCast, show (r.natAbs : ℤ) = -r from by omega, Int.cast_neg]
    exact ⟨-t, by ring, by rw [h']; ring⟩

set_option maxHeartbeats 3000000 in
theorem reflectionData {a : ℚ} (ha : a ≠ 0) (ha' : a ≠ 1) (ho : Odd a.den) :
    ∃ (d e : ℚ) (m n : ℕ), d^2 = a^2 ∧ e^2 = (a-1)^2 ∧ m ≠ 0 ∧ n ≠ 0 ∧
      Odd (m+n) ∧ (m:ℚ)*d + (n:ℚ)*e = 0 := by
  obtain ⟨d,hd,ed⟩ := signedChoice ((a.den:ℤ)-a.num) a
  obtain ⟨e,he,ee⟩ := signedChoice a.num (a-1)
  refine ⟨d,e,((a.den:ℤ)-a.num).natAbs,a.num.natAbs,hd,he,?_,?_,?_,?_⟩
  · rw [Int.natAbs_ne_zero]
    intro h
    have eq := sub_eq_zero.mp h
    apply ha'
    rw [← Rat.num_div_den a, ← eq, Int.cast_natCast]
    exact div_self (by exact_mod_cast Rat.den_ne_zero a)
  · exact Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr ha)
  · rw [Nat.odd_iff] at ho ⊢
    omega
  · rw [ed,ee,Int.cast_sub,Int.cast_natCast,← Rat.den_mul_eq_num]
    ring

set_option maxHeartbeats 3000000 in
theorem reflectionDistinct {a d e : ℚ} {m n : ℕ} (ha : a ≠ 0)
    (hd : d^2 = a^2)
    (hm : m ≠ 0) (hn : n ≠ 0) (ho : Odd (m+n)) (hz : (m:ℚ)*d + (n:ℚ)*e = 0) :
    d^2 ≠ e^2 := by
  have dn : d ≠ 0 := fun h => ha (by simpa [h] using hd.symm)
  intro eq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h | h
  · rw [← h, ← add_mul] at hz
    have hv : (m:ℚ) + n = 0 := (mul_eq_zero.mp hz).resolve_right dn
    exact (ne_of_gt (by positivity : 0 < (m:ℚ)+n)) hv
  · have h' : e = -d := by rw [h,neg_neg]
    rw [h',mul_neg,← sub_eq_add_neg,← sub_mul] at hz
    have hv := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right dn)
    have heq : m = n := by exact_mod_cast hv
    rw [Nat.odd_iff] at ho
    omega

set_option maxHeartbeats 3000000 in
theorem blockSlope (P Q : ℚ[X]) (m n : ℕ) :
    (P^m * Q^n).derivative * P * Q =
      (m * P.derivative * Q + n * Q.derivative * P) * P^m * Q^n := by
  rw [derivative_mul]
  linear_combination (Q^n*Q) * powerSlope P m + (P^m*P) * powerSlope Q n

set_option maxHeartbeats 3000000 in
theorem reflectedSlope {P Q R S : ℚ[X]} (m n : ℕ) (hp : P.derivative = 1)
    (hq : Q.derivative = 1) (hr : R.derivative = 1) (hs : S.derivative = 1) :
    ((P^m*Q^n).derivative * (R^m*S^n) - P^m*Q^n*(R^m*S^n).derivative) * (P*Q*R*S) =
      (m*(R-P)*Q*S + n*(S-Q)*P*R) * (P^m*Q^n) * (R^m*S^n) := by
  have u := blockSlope P Q m n
  have v := blockSlope R S m n
  rw [hp,hq] at u
  rw [hr,hs] at v
  linear_combination (R^m*S^n*R*S) * u - (P^m*Q^n*P*Q) * v

set_option maxHeartbeats 3000000 in
theorem separate (x d e : ℂ) (hd : d ≠ 0) (he : e ≠ 0) (hne : d^2 ≠ e^2) :
    (x-d ≠ 0 ∧ x-e ≠ 0) ∨ (x+d ≠ 0 ∧ x+e ≠ 0) := by
  by_cases h : x = d
  · subst x
    right
    constructor
    · simpa [← two_mul] using mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) hd
    · intro heq
      exact hne (by linear_combination (d-e)*heq)
  by_cases h' : x = e
  · subst x
    right
    constructor
    · intro heq
      exact hne (by linear_combination (d-e)*heq)
    · simpa [← two_mul] using mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) he
  exact .inl ⟨sub_ne_zero.mpr h, sub_ne_zero.mpr h'⟩

set_option maxHeartbeats 3000000 in
/-- A positive-exponent version of the reflection construction described by
Harry-Jing on the Left to Solve board for mo-395593, note 3102943. -/
theorem oddSource {a : ℚ} (ha : a ≠ 0) (ha' : a ≠ 1) (odd : Odd a.den) :
    ∃ f : RatFunc ℚ, isMarkedBelyi f ∧ f.denom.eval a ≠ 0 ∧
      f.num.eval a = -1 * f.denom.eval a := by
  obtain ⟨d,e,m,n,hd,he,hm,hn,ho,hz⟩ := reflectionData ha ha' odd
  have dn : d ≠ 0 := fun h => ha (by simpa [h] using hd.symm)
  have en : e ≠ 0 := fun h => (sub_ne_zero.mpr ha') (by simpa [h] using he.symm)
  have de := reflectionDistinct ha hd hm hn ho hz
  let U := X - C a
  let P := U - C d
  let Q := U - C e
  let R := U + C d
  let S := U + C e
  apply scaledPair (P := P^m*Q^n) (Q := R^m*S^n) (S := P*Q*R*S)
    (k := 2 * m * d * (d^2-e^2))
  · norm_num
  · norm_num
  · intro z
    simp only [map_mul,map_pow,P,Q,U,R,S,map_sub,map_add,aeval_X,aeval_C,eq_ratCast]
    rcases separate (z-a) d e (by exact_mod_cast dn) (by exact_mod_cast en)
        (by exact_mod_cast de) with h | h
    · exact Or.inl (mul_ne_zero (pow_ne_zero _ h.1) (pow_ne_zero _ h.2))
    · exact Or.inr (mul_ne_zero (pow_ne_zero _ h.1) (pow_ne_zero _ h.2))
  · right
    have monP : P.Monic := by
      rw [show P = X - C (a+d) by simp [P,U]; ring]
      exact monic_X_sub_C _
    have monQ : Q.Monic := by
      rw [show Q = X - C (a+e) by simp [Q,U]; ring]
      exact monic_X_sub_C _
    have monR : R.Monic := by
      rw [show R = X - C (a-d) by simp [R,U]; ring]
      exact monic_X_sub_C _
    have monS : S.Monic := by
      rw [show S = X - C (a-e) by simp [S,U]; ring]
      exact monic_X_sub_C _
    exact ((monP.pow m).mul (monQ.pow n)).leadingCoeff.trans
      ((monR.pow m).mul (monS.pow n)).leadingCoeff.symm
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd with rfl | h
    · right; left
      simp [R,U,hm]
    · left
      simp [P,U,h,hm]
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
    · right; left
      have v : aeval (1:ℂ) S = 0 := by simp [S,U,h]
      rw [map_mul,map_pow,map_pow,v,zero_pow hn,mul_zero]
    · left
      have v : aeval (1:ℂ) Q = 0 := by simp [Q,U,h]
      rw [map_mul,map_pow,map_pow,v,zero_pow hn,mul_zero]
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast hm)) dn)
      (sub_ne_zero.mpr de)
  · rw [reflectedSlope m n (show P.derivative = 1 by simp [P,U])
      (show Q.derivative = 1 by simp [Q,U]) (show R.derivative = 1 by simp [R,U])
      (show S.derivative = 1 by simp [S,U])]
    have lin := congrArg (C : ℚ →+* ℚ[X]) hz
    simp only [map_add,map_mul,map_natCast,map_zero] at lin
    have h : (m:ℚ[X])*(R-P)*Q*S + (n:ℚ[X])*(S-Q)*P*R = C (2 * (m:ℚ) * d * (d^2-e^2)) := by
      simp only [R,P,Q,S,map_mul,map_sub,map_pow,map_natCast,C_ofNat]
      linear_combination 2*(U^2 - (C d)^2) * lin
    rw [h]
  · simp [S,R,U,dn,en]
  · simp only [eval_mul,eval_pow,eval_add,eval_sub,eval_C,eval_X,P,Q,R,S,U,sub_self,
      zero_add,zero_sub]
    rw [show -d = (-1)*d by ring, show -e = (-1)*e by ring, mul_pow,mul_pow,
      mul_mul_mul_comm, ← pow_add, ho.neg_one_pow]

theorem toMinusOne {a : ℚ} (ha : a ≠ 0) (ha' : a ≠ 1) :
    ∃ f : RatFunc ℚ, isMarkedBelyi f ∧ f.denom.eval a ≠ 0 ∧
      f.num.eval a = -1 * f.denom.eval a := by
  rcases denominatorChoice ha with h | h
  · exact oddSource ha ha' h
  · exact joinMaps (by norm_num) (by norm_num) (recip a ha ha')
      (oddSource (inv_ne_zero ha) (inv_ne_one.mpr ha') h)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 3000 in
/-- This degree-seven map is G evaluated at 2X−1. -/
theorem halfToNegativeThreeQuarters :
    ∃ f : RatFunc ℚ, isMarkedBelyi f ∧ f.denom.eval (1/2) ≠ 0 ∧
      f.num.eval (1/2) = (-3/4) * f.denom.eval (1/2) := by
  let P : ℚ[X] := 4*X^2-4*X-5
  let A : ℚ[X] := 2*X
  let B : ℚ[X] := 2*X+1
  let D : ℚ[X] := 2*X-2
  let E : ℚ[X] := 2*X-4
  apply scaledPair (P := P^2 * A^3) (Q := B^4 * D^2 * E) (S := P*A*B*D*E) (k := -240)
  · norm_num
  · norm_num
  · intro z
    by_cases h : aeval z B = 0
    · left
      have hz : z = (-1:ℂ)/2 := by
        norm_num [B,_root_.map_ofNat] at h
        apply (eq_div_iff (by norm_num : (2:ℂ) ≠ 0)).mpr
        linear_combination h
      norm_num [hz,P,A,_root_.map_ofNat]
    by_cases i : aeval z D = 0
    · left
      have hz : z = 1 := by
        norm_num [D,_root_.map_ofNat] at i
        linear_combination i/2
      norm_num [hz,P,A,_root_.map_ofNat]
    by_cases j : aeval z E = 0
    · left
      have hz : z = 2 := by
        norm_num [E,_root_.map_ofNat] at j
        linear_combination j/2
      norm_num [hz,P,A,_root_.map_ofNat]
    right
    rw [map_mul,map_mul,map_pow,map_pow]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h) (pow_ne_zero _ i)) j
  · right
    have lcP : P.leadingCoeff = 4 := by
      rw [leadingCoeff, show P.natDegree = 2 by unfold P; compute_degree!]
      unfold P; compute_degree!
    have lcA : A.leadingCoeff = 2 := by
      rw [leadingCoeff, show A.natDegree = 1 by unfold A; compute_degree!]
      unfold A; compute_degree!
    have lcB : B.leadingCoeff = 2 := by
      rw [leadingCoeff, show B.natDegree = 1 by unfold B; compute_degree!]
      unfold B; compute_degree!
    have lcD : D.leadingCoeff = 2 := by
      rw [leadingCoeff, show D.natDegree = 1 by unfold D; compute_degree!]
      unfold D; compute_degree!
    have lcE : E.leadingCoeff = 2 := by
      rw [leadingCoeff, show E.natDegree = 1 by unfold E; compute_degree!]
      unfold E; compute_degree!
    rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_pow,
      leadingCoeff_pow, leadingCoeff_pow, leadingCoeff_pow, lcP,lcA,lcB,lcD,lcE]
    norm_num
  · left; norm_num [A]
  · right; left; norm_num [D,_root_.map_ofNat]
  · norm_num
  · norm_num [P,A,B,D,E,derivative_mul,derivative_pow,C_ofNat]
    ring
  · norm_num [B,D,E]
  · norm_num [P,A,B,D,E]

theorem allToSevenThirds {a : ℚ} (ha : a ≠ 0) (ha' : a ≠ 1) :
    ∃ f : RatFunc ℚ, isMarkedBelyi f ∧ f.denom.eval a ≠ 0 ∧
      f.num.eval a = 7/3 * f.denom.eval a := by
  have b := cycle (-1) (by norm_num) (by norm_num)
  have c := cycleBack (-3/4) (by norm_num) (by norm_num)
  rw [show (1:ℚ)/(1 - -1) = 1/2 by norm_num] at b
  rw [show ((-3/4:ℚ)-1)/(-3/4) = 7/3 by norm_num] at c
  have h := joinMaps (by norm_num) (by norm_num) (toMinusOne ha ha') b
  have j := joinMaps (by norm_num) (by norm_num) h halfToNegativeThreeQuarters
  exact joinMaps (by norm_num) (by norm_num) j c

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 3000 in
/-- Degree 15. The cubic here is C(3X+3) in the notation of the note. -/
theorem liftCubic :
    ∃ f : RatFunc ℚ, isMarkedBelyi f ∧ f.denom.eval (-1) ≠ 0 ∧
      f.num.eval (-1) = (-2/3) * f.denom.eval (-1) := by
  let S : ℚ[X] := 27*X^3 + 108*X^2 + 81*X - 48
  let A : ℚ[X] := 3*X + 7
  let B : ℚ[X] := 3*X
  let D : ℚ[X] := 3*X - 3
  apply scaledPair (P := S^5) (Q := A^9 * B^5 * D^1) (S := S*A*B*D) (k := -15120)
  · norm_num
  · norm_num
  · intro z
    by_cases h : aeval z A = 0
    · left
      have hz : z = (-7 : ℂ)/3 := by
        norm_num [A,_root_.map_ofNat] at h
        apply (eq_div_iff (by norm_num : (3:ℂ) ≠ 0)).mpr
        linear_combination h
      norm_num [hz,S,_root_.map_ofNat]
    by_cases i : aeval z B = 0
    · left
      have hz : z = 0 := by norm_num [B,_root_.map_ofNat] at i; exact i
      norm_num [hz,S,_root_.map_ofNat]
    by_cases j : aeval z D = 0
    · left
      have hz : z = 1 := by
        norm_num [D,_root_.map_ofNat] at j
        linear_combination j/3
      norm_num [hz,S,_root_.map_ofNat]
    right
    rw [map_mul,map_mul,map_pow,map_pow,map_pow]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h) (pow_ne_zero _ i)) (pow_ne_zero _ j)
  · right
    have lcS : S.leadingCoeff = 27 := by
      rw [leadingCoeff, show S.natDegree = 3 by unfold S; compute_degree!]
      unfold S; compute_degree!
    have lcA : A.leadingCoeff = 3 := by
      rw [leadingCoeff, show A.natDegree = 1 by unfold A; compute_degree!]
      unfold A; compute_degree!
    have lcB : B.leadingCoeff = 3 := by
      rw [leadingCoeff, show B.natDegree = 1 by unfold B; compute_degree!]
      unfold B; compute_degree!
    have lcD : D.leadingCoeff = 3 := by
      rw [leadingCoeff, show D.natDegree = 1 by unfold D; compute_degree!]
      unfold D; compute_degree!
    rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_pow, leadingCoeff_pow,
      leadingCoeff_pow, leadingCoeff_pow, lcS, lcA, lcB, lcD]
    norm_num
  · right; left; norm_num [B]
  · right; left; norm_num [D,_root_.map_ofNat]
  · norm_num
  · apply threePoleSlope
    norm_num [S,A,B,D,derivative_mul,derivative_pow,C_ofNat]
    ring
  · norm_num [A,B,D]
  · norm_num [A,B,D,S]

theorem shortFiveHalves :
    ∃ f : RatFunc ℚ, isMarkedBelyi f ∧ f.denom.eval (-1) ≠ 0 ∧
      f.num.eval (-1) = (5/2) * f.denom.eval (-1) := by
  have c := cycleBack (-2/3) (by norm_num) (by norm_num)
  rw [show ((-2/3:ℚ)-1)/(-2/3) = 5/2 by norm_num] at c
  exact joinMaps (by norm_num) (by norm_num) liftCubic c

theorem complement (a : ℚ) (ha : a ≠ 0) (ha' : a ≠ 1) :
    ∃ f : RatFunc ℚ, isMarkedBelyi f ∧ f.denom.eval a ≠ 0 ∧
      f.num.eval a = (1-a) * f.denom.eval a := by
  have h := sub_ne_zero.mpr ha'.symm
  have k : 1-a ≠ 1 := fun e => ha (by linarith)
  have e := joinMaps h k (cycle a ha ha') (by
    have x := recip (1/(1-a)) (div_ne_zero one_ne_zero h)
      (by rw [Ne,div_eq_one_iff_eq h]; exact Ne.symm k)
    simpa using x)
  exact e

theorem ratioSlope (P Q : ℚ[X]) (m n : ℕ) :
    ((P^m).derivative * Q^n - P^m * (Q^n).derivative) * (P*Q) =
      (m * P.derivative * Q - n * Q.derivative * P) * P^m * Q^n := by
  linear_combination (Q^n*Q) * powerSlope P m - (P^m*P) * powerSlope Q n

set_option maxHeartbeats 3000000 in
theorem threeSlope (P Q R : ℚ[X]) (m n : ℕ) :
    ((P^m*Q).derivative * R^n - P^m*Q*(R^n).derivative) * (P*Q*R) =
      ((m * P.derivative * Q + Q.derivative * P)*R - n * R.derivative * P*Q) *
      (P^m*Q) * R^n := by
  rw [derivative_mul]
  linear_combination (Q^2*R^n*R) * powerSlope P m - (P^m*P*Q^2) * powerSlope R n

set_option maxHeartbeats 3000000 in
theorem doubleRatio (a : ℚ) (ha : a ≠ 0) (ha' : a^2 ≠ 1) :
    ∃ f : RatFunc ℚ, isMarkedBelyi f ∧ f.denom.eval a ≠ 0 ∧
      f.num.eval a = ((a-1)/(a+1))^2 * f.denom.eval a := by
  have p : a-1 ≠ 0 := fun h => ha' (by rw [sub_eq_zero.mp h]; norm_num)
  have q : a+1 ≠ 0 := fun h => ha' (by rw [show a = -1 by linarith]; norm_num)
  apply scaledPair (P := (X-1)^2) (Q := (X+1)^2) (S := (X-1)*(X+1)) (k := 4)
  · exact pow_ne_zero _ (div_ne_zero p q)
  · rw [div_pow, Ne, div_eq_one_iff_eq (pow_ne_zero 2 q)]
    intro h
    exact ha (by linarith)
  · intro z
    by_cases h : z = 1
    · right; norm_num [h]
    · left; simpa using pow_ne_zero 2 (sub_ne_zero.mpr h)
  · right
    rw [leadingCoeff_pow,leadingCoeff_pow,
        show (X-1:ℚ[X]).leadingCoeff = 1 by simpa using leadingCoeff_X_sub_C (1:ℚ),
        show (X+1:ℚ[X]).leadingCoeff = 1 by simpa using leadingCoeff_X_add_C (1:ℚ)]
  · norm_num
  · norm_num
  · norm_num
  · rw [ratioSlope]
    congr 2
    norm_num [C_ofNat]
    ring
  · simpa using pow_ne_zero 2 q
  · rw [eval_pow,eval_pow,eval_sub,eval_add,eval_one,eval_X,div_pow,div_mul_cancel₀ _ (pow_ne_zero 2 q)]

theorem allToHalf {a : ℚ} (ha : a ≠ 0) (ha' : a ≠ 1) :
    ∃ f : RatFunc ℚ, isMarkedBelyi f ∧ f.denom.eval a ≠ 0 ∧
      f.num.eval a = (1/2) * f.denom.eval a := by
  have c := cycle (-1) (by norm_num) (by norm_num)
  rw [show (1:ℚ)/(1 - -1) = 1/2 by norm_num] at c
  exact joinMaps (by norm_num) (by norm_num) (toMinusOne ha ha') c

theorem purePower {a : ℚ} {n : ℕ} (hn : 0 < n) (ha : a ≠ 0) (hb : a^n ≠ 1) :
    ∃ f : RatFunc ℚ, isMarkedBelyi f ∧ f.denom.eval a ≠ 0 ∧
      f.num.eval a = a^n * f.denom.eval a := by
  apply scaledPair (P := X^n) (Q := 1) (S := X) (k := n)
  · exact pow_ne_zero _ ha
  · exact hb
  · simp
  · right; simp
  · left; simp [hn.ne']
  · simp
  · exact_mod_cast hn.ne'
  · simp only [map_natCast, derivative_one, mul_zero, sub_zero, mul_one]
    simpa using powerSlope X n
  · simp
  · simp

theorem largeDenom {x : ℚ} (h : 0 < x) (h' : x < 1) : 1 < x.den := by
  have hn := Rat.num_pos.mpr h
  by_contra! e
  have h1 : x.den = 1 := by have := x.den_pos; omega
  rw [← (Rat.den_eq_one_iff x).mp h1] at h'
  have k : x.num < 1 := by exact_mod_cast h'
  omega

theorem complementDenom (x : ℚ) : (1-x).den = x.den := by
  simp

theorem smallerRoot {x z : ℚ} {n : ℕ} (hn : 2 ≤ n) (h : 0 < x) (h' : x < 1)
    (he : z^n = x) : ∃ t : ℚ, 0 < t ∧ t < 1 ∧ t^n = x ∧ t.den < x.den := by
  have H : |z|^n = x := by rw [← abs_pow, he, abs_of_pos h]
  have hp : 0 < |z| := abs_pos.mpr (fun e => h.ne' (by rw [← H,e,abs_zero,zero_pow (by omega : n ≠ 0)]))
  have hl : |z| < 1 := lt_of_pow_lt_pow_left₀ n zero_le_one (by rw [H, one_pow]; exact h')
  refine ⟨|z|,hp,hl,H,?_⟩
  rw [← H,Rat.den_pow]
  exact lt_self_pow₀ (largeDenom hp hl) (show 1 < n by omega)

theorem fromRoot {a x z : ℚ} {n : ℕ} (h : 0 < x) (h' : x < 1) (hn : 2 ≤ n)
    (he : z^n = x)
    (ih : ∀ t : ℚ, 0 < t → t < 1 → t.den < x.den →
      ∃ f : RatFunc ℚ, isMarkedBelyi f ∧ f.denom.eval a ≠ 0 ∧
        f.num.eval a = t * f.denom.eval a) :
    ∃ f : RatFunc ℚ, isMarkedBelyi f ∧ f.denom.eval a ≠ 0 ∧
      f.num.eval a = x * f.denom.eval a := by
  obtain ⟨t,ht,ht',eq,lt⟩ := smallerRoot hn h h' he
  have step := purePower (n := n) (by omega) ht.ne' (by rw [eq]; exact h'.ne)
  rw [eq] at step
  exact joinMaps h.ne' h'.ne (ih t ht ht' lt) step

set_option maxHeartbeats 3000000 in
/-- The consecutive-exponent construction in perturbedmuffin's note 3109120.
Choosing a linear denominator normalized at 1 gives L(x²) = x. -/
theorem consecutive (n : ℕ) (hn : 0 < n) :
    let x := (n:ℚ)/(n+1)
    ∃ f : RatFunc ℚ, isMarkedBelyi f ∧ f.denom.eval (x^2) ≠ 0 ∧
      f.num.eval (x^2) = x * f.denom.eval (x^2) := by
  intro x
  let u := ((n:ℚ)+1)/(2*n+1)
  let v := (n:ℚ)/(2*n+1)
  let L : ℚ[X] := C u * X + C v
  let k := 2*n+1
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have hk : k ≠ 0 := by unfold k; omega
  have hx : 0 < x := by unfold x; positivity
  have hx' : x < 1 := (div_lt_one (by positivity : (0:ℚ) < n+1)).mpr (by linarith)
  have es : u+v = 1 := by unfold u v; field_simp; ring
  have el : L.eval (x^2) = x := by
    simp only [L,eval_add,eval_mul,eval_C,eval_X]
    unfold u v x
    field_simp
    ring
  have ez : aeval (0:ℂ) L ≠ 0 := by simpa [L] using hv.ne'
  have eo : aeval (1:ℂ) L = 1 := by
    simp only [L,map_add,map_mul,aeval_X,aeval_C,eq_ratCast,mul_one]
    exact_mod_cast es
  have sl : ((n+1:ℕ):ℚ[X])*X.derivative*L - (k:ℚ[X])*L.derivative*X =
      C (((n:ℚ)+1)*v) * (1-X) := by
    have he : (k:ℚ) * u = (n:ℚ)+1 := by
      unfold k u
      push_cast
      field_simp
    have t := congrArg (C : ℚ →+* ℚ[X]) he
    have s := congrArg (C : ℚ →+* ℚ[X]) es
    simp only [map_mul,map_add,map_natCast,map_one] at t s
    simp only [L,derivative_mul,derivative_C,derivative_X,
      map_mul,map_add,map_natCast,map_one,Nat.cast_succ]
    linear_combination -X * t + (((n:ℚ[X])+1)*X) * s
  apply pairCertificate (P := X^(n+1)) (Q := L^k) hx.ne' hx'.ne
  · intro z
    by_cases hz : z = 0
    · right; subst z; rw [map_pow]; exact pow_ne_zero _ ez
    · left; rw [map_pow,aeval_X]; exact pow_ne_zero _ hz
  · left
    intro h
    have e := natDegree_eq_of_degree_eq h
    have hl : L.natDegree = 1 := by
      unfold L
      compute_degree!
      exact hu.ne'
    rw [natDegree_X_pow,natDegree_pow,hl,mul_one] at e
    unfold k at e
    omega
  · intro z hp hq heq
    have h0 : z ≠ 0 := by
      intro e
      simp [e] at hp
    have h1 : z ≠ 1 := by
      intro e
      simp [e,eo] at heq
    refine ⟨h0,h1,_,div_ne_zero ?_ (pow_ne_zero _ hq),fractionDeriv _ _ _ hq⟩
    have e := ratioSlope X L (n+1) k
    rw [sl] at e
    have ep := congrArg (aeval z : ℚ[X] →ₐ[ℚ] ℂ) e
    rw [map_mul, map_mul, map_mul, map_mul] at ep
    have hv' : ((n:ℚ)+1)*v ≠ 0 := by positivity
    have ev : aeval z (C (((n:ℚ)+1)*v) * (1-X)) ≠ 0 := by
      rw [map_mul, aeval_C, eq_ratCast, map_sub, map_one, aeval_X]
      exact mul_ne_zero (by exact_mod_cast hv') (sub_ne_zero.mpr h1.symm)
    exact (mul_ne_zero_iff.mp (ep.symm ▸ mul_ne_zero (mul_ne_zero ev hp) hq)).1
  · rw [evalAtRat, eval_pow, el]
    exact_mod_cast pow_ne_zero k hx.ne'
  · rw [evalAtRat,evalAtRat,eval_pow,eval_X,eval_pow,el]
    have e : (x^2)^(n+1) = x*x^k := by
      rw [← pow_mul, show 2*(n+1) = k+1 by unfold k; omega, pow_succ']
    exact_mod_cast e

set_option maxHeartbeats 3000000 in
/-- The signed odd integers supplied by the board construction in #3102988. -/
theorem signedOdd (n : ℕ) (hn : 0 < n) :
    ∃ f : RatFunc ℚ, isMarkedBelyi f ∧ f.denom.eval (1/2) ≠ 0 ∧
      f.num.eval (1/2) = ((-1:ℚ)^n*(2*n+1)) * f.denom.eval (1/2) := by
  let T := (n:ℚ)+1
  have hp : (0:ℚ) < n := by exact_mod_cast hn
  have hT : T ≠ 1 := by unfold T; linarith
  apply scaledPair (P := X^n*(X-C T)) (Q := (X-1)^(n+1))
    (S := X*(X-C T)*(X-1)) (k := n*T)
  · exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)
  · rcases Nat.even_or_odd n with e|e
    · rw [e.neg_one_pow]; linarith
    · rw [e.neg_one_pow]; linarith
  · intro z
    by_cases h : z = 1
    · left
      have e : (T:ℂ) ≠ 1 := by exact_mod_cast hT
      simpa [h] using sub_ne_zero.mpr e.symm
    · right; simpa using pow_ne_zero (n+1) (sub_ne_zero.mpr h)
  · right
    rw [leadingCoeff_mul,leadingCoeff_pow,leadingCoeff_pow,leadingCoeff_X,
      leadingCoeff_X_sub_C, show (X-1:ℚ[X]).leadingCoeff = 1 by simpa using leadingCoeff_X_sub_C (1:ℚ)]
    simp
  · left; simp [hn.ne']
  · right; left; simp
  · unfold T; positivity
  · rw [threeSlope]
    congr 2
    simp [T]
    ring
  · simp only [eval_pow,eval_sub,eval_X,eval_one]
    exact pow_ne_zero _ (by norm_num)
  · simp only [eval_mul,eval_pow,eval_X,eval_sub,eval_C,eval_one,T]
    rw [show (1/2:ℚ)-1 = (-1)*(1/2) by norm_num, pow_succ, mul_pow]
    have e : ((-1:ℚ)^n)^2 = 1 := by rw [← pow_mul, mul_comm n, pow_mul]; norm_num
    linear_combination ((1/2:ℚ)^n * ((2*(n:ℚ)+1)/2)) * e

set_option maxHeartbeats 3000000 in
theorem oddToSquare (n : ℕ) (hn : 0 < n) :
    let y := (-1:ℚ)^n*(2*n+1)
    let x := (n:ℚ)/(n+1)
    ∃ f : RatFunc ℚ, isMarkedBelyi f ∧ f.denom.eval y ≠ 0 ∧
      f.num.eval y = x^2 * f.denom.eval y := by
  intro y x
  have hp : (0:ℚ) < n := by exact_mod_cast hn
  have hx : 0 < x := by unfold x; positivity
  have hx' : x < 1 := (div_lt_one (by positivity : (0:ℚ) < n+1)).mpr (by linarith)
  have hs : x^2 ≠ 1 := (pow_lt_one₀ hx.le hx' (by decide : (2:ℕ) ≠ 0)).ne
  have hy : y ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)
  have hy' : y^2 ≠ 1 := by
    unfold y
    have e : ((-1:ℚ)^n)^2 = 1 := by rw [← pow_mul, mul_comm n, pow_mul]; norm_num
    rw [mul_pow, e, one_mul]
    intro eq; nlinarith [sq_nonneg (n:ℚ)]
  have step := doubleRatio y hy hy'
  rcases Nat.even_or_odd n with h|h
  · have e : (y-1)/(y+1) = x := by
      unfold y x
      rw [h.neg_one_pow]
      field_simp
      ring
    rw [e] at step
    exact step
  · have e : (y-1)/(y+1) = x⁻¹ := by
      unfold y x
      rw [h.neg_one_pow]
      have hn' : -(2*(n:ℚ)+1)+1 ≠ 0 := by linarith
      rw [neg_one_mul, inv_div]
      field_simp
      ring
    rw [e, inv_pow] at step
    have u := recip (x^2)⁻¹ (inv_ne_zero (pow_ne_zero _ hx.ne')) (inv_ne_one.mpr hs)
    rw [inv_inv] at u
    exact joinMaps (pow_ne_zero _ hx.ne') hs step u

set_option maxHeartbeats 3000000 in
/-- The three-step method in #3109120 is applied after the reflection. -/
theorem allToUnit (n : ℕ) (hn : 0 < n) {a : ℚ} (ha : a ≠ 0) (ha' : a ≠ 1) :
    ∃ f : RatFunc ℚ, isMarkedBelyi f ∧ f.denom.eval a ≠ 0 ∧
      f.num.eval a = (1/((n:ℚ)+1)) * f.denom.eval a := by
  let y := (-1:ℚ)^n*(2*n+1)
  let x := (n:ℚ)/(n+1)
  have hp : (0:ℚ) < n := by exact_mod_cast hn
  have hx : 0 < x := by unfold x; positivity
  have hx' : x < 1 := (div_lt_one (by positivity : (0:ℚ) < n+1)).mpr (by linarith)
  have hy : y ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)
  have hy' : y ≠ 1 := by
    unfold y
    rcases Nat.even_or_odd n with e|e
    · rw [e.neg_one_pow]; linarith
    · rw [e.neg_one_pow]; linarith
  have s1 := joinMaps hy hy' (allToHalf ha ha') (signedOdd n hn)
  have s2 := joinMaps (pow_ne_zero 2 hx.ne') (pow_lt_one₀ hx.le hx' (by decide : (2:ℕ) ≠ 0)).ne
    s1 (oddToSquare n hn)
  have s3 := joinMaps hx.ne' hx'.ne s2 (consecutive n hn)
  have s4 := joinMaps (sub_ne_zero.mpr hx'.ne.symm) (show 1-x ≠ 1 by linarith)
    s3 (complement x hx.ne' hx'.ne)
  rw [show 1-x = 1/((n:ℚ)+1) by unfold x; field_simp; ring] at s4
  exact s4

theorem unitNumerator {x a : ℚ} (ha : a ≠ 0) (ha' : a ≠ 1) (hx : 0 < x) (hx' : x < 1)
    (h : x.num = 1) :
    ∃ f : RatFunc ℚ, isMarkedBelyi f ∧ f.denom.eval a ≠ 0 ∧
      f.num.eval a = x * f.denom.eval a := by
  have d := largeDenom hx hx'
  have eq : 1 / (((x.den-1:ℕ):ℚ)+1) = x := by
    have e : (((x.den-1:ℕ):ℚ)+1) = x.den := by
      rw [Nat.cast_sub (by omega),Nat.cast_one]; ring
    rw [e]
    simpa [h] using x.num_div_den
  have u := allToUnit (x.den-1) (by omega) ha ha'
  rw [eq] at u
  exact u

theorem reachTwoFifths {a : ℚ} (ha : a ≠ 0) (ha' : a ≠ 1) :
    ∃ f : RatFunc ℚ, isMarkedBelyi f ∧ f.denom.eval a ≠ 0 ∧
      f.num.eval a = 2/5 * f.denom.eval a := by
  have h := joinMaps (by norm_num) (by norm_num) (toMinusOne ha ha') shortFiveHalves
  have s := recip (5/2) (by norm_num) (by norm_num)
  rw [show ((5/2:ℚ))⁻¹ = 2/5 by norm_num] at s
  exact joinMaps (by norm_num) (by norm_num) h s

theorem reachThreeSevenths {a : ℚ} (ha : a ≠ 0) (ha' : a ≠ 1) :
    ∃ f : RatFunc ℚ, isMarkedBelyi f ∧ f.denom.eval a ≠ 0 ∧
      f.num.eval a = 3/7 * f.denom.eval a := by
  have s := recip (7/3) (by norm_num) (by norm_num)
  rw [show ((7/3:ℚ))⁻¹ = 3/7 by norm_num] at s
  exact joinMaps (by norm_num) (by norm_num) (allToSevenThirds ha ha') s

theorem smallSide {x : ℚ} (hx : 0 < x) (h : x < 1/3) (hu : x.num ≠ 1) :
    7 ≤ x.den := by
  have hp := Rat.num_pos.mpr hx
  have e : 3*x.num < (x.den:ℤ) := by
    have k := (div_lt_iff₀ (show (0:ℚ) < x.den by exact_mod_cast x.den_pos)).mp
      (show (x.num:ℚ) / x.den < 1/3 by rw [x.num_div_den]; exact h)
    exact_mod_cast (show 3*(x.num:ℚ) < x.den by linarith)
  omega

theorem largeSide {x : ℚ} (hx : 1/3 < x) (h : x < 1/2)
    (h5 : x ≠ 2/5) (h7 : x ≠ 3/7) : 8 ≤ x.den := by
  have hp : (0:ℚ) < x.den := by exact_mod_cast x.den_pos
  have e : 2*x.num < (x.den:ℤ) := by
    have k := (div_lt_iff₀ hp).mp (show (x.num:ℚ) / x.den < 1/2 by rw [x.num_div_den]; exact h)
    exact_mod_cast (show 2*(x.num:ℚ) < x.den by linarith)
  have d : (x.den:ℤ) < 3*x.num := by
    have k := (lt_div_iff₀ hp).mp (show (1:ℚ)/3 < x.num / (x.den:ℚ) by
      rw [x.num_div_den]; exact hx)
    exact_mod_cast (show (x.den:ℚ) < 3*x.num by linarith)
  have p := x.den_pos
  by_contra! u
  have cases' : x.num = 2 ∧ x.den = 5 ∨ x.num = 3 ∧ x.den = 7 := by omega
  rcases cases' with ⟨a,b⟩ | ⟨a,b⟩
  · apply h5; rw [← x.num_div_den,a,b]; norm_num
  · apply h7; rw [← x.num_div_den,a,b]; norm_num

theorem unreflect {a x : ℚ} (h : 0 < x) (h' : x < 1)
    (s : ∃ f : RatFunc ℚ, isMarkedBelyi f ∧ f.denom.eval a ≠ 0 ∧
      f.num.eval a = (1-x) * f.denom.eval a) :
    ∃ f : RatFunc ℚ, isMarkedBelyi f ∧ f.denom.eval a ≠ 0 ∧
      f.num.eval a = x * f.denom.eval a := by
  have e := complement (1-x) (by linarith) (by linarith)
  rw [sub_sub_cancel] at e
  exact joinMaps h.ne' h'.ne s e

set_option maxHeartbeats 3000000 in
theorem lowerHalf (h₁ : H1) (h₂ : H2) {a x : ℚ}
    (ha : a ≠ 0) (ha' : a ≠ 1) (h : 0 < x) (h' : x ≤ 1/2)
    (ih : ∀ t : ℚ, 0 < t → t < 1 → t.den < x.den →
      ∃ f : RatFunc ℚ, isMarkedBelyi f ∧ f.denom.eval a ≠ 0 ∧
        f.num.eval a = t * f.denom.eval a) :
    ∃ f : RatFunc ℚ, isMarkedBelyi f ∧ f.denom.eval a ≠ 0 ∧
      f.num.eval a = x * f.denom.eval a := by
  have hx : x < 1 := by linarith
  rcases h'.eq_or_lt with e | hl
  · subst x; exact allToHalf ha ha'
  by_cases hu : x.num = 1
  · exact unitNumerator ha ha' h hx hu
  by_cases h5 : x = 2/5
  · subst x; exact reachTwoFifths ha ha'
  by_cases h7 : x = 3/7
  · subst x; exact reachThreeSevenths ha ha'
  by_cases hk : ∀ z : ℚ, ∀ n : ℕ, 2 ≤ n → z^n ≠ x ∧ z^n ≠ 1-x
  · rcases lt_trichotomy x (1/3) with u | u | u
    · obtain ⟨y,hy,hy',hd,hyx⟩ := h₁ x h u (smallSide h u hu) hu hk
      exact joinMaps h.ne' hx.ne (ih y hy hy' hd) hyx
    · subst x
      have ht := allToUnit 2 (by decide) ha ha'
      norm_num at ht
      exact ht
    · obtain ⟨y,hy,hy',hd,hyx⟩ := h₂ x u hl (largeSide u hl h5 h7) hk
      exact joinMaps h.ne' hx.ne (ih y hy hy' hd) hyx
  · push Not at hk
    obtain ⟨z,n,hn,eq⟩ := hk
    by_cases he : z^n = x
    · exact fromRoot h hx hn he ih
    · apply unreflect h hx
      apply fromRoot (by linarith) (by linarith) hn (eq he)
      rw [complementDenom]
      exact ih

set_option maxHeartbeats 3000000 in
theorem inInterval (h₁ : H1) (h₂ : H2) {a : ℚ} (ha : a ≠ 0) (ha' : a ≠ 1)
    (x : ℚ) (h : 0 < x) (h' : x < 1) :
    ∃ f : RatFunc ℚ, isMarkedBelyi f ∧ f.denom.eval a ≠ 0 ∧
      f.num.eval a = x * f.denom.eval a := by
  induction x using WellFounded.induction (measure Rat.den).wf with
  | h x ih =>
    have rec' (t : ℚ) (ht : 0 < t) (ht' : t < 1) (hd : t.den < x.den) :=
      ih t hd ht ht'
    rcases le_total x (1/2) with e | e
    · exact lowerHalf h₁ h₂ ha ha' h e rec'
    · apply unreflect h h'
      apply lowerHalf h₁ h₂ ha ha' (by linarith) (by linarith)
      rw [complementDenom]
      exact rec'

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_395593.main := by
  intro h₁ h₂ a b ha ha' hb hb'
  have good := inInterval h₁ h₂ ha ha'
  rcases lt_or_gt_of_ne hb with neg | pos
  · have e : 1 < 1-b := by linarith
    have s : 0 < 1/(1-b) := by exact div_pos one_pos (by linarith)
    have t : 1/(1-b) < 1 := (div_lt_one (by linarith)).mpr e
    have k := cycleBack (1/(1-b)) s.ne' t.ne
    have eq : (1/(1-b)-1)/(1/(1-b)) = b := by field_simp; ring
    rw [eq] at k
    exact joinMaps hb hb' (good _ s t) k
  · rcases lt_or_gt_of_ne hb' with hl | hg
    · exact good _ pos hl
    · have k := recip b⁻¹ (inv_ne_zero hb) (inv_ne_one.mpr hb')
      rw [inv_inv] at k
      exact joinMaps hb hb' (good _ (inv_pos.mpr pos) (inv_lt_one_of_one_lt₀ hg)) k

end OMA.R_mo_395593_R1
