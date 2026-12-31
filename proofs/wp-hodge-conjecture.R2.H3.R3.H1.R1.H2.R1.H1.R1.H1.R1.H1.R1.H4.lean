import OMAReductions.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge
/-!
# Extension of simultaneous local potentials to a neighbourhood

Retract to the carrier on a neighbourhood small enough that each
closed chart is mapped into its prescribed open chart. A common
boundary from the two smaller charts has a homotopy prism living
inside the *open overlap*. Its transfer therefore agrees with that
of its retraction and vanishes by the given potential. A linear
splitting produces the new potential.

The retraction and prism are adapted from @William7743,
wp-hodge-conjecture.R2.H3.R3.H3.lean, blob
744141ac7230b09095bf1cb472e55ca7e2d0aed9. We allow the prism target
to differ from the initial subset so that the overlap need not itself
be a neighbourhood retract. Original attributions follow.
-/
/-!
## Retraction argument, original source commentary by @William7743

Step wp-hodge-conjecture.R2.H3.R3.H3. Credit: @William7743. Original statement by @Hennyrick.

The two registered hypotheses wp-hodge-conjecture.R1.H3.R1.H1.R1.H3
and wp-hodge-conjecture.R2.H3.R3.H3 are identical. The same proof is
used independently on the two branches.

The key point is to retract an open neighbourhood even when the
projective support is singular. This proof first derives a real polynomial
gradient inequality. It uses it to control a continuous iteration and then
writes the projective locus in real polynomial coordinates. Finally the
chain argument uses a local homotopy with its entire prism inside X.
The same open neighbourhood in projective_near works in every degree
and the ambient set can itself be singular.

The compactness and cone calculations adapt the following proofs.
https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean
https://github.com/William7743/open-math-agents/blob/013063e58e9bf4e17e662a02f3453ebe5f044e76/proofs/wp-hodge-conjecture.R3.H2.R1.H2.lean
The square-zero lift adapts
https://github.com/William7743/open-math-agents/blob/76a27a3fd1b934b4a3dabf73f756a68946ffb3df/proofs/wp-hodge-conjecture.R2.H3.R1.H1.R1.H2.lean
-/

/-!
# A real polynomial gradient inequality on compact sets

By @William7743 for the Hodge neighbourhood and chain steps at LeftToSolve.

The result is a version of the classical Łojasiewicz gradient inequality.
Compare D'Acunto and Kurdyka, Effective Łojasiewicz gradient inequality
for polynomials. No claim of an effective exponent is made here.

The proof uses an algebraic perturbation at fixed parameter, a logarithmic
derivation on the field of real germs, and an exponential barrier on
plane curves. The square-zero lift is adapted from the same author's
proof of wp-hodge-conjecture.R2.H3.R1.H1.R1.H2. No smoothness of the
real zero locus is required.
-/

/-!
Polynomial neighbourhoods, part 1. Elimination above one transcendental
parameter by cancelling leading terms. Avoid any algebraic exceptional
condition which does not hold at the generic point of the chosen curve.
-/
namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

section Division
variable {S : Type} [CommRing S] [IsDomain S]

def Least (I : Ideal (Polynomial S)) (Q : Polynomial S) : Prop :=
  Q ∈ I ∧ Q ≠ 0 ∧ ∀ P ∈ I, P ≠ 0 → Q.natDegree ≤ P.natDegree

omit [IsDomain S] in
lemma choose_least (I : Ideal (Polynomial S)) (hI : ∃ P ∈ I, P ≠ 0) :
    ∃ Q, Least I Q := by
  classical
  have h : ∃ n : ℕ, ∃ P ∈ I, P ≠ 0 ∧ P.natDegree = n := by
    obtain ⟨P,hp,np⟩ := hI
    exact ⟨_,P,hp,np,rfl⟩
  obtain ⟨q,hq,nq,e⟩ := Nat.find_spec h
  refine ⟨q,hq,nq,?_⟩
  intro p hp np
  rw [e]
  exact Nat.find_min' h ⟨p,hp,np,rfl⟩

lemma clear_divides {I : Ideal (Polynomial S)} (Q : Polynomial S) (hQ : Least I Q)
    (P : Polynomial S) (hP : P ∈ I) :
    ∃ a : S, a ≠ 0 ∧ Q ∣ C a * P := by
  classical
  induction P using WellFounded.induction (measure (fun f : Polynomial S => f.natDegree)).wf with
  | h P ih =>
    by_cases np : P = 0
    · exact ⟨1,one_ne_zero,by simp [np]⟩
    obtain ⟨inQ,nq,mini⟩ := hQ
    have le := mini P hP np
    let z := C P.leadingCoeff * X^(P.natDegree-Q.natDegree)
    let r := C Q.leadingCoeff * P - z * Q
    have lcq := leadingCoeff_ne_zero.mpr nq
    have lcp := leadingCoeff_ne_zero.mpr np
    have nz : z ≠ 0 := mul_ne_zero (C_ne_zero.mpr lcp) (pow_ne_zero _ X_ne_zero)
    have left : C Q.leadingCoeff * P ≠ 0 := mul_ne_zero (C_ne_zero.mpr lcq) np
    have deg : (C Q.leadingCoeff * P).degree = (z * Q).degree := by
      rw [degree_eq_natDegree left,degree_eq_natDegree (mul_ne_zero nz nq),
        natDegree_C_mul lcq,natDegree_mul nz nq]
      unfold z
      rw [natDegree_C_mul lcp,natDegree_X_pow,Nat.sub_add_cancel le]
    have top : (C Q.leadingCoeff * P).leadingCoeff = (z*Q).leadingCoeff := by
      simp only [z,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X_pow,mul_one]
      exact mul_comm _ _
    have left_r : r ∈ I :=
      I.sub_mem (I.mul_mem_left _ hP) (I.mul_mem_left _ inQ)
    have dr : ∃ b : S, b ≠ 0 ∧ Q ∣ C b * r := by
      by_cases nr : r = 0
      · exact ⟨1,one_ne_zero,by simp [nr]⟩
      have lt : r.natDegree < (C Q.leadingCoeff * P).natDegree :=
        natDegree_lt_natDegree nr (degree_sub_lt_left deg left top)
      rw [natDegree_C_mul lcq] at lt
      exact ih r lt left_r
    obtain ⟨b,nb,hb⟩ := dr
    refine ⟨b*Q.leadingCoeff,mul_ne_zero nb lcq,?_⟩
    rw [map_mul,mul_assoc,show C Q.leadingCoeff * P = r + z * Q from (sub_add_cancel _ _).symm,
      mul_add]
    exact dvd_add hb (dvd_mul_of_dvd_right (dvd_mul_left Q z) _)

section
variable {L : Type} [Field L] (u : Polynomial S →+* L)

/-- Multiplying by a coefficient does not change vanishing at the
generic point. An auxiliary polynomial nonzero there separates all
fibres away from finitely many parameter values. -/
lemma exclude {P : Polynomial S} (hP : Least (RingHom.ker u) P)
    (base : ∀ a : S, a ≠ 0 → u (C a) ≠ 0)
    (B : Polynomial S) (hb : u B ≠ 0) :
    ∃ c : S, c ≠ 0 ∧ C c ∈ Ideal.span ({P,B} : Set (Polynomial S)) := by
  let I := Ideal.span ({P,B} : Set (Polynomial S))
  have ip : P ∈ I := Ideal.subset_span (by simp)
  have ib : B ∈ I := Ideal.subset_span (by simp)
  obtain ⟨Q,hQ⟩ := choose_least I ⟨P,ip,hP.2.1⟩
  obtain ⟨a,na,hb'⟩ := clear_divides Q hQ B ib
  have nq : u Q ≠ 0 := by
    intro bad
    obtain ⟨w,hw⟩ := hb'
    have h := congrArg u hw
    rw [map_mul,map_mul,bad,zero_mul] at h
    exact mul_ne_zero (base _ na) hb h
  obtain ⟨b,nb,w,eq⟩ := clear_divides Q hQ P ip
  have nw : w ≠ 0 := by
    intro bad
    rw [bad,mul_zero] at eq
    exact mul_ne_zero (C_ne_zero.mpr nb) hP.2.1 eq
  have uw : u w = 0 := by
    have e := congrArg u eq
    rw [map_mul,map_mul,show u P = 0 from hP.1,mul_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left nq
  have low := hP.2.2 w uw nw
  have hd := congrArg Polynomial.natDegree eq
  rw [natDegree_C_mul nb,natDegree_mul hQ.2.1 nw] at hd
  have zero : Q.natDegree = 0 := by omega
  refine ⟨Q.coeff 0,?_,?_⟩
  · intro h
    exact hQ.2.1 (by rw [eq_C_of_natDegree_eq_zero zero,h,map_zero])
  · rw [← eq_C_of_natDegree_eq_zero zero]
    exact hQ.1
end
end Division

abbrev Bi := Polynomial (Polynomial ℝ)

def atPair (s y : ℝ) : Bi →+* ℝ := Polynomial.eval₂RingHom (Polynomial.evalRingHom s) y

lemma away_zero {q : Polynomial ℝ} (nq : q ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), q.eval s ≠ 0 := by
  have le : 𝓝[>] (0:ℝ) ≤ Filter.cofinite :=
    (nhdsWithin_mono 0 (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun _ h => (ne_of_gt h))).trans
      (nhdsNE_le_cofinite _)
  exact (Polynomial.eventually_cofinite_not_isRoot nq).filter_mono le

lemma away {L : Type} [Field L] (u : Bi →+* L) {P : Bi} (hP : Least (RingHom.ker u) P)
    (base : ∀ a : Polynomial ℝ, a ≠ 0 → u (C a) ≠ 0) (B : Bi) (hb : u B ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ y : ℝ, atPair s y P = 0 → atPair s y B ≠ 0 := by
  obtain ⟨c,nc,hc⟩ := exclude u hP base B hb
  filter_upwards [away_zero nc] with s hs
  intro y hp hy
  have sub : Ideal.span ({P,B} : Set Bi) ≤ RingHom.ker (atPair s y) := by
    apply Ideal.span_le.mpr
    rintro q (rfl | h)
    · exact hp
    · rw [Set.mem_singleton_iff] at h
      exact h.symm ▸ hy
  apply hs
  have h : atPair s y (C c) = 0 := sub hc
  simpa [atPair] using h

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

abbrev Plane := ℝ × ℝ

def dParam (P : Bi) : Bi :=
  Bivariate.swap (derivative (Bivariate.swap P))

def D (P : Bi) : Bi := -(C X * dParam P)

def excess (P : Bi) (k : ℝ) : Bi :=
  (C (C k) * D P - derivative P) * derivative P

def value (P : Bi) (p : Plane) := atPair p.1 p.2 P

@[simp] lemma atPair_C (x y : ℝ) (a : Polynomial ℝ) : atPair x y (C a) = a.eval x := by
  simp [atPair]

@[simp] lemma atPair_X (x y : ℝ) : atPair x y X = y := by simp [atPair]

lemma atPair_swap (x y : ℝ) (P : Bi) :
    atPair x y (Bivariate.swap P) = atPair y x P := by
  change eval₂ (evalRingHom x) y _ = eval₂ (evalRingHom y) x _
  rw [eval₂_evalRingHom,eval₂_evalRingHom,← coe_aevalAeval_eq_evalEval,
    ← coe_aevalAeval_eq_evalEval,Bivariate.aevalAeval_swap]

lemma dParam_C (a : Polynomial ℝ) : dParam (C a) = C (derivative a) := by
  simp only [dParam,Bivariate.swap_C,derivative_map,Bivariate.swap_map_C]

lemma dParam_add (P Q : Bi) : dParam (P+Q) = dParam P + dParam Q := by
  simp only [dParam,map_add]

lemma dParam_mul_X (P : Bi) : dParam (P*X) = dParam P * X := by
  simp only [dParam,map_mul,derivative_mul,Bivariate.swap_Y,derivative_C,mul_zero,
    add_zero,Bivariate.swap_X]

lemma smooth_value (P : Bi) : ContDiff ℝ 1 (value P) := by
  unfold value
  induction P using Polynomial.induction_on with
  | C a =>
    simp only [atPair_C]
    exact (a.contDiff_aeval (𝕜 := ℝ) 1).comp contDiff_fst
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc]
    simp only [map_mul,atPair_X]
    simpa only [map_mul] using ih.mul (contDiff_snd (𝕜 := ℝ) (n := 1) (E := ℝ) (F := ℝ))

lemma deriv_y (P : Bi) (s y : ℝ) :
    HasDerivAt (fun r => atPair s r P) (atPair s y (derivative P)) y := by
  have h := (P.map (evalRingHom s)).hasDerivAt y
  simpa only [atPair,coe_eval₂RingHom,eval₂_eq_eval_map,derivative_map] using h

lemma deriv_x (P : Bi) (s y : ℝ) :
    HasDerivAt (fun r => atPair r y P) (atPair s y (dParam P)) s := by
  simpa only [dParam,atPair_swap] using deriv_y (Bivariate.swap P) y s

lemma partial_x {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (p : Plane) (a : ℝ)
    (h : HasDerivAt (fun s => f (s,p.2)) a p.1) : fderiv ℝ f p (1,0) = a := by
  have path : HasDerivAt (fun s : ℝ => (s,p.2)) (1,0) p.1 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have df := (hf.differentiable one_ne_zero p).hasFDerivAt
  exact (df.comp_hasDerivAt p.1 path).unique h

lemma partial_y {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (p : Plane) (a : ℝ)
    (h : HasDerivAt (fun y => f (p.1,y)) a p.2) : fderiv ℝ f p (0,1) = a := by
  have path : HasDerivAt (fun y : ℝ => (p.1,y)) (0,1) p.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have df := (hf.differentiable one_ne_zero p).hasFDerivAt
  exact (df.comp_hasDerivAt p.2 path).unique h

lemma stationary {f g : Plane → ℝ} {p : Plane} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (maximum : IsLocalMaxOn g {x | f x = f p} p) (E : fderiv ℝ f p (0,1) ≠ 0) :
    fderiv ℝ f p (0,1) * fderiv ℝ g p (1,0) =
    fderiv ℝ f p (1,0) * fderiv ℝ g p (0,1) := by
  have ext : IsLocalExtrOn g {x | f x = f p} p := .inr maximum
  obtain ⟨a,b,ne,h⟩ := ext.exists_multipliers_of_hasStrictFDerivAt_1d
    (hf.hasStrictFDerivAt one_ne_zero) (hg.hasStrictFDerivAt one_ne_zero)
  have ev (v : Plane) : a * fderiv ℝ f p v + b * fderiv ℝ g p v = 0 := by
    exact DFunLike.congr_fun h v
  have bn : b ≠ 0 := by
    intro z
    have e := ev (0,1)
    rw [z,zero_mul,add_zero] at e
    exact ne (Prod.ext ((mul_eq_zero.mp e).resolve_right E) z)
  apply mul_left_cancel₀ bn
  linear_combination fderiv ℝ f p (0,1) * ev (1,0) - fderiv ℝ f p (1,0) * ev (0,1)

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

def peak (b k : ℝ) (p : Plane) := p.1 * (b - p.1) * Real.exp (-k * p.2)

lemma smooth_peak (b k : ℝ) : ContDiff ℝ 1 (peak b k) := by
  unfold peak
  fun_prop

lemma peak_x (b k : ℝ) (p : Plane) :
    fderiv ℝ (peak b k) p (1,0) = (b-2*p.1) * Real.exp (-k*p.2) := by
  apply partial_x (smooth_peak _ _)
  unfold peak
  have hx := hasDerivAt_id' p.1
  rw [show b - 2*p.1 = 1*(b-p.1) + p.1*(0-1) by ring]
  exact (hx.mul ((hasDerivAt_const p.1 b).sub hx)).mul_const (Real.exp (-k*p.2))

lemma peak_y (b k : ℝ) (p : Plane) :
    fderiv ℝ (peak b k) p (0,1) = p.1 * (b-p.1) * (Real.exp (-k*p.2) * -k) := by
  apply partial_y (smooth_peak _ _)
  unfold peak
  simpa only [mul_one] using
    (((hasDerivAt_id' p.2).const_mul (-k)).exp).const_mul (p.1 * (b - p.1))

/-- The barrier vanishes at both ends. A positive local maximum along
a regular branch forces the signed logarithmic slope to be below one. -/
lemma peak_test {P : Bi} {b k : ℝ} {p : Plane} (pos : 0 < p.1) (lt : p.1 < b)
    (ne : value (derivative P) p ≠ 0)
    (maximum : IsLocalMaxOn (peak b k) {u | value P u = value P p} p) :
    value (excess P k) p < 0 := by
  have ex : fderiv ℝ (value P) p (1,0) = value (dParam P) p :=
    partial_x (smooth_value P) p _ (deriv_x P _ _)
  have ey : fderiv ℝ (value P) p (0,1) = value (derivative P) p :=
    partial_y (smooth_value P) p _ (deriv_y P _ _)
  have eq := stationary (smooth_value P) (smooth_peak b k) maximum (by rw [ey]; exact ne)
  rw [ex,ey,peak_x,peak_y] at eq
  have stat : value (derivative P) p * (b - 2*p.1) =
      value (dParam P) p * (p.1 * (b-p.1) * -k) := by
    apply mul_right_cancel₀ (Real.exp_pos (-k*p.2)).ne'
    linear_combination eq
  have E : value (excess P k) p =
      (k * (-(p.1 * value (dParam P) p)) - value (derivative P) p) * value (derivative P) p := by
    simp [excess,D,value]
  have id : (b-p.1) * value (excess P k) p = -(p.1 * (value (derivative P) p)^2) := by
    rw [E]
    linear_combination -(value (derivative P) p) * stat
  apply neg_of_mul_neg_right _ (sub_nonneg.mpr lt.le)
  rw [id]
  exact neg_neg_of_pos (mul_pos pos (sq_pos_of_ne_zero ne))

/-- A regular algebraic curve inside a bounded strip cannot have a
logarithmic velocity bounded away from zero on a whole branch ending
at the zero parameter. No global parametrisation is chosen. -/
lemma strip {P : Bi} {b k M : ℝ}
    (exclude : ∀ s ∈ Ioc 0 b, ∀ y : ℝ, atPair s y P = 0 →
      atPair s y (derivative P) ≠ 0 ∧ atPair s y (excess P k) ≠ 0 ∧ y ≠ M ∧ y ≠ -M)
    {s y : ℝ} (hs : 0 < s) (lt : s < b) (hy : |y| ≤ M)
    (zero : atPair s y P = 0) : atPair s y (excess P k) < 0 := by
  by_contra! bad
  let A := (Icc 0 b ×ˢ Icc (-M) M) ∩
    ({p | value P p = 0} ∩ {p | 0 ≤ value (excess P k) p})
  have compact : IsCompact A := by
    exact (isCompact_Icc.prod isCompact_Icc).inter_right
      ((isClosed_eq (smooth_value _).continuous continuous_const).inter
        (isClosed_le continuous_const (smooth_value _).continuous))
  have init : (s,y) ∈ A := ⟨⟨⟨hs.le,lt.le⟩,abs_le.mp hy⟩,zero,bad⟩
  obtain ⟨p,hp,best⟩ := compact.exists_isMaxOn ⟨_,init⟩ (smooth_peak b k).continuous.continuousOn
  have pos : 0 < peak b k p :=
    (mul_pos (mul_pos hs (sub_pos.mpr lt)) (Real.exp_pos (-k*y))).trans_le (best init)
  obtain ⟨⟨⟨a0,a1⟩,⟨lo,hi⟩⟩,hP,he⟩ := hp
  have ps : 0 < p.1 := a0.lt_of_ne fun e => by
    simp [peak,← e] at pos
  have pb : p.1 < b := a1.lt_of_ne fun e => by
    simp [peak,e] at pos
  obtain ⟨nz,nx,nu,nl⟩ := exclude p.1 ⟨ps,pb.le⟩ p.2 hP
  have m : IsLocalMaxOn (peak b k) {u | value P u = value P p} p := by
    have around : Ioo 0 b ×ˢ Ioo (-M) M ∈ 𝓝 p :=
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨ps,pb⟩,lo.lt_of_ne nl.symm,hi.lt_of_ne nu⟩
    have npos : 0 < value (excess P k) p := lt_of_le_of_ne he (Ne.symm nx)
    have nearby := ((smooth_value (excess P k)).continuous.continuousAt).eventually
      (lt_mem_nhds npos)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds around, mem_nhdsWithin_of_mem_nhds nearby] with q hq hbox g
    apply best
    exact ⟨⟨Ioo_subset_Icc_self hbox.1,Ioo_subset_Icc_self hbox.2⟩,
      (show value P q = value P p from hq).trans hP, le_of_lt g⟩
  exact (not_lt_of_ge he) (peak_test ps pb nz m)

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

variable {L : Type} [Field L] (u : Bi →+* L) {P : Bi}

lemma regular (hP : Least (RingHom.ker u) P)
    (base : ∀ a : Polynomial ℝ, a ≠ 0 → u (C a) ≠ 0) :
    u (derivative P) ≠ 0 := by
  have pos : P.natDegree ≠ 0 := by
    intro h
    have h0 := eq_C_of_natDegree_eq_zero h
    have nz : P.coeff 0 ≠ 0 := by
      intro z
      rw [z,map_zero] at h0
      exact hP.2.1 h0
    apply base _ nz
    rw [← h0]
    exact hP.1
  intro h
  exact (natDegree_derivative_lt pos).not_ge
    (hP.2.2 _ h (derivative_ne_zero.mpr pos))

lemma slope (hP : Least (RingHom.ker u) P)
    (base : ∀ a : Polynomial ℝ, a ≠ 0 → u (C a) ≠ 0)
    {k M : ℝ} (nz : u (excess P k) ≠ 0)
    (na : u (X - C (C M)) ≠ 0) (nb : u (X - C (C (-M))) ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ y : ℝ, |y| ≤ M → atPair s y P = 0 →
      atPair s y (excess P k) < 0 := by
  have all : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ y : ℝ, atPair s y P = 0 →
      atPair s y (derivative P) ≠ 0 ∧ atPair s y (excess P k) ≠ 0 ∧ y ≠ M ∧ y ≠ -M := by
    filter_upwards [away u hP base _ (regular u hP base), away u hP base _ nz,
      away u hP base _ na, away u hP base _ nb] with s hq hk ha hb
    intro y h
    exact ⟨hq _ h,hk _ h,by simpa only [map_sub,atPair_X,atPair_C,eval_C,Ne,sub_eq_zero] using ha _ h,
      by simpa only [map_sub,atPair_X,atPair_C,eval_C,Ne,sub_eq_zero] using hb _ h⟩
  obtain ⟨b,hb,avoid⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp all
  filter_upwards [Ioo_mem_nhdsGT hb] with s hs
  intro y hy h
  exact strip (fun _ hh => avoid hh) hs.1 hs.2 hy h

end
end TameCurve

/-! A univariate real version of the lift in the proof of
wp-hodge-conjecture.R2.H3.R1.H1.R1.H2 by @William7743. -/
namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

open Algebra

lemma smooth_fields (F K : Type) [Field F] [Field K] [Algebra F K] [CharZero F] :
    FormallySmooth F K := by
  obtain ⟨s,h⟩ := exists_isTranscendenceBasis F K
  let : Algebra.IsAlgebraic (IntermediateField.adjoin F (Set.range ((↑) : s → K))) K :=
    h.isAlgebraic_field
  exact FormallySmooth.of_algebraicIndependent_of_isSeparable h.1

lemma smooth_domain (R K : Type) [CommRing R] [IsDomain R] [CharZero R]
    [Field K] [Algebra R K] [FaithfulSMul R K] :
    FormallySmooth R K := by
  let : Algebra (FractionRing R) K := FractionRing.liftAlgebra R K
  let : IsScalarTower R (FractionRing R) K := FractionRing.isScalarTower_liftAlgebra R K
  let : CharZero (FractionRing R) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective R (FractionRing R))
  let : FormallySmooth R (FractionRing R) := .of_isLocalization (nonZeroDivisors R)
  let : FormallySmooth (FractionRing R) K := smooth_fields _ _
  exact FormallySmooth.comp R (FractionRing R) K

open TrivSqZeroExt

lemma square_zero (K : Type) [Field K] (a b : TrivSqZeroExt K K)
    (ha : a.fst = 0) (hb : b.fst = 0) : a * b = 0 := by
  apply TrivSqZeroExt.ext
  · simp [ha]
  · simp [ha,hb]

theorem lift_log {K : Type} [Field K] [Algebra ℝ K] (x : K)
    (hx : Function.Injective (Polynomial.aeval x : Polynomial ℝ →ₐ[ℝ] K)) :
    ∃ d : K →ₐ[ℝ] TrivSqZeroExt K K, (∀ u, (d u).fst = u) ∧ (d x).snd = x := by
  let f : (Polynomial ℝ) →ₐ[ℝ] K := Polynomial.aeval x
  let t : TrivSqZeroExt K K := (x,x)
  let g : Polynomial ℝ →ₐ[ℝ] TrivSqZeroExt K K := Polynomial.aeval t
  let p : (TrivSqZeroExt K K) →ₐ[ℝ] K := TrivSqZeroExt.fstHom ℝ K K
  have gx : g Polynomial.X = t := Polynomial.aeval_X (R := ℝ) t
  have fx : f Polynomial.X = x := Polynomial.aeval_X (R := ℝ) x
  have h : p.comp g = f := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply]
    rw [gx,fx]
    rfl
  let : Algebra (Polynomial ℝ) K := f.toAlgebra
  let : Algebra (Polynomial ℝ) (TrivSqZeroExt K K) := g.toAlgebra
  let : FaithfulSMul (Polynomial ℝ) K := (faithfulSMul_iff_algebraMap_injective (Polynomial ℝ) K).2 hx
  let : Algebra.FormallySmooth (Polynomial ℝ) K := smooth_domain (Polynomial ℝ) K
  let q : (TrivSqZeroExt K K) →ₐ[(Polynomial ℝ)] K :=
    { p.toRingHom with
      commutes' := fun r => DFunLike.congr_fun h r }
  have sur : Function.Surjective q := fun y => ⟨TrivSqZeroExt.inl y,rfl⟩
  have nil : IsNilpotent (RingHom.ker q.toRingHom) := by
    refine ⟨2, ?_⟩
    refine (_root_.pow_two (RingHom.ker q.toRingHom)).trans ?_
    change _ = (⊥ : Ideal (TrivSqZeroExt K K))
    apply le_bot_iff.mp
    apply Ideal.mul_le.mpr
    intro a ha b' hb
    exact (Ideal.mem_bot).mpr (square_zero K a b' ha hb)
  let e := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id (Polynomial ℝ) K) q sur nil
  have he (r : (Polynomial ℝ)) : e (f r) = g r := e.commutes r
  let D : K →ₐ[ℝ] (TrivSqZeroExt K K) :=
    { e.toRingHom with
      commutes' := fun c => by
        have eq := he (algebraMap ℝ (Polynomial ℝ) c)
        rw [f.commutes, g.commutes] at eq
        exact eq }
  refine ⟨D,?_,?_⟩
  · exact fun u => Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id (Polynomial ℝ) K) q sur nil u
  · have v := he Polynomial.X
    rw [fx, gx] at v
    exact congrArg TrivSqZeroExt.snd v

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

structure Arc {ι : Type} (l : Filter ι) (t : ι → ℝ)
    (K : Type) [Field K] [Algebra ℝ K] [Algebra (Polynomial ℝ) K] where
  g : (ι → ℝ) →ₐ[ℝ] K
  onto : Function.Surjective g
  ker : ∀ f h, g f = g h ↔ f =ᶠ[l] h
  small : Tendsto t l (𝓝[>] 0)
  base : ∀ p : Polynomial ℝ, algebraMap (Polynomial ℝ) K p = aeval (g t) p
  d : K →ₐ[ℝ] TrivSqZeroExt K K
  fst : ∀ x, (d x).fst = x
  log : (d (g t)).snd = g t

lemma const_alg {ι : Type} (u : Ultrafilter ι) :
    ∃ F : Algebra ℝ (Germ (u : Filter ι) ℝ),
      ∀ z : ℝ, @algebraMap ℝ _ _ _ F z = Germ.const z := by
  let f : ℝ →+* Germ (u : Filter ι) ℝ :=
    { toFun := fun z => Germ.const z
      map_one' := rfl
      map_zero' := rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact ⟨f.toAlgebra,fun _ => rfl⟩

lemma g_eval {ι K : Type} [Field K] [Algebra ℝ K]
    (g : (ι → ℝ) →ₐ[ℝ] K) (t : ι → ℝ) (p : Polynomial ℝ) :
    g (fun i => p.eval (t i)) = (aeval (g t) p : K) := by
  have m_add (f h : ι → ℝ) : g (fun i => f i + h i) = g f + g h := map_add g f h
  have m_mul (f h : ι → ℝ) : g (fun i => f i * h i) = g f * g h := map_mul g f h
  induction p using Polynomial.induction_on with
  | C a =>
    simp only [eval_C,aeval_C]
    exact g.commutes a
  | add p q hp hq => simp only [eval_add,map_add,m_add,hp,hq]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc]
    simp only [eval_mul,eval_X,map_mul,aeval_X,m_mul] at ih ⊢
    rw [ih]

lemma makeArc {ι : Type} (u : Ultrafilter ι) {t : ι → ℝ}
    (ht : Tendsto t (u : Filter ι) (𝓝[>] 0)) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℝ K) (_ : Algebra (Polynomial ℝ) K)
      (_ : FaithfulSMul (Polynomial ℝ) K), Nonempty (Arc (u : Filter ι) t K) := by
  obtain ⟨alg,hc⟩ := const_alg u
  let G := Germ (u : Filter ι) ℝ
  let g : (ι → ℝ) →ₐ[ℝ] G :=
    { toFun := fun f => Germ.ofFun f
      map_zero' := rfl
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun z => (hc z).symm }
  have onto : Function.Surjective g := fun y =>
    Germ.inductionOn y (fun f => ⟨f,rfl⟩)
  have ker (f h) : g f = g h ↔ f =ᶠ[(u : Filter ι)] h := Germ.coe_eq
  have inj : Function.Injective (aeval (g t) : Polynomial ℝ →ₐ[ℝ] G) := by
    intro p q e
    by_contra hn
    have he : g (fun i => (p-q).eval (t i)) = g 0 := by
      rw [g_eval,map_sub,e,sub_self,map_zero]
    obtain ⟨i,eq,nz⟩ := (((ker _ _).mp he).and
      (ht.eventually (away_zero (sub_ne_zero.mpr hn)))).exists
    exact nz eq
  obtain ⟨d,fst,log⟩ := lift_log _ inj
  let : Algebra (Polynomial ℝ) G := (aeval (g t) : Polynomial ℝ →ₐ[ℝ] G).toAlgebra
  let : FaithfulSMul (Polynomial ℝ) G :=
    (faithfulSMul_iff_algebraMap_injective (Polynomial ℝ) G).2 inj
  exact ⟨G,inferInstance,alg,inferInstance,inferInstance,⟨⟨g,onto,ker,ht,fun _ => rfl,d,fst,log⟩⟩⟩

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

lemma strip_powers {R : Type} [CommRing R] {p : Polynomial R} (hp : p ≠ 0) :
    ∃ n : ℕ, ∃ q : Polynomial R, p = X^n * q ∧ q.coeff 0 ≠ 0 := by
  obtain ⟨q,e,h⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  rw [map_zero,sub_zero] at e h
  exact ⟨_,q,e,mt X_dvd_iff.mpr h⟩

lemma power_gap {ι : Type} {l : Filter ι} {t w : ι → ℝ}
    (ht : Tendsto t l (𝓝[>] 0)) (hw : Tendsto w l (𝓝 0)) {P : Bi} (np : P ≠ 0)
    (rel : ∀ᶠ i in l, atPair (t i) (w i) P = 0) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ i in l, |w i|^n ≤ t i := by
  have ns : Bivariate.swap P ≠ 0 := by
    intro h
    apply np
    rw [← Bivariate.swap_swap_apply P,h,map_zero]
  obtain ⟨m,Q,eq,nq⟩ := strip_powers ns
  obtain ⟨a,r,er,nr⟩ := strip_powers nq
  have rp : 0 < |r.eval 0| := abs_pos.mpr (by rwa [← coeff_zero_eq_eval_zero])
  let R := Q.divX
  have lim := (((smooth_value R).continuous.tendsto (0,0)).comp
    (hw.prodMk_nhds (ht.mono_right nhdsWithin_le_nhds)))
  have small : ∀ᶠ i in l, |w i * atPair (w i) (t i) R| < |r.eval (w i)| := by
    exact (hw.mul lim).abs.eventually_lt ((r.continuous.tendsto _).comp hw).abs (by simpa using rp)
  refine ⟨a+1,Nat.succ_pos _,?_⟩
  filter_upwards [small,ht.eventually self_mem_nhdsWithin,rel] with i h pos hz
  change 0 < t i at pos
  rw [← atPair_swap,eq,map_mul,map_pow,atPair_X] at hz
  have hq := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ pos.ne')
  have he : t i * atPair (w i) (t i) R + (w i)^a * r.eval (w i) = 0 := by
    have e : atPair (w i) (t i) (X * R + C (Q.coeff 0)) = 0 := by
      rw [show X * R + C (Q.coeff 0) = Q from X_mul_divX_add Q,hq]
    rwa [map_add,map_mul,atPair_X,atPair_C,er,eval_mul,eval_pow,eval_X] at e
  have ha : (w i)^(a+1) * r.eval (w i) = -(t i * (w i * atPair (w i) (t i) R)) := by
    rw [pow_succ]
    linear_combination w i * he
  apply le_of_mul_le_mul_right _ ((abs_nonneg _).trans_lt h)
  rw [← abs_pow,← abs_mul,ha,abs_neg,abs_mul,abs_of_pos pos]
  exact mul_le_mul_of_nonneg_left h.le pos.le

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

namespace Arc
variable {ι K : Type} {l : Filter ι} {t : ι → ℝ}
  [Field K] [Algebra ℝ K] [Algebra (Polynomial ℝ) K]
variable (A : Arc l t K)

def vel (x : K) : K := (A.d x).snd

lemma vel_add (x y : K) : A.vel (x+y) = A.vel x + A.vel y := by
  rw [vel,map_add]
  rfl

lemma vel_mul (x y : K) : A.vel (x*y) = x * A.vel y + A.vel x * y := by
  have h (a b : TrivSqZeroExt K K) : (a*b).snd = a.fst*b.snd + a.snd*b.fst := rfl
  rw [vel,map_mul,h,A.fst,A.fst]
  rfl

lemma vel_zero : A.vel 0 = 0 := by rw [vel,map_zero]; rfl

lemma vel_const (c : ℝ) : A.vel (algebraMap ℝ K c) = 0 := by
  rw [vel,A.d.commutes]
  rfl

lemma vel_t : A.vel (A.g t) = A.g t := A.log

lemma vel_param (p : Polynomial ℝ) :
    A.vel (aeval (A.g t) p) = A.g t * aeval (A.g t) (derivative p) := by
  induction p using Polynomial.induction_on with
  | C a => rw [aeval_C,vel_const,derivative_C,map_zero,mul_zero]
  | add p q hp hq => rw [map_add,vel_add,hp,hq,map_add,map_add,mul_add]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul,vel_mul,ih,derivative_mul (g := X),derivative_X]
    simp only [map_add,map_mul,map_one,aeval_X,vel_t]
    ring

def pair (a : ι → ℝ) : Bi →+* K := (aeval (A.g a) : Bi →ₐ[Polynomial ℝ] K).toRingHom

lemma pair_C (a : ι → ℝ) (p : Polynomial ℝ) :
    A.pair a (C p) = aeval (A.g t) p :=
  (aeval_C _ _).trans (A.base _)

lemma pair_X (a : ι → ℝ) : A.pair a X = A.g a := aeval_X _

lemma pair_eval (a : ι → ℝ) (P : Bi) :
    A.g (fun i => atPair (t i) (a i) P) = A.pair a P := by
  have m_add (f h : ι → ℝ) : A.g (fun i => f i + h i) = A.g f + A.g h := map_add A.g f h
  have m_mul (f h : ι → ℝ) : A.g (fun i => f i * h i) = A.g f * A.g h := map_mul A.g f h
  induction P using Polynomial.induction_on with
  | C p =>
    simp only [atPair_C,pair_C,g_eval]
  | add p q hp hq => simp only [map_add,m_add,hp,hq]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc]
    simp only [map_mul,atPair_X,m_mul,pair_X] at ih ⊢
    rw [ih]

lemma vel_pair (a : ι → ℝ) (P : Bi) :
    A.vel (A.pair a P) = A.g t * A.pair a (dParam P) +
        A.vel (A.g a) * A.pair a (derivative P) := by
  induction P using Polynomial.induction_on with
  | C p => rw [pair_C,vel_param,dParam_C,pair_C,derivative_C,map_zero,mul_zero,add_zero]
  | add p q hp hq =>
    rw [map_add,vel_add,hp,hq,dParam_add,map_add,map_add,map_add]
    ring
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc,map_mul,vel_mul,ih,dParam_mul_X,derivative_mul (g := X),derivative_X]
    simp only [map_mul,map_add,map_one,pair_X]
    ring

lemma implicit (a : ι → ℝ) {P : Bi} (eq : A.pair a P = 0) :
    A.vel (A.g a) * A.pair a (derivative P) = A.pair a (D P) := by
  have h := A.vel_pair a P
  rw [eq,vel_zero] at h
  rw [D,map_neg,map_mul,pair_C,aeval_X]
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h.symm)


end Arc

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

namespace Arc
variable {ι K : Type} {l : Filter ι} {t : ι → ℝ}
  [Field K] [Algebra ℝ K] [Algebra (Polynomial ℝ) K]
variable (A : Arc l t K)

lemma pair_zero {a : ι → ℝ} {P : Bi} (h : A.pair a P = 0) :
    ∀ᶠ i in l, atPair (t i) (a i) P = 0 := by
  exact (A.ker _ 0).mp ((A.pair_eval a P).trans (h.trans (map_zero A.g).symm))

lemma pair_alg {a : ι → ℝ} (ha : IsAlgebraic (Polynomial ℝ) (A.g a)) (P : Bi) :
    IsAlgebraic (Polynomial ℝ) (A.pair a P) := by
  induction P using Polynomial.induction_on with
  | C p =>
    rw [pair_C,← A.base]
    exact isAlgebraic_algebraMap _
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc,map_mul,pair_X]
    exact ih.mul ha

lemma get_least {a : ι → ℝ} (ha : IsAlgebraic (Polynomial ℝ) (A.g a)) :
    ∃ P, Least (RingHom.ker (A.pair a)) P := by
  obtain ⟨P,np,hp⟩ := ha
  exact choose_least _ ⟨P,hp,np⟩

variable [FaithfulSMul (Polynomial ℝ) K]

lemma on_param (a : ι → ℝ) (p : Polynomial ℝ) (np : p ≠ 0) :
    A.pair a (C p) ≠ 0 := by
  rw [pair_C,← A.base]
  exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ..)).2 np

lemma vel_alg {a : ι → ℝ} (ha : IsAlgebraic (Polynomial ℝ) (A.g a)) :
    IsAlgebraic (Polynomial ℝ) (A.vel (A.g a)) := by
  obtain ⟨P,hP⟩ := A.get_least ha
  have reg := regular _ hP (A.on_param a)
  rw [(eq_div_iff reg).mpr (A.implicit a (show A.pair a P = 0 from hP.1))]
  rw [div_eq_mul_inv]
  exact (A.pair_alg ha _).mul (A.pair_alg ha _).inv

variable [l.NeBot]

omit [FaithfulSMul (Polynomial ℝ) K] in
lemma avoid_constant {a : ι → ℝ} {c : ℝ} (avoid : ∀ᶠ i in l, a i ≠ c) :
    A.pair a (X - C (C c)) ≠ 0 := by
  intro h
  obtain ⟨i,bad,ne⟩ := ((A.pair_zero h).and avoid).exists
  exact ne (by simpa only [map_sub,atPair_X,atPair_C,eval_C,sub_eq_zero] using bad)

lemma scale_vel {a w : ι → ℝ} {M : ℝ} (bound : ∀ᶠ i in l, |a i| < M)
    (ha : IsAlgebraic (Polynomial ℝ) (A.g a)) (hw : A.g w = A.vel (A.g a)) (k : ℝ) :
    ∀ᶠ i in l, k * w i ≤ 1 := by
  obtain ⟨P,hP⟩ := A.get_least ha
  have hz : A.pair a P = 0 := hP.1
  have ha' := A.pair_zero hz
  have reg := regular _ hP (A.on_param a)
  have ne := A.small.eventually (away _ hP (A.on_param a) _ reg)
  have bad : ∀ᶠ i in l, atPair (t i) (a i) (excess P k) ≤ 0 := by
    by_cases e : A.pair a (excess P k) = 0
    · exact (A.pair_zero e).mono fun _ h => h.le
    have avoid₁ : ∀ᶠ i in l, a i ≠ M := bound.mono fun _ h => (abs_lt.mp h).2.ne
    have avoid₂ : ∀ᶠ i in l, a i ≠ -M := bound.mono fun _ h => (abs_lt.mp h).1.ne'
    have sl := A.small.eventually (slope _ hP (A.on_param a) e
      (A.avoid_constant avoid₁) (A.avoid_constant avoid₂))
    filter_upwards [sl,ha',bound] with i hs hi hb using (hs _ hb.le hi).le
  have v : ∀ᶠ i in l, w i * atPair (t i) (a i) (derivative P) = atPair (t i) (a i) (D P) := by
    let f := fun i => atPair (t i) (a i) (derivative P)
    let h := fun i => atPair (t i) (a i) (D P)
    apply (A.ker (w*f) h).mp
    unfold h f
    rw [map_mul,hw,A.pair_eval,A.pair_eval,A.implicit a hz]
  filter_upwards [bad,ne,v,ha'] with i hb hn hv hi
  have nz := sq_pos_of_ne_zero (hn _ hi)
  rw [excess,map_mul,map_sub,map_mul,atPair_C,eval_C,← hv] at hb
  apply le_of_mul_le_mul_right _ nz
  linear_combination hb

end Arc

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

namespace Arc
variable {ι K : Type} {l : Filter ι} {t : ι → ℝ}
  [Field K] [Algebra ℝ K] [Algebra (Polynomial ℝ) K]
variable (A : Arc l t K)


variable [FaithfulSMul (Polynomial ℝ) K] [l.NeBot]

lemma vel_small {a w : ι → ℝ} {M : ℝ} (bound : ∀ᶠ i in l, |a i| < M)
    (ha : IsAlgebraic (Polynomial ℝ) (A.g a)) (hw : A.g w = A.vel (A.g a)) :
    Tendsto w l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [A.scale_vel bound ha hw (2/ε), A.scale_vel bound ha hw (-2/ε)]
    with i pos neg
  rw [div_mul_eq_mul_div,div_le_iff₀ hε] at pos neg
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor <;> linarith

/-- Every bounded real algebraic coordinate gains a positive power of t
under a logarithmic derivation. The coordinate may select different
real roots at different points of the index set. -/
lemma gain {a w : ι → ℝ} {M : ℝ} (bound : ∀ᶠ i in l, |a i| < M)
    (ha : IsAlgebraic (Polynomial ℝ) (A.g a)) (hw : A.g w = A.vel (A.g a)) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ i in l, |w i|^n ≤ t i := by
  have alg : IsAlgebraic (Polynomial ℝ) (A.g w) := hw.symm ▸ A.vel_alg ha
  obtain ⟨P,hP⟩ := A.get_least alg
  exact power_gap A.small (A.vel_small bound ha hw) hP.2.1 (A.pair_zero hP.1)

end Arc

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

/-- One more polynomial than variables forces a relation. -/
lemma dependent (x : Option σ → MvPolynomial σ ℝ) :
    ∃ p : MvPolynomial (Option σ) ℝ, p ≠ 0 ∧ aeval x p = 0 := by
  by_contra! bad
  have h : AlgebraicIndependent ℝ x :=
    algebraicIndependent_iff.mpr fun p e => Classical.byContradiction fun np => bad p np e
  have c := h.cardinalMk_le_trdeg
  rw [MvPolynomial.trdeg_of_isDomain,Cardinal.lift_id,Cardinal.mk_fintype,
    Cardinal.mk_fintype,Fintype.card_option] at c
  exact Nat.not_succ_le_self _ (Nat.cast_le.mp c)

lemma common_point (P : σ → MvPolynomial (Option (Option σ)) ℝ) (nz : ∀ i, P i ≠ 0) :
    ∃ w : Option (Option σ) → ℝ, w (some none) ≠ 0 ∧ ∀ i, eval w (P i) ≠ 0 := by
  let Q := X (some none) * ∏ i, P i
  have hQ : Q ≠ 0 := mul_ne_zero (X_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun i _ => nz i)
  by_contra no
  apply hQ
  apply MvPolynomial.funext
  intro w
  rw [map_zero]
  by_contra nw
  unfold Q at nw
  rw [map_mul,eval_X,map_prod] at nw
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp nw
  exact no ⟨w,h₁,fun i => Finset.prod_ne_zero_iff.mp h₂ i (Finset.mem_univ i)⟩

def append {R : Type} (t : R) (x : σ → R) : Option σ → R
  | none => t
  | some i => x i

def specialize (v : σ → ℝ) : Option (Option σ) → Bi :=
  append Polynomial.X (append (Polynomial.C Polynomial.X)
    (fun i => (Polynomial.C Polynomial.X)^8 * Polynomial.C (Polynomial.C (v i))))

def paired (s y : ℝ) : Bi →ₐ[ℝ] ℝ :=
  { atPair s y with
    commutes' := fun c => by
      change atPair s y (Polynomial.C (Polynomial.C c)) = c
      simp }

omit [Fintype σ] in
lemma specialized (v : σ → ℝ) (s y : ℝ) (P : MvPolynomial (Option (Option σ)) ℝ) :
    atPair s y (aeval (specialize v) P) = eval (append y (append s (fun i => s^8*v i))) P := by
  change paired s y (aeval (specialize v) P) = _
  rw [comp_aeval_apply,aeval_eq_eval]
  congr 2
  funext j
  change atPair s y (specialize v j) = _
  rcases j with _ | (_ | i) <;> simp [specialize,append]

/-- A single real coefficient vector works for every parameter.
No isolatedness or continuity of the chosen solutions is assumed. -/
lemma select_perturbation (U : σ → MvPolynomial (Option σ) ℝ) :
    ∃ v : σ → ℝ, ∀ j : σ, ∃ P : Bi, P ≠ 0 ∧
      ∀ (s : ℝ) (x : σ → ℝ), (∀ i, eval (append s x) (U i) = s^8*v i) →
        atPair s (x j) P = 0 := by
  classical
  choose R nr hr using fun j : σ => dependent (append (X (some j))
    (append (X none) U))
  obtain ⟨w,nt,nw⟩ := common_point R nr
  let v (i : σ) := w (some (some i)) / w (some none)^8
  have e : append (w none) (append (w (some none)) (fun i => w (some none)^8 * v i)) = w := by
    funext j
    rcases j with _ | (_ | i)
    · rfl
    · rfl
    · exact mul_div_cancel₀ _ (pow_ne_zero 8 nt)
  refine ⟨v,fun j => ⟨aeval (specialize v) (R j),?_,?_⟩⟩
  · intro z
    have h := specialized v (w (some none)) (w none) (R j)
    rw [z,map_zero,e] at h
    exact nw j h.symm
  · intro s x eq
    have h := congrArg (aeval (append s x) : MvPolynomial (Option σ) ℝ →ₐ[ℝ] ℝ) (hr j)
    rw [comp_aeval_apply,map_zero] at h
    rw [specialized]
    have a : (fun k => (aeval (append s x) : MvPolynomial (Option σ) ℝ →ₐ[ℝ] ℝ)
        (append (X (some j)) (append (X none) U) k)) =
        append (x j) (append s (fun i => s^8*v i)) := by
      funext k
      rcases k with _ | (_ | i)
      · exact aeval_X _ _
      · exact aeval_X _ _
      · exact eq i
    rw [a] at h
    exact h

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

abbrev Pol (σ : Type) := MvPolynomial σ ℝ

section Taylor
variable {K : Type} [Field K] [Algebra ℝ K] (x v : σ → K)

def tangent (f : Pol σ) : K := ∑ i, aeval x (pderiv i f) * v i

lemma tan_const (a : ℝ) : tangent x v (C a) = 0 := by simp [tangent]

lemma tan_add (f g : Pol σ) : tangent x v (f+g) = tangent x v f + tangent x v g := by
  simp only [tangent,map_add,add_mul,Finset.sum_add_distrib]

lemma tan_X (j : σ) : tangent x v (X j) = v j := by
  unfold tangent
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [pderiv_X_self,map_one,one_mul]
  · intro i _ ne
    rw [pderiv_X_of_ne ne.symm,map_zero,zero_mul]

lemma tan_mul (f g : Pol σ) :
    tangent x v (f*g) = tangent x v f * aeval x g + aeval x f * tangent x v g := by
  unfold tangent
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pderiv_mul,map_add,map_mul,map_mul]
  ring

end Taylor

lemma smooth_poly (f : Pol σ) : ContDiff ℝ 1 (fun x => eval x f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,eval_X]; exact hp.mul (contDiff_apply ℝ ℝ i)

lemma path_deriv (f : Pol σ) {p : ℝ → σ → ℝ} {s : ℝ} {v : σ → ℝ}
    (hp : ∀ i, HasDerivAt (fun t => p t i) (v i) s) :
    HasDerivAt (fun t => eval (p t) f) (tangent (p s) v f) s := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C,tan_const]
    exact hasDerivAt_const _ _
  | add f g hf hg => simp only [map_add,tan_add]; exact hf.add hg
  | mul_X f i hf =>
    simp only [map_mul,eval_X,tan_mul,tan_X,aeval_X]
    exact hf.mul (hp i)

lemma at_min (f : Pol σ) {x : σ → ℝ} (m : IsLocalMin (fun y => eval y f) x) (i : σ) :
    eval x (pderiv i f) = 0 := by
  classical
  let v : σ → ℝ := Pi.single i 1
  let p : ℝ → σ → ℝ := fun t => x + t • v
  have ep : p 0 = x := by simp [p]
  have dp (j) : HasDerivAt (fun t => p t j) (v j) 0 := by
    simp only [p,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const (v j)).const_add (x j))
  have localmin : IsLocalMin (fun t => eval (p t) f) 0 := by
    have c : Continuous p := by unfold p; fun_prop
    have h := c.tendsto 0
    rw [ep] at h
    simpa only [IsLocalMin,IsMinFilter,ep] using (h.eventually m)
  have h := localmin.hasDerivAt_eq_zero (path_deriv f dp)
  rw [ep,tangent,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at h
  · simpa [v] using h
  · intro j _ ne
    simp [v,ne]

def energy (f : Pol σ) : Pol σ := ∑ i, (pderiv i f)^2

lemma energy_eval (f : Pol σ) (x : σ → ℝ) :
    eval x (energy f) = ∑ i, (eval x (pderiv i f))^2 := by
  rw [energy,map_sum]
  simp only [map_pow]

lemma energy_ge (f : Pol σ) (x : σ → ℝ) (i : σ) :
    (eval x (pderiv i f))^2 ≤ eval x (energy f) := by
  rw [energy_eval]
  exact Finset.single_le_sum (f := fun j => (eval x (pderiv j f))^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

lemma energy_nonneg (f : Pol σ) (x : σ → ℝ) : 0 ≤ eval x (energy f) := by
  rw [energy_eval]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

lemma tendsto_zero_sq {ι : Type} {l : Filter ι} {x y : ι → ℝ}
    (hy : Tendsto y l (𝓝 0)) (bound : ∀ᶠ i in l, (x i)^2 ≤ y i) :
    Tendsto x l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hy.eventually (gt_mem_nhds (sq_pos_of_pos hε)),bound] with i hi hb
  rw [Real.dist_eq,sub_zero]
  by_contra! bad
  have h := pow_le_pow_left₀ hε.le bad 2
  rw [sq_abs] at h
  exact (lt_irrefl _) ((h.trans hb).trans_lt hi)

lemma scaled_sq {r n : ℕ} {p b w t : ℝ}
    (hn : 0 < n) (hr : n ≤ r) (ht : 0 < t) (ts : t ≤ 1)
    (hb : 0 ≤ b) (bad : b^r * t < 1)
    (lower : |w|^n ≤ t) (upper : p^2 ≤ (b+1)*t^2) :
    (p*w/t)^2 ≤ |w| + w^2 := by
  have le : b^n * t ≤ 1 := by
    by_cases big : 1 ≤ b
    · exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ big hr) ht.le).trans bad.le
    · exact mul_le_one₀ (pow_le_one₀ hb (le_of_not_ge big)) ht.le ts
  have key : b * |w| ≤ 1 := by
    apply le_of_pow_le_pow_left₀ hn.ne' zero_le_one
    rw [one_pow,mul_pow]
    exact (mul_le_mul_of_nonneg_left lower (pow_nonneg hb _)).trans le
  have small := mul_le_mul_of_nonneg_right key (abs_nonneg w)
  rw [mul_assoc,← sq,sq_abs,one_mul] at small
  rw [div_pow,mul_pow,div_le_iff₀ (sq_pos_of_pos ht)]
  calc
    _ ≤ (b+1)*t^2*w^2 := mul_le_mul_of_nonneg_right upper (sq_nonneg _)
    _ = (b*w^2 + w^2)*t^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add_left small _) (sq_nonneg _)

lemma scaled_zero {ι : Type} {l : Filter ι} {t b w p : ι → ℝ} {r : ι → ℕ}
    (ht : Tendsto t l (𝓝[>] 0)) (hr : Tendsto r l atTop)
    (nonneg : ∀ᶠ i in l, 0 ≤ b i) (bad : ∀ᶠ i in l, b i ^ r i * t i < 1)
    (hw : Tendsto w l (𝓝 0)) (gain : ∃ n : ℕ, 0 < n ∧ ∀ᶠ i in l, |w i|^n ≤ t i)
    (upper : ∀ᶠ i in l, (p i)^2 ≤ (b i + 1)*(t i)^2) :
    Tendsto (fun i => p i * w i / t i) l (𝓝 0) := by
  obtain ⟨n,hn,hg⟩ := gain
  have h : Tendsto (fun i => |w i| + (w i)^2) l (𝓝 0) := by
    simpa using hw.abs.add (hw.pow 2)
  apply tendsto_zero_sq h
  filter_upwards [ht.eventually (Ioo_mem_nhdsGT zero_lt_one),
    hr.eventually (eventually_ge_atTop n),nonneg,bad,hg,upper] with i hi hi' hb hbad lo up
  exact scaled_sq hn hi' hi.1 hi.2.le hb hbad lo up

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

/-- Comparing a minimum with the original point controls both the
cost of the residual and the perturbed gradient. Here b = g(x)/t². -/
lemma comparison {r : ℕ} {t b u y g v w : ℝ}
    (hr : 1 ≤ r) (ht : 0 < t) (ht' : t ≤ 1) (_hb : 0 ≤ b)
    (bad : b^r*t < 1) (eq : b*t^2 = u) (ng : 0 ≤ g)
    (error : t^2 * (v-w) ≤ 1)
    (opt : (y-t)^2 + t^4*g + t^8*w ≤ t^4*u + t^8*v) :
    (y/t-1)^2 ≤ 2*t^2 ∧ g ≤ (b+1)*t^2 := by
  have e : (y-t)^2 + t^4*g ≤ t^4*((b+1)*t^2) := by
    rw [← eq] at opt
    linear_combination opt + t^6 * error
  have bnd : b*t ≤ 1 := by
    by_cases big : 1 ≤ b
    · exact (mul_le_mul_of_nonneg_right (le_self_pow₀ big (Nat.one_le_iff_ne_zero.mp hr)) ht.le).trans bad.le
    · exact mul_le_one₀ (le_of_not_ge big) ht.le ht'
  have ub : (b+1)*t^2 ≤ 2 := by
    have a := mul_le_mul_of_nonneg_right bnd ht.le
    have c := pow_le_one₀ (n := 2) ht.le ht'
    nlinarith
  constructor
  · rw [div_sub_one ht.ne',div_pow,div_le_iff₀ (sq_pos_of_pos ht)]
    have q := (le_add_of_nonneg_right (mul_nonneg (pow_nonneg ht.le 4) ng)).trans e
    apply (q.trans (mul_le_mul_of_nonneg_left ub (pow_nonneg ht.le 4))).trans
    exact le_of_eq (by ring)
  · apply le_of_mul_le_mul_left _ (pow_pos ht 4)
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans e

lemma small_penalty {E ι : Type} [TopologicalSpace E] {s : Set E} (hs : IsCompact s)
    {l : Filter ι} {t : ι → ℝ} (ht : Tendsto t l (𝓝 0)) (v : E → ℝ) (hv : Continuous v) :
    ∀ᶠ i in l, ∀ x ∈ s, ∀ y ∈ s, (t i)^2 * (v x - v y) ≤ 1 := by
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuousOn hv.continuousOn
  have h : Tendsto (fun i => (t i)^2 * (M+M)) l (𝓝 0) := by
    simpa using (ht.pow 2).mul_const (M+M)
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with i hi
  intro x hx y hy
  have hx' := (abs_le.mp (show |v x| ≤ M from hM _ hx)).2
  have hy' := (abs_le.mp (show |v y| ≤ M from hM _ hy)).1
  exact (mul_le_mul_of_nonneg_left (by linarith : v x-v y ≤ M+M) (sq_nonneg _)).trans hi.le

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

def linear (v : σ → ℝ) : Pol σ := ∑ i, C (v i) * X i

lemma pderiv_linear (v : σ → ℝ) (i : σ) : pderiv i (linear v) = C (v i) := by
  unfold linear
  rw [map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [pderiv_C_mul,pderiv_X_self,mul_one]
  · intro j _ ne
    rw [pderiv_C_mul,pderiv_X_of_ne ne,mul_zero]

def objective (f : Pol σ) (v : σ → ℝ) (s : ℝ) : Pol σ :=
  (f - C s)^2 + C (s^4) * energy f + C (s^8) * linear v

lemma objective_eval (f : Pol σ) (v x : σ → ℝ) (s : ℝ) :
    eval x (objective f v s) =
      (eval x f-s)^2 + s^4 * eval x (energy f) + s^8 * eval x (linear v) := by
  simp only [objective,map_add,map_sub,map_mul,map_pow,eval_C]

def critical (f : Pol σ) (i : σ) : Pol (Option σ) :=
  -(2 * (rename some f - X none) * rename some (pderiv i f)) -
    X none^4 * rename some (pderiv i (energy f))

lemma critical_eq (f : Pol σ) (v x : σ → ℝ) (s : ℝ)
    (m : IsLocalMin (fun y => eval y (objective f v s)) x) (i : σ) :
    eval (append s x) (critical f i) = s^8*v i := by
  have h := at_min _ m i
  simp only [objective,map_add] at h
  rw [pderiv_C_mul,pderiv_C_mul,pderiv_linear] at h
  simp only [pderiv_pow,map_sub,pderiv_C,
    sub_zero,map_pow,map_mul,eval_C,map_natCast] at h
  simp only [critical,map_sub,map_neg,map_mul,map_pow,eval_X,eval_rename,
    show append s x ∘ some = x from rfl,show append s x none = s from rfl,map_ofNat]
  norm_num at h
  linear_combination -h

lemma force_relations (f : Pol σ) :
    ∃ v : σ → ℝ, ∀ i : σ, ∃ P : Bi, P ≠ 0 ∧
      ∀ (s : ℝ) (x : σ → ℝ), IsLocalMin (fun y => eval y (objective f v s)) x →
        atPair s (x i) P = 0 := by
  obtain ⟨v,hv⟩ := select_perturbation (critical f)
  refine ⟨v,fun i => ?_⟩
  obtain ⟨P,hP,sol⟩ := hv i
  exact ⟨P,hP,fun s x m => sol s x (critical_eq f v x s m)⟩

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

namespace Arc
variable {ι K : Type} {l : Filter ι} {t : ι → ℝ}
  [Field K] [Algebra ℝ K] [Algebra (Polynomial ℝ) K]
variable (A : Arc l t K)

open scoped BigOperators

def coords (x : ι → σ → ℝ) : σ → K := fun j => A.g (fun i => x i j)

omit [Fintype σ] in
lemma evaluate (x : ι → σ → ℝ) (p : Pol σ) :
    A.g (fun i => eval (x i) p) = aeval (A.coords x) p := by
  have m_add (f h : ι → ℝ) : A.g (fun i => f i + h i) = A.g f + A.g h := map_add A.g f h
  have m_mul (f h : ι → ℝ) : A.g (fun i => f i * h i) = A.g f * A.g h := map_mul A.g f h
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C,aeval_C]
    exact A.g.commutes c
  | add p q hp hq => simp only [map_add,m_add,hp,hq]
  | mul_X p j hp => simp only [map_mul,m_mul,eval_X,aeval_X,hp,coords]

lemma vel_poly (x : σ → K) (f : Pol σ) :
    A.vel (aeval x f) = tangent x (fun j => A.vel (x j)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [aeval_C,vel_const,tan_const]
  | add p q hp hq => rw [map_add,vel_add,hp,hq,tan_add]
  | mul_X p j hp => rw [map_mul,vel_mul,hp,tan_mul,tan_X,aeval_X,add_comm]

omit [Fintype σ] in
include A in
lemma alg_poly (x : σ → K) (hx : ∀ j, IsAlgebraic (Polynomial ℝ) (x j)) (f : Pol σ) :
    IsAlgebraic (Polynomial ℝ) (aeval x f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C,← Polynomial.aeval_C (A.g t) c,← A.base]
    exact isAlgebraic_algebraMap _
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p j hp => rw [map_mul,aeval_X]; exact hp.mul (hx j)

omit [Fintype σ] in
lemma coords_alg {x : ι → σ → ℝ}
    (hx : ∀ j, ∃ P : Bi, P ≠ 0 ∧ ∀ᶠ i in l, atPair (t i) (x i j) P = 0) :
    ∀ j, IsAlgebraic (Polynomial ℝ) (A.coords x j) := by
  intro j
  obtain ⟨P,np,h⟩ := hx j
  refine ⟨P,np,?_⟩
  change A.pair (fun i => x i j) P = 0
  rw [← A.pair_eval,← map_zero A.g]
  exact (A.ker _ _).mpr h

omit [Fintype σ] in
lemma ratio_alg [FaithfulSMul (Polynomial ℝ) K] {x : ι → σ → ℝ} {F : ι → ℝ}
    (hx : ∀ j, IsAlgebraic (Polynomial ℝ) (A.coords x j)) (f : Pol σ)
    (e : ∀ᶠ i in l, t i * F i = eval (x i) f) :
    IsAlgebraic (Polynomial ℝ) (A.g F) := by
  have eq := (A.ker (t*F) _).mpr (show (t*F) =ᶠ[l] fun i => eval (x i) f from e)
  rw [map_mul,A.evaluate,mul_comm] at eq
  have hg : algebraMap (Polynomial ℝ) K Polynomial.X = A.g t := by
    rw [A.base,Polynomial.aeval_X]
  have nz : A.g t ≠ 0 := by
    rw [← hg]
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ..)).2 Polynomial.X_ne_zero
  rw [(eq_div_iff nz).mpr eq,div_eq_mul_inv,← hg]
  exact (A.alg_poly _ hx _).mul (isAlgebraic_algebraMap _).inv

lemma tangent_eq {x : ι → σ → ℝ} {F dF : ι → ℝ} {w : σ → ι → ℝ}
    (f : Pol σ) (e : ∀ᶠ i in l, t i * F i = eval (x i) f)
    (hd : A.g dF = A.vel (A.g F))
    (hw : ∀ j, A.g (w j) = A.vel (A.coords x j)) :
    ∀ᶠ i in l, F i + dF i = ∑ j, eval (x i) (pderiv j f) * w j i / t i := by
  have eq := (A.ker (t*F) _).mpr (show (t*F) =ᶠ[l] fun i => eval (x i) f from e)
  rw [map_mul,A.evaluate] at eq
  have derivative := congrArg A.vel eq
  rw [vel_mul,vel_t,← hd,vel_poly,tangent] at derivative
  let h (j : σ) (i : ι) := eval (x i) (pderiv j f) * w j i
  have left : A.g ((F+dF)*t) = A.g (∑ j, h j) := by
    rw [map_mul,map_add,map_sum]
    have q (j) : A.g (h j) = aeval (A.coords x) (pderiv j f) * A.vel (A.coords x j) := by
      change A.g ((fun i => eval (x i) (pderiv j f)) * w j) = _
      rw [map_mul,A.evaluate,hw]
    simp_rw [q]
    rw [← derivative]
    ring
  filter_upwards [(A.ker _ _).mp left,A.small.eventually self_mem_nhdsWithin] with i hi pos
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul,← div_eq_mul_inv,eq_div_iff (ne_of_gt pos)]
  rw [Finset.sum_apply] at hi
  exact hi

end Arc

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

namespace Arc
variable {ι K : Type} {l : Filter ι} {t : ι → ℝ}
  [Field K] [Algebra ℝ K] [Algebra (Polynomial ℝ) K]
variable (A : Arc l t K)

open scoped BigOperators

variable [FaithfulSMul (Polynomial ℝ) K] [l.NeBot]

include A in
/-- The left hand side of the tangent equation tends to one.
The right hand side tends to zero if the gradient estimate fails. -/
lemma no_bad {r : ι → ℕ} (hr : Tendsto r l atTop) (f : Pol σ)
    {b : ι → ℝ} (nonneg : ∀ᶠ i in l, 0 ≤ b i)
    (bad : ∀ᶠ i in l, b i ^ r i * t i < 1)
    {x : ι → σ → ℝ} {M : ℝ} (bound : ∀ i j, |x i j| < M)
    (relations : ∀ j, ∃ P : Bi, P ≠ 0 ∧ ∀ᶠ i in l, atPair (t i) (x i j) P = 0)
    (upper : ∀ᶠ i in l, eval (x i) (energy f) ≤ (b i + 1)*(t i)^2)
    {F : ι → ℝ} (hF : Tendsto F l (𝓝 1))
    (e : ∀ᶠ i in l, t i * F i = eval (x i) f) : False := by
  have alg := A.coords_alg (x := x) relations
  obtain ⟨dF,hd⟩ := A.onto (A.vel (A.g F))
  have Fb : ∀ᶠ i in l, |F i| < 2 := hF.abs.eventually (gt_mem_nhds (by norm_num))
  have limd := A.vel_small Fb (A.ratio_alg alg f e) hd
  choose w hw using fun j => A.onto (A.vel (A.coords x j))
  have eq := A.tangent_eq f e hd hw
  have part (j : σ) : Tendsto (fun i => eval (x i) (pderiv j f) * w j i / t i) l (𝓝 0) := by
    have hj : ∀ᶠ i in l, |x i j| < M := Eventually.of_forall fun i => bound i j
    exact scaled_zero A.small hr nonneg bad
      (A.vel_small hj (alg j) (hw j)) (A.gain hj (alg j) (hw j))
      (upper.mono fun i hi => (energy_ge f (x i) j).trans hi)
  have rhs : Tendsto (fun i => ∑ j, eval (x i) (pderiv j f) * w j i / t i) l (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ fun j _ => part j)
  have lhs : Tendsto (fun i => F i + dF i) l (𝓝 1) := by simpa using hF.add limd
  exact one_ne_zero (tendsto_nhds_unique (lhs.congr' eq) rhs)

end Arc

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

variable {ι : Type} {l : Filter ι} {t : ι → ℝ}

lemma eventually_inside {S : Set (σ → ℝ)} (hs : IsCompact S)
    (f : Pol σ) (inside : ∀ y ∈ S, eval y f = 0 → y ∈ interior S)
    {x : ι → σ → ℝ} (hx : ∀ i, x i ∈ S) (lim : Tendsto (fun i => eval (x i) f) l (𝓝 0)) :
    ∀ᶠ i in l, S ∈ 𝓝 (x i) := by
  have cl := ((hs.diff (isOpen_interior (s := S))).image (smooth_poly f).continuous).isClosed
  have ne : (0:ℝ) ∈ ((fun y => eval y f) '' (S \ interior S))ᶜ := by
    rintro ⟨y,⟨hy,ho⟩,he⟩
    exact ho (inside y hy he)
  filter_upwards [lim.eventually (cl.isOpen_compl.mem_nhds ne)] with i hi
  apply mem_interior_iff_mem_nhds.mp
  by_contra hn
  exact hi ⟨_,⟨hx i,hn⟩,rfl⟩

lemma move_to_curve {S : Set (σ → ℝ)} (hs : IsCompact S)
    (f : Pol σ) (inside : ∀ y ∈ S, eval y f = 0 → y ∈ interior S)
    {z : ι → σ → ℝ} (hz : ∀ i, z i ∈ S) (hz' : ∀ i, t i = eval (z i) f)
    {r : ι → ℕ} (hr : Tendsto r l atTop) (ht : Tendsto t l (𝓝[>] 0))
    {b : ι → ℝ} (hb : ∀ᶠ i in l, 0 ≤ b i)
    (beq : ∀ᶠ i in l, b i * (t i)^2 = eval (z i) (energy f))
    (bad : ∀ᶠ i in l, b i ^ r i * t i < 1) :
    ∃ (x : ι → σ → ℝ) (M : ℝ) (F : ι → ℝ),
      (∀ i j, |x i j| < M) ∧
      (∀ j, ∃ P : Bi, P ≠ 0 ∧ ∀ᶠ i in l, atPair (t i) (x i j) P = 0) ∧
      (∀ᶠ i in l, eval (x i) (energy f) ≤ (b i + 1)*(t i)^2) ∧
      Tendsto F l (𝓝 1) ∧ (∀ᶠ i in l, t i * F i = eval (x i) f) := by
  obtain ⟨v,hv⟩ := force_relations f
  choose x hx best using fun i => hs.exists_isMinOn (show S.Nonempty from ⟨_,hz i⟩)
    (smooth_poly (objective f v (t i))).continuous.continuousOn
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn (continuousOn_id' (s := S))
  let F (i : ι) := eval (x i) f / t i
  have tt := ht.mono_right nhdsWithin_le_nhds
  have small := small_penalty hs tt _ (smooth_poly (linear v)).continuous
  have cmp : ∀ᶠ i in l, (F i - 1)^2 ≤ 2*(t i)^2 ∧
      eval (x i) (energy f) ≤ (b i + 1)*(t i)^2 := by
    filter_upwards [small,hb,beq,bad,hr.eventually (eventually_ge_atTop 1),
      ht.eventually (Ioo_mem_nhdsGT zero_lt_one)] with i h hi e o ni ti
    have hbest : eval (x i) (objective f v (t i)) ≤ eval (z i) (objective f v (t i)) :=
      best i (hz i)
    rw [objective_eval,objective_eval,← hz' i,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add] at hbest
    exact comparison ni ti.1 ti.2.le hi o e (energy_nonneg f _) (h _ (hz i) _ (hx i)) hbest
  have hF : Tendsto F l (𝓝 1) := by
    have lim : Tendsto (fun i => 2*(t i)^2) l (𝓝 0) := by simpa using (tt.pow 2).const_mul 2
    have diff : Tendsto (fun i => F i-1) l (𝓝 0) := tendsto_zero_sq lim (cmp.mono fun _ h => h.1)
    simpa using diff.add_const 1
  have eq : ∀ᶠ i in l, t i * F i = eval (x i) f := by
    filter_upwards [ht.eventually self_mem_nhdsWithin] with i hi
    exact mul_div_cancel₀ _ (ne_of_gt hi)
  have lim : Tendsto (fun i => eval (x i) f) l (𝓝 0) := by
    have q : Tendsto (fun i => t i * F i) l (𝓝 0) := by simpa using tt.mul hF
    exact q.congr' eq
  have int := eventually_inside hs f inside hx lim
  refine ⟨x,B+1,F,?_,?_,cmp.mono fun _ h => h.2,hF,eq⟩
  · intro i j
    have h := (norm_le_pi_norm (x i) j).trans (hB _ (hx i))
    exact h.trans_lt (lt_add_one B)
  · intro j
    obtain ⟨P,hn,kill⟩ := hv j
    exact ⟨P,hn,int.mono fun i hi => kill _ _ ((best i).isLocalMin hi)⟩

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

/-- A power form of the polynomial gradient inequality on a compact
set with no boundary zeros. Equivalently, with g the squared length
of the gradient, g^(n) ≥ f^(2n−1) for small positive f. -/
theorem polynomial_gradient {S : Set (σ → ℝ)} (hs : IsCompact S)
    (f : Pol σ) (inside : ∀ y ∈ S, eval y f = 0 → y ∈ interior S) :
    ∃ n : ℕ, 0 < n ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ S, 0 < eval x f → eval x f < ε →
        1 ≤ (eval x (energy f) / (eval x f)^2)^n * eval x f := by
  by_contra! h
  choose z hz pos lt bad using fun i : ℕ =>
    h (i+1) (Nat.succ_pos _) (1/((i:ℝ)+1)) (by positivity)
  let t (i : ℕ) := eval (z i) f
  let b (i : ℕ) := eval (z i) (energy f) / (t i)^2
  let r : ℕ → ℕ := fun i => i+1
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let l := (u : Filter ℕ)
  have le : l ≤ atTop := Ultrafilter.of_le _
  have tt : Tendsto t atTop (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun i => (pos i).le) (fun i => (lt i).le)
  have ht : Tendsto t l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tt.mono_left le,Eventually.of_forall pos⟩
  have hr : Tendsto r l atTop := (tendsto_add_atTop_nat 1).mono_left le
  have hb : ∀ᶠ i in l, 0 ≤ b i :=
    Eventually.of_forall fun _ => div_nonneg (energy_nonneg f _) (sq_nonneg _)
  have eq : ∀ᶠ i in l, b i*(t i)^2 = eval (z i) (energy f) :=
    Eventually.of_forall fun i => div_mul_cancel₀ _ (pow_ne_zero _ (pos i).ne')
  have fail : ∀ᶠ i in l, b i ^ r i * t i < 1 := Eventually.of_forall bad
  obtain ⟨x,M,F,bound,rels,upper,lim,prod⟩ :=
    move_to_curve hs f inside hz (fun _ => rfl) hr ht hb eq fail
  obtain ⟨K,k,al,ap,fa,⟨A⟩⟩ := makeArc u ht
  exact A.no_bad hr f hb fail bound rels upper lim prod

end
end TameCurve

namespace TameCurve
open Filter Set
open scoped Topology
noncomputable section

/-- A continuous descent scheme retracts onto its fixed points when
a nonnegative potential controls path length and vanishes at every
fixed point. No uniform rate of convergence is needed. -/
lemma descent_limit {E : Type} [MetricSpace E] [CompleteSpace E]
    (F : E → E) (V : E → ℝ) (hF : Continuous F) (hV : Continuous V)
    (nonneg : ∀ x, 0 ≤ V x)
    (decr : ∀ x, dist x (F x) ≤ V x - V (F x))
    (zero : ∀ x, F x = x → V x = 0) :
    ∃ R : E → E, Continuous R ∧ (∀ x, F (R x) = R x) ∧ ∀ x, F x = x → R x = x := by
  let a (x : E) (n : ℕ) := F^[n] x
  have step (x n) : a x (n+1) = F (a x n) := Function.iterate_succ_apply' _ _ _
  have along (x : E) (n m : ℕ) (h : n ≤ m) :
      dist (a x n) (a x m) ≤ V (a x n) - V (a x m) := by
    induction m, h using Nat.le_induction with
    | base => simp
    | succ m _ ih =>
      rw [step]
      exact (dist_triangle _ (a x m) _).trans (by linarith [decr (a x m)])
  have converges (x : E) : ∃ y, Tendsto (a x) atTop (𝓝 y) := by
    let d (n : ℕ) := V (a x n)
    have anti : Antitone d := fun n m h =>
      sub_nonneg.mp (dist_nonneg.trans (along x n m h))
    have lo : BddBelow (range d) := ⟨0,by rintro _ ⟨n,rfl⟩; exact nonneg _⟩
    have lim := tendsto_atTop_ciInf anti lo
    apply cauchySeq_tendsto_of_complete
    apply cauchySeq_of_le_tendsto_0' (fun n => d n - ⨅ i, d i)
    · intro n m h
      exact (along x n m h).trans (sub_le_sub_left (ciInf_le lo m) _)
    · simpa using lim.sub_const (⨅ i, d i)
  choose R lim using converges
  have fix (x : E) : F (R x) = R x := by
    have h := (hF.tendsto _).comp (lim x)
    have h' : Tendsto (fun n => F (a x n)) atTop (𝓝 (R x)) := by
      simpa only [Function.comp_def,step] using (lim x).comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique h h'
  have bound (x : E) (n : ℕ) : dist (a x n) (R x) ≤ V (a x n) := by
    apply le_of_tendsto (tendsto_const_nhds.dist (lim x))
    filter_upwards [eventually_ge_atTop n] with m h
    exact (along x n _ h).trans (sub_le_self _ (nonneg _))
  refine ⟨R,?_,fix,?_⟩
  · refine continuous_iff_continuousAt.mpr fun x => ?_
    apply Metric.tendsto_nhds.mpr
    intro ε e
    have q := (hV.tendsto _).comp (lim x)
    rw [zero _ (fix x)] at q
    obtain ⟨n,h⟩ := (q.eventually (gt_mem_nhds (by linarith : 0 < ε/3))).exists
    change V (a x n) < ε/3 at h
    have c : Continuous (fun z => a z n) := hF.iterate n
    filter_upwards [((hV.comp c).tendsto x).eventually (gt_mem_nhds h),
      (c.tendsto x).eventually (Metric.ball_mem_nhds _ (by linarith : 0 < ε/3))] with y hy hm
    change V (a y n) < ε/3 at hy
    change dist (a y n) (a x n) < ε/3 at hm
    have yb := (bound y n).trans_lt hy
    rw [dist_comm] at yb
    exact (dist_triangle4 (R y) (a y n) (a x n) (R x)).trans_lt
      (by linarith [(bound x n).trans_lt h])
  · intro x hx
    have h := bound x 0
    change dist x (R x) ≤ V x at h
    rw [zero x hx] at h
    exact (dist_eq_zero.mp (le_antisymm h dist_nonneg)).symm

end
end TameCurve

namespace TameCurve
open Filter Set
open scoped Topology
noncomputable section

def NeighbourhoodRetract {E : Type} [TopologicalSpace E] (Z : Set E) :=
  ∃ (U : Set E) (R : E → E), IsOpen U ∧ Z ⊆ U ∧ ContinuousOn R U ∧ MapsTo R U Z ∧
    ∀ x ∈ Z, R x = x

lemma descent_on {E : Type} [MetricSpace E] {K Z : Set E} (compact : IsCompact K)
    (start : Z ⊆ interior K) (F : E → E) (V : E → ℝ)
    (hF : Continuous F) (hV : Continuous V) (step : MapsTo F K K)
    (nonneg : ∀ x ∈ K, 0 ≤ V x) (decr : ∀ x ∈ K, dist x (F x) ≤ V x - V (F x))
    (stop : ∀ x ∈ K, F x = x → x ∈ Z) (zero : ∀ x ∈ Z, V x = 0) :
    NeighbourhoodRetract Z := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp compact
  let g : K → K := fun x => ⟨F x,step x.property⟩
  have hg : Continuous g := (hF.comp continuous_subtype_val).subtype_mk _
  have stop' (x : K) (e : g x = x) : x.val ∈ Z := stop _ x.property (congrArg Subtype.val e)
  obtain ⟨r,hr,hrfix,hrid⟩ := descent_limit g (fun x => V x.val) hg
    (hV.comp continuous_subtype_val) (fun x => nonneg _ x.property)
    (fun x => decr _ x.property) (fun x h => zero _ (stop' x h))
  let R : E → E := fun x => if h : x ∈ K then (r ⟨x,h⟩).val else x
  have hit (x) (h : x ∈ K) : R x = (r ⟨x,h⟩).val := dif_pos h
  have cr : ContinuousOn R K := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have eq : K.domRestrict R = fun x => (r x).val := funext fun x => hit _ x.property
    rw [eq]
    exact continuous_subtype_val.comp hr
  refine ⟨interior K,R,isOpen_interior,start,cr.mono interior_subset,?_,?_⟩
  · intro x h
    rw [hit _ (interior_subset h)]
    exact stop' _ (hrfix _)
  · intro x hx
    have hk := interior_subset (start hx)
    have d := decr _ hk
    rw [zero _ hx] at d
    have a : F x = x := (dist_eq_zero.mp (le_antisymm
      (d.trans (by linarith [nonneg _ (step hk)])) dist_nonneg)).symm
    have fix : g ⟨x,hk⟩ = ⟨x,hk⟩ := Subtype.ext a
    rw [hit x hk,hrid _ fix]

end
end TameCurve

namespace TameCurve
open Filter Set
open scoped Topology
noncomputable section

/-- Find a compact region at distance one from the zero set on
the outside, then shrink the sublevel to leave room for one step. -/
lemma compact_core {E : Type} [NormedAddCommGroup E] [ProperSpace E]
    {f : E → ℝ} (hf : Continuous f) (nn : ∀ x, 0 ≤ f x)
    (compact : IsCompact {x | f x = 0}) :
    ∃ S : Set E, IsCompact S ∧ {x | f x = 0} ⊆ interior S ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧
        ∀ x ∈ S, f x ≤ δ → ∀ y, ‖y-x‖ ≤ 1 → y ∈ S := by
  obtain ⟨B,bound⟩ := compact.exists_bound_of_continuousOn
    (continuousOn_id' (s := {x | f x = 0}))
  let S := Metric.closedBall (0:E) (B+2)
  let V := Metric.ball (0:E) (B+1)
  have hs : IsCompact S := isCompact_closedBall _ _
  have hv : IsOpen V := Metric.isOpen_ball
  have start : {x | f x = 0} ⊆ V := by
    intro x hx
    simp only [V,Metric.mem_ball,dist_zero_right]
    exact (bound _ hx).trans_lt (lt_add_one _)
  have sub : V ⊆ S := by
    intro x hx
    exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hx).le.trans (by linarith))
  refine ⟨S,hs,start.trans (interior_maximal sub hv),?_⟩
  intro ε he
  have cl := ((hs.diff hv).image hf).isClosed
  have ne : (0:ℝ) ∈ (f '' (S \ V))ᶜ := by
    rintro ⟨x,⟨_,ho⟩,eq⟩
    exact ho (start eq)
  obtain ⟨d,hd,out⟩ := Metric.mem_nhds_iff.mp (cl.isOpen_compl.mem_nhds ne)
  refine ⟨min (d/2) (ε/2),by positivity,(min_le_right _ _).trans_lt (by linarith),?_⟩
  intro x hx le y hy
  have xin : x ∈ V := by
    by_contra bad
    have small : f x ∈ Metric.ball (0:ℝ) d := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (nn x)]
      exact (le.trans (min_le_left _ _)).trans_lt (by linarith)
    exact out small ⟨_,⟨hx,bad⟩,rfl⟩
  simp only [V,Metric.mem_ball,dist_zero_right] at xin
  simp only [S,Metric.mem_closedBall,dist_zero_right]
  have a := norm_add_le (y-x) x
  rw [sub_add_cancel] at a
  linarith

lemma sublevel_start {E : Type} [TopologicalSpace E] {f : E → ℝ} (hf : Continuous f)
    {S : Set E} (hs : {x | f x = 0} ⊆ interior S) {δ : ℝ} (hd : 0 < δ) :
    {x | f x = 0} ⊆ interior (S ∩ {x | f x ≤ δ}) := by
  intro x hx
  rw [interior_inter]
  refine ⟨hs hx,mem_interior_iff_mem_nhds.mpr ?_⟩
  exact (hf.tendsto x).eventually (ge_mem_nhds (lt_of_eq_of_lt (show f x = 0 from hx) hd))

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

/-- Elementary uniform Taylor estimate between any two points of
a compact set. The proof simultaneously bounds first differences. -/
lemma compact_taylor {S : Set (σ → ℝ)} (hs : IsCompact S) (f : Pol σ) :
    ∃ L Q : ℝ, 0 ≤ L ∧ 0 ≤ Q ∧
      ∀ x ∈ S, ∀ y ∈ S, |eval y f - eval x f| ≤ L * ‖y-x‖ ∧
        |eval y f - eval x f - tangent x (y-x) f| ≤ Q * ‖y-x‖^2 := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,0,le_rfl,le_rfl,?_⟩
    intro x _ y _
    simp [tan_const]
  | add p q hp hq =>
    obtain ⟨L,Q,hl,hu,bp⟩ := hp
    obtain ⟨M,R,hm,hr,bq⟩ := hq
    refine ⟨L+M,Q+R,add_nonneg hl hm,add_nonneg hu hr,?_⟩
    intro x hx y hy
    obtain ⟨a,b⟩ := bp x hx y hy
    obtain ⟨c,d⟩ := bq x hx y hy
    rw [map_add,map_add,tan_add,add_sub_add_comm,add_sub_add_comm,add_mul,add_mul]
    exact ⟨(abs_add_le _ _).trans (add_le_add a c),(abs_add_le _ _).trans (add_le_add b d)⟩
  | mul_X p i hp =>
    obtain ⟨L,Q,hl,hu,bp⟩ := hp
    obtain ⟨M,hm⟩ := hs.exists_bound_of_continuousOn (smooth_poly p).continuous.continuousOn
    obtain ⟨B,hb⟩ := hs.exists_bound_of_continuousOn (continuous_apply i).continuousOn
    refine ⟨L*|B|+|M|,Q*|B|+L,by positivity,by positivity,?_⟩
    intro x hx y hy
    obtain ⟨a,b⟩ := bp x hx y hy
    have c : |x i| ≤ |B| := (show |x i| ≤ B from hb x hx).trans (le_abs_self _)
    have d : |eval y p| ≤ |M| := (show |eval y p| ≤ M from hm y hy).trans (le_abs_self _)
    have e : |y i - x i| ≤ ‖y-x‖ := norm_le_pi_norm (y-x) i
    have z : eval y (p * X i) - eval x (p * X i) =
        (eval y p - eval x p) * x i + eval y p * (y i - x i) := by
      rw [map_mul,map_mul,eval_X,eval_X]
      ring
    have r : eval y (p * X i) - eval x (p * X i) - tangent x (y-x) (p * X i) =
        (eval y p - eval x p - tangent x (y-x) p)*x i +
          (eval y p-eval x p)*(y i-x i) := by
      rw [z,tan_mul,tan_X,aeval_X,Pi.sub_apply,aeval_eq_eval]
      ring
    constructor
    · rw [z]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      exact (add_le_add (mul_le_mul a c (abs_nonneg _) (by positivity))
        (mul_le_mul d e (abs_nonneg _) (by positivity))).trans_eq (by ring)
    · rw [r]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      exact (add_le_add (mul_le_mul b c (abs_nonneg _) (by positivity))
        (mul_le_mul a e (abs_nonneg _) (by positivity))).trans_eq (by ring)

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

def downhill (f : Pol σ) (x : σ → ℝ) (i : σ) := -eval x (pderiv i f)

lemma downhill_cont (f : Pol σ) : Continuous (downhill f) := by
  exact continuous_pi fun i => (smooth_poly (pderiv i f)).continuous.neg

lemma downhill_norm (f : Pol σ) (x : σ → ℝ) :
    ‖downhill f x‖^2 ≤ eval x (energy f) := by
  have le : ‖downhill f x‖ ≤ Real.sqrt (eval x (energy f)) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro j
    apply Real.le_sqrt_of_sq_le
    rw [downhill,norm_neg,Real.norm_eq_abs,sq_abs]
    exact energy_ge f x j
  exact (pow_le_pow_left₀ (norm_nonneg _) le 2).trans_eq (Real.sq_sqrt (energy_nonneg f x))

def update (f : Pol σ) (s : ℝ) (x : σ → ℝ) := x + s • downhill f x

lemma update_cont (f : Pol σ) (s : ℝ) : Continuous (update f s) :=
  continuous_id.add ((downhill_cont f).const_smul s)

lemma update_len (f : Pol σ) {s : ℝ} (hs : 0 < s) (x : σ → ℝ) :
    ‖update f s x - x‖ = s * ‖downhill f x‖ := by
  rw [update,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hs]

lemma update_cost (f : Pol σ) (s : ℝ) (x : σ → ℝ) :
    tangent x (update f s x - x) f = -(s * eval x (energy f)) := by
  rw [update,add_sub_cancel_left,tangent,energy_eval,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.smul_apply,downhill,aeval_eq_eval,smul_eq_mul]
  ring

/-- Take one common step small enough for all starting points in S.
When the endpoint also belongs to S the Taylor bound applies. -/
lemma step_size {S : Set (σ → ℝ)} (hs : IsCompact S) (f : Pol σ) :
    ∃ s : ℝ, 0 < s ∧ ∀ x ∈ S, ‖update f s x - x‖ ≤ 1 ∧
      (update f s x ∈ S → s * eval x (energy f) ≤ 2*(eval x f - eval (update f s x) f)) := by
  obtain ⟨_,Q,_,hq,err⟩ := compact_taylor hs f
  obtain ⟨B,bound⟩ := hs.exists_bound_of_continuousOn (downhill_cont f).continuousOn
  let s := 1/(1+|B|+2*Q)
  have h : 0 < s := by unfold s; positivity
  have sml : 2*Q*s ≤ 1 := by
    unfold s
    rw [mul_one_div,div_le_iff₀ (by positivity)]
    linarith [abs_nonneg B]
  refine ⟨s,h,fun x hx => ⟨?_,?_⟩⟩
  · rw [update_len f h]
    apply (mul_le_mul_of_nonneg_left (bound x hx) h.le).trans
    unfold s
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith [le_abs_self B]
  · intro hy
    have e := (abs_le.mp (err x hx _ hy).2).2
    rw [update_cost,update_len f h,mul_pow] at e
    have a := downhill_norm f x
    have b := energy_nonneg f x
    linear_combination 2 * e + 2 * Q * s^2 * a + s * eval x (energy f) * sml

end
end TameCurve

namespace TameCurve
open Filter Set
open scoped Topology
noncomputable section

def radius (n : ℕ) (y : ℝ) := y ^ (((2*n : ℕ) : ℝ)⁻¹)

def budget (n : ℕ) (y : ℝ) := 2 * ((2*n : ℕ) : ℝ) * radius n y

lemma budget_cont (n : ℕ) : Continuous (budget n) := by
  exact continuous_const.mul (Real.continuous_rpow_const (by positivity))

lemma budget_nonneg (n : ℕ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ budget n y := by
  unfold budget radius
  positivity

lemma budget_zero {n : ℕ} (hn : 0 < n) : budget n 0 = 0 := by
  have h : 0 < (((2*n : ℕ) : ℝ)⁻¹) := by positivity
  rw [budget,radius,Real.zero_rpow h.ne',mul_zero]

lemma radius_pow {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : 0 ≤ y) :
    (radius n y)^(2*n) = y := Real.rpow_inv_natCast_pow hy (by positivity)

lemma power_drop {A B : ℝ} (b : 0 ≤ B) (h : B ≤ A) (m : ℕ) :
    (A^m-B^m)*A ≤ (m:ℝ)*(A-B)*A^m := by
  have a := b.trans h
  induction m with
  | zero => simp
  | succ m ih =>
    have e := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ b h m)
      (mul_nonneg (sub_nonneg.mpr h) a)
    rw [pow_succ,pow_succ,Nat.cast_succ]
    linear_combination A * ih + e

lemma reach {n : ℕ} (hn : 0 < n) {y g w : ℝ}
    (hy : 0 < y) (hg : 0 ≤ g) (hw : w^2 ≤ g)
    (grad : 1 ≤ (g/y^2)^n * y) :
    w*y ≤ radius n y * g := by
  have sq : y^2 ≤ (radius n y)^2 * g := by
    apply le_of_pow_le_pow_left₀ hn.ne' (mul_nonneg (sq_nonneg _) hg)
    rw [mul_pow,← pow_mul (radius n y),radius_pow hn hy.le,mul_comm y]
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul] at grad
    exact grad
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide)
    (mul_nonneg (show 0 ≤ radius n y from Real.rpow_nonneg hy.le _) hg)
  rw [mul_pow,mul_pow]
  exact (mul_le_mul hw sq (sq_nonneg _) hg).trans_eq (by ring)

/-- The same fixed step controls both descent and distance. -/
lemma budget_drop {n : ℕ} (hn : 0 < n) {y z g w s : ℝ}
    (hs : 0 < s) (hy : 0 ≤ y) (hz : 0 ≤ z) (hg : 0 ≤ g) (hw : w^2 ≤ g)
    (grad : 0 < y → 1 ≤ (g/y^2)^n * y)
    (drop : s*g ≤ 2*(y-z)) :
    s*w ≤ budget n y - budget n z := by
  have h : z ≤ y := by linarith [mul_nonneg hs.le hg]
  rcases hy.eq_or_lt with e | pos
  · have z0 := hz.antisymm (h.trans e.ge)
    have g0 : g = 0 := by
      apply le_antisymm _ hg
      apply le_of_mul_le_mul_left _ hs
      linarith
    have w0 : w = 0 := by nlinarith
    rw [← e,← z0,w0,mul_zero,sub_self]
  have ab : radius n z ≤ radius n y := Real.rpow_le_rpow hz h (by positivity)
  have d := power_drop (show 0 ≤ radius n z from Real.rpow_nonneg hz _) ab (2*n)
  rw [radius_pow hn hz,radius_pow hn hy] at d
  have a : 0 ≤ radius n y := Real.rpow_nonneg hy _
  apply le_of_mul_le_mul_right _ pos
  unfold budget
  linear_combination s * reach hn pos hg hw (grad pos) + radius n y * drop + 2*d

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

/-- Neighbourhood retraction of any compact zero locus of a
nonnegative real polynomial in finitely many real coordinates. -/
theorem polynomial_retract (f : Pol σ) (nn : ∀ x, 0 ≤ eval x f)
    (compact : IsCompact {x | eval x f = 0}) :
    NeighbourhoodRetract {x | eval x f = 0} := by
  have cf := (smooth_poly f).continuous
  obtain ⟨S,hs,start,room⟩ := compact_core cf nn compact
  obtain ⟨n,hn,ε,he,grad⟩ := polynomial_gradient hs f (fun _ _ h => start h)
  obtain ⟨δ,hd,de,inner⟩ := room ε he
  obtain ⟨s,h,step⟩ := step_size hs f
  let K := S ∩ {x | eval x f ≤ δ}
  have hk : IsCompact K := hs.inter_right (isClosed_le cf continuous_const)
  have loss (x : σ → ℝ) (hx : x ∈ K) : update f s x ∈ K ∧
      s * eval x (energy f) ≤ 2*(eval x f - eval (update f s x) f) := by
    have hy := inner x hx.1 hx.2 (update f s x) (step x hx.1).1
    have e := (step x hx.1).2 hy
    have le : eval x f ≤ δ := hx.2
    exact ⟨⟨hy,by show eval (update f s x) f ≤ δ; linarith [mul_nonneg h.le (energy_nonneg f x)]⟩,e⟩
  have power (x) (hx : x ∈ K) (pos : 0 < eval x f) :
      1 ≤ (eval x (energy f) / (eval x f)^2)^n * eval x f :=
    grad x hx.1 pos (lt_of_le_of_lt hx.2 de)
  refine descent_on hk (sublevel_start cf start hd) (update f s) (fun x => budget n (eval x f))
    (update_cont f s) ((budget_cont n).comp cf) (fun x hx => (loss x hx).1)
    (fun x _ => budget_nonneg _ (nn x)) ?_ ?_ ?_
  · intro x hx
    rw [dist_comm,dist_eq_norm,update_len f h]
    exact budget_drop hn h (nn _) (nn _) (energy_nonneg _ _) (downhill_norm _ _)
      (power x hx) (loss x hx).2
  · intro x hx fixed
    have d := (loss x hx).2
    rw [fixed,sub_self,mul_zero] at d
    have g0 : eval x (energy f) = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right d h) (energy_nonneg _ _)
    change eval x f = 0
    by_contra ne
    have p := power x hx (lt_of_le_of_ne (nn x) (Ne.symm ne))
    rw [g0,zero_div,zero_pow hn.ne',zero_mul] at p
    exact zero_lt_one.not_ge p
  · intro x hx
    change eval x f = 0 at hx
    rw [hx,budget_zero hn]

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

/-- The real ideal of all polynomials vanishing on Z. -/
def vanishes (Z : Set (σ → ℝ)) : Ideal (Pol σ) :=
  ⨅ z : Z, RingHom.ker (eval z.val)

omit [Fintype σ] in
lemma mem_vanishes {Z : Set (σ → ℝ)} {p : Pol σ} :
    p ∈ vanishes Z ↔ ∀ z ∈ Z, eval z p = 0 := by
  simp only [vanishes,Ideal.mem_iInf,RingHom.mem_ker,Subtype.forall]

/-- Real polynomial separation suffices. A finite set of generators
is combined into one nonnegative polynomial. -/
lemma algebraic_retract {Z : Set (σ → ℝ)} (compact : IsCompact Z)
    (sep : ∀ x, (∀ p ∈ vanishes Z, eval x p = 0) → x ∈ Z) :
    NeighbourhoodRetract Z := by
  classical
  obtain ⟨s,hs⟩ := (vanishes Z).fg_of_isNoetherianRing
  let f := ∑ p ∈ s, p^2
  have e (x) : eval x f = ∑ p ∈ s, (eval x p)^2 := by
    simp only [f,map_sum,map_pow]
  have he : Z = {x | eval x f = 0} := by
    ext x
    rw [mem_ofPred_eq,e]
    constructor
    · intro hx
      refine Finset.sum_eq_zero fun p hp => ?_
      have h : p ∈ vanishes Z := hs ▸ Ideal.subset_span (show p ∈ (s : Set (Pol σ)) from hp)
      rw [mem_vanishes.mp h x hx,sq,zero_mul]
    · intro h
      have zero := (Finset.sum_eq_zero_iff_of_nonneg
        (fun p _ => sq_nonneg (eval x p))).mp h
      have sub : vanishes Z ≤ RingHom.ker (eval x) := by
        rw [← hs]
        apply Ideal.span_le.mpr
        intro p hp
        exact sq_eq_zero_iff.mp (zero p hp)
      exact sep x (fun p hp => sub hp)
  rw [he] at compact ⊢
  exact polynomial_retract f (fun x => by
    rw [e]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _) compact

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} 

def RealPoly (f : (σ → ℝ) → ℝ) : Prop := ∃ p : Pol σ, ∀ x, eval x p = f x

def ComplexPoly (f : (σ → ℝ) → ℂ) : Prop :=
  RealPoly (fun x => (f x).re) ∧ RealPoly (fun x => (f x).im)

namespace RealPoly

lemma const (c : ℝ) : RealPoly (σ := σ) (fun _ => c) := ⟨C c,fun _ => eval_C c⟩

lemma coord (i : σ) : RealPoly (fun x => x i) := ⟨X i,fun _ => eval_X _⟩

variable {f g : (σ → ℝ) → ℝ}

lemma add (h : RealPoly f) (k : RealPoly g) : RealPoly (fun x => f x + g x) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p+q,fun x => by rw [map_add,hp,hq]⟩

lemma sub (h : RealPoly f) (k : RealPoly g) : RealPoly (fun x => f x - g x) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p-q,fun x => by rw [map_sub,hp,hq]⟩

lemma mul (h : RealPoly f) (k : RealPoly g) : RealPoly (fun x => f x * g x) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p*q,fun x => by rw [map_mul,hp,hq]⟩

lemma neg (h : RealPoly f) : RealPoly (fun x => -f x) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨-p,fun x => by rw [map_neg,hp]⟩

end RealPoly

namespace ComplexPoly
variable {f g : (σ → ℝ) → ℂ}

lemma const (c : ℂ) : ComplexPoly (σ := σ) (fun _ => c) :=
  ⟨RealPoly.const c.re,RealPoly.const c.im⟩

lemma add (h : ComplexPoly f) (k : ComplexPoly g) : ComplexPoly (fun x => f x + g x) :=
  ⟨h.1.add k.1,h.2.add k.2⟩

lemma sub (h : ComplexPoly f) (k : ComplexPoly g) : ComplexPoly (fun x => f x - g x) :=
  ⟨h.1.sub k.1,h.2.sub k.2⟩

lemma conj (h : ComplexPoly f) : ComplexPoly (fun x => star (f x)) :=
  ⟨h.1,h.2.neg⟩

lemma mul (h : ComplexPoly f) (k : ComplexPoly g) : ComplexPoly (fun x => f x * g x) :=
  ⟨(h.1.mul k.1).sub (h.2.mul k.2),(h.1.mul k.2).add (h.2.mul k.1)⟩

lemma sum {ι : Type} [Fintype ι] {f : ι → (σ → ℝ) → ℂ} (h : ∀ i, ComplexPoly (f i)) :
    ComplexPoly (fun x => ∑ i, f i x) := by
  classical
  suffices ∀ s : Finset ι, ComplexPoly (fun x => ∑ i ∈ s, f i x) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma compose {ι : Type} {z : (σ → ℝ) → ι → ℂ}
    (h : ∀ i, ComplexPoly (fun x => z x i)) (p : MvPolynomial ι ℂ) :
    ComplexPoly (fun x => eval (z x) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,eval_X]; exact hp.mul (h i)
end ComplexPoly

/-- Real coordinates for all complex entries, independently. -/
def flatten (z : σ → ℂ) : σ ⊕ σ → ℝ :=
  Sum.elim (fun i => (z i).re) (fun i => (z i).im)

def unpack (x : σ ⊕ σ → ℝ) (i : σ) : ℂ := ⟨x (.inl i),x (.inr i)⟩

@[simp] lemma unpack_flatten (z : σ → ℂ) : unpack (flatten z) = z := rfl

@[simp] lemma flatten_unpack (x : σ ⊕ σ → ℝ) : flatten (unpack x) = x := by
  funext i
  cases i <;> rfl

lemma unpack_poly (i : σ) : ComplexPoly (fun x => unpack x i) :=
  ⟨RealPoly.coord (σ := σ ⊕ σ) (.inl i),RealPoly.coord (σ := σ ⊕ σ) (.inr i)⟩

lemma flatten_cont : Continuous (flatten (σ := σ)) := by
  apply continuous_pi
  rintro (i|i)
  · exact Complex.continuous_re.comp (continuous_apply i)
  · exact Complex.continuous_im.comp (continuous_apply i)

lemma unpack_cont : Continuous (unpack (σ := σ)) := by
  apply continuous_pi
  intro i
  have e : (fun x : σ ⊕ σ → ℝ => unpack x i) =
      (fun x : σ ⊕ σ → ℝ => (x (.inl i) : ℂ) + (x (.inr i) : ℂ) * Complex.I) := by
    funext x
    exact (Complex.re_add_im (unpack x i)).symm
  rw [e]
  fun_prop

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

lemma complex_retract {Z : Set (σ → ℂ)} (compact : IsCompact Z)
    (sep : ∀ x : σ ⊕ σ → ℝ, (∀ F, ComplexPoly F →
      (∀ z ∈ Z, F (flatten z) = 0) → F x = 0) → unpack x ∈ Z) :
    NeighbourhoodRetract Z := by
  have real : NeighbourhoodRetract (flatten '' Z) := by
    apply algebraic_retract (compact.image flatten_cont)
    intro x hx
    refine ⟨unpack x,sep x ?_,flatten_unpack x⟩
    rintro F ⟨⟨p,hp⟩,⟨q,hq⟩⟩ z
    have vp : p ∈ vanishes (flatten '' Z) := by
      apply mem_vanishes.mpr
      rintro _ ⟨a,ha,rfl⟩
      simp only [hp,z a ha,Complex.zero_re]
    have vq : q ∈ vanishes (flatten '' Z) := by
      apply mem_vanishes.mpr
      rintro _ ⟨a,ha,rfl⟩
      simp only [hq,z a ha,Complex.zero_im]
    exact Complex.ext ((hp x).symm.trans (hx p vp)) ((hq x).symm.trans (hx q vq))
  obtain ⟨U,r,op,start,cont,hit,fix⟩ := real
  refine ⟨flatten ⁻¹' U,fun x => unpack (r (flatten x)),op.preimage flatten_cont,
    fun x hx => start ⟨x,hx,rfl⟩,?_,?_,?_⟩
  · exact unpack_cont.comp_continuousOn (cont.comp flatten_cont.continuousOn (fun _ h => h))
  · intro x hx
    obtain ⟨a,ha,e⟩ := hit (show flatten x ∈ U from hx)
    simp only [← e,unpack_flatten]
    exact ha
  · intro x hx
    simp only [fix _ ⟨x,hx,rfl⟩,unpack_flatten]

end
end TameCurve

/-!
The compactness argument below is from my proof of R3.H2.R1.H2,
adapting @tharunekam, @AnilAlapati and @matthewalbert-tech.
-/

namespace TameCurve
open Filter Set
open scoped Topology
noncomputable section

namespace PairCompact
open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators
theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L4501-L4546 (via LTS Wiki)
-- Adapted to local definitions with a direct continuity proof.
open Metric in
lemma projective_compact {n : ℕ} {X : Set (HSpace n)} (h : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨S, hom, describes⟩ := h
  let Z : Set (Fin (n+1) → ℂ) := {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}
  have closed : IsClosed Z := by
    have e : Z = ⋂ p : S, {z | MvPolynomial.eval z p.val = 0} := by
      ext z
      simp [Z]
    rw [e]
    exact isClosed_iInter fun p => isClosed_eq p.val.continuous_eval continuous_const
  have image : projPt '' (sphere 0 1 ∩ Z) = X := by
    ext x
    constructor
    · rintro ⟨z, ⟨hs, hz⟩, rfl⟩
      have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hs
      exact (describes _).mpr ⟨z, fun he => by simp [he] at norm_one, rfl, hz⟩
    · intro hx
      obtain ⟨z, hz, hproj, hzero⟩ := (describes x).mp hx
      let a : ℂ := (‖z‖ : ℂ)⁻¹
      have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast hz')
      have normalized : ‖a • z‖ = 1 := by
        rw [norm_smul]
        simp only [a, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          inv_mul_cancel₀ hz']
      refine ⟨a • z, ⟨?_, ?_⟩, ?_⟩
      · simpa only [mem_sphere, dist_zero_right] using normalized
      · intro p hp
        obtain ⟨d, hd⟩ := hom p hp
        rw [eval_smul hd, hzero p hp, mul_zero]
      · exact (projPt_smul z ha).trans hproj
  rw [← image]
  apply ((isCompact_sphere (0 : Fin (n+1) → ℂ) 1).inter_right closed).image_of_continuousOn
  intro z hz
  have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.1
  have nz : z ≠ 0 := fun he => by simp [he] at norm_one
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)

end PairCompact

open PairCompact OMA.S_wp_hodge_conjecture

variable {n : ℕ}

def column (x : HSpace n) (k i : Fin (n+1)) := x (i,k)

lemma col_proj (z : Fin (n+1) → ℂ) (k : Fin (n+1)) :
    column (projPt z) k = (star (z k) / (∑ i, z i * star (z i))) • z := by
  funext i
  simp only [column,projPt,Pi.smul_apply,smul_eq_mul]
  ring

lemma trace_proj {z : Fin (n+1) → ℂ} (hz : z ≠ 0) :
    ∑ i, projPt z (i,i) = 1 := by
  simp only [projPt,div_eq_mul_inv]
  rw [← Finset.sum_mul,mul_inv_cancel₀ (normSum_ne_zero' hz)]

lemma col_identity (z : Fin (n+1) → ℂ) (i j k : Fin (n+1)) :
    projPt z (i,k) * star (projPt z (j,k)) = projPt z (i,j)*projPt z (k,k) := by
  have e : star (∑ i, z i * star (z i)) = ∑ i, z i * star (z i) := by
    rw [star_sum]
    simp only [star_mul,star_star]
  simp only [projPt,star_div₀,e,star_mul,star_star]
  ring

lemma recover_column {x : HSpace n} (tr : ∑ i, x (i,i) = 1)
    (eq : ∀ i j k, x (i,k)*star (x (j,k)) = x (i,j)*x (k,k)) :
    ∃ k, column x k ≠ 0 ∧ projPt (column x k) = x := by
  obtain ⟨k,nk⟩ : ∃ k, x (k,k) ≠ 0 := by
    by_contra! h
    simp [h] at tr
  have den : ∑ i, column x k i * star (column x k i) = x (k,k) := by
    simp only [column,eq,← Finset.sum_mul,tr,one_mul]
  refine ⟨k,fun h => nk (congrFun h k),?_⟩
  funext ij
  rw [projPt,den,column,column,eq,mul_div_cancel_right₀ _ nk]

end
end TameCurve

namespace TameCurve
open Filter Set
open scoped Topology
noncomputable section

open OMA.S_wp_hodge_conjecture PairCompact MvPolynomial

/-- All projective algebraic sets in the statement's projector model
admit an ordinary open neighbourhood retraction, including singular,
reducible and empty ones. -/
theorem projective_retract {n : ℕ} {Z : Set (HSpace n)} (h : ProjAlg n Z) :
    NeighbourhoodRetract Z := by
  apply complex_retract (projective_compact h)
  intro x pass
  obtain ⟨S,hom,eq⟩ := h
  have tr : ∑ i, unpack x (i,i) = 1 := by
    apply sub_eq_zero.mp
    apply pass (fun y => (∑ i, unpack y (i,i)) - (1:ℂ))
    · exact (ComplexPoly.sum (f := fun i y => unpack y (i,i))
        (fun i => unpack_poly _)).sub (ComplexPoly.const _)
    · intro z hz
      obtain ⟨w,hw,rfl,_⟩ := (eq z).mp hz
      exact sub_eq_zero.mpr (trace_proj hw)
  have quadratic (i j k) : unpack x (i,k) * star (unpack x (j,k)) =
      unpack x (i,j) * unpack x (k,k) := by
    apply sub_eq_zero.mp
    apply pass (fun y => unpack y (i,k) * star (unpack y (j,k)) -
      unpack y (i,j) * unpack y (k,k))
    · exact ((unpack_poly _).mul (unpack_poly _).conj).sub ((unpack_poly _).mul (unpack_poly _))
    · intro z hz
      obtain ⟨w,_,rfl,_⟩ := (eq z).mp hz
      exact sub_eq_zero.mpr (col_identity w i j k)
  obtain ⟨k,nk,hk⟩ := recover_column tr quadratic
  apply (eq _).mpr
  refine ⟨_,nk,hk,?_⟩
  intro p hp
  apply pass (fun y => eval (column (unpack y) k) p)
  · exact ComplexPoly.compose (z := fun y => column (unpack y) k)
      (fun i => unpack_poly (i,k)) _
  · intro z hz
    obtain ⟨w,_,rfl,kill⟩ := (eq z).mp hz
    obtain ⟨d,hd⟩ := hom p hp
    rw [unpack_flatten,col_proj,eval_smul hd,kill p hp,mul_zero]

end
end TameCurve
/-!
The elementary word and cone identities are adapted from @tharunekam
via the author's proof of R3.H2.R1.H2. Here boundary squared is
derived by induction on cones. The prism below uses two copies of
the vertices and applies to local homotopies.
-/

namespace WordPrism
open scoped BigOperators
noncomputable section
abbrev Word (j : ℕ) (V : Type*) := Fin (j + 1) → V
abbrev Words (j : ℕ) (V : Type*) := Word j V →₀ ℚ

def drop {j : ℕ} {V : Type*} (v : Word (j + 1) V) (i : Fin (j + 2)) : Word j V :=
  v ∘ i.succAbove

def prepend {j : ℕ} {V : Type*} (a : V) (v : Word j V) : Word (j + 1) V :=
  Fin.cons a v

theorem drop_zero {j : ℕ} {V : Type*} (a : V) (v : Word j V) :
    drop (prepend a v) 0 = v := by
  funext i
  change Fin.cons (α := fun _ : Fin (j+2) => V) a v ((0 : Fin (j + 2)).succAbove i) = v i
  rw [Fin.succAbove_zero, Fin.cons_succ]

theorem drop_succ {j : ℕ} {V : Type*} (a : V) (v : Word (j + 1) V) (i : Fin (j + 2)) :
    drop (prepend a v) i.succ = prepend a (drop v i) :=
  Fin.cons_comp_succ_succAbove a v i

noncomputable def mapVertices {V W : Type*} (f : V → W) (j : ℕ) :
    Words j V →ₗ[ℚ] Words j W :=
  Finsupp.lmapDomain ℚ ℚ (fun v => f ∘ v)

theorem mapVertices_single {V W : Type*} (f : V → W) {j : ℕ} (v : Word j V) (a : ℚ) :
    mapVertices f j (Finsupp.single v a) = Finsupp.single (f ∘ v) a :=
  Finsupp.mapDomain_single

noncomputable def cone {V : Type*} (a : V) (j : ℕ) : Words j V →ₗ[ℚ] Words (j + 1) V :=
  Finsupp.lmapDomain ℚ ℚ (prepend a)

theorem cone_single {V : Type*} (a : V) {j : ℕ} (v : Word j V) (q : ℚ) :
    cone a j (Finsupp.single v q) = Finsupp.single (prepend a v) q :=
  Finsupp.mapDomain_single

theorem ext_single_one {j : ℕ} {V M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f g : Words j V →ₗ[ℚ] M) (h : ∀ v, f (Finsupp.single v 1) = g (Finsupp.single v 1)) :
    f = g := by
  apply Finsupp.lhom_ext
  intro v a
  have split : Finsupp.single v a = a • Finsupp.single v (1 : ℚ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [split, map_smul, map_smul, h]

noncomputable def boundary {V : Type*} (j : ℕ) : Words (j + 1) V →ₗ[ℚ] Words j V :=
  ∑ i : Fin (j + 2), (-1 : ℤ)^i.val •
    Finsupp.lmapDomain ℚ ℚ (fun v : Word (j+1) V => drop v i)

theorem boundary_single {V : Type*} {j : ℕ} (v : Word (j + 1) V) (a : ℚ) :
    boundary j (Finsupp.single v a) =
      ∑ i : Fin (j + 2), (-1 : ℤ) ^ i.val • Finsupp.single (drop v i) a := by
  rw [boundary,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply]
  exact congrArg (fun c : Words j V => (-1 : ℤ)^i.val • c) Finsupp.mapDomain_single

noncomputable def augmentation {V : Type*} : Words 0 V →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))

theorem augmentation_single {V : Type*} (v : Word 0 V) (a : ℚ) :
    augmentation (Finsupp.single v a) = a := by
  rw [augmentation, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

theorem augmentation_boundary {V : Type*} (c : Words 1 V) :
    augmentation (boundary 0 c) = 0 := by
  have h : augmentation.comp (boundary (V := V) 0) = 0 := by
    apply ext_single_one
    intro v
    change augmentation (boundary 0 (Finsupp.single v 1)) = 0
    rw [boundary_single, Fin.sum_univ_two, map_add, map_zsmul, map_zsmul,
      augmentation_single, augmentation_single]
    norm_num
  exact DFunLike.congr_fun h c

theorem boundary_cone_zero {V : Type*} (a : V) (c : Words 0 V) :
    boundary 0 (cone a 0 c) = c - Finsupp.single (fun _ => a) (augmentation c) := by
  have h : (boundary 0).comp (cone a 0) =
      LinearMap.id - (Finsupp.lsingle (fun _ : Fin 1 => a)).comp augmentation := by
    apply ext_single_one
    intro v
    have last : drop (prepend a v) (1 : Fin 2) = (fun _ => a) := by
      funext i
      have hi : i = 0 := Fin.ext (by have upper := i.isLt; omega)
      subst i
      rfl
    change boundary 0 (cone a 0 (Finsupp.single v 1)) =
      Finsupp.single v 1 - Finsupp.single (fun _ => a) (augmentation (Finsupp.single v 1))
    rw [cone_single, boundary_single, Fin.sum_univ_two, drop_zero, last, augmentation_single]
    simp [sub_eq_add_neg]
  exact DFunLike.congr_fun h c

theorem boundary_cone {V : Type*} (a : V) (j : ℕ) (c : Words (j + 1) V) :
    boundary (j + 1) (cone a (j + 1) c) = c - cone a j (boundary j c) := by
  have h : (boundary (j + 1)).comp (cone a (j + 1)) =
      LinearMap.id - (cone a j).comp (boundary j) := by
    apply ext_single_one
    intro v
    change boundary (j + 1) (cone a (j + 1) (Finsupp.single v 1)) =
      Finsupp.single v 1 - cone a j (boundary j (Finsupp.single v 1))
    rw [cone_single, boundary_single, Fin.sum_univ_succ, drop_zero, Fin.val_zero, pow_zero,
      one_smul, boundary_single, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [drop_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, map_zsmul, cone_single]
  exact DFunLike.congr_fun h c

theorem map_cone {V W : Type*} (f : V → W) (a : V) (j : ℕ) (c : Words j V) :
    mapVertices f (j + 1) (cone a j c) = cone (f a) j (mapVertices f j c) := by
  have h : (mapVertices f (j + 1)).comp (cone a j) =
      (cone (f a) j).comp (mapVertices f j) := by
    apply ext_single_one
    intro v
    change mapVertices f _ (cone a _ (Finsupp.single v 1)) =
      cone (f a) _ (mapVertices f _ (Finsupp.single v 1))
    rw [cone_single, mapVertices_single, mapVertices_single, cone_single]
    apply congrArg (fun t : Word (j+1) W => Finsupp.single t (1:ℚ))
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact DFunLike.congr_fun h c

theorem map_boundary {V W : Type*} (f : V → W) (j : ℕ) (c : Words (j + 1) V) :
    mapVertices f j (boundary j c) = boundary j (mapVertices f (j + 1) c) := by
  have h : (mapVertices f j).comp (boundary j) = (boundary j).comp (mapVertices f (j+1)) := by
    apply ext_single_one
    intro v
    change mapVertices f _ (boundary j (Finsupp.single v 1)) =
      boundary j (mapVertices f _ (Finsupp.single v 1))
    rw [boundary_single, map_sum, mapVertices_single, boundary_single]
    apply Finset.sum_congr rfl
    intro i _
    have faces : f ∘ drop v i = drop (f ∘ v) i := funext fun _ => rfl
    rw [map_zsmul, mapVertices_single, faces]
  exact DFunLike.congr_fun h c

theorem boundary_boundary {V : Type*} (j : ℕ) (c : Words (j+2) V) :
    boundary j (boundary (j+1) c) = 0 := by
  induction j with
  | zero =>
    have e : (boundary 0).comp (boundary (V := V) 1) = 0 := by
      apply ext_single_one
      intro v
      let u : Word 1 V := v ∘ Fin.succ
      have h : v = prepend (v 0) u := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      change boundary 0 (boundary 1 (Finsupp.single v 1)) = 0
      rw [h,← cone_single,boundary_cone,map_sub,boundary_cone_zero,augmentation_boundary,
        Finsupp.single_zero,sub_zero,sub_self]
    exact DFunLike.congr_fun e c
  | succ j ih =>
    have e : (boundary (j+1)).comp (boundary (V := V) (j+2)) = 0 := by
      apply ext_single_one
      intro v
      let u : Word (j+2) V := v ∘ Fin.succ
      have h : v = prepend (v 0) u := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      change boundary (j+1) (boundary (j+2) (Finsupp.single v 1)) = 0
      rw [h,← cone_single,boundary_cone,map_sub,boundary_cone,ih,map_zero,sub_zero,sub_self]
    exact DFunLike.congr_fun e c

end
end WordPrism

namespace WordPrism
open scoped BigOperators
noncomputable section
variable {V W : Type*}

def level (r : Fin 2) (v : V) := (v,r)
def both (f : V → W) (v : V × Fin 2) := (f v.1,v.2)

def ends (j : ℕ) : Words j V →ₗ[ℚ] Words j (V × Fin 2) :=
  mapVertices (level 0) j - mapVertices (level 1) j

theorem ends_single {j : ℕ} (v : Word j V) :
    ends j (Finsupp.single v 1) = Finsupp.single (level 0 ∘ v) 1 -
      Finsupp.single (level 1 ∘ v) 1 := by
  rw [ends,LinearMap.sub_apply,mapVertices_single,mapVertices_single]

theorem ends_boundary (j : ℕ) (c : Words (j+1) V) :
    boundary j (ends (j+1) c) = ends j (boundary j c) := by
  rw [ends,ends,LinearMap.sub_apply,LinearMap.sub_apply,map_sub,map_boundary,map_boundary]

def bridge : (j : ℕ) → Words j V →ₗ[ℚ] Words (j+1) (V × Fin 2)
  | 0 => Finsupp.linearCombination ℚ fun v => cone (level 0 (v 0)) 0 (ends 0 (Finsupp.single v 1))
  | j+1 => Finsupp.linearCombination ℚ fun v =>
      cone (level 0 (v 0)) (j+1) (ends (j+1) (Finsupp.single v 1) -
        bridge j (boundary j (Finsupp.single v 1)))

lemma base_unit (v : Word 0 V) : bridge 0 (Finsupp.single v 1) =
    cone (level 0 (v 0)) 0 (ends 0 (Finsupp.single v 1)) := by
  rw [bridge,Finsupp.linearCombination_single,one_smul]

lemma step_unit {j : ℕ} (v : Word (j+1) V) : bridge (j+1) (Finsupp.single v 1) =
    cone (level 0 (v 0)) (j+1) (ends (j+1) (Finsupp.single v 1) -
      bridge j (boundary j (Finsupp.single v 1))) := by
  rw [bridge,Finsupp.linearCombination_single,one_smul]

theorem base_bridge (c : Words 0 V) : boundary 0 (bridge 0 c) = ends 0 c := by
  have h : (boundary 0).comp (bridge (V := V) 0) = ends 0 := by
    apply ext_single_one
    intro v
    rw [LinearMap.comp_apply,base_unit,boundary_cone_zero,ends_single,
      map_sub,augmentation_single,augmentation_single,sub_self,Finsupp.single_zero,sub_zero]
  exact DFunLike.congr_fun h c

theorem step_bridge (j : ℕ) (c : Words (j+1) V) :
    boundary (j+1) (bridge (j+1) c) = ends (j+1) c - bridge j (boundary j c) := by
  suffices eq : (boundary (j+1)).comp (bridge (V := V) (j+1)) =
      ends (j+1) - (bridge j).comp (boundary j) from DFunLike.congr_fun eq c
  apply ext_single_one
  intro v
  have closed : boundary j (ends (j+1) (Finsupp.single v 1) -
      bridge j (boundary j (Finsupp.single v 1))) = 0 := by
    rw [map_sub,ends_boundary]
    cases j with
    | zero => rw [base_bridge,sub_self]
    | succ j => rw [step_bridge j,boundary_boundary,map_zero,sub_zero,sub_self]
  rw [LinearMap.comp_apply,step_unit,boundary_cone,closed,map_zero,sub_zero]
  rfl

theorem bridge_natural (f : V → W) (j : ℕ) (c : Words j V) :
    mapVertices (both f) (j+1) (bridge j c) = bridge j (mapVertices f j c) := by
  have e (j : ℕ) : (mapVertices (both f) (j+1)).comp (bridge j) =
      (bridge j).comp (mapVertices f j) := by
    induction j with
    | zero =>
      apply ext_single_one
      intro v
      simp only [LinearMap.comp_apply,base_unit,map_cone,mapVertices_single,ends_single,map_sub]
      rfl
    | succ j ih =>
      apply ext_single_one
      intro v
      simp only [LinearMap.comp_apply,step_unit,map_cone,mapVertices_single,ends_single,map_sub]
      have prev := DFunLike.congr_fun ih (boundary j (Finsupp.single v 1))
      change mapVertices (both f) (j+1) (bridge j _) = bridge j _ at prev
      rw [prev,map_boundary,mapVertices_single]
      rfl
  exact DFunLike.congr_fun (e j) c

end
end WordPrism

namespace WordPrism
open scoped BigOperators
noncomputable section
open OMA.S_wp_hodge_conjecture hiding boundary

variable {V W E : Type} [TopologicalSpace E]

abbrev edge (j : ℕ) {E : Type} [TopologicalSpace E] :
    Chain (j+1) E →ₗ[ℚ] Chain j E := OMA.S_wp_hodge_conjecture.boundary j

lemma agree {A B : Type} [AddCommGroup B] [Module ℚ B]
    (f g : (A →₀ ℚ) →ₗ[ℚ] B) (c : A →₀ ℚ)
    (h : ∀ a, c a ≠ 0 → f (Finsupp.single a 1) = g (Finsupp.single a 1)) :
    f c = g c := by
  have e : c = ∑ a ∈ c.support, c a • Finsupp.single a (1:ℚ) := by
    simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
    exact (Finsupp.sum_single c).symm
  rw [e,map_sum,map_sum]
  exact Finset.sum_congr rfl fun a ha => by rw [map_smul,map_smul,h a (Finsupp.mem_support_iff.mp ha)]

lemma carry {A B : Type} (f : (A →₀ ℚ) →ₗ[ℚ] (B →₀ ℚ)) (c : A →₀ ℚ) (P : B → Prop)
    (h : ∀ a, c a ≠ 0 → ∀ b, (f (Finsupp.single a 1)) b ≠ 0 → P b) :
    ∀ b, f c b ≠ 0 → P b := by
  let S := Finsupp.supported ℚ ℚ {b | P b}
  have sub : f c ∈ S := by
    have e : c = ∑ a ∈ c.support, c a • Finsupp.single a (1:ℚ) := by
      simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
      exact (Finsupp.sum_single c).symm
    rw [e,map_sum]
    apply S.sum_mem
    intro a ha
    rw [map_smul]
    apply S.smul_mem
    apply (Finsupp.mem_supported ℚ _).mpr
    exact fun b hb => h a (Finsupp.mem_support_iff.mp ha) b (Finsupp.mem_support_iff.mp hb)
  exact fun b hb => (Finsupp.mem_supported ℚ _).mp sub (Finsupp.mem_support_iff.mpr hb)

lemma on_single {B : Type} (P : B → Prop) (b : B) (h : P b) (q : ℚ) :
    ∀ z, (Finsupp.single b q) z ≠ 0 → P z := by
  intro z nz
  by_cases e : b = z
  · exact e ▸ h
  · exact (nz (Finsupp.single_eq_of_ne (Ne.symm e))).elim

theorem edge_unit {j : ℕ} (s : Simplex (j+1) E) :
    edge j (Finsupp.single s 1) =
      ∑ i : Fin (j+2), (-1 : ℤ)^i.val • Finsupp.single (simplexFace s i) (1 : ℚ) := by
  unfold edge OMA.S_wp_hodge_conjecture.boundary
  rw [Finsupp.linearCombination_single, one_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finsupp.smul_single, zsmul_eq_mul]
  simp

def readWords (f : (j : ℕ) → Word j V → Simplex j E) (j : ℕ) :
    Words j V →ₗ[ℚ] Chain j E := Finsupp.lmapDomain ℚ ℚ (f j)

lemma read_unit (f : (j : ℕ) → Word j V → Simplex j E) {j : ℕ} (v : Word j V) :
    readWords f j (Finsupp.single v 1) = Finsupp.single (f j v) 1 :=
  Finsupp.mapDomain_single

lemma read_edge (f : (j : ℕ) → Word j V → Simplex j E)
    (hf : ∀ j (v : Word (j+1) V) i, simplexFace (f (j+1) v) i = f j (drop v i))
    (j : ℕ) (c : Words (j+1) V) :
    edge j (readWords f (j+1) c) = readWords f j (boundary j c) := by
  apply agree ((edge j).comp (readWords f (j+1))) ((readWords f j).comp (boundary j)) c
  intro v _
  rw [LinearMap.comp_apply,LinearMap.comp_apply,read_unit,edge_unit,boundary_single,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,read_unit,hf]

def precompose {n : ℕ} (s : Simplex n E) (j : ℕ)
    (v : Word j (Fin (n+1))) : Simplex j E :=
  s.comp ⟨_root_.stdSimplex.map v, _root_.stdSimplex.continuous_map v⟩

lemma precompose_face {n : ℕ} (s : Simplex n E) (j : ℕ)
    (v : Word (j+1) (Fin (n+1))) (i : Fin (j+2)) :
    simplexFace (precompose s (j+1) v) i = precompose s j (drop v i) := by
  apply ContinuousMap.ext
  intro x
  exact congrArg s (_root_.stdSimplex.map_comp_apply _ _ x)

lemma read_id {n : ℕ} (s : Simplex n E) :
    readWords (precompose s) n (Finsupp.single id 1) = Finsupp.single s 1 := by
  rw [read_unit]
  have e : precompose s n id = s := by
    apply ContinuousMap.ext
    intro x
    exact congrArg s (_root_.stdSimplex.map_id_apply x)
  rw [e]

lemma edge_square (j : ℕ) (c : Chain (j+2) E) : edge j (edge (j+1) c) = 0 := by
  apply agree ((edge j).comp (edge (j+1))) 0 c
  intro s _
  rw [LinearMap.comp_apply,← read_id s,read_edge _ (precompose_face s),
    read_edge _ (precompose_face s),boundary_boundary,map_zero]
  rfl

lemma edge_cycle (j : ℕ) (c : Chain (j+1) E) : IsCycle (edge j c) := by
  cases j with
  | zero => trivial
  | succ j => exact edge_square _ _

end
end WordPrism

namespace WordPrism
open scoped BigOperators
noncomputable section
open OMA.S_wp_hodge_conjecture hiding boundary
variable {E : Type} [TopologicalSpace E] {n j : ℕ}

abbrev Block (n : ℕ) (E : Type) [TopologicalSpace E] :=
  C(BarySimplex n × BarySimplex 1, E)

def blockSimplex (H : Block n E) (j : ℕ) (v : Word j (Fin (n+1) × Fin 2)) : Simplex j E :=
  H.comp ⟨fun u => (_root_.stdSimplex.map (Prod.fst ∘ v) u, _root_.stdSimplex.map (Prod.snd ∘ v) u),
    (_root_.stdSimplex.continuous_map _).prodMk (_root_.stdSimplex.continuous_map _)⟩

def slice (H : Block n E) (r : Fin 2) : Simplex n E :=
  H.comp ⟨fun u => (u,_root_.stdSimplex.vertex r),continuous_id.prodMk continuous_const⟩

lemma map_fixed (r : Fin 2) (x : BarySimplex j) :
    _root_.stdSimplex.map (fun _ => r) x = _root_.stdSimplex.vertex r := by
  apply Subtype.ext
  funext i
  change FunOnFinite.linearMap ℝ ℝ (fun _ : Fin (j+1) => r) x.val i =
    (Pi.single r (1:ℝ) : Fin 2 → ℝ) i
  rw [FunOnFinite.linearMap_apply_apply]
  by_cases e : r = i
  · subst i
    simp [x.property.2]
  · simp [e,Ne.symm e]

lemma block_level (H : Block n E) (r : Fin 2) :
    blockSimplex H n (level r ∘ id) = slice H r := by
  apply ContinuousMap.ext
  intro x
  change H (_root_.stdSimplex.map id x,_root_.stdSimplex.map (fun _ => r) x) =
    H (x,_root_.stdSimplex.vertex r)
  rw [map_fixed,_root_.stdSimplex.map_id_apply]

lemma block_edge (H : Block n E) (j : ℕ) (v : Word (j+1) (Fin (n+1) × Fin 2)) (i : Fin (j+2)) :
    simplexFace (blockSimplex H (j+1) v) i = blockSimplex H j (drop v i) := by
  apply ContinuousMap.ext
  intro x
  simp only [blockSimplex,simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
    _root_.stdSimplex.map_comp_apply]
  rfl

def prism (H : Block n E) : Chain (n+1) E :=
  readWords (blockSimplex H) (n+1) (bridge n (Finsupp.single id 1))

lemma read_ends (H : Block n E) :
    readWords (blockSimplex H) n (ends n (Finsupp.single id 1)) =
      Finsupp.single (slice H 0) 1 - Finsupp.single (slice H 1) 1 := by
  rw [ends_single,map_sub,read_unit,read_unit,block_level,block_level]

lemma prism_inside {X : Set E} {H : Block n E} (h : ∀ x, H x ∈ X) : ChainIn X (prism H) := by
  unfold prism
  refine carry (readWords (blockSimplex H) (n+1)) _ (fun s : Simplex (n+1) E => ∀ x, s x ∈ X) ?_
  intro v _
  rw [read_unit]
  exact on_single (fun s : Simplex (n+1) E => ∀ x, s x ∈ X) _ (fun _ => h _) _

lemma prism_face (H : Block (n+1) E) (G : Block n E) (i : Fin (n+2))
    (e : ∀ x r, H (_root_.stdSimplex.map i.succAbove x,r) = G (x,r)) :
    readWords (blockSimplex H) (n+1)
        (bridge n (Finsupp.single (drop id i) 1)) = prism G := by
  have ed : Finsupp.single (drop id i) (1:ℚ) =
      mapVertices i.succAbove n (Finsupp.single id 1) := by rw [mapVertices_single]; rfl
  rw [ed,← bridge_natural,prism]
  apply agree ((readWords (blockSimplex H) (n+1)).comp (mapVertices (both i.succAbove) (n+1)))
    (readWords (blockSimplex G) (n+1))
  intro v _
  rw [LinearMap.comp_apply,mapVertices_single,read_unit,read_unit]
  have eq : blockSimplex H (n+1) (both i.succAbove ∘ v) = blockSimplex G (n+1) v := by
    apply ContinuousMap.ext
    intro u
    have he := e (_root_.stdSimplex.map (Prod.fst ∘ v) u) (_root_.stdSimplex.map (Prod.snd ∘ v) u)
    rw [_root_.stdSimplex.map_comp_apply] at he
    exact he
  rw [eq]

end
end WordPrism

namespace WordPrism
open scoped BigOperators
noncomputable section
open OMA.S_wp_hodge_conjecture hiding boundary
variable {E : Type} [TopologicalSpace E]

abbrev Motion (E : Type) [TopologicalSpace E] := (n : ℕ) → Simplex n E → Block n E

def sweep (H : Motion E) (n : ℕ) : Chain n E →ₗ[ℚ] Chain (n+1) E :=
  Finsupp.linearCombination ℚ (fun s => prism (H n s))

def push (f : (n : ℕ) → Simplex n E → Simplex n E) (n : ℕ) :
    Chain n E →ₗ[ℚ] Chain n E := Finsupp.lmapDomain ℚ ℚ (f n)

lemma push_one (f : (n : ℕ) → Simplex n E → Simplex n E) {n : ℕ} (s : Simplex n E) :
    push f n (Finsupp.single s 1) = Finsupp.single (f n s) 1 := Finsupp.mapDomain_single

lemma sweep_one (H : Motion E) {n : ℕ} (s : Simplex n E) :
    sweep H n (Finsupp.single s 1) = prism (H n s) := by
  rw [sweep,Finsupp.linearCombination_single,one_smul]

/-- The family only needs face compatibility on the chosen simplices.
The endpoint at time zero is the input. -/
lemma sweep_bound (G : (n : ℕ) → Simplex n E → Prop)
    (H : Motion E) (f : (n : ℕ) → Simplex n E → Simplex n E)
    (start : ∀ n s, G n s → slice (H n s) 0 = s)
    (finish : ∀ n s, G n s → slice (H n s) 1 = f n s)
    (nat : ∀ n s, G (n+1) s → ∀ i x r,
      H (n+1) s (_root_.stdSimplex.map (Fin.succAbove i) x,r) =
        H n (simplexFace s i) (x,r))
    {j : ℕ} (c : Chain j E) (hc : IsCycle c) (good : ∀ s, c s ≠ 0 → G j s) :
    edge j (sweep H j c) = c - push f j c := by
  cases j with
  | zero =>
    refine agree ((edge 0).comp (sweep H 0)) (LinearMap.id - push f 0) c ?_
    intro s hs
    rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,sweep_one,push_one,
      prism,read_edge _ (block_edge _),base_bridge,read_ends,
      start _ _ (good _ hs),finish _ _ (good _ hs)]
  | succ j =>
    have h : edge (j+1) (sweep H (j+1) c) =
        (c - push f (j+1) c) - sweep H j (edge j c) := by
      refine agree ((edge (j+1)).comp (sweep H (j+1)))
        ((LinearMap.id - push f (j+1)) - (sweep H j).comp (edge j)) c ?_
      intro s hs
      rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.sub_apply,
        LinearMap.id_apply,LinearMap.comp_apply,sweep_one,push_one,prism,
        read_edge _ (block_edge _),step_bridge,map_sub,read_ends,start _ _ (good _ hs),
        finish _ _ (good _ hs),boundary_single,map_sum,map_sum,edge_unit,map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [map_zsmul,map_zsmul,map_zsmul,sweep_one]
      exact congrArg (fun z : Chain (j+1) E => (-1:ℤ)^i.val • z)
        (prism_face _ _ i (nat j s (good s hs) i))
    change edge j c = 0 at hc
    rw [h,hc,map_zero,sub_zero]

lemma sweep_inside {X : Set E} (H : Motion E) {j : ℕ} {c : Chain j E}
    (inside : ∀ s, c s ≠ 0 → ∀ x, H j s x ∈ X) : ChainIn X (sweep H j c) := by
  refine carry (sweep H j) c (fun s : Simplex (j+1) E => ∀ x, s x ∈ X) ?_
  intro s hs
  rw [sweep_one]
  exact prism_inside (inside s hs)

lemma moved_cycle {j : ℕ} {a c : Chain j E} {b : Chain (j+1) E}
    (hc : IsCycle c) (h : edge j b = c - a) : IsCycle a := by
  cases j with
  | zero => trivial
  | succ j =>
    have e := edge_square j b
    change edge j c = 0 at hc
    change edge j a = 0
    rw [h,map_sub,hc,zero_sub,neg_eq_zero] at e
    exact e

end
end WordPrism

namespace WordPrism
open scoped BigOperators
noncomputable section
open OMA.S_wp_hodge_conjecture hiding boundary
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


def segment {n : ℕ} (s : Simplex n E) (q : BarySimplex n → E)
    (p : BarySimplex n × BarySimplex 1) := s p.1 + p.2.val 1 • (q p.1 - s p.1)

lemma segment_cont {n : ℕ} (s : Simplex n E) {q : BarySimplex n → E} (hq : Continuous q) :
    Continuous (segment s q) := by
  have a : Continuous (fun p : BarySimplex n × BarySimplex 1 => p.2.val 1) :=
    (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)
  have b := s.continuous.comp (continuous_fst (Y := BarySimplex 1))
  exact b.add (a.smul ((hq.comp continuous_fst).sub b))

lemma segment_near {n : ℕ} (s : Simplex n E) (q : BarySimplex n → E)
    (p : BarySimplex n × BarySimplex 1) :
    dist (segment s q p) (s p.1) ≤ dist (q p.1) (s p.1) := by
  rw [segment,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (p.2.property.1 _),dist_eq_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) (_root_.stdSimplex.le_one _ _)

lemma segment_zero {n : ℕ} (s : Simplex n E) (q : BarySimplex n → E) (x : BarySimplex n) :
    segment s q (x,_root_.stdSimplex.vertex 0) = s x := by
  simp [segment]

lemma segment_one {n : ℕ} (s : Simplex n E) (q : BarySimplex n → E) (x : BarySimplex n) :
    segment s q (x,_root_.stdSimplex.vertex 1) = q x := by
  simp [segment]

/-- A face-compatible change of the parameterized simplex that stays
near its input can be followed by a local retraction. -/
lemma close_push {X Y U : Set E} {R : E → E} (cont : ContinuousOn R U)
    (hit : Set.MapsTo R U Y) (fix : ∀ x ∈ X, R x = x)
    {ρ : ℝ} (tube : Metric.thickening ρ X ⊆ U)
    (G : (n : ℕ) → Simplex n E → Prop)
    (q : (n : ℕ) → Simplex n E → BarySimplex n → E)
    (f : (n : ℕ) → Simplex n E → Simplex n E)
    (inside : ∀ n s, G n s → ∀ x, s x ∈ X)
    (cq : ∀ n s, G n s → Continuous (q n s))
    (near : ∀ n s, G n s → ∀ x, dist (q n s x) (s x) < ρ)
    (faces : ∀ n s, G (n+1) s → ∀ i, G n (simplexFace s i) ∧
      ∀ x, q (n+1) s (_root_.stdSimplex.map i.succAbove x) = q n (simplexFace s i) x)
    (last : ∀ n s, G n s → ∀ x, R (q n s x) = f n s x)
    {j : ℕ} (c : Chain j E) (hc : IsCycle c) (good : ∀ s, c s ≠ 0 → G j s) :
    ∃ b, ChainIn Y b ∧ edge j b = c - push f j c := by
  classical
  have ok (n s) (h : G n s) (p) : segment s (q n s) p ∈ U :=
    tube (Metric.mem_thickening_iff.mpr ⟨_,inside n s h p.1,
      (segment_near s (q n s) p).trans_lt (near n s h p.1)⟩)
  let H : Motion E := fun n s =>
    if h : G n s then ⟨R ∘ segment s (q n s),
      cont.comp_continuous (segment_cont s (cq n s h)) (ok n s h)⟩
    else ⟨fun p => s p.1,s.continuous.comp continuous_fst⟩
  have run (n s) (h : G n s) (p) : H n s p = R (segment s (q n s) p) := by
    simp only [H,dif_pos h,ContinuousMap.coe_mk,Function.comp_apply]
  refine ⟨sweep H j c,sweep_inside H ?_,sweep_bound G H f ?_ ?_ ?_ c hc good⟩
  · intro s hs p
    rw [run _ _ (good s hs)]
    exact hit (ok j s (good s hs) p)
  · intro n s h
    apply ContinuousMap.ext
    intro x
    change H n s (x,_root_.stdSimplex.vertex 0) = s x
    rw [run _ _ h,segment_zero,fix _ (inside n s h x)]
  · intro n s h
    apply ContinuousMap.ext
    intro x
    change H n s (x,_root_.stdSimplex.vertex 1) = f n s x
    rw [run _ _ h,segment_one,last n s h]
  · intro n s h i x r
    obtain ⟨hi,e⟩ := faces n s h i
    rw [run _ _ h,run _ _ hi]
    simp only [segment,e]
    rfl

end
end WordPrism

-- Scalar potential extension using the splitting of #414402 H4.
open OMA.S_wp_hodge_conjecture Set
namespace SplitBoundary
variable {E : Type} [AddCommGroup E] [Module ℚ E]

lemma split (A B : Submodule ℚ E) :
    ∃ p : E →ₗ[ℚ] E, (∀ x ∈ A, p x ∈ A ⊓ B) ∧
      (∀ x ∈ B, p x - x ∈ A ⊓ B) := by
  let s : (A × B) →ₗ[ℚ] E := A.subtype.coprod B.subtype
  obtain ⟨r,hr⟩ := s.rangeRestrict.exists_rightInverse_of_surjective s.range_rangeRestrict
  let t : s.range →ₗ[ℚ] E := B.subtype.comp ((LinearMap.snd ℚ A B).comp r)
  obtain ⟨p,hp⟩ := t.exists_extend
  have dec (x : E) (hx : x ∈ s.range) : p x ∈ B ∧ x - p x ∈ A := by
    let y : s.range := ⟨x,hx⟩
    have e : p x = (r y).2.val := LinearMap.congr_fun hp y
    have d : (r y).1.val + (r y).2.val = x :=
      congrArg Subtype.val (LinearMap.congr_fun hr y)
    rw [e,sub_eq_of_eq_add d.symm]
    exact ⟨(r y).2.property,(r y).1.property⟩
  refine ⟨p,?_,?_⟩
  · intro x hx
    obtain ⟨h,k⟩ := dec x ⟨(⟨x,hx⟩,0),add_zero x⟩
    exact ⟨(sub_sub_cancel x (p x)) ▸ A.sub_mem hx k,h⟩
  · intro x hx
    obtain ⟨h,k⟩ := dec x ⟨(0,⟨x,hx⟩),zero_add x⟩
    exact ⟨(neg_sub x (p x)) ▸ A.neg_mem k,B.sub_mem h hx⟩

variable {Y : Type} [TopologicalSpace Y] {m : ℕ}

noncomputable def localChains (m : ℕ) (V : Set Y) : Submodule ℚ (Chain m Y) :=
  Finsupp.supported ℚ ℚ {s : Simplex m Y | ∀ t, s t ∈ V}

lemma local_in {V : Set Y} {u : Chain m Y} (h : u ∈ localChains m V) :
    ChainIn V u :=
  fun _ ne => (Finsupp.mem_supported ℚ u).mp h (Finsupp.mem_support_iff.mpr ne)

lemma faces {V : Set Y} {u : Chain (m+1) Y} (h : u ∈ localChains (m+1) V) :
    ChainIn V (boundary m u) := by
  apply local_in
  rw [boundary,Finsupp.linearCombination_apply,Finsupp.sum]
  apply Submodule.sum_mem
  intro s hs
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  exact Finsupp.single_mem_supported ℚ _ (fun _ =>
    (Finsupp.mem_supported ℚ u).mp h hs _)

end SplitBoundary
open SplitBoundary

open TameCurve Filter
open WordPrism hiding boundary
open scoped Topology
namespace Buffered
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
lemma push_edge {n : ℕ} (f : (n : ℕ) → Simplex n E → Simplex n E)
    (s : Simplex (n+1) E)
    (faces : ∀ i,f n (simplexFace s i)=simplexFace (f (n+1) s) i) :
    push f n (edge n (Finsupp.single s 1)) =
      edge n (Finsupp.single (f (n+1) s) 1) := by
  rw [edge_unit,edge_unit,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul,push_one,faces]

lemma two_chart {T K : Set E} (ct : IsCompact T) (sub : K ⊆ T)
    (rt : NeighbourhoodRetract T) (rk : NeighbourhoodRetract K)
    (B C : Fin 2 → Set E) (pair : ∀ l, IsClosed (B l) ∧ IsOpen (C l) ∧ B l ⊆ C l)
    (r : ℕ) (A : Chain (r+1) E →ₗ[ℚ] ℚ)
    (cl : ∀ v, ChainIn (T∩(C 0∩C 1)) v → A (edge (r+1) v)=0)
    (g : Chain (r+1) E →ₗ[ℚ] ℚ)
    (ok : ∀ (l:Fin 2) (s:Simplex (r+2) E), (∀ x,s x∈K∩C l)→
      let w:=edge (r+1) (Finsupp.single s 1)
      g w=if l=0 then 0 else A w) :
    ∃ V,IsOpen V∧K⊆V∧∃ f':Chain (r+1) E→ₗ[ℚ] ℚ,∀ (l:Fin 2) (s:Simplex (r+2) E),
      (∀ x,s x∈T∧s x∈B l∧s x∈V)→
      let w:=edge (r+1) (Finsupp.single s 1)
      f' w=if l=0 then 0 else A w := by
  classical
  obtain ⟨U,R,op,xU,rc,rh,rf⟩ := rt
  obtain ⟨D,P,od,kd,pc,ph,pf⟩ := rk
  let X := T ∩ (B 0 ∩ B 1)
  let Y := T ∩ (C 0 ∩ C 1)
  let U' := interior (U ∩ R ⁻¹' (C 0 ∩ C 1))
  have xU' : X ⊆ U' := by
    rintro x ⟨ht,h₀,h₁⟩
    have rs := rc.continuousAt (op.mem_nhds (xU ht))
    have hy : R x∈C 0∩C 1 := by
      rw [rf x ht]
      exact ⟨(pair 0).2.2 h₀,(pair 1).2.2 h₁⟩
    apply mem_interior_iff_mem_nhds.mpr
    exact inter_mem (op.mem_nhds (xU ht))
      (rs.tendsto (((pair 0).2.1.inter (pair 1).2.1).mem_nhds hy))
  have rc' : ContinuousOn R U' := rc.mono (fun _ h => (interior_subset h).1)
  have rh' : MapsTo R U' Y := fun _ h =>
    ⟨rh (interior_subset h).1,(interior_subset h).2⟩
  have cx : IsCompact X := ct.inter_right ((pair 0).1.inter (pair 1).1)
  obtain ⟨ρ,pos,tube⟩ := cx.exists_thickening_subset_open isOpen_interior xU'
  let V := interior {x | x ∈ D ∧ dist (P x) x < ρ ∧ ∀ l,x∈B l → P x∈C l}
  have start : K ⊆ V := by
    intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    have csr := pc.continuousAt (od.mem_nhds (kd hx))
    have f : ContinuousAt (fun y => dist (P y) y) x := csr.dist continuousAt_id
    have d : dist (P x) x < ρ := by rw [pf x hx,dist_self]; exact pos
    have compat : ∀ᶠ y in 𝓝 x,∀ l,y∈B l → P y∈C l := by
      apply eventually_all.mpr
      intro l
      by_cases h : x∈B l
      · have gx : P x∈C l := by rw [pf x hx]; exact (pair l).2.2 h
        exact (csr.eventually ((pair l).2.1.eventually_mem gx)).mono (fun _ hy _ => hy)
      · exact ((pair l).1.isOpen_compl.eventually_mem h).mono (fun _ hy h' => (hy h').elim)
    exact inter_mem (od.mem_nhds (kd hx)) (inter_mem (f.eventually (gt_mem_nhds d)) compat)
  have good {x:E} (h:x∈V) : x∈D ∧ dist (P x) x < ρ ∧ ∀ l,x∈B l → P x∈C l :=
    show x∈{x | x ∈ D ∧ dist (P x) x < ρ ∧ ∀ l,x∈B l → P x∈C l} from interior_subset h
  let G := fun n (s : Simplex n E) => ∀ t, s t ∈ V
  have cP (n s) (h : G n s) : Continuous (P ∘ s) :=
    pc.comp_continuous s.continuous (fun t => (good (h t)).1)
  let f : (n : ℕ) → Simplex n E → Simplex n E := fun n s =>
    if h : G n s then ⟨P ∘ s,cP n s h⟩ else s
  have eq (n s) (h:G n s) (t) : f n s t=P (s t) := by
    simp only [f,dif_pos h,ContinuousMap.coe_mk,Function.comp_apply]
  let W := fun l => T ∩ (B l ∩ V)
  let M := fun l => Submodule.map (edge (r+1)) (localChains (r+2) (W l))
  have trans (l) (x : Chain (r+1) E) (hx:x∈M l) :
      g (push f (r+1) x) = if l=0 then 0 else A (push f (r+1) x) := by
    obtain ⟨v,hv,rfl⟩ := hx
    let g' : Chain (r+1) E →ₗ[ℚ] ℚ := if l=0 then 0 else A
    have val (w) : g' w = if l=0 then 0 else A w := by unfold g'; split <;> rfl
    rw [← val]
    let a := (push f (r+1)).comp (edge (r+1))
    apply agree (g.comp a) (g'.comp a) v
    intro s hs
    have ins := local_in hv s hs
    have h : G (r+2) s := fun t => (ins t).2.2
    have faces : ∀ i,f (r+1) (simplexFace s i)=simplexFace (f (r+2) s) i := by
      intro i
      apply ContinuousMap.ext
      intro t
      have hf : G (r+1) (simplexFace s i) := fun x => h (stdSimplex.map i.succAbove x)
      exact (eq _ _ hf t).trans (eq _ _ h (stdSimplex.map i.succAbove t)).symm
    simp only [a,LinearMap.comp_apply,push_edge f s faces,val]
    apply ok
    intro t
    rw [eq _ _ h t]
    exact ⟨ph (good (h t)).1,(good (h t)).2.2 l (ins t).2.1⟩
  have common (x : Chain (r+1) E) (hx:x∈M 0 ⊓ M 1) : A x=0 := by
    have zero := trans 0 x hx.1
    have one := trans 1 x hx.2
    have van : A (push f (r+1) x)=0 := by simpa using one.symm.trans zero
    obtain ⟨u,hu,eu⟩ := hx.1
    obtain ⟨v,hv,ev⟩ := hx.2
    have f₀ : ChainIn (W 0) x := eu ▸ faces hu
    have f₁ : ChainIn (W 1) x := ev ▸ faces hv
    have cyc : IsCycle x := eu ▸ edge_cycle (r+1) u
    let H := fun n (s:Simplex n E) => ∀ t,s t∈X∩V
    have hg (n s) (h:H n s) : G n s := fun t => (h t).2
    obtain ⟨b,hb,eb⟩ := close_push rc' rh' (fun y (hy:y∈X) => rf y hy.1) tube H
      (fun _ s => P ∘ s) f
      (fun _ _ h t => (h t).1) (fun n s h => cP n s (hg n s h))
      (fun _ _ h t => (good (h t).2).2.1)
      (fun n s h i => ⟨fun t => h (stdSimplex.map i.succAbove t),fun _ => rfl⟩)
      (fun n s h t => (rf _ (sub (ph (good (h t).2).1))).trans
        (eq _ _ (hg n s h) t).symm)
      x cyc (fun s hs t => ⟨⟨(f₀ s hs t).1,(f₀ s hs t).2.1,(f₁ s hs t).2.1⟩,(f₀ s hs t).2.2⟩)
    have z := cl b hb
    rw [eb,map_sub,van,sub_zero] at z
    exact z
  obtain ⟨p,h₀,h₁⟩ := SplitBoundary.split (M 0) (M 1)
  refine ⟨V,isOpen_interior,start,A.comp p,?_⟩
  intro l s hs w
  have hw : w∈M l := ⟨Finsupp.single s 1,Finsupp.single_mem_supported ℚ _ hs,rfl⟩
  rw [LinearMap.comp_apply]
  fin_cases l
  · exact common _ (h₀ _ hw)
  · simpa [map_sub,sub_eq_zero] using common _ (h₁ _ hw)

theorem main : OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
  rintro N r T K ht hk sub B C pair D A cl ⟨g,ok⟩
  exact two_chart (TameCurve.PairCompact.projective_compact ht) sub
    (projective_retract ht) (projective_retract hk) B C pair r A cl g ok
end Buffered

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := Buffered.main
