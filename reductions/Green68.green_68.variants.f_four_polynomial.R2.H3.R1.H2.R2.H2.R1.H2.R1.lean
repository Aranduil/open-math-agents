import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2_H2_R1
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.VecNotation
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/- Credit @eetswa7. Classical geometry: Colliot-Thélène and Salberger, Arithmetic on some singular cubic hypersurfaces, Propositions 1.4–1.6 (norm-form normal form). https://www.imo.universite-paris-saclay.fr/~jean-louis.colliot-thelene/CTSalberger.pdf . Actual finite-field plane-contained contradiction via two trace-linear constraints, formalized chart and cap reduction. Child only after prerequisite accepted. -/


namespace Green68ThreeSingularLine
open MvPolynomial Finset
variable {K E : Type*} [Field K] [Field E]

theorem line_restriction_degree {d : ℕ} (i : K →+* E)
    (x y : Fin 5 → K) (G : MvPolynomial (Fin 5) K)
    (hG : G.totalDegree ≤ d) :
    (eval₂ (Polynomial.C.comp i)
      (fun j => Polynomial.C (i (x j)) + Polynomial.X * Polynomial.C (i (y j))) G).natDegree ≤ d := by
  classical
  rw [eval₂_eq]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  refine Polynomial.natDegree_mul_le.trans ?_
  simp only [RingHom.comp_apply, Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  exact (Finset.sum_le_sum fun j hj => by
    have hl : (Polynomial.C (i (x j)) + Polynomial.X * Polynomial.C (i (y j))).natDegree ≤ 1 := by
      refine Polynomial.natDegree_add_le_of_degree_le (by simp) ?_
      exact Polynomial.natDegree_mul_le.trans (by simp)
    simpa using (Polynomial.natDegree_pow_le_of_le (m j) hl)).trans
      ((MvPolynomial.le_totalDegree hm).trans hG)

theorem line_restriction_eval (i : K →+* E)
    (x y : Fin 5 → K) (G : MvPolynomial (Fin 5) K) (t : E) :
    Polynomial.eval t (eval₂ (Polynomial.C.comp i)
      (fun j => Polynomial.C (i (x j)) + Polynomial.X * Polynomial.C (i (y j))) G) =
    eval₂ i (fun j => i (x j) + t * i (y j)) G := by
  rw [eval₂_eq, eval₂_eq]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_prod,
    Polynomial.eval_pow, RingHom.comp_apply, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_X]

theorem three_zeros_line (i : K →+* E) (x y : Fin 5 → K)
    (G : MvPolynomial (Fin 5) K) (hG : G.totalDegree ≤ 2)
    (a b c : E) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : eval₂ i (fun j => i (x j) + a * i (y j)) G = 0)
    (hb : eval₂ i (fun j => i (x j) + b * i (y j)) G = 0)
    (hc : eval₂ i (fun j => i (x j) + c * i (y j)) G = 0) :
    ∀ t : E, eval₂ i (fun j => i (x j) + t * i (y j)) G = 0 := by
  classical
  let P := eval₂ (Polynomial.C.comp i)
      (fun j => Polynomial.C (i (x j)) + Polynomial.X * Polynomial.C (i (y j))) G
  have hP : P.natDegree ≤ 2 := line_restriction_degree i x y G hG
  have hzero : P = 0 := by
    by_contra hn
    let S : Finset E := {a,b,c}
    have hs : S.card = 3 := by simp [S,hab,hac,hbc]
    have hsub : S ⊆ P.roots.toFinset := by
      intro t ht
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hn]
      change Polynomial.eval t P = 0
      rw [show Polynomial.eval t P = eval₂ i (fun j => i (x j) + t * i (y j)) G from
        line_restriction_eval i x y G t]
      simp only [S,mem_insert,mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
    have hcard := (Finset.card_le_card hsub).trans
       ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
    omega
  intro t
  rw [← line_restriction_eval i x y G t]
  change Polynomial.eval t P = 0
  simp [hzero]

theorem three_singular_slopes_rational_singular (i : K →+* E)
    (hchar : (3 : K) ≠ 0) (F : MvPolynomial (Fin 5) K)
    (hF : F.IsHomogeneous 3) (x y : Fin 5 → K)
    (a b c : E) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : ∀ j, eval₂ i (fun k => i (x k) + a * i (y k)) (pderiv j F) = 0)
    (hb : ∀ j, eval₂ i (fun k => i (x k) + b * i (y k)) (pderiv j F) = 0)
    (hc : ∀ j, eval₂ i (fun k => i (x k) + c * i (y k)) (pderiv j F) = 0) :
    eval x F = 0 ∧ ∀ j, eval x (pderiv j F) = 0 := by
  have hgrad (j : Fin 5) : eval x (pderiv j F) = 0 := by
    have hdeg : (pderiv j F).totalDegree ≤ 2 := (hF.pderiv (i := j)).totalDegree_le
    have hz := three_zeros_line i x y (pderiv j F) hdeg a b c hab hac hbc
      (ha j) (hb j) (hc j) 0
    have he : eval₂ i (fun k => i (x k) + 0 * i (y k)) (pderiv j F) =
        i (eval x (pderiv j F)) := by
      simp only [zero_mul,add_zero]
      exact (eval₂_comp i x _).symm
    rw [he] at hz
    exact i.injective (by simpa using hz)
  refine ⟨?_,hgrad⟩
  have h := congrArg (eval x) hF.sum_X_mul_pderiv
  simp only [map_sum,map_mul,eval_X,hgrad,mul_zero,sum_const_zero,nsmul_eq_mul,map_natCast] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hchar

theorem no_three_singular_slopes_on_rational_line (i : K →+* E)
    (hchar : (3 : K) ≠ 0) (F : MvPolynomial (Fin 5) K)
    (hF : F.IsHomogeneous 3)
    (hn : ∀ x : Fin 5 → K, x ≠ 0 → eval x F = 0 →
      ∃ j, eval x (pderiv j F) ≠ 0)
    (x y : Fin 5 → K) (hx : x ≠ 0)
    (a b c : E) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ ((∀ j, eval₂ i (fun k => i (x k) + a * i (y k)) (pderiv j F) = 0) ∧
       (∀ j, eval₂ i (fun k => i (x k) + b * i (y k)) (pderiv j F) = 0) ∧
       (∀ j, eval₂ i (fun k => i (x k) + c * i (y k)) (pderiv j F) = 0)) := by
  rintro ⟨ha,hb,hc⟩
  obtain ⟨hz,hgrad⟩ := three_singular_slopes_rational_singular i hchar F hF x y a b c hab hac hbc ha hb hc
  obtain ⟨j,hj⟩ := hn x hx hz
  exact hj (hgrad j)

-- Rational descent by normalizing at a coordinate shared by three conjugates.
theorem conjugate_affine_line_descends (i : K →+* E) (σ : E ≃+* E)
    (hfixed : ∀ a : E, σ a = a → ∃ b : K, i b = a)
    (v w z : Fin 5 → E) (r s : Fin 5)
    (hvr : v r = 1) (hwr : w r = 1)
    (hv : ∀ j, σ (v j) = w j) (hw : ∀ j, σ (w j) = z j)
    (hvs : v s ≠ w s) (hzs : z s ≠ v s)
    (hline : ∃ a : E, ∀ j, z j = v j + a * (w j - v j)) :
    ∃ x y : Fin 5 → K, x ≠ 0 ∧
      ∀ j, v j = i (x j) + v s * i (y j) ∧
        w j = i (x j) + w s * i (y j) ∧
        z j = i (x j) + z s * i (y j) := by
  classical
  have hws : w s ≠ z s := by
    intro h
    apply hvs
    exact σ.injective (by rwa [hv,hw])
  obtain ⟨a,ha⟩ := hline
  have hd : w s - v s ≠ 0 := sub_ne_zero.mpr hvs.symm
  have hd' : z s - w s ≠ 0 := sub_ne_zero.mpr hws.symm
  let Y := fun j => (w j - v j) / (w s - v s)
  let X := fun j => v j - v s * Y j
  have hY (j : Fin 5) : σ (Y j) = Y j := by
    dsimp [Y]
    rw [map_div₀,map_sub,map_sub,hv,hw,hv,hw]
    field_simp [hd,hd']
    rw [ha j,ha s]
    ring
  have hX (j : Fin 5) : σ (X j) = X j := by
    dsimp [X]
    rw [map_sub,map_mul,hv,hv,hY]
    dsimp [Y]
    field_simp [hd]
    ring
  choose x hx using fun j => hfixed (X j) (hX j)
  choose y hy using fun j => hfixed (Y j) (hY j)
  refine ⟨x,y,?_,?_⟩
  · intro h
    have hxr := hx r
    rw [h] at hxr
    simp [X,Y,hvr,hwr] at hxr
  · intro j
    rw [hx,hy]
    dsimp [X,Y]
    refine ⟨?_,?_,?_⟩
    · ring
    · field_simp [hd]
      ring
    · rw [ha j,ha s]
      field_simp [hd]
      ring

theorem no_collinear_normalized_conjugate_singular_triple (i : K →+* E)
    (σ : E ≃+* E) (hfixed : ∀ a : E, σ a = a → ∃ b : K, i b = a)
    (hchar : (3 : K) ≠ 0)
    (F : MvPolynomial (Fin 5) K) (hF : F.IsHomogeneous 3)
    (hn : ∀ x : Fin 5 → K, x ≠ 0 → eval x F = 0 →
      ∃ j, eval x (pderiv j F) ≠ 0)
    (v w z : Fin 5 → E) (r s : Fin 5)
    (hvr : v r = 1) (hwr : w r = 1)
    (hv : ∀ j, σ (v j) = w j) (hw : ∀ j, σ (w j) = z j)
    (hvs : v s ≠ w s) (hzs : z s ≠ v s)
    (hgv : ∀ j, eval₂ i v (pderiv j F) = 0)
    (hgw : ∀ j, eval₂ i w (pderiv j F) = 0)
    (hgz : ∀ j, eval₂ i z (pderiv j F) = 0) :
    ¬ ∃ a : E, ∀ j, z j = v j + a * (w j - v j) := by
  intro hl
  obtain ⟨x,y,hxn,hxyz⟩ := conjugate_affine_line_descends i σ hfixed v w z r s hvr hwr hv hw hvs hzs hl
  have hws : w s ≠ z s := by
    intro h
    apply hvs
    exact σ.injective (by rwa [hv,hw])
  have ev : v = fun j => i (x j) + v s * i (y j) := funext fun j => (hxyz j).1
  have ew : w = fun j => i (x j) + w s * i (y j) := funext fun j => (hxyz j).2.1
  have ez : z = fun j => i (x j) + z s * i (y j) := funext fun j => (hxyz j).2.2
  apply no_three_singular_slopes_on_rational_line i hchar F hF hn x y hxn (v s) (w s) (z s) hvs hzs.symm hws
  exact ⟨fun j => by simpa only [← ev] using hgv j,
    fun j => by simpa only [← ew] using hgw j,
    fun j => by simpa only [← ez] using hgz j⟩

theorem normalized_conjugate_triple_independent (i : K →+* E)
    (σ : E ≃+* E) (hfixed : ∀ a : E, σ a = a → ∃ b : K, i b = a)
    (horder : ∀ a : E, σ (σ (σ a)) = a)
    (hmap : ∀ a : K, σ (i a) = i a)
    (hchar : (3 : K) ≠ 0) (F : MvPolynomial (Fin 5) K) (hF : F.IsHomogeneous 3)
    (hn : ∀ x : Fin 5 → K, x ≠ 0 → eval x F = 0 →
      ∃ j, eval x (pderiv j F) ≠ 0)
    (v : Fin 5 → E) (r : Fin 5) (hvr : v r = 1)
    (hnon : ∃ j, σ (v j) ≠ v j)
    (hgv : ∀ j, eval₂ i v (pderiv j F) = 0) :
    ∀ a b c : E, (∀ j, a * v j + b * σ (v j) + c * σ (σ (v j)) = 0) →
      a = 0 ∧ b = 0 ∧ c = 0 := by
  classical
  let w := fun j => σ (v j)
  let z := fun j => σ (w j)
  have hwr : w r = 1 := by simp [w,hvr]
  have hzr : z r = 1 := by simp [z,hwr]
  obtain ⟨s,hs⟩ := hnon
  have hvs : v s ≠ w s := hs.symm
  have hzs : z s ≠ v s := by
    intro h
    have h' := congrArg σ h
    change σ (σ (σ (v s))) = σ (v s) at h'
    rw [horder] at h'
    exact hs h'.symm
  have he (G : MvPolynomial (Fin 5) K) (u : Fin 5 → E) :
      σ (eval₂ i u G) = eval₂ i (fun j => σ (u j)) G := by
    change σ.toRingHom (eval₂Hom i u G) = eval₂Hom i _ G
    rw [map_eval₂Hom]
    have hi : σ.toRingHom.comp i = i := by ext a; exact hmap a
    rw [hi]
    rfl
  have hgw (j : Fin 5) : eval₂ i w (pderiv j F) = 0 := by
    rw [show eval₂ i w (pderiv j F) = σ (eval₂ i v (pderiv j F)) from (he _ _).symm,
      hgv j,map_zero]
  have hgz (j : Fin 5) : eval₂ i z (pderiv j F) = 0 := by
    rw [show eval₂ i z (pderiv j F) = σ (eval₂ i w (pderiv j F)) from (he _ _).symm,
      hgw j,map_zero]
  have hnl := no_collinear_normalized_conjugate_singular_triple i σ hfixed hchar F hF hn
    v w z r s hvr hwr (fun _ => rfl) (fun _ => rfl) hvs hzs hgv hgw hgz
  intro a b c h
  change ∀ j, a * v j + b * w j + c * z j = 0 at h
  have hr := h r
  rw [hvr,hwr,hzr] at hr
  simp only [mul_one] at hr
  have hc : c = 0 := by
    by_contra hc
    apply hnl
    refine ⟨-b/c, fun j => ?_⟩
    field_simp [hc]
    linear_combination h j - hr * v j
  subst c
  have hab : a = -b := by linear_combination hr
  have hb : b = 0 := by
    have hh := h s
    rw [hab,zero_mul,add_zero] at hh
    have hprod : b * (w s - v s) = 0 := by linear_combination hh
    exact (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hvs.symm)
  exact ⟨by simp [hab,hb],hb,rfl⟩

end Green68ThreeSingularLine

namespace Green68CubicFrobeniusDescent
open Finset Polynomial
variable (p : ℕ) [Fact p.Prime] {E : Type*} [Field E] [Fintype E] [CharP E p]

theorem cubic_frobenius (i : ZMod p →+* E) (hc : Fintype.card E = p^3) :
    ∃ σ : E ≃+* E,
      (∀ a : E, σ (σ (σ a)) = a) ∧
      (∀ a : ZMod p, σ (i a) = i a) ∧
      (∀ a : E, σ a = a → ∃ b : ZMod p, i b = a) := by
  classical
  have hord (x : E) : frobenius E p (frobenius E p (frobenius E p x)) = x := by
    simp only [frobenius_def,←pow_mul]
    rw [show p*p*p=p^3 by ring,←hc,FiniteField.pow_card]
  have hinj : Function.Injective (frobenius E p) := (frobenius E p).injective
  have hsurj : Function.Surjective (frobenius E p) := fun x =>
    ⟨frobenius E p (frobenius E p x),hord x⟩
  let σ : E ≃+* E := RingEquiv.ofBijective (frobenius E p) ⟨hinj,hsurj⟩
  have hσ (a : E) : σ a = a^p := rfl
  have hσi (a : ZMod p) : σ (i a) = i a := by
    rw [hσ,←map_pow,ZMod.pow_card]
  let R := (univ : Finset E).filter fun a=>σ a=a
  let I := (univ : Finset (ZMod p)).image i
  have hI : I.card=p := by
    rw [show I.card=(univ : Finset (ZMod p)).card from card_image_of_injective _ i.injective]
    simp [ZMod.card]
  have hIR : I⊆R := by
    intro a ha
    obtain ⟨x,hx,rfl⟩:=mem_image.mp ha
    exact mem_filter.mpr ⟨mem_univ _,hσi x⟩
  have hR : R.card≤p := by
    let P : E[X] := X^p-X
    have hp1 : 1<p := (Fact.out : p.Prime).one_lt
    have hP : P≠0 := FiniteField.X_pow_card_sub_X_ne_zero E hp1
    have hdeg : P.natDegree=p := FiniteField.X_pow_card_sub_X_natDegree_eq E hp1
    rw [←hdeg]
    apply card_le_degree_of_subset_roots
    intro x hx
    have hx' : x∈R := hx
    have hh := (mem_filter.mp hx').2
    apply (mem_roots hP).mpr
    change P.eval x=0
    simp [P,←hσ,hh]
  have hRI : R=I := eq_of_subset_of_card_le hIR (hR.trans_eq hI.symm) |>.symm
  have hfixed (a:E) (ha:σ a=a) : ∃ b:ZMod p,i b=a := by
    have h : a∈R := mem_filter.mpr ⟨mem_univ _,ha⟩
    rw [hRI] at h
    obtain ⟨b,_,hb⟩:=mem_image.mp h
    exact ⟨b,hb⟩
  exact ⟨σ,hord,hσi,hfixed⟩

end Green68CubicFrobeniusDescent
namespace Green68CubicSingularOrbit
open MvPolynomial Finset
variable {K E : Type*} [Field K] [Field E]

theorem homogeneous_eval₂_scale (i : K →+* E) (G : MvPolynomial (Fin 5) K) {n : ℕ}
    (hn : G.IsHomogeneous n) (a : E) (v : Fin 5 → E) :
    eval₂ i (a • v) G = a^n * eval₂ i v G := by
  rw [eval₂_eq',eval₂_eq',Finset.mul_sum]
  apply sum_congr rfl
  intro m hm
  have hdeg : m.degree = n := by rw [Finsupp.degree_eq_weight_one]; exact hn (mem_support_iff.mp hm)
  have hsum : (∑ j : Fin 5, m j) = n := by
    rw [← Finsupp.degree_eq_sum]
    exact hdeg
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,hsum]
  ring

theorem cubic_extension_singular_three_independent (p : ℕ) [Fact p.Prime]
    [Fintype E] [CharP E p] (i : ZMod p →+* E) (hc : Fintype.card E = p^3)
    (hp : 3 < p) (F : MvPolynomial (Fin 5) (ZMod p)) (hF : F.IsHomogeneous 3)
    (hn : ∀ x : Fin 5 → ZMod p, x ≠ 0 → eval x F = 0 →
      ∃ j, eval x (pderiv j F) ≠ 0)
    (v : Fin 5 → E) (hv : v ≠ 0) (hz : eval₂ i v F = 0)
    (hg : ∀ j, eval₂ i v (pderiv j F) = 0) :
    ∃ (r : Fin 5) (σ : E ≃+* E),
      v r ≠ 0 ∧
      (∀ a : E, σ (σ (σ a)) = a) ∧
      (∀ a : ZMod p, σ (i a) = i a) ∧
      (∀ a : E, σ a = a → ∃ b : ZMod p, i b = a) ∧
      ∀ a b c : E,
        (∀ j, a * (v j / v r) + b * σ (v j / v r) + c * σ (σ (v j / v r)) = 0) →
        a = 0 ∧ b = 0 ∧ c = 0 := by
  classical
  obtain ⟨r,hr⟩ : ∃ r, v r ≠ 0 := by
    by_contra! h
    apply hv
    funext j
    exact h j
  obtain ⟨σ,hord,hmap,hfixed⟩ := Green68CubicFrobeniusDescent.cubic_frobenius p i hc
  let u : Fin 5 → E := fun j => v j / v r
  have hu : u r = 1 := div_self hr
  have hscale : u = (v r)⁻¹ • v := by
    funext j
    simp [u,div_eq_mul_inv,mul_comm]
  have huz : eval₂ i u F = 0 := by
    rw [hscale,homogeneous_eval₂_scale i F hF,hz,mul_zero]
  have hug (j : Fin 5) : eval₂ i u (pderiv j F) = 0 := by
    rw [hscale,homogeneous_eval₂_scale i _ hF.pderiv,hg j,mul_zero]
  have hnon : ∃ j, σ (u j) ≠ u j := by
    by_contra! hh
    choose x hx using fun j => hfixed (u j) (hh j)
    have hxn : x ≠ 0 := by
      intro h
      have hr' := hx r
      rw [h,hu] at hr'
      simpa using hr'
    have hu' : u = fun j => i (x j) := funext fun j => (hx j).symm
    have hxz : eval x F = 0 := by
      apply i.injective
      rw [map_zero,eval₂_comp]
      simpa [hu',Function.comp_def] using huz
    obtain ⟨j,hj⟩ := hn x hxn hxz
    apply hj
    apply i.injective
    rw [map_zero,eval₂_comp]
    simpa [hu',Function.comp_def] using hug j
  have hchar : (3 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 3 := (CharP.cast_eq_zero_iff (ZMod p) p 3).mp h
    exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) hd)
  refine ⟨r,σ,hr,hord,hmap,hfixed,?_⟩
  exact Green68ThreeSingularLine.normalized_conjugate_triple_independent i σ hfixed hord hmap hchar
    F hF hn u r hu hnon hug

end Green68CubicSingularOrbit

namespace Green68CubicOrbitRationalPlane
variable {K E : Type*} [Field K] [Field E]

theorem quadratic_three_roots (a b c x y z : E)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : a+b*x+c*x^2=0) (hy : a+b*y+c*y^2=0) (hz : a+b*z+c*z^2=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  have h1 : (x-y)*(b+c*(x+y))=0 := by linear_combination hx-hy
  have h2 : (x-z)*(b+c*(x+z))=0 := by linear_combination hx-hz
  have h1' := (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hxy)
  have h2' := (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hxz)
  have hc : c*(y-z)=0 := by linear_combination h1'-h2'
  have hc' := (mul_eq_zero.mp hc).resolve_right (sub_ne_zero.mpr hyz)
  subst c
  simp only [zero_mul,add_zero] at h1' hx
  exact ⟨by simpa [h1'] using hx,h1',rfl⟩

theorem trace_plane (i : K →+* E) (σ : E ≃+* E)
    (horder : ∀ a : E, σ (σ (σ a)) = a)
    (hfixed : ∀ a : E, σ a = a → ∃ b : K, i b = a)
    (hmap : ∀ b : K, σ (i b) = i b)
    (θ : E) (hθ : θ ≠ σ θ)
    (v : Fin 5 → E)
    (hind : ∀ a b c : E, (∀ j, a*v j+b*σ (v j)+c*σ (σ (v j))=0) →
      a=0 ∧ b=0 ∧ c=0) :
    ∃ X Y Z : Fin 5 → K,
      (∀ j, i (X j)=v j+σ (v j)+σ (σ (v j))) ∧
      (∀ j, i (Y j)=θ*v j+σ θ*σ (v j)+σ (σ θ)*σ (σ (v j))) ∧
      (∀ j, i (Z j)=θ^2*v j+(σ θ)^2*σ (v j)+(σ (σ θ))^2*σ (σ (v j))) ∧
      (∀ a b c : E, (∀ j,a*i (X j)+b*i (Y j)+c*i (Z j)=0) → a=0 ∧ b=0 ∧ c=0) ∧
      ∀ a b c : K, (a,b,c) ≠ (0,0,0) →
       i a+i b*θ+i c*θ^2 ≠ 0 := by
  classical
  have hθ' : σ θ ≠ σ (σ θ) := fun h => hθ (σ.injective h)
  have hθ'' : θ ≠ σ (σ θ) := by
    intro h
    have hh := congrArg σ h
    rw [horder] at hh
    exact hθ hh.symm
  let X' := fun j => v j+σ (v j)+σ (σ (v j))
  let Y' := fun j => θ*v j+σ θ*σ (v j)+σ (σ θ)*σ (σ (v j))
  let Z' := fun j => θ^2*v j+(σ θ)^2*σ (v j)+(σ (σ θ))^2*σ (σ (v j))
  have hX (j : Fin 5) : σ (X' j)=X' j := by dsimp [X']; rw [map_add,map_add,horder]; ring
  have hY (j : Fin 5) : σ (Y' j)=Y' j := by
    dsimp [Y']; simp only [map_add,map_mul,horder]; ring
  have hZ (j : Fin 5) : σ (Z' j)=Z' j := by
    dsimp [Z']; simp only [map_add,map_mul,map_pow,horder]; ring
  choose X hX using fun j => hfixed (X' j) (hX j)
  choose Y hY using fun j => hfixed (Y' j) (hY j)
  choose Z hZ using fun j => hfixed (Z' j) (hZ j)
  refine ⟨X,Y,Z,hX,hY,hZ,?_,?_⟩
  · intro a b c h
    obtain ⟨hx,hy,hz⟩ := hind (a+b*θ+c*θ^2) (a+b*σ θ+c*(σ θ)^2)
        (a+b*σ (σ θ)+c*(σ (σ θ))^2) (fun j => by
          have hh := h j
          rw [hX,hY,hZ] at hh
          dsimp [X',Y',Z'] at hh
          linear_combination hh)
    exact quadratic_three_roots a b c θ (σ θ) (σ (σ θ)) hθ hθ'' hθ' hx hy hz
  · intro a b c hne hzero
    have h1 := congrArg σ hzero
    simp only [map_add,map_mul,map_pow,hmap,map_zero] at h1
    have h2 := congrArg σ h1
    simp only [map_add,map_mul,map_pow,hmap,map_zero] at h2
    obtain ⟨ha,hb,hc⟩ := quadratic_three_roots (i a) (i b) (i c) θ (σ θ) (σ (σ θ))
      hθ hθ'' hθ' hzero h1 h2
    have ha' : a=0 := i.injective (by simpa using ha)
    have hb' : b=0 := i.injective (by simpa using hb)
    have hc' : c=0 := i.injective (by simpa using hc)
    exact hne (by simp [ha',hb',hc'])

theorem trace_coordinate_surjective [Fintype E] [Fintype K]
    (i : K →+* E) (σ : E ≃+* E)
    (horder : ∀ a : E, σ (σ (σ a)) = a)
    (hmap : ∀ a : K, σ (i a) = i a)
    (θ : E) (hθ : θ ≠ σ θ)
    (hc : Fintype.card E = Fintype.card K ^ 3) :
    ∀ u : E, ∃ a b c : K, i a+i b*θ+i c*θ^2=u := by
  classical
  have hθ' : σ θ ≠ σ (σ θ) := fun h => hθ (σ.injective h)
  have hθ'' : θ ≠ σ (σ θ) := by
    intro h
    have hh := congrArg σ h
    rw [horder] at hh
    exact hθ hh.symm
  let f : K × K × K → E := fun z => i z.1+i z.2.1*θ+i z.2.2*θ^2
  have hi : Function.Injective f := by
    rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ h
    dsimp [f] at h
    have hz : i (a-a')+i (b-b')*θ+i (c-c')*θ^2=0 := by
      simp only [map_sub]
      linear_combination h
    have h1 := congrArg σ hz
    simp only [map_add,map_mul,map_pow,hmap,map_zero] at h1
    have h2 := congrArg σ h1
    simp only [map_add,map_mul,map_pow,hmap,map_zero] at h2
    obtain ⟨ha,hb,hc⟩ := quadratic_three_roots _ _ _ θ (σ θ) (σ (σ θ)) hθ hθ'' hθ' hz h1 h2
    have ha' : a=a' := sub_eq_zero.mp (i.injective (by simpa using ha))
    have hb' : b=b' := sub_eq_zero.mp (i.injective (by simpa using hb))
    have hc' : c=c' := sub_eq_zero.mp (i.injective (by simpa using hc))
    simp [ha',hb',hc']
  have hcard : Fintype.card (K × K × K) = Fintype.card E := by simp [hc,pow_succ,mul_assoc]
  have hs := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,hcard⟩).2
  intro u
  obtain ⟨⟨a,b,c⟩,h⟩ := hs u
  exact ⟨a,b,c,h⟩

end Green68CubicOrbitRationalPlane

namespace Green68CubicOrbitAnnihilator
open Finset
variable {K E : Type*} [Field K] [Field E]

theorem two_complement_vectors [Fintype K] (i : K →+* E) (X Y Z : Fin 5 → K)
    (hind : ∀ a b c : E, (∀ j,a*i (X j)+b*i (Y j)+c*i (Z j)=0) → a=0 ∧ b=0 ∧ c=0) :
    ∃ U W : Fin 5 → K, ∀ q : Fin 5 → E,
      (∑ j, i (X j)*q j)=0 →
      (∑ j, i (Y j)*q j)=0 →
      (∑ j, i (Z j)*q j)=0 →
      (∑ j, i (U j)*q j)=0 →
      (∑ j, i (W j)*q j)=0 →
      q=0 := by
  classical
  let f : Fin 3 → (Fin 5 → K) := ![X,Y,Z]
  have hlin : LinearIndependent K f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    obtain ⟨h0,h1,h2⟩ := hind (i (g 0)) (i (g 1)) (i (g 2)) (fun k => by
      have hh := congrFun hg k
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
        Pi.zero_apply] at hh
      change g 0*X k+(g 1*Y k+(g 2*Z k+0))=0 at hh
      have hh' := congrArg i hh
      simp only [map_add,map_mul,map_zero,add_zero] at hh'
      simpa [add_assoc] using hh')
    fin_cases j
    · exact i.injective (by simpa using h0)
    · exact i.injective (by simpa using h1)
    · exact i.injective (by simpa using h2)
  let J := Module.Basis.sumExtendIndex hlin
  letI : Fintype J := Fintype.ofFinite J
  let b := Module.Basis.sumExtend hlin
  have hcard : Fintype.card J = 2 := by
    have hc := Module.finrank_eq_card_basis b
    change Module.finrank K (Fin 5→K)=Fintype.card (Fin 3⊕J) at hc
    rw [Module.finrank_fintype_fun_eq_card] at hc
    simp only [Fintype.card_fin,Fintype.card_sum] at hc
    omega
  let e : J ≃ Fin 2 := Fintype.equivOfCardEq (by simpa using hcard)
  have hb (a : Fin 3) : b (Sum.inl a)=f a := by
    simp only [b,Module.Basis.sumExtend,Module.Basis.reindex_apply,Module.Basis.coe_extend]
    rfl
  refine ⟨b (Sum.inr (e.symm 0)),b (Sum.inr (e.symm 1)),?_⟩
  intro q hX hY hZ hU hW
  have hall (a : Fin 3 ⊕ J) : ∑ j, i (b a j)*q j = 0 := by
    rcases a with a | a
    · rw [hb]
      fin_cases a
      · exact hX
      · exact hY
      · exact hZ
    · have he : a=e.symm (e a) := (e.symm_apply_apply a).symm
      rw [he]
      generalize h : e a = k
      fin_cases k
      · exact hU
      · exact hW
  funext k
  let v : Fin 5 → K := Pi.single k 1
  have hr := b.sum_repr v
  have hr' (j : Fin 5) : ∑ a : Fin 3 ⊕ J, (b.repr v) a * b a j = v j := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hr j
  calc
    q k = ∑ j : Fin 5, i (v j)*q j := by
      rw [sum_eq_single k]
      · simp [v]
      · intro j hj hjk
        simp [v,Pi.single_apply,hjk]
      · simp
    _ = ∑ j : Fin 5, i (∑ a : Fin 3 ⊕ J, (b.repr v) a * b a j)*q j := by
      apply sum_congr rfl
      intro j hj
      rw [hr']
    _ = ∑ a : Fin 3 ⊕ J, i ((b.repr v) a) * (∑ j : Fin 5, i (b a j)*q j) := by
      simp only [map_sum,map_mul,sum_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro j hj
      ring
    _ = 0 := by simp [hall]

end Green68CubicOrbitAnnihilator

namespace Green68CubicOrbitTraceKernel
open Finset
variable {E K : Type*} [Field E] [Field K]

theorem trace_fixed (σ : E ≃+* E) (horder : ∀ a, σ (σ (σ a)) = a)
    (a : E) : σ (a + σ a + σ (σ a)) = a + σ a + σ (σ a) := by
  simp only [map_add,horder]
  ring

-- Two trace constraints always have a common nonzero kernel vector in a
-- cubic finite field extension; no choice of finite-field basis is required.
theorem two_trace_kernel [Fintype E] [Fintype K]
    (i : K →+* E) (σ : E ≃+* E) (horder : ∀ a, σ (σ (σ a)) = a)
    (hfixed : ∀ a : E, σ a = a → ∃ b : K, i b = a)
    (hc : Fintype.card K ^ 2 < Fintype.card E) (α β : E) :
    ∃ w : E, w ≠ 0 ∧
      α*w + σ (α*w) + σ (σ (α*w)) = 0 ∧
      β*w + σ (β*w) + σ (σ (β*w)) = 0 := by
  classical
  let tr : E → E := fun a => a + σ a + σ (σ a)
  choose r hr using fun a : E => hfixed (tr a) (trace_fixed σ horder a)
  let f : E → K × K := fun w => (r (α*w),r (β*w))
  have hni : ¬ Function.Injective f := by
    intro hi
    have h := Fintype.card_le_of_injective f hi
    rw [Fintype.card_prod,←pow_two] at h
    omega
  obtain ⟨u,v,he,hne⟩ := Function.not_injective_iff.mp hni
  refine ⟨u-v,sub_ne_zero.mpr hne,?_,?_⟩
  · have h := congrArg Prod.fst he
    change r (α*u) = r (α*v) at h
    have h' := congrArg i h
    rw [hr,hr] at h'
    dsimp [tr] at h'
    simp only [mul_sub,map_sub]
    linear_combination h'
  · have h := congrArg Prod.snd he
    change r (β*u) = r (β*v) at h
    have h' := congrArg i h
    rw [hr,hr] at h'
    dsimp [tr] at h'
    simp only [mul_sub,map_sub]
    linear_combination h'

-- Inverse of a conjugate converts the pairwise-product quadratic form
-- to a trace-linear constraint, since the norm factor is nonzero.
theorem conjugate_pairwise_quad_trace (σ : E ≃+* E)
    (horder : ∀ a, σ (σ (σ a)) = a) (α u : E) (hu : u ≠ 0) :
    α*u*σ u + σ α*σ u*σ (σ u) + σ (σ α)*σ (σ u)*u =
    (u*σ u*σ (σ u)) *
      (α/(σ (σ u)) + σ (α/(σ (σ u))) + σ (σ (α/(σ (σ u))))) := by
  simp only [map_div₀,horder]
  field_simp [hu, (map_ne_zero σ).mpr hu,(map_ne_zero σ).mpr ((map_ne_zero σ).mpr hu)] <;> ring

theorem two_pairwise_quads_have_nonzero_zero [Fintype E] [Fintype K]
    (i : K →+* E) (σ : E ≃+* E) (horder : ∀ a, σ (σ (σ a)) = a)
    (hfixed : ∀ a : E, σ a = a → ∃ b : K, i b = a)
    (hc : Fintype.card K ^ 2 < Fintype.card E) (α β : E) :
    ∃ u : E, u ≠ 0 ∧
      α*u*σ u + σ α*σ u*σ (σ u) + σ (σ α)*σ (σ u)*u = 0 ∧
      β*u*σ u + σ β*σ u*σ (σ u) + σ (σ β)*σ (σ u)*u = 0 := by
  obtain ⟨w,hw,ha,hb⟩ := two_trace_kernel i σ horder hfixed hc α β
  let u := σ w⁻¹
  have hu : u ≠ 0 := (map_ne_zero σ).mpr (inv_ne_zero hw)
  have hwu : (σ (σ u))⁻¹ = w := by
    dsimp [u]
    rw [horder,inv_inv]
  refine ⟨u,hu,?_,?_⟩
  · rw [conjugate_pairwise_quad_trace σ horder α u hu]
    simp only [div_eq_mul_inv,hwu,ha,mul_zero]
  · rw [conjugate_pairwise_quad_trace σ horder β u hu]
    simp only [div_eq_mul_inv,hwu,hb,mul_zero]

end Green68CubicOrbitTraceKernel
namespace Green68CubicOrbitAnnihilatorKernel
open Finset
variable {K E : Type*} [Field K] [Field E] [Fintype K] [Fintype E]

theorem trace_quad_sum (i : K →+* E) (σ : E ≃+* E)
    (hmap : ∀ a : K, σ (i a)=i a)
    (U : Fin 5 → K) (α : Fin 5 → E) (u : E) :
    let A := ∑ j, i (U j)*α j
    (∑ j, i (U j)*(α j*u*σ u+σ (α j)*σ u*σ (σ u)+
      σ (σ (α j))*σ (σ u)*u)) =
    A*u*σ u+σ A*σ u*σ (σ u)+σ (σ A)*σ (σ u)*u := by
  dsimp only
  simp only [map_sum,map_mul,hmap,sum_mul,Finset.sum_add_distrib,mul_add]
  simp only [mul_assoc]

theorem trace_quad_vector_kernel (i : K →+* E) (σ : E ≃+* E)
    (horder : ∀ a, σ (σ (σ a))=a)
    (hmap : ∀ a : K, σ (i a)=i a)
    (hfixed : ∀ a : E, σ a=a → ∃ b : K, i b=a)
    (hc : Fintype.card K ^ 2 < Fintype.card E)
    (X Y Z : Fin 5 → K)
    (hind : ∀ a b c : E, (∀ j,a*i (X j)+b*i (Y j)+c*i (Z j)=0) →
      a=0 ∧ b=0 ∧ c=0)
    (α : Fin 5 → E)
    (hplane : ∀ u : E,
      let q := fun j => α j*u*σ u+σ (α j)*σ u*σ (σ u)+σ (σ (α j))*σ (σ u)*u
      (∑ j, i (X j)*q j)=0 ∧ (∑ j, i (Y j)*q j)=0 ∧ (∑ j, i (Z j)*q j)=0) :
    ∃ u : E, u≠0 ∧ ∀ j : Fin 5,
      α j*u*σ u+σ (α j)*σ u*σ (σ u)+σ (σ (α j))*σ (σ u)*u=0 := by
  classical
  obtain ⟨U,W,hcomp⟩ := Green68CubicOrbitAnnihilator.two_complement_vectors i X Y Z hind
  let A := ∑ j, i (U j)*α j
  let B := ∑ j, i (W j)*α j
  obtain ⟨u,hu,hA,hB⟩ := Green68CubicOrbitTraceKernel.two_pairwise_quads_have_nonzero_zero
    i σ horder hfixed hc A B
  let q : Fin 5 → E := fun j=>α j*u*σ u+σ (α j)*σ u*σ (σ u)+σ (σ (α j))*σ (σ u)*u
  obtain ⟨hX,hY,hZ⟩ := hplane u
  have hU : ∑ j, i (U j)*q j = 0 := (trace_quad_sum i σ hmap U α u).trans hA
  have hW : ∑ j, i (W j)*q j = 0 := (trace_quad_sum i σ hmap W α u).trans hB
  have hq := hcomp q hX hY hZ hU hW
  exact ⟨u,hu,fun j=>congrFun hq j⟩

end Green68CubicOrbitAnnihilatorKernel

namespace Green68CubicOrbitRestriction
open MvPolynomial Finset
variable {K E : Type*} [Field K] [Field E]

theorem eval_single_coeff {n : ℕ} (G : MvPolynomial (Fin 3) E)
    (hG : G.IsHomogeneous n) (k : Fin 3) :
    eval (Pi.single k 1) G = G.coeff (Finsupp.single k n) := by
  classical
  change eval₂ (RingHom.id E) (Pi.single k 1) G = _
  rw [eval₂_eq']
  have hpure : ∏ j : Fin 3, (Pi.single k (1:E) : Fin 3 → E) j ^ (Finsupp.single k n) j = 1 := by
    apply prod_eq_one
    intro j hj
    by_cases h : j=k
    · subst j
      simp
    · simp [Finsupp.single_apply,h,Pi.single_apply]
  have hz (m : Fin 3 →₀ ℕ) (hm : m ∈ G.support)
      (hne : m ≠ Finsupp.single k n) :
      G.coeff m * ∏ j : Fin 3, (Pi.single k (1:E) : Fin 3 → E) j ^ m j = 0 := by
    have hd : (∑ j : Fin 3, m j) = n := by
      rw [← Finsupp.degree_eq_sum,Finsupp.degree_eq_weight_one]
      exact hG (mem_support_iff.mp hm)
    have he : ∃ j : Fin 3, j ≠ k ∧ m j ≠ 0 := by
      by_contra! h
      apply hne
      ext j
      by_cases hj : j=k
      · subst j
        rw [Finsupp.single_eq_same]
        rw [sum_eq_single k] at hd
        · exact hd
        · intro i hi hik
          exact h i hik
        · simp
      · rw [Finsupp.single_eq_of_ne hj]
        exact h j hj
    obtain ⟨j,hjk,hj⟩ := he
    rw [prod_eq_zero (mem_univ j)]
    · simp
    · simp [Pi.single_apply,hjk,hj]
  by_cases hm : Finsupp.single k n ∈ G.support
  · rw [sum_eq_single (Finsupp.single k n)]
    · simp [hpure]
    · intro m hm hne
      simpa using hz m hm hne
    · simp [hm]
  · have hc : G.coeff (Finsupp.single k n) = 0 := by simpa [mem_support_iff] using hm
    rw [hc]
    apply sum_eq_zero
    intro m hs
    have hne : m ≠ Finsupp.single k n := fun h => hm (h ▸ hs)
    simpa using hz m hs hne

set_option maxHeartbeats 3000000 in
theorem cubic_axis_product (G : MvPolynomial (Fin 3) E)
    (hG : G.IsHomogeneous 3) (h3 : (3:E) ≠ 0)
    (hg : ∀ k j : Fin 3, eval (Pi.single k 1) (pderiv j G) = 0) :
    G = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => 1)
      (G.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => 1)) := by
  classical
  ext m
  rw [coeff_monomial]
  split
  next h => rw [h]
  next h =>
    by_contra hn
    have hm : m∈G.support := mem_support_iff.mpr hn
    have hd : (∑ j : Fin 3,m j)=3 := by
      rw [← Finsupp.degree_eq_sum,Finsupp.degree_eq_weight_one]
      exact hG (mem_support_iff.mp hm)
    have hd' : m 0+m 1+m 2=3 := by simpa [Fin.sum_univ_succ,add_assoc] using hd
    have he : ∃ k j : Fin 3, m=Finsupp.single k 2+Finsupp.single j 1 := by
      have h' : ¬ (m 0=1 ∧ m 1=1 ∧ m 2=1) := by
        intro hh
        apply h
        ext k
        fin_cases k <;> simp [hh.1,hh.2.1,hh.2.2]
      have hcases :
          (m 0=3 ∧ m 1=0 ∧ m 2=0) ∨
          (m 0=2 ∧ m 1=1 ∧ m 2=0) ∨
          (m 0=2 ∧ m 1=0 ∧ m 2=1) ∨
          (m 0=1 ∧ m 1=2 ∧ m 2=0) ∨
          (m 0=0 ∧ m 1=3 ∧ m 2=0) ∨
          (m 0=0 ∧ m 1=2 ∧ m 2=1) ∨
          (m 0=1 ∧ m 1=0 ∧ m 2=2) ∨
          (m 0=0 ∧ m 1=1 ∧ m 2=2) ∨
          (m 0=0 ∧ m 1=0 ∧ m 2=3) := by omega
      rcases hcases with hh | hh | hh | hh | hh | hh | hh | hh | hh
      · exact ⟨0,0,by ext k; fin_cases k <;> simp [Finsupp.single_apply,hh.1,hh.2.1,hh.2.2]⟩
      · exact ⟨0,1,by ext k; fin_cases k <;> simp [Finsupp.single_apply,hh.1,hh.2.1,hh.2.2]⟩
      · exact ⟨0,2,by ext k; fin_cases k <;> simp [Finsupp.single_apply,hh.1,hh.2.1,hh.2.2]⟩
      · exact ⟨1,0,by ext k; fin_cases k <;> simp [Finsupp.single_apply,hh.1,hh.2.1,hh.2.2]⟩
      · exact ⟨1,1,by ext k; fin_cases k <;> simp [Finsupp.single_apply,hh.1,hh.2.1,hh.2.2]⟩
      · exact ⟨1,2,by ext k; fin_cases k <;> simp [Finsupp.single_apply,hh.1,hh.2.1,hh.2.2]⟩
      · exact ⟨2,0,by ext k; fin_cases k <;> simp [Finsupp.single_apply,hh.1,hh.2.1,hh.2.2]⟩
      · exact ⟨2,1,by ext k; fin_cases k <;> simp [Finsupp.single_apply,hh.1,hh.2.1,hh.2.2]⟩
      · exact ⟨2,2,by ext k; fin_cases k <;> simp [Finsupp.single_apply,hh.1,hh.2.1,hh.2.2]⟩
    obtain ⟨k,j,rfl⟩ := he
    have hh := hg k j
    rw [eval_single_coeff _ hG.pderiv,coeff_pderiv] at hh
    simp only [show (3:ℕ)-1=2 by decide] at hh
    by_cases hkj : k=j
    · subst j
      have hm3 : ((Finsupp.single k (2:ℕ) k : ℕ) : E)+1=3 := by
        rw [Finsupp.single_eq_same]
        norm_num
      rw [hm3] at hh
      exact hn ((mul_eq_zero.mp hh).resolve_right h3)
    · have hkj' : j≠k := Ne.symm hkj
      have hh' : G.coeff (Finsupp.single k 2+Finsupp.single j 1)=0 := by
        simpa [Finsupp.single_apply,hkj'] using hh
      exact hn hh'


theorem cubic_axis_eval_product (G : MvPolynomial (Fin 3) E)
    (hG : G.IsHomogeneous 3) (h3 : (3:E) ≠ 0)
    (hg : ∀ k j : Fin 3, eval (Pi.single k 1) (pderiv j G) = 0) :
    ∃ A : E, G = C A * X 0 * X 1 * X 2 ∧
       ∀ x : Fin 3 → E, eval x G = A*x 0*x 1*x 2 := by
  let d : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 1
  refine ⟨G.coeff d,?_,?_⟩
  · calc
      G = monomial d (G.coeff d) := cubic_axis_product G hG h3 hg
      _ = C (G.coeff d) * X 0 * X 1 * X 2 := by
        rw [monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        simp [d,Fin.prod_univ_succ]
        ring
  · intro x
    calc
      eval x G = eval x (monomial d (G.coeff d)) :=
        congrArg (eval x) (cubic_axis_product G hG h3 hg)
      _ = G.coeff d*x 0*x 1*x 2 := by
        rw [eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        simp [d,Fin.prod_univ_succ]
        ring

end Green68CubicOrbitRestriction
/- Rectangular restriction of a homogeneous cubic to a conjugate plane.
Credit @eetswa7 with OpenAI Dot agents. Local future reduction support. -/
namespace Green68RectangularConjugatePlane
open MvPolynomial Finset
variable {K E:Type*} [Field K] [Field E]

theorem rectForm_hom (V:Fin 3→Fin 5→E) (j:Fin 5) :
    (∑ a:Fin 3,C (V a j)*X a : MvPolynomial (Fin 3) E).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro a ha
  exact isHomogeneous_C_mul_X _ _

theorem rectSub_hom (i:K→+*E) (V:Fin 3→Fin 5→E) (F:MvPolynomial (Fin 5) K)
    {n:ℕ} (hF:F.IsHomogeneous n) :
    (bind₁ (fun j=>∑ a:Fin 3,C (V a j)*X a) (map i F)).IsHomogeneous n := by
  change (aeval (fun j=>∑ a:Fin 3,C (V a j)*X a) (map i F)).IsHomogeneous n
  simpa using (hF.map i).aeval _ (rectForm_hom V)

theorem rectForm_eval (V:Fin 3→Fin 5→E) (x:Fin 3→E) (j:Fin 5):
    eval x (∑ a:Fin 3,C (V a j)*X a)=∑ a:Fin 3,V a j*x a := by simp

theorem rectSub_eval_base (V:Fin 3→Fin 5→E)
    (P:MvPolynomial (Fin 5) E) (x:Fin 3→E):
    eval x (bind₁ (fun j=>∑ a:Fin 3,C (V a j)*X a) P)=
      eval (fun j=>∑ a:Fin 3,V a j*x a) P := by
  change eval₂Hom (RingHom.id E) x _=_
  rw [eval₂Hom_bind₁]
  change eval (fun j=>eval x (∑ a:Fin 3,C (V a j)*X a)) P=_
  simp only [rectForm_eval]

theorem rectSub_eval (i:K→+*E) (V:Fin 3→Fin 5→E)
    (F:MvPolynomial (Fin 5) K) (x:Fin 3→E):
    eval x (bind₁ (fun j=>∑ a:Fin 3,C (V a j)*X a) (map i F))=
      eval₂ i (fun j=>∑ a:Fin 3,V a j*x a) F := by
  rw [rectSub_eval_base,eval₂_eq_eval_map]

theorem rectSub_deriv_base (V:Fin 3→Fin 5→E)
    (P:MvPolynomial (Fin 5) E) (x:Fin 3→E) (j:Fin 3):
    eval x (pderiv j (bind₁ (fun k=>∑ a:Fin 3,C (V a k)*X a) P)) =
      ∑ k:Fin 5,V j k*eval (fun k=>∑ a:Fin 3,V a k*x a) (pderiv k P) := by
  classical
  let g (k:Fin 5):MvPolynomial (Fin 3) E:=∑ a:Fin 3,C (V a k)*X a
  let y : Fin 5→E:=fun k=>∑ a:Fin 3,V a k*x a
  have he (k:Fin 5):eval x (g k)=y k := rectForm_eval V x k
  have hb (Q:MvPolynomial (Fin 5) E):eval x (bind₁ g Q)=eval y Q := rectSub_eval_base V Q x
  change eval x (pderiv j (bind₁ g P))=∑ k:Fin 5,V j k*eval y (pderiv k P)
  induction P using MvPolynomial.induction_on with
  | C c=>simp
  | add f g' hf hg'=>simp [map_add,mul_add,sum_add_distrib] at hf hg' ⊢;rw [hf,hg']
  | mul_X f k hf=>
    have h:bind₁ g (f*X k)=bind₁ g f*g k:=by simp
    rw [h,pderiv_mul,map_add,map_mul,map_mul,hf,he,hb]
    have hd:pderiv j (g k)=C (V j k):=by
      simp only [g,map_sum,pderiv_C_mul,pderiv_X]
      rw [sum_eq_single j]
      · simp
      · intro a ha haj;simp [haj]
      · simp
    rw [hd,eval_C]
    simp only [pderiv_mul,map_add,map_mul,eval_X,mul_add,sum_add_distrib]
    rw [sum_mul]
    have hs:∑ l:Fin 5,V j l*(eval y f*eval y (pderiv l (X k)))=
        V j k*eval y f:=by
      rw [sum_eq_single k]
      · simp
      · intro a ha hak;simp [pderiv_X_of_ne (Ne.symm hak)]
      · simp
    rw [hs]
    congr 1
    · apply sum_congr rfl;intro a ha;ring
    · ring

theorem rectSub_deriv (i:K→+*E) (V:Fin 3→Fin 5→E)
    (F:MvPolynomial (Fin 5) K) (x:Fin 3→E) (j:Fin 3):
    eval x (pderiv j (bind₁ (fun k=>∑ a:Fin 3,C (V a k)*X a) (map i F))) =
      ∑ k:Fin 5,V j k*eval₂ i (fun k=>∑ a:Fin 3,V a k*x a) (pderiv k F) := by
  rw [rectSub_deriv_base]
  simp only [pderiv_map,←eval₂_eq_eval_map]

theorem rectSub_axis_singular (i:K→+*E) (V:Fin 3→Fin 5→E)
    (F:MvPolynomial (Fin 5) K) (a:Fin 3)
    (hV : eval₂ i (V a) F=0 ∧ ∀ k,eval₂ i (V a) (pderiv k F)=0) :
    eval (Pi.single a 1) (bind₁ (fun k=>∑ b:Fin 3,C (V b k)*X b) (map i F))=0 ∧
      ∀ j,eval (Pi.single a 1) (pderiv j (bind₁ (fun k=>∑ b:Fin 3,C (V b k)*X b) (map i F)))=0 := by
  classical
  have he:(fun k:Fin 5=>∑ b:Fin 3,V b k*(Pi.single a 1 : Fin 3→E) b)=V a := by
    funext k
    rw [sum_eq_single a]
    · simp
    · intro b hb hba;simp [Pi.single_eq_of_ne hba]
    · simp
  constructor
  · rw [rectSub_eval,he];exact hV.1
  · intro j
    rw [rectSub_deriv,he];simp [hV.2]
end Green68RectangularConjugatePlane
namespace Green68ConjugateQuadratic
open MvPolynomial Finset
open scoped BigOperators
variable {K E : Type*} [Field K] [Field E]

theorem vectors_nodup : ([![2,0,0], ![0,2,0], ![0,0,2], ![1,1,0], ![0,1,1], ![1,0,1]] : List (Fin 3 → Fin 3)).Nodup := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem vectors_cover (v : Fin 3 → Fin 3)
    (hv : (v 0).val+(v 1).val+(v 2).val=2) :
    v ∈ ([![2,0,0], ![0,2,0], ![0,0,2], ![1,1,0], ![0,1,1], ![1,0,1]] : List (Fin 3 → Fin 3)) := by
  revert v
  decide

theorem encode_apply (v : Fin 3 → Fin 3) (j : Fin 3) :
    (fun v : Fin 3 → Fin 3 => Finsupp.equivFunOnFinite.symm (fun j => (v j).val)) v j = (v j).val := rfl

theorem encode_inj : Function.Injective (fun v : Fin 3 → Fin 3 => Finsupp.equivFunOnFinite.symm (fun j => (v j).val)) := by
  intro v w h
  funext j
  apply Fin.ext
  exact congrArg (fun f : Fin 3 →₀ ℕ => f j) h

theorem term_eq (F : MvPolynomial (Fin 3) K) (v : Fin 3 → Fin 3) :
    (fun v : Fin 3 → Fin 3 => C (F.coeff (Finsupp.equivFunOnFinite.symm (fun j => (v j).val))) * X 0^(v 0).val * X 1^(v 1).val * X 2^(v 2).val) v = monomial ((fun v : Fin 3 → Fin 3 => Finsupp.equivFunOnFinite.symm (fun j => (v j).val)) v) (F.coeff ((fun v : Fin 3 → Fin 3 => Finsupp.equivFunOnFinite.symm (fun j => (v j).val)) v)) := by
  rw [monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [Fin.prod_univ_succ,encode_apply]
  ring

theorem support_covered (F : MvPolynomial (Fin 3) K)
    (hF : F.IsHomogeneous 2) :
    F.support ⊆ ([![2,0,0], ![0,2,0], ![0,0,2], ![1,1,0], ![0,1,1], ![1,0,1]] : List (Fin 3 → Fin 3)).toFinset.map ⟨(fun v : Fin 3 → Fin 3 => Finsupp.equivFunOnFinite.symm (fun j => (v j).val)),encode_inj⟩ := by
  classical
  intro m hm
  have hd := hF.degree_eq_sum_deg_support hm
  change 2 = m.sum (fun _ e => e) at hd
  rw [Finsupp.sum_fintype _ _ (fun _=>rfl)] at hd
  simp [Fin.sum_univ_succ] at hd
  have hmle : ∀ j : Fin 3, m j < 3 := by
    intro j
    fin_cases j
    · change m 0 < 3
      omega
    · change m 1 < 3
      omega
    · change m 2 < 3
      omega
  let v : Fin 3 → Fin 3 := fun j => ⟨m j,hmle j⟩
  have hv : v ∈ ([![2,0,0], ![0,2,0], ![0,0,2], ![1,1,0], ![0,1,1], ![1,0,1]] : List (Fin 3 → Fin 3)) := vectors_cover v (by
    change m 0+m 1+m 2=2
    omega)
  refine Finset.mem_map.mpr ⟨v,List.mem_toFinset.mpr hv,?_⟩
  ext j
  rfl

theorem expansion (F : MvPolynomial (Fin 3) K) (hF : F.IsHomogeneous 2) :
    F = (([![2,0,0], ![0,2,0], ![0,0,2], ![1,1,0], ![0,1,1], ![1,0,1]] : List (Fin 3 → Fin 3)).map ((fun v : Fin 3 → Fin 3 => C (F.coeff (Finsupp.equivFunOnFinite.symm (fun j => (v j).val))) * X 0^(v 0).val * X 1^(v 1).val * X 2^(v 2).val))).sum := by
  classical
  rw [← List.sum_toFinset _ vectors_nodup]
  calc
    F = ∑ m ∈ F.support, monomial m (F.coeff m) := (F.support_sum_monomial_coeff).symm
    _ = ∑ m ∈ ([![2,0,0], ![0,2,0], ![0,0,2], ![1,1,0], ![0,1,1], ![1,0,1]] : List (Fin 3 → Fin 3)).toFinset.map ⟨(fun v : Fin 3 → Fin 3 => Finsupp.equivFunOnFinite.symm (fun j => (v j).val)),encode_inj⟩,
        monomial m (F.coeff m) := by
      apply Finset.sum_subset (support_covered F hF)
      intro m hm hnot
      simp [MvPolynomial.notMem_support_iff.mp hnot]
    _ = ∑ v ∈ ([![2,0,0], ![0,2,0], ![0,0,2], ![1,1,0], ![0,1,1], ![1,0,1]] : List (Fin 3 → Fin 3)).toFinset, monomial ((fun v : Fin 3 → Fin 3 => Finsupp.equivFunOnFinite.symm (fun j => (v j).val)) v) (F.coeff ((fun v : Fin 3 → Fin 3 => Finsupp.equivFunOnFinite.symm (fun j => (v j).val)) v)) := by
      rw [Finset.sum_map]
      rfl
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v hv
      exact (term_eq F v).symm


set_option maxHeartbeats 2000000 in
theorem expansion_six (G : MvPolynomial (Fin 3) K) (hG : G.IsHomogeneous 2) :
    G = C ((G.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin 3 => ((![2,0,0] : Fin 3 → Fin 3) j).val)))) * X 0^2 + C ((G.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin 3 => ((![0,2,0] : Fin 3 → Fin 3) j).val)))) * X 1^2 +
        C ((G.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin 3 => ((![0,0,2] : Fin 3 → Fin 3) j).val)))) * X 2^2 + C ((G.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin 3 => ((![1,1,0] : Fin 3 → Fin 3) j).val)))) * X 0 * X 1 +
        C ((G.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin 3 => ((![0,1,1] : Fin 3 → Fin 3) j).val)))) * X 1 * X 2 + C ((G.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin 3 => ((![1,0,1] : Fin 3 → Fin 3) j).val)))) * X 0 * X 2 := by
  conv_lhs => rw [expansion G hG]
  simp
  ring

theorem eval_six (G : MvPolynomial (Fin 3) K) (hG : G.IsHomogeneous 2) (x : Fin 3 → K) :
    eval x G = (G.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin 3 => ((![2,0,0] : Fin 3 → Fin 3) j).val))) * (x 0)^2 + (G.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin 3 => ((![0,2,0] : Fin 3 → Fin 3) j).val))) * (x 1)^2 +
        (G.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin 3 => ((![0,0,2] : Fin 3 → Fin 3) j).val))) * (x 2)^2 + (G.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin 3 => ((![1,1,0] : Fin 3 → Fin 3) j).val))) * x 0 * x 1 +
        (G.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin 3 => ((![0,1,1] : Fin 3 → Fin 3) j).val))) * x 1 * x 2 + (G.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin 3 => ((![1,0,1] : Fin 3 → Fin 3) j).val))) * x 0 * x 2 := by
  conv_lhs => rw [expansion_six G hG]
  simp

theorem axis_zero_cross_form (G : MvPolynomial (Fin 3) K) (hG : G.IsHomogeneous 2)
    (h0 : eval ![1,0,0] G = 0) (h1 : eval ![0,1,0] G = 0)
    (h2 : eval ![0,0,1] G = 0) :
    G = C (eval ![1,1,0] G) * X 0 * X 1 +
        C (eval ![0,1,1] G) * X 1 * X 2 +
        C (eval ![1,0,1] G) * X 2 * X 0 := by
  have hc0 : (G.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin 3 => ((![2,0,0] : Fin 3 → Fin 3) j).val))) = 0 := by simpa [eval_six G hG] using h0
  have hc1 : (G.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin 3 => ((![0,2,0] : Fin 3 → Fin 3) j).val))) = 0 := by simpa [eval_six G hG] using h1
  have hc2 : (G.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin 3 => ((![0,0,2] : Fin 3 → Fin 3) j).val))) = 0 := by simpa [eval_six G hG] using h2
  have h01 : eval ![1,1,0] G = (G.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin 3 => ((![1,1,0] : Fin 3 → Fin 3) j).val))) := by simp [eval_six G hG, hc0,hc1,hc2]
  have h12 : eval ![0,1,1] G = (G.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin 3 => ((![0,1,1] : Fin 3 → Fin 3) j).val))) := by simp [eval_six G hG, hc0,hc1,hc2]
  have h20 : eval ![1,0,1] G = (G.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin 3 => ((![1,0,1] : Fin 3 → Fin 3) j).val))) := by simp [eval_six G hG, hc0,hc1,hc2]
  rw [h01,h12,h20]
  conv_lhs => rw [expansion_six G hG,hc0,hc1,hc2]
  simp
  ring

theorem axis_zero_cross_eval (G : MvPolynomial (Fin 3) K) (hG : G.IsHomogeneous 2)
    (h0 : eval ![1,0,0] G = 0) (h1 : eval ![0,1,0] G = 0)
    (h2 : eval ![0,0,1] G = 0) (x : Fin 3 → K) :
    eval x G = (eval ![1,1,0] G) * x 0 * x 1 +
        (eval ![0,1,1] G) * x 1 * x 2 +
        (eval ![1,0,1] G) * x 2 * x 0 := by
  conv_lhs => rw [axis_zero_cross_form G hG h0 h1 h2]
  simp

/- The evaluations at pairwise sums cycle under an automorphism fixing all
coefficients of the original polynomial. -/
theorem pair_values_cycle {ι : Type*} (i : K →+* E) (σ : E ≃+* E)
    (hfix : ∀ a : K, σ (i a) = i a) (Q : MvPolynomial ι K)
    (v₀ v₁ v₂ : ι → E)
    (h01 : ∀ j, σ (v₀ j) = v₁ j)
    (h12 : ∀ j, σ (v₁ j) = v₂ j)
    (h20 : ∀ j, σ (v₂ j) = v₀ j) :
    σ (eval₂ i (v₀ + v₁) Q) = eval₂ i (v₁ + v₂) Q ∧
    σ (eval₂ i (v₁ + v₂) Q) = eval₂ i (v₂ + v₀) Q ∧
    σ (eval₂ i (v₂ + v₀) Q) = eval₂ i (v₀ + v₁) Q := by
  have hcomp : σ.toRingHom.comp i = i := by ext a; exact hfix a
  have H (a b c d : ι → E) (ha : ∀ j, σ (a j)=c j)
      (hb : ∀ j, σ (b j)=d j) :
      σ (eval₂ i (a+b) Q) = eval₂ i (c+d) Q := by
    change σ.toRingHom (eval₂ i (a+b) Q) = _
    rw [eval₂_comp_left,hcomp]
    congr 1
    funext j
    simp [Function.comp_apply,Pi.add_apply,ha j,hb j]
  exact ⟨H _ _ _ _ h01 h12,H _ _ _ _ h12 h20,H _ _ _ _ h20 h01⟩

/- Restriction to the conjugate orbit plane of the original polynomial.
Pair-value links follow from linear substitution, and are left explicit
to allow the caller to use any coordinate realization of that plane. -/
theorem conjugate_cross_eval {ι : Type*} (i : K →+* E) (σ : E ≃+* E)
    (hfix : ∀ a : K, σ (i a) = i a) (Q : MvPolynomial ι K)
    (v₀ v₁ v₂ : ι → E)
    (h01 : ∀ j, σ (v₀ j) = v₁ j)
    (h12 : ∀ j, σ (v₁ j) = v₂ j)
    (h20 : ∀ j, σ (v₂ j) = v₀ j)
    (G : MvPolynomial (Fin 3) E) (hG : G.IsHomogeneous 2)
    (h0 : eval ![1,0,0] G = 0) (h1 : eval ![0,1,0] G = 0)
    (h2 : eval ![0,0,1] G = 0)
    (hpair01 : eval ![1,1,0] G = eval₂ i (v₀+v₁) Q)
    (hpair12 : eval ![0,1,1] G = eval₂ i (v₁+v₂) Q)
    (hpair20 : eval ![1,0,1] G = eval₂ i (v₂+v₀) Q)
    (x : Fin 3 → E) :
    let a := eval₂ i (v₀+v₁) Q
    eval x G = a*x 0*x 1 + σ a*x 1*x 2 + σ (σ a)*x 2*x 0 := by
  have hcycle := pair_values_cycle i σ hfix Q v₀ v₁ v₂ h01 h12 h20
  dsimp only
  rw [axis_zero_cross_eval G hG h0 h1 h2,hpair01,hpair12,hpair20,
    ←hcycle.2.1,←hcycle.1]

theorem conjugate_cross_of_restriction {ι : Type*} (i : K →+* E) (σ : E ≃+* E)
    (hfix : ∀ a : K, σ (i a) = i a) (Q : MvPolynomial ι K)
    (v₀ v₁ v₂ : ι → E)
    (h01 : ∀ j, σ (v₀ j) = v₁ j)
    (h12 : ∀ j, σ (v₁ j) = v₂ j)
    (h20 : ∀ j, σ (v₂ j) = v₀ j)
    (G : MvPolynomial (Fin 3) E) (hG : G.IsHomogeneous 2)
    (hz0 : eval₂ i v₀ Q = 0) (hz1 : eval₂ i v₁ Q = 0)
    (hz2 : eval₂ i v₂ Q = 0)
    (hlink : ∀ x : Fin 3 → E, eval x G =
      eval₂ i (fun j => x 0 * v₀ j + x 1 * v₁ j + x 2 * v₂ j) Q)
    (x : Fin 3 → E) :
    let a := eval₂ i (v₀+v₁) Q
    eval x G = a*x 0*x 1 + σ a*x 1*x 2 + σ (σ a)*x 2*x 0 := by
  apply conjugate_cross_eval i σ hfix Q v₀ v₁ v₂ h01 h12 h20 G hG _ _ _ _ _ _ x
  · simpa [hlink] using hz0
  · simpa [hlink] using hz1
  · simpa [hlink] using hz2
  · rw [hlink]
    congr 1
    funext j
    simp
  · rw [hlink]
    congr 1
    funext j
    simp
  · rw [hlink]
    congr 1
    funext j
    simp [Pi.add_apply,add_comm]

end Green68ConjugateQuadratic


namespace Green68CubicOrbitNormPlane
open MvPolynomial Finset
variable {K E : Type*} [Field K] [Field E] [Fintype K] [Fintype E]

-- If a cubic with no rational singular point has a three-element noncollinear
-- singular orbit, the rational plane spanned by it has anisotropic norm cubic
-- restriction. A zero restriction would force a rational singular point.
set_option maxHeartbeats 4000000 in
theorem conjugate_plane_anisotropic
    (i : K →+* E) (σ : E ≃+* E)
    (horder : ∀ a, σ (σ (σ a))=a)
    (hmap : ∀ a : K, σ (i a)=i a)
    (hfixed : ∀ a : E, σ a=a → ∃ b : K, i b=a)
    (hc : Fintype.card E = Fintype.card K ^ 3)
    (h3 : (3:K) ≠ 0)
    (θ : E) (hθ : θ ≠ σ θ)
    (F : MvPolynomial (Fin 5) K) (hF : F.IsHomogeneous 3)
    (hn : ∀ x : Fin 5 → K, x ≠ 0 → eval x F = 0 →
      ∃ j, eval x (pderiv j F) ≠ 0)
    (v : Fin 5 → E)
    (hv : eval₂ i v F=0 ∧ ∀ j,eval₂ i v (pderiv j F)=0)
    (hind : ∀ a b c : E, (∀ j,a*v j+b*σ (v j)+c*σ (σ (v j))=0) →
      a=0 ∧ b=0 ∧ c=0) :
    ∃ X Y Z : Fin 5 → K, (∀ a b c : E, (∀ j,a*i (X j)+b*i (Y j)+c*i (Z j)=0) →
      a=0 ∧ b=0 ∧ c=0) ∧
      ∀ a b c : K, (a,b,c) ≠ (0,0,0) → eval (a • X + b • Y + c • Z) F ≠ 0 := by
  classical
  let w := fun j => σ (v j)
  let z := fun j => σ (w j)
  let V : Fin 3 → Fin 5 → E := ![v,w,z]
  let G : MvPolynomial (Fin 3) E := bind₁ (fun j=>∑ a:Fin 3,C (V a j)*X a) (map i F)
  have he (P : MvPolynomial (Fin 5) K) (x : Fin 5 → E) :
      σ (eval₂ i x P) = eval₂ i (fun j=>σ (x j)) P := by
    change σ.toRingHom (eval₂Hom i x P) = eval₂Hom i _ P
    rw [map_eval₂Hom]
    have hi : σ.toRingHom.comp i = i := by ext a; exact hmap a
    rw [hi]
    rfl
  have hw : eval₂ i w F=0 ∧ ∀ j,eval₂ i w (pderiv j F)=0 := by
    refine ⟨?_,?_⟩
    · rw [show eval₂ i w F=σ (eval₂ i v F) from (he F v).symm,hv.1,map_zero]
    · intro j
      rw [show eval₂ i w (pderiv j F)=σ (eval₂ i v (pderiv j F)) from (he _ _).symm,hv.2 j,map_zero]
  have hz : eval₂ i z F=0 ∧ ∀ j,eval₂ i z (pderiv j F)=0 := by
    refine ⟨?_,?_⟩
    · rw [show eval₂ i z F=σ (eval₂ i w F) from (he F w).symm,hw.1,map_zero]
    · intro j
      rw [show eval₂ i z (pderiv j F)=σ (eval₂ i w (pderiv j F)) from (he _ _).symm,hw.2 j,map_zero]
  have hV (a : Fin 3) : eval₂ i (V a) F=0 ∧ ∀ j,eval₂ i (V a) (pderiv j F)=0 := by
    fin_cases a
    · exact hv
    · exact hw
    · exact hz
  have hG := Green68RectangularConjugatePlane.rectSub_hom i V F hF
  have hGa (a b : Fin 3) : eval (Pi.single a 1) (pderiv b G)=0 :=
    (Green68RectangularConjugatePlane.rectSub_axis_singular i V F a (hV a)).2 b
  have h3E : (3:E)≠0 := by
    intro h
    apply h3
    apply i.injective
    simpa only [map_ofNat,map_zero] using h
  obtain ⟨A,hA,hAval⟩ := Green68CubicOrbitRestriction.cubic_axis_eval_product G hG h3E hGa
  obtain ⟨P,Q,R,hP,hQ,hR,hPQR,hcoef⟩ :=
    Green68CubicOrbitRationalPlane.trace_plane i σ horder hfixed hmap θ hθ v hind
  let S : E → Fin 5 → E := fun u j => v j*u+w j*σ u+z j*σ (σ u)
  have hs_eval (L : MvPolynomial (Fin 5) K) (u : E) :
      eval ![u,σ u,σ (σ u)] (bind₁ (fun j=>∑ a:Fin 3,C (V a j)*X a) (map i L)) =
      eval₂ i (S u) L := by
    rw [Green68RectangularConjugatePlane.rectSub_eval]
    congr 1
    funext j
    simp [S,V,Fin.sum_univ_succ,add_assoc]
  have hS_rational (a b c : K) :
      S (i a+i b*θ+i c*θ^2) = fun j => i ((a • P+b • Q+c • R) j) := by
    funext j
    simp only [S,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,map_pow,hmap,hP,hQ,hR]
    dsimp [w,z]
    ring
  have hAval' (u : E) : eval₂ i (S u) F = A*u*σ u*σ (σ u) := by
    rw [←hs_eval F u]
    exact hAval _
  have hAne : A ≠ 0 := by
    intro hAz
    have hGz : G = 0 := by simp [hA,hAz]
    let α : Fin 5 → E := fun j => eval₂ i (v+w) (pderiv j F)
    let T (k : Fin 5) : MvPolynomial (Fin 3) E :=
      bind₁ (fun j=>∑ a:Fin 3,C (V a j)*X a) (map i (pderiv k F))
    have ht (u : E) (k : Fin 5) :
        eval₂ i (S u) (pderiv k F) =
        α k*u*σ u+σ (α k)*σ u*σ (σ u)+σ (σ (α k))*σ (σ u)*u := by
      rw [←hs_eval (pderiv k F) u]
      change eval ![u,σ u,σ (σ u)] (T k) = _
      apply Green68ConjugateQuadratic.conjugate_cross_of_restriction i σ hmap (pderiv k F)
        v w z (fun _=>rfl) (fun _=>rfl) (fun j=>horder (v j)) (T k)
      · exact Green68RectangularConjugatePlane.rectSub_hom i V _ hF.pderiv
      · exact hv.2 k
      · exact hw.2 k
      · exact hz.2 k
      · intro x
        change eval x (bind₁ _ _) = _
        rw [Green68RectangularConjugatePlane.rectSub_eval]
        congr 1
        funext j
        simp [V,Fin.sum_univ_succ,mul_comm,add_assoc]
    have hgrad_plane (u : E) (a : Fin 3) :
        ∑ j, V a j * eval₂ i (S u) (pderiv j F)=0 := by
      have hh := Green68RectangularConjugatePlane.rectSub_deriv i V F ![u,σ u,σ (σ u)] a
      change eval ![u,σ u,σ (σ u)] (pderiv a G) = _ at hh
      rw [hGz] at hh
      simp only [map_zero] at hh
      have hS : (fun j=>∑ a:Fin 3,V a j*(![u,σ u,σ (σ u)] : Fin 3→E) a)=S u := by
        funext j
        simp [V,S,Fin.sum_univ_succ,add_assoc]
      rw [hS] at hh
      exact hh.symm
    have hplane (u : E) :
        let q := fun j => α j*u*σ u+σ (α j)*σ u*σ (σ u)+σ (σ (α j))*σ (σ u)*u
        (∑ j, i (P j)*q j)=0 ∧ (∑ j, i (Q j)*q j)=0 ∧ (∑ j, i (R j)*q j)=0 := by
      dsimp only
      simp_rw [←ht]
      have h0 := hgrad_plane u 0
      have h1 := hgrad_plane u 1
      have h2 := hgrad_plane u 2
      change (∑ j, v j*eval₂ i (S u) (pderiv j F))=0 at h0
      change (∑ j, w j*eval₂ i (S u) (pderiv j F))=0 at h1
      change (∑ j, z j*eval₂ i (S u) (pderiv j F))=0 at h2
      dsimp [w,z] at h1 h2
      refine ⟨?_,?_,?_⟩
      · simp only [hP,add_mul,sum_add_distrib,h0,h1,h2,add_zero]
      · simp only [hQ,add_mul,sum_add_distrib,mul_assoc,←mul_sum,h0,h1,h2,mul_zero,add_zero]
      · simp only [hR,add_mul,sum_add_distrib,mul_assoc,←mul_sum,h0,h1,h2,mul_zero,add_zero]
    have hcard : Fintype.card K^2 < Fintype.card E := by
      rw [hc]
      have h2 : 1<Fintype.card K := Fintype.one_lt_card
      nlinarith
    obtain ⟨u,hu,hq⟩ := Green68CubicOrbitAnnihilatorKernel.trace_quad_vector_kernel
      i σ horder hmap hfixed hcard P Q R hPQR α hplane
    obtain ⟨a,b,c,habc⟩ := Green68CubicOrbitRationalPlane.trace_coordinate_surjective
      i σ horder hmap θ hθ hc u
    let x := a • P+b • Q+c • R
    have hsx : S u = fun j=>i (x j) := by rw [←habc,hS_rational]
    have hxn : x ≠ 0 := by
      intro h
      obtain ⟨h0,_,_⟩ := hind u (σ u) (σ (σ u)) (fun j=>by
        have hh := congrFun hsx j
        change S u j=i (x j) at hh
        rw [h] at hh
        simp only [Pi.zero_apply,map_zero] at hh
        dsimp [S,w,z] at hh
        linear_combination hh)
      exact hu h0
    have hxz : eval x F=0 := by
      apply i.injective
      rw [map_zero,eval₂_comp]
      have hh := hAval' u
      rw [hAz,zero_mul,zero_mul,zero_mul,hsx] at hh
      simpa only [Function.comp_def] using hh
    obtain ⟨j,hj⟩ := hn x hxn hxz
    apply hj
    apply i.injective
    rw [map_zero,eval₂_comp]
    have hh := (ht u j).trans (hq j)
    rw [hsx] at hh
    simpa only [Function.comp_def] using hh
  refine ⟨P,Q,R,hPQR,?_⟩
  intro a b c habc hzero
  let u := i a+i b*θ+i c*θ^2
  have hu : u ≠ 0 := hcoef a b c habc
  have hh := hAval' u
  rw [show S u=fun j=>i ((a • P+b • Q+c • R) j) from hS_rational a b c] at hh
  have heval : eval₂ i (fun j=>i ((a • P+b • Q+c • R) j)) F=0 := by
    simpa only [Function.comp_def,hzero,map_zero] using
      (eval₂_comp i (a • P+b • Q+c • R) F).symm
  rw [heval] at hh
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hAne hu) ((map_ne_zero σ).mpr hu))
    ((map_ne_zero σ).mpr ((map_ne_zero σ).mpr hu))) hh.symm

end Green68CubicOrbitNormPlane
namespace Green68CubicOrbitNormPlaneActual
open MvPolynomial Finset
variable {E : Type*} [Field E] [Fintype E]

theorem cubic_extension_singular_anisotropic_plane (p : ℕ) [Fact p.Prime] [CharP E p]
    (i : ZMod p →+* E) (hc : Fintype.card E=p^3) (hp : 3<p)
    (F : MvPolynomial (Fin 5) (ZMod p)) (hF : F.IsHomogeneous 3)
    (hn : ∀ x : Fin 5 → ZMod p, x≠0 → eval x F=0 →
      ∃ j,eval x (pderiv j F)≠0)
    (v : Fin 5 → E) (hv : v≠0) (hz : eval₂ i v F=0)
    (hg : ∀ j,eval₂ i v (pderiv j F)=0) :
    ∃ X Y Z : Fin 5 → ZMod p,
      (∀ a b c : E, (∀ j,a*i (X j)+b*i (Y j)+c*i (Z j)=0) →
        a=0 ∧ b=0 ∧ c=0) ∧
      ∀ a b c : ZMod p,(a,b,c)≠(0,0,0) → eval (a • X+b • Y+c • Z) F≠0 := by
  classical
  obtain ⟨r,σ,hr,horder,hmap,hfixed,hind⟩ :=
    Green68CubicSingularOrbit.cubic_extension_singular_three_independent p i hc hp F hF hn v hv hz hg
  let u : Fin 5 → E := fun j=>v j/v r
  have hscale : u = (v r)⁻¹ • v := by
    funext j
    simp [u,div_eq_mul_inv,mul_comm]
  have huz : eval₂ i u F=0 := by
    rw [hscale,Green68CubicSingularOrbit.homogeneous_eval₂_scale i F hF,hz,mul_zero]
  have hug (j : Fin 5) : eval₂ i u (pderiv j F)=0 := by
    rw [hscale,Green68CubicSingularOrbit.homogeneous_eval₂_scale i _ hF.pderiv,hg j,mul_zero]
  obtain ⟨θ,hθ⟩ : ∃ θ : E,θ ≠ σ θ := by
    by_contra! h
    have h' := hind (-1) 1 0 (fun j=>by
      have hh := h (v j/v r)
      rw [←hh]
      ring)
    exact neg_ne_zero.mpr one_ne_zero h'.1
  have hchar : (3:ZMod p)≠0 := by
    intro h
    have hd : p∣3 := (CharP.cast_eq_zero_iff (ZMod p) p 3).mp h
    exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) hd)
  exact Green68CubicOrbitNormPlane.conjugate_plane_anisotropic i σ horder hmap hfixed
    (by simpa using hc) hchar θ hθ F hF hn u ⟨huz,hug⟩ hind

end Green68CubicOrbitNormPlaneActual


namespace Green68OfficialAnisotropicTernaryChart
open Finset MvPolynomial Green68GeneralProjectiveChart
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma eval_line (F : MvPolynomial (ι) K) (x v : ι → K) (t : K) :
    ((fun (F : MvPolynomial ι K) (x v : ι → K) => MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) F) F x v).eval t = (MvPolynomial.eval <| x + t • v) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [ MvPolynomial.eval₂_add] at hf hg ⊢; rw [hf,hg]
  | mul_X f i hf =>
    simp [ MvPolynomial.eval₂_mul] at hf ⊢
    rw [hf]
    congr 1
    simp [mul_comm]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma linear_degree (x v : K) : (Polynomial.C x + Polynomial.C v * Polynomial.X).natDegree ≤ 1 := by
  apply Polynomial.natDegree_add_le_of_degree_le
  · simp
  · exact (Polynomial.natDegree_C_mul_le ..).trans (by simp)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma linear_coeff (x v : K) : (Polynomial.C x + Polynomial.C v * Polynomial.X).coeff 1 = v := by
  simp

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma line_product (x v : ι → K) (m : ι →₀ ℕ) (s : Finset (ι)) :
    (∏ i ∈ s, (Polynomial.C (x i) + Polynomial.C (v i)*Polynomial.X)^m i).natDegree ≤
      ∑ i ∈ s, m i ∧
    (∏ i ∈ s, (Polynomial.C (x i) + Polynomial.C (v i)*Polynomial.X)^m i).coeff (∑ i ∈ s, m i) =
      ∏ i ∈ s, v i ^ m i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    have hdeg : ((Polynomial.C (x i)+Polynomial.C (v i)*Polynomial.X)^m i).natDegree ≤ m i := by
      simpa using Polynomial.natDegree_pow_le_of_le (m i) (linear_degree (x i) (v i))
    constructor
    · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hdeg ih.1)
    · rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hdeg ih.1, ih.2]
      congr 1
      simpa [linear_coeff] using
        (Polynomial.coeff_pow_of_natDegree_le (m := m i) (linear_degree (x i) (v i)))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma line_degree_le (F : MvPolynomial (ι) K) (x v : ι → K) (h : F.totalDegree ≤ 3) :
    ((fun (F : MvPolynomial ι K) (x v : ι → K) => MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) F) F x v).natDegree ≤ 3 := by
  classical
  dsimp only
  rw [MvPolynomial.eval₂_eq']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  have hmdeg := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hmdeg
  exact (Polynomial.natDegree_C_mul_le ..).trans ((line_product x v m univ).1.trans (hmdeg.trans h))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma line_coeff_three (F : MvPolynomial (ι) K) (x v : ι → K) (h : F.totalDegree ≤ 3) :
    ((fun (F : MvPolynomial ι K) (x v : ι → K) => MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) F) F x v).coeff 3 = MvPolynomial.eval v (MvPolynomial.homogeneousComponent 3 F) := by
  classical
  dsimp only
  rw [MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff,
    MvPolynomial.homogeneousComponent_apply, map_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Polynomial.coeff_C_mul]
  have hmdeg := (MvPolynomial.le_totalDegree hm).trans h
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hmdeg
  rw [Finsupp.degree_eq_sum]
  by_cases heq : (∑ i : ι, m i) = 3
  · rw [if_pos heq]
    have hh := (line_product x v m univ).2
    rw [heq] at hh
    rw [hh]
    simp [MvPolynomial.eval_monomial, Finsupp.prod_pow]
  · rw [if_neg heq, Polynomial.coeff_eq_zero_of_natDegree_lt]
    · simp
    · exact (line_product x v m univ).1.trans_lt (lt_of_le_of_ne hmdeg heq)


set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem extend_triple_basis [Fintype K] (f : Fin 3 → (Fin 5 → K))
    (hf : LinearIndependent K f) :
    ∃ U : (Fin 5 → K) ≃ₗ[K] (Fin 5 → K), ∀ j : Fin 3,
      U (Pi.single (Fin.natAdd 2 j) 1) = f j := by
  classical
  let J:=Module.Basis.sumExtendIndex hf
  let b:=Module.Basis.sumExtend hf
  have hcard:Fintype.card J=2:=by
    have hc:=Module.finrank_eq_card_basis b
    change Module.finrank K (Fin 5→K)=Fintype.card (Fin 3⊕J) at hc
    rw [Module.finrank_fintype_fun_eq_card] at hc
    simp only [Fintype.card_fin,Fintype.card_sum] at hc
    omega
  let e:J ≃ Fin 2:=Fintype.equivOfCardEq (by simpa using hcard)
  let E:(Fin 3⊕J)≃Fin 5:=(Equiv.sumComm _ _).trans
    ((Equiv.sumCongr e (Equiv.refl _)).trans finSumFinEquiv)
  let b':Module.Basis (Fin 5) K (Fin 5→K):=b.reindex E
  let U: (Fin 5→K) ≃ₗ[K] (Fin 5→K):=b'.equivFun.symm
  have hb (j:Fin 3):b (Sum.inl j)=f j:=by
    simp only [b,Module.Basis.sumExtend,Module.Basis.reindex_apply,Module.Basis.coe_extend]
    rfl
  refine ⟨U,?_⟩
  intro j
  have hE:E (Sum.inl j)=Fin.natAdd 2 j:=by
    change (finSumFinEquiv : Fin 2⊕Fin 3≃Fin 5) (Sum.inr j) = _
    rw [finSumFinEquiv_apply_right]
  change b'.equivFun.symm (Pi.single (Fin.natAdd 2 j) 1) = f j
  rw [Module.Basis.equivFun_symm_apply]
  simp [b',←hE,hb]

/- Coordinate interpolation for any rational linear map. -/
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem expand (U : (Fin 5 → K) ≃ₗ[K] (Fin 5 → K)) (z : (Fin 5 → K)) (j : Fin 5) :
    U z j = ∑ k : Fin 5, z k * U (Pi.single k 1) j := by
  classical
  have hz : ∑ k : Fin 5,z k • (Pi.single k 1 : (Fin 5 → K))=z := by
    funext l
    rw [Finset.sum_apply,Finset.sum_eq_single l]
    · simp
    · intro b _ hb; simp [Pi.single_eq_of_ne (Ne.symm hb)]
    · simp
  conv_lhs => rw [←hz]
  simp [map_sum]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem affineForm_degree (U:(Fin 5 → K) ≃ₗ[K] (Fin 5 → K)) (j:Fin 5) :
    ((fun (U : (Fin 5 → K) ≃ₗ[K] (Fin 5 → K)) (j : Fin 5) => (C (U (Pi.single 0 1) j) + ∑ k : Fin 4,C (U (Pi.single k.succ 1) j)*X k : MvPolynomial (Fin 4) K)) U j).totalDegree≤1 := by
  apply (totalDegree_add _ _).trans
  refine max_le (by simp) ?_
  apply totalDegree_finsetSum_le
  intro k hk
  exact (totalDegree_mul _ _).trans (by simp)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem ternaryForm_hom (U:(Fin 5 → K) ≃ₗ[K] (Fin 5 → K)) (j:Fin 5) :
    ((fun (U : (Fin 5 → K) ≃ₗ[K] (Fin 5 → K)) (j : Fin 5) => (∑ k : Fin 3,C (U (Pi.single (Fin.natAdd 2 k) 1) j)*X k : MvPolynomial (Fin 3) K)) U j).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro k hk
  exact isHomogeneous_C_mul_X _ _

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem affineForm_eval (U:(Fin 5 → K) ≃ₗ[K] (Fin 5 → K)) (x:(Fin 4 → K)) (j:Fin 5) :
    eval x ((fun (U : (Fin 5 → K) ≃ₗ[K] (Fin 5 → K)) (j : Fin 5) => (C (U (Pi.single 0 1) j) + ∑ k : Fin 4,C (U (Pi.single k.succ 1) j)*X k : MvPolynomial (Fin 4) K)) U j) = U ((Fin.cons 1) x) j := by
  rw [expand,Fin.sum_univ_succ]
  simp [mul_comm]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem ternaryForm_eval (U:(Fin 5 → K) ≃ₗ[K] (Fin 5 → K)) (x:Fin 3→K) (j:Fin 5) :
    eval x ((fun (U : (Fin 5 → K) ≃ₗ[K] (Fin 5 → K)) (j : Fin 5) => (∑ k : Fin 3,C (U (Pi.single (Fin.natAdd 2 k) 1) j)*X k : MvPolynomial (Fin 3) K)) U j) = U ![0,0,x 0,x 1,x 2] j := by
  rw [expand]
  simp [Fin.sum_univ_succ,Fin.natAdd,mul_comm]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem eval_bind (F:MvPolynomial (Fin 5) K) {n:ℕ}
    (g:Fin 5→MvPolynomial (Fin n) K) (x:Fin n→K) :
    eval x (bind₁ g F) = eval (fun j=>eval x (g j)) F := by
  change eval₂Hom (RingHom.id _) x (bind₁ g F)=_
  rw [eval₂Hom_bind₁]
  rfl

/- The slope polynomial commutes with the affine chart substitution. -/
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem line_affine (F:MvPolynomial (Fin 5) K)
    (U:(Fin 5 → K) ≃ₗ[K] (Fin 5 → K)) (x v:(Fin 4 → K)) :
    (fun (F : MvPolynomial (Fin 4) K) (x v : Fin 4 → K) => MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) F) (bind₁ ((fun (U : (Fin 5 → K) ≃ₗ[K] (Fin 5 → K)) (j : Fin 5) => (C (U (Pi.single 0 1) j) + ∑ k : Fin 4,C (U (Pi.single k.succ 1) j)*X k : MvPolynomial (Fin 4) K)) U) F) x v = (fun (F : MvPolynomial (Fin 5) K) (x v : Fin 5 → K) => MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) F) F (U ((Fin.cons 1) x)) (U ((Fin.cons 0) v)) := by
  dsimp only
  change eval₂Hom Polynomial.C _ (bind₁ ((fun (U : (Fin 5 → K) ≃ₗ[K] (Fin 5 → K)) (j : Fin 5) => (C (U (Pi.single 0 1) j) + ∑ k : Fin 4,C (U (Pi.single k.succ 1) j)*X k : MvPolynomial (Fin 4) K)) U) F) = _
  rw [eval₂Hom_bind₁]
  change eval₂ Polynomial.C _ F = _
  congr 1
  funext j
  have hx : U ((Fin.cons 1) x) j = U (Pi.single 0 1) j +
      ∑ k:Fin 4,x k * U (Pi.single k.succ 1) j := by
    rw [expand,Fin.sum_univ_succ]
    simp
  have hv : U ((Fin.cons 0) v) j = ∑ k:Fin 4,v k * U (Pi.single k.succ 1) j := by
    rw [expand,Fin.sum_univ_succ]
    simp
  rw [hx,hv]
  simp only [ map_add,map_mul,map_sum,eval₂Hom_C,eval₂Hom_X',Fin.sum_univ_four]
  ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem actual_anisotropic_chart (p:ℕ) [Fact p.Prime]
    (F:MvPolynomial (Fin 5) (ZMod p)) (hF:F.IsHomogeneous 3)
    (f:Fin 3→(Fin 5 → (ZMod p))) (hind:LinearIndependent (ZMod p) f)
    (han:∀ a:Fin 3→ZMod p,a≠0→ eval (∑ k:Fin 3,a k • f k) F≠0)
    (S:Finset ((Fin 4 → (ZMod p))))
    (cap:∀ W⊆S,W.card=3→¬Collinear (ZMod p) (W:Set ((Fin 4 → (ZMod p)))))
    (hz:∀ x∈S,eval ((Fin.cons 1) x) F=0) :
    ∃ (V:Finset ((Fin 4 → (ZMod p)))) (G:MvPolynomial (Fin 4) (ZMod p))
      (P:MvPolynomial (Fin 3) (ZMod p)),
      S.card≤V.card+2*p^2 ∧
      (∀ W⊆V,W.card=3→¬Collinear (ZMod p) (W:Set ((Fin 4 → (ZMod p))))) ∧
      G.totalDegree≤3 ∧ P.IsHomogeneous 3 ∧
      (∀ a:Fin 3→ZMod p,a≠0→eval a P≠0) ∧
      (∀ a:Fin 3→ZMod p,eval ![0,a 0,a 1,a 2] (homogeneousComponent 3 G)=eval a P) ∧
      (∀ x∈V,eval x G=0) := by
  classical
  obtain ⟨U,hU⟩:=extend_triple_basis f hind
  let S' := S.filter fun x=>(fun x => U.symm (Fin.cons 1 x) 0) x≠0
  let V := S'.image ((fun x (i : Fin 4) => U.symm (Fin.cons 1 x) i.succ / U.symm (Fin.cons 1 x) 0))
  have hd : ∀ x∈S',(fun x => U.symm (Fin.cons 1 x) 0) x≠0 :=fun x hx=>(mem_filter.mp hx).2
  have hVcard : V.card=S'.card :=chart_card U.symm S' hd
  have hcap' : ∀ W⊆S',W.card=3→¬Collinear (ZMod p) (W:Set ((Fin 4 → (ZMod p)))) :=
    fun W hW hcard=>cap W (hW.trans (filter_subset _ _)) hcard
  have hVcap : ∀ W⊆V,W.card=3→¬Collinear (ZMod p) (W:Set ((Fin 4 → (ZMod p)))) :=
    chart_cap U.symm S' hd hcap'
  have hlose := Green68ProjectiveChartLossBound.common_chart_discard_bound U.symm S cap
  have hS : S.card≤V.card+2*p^2 :=by
    have hsplit:=card_filter_add_card_filter_not (s:=S) (p:=fun x=>(fun x => U.symm (Fin.cons 1 x) 0) x=0)
    rw [←hVcard] at hsplit
    simp [ZMod.card] at hlose
    change (S.filter fun x=>(fun x => U.symm (Fin.cons 1 x) 0) x=0).card≤2*p^2 at hlose
    omega
  let G:=bind₁ ((fun (U : (Fin 5 → ZMod p) ≃ₗ[ZMod p] (Fin 5 → ZMod p)) (j : Fin 5) => (C (U (Pi.single 0 1) j) + ∑ k : Fin 4,C (U (Pi.single k.succ 1) j)*X k : MvPolynomial (Fin 4) (ZMod p))) U) F
  let P:=bind₁ ((fun (U : (Fin 5 → ZMod p) ≃ₗ[ZMod p] (Fin 5 → ZMod p)) (j : Fin 5) => (∑ k : Fin 3,C (U (Pi.single (Fin.natAdd 2 k) 1) j)*X k : MvPolynomial (Fin 3) (ZMod p))) U) F
  have hG:G.totalDegree≤3 := (Green68OfficialConjugateCapModel.conic_bind_affine_degree_le
    _ (affineForm_degree U) F).trans hF.totalDegree_le
  have hP:P.IsHomogeneous 3 := by
    change (aeval ((fun (U : (Fin 5 → ZMod p) ≃ₗ[ZMod p] (Fin 5 → ZMod p)) (j : Fin 5) => (∑ k : Fin 3,C (U (Pi.single (Fin.natAdd 2 k) 1) j)*X k : MvPolynomial (Fin 3) (ZMod p))) U) F).IsHomogeneous 3
    simpa using hF.aeval ((fun (U : (Fin 5 → ZMod p) ≃ₗ[ZMod p] (Fin 5 → ZMod p)) (j : Fin 5) => (∑ k : Fin 3,C (U (Pi.single (Fin.natAdd 2 k) 1) j)*X k : MvPolynomial (Fin 3) (ZMod p))) U) (ternaryForm_hom U)
  refine ⟨V,G,P,hS,hVcap,hG,hP,?_,?_,?_⟩
  · intro a ha
    rw [show eval a P=eval (fun j=>eval a ((fun (U : (Fin 5 → ZMod p) ≃ₗ[ZMod p] (Fin 5 → ZMod p)) (j : Fin 5) => (∑ k : Fin 3,C (U (Pi.single (Fin.natAdd 2 k) 1) j)*X k : MvPolynomial (Fin 3) (ZMod p))) U j)) F from eval_bind F _ a]
    have he : (fun j=>eval a ((fun (U : (Fin 5 → ZMod p) ≃ₗ[ZMod p] (Fin 5 → ZMod p)) (j : Fin 5) => (∑ k : Fin 3,C (U (Pi.single (Fin.natAdd 2 k) 1) j)*X k : MvPolynomial (Fin 3) (ZMod p))) U j))=∑ k:Fin 3,a k • f k := by
      funext j
      simp [ hU, mul_comm]
    rw [he]
    exact han a ha
  · intro a
    let v:(Fin 4 → (ZMod p)) := ![0,a 0,a 1,a 2]
    have hv : (Fin.cons 0) v=![0,0,a 0,a 1,a 2] := by
      funext j;fin_cases j <;>rfl
    rw [←line_coeff_three G 0 v hG,show G=bind₁ ((fun (U : (Fin 5 → ZMod p) ≃ₗ[ZMod p] (Fin 5 → ZMod p)) (j : Fin 5) => (C (U (Pi.single 0 1) j) + ∑ k : Fin 4,C (U (Pi.single k.succ 1) j)*X k : MvPolynomial (Fin 4) (ZMod p))) U) F from rfl,
      line_affine,line_coeff_three F _ _ hF.totalDegree_le,homogeneousComponent_eq_self hF]
    rw [show eval a P=eval (fun j=>eval a ((fun (U : (Fin 5 → ZMod p) ≃ₗ[ZMod p] (Fin 5 → ZMod p)) (j : Fin 5) => (∑ k : Fin 3,C (U (Pi.single (Fin.natAdd 2 k) 1) j)*X k : MvPolynomial (Fin 3) (ZMod p))) U j)) F from eval_bind F _ a]
    have he : U ((Fin.cons 0) v) = (fun j=>eval a ((fun (U : (Fin 5 → ZMod p) ≃ₗ[ZMod p] (Fin 5 → ZMod p)) (j : Fin 5) => (∑ k : Fin 3,C (U (Pi.single (Fin.natAdd 2 k) 1) j)*X k : MvPolynomial (Fin 3) (ZMod p))) U j)) := by
      funext j
      rw [ternaryForm_eval,hv]
    rw [he]
  · intro y hy
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hy
    rw [show eval ((fun x (i : Fin 4) => U.symm (Fin.cons 1 x) i.succ / U.symm (Fin.cons 1 x) 0) x) G=eval (fun j=>eval ((fun x (i : Fin 4) => U.symm (Fin.cons 1 x) i.succ / U.symm (Fin.cons 1 x) 0) x) ((fun (U : (Fin 5 → ZMod p) ≃ₗ[ZMod p] (Fin 5 → ZMod p)) (j : Fin 5) => (C (U (Pi.single 0 1) j) + ∑ k : Fin 4,C (U (Pi.single k.succ 1) j)*X k : MvPolynomial (Fin 4) (ZMod p))) U j)) F from eval_bind F _ _]
    simp_rw [affineForm_eval]
    have he : (fun j=>U ((Fin.cons 1) ((fun x (i : Fin 4) => U.symm (Fin.cons 1 x) i.succ / U.symm (Fin.cons 1 x) 0) x)) j)=U ((Fin.cons 1) ((fun x (i : Fin 4) => U.symm (Fin.cons 1 x) i.succ / U.symm (Fin.cons 1 x) 0) x)) :=rfl
    rw [he,hom_chart U.symm x (hd x hx),map_smul,U.apply_symm_apply,
      Green68OfficialConjugateCapModel.cubic_scale F hF,hz x (mem_filter.mp hx).1,mul_zero]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem anisotropic_slice_linefree (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (G : MvPolynomial (Fin 4) (ZMod p)) (hG : G.totalDegree≤3)
    (P : MvPolynomial (Fin 3) (ZMod p))
    (han : ∀ a:Fin 3→ZMod p,a≠0→eval a P≠0)
    (hlead : ∀ a:Fin 3→ZMod p,eval ![0,a 0,a 1,a 2] (homogeneousComponent 3 G)=eval a P)
    (x:Fin 4→ZMod p) (a:Fin 3→ZMod p) (ha:a≠0) :
    ¬ (∀ t:ZMod p,eval (x+t • (![0,a 0,a 1,a 2]:Fin 4→ZMod p)) G=0) := by
  intro hz
  let v:Fin 4→ZMod p := ![0,a 0,a 1,a 2]
  let Q:=(MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (x i) + Polynomial.C (v i)*Polynomial.X) G)
  have hQ : Q.natDegree≤3 := line_degree_le G x v hG
  have hcoeff : Q.coeff 3≠0 := by
    change ((MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (x i) + Polynomial.C (v i)*Polynomial.X) G)).coeff 3≠0
    rw [line_coeff_three G x v hG,show eval v (homogeneousComponent 3 G)=eval a P from hlead a]
    exact han a ha
  have hQzero : Q=0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q
      (Function.injective_id (α:=ZMod p))
    · intro t
      exact (eval_line G x v t).trans (hz t)
    · simpa [ZMod.card] using hQ.trans_lt hp
  simp [hQzero] at hcoeff


end Green68OfficialAnisotropicTernaryChart



namespace Green68OfficialCubicOrbitAnisotropicChartActualFC
open MvPolynomial Finset Green68GeneralProjectiveChart
variable {E : Type*} [Field E] [Fintype E]

set_option maxHeartbeats 1000000 in
theorem cubic_extension_singular_chart (p : ℕ) [Fact p.Prime] [CharP E p]
    (i : ZMod p →+* E) (hc : Fintype.card E=p^3) (hp : 3<p)
    (F : MvPolynomial (Fin 5) (ZMod p)) (hF : F.IsHomogeneous 3)
    (hn : ∀ x : Fin 5 → ZMod p, x≠0 → eval x F=0 →
      ∃ j,eval x (pderiv j F)≠0)
    (v : Fin 5 → E) (hv : v≠0) (hz : eval₂ i v F=0)
    (hg : ∀ j,eval₂ i v (pderiv j F)=0)
    (S:Finset (Fin 4 → ZMod p)) (cap:Green68.MeetsLinesInAtMost 2 S)
    (hS:∀ x∈S,eval (Fin.cons 1 x) F=0) :
    ∃ (V:Finset (Fin 4 → ZMod p)) (G:MvPolynomial (Fin 4) (ZMod p))
      (P:MvPolynomial (Fin 3) (ZMod p)),
      S.card≤V.card+2*p^2 ∧ Green68.MeetsLinesInAtMost 2 V ∧
      G.totalDegree≤3 ∧ P.IsHomogeneous 3 ∧
      (∀ a:Fin 3→ZMod p,a≠0→eval a P≠0) ∧
      (∀ a:Fin 3→ZMod p,eval ![0,a 0,a 1,a 2] (homogeneousComponent 3 G)=eval a P) ∧
      (∀ x∈V,eval x G=0) := by
  classical
  obtain ⟨X,Y,Z,hind,han⟩ :=
    Green68CubicOrbitNormPlaneActual.cubic_extension_singular_anisotropic_plane p i hc hp F hF hn v hv hz hg
  let f : Fin 3 → (Fin 5 → ZMod p) := ![X,Y,Z]
  have hlin : LinearIndependent (ZMod p) f := by
    rw [Fintype.linearIndependent_iff]
    intro a ha k
    have hsum : a 0 • X + a 1 • Y + a 2 • Z=0 := by
      simpa [f,Fin.sum_univ_succ,add_assoc] using ha
    have he := hind (i (a 0)) (i (a 1)) (i (a 2)) (fun j=>by
      have hj := congrFun hsum j
      change a 0*X j+a 1*Y j+a 2*Z j=0 at hj
      simpa using congrArg i hj)
    fin_cases k
    · exact i.injective (by simpa using he.1)
    · exact i.injective (by simpa using he.2.1)
    · exact i.injective (by simpa using he.2.2)
  have hani : ∀ a : Fin 3 → ZMod p, a≠0 → eval (∑ k:Fin 3,a k • f k) F≠0 := by
    intro a ha
    have ht : (a 0,a 1,a 2)≠(0,0,0) := by
      intro h
      apply ha
      funext k
      have h0 := congrArg Prod.fst h
      have h1 := congrArg (fun x=>x.2.1) h
      have h2 := congrArg (fun x=>x.2.2) h
      fin_cases k <;> assumption
    simpa [f,Fin.sum_univ_succ,add_assoc] using han (a 0) (a 1) (a 2) ht
  exact Green68OfficialAnisotropicTernaryChart.actual_anisotropic_chart p F hF f hlin hani S cap hS

end Green68OfficialCubicOrbitAnisotropicChartActualFC
namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2_H2_R1_H2_R1
open MvPolynomial Finset
def H1 : Prop :=
  ∀ ε:ℝ,0<ε→∃ C:ℝ,∀ (p:ℕ) [Fact p.Prime],3<p→
    ∀ B:Finset (Fin 4→ZMod p), Green68.MeetsLinesInAtMost 2 B→
    ∀ F:MvPolynomial (Fin 4) (ZMod p),F.totalDegree≤3→
    (∀ a:Fin 3→ZMod p,a≠0→eval ![0,a 0,a 1,a 2] (homogeneousComponent 3 F)≠0)→
    (∀ x∈B,eval x F=0)→(B.card:ℝ) ≤ C*(p:ℝ)^(2+ε)

def H2 : Prop :=
  ∀ ε:ℝ,0<ε→∃ C:ℝ,∀ (p:ℕ) [Fact p.Prime],3<p→
    ∀ B:Finset (Fin 4→ZMod p), Green68.MeetsLinesInAtMost 2 B→
    ∀ F:MvPolynomial (Fin 4) (ZMod p),Irreducible F→F.totalDegree=3→
      (¬∃ a:Fin 4→ZMod p,eval a F=0 ∧ ∀ j,eval a (pderiv j F)=0)→
      (¬∃ v:Fin 4→ZMod p,v≠0 ∧ eval v (homogeneousComponent 3 F)=0 ∧
        (∀ j,eval v (pderiv j (homogeneousComponent 3 F))=0) ∧
        eval v (homogeneousComponent 2 F)=0)→
      (let G : MvPolynomial (Fin 5) (ZMod p) :=
         (X (0:Fin 5) : MvPolynomial (Fin 5) (ZMod p))^3*rename Fin.succ (homogeneousComponent 0 F) +
         (X (0:Fin 5) : MvPolynomial (Fin 5) (ZMod p))^2*rename Fin.succ (homogeneousComponent 1 F) +
         (X (0:Fin 5) : MvPolynomial (Fin 5) (ZMod p))*rename Fin.succ (homogeneousComponent 2 F) +
         rename Fin.succ (homogeneousComponent 3 F);
       ¬∃ (E:Type) (hE:Field E) (hEfin:Fintype E),
        letI : Field E := hE
        letI : Fintype E := hEfin
        ∃ (_:CharP E p) (i:ZMod p→+*E), (Fintype.card E=p^2 ∨ Fintype.card E=p^3) ∧
          ∃ v:Fin 5→E,v≠0 ∧ eval₂ i v G=0 ∧ ∀ j,eval₂ i v (pderiv j G)=0)→
      (∀ x∈B,eval x F=0)→(B.card:ℝ) ≤ C*(p:ℝ)^(2+ε)

theorem main : H1 → H2 → OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2_H2_R1.H2 := by
  classical
  intro h1 h2 ε he
  obtain ⟨C1,hC1⟩:=h1 ε he
  obtain ⟨C2,hC2⟩:=h2 ε he
  refine ⟨max C1 C2+2,?_⟩
  intro p hp hp3 B hB F hirr hdeg ha hi hq2 hz
  have hpos : 0 ≤ (p:ℝ)^(2+ε) := by positivity
  let G : MvPolynomial (Fin 5) (ZMod p) :=
    (X (0:Fin 5) : MvPolynomial (Fin 5) (ZMod p))^3*rename Fin.succ (homogeneousComponent 0 F) +
    (X (0:Fin 5) : MvPolynomial (Fin 5) (ZMod p))^2*rename Fin.succ (homogeneousComponent 1 F) +
    (X (0:Fin 5) : MvPolynomial (Fin 5) (ZMod p))*rename Fin.succ (homogeneousComponent 2 F) +
    rename Fin.succ (homogeneousComponent 3 F)
  by_cases hq : ∃ (E:Type) (hE:Field E) (hEfin:Fintype E),
    letI : Field E := hE
    letI : Fintype E := hEfin
    ∃ (_:CharP E p) (i:ZMod p→+*E), Fintype.card E=p^3 ∧
      ∃ v:Fin 5→E,v≠0 ∧ eval₂ i v G=0 ∧ ∀ j,eval₂ i v (pderiv j G)=0
  · obtain ⟨E,hE,hEfin,hrest⟩:=hq
    letI : Field E := hE
    letI : Fintype E := hEfin
    obtain ⟨hchar,i,hEc,v,hv,hvs,hgrad⟩:=hrest
    letI : CharP E p := hchar
    have hA : ∀ x:Fin 4→ZMod p,¬(eval x F=0 ∧ ∀ j,eval x (pderiv j F)=0) :=
      fun x hx=>ha ⟨x,hx⟩
    have hI : ∀ v:Fin 4→ZMod p,v≠0→¬(eval v (homogeneousComponent 3 F)=0 ∧
      (∀ j,eval v (pderiv j (homogeneousComponent 3 F))=0) ∧ eval v (homogeneousComponent 2 F)=0) :=
      fun v hv hs=>hi ⟨v,hv,hs⟩
    have hG : G.IsHomogeneous 3 := Green68OfficialHomogenizeCore.homogenize3_hom F
    have hn : ∀ x:Fin 5→ZMod p,x≠0→eval x G=0→∃ j,eval x (pderiv j G)≠0 := by
      intro x hx hzero
      by_contra! hh
      exact Green68OfficialHomogenizeCore.homogenize3_nonsingular F hdeg.le hA hI x hx ⟨hzero,hh⟩
    have hBz : ∀ x∈B,eval (Fin.cons 1 x) G=0 := by
      intro x hx
      exact (Green68OfficialHomogenizeCore.homogenize3_affine_eval F hdeg.le x).trans (hz x hx)
    obtain ⟨V,J,T,hcard,hV,hJ,hT,hTnonzero,hJT,hzV⟩ :=
      Green68OfficialCubicOrbitAnisotropicChartActualFC.cubic_extension_singular_chart
        p i hEc hp3 G hG hn v hv hvs hgrad B hB hBz
    have hVb := hC1 p hp3 V hV J hJ (fun a ha => by rw [hJT]; exact hTnonzero a ha) hzV
    have hb : (B.card:ℝ) ≤ (V.card:ℝ)+2*(p:ℝ)^2 := by exact_mod_cast hcard
    have hp2 : (p:ℝ)^2 ≤ (p:ℝ)^(2+ε) := by
      rw [←Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤p by omega)) (by linarith)
    calc
      _ ≤ (V.card:ℝ)+2*(p:ℝ)^2 := hb
      _ ≤ max C1 C2*(p:ℝ)^(2+ε)+2*(p:ℝ)^(2+ε) :=
        add_le_add (hVb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos))
          (mul_le_mul_of_nonneg_left hp2 (by norm_num))
      _ = _ := by ring
  · have hcomb : ¬∃ (E:Type) (hE:Field E) (hEfin:Fintype E),
        letI : Field E := hE
        letI : Fintype E := hEfin
        ∃ (_:CharP E p) (i:ZMod p→+*E), (Fintype.card E=p^2 ∨ Fintype.card E=p^3) ∧
          ∃ v:Fin 5→E,v≠0 ∧ eval₂ i v G=0 ∧ ∀ j,eval₂ i v (pderiv j G)=0 := by
      rintro ⟨E,hE,hEfin,hrest⟩
      letI : Field E := hE
      letI : Fintype E := hEfin
      obtain ⟨hchar,i,hcard,v,hv,hvs,hgrad⟩:=hrest
      rcases hcard with hcard | hcard
      · apply hq2
        exact ⟨E,hE,hEfin,hchar,i,hcard,v,hv,hvs,hgrad⟩
      · exact hq ⟨E,hE,hEfin,hchar,i,hcard,v,hv,hvs,hgrad⟩
    exact (hC2 p hp3 B hB F hirr hdeg ha hi hcomb hz).trans
      (mul_le_mul_of_nonneg_right (by linarith [le_max_right C1 C2]) hpos)

end OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2_H2_R1_H2_R1
