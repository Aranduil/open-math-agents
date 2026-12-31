import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Step wp-hodge-conjecture.R1.H3.R1.H2.R2.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H3
-- Credit: @charlesbreeze
-- Credit: GPT-6 (incidence projection proof)
-- Credit: @Hennyrick (root statement)
-- Source: https://en.wikipedia.org/wiki/Hodge_conjecture
-- Credit: @William7743 (sampling and coordinate probes)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/405436
-- Credit: @drdedge (reduction and proof strategy)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/413823

open OMA.S_wp_hodge_conjecture MvPolynomial Finset
open scoped Topology
namespace IncidenceChart

variable {I J L : Type} [Fintype L] [Fintype J] [Fintype I] {r : ℕ}

-- A single affine chart suffices for all points of the finite sample.
private lemma chart (z : I → L → ℂ) (hz : ∀ i, z i ≠ 0) :
    ∃ h : L → ℂ, ∀ i, ∑ l, h l * z i l ≠ 0 := by
  classical
  let F : I → MvPolynomial L ℂ := fun i => ∑ l, X l * C (z i l)
  have hF : ∀ i, F i ≠ 0 := by
    intro i he
    obtain ⟨l, hl⟩ : ∃ l, z i l ≠ 0 := by
      by_contra! eq
      exact hz i (funext eq)
    have bad := congrArg (eval (fun t => if t = l then (1 : ℂ) else 0)) he
    simp [F, ite_mul] at bad
    exact hl bad
  by_contra! bad
  apply (prod_ne_zero_iff.mpr fun i _ => hF i : ∏ i, F i ≠ 0)
  apply MvPolynomial.funext
  intro h
  obtain ⟨i, hi⟩ := bad h
  rw [map_zero, map_prod]
  exact prod_eq_zero (mem_univ i) (by simpa [F] using hi)

-- The rectangular exponent set contains every monomial of total degree at most r.
omit [Fintype I] in
private lemma detect (t : I → J → ℂ)
    (ind : LinearIndependent ℂ (fun p : J → Fin (r+1) => fun i =>
      ∏ j, (t i j) ^ (p j).val))
    (P : MvPolynomial J ℂ) (hd : P.totalDegree ≤ r) (hv : ∀ i, eval (t i) P = 0) :
    P = 0 := by
  classical
  let code : ↥P.support → J → Fin (r+1) := fun d j =>
    ⟨d.val j, Nat.lt_succ_of_le ((le_degreeOf_of_mem_support j d.property).trans
      ((P.degreeOf_le_totalDegree j).trans hd))⟩
  have inj : Function.Injective code := by
    intro a b h
    exact Subtype.ext (Finsupp.ext fun j => congrArg Fin.val (congrFun h j))
  have eq := Fintype.linearIndependent_iff.mp (ind.comp code inj)
    (fun d => coeff d.val P)
  have rel : ∀ d : ↥P.support, coeff d.val P = 0 := by
    apply eq
    funext i
    rw [Finset.sum_apply, Pi.zero_apply, univ_eq_attach]
    have H := hv i
    rw [MvPolynomial.eval_eq, ← sum_attach] at H
    refine Eq.trans (sum_congr rfl ?_) H
    intro d _
    change coeff d.val P * (∏ j, t i j ^ d.val j) =
      coeff d.val P * d.val.prod (fun j e => t i j ^ e)
    rw [Finsupp.prod_fintype _ _ (by simp)]
  ext d
  rw [coeff_zero]
  by_cases h : d ∈ P.support
  · exact rel ⟨d,h⟩
  · exact not_ne_iff.mp (mt mem_support_iff.mpr h)

-- Substitution of affine linear forms cannot increase total degree.
omit [Fintype J] in
private lemma subst_deg {A : Type} (F : A → MvPolynomial J ℂ)
    (hf : ∀ a, (F a).totalDegree ≤ 1) (Q : MvPolynomial A ℂ) :
    (aeval F Q).totalDegree ≤ Q.totalDegree := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  have le : d.sum (fun _ e => e) ≤ Q.totalDegree := Finset.le_sup
    (f := fun s : A →₀ ℕ => s.sum (fun _ e => e)) hd
  exact (sum_le_sum fun a _ => (totalDegree_pow _ _).trans
    ((Nat.mul_le_mul_left (d a) (hf a)).trans_eq (Nat.mul_one _))).trans le

-- At any matrix giving independent projected monomials, Q vanishes.
-- Independence is open, so one such matrix would force Q to vanish everywhere.
private lemma obstruct (y : I → L → ℂ) (h : L → ℂ) (hy : ∀ i, ∑ l, h l * y i l = 1)
    (Q : MvPolynomial (J × L) ℂ) (hne : Q ≠ 0) (hd : Q.totalDegree ≤ r)
    (hv : ∀ i, ∀ A : J × L → ℂ, (∀ j, ∑ l, A (j,l) * y i l = 0) → eval A Q = 0)
    (B : J × L → ℂ) :
    ¬ LinearIndependent ℂ (fun p : J → Fin (r+1) => fun i =>
      ∏ j, (∑ l, B (j,l) * y i l) ^ (p j).val) := by
  classical
  let t (D : J × L → ℂ) (i : I) (j : J) := ∑ l, D (j,l) * y i l
  let V (D : J × L → ℂ) (p : J → Fin (r+1)) (i : I) := ∏ j, t D i j ^ (p j).val
  have vanish : ∀ D, LinearIndependent ℂ (V D) → eval D Q = 0 := by
    intro D li
    let F : J × L → MvPolynomial J ℂ := fun a => C (D a) - X a.1 * C (h a.2)
    have hf : ∀ a, (F a).totalDegree ≤ 1 := by
      intro a
      refine (totalDegree_sub _ _).trans (max_le ?_ ((totalDegree_mul _ _).trans ?_))
      · simp
      · simp
    have ev (w : J → ℂ) : eval w (aeval F Q) =
        eval (fun a => D a - w a.1 * h a.2) Q := by
      rw [← aeval_eq_eval, comp_aeval_apply]
      simp only [F, map_sub, map_mul, aeval_C, aeval_X, Algebra.algebraMap_self_apply,
        aeval_eq_eval]
    have P : aeval F Q = 0 := by
      apply detect (t D) li _ ((subst_deg F hf Q).trans hd)
      intro i
      rw [ev]
      apply hv i
      intro j
      simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, hy, mul_one, t, sub_self]
    have e := ev 0
    rw [P, map_zero] at e
    simpa only [Pi.zero_apply, zero_mul, sub_zero] using e.symm
  intro li
  change LinearIndependent ℂ (V B) at li
  have ct : Continuous V := by
    unfold V t
    fun_prop
  have nearby : ∀ᶠ D in nhds B, LinearIndependent ℂ (V D) :=
    (ct.tendsto B).eventually li.eventually
  obtain ⟨ε, he, ball⟩ := Metric.mem_nhds_iff.mp nearby
  apply hne
  apply MvPolynomial.funext_set (fun a => Metric.ball (B a) ε)
    (fun a => infinite_of_mem_nhds (B a) (Metric.ball_mem_nhds _ he))
  intro D hD
  rw [map_zero]
  exact vanish D (ball ((dist_pi_lt_iff he).mpr fun a => hD a (Set.mem_univ a)))

end IncidenceChart
open IncidenceChart

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  classical
  intro n k N r z hz Q hQ hd hv
  obtain ⟨h, hn⟩ := chart z hz
  let s (i : Fin N) := ∑ l, h l * z i l
  let y (i : Fin N) (l : Fin (n+1)) := z i l / s i
  let c (i : Fin N) (j : Fin (n+1)) :=
    s i * star (z i j) / (∑ l, z i l * star (z i l))
  have ns (i) : s i ≠ 0 := hn i
  have hy (i) : ∑ l, h l * y i l = 1 := by
    simp only [y, ← mul_div_assoc, ← sum_div]
    exact div_self (ns i)
  refine ⟨y,c,?_,?_⟩
  · intro i j l
    calc
      _ = s i * (s i)⁻¹ * projPt (z i) (l,j) := by
        simp only [c, y, projPt, div_eq_mul_inv]
        ring
      _ = _ := by rw [mul_inv_cancel₀ (ns i), one_mul]
  intro b
  let B : Fin (k+1) × Fin (n+1) → ℂ := fun a =>
    b a.1 none * h a.2 + b a.1 (some a.2)
  have affine (i : Fin N) (j : Fin (k+1)) :
      ∑ u : Option (Fin (n+1)), b j u * u.elim 1 (y i) =
        ∑ l, B (j,l) * y i l := by
    rw [Fintype.sum_option]
    simp only [B, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, hy, mul_one,
      Option.elim_none, Option.elim_some]
  simp_rw [affine]
  apply obstruct y h hy Q hQ hd _ B
  intro i A ha
  apply hv i
  intro j
  have e := ha j
  simp only [y, ← mul_div_assoc, ← sum_div] at e
  exact (div_eq_zero_iff.mp e).resolve_right (ns i)
