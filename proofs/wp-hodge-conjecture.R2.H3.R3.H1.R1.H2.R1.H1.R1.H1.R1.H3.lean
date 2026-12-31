import OMAReductions.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge
-- Earlier solution on this step by @charlesbreeze in #415402. Original credits follow.
-- Credit: @charlesbreeze
-- Credit: @Hennyrick for the statement and @matthewalbert-tech for R2.
-- Source: https://en.wikipedia.org/wiki/Hodge_conjecture
-- Credit: @William7743 for the Segre model, power_of_only_zero and the chart infrastructure.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/326797
-- Credit: @jimmyvosika for linear section formulas and @tharunekam for homogeneous scaling via @William7743.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/187266
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L851-L862
-- Credit: Gemini Neon for the dual rank, coordinate selection, separation and moment arguments.
-- Credit: GPT-6 for the elimination strategy, integration, repairs and independent verification.
-- Credit: @drdedge for the adaptive tests reduction and the exact H3 statement.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/414402
/-!
# From a single rank deficit to a moment certificate

Every tuple of j+3 linear readings satisfies a nontrivial homogeneous
relation on the lifts. Each such relation still holds on the common
zero locus of their degree-t equations. Eliminate one row at a time
using a direction avoided by those readings. Once j+2 rows suffice,
apply the ancestor's power-of-the-irrelevant-ideal lemma and take the
homogeneous component tested by the moments.

The dual separation argument follows @drdedge's proof for the earlier
carrier step.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/413947
-/
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2_H3_R3
open MvPolynomial Module

namespace DegreeTests

lemma separate {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {S : Type} (u : S → Dual ℂ E)
    (h : ∀ x : Fin (finrank ℂ E) → S, ∃ d : Fin (finrank ℂ E) → ℂ,
      d ≠ 0 ∧ ∀ p : E, ∑ i, d i * u (x i) p = 0) :
    ∃ p : E, p ≠ 0 ∧ ∀ s, u s p = 0 := by
  classical
  by_contra! hn
  have full : ⊤ ≤ Submodule.span ℂ (Set.range u) := by
    intro v _
    by_contra hv
    obtain ⟨L,nz,ker⟩ := Submodule.exists_le_ker_of_notMem hv
    obtain ⟨p,rfl⟩ := (Module.evalEquiv ℂ E).surjective L
    obtain ⟨s,hs⟩ := hn p (by intro hp; apply nz; change v p = 0; rw [hp,map_zero])
    exact hs (LinearMap.mem_ker.mp (ker (Submodule.subset_span (Set.mem_range_self s))))
  obtain ⟨b,hb,eq,li⟩ := exists_linearIndependent ℂ (Set.range u)
  let : Finite b := li.finite
  let := Fintype.ofFinite b
  let basis := Basis.mk li (by rw [Subtype.range_coe,eq]; exact full)
  have card : Fintype.card b = finrank ℂ E := by
    rw [← finrank_eq_card_basis basis, Subspace.dual_finrank_eq]
  let e := (Fintype.equivFinOfCardEq card).symm
  choose x hx using fun i => hb (e i).property
  obtain ⟨d,nd,hd⟩ := h x
  apply nd
  exact _root_.funext (Fintype.linearIndependent_iff.mp (li.comp e e.injective) d (by
    apply LinearMap.ext
    intro p
    simp only [Function.comp_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
      LinearMap.zero_apply]
    simpa only [hx] using hd p))

variable {N a t : ℕ}
noncomputable def row (l : Fin (N+1) → ℂ) : MvPolynomial (Fin (N+1)) ℂ :=
  ∑ i, C (l i) * X i

noncomputable def read (L : Fin a → Fin (N+1) → ℂ) (z : Fin (N+1) → ℂ) :=
  fun i => ∑ r, L i r * z r

lemma compose (L : Fin a → Fin (N+1) → ℂ) (p : MvPolynomial (Fin a) ℂ)
    (hp : p.IsHomogeneous t) :
    ∃ P : MvPolynomial (Fin (N+1)) ℂ, P.IsHomogeneous t ∧
      ∀ x, eval x P = eval (read L x) p := by
  let g := fun i => row (L i)
  refine ⟨bind₁ g p,?_,?_⟩
  · have hg : ∀ i, (g i).IsHomogeneous 1 := fun i => isHomogeneous_linForm (L i)
    have h := hp.eval₂ C g (fun c => isHomogeneous_C _ c) hg
    rw [one_mul] at h
    exact h
  · intro x
    unfold read
    simpa only [aeval_eq_eval,g,row,eval_linForm] using aeval_bind₁ x g p

lemma relation (S : Set (Fin (N+1) → ℂ)) (L : Fin a → Fin (N+1) → ℂ)
    (h : ∀ z : Fin (finrank ℂ (homogeneousSubmodule (Fin a) ℂ t)) → Fin (N+1) → ℂ,
      (∀ i, z i ∈ S) → ∃ d : Fin (finrank ℂ (homogeneousSubmodule (Fin a) ℂ t)) → ℂ, d ≠ 0 ∧
        ∀ q : MvPolynomial (Fin (N+1)) ℂ, q.IsHomogeneous t → ∑ i, d i * eval (z i) q = 0) :
    ∃ p : MvPolynomial (Fin a) ℂ, p ≠ 0 ∧ p.IsHomogeneous t ∧
      ∀ s ∈ S, eval (read L s) p = 0 := by
  let E := homogeneousSubmodule (Fin a) ℂ t
  have : Module.Finite ℂ E := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
  let u : S → Dual ℂ E := fun z => (aeval (read L z.val)).toLinearMap.comp E.subtype
  have ue (s : S) (p : E) : u s p = eval (read L s.val) p.val := by
    change aeval _ p.val = _
    rw [aeval_eq_eval]
  obtain ⟨p,np,hp⟩ := separate u (by
    intro x
    obtain ⟨d,nd,hd⟩ := h (fun i => (x i).val) (fun i => (x i).property)
    refine ⟨d,nd,fun p => ?_⟩
    obtain ⟨q,hq,eq⟩ := compose L p.val (show IsHomogeneous _ t from p.property)
    simpa only [eq,ue] using hd q hq)
  refine ⟨p.val,fun e => np (Subtype.ext e),p.property,fun s hs => ?_⟩
  exact (ue ⟨s,hs⟩ p).symm.trans (hp _)

lemma avoids {p : MvPolynomial (Fin (a+1)) ℂ} (np : p ≠ 0) (hp : p.IsHomogeneous t) :
    ∃ v : Fin (a+1) → ℂ, v 0 = 1 ∧ eval v p ≠ 0 := by
  have h : ∃ w, eval w (p * X 0) ≠ 0 := by
    by_contra! hn
    exact mul_ne_zero np (X_ne_zero 0)
      ((hp.mul (isHomogeneous_X ℂ 0)).eq_zero_of_forall_eval_eq_zero hn)
  obtain ⟨w,hw⟩ := h
  rw [map_mul,eval_X] at hw
  have w0 := right_ne_zero_of_mul hw
  refine ⟨(w 0)⁻¹ • w,inv_mul_cancel₀ w0,?_⟩
  rw [eval_smul hp]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero w0)) (left_ne_zero_of_mul hw)

def detects (B : Set (Fin (N+1) → ℂ)) {n : ℕ} (M : Fin n → Fin (N+1) → ℂ) : Prop :=
  ∀ x ∈ B, (∀ i, read M x i = 0) → x = 0

lemma shrink {B : Set (Fin (N+1) → ℂ)}
    (h : ∀ L : Fin (a+1) → Fin (N+1) → ℂ,
        ∃ v : Fin (a+1) → ℂ, v 0 = 1 ∧
          ∀ x ∈ B, ∀ c : ℂ, read L x = c • v → c = 0)
    {k : ℕ} (M : Fin (a+k) → Fin (N+1) → ℂ) (hm : detects B M) :
    ∃ A : Fin a → Fin (N+1) → ℂ, detects B A := by
  induction k with
  | zero => exact ⟨M,hm⟩
  | succ k ih =>
    let e : Fin a → Fin (a+k) := Fin.castLE (Nat.le_add_right a k)
    let L : Fin (a+1) → Fin (N+1) → ℂ :=
      Fin.cons (M 0) fun i => M (e i).succ
    obtain ⟨v,v0,hv⟩ := h L
    let w : Fin (a+k) → ℂ := fun i => if hi : i.val < a then
      v (⟨i.val,hi⟩ : Fin a).succ else 0
    have we (i : Fin a) : w (e i) = v i.succ := by
      simp [w,e,i.isLt]
      rfl
    let P : Fin (a+k) → Fin (N+1) → ℂ := fun i r => M i.succ r - w i * M 0 r
    apply ih P
    intro x hx hxP
    have eq (i : Fin (a+k)) : read M x i.succ = w i * read M x 0 := by
      apply sub_eq_zero.mp
      simpa only [read,P,sub_mul,mul_assoc,Finset.sum_sub_distrib,Finset.mul_sum] using hxP i
    have zero : read M x 0 = 0 := by
      apply hv x hx
      funext i
      cases i using Fin.cases with
      | zero => simp [L,read,v0]
      | succ i =>
        have leq : read L x i.succ = read M x (e i).succ := by simp [L,read]
        rw [leq,eq,we,mul_comm]
        rfl
    apply hm x hx
    intro i
    cases i using Fin.cases with
    | zero => exact zero
    | succ i => rw [eq,zero,mul_zero]

lemma coordinates (B : Set (Fin (N+1) → ℂ)) (a : ℕ) :
    ∃ M : Fin (a+(N+1)) → Fin (N+1) → ℂ, detects B M := by
  let M : Fin (a+(N+1)) → Fin (N+1) → ℂ := fun i r => if i.val = r.val then 1 else 0
  refine ⟨M,fun x _ hx => ?_⟩
  funext r
  simpa [read,M,Fin.val_inj] using hx (Fin.castLE (Nat.le_add_left (N+1) a) r)

lemma component_span (D : Set (MvPolynomial (Fin (N+1)) ℂ)) (q : ℕ)
    (L : MvPolynomial (Fin (N+1)) ℂ →ₗ[ℂ] ℂ)
    (h : ∀ p ∈ D, ∀ (u : MvPolynomial (Fin (N+1)) ℂ) (k : ℕ), u.IsHomogeneous k →
      L (homogeneousComponent q (u * p)) = 0)
    {f : MvPolynomial (Fin (N+1)) ℂ} (hf : f ∈ Ideal.span D) (hdeg : f.IsHomogeneous q) :
    L f = 0 := by
  suffices ∀ u, L (homogeneousComponent q (u * f)) = 0 by
    simpa only [one_mul, homogeneousComponent_eq_self hdeg] using this 1
  clear hdeg
  induction hf using Submodule.span_induction with
  | mem p hp =>
    intro u
    rw [← sum_homogeneousComponent u, Finset.sum_mul, map_sum, map_sum]
    exact Finset.sum_eq_zero fun i _ => h p hp _ i (homogeneousComponent_mem i u)
  | zero => simp
  | add x y _ _ hx hy =>
    intro u
    rw [mul_add,map_add,map_add,hx,hy,add_zero]
  | smul a x _ hx =>
    intro u
    rw [smul_eq_mul, ← mul_assoc, hx]

lemma moments (S : Set (Fin (N+1) → ℂ)) (A : Fin a → Fin (N+1) → ℂ)
    (D : Set (MvPolynomial (Fin (N+1)) ℂ))
    (hD : ∀ p ∈ D, p.IsHomogeneous t ∧ ∀ x ∈ S, eval x p = 0)
    {q : ℕ} (hq : Ideal.span (Set.range (X : Fin (N+1) → MvPolynomial (Fin (N+1)) ℂ)) ^ q ≤
      Ideal.span (D ∪ Set.range (fun i => row (A i))))
    {ι : Type} [Fintype ι] (z : ι → Fin (N+1) → ℂ) (c : ι → ℂ)
    (hz : ∀ i, z i ∈ S)
    (ha : ∀ b (f : MvPolynomial (Fin (N+1)) ℂ), f.IsHomogeneous q →
      ∑ i, c i * ((∑ r, A b r * z i r) * eval (z i) f) = 0)
    (r : Fin (N+1)) : ∑ i, c i * (z i r) ^ (q+1) = 0 := by
  let L : MvPolynomial (Fin (N+1)) ℂ →ₗ[ℂ] ℂ := ∑ i, c i • (aeval (z i)).toLinearMap
  have le (f) : L f = ∑ i, c i * eval (z i) f := by
    simp only [L,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,AlgHom.toLinearMap_apply,
      aeval_eq_eval]
  have mem : X r ^ (q+1) ∈ Ideal.span (D ∪ Set.range (fun i => row (A i))) := by
    rw [pow_succ']
    exact Ideal.mul_mem_left _ _ (hq (Ideal.pow_mem_pow
      (Ideal.subset_span (Set.mem_range_self r)) q))
  suffices L (X r ^ (q+1)) = 0 by simpa only [le,map_pow,eval_X] using this
  refine component_span _ _ _ ?_ mem (isHomogeneous_X_pow r (q+1))
  rintro p (hp | ⟨b,rfl⟩) u k hu
  · obtain ⟨ht,hp⟩ := hD p hp
    rw [homogeneousComponent_of_mem (hu.mul ht)]
    split
    · rw [le]
      apply Finset.sum_eq_zero
      intro i _
      rw [map_mul,hp _ (hz i),mul_zero,mul_zero]
    · exact map_zero _
  · have hb : (row (A b)).IsHomogeneous 1 := isHomogeneous_linForm _
    rw [homogeneousComponent_of_mem (hu.mul hb)]
    split
    · have e : k = q := by omega
      subst k
      rw [le,mul_comm u]
      simpa only [map_mul,row,eval_linForm] using ha b u hu
    · exact map_zero _
end DegreeTests
open DegreeTests

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  classical
  intro N j t K _ _ h
  let S := {z : Fin (N+1) → ℂ | z ≠ 0 ∧ projPt z ∈ K}
  let D := {p : MvPolynomial (Fin (N+1)) ℂ | p.IsHomogeneous t ∧ ∀ x ∈ S, eval x p = 0}
  let B := {x : Fin (N+1) → ℂ | ∀ p ∈ D, eval x p = 0}
  have avoid : ∀ L : Fin (j+3) → Fin (N+1) → ℂ, ∃ v : Fin (j+3) → ℂ, v 0 = 1 ∧
      ∀ x ∈ B, ∀ c : ℂ, read L x = c • v → c = 0 := by
    intro L
    obtain ⟨p,np,hp,van⟩ := relation (t := t) S L h
    obtain ⟨v,v0,hv⟩ := avoids np hp
    obtain ⟨P,hP,eq⟩ := compose L p hp
    have mem : P ∈ D := ⟨hP,fun x hx => (eq x).trans (van x hx)⟩
    refine ⟨v,v0,fun x hx c he => ?_⟩
    have e := hx P mem
    rw [eq,he,eval_smul hp] at e
    by_contra hc
    exact mul_ne_zero (pow_ne_zero _ hc) hv e
  obtain ⟨M,hm⟩ := coordinates B (j+2)
  obtain ⟨A,hA⟩ := shrink (a := j+2) (k := N+1) avoid M hm
  let J := D ∪ Set.range (fun i => row (A i))
  have only : ∀ x : Fin (N+1) → ℂ, (∀ p ∈ J, eval x p = 0) → x = 0 := by
    intro x hx
    apply hA x (fun p hp => hx p (Or.inl hp))
    intro i
    exact (eval_linForm (A i) x).symm.trans (hx _ (Or.inr (Set.mem_range_self i)))
  obtain ⟨q,hq⟩ := power_of_only_zero J only
  refine ⟨q,A,?_⟩
  intro ι _ z c hz ha r
  exact moments (t := t) S A D (fun _ hp => hp) hq z c hz ha r
