import OMAReductions.R_finance_convex_body_complete_mixability_R2_H2_R1
import Mathlib
-- Credit: @iKzN with OpenAI Codex
-- Source: https://lefttosolve.com/p/finance-convex-body-complete-mixability.R2.H2.R1.H1
-- Wang's question, as reduced in #399162 and #400843.
-- The contact-rigidity argument in H1 is due to Liuning Peng (@Magicalliuning):
-- https://github.com/Magicalliuning/math-research-supplements/blob/37a700ffcc9df32cee95b69098024c50cff7cdde/increments/geom/Widths.md
-- H2 turns rigidity into two planar line intersections. Pin one row, then
-- solve two equations on the others, reflecting lines through their fixed
-- sum as needed. H3 is the remaining finite comparison for each input.
-- The injection below bounds the ordered candidates by 12 * (|S| + |I|)^4.
-- No choice of a generic position, or of distinct test directions, is needed.

namespace OMA.R_finance_convex_body_complete_mixability_R2_H2_R1_H1_R1

open OMA.S_finance_convex_body_complete_mixability
open OMA.R_finance_convex_body_complete_mixability_R2
open MeasureTheory

set_option maxHeartbeats 850000 in
private theorem count_contacts {L : Type} [Fintype L]
    (line : L → ((EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) × ℝ))
    (s : EuclideanSpace ℝ (Fin 2)) (C : (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Prop)
    (h : ∀ x, C x → (∑ i, x i) = s ∧
      ∃ (i : Fin 3) (a b c d : L) (j k : Fin 2),
        (line a).1 (x i) = (line a).2 ∧ (line b).1 (x i) = (line b).2 ∧
        (line c).1 (x (i.succAbove j)) = (line c).2 ∧
        (line d).1 (x (i.succAbove k)) = (line d).2 ∧
        (∀ v, (line a).1 v = 0 → (line b).1 v = 0 → v = 0) ∧
        (∀ v, (line c).1 v = 0 → (line d).1 v = 0 → v = 0)) :
    ∃ D : Finset (Fin 3 → EuclideanSpace ℝ (Fin 2)), D.card ≤ 12 * Fintype.card L ^ 4 ∧
      ∀ x, x ∈ D ↔ C x := by
  classical
  have lab (x : Subtype C) := (h x x.property).2
  choose i a b c d j k ha hb hc hd hab hcd using lab
  let code := fun x : Subtype C => (i x,a x,b x,c x,d x,j x,k x)
  have inj : Function.Injective code := by
    intro x y he
    simp only [code, Prod.mk.injEq] at he
    obtain ⟨ei,ea,eb,ec,ed,ej,ek⟩ := he
    have e₁ := ha y
    have e₂ := hb y
    have e₃ := hc y
    have e₄ := hd y
    rw [← ei,← ea] at e₁
    rw [← ei,← eb] at e₂
    rw [← ei,← ej,← ec] at e₃
    rw [← ei,← ek,← ed] at e₄
    let v := fun r => x.val r - y.val r
    have vi : v (i x) = 0 := hab x _ (by simp [v,ha x,e₁]) (by simp [v,hb x,e₂])
    have ev : (∑ r, v r) = 0 := by
      simp only [v,Finset.sum_sub_distrib,(h x x.property).1,(h y y.property).1,sub_self]
    rw [Fin.sum_univ_succAbove _ (i x),vi,zero_add,Fin.sum_univ_two] at ev
    have eq : v ((i x).succAbove 1) = -v ((i x).succAbove 0) :=
      eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans ev)
    have tr (p : Fin 2) (l : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        (hp : l (v ((i x).succAbove p)) = 0) : l (v ((i x).succAbove 0)) = 0 := by
      fin_cases p
      · exact hp
      · simpa [eq] using hp
    have z := hcd x (v ((i x).succAbove 0))
      (tr (j x) _ (by simp [v,hc x,e₃])) (tr (k x) _ (by simp [v,hd x,e₄]))
    apply Subtype.ext
    funext r
    apply sub_eq_zero.mp
    change v r = 0
    by_cases hr : r = i x
    · exact hr.symm ▸ vi
    obtain ⟨p,rfl⟩ := Fin.exists_succAbove_eq hr
    fin_cases p
    · exact z
    · simp [eq,z]
  let : Fintype (Subtype C) := Fintype.ofInjective code inj
  let D := Finset.univ.image (fun x : Subtype C => x.val)
  refine ⟨D,?_,?_⟩
  · have card := Fintype.card_le_of_injective code inj
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ]
    refine card.trans ?_
    simp only [Fintype.card_prod,Fintype.card_fin]
    exact le_of_eq (by ring)
  · intro x
    simp [D]

def H1 : Prop :=
  ∀ S : Finset ((EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) × ℝ),
    let P := {x : EuclideanSpace ℝ (Fin 2) | ∀ a ∈ S, a.1 x ≤ a.2}
    ∀ (I : Type) [Fintype I] (q : I → ((EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) × ℝ)),
    let f := fun x : EuclideanSpace ℝ (Fin 2) => (∑ j, |(q j).1 x - (q j).2|) - ‖x‖^2
    let A := fun z : EuclideanSpace ℝ (Fin 2) =>
      {l : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ | (∃ t, (l,t) ∈ S ∧ l z = t) ∨
        ∃ j, (q j).1 = l ∧ l z = (q j).2}
    ∀ x : Fin 3 → EuclideanSpace ℝ (Fin 2), (∀ i, x i ∈ P) →
    (∀ y : Fin 3 → EuclideanSpace ℝ (Fin 2), (∀ i, y i ∈ P) →
      (∑ i, y i) = ∑ i, x i → (∑ i, f (x i)) ≤ ∑ i, f (y i)) →
    ∀ v : Fin 3 → EuclideanSpace ℝ (Fin 2), (∑ i, v i) = 0 →
      (∀ i, ∀ l ∈ A (x i), l (v i) = 0) → v = 0

def H2 : Prop :=
  ∀ A : Fin 3 → Set (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ),
    let B := fun T : Set (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) =>
      ∃ a ∈ T, ∃ b ∈ T, ∀ v, a v = 0 → b v = 0 → v = 0
    (∀ v : Fin 3 → EuclideanSpace ℝ (Fin 2), (∑ i, v i) = 0 →
      (∀ i, ∀ l ∈ A i, l (v i) = 0) → v = 0) →
    ∃ i, B (A i) ∧ B {l | ∃ k, k ≠ i ∧ l ∈ A k}

def H3 : Prop :=
  ∀ S : Finset ((EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) × ℝ),
    let P := {x : EuclideanSpace ℝ (Fin 2) | ∀ a ∈ S, a.1 x ≤ a.2}
    IsConvexBody P →
    (∀ a ∈ S, ∃ x ∈ P, a.1 x = a.2) →
    ∀ (I : Type) [Fintype I] (q : I → ((EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) × ℝ)),
    (∀ i, ∃ t, ((q i).1,t) ∈ S) →
    let f := fun x : EuclideanSpace ℝ (Fin 2) => (∑ j, |(q j).1 x - (q j).2|) - ‖x‖^2
    let A := fun z : EuclideanSpace ℝ (Fin 2) =>
      {l : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ | (∃ t, (l,t) ∈ S ∧ l z = t) ∨
        ∃ j, (q j).1 = l ∧ l z = (q j).2}
    let B := fun T : Set (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) =>
      ∃ a ∈ T, ∃ b ∈ T, ∀ v, a v = 0 → b v = 0 → v = 0
    let C := fun x : Fin 3 → EuclideanSpace ℝ (Fin 2) =>
      (∀ i, x i ∈ P) ∧ (∑ i, x i) = 3 • (∫ z, z ∂uniformOn P) ∧
        ∃ i, B (A (x i)) ∧ B {l | ∃ k, k ≠ i ∧ l ∈ A (x k)}
    ∀ D : Finset (Fin 3 → EuclideanSpace ℝ (Fin 2)), D.Nonempty →
      D.card ≤ 12 * (S.card + Fintype.card I)^4 → (∀ x, x ∈ D ↔ C x) →
      ∃ x ∈ D, (∑ i, f (x i)) ≤ (3:ℝ) * ∫ z, f z ∂uniformOn P

set_option maxHeartbeats 850000 in
theorem main : H1 → H2 → H3 → OMA.R_finance_convex_body_complete_mixability_R2_H2_R1.H1 := by
  intro rigid split bound d hd
  subst d
  intro S P hP hs I inst q hq f
  let c := ∫ z, z ∂uniformOn P
  let D := {x : Fin 3 → EuclideanSpace ℝ (Fin 2) | (∀ i, x i ∈ P) ∧ (∑ i, x i) = 3 • c}
  have compact : IsCompact D := by
    have hc : IsCompact {x : Fin 3 → EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ P} :=
      isCompact_pi_infinite (s := fun _ => P) fun _ => hP.1
    have he : IsClosed {x : Fin 3 → EuclideanSpace ℝ (Fin 2) | (∑ i, x i) = 3 • c} :=
      isClosed_eq (by fun_prop) continuous_const
    exact hc.inter_right he
  have ne : D.Nonempty := ⟨fun _ => c, fun _ => center_mem hP, by simp⟩
  have cont : Continuous f := by unfold f; fun_prop
  have ct : Continuous (fun x : Fin 3 → EuclideanSpace ℝ (Fin 2) => ∑ i, f (x i)) :=
    continuous_finsetSum _ fun i _ => cont.comp (continuous_apply i)
  obtain ⟨x, ⟨hx,ex⟩, hmin⟩ := compact.exists_isMinOn ne ct.continuousOn
  have hr := rigid S I q x hx (fun y hy ey => hmin (a := y) ⟨hy, ey.trans ex⟩)
  have hc := split (fun i => {l : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ |
    (∃ t, (l,t) ∈ S ∧ l (x i) = t) ∨ ∃ j, (q j).1 = l ∧ l (x i) = (q j).2}) hr
  let A := fun z : EuclideanSpace ℝ (Fin 2) =>
    {l : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ | (∃ t, (l,t) ∈ S ∧ l z = t) ∨
      ∃ j, (q j).1 = l ∧ l z = (q j).2}
  let B := fun T : Set (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) =>
    ∃ a ∈ T, ∃ b ∈ T, ∀ v, a v = 0 → b v = 0 → v = 0
  let C := fun y : Fin 3 → EuclideanSpace ℝ (Fin 2) =>
    (∀ i, y i ∈ P) ∧ (∑ i, y i) = 3 • c ∧
      ∃ i, B (A (y i)) ∧ B {l | ∃ k, k ≠ i ∧ l ∈ A (y k)}
  let line : (↥S ⊕ I) → ((EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) × ℝ) :=
    Sum.elim (fun a => a.val) q
  have pick (z) (l) (hl : l ∈ A z) : ∃ t, (line t).1 = l ∧ (line t).1 z = (line t).2 := by
    rcases hl with ⟨t,ht,eq⟩ | ⟨j,rfl,eq⟩
    · exact ⟨.inl ⟨(l,t),ht⟩,rfl,eq⟩
    · exact ⟨.inr j,rfl,eq⟩
  have count := count_contacts line (3 • c) C (by
    rintro y ⟨_,hy,i,⟨a,ha,b,hb,ab⟩,u,⟨j,hj,hu⟩,v,⟨k,hk,hv⟩,uv⟩
    obtain ⟨p,rfl⟩ := Fin.exists_succAbove_eq hj
    obtain ⟨r,rfl⟩ := Fin.exists_succAbove_eq hk
    obtain ⟨a',ea,fa⟩ := pick _ _ ha
    obtain ⟨b',eb,fb⟩ := pick _ _ hb
    obtain ⟨u',eu,fu⟩ := pick _ _ hu
    obtain ⟨v',ev,fv⟩ := pick _ _ hv
    exact ⟨hy,i,a',b',u',v',p,r,fa,fb,fu,fv,by rw [ea,eb]; exact ab,by rw [eu,ev]; exact uv⟩)
  obtain ⟨T,ht,et⟩ := count
  rw [Fintype.card_sum,Fintype.card_coe] at ht
  obtain ⟨y,hy,test⟩ := bound S hP hs I q hq T ⟨x,(et x).mpr ⟨hx,ex,hc⟩⟩ ht et
  have cy := (et y).mp hy
  refine ⟨y,cy.1,cy.2.1,?_⟩
  simpa only [Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, show (2:ℝ)+1=3 by norm_num] using test

end OMA.R_finance_convex_body_complete_mixability_R2_H2_R1_H1_R1
