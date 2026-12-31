import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H3_R1_H1_R1
import Mathlib
open Filter Finset Real NumberField EuclideanGeometry
open scoped Classical Pointwise ComplexConjugate nonZeroDivisors
-- Credit: Liam Price
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dbec597fb28b745a4ef9e7998a622465501c13b4/proofs/Erdos89.erdos_89.R3.H2.R2.H3.R1.H3.R1.H1.R1.H2.lean
/- Adapted from Liam Price, Erdos89, Apache-2.0.
Source: prev_work/tmp/Planar89.lean. No admitted declarations. -/

noncomputable section
namespace Erdos89
abbrev Segment := ℂ × ℂ
def vec (p : Segment) : ℂ := p.2 - p.1
variable {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
def freq (A : Finset α) (f : α → β) (y : β) : ℝ := (A.filter fun x => f x = y).card
namespace Classes
lemma card_or {α : Type*} {D : Finset α} (p q : α → Prop)
    (h : ∀ s ∈ D, p s ∨ q s) {x y : ℝ}
    (h₁ : ∀ A ⊆ D, (∀ s ∈ A, p s) → (A.card:ℝ) ≤ x)
    (h₂ : ∀ A ⊆ D, (∀ s ∈ A, q s) → (A.card:ℝ) ≤ y) :
    (D.card:ℝ) ≤ x+y := by
  have hh : (D.card:ℝ) = ((D.filter p).card:ℝ) + (D.filter (fun s => ¬p s)).card := by
    rw [← Nat.cast_add,card_filter_add_card_filter_not]
  rw [hh]
  exact add_le_add (h₁ _ (filter_subset ..) fun _ hs => (mem_filter.mp hs).2)
    (h₂ _ (filter_subset ..) fun _ hs => (h _ (mem_filter.mp hs).1).resolve_left (mem_filter.mp hs).2)
end Classes
namespace Levels
variable {P V : Finset ℂ} {D : Finset Segment} {u : ℝ}
lemma labels_lower {α β : Type*} [DecidableEq β] {A : Finset α} {J : Finset β} {f : α → β}
    (h : ∀ i ∈ J, u ≤ freq A f i) : J.card*u ≤ (A.card:ℝ) := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum h).trans ?_
  unfold freq
  rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
  exact Nat.cast_le.mpr (card_filter_le _ _)
lemma many_steps (hs : ∀ x ∈ V, ∀ y ∈ V,
      P.card/2 ≤ ((P.filter fun z => (x,z) ∈ D ∧ (y,z) ∈ D).card:ℝ)) :
    ((V - V).card:ℝ)*P.card ≤ 2*((D.image vec).card:ℝ)^2 := by
  let S := D.image vec
  have hf (w) (hw : w ∈ V - V) : P.card/2 ≤ freq (S ×ˢ S) vec w := by
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hw
    apply (hs _ hx _ hy).trans
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun z => (z-x,z-y))
    · intro z hz
      obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem vec h₁,mem_image_of_mem vec h₂⟩,
        by simp [vec]⟩
    · exact fun _ _ _ _ h => sub_left_inj.mp (congrArg Prod.fst h)
  have he := labels_lower hf
  rw [card_product,Nat.cast_mul] at he
  unfold S at he
  linarith
lemma neighbor_subset (P : Finset ℂ) (D : Finset Segment) :
    ∃ V ⊆ P, ((P \ V).card:ℝ)*P.card ≤ 4*((P ×ˢ P \ D).card:ℝ) ∧
      ((V - V).card:ℝ)*P.card ≤ 2*((D.image vec).card:ℝ)^2 := by
  let B := P ×ˢ P \ D
  let V := P.filter fun x => freq B Prod.fst x ≤ (P.card:ℝ)/4
  have h (x) (hx : x ∈ P \ V) : (P.card:ℝ)/4 ≤ freq B Prod.fst x :=
    le_of_not_ge fun h' => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h'⟩)
  refine ⟨V,filter_subset ..,by change _ ≤ 4*(B.card:ℝ); linarith [labels_lower h],many_steps ?_⟩
  intro x hx y hy
  let W := P.filter fun z => (x,z) ∈ D ∧ (y,z) ∈ D
  have hb (x) (hx : x ∈ V) (A : Finset ℂ) (ha : A ⊆ P \ W)
      (he : ∀ z ∈ A, (x,z) ∉ D) : (A.card:ℝ) ≤ P.card/4 := by
    obtain ⟨hx,hg⟩ := mem_filter.mp hx
    apply le_trans _ hg
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun z => (x,z))
    · exact fun z hz => mem_filter.mpr ⟨mem_sdiff.mpr
        ⟨mem_product.mpr ⟨hx,(mem_sdiff.mp (ha hz)).1⟩,he z hz⟩,rfl⟩
    · exact fun _ _ _ _ h => congrArg Prod.snd h
  have he : ((P \ W).card:ℝ) ≤ P.card/4 + P.card/4 := by
    apply Classes.card_or (fun z => (x,z) ∉ D) (fun z => (y,z) ∉ D) _ (hb _ hx) (hb _ hy)
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
    exact not_and_or.mp (fun h => hz' (mem_filter.mpr ⟨hz,h⟩))
  have hv : ((P \ W).card:ℝ) + W.card = P.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (show W ⊆ P from filter_subset ..)
  change _ ≤ (W.card:ℝ)
  linarith
end Levels
end Erdos89
open Erdos89
set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H3_R1_H1_R1.H2 := by
  intro P D ε X hn hm hu
  change ((D.image vec).card:ℝ) ≤ 4*P.card*X^2 at hu
  obtain ⟨V,hV,hv,hD⟩ := Levels.neighbor_subset P D
  refine ⟨V,hV,le_of_mul_le_mul_right ?_ (Nat.cast_pos.mpr hn),
    le_of_mul_le_mul_right ?_ (Nat.cast_pos.mpr hn)⟩
  · nlinarith
  · have hsq := pow_le_pow_left₀ (show 0 ≤ ((D.image vec).card:ℝ) by positivity) hu 2
    nlinarith
end
