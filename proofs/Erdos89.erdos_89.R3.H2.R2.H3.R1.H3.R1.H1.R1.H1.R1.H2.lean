import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1
import Mathlib
open Filter Finset Real NumberField EuclideanGeometry
open scoped Classical Pointwise ComplexConjugate nonZeroDivisors
/- Adapted from Liam Price, Erdos89, Apache-2.0.
Source: prev_work/tmp/Planar89.lean. No admitted declarations. -/

noncomputable section
namespace Erdos89
abbrev Segment := ℂ × ℂ
def vec (p : Segment) : ℂ := p.2 - p.1
variable {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
def freq (A : Finset α) (f : α → β) (y : β) : ℝ := (A.filter fun x => f x = y).card
theorem freq_sum {A : Finset α} {B : Finset β} {f : α → β}
    (h : ∀ x ∈ A, f x ∈ B) : ∑ y ∈ B, freq A f y = (A.card:ℝ) := by
  unfold freq
  rw [← Nat.cast_sum,← card_eq_sum_card_fiberwise h]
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
  have he : J ⊆ J ∪ A.image f := subset_union_left
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum h).trans ((sum_le_sum_of_subset_of_nonneg he
    (fun _ _ _ => Nat.cast_nonneg _)).trans_eq (freq_sum (fun x hx =>
      mem_union_right _ (mem_image_of_mem _ hx))))
end Levels
namespace Orders
variable {P : Finset ℂ} {D D₁ D₂ : Finset Segment} {ω X : ℝ}
def forms (D₁ D₂ : Finset Segment) (s : Segment) :=
  freq (D₂.image vec ×ˢ D₁.image vec) vec (vec s)
theorem frequent_count (hn : 0 < P.card) (hw : 0 < ω)
    (h₁ : ((D₁.image vec).card:ℝ) ≤ ω*P.card*X)
    (h₂ : ((D₂.image vec).card:ℝ) ≤ ω*P.card*X)
    (hD : ∀ s ∈ D, ω^2*P.card/4 ≤ forms D₁ D₂ s) :
    ((D.image vec).card:ℝ) ≤ 4*P.card*X^2 := by
  have hl (x) (hx : x ∈ D.image vec) :
      ω^2*P.card/4 ≤ freq (D₂.image vec ×ˢ D₁.image vec) vec x := by
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    exact hD s hs
  have h := Levels.labels_lower hl
  rw [card_product,Nat.cast_mul] at h
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ω^2*P.card)
  linarith [mul_le_mul h₂ h₁ (by positivity) ((Nat.cast_nonneg _).trans h₂)]
end Orders
end Erdos89
open Erdos89
set_option maxHeartbeats 400000 in
theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro P D D₁ D₂ ω X hn hw h₁ h₂
  dsimp only
  intro hD
  exact Orders.frequent_count hn hw h₁ h₂ hD
end
