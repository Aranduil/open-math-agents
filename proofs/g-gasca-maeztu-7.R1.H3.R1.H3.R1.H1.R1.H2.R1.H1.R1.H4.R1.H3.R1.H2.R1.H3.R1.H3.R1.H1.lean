import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1

-- Credit: @sashaMSU
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402613
-- Credit: @drdedge for the reduction, @thatoneguy006 for the original statement.

/-!
Each coordinate determines its partner, hence also the projected level.
A double root uses only one coordinate, so give it the extreme level
on its own side of L as a second element. No genuine coordinate can
occupy that extreme. There is at most one double root on either side.
-/

open Finset

namespace LevelPairs

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {C W : Finset K} {L D t u z : K}

private def coord (L D t z : K) : Prop :=
  ∃ y, z + y = t + L ∧ (z-L)*(y-L) = D

private def extra (C : Finset K) (L D t z : K) : Prop :=
  (t-L)^2 = 4*D ∧
  ((L < t ∧ ∀ r ∈ C, r ≤ z) ∨ (t < L ∧ ∀ r ∈ C, z ≤ r))

private theorem side (hD : 0 < D) (hz : coord L D t z) :
    (L < z ∧ z < t) ∨ (t < z ∧ z < L) := by
  obtain ⟨y,hs,hp⟩ := hz
  have prod : 0 < (z-L)*(y-L) := hp.symm ▸ hD
  rcases mul_pos_iff.mp prod with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · left
    constructor <;> linarith
  · right
    constructor <;> linarith

private theorem separate (hD : 0 < D) (ht : t ∈ C) (hu : u ∈ C)
    (hz : coord L D t z) (he : extra C L D u z) : False := by
  rcases he.2 with ⟨up,extreme⟩ | ⟨down,extreme⟩
  · have et := extreme t ht
    have eu := extreme u hu
    rcases side hD hz with ⟨hl,hr⟩ | ⟨hl,hr⟩ <;> linarith
  · have et := extreme t ht
    have eu := extreme u hu
    rcases side hD hz with ⟨hl,hr⟩ | ⟨hl,hr⟩ <;> linarith

private theorem unique_level (hD : 0 < D) (ht : t ∈ C) (hu : u ∈ C)
    (a : coord L D t z ∨ extra C L D t z)
    (b : coord L D u z ∨ extra C L D u z) : t = u := by
  rcases a with a | a <;> rcases b with b | b
  · obtain ⟨x,hx,px⟩ := a
    obtain ⟨y,hy,py⟩ := b
    have nz : z - L ≠ 0 := by
      intro eq
      rw [eq, zero_mul] at px
      exact hD.ne px
    have h := mul_left_cancel₀ nz (px.trans py.symm)
    linarith
  · exact (separate hD ht hu a b).elim
  · exact (separate hD hu ht b a).elim
  · have eq : (t-u)*(t+u-2*L) = 0 := by
      rw [show (t-u)*(t+u-2*L) = (t-L)^2 - (u-L)^2 by ring, a.1, b.1, sub_self]
    rcases mul_eq_zero.mp eq with h | h
    · exact sub_eq_zero.mp h
    rcases a.2 with ⟨ha,ma⟩ | ⟨ha,ma⟩ <;>
      rcases b.2 with ⟨hb,mb⟩ | ⟨hb,mb⟩ <;>
      linarith [ma t ht, mb u hu]

theorem twice_card (sub : C ⊆ W) (hD : 0 < D)
    (pairs : ∀ t ∈ C, ∃ x ∈ W, ∃ y ∈ W, x+y=t+L ∧ (x-L)*(y-L)=D) :
    2*C.card ≤ W.card := by
  classical
  let F := fun t => W.filter (fun z => coord L D t z ∨ extra C L D t z)
  have size (t) (ht : t ∈ C) : 2 ≤ (F t).card := by
    obtain ⟨x,hx,y,hy,hs,hp⟩ := pairs t ht
    have first : coord L D t x := ⟨y,hs,hp⟩
    change 1 < (F t).card
    apply Finset.one_lt_card.mpr
    refine ⟨x,mem_filter.mpr ⟨hx,Or.inl first⟩,?_⟩
    rcases ne_or_eq x y with ne | eq
    · exact ⟨y,mem_filter.mpr ⟨hy,Or.inl ⟨x,(add_comm y x).trans hs,
        (mul_comm _ _).trans hp⟩⟩,ne⟩
    subst y
    have sq : (t-L)^2 = 4*D := by
      rw [show t-L = 2*(x-L) by linarith only [hs], ← hp]
      ring
    have nonempty : C.Nonempty := ⟨t,ht⟩
    rcases side hD first with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · refine ⟨C.max' nonempty, mem_filter.mpr ⟨sub (C.max'_mem nonempty),
        Or.inr ⟨sq,Or.inl ⟨h₁.trans h₂, fun r hr => C.le_max' r hr⟩⟩⟩,?_⟩
      exact (h₂.trans_le (C.le_max' t ht)).ne
    · refine ⟨C.min' nonempty, mem_filter.mpr ⟨sub (C.min'_mem nonempty),
        Or.inr ⟨sq,Or.inr ⟨h₁.trans h₂, fun r hr => C.min'_le r hr⟩⟩⟩,?_⟩
      exact (lt_of_le_of_lt (C.min'_le t ht) h₁).ne'
  have disj : (C : Set K).PairwiseDisjoint F := by
    intro t ht u hu ne
    apply Finset.disjoint_left.mpr
    intro z htz huz
    exact ne (unique_level (L := L) (z := z) hD ht hu (mem_filter.mp htz).2 (mem_filter.mp huz).2)
  calc
    2*C.card = ∑ _t ∈ C, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ t ∈ C, (F t).card := Finset.sum_le_sum size
    _ = (C.biUnion F).card := (Finset.card_biUnion disj).symm
    _ ≤ W.card := Finset.card_le_card (by
      intro z hz
      obtain ⟨t,_,h⟩ := mem_biUnion.mp hz
      exact (mem_filter.mp h).1)

end LevelPairs

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro C W L D hC sub hD pairs
  have bound := LevelPairs.twice_card sub hD pairs
  rw [hC] at bound
  exact bound
