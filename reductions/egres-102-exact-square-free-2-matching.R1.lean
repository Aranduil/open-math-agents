import OMAStatements.S_egres_102_exact_square_free_2_matching
import Mathlib

-- Credit: @iKzN with OpenAI Codex
-- EGRES 102. Count endpoints and distinct neighbourhoods in ordinary 2-matchings.

namespace OMA.R_egres_102_exact_square_free_2_matching_R1

open OMA.S_egres_102_exact_square_free_2_matching Finset
open scoped Classical

-- If a square survives, cut one edge. Both deleted rows have unchanged
-- representatives at the opposite corners, and at least one new leaf appears.
private theorem cut {n : ℕ} {G F : Fin n → Fin n → Bool}
    (sub : IsSubgraph n F G) (bd : ∀ v, deg n F v ≤ 2) (sq : HasSquare n F) :
  let score (F : Fin n → Fin n → Bool) :=
    (univ.filter fun v => deg n F v = 1).card +
      2 * ((univ.filter fun v => deg n F v = 2).image
        fun v => univ.filter fun j => F v j = true).card
  ∃ D, IsSubgraph n D G ∧ (∀ v, deg n D v ≤ 2) ∧ score F < score D := by
  intro score
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd',cd,eab,ebc,ecd,eda⟩ := sq
  let N (X : Fin n → Fin n → Bool) (v : Fin n) := univ.filter fun j => X v j = true
  have two {v x y : Fin n} (xy : x ≠ y) (hx : F v x = true) (hy : F v y = true) :
      N F v = {x,y} := by
    symm
    apply eq_of_subset_of_card_le
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact mem_filter.mpr ⟨mem_univ _, hx⟩
      · rw [mem_singleton.mp hj]
        exact mem_filter.mpr ⟨mem_univ _, hy⟩
    · simpa [xy] using (show (N F v).card ≤ 2 from bd v)
  have ra := two bd' eab ((sub.1.1 a d).trans eda)
  have rb := two ac ((sub.1.1 b a).trans eab) ebc
  have rc := two bd' ((sub.1.1 c b).trans ebc) ecd
  have rd := two ac eda ((sub.1.1 d c).trans ecd)
  let D := fun i j => if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then false else F i j
  have keep (i j : Fin n) (h : D i j = true) : F i j = true := by
    unfold D at h
    split at h
    · contradiction
    · exact h
  have subD : IsSubgraph n D G := by
    refine ⟨⟨?_, ?_⟩, fun i j h => sub.2 i j (keep i j h)⟩
    · intro i j
      simp only [D, sub.1.1 i j]
      have e : ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) ↔
          ((j = a ∧ i = b) ∨ (j = b ∧ i = a)) := by tauto
      simp only [e]
    · intro i
      simp [D, sub.1.2]
  have bdD : ∀ v, deg n D v ≤ 2 := by
    intro v
    apply le_trans _ (bd v)
    apply card_le_card
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, keep v j (mem_filter.mp hj).2⟩
  have stay (v : Fin n) (va : v ≠ a) (vb : v ≠ b) : N D v = N F v := by
    simp [N, D, va, vb]
  have da : deg n F a = 2 := by change (N F a).card = 2; rw [ra]; simp [bd']
  have db : deg n F b = 2 := by change (N F b).card = 2; rw [rb]; simp [ac]
  have leaf : deg n D a = 1 := by
    have e : N D a = (N F a).erase b := by
      ext j
      simp [N, D, ab]
    change (N D a).card = 1
    rw [e, card_erase_of_mem (show b ∈ N F a by simp [ra])]
    exact congrArg (fun k : ℕ => k - 1) da
  have gain : (univ.filter fun v => deg n F v = 1).card <
      (univ.filter fun v => deg n D v = 1).card := by
    apply card_lt_card
    constructor
    · intro v hv
      have h := (mem_filter.mp hv).2
      have va : v ≠ a := fun e => by subst v; omega
      have vb : v ≠ b := fun e => by subst v; omega
      exact mem_filter.mpr ⟨mem_univ _, (congrArg Finset.card (stay v va vb)).trans h⟩
    · intro h
      have := (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ a, leaf⟩))).2
      omega
  have retain : ((univ.filter fun v => deg n F v = 2).image (N F)).card ≤
      ((univ.filter fun v => deg n D v = 2).image (N D)).card := by
    apply card_le_card
    intro s hs
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
    suffices ∃ u, N D u = N F v by
      obtain ⟨u,hu⟩ := this
      exact mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_univ _,
        (congrArg Finset.card hu).trans (mem_filter.mp hv).2⟩, hu⟩
    by_cases va : v = a
    · exact ⟨c, by rw [va, stay c ac.symm bc.symm, rc, ra]⟩
    by_cases vb : v = b
    · exact ⟨d, by rw [vb, stay d ad.symm bd'.symm, rd, rb]⟩
    exact ⟨v,stay v va vb⟩
  exact ⟨D, subD, bdD, Nat.add_lt_add_of_lt_of_le gain (Nat.mul_le_mul_left 2 retain)⟩

-- Without squares the score coincides with twice the edge count.
def H1 : Prop :=
  ∀ (n : ℕ) (F : Fin n → Fin n → Bool), IsSimpleGraph n F →
  (∀ v, deg n F v ≤ 2) → ¬ HasSquare n F →
  let score (F : Fin n → Fin n → Bool) :=
    (univ.filter fun v => deg n F v = 1).card +
      2 * ((univ.filter fun v => deg n F v = 2).image
        fun v => univ.filter fun j => F v j = true).card
  score F = 2 * edgeCount n F

-- Maximize a sum of leaf rewards and distinct two-element row rewards.
-- There is no restriction on the cycles of the candidate or its competitors.
def H2 : Prop :=
  ∃ f : List Bool → List Bool, PolyTimeFun f ∧
  ∀ (n : ℕ) (G : Fin n → Fin n → Bool), IsSimpleGraph n G →
  let score (F : Fin n → Fin n → Bool) :=
    (univ.filter fun v => deg n F v = 1).card +
      2 * ((univ.filter fun v => deg n F v = 2).image
        fun v => univ.filter fun j => F v j = true).card
  ∃ F, f (encodeGraph n G) = encodeGraph n F ∧ IsSubgraph n F G ∧
    (∀ v, deg n F v ≤ 2) ∧
    ∀ D, IsSubgraph n D G → (∀ v, deg n D v ≤ 2) → score D ≤ score F

theorem main : H1 → H2 → type_of% @OMA.S_egres_102_exact_square_free_2_matching.main := by
  rintro h ⟨f, poly, opt⟩
  refine ⟨f, poly, ?_⟩
  intro n G simple
  obtain ⟨F, encoded, sub, bd, best⟩ := opt n G simple
  have free : ¬ HasSquare n F := by
    intro sq
    obtain ⟨D, sd, dd, improves⟩ := cut sub bd sq
    exact (best D sd dd).not_gt improves
  refine ⟨F, encoded, ⟨sub, bd, free⟩, ?_⟩
  rintro D ⟨sd, dd, fd⟩
  have comp := best D sd dd
  have eqF := h n F sub.1 bd free
  have eqD := h n D sd.1 dd fd
  have dbl : 2 * edgeCount n D ≤ 2 * edgeCount n F :=
    eqD.ge.trans (comp.trans eqF.le)
  omega

end OMA.R_egres_102_exact_square_free_2_matching_R1
