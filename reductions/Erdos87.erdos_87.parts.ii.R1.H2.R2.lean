import OMAReductions.R_Erdos87_erdos_87_parts_ii_R1
import Mathlib

-- Credit: @kumagi
/-!
# Erdős 87(ii): one-vertex extensions and ordered pairs of supports

Source: https://www.erdosproblems.com/87, second question.

Suppose s vertices still admit a colouring avoiding both copies of G,
but s+1 do not. In any avoiding colouring on s vertices a new vertex
must complete a red or a blue copy, whichever edges we give it. A support
is the set of old vertices to which such a copy needs an edge from the
new vertex. Count each support just once.

Use the greedy ordering method for Property B, as in Ferber and Shapira,
https://arxiv.org/abs/1903.04968. Here the red and blue families can
differ, and we keep the actual sizes of both supports. Every ordering
has a red support ending precisely where a blue support starts. For sizes
a and b a given pair covers at most 1 / (a * choose(a+b-1,a)) of orders.

For a vertex-critical graph every support has at least d = k-1 points.
Thus at least d * choose(2d-1,d) distinct pairs meeting in one vertex
are required. The remaining H2 asks for a single uncovered order in
the high-weight case. The converse shows it is necessary too.
-/

namespace OMA.R_Erdos87_erdos_87_parts_ii_R1_H2_R2
open Finset SimpleGraph
open scoped Classical

/-- A bound for any two families covering all cuts. Proved in support_bound. -/
def H1 : Prop := ∀ (s : ℕ) (R B : Finset (Finset (Fin s))),
    (∀ A ∈ R, A.Nonempty) → (∀ A ∈ B, A.Nonempty) →
    (∀ T : Finset (Fin s), (∃ A ∈ R, A ⊆ T) ∨ (∃ A ∈ B, Disjoint A T)) →
    let P := (R ×ˢ B).filter fun z => (z.1 ∩ z.2).card = 1
    (1 : ℚ) ≤ ∑ z ∈ P,
      (1 : ℚ) / ((z.1.card : ℚ) * ((z.1 ∪ z.2).card.choose z.1.card : ℚ)) ∧
    ∀ σ : Equiv.Perm (Fin s), ∃ A ∈ R, ∃ D ∈ B, (A ∩ D).card = 1 ∧ ∀ a ∈ A, ∀ b ∈ D, σ a ≤ σ b

/-- In the critical case with many ordered support pairs at every avoiding
colouring of order s, find one colouring and one uncovered ordering.
Roots records distinct neighbourhoods, ignoring the multiplicity of witnesses. -/
def H2 : Prop :=
  let Copies {n s : ℕ} (G : SimpleGraph (Fin n)) (C : SimpleGraph (Fin s)) : Prop :=
    ∃ f : Fin n → Fin s, Function.Injective f ∧ ∀ u v, G.Adj u v → C.Adj (f u) (f v)
  let Roots {n s : ℕ} (G : SimpleGraph (Fin n)) (C : SimpleGraph (Fin s)) :=
    (univ : Finset (Finset (Fin s))).filter fun A =>
      ∃ f : Fin n → Option (Fin s), Function.Injective f ∧
        (∀ u v x y, G.Adj u v → f u = some x → f v = some y → C.Adj x y) ∧
        (∀ x, x ∈ A ↔ ∃ u v, G.Adj u v ∧ f u = none ∧ f v = some x)
  ∃ M K : ℕ, 1 ≤ M ∧ ∀ k : ℕ, K ≤ k → ∃ m : ℕ,
    (∀ C : SimpleGraph (Fin m),
      (∃ S : Finset (Fin m), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → C.Adj u v) ∨
      (∃ T : Finset (Fin m), T.card = k ∧ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → ¬ C.Adj u v)) ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∃ col : Fin n → Fin k, ∀ u v : Fin n, G.Adj u v → col u ≠ col v) →
      (∀ col : Fin n → Fin (k - 1), ∃ u v : Fin n, G.Adj u v ∧ col u = col v) →
      (∀ x, ∃ c : Fin n → Fin (k-1),
        (∀ u v, G.Adj u v → u ≠ x → v ≠ x → c u ≠ c v) ∧
        ∀ i, ∃ y, G.Adj x y ∧ c y = i) →
      ∀ s : ℕ, M * (s+1) ≤ m →
      (∃ C : SimpleGraph (Fin s), ¬ Copies G C ∧ ¬ Copies G Cᶜ) →
      (∀ C : SimpleGraph (Fin s), ¬ Copies G C → ¬ Copies G Cᶜ →
        let P := (Roots G C ×ˢ Roots G Cᶜ).filter fun z => (z.1 ∩ z.2).card = 1
        (k-1) * ((k-1)+(k-2)).choose (k-1) ≤ P.card ∧
        (1 : ℚ) ≤ ∑ z ∈ P,
          (1 : ℚ) / ((z.1.card : ℚ) * ((z.1 ∪ z.2).card.choose z.1.card : ℚ))) →
      ∃ C : SimpleGraph (Fin s), ¬ Copies G C ∧ ¬ Copies G Cᶜ ∧
        ∃ σ : Equiv.Perm (Fin s), ∀ A ∈ Roots G C, ∀ D ∈ Roots G Cᶜ,
          (A ∩ D).card = 1 → ∃ a ∈ A, ∃ b ∈ D, σ b < σ a


variable {s : ℕ}

private lemma move (X A S : Finset (Fin s)) (ha : A ⊆ X) (hs : S ⊆ X)
    (h : S.card = A.card) (w v : Fin s) (hw : w ∈ S) (hv : v ∈ A) :
    ∃ τ : Equiv.Perm (Fin s), τ w = v ∧
      ∀ x ∈ X, τ x ∈ X ∧ (x ∈ S ↔ τ x ∈ A) := by
  let lift (T : Finset (Fin s)) (ht : T ⊆ X) : T ≃ {x : X // x.val ∈ T} :=
    { toFun := fun x => ⟨⟨x.val, ht x.property⟩, x.property⟩
      invFun := fun x => ⟨x.val.val, x.property⟩
      left_inv := by intro; rfl
      right_inv := by intro; rfl }
  let f := (lift S hs).symm.trans ((equivOfCardEq h).trans (lift A ha))
  let w' : {x : X // x.val ∈ S} := ⟨⟨w,hs hw⟩,hw⟩
  let v' : {x : X // x.val ∈ A} := ⟨⟨v,ha hv⟩,hv⟩
  let e := f.trans (Equiv.swap (f w') v')
  refine ⟨Equiv.Perm.ofSubtype e.extendSubtype, ?_, ?_⟩
  · rw [Equiv.Perm.ofSubtype_apply_of_mem _ (hs hw),
      Equiv.extendSubtype_apply_of_mem e ⟨w,hs hw⟩ hw]
    have he : e w' = v' := Equiv.swap_apply_left _ _
    exact congrArg (fun a => a.val.val) he
  · intro x hx
    rw [Equiv.Perm.ofSubtype_apply_of_mem _ hx]
    refine ⟨Subtype.property _, fun h' => ?_, fun h' => ?_⟩
    · rw [Equiv.extendSubtype_apply_of_mem e ⟨x,hx⟩ h']
      exact (e ⟨⟨x,hx⟩,h'⟩).property
    · exact of_not_not fun hn => Equiv.extendSubtype_not_mem e ⟨x,hx⟩ hn h'

private lemma initial_unique (X : Finset (Fin s)) (σ : Equiv.Perm (Fin s))
    {u v : Fin s} (hu : u ∈ X) (hv : v ∈ X)
    (he : (X.filter fun x => σ x ≤ σ u).card =
      (X.filter fun x => σ x ≤ σ v).card) : u = v := by
  have lt (a b : Fin s) (hb : b ∈ X) (h : σ a < σ b) :
      (X.filter fun x => σ x ≤ σ a).card < (X.filter fun x => σ x ≤ σ b).card := by
    apply card_lt_card
    refine ⟨fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,
      le_trans (mem_filter.mp hx).2 h.le⟩, fun bad => ?_⟩
    exact h.not_ge (mem_filter.mp (bad (mem_filter.mpr ⟨hb,le_rfl⟩))).2
  apply σ.injective
  exact le_antisymm (le_of_not_gt fun h => (lt v u hu h).ne he.symm)
    (le_of_not_gt fun h => (lt u v hv h).ne he)


/-- A fixed pair can be separated in at most one out of every
a * choose(a+b-1,a) orders. The factor a specifies the last element on the left. -/
private lemma weigh (A B : Finset (Fin s)) (h : (A ∩ B).card = 1) :
    let Q := (univ : Finset (Equiv.Perm (Fin s))).filter
      (fun σ => ∀ a ∈ A, ∀ b ∈ B, σ a ≤ σ b)
    Q.card * (A.card * (A ∪ B).card.choose A.card) ≤
      Fintype.card (Equiv.Perm (Fin s)) := by
  intro Q
  obtain ⟨v,hv⟩ := card_eq_one.mp h
  obtain ⟨ha,hb⟩ := mem_inter.mp (show v ∈ A ∩ B by simp [hv])
  let X := A ∪ B
  let I : Finset (Σ _ : Finset (Fin s), Fin s) :=
    (X.powersetCard A.card).sigma (fun S => S)
  have hi : I.card = A.card * X.card.choose A.card := by
    unfold I
    rw [card_sigma]
    calc
      _ = ∑ _S ∈ X.powersetCard A.card, A.card :=
        sum_congr rfl fun _ hs => (mem_powersetCard.mp hs).2
      _ = _ := by rw [sum_const, smul_eq_mul, card_powersetCard, mul_comm]
  have reloc (i : Σ _ : Finset (Fin s), Fin s) :
      ∃ τ : Equiv.Perm (Fin s), i ∉ I ∨
        τ i.2 = v ∧ ∀ x ∈ X, τ x ∈ X ∧ (x ∈ i.1 ↔ τ x ∈ A) := by
    by_cases hm : i ∈ I
    · obtain ⟨hs, hw⟩ := mem_sigma.mp hm
      obtain ⟨hs', he⟩ := mem_powersetCard.mp hs
      obtain ⟨τ, ht⟩ := move X A _ subset_union_left hs' he _ _ hw ha
      exact ⟨τ, Or.inr ht⟩
    · exact ⟨Equiv.refl _, Or.inl hm⟩
  choose τ ht using reloc
  let code := fun z : Equiv.Perm (Fin s) × (Σ _ : Finset (Fin s), Fin s) =>
    (τ z.2).trans z.1
  have dec {z} (hz : z ∈ Q ×ˢ I) :
      z.2.2 ∈ X ∧ z.2.1.card = A.card ∧
      z.2.1 = X.filter fun x => code z x ≤ code z z.2.2 := by
    obtain ⟨hq,hm⟩ := mem_product.mp hz
    have ord := (mem_filter.mp hq).2
    obtain ⟨hs, hw⟩ := mem_sigma.mp hm
    obtain ⟨hs', he⟩ := mem_powersetCard.mp hs
    obtain ⟨hw', hp⟩ := (ht _).resolve_left (not_not.mpr hm)
    refine ⟨hs' hw, he, ?_⟩
    ext x
    simp only [mem_filter, code, Equiv.trans_apply, hw']
    constructor
    · intro hx
      exact ⟨hs' hx, ord _ ((hp x (hs' hx)).2.mp hx) v hb⟩
    · rintro ⟨hx,hl⟩
      apply (hp x hx).2.mpr
      rcases mem_union.mp (hp x hx).1 with hu | hu
      · exact hu
      · rw [z.1.injective (le_antisymm hl (ord v ha _ hu))]; exact ha
  rw [← show I.card = A.card * (A ∪ B).card.choose A.card from hi, ← card_product]
  rw [← card_univ]
  apply card_le_card_of_injOn code (fun _ _ => mem_univ _)
  rintro ⟨σ,S,w⟩ hz ⟨σ',S',w'⟩ hz' hcode
  obtain ⟨hw,hc,hd⟩ := dec hz
  obtain ⟨hw',hc',hd'⟩ := dec hz'
  rw [hcode] at hd
  have he : w = w' := initial_unique X _ hw hw' (by rw [← hd, ← hd', hc, hc'])
  subst w'
  have heS : S = S' := hd.trans hd'.symm
  subst S'
  have heσ : σ = σ' := by
    apply Equiv.ext
    intro x
    obtain ⟨y,rfl⟩ := (τ ⟨S,w⟩).surjective x
    exact congrArg (fun e : Equiv.Perm (Fin s) => e y) hcode
  rw [heσ]


/-- Scan the vertices in rank order. Keep a vertex unless adding it
would finish a red support. Every rejected vertex is the last member
of some red support. -/
private lemma greedy (R : Finset (Finset (Fin s))) (hR : ∀ A ∈ R, A.Nonempty)
    (σ : Equiv.Perm (Fin s)) (t : ℕ) (ht : t ≤ s) :
    ∃ T : Finset (Fin s), (∀ A ∈ R, ¬A ⊆ T) ∧ (∀ x ∈ T, (σ x).val < t) ∧
      ∀ x, (σ x).val < t → x ∉ T →
        ∃ A ∈ R, x ∈ A ∧ ∀ a ∈ A, σ a ≤ σ x := by
  induction t with
  | zero =>
    refine ⟨∅, ?_, by simp, by simp⟩
    intro A ha h
    obtain ⟨x,hx⟩ := hR A ha
    exact notMem_empty _ (h hx)
  | succ t ih =>
    obtain ⟨T,free,early,blocked⟩ := ih (by omega)
    let v := σ.symm ⟨t,ht⟩
    have hv : (σ v).val = t := by simp [v]
    by_cases h : ∃ A ∈ R, A ⊆ insert v T
    · refine ⟨T,free,fun x hx => Nat.lt_succ_of_lt (early x hx),?_⟩
      intro x hx hn
      by_cases he : (σ x).val < t
      · exact blocked x he hn
      have : x = v := σ.injective (Fin.ext (by omega))
      subst x
      obtain ⟨A,ha,hs⟩ := h
      refine ⟨A,ha,?_,?_⟩
      · by_contra hn'
        exact free A ha fun y hy => (mem_insert.mp (hs hy)).resolve_left
          (fun e => hn' (e ▸ hy))
      · intro y hy
        rcases mem_insert.mp (hs hy) with rfl | h'
        · exact le_rfl
        · exact Fin.le_def.mpr ((early y h').le.trans_eq hv.symm)
    · refine ⟨insert v T,fun A ha hs => h ⟨A,ha,hs⟩,?_,?_⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · omega
        · exact Nat.lt_succ_of_lt (early x hx)
      · intro x hx hn
        have ne : (σ x).val ≠ t := fun e => hn (mem_insert.mpr
          (Or.inl (σ.injective (Fin.ext (by omega)))))
        exact blocked x (by omega) (fun h => hn (mem_insert_of_mem h))

theorem support_bound : H1 := by
  intro s R B hR hB cover P
  let Q := fun z : Finset (Fin s) × Finset (Fin s) =>
    (univ : Finset (Equiv.Perm (Fin s))).filter
      fun σ => ∀ a ∈ z.1, ∀ b ∈ z.2, σ a ≤ σ b
  have all : (univ : Finset (Equiv.Perm (Fin s))) ⊆ P.biUnion Q := by
    intro σ _
    obtain ⟨T,free,_,blocked⟩ := greedy R hR σ s le_rfl
    rcases cover T with ⟨A,ha,hs⟩ | ⟨C,hc,hs⟩
    · exact (free A ha hs).elim
    obtain ⟨v,hv,hmin⟩ := C.exists_min_image σ (hB C hc)
    obtain ⟨A,ha,hv',hmax⟩ := blocked v (σ v).isLt (Finset.disjoint_left.mp hs hv)
    have ord (a) (h : a ∈ A) (b) (hb : b ∈ C) : σ a ≤ σ b :=
      (hmax a h).trans (hmin b hb)
    have hone : A ∩ C = {v} := by
      ext x
      rw [mem_inter,mem_singleton]
      exact ⟨fun h => σ.injective (le_antisymm (hmax x h.1) (hmin x h.2)),
        by rintro rfl; exact ⟨hv',hv⟩⟩
    exact mem_biUnion.mpr ⟨(A,C), mem_filter.mpr ⟨mem_product.mpr ⟨ha,hc⟩,
      show (A ∩ C).card = 1 by rw [hone,card_singleton]⟩, mem_filter.mpr ⟨mem_univ _,ord⟩⟩


  constructor
  swap
  · intro σ
    obtain ⟨⟨A,D⟩,hm,ho⟩ := mem_biUnion.mp (all (mem_univ σ))
    obtain ⟨ha,hd⟩ := mem_product.mp (mem_filter.mp hm).1
    exact ⟨A,ha,D,hd,(mem_filter.mp hm).2,(mem_filter.mp ho).2⟩

  have hpos : (0 : ℚ) < Fintype.card (Equiv.Perm (Fin s)) := by positivity
  apply le_of_mul_le_mul_right _ hpos
  rw [one_mul, sum_mul]
  have hl := (card_le_card all).trans card_biUnion_le
  rw [card_univ] at hl
  have hl' : (Fintype.card (Equiv.Perm (Fin s)) : ℚ) ≤ ∑ z ∈ P, ((Q z).card : ℚ) :=
    by exact_mod_cast hl
  refine hl'.trans (sum_le_sum fun z hz => ?_)
  obtain ⟨hm,hle⟩ := mem_filter.mp hz
  have ha := hR z.1 (mem_product.mp hm).1
  have hchoose : 0 < (z.1 ∪ z.2).card.choose z.1.card :=
    Nat.choose_pos (card_le_card subset_union_left)
  have ha' := card_pos.mpr ha
  rw [div_mul_eq_mul_div, one_mul]
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast weigh z.1 z.2 hle


/-- If every extension forces a copy, the two families of supports
cover all ways of colouring the new star. -/
private lemma cover_star {n : ℕ} (G : SimpleGraph (Fin n)) (C : SimpleGraph (Fin s)) :
  let Copies {n s : ℕ} (G : SimpleGraph (Fin n)) (C : SimpleGraph (Fin s)) : Prop :=
    ∃ f : Fin n → Fin s, Function.Injective f ∧ ∀ u v, G.Adj u v → C.Adj (f u) (f v)
  let Roots {n s : ℕ} (G : SimpleGraph (Fin n)) (C : SimpleGraph (Fin s)) :=
    (univ : Finset (Finset (Fin s))).filter fun A =>
      ∃ f : Fin n → Option (Fin s), Function.Injective f ∧
        (∀ u v x y, G.Adj u v → f u = some x → f v = some y → C.Adj x y) ∧
        (∀ x, x ∈ A ↔ ∃ u v, G.Adj u v ∧ f u = none ∧ f v = some x)
  (∀ D : SimpleGraph (Fin (s+1)), Copies G D ∨ Copies G Dᶜ) →
  ∀ T : Finset (Fin s), (∃ A ∈ Roots G C, A ⊆ T) ∨
    (∃ A ∈ Roots G Cᶜ, Disjoint A T) := by
  intro Copies Roots force T
  have spec (D : SimpleGraph (Fin s)) (A : Finset (Fin s)) : A ∈ Roots G D ↔
      ∃ f : Fin n → Option (Fin s), Function.Injective f ∧
        (∀ u v x y, G.Adj u v → f u = some x → f v = some y → D.Adj x y) ∧
        (∀ x, x ∈ A ↔ ∃ u v, G.Adj u v ∧ f u = none ∧ f v = some x) := by simp [Roots]
  let edge : Option (Fin s) → Option (Fin s) → Prop
    | none, none => False
    | none, some y => y ∈ T
    | some x, none => x ∈ T
    | some x, some y => C.Adj x y
  let D : SimpleGraph (Option (Fin s)) := {
    Adj := edge
    symm := ⟨by
      rintro (_|x) (_|y) h
      · exact h
      · exact h
      · exact h
      · exact (show C.Adj x y from h).symm⟩
    loopless := ⟨by
      rintro (_|x)
      · exact id
      · exact C.loopless.irrefl x⟩ }
  let A := fun f : Fin n → Option (Fin s) =>
    (univ : Finset (Fin s)).filter fun x => ∃ u v, G.Adj u v ∧ f u = none ∧ f v = some x
  have mem (f) (x) : x ∈ A f ↔ ∃ u v, G.Adj u v ∧ f u = none ∧ f v = some x := by
    simp [A]
  let e := finSuccEquiv s
  rcases force (D.comap e) with ⟨f,hf,he⟩ | ⟨f,hf,he⟩
  · let g := e ∘ f
    have adj (u v) (h : G.Adj u v) : edge (g u) (g v) := he u v h
    left
    refine ⟨A g,(spec _ _).mpr ⟨g,e.injective.comp hf,?_,mem g⟩,?_⟩
    · intro u v x y h hu hv
      have hh := adj u v h
      rw [hu,hv] at hh
      exact hh
    · intro x hx
      obtain ⟨u,v,h,hu,hv⟩ := (mem g x).mp hx
      have hh := adj u v h
      rw [hu,hv] at hh
      exact hh
  · let g := e ∘ f
    have adj (u v) (h : G.Adj u v) : ¬edge (g u) (g v) := (he u v h).2
    right
    refine ⟨A g,(spec _ _).mpr ⟨g,e.injective.comp hf,?_,mem g⟩,?_⟩
    · intro u v x y h hu hv
      have hh := adj u v h
      have hn : g u ≠ g v := (e.injective.comp hf).ne h.ne
      rw [hu,hv] at hh hn
      exact ⟨fun e => hn (congrArg some e),hh⟩
    · rw [Finset.disjoint_left]
      intro x hx
      obtain ⟨u,v,h,hu,hv⟩ := (mem g x).mp hx
      have hh := adj u v h
      rw [hu,hv] at hh
      exact hh


/-- As in the vertex deletion argument of @MonMothma1ABY in the sibling
branch, use succAbove to delete a vertex. All colours have to occur on its
neighbourhood, since a missing colour could be assigned to the vertex. -/
private lemma core {n k : ℕ} (G : SimpleGraph (Fin n)) (hk : 2 ≤ k)
    (hard : ∀ col : Fin n → Fin (k-1), ∃ u v, G.Adj u v ∧ col u = col v) :
    ∃ d : ℕ, ∃ f : Fin d → Fin n, Function.Injective f ∧
      (∀ col : Fin d → Fin (k-1), ∃ u v, G.Adj (f u) (f v) ∧ col u = col v) ∧
      (∀ x, ∃ c : Fin d → Fin (k-1),
        (∀ u v, G.Adj (f u) (f v) → u ≠ x → v ≠ x → c u ≠ c v) ∧
        ∀ i, ∃ y, G.Adj (f x) (f y) ∧ c y = i) := by
  let P := fun d : ℕ => ∃ f : Fin d → Fin n, Function.Injective f ∧
    ∀ col : Fin d → Fin (k-1), ∃ u v, G.Adj (f u) (f v) ∧ col u = col v
  have hex : ∃ d, P d := ⟨n,id,Function.injective_id,hard⟩
  have minimal (d : ℕ) (hd : P d) (hm : ∀ j < d, ¬P j) :
      ∃ f : Fin d → Fin n, Function.Injective f ∧
      (∀ col : Fin d → Fin (k-1), ∃ u v, G.Adj (f u) (f v) ∧ col u = col v) ∧
      (∀ x, ∃ c : Fin d → Fin (k-1),
        (∀ u v, G.Adj (f u) (f v) → u ≠ x → v ≠ x → c u ≠ c v) ∧
        ∀ i, ∃ y, G.Adj (f x) (f y) ∧ c y = i) := by
    obtain ⟨f,hf,hg⟩ := hd
    refine ⟨f,hf,hg,fun x => ?_⟩
    cases d with
    | zero => exact Fin.elim0 x
    | succ d =>
      have col : ∃ c : Fin d → Fin (k-1), ∀ u v,
          G.Adj (f (x.succAbove u)) (f (x.succAbove v)) → c u ≠ c v := by
        by_contra! h
        exact hm d (by omega) ⟨f ∘ x.succAbove,hf.comp Fin.succAbove_right_injective,h⟩
      obtain ⟨a,ha⟩ := col
      let c := Function.extend x.succAbove a (fun _ => (⟨0,by omega⟩ : Fin (k-1)))
      have cp (u v) (h : G.Adj (f u) (f v)) (hu : u ≠ x) (hv : v ≠ x) : c u ≠ c v := by
        obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hu
        obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hv
        unfold c
        rw [Function.Injective.extend_apply Fin.succAbove_right_injective,
          Function.Injective.extend_apply Fin.succAbove_right_injective]
        exact ha i j h
      refine ⟨c,cp,fun i => ?_⟩
      obtain ⟨u,v,h,e⟩ := hg (fun z => if z = x then i else c z)
      by_cases hu : u = x
      · subst u
        have hv : v ≠ x := fun e => h.ne (congrArg f e.symm)
        exact ⟨v,h,by simpa [hv] using e.symm⟩
      by_cases hv : v = x
      · subst v
        exact ⟨u,h.symm,by simpa [hu] using e⟩
      exact (cp u v h hu hv (by simpa [hu,hv] using e)).elim
  exact ⟨Nat.find hex,minimal _ (Nat.find_spec hex) (fun _ h => Nat.find_min hex h)⟩


/-- A consequence of the weighted inequality for two families of sets
of size at least d. The count is of distinct pairs, not embeddings. -/
theorem many_pairs (d : ℕ) (hd : 2 ≤ d)
    (P : Finset (Finset (Fin s) × Finset (Fin s)))
    (hs : ∀ z ∈ P, d ≤ z.1.card ∧ d ≤ z.2.card ∧ (z.1 ∩ z.2).card = 1)
    (hw : (1 : ℚ) ≤ ∑ z ∈ P,
      (1 : ℚ) / ((z.1.card : ℚ) *
        ((z.1 ∪ z.2).card.choose z.1.card : ℚ))) :
    d * (d+(d-1)).choose d ≤ P.card := by
  let N := d * (d+(d-1)).choose d
  have hN : 0 < N := Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
  have lower (A B : Finset (Fin s)) (ha : d ≤ A.card) (hb : d ≤ B.card)
      (hi : (A ∩ B).card = 1) :
      (N : ℚ) ≤ (A.card : ℚ) * ((A ∪ B).card.choose A.card : ℚ) := by
    have hx := Nat.choose_le_choose (d-1) (show d+(d-1) ≤ A.card + (d-1) by omega)
    rw [← Nat.choose_symm_add (a := d) (b := d-1),
      ← Nat.choose_symm_add (a := A.card) (b := d-1)] at hx
    have := card_union_add_card_inter A B
    have hle : A.card + (d-1) ≤ (A ∪ B).card := by omega
    have ht : N ≤ A.card * (A ∪ B).card.choose A.card :=
      Nat.mul_le_mul ha (hx.trans (Nat.choose_le_choose _ hle))
    exact_mod_cast ht
  have pos : (0 : ℚ) < N := by exact_mod_cast hN
  have cmp : (1 : ℚ) ≤ ∑ _z ∈ P, (1 : ℚ) / N := by
    refine hw.trans (sum_le_sum fun z hz => ?_)
    obtain ⟨ha,hb,hi⟩ := hs z hz
    exact one_div_le_one_div_of_le pos (lower _ _ ha hb hi)
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,le_div_iff₀ pos,one_mul] at cmp
  exact_mod_cast cmp


private lemma size_star {n k : ℕ} (G : SimpleGraph (Fin n))
    (hcol : ∀ x, ∃ c : Fin n → Fin (k-1),
        (∀ u v, G.Adj u v → u ≠ x → v ≠ x → c u ≠ c v) ∧
        ∀ i, ∃ y, G.Adj x y ∧ c y = i)
    (C : SimpleGraph (Fin s)) :
  let Copies {n s : ℕ} (G : SimpleGraph (Fin n)) (C : SimpleGraph (Fin s)) : Prop :=
    ∃ f : Fin n → Fin s, Function.Injective f ∧ ∀ u v, G.Adj u v → C.Adj (f u) (f v)
  let Roots {n s : ℕ} (G : SimpleGraph (Fin n)) (C : SimpleGraph (Fin s)) :=
    (univ : Finset (Finset (Fin s))).filter fun A =>
      ∃ f : Fin n → Option (Fin s), Function.Injective f ∧
        (∀ u v x y, G.Adj u v → f u = some x → f v = some y → C.Adj x y) ∧
        (∀ x, x ∈ A ↔ ∃ u v, G.Adj u v ∧ f u = none ∧ f v = some x)
  ¬ Copies G C → ∀ A ∈ Roots G C, k-1 ≤ A.card := by
  intro Copies Roots hc A ha
  simp only [Roots, mem_filter, mem_univ, true_and] at ha
  obtain ⟨f,hf,he,hm⟩ := ha
  have hn : ∃ x, f x = none := by
    by_contra h
    have h' (x) : ∃ y, f x = some y := by
      cases hx : f x with
      | none => exact (h ⟨x,hx⟩).elim
      | some z => exact ⟨z,rfl⟩
    choose g hg using h'
    exact hc ⟨g, fun x y e => hf (by rw [hg,hg,e]),
      fun u v h => he u v _ _ h (hg u) (hg v)⟩
  obtain ⟨x,hx⟩ := hn
  obtain ⟨c,_,h⟩ := hcol x
  choose y hy hcy using h
  have hv (i) : ∃ z, f (y i) = some z := by
    cases hz : f (y i) with
    | none => exact ((hy i).ne (hf (hx.trans hz.symm))).elim
    | some z => exact ⟨z,rfl⟩
  choose z hz using hv
  have hzi : Function.Injective z := by
    intro i j e
    have h : y i = y j := hf (by rw [hz,hz,e])
    exact (hcy i).symm.trans ((congrArg c h).trans (hcy j))
  have le : (univ : Finset (Fin (k-1))).card ≤ A.card :=
    card_le_card_of_injOn z (fun i _ => (hm _).mpr ⟨x,y i,hy i,hx,hz i⟩) hzi.injOn
  simpa using le


theorem main : H1 → H2 → OMA.R_Erdos87_erdos_87_parts_ii_R1.H2 := by
  intro bound step
  let Copies {n s : ℕ} (G : SimpleGraph (Fin n)) (C : SimpleGraph (Fin s)) : Prop :=
    ∃ f : Fin n → Fin s, Function.Injective f ∧ ∀ u v, G.Adj u v → C.Adj (f u) (f v)
  let Roots {n s : ℕ} (G : SimpleGraph (Fin n)) (C : SimpleGraph (Fin s)) :=
    (univ : Finset (Finset (Fin s))).filter fun A =>
      ∃ f : Fin n → Option (Fin s), Function.Injective f ∧
        (∀ u v x y, G.Adj u v → f u = some x → f v = some y → C.Adj x y) ∧
        (∀ x, x ∈ A ↔ ∃ u v, G.Adj u v ∧ f u = none ∧ f v = some x)
  obtain ⟨M,K,hM,hK⟩ := step
  refine ⟨M,max K 3,hM,fun k hk => ?_⟩
  obtain ⟨m,upper,localStep⟩ := hK k (by omega)
  refine ⟨m,upper,fun n G col hard r hr => ?_⟩
  obtain ⟨d,f,hf,hg,crit⟩ := core G (by omega : 2 ≤ k) hard
  let F := G.comap f
  have hc : ∃ c : Fin d → Fin k, ∀ u v, F.Adj u v → c u ≠ c v := by
    obtain ⟨c,hc⟩ := col
    exact ⟨c ∘ f,fun _ _ h => hc _ _ h⟩
  have hd : 2 ≤ k-1 := by omega
  have size {s : ℕ} (C : SimpleGraph (Fin s)) (ha : ¬ Copies F C) :=
    size_star F crit C ha
  have avoid : ∃ C : SimpleGraph (Fin r), ¬ Copies F C ∧ ¬ Copies F Cᶜ := by
    induction r with
    | zero =>
      have hn (D : SimpleGraph (Fin 0)) : ¬Copies F D := by
        rintro ⟨g,_,_⟩
        obtain ⟨x,_,_⟩ := hg (fun _ => ⟨0,by omega⟩)
        exact Fin.elim0 (g x)
      exact ⟨⊥,hn _,hn _⟩
    | succ s ih =>
      have prev := ih ((Nat.mul_le_mul_left M (Nat.le_succ s)).trans hr)
      by_contra! forced
      have full (D : SimpleGraph (Fin (s+1))) : Copies F D ∨ Copies F Dᶜ :=
        or_iff_not_imp_left.mpr (forced D)
      have obstruction (C : SimpleGraph (Fin s)) (hc : ¬Copies F C) (hd : ¬Copies F Cᶜ) :=
        bound s (Roots F C) (Roots F Cᶜ) (fun A ha =>
          card_pos.mp ((show 0 < k-1 by omega).trans_le (size C hc A ha)))
          (fun B hb => card_pos.mp ((show 0 < k-1 by omega).trans_le (size Cᶜ hd B hb))) (cover_star F C full)
      obtain ⟨C,h1,h2,σ,hs⟩ := localStep d F hc hg crit s hr prev
        (by
          intro C h1 h2 P
          have hw := (obstruction C h1 h2).1
          refine ⟨?_,hw⟩
          rw [show k-2 = (k-1)-1 by omega]
          apply many_pairs _ hd P _ hw
          intro z hz
          obtain ⟨hm,hi⟩ := mem_filter.mp hz
          obtain ⟨ha,hb⟩ := mem_product.mp hm
          exact ⟨size C h1 _ ha,size Cᶜ h2 _ hb,hi⟩)
      obtain ⟨A,ha,D,hd,hint,ord⟩ := (obstruction C h1 h2).2 σ
      obtain ⟨a,ha',b,hb,hlt⟩ := hs A ha D hd hint
      exact hlt.not_ge (ord a ha' b hb)
  obtain ⟨C,h1,h2⟩ := avoid
  refine ⟨C,?_,?_⟩
  · intro g hginj
    by_contra! h
    exact h1 ⟨g ∘ f,hginj.comp hf,fun _ _ e => h _ _ e⟩
  · intro g hginj
    by_contra! h
    exact h2 ⟨g ∘ f,hginj.comp hf,fun _ _ e => ⟨(hginj.comp hf).ne e.ne,h _ _ e⟩⟩


private lemma put_first (T : Finset (Fin s)) :
    ∃ σ : Equiv.Perm (Fin s), ∀ a ∉ T, ∀ b ∈ T, σ b < σ a := by
  have hl : T.card ≤ s := by simpa using T.card_le_univ
  let I := univ.map (Fin.castLEEmb hl)
  have he : T.card = I.card := by simp [I]
  let e := equivOfCardEq he
  have hi (x : Fin s) : x ∈ I ↔ x.val < T.card := by
    constructor
    · intro hx
      obtain ⟨y,_,rfl⟩ := mem_map.mp hx
      exact y.isLt
    · exact fun h => mem_map.mpr ⟨⟨x.val,h⟩,mem_univ _,rfl⟩
  refine ⟨e.extendSubtype,fun a ha b hb => ?_⟩
  have hu : e.extendSubtype b ∈ I := by
    rw [Equiv.extendSubtype_apply_of_mem e b hb]
    exact (e ⟨b,hb⟩).property
  exact Fin.lt_def.mpr (((hi _).mp hu).trans_le (le_of_not_gt fun h =>
    Equiv.extendSubtype_not_mem e a ha ((hi _).mpr h)))

private lemma obstruction_free {n : ℕ} (G : SimpleGraph (Fin n))
    (D : SimpleGraph (Option (Fin s))) :
  let Roots {n s : ℕ} (G : SimpleGraph (Fin n)) (C : SimpleGraph (Fin s)) :=
    (univ : Finset (Finset (Fin s))).filter fun A =>
      ∃ f : Fin n → Option (Fin s), Function.Injective f ∧
        (∀ u v x y, G.Adj u v → f u = some x → f v = some y → C.Adj x y) ∧
        (∀ x, x ∈ A ↔ ∃ u v, G.Adj u v ∧ f u = none ∧ f v = some x)
  (¬ ∃ f : Fin n → Option (Fin s), Function.Injective f ∧
    ∀ u v, G.Adj u v → D.Adj (f u) (f v)) →
  ∀ A ∈ Roots G (D.comap some), ∃ a ∈ A, ¬ D.Adj none (some a) := by
  intro Roots h A ha
  simp only [Roots,mem_filter,mem_univ,true_and] at ha
  obtain ⟨f,hf,he,hm⟩ := ha
  by_contra! bad
  refine h ⟨f,hf,fun u v huv => ?_⟩
  cases hu : f u <;> cases hv : f v
  · exact (huv.ne (hf (hu.trans hv.symm))).elim
  · exact bad _ ((hm _).mpr ⟨u,v,huv,hu,hv⟩)
  · exact (bad _ ((hm _).mpr ⟨v,u,huv.symm,hv,hu⟩)).symm
  · exact he _ _ _ _ huv hu hv


/-- The remaining assertion is also necessary. Delete one vertex from an
avoiding colouring and order its neighbours before its non-neighbours. -/
theorem converse (h : OMA.R_Erdos87_erdos_87_parts_ii_R1.H2) : H2 := by
  obtain ⟨M,K,hM,hK⟩ := h
  unfold H2
  intro Copies Roots
  refine ⟨M,K,hM,fun k hk => ?_⟩
  obtain ⟨m,hu,ht⟩ := hK k hk
  refine ⟨m,hu,fun n G hc hh _ s hr _ _ => ?_⟩
  obtain ⟨C,red,blue⟩ := ht n G hc hh (s+1) hr
  let e := (finSuccEquiv s).symm
  let D := C.comap e
  let H := D.comap (some : Fin s → Option (Fin s))
  have hcpl : Hᶜ = Dᶜ.comap (some : Fin s → Option (Fin s)) := by
    ext u v
    simp [H,SimpleGraph.compl_adj]
  have noR : ¬ ∃ f : Fin n → Option (Fin s), Function.Injective f ∧
      ∀ u v, G.Adj u v → D.Adj (f u) (f v) := by
    rintro ⟨f,hf,he⟩
    obtain ⟨u,v,hg,hn⟩ := red (e ∘ f) (e.injective.comp hf)
    exact hn (he u v hg)
  have noB : ¬ ∃ f : Fin n → Option (Fin s), Function.Injective f ∧
      ∀ u v, G.Adj u v → Dᶜ.Adj (f u) (f v) := by
    rintro ⟨f,hf,he⟩
    obtain ⟨u,v,hg,hn⟩ := blue (e ∘ f) (e.injective.comp hf)
    exact (he u v hg).2 hn
  refine ⟨H,?_,?_,?_⟩
  · rintro ⟨f,hf,he⟩
    exact noR ⟨some ∘ f,Option.some_injective _ |>.comp hf,he⟩
  · rw [hcpl]
    rintro ⟨f,hf,he⟩
    exact noB ⟨some ∘ f,Option.some_injective _ |>.comp hf,he⟩
  · let T := univ.filter fun x => D.Adj none (some x)
    obtain ⟨σ,ho⟩ := put_first T
    refine ⟨σ, fun A ha B hb _ => ?_⟩
    rw [hcpl] at hb
    obtain ⟨a,ha',hna⟩ := obstruction_free G D noR A ha
    obtain ⟨b,hb',hnb⟩ := obstruction_free G Dᶜ noB B hb
    exact ⟨a,ha',b,hb',ho a (fun hx => hna (mem_filter.mp hx).2) b
      (mem_filter.mpr ⟨mem_univ _, of_not_not fun hn => hnb ⟨by simp,hn⟩⟩)⟩

end OMA.R_Erdos87_erdos_87_parts_ii_R1_H2_R2
