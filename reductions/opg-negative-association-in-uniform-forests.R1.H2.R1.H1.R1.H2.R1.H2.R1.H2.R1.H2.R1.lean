import OMAReductions.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Set.Card
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

-- Reduction opg-negative-association-in-uniform-forests.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step opg-negative-association-in-uniform-forests.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @Magicalliuning

namespace OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Liuning Peng, developed with OpenAI Codex (GPT-6). Uses earlier
-- contraction work and the author's earlier graph draft with Antigravity.
-- Source: https://github.com/Hokma-edtech/correlation-negative-conjecture/blob/fe2fa5f17aab40e574c6bcdd9bc34e37cec9451d/Submission.tex
-- Source: https://github.com/Magicalliuning/math-research-supplements/tree/4c857c768a1a46c3ab1ac57e2655c9b7c7ddb818/increments/ufforest/matching
-- The first residual uses three evaluations along the incident
-- direction from I. O. Bado, Section 3. The cubic cancels by a forced
-- triangle exchange, including at signed weights. The second concerns only
-- matchings of direct cross edges. Both use the same component count
-- as the quotient, with no new vertices. All weights off the two
-- edges being decreased stay fixed. Neither step is asserted here.

open SimpleGraph

def H1 : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W], 6 ≤ Fintype.card W →
  let wZ (w : Sym2 W → ℝ) (Q : Set (Sym2 W)) : ℝ :=
    ∑ F : Finset (Sym2 W),
      @ite ℝ ((∀ g ∈ F, ¬ g.IsDiag ∧ g ∉ Q) ∧ (fromEdgeSet (Q ∪ (F : Set (Sym2 W)))).IsAcyclic)
        (Classical.propDecidable _) (∏ g ∈ F, w g) 0
  ∀ (w : Sym2 W → ℝ), (∀ g, 0 ≤ w g) →
    ∀ (a b c d : W), a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    w s(a,b) = 0 → w s(c,d) = 0 → 0 < w s(a,c) → 0 < w s(a,d) →
    ∃ z r : ℝ, 0 < z ∧ 0 < r ∧
      let D := fun t : ℝ =>
        let v := Function.update (Function.update w s(a,c) ((w s(a,c)+z)*t-z))
          s(a,d) ((w s(a,d)+r)*t-r)
        wZ v {s(a,b)} * wZ v {s(c,d)} - wZ v ∅ * wZ v {s(a,b),s(c,d)}
      let u := D 2 - 2 * D 1 + D 0
      D 0 ≤ 0 ∧ 0 ≤ u

def H2 : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W], 6 ≤ Fintype.card W →
  let wZ (w : Sym2 W → ℝ) (Q : Set (Sym2 W)) : ℝ :=
    ∑ F : Finset (Sym2 W),
      @ite ℝ ((∀ g ∈ F, ¬ g.IsDiag ∧ g ∉ Q) ∧ (fromEdgeSet (Q ∪ (F : Set (Sym2 W)))).IsAcyclic)
        (Classical.propDecidable _) (∏ g ∈ F, w g) 0
  ∀ (w : Sym2 W → ℝ), (∀ g, 0 ≤ w g) →
    ∀ (a b c d : W), a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    w s(a,b) = 0 → w s(c,d) = 0 →
    w s(a,c) * w s(a,d) = 0 → w s(b,c) * w s(b,d) = 0 →
    w s(a,c) * w s(b,c) = 0 → w s(a,d) * w s(b,d) = 0 →
    wZ w ∅ * wZ w {s(a,b),s(c,d)} ≤ wZ w {s(a,b)} * wZ w {s(c,d)}

variable {V : Type}
theorem insert_valid (T : Set (Sym2 V)) (a b : V)
    (hne : a ≠ b) (hna : s(a,b) ∉ T) :
    (fromEdgeSet (insert s(a,b) T)).IsAcyclic ↔
      (fromEdgeSet T).IsAcyclic ∧ ¬ (fromEdgeSet T).Reachable a b := by
  rw [show insert s(a,b) T = T ∪ {s(a,b)} by ext i; simp [or_comm], fromEdgeSet_union]
  change (fromEdgeSet T ⊔ edge a b).IsAcyclic ↔ _
  rw [isAcyclic_sup_fromEdgeSet_iff]
  simp [hne,fromEdgeSet_adj,hna]

theorem via_new_edge (H : SimpleGraph V) (a b c d : V) (hab : a ≠ b) :
    (H ⊔ edge a b).Reachable c d ↔ H.Reachable c d ∨
      H.Reachable c a ∧ H.Reachable b d ∨ H.Reachable c b ∧ H.Reachable a d := by
  constructor
  · intro hr
    rw [reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => exact Or.inl .rfl
    | @tail i j _ hij ih =>
        rw [sup_adj] at hij
        rcases hij with h | h
        · rcases ih with v | ⟨v,w⟩ | ⟨v,w⟩
          · exact Or.inl (v.trans h.reachable)
          · exact Or.inr (Or.inl ⟨v,w.trans h.reachable⟩)
          · exact Or.inr (Or.inr ⟨v,w.trans h.reachable⟩)
        · rcases ((edge_adj _ _ _ _).mp h).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · rcases ih with v | ⟨v,_⟩ | ⟨v,_⟩
            · exact Or.inr (Or.inl ⟨v,.rfl⟩)
            · exact Or.inr (Or.inl ⟨v,.rfl⟩)
            · exact Or.inl v
          · rcases ih with v | ⟨v,_⟩ | ⟨v,_⟩
            · exact Or.inr (Or.inr ⟨v,.rfl⟩)
            · exact Or.inl v
            · exact Or.inr (Or.inr ⟨v,.rfl⟩)
  · have he : (H ⊔ edge a b).Reachable a b :=
      Adj.reachable ((sup_adj _ _ _ _).mpr (Or.inr (by simp [edge_adj,hab])))
    rintro (v | ⟨v,w⟩ | ⟨v,w⟩)
    · exact v.mono le_sup_left
    · exact (v.mono le_sup_left).trans (he.trans (w.mono le_sup_left))
    · exact (v.mono le_sup_left).trans (he.symm.trans (w.mono le_sup_left))

lemma reachAdd (T : Set (Sym2 V)) (u v x y : V) (hne : u ≠ v) :
    (fromEdgeSet (insert s(u,v) T)).Reachable x y ↔
      (fromEdgeSet T).Reachable x y ∨
      (fromEdgeSet T).Reachable x u ∧ (fromEdgeSet T).Reachable v y ∨
      (fromEdgeSet T).Reachable x v ∧ (fromEdgeSet T).Reachable u y := by
  rw [show insert s(u,v) T = T ∪ {s(u,v)} by ext; simp [or_comm],fromEdgeSet_union]
  exact via_new_edge _ u v x y hne

lemma isAcyclic_insert_edge_iff {S : Set (Sym2 V)} {u v : V}
    (huv : u ≠ v) (hnot : s(u, v) ∉ S) :
    (fromEdgeSet (insert s(u, v) S)).IsAcyclic ↔
      (fromEdgeSet S).IsAcyclic ∧ ¬ (fromEdgeSet S).Reachable u v :=
  insert_valid S u v huv hnot

lemma dropZero {x y z : ℝ} (h : z = 0) (e : x = y) : x = y + z := by rw [h, add_zero,e]

variable {W : Type} {P : Set (Sym2 V)} {π : V → W}

lemma ne_of_good {x y : V} (h : ¬(Sym2.map π s(x,y)).IsDiag) :
    π x ≠ π y := fun eq => h (by simp [eq])

lemma outsidePin (hπ : (∀ x y, π x = π y ↔ (fromEdgeSet P).Reachable x y)) {x y : V} (h : π x ≠ π y) : s(x,y) ∉ P := by
  intro k
  have ne : x ≠ y := fun e => h (congrArg _ e)
  exact h ((hπ _ _).mpr (Adj.reachable ((fromEdgeSet_adj P).mpr ⟨k,ne⟩)))

lemma push_insert (π : V → W) (g : Sym2 V) (A : Set (Sym2 V)) :
    Sym2.map π '' insert g A = insert (Sym2.map π g) (Sym2.map π '' A) := by
  ext z
  simp only [Set.mem_image,Set.mem_insert_iff]
  constructor
  · rintro ⟨v,rfl|m,t⟩
    · exact Or.inl t.symm
    · exact Or.inr ⟨v,m,t⟩
  · rintro (rfl|⟨v,m,t⟩)
    · exact ⟨g,Or.inl rfl,rfl⟩
    exact ⟨v,Or.inr m,t⟩

variable [Fintype V]

theorem reach_quotient (hπ : (∀ x y, π x = π y ↔ (fromEdgeSet P).Reachable x y)) (A : Set (Sym2 V)) (clean : ∀ g ∈ A, ¬(Sym2.map π g).IsDiag)
    (u v : V) : (fromEdgeSet (P ∪ A)).Reachable u v ↔
      (fromEdgeSet (Sym2.map π '' A)).Reachable (π u) (π v) := by
  have fin := Set.toFinite A
  induction A,fin using Set.Finite.induction_on generalizing u v with
  | empty =>
    rw [Set.image_empty,Set.union_empty]
    constructor
    · intro h
      rw [show π u = π v from (hπ _ _).mpr h]
    · intro h
      apply (hπ _ _).mp
      have eq {i j : W} (q : (fromEdgeSet (∅ : Set (Sym2 W))).Reachable i j) : i = j := by
        rw [reachable_iff_reflTransGen] at q
        induction q with
        | refl => rfl
        | tail _ t _ => exact ((fromEdgeSet_adj _).mp t).1.elim
      exact eq h
  | @insert g A _ _ ih =>
    induction g using Sym2.ind with | _ x y =>
    have ne := ne_of_good (clean _ (Set.mem_insert _ _))
    have neq : x ≠ y := fun e => ne (congrArg _ e)
    have small : ∀ g ∈ A, ¬(Sym2.map π g).IsDiag :=
      fun k m => clean k (Set.mem_insert_of_mem _ m)
    rw [push_insert,show P ∪ insert s(x,y) A = insert s(x,y) (P ∪ A) by ext; simp]
    change _ ↔ (fromEdgeSet (insert s(π x,π y) (Sym2.map π '' A))).Reachable _ _
    rw [reachAdd _ _ _ _ _ neq,reachAdd _ _ _ _ _ ne]
    have step (i j : V) : (fromEdgeSet (P ∪ A)).Reachable i j ↔
        (fromEdgeSet (Sym2.map π '' A)).Reachable (π i) (π j) := by
      exact ih small i j
    rw [step,step,step,step,step]

theorem proj_isAcyclic_iff (hπ : (∀ x y, π x = π y ↔ (fromEdgeSet P).Reachable x y)) (hP : (fromEdgeSet P).IsAcyclic) (A : Set (Sym2 V))
    (clean : ∀ g ∈ A, ¬(Sym2.map π g).IsDiag)
    (inj : Set.InjOn (Sym2.map π) A) :
    (fromEdgeSet (P ∪ A)).IsAcyclic ↔ (fromEdgeSet (Sym2.map π '' A)).IsAcyclic := by
  have fin := Set.toFinite A
  induction A,fin using Set.Finite.induction_on with
  | empty => simp [hP]
  | @insert g A hnot _ ih =>
    induction g using Sym2.ind with | _ x y =>
    have ne := ne_of_good (clean _ (Set.mem_insert _ _))
    have neq : x ≠ y := fun e => ne (congrArg _ e)
    have small : ∀ g ∈ A, ¬(Sym2.map π g).IsDiag :=
      fun k m => clean k (Set.mem_insert_of_mem _ m)
    have miss : s(π x,π y) ∉ Sym2.map π '' A := by
      rintro ⟨k,hk,eq⟩
      exact hnot ((inj (Set.mem_insert_of_mem _ hk) (Set.mem_insert _ _) eq) ▸ hk)
    rw [push_insert,show P ∪ insert s(x,y) A = insert s(x,y) (P ∪ A) by ext; simp]
    change _ ↔ (fromEdgeSet (insert s(π x,π y) (Sym2.map π '' A))).IsAcyclic
    rw [insert_valid _ _ _ neq (fun h => h.elim (outsidePin hπ ne) hnot),
      insert_valid _ _ _ ne miss, reach_quotient hπ A small]
    exact and_congr (ih small (inj.mono (Set.subset_insert _ _))) Iff.rfl

/-- An edge lost to a loop, or parallel to a forced edge, is already blocked. -/
lemma obstructed (hπ : (∀ x y, π x = π y ↔ (fromEdgeSet P).Reachable x y)) (A : Set (Sym2 V)) (clean : ∀ g ∈ A, ¬(Sym2.map π g).IsDiag)
    (x y : V) (ne : x ≠ y) (fresh : s(x,y) ∉ P ∪ A)
    (bad : (Sym2.map π s(x,y)).IsDiag ∨ Sym2.map π s(x,y) ∈ Sym2.map π '' A) :
    ¬ (fromEdgeSet (P ∪ insert s(x,y) A)).IsAcyclic := by
  rw [show P ∪ insert s(x,y) A = insert s(x,y) (P ∪ A) by ext; simp,insert_valid _ _ _ ne fresh]
  intro h
  apply h.2
  by_cases q : π x = π y
  · exact ((hπ _ _).mp q).mono (fromEdgeSet_mono Set.subset_union_left)
  have m := bad.resolve_left (fun t => q (by simpa [Sym2.mk_isDiag_iff] using t))
  exact (reach_quotient hπ A clean x y).mpr (Adj.reachable ((fromEdgeSet_adj _).mpr ⟨m,q⟩))

set_option maxHeartbeats 900000 in
lemma updates (W : Type) [Fintype W] [DecidableEq W] :
  let wZ (w : Sym2 W → ℝ) (Q : Set (Sym2 W)) : ℝ :=
    ∑ F : Finset (Sym2 W),
      @ite ℝ ((∀ g ∈ F, ¬ g.IsDiag ∧ g ∉ Q) ∧ (fromEdgeSet (Q ∪ (F : Set (Sym2 W)))).IsAcyclic)
        (Classical.propDecidable _) (∏ g ∈ F, w g) 0
  (∀ (w : Sym2 W → ℝ) (Q : Set (Sym2 W)) (g : Sym2 W), ¬ g.IsDiag → g ∉ Q → ∀ r : ℝ,
    wZ (Function.update w g r) Q = wZ (Function.update w g 0) Q +
      r * wZ (Function.update w g 0) (insert g Q)) ∧
  (∀ (w : Sym2 W → ℝ) (Q : Set (Sym2 W)) (g : Sym2 W), g ∈ Q → ∀ r : ℝ,
    wZ (Function.update w g r) Q = wZ w Q) := by
  intro wZ
  have wZ_update_single
      (w : Sym2 W → ℝ) (Q : Set (Sym2 W)) (g₀ : Sym2 W)
      (hg₀_nl : ¬ g₀.IsDiag) (hg₀_notQ : g₀ ∉ Q) (r : ℝ) :
      wZ (Function.update w g₀ r) Q =
        wZ (Function.update w g₀ 0) Q + r * wZ (Function.update w g₀ 0) (insert g₀ Q) := by
    classical
    let w0 := Function.update w g₀ 0
    let wr := Function.update w g₀ r
    have hwr_eq : ∀ g, g ≠ g₀ → wr g = w0 g := fun g hg => by simp [wr, w0, hg]
    unfold wZ
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun F : Finset (Sym2 W) => g₀ ∉ F)]
    congr 1
    · -- Forests with `g₀ ∉ F` match `wZ w0 Q` (terms with `g₀ ∈ F` vanish since `w0 g₀ = 0`).
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun F : Finset (Sym2 W) => g₀ ∉ F)]
      refine dropZero ?_ ?_
      · refine Finset.sum_eq_zero fun T hT => ?_
        have hm : g₀ ∈ T := by simpa using (Finset.mem_filter.mp hT).2
        split_ifs
        · exact Finset.prod_eq_zero hm (Function.update_self _ _ _)
        · rfl
      refine Finset.sum_congr rfl fun F hF => ?_
      have hnot : g₀ ∉ F := (Finset.mem_filter.mp hF).2
      split_ifs
      · exact Finset.prod_congr rfl fun g hg => hwr_eq g (fun heq => hnot (heq ▸ hg))
      · rfl
    · -- Forests with `g₀ ∈ F` biject via `F ↦ F.erase g₀` to `r * wZ w0 (insert g₀ Q)`.
      rw [Finset.mul_sum]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Sym2 W) => g₀ ∉ S)]
      refine dropZero ?_ ?_
      · refine Finset.sum_eq_zero fun T hT => ?_
        have hm : g₀ ∈ T := by simpa using (Finset.mem_filter.mp hT).2
        split_ifs with h
        · exact ((h.1 _ hm).2 (Set.mem_insert _ _)).elim
        · exact mul_zero _
      refine Finset.sum_bij (fun F _ => F.erase g₀)
        (fun F _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase g₀ F⟩)
        (fun F₁ h1 F₂ h2 heq => by
          have hm1 : g₀ ∈ F₁ := by simpa using (Finset.mem_filter.mp h1).2
          have hm2 : g₀ ∈ F₂ := by simpa using (Finset.mem_filter.mp h2).2
          rw [← Finset.insert_erase hm1, ← Finset.insert_erase hm2, heq])
        (fun S hS => by
          have hnot : g₀ ∉ S := (Finset.mem_filter.mp hS).2
          exact ⟨insert g₀ S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
            Finset.erase_insert hnot⟩)
        (fun F hF => ?_)
      have hmem : g₀ ∈ F := by simpa using (Finset.mem_filter.mp hF).2
      have hnot : g₀ ∉ F.erase g₀ := Finset.notMem_erase g₀ F
      have hF_eq : insert g₀ (F.erase g₀) = F := Finset.insert_erase hmem
      have hcond1 : (∀ g ∈ F, ¬ g.IsDiag ∧ g ∉ Q) ↔ (∀ g ∈ F.erase g₀, ¬ g.IsDiag ∧ g ∉ insert g₀ Q) := by
        constructor
        · intro h g hg
          obtain ⟨hne, hmg⟩ := Finset.mem_erase.mp hg
          exact ⟨(h g hmg).1, fun hm => by rcases hm with rfl | hQ; exact hne rfl; exact (h g hmg).2 hQ⟩
        · intro h g hg
          by_cases he : g = g₀
          · subst he; exact ⟨hg₀_nl, hg₀_notQ⟩
          · have h' := h g (Finset.mem_erase.mpr ⟨he, hg⟩)
            exact ⟨h'.1, fun hQ => h'.2 (Set.mem_insert_of_mem g₀ hQ)⟩
      have hset_eq : Q ∪ (F : Set (Sym2 W)) = insert g₀ Q ∪ ((F.erase g₀ : Finset (Sym2 W)) : Set (Sym2 W)) := by
        ext x; simp only [Set.mem_union, Set.mem_insert_iff,Finset.mem_coe,Finset.mem_erase]; by_cases he : x = g₀ <;> simp [he,hmem]
      rw [hcond1, hset_eq]
      split_ifs
      · conv_lhs => rw [← hF_eq, Finset.prod_insert hnot, Function.update_self]
        congr 1
        exact Finset.prod_congr rfl fun g hg => hwr_eq g (Finset.mem_erase.mp hg).1
      · rw [mul_zero]

  have wZ_update_mem_eq
      (w : Sym2 W → ℝ) (Q : Set (Sym2 W)) (g₀ : Sym2 W) (hg₀ : g₀ ∈ Q) (r : ℝ) :
      wZ (Function.update w g₀ r) Q = wZ w Q := by
    unfold wZ
    refine Finset.sum_congr rfl fun F _ => ?_
    by_cases hmem : g₀ ∈ F
    · have hbad : ¬ (∀ g ∈ F, ¬ g.IsDiag ∧ g ∉ Q) := fun h => (h g₀ hmem).2 hg₀
      rw [if_neg (fun hc => hbad hc.1), if_neg (fun hc => hbad hc.1)]
    · split_ifs
      · exact Finset.prod_congr rfl fun g hg => Function.update_of_ne (show g ≠ g₀ from fun he => hmem (he ▸ hg)) r w
      · rfl
  exact ⟨wZ_update_single,wZ_update_mem_eq⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 3200 in
lemma weightedSign (h₁ : H1) (h₂ : H2) (W : Type) [Fintype W] [DecidableEq W]
    (card : 6 ≤ Fintype.card W) :
  let wZ (w : Sym2 W → ℝ) (Q : Set (Sym2 W)) : ℝ :=
    ∑ F : Finset (Sym2 W),
      @ite ℝ ((∀ g ∈ F, ¬ g.IsDiag ∧ g ∉ Q) ∧ (fromEdgeSet (Q ∪ (F : Set (Sym2 W)))).IsAcyclic)
        (Classical.propDecidable _) (∏ g ∈ F, w g) 0
  ∀ (w : Sym2 W → ℝ), (∀ g, 0 ≤ w g) →
    ∀ (a b c d : W), a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    w s(a,b) = 0 → w s(c,d) = 0 →
    wZ w ∅ * wZ w {s(a,b),s(c,d)} ≤ wZ w {s(a,b)} * wZ w {s(c,d)} := by
  intro wZ
  have wZ_update_single (w : Sym2 W → ℝ) (Q : Set (Sym2 W)) (g : Sym2 W)
      (ng : ¬g.IsDiag) (q : g ∉ Q) (r : ℝ) :
      wZ (Function.update w g r) Q = wZ (Function.update w g 0) Q +
        r * wZ (Function.update w g 0) (insert g Q) :=
    (updates W).1 w Q g ng q r
  have wZ_update_mem_eq (w : Sym2 W → ℝ) (Q : Set (Sym2 W)) (g : Sym2 W)
      (q : g ∈ Q) (r : ℝ) : wZ (Function.update w g r) Q = wZ w Q :=
    (updates W).2 w Q g q r
  let gap (w : Sym2 W → ℝ) (e f : Sym2 W) :=
    wZ w {e} * wZ w {f} - wZ w ∅ * wZ w {e,f}
  let second (D : ℝ → ℝ) := D 2 - 2 * D 1 + D 0

  let RayCheck (D : ℝ → ℝ) : Prop :=
    D 0 ≤ 0 ∧ 0 ≤ second D ∧
    D 3 = D 0 + 3 * (D 1 - D 0) + 3 * second D ∧
    D 4 = D 0 + 4 * (D 1 - D 0) + 6 * second D

  have interpolate (D : ℝ → ℝ) (a b c d e : ℝ)
      (eq : ∀ t, D t = a + b*t + c*t^2 + d*t^3 + e*t^4)
      (test : RayCheck D) (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
      D t ≤ t * D 1 := by
    obtain ⟨h0,h2,h3,h4⟩ := test
    unfold second at h2 h3 h4
    simp only [eq] at h0 h2 h3 h4
    have ze : e = 0 := by linarith only [h3,h4]
    have zd : d = 0 := by linarith only [h3,h4]
    have pos : 0 ≤ c := by linarith only [h2,ze,zd]
    have sign : a ≤ 0 := by linarith only [h0]
    rw [eq,eq,ze,zd]
    linarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr
      (sign.trans (mul_nonneg lo pos)))]

  let turn (w : Sym2 W → ℝ) (g h : Sym2 W) (z r t : ℝ) :=
    Function.update (Function.update w g ((w g + z)*t-z)) h ((w h + r)*t-r)

  have affine (w : Sym2 W → ℝ) (g : Sym2 W) (ng : ¬g.IsDiag)
      (Q : Set (Sym2 W)) (x : ℝ) :
      wZ (Function.update w g x) Q =
      wZ (Function.update w g 0) Q +
      x * (wZ (Function.update w g 1) Q - wZ (Function.update w g 0) Q) := by
    by_cases q : g ∈ Q
    · simp only [wZ_update_mem_eq w Q g q]
      ring
    rw [wZ_update_single w Q g ng q x, wZ_update_single w Q g ng q 1]
    ring

  have lineAt (w : Sym2 W → ℝ) (g h : Sym2 W) (ng : ¬g.IsDiag)
      (ne : g ≠ h) (Q : Set (Sym2 W)) (z y : ℝ) :
      ∃ a b : ℝ, ∀ t : ℝ,
      wZ (Function.update (Function.update w g ((w g+z)*t-z)) h y) Q = a + b*t := by
    let v := Function.update w h y
    let p := wZ (Function.update v g 0) Q
    let q := wZ (Function.update v g 1) Q - p
    refine ⟨p-z*q,(w g+z)*q,?_⟩
    intro t
    have sw (k : ℝ) : Function.update (Function.update w g k) h y = Function.update v g k := by
      ext j
      by_cases a : j = g
      · simp [a,ne]
      by_cases b : j = h
      · simp [b,ne.symm,v]
      simp [a,b,v]
    rw [sw,affine v g ng Q]
    change p + ((w g+z)*t-z)*q = _
    ring

  have quadraticAt (w : Sym2 W → ℝ) (g h : Sym2 W) (ng : ¬g.IsDiag)
      (nh : ¬h.IsDiag) (ne : g ≠ h) (Q : Set (Sym2 W)) (z r : ℝ) :
      ∃ a b c : ℝ, ∀ t : ℝ, wZ (turn w g h z r t) Q = a+b*t+c*t^2 := by
    obtain ⟨a,b,p⟩ := lineAt w g h ng ne Q z 0
    obtain ⟨c,d,q⟩ := lineAt w g h ng ne Q z 1
    refine ⟨a-r*(c-a),b+(w h+r)*(c-a)-r*(d-b),(w h+r)*(d-b),?_⟩
    intro t
    unfold turn
    rw [affine _ h nh Q,p,q]
    ring

  have rayBound (w : Sym2 W → ℝ) (e f g h : Sym2 W) (ng : ¬g.IsDiag)
      (nh : ¬h.IsDiag) (ne : g ≠ h) (z r : ℝ)
      (test : RayCheck (fun t => gap (turn w g h z r t) e f))
      (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
      gap (turn w g h z r t) e f ≤ t * gap w e f := by
    obtain ⟨a,b,c,p⟩ := quadraticAt w g h ng nh ne {e} z r
    obtain ⟨d,i,j,q⟩ := quadraticAt w g h ng nh ne {f} z r
    obtain ⟨k,m,n,u⟩ := quadraticAt w g h ng nh ne ∅ z r
    obtain ⟨o,s,v,y⟩ := quadraticAt w g h ng nh ne {e,f} z r
    have top : turn w g h z r 1 = w := by
      unfold turn
      simp only [mul_one,add_sub_cancel_right,Function.update_eq_self]
    have bound := interpolate (fun l => gap (turn w g h z r l) e f)
      (a*d-k*o) (a*i+b*d-k*s-m*o) (a*j+b*i+c*d-k*v-m*s-n*o)
      (b*j+c*i-m*v-n*s) (c*j-n*v)
      (by intro l; unfold gap; rw [p,q,u,y]; ring) test t lo hi
    rw [top] at bound
    exact bound

  have deleteOne (w : Sym2 W → ℝ) (e f g h : Sym2 W) (ng : ¬g.IsDiag)
      (nh : ¬h.IsDiag) (ne : g ≠ h) (z r : ℝ) (hz : 0 < z) (hr : 0 < r)
      (hg : 0 < w g) (hh : 0 < w h)
      (test : RayCheck (fun t => gap (turn w g h z r t) e f))
      (bad : gap w e f < 0) :
      ∃ x y : ℝ, 0 ≤ x ∧ x < w g ∧ 0 ≤ y ∧ y < w h ∧ (x = 0 ∨ y = 0) ∧
        gap (Function.update (Function.update w g x) h y) e f < 0 := by
    let a := w g + z
    let b := w h + r
    have ha : 0 < a := add_pos hg hz
    have hb : 0 < b := add_pos hh hr
    let t := max (z/a) (r/b)
    have pos : 0 < t := (div_pos hz ha).trans_le (le_max_left _ _)
    have ht : t < 1 := max_lt ((div_lt_iff₀ ha).mpr (by unfold a; linarith))
      ((div_lt_iff₀ hb).mpr (by unfold b; linarith))
    have x := (div_le_iff₀ ha).mp (show z/a ≤ t from le_max_left _ _)
    have y := (div_le_iff₀ hb).mp (show r/b ≤ t from le_max_right _ _)
    refine ⟨a*t-z,b*t-r,by linarith only [x],?_,by linarith only [y],?_,?_,?_⟩
    · have u := mul_lt_mul_of_pos_left ht ha
      unfold a at *
      linarith only [u]
    · have u := mul_lt_mul_of_pos_left ht hb
      unfold b at *
      linarith only [u]
    · rcases max_choice (z/a) (r/b) with k|k
      · left
        change t = _ at k
        rw [k,mul_div_cancel₀ _ ha.ne',sub_self]
      · right
        change t = _ at k
        rw [k,mul_div_cancel₀ _ hb.ne',sub_self]
    · exact (rayBound w e f g h ng nh ne z r test t pos.le ht.le).trans_lt
        (mul_neg_of_pos_of_neg pos bad)
  have replaceAlong {T : Set (Sym2 W)} {a b c : W} (ab : a ≠ b) (ac : a ≠ c)
      (p : (fromEdgeSet T).Reachable b c) (n : s(a,b) ∉ T) (m : s(a,c) ∉ T) :
      (fromEdgeSet (insert s(a,b) T)).IsAcyclic ↔ (fromEdgeSet (insert s(a,c) T)).IsAcyclic := by
    rw [insert_valid _ _ _ ab n,insert_valid _ _ _ ac m]
    exact and_congr_right fun _ => not_congr ⟨fun h => h.trans p,fun h => h.trans p.symm⟩

  have swapForced {w : Sym2 W → ℝ} {Q : Set (Sym2 W)} {a b c : W}
      (ab : a ≠ b) (ac : a ≠ c) (p : (fromEdgeSet Q).Reachable b c)
      (n : s(a,b) ∉ Q) (m : s(a,c) ∉ Q) (x : w s(a,b) = 0) (y : w s(a,c) = 0) :
      wZ w (insert s(a,b) Q) = wZ w (insert s(a,c) Q) := by
    unfold wZ
    refine Finset.sum_congr rfl fun F _ => ?_
    by_cases z : ∏ g ∈ F, w g = 0
    · simp [z]
    have xb : s(a,b) ∉ F := fun h => z (Finset.prod_eq_zero h x)
    have yc : s(a,c) ∉ F := fun h => z (Finset.prod_eq_zero h y)
    have eq : (∀ g ∈ F, ¬ g.IsDiag ∧ g ∉ insert s(a,b) Q) ↔
        (∀ g ∈ F, ¬ g.IsDiag ∧ g ∉ insert s(a,c) Q) := by
      refine forall_congr' fun g => forall_congr' fun hg => ?_
      have h : g ≠ s(a,b) := fun e => xb (e ▸ hg)
      have k : g ≠ s(a,c) := fun e => yc (e ▸ hg)
      simp only [Set.mem_insert_iff,h,k,false_or]
    have t : (fromEdgeSet (Q ∪ (F : Set (Sym2 W)))).Reachable b c :=
      p.mono (fromEdgeSet_mono Set.subset_union_left)
    rw [eq,Set.insert_union,Set.insert_union,
      replaceAlong ab ac t (fun h => h.elim n xb) (fun h => h.elim m yc)]

  have zeroForced {w : Sym2 W → ℝ} {Q : Set (Sym2 W)} (h : ¬ (fromEdgeSet Q).IsAcyclic) :
      wZ w Q = 0 := by
    unfold wZ
    refine Finset.sum_eq_zero fun F _ => ?_
    exact if_neg (fun k => h (k.2.anti (fromEdgeSet_mono Set.subset_union_left)))

  let two (w : Sym2 W → ℝ) (g h : Sym2 W) (x y : ℝ) :=
    Function.update (Function.update w g x) h y

  have expandTwo {w : Sym2 W → ℝ} {Q : Set (Sym2 W)} {g h : Sym2 W}
      (ng : ¬g.IsDiag) (nh : ¬h.IsDiag) (ne : g ≠ h) (wg : w g = 0) (wh : w h = 0)
      (qg : g ∉ Q) (qh : h ∉ Q) (x y : ℝ) :
      wZ (two w g h x y) Q =
        wZ w Q + x * wZ w (insert g Q) + y * wZ w (insert h Q) +
          x * y * wZ w (insert g (insert h Q)) := by
    have u : Function.update w g 0 = w := by rw [← wg,Function.update_eq_self]
    have v : Function.update (Function.update w g x) h 0 = Function.update w g x := by
      have z : Function.update w g x h = 0 := by simp [ne.symm,wh]
      rw [← z,Function.update_eq_self]
    have n : g ∉ insert h Q := by simp [ne,qg]
    unfold two
    rw [wZ_update_single _ Q h nh qh,v,wZ_update_single w Q g ng qg,
      wZ_update_single w (insert h Q) g ng n,u]
    ring

  have triangleCounts {w : Sym2 W → ℝ} {Q : Set (Sym2 W)} {a c d : W}
      (ac : a ≠ c) (ad : a ≠ d) (cd : c ≠ d)
      (wg : w s(a,c) = 0) (wh : w s(a,d) = 0) (wf : w s(c,d) = 0)
      (qg : s(a,c) ∉ Q) (qh : s(a,d) ∉ Q) (qf : s(c,d) ∉ Q) :
      ∃ n p q s b : ℝ, ∀ x y : ℝ,
        wZ (two w s(a,c) s(a,d) x y) Q = n + x*p + y*q + x*y*s ∧
        wZ (two w s(a,c) s(a,d) x y) (insert s(c,d) Q) = b + (x+y)*s := by
    let g := s(a,c)
    let h := s(a,d)
    let f := s(c,d)
    have gh : g ≠ h := by simp [g,h,cd,ad]
    have gf : g ≠ f := by simp [g,f,ac,ad]
    have hf : h ≠ f := by simp [h,f,ac,ad]
    have ng : ¬g.IsDiag := by simp [g,ac]
    have nh : ¬h.IsDiag := by simp [h,ad]
    have gp : (fromEdgeSet (insert g Q)).Reachable a c :=
      Adj.reachable ((fromEdgeSet_adj _).mpr ⟨Set.mem_insert _ _,ac⟩)
    have hp : (fromEdgeSet (insert h Q)).Reachable a d :=
      Adj.reachable ((fromEdgeSet_adj _).mpr ⟨Set.mem_insert _ _,ad⟩)
    have gfq : g ∉ insert f Q := by simp [gf,show g ∉ Q from qg]
    have hfq : h ∉ insert f Q := by simp [hf,show h ∉ Q from qh]
    have right : wZ w (insert h (insert f Q)) = wZ w (insert g (insert h Q)) := by
      have k := swapForced (w := w) (a := c) cd ac.symm hp.symm
        (by change f ∉ insert h Q; simp [hf.symm,show f ∉ Q from qf])
        (by rw [Sym2.eq_swap]; change g ∉ insert h Q; simp [gh,show g ∉ Q from qg])
        wf (by rw [Sym2.eq_swap]; exact wg)
      rw [show s(c,a) = g from Sym2.eq_swap] at k
      rw [Set.insert_comm h f]
      exact k
    have left : wZ w (insert g (insert f Q)) = wZ w (insert g (insert h Q)) := by
      have k := swapForced (w := w) (a := d) cd.symm ad.symm gp.symm
        (by rw [Sym2.eq_swap]; change f ∉ insert g Q; simp [gf.symm,show f ∉ Q from qf])
        (by rw [Sym2.eq_swap]; change h ∉ insert g Q; simp [gh.symm,show h ∉ Q from qh])
        (by rw [Sym2.eq_swap]; exact wf) (by rw [Sym2.eq_swap]; exact wh)
      rw [show s(d,c) = f from Sym2.eq_swap,show s(d,a) = h from Sym2.eq_swap] at k
      rw [Set.insert_comm g f,Set.insert_comm g h]
      exact k
    have zero : wZ w (insert g (insert h (insert f Q))) = 0 := by
      apply zeroForced
      rw [show insert g (insert h (insert f Q)) = insert f (insert g (insert h Q)) by
        ext; simp only [Set.mem_insert_iff]; tauto]
      have fresh : f ∉ insert g (insert h Q) := by simp [gf.symm,hf.symm,show f ∉ Q from qf]
      rw [insert_valid _ _ _ cd fresh]
      have pa : (fromEdgeSet (insert g (insert h Q))).Reachable a c :=
        Adj.reachable ((fromEdgeSet_adj _).mpr ⟨Set.mem_insert _ _,ac⟩)
      exact fun k => k.2 (pa.symm.trans (hp.mono (fromEdgeSet_mono (Set.subset_insert g _))))
    refine ⟨wZ w Q,wZ w (insert g Q),wZ w (insert h Q),wZ w (insert g (insert h Q)),
      wZ w (insert f Q),fun x y => ⟨expandTwo ng nh gh wg wh qg qh x y,?_⟩⟩
    rw [expandTwo ng nh gh wg wh gfq hfq,left,right,zero]
    ring

  have cubicCancels (D : ℝ → ℝ) (N P Q S B M I J K U X Y z r : ℝ)
      (eq : ∀ t, let x := X*t-z
                 let y := Y*t-r
                 D t = (M+x*I+y*J+x*y*K)*(B+(x+y)*S) -
                   (N+x*P+y*Q+x*y*S)*(U+(x+y)*K)) :
      ∃ a b c : ℝ, ∀ t, D t = a + b*t + c*t^2 := by
    let L := I*B-P*U+M*S-N*K
    let R := J*B-Q*U+M*S-N*K
    let T := I*S-P*K
    let V := J*S-Q*K
    let H := K*B-S*U+T+V
    refine ⟨M*B-N*U-L*z-R*r+T*z^2+H*z*r+V*r^2,
      L*X+R*Y-2*T*X*z-H*(X*r+Y*z)-2*V*Y*r,T*X^2+H*X*Y+V*Y^2,?_⟩
    intro t
    rw [eq]
    dsimp only [L,R,H,T,V]
    ring

  have incidentQuadratic (w : Sym2 W → ℝ) {a b c d : W}
      (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
      (wf : w s(c,d) = 0) (z r : ℝ) :
      ∃ m n p : ℝ, ∀ t : ℝ,
        gap (turn w s(a,c) s(a,d) z r t) s(a,b) s(c,d) = m + n*t + p*t^2 := by
    let g := s(a,c)
    let h := s(a,d)
    let v := two w g h 0 0
    have ne : g ≠ h := by simp [g,h,cd,ad]
    have fg : s(c,d) ≠ g := by simp [g,ac.symm,ad.symm]
    have fh : s(c,d) ≠ h := by simp [h,ac.symm,ad.symm]
    have vg : v g = 0 := by simp [v,two,ne]
    have vh : v h = 0 := by simp [v,two]
    have vf : v s(c,d) = 0 := by simp [v,two,fg,fh,wf]
    have reset (x y : ℝ) : two w g h x y = two v g h x y := by
      ext k
      by_cases kh : k = h
      · simp [kh,two]
      by_cases kg : k = g
      · simp [kg,two,ne]
      simp [two,v,kh,kg]
    obtain ⟨N,P,Q,S,B,w₀⟩ := triangleCounts (Q := ∅) ac ad cd vg vh vf
      (by simp) (by simp) (by simp)
    obtain ⟨M,I,J,K,U,w₁⟩ := triangleCounts (Q := {s(a,b)}) ac ad cd vg vh vf
      (by simp [bc.symm,ac.symm]) (by simp [bd.symm,ad.symm]) (by simp [ac.symm,bc.symm])
    refine cubicCancels _ N P Q S B M I J K U (w g+z) (w h+r) z r ?_
    intro t
    let x := (w g+z)*t-z
    let y := (w h+r)*t-r
    change gap (two w g h x y) s(a,b) s(c,d) = _
    have e := (w₀ x y).2
    have f := (w₁ x y).2
    rw [show insert s(c,d) (∅ : Set (Sym2 W)) = {s(c,d)} by ext; simp] at e
    rw [show insert s(c,d) ({s(a,b)} : Set (Sym2 W)) = {s(a,b),s(c,d)} from Set.pair_comm _ _] at f
    unfold gap
    rw [reset,(w₀ x y).1,(w₁ x y).1,e,f]

  have threeChecks (D : ℝ → ℝ) (q : ∃ m n p : ℝ, ∀ t, D t = m+n*t+p*t^2) :
      RayCheck D ↔ D 0 ≤ 0 ∧ 0 ≤ second D := by
    obtain ⟨m,n,p,h⟩ := q
    refine ⟨fun k => ⟨k.1,k.2.1⟩,fun k => ⟨k.1,k.2,?_,?_⟩⟩ <;>
      unfold second <;> simp only [h] <;> ring

  let IncidentRay : Prop :=
    ∀ (w : Sym2 W → ℝ), (∀ g, 0 ≤ w g) →
      ∀ (a b c d : W), a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      w s(a,b) = 0 → w s(c,d) = 0 → 0 < w s(a,c) → 0 < w s(a,d) →
      ∃ z r : ℝ, 0 < z ∧ 0 < r ∧
        RayCheck (fun t => gap (turn w s(a,c) s(a,d) z r t) s(a,b) s(c,d))

  have fixedOrder (localCheck : IncidentRay)
      (w : Sym2 W → ℝ) (hw : ∀ g, 0 ≤ w g)
      (t₀ t₁ t₂ t₃ : W)
      (h01 : t₀ ≠ t₁) (h02 : t₀ ≠ t₂) (h03 : t₀ ≠ t₃)
      (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃)
      (hw01 : w s(t₀, t₁) = 0) (hw23 : w s(t₂, t₃) = 0)
      (hviol : wZ w {s(t₀, t₁)} * wZ w {s(t₂, t₃)} < wZ w ∅ * wZ w {s(t₀, t₁), s(t₂, t₃)}) :
      ∃ w' : Sym2 W → ℝ, (∀ g, 0 ≤ w' g) ∧
        w' s(t₀, t₁) = 0 ∧ w' s(t₂, t₃) = 0 ∧
        w' s(t₀, t₂) * w' s(t₀, t₃) = 0 ∧
        w' s(t₁, t₂) * w' s(t₁, t₃) = 0 ∧
        w' s(t₀, t₂) * w' s(t₁, t₂) = 0 ∧
        w' s(t₀, t₃) * w' s(t₁, t₃) = 0 ∧
        wZ w' {s(t₀, t₁)} * wZ w' {s(t₂, t₃)} < wZ w' ∅ * wZ w' {s(t₀, t₁), s(t₂, t₃)} := by
    -- Helper: one elimination step at any terminal `(a, b, c, d)` shrinks ONLY `s(a, c), s(a, d)` without creating new nonzeros!
    have hstep_gen : ∀ (w_in : Sym2 W → ℝ), (∀ g, 0 ≤ w_in g) →
        ∀ (a b c d : W), a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        w_in s(a, b) = 0 → w_in s(c, d) = 0 →
        wZ w_in {s(a, b)} * wZ w_in {s(c, d)} < wZ w_in ∅ * wZ w_in {s(a, b), s(c, d)} →
        ∃ w_out : Sym2 W → ℝ, (∀ g, 0 ≤ w_out g) ∧
          (∀ g, w_in g = 0 → w_out g = 0) ∧
          w_out s(a, c) * w_out s(a, d) = 0 ∧
          wZ w_out {s(a, b)} * wZ w_out {s(c, d)} < wZ w_out ∅ * wZ w_out {s(a, b), s(c, d)} := by
      intro w_in hw_in a b c d hab hac had hbc hbd hcd hwab hwcd hv
      by_cases h1 : w_in s(a, c) = 0
      · exact ⟨w_in, hw_in, fun _ h => h, by rw [h1, zero_mul], hv⟩
      · by_cases h2 : w_in s(a, d) = 0
        · exact ⟨w_in, hw_in, fun _ h => h, by rw [h2, mul_zero], hv⟩
        · have hpos1 : 0 < w_in s(a, c) := lt_of_le_of_ne (hw_in _) (Ne.symm h1)
          have hpos2 : 0 < w_in s(a, d) := lt_of_le_of_ne (hw_in _) (Ne.symm h2)
          obtain ⟨z,r,hz₀,hr₀,hc⟩ := localCheck w_in hw_in a b c d hab hac had hbc hbd hcd
            hwab hwcd hpos1 hpos2
          have neq : s(a,c) ≠ s(a,d) := by simp [hcd,had]
          obtain ⟨x',y',hx',_,hy',_,hz,negative⟩ := deleteOne w_in s(a,b) s(c,d) s(a,c) s(a,d)
            (by simp [hac]) (by simp [had]) neq z r hz₀ hr₀ hpos1 hpos2 hc (sub_neg.mpr hv)
          have hv' := sub_neg.mp negative
          let w_out := Function.update (Function.update w_in s(a, c) x') s(a, d) y'
          have hac_ne_ad : s(a, c) ≠ s(a, d) := fun e => by
            rcases Sym2.eq_iff.mp e with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hcd h; exact had h]
          refine ⟨w_out, fun g => ?_, fun g hg => ?_, ?_, hv'⟩
          · dsimp [w_out]; by_cases e1 : g = s(a, d)
            · simp [e1, hy']
            · by_cases e2 : g = s(a, c)
              · subst g
                simpa only [Function.update_of_ne hac_ne_ad,Function.update_self] using hx'
              · simpa only [Function.update_of_ne e1, Function.update_of_ne e2] using hw_in g
          · dsimp [w_out]
            have hne1 : g ≠ s(a, d) := fun e => h2 (e ▸ hg)
            have hne2 : g ≠ s(a, c) := fun e => h1 (e ▸ hg)
            simp [hne1, hne2, hg]
          · have hx_out : w_out s(a, c) = x' := by simp [w_out, hac_ne_ad]
            have hy_out : w_out s(a, d) = y' := by simp [w_out]
            rw [hx_out, hy_out]; rcases hz with rfl | rfl <;> simp
    -- Step 1: eliminate at `t₀` (`s(t₀, t₂) * s(t₀, t₃) = 0`)
    obtain ⟨w₁, hw₁, hpres₁, hm0, hv₁⟩ :=
      hstep_gen w hw t₀ t₁ t₂ t₃ h01 h02 h03 h12 h13 h23 hw01 hw23 hviol
    -- Step 2: eliminate at `t₁` (`s(t₁, t₂) * s(t₁, t₃) = 0`), swapping `t₀ ↔ t₁`!
    have hv₁' : wZ w₁ {s(t₁, t₀)} * wZ w₁ {s(t₂, t₃)} < wZ w₁ ∅ * wZ w₁ {s(t₁, t₀), s(t₂, t₃)} := by
      simpa only [show s(t₁,t₀) = s(t₀,t₁) from Sym2.eq_swap] using hv₁
    obtain ⟨w₂, hw₂, hpres₂, hm1, hv₂'⟩ :=
      hstep_gen w₁ hw₁ t₁ t₀ t₂ t₃ h01.symm h12 h13 h02 h03 h23
        (by simpa only [show s(t₁,t₀) = s(t₀,t₁) from Sym2.eq_swap] using hpres₁ _ hw01) (hpres₁ _ hw23) hv₁'
    have hv₂ : wZ w₂ {s(t₀, t₁)} * wZ w₂ {s(t₂, t₃)} < wZ w₂ ∅ * wZ w₂ {s(t₀, t₁), s(t₂, t₃)} := by
      simpa only [show s(t₁,t₀) = s(t₀,t₁) from Sym2.eq_swap] using hv₂'
    -- Step 3: eliminate at `t₂` (`s(t₂, t₀) * s(t₂, t₁) = 0`), swapping `(t₀, t₁) ↔ (t₂, t₃)`!
    have hpair_comm : ({s(t₂, t₃), s(t₀, t₁)} : Set (Sym2 W)) = {s(t₀, t₁), s(t₂, t₃)} := Set.pair_comm _ _
    have hv₂'' : wZ w₂ {s(t₂, t₃)} * wZ w₂ {s(t₀, t₁)} < wZ w₂ ∅ * wZ w₂ {s(t₂, t₃), s(t₀, t₁)} := by
      rw [hpair_comm, mul_comm (wZ w₂ {s(t₂, t₃)})]; exact hv₂
    obtain ⟨w₃, hw₃, hpres₃, hm2, hv₃'⟩ :=
      hstep_gen w₂ hw₂ t₂ t₃ t₀ t₁ h23 h02.symm h12.symm h03.symm h13.symm h01
        (hpres₂ _ (hpres₁ _ hw23)) (hpres₂ _ (hpres₁ _ hw01)) hv₂''
    -- Step 4: eliminate at `t₃` (`s(t₃, t₀) * s(t₃, t₁) = 0`), swapping `t₂ ↔ t₃`!
    have hv₃'' : wZ w₃ {s(t₃, t₂)} * wZ w₃ {s(t₀, t₁)} < wZ w₃ ∅ * wZ w₃ {s(t₃, t₂), s(t₀, t₁)} := by
      simpa only [show s(t₃,t₂) = s(t₂,t₃) from Sym2.eq_swap] using hv₃'
    obtain ⟨w₄, hw₄, hpres₄, hm3, hv₄'⟩ :=
      hstep_gen w₃ hw₃ t₃ t₂ t₀ t₁ h23.symm h03.symm h13.symm h02.symm h12.symm h01
        (by simpa only [show s(t₃,t₂) = s(t₂,t₃) from Sym2.eq_swap] using hpres₃ _ (hpres₂ _ (hpres₁ _ hw23)))
        (hpres₃ _ (hpres₂ _ (hpres₁ _ hw01))) hv₃''
    have hv₄ : wZ w₄ {s(t₀, t₁)} * wZ w₄ {s(t₂, t₃)} < wZ w₄ ∅ * wZ w₄ {s(t₀, t₁), s(t₂, t₃)} := by
      have h1 : wZ w₄ {s(t₂, t₃)} * wZ w₄ {s(t₀, t₁)} < wZ w₄ ∅ * wZ w₄ {s(t₂, t₃), s(t₀, t₁)} := by
        simpa [Sym2.eq_swap] using hv₄'
      rw [hpair_comm, mul_comm (wZ w₄ {s(t₂, t₃)})] at h1; exact h1
    refine ⟨w₄, hw₄,
      hpres₄ _ (hpres₃ _ (hpres₂ _ (hpres₁ _ hw01))),
      hpres₄ _ (hpres₃ _ (hpres₂ _ (hpres₁ _ hw23))),
      ?_, ?_, ?_, ?_, hv₄⟩
    · rcases mul_eq_zero.mp hm0 with h | h
      · rw [hpres₄ _ (hpres₃ _ (hpres₂ _ h)), zero_mul]
      · rw [hpres₄ _ (hpres₃ _ (hpres₂ _ h)), mul_zero]
    · rcases mul_eq_zero.mp hm1 with h | h
      · rw [hpres₄ _ (hpres₃ _ h), zero_mul]
      · rw [hpres₄ _ (hpres₃ _ h), mul_zero]
    · rcases mul_eq_zero.mp hm2 with h | h
      · rw [show s(t₀, t₂) = s(t₂, t₀) from Sym2.eq_swap, hpres₄ _ h, zero_mul]
      · rw [show s(t₁, t₂) = s(t₂, t₁) from Sym2.eq_swap, hpres₄ _ h, mul_zero]
    · simpa only [show s(t₃,t₀) = s(t₀,t₃) from Sym2.eq_swap, show s(t₃,t₁) = s(t₁,t₃) from Sym2.eq_swap] using hm3
  intro w hw a b c d ab ac ad bc bd cd za zc
  by_contra! bad
  have k : IncidentRay := by
    intro v hv i j p q ij ip iq jp jq pq ve vf vp vq
    obtain ⟨z,r,hz,hr,h⟩ := h₁ W card v hv i j p q ij ip iq jp jq pq ve vf vp vq
    exact ⟨z,r,hz,hr,(threeChecks _ (incidentQuadratic v ip iq jp jq pq vf z r)).mpr h⟩
  obtain ⟨v,hv,ve,vf,ma,mb,mc,md,viol⟩ :=
    fixedOrder k w hw a b c d ab ac ad bc bd cd za zc bad
  exact (h₂ W card v hv a b c d ab ac ad bc bd cd ve vf ma mb mc md).not_gt viol

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma compareCounts (h₁ : H1) (h₂ : H2) [Fintype W] [DecidableEq W] (card : 6 ≤ Fintype.card W)
    (G : SimpleGraph V) (P B : Set (Sym2 V)) (π : V → W)
    (hπ : ∀ k l, π k = π l ↔ (fromEdgeSet P).Reachable k l) (x y z v : V)
    (pb : Disjoint P B) (hb : B ⊆ G.edgeSet)
    (he : s(x,y) ∈ G.edgeSet) (hf : s(z,v) ∈ G.edgeSet)
    (ep : s(x,y) ∉ P) (fp : s(z,v) ∉ P) (eb : s(x,y) ∉ B) (fb : s(z,v) ∉ B)
    (sep : ¬ ∃ i ∈ s(x,y), ∃ j ∈ s(z,v), (fromEdgeSet P).Reachable i j)
    (hu : (fromEdgeSet (insert s(x,y) (insert s(z,v) P))).IsAcyclic) :
    let Z := fun (Q : Set (Sym2 V)) =>
      ({F : Set (Sym2 V) | F ⊆ B ∧ (fromEdgeSet (Q ∪ F)).IsAcyclic}.ncard : ℤ)
    Z P * Z (insert s(x,y) (insert s(z,v) P)) ≤ Z (insert s(x,y) P) * Z (insert s(z,v) P) := by
  classical
  dsimp only
  let wZ (w : Sym2 W → ℝ) (Q : Set (Sym2 W)) : ℝ :=
    ∑ F : Finset (Sym2 W),
      @ite ℝ ((∀ g ∈ F, ¬ g.IsDiag ∧ g ∉ Q) ∧ (fromEdgeSet (Q ∪ (F : Set (Sym2 W)))).IsAcyclic)
        (Classical.propDecidable _) (∏ g ∈ F, w g) 0
  let gap (w : Sym2 W → ℝ) (e f : Sym2 W) :=
    wZ w {e} * wZ w {f} - wZ w ∅ * wZ w {e,f}
  have wZ_update_single (w : Sym2 W → ℝ) (Q : Set (Sym2 W)) (g : Sym2 W)
      (ng : ¬g.IsDiag) (q : g ∉ Q) (r : ℝ) :
      wZ (Function.update w g r) Q = wZ (Function.update w g 0) Q +
        r * wZ (Function.update w g 0) (insert g Q) :=
    (updates W).1 w Q g ng q r
  have wZ_update_mem_eq (w : Sym2 W → ℝ) (Q : Set (Sym2 W)) (g : Sym2 W)
      (q : g ∈ Q) (r : ℝ) : wZ (Function.update w g r) Q = wZ w Q :=
    (updates W).2 w Q g q r
  have wZ_cancel_parallel
      (w : Sym2 W → ℝ) (e' f' : Sym2 W) (he' : ¬ e'.IsDiag) (hf' : ¬ f'.IsDiag) (hne : e' ≠ f') :
      let w₀ := Function.update (Function.update w e' 0) f' 0
      wZ w {e'} * wZ w {f'} - wZ w ∅ * wZ w {e', f'} =
        wZ w₀ {e'} * wZ w₀ {f'} - wZ w₀ ∅ * wZ w₀ {e', f'} := by
    intro w₀
    let w₁ := Function.update w₀ f' (w f')
    have hw_eq : w = Function.update w₁ e' (w e') := by
      funext g; by_cases h1 : g = e'
      · subst h1; simp [w₁, w₀]
      · by_cases h2 : g = f'
        · subst h2; simp [w₁, w₀, hne.symm]
        · simp [w₁, w₀, h1, h2]
    have hw1_e0 : Function.update w₁ e' 0 = w₁ := by
      funext g; by_cases h1 : g = e'
      · subst h1; simp [w₁, w₀, hne]
      · simp [h1]
    have hw0_f0 : Function.update w₀ f' 0 = w₀ := by
      funext g; by_cases h2 : g = f'
      · subst h2; simp [w₀]
      · simp [h2]
    have h1_e : wZ w {e'} = wZ w₀ {e'} + w f' * wZ w₀ {e', f'} := by
      conv_lhs => rw [hw_eq]
      rw [wZ_update_mem_eq w₁ {e'} e' (Set.mem_singleton _) (w e')]
      have hpair : insert f' ({e'} : Set (Sym2 W)) = {e', f'} := Set.pair_comm _ _
      have h := wZ_update_single w₀ {e'} f' hf' (by simp [hne.symm]) (w f')
      rwa [hw0_f0, hpair] at h
    have h1_ef : wZ w {e', f'} = wZ w₀ {e', f'} := by
      conv_lhs => rw [hw_eq]
      rw [wZ_update_mem_eq w₁ {e', f'} e' (Set.mem_insert _ _) (w e')]
      exact wZ_update_mem_eq w₀ {e', f'} f' (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (w f')
    have h1_f : wZ w {f'} = wZ w₀ {f'} + w e' * wZ w₀ {e', f'} := by
      conv_lhs => rw [hw_eq]
      have h := wZ_update_single w₁ {f'} e' he' (by simp [hne]) (w e')
      rw [hw1_e0] at h
      have hf1 : wZ w₁ {f'} = wZ w₀ {f'} := wZ_update_mem_eq w₀ {f'} f' (Set.mem_singleton _) (w f')
      have hef1 : wZ w₁ (insert e' {f'}) = wZ w₀ {e', f'} :=
        wZ_update_mem_eq w₀ {e', f'} f' (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (w f')
      rw [h, hf1, hef1]
    have h1_0 : wZ w ∅ =
        wZ w₀ ∅ + w f' * wZ w₀ {f'} + w e' * (wZ w₀ {e'} + w f' * wZ w₀ {e', f'}) := by
      conv_lhs => rw [hw_eq]
      have ha := wZ_update_single w₁ ∅ e' he' (Set.notMem_empty _) (w e')
      rw [hw1_e0, show insert e' (∅ : Set (Sym2 W)) = {e'} by ext; simp] at ha
      have hb := wZ_update_single w₀ ∅ f' hf' (Set.notMem_empty _) (w f')
      rw [hw0_f0, show insert f' (∅ : Set (Sym2 W)) = {f'} by ext; simp] at hb
      have hc : wZ w₁ {e'} = wZ w₀ {e'} + w f' * wZ w₀ {e', f'} := by
        have hpair : insert f' ({e'} : Set (Sym2 W)) = {e', f'} := Set.pair_comm _ _
        have h := wZ_update_single w₀ {e'} f' hf' (by simp [hne.symm]) (w f')
        rwa [hw0_f0, hpair] at h
      rw [ha, hb, hc]
    rw [h1_e, h1_f, h1_0, h1_ef]; ring
  have wZ_bump (w : Sym2 W → ℝ) (S : Set (Sym2 W)) (g : Sym2 W) (hg : ¬ g.IsDiag)
      (hn : g ∉ S) :
      wZ (Function.update w g (w g + 1)) S = wZ w S + wZ w (insert g S) := by
    have hi := wZ_update_single w S g hg hn (w g)
    have hu : Function.update w g (w g) = w := by ext i; by_cases h : i = g <;> simp [h]
    rw [hu, wZ_update_mem_eq _ _ _ (Set.mem_insert _ _) 0] at hi
    rw [wZ_update_single w S g hg hn, wZ_update_mem_eq _ _ _ (Set.mem_insert _ _) 0]
    linarith only [hi]

  have wZ_zero (Q : Set (Sym2 W)) :
      wZ (fun _ => 0) Q = if (fromEdgeSet Q).IsAcyclic then 1 else 0 := by
    unfold wZ
    rw [Finset.sum_eq_single (∅ : Finset (Sym2 W))]
    · simp
    · intro F _ h
      obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr h
      split_ifs
      · exact Finset.prod_eq_zero hx rfl
      · rfl
    · simp

  let mult (π : V → W) (B : Set (Sym2 V)) (g : Sym2 W) : ℝ :=
    if g.IsDiag then 0 else (((B.toFinset.filter (fun b => Sym2.map π b = g)).card : ℕ) : ℝ)

  have mult_insert (π : V → W) (B : Set (Sym2 V)) (g : Sym2 V) (h : g ∉ B) :
      mult π (insert g B) =
        if (Sym2.map π g).IsDiag then mult π B else
          Function.update (mult π B) (Sym2.map π g) (mult π B (Sym2.map π g) + 1) := by
    funext x
    have k : g ∉ B.toFinset := by simpa using h
    by_cases eq : Sym2.map π g = x
    · subst x
      by_cases loop : (Sym2.map π g).IsDiag
      · simp [mult,loop]
      · simp [mult,loop,Set.toFinset_insert,Finset.filter_insert,k]
    · by_cases loop : (Sym2.map π g).IsDiag <;>
        simp [mult,loop,Set.toFinset_insert,Finset.filter_insert,eq,Ne.symm eq]

  let live (P B : Set (Sym2 V)) :=
    {F : Set (Sym2 V) | F ⊆ B ∧ (fromEdgeSet (P ∪ F)).IsAcyclic}

  have splitChoices (P B : Set (Sym2 V)) (e : Sym2 V) (hm : e ∉ B) :
      (live P (insert e B)).ncard = (live P B).ncard + (live (insert e P) B).ncard := by
    let Y := {F ∈ live P (insert e B) | e ∈ F}
    have de : live P (insert e B) = live P B ∪ Y := by
      ext F
      constructor
      · intro k
        by_cases h : e ∈ F
        · exact Or.inr ⟨k,h⟩
        exact Or.inl ⟨fun x hx => (Set.mem_insert_iff.mp (k.1 hx)).resolve_left
          (fun j => h (j ▸ hx)),k.2⟩
      rintro (k|k)
      · exact ⟨k.1.trans (Set.subset_insert _ _),k.2⟩
      exact k.1
    have dis : Disjoint (live P B) Y := Set.disjoint_left.mpr fun _ h k => hm (h.1 k.2)
    have card : (live (insert e P) B).ncard = Y.ncard := by
      apply Set.ncard_congr (fun F _ => insert e F)
      · rintro F ⟨hb,ac⟩
        exact ⟨⟨Set.insert_subset_insert hb,by simpa [Set.insert_union] using ac⟩, Set.mem_insert _ _⟩
      · intro F H hF hH eq
        ext x
        by_cases he : x = e
        · subst x
          exact iff_of_false (fun h => hm (hF.1 h)) (fun h => hm (hH.1 h))
        have hx : x ∈ insert e F ↔ x ∈ insert e H := by rw [eq]
        simpa [he] using hx
      · rintro F ⟨⟨hF,ac⟩,h⟩
        have back : insert e (F \ {e}) = F := by
          rw [Set.insert_sdiff_singleton,Set.insert_eq_of_mem h]
        refine ⟨F \ {e}, ⟨fun x hx => (Set.mem_insert_iff.mp (hF hx.1)).resolve_left hx.2,?_⟩,back⟩
        rwa [show insert e P ∪ (F \ {e}) = P ∪ F by
          calc
            _ = P ∪ insert e (F \ {e}) := by ext; simp; tauto
            _ = _ := by rw [back]]
    rw [de,Set.ncard_union_eq dis,card]

  let mass (P B : Set (Sym2 V)) : ℝ :=
    {F : Set (Sym2 V) | F ⊆ B ∧ (fromEdgeSet (P ∪ F)).IsAcyclic}.ncard

  have mass_insert (P B : Set (Sym2 V)) (g : Sym2 V) (h : g ∉ B) :
      mass P (insert g B) = mass P B + mass (insert g P) B := by
    have z := splitChoices P B g h
    unfold mass
    unfold live at z
    exact_mod_cast z

  have impossible_mass (P B : Set (Sym2 V)) (h : ¬ (fromEdgeSet P).IsAcyclic) :
      mass P B = 0 := by
    have emp : {F : Set (Sym2 V) | F ⊆ B ∧ (fromEdgeSet (P ∪ F)).IsAcyclic} = ∅ :=
      Set.eq_empty_of_forall_notMem (fun _ k => h (k.2.anti (fromEdgeSet_mono Set.subset_union_left)))
    unfold mass
    rw [emp,Set.ncard_empty,Nat.cast_zero]

  have mass_empty (P : Set (Sym2 V)) :
      mass P ∅ = if (fromEdgeSet P).IsAcyclic then 1 else 0 := by
    split
    next h =>
      have eq : {F : Set (Sym2 V) | F ⊆ ∅ ∧ (fromEdgeSet (P ∪ F)).IsAcyclic} = {∅} := by
        ext F; simp; rintro rfl; simpa using h
      unfold mass
      rw [eq,Set.ncard_singleton,Nat.cast_one]
    next h => exact impossible_mass _ _ h

  have contraction {π : V → W} (P B : Set (Sym2 V)) (hπ : (∀ x y, π x = π y ↔ (fromEdgeSet P).Reachable x y)) (ac : (fromEdgeSet P).IsAcyclic)
      (pb : Disjoint P B) (nl : ∀ g ∈ B, ¬ g.IsDiag)
      (Q : Set (Sym2 V)) (qb : Disjoint Q B)
      (clean : ∀ g ∈ Q, ¬(Sym2.map π g).IsDiag) (inj : Set.InjOn (Sym2.map π) Q) :
      mass (P ∪ Q) B = wZ (mult π B) (Sym2.map π '' Q) := by
    have fin := Set.toFinite B
    induction B,fin using Set.Finite.induction_on generalizing Q with
    | empty =>
      have t : mult π ∅ = fun _ => 0 := by ext g; simp [mult]
      rw [mass_empty,t,wZ_zero,proj_isAcyclic_iff hπ ac Q clean inj]
    | @insert g B notin _ ih =>
      induction g using Sym2.ind with | _ x y =>
      have ne : x ≠ y := fun h => nl _ (Set.mem_insert _ _) (by simp [h])
      rw [Set.disjoint_insert_right] at pb qb
      have fresh : s(x,y) ∉ P ∪ Q := fun h => h.elim pb.1 qb.1
      have step (T : Set (Sym2 V)) (tb : Disjoint T B)
          (ct : ∀ g ∈ T, ¬ (Sym2.map π g).IsDiag) (it : Set.InjOn (Sym2.map π) T) :
          mass (P ∪ T) B = wZ (mult π B) (Sym2.map π '' T) := by
        have nt : ∀ g ∈ B, ¬g.IsDiag := fun g hg => nl g (Set.mem_insert_of_mem _ hg)
        exact ih pb.2 nt T tb ct it
      rw [mass_insert _ _ _ notin,step Q qb.2 clean inj,mult_insert _ _ _ notin,
        show insert s(x,y) (P ∪ Q) = P ∪ insert s(x,y) Q by ext; simp]
      by_cases bad : (Sym2.map π s(x,y)).IsDiag ∨ Sym2.map π s(x,y) ∈ Sym2.map π '' Q
      · rw [impossible_mass _ _ (obstructed hπ Q clean x y ne fresh bad),add_zero]
        split
        · rfl
        next k => exact (wZ_update_mem_eq _ _ _ (bad.resolve_left k) _).symm
      push Not at bad
      have hc : ∀ g ∈ insert s(x,y) Q, ¬ (Sym2.map π g).IsDiag := by
        rintro g (rfl|h)
        · exact bad.1
        exact clean g h
      have hin : Set.InjOn (Sym2.map π) (insert s(x,y) Q) := by
        rintro g (rfl|hg) i (rfl|hi) h
        · rfl
        · exact (bad.2 ⟨i,hi,h.symm⟩).elim
        · exact (bad.2 ⟨g,hg,h⟩).elim
        · exact inj hg hi h
      rw [if_neg bad.1,step _ (Set.disjoint_insert_left.mpr ⟨notin,qb.2⟩) hc hin,
        push_insert,wZ_bump _ _ _ bad.1 bad.2]
  have projectionGap {P B : Set (Sym2 V)} {π : V → W} {e f : Sym2 V}
      (hπ : (∀ x y, π x = π y ↔ (fromEdgeSet P).Reachable x y)) (ac : (fromEdgeSet P).IsAcyclic)
      (pb : Disjoint P B) (nl : ∀ g ∈ B, ¬g.IsDiag) (eb : e ∉ B) (fb : f ∉ B)
      (en : ¬ (Sym2.map π e).IsDiag) (fnl : ¬ (Sym2.map π f).IsDiag)
      (ne : Sym2.map π e ≠ Sym2.map π f) :
      let w := Function.update (Function.update (mult π B) (Sym2.map π e) 0) (Sym2.map π f) 0
      gap w (Sym2.map π e) (Sym2.map π f) =
        mass (insert e P) B * mass (insert f P) B -
          mass P B * mass (insert e (insert f P)) B := by
    have r := contraction P B hπ ac pb nl
    have n := r ∅ (by simp) (by simp) (by simp)
    have a := r {e} (by simpa) (by simpa) (Set.injOn_singleton _ _)
    have b := r {f} (by simpa) (by simpa) (Set.injOn_singleton _ _)
    have inj : Set.InjOn (Sym2.map π) {e,f} := by
      rintro x (rfl|rfl) y (rfl|rfl) h
      · rfl
      · exact (ne h).elim
      · exact (ne h.symm).elim
      · rfl
    have u := r {e,f} (by simp [eb,fb]) (by simp [en,fnl]) inj
    rw [Set.union_empty,Set.image_empty] at n
    rw [Set.image_singleton,show P ∪ {e} = insert e P by ext; simp] at a
    rw [Set.image_singleton,show P ∪ {f} = insert f P by ext; simp] at b
    rw [Set.image_pair,show P ∪ {e,f} = insert e (insert f P) by ext; simp] at u
    rw [a,b,n,u]
    exact (wZ_cancel_parallel _ _ _ en fnl ne).symm
  have acP := hu.anti (fromEdgeSet_mono
    ((Set.subset_insert s(z,v) P).trans (Set.subset_insert s(x,y) _)))
  have acE := hu.anti (fromEdgeSet_mono (Set.insert_subset_insert (a := s(x,y)) (Set.subset_insert s(z,v) P)))
  have acF := hu.anti (fromEdgeSet_mono (Set.subset_insert s(x,y) _))
  have ab : π x ≠ π y := fun h =>
    ((insert_valid _ _ _ (G.mem_edgeSet.mp he).ne ep).mp acE).2 ((hπ _ _).mp h)
  have cd : π z ≠ π v := fun h =>
    ((insert_valid _ _ _ (G.mem_edgeSet.mp hf).ne fp).mp acF).2 ((hπ _ _).mp h)
  have ac : π x ≠ π z := fun h => sep ⟨_,Sym2.mem_mk_left _ _,_,Sym2.mem_mk_left _ _,(hπ _ _).mp h⟩
  have ad : π x ≠ π v := fun h => sep ⟨_,Sym2.mem_mk_left _ _,_,Sym2.mem_mk_right _ _,(hπ _ _).mp h⟩
  have bc : π y ≠ π z := fun h => sep ⟨_,Sym2.mem_mk_right _ _,_,Sym2.mem_mk_left _ _,(hπ _ _).mp h⟩
  have bd : π y ≠ π v := fun h => sep ⟨_,Sym2.mem_mk_right _ _,_,Sym2.mem_mk_right _ _,(hπ _ _).mp h⟩
  have ne : s(π x,π y) ≠ s(π z,π v) := by simp [ac,ad]
  let w := Function.update (Function.update (mult π B) s(π x,π y) 0) s(π z,π v) 0
  have nw (k : Sym2 W) : 0 ≤ w k := by
    unfold w
    rw [Function.update_apply,Function.update_apply]
    unfold mult
    split_ifs <;> first | exact le_rfl | exact Nat.cast_nonneg _
  have sign : 0 ≤ gap w s(π x,π y) s(π z,π v) := sub_nonneg.mpr
    (weightedSign h₁ h₂ W card w nw _ _ _ _ ab ac ad bc bd cd (by simp [w,ne]) (by simp [w]))
  have u := projectionGap (e := s(x,y)) (f := s(z,v)) hπ acP pb
    (fun _ hg => G.not_isDiag_of_mem_edgeSet (hb hg)) eb fb
    (by simp [ab]) (by simp [cd]) ne
  simp only [Sym2.map_mk] at u
  have res := sub_nonneg.mp (sign.trans_eq u)
  unfold mass at res
  exact_mod_cast res

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ V _ G P B e f h sep card
  dsimp only
  intro hu _ _ _
  classical
  induction e using Sym2.ind with | _ x y =>
  induction f using Sym2.ind with | _ z v =>
  obtain ⟨_,hb,pb,he,hf,_,ep,fp,eb,fb⟩ := h
  have hp : 0 < ({F : Set (Sym2 V) | F ⊆ B ∧
      (fromEdgeSet (insert s(x,y) (insert s(z,v) P) ∪ F)).IsAcyclic}).ncard := by
    exact_mod_cast hu
  obtain ⟨F,hF⟩ := (Set.ncard_pos (Set.toFinite _)).mp hp
  have ac := hF.2.anti (fromEdgeSet_mono Set.subset_union_left)
  let C := (fromEdgeSet P).ConnectedComponent
  let _ : Fintype C := Fintype.ofFinite C
  have hc : 6 ≤ Fintype.card C := by rw [← Nat.card_eq_fintype_card]; exact card
  exact compareCounts h₁ h₂ hc G P B (fromEdgeSet P).connectedComponentMk
    (fun _ _ => ConnectedComponent.eq) x y z v pb hb he hf ep fp eb fb sep ac

end OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
