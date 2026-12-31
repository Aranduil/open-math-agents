import OMAReductions.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Reduction opg-negative-association-in-uniform-forests.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1 of step opg-negative-association-in-uniform-forests.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2
-- Credit: @Magicalliuning

/-!
# Uniform forests: strict pivot bounds, discrete exit-pair energy tests, and component-count split

Source: Open Problem Garden, Negative association in uniform forests.
Parent step: `opg-negative-association-in-uniform-forests.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2`
(from merged PR #400119).
Prepared for Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6) and Antigravity.

From any minimal-`|B|` pinned-disjoint failure satisfying the four quantitative
pressure tests, this reduction proves:
1. Strict halving bounds (`2*r < n`, `2*s < a`, `2*t < b`, `2*h < u`),
   the exchange bound `u + 2*r ≤ n + s + t`,
   `(n - a)*(n - b) < n*((n - r - (a - s)) + (n - r - (b - t)))`,
   and strict positivity `0 < l`, `0 < m` (via three-edge graphic exchange and
   parallel-mark interchangeability).
2. A discrete terminal-energy identity on the exit ports of every orientation of
   either marked edge, forcing at least two exits into distinct `P`-components
   with `T(p,p) < 0`, `T(q,q) < 0`, `T(p,q) > 0`, and
   `-(T(p,p) + T(q,q)) < (|L| - 1) * T(p,q)` on all four endpoint orientations.
3. Splits the resulting residual according to `Nat.card (fromEdgeSet P).ConnectedComponent`:
   - `H1`: at most 5 components of `fromEdgeSet P` (0 or 1 interior component in `G / P`),
   - `H2`: at least 6 components of `fromEdgeSet P` (at least 2 interior components in `G / P`).

Note: `H1` is immediately closable by direct-edge + single-4-star factorization.
-/

namespace OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1


-- === RootRec.lean ===

/-
# Root separation via a first-edge recursion

Liuning Peng, prepared with OpenAI Codex (GPT-6).
Inspired by the incident-edge recurrence in I. O. Bado, Cycle bounds
and the failure of Wagner's formula for random forests, Section 3.
We keep the attachment of a vertex to an old root as a second induction
claim. This avoids enumerating paths or using a polynomial stability theorem.
-/

namespace ForestRoots
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Z counts forests separating the root set, A counts those in which the
test vertex avoids all roots, M counts attachment to a specified root.
L lists edges leaving a fixed component, oriented from that component. -/
private structure Recursion (V : Type) [DecidableEq V] where
  Z : Finset V → ℤ
  A : Finset V → V → ℤ
  M : Finset V → V → V → ℤ
  L : V → Finset (V × V)
  nonneg : ∀ S, 0 ≤ Z S
  extend : ∀ S i, Z (insert i S) ≤ Z S
  bounds : ∀ S i, 0 ≤ A S i ∧ A S i ≤ Z S
  fresh : ∀ S i, i ∉ S → A S i = Z (insert i S)
  old : ∀ S i, i ∈ S → A S i = 0
  part : ∀ S i, Z S = A S i + ∑ y ∈ S, M S y i
  weight : ∀ S y i, 0 ≤ M S y i ∧ M S y i ≤ Z S
  forced : ∀ S j y i, y ∈ S → A (insert j S) i = 0 →
    M (insert j S) y i = 0 ∨ M S y i = Z S
  step : ∀ S y i, y ∈ S → 0 < A S i →
    M S y i = ∑ e ∈ L i, M (insert i S) y e.2

namespace Recursion
variable (r : Recursion V)

omit [Fintype V] in
lemma expand (S : Finset V) (i : V) (hi : i ∉ S) (hp : 0 < r.A S i) :
    r.Z S = r.Z (insert i S) + ∑ e ∈ r.L i,
      (r.Z (insert i S) - r.A (insert i S) e.2 - r.M (insert i S) i e.2) := by
  calc
    r.Z S = r.Z (insert i S) + ∑ y ∈ S, ∑ e ∈ r.L i, r.M (insert i S) y e.2 := by
      rw [r.part S i, r.fresh S i hi]
      congr 1
      exact Finset.sum_congr rfl fun y hy => r.step S y i hy hp
    _ = _ := by
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      have h := r.part (insert i S) e.2
      rw [Finset.sum_insert hi] at h
      linarith only [h]

/-- In the uniform law conditioned to separate S, requiring a further
root j reduces both the avoidance probability and the probability of
attachment to each particular old root. All comparisons are cross-multiplied. -/
theorem compare (S : Finset V) (j : V) (hj : j ∉ S) :
    (∀ i, r.Z S * r.A (insert j S) i ≤ r.Z (insert j S) * r.A S i) ∧
    (∀ y ∈ S, ∀ i, r.Z S * r.M (insert j S) y i ≤ r.Z (insert j S) * r.M S y i) := by
  generalize heq : Fintype.card V - S.card = k
  induction k using Nat.strong_induction_on generalizing S with
  | h k ih =>
    have next (i : V) (h : i ∉ S) : Fintype.card V - (insert i S).card < k := by
      have hc := Finset.card_le_univ (insert i S)
      rw [Finset.card_insert_of_notMem h] at hc ⊢
      omega
    have av (i : V) : r.Z S * r.A (insert j S) i ≤ r.Z (insert j S) * r.A S i := by
      rcases (r.bounds (insert j S) i).1.eq_or_lt with hz|hz
      · rw [← hz,mul_zero]
        exact mul_nonneg (r.nonneg _) (r.bounds S i).1
      have hi : i ∉ insert j S := fun h => hz.ne' (r.old _ _ h)
      obtain ⟨hij,his⟩ : i ≠ j ∧ i ∉ S := by simpa using hi
      have hji : j ∉ insert i S := by simp [hij.symm,hj]
      have hpos : 0 < r.A S i := by
        rw [r.fresh S i his]
        have t := hz
        rw [r.fresh _ i hi, Finset.insert_comm] at t
        exact t.trans_le (r.extend _ _)
      obtain ⟨ha,hm⟩ := ih _ (next i his) (insert i S) hji rfl
      rw [r.expand S i his hpos, r.expand (insert j S) i hi hz,
          r.fresh _ i hi,r.fresh S i his,Finset.insert_comm i j]
      rw [add_mul,add_mul, mul_comm (r.Z (insert i S)),Finset.sum_mul,Finset.sum_mul]
      apply add_le_add le_rfl
      refine Finset.sum_le_sum fun e _ => ?_
      linarith only [ha e.2, hm i (Finset.mem_insert_self _ _) e.2]
    refine ⟨av,?_⟩
    intro y hy i
    by_cases hz : r.A (insert j S) i = 0
    · rcases r.forced S j y i hy hz with he|he
      · rw [he,mul_zero]
        exact mul_nonneg (r.nonneg _) (r.weight _ _ _).1
      · rw [he,mul_comm (r.Z (insert j S))]
        exact mul_le_mul_of_nonneg_left (r.weight _ _ _).2 (r.nonneg _)
    have hp := lt_of_le_of_ne (r.bounds (insert j S) i).1 (Ne.symm hz)
    have hi : i ∉ insert j S := fun h => hz (r.old _ _ h)
    obtain ⟨hij,his⟩ : i ≠ j ∧ i ∉ S := by simpa using hi
    have hji : j ∉ insert i S := by simp [hij.symm,hj]
    have ht := hp
    rw [r.fresh _ i hi,Finset.insert_comm] at ht
    have hi' : 0 < r.Z (insert i S) := ht.trans_le (r.extend _ _)
    have ha := av i
    rw [r.fresh _ i hi,r.fresh S i his,Finset.insert_comm i j] at ha
    have h1 : 0 < r.A S i := (r.fresh S i his).symm ▸ hi'
    rw [r.step S y i hy h1,r.step (insert j S) y i (Finset.mem_insert_of_mem hy) hp,
      Finset.insert_comm i j,Finset.mul_sum,Finset.mul_sum]
    obtain ⟨_,hm⟩ := ih _ (next i his) (insert i S) hji rfl
    refine Finset.sum_le_sum fun e _ => ?_
    have hh := hm y (Finset.mem_insert_of_mem hy) e.2
    apply le_of_mul_le_mul_right _ hi'
    linarith only [mul_le_mul_of_nonneg_left hh (r.nonneg S),
      mul_le_mul_of_nonneg_right ha (r.weight (insert i S) y e.2).1]

end Recursion
end ForestRoots

-- === RootGraph.lean ===
namespace ForestRoots
open SimpleGraph

lemma countParts {I X : Type} [Fintype X] (L : Finset I) (A : Set X)
    (D : I → Set X) (f : I → X → X)
    (into : ∀ i ∈ L, ∀ x ∈ D i, f i x ∈ A)
    (eq : ∀ i ∈ L, ∀ x ∈ D i, ∀ j ∈ L, ∀ y ∈ D j,
      f i x = f j y → i = j ∧ x = y)
    (onto : ∀ z ∈ A, ∃ i ∈ L, ∃ x ∈ D i, f i x = z) :
    (A.ncard : ℤ) = ∑ i ∈ L, ((D i).ncard : ℤ) := by
  classical
  let Y := Σ i : ↥L, ↥(D i)
  let g : Y → ↥A := fun p => ⟨f p.1 p.2,into _ p.1.prop _ p.2.prop⟩
  have bij : Function.Bijective g := by
    constructor
    · rintro ⟨⟨i,hi⟩,⟨x,hx⟩⟩ ⟨⟨j,hj⟩,⟨y,hy⟩⟩ h
      obtain ⟨rfl,rfl⟩ := eq i hi x hx j hj y hy (congrArg Subtype.val h)
      rfl
    · rintro ⟨z,hz⟩
      obtain ⟨i,hi,x,hx,rfl⟩ := onto z hz
      exact ⟨⟨⟨i,hi⟩,⟨x,hx⟩⟩,rfl⟩
  have c : Nat.card ↥A = Nat.card Y := (Nat.card_congr (Equiv.ofBijective g bij)).symm
  unfold Y at c
  rw [Nat.card_sigma, Nat.card_coe_set_eq] at c
  rw [c, Nat.cast_sum, ← Finset.sum_coe_sort L (fun i => ((D i).ncard : ℤ))]
  simp only [Nat.card_coe_set_eq]

private abbrev Edges (V : Type) := Set (Sym2 V)
variable {V : Type} [Fintype V] [DecidableEq V]

private def sep (F : Edges V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, (fromEdgeSet F).Reachable x y → x = y

private def avoids (F : Edges V) (S : Finset V) (i : V) : Prop :=
  ∀ x ∈ S, ¬ (fromEdgeSet F).Reachable i x

variable (P B : Edges V)

private def pool (S : Finset V) :=
  {F : Edges V | P ⊆ F ∧ F ⊆ P ∪ B ∧ (fromEdgeSet F).IsAcyclic ∧ sep F S}

private def free (S : Finset V) (i : V) :=
  {F ∈ pool P B S | avoids F S i}

private def tied (S : Finset V) (y i : V) :=
  {F ∈ pool P B S | (fromEdgeSet F).Reachable i y}

private noncomputable def ports (i : V) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun e =>
    s(e.1,e.2) ∈ B ∧ (fromEdgeSet P).Reachable i e.1 ∧ ¬ (fromEdgeSet P).Reachable i e.2

omit [Fintype V] [DecidableEq V] in
lemma sep.mono {F H : Edges V} {S T : Finset V}
    (h : sep F S) (hF : H ⊆ F) (ht : T ⊆ S) : sep H T :=
  fun _ hx _ hy m => h _ (ht hx) _ (ht hy) (m.mono (fromEdgeSet_mono hF))

omit [Fintype V] in
lemma poolInsert (S : Finset V) (i : V) (hi : i ∉ S) :
    pool P B (insert i S) = free P B S i := by
  ext F
  constructor
  · rintro ⟨h,k,a,t⟩
    refine ⟨⟨h,k,a,t.mono (Set.Subset.rfl) (Finset.subset_insert _ _)⟩,?_⟩
    intro x hx r
    have e := t i (by simp) x (Finset.mem_insert_of_mem hx) r
    exact hi (e.symm ▸ hx)
  · rintro ⟨⟨h,k,a,t⟩,av⟩
    refine ⟨h,k,a,?_⟩
    intro x hx y hy r
    rcases Finset.mem_insert.mp hx with rfl|hx1 <;> rcases Finset.mem_insert.mp hy with rfl|hy1
    · rfl
    · exact (av _ hy1 r).elim
    · exact (av _ hx1 r.symm).elim
    · exact t _ hx1 _ hy1 r

omit [DecidableEq V] in
lemma cardParts (S : Finset V) (i : V) :
    ((pool P B S).ncard : ℤ) = (free P B S i).ncard +
      ∑ y ∈ S, ((tied P B S y i).ncard : ℤ) := by
  let T := {F ∈ pool P B S | ¬ avoids F S i}
  have d : Disjoint (free P B S i) T := Set.disjoint_left.mpr fun _ h k => k.2 h.2
  have u : pool P B S = free P B S i ∪ T := by
    ext F
    simp only [T,free,Set.mem_union,Set.mem_ofPred_eq]
    tauto
  have ch : (T.ncard : ℤ) = ∑ y ∈ S, ((tied P B S y i).ncard : ℤ) := by
    apply countParts S T (fun y => tied P B S y i) (fun _ F => F)
    · exact fun y hy _ h => ⟨h.1,fun av => av y hy h.2⟩
    · intro x hx F h y hy H k e
      subst H
      exact ⟨h.1.2.2.2 _ hx _ hy (h.2.symm.trans k.2),rfl⟩
    · rintro F ⟨h,av⟩
      unfold avoids at av
      push Not at av
      obtain ⟨y,hy,r⟩ := av
      exact ⟨y,hy,F,⟨h,r⟩,rfl⟩
  rw [u,Set.ncard_union_eq d,Nat.cast_add,ch]

omit [DecidableEq V] in
lemma pinAvoid (S : Finset V) (i : V) (h : 0 < ((free P B S i).ncard : ℤ)) :
    avoids P S i := by
  obtain ⟨F,hF⟩ := (Set.ncard_pos (Set.toFinite (free P B S i))).mp (by exact_mod_cast h)
  exact fun x hx r => hF.2 x hx (r.mono (fromEdgeSet_mono hF.1.1))

lemma forcedPin (S : Finset V) (j y i : V) (hy : y ∈ S)
    (h : ((free P B (insert j S) i).ncard : ℤ) = 0) :
    ((tied P B (insert j S) y i).ncard : ℤ) = 0 ∨
      ((tied P B S y i).ncard : ℤ) = (pool P B S).ncard := by
  by_cases empty : tied P B (insert j S) y i = ∅
  · left; simp [empty]
  obtain ⟨F,hF⟩ := Set.nonempty_iff_ne_empty.mpr empty
  have h0 := (Set.ncard_eq_zero (Set.toFinite _)).mp (Int.ofNat_eq_zero.mp h)
  have na : ¬ avoids P (insert j S) i := by
    intro a
    have mem : P ∈ free P B (insert j S) i :=
      ⟨⟨Set.Subset.rfl,Set.subset_union_left,hF.1.2.2.1.anti (fromEdgeSet_mono hF.1.1),
        hF.1.2.2.2.mono hF.1.1 (Finset.Subset.refl _)⟩,a⟩
    rw [h0] at mem
    exact mem
  unfold avoids at na
  push Not at na
  obtain ⟨x,hx,r⟩ := na
  have eq := hF.1.2.2.2 x hx y (Finset.mem_insert_of_mem hy)
    ((r.mono (fromEdgeSet_mono hF.1.1)).symm.trans hF.2)
  subst x
  have equal : tied P B S y i = pool P B S := by
    ext H
    exact ⟨fun h => h.1,fun h => ⟨h,r.mono (fromEdgeSet_mono h.1)⟩⟩
  right
  rw [equal]

end ForestRoots

-- === RootCut.lean ===

/- The two reachability helpers are adapted from UFResponse and UFJoining
in the earlier uniform-forests supplement of 28 December 2026. -/
namespace ForestRoots
open SimpleGraph
variable {V : Type}
theorem insert_iff (T : Set (Sym2 V)) (a b : V)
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

lemma reachAdd (T : Edges V) (u v x y : V) (hne : u ≠ v) :
    (fromEdgeSet (insert s(u,v) T)).Reachable x y ↔
      (fromEdgeSet T).Reachable x y ∨
      (fromEdgeSet T).Reachable x u ∧ (fromEdgeSet T).Reachable v y ∨
      (fromEdgeSet T).Reachable x v ∧ (fromEdgeSet T).Reachable u y := by
  rw [show insert s(u,v) T = T ∪ {s(u,v)} by ext; simp [or_comm],fromEdgeSet_union]
  exact via_new_edge _ u v x y hne

private def outside (P F : Edges V) (i : V) :=
  {g ∈ F | ∀ x ∈ g, ¬ (fromEdgeSet P).Reachable i x}

variable [Fintype V] [DecidableEq V] {P B : Edges V} {S : Finset V} {i y : V}

lemma portMem {e : V × V} : e ∈ ports P B i ↔
    s(e.1,e.2) ∈ B ∧ (fromEdgeSet P).Reachable i e.1 ∧ ¬(fromEdgeSet P).Reachable i e.2 := by
  classical
  simp [ports]

lemma portProps {e : V × V} (he : e ∈ ports P B i) :
    e.1 ≠ e.2 ∧ s(e.1,e.2) ∉ P := by
  obtain ⟨_,h,k⟩ := portMem.mp he
  have hn : e.1 ≠ e.2 := fun eq => k (eq ▸ h)
  exact ⟨hn, fun g => k (h.trans (Adj.reachable ((fromEdgeSet_adj _).mpr ⟨g,hn⟩)))⟩

/-- Last exit from the pinned component. The remaining walk avoids
every vertex of that component. -/
lemma exitEdge {F : Edges V} (sub : F ⊆ P ∪ B) (h : (fromEdgeSet F).Reachable i y)
    (hy : ¬ (fromEdgeSet P).Reachable i y) :
    ∃ e ∈ ports P B i, s(e.1,e.2) ∈ F ∧ (fromEdgeSet (outside P F i)).Reachable e.2 y := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact (hy .rfl).elim
  | @tail u v _ huv ih =>
    obtain ⟨hg,hn⟩ := (fromEdgeSet_adj _).mp huv
    by_cases hu : (fromEdgeSet P).Reachable i u
    · have he : s(u,v) ∉ P := fun h => hy
        (hu.trans (Adj.reachable ((fromEdgeSet_adj _).mpr ⟨h,hn⟩)))
      exact ⟨(u,v),portMem.mpr ⟨(sub hg).resolve_left he,hu,hy⟩,hg,.rfl⟩
    · obtain ⟨e,he,hm,r⟩ := ih hu
      have edge : (fromEdgeSet (outside P F i)).Adj u v := by
        refine (fromEdgeSet_adj _).mpr ⟨⟨hg,?_⟩,hn⟩
        intro x hx
        rcases Sym2.mem_iff.mp hx with rfl|rfl
        · exact hu
        · exact hy
      exact ⟨e,he,hm,r.trans edge.reachable⟩

/-- A return from the same component on a second port would put the
new vertex in the old rooted tree even before the edge was inserted. -/
lemma uniqueExit {T F : Edges V} {e k : V × V}
    (he : e ∈ ports P B i) (hT : s(e.1,e.2) ∈ T)
    (hr : (fromEdgeSet (outside P T i)).Reachable e.2 y)
    (hk : k ∈ ports P B i) (hF : P ⊆ F) (hn : ¬(fromEdgeSet F).Reachable i y)
    (back : insert s(k.1,k.2) F = T) : e = k := by
  have out : outside P T i ⊆ F := by
    intro g hg
    have member := hg.1
    rw [← back] at member
    rcases Set.mem_insert_iff.mp member with rfl|h
    · exact (hg.2 k.1 (Sym2.mem_mk_left _ _) (portMem.mp hk).2.1).elim
    exact h
  rw [← back] at hT
  rcases Set.mem_insert_iff.mp hT with eq|inF
  · rcases Sym2.eq_iff.mp eq with ⟨h,j⟩|⟨h,_⟩
    · exact Prod.ext h j
    · exact ((portMem.mp hk).2.2 (h ▸ (portMem.mp he).2.1)).elim
  · have adj : (fromEdgeSet F).Adj e.1 e.2 :=
      (fromEdgeSet_adj _).mpr ⟨inF,(portProps he).1⟩
    exact (hn (((portMem.mp he).2.1.mono (fromEdgeSet_mono hF)).trans
      (adj.reachable.trans (hr.mono (fromEdgeSet_mono out))))).elim


lemma cutOut {T : Edges V} (hT : T ∈ tied P B S y i) (hy : y ∈ S)
    (h : 0 < ((free P B S i).ncard : ℤ)) :
    ∃ e ∈ ports P B i, ∃ F ∈ tied P B (insert i S) y e.2, insert s(e.1,e.2) F = T := by
  have av := pinAvoid P B S i h
  have hi : i ∉ S := fun hi => av _ hi .rfl
  obtain ⟨e,he,hg,r⟩ := exitEdge hT.1.2.1 hT.2 (av _ hy)
  let F := T \ {s(e.1,e.2)}
  have sub : F ⊆ T := Set.sdiff_subset
  have hf : P ⊆ F := fun x hx => ⟨hT.1.1 hx,fun eq =>
    (portProps he).2 ((show x = s(e.1,e.2) from eq) ▸ hx)⟩
  have hout : outside P T i ⊆ F := by
    intro g hq
    refine ⟨hq.1,?_⟩
    intro eg
    have eq : g = s(e.1,e.2) := eg
    subst g
    exact hq.2 _ (Sym2.mem_mk_left _ _) (portMem.mp he).2.1
  have ry := r.mono (fromEdgeSet_mono hout)
  have back : insert s(e.1,e.2) F = T := by
    unfold F
    rw [Set.insert_sdiff_singleton,Set.insert_eq_of_mem hg]
  have gap : ¬ (fromEdgeSet F).Reachable e.1 e.2 := by
    have ac := hT.1.2.2.1
    rw [← back] at ac
    exact ((insert_iff F _ _ (portProps he).1 (fun a => a.2 rfl)).mp ac).2
  refine ⟨e,he,F,⟨?_,ry⟩,back⟩
  rw [poolInsert _ _ _ _ hi]
  refine ⟨⟨hf,sub.trans hT.1.2.1,hT.1.2.2.1.anti (fromEdgeSet_mono sub),
    hT.1.2.2.2.mono sub (Finset.Subset.refl _)⟩,?_⟩
  intro x hx rx
  have eq := hT.1.2.2.2 x hx y hy
    ((rx.mono (fromEdgeSet_mono sub)).symm.trans hT.2)
  subst x
  exact gap (((portMem.mp he).2.1.mono (fromEdgeSet_mono hf)).symm.trans (rx.trans ry.symm))

end ForestRoots

-- === RootStep.lean ===

namespace ForestRoots
open SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V]
    {P B : Edges V} {S : Finset V} {i y : V}

lemma portSeparated {F : Edges V} {e : V × V} (he : e ∈ ports P B i)
    (hy : y ∈ S) (hi : i ∉ S) (hf : F ∈ tied P B (insert i S) y e.2) :
    ¬ (fromEdgeSet F).Reachable e.1 e.2 := by
  have h := hf.1
  rw [poolInsert _ _ _ _ hi] at h
  exact fun r => h.2 y hy
    (((portMem.mp he).2.1.mono (fromEdgeSet_mono h.1.1)).trans (r.trans hf.2))

lemma portMissing {F : Edges V} {e : V × V} (he : e ∈ ports P B i)
    (hy : y ∈ S) (hi : i ∉ S) (hf : F ∈ tied P B (insert i S) y e.2) :
    s(e.1,e.2) ∉ F := fun hg => portSeparated he hy hi hf
      (Adj.reachable ((fromEdgeSet_adj _).mpr ⟨hg,(portProps he).1⟩))

lemma putBack {F : Edges V} {e : V × V} (he : e ∈ ports P B i)
    (hy : y ∈ S) (hi : i ∉ S) (hf : F ∈ tied P B (insert i S) y e.2) :
    insert s(e.1,e.2) F ∈ tied P B S y i := by
  have hp := hf.1
  rw [poolInsert _ _ _ _ hi] at hp
  have hu := (portMem.mp he).2.1.mono (fromEdgeSet_mono hp.1.1)
  have hn := (portProps he).1
  refine ⟨⟨hp.1.1.trans (Set.subset_insert _ _),
      Set.insert_subset (Or.inr (portMem.mp he).1) hp.1.2.1,
      (insert_iff _ _ _ hn (portMissing he hy hi hf)).mpr
        ⟨hp.1.2.2.1,portSeparated he hy hi hf⟩,?_⟩,
      (reachAdd _ _ _ _ _ hn).mpr (Or.inr (Or.inl ⟨hu,hf.2⟩))⟩
  intro x hx z hz r
  rcases (reachAdd _ _ _ _ _ hn).mp r with h | ⟨h,_⟩ | ⟨_,h⟩
  · exact hp.1.2.2.2 _ hx _ hz h
  · exact (hp.2 x hx (hu.trans h.symm)).elim
  · exact (hp.2 z hz (hu.trans h)).elim

lemma countExits (hy : y ∈ S) (h : 0 < ((free P B S i).ncard : ℤ)) :
    ((tied P B S y i).ncard : ℤ) =
    ∑ e ∈ ports P B i, ((tied P B (insert i S) y e.2).ncard : ℤ) := by
  have av := pinAvoid P B S i h
  have hi : i ∉ S := fun hm => av i hm .rfl
  apply countParts (ports P B i) (tied P B S y i)
    (fun e => tied P B (insert i S) y e.2) (fun e F => insert s(e.1,e.2) F)
  · exact fun _ he _ hf => putBack he hy hi hf
  · intro e he F hf k hk H hh eq
    have ht := putBack he hy hi hf
    obtain ⟨p,hp,mem,out⟩ := exitEdge ht.1.2.1 ht.2 (av y hy)
    have bf := hf.1
    have bh := hh.1
    rw [poolInsert _ _ _ _ hi] at bf bh
    have ep := uniqueExit hp mem out he bf.1.1 (bf.2 y hy) rfl
    have kp := uniqueExit hp mem out hk bh.1.1 (bh.2 y hy) eq.symm
    have ek := ep.symm.trans kp
    clear kp
    subst k
    have h1 := portMissing he hy hi hf
    have h2 := portMissing he hy hi hh
    refine ⟨rfl,?_⟩
    ext g
    by_cases hg : g = s(e.1,e.2)
    · simp [hg,h1,h2]
    have hg' : g ∈ insert s(e.1,e.2) F ↔ g ∈ insert s(e.1,e.2) H := by rw [eq]
    simpa [hg] using hg'
  · exact fun _ ht => cutOut ht hy h

private noncomputable def data (P B : Edges V) : Recursion V where
  Z S := (pool P B S).ncard
  A S i := (free P B S i).ncard
  M S y i := (tied P B S y i).ncard
  L := ports P B
  nonneg _ := Int.natCast_nonneg _
  extend S i := by
    apply Int.ofNat_le.mpr
    refine Set.ncard_le_ncard ?_
    exact fun F h => ⟨h.1,h.2.1,h.2.2.1,
      h.2.2.2.mono (Set.Subset.rfl) (Finset.subset_insert i S)⟩
  bounds S i := ⟨Int.natCast_nonneg _,Int.ofNat_le.mpr
    (Set.ncard_le_ncard (show free P B S i ⊆ pool P B S from fun _ h => h.1))⟩
  fresh S i hi := by rw [poolInsert _ _ _ _ hi]
  old S i hi := by
    have h : free P B S i = ∅ :=
      Set.eq_empty_of_forall_notMem (fun _ k => k.2 i hi .rfl)
    simp [h]
  part := cardParts P B
  weight S y i := ⟨Int.natCast_nonneg _,Int.ofNat_le.mpr
    (Set.ncard_le_ncard (show tied P B S y i ⊆ pool P B S from fun _ h => h.1))⟩
  forced := forcedPin P B
  step _ _ _ hy hh := countExits hy hh

theorem rootComparison (P B : Edges V) (S : Finset V) (j : V) (hj : j ∉ S) :
    (∀ i, (pool P B S).ncard * (free P B (insert j S) i).ncard ≤
      (pool P B (insert j S)).ncard * (free P B S i).ncard) ∧
    (∀ y ∈ S, ∀ i, (pool P B S).ncard * (tied P B (insert j S) y i).ncard ≤
      (pool P B (insert j S)).ncard * (tied P B S y i).ncard) := by
  have c := (data P B).compare S j hj
  simp only [data] at c
  exact_mod_cast c

end ForestRoots

-- === RootPair.lean ===

namespace ForestRoots
open SimpleGraph
variable {V : Type}

/-- Count background choices by adjoining the fixed edges. -/
lemma forestCount (P B T : Edges V) (hd : Disjoint P B) (X : Set (Edges V))
    (eq : ∀ F : Edges V, P ⊆ F → F ⊆ P ∪ B →
      ((fromEdgeSet (T ∪ F)).IsAcyclic ↔ F ∈ X))
    (sub : ∀ F ∈ X, P ⊆ F ∧ F ⊆ P ∪ B) :
    {F : Edges V | F ⊆ B ∧ (fromEdgeSet (T ∪ P ∪ F)).IsAcyclic}.ncard = X.ncard := by
  apply Set.ncard_congr (fun F _ => P ∪ F)
  · intro F hF
    apply (eq _ Set.subset_union_left (Set.union_subset_union_right _ hF.1)).mp
    rw [← Set.union_assoc]
    exact hF.2
  · intro F H hF hH h
    ext x
    by_cases hx : x ∈ P
    · exact iff_of_false (fun k => Set.disjoint_left.mp hd hx (hF.1 k))
        (fun k => Set.disjoint_left.mp hd hx (hH.1 k))
    have : x ∈ P ∪ F ↔ x ∈ P ∪ H := by rw [h]
    simpa [hx] using this
  · intro F hF
    obtain ⟨hp,hb⟩ := sub F hF
    have u : P ∪ (F \ P) = F := Set.union_sdiff_cancel hp
    refine ⟨F \ P,⟨fun _ h => (hb h.1).resolve_left h.2,?_⟩,u⟩
    rw [Set.union_assoc,u]
    exact (eq F hp hb).mpr hF

lemma singleSep (F : Edges V) (z : V) : sep F {z} := by
  intro x hx y hy _
  exact (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm

lemma avOne (F : Edges V) (z i : V) :
    avoids F {z} i ↔ ¬ (fromEdgeSet F).Reachable z i := by
  simp only [avoids,Finset.mem_singleton,forall_eq]
  exact not_congr reachable_comm

lemma extendOne (F : Edges V) (z x i : V)
    (hx : (fromEdgeSet F).Reachable x z) (hne : x ≠ i) (hm : s(x,i) ∉ F) :
    (fromEdgeSet (insert s(x,i) F)).IsAcyclic ↔
      (fromEdgeSet F).IsAcyclic ∧ avoids F {z} i := by
  rw [insert_iff F x i hne hm,avOne]
  exact and_congr_right fun _ => not_congr
    ⟨fun h => hx.symm.trans h,fun h => hx.trans h⟩

variable [DecidableEq V]
lemma avoidsAfter (F : Edges V) (z x i j : V)
    (hx : (fromEdgeSet F).Reachable x z) (hne : z ≠ j) :
    ¬ (fromEdgeSet (insert s(z,j) F)).Reachable x i ↔ avoids F (insert j {z}) i := by
  rw [reachAdd _ _ _ _ _ hne]
  constructor
  · intro h w hw r
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact h (Or.inr (Or.inl ⟨hx,r.symm⟩))
    · obtain rfl := Finset.mem_singleton.mp hw
      exact h (Or.inl (hx.trans r.symm))
  · intro h r
    rcases r with r|⟨_,r⟩|⟨_,r⟩
    · exact h z (by simp) (r.symm.trans hx)
    · exact h j (by simp) r.symm
    · exact h z (by simp) r.symm

variable [Fintype V]
/-- Both marked edges have an end in the same pinned tree. This also
covers equal ends, different parallel labels after pinning, and zero counts. -/
theorem incident (P B : Edges V) (x i z j : V) (hd : Disjoint P B)
    (hi : x ≠ i) (hj : z ≠ j) (h : s(x,i) ≠ s(z,j))
    (he : s(x,i) ∉ P ∪ B) (hf : s(z,j) ∉ P ∪ B)
    (hx : (fromEdgeSet P).Reachable x z) :
    let Z := fun Q : Edges V =>
      {F : Edges V | F ⊆ B ∧ (fromEdgeSet (Q ∪ F)).IsAcyclic}.ncard
    Z P * Z (insert s(x,i) (insert s(z,j) P)) ≤ Z (insert s(x,i) P) * Z (insert s(z,j) P) := by
  let Z := fun Q : Edges V =>
      {F : Edges V | F ⊆ B ∧ (fromEdgeSet (Q ∪ F)).IsAcyclic}.ncard
  have jm : j ∉ ({z} : Finset V) := by simp [hj.symm]
  have n : Z P = (pool P B {z}).ncard := by
    have t := forestCount P B ∅ hd (pool P B {z}) (by
      intro F hp hb
      rw [Set.empty_union]
      exact ⟨fun g => ⟨hp,hb,g,singleSep _ _⟩,fun g => g.2.2.1⟩)
      (fun _ g => ⟨g.1,g.2.1⟩)
    rw [Set.empty_union] at t
    exact t
  have first (u v : V) (hn : u ≠ v) (nm : s(u,v) ∉ P ∪ B)
      (r : (fromEdgeSet P).Reachable u z) :
      Z (insert s(u,v) P) = (free P B {z} v).ncard := by
    have t := forestCount P B {s(u,v)} hd (free P B {z} v) (by
      intro F hp hb
      rw [Set.singleton_union, extendOne F z u v (r.mono (fromEdgeSet_mono hp)) hn
        (fun g => nm (hb g))]
      exact ⟨fun g => ⟨⟨hp,hb,g.1,singleSep _ _⟩,g.2⟩,fun g => ⟨g.1.2.2.1,g.2⟩⟩)
      (fun _ g => ⟨g.1.1,g.1.2.1⟩)
    rw [Set.singleton_union] at t
    exact t
  have pair : Z (insert s(x,i) (insert s(z,j) P)) =
      (free P B (insert j {z}) i).ncard := by
    have t := forestCount P B {s(x,i),s(z,j)} hd (free P B (insert j {z}) i) (by
      intro F hp hb
      have hn : s(x,i) ∉ insert s(z,j) F :=
        fun a => he (hb ((Set.mem_insert_iff.mp a).resolve_left h))
      rw [Set.insert_union, Set.singleton_union,insert_iff _ _ _ hi hn,
        avoidsAfter F z x i j (hx.mono (fromEdgeSet_mono hp)) hj,
        extendOne F z z j .rfl hj (fun k => hf (hb k))]
      change _ ↔ F ∈ pool P B (insert j {z}) ∧ avoids F (insert j {z}) i
      rw [poolInsert _ _ _ _ jm]
      exact ⟨fun g => ⟨⟨⟨hp,hb,g.1.1,singleSep _ _⟩,g.1.2⟩,g.2⟩,
        fun g => ⟨⟨g.1.1.2.2.1,g.1.2⟩,g.2⟩⟩)
      (fun _ g => ⟨g.1.1,g.1.2.1⟩)
    rw [Set.insert_union,Set.singleton_union] at t
    exact t
  change Z P * Z _ ≤ Z _ * Z _
  rw [n,pair,first x i hi he hx, first z j hj hf .rfl,mul_comm (free P B {z} i).ncard]
  have k := (rootComparison P B {z} j jm).1 i
  rw [poolInsert _ _ _ _ jm] at k
  exact k

end ForestRoots

-- === Pivot.lean ===

/-
# A three-edge exchange in the unmarked graph

A forced set and the edge labels are kept throughout.
The proof uses graphic independence directly.
Liuning Peng, assisted by OpenAI Codex (GPT-6).
-/

namespace ForestPivot
open SimpleGraph ForestRoots

variable {V : Type}
private def ok (F : Edges V) := (fromEdgeSet F).IsAcyclic

lemma down {E F : Edges V} (h : ok F) (hs : E ⊆ F) : ok E :=
  SimpleGraph.IsAcyclic.anti (fromEdgeSet_mono hs) h

/-- If e,f can both be added and g can be added, one of e,f can
still be added after g. -/
lemma exchange {G : SimpleGraph V} {F : Edges V} {e f g : Sym2 V}
    (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (hg : g ∈ G.edgeSet)
    (hne : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    (em : e ∉ F) (fm : f ∉ F) (gm : g ∉ F)
    (pair : ok (insert e (insert f F))) (single : ok (insert g F)) :
    ok (insert e (insert g F)) ∨ ok (insert f (insert g F)) := by
  induction e using Sym2.ind with | _ a b =>
  induction f using Sym2.ind with | _ c d =>
  induction g using Sym2.ind with | _ x y =>
  have hab := (G.mem_edgeSet.mp he).ne
  have hcd := (G.mem_edgeSet.mp hf).ne
  have hxy := (G.mem_edgeSet.mp hg).ne
  have miss : s(a,b) ∉ insert s(c,d) F := by simp [hne,em]
  have sep := ((insert_iff F x y hxy gm).mp single).2
  have ep := (insert_iff _ a b hab miss).mp pair
  have ac : ok (insert s(a,b) F) := down pair
    (Set.insert_subset_insert (Set.subset_insert _ _))
  by_cases eg : ok (insert s(a,b) (insert s(x,y) F))
  · exact Or.inl eg
  rw [Set.insert_comm] at eg
  have r : (fromEdgeSet (insert s(a,b) F)).Reachable x y := by
    by_contra h
    exact eg ((insert_iff _ x y hxy (by simp [heg.symm,gm])).mpr ⟨ac,h⟩)
  right
  rw [Set.insert_comm]
  refine (insert_iff _ x y hxy (by simp [hfg.symm,gm])).mpr ⟨ep.1,?_⟩
  intro t
  have lift {u v : V} (p : (fromEdgeSet F).Reachable u v) :
      (fromEdgeSet (insert s(c,d) F)).Reachable u v :=
    p.mono (fromEdgeSet_mono (Set.subset_insert _ _))
  rcases (reachAdd _ _ _ _ _ hab).mp r with h|⟨h,k⟩|⟨h,k⟩
  · exact sep h
  · exact ep.2 ((lift h).symm.trans (t.trans (lift k).symm))
  · exact ep.2 ((lift k).trans (t.symm.trans (lift h)))

private def choices (P B : Edges V) := {F : Edges V | F ⊆ B ∧ ok (P ∪ F)}
private noncomputable def Z (P B : Edges V) : ℤ := (choices P B).ncard

variable [Fintype V] {G : SimpleGraph V} {P C : Edges V} {e f g : Sym2 V}

omit [Fintype V] in
lemma shrink {P Q C : Edges V} (hp : P ⊆ Q) :
    choices Q C ⊆ choices P C :=
  fun _ h => ⟨h.1,down h.2 (Set.union_subset_union_left _ hp)⟩

lemma switchCount (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (hg : g ∈ G.edgeSet)
    (hne : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    (em : e ∉ P ∪ C) (fm : f ∉ P ∪ C) (gm : g ∉ P ∪ C) :
    Z (insert e (insert f P)) C + Z (insert e (insert f (insert g P))) C + Z (insert g P) C
    ≤ Z P C + Z (insert e (insert g P)) C + Z (insert f (insert g P)) C := by
  let A := choices (insert e (insert f P)) C
  let B := choices (insert g P) C
  let D := choices (insert e (insert g P)) C
  let E := choices (insert f (insert g P)) C
  let T := choices (insert e (insert f (insert g P))) C
  have u : A ∪ B ⊆ choices P C := Set.union_subset
    (shrink ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))
    (shrink (Set.subset_insert _ _))
  have v : A ∩ B ⊆ D ∪ E := by
    intro F h
    have s : P ∪ F ⊆ P ∪ C := Set.union_subset_union_right _ h.1.1
    have ha := h.1.2
    have hb := h.2.2
    rw [Set.insert_union,Set.insert_union] at ha
    rw [Set.insert_union] at hb
    rcases exchange he hf hg hne heg hfg (fun t => em (s t))
        (fun t => fm (s t)) (fun t => gm (s t)) ha hb with k|k
    · exact Or.inl ⟨h.1.1, by rwa [Set.insert_union,Set.insert_union]⟩
    · exact Or.inr ⟨h.1.1, by rwa [Set.insert_union,Set.insert_union]⟩
  have w : T ⊆ D ∩ E := Set.subset_inter
    (shrink (Set.insert_subset_insert (Set.subset_insert _ _)))
    (shrink (Set.subset_insert _ _))
  change (A.ncard : ℤ) + T.ncard + B.ncard ≤ (choices P C).ncard + (D.ncard : ℤ) + E.ncard
  have ab := Set.ncard_union_add_ncard_inter A B
  have de := Set.ncard_union_add_ncard_inter D E
  have u' := Set.ncard_le_ncard u
  have v' := Set.ncard_le_ncard v
  have w' := Set.ncard_le_ncard w
  omega

lemma span {P C : Edges V} (hp : ok P) :
    ∃ F ∈ choices P C, ∀ x y : V, (fromEdgeSet (P ∪ C)).Reachable x y →
      (fromEdgeSet (P ∪ F)).Reachable x y := by
  have ne : (choices P C).Nonempty :=
    ⟨∅,Set.empty_subset _,by simpa using hp⟩
  obtain ⟨F,hF,hmax⟩ := (Set.toFinite _).exists_maximal ne
  refine ⟨F,hF,?_⟩
  intro x y r
  rw [reachable_iff_reflTransGen] at r
  induction r with
  | refl => exact .rfl
  | @tail u v _ h ih =>
    apply ih.trans
    obtain ⟨hg,hn⟩ := (fromEdgeSet_adj _).mp h
    by_cases hm : s(u,v) ∈ P ∪ F
    · exact Adj.reachable ((fromEdgeSet_adj _).mpr ⟨hm,hn⟩)
    by_contra hbad
    have hC : s(u,v) ∈ C := hg.resolve_left (fun z => hm (Or.inl z))
    have hx : insert s(u,v) F ∈ choices P C := by
      refine ⟨Set.insert_subset hC hF.1,?_⟩
      rw [show P ∪ insert s(u,v) F = insert s(u,v) (P ∪ F) by ext; simp]
      exact (insert_iff _ _ _ hn hm).mpr ⟨hF.2,hbad⟩
    exact hm (Or.inr (hmax hx (Set.subset_insert _ _) (Set.mem_insert _ _)))

end ForestPivot

-- === PivotCut.lean ===

namespace ForestPivot
open SimpleGraph ForestRoots

variable {V : Type} [Fintype V] {G : SimpleGraph V} {P C : Edges V} {e f g : Sym2 V}

lemma zeroLoss {x y : V} (hne : x ≠ y) (hm : s(x,y) ∉ P ∪ C)
    (hn : 0 < Z P C) :
    Z (insert s(x,y) P) C = Z P C ↔ ¬ (fromEdgeSet (P ∪ C)).Reachable x y := by
  have sub := shrink (C := C) (Set.subset_insert s(x,y) P)
  constructor
  · intro eq r
    have same := Set.eq_of_subset_of_ncard_le sub (by
      unfold Z at eq
      exact (Nat.cast_inj.mp eq).symm.le)
    obtain ⟨T,hT⟩ := (Set.ncard_pos (Set.toFinite (choices P C))).mp (by
      unfold Z at hn
      exact_mod_cast hn)
    have hp : ok P := down hT.2 Set.subset_union_left
    obtain ⟨F,hF,hs⟩ := span (C := C) hp
    have h : F ∈ choices (insert s(x,y) P) C := same.symm ▸ hF
    have he := h.2
    rw [Set.insert_union] at he
    have miss : s(x,y) ∉ P ∪ F := fun k => hm (Set.union_subset_union_right P hF.1 k)
    exact ((insert_iff _ _ _ hne miss).mp he).2 (hs x y r)
  · intro nr
    have back : choices P C ⊆ choices (insert s(x,y) P) C := by
      intro F hF
      have t : P ∪ F ⊆ P ∪ C := Set.union_subset_union_right _ hF.1
      refine ⟨hF.1,?_⟩
      rw [Set.insert_union]
      exact (insert_iff _ _ _ hne (fun k => hm (t k))).mpr
        ⟨hF.2,fun r => nr (r.mono (fromEdgeSet_mono t))⟩
    unfold Z
    rw [Set.Subset.antisymm sub back]

/-- If g is freely insertable, losing any e-choices to g forces e
itself to be freely insertable when g is absent. -/
lemma transfer (he : e ∈ G.edgeSet) (hg : g ∈ G.edgeSet)
    (heg : e ≠ g) (em : e ∉ P ∪ C) (gm : g ∉ P ∪ C)
    (hr : 0 < Z (insert g P) C) (eq : Z (insert g P) C = Z P C)
    (loss : Z (insert e (insert g P)) C < Z (insert e P) C) :
    Z (insert e P) C = Z P C := by
  induction e using Sym2.ind with | _ a b =>
  induction g using Sym2.ind with | _ x y =>
  have ih := zeroLoss (G.mem_edgeSet.mp hg).ne gm (hr.trans_eq eq)
  have h := ih.mp eq
  apply (zeroLoss (G.mem_edgeSet.mp he).ne em (hr.trans_eq eq)).mpr
  intro r
  have sub := shrink (C := C)
    (Set.insert_subset_insert (a := s(a,b)) (Set.subset_insert s(x,y) P))
  have rev : choices (insert s(a,b) P) C ⊆ choices (insert s(a,b) (insert s(x,y) P)) C := by
    intro F hF
    have hc := hF.2
    rw [Set.insert_union] at hc
    have mono : P ∪ F ⊆ P ∪ C := Set.union_subset_union_right _ hF.1
    have extend {u v : V} (q : (fromEdgeSet (P ∪ F)).Reachable u v) :=
      q.mono (fromEdgeSet_mono mono)
    have cut : ¬ (fromEdgeSet (insert s(a,b) (P ∪ F))).Reachable x y := by
      intro q
      apply h
      rcases (reachAdd _ _ _ _ _ (G.mem_edgeSet.mp he).ne).mp q with k|⟨k,l⟩|⟨k,l⟩
      · exact extend k
      · exact (extend k).trans (r.trans (extend l))
      · exact (extend k).trans (r.symm.trans (extend l))
    have miss : s(x,y) ∉ insert s(a,b) (P ∪ F) := fun k =>
      gm (mono ((Set.mem_insert_iff.mp k).resolve_left heg.symm))
    refine ⟨hF.1,?_⟩
    rw [Set.insert_union,Set.insert_union,Set.insert_comm]
    exact (insert_iff _ _ _ (G.mem_edgeSet.mp hg).ne miss).mpr ⟨hc,cut⟩
  unfold Z at loss
  rw [Set.Subset.antisymm sub rev] at loss
  exact (lt_irrefl _ loss)

/-- When deletion of g disconnects each mark, the sign comes with
a product of two nonnegative losses as a lower bound. -/
lemma bridgeBound (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (hg : g ∈ G.edgeSet)
    (hne : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    (em : e ∉ P ∪ C) (fm : f ∉ P ∪ C) (gm : g ∉ P ∪ C)
    (hr : 0 < Z (insert g P) C) (eq : Z (insert g P) C = Z P C)
    (lossE : Z (insert e (insert g P)) C < Z (insert e P) C)
    (lossF : Z (insert f (insert g P)) C < Z (insert f P) C) :
    let r := Z (insert g P) C
    let s := Z (insert e (insert g P)) C
    let t := Z (insert f (insert g P)) C
    let n := Z P C + r
    let a := Z (insert e P) C + s
    let b := Z (insert f P) C + t
    let u := Z (insert e (insert f P)) C + Z (insert e (insert f (insert g P))) C
    (r-s)*(r-t) ≤ a*b - n*u := by
  dsimp only
  rw [transfer he hg heg em gm hr eq lossE,transfer hf hg hfg fm gm hr eq lossF,← eq]
  have k := switchCount he hf hg hne heg hfg em fm gm
  rw [← eq] at k
  linarith only [mul_le_mul_of_nonneg_left k hr.le]

end ForestPivot

-- === PivotSign.lean ===
namespace ForestPivot
open SimpleGraph ForestRoots
open OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1_H2_R1

variable {V : Type} [Fintype V] {G : SimpleGraph V} {P B : Edges V} {e f g : Sym2 V}

lemma splitPivot (P B : Edges V) (i j g : Sym2 V) (hg : g ∈ B) :
    let C := B \ {g}
    Z P B = Z P C + Z (insert g P) C ∧
    Z (insert i P) B = Z (insert i P) C + Z (insert i (insert g P)) C ∧
    Z (insert j P) B = Z (insert j P) C + Z (insert j (insert g P)) C ∧
    Z (insert i (insert j P)) B =
      Z (insert i (insert j P)) C + Z (insert i (insert j (insert g P))) C := by
  have hi := splitCount (insert i P) B g hg
  have hj := splitCount (insert j P) B g hg
  have hk := splitCount (insert i (insert j P)) B g hg
  dsimp only at hi hj hk
  rw [Set.insert_comm g i] at hi hk
  rw [Set.insert_comm g j] at hj hk
  exact ⟨splitCount P B g hg,hi,hj,hk⟩

lemma strictPivot (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (hB : B ⊆ G.edgeSet)
    (hne : e ≠ f) (hd : Disjoint P B)
    (em : e ∉ P ∪ B) (fm : f ∉ P ∪ B) (hg : g ∈ B) :
    let n := Z P B
    let a := Z (insert e P) B
    let b := Z (insert f P) B
    let u := Z (insert e (insert f P)) B
    let C := B \ {g}
    let r := Z (insert g P) C
    let s := Z (insert e (insert g P)) C
    let t := Z (insert f (insert g P)) C
    a*b < n*u → 0 < r → 2*r ≤ n → 0 < a*r-n*s → 0 < b*r-n*t →
    2*r < n ∧ u+2*r ≤ n+s+t ∧ (n-a)*(n-b) < n*((n-r-(a-s))+(n-r-(b-t))) := by
  let C := B \ {g}
  have sub : P ∪ C ⊆ P ∪ B := Set.union_subset_union_right _ Set.sdiff_subset
  have heg : e ≠ g := fun h => em (Or.inr (h.symm ▸ hg))
  have hfg : f ≠ g := fun h => fm (Or.inr (h.symm ▸ hg))
  have ec : e ∉ P ∪ C := fun t => em (sub t)
  have fc : f ∉ P ∪ C := fun t => fm (sub t)
  have gc : g ∉ P ∪ C := fun t => t.elim (fun k => Set.disjoint_left.mp hd k hg)
    (fun k => k.2 rfl)
  obtain ⟨sn,sa,sb,su⟩ := splitPivot P B e f g hg
  let n := Z P B
  let a := Z (insert e P) B
  let b := Z (insert f P) B
  let u := Z (insert e (insert f P)) B
  let r := Z (insert g P) C
  let s := Z (insert e (insert g P)) C
  let t := Z (insert f (insert g P)) C
  dsimp only
  intro fail hr hr2 hx hy
  change a*b < n*u at fail
  change 0 < r at hr
  change 2*r ≤ n at hr2
  change 0 < a*r-n*s at hx
  change 0 < b*r-n*t at hy
  change n = Z P C + r at sn
  change a = Z (insert e P) C + s at sa
  change b = Z (insert f P) C + t at sb
  have triangle : u+2*r ≤ n+s+t := by
    have l := switchCount he hf (hB hg) hne heg hfg ec fc gc
    unfold u r s t
    rw [su,sn]
    unfold C at *
    linarith only [l]
  have nn : 0 ≤ n := Int.natCast_nonneg _
  refine ⟨?_,triangle,?_⟩
  · by_contra! q
    change n ≤ 2*r at q
    have eq : r = Z P C := by linarith only [sn,hr2,q]
    have le : s < Z (insert e P) C := by
      apply lt_of_mul_lt_mul_right _ hr.le
      rw [sa,le_antisymm q hr2] at hx
      linarith only [hx]
    have lf : t < Z (insert f P) C := by
      apply lt_of_mul_lt_mul_right _ hr.le
      rw [sb,le_antisymm q hr2] at hy
      linarith only [hy]
    have ep := transfer he (hB hg) heg ec gc hr eq le
    have fp := transfer hf (hB hg) hfg fc gc hr eq lf
    have ss : 0 < r-s := sub_pos.mpr (le.trans_eq (ep.trans eq.symm))
    have tt : 0 < r-t := sub_pos.mpr (lf.trans_eq (fp.trans eq.symm))
    have k := bridgeBound he hf (hB hg) hne heg hfg ec fc gc hr eq le lf
    dsimp only at k
    unfold u at fail
    rw [sn,sa,sb,su] at fail
    exact (not_le_of_gt fail) (sub_nonneg.mp ((mul_pos ss tt).le.trans k))
  · change (n-a)*(n-b) < n*((n-r-(a-s))+(n-r-(b-t)))
    linarith only [fail,mul_le_mul_of_nonneg_left triangle nn]

end ForestPivot

-- === PivotParallel.lean ===

namespace ForestPivot
open SimpleGraph ForestRoots

variable {V : Type} [Fintype V] {G : SimpleGraph V} {P C : Edges V} {e f g : Sym2 V}

lemma pinOK (P C : Edges V) (h : 0 < Z P C) : ok P := by
  obtain ⟨F,hF⟩ := (Set.ncard_pos (Set.toFinite (choices P C))).mp (by
    unfold Z at h
    exact_mod_cast h)
  exact down hF.2 Set.subset_union_left

lemma positive (P C : Edges V) (h : ok P) : 0 < Z P C := by
  have hp := (Set.ncard_pos (Set.toFinite (choices P C))).mpr
    ⟨∅,Set.empty_subset _,by simpa using h⟩
  unfold Z
  exact_mod_cast hp

omit [Fintype V] in
lemma interchangeable (he : e ∈ G.edgeSet) (hg : g ∈ G.edgeSet) (heg : e ≠ g)
    (em : e ∉ P) (gm : g ∉ P) (ho : ok (insert e P)) (hg0 : ok (insert g P))
    (no : ¬ok (insert e (insert g P))) (T : Edges V) (ht : P ⊆ T)
    (et : e ∉ T) (gt : g ∉ T) : ok (insert e T) ↔ ok (insert g T) := by
  induction e using Sym2.ind with | _ a b =>
  induction g using Sym2.ind with | _ x y =>
  have hn := (G.mem_edgeSet.mp he).ne
  have kn := (G.mem_edgeSet.mp hg).ne
  have r : (fromEdgeSet (insert s(x,y) P)).Reachable a b := by
    by_contra m
    exact no ((insert_iff _ _ _ hn (by simp [heg,em])).mpr ⟨hg0,m⟩)
  have linked := ((insert_iff _ _ _ hn em).mp ho).2
  unfold ok
  rw [insert_iff _ _ _ hn et,insert_iff _ _ _ kn gt]
  apply and_congr_right
  intro _
  apply not_congr
  rcases (reachAdd _ _ _ _ _ kn).mp r with k|⟨k,l⟩|⟨k,l⟩
  · exact (linked k).elim
  · have u := k.mono (fromEdgeSet_mono ht)
    have v := l.mono (fromEdgeSet_mono ht)
    exact ⟨fun z => u.symm.trans (z.trans v.symm),fun z => u.trans (z.trans v)⟩
  · have u := k.mono (fromEdgeSet_mono ht)
    have v := l.mono (fromEdgeSet_mono ht)
    exact ⟨fun z => v.trans (z.symm.trans u),fun z => u.trans (z.symm.trans v)⟩

lemma noParallel (he : e ∈ G.edgeSet) (hg : g ∈ G.edgeSet)
    (heg : e ≠ g) (hef : e ≠ f) (hgf : g ≠ f)
    (em : e ∉ P ∪ C) (gm : g ∉ P ∪ C)
    (hr : 0 < Z (insert g P) C)
    (hu : 0 < Z (insert e (insert f P)) C + Z (insert e (insert f (insert g P))) C)
    (fail :
      (Z (insert e P) C + Z (insert e (insert g P)) C) *
      (Z (insert f P) C + Z (insert f (insert g P)) C) <
      (Z P C + Z (insert g P) C) *
      (Z (insert e (insert f P)) C + Z (insert e (insert f (insert g P))) C))
    (hy : (Z P C + Z (insert g P) C) * Z (insert f (insert g P)) C <
      (Z (insert f P) C + Z (insert f (insert g P)) C) * Z (insert g P) C) :
    0 < Z (insert e (insert g P)) C := by
  by_contra! bad
  have no : ¬ ok (insert e (insert g P)) := fun k => (not_lt.mpr bad) (positive _ _ k)
  have empty : choices (insert e (insert g P)) C = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h => no (down h.2 Set.subset_union_left)
  have hs : Z (insert e (insert g P)) C = 0 := by simp [Z,empty]
  have ht : Z (insert e (insert f (insert g P))) C = 0 := by
    have h : choices (insert e (insert f (insert g P))) C ⊆ choices (insert e (insert g P)) C :=
      shrink (Set.insert_subset_insert (Set.subset_insert _ _))
    rw [empty] at h
    simp [Z,Set.subset_empty_iff.mp h]
  rw [ht,add_zero] at hu
  have ep : ok (insert e P) := down (pinOK _ _ hu)
    (Set.insert_subset_insert (Set.subset_insert _ _))
  have swap := interchangeable he hg heg (fun v => em (Or.inl v)) (fun v => gm (Or.inl v))
    ep (pinOK _ _ hr) no
  have changeMark (Q : Edges V) (h : P ⊆ Q) (eq : e ∉ Q ∪ C) (gq : g ∉ Q ∪ C) :
      Z (insert e Q) C = Z (insert g Q) C := by
    have k : choices (insert e Q) C = choices (insert g Q) C := by
      ext F
      change F ⊆ C ∧ ok (insert e Q ∪ F) ↔ F ⊆ C ∧ ok (insert g Q ∪ F)
      rw [Set.insert_union,Set.insert_union]
      refine and_congr_right fun hf => swap (Q ∪ F) (h.trans Set.subset_union_left) ?_ ?_
      · exact fun v => eq (Set.union_subset_union_right _ hf v)
      · exact fun v => gq (Set.union_subset_union_right _ hf v)
    unfold Z
    rw [k]
  have a := changeMark P (Set.Subset.rfl) em gm
  have b := changeMark (insert f P) (Set.subset_insert _ _)
    (by rw [Set.insert_union]; simp [hef,em]) (by rw [Set.insert_union]; simp [hgf,gm])
  rw [Set.insert_comm g f] at b
  rw [hs,ht,add_zero,add_zero,a,b] at fail
  linarith only [fail,hy]

end ForestPivot

-- === PivotFull.lean ===
namespace ForestPivot
open SimpleGraph
open OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1_H2_R1
variable {V : Type} [Fintype V] {G : SimpleGraph V} {P B : ForestRoots.Edges V} {e f g : Sym2 V}

lemma firstPositive (he : e ∈ G.edgeSet) (hB : B ⊆ G.edgeSet)
    (hne : e ≠ f) (hd : Disjoint P B)
    (em : e ∉ P ∪ B) (fm : f ∉ P ∪ B) (hg : g ∈ B) :
    let n := Z P B
    let a := Z (insert e P) B
    let b := Z (insert f P) B
    let u := Z (insert e (insert f P)) B
    let C := B \ {g}
    let r := Z (insert g P) C
    let t := Z (insert f (insert g P)) C
    0 < u → a*b < n*u → 0 < r → 0 < b*r-n*t →
    0 < Z (insert e (insert g P)) C := by
  dsimp only
  intro hp fail hr hy
  obtain ⟨n,a,b,u⟩ := splitPivot P B e f g hg
  have sub : P ∪ (B \ {g}) ⊆ P ∪ B := Set.union_subset_union_right _ Set.sdiff_subset
  rw [n,a,b,u] at fail
  rw [u] at hp
  rw [n,b] at hy
  exact noParallel he (hB hg) (fun h => em (Or.inr (h.symm ▸ hg))) hne
    (fun h => fm (Or.inr (h ▸ hg))) (fun k => em (sub k))
    (fun t => t.elim (fun k => Set.disjoint_left.mp hd k hg) (fun k => k.2 rfl))
    hr hp fail (sub_pos.mp hy)

lemma corner (n a u r s h v : ℤ)
    (hu : 0 < u) (hr : 0 < r) (hr2 : 2*r < n)
    (hs : 0 < s) (hx : 0 < a*r-n*s) (hl : 0 ≤ s*u-a*h)
    (q : s*(a-s)*(n*(v/n+1)-v) ≤ (a*r-n*s)*(s*u-a*h)) :
    2*s < a ∧ 2*h < u ∧ 0 < s*u-a*h := by
  have hn : 0 < n := by omega
  have sa : 2*s < a := by
    apply lt_of_mul_lt_mul_right _ hr.le
    linarith only [hx,mul_lt_mul_of_pos_right hr2 hs]
  have ha : 0 < a := by omega
  have uh : 2*h < u := by
    apply lt_of_mul_lt_mul_left _ ha.le
    linarith only [hl,mul_lt_mul_of_pos_right sa hu]
  have d : 0 < n*(v/n+1)-v := by
    apply sub_pos.mpr
    rw [mul_comm n]
    exact (Int.ediv_lt_iff_lt_mul hn).mp (by omega)
  exact ⟨sa,uh,pos_of_mul_pos_right
    ((mul_pos (mul_pos hs (sub_pos.mpr (show s < a by omega))) d).trans_le q) hx.le⟩

end ForestPivot

-- === PivotCore.lean ===
namespace ForestPivot
open SimpleGraph

/-- The residual on the four distinct pinned components. -/
private def Core : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (P B : Set (Sym2 V)) (e f : Sym2 V),
    (P ⊆ G.edgeSet ∧ B ⊆ G.edgeSet ∧ Disjoint P B ∧
      e ∈ G.edgeSet ∧ f ∈ G.edgeSet ∧ e ≠ f ∧
      e ∉ P ∧ f ∉ P ∧ e ∉ B ∧ f ∉ B) →
    ¬ (∃ i ∈ e, ∃ j ∈ f, (fromEdgeSet P).Reachable i j) →
    let n := Z P B
    let a := Z (insert e P) B
    let b := Z (insert f P) B
    let u := Z (insert e (insert f P)) B
    0 < u → (∀ g ∈ B,
      let C := B \ {g}
      let r := Z (insert g P) C
      let s := Z (insert e (insert g P)) C
      let t := Z (insert f (insert g P)) C
      let h := Z (insert e (insert f (insert g P))) C
      let D := n * (a*b/n+1) - a*b
      let x := a*r-n*s
      let y := b*r-n*t
      let l := s*u-a*h
      let m := t*u-b*h
      0 < r ∧ 2*r < n ∧ 0 < s ∧ 2*s < a ∧ 0 < t ∧ 2*t < b ∧ 2*h < u ∧
      u+2*r ≤ n+s+t ∧ (n-a)*(n-b) < n*((n-r-(a-s))+(n-r-(b-t))) ∧
      0 < x ∧ 0 < y ∧ 0 < l ∧ 0 < m ∧
      r*(n-r)*D ≤ x*y ∧ s*(a-s)*D ≤ x*l ∧
      t*(b-t)*D ≤ y*m ∧ h*(u-h)*D ≤ l*m) →
    n*u ≤ a*b


set_option maxHeartbeats 600000 in
theorem reduce (h : Core) : OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro V _ G P B e f w separate
  obtain ⟨hp,hB,hd,he,hf,hne,hep,hfp,heb,hfb⟩ := w
  dsimp only
  intro hu conditions
  by_contra! fail
  change 0 < Z (insert e (insert f P)) B at hu
  change Z (insert e P) B * Z (insert f P) B <
      Z P B * Z (insert e (insert f P)) B at fail
  apply (not_le_of_gt fail)
  apply h V G P B e f ⟨hp,hB,hd,he,hf,hne,hep,hfp,heb,hfb⟩ separate hu
  intro g hg
  obtain ⟨hr,hr2,_,_,_,hx,hy,hl,hm,h1,h2,h3,h4⟩ := conditions g hg
  have em : e ∉ P ∪ B := fun k => k.elim hep heb
  have fm : f ∉ P ∪ B := fun k => k.elim hfp hfb
  obtain ⟨hr',tri,lb⟩ := strictPivot he hf hB hne hd em fm hg fail hr hr2 hx hy
  have hs := firstPositive he hB hne hd em fm hg hu fail hr hy
  have ht := firstPositive hf hB hne.symm hd fm em hg
    (by rw [Set.insert_comm f e]; exact hu)
    (by rw [Set.insert_comm f e,mul_comm (Z (insert f P) B)]; exact fail) hr hx
  let C := B \ {g}
  let r := Z (insert g P) C
  let s := Z (insert e (insert g P)) C
  let t := Z (insert f (insert g P)) C
  let u := Z (insert e (insert f P)) B
  let n := Z P B
  let a := Z (insert e P) B
  let b := Z (insert f P) B
  let z := Z (insert e (insert f (insert g P))) C
  obtain ⟨hs',hz',hl'⟩ := corner n a u r s z (a*b) hu hr hr' hs hx hl h2
  obtain ⟨ht',_,hm'⟩ := corner n b u r t z (a*b) hu hr hr' ht hy hm h3
  exact ⟨hr,hr',hs,hs',ht,ht',hz',tri,lb,hx,hy,hl',hm',h1,h2,h3,h4⟩

end ForestPivot

-- === StarCount.lean ===

/-
# The exit counts of a pinned terminal

Liuning Peng, developed with OpenAI Codex (GPT-6). A direct discrete
version of terminal response for labelled edges. Compare Section 9 of
I. O. Bado, Edge correlations and matrix stability in weighted random forests.
-/

namespace ForestStar
open SimpleGraph ForestRoots ForestPivot
variable {V : Type} [Fintype V] [DecidableEq V]
  {P B : Edges V} {a b : V}

lemma unmarkedZ (b : V) (hd : Disjoint P B) : (data P B).Z {b} = Z P B := by
  have t := forestCount P B ∅ hd (pool P B {b}) (by
    intro F hp hb
    rw [Set.empty_union]
    exact ⟨fun g => ⟨hp,hb,g,singleSep _ _⟩,fun g => g.2.2.1⟩)
    (fun _ g => ⟨g.1,g.2.1⟩)
  rw [Set.empty_union] at t
  exact congrArg Nat.cast t.symm

lemma markedZ (hd : Disjoint P B) (hab : a ≠ b) (he : s(a,b) ∉ P ∪ B) :
    (data P B).Z (insert a {b}) = Z (insert s(a,b) P) B := by
  have t := forestCount P B {s(a,b)} hd (pool P B (insert a {b})) (by
    intro F hp hb
    rw [Set.singleton_union,insert_iff _ _ _ hab (fun x => he (hb x)),
      poolInsert _ _ _ _ (by simp [hab])]
    change _ ↔ F ∈ pool P B {b} ∧ avoids F {b} a
    rw [avOne]
    exact ⟨fun g => ⟨⟨hp,hb,g.1,singleSep _ _⟩,fun r => g.2 r.symm⟩,
      fun g => ⟨g.1.2.2.1,fun r => g.2 r.symm⟩⟩)
    (fun _ g => ⟨g.1,g.2.1⟩)
  rw [Set.singleton_union] at t
  exact congrArg Nat.cast t.symm

lemma exitZ (hd : Disjoint P B) (hab : a ≠ b) (he : s(a,b) ∉ P ∪ B)
    {e : V × V} (hg : e ∈ ports P B a) :
    (data P B).A (insert a {b}) e.2 =
      Z (insert s(a,b) (insert s(e.1,e.2) P)) (B \ {s(e.1,e.2)}) := by
  let g := s(e.1,e.2)
  let C := B \ {g}
  have cb : C ⊆ B := Set.sdiff_subset
  have ha : (fromEdgeSet P).Reachable e.1 a := (portMem.mp hg).2.1.symm
  have gg : g ∉ P ∪ C := fun h => h.elim (portProps hg).2 (fun k => k.2 rfl)
  have em : s(a,b) ∉ P ∪ C := fun h => he (Set.union_subset_union_right _ cb h)
  have ne : g ≠ s(a,b) := fun h => he (Or.inr (h ▸ (show g ∈ B from (portMem.mp hg).1)))
  have t := forestCount P C {g,s(a,b)} (hd.mono_right cb) (free P B (insert a {b}) e.2) (by
    intro F hp hb
    have m : s(e.1,e.2) ∉ insert s(a,b) F := fun h =>
      gg (hb ((Set.mem_insert_iff.mp h).resolve_left ne))
    rw [Set.insert_union,Set.singleton_union,
        insert_iff _ e.1 e.2 (portProps hg).1 m,
        avoidsAfter _ _ _ _ _ (ha.mono (fromEdgeSet_mono hp)) hab,
        insert_iff _ a b hab (fun h => em (hb h))]
    rw [Finset.pair_comm b a]
    change _ ↔ F ∈ pool P B (insert a {b}) ∧ avoids F (insert a {b}) e.2
    rw [poolInsert _ _ _ _ (by simp [hab])]
    change _ ↔ (F ∈ pool P B {b} ∧ avoids F {b} a) ∧ _
    rw [avOne]
    exact ⟨fun h => ⟨⟨⟨hp,hb.trans (Set.union_subset_union_right _ cb),h.1.1,
      singleSep _ _⟩,fun r => h.1.2 r.symm⟩,h.2⟩,fun h =>
      ⟨⟨h.1.1.2.2.1,fun r => h.1.2 r.symm⟩,h.2⟩⟩)
    (by
      intro F h
      refine ⟨h.1.1,?_⟩
      intro k hk
      rcases h.1.2.1 hk with m|m
      · exact Or.inl m
      refine Or.inr ⟨m,?_⟩
      intro eq
      have eq' : k = g := eq
      subst k
      have adj : (fromEdgeSet F).Adj e.1 e.2 :=
        (fromEdgeSet_adj _).mpr ⟨hk,(portProps hg).1⟩
      exact h.2 a (by simp) (adj.reachable.symm.trans (ha.mono (fromEdgeSet_mono h.1.1))))
  rw [Set.insert_union,Set.singleton_union,Set.insert_comm] at t
  exact congrArg Nat.cast t.symm

end ForestStar

-- === StarLink.lean ===
namespace ForestStar
open SimpleGraph ForestRoots ForestPivot
variable {V : Type} [Fintype V] [DecidableEq V]
  {P B : Edges V} {a b x : V}

private noncomputable def link (P B : Edges V) (a b x y : V) :=
  ({F ∈ free P B (insert a {b}) x | (fromEdgeSet F).Reachable y x}.ncard : ℤ)

lemma selfLink (P B : Edges V) (a b x : V) :
    link P B a b x x = (data P B).A (insert a {b}) x := by
  have eq : {F ∈ free P B (insert a {b}) x | (fromEdgeSet F).Reachable x x} =
      free P B (insert a {b}) x := by
    ext F
    exact ⟨fun h => h.1,fun h => ⟨h,.rfl⟩⟩
  unfold link
  rw [eq]
  rfl

omit [Fintype V] in
lemma pairTie (hab : a ≠ b) (hxb : x ≠ b) :
    tied P B (insert a {b}) a x = tied P B (insert x {b}) x a := by
  ext F
  simp only [tied,Set.mem_ofPred_eq,poolInsert P B _ _ (show a ∉ ({b} : Finset V) by simp [hab]),
    poolInsert P B _ _ (show x ∉ ({b} : Finset V) by simp [hxb]),free,avOne]
  constructor
  · rintro ⟨⟨h,k⟩,r⟩
    exact ⟨⟨h,fun l => k (l.trans r)⟩,r.symm⟩
  · rintro ⟨⟨h,k⟩,r⟩
    exact ⟨⟨h,fun l => k (l.trans r)⟩,r.symm⟩

lemma tieSum (hab : a ≠ b) (ha : ¬ (fromEdgeSet P).Reachable a x) :
    (data P B).M (insert a {b}) a x =
      ∑ e ∈ ports P B a, link P B a b x e.2 := by
  have hax : a ≠ x := fun h => ha (h ▸ Reachable.rfl)
  by_cases hx : (fromEdgeSet P).Reachable x b
  · have z : tied P B (insert a {b}) a x = ∅ := by
      refine Set.eq_empty_of_forall_notMem ?_
      intro F h
      exact hab (h.1.2.2.2 _ (by simp) _ (by simp)
        (h.2.symm.trans (hx.mono (fromEdgeSet_mono h.1.1))))
    have z' : free P B (insert a {b}) x = ∅ := by
      refine Set.eq_empty_of_forall_notMem ?_
      intro F h
      exact h.2 b (by simp) (hx.mono (fromEdgeSet_mono h.1.1))
    simp [link,data,z,z']
  have hxb : x ≠ b := fun h => hx (h ▸ Reachable.rfl)
  have hi : a ∉ insert x ({b} : Finset V) := by simp [hax,hab]
  have hj : x ∉ insert a ({b} : Finset V) := by simp [hax.symm,hxb]
  rw [show (data P B).M (insert a {b}) a x =
      ((tied P B (insert a {b}) a x).ncard : ℤ) by rfl,pairTie hab hxb]
  have eq : free P B (insert x {b}) a = free P B (insert a {b}) x := by
    rw [← poolInsert _ _ _ _ hi,← poolInsert _ _ _ _ hj,Finset.insert_comm]
  by_cases h : 0 < ((free P B (insert x {b}) a).ncard : ℤ)
  · rw [countExits (Finset.mem_insert_self x {b}) h]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold tied link
    rw [poolInsert _ _ _ _ hi,eq]
  · have emp : free P B (insert a {b}) x = ∅ := by
      rw [eq] at h
      apply (Set.ncard_eq_zero (Set.toFinite _)).mp
      omega
    have z : tied P B (insert x {b}) x a = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro F hF
      have cut : ¬ (fromEdgeSet P).Reachable a b := by
        intro r
        exact hxb (hF.1.2.2.2 _ (by simp) _ (by simp)
          (hF.2.symm.trans (r.mono (fromEdgeSet_mono hF.1.1))))
      have p : P ∈ pool P B (insert a {b}) := by
        rw [poolInsert _ _ _ _ (by simp [hab])]
        exact ⟨⟨Set.Subset.rfl,Set.subset_union_left,hF.1.2.2.1.anti (fromEdgeSet_mono hF.1.1),
          singleSep _ _⟩,(avOne P b a).mpr (fun r => cut r.symm)⟩
      have k : P ∈ free P B (insert a {b}) x := by
        refine ⟨p,?_⟩
        intro y hy r
        rcases Finset.mem_insert.mp hy with rfl|hy'
        · exact ha r.symm
        · obtain rfl := Finset.mem_singleton.mp hy'
          exact hx r
      rw [emp] at k
      exact k
    simp [link,z,emp]

end ForestStar

-- === StarEnergy.lean ===
namespace ForestStar
open SimpleGraph ForestRoots ForestPivot
variable {V : Type} [Fintype V] [DecidableEq V]
  {P B : Edges V} {a b c d : V}

private noncomputable def energy (L : Finset (V × V)) (T : V → V → ℤ) : ℤ :=
  ∑ e ∈ L, (T e.2 e.2 + ∑ k ∈ L, T e.2 k.2)

lemma countIdentity (hd : Disjoint P B) (hab : a ≠ b) (he : s(a,b) ∉ P ∪ B)
    (hp : 0 < Z (insert s(a,b) P) B) :
    Z P B + energy (ports P B a) (link P B a b) =
      (1 + ((ports P B a).card : ℤ)) * Z (insert s(a,b) P) B := by
  have hi : a ∉ ({b} : Finset V) := by simp [hab]
  have h : 0 < (data P B).A {b} a := by
    rw [(data P B).fresh _ _ hi,markedZ hd hab he]
    exact hp
  have eq := (data P B).expand {b} a hi h
  rw [unmarkedZ b hd,markedZ hd hab he] at eq
  rw [eq,add_assoc]
  unfold energy
  change Z (insert s(a,b) P) B + ((∑ e ∈ ports P B a, _) + ∑ e ∈ ports P B a, _) = _
  rw [← Finset.sum_add_distrib,add_mul,one_mul]
  congr 1
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_congr rfl fun e he' => ?_
  rw [selfLink,tieSum hab (portMem.mp he').2.2]
  ring

omit [Fintype V] [DecidableEq V] in
lemma pinnedSame (h : ¬(fromEdgeSet P).Reachable a c)
    (k : ¬(fromEdgeSet P).Reachable a d) (hcd : c ≠ d) (z : V) :
    (fromEdgeSet (insert s(c,d) P)).Reachable a z ↔ (fromEdgeSet P).Reachable a z := by
  rw [reachAdd _ _ _ _ _ hcd]
  simp [h,k]

lemma samePorts (h : ¬(fromEdgeSet P).Reachable a c)
    (k : ¬(fromEdgeSet P).Reachable a d) (hcd : c ≠ d) (B : Edges V) :
    ports (insert s(c,d) P) B a = ports P B a := by
  ext e
  rw [portMem,portMem,pinnedSame h k hcd,pinnedSame h k hcd]

private noncomputable def gain (P B : Edges V) (a b c d x y : V) :=
  Z (insert s(a,b) P) B * link (insert s(c,d) P) B a b x y -
    Z (insert s(a,b) (insert s(c,d) P)) B * link P B a b x y

omit [Fintype V] [DecidableEq V] in
lemma energy_sub (L : Finset (V × V)) (T U : V → V → ℤ) (r s : ℤ) :
    energy L (fun x y => r*T x y - s*U x y) = r*energy L T - s*energy L U := by
  unfold energy
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum]
  ring

theorem exactGain (hd : Disjoint P B) (hab : a ≠ b) (hcd : c ≠ d)
    (he : s(a,b) ∉ P ∪ B) (hf : s(c,d) ∉ P ∪ B) (hne : s(a,b) ≠ s(c,d))
    (hac : ¬(fromEdgeSet P).Reachable a c) (had : ¬(fromEdgeSet P).Reachable a d)
    (ha : 0 < Z (insert s(a,b) P) B)
    (hu : 0 < Z (insert s(a,b) (insert s(c,d) P)) B) :
    energy (ports P B a) (gain P B a b c d) =
      Z P B * Z (insert s(a,b) (insert s(c,d) P)) B -
      Z (insert s(a,b) P) B * Z (insert s(c,d) P) B := by
  have hd' := Set.disjoint_insert_left.mpr ⟨(show s(c,d) ∉ B from fun k => hf (Or.inr k)),hd⟩
  have he' : s(a,b) ∉ insert s(c,d) P ∪ B := by rw [Set.insert_union]; simp [hne,he]
  have r := countIdentity hd hab he ha
  have s := countIdentity hd' hab he' hu
  rw [samePorts hac had hcd] at s
  unfold gain
  rw [energy_sub]
  linarith only [congrArg (fun z => z * Z (insert s(a,b) P) B) s,
    congrArg (fun z => z * Z (insert s(a,b) (insert s(c,d) P)) B) r]

end ForestStar

-- === StarPair.lean ===
namespace ForestStar
open SimpleGraph ForestRoots ForestPivot

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
lemma largePair (L : Finset (V × V)) (T : V → V → ℤ)
    (diag : ∀ e ∈ L, T e.2 e.2 < 0) (pos : 0 < energy L T) :
    ∃ e ∈ L, ∃ k ∈ L, e ≠ k ∧ 0 < T e.2 k.2 ∧
      -(T e.2 e.2 + T k.2 k.2) < (L.card - 1 : ℤ) * T e.2 k.2 := by
  let n : ℤ := L.card
  let t := fun e k : V × V => (n-1)*T e.2 k.2 + (T e.2 e.2 + T k.2 k.2)
  let D := ∑ e ∈ L, T e.2 e.2
  let S := ∑ e ∈ L, ∑ k ∈ L, T e.2 k.2
  have hpos : 0 < D + S := by
    unfold energy at pos
    rwa [Finset.sum_add_distrib] at pos
  have hn : 1 < n := by
    by_contra! h
    have k : L.card ≤ 1 := by unfold n at h; exact_mod_cast h
    apply (not_le_of_gt pos)
    unfold energy
    apply Finset.sum_nonpos
    intro e he
    have sub : L = {e} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨he,fun x hx => Finset.card_le_one.mp k x hx e he⟩
    rw [sub,Finset.sum_singleton]
    linarith only [diag e he]
  have row (e : V × V) : ∑ k ∈ L, t e k =
      (n-1) * ∑ k ∈ L, T e.2 k.2 + (n*T e.2 e.2 + D) := by
    unfold t D n
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
      Finset.sum_const,nsmul_eq_mul]
  have total : (∑ e ∈ L, ∑ k ∈ L, t e k) =
      (n-1)*S + (n*D+n*D) := by
    simp_rw [row]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
      ← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  have di : (∑ e ∈ L, t e e) = (n+1)*D := by
    unfold D
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    unfold t
    ring
  by_contra! deny
  have bad : (∑ e ∈ L, ∑ k ∈ L, t e k) ≤ ∑ e ∈ L, t e e := by
    apply Finset.sum_le_sum
    intro e he
    rw [← Finset.add_sum_erase L (fun k => t e k) he]
    apply add_le_of_nonpos_right
    apply Finset.sum_nonpos
    intro k hk
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hk
    unfold t
    rcases lt_or_ge 0 (T e.2 k.2) with gt|le
    · have h : (n-1)*T e.2 k.2 ≤ -(T e.2 e.2 + T k.2 k.2) := deny e he k mem ne.symm gt
      linarith only [h]
    · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by omega) le)
        (add_nonpos (diag _ he).le (diag _ mem).le)
  rw [total,di] at bad
  linarith only [bad,mul_pos (sub_pos.mpr hn) hpos]

variable {P B : Edges V} {a b c d x y : V}

lemma linkCongr (h : (fromEdgeSet P).Reachable x y) (B : Edges V) (a b : V) :
    link P B a b x y = link P B a b x x := by
  rw [selfLink]
  have eq : {F ∈ free P B (insert a {b}) x | (fromEdgeSet F).Reachable y x} =
      free P B (insert a {b}) x := by
    ext F
    exact ⟨fun h => h.1,fun k => ⟨k,h.symm.mono (fromEdgeSet_mono k.1.1)⟩⟩
  unfold link
  rw [eq]
  rfl

lemma diagGain (hd : Disjoint P B) (hab : a ≠ b) (hcd : c ≠ d)
    (he : s(a,b) ∉ P ∪ B) (hf : s(c,d) ∉ P ∪ B) (hne : s(a,b) ≠ s(c,d))
    (hac : ¬(fromEdgeSet P).Reachable a c) (had : ¬(fromEdgeSet P).Reachable a d)
    {e : V × V} (hg : e ∈ ports P B a) :
    let g := s(e.1,e.2)
    let C := B \ {g}
    gain P B a b c d e.2 e.2 =
      Z (insert s(a,b) P) B * Z (insert s(a,b) (insert s(c,d) (insert g P))) C -
      Z (insert s(a,b) (insert s(c,d) P)) B * Z (insert s(a,b) (insert g P)) C := by
  have hd' := Set.disjoint_insert_left.mpr ⟨(show s(c,d) ∉ B from fun k => hf (Or.inr k)),hd⟩
  have he' : s(a,b) ∉ insert s(c,d) P ∪ B := by rw [Set.insert_union]; simp [hne,he]
  have hg' := hg
  rw [← samePorts hac had hcd] at hg'
  unfold gain
  rw [selfLink,selfLink,exitZ hd hab he hg,exitZ hd' hab he' hg',
    Set.insert_comm s(e.1,e.2) s(c,d)]

end ForestStar

-- === StarTest.lean ===

namespace ForestStar
open SimpleGraph ForestRoots ForestPivot
variable {V : Type} [Fintype V] [DecidableEq V]

private def strongPair (P B : Edges V) (a b c d : V) : Prop :=
  let L := ports P B a
  let T := gain P B a b c d
  ∃ e ∈ L, ∃ k ∈ L, e ≠ k ∧ ¬ (fromEdgeSet P).Reachable e.2 k.2 ∧
    0 < T e.2 k.2 ∧ -(T e.2 e.2 + T k.2 k.2) < (L.card - 1 : ℤ) * T e.2 k.2

/-- Each orientation of the first mark must supply a pair. -/
private def side (P B : Edges V) (e f : Sym2 V) : Prop :=
  ∀ a b c d, e = s(a,b) → f = s(c,d) → strongPair P B a b c d

variable {G : SimpleGraph V} {P B : Edges V} {e f : Sym2 V}

theorem required (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (hne : e ≠ f)
    (hd : Disjoint P B) (em : e ∉ P ∪ B) (fm : f ∉ P ∪ B)
    (sep : ¬ ∃ x ∈ e, ∃ y ∈ f, (fromEdgeSet P).Reachable x y)
    (hu : 0 < Z (insert e (insert f P)) B)
    (fail : Z (insert e P) B * Z (insert f P) B < Z P B * Z (insert e (insert f P)) B)
    (decr : ∀ g ∈ B, let C := B \ {g}
      Z (insert e P) B * Z (insert e (insert f (insert g P))) C <
      Z (insert e (insert g P)) C * Z (insert e (insert f P)) B) :
    side P B e f := by
  rintro a b c d rfl rfl
  have hab := (G.mem_edgeSet.mp he).ne
  have hcd := (G.mem_edgeSet.mp hf).ne
  have hac : ¬(fromEdgeSet P).Reachable a c := fun r =>
    sep ⟨a,Sym2.mem_mk_left _ _,c,Sym2.mem_mk_left _ _,r⟩
  have had : ¬(fromEdgeSet P).Reachable a d := fun r =>
    sep ⟨a,Sym2.mem_mk_left _ _,d,Sym2.mem_mk_right _ _,r⟩
  have ha : 0 < Z (insert s(a,b) P) B := positive _ _
    (down (pinOK _ _ hu) (Set.insert_subset_insert (Set.subset_insert _ _)))
  have pos : 0 < energy (ports P B a) (gain P B a b c d) := by
    rw [exactGain hd hab hcd em fm hne hac had ha hu]
    exact sub_pos.mpr fail
  have neg : ∀ p ∈ ports P B a, gain P B a b c d p.2 p.2 < 0 := by
    intro p hp
    rw [diagGain hd hab hcd em fm hne hac had hp]
    apply sub_neg.mpr
    rw [mul_comm (Z (insert s(a,b) (insert s(c,d) P)) B)]
    exact decr _ (portMem.mp hp).1
  obtain ⟨p,hp,k,hk,ne,gt,excess⟩ := largePair _ _ neg pos
  refine ⟨p,hp,k,hk,ne,?_,gt,excess⟩
  intro r
  have r' := r.mono (fromEdgeSet_mono (Set.subset_insert s(c,d) P))
  have eq : gain P B a b c d p.2 k.2 = gain P B a b c d p.2 p.2 := by
    unfold gain
    rw [linkCongr r B a b,linkCongr r' B a b]
  rw [eq] at gt
  exact (not_lt.mpr (neg p hp).le) gt

end ForestStar

-- === StarFinish.lean ===
namespace ForestStar
open SimpleGraph ForestRoots ForestPivot

private def Residual : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (P B : Set (Sym2 V)) (e f : Sym2 V),
    (P ⊆ G.edgeSet ∧ B ⊆ G.edgeSet ∧ Disjoint P B ∧
      e ∈ G.edgeSet ∧ f ∈ G.edgeSet ∧ e ≠ f ∧
      e ∉ P ∧ f ∉ P ∧ e ∉ B ∧ f ∉ B) →
    ¬ (∃ i ∈ e, ∃ j ∈ f, (fromEdgeSet P).Reachable i j) →
    let n := Z P B
    let a := Z (insert e P) B
    let b := Z (insert f P) B
    let u := Z (insert e (insert f P)) B
    0 < u → (∀ g ∈ B,
      let C := B \ {g}
      let r := Z (insert g P) C
      let s := Z (insert e (insert g P)) C
      let t := Z (insert f (insert g P)) C
      let h := Z (insert e (insert f (insert g P))) C
      let D := n * (a*b/n+1) - a*b
      let x := a*r-n*s
      let y := b*r-n*t
      let l := s*u-a*h
      let m := t*u-b*h
      0 < r ∧ 2*r < n ∧ 0 < s ∧ 2*s < a ∧ 0 < t ∧ 2*t < b ∧ 2*h < u ∧
      u+2*r ≤ n+s+t ∧ (n-a)*(n-b) < n*((n-r-(a-s))+(n-r-(b-t))) ∧
      0 < x ∧ 0 < y ∧ 0 < l ∧ 0 < m ∧
      r*(n-r)*D ≤ x*y ∧ s*(a-s)*D ≤ x*l ∧
      t*(b-t)*D ≤ y*m ∧ h*(u-h)*D ≤ l*m) →
    side P B e f → side P B f e → n*u ≤ a*b



set_option maxHeartbeats 500000 in
theorem coreOfResidual (r : Residual) : Core := by
  classical
  intro V _ G P B e f w separate
  obtain ⟨hp,hB,hd,he,hf,hne,hep,hfp,heb,hfb⟩ := w
  dsimp only
  intro hu tests
  by_contra! fail
  have em : e ∉ P ∪ B := fun k => k.elim hep heb
  have fm : f ∉ P ∪ B := fun k => k.elim hfp hfb
  have le : side P B e f := by
    apply required he hf hne hd em fm separate hu fail
    intro g hg
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,l,_⟩ := tests g hg
    exact sub_pos.mp l
  have lf : side P B f e := by
    have sp : ¬ ∃ x ∈ f, ∃ y ∈ e, (fromEdgeSet P).Reachable x y := by
      rintro ⟨x,hx,y,hy,hxy⟩
      exact separate ⟨y,hy,x,hx,hxy.symm⟩
    apply required hf he hne.symm hd fm em sp
      (by rw [Set.insert_comm f e]; exact hu)
      (by rw [Set.insert_comm f e,mul_comm (Z (insert f P) B)]; exact fail)
    intro g hg
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,m,_⟩ := tests g hg
    dsimp only
    simp only [Set.insert_comm f e]
    exact sub_pos.mp m
  exact not_le_of_gt fail (r V G P B e f ⟨hp,hB,hd,he,hf,hne,hep,hfp,heb,hfb⟩
    separate hu tests le lf)

end ForestStar

open SimpleGraph

/-- Residual restricted to at most 5 components of `fromEdgeSet P`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (P B : Set (Sym2 V)) (e f : Sym2 V),
    (P ⊆ G.edgeSet ∧ B ⊆ G.edgeSet ∧ Disjoint P B ∧
      e ∈ G.edgeSet ∧ f ∈ G.edgeSet ∧ e ≠ f ∧
      e ∉ P ∧ f ∉ P ∧ e ∉ B ∧ f ∉ B) →
    ¬ (∃ i ∈ e, ∃ j ∈ f, (fromEdgeSet P).Reachable i j) →
    Nat.card (fromEdgeSet P).ConnectedComponent ≤ 5 →
    let Z := fun (Q C : Set (Sym2 V)) =>
      ({F : Set (Sym2 V) | F ⊆ C ∧ (fromEdgeSet (Q ∪ F)).IsAcyclic}.ncard : ℤ)
    let n := Z P B
    let a := Z (insert e P) B
    let b := Z (insert f P) B
    let u := Z (insert e (insert f P)) B
    let side := fun (x y : Sym2 V) => ∀ i j k l : V, x = s(i, j) → y = s(k, l) →
      let L : Set (V × V) := {p | s(p.1, p.2) ∈ B ∧ (fromEdgeSet P).Reachable i p.1 ∧ ¬ (fromEdgeSet P).Reachable i p.2}
      let T := fun (v w : V) =>
        let lk := fun (Q : Set (Sym2 V)) =>
          ({F : Set (Sym2 V) | Q ⊆ F ∧ F ⊆ Q ∪ B ∧ (fromEdgeSet F).IsAcyclic ∧
            (¬ (fromEdgeSet F).Reachable i j) ∧ (¬ (fromEdgeSet F).Reachable v i) ∧
            (¬ (fromEdgeSet F).Reachable v j) ∧ (fromEdgeSet F).Reachable w v}.ncard : ℤ)
        Z (insert x P) B * lk (insert y P) - Z (insert x (insert y P)) B * lk P
      ∃ p ∈ L, ∃ q ∈ L, p ≠ q ∧ ¬ (fromEdgeSet P).Reachable p.2 q.2 ∧
        0 < T p.2 q.2 ∧ -(T p.2 p.2 + T q.2 q.2) < (L.ncard - 1 : ℤ) * T p.2 q.2
    0 < u → (∀ g ∈ B,
      let C := B \ {g}
      let r := Z (insert g P) C
      let s := Z (insert e (insert g P)) C
      let t := Z (insert f (insert g P)) C
      let h := Z (insert e (insert f (insert g P))) C
      let D := n * (a*b/n+1) - a*b
      let x := a*r-n*s
      let y := b*r-n*t
      let l := s*u-a*h
      let m := t*u-b*h
      0 < r ∧ 2*r < n ∧ 0 < s ∧ 2*s < a ∧ 0 < t ∧ 2*t < b ∧ 2*h < u ∧
      u+2*r ≤ n+s+t ∧ (n-a)*(n-b) < n*((n-r-(a-s))+(n-r-(b-t))) ∧
      0 < x ∧ 0 < y ∧ 0 < l ∧ 0 < m ∧
      r*(n-r)*D ≤ x*y ∧ s*(a-s)*D ≤ x*l ∧
      t*(b-t)*D ≤ y*m ∧ h*(u-h)*D ≤ l*m) →
    side e f → side f e → n*u ≤ a*b

/-- Residual restricted to at least 6 components of `fromEdgeSet P`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (P B : Set (Sym2 V)) (e f : Sym2 V),
    (P ⊆ G.edgeSet ∧ B ⊆ G.edgeSet ∧ Disjoint P B ∧
      e ∈ G.edgeSet ∧ f ∈ G.edgeSet ∧ e ≠ f ∧
      e ∉ P ∧ f ∉ P ∧ e ∉ B ∧ f ∉ B) →
    ¬ (∃ i ∈ e, ∃ j ∈ f, (fromEdgeSet P).Reachable i j) →
    6 ≤ Nat.card (fromEdgeSet P).ConnectedComponent →
    let Z := fun (Q C : Set (Sym2 V)) =>
      ({F : Set (Sym2 V) | F ⊆ C ∧ (fromEdgeSet (Q ∪ F)).IsAcyclic}.ncard : ℤ)
    let n := Z P B
    let a := Z (insert e P) B
    let b := Z (insert f P) B
    let u := Z (insert e (insert f P)) B
    let side := fun (x y : Sym2 V) => ∀ i j k l : V, x = s(i, j) → y = s(k, l) →
      let L : Set (V × V) := {p | s(p.1, p.2) ∈ B ∧ (fromEdgeSet P).Reachable i p.1 ∧ ¬ (fromEdgeSet P).Reachable i p.2}
      let T := fun (v w : V) =>
        let lk := fun (Q : Set (Sym2 V)) =>
          ({F : Set (Sym2 V) | Q ⊆ F ∧ F ⊆ Q ∪ B ∧ (fromEdgeSet F).IsAcyclic ∧
            (¬ (fromEdgeSet F).Reachable i j) ∧ (¬ (fromEdgeSet F).Reachable v i) ∧
            (¬ (fromEdgeSet F).Reachable v j) ∧ (fromEdgeSet F).Reachable w v}.ncard : ℤ)
        Z (insert x P) B * lk (insert y P) - Z (insert x (insert y P)) B * lk P
      ∃ p ∈ L, ∃ q ∈ L, p ≠ q ∧ ¬ (fromEdgeSet P).Reachable p.2 q.2 ∧
        0 < T p.2 q.2 ∧ -(T p.2 p.2 + T q.2 q.2) < (L.ncard - 1 : ℤ) * T p.2 q.2
    0 < u → (∀ g ∈ B,
      let C := B \ {g}
      let r := Z (insert g P) C
      let s := Z (insert e (insert g P)) C
      let t := Z (insert f (insert g P)) C
      let h := Z (insert e (insert f (insert g P))) C
      let D := n * (a*b/n+1) - a*b
      let x := a*r-n*s
      let y := b*r-n*t
      let l := s*u-a*h
      let m := t*u-b*h
      0 < r ∧ 2*r < n ∧ 0 < s ∧ 2*s < a ∧ 0 < t ∧ 2*t < b ∧ 2*h < u ∧
      u+2*r ≤ n+s+t ∧ (n-a)*(n-b) < n*((n-r-(a-s))+(n-r-(b-t))) ∧
      0 < x ∧ 0 < y ∧ 0 < l ∧ 0 < m ∧
      r*(n-r)*D ≤ x*y ∧ s*(a-s)*D ≤ x*l ∧
      t*(b-t)*D ≤ y*m ∧ h*(u-h)*D ≤ l*m) →
    side e f → side f e → n*u ≤ a*b

lemma side_of_inline {V : Type} [Fintype V] [DecidableEq V]
    {P B : Set (Sym2 V)} {x y : Sym2 V} (hx_nl : ¬ x.IsDiag)
    (h : ForestStar.side P B x y) :
    ∀ i j k l : V, x = s(i, j) → y = s(k, l) →
      let L : Set (V × V) := {p | s(p.1, p.2) ∈ B ∧ (fromEdgeSet P).Reachable i p.1 ∧ ¬ (fromEdgeSet P).Reachable i p.2}
      let T := fun (v w : V) =>
        let lk := fun (Q : Set (Sym2 V)) =>
          ({F : Set (Sym2 V) | Q ⊆ F ∧ F ⊆ Q ∪ B ∧ (fromEdgeSet F).IsAcyclic ∧
            (¬ (fromEdgeSet F).Reachable i j) ∧ (¬ (fromEdgeSet F).Reachable v i) ∧
            (¬ (fromEdgeSet F).Reachable v j) ∧ (fromEdgeSet F).Reachable w v}.ncard : ℤ)
        ForestPivot.Z (insert x P) B * lk (insert y P) - ForestPivot.Z (insert x (insert y P)) B * lk P
      ∃ p ∈ L, ∃ q ∈ L, p ≠ q ∧ ¬ (fromEdgeSet P).Reachable p.2 q.2 ∧
        0 < T p.2 q.2 ∧ -(T p.2 p.2 + T q.2 q.2) < (L.ncard - 1 : ℤ) * T p.2 q.2 := by
  intro i j k l hx hy
  have hxy := h i j k l hx hy
  obtain ⟨p, hp, q, hq, hpq, hsep, hpos, hbig⟩ := hxy
  have hLset : ((ForestRoots.ports P B i : Finset (V × V)) : Set (V × V)) =
      {p : V × V | s(p.1, p.2) ∈ B ∧ (fromEdgeSet P).Reachable i p.1 ∧ ¬ (fromEdgeSet P).Reachable i p.2} := by
    ext r; exact ForestRoots.portMem
  have hcard : (({p : V × V | s(p.1, p.2) ∈ B ∧ (fromEdgeSet P).Reachable i p.1 ∧ ¬ (fromEdgeSet P).Reachable i p.2}).ncard : ℤ) =
      ((ForestRoots.ports P B i).card : ℤ) := by
    rw [← hLset, Set.ncard_coe_finset]
  have hlk (Q : Set (Sym2 V)) (v w : V) (hne : i ≠ j) :
      ForestStar.link Q B i j v w =
      ({F : Set (Sym2 V) | Q ⊆ F ∧ F ⊆ Q ∪ B ∧ (fromEdgeSet F).IsAcyclic ∧
        (¬ (fromEdgeSet F).Reachable i j) ∧ (¬ (fromEdgeSet F).Reachable v i) ∧
        (¬ (fromEdgeSet F).Reachable v j) ∧ (fromEdgeSet F).Reachable w v}.ncard : ℤ) := by
    unfold ForestStar.link
    congr 2; ext F
    have hsep_ij : ForestRoots.sep F {i, j} ↔ ¬ (fromEdgeSet F).Reachable i j := by
      constructor
      · intro hs hr; exact hne (hs i (by simp) j (by simp) hr)
      · intro hnr x hx y hy hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · rfl
        · exact (hnr hr).elim
        · exact (hnr hr.symm).elim
        · rfl
    simp only [Set.mem_ofPred_eq, ForestRoots.free, ForestRoots.pool, ForestRoots.avoids,
      Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, hsep_ij]
    tauto
  have hT (v w : V) (hne : i ≠ j) :
      ForestStar.gain P B i j k l v w =
      ForestPivot.Z (insert x P) B *
        ({F : Set (Sym2 V) | insert y P ⊆ F ∧ F ⊆ insert y P ∪ B ∧ (fromEdgeSet F).IsAcyclic ∧
          (¬ (fromEdgeSet F).Reachable i j) ∧ (¬ (fromEdgeSet F).Reachable v i) ∧
          (¬ (fromEdgeSet F).Reachable v j) ∧ (fromEdgeSet F).Reachable w v}.ncard : ℤ) -
      ForestPivot.Z (insert x (insert y P)) B *
        ({F : Set (Sym2 V) | P ⊆ F ∧ F ⊆ P ∪ B ∧ (fromEdgeSet F).IsAcyclic ∧
          (¬ (fromEdgeSet F).Reachable i j) ∧ (¬ (fromEdgeSet F).Reachable v i) ∧
          (¬ (fromEdgeSet F).Reachable v j) ∧ (fromEdgeSet F).Reachable w v}.ncard : ℤ) := by
    unfold ForestStar.gain
    rw [← hx, ← hy, hlk (insert y P) v w hne, hlk P v w hne]
  have hij : i ≠ j := fun heq => hx_nl (by rw [hx, heq]; exact Sym2.mk_isDiag_iff.mpr rfl)
  refine ⟨p, ForestRoots.portMem.mp hp, q, ForestRoots.portMem.mp hq, hpq, hsep, ?_, ?_⟩
  · dsimp only; rwa [← hT p.2 q.2 hij]
  · dsimp only; rw [← hT p.2 p.2 hij, ← hT q.2 q.2 hij, ← hT p.2 q.2 hij, hcard]; exact hbig

theorem main : H1 → H2 → OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  refine ForestPivot.reduce (ForestStar.coreOfResidual ?_)
  intro V _ _ G P B e f w sep
  dsimp only
  intro hu tests le lf
  have he_nl : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet w.2.2.2.1
  have hf_nl : ¬ f.IsDiag := G.not_isDiag_of_mem_edgeSet w.2.2.2.2.1
  by_cases hcard : Nat.card (fromEdgeSet P).ConnectedComponent ≤ 5
  · exact h1 V G P B e f w sep hcard hu tests (side_of_inline he_nl le) (side_of_inline hf_nl lf)
  · exact h2 V G P B e f w sep (Nat.lt_of_not_ge hcard) hu tests (side_of_inline he_nl le) (side_of_inline hf_nl lf)

end OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
