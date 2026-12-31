import OMAReductions.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Credit: @Magicalliuning
-- Liuning Peng, proof modules originally prepared with OpenAI Codex (GPT-6);
-- standalone H1 assembly and clean Lean 4.33.1 verification completed with Antigravity.
-- Source: https://arxiv.org/abs/2612.21051 (incident sign)
-- Source: https://github.com/Hokma-edtech/correlation-negative-conjecture/blob/fe2fa5f17aab40e574c6bcdd9bc34e37cec9451d/CycleBounds.tex
-- The first-edge recurrence is inspired by Section 3 of the cited Bado manuscript.
-- Related merged PRs: #400119 (parent reduction), #400231 (unpinned incident H1).


-- === RootRec.lean ===
/-!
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
structure Recursion (V : Type) [DecidableEq V] where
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

abbrev Edges (V : Type) := Set (Sym2 V)
variable {V : Type} [Fintype V] [DecidableEq V]

def sep (F : Edges V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, (fromEdgeSet F).Reachable x y → x = y

def avoids (F : Edges V) (S : Finset V) (i : V) : Prop :=
  ∀ x ∈ S, ¬ (fromEdgeSet F).Reachable i x

variable (P B : Edges V)

def pool (S : Finset V) :=
  {F : Edges V | P ⊆ F ∧ F ⊆ P ∪ B ∧ (fromEdgeSet F).IsAcyclic ∧ sep F S}

def free (S : Finset V) (i : V) :=
  {F ∈ pool P B S | avoids F S i}

def tied (S : Finset V) (y i : V) :=
  {F ∈ pool P B S | (fromEdgeSet F).Reachable i y}

noncomputable def ports (i : V) : Finset (V × V) := by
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

def outside (P F : Edges V) (i : V) :=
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

noncomputable def data (P B : Edges V) : Recursion V where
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


-- === Pinned endpoint application ===
namespace ForestRoots
open SimpleGraph

private lemma orient {V : Type} (e : Sym2 V) (x : V) (hx : x ∈ e) :
    ∃ i, e = s(x, i) := by
  induction e using Sym2.ind with
  | _ a b =>
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact ⟨_, rfl⟩
    · exact ⟨_, Sym2.eq_swap⟩

private theorem pinned {V : Type} [Fintype V] (G : SimpleGraph V)
    (P B : Set (Sym2 V)) (e f : Sym2 V) (hd : Disjoint P B)
    (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (hne : e ≠ f)
    (ex : e ∉ P ∪ B) (fx : f ∉ P ∪ B)
    (h : ∃ x ∈ e, ∃ z ∈ f, (fromEdgeSet P).Reachable x z) :
    let Z := fun Q : Set (Sym2 V) =>
      ({F : Set (Sym2 V) | F ⊆ B ∧ (fromEdgeSet (Q ∪ F)).IsAcyclic}.ncard : ℤ)
    Z P * Z (insert e (insert f P)) ≤ Z (insert e P) * Z (insert f P) := by
  classical
  obtain ⟨x, hx, z, hz, k⟩ := h
  obtain ⟨i, rfl⟩ := orient e x hx
  obtain ⟨j, rfl⟩ := orient f z hz
  have t := incident P B x i z j hd (G.mem_edgeSet.mp he).ne
    (G.mem_edgeSet.mp hf).ne hne ex fx k
  dsimp only at t ⊢
  exact_mod_cast t

end ForestRoots

theorem OMA.solution :
    OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro V _ G P B e f w cross
  obtain ⟨_, _, hd, he, hf, hne, hep, hfp, heb, hfb⟩ := w
  dsimp only
  intro _ _
  exact ForestRoots.pinned G P B e f hd he hf hne
    (fun t => t.elim hep heb) (fun t => t.elim hfp hfb) cross
