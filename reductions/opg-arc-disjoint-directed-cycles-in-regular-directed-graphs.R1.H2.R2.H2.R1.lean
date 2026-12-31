import OMAReductions.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R1_H2_R2

/-!
Credit: @qixingyiguan
Reserve every digon, then pack only the asymmetric remainder.
-/
namespace OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R1_H2_R2_H2_R1
open OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs
open Finset

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (e : V ≃ Fin (Fintype.card V)),
    let D := univ.filter fun p : V × V =>
      e p.1 < e p.2 ∧ G.Adj p.1 p.2 ∧ G.Adj p.2 p.1
    ∃ a : D → Fin 2 → V, (∀ p, IsDirectedCycle G (a p)) ∧
      (∀ p q, p ≠ q → Disjoint (arcSet (a p)) (arcSet (a q))) ∧
      ∀ p, ∀ z ∈ arcSet (a p), G.Adj z.2 z.1

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ),
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (univ.filter (fun w => G.Adj w v)).card = k) →
    (∃ u v, G.Adj u v ∧ ¬ G.Adj v u) →
    (∃ u v, G.Adj u v ∧ G.Adj v u) →
    (∀ u v, Relation.ReflTransGen G.Adj u v) →
    let e := Fintype.equivFin V
    let D := univ.filter fun p : V × V =>
      e p.1 < e p.2 ∧ G.Adj p.1 p.2 ∧ G.Adj p.2 p.1
    let A : Digraph V := ⟨fun u v => G.Adj u v ∧ ¬ G.Adj v u⟩
    ∃ (len : Fin ((k + 1).choose 2 - D.card) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle A (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

theorem reserve : H1 := by
  intro V _ G _ e D
  let a (p : D) (i : Fin 2) := if i = 0 then p.val.1 else p.val.2
  have info (p : D) : e p.val.1 < e p.val.2 ∧
      G.Adj p.val.1 p.val.2 ∧ G.Adj p.val.2 p.val.1 :=
    (mem_filter.mp p.property).2
  have arcs (p : D) (z : V × V) (hz : z ∈ arcSet (a p)) :
      z = p.val ∨ z = p.val.swap := by
    obtain ⟨j, rfl⟩ := hz
    fin_cases j
    · left; rfl
    · right; rfl
  have bad (p q : D) (h : p.val = q.val.swap) : False := by
    have lt := (info p).1
    rw [h] at lt
    exact (info q).1.not_ge lt.le
  refine ⟨a, ?_, ?_, ?_⟩
  · intro p
    have ne : p.val.1 ≠ p.val.2 := fun h => (info p).1.ne (congrArg e h)
    refine ⟨le_rfl, ?_, ?_⟩
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp [a, ne, ne.symm] at *
    · intro j
      fin_cases j
      · exact (info p).2.1
      · exact (info p).2.2
  · intro p q hn
    apply Set.disjoint_left.mpr
    intro z hp hq
    rcases arcs p z hp with rfl | rfl <;> rcases arcs q _ hq with h | h
    · exact hn (Subtype.ext h)
    · exact bad p q h
    · exact bad q p h.symm
    · exact hn (Subtype.ext (congrArg Prod.swap h))
  · intro p z hz
    rcases arcs p z hz with rfl | rfl
    · exact (info p).2.2
    · exact (info p).2.1

theorem main : H1 → H2 →
    OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R1_H2_R2.H2 := by
  intro h1 h2 V _ _ _ G _ k loop ho hi one two reach
  let e := Fintype.equivFin V
  let D := univ.filter fun p : V × V =>
    e p.1 < e p.2 ∧ G.Adj p.1 p.2 ∧ G.Adj p.2 p.1
  let N := (k + 1).choose 2
  let J := Fin (N - D.card)
  obtain ⟨a, ca, da, rev⟩ := h1 V G e
  obtain ⟨len, b, cb, db⟩ := h2 V G k loop ho hi one two reach
  have sep (p : D) (j : J) : Disjoint (arcSet (a p)) (arcSet (b j)) := by
    apply Set.disjoint_left.mpr
    rintro _ ha ⟨t, rfl⟩
    exact ((cb j).2.2 t).2 (rev p _ ha)
  let C : (↥D ⊕ J) → (Σ m : ℕ, Fin m → V) :=
    Sum.elim (fun p => ⟨2, a p⟩) (fun j => ⟨len j, b j⟩)
  have good (x : ↥D ⊕ J) : IsDirectedCycle G (C x).2 := by
    cases x with
    | inl p => exact ca p
    | inr j => exact ⟨(cb j).1, (cb j).2.1, fun t => ((cb j).2.2 t).1⟩
  have apart (x y : ↥D ⊕ J) (hne : x ≠ y) :
      Disjoint (arcSet (C x).2) (arcSet (C y).2) := by
    rcases x with p | i <;> rcases y with q | j
    · exact da p q (fun h => hne (congrArg Sum.inl h))
    · exact sep p j
    · exact (sep q i).symm
    · exact db i j (fun h => hne (congrArg Sum.inr h))
  have count : Fintype.card (Fin N) ≤ Fintype.card (↥D ⊕ J) := by
    rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_coe]
    unfold J
    rw [Fintype.card_fin]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le count
  exact ⟨fun i => (C (f i)).1, fun i => (C (f i)).2, fun i => good (f i),
    fun i j h => apart _ _ (fun he => h (f.injective he))⟩

end OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R1_H2_R2_H2_R1
