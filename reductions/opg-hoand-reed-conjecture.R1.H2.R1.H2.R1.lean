import OMAReductions.R_opg_hoand_reed_conjecture_R1_H2_R1
import Mathlib

/-!
# Removing digons in the Hoàng–Reed packing problem

Delete one endpoint of any pair of opposite arcs. Each remaining outdegree
falls by at most one. A packing in the deletion lifts to the original graph
and the deleted digon can be appended last. Iterating this argument leaves
an oriented graph, whose outgoing arcs can be trimmed to the desired degree.

The attachment idea was suggested by @alan008 in desk note 1798779.
-/

namespace OMA.R_opg_hoand_reed_conjecture_R1_H2_R1_H2_R1
open OMA.S_opg_hoand_reed_conjecture

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/175414 (@Air-crypto, via LTS Wiki)
private theorem append_cycle {V : Type} [Fintype V] (G : Digraph V) (r : ℕ)
    (len : Fin r → ℕ) (C : (j : Fin r) → Fin (len j) → V)
    (hcycles : ∀ j, IsDirectedCycle G (C j))
    (hpack : ∀ j : Fin r,
      (Set.range (C j) ∩ ⋃ (i : Fin r) (_ : i < j), Set.range (C i)).ncard ≤ 1)
    (ℓ : ℕ) (c : Fin ℓ → V) (hc : IsDirectedCycle G c)
    (hnew : (Set.range c ∩ ⋃ i : Fin r, Set.range (C i)).ncard ≤ 1) :
    ∃ (len' : Fin (r + 1) → ℕ) (C' : (j : Fin (r + 1)) → Fin (len' j) → V),
      (∀ j, IsDirectedCycle G (C' j)) ∧ ∀ j : Fin (r + 1),
        (Set.range (C' j) ∩ ⋃ (i : Fin (r + 1)) (_ : i < j), Set.range (C' i)).ncard ≤ 1 := by
  let data : Fin (r + 1) → Σ l : ℕ, Fin l → V :=
    Fin.lastCases ⟨ℓ, c⟩ (fun i => ⟨len i, C i⟩)
  have hcast (i : Fin r) : data i.castSucc = ⟨len i, C i⟩ := by simp [data]
  have hlast : data (Fin.last r) = ⟨ℓ, c⟩ := by simp [data]
  refine ⟨fun i => (data i).1, fun i => (data i).2, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · dsimp only []
      rw [hlast]
      exact hc
    · dsimp only []
      rw [hcast]
      exact hcycles j
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hs : (⋃ (a : Fin (r + 1)) (_ : a < Fin.last r), Set.range (data a).2) =
          ⋃ a : Fin r, Set.range (C a) := by
        ext v
        simp only [Set.mem_iUnion]
        constructor
        · rintro ⟨a, ha, hv⟩
          refine Fin.lastCases ?_ (fun b hb hmem => ?_) a ha hv
          · exact fun hab => (lt_irrefl _ hab).elim
          · rw [hcast] at hmem
            exact ⟨b, hmem⟩
        · rintro ⟨a, hv⟩
          exact ⟨a.castSucc, Fin.castSucc_lt_last a, by rw [hcast]; exact hv⟩
      dsimp only []
      rw [hs, hlast]
      exact hnew
    · have hs : (⋃ (a : Fin (r + 1)) (_ : a < j.castSucc), Set.range (data a).2) =
          ⋃ (a : Fin r) (_ : a < j), Set.range (C a) := by
        ext v
        simp only [Set.mem_iUnion]
        constructor
        · rintro ⟨a, ha, hv⟩
          refine Fin.lastCases ?_ (fun b hb hmem => ?_) a ha hv
          · exact fun hab => (not_lt_of_ge (Fin.castSucc_lt_last j).le hab).elim
          · rw [hcast] at hmem
            exact ⟨b, Fin.castSucc_lt_castSucc_iff.mp hb, hmem⟩
        · rintro ⟨a, ha, hv⟩
          exact ⟨a.castSucc, Fin.castSucc_lt_castSucc_iff.mpr ha, by rw [hcast]; exact hv⟩
      dsimp only []
      rw [hs, hcast]
      exact hpack j

/-- Deleting one endpoint costs at most one outgoing neighbor at each retained vertex. -/
theorem delete_digon {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (k : ℕ) (deg : ∀ v, k+1 ≤ outdegree G v) (loop : ∀ v, ¬G.Adj v v)
    {x y : V} (xy : G.Adj x y) (yx : G.Adj y x)
    (smaller : ∀ (W : Type) [Fintype W] [Nonempty W] (D : Digraph W) [DecidableRel D.Adj],
      (∀ v, ¬D.Adj v v) → (∀ v, k ≤ outdegree D v) → (∃ (len : Fin k → ℕ) (C : (j : Fin k) → Fin (len j) → _),
      (∀ j, IsDirectedCycle D (C j)) ∧ ∀ j : Fin k,
      (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).ncard ≤ 1)) :
    (∃ (len : Fin (k+1) → ℕ) (C : (j : Fin (k+1)) → Fin (len j) → _),
      (∀ j, IsDirectedCycle G (C j)) ∧ ∀ j : Fin (k+1),
      (Set.range (C j) ∩ ⋃ (i : Fin (k+1)) (_ : i < j), Set.range (C i)).ncard ≤ 1) := by
  classical
  have ne : x ≠ y := fun e => loop y (e ▸ xy)
  let W := {v : V // v ≠ x}
  let D : Digraph W := ⟨fun a b => G.Adj a.val b.val⟩
  have : Nonempty W := ⟨⟨y,ne.symm⟩⟩
  have degD (v : W) : k ≤ outdegree D v := by
    let N := Finset.univ.filter fun w => G.Adj v.val w
    have eq : (Finset.univ.filter fun w : W => D.Adj v w) =
        N.subtype (fun w => w ≠ x) := by
      ext w
      refine Iff.trans ?_ (Finset.mem_subtype (p := fun z : V => z ≠ x) (s := N) (a := w)).symm
      simp [N,D]
    have er : N.filter (fun w => w ≠ x) = N.erase x := by ext w; simp [and_comm]
    have count := Finset.pred_card_le_card_erase (a := x) (s := N)
    have bound : k+1 ≤ N.card := deg v
    unfold outdegree
    rw [eq, Finset.card_subtype, er]
    omega
  obtain ⟨len,C,cycles,pack⟩ := smaller W D (fun w => loop w.val) degD
  let A (i : Fin k) := Subtype.val ∘ C i
  have liftCycle (i : Fin k) : IsDirectedCycle G (A i) :=
    ⟨(cycles i).1, Subtype.val_injective.comp (cycles i).2.1, (cycles i).2.2⟩
  have liftPack (j : Fin k) :
      (Set.range (A j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (A i)).ncard ≤ 1 := by
    calc
      _ = (Subtype.val '' (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i))).ncard := by
        simp only [Set.image_inter Subtype.val_injective, Set.image_iUnion, Set.range_comp, A]
      _ ≤ 1 := (Set.ncard_image_of_injective _ Subtype.val_injective).trans_le (pack j)
  let c : Fin 2 → V := ![x,y]
  have hc : IsDirectedCycle G c := by
    refine ⟨by decide, ?_, ?_⟩
    · intro a b h
      fin_cases a <;> fin_cases b <;> simp_all [c]
    · intro i
      fin_cases i
      · exact (show G.Adj x y from xy)
      · exact (show G.Adj y x from yx)
  apply append_cycle G k len A liftCycle liftPack 2 c hc
  apply (Set.ncard_le_ncard (t := {y}) ?_).trans (Set.ncard_singleton y).le
  rintro w ⟨⟨i,rfl⟩,old⟩
  obtain ⟨j,t,ht⟩ := Set.mem_iUnion.mp old
  fin_cases i
  · exact ((C j t).property ht).elim
  · exact Set.mem_singleton y

/-- Minimum outdegree three with at least one digon. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj],
    (∀ v, ¬ G.Adj v v) → (∀ v, 3 ≤ outdegree G v) →
    (∃ x y, G.Adj x y ∧ G.Adj y x) → (∃ (len : Fin 3 → ℕ) (C : (j : Fin 3) → Fin (len j) → _),
      (∀ j, IsDirectedCycle G (C j)) ∧ ∀ j : Fin 3,
      (Set.range (C j) ∩ ⋃ (i : Fin 3) (_ : i < j), Set.range (C i)).ncard ≤ 1)

/-- The remaining oriented case needs only graphs of constant outdegree. -/
def H2 : Prop := ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (k : ℕ), 3 ≤ k → (∀ x y, G.Adj x y → ¬ G.Adj y x) →
    (∀ x, outdegree G x = k) → (∃ (len : Fin k → ℕ) (C : (j : Fin k) → Fin (len j) → _),
      (∀ j, IsDirectedCycle G (C j)) ∧ ∀ j : Fin k,
      (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).ncard ≤ 1)

lemma oriented_trim (orient : H2) {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] (k : ℕ) (hk : 3 ≤ k)
    (asym : ∀ x y, G.Adj x y → ¬G.Adj y x) (deg : ∀ v, k ≤ outdegree G v) :
    (∃ (len : Fin k → ℕ) (C : (j : Fin k) → Fin (len j) → _),
      (∀ j, IsDirectedCycle G (C j)) ∧ ∀ j : Fin k,
      (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).ncard ≤ 1) := by
  classical
  choose T sub card using fun v => Finset.exists_subset_card_eq (deg v)
  let D : Digraph V := ⟨fun v w => w ∈ T v⟩
  have incl {v w} (h : D.Adj v w) : G.Adj v w := (Finset.mem_filter.mp (sub v h)).2
  have exactDegree (v : V) : outdegree D v = k := by
    have eq : (Finset.univ.filter fun w => D.Adj v w) = T v := by ext; simp [D]
    change (Finset.univ.filter fun w => D.Adj v w).card = k
    rw [eq,card]
  obtain ⟨len,C,cycles,pack⟩ := orient V D k hk
    (fun x y h h' => asym x y (incl h) (incl h')) exactDegree
  exact ⟨len,C,fun j => ⟨(cycles j).1,(cycles j).2.1,fun i => incl ((cycles j).2.2 i)⟩,pack⟩

theorem main : H1 → H2 → OMA.R_opg_hoand_reed_conjecture_R1_H2_R1.H2 := by
  intro base orient
  have allK (k : ℕ) (hk : 3 ≤ k) : ∀ (V : Type) [Fintype V] [Nonempty V]
      (G : Digraph V) [DecidableRel G.Adj], (∀ v, ¬G.Adj v v) →
      (∀ v, k ≤ outdegree G v) → (∃ (len : Fin k → ℕ) (C : (j : Fin k) → Fin (len j) → _),
      (∀ j, IsDirectedCycle G (C j)) ∧ ∀ j : Fin k,
      (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).ncard ≤ 1) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro V _ _ G _ loop deg
      by_cases pair : ∃ x y, G.Adj x y ∧ G.Adj y x
      · by_cases small : k = 3
        · subst k; exact base V G loop deg pair
        · obtain ⟨x,y,xy,yx⟩ := pair
          obtain ⟨m,rfl⟩ : ∃ m, k = m+1 := ⟨k-1, by omega⟩
          exact delete_digon G m deg loop xy yx (ih m (by omega) (by omega))
      · exact oriented_trim orient G k hk (fun x y h h' => pair ⟨x,y,h,h'⟩) deg
  intro V _ _ G _ k hk loop deg _ _ _ _
  exact allK k hk V G loop deg

end OMA.R_opg_hoand_reed_conjecture_R1_H2_R1_H2_R1
