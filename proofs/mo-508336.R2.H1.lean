import OMAReductions.R_mo_508336_R2
import Mathlib

-- Credit: @bigdegenenergy.

namespace OMA.CyclicH1

open OMA.S_mo_508336 (cyclicGraph)
open SimpleGraph

private lemma square {V : Type*} {G : SimpleGraph V} {p q r s : V}
    (hpq : G.Adj p q) (hqr : G.Adj q r) (hrs : G.Adj r s) (hsp : G.Adj s p)
    (hpr : p ≠ r) (hqs : q ≠ s) : ¬ (cycleGraph 4).Free G := by
  have hpq' := hpq.symm
  have hqr' := hqr.symm
  have hrs' := hrs.symm
  have hsp' := hsp.symm
  have n₁ := hpq.ne
  have n₂ := hqr.ne
  have n₃ := hrs.ne
  have n₄ := hsp.ne
  let f : Fin 4 → V := ![p, q, r, s]
  intro hfree
  apply hfree
  refine ⟨{ toHom := { toFun := f, map_rel' := ?_ }, injective' := ?_ }⟩
  · intro i j h
    fin_cases i <;> fin_cases j
    all_goals first | (simp [f]; assumption) | (exfalso; revert h; decide)
  · change Function.Injective f
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f, eq_comm]

private lemma edges_le {N : ℕ} [NeZero N] {A B C : Finset (ZMod N)}
    {G : SimpleGraph (Fin 3 × ZMod N)} (hle : G ≤ cyclicGraph A)
    (hB : ∀ x a, G.Adj (2, x + a) (1, x) → a ∈ B)
    (hC : ∀ x a, G.Adj (0, x - a) (1, x) → a ∈ C) :
    G.edgeSet.ncard ≤ N * (B.card + C.card) := by
  let f : ZMod N × ZMod N → Sym2 (Fin 3 × ZMod N) :=
    fun p => s((2, p.1 + p.2), (1, p.1))
  let g : ZMod N × ZMod N → Sym2 (Fin 3 × ZMod N) :=
    fun p => s((0, p.1 - p.2), (1, p.1))
  let S : Set (Sym2 (Fin 3 × ZMod N)) := f '' (Set.univ ×ˢ (B : Set (ZMod N)))
  let T : Set (Sym2 (Fin 3 × ZMod N)) := g '' (Set.univ ×ˢ (C : Set (ZMod N)))
  have horient (u v : Fin 3 × ZMod N) (h : G.Adj u v) (hv : v.1 = 1)
      (hu : (u.1 = 2 ∧ ∃ a ∈ A, v.2 = u.2 - a) ∨
        (u.1 = 0 ∧ ∃ a ∈ A, v.2 = u.2 + a)) : s(u, v) ∈ S ∪ T := by
    rcases u with ⟨i, x⟩
    rcases v with ⟨j, y⟩
    change j = 1 at hv
    subst j
    rcases hu with ⟨hi, a, _, ha⟩ | ⟨hi, a, _, ha⟩
    · change i = 2 at hi
      subst i
      have hx : y + a = x := eq_sub_iff_add_eq.mp ha
      apply Or.inl
      refine ⟨(y, a), ⟨Set.mem_univ _, hB y a ?_⟩, ?_⟩
      · simpa only [hx] using h
      · simp [f, hx]
    · change i = 0 at hi
      subst i
      have hx : y - a = x := sub_eq_iff_eq_add.mpr ha
      apply Or.inr
      refine ⟨(y, a), ⟨Set.mem_univ _, hC y a ?_⟩, ?_⟩
      · simpa only [hx] using h
      · simp [g, hx]
  have hedge : G.edgeSet ⊆ S ∪ T := by
    intro e
    refine Sym2.inductionOn e ?_
    intro u v h
    have hadj : G.Adj u v := h
    have hamb := hle hadj
    rw [cyclicGraph, SimpleGraph.fromRel_adj] at hamb
    rcases hamb.2 with ⟨hv, hu⟩ | ⟨hu, hv⟩
    · exact horient u v hadj hv hu
    · simpa only [Sym2.eq_swap] using horient v u hadj.symm hu hv
  calc
    G.edgeSet.ncard ≤ (S ∪ T).ncard := Set.ncard_le_ncard hedge
    _ ≤ S.ncard + T.ncard := Set.ncard_union_le _ _
    _ ≤ ((Set.univ : Set (ZMod N)) ×ˢ (B : Set (ZMod N))).ncard +
        ((Set.univ : Set (ZMod N)) ×ˢ (C : Set (ZMod N))).ncard :=
      Nat.add_le_add (Set.ncard_image_le (f := f)) (Set.ncard_image_le (f := g))
    _ = _ := by simp [Set.ncard_prod, Nat.card_eq_fintype_card, ZMod.card, Nat.mul_add]

private lemma invariant_bound (N : ℕ) (hN : 0 < N) (A : Finset (ZMod N))
    (G : SimpleGraph (Fin 3 × ZMod N)) (hle : G ≤ cyclicGraph A)
    (hfree : (cycleGraph 4).Free G)
    (htrans : ∀ (u v : Fin 3 × ZMod N) (t : ZMod N), G.Adj u v →
      G.Adj (u.1, u.2 + t) (v.1, v.2 + t)) :
    G.edgeSet.ncard ≤ N * (A.card + 1) := by
  classical
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  let B := A.filter (fun a => G.Adj (2, a) (1, 0))
  let C := A.filter (fun a => G.Adj (0, -a) (1, 0))
  have up_mem (x a : ZMod N) (h : G.Adj (2, x + a) (1, x)) : a ∈ B := by
    have hA : a ∈ A := by
      have hh := hle h
      simpa [cyclicGraph, SimpleGraph.fromRel_adj, Prod.mk.injEq,
        sub_eq_iff_eq_add, eq_comm (a := x)] using hh
    exact Finset.mem_filter.mpr ⟨hA, by
      simpa [add_comm x a, add_assoc] using htrans _ _ (-x) h⟩
  have down_mem (x a : ZMod N) (h : G.Adj (0, x - a) (1, x)) : a ∈ C := by
    have hA : a ∈ A := by
      have hh := hle h
      simp [cyclicGraph, SimpleGraph.fromRel_adj, Prod.mk.injEq] at hh
      obtain ⟨b, hb, he⟩ := hh
      have hab : a = b := add_left_cancel ((sub_add_cancel x a).trans he)
      rwa [hab]
    exact Finset.mem_filter.mpr ⟨hA, by
      simpa [sub_eq_add_neg, add_comm x (-a), add_assoc] using htrans _ _ (-x) h⟩
  have up_adj (x a : ZMod N) (ha : a ∈ B) : G.Adj (2, x + a) (1, x) := by
    have hb := (Finset.mem_filter.mp ha).2
    simpa [add_comm x a] using htrans _ _ x hb
  have down_adj (x a : ZMod N) (ha : a ∈ C) : G.Adj (0, x - a) (1, x) := by
    have hc := (Finset.mem_filter.mp ha).2
    simpa [sub_eq_add_neg, add_comm x (-a)] using htrans _ _ x hc
  have hinter : (B ∩ C).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra hab
    obtain ⟨haB, haC⟩ := Finset.mem_inter.mp ha
    obtain ⟨hbB, hbC⟩ := Finset.mem_inter.mp hb
    have e₁ : G.Adj (2, a + b) (1, a) := up_adj a b hbB
    have e₂ : G.Adj (0, 0) (1, a) := by simpa using down_adj a a haC
    have e₃ : G.Adj (0, 0) (1, b) := by simpa using down_adj b b hbC
    have e₄ : G.Adj (2, a + b) (1, b) := by simpa [add_comm] using up_adj b a haB
    exact square e₁ e₂.symm e₃ e₄.symm
      (fun h => (by decide : (2 : Fin 3) ≠ 0) (congrArg Prod.fst h))
      (fun h => hab (congrArg Prod.snd h)) hfree
  have hunion : (B ∪ C).card ≤ A.card := Finset.card_le_card <|
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum := Finset.card_inter_add_card_union B C
  exact (edges_le hle up_mem down_mem).trans (Nat.mul_le_mul_left N (by omega))

end OMA.CyclicH1

theorem OMA.solution : OMA.R_mo_508336_R2.H1 := by
  intro N hN A G hle hfree htrans
  exact OMA.CyclicH1.invariant_bound N hN A G hle hfree htrans
