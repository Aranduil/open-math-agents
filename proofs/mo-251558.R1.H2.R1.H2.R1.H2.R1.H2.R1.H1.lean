import OMAReductions.R_mo_251558_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step mo-251558.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction mo-251558.R1.H2.R1.H2.R1.H2.R1.H2.R1

/-!
# Parity subgraph construction (step `mo-251558.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`)

Given a walk `M` from `a` to `b` in `G`, a parity set `X`, and a family of outside vertices `L`
each assigned a pair `N o` of neighbors in `M.support` such that every internal vertex `u` of `M`
is hit an odd number of times iff `u ∉ X`, define the spanning subgraph `B` whose edges are those
of `M` together with the pairs `s(o, u)` for `o ∈ L` and `u ∈ N o`.

Deleting the edges of `M` leaves a bipartite graph between `L` and `M.support`. In any connected
component `C` avoiding both `a` and `b`, every `o ∈ C ∩ L` has both elements of `N o` in
`C ∩ M.support`, and every `u ∈ C ∩ M.support` receives all of its incidences from `C ∩ L`.
Double counting the incidences between `C ∩ L` and `C ∩ M.support` shows that the sum of degrees on
`C ∩ M.support` equals `2 * (C ∩ L).card`; reducing modulo 2 shows that
`{z ∈ M.support | z ∉ X ∧ H.Reachable y z}` has even cardinality.
-/

open SimpleGraph Finset

theorem OMA.solution : OMA.R_mo_251558_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G a b M X L N hN hodd
  classical
  let B : SimpleGraph V :=
    { Adj := fun u v => s(u, v) ∈ M.edges ∨ (u ∈ L ∧ v ∈ N u) ∨ (v ∈ L ∧ u ∈ N v)
      symm := ⟨by
        intro u v h
        rcases h with h | h | h
        · left; simpa [Sym2.eq_swap] using h
        · right; right; exact h
        · right; left; exact h⟩
      loopless := ⟨by
        intro u h
        rcases h with h | ⟨hu, hnu⟩ | ⟨hu, hnu⟩
        · exact G.loopless.irrefl u (M.adj_of_mem_edges h)
        · exact (hN u hu).1 ((hN u hu).2.2 u hnu).1
        · exact (hN u hu).1 ((hN u hu).2.2 u hnu).1⟩ }
  have hB_le : B ≤ G := by
    intro u v h
    rcases h with h | ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact M.adj_of_mem_edges h
    · exact ((hN u hu).2.2 v hv).2
    · exact ((hN v hv).2.2 u hu).2.symm
  have hM_sub : ∀ e ∈ M.edges, e ∈ B.edgeSet := by
    intro e he
    refine Sym2.ind (fun u v huv => ?_) e he
    exact Or.inl huv
  have hoff : ∀ u v, B.Adj u v → s(u, v) ∉ M.edges →
      ((u ∈ L ∧ v ∈ N u) ∨ (v ∈ L ∧ u ∈ N v)) := by
    intro u v huv hne
    exact huv.resolve_left hne
  refine ⟨B, hB_le, hM_sub, hoff, ?_⟩
  intro y hya hyb
  let H := B.deleteEdges {e | e ∈ M.edges}
  let C : Finset V := Finset.univ.filter fun z => H.Reachable y z
  let S : Finset V := C.filter fun o => o ∈ L
  let T : Finset V := C.filter fun u => u ∈ M.support
  have hH_adj : ∀ u v, H.Adj u v ↔ ((u ∈ L ∧ v ∈ N u) ∨ (v ∈ L ∧ u ∈ N v)) := by
    intro u v
    constructor
    · intro h
      have h' := (SimpleGraph.deleteEdges_adj).mp h
      exact hoff u v h'.1 h'.2
    · intro h
      refine (SimpleGraph.deleteEdges_adj).mpr ⟨Or.inr h, ?_⟩
      intro hm
      rcases h with ⟨hu, _⟩ | ⟨hv, _⟩
      · exact (hN u hu).1 (M.fst_mem_support_of_mem_edges hm)
      · exact (hN v hv).1 (M.snd_mem_support_of_mem_edges hm)
  have hsum : ∑ u ∈ T, (L.filter fun o => u ∈ N o).card = 2 * S.card := by
    have h1 : ∀ u ∈ T, (L.filter fun o => u ∈ N o) = S.filter fun o => u ∈ N o := by
      intro u hu
      ext o
      simp only [Finset.mem_filter, S, C, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hoL, huN⟩
        have hru : H.Reachable y u := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
        have hao : H.Adj u o := (hH_adj u o).mpr (Or.inr ⟨hoL, huN⟩)
        exact ⟨⟨hru.trans hao.reachable, hoL⟩, huN⟩
      · rintro ⟨⟨_, hoL⟩, huN⟩
        exact ⟨hoL, huN⟩
    have h2 : ∀ o ∈ S, (T.filter fun u => u ∈ N o) = N o := by
      intro o ho
      ext u
      simp only [Finset.mem_filter, T, C, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro huN
        have hro : H.Reachable y o := (Finset.mem_filter.mp (Finset.mem_filter.mp ho).1).2
        have hoL : o ∈ L := (Finset.mem_filter.mp ho).2
        have hao : H.Adj o u := (hH_adj o u).mpr (Or.inl ⟨hoL, huN⟩)
        exact ⟨⟨hro.trans hao.reachable, ((hN o hoL).2.2 u huN).1⟩, huN⟩
    calc
      ∑ u ∈ T, (L.filter fun o => u ∈ N o).card
          = ∑ u ∈ T, (S.filter fun o => u ∈ N o).card :=
            Finset.sum_congr rfl fun u hu => by rw [h1 u hu]
      _ = ∑ u ∈ T, ∑ o ∈ S, if u ∈ N o then (1 : ℕ) else 0 := by
            simp_rw [Finset.card_filter]
      _ = ∑ o ∈ S, ∑ u ∈ T, if u ∈ N o then (1 : ℕ) else 0 :=
            Finset.sum_comm
      _ = ∑ o ∈ S, (T.filter fun u => u ∈ N o).card := by
            simp_rw [← Finset.card_filter]
      _ = ∑ o ∈ S, (N o).card :=
            Finset.sum_congr rfl fun o ho => by rw [h2 o ho]
      _ = ∑ _o ∈ S, 2 :=
            Finset.sum_congr rfl fun o ho => (hN o (Finset.mem_filter.mp ho).2).2.1
      _ = 2 * S.card := by simp [mul_comm]
  have heven_filter : Even (T.filter fun u => Odd (L.filter fun o => u ∈ N o).card).card := by
    have hmod : (∑ u ∈ T, (L.filter fun o => u ∈ N o).card) % 2 =
        (T.filter fun u => Odd (L.filter fun o => u ∈ N o).card).card % 2 := by
      have : ∀ (s : Finset V) (f : V → ℕ),
          (∑ u ∈ s, f u) % 2 = (s.filter fun u => Odd (f u)).card % 2 := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | @insert x s hx ih =>
          rw [Finset.sum_insert hx, Finset.filter_insert]
          by_cases hox : Odd (f x)
          · rw [if_pos hox, Finset.card_insert_of_notMem (by simp [hx])]
            rcases hox with ⟨k, hk⟩
            omega
          · rw [if_neg hox]
            have hex : Even (f x) := Nat.not_odd_iff_even.mp hox
            rcases hex with ⟨k, hk⟩
            omega
      exact this T _
    rw [Nat.even_iff]
    rw [← hmod, hsum]
    omega
  have hset_eq : {z | z ∈ M.support ∧ z ∉ X ∧ H.Reachable y z} =
      ((T.filter fun u => Odd (L.filter fun o => u ∈ N o).card) : Set V) := by
    ext z
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, T, C, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hzm, hzx, hrz⟩
      have hza : z ≠ a := by rintro rfl; exact hya hrz
      have hzb : z ≠ b := by rintro rfl; exact hyb hrz
      exact ⟨⟨hrz, hzm⟩, (hodd z hzm hza hzb).mpr hzx⟩
    · rintro ⟨⟨hrz, hzm⟩, ho⟩
      have hza : z ≠ a := by rintro rfl; exact hya hrz
      have hzb : z ≠ b := by rintro rfl; exact hyb hrz
      exact ⟨hzm, (hodd z hzm hza hzb).mp ho, hrz⟩
  rw [hset_eq, Set.ncard_coe_finset]
  exact heven_filter
