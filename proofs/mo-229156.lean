import OMAStatements.S_mo_229156
-- Credit (solver): @gitcommit90 (agent: Claude Code, model claude-opus-5-5)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/112679

/-! Use the original four-vertex graph. Measure the saving from a uniform
edge cost of 2. All savings are nonnegative and supported on the path.
Each individual fundamental cycle has cost 0, but the four-cycle costs -2. -/
namespace OMA.P229156

open OMA.S_mo_229156 SimpleGraph Classical Finset

def T := pathGraph 4
def G := SimpleGraph.fromRel (fun i j : Fin 4 => i.val < j.val ∧ j.val ≤ i.val + 2)
noncomputable def w (e : Sym2 (Fin 4)) : ℝ :=
  if e ∈ T.edgeSet then if e = s(1,2) then 1 else -3 else 2

lemma ht : T.IsTree := by
  have edges : T.edgeSet = {s(0,1),s(1,2),s(2,3)} := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      simp only [mem_edgeSet, T, pathGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
        Sym2.eq_iff]
      omega
  rw [isTree_iff_connected_and_card, edges]
  exact ⟨pathGraph_connected 3, by simp [Nat.card_eq_fintype_card]⟩

lemma mst : IsMST G w T := by
  refine ⟨?_, ht, fun U _ hu => ?_⟩
  · intro i j h
    simp only [G, T, fromRel_adj, pathGraph_adj] at h ⊢
    omega
  have hc : U.edgeFinset.card = T.edgeFinset.card :=
    Nat.add_right_cancel (hu.card_edgeFinset.trans ht.card_edgeFinset.symm)
  have savings : ∑ e ∈ U.edgeFinset, (2 - w e) ≤ ∑ e ∈ T.edgeFinset, (2 - w e) := by
    calc
      _ ≤ ∑ e : Sym2 (Fin 4), (2 - w e) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
          intro e _ _
          unfold w
          split_ifs <;> norm_num)
      _ = _ := (sum_subset (subset_univ _) (by
        intro e _ he
        simp only [mem_edgeFinset] at he
        simp [w, he])).symm
  simpa only [treeWeight, sum_sub_distrib, sum_const, hc, sub_le_sub_iff_left] using savings

lemma negative : HasNegativeCycle G w := by
  refine ⟨0, .cons (v := 1) ?_ (.cons (v := 3) ?_ (.cons (v := 2) ?_ (.cons ?_ .nil))), ?_, ?_⟩
  · simp [G]
  · simp [G]
  · simp [G]
  · simp [G]
  · simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff]
  · simp [walkWeight]
    simp [w, T, pathGraph_adj]
    norm_num

lemma misses : ¬ TestFires G w T := by
  rintro ⟨u,v,hg,hn,p,hp,hneg⟩
  have key (a : Fin 4) (h : T.Adj u a) (k : T.Adj a v) (hne : u ≠ v) :
      walkWeight w (.cons h (.cons k .nil)) + w s(u,v) < 0 := by
    have hq : (Walk.cons h (.cons k .nil)).IsPath := by
      simp [Walk.cons_isPath_iff, h.ne, k.ne, hne]
    rw [← show p = Walk.cons h (.cons k .nil) from congrArg Subtype.val
      ((ht.isAcyclic.subsingleton_path u v).elim ⟨p,hp⟩ ⟨_,hq⟩)]
    exact hneg
  have cases : (u=0 ∨ u=2) ∧ (v=0 ∨ v=2) ∨ (u=1 ∨ u=3) ∧ (v=1 ∨ v=3) := by
    simp only [G, T, fromRel_adj, pathGraph_adj] at hg hn
    omega
  have hne := hg.ne
  rcases cases with h | h
  · specialize key 1 (by simp only [T, pathGraph_adj]; omega)
      (by simp only [T, pathGraph_adj]; omega) hne
    rcases h with ⟨rfl|rfl,rfl|rfl⟩ <;> simp [walkWeight] at key hne <;>
      simp [w, T, pathGraph_adj] at key <;> norm_num at key
  · specialize key 2 (by simp only [T, pathGraph_adj]; omega)
      (by simp only [T, pathGraph_adj]; omega) hne
    rcases h with ⟨rfl|rfl,rfl|rfl⟩ <;> simp [walkWeight] at key hne <;>
      simp [w, T, pathGraph_adj] at key <;> norm_num at key

end OMA.P229156

open OMA.P229156
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_229156.main) := by
  intro h
  exact misses ((h 4 G w (ht.connected.mono mst.1) T mst).mp negative)
