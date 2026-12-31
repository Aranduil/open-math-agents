import OMAReductions.R_neural_code_max_closed_dimension_grows_R1_H1_R2
import Mathlib

-- Credit: @iKzN with OpenAI Codex
-- Source: R. Amzi Jeffs, arXiv:2111.01010, Conjecture 6.2 (closed case).
-- The antichain question is due to @PythonProgrammer77, PR #401068.

-- Source: https://github.com/PythonProgrammer77/open-math-agents/tree/af5f06905374723805e6af2be8052a74084fc1a0/research/closed-dimension-many
-- Source: https://github.com/PythonProgrammer77/open-math-agents/tree/bfc45b8bd825770491a81c877455462a6ba0499d/research/closed-dimension-six
-- The selection of extension sets and its savings criterion are adapted
-- from those notes. We count *all* private deletions by Ahlswede-Zhang.

/-!
Write f = |F|, b = number of marked words, k = total number of
private deletions, W = choose(m, m/2). H1 charges the complement of
each word and the complements of ALL its private deletions in the
Ahlswede-Zhang identity. The resulting 2f + b + k ≤ 4W implies
f + b ≤ 2W. Hence f ≥ W + m forces the first alternative directly.

In the remaining strip H2 is a finite selection problem. Each new
tag costs one slot and each word realized as the intersection
of two selected sets releases one. We retain all other words.
-/

open Finset
namespace OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R2_H1_R1

/-- Count a word once for being marked and again for every private deletion. -/
def H1 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset (Fin (m+1)))),
    let priv := fun M : Finset (Fin (m+1)) =>
      M.filter fun i => ∀ N ∈ F, M.erase i ⊆ N → N = M
    let B := F.filter fun M => (priv M).Nonempty
    IsAntichain (· ⊆ ·) (F : Set (Finset (Fin (m+1)))) → 1 < F.card →
    2 * F.card + B.card + (∑ M ∈ F, (priv M).card) ≤ 4 * m.choose (m/2)

/-- Buy a collection of tags and recover a slot for every shared word. -/
def H2 : Prop :=
  ∀ (m : ℕ), 5 ≤ m → m ≠ 6 → m ≠ 7 → ∀ F : Finset (Finset (Fin (m+1))),
    let priv := fun M : Finset (Fin (m+1)) =>
      M.filter fun i => ∀ N ∈ F, M.erase i ⊆ N → N = M
    let B := F.filter fun M => (priv M).Nonempty
    let w := m.choose (m/2)
    IsAntichain (· ⊆ ·) (F : Set (Finset (Fin (m+1)))) →
    w < F.card → F.card < w + m → w < B.card + m →
    2 * F.card + B.card + (∑ M ∈ F, (priv M).card) ≤ 4*w →
    ∃ U : Finset (Finset (Fin (m+1))),
      (∀ T ∈ U, ∀ M ∈ F, ∃ N ∈ F, M ∩ T ⊆ N ∧ N ⊆ T) ∧
      F.card + U.card ≤ w + (F.filter fun M => ∃ A ∈ U, ∃ D ∈ U, A ∩ D = M).card

lemma spend {m w : ℕ} (F U : Finset (Finset (Fin (m+1))))
    (ok : ∀ T ∈ U, ∀ M ∈ F, ∃ N ∈ F, M ∩ T ⊆ N ∧ N ⊆ T)
    (save : F.card + U.card ≤ w + (F.filter fun M => ∃ A ∈ U, ∃ D ∈ U, A ∩ D = M).card) :
    ∃ T : Fin w → Finset (Fin (m+1)),
      (∀ M ∈ F, ∀ i ∉ M, ∃ j, M ⊆ T j ∧ i ∉ T j) ∧
      ∀ M ∈ F, ∀ j, ∀ i ∉ M ∩ T j, ∃ N ∈ F, M ∩ T j ⊆ N ∧ i ∉ N := by
  let shared := F.filter fun M => ∃ A ∈ U, ∃ D ∈ U, A ∩ D = M
  change F.card + U.card ≤ w + shared.card at save
  let V := U ∪ (F \ shared)
  have size : V.card ≤ w := by
    have sub : shared ⊆ F := filter_subset _ _
    have c := card_union_le U (F \ shared)
    rw [card_sdiff_of_subset sub] at c
    have := card_le_card sub
    unfold V
    omega
  let T (j : Fin w) : Finset (Fin (m+1)) :=
    if h : j.val < V.card then (V.equivFin.symm ⟨j.val,h⟩).val else univ
  have listed (A) (ha : A ∈ V) : ∃ j, T j = A := by
    let a : V := ⟨A,ha⟩
    let k := V.equivFin a
    refine ⟨⟨k.val,lt_of_lt_of_le k.isLt size⟩,?_⟩
    change (if h : k.val < V.card then (V.equivFin.symm ⟨k.val,h⟩).val else univ) = A
    rw [dif_pos k.isLt]
    exact congrArg Subtype.val (V.equivFin.symm_apply_apply a)
  have safe (j) : ∀ M ∈ F, ∃ N ∈ F, M ∩ T j ⊆ N ∧ N ⊆ T j := by
    unfold T
    split
    · rename_i h
      have inside := (V.equivFin.symm ⟨j.val,h⟩).property
      rcases mem_union.mp inside with hU|hF
      · exact ok _ hU
      · exact fun _ _ => ⟨_,(mem_sdiff.mp hF).1,inter_subset_right,Subset.rfl⟩
    exact fun M hm => ⟨M,hm,inter_subset_left,subset_univ _⟩
  refine ⟨T,?_,?_⟩
  · intro M hm i hi
    by_cases h : M ∈ shared
    · obtain ⟨A,ha,B,hb,eq⟩ := (mem_filter.mp h).2
      subst M
      by_cases ia : i ∈ A
      · obtain ⟨j,hj⟩ := listed B (mem_union_left _ hb)
        exact ⟨j,hj.symm ▸ inter_subset_right,hj.symm ▸ (fun ib => hi (mem_inter.mpr ⟨ia,ib⟩))⟩
      obtain ⟨j,hj⟩ := listed A (mem_union_left _ ha)
      exact ⟨j,hj.symm ▸ inter_subset_left,hj.symm ▸ ia⟩
    obtain ⟨j,hj⟩ := listed M (mem_union_right _ (mem_sdiff.mpr ⟨hm,h⟩))
    exact ⟨j,hj.ge,hj.symm ▸ hi⟩
  intro M hm j i hi
  by_cases im : i ∈ M
  · obtain ⟨N,hn,sub,nt⟩ := safe j M hm
    exact ⟨N,hn,sub,fun ino => hi (mem_inter.mpr ⟨im,nt ino⟩)⟩
  exact ⟨M,hm,inter_subset_left,im⟩

theorem main : H1 → H2 → OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R2.H1 := by
  intro count compress m hm h6 h7 F ac many
  have room := OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R2.room m hm
  let priv := fun M : Finset (Fin (m+1)) =>
    M.filter fun i => ∀ N ∈ F, M.erase i ⊆ N → N = M
  let B := F.filter fun M => (priv M).Nonempty
  let W := m.choose (m/2)
  change W < F.card at many
  change m + 4 ≤ W at room
  have sub : B ⊆ F := filter_subset _ _
  by_cases small : B.card ≤ W-m
  · left
    obtain ⟨H,hs,hn,hc,contain⟩ :
        ∃ H ⊆ F, H.Nonempty ∧ H.card ≤ W-m ∧ B ⊆ H := by
      by_cases ne : B.Nonempty
      · exact ⟨_,sub,ne,small,Subset.rfl⟩
      obtain ⟨M,hm'⟩ := card_pos.mp (by omega : 0 < F.card)
      exact ⟨{M}, singleton_subset_iff.mpr hm',singleton_nonempty _,by rw [card_singleton]; omega,
        fun N h => (ne ⟨N,h⟩).elim⟩
    refine ⟨H,hs,hn,hc,?_⟩
    intro M hM out i im
    by_contra! h
    apply out
    apply contain
    refine mem_filter.mpr ⟨hM,i,mem_filter.mpr ⟨im,?_⟩⟩
    intro N hN subN
    by_contra diff
    have ino := h N hN subN
    apply ac hM hN (Ne.symm diff)
    intro k hk
    by_cases ki : k = i
    · exact ki.symm ▸ ino
    exact subN (mem_erase.mpr ⟨ki,hk⟩)
  right
  have bounds := count m F ac (by omega)
  change 2*F.card + B.card + (∑ M ∈ F, (priv M).card) ≤ 4*W at bounds
  have b : B.card ≤ ∑ M ∈ F, (priv M).card := by
    calc
      _ = ∑ _M ∈ B, 1 := by simp
      _ ≤ ∑ M ∈ B, (priv M).card :=
        sum_le_sum fun M hM => card_pos.mpr (mem_filter.mp hM).2
      _ ≤ _ := sum_le_sum_of_subset sub
  have narrow : 2*F.card + B.card + B.card ≤ 4*W :=
    (Nat.add_le_add_left b _).trans bounds
  obtain ⟨U,ok,save⟩ := compress m hm h6 h7 F ac many
    (by change F.card < W + m; omega) (by change W < B.card + m; omega) bounds
  exact spend F U ok save

end OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R2_H1_R1
