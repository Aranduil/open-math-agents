import OMAStatements.S_arxiv_2506_21383_c2

open OMA.S_arxiv_2506_21383_c2
open scoped BigOperators

namespace Counterexample
private abbrev V := Fin 12 → ZMod 2
private def e (i : Fin 12) : V := fun j => if i = j then 1 else 0
private def row (i : Fin 7) : V :=
  fun j => if (![2459, 2870, 3692, 1595, 3733, 1993, 3441] : Fin 7 → ℕ) i |>.testBit j.val then 1 else 0

private theorem certificate :
    ∀ B : Finset (Fin 7), B ≠ ∅ →
      8 ≤ B.card + (Finset.univ.filter fun j => (∑ i ∈ B, row i j) ≠ 0).card := by
  decide +kernel

private theorem lift_sub {ι : Type} (v : ι → V) (U : Finset ι)
    {T : Multiset V} (h : T ≤ U.val.map v) :
    ∃ A : Finset ι, A ⊆ U ∧ A.val.map v = T := by
  classical
  induction U using Finset.cons_induction generalizing T with
  | empty =>
    have : T = 0 := by simpa using h
    exact ⟨∅, by simp, by simp [this]⟩
  | cons a U ha ih =>
    simp only [Finset.cons_val, Multiset.map_cons] at h
    by_cases hm : v a ∈ T
    · obtain ⟨A, hA, he⟩ := ih (Multiset.erase_le_iff_le_cons.mpr h)
      refine ⟨A.cons a (fun hn => ha (hA hn)), ?_, ?_⟩
      · simpa [Finset.cons_eq_insert] using Finset.insert_subset_insert a hA
      · simp only [Finset.cons_val, Multiset.map_cons]
        rw [he, Multiset.cons_erase hm]
    · obtain ⟨A, hA, he⟩ := ih ((Multiset.le_cons_of_notMem hm).mp h)
      exact ⟨A, hA.trans (by simp [Finset.cons_eq_insert]), he⟩

private theorem sum_e (A : Finset (Fin 12)) (j : Fin 12) :
    (∑ i ∈ A, e i j) = if j ∈ A then 1 else 0 := by
  simp [e]

private theorem davenport : DavenportEq V 13 := by
  classical
  refine ⟨by decide, ?_, ?_⟩
  · intro S hS
    obtain ⟨l, rfl⟩ := Quotient.exists_rep S
    change l.length = 13 at hS
    let v : Fin l.length → V := l.get
    have hd : ¬ LinearIndependent (ZMod 2) v := by
      intro hl
      have hc := hl.fintype_card_le_finrank
      simpa [V, Module.finrank_pi, hS] using hc
    obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hd
    let A := Finset.univ.filter (fun j => g j ≠ 0)
    have hsum : (∑ j ∈ A, v j) = 0 := by
      dsimp only [A]
      rw [← hg, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases h01 (g j) with hz | hz <;> simp [hz]
    refine ⟨A.val.map v, ?_, ?_, hsum⟩
    · have hm := Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ A)) (f := v)
      simpa [v, List.ofFn_get, Multiset.quot_mk_to_coe] using hm
    · have hm : i ∈ A := by simp [A, hi]
      have := Finset.card_pos.mpr ⟨i, hm⟩
      intro h
      have h0 : A.card = 0 := by simpa using congrArg Multiset.card h
      omega
  · refine ⟨Finset.univ.val.map e, by decide, ?_⟩
    intro T hT hn hz
    obtain ⟨A, _, rfl⟩ := lift_sub e _ hT
    have hA : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
      intro h
      exact hn (by simp [h]))
    obtain ⟨j, hj⟩ := hA
    change (∑ i ∈ A, e i) = 0 at hz
    have he := congrFun hz j
    rw [Finset.sum_apply, sum_e, if_pos hj] at he
    exact one_ne_zero he

private theorem bad : ¬ SmallLE V 7 19 := by
  classical
  let v : Fin 12 ⊕ Fin 7 → V := Sum.elim e row
  intro h
  obtain ⟨T, hT, hn, hc, hz⟩ := h (Finset.univ.val.map v) (by decide)
  obtain ⟨A, _, rfl⟩ := lift_sub v _ hT
  change (∑ i ∈ A, v i) = 0 at hz
  rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight] at hz
  have hj (j : Fin 12) :
      (if j ∈ A.toLeft then 1 else 0) + (∑ i ∈ A.toRight, row i j) = (0 : ZMod 2) := by
    simpa only [Pi.add_apply, Finset.sum_apply, v, Sum.elim_inl, Sum.elim_inr, sum_e,
      Pi.zero_apply] using congrFun hz j
  have he : A.toLeft = Finset.univ.filter (fun j => (∑ i ∈ A.toRight, row i j) ≠ 0) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hm : j ∈ A.toLeft
    · exact iff_of_true hm (fun h0 => one_ne_zero (by simpa only [if_pos hm, h0, add_zero] using hj j))
    · exact iff_of_false hm (fun hne => hne (by simpa only [if_neg hm, zero_add] using hj j))
  have hr : A.toRight ≠ ∅ := by
    intro h0
    have hl : A.toLeft = ∅ := by simp [he, h0]
    have hA : A = ∅ := by
      rw [← Finset.toLeft_disjSum_toRight (u := A), hl, h0]
      simp
    exact hn (by simp [hA])
  have hb := certificate A.toRight hr
  rw [← he, Nat.add_comm, Finset.card_toLeft_add_card_toRight] at hb
  simp only [Multiset.card_map] at hc
  change A.card ≤ 7 at hc
  omega

end Counterexample

open Counterexample
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2506_21383_c2.main) := by
  intro h
  have H := h 12 (fun _ => 2) (by decide) (by simp) (by simp)
    (by simp) (by simp) (by simp)
  have hD : 1 + ∑ i : Fin 12, ((2 : ℕ) - 1) = 13 := by decide
  simp only [hD] at H
  have hm := (H davenport).1
  have hk : KGood V 13 7 := hm.2.2
  exact bad (hk 6 (by decide))

