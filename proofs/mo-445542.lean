import OMAStatements.S_mo_445542
import Mathlib

/-!
Antitonicity: a dependent subset of a smaller set is a dependent subset of a larger one.
Counterexample: the partition matroid on Fin 3 ⊕ Fin 2 where a set is independent when it has
at most two left elements and at most one right element (axioms checked by decide).
With A = left part, B = right part: g A + g B = 3 + 2 < ⊤ = g (A ∪ B) + g ∅.
With C = A + inr 0, D = A + inr 1: g (C ∪ D) + g A = 2 + 3 < 3 + 3 = g C + g D.
-/

open Sum OMA.S_mo_445542

private abbrev F := Fin 3 ⊕ Fin 2
private def A : Finset F := {inl 0,inl 1,inl 2}
private def B : Finset F := {inr 0,inr 1}
private abbrev I (u : Finset F) := (u.filter (fun x => x.isLeft)).card ≤ 2 ∧ (u.filter (fun x => x.isRight)).card ≤ 1

theorem OMA.solution : type_of% @OMA.S_mo_445542.main := by
  refine ⟨fun E M S T hST => le_iInf fun D => iInf_le_of_le
    ⟨D.1, fun _ hx => hST (D.2.1 hx), D.2.2⟩ le_rfl, ?_⟩
  let M : Matroid F := (IndepMatroid.ofFinset Set.univ I
    (by decide) (by unfold I; decide +kernel) (by unfold I; decide +kernel) (fun _ _ => Set.subset_univ _)).matroid
  have ind (T : Finset F) : M.Indep T ↔ I T := by
    unfold M
    rw [IndepMatroid.matroid_Indep,IndepMatroid.ofFinset_indep]
  have up (S T : Finset F) (h : T ⊆ S) (ht : ¬ I T) : inducedGirth M S ≤ (T.card : ℕ∞) :=
    iInf_le_of_le ⟨T,h,mt (ind _).mp ht⟩ le_rfl
  have low (S : Finset F) (h : ∀ T ⊆ S, ¬ I T → A.card ≤ T.card) :
      (A.card : ℕ∞) ≤ inducedGirth M S := le_iInf fun D =>
    ENat.natCast_le_natCast.mpr (h _ D.2.1 (mt (ind _).mpr D.2.2))
  refine ⟨M,rfl,A,B,insert (inr 0) A,insert (inr 1) A,?_,?_⟩
  · have ht : inducedGirth M (A ∩ B) = ⊤ := by
      apply top_unique
      refine le_iInf fun D => (D.2.2 ((ind _).mpr ?_)).elim
      exact (by decide : ∀ T ⊆ A ∩ B, I T) _ D.2.1
    rw [ht,add_top]
    refine (add_le_add (up _ A subset_rfl (by decide)) (up _ B subset_rfl (by decide))).trans_lt ?_
    rw [← Nat.cast_add]
    exact ENat.natCast_lt_top _
  · refine lt_of_le_of_lt (add_le_add (up _ B (by decide) (by decide)) (up _ A (by decide) (by decide))) ?_
    refine lt_of_lt_of_le ?_ (add_le_add (low _ (by decide)) (low _ (by decide)))
    rw [← Nat.cast_add,← Nat.cast_add]
    exact ENat.natCast_lt_natCast.mpr (by decide)
