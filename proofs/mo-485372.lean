import OMAStatements.S_mo_485372
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card

namespace OMA.Mo485372

open S_mo_485372 Finset

private theorem greedy_packing {n : ℕ} (L : List (Block n)) (used : Block n) :
    (∀ A ∈ greedy n used L, A ∈ L ∧ Disjoint A used) ∧
    (∀ A ∈ greedy n used L, ∀ B ∈ greedy n used L, A ≠ B → Disjoint A B) := by
  classical
  induction L generalizing used with
  | nil => simp [greedy]
  | cons A L ih =>
      by_cases h : Disjoint A used
      · rw [greedy, if_pos h]
        obtain ⟨hmem, hpair⟩ := ih (used ∪ A)
        constructor
        · intro B hB
          rcases mem_insert.mp hB with rfl | hB
          · exact ⟨List.mem_cons_self, h⟩
          · obtain ⟨hBL, hBu⟩ := hmem B hB
            exact ⟨List.mem_cons_of_mem _ hBL, (disjoint_union_right.mp hBu).1⟩
        · intro B hB C hC hBC
          rcases mem_insert.mp hB with rfl | hB
          · have hC' := (mem_insert.mp hC).resolve_left (Ne.symm hBC)
            exact (disjoint_union_right.mp (hmem C hC').2).2.symm
          · rcases mem_insert.mp hC with rfl | hC
            · exact (disjoint_union_right.mp (hmem B hB).2).2
            · exact hpair B hB C hC hBC
      · rw [greedy, if_neg h]
        obtain ⟨hmem, hpair⟩ := ih used
        exact ⟨fun B hB => ⟨List.mem_cons_of_mem _ (hmem B hB).1, (hmem B hB).2⟩, hpair⟩

/-- A nonempty candidate disjoint from the initial used set meets a selected block
of at least its weight. -/
private theorem greedy_witness {n : ℕ} (f : Block n → ℝ)
    (L : List (Block n)) (used B : Block n)
    (hs : L.Pairwise (fun A C => f C ≤ f A)) (hB : B ∈ L)
    (hne : B.Nonempty) (hBu : Disjoint B used) :
    ∃ A ∈ greedy n used L, (∃ i, i ∈ B ∧ i ∈ A) ∧ f B ≤ f A := by
  classical
  induction L generalizing used with
  | nil => simp at hB
  | cons A L ih =>
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
      by_cases hAu : Disjoint A used
      · rw [greedy, if_pos hAu]
        by_cases hBA : Disjoint B A
        · have hBL := (List.mem_cons.mp hB).resolve_left (by
            rintro rfl
            obtain ⟨i, hi⟩ := hne
            exact disjoint_left.mp hBA hi hi)
          obtain ⟨C, hC, hmeet, hweight⟩ :=
            ih (used ∪ A) htail hBL (disjoint_union_right.mpr ⟨hBu, hBA⟩)
          exact ⟨C, mem_insert_of_mem hC, hmeet, hweight⟩
        · refine ⟨A, mem_insert_self _ _, not_disjoint_iff.mp hBA, ?_⟩
          rcases List.mem_cons.mp hB with rfl | hBL
          · exact le_rfl
          · exact hhead B hBL
      · rw [greedy, if_neg hAu]
        have hBL := (List.mem_cons.mp hB).resolve_left (fun h => hAu (h ▸ hBu))
        exact ih used htail hBL hBu

/-- Disjoint blocks that meet a fixed block inject into it through their intersection points. -/
private theorem card_le_of_meets {n : ℕ} {ι : Type*} (S : Finset ι) (A : Block n)
    (B : ι → Block n) (hpair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (B i) (B j))
    (hmeet : ∀ i ∈ S, ∃ x, x ∈ B i ∧ x ∈ A) :
    S.card ≤ A.card := by
  classical
  have hex (i : ↥S) : ∃ x, x ∈ B i.1 ∧ x ∈ A := hmeet i i.2
  choose x hxB hxA using hex
  let g (i : ↥S) : ↥A := ⟨x i, hxA i⟩
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hne
    have hv : i.1 ≠ j.1 := fun h => hne (Subtype.ext h)
    have heq : x i = x j := congrArg Subtype.val hij
    exact disjoint_left.mp (hpair i i.2 j j.2 hv) (hxB i) (heq.symm ▸ hxB j)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hinj

end OMA.Mo485372

open OMA.S_mo_485372 OMA.Mo485372 Finset

theorem OMA.solution : type_of% @OMA.S_mo_485372.main := by
  classical
  intro n k f L hk hf hL hs
  let G := greedy n ∅ L
  obtain ⟨hmem, hpair⟩ := greedy_packing L (∅ : Block n)
  have hbounded (A : Block n) (hA : A ∈ G) : A.Nonempty ∧ A.card ≤ k :=
    (hL A).mp (hmem A hA).1
  have hwitness (B : Block n) (hB : B.Nonempty ∧ B.card ≤ k) :
      ∃ A ∈ G, (∃ i, i ∈ B ∧ i ∈ A) ∧ f B ≤ f A :=
    greedy_witness f L ∅ B hs ((hL B).mpr hB) hB.1 (by simp)
  -- Each singleton meets a selected block, so the selected blocks cover the ground set.
  have hcover : G.biUnion id = univ := by
    refine eq_univ_of_forall fun i => ?_
    have hi : ({i} : Block n).Nonempty ∧ ({i} : Block n).card ≤ k := by
      simpa using Nat.succ_le_of_lt hk
    obtain ⟨A, hA, ⟨j, hj, hjA⟩, _⟩ := hwitness {i} hi
    have hji : j = i := mem_singleton.mp hj
    exact mem_biUnion.mpr ⟨A, hA, hji ▸ hjA⟩
  have hcomplete : complete n G = G := by simp [complete, hcover]
  change boundedPartition n k (complete n G) ∧
    ∀ Q : Finset (Block n), boundedPartition n k Q →
      total n f Q ≤ (k : ℝ) * total n f (complete n G)
  rw [hcomplete]
  refine ⟨⟨hbounded, hpair, hcover⟩, ?_⟩
  intro Q hQ
  have hex (B : ↥Q) : ∃ A ∈ G, (∃ i, i ∈ B.1 ∧ i ∈ A) ∧ f B.1 ≤ f A :=
    hwitness B (hQ.1 B B.2)
  choose charge hcharge hmeet hle using hex
  have hfiber (A : Block n) (hA : A ∈ G) :
      (Q.attach.filter fun B => charge B = A).card ≤ k := by
    refine (card_le_of_meets _ A (fun B : ↥Q => B.1) ?_ ?_).trans (hbounded A hA).2
    · intro B _ C _ hBC
      exact hQ.2.1 B B.2 C C.2 (fun h => hBC (Subtype.ext h))
    · intro B hB
      exact (mem_filter.mp hB).2 ▸ hmeet B
  calc
    total n f Q = ∑ A ∈ G, ∑ B ∈ Q.attach with charge B = A, f B.1 := by
      rw [sum_fiberwise_of_maps_to (fun B _ => hcharge B)]
      exact (sum_attach Q f).symm
    _ ≤ ∑ A ∈ G, (k : ℝ) * f A := by
      apply sum_le_sum
      intro A hA
      calc
        (∑ B ∈ Q.attach with charge B = A, f B.1) ≤
            ∑ B ∈ Q.attach with charge B = A, f A := by
          exact sum_le_sum fun B hB => (mem_filter.mp hB).2 ▸ hle B
        _ = ((Q.attach.filter fun B => charge B = A).card : ℝ) * f A := by
          rw [sum_const, nsmul_eq_mul]
        _ ≤ (k : ℝ) * f A :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hfiber A hA)) (hf A)
    _ = (k : ℝ) * total n f G := by rw [total, mul_sum]
