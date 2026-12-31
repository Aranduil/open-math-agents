import OMAStatements.S_mo_451943
import Mathlib
open OMA.S_mo_451943
namespace OMAAux_S_mo_451943
open scoped symmDiff
theorem main_aux :
    ∀ (α : Type) (A : Set α), A.Infinite →
      ∃ S : Set (Set α), S ⊆ Big A ∧ ∀ B ∈ Big A, ¬ Mono A S B  := by
  intro α A hA
  classical
  let st : Setoid (Set α) :=
    { r := fun B C => (B ∆ C).Finite
      iseqv :=
        { refl := fun B => by simp
          symm := fun h => by rwa [symmDiff_comm]
          trans := fun {a b c} h1 h2 => (h1.union h2).subset (symmDiff_triangle a b c) } }
  let rep : Set α → Set α := fun B => (Quotient.mk st B).out
  have hrep : ∀ B, (B ∆ rep B).Finite := fun B => by
    have := Quotient.mk_out (s := st) B
    exact st.iseqv.symm this
  refine ⟨{B | B ∈ Big A ∧ Even (B ∆ rep B).ncard}, fun B h => h.1, ?_⟩
  intro B hB hm
  have hAinf : Infinite A := hA.to_subtype
  have hBinf : B.Infinite := by
    obtain ⟨e⟩ := hB.2
    have : Infinite B := Infinite.of_injective e.symm e.symm.injective
    exact Set.infinite_coe_iff.mp this
  obtain ⟨b, hb⟩ := hBinf.nonempty
  let C : Set α := B \ {b}
  have hCB : C ⊆ B := Set.diff_subset
  have hCbig : C ∈ Big A := by
    refine ⟨hCB.trans hB.1, ?_⟩
    obtain ⟨e⟩ := hB.2
    have : Nonempty (C ≃ B) := by
      have hBi : Infinite B := hBinf.to_subtype
      apply Cardinal.eq.mp
      have h1 : Cardinal.mk C + 1 = Cardinal.mk B := by
        have := Cardinal.mk_insert (s := C) (a := b) (by simp [C])
        rw [← this]
        have e2 : insert b C = B := by
          simp only [C, Set.insert_diff_singleton, Set.insert_eq_of_mem hb]
        rw [e2]
      have hCi : Cardinal.aleph0 ≤ Cardinal.mk C := by
        have : C.Infinite := hBinf.diff (Set.finite_singleton b)
        have := this.to_subtype
        exact Cardinal.aleph0_le_mk _
      rw [← h1, Cardinal.add_one_eq hCi]
    obtain ⟨f⟩ := this
    exact ⟨f.trans e⟩
  have hr : rep C = rep B := by
    have : Quotient.mk st C = Quotient.mk st B := by
      apply Quotient.sound
      show (C ∆ B).Finite
      apply (Set.finite_singleton b).subset
      intro z hz
      rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd h1.1 h2
      · by_contra h3
        exact h2 ⟨h1, h3⟩
    simp only [rep, this]
  have key : ¬ (Even (C ∆ rep C).ncard ↔ Even (B ∆ rep B).ncard) := by
    rw [hr]
    have hfin := hrep B
    have e : C ∆ rep B = (B ∆ rep B) ∆ {b} := by
      ext z
      by_cases hz : z = b
      · subst hz
        simp [C, Set.mem_symmDiff, hb]
      · simp [C, Set.mem_symmDiff, hz]
    rw [e]
    generalize B ∆ rep B = D at hfin ⊢
    by_cases hbD : b ∈ D
    · have e1 : D ∆ {b} = D \ {b} := by
        ext z
        by_cases hz : z = b
        · subst hz; simp [Set.mem_symmDiff, hbD]
        · simp [Set.mem_symmDiff, hz]
      have e2 := Set.ncard_diff_singleton_add_one hbD hfin
      rw [e1, ← e2, Nat.even_add_one]
      tauto
    · have e1 : D ∆ {b} = insert b D := by
        ext z
        by_cases hz : z = b
        · subst hz; simp [Set.mem_symmDiff, hbD]
        · simp [Set.mem_symmDiff, hz]
      rw [e1, Set.ncard_insert_of_notMem hbD hfin, Nat.even_add_one]
      tauto
  apply key
  rcases hm with h | h
  · have h1 : ¬ Even (C ∆ rep C).ncard := fun he => h C hCB ⟨hCbig, he⟩
    have h2 : ¬ Even (B ∆ rep B).ncard := fun he => h B subset_rfl ⟨hB, he⟩
    exact iff_of_false h1 h2
  · exact iff_of_true (h C hCB hCbig).2 (h B subset_rfl hB).2
end OMAAux_S_mo_451943

theorem OMA.solution : type_of% @OMA.S_mo_451943.main := by exact @OMAAux_S_mo_451943.main_aux
