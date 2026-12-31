import OMAReductions.R_opg_partitioning_edge_connectivity_R2_H1_R1
import Mathlib

-- Credit: @GusEllerm

section
open OMA.S_opg_partitioning_edge_connectivity Finset

private lemma conn {k c : ℕ} {A : Set (Fin k × Fin k)}
    (H : ∀ F : Finset (Fin k × Fin k), F.card < c → ∀ P : Bool × Fin k → Prop,
      (∀ i j, (i, j) ∈ A → (i, j) ∉ F → (P (false, i) ↔ P (true, j))) → ∀ x y, P x → P y) :
    EdgeConn c (fun z => s((false, z.1), (true, z.2))) A := by
  intro F hF x y
  refine H F hF (Relation.ReflTransGen _ x) (fun i j ha hf => ?_) x y .refl
  exact ⟨fun p => p.tail ⟨_, ha, hf, rfl⟩, fun p => p.tail ⟨_, ha, hf, Sym2.eq_swap⟩⟩

private lemma shift {n : ℕ} {A : Set (Fin (n+1) × Fin (n+1))} (r : Fin (n+1))
    (hA : ∀ i j, j = i + r ∨ j = i + r + 1 → (i, j) ∈ A) :
    EdgeConn 1 (fun z => s((false, z.1), (true, z.2))) A :=
  conn fun F hF P h x y p => by
    have g : ∀ i j, j = i + r ∨ j = i + r + 1 → (P (false, i) ↔ P (true, j)) := fun i j hj =>
      h i j (hA i j hj) fun m => by have := card_pos.mpr ⟨_, m⟩; omega
    have a : ∀ i, P (false, i) ↔ P (false, 0) := Fin.induction .rfl fun i ih => by
      rw [← Fin.coeSucc_eq_succ]
      exact ((g _ _ (.inl (add_right_comm _ _ _))).trans (g _ _ (.inr rfl)).symm).trans ih
    have b : ∀ v, P v ↔ P (false, 0) := by
      rintro ⟨_ | _, j⟩
      · exact a j
      · exact (g (j - r) j (.inl (sub_add_cancel _ _).symm)).symm.trans (a _)
    exact (b y).mpr ((b x).mp p)

theorem OMA.solution : OMA.R_opg_partitioning_edge_connectivity_R2_H1_R1.H1 := by
  intro b hb k q
  refine ⟨{z | z.2 = z.1 ∨ z.2 = z.1 + 1}, shift 0 fun i j h => by rwa [add_zero] at h, ?_⟩
  obtain rfl | hb2 := hb.eq_or_lt
  · exact shift 2 fun i j => by revert i j; decide
  refine conn fun F hF P h x y p => ?_
  have av : ∀ s : Finset (Fin k), s.card < b + 3 → ∃ w, w ∉ s := fun s hs =>
    not_forall.1 (mt eq_univ_iff_forall.2 ((card_lt_iff_ne_univ s).1 (by simp [k]; omega)))
  have av2 : ∀ u v (f : Fin k × Fin k → Fin k), ∃ w, w ∉ insert u (insert v (F.image f)) :=
    fun u v f => av _ (by
      have := card_insert_le u (insert v (F.image f))
      have := card_insert_le v (F.image f)
      have := card_image_le (s := F) (f := f)
      omega)
  have hub : ∀ j, ∃ w, (∀ m, (w, m) ∉ F) ∧ (P (false, w) ↔ P (true, j)) := fun j => by
    obtain ⟨w, hw⟩ := av2 j (j-1) Prod.fst
    simp only [mem_insert, not_or] at hw
    have free : ∀ m, (w, m) ∉ F := fun m z => hw.2.2 (mem_image_of_mem _ z)
    exact ⟨w, free, h w j (not_or.2 ⟨Ne.symm hw.1, fun e => hw.2.1 (eq_sub_of_add_eq e.symm)⟩) (free j)⟩
  obtain ⟨o, ho, -⟩ := hub 0
  have r : ∀ j, P (true, j) ↔ P (false, o) := fun j => by
    obtain ⟨w, hw, e⟩ := hub j
    obtain ⟨m, hm⟩ := av {w, w+1, o, o+1} (card_le_four.trans_lt (by omega))
    simp only [mem_insert, mem_singleton, not_or] at hm
    exact e.symm.trans ((h w m (by simp [hm]) (hw m)).trans (h o m (by simp [hm]) (ho m)).symm)
  have a : ∀ v, P v ↔ P (false, o) := by
    rintro ⟨_ | _, i⟩
    · obtain ⟨j, hj⟩ := av2 i (i+1) Prod.snd
      simp only [mem_insert, not_or] at hj
      exact (h i j (by simp [hj]) fun z => hj.2.2 (mem_image_of_mem _ z)).trans (r j)
    · exact r i
  exact (a y).mpr ((a x).mp p)

end
