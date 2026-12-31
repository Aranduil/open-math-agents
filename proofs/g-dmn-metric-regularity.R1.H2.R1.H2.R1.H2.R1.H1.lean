import OMAReductions.R_g_dmn_metric_regularity_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @GusEllerm

-- Credit: @bigdegenenergy

namespace OMA.P_g_dmn_metric_regularity_R1_H2_R1_H2_R1_H2_R1_H1

private lemma split_mem {α : Type*} {w : α} :
    ∀ {ys : List α}, w ∈ ys → ∃ ys₁ ys₂, ys = ys₁ ++ w :: ys₂
  | [], h => by cases h
  | y :: ys, h => by
    rcases List.mem_cons.mp h with rfl | hmem
    · exact ⟨[], ys, rfl⟩
    · obtain ⟨ys₁, ys₂, rfl⟩ := split_mem hmem
      exact ⟨y :: ys₁, ys₂, rfl⟩

private def chainWeight {m : ℕ} (F : Fin m → Fin m → ℝ) :
    Fin m → List (Fin m) → Fin m → ℝ
  | u, [], v => F u v
  | u, w :: xs, v => F u w + chainWeight F w xs v

private lemma chainWeight_append {m : ℕ} (F : Fin m → Fin m → ℝ)
    (u : Fin m) (xs : List (Fin m)) (w : Fin m) (ys : List (Fin m)) (v : Fin m) :
    chainWeight F u (xs ++ w :: ys) v = chainWeight F u xs w + chainWeight F w ys v := by
  induction xs generalizing u with
  | nil => rfl
  | cons z xs ih =>
    simp only [List.cons_append, chainWeight, ih, add_assoc]

private lemma chainWeight_eq_zipWith_sum {m : ℕ} (F : Fin m → Fin m → ℝ)
    (u v : Fin m) (xs : List (Fin m)) :
    chainWeight F u xs v = (List.zipWith F (u :: xs) (xs ++ [v])).sum := by
  induction xs generalizing u with
  | nil => simp [chainWeight]
  | cons w xs ih => simp [chainWeight, ih]

private lemma map_formPerm_eq_zipWith {m : ℕ} (F : Fin m → Fin m → ℝ)
    (x : Fin m) (xs : List (Fin m)) (hl : (x :: xs).Nodup) :
    List.map (fun i => F i ((x :: xs).formPerm i)) (x :: xs) =
      List.zipWith F (x :: xs) (xs ++ [x]) := by
  apply List.ext_getElem
  · simp
  · intro k hk hk'
    have hk_len : k < xs.length + 1 := by simpa using hk
    simp only [List.getElem_map, List.getElem_zipWith]
    apply congrArg (F (x :: xs)[k])
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk_len) with hlt | rfl
    · have hlt' : k + 1 < (x :: xs).length := by simp; omega
      rw [List.formPerm_apply_lt_getElem (x :: xs) hl k hlt']
      simp [List.getElem_append_left hlt]
    · simp

private lemma simple_cycle_nonpos {m : ℕ} {F : Fin m → Fin m → ℝ}
    (hdiag : ∀ i, F i i = 0)
    (hperm : ∀ σ : Equiv.Perm (Fin m), (∑ i, F i (σ i)) ≤ 0)
    (w : Fin m) (ys : List (Fin m)) (hl : (w :: ys).Nodup) :
    chainWeight F w ys w ≤ 0 := by
  let σ : Equiv.Perm (Fin m) := (w :: ys).formPerm
  have hsum : (∑ i : Fin m, F i (σ i)) = chainWeight F w ys w := by
    have hsub : (w :: ys).toFinset.sum (fun i => F i (σ i)) = ∑ i : Fin m, F i (σ i) := by
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro y _ hy
      have hnot : y ∉ (w :: ys) := by simpa using hy
      have hfix : σ y = y := List.formPerm_apply_of_notMem hnot
      rw [hfix, hdiag y]
    rw [← hsub, List.sum_toFinset _ hl, map_formPerm_eq_zipWith F w ys hl,
      ← chainWeight_eq_zipWith_sum F w w ys]
  linarith [hperm σ]

private lemma shorten {m : ℕ} {F : Fin m → Fin m → ℝ}
    (hcycle : ∀ (w : Fin m) (ys : List (Fin m)), (w :: ys).Nodup → chainWeight F w ys w ≤ 0)
    (u v : Fin m) (xs : List (Fin m)) :
    ∃ ys : List (Fin m), ys.Nodup ∧ chainWeight F u xs v ≤ chainWeight F u ys v := by
  induction xs generalizing u with
  | nil =>
    exact ⟨[], List.nodup_nil, le_rfl⟩
  | cons w rest ih =>
    obtain ⟨ys, hys, hle⟩ := ih w
    by_cases hw : w ∈ ys
    · obtain ⟨ys₁, ys₂, rfl⟩ := split_mem hw
      have h1 : ys₁.Nodup := hys.of_append_left
      have h2 : (w :: ys₂).Nodup := hys.of_append_right
      have hdisj : List.Disjoint ys₁ (w :: ys₂) := List.disjoint_of_nodup_append hys
      have hwnot : w ∉ ys₁ := fun hm => hdisj hm (by simp)
      have hcyc : chainWeight F w ys₁ w ≤ 0 := hcycle w ys₁ (List.nodup_cons.mpr ⟨hwnot, h1⟩)
      refine ⟨w :: ys₂, h2, ?_⟩
      have heq : chainWeight F w (ys₁ ++ w :: ys₂) v =
          chainWeight F w ys₁ w + chainWeight F w ys₂ v :=
        chainWeight_append F w ys₁ w ys₂ v
      dsimp only [chainWeight] at *
      linarith
    · refine ⟨w :: ys, List.nodup_cons.mpr ⟨hw, hys⟩, ?_⟩
      dsimp only [chainWeight]
      linarith

private lemma closed_nodup_nonpos {m : ℕ} {F : Fin m → Fin m → ℝ}
    (hcycle : ∀ (w : Fin m) (ys : List (Fin m)), (w :: ys).Nodup → chainWeight F w ys w ≤ 0)
    (a : Fin m) {ys : List (Fin m)} (hys : ys.Nodup) :
    chainWeight F a ys a ≤ 0 := by
  by_cases ha : a ∈ ys
  · obtain ⟨ys₁, ys₂, rfl⟩ := split_mem ha
    have h1 : ys₁.Nodup := hys.of_append_left
    have h2 : (a :: ys₂).Nodup := hys.of_append_right
    have hdisj : List.Disjoint ys₁ (a :: ys₂) := List.disjoint_of_nodup_append hys
    have hanot : a ∉ ys₁ := fun hm => hdisj hm (by simp)
    have hc1 : chainWeight F a ys₁ a ≤ 0 := hcycle a ys₁ (List.nodup_cons.mpr ⟨hanot, h1⟩)
    have hc2 : chainWeight F a ys₂ a ≤ 0 := hcycle a ys₂ h2
    rw [chainWeight_append F a ys₁ a ys₂ a]
    linarith
  · exact hcycle a ys (List.nodup_cons.mpr ⟨ha, hys⟩)

theorem prove_H1 : OMA.R_g_dmn_metric_regularity_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m a F hdiag hperm
  have hcycle : ∀ (w : Fin m) (ys : List (Fin m)),
      (w :: ys).Nodup → chainWeight F w ys w ≤ 0 :=
    simple_cycle_nonpos hdiag hperm
  let base : { l : List (Fin m) // l.Nodup } := ⟨[], List.nodup_nil⟩
  have hne : (Finset.univ : Finset { l : List (Fin m) // l.Nodup }).Nonempty :=
    ⟨base, Finset.mem_univ base⟩
  let u : Fin m → ℝ := fun j =>
    Finset.univ.sup' hne (fun l => chainWeight F a l.1 j)
  refine ⟨u, ?_, ?_⟩
  · apply le_antisymm
    · refine Finset.sup'_le hne _ ?_
      intro l _
      exact closed_nodup_nonpos hcycle a l.2
    · have h0 : chainWeight F a base.1 a ≤ u a :=
        Finset.le_sup' (fun l : { l : List (Fin m) // l.Nodup } => chainWeight F a l.1 a)
          (Finset.mem_univ base)
      simpa [base, chainWeight, hdiag a] using h0
  · intro i j
    suffices hstep : u i ≤ u j - F i j by linarith
    refine Finset.sup'_le hne _ ?_
    intro l _
    obtain ⟨ys, hys, hle⟩ := shorten hcycle a j (l.1 ++ [i])
    have hcat : chainWeight F a (l.1 ++ [i]) j = chainWeight F a l.1 i + F i j := by
      simpa [chainWeight] using chainWeight_append F a l.1 i [] j
    have hsup : chainWeight F a ys j ≤ u j :=
      Finset.le_sup' (fun r : { l : List (Fin m) // l.Nodup } => chainWeight F a r.1 j)
        (Finset.mem_univ ⟨ys, hys⟩)
    linarith

end OMA.P_g_dmn_metric_regularity_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_g_dmn_metric_regularity_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.P_g_dmn_metric_regularity_R1_H2_R1_H2_R1_H2_R1_H1.prove_H1
