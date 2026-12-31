import OMAReductions.R_e_coloring_sqrt_delta_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- The largest permitted weight 31000 gives (49/100) * (4 * 31000 / 100000)^4 > 1.
-- So an unpinned vertex can take colour 0 with weights 31000, 23000, 23000, 23000,
-- and the defect bound holds with no communication.

namespace OMA.P_e_coloring_sqrt_delta_R1_H1_R1_H1

open OMA.S_e_coloring_sqrt_delta

/-- Turn the seven-entry input into the final state, then keep that state. -/
def splitter : Rule := fun p =>
  if p.1.length = 7 then ([p.1.getD 6 0 % 4, 31000, 23000, 23000, 23000], [], none)
  else (p.1, [], none)

lemma splitter_computable : Computable splitter := by
  apply Primrec.to_comp
  have hpin : Primrec fun p : List ℕ × List ℕ => p.1.getD 6 0 % 4 :=
    Primrec.nat_mod.comp ((Primrec.list_getD 0).comp Primrec.fst (Primrec.const 6))
      (Primrec.const 4)
  have hstate : Primrec fun p : List ℕ × List ℕ =>
      [p.1.getD 6 0 % 4, 31000, 23000, 23000, 23000] :=
    Primrec.list_cons.comp hpin (Primrec.const [31000, 23000, 23000, 23000])
  exact Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp Primrec.fst) (Primrec.const 7))
    (Primrec.pair hstate (Primrec.const ([], none)))
    (Primrec.pair Primrec.fst (Primrec.const ([], none)))

lemma run_splitter {n : ℕ} (P : Ports n) (uid ord aux pin : Fin n → ℕ) (Δ t : ℕ) (i : Fin n) :
    run splitter P (fun v => initial P uid Δ v ++ [aux v, ord v, pin v]) t i =
      ([pin i % 4, 31000, 23000, 23000, 23000], [], none) := by
  induction t with
  | zero => simp [run, splitter, initial]
  | succ t ih => simp [run, ih, splitter]

end OMA.P_e_coloring_sqrt_delta_R1_H1_R1_H1

open OMA.P_e_coloring_sqrt_delta_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_e_coloring_sqrt_delta_R1_H1_R1.H1 := by
  refine ⟨splitter, 1, splitter_computable, one_pos, ?_⟩
  intro n Δ P uid ord aux pin _ _ _
  refine ⟨fun i => pin i % 4, fun _ k => if k = 0 then 31000 else 23000, ?_, ?_, ?_⟩
  · intro i
    rw [run_splitter]
    simp
  · intro i hi
    exact Nat.mod_eq_of_lt hi
  · intro i hi
    refine ⟨Nat.mod_lt _ (by norm_num), by norm_num, ?_, ?_⟩
    · intro k
      dsimp only
      split <;> norm_num
    · have hle : ((P i).filter (fun l => ord l < ord i ∧ pin l % 4 = pin i % 4)).length ≤
          ((P i).filter (fun l => ord l < ord i)).length := by
        apply List.Sublist.length_le
        apply List.monotone_filter_right
        intro l hl
        simp only [decide_eq_true_eq] at hl ⊢
        exact hl.1
      have hle' : (((P i).filter
          (fun l => ord l < ord i ∧ pin l % 4 = pin i % 4)).length : ℝ) ≤
          (((P i).filter (fun l => ord l < ord i)).length : ℝ) := by exact_mod_cast hle
      have h0 : (0 : ℝ) ≤ (((P i).filter (fun l => ord l < ord i)).length : ℝ) :=
        Nat.cast_nonneg _
      have hw : (if pin i % 4 % 4 = 0 then 31000 else 23000 : ℕ) = 31000 := by simp [hi]
      dsimp only
      rw [hw]
      push_cast
      nlinarith
