import OMAReductions.R_arxiv_2103_08302_R1
import Mathlib

open OMA.S_arxiv_2103_08302 Encodable

namespace OMA.P_arxiv_2103_08302_R1

lemma repeat_prim {α : Type} [Primcodable α] (x : α) :
    Primrec (fun n : ℕ => List.replicate n x) := by
  have h := Primrec.nat_rec₁ (f := fun _ : ℕ => fun w : List α => x :: w) []
    (Primrec.list_cons.comp (Primrec.const x) Primrec.snd)
  apply h.of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

lemma pow_prim (k : ℕ) : Primrec (fun n : ℕ => n ^ k) := by
  induction k with
  | zero => simpa using (Primrec.const (α := ℕ) (1 : ℕ))
  | succ k ih => simpa [pow_succ] using Primrec.nat_mul.comp ih Primrec.id

end OMA.P_arxiv_2103_08302_R1

open OMA.P_arxiv_2103_08302_R1 in
theorem OMA.solution : OMA.R_arxiv_2103_08302_R1.H2 := by
  unfold OMA.R_arxiv_2103_08302_R1.H2
  intro P
  induction P with
  | nil => exact ⟨fun _ => [], Computable.const _, by intros; rfl⟩
  | cons m P ih =>
    obtain ⟨c, d⟩ := m
    obtain ⟨g, hg, he⟩ := ih
    let term : ℤ × (Fin 4 → ℕ) := (c, ![d 1, d 2, d 3, 0])
    refine ⟨fun e => List.replicate (encode e ^ d 0) term ++ g e, ?_, ?_⟩
    · exact Computable.list_append.comp
        ((repeat_prim term).comp ((pow_prim (d 0)).comp Primrec.encode)).to_comp hg
    · intro e a b t y
      have h := he e a b t y
      simp [evalPoly, term, Fin.prod_univ_succ, List.sum_replicate, nsmul_eq_mul] at h ⊢
      rw [h]
      ring