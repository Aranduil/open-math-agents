import OMAReductions.R_opg_the_permanent_conjecture_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @charlesbreeze
-- Credit: @iKzN with OpenAI Codex for the parent reduction and the two private lemmas below
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/405365

namespace TwoSlotObstruction

open Matrix Finset Equiv

variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]

-- Multilinearity in one chosen slot, with an independent expansion matrix A.
private lemma expand_col (A B : Matrix I I F) (j : I) (x : I → F) :
    (B.updateCol j (A.mulVec x)).permanent =
      ∑ k, (B.updateCol j (A.col k)).permanent * x k := by
  simp only [Matrix.permanent, Finset.sum_mul]
  rw [Finset.sum_comm (s := univ) (t := univ (α := Perm I))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have split (v : I → F) :
      ∏ l, (B.updateCol j v) (σ l) l = v (σ j) * ∏ l ∈ univ.erase j, B (σ l) l := by
    rw [← Finset.mul_prod_erase _ _ (mem_univ j)]
    simp only [Matrix.updateCol_apply, if_true]
    congr 1
    exact Finset.prod_congr rfl fun l hl => if_neg (ne_of_mem_erase hl)
  simp_rw [split]
  change (∑ k, A (σ j) k * x k) * _ = _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => mul_right_comm _ _ _

private lemma shared_row (B : Matrix I I F) {i j a : I} (h : i ≠ j)
    (hi : ∀ t, t ≠ a → B t i = 0) (hj : ∀ t, t ≠ a → B t j = 0) :
    B.permanent = 0 := by
  refine Finset.sum_eq_zero fun σ _ => ?_
  by_cases e : σ i = a
  · have ne : σ j ≠ a := fun g => h (σ.injective (e.trans g.symm))
    exact Finset.prod_eq_zero (mem_univ j) (hj _ ne)
  · exact Finset.prod_eq_zero (mem_univ i) (hi _ e)

end TwoSlotObstruction

open Matrix Finset TwoSlotObstruction

theorem OMA.solution : OMA.R_opg_the_permanent_conjecture_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro F _ n A ha h i j hij
  let d := fun k => ((A.updateCol i (A.col k)).updateCol j (A.col k)).permanent
  have vanish (B : Matrix (Fin n) (Fin n) F) (c : Fin n → Fin n ⊕ Fin n)
      (hc : Function.Injective c) (hb : ∀ r t, Matrix.fromCols A A r (c t) = B r t) :
      B.permanent = 0 := by
    have eq : (Matrix.of fun r t => Matrix.fromCols A A r (c t)) = B := by
      ext r t
      exact hb r t
    by_contra hn
    exact h ⟨c, hc, by rw [eq]; exact hn⟩
  have single (k l : Fin n) : (A.updateCol k (A.col l)).permanent = 0 := by
    apply vanish _ (fun t => if t = k then Sum.inr l else Sum.inl t)
    · intro x y he
      dsimp only at he
      split_ifs at he <;> grind
    · intro r t
      by_cases ht : t = k <;> simp [ht, Matrix.col]
  have off (k l : Fin n) (hkl : k ≠ l) :
      ((A.updateCol i (A.col k)).updateCol j (A.col l)).permanent = 0 := by
    apply vanish _ (fun t => if t = j then Sum.inr l else
      if t = i then Sum.inr k else Sum.inl t)
    · intro x y he
      dsimp only at he
      split_ifs at he <;> grind
    · intro r t
      by_cases ht : t = j
      · simp [ht, Matrix.col]
      by_cases hs : t = i <;> simp [ht, hs, hij, Matrix.col]
  have expand (B : Matrix (Fin n) (Fin n) F) (t : Fin n) (u : Fin n → F) :
      (B.updateCol t u).permanent =
      ∑ l, (B.updateCol t (A.col l)).permanent * ((A⁻¹).mulVec u) l := by
    simpa only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A ha, Matrix.one_mulVec]
      using (TwoSlotObstruction.expand_col A B t ((A⁻¹).mulVec u))
  have oneSide (u : Fin n → F) (l : Fin n) :
      ((A.updateCol i u).updateCol j (A.col l)).permanent = d l * ((A⁻¹).mulVec u) l := by
    rw [A.updateCol_comm hij, expand, Finset.sum_eq_single l]
    · rw [A.updateCol_comm hij.symm]
    · intro k _ hne
      rw [A.updateCol_comm hij.symm, off k l hne, zero_mul]
    · simp
  have full (u v : Fin n → F) :
      ((A.updateCol i u).updateCol j v).permanent =
        ∑ k, d k * ((A⁻¹).mulVec u) k * ((A⁻¹).mulVec v) k := by
    rw [expand]
    simp_rw [oneSide]
  have coord (a k : Fin n) :
      ((A⁻¹).mulVec ((1 : Matrix (Fin n) (Fin n) F).col a)) k = A⁻¹ k a := by
    change (A⁻¹ * (1 : Matrix (Fin n) (Fin n) F)) k a = _
    rw [Matrix.mul_one]
  have same (k : Fin n) : A.updateCol k (A.col k) = A := A.updateCol_eq_self k
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [same]
    exact single j i
  · dsimp only
    rw [A.updateCol_comm hij, same]
    exact single i j
  · intro a
    let e := (1 : Matrix (Fin n) (Fin n) F).col a
    have zero : ((A.updateCol i e).updateCol j e).permanent = 0 := by
      refine TwoSlotObstruction.shared_row _ (a := a) hij ?_ ?_ <;>
        intro t ht <;> simp [hij, e, Matrix.col, ht.symm]
    rw [full] at zero
    simpa only [e, coord, mul_assoc, pow_two] using zero
  · intro k _ a
    rw [oneSide, coord]
  · intro hd u v
    rw [full]
    exact Finset.sum_eq_zero fun k _ => by rw [show d k = 0 from hd k, zero_mul, zero_mul]
