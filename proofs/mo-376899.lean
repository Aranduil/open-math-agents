import OMAStatements.S_mo_376899
import Mathlib.Algebra.BigOperators.Fin

open CategoryTheory OMA.S_mo_376899

namespace BarProof

lemma faces {D : Type} [Category D] (G : Comonad D) (n : ℕ) (X : D)
    (i j : Fin (n + 1)) (h : i ≤ j) :
    coface G n i X ≫ coface G (n + 1) j.succ X =
      coface G n j X ≫ coface G (n + 1) i.castSucc X := by
  induction n with
  | zero =>
    have hi : i = 0 := by ext; simp
    have hj : j = 0 := by ext; simp
    subst i
    subst j
    exact G.coassoc X
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact G.coassoc (iterObj G n X)
      | succ j => exact (G.δ.naturality (coface G n j X)).symm
    | succ i =>
      cases j using Fin.cases with
      | zero => exact False.elim (Nat.not_succ_le_zero i.val h)
      | succ j =>
        exact (G.map_comp _ _).symm.trans
          ((congrArg (fun f => G.map f) (ih i j (Nat.le_of_succ_le_succ h))).trans (G.map_comp _ _))

lemma cancel {A : Type*} [AddCommGroup A] (n : ℕ) (f : Fin n → Fin (n + 1) → A)
    (h : ∀ i j : Fin n, i ≤ j → f i j.succ = -f j i.castSucc) :
    ∑ i, ∑ j, f i j = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step := ih (fun i j => f i.succ j.succ)
      (fun i j hij => h i.succ j.succ (Nat.succ_le_succ hij))
    simp only [Fin.sum_univ_succ (n := n + 1), Finset.sum_add_distrib]
    rw [Fin.sum_univ_succ (f := fun i => ∑ j : Fin (n + 1), f i j.succ), step, add_zero]
    simp only [h 0 _ (Fin.zero_le _), Fin.castSucc_zero, Finset.sum_neg_distrib,
      add_neg_cancel]

end BarProof

theorem OMA.solution : type_of% @OMA.S_mo_376899.main := by
  refine ⟨fun _ _ _ _ _ _ _ => rfl, ?_⟩
  intro D _ _ G n X
  refine ⟨BarProof.faces G n X, ?_⟩
  unfold coboundary
  rw [Preadditive.sum_comp]
  simp only [Preadditive.comp_sum]
  simp only [Preadditive.zsmul_comp,
    Preadditive.comp_zsmul, smul_smul]
  apply BarProof.cancel
  intro i j hij
  rw [BarProof.faces G n X i j hij, Fin.val_succ, Fin.val_castSucc, pow_succ,
    mul_neg_one, neg_mul, neg_smul, mul_comm]
