import OMAStatements.S_mo_247416
import Mathlib

namespace OMA.MO247416

open Matrix

section MarkedDet

private lemma updateRow_cancel_other {V R : Type} [DecidableEq V]
    (A : Matrix V V R) {u v : V} (huv : u ≠ v) (r : V → R) :
    (A.updateRow u r).updateRow v (A v) = A.updateRow u r := by
  ext i j
  by_cases hi : i = v
  · subst hi
    rw [Matrix.updateRow_self, Matrix.updateRow_ne huv.symm]
  · rw [Matrix.updateRow_ne hi]

private lemma marked_eq_updateRow {V R : Type} [DecidableEq V] [CommRing R]
    (A : Matrix V V R) {u v : V} (huv : u ≠ v) (x : R) :
    OMA.S_mo_247416.marked A u v x =
      (A.updateRow u (A u + x • Pi.single v 1)).updateRow v (A v + x • Pi.single u 1) := by
  ext i j
  simp only [OMA.S_mo_247416.marked, Matrix.of_apply]
  by_cases hiv : i = v
  · subst hiv
    rw [Matrix.updateRow_self]
    by_cases hju : j = u
    · subst hju
      simp [huv.symm]
    · simp [huv.symm, hju]
  · rw [Matrix.updateRow_ne hiv]
    by_cases hiu : i = u
    · subst hiu
      rw [Matrix.updateRow_self]
      by_cases hjv : j = v
      · subst hjv
        simp [huv]
      · simp [huv, hjv]
    · rw [Matrix.updateRow_ne hiu]
      simp [hiv, hiu]

private lemma d11_eq_neg_minor {V R : Type} [Fintype V] [DecidableEq V] [CommRing R]
    (A : Matrix V V R) {u v : V} (huv : u ≠ v) :
    ((A.updateRow v (Pi.single u (1 : R))).updateRow u (Pi.single v (1 : R))).det =
      - OMA.S_mo_247416.minor A u v := by
  let M11 : Matrix V V R :=
    (A.updateRow v (Pi.single u (1 : R))).updateRow u (Pi.single v (1 : R))
  let M' : Matrix V V R := M11.submatrix (Equiv.swap u v) id
  have hperm : M'.det = - M11.det := by
    have h := Matrix.det_permute (Equiv.swap u v) M11
    rw [Equiv.Perm.sign_swap huv] at h
    simpa [M', Units.smul_def] using h
  let p : V → Prop := fun i => i = u ∨ i = v
  let e : {i // p i} ⊕ {i // ¬ p i} ≃ V := Equiv.sumCompl p
  have hre : (M'.submatrix e e).det = M'.det := Matrix.det_submatrix_equiv_self e M'
  let Cblk : Matrix {i // ¬ p i} {i // p i} R :=
    Matrix.of fun i j => M' i.1 j.1
  have hblock : M'.submatrix e e =
      Matrix.fromBlocks (1 : Matrix {i // p i} {i // p i} R)
        (0 : Matrix {i // p i} {i // ¬ p i} R) Cblk
        (A.toSquareBlockProp (fun i => ¬ p i)) := by
    ext i j
    rcases i with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases j with ⟨j, hj⟩ | ⟨j, hj⟩
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, e, Equiv.sumCompl_apply_inl]
      dsimp [M', M11]
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · rw [Equiv.swap_apply_left, Matrix.updateRow_ne huv.symm, Matrix.updateRow_self]
        simp
      · rw [Equiv.swap_apply_left, Matrix.updateRow_ne huv.symm, Matrix.updateRow_self]
        simp [huv]
      · rw [Equiv.swap_apply_right, Matrix.updateRow_self]
        simp [huv.symm]
      · rw [Equiv.swap_apply_right, Matrix.updateRow_self]
        simp
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        e, Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
      dsimp [M', M11]
      have hju : j ≠ u := fun h => hj (Or.inl h)
      have hjv : j ≠ v := fun h => hj (Or.inr h)
      rcases hi with rfl | rfl
      · rw [Equiv.swap_apply_left, Matrix.updateRow_ne huv.symm, Matrix.updateRow_self]
        simp [hju]
      · rw [Equiv.swap_apply_right, Matrix.updateRow_self]
        simp [hjv]
    · simp [Cblk, e]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂,
        e, Equiv.sumCompl_apply_inr]
      dsimp [M', M11]
      have hiu : i ≠ u := fun h => hi (Or.inl h)
      have hiv : i ≠ v := fun h => hi (Or.inr h)
      rw [Equiv.swap_apply_of_ne_of_ne hiu hiv, Matrix.updateRow_ne hiu, Matrix.updateRow_ne hiv]
      rfl
  have hM' : M'.det = OMA.S_mo_247416.minor A u v := by
    rw [← hre, hblock, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
    rfl
  change M11.det = - OMA.S_mo_247416.minor A u v
  rw [← hM', hperm]
  ring

private lemma marked_det_formula {V R : Type} [Fintype V] [DecidableEq V] [CommRing R]
    (A : Matrix V V R) (u v : V) (x : R) (huv : u ≠ v) :
    (OMA.S_mo_247416.marked A u v x).det =
      A.det + x * ((OMA.S_mo_247416.marked A u v 1).det - A.det + OMA.S_mo_247416.minor A u v) -
        x ^ 2 * OMA.S_mo_247416.minor A u v := by
  let eu : V → R := Pi.single v 1
  let ev : V → R := Pi.single u 1
  let D10 : R := (A.updateRow u eu).det
  let D01 : R := (A.updateRow v ev).det
  let D11 : R := ((A.updateRow v ev).updateRow u eu).det
  have hexpand : ∀ y : R,
      (OMA.S_mo_247416.marked A u v y).det = A.det + y * (D10 + D01) + y ^ 2 * D11 := by
    intro y
    rw [marked_eq_updateRow A huv y]
    rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
    rw [updateRow_cancel_other A huv (A u + y • eu)]
    rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
    rw [Matrix.updateRow_comm A huv (A u + y • eu) ev]
    rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
    rw [updateRow_cancel_other A huv.symm ev]
    dsimp [D10, D01, D11, eu, ev]
    ring
  have h1 := hexpand 1
  have hy := hexpand x
  have hd11 : D11 = - OMA.S_mo_247416.minor A u v := d11_eq_neg_minor A huv
  rw [hd11] at h1 hy
  have hd : D10 + D01 =
      (OMA.S_mo_247416.marked A u v 1).det - A.det + OMA.S_mo_247416.minor A u v := by
    rw [h1]
    ring
  rw [hy, hd]
  ring

end MarkedDet

section GraphWitness

private def adjFun (i j : Fin 6) : Bool :=
  (i == 0 && j == 3) || (i == 3 && j == 0) ||
  (i == 0 && j == 4) || (i == 4 && j == 0) ||
  (i == 0 && j == 5) || (i == 5 && j == 0) ||
  (i == 1 && j == 2) || (i == 2 && j == 1) ||
  (i == 2 && j == 5) || (i == 5 && j == 2)

private def G : SimpleGraph (Fin 6) where
  Adj i j := adjFun i j = true
  symm := ⟨fun i j h => by revert i j h; decide⟩
  loopless := ⟨fun i => by revert i; decide⟩

private instance : DecidableRel G.Adj := fun i j => inferInstanceAs (Decidable (adjFun i j = true))

private lemma G_connected : G.Connected := by
  have h0 : ∀ v : Fin 6, G.Reachable 0 v := by
    intro v
    have h03 : G.Adj 0 3 := by decide
    have h04 : G.Adj 0 4 := by decide
    have h05 : G.Adj 0 5 := by decide
    have h52 : G.Adj 5 2 := by decide
    have h21 : G.Adj 2 1 := by decide
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact ((h05.reachable.trans h52.reachable).trans h21.reachable)
    · exact (h05.reachable.trans h52.reachable)
    · exact h03.reachable
    · exact h04.reachable
    · exact h05.reachable
  exact ⟨fun u v => (h0 u).symm.trans (h0 v)⟩

private lemma G_no_iso (σ : G ≃g G) : σ 2 ≠ 0 ∧ σ 2 ≠ 4 := by
  have h : G.degree (σ 2) = 2 := (σ.degree_eq 2).trans (by decide)
  constructor <;> intro e <;> rw [e] at h <;> revert h <;> decide

private def C {R : Type} [CommRing R] (t : R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun i j => if i = j then t else if adjFun i j then -1 else 0

private lemma charMatrix_G_eq {R : Type} [CommRing R] (t : R) :
    OMA.S_mo_247416.charMatrix G t = C t := by
  ext i j
  simp only [OMA.S_mo_247416.charMatrix, C, Matrix.of_apply]
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte, G]
    split_ifs <;> simp_all

end GraphWitness
end OMA.MO247416

open Matrix OMA.MO247416 OMA.S_mo_247416 in
set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_247416.main := by
  constructor
  · intro V R _ _ _ A u v x huv
    exact marked_det_formula A u v x huv
  · refine ⟨G,G_connected,by decide,by decide,?_,G_no_iso⟩
    intro R _ t x
    rw [charMatrix_G_eq]
    -- Expand only the nonzero cofactors at each stage.
    simp only [det_succ_row_zero (n := 5),Fin.sum_univ_six]
    simp [marked,C,adjFun]
    simp only [det_succ_row_zero (n := 4),Fin.sum_univ_five]
    simp [submatrix_apply, Fin.succAbove, Fin.lt_def]
    simp only [det_succ_row_zero (n := 3),Fin.sum_univ_four]
    simp [submatrix_apply, Fin.succAbove, Fin.lt_def]
    simp [det_fin_three,submatrix_apply, Fin.succAbove, Fin.lt_def]
    ring
