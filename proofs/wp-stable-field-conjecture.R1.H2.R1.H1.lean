import OMAReductions.R_wp_stable_field_conjecture_R1_H2_R1

-- Credit: @ordinarybob

/-!
# Stability passes to finite-dimensional field extensions

In the coordinates of a `K`-basis of `L`, every ring formula over `L` cuts out a set which is
definable over `K` (with parameters). A ladder over `L` is then a ladder for a formula over `K`.
-/

namespace OMA.P_wp_stable_field_conjecture_R1_H2_R1_H1

open FirstOrder FirstOrder.Language FirstOrder.Ring MvPolynomial Set
open OMA.S_wp_stable_field_conjecture

variable {K L : Type} [Field K] [Field L] [Algebra K L] {d : ℕ} (b : Module.Basis (Fin d) K L)

/-- Coordinates of a polynomial over `L` are polynomials over `K`. -/
private lemma exists_coord {σ : Type} (Q : MvPolynomial σ L) (r : Fin d) :
    ∃ P : MvPolynomial σ K, ∀ w : σ → K, b.repr (eval (algebraMap K L ∘ w) Q) r = eval w P := by
  induction Q using MvPolynomial.induction_on with
  | C c => exact ⟨C (b.repr c r), by simp⟩
  | add p q hp hq =>
    obtain ⟨P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := hq
    exact ⟨P + Q, by simp [hP, hQ]⟩
  | mul_X p i hp =>
    obtain ⟨P, hP⟩ := hp
    refine ⟨X i * P, fun w => ?_⟩
    rw [map_mul, eval_X, mul_comm, Function.comp_apply, ← Algebra.smul_def]
    simp [hP]

/-- The point of `L ^ ι` with coordinates `w`. -/
private noncomputable def dec {ι : Type} (w : ι × Fin d → K) (i : ι) : L :=
  b.equivFun.symm fun r => w (i, r)

private lemma definable_realize [CompatibleRing K] [CompatibleRing L] {α : Type} {l : ℕ}
    (φ : ring.BoundedFormula α l) :
    ∀ (ι : Type) [Finite ι] (v : α → ι) (x : Fin l → ι),
      univ.Definable ring {w : ι × Fin d → K | φ.Realize (dec b w ∘ v) (dec b w ∘ x)} := by
  induction φ with
  | falsum => exact fun _ _ _ _ => definable_empty
  | equal s t =>
    intro ι _ v x
    classical
    let := compatibleRingOfRing (MvPolynomial (ι × Fin d) L)
    let g (i : ι) : MvPolynomial (ι × Fin d) L := ∑ r, C (b r) * X (i, r)
    choose P hP using exists_coord b
      (s.realize (g ∘ Sum.elim v x) - t.realize (g ∘ Sum.elim v x))
    convert (mvPolynomial_zeroLocus_definable (Finset.univ.image P)).mono (subset_univ _) using 1
    ext w
    let E : MvPolynomial (ι × Fin d) L →[ring] L :=
      { toFun := eval (algebraMap K L ∘ w)
        map_fun' := fun f _ => by cases f <;> simp
        map_rel' := nofun }
    have hE : dec b w = E ∘ g := by
      ext i
      change _ = eval (algebraMap K L ∘ w) (g i)
      simp [g, dec, Module.Basis.equivFun_symm_apply, Algebra.smul_def, mul_comm]
    simp only [BoundedFormula.Realize, ← Sum.comp_elim, mem_ofPred_eq, zeroLocus_span]
    rw [hE, Function.comp_assoc, HomClass.realize_term, HomClass.realize_term, ← sub_eq_zero]
    change eval _ _ - eval _ _ = (0 : L) ↔ _
    rw [← map_sub, ← b.forall_coord_eq_zero_iff]
    simp [-map_sub, hP]
  | rel R => exact Empty.elim R
  | imp _ _ h₁ h₂ => exact fun ι _ v x => (h₁ ι v x).himp (h₂ ι v x)
  | all f ih =>
    intro ι _ v x
    convert ((ih (ι ⊕ Unit) (.inl ∘ v) (Fin.snoc (.inl ∘ x) (.inr ()))).preimage_comp
      (Equiv.sumProdDistrib ι Unit (Fin d))).forall_of_finite using 1
    ext w
    have : Function.Surjective fun u : Unit × Fin d → K =>
        dec b (Sum.elim w u ∘ Equiv.sumProdDistrib ι Unit (Fin d)) (.inr ()) :=
      fun y => ⟨fun p => b.equivFun y p.2, b.equivFun.symm_apply_apply y⟩
    simp only [mem_ofPred_eq, mem_preimage, Fin.comp_snoc]
    exact this.forall

private lemma isStableField_of_finiteDimensional (K L : Type) [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (hK : IsStableField K) : IsStableField L := by
  let := compatibleRingOfRing K
  let := compatibleRingOfRing L
  intro n m φ
  let b := Module.finBasis K L
  obtain ⟨A, -, h⟩ := definable_iff_finitely_definable.1
    (definable_realize b φ (Fin n ⊕ Fin m) id Fin.elim0)
  obtain ⟨ψ, hψ⟩ := definable_iff_exists_formula_sum.1 h
  have e := Finite.equivFin (Fin n × Fin (Module.finrank K L))
  have e' := Finite.equivFin (Fin m × Fin (Module.finrank K L) ⊕ A)
  obtain ⟨N, hN⟩ := hK _ _ (ψ.relabel (Sum.elim (.inr ∘ e' ∘ .inr)
    (Sum.map e (e' ∘ .inl) ∘ Equiv.sumProdDistrib _ _ _)))
  refine ⟨N, fun ⟨a, c, hac⟩ => hN
    ⟨fun i => (fun p => b.equivFun (a i p.1) p.2) ∘ e.symm,
      fun j => Sum.elim (fun p => b.equivFun (c j p.1) p.2) Subtype.val ∘ e'.symm, fun i j => ?_⟩⟩
  have := Set.ext_iff.1 hψ fun p => b.equivFun (Sum.elim (a i) (c j) p.1) p.2
  rw [Formula.realize_relabel]
  refine (iff_of_eq (congrArg _ ?_)).trans (this.symm.trans ?_)
  · ext (p | ⟨k | k, r⟩) <;> simp
  · have : dec b (fun p => b.equivFun (Sum.elim (a i) (c j) p.1) p.2) = Sum.elim (a i) (c j) :=
      funext fun _ => by simp [dec]
    rw [mem_ofPred_eq, this, Subsingleton.elim (_ ∘ Fin.elim0) default]
    exact hac i j

end OMA.P_wp_stable_field_conjecture_R1_H2_R1_H1

theorem OMA.solution : OMA.R_wp_stable_field_conjecture_R1_H2_R1.H1 := by
  intro _ K _ _ _ _ hK L _ _ _ _
  exact OMA.P_wp_stable_field_conjecture_R1_H2_R1_H1.isStableField_of_finiteDimensional K L hK
