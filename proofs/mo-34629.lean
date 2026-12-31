import OMAStatements.S_mo_34629
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct

namespace OMA.Mo34629

open Ideal Quotient AdicCompletion
open scoped TensorProduct

variable {A : Type*} [CommRing A]

lemma eval_factor {I : Ideal A} {m n : ℕ} (h : m ≤ n)
    (x : AdicCompletion I A) :
    factorₐ A (Ideal.pow_le_pow_right h) (evalₐ I n x) = evalₐ I m x := by
  obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective I A x
  simpa only [evalₐ_mk, factorₐ_apply_mk] using AdicCompletion.Ideal.mk_eq_mk I h a

noncomputable def row (I L : Ideal A) (m : ℕ) : AdicCompletion I A →ₐ[A] A ⧸ (I ^ m ⊔ L) :=
  (factorₐ A le_sup_left).comp (evalₐ I m)

lemma row_of (I L : Ideal A) (m : ℕ) (a : A) :
    row I L m (algebraMap A (AdicCompletion I A) a) = Ideal.Quotient.mk _ a := by
  simp [row, AdicCompletion.algebraMap_apply]

lemma factor_factor {R : Type*} [CommRing R] [Algebra A R]
    {P Q S : Ideal R} (h : P ≤ Q) (h' : Q ≤ S) (x : R ⧸ P) :
    factorₐ A h' (factorₐ A h x) = factorₐ A (h.trans h') x :=
  DFunLike.congr_fun (factorₐ_comp A h h') x

lemma row_mono (I : Ideal A) {L L' : Ideal A} (h : L ≤ L') {m m' : ℕ}
    (hm : m ≤ m') (x : AdicCompletion I A) :
    factorₐ A (sup_le_sup (Ideal.pow_le_pow_right hm) h) (row I L m' x) =
      row I L' m x := by
  simp only [row, AlgHom.comp_apply]
  rw [factor_factor, ← eval_factor hm x, factor_factor]

def rowLinear (I L : Ideal A) (m : ℕ) :
    A →ₗ[A] ((A ⧸ L) ⧸ (I ^ m • ⊤ : Submodule A (A ⧸ L))) :=
  (I ^ m • (⊤ : Submodule A (A ⧸ L))).mkQ ∘ₗ L.mkQ

lemma rowLinear_ker (I L : Ideal A) (m : ℕ) : (rowLinear I L m).ker = I ^ m ⊔ L := by
  have h : Submodule.map L.mkQ (I ^ m : Ideal A) = I ^ m • (⊤ : Submodule A (A ⧸ L)) := by
    conv_lhs => rw [← Ideal.mul_top (I ^ m), ← Ideal.smul_eq_mul]
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
  rw [rowLinear, LinearMap.ker_comp, Submodule.ker_mkQ, ← h,
    Submodule.comap_map_eq, Submodule.ker_mkQ]

-- Identify each quotient in the row with a coordinate of completion of the quotient module.
noncomputable def rowCoord (I L : Ideal A) (m : ℕ) :
    (A ⧸ (I ^ m ⊔ L)) ≃ₗ[A] ((A ⧸ L) ⧸ (I ^ m • ⊤ : Submodule A (A ⧸ L))) :=
  (Submodule.quotEquivOfEq _ _ (rowLinear_ker I L m).symm).trans
    ((rowLinear I L m).quotKerEquivOfSurjective
      ((Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective _)))

lemma rowCoord_transition (I L : Ideal A) {m n : ℕ} (h : m ≤ n) (x : A ⧸ (I ^ n ⊔ L)) :
    transitionMap I (A ⧸ L) h (rowCoord I L n x) =
      rowCoord I L m (factorₐ A (sup_le_sup (Ideal.pow_le_pow_right h) le_rfl) x) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

lemma rowCoord_row (I L : Ideal A) (m : ℕ) (x : AdicCompletion I A) :
    rowCoord I L m (row I L m x) = (AdicCompletion.map I L.mkQ x).val m := by
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective I A x
  rfl

lemma row_surj (I L : Ideal A) (f : ∀ m : ℕ, A ⧸ (I ^ m ⊔ L))
    (hf : ∀ {m n : ℕ} (h : m ≤ n),
      factorₐ A (sup_le_sup (Ideal.pow_le_pow_right h) le_rfl) (f n) = f m) :
    ∃ b : AdicCompletion I A, ∀ m, row I L m b = f m := by
  let x : AdicCompletion I (A ⧸ L) := ⟨fun m ↦ rowCoord I L m (f m), by
    intro m n h
    rw [rowCoord_transition, hf h]⟩
  obtain ⟨b, hb⟩ := AdicCompletion.map_surjective I (Submodule.mkQ_surjective L) x
  exact ⟨b, fun m ↦ (rowCoord I L m).injective (by rw [rowCoord_row, hb])⟩

-- Exactness and finite generation identify the common kernel with the extended ideal.
lemma row_ker_le [IsNoetherianRing A] (I L : Ideal A) {x : AdicCompletion I A}
    (hx : ∀ m, row I L m x = 0) : x ∈ L.map (algebraMap A (AdicCompletion I A)) := by
  have hz : AdicCompletion.map I L.mkQ x = 0 := by
    apply AdicCompletion.ext
    intro m
    rw [← rowCoord_row, hx, _root_.map_zero, val_zero_apply]
  obtain ⟨y, rfl⟩ := (AdicCompletion.map_exact (I := I) L.subtype_injective
    (LinearMap.exact_subtype_mkQ L) (Submodule.mkQ_surjective L) x).mp hz
  clear hx hz
  obtain ⟨t, rfl⟩ := AdicCompletion.ofTensorProduct_surjective_of_finite I (M := ↥L) y
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul b l =>
    rw [AdicCompletion.ofTensorProduct_tmul, map_smul, AdicCompletion.map_of]
    change b * algebraMap A (AdicCompletion I A) (l : A) ∈ _
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ l.property)
  | add t s ht hs => simpa only [_root_.map_add] using Ideal.add_mem _ ht hs

lemma row_map_le (I L : Ideal A) (m : ℕ) :
    L.map (algebraMap A (AdicCompletion I A)) ≤ RingHom.ker (row I L m).toRingHom := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  change row I L m (algebraMap A _ a) = 0
  rw [row_of, Ideal.Quotient.eq_zero_iff_mem]
  exact (le_sup_right : L ≤ I ^ m ⊔ L) ha


variable (I J : Ideal A)

noncomputable abbrev extended : Ideal (AdicCompletion I A) :=
  J.map (algebraMap A (AdicCompletion I A))

abbrev twice := AdicCompletion (extended I J) (AdicCompletion I A)

noncomputable def rowQuot (m n : ℕ) :
    (AdicCompletion I A ⧸ (extended I J) ^ n) →ₐ[A] A ⧸ (I ^ m ⊔ J ^ n) :=
  Ideal.Quotient.liftₐ _ (row I (J ^ n) m) (fun b hb ↦
    row_map_le I (J ^ n) m (by simpa only [Ideal.map_pow] using hb))

lemma rowQuot_mk (m n : ℕ) (b : AdicCompletion I A) :
    rowQuot I J m n (Ideal.Quotient.mk _ b) = row I (J ^ n) m b := rfl

noncomputable def grid (m n : ℕ) : twice I J →ₐ[A] A ⧸ (I ^ m ⊔ J ^ n) :=
  (rowQuot I J m n).comp ((evalₐ (extended I J) n).restrictScalars A)

lemma grid_apply (m n : ℕ) (x : twice I J) :
    grid I J m n x = rowQuot I J m n (evalₐ (extended I J) n x) := rfl

lemma grid_mono {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (x : twice I J) :
    factorₐ A (sup_le_sup (Ideal.pow_le_pow_right hm) (Ideal.pow_le_pow_right hn))
      (grid I J m' n' x) = grid I J m n x := by
  simp only [grid_apply, ← eval_factor hn x]
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (evalₐ (extended I J) n' x)
  rw [← hb, factorₐ_apply_mk, rowQuot_mk, rowQuot_mk]
  exact row_mono I (Ideal.pow_le_pow_right hn) hm b

lemma diagonal_le (n : ℕ) : I ^ n ⊔ J ^ n ≤ (I ⊔ J) ^ n :=
  sup_le (pow_right_mono le_sup_left n) (pow_right_mono le_sup_right n)

lemma diagonal_compatible {m n : ℕ} (h : m ≤ n) :
    (factorₐ A (Ideal.pow_le_pow_right h)).comp
      ((factorₐ A (diagonal_le I J n)).comp (grid I J n n)) =
        (factorₐ A (diagonal_le I J m)).comp (grid I J m m) := by
  apply AlgHom.ext
  intro x
  simp only [AlgHom.comp_apply]
  rw [factor_factor, ← grid_mono I J h h x, factor_factor]

-- The diagonal of the quotient grid maps to the powers of the sum ideal.
noncomputable def toJoint : twice I J →ₐ[A] AdicCompletion (I ⊔ J) A :=
  AdicCompletion.liftAlgHom _
    (fun n ↦ (factorₐ A (diagonal_le I J n)).comp (grid I J n n))
    (fun h ↦ diagonal_compatible I J h)

lemma toJoint_eval (n : ℕ) (x : twice I J) :
    evalₐ (I ⊔ J) n (toJoint I J x) =
      factorₐ A (diagonal_le I J n) (grid I J n n x) := by
  unfold toJoint
  exact AdicCompletion.evalₐ_liftAlgHom _ _ (fun h ↦ diagonal_compatible I J h) n x

noncomputable def jointCoord (m n : ℕ) (x : AdicCompletion (I ⊔ J) A) :
    A ⧸ (I ^ m ⊔ J ^ n) :=
  factorₐ A (Ideal.sup_pow_add_le_pow_sup_pow (I := I) (J := J))
    (evalₐ (I ⊔ J) (m + n) x)

lemma jointCoord_mono {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (x : AdicCompletion (I ⊔ J) A) :
    factorₐ A (sup_le_sup (Ideal.pow_le_pow_right hm) (Ideal.pow_le_pow_right hn))
      (jointCoord I J m' n' x) = jointCoord I J m n x := by
  unfold jointCoord
  rw [factor_factor, ← eval_factor (Nat.add_le_add hm hn) x, factor_factor]

lemma jointCoord_toJoint (m n : ℕ) (x : twice I J) :
    jointCoord I J m n (toJoint I J x) = grid I J m n x := by
  unfold jointCoord
  rw [toJoint_eval, factor_factor, ← grid_mono I J (Nat.le_add_right m n) (Nat.le_add_left n m) x]

lemma jointCoord_diagonal (n : ℕ) (x : AdicCompletion (I ⊔ J) A) :
    factorₐ A (diagonal_le I J n) (jointCoord I J n n x) = evalₐ (I ⊔ J) n x := by
  rw [jointCoord, factor_factor, ← eval_factor (Nat.le_add_right n n) x]

lemma toJoint_inj [IsNoetherianRing A] : Function.Injective (toJoint I J) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply ext_evalₐ
  intro n
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (evalₐ (extended I J) n x)
  rw [← hb, _root_.map_zero, Ideal.Quotient.eq_zero_iff_mem, ← Ideal.map_pow]
  apply row_ker_le I
  intro m
  rw [← rowQuot_mk I J m n, hb, ← grid_apply, ← jointCoord_toJoint, hx]
  simp [jointCoord]

lemma toJoint_surj [IsNoetherianRing A] : Function.Surjective (toJoint I J) := by
  intro x
  have hrow (n : ℕ) : ∃ b : AdicCompletion I A, ∀ m,
      row I (J ^ n) m b = jointCoord I J m n x :=
    row_surj I _ _ (fun h ↦ jointCoord_mono I J h le_rfl x)
  choose b hb using hrow
  have hc : IsAdicCauchy (extended I J) (AdicCompletion I A) b := by
    intro n n' hn
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, ← Ideal.map_pow]
    apply row_ker_le I
    intro m
    rw [_root_.map_sub, hb n, ← row_mono I (Ideal.pow_le_pow_right hn) le_rfl (b n'),
      hb n', jointCoord_mono I J le_rfl hn x, sub_self]
  let s : AdicCauchySequence (extended I J) (AdicCompletion I A) :=
    ⟨b, fun {_ _} h ↦ hc h⟩
  refine ⟨AdicCompletion.mk (extended I J) _ s, ext_evalₐ (fun n ↦ ?_)⟩
  rw [toJoint_eval, grid_apply, evalₐ_mk, rowQuot_mk]
  change factorₐ A (diagonal_le I J n) (row I (J ^ n) n (b n)) = _
  exact (congrArg _ (hb n n)).trans (jointCoord_diagonal I J n x)

noncomputable def twoEquiv [IsNoetherianRing A] :
    twice I J ≃ₐ[A] AdicCompletion (I + J) A := by
  rw [Ideal.add_eq_sup]
  exact AlgEquiv.ofBijective (toJoint I J) ⟨toJoint_inj I J, toJoint_surj I J⟩

section Transport

variable {B C : Type*} [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]

abbrev extendTo (B : Type*) [CommRing B] [Algebra A B] (J : Ideal A) :=
  J.map (algebraMap A B)

lemma map_extended_pow (J : Ideal A) (e : B ≃ₐ[A] C) (n : ℕ) :
    Ideal.map e.toRingHom (extendTo B J ^ n) = extendTo C J ^ n := by
  rw [Ideal.map_pow, extendTo, Ideal.map_map]
  congr 2
  exact RingHom.ext e.commutes

def quotientTransport (J : Ideal A) (e : B ≃ₐ[A] C) (n : ℕ) :
    (B ⧸ extendTo B J ^ n) →ₐ[A] C ⧸ extendTo C J ^ n :=
  Ideal.quotientMapₐ _ e.toAlgHom (Ideal.map_le_iff_le_comap.mp (map_extended_pow J e n).le)

lemma quotientTransport_mk (J : Ideal A) (e : B ≃ₐ[A] C) (n : ℕ) (b : B) :
    quotientTransport J e n (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ (e b) := rfl

lemma quotientTransport_compatible (J : Ideal A) (e : B ≃ₐ[A] C) {m n : ℕ} (h : m ≤ n) :
    (factorₐ A (Ideal.pow_le_pow_right h)).comp
      ((quotientTransport J e n).comp ((evalₐ (extendTo B J) n).restrictScalars A)) =
        (quotientTransport J e m).comp ((evalₐ (extendTo B J) m).restrictScalars A) := by
  apply AlgHom.ext
  intro x
  change factorₐ A (Ideal.pow_le_pow_right h)
    (quotientTransport J e n (evalₐ (extendTo B J) n x)) =
      quotientTransport J e m (evalₐ (extendTo B J) m x)
  rw [← eval_factor h x]
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (evalₐ (extendTo B J) n x)
  rw [← hb, quotientTransport_mk, factorₐ_apply_mk, factorₐ_apply_mk, quotientTransport_mk]

noncomputable def transport (J : Ideal A) (e : B ≃ₐ[A] C) :
    AdicCompletion (extendTo B J) B →ₐ[A] AdicCompletion (extendTo C J) C :=
  AdicCompletion.liftAlgHom _ (fun n ↦ (quotientTransport J e n).comp
    ((evalₐ (extendTo B J) n).restrictScalars A)) (fun h ↦ quotientTransport_compatible J e h)

lemma transport_eval (J : Ideal A) (e : B ≃ₐ[A] C) (n : ℕ)
    (x : AdicCompletion (extendTo B J) B) :
    evalₐ (extendTo C J) n (transport J e x) =
      quotientTransport J e n (evalₐ (extendTo B J) n x) := by
  unfold transport
  exact AdicCompletion.evalₐ_liftAlgHom _ _ (fun h ↦ quotientTransport_compatible J e h) n x

lemma transport_inverse (J : Ideal A) (e : B ≃ₐ[A] C)
    (x : AdicCompletion (extendTo B J) B) : transport J e.symm (transport J e x) = x := by
  apply ext_evalₐ
  intro n
  rw [transport_eval, transport_eval]
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (evalₐ (extendTo B J) n x)
  rw [← hb, quotientTransport_mk, quotientTransport_mk, AlgEquiv.symm_apply_apply]

noncomputable def transportEquiv (J : Ideal A) (e : B ≃ₐ[A] C) :
    AdicCompletion (extendTo B J) B ≃ₐ[A] AdicCompletion (extendTo C J) C :=
  AlgEquiv.ofBijective (transport J e) ⟨
    Function.LeftInverse.injective (transport_inverse J e),
    Function.RightInverse.surjective (transport_inverse J e.symm)⟩

end Transport

open OMA.S_mo_34629

private theorem listEquiv [IsNoetherianRing A] (l : List (Ideal A)) :
    Nonempty ((iterCompletion A l).carrier ≃ₐ[A] AdicCompletion l.sum A) := by
  induction l using List.reverseRecOn with
  | nil =>
    exact ⟨ofAlgEquiv (⊥ : Ideal A)⟩
  | append_singleton l J ih =>
    obtain ⟨e⟩ := ih
    have h := (transportEquiv J e).trans (twoEquiv l.sum J)
    rw [List.sum_append, List.sum_singleton]
    unfold iterCompletion
    rw [List.foldl_append]
    exact ⟨h⟩

end OMA.Mo34629

open OMA.Mo34629 in
theorem OMA.solution : type_of% @OMA.S_mo_34629.main := by
  intro A _ _
  refine ⟨?_, listEquiv, ?_⟩
  · intro I J
    let e := twoEquiv I J
    have e' : twice J I ≃ₐ[A] AdicCompletion (I + J) A := by
      rw [add_comm I J]
      exact twoEquiv J I
    exact ⟨⟨e⟩, ⟨e.trans e'.symm⟩⟩
  · intro l₁ l₂ h
    obtain ⟨e₁⟩ := listEquiv l₁
    obtain ⟨e₂⟩ := listEquiv l₂
    rw [h.sum_eq] at e₁
    exact ⟨e₁.trans e₂.symm⟩
