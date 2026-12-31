import OMAStatements.S_oeis_a061220

-- Reduction oeis-a061220.R1
-- Credit: @Aranduil
-- Source: https://oeis.org/A061220

/- The class-function argument gives the column square sum C(g) =
|Centralizer(g)|. Thus the transposition column contains an entry
at most −sqrt(C(t)/K), where K is the number of conjugacy classes.
No Specht-module classification is used. Below the corresponding
centralizer cutoff the comparison is automatic. The two remaining
comparisons are necessary as well as sufficient. -/

namespace OMA.R_oeis_a061220_R1

open OMA.S_oeis_a061220
open Representation
open scoped Classical ComplexConjugate MonoidAlgebra

section FiniteGroup
variable {G : Type} [Group G] [Fintype G]

/-- Irreducibles detect the coefficients of a central element.
The first part adapts the Schur argument in OMA.P_mo_260117.classFun_orth_eq_zero.
For the second use the simple summands of the group algebra directly. -/
lemma detects (f : G → ℂ) (hclass : ∀ g h : G, f (h * g * h⁻¹) = f g)
    (horth : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V) [ρ.IsIrreducible], ∑ g, f g * ρ.character g⁻¹ = 0) :
    ∀ x, f x = 0 := by
  have irred : ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (σ : Representation ℂ G W) [σ.IsIrreducible],
      ∑ g : G, f g • σ g⁻¹ = 0 := by
    intro W _ _ _ σ _
    let T : Representation.IntertwiningMap σ σ :=
      { toLinearMap := ∑ g : G, f g • σ g⁻¹
        isIntertwining' := fun h => by
          ext w
          simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
            map_sum, map_smul]
          let e : G ≃ G :=
            { toFun := fun g => h * g * h⁻¹
              invFun := fun g => h⁻¹ * g * h
              left_inv := fun g => by group
              right_inv := fun g => by group }
          rw [← Fintype.sum_equiv e _ _ (fun g => by
            simp only [e, Equiv.coe_fn_mk, hclass g h]
            have hmul : (h * g * h⁻¹)⁻¹ * h = h * g⁻¹ := by group
            rw [← Module.End.mul_apply, ← map_mul, hmul, map_mul, Module.End.mul_apply])] }
    obtain ⟨c, hc⟩ :=
      (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := σ)).2 T
    have hTeq : T.toLinearMap = c • LinearMap.id := by
      have h := congr_arg Representation.IntertwiningMap.toLinearMap hc
      ext w
      simpa [Algebra.algebraMap_eq_smul_one] using LinearMap.congr_fun h.symm w
    have htr : LinearMap.trace ℂ W T.toLinearMap = 0 := by
      simp only [T, map_sum, map_smul, smul_eq_mul]
      exact horth W σ
    rw [hTeq, map_smul, LinearMap.trace_id, smul_eq_mul] at htr
    have hneW : Nontrivial W := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      have htop : (⊤ : Subrepresentation σ) = ⊥ := by
        apply Subrepresentation.toSubmodule_injective
        ext v; simp [Subsingleton.elim v 0]
      exact bot_ne_top htop.symm
    have hc0 : c = 0 := (mul_eq_zero.mp htr).resolve_right
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt Module.finrank_pos))
    rw [hc0, zero_smul] at hTeq
    exact hTeq
  let z : ℂ[G] := ∑ g : G, f g • MonoidAlgebra.of ℂ G g⁻¹
  let S := {M : Submodule ℂ[G] ℂ[G] | IsSimpleModule ℂ[G] M}
  have top : (⨆ i : S, i.val) = ⊤ := by
    rw [← sSup_eq_iSup']
    exact IsSemisimpleModule.sSup_simples_eq_top _ _
  have van : ∀ w : ℂ[G], z * w = 0 := by
    intro w
    have hw : w ∈ ⨆ i : S, i.val := by rw [top]; exact Submodule.mem_top
    refine Submodule.iSup_induction (fun i : S => i.val) (motive := fun v => z * v = 0)
      hw ?_ (mul_zero _) (fun a b ha hb => by rw [mul_add, ha, hb, add_zero])
    intro i v hv
    let M := i.val
    let V := ↥M
    have hs : IsSimpleModule ℂ[G] V := i.property
    let ρ := Representation.ofModule' (k := ℂ) (G := G) V
    have hir : ρ.IsIrreducible := by
      have hv : Nontrivial V := IsSimpleModule.nontrivial ℂ[G] V
      have hnt : Nontrivial (Subrepresentation ρ) := by
        refine ⟨⊥, ⊤, fun h => ?_⟩
        exact bot_ne_top (congrArg Subrepresentation.toSubmodule h)
      refine ⟨fun U => ?_⟩
      let U' : Submodule ℂ[G] V :=
        { U.toSubmodule.toAddSubmonoid with
          smul_mem' := fun r u hu => by
            change r • u ∈ U.toSubmodule
            induction r using MonoidAlgebra.induction_on with
            | of g => exact U.apply_mem_toSubmodule g hu
            | add r s hr hs => rw [add_smul];exact U.toSubmodule.add_mem hr hs
            | smul c r hr => rw [smul_assoc];exact U.toSubmodule.smul_mem c hr }
      have he := (isSimpleModule_iff ℂ[G] V).mp hs
      rcases eq_bot_or_eq_top U' with h|h
      · left
        apply Subrepresentation.toSubmodule_injective
        exact SetLike.coe_injective (congrArg (fun P : Submodule ℂ[G] V => (P : Set V)) h)
      · right
        apply Subrepresentation.toSubmodule_injective
        exact SetLike.coe_injective (congrArg (fun P : Submodule ℂ[G] V => (P : Set V)) h)
    have h := LinearMap.congr_fun (irred V ρ) (show V from ⟨v,hv⟩)
    have h' := congr_arg (fun u : V => (u : ℂ[G])) h
    simpa [z, Finset.sum_mul, ← smul_mul_assoc, LinearMap.sum_apply, LinearMap.smul_apply,
      V, ρ, ofModule'] using h'
  have hz : z = 0 := by simpa using van 1
  intro x
  have h := congrArg (fun w : ℂ[G] => w.coeff x⁻¹) hz
  simpa [z, MonoidAlgebra.of_apply, Finsupp.single_apply] using h

omit [Fintype G] in
lemma core_irred {d : ℕ} (ρ : Representation ℂ G (Fin d → ℂ)) (h : IsIrreducibleRep ρ) :
    ρ.IsIrreducible := by
  have hd : NeZero d := ⟨by have := h.1; omega⟩
  have hn : Nontrivial (Subrepresentation ρ) := by
    refine ⟨⊥, ⊤, fun h => ?_⟩
    exact bot_ne_top (congrArg Subrepresentation.toSubmodule h)
  refine ⟨fun U => ?_⟩
  rcases h.2 U.toSubmodule (fun g v hv => U.apply_mem_toSubmodule g hv) with he|he
  · exact Or.inl (Subrepresentation.toSubmodule_injective he)
  · exact Or.inr (Subrepresentation.toSubmodule_injective he)

omit [Fintype G] in
lemma coordinates {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (σ : Representation ℂ G W) [σ.IsIrreducible] :
    ∃ (d : ℕ) (ρ : Representation ℂ G (Fin d → ℂ)),
      IsIrreducibleRep ρ ∧ ρ.character = σ.character := by
  have hneW : Nontrivial W := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have htop : (⊤ : Subrepresentation σ) = ⊥ := by
      apply Subrepresentation.toSubmodule_injective
      ext v; simp [Subsingleton.elim v 0]
    exact bot_ne_top htop.symm
  let d := Module.finrank ℂ W
  let e : W ≃ₗ[ℂ] (Fin d → ℂ) := (Module.finBasis ℂ W).equivFun
  let ρ := (e.conjAlgEquiv ℂ).toMonoidHom.comp σ
  have eq (g : G) (v : W) : ρ g (e v) = e (σ g v) := by
    change e (σ g (e.symm (e v))) = _
    rw [e.symm_apply_apply]
  have iso : σ.Equiv ρ := .mk e (fun g => LinearMap.ext fun v => (eq g v).symm)
  refine ⟨d, ρ, ⟨Module.finrank_pos, ?_⟩, (Representation.char_iso iso).symm⟩
  intro U hU
  let M : Subrepresentation σ :=
    { toSubmodule := U.comap e.toLinearMap
      apply_mem_toSubmodule := fun g v hv => by
        change e (σ g v) ∈ U
        rw [← eq]
        exact hU _ _ hv }
  rcases eq_bot_or_eq_top M with hb|ht
  · left
    rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨v, rfl⟩ := e.surjective x
    have hm : v ∈ M.toSubmodule := hx
    rw [hb] at hm
    exact (map_eq_zero_iff e e.injective).mpr ((Submodule.mem_bot ℂ).mp hm)
  · right
    rw [eq_top_iff]
    intro x _
    obtain ⟨v,rfl⟩ := e.surjective x
    change v ∈ M.toSubmodule
    rw [ht]
    exact Submodule.mem_top

omit [Fintype G] in
lemma value_conj {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (V : Representation ℂ G W) {g j : G} (h : IsConj g j) :
    V.character g = V.character j := by
  obtain ⟨a, ha⟩ := isConj_iff.mp h
  rw [← ha, V.char_conj]

lemma row_orth {d e : ℕ} (ρ : Representation ℂ G (Fin d → ℂ))
    (σ : Representation ℂ G (Fin e → ℂ)) (hr : IsIrreducibleRep ρ)
    (hs : IsIrreducibleRep σ) :
    ∑ g, ρ.character g * σ.character g⁻¹ =
      if ρ.character = σ.character then (Nat.card G : ℂ) else 0 := by
  have hr' := core_irred ρ hr
  have hs' := core_irred σ hs
  have hcard : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hcard
  by_cases h : ρ.character = σ.character
  · rw [if_pos h, ← h]
    have h₀ := Representation.char_orthonormal ρ ρ
    rw [if_pos ⟨Representation.Equiv.refl _⟩] at h₀
    simpa [← mul_assoc, hcard] using congrArg (fun w => (Nat.card G : ℂ) * w) h₀
  · have h₀ := Representation.char_orthonormal ρ σ
    rw [if_neg h]
    have hn : ¬ Nonempty (σ.Equiv ρ) := fun ⟨φ⟩ => h (Representation.char_iso φ).symm
    rw [if_neg hn] at h₀
    simpa [← mul_assoc, hcard] using congrArg (fun w => (Nat.card G : ℂ) * w) h₀

/-- A finite collection of distinct rows, indexed here by the characters
themselves, has at most as many members as there are conjugacy classes. -/
lemma table (G : Type) [Group G] [Fintype G] :
    ∃ S : Finset (G → ℂ), S.card ≤ Nat.card (ConjClasses G) ∧
      ∀ f, f ∈ S ↔ ∃ (d : ℕ) (ρ : Representation ℂ G (Fin d → ℂ)),
        IsIrreducibleRep ρ ∧ f = ρ.character := by
  let R := { f : G → ℂ | ∃ (d : ℕ) (ρ : Representation ℂ G (Fin d → ℂ)),
    IsIrreducibleRep ρ ∧ f = ρ.character }
  choose rep hrep using (fun c : ConjClasses G => ConjClasses.exists_rep c)
  let A (i : R) (c : ConjClasses G) := i.val (rep c)
  have he (i : R) (g : G) : A i (ConjClasses.mk g) = i.val g := by
    obtain ⟨d, ρ, hr, h⟩ := i.property
    unfold A
    rw [h]
    exact value_conj ρ (ConjClasses.mk_eq_mk_iff_isConj.mp (hrep _))
  have ortho (i j : R) :
      ∑ g, i.val g * j.val g⁻¹ = if i = j then (Nat.card G : ℂ) else 0 := by
    obtain ⟨d, ρ, hr, hi⟩ := i.property
    obtain ⟨e, σ, hs, hj⟩ := j.property
    rw [hi, hj, row_orth ρ σ hr hs, ← hi, ← hj]
    simp only [Subtype.val_inj]
  have hli : LinearIndependent ℂ A := by
    rw [linearIndependent_iff']
    intro s f h j hj
    have hc (g : G) : ∑ i ∈ s, f i * i.val g = 0 := by
      have hh := congrFun h (ConjClasses.mk g)
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, he, Pi.zero_apply] using hh
    have z : ∑ g, (∑ i ∈ s, f i * i.val g) * j.val g⁻¹ = 0 := by simp [hc]
    simp_rw [Finset.sum_mul, mul_assoc] at z
    rw [Finset.sum_comm] at z
    simp_rw [← Finset.mul_sum, ortho] at z
    simpa [hj, Nat.card_pos.ne'] using z
  let _ : Finite R := hli.finite
  let _ := Fintype.ofFinite R
  let _ := Fintype.ofFinite (ConjClasses G)
  refine ⟨R.toFinite.toFinset, ?_, fun f => by rw [Set.Finite.mem_toFinset]; rfl⟩
  have ht := hli.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at ht
  simpa [Nat.card_eq_fintype_card, Set.Finite.coe_toFinset] using ht

-- The following two auxiliary lemmas adapt mo-479178.R1.H2.R2.
-- Credit: @MonMothma1ABY
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-479178.R1.H2.R2.lean

open scoped ComplexOrder in
open Matrix in
lemma inv_value {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (V : Representation ℂ G W) (g : G) : V.character g⁻¹ = conj (V.character g) := by
  classical
  let b := Module.finBasis ℂ W
  let M := (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp V
  let H := ∑ j : G, (M j)ᴴ * M j
  have hu : IsUnit H := by
    have hp (j : G) : ((M j)ᴴ * M j).PosDef := by
      simpa using (Matrix.PosDef.one (n := Fin (Module.finrank ℂ W)) (R := ℂ)).conjTranspose_mul_mul_same
        (Matrix.mulVec_injective_of_isUnit ((Group.isUnit j).map M))
    have hs (s : Finset G) (hne : s.Nonempty) : (∑ j ∈ s, (M j)ᴴ * M j).PosDef := by
      induction s using Finset.induction_on with
      | empty => simp at hne
      | @insert j s hjs ih =>
        rw [Finset.sum_insert hjs]
        by_cases ne : s.Nonempty
        · exact (hp j).add (ih ne)
        · rw [Finset.not_nonempty_iff_eq_empty.mp ne, Finset.sum_empty, add_zero]
          exact hp j
    exact (hs _ Finset.univ_nonempty).isUnit
  have hcov : (M g)ᴴ * H * M g = H := by
    unfold H
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulRight g) (fun j => (M j)ᴴ * M j))
    apply Finset.sum_congr rfl
    intro j _
    simp [conjTranspose_mul, mul_assoc]
  have hinv : (M g)ᴴ * H = H * M g⁻¹ := by
    apply Eq.symm
    conv_lhs => rw [← hcov]
    rw [mul_assoc _ (M g), ← map_mul, mul_inv_cancel, map_one, mul_one]
  have htr (j : G) : V.character j = (M j).trace :=
    LinearMap.trace_eq_matrix_trace ℂ b _
  rw [htr, htr, ← Complex.star_def, ← Matrix.trace_conjTranspose]
  have hi : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H (hu.map Matrix.detMonoidHom)
  have hi' : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H (hu.map Matrix.detMonoidHom)
  calc
    _ = (H⁻¹ * (H * M g⁻¹)).trace := by rw [← mul_assoc, hi, one_mul]
    _ = _ := by rw [← hinv, ← mul_assoc, Matrix.trace_mul_cycle, hi', one_mul]

lemma class_length (x : G) :
    Nat.card {g : G // IsConj g x} * Nat.card (Subgroup.centralizer {x}) = Nat.card G := by
  classical
  let _ := Fintype.ofFinite (MulAction.orbit (ConjAct G) x)
  let _ := Fintype.ofFinite (MulAction.stabilizer (ConjAct G) x)
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) x
  rw [ConjAct.card,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card,ConjAct.orbit_eq_carrier_conjClasses,
    ConjAct.stabilizer_eq_centralizer] at h
  have he : (ConjClasses.mk x).carrier = {g : G | IsConj g x} := by
    ext g
    rw [ConjClasses.mem_carrier_iff_mk_eq,ConjClasses.mk_eq_mk_iff_isConj]
    rfl
  rw [he] at h
  exact h


/-- Column orthogonality in a form that requires no classification of rows. -/
lemma column (S : Finset (G → ℂ)) (hs :
    ∀ f, f ∈ S ↔ ∃ (d : ℕ) (ρ : Representation ℂ G (Fin d → ℂ)),
        IsIrreducibleRep ρ ∧ f = ρ.character) (x : G) :
    ∑ i ∈ S, i x⁻¹ * i x = (Nat.card (Subgroup.centralizer {x}) : ℂ) := by
  let L := Finset.univ.filter (fun g : G => IsConj g x)
  let c : ℂ := L.card
  let f (g : G) : ℂ := c * (∑ i ∈ S, i x⁻¹ * i g) -
    (Nat.card G : ℂ) * (if IsConj g x then 1 else 0)
  have hc : ∀ g h : G, f (h * g * h⁻¹) = f g := by
    intro g h
    have hc : IsConj g (h * g * h⁻¹) := isConj_iff.mpr ⟨h, rfl⟩
    have he : IsConj (h * g * h⁻¹) x ↔ IsConj g x :=
      ⟨hc.trans, hc.symm.trans⟩
    unfold f
    simp only [he]
    congr 2
    exact Finset.sum_congr rfl fun i hi => by
      obtain ⟨_,ρ,_,rfl⟩ := (hs i).mp hi
      rw [Representation.char_conj]
  have ho : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V) [ρ.IsIrreducible], ∑ g, f g * ρ.character g⁻¹ = 0 := by
    intro V _ _ _ ρ _
    obtain ⟨d, σ, hir, hσ⟩ := coordinates ρ
    have hm : σ.character ∈ S := (hs _).mpr ⟨d,σ,hir,rfl⟩
    have hsum : ∑ g, (∑ i ∈ S, i x⁻¹ * i g) * σ.character g⁻¹ =
        σ.character x⁻¹ * Nat.card G := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single_of_mem σ.character hm]
      · rw [← Finset.mul_sum, row_orth _ _ hir hir, if_pos rfl]
      · intro i hi hne
        obtain ⟨_,τ,ht,rfl⟩ := (hs _).mp hi
        rw [← Finset.mul_sum, row_orth _ _ ht hir, if_neg hne, mul_zero]
    have hrest : ∑ g : G, (if IsConj g x then (1:ℂ) else 0) * σ.character g⁻¹ =
        c * σ.character x⁻¹ := by
      simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
      have h := Finset.sum_congr (s₁ := L) (s₂ := L)
        (f := fun g => σ.character g⁻¹) (g := fun _ => σ.character x⁻¹) rfl
        (fun g hg => by rw [inv_value, inv_value σ x, value_conj σ (Finset.mem_filter.mp hg).2])
      rw [h, Finset.sum_const, nsmul_eq_mul]
    rw [← hσ]
    simp only [f, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum,hrest]
    ring
  have ha := detects f hc ho x
  have he : c * (Nat.card (Subgroup.centralizer {x}) : ℂ) = Nat.card G := by
    have hl := class_length x
    have hL : Nat.card {g : G // IsConj g x} = L.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hL] at hl
    unfold c
    exact_mod_cast hl
  have hn : c ≠ 0 := left_ne_zero_of_mul (he.trans_ne (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
  apply mul_left_cancel₀ hn
  rw [he]
  simpa only [f, sub_eq_zero, if_pos (IsConj.refl x), mul_one] using ha

end FiniteGroup

section Symmetric
variable {n : ℕ}

lemma real_value {d : ℕ} (ρ : Representation ℂ (Equiv.Perm (Fin n)) (Fin d → ℂ))
    (g : Equiv.Perm (Fin n)) : (charRe ρ g : ℂ) = ρ.character g := by
  have hc : conj (ρ.character g) = ρ.character g := by
    rw [← inv_value]
    exact value_conj ρ (Equiv.Perm.isConj_iff_cycleType_eq.mpr g.cycleType_inv)
  exact Complex.conj_eq_iff_re.mp hc

lemma opposite {d : ℕ} (ρ : Representation ℂ (Equiv.Perm (Fin n)) (Fin d → ℂ))
    (hr : IsIrreducibleRep ρ) (t : Equiv.Perm (Fin n)) (ht : t.sign = -1) :
    ∃ σ : Representation ℂ (Equiv.Perm (Fin n)) (Fin d → ℂ),
      IsIrreducibleRep σ ∧ charRe σ t = -charRe ρ t := by
  let s : Equiv.Perm (Fin n) →* ℂ :=
    ((Int.castRingHom ℂ).toMonoidHom.comp (Units.coeHom ℤ)).comp Equiv.Perm.sign
  have hsign : s t = -1 := by simp [s, ht]
  let σ : Representation ℂ (Equiv.Perm (Fin n)) (Fin d → ℂ) :=
    { toFun := fun g => s g • ρ g
      map_one' := by simp
      map_mul' := fun g h => by
        apply LinearMap.ext
        intro v
        simp [Module.End.mul_apply, mul_smul]
        exact smul_comm _ _ _ }
  refine ⟨σ, ⟨hr.1, ?_⟩, ?_⟩
  · intro U hU
    apply hr.2 U
    intro g v hv
    have hh := U.smul_mem (s g⁻¹) (hU g v hv)
    change s g⁻¹ • (s g • ρ g v) ∈ U at hh
    rwa [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at hh
  · change (LinearMap.trace ℂ _ (s _ • ρ _)).re = _
    rw [hsign, map_smul, smul_eq_mul, neg_one_mul, Complex.neg_re]
    rfl

lemma real_column (S : Finset (Equiv.Perm (Fin n) → ℂ)) (hs :
    ∀ f, f ∈ S ↔ ∃ (d : ℕ) (ρ : Representation ℂ (Equiv.Perm (Fin n)) (Fin d → ℂ)),
        IsIrreducibleRep ρ ∧ f = ρ.character) (x : Equiv.Perm (Fin n)) :
    ∑ i ∈ S, (i x).re ^ 2 = (Nat.card (Subgroup.centralizer {x}) : ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_natCast, ← column S hs x]
  refine Finset.sum_congr rfl fun f hf => ?_
  obtain ⟨_,ρ,_,rfl⟩ := (hs f).mp hf
  change ((charRe ρ x ^ 2 : ℝ) : ℂ) = _
  rw [Complex.ofReal_pow, real_value, pow_two]
  exact congrArg (· * ρ.character x)
    (value_conj ρ (Equiv.Perm.isConj_iff_cycleType_eq.mpr x.cycleType_inv.symm))

lemma extremal (i j : Fin n) (hij : i ≠ j) :
    ∃ (d₀ : ℕ) (ρ₀ : Representation ℂ (Equiv.Perm (Fin n)) (Fin d₀ → ℂ)),
      IsIrreducibleRep ρ₀ ∧ charRe ρ₀ (Equiv.swap i j) ≤ 0 ∧
      (∀ d (ρ : Representation ℂ (Equiv.Perm (Fin n)) (Fin d → ℂ)),
        IsIrreducibleRep ρ → |charRe ρ (Equiv.swap i j)| ≤ -charRe ρ₀ (Equiv.swap i j)) ∧
      (Nat.card (Subgroup.centralizer {Equiv.swap i j}) : ℝ) ≤
        Nat.card (ConjClasses (Equiv.Perm (Fin n))) * (charRe ρ₀ (Equiv.swap i j)) ^ 2 := by
  obtain ⟨S, hcard, hs⟩ := table (Equiv.Perm (Fin n))
  let t := Equiv.swap i j
  have eq := real_column S hs t
  have hpos : (0 : ℝ) < Nat.card (Subgroup.centralizer {t}) :=
    by exact_mod_cast (Nat.card_pos (α := ↥(Subgroup.centralizer {t})))
  have hne : S.Nonempty := by
    by_contra! h
    rw [h, Finset.sum_empty] at eq
    exact hpos.ne eq
  obtain ⟨f, hf, hmin⟩ := S.exists_min_image (fun f => (f t).re) hne
  obtain ⟨d₀, ρ₀, hr, rfl⟩ := (hs _).mp hf
  have hmax : ∀ d (ρ : Representation ℂ (Equiv.Perm (Fin n)) (Fin d → ℂ)),
      IsIrreducibleRep ρ → |charRe ρ t| ≤ -charRe ρ₀ t := by
    intro d ρ hρ
    obtain ⟨σ, hσ, he⟩ := opposite ρ hρ t (Equiv.Perm.sign_swap hij)
    have low : charRe ρ₀ t ≤ charRe ρ t := hmin _ ((hs _).mpr ⟨d, ρ, hρ, rfl⟩)
    have high : charRe ρ₀ t ≤ charRe σ t := hmin _ ((hs _).mpr ⟨d, σ, hσ, rfl⟩)
    change charRe σ t = -charRe ρ t at he
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hn : charRe ρ₀ t ≤ 0 := by
    linarith [abs_nonneg (charRe ρ₀ t), hmax d₀ ρ₀ hr]
  refine ⟨d₀, ρ₀, hr, hn, hmax, ?_⟩
  calc
    (Nat.card (Subgroup.centralizer {t}) : ℝ) = _ := eq.symm
    _ ≤ ∑ _ ∈ S, (charRe ρ₀ t) ^ 2 := by
      refine Finset.sum_le_sum fun g hg => ?_
      obtain ⟨d, ρ, hir, rfl⟩ := (hs _).mp hg
      exact sq_le_sq.mpr ((hmax d ρ hir).trans_eq (abs_of_nonpos hn).symm)
    _ = S.card * (charRe ρ₀ t) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)

lemma entry_bound {d : ℕ} (ρ : Representation ℂ (Equiv.Perm (Fin n)) (Fin d → ℂ))
    (hr : IsIrreducibleRep ρ) (g : Equiv.Perm (Fin n)) :
    (charRe ρ g) ^ 2 ≤ (Nat.card (Subgroup.centralizer {g}) : ℝ) := by
  obtain ⟨S, _, hs⟩ := table (Equiv.Perm (Fin n))
  rw [← real_column S hs g]
  exact Finset.single_le_sum (f := fun f => (f g).re ^ 2)
    (fun f _ => sq_nonneg _) ((hs _).mpr ⟨d, ρ, hr, rfl⟩)

/-- In an odd column a nonzero entry appears together with its negative. -/
lemma odd_entry_bound {d : ℕ} (ρ : Representation ℂ (Equiv.Perm (Fin n)) (Fin d → ℂ))
    (hr : IsIrreducibleRep ρ) (g : Equiv.Perm (Fin n)) (hg : g.sign = -1) :
    2 * (charRe ρ g) ^ 2 ≤ (Nat.card (Subgroup.centralizer {g}) : ℝ) := by
  by_cases hz : charRe ρ g = 0
  · simp [hz]
  obtain ⟨σ, hσ, he⟩ := opposite ρ hr g hg
  have hn : ρ.character ≠ σ.character := by
    intro heq
    have hh : charRe ρ g = charRe σ g := congrArg Complex.re (congrFun heq g)
    exact hz (by linarith)
  obtain ⟨S, _, hs⟩ := table (Equiv.Perm (Fin n))
  have sub : ({ρ.character, σ.character} : Finset _) ⊆ S := by
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨(hs _).mpr ⟨d, ρ, hr, rfl⟩, (hs _).mpr ⟨d, σ, hσ, rfl⟩⟩
  rw [← real_column S hs g]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub
    (f := fun f => (f g).re ^ 2) (fun _ _ _ => sq_nonneg _))
  rw [Finset.sum_pair hn]
  change 2 * (charRe ρ g) ^ 2 ≤ (charRe ρ g) ^ 2 + (charRe σ g) ^ 2
  rw [he, neg_sq, two_mul]

end Symmetric

/-- Only large negative entries in even columns with large centralizers.
For each such individual entry, find a transposition entry at least as
large in absolute value. No single row need work for all entries. -/
def H1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ i j : Fin n, i ≠ j →
    ∀ g : Equiv.Perm (Fin n), g ≠ 1 → g.sign ≠ -1 →
    Nat.card (Subgroup.centralizer {Equiv.swap i j}) <
      Nat.card (ConjClasses (Equiv.Perm (Fin n))) * Nat.card (Subgroup.centralizer {g}) →
    ∀ d (ρ : Representation ℂ (Equiv.Perm (Fin n)) (Fin d → ℂ)),
      IsIrreducibleRep ρ → charRe ρ g < 0 →
      (Nat.card (Subgroup.centralizer {Equiv.swap i j}) : ℝ) <
        Nat.card (ConjClasses (Equiv.Perm (Fin n))) * (charRe ρ g) ^ 2 →
      ∃ (e : ℕ) (σ : Representation ℂ (Equiv.Perm (Fin n)) (Fin e → ℂ)),
        IsIrreducibleRep σ ∧ (charRe ρ g) ^ 2 ≤ (charRe σ (Equiv.swap i j)) ^ 2

/-- Odd columns other than transpositions. The centralizer cutoff here
is twice as strong, and the test compares absolute values. -/
def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ i j : Fin n, i ≠ j →
    ∀ g : Equiv.Perm (Fin n), ¬ IsConj g (Equiv.swap i j) → g.sign = -1 →
    2 * Nat.card (Subgroup.centralizer {Equiv.swap i j}) <
      Nat.card (ConjClasses (Equiv.Perm (Fin n))) * Nat.card (Subgroup.centralizer {g}) →
    ∀ d (ρ : Representation ℂ (Equiv.Perm (Fin n)) (Fin d → ℂ)),
      IsIrreducibleRep ρ →
      (Nat.card (Subgroup.centralizer {Equiv.swap i j}) : ℝ) <
        Nat.card (ConjClasses (Equiv.Perm (Fin n))) * (charRe ρ g) ^ 2 →
      ∃ (e : ℕ) (σ : Representation ℂ (Equiv.Perm (Fin n)) (Fin e → ℂ)),
        IsIrreducibleRep σ ∧ (charRe ρ g) ^ 2 ≤ (charRe σ (Equiv.swap i j)) ^ 2

/-- Necessity of both local conditions. The odd case uses the sign
twist when the given entry is positive. -/
lemma necessary (h : ∀ n : ℕ, 2 ≤ n →
      ∃ (d₀ : ℕ) (ρ₀ : Representation ℂ (Equiv.Perm (Fin n)) (Fin d₀ → ℂ)) (i j : Fin n),
        IsIrreducibleRep ρ₀ ∧ i ≠ j ∧
        ∀ (d : ℕ) (ρ : Representation ℂ (Equiv.Perm (Fin n)) (Fin d → ℂ))
          (g : Equiv.Perm (Fin n)), IsIrreducibleRep ρ → charRe ρ₀ (Equiv.swap i j) ≤ charRe ρ g) :
    H1 ∧ H2 := by
  constructor
  · intro n hn i j hij g _ _ _ d ρ hr neg _
    obtain ⟨e, σ, a, b, hs, hab, hm⟩ := h n hn
    have he : charRe σ (Equiv.swap i j) = charRe σ (Equiv.swap a b) :=
      congrArg Complex.re (value_conj σ (Equiv.Perm.isConj_swap hij hab))
    refine ⟨e, σ, hs, sq_le_sq.mpr ?_⟩
    rw [he, abs_of_neg neg]
    exact (neg_le_neg (hm d ρ g hr)).trans (neg_le_abs _)
  · intro n hn i j hij g _ ho _ d ρ hr _
    obtain ⟨e, σ, a, b, hs, hab, hm⟩ := h n hn
    have he : charRe σ (Equiv.swap i j) = charRe σ (Equiv.swap a b) :=
      congrArg Complex.re (value_conj σ (Equiv.Perm.isConj_swap hij hab))
    obtain ⟨τ, hτ, ht⟩ := opposite ρ hr g ho
    refine ⟨e, σ, hs, sq_le_sq.mpr ?_⟩
    rw [he]
    refine le_trans (b := -charRe σ (Equiv.swap a b)) ?_ (neg_le_abs _)
    exact abs_le.mpr ⟨by simpa using hm d ρ g hr, by linarith [hm d τ g hτ]⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a061220.main := by
  intro even odd n hn
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i,j]
  let t := Equiv.swap i j
  let K := Nat.card (ConjClasses (Equiv.Perm (Fin n)))
  obtain ⟨d₀, ρ₀, h₀, hnon, hmax, hsize⟩ := extremal i j hij
  refine ⟨d₀, ρ₀, i, j, h₀, hij, ?_⟩
  intro d ρ g hr
  by_contra! h
  have neg : charRe ρ g < 0 := h.trans_le hnon
  have ne : g ≠ 1 := by
    rintro rfl
    change (ρ.character 1).re < 0 at neg
    rw [Representation.char_one, Complex.natCast_re] at neg
    exact (Nat.cast_nonneg _).not_gt neg
  have gap : |charRe ρ₀ t| < |charRe ρ g| := by
    rw [abs_of_nonpos hnon, abs_of_neg neg]
    exact neg_lt_neg h
  have large : (Nat.card (Subgroup.centralizer {t}) : ℝ) < K * (charRe ρ g) ^ 2 := by
    have : Nonempty (ConjClasses (Equiv.Perm (Fin n))) := ⟨ConjClasses.mk 1⟩
    have kpos : (0 : ℝ) < K := by exact_mod_cast (Nat.card_pos (α := ConjClasses (Equiv.Perm (Fin n))))
    exact hsize.trans_lt (mul_lt_mul_of_pos_left (sq_lt_sq.mpr gap) kpos)
  have impossible (e : ℕ) (σ : Representation ℂ (Equiv.Perm (Fin n)) (Fin e → ℂ))
      (hs : IsIrreducibleRep σ) (hsq : (charRe ρ g) ^ 2 ≤ (charRe σ t) ^ 2) : False := by
    have hb := (sq_le_sq.mp hsq).trans (hmax e σ hs)
    rw [abs_of_nonpos hnon] at gap
    exact gap.not_ge hb
  by_cases hc : IsConj g t
  · exact impossible d ρ hr (le_of_eq (by
      have hh : charRe ρ g = charRe ρ t := congrArg Complex.re (value_conj ρ hc)
      rw [hh]))
  by_cases ho : g.sign = -1
  · have cut : 2 * Nat.card (Subgroup.centralizer {t}) < K * Nat.card (Subgroup.centralizer {g}) := by
      have r : 2 * (Nat.card (Subgroup.centralizer {t}) : ℝ) <
          K * (Nat.card (Subgroup.centralizer {g}) : ℝ) := by
        have u := mul_le_mul_of_nonneg_left (odd_entry_bound ρ hr g ho) (Nat.cast_nonneg K)
        linarith
      exact_mod_cast r
    obtain ⟨e, σ, hs, hsq⟩ := odd n hn i j hij g hc ho cut d ρ hr large
    exact impossible e σ hs hsq
  · have cut : Nat.card (Subgroup.centralizer {t}) < K * Nat.card (Subgroup.centralizer {g}) := by
      have r := large.trans_le (mul_le_mul_of_nonneg_left (entry_bound ρ hr g) (Nat.cast_nonneg K))
      exact_mod_cast r
    obtain ⟨e, σ, hs, hsq⟩ := even n hn i j hij g ne ho cut d ρ hr neg large
    exact impossible e σ hs hsq

end OMA.R_oeis_a061220_R1
