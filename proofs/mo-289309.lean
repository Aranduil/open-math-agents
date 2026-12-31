import OMAStatements.S_mo_289309
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

-- Credit: @pankajarm

namespace OMA.P289309

open OMA.S_mo_289309 MulOpposite

section General

variable {A : Type} [Ring A] [IsLocalRing A]

def dualEquiv : LeftDual A (SimpleLeftModule A) ≃ₗ[Aᵐᵒᵖ]
    rightAnnihilator A (nonunitsIdeal A : Set A) where
  toFun f := ⟨f (Submodule.Quotient.mk 1), fun a ha => by
    rw [← smul_eq_mul, ← f.map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
      (Submodule.Quotient.mk_eq_zero _).2 ha, map_zero]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := (nonunitsIdeal A).liftQ (LinearMap.toSpanSingleton A A x.1) x.2
  left_inv f := Submodule.linearMap_qext _ (LinearMap.ext_ring (one_smul A _))
  right_inv x := Subtype.ext (one_smul A _)

def ddEquiv := LinearEquiv.congrLeft A A (dualEquiv (A := A))

def gen (y : A) : cyclicRightIdeal A y := ⟨y, Submodule.mem_span_singleton_self y⟩

noncomputable def cycEquiv (y : A) : (cyclicRightIdeal A y →ₗ[Aᵐᵒᵖ] A) ≃ₗ[A] doubleAnnihilatorIdeal A y where
  toFun f := ⟨f (gen y), fun b hb =>
    (f.map_smul (op b) _).symm.trans ((congrArg f (Subtype.ext hb : op b • gen y = 0)).trans f.map_zero)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := (LinearPMap.mkSpanSingleton' y c.1 fun r => c.2 r.unop).toFun
  left_inv f := LinearMap.ext fun ⟨w, hw⟩ => by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hw
    exact (LinearPMap.mkSpanSingleton'_apply ..).trans (f.map_smul r (gen y)).symm
  right_inv c := Subtype.ext (LinearPMap.mkSpanSingleton'_apply_self ..)

lemma hq (f : A ⧸ nonunitsRightIdeal A →ₗ[Aᵐᵒᵖ] A) (a : A) :
    f (Submodule.Quotient.mk 1) * a = f (Submodule.Quotient.mk a) :=
  (f.map_smul (op a) (Submodule.Quotient.mk 1)).symm.trans
    (congrArg (fun z => f (Submodule.Quotient.mk z)) (one_mul a))

def quotEquiv : (A ⧸ nonunitsRightIdeal A →ₗ[Aᵐᵒᵖ] A) ≃ₗ[A]
    leftAnnihilator A (nonunitsIdeal A : Set A) where
  toFun f := ⟨f (Submodule.Quotient.mk 1), fun a ha => by
    rw [hq, (Submodule.Quotient.mk_eq_zero (nonunitsRightIdeal A)).2 ha, map_zero]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := (nonunitsRightIdeal A).liftQ (LinearMap.mulLeft Aᵐᵒᵖ c.1) c.2
  left_inv f := Submodule.linearMap_qext _ (LinearMap.ext (hq f))
  right_inv c := Subtype.ext (mul_one c.1)

lemma not_indec {M L : Type*} [AddCommGroup M] [Module A M] [AddCommGroup L] [Module A L]
    [Nontrivial L] (n : ℕ) (E : M ≃ₗ[A] (Fin (n + 2) → L)) : ¬ IsIndecomposableModule A M := by
  intro h
  obtain ⟨l, hl⟩ := exists_ne (0 : L)
  let F := (Fin.consLinearEquiv A fun _ : Fin (n + 2) => L).trans E.symm
  rcases h.2 _ _ ((Submodule.orderIsoMapComap F).isCompl LinearMap.isCompl_range_inl_inr) with h1 | h1
  · have := (Submodule.eq_bot_iff _).1 h1 _ ⟨_, ⟨l, rfl⟩, rfl⟩
    exact hl (by simpa [F] using congrFun (congrArg E this) 0)
  · have := (Submodule.eq_bot_iff _).1 h1 _ ⟨_, ⟨fun _ => l, rfl⟩, rfl⟩
    exact hl (by simpa [F] using congrFun (congrArg E this) 1)

lemma indec_of_cyclic {M : Type*} [AddCommGroup M] [Module A M] {g : M} (hg : g ≠ 0)
    (gen' : ∀ m : M, ∃ a : A, m = a • g) : IsIndecomposableModule A M := by
  refine ⟨⟨g, 0, hg⟩, fun M1 M2 hc => ?_⟩
  obtain ⟨m, h1, n, h2, hs⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top : g ∈ M1 ⊔ M2)
  obtain ⟨a, rfl⟩ := gen' m
  replace h2 : (1 - a) • g ∈ M2 := by rwa [sub_smul, one_smul, ← eq_sub_of_add_eq' hs]
  have key : ∀ (N K : Submodule A M) (c : A), IsUnit c → c • g ∈ N → IsCompl N K → K = ⊥ :=
    fun N K c hc h hNK => eq_bot_of_top_isCompl ((show N = ⊤ from eq_top_iff.2 fun m _ => by
      obtain ⟨d, rfl⟩ := gen' m
      exact N.smul_mem d ((N.smul_mem_iff_of_isUnit hc).1 h)) ▸ hNK)
  exact (IsLocalRing.isUnit_or_isUnit_of_add_one (add_sub_cancel a 1)).symm.imp
    (fun h => key M2 M1 _ h h2 hc.symm) (fun h => key M1 M2 a h h1 hc)

end General

lemma not_inj {R : Type} [Ring R] (u1 u2 : R) (h : ∀ a, a * u2 = 0 → a * u1 = 0)
    (hn : ∀ c, u2 * c ≠ u1) : ¬ Module.Injective R R := fun hI => by
  obtain ⟨g, hg⟩ := Module.Baer.of_injective hI _ (LinearPMap.mkSpanSingleton' u2 u1 h).toFun
  apply hn (g 1)
  rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one, hg _ (Submodule.mem_span_singleton_self _)]
  exact LinearPMap.mkSpanSingleton'_apply_self ..

def Lm (a : Fin 6 → ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  !![a 0, 0, 0, 0; a 1 + a 2, a 0, 0, 0; a 4, a 2, a 0, 0; a 5, a 3, a 1, a 0]

def mulc (a b : Fin 6 → ℚ) : Fin 6 → ℚ :=
  ![a 0 * b 0, a 1 * b 0 + a 0 * b 1, a 2 * b 0 + a 0 * b 2, a 3 * b 0 + a 1 * b 2 + a 0 * b 3,
    a 4 * b 0 + a 2 * b 1 + a 2 * b 2 + a 0 * b 4,
    a 5 * b 0 + a 3 * b 1 + a 3 * b 2 + a 1 * b 4 + a 0 * b 5]

lemma Lm_mul (a b : Fin 6 → ℚ) : Lm a * Lm b = Lm (mulc a b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Lm, mulc, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

lemma mem_scalar (r : ℚ) : algebraMap ℚ (Matrix (Fin 4) (Fin 4) ℚ) r ∈ Set.range Lm :=
  ⟨![r, 0, 0, 0, 0, 0], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Lm, Algebra.algebraMap_eq_smul_one]⟩

def Asub : Subalgebra ℚ (Matrix (Fin 4) (Fin 4) ℚ) where
  carrier := Set.range Lm
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, (Lm_mul a b).symm⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by ext i j; fin_cases i <;> fin_cases j <;> simp [Lm] <;> ring⟩
  one_mem' := by simpa using mem_scalar 1
  zero_mem' := by simpa using mem_scalar 0
  algebraMap_mem' := mem_scalar

abbrev AA := ↥Asub

instance : Module.Finite ℚ AA := Module.Finite.of_injective Asub.val.toLinearMap Subtype.val_injective

def mk (a : Fin 6 → ℚ) : AA := ⟨Lm a, a, rfl⟩

def invc (a : Fin 6 → ℚ) : Fin 6 → ℚ :=
  let b0 := (a 0)⁻¹
  let b1 := -(a 1 * b0) / a 0
  let b2 := -(a 2 * b0) / a 0
  let b3 := -(a 3 * b0 + a 1 * b2) / a 0
  let b4 := -(a 4 * b0 + a 2 * b1 + a 2 * b2) / a 0
  let b5 := -(a 5 * b0 + a 3 * b1 + a 3 * b2 + a 1 * b4) / a 0
  ![b0, b1, b2, b3, b4, b5]

lemma isU (m : AA) : IsUnit m ↔ m.1 0 0 ≠ 0 := by
  obtain ⟨_, a, rfl⟩ := m
  change _ ↔ a 0 ≠ 0
  refine ⟨?_, fun h => ⟨⟨_, mk (invc a), ?_, ?_⟩, rfl⟩⟩
  · rintro ⟨u, hu⟩ h
    have := congrArg (fun x : AA => x.1 0 0) u.mul_inv
    simp [hu, Matrix.mul_apply, Fin.sum_univ_four, Lm, h] at this
  all_goals
    refine Subtype.ext ((Lm_mul _ _).trans ?_)
    ext i j; fin_cases i <;> fin_cases j <;> simp [Lm, mulc, invc, h] <;> field_simp <;> ring

instance : IsLocalRing AA := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
  rw [isU, isU]
  change a.1 0 0 ≠ 0 ∨ 1 - a.1 0 0 ≠ 0
  by_cases h : a.1 0 0 = 0 <;> simp [h]

lemma memJ (a : AA) : a ∈ nonunitsIdeal AA ↔ a.1 0 0 = 0 := (isU a).not.trans not_not

lemma hy (a : AA) (ha : a ∈ nonunitsIdeal AA) :
    a * mk ![0, 0, 0, 1, 0, 0] = 0 ∧ mk ![0, 0, 0, 0, 1, 0] * a = 0 := by
  obtain ⟨_, b, rfl⟩ := a
  have h : b 0 = 0 := (memJ _).1 ha
  constructor <;> refine Subtype.ext ((Lm_mul _ _).trans ?_) <;> ext i j <;>
    fin_cases i <;> fin_cases j <;> simp [Lm, mulc, h]

lemma F2 : rightAnnihilator AA (nonunitsIdeal AA : Set AA) =
    cyclicRightIdeal AA (mk ![0, 0, 0, 1, 0, 0]) := by
  refine le_antisymm ?_ (Submodule.span_le.2 (Set.singleton_subset_iff.2 fun a h => (hy a h).1))
  rintro ⟨_, b, rfl⟩ hv
  have h : Lm (mulc ![0, 1, 1, 0, 0, 0] b) = 0 := (Lm_mul _ b).symm.trans
    (congrArg Subtype.val (hv (mk ![0, 1, 1, 0, 0, 0]) ((memJ _).2 rfl)))
  have h0 : b 0 = 0 := by simpa [Lm, mulc] using congrFun₂ h 3 2
  have h2 : b 2 = 0 := by simpa [Lm, mulc] using congrFun₂ h 3 1
  have h1 : b 1 = 0 := by simpa [Lm, mulc, h2] using congrFun₂ h 2 0
  have h4 : b 4 = 0 := by simpa [Lm, mulc] using congrFun₂ h 3 0
  refine Submodule.mem_span_singleton.2 ⟨op (mk ![b 3, b 5, 0, 0, 0, 0]),
    Subtype.ext ((Lm_mul _ _).trans (congrArg Lm ?_))⟩
  funext i; fin_cases i <;> simp [mulc, h0, h1, h2, h4]

lemma hz : mk ![0, 0, 1, 0, 0, 0] ∈ doubleAnnihilatorIdeal AA (mk ![0, 0, 0, 1, 0, 0]) := by
  rintro ⟨_, b, rfl⟩ h
  replace h : Lm (mulc ![0, 0, 0, 1, 0, 0] b) = 0 := (Lm_mul _ _).symm.trans (congrArg Subtype.val h)
  have h0 : b 0 = 0 := by simpa [Lm, mulc] using congrFun₂ h 3 1
  have h1 : b 1 + b 2 = 0 := by simpa [Lm, mulc] using congrFun₂ h 3 0
  refine Subtype.ext ((Lm_mul _ _).trans ?_)
  ext i j; fin_cases i <;> fin_cases j <;> simp [Lm, mulc, h0, h1]

lemma hgen (m : AA) (hm : m ∈ doubleAnnihilatorIdeal AA (mk ![0, 0, 0, 1, 0, 0])) :
    ∃ a : AA, a * mk ![0, 0, 1, 0, 0, 0] = m := by
  obtain ⟨_, b, rfl⟩ := m
  have h : Lm (mulc b ![0, 0, 0, 0, 1, 0]) = 0 := (Lm_mul _ _).symm.trans
    (congrArg Subtype.val (hm (mk ![0, 0, 0, 0, 1, 0]) (Subtype.ext ((Lm_mul _ _).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Lm, mulc])))))
  have h0 : b 0 = 0 := by simpa [Lm, mulc] using congrFun₂ h 2 0
  have h1 : b 1 = 0 := by simpa [Lm, mulc] using congrFun₂ h 3 0
  refine ⟨mk ![b 2, b 3, b 4, b 5, 0, 0], Subtype.ext ((Lm_mul _ _).trans (congrArg Lm ?_))⟩
  funext i; fin_cases i <;> simp [mulc, h0, h1]

lemma ninjAA : ¬ Module.Injective AA AA := by
  refine not_inj (mk ![0, 0, 0, 1, 0, 0]) (mk ![0, 0, 0, 0, 0, 1]) (fun a ha => (hy a fun h =>
    one_ne_zero (congrFun₂ (congrArg Subtype.val (h.mul_right_eq_zero.1 ha)) 3 0)).1) fun c hc => ?_
  obtain ⟨_, b, rfl⟩ := c
  have := congrFun₂ ((Lm_mul _ _).symm.trans (congrArg Subtype.val hc)) 3 1
  simp [mk, Lm, mulc] at this

lemma ninjAAop : ¬ Module.Injective AAᵐᵒᵖ AAᵐᵒᵖ := by
  refine not_inj (op (mk ![0, 0, 0, 0, 1, 0])) (op (mk ![0, 0, 0, 0, 0, 1]))
    (fun a ha => congrArg op (hy a.unop fun h =>
      one_ne_zero (congrFun₂ (congrArg Subtype.val (h.mul_left_eq_zero.1 (congrArg unop ha))) 3 0)).2)
    fun c hc => ?_
  obtain ⟨⟨_, b, rfl⟩⟩ := c
  have := congrFun₂ ((Lm_mul _ _).symm.trans (congrArg (fun m => m.unop.1) hc)) 2 0
  simp [mk, Lm, mulc] at this

lemma indecAA : IsIndecomposableModule AA (DoubleDual AA (SimpleLeftModule AA)) := by
  let e := ddEquiv.trans
    ((LinearEquiv.congrLeft AA AA (LinearEquiv.ofEq _ _ F2)).trans (cycEquiv _))
  refine indec_of_cyclic (g := e.symm ⟨_, hz⟩) (e.symm.map_ne_zero_iff.2 fun h =>
    one_ne_zero (congrFun₂ (congrArg (fun m => m.1.1) h) 2 1)) fun m => ?_
  obtain ⟨a, ha⟩ := hgen _ (e m).2
  exact ⟨a, e.injective (by simpa using Subtype.ext ha.symm)⟩

end OMA.P289309

open OMA.P289309 OMA.S_mo_289309 in
theorem OMA.solution : type_of% @OMA.S_mo_289309.main := by
  refine ⟨⟨⟨AA, inferInstance, inferInstance, inferInstance⟩, inferInstance,
    IsArtinianRing.of_finite ℚ _, IsArtinianRing.of_finite ℚ _, ninjAA, ninjAAop,
    isSimpleModule_iff_isCoatom.2 ⟨fun h => (h ▸ Submodule.mem_top : (1 : AA) ∈ nonunitsIdeal AA)
      isUnit_one, fun I hI => let ⟨_, h, hu⟩ := SetLike.exists_of_lt hI
                              Ideal.eq_top_of_isUnit_mem I h (not_not.1 hu)⟩, indecAA⟩,
    fun _ _ _ => ⟨⟨dualEquiv⟩, ⟨ddEquiv⟩⟩, ?_, ?_⟩
  · intro A _ _ n y ⟨e⟩
    exact ⟨ddEquiv.trans ((LinearEquiv.congrLeft A A e).trans
      ((LinearMap.lsum Aᵐᵒᵖ (fun i => cyclicRightIdeal A (y i)) A).symm.trans
        (LinearEquiv.piCongrRight fun i => cycEquiv (y i))))⟩
  · intro A _ _ t ⟨e⟩
    have E := ddEquiv.trans ((LinearEquiv.congrLeft A A e).trans
      ((LinearMap.lsum Aᵐᵒᵖ (fun _ : Fin t => A ⧸ nonunitsRightIdeal A) A).symm.trans
        (LinearEquiv.piCongrRight fun _ => quotEquiv)))
    refine ⟨⟨E⟩, fun ht _ => ?_⟩
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
    exact not_indec s E
