import OMAReductions.R_mo_191485_R1
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain

-- Credit: @GusEllerm

/-! Credit: @bigdegenenergy -/

open OMA.S_mo_191485

private theorem completeArtin (m : ℕ) :
    Nonempty ((Fin m → Multiplicative ℤ) ≃* Artin (⊤ : SimpleGraph (Fin m))) := by
  let Γ : SimpleGraph (Fin m) := ⊤
  let a : Fin m → Artin Γ := PresentedGroup.of
  let u : Fin m → (Fin m → Multiplicative ℤ) :=
    fun i => Pi.mulSingle i (Multiplicative.ofAdd 1)
  let f : Artin Γ →* (Fin m → Multiplicative ℤ) :=
    PresentedGroup.toGroup (f := u) (by
      rintro r ⟨i, j, _, rfl⟩
      simp [mul_assoc])
  have hf (i : Fin m) : f (a i) = u i := PresentedGroup.toGroup.of _
  have ha : Pairwise (fun (i j : Fin m) => Commute (a i) (a j)) := by
    intro i j hij
    have hr : FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹ *
        (FreeGroup.of j)⁻¹ ∈ relators Γ := ⟨i, j, hij, rfl⟩
    apply commutatorElement_eq_one_iff_commute.mp
    simpa only [commutatorElement_def, map_mul, map_inv, a, PresentedGroup.of] using
      PresentedGroup.one_of_mem hr
  let q (i : Fin m) : Multiplicative ℤ →* Artin Γ := zpowersHom _ (a i)
  have hq : Pairwise (fun (i j : Fin m) => ∀ x y, Commute (q i x) (q j y)) := by
    intro i j hij x y
    exact (ha hij).zpow_zpow x.toAdd y.toAdd
  let g : (Fin m → Multiplicative ℤ) →* Artin Γ := MonoidHom.noncommPiCoprod q hq
  have hg (i : Fin m) (x : Multiplicative ℤ) : g (Pi.mulSingle i x) = (a i) ^ x.toAdd :=
    MonoidHom.noncommPiCoprod_mulSingle q (hcomm := hq) i x
  have hgf : g.comp f = MonoidHom.id (Artin Γ) := by
    apply PresentedGroup.ext
    intro i
    change g (f (a i)) = a i
    rw [hf]
    change g (Pi.mulSingle i (Multiplicative.ofAdd 1)) = a i
    rw [hg]
    exact zpow_one _
  have hfg : f.comp g = MonoidHom.id (Fin m → Multiplicative ℤ) := by
    apply MonoidHom.pi_ext
    intro i x
    change f (g (Pi.mulSingle i x)) = Pi.mulSingle i x
    rw [hg, map_zpow, hf]
    change (Pi.mulSingle i (Multiplicative.ofAdd (1 : ℤ)) : Fin m → Multiplicative ℤ) ^
      x.toAdd = Pi.mulSingle i x
    have hx : (Multiplicative.ofAdd (1 : ℤ)) ^ x.toAdd = x := by
      calc
        _ = Multiplicative.ofAdd x.toAdd := by
          simpa only [one_mul] using (Int.ofAdd_mul 1 x.toAdd).symm
        _ = x := rfl
    rw [← Pi.mulSingle_zpow, hx]
  exact ⟨{ toFun := g
           invFun := f
           left_inv := fun x => DFunLike.congr_fun hfg x
           right_inv := fun x => DFunLike.congr_fun hgf x
           map_mul' := g.map_mul }⟩

private theorem subgroupLattice {n : ℕ} (M : Subgroup (Multiplicative (Fin n → ℤ))) :
    ∃ m : ℕ, Nonempty (M ≃* Multiplicative (Fin m → ℤ)) := by
  let N : Submodule ℤ (Fin n → ℤ) := M.toAddSubgroup.toIntSubmodule
  let j : M ≃* Multiplicative N :=
    { toFun := fun x => Multiplicative.ofAdd ⟨x.val.toAdd, x.property⟩
      invFun := fun x => ⟨Multiplicative.ofAdd x.toAdd.val, x.toAdd.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  obtain ⟨m, b⟩ := N.basisOfPid (Pi.basisFun ℤ (Fin n))
  exact ⟨m, ⟨j.trans b.equivFun.toAddEquiv.toMultiplicative⟩⟩

private theorem fullOrbit {J : Type} [Group J] (P : Subgroup J) [P.FiniteIndex]
    {m : ℕ} (e : P ≃* Multiplicative (Fin m → ℤ)) : VirtuallyCompactSpecial J := by
  obtain ⟨d⟩ := completeArtin m
  let t : Multiplicative (Fin m → ℤ) ≃* (Fin m → Multiplicative ℤ) :=
    { toFun := fun x i => Multiplicative.ofAdd (x.toAdd i)
      invFun := fun x => Multiplicative.ofAdd (fun i => (x i).toAdd)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  let f := e.trans (t.trans d)
  refine ⟨P, inferInstance, m, ⊤, f.toMonoidHom, f.injective, ?_⟩
  refine ⟨Set.univ, ⟨1, Set.mem_univ _⟩, ?_, ?_, {1}, Set.finite_singleton _,
    Set.subset_univ _, ?_⟩
  · exact fun _ _ _ _ _ _ => Set.mem_univ _
  · exact fun _ _ _ => Set.mem_univ _
  · intro x _
    exact ⟨1, rfl, f.symm x, by simp [f.apply_symm_apply]⟩

theorem OMA.solution : OMA.R_mo_191485_R1.H1 := by
  intro G _ L n hL he K
  obtain ⟨e⟩ := he
  let P := L.subgroupOf K
  let Q := K.subgroupOf L
  let p : P ≃* Q :=
    { toFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      invFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  obtain ⟨m, ⟨b⟩⟩ := subgroupLattice (Q.map e.toMonoidHom)
  exact fullOrbit P (p.trans ((Q.equivMapOfInjective e.toMonoidHom e.injective).trans b))
