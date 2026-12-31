import OMAStatements.S_mo_469940
-- Credit: @Qwert-ly
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.Analysis.Real.Sqrt
import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic

/-
Largest central quotient in degree eight with prime support in {2, 3, 5}.

This reduction follows the argument of @Cameron-Lyons in notes 3285521–3285524 and 3285582.
The two simple-group inputs and the final implication are in the last section.
The theorem attained proves the lower bound without either input.
-/

namespace OMA.R_mo_469940_R1

-- The eight-letter argument and the two families of quadratic refinements.

section EightLetters

open Equiv MulAction Set
open scoped Pointwise

private theorem perm_card (A : Type) [Finite A] :
    Nat.card (Perm A) = (Nat.card A).factorial := by
  classical
  let := Fintype.ofFinite A
  simp [Nat.card_eq_fintype_card, Fintype.card_perm]

private theorem orb_dvd {G X : Type} [Group G] [MulAction G X] (x : X) :
    (orbit G x).ncard ∣ Nat.card G := by
  rw [← index_stabilizer]
  exact Subgroup.index_dvd_card _

private theorem restr_dvd {A : Type} [Finite A] (K : Subgroup (Perm A)) (S : Set A)
    (h : ∀ (g : K) x, g • x ∈ S ↔ x ∈ S) :
    Nat.card K ∣ S.ncard.factorial * Sᶜ.ncard.factorial := by
  let r : K →* Perm S × Perm (↥Sᶜ) := {
    toFun := fun g => (g.val.subtypePerm (h g),
      g.val.subtypePerm (fun x => not_congr (h g x)))
    map_one' := by
      apply Prod.ext <;> ext <;> rfl
    map_mul' := by
      intro x y
      apply Prod.ext <;> ext <;> rfl }
  have hi : Function.Injective r := by
    intro g k he
    apply Subtype.ext
    ext x
    by_cases hx : x ∈ S
    · exact congrArg Subtype.val (congrArg (fun p => p.1 (⟨x, hx⟩ : S)) he)
    · exact congrArg Subtype.val (congrArg (fun p => p.2 (⟨x, hx⟩ : ↥Sᶜ)) he)
  simpa only [Nat.card_prod, perm_card, Nat.card_coe_set_eq] using
    Subgroup.card_dvd_of_injective r hi

private theorem proper_orbit_bound {A : Type} [Finite A] (ha : Nat.card A = 8)
    (K : Subgroup (Perm A)) (h7 : ¬ 7 ∣ Nat.card K) (i : A) (hi : orbit K i ≠ univ) :
    Nat.card K ≤ 1440 := by
  have hpos := (ncard_pos (by toFinite_tac)).mpr (show (orbit K i).Nonempty from ⟨i, mem_orbit_self i⟩)
  have hlt := ncard_lt_ncard (ssubset_univ_iff.mpr hi)
  rw [ncard_univ, ha] at hlt
  have hd := restr_dvd K (orbit K i) (by
    intro g x
    constructor
    · intro hx
      simpa using mem_orbit_of_mem_orbit g⁻¹ hx
    · exact mem_orbit_of_mem_orbit g)
  rw [ncard_compl, ha] at hd
  have hc := Nat.coprime_comm.mp ((show Nat.Prime 7 by decide).coprime_iff_not_dvd.mpr h7)
  have aux (h : Nat.card K ∣ 5040) : Nat.card K ≤ 1440 :=
    (Nat.le_of_dvd (by decide : 0 < 720) (hc.dvd_of_dvd_mul_right h)).trans (by decide)
  generalize (orbit K i).ncard = m at *
  interval_cases m
  · exact aux hd
  · exact Nat.le_of_dvd (by decide : 0 < 1440) hd
  · exact (Nat.le_of_dvd (by decide : 0 < 720) hd).trans (by decide)
  · exact (Nat.le_of_dvd (by decide : 0 < 576) hd).trans (by decide)
  · exact (Nat.le_of_dvd (by decide : 0 < 720) hd).trans (by decide)
  · exact Nat.le_of_dvd (by decide : 0 < 1440) hd
  · exact aux hd

-- For each of the three fixed letters, a point stabilizer cannot
-- be transitive on the seven others. Any letter in the missing orbit
-- is fixed by every conjugate of the cycle that fixes this point.
private theorem missing_partner {G A : Type} [Group G] [MulAction G A]
    [Finite A] (ha : Nat.card A = 8) (h7 : ¬ 7 ∣ Nat.card G)
    (F : Set A) (hf : F.ncard = 3)
    (ht : ∀ x ∉ F, ∀ y ∉ F, ∃ k : G, (∀ z ∈ F, k • z = z) ∧ k • x = y)
    (i : A) (hi : i ∈ F) :
    ∃ j, i ≠ j ∧ ∀ g : G, g • i ∈ F → g • j ∈ F := by
  have hfc := ncard_compl F
  rw [ha, hf] at hfc
  obtain ⟨x, hx⟩ := (ncard_pos (by toFinite_tac)).mp (show 0 < Fᶜ.ncard by omega)
  let P := stabilizer G i
  let S := orbit P x
  have hs : S ⊆ ({i} : Set A)ᶜ := by
    rintro y ⟨k, rfl⟩ he
    change (k.val : G) • x = i at he
    have eq := (MulAction.injective k.val) (he.trans (mem_stabilizer_iff.mp k.property).symm)
    exact hx (eq.symm ▸ hi)
  have hn : S ≠ ({i} : Set A)ᶜ := by
    intro he
    have hd : S.ncard ∣ Nat.card G :=
      (orb_dvd (G := P) x).trans P.card_subgroup_dvd_card
    rw [he, ncard_compl, ha, ncard_singleton] at hd
    exact h7 hd
  obtain ⟨j, hj, hj'⟩ := (ssubset_iff_of_subset hs).mp (ssubset_of_subset_of_ne hs hn)
  refine ⟨j, Ne.symm (show j ≠ i from hj), ?_⟩
  intro g hgi
  by_contra hgj
  have hg : (g⁻¹ • F).ncard = 3 := by
    rw [show g⁻¹ • F = (g⁻¹ • ·) '' F from rfl, ncard_image_of_injective F
      (MulAction.injective _), hf]
  have hl := ncard_union_le F (g⁻¹ • F)
  have hu := ncard_compl (F ∪ g⁻¹ • F)
  obtain ⟨u, hu⟩ := (ncard_pos (by toFinite_tac)).mp (show 0 < (F ∪ g⁻¹ • F)ᶜ.ncard by omega)
  have hu1 : u ∉ F := fun h => hu (Or.inl h)
  have hu2 : g • u ∉ F := fun h =>
    hu (Or.inr (mem_smul_set.mpr ⟨_, h, inv_smul_smul g u⟩))
  obtain ⟨k, hk, hku⟩ := ht x hx u hu1
  obtain ⟨l, hl, hlj⟩ := ht _ hu2 _ hgj
  have hm : g⁻¹ * l * g * k ∈ P := by
    rw [show P = stabilizer G i from rfl, mem_stabilizer_iff]
    simp only [mul_smul, hk i hi, hl _ hgi, inv_smul_smul]
  apply hj'
  refine ⟨⟨_, hm⟩, ?_⟩
  change (g⁻¹ * l * g * k) • x = j
  simp only [mul_smul, hku, hlj, inv_smul_smul]

private theorem three_block {G A : Type} [Group G] [Finite G] [MulAction G A]
    [IsPretransitive G A] (F : Set A) (hf : F.ncard = 3)
    (hp : ∀ i ∈ F, ∃ j, i ≠ j ∧ ∀ g : G, g • i ∈ F → g • j ∈ F) :
    IsBlock G F := by
  let S := fun i : A => {g : G | g • i ∈ F}
  have pair (i : A) (hi : i ∈ F) : ∃ j ∈ F, i ≠ j ∧ S i = S j := by
    obtain ⟨j, hne, h⟩ := hp i hi
    have hj : j ∈ F := by simpa using h 1 (by simpa)
    obtain ⟨g, hg⟩ := exists_smul_eq G j i
    have e : S i ≃ S j := (Equiv.mulRight g).subtypeEquiv (by
      intro a
      change a • i ∈ F ↔ (a * g) • j ∈ F
      rw [mul_smul, hg])
    exact ⟨j, hj, hne, eq_of_subset_of_ncard_le (fun a => h a)
      (by rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_congr e])⟩
  have eq (i : A) (hi : i ∈ F) (j : A) (hj : j ∈ F) : S i = S j := by
    obtain ⟨k, hk, hik, he⟩ := pair i hi
    obtain ⟨l, hl, hjl, he'⟩ := pair j hj
    by_contra hn
    have hij : i ≠ j := fun h => hn (congrArg S h)
    have hil : i ≠ l := fun h => hn ((congrArg S h).trans he'.symm)
    have hkj : k ≠ j := fun h => hn (he.trans (congrArg S h))
    have hkl : k ≠ l := fun h => hn (he.trans ((congrArg S h).trans he'.symm))
    have hle := ncard_le_ncard (show ({i,k,j,l} : Set A) ⊆ F by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨hi, hk, hj, hl⟩) (ht := finite_of_ncard_pos (by omega))
    simp [ncard_insert_of_notMem, hik, hij, hil, hkj, hkl, hjl, hf] at hle
  rw [isBlock_iff_smul_eq_of_mem]
  intro g a ha hga
  ext x
  rw [mem_smul_set_iff_inv_smul_mem]
  constructor
  · intro hx
    have h : g ∈ S (g⁻¹ • x) := (eq a ha _ hx) ▸ (show g ∈ S a from hga)
    simpa [S] using h
  · intro hx
    have h : g⁻¹ ∈ S (g • a) := by simp [S, ha]
    rw [eq _ hga _ hx] at h
    exact h

private theorem eight_letters {A : Type} [Finite A] (ha : Nat.card A = 8)
    (K : Subgroup (Perm A)) (h7 : ¬ 7 ∣ Nat.card K) : Nat.card K ≤ 1440 := by
  classical
  let _ := Fintype.ofFinite A
  by_contra! hbig
  have trans : ∀ i : A, orbit K i = univ := fun i =>
    by_contra fun hi => hbig.not_ge (proper_orbit_bound ha K h7 i hi)
  have : IsPretransitive K A := ⟨fun i j => mem_orbit_iff.mp (by
    rw [trans]
    exact mem_univ j)⟩
  have h5 : 5 ∣ Nat.card K := by
    by_contra h5
    have hd := K.card_subgroup_dvd_card
    rw [perm_card, ha] at hd
    have hc := Nat.coprime_comm.mp ((show Nat.Prime 7 by decide).coprime_iff_not_dvd.mpr h7)
    have hc' := Nat.coprime_comm.mp ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr h5)
    have hb := Nat.le_of_dvd (by decide : 0 < 1152)
      (hc'.dvd_of_dvd_mul_right (hc.dvd_of_dvd_mul_right hd))
    omega
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' 5 h5
  have ho : orderOf c.val = 5 := (orderOf_injective K.subtype Subtype.val_injective c).trans hc
  have cyc : c.val.IsCycle := Perm.isCycle_of_prime_order (by rw [ho]; decide) (by
    have hl := Finset.card_le_univ c.val.support
    rw [Nat.card_eq_fintype_card] at ha
    omega)
  let F := (c.val.support : Set A)ᶜ
  have hf : F.ncard = 3 := by
    unfold F
    rw [ncard_compl, ha, ncard_coe_finset, ← cyc.orderOf, ho]
  have ht : ∀ x ∉ F, ∀ y ∉ F, ∃ k : K, (∀ z ∈ F, k • z = z) ∧ k • x = y := by
    simp only [F, mem_compl_iff, Finset.mem_coe, Perm.notMem_support]
    intro x hx y hy
    obtain ⟨n, hn⟩ := cyc.exists_pow_eq hx hy
    refine ⟨c ^ n, ?_, ?_⟩
    · intro z hz
      clear hn
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_smul, ih]
        exact hz
    · simpa only [Subgroup.smul_def, Subgroup.coe_pow, Perm.smul_def] using hn
  have hb := three_block (G := K) F hf (missing_partner ha h7 F hf ht)
  have hd := hb.ncard_dvd_card ((ncard_pos (by toFinite_tac)).mp (by omega))
  rw [hf, ha] at hd
  exact (by decide : ¬ 3 ∣ 8) hd

end EightLetters

section BinaryForms

open Equiv Set MulAction
open scoped Pointwise

private abbrev Bit := ZMod 2
private abbrev Oct := Bit × Bit × Bit
private abbrev Phase := Oct × Oct

private theorem bit_cases (a : Bit) : a = 0 ∨ a = 1 := by
  revert a
  decide

private theorem bit_twice (a : Bit) : a + a = 0 := by
  revert a
  decide

private theorem bit_swap (a b : Bit) : a + b = 0 ↔ a = b := by
  revert a b
  decide

private theorem bit_one (a : Bit) : a = 1 ↔ a ≠ 0 := by
  revert a
  decide

private theorem oct_card : Nat.card Oct = 8 := by
  simp [Oct, Bit]

private theorem phase_card : Nat.card Phase = 64 := by
  rw [Nat.card_prod, oct_card]

private theorem oct_twice (a : Oct) : a + a = 0 := by
  ext <;> exact bit_twice _

private theorem phase_twice (x : Phase) : x + x = 0 :=
  Prod.ext (oct_twice _) (oct_twice _)

private theorem ph_cancel (x y : Phase) : (x + y) + y = x := by
  rw [add_assoc, phase_twice, add_zero]

private def dot (a b : Oct) : Bit := a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2

private theorem dot_left (a b c : Oct) : dot (a + b) c = dot a c + dot b c := by
  simp only [dot, Prod.fst_add, Prod.snd_add, add_mul]
  ac_rfl

private theorem dot_right (a b c : Oct) : dot a (b + c) = dot a b + dot a c := by
  simp only [dot, Prod.fst_add, Prod.snd_add, mul_add]
  ac_rfl

private theorem dot_eq (a b : Oct) (h : ∀ c, dot a c = dot b c) : a = b :=
  Prod.ext (by simpa [dot] using h (1,0,0))
    (Prod.ext (by simpa [dot] using h (0,1,0)) (by simpa [dot] using h (0,0,1)))

private theorem dot_symm (a b : Oct) : dot a b = dot b a := by
  unfold dot
  rw [mul_comm a.1, mul_comm a.2.1, mul_comm a.2.2]

private def form (x y : Phase) : Bit := dot x.1 y.2 + dot y.1 x.2

private theorem form_symm (x y : Phase) : form x y = form y x := add_comm _ _

private theorem form_diag (x : Phase) : form x x = 0 := bit_twice _

private theorem form_left (x y z : Phase) : form (x + y) z = form x z + form y z := by
  simp only [form, Prod.fst_add, Prod.snd_add, dot_left, dot_right]
  ac_rfl

private theorem form_right (x y z : Phase) : form x (y + z) = form x y + form x z := by
  rw [form_symm, form_left, form_symm y, form_symm z]

private theorem form_zero (x : Phase) : form 0 x = 0 := by
  simp [form, dot]

private theorem form_ext {x y : Phase} (h : ∀ z, form x z = form y z) : x = y := by
  apply Prod.ext
  · apply dot_eq
    intro c
    simpa [form, dot] using h (0,c)
  · apply dot_eq
    intro c
    rw [dot_symm, dot_symm y.2]
    simpa [form, dot] using h (c,0)

private theorem dot_dual (f : Oct → Bit) (hf : ∀ a b, f (a+b) = f a + f b) :
    ∃ c, ∀ a, f a = dot c a := by
  have fz : f 0 = 0 := by simpa [bit_twice] using hf 0 0
  refine ⟨(f (1,0,0),f (0,1,0),f (0,0,1)), ?_⟩
  rintro ⟨a,b,c⟩
  rw [show ((a,b,c) : Oct) = (a,0,0) + (0,b,0) + (0,0,c) by simp, hf, hf]
  have aux (s : Bit → Oct) (h : s 0 = 0) (t : Bit) : f (s t) = f (s 1) * t := by
    rcases bit_cases t with rfl | rfl <;> simp [h, fz]
  rw [aux (fun t => (t,0,0)) rfl a, aux (fun t => (0,t,0)) rfl b, aux (fun t => (0,0,t)) rfl c]
  simp [dot]

private theorem form_dual (f : Phase → Bit) (hf : ∀ a b, f (a+b) = f a + f b) :
    ∃ c, ∀ a, f a = form c a := by
  obtain ⟨u, hu⟩ := dot_dual (fun t => f (0,t)) (by
    intro a b
    simpa using hf (0,a) (0,b))
  obtain ⟨v, hv⟩ := dot_dual (fun t => f (t,0)) (by
    intro a b
    simpa using hf (a,0) (b,0))
  refine ⟨(u,v), ?_⟩
  rintro ⟨a,b⟩
  have h := hf (0,b) (a,0)
  rw [hu b, hv a, dot_symm v] at h
  simpa [form] using h

private def plusQ (x : Phase) : Bit := dot x.1 x.2

private def minusQ (x : Phase) : Bit := plusQ x + form ((1,0,0),(1,0,0)) x

private def refines (q : Phase → Bit) : Prop :=
  ∀ x y, q (x+y) = q x + q y + form x y

private theorem plus_refines : refines plusQ := by
  intro x y
  simp only [plusQ, form, Prod.fst_add, Prod.snd_add, dot_left, dot_right]
  ac_rfl

private theorem minus_refines : refines minusQ := by
  intro x y
  rw [minusQ, plus_refines x y, form_right]
  unfold minusQ
  ac_rfl

private theorem plus_count : {x | plusQ x = 0}.ncard = 36 := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  decide +kernel

private theorem minus_count : {x | minusQ x = 0}.ncard = 28 := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  decide +kernel

end BinaryForms

section SymplecticAction

open Equiv Set MulAction
open scoped Pointwise

private def symp : Subgroup (Perm Phase) where
  carrier := {g | ∀ x y, form (g x) (g y) = form x y}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro g h hg hh x y
    exact (hg (h x) (h y)).trans (hh x y)
  inv_mem' := by
    intro g hg x y
    simpa using (hg (g.symm x) (g.symm y)).symm

private theorem sp_form (g : symp) (x y : Phase) :
    form (g • x) (g • y) = form x y := g.property x y

private theorem sp_add (g : symp) (x y : Phase) : g • (x+y) = g • x + g • y := by
  apply form_ext
  intro z
  obtain ⟨w, rfl⟩ : ∃ w : Phase, g • w = z := ⟨g⁻¹ • z, smul_inv_smul _ _⟩
  rw [sp_form, form_left, form_left, sp_form, sp_form]

private theorem sp_zero (g : symp) : g • (0 : Phase) = 0 := by
  simpa [phase_twice] using sp_add g 0 0

private theorem sp_ext {g h : symp} (e : ∀ x : Phase, g • x = h • x) : g = h :=
  Subtype.ext (Perm.ext e)

private def shear (u x : Phase) := if form u x = 0 then x else x + u

private theorem shear_inv (u : Phase) : Function.Involutive (shear u) := by
  intro x
  by_cases h : form u x = 0
  · simp [shear, h]
  · simp [shear, form_right, form_diag, h, ph_cancel]

private def transv (u : Phase) : symp :=
  ⟨(shear_inv u).toPerm _, by
    intro x y
    change form (shear u x) (shear u y) = form x y
    have h := form_symm x u
    rcases bit_cases (form u x) with hx | hx <;> rcases bit_cases (form u y) with hy | hy <;>
      simp only [shear, hx, hy, one_ne_zero, ↓reduceIte, form_left, form_right,
        form_diag, h, add_zero]
    rw [add_assoc, bit_twice, add_zero]⟩

private theorem transv_apply (u x : Phase) :
    transv u • x = if form u x = 0 then x else x + u := rfl

private theorem transv_inv (u : Phase) : (transv u)⁻¹ = transv u := rfl

private noncomputable def ortho (q : Phase → Bit) : Subgroup symp :=
  stabilizer symp {x | q x = 0}

private theorem bit_ext {a b : Bit} (h : a = 0 ↔ b = 0) : a = b := by
  rcases bit_cases a with ha | ha <;> rcases bit_cases b with hb | hb <;> simp_all

private theorem ortho_iff (g : symp) (q : Phase → Bit) :
    g ∈ ortho q ↔ ∀ x : Phase, q (g • x) = q x := by
  rw [ortho, mem_stabilizer_set]
  exact ⟨fun h x => bit_ext (h x), fun h x => by simp [h]⟩

private theorem transv_ortho {q : Phase → Bit} (hq : refines q) {u : Phase} (hu : q u = 1) :
    transv u ∈ ortho q := by
  rw [ortho_iff]
  intro x
  rw [transv_apply]
  split
  · rfl
  · rename_i h
    rw [hq, hu, form_symm, (bit_one _).mpr h, add_assoc, bit_twice, add_zero]

private theorem transv_shift {q : Phase → Bit} (hq : refines q)
    {u : Phase} (hu : q u = 0) (x : Phase) : q (transv u • x) = q x + form u x := by
  rw [transv_apply]
  split
  · rename_i h
    rw [h, add_zero]
  · rw [hq, hu, form_symm, add_zero]

private theorem quad_shift {q : Phase → Bit} (hq : refines q)
    (hc : {x | q x = 0}.ncard ≠ 32) (g : symp) :
    ∃ t : Phase, q t = 0 ∧ ∀ x, q (g • x) = q x + form t x := by
  obtain ⟨t, ht⟩ := form_dual (fun x => q (g • x) + q x) (by
    intro x y
    rw [sp_add, hq, hq x y, sp_form, add_add_add_comm, bit_twice, add_zero]
    ac_rfl)
  have he (x : Phase) : q (g • x) = q x + form t x := by
    rw [← ht, add_comm (q (g • x)), ← add_assoc, bit_twice, zero_add]
  refine ⟨t, ?_, he⟩
  by_contra hn
  let S := {x | q x = 0}
  let e : Perm Phase := (Equiv.addRight t).trans g.val
  have hm (x : Phase) : x ∈ Sᶜ ↔ e x ∈ S := by
    change q x ≠ 0 ↔ q (g • (x + t)) = 0
    rw [he, hq, form_right, form_diag, add_zero, form_symm t,
      add_assoc, bit_twice, add_zero, bit_swap, (bit_one _).mpr hn, bit_one]
  have heq := Nat.card_congr (show ↥Sᶜ ≃ S from e.subtypeEquiv hm)
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, ncard_compl, phase_card] at heq
  exact hc (show S.ncard = 32 by omega)

private theorem quad_index {q : Phase → Bit} (hq : refines q)
    (hc : {x | q x = 0}.ncard ≠ 32) :
    (ortho q).index = {x | q x = 0}.ncard := by
  rw [ortho, index_stabilizer]
  symm
  refine ncard_congr (fun t _ => {x | q x + form t x = 0}) ?_ ?_ ?_
  · intro t ht
    use transv t
    ext x
    rw [mem_smul_set_iff_inv_smul_mem, transv_inv]
    simp only [mem_ofPred_eq, transv_shift hq (show q t = 0 from ht)]
  · intro s t _ _ he
    apply form_ext
    intro x
    apply add_left_cancel (a := q x)
    apply bit_ext
    exact Set.ext_iff.mp he x
  · rintro _ ⟨g, rfl⟩
    obtain ⟨t, ht, he⟩ := quad_shift hq hc g⁻¹
    refine ⟨t, ht, ?_⟩
    ext x
    simp only [mem_smul_set_iff_inv_smul_mem, mem_ofPred_eq, he]

private theorem plus_index : (ortho plusQ).index = 36 :=
  (quad_index plus_refines (by rw [plus_count]; decide)).trans plus_count

private theorem minus_index : (ortho minusQ).index = 28 :=
  (quad_index minus_refines (by rw [minus_count]; decide)).trans minus_count

end SymplecticAction

section Edges

open Equiv Set MulAction
open scoped Pointwise

-- The seven nonzero labels form a simplex. Its edge differences
-- give the 28 vectors of value one for the split form.
private def vertex : Fin 8 → Phase :=
  ![((0,0,0),(0,0,0)),
    ((1,0,0),(1,0,0)),
    ((1,1,0),(0,1,0)),
    ((0,1,1),(1,1,0)),
    ((1,1,1),(0,0,1)),
    ((0,0,1),(1,0,1)),
    ((1,0,1),(0,1,1)),
    ((0,1,0),(1,1,1))]

private def edge (i j : Fin 8) : Phase := vertex i + vertex j

private theorem edge_diag (i : Fin 8) : edge i i = 0 := phase_twice _

private theorem edge_comm (i j : Fin 8) : edge i j = edge j i := add_comm _ _

private theorem edge_sum (i j k : Fin 8) : edge i j + edge i k = edge j k := by
  unfold edge
  rw [add_add_add_comm, phase_twice, zero_add]

private theorem edge_q (i j : Fin 8) : plusQ (edge i j) = 1 ↔ i ≠ j := by
  revert i j
  decide +kernel

private theorem edge_ne {i j : Fin 8} (h : i ≠ j) : edge i j ≠ 0 := by
  have h1 := (edge_q i j).mpr h
  intro he
  rw [he] at h1
  exact (by decide : plusQ 0 ≠ 1) h1

private theorem edge_inj (i : Fin 8) : Function.Injective (edge i) := by
  intro j k h
  by_contra hn
  exact edge_ne hn (by rw [← edge_sum i j k, h, phase_twice])

private theorem edge_total (v : Phase) (h : ∀ i, form v (edge 0 i) = 0) : v = 0 := by
  revert v
  decide +kernel

private theorem edge_det {g h : symp} (he : ∀ i j, g • edge i j = h • edge i j) : g = h := by
  apply sp_ext
  intro x
  have hz : g⁻¹ • (h • x) + x = 0 := by
    apply edge_total
    intro i
    rw [form_left, ← sp_form g (g⁻¹ • (h • x)), smul_inv_smul, he, sp_form, bit_twice]
  have heq : g⁻¹ • (h • x) = x :=
    add_right_cancel (hz.trans (phase_twice x).symm)
  rw [← heq, smul_inv_smul, heq]

private theorem transv_star {i j : Fin 8} (hij : i ≠ j) (k : Fin 8) :
    transv (edge i j) • edge i k = edge j (swap i j k) := by
  by_cases hki : k = i
  · subst k
    rw [swap_apply_left, edge_diag, edge_diag, sp_zero]
  by_cases hkj : k = j
  · subst k
    rw [transv_apply, form_diag, if_pos rfl, swap_apply_right, edge_comm j]
  have hb : form (edge i j) (edge i k) = 1 := by
    have hq := plus_refines (edge i j) (edge i k)
    rw [edge_sum, (edge_q _ _).mpr (Ne.symm hkj), (edge_q _ _).mpr hij,
      (edge_q _ _).mpr (Ne.symm hki), bit_twice, zero_add] at hq
    exact hq.symm
  rw [transv_apply, hb, if_neg one_ne_zero, swap_apply_of_ne_of_ne hki hkj, edge_sum,
    edge_comm k]

private theorem transv_edge {i j : Fin 8} (h : i ≠ j) (k l : Fin 8) :
    transv (edge i j) • edge k l = edge (swap i j k) (swap i j l) := by
  rw [← edge_sum i k l, sp_add, transv_star h, transv_star h, edge_sum]

private theorem edge_meet {i j k l : Fin 8} (hij : i ≠ j) (hkl : k ≠ l)
    (h : plusQ (edge i j + edge k l) = 1) : i = k ∨ i = l ∨ j = k ∨ j = l := by
  by_contra! hne
  obtain ⟨hik, hil, hjk, hjl⟩ := hne
  have ht := transv_edge hij k l
  rw [swap_apply_of_ne_of_ne hik.symm hjk.symm, swap_apply_of_ne_of_ne hil.symm hjl.symm,
    transv_apply] at ht
  rw [plus_refines, (edge_q _ _).mpr hij, (edge_q _ _).mpr hkl, bit_twice, zero_add] at h
  rw [h, if_neg one_ne_zero] at ht
  exact edge_ne hij (add_left_cancel (ht.trans (add_zero _).symm))

private theorem fresh_four (i j k l : Fin 8) :
    ∃ m : Fin 8, m ≠ i ∧ m ≠ j ∧ m ≠ k ∧ m ≠ l := by
  let S : Set (Fin 8) := {i,j,k,l}
  have h : S.ncard ≤ 4 := by
    have hi := ncard_insert_le i ({j,k,l} : Set (Fin 8))
    have hj := ncard_insert_le j ({k,l} : Set (Fin 8))
    have hk := ncard_insert_le k ({l} : Set (Fin 8))
    rw [ncard_singleton] at hk
    unfold S
    omega
  obtain ⟨m, hm⟩ := (ncard_pos (by toFinite_tac)).mp (show 0 < Sᶜ.ncard by
    rw [ncard_compl, Nat.card_fin]; omega)
  exact ⟨m, by simpa [S] using hm⟩

private theorem edge_label {i j k l : Fin 8} (hne : i ≠ j)
    (he : edge i j = edge k l) : i = k ∨ i = l := by
  by_contra! hn
  obtain ⟨m, hmi, hmj, hmk, hml⟩ := fresh_four i j k l
  have ht := transv_edge hmi.symm k l
  rw [swap_apply_of_ne_of_ne hn.1.symm hmk.symm, swap_apply_of_ne_of_ne hn.2.symm hml.symm,
    ← he, transv_edge hmi.symm, swap_apply_left, swap_apply_of_ne_of_ne hne.symm hmj.symm,
    edge_comm m, edge_comm i] at ht
  exact hmi (edge_inj j ht)

private theorem edge_exhaust {v : Phase} (hv : plusQ v = 1) :
    ∃ i j, i ≠ j ∧ v = edge i j := by
  let A := {p : Fin 8 × Fin 8 | p.1 < p.2}
  let f := fun p : Fin 8 × Fin 8 => edge p.1 p.2
  have hinj : InjOn f A := by
    rintro ⟨i,j⟩ (hij : i < j) ⟨k,l⟩ (hkl : k < l) (he : edge i j = edge k l)
    rcases edge_label hij.ne he with h | h
    · subst k
      rw [edge_inj i he]
    · have hk := edge_label hkl.ne he.symm
      omega
  have ha : A.ncard = 28 := by
    unfold A
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    decide +kernel
  have hsub : f '' A ⊆ {x | plusQ x = 0}ᶜ := by
    rintro _ ⟨⟨i,j⟩, (hij : i < j), rfl⟩
    exact (bit_one _).mp ((edge_q i j).mpr hij.ne)
  have heq := eq_of_subset_of_ncard_le hsub (by
    rw [ncard_compl, phase_card, plus_count, hinj.ncard_image, ha])
  have hm : v ∈ f '' A := heq.symm ▸ (show v ∈ {x | plusQ x = 0}ᶜ from (bit_one _).mp hv)
  obtain ⟨⟨i,j⟩, (hij : i < j), rfl⟩ := hm
  exact ⟨i, j, hij.ne, rfl⟩

end Edges

section Stars

open Equiv Set MulAction
open scoped Pointwise

private def carries (g : symp) (p : Perm (Fin 8)) : Prop :=
  ∀ i j, g • edge i j = edge (p i) (p j)

private theorem carries_unique {g h : symp} {p : Perm (Fin 8)}
    (hg : carries g p) (hh : carries h p) : g = h :=
  edge_det fun i j => (hg i j).trans (hh i j).symm

private theorem labels_unique {g : symp} {p r : Perm (Fin 8)}
    (hp : carries g p) (hr : carries g r) : p = r := by
  apply Perm.ext
  intro i
  by_contra hi
  obtain ⟨j, hj, _, _, _⟩ := fresh_four i i i i
  obtain ⟨k, hki, hkj, _, _⟩ := fresh_four i j i j
  have aux (t : Fin 8) (h : t ≠ i) : p i = r t :=
    (edge_label (p.injective.ne h.symm) ((hp i t).symm.trans (hr i t))).resolve_left hi
  exact hkj (r.injective ((aux k hki).symm.trans (aux j hj)))

private theorem realize_perm (Y : Subgroup symp) (hy : ∀ t, transv t ∈ Y) (p : Perm (Fin 8)) :
    ∃ g : symp, g ∈ Y ∧ g ∈ ortho plusQ ∧ carries g p := by
  induction p using Perm.swap_induction_on with
  | one => exact ⟨1, Y.one_mem, (ortho plusQ).one_mem, fun _ _ => rfl⟩
  | swap_mul p i j hij ih =>
    obtain ⟨g, hg, hq, he⟩ := ih
    refine ⟨transv (edge i j) * g, Y.mul_mem (hy _) hg, (ortho plusQ).mul_mem
      (transv_ortho plus_refines ((edge_q i j).mpr hij)) hq, ?_⟩
    intro k l
    rw [mul_smul, he k l, transv_edge hij]
    rfl

private theorem meet_two {x y : Phase} (hx : plusQ x = 1) (hy : plusQ y = 1)
    (hs : plusQ (x+y) = 1) :
    ∃ a b c, x = edge a b ∧ y = edge a c := by
  obtain ⟨i,j,hij,rfl⟩ := edge_exhaust hx
  obtain ⟨k,l,hkl,rfl⟩ := edge_exhaust hy
  rcases edge_meet hij hkl hs with rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, rfl, rfl⟩
  · exact ⟨_, _, _, rfl, edge_comm _ _⟩
  · exact ⟨_, _, _, edge_comm _ _, rfl⟩
  · exact ⟨_, _, _, edge_comm _ _, edge_comm _ _⟩

-- The only edge meeting two sides of a star away from the
-- common vertex is their sum. It cannot be a third side.
private theorem meet_three {a b c : Fin 8} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {v : Phase} (hv : plusQ v = 1)
    (hb : plusQ (edge a b + v) = 1) (hc : plusQ (edge a c + v) = 1)
    (hne : v ≠ edge b c) : ∃ j, v = edge a j := by
  obtain ⟨i,j,hij,rfl⟩ := edge_exhaust hv
  rcases edge_meet hab hij hb with h | h | h | h
  · exact ⟨j, by rw [h]⟩
  · exact ⟨i, by rw [h, edge_comm]⟩
  · subst i
    rcases edge_meet hac hij hc with h | h | h | h
    · contradiction
    · exact ⟨b, by rw [h, edge_comm]⟩
    · exact (hbc h.symm).elim
    · exact (hne (by rw [h])).elim
  · subst j
    rcases edge_meet hac hij hc with h | h | h | h
    · exact ⟨b, by rw [h]⟩
    · contradiction
    · exact (hne (by rw [h, edge_comm])).elim
    · exact (hbc h.symm).elim

private theorem split_perm (g : symp) (hg : g ∈ ortho plusQ) :
    ∃ p, carries g p := by
  have hq (i j : Fin 8) (h : i ≠ j) : plusQ (g • edge i j) = 1 :=
    ((ortho_iff g plusQ).mp hg _).trans ((edge_q _ _).mpr h)
  have hs (i j : Fin 8) (h : i ≠ j) : plusQ (g • edge 0 i + g • edge 0 j) = 1 := by
    rw [← sp_add, edge_sum]
    exact hq _ _ h
  obtain ⟨a,b,c,hb,hc⟩ := meet_two (hq 0 1 (by decide)) (hq 0 2 (by decide))
    (hs 1 2 (by decide))
  have hab := (edge_q a b).mp (hb ▸ hq 0 1 (by decide))
  have hac := (edge_q a c).mp (hc ▸ hq 0 2 (by decide))
  have he : g • edge 1 2 = edge b c := by
    rw [← edge_sum 0 1 2, sp_add, hb, hc, edge_sum]
  have hbc := (edge_q b c).mp (he ▸ hq 1 2 (by decide))
  have hp : ∀ i, ∃ j, g • edge 0 i = edge a j := by
    intro i
    by_cases hi : i = 0
    · exact ⟨a, by rw [hi, edge_diag, sp_zero, edge_diag]⟩
    by_cases hi1 : i = 1
    · exact ⟨b, hi1.symm ▸ hb⟩
    by_cases hi2 : i = 2
    · exact ⟨c, hi2.symm ▸ hc⟩
    apply meet_three hab hac hbc (hq _ _ (Ne.symm hi))
    · rw [← hb]; exact hs _ _ (Ne.symm hi1)
    · rw [← hc]; exact hs _ _ (Ne.symm hi2)
    · rw [← he]
      intro h
      have hu := edge_label (Ne.symm hi) (MulAction.injective g h)
      omega
  choose p hp using hp
  have hi : Function.Injective p := by
    intro i j h
    apply edge_inj 0
    apply MulAction.injective g
    exact (hp i).trans ((congrArg (edge a) h).trans (hp j).symm)
  refine ⟨Equiv.ofBijective p ⟨hi, Finite.surjective_of_injective hi⟩, ?_⟩
  intro i j
  rw [← edge_sum 0 i j, sp_add, hp, hp, edge_sum]
  rfl

private theorem plus_equiv :
    ∃ f : Perm (Fin 8) →* symp, Function.Injective f ∧ f.range = ortho plusQ := by
  choose F _ht hq he using realize_perm ⊤ (fun _ => Subgroup.mem_top _)
  let f : Perm (Fin 8) →* symp := {
    toFun := F
    map_one' := carries_unique (he 1) (fun _ _ => rfl)
    map_mul' := by
      intro p r
      apply carries_unique (he (p*r))
      intro i j
      rw [mul_smul, he r i j, he p]
      rfl }
  refine ⟨f, ?_, ?_⟩
  · intro p r h
    apply labels_unique (he p)
    change F p = F r at h
    rw [h]
    exact he r
  · ext g
    constructor
    · rintro ⟨p, rfl⟩
      exact hq p
    · intro hg
      obtain ⟨p,hp⟩ := split_perm g hg
      exact ⟨p, carries_unique (he p) hp⟩

private theorem transv_all (Y : Subgroup symp) (hy : ∀ t, transv t ∈ Y) (g : symp) : g ∈ Y := by
  obtain ⟨t, ht, he⟩ := quad_shift plus_refines (by rw [plus_count]; decide) g
  have h : g * transv t ∈ ortho plusQ := by
    rw [ortho_iff]
    intro x
    rw [mul_smul, he, ← transv_shift plus_refines ht (transv t • x)]
    nth_rw 1 [← transv_inv t]
    rw [inv_smul_smul]
  obtain ⟨p,hp⟩ := split_perm _ h
  obtain ⟨v,hv,_,hv'⟩ := realize_perm Y hy p
  rw [carries_unique hv' hp] at hv
  exact (Y.mul_mem_cancel_right (hy t)).mp hv

private theorem symp_card : Nat.card symp = 1451520 := by
  obtain ⟨f, hf, he⟩ := plus_equiv
  have hl : Nat.card (ortho plusQ) = 40320 := by
    rw [← he, ← Subgroup.index_ker f, f.ker_eq_bot hf,
      Subgroup.index_bot, perm_card, Nat.card_fin]
    decide
  rw [← (ortho plusQ).index_mul_card, plus_index, hl]

private theorem ortho_card : Nat.card (ortho minusQ) = 51840 := by
  have h := (ortho minusQ).index_mul_card
  rw [symp_card, minus_index] at h
  omega

private theorem symp_bound (H : Subgroup symp) (h7 : ¬ 7 ∣ Nat.card H) :
    Nat.card H ≤ 51840 := by
  obtain ⟨f,hf,_⟩ := plus_equiv
  let K := H.comap f
  have hkd : Nat.card K ∣ Nat.card H := by
    rw [← Subgroup.card_map_of_injective hf]
    exact Subgroup.card_dvd_of_le (Subgroup.map_comap_le _ _)
  have hk := eight_letters (Nat.card_fin 8) K (fun h => h7 (h.trans hkd))
  have hix : K.index ≤ H.index := by
    rw [show K = H.comap f from rfl, Subgroup.index_comap, ← H.relIndex_top_right]
    apply Subgroup.relIndex_le_of_le_right le_top
    rw [H.relIndex_top_right]
    exact Subgroup.index_ne_zero_of_finite
  have hc := K.index_mul_card
  rw [perm_card, Nat.card_fin, show Nat.factorial 8 = 40320 by decide] at hc
  have hbig : 28 ≤ H.index := by
    have := Nat.mul_le_mul hix hk
    omega
  have hd := H.index_mul_card
  rw [symp_card] at hd
  have := Nat.mul_le_mul_right (Nat.card H) hbig
  omega

end Stars

section OrthogonalIrreducibility

open Equiv Set MulAction
open scoped Pointwise

private def perp0 (x : Phase) := {u : Phase | form u x = 0}

private theorem perp_le {x : Phase} (hx : x ≠ 0) : (perp0 x).ncard ≤ 32 := by
  have : ∃ w, form w x ≠ 0 := by
    by_contra! hn
    exact hx (form_ext fun z => by rw [form_symm x, hn, form_zero])
  obtain ⟨w, hw⟩ := this
  have h : (perp0 x).ncard ≤ (perp0 x)ᶜ.ncard := by
    apply ncard_le_ncard_of_injOn (· + w) _ (Equiv.addRight w).injective.injOn
    intro u hu
    change form (u+w) x ≠ 0
    rw [form_left, show form u x = 0 from hu, zero_add]
    exact hw
  have hsum := ncard_add_ncard_compl (perp0 x)
  rw [phase_card] at hsum
  omega

private def nonsing := {u | minusQ u = 1}

private theorem nonzero_ns {x : Phase} (hx : x ∈ nonsing) : x ≠ 0 := by
  intro he
  subst x
  exact (by decide : minusQ 0 ≠ 1) hx

private theorem ns_count : nonsing.ncard = 36 := by
  have he : nonsing = {x | minusQ x = 0}ᶜ := Set.ext fun x => bit_one _
  rw [he, ncard_compl, phase_card, minus_count]

-- Among nonsingular vectors at most 16 are perpendicular to a given
-- nonsingular x, since adding x takes those vectors to singular ones.
private theorem many_neighbors {x : Phase} (hx : x ∈ nonsing) :
    20 ≤ (nonsing \ perp0 x).ncard := by
  let P := perp0 x
  let T := nonsing ∩ P
  have hm : T.ncard ≤ (P \ T).ncard := by
    apply ncard_le_ncard_of_injOn (· + x) _ (Equiv.addRight x).injective.injOn
    rintro u ⟨hu, hp⟩
    change form u x = 0 at hp
    refine ⟨show form (u+x) x = 0 by rw [form_left, hp, form_diag, zero_add], ?_⟩
    intro h
    have hv : minusQ (u+x) = 1 := h.1
    rw [minus_refines, show minusQ u = 1 from hu, show minusQ x = 1 from hx,
      bit_twice, hp, zero_add] at hv
    exact zero_ne_one hv
  rw [ncard_sdiff (show T ⊆ P from inter_subset_right)] at hm
  have hp : P.ncard ≤ 32 := perp_le (nonzero_ns hx)
  have ht : T.ncard + (nonsing \ P).ncard = 36 :=
    (ncard_inter_add_ncard_sdiff_eq_ncard _ _).trans ns_count
  change 20 ≤ (nonsing \ P).ncard
  omega

private theorem common_neighbor {x y : Phase} (hx : x ∈ nonsing) (hy : y ∈ nonsing) :
    ∃ z ∈ nonsing, form z x ≠ 0 ∧ form z y ≠ 0 := by
  let S := nonsing \ perp0 x
  let T := nonsing \ perp0 y
  have h := ncard_union_add_ncard_inter S T
  have hu : (S ∪ T).ncard ≤ 36 :=
    (ncard_le_ncard (union_subset sdiff_subset sdiff_subset)).trans ns_count.le
  have h1 : 20 ≤ S.ncard := many_neighbors hx
  have h2 : 20 ≤ T.ncard := many_neighbors hy
  obtain ⟨z, hz, hz'⟩ := (ncard_pos (by toFinite_tac)).mp (show 0 < (S ∩ T).ncard by omega)
  exact ⟨z, hz.1, hz.2, hz'.2⟩

private theorem minus_irred (K : Set Phase) (ha : ∀ u ∈ K, ∀ v ∈ K, u + v ∈ K)
    (hi : ∀ g ∈ ortho minusQ, ∀ u ∈ K, g • u ∈ K) :
    (∀ u ∈ K, u = 0) ∨ ∀ u, u ∈ K := by
  by_cases h : ∀ u ∈ K, u = 0
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨x,hx,hne⟩ := h
  have step (u v : Phase) (hu : u ∈ K) (hv : v ∈ nonsing) (hb : form v u ≠ 0) : v ∈ K := by
    have hy := hi (transv v) (transv_ortho minus_refines hv) u hu
    rw [transv_apply, if_neg hb] at hy
    have hz := ha _ hy u hu
    rwa [add_comm u v, ph_cancel] at hz
  obtain ⟨y,hy,hy'⟩ := sdiff_nonempty_of_ncard_lt_ncard
    ((perp_le hne).trans_lt (show 32 < nonsing.ncard by rw [ns_count]; decide))
  have hyk := step x y hx hy hy'
  have sub : nonsing ⊆ K := by
    intro v hv
    obtain ⟨z,hz,hzy,hzv⟩ := common_neighbor hy hv
    exact step z v (step y z hyk hz hzy) hv (by rw [form_symm]; exact hzv)
  intro u
  have hcard : ((· + u) '' nonsing).ncard = 36 :=
    (ncard_image_of_injective _ (Equiv.addRight u).injective).trans ns_count
  obtain ⟨_,hv,w,hw,rfl⟩ := nonempty_inter_of_lt_ncard_add_ncard
    (show Nat.card Phase < nonsing.ncard + ((· + u) '' nonsing).ncard by
      rw [phase_card, ns_count, hcard]; decide)
  have hz := ha _ (sub hv) _ (sub hw)
  change (w + u) + w ∈ K at hz
  rwa [add_comm w u, ph_cancel] at hz

end OrthogonalIrreducibility

-- Simultaneous eigenlines for conjugation and the explicit Pauli witness.

section MatrixBasis

variable {dim : ℕ}

open OMA.S_mo_469940
open Submodule Module

private abbrev VecD (n : ℕ) := Fin n → ℂ
private abbrev LinD (n : ℕ) := VecD n ≃ₗ[ℂ] VecD n
private abbrev MatD (n : ℕ) := VecD n →ₗ[ℂ] VecD n
private abbrev SpaceD (n : ℕ) := Submodule ℂ (VecD n)
private abbrev Lin8 := LinD 8
private abbrev Mat8 := MatD 8

private theorem vec_dim (n : ℕ) : finrank ℂ (VecD n) = n := by
  rw [finrank_fintype_fun_eq_card, Fintype.card_fin]

private noncomputable def sign2 (t : Bit) : ℂ := if t = 0 then 1 else -1

private theorem sign_zero : sign2 0 = 1 := by simp [sign2]

private theorem sign_one : sign2 1 = -1 := by simp [sign2]

private theorem sign_mul (a b : Bit) : sign2 (a+b) = sign2 a * sign2 b := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    simp [bit_twice, sign_zero, sign_one]

private theorem sign_sq (a : Bit) : sign2 a * sign2 a = 1 := by
  rw [← sign_mul, bit_twice, sign_zero]

private theorem sign_inj : Function.Injective sign2 := by
  intro a b
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    norm_num [sign_zero, sign_one]

private theorem v_dim : finrank ℂ V = 8 := by
  rw [finrank_fintype_fun_eq_card, Fintype.card_fin]

private theorem m_dim : finrank ℂ Mat8 = 64 := by
  rw [finrank_linearMap, v_dim]

private theorem lin_nonzero [NeZero dim] (g : (LinD dim)) : g.toLinearMap ≠ (0 : (MatD dim)) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : (VecD dim))
  intro h
  exact hv (g.injective (by rw [map_zero]; exact DFunLike.congr_fun h v))

-- A nonzero simultaneous eigenvector lying in the span of a finite
-- family of eigenvectors shares all eigenvalues with some member.
private theorem same_weight {M I J : Type} [AddCommGroup M] [Module ℂ M] [Finite I]
    (A : J → M →ₗ[ℂ] M) (v : I → M) (w : I → J → ℂ)
    (e : ∀ i j, A j (v i) = w i j • v i)
    (u : M) (hu : u ≠ 0) (a : J → ℂ) (he : ∀ j, A j u = a j • u)
    (S : Set I) (hs : u ∈ span ℂ (v '' S)) : ∃ i ∈ S, ∀ j, a j = w i j := by
  classical
  by_contra! h
  have sep (s : Finset I) (hsub : (s : Set I) ⊆ S) :
      ∃ T : M →ₗ[ℂ] M, T u ≠ 0 ∧ ∀ i ∈ s, T (v i) = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨LinearMap.id, hu, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨T, hT, hv⟩ := ih (fun k hk => hsub (Finset.mem_insert_of_mem hk))
      obtain ⟨j, hj⟩ := h i (hsub (Finset.mem_insert_self _ _))
      let B := A j - w i j • LinearMap.id
      refine ⟨T.comp B, ?_, ?_⟩
      · have hb : B u = (a j - w i j) • u := by
          simp [B, he, sub_smul]
        rw [LinearMap.comp_apply, hb, map_smul]
        exact smul_ne_zero (sub_ne_zero.mpr hj) hT
      · intro k hk
        rw [LinearMap.comp_apply]
        have hb : B (v k) = (w k j - w i j) • v k := by
          simp [B, e, sub_smul]
        rw [hb, map_smul]
        rcases Finset.mem_insert.mp hk with rfl | hk
        · simp
        · rw [hv k hk, smul_zero]
  let _ := Fintype.ofFinite I
  obtain ⟨T, hT, ht⟩ := sep S.toFinset (by simp)
  have hl : span ℂ (v '' S) ≤ LinearMap.ker T := by
    rw [span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact LinearMap.mem_ker.mpr (ht i (by simpa))
  exact hT (LinearMap.mem_ker.mp (hl hs))

private theorem weights_li {M I J : Type} [AddCommGroup M] [Module ℂ M] [Finite I]
    (A : J → M →ₗ[ℂ] M) (v : I → M) (w : I → J → ℂ)
    (e : ∀ i j, A j (v i) = w i j • v i) (nz : ∀ i, v i ≠ 0)
    (inj : Function.Injective w) : LinearIndependent ℂ v := by
  rw [linearIndependent_iff_notMem_span]
  intro i hi
  obtain ⟨k, hk, he⟩ := same_weight A v w e (v i) (nz i) (w i) (e i) _ hi
  exact hk.2 (inj (funext he)).symm

private def commRules (P : Phase → Lin8) : Prop :=
  ∀ x y v, P x (P y v) = sign2 (form x y) • P y (P x v)

private theorem conj_weight (g h : (LinD dim)) (c : ℂ) (hc : ∀ v, g (h v) = c • h (g v)) :
    g.conj.toLinearMap h.toLinearMap = c • h.toLinearMap := by
  apply LinearMap.ext
  intro v
  change g (h (g.symm v)) = c • h v
  rw [hc, g.apply_symm_apply]

private theorem weight_inj : Function.Injective (fun x y => sign2 (form y x)) := by
  intro x y h
  apply form_ext
  intro z
  rw [form_symm x, form_symm y]
  exact sign_inj (congrFun h z)

private theorem matrix_indep {P : Phase → Lin8} (hp : commRules P) :
    LinearIndependent ℂ (fun i => (P i).toLinearMap) :=
  weights_li (fun j => (P j).conj.toLinearMap) _ _
    (fun i j => conj_weight _ _ _ (hp j i)) (fun _ => lin_nonzero _) weight_inj

private theorem matrix_span {P : Phase → Lin8} (hp : commRules P) :
    span ℂ (Set.range fun i => (P i).toLinearMap) = ⊤ :=
  (matrix_indep hp).span_eq_top_of_card_eq_finrank (by
    rw [← Nat.card_eq_fintype_card, phase_card, m_dim])

private theorem comm_scalar {P : Phase → Lin8} (hp : commRules P) (g : Lin8)
    (hg : ∀ i v, P i (g v) = g (P i v)) : ∃ c : ℂ, ∀ v, g v = c • v := by
  have h : g.toLinearMap ∈ Set.center (Module.End ℂ V) := by
    rw [Semigroup.mem_center_iff]
    intro A
    have hm : A ∈ span ℂ (Set.range fun i => (P i).toLinearMap) := by
      rw [matrix_span hp]
      exact Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem B hb =>
      obtain ⟨i,rfl⟩ := hb
      exact LinearMap.ext (hg i)
    | zero => rw [zero_mul, mul_zero]
    | add B C _ _ hB hC => rw [add_mul, mul_add, hB, hC]
    | smul c B _ hB => rw [smul_mul_assoc, mul_smul_comm, hB]
  obtain ⟨c,hc,he⟩ := Module.End.mem_center_iff.mp h
  exact ⟨c, fun v => DFunLike.congr_fun he v⟩

private theorem full_irred {P : Phase → Lin8} (hp : commRules P) (W : Submodule ℂ V)
    (hw : ∀ i, W.map (P i).toLinearMap ≤ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases h : W = ⊥
  · exact Or.inl h
  right
  obtain ⟨v, hv, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hA (A : Mat8) : A v ∈ W := by
    have hm : A ∈ span ℂ (Set.range fun i => (P i).toLinearMap) := by
      rw [matrix_span hp]
      exact Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem B hb =>
      obtain ⟨i,rfl⟩ := hb
      exact hw i ⟨v,hv,rfl⟩
    | zero => exact W.zero_mem
    | add B C _ _ hB hC => exact W.add_mem hB hC
    | smul c B _ hB => exact W.smul_mem c hB
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hh
    exact hn (funext hh)
  apply top_unique
  intro w _
  have h' := hA ((LinearMap.proj i : V →ₗ[ℂ] ℂ).smulRight ((v i)⁻¹ • w))
  change v i • (v i)⁻¹ • w ∈ W at h'
  rwa [smul_inv_smul₀ hi] at h'

end MatrixBasis

section ProjectiveKernel

variable {dim : ℕ}

open OMA.S_mo_469940
open Submodule Module

private def proportional (g h : (LinD dim)) : Prop := ∃ c : ℂ, ∀ v, g v = c • h v

private theorem prop_self (g : (LinD dim)) : proportional g g := ⟨1, by simp⟩

private theorem prop_scalar_ne [NeZero dim] {g h : (LinD dim)} {c : ℂ} (he : ∀ v, g v = c • h v) : c ≠ 0 := by
  intro hc
  apply lin_nonzero g
  apply LinearMap.ext
  intro v
  change g v = 0
  rw [he, hc, zero_smul]

private theorem prop_symm [NeZero dim] {g h : (LinD dim)} (e : proportional g h) : proportional h g := by
  obtain ⟨c,hc⟩ := e
  exact ⟨c⁻¹, fun v => by rw [hc, inv_smul_smul₀ (prop_scalar_ne hc)]⟩

private theorem prop_trans {g h k : (LinD dim)} (e : proportional g h) (f : proportional h k) :
    proportional g k := by
  obtain ⟨a,ha⟩ := e
  obtain ⟨b,hb⟩ := f
  exact ⟨a*b, fun v => by rw [ha, hb, mul_smul]⟩

private theorem prop_mul {g h k l : (LinD dim)} (e : proportional g h) (f : proportional k l) :
    proportional (g*k) (h*l) := by
  obtain ⟨a,ha⟩ := e
  obtain ⟨b,hb⟩ := f
  exact ⟨a*b, fun v => by rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, ha,
    hb, map_smul, mul_smul]⟩

private theorem prop_cancel {g h k : (LinD dim)} (e : proportional (g*k) (h*k)) : proportional g h := by
  simpa using prop_mul e (prop_self k⁻¹)

private theorem prop_commutes {g : (LinD dim)} (e : proportional g 1) (h : (LinD dim)) : h*g = g*h := by
  obtain ⟨c,hc⟩ := e
  ext v : 1
  change h (g v) = g (h v)
  simp [hc]

private theorem proj_distinct {P : Phase → Lin8} (hp : commRules P) {x y : Phase}
    (h : proportional (P x) (P y)) : x = y := by
  by_contra hn
  obtain ⟨c,he⟩ := h
  apply linearIndependent_iff_notMem_span.mp (matrix_indep hp) x
  have hmem : (P y).toLinearMap ∈ span ℂ
      ((fun i => (P i).toLinearMap) '' (Set.univ \ {x})) :=
    subset_span ⟨y,⟨Set.mem_univ _, Ne.symm hn⟩,rfl⟩
  rw [show (P x).toLinearMap = c • (P y).toLinearMap from LinearMap.ext he]
  exact Submodule.smul_mem _ c hmem

-- All simultaneous eigenlines in the endomorphism algebra have
-- already been accounted for by the 64 independent operators.
private theorem proj_cent {P : Phase → Lin8} (hp : commRules P) (g : Lin8)
    (hg : ∀ i, proportional (P i * g) (g * P i)) :
    ∃ t, proportional g (P t) := by
  choose a ha using hg
  have hs : g.toLinearMap ∈ span ℂ ((fun i => (P i).toLinearMap) '' Set.univ) := by
    rw [Set.image_univ, matrix_span hp]
    exact Submodule.mem_top
  obtain ⟨t,_,ht⟩ := same_weight (fun j => (P j).conj.toLinearMap)
    (fun i => (P i).toLinearMap) (fun i j => sign2 (form j i))
    (fun i j => conj_weight _ _ _ (hp j i)) g.toLinearMap (lin_nonzero g) a
    (fun i => conj_weight (P i) g _ (ha i)) _ hs
  have he (i : Phase) (v : V) : P i (g v) = sign2 (form i t) • g (P i v) := by
    rw [← ht i]
    exact ha i v
  have invP (v : V) : (P t)⁻¹ (P t v) = v := (P t).symm_apply_apply v
  have hc (i : Phase) (v : V) : P i ((g * (P t)⁻¹) v) = (g * (P t)⁻¹) (P i v) := by
    obtain ⟨w,rfl⟩ := (P t).surjective v
    rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, invP, he,
      hp i t, map_smul, map_smul, invP]
  obtain ⟨c,hc⟩ := comm_scalar hp _ hc
  exact ⟨t,c, fun v => by simpa only [LinearEquiv.mul_apply, invP] using hc (P t v)⟩

private def implements (P : Phase → Lin8) (g : Lin8) (s : symp) : Prop :=
  ∀ x, proportional (P (s • x) * g) (g * P x)

private theorem imp_mul {P : Phase → Lin8} {g h : Lin8} {s t : symp}
    (a : implements P g s) (b : implements P h t) : implements P (g*h) (s*t) := by
  intro x
  rw [mul_smul, ← mul_assoc, mul_assoc g h]
  apply prop_trans (prop_mul (a (t • x)) (prop_self h))
  rw [mul_assoc]
  exact prop_mul (prop_self _) (b x)

private theorem imp_inv {P : Phase → Lin8} {g : Lin8} {s : symp} (a : implements P g s) :
    implements P g⁻¹ s⁻¹ := by
  intro x
  have h := prop_mul (prop_self g⁻¹) (prop_mul (prop_symm (a (s⁻¹ • x))) (prop_self g⁻¹))
  simpa [mul_assoc] using h

private theorem imp_unique {P : Phase → Lin8} (hp : commRules P) {g : Lin8} {s t : symp}
    (a : implements P g s) (b : implements P g t) : s = t :=
  sp_ext fun x => proj_distinct hp (prop_cancel (prop_trans (a x) (prop_symm (b x))))

end ProjectiveKernel

section PauliOperators

open OMA.S_mo_469940

private noncomputable def coord : Oct ≃ Fin 8 :=
  Fintype.equivOfCardEq (by rw [← Nat.card_eq_fintype_card, oct_card, Fintype.card_fin])

-- Translation by a and modulation by b on functions of three bits.
private noncomputable def pauli (x : Phase) : Lin8 where
  toFun v i := sign2 (dot (coord.symm i) x.2) * v (coord (coord.symm i + x.1))
  invFun v i := sign2 (dot (coord.symm i + x.1) x.2) * v (coord (coord.symm i + x.1))
  left_inv v := by
    funext i
    simp only [Equiv.symm_apply_apply, add_assoc, oct_twice, add_zero,
      ← mul_assoc, sign_sq, one_mul, Equiv.apply_symm_apply]
  right_inv v := by
    funext i
    simp only [Equiv.symm_apply_apply, add_assoc, oct_twice, add_zero,
      ← mul_assoc, sign_sq, one_mul, Equiv.apply_symm_apply]
  map_add' v w := by
    funext i
    simp only [Pi.add_apply, mul_add]
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

private theorem pauli_apply (x : Phase) (v : V) (i : Oct) :
    pauli x v (coord i) = sign2 (dot i x.2) * v (coord (i + x.1)) := by
  change sign2 (dot (coord.symm (coord i)) x.2) * v (coord (coord.symm (coord i) + x.1)) = _
  rw [Equiv.symm_apply_apply]

private theorem pauli_one : pauli 0 = 1 := by
  apply LinearEquiv.ext
  intro v
  funext i
  obtain ⟨i,rfl⟩ := coord.surjective i
  rw [pauli_apply]
  simp [dot, sign_zero]

private theorem pauli_mul (x y : Phase) (v : V) :
    pauli x (pauli y v) = sign2 (dot x.1 y.2) • pauli (x+y) v := by
  funext i
  obtain ⟨i,rfl⟩ := coord.surjective i
  rw [pauli_apply, pauli_apply, Pi.smul_apply, pauli_apply, smul_eq_mul, Prod.fst_add,
    Prod.snd_add, dot_left, dot_right, sign_mul, sign_mul, add_assoc]
  ring

private theorem pauli_prop (x y : Phase) :
    proportional (pauli x * pauli y) (pauli (x+y)) :=
  ⟨_, fun v => pauli_mul x y v⟩

private theorem pauli_rules : commRules pauli := by
  intro x y v
  rw [pauli_mul, pauli_mul, add_comm y x, smul_smul, form, sign_mul, mul_assoc, sign_sq, mul_one]

private theorem pauli_sq (x : Phase) (v : V) :
    pauli x (pauli x v) = sign2 (plusQ x) • v := by
  rw [pauli_mul, phase_twice, pauli_one]
  rfl

private theorem pauli_pow (x : Phase) : pauli x ^ 8 = 1 := by
  have h : pauli x ^ 4 = 1 := by
    apply LinearEquiv.ext
    intro v
    rw [show 4 = 2 + 2 by rfl, pow_add, pow_two, LinearEquiv.mul_apply, LinearEquiv.mul_apply,
      LinearEquiv.mul_apply, pauli_sq, pauli_sq, smul_smul, sign_sq, one_smul]
    rfl
  change pauli x ^ (4+4) = 1
  rw [pow_add, h, one_mul]

private theorem pauli_imp (x : Phase) : implements pauli (pauli x) 1 := by
  intro y
  rw [one_smul]
  exact ⟨_, pauli_rules y x⟩

end PauliOperators

section TransvectionLifts

open OMA.S_mo_469940

-- Choosing a square root of minus the Pauli square makes S² = -1.
-- The operator (1+i)(1+S)/2 realizes the transvection and has fourth power one.
private noncomputable def twist (t : Phase) : ℂ :=
  if plusQ t = 0 then Complex.I else 1

private theorem twist_sq (t : Phase) : twist t * twist t * sign2 (plusQ t) = -1 := by
  rcases bit_cases (plusQ t) with h | h <;> simp [twist, h, sign_zero, sign_one]

private noncomputable def skew8 (t : Phase) : Mat8 := twist t • (pauli t).toLinearMap

private theorem skew_apply (t : Phase) (v : V) : skew8 t v = twist t • pauli t v := rfl

private theorem skew_sq (t : Phase) (v : V) : skew8 t (skew8 t v) = -v := by
  rw [skew_apply, skew_apply, map_smul, pauli_sq, smul_smul, smul_smul,
    twist_sq, neg_one_smul]

private theorem skew_comm (t x : Phase) (v : V) :
    skew8 t (pauli x v) = sign2 (form t x) • pauli x (skew8 t v) := by
  rw [skew_apply, skew_apply, pauli_rules, map_smul, smul_comm]

private noncomputable def halfI : ℂ := (1 + Complex.I) / 2

private theorem halfI_sq : halfI * halfI + halfI * halfI = Complex.I := by
  unfold halfI
  linear_combination (1 / 2 : ℂ) * Complex.I_mul_I

private noncomputable def rot (t : Phase) : Mat8 := halfI • (LinearMap.id + skew8 t)

private theorem rot_apply (t : Phase) (v : V) : rot t v = halfI • (v + skew8 t v) := rfl

private theorem rot_sq (t : Phase) (v : V) :
    rot t (rot t v) = Complex.I • skew8 t v := by
  rw [rot_apply, rot_apply, map_smul, map_add, skew_sq, ← smul_add, smul_smul,
    show v + skew8 t v + (skew8 t v + -v) = skew8 t v + skew8 t v by abel,
    smul_add, ← add_smul, halfI_sq]

private theorem rot_four (t : Phase) (v : V) : rot t (rot t (rot t (rot t v))) = v := by
  rw [rot_sq, rot_sq, map_smul, skew_sq, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]

private noncomputable def lift8 (t : Phase) : Lin8 :=
  { rot t with
    invFun := fun v => rot t (rot t (rot t v))
    left_inv := rot_four t
    right_inv := rot_four t }

private theorem lift_pow (t : Phase) : lift8 t ^ 8 = 1 := by
  have h : lift8 t ^ 4 = 1 := by
    apply LinearEquiv.ext
    intro v
    rw [show 4 = 2 + 2 by rfl, pow_add, pow_two, LinearEquiv.mul_apply,
      LinearEquiv.mul_apply, LinearEquiv.mul_apply]
    exact rot_four t v
  change lift8 t ^ (4+4) = 1
  rw [pow_add, h, one_mul]

private theorem rot_move {t x : Phase} (h : form t x = 1) (v : V) :
    rot t (pauli x v) = skew8 t (pauli x (rot t v)) := by
  have hh : skew8 t (pauli x (skew8 t v)) = pauli x v := by
    rw [skew_comm, h, sign_one, skew_sq, map_neg, neg_one_smul, neg_neg]
  rw [rot_apply, rot_apply, map_smul, map_add, map_smul, map_add, hh, add_comm]

private theorem lift_imp (t : Phase) : implements pauli (lift8 t) (transv t) := by
  intro x
  apply prop_symm
  rw [transv_apply]
  split
  · rename_i h
    refine ⟨1, fun v => ?_⟩
    change rot t (pauli x v) = (1 : ℂ) • pauli x (rot t v)
    rw [rot_apply, rot_apply, skew_comm, h, sign_zero, one_smul, one_smul, map_smul, map_add]
  · rename_i h
    refine ⟨twist t * sign2 (dot t.1 x.2), fun v => ?_⟩
    change rot t (pauli x v) = _ • pauli (x+t) (rot t v)
    rw [rot_move ((bit_one _).mpr h), skew_apply, pauli_mul, add_comm t x, smul_smul]

end TransvectionLifts

section IndexFormula

open OMA.S_mo_469940
open Subgroup

private theorem center_scalar {G : Subgroup Lin8} {P : Phase → Lin8}
    (hp : commRules P) (hi : ∀ x, P x ∈ G) (g : G) :
    g ∈ center G ↔ proportional g.val 1 := by
  rw [mem_center_iff]
  constructor
  · intro h
    apply comm_scalar hp
    intro i v
    exact congrArg (fun k : G => k.val v) (h ⟨_, hi i⟩)
  · intro h k
    exact Subtype.ext (prop_commutes h k.val)

private theorem induced_action {G : Subgroup Lin8} {P : Phase → Lin8} (hp : commRules P)
    (ha : ∀ g : G, ∃ s, implements P g.val s) :
    ∃ ρ : G →* symp, ∀ g : G, implements P g.val (ρ g) := by
  choose f hf using ha
  let ρ : G →* symp := {
    toFun := f
    map_one' := by
      apply imp_unique hp (hf 1)
      intro x
      simp only [one_smul, coe_one, mul_one, one_mul]
      exact prop_self _
    map_mul' := fun g h => imp_unique hp (hf (g*h)) (imp_mul (hf g) (hf h)) }
  exact ⟨ρ, hf⟩

private theorem imp_trivial {G : Subgroup Lin8} {P : Phase → Lin8} (hp : commRules P)
    {ρ : G →* symp} (hr : ∀ g : G, implements P g.val (ρ g))
    {g : G} (hg : g ∈ ρ.ker) : ∃ t, proportional g.val (P t) := by
  have h := hr g
  rw [show ρ g = 1 from hg] at h
  apply proj_cent hp
  intro i
  simpa only [one_smul] using h i

private theorem kernel_index {G : Subgroup Lin8} {P : Phase → Lin8}
    (hp : commRules P) (hi : ∀ x, P x ∈ G) (h0 : proportional (P 0) 1)
    (hm : ∀ x y, proportional (P x * P y) (P (x+y))) (ρ : G →* symp)
    (hr : ∀ g : G, implements P g.val (ρ g)) :
    (center G).relIndex ρ.ker = 64 := by
  have h : ∀ g : ρ.ker, ∃ t, proportional g.val.val (P t) :=
    fun g => imp_trivial hp hr g.property
  choose f hf using h
  let ψ : ρ.ker →* Multiplicative Phase := {
    toFun := fun g => Multiplicative.ofAdd (f g)
    map_one' := by
      exact congrArg Multiplicative.ofAdd (proj_distinct hp
        (prop_trans (prop_symm (hf 1)) (prop_symm h0)))
    map_mul' := by
      intro g k
      have he : proportional (P (f (g*k))) (P (f g + f k)) :=
        prop_trans (prop_symm (hf (g*k))) (prop_trans (prop_mul (hf g) (hf k)) (hm _ _))
      exact congrArg Multiplicative.ofAdd (proj_distinct hp he) }
  have hker : ψ.ker = (center G).subgroupOf ρ.ker := by
    ext g
    change f g = 0 ↔ g.val ∈ center G
    rw [center_scalar hp hi]
    constructor
    · intro he
      have ht := hf g
      rw [he] at ht
      exact prop_trans ht h0
    · intro he
      exact proj_distinct hp (prop_trans (prop_symm (hf g)) (prop_trans he (prop_symm h0)))
  have hsur : Function.Surjective ψ := by
    intro t
    let k : G := ⟨P t.toAdd, hi _⟩
    have hk : k ∈ ρ.ker := by
      apply imp_unique hp (hr k)
      intro x
      rw [one_smul]
      exact ⟨_, hp x t.toAdd⟩
    refine ⟨⟨k,hk⟩, ?_⟩
    have ht : f ⟨k,hk⟩ = t.toAdd := proj_distinct hp (prop_symm (hf ⟨k,hk⟩))
    exact congrArg Multiplicative.ofAdd ht
  rw [relIndex, ← hker, index_ker, ψ.range_eq_top_of_surjective hsur, card_top]
  exact (Nat.card_congr (Multiplicative.toAdd : Multiplicative Phase ≃ Phase)).trans phase_card

-- The projective kernel is exactly the group of 64 Pauli classes.
private theorem index_formula {G : Subgroup Lin8} {P : Phase → Lin8}
    (hp : commRules P) (hi : ∀ x, P x ∈ G) (h0 : proportional (P 0) 1)
    (hm : ∀ x y, proportional (P x * P y) (P (x+y))) (ρ : G →* symp)
    (hr : ∀ g : G, implements P g.val (ρ g)) :
    (center G).index = 64 * Nat.card ρ.range := by
  have hz : center G ≤ ρ.ker := by
    intro g hg
    apply imp_unique hp (hr g)
    intro x
    rw [one_smul]
    have he : P x * g.val = g.val * P x :=
      congrArg Subtype.val (mem_center_iff.mp hg ⟨_, hi x⟩)
    rw [he]
    exact prop_self _
  rw [← relIndex_mul_index hz, kernel_index hp hi h0 hm ρ hr, index_ker]

end IndexFormula

section FiniteWitness

open OMA.S_mo_469940
open Subgroup

-- Restrict the determinant to eighth roots. This retains the explicit
-- lifts and bounds the scalar kernel by the 64th roots of unity.
private def detOK (g : Lin8) : Prop := LinearEquiv.det g ^ 8 = 1

private theorem detOK_pow {g : Lin8} (hg : g ^ 8 = 1) : detOK g := by
  unfold detOK
  rw [← map_pow, hg, map_one]

private theorem detOK_mul {g h : Lin8} (hg : detOK g) (hh : detOK h) : detOK (g*h) := by
  unfold detOK at *
  rw [map_mul, mul_pow, hg, hh, one_mul]

private theorem detOK_inv {g : Lin8} (hg : detOK g) : detOK g⁻¹ := by
  unfold detOK at *
  rw [map_inv, inv_pow, hg, inv_one]

private theorem lift_symp (s : symp) : ∃ g, detOK g ∧ implements pauli g s := by
  let Y : Subgroup symp := {
    carrier := {p | ∃ g, detOK g ∧ implements pauli g p}
    one_mem' := ⟨_, detOK_pow (pauli_pow 0), pauli_imp 0⟩
    mul_mem' := by
      rintro a b ⟨g,hg,eg⟩ ⟨h,hh,eh⟩
      exact ⟨g*h, detOK_mul hg hh, imp_mul eg eh⟩
    inv_mem' := by
      rintro a ⟨g,hg,eg⟩
      exact ⟨g⁻¹, detOK_inv hg, imp_inv eg⟩ }
  exact transv_all Y (fun t => ⟨lift8 t, detOK_pow (lift_pow t), lift_imp t⟩) s

private noncomputable def witness : Subgroup Lin8 where
  carrier := {g | detOK g ∧ ∃ s ∈ ortho minusQ, implements pauli g s}
  one_mem' := by
    refine ⟨detOK_pow (one_pow _), 1, (ortho minusQ).one_mem, ?_⟩
    simpa only [pauli_one] using pauli_imp 0
  mul_mem' := by
    rintro g h ⟨hg,s,hs,eg⟩ ⟨hh,t,ht,eh⟩
    exact ⟨detOK_mul hg hh, s*t, (ortho minusQ).mul_mem hs ht, imp_mul eg eh⟩
  inv_mem' := by
    rintro g ⟨hg,s,hs,eg⟩
    exact ⟨detOK_inv hg, s⁻¹, (ortho minusQ).inv_mem hs, imp_inv eg⟩

private theorem pauli_mem (x : Phase) : pauli x ∈ witness :=
  ⟨detOK_pow (pauli_pow x), 1, (ortho minusQ).one_mem, pauli_imp x⟩

private theorem witness_lift (s : symp) (hs : s ∈ ortho minusQ) :
    ∃ g : witness, implements pauli g.val s := by
  obtain ⟨g,hg,he⟩ := lift_symp s
  exact ⟨⟨g,hg,s,hs,he⟩, he⟩

private theorem witness_index : (center witness).index = 3317760 := by
  have hex (g : witness) : ∃ s, implements pauli g.val s := by
    obtain ⟨s,_,he⟩ := g.property.2
    exact ⟨s,he⟩
  obtain ⟨ρ,hr⟩ := induced_action pauli_rules hex
  have hrange : ρ.range = ortho minusQ := by
    ext s
    constructor
    · rintro ⟨g,rfl⟩
      obtain ⟨t,ht,he⟩ := g.property.2
      rwa [imp_unique pauli_rules (hr g) he]
    · intro hs
      obtain ⟨g,hg⟩ := witness_lift s hs
      exact ⟨g, imp_unique pauli_rules (hr g) hg⟩
  have hz : proportional (pauli 0) 1 := by rw [pauli_one]; exact prop_self _
  rw [index_formula pauli_rules pauli_mem hz pauli_prop ρ hr, hrange, ortho_card]

private theorem scalar_data (z : center witness) :
    ∃ c : ℂ, c ^ 64 = 1 ∧ ∀ v, z.val.val v = c • v := by
  obtain ⟨c,hc⟩ := (center_scalar pauli_rules pauli_mem z.val).mp z.property
  have hv (v : V) : z.val.val v = c • v := hc v
  refine ⟨c, ?_, hv⟩
  have hd : LinearEquiv.det z.val.val ^ 8 = 1 := z.val.property.1
  have he := congrArg Units.val hd
  have hl : z.val.val.toLinearMap = c • (LinearMap.id : Mat8) := LinearMap.ext hv
  rw [Units.val_pow_eq_pow_val, LinearEquiv.coe_det, hl, LinearMap.det_smul, v_dim,
    LinearMap.det_id, mul_one, ← pow_mul, Units.val_one] at he
  exact he

private theorem witness_center_card : ∃ a : ℕ, Nat.card (center witness) = 2 ^ a := by
  choose c hpow hv using scalar_data
  let e := fun z : center witness => rootsOfUnity.mkOfPowEq (c z) (hpow z)
  have einj : Function.Injective e := by
    intro z w he
    have heq : c z = c w := congrArg (fun r : rootsOfUnity 64 ℂ => r.val.val) he
    apply Subtype.ext
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    rw [hv, hv, heq]
  have : Finite (center witness) := Finite.of_injective e einj
  rw [← IsPGroup.iff_card]
  intro z
  refine ⟨6, ?_⟩
  have hm (n : ℕ) (v : V) : (z.val.val ^ n) v = c z ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', LinearEquiv.mul_apply, hv, ih, smul_smul, pow_succ']
  apply Subtype.ext
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  change (z.val.val ^ 64) v = v
  rw [hm, hpow, one_smul]

private theorem witness_order :
    Finite witness ∧ ∃ a b c : ℕ, Nat.card witness = 2 ^ a * 3 ^ b * 5 ^ c := by
  obtain ⟨a,ha⟩ := witness_center_card
  have h := (center witness).card_mul_index
  rw [ha, witness_index] at h
  refine ⟨Nat.finite_of_card_ne_zero (h ▸ (by positivity : 2 ^ a * 3317760 ≠ (0 : ℕ))),
    a + 13, 4, 1, ?_⟩
  rw [← h, pow_add]
  ring

end FiniteWitness

section Primitivity

variable {dim : ℕ}

open OMA.S_mo_469940

private abbrev Space8 := Submodule ℂ V

private def imageUnder (g : (LinD dim)) (W : (SpaceD dim)) : (SpaceD dim) := W.map g.toLinearMap

private theorem move_one (W : (SpaceD dim)) : imageUnder 1 W = W := Submodule.map_id W

private theorem move_mul (g h : (LinD dim)) (W : (SpaceD dim)) :
    imageUnder (g*h) W = imageUnder g (imageUnder h W) :=
  Submodule.map_comp h.toLinearMap g.toLinearMap W

private theorem move_prop {g h : Lin8} (e : proportional g h) (W : Space8) :
    imageUnder g W = imageUnder h W := by
  have le (a b : Lin8) (he : proportional a b) : imageUnder a W ≤ imageUnder b W := by
    obtain ⟨c,hc⟩ := he
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨c • v, W.smul_mem _ hv, (b.map_smul c v).trans (hc v).symm⟩
  exact le_antisymm (le g h e) (le h g (prop_symm e))

private theorem move_pauli (x y : Phase) (W : Space8) :
    imageUnder (pauli x) (imageUnder (pauli y) W) = imageUnder (pauli (x+y)) W := by
  rw [← move_mul, move_prop (pauli_prop x y)]

private theorem pauli_orbit_top {W : Space8} (hw : W ≠ ⊥) :
    (⨆ x, imageUnder (pauli x) W) = ⊤ := by
  let U := ⨆ x, imageUnder (pauli x) W
  have hinv (y : Phase) : U.map (pauli y).toLinearMap ≤ U := by
    unfold U
    rw [Submodule.map_iSup]
    apply iSup_le
    intro x
    change imageUnder (pauli y) (imageUnder (pauli x) W) ≤ _
    rw [move_pauli]
    exact le_iSup (fun z : Phase => imageUnder (pauli z) W) (y+x)
  rcases full_irred pauli_rules U hinv with h | h
  · have he : imageUnder (pauli 0) W ≤ U := le_iSup (fun z : Phase => imageUnder (pauli z) W) 0
    rw [pauli_one, move_one, h] at he
    exact (hw (bot_unique he)).elim
  · exact h

private theorem blocks_orbit {r : ℕ} (W : Fin r → Space8)
    (hn : ∀ i, W i ≠ ⊥) (hd : iSupIndep W)
    (ha : ∀ (g : witness) i, ∃ j, imageUnder g.val (W i) = W j) (i j : Fin r) :
    ∃ x, imageUnder (pauli x) (W i) = W j := by
  by_contra! hm
  apply hn j
  apply (hd j).eq_bot_of_le
  refine le_trans (le_top : W j ≤ ⊤) ?_
  rw [← pauli_orbit_top (hn i)]
  apply iSup_le
  intro x
  obtain ⟨k,hk⟩ := ha ⟨_,pauli_mem x⟩ i
  change imageUnder (pauli x) (W i) = W k at hk
  have hkj : k ≠ j := fun he => hm x (hk.trans (congrArg W he))
  rw [hk]
  exact le_iSup_of_le k (le_iSup_of_le hkj le_rfl)

private theorem blocks_stabilizer {r : ℕ} (W : Fin r → Space8)
    (hn : ∀ i, W i ≠ ⊥) (hd : iSupIndep W)
    (ha : ∀ (g : witness) i, ∃ j, imageUnder g.val (W i) = W j) (i : Fin r) :
    ∀ t, imageUnder (pauli t) (W i) = W i := by
  let K := {t | imageUnder (pauli t) (W i) = W i}
  have hadd (x : Phase) (hx : x ∈ K) (y : Phase) (hy : y ∈ K) : x + y ∈ K := by
    change imageUnder (pauli (x+y)) (W i) = W i
    rw [← move_pauli, show imageUnder (pauli y) (W i) = W i from hy]
    exact hx
  have hinv (s : symp) (hs : s ∈ ortho minusQ) (x : Phase) (hx : x ∈ K) : s • x ∈ K := by
    obtain ⟨g,hg⟩ := witness_lift s hs
    obtain ⟨j,hj⟩ := ha g⁻¹ i
    obtain ⟨y,hy⟩ := blocks_orbit W hn hd ha i j
    have hfix : imageUnder (pauli x) (W j) = W j := by
      rw [← hy, move_pauli, add_comm, ← move_pauli, show imageUnder (pauli x) (W i) = W i from hx]
    have he : imageUnder g.val (W j) = W i := by
      rw [← hj, ← move_mul, Subgroup.coe_inv, mul_inv_cancel, move_one]
    change imageUnder (pauli (s • x)) (W i) = W i
    rw [← he, ← move_mul, move_prop (hg x), move_mul, hfix]
  rcases minus_irred K hadd hinv with zero | full
  · choose v hv hv' using fun j => Submodule.exists_mem_ne_zero_of_ne_bot (hn j)
    have hr := (hd.linearIndependent W hv hv').fintype_card_le_finrank
    rw [Fintype.card_fin, v_dim] at hr
    choose f hf using fun x => ha ⟨_,pauli_mem x⟩ i
    have hlt : Fintype.card (Fin r) < Fintype.card Phase := by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, phase_card]
      omega
    obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
    have heq : imageUnder (pauli x) (W i) = imageUnder (pauli y) (W i) :=
      (hf x).trans ((congrArg W he).trans (hf y).symm)
    have hxy : x+y ∈ K := by
      change imageUnder (pauli (x+y)) (W i) = W i
      rw [add_comm, ← move_pauli, heq, move_pauli, phase_twice, pauli_one, move_one]
    exact (hne (add_right_cancel ((zero _ hxy).trans (phase_twice y).symm))).elim
  · exact full

private theorem witness_primitive : IsPrimitive witness := by
  constructor
  · intro W h
    exact full_irred pauli_rules W (fun x => h ⟨_,pauli_mem x⟩)
  · rintro r hr ⟨W,hn,hd,ha⟩
    let i : Fin r := ⟨0,by omega⟩
    let j : Fin r := ⟨1,hr⟩
    have hij : i ≠ j := by simp [i,j]
    have h := hd.submodule_iSupIndep
    obtain ⟨x,hx⟩ := blocks_orbit W hn h ha i j
    have he := (blocks_stabilizer W hn h ha i x).symm.trans hx
    exact hn i ((h.pairwiseDisjoint hij).eq_bot_of_le he.le)

private theorem attained :
    ∃ G : Subgroup (V ≃ₗ[ℂ] V), Finite G ∧ IsPrimitive G ∧
      (∃ a b c : ℕ, Nat.card G = 2 ^ a * 3 ^ b * 5 ^ c) ∧
      (Subgroup.center G).index = 3317760 :=
  ⟨witness, witness_order.1, witness_primitive, witness_order.2, witness_index⟩

end Primitivity

-- Arbitrary primitive groups. Density and the case of an abelian minimal normal subgroup.

section MatrixDensity

open Submodule Module
open scoped Pointwise

section
variable {U J : Type} [AddCommGroup U] [Module ℂ U]

private def irFamily (R : J → (U ≃ₗ[ℂ] U)) : Prop :=
  ∀ W : Submodule ℂ U, (∀ i, ∀ v ∈ W, R i v ∈ W) → W = ⊥ ∨ W = ⊤

variable [FiniteDimensional ℂ U] [Nontrivial U]

private theorem scalar_of_comm [IsAlgClosed ℂ] {R : J → (U ≃ₗ[ℂ] U)} (hir : irFamily R)
    (T : U →ₗ[ℂ] U) (hT : ∀ i v, T (R i v) = R i (T v)) : ∃ c : ℂ, ∀ v, T v = c • v := by
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue T
  have h : Module.End.eigenspace T c = ⊤ := by
    apply Or.resolve_left (hir _ _) hc
    intro i v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    rw [hT, hv, map_smul]
  exact ⟨c, fun v => Module.End.mem_eigenspace_iff.mp (h.symm ▸ Submodule.mem_top :
    v ∈ Module.End.eigenspace T c)⟩

-- The finite-dimensional density argument, with the commutant reduced
-- to scalars by Schur's lemma.
omit [Nontrivial U] in
private theorem algebra_full [IsAlgClosed ℂ] (B : Subalgebra ℂ (Module.End ℂ U))
    [IsSimpleModule B U] (f : Module.End ℂ U) : f ∈ B := by
  classical
  let g : Module.End (Module.End B U) U := {
    toFun := f
    map_add' := f.map_add
    map_smul' := by
      intro t v
      obtain ⟨c,rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed ℂ).2 t
      exact f.map_smul c v }
  let b := Module.finBasis ℂ U
  obtain ⟨a, ha⟩ := jacobson_density g (Finset.univ.image b)
  have he : f = a.val := b.ext fun i => ha _ (Finset.mem_image_of_mem b (Finset.mem_univ i))
  exact he.symm ▸ a.property

omit [FiniteDimensional ℂ U] [Nontrivial U] in
private theorem closed_span [Group J] (R : J →* (U ≃ₗ[ℂ] U)) :
    let S := Set.range (fun i => (R i).toLinearMap)
    (1 : Module.End ℂ U) ∈ span ℂ S ∧
      ∀ x y : Module.End ℂ U, x ∈ span ℂ S → y ∈ span ℂ S → x * y ∈ span ℂ S := by
  intro S
  have h : (span ℂ S) * (span ℂ S) ≤ span ℂ S := by
    rw [span_mul_span]
    apply span_mono
    rintro _ ⟨_, ⟨x,rfl⟩, _, ⟨y,rfl⟩, rfl⟩
    exact ⟨x*y, congrArg LinearEquiv.toLinearMap (R.map_mul x y)⟩
  exact ⟨subset_span ⟨1, congrArg LinearEquiv.toLinearMap R.map_one⟩, fun _ _ hx hy => h (mul_mem_mul hx hy)⟩

omit [FiniteDimensional ℂ U] [Nontrivial U] in
private noncomputable def algSpan [Group J] (R : J →* (U ≃ₗ[ℂ] U)) :
    Subalgebra ℂ (Module.End ℂ U) :=
  (span ℂ (Set.range fun i => (R i).toLinearMap)).toSubalgebra
    (closed_span R).1 (closed_span R).2

omit [FiniteDimensional ℂ U] [Nontrivial U] in
private theorem algSpan_mem [Group J] (R : J →* (U ≃ₗ[ℂ] U)) (i : J) :
    (R i).toLinearMap ∈ algSpan R := subset_span (Set.mem_range_self i)

omit [FiniteDimensional ℂ U] in
private theorem simple_span [Group J] (R : J →* (U ≃ₗ[ℂ] U)) (hir : irFamily R) :
    IsSimpleModule (algSpan R) U := by
  rw [isSimpleModule_iff]
  refine { eq_bot_or_eq_top := fun W => ?_ }
  have h := hir (W.restrictScalars ℂ) (fun i v hv =>
    W.smul_mem (⟨_,algSpan_mem R i⟩ : algSpan R) hv)
  simpa only [restrictScalars_eq_bot_iff, restrictScalars_eq_top_iff] using h

private theorem ir_span [IsAlgClosed ℂ] [Group J] (R : J →* (U ≃ₗ[ℂ] U)) (hir : irFamily R) :
    span ℂ (Set.range fun i => (R i).toLinearMap) = ⊤ := by
  have := simple_span R hir
  exact top_unique fun f _ => algebra_full (algSpan R) f

end

end MatrixDensity

section PrimitiveActions

open OMA.S_mo_469940 Subgroup Module

private def primLinear {U : Type} [AddCommGroup U] [Module ℂ U]
    (A : Subgroup (U ≃ₗ[ℂ] U)) : Prop :=
  (∀ W : Submodule ℂ U, (∀ g : A, W.map g.val.toLinearMap ≤ W) → W = ⊥ ∨ W = ⊤) ∧
  ∀ r : ℕ, 1 < r → ¬ ∃ L : Fin r → Submodule ℂ U,
    (∀ i, L i ≠ ⊥) ∧ DirectSum.IsInternal L ∧
      ∀ (a : A) (i : Fin r), ∃ j, (L i).map a.val.toLinearMap = L j

end PrimitiveActions

section CentralQuotient

variable {dim : ℕ}

open OMA.S_mo_469940
open Subgroup Submodule Module

private abbrev Proj (G : Subgroup (LinD dim)) := G ⧸ center G

private def qmap (G : Subgroup (LinD dim)) : G →* Proj G := QuotientGroup.mk' (center G)

private noncomputable def repLift {G : Subgroup (LinD dim)} (x : Proj G) : G :=
  (QuotientGroup.mk'_surjective (center G) x).choose

private theorem q_lift {G : Subgroup (LinD dim)} (x : Proj G) : qmap G (repLift x) = x :=
  (QuotientGroup.mk'_surjective (center G) x).choose_spec

private theorem to_ir {G : Subgroup (LinD dim)} (h : primLinear G) : irFamily G.subtype := by
  intro W hw
  apply h.1
  intro g
  rintro _ ⟨v,hv,rfl⟩
  exact hw g v hv

private theorem schur_center [NeZero dim] [IsAlgClosed ℂ] {G : Subgroup (LinD dim)} (hir : irFamily G.subtype)
    (g : G) : g ∈ center G ↔ proportional g.val 1 := by
  rw [mem_center_iff]
  constructor
  · intro h
    apply scalar_of_comm hir g.val.toLinearMap
    intro i v
    exact congrArg (fun k : G => k.val v) (h i).symm
  · exact fun e k => Subtype.ext (prop_commutes e k.val)

private theorem peq [NeZero dim] [IsAlgClosed ℂ] {G : Subgroup (LinD dim)} (hir : irFamily G.subtype) (a b : G) :
    qmap G a = qmap G b ↔ proportional a.val b.val := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
  change a * b⁻¹ ∈ (qmap G).ker ↔ _
  rw [show (qmap G).ker = center G from QuotientGroup.ker_mk' _, schur_center hir, coe_mul, coe_inv]
  constructor
  · intro h
    simpa using prop_mul h (prop_self b.val)
  · intro h
    simpa using prop_mul h (prop_self b.val⁻¹)

private def lifted {G : Subgroup (LinD dim)} (N : Subgroup (Proj G)) :
    N.comap (qmap G) →* (LinD dim) := G.subtype.comp (N.comap (qmap G)).subtype

private noncomputable def liftMat {G : Subgroup (LinD dim)} {N : Subgroup (Proj G)} (x : N) : (LinD dim) :=
  (repLift x.val).val

private theorem lift_mem {G : Subgroup (LinD dim)} {N : Subgroup (Proj G)} (x : N) :
    liftMat x ∈ G := (repLift x.val).property

private theorem lift_mul [NeZero dim] [IsAlgClosed ℂ] {G : Subgroup (LinD dim)} (hir : irFamily G.subtype)
    {N : Subgroup (Proj G)} (x y : N) :
    proportional (liftMat x * liftMat y) (liftMat (x*y)) := by
  apply (peq hir (repLift x.val * repLift y.val) (repLift (x*y).val)).mp
  rw [map_mul, q_lift, q_lift, q_lift, coe_mul]

private theorem lift_one [NeZero dim] [IsAlgClosed ℂ] {G : Subgroup (LinD dim)} (hir : irFamily G.subtype)
    (N : Subgroup (Proj G)) : proportional (liftMat (1 : N)) 1 := by
  apply (peq hir (repLift (1 : N).val) 1).mp
  rw [q_lift, map_one, coe_one]

private theorem lift_distinct [NeZero dim] [IsAlgClosed ℂ] {G : Subgroup (LinD dim)} (hir : irFamily G.subtype)
    {N : Subgroup (Proj G)} {x y : N} (h : proportional (liftMat x) (liftMat y)) : x = y := by
  apply Subtype.ext
  have he := (peq hir (repLift x.val) (repLift y.val)).mpr h
  rwa [q_lift, q_lift] at he

private theorem from_lift [NeZero dim] [IsAlgClosed ℂ] {G : Subgroup (LinD dim)} (hir : irFamily G.subtype)
    {N : Subgroup (Proj G)} (a : N.comap (qmap G)) :
    ∃ t : N, proportional (lifted N a) (liftMat t) := by
  refine ⟨⟨qmap G a.val,a.property⟩, (peq hir a.val (repLift (qmap G a.val))).mp ?_⟩
  rw [q_lift]

private theorem lift_ir [NeZero dim] [IsAlgClosed ℂ] {G : Subgroup (LinD dim)} (hir : irFamily G.subtype)
    {N : Subgroup (Proj G)} (hn : irFamily (lifted N)) : irFamily (fun x : N => liftMat x) := by
  intro W hw
  apply hn W
  intro i v hv
  obtain ⟨t, c, hc⟩ := from_lift hir i
  rw [hc]
  exact W.smul_mem _ (hw t v hv)

private theorem lift_span [NeZero dim] [IsAlgClosed ℂ] {G : Subgroup (LinD dim)} (hir : irFamily G.subtype)
    {N : Subgroup (Proj G)} (hn : irFamily (lifted N)) :
    span ℂ (Set.range fun x : N => (liftMat x).toLinearMap) = ⊤ := by
  apply top_unique
  rw [← ir_span (lifted N) hn, span_le]
  rintro _ ⟨a,rfl⟩
  obtain ⟨t,c,hc⟩ := from_lift hir a
  change (lifted N a).toLinearMap ∈ span ℂ (Set.range fun x : N => (liftMat x).toLinearMap)
  rw [show (lifted N a).toLinearMap = c • (liftMat t).toLinearMap from LinearMap.ext hc]
  exact Submodule.smul_mem _ c (subset_span ⟨t,rfl⟩)

private theorem scalar_cancel [NeZero dim] {g h : (LinD dim)} {a b : ℂ}
    (ha : ∀ v, g v = a • h v) (hb : ∀ v, g v = b • h v) : a = b := by
  obtain ⟨w,hw⟩ := exists_ne (0 : (VecD dim))
  obtain ⟨v,rfl⟩ := h.surjective w
  exact smul_left_injective ℂ hw ((ha v).symm.trans (hb v))

private theorem common_weight_scalar [NeZero dim] [IsAlgClosed ℂ] {J : Type} {P : J → (LinD dim)}
    (hp : irFamily P) (a b : (LinD dim)) (w : J → ℂ)
    (ha : ∀ j v, P j (a v) = w j • a (P j v))
    (hb : ∀ j v, P j (b v) = w j • b (P j v)) : proportional a b := by
  have hc (j : J) (v : (VecD dim)) : (a * b⁻¹) (P j v) = P j ((a * b⁻¹) v) := by
    obtain ⟨u,rfl⟩ := b.surjective v
    have invB (z : (VecD dim)) : b⁻¹ (b z) = z := b.symm_apply_apply z
    rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, invB, ha, hb, map_smul, map_smul, invB]
  obtain ⟨c,hc⟩ := scalar_of_comm hp (a*b⁻¹).toLinearMap hc
  refine ⟨c, fun v => ?_⟩
  have hh : a (b⁻¹ (b v)) = c • b v := hc (b v)
  rwa [show b⁻¹ (b v) = v from b.symm_apply_apply v] at hh

private theorem ab_card [NeZero dim] [IsAlgClosed ℂ] {G : Subgroup (LinD dim)} (hir : irFamily G.subtype)
    {N : Subgroup (Proj G)} [Finite N] (hn : irFamily (lifted N))
    (hab : ∀ x y : N, x * y = y * x) : Nat.card N = dim * dim := by
  have hc (i j : N) : ∃ c : ℂ, ∀ v, liftMat j (liftMat i v) = c • liftMat i (liftMat j v) := by
    have h := lift_mul hir j i
    rw [hab] at h
    exact prop_trans h (prop_symm (lift_mul hir i j))
  choose w hw using hc
  have hi : Function.Injective w := by
    intro x y h
    apply lift_distinct hir
    exact common_weight_scalar (lift_ir hir hn) _ _ (w x) (hw x) (by rw [h]; exact hw y)
  have hli : LinearIndependent ℂ (fun i : N => (liftMat i).toLinearMap) :=
    weights_li (fun j => (liftMat j).conj.toLinearMap) _ w
      (fun i j => conj_weight _ _ _ (hw i j)) (fun _ => lin_nonzero _) hi
  let _ := Fintype.ofFinite N
  rw [Nat.card_eq_fintype_card, ← finrank_span_eq_card hli, lift_span hir hn,
    finrank_top, finrank_linearMap, vec_dim]

end CentralQuotient

section SymplecticCoordinates

-- Binary alternating forms on groups. Nondegeneracy forces both
-- commutativity and exponent two, so the splitting uses group notation.
private structure Pairing (N : Type) [Group N] where
  b : N → N → Bit
  mul : ∀ x y z, b (x*y) z = b x z + b y z
  diag : ∀ x, b x x = 0
  sym : ∀ x y, b x y = b y x
  nd : ∀ x, (∀ y, b x y = 0) → x = 1

section
variable {N : Type} [Group N] (B : Pairing N)

private theorem Pairing.one (x : N) : B.b 1 x = 0 := by
  simpa [bit_twice] using B.mul 1 1 x

private theorem Pairing.inv (x y : N) : B.b x⁻¹ y = B.b x y :=
  (bit_swap _ _).mp (by rw [← B.mul, inv_mul_cancel, B.one])

private theorem Pairing.sep {x y : N} (h : ∀ z, B.b x z = B.b y z) : x = y := by
  apply mul_inv_eq_one.mp
  exact B.nd _ fun z => by rw [B.mul, B.inv, h, bit_twice]

private def Pairing.rest (u v : N) : Subgroup N where
  carrier := {x | B.b x u = 0 ∧ B.b x v = 0}
  one_mem' := ⟨B.one _, B.one _⟩
  mul_mem' := by
    rintro a c ⟨h1,h2⟩ ⟨h3,h4⟩
    exact ⟨by rw [B.mul, h1, h3, zero_add], by rw [B.mul, h2, h4, zero_add]⟩
  inv_mem' := by
    rintro a ⟨h1,h2⟩
    exact ⟨by rw [B.inv, h1], by rw [B.inv, h2]⟩

private def bitLift (u : N) (i : Bit) : N := if i = 0 then 1 else u

private def pairLift (u v : N) (i j : Bit) (x : N) : N := bitLift u i * bitLift v j * x

private theorem Pairing.eval_bit (u z : N) (i : Bit) : B.b (bitLift u i) z = i * B.b u z := by
  rcases bit_cases i with rfl | rfl <;> simp [bitLift, B.one]

private theorem Pairing.eval_pair (u v : N) (i j : Bit) (x z : N) :
    B.b (pairLift u v i j x) z = i * B.b u z + j * B.b v z + B.b x z := by
  rw [pairLift, B.mul, B.mul, B.eval_bit, B.eval_bit]

variable {B} {u v : N}

private theorem remainder_mem (h : B.b u v = 1) (x : N) :
    pairLift u v (B.b x v) (B.b x u) x ∈ B.rest u v := by
  constructor <;> simp only [B.eval_pair, B.diag, B.sym v u, h, mul_zero,
    mul_one, zero_add, add_zero, bit_twice]

private theorem remainder_nd (h : B.b u v = 1) (x : B.rest u v)
    (hx : ∀ y : B.rest u v, B.b x.val y.val = 0) : x = 1 := by
  apply Subtype.ext
  apply B.nd
  intro y
  have he := hx ⟨_, remainder_mem h y⟩
  change B.b x.val (pairLift u v _ _ y) = 0 at he
  rwa [B.sym, B.eval_pair, B.sym u, B.sym v, x.property.1, x.property.2,
    mul_zero, mul_zero, zero_add, zero_add, B.sym] at he

private def remain (h : B.b u v = 1) : Pairing (B.rest u v) where
  b x y := B.b x.val y.val
  mul x y z := B.mul x.val y.val z.val
  diag x := B.diag x.val
  sym x y := B.sym x.val y.val
  nd := remainder_nd h

private def extendPair (_h : B.b u v = 1) (i j : Bit) (x : B.rest u v) : N :=
  pairLift u v i j x.val

private theorem extended_b (h : B.b u v = 1) (i j k l : Bit) (x y : B.rest u v) :
    B.b (extendPair h i j x) (extendPair h k l y) =
      i*l + k*j + (remain h).b x y := by
  have hu : B.b (extendPair h k l y) u = l := by
    rw [extendPair, B.eval_pair, B.diag, B.sym v u, h, y.property.1]
    ring
  have hv : B.b (extendPair h k l y) v = k := by
    rw [extendPair, B.eval_pair, B.diag, h, y.property.2]
    ring
  have hx : B.b x.val (extendPair h k l y) = (remain h).b x y := by
    rw [B.sym, extendPair, B.eval_pair, B.sym u, B.sym v,
      x.property.1, x.property.2, mul_zero, mul_zero, zero_add, zero_add, B.sym]
    rfl
  change B.b (pairLift u v i j x.val) (extendPair h k l y) = _
  rw [B.eval_pair, hx, B.sym u, B.sym v, hu, hv, mul_comm j k]

private theorem rest_card (h : B.b u v = 1) :
    Nat.card N = 4 * Nat.card (B.rest u v) := by
  let E : (Bit × Bit) × B.rest u v ≃ N := {
    toFun := fun p => extendPair h p.1.1 p.1.2 p.2
    invFun := fun x => ((B.b x v, B.b x u), ⟨_, remainder_mem h x⟩)
    right_inv := by
      intro x
      apply B.sep
      intro z
      change B.b (pairLift u v _ _ (pairLift u v _ _ x)) z = B.b x z
      rw [B.eval_pair, B.eval_pair, ← add_assoc, bit_twice, zero_add]
    left_inv := by
      rintro ⟨⟨i,j⟩,x⟩
      have hi : B.b (extendPair h i j x) v = i := by
        rw [extendPair, B.eval_pair, B.diag, h, x.property.2]
        ring
      have hj : B.b (extendPair h i j x) u = j := by
        rw [extendPair, B.eval_pair, B.diag, B.sym v u, h, x.property.1]
        ring
      apply Prod.ext
      · exact Prod.ext hi hj
      · apply Subtype.ext
        apply B.sep
        intro z
        change B.b (pairLift u v (B.b (extendPair h i j x) v) (B.b (extendPair h i j x) u)
          (extendPair h i j x)) z = B.b x.val z
        rw [hi, hj, extendPair, B.eval_pair, B.eval_pair, ← add_assoc, bit_twice, zero_add] }
  rw [← Nat.card_congr E, Nat.card_prod, Nat.card_prod]
  simp [Bit]

private theorem pair_exists [Finite N] (B : Pairing N) (hc : 1 < Nat.card N) :
    ∃ u v, B.b u v = 1 := by
  have : Nontrivial N := Finite.one_lt_card_iff_nontrivial.mp hc
  obtain ⟨x,hx⟩ := exists_ne (1 : N)
  by_contra! he
  apply hx
  apply B.nd
  intro y
  exact (bit_cases (B.b x y)).resolve_right (he x y)

private theorem symplectic_coords (B : Pairing N) [Finite N] (hc : Nat.card N = 64) :
    ∃ e : Phase ≃ N, ∀ x y, B.b (e x) (e y) = form x y := by
  obtain ⟨u,v,h⟩ := pair_exists B (by omega)
  have h1 := rest_card h
  obtain ⟨a,b,k⟩ := pair_exists (remain h) (by omega)
  have h2 := rest_card k
  obtain ⟨c,d,l⟩ := pair_exists (remain k) (by omega)
  let f : Phase → N := fun x =>
    extendPair h x.1.1 x.2.1 (extendPair k x.1.2.1 x.2.2.1
      (extendPair l x.1.2.2 x.2.2.2 1))
  have he (x y : Phase) : B.b (f x) (f y) = form x y := by
    unfold f
    rw [extended_b, extended_b, extended_b, Pairing.one]
    unfold form dot
    ring
  have hi : Function.Injective f := by
    intro x y hxy
    apply form_ext
    intro z
    rw [← he, ← he, hxy]
  have hb : Function.Bijective f :=
    (Nat.bijective_iff_injective_and_card f).mpr ⟨hi, phase_card.trans hc.symm⟩
  exact ⟨Equiv.ofBijective f hb, he⟩

private theorem coords_add (B : Pairing N) {e : Phase ≃ N}
    (he : ∀ x y, B.b (e x) (e y) = form x y) (x y : Phase) :
    e (x+y) = e x * e y := by
  apply B.sep
  intro z
  obtain ⟨z,rfl⟩ := e.surjective z
  rw [B.mul, he, he, he, form_left]

end

end SymplecticCoordinates

section AbelianPairing

variable {dim : ℕ}

open OMA.S_mo_469940
open Subgroup

private def minNormal {D : Type} [Group D] (N : Subgroup D) : Prop :=
  N ≠ ⊥ ∧ N.Normal ∧ ∀ K : Subgroup D, K.Normal → K ≤ N → K ≠ ⊥ → N ≤ K

private theorem ab_square {D : Type} [Group D] {N : Subgroup D} [Finite N]
    (hm : minNormal N) (hab : ∀ x y : N, x * y = y * x) (hc : 2 ∣ Nat.card N)
    (x : N) : x * x = 1 := by
  let K : Subgroup D := {
    carrier := {g | g ∈ N ∧ g ^ 2 = 1}
    one_mem' := ⟨N.one_mem, one_pow _⟩
    mul_mem' := by
      rintro a b ⟨ha,ea⟩ ⟨hb,eb⟩
      have h : Commute a b := congrArg Subtype.val (hab ⟨a,ha⟩ ⟨b,hb⟩)
      exact ⟨N.mul_mem ha hb, by rw [h.mul_pow, ea, eb, one_mul]⟩
    inv_mem' := by
      rintro a ⟨ha,ea⟩
      exact ⟨N.inv_mem ha, by rw [inv_pow, ea, inv_one]⟩ }
  have hk : K.Normal := by
    constructor
    rintro a ⟨ha,he⟩ g
    exact ⟨hm.2.1.conj_mem _ ha _, by rw [conj_pow, he, mul_one, mul_inv_cancel]⟩
  obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card' 2 hc
  have he : y ^ 2 = 1 := by rw [← hy, pow_orderOf_eq_one]
  have hne : K ≠ ⊥ := by
    intro h
    have hmem : y.val ∈ K := ⟨y.property, congrArg Subtype.val he⟩
    rw [h, mem_bot] at hmem
    have hy1 : y = 1 := Subtype.ext hmem
    simp [hy1] at hy
  have ht := hm.2.2 K hk (fun _ h => h.1) hne x.property
  apply Subtype.ext
  exact (pow_two x.val).symm.trans ht.2

private theorem sign_relation [NeZero dim] {a b : (LinD dim)} (ha : proportional (a*a) 1)
    (hab : proportional (a*b) (b*a)) :
    ∃ k : Bit, ∀ v, a (b v) = sign2 k • b (a v) := by
  obtain ⟨c,hc⟩ := hab
  change ∀ v, a (b v) = c • b (a v) at hc
  have he : c*c = 1 := by
    apply scalar_cancel (g := a*a*b) (h := b*(a*a))
    · intro v
      change a (a (b v)) = _ • b (a (a v))
      rw [hc, map_smul, hc, smul_smul]
    · intro v
      rw [prop_commutes ha, one_smul]
  rcases mul_self_eq_one_iff.mp he with h | h
  · exact ⟨0, by rw [h] at hc; simpa only [sign_zero] using hc⟩
  · exact ⟨1, by rw [h] at hc; simpa only [sign_one] using hc⟩

private theorem signs_alt [NeZero dim] [IsAlgClosed ℂ] {N : Type} [Group N] {P : N → (LinD dim)}
    (hir : irFamily P) (hi : ∀ {x y}, proportional (P x) (P y) → x = y)
    (h0 : proportional (P 1) 1) (hm : ∀ x y, proportional (P x * P y) (P (x*y)))
    (b : N → N → Bit) (hb : ∀ x y v, P x (P y v) = sign2 (b x y) • P y (P x v)) :
    ∃ B : Pairing N, B.b = b := by
  refine ⟨⟨b, ?_, ?_, ?_, ?_⟩,rfl⟩
  · intro x y z
    obtain ⟨c,hc⟩ := prop_symm (hm x y)
    change ∀ v, P (x*y) v = c • P x (P y v) at hc
    apply sign_inj
    apply scalar_cancel (g := P (x*y)*P z) (h := P z*P (x*y)) (hb _ _)
    intro v
    change P (x*y) (P z v) = _ • P z (P (x*y) v)
    rw [hc, hc, hb y z, map_smul, hb x z, map_smul, sign_mul]
    simp only [smul_smul]
    congr 1
    ring
  · intro x
    apply sign_inj
    apply scalar_cancel (g := P x * P x) (h := P x * P x) (hb _ _)
    intro v
    rw [sign_zero, one_smul]
  · intro x y
    apply sign_inj
    apply scalar_cancel (g := P x * P y) (h := P y * P x) (hb _ _)
    intro v
    change P x (P y v) = _ • P y (P x v)
    rw [hb y x, smul_smul, sign_sq, one_smul]
  · intro x hx
    have he : proportional (P x) 1 := by
      apply scalar_of_comm hir (P x).toLinearMap
      intro y v
      change P x (P y v) = P y (P x v)
      rw [hb x y, hx, sign_zero, one_smul]
    exact hi (prop_trans he (prop_symm h0))

private theorem ab_pairing [NeZero dim] [IsAlgClosed ℂ] (hdim : 2 ∣ dim * dim) {G : Subgroup (LinD dim)} (hir : irFamily G.subtype)
    {N : Subgroup (Proj G)} [Finite N] (hn : irFamily (lifted N))
    (hm : minNormal N) (hab : ∀ x y : N, x * y = y * x) :
    ∃ B : Pairing N, ∀ x y : N, ∀ v, liftMat x (liftMat y v) =
      sign2 (B.b x y) • liftMat y (liftMat x v) := by
  have hc : 2 ∣ Nat.card N := (ab_card hir hn hab).symm ▸ hdim
  have h0 := lift_one hir N
  have hex (x y : N) : ∃ k : Bit, ∀ v, liftMat x (liftMat y v) =
      sign2 k • liftMat y (liftMat x v) := by
    apply sign_relation
    · have h := lift_mul hir x x
      rw [ab_square hm hab hc] at h
      exact prop_trans h h0
    · have h := lift_mul hir x y
      rw [hab x y] at h
      exact prop_trans h (prop_symm (lift_mul hir y x))
  choose b hb using hex
  obtain ⟨B,he⟩ := signs_alt (lift_ir hir hn) (fun h => lift_distinct hir h)
    h0 (lift_mul hir) b hb
  exact ⟨B, by rw [he]; exact hb⟩

end AbelianPairing

section AbelianBound

open OMA.S_mo_469940
open Subgroup

-- Conjugation preserves the commutator signs.
private theorem preserves_signs {dim : ℕ} [NeZero dim] {I : Type}
    {P : I → LinD dim} {B : I → I → Bit}
    (hp : ∀ x y v, P x (P y v) = sign2 (B x y) • P y (P x v))
    {g : LinD dim} {f : I → I}
    (hf : ∀ x, proportional (P (f x) * g) (g * P x)) (x y : I) :
    B (f x) (f y) = B x y := by
  choose c hc using hf
  change ∀ z v, P (f z) (g v) = c z • g (P z v) at hc
  apply sign_inj
  apply scalar_cancel (g := P (f x)*P (f y)) (h := P (f y)*P (f x)) (hp _ _)
  intro w
  obtain ⟨v,rfl⟩ := g.surjective w
  change P (f x) (P (f y) (g v)) = _ • P (f y) (P (f x) (g v))
  rw [hc, map_smul, hc, hc, map_smul, hc, hp x y, map_smul]
  simp only [smul_smul]
  congr 1
  ring

private theorem normalizer_action {P : Phase → Lin8} (hp : commRules P)
    {g : Lin8} (hg : ∀ x, ∃ y, proportional (P y * g) (g * P x)) :
    ∃ s, implements P g s := by
  choose f hf using hg
  have he := preserves_signs (B := form) (P := P) hp hf
  have hi : Function.Injective f := by
    intro x y h
    apply form_ext
    intro z
    rw [← he x z, ← he y z, h]
  exact ⟨⟨Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩, he⟩, hf⟩

private theorem ab_normalizes [IsAlgClosed ℂ] {G : Subgroup Lin8} (hir : irFamily G.subtype)
    {N : Subgroup (Proj G)} (hn : N.Normal) (e : Phase ≃ N) (g : G) (x : Phase) :
    ∃ y : Phase, proportional (liftMat (e y) * g.val) (g.val * liftMat (e x)) := by
  let t : N := ⟨qmap G g * (e x).val * (qmap G g)⁻¹, hn.conj_mem _ (e x).property _⟩
  refine ⟨e.symm t, ?_⟩
  rw [e.apply_symm_apply]
  apply (peq hir (repLift t.val * g) (g * repLift (e x).val)).mp
  rw [map_mul, map_mul, q_lift, q_lift]
  exact inv_mul_cancel_right _ _

private theorem ab_upper [IsAlgClosed ℂ] {G : Subgroup Lin8} [Finite G]
    (hpr : IsPrimitive G) (h7 : ¬ 7 ∣ Nat.card G)
    {N : Subgroup (Proj G)} (hm : minNormal N) (hn : irFamily (lifted N))
    (hab : ∀ x y : N, x * y = y * x) : (center G).index ≤ 3317760 := by
  have hir := to_ir hpr
  obtain ⟨B,hB⟩ := ab_pairing (by decide) hir hn hm hab
  obtain ⟨e,he⟩ := symplectic_coords B (ab_card hir hn hab)
  let P : Phase → Lin8 := fun x => liftMat (e x)
  have hp : commRules P := by
    intro x y v
    unfold P
    rw [hB, he]
  have ez : e 0 = 1 := by
    have h := coords_add B he 0 0
    rw [zero_add] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)
  have h0 : proportional (P 0) 1 := by
    unfold P
    rw [ez]
    exact lift_one hir _
  have hmul (x y : Phase) : proportional (P x * P y) (P (x+y)) := by
    unfold P
    rw [coords_add B he]
    exact lift_mul hir _ _
  have ha (g : G) : ∃ s, implements P g.val s :=
    normalizer_action hp (ab_normalizes hir hm.2.1 e g)
  obtain ⟨ρ,hr⟩ := induced_action hp ha
  rw [index_formula hp (fun _ => lift_mem _) h0 hmul ρ hr]
  exact Nat.mul_le_mul_left 64 (symp_bound ρ.range (fun h => h7 (h.trans (card_range_dvd ρ))))

end AbelianBound

-- Perfect minimal normal subgroups and the permutation action on their simple factors.

section PerfectCentralizer

variable {dim : ℕ}

open OMA.S_mo_469940
open Subgroup
open scoped commutatorElement

private theorem perfect_min {D : Type} [Group D] {N : Subgroup D}
    (hm : minNormal N) (hna : ¬ ∀ x y : N, x * y = y * x) : ⁅N,N⁆ = N := by
  have : N.Normal := hm.2.1
  apply le_antisymm N.commutator_le_self
  apply hm.2.2 _ (by infer_instance) N.commutator_le_self
  intro h
  apply hna
  intro a b
  apply Subtype.ext
  have hh := commutator_mem_commutator a.property b.property
  rw [h, mem_bot, commutatorElement_eq_one_iff_mul_comm] at hh
  exact hh

-- A projective centralizer centralizes every lift of a perfect subgroup.
private theorem perfect_lifts {G D : Type} [Group G] [Group D] (q : G →* D)
    (hq : Function.Surjective q) (hk : q.ker = center G) {N : Subgroup D}
    (hp : ⁅N,N⁆ = N) :
    N.comap q ≤ centralizer ((centralizer (N : Set D)).comap q : Set G) := by
  let A := N.comap q
  let K := (centralizer (N : Set D)).comap q
  have ha : A.map q = N := map_comap_eq_self_of_surjective hq N
  have hb : K.map q = centralizer (N : Set D) := map_comap_eq_self_of_surjective hq _
  have he : ⁅A,A⁆ ⊔ center G = A := by
    rw [← hk, ← comap_map_eq, map_commutator, ha, hp]
  have hc : ⁅K,A⁆ ≤ center G := by
    rw [← hk, ← Subgroup.map_eq_bot_iff, map_commutator, hb, ha, commutator_eq_bot_iff_le_centralizer]
  have hh : ⁅⁅K,A⁆, A⁆ = ⊥ :=
    le_bot_iff.mp ((commutator_mono hc le_rfl).trans (commutator_center_left A).le)
  have hha : ⁅⁅A,A⁆, K⁆ = ⊥ :=
    commutator_commutator_eq_bot_of_rotate (by rw [commutator_comm A K]; exact hh) hh
  exact he.ge.trans (sup_le (commutator_eq_bot_iff_le_centralizer.mp hha)
    (center_le_centralizer _))

private theorem perfect_cent [NeZero dim] [IsAlgClosed ℂ] {G : Subgroup (LinD dim)} (hir : irFamily G.subtype)
    {N : Subgroup (Proj G)} (hn : irFamily (lifted N)) (hp : ⁅N,N⁆ = N) :
    centralizer (N : Set (Proj G)) = ⊥ := by
  have h := perfect_lifts (qmap G) (QuotientGroup.mk'_surjective _) (QuotientGroup.ker_mk' _) hp
  apply eq_bot_iff.mpr
  intro x hx
  let g := repLift x
  have hg : g ∈ (centralizer (N : Set (Proj G))).comap (qmap G) := by
    rw [mem_comap, show qmap G g = x from q_lift x]
    exact hx
  have hc : proportional g.val 1 := by
    apply scalar_of_comm hn g.val.toLinearMap
    intro i v
    exact congrArg (fun k : G => k.val v) (h i.property g hg)
  have hz : g ∈ center G := (schur_center hir g).mpr hc
  rw [mem_bot, ← q_lift x]
  exact (QuotientGroup.eq_one_iff _).mpr hz

private theorem conj_bound {D : Type} [Group D] {N : Subgroup D} [N.Normal] [Finite N]
    (h : centralizer (N : Set D) = ⊥) : Nat.card D ≤ Nat.card (MulAut N) := by
  have : Finite (MulAut N) := Finite.of_injective (fun f : MulAut N => (f : N → N))
    DFunLike.coe_injective
  apply Nat.card_le_card_of_injective (MulAut.conjNormal : D →* MulAut N)
  rw [← MonoidHom.ker_eq_bot_iff, ← h]
  ext x
  rw [MonoidHom.mem_ker, mem_centralizer_iff]
  constructor
  · intro he y hy
    have : x*y*x⁻¹ = y := congrArg (fun f : MulAut N => (f ⟨y,hy⟩).val) he
    exact (mul_inv_eq_iff_eq_mul.mp this).symm
  · intro he
    apply MulEquiv.ext
    intro y
    apply Subtype.ext
    exact mul_inv_eq_iff_eq_mul.mpr (he _ y.property).symm

end PerfectCentralizer

section SimpleFactors

open Subgroup MulAction ConjAct
open scoped Pointwise commutatorElement

section
variable {D : Type} [Group D] {N S T : Subgroup D}

-- Minimal nonidentity normal subgroups of N, viewed in the ambient group.
private def factorOf (N S : Subgroup D) : Prop :=
  S ≠ ⊥ ∧ S ≤ N ∧ N ≤ normalizer S ∧
  ∀ T : Subgroup D, T ≠ ⊥ → T ≤ S → N ≤ normalizer T → S ≤ T

private theorem some_factor [Finite D] (h : N ≠ ⊥) : ∃ S, factorOf N S := by
  let P (S : Subgroup D) := S ≠ ⊥ ∧ S ≤ N ∧ N ≤ normalizer S
  obtain ⟨S,hs⟩ := exists_minimalFor_of_wellFoundedLT P (fun S => Nat.card S)
    ⟨N,h,le_rfl,N.le_normalizer⟩
  refine ⟨S,hs.1.1,hs.1.2.1,hs.1.2.2,fun T ht hl hn => ?_⟩
  exact (Subgroup.eq_of_le_of_card_ge hl (le_of_not_gt
    (hs.not_lt ⟨ht,hl.trans hs.1.2.1,hn⟩))).ge

private theorem some_min [Finite D] [Nontrivial D] : ∃ N : Subgroup D, minNormal N := by
  obtain ⟨N,hn⟩ := some_factor (show (⊤ : Subgroup D) ≠ ⊥ from top_ne_bot)
  exact ⟨N,hn.1, normalizer_eq_top_iff.mp (top_unique hn.2.2.1),
    fun K hk hle hne => hn.2.2.2 K hne hle (normalizer_eq_top_iff.mpr hk).ge⟩

private theorem move_normalizer (hn : N.Normal) (h : N ≤ normalizer S) (g : ConjAct D) :
    N ≤ normalizer (g • S : Subgroup D) := by
  rw [le_normalizer_iff_commutator_le_right] at h ⊢
  have he : g • ⁅N,S⁆ = ⁅g • N,g • S⁆ :=
    map_commutator N S (MulDistribMulAction.toMonoidEnd (ConjAct D) D g)
  rw [hn.conjAct g] at he
  rw [← he, pointwise_smul_le_pointwise_smul_iff]
  exact h

private theorem factor_move (hn : N.Normal) (hs : factorOf N S) (g : ConjAct D) :
    factorOf N (g • S) := by
  refine ⟨?_, ?_, move_normalizer hn hs.2.2.1 g, ?_⟩
  · intro he
    apply hs.1
    rw [← inv_smul_smul g S, he, Subgroup.smul_bot]
  · exact (pointwise_smul_le_pointwise_smul_iff.mpr hs.2.1).trans (hn.conjAct g).le
  · intro T ht hl ht'
    rw [pointwise_smul_subset_iff]
    refine hs.2.2.2 _ ?_ (subset_pointwise_smul_iff.mp hl) (move_normalizer hn ht' g⁻¹)
    intro he
    exact ht (by rw [← smul_inv_smul g T, he, Subgroup.smul_bot])

private theorem factors_commute (hs : factorOf N S) (ht : factorOf N T) (hne : S ≠ T) :
    S ≤ centralizer (T : Set D) := by
  have h : S ⊓ T = ⊥ := by
    by_contra hh
    have hi := (le_inf hs.2.2.1 ht.2.2.1).trans inf_normalizer_le_normalizer_inf
    exact hne (le_antisymm ((hs.2.2.2 _ hh inf_le_left hi).trans inf_le_right)
      ((ht.2.2.2 _ hh inf_le_right hi).trans inf_le_left))
  rw [← commutator_eq_bot_iff_le_centralizer, eq_bot_iff, ← h]
  exact le_inf (le_normalizer_iff_commutator_le_left.mp (ht.2.1.trans hs.2.2.1))
    (le_normalizer_iff_commutator_le_right.mp (hs.2.1.trans ht.2.2.1))

private abbrev conjugates (S : Subgroup D) := orbit (ConjAct D) S

private theorem factor_member (hm : minNormal N) (hs : factorOf N S)
    (T : conjugates S) : factorOf N T.val := by
  obtain ⟨T,g,rfl⟩ := T
  exact factor_move hm.2.1 hs g

private theorem factors_generate (hm : minNormal N) (hs : factorOf N S) :
    (⨆ T : conjugates S, T.val) = N := by
  let A := ⨆ T : conjugates S, T.val
  have he (g : ConjAct D) : g • A ≤ A := by
    rw [pointwise_smul_subset_iff]
    apply iSup_le
    intro T
    rw [← pointwise_smul_subset_iff]
    exact le_iSup (fun T : conjugates S => T.val) (g • T)
  have hn : A.Normal := by
    constructor
    intro x hx g
    exact he (toConjAct g) (smul_mem_pointwise_smul_iff.mpr hx)
  have hl : A ≤ N := iSup_le fun T => (factor_member hm hs T).2.1
  have hmemb : S ≤ A := le_iSup (fun T : conjugates S => T.val) ⟨S,mem_orbit_self _⟩
  exact le_antisymm hl (hm.2.2 A hn hl (fun h => hs.1 (eq_bot_iff.mpr (hmemb.trans h.le))))

private theorem factor_simple (hm : minNormal N) (hs : factorOf N S) : IsSimpleGroup S := by
  rw [Subgroup.isSimpleGroup_iff]
  refine ⟨hs.1,fun T ht hn => or_iff_not_imp_left.mpr (fun hne => ?_)⟩
  refine le_antisymm ht (hs.2.2.2 T hne ht ?_)
  rw [← factors_generate hm hs]
  apply iSup_le
  intro A
  by_cases ha : A.val = S
  · exact ha.le.trans ((normal_subgroupOf_iff_le_normalizer ht).mp hn)
  · exact (factors_commute (factor_member hm hs A) hs ha).trans
      ((centralizer_le ht).trans (centralizer_le_normalizer _))

private theorem factor_nonab (hm : minNormal N) (hs : factorOf N S)
    (hc : centralizer (N : Set D) = ⊥) : ¬ ∀ x y : S, x*y = y*x := by
  intro h
  apply hs.1
  rw [eq_bot_iff, ← hc, le_centralizer_iff, ← factors_generate hm hs]
  apply iSup_le
  intro A
  by_cases ha : A.val = S
  · rw [ha]
    intro a ha b hb
    exact congrArg Subtype.val (h ⟨b,hb⟩ ⟨a,ha⟩)
  · exact factors_commute (factor_member hm hs A) hs ha

end

end SimpleFactors

section PermutationKernel

open Subgroup MulAction ConjAct
open scoped Pointwise

-- The group permutes the factors. On the kernel, intersect the
-- corresponding centralizers and multiply their relative indices.
private theorem product_bound {D : Type} [Group D] [Finite D] {S : Subgroup D}
    {N : Subgroup D} (hm : minNormal N) (hs : factorOf N S)
    (hc : centralizer (N : Set D) = ⊥) {b : ℕ}
    (hb : ∀ T : conjugates S, (centralizer (T.val : Set D)).relIndex (normalizer T.val) ≤ b) :
    Nat.card D ≤ b ^ Nat.card (conjugates S) * (Nat.card (conjugates S)).factorial := by
  classical
  let := Fintype.ofFinite (conjugates S)
  let ρ : D →* Equiv.Perm (conjugates S) :=
    (MulAction.toPermHom (ConjAct D) (conjugates S)).comp toConjAct.toMonoidHom
  have hi : ρ.ker.index ≤ (Nat.card (conjugates S)).factorial := by
    rw [index_ker, ← perm_card]
    exact Nat.card_le_card_of_injective _ ρ.range.subtype_injective
  have hn (T : conjugates S) : ρ.ker ≤ normalizer T.val := by
    intro g hg
    rw [← conjAct_pointwise_smul_iff]
    exact congrArg (fun σ : Equiv.Perm (conjugates S) => (σ T).val) (MonoidHom.mem_ker.mp hg)
  let C : conjugates S → Subgroup D := fun T => centralizer (T.val : Set D)
  have he : (⨅ T, C T) = ⊥ := by
    rw [eq_bot_iff, ← hc, le_centralizer_iff, ← factors_generate hm hs]
    exact iSup_le fun T => le_centralizer_iff.mp (iInf_le C T)
  have hk : Nat.card ρ.ker ≤ b ^ Nat.card (conjugates S) := by
    have h := relIndex_iInf_le (L := ρ.ker) C
    rw [he, relIndex_bot_left] at h
    apply h.trans
    calc
      _ ≤ ∏ _ : conjugates S, b := Finset.prod_le_prod' fun T _ =>
        (relIndex_le_of_le_right (H := C T) (hn T) (by
          rw [relIndex, index_eq_card]
          exact Nat.card_pos.ne')).trans (hb T)
      _ = _ := by simp [Nat.card_eq_fintype_card]
  rw [← ρ.ker.card_mul_index]
  exact Nat.mul_le_mul hk hi

end PermutationKernel

section MinimalNormalCases

open Subgroup MulAction ConjAct
open OMA.S_mo_469940
open scoped Pointwise

private theorem conjugates_card {D : Type} [Group D] (S : Subgroup D) :
    Nat.card (conjugates S) = (normalizer (S : Set D)).index := by
  have he : normalizer (S : Set D) =
      (stabilizer (ConjAct D) S).comap toConjAct.toMonoidHom := by
    ext g
    exact conjAct_pointwise_smul_iff.symm
  have hi := index_comap_of_surjective (stabilizer (ConjAct D) S)
    (f := (toConjAct : D ≃* ConjAct D).toMonoidHom) toConjAct.surjective
  have horb : (stabilizer (ConjAct D) S).index = Nat.card (conjugates S) := by
    rw [index_stabilizer]
    exact (Nat.card_coe_set_eq _).symm
  exact ((congrArg Subgroup.index he).trans (hi.trans horb)).symm

private theorem multiple_bound {D : Type} [Group D] [Finite D] {N : Subgroup D}
    (hm : minNormal N) (hc : centralizer (N : Set D) = ⊥) (hns : ¬ IsSimpleGroup N)
    {k : ℕ} (hb : ∀ S : Subgroup D, S < N → N ≤ normalizer S → IsSimpleGroup S →
      (¬ ∀ x y : S, x*y = y*x) → (normalizer (S : Set D)).index ≤ k ∧
        (centralizer (S : Set D)).relIndex (normalizer S) ≤ 60) :
    Nat.card D ≤ 60 ^ k * k.factorial := by
  obtain ⟨S,hs⟩ := some_factor hm.1
  have he {T : Subgroup D} (ht : factorOf N T) :
      (normalizer (T : Set D)).index ≤ k ∧ (centralizer (T : Set D)).relIndex (normalizer T) ≤ 60 := by
    have ht' := factor_simple hm ht
    have hne : T ≠ N := fun h => hns (h ▸ ht')
    exact hb T (lt_of_le_of_ne ht.2.1 hne) ht.2.2.1 ht' (factor_nonab hm ht hc)
  have hr : Nat.card (conjugates S) ≤ k := (conjugates_card S).trans_le (he hs).1
  apply (product_bound hm hs hc (b := 60) (fun T => (he (factor_member hm hs T)).2)).trans
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 60) hr) (Nat.factorial_le hr)

private def smooth235 (m : ℕ) := ∃ a b c : ℕ, m ∣ 2 ^ a * 3 ^ b * 5 ^ c

private theorem smooth_dvd {m n : ℕ} (h : smooth235 m) (hd : n ∣ m) : smooth235 n := by
  obtain ⟨a,b,c,he⟩ := h
  exact ⟨a,b,c,hd.trans he⟩

private theorem smooth_seven {m : ℕ} (h : smooth235 m) : ¬ 7 ∣ m := by
  obtain ⟨a,b,c,he⟩ := h
  intro hd
  have hp : Nat.Prime 7 := by decide
  rcases hp.dvd_mul.mp (hd.trans he) with h|h
  · rcases hp.dvd_mul.mp h with h|h
    · exact (by decide : ¬ 7 ∣ 2) (hp.dvd_of_dvd_pow h)
    · exact (by decide : ¬ 7 ∣ 3) (hp.dvd_of_dvd_pow h)
  · exact (by decide : ¬ 7 ∣ 5) (hp.dvd_of_dvd_pow h)


end MinimalNormalCases

-- With several simple factors, the constituent of one factor has dimension two.

section DimensionDrop

variable {dim : ℕ}

open OMA.S_mo_469940
open Subgroup Module
open scoped commutatorElement

private theorem simple_perfect {D : Type} [Group D] {S : Subgroup D} (hs : IsSimpleGroup S)
    (hna : ¬ ∀ x y : S, x*y = y*x) : ⁅S,S⁆ = S := by
  apply (Subgroup.isSimpleGroup_iff.mp hs).2 _ S.commutator_le_self
    ((normal_subgroupOf_iff_le_normalizer S.commutator_le_self).mpr
      (normalizer_commutator_ge_left S S)) |>.resolve_left
  intro h
  apply hna
  intro a b
  apply Subtype.ext
  have hh := commutator_mem_commutator a.property b.property
  rw [h, mem_bot, commutatorElement_eq_one_iff_mul_comm] at hh
  exact hh

private def stableOn {G : Subgroup (LinD dim)} (S : Subgroup (Proj G)) (W : Submodule ℂ (VecD dim)) :=
  ∀ g : G, qmap G g ∈ S → ∀ v ∈ W, g.val v ∈ W

-- The common kernel of the differences st - ts is invariant under the
-- normalizer. It contains no nonzero vector when the factor is nonabelian.
private theorem factor_moves {G : Subgroup (LinD dim)} {N S : Subgroup (Proj G)}
    (hn : irFamily (lifted N)) (hs : N ≤ normalizer S)
    (ha : ¬ ∀ x y : S, x*y = y*x) {W : Submodule ℂ (VecD dim)} (hw : W ≠ ⊥) :
    ∃ s : G, qmap G s ∈ S ∧ ¬ ∃ c : ℂ, ∀ v ∈ W, s.val v = c • v := by
  classical
  by_contra hex
  have he : ∀ s : G, qmap G s ∈ S → ∃ c : ℂ, ∀ v ∈ W, s.val v = c • v :=
    fun s h => Classical.byContradiction fun h' => hex ⟨s,h,h'⟩
  let M : Submodule ℂ (VecD dim) := {
    carrier := {v | ∀ s t : G, qmap G s ∈ S → qmap G t ∈ S →
      s.val (t.val v) = t.val (s.val v)}
    zero_mem' := by simp
    add_mem' := by
      intro v w hv hw' s t h k
      rw [map_add, map_add, map_add, map_add, hv s t h k, hw' s t h k]
    smul_mem' := by
      intro c v hv s t h k
      rw [map_smul, map_smul, map_smul, map_smul, hv s t h k] }
  have hl : W ≤ M := by
    intro v hv s t h k
    obtain ⟨c,hc⟩ := he s h
    rw [hc _ hv, map_smul]
    obtain ⟨d,hd⟩ := he t k
    rw [hd _ hv, map_smul, hc _ hv, smul_comm]
  have hm : M = ⊤ := by
    apply (hn M _).resolve_left (fun h => hw (eq_bot_iff.mpr (hl.trans h.le)))
    intro g v hv s t h k
    let f (s : G) := g.val⁻¹ * s * g.val
    have hf (a : G) (ha : qmap G a ∈ S) : qmap G (f a) ∈ S := by
      unfold f
      rw [map_mul, map_mul, map_inv]
      have h' : qmap G g.val ∈ N := g.property
      simpa only [inv_inv] using
        (le_normalizer_iff.mp hs _ (N.inv_mem h') _ ha)
    have hg (a : G) (v : (VecD dim)) : a.val (lifted N g v) = lifted N g ((f a).val v) :=
      congrArg (fun r : G => r.val v) (show a*g.val = g.val*f a by unfold f; group)
    rw [hg, hg, hg, hg, hv _ _ (hf s h) (hf t k)]
  apply ha
  intro x y
  let s := repLift x.val
  let t := repLift y.val
  have h : s*t = t*s := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    have hv : v ∈ M := hm.symm ▸ Submodule.mem_top
    exact hv s t (by rw [q_lift]; exact x.property) (by rw [q_lift]; exact y.property)
  apply Subtype.ext
  have hh := congrArg (qmap G) h
  unfold s t at hh
  rw [map_mul, map_mul, q_lift, q_lift] at hh
  exact hh

private theorem shrink [IsAlgClosed ℂ] (a : (LinD dim)) (W : Submodule ℂ (VecD dim)) (hw : W ≠ ⊥)
    (h : ∀ v ∈ W, a v ∈ W) (hn : ¬ ∃ c : ℂ, ∀ v ∈ W, a v = c • v) :
    ∃ L : Submodule ℂ (VecD dim), L ≠ ⊥ ∧ 2 * finrank ℂ L ≤ finrank ℂ W ∧
      ∀ t : (LinD dim), t*a = a*t → (∀ v ∈ W, t v ∈ W) → ∀ v ∈ L, t v ∈ L := by
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hw
  let f : Module.End ℂ W := a.toLinearMap.restrict (p := W) (q := W) h
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue f
  let T : W →ₗ[ℂ] (VecD dim) := a.toLinearMap.domRestrict W - c • W.subtype
  have ht (w : W) : T w = a w.val - c • w.val := rfl
  have hs (t : (LinD dim)) (hcomm : t*a = a*t) (hp : ∀ v ∈ W, t v ∈ W) (w : W) :
      T ⟨t w.val,hp _ w.property⟩ = t (T w) := by
    have hh : t (a w.val) = a (t w.val) := congrArg (fun r : (LinD dim) => r w.val) hcomm
    rw [ht, ht, map_sub, map_smul, hh]
  have he := T.finrank_range_add_finrank_ker
  by_cases hd : 2 * finrank ℂ (LinearMap.range T) ≤ finrank ℂ W
  · refine ⟨LinearMap.range T,?_,hd,?_⟩
    · intro hz
      apply hn
      refine ⟨c,fun v hv => ?_⟩
      have hv' : T ⟨v,hv⟩ = 0 := by rw [LinearMap.range_eq_bot.mp hz]; rfl
      exact sub_eq_zero.mp hv'
    · rintro t hcomm hp _ ⟨w,rfl⟩
      exact ⟨_,hs t hcomm hp w⟩
  · refine ⟨(LinearMap.ker T).map W.subtype,?_,?_,?_⟩
    · obtain ⟨w,hw'⟩ := hc.exists_hasEigenvector
      apply (Submodule.ne_bot_iff _).mpr
      have he' : a w.val = c • w.val := congrArg Subtype.val hw'.apply_eq_smul
      exact ⟨w.val,⟨w,LinearMap.mem_ker.mpr (sub_eq_zero.mpr he'),rfl⟩,
        fun hz => hw'.2 (Subtype.ext hz)⟩
    · rw [Submodule.finrank_map_subtype_eq]
      omega
    · rintro t hcomm hp _ ⟨w,hw',rfl⟩
      refine ⟨⟨t w.val,hp _ w.property⟩,LinearMap.mem_ker.mpr ?_,rfl⟩
      rw [hs t hcomm hp, LinearMap.mem_ker.mp hw', map_zero]

end DimensionDrop

section FactorCount

variable {dim : ℕ}

open OMA.S_mo_469940
open Subgroup Module

-- Each commuting nonabelian factor forces at least a doubling of dimension.
private theorem factors_rank [NeZero dim] [IsAlgClosed ℂ] {G : Subgroup (LinD dim)} [Finite G]
    {N S : Subgroup (Proj G)} {k : ℕ} (hdim : dim < 2 ^ (k+1)) (hm : minNormal N) (hn : irFamily (lifted N))
    (hs : factorOf N S) (hc : centralizer (N : Set (Proj G)) = ⊥) :
    (normalizer (S : Set (Proj G))).index ≤ k := by
  classical
  let := Fintype.ofFinite (conjugates S)
  have aux (I : Finset (conjugates S)) :
      ∃ W : Submodule ℂ (VecD dim), W ≠ ⊥ ∧ 2 ^ I.card * finrank ℂ W ≤ dim ∧
        ∀ T : conjugates S, T ∉ I → stableOn T.val W := by
    induction I using Finset.induction_on with
    | empty =>
      refine ⟨⊤,top_ne_bot,?_,fun _ _ _ _ _ _ => Submodule.mem_top⟩
      simp [finrank_top]
    | @insert A I ha ih =>
      obtain ⟨W,hw,hd,hst⟩ := ih
      have hA := factor_member hm hs A
      have hna := factor_nonab hm hA hc
      obtain ⟨a,ha',hans⟩ := factor_moves hn hA.2.2.1 hna hw
      obtain ⟨L,hl,hb,hp⟩ := shrink a.val W hw (hst A ha a ha') hans
      refine ⟨L,hl,?_,?_⟩
      · rw [Finset.card_insert_of_notMem ha, pow_succ, mul_assoc]
        exact (Nat.mul_le_mul_left _ hb).trans hd
      intro T ht t ht'
      rw [Finset.mem_insert,not_or] at ht
      apply hp t.val _ (hst T ht.2 t ht')
      have hpt := simple_perfect (factor_simple hm hA) hna
      have htc := factors_commute (factor_member hm hs T) hA
        (show T.val ≠ A.val from fun h => ht.1 (Subtype.ext h))
      have h := perfect_lifts (qmap G) (QuotientGroup.mk'_surjective _) (QuotientGroup.ker_mk' _)
        hpt
      exact congrArg Subtype.val (h (show a ∈ A.val.comap (qmap G) from ha') t (htc ht'))
  obtain ⟨W,hw,hd,-⟩ := aux Finset.univ
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hw
  have h1 : 1 ≤ finrank ℂ W := Module.finrank_pos
  have h2 := (Nat.mul_le_mul_left _ h1).trans hd
  rw [mul_one, Finset.card_univ, ← Nat.card_eq_fintype_card, conjugates_card] at h2
  by_contra! hlt
  exact (not_le_of_gt hdim) ((Nat.pow_le_pow_right (by decide : 0 < 2) hlt).trans h2)

end FactorCount

section Constituents

variable {dim : ℕ}

open OMA.S_mo_469940 Subgroup Module
open scoped Pointwise

section
variable {G : Subgroup (LinD dim)} {S : Subgroup (Proj G)} {W : Submodule ℂ (VecD dim)}

private def leastStable (S : Subgroup (Proj G)) (W : Submodule ℂ (VecD dim)) : Prop :=
  W ≠ ⊥ ∧ stableOn S W ∧
  ∀ L : Submodule ℂ (VecD dim), L ≠ ⊥ → stableOn S L → finrank ℂ W ≤ finrank ℂ L

private theorem choose_least [NeZero dim] (S : Subgroup (Proj G)) : ∃ W, leastStable S W := by
  let Q := fun W : Submodule ℂ (VecD dim) => W ≠ ⊥ ∧ stableOn S W
  obtain ⟨W,h⟩ := exists_minimalFor_of_wellFoundedLT Q (fun W => finrank ℂ W)
    ⟨⊤,top_ne_bot,fun _ _ _ _ => Submodule.mem_top⟩
  exact ⟨W,h.1.1,h.1.2,fun _ hl hst => le_of_not_gt (h.not_lt ⟨hl,hst⟩)⟩

private def onSubspace (hw : stableOn S W) : S.comap (qmap G) →* (W ≃ₗ[ℂ] W) where
  toFun a := {
    toFun := fun v => ⟨a.val.val v.val,hw _ a.property _ v.property⟩
    map_add' := fun _ _ => Subtype.ext (map_add a.val.val _ _)
    map_smul' := fun c _ => Subtype.ext (map_smul a.val.val c _)
    invFun := fun v => ⟨a.val.val⁻¹ v.val,hw _ (a⁻¹).property _ v.property⟩
    left_inv := fun v => Subtype.ext (a.val.val.symm_apply_apply v.val)
    right_inv := fun v => Subtype.ext (a.val.val.apply_symm_apply v.val) }
  map_one' := rfl
  map_mul' := fun _ _ => rfl

private theorem least_ir (hw : leastStable S W) : irFamily (onSubspace hw.2.1) := by
  intro L hl
  by_cases he : L = ⊥
  · exact Or.inl he
  right
  have hm : L.map W.subtype ≠ ⊥ := by
    obtain ⟨v,hv,hne⟩ := (Submodule.ne_bot_iff _).mp he
    exact (Submodule.ne_bot_iff _).mpr ⟨v.val,⟨v,hv,rfl⟩,fun h => hne (Subtype.ext h)⟩
  have hs : stableOn S (L.map W.subtype) := by
    rintro g hg _ ⟨v,hv,rfl⟩
    exact ⟨_,hl ⟨g,hg⟩ _ hv,rfl⟩
  have hd := hw.2.2 _ hm hs
  rw [Submodule.finrank_map_subtype_eq] at hd
  exact Submodule.eq_of_le_of_finrank_le le_top (by rw [finrank_top]; exact hd)

-- Lift any endomorphism of the constituent to an operator on the whole
-- space which commutes with the other factors.
private theorem extend_end [IsAlgClosed ℂ] (hw : leastStable S W) {T : Subgroup (Proj G)}
    (hc : ∀ a : S.comap (qmap G), ∀ b : G, qmap G b ∈ T → b.val*a.val.val = a.val.val*b.val)
    (f : Module.End ℂ W) :
    ∃ F : (MatD dim), (∀ v : W, F v.val = (f v).val) ∧
      ∀ b : G, qmap G b ∈ T → ∀ v, F (b.val v) = b.val (F v) := by
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hw.1
  have hf : f ∈ Submodule.span ℂ
      (Set.range fun a => (onSubspace hw.2.1 a).toLinearMap) := by
    rw [ir_span _ (least_ir hw)]
    exact Submodule.mem_top
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,rfl⟩ := h
    exact ⟨a.val.val.toLinearMap, fun _ => rfl, fun b hb v =>
      congrArg (fun m : (LinD dim) => m v) (hc a b hb).symm⟩
  | zero => exact ⟨0,fun _ => rfl,fun b _ _ => (map_zero b.val).symm⟩
  | add _ _ _ _ h k =>
    obtain ⟨X,hx,cx⟩ := h
    obtain ⟨Y,hy,cy⟩ := k
    refine ⟨X+Y, fun v => congrArg₂ (· + ·) (hx v) (hy v),fun b hb v => ?_⟩
    rw [LinearMap.add_apply, LinearMap.add_apply, cx b hb, cy b hb, map_add]
  | smul c _ _ h =>
    obtain ⟨X,hx,cx⟩ := h
    refine ⟨c • X, fun v => congrArg (c • ·) (hx v),fun b hb v => ?_⟩
    rw [LinearMap.smul_apply, LinearMap.smul_apply, cx b hb, map_smul]

private theorem conj_finrank (hw : leastStable S W) (T : conjugates S) (L : Submodule ℂ (VecD dim))
    (hl : L ≠ ⊥) (ht : stableOn T.val L) : finrank ℂ W ≤ finrank ℂ L := by
  obtain ⟨T,g,rfl⟩ := T
  let a := repLift (ConjAct.ofConjAct g)
  have he : qmap G a = ConjAct.ofConjAct g := q_lift _
  let u := a.val.symm
  have hmove : stableOn S (L.map u.toLinearMap) := by
    rintro b hb _ ⟨v,hv,rfl⟩
    have hm : qmap G (a*b*a⁻¹) ∈ (g • S : Subgroup (Proj G)) := by
      rw [map_mul, map_mul, map_inv, he]
      exact Subgroup.smul_mem_pointwise_smul_iff.mpr hb
    refine ⟨_,ht _ hm _ hv,?_⟩
    exact congrArg (fun m : G => m.val v)
      (show a⁻¹ * (a*b*a⁻¹) = b*a⁻¹ by group)
  have hd := hw.2.2 _ (Submodule.map_ne_bot_iff.mpr hl) hmove
  rwa [LinearEquiv.finrank_map_eq] at hd

end

end Constituents

section ConstituentDegree

variable {dim : ℕ}

open OMA.S_mo_469940 Subgroup Module
open scoped DirectSum

private theorem total_degree {I : Type} [Fintype I] (U : I → Submodule ℂ (VecD dim))
    (hu : iSupIndep U) : ∑ i, finrank ℂ (U i) ≤ dim := by
  classical
  have hh : finrank ℂ (⨁ i, U i) ≤ finrank ℂ (VecD dim) :=
    LinearMap.finrank_le_finrank_of_injective hu.dfinsupp_lsum_injective
  rwa [Module.finrank_directSum, vec_dim] at hh

-- A second conjugate forces d² ≤ dim: extend a diagonal endomorphism
-- with d distinct eigenvalues, then count dimensions of its eigenspaces.
private theorem degree_square [IsAlgClosed ℂ] {G : Subgroup (LinD dim)}
    {S : Subgroup (Proj G)} {W : Submodule ℂ (VecD dim)} (hw : leastStable S W) (T : conjugates S)
    (hc : ∀ a : S.comap (qmap G), ∀ b : G, qmap G b ∈ T.val → b.val*a.val.val = a.val.val*b.val) :
    finrank ℂ W * finrank ℂ W ≤ dim := by
  classical
  let d := finrank ℂ W
  let b : Basis (Fin d) ℂ W := Module.finBasis ℂ W
  let c : Fin d → ℂ := fun i => i.val
  have hi : Function.Injective c := fun i j h => Fin.ext (Nat.cast_injective (R := ℂ) h)
  let f : Module.End ℂ W := b.constr ℂ fun i => c i • b i
  obtain ⟨F,hF,hcomm⟩ := extend_end hw hc f
  let U := fun i => Module.End.eigenspace F (c i)
  have hn (i : Fin d) : U i ≠ ⊥ := by
    apply (Submodule.ne_bot_iff _).mpr
    refine ⟨(b i).val, Module.End.mem_eigenspace_iff.mpr ?_,
      fun h => b.ne_zero i (Subtype.ext h)⟩
    rw [hF, show f (b i) = c i • b i from b.constr_basis ℂ _ i]
    rfl
  have ht (i : Fin d) : stableOn T.val (U i) := by
    intro g hg v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    rw [hcomm g hg, hv, map_smul]
  have hdim := total_degree U ((Module.End.eigenspaces_iSupIndep F).comp hi)
  have hsum : ∑ _ : Fin d, d ≤ dim := (Finset.sum_le_sum
    (s := Finset.univ) fun i _ => conj_finrank hw T _ (hn i) (ht i)).trans hdim
  simpa [d] using hsum

private theorem constituent_two [IsAlgClosed ℂ] (hdim : dim ≤ 8) {G : Subgroup (LinD dim)}
    {N S : Subgroup (Proj G)} (hm : minNormal N) (hn : irFamily (lifted N))
    (hs : factorOf N S) (hproper : S < N) (hc : centralizer (N : Set (Proj G)) = ⊥)
    {W : Submodule ℂ (VecD dim)} (hw : leastStable S W) : finrank ℂ W = 2 := by
  have ht : ∃ T : conjugates S, T.val ≠ S := by
    by_contra! h
    exact hproper.not_ge ((factors_generate hm hs).ge.trans (iSup_le fun i => (h i).le))
  obtain ⟨T,ht⟩ := ht
  have hna := factor_nonab hm hs hc
  have hr := simple_perfect (factor_simple hm hs) hna
  have htc := factors_commute (factor_member hm hs T) hs ht
  have h := perfect_lifts (qmap G) (QuotientGroup.mk'_surjective _) (QuotientGroup.ker_mk' _) hr
  have hu := degree_square hw T (fun a b hb => congrArg Subtype.val (h a.property b (htc hb)))
  obtain ⟨a,ha,has⟩ := factor_moves hn hs.2.2.1 hna hw.1
  obtain ⟨L,hl,hb,-⟩ := shrink a.val W hw.1 (hw.2.1 a ha) has
  have : Nontrivial L := Submodule.nontrivial_iff_ne_bot.mpr hl
  have hpos : 0 < finrank ℂ L := Module.finrank_pos
  have h2 : finrank ℂ W < 3 := by
    by_contra! h3
    exact (by decide : ¬ 3*3 ≤ (8 : ℕ)) ((Nat.mul_le_mul h3 h3).trans (hu.trans hdim))
  omega

end ConstituentDegree

section CentralizerAction

variable {dim : ℕ}

open OMA.S_mo_469940 Subgroup Module
open scoped Pointwise commutatorElement

private abbrev CentLift {G : Subgroup (LinD dim)} (S : Subgroup (Proj G)) :=
  (centralizer (S : Set (Proj G))).comap (qmap G)

private abbrev NormLift {G : Subgroup (LinD dim)} (S : Subgroup (Proj G)) :=
  (normalizer (S : Set (Proj G))).comap (qmap G)

section
variable {G : Subgroup (LinD dim)} {N S : Subgroup (Proj G)} {W : (SpaceD dim)}

private theorem cent_comm (hp : ⁅S,S⁆ = S) (a : S.comap (qmap G)) (c : CentLift S) :
    c.val * a.val = a.val * c.val :=
  perfect_lifts (qmap G) (QuotientGroup.mk'_surjective _) (QuotientGroup.ker_mk' _) hp
    a.property _ c.property

private theorem cent_spread (hm : minNormal N) (hn : irFamily (lifted N))
    (hs : factorOf N S) (hp : ⁅S,S⁆ = S) (hw : W ≠ ⊥) (hst : stableOn S W) :
    (⨆ c : CentLift S, imageUnder c.val.val W) = ⊤ := by
  let U := ⨆ c : CentLift S, imageUnder c.val.val W
  let A := S.comap (qmap G)
  let C := CentLift S
  have he : N.comap (qmap G) ≤ C ⊔ A := by
    have hl : N ≤ centralizer (S : Set (Proj G)) ⊔ S := by
      rw [← factors_generate hm hs]
      apply iSup_le
      intro T
      by_cases h : T.val = S
      · exact h.le.trans le_sup_right
      exact (factors_commute (factor_member hm hs T) hs h).trans le_sup_left
    have hq : Function.Surjective (qmap G) := QuotientGroup.mk'_surjective _
    exact (comap_mono hl).trans (comap_sup_eq (qmap G) _ _ hq).ge
  have ha : C ≤ normalizer A := by
    exact ((le_centralizer_iff.mp
      (perfect_lifts (qmap G) (QuotientGroup.mk'_surjective _) (QuotientGroup.ker_mk' _) hp))).trans
        (centralizer_le_normalizer _)
  have hinv (g : N.comap (qmap G)) : U.map (lifted N g).toLinearMap ≤ U := by
    unfold U
    rw [Submodule.map_iSup]
    apply iSup_le
    intro c
    have hg : g.val*c.val ∈ ((C : Set G) * (A : Set G)) := by
      rw [← coe_mul_of_left_le_normalizer_right C A ha]
      exact (C ⊔ A).mul_mem (he g.property) ((show C ≤ C ⊔ A from le_sup_left) c.property)
    obtain ⟨d,hd,a,ha',h⟩ := hg
    rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
    apply (le_iSup (fun c : CentLift S => imageUnder c.val.val W) ⟨d,hd⟩)
    exact ⟨a.val v,hst _ ha' _ hv,congrArg (fun x : G => x.val v) h⟩
  have hl : W ≤ U := by
    have h := le_iSup (fun c : CentLift S => imageUnder c.val.val W) 1
    exact (move_one W).ge.trans h
  exact (hn U (fun g v hv => hinv g ⟨v,hv,rfl⟩)).resolve_left
    (fun h => hw (eq_bot_iff.mpr (hl.trans h.le)))

private theorem constituent_faithful (hm : minNormal N) (hn : irFamily (lifted N))
    (hs : factorOf N S) (hp : ⁅S,S⁆ = S) (hw : leastStable S W) :
    Function.Injective (onSubspace hw.2.1) := by
  intro a b hab
  let K := LinearMap.ker (a.val.val.toLinearMap - b.val.val.toLinearMap)
  have htop : ⊤ ≤ K := by
    rw [← cent_spread hm hn hs hp hw.1 hw.2.1]
    apply iSup_le
    intro c
    rintro _ ⟨v,hv,rfl⟩
    have he : a.val.val v = b.val.val v :=
      congrArg (fun p : W ≃ₗ[ℂ] W => (p ⟨v,hv⟩).val) hab
    change a.val.val (c.val.val v) - b.val.val (c.val.val v) = 0
    exact sub_eq_zero.mpr ((congrArg (fun g : G => g.val v) (cent_comm hp a c).symm).trans
      ((congrArg c.val.val he).trans (congrArg (fun g : G => g.val v) (cent_comm hp b c))))
  apply Subtype.ext
  apply Subtype.ext
  exact LinearEquiv.ext fun v => sub_eq_zero.mp (htop (show v ∈ (⊤ : (SpaceD dim)) from Submodule.mem_top))

end

end CentralizerAction

section Averaging

variable {dim : ℕ}

open OMA.S_mo_469940 Subgroup Module

section
variable {G : Subgroup (LinD dim)} {S : Subgroup (Proj G)} {W : (SpaceD dim)}

private theorem average_proj [Finite G] (hw : leastStable S W) :
    ∃ p : (VecD dim) →ₗ[ℂ] W, p ≠ 0 ∧ ∀ s : S.comap (qmap G), ∀ v,
      p (s.val.val v) = onSubspace hw.2.1 s (p v) := by
  classical
  let A := S.comap (qmap G)
  let := Fintype.ofFinite A
  let R := onSubspace hw.2.1
  obtain ⟨u,hu⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  let f : A → (VecD dim) →ₗ[ℂ] W :=
    fun a => (R a⁻¹).toLinearMap.comp (u.comp a.val.val.toLinearMap)
  let p := ∑ a : A, f a
  have he (v : (VecD dim)) : p v = ∑ a : A, R a⁻¹ (u (a.val.val v)) :=
    LinearMap.sum_apply _ _ _
  refine ⟨p,?_,?_⟩
  · obtain ⟨w,hw',hne⟩ := (Submodule.ne_bot_iff _).mp hw.1
    let y : W := ⟨w,hw'⟩
    have h (a : A) : R a⁻¹ (u (a.val.val w)) = y := by
      have h' : u (a.val.val w) = R a y :=
        congrArg (fun F : Module.End ℂ W => F (R a y)) hu
      rw [h', ← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      rfl
    have hp : p w ≠ 0 := by
      rw [he]
      simp only [h, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
      exact smul_ne_zero (by exact_mod_cast Fintype.card_ne_zero (α := A))
        (fun h => hne (congrArg Subtype.val h))
    exact fun h => hp (congrArg (fun q : (VecD dim) →ₗ[ℂ] W => q w) h)
  · intro s v
    rw [he, he, map_sum]
    apply Fintype.sum_equiv (Equiv.mulRight s)
    intro a
    change R a⁻¹ (u ((a*s).val.val v)) =
      R s (R (a*s)⁻¹ (u ((a*s).val.val v)))
    rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_rev, mul_inv_cancel_left]

private def onFactor (g : NormLift S) (a : S.comap (qmap G)) : S.comap (qmap G) :=
  ⟨g.val * a.val * g.val⁻¹, by
    rw [mem_comap, map_mul, map_mul, map_inv]
    exact (mem_normalizer_iff.mp g.property _).mp a.property⟩

private theorem onFactor_mul (g h : NormLift S) (a : S.comap (qmap G)) :
    onFactor (g*h) a = onFactor g (onFactor h a) := by
  apply Subtype.ext
  change g.val*h.val*a.val*(g.val*h.val)⁻¹ = g.val*(h.val*a.val*h.val⁻¹)*g.val⁻¹
  group

private theorem translated_stable (hw : stableOn S W) (g : NormLift S) :
    stableOn S (imageUnder g.val.val W) := by
  rintro b hb _ ⟨v,hv,rfl⟩
  let a : S.comap (qmap G) := ⟨b,hb⟩
  refine ⟨_,hw _ (onFactor g⁻¹ a).property v hv,?_⟩
  exact congrArg (fun k : G => k.val v) (show g.val*(g.val⁻¹*b*(g.val⁻¹)⁻¹) = b*g.val by group)

private def realizes (hw : stableOn S W) (g : NormLift S) (F : Module.End ℂ W) : Prop :=
  ∀ a : S.comap (qmap G), ∀ v, F (onSubspace hw a v) = onSubspace hw (onFactor g a) (F v)

private theorem factor_implementer [Finite G] {N : Subgroup (Proj G)}
    (hm : minNormal N) (hn : irFamily (lifted N)) (hs : factorOf N S)
    (hp : ⁅S,S⁆ = S) (hw : leastStable S W) (g : NormLift S) :
    ∃ u : W ≃ₗ[ℂ] W, realizes hw.2.1 g u.toLinearMap := by
  classical
  obtain ⟨p,hp',he⟩ := average_proj hw
  let f (c : CentLift S) :=
    p.comp (c.val.val.toLinearMap.comp (g.val.val.toLinearMap.comp W.subtype))
  have hnz : ∃ c, f c ≠ 0 := by
    by_contra! h
    apply hp'
    apply LinearMap.ker_eq_top.mp
    rw [eq_top_iff, ← cent_spread hm hn hs hp
      (show imageUnder g.val.val W ≠ ⊥ from Submodule.map_ne_bot_iff.mpr hw.1)
        (translated_stable hw.2.1 g)]
    apply iSup_le
    intro c
    rintro _ ⟨_,⟨w,hw',rfl⟩,rfl⟩
    exact congrArg (fun z : Module.End ℂ W => z ⟨w,hw'⟩) (h c)
  obtain ⟨c,hc⟩ := hnz
  have hr : realizes hw.2.1 g (f c) := by
    intro a v
    have eq : c.val * (g.val*a.val) = (onFactor g a).val * (c.val*g.val) := by
      rw [← mul_assoc, ← mul_assoc]
      have h : g.val*a.val = (onFactor g a).val*g.val :=
        (inv_mul_cancel_right (g.val*a.val) g.val).symm
      rw [mul_assoc c.val, h, ← mul_assoc, cent_comm hp (onFactor g a)]
    exact (congrArg (fun s : G => p (s.val v.val)) eq).trans (he (onFactor g a) _)
  have hk : LinearMap.ker (f c) = ⊥ := by
    apply (least_ir hw _ _).resolve_right (fun h => hc (LinearMap.ker_eq_top.mp h))
    intro a v hv
    rw [LinearMap.mem_ker, hr, LinearMap.mem_ker.mp hv, map_zero]
  have hi := LinearMap.ker_eq_bot.mp hk
  exact ⟨LinearEquiv.ofBijective (f c) ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩, hr⟩

end

end Averaging

section ComponentAction

variable {dim : ℕ}

open OMA.S_mo_469940 Subgroup Module
open scoped commutatorElement

section
variable {G : Subgroup (LinD dim)} {S : Subgroup (Proj G)} {W : (SpaceD dim)}

private theorem realizes_id (hw : stableOn S W) :
    realizes hw 1 (1 : W ≃ₗ[ℂ] W).toLinearMap := by
  intro a v
  have h : onFactor 1 a = a := Subtype.ext (by simp [onFactor])
  rw [h]
  rfl

private theorem realizes_mul {hw : stableOn S W} {g h : NormLift S} {u v : W ≃ₗ[ℂ] W}
    (hu : realizes hw g u.toLinearMap) (hv : realizes hw h v.toLinearMap) :
    realizes hw (g*h) (u*v).toLinearMap := by
  intro a w
  change u.toLinearMap (v.toLinearMap (onSubspace hw a w)) =
    onSubspace hw (onFactor (g*h) a) (u.toLinearMap (v.toLinearMap w))
  rw [hv, hu, onFactor_mul]

private theorem realizes_inv {hw : stableOn S W} {g : NormLift S} {u : W ≃ₗ[ℂ] W}
    (hu : realizes hw g u.toLinearMap) : realizes hw g⁻¹ (u⁻¹).toLinearMap := by
  intro a v
  apply u.injective
  have he : onFactor g (onFactor g⁻¹ a) = a := by
    rw [← onFactor_mul, mul_inv_cancel]
    exact Subtype.ext (by simp [onFactor])
  change u (u.symm _) = u.toLinearMap (onSubspace hw (onFactor g⁻¹ a) (u.symm v))
  rw [u.apply_symm_apply, hu, he]
  exact congrArg (onSubspace hw a) (u.apply_symm_apply v).symm

-- Realize the projective normalizer on a constituent. The exponent
-- restriction on determinants includes the whole restricted subgroup.
private noncomputable def component (hw : stableOn S W) : Subgroup (W ≃ₗ[ℂ] W) where
  carrier := {u | LinearEquiv.det u ^ Nat.card (S.comap (qmap G)) = 1 ∧
    ∃ g : NormLift S, realizes hw g u.toLinearMap}
  one_mem' := ⟨by rw [map_one,one_pow],1,realizes_id hw⟩
  mul_mem' := by
    rintro u v ⟨hu,g,hg⟩ ⟨hv,h,hh⟩
    exact ⟨by rw [map_mul,mul_pow,hu,hv,one_mul],g*h,realizes_mul hg hh⟩
  inv_mem' := by
    rintro u ⟨hu,g,hg⟩
    exact ⟨by rw [map_inv,inv_pow,hu,inv_one],g⁻¹,realizes_inv hg⟩

private theorem restrict_mem (hw : stableOn S W) (a : S.comap (qmap G)) :
    onSubspace hw a ∈ component hw := by
  let g : NormLift S := ⟨a.val,S.le_normalizer a.property⟩
  refine ⟨?_,g,?_⟩
  · rw [← map_pow, ← map_pow, pow_card_eq_one', map_one, map_one]
  · intro b v
    have h : a*b = onFactor g b * a := by
      apply Subtype.ext
      exact (inv_mul_cancel_right (a.val*b.val) a.val).symm
    change onSubspace hw a (onSubspace hw b v) = onSubspace hw (onFactor g b) (onSubspace hw a v)
    rw [← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply, ← map_mul, ← map_mul, h]

private theorem comp_ir (hw : leastStable S W) : irFamily (component hw.2.1).subtype :=
  fun L h => least_ir hw L (fun a => h ⟨_,restrict_mem hw.2.1 a⟩)

private theorem scaled_realizer [IsAlgClosed ℂ] (hw : leastStable S W) (g : NormLift S)
    {u : W ≃ₗ[ℂ] W} (h : realizes hw.2.1 g u.toLinearMap) :
    ∃ a : component hw.2.1, realizes hw.2.1 g a.val.toLinearMap := by
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hw.1
  have dpos : 0 < finrank ℂ W := Module.finrank_pos
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (LinearEquiv.det u).val⁻¹ dpos
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0,zero_pow dpos.ne'] at hc
    exact inv_ne_zero (LinearEquiv.det u).ne_zero hc.symm
  let w : W ≃ₗ[ℂ] W := DistribMulAction.toLinearEquiv ℂ W (Units.mk0 c hc0) * u
  have he (v : W) : w v = c • u v := rfl
  have hr : realizes hw.2.1 g w.toLinearMap := by
    intro a v
    change c • u.toLinearMap (onSubspace hw.2.1 a v) =
      onSubspace hw.2.1 (onFactor g a) (c • u.toLinearMap v)
    rw [h a v, map_smul]
  have hd : LinearEquiv.det w = 1 := by
    apply Units.ext
    have hh : w.toLinearMap = c • u.toLinearMap := LinearMap.ext he
    rw [LinearEquiv.coe_det, hh, LinearMap.det_smul, hc, ← LinearEquiv.coe_det,
      inv_mul_cancel₀ (LinearEquiv.det u).ne_zero, Units.val_one]
  exact ⟨⟨w, by rw [hd, one_pow],g,hr⟩,hr⟩

private theorem comp_center [IsAlgClosed ℂ] (hw : leastStable S W)
    (a : component hw.2.1) :
    a ∈ center (component hw.2.1) ↔
      ∀ s : S.comap (qmap G), ∀ v, a.val (onSubspace hw.2.1 s v) = onSubspace hw.2.1 s (a.val v) := by
  rw [mem_center_iff]
  constructor
  · intro ha s v
    exact congrArg (fun k : component hw.2.1 => k.val v)
      (ha ⟨_, restrict_mem hw.2.1 s⟩).symm
  · intro ha b
    have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hw.1
    obtain ⟨c,hc⟩ := scalar_of_comm (least_ir hw) a.val.toLinearMap ha
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    change b.val (a.val.toLinearMap v) = a.val.toLinearMap (b.val v)
    rw [hc,hc,map_smul]

private theorem comp_unique [IsAlgClosed ℂ] {hw : leastStable S W}
    {g : NormLift S} {a b : component hw.2.1}
    (ha : realizes hw.2.1 g a.val.toLinearMap) (hb : realizes hw.2.1 g b.val.toLinearMap) :
    QuotientGroup.mk' (center (component hw.2.1)) a =
    QuotientGroup.mk' (center (component hw.2.1)) b := by
  apply QuotientGroup.eq.mpr
  rw [comp_center hw]
  intro s v
  apply a.val.injective
  change a.val (a.val.symm (b.val _)) =
    a.val.toLinearMap (onSubspace hw.2.1 s (a.val.symm (b.val v)))
  rw [a.val.apply_symm_apply, ha]
  change b.val.toLinearMap (onSubspace hw.2.1 s v) =
    onSubspace hw.2.1 (onFactor g s) (a.val (a.val.symm (b.val v)))
  rw [a.val.apply_symm_apply, hb]
  rfl

end

end ComponentAction

section ComponentIndex

variable {dim : ℕ}

open OMA.S_mo_469940 Subgroup Module
open scoped commutatorElement

section
variable {G : Subgroup (LinD dim)} {S : Subgroup (Proj G)} {W : (SpaceD dim)}

private theorem comp_kernel [IsAlgClosed ℂ] (hp : ⁅S,S⁆ = S) (hw : leastStable S W)
    (hinj : Function.Injective (onSubspace hw.2.1)) {g : NormLift S} {a : component hw.2.1}
    (ha : realizes hw.2.1 g a.val.toLinearMap) :
    a ∈ center (component hw.2.1) ↔ g.val ∈ CentLift S := by
  rw [comp_center hw]
  constructor
  · intro he
    have hf (s : S.comap (qmap G)) : onFactor g s = s := by
      apply hinj
      apply LinearEquiv.ext
      intro v
      obtain ⟨v,rfl⟩ := a.val.surjective v
      exact (ha s v).symm.trans (he s v)
    change qmap G g.val ∈ centralizer (S : Set (Proj G))
    intro x hx
    let s : S.comap (qmap G) := ⟨repLift x,(mem_comap.mpr (by rw [q_lift]; exact hx))⟩
    have h : g.val*s.val*g.val⁻¹ = s.val := congrArg Subtype.val (hf s)
    have ht := congrArg (qmap G) h
    rw [map_mul, map_mul, map_inv, show qmap G s.val = x from q_lift _] at ht
    exact (mul_inv_eq_iff_eq_mul.mp ht).symm
  · intro hg s v
    have he : onFactor g s = s :=
      Subtype.ext (mul_inv_eq_iff_eq_mul.mpr (cent_comm hp s ⟨g.val,hg⟩))
    exact (ha s v).trans (by rw [he]; rfl)

private theorem comp_index [Finite G] [IsAlgClosed ℂ] {N : Subgroup (Proj G)}
    (hm : minNormal N) (hn : irFamily (lifted N)) (hs : factorOf N S)
    (hp : ⁅S,S⁆ = S) (hw : leastStable S W) :
    (center (component hw.2.1)).index =
      (centralizer (S : Set (Proj G))).relIndex (normalizer S) := by
  classical
  let A := component hw.2.1
  let q := QuotientGroup.mk' (center A)
  have he (g : NormLift S) : ∃ a : A, realizes hw.2.1 g a.val.toLinearMap := by
    obtain ⟨u,hu⟩ := factor_implementer hm hn hs hp hw g
    exact scaled_realizer hw g hu
  choose r hr using he
  let ρ : NormLift S →* A ⧸ center A := {
    toFun := fun g => q (r g)
    map_one' := (comp_unique (hw := hw) (b := 1) (hr 1) (realizes_id _)).trans (map_one q)
    map_mul' := fun g h => (comp_unique (hw := hw) (b := r g * r h) (hr (g*h))
      (realizes_mul (hr g) (hr h))).trans (map_mul q (r g) (r h)) }
  have hsur : Function.Surjective ρ := by
    intro x
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (center A) x
    obtain ⟨g,hg⟩ := a.property.2
    exact ⟨g,comp_unique (hw := hw) (b := a) (hr g) hg⟩
  have hk : ρ.ker = (CentLift S).subgroupOf (NormLift S) := by
    ext g
    exact (QuotientGroup.eq_one_iff (N := center A) (r g)).trans
      (comp_kernel hp hw (constituent_faithful hm hn hs hp hw) (a := r g) (hr g))
  have hi : ρ.ker.index = (center A).index := by
    rw [index_ker, MonoidHom.range_eq_top.mpr hsur, card_top, index_eq_card]
  rw [← hi,hk]
  change (CentLift S).relIndex (NormLift S) = _
  rw [relIndex_comap, map_comap_eq_self_of_surjective (show Function.Surjective (qmap G)
    from QuotientGroup.mk'_surjective _)]

private theorem comp_center_finite [Finite G] [IsAlgClosed ℂ] (hw : leastStable S W) :
    Finite (center (component hw.2.1)) := by
  classical
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hw.1
  let n := finrank ℂ W * Nat.card (S.comap (qmap G))
  have : NeZero n := ⟨(Nat.mul_pos Module.finrank_pos Nat.card_pos).ne'⟩
  have he (a : center (component hw.2.1)) : ∃ c : ℂ, c ^ n = 1 ∧
      ∀ v : W, a.val.val v = c • v := by
    obtain ⟨c,hc⟩ := scalar_of_comm (least_ir hw) a.val.val.toLinearMap
      ((comp_center hw a.val).mp a.property)
    refine ⟨c,?_,hc⟩
    have hd := congrArg Units.val a.val.property.1
    have h : a.val.val.toLinearMap = c • (LinearMap.id : Module.End ℂ W) := LinearMap.ext hc
    rw [Units.val_pow_eq_pow_val, LinearEquiv.coe_det, h, LinearMap.det_smul,
      LinearMap.det_id, mul_one, ← pow_mul, Units.val_one] at hd
    exact hd
  choose c hc hev using he
  apply Finite.of_injective (fun a => rootsOfUnity.mkOfPowEq (c a) (hc a))
  intro a b h
  have he' : c a = c b := congrArg (fun z : rootsOfUnity n ℂ => z.val.val) h
  apply Subtype.ext
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  rw [hev, hev, he']

end

end ComponentIndex

section ComponentPrimitivity

variable {dim : ℕ}

open OMA.S_mo_469940 Subgroup Module
open scoped commutatorElement

-- An action on two objects that descends through a perfect quotient is trivial.
private theorem two_trivial {J D : Type} [Group J] [Group D] (q : J →* D)
    (hp : ⁅q.range,q.range⁆ = q.range) (π : J →* Equiv.Perm (Fin 2)) (hk : q.ker ≤ π.ker)
    (x : J) : π x = 1 := by
  have he (σ : Equiv.Perm (Fin 2)) : σ⁻¹ = σ := by
    have h : σ ^ Nat.card (Equiv.Perm (Fin 2)) = 1 := pow_card_eq_one'
    rw [perm_card, Nat.card_fin, show Nat.factorial 2 = 2 from rfl, pow_two] at h
    exact inv_eq_of_mul_eq_one_right h
  have hcomm (a b : J) : π a * π b = π b * π a := by
    have hh := he (π b * π a)
    rw [mul_inv_rev,he,he] at hh
    exact hh
  have hl : ⁅(⊤ : Subgroup J),⊤⁆ ≤ π.ker := by
    rw [commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact hcomm a b
  have ht : q x ∈ (π.ker.map q) := by
    apply map_mono (f := q) hl
    rw [Subgroup.map_commutator, ← MonoidHom.range_eq_map, hp]
    exact ⟨x,rfl⟩
  have hs : x ∈ (π.ker.map q).comap q := ht
  rw [comap_map_eq, sup_eq_left.mpr hk] at hs
  exact hs

section
variable {G : Subgroup (LinD dim)} {S : Subgroup (Proj G)} {W : (SpaceD dim)}

private theorem two_action (hw : stableOn S W) (L : Fin 2 → Submodule ℂ W)
    (hi : Function.Injective L)
    (h : ∀ a : S.comap (qmap G), ∀ i, ∃ j, (L i).map (onSubspace hw a).toLinearMap = L j) :
    ∃ π : S.comap (qmap G) →* Equiv.Perm (Fin 2),
      ∀ a i, (L i).map (onSubspace hw a).toLinearMap = L (π a i) := by
  classical
  let A := S.comap (qmap G)
  choose f hf using h
  have h1 (i : Fin 2) : f 1 i = i := by
    apply hi
    rw [← hf,map_one]
    exact Submodule.map_id _
  have hmul (a b : A) (i : Fin 2) : f (a*b) i = f a (f b i) := by
    apply hi
    rw [← hf,← hf a,← hf b,map_mul]
    exact Submodule.map_comp _ _ _
  have hinj (a : A) : Function.Injective (f a) := by
    intro i j he
    calc
      _ = f (a⁻¹*a) i := by rw [inv_mul_cancel,h1]
      _ = f (a⁻¹*a) j := by rw [hmul,hmul,he]
      _ = _ := by rw [inv_mul_cancel,h1]
  let π : A →* Equiv.Perm (Fin 2) := {
    toFun := fun a => Equiv.ofBijective _ ⟨hinj a,Finite.surjective_of_injective (hinj a)⟩
    map_one' := Equiv.ext h1
    map_mul' := fun a b => Equiv.ext (hmul a b) }
  exact ⟨π,hf⟩

private theorem comp_primitive [NeZero dim] [IsAlgClosed ℂ] (hpr : primLinear G)
    (hw : leastStable S W) (hd : finrank ℂ W = 2) (hp : ⁅S,S⁆ = S) :
    ∀ r : ℕ, 1 < r → ¬ ∃ L : Fin r → Submodule ℂ W,
      (∀ i, L i ≠ ⊥) ∧ DirectSum.IsInternal L ∧
        ∀ (a : component hw.2.1) (i : Fin r), ∃ j, (L i).map a.val.toLinearMap = L j := by
  rintro r hr ⟨L,hne,hint,hact⟩
  have hi := hint.submodule_iSupIndep
  have he : r = 2 := by
    choose v hv hv' using fun i => (Submodule.ne_bot_iff _).mp (hne i)
    have h := (hi.linearIndependent L hv hv').fintype_card_le_finrank
    rw [Fintype.card_fin,hd] at h
    omega
  subst r
  have hinj : Function.Injective L := by
    intro i j h
    exact Classical.byContradiction fun hn => hne i ((hi.pairwiseDisjoint hn).eq_bot_of_le h.le)
  let A := S.comap (qmap G)
  let q := (qmap G).comp A.subtype
  have hq : q.range = S := by
    rw [MonoidHom.range_comp, range_subtype]
    exact map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) S
  obtain ⟨π,hπ⟩ := two_action hw.2.1 L hinj
    (fun a i => hact ⟨_,restrict_mem hw.2.1 a⟩ i)
  have hk : q.ker ≤ π.ker := by
    intro a ha
    apply Equiv.ext
    intro i
    apply hinj
    rw [← hπ]
    change qmap G a.val = 1 at ha
    have hz : a.val ∈ center G := (QuotientGroup.eq_one_iff _).mp ha
    obtain ⟨c,hc⟩ := (schur_center (to_ir hpr) a.val).mp hz
    apply Submodule.eq_of_le_of_finrank_le _ (LinearEquiv.finrank_map_eq _ _).ge
    rintro _ ⟨v,hv,rfl⟩
    have h : onSubspace hw.2.1 a v = c • v := Subtype.ext (hc v.val)
    exact h.symm ▸ (L i).smul_mem _ hv
  have ht := two_trivial q (by rw [hq]; exact hp) π hk
  have hfull : L 0 = ⊤ := by
    apply (least_ir hw (L 0) _).resolve_left (hne 0)
    intro a v hv
    have h := hπ a 0
    rw [ht] at h
    exact h.le ⟨v,hv,rfl⟩
  exact hne 1 ((hi.pairwiseDisjoint (by decide : (1 : Fin 2) ≠ 0)).eq_bot_of_le
    (le_top.trans hfull.ge))

end

end ComponentPrimitivity

section ComponentBound

variable {dim : ℕ}

open OMA.S_mo_469940 Subgroup Module

private theorem component_bound [NeZero dim] [IsAlgClosed ℂ] {G : Subgroup (LinD dim)} [Finite G]
    {k : ℕ} (hdim : dim ≤ 8) (hk : dim < 2 ^ (k+1)) (hpr : primLinear G)
    (htwo : ∀ (U : Type) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U],
      finrank ℂ U = 2 → ∀ (A : Subgroup (U ≃ₗ[ℂ] U)) [Finite A], primLinear A →
        (center A).index ≤ 60)
    {N : Subgroup (Proj G)} (hm : minNormal N) (hn : irFamily (lifted N))
    {S : Subgroup (Proj G)} (hlt : S < N) (hnorm : N ≤ normalizer S) (hs : IsSimpleGroup S)
    (hna : ¬ ∀ x y : S, x*y = y*x) : (normalizer (S : Set (Proj G))).index ≤ k ∧
        (centralizer (S : Set (Proj G))).relIndex (normalizer S) ≤ 60 := by
  have hna' : ¬ ∀ x y : N, x*y = y*x := by
    intro he
    apply hna
    intro a b
    exact Subtype.ext (congrArg (fun x : N => x.val)
      (he ⟨a.val,hlt.le a.property⟩ ⟨b.val,hlt.le b.property⟩))
  have hc := perfect_cent (to_ir hpr) hn (perfect_min hm hna')
  have hf : factorOf N S := by
    refine ⟨(Subgroup.isSimpleGroup_iff.mp hs).1,hlt.le,hnorm,fun T ht hl he => ?_⟩
    exact ((Subgroup.isSimpleGroup_iff.mp hs).2 T hl
      ((normal_subgroupOf_iff_le_normalizer hl).mpr (hlt.le.trans he)) |>.resolve_left ht).ge
  refine ⟨factors_rank hk hm hn hf hc,?_⟩
  obtain ⟨W,hw⟩ := choose_least S
  have hd := constituent_two hdim hm hn hf hlt hc hw
  have hp := simple_perfect hs hna
  have he := comp_index hm hn hf hp hw
  let A := component hw.2.1
  have : Finite (center A) := comp_center_finite hw
  have : Finite A := by
    apply Nat.finite_of_card_ne_zero
    rw [← (center A).card_mul_index, he]
    apply Nat.mul_ne_zero Nat.card_pos.ne'
    rw [relIndex, index_eq_card]
    exact Nat.card_pos.ne'
  rw [← he]
  apply htwo W hd A
  refine ⟨?_,comp_primitive hpr hw hd hp⟩
  intro L hL
  exact comp_ir hw L (fun g v hv => hL g ⟨v,hv,rfl⟩)

end ComponentBound

-- The primitive degree-two bound by counting fixed lines.

section OrbitSizes

open MulAction Subgroup

-- The three exceptional orbits on a projective line.
private theorem three_sizes {m a b c : ℕ} (he : a + b + c = m + 2)
    (ha : 3 ≤ a ∧ 2*a ≤ m ∧ a ∣ m)
    (hb : 3 ≤ b ∧ 2*b ≤ m ∧ b ∣ m)
    (hc : 3 ≤ c ∧ 2*c ≤ m ∧ c ∣ m) : m ≤ 60 := by
  have aux {n : ℕ} (h : 3 ≤ n ∧ 2*n ≤ m ∧ n ∣ m) :
      (m = 2*n ∨ m = 3*n ∨ 4*n ≤ m) ∧ (6*n = m+12 → m ≤ 60) := by
    obtain ⟨hn,hd,hdiv⟩ := h
    constructor
    · obtain ⟨k,hk⟩ := hdiv
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with rfl|rfl|rfl|rfl|hk'
      · omega
      · omega
      · left; omega
      · right; left; omega
      · right; right; rw [hk,mul_comm]; exact Nat.mul_le_mul_left n hk'
    · intro eq
      have h12 : n ∣ 12 := by
        rw [show 12 = 6*n - m by omega]
        exact Nat.dvd_sub (dvd_mul_left _ _) hdiv
      have := Nat.le_of_dvd (by decide : 0 < 12) h12
      omega
  have h1 := aux ha
  have h2 := aux hb
  have h3 := aux hc
  omega

private theorem sizes_bound {I : Type} [Fintype I] (m : ℕ) (hm : 1 < m) (n : I → ℕ)
    (h : ∀ i, 3 ≤ n i ∧ 2 * n i ≤ m ∧ n i ∣ m)
    (he : (∑ i, n i) + 2 * (m - 1) = Fintype.card I * m) : m ≤ 60 := by
  have ha : 3 * Fintype.card I ≤ ∑ i, n i := by
    simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => (h i).1)
  have hb : 2 * ∑ i, n i ≤ Fintype.card I * m := by
    rw [Finset.mul_sum]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).2.1)
  have ht : Fintype.card I = 3 := by
    have h4 : Fintype.card I < 4 := by
      by_contra! h4
      have := Nat.mul_le_mul_right m h4
      omega
    rcases (show Fintype.card I = 0 ∨ Fintype.card I = 1 ∨ Fintype.card I = 2 ∨
      Fintype.card I = 3 by omega) with h0|h1|h2|h3
    · rw [h0] at he; omega
    · rw [h1] at he ha; omega
    · rw [h2] at he ha; omega
    · exact h3
  let e : Fin 3 ≃ I := (Fintype.equivFinOfCardEq ht).symm
  rw [← e.sum_comp n, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one, ht] at he
  apply three_sizes (a := n (e 0)) (b := n (e 1)) (c := n (e 2)) _ (h _) (h _) (h _)
  change n (e 0) + (n (e 1) + n (e 2)) + 2 * (m - 1) = 3 * m at he
  omega

private theorem exceptional_count {D Y : Type} [Group D] [Finite D] [MulAction D Y] [Finite Y]
    (hfix : ∀ g : D, g ≠ 1 → Nat.card (fixedBy Y g) = 2) :
    Nat.card Y + 2 * (Nat.card D - 1) =
      Nat.card (Quotient (orbitRel D Y)) * Nat.card D := by
  classical
  let := Fintype.ofFinite D
  have hc := Nat.card_congr (sigmaFixedByEquivOrbitsProdGroup D Y)
  rw [Nat.card_sigma, Nat.card_prod] at hc
  rw [← hc, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : D))]
  have h1 : fixedBy Y (1 : D) = Set.univ := by
    ext y
    change (1 : D) • y = y ↔ _
    simp
  rw [h1, Nat.card_congr (Equiv.Set.univ Y)]
  congr 1
  rw [Finset.sum_congr rfl (g := fun _ => 2) (fun g hg => hfix g (Finset.mem_erase.mp hg).1),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Nat.card_eq_fintype_card, smul_eq_mul, mul_comm]

private theorem sphere_bound {D Y : Type} [Group D] [Finite D] [MulAction D Y] [Finite Y]
    (hfix : ∀ g : D, g ≠ 1 → Nat.card (fixedBy Y g) = 2)
    (hex : ∀ y : Y, ∃ g : D, g ≠ 1 ∧ g • y = y)
    (hmin : ∀ y : Y, 3 ≤ Nat.card (orbit D y)) :
    Nat.card D ≤ 60 := by
  classical
  by_cases hm : 1 < Nat.card D
  · let I := Quotient (orbitRel D Y)
    let := Fintype.ofFinite I
    let n := fun i : I => Nat.card (orbit D i.out)
    apply sizes_bound (Nat.card D) hm n
    · intro i
      have ho : n i * Nat.card (stabilizer D i.out) = Nat.card D := by
        rw [← Nat.card_prod]
        exact Nat.card_congr (orbitProdStabilizerEquivGroup D i.out)
      obtain ⟨g,hg,he⟩ := hex i.out
      have : Nontrivial (stabilizer D i.out) :=
        ⟨⟨⟨g,mem_stabilizer_iff.mpr he⟩,1,fun h => hg (congrArg Subtype.val h)⟩⟩
      exact ⟨hmin i.out, by
        rw [mul_comm]
        exact (Nat.mul_le_mul_left _ (show 2 ≤ Nat.card (stabilizer D i.out) from
          Finite.one_lt_card)).trans ho.le, ⟨_,ho.symm⟩⟩
    · have hh := exceptional_count hfix
      have he := Nat.card_congr (selfEquivSigmaOrbits D Y)
      rw [Nat.card_sigma] at he
      rw [he, Nat.card_eq_fintype_card (α := I)] at hh
      exact hh
  · omega

end OrbitSizes

section InvariantLines

open Module Subgroup

section
variable {U : Type} [AddCommGroup U] [Module ℂ U]

-- If (g-cI)² is zero and g has finite order, then g = cI.
private theorem periodic_scalar (g : U ≃ₗ[ℂ] U) {c : ℂ} {k : ℕ} (hk : 0 < k)
    (hg : g ^ k = 1) (hc : c ^ k = 1) (he : ∀ v, g (g v - c • v) = c • (g v - c • v))
    (v : U) : g v = c • v := by
  have h (n : ℕ) : (g ^ (n+1)) v =
      c ^ (n+1) • v + ((n : ℂ)+1) • c ^ n • (g v - c • v) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' g (n+1),LinearEquiv.mul_apply,ih,map_add,map_smul,map_smul,map_smul,he,
        Nat.cast_succ,pow_succ c (n+1),pow_succ c n]
      module
  have hh := h k
  rw [pow_succ g, hg, one_mul, pow_succ c, hc, one_mul, one_smul, add_smul, one_smul] at hh
  have hz : (k : ℂ) • (g v - c • v) = 0 := by
    have hh' : g v = (k : ℂ) • (g v - c • v) + g v := hh.trans (by abel)
    exact add_right_cancel (hh'.symm.trans (zero_add _).symm)
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (by exact_mod_cast hk.ne'))

private theorem periodic_distinct {g : U ≃ₗ[ℂ] U} (hg : ∃ k : ℕ, 0 < k ∧ g^k = 1)
    (hns : ¬ ∃ c : ℂ, ∀ v, g v = c • v) {c : ℂ}
    (hc : Module.End.HasEigenvalue g.toLinearMap c) :
    LinearMap.ker (g.toLinearMap - c • (LinearMap.id : Module.End ℂ U)) ≠
    LinearMap.range (g.toLinearMap - c • (LinearMap.id : Module.End ℂ U)) := by
  intro he
  obtain ⟨k,hk,hg⟩ := hg
  obtain ⟨w,hw⟩ := hc.exists_hasEigenvector
  have hp (n : ℕ) : (g ^ n) w = c ^ n • w := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' g,LinearEquiv.mul_apply,ih,map_smul,
        show g w = c • w from hw.apply_eq_smul,smul_smul,pow_succ]
  have hec : c ^ k = 1 :=
    smul_left_injective ℂ hw.2 ((hp k).symm.trans (by rw [hg]; exact (one_smul ℂ w).symm))
  apply hns
  refine ⟨c,periodic_scalar g hk hg hec ?_⟩
  intro v
  have h : g v - c • v ∈ LinearMap.ker (g.toLinearMap - c • (LinearMap.id : Module.End ℂ U)) := by
    rw [he]
    exact ⟨v,rfl⟩
  exact sub_eq_zero.mp h

variable [FiniteDimensional ℂ U]

private theorem line_compl (hd : finrank ℂ U = 2) {A B : Submodule ℂ U}
    (ha : finrank ℂ A = 1) (hb : finrank ℂ B = 1) (hne : A ≠ B) : IsCompl A B := by
  rw [Submodule.isCompl_iff_disjoint _ _ (by omega), disjoint_iff]
  by_contra h
  have hi : 1 ≤ finrank ℂ (A ⊓ B : Submodule ℂ U) :=
    Nat.one_le_iff_ne_zero.mpr (fun hz => h (Submodule.finrank_eq_zero.mp hz))
  exact hne ((Submodule.eq_of_le_of_finrank_le inf_le_left (ha.le.trans hi)).symm.trans
    (Submodule.eq_of_le_of_finrank_le inf_le_right (hb.le.trans hi)))

private theorem invariant_line {g : U ≃ₗ[ℂ] U} {K : Submodule ℂ U}
    (h : ∀ v ∈ K, g v ∈ K) : K.map g.toLinearMap = K := by
  apply Submodule.eq_of_le_of_finrank_le _ (LinearEquiv.finrank_map_eq g K).ge
  rintro _ ⟨v,hv,rfl⟩
  exact h _ hv

private theorem line_pair [IsAlgClosed ℂ] (hd : finrank ℂ U = 2) (g : U ≃ₗ[ℂ] U)
    (hg : ∃ k : ℕ, 0 < k ∧ g^k = 1) (hns : ¬ ∃ c : ℂ, ∀ v, g v = c • v) :
    ∃ A B : Submodule ℂ U, A ≠ B ∧ ∀ L : Submodule ℂ U,
      (finrank ℂ L = 1 ∧ L.map g.toLinearMap = L) ↔ L = A ∨ L = B := by
  have : Nontrivial U := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℂ U)
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue g.toLinearMap
  let T : Module.End ℂ U := g.toLinearMap - c • LinearMap.id
  have ht (v : U) : T v = g v - c • v := rfl
  have hk : LinearMap.ker T ≠ ⊥ := by
    obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
    exact (Submodule.ne_bot_iff _).mpr ⟨v, LinearMap.mem_ker.mpr
      (sub_eq_zero.mpr hv.apply_eq_smul), hv.2⟩
  have hr : LinearMap.range T ≠ ⊥ := by
    intro h
    apply hns
    exact ⟨c,fun v => sub_eq_zero.mp (show T v = 0 by rw [LinearMap.range_eq_bot.mp h]; rfl)⟩
  have hdim := T.finrank_range_add_finrank_ker
  have hkp := mt Submodule.finrank_eq_zero.mp hk
  have hrp := mt Submodule.finrank_eq_zero.mp hr
  have hkd : finrank ℂ (LinearMap.ker T) = 1 := by omega
  have hrd : finrank ℂ (LinearMap.range T) = 1 := by omega
  have hcomm (v : U) : T (g v) = g (T v) := by rw [ht,ht,map_sub,map_smul]
  refine ⟨LinearMap.ker T,LinearMap.range T,periodic_distinct hg hns hc,?_⟩
  intro L
  constructor
  · rintro ⟨hl,he⟩
    by_cases hle : L ≤ LinearMap.ker T
    · exact Or.inl (Submodule.eq_of_le_of_finrank_eq hle (hl.trans hkd.symm))
    right
    by_contra hn
    have hdis := (line_compl hd hl hrd hn).disjoint
    apply hle
    intro v hv
    apply LinearMap.mem_ker.mpr
    exact (Submodule.disjoint_def.mp hdis _ (show T v ∈ L from L.sub_mem
      (he.le ⟨v,hv,rfl⟩) (L.smul_mem _ hv)) ⟨v,rfl⟩)
  · rintro (rfl|rfl)
    · refine ⟨hkd,invariant_line ?_⟩
      intro v hv
      rw [LinearMap.mem_ker,hcomm,LinearMap.mem_ker.mp hv,map_zero]
    · refine ⟨hrd,invariant_line ?_⟩
      rintro _ ⟨w,rfl⟩
      exact ⟨g w,hcomm w⟩

end

end InvariantLines

section ExceptionalLines

open Subgroup Module MulAction

section
variable {U : Type} [AddCommGroup U] [Module ℂ U] {A : Subgroup (U ≃ₗ[ℂ] U)}

private def exceptional (A : Subgroup (U ≃ₗ[ℂ] U)) : Set (Submodule ℂ U) :=
  {L | finrank ℂ L = 1 ∧ ∃ g : A, g ∉ center A ∧ L.map g.val.toLinearMap = L}

private def translateLine (g : A) (L : exceptional A) : exceptional A :=
  ⟨L.val.map g.val.toLinearMap, (LinearEquiv.finrank_map_eq _ _).trans L.property.1, by
    obtain ⟨a,ha,hfix⟩ := L.property.2
    refine ⟨g*a*g⁻¹,?_,?_⟩
    · intro h
      have h' := (inferInstance : (center A).Normal).conj_mem _ h g⁻¹
      exact ha (by simpa [mul_assoc] using h')
    · have h : (g*a*g⁻¹).val * g.val = g.val*a.val := by
        rw [coe_mul, coe_inv, coe_mul, inv_mul_cancel_right]
      calc
        _ = L.val.map ((g*a*g⁻¹).val * g.val).toLinearMap :=
          (Submodule.map_comp _ _ _).symm
        _ = L.val.map (g.val*a.val).toLinearMap := by rw [h]
        _ = _ := (Submodule.map_comp _ _ _).trans
          (congrArg (fun W : Submodule ℂ U => W.map g.val.toLinearMap) hfix)⟩

private theorem line_one (Y : exceptional A) : translateLine 1 Y = Y :=
  Subtype.ext (Submodule.map_id _)

private theorem line_mul (g h : A) (Y : exceptional A) :
    translateLine (g*h) Y = translateLine g (translateLine h Y) :=
  Subtype.ext (Submodule.map_comp _ _ _)

private def linePerm (A : Subgroup (U ≃ₗ[ℂ] U)) : A →* Equiv.Perm (exceptional A) where
  toFun g := {
    toFun := translateLine g
    invFun := translateLine g⁻¹
    left_inv := fun Y => by rw [← line_mul,inv_mul_cancel,line_one]
    right_inv := fun Y => by rw [← line_mul,mul_inv_cancel,line_one] }
  map_one' := Equiv.ext line_one
  map_mul' := fun g h => Equiv.ext (line_mul g h)

private theorem small_orbits {D : Type} [Group D] [Finite D] [MulAction D (exceptional A)]
    (q : A →* D) (h : ∀ g : A, ∀ L : exceptional A, q g • L = translateLine g L)
    [FiniteDimensional ℂ U] (hd : finrank ℂ U = 2) (hp : primLinear A)
    (Y : exceptional A) : 3 ≤ Nat.card (orbit D Y) := by
  classical
  have : Finite (orbit D Y) := (Set.finite_range fun g : D => g • Y).to_subtype
  by_contra! h3
  by_cases hle : Nat.card (orbit D Y) ≤ 1
  · have : Subsingleton (orbit D Y) := Finite.card_le_one_iff_subsingleton.mp hle
    have he (g : A) : Y.val.map g.val.toLinearMap ≤ Y.val := by
      have hx : q g • Y = Y := congrArg Subtype.val (Subsingleton.elim
        (⟨q g • Y,mem_orbit _ _⟩ : orbit D Y) ⟨Y,mem_orbit_self _⟩)
      rw [h] at hx
      exact (congrArg Subtype.val hx).le
    have hy := Y.property.1
    rcases hp.1 _ he with hz|ht
    · rw [hz,finrank_bot] at hy
      contradiction
    · rw [ht,finrank_top,hd] at hy
      contradiction
  let := Fintype.ofFinite (orbit D Y)
  have h2 : Fintype.card (orbit D Y) = 2 := by rw [← Nat.card_eq_fintype_card]; omega
  let e : Fin 2 ≃ orbit D Y := (Fintype.equivFinOfCardEq h2).symm
  let L := fun i => (e i).val.val
  have hl (i) : finrank ℂ (L i) = 1 := (e i).val.property.1
  have hne : L 0 ≠ L 1 := fun h => (by decide : (0 : Fin 2) ≠ 1)
    (e.injective (Subtype.ext (Subtype.ext h)))
  apply hp.2 2 (by decide)
  refine ⟨L,?_,?_,?_⟩
  · intro i h0
    have h1 := hl i
    rw [h0,finrank_bot] at h1
    contradiction
  · have hs : (Set.univ : Set (Fin 2)) = {0,1} := by
      ext i
      fin_cases i <;> simp
    exact (DirectSum.isInternal_submodule_iff_isCompl L (by decide : (0 : Fin 2) ≠ 1) hs).mpr
      (line_compl hd (hl _) (hl _) hne)
  · intro g i
    let t : orbit D Y := ⟨q g • (e i).val,mem_orbit_of_mem_orbit _ (e i).property⟩
    refine ⟨e.symm t,?_⟩
    unfold L
    rw [e.apply_symm_apply]
    exact congrArg Subtype.val (h g (e i).val).symm

private theorem exactly_two {D : Type} [Group D] [MulAction D (exceptional A)]
    (q : A →* D) (h : ∀ g : A, ∀ L : exceptional A, q g • L = translateLine g L)
    {g : A} (hg : g ∉ center A) {X Y : Submodule ℂ U} (hne : X ≠ Y)
    (hp : ∀ L : Submodule ℂ U, (finrank ℂ L = 1 ∧ L.map g.val.toLinearMap = L) ↔ L = X ∨ L = Y) :
    Nat.card (fixedBy (exceptional A) (q g)) = 2 := by
  have mk (L) (hl : L = X ∨ L = Y) : ∃ a : fixedBy (exceptional A) (q g), a.val.val = L := by
    obtain ⟨hd,he⟩ := (hp L).mpr hl
    let Z : exceptional A := ⟨L,hd,g,hg,he⟩
    exact ⟨⟨Z,(h g Z).trans (Subtype.ext he)⟩,rfl⟩
  obtain ⟨x,hx⟩ := mk X (.inl rfl)
  obtain ⟨y,hy⟩ := mk Y (.inr rfl)
  apply Nat.card_eq_two_iff.mpr
  refine ⟨x,y,fun he => hne (hx.symm.trans (he.symm ▸ hy)),?_⟩
  ext z
  have hf : translateLine g z.val = z.val := (h g _).symm.trans z.property
  have he := (hp z.val.val).mp ⟨z.val.property.1,congrArg Subtype.val hf⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  exact he.imp (fun e => Subtype.ext (Subtype.ext (e.trans hx.symm)))
    (fun e => Subtype.ext (Subtype.ext (e.trans hy.symm)))

end

end ExceptionalLines

section DegreeTwo

open Module Subgroup MulAction

section
variable {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  {A : Subgroup (U ≃ₗ[ℂ] U)}

omit [FiniteDimensional ℂ U] in
private theorem prim_ir (hp : primLinear A) : irFamily A.subtype := by
  intro W h
  apply hp.1
  rintro g _ ⟨v,hv,rfl⟩
  exact h g v hv

private theorem noncentral_pair [IsAlgClosed ℂ] (hd : finrank ℂ U = 2)
    [Finite A] {g : A} (hg : g ∉ center A) :
    ∃ X Y : Submodule ℂ U, X ≠ Y ∧ ∀ L : Submodule ℂ U,
      (finrank ℂ L = 1 ∧ L.map g.val.toLinearMap = L) ↔ L = X ∨ L = Y := by
  apply line_pair hd
  · exact ⟨Nat.card A,Nat.card_pos,congrArg Subtype.val
      (show g ^ Nat.card A = 1 from pow_card_eq_one')⟩
  · rintro ⟨c,hc⟩
    apply hg
    rw [mem_center_iff]
    intro h
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    change h.val (g.val v) = g.val (h.val v)
    rw [hc,hc,map_smul]

private theorem exceptional_finite [IsAlgClosed ℂ] (hd : finrank ℂ U = 2) [Finite A] :
    Finite (exceptional A) := by
  classical
  choose X Y _ h using fun g : {a : A // a ∉ center A} => noncentral_pair hd g.property
  have hs : exceptional A ⊆ Set.range X ∪ Set.range Y := by
    rintro L ⟨hl,g,hg,he⟩
    let a : {a : A // a ∉ center A} := ⟨g,hg⟩
    exact ((h a L).mp ⟨hl,he⟩).imp (fun e => ⟨a,e.symm⟩) (fun e => ⟨a,e.symm⟩)
  exact ((Set.finite_range X).union (Set.finite_range Y) |>.subset hs).to_subtype

private theorem degree_two [IsAlgClosed ℂ] (hd : finrank ℂ U = 2) [Finite A] (hp : primLinear A) :
    (center A).index ≤ 60 := by
  classical
  have : Nontrivial U := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℂ U)
  let D := A ⧸ center A
  let q : A →* D := QuotientGroup.mk' (center A)
  have hk : center A ≤ (linePerm A).ker := by
    intro g hg
    obtain ⟨c,hc⟩ := scalar_of_comm (prim_ir hp) g.val.toLinearMap
      (fun a v => congrArg (fun t : A => t.val v) ((mem_center_iff.mp hg) a).symm)
    apply Equiv.ext
    intro L
    apply Subtype.ext
    apply invariant_line (K := L.val) (g := g.val)
    intro v hv
    exact (show g.val v = c • v from hc v).symm ▸ L.val.smul_mem c hv
  let ρ : D →* Equiv.Perm (exceptional A) := QuotientGroup.lift _ _ hk
  let : MulAction D (exceptional A) := MulAction.compHom _ ρ
  have he (g : A) (L : exceptional A) : q g • L = translateLine g L := rfl
  have : Finite (exceptional A) := exceptional_finite hd
  apply sphere_bound (D := D) _ _ (small_orbits q he hd hp)
  · intro d hd'
    obtain ⟨g,rfl⟩ := (show Function.Surjective q from QuotientGroup.mk'_surjective _) d
    have hg : g ∉ center A := fun h => hd' ((QuotientGroup.eq_one_iff _).mpr h)
    obtain ⟨X,Y,hne,h⟩ := noncentral_pair hd hg
    exact exactly_two q he hg hne h
  · intro y
    obtain ⟨g,hg,h⟩ := y.property.2
    exact ⟨q g,fun eq => hg ((QuotientGroup.eq_one_iff _).mp eq),
      (he g y).trans (Subtype.ext h)⟩

end

end DegreeTwo

-- Reducible normal restriction. Construct the two finite actions by averaging
-- and using the multiplicity space of an irreducible constituent.

section CosetSummands

open Subgroup Module

section
variable {dim : ℕ} {G : Subgroup (LinD dim)} {W : SpaceD dim}

private theorem orbit_spans (hir : irFamily G.subtype) (hw : W ≠ ⊥) :
    (⨆ g : G, imageUnder g.val W) = ⊤ := by
  let U := ⨆ g : G, imageUnder g.val W
  have hs (g : G) : U.map g.val.toLinearMap ≤ U := by
    unfold U
    rw [Submodule.map_iSup]
    apply iSup_le
    intro a
    exact (move_mul g.val a.val W).ge.trans
      (le_iSup (fun b : G => imageUnder b.val W) (g*a))
  have h := le_iSup (fun b : G => imageUnder b.val W) 1
  have hl : W ≤ U := (move_one W).ge.trans h
  exact (hir U (fun g v hv => hs g ⟨v,hv,rfl⟩)).resolve_left
    (fun hz => hw (eq_bot_iff.mpr (hl.trans hz.le)))

private theorem orbit_separates {T : Type} [AddCommGroup T] [Module ℂ T]
    (hir : irFamily G.subtype) {p : VecD dim →ₗ[ℂ] T} (hp : p ≠ 0)
    (v : VecD dim) (h : ∀ g : G, p (g.val v) = 0) : v = 0 := by
  let K : SpaceD dim := {
    carrier := {w | ∀ g : G, p (g.val w) = 0}
    zero_mem' := by simp
    add_mem' := by
      intro x y hx hy g
      rw [map_add,map_add,hx g,hy g,zero_add]
    smul_mem' := by
      intro c x hx g
      rw [map_smul,map_smul,hx g,smul_zero] }
  have hi : K = ⊥ := by
    apply (hir K (fun g w hw a => hw (a*g))).resolve_right
    intro ht
    apply hp
    apply LinearMap.ext
    intro x
    have hx : x ∈ K := ht.symm ▸ Submodule.mem_top
    exact hx 1
  exact (show v ∈ (⊥ : SpaceD dim) from hi ▸ (show v ∈ K from h))

private theorem no_blocks {I : Type} [Finite I] (hp : primLinear G)
    (L : I → SpaceD dim) (hne : ∀ i, L i ≠ ⊥) (hi : iSupIndep L)
    (ht : iSup L = ⊤) (hs : ∀ g : G, ∀ i, ∃ j, imageUnder g.val (L i) = L j) :
    Subsingleton I := by
  classical
  let := Fintype.ofFinite I
  by_contra! h
  let e := (Fintype.equivFin I).symm
  apply hp.2 (Fintype.card I) (Fintype.one_lt_card_iff_nontrivial.mpr h)
  refine ⟨L ∘ e,fun i => hne _,?_,?_⟩
  · apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (hi.comp e.injective)
    exact (e.surjective.iSup_comp L).trans ht
  · intro g i
    obtain ⟨j,hj⟩ := hs g (e i)
    exact ⟨e.symm j, by simpa only [Function.comp_apply,e.apply_symm_apply] using! hj⟩

-- A nonzero projection whose matrix coefficients vanish off K
-- would give a direct sum indexed by the left cosets of K.
private theorem cosets_collapse [Finite G] (hp : primLinear G) (hw : W ≠ ⊥)
    (K : Subgroup G) {p : VecD dim →ₗ[ℂ] W} (ho : p ≠ 0)
    (hzero : ∀ g : G, g ∉ K → ∀ w : W, p (g.val w.val) = 0) : K = ⊤ := by
  let q : G → G ⧸ K := QuotientGroup.mk
  let L : (G ⧸ K) → SpaceD dim := fun i => ⨆ g : G, ⨆ _ : q g = i, imageUnder g.val W
  have hle (g : G) : imageUnder g.val W ≤ L (q g) :=
    le_iSup_of_le g (le_iSup_of_le rfl le_rfl)
  have hne (i : G ⧸ K) : L i ≠ ⊥ := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective i
    intro h
    apply hw
    exact Submodule.map_eq_bot_iff.mp (eq_bot_iff.mpr ((hle g).trans h.le))
  have htop : iSup L = ⊤ := top_unique ((orbit_spans (to_ir hp) hw).ge.trans
    (iSup_le fun g => (hle g).trans (le_iSup L (q g))))
  have hmove (g : G) (i : G ⧸ K) : imageUnder g.val (L i) ≤ L (g • i) := by
    unfold imageUnder L
    rw [Submodule.map_iSup]
    apply iSup_le
    intro a
    rw [Submodule.map_iSup]
    apply iSup_le
    rintro rfl
    exact (move_mul g.val a.val W).ge.trans (hle (g*a))
  have hm (g : G) (i : G ⧸ K) : imageUnder g.val (L i) = L (g • i) := by
    refine le_antisymm (hmove g i) ?_
    have hh := hmove g⁻¹ (g • i)
    rw [inv_smul_smul] at hh
    have h' := Submodule.map_mono (f := g.val.toLinearMap) hh
    change imageUnder g.val (imageUnder (g⁻¹).val _) ≤ _ at h'
    rw [← move_mul,coe_inv,mul_inv_cancel,move_one] at h'
    exact h'
  have hk (i : G ⧸ K) (g : G) (h : i ≠ q g⁻¹) :
      L i ≤ LinearMap.ker (p.comp g.val.toLinearMap) := by
    apply iSup_le
    intro a
    apply iSup_le
    rintro rfl
    have h' : g*a ∉ K := by
      intro he
      apply h
      symm
      exact QuotientGroup.eq.mpr (by rw [inv_inv]; exact he)
    rintro _ ⟨w,hw',rfl⟩
    exact hzero (g*a) h' ⟨w,hw'⟩
  have hi : iSupIndep L := by
    rw [iSupIndep_def]
    intro i
    apply Submodule.disjoint_def.mpr
    intro v hv hv'
    apply orbit_separates (to_ir hp) ho
    intro g
    by_cases he : i = q g⁻¹
    · have hh : (⨆ j, ⨆ _ : j ≠ i, L j) ≤ LinearMap.ker (p.comp g.val.toLinearMap) :=
        iSup_le fun j => iSup_le fun h => hk j g (he ▸ h)
      exact hh hv'
    · exact hk i g he hv
  have := no_blocks hp L hne hi htop (fun g i => ⟨_,hm g i⟩)
  apply top_unique
  intro g _
  have h := QuotientGroup.eq.mp (show q 1 = q g from Subsingleton.elim _ _)
  simpa using h

end

end CosetSummands

section SimultaneousLifts

open Subgroup Module

section
variable {dim : ℕ} {G : Subgroup (LinD dim)} {N : Subgroup (Proj G)} {W : SpaceD dim}

-- Simultaneous lifts. The second coordinate implements the action of
-- the first coordinate on the irreducible constituent.
private noncomputable def coupled (hw : stableOn N W) :
    Subgroup (NormLift N × component hw) where
  carrier := {x | realizes hw x.1 x.2.val.toLinearMap}
  one_mem' := realizes_id hw
  mul_mem' := fun {_ _} h k => realizes_mul h k
  inv_mem' := fun {_} h => realizes_inv h

private noncomputable def whole (hw : stableOn N W) : coupled hw →* G where
  toFun x := x.val.1.val
  map_one' := rfl
  map_mul' := fun _ _ => rfl

private noncomputable def firstRep (hw : stableOn N W) : coupled hw →* (W ≃ₗ[ℂ] W) where
  toFun x := x.val.2.val
  map_one' := rfl
  map_mul' := fun _ _ => rfl

private theorem coupled_finite [Finite G] [IsAlgClosed ℂ] (hw : leastStable N W) :
    Finite (coupled hw.2.1) := by
  let A := component hw.2.1
  let I := {g : NormLift N // ∃ a : A, realizes hw.2.1 g a.val.toLinearMap}
  choose u hu using fun i : I => i.property
  have hs : Function.Surjective (fun i => QuotientGroup.mk' (center A) (u i)) := by
    intro x
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (center A) x
    obtain ⟨g,hg⟩ := a.property.2
    exact ⟨⟨g,a,hg⟩,comp_unique (hw := hw) (b := a) (hu _) hg⟩
  have : Finite (A ⧸ center A) := Finite.of_surjective _ hs
  have : Finite (center A) := comp_center_finite hw
  have : Finite A := by
    apply Nat.finite_of_card_ne_zero
    rw [← (center A).card_mul_index,index_eq_card]
    exact Nat.mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'
  exact Finite.of_injective _ (coupled hw.2.1).subtype_injective

private theorem whole_surj [Finite G] [IsAlgClosed ℂ] (hp : primLinear G)
    (hn : N.Normal) (hw : leastStable N W) : Function.Surjective (whole hw.2.1) := by
  obtain ⟨p,hp',he⟩ := average_proj hw
  rw [← MonoidHom.range_eq_top]
  apply cosets_collapse hp hw.1 _ hp'
  intro g hg w
  by_contra hne
  let m : NormLift N := ⟨g,by rw [mem_comap, normalizer_eq_top_iff.mpr hn]; exact mem_top _⟩
  let f : Module.End ℂ W := p.comp (g.val.toLinearMap.comp W.subtype)
  have hr : realizes hw.2.1 m f := by
    intro a v
    have hh : g*a.val = (onFactor m a).val*g :=
      (inv_mul_cancel_right (g*a.val) g).symm
    exact (congrArg (fun s : G => p (s.val v.val)) hh).trans (he (onFactor m a) _)
  have hi : LinearMap.ker f = ⊥ := by
    apply (least_ir hw _ _).resolve_right
    · intro ht
      exact hne (congrArg (fun z : Module.End ℂ W => z w) (LinearMap.ker_eq_top.mp ht))
    intro a v hv
    rw [LinearMap.mem_ker,hr,LinearMap.mem_ker.mp hv,map_zero]
  have hf := LinearMap.ker_eq_bot.mp hi
  let u := LinearEquiv.ofBijective f ⟨hf,LinearMap.injective_iff_surjective.mp hf⟩
  obtain ⟨a,ha⟩ := scaled_realizer hw m (u := u) hr
  exact hg ⟨⟨(m,a),ha⟩,rfl⟩

end

end SimultaneousLifts

section MultiplicitySpace

open Subgroup Module
open scoped TensorProduct

section
variable {dim : ℕ} {G : Subgroup (LinD dim)} {N : Subgroup (Proj G)} {W : SpaceD dim}

private def multiplicity (hw : stableOn N W) : Submodule ℂ (W →ₗ[ℂ] VecD dim) where
  carrier := {f | ∀ a : N.comap (qmap G), ∀ v : W, f (onSubspace hw a v) = a.val.val (f v)}
  zero_mem' := by simp
  add_mem' := by
    intro f k hf hk a v
    rw [LinearMap.add_apply,LinearMap.add_apply,hf a,hk a,map_add]
  smul_mem' := by
    intro c f hf a v
    rw [LinearMap.smul_apply,LinearMap.smul_apply,hf a,map_smul]

private def inclCopy (hw : stableOn N W) : multiplicity hw := ⟨W.subtype,fun _ _ => rfl⟩

private theorem copy_nontrivial (hw : leastStable N W) : Nontrivial (multiplicity hw.2.1) := by
  obtain ⟨w,hw',hn⟩ := (Submodule.ne_bot_iff _).mp hw.1
  exact ⟨⟨inclCopy hw.2.1,0,fun h => hn
    (congrArg (fun z : multiplicity hw.2.1 => z.val ⟨w,hw'⟩) h)⟩⟩

private noncomputable def onCopies {hw : stableOn N W} (x : coupled hw) :
    Module.End ℂ (multiplicity hw) where
  toFun t := ⟨(whole hw x).val.toLinearMap.comp
    (t.val.comp (firstRep hw x).symm.toLinearMap), by
      intro a v
      have hr : realizes hw x.val.1⁻¹ (firstRep hw x).symm.toLinearMap :=
        realizes_inv (u := firstRep hw x) x.property
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hr,t.property,
        LinearMap.comp_apply,LinearMap.comp_apply]
      exact congrArg (fun g : G => g.val (t.val ((firstRep hw x).symm v)))
        (show whole hw x * (onFactor x.val.1⁻¹ a).val = a.val * whole hw x by
          change x.val.1.val*(x.val.1.val⁻¹*a.val*(x.val.1.val⁻¹)⁻¹) = a.val*x.val.1.val
          group)⟩
  map_add' := by
    intro s t
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    exact map_add (whole hw x).val _ _
  map_smul' := by
    intro c t
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    exact map_smul (whole hw x).val c _

private theorem copies_apply {hw : stableOn N W} (x : coupled hw) (t : multiplicity hw) (v : W) :
    (onCopies x t).val v = (whole hw x).val (t.val ((firstRep hw x).symm v)) := rfl

private theorem copies_mul {hw : stableOn N W} (x y : coupled hw) (t : multiplicity hw) :
    onCopies (x*y) t = onCopies x (onCopies y t) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  rw [copies_apply,copies_apply,copies_apply,map_mul,map_mul]
  rfl

private theorem copies_one {hw : stableOn N W} (t : multiplicity hw) :
    onCopies 1 t = t := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  rw [copies_apply,map_one,map_one]
  rfl

private noncomputable def secondRep (hw : stableOn N W) :
    coupled hw →* (multiplicity hw ≃ₗ[ℂ] multiplicity hw) where
  toFun x := { onCopies x with
    invFun := onCopies x⁻¹
    left_inv := fun t => by
      change onCopies x⁻¹ (onCopies x t) = t
      rw [← copies_mul,inv_mul_cancel,copies_one]
    right_inv := fun t => by
      change onCopies x (onCopies x⁻¹ t) = t
      rw [← copies_mul,mul_inv_cancel,copies_one] }
  map_one' := LinearEquiv.ext copies_one
  map_mul' := fun x y => LinearEquiv.ext (copies_mul x y)

private noncomputable def evaluation (hw : stableOn N W) :
    W ⊗[ℂ] multiplicity hw →ₗ[ℂ] VecD dim :=
  TensorProduct.lift (multiplicity hw).subtype.flip

private theorem evaluation_pair {hw : stableOn N W} (w : W) (t : multiplicity hw) :
    evaluation hw (w ⊗ₜ[ℂ] t) = t.val w := rfl

private theorem evaluation_equivariance {hw : stableOn N W} (x : coupled hw)
    (w : W) (t : multiplicity hw) :
    evaluation hw ((firstRep hw x w) ⊗ₜ[ℂ] (secondRep hw x t)) =
      (whole hw x).val (evaluation hw (w ⊗ₜ[ℂ] t)) := by
  change (onCopies x t).val (firstRep hw x w) = (whole hw x).val (t.val w)
  rw [copies_apply, LinearEquiv.symm_apply_apply]

private theorem evaluation_onto {hw : stableOn N W} (hir : irFamily G.subtype) (hne : W ≠ ⊥)
    (hs : Function.Surjective (whole hw)) : Function.Surjective (evaluation hw) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← orbit_spans hir hne]
  apply iSup_le
  intro g
  obtain ⟨x,rfl⟩ := hs g
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨_,evaluation_equivariance x ⟨v,hv⟩ (inclCopy hw)⟩

end

end MultiplicitySpace

section Evaluation

open Subgroup Module
open scoped TensorProduct

section
variable {dim : ℕ} {G : Subgroup (LinD dim)} {N : Subgroup (Proj G)} {W : SpaceD dim}

-- Density on W forces the kernel of evaluation to be stable under every
-- endomorphism on the left factor. Rank-one endomorphisms read off the
-- individual coefficients of a tensor.
private theorem kernel_closed [IsAlgClosed ℂ] (hw : leastStable N W)
    (z : W ⊗[ℂ] multiplicity hw.2.1) (hz : evaluation hw.2.1 z = 0)
    (f : Module.End ℂ W) : evaluation hw.2.1 (f.rTensor _ z) = 0 := by
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hw.1
  have hf : f ∈ Submodule.span ℂ (Set.range fun a => (onSubspace hw.2.1 a).toLinearMap) := by
    rw [ir_span _ (least_ir hw)]
    exact Submodule.mem_top
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,rfl⟩ := h
    have he : (evaluation hw.2.1).comp ((onSubspace hw.2.1 a).toLinearMap.rTensor _) =
        a.val.val.toLinearMap.comp (evaluation hw.2.1) := by
      apply TensorProduct.ext'
      intro w t
      exact t.property a w
    change ((evaluation hw.2.1).comp ((onSubspace hw.2.1 a).toLinearMap.rTensor _)) z = 0
    rw [he,LinearMap.comp_apply,hz,map_zero]
  | zero => rw [LinearMap.rTensor_zero,LinearMap.zero_apply,map_zero]
  | add _ _ _ _ h k => rw [LinearMap.rTensor_add,LinearMap.add_apply,map_add,h,k,zero_add]
  | smul c _ _ h => rw [LinearMap.rTensor_smul,LinearMap.smul_apply,map_smul,h,smul_zero]

private theorem read_coeff {hw : stableOn N W} (f : W →ₗ[ℂ] ℂ) (w : W)
    (z : W ⊗[ℂ] multiplicity hw) :
    (TensorProduct.lid ℂ _ (f.rTensor _ z)).val w =
      evaluation hw ((f.smulRight w).rTensor _ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x t =>
    rw [LinearMap.rTensor_tmul,TensorProduct.lid_tmul, LinearMap.rTensor_tmul,
      LinearMap.smulRight_apply, evaluation_pair, map_smul]
    rfl
  | add x y hx hy =>
    rw [map_add,map_add,map_add,map_add, ← hx, ← hy]
    rfl

private theorem evaluation_inj [IsAlgClosed ℂ] (hw : leastStable N W) :
    Function.Injective (evaluation hw.2.1) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  let b := Module.finBasis ℂ W
  apply (TensorProduct.equivFinsuppOfBasisLeft (N := multiplicity hw.2.1) b).injective
  rw [map_zero]
  apply Finsupp.ext
  intro i
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply]
  apply Subtype.ext
  apply LinearMap.ext
  intro w
  exact (read_coeff (b.coord i) w z).trans (kernel_closed hw z hz _)

end

end Evaluation

section TensorSubspaces

open Module
open scoped TensorProduct

section
variable {U W V : Type} [AddCommGroup U] [AddCommGroup W] [AddCommGroup V]
  [Module ℂ U] [Module ℂ W] [Module ℂ V]

private noncomputable def coordSlice (e : U ⊗[ℂ] W ≃ₗ[ℂ] V) (l : W →ₗ[ℂ] ℂ) :
    V →ₗ[ℂ] U := (TensorProduct.rid ℂ U).toLinearMap.comp
      ((l.lTensor U).comp e.symm.toLinearMap)

private theorem slice_eval (e : U ⊗[ℂ] W ≃ₗ[ℂ] V) (l : W →ₗ[ℂ] ℂ) (u : U) (w : W) :
    coordSlice e l (e (u ⊗ₜ[ℂ] w)) = l w • u := by
  change (TensorProduct.rid ℂ U) (l.lTensor U (e.symm (e _))) = _
  rw [e.symm_apply_apply, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]

private theorem slice_separates (e : U ⊗[ℂ] W ≃ₗ[ℂ] V) (v : V)
    (h : ∀ l, coordSlice e l v = 0) : v = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace ℂ W
  apply e.symm.injective
  rw [map_zero]
  apply (TensorProduct.equivFinsuppOfBasisRight (M := U) b).injective
  rw [map_zero]
  apply Finsupp.ext
  intro i
  rw [TensorProduct.equivFinsuppOfBasisRight_apply]
  exact h (b.coord i)

-- One tensor factor L with the full complementary factor W.
private def rect (e : U ⊗[ℂ] W ≃ₗ[ℂ] V) (L : Submodule ℂ U) : Submodule ℂ V :=
  Submodule.span ℂ {v | ∃ u ∈ L, ∃ w : W, e (u ⊗ₜ[ℂ] w) = v}

private theorem rect_mem (e : U ⊗[ℂ] W ≃ₗ[ℂ] V) {L : Submodule ℂ U} {u : U}
    (hu : u ∈ L) (w : W) : e (u ⊗ₜ[ℂ] w) ∈ rect e L :=
  Submodule.subset_span ⟨u,hu,w,rfl⟩

private theorem slice_rect (e : U ⊗[ℂ] W ≃ₗ[ℂ] V) (l : W →ₗ[ℂ] ℂ) (L : Submodule ℂ U) :
    rect e L ≤ L.comap (coordSlice e l) := by
  rw [rect, Submodule.span_le]
  rintro _ ⟨u,hu,w,rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, slice_eval]
  exact L.smul_mem _ hu

private theorem rect_bot [Nontrivial W] (e : U ⊗[ℂ] W ≃ₗ[ℂ] V) {L : Submodule ℂ U}
    (h : rect e L = ⊥) : L = ⊥ := by
  obtain ⟨w,hw⟩ := exists_ne (0 : W)
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ hw
  apply eq_bot_iff.mpr
  intro u hu
  have hv : e (u ⊗ₜ[ℂ] w) = 0 := by
    have h0 := rect_mem e hu w
    rw [h,Submodule.mem_bot] at h0
    exact h0
  have h' := slice_eval e l u w
  rw [hv,map_zero,hl,one_smul] at h'
  exact h'.symm

private theorem rect_top [Nontrivial W] (e : U ⊗[ℂ] W ≃ₗ[ℂ] V) {L : Submodule ℂ U}
    (h : rect e L = ⊤) : L = ⊤ := by
  obtain ⟨w,hw⟩ := exists_ne (0 : W)
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ hw
  apply top_unique
  intro u _
  have hv : coordSlice e l (e (u ⊗ₜ[ℂ] w)) ∈ L :=
    slice_rect e l L (show e (u ⊗ₜ[ℂ] w) ∈ rect e L by rw [h]; exact Submodule.mem_top)
  rwa [slice_eval, hl, one_smul] at hv

private theorem rect_map {e : U ⊗[ℂ] W ≃ₗ[ℂ] V} {a : U ≃ₗ[ℂ] U} {b : W ≃ₗ[ℂ] W} {g : V ≃ₗ[ℂ] V}
    (h : ∀ u w, e (a u ⊗ₜ[ℂ] b w) = g (e (u ⊗ₜ[ℂ] w))) (L : Submodule ℂ U) :
    (rect e L).map g.toLinearMap = rect e (L.map a.toLinearMap) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap,rect,Submodule.span_le]
    rintro _ ⟨u,hu,w,rfl⟩
    change g (e (u ⊗ₜ[ℂ] w)) ∈ rect e (L.map a.toLinearMap)
    rw [← h]
    exact rect_mem e (L := L.map a.toLinearMap) (u := a u) ⟨u,hu,rfl⟩ (b w)
  · unfold rect
    rw [Submodule.span_le]
    rintro _ ⟨_,⟨u,hu,rfl⟩,w,rfl⟩
    obtain ⟨w,rfl⟩ := b.surjective w
    exact ⟨_,rect_mem e hu w,(h u w).symm⟩

private theorem rect_internal {I : Type} [DecidableEq I] (e : U ⊗[ℂ] W ≃ₗ[ℂ] V) {L : I → Submodule ℂ U}
    (h : DirectSum.IsInternal L) : DirectSum.IsInternal (fun i => rect e (L i)) := by
  classical
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · rw [iSupIndep_def]
    intro i
    apply Submodule.disjoint_def.mpr
    intro v hv hv'
    apply slice_separates e
    intro l
    have hx : coordSlice e l v ∈ L i := slice_rect e l _ hv
    have hs : (⨆ j, ⨆ _ : j ≠ i, rect e (L j)) ≤
        (⨆ j, ⨆ _ : j ≠ i, L j).comap (coordSlice e l) :=
      iSup_le fun j => iSup_le fun hij => (slice_rect e l (L j)).trans
        (Submodule.comap_mono (le_iSup_of_le j (le_iSup_of_le hij le_rfl)))
    exact Submodule.disjoint_def.mp
      (iSupIndep_def.mp h.submodule_iSupIndep i) _ hx (hs hv')
  · let M := ⨆ i, rect e (L i)
    have ht (w : W) : ⊤ ≤ M.comap
        (e.toLinearMap.comp ((TensorProduct.mk ℂ U W).flip w)) := by
      rw [← h.submodule_iSup_eq_top]
      apply iSup_le
      intro i u hu
      exact (le_iSup (fun j => rect e (L j)) i) (rect_mem e hu w)
    apply top_unique
    intro v hv
    clear hv
    obtain ⟨x,rfl⟩ := e.surjective v
    change e x ∈ M
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact M.zero_mem
    | tmul u w => exact ht w (show u ∈ (⊤ : Submodule ℂ U) from Submodule.mem_top)
    | add x y hx hy => rw [map_add]; exact M.add_mem hx hy

end

end TensorSubspaces

section TensorFactors

open Module Subgroup
open scoped TensorProduct

section
variable {U W V : Type} [AddCommGroup U] [AddCommGroup W] [AddCommGroup V]
  [Module ℂ U] [Module ℂ W] [Module ℂ V]
  {J : Type} [Group J] {G : Subgroup (V ≃ₗ[ℂ] V)}
  {p : J →* G} {a : J →* (U ≃ₗ[ℂ] U)} {b : J →* (W ≃ₗ[ℂ] W)}
  {e : U ⊗[ℂ] W ≃ₗ[ℂ] V}

private def tensorAction (p : J →* G) (a : J →* (U ≃ₗ[ℂ] U)) (b : J →* (W ≃ₗ[ℂ] W))
    (e : U ⊗[ℂ] W ≃ₗ[ℂ] V) : Prop :=
  ∀ j u w, e (a j u ⊗ₜ[ℂ] b j w) = (p j).val (e (u ⊗ₜ[ℂ] w))

private theorem tensor_flip (h : tensorAction p a b e) :
    tensorAction p b a ((TensorProduct.comm ℂ W U).trans e) := fun j w u => h j u w

private theorem tensor_prim [Nontrivial W] [FiniteDimensional ℂ U] (hp : primLinear G) (hs : Function.Surjective p)
    (h : tensorAction p a b e) : primLinear a.range := by
  constructor
  · intro L hl
    have he (g : G) : (rect e L).map g.val.toLinearMap ≤ rect e L := by
      obtain ⟨j,rfl⟩ := hs g
      have h' := invariant_line (K := L) (g := a j) (fun v hv =>
        hl (a.rangeRestrict j) ⟨v,hv,rfl⟩)
      rw [rect_map (h j),h']
    exact (hp.1 _ he).imp (rect_bot e) (rect_top e)
  · rintro r hr ⟨L,hne,hi,ha⟩
    apply hp.2 r hr
    refine ⟨fun i => rect e (L i),fun i h => hne i (rect_bot e h),rect_internal e hi,?_⟩
    intro g i
    obtain ⟨j,rfl⟩ := hs g
    obtain ⟨k,hk⟩ := ha (a.rangeRestrict j) i
    exact ⟨k,(rect_map (h j) _).trans (congrArg (rect e) hk)⟩

private theorem scalar_central {A : Subgroup (U ≃ₗ[ℂ] U)} {g : A}
    (h : ∃ c : ℂ, ∀ v : U, g.val v = c • v) : g ∈ center A := by
  obtain ⟨c,hc⟩ := h
  rw [mem_center_iff]
  intro a
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  change a.val (g.val v) = g.val (a.val v)
  rw [hc,hc,map_smul]

private theorem scalar_in_prim [IsAlgClosed ℂ] [Nontrivial V] [FiniteDimensional ℂ V]
    (hp : primLinear G) {g : G} (hg : g ∈ center G) : ∃ c : ℂ, ∀ v, g.val v = c • v := by
  apply scalar_of_comm (prim_ir hp) g.val.toLinearMap
  intro a v
  exact congrArg (fun t : G => t.val v) (mem_center_iff.mp hg a).symm

-- A scalar on the product projects to scalars on both factors.
private theorem tensor_center [IsAlgClosed ℂ] [Nontrivial V] [FiniteDimensional ℂ V]
    [Nontrivial W] (hp : primLinear G) (h : tensorAction p a b e) :
    (center G).comap p ≤ (center a.range).comap a.rangeRestrict := by
  intro j hj
  obtain ⟨c,hc⟩ := scalar_in_prim hp (g := p j) hj
  obtain ⟨w,hw⟩ := exists_ne (0 : W)
  have hn : b j w ≠ 0 := (map_ne_zero_iff _ (b j).injective).mpr hw
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ hn
  apply scalar_central (g := a.rangeRestrict j)
  refine ⟨c*l w,fun u => ?_⟩
  have he := congrArg (coordSlice e l) (h j u w)
  rw [slice_eval,hl,one_smul,hc,map_smul,slice_eval,smul_smul] at he
  exact he

private theorem tensor_center_back [IsAlgClosed ℂ] [Nontrivial U] [FiniteDimensional ℂ U]
    [Nontrivial W] [FiniteDimensional ℂ W] (ha : primLinear a.range) (hb : primLinear b.range)
    (h : tensorAction p a b e) :
    (center a.range).comap a.rangeRestrict ⊓
      (center b.range).comap b.rangeRestrict ≤ (center G).comap p := by
  intro j hj
  obtain ⟨c,hc⟩ := scalar_in_prim ha (g := a.rangeRestrict j) hj.1
  obtain ⟨d,hd⟩ := scalar_in_prim hb (g := b.rangeRestrict j) hj.2
  change ∀ u, a j u = c • u at hc
  change ∀ w, b j w = d • w at hd
  apply scalar_central (g := p j)
  refine ⟨c*d, fun v => ?_⟩
  obtain ⟨x,rfl⟩ := e.surjective v
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul u w =>
    rw [← h j u w,hc,hd,TensorProduct.smul_tmul_smul,map_smul]
  | add x y hx hy => rw [map_add,map_add,hx,hy,smul_add]

private theorem tensor_indices [IsAlgClosed ℂ] [Nontrivial V] [FiniteDimensional ℂ V]
    [Nontrivial U] [FiniteDimensional ℂ U] [Nontrivial W] [FiniteDimensional ℂ W]
    (hp : primLinear G) (hs : Function.Surjective p) (h : tensorAction p a b e) :
    (center b.range).index ∣ (center G).index ∧
      (center G).index ≤ (center a.range).index * (center b.range).index := by
  let A := (center a.range).comap a.rangeRestrict
  let B := (center b.range).comap b.rangeRestrict
  have he : (center G).comap p = A ⊓ B :=
    le_antisymm (le_inf (tensor_center hp h) (tensor_center hp (tensor_flip h)))
      (tensor_center_back (tensor_prim hp hs h) (tensor_prim hp hs (tensor_flip h)) h)
  have h1 : A.index = (center a.range).index :=
    index_comap_of_surjective _ a.rangeRestrict_surjective
  have h2 : B.index = (center b.range).index :=
    index_comap_of_surjective _ b.rangeRestrict_surjective
  rw [← index_comap_of_surjective _ hs,he,← h1,← h2]
  exact ⟨index_dvd_of_le inf_le_right,index_inf_le⟩

end

end TensorFactors

section CoordinateTransport

open Module Subgroup
open scoped TensorProduct

section
variable {U W V : Type} [AddCommGroup U] [AddCommGroup W] [AddCommGroup V]
  [Module ℂ U] [Module ℂ W] [Module ℂ V]
  {J : Type} [Group J] {G : Subgroup (V ≃ₗ[ℂ] V)}
  {p : J →* G} {a : J →* (U ≃ₗ[ℂ] U)} {b : J →* (W ≃ₗ[ℂ] W)}
  {e : U ⊗[ℂ] W ≃ₗ[ℂ] V}

private noncomputable def transport (a : J →* (U ≃ₗ[ℂ] U)) {r : ℕ}
    (u : U ≃ₗ[ℂ] VecD r) : J →* LinD r where
  toFun j := (u.symm.trans (a j)).trans u
  map_one' := by
    apply LinearEquiv.ext
    intro x
    rw [map_one]
    exact u.apply_symm_apply x
  map_mul' := by
    intro x y
    apply LinearEquiv.ext
    intro z
    change u (a (x*y) (u.symm z)) = u (a x (u.symm (u (a y (u.symm z)))))
    rw [u.symm_apply_apply,map_mul,LinearEquiv.mul_apply]

private theorem tensor_coordinates {r s : ℕ} (u : U ≃ₗ[ℂ] VecD r) (w : W ≃ₗ[ℂ] VecD s)
    (h : tensorAction p a b e) :
    tensorAction p (transport a u) (transport b w)
      ((TensorProduct.congr u.symm w.symm).trans e) := by
  intro j x y
  change e (TensorProduct.congr u.symm w.symm
    ((u (a j (u.symm x))) ⊗ₜ[ℂ] (w (b j (w.symm y))))) =
    (p j).val (e (TensorProduct.congr u.symm w.symm (x ⊗ₜ[ℂ] y)))
  rw [TensorProduct.congr_tmul,TensorProduct.congr_tmul,u.symm_apply_apply,
    w.symm_apply_apply,h j]

private theorem tensor_images [IsAlgClosed ℂ] [Finite J]
    [FiniteDimensional ℂ V] [Nontrivial V] {d : ℕ} [NeZero d]
    (hp : primLinear G) (hs : Function.Surjective p) (h : tensorAction p a b e)
    (hu : finrank ℂ U = 2) (hw : finrank ℂ W = d) :
    ∃ (A : Subgroup (LinD 2)) (B : Subgroup (LinD d)),
      Finite A ∧ Finite B ∧ primLinear A ∧ primLinear B ∧
      (center B).index ∣ (center G).index ∧
      (center G).index ≤ (center A).index * (center B).index := by
  have : FiniteDimensional ℂ U := .of_finrank_pos (by rw [hu]; decide)
  have : FiniteDimensional ℂ W := .of_finrank_pos (by rw [hw]; exact NeZero.pos d)
  let u := LinearEquiv.ofFinrankEq U (VecD 2) (hu.trans (vec_dim 2).symm)
  let w := LinearEquiv.ofFinrankEq W (VecD d) (hw.trans (vec_dim d).symm)
  have ht := tensor_coordinates u w h
  refine ⟨(transport a u).range,(transport b w).range,?_,?_,
    tensor_prim hp hs ht,tensor_prim hp hs (tensor_flip ht),tensor_indices hp hs ht⟩
  · exact Finite.of_surjective _ (transport a u).rangeRestrict_surjective
  · exact Finite.of_surjective _ (transport b w).rangeRestrict_surjective

end

end CoordinateTransport

section TensorDecomposition

open Module Subgroup
open scoped TensorProduct

private theorem least_large {dim : ℕ}
    {G : Subgroup (LinD dim)} {N : Subgroup (Proj G)} {W : SpaceD dim}
    (hn : N ≠ ⊥) (hw : leastStable N W)
    (hs : Function.Surjective (evaluation hw.2.1)) : 1 < finrank ℂ W := by
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hw.1
  have hd : 0 < finrank ℂ W := Module.finrank_pos
  by_contra! h
  have hr : finrank ℂ W = 1 := by omega
  apply hn
  apply eq_bot_iff.mpr
  intro x hx
  let g : N.comap (qmap G) := ⟨repLift x,mem_comap.mpr (by rw [q_lift]; exact hx)⟩
  have hq : qmap G g.val = x := q_lift _
  let R := onSubspace hw.2.1
  obtain ⟨v,hv⟩ := exists_ne (0 : W)
  have hl := (finrank_eq_one_iff_of_nonzero' v hv).mp hr
  obtain ⟨c,hc⟩ := hl (R g v)
  have he (w : W) : R g w = c • w := by
    obtain ⟨d,rfl⟩ := hl w
    rw [map_smul,← hc,smul_comm]
  have hz : g.val ∈ center G := by
    apply scalar_central
    refine ⟨c,fun y => ?_⟩
    obtain ⟨t,rfl⟩ := hs y
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul w f =>
      rw [evaluation_pair, ← f.property g w]
      change f.val (R g w) = _
      rw [he,map_smul]
    | add a b ha hb => rw [map_add,map_add,ha,hb,smul_add]
  rw [mem_bot,← hq]
  exact (QuotientGroup.eq_one_iff _).mpr hz

private theorem dimensions_split {a b d : ℕ} (hd : d = 2 ∨ d = 4)
    (ha : 1 < a) (hlt : a < 2*d) (he : a*b = 2*d) :
    (a = 2 ∧ b = d) ∨ (b = 2 ∧ a = d) := by
  have hb : 1 < b := by
    by_contra! h
    have := Nat.mul_le_mul_left a h
    omega
  by_cases h2 : a = 2
  · left; rw [h2] at he; omega
  by_cases h2' : b = 2
  · right; rw [h2'] at he; omega
  have := Nat.mul_le_mul (by omega : 3 ≤ a) (by omega : 3 ≤ b)
  omega

private theorem complex_tensor_rank {U V : Type} [AddCommGroup U] [AddCommGroup V]
    [Module ℂ U] [Module ℂ V] {n : ℕ} (e : U ⊗[ℂ] V ≃ₗ[ℂ] VecD n) :
    finrank ℂ U * finrank ℂ V = n := by
  calc
    _ = finrank ℂ (U ⊗[ℂ] V) := Module.finrank_tensorProduct.symm
    _ = n := e.finrank_eq.trans (vec_dim n)

private theorem tensor_split [IsAlgClosed ℂ] {d : ℕ} [NeZero d] [NeZero (2*d)]
    (hd : d = 2 ∨ d = 4) {G : Subgroup (LinD (2*d))} [Finite G] (hp : primLinear G)
    {N : Subgroup (Proj G)} (hm : minNormal N) (hn : ¬ irFamily (lifted N)) :
    ∃ (A : Subgroup (LinD 2)) (B : Subgroup (LinD d)),
      Finite A ∧ Finite B ∧ primLinear A ∧ primLinear B ∧
      (center B).index ∣ (center G).index ∧
      (center G).index ≤ (center A).index * (center B).index := by
  classical
  obtain ⟨W,hw⟩ := choose_least N
  have hlt : finrank ℂ W < 2*d := by
    by_contra! h
    apply hn
    intro L hl
    by_cases he : L = ⊥
    · exact Or.inl he
    right
    have hle := hw.2.2 L he (fun g hg v hv => hl ⟨g,hg⟩ v hv)
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top,vec_dim]
    exact h.trans hle
  have hs := whole_surj hp hm.2.1 hw
  have ho := evaluation_onto (to_ir hp) hw.1 hs
  let e := LinearEquiv.ofBijective _ ⟨evaluation_inj hw,ho⟩
  have ht : tensorAction (whole hw.2.1) (firstRep hw.2.1) (secondRep hw.2.1) e :=
    fun x w t => evaluation_equivariance x w t
  have hi := complex_tensor_rank (U := W) (V := multiplicity hw.2.1) e
  have : Finite (coupled hw.2.1) := coupled_finite hw
  rcases dimensions_split hd (least_large hm.1 hw ho) hlt hi with h|h
  · exact tensor_images hp hs ht h.1 h.2
  · exact tensor_images hp hs (tensor_flip ht) h.1 h.2

end TensorDecomposition

-- Finish the induction in dimensions four and eight.

section FourDimensionalPair

open Subgroup MulAction

-- In dimension four a very small amount of slack is available.
-- Fixing a hyperbolic pair leaves at most three nonzero vectors
-- in its orthogonal complement to permute.
private theorem four_pair {N : Type} [Group N] [Finite N] (B : Pairing N)
    (hcard : Nat.card N = 16) (H : Subgroup (MulAut N))
    (hb : ∀ g : H, ∀ x y, B.b (g.val x) (g.val y) = B.b x y) :
    Nat.card H ≤ 1536 := by
  classical
  obtain ⟨u,v,h⟩ := pair_exists B (by omega)
  let K := stabilizer H (u,v)
  have hfix (g : K) : g.val.val u = u ∧ g.val.val v = v :=
    ⟨congrArg Prod.fst (mem_stabilizer_iff.mp g.property),
      congrArg Prod.snd (mem_stabilizer_iff.mp g.property)⟩
  let Z : Set N := (B.rest u v : Set N) \ {1}
  have hz : Nat.card Z = 3 := by
    rw [Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem (B.rest u v).one_mem,
      ← Nat.card_coe_set_eq]
    change Nat.card (B.rest u v) - 1 = 3
    have := rest_card h
    omega
  have hperm (g : K) (x : N) : g.val.val x ∈ Z ↔ x ∈ Z := by
    have hu := hb g.val x u
    have hv := hb g.val x v
    rw [(hfix g).1] at hu
    rw [(hfix g).2] at hv
    change (B.b (g.val.val x) u = 0 ∧ B.b (g.val.val x) v = 0) ∧ g.val.val x ≠ 1 ↔
      (B.b x u = 0 ∧ B.b x v = 0) ∧ x ≠ 1
    rw [hu,hv,map_ne_one_iff _ g.val.val.injective]
  let p (g : K) := Equiv.Perm.subtypePerm g.val.val.toEquiv (hperm g)
  have hi : Function.Injective p := by
    intro g k he
    have hrest (x : N) (hx : x ∈ B.rest u v) : g.val.val x = k.val.val x := by
      by_cases hx' : x = 1
      · rw [hx',map_one,map_one]
      exact congrArg (fun f : Equiv.Perm Z => (f ⟨x,hx,hx'⟩).val) he
    have ht (a : K) (x : N) :
        a.val.val (pairLift u v (B.b x v) (B.b x u) x) =
        bitLift u (B.b x v) * bitLift v (B.b x u) * a.val.val x := by
      simp only [pairLift,bitLift,map_mul,apply_ite (a.val.val),map_one,(hfix a).1,(hfix a).2]
    apply Subtype.ext
    apply Subtype.ext
    apply MulEquiv.ext
    intro x
    have heq := hrest _ (remainder_mem h x)
    rw [ht,ht] at heq
    exact mul_left_cancel heq
  have hk : Nat.card K ≤ 6 := by
    have h' := Nat.card_le_card_of_injective p hi
    rw [perm_card,hz] at h'
    exact h'
  have hidx : K.index ≤ 256 := by
    have ho : Nat.card (orbit H (u,v)) ≤ Nat.card (N × N) :=
      Nat.card_le_card_of_injective _ Subtype.val_injective
    rw [Nat.card_prod,hcard, Nat.card_coe_set_eq, ← index_stabilizer] at ho
    exact ho
  rw [← K.card_mul_index]
  exact Nat.mul_le_mul hk hidx

end FourDimensionalPair

section FourDimensionalBound

open Module Subgroup

private theorem capacity [IsAlgClosed ℂ] {dim : ℕ} [NeZero dim] {G : Subgroup (LinD dim)}
    (hir : irFamily G.subtype) {N : Subgroup (Proj G)} (hn : irFamily (lifted N))
    (K : Subgroup (Proj G)) [Finite K]
    (h : ∀ g : K, ∀ x : N, x.val*g.val = g.val*x.val) : Nat.card K ≤ dim * dim := by
  have he (g : K) (x : N) : ∃ c : ℂ, ∀ v, liftMat x (liftMat g v) = c • liftMat g (liftMat x v) := by
    apply (peq hir (repLift x.val * repLift g.val) (repLift g.val * repLift x.val)).mp
    rw [map_mul,map_mul,q_lift,q_lift,h g x]
  choose w hw using he
  have hi : Function.Injective w := by
    intro x y h
    apply lift_distinct hir
    exact common_weight_scalar (lift_ir hir hn) _ _ (w x) (hw x) (by rw [h]; exact hw y)
  have hli : LinearIndependent ℂ (fun i : K => (liftMat i).toLinearMap) :=
    weights_li (fun j : N => (liftMat j).conj.toLinearMap) _ w
      (fun i j => conj_weight _ _ _ (hw i j)) (fun _ => lin_nonzero _) hi
  let := Fintype.ofFinite K
  have hc := hli.fintype_card_le_finrank
  rw [← Nat.card_eq_fintype_card, finrank_linearMap, vec_dim] at hc
  exact hc

private theorem ab_four [IsAlgClosed ℂ] {G : Subgroup (LinD 4)} [Finite G]
    (hpr : primLinear G) {N : Subgroup (Proj G)} (hm : minNormal N)
    (hn : irFamily (lifted N)) (hab : ∀ x y : N, x*y = y*x) :
    (center G).index ≤ 51840 := by
  have hir := to_ir hpr
  obtain ⟨B,hB⟩ := ab_pairing (by decide) hir hn hm hab
  have : N.Normal := hm.2.1
  let ρ : Proj G →* MulAut N := MulAut.conjNormal
  have hk : Nat.card ρ.ker ≤ 16 := by
    apply capacity hir hn
    intro g x
    have he : ρ g.val = 1 := g.property
    have : g.val*x.val*g.val⁻¹ = x.val := congrArg (fun f : MulAut N => (f x).val) he
    exact (mul_inv_eq_iff_eq_mul.mp this).symm
  have hr : Nat.card ρ.range ≤ 1536 := by
    apply four_pair B (ab_card hir hn hab)
    rintro ⟨_,g,rfl⟩ x y
    have he (z : N) : proportional (liftMat (ρ g z) * (repLift g).val)
        ((repLift g).val * liftMat z) := by
      apply (peq hir (repLift (ρ g z).val * repLift g) (repLift g * repLift z.val)).mp
      rw [map_mul,map_mul,q_lift,q_lift,q_lift]
      exact inv_mul_cancel_right _ _
    exact preserves_signs (P := fun z : N => liftMat z) (B := B.b) hB (f := ρ g) he x y
  change Nat.card (Proj G) ≤ 51840
  rw [← ρ.ker.card_mul_index, index_ker]
  exact (Nat.mul_le_mul hk hr).trans (by decide)

end FourDimensionalBound

section UpperStep

open Subgroup Module

-- One induction step. The hypotheses on the dimensions are supplied
-- with (d,k) = (2,2) and then (4,3).
private theorem upper_step [IsAlgClosed ℂ] {d k L M : ℕ} [NeZero d] [NeZero (2*d)]
    (hd : d = 2 ∨ d = 4)
    (hsize : 2*d ≤ 8) (hr : 2*d < 2 ^ (k+1)) (hs : 51840 ≤ L)
    (hmul : 60 ^ k * k.factorial ≤ L) (ht : 60*M ≤ L)
    (hsimple : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S],
      (¬ ∀ x y : S, x*y = y*x) → smooth235 (Nat.card S) → Nat.card (MulAut S) ≤ 51840)
    (hlow : ∀ (A : Subgroup (LinD d)) [Finite A], primLinear A →
      smooth235 (center A).index → (center A).index ≤ M)
    {G : Subgroup (LinD (2*d))} [Finite G] (hpr : primLinear G)
    (ho : smooth235 (center G).index)
    (hab : ∀ N : Subgroup (Proj G), minNormal N → irFamily (lifted N) →
      (∀ x y : N, x*y = y*x) → (center G).index ≤ L) :
    (center G).index ≤ L := by
  by_cases h : (center G).index ≤ 1
  · omega
  have : Nontrivial (Proj G) := Finite.one_lt_card_iff_nontrivial.mp (lt_of_not_ge h)
  obtain ⟨N,hm⟩ := some_min (D := Proj G)
  have : N.Normal := hm.2.1
  by_cases hn : irFamily (lifted N)
  · by_cases ha : ∀ x y : N, x*y = y*x
    · exact hab N hm hn ha
    have hc := perfect_cent (to_ir hpr) hn (perfect_min hm ha)
    by_cases hsimpleN : IsSimpleGroup N
    · have hb := hsimple N ha (smooth_dvd ho N.card_subgroup_dvd_card)
      exact (conj_bound hc).trans (hb.trans hs)
    refine (multiple_bound hm hc hsimpleN (k := k) ?_).trans hmul
    intro S hlt hnorm hS hna
    apply component_bound hsize hr hpr _ hm hn hlt hnorm hS hna
    intro U _ _ _ hd A _ hp
    exact degree_two hd hp
  · obtain ⟨A,B,ha,hb,pa,pb,hdiv,hle⟩ := tensor_split hd hpr hm hn
    have hA := degree_two (vec_dim 2) pa
    have hB := hlow B pb (smooth_dvd ho hdiv)
    exact hle.trans ((Nat.mul_le_mul hA hB).trans ht)

end UpperStep

section Conclusion

open OMA.S_mo_469940 Subgroup

-- Possible orders in the three-prime simple group classification.
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S],
    (¬ ∀ x y : S, x * y = y * x) →
    (∃ a b c : ℕ, Nat.card S ∣ 2 ^ a * 3 ^ b * 5 ^ c) →
    Nat.card S = 60 ∨ Nat.card S = 360 ∨ Nat.card S = 25920

-- Automorphism bound for simple groups of those orders.
def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S],
    (Nat.card S = 60 ∨ Nat.card S = 360 ∨ Nat.card S = 25920) →
    Nat.card (MulAut S) ≤ 51840

theorem main : H1 → H2 → type_of% @OMA.S_mo_469940.main := by
  intro h1 h2
  have hs (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
      (hna : ¬ ∀ x y : S, x*y = y*x) (ho : smooth235 (Nat.card S)) :
      Nat.card (MulAut S) ≤ 51840 := h2 S (h1 S hna ho)
  have low (G : Subgroup (LinD 4)) [Finite G] (hp : primLinear G)
      (ho : smooth235 (center G).index) : (center G).index ≤ 51840 := by
    refine upper_step (d := 2) (k := 2) (M := 60) (.inl rfl) (by decide) (by decide) le_rfl
      (by decide) (by decide) hs ?_ hp ho ?_
    · intro A _ ha _
      exact degree_two (vec_dim 2) ha
    · intro N hm hn ha
      exact ab_four hp hm hn ha
  refine ⟨attained, ?_⟩
  rintro _ ⟨G,hg,hpr,⟨a,b,c,he⟩,rfl⟩
  have ho : smooth235 (Nat.card G) := ⟨a,b,c,he.dvd⟩
  refine upper_step (d := 4) (k := 3) (M := 51840) (.inr rfl) (by decide) (by decide)
    (by decide) (by decide) (by decide) hs low hpr
    (smooth_dvd ho (center G).index_dvd_card) ?_
  intro N hm hn ha
  exact ab_upper hpr (smooth_seven ho) hm hn ha

end Conclusion

end OMA.R_mo_469940_R1
