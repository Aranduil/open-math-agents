import OMAReductions.R_oeis_a085495_R1
import Mathlib

/-!
# Reduction to rationally primitive maximal finite groups in ranks 4, 6, 8 and 10

We consider the special-linear order conjecture of Song in OEIS A085495.
To double the order of a finite determinant-one subgroup G it suffices
to find some finite linear group of at least twice its size in the same
dimension. This new comparison group need not contain G.

We induct on dimension, using the odd-dimensional and plane arguments
from the earlier reductions. A proper finite overgroup suffices by index.
For the maximal case we give two constructions.

* For a stable rational subspace, average a projection to construct an
  invariant complement. The group lies in the product of its two
  projection images, so maximality forces equality. Each factor acts
  alone with determinant one. Enlarge the first factor by induction.
* If an irreducible action permutes a system of equal rational blocks,
  the blocks form one orbit. Using transports from that orbit, identify
  each block with a reference block. All component maps then belong to
  the finite group A induced by its stabilizer. Maximality gives the
  entire wreath product, of order t! |A|^t for t blocks. Acting on just
  one block shows that A has determinant one. Enlarge A by induction
  and form the new wreath product.

The two remaining hypotheses concern irreducible actions with no such
rational block system. They still require an order comparison. The proof
uses neither classification tables nor a finiteness bound on all orders.
-/
namespace OMA.R_oeis_a085495_R1_H1_R3
open Matrix OMA.S_oeis_a085495
open OMA.R_oeis_a085495_R1


def H1 : Prop :=
  ∀ V : Type, ∀ [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V],
    Even (Module.finrank ℚ V) → 4 ≤ Module.finrank ℚ V → Module.finrank ℚ V ≤ 6 →
    ∀ G : Subgroup (V ≃ₗ[ℚ] V), Finite G →
    (∀ g ∈ G, LinearEquiv.det g = 1) →
    (∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K) →
    (∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤) →
    (¬ ∃ (t u : ℕ), 2 ≤ t ∧ 0 < u ∧
      ∃ e : V ≃ₗ[ℚ] (Fin t → Fin u → ℚ), ∀ g ∈ G, ∃ σ : Equiv.Perm (Fin t),
        ∀ i, ∃ a : (Fin u → ℚ) ≃ₗ[ℚ] (Fin u → ℚ), ∀ x : V, e (g x) i = a (e x (σ i))) →
    ∃ K : Subgroup (V ≃ₗ[ℚ] V), Finite K ∧ 2 * Nat.card G ≤ Nat.card K

def H2 : Prop :=
  ∀ V : Type, ∀ [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V],
    Even (Module.finrank ℚ V) → 8 ≤ Module.finrank ℚ V → Module.finrank ℚ V ≤ 10 →
    ∀ G : Subgroup (V ≃ₗ[ℚ] V), Finite G →
    (∀ g ∈ G, LinearEquiv.det g = 1) →
    (∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K) →
    (∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤) →
    (¬ ∃ (t u : ℕ), 2 ≤ t ∧ 0 < u ∧
      ∃ e : V ≃ₗ[ℚ] (Fin t → Fin u → ℚ), ∀ g ∈ G, ∃ σ : Equiv.Perm (Fin t),
        ∀ i, ∃ a : (Fin u → ℚ) ≃ₗ[ℚ] (Fin u → ℚ), ∀ x : V, e (g x) i = a (e x (σ i))) →
    ∃ K : Subgroup (V ≃ₗ[ℚ] V), Finite K ∧ 2 * Nat.card G ≤ Nat.card K

-- Credit: @nixhound for the plane argument and @notswizz for the order comparison.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2607008ea4c5c0fc1a0a86f1c1205dac8ed08fe2/reductions/oeis-a085495.R2.lean#L24-L235 (via LTS Wiki)
lemma plane_involution (H : Subgroup (SpecialLinearGroup (Fin 2) ℚ)) [Finite H] :
    ∃ r : GL (Fin 2) ℚ, r*r=1 ∧ GeneralLinearGroup.det r = -1 ∧
      ∀ x : H, ∃ y : H, r * SpecialLinearGroup.toGL x.val = SpecialLinearGroup.toGL y.val * r := by
  classical
  let _ := Fintype.ofFinite H
  let mat (x : H) : Matrix (Fin 2) (Fin 2) ℚ := x.val.val
  have mat_mul (x y : H) : mat (x*y)=mat x * mat y := rfl
  have mat_one : mat 1=1 := rfl
  have mat_inv (x : H) : mat x⁻¹ = (mat x).adjugate := rfl
  let gram := ∑ x : H, (mat x).transpose * mat x
  have invariant (h : H) : (mat h).transpose * gram * mat h = gram := by
    dsimp only [gram]
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun x => by
      simp [mat_mul,Matrix.transpose_mul,mul_assoc])
  have sym : gram 1 0 = gram 0 1 := by
    have e : gram.transpose = gram := by simp [gram,Matrix.transpose_sum,Matrix.transpose_mul]
    exact congrArg (fun m : Matrix (Fin 2) (Fin 2) ℚ => m 0 1) e
  have pos : 0 < gram 0 0 := by
    simp only [gram,Matrix.sum_apply,Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply]
    apply Finset.sum_pos'
    · intro x _
      exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    · refine ⟨1,Finset.mem_univ _, ?_⟩
      norm_num [mat_one, Matrix.one_apply]
  let z := 2*gram 0 1/gram 0 0
  let R : Matrix (Fin 2) (Fin 2) ℚ := !![1,z;0,-1]
  have square : R*R=1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R,Matrix.mul_apply,Fin.sum_univ_two]
  let r : GL (Fin 2) ℚ := ⟨R,R,square,square⟩
  have rr : r*r=1 := Units.ext square
  refine ⟨r,rr, ?_, ?_⟩
  · apply Units.ext
    change R.det = -1
    norm_num [R,Matrix.det_fin_two]
  · intro h
    refine ⟨h⁻¹, ?_⟩
    apply mul_right_cancel (b := r)
    rw [mul_assoc (SpecialLinearGroup.toGL _),rr,mul_one]
    have cancel : mat h * mat h⁻¹ = 1 := by rw [←mat_mul,mul_inv_cancel,mat_one]
    have comm : (mat h).transpose * gram = gram * mat h⁻¹ := by
      have e := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℚ => m * mat h⁻¹) (invariant h)
      simpa only [mul_assoc,cancel,mul_one] using e
    have eq := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℚ => m 0 0) comm
    simp [mat_inv,Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,sym] at eq
    have entry : mat h 1 1 = mat h 0 0 + z*mat h 1 0 := by
      dsimp [z]
      field_simp [pos.ne']
      linarith
    apply Units.ext
    change R * mat h * R = mat h⁻¹
    rw [mat_inv,Matrix.adjugate_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R,Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecMul,dotProduct,entry] <;> ring

lemma extension {U V : Type*} [Group U] [Group V] [Finite U] (f : U →* V)
    (inj : Function.Injective f) (r : V) (square : r*r=1)
    (out : r ∉ f.range) (normalizes : ∀ x, ∃ y, r*f x=f y*r) :
    ∃ K : Subgroup V, Finite K ∧ Nat.card K = 2*Nat.card U := by
  classical
  have invr : r⁻¹ = r := inv_eq_of_mul_eq_one_right square
  let K : Subgroup V := {
    carrier := {z | ∃ u, z=f u ∨ z=f u*r}
    one_mem' := ⟨1,Or.inl f.map_one.symm⟩
    mul_mem' := by
      rintro _ _ ⟨i,hi|hi⟩ ⟨j,hj|hj⟩ <;> subst_vars
      · exact ⟨i*j,Or.inl (map_mul ..).symm⟩
      · exact ⟨i*j,Or.inr (by rw [map_mul,mul_assoc])⟩
      · obtain ⟨t,ht⟩ := normalizes j
        exact ⟨i*t, Or.inr (by rw [mul_assoc,ht,map_mul,mul_assoc])⟩
      · obtain ⟨t,ht⟩ := normalizes j
        exact ⟨i*t, Or.inl (by rw [←mul_assoc (f i*r),mul_assoc (f i) r,ht,
          ←mul_assoc (f i),mul_assoc _ r,square,mul_one,map_mul])⟩
    inv_mem' := by
      rintro _ ⟨i,hi|hi⟩ <;> subst_vars
      · exact ⟨i⁻¹,Or.inl (map_inv ..).symm⟩
      · obtain ⟨t,ht⟩ := normalizes i⁻¹
        exact ⟨t,Or.inr (by rw [_root_.mul_inv_rev,invr,← map_inv,ht])⟩ }
  let e : U ⊕ U → K := Sum.elim (fun h => ⟨f h,h,Or.inl rfl⟩)
    (fun h => ⟨f h*r,h,Or.inr rfl⟩)
  have different (i j : U) : f i ≠ f j*r := by
    intro eq
    apply out
    refine ⟨j⁻¹*i, ?_⟩
    rw [map_mul,map_inv,eq,inv_mul_cancel_left]
  have bij : Function.Bijective e := by
    constructor
    · intro a b eq
      have h := congrArg Subtype.val eq
      cases a with
      | inl a =>
        cases b with
        | inl b => exact congrArg Sum.inl (inj h)
        | inr b => exact False.elim (different a b h)
      | inr a =>
        cases b with
        | inl b => exact False.elim (different b a h.symm)
        | inr b => exact congrArg Sum.inr (inj (mul_right_cancel h))
    · rintro ⟨v,u,hu|hu⟩
      · exact ⟨Sum.inl u,Subtype.ext hu.symm⟩
      · exact ⟨Sum.inr u,Subtype.ext hu.symm⟩
  let equiv := Equiv.ofBijective e bij
  refine ⟨K,Finite.of_equiv _ equiv, ?_⟩
  rw [←Nat.card_congr equiv,Nat.card_sum]
  omega

variable {n : ℕ}
lemma doubled_by_involution (H : Subgroup (SpecialLinearGroup (Fin n) ℚ)) [Finite H]
    (witness : ∃ r : GL (Fin n) ℚ, r*r=1 ∧ GeneralLinearGroup.det r = -1 ∧
      ∀ x : H, ∃ y : H, r * SpecialLinearGroup.toGL x.val = SpecialLinearGroup.toGL y.val * r) : ∃ K : Subgroup (GL (Fin n) ℚ), Finite K ∧ 2 * Nat.card H ≤ Nat.card K := by
  obtain ⟨r,rr,det,act⟩ := witness
  let f := SpecialLinearGroup.toGL.comp H.subtype
  have inj : Function.Injective f := SpecialLinearGroup.toGL_injective.comp Subtype.val_injective
  have out : r ∉ f.range := by
    rintro ⟨h,rfl⟩
    have e : GeneralLinearGroup.det (f h) = 1 := by ext; simp [f]
    rw [e] at det
    exact (by decide : (1:ℚˣ) ≠ -1) det
  obtain ⟨K,hK,eq⟩ := extension f inj r rr out act
  exact ⟨K,hK,eq.ge⟩

lemma compare_orders (cover : ∀ H : Subgroup (SpecialLinearGroup (Fin n) ℚ), Finite H →
    ∃ K : Subgroup (GL (Fin n) ℚ), Finite K ∧ 2 * Nat.card H ≤ Nat.card K) :
    2 * maxSL n = maxGL n := by
  set A := {k | ∃ H : Subgroup (GL (Fin n) ℚ), Finite H ∧ Nat.card H = k} with hAdef
  set B := {k | ∃ H : Subgroup (SpecialLinearGroup (Fin n) ℚ), Finite H ∧ Nat.card H = k}
    with hBdef
  have hBA : ∀ k ∈ B, ∃ a ∈ A, 2*k ≤ a := by
    rintro _ ⟨H,hH,rfl⟩
    obtain ⟨K,hK,le⟩ := cover H hH
    exact ⟨_,⟨K,hK,rfl⟩,le⟩
  have hAB : ∀ k ∈ A, ∃ j ∈ B, k ≤ 2 * j := by
    rintro _ ⟨H, hH, rfl⟩
    obtain ⟨K, hK, hle⟩ := halve H
    exact ⟨_, ⟨K, hK, rfl⟩, hle⟩
  have hA1 : A.Nonempty := ⟨1, ⊥, inferInstance, Subgroup.card_bot⟩
  have hB1 : B.Nonempty := ⟨1, ⊥, inferInstance, Subgroup.card_bot⟩
  show 2 * sSup B = sSup A
  by_cases hBb : BddAbove B
  · obtain ⟨b, hb⟩ := hBb
    have hAb : BddAbove A := by
      refine ⟨2 * b, fun k hk => ?_⟩
      obtain ⟨j, hj, hkj⟩ := hAB k hk
      exact hkj.trans (Nat.mul_le_mul_left 2 (hb hj))
    have hBb' : BddAbove B := ⟨b, hb⟩
    apply le_antisymm
    · obtain ⟨a,ha,le⟩ := hBA _ (Nat.sSup_mem hB1 hBb')
      exact le.trans (le_csSup hAb ha)
    · obtain ⟨j, hj, hkj⟩ := hAB _ (Nat.sSup_mem hA1 hAb)
      exact hkj.trans (Nat.mul_le_mul_left 2 (le_csSup hBb' hj))
  · have hAb : ¬ BddAbove A := by
      rintro ⟨a, ha⟩
      apply hBb
      refine ⟨a,fun k hk => ?_⟩
      obtain ⟨j,hj,le⟩ := hBA k hk
      exact (show k ≤ 2*k by omega).trans (le.trans (ha hj))
    rw [csSup_of_not_bddAbove hBb, csSup_of_not_bddAbove hAb, csSup_empty]
    simp

-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1882e16f728928488d86eba273eea07fcd1267ea/reductions/oeis-a085495.R1.H1.R2.lean#L9-L20
private theorem proper_double {G : Type*} [Group G] {H K : Subgroup G}
    [Finite K] (h : H < K) : 2 * Nat.card H ≤ Nat.card K := by
  have lt : Nat.card H < Nat.card K := by
    change Nat.card ↥(H : Set G) < Nat.card ↥(K : Set G)
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_lt_ncard (show (H : Set G) ⊂ (K : Set G) from h) (Set.toFinite _)
  obtain ⟨j, hj⟩ := Subgroup.card_dvd_of_le h.le
  have two : 2 ≤ j := by
    by_contra! lesser
    interval_cases j <;> simp_all
  rw [hj, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ two


variable {V W U : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup U] [Module ℚ U]

theorem invariant_complement (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (P : Submodule ℚ V)
    (hP : ∀ g ∈ G, ∀ x ∈ P, g x ∈ P) :
    ∃ Q : Submodule ℚ V, IsCompl P Q ∧ ∀ g ∈ G, ∀ x ∈ Q, g x ∈ Q := by
  classical
  let _ := Fintype.ofFinite G
  obtain ⟨W,hW⟩ := P.exists_isCompl
  let p := P.projection W hW
  let f (g : G) : V →ₗ[ℚ] V := g.val.symm.toLinearMap.comp (p.comp g.val.toLinearMap)
  have hf (g : G) (x : V) : f g x = g.val.symm (p (g.val x)) := rfl
  have land (g : G) (x : V) : f g x ∈ P := by
    exact hP (g.val⁻¹) (G.inv_mem g.property) _ ((P.projectionOnto W hW) (g.val x)).property
  let A : V →ₗ[ℚ] V := (Fintype.card G : ℚ)⁻¹ • (∑ g : G, f g)
  have ha (x : V) : A x = (Fintype.card G : ℚ)⁻¹ • ∑ g : G, f g x := by
    simp [A,LinearMap.sum_apply]
  have ran (x) : A x ∈ P := by rw [ha];exact P.smul_mem _ (P.sum_mem fun i _ => land i x)
  let B : V →ₗ[ℚ] P := A.codRestrict P ran
  have fixed (x : P) : B x = x := by
    have h (g : G) : f g x = x := by
      rw [hf]
      have hx := hP g.val g.property x x.property
      have he : p (g.val x) = g.val x := Submodule.projection_apply_left hW ⟨_,hx⟩
      rw [he,LinearEquiv.symm_apply_apply]
    apply Subtype.ext
    change A x = x.val
    rw [ha]
    simp only [h,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℚ]
    exact inv_smul_smul₀ (by positivity) _
  refine ⟨B.ker,LinearMap.isCompl_of_proj fixed,?_⟩
  intro g hg x hx
  let t : G := ⟨g,hg⟩
  have sum : (∑ u : G, f u (g x)) = ∑ v : G, g (f v x) := by
    apply Fintype.sum_equiv (Equiv.mulRight t)
    intro u
    change f u (g x) = g (f (u*t) x)
    rw [hf,hf]
    change _ = g (g.symm (u.val.symm (p (u.val (g x)))))
    rw [LinearEquiv.apply_symm_apply]
  have eq : A (g x) = g (A x) := by rw [ha,ha,sum,map_smul,map_sum]
  have hz : A x = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx : B x = 0)
  exact LinearMap.mem_ker.mpr (Subtype.ext (show A (g x) = 0 by rw [eq,hz,map_zero]))

theorem restrict_group (G : Subgroup (V ≃ₗ[ℚ] V)) (P : Submodule ℚ V)
    (hP : ∀ g ∈ G, ∀ x ∈ P, g x ∈ P) :
    ∃ f : G →* (P ≃ₗ[ℚ] P), ∀ g : G, ∀ x : P, (f g x : V) = g.val x := by
  have hs (g : G) : P.map g.val.toLinearMap = P := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hP _ g.property _ hx
    · intro hy
      exact ⟨g.val.symm y,hP _ (G.inv_mem g.property) _ hy,g.val.apply_symm_apply y⟩
  refine ⟨{ toFun := fun g => g.val.ofSubmodules P P (hs g)
            map_one' := ?_
            map_mul' := ?_ },fun _ _ => rfl⟩
  · ext x; rfl
  · intro g h;ext x;rfl


theorem blocks (e : (U × W) ≃ₗ[ℚ] V)
    (A : Subgroup (U ≃ₗ[ℚ] U)) (B : Subgroup (W ≃ₗ[ℚ] W)) [Finite A] [Finite B] :
    ∃ K : Subgroup (V ≃ₗ[ℚ] V), Finite K ∧ Nat.card K = Nat.card A * Nat.card B ∧
      ∀ a ∈ A, ∀ b ∈ B, e.symm.trans ((a.prodCongr b).trans e) ∈ K := by
  let f : A × B →* (V ≃ₗ[ℚ] V) :=
    { toFun := fun p => e.symm.trans ((p.1.val.prodCongr p.2.val).trans e)
      map_one' := by
        ext x
        exact e.apply_symm_apply x
      map_mul' := by
        rintro ⟨a,b⟩ ⟨c,d⟩
        ext x
        simp only [LinearEquiv.mul_apply,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
        rfl }
  have inj : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    have he' (x : U) (y : W) : (a.val x,b.val y) = (c.val x,d.val y) := by
      apply e.injective
      have h := DFunLike.congr_fun he (e (x,y))
      simpa only [f,MonoidHom.coe_mk,OneHom.coe_mk,LinearEquiv.trans_apply,
        LinearEquiv.symm_apply_apply,LinearEquiv.prodCongr_apply] using h
    exact Prod.ext (Subtype.ext (LinearEquiv.ext fun x => congrArg Prod.fst (he' x 0)))
      (Subtype.ext (LinearEquiv.ext fun y => congrArg Prod.snd (he' 0 y)))
  refine ⟨f.range,(Set.finite_range f).to_subtype,?_,fun a ha b hb => ⟨(⟨a,ha⟩,⟨b,hb⟩),rfl⟩⟩
  exact (Nat.card_range_of_injective inj).trans (Nat.card_prod A B)

theorem block_det [FiniteDimensional ℚ U] [FiniteDimensional ℚ W]
    (e : (U × W) ≃ₗ[ℚ] V) (a : U ≃ₗ[ℚ] U) :
    LinearEquiv.det (e.symm.trans ((a.prodCongr (1 : W ≃ₗ[ℚ] W)).trans e)) =
      LinearEquiv.det a := by
  refine (LinearEquiv.det_conj (a.prodCongr (1 : W ≃ₗ[ℚ] W)) e).trans ?_
  rw [← Units.val_inj,LinearEquiv.coe_det,LinearEquiv.coe_det]
  change LinearMap.det (a.toLinearMap.prodMap (1 : Module.End ℚ W)) = _
  rw [LinearMap.det_prodMap,map_one,mul_one]

theorem split_case [FiniteDimensional ℚ V] (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G]
    (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (hmax : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K)
    (P : Submodule ℚ V) (hP : ∀ g ∈ G, ∀ x ∈ P, g x ∈ P)
    (replaceG : ∀ A : Subgroup (P ≃ₗ[ℚ] P), Finite A → (∀ a ∈ A, LinearEquiv.det a = 1) →
      ∃ C : Subgroup (P ≃ₗ[ℚ] P), Finite C ∧ 2*Nat.card A ≤ Nat.card C) :
    ∃ K : Subgroup (V ≃ₗ[ℚ] V), Finite K ∧ 2*Nat.card G ≤ Nat.card K := by
  obtain ⟨Q,hq,hQ⟩ := invariant_complement G P hP
  obtain ⟨f,hf⟩ := restrict_group G P hP
  obtain ⟨g,hg⟩ := restrict_group G Q hQ
  let e := P.prodEquivOfIsCompl Q hq
  have fa : Finite f.range := (Set.finite_range f).to_subtype
  have fb : Finite g.range := (Set.finite_range g).to_subtype
  obtain ⟨K,fK,card,mem⟩ := blocks e f.range g.range
  have sub : G ≤ K := by
    intro x hx
    let t : G := ⟨x,hx⟩
    have eq : e.symm.trans (((f t).prodCongr (g t)).trans e) = x := by
      ext y
      obtain ⟨⟨u,v⟩,rfl⟩ := e.surjective y
      simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,LinearEquiv.prodCongr_apply]
      change (f t u : V) + (g t v : V) = x (u.val+v.val)
      rw [hf,hg,map_add]
    exact eq ▸ mem _ ⟨t,rfl⟩ _ ⟨t,rfl⟩
  have eq := hmax K fK sub
  have detA (a) (ha : a ∈ f.range) : LinearEquiv.det a = 1 := by
    rw [← block_det e a]
    apply det
    rw [eq]
    exact mem _ ha _ g.range.one_mem
  obtain ⟨C,hC,le⟩ := replaceG f.range fa detA
  obtain ⟨D,hD,eqD,_⟩ := blocks e C g.range
  refine ⟨D,hD,?_⟩
  rw [eq,card,eqD,← mul_assoc]
  exact Nat.mul_le_mul_right _ le


theorem wreath {t : ℕ} [Nontrivial U] (e : V ≃ₗ[ℚ] (Fin t → U))
    (A : Subgroup (U ≃ₗ[ℚ] U)) [Finite A] :
    ∃ K : Subgroup (V ≃ₗ[ℚ] V), Finite K ∧ Nat.card K = t.factorial * Nat.card A ^ t ∧
      ∀ g : V ≃ₗ[ℚ] V, (∃ σ : Equiv.Perm (Fin t), ∀ i, ∃ a ∈ A,
        ∀ x : V, e (g x) i = a (e x (σ i))) → g ∈ K := by
  classical
  let F (p : Equiv.Perm (Fin t) × (Fin t → A)) : V ≃ₗ[ℚ] V :=
    ((e.trans (LinearEquiv.piCongrLeft' ℚ (fun _ => U) p.1.symm)).trans
      (LinearEquiv.piCongrRight (fun i => (p.2 i).val))).trans e.symm
  have act (p) (x) (i) : e (F p x) i = (p.2 i).val (e x (p.1 i)) := by
    simp [F,LinearEquiv.piCongrLeft'_apply]
  have uniq {g h : V ≃ₗ[ℚ] V} (hh : ∀ x i, e (g x) i = e (h x) i) : g = h :=
    LinearEquiv.ext fun x => e.injective (funext (hh x))
  have inj : Function.Injective F := by
    intro p q eq
    have he (y : Fin t → U) (i) : (p.2 i).val (y (p.1 i)) = (q.2 i).val (y (q.1 i)) := by
      have h := congrArg (fun g : V ≃ₗ[ℚ] V => e (g (e.symm y)) i) eq
      simpa only [act,e.apply_symm_apply] using h
    apply Prod.ext
    · apply Equiv.Perm.ext
      intro i
      by_contra ne
      obtain ⟨u,hu⟩ := exists_ne (0:U)
      have h := he (Pi.single (p.1 i) u) i
      rw [Pi.single_eq_same,Pi.single_eq_of_ne (Ne.symm ne),map_zero] at h
      exact hu ((p.2 i).val.injective (by rw [h,map_zero]))
    · funext i
      exact Subtype.ext (LinearEquiv.ext fun u => he (fun _ => u) i)
  let K : Subgroup (V ≃ₗ[ℚ] V) :=
    { carrier := Set.range F
      one_mem' := by
        refine ⟨(1,fun _ => 1),uniq ?_⟩
        intro x i
        rw [act];rfl
      mul_mem' := by
        rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
        refine ⟨(q.1*p.1,fun i => p.2 i * q.2 (p.1 i)),uniq ?_⟩
        intro x i
        rw [act,LinearEquiv.mul_apply,act,act];rfl
      inv_mem' := by
        rintro _ ⟨p,rfl⟩
        refine ⟨(p.1.symm,fun i => (p.2 (p.1.symm i))⁻¹),?_⟩
        apply eq_inv_of_mul_eq_one_left
        apply uniq
        intro x i
        rw [LinearEquiv.mul_apply,act]
        change (p.2 (p.1.symm i)).val.symm (e (F p x) (p.1.symm i)) = e x i
        rw [act,LinearEquiv.symm_apply_apply,Equiv.apply_symm_apply] }
  refine ⟨K,(Set.finite_range F).to_subtype,?_,?_⟩
  · change Nat.card (Set.range F) = _
    rw [Nat.card_range_of_injective inj,Nat.card_prod,Nat.card_fun,Nat.card_perm,Nat.card_fin]
  · rintro g ⟨σ,hσ⟩
    choose a ha he using hσ
    refine ⟨(σ,fun i => ⟨a i,ha i⟩),uniq ?_⟩
    intro x i
    rw [act,he]

theorem normalized {t : ℕ} (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G]
    (e : V ≃ₗ[ℚ] (Fin t → U)) (j : Fin t)
    (move : ∀ g ∈ G, ∃ σ : Equiv.Perm (Fin t), ∀ i, ∃ a : U ≃ₗ[ℚ] U,
      ∀ x : V, e (g x) i = a (e x (σ i)))
    (tr : ∀ i, ∃ g ∈ G, ∃ a : U ≃ₗ[ℚ] U, ∀ x : V, e (g x) j = a (e x i)) :
    ∃ (d : V ≃ₗ[ℚ] (Fin t → U)) (A : Subgroup (U ≃ₗ[ℚ] U)), Finite A ∧
      ∀ g ∈ G, ∃ σ : Equiv.Perm (Fin t), ∀ i, ∃ a ∈ A, ∀ x : V, d (g x) i = a (d x (σ i)) := by
  classical
  let A : Subgroup (U ≃ₗ[ℚ] U) :=
    { carrier := {a | ∃ g ∈ G, ∀ x : V, e (g x) j = a (e x j)}
      one_mem' := ⟨1,G.one_mem,fun _ => rfl⟩
      mul_mem' := by
        rintro a b ⟨g,hg,h⟩ ⟨k,hk,h'⟩
        exact ⟨g*k,G.mul_mem hg hk,fun x => by rw [LinearEquiv.mul_apply,h,h',LinearEquiv.mul_apply]⟩
      inv_mem' := by
        rintro a ⟨g,hg,h⟩
        refine ⟨g⁻¹,G.inv_mem hg,fun x => ?_⟩
        change e (g.symm x) j = a.symm (e x j)
        rw [LinearEquiv.eq_symm_apply,← h,LinearEquiv.apply_symm_apply] }
  have fa : Finite A := by
    have ex (a : A) : ∃ g : G, ∀ x, e (g.val x) j = a.val (e x j) := by
      obtain ⟨g,hg,h⟩ := a.property
      exact ⟨⟨g,hg⟩,h⟩
    choose g hg using ex
    apply Finite.of_injective g
    intro a b he
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    have h := hg a (e.symm fun _ => x)
    rw [he,hg b,e.apply_symm_apply] at h
    exact h.symm
  choose r hr b hb using tr
  let d := e.trans (LinearEquiv.piCongrRight b)
  have hd (x) (i) : d x i = e (r i x) j := (hb i x).symm
  refine ⟨d,A,fa,?_⟩
  intro g hg
  obtain ⟨σ,hσ⟩ := move g hg
  refine ⟨σ,fun i => ?_⟩
  obtain ⟨a,ha⟩ := hσ i
  let c := (b (σ i)).symm.trans (a.trans (b i))
  have hc (x : V) : d (g x) i = c (d x (σ i)) := by
    change b i (e (g x) i) = b i (a ((b (σ i)).symm (b (σ i) (e x (σ i)))))
    rw [ha,LinearEquiv.symm_apply_apply]
  refine ⟨c,?_,hc⟩
  refine ⟨r i * (g * (r (σ i))⁻¹),G.mul_mem (hr i) (G.mul_mem hg (G.inv_mem (hr _))),?_⟩
  intro x
  have h := hc ((r (σ i)).symm x)
  rw [hd,hd,LinearEquiv.apply_symm_apply] at h
  exact h


theorem transitive_blocks [Nontrivial U] {t : ℕ}
    (G : Subgroup (V ≃ₗ[ℚ] V))
    (ir : ∀ P : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ P, g x ∈ P) → P = ⊥ ∨ P = ⊤)
    (e : V ≃ₗ[ℚ] (Fin t → U)) (j : Fin t)
    (move : ∀ g ∈ G, ∃ σ : Equiv.Perm (Fin t), ∀ i, ∃ a : U ≃ₗ[ℚ] U,
      ∀ x : V, e (g x) i = a (e x (σ i))) :
    ∀ i, ∃ g ∈ G, ∃ a : U ≃ₗ[ℚ] U, ∀ x : V, e (g x) j = a (e x i) := by
  let P : Submodule ℚ V :=
    { carrier := {x | ∀ g ∈ G, e (g x) j = 0}
      zero_mem' := fun g _ => by simp
      add_mem' := by
        intro x y hx hy g hg
        rw [map_add,map_add,Pi.add_apply,hx g hg,hy g hg,add_zero]
      smul_mem' := by
        intro c x hx g hg
        rw [map_smul,map_smul,Pi.smul_apply,hx g hg,smul_zero] }
  obtain ⟨u,hu⟩ := exists_ne (0:U)
  have bot : P = ⊥ := by
    rcases ir P (fun g hg x hx k hk => hx (k*g) (G.mul_mem hk hg)) with h|h
    · exact h
    have hmem : e.symm (fun _ => u) ∈ P := h.symm ▸ Submodule.mem_top
    have he : e (e.symm (fun _ => u)) j = 0 := hmem 1 G.one_mem
    rw [e.apply_symm_apply] at he
    exact (hu he).elim
  intro i
  let x := e.symm (Pi.single i u)
  have hx : e x = Pi.single i u := e.apply_symm_apply _
  have hne : x ∉ P := by
    rw [bot,Submodule.mem_bot]
    intro hz
    exact hu (by simpa [hz] using (congrFun hx i).symm)
  by_contra h
  apply hne
  intro g hg
  obtain ⟨σ,hσ⟩ := move g hg
  obtain ⟨a,ha⟩ := hσ j
  have neq : σ j ≠ i := fun he => h ⟨g,hg,a,by rw [← he];exact ha⟩
  rw [ha,hx,Pi.single_eq_of_ne neq,map_zero]


theorem imprimitive [FiniteDimensional ℚ V] [FiniteDimensional ℚ U]
    {t : ℕ} (ht : 2 ≤ t) (hu : 1 ≤ Module.finrank ℚ U)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (hmax : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K)
    (e : V ≃ₗ[ℚ] (Fin t → U)) (j : Fin t)
    (move : ∀ g ∈ G, ∃ σ : Equiv.Perm (Fin t), ∀ i, ∃ a : U ≃ₗ[ℚ] U,
      ∀ x : V, e (g x) i = a (e x (σ i)))
    (tr : ∀ i, ∃ g ∈ G, ∃ a : U ≃ₗ[ℚ] U, ∀ x : V, e (g x) j = a (e x i))
    (replaceG : ∀ A : Subgroup (U ≃ₗ[ℚ] U), Finite A → (∀ a ∈ A, LinearEquiv.det a = 1) →
      ∃ C : Subgroup (U ≃ₗ[ℚ] U), Finite C ∧ 2*Nat.card A ≤ Nat.card C) :
    ∃ K : Subgroup (V ≃ₗ[ℚ] V), Finite K ∧ 2*Nat.card G ≤ Nat.card K := by
  classical
  have inst : Nontrivial U := Module.finrank_pos_iff.mp hu
  obtain ⟨d,A,hA,hc⟩ := normalized G e j move tr
  obtain ⟨K,hK,card,mem⟩ := wreath d A
  have eq : G = K := hmax K hK (fun g hg => mem g (hc g hg))
  have da (a) (ha : a ∈ A) : LinearEquiv.det a = 1 := by
    let f := fun i : Fin t => if i = j then a else (1 : U ≃ₗ[ℚ] U)
    let R : (Fin t → U) ≃ₗ[ℚ] (Fin t → U) := LinearEquiv.piCongrRight f
    let g := (d.trans R).trans d.symm
    have hg : g ∈ G := by
      rw [eq]
      apply mem
      refine ⟨1,fun i => ⟨f i,?_,?_⟩⟩
      · unfold f;split
        · exact ha
        · exact A.one_mem
      · intro x
        change d (d.symm (R (d x))) i = f i (d x i)
        rw [LinearEquiv.apply_symm_apply];rfl
    have hd : LinearEquiv.det R = 1 := (LinearEquiv.det_conj R d.symm).symm.trans (det g hg)
    have hdet : LinearMap.det R.toLinearMap = 1 := (LinearEquiv.coe_det R).symm.trans
      (congrArg Units.val hd)
    have hp : ∏ i, LinearMap.det (f i).toLinearMap = 1 :=
      (LinearMap.det_pi (fun i => (f i).toLinearMap)).symm.trans hdet
    have hv (i : Fin t) : LinearMap.det (f i).toLinearMap =
        if i = j then LinearMap.det a.toLinearMap else 1 := by
      unfold f;split
      · rfl
      · exact map_one (LinearMap.det : Module.End ℚ U →* ℚ)
    simp only [hv,Finset.prod_ite_eq',Finset.mem_univ,if_true] at hp
    exact Units.ext ((LinearEquiv.coe_det a).trans hp)
  obtain ⟨C,hC,le⟩ := replaceG A hA da
  obtain ⟨D,hD,eqD,_⟩ := wreath d C
  refine ⟨D,hD,?_⟩
  rw [eq,card,eqD,mul_left_comm]
  apply Nat.mul_le_mul_left
  have hp : 2 ≤ 2^t := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ t by omega))
  exact (Nat.mul_le_mul_right _ hp).trans (by rw [← mul_pow];exact Nat.pow_le_pow_left le _)


theorem coordinates [FiniteDimensional ℚ V] (hn : Module.finrank ℚ V = n) :
    ∃ E : GL (Fin n) ℚ ≃* (V ≃ₗ[ℚ] V), ∀ g, LinearEquiv.det (E g) = GeneralLinearGroup.det g := by
  let e := LinearEquiv.ofFinrankEq (R:=ℚ) (Fin n → ℚ) V (by simp [hn])
  let E₀ := (GeneralLinearGroup.toLin (R:=ℚ) (n:=Fin n)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℚ _)
  let E : ( (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ) ) ≃* (V ≃ₗ[ℚ] V) :=
    { toFun := fun a => (e.symm.trans a).trans e
      invFun := fun a => (e.trans a).trans e.symm
      left_inv := by intro a;ext x;simp
      right_inv := by intro a;ext x;simp
      map_mul' := by intro a b;ext x;simp [LinearEquiv.mul_apply] }
  refine ⟨E₀.trans E,fun g => ?_⟩
  refine (LinearEquiv.det_conj (E₀ g) e).trans ?_
  rw [← Units.val_inj,LinearEquiv.coe_det]
  exact LinearMap.det_toLin' g.val

theorem from_matrix [FiniteDimensional ℚ V] (hn : Module.finrank ℚ V = n)
    (cover : ∀ H : Subgroup (SpecialLinearGroup (Fin n) ℚ), Finite H →
      ∃ K : Subgroup (GL (Fin n) ℚ), Finite K ∧ 2*Nat.card H ≤ Nat.card K)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (det : ∀ g ∈ G, LinearEquiv.det g = 1) :
    ∃ K : Subgroup (V ≃ₗ[ℚ] V), Finite K ∧ 2 * Nat.card G ≤ Nat.card K := by
  obtain ⟨E,hE⟩ := coordinates hn
  let F := E.toMonoidHom.comp SpecialLinearGroup.toGL
  let H := G.comap F
  let f : H → G := fun h => ⟨F h.val,h.property⟩
  have inj : Function.Injective f := by
    intro x y he
    exact Subtype.ext (SpecialLinearGroup.toGL_injective (E.injective (congrArg Subtype.val he)))
  have sur : Function.Surjective f := by
    intro g
    let m := E.symm g.val
    have hm : E m = g.val := E.apply_symm_apply _
    have hdet : GeneralLinearGroup.det m = 1 := by rw [← hE,hm];exact det _ g.property
    let a : SpecialLinearGroup (Fin n) ℚ := ⟨m.val,congrArg Units.val hdet⟩
    have he : F a = g.val := by
      change E (SpecialLinearGroup.toGL a) = _
      rw [show SpecialLinearGroup.toGL a = m by exact Units.ext rfl,hm]
    exact ⟨⟨a,show F a ∈ G by rw [he];exact g.property⟩,Subtype.ext he⟩
  have hf : Finite H := Finite.of_injective f inj
  obtain ⟨K,hK,hle⟩ := cover H hf
  let iso := K.equivMapOfInjective E.toMonoidHom E.injective
  refine ⟨_,Finite.of_equiv _ iso.toEquiv,?_⟩
  rw [← Nat.card_congr iso.toEquiv,← Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)]
  exact hle


theorem all_ranks (h₁ : H1) (h₂ : H2) (d : ℕ) :
    ∀ V : Type, ∀ [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V],
    Module.finrank ℚ V = d → 1 ≤ d → d ≤ 10 →
    ∀ G : Subgroup (V ≃ₗ[ℚ] V), Finite G → (∀ g ∈ G, LinearEquiv.det g = 1) →
    ∃ K : Subgroup (V ≃ₗ[ℚ] V), Finite K ∧ 2 * Nat.card G ≤ Nat.card K := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro V _ _ _ hd lo hi G fG det
    rcases Nat.even_or_odd d with ev|od
    · by_cases heq : d = 2
      · exact from_matrix (hd.trans heq) (fun A hA => doubled_by_involution A (plane_involution A)) G det
      have hlo : 4 ≤ d := by obtain ⟨k,hk⟩ := ev;omega
      by_cases hmax : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K
      · by_cases ir : ∀ P : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ P, g x ∈ P) → P = ⊥ ∨ P = ⊤
        · by_cases im : ∃ (t u : ℕ), 2 ≤ t ∧ 0 < u ∧
                ∃ e : V ≃ₗ[ℚ] (Fin t → Fin u → ℚ), ∀ g ∈ G, ∃ σ : Equiv.Perm (Fin t),
                  ∀ i, ∃ a : (Fin u → ℚ) ≃ₗ[ℚ] (Fin u → ℚ), ∀ x : V, e (g x) i = a (e x (σ i))
          · obtain ⟨t,u,ht,hu,e,move⟩ := im
            have ueq : Module.finrank ℚ (Fin u → ℚ) = u := by simp
            have htu : d = t*u := by
              rw [← hd,e.finrank_eq,Module.finrank_pi_fintype]
              simp
            have hu' : 1 ≤ Module.finrank ℚ (Fin u → ℚ) := by omega
            have inst : Nontrivial (Fin u → ℚ) := Module.finrank_pos_iff.mp hu'
            have hlt : u < d := by nlinarith
            let j : Fin t := ⟨0,by omega⟩
            exact imprimitive ht hu' G det hmax e j move (transitive_blocks G ir e j move)
              (ih u hlt (Fin u → ℚ) ueq hu (by omega))
          by_cases h : d ≤ 6
          · exact h₁ V (hd.symm ▸ ev) (by omega) (by omega) G fG det hmax ir im
          · have hh : 8 ≤ d := by obtain ⟨k,hk⟩ := ev;omega
            exact h₂ V (hd.symm ▸ ev) (by omega) (by omega) G fG det hmax ir im
        push Not at ir
        obtain ⟨P,hP,ne,nt⟩ := ir
        have hp := Submodule.finrank_lt nt
        exact split_case G det hmax P hP
          (ih (Module.finrank ℚ P) (by omega) P rfl (Submodule.one_le_finrank_iff.mpr ne) (by omega))
      · push Not at hmax
        obtain ⟨K,hK,hsub,hne⟩ := hmax
        exact ⟨K,hK,proper_double (lt_of_le_of_ne hsub hne)⟩
    · apply from_matrix hd _ G det
      intro A hA
      obtain ⟨K,hK,e⟩ := double od A
      exact ⟨K,hK,e.ge⟩

theorem main : H1 → H2 → OMA.R_oeis_a085495_R1.H1 := by
  intro h₁ h₂ d _ lo hi
  apply compare_orders
  intro H hH
  let V := Fin d → ℚ
  have hd : Module.finrank ℚ V = d := by simp [V]
  obtain ⟨E,hE⟩ := coordinates hd
  let F := E.toMonoidHom.comp SpecialLinearGroup.toGL
  have inj : Function.Injective F := E.injective.comp SpecialLinearGroup.toGL_injective
  let iso := H.equivMapOfInjective F inj
  have det (x) (hx : x ∈ H.map F) : LinearEquiv.det x = 1 := by
    obtain ⟨a,_,rfl⟩ := hx
    change LinearEquiv.det (E (SpecialLinearGroup.toGL a)) = _
    rw [hE];ext;simp
  obtain ⟨K,hK,hle⟩ := all_ranks h₁ h₂ d V hd (by omega) hi (H.map F)
    (Finite.of_equiv _ iso.toEquiv) det
  let iso' := K.equivMapOfInjective E.symm.toMonoidHom E.symm.injective
  refine ⟨_,Finite.of_equiv _ iso'.toEquiv,?_⟩
  rw [← Nat.card_congr iso'.toEquiv,Nat.card_congr iso.toEquiv]
  exact hle

end OMA.R_oeis_a085495_R1_H1_R3
