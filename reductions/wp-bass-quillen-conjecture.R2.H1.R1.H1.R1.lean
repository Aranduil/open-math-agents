import OMAReductions.R_wp_bass_quillen_conjecture_R2_H1_R1
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-
Reduction of `wp-bass-quillen-conjecture.R2.H1.R1.H1` (local Bass-Quillen conjecture
for vector bundles of rank r over MvPolynomial (Fin n) R with even n).

Author: Xavier Butler (with AI research assistance).

Unconditional theorems established in this reduction:
1. Kaplansky-Nakayama closure for n = 0: every finitely generated projective module over
   MvPolynomial (Fin 0) R ≃+* R is free.
2. Rank-0 stalk vanishing closure for r = 0: if IsVectorBundle A P 0 then Module.rankAtStalk P = 0,
   which by Module.rankAtStalk_eq_zero_iff_subsingleton forces Subsingleton P and hence
   Module.Free A P (empty basis).
3. Clean 3-way Krull-dimension decomposition of the remaining open even-n, positive-rank cases
   (2 ≤ n, n % 2 = 0, 1 ≤ r):
   - H1: ringKrullDim R = 0 (Quillen-Suslin over fields in even n ≥ 2 variables),
   - H2: ringKrullDim R = 1 (DVRs in even n ≥ 2 variables),
   - H3: 2 ≤ ringKrullDim R (higher-dimensional regular local rings in even n ≥ 2 variables).
-/

namespace OMA.R_wp_bass_quillen_conjecture_R2_H1_R1_H1_R1

open OMA.S_wp_bass_quillen_conjecture

open Polynomial IsLocalRing

/- Section 1: Transport of Module.Free, Module.Finite, Module.Projective along a ring equivalence -/

private structure Along {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) (P : Type*) where
  val : P

private lemma along_val_inj {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (P : Type*) : Function.Injective (Along.val (e := e) (P := P)) := by
  rintro ⟨x⟩ ⟨y⟩ h
  exact congrArg Along.mk h

private instance alongAddCommGroup {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (P : Type*) [AddCommGroup P] : AddCommGroup (Along e P) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc x y z := congrArg Along.mk (add_assoc x.val y.val z.val)
  zero_add x := congrArg Along.mk (zero_add x.val)
  add_zero x := congrArg Along.mk (add_zero x.val)
  nsmul_zero x := congrArg Along.mk (zero_nsmul x.val)
  nsmul_succ n x := congrArg Along.mk (succ_nsmul x.val n)
  zsmul_zero' x := congrArg Along.mk (zero_zsmul x.val)
  zsmul_succ' n x := congrArg Along.mk (by
    change ((n.succ : ℕ) : ℤ) • x.val = (n : ℤ) • x.val + x.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := congrArg Along.mk (by
    change Int.negSucc n • x.val = -(((n.succ : ℕ) : ℤ) • x.val)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel x := congrArg Along.mk (neg_add_cancel x.val)
  add_comm x y := congrArg Along.mk (add_comm x.val y.val)
  sub_eq_add_neg x y := congrArg Along.mk (sub_eq_add_neg x.val y.val)

private instance alongModule {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (P : Type*) [AddCommGroup P] [Module A P] : Module B (Along e P) where
  smul b x := ⟨e.symm b • x.val⟩
  one_smul x := congrArg Along.mk (by rw [map_one, one_smul])
  mul_smul b1 b2 x := by
    apply along_val_inj e P
    change e.symm (b1 * b2) • x.val = e.symm b1 • (e.symm b2 • x.val)
    rw [map_mul, mul_smul]
  smul_zero b := congrArg Along.mk (smul_zero _)
  smul_add b x y := congrArg Along.mk (smul_add (e.symm b) x.val y.val)
  add_smul b1 b2 x := by
    apply along_val_inj e P
    change e.symm (b1 + b2) • x.val = e.symm b1 • x.val + e.symm b2 • x.val
    rw [map_add, add_smul]
  zero_smul x := congrArg Along.mk (by rw [map_zero, zero_smul])

private lemma along_val_sum {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (P : Type*) [AddCommGroup P] {ι : Type*} (s : Finset ι) (f : ι → Along e P) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg ((f a).val + ·) ih

private lemma free_of_along_free {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (P : Type*) [AddCommGroup P] [Module A P]
    [Module.Free B (Along e P)] : Module.Free A P := by
  obtain ⟨ι, b⟩ := Module.Free.exists_basis (R := B) (M := Along e P)
  refine Module.Free.of_basis (Module.Basis.mk (v := fun i => (b i).val) ?_ ?_)
  · rw [linearIndependent_iff']
    intro s g hsum i hi
    have hsumB : ∑ j ∈ s, e (g j) • b j = 0 := by
      apply along_val_inj e P
      rw [along_val_sum]
      change ∑ j ∈ s, e.symm (e (g j)) • (b j).val = 0
      calc ∑ j ∈ s, e.symm (e (g j)) • (b j).val
          = ∑ j ∈ s, g j • (b j).val :=
            Finset.sum_congr rfl fun j _ => by rw [e.symm_apply_apply]
        _ = 0 := hsum
    have h0 : e (g i) = 0 :=
      (linearIndependent_iff'.mp b.linearIndependent) s (fun j => e (g j)) hsumB i hi
    exact e.injective (h0.trans (map_zero e).symm)
  · intro x _
    have hx := b.mem_span (⟨x⟩ : Along e P)
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx ⊢
    rcases hx with ⟨c, hc⟩
    refine ⟨c.mapRange e.symm (map_zero e.symm), ?_⟩
    have hmap : (c.mapRange e.symm (map_zero e.symm)).sum (fun i a => a • (b i).val) =
        c.sum (fun i a => e.symm a • (b i).val) :=
      Finsupp.sum_mapRange_index (fun i => zero_smul A (b i).val)
    rw [hmap]
    have hv := congrArg Along.val hc
    rw [Finsupp.sum, along_val_sum] at hv
    exact hv

private lemma along_finite {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (P : Type*) [AddCommGroup P] [Module A P] [Module.Finite A P] :
    Module.Finite B (Along e P) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := P)
  refine ⟨⟨s.image (Along.mk (e := e)), ?_⟩⟩
  rw [eq_top_iff]
  intro ⟨x⟩ _
  have hx : x ∈ Submodule.span A (s : Set P) := hs.symm ▸ trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem (Along.mk (e := e)) hy))
  | zero => exact Submodule.zero_mem _
  | add y z _ _ ihy ihz =>
    exact Submodule.add_mem _ (ihy Submodule.mem_top) (ihz Submodule.mem_top)
  | smul a y _ ihy =>
    have hmem : e a • (⟨y⟩ : Along e P) ∈
        Submodule.span B (s.image (Along.mk (e := e)) : Set (Along e P)) :=
      Submodule.smul_mem _ (e a) (ihy Submodule.mem_top)
    have heq : e a • (⟨y⟩ : Along e P) = (⟨a • y⟩ : Along e P) := by
      apply along_val_inj e P
      change e.symm (e a) • y = a • y
      rw [e.symm_apply_apply]
    rwa [heq] at hmem

private lemma along_projective {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (P : Type*) [AddCommGroup P] [Module A P] [Module.Projective A P] :
    Module.Projective B (Along e P) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (R := A) (P := P)
    (Finsupp.linearCombination A (id : P → P))
    (LinearMap.id (R := A) (M := P))
    (fun x => ⟨Finsupp.single x 1, by simp⟩)
  let sB : Along e P →ₗ[B] (Along e P →₀ B) :=
    { toFun := fun x =>
        (s x.val).mapDomain Along.mk |>.mapRange e (map_zero e)
      map_add' := fun x y => by
        ext p
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.mapRange_apply]
        change e (((s (x.val + y.val)).mapDomain Along.mk) p) =
          e (((s x.val).mapDomain Along.mk) p) + e (((s y.val).mapDomain Along.mk) p)
        rw [map_add, Finsupp.mapDomain_add, Finsupp.add_apply, map_add]
      map_smul' := fun b x => by
        ext p
        simp only [Finsupp.mapRange_apply, RingHom.id_apply, Finsupp.smul_apply, smul_eq_mul]
        change e (((s (e.symm b • x.val)).mapDomain Along.mk) p) =
          b * e (((s x.val).mapDomain Along.mk) p)
        rw [map_smul, Finsupp.mapDomain_smul, Finsupp.smul_apply, smul_eq_mul, map_mul,
          e.apply_symm_apply] }
  refine Module.Projective.of_split sB (Finsupp.linearCombination B (id : Along e P → Along e P)) ?_
  ext ⟨x⟩
  change Finsupp.linearCombination B (id : Along e P → Along e P)
    (((s x).mapDomain Along.mk).mapRange e (map_zero e)) = ⟨x⟩
  have hx : Finsupp.linearCombination A (id : P → P) (s x) = x :=
    congrFun (congrArg DFunLike.coe hs) x
  rw [Finsupp.linearCombination_apply]
  have h1 : (((s x).mapDomain Along.mk).mapRange e (map_zero e)).sum
      (fun (i : Along e P) (a : B) => a • i) =
      ((s x).mapDomain Along.mk).sum (fun (i : Along e P) (c : A) => e c • i) :=
    Finsupp.sum_mapRange_index (fun i => zero_smul B i)
  have h2 : ((s x).mapDomain Along.mk).sum (fun (i : Along e P) (c : A) => e c • i) =
      (s x).sum (fun (a : P) (c : A) => e c • (⟨a⟩ : Along e P)) :=
    Finsupp.sum_mapDomain_index (fun a => by rw [map_zero, zero_smul])
      (fun a c1 c2 => by rw [map_add, add_smul])
  change (((s x).mapDomain Along.mk).mapRange e (map_zero e)).sum
    (fun (i : Along e P) (a : B) => a • i) = ⟨x⟩
  rw [h1, h2]
  apply along_val_inj e P
  rw [Finsupp.sum, along_val_sum]
  calc ∑ a ∈ (s x).support, (e ((s x) a) • (⟨a⟩ : Along e P)).val
      = ∑ a ∈ (s x).support, (s x) a • a :=
        Finset.sum_congr rfl fun a _ => by
          change e.symm (e ((s x) a)) • a = (s x) a • a
          rw [e.symm_apply_apply]
    _ = Finsupp.linearCombination A (id : P → P) (s x) := rfl
    _ = x := hx

/- Section 2: Kaplansky-Nakayama closure for n = 0 -/

private lemma free_mvPolynomial_zero (R : Type) [CommRing R] [IsLocalRing R]
    (P : Type) [AddCommGroup P] [Module (MvPolynomial (Fin 0) R) P]
    [Module.Finite (MvPolynomial (Fin 0) R) P] [Module.Projective (MvPolynomial (Fin 0) R) P] :
    Module.Free (MvPolynomial (Fin 0) R) P := by
  let e : MvPolynomial (Fin 0) R ≃+* R := MvPolynomial.isEmptyRingEquiv R (Fin 0)
  have : Module.Finite R (Along e P) := along_finite e P
  have : Module.Projective R (Along e P) := along_projective e P
  have : Module.Flat R (Along e P) := Module.Flat.of_projective
  have : Module.Free R (Along e P) := Module.free_of_flat_of_isLocalRing
  exact free_of_along_free e P


private lemma free_of_isVectorBundle_zero {A : Type} [CommRing A]
    {P : Type} [AddCommGroup P] [Module A P]
    (hb : IsVectorBundle A P 0) : Module.Free A P := by
  have : Module.Finite A P := hb.1
  have : Module.Projective A P := hb.2.1
  have : Module.Flat A P := Module.Flat.of_projective
  have hrank0 : Module.rankAtStalk (R := A) P = 0 := funext fun p => hb.2.2 p
  have : Subsingleton P := (Module.rankAtStalk_eq_zero_iff_subsingleton (R := A) (M := P)).mp hrank0
  exact Module.Free.of_basis (Module.Basis.mk (v := Fin.elim0)
    (linearIndependent_iff'.mpr fun _ _ _ i => Fin.elim0 i)
    (fun x _ => by
      rw [Subsingleton.elim x 0]
      exact Submodule.zero_mem _))

def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsRegularLocalRing R],
    ringKrullDim R = 0 →
    ∀ (n r : ℕ), 2 ≤ n → n % 2 = 0 → 1 ≤ r →
    ∀ (P : Type) [AddCommGroup P] [Module (MvPolynomial (Fin n) R) P],
      IsVectorBundle (MvPolynomial (Fin n) R) P r →
      Module.Free (MvPolynomial (Fin n) R) P

def H2 : Prop :=
  ∀ (R : Type) [CommRing R] [IsRegularLocalRing R],
    ringKrullDim R = 1 →
    ∀ (n r : ℕ), 2 ≤ n → n % 2 = 0 → 1 ≤ r →
    ∀ (P : Type) [AddCommGroup P] [Module (MvPolynomial (Fin n) R) P],
      IsVectorBundle (MvPolynomial (Fin n) R) P r →
      Module.Free (MvPolynomial (Fin n) R) P

def H3 : Prop :=
  ∀ (R : Type) [CommRing R] [IsRegularLocalRing R],
    2 ≤ ringKrullDim R →
    ∀ (n r : ℕ), 2 ≤ n → n % 2 = 0 → 1 ≤ r →
    ∀ (P : Type) [AddCommGroup P] [Module (MvPolynomial (Fin n) R) P],
      IsVectorBundle (MvPolynomial (Fin n) R) P r →
      Module.Free (MvPolynomial (Fin n) R) P

theorem main : H1 → H2 → H3 → OMA.R_wp_bass_quillen_conjecture_R2_H1_R1.H1 := by
  intro h1 h2 h3 R _ _ n r heven P _ _ hb
  have hsf := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
  rcases r with _ | r
  · exact free_of_isVectorBundle_zero hb
  · rcases n with _ | _ | n
    · have : Module.Finite (MvPolynomial (Fin 0) R) P := hb.1
      have : Module.Projective (MvPolynomial (Fin 0) R) P := hb.2.1
      exact free_mvPolynomial_zero R P
    · exfalso; omega
    · rcases hsf_cases : (maximalIdeal R).spanFinrank with _ | _ | d
      · have hdim0 : ringKrullDim R = 0 := by rw [← hsf, hsf_cases]; rfl
        exact h1 R hdim0 (n + 2) (r + 1) (Nat.le_add_left 2 n) heven (Nat.succ_pos r) P hb
      · have hdim1 : ringKrullDim R = 1 := by rw [← hsf, hsf_cases]; rfl
        exact h2 R hdim1 (n + 2) (r + 1) (Nat.le_add_left 2 n) heven (Nat.succ_pos r) P hb
      · have hge2 : 2 ≤ ringKrullDim R := by
          rw [← hsf, hsf_cases]
          exact_mod_cast (Nat.le_add_left 2 d)
        exact h3 R hge2 (n + 2) (r + 1) (Nat.le_add_left 2 n) heven (Nat.succ_pos r) P hb

end OMA.R_wp_bass_quillen_conjecture_R2_H1_R1_H1_R1
