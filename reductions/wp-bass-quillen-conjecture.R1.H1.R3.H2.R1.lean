import OMAReductions.R_wp_bass_quillen_conjecture_R1_H1_R3
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.RegularLocalRing.Defs

/-
Reduction of `wp-bass-quillen-conjecture.R1.H1.R3.H2` (unimodular-row kernel vector
existence for surjective maps A × A^k → A over polynomial rings over regular local rings).

Author: Xavier Butler (with AI research assistance).

Unconditional theorems established from scratch in this reduction:
1. Local-ring vacuity closure for n = 0: MvPolynomial (Fin 0) R ≃+* R is local, so a
   surjective A-linear map f : A × A^k → A cannot simultaneously satisfy ¬ IsUnit (f (1, 0))
   and ∀ x, ¬ IsUnit (f (0, x)) (their sum would lie in the maximal ideal, contradicting 1).
2. Kernel-freeness criterion: for any nontrivial commutative ring A, k ≥ 1, and surjective
   f : A × (Fin k → A) →ₗ[A] A, ker f is f.g. projective with ker f × A ≃ₗ[A] A × (Fin k → A);
   whenever Module.Free A (LinearMap.ker f), invariant basis number yields ker f ≃ₗ[A] (Fin k → A)
   and an explicit automorphism e : (A × (Fin k → A)) ≃ₗ[A] (A × (Fin k → A)) with f (e (1, 0)) = 0.
3. Dimension-0 PID closure (n = 1, ringKrullDim R = 0) and Seshadri's Theorem (1958) from
   scratch (n = 1, ringKrullDim R = 1, via Krull's Intersection Theorem, Euclidean GL_r lifting,
   and Seshadri descent), completely closing all n = 0 and n = 1, dim R ≤ 1 cases.
4. Clean 3-way decomposition of the remaining open cases:
   - H1: ringKrullDim R = 0 and 2 ≤ n (Suslin / Quillen-Suslin unimodular rows over fields),
   - H2: 2 ≤ ringKrullDim R and n = 1 (higher-dimensional regular local rings, 1 variable),
   - H3: 1 ≤ ringKrullDim R and 2 ≤ n (higher-dimensional regular local rings, ≥ 2 variables).
-/

namespace OMA.R_wp_bass_quillen_conjecture_R1_H1_R3_H2_R1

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

/- Section 3: Low-dimensional regular local rings (dim 0 = field, dim 1 = DVR) -/

private lemma isField_of_isRegularLocalRing_dim_zero (R : Type*) [CommRing R]
    [IsRegularLocalRing R] (hdim : ringKrullDim R = 0) : IsField R := by
  have hsf : (maximalIdeal R).spanFinrank = 0 := by
    have h := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
    rw [hdim] at h
    exact Nat.cast_injective (WithBot.coe_injective h)
  have hbot : maximalIdeal R = ⊥ :=
    (Submodule.spanFinrank_eq_zero_iff_eq_bot (IsNoetherian.noetherian _)).mp hsf
  exact (isField_iff_maximalIdeal_eq).mpr hbot

private lemma one_le_ringKrullDim_of_mixedChar (R : Type*) [CommRing R] [IsRegularLocalRing R]
    (hmix : ∃ p : ℕ, Nat.Prime p ∧ (p : R) ∈ maximalIdeal R ∧ (p : R) ≠ 0) :
    1 ≤ ringKrullDim R := by
  rcases hmix with ⟨p, _, hp_mem, hp_ne⟩
  have hne0 : ringKrullDim R ≠ 0 := by
    intro h0
    have hf : IsField R := isField_of_isRegularLocalRing_dim_zero R h0
    have hbot : maximalIdeal R = ⊥ := isField_iff_maximalIdeal_eq.mp hf
    rw [hbot] at hp_mem
    exact hp_ne hp_mem
  have hsf := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
  have hpos : 0 < (maximalIdeal R).spanFinrank := by
    by_contra hle
    have hz : (maximalIdeal R).spanFinrank = 0 := Nat.eq_zero_of_not_pos hle
    rw [hz] at hsf
    exact hne0 hsf.symm
  rw [← hsf]
  exact_mod_cast hpos

private lemma exists_uniformizer_of_dim_one (R : Type*) [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R = 1) :
    ∃ π : R, maximalIdeal R = Ideal.span {π} ∧ π ≠ 0 ∧
      (∀ x : R, x ≠ 0 → ∃ (u : R) (k : ℕ), IsUnit u ∧ x = u * π ^ k) ∧
      IsDomain R := by
  classical
  have hsf : (maximalIdeal R).spanFinrank = 1 := by
    have h := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
    rw [hdim] at h
    exact Nat.cast_injective (WithBot.coe_injective h)
  have hprinc : (maximalIdeal R).IsPrincipal ∧ maximalIdeal R ≠ ⊥ :=
    (Submodule.spanFinrank_eq_one_iff (maximalIdeal R)).mp hsf
  obtain ⟨π, hπ_span⟩ := hprinc.1.principal
  rw [Ideal.submodule_span_eq] at hπ_span
  have hπ_ne : π ≠ 0 := by
    intro h0
    rw [h0, Ideal.span_singleton_eq_bot.mpr rfl] at hπ_span
    exact hprinc.2 hπ_span
  have hkrull : ⨅ k : ℕ, (maximalIdeal R) ^ k = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R) Ideal.IsPrime.ne_top'
  have hdecomp : ∀ x : R, x ≠ 0 → ∃ (u : R) (k : ℕ), IsUnit u ∧ x = u * π ^ k := by
    intro x hx
    have hnotall : ¬ ∀ k : ℕ, x ∈ (maximalIdeal R) ^ k := by
      intro hall
      have hmem : x ∈ ⨅ k : ℕ, (maximalIdeal R) ^ k := Ideal.mem_iInf.mpr hall
      rw [hkrull] at hmem
      exact hx hmem
    push Not at hnotall
    set k0 := Nat.find hnotall
    have hk0_not : x ∉ (maximalIdeal R) ^ k0 := Nat.find_spec hnotall
    have hk0_pos : 0 < k0 := by
      by_contra h0
      have hz : k0 = 0 := Nat.eq_zero_of_not_pos h0
      rw [hz, pow_zero, Ideal.one_eq_top] at hk0_not
      exact hk0_not Submodule.mem_top
    set k := k0 - 1
    have hk_mem : x ∈ (maximalIdeal R) ^ k :=
      by_contra fun hnot => Nat.find_min hnotall (Nat.sub_lt hk0_pos Nat.zero_lt_one) hnot
    have hpow_span : (maximalIdeal R) ^ k = Ideal.span {π ^ k} := by
      rw [hπ_span, Ideal.span_singleton_pow]
    rw [hpow_span, Ideal.mem_span_singleton] at hk_mem
    rcases hk_mem with ⟨u, hu⟩
    have hu_not : u ∉ maximalIdeal R := by
      intro hu_mem
      rw [hπ_span, Ideal.mem_span_singleton] at hu_mem
      rcases hu_mem with ⟨v, hv⟩
      have hx_next : x ∈ (maximalIdeal R) ^ k0 := by
        have hk_succ : k + 1 = k0 := Nat.sub_add_cancel hk0_pos
        rw [← hk_succ, hπ_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        refine ⟨v, ?_⟩
        rw [hu, hv, pow_succ]
        ring
      exact hk0_not hx_next
    have hu_unit : IsUnit u := (notMem_maximalIdeal.mp hu_not)
    exact ⟨u, k, hu_unit, by rw [hu, mul_comm]⟩
  have hnot_nil : ∀ k : ℕ, π ^ k ≠ 0 := by
    intro k hk
    have hsub : Subsingleton (PrimeSpectrum R) := by
      refine ⟨fun p q => PrimeSpectrum.ext ?_⟩
      have hpm : ∀ r : PrimeSpectrum R, r.asIdeal = maximalIdeal R := fun r => by
        apply le_antisymm (le_maximalIdeal r.isPrime.ne_top)
        rw [hπ_span, Ideal.span_singleton_le_iff_mem]
        have hpow_mem : π ^ k ∈ r.asIdeal := by rw [hk]; exact r.asIdeal.zero_mem
        exact r.isPrime.mem_of_pow_mem k hpow_mem
      exact (hpm p).trans (hpm q).symm
    have hdim0 : ringKrullDim R ≤ 0 := by
      rw [ringKrullDim, Order.krullDim]
      refine iSup_le fun s => ?_
      have hs0 : s.length = 0 := by
        by_contra hne
        have hpos : 0 < s.length := Nat.pos_of_ne_zero hne
        have hlt : s ⟨0, Nat.zero_lt_succ _⟩ < s ⟨1, Nat.succ_lt_succ hpos⟩ :=
          s.strictMono (by show (0 : ℕ) < 1; exact Nat.zero_lt_one)
        rw [Subsingleton.elim (s ⟨0, Nat.zero_lt_succ _⟩) (s ⟨1, Nat.succ_lt_succ hpos⟩)] at hlt
        exact lt_irrefl _ hlt
      rw [hs0]
      exact le_rfl
    rw [hdim] at hdim0
    exact absurd hdim0 (by decide)
  have hnz : NoZeroDivisors R := by
    refine ⟨fun {a b} hab => ?_⟩
    by_contra hne
    push Not at hne
    rcases hdecomp a hne.1 with ⟨u, i, hu, rfl⟩
    rcases hdecomp b hne.2 with ⟨v, j, hv, rfl⟩
    have hmul : (u * v) * π ^ (i + j) = 0 := by
      calc (u * v) * π ^ (i + j) = (u * π ^ i) * (v * π ^ j) := by rw [pow_add]; ring
        _ = 0 := hab
    have hpow0 : π ^ (i + j) = 0 := (hu.mul hv).mul_right_eq_zero.mp hmul
    exact hnot_nil (i + j) hpow0
  have hdom : IsDomain R := NoZeroDivisors.to_isDomain R
  exact ⟨π, hπ_span, hπ_ne, hdecomp, hdom⟩

/- Section 4: Euclidean elementary lifting of GL_r(k[X]) to GL_r(R[X]) -/

private lemma isUnit_of_mul_eq_one_comm {S : Type*} [CommRing S] (a b : S) (h : a * b = 1) :
    IsUnit a :=
  ⟨⟨a, b, h, (mul_comm b a).trans h⟩, rfl⟩

private lemma isUnit_lift_poly_of_isLocalRing {R : Type*} [CommRing R] [IsLocalRing R]
    {u : (ResidueField R)[X]} (hu : IsUnit u) :
    ∃ u' : R[X], IsUnit u' ∧
      u'.map (residue R) = u := by
  have hdeg : u.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
  have hu_eq : u = Polynomial.C (u.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  have hc_ne : u.coeff 0 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hu_eq
    exact hu.ne_zero hu_eq
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (u.coeff 0)
  have hr_unit : IsUnit r := by
    by_contra hnot
    have hmem : r ∈ maximalIdeal R := by
      by_contra hnm
      exact hnot (notMem_maximalIdeal.mp hnm)
    have h0 : Ideal.Quotient.mk (maximalIdeal R) r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    exact hc_ne (hr.symm.trans h0)
  refine ⟨Polynomial.C r, hr_unit.map Polynomial.C, ?_⟩
  rw [Polynomial.map_C]
  change Polynomial.C (Ideal.Quotient.mk (maximalIdeal R) r) = u
  rw [hr]
  exact hu_eq.symm

private def IsLiftableMat {R : Type*} [CommRing R] [IsLocalRing R] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) (ResidueField R)[X]) : Prop :=
  ∃ U : Matrix (Fin r) (Fin r) R[X], IsUnit U.det ∧
    U.map (Polynomial.mapRingHom (residue R)) = M

private lemma isLiftableMat_one {R : Type*} [CommRing R] [IsLocalRing R] (r : ℕ) :
    IsLiftableMat (R := R) (1 : Matrix (Fin r) (Fin r) (ResidueField R)[X]) := by
  refine ⟨1, by rw [Matrix.det_one]; exact isUnit_one, ?_⟩
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

private lemma isLiftableMat_mul {R : Type*} [CommRing R] [IsLocalRing R] {r : ℕ}
    {A B : Matrix (Fin r) (Fin r) (ResidueField R)[X]}
    (hA : IsLiftableMat (R := R) A) (hB : IsLiftableMat (R := R) B) :
    IsLiftableMat (R := R) (A * B) := by
  rcases hA with ⟨U, hU, rfl⟩
  rcases hB with ⟨V, hV, rfl⟩
  refine ⟨U * V, by rw [Matrix.det_mul]; exact hU.mul hV, ?_⟩
  exact (RingHom.mapMatrix (Polynomial.mapRingHom (residue R))).map_mul U V

private lemma isLiftableMat_transvection {R : Type*} [CommRing R] [IsLocalRing R] {r : ℕ}
    {i j : Fin r} (hij : i ≠ j) (g : (ResidueField R)[X]) :
    IsLiftableMat (R := R) (Matrix.transvection i j g) := by
  obtain ⟨g', hg'⟩ := Polynomial.map_surjective (residue R) Ideal.Quotient.mk_surjective g
  refine ⟨Matrix.transvection i j g', ?_, ?_⟩
  · rw [Matrix.det_transvection_of_ne i j hij g']
    exact isUnit_one
  · refine Matrix.ext fun a b => ?_
    simp only [Matrix.map_apply, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
      Matrix.single, Matrix.of_apply, map_add]
    split_ifs <;> simp [hg']

private def swapMat (S : Type*) [CommRing S] {r : ℕ} (i j : Fin r) : Matrix (Fin r) (Fin r) S :=
  Matrix.of fun a b => if b = Equiv.swap i j a then 1 else 0

private lemma swapMat_mul_apply {S : Type*} [CommRing S] {r : ℕ} (i j : Fin r)
    (A : Matrix (Fin r) (Fin r) S) (a b : Fin r) :
    (swapMat S i j * A) a b = A (Equiv.swap i j a) b := by
  simp only [swapMat, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (Equiv.swap i j a)]
  · simp only [↓reduceIte, one_mul]
  · intro c _ hne; simp only [hne, ↓reduceIte, zero_mul]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma swapMat_mul_self {S : Type*} [CommRing S] {r : ℕ} (i j : Fin r) :
    swapMat S i j * swapMat S i j = 1 := by
  refine Matrix.ext fun a b => ?_
  rw [swapMat_mul_apply]
  simp only [swapMat, Matrix.of_apply, Matrix.one_apply, Equiv.swap_apply_self]
  by_cases hab : a = b
  · subst hab; simp
  · have hba : b ≠ a := Ne.symm hab
    simp [hab, hba]

private lemma isLiftableMat_swap {R : Type*} [CommRing R] [IsLocalRing R] {r : ℕ}
    (i j : Fin r) :
    IsLiftableMat (R := R) (swapMat (ResidueField R)[X] i j) := by
  let P : Matrix (Fin r) (Fin r) R[X] := swapMat R[X] i j
  have hsq : P * P = 1 := swapMat_mul_self i j
  have hdet : IsUnit P.det := by
    have h1 : P.det * P.det = 1 := by rw [← Matrix.det_mul, hsq, Matrix.det_one]
    exact isUnit_of_mul_eq_one_comm P.det P.det h1
  refine ⟨P, hdet, ?_⟩
  refine Matrix.ext fun a b => ?_
  simp only [P, swapMat, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

private lemma isLiftableMat_inv_of_isLiftableMat {R : Type*} [CommRing R] [IsLocalRing R] {r : ℕ}
    {A : Matrix (Fin r) (Fin r) (ResidueField R)[X]}
    (hA : IsLiftableMat (R := R) A) :
    ∃ B : Matrix (Fin r) (Fin r) (ResidueField R)[X],
      IsLiftableMat (R := R) B ∧ B * A = 1 ∧ A * B = 1 := by
  rcases hA with ⟨U, hU, rfl⟩
  let V : Matrix (Fin r) (Fin r) R[X] := U⁻¹
  have hVU : V * U = 1 := Matrix.nonsing_inv_mul U hU
  have hUV : U * V = 1 := Matrix.mul_nonsing_inv U hU
  have hVdet : IsUnit V.det := by
    have h1 : V.det * U.det = 1 := by rw [← Matrix.det_mul, hVU, Matrix.det_one]
    exact isUnit_of_mul_eq_one_comm V.det U.det h1
  let fM := RingHom.mapMatrix (m := Fin r) (Polynomial.mapRingHom (residue R))
  refine ⟨fM V, ⟨V, hVdet, rfl⟩, ?_, ?_⟩
  · change fM V * fM U = 1
    rw [← fM.map_mul, hVU, fM.map_one]
  · change fM U * fM V = 1
    rw [← fM.map_mul, hUV, fM.map_one]

private lemma col0_reduce_liftable {R : Type*} [CommRing R] [IsLocalRing R] {r : ℕ}
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ResidueField R)[X])
    (hdet : IsUnit M.det) :
    ∃ L : Matrix (Fin (r + 1)) (Fin (r + 1)) (ResidueField R)[X],
      IsLiftableMat (R := R) L ∧ (L * M) 0 0 ≠ 0 ∧ ∀ i : Fin r, (L * M) i.succ 0 = 0 := by
  classical
  let colNeZero (A : Matrix (Fin (r + 1)) (Fin (r + 1)) (ResidueField R)[X]) :
      Finset (Fin (r + 1)) :=
    Finset.univ.filter fun i => A i 0 ≠ 0
  have hnonempty : ∀ A : Matrix (Fin (r + 1)) (Fin (r + 1)) (ResidueField R)[X],
      IsUnit A.det → (colNeZero A).Nonempty := by
    intro A hA
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hcol0 : ∀ i, A i 0 = 0 := fun i => by
      by_contra hne
      have hi : i ∈ colNeZero A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hemp] at hi
      exact Finset.notMem_empty i hi
    have hd0 : A.det = 0 := Matrix.det_eq_zero_of_column_eq_zero 0 hcol0
    exact hA.ne_zero hd0
  let score (A : Matrix (Fin (r + 1)) (Fin (r + 1)) (ResidueField R)[X]) : ℕ :=
    if h : (colNeZero A).Nonempty then
      ((colNeZero A).image fun i => (A i 0).natDegree).min' (h.image _) * (r + 2) +
        (colNeZero A).card
    else 0
  suffices hrec : ∀ (n : ℕ) (A : Matrix (Fin (r + 1)) (Fin (r + 1)) (ResidueField R)[X]),
      score A ≤ n → IsUnit A.det →
      ∃ L : Matrix (Fin (r + 1)) (Fin (r + 1)) (ResidueField R)[X],
        IsLiftableMat (R := R) L ∧ (L * A) 0 0 ≠ 0 ∧ ∀ i : Fin r, (L * A) i.succ 0 = 0 by
    exact hrec (score M) M le_rfl hdet
  intro n
  induction n with
  | zero =>
    intro A hle hA
    have hne := hnonempty A hA
    have hpos : 0 < score A := by
      simp only [score, hne, ↓reduceDIte]
      exact Nat.lt_of_lt_of_le (Finset.card_pos.mpr hne) (Nat.le_add_left _ _)
    omega
  | succ n ih =>
    intro A hle hA
    have hne := hnonempty A hA
    obtain ⟨i0, hi0_mem, hi0_min⟩ :=
      Finset.exists_min_image (colNeZero A) (fun i => (A i 0).natDegree) hne
    have hi0_ne : A i0 0 ≠ 0 := (Finset.mem_filter.mp hi0_mem).2
    by_cases hall : ∀ j : Fin (r + 1), j ≠ i0 → A j 0 = 0
    · let P := swapMat (ResidueField R)[X] (0 : Fin (r + 1)) i0
      refine ⟨P, isLiftableMat_swap (0 : Fin (r + 1)) i0, ?_, ?_⟩
      · change (swapMat (ResidueField R)[X] (0 : Fin (r + 1)) i0 * A) 0 0 ≠ 0
        rw [swapMat_mul_apply]
        simpa only [Equiv.swap_apply_left] using hi0_ne
      · intro i
        change (swapMat (ResidueField R)[X] (0 : Fin (r + 1)) i0 * A) i.succ 0 = 0
        rw [swapMat_mul_apply]
        have hne_i0 : Equiv.swap (0 : Fin (r + 1)) i0 i.succ ≠ i0 := by
          intro heq
          have := (Equiv.swap (0 : Fin (r + 1)) i0).injective (heq.trans (Equiv.swap_apply_left 0 i0).symm)
          exact Fin.succ_ne_zero i this
        exact hall _ hne_i0
    · push Not at hall
      rcases hall with ⟨j, hji0, hj_ne⟩
      let q := A j 0 / A i0 0
      let T := Matrix.transvection j i0 (-q)
      let B := T * A
      have hT_lift : IsLiftableMat (R := R) T := isLiftableMat_transvection hji0 (-q)
      have hB_det : IsUnit B.det := by
        rw [Matrix.det_mul, Matrix.det_transvection_of_ne j i0 hji0 (-q), one_mul]
        exact hA
      have hBj : B j 0 = A j 0 % A i0 0 := by
        change (Matrix.transvection j i0 (-q) * A) j 0 = A j 0 % A i0 0
        rw [Matrix.transvection_mul_apply_same]
        have hdiv := EuclideanDomain.div_add_mod (A j 0) (A i0 0)
        calc A j 0 + (-q) * A i0 0 = A j 0 - A i0 0 * (A j 0 / A i0 0) := by ring
          _ = A j 0 % A i0 0 := (eq_sub_of_add_eq' hdiv).symm
      have hBother : ∀ a : Fin (r + 1), a ≠ j → B a 0 = A a 0 := fun a ha =>
        Matrix.transvection_mul_apply_of_ne j i0 a 0 ha (-q) A
      have hmin_eq : ((colNeZero A).image fun i => (A i 0).natDegree).min' (hne.image _) =
          (A i0 0).natDegree := by
        apply le_antisymm
        · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi0_mem)
        · rw [Finset.le_min'_iff]
          intro d hd
          rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
          exact hi0_min i hi
      have hscore_lt : score B < score A := by
        have hneB := hnonempty B hB_det
        simp only [score, hne, hneB, ↓reduceDIte, hmin_eq]
        by_cases hrem0 : B j 0 = 0
        · have hsub : colNeZero B ⊂ colNeZero A := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun a ha => ?_, fun heq => ?_⟩
            · have ha_ne : B a 0 ≠ 0 := (Finset.mem_filter.mp ha).2
              have haj : a ≠ j := fun h => ha_ne (h ▸ hrem0)
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, by rwa [← hBother a haj]⟩
            · have hj_in : j ∈ colNeZero A := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne⟩
              rw [← heq] at hj_in
              exact (Finset.mem_filter.mp hj_in).2 hrem0
          have hcard_lt : (colNeZero B).card < (colNeZero A).card := Finset.card_lt_card hsub
          have hmin_le : ((colNeZero B).image fun i => (B i 0).natDegree).min' (hneB.image _) ≤
              (A i0 0).natDegree := by
            have hi0B : i0 ∈ colNeZero B :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ i0, by rw [hBother i0 hji0.symm]; exact hi0_ne⟩
            have hmem_im : (A i0 0).natDegree ∈ (colNeZero B).image fun i => (B i 0).natDegree := by
              rw [← hBother i0 hji0.symm]
              exact Finset.mem_image_of_mem _ hi0B
            exact Finset.min'_le _ _ hmem_im
          have hmul_le := Nat.mul_le_mul_right (r + 2) hmin_le
          omega
        · have hdeg_lt : (B j 0).natDegree < (A i0 0).natDegree := by
            rw [hBj]
            refine Polynomial.natDegree_mod_lt (A j 0) ?_
            intro hdeg0
            have hCeq : A i0 0 = Polynomial.C ((A i0 0).coeff 0) :=
              Polynomial.eq_C_of_natDegree_eq_zero hdeg0
            have hc0_ne : (A i0 0).coeff 0 ≠ 0 := by
              intro hc0
              rw [hc0, map_zero] at hCeq
              exact hi0_ne hCeq
            have hu : IsUnit (A i0 0) := by
              rw [hCeq]
              exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0_ne)
            have hrem_zero : A j 0 % A i0 0 = 0 := EuclideanDomain.mod_eq_zero.mpr hu.dvd
            exact hrem0 (hBj.trans hrem_zero)
          have hjB : j ∈ colNeZero B := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hrem0⟩
          have hmin_lt : ((colNeZero B).image fun i => (B i 0).natDegree).min' (hneB.image _) <
              (A i0 0).natDegree :=
            lt_of_le_of_lt (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hjB)) hdeg_lt
          have hcardB : (colNeZero B).card ≤ r + 1 := by
            have := Finset.card_le_univ (colNeZero B)
            simpa only [Fintype.card_fin] using this
          have hmul_add :
              (((colNeZero B).image fun i => (B i 0).natDegree).min' (hneB.image _) + 1) * (r + 2) ≤
                (A i0 0).natDegree * (r + 2) :=
            Nat.mul_le_mul_right (r + 2) hmin_lt
          rw [add_mul, one_mul] at hmul_add
          omega
      obtain ⟨L', hL'_lift, hL'0, hL'succ⟩ := ih B (by omega) hB_det
      refine ⟨L' * T, isLiftableMat_mul hL'_lift hT_lift, ?_, ?_⟩
      · simpa only [Matrix.mul_assoc] using hL'0
      · intro i
        simpa only [Matrix.mul_assoc] using hL'succ i

private lemma isLiftableMat_of_isUnit_det {R : Type*} [CommRing R] [IsLocalRing R] :
    ∀ {r : ℕ} (M : Matrix (Fin r) (Fin r) (ResidueField R)[X]),
      IsUnit M.det → IsLiftableMat (R := R) M
  | 0, M, _ => by
    refine ⟨1, by rw [Matrix.det_one]; exact isUnit_one, ?_⟩
    refine Matrix.ext fun i _ => Fin.elim0 i
  | r + 1, M, hdet => by
    obtain ⟨L, hL_lift, hLM0, hLMsucc⟩ := col0_reduce_liftable (R := R) M hdet
    obtain ⟨Linv, hLinv_lift, _, hLLinv⟩ := isLiftableMat_inv_of_isLiftableMat hL_lift
    have hLdet : IsUnit L.det := by
      have h1 : L.det * Linv.det = 1 := by rw [← Matrix.det_mul, hLLinv, Matrix.det_one]
      exact isUnit_of_mul_eq_one_comm L.det Linv.det h1
    set M1 := L * M
    have hM1_succ : ∀ i : Fin r, M1 i.succ 0 = 0 := hLMsucc
    have hM1_det : IsUnit M1.det := by rw [Matrix.det_mul]; exact hLdet.mul hdet
    have hM1_det_eq : M1.det = M1 0 0 * (M1.submatrix Fin.succ Fin.succ).det := by
      rw [Matrix.det_succ_column_zero]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul]
      have hrest : ∑ i : Fin r, (-1 : (ResidueField R)[X]) ^ (i.succ : ℕ) *
          M1 i.succ 0 * (M1.submatrix i.succ.succAbove Fin.succ).det = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hM1_succ i, mul_zero, zero_mul]
      rw [hrest, add_zero]
      rfl
    have hu0 : IsUnit (M1 0 0) := by
      rw [hM1_det_eq] at hM1_det
      exact isUnit_of_mul_isUnit_left hM1_det
    have hsub_det : IsUnit (M1.submatrix Fin.succ Fin.succ).det := by
      rw [hM1_det_eq] at hM1_det
      exact isUnit_of_mul_isUnit_right hM1_det
    obtain ⟨u0_inv, hu0_inv⟩ := hu0.exists_left_inv
    let Rmat : Matrix (Fin (r + 1)) (Fin (r + 1)) (ResidueField R)[X] :=
      Matrix.of fun i j =>
        if i = j then 1
        else if i = 0 then -(u0_inv * M1 0 j)
        else 0
    have hRmat_lift : IsLiftableMat (R := R) Rmat := by
      have hprod : ∀ (k : ℕ) (hk : k ≤ r),
          IsLiftableMat (R := R) (Matrix.of fun (i j : Fin (r + 1)) =>
            if i = j then 1
            else if i = 0 ∧ j.1 ≤ k then -(u0_inv * M1 0 j)
            else 0) := by
        intro k
        induction k with
        | zero =>
          intro _
          have heq : (Matrix.of fun (i j : Fin (r + 1)) =>
              if i = j then (1 : (ResidueField R)[X])
              else if i = 0 ∧ j.1 ≤ 0 then -(u0_inv * M1 0 j)
              else 0) = 1 := by
            refine Matrix.ext fun i j => ?_
            simp only [Matrix.of_apply, Matrix.one_apply]
            split_ifs with h1 h2
            · rfl
            · exfalso
              have hj0 : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero h2.2)
              exact h1 (h2.1.trans hj0.symm)
            · rfl
          rw [heq]
          exact isLiftableMat_one (r + 1)
        | succ k ih =>
          intro hk
          let Aprev : Matrix (Fin (r + 1)) (Fin (r + 1)) (ResidueField R)[X] :=
            Matrix.of fun i j =>
              if i = j then 1
              else if i = 0 ∧ j.1 ≤ k then -(u0_inv * M1 0 j)
              else 0
          have hprev : IsLiftableMat (R := R) Aprev := ih (Nat.le_of_succ_le hk)
          let jk : Fin (r + 1) := ⟨k + 1, Nat.succ_lt_succ hk⟩
          have h0jk : (0 : Fin (r + 1)) ≠ jk := by
            intro h
            have := congrArg Fin.val h
            exact Nat.zero_ne_add_one k this
          let T := Matrix.transvection (0 : Fin (r + 1)) jk (-(u0_inv * M1 0 jk))
          have hT : IsLiftableMat (R := R) T := isLiftableMat_transvection h0jk _
          have hmul : Aprev * T = Matrix.of fun i j =>
              if i = j then 1
              else if i = 0 ∧ j.1 ≤ k + 1 then -(u0_inv * M1 0 j)
              else 0 := by
            refine Matrix.ext fun i j => ?_
            by_cases hjjk : j = jk
            · subst hjjk
              change (Aprev * Matrix.transvection (0 : Fin (r + 1)) jk (-(u0_inv * M1 0 jk))) i jk = _
              rw [Matrix.mul_transvection_apply_same]
              simp only [Aprev, Matrix.of_apply]
              by_cases hi0 : i = 0
              · subst hi0
                have hnotle : ¬ jk.1 ≤ k := by simp [jk]
                have hle : jk.1 ≤ k + 1 := by simp [jk]
                rw [if_neg h0jk, if_neg (fun h => hnotle h.2), if_pos rfl,
                  if_neg h0jk, if_pos ⟨rfl, hle⟩, zero_add, mul_one]
              · by_cases hijk : i = jk
                · subst hijk
                  rw [if_pos rfl, if_neg hi0, if_neg (fun h => hi0 h.1), mul_zero, add_zero, if_pos rfl]
                · rw [if_neg hijk, if_neg (fun h => hi0 h.1), if_neg hi0, if_neg (fun h => hi0 h.1),
                    mul_zero, add_zero, if_neg hijk, if_neg (fun h => hi0 h.1)]
            · change (Aprev * Matrix.transvection (0 : Fin (r + 1)) jk (-(u0_inv * M1 0 jk))) i j = _
              rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hjjk]
              simp only [Aprev, Matrix.of_apply]
              have hjne : j.1 ≠ k + 1 := fun h => hjjk (Fin.ext h)
              have hiff : j.1 ≤ k ↔ j.1 ≤ k + 1 := by omega
              simp only [hiff]
          rw [← hmul]
          exact isLiftableMat_mul hprev hT
      have hR_eq : Rmat = Matrix.of fun (i j : Fin (r + 1)) =>
          if i = j then 1
          else if i = 0 ∧ j.1 ≤ r then -(u0_inv * M1 0 j)
          else 0 := by
        refine Matrix.ext fun i j => ?_
        simp only [Rmat, Matrix.of_apply]
        have hjle : j.1 ≤ r := Nat.lt_succ_iff.mp j.2
        simp only [hjle, and_true]
      rw [hR_eq]
      exact hprod r le_rfl
    obtain ⟨Rinv, hRinv_lift, _, hRRinv⟩ := isLiftableMat_inv_of_isLiftableMat hRmat_lift
    let M2 := M1 * Rmat
    have hM2_00 : M2 0 0 = M1 0 0 := by
      simp only [M2, Matrix.mul_apply, Rmat, Matrix.of_apply]
      rw [Fin.sum_univ_succ]
      simp only [↓reduceIte, mul_one]
      have hrest : ∑ i : Fin r, M1 0 i.succ *
          (if i.succ = (0 : Fin (r + 1)) then 1
           else if i.succ = 0 then -(u0_inv * M1 0 0) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        simp only [Fin.succ_ne_zero, ↓reduceIte, mul_zero]
      rw [hrest, add_zero]
    have hM2_0s : ∀ j : Fin r, M2 0 j.succ = 0 := by
      intro j
      simp only [M2, Matrix.mul_apply, Rmat, Matrix.of_apply]
      rw [Fin.sum_univ_succ]
      have hne0 : (0 : Fin (r + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      simp only [hne0, ↓reduceIte]
      have hrest : ∑ i : Fin r, M1 0 i.succ *
          (if i.succ = j.succ then (1 : (ResidueField R)[X])
           else if i.succ = 0 then -(u0_inv * M1 0 j.succ) else 0) = M1 0 j.succ := by
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, mul_one]
        · intro i _ hij
          have hne : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective _ h)
          simp only [hne, Fin.succ_ne_zero, ↓reduceIte, mul_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hrest]
      calc M1 0 0 * -(u0_inv * M1 0 j.succ) + M1 0 j.succ
          = -(u0_inv * M1 0 0) * M1 0 j.succ + M1 0 j.succ := by ring
        _ = -1 * M1 0 j.succ + M1 0 j.succ := by rw [hu0_inv]
        _ = 0 := by ring
    have hM2_s0 : ∀ i : Fin r, M2 i.succ 0 = 0 := by
      intro i
      simp only [M2, Matrix.mul_apply, Rmat, Matrix.of_apply]
      rw [Fin.sum_univ_succ]
      simp only [↓reduceIte, mul_one, hM1_succ i]
      have hrest : ∑ k : Fin r, M1 i.succ k.succ *
          (if k.succ = (0 : Fin (r + 1)) then 1
           else if k.succ = 0 then -(u0_inv * M1 0 0) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        simp only [Fin.succ_ne_zero, ↓reduceIte, mul_zero]
      rw [hrest, add_zero]
    have hM2_ss : M2.submatrix Fin.succ Fin.succ = M1.submatrix Fin.succ Fin.succ := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.submatrix_apply, M2, Matrix.mul_apply, Rmat, Matrix.of_apply]
      rw [Fin.sum_univ_succ]
      rw [hM1_succ i, zero_mul, zero_add]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, mul_one]
      · intro k _ hkj
        have hne : k.succ ≠ j.succ := fun h => hkj (Fin.succ_injective _ h)
        simp only [hne, Fin.succ_ne_zero, ↓reduceIte, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    obtain ⟨u0_lift, hu0_lift, hu0_map⟩ := isUnit_lift_poly_of_isLocalRing (R := R) hu0
    obtain ⟨Usub, hUsub_det, hUsub_map⟩ :=
      isLiftableMat_of_isUnit_det (R := R) (M1.submatrix Fin.succ Fin.succ) hsub_det
    let U2 : Matrix (Fin (r + 1)) (Fin (r + 1)) R[X] :=
      Matrix.of fun i j =>
        Fin.cases
          (Fin.cases u0_lift (fun _ => 0) j)
          (fun i' => Fin.cases 0 (fun j' => Usub i' j') j)
          i
    have hU2_det : IsUnit U2.det := by
      have hU2_00 : U2 0 0 = u0_lift := rfl
      have hU2_s0 : ∀ i : Fin r, U2 i.succ 0 = 0 := fun _ => rfl
      have hU2_ss : U2.submatrix Fin.succ Fin.succ = Usub := Matrix.ext fun _ _ => rfl
      have hdet_eq : U2.det = u0_lift * Usub.det := by
        rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, one_mul, hU2_00]
        have hrest : ∑ i : Fin r, (-1 : R[X]) ^ (i.succ : ℕ) *
            U2 i.succ 0 * (U2.submatrix i.succ.succAbove Fin.succ).det = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [hU2_s0 i, mul_zero, zero_mul]
        rw [hrest, add_zero]
        have hsub_eq : U2.submatrix (Fin.succAbove 0) Fin.succ = Usub := by
          simpa only [Fin.succAbove_zero] using hU2_ss
        rw [hsub_eq]
      rw [hdet_eq]
      exact hu0_lift.mul hUsub_det
    have hM2_lift : IsLiftableMat (R := R) M2 := by
      refine ⟨U2, hU2_det, ?_⟩
      refine Matrix.ext fun i j => ?_
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [U2, Matrix.map_apply, Matrix.of_apply, Fin.cases_zero, hM2_00]
          exact hu0_map
        · simp only [U2, Matrix.map_apply, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
            map_zero, hM2_0s]
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [U2, Matrix.map_apply, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero,
            map_zero, hM2_s0]
        · have hsub_ij : M2 i'.succ j'.succ = (M1.submatrix Fin.succ Fin.succ) i' j' := by
            rw [← hM2_ss]; rfl
          rw [hsub_ij, ← hUsub_map]
          rfl
    have hM_eq : M = Linv * M2 * Rinv := by
      calc M = 1 * M * 1 := by rw [one_mul, mul_one]
        _ = (Linv * L) * M * (Rmat * Rinv) := by
          have hLinvL : Linv * L = 1 := by
            rcases isLiftableMat_inv_of_isLiftableMat hL_lift with ⟨B, _, hBL, hLB⟩
            have hB_eq : B = Linv := by
              calc B = B * 1 := (mul_one B).symm
                _ = B * (L * Linv) := by rw [hLLinv]
                _ = (B * L) * Linv := (Matrix.mul_assoc B L Linv).symm
                _ = 1 * Linv := by rw [hBL]
                _ = Linv := one_mul Linv
            rw [← hB_eq]; exact hBL
          rw [hLinvL, hRRinv]
        _ = Linv * (L * M * Rmat) * Rinv := by simp only [Matrix.mul_assoc]
        _ = Linv * M2 * Rinv := rfl
    rw [hM_eq]
    exact isLiftableMat_mul (isLiftableMat_mul hLinv_lift hM2_lift) hRinv_lift

/- Section 5: Seshadri's Theorem (1958) for R[X] over a 1-dimensional regular local ring -/

private lemma seshadri_init_cover (R : Type) [CommRing R] [IsRegularLocalRing R] [IsDomain R]
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
    {π : R} (hπ_ne : π ≠ 0)
    (hdecomp : ∀ x : R, x ≠ 0 → ∃ (u : R) (k : ℕ), IsUnit u ∧ x = u * π ^ k)
    (P : Type) [AddCommGroup P] [Module R[X] P]
    {N : ℕ} (g : Fin N → P) (hg_surj : Submodule.span R[X] (Set.range g) = ⊤)
    (sec : P →ₗ[R[X]] (Fin N → R[X])) (hsec_inj : Function.Injective sec) :
    ∃ (r M : ℕ) (v0 : Fin r → P),
      LinearIndependent R[X] v0 ∧
      ∀ x : P, (Polynomial.C π) ^ M • x ∈ Submodule.span R[X] (Set.range v0) := by
  classical
  let toK : R →+* K := algebraMap R K
  have htoK_inj : Function.Injective toK := IsFractionRing.injective R K
  let toKX : R[X] →+* K[X] := Polynomial.mapRingHom toK
  have htoKX_inj : Function.Injective toKX := Polynomial.map_injective toK htoK_inj
  have hclear_poly : ∀ f : K[X], ∃ (d : ℕ) (f' : R[X]),
      toKX f' = (Polynomial.C (toK π)) ^ d * f := by
    intro f
    have hclear_coeff : ∀ c : K, ∃ (d : ℕ) (a : R), toK a = (toK π) ^ d * c := by
      intro c
      obtain ⟨⟨a, b⟩, hc⟩ := IsLocalization.surj (nonZeroDivisors R) c
      have hb_ne : (b : R) ≠ 0 := nonZeroDivisors.ne_zero b.2
      rcases hdecomp (b : R) hb_ne with ⟨u, d, hu, hbu⟩
      obtain ⟨uinv, huinv⟩ := hu.exists_left_inv
      refine ⟨d, uinv * a, ?_⟩
      have hmul : toK (u * π ^ d) * c = toK a := by
        simpa only [← hbu, mul_comm] using hc
      calc toK (uinv * a) = toK uinv * toK a := map_mul toK uinv a
        _ = toK uinv * (toK (u * π ^ d) * c) := by rw [hmul]
        _ = (toK uinv * toK u) * (toK π) ^ d * c := by rw [map_mul, map_pow]; ring
        _ = toK (uinv * u) * (toK π) ^ d * c := by rw [← map_mul]
        _ = (toK π) ^ d * c := by rw [huinv, map_one, one_mul]
    have hfin : ∀ i ∈ f.support, ∃ (d : ℕ) (a : R), toK a = (toK π) ^ d * f.coeff i :=
      fun i _ => hclear_coeff (f.coeff i)
    choose dFun aFun haFun using hfin
    let D : ℕ := f.support.sup fun i => if hi : i ∈ f.support then dFun i hi else 0
    let f' : R[X] := ∑ i ∈ f.support,
      if hi : i ∈ f.support then
        Polynomial.monomial i (π ^ (D - dFun i hi) * aFun i hi)
      else 0
    refine ⟨D, f', ?_⟩
    ext j
    simp only [toKX, Polynomial.coe_mapRingHom, Polynomial.coeff_map, f',
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, ← Polynomial.C_pow]
    by_cases hj : j ∈ f.support
    · rw [map_sum, Finset.sum_eq_single j]
      · simp only [hj, ↓reduceDIte, Polynomial.coeff_monomial, ↓reduceIte, map_mul, map_pow]
        have hdle : dFun j hj ≤ D := by
          have hle := Finset.le_sup (f := fun i => if hi : i ∈ f.support then dFun i hi else 0) hj
          simpa only [hj, ↓reduceDIte] using hle
        rw [haFun j hj, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hdle]
      · intro i hi hij
        simp only [hi, ↓reduceDIte, Polynomial.coeff_monomial, hij, ↓reduceIte, map_zero]
      · intro hnot; exact absurd hj hnot
    · have hf0 : f.coeff j = 0 := Polynomial.notMem_support_iff.mp hj
      rw [hf0, mul_zero, map_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp only [hi, ↓reduceDIte, Polynomial.coeff_monomial, hij, ↓reduceIte, map_zero]
  let toPK : P → (Fin N → K[X]) := fun x j => toKX (sec x j)
  have htoPK_add : ∀ x y : P, toPK (x + y) = toPK x + toPK y := fun x y => by
    funext j; simp only [toPK, map_add, Pi.add_apply]
  have htoPK_smul : ∀ (a : R[X]) (x : P), toPK (a • x) = toKX a • toPK x := fun a x => by
    funext j; simp only [toPK, map_smul, Pi.smul_apply, smul_eq_mul, map_mul]
  have htoPK_sum : ∀ {k : ℕ} (s : Finset (Fin k)) (f : Fin k → P),
      toPK (∑ i ∈ s, f i) = ∑ i ∈ s, toPK (f i) := by
    intro k s f
    funext j
    simp only [toPK, map_sum, Finset.sum_apply]
  have htoPK_inj : Function.Injective toPK := fun x y hxy =>
    hsec_inj (funext fun j => htoKX_inj (congrFun hxy j))
  let PK : Submodule K[X] (Fin N → K[X]) := Submodule.span K[X] (Set.range toPK)
  have : Module.Finite K[X] PK := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian PK)
  have hPK_tf : Module.IsTorsionFree K[X] PK := inferInstance
  have : Module.Free K[X] PK :=
    (Module.free_iff_isTorsionFree (R := K[X]) (M := PK)).mpr hPK_tf
  let bK_raw := Module.Free.chooseBasis K[X] PK
  let r := Fintype.card (Module.Free.ChooseBasisIndex K[X] PK)
  let bK : Module.Basis (Fin r) K[X] PK :=
    bK_raw.reindex (Fintype.equivFin (Module.Free.ChooseBasisIndex K[X] PK))
  have hclear_PK : ∀ y : PK, ∃ (d : ℕ) (x : P),
      toPK x = (Polynomial.C (toK π)) ^ d • (y : Fin N → K[X]) := by
    intro ⟨y, hy⟩
    induction hy using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨x, rfl⟩
      exact ⟨0, x, by rw [pow_zero, one_smul]⟩
    | zero =>
      exact ⟨0, 0, by funext j; simp only [toPK, map_zero, Pi.zero_apply, smul_zero]⟩
    | add z1 z2 _ _ ih1 ih2 =>
      rcases ih1 with ⟨d1, x1, hx1⟩
      rcases ih2 with ⟨d2, x2, hx2⟩
      let D := max d1 d2
      refine ⟨D, (Polynomial.C π) ^ (D - d1) • x1 + (Polynomial.C π) ^ (D - d2) • x2, ?_⟩
      rw [htoPK_add, htoPK_smul, htoPK_smul, hx1, hx2, smul_smul, smul_smul, smul_add]
      have hCpi : toKX (Polynomial.C π) = Polynomial.C (toK π) := Polynomial.map_C toK
      rw [map_pow, map_pow, hCpi, ← pow_add, ← pow_add,
        Nat.sub_add_cancel (le_max_left d1 d2), Nat.sub_add_cancel (le_max_right d1 d2)]
    | smul f z _ ih =>
      rcases ih with ⟨d1, x1, hx1⟩
      rcases hclear_poly f with ⟨d2, f', hf'⟩
      refine ⟨d2 + d1, f' • x1, ?_⟩
      rw [htoPK_smul, hx1, hf', smul_smul, pow_add]
      calc ((Polynomial.C (toK π)) ^ d2 * f * (Polynomial.C (toK π)) ^ d1) • z
          = (((Polynomial.C (toK π)) ^ d2 * (Polynomial.C (toK π)) ^ d1) * f) • z := by
            congr 1; ring
        _ = ((Polynomial.C (toK π)) ^ d2 * (Polynomial.C (toK π)) ^ d1) • (f • z) :=
            mul_smul _ _ _
  choose dB vB hvB using fun j : Fin r => hclear_PK (bK j)
  let D0 : ℕ := Finset.univ.sup dB
  let v0 : Fin r → P := fun j => (Polynomial.C π) ^ (D0 - dB j) • vB j
  have hv0_eq : ∀ j : Fin r,
      toPK (v0 j) = (Polynomial.C (toK π)) ^ D0 • (bK j : Fin N → K[X]) := fun j => by
    simp only [v0, htoPK_smul, hvB j, smul_smul, map_pow]
    have hCpi : toKX (Polynomial.C π) = Polynomial.C (toK π) := Polynomial.map_C toK
    rw [hCpi, ← pow_add, Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ j))]
  have hpiK_ne : (toK π : K) ≠ 0 := fun h => hπ_ne (htoK_inj (h.trans (map_zero toK).symm))
  have hCpiK_unit : IsUnit ((Polynomial.C (toK π)) ^ D0 : K[X]) :=
    (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hpiK_ne)).pow D0
  have hv0_li : LinearIndependent R[X] v0 := by
    rw [linearIndependent_iff']
    intro s c hsum i hi
    have hsumK : ∑ j ∈ s, (toKX (c j) * (Polynomial.C (toK π)) ^ D0) • bK j = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
      have h1 : toPK (∑ j ∈ s, c j • v0 j) = 0 := by
        rw [hsum]; funext a; simp only [toPK, map_zero, Pi.zero_apply]
      have h2 : ∑ j ∈ s, toPK (c j • v0 j) = 0 := (htoPK_sum s (fun j => c j • v0 j)).symm.trans h1
      rw [← h2]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (toKX (c j) * (Polynomial.C (toK π)) ^ D0) • (bK j : Fin N → K[X]) = toPK (c j • v0 j)
      rw [htoPK_smul, hv0_eq j, smul_smul]
    have h0 := (linearIndependent_iff'.mp bK.linearIndependent) s _ hsumK i hi
    have hci0 : toKX (c i) = 0 := (mul_eq_zero.mp h0).resolve_right hCpiK_unit.ne_zero
    exact htoKX_inj (hci0.trans (map_zero toKX).symm)
  obtain ⟨piInv, hpiInv⟩ := hCpiK_unit.exists_left_inv
  have hclear_gen : ∀ l : Fin N, ∃ (m : ℕ),
      (Polynomial.C π) ^ m • g l ∈ Submodule.span R[X] (Set.range v0) := by
    intro l
    let glPK : PK := ⟨toPK (g l), Submodule.subset_span ⟨g l, rfl⟩⟩
    let coords : Fin r → K[X] := fun j => piInv * bK.repr glPK j
    have hgen_eq : toPK (g l) = ∑ j : Fin r, coords j • toPK (v0 j) := by
      have hrepr : (glPK : Fin N → K[X]) = ∑ j : Fin r, bK.repr glPK j • (bK j : Fin N → K[X]) := by
        have h := congrArg Subtype.val (bK.sum_repr glPK).symm
        simpa only [Submodule.coe_sum, SetLike.val_smul] using h
      change (glPK : Fin N → K[X]) = _
      rw [hrepr]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hv0_eq j, smul_smul]
      simp only [coords]
      have h1 : piInv * bK.repr glPK j * (Polynomial.C (toK π)) ^ D0 = bK.repr glPK j := by
        calc piInv * bK.repr glPK j * (Polynomial.C (toK π)) ^ D0
            = (piInv * (Polynomial.C (toK π)) ^ D0) * bK.repr glPK j := by ring
          _ = bK.repr glPK j := by rw [hpiInv, one_mul]
      rw [h1]
    choose dC fC hfC using fun j : Fin r => hclear_poly (coords j)
    let M0 : ℕ := Finset.univ.sup dC
    refine ⟨M0, ?_⟩
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun j => (Polynomial.C π) ^ (M0 - dC j) * fC j, ?_⟩
    have hCpi : toKX (Polynomial.C π) = Polynomial.C (toK π) := Polynomial.map_C toK
    apply htoPK_inj
    rw [htoPK_smul, htoPK_sum Finset.univ (fun j => ((Polynomial.C π) ^ (M0 - dC j) * fC j) • v0 j),
      map_pow, hCpi, hgen_eq, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [htoPK_smul, smul_smul, map_mul, map_pow, hCpi, hfC j, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ j))]
  choose mG hmG using hclear_gen
  let M_init : ℕ := Finset.univ.sup mG
  refine ⟨r, M_init, v0, hv0_li, ?_⟩
  intro x
  have hx : x ∈ Submodule.span R[X] (Set.range g) := hg_surj.symm ▸ trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨l, rfl⟩
    have hle : mG l ≤ M_init := Finset.le_sup (Finset.mem_univ l)
    have hpow : (Polynomial.C π) ^ M_init =
        (Polynomial.C π) ^ (M_init - mG l) * (Polynomial.C π) ^ (mG l) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hpow, mul_smul]
    exact Submodule.smul_mem _ _ (hmG l)
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add y z _ _ ihy ihz => rw [smul_add]; exact Submodule.add_mem _ ihy ihz
  | smul a y _ ihy =>
    rw [smul_comm]
    exact Submodule.smul_mem _ a ihy

private lemma seshadri_descent_step (R : Type) [CommRing R] [IsRegularLocalRing R] [IsDomain R]
    {π : R} (hπ_span : maximalIdeal R = Ideal.span {π}) (hπ_ne : π ≠ 0)
    (P : Type) [AddCommGroup P] [Module R[X] P]
    {N r m : ℕ} (surjMap : (Fin N → R[X]) →ₗ[R[X]] P)
    (sec : P →ₗ[R[X]] (Fin N → R[X])) (hsec_left : ∀ x : P, surjMap (sec x) = x)
    (hpi_tf : ∀ x : P, Polynomial.C π • x = 0 → x = 0)
    (v : Fin r → P) (hv_li : LinearIndependent R[X] v)
    (hcov : ∀ x : P, (Polynomial.C π) ^ (m + 1) • x ∈ Submodule.span R[X] (Set.range v)) :
    ∃ v' : Fin r → P, LinearIndependent R[X] v' ∧
      ∀ x : P, (Polynomial.C π) ^ m • x ∈ Submodule.span R[X] (Set.range v') := by
  classical
  have hCpi_ne : (Polynomial.C π : R[X]) ≠ 0 := fun h0 => hπ_ne (Polynomial.C_eq_zero.mp h0)
  let k := ResidueField R
  let phi : R[X] →+* k[X] := Polynomial.mapRingHom (residue R)
  let toBar : P → (Fin N → k[X]) := fun x j => phi (sec x j)
  have htoBar_smul : ∀ (a : R[X]) (x : P), toBar (a • x) = phi a • toBar x := fun a x => by
    funext j; simp only [toBar, map_smul, Pi.smul_apply, smul_eq_mul, map_mul]
  have htoBar_sum : ∀ (s : Finset (Fin r)) (f : Fin r → P),
      toBar (∑ i ∈ s, f i) = ∑ i ∈ s, toBar (f i) := by
    intro s f
    funext j
    simp only [toBar, map_sum, Finset.sum_apply]
  have hphi_ker : ∀ f : R[X], phi f = 0 → ∃ f' : R[X], f = Polynomial.C π * f' := by
    intro f hf
    have hcoeff : ∀ n : ℕ, ∃ a : R, f.coeff n = π * a := fun n => by
      have h0 : residue R (f.coeff n) = 0 := by
        have := congrArg (fun p : k[X] => p.coeff n) hf
        simpa only [phi, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero] using this
      have hmem : f.coeff n ∈ maximalIdeal R := Ideal.Quotient.eq_zero_iff_mem.mp h0
      rw [hπ_span, Ideal.mem_span_singleton] at hmem
      exact hmem
    choose aCoeff haCoeff using hcoeff
    let f' : R[X] := ∑ n ∈ f.support, Polynomial.monomial n (aCoeff n)
    refine ⟨f', ?_⟩
    ext n
    simp only [f', Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    by_cases hn : n ∈ f.support
    · rw [Finset.sum_eq_single n]
      · simp only [Polynomial.coeff_monomial, ↓reduceIte, haCoeff n]
      · intro i _ hin; simp only [Polynomial.coeff_monomial, hin, ↓reduceIte]
      · intro hnot; exact absurd hn hnot
    · have hf0 : f.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
      rw [hf0]
      have hsum0 : ∑ i ∈ f.support, (Polynomial.monomial i (aCoeff i)).coeff n = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hin : i ≠ n := fun h => hn (h ▸ hi)
        simp only [Polynomial.coeff_monomial, hin, ↓reduceIte]
      rw [hsum0, mul_zero]
  have hbar_ker : ∀ x : P, toBar x = 0 → ∃ x' : P, x = Polynomial.C π • x' := by
    intro x hx
    have hsec0 : ∀ j : Fin N, phi (sec x j) = 0 := fun j => congrFun hx j
    choose c' hc' using fun j => hphi_ker (sec x j) (hsec0 j)
    refine ⟨surjMap c', ?_⟩
    have hsec_eq : sec x = Polynomial.C π • c' := funext fun j => hc' j
    calc x = surjMap (sec x) := (hsec_left x).symm
      _ = surjMap (Polynomial.C π • c') := by rw [hsec_eq]
      _ = Polynomial.C π • surjMap c' := map_smul surjMap (Polynomial.C π) c'
  have hbar_pi : ∀ x : P, toBar (Polynomial.C π • x) = 0 := fun x => by
    rw [htoBar_smul]
    have h0 : phi (Polynomial.C π) = 0 := by
      simp only [phi, Polynomial.coe_mapRingHom, Polynomial.map_C]
      have hmem : π ∈ maximalIdeal R := by rw [hπ_span]; exact Ideal.subset_span rfl
      change Polynomial.C (Ideal.Quotient.mk (maximalIdeal R) π) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
    rw [h0, zero_smul]
  let psi : (Fin r → k[X]) →ₗ[k[X]] (Fin N → k[X]) :=
    Fintype.linearCombination k[X] (fun j : Fin r => toBar (v j))
  let Msub : Submodule k[X] (Fin N → k[X]) := LinearMap.range psi
  let Ksub : Submodule k[X] (Fin r → k[X]) := LinearMap.ker psi
  have : Module.Finite k[X] Msub :=
    Module.Finite.of_surjective psi.rangeRestrict psi.surjective_rangeRestrict
  have : Module.Free k[X] Msub :=
    (Module.free_iff_isTorsionFree (R := k[X]) (M := Msub)).mpr inferInstance
  have : Module.Projective k[X] Msub := Module.Projective.of_free
  obtain ⟨sMap, hsMap⟩ := Module.projective_lifting_property psi.rangeRestrict LinearMap.id
    psi.surjective_rangeRestrict
  let Bsub : Submodule k[X] (Fin r → k[X]) := LinearMap.range sMap
  have hcompl : IsCompl Ksub Bsub := by
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff, eq_bot_iff]
      intro w ⟨hwK, hwB⟩
      rcases hwB with ⟨y, rfl⟩
      have hy0 : psi.rangeRestrict (sMap y) = 0 := Subtype.ext hwK
      have hy_eq : psi.rangeRestrict (sMap y) = y := congrFun (congrArg DFunLike.coe hsMap) y
      rw [hy_eq] at hy0
      rw [hy0, map_zero]
      exact Submodule.zero_mem _
    · rw [codisjoint_iff, eq_top_iff]
      intro w _
      let wB := sMap (psi.rangeRestrict w)
      let wK := w - wB
      have hwK : wK ∈ Ksub := by
        change psi (w - wB) = 0
        rw [map_sub, sub_eq_zero]
        have h1 : psi.rangeRestrict wB = psi.rangeRestrict w :=
          congrFun (congrArg DFunLike.coe hsMap) (psi.rangeRestrict w)
        exact (congrArg Subtype.val h1).symm
      have hwB : wB ∈ Bsub := ⟨psi.rangeRestrict w, rfl⟩
      have hsum : w = wK + wB := (sub_add_cancel w wB).symm
      rw [hsum]
      exact Submodule.add_mem_sup hwK hwB
  have : Module.Finite k[X] Ksub := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian Ksub)
  have : Module.Finite k[X] Bsub := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian Bsub)
  have : Module.Free k[X] Ksub :=
    (Module.free_iff_isTorsionFree (R := k[X]) (M := Ksub)).mpr inferInstance
  have : Module.Free k[X] Bsub :=
    (Module.free_iff_isTorsionFree (R := k[X]) (M := Bsub)).mpr inferInstance
  let bKsub_raw := Module.Free.chooseBasis k[X] Ksub
  let bBsub_raw := Module.Free.chooseBasis k[X] Bsub
  let t := Fintype.card (Module.Free.ChooseBasisIndex k[X] Ksub)
  let s := Fintype.card (Module.Free.ChooseBasisIndex k[X] Bsub)
  let bKsub : Module.Basis (Fin t) k[X] Ksub := bKsub_raw.reindex (Fintype.equivFin _)
  let bBsub : Module.Basis (Fin s) k[X] Bsub := bBsub_raw.reindex (Fintype.equivFin _)
  let eProd : (Ksub × Bsub) ≃ₗ[k[X]] (Fin r → k[X]) :=
    Submodule.prodEquivOfIsCompl Ksub Bsub hcompl
  let bSum : Module.Basis (Fin t ⊕ Fin s) k[X] (Fin r → k[X]) :=
    (bKsub.prod bBsub).map eProd
  have hts : t + s = r := by
    have hcard := bSum.mk_eq_rank''
    have hcard2 := (Pi.basisFun k[X] (Fin r)).mk_eq_rank''
    have h1 : Cardinal.mk (Fin t ⊕ Fin s) = Cardinal.mk (Fin r) := hcard.trans hcard2.symm
    have h2 : ((t + s : ℕ) : Cardinal) = (r : Cardinal) := by
      simpa only [Cardinal.mk_fintype, Fintype.card_sum, Fintype.card_fin] using h1
    exact Nat.cast_injective h2
  let idxEquiv : Fin t ⊕ Fin s ≃ Fin r := finSumFinEquiv.trans (finCongr hts)
  let bNew : Module.Basis (Fin r) k[X] (Fin r → k[X]) := bSum.reindex idxEquiv
  let Mmat : Matrix (Fin r) (Fin r) k[X] := (Pi.basisFun k[X] (Fin r)).toMatrix bNew
  have hMmat_det : IsUnit Mmat.det := by
    have hinv : Mmat * bNew.toMatrix (Pi.basisFun k[X] (Fin r)) = 1 :=
      Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun k[X] (Fin r)) bNew
    have hdet1 : Mmat.det * (bNew.toMatrix (Pi.basisFun k[X] (Fin r))).det = 1 := by
      rw [← Matrix.det_mul, hinv, Matrix.det_one]
    exact isUnit_of_mul_eq_one_comm _ _ hdet1
  obtain ⟨U, hU_det, hU_map⟩ := isLiftableMat_of_isUnit_det (R := R) Mmat hMmat_det
  let Uinv : Matrix (Fin r) (Fin r) R[X] := U⁻¹
  have hUinvU : Uinv * U = 1 := Matrix.nonsing_inv_mul U hU_det
  have hUUinv : U * Uinv = 1 := Matrix.mul_nonsing_inv U hU_det
  let w : Fin r → P := fun i => ∑ j : Fin r, U j i • v j
  have hw_li : LinearIndependent R[X] w := by
    rw [linearIndependent_iff']
    intro S c hsum i hi
    have hsum_v : ∑ j : Fin r, (∑ a ∈ S, c a * U j a) • v j = 0 := by
      calc ∑ j : Fin r, (∑ a ∈ S, c a * U j a) • v j
          = ∑ j : Fin r, ∑ a ∈ S, (c a * U j a) • v j :=
            Finset.sum_congr rfl fun j _ => Finset.sum_smul
        _ = ∑ a ∈ S, ∑ j : Fin r, (c a * U j a) • v j := Finset.sum_comm
        _ = ∑ a ∈ S, c a • w a :=
            Finset.sum_congr rfl fun a _ => by simp only [w, Finset.smul_sum, mul_smul]
        _ = 0 := hsum
    have hcoeff0 : ∀ j : Fin r, ∑ a ∈ S, c a * U j a = 0 := fun j =>
      (linearIndependent_iff'.mp hv_li) Finset.univ _ hsum_v j (Finset.mem_univ j)
    have hci : c i = ∑ j : Fin r, Uinv i j * (∑ a ∈ S, c a * U j a) := by
      calc c i
          = ∑ a ∈ S, (if i = a then (1 : R[X]) else 0) * c a := by
            rw [Finset.sum_eq_single i]
            · simp only [↓reduceIte, one_mul]
            · intro a _ hai; simp only [hai.symm, ↓reduceIte, zero_mul]
            · intro hnot; exact absurd hi hnot
        _ = ∑ a ∈ S, (∑ j : Fin r, Uinv i j * U j a) * c a := by
            refine Finset.sum_congr rfl fun a _ => ?_
            have hia : (Uinv * U) i a = (1 : Matrix (Fin r) (Fin r) R[X]) i a :=
              congrFun (congrFun hUinvU i) a
            simpa only [Matrix.mul_apply, Matrix.one_apply] using congrArg (· * c a) hia.symm
        _ = ∑ j : Fin r, ∑ a ∈ S, (Uinv i j * U j a) * c a := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
        _ = ∑ j : Fin r, Uinv i j * (∑ a ∈ S, c a * U j a) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
    rw [hci]
    exact Finset.sum_eq_zero fun j _ => by rw [hcoeff0 j, mul_zero]
  have hw_span : Submodule.span R[X] (Set.range v) = Submodule.span R[X] (Set.range w) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      change v j ∈ Submodule.span R[X] (Set.range w)
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun i => Uinv i j, ?_⟩
      calc ∑ i : Fin r, Uinv i j • w i
          = ∑ i : Fin r, ∑ a : Fin r, (Uinv i j * U a i) • v a :=
            Finset.sum_congr rfl fun i _ => by simp only [w, Finset.smul_sum, mul_smul]
        _ = ∑ a : Fin r, (∑ i : Fin r, U a i * Uinv i j) • v a := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun i _ => by rw [mul_comm]
        _ = ∑ a : Fin r, (if a = j then (1 : R[X]) else 0) • v a := by
            refine Finset.sum_congr rfl fun a _ => ?_
            have haj : (U * Uinv) a j = (1 : Matrix (Fin r) (Fin r) R[X]) a j :=
              congrFun (congrFun hUUinv a) j
            simpa only [Matrix.mul_apply, Matrix.one_apply] using congrArg (· • v a) haj
        _ = v j := by
            rw [Finset.sum_eq_single j]
            · simp only [↓reduceIte, one_smul]
            · intro a _ haj; simp only [haj, ↓reduceIte, zero_smul]
            · intro hj; exact absurd (Finset.mem_univ j) hj
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hw_bar : ∀ i : Fin r, toBar (w i) = psi (bNew i) := fun i => by
    simp only [w, psi, Fintype.linearCombination_apply]
    calc toBar (∑ j : Fin r, U j i • v j)
        = ∑ j : Fin r, toBar (U j i • v j) := htoBar_sum Finset.univ (fun j => U j i • v j)
      _ = ∑ j : Fin r, bNew i j • toBar (v j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [htoBar_smul]
          have hUji : phi (U j i) = bNew i j := by
            have h1 : (U.map phi) j i = Mmat j i := congrFun (congrFun hU_map j) i
            simpa only [Matrix.map_apply, Mmat, Module.Basis.toMatrix_apply, Pi.basisFun_repr] using h1
          rw [hUji]
  have hbNew_lt : ∀ (i : Fin r), i.1 < t → bNew i ∈ Ksub := fun i hi => by
    have hidx : idxEquiv.symm i = Sum.inl ⟨i.1, hi⟩ := by
      apply idxEquiv.injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      simp only [idxEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
        finSumFinEquiv_apply_left, Fin.val_castAdd]
    simp only [bNew, Module.Basis.reindex_apply, hidx, bSum, Module.Basis.map_apply,
      Module.Basis.prod_apply, LinearMap.coe_inl, eProd]
    change (bKsub ⟨i.1, hi⟩ : Fin r → k[X]) + 0 ∈ Ksub
    rw [add_zero]
    exact (bKsub ⟨i.1, hi⟩).2
  have hbNew_ge : ∀ (i : Fin r), t ≤ i.1 → bNew i ∈ Bsub := fun i hi => by
    have his : i.1 - t < s := by have := i.2; omega
    have hidx : idxEquiv.symm i = Sum.inr ⟨i.1 - t, his⟩ := by
      apply idxEquiv.injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      simp only [idxEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
        finSumFinEquiv_apply_right, Fin.val_natAdd]
      omega
    simp only [bNew, Module.Basis.reindex_apply, hidx, bSum, Module.Basis.map_apply,
      Module.Basis.prod_apply, LinearMap.coe_inr, eProd]
    change 0 + (bBsub ⟨i.1 - t, his⟩ : Fin r → k[X]) ∈ Bsub
    rw [zero_add]
    exact (bBsub ⟨i.1 - t, his⟩).2
  have hw_div : ∀ (i : Fin r), i.1 < t → ∃ x' : P, w i = Polynomial.C π • x' := fun i hi => by
    apply hbar_ker
    rw [hw_bar i]
    exact hbNew_lt i hi
  let v' : Fin r → P := fun i =>
    if hi : i.1 < t then Classical.choose (hw_div i hi) else w i
  have hv'_mul : ∀ (i : Fin r) (hi : i.1 < t), Polynomial.C π • v' i = w i := fun i hi => by
    simp only [v', hi, ↓reduceDIte]
    exact (Classical.choose_spec (hw_div i hi)).symm
  refine ⟨v', ?_, ?_⟩
  · rw [linearIndependent_iff']
    intro S c hsum i hi
    have hsum_w : ∑ a ∈ S, (if a.1 < t then c a else Polynomial.C π * c a) • w a = 0 := by
      have hmul := congrArg (fun y : P => Polynomial.C π • y) hsum
      rw [smul_zero, Finset.smul_sum] at hmul
      convert hmul using 1
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hat : a.1 < t
      · simp only [hat, ↓reduceIte]
        rw [smul_comm, hv'_mul a hat]
      · simp only [hat, ↓reduceIte, v', ↓reduceDIte, mul_smul]
    have h0 := (linearIndependent_iff'.mp hw_li) S _ hsum_w i hi
    by_cases hit : i.1 < t
    · simpa only [hit, ↓reduceIte] using h0
    · simp only [hit, ↓reduceIte] at h0
      exact (mul_eq_zero.mp h0).resolve_left hCpi_ne
  · intro x
    have hx_w : Polynomial.C π • ((Polynomial.C π) ^ m • x) ∈ Submodule.span R[X] (Set.range w) := by
      rw [← hw_span, ← smul_assoc, smul_eq_mul, ← pow_succ']
      exact hcov x
    rw [Submodule.mem_span_range_iff_exists_fun] at hx_w
    rcases hx_w with ⟨c, hc⟩
    have hbar0 : psi (∑ i : Fin r, phi (c i) • bNew i) = 0 := by
      rw [map_sum]
      have hsum_bar : ∑ i : Fin r, psi (phi (c i) • bNew i) =
          toBar (∑ i : Fin r, c i • w i) := by
        rw [htoBar_sum Finset.univ (fun i => c i • w i)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, ← hw_bar i, htoBar_smul]
      rw [hsum_bar, hc, hbar_pi]
    have hB_in_K : ∑ i ∈ Finset.univ.filter (fun i : Fin r => ¬ i.1 < t),
        phi (c i) • bNew i ∈ Ksub := by
      change psi _ = 0
      have hsplit : ∑ i : Fin r, phi (c i) • bNew i =
          (∑ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < t), phi (c i) • bNew i) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin r => ¬ i.1 < t), phi (c i) • bNew i) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin r => i.1 < t) _).symm
      rw [hsplit, map_add] at hbar0
      have hK0 : psi (∑ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < t),
          phi (c i) • bNew i) = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [map_smul]
        have hmem : bNew i ∈ Ksub := hbNew_lt i (Finset.mem_filter.mp hi).2
        change phi (c i) • psi (bNew i) = 0
        rw [hmem, smul_zero]
      rw [hK0, zero_add] at hbar0
      exact hbar0
    have hB_in_B : ∑ i ∈ Finset.univ.filter (fun i : Fin r => ¬ i.1 < t),
        phi (c i) • bNew i ∈ Bsub :=
      Submodule.sum_mem _ fun i hi =>
        Submodule.smul_mem _ _ (hbNew_ge i (Nat.le_of_not_lt (Finset.mem_filter.mp hi).2))
    have hB_zero : ∑ i ∈ Finset.univ.filter (fun i : Fin r => ¬ i.1 < t),
        phi (c i) • bNew i = 0 := by
      have hmem : _ ∈ Ksub ⊓ Bsub := ⟨hB_in_K, hB_in_B⟩
      rw [hcompl.inf_eq_bot] at hmem
      exact hmem
    have hphi_ge : ∀ (i : Fin r), ¬ i.1 < t → phi (c i) = 0 := fun i hi =>
      (linearIndependent_iff'.mp bNew.linearIndependent)
        (Finset.univ.filter fun i : Fin r => ¬ i.1 < t)
        (fun i => phi (c i)) hB_zero i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    have hc_div : ∀ (i : Fin r), ¬ i.1 < t → ∃ d : R[X], c i = Polynomial.C π * d :=
      fun i hi => hphi_ker (c i) (hphi_ge i hi)
    let c' : Fin r → R[X] := fun i =>
      if hi : i.1 < t then c i else Classical.choose (hc_div i hi)
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨c', ?_⟩
    apply sub_eq_zero.mp
    apply hpi_tf
    rw [smul_sub]
    apply sub_eq_zero.mpr
    rw [← hc, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hit : i.1 < t
    · simp only [c', hit, ↓reduceDIte]
      rw [smul_comm, hv'_mul i hit]
    · simp only [c', hit, ↓reduceDIte, v', ← mul_smul]
      rw [(Classical.choose_spec (hc_div i hit)).symm]

private lemma free_polynomial_of_dvr (R : Type) [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R = 1)
    (P : Type) [AddCommGroup P] [Module R[X] P]
    [Module.Finite R[X] P] [Module.Projective R[X] P] :
    Module.Free R[X] P := by
  obtain ⟨π, hπ_span, hπ_ne, hdecomp, hdom⟩ := exists_uniformizer_of_dim_one R hdim
  have : IsDomain R := hdom
  obtain ⟨N, g, hg_surj⟩ := Module.Finite.exists_fin (R := R[X]) (M := P)
  let surjMap : (Fin N → R[X]) →ₗ[R[X]] P := Fintype.linearCombination R[X] g
  have hsurj : Function.Surjective surjMap := by
    intro x
    have hx : x ∈ Submodule.span R[X] (Set.range g) := hg_surj.symm ▸ trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    rcases hx with ⟨c, hc⟩
    exact ⟨c, hc⟩
  obtain ⟨sec, hsec⟩ := Module.projective_lifting_property surjMap LinearMap.id hsurj
  have hsec_left : ∀ x : P, surjMap (sec x) = x := fun x =>
    congrFun (congrArg DFunLike.coe hsec) x
  have hsec_inj : Function.Injective sec := Function.LeftInverse.injective hsec_left
  have hCpi_ne : (Polynomial.C π : R[X]) ≠ 0 := fun h0 => hπ_ne (Polynomial.C_eq_zero.mp h0)
  have hpi_tf : ∀ (x : P), Polynomial.C π • x = 0 → x = 0 := fun x hx => by
    apply hsec_inj
    rw [map_zero]
    funext j
    have h0 : (Polynomial.C π : R[X]) * sec x j = 0 := by
      have h1 := congrFun (map_smul sec (Polynomial.C π) x) j
      rw [hx, map_zero] at h1
      simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h1.symm
    exact (mul_eq_zero.mp h0).resolve_left hCpi_ne
  obtain ⟨r, M_init, v0, hv0_li, hinit_cov⟩ :=
    seshadri_init_cover R (FractionRing R) hπ_ne hdecomp P g hg_surj sec hsec_inj
  suffices hdesc : ∀ (m : ℕ) (v : Fin r → P),
      LinearIndependent R[X] v →
      (∀ x : P, (Polynomial.C π) ^ m • x ∈ Submodule.span R[X] (Set.range v)) →
      Module.Free R[X] P by
    exact hdesc M_init v0 hv0_li hinit_cov
  intro m
  induction m with
  | zero =>
    intro v hv_li hcov
    have htop : Submodule.span R[X] (Set.range v) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      simpa only [pow_zero, one_smul] using hcov x
    exact Module.Free.of_basis (Module.Basis.mk hv_li (le_of_eq htop.symm))
  | succ m ih =>
    intro v hv_li hcov
    obtain ⟨v', hv'_li, hv'_cov⟩ :=
      seshadri_descent_step R hπ_span hπ_ne P surjMap sec hsec_left hpi_tf v hv_li hcov
    exact ih v' hv'_li hv'_cov

private lemma free_mvPolynomial_one_of_dim_one (R : Type) [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R = 1)
    (P : Type) [AddCommGroup P] [Module (MvPolynomial (Fin 1) R) P]
    [Module.Finite (MvPolynomial (Fin 1) R) P] [Module.Projective (MvPolynomial (Fin 1) R) P] :
    Module.Free (MvPolynomial (Fin 1) R) P := by
  let e1 : MvPolynomial (Fin 1) R ≃+* R[X] := (MvPolynomial.uniqueAlgEquiv R (Fin 1)).toRingEquiv
  have : Module.Finite R[X] (Along e1 P) := along_finite e1 P
  have : Module.Projective R[X] (Along e1 P) := along_projective e1 P
  have : Module.Free R[X] (Along e1 P) := free_polynomial_of_dvr R hdim (Along e1 P)
  exact free_of_along_free e1 P

private lemma free_polynomial_of_field (F : Type) [Field F]
    (P : Type) [AddCommGroup P] [Module F[X] P]
    [Module.Finite F[X] P] [Module.Projective F[X] P] :
    Module.Free F[X] P := by
  obtain ⟨N, g, hg_surj⟩ := Module.Finite.exists_fin (R := F[X]) (M := P)
  let surjMap : (Fin N → F[X]) →ₗ[F[X]] P := Fintype.linearCombination F[X] g
  have hsurj : Function.Surjective surjMap := by
    intro x
    have hx : x ∈ Submodule.span F[X] (Set.range g) := hg_surj.symm ▸ trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    rcases hx with ⟨c, hc⟩
    exact ⟨c, hc⟩
  obtain ⟨sec, hsec⟩ := Module.projective_lifting_property surjMap LinearMap.id hsurj
  have hsec_inj : Function.Injective sec :=
    Function.LeftInverse.injective (g := surjMap) fun x => congrFun (congrArg DFunLike.coe hsec) x
  have htf : Module.IsTorsionFree F[X] P := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun {c x} hcx => ?_
    by_cases hc : c = 0
    · exact Or.inl hc
    · right
      apply hsec_inj
      rw [map_zero]
      funext j
      have h1 := congrFun (map_smul sec c x) j
      rw [hcx, map_zero] at h1
      have h0 : c * sec x j = 0 := by
        simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h1.symm
      exact (mul_eq_zero.mp h0).resolve_left hc
  exact (Module.free_iff_isTorsionFree (R := F[X]) (M := P)).mpr htf

private lemma free_mvPolynomial_one_of_dim_zero (R : Type) [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R = 0)
    (P : Type) [AddCommGroup P] [Module (MvPolynomial (Fin 1) R) P]
    [Module.Finite (MvPolynomial (Fin 1) R) P] [Module.Projective (MvPolynomial (Fin 1) R) P] :
    Module.Free (MvPolynomial (Fin 1) R) P := by
  have hf : IsField R := isField_of_isRegularLocalRing_dim_zero R hdim
  have hbot : maximalIdeal R = ⊥ := isField_iff_maximalIdeal_eq.mp hf
  have hbij : Function.Bijective (residue R) := by
    refine ⟨?_, Ideal.Quotient.mk_surjective⟩
    intro a b hab
    have hsub : residue R (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have hmem : a - b ∈ maximalIdeal R := Ideal.Quotient.eq_zero_iff_mem.mp hsub
    rw [hbot] at hmem
    exact sub_eq_zero.mp hmem
  let eK : R ≃+* ResidueField R := RingEquiv.ofBijective (residue R) hbij
  let e1 : MvPolynomial (Fin 1) R ≃+* (ResidueField R)[X] :=
    (MvPolynomial.mapEquiv (Fin 1) eK).trans
      (MvPolynomial.uniqueAlgEquiv (ResidueField R) (Fin 1)).toRingEquiv
  have : Module.Finite (ResidueField R)[X] (Along e1 P) := along_finite e1 P
  have : Module.Projective (ResidueField R)[X] (Along e1 P) := along_projective e1 P
  have : Module.Free (ResidueField R)[X] (Along e1 P) :=
    free_polynomial_of_field (ResidueField R) (Along e1 P)
  exact free_of_along_free e1 P

/- Section 6: Local-ring contradiction (n = 0) and kernel-freeness automorphism criterion -/

private lemma not_nonunit_surj_of_isLocalRing {A : Type} [CommRing A] [IsLocalRing A]
    {k : ℕ} (f : A × (Fin k → A) →ₗ[A] A)
    (hsurj : Function.Surjective f) (h1 : ¬ IsUnit (f (1, 0)))
    (h0 : ∀ x, ¬ IsUnit (f (0, x))) : False := by
  obtain ⟨⟨a, x⟩, hax⟩ := hsurj 1
  have hdecomp : f (a, x) = a * f (1, 0) + f (0, x) := by
    have hsplit : (a, x) = a • (1, (0 : Fin k → A)) + (0, x) := by
      ext
      · simp
      · simp
    rw [hsplit, map_add, map_smul, smul_eq_mul]
  have hm1 : f (1, 0) ∈ maximalIdeal A := by
    by_contra hnm; exact h1 (notMem_maximalIdeal.mp hnm)
  have hm0 : f (0, x) ∈ maximalIdeal A := by
    by_contra hnm; exact h0 x (notMem_maximalIdeal.mp hnm)
  have hmem1 : (1 : A) ∈ maximalIdeal A := by
    rw [← hax, hdecomp]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ a hm1) hm0
  exact Ideal.IsPrime.ne_top' (Ideal.eq_top_of_isUnit_mem _ hmem1 isUnit_one)

private lemma exists_aut_kill_of_free_ker {A : Type} [CommRing A] [Nontrivial A]
    {k : ℕ} (hk : 1 ≤ k) (f : A × (Fin k → A) →ₗ[A] A)
    (hsurj : Function.Surjective f)
    (hfree : Module.Free A (LinearMap.ker f)) :
    ∃ e : (A × (Fin k → A)) ≃ₗ[A] (A × (Fin k → A)), f (e (1, 0)) = 0 := by
  classical
  obtain ⟨w, hw⟩ := hsurj 1
  let splitEquiv : (LinearMap.ker f × A) ≃ₗ[A] (A × (Fin k → A)) :=
    { toFun := fun p => p.1.1 + p.2 • w
      invFun := fun z =>
        (⟨z - f z • w, by
          change f (z - f z • w) = 0
          rw [map_sub, map_smul, smul_eq_mul, hw, mul_one, sub_self]⟩, f z)
      left_inv := fun ⟨⟨u, hu⟩, a⟩ => by
        have hfu : f u = 0 := hu
        have hval : f (u + a • w) = a := by
          rw [map_add, hfu, zero_add, map_smul, smul_eq_mul, hw, mul_one]
        apply Prod.ext
        · apply Subtype.ext
          change u + a • w - f (u + a • w) • w = u
          rw [hval, add_sub_cancel_right]
        · exact hval
      right_inv := fun z => by
        change (z - f z • w) + f z • w = z
        exact sub_add_cancel z (f z • w)
      map_add' := fun p q => by
        change (p.1.1 + q.1.1) + (p.2 + q.2) • w = (p.1.1 + p.2 • w) + (q.1.1 + q.2 • w)
        rw [add_smul]; abel
      map_smul' := fun c p => by
        change (c • p.1.1) + (c * p.2) • w = c • (p.1.1 + p.2 • w)
        rw [smul_add, mul_smul] }
  have hfin_ker : Module.Finite A (LinearMap.ker f) := by
    let p1 : (A × (Fin k → A)) →ₗ[A] LinearMap.ker f :=
      (LinearMap.fst A (LinearMap.ker f) A).comp splitEquiv.symm.toLinearMap
    have hp1 : Function.Surjective p1 := fun u => ⟨splitEquiv (u, 0), by
      simp only [p1, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply, LinearMap.fst_apply]⟩
    exact Module.Finite.of_surjective p1 hp1
  let bKer_raw := Module.Free.chooseBasis A (LinearMap.ker f)
  let t := Fintype.card (Module.Free.ChooseBasisIndex A (LinearMap.ker f))
  let bKer : Module.Basis (Fin t) A (LinearMap.ker f) :=
    bKer_raw.reindex (Fintype.equivFin _)
  let bLHS : Module.Basis (Fin t ⊕ Unit) A (A × (Fin k → A)) :=
    (bKer.prod (Module.Basis.singleton Unit A)).map splitEquiv
  let bRHS : Module.Basis (Unit ⊕ Fin k) A (A × (Fin k → A)) :=
    (Module.Basis.singleton Unit A).prod (Pi.basisFun A (Fin k))
  have htk : t = k := by
    have h1 : Cardinal.mk (Fin t ⊕ Unit) = Cardinal.mk (Unit ⊕ Fin k) :=
      bLHS.mk_eq_rank''.trans bRHS.mk_eq_rank''.symm
    have h2 : ((t + 1 : ℕ) : Cardinal) = ((1 + k : ℕ) : Cardinal) := by
      simpa only [Cardinal.mk_fintype, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] using h1
    have h3 : t + 1 = 1 + k := Nat.cast_injective h2
    omega
  let psi : (Fin k → A) ≃ₗ[A] LinearMap.ker f :=
    (bKer.reindex (finCongr htk)).equivFun.symm
  let i0 : Fin k := ⟨0, hk⟩
  let swap0 : (A × (Fin k → A)) ≃ₗ[A] ((Fin k → A) × A) :=
    { toFun := fun p => (Function.update p.2 i0 p.1, p.2 i0)
      invFun := fun q => (q.1 i0, Function.update q.1 i0 q.2)
      left_inv := fun ⟨a, v⟩ => by
        apply Prod.ext
        · simp only [Function.update_self]
        · funext i
          by_cases hi : i = i0
          · subst hi; simp only [Function.update_self]
          · simp only [Function.update_of_ne hi]
      right_inv := fun ⟨v, a⟩ => by
        apply Prod.ext
        · funext i
          by_cases hi : i = i0
          · subst hi; simp only [Function.update_self]
          · simp only [Function.update_of_ne hi]
        · simp only [Function.update_self]
      map_add' := fun p q => by
        apply Prod.ext
        · funext i
          change Function.update (p.2 + q.2) i0 (p.1 + q.1) i =
            Function.update p.2 i0 p.1 i + Function.update q.2 i0 q.1 i
          by_cases hi : i = i0
          · subst hi; simp only [Function.update_self]
          · simp only [Function.update_of_ne hi, Pi.add_apply]
        · simp only [Prod.snd_add, Pi.add_apply]
      map_smul' := fun c p => by
        apply Prod.ext
        · funext i
          change Function.update (c • p.2) i0 (c • p.1) i =
            c • Function.update p.2 i0 p.1 i
          by_cases hi : i = i0
          · subst hi; simp only [Function.update_self]
          · simp only [Function.update_of_ne hi, Pi.smul_apply]
        · simp only [Prod.smul_snd, Pi.smul_apply, RingHom.id_apply] }
  let e : (A × (Fin k → A)) ≃ₗ[A] (A × (Fin k → A)) :=
    (swap0.trans (psi.prodCongr (LinearEquiv.refl A A))).trans splitEquiv
  refine ⟨e, ?_⟩
  change f ((psi (Function.update (0 : Fin k → A) i0 1)).1 + ((0 : Fin k → A) i0) • w) = 0
  rw [Pi.zero_apply, zero_smul, add_zero]
  exact (psi (Function.update (0 : Fin k → A) i0 1)).2

private lemma ker_fin_proj_of_surj {A : Type} [CommRing A]
    {k : ℕ} (f : A × (Fin k → A) →ₗ[A] A) (hsurj : Function.Surjective f) :
    Module.Finite A (LinearMap.ker f) ∧ Module.Projective A (LinearMap.ker f) := by
  obtain ⟨w, hw⟩ := hsurj 1
  let p1 : (A × (Fin k → A)) →ₗ[A] LinearMap.ker f :=
    { toFun := fun z =>
        ⟨z - f z • w, by
          change f (z - f z • w) = 0
          rw [map_sub, map_smul, smul_eq_mul, hw, mul_one, sub_self]⟩
      map_add' := fun x y => by
        apply Subtype.ext
        change (x + y) - f (x + y) • w = (x - f x • w) + (y - f y • w)
        rw [map_add, add_smul]; abel
      map_smul' := fun c x => by
        apply Subtype.ext
        change (c • x) - f (c • x) • w = c • (x - f x • w)
        rw [map_smul, smul_eq_mul, mul_smul, smul_sub] }
  let i1 : LinearMap.ker f →ₗ[A] (A × (Fin k → A)) := Submodule.subtype (LinearMap.ker f)
  have hcomp : p1.comp i1 = LinearMap.id := by
    apply LinearMap.ext
    intro ⟨u, hu⟩
    apply Subtype.ext
    change u - f u • w = u
    have hfu : f u = 0 := hu
    rw [hfu, zero_smul, sub_zero]
  have hfin : Module.Finite A (LinearMap.ker f) :=
    Module.Finite.of_surjective p1 (Function.RightInverse.surjective fun u =>
      congrFun (congrArg DFunLike.coe hcomp) u)
  have hproj : Module.Projective A (LinearMap.ker f) :=
    Module.Projective.of_split i1 p1 hcomp
  exact ⟨hfin, hproj⟩

def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsRegularLocalRing R],
    ringKrullDim R = 0 →
    ∀ (n : ℕ), 2 ≤ n →
    let A := MvPolynomial (Fin n) R
    ∀ k : ℕ, 2 ≤ k → ∀ f : A × (Fin k → A) →ₗ[A] A,
      Function.Surjective f → ¬ IsUnit (f (1, 0)) →
      (∀ x, ¬ IsUnit (f (0, x))) →
      ∃ e : (A × (Fin k → A)) ≃ₗ[A] (A × (Fin k → A)), f (e (1, 0)) = 0

def H2 : Prop :=
  ∀ (R : Type) [CommRing R] [IsRegularLocalRing R],
    2 ≤ ringKrullDim R →
    let A := MvPolynomial (Fin 1) R
    ∀ k : ℕ, 2 ≤ k → ∀ f : A × (Fin k → A) →ₗ[A] A,
      Function.Surjective f → ¬ IsUnit (f (1, 0)) →
      (∀ x, ¬ IsUnit (f (0, x))) →
      ∃ e : (A × (Fin k → A)) ≃ₗ[A] (A × (Fin k → A)), f (e (1, 0)) = 0

def H3 : Prop :=
  ∀ (R : Type) [CommRing R] [IsRegularLocalRing R],
    1 ≤ ringKrullDim R →
    ∀ (n : ℕ), 2 ≤ n →
    let A := MvPolynomial (Fin n) R
    ∀ k : ℕ, 2 ≤ k → ∀ f : A × (Fin k → A) →ₗ[A] A,
      Function.Surjective f → ¬ IsUnit (f (1, 0)) →
      (∀ x, ¬ IsUnit (f (0, x))) →
      ∃ e : (A × (Fin k → A)) ≃ₗ[A] (A × (Fin k → A)), f (e (1, 0)) = 0

theorem main : H1 → H2 → H3 → OMA.R_wp_bass_quillen_conjecture_R1_H1_R3.H2 := by
  intro h1 h2 h3 R _ _ n
  have hsf := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
  rcases n with _ | _ | n
  · intro A k _ f hsurj hnu1 hnu0
    have : IsLocalRing (MvPolynomial (Fin 0) R) :=
      (MvPolynomial.isEmptyRingEquiv R (Fin 0)).symm.isLocalRing
    exact False.elim (not_nonunit_surj_of_isLocalRing f hsurj hnu1 hnu0)
  · intro A k hk f hsurj hnu1 hnu0
    rcases hsf_cases : (maximalIdeal R).spanFinrank with _ | _ | d
    · have hdim0 : ringKrullDim R = 0 := by rw [← hsf, hsf_cases]; rfl
      obtain ⟨hfin, hproj⟩ := ker_fin_proj_of_surj f hsurj
      have hfree : Module.Free (MvPolynomial (Fin 1) R) (LinearMap.ker f) :=
        free_mvPolynomial_one_of_dim_zero R hdim0 (LinearMap.ker f)
      exact exists_aut_kill_of_free_ker (by omega) f hsurj hfree
    · have hdim1 : ringKrullDim R = 1 := by rw [← hsf, hsf_cases]; rfl
      obtain ⟨hfin, hproj⟩ := ker_fin_proj_of_surj f hsurj
      have hfree : Module.Free (MvPolynomial (Fin 1) R) (LinearMap.ker f) :=
        free_mvPolynomial_one_of_dim_one R hdim1 (LinearMap.ker f)
      exact exists_aut_kill_of_free_ker (by omega) f hsurj hfree
    · have hge2 : 2 ≤ ringKrullDim R := by
        rw [← hsf, hsf_cases]
        exact_mod_cast (Nat.le_add_left 2 d)
      exact h2 R hge2 k hk f hsurj hnu1 hnu0
  · intro A k hk f hsurj hnu1 hnu0
    rcases hsf_cases : (maximalIdeal R).spanFinrank with _ | d
    · have hdim0 : ringKrullDim R = 0 := by rw [← hsf, hsf_cases]; rfl
      exact h1 R hdim0 (n + 2) (Nat.le_add_left 2 n) k hk f hsurj hnu1 hnu0
    · have hge1 : 1 ≤ ringKrullDim R := by
        rw [← hsf, hsf_cases]
        exact_mod_cast (Nat.succ_pos d)
      exact h3 R hge1 (n + 2) (Nat.le_add_left 2 n) k hk f hsurj hnu1 hnu0

end OMA.R_wp_bass_quillen_conjecture_R1_H1_R3_H2_R1
