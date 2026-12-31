import OMAStatements.S_mo_342461_c2
import Mathlib

section euler
open CategoryTheory CategoryTheory.Abelian OMA.S_mo_342461_c2
open scoped ModuleCat
universe u v
variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A]

variable (k) in
noncomputable def chi (d : ℕ) (X Z : ModuleCat.{u} A) : ℤ :=
  ∑ i ∈ Finset.range (d + 1), (-1) ^ i * Module.finrank k (Ext.{u} X Z i)

theorem chi_zero (d : ℕ) (X Z : ModuleCat.{u} A) (h : ∀ i, Subsingleton (Ext.{u} X Z i)) :
    chi k d X Z = 0 :=
  Finset.sum_eq_zero fun i _ => by have := h i; simp [Module.finrank_zero_of_subsingleton]

theorem chi_iso (d : ℕ) {X Y : ModuleCat.{u} A} (e : X ≅ Y) (Z : ModuleCat.{u} A) :
    chi k d X Z = chi k d Y Z :=
  Finset.sum_congr rfl fun i _ => by
    rw [(LinearEquiv.ofLinearMap ((Ext.mk₀ e.inv).precompOfLinear k Z (zero_add i))
      ((Ext.mk₀ e.hom).precompOfLinear k Z (zero_add i)) (by ext; simp) (by ext; simp)).finrank_eq]

theorem chi_self {d : ℕ} {M : ModuleCat.{u} A} (h : Exceptional k M) : chi k d M M = 1 := by
  have : ∀ i, Subsingleton (Ext.{u} M M (i + 1)) := fun i => h.2 _ i.succ_pos
  have e : Module.finrank k (M ⟶ M) = 1 :=
    finrank_eq_one (𝟙 M) (fun h0 => zero_ne_one ((h.1 0).unique (fun x => by simp) fun x => by
      have : x = 0 := by simpa using congr(($h0).hom x)
      simp [this])) fun w => have ⟨c, hc, _⟩ := h.1 w.hom; ⟨c, by ext x; exact (hc x).symm⟩
  simp [chi, Finset.sum_range_succ', Module.finrank_zero_of_subsingleton,
    (Ext.linearEquiv₀ (R := k)).finrank_eq, e]

variable [FiniteDimensional k A]

theorem fin_ext (Z : ModuleCat.{u} A) [Module.Finite A Z] (n : ℕ) :
    ∀ (X : ModuleCat.{u} A) [Module.Finite A X], FiniteDimensional k (Ext.{u} X Z n) := by
  induction n with
  | zero =>
    intro X _
    have : FiniteDimensional k X := Module.Finite.trans A X
    have : FiniteDimensional k Z := Module.Finite.trans A Z
    have : FiniteDimensional k (X →ₗ[A] Z) := .of_injective
      (LinearMap.restrictScalarsₗ k A X Z k) (LinearMap.restrictScalars_injective k)
    exact .equiv (Ext.linearEquiv₀.trans ModuleCat.homLinearEquiv).symm
  | succ n ih =>
    intro X _
    have := IsArtinianRing.of_finite k A
    obtain ⟨m, p, hp⟩ := Module.Finite.exists_fin' A X
    have hS := LinearMap.shortExact_shortComplexKer hp
    have := ih (.of A (LinearMap.ker p))
    exact .of_surjective (hS.extClass.precompOfLinear k Z (add_comm 1 n))
      (precomp_extClass_surjective_of_projective_X₂ Z hS n)

theorem chi_add {d : ℕ} (hd : ∀ M : ModuleCat.{u} A, Module.Finite A M → HasProjectiveDimensionLT M d)
    {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact) (Z : ModuleCat.{u} A)
    [Module.Finite A Z] [Module.Finite A S.X₁] [Module.Finite A S.X₂] [h3 : Module.Finite A S.X₃] :
    chi k d S.X₂ Z = chi k d S.X₁ Z + chi k d S.X₃ Z := by
  have := hd _ h3
  have := HasProjectiveDimensionLT.subsingleton S.X₃ d (d + 1) (by omega) Z
  have := hS.epi_g
  let f i := (Ext.mk₀ S.f).precompOfLinear k Z (zero_add i)
  let g i := (Ext.mk₀ S.g).precompOfLinear k Z (zero_add i)
  let δ i := hS.extClass.precompOfLinear k Z (add_comm 1 i)
  let s i : ℤ := (-1) ^ i * Module.finrank k (LinearMap.ker (g i))
  have key (i) : (-1) ^ i * (Module.finrank k (Ext.{u} S.X₁ Z i) : ℤ) +
      (-1) ^ i * Module.finrank k (Ext.{u} S.X₃ Z i) -
      (-1) ^ i * Module.finrank k (Ext.{u} S.X₂ Z i) = s i - s (i + 1) := by
    have := fin_ext (k := k) Z i S.X₁
    have := fin_ext (k := k) Z i S.X₂
    have := fin_ext (k := k) Z i S.X₃
    have a := (δ i).finrank_range_add_finrank_ker
    have b := (f i).finrank_range_add_finrank_ker
    have c := (g i).finrank_range_add_finrank_ker
    rw [LinearMap.exact_iff.1 (show Function.Exact (f i) (δ i) from
        (ShortComplex.ab_exact_iff_function_exact _).1
          (Ext.contravariant_sequence_exact₁' hS Z i _ (add_comm 1 i))),
      ← LinearMap.exact_iff.1 (show Function.Exact (δ i) (g (i + 1)) from
        (ShortComplex.ab_exact_iff_function_exact _).1
          (Ext.contravariant_sequence_exact₃' hS Z i _ (add_comm 1 i)))] at a
    rw [LinearMap.exact_iff.1 (show Function.Exact (g i) (f i) from
      (ShortComplex.ab_exact_iff_function_exact _).1
        (Ext.contravariant_sequence_exact₂' hS Z i))] at b
    simp [s, ← a, ← b, ← c, pow_succ]
    ring
  have h0 : LinearMap.ker (g 0) = ⊥ :=
    LinearMap.ker_eq_bot.2 (Ext.precomp_mk₀_injective_of_epi Z S.g)
  unfold chi
  rw [eq_comm, ← sub_eq_zero, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun i _ => key i, Finset.sum_range_sub']
  simp [s, Module.finrank_zero_of_subsingleton]
  rw [h0, finrank_bot]

theorem OMA.solution : type_of% @OMA.S_mo_342461_c2.main := by
  intro k _ A _ _ _ ⟨d, hd⟩ L hE hP hF
  have := IsArtinianRing.of_finite k A
  have hm := L.get_mem
  have := fun i => hF _ (hm i)
  let T : Matrix (Fin L.length) (Fin L.length) ℤ := fun i j => chi k d (L.get i) (L.get j)
  have hli : LinearIndependent ℤ T := Matrix.linearIndependent_rows_of_det_ne_zero <| by
    rw [Matrix.det_of_isUpperTriangular fun i j hij => chi_zero d _ _ fun l => ?_]
    · exact Finset.prod_ne_zero_iff.2 fun i _ => (chi_self (hE _ (hm i))).trans_ne one_ne_zero
    obtain ⟨-, -, h0, h1⟩ := List.pairwise_iff_get.1 hP j i hij
    cases l
    exacts [Ext.homEquiv₀.subsingleton, h1 _ (Nat.succ_pos _)]
  let V := Submodule.span ℤ (Set.range fun (s : Skeleton (ObjectProperty.FullSubcategory
    (Simple (C := ModuleCat A)))) j => chi k d s.out.obj (L.get j))
  have key : ∀ M [AddCommGroup M] [Module A M], IsFiniteLength A M →
      (fun j => chi k d (.of A M) (L.get j)) ∈ V := by
    intro M _ _ hM
    induction hM with
    | @of_subsingleton M _ _ _ =>
      convert V.zero_mem
      refine chi_zero d _ _ fun i => ?_
      have := (ModuleCat.isZero_of_subsingleton (.of A M)).hasProjectiveDimensionLT_zero
      exact HasProjectiveDimensionLT.subsingleton _ 0 i (Nat.zero_le _) _
    | @of_simple_quotient M _ _ N hs hN ih =>
      have := (isFiniteLength_iff_isNoetherian_isArtinian.1 (.of_simple_quotient hN)).1
      rw [← N.ker_mkQ] at ih
      exact (congrArg (· ∈ V) (funext fun j => chi_add (k := k) hd
          (LinearMap.shortExact_shortComplexKer N.mkQ_surjective) (L.get j))).mpr
        (V.add_mem ih (Submodule.subset_span ⟨toSkeleton ⟨_, simple_iff_isSimpleModule.2 hs⟩,
          funext fun j => chi_iso d ((ObjectProperty.ι _).mapIso (fromSkeletonToSkeletonIso _)) _⟩))
  refine (lt_or_ge _ Cardinal.aleph0).elim (fun h => ?_) (Cardinal.natCast_lt_aleph0.le.trans ·)
  obtain ⟨_⟩ := Cardinal.lt_aleph0_iff_fintype.1 h
  rw [Cardinal.mk_fintype, Nat.cast_le]
  have := (Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun i =>
    key (L.get i) (isFiniteLength_iff_isNoetherian_isArtinian.2
      ⟨inferInstance, inferInstance⟩)))).trans (finrank_range_le_card _)
  rwa [finrank_span_eq_card hli, Fintype.card_fin] at this

end euler
