import OMAStatements.S_mo_342461_c2
import Mathlib

open CategoryTheory CategoryTheory.Abelian OMA.S_mo_342461_c2
open scoped ModuleCat

section euler
universe u v
variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A]

noncomputable def pull {X Y : ModuleCat.{u} A} (f : X ⟶ Y) (Z : ModuleCat.{u} A) (n : ℕ) :
    Ext.{u} Y Z n →ₗ[k] Ext.{u} X Z n where
  toFun x := (Ext.mk₀ f).comp x (zero_add n)
  map_add' x y := by simp
  map_smul' c x := by simp

noncomputable def conn {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact)
    (Z : ModuleCat.{u} A) (n : ℕ) :
    Ext.{u} S.X₁ Z n →ₗ[k] Ext.{u} S.X₃ Z (n + 1) where
  toFun x := hS.extClass.comp x (add_comm 1 n)
  map_add' x y := by simp
  map_smul' c x := by simp

theorem ker_pull_f {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact)
    (Z : ModuleCat.{u} A) (n : ℕ) :
    LinearMap.ker (pull (k := k) S.f Z n) = LinearMap.range (pull (k := k) S.g Z n) := by
  ext x
  constructor
  · intro h
    exact Ext.contravariant_sequence_exact₂ hS Z x h
  · rintro ⟨y, rfl⟩
    change (Ext.mk₀ S.f).comp ((Ext.mk₀ S.g).comp y (zero_add n)) (zero_add n) = 0
    rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, S.zero, Ext.mk₀_zero, Ext.zero_comp]

theorem ker_conn {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact)
    (Z : ModuleCat.{u} A) (n : ℕ) :
    LinearMap.ker (conn (k := k) hS Z n) = LinearMap.range (pull (k := k) S.f Z n) := by
  ext x
  constructor
  · intro h
    exact Ext.contravariant_sequence_exact₁ hS Z x (add_comm 1 n) h
  · rintro ⟨y, rfl⟩
    change hS.extClass.comp ((Ext.mk₀ S.f).comp y (zero_add n)) (add_comm 1 n) = 0
    rw [← Ext.comp_assoc_of_second_deg_zero, hS.extClass_comp, Ext.zero_comp]

theorem ker_pull_g_succ {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact)
    (Z : ModuleCat.{u} A) (n : ℕ) :
    LinearMap.ker (pull (k := k) S.g Z (n + 1)) = LinearMap.range (conn (k := k) hS Z n) := by
  ext x
  constructor
  · intro h
    exact Ext.contravariant_sequence_exact₃ hS Z x h (add_comm 1 n)
  · rintro ⟨y, rfl⟩
    change (Ext.mk₀ S.g).comp (hS.extClass.comp y (add_comm 1 n)) (zero_add (n + 1)) = 0
    rw [← Ext.comp_assoc (h₁₂ := zero_add 1) (h := by omega), hS.comp_extClass, Ext.zero_comp]

theorem ker_pull_g_zero {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact)
    (Z : ModuleCat.{u} A) :
    LinearMap.ker (pull (k := k) S.g Z 0) = ⊥ := by
  have := hS.epi_g
  rw [LinearMap.ker_eq_bot]
  exact Ext.precomp_mk₀_injective_of_epi Z S.g

/-- the sequence attached to a surjection -/
theorem ses {M : Type u} [AddCommGroup M] [Module A M] (N : Submodule A M) :
    (ShortComplex.mk (ModuleCat.ofHom N.subtype) (ModuleCat.ofHom N.mkQ)
      (by ext x; simp)).ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    exact LinearMap.exact_subtype_mkQ N
  · exact (ModuleCat.mono_iff_injective _).2 N.injective_subtype
  · exact (ModuleCat.epi_iff_surjective _).2 N.mkQ_surjective

variable [FiniteDimensional k A]

theorem fin_ext (Z : ModuleCat.{u} A) [Module.Finite A Z] (n : ℕ) :
    ∀ (X : ModuleCat.{u} A) [Module.Finite A X], FiniteDimensional k (Ext.{u} X Z n) := by
  induction n with
  | zero =>
    intro X _
    have h1 : FiniteDimensional k X := Module.Finite.trans A X
    have h2 : FiniteDimensional k Z := Module.Finite.trans A Z
    have h3 : FiniteDimensional k (X ⟶ Z) := by
      let F : (X ⟶ Z) →ₗ[k] (X →ₗ[k] Z) :=
        { toFun := fun f => f.hom.restrictScalars k
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      refine FiniteDimensional.of_injective F ?_
      intro f g h
      ext x
      exact LinearMap.congr_fun h x
    exact Module.Finite.equiv (Ext.linearEquiv₀ (R := k)).symm
  | succ n ih =>
    intro X _
    have : IsNoetherianRing A := isNoetherian_of_isNoetherianRing_of_finite k A |> fun h =>
      isNoetherian_of_tower k h
    obtain ⟨m, p, hp⟩ := Module.Finite.exists_fin' A X
    let N := LinearMap.ker p
    have hS := ses N
    have hfN : Module.Finite A N := inferInstance
    have e : ModuleCat.of A ((Fin m → A) ⧸ N) ≅ X :=
      (p.quotKerEquivOfSurjective hp).toModuleIso
    have hP : Projective (ModuleCat.of A (Fin m → A)) :=
      (IsProjective.iff_projective _).1 inferInstance
    have := ih (ModuleCat.of A N)
    have hz : Subsingleton (Ext.{u} (ModuleCat.of A (Fin m → A)) Z (n + 1)) :=
      ⟨fun a b => (Ext.eq_zero_of_projective a).trans (Ext.eq_zero_of_projective b).symm⟩
    have hs : Function.Surjective (conn (k := k) hS Z n) := by
      rw [← LinearMap.range_eq_top, ← ker_pull_g_succ hS Z n, LinearMap.ker_eq_top]
      ext x
      exact Subsingleton.elim (α := Ext.{u} (ModuleCat.of A (Fin m → A)) Z (n + 1)) _ _
    have h4 : FiniteDimensional k (Ext.{u} (ModuleCat.of A ((Fin m → A) ⧸ N)) Z (n + 1)) :=
      Module.Finite.of_surjective _ hs
    refine Module.Finite.of_surjective (pull (k := k) e.inv Z (n + 1)) ?_
    intro y
    refine ⟨pull (k := k) e.hom Z (n + 1) y, ?_⟩
    change (Ext.mk₀ e.inv).comp ((Ext.mk₀ e.hom).comp y (zero_add _)) (zero_add _) = y
    rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, e.inv_hom_id, Ext.mk₀_id_comp]

variable (k) in
noncomputable def chi (d : ℕ) (X Z : ModuleCat.{u} A) : ℚ :=
  ∑ i ∈ Finset.range d, (-1 : ℚ) ^ i * (Module.finrank k (Ext.{u} X Z i) : ℚ)

theorem chi_partial {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact)
    (Z : ModuleCat.{u} A) [Module.Finite A Z] [Module.Finite A S.X₁] [Module.Finite A S.X₂]
    [Module.Finite A S.X₃] (n : ℕ) :
    chi k (n + 1) S.X₁ Z + chi k (n + 1) S.X₃ Z - chi k (n + 1) S.X₂ Z =
      (-1 : ℚ) ^ n * (Module.finrank k (LinearMap.range (conn (k := k) hS Z n)) : ℚ) := by
  have key : ∀ i, (Module.finrank k (Ext.{u} S.X₁ Z i) : ℚ) + Module.finrank k (Ext.{u} S.X₃ Z i)
      - Module.finrank k (Ext.{u} S.X₂ Z i) =
      Module.finrank k (LinearMap.range (conn (k := k) hS Z i)) +
      Module.finrank k (LinearMap.ker (pull (k := k) S.g Z i)) := by
    intro i
    have := fin_ext (k := k) Z i S.X₁
    have := fin_ext (k := k) Z i S.X₂
    have := fin_ext (k := k) Z i S.X₃
    have a := (conn (k := k) hS Z i).finrank_range_add_finrank_ker
    have b := (pull (k := k) S.f Z i).finrank_range_add_finrank_ker
    have c := (pull (k := k) S.g Z i).finrank_range_add_finrank_ker
    rw [ker_conn] at a
    rw [ker_pull_f hS] at b
    have a' := congrArg (Nat.cast (R := ℚ)) a
    have b' := congrArg (Nat.cast (R := ℚ)) b
    have c' := congrArg (Nat.cast (R := ℚ)) c
    push_cast at a' b' c'
    linarith
  induction n with
  | zero =>
    have := key 0
    rw [ker_pull_g_zero hS, finrank_bot] at this
    simp only [chi, zero_add, Finset.sum_range_one, pow_zero, one_mul]
    simpa using this
  | succ n ih =>
    have := key (n + 1)
    rw [ker_pull_g_succ hS] at this
    unfold chi at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ _ (n + 1)]
    rw [pow_succ] at *
    linear_combination ih + (-1 : ℚ) ^ n * (-1) * this

theorem chi_add {d : ℕ} (hd : ∀ M : ModuleCat.{u} A, Module.Finite A M → HasProjectiveDimensionLT M d)
    {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact)
    (Z : ModuleCat.{u} A) [Module.Finite A Z] [Module.Finite A S.X₁] [Module.Finite A S.X₂]
    [h3 : Module.Finite A S.X₃] :
    chi k (d + 1) S.X₂ Z = chi k (d + 1) S.X₁ Z + chi k (d + 1) S.X₃ Z := by
  have h := chi_partial (k := k) hS Z d
  have := hd _ h3
  have : Subsingleton (Ext.{u} S.X₃ Z (d + 1)) :=
    HasProjectiveDimensionLT.subsingleton S.X₃ d (d + 1) (by omega) Z
  have e : Module.finrank k (LinearMap.range (conn (k := k) hS Z d)) = 0 :=
    Module.finrank_zero_of_subsingleton
  rw [e] at h
  simp only [Nat.cast_zero, mul_zero] at h
  linarith

theorem chi_iso (d : ℕ) {X Y : ModuleCat.{u} A} (e : X ≅ Y) (Z : ModuleCat.{u} A) :
    chi k d X Z = chi k d Y Z := by
  unfold chi
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  refine LinearEquiv.finrank_eq (LinearEquiv.ofLinear (pull (k := k) e.inv Z i)
    (pull (k := k) e.hom Z i) ?_ ?_)
  · ext y
    change (Ext.mk₀ e.inv).comp ((Ext.mk₀ e.hom).comp y (zero_add i)) (zero_add i) = y
    rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, e.inv_hom_id, Ext.mk₀_id_comp]
  · ext y
    change (Ext.mk₀ e.hom).comp ((Ext.mk₀ e.inv).comp y (zero_add i)) (zero_add i) = y
    rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, e.hom_inv_id, Ext.mk₀_id_comp]

theorem chi_zero (d : ℕ) (X Z : ModuleCat.{u} A) [Subsingleton X] : chi k d X Z = 0 := by
  unfold chi
  refine Finset.sum_eq_zero fun i _ => ?_
  have h0 : Limits.IsZero X := ModuleCat.isZero_of_subsingleton X
  have : Subsingleton (Ext.{u} X Z i) := by
    refine ⟨fun a b => ?_⟩
    rw [← Ext.mk₀_id_comp a, ← Ext.mk₀_id_comp b, h0.eq_of_src (𝟙 X) 0]
    simp
  rw [Module.finrank_zero_of_subsingleton]
  simp

theorem chi_self {d : ℕ} {M : ModuleCat.{u} A} (h : Exceptional k M) : chi k (d + 1) M M = 1 := by
  unfold chi
  rw [Finset.sum_eq_single 0]
  · rw [(Ext.linearEquiv₀ (R := k)).finrank_eq]
    have : Module.finrank k (M ⟶ M) = 1 := by
      rw [finrank_eq_one_iff_of_nonzero' (𝟙 M)]
      · intro w
        obtain ⟨c, hc, _⟩ := h.1 w.hom
        refine ⟨c, ?_⟩
        ext x
        exact (hc x).symm
      · intro h0
        obtain ⟨c, _, hu⟩ := h.1 0
        have hx : ∀ x : M, x = 0 := fun x => by
          have := congrArg (fun f : M ⟶ M => f.hom x) h0
          simpa using this
        have a := hu 0 (fun x => by rw [hx x]; simp)
        have b := hu 1 (fun x => by rw [hx x]; simp)
        exact zero_ne_one (a.trans b.symm)
    rw [this]; simp
  · intro i _ hi
    have := h.2 i (Nat.pos_of_ne_zero hi)
    rw [Module.finrank_zero_of_subsingleton]; simp
  · intro h; simp at h

theorem chi_pair {d : ℕ} {M N : ModuleCat.{u} A} (h : ExceptionalPair k M N) :
    chi k d N M = 0 := by
  unfold chi
  refine Finset.sum_eq_zero fun i _ => ?_
  have : Subsingleton (Ext.{u} N M i) := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have := h.2.2.1
      exact (Ext.linearEquiv₀ (R := k)).toEquiv.subsingleton
    · exact h.2.2.2 i hi
  rw [Module.finrank_zero_of_subsingleton]; simp

abbrev Smp (A : Type u) [Ring A] := Skeleton (ObjectProperty.FullSubcategory
        (fun M : ModuleCat.{u} A => Simple M))

theorem chi_span {d : ℕ} (hd : ∀ M : ModuleCat.{u} A, Module.Finite A M → HasProjectiveDimensionLT M d)
    {r : ℕ} (Z : Fin r → ModuleCat.{u} A) (hZ : ∀ i, Module.Finite A (Z i))
    {M : Type u} [AddCommGroup M] [Module A M] (hM : IsFiniteLength A M) :
    (fun j => chi k (d + 1) (ModuleCat.of A M) (Z j)) ∈ Submodule.span ℚ (Set.range
      (fun s : Smp A => fun j => chi k (d + 1) ((fromSkeleton _).obj s).obj (Z j))) := by
  induction hM with
  | of_subsingleton =>
    rename_i M _ _ _
    have : (fun j => chi k (d + 1) (ModuleCat.of A M) (Z j)) = 0 := by
      ext j
      exact chi_zero _ _ _
    rw [this]; exact Submodule.zero_mem _
  | of_simple_quotient hN ih =>
    rename_i M _ _ N hs
    have hM : IsFiniteLength A M := IsFiniteLength.of_simple_quotient hN
    have := (isFiniteLength_iff_isNoetherian_isArtinian.1 hM).1
    have f1 : Module.Finite A N := inferInstance
    have f2 : Module.Finite A M := inferInstance
    have f3 : Module.Finite A (M ⧸ N) := inferInstance
    have : (fun j => chi k (d + 1) (ModuleCat.of A M) (Z j)) =
        (fun j => chi k (d + 1) (ModuleCat.of A N) (Z j)) +
        (fun j => chi k (d + 1) (ModuleCat.of A (M ⧸ N)) (Z j)) := by
      ext j
      have := hZ j
      exact chi_add (k := k) hd (ses N) (Z j)
    rw [this]
    refine Submodule.add_mem _ ih (Submodule.subset_span ?_)
    let Q : ObjectProperty.FullSubcategory (fun M : ModuleCat.{u} A => Simple M) :=
      ⟨ModuleCat.of A (M ⧸ N), simple_iff_isSimpleModule.2 hs⟩
    refine ⟨toSkeleton Q, ?_⟩
    ext j
    exact chi_iso _ ((ObjectProperty.ι _).mapIso (fromSkeletonToSkeletonIso Q)) _

end euler

theorem OMA.solution : type_of% @OMA.S_mo_342461_c2.main := by
  intro k _ A _ _ _ ⟨d, hd⟩ L hE hP hF
  rcases finite_or_infinite (Smp A) with hfin | hinf
  swap
  · exact (Cardinal.natCast_lt_aleph0).le.trans (Cardinal.aleph0_le_mk _)
  have := Fintype.ofFinite (Smp A)
  rw [Cardinal.mk_fintype, Nat.cast_le]
  have hNA : IsArtinianRing A := IsArtinianRing.of_finite k A
  let T : Matrix (Fin L.length) (Fin L.length) ℚ := fun i j => chi k (d + 1) (L.get i) (L.get j)
  have hT : T.BlockTriangular id := by
    intro i j hij
    exact chi_pair ((List.pairwise_iff_get.1 hP) j i hij)
  have hdet : T.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hT]
    have : ∀ i, T i i = 1 := fun i => chi_self (hE _ (List.get_mem L i))
    simp [this]
  have hli := Matrix.linearIndependent_rows_of_det_ne_zero hdet
  let V := Submodule.span ℚ (Set.range
      (fun s : Smp A => fun j => chi k (d + 1) ((fromSkeleton _).obj s).obj (L.get j)))
  have hmem : ∀ i, T i ∈ V := by
    intro i
    have := hF _ (List.get_mem L i)
    exact chi_span (k := k) hd (fun j => L.get j) (fun j => hF _ (List.get_mem L j))
      (M := L.get i) (isFiniteLength_iff_isNoetherian_isArtinian.2 ⟨inferInstance, inferInstance⟩)
  have h1 := (LinearIndependent.of_comp V.subtype (v := fun i => (⟨T i, hmem i⟩ : V)) hli).fintype_card_le_finrank
  rw [Fintype.card_fin] at h1
  exact h1.trans (finrank_range_le_card _)
