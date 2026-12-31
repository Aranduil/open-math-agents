import OMAStatements.S_mo_357708_c2

namespace MO357708C2Proof

private lemma exists_real_eigenpair {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V]
    (b : LinearMap.BilinForm ℝ V)
    (hb_sym : ∀ x y, b x y = b y x)
    (hb_pos : ∀ x, x ≠ 0 → 0 < b x x)
    (T : V →ₗ[ℝ] V)
    (hT_sym : ∀ x y, b (T x) y = b x (T y)) :
    ∃ (c : ℝ) (v : V), v ≠ 0 ∧ T v = c • v := by
  let core : InnerProductSpace.Core ℝ V :=
    { inner := fun x y => b x y
      conj_inner_symm := fun x y => by simp [hb_sym x y]
      re_inner_nonneg := fun x => by
        by_cases hx : x = 0
        · subst hx
          simp
        · exact le_of_lt (hb_pos x hx)
      definite := fun x hx => by
        by_contra hne
        exact ne_of_gt (hb_pos x hne) hx
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp }
  let : NormedAddCommGroup V := @InnerProductSpace.Core.toNormedAddCommGroup ℝ V _ _ _ core
  let : InnerProductSpace ℝ V := InnerProductSpace.ofCore core.toCore
  have hsym : T.IsSymmetric := fun x y => hT_sym x y
  have heig := hsym.hasEigenvalue_iSup_of_finiteDimensional
  obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
  exact ⟨_, v, hv.2, Module.End.mem_eigenspace_iff.mp hv.1⟩

private lemma simple_unique_scalar
    (A : Type) [NonAssocCommRing A] [Module ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [FiniteDimensional ℝ A] [IsCommJordan A]
    (b₁ b₂ : LinearMap.BilinForm ℝ A)
    (hSimple : OMA.S_mo_357708_c2.IsSimpleAlg A)
    (hb₁ : OMA.S_mo_357708_c2.IsAssocInner (fun x y : A => x * y) b₁)
    (hb₂ : OMA.S_mo_357708_c2.IsAssocInner (fun x y : A => x * y) b₂) :
    ∃! c : ℝ, 0 < c ∧ ∀ x y : A, b₂ x y = c * b₁ x y := by
  let b₁Map : A →ₗ[ℝ] Module.Dual ℝ A := b₁
  have hb₁_inj : Function.Injective b₁Map := by
    intro x y hxy
    by_contra hne
    have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
    have hpos : 0 < b₁ (x - y) (x - y) := hb₁.2.1 (x - y) hsub
    have hzero : b₁ (x - y) (x - y) = 0 := by
      have hdiff : b₁Map (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      change (b₁Map (x - y)) (x - y) = 0
      rw [hdiff]
      rfl
    linarith
  have hb₁_bij : Function.Bijective b₁Map :=
    ⟨hb₁_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℝ) (V := A)).symm).mp hb₁_inj⟩
  let Φ : A ≃ₗ[ℝ] Module.Dual ℝ A := LinearEquiv.ofBijective b₁Map hb₁_bij
  let T : A →ₗ[ℝ] A := Φ.symm.toLinearMap.comp b₂
  have hT_def : ∀ x y : A, b₁ (T x) y = b₂ x y := by
    intro x y
    change (Φ (Φ.symm (b₂ x))) y = b₂ x y
    rw [LinearEquiv.apply_symm_apply]
  have hT_sym : ∀ x y : A, b₁ (T x) y = b₁ x (T y) := by
    intro x y
    rw [hT_def x y, hb₂.1 x y, ← hT_def y x, hb₁.1 (T y) x]
  have hT_mul : ∀ a x : A, T (a * x) = a * T x := by
    intro a x
    apply hb₁_inj
    ext y
    change b₁ (T (a * x)) y = b₁ (a * T x) y
    rw [hT_def (a * x) y, hb₂.2.2 a x y, ← hT_def x (a * y), ← hb₁.2.2 a (T x) y]
  have : Nontrivial A := hSimple.1
  obtain ⟨c, v, hv_ne, hTv⟩ := exists_real_eigenpair b₁ hb₁.1 hb₁.2.1 T hT_sym
  let I : Submodule ℝ A := LinearMap.ker (T - c • LinearMap.id)
  have hI_ideal : ∀ a x : A, x ∈ I → a * x ∈ I := by
    intro a x hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hx ⊢
    rw [hT_mul a x, hx, mul_smul_comm]
  have hv_mem : v ∈ I := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero]
    exact hTv
  have hI_ne_bot : I ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.mem_bot] at hv_mem
    exact hv_ne hv_mem
  have hI_top : I = ⊤ := (hSimple.2 I hI_ideal).resolve_left hI_ne_bot
  have hT_eq : ∀ x : A, T x = c • x := by
    intro x
    have hx : x ∈ I := by
      rw [hI_top]
      trivial
    rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hx
  have hb₂_eq : ∀ x y : A, b₂ x y = c * b₁ x y := by
    intro x y
    rw [← hT_def x y, hT_eq x, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hb₁_v_pos : 0 < b₁ v v := hb₁.2.1 v hv_ne
  have hb₂_v_pos : 0 < b₂ v v := hb₂.2.1 v hv_ne
  have hc_pos : 0 < c := by
    have hEq : b₂ v v = c * b₁ v v := hb₂_eq v v
    nlinarith
  refine ⟨c, ⟨hc_pos, hb₂_eq⟩, ?_⟩
  rintro c' ⟨_, hc'_eq⟩
  have hEq : c' * b₁ v v = c * b₁ v v := by
    rw [← hc'_eq v v, hb₂_eq v v]
  nlinarith

private lemma prod_ortho
    {A B : Type} [NonAssocCommRing A] [Module ℝ A] [NonAssocCommRing B] [Module ℝ B]
    {b : LinearMap.BilinForm ℝ (A × B)}
    (hb : OMA.S_mo_357708_c2.IsAssocInner OMA.S_mo_357708_c2.prodMul b)
    (a : A) (b' : B) :
    b (a, 0) (0, b') = 0 := by
  have h1 : OMA.S_mo_357708_c2.prodMul ((1 : A), (0 : B)) (a, (0 : B)) = (a, 0) := by
    simp [OMA.S_mo_357708_c2.prodMul]
  have h2 : OMA.S_mo_357708_c2.prodMul ((1 : A), (0 : B)) ((0 : A), b') = (0, 0) := by
    simp [OMA.S_mo_357708_c2.prodMul]
  calc
    b (a, 0) (0, b')
      = b (OMA.S_mo_357708_c2.prodMul ((1 : A), (0 : B)) (a, (0 : B))) (0, b') := by rw [h1]
    _ = b (a, 0) (OMA.S_mo_357708_c2.prodMul ((1 : A), (0 : B)) ((0 : A), b')) := hb.2.2 _ _ _
    _ = b (a, 0) (0, 0) := by rw [h2]
    _ = 0 := map_zero (b (a, 0))

private def restrictLeft
    {A B : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    (b : LinearMap.BilinForm ℝ (A × B)) : LinearMap.BilinForm ℝ A :=
  LinearMap.mk₂ ℝ (fun x y : A => b (x, 0) (y, 0))
    (fun x₁ x₂ y => by
      rw [show (x₁ + x₂, (0 : B)) = (x₁, 0) + (x₂, 0) by ext <;> simp, map_add,
        LinearMap.add_apply])
    (fun r x y => by
      rw [show (r • x, (0 : B)) = r • (x, 0) by ext <;> simp, map_smul,
        LinearMap.smul_apply])
    (fun x y₁ y₂ => by
      rw [show (y₁ + y₂, (0 : B)) = (y₁, 0) + (y₂, 0) by ext <;> simp, map_add])
    (fun r x y => by
      rw [show (r • y, (0 : B)) = r • (y, 0) by ext <;> simp, map_smul])

private def restrictRight
    {A B : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    (b : LinearMap.BilinForm ℝ (A × B)) : LinearMap.BilinForm ℝ B :=
  LinearMap.mk₂ ℝ (fun x y : B => b (0, x) (0, y))
    (fun x₁ x₂ y => by
      rw [show ((0 : A), x₁ + x₂) = (0, x₁) + (0, x₂) by ext <;> simp, map_add,
        LinearMap.add_apply])
    (fun r x y => by
      rw [show ((0 : A), r • x) = r • (0, x) by ext <;> simp, map_smul,
        LinearMap.smul_apply])
    (fun x y₁ y₂ => by
      rw [show ((0 : A), y₁ + y₂) = (0, y₁) + (0, y₂) by ext <;> simp, map_add])
    (fun r x y => by
      rw [show ((0 : A), r • y) = r • (0, y) by ext <;> simp, map_smul])

private lemma isAssocInner_restrictLeft
    {A B : Type} [NonAssocCommRing A] [Module ℝ A] [NonAssocCommRing B] [Module ℝ B]
    {b : LinearMap.BilinForm ℝ (A × B)}
    (hb : OMA.S_mo_357708_c2.IsAssocInner OMA.S_mo_357708_c2.prodMul b) :
    OMA.S_mo_357708_c2.IsAssocInner (fun x y : A => x * y) (restrictLeft b) := by
  refine ⟨fun x y => hb.1 (x, 0) (y, 0), ?_, ?_⟩
  · intro x hx
    have hne : (x, (0 : B)) ≠ 0 := by
      intro h0
      exact hx (congrArg Prod.fst h0)
    exact hb.2.1 (x, 0) hne
  · intro x y z
    have h1 : OMA.S_mo_357708_c2.prodMul (x, (0 : B)) (y, (0 : B)) = (x * y, 0) := by
      simp [OMA.S_mo_357708_c2.prodMul]
    have h2 : OMA.S_mo_357708_c2.prodMul (x, (0 : B)) (z, (0 : B)) = (x * z, 0) := by
      simp [OMA.S_mo_357708_c2.prodMul]
    change b (x * y, 0) (z, 0) = b (y, 0) (x * z, 0)
    rw [← h1, ← h2]
    exact hb.2.2 (x, 0) (y, 0) (z, 0)

private lemma isAssocInner_restrictRight
    {A B : Type} [NonAssocCommRing A] [Module ℝ A] [NonAssocCommRing B] [Module ℝ B]
    {b : LinearMap.BilinForm ℝ (A × B)}
    (hb : OMA.S_mo_357708_c2.IsAssocInner OMA.S_mo_357708_c2.prodMul b) :
    OMA.S_mo_357708_c2.IsAssocInner (fun x y : B => x * y) (restrictRight b) := by
  refine ⟨fun x y => hb.1 (0, x) (0, y), ?_, ?_⟩
  · intro x hx
    have hne : ((0 : A), x) ≠ 0 := by
      intro h0
      exact hx (congrArg Prod.snd h0)
    exact hb.2.1 (0, x) hne
  · intro x y z
    have h1 : OMA.S_mo_357708_c2.prodMul ((0 : A), x) ((0 : A), y) = (0, x * y) := by
      simp [OMA.S_mo_357708_c2.prodMul]
    have h2 : OMA.S_mo_357708_c2.prodMul ((0 : A), x) ((0 : A), z) = (0, x * z) := by
      simp [OMA.S_mo_357708_c2.prodMul]
    change b (0, x * y) (0, z) = b (0, y) (0, x * z)
    rw [← h1, ← h2]
    exact hb.2.2 (0, x) (0, y) (0, z)

private lemma isAssocInner_of_weighted_sum
    {A B : Type} [NonAssocCommRing A] [Module ℝ A] [NonAssocCommRing B] [Module ℝ B]
    {bA : LinearMap.BilinForm ℝ A} {bB : LinearMap.BilinForm ℝ B}
    (hbA : OMA.S_mo_357708_c2.IsAssocInner (fun x y : A => x * y) bA)
    (hbB : OMA.S_mo_357708_c2.IsAssocInner (fun x y : B => x * y) bB)
    {b : LinearMap.BilinForm ℝ (A × B)} {cA cB : ℝ} (hcA : 0 < cA) (hcB : 0 < cB)
    (hform : ∀ x y : A × B, b x y = cA * bA x.1 y.1 + cB * bB x.2 y.2) :
    OMA.S_mo_357708_c2.IsAssocInner OMA.S_mo_357708_c2.prodMul b := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    rw [hform x y, hform y x, hbA.1 x.1 y.1, hbB.1 x.2 y.2]
  · intro x hx
    rw [hform x x]
    have hA_nonneg : 0 ≤ bA x.1 x.1 := by
      by_cases hx1 : x.1 = 0
      · rw [hx1]
        simp
      · exact le_of_lt (hbA.2.1 x.1 hx1)
    have hB_nonneg : 0 ≤ bB x.2 x.2 := by
      by_cases hx2 : x.2 = 0
      · rw [hx2]
        simp
      · exact le_of_lt (hbB.2.1 x.2 hx2)
    by_cases hx1 : x.1 = 0
    · have hx2 : x.2 ≠ 0 := by
        intro h2
        apply hx
        exact Prod.ext hx1 h2
      have hB_pos : 0 < bB x.2 x.2 := hbB.2.1 x.2 hx2
      nlinarith
    · have hA_pos : 0 < bA x.1 x.1 := hbA.2.1 x.1 hx1
      nlinarith
  · intro x y z
    rw [hform (OMA.S_mo_357708_c2.prodMul x y) z, hform y (OMA.S_mo_357708_c2.prodMul x z)]
    simp only [OMA.S_mo_357708_c2.prodMul]
    rw [hbA.2.2 x.1 y.1 z.1, hbB.2.2 x.2 y.2 z.2]

private def weightedForm
    {A B : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    (bA : LinearMap.BilinForm ℝ A) (bB : LinearMap.BilinForm ℝ B) (cA cB : ℝ) :
    LinearMap.BilinForm ℝ (A × B) :=
  LinearMap.mk₂ ℝ (fun x y : A × B => cA * bA x.1 y.1 + cB * bB x.2 y.2)
    (fun x₁ x₂ y => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
      ring)
    (fun r x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring)
    (fun x y₁ y₂ => by
      simp only [Prod.fst_add, Prod.snd_add, map_add]
      ring)
    (fun r x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]
      ring)

private lemma prod_unique_params
    (A B : Type) [NonAssocCommRing A] [Module ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [FiniteDimensional ℝ A] [IsCommJordan A]
    [NonAssocCommRing B] [Module ℝ B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B]
    [FiniteDimensional ℝ B] [IsCommJordan B]
    (bA : LinearMap.BilinForm ℝ A) (bB : LinearMap.BilinForm ℝ B)
    (hSimpleA : OMA.S_mo_357708_c2.IsSimpleAlg A)
    (hSimpleB : OMA.S_mo_357708_c2.IsSimpleAlg B)
    (hbA : OMA.S_mo_357708_c2.IsAssocInner (fun x y : A => x * y) bA)
    (hbB : OMA.S_mo_357708_c2.IsAssocInner (fun x y : B => x * y) bB)
    (b : LinearMap.BilinForm ℝ (A × B))
    (hb : OMA.S_mo_357708_c2.IsAssocInner OMA.S_mo_357708_c2.prodMul b) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
      ∀ x y : A × B, b x y = p.1 * bA x.1 y.1 + p.2 * bB x.2 y.2 := by
  have hortho : ∀ a : A, ∀ b' : B, b (a, 0) (0, b') = 0 := prod_ortho hb
  obtain ⟨cA, ⟨hcA_pos, hcA_eq⟩, _⟩ :=
    simple_unique_scalar A bA (restrictLeft b) hSimpleA hbA (isAssocInner_restrictLeft hb)
  obtain ⟨cB, ⟨hcB_pos, hcB_eq⟩, _⟩ :=
    simple_unique_scalar B bB (restrictRight b) hSimpleB hbB (isAssocInner_restrictRight hb)
  have hform : ∀ x y : A × B, b x y = cA * bA x.1 y.1 + cB * bB x.2 y.2 := by
    intro x y
    have hx : x = (x.1, 0) + (0, x.2) := by ext <;> simp
    have hy : y = (y.1, 0) + (0, y.2) := by ext <;> simp
    have hcross1 : b (x.1, 0) (0, y.2) = 0 := hortho x.1 y.2
    have hcross2 : b (0, x.2) (y.1, 0) = 0 := by
      rw [hb.1]
      exact hortho y.1 x.2
    have hL : b (x.1, 0) (y.1, 0) = cA * bA x.1 y.1 := hcA_eq x.1 y.1
    have hR : b (0, x.2) (0, y.2) = cB * bB x.2 y.2 := hcB_eq x.2 y.2
    conv_lhs => rw [hx, hy]
    simp only [map_add, LinearMap.add_apply, hcross1, hcross2, hL, hR, add_zero, zero_add]
  refine ⟨(cA, cB), ⟨hcA_pos, hcB_pos, hform⟩, ?_⟩
  rintro ⟨cA', cB'⟩ ⟨_, _, hform'⟩
  have : Nontrivial A := hSimpleA.1
  have : Nontrivial B := hSimpleB.1
  obtain ⟨a₀, ha₀⟩ : ∃ a : A, a ≠ 0 := exists_ne 0
  obtain ⟨b₀, hb₀⟩ : ∃ b' : B, b' ≠ 0 := exists_ne 0
  have hA_pos : 0 < bA a₀ a₀ := hbA.2.1 a₀ ha₀
  have hB_pos : 0 < bB b₀ b₀ := hbB.2.1 b₀ hb₀
  have hEqA : cA' * bA a₀ a₀ = cA * bA a₀ a₀ := by
    have h1 := hform' (a₀, 0) (a₀, 0)
    have h2 := hform (a₀, 0) (a₀, 0)
    simp only [map_zero, mul_zero, add_zero] at h1 h2
    linarith
  have hEqB : cB' * bB b₀ b₀ = cB * bB b₀ b₀ := by
    have h1 := hform' (0, b₀) (0, b₀)
    have h2 := hform (0, b₀) (0, b₀)
    simp only [map_zero, mul_zero, zero_add] at h1 h2
    linarith
  exact Prod.ext (by nlinarith) (by nlinarith)

end MO357708C2Proof

theorem OMA.solution : type_of% @OMA.S_mo_357708_c2.main := by
  refine ⟨MO357708C2Proof.simple_unique_scalar, ?_⟩
  intro A B _ _ _ _ _ _ _ _ _ _ _ _ bA bB hSimpleA hSimpleB hbA hbB
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b
    constructor
    · intro hb
      obtain ⟨⟨cA, cB⟩, ⟨hcA, hcB, hform⟩, _⟩ :=
        MO357708C2Proof.prod_unique_params A B bA bB hSimpleA hSimpleB hbA hbB b hb
      exact ⟨cA, cB, hcA, hcB, hform⟩
    · rintro ⟨cA, cB, hcA, hcB, hform⟩
      exact MO357708C2Proof.isAssocInner_of_weighted_sum hbA hbB hcA hcB hform
  · intro b hb
    exact ⟨MO357708C2Proof.prod_ortho hb,
      MO357708C2Proof.prod_unique_params A B bA bB hSimpleA hSimpleB hbA hbB b hb⟩
  · intro b a₀ b₀ ha₀ hb₀ hb hnormA hnormB x y
    obtain ⟨⟨cA, cB⟩, ⟨_, _, hform⟩, _⟩ :=
      MO357708C2Proof.prod_unique_params A B bA bB hSimpleA hSimpleB hbA hbB b hb
    have hA_pos : 0 < bA a₀ a₀ := hbA.2.1 a₀ ha₀
    have hB_pos : 0 < bB b₀ b₀ := hbB.2.1 b₀ hb₀
    have hEqA : cA * bA a₀ a₀ = bA a₀ a₀ := by
      have h1 := hform (a₀, 0) (a₀, 0)
      simp only [map_zero, mul_zero, add_zero] at h1
      linarith
    have hEqB : cB * bB b₀ b₀ = bB b₀ b₀ := by
      have h1 := hform (0, b₀) (0, b₀)
      simp only [map_zero, mul_zero, zero_add] at h1
      linarith
    have hcA1 : cA = 1 := by nlinarith
    have hcB1 : cB = 1 := by nlinarith
    rw [hform x y, hcA1, hcB1, one_mul, one_mul]
  · refine ⟨MO357708C2Proof.weightedForm bA bB 1 2, ?_, ?_⟩
    · exact MO357708C2Proof.isAssocInner_of_weighted_sum hbA hbB (by norm_num) (by norm_num)
        (fun x y => rfl)
    · rintro ⟨c, hc⟩
      have : Nontrivial A := hSimpleA.1
      have : Nontrivial B := hSimpleB.1
      obtain ⟨a₀, ha₀⟩ : ∃ a : A, a ≠ 0 := exists_ne 0
      obtain ⟨b₀, hb₀⟩ : ∃ b' : B, b' ≠ 0 := exists_ne 0
      have hA_pos : 0 < bA a₀ a₀ := hbA.2.1 a₀ ha₀
      have hB_pos : 0 < bB b₀ b₀ := hbB.2.1 b₀ hb₀
      have h1 : bA a₀ a₀ = c * bA a₀ a₀ := by
        have h := hc (a₀, 0) (a₀, 0)
        change 1 * bA a₀ a₀ + 2 * bB 0 0 = c * (bA a₀ a₀ + bB 0 0) at h
        simp only [map_zero, mul_zero, add_zero, one_mul] at h
        exact h
      have h2 : 2 * bB b₀ b₀ = c * bB b₀ b₀ := by
        have h := hc (0, b₀) (0, b₀)
        change 1 * bA 0 0 + 2 * bB b₀ b₀ = c * (bA 0 0 + bB b₀ b₀) at h
        simp only [map_zero, mul_zero, zero_add] at h
        exact h
      have hc1 : c = 1 := by nlinarith
      have hc2 : c = 2 := by nlinarith
      linarith
