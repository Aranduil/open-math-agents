import OMAStatements.S_mo_180418_c2

namespace OMA.P_mo_180418_c2

open OMA.S_mo_180418_c2

section BasicCore

private abbrev coreQuot {G : Type} [Group G] (H : Subgroup G) : Subgroup (G ⧸ H.normalCore) :=
  H.map (QuotientGroup.mk' H.normalCore)

private lemma mem_normalCore_iff {G : Type} [Group G] {H : Subgroup G} {x : G} :
    x ∈ H.normalCore ↔ ∀ g : G, g * x * g⁻¹ ∈ H :=
  Iff.rfl

private lemma coreQuot_normalCore {G : Type} [Group G] (H : Subgroup G) :
    (coreQuot H).normalCore = ⊥ := by
  rw [eq_bot_iff]
  intro q hq
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H.normalCore q
  change QuotientGroup.mk' H.normalCore x = 1
  rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk', mem_normalCore_iff]
  intro g
  have hgx : QuotientGroup.mk' H.normalCore (g * x * g⁻¹) ∈ coreQuot H := by
    have h1 := mem_normalCore_iff.mp hq (QuotientGroup.mk' H.normalCore g)
    simpa [map_mul, map_inv] using h1
  rcases Subgroup.mem_map.mp hgx with ⟨h, hhH, hheq⟩
  have hdiff : h⁻¹ * (g * x * g⁻¹) ∈ H.normalCore := by
    rw [← QuotientGroup.ker_mk' H.normalCore, MonoidHom.mem_ker, map_mul, map_inv, hheq,
      inv_mul_cancel]
  have hmul := H.mul_mem hhH (Subgroup.normalCore_le H hdiff)
  simpa [mul_assoc] using hmul

private lemma coreQuot_eq_top_iff {G : Type} [Group G] (H : Subgroup G) :
    coreQuot H = ⊤ ↔ H = ⊤ := by
  constructor
  · intro htop
    rw [eq_top_iff]
    intro x _
    have hx : QuotientGroup.mk' H.normalCore x ∈ coreQuot H := by
      rw [htop]
      trivial
    rcases Subgroup.mem_map.mp hx with ⟨h, hhH, hheq⟩
    have hdiff : h⁻¹ * x ∈ H.normalCore := by
      rw [← QuotientGroup.ker_mk' H.normalCore, MonoidHom.mem_ker, map_mul, map_inv, hheq,
        inv_mul_cancel]
    have hmul := H.mul_mem hhH (Subgroup.normalCore_le H hdiff)
    simpa [mul_assoc] using hmul
  · intro htop
    rw [eq_top_iff]
    intro q _
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H.normalCore q
    exact Subgroup.mem_map.mpr ⟨x, by rw [htop]; trivial, rfl⟩

private lemma mk'_normalCore_bijective {G : Type} [Group G] {H : Subgroup G}
    (hcore : H.normalCore = ⊥) : Function.Bijective (QuotientGroup.mk' H.normalCore) := by
  refine ⟨?_, QuotientGroup.mk'_surjective H.normalCore⟩
  rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk', hcore]

private lemma equiv'_symm {G D : Type} [Group G] [Group D] {A : Subgroup G} {C : Subgroup D}
    (h : Equiv' A C) : Equiv' C A := by
  rcases h with ⟨φ, hφ⟩
  refine ⟨φ.symm, ?_⟩
  rw [← hφ, Subgroup.map_map]
  have hcomp : φ.symm.toMonoidHom.comp φ.toMonoidHom = MonoidHom.id _ := by
    ext x
    simp
  rw [hcomp, Subgroup.map_id]

private lemma equiv'_trans {G D E : Type} [Group G] [Group D] [Group E]
    {A : Subgroup G} {B : Subgroup D} {C : Subgroup E}
    (h1 : Equiv' A B) (h2 : Equiv' B C) : Equiv' A C := by
  rcases h1 with ⟨φ, hφ⟩
  rcases h2 with ⟨ψ, hψ⟩
  refine ⟨φ.trans ψ, ?_⟩
  change (coreQuot A).map (ψ.toMonoidHom.comp φ.toMonoidHom) = coreQuot C
  rw [← Subgroup.map_map, hφ, hψ]

private lemma equiv'_coreQuot {G : Type} [Group G] (H : Subgroup G) : Equiv' H (coreQuot H) := by
  let e := MulEquiv.ofBijective (QuotientGroup.mk' (coreQuot H).normalCore)
    (mk'_normalCore_bijective (coreQuot_normalCore H))
  exact ⟨e, rfl⟩

private lemma equiv'_of_mulEquiv {G D : Type} [Group G] [Group D]
    {A : Subgroup G} {C : Subgroup D} (φ : G ≃* D) (h : A.map φ.toMonoidHom = C) :
    Equiv' A C := by
  let f : G →* (D ⧸ C.normalCore) := (QuotientGroup.mk' C.normalCore).comp φ.toMonoidHom
  have hker : ∀ x : G, f x = 1 ↔ x ∈ A.normalCore := by
    intro x
    change QuotientGroup.mk' C.normalCore (φ x) = 1 ↔ x ∈ A.normalCore
    rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk', mem_normalCore_iff, mem_normalCore_iff]
    constructor
    · intro hx g
      have h1 : φ (g * x * g⁻¹) ∈ C := by
        simpa [map_mul, map_inv] using hx (φ g)
      rw [← h, Subgroup.mem_map] at h1
      rcases h1 with ⟨a, haA, haeq⟩
      exact φ.injective haeq ▸ haA
    · intro hx d
      have h1 : φ (φ.symm d * x * (φ.symm d)⁻¹) ∈ C := by
        rw [← h]
        exact Subgroup.mem_map.mpr ⟨_, hx (φ.symm d), rfl⟩
      simpa [map_mul, map_inv] using h1
  let ψ : (G ⧸ A.normalCore) →* (D ⧸ C.normalCore) :=
    QuotientGroup.lift A.normalCore f (fun x hx => (hker x).mpr hx)
  have hψ_inj : Function.Injective ψ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective A.normalCore q
    change QuotientGroup.mk' A.normalCore x = 1
    rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    rw [MonoidHom.mem_ker] at hq
    exact (hker x).mp hq
  have hψ_surj : Function.Surjective ψ := by
    intro q
    obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective C.normalCore q
    refine ⟨QuotientGroup.mk' A.normalCore (φ.symm d), ?_⟩
    simp [ψ, f]
  refine ⟨MulEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩, ?_⟩
  change (A.map (QuotientGroup.mk' A.normalCore)).map ψ = C.map (QuotientGroup.mk' C.normalCore)
  rw [Subgroup.map_map]
  have hcomp : ψ.comp (QuotientGroup.mk' A.normalCore) = f := by
    ext x
    rfl
  rw [hcomp]
  change A.map ((QuotientGroup.mk' C.normalCore).comp φ.toMonoidHom) = _
  rw [← Subgroup.map_map, h]

private lemma mulEquiv_of_equiv'_of_coreFree {G D : Type} [Group G] [Group D]
    {A : Subgroup G} {C : Subgroup D}
    (hA : A.normalCore = ⊥) (hC : C.normalCore = ⊥) (h : Equiv' A C) :
    ∃ φ : G ≃* D, A.map φ.toMonoidHom = C := by
  rcases h with ⟨ψ, hψ⟩
  let eA := MulEquiv.ofBijective (QuotientGroup.mk' A.normalCore) (mk'_normalCore_bijective hA)
  let eC := MulEquiv.ofBijective (QuotientGroup.mk' C.normalCore) (mk'_normalCore_bijective hC)
  refine ⟨eA.trans (ψ.trans eC.symm), ?_⟩
  change A.map (eC.symm.toMonoidHom.comp (ψ.toMonoidHom.comp eA.toMonoidHom)) = C
  rw [← Subgroup.map_map, ← Subgroup.map_map]
  have h1 : (A.map eA.toMonoidHom).map ψ.toMonoidHom = C.map eC.toMonoidHom := hψ
  rw [h1, Subgroup.map_map]
  have hcomp : eC.symm.toMonoidHom.comp eC.toMonoidHom = MonoidHom.id D := by
    ext x
    simp
  rw [hcomp, Subgroup.map_id]

private lemma indecomposable_of_equiv' {G D : Type} [Group G] [Group D]
    {A : Subgroup G} {C : Subgroup D} (h : Equiv' A C) (hA : Indecomposable A) :
    Indecomposable C := by
  intro G₁ G₂ _ _ _ _ H₁ H₂ hC
  exact hA G₁ G₂ H₁ H₂ (equiv'_trans h hC)

private lemma normalCore_prod {G₁ G₂ : Type} [Group G₁] [Group G₂]
    (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) :
    (H₁.prod H₂).normalCore = H₁.normalCore.prod H₂.normalCore := by
  ext p
  simp only [mem_normalCore_iff, Subgroup.mem_prod]
  constructor
  · intro hp
    refine ⟨fun g₁ => ?_, fun g₂ => ?_⟩
    · exact (hp (g₁, 1)).left
    · exact (hp (1, g₂)).right
  · rintro ⟨hp₁, hp₂⟩ ⟨g₁, g₂⟩
    exact ⟨hp₁ g₁, hp₂ g₂⟩

private lemma normalCore_pi {ι : Type} {G : ι → Type} [∀ i, Group (G i)]
    (H : ∀ i, Subgroup (G i)) :
    (Subgroup.pi Set.univ H).normalCore = Subgroup.pi Set.univ (fun i => (H i).normalCore) := by
  classical
  ext x
  simp only [mem_normalCore_iff, Subgroup.mem_pi, Set.mem_univ, forall_true_left]
  constructor
  · intro hx i a
    have h1 := hx (Pi.mulSingle i a) i
    simpa using h1
  · intro hx g i
    exact hx i (g i)

private lemma prod_coreQuot_equiv {G₁ G₂ : Type} [Group G₁] [Group G₂]
    (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) :
    ∃ φ : ((G₁ × G₂) ⧸ (H₁.prod H₂).normalCore) ≃*
        (G₁ ⧸ H₁.normalCore) × (G₂ ⧸ H₂.normalCore),
      (coreQuot (H₁.prod H₂)).map φ.toMonoidHom = (coreQuot H₁).prod (coreQuot H₂) := by
  let f : (G₁ × G₂) →* (G₁ ⧸ H₁.normalCore) × (G₂ ⧸ H₂.normalCore) :=
    MonoidHom.prodMap (QuotientGroup.mk' H₁.normalCore) (QuotientGroup.mk' H₂.normalCore)
  have hker : ∀ p : G₁ × G₂, f p = 1 ↔ p ∈ (H₁.prod H₂).normalCore := by
    intro p
    rw [normalCore_prod, Subgroup.mem_prod]
    change (QuotientGroup.mk' H₁.normalCore p.fst, QuotientGroup.mk' H₂.normalCore p.snd) = (1, 1) ↔
      p.fst ∈ H₁.normalCore ∧ p.snd ∈ H₂.normalCore
    rw [Prod.mk.injEq, ← MonoidHom.mem_ker, ← MonoidHom.mem_ker,
      QuotientGroup.ker_mk', QuotientGroup.ker_mk']
  let ψ : ((G₁ × G₂) ⧸ (H₁.prod H₂).normalCore) →*
      (G₁ ⧸ H₁.normalCore) × (G₂ ⧸ H₂.normalCore) :=
    QuotientGroup.lift (H₁.prod H₂).normalCore f (fun p hp => (hker p).mpr hp)
  have hψ_inj : Function.Injective ψ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro q hq
    obtain ⟨p, rfl⟩ := QuotientGroup.mk'_surjective (H₁.prod H₂).normalCore q
    change QuotientGroup.mk' (H₁.prod H₂).normalCore p = 1
    rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    rw [MonoidHom.mem_ker] at hq
    exact (hker p).mp hq
  have hψ_surj : Function.Surjective ψ := by
    intro ⟨q₁, q₂⟩
    obtain ⟨x₁, rfl⟩ := QuotientGroup.mk'_surjective H₁.normalCore q₁
    obtain ⟨x₂, rfl⟩ := QuotientGroup.mk'_surjective H₂.normalCore q₂
    exact ⟨QuotientGroup.mk' (H₁.prod H₂).normalCore (x₁, x₂), rfl⟩
  refine ⟨MulEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩, ?_⟩
  change (coreQuot (H₁.prod H₂)).map ψ = (coreQuot H₁).prod (coreQuot H₂)
  rw [Subgroup.map_map]
  have hcomp : ψ.comp (QuotientGroup.mk' (H₁.prod H₂).normalCore) = f := by
    apply MonoidHom.ext
    intro p
    rfl
  rw [hcomp]
  ext ⟨q₁, q₂⟩
  simp only [Subgroup.mem_map, Subgroup.mem_prod, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, hfab⟩
    have h1 := congrArg Prod.fst hfab
    have h2 := congrArg Prod.snd hfab
    exact ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩
  · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩

private lemma equiv'_prod_congr {G₁ G₂ D₁ D₂ : Type}
    [Group G₁] [Group G₂] [Group D₁] [Group D₂]
    {A₁ : Subgroup G₁} {A₂ : Subgroup G₂} {C₁ : Subgroup D₁} {C₂ : Subgroup D₂}
    (h1 : Equiv' A₁ C₁) (h2 : Equiv' A₂ C₂) : Equiv' (A₁.prod A₂) (C₁.prod C₂) := by
  rcases h1 with ⟨φ₁, hφ₁⟩
  rcases h2 with ⟨φ₂, hφ₂⟩
  change (coreQuot A₁).map φ₁.toMonoidHom = coreQuot C₁ at hφ₁
  change (coreQuot A₂).map φ₂.toMonoidHom = coreQuot C₂ at hφ₂
  rcases prod_coreQuot_equiv A₁ A₂ with ⟨eA, heA⟩
  rcases prod_coreQuot_equiv C₁ C₂ with ⟨eC, heC⟩
  refine ⟨eA.trans ((φ₁.prodCongr φ₂).trans eC.symm), ?_⟩
  change (coreQuot (A₁.prod A₂)).map
    (eC.symm.toMonoidHom.comp ((φ₁.prodCongr φ₂).toMonoidHom.comp eA.toMonoidHom)) =
    coreQuot (C₁.prod C₂)
  rw [← Subgroup.map_map, ← Subgroup.map_map, heA]
  have hmid : ((coreQuot A₁).prod (coreQuot A₂)).map (φ₁.prodCongr φ₂).toMonoidHom =
      (coreQuot C₁).prod (coreQuot C₂) := by
    ext ⟨y₁, y₂⟩
    constructor
    · intro hy
      rcases Subgroup.mem_map.mp hy with ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, hxy⟩
      have hfst : φ₁ x₁ = y₁ := congrArg Prod.fst hxy
      have hsnd : φ₂ x₂ = y₂ := congrArg Prod.snd hxy
      refine ⟨?_, ?_⟩
      · change y₁ ∈ coreQuot C₁
        rw [← hφ₁]
        exact Subgroup.mem_map.mpr ⟨x₁, hx₁, hfst⟩
      · change y₂ ∈ coreQuot C₂
        rw [← hφ₂]
        exact Subgroup.mem_map.mpr ⟨x₂, hx₂, hsnd⟩
    · rintro ⟨hy₁, hy₂⟩
      change y₁ ∈ coreQuot C₁ at hy₁
      change y₂ ∈ coreQuot C₂ at hy₂
      rw [← hφ₁] at hy₁
      rw [← hφ₂] at hy₂
      rcases Subgroup.mem_map.mp hy₁ with ⟨x₁, hx₁, rfl⟩
      rcases Subgroup.mem_map.mp hy₂ with ⟨x₂, hx₂, rfl⟩
      exact Subgroup.mem_map.mpr ⟨(x₁, x₂), ⟨hx₁, hx₂⟩, rfl⟩
  rw [hmid, ← heC, Subgroup.map_map]
  have hcomp : eC.symm.toMonoidHom.comp eC.toMonoidHom = MonoidHom.id _ := by
    ext x
    simp
  rw [hcomp, Subgroup.map_id]

private lemma equiv'_pi_coreQuot {ι : Type} {G : ι → Type} [∀ i, Group (G i)]
    (H : ∀ i, Subgroup (G i)) :
    Equiv' (Subgroup.pi Set.univ H) (Subgroup.pi Set.univ (fun i => coreQuot (H i))) := by
  let f : (∀ i, G i) →* (∀ i, G i ⧸ (H i).normalCore) :=
    { toFun := fun x i => QuotientGroup.mk' (H i).normalCore (x i)
      map_one' := by ext i; exact map_one _
      map_mul' := fun x y => by ext i; exact map_mul _ _ _ }
  have hker : ∀ x : ∀ i, G i, f x = 1 ↔ x ∈ (Subgroup.pi Set.univ H).normalCore := by
    intro x
    rw [normalCore_pi]
    simp only [Subgroup.mem_pi, Set.mem_univ, forall_true_left, funext_iff, Pi.one_apply]
    constructor
    · intro hx i
      have h1 : x i ∈ (QuotientGroup.mk' (H i).normalCore).ker := hx i
      rwa [QuotientGroup.ker_mk'] at h1
    · intro hx i
      have h1 : x i ∈ (QuotientGroup.mk' (H i).normalCore).ker := by
        rw [QuotientGroup.ker_mk']
        exact hx i
      exact h1
  let ψ : ((∀ i, G i) ⧸ (Subgroup.pi Set.univ H).normalCore) →*
      (∀ i, G i ⧸ (H i).normalCore) :=
    QuotientGroup.lift (Subgroup.pi Set.univ H).normalCore f (fun x hx => (hker x).mpr hx)
  have hψ_inj : Function.Injective ψ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.pi Set.univ H).normalCore q
    change QuotientGroup.mk' (Subgroup.pi Set.univ H).normalCore x = 1
    rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    rw [MonoidHom.mem_ker] at hq
    exact (hker x).mp hq
  have hψ_surj : Function.Surjective ψ := by
    intro q
    let x : ∀ i, G i := fun i => Classical.choose (QuotientGroup.mk'_surjective (H i).normalCore (q i))
    refine ⟨QuotientGroup.mk' (Subgroup.pi Set.univ H).normalCore x, ?_⟩
    ext i
    exact Classical.choose_spec (QuotientGroup.mk'_surjective (H i).normalCore (q i))
  have hcore_rhs : (Subgroup.pi Set.univ (fun i => coreQuot (H i))).normalCore = ⊥ := by
    rw [normalCore_pi, eq_bot_iff]
    intro q hq
    ext i
    have hi : q i ∈ (coreQuot (H i)).normalCore := hq i trivial
    rw [coreQuot_normalCore] at hi
    exact hi
  let e1 := MulEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
  let e2 := MulEquiv.ofBijective
    (QuotientGroup.mk' (Subgroup.pi Set.univ (fun i => coreQuot (H i))).normalCore)
    (mk'_normalCore_bijective hcore_rhs)
  refine ⟨e1.trans e2, ?_⟩
  change (coreQuot (Subgroup.pi Set.univ H)).map (e2.toMonoidHom.comp ψ) =
    (Subgroup.pi Set.univ (fun i => coreQuot (H i))).map e2.toMonoidHom
  rw [← Subgroup.map_map]
  congr 1
  rw [Subgroup.map_map]
  have hcomp : ψ.comp (QuotientGroup.mk' (Subgroup.pi Set.univ H).normalCore) = f := by
    apply MonoidHom.ext
    intro x
    rfl
  rw [hcomp]
  ext q
  simp only [Subgroup.mem_map, Subgroup.mem_pi, Set.mem_univ, forall_true_left]
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    exact Subgroup.mem_map.mpr ⟨x i, hx i, rfl⟩
  · intro hq
    have hex : ∀ i, ∃ a ∈ H i, QuotientGroup.mk' (H i).normalCore a = q i := fun i =>
      Subgroup.mem_map.mp (hq i)
    refine ⟨fun i => Classical.choose (hex i), fun i => (Classical.choose_spec (hex i)).left, ?_⟩
    ext i
    exact (Classical.choose_spec (hex i)).right

end BasicCore

section Clause1

private theorem clause1 (G : Type) [Group G] [Finite G] (H : Subgroup G)
    (hco : IsCoatom H) : Indecomposable H := by
  intro G₁ G₂ _ _ _ _ H₁ H₂ heq
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h1, h2⟩
  rcases heq with ⟨φ₁, hφ₁⟩
  rcases prod_coreQuot_equiv H₁ H₂ with ⟨φ₂, hφ₂⟩
  let φ := φ₁.trans φ₂
  have hφ : (coreQuot H).map φ.toMonoidHom = (coreQuot H₁).prod (coreQuot H₂) := by
    change (coreQuot H).map (φ₂.toMonoidHom.comp φ₁.toMonoidHom) = _
    rw [← Subgroup.map_map, hφ₁, hφ₂]
  have h1' : coreQuot H₁ ≠ ⊤ := mt (coreQuot_eq_top_iff H₁).mp h1
  have h2' : coreQuot H₂ ≠ ⊤ := mt (coreQuot_eq_top_iff H₂).mp h2
  have ⟨a, ha⟩ : ∃ a : G₁ ⧸ H₁.normalCore, a ∉ coreQuot H₁ := by
    by_contra hall
    push Not at hall
    exact h1' (eq_top_iff.mpr fun x _ => hall x)
  have ⟨b, hb⟩ : ∃ b : G₂ ⧸ H₂.normalCore, b ∉ coreQuot H₂ := by
    by_contra hall
    push Not at hall
    exact h2' (eq_top_iff.mpr fun x _ => hall x)
  let M : Subgroup ((G₁ ⧸ H₁.normalCore) × (G₂ ⧸ H₂.normalCore)) := (coreQuot H₁).prod ⊤
  let K : Subgroup G := (M.comap φ.toMonoidHom).comap (QuotientGroup.mk' H.normalCore)
  have hHK : H ≤ K := by
    intro x hx
    have hx' : φ (QuotientGroup.mk' H.normalCore x) ∈ (coreQuot H₁).prod (coreQuot H₂) := by
      rw [← hφ]
      exact Subgroup.mem_map.mpr ⟨QuotientGroup.mk' H.normalCore x,
        Subgroup.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨hx'.left, trivial⟩
  have hHltK : H < K := by
    refine lt_of_le_of_ne hHK ?_
    intro heqK
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective H.normalCore (φ.symm (1, b))
    have hgK : g ∈ K := by
      change φ (QuotientGroup.mk' H.normalCore g) ∈ M
      rw [hg, φ.apply_symm_apply]
      exact ⟨(coreQuot H₁).one_mem, trivial⟩
    have hgH : g ∈ H := heqK ▸ hgK
    have hg' : φ (QuotientGroup.mk' H.normalCore g) ∈ (coreQuot H₁).prod (coreQuot H₂) := by
      rw [← hφ]
      exact Subgroup.mem_map.mpr ⟨QuotientGroup.mk' H.normalCore g,
        Subgroup.mem_map.mpr ⟨g, hgH, rfl⟩, rfl⟩
    rw [hg, φ.apply_symm_apply] at hg'
    exact hb hg'.right
  have hKtop : K = ⊤ := hco.right K hHltK
  obtain ⟨g', hg'⟩ := QuotientGroup.mk'_surjective H.normalCore (φ.symm (a, 1))
  have hg'K : g' ∈ K := by
    rw [hKtop]
    trivial
  have hg'M : φ (QuotientGroup.mk' H.normalCore g') ∈ M := hg'K
  rw [hg', φ.apply_symm_apply] at hg'M
  exact ha hg'M.left

end Clause1

section Clause3

private lemma equiv'_top_of_subsingleton {G D : Type} [Group G] [Group D]
    (H : Subgroup G) (hH : H = ⊤) (K : Subgroup D) [Subsingleton D] : Equiv' H K := by
  have hsubG : Subsingleton (G ⧸ H.normalCore) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H.normalCore a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective H.normalCore b
    change (x : G ⧸ H.normalCore) = (y : G ⧸ H.normalCore)
    rw [QuotientGroup.eq, mem_normalCore_iff]
    intro g
    rw [hH]
    trivial
  have hsubD : Subsingleton (D ⧸ K.normalCore) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K.normalCore a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective K.normalCore b
    rw [Subsingleton.elim x y]
  let φ : (G ⧸ H.normalCore) ≃* (D ⧸ K.normalCore) :=
    { toFun := fun _ => 1
      invFun := fun _ => 1
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_mul' := fun _ _ => (mul_one 1).symm }
  refine ⟨φ, ?_⟩
  ext x
  rw [Subsingleton.elim x 1]
  simp

private abbrev famSum {n₁ n₂ : ℕ} (F₁ : Fin n₁ → Type) (F₂ : Fin n₂ → Type) :
    Fin n₁ ⊕ Fin n₂ → Type
  | Sum.inl i => F₁ i
  | Sum.inr j => F₂ j

private lemma equiv'_pi_reindex {α β : Type} (e : β ≃ α)
    (M : α → Type) [∀ a, Group (M a)] (S : ∀ a, Subgroup (M a)) :
    Equiv' (Subgroup.pi Set.univ S) (Subgroup.pi Set.univ (fun b => S (e b))) := by
  let rHom : (∀ a, M a) →* (∀ b, M (e b)) :=
    { toFun := fun f b => f (e b)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hr_inj : Function.Injective rHom := by
    intro f₁ f₂ hf
    funext a
    have h1 : f₁ (e (e.symm a)) = f₂ (e (e.symm a)) := congrFun hf (e.symm a)
    have ha : e (e.symm a) = a := e.apply_symm_apply a
    generalize e (e.symm a) = a' at h1 ha
    subst ha
    exact h1
  have hr_surj : Function.Surjective rHom := by
    intro g
    refine ⟨fun a => cast (congrArg M (e.apply_symm_apply a)) (g (e.symm a)), ?_⟩
    funext b
    apply eq_of_heq
    change HEq (cast (congrArg M (e.apply_symm_apply (e b))) (g (e.symm (e b)))) (g b)
    refine (cast_heq _ _).trans ?_
    rw [e.symm_apply_apply b]
  refine equiv'_of_mulEquiv (MulEquiv.ofBijective rHom ⟨hr_inj, hr_surj⟩) ?_
  ext g
  simp only [Subgroup.mem_map, Subgroup.mem_pi, Set.mem_univ, forall_true_left]
  constructor
  · rintro ⟨f, hf, rfl⟩ b
    exact hf (e b)
  · intro hg
    obtain ⟨f, rfl⟩ := hr_surj g
    refine ⟨f, fun a => ?_, rfl⟩
    have h1 : f (e (e.symm a)) ∈ S (e (e.symm a)) := hg (e.symm a)
    have ha : e (e.symm a) = a := e.apply_symm_apply a
    generalize e (e.symm a) = a' at h1 ha
    subst ha
    exact h1

private lemma equiv'_prod_pi_sum {n₁ n₂ : ℕ}
    (F₁ : Fin n₁ → Type) (instG₁ : ∀ i, Group (F₁ i)) (K₁ : ∀ i, Subgroup (F₁ i))
    (F₂ : Fin n₂ → Type) (instG₂ : ∀ j, Group (F₂ j)) (K₂ : ∀ j, Subgroup (F₂ j)) :
    let _ : ∀ s, Group (famSum F₁ F₂ s) := Sum.rec instG₁ instG₂
    let KSum : ∀ s, Subgroup (famSum F₁ F₂ s) := Sum.rec K₁ K₂
    Equiv' ((Subgroup.pi Set.univ K₁).prod (Subgroup.pi Set.univ K₂))
      (Subgroup.pi Set.univ (fun k : Fin (n₁ + n₂) =>
        KSum ((finSumFinEquiv (m := n₁) (n := n₂)).symm k))) := by
  let _ : ∀ s, Group (famSum F₁ F₂ s) := Sum.rec instG₁ instG₂
  let KSum : ∀ s, Subgroup (famSum F₁ F₂ s) := Sum.rec K₁ K₂
  have h1 : Equiv' ((Subgroup.pi Set.univ K₁).prod (Subgroup.pi Set.univ K₂))
      (Subgroup.pi Set.univ KSum) := by
    let φ₁ : ((∀ i, F₁ i) × (∀ j, F₂ j)) ≃* (∀ s : Fin n₁ ⊕ Fin n₂, famSum F₁ F₂ s) :=
      { toFun := fun p s =>
          match s with
          | Sum.inl i => p.fst i
          | Sum.inr j => p.snd j
        invFun := fun f => (fun i => f (Sum.inl i), fun j => f (Sum.inr j))
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun f => by
          funext s
          cases s <;> rfl
        map_mul' := fun _ _ => by
          funext s
          cases s <;> rfl }
    refine equiv'_of_mulEquiv φ₁ ?_
    ext g
    simp only [Subgroup.mem_map, Subgroup.mem_pi, Subgroup.mem_prod, Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, rfl⟩ s
      cases s with
      | inl i => exact hx₁ i
      | inr j => exact hx₂ j
    · intro hg
      refine ⟨(fun i => g (Sum.inl i), fun j => g (Sum.inr j)),
        ⟨fun i => hg (Sum.inl i), fun j => hg (Sum.inr j)⟩, ?_⟩
      funext s
      cases s <;> rfl
  exact equiv'_trans h1
    (equiv'_pi_reindex (finSumFinEquiv (m := n₁) (n := n₂)).symm (famSum F₁ F₂) KSum)

private abbrev GoodSub {G : Type} [Group G] (K : Subgroup G) : Prop :=
  K ≠ ⊤ ∧ Indecomposable K

private lemma famSum_prop {n₁ n₂ : ℕ}
    (F₁ : Fin n₁ → Type) (instG₁ : ∀ i, Group (F₁ i)) (K₁ : ∀ i, Subgroup (F₁ i))
    (F₂ : Fin n₂ → Type) (instG₂ : ∀ j, Group (F₂ j)) (K₂ : ∀ j, Subgroup (F₂ j))
    (hK₁ : ∀ i, K₁ i ≠ ⊤ ∧ Indecomposable (K₁ i))
    (hK₂ : ∀ j, K₂ j ≠ ⊤ ∧ Indecomposable (K₂ j))
    (s : Fin n₁ ⊕ Fin n₂) :
    @GoodSub (famSum F₁ F₂ s) (Sum.rec instG₁ instG₂ s) (Sum.rec K₁ K₂ s) := by
  cases s with
  | inl i => exact hK₁ i
  | inr j => exact hK₂ j

private lemma one_lt_card_coreQuot_of_ne_top {G : Type} [Group G] [Finite G]
    {H : Subgroup G} (hH : H ≠ ⊤) : 1 < Nat.card (G ⧸ H.normalCore) := by
  have hH' : coreQuot H ≠ ⊤ := mt (coreQuot_eq_top_iff H).mp hH
  have ⟨x, hx⟩ : ∃ x : G ⧸ H.normalCore, x ∉ coreQuot H := by
    by_contra hall
    push Not at hall
    exact hH' (eq_top_iff.mpr fun y _ => hall y)
  have hnt : Nontrivial (G ⧸ H.normalCore) := ⟨⟨x, 1, fun h => hx (h ▸ (coreQuot H).one_mem)⟩⟩
  exact Finite.one_lt_card

private theorem clause3_aux :
    ∀ (k : ℕ) (G : Type) [Group G] [Finite G] (H : Subgroup G),
      Nat.card (G ⧸ H.normalCore) = k →
      ∃ (n : ℕ) (F : Fin n → Type) (_ : ∀ i, Group (F i)) (_ : ∀ i, Finite (F i))
        (K : ∀ i, Subgroup (F i)),
        (∀ i, K i ≠ ⊤ ∧ Indecomposable (K i)) ∧
        Equiv' H (Subgroup.pi Set.univ K) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro G _ _ H hk
    by_cases hH : H = ⊤
    · refine ⟨0, fun _ => PUnit, fun _ => inferInstance, fun _ => inferInstance,
        fun _ => ⊥, fun i => Fin.elim0 i, ?_⟩
      exact equiv'_top_of_subsingleton H hH _
    · by_cases hind : Indecomposable H
      · refine ⟨1, fun _ => G, fun _ => inferInstance, fun _ => inferInstance, fun _ => H,
          fun _ => ⟨hH, hind⟩, ?_⟩
        let e : G ≃* (∀ _ : Fin 1, G) :=
          { toFun := fun g _ => g
            invFun := fun f => f 0
            left_inv := fun _ => rfl
            right_inv := fun f => by
              funext i
              fin_cases i
              rfl
            map_mul' := fun _ _ => rfl }
        refine equiv'_of_mulEquiv e ?_
        ext f
        simp only [Subgroup.mem_map, Subgroup.mem_pi, Set.mem_univ, forall_true_left]
        constructor
        · rintro ⟨g, hg, rfl⟩ _
          exact hg
        · intro hf
          refine ⟨f 0, hf 0, ?_⟩
          funext i
          fin_cases i
          rfl
      · unfold Indecomposable at hind
        push Not at hind
        rcases hind with ⟨G₁, G₂, _, _, _, _, H₁, H₂, heq, h1, h2⟩
        rcases heq with ⟨φ₁, hφ₁⟩
        rcases prod_coreQuot_equiv H₁ H₂ with ⟨φ₂, hφ₂⟩
        have hcard : Nat.card (G ⧸ H.normalCore) =
            Nat.card (G₁ ⧸ H₁.normalCore) * Nat.card (G₂ ⧸ H₂.normalCore) := by
          rw [Nat.card_congr (φ₁.trans φ₂).toEquiv, Nat.card_prod]
        have hlt1 : 1 < Nat.card (G₁ ⧸ H₁.normalCore) := one_lt_card_coreQuot_of_ne_top h1
        have hlt2 : 1 < Nat.card (G₂ ⧸ H₂.normalCore) := one_lt_card_coreQuot_of_ne_top h2
        have hk1 : Nat.card (G₁ ⧸ H₁.normalCore) < k := by
          rw [← hk, hcard]
          exact lt_mul_of_one_lt_right (by omega) hlt2
        have hk2 : Nat.card (G₂ ⧸ H₂.normalCore) < k := by
          rw [← hk, hcard]
          exact lt_mul_of_one_lt_left (by omega) hlt1
        obtain ⟨n₁, F₁, instG₁, instF₁, K₁, hK₁, heq₁⟩ := ih _ hk1 G₁ H₁ rfl
        obtain ⟨n₂, F₂, instG₂, instF₂, K₂, hK₂, heq₂⟩ := ih _ hk2 G₂ H₂ rfl
        let instSum : ∀ s, Group (famSum F₁ F₂ s) := Sum.rec instG₁ instG₂
        let finSum : ∀ s, Finite (famSum F₁ F₂ s) := Sum.rec instF₁ instF₂
        let KSum : ∀ s, Subgroup (famSum F₁ F₂ s) := Sum.rec K₁ K₂
        let e := (finSumFinEquiv (m := n₁) (n := n₂)).symm
        refine ⟨n₁ + n₂, fun j => famSum F₁ F₂ (e j), fun j => instSum (e j),
          fun j => finSum (e j), fun j => KSum (e j),
          fun j => famSum_prop F₁ instG₁ K₁ F₂ instG₂ K₂ hK₁ hK₂ (e j), ?_⟩
        exact equiv'_trans ⟨φ₁, hφ₁⟩
          (equiv'_trans (equiv'_prod_congr heq₁ heq₂)
            (equiv'_prod_pi_sum F₁ instG₁ K₁ F₂ instG₂ K₂))

private theorem clause3 (G : Type) [Group G] [Finite G] (H : Subgroup G) :
    ∃ (n : ℕ) (F : Fin n → Type) (_ : ∀ i, Group (F i)) (_ : ∀ i, Finite (F i))
      (K : ∀ i, Subgroup (F i)),
      (∀ i, K i ≠ ⊤ ∧ Indecomposable (K i)) ∧
      Equiv' H (Subgroup.pi Set.univ K) :=
  clause3_aux (Nat.card (G ⧸ H.normalCore)) G H rfl

end Clause3

section Clause4

private structure NormalPairEnd {G : Type} [Group G] (H : Subgroup G) where
  toMonoidHom : G →* G
  normal : ∀ x g : G, toMonoidHom (x * g * x⁻¹) = x * toMonoidHom g * x⁻¹
  map_mem : ∀ h ∈ H, toMonoidHom h ∈ H

private def NormalPairEnd.id {G : Type} [Group G] (H : Subgroup G) : NormalPairEnd H where
  toMonoidHom := MonoidHom.id G
  normal := fun _ _ => rfl
  map_mem := fun _ hh => hh

private def NormalPairEnd.one {G : Type} [Group G] (H : Subgroup G) : NormalPairEnd H where
  toMonoidHom := 1
  normal := fun x _ => by simp
  map_mem := fun _ _ => H.one_mem

private def NormalPairEnd.comp {G : Type} [Group G] {H : Subgroup G}
    (f g : NormalPairEnd H) : NormalPairEnd H where
  toMonoidHom := f.toMonoidHom.comp g.toMonoidHom
  normal := fun x y => by
    change f.toMonoidHom (g.toMonoidHom (x * y * x⁻¹)) =
      x * f.toMonoidHom (g.toMonoidHom y) * x⁻¹
    rw [g.normal, f.normal]
  map_mem := fun h hh => f.map_mem _ (g.map_mem h hh)

private def NormalPairEnd.iter {G : Type} [Group G] {H : Subgroup G}
    (f : NormalPairEnd H) : ℕ → NormalPairEnd H
  | 0 => NormalPairEnd.id H
  | k + 1 => f.comp (f.iter k)

private lemma NormalPairEnd.iter_apply {G : Type} [Group G] {H : Subgroup G}
    (f : NormalPairEnd H) (k : ℕ) (g : G) :
    (f.iter k).toMonoidHom g = f.toMonoidHom^[k] g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change f.toMonoidHom ((f.iter k).toMonoidHom g) = _
    rw [ih, Function.iterate_succ_apply']

private lemma NormalPairEnd.iter_add {G : Type} [Group G] {H : Subgroup G}
    (f : NormalPairEnd H) (a b : ℕ) (g : G) :
    (f.iter (a + b)).toMonoidHom g = (f.iter a).toMonoidHom ((f.iter b).toMonoidHom g) := by
  rw [NormalPairEnd.iter_apply, NormalPairEnd.iter_apply, NormalPairEnd.iter_apply,
    Function.iterate_add_apply]

private def NormalPairEnd.mulComm {G : Type} [Group G] {H : Subgroup G}
    (f g : NormalPairEnd H) (hcomm : ∀ x y : G, Commute (f.toMonoidHom x) (g.toMonoidHom y)) :
    NormalPairEnd H where
  toMonoidHom :=
    { toFun := fun x => f.toMonoidHom x * g.toMonoidHom x
      map_one' := by simp
      map_mul' := fun x y => by
        rw [map_mul, map_mul, mul_assoc, ← mul_assoc (f.toMonoidHom y),
          (hcomm y x).eq, mul_assoc, ← mul_assoc] }
  normal := fun x y => by
    change f.toMonoidHom (x * y * x⁻¹) * g.toMonoidHom (x * y * x⁻¹) =
      x * (f.toMonoidHom y * g.toMonoidHom y) * x⁻¹
    rw [f.normal, g.normal]
    group
  map_mem := fun h hh => H.mul_mem (f.map_mem h hh) (g.map_mem h hh)

private lemma NormalPairEnd.inv_of_bijective {G : Type} [Group G] [Finite G] {H : Subgroup G}
    (f : NormalPairEnd H) (hbij : Function.Bijective f.toMonoidHom) :
    ∃ g : NormalPairEnd H,
      (∀ x, g.toMonoidHom (f.toMonoidHom x) = x) ∧
      (∀ x, f.toMonoidHom (g.toMonoidHom x) = x) := by
  let e := MulEquiv.ofBijective f.toMonoidHom hbij
  have hH_surj : ∀ h ∈ H, ∃ h' ∈ H, f.toMonoidHom h' = h := by
    let restrict : H → H := fun x => ⟨f.toMonoidHom x.val, f.map_mem x.val x.property⟩
    have hinj : Function.Injective restrict := by
      intro x y hxy
      exact Subtype.ext (hbij.left (congrArg Subtype.val hxy))
    have hsurj := Finite.surjective_of_injective hinj
    intro h hh
    obtain ⟨⟨h', hh'⟩, hEq⟩ := hsurj ⟨h, hh⟩
    exact ⟨h', hh', congrArg Subtype.val hEq⟩
  let g : NormalPairEnd H :=
    { toMonoidHom := e.symm.toMonoidHom
      normal := fun x y => by
        apply hbij.left
        have h1 : f.toMonoidHom (e.symm (x * y * x⁻¹)) = x * y * x⁻¹ := e.apply_symm_apply _
        have h2 : f.toMonoidHom (e.symm y) = y := e.apply_symm_apply _
        change f.toMonoidHom (e.symm (x * y * x⁻¹)) = f.toMonoidHom (x * e.symm y * x⁻¹)
        rw [h1, f.normal, h2]
      map_mem := fun h hh => by
        obtain ⟨h', hh', hEq⟩ := hH_surj h hh
        have hsymm : e.symm h = h' := by
          apply hbij.left
          change e (e.symm h) = f.toMonoidHom h'
          rw [e.apply_symm_apply, hEq]
        change e.symm h ∈ H
        rw [hsymm]
        exact hh' }
  exact ⟨g, fun x => e.symm_apply_apply x, fun x => e.apply_symm_apply x⟩

private lemma range_iter_antitone {G : Type} [Group G] {H : Subgroup G}
    (f : NormalPairEnd H) (k : ℕ) :
    (f.iter (k + 1)).toMonoidHom.range ≤ (f.iter k).toMonoidHom.range := by
  rintro y ⟨x, rfl⟩
  refine ⟨f.toMonoidHom x, ?_⟩
  rw [NormalPairEnd.iter_apply, NormalPairEnd.iter_apply, ← Function.iterate_succ_apply]

private lemma range_iter_succ_eq_map {G : Type} [Group G] {H : Subgroup G}
    (f : NormalPairEnd H) (k : ℕ) :
    (f.iter (k + 1)).toMonoidHom.range = (f.iter k).toMonoidHom.range.map f.toMonoidHom := by
  ext y
  simp only [MonoidHom.mem_range, Subgroup.mem_map]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(f.iter k).toMonoidHom x, ⟨x, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, rfl⟩

private lemma range_iter_const_of_step {G : Type} [Group G] {H : Subgroup G}
    (f : NormalPairEnd H) {k₀ : ℕ}
    (hstep : (f.iter (k₀ + 1)).toMonoidHom.range = (f.iter k₀).toMonoidHom.range) :
    ∀ m : ℕ, (f.iter (k₀ + m)).toMonoidHom.range = (f.iter k₀).toMonoidHom.range := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc, range_iter_succ_eq_map, ih, ← range_iter_succ_eq_map, hstep]

private lemma exists_stabilize {G : Type} [Group G] [Finite G] {H : Subgroup G}
    (f : NormalPairEnd H) :
    ∃ N : ℕ, 1 ≤ N ∧
      (f.iter (N + N)).toMonoidHom.range = (f.iter N).toMonoidHom.range ∧
      (f.iter (N + N)).toMonoidHom.ker = (f.iter N).toMonoidHom.ker := by
  have hsub_eq_of_card : ∀ (S₁ S₂ : Subgroup G), S₁ ≤ S₂ →
      Nat.card S₁ = Nat.card S₂ → S₁ = S₂ := by
    intro S₁ S₂ hle hcard
    cases nonempty_fintype S₁
    cases nonempty_fintype S₂
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
    have hbij : Function.Bijective (Subgroup.inclusion hle) :=
      (Fintype.bijective_iff_injective_and_card (Subgroup.inclusion hle)).mpr
        ⟨Subgroup.inclusion_injective hle, hcard⟩
    apply le_antisymm hle
    intro x hx
    obtain ⟨⟨y, hy⟩, hyx⟩ := hbij.right ⟨x, hx⟩
    have hEq : y = x := congrArg Subtype.val hyx
    exact hEq ▸ hy
  have hex : ∃ k₀ : ℕ,
      (f.iter (k₀ + 1)).toMonoidHom.range = (f.iter k₀).toMonoidHom.range := by
    by_contra hno
    push Not at hno
    have hlt : ∀ k : ℕ, Nat.card (f.iter k).toMonoidHom.range + k ≤ Nat.card G := by
      intro k
      induction k with
      | zero =>
        simp only [add_zero]
        exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      | succ k ih =>
        have hle := range_iter_antitone f k
        have hne := hno k
        have hle_card : Nat.card (f.iter (k + 1)).toMonoidHom.range ≤
            Nat.card (f.iter k).toMonoidHom.range :=
          Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective hle)
        have hcardlt : Nat.card (f.iter (k + 1)).toMonoidHom.range <
            Nat.card (f.iter k).toMonoidHom.range :=
          lt_of_le_of_ne hle_card (fun heq => hne (hsub_eq_of_card _ _ hle heq))
        omega
    have hzero := hlt (Nat.card G)
    have hpos : 0 < Nat.card (f.iter (Nat.card G)).toMonoidHom.range := Nat.card_pos
    omega
  rcases hex with ⟨k₀, hstep⟩
  let N := k₀ + 1
  have hR : (f.iter (N + N)).toMonoidHom.range = (f.iter N).toMonoidHom.range := by
    have h1 := range_iter_const_of_step f hstep (k₀ + 2)
    have h2 := range_iter_const_of_step f hstep 1
    have ha : k₀ + (k₀ + 2) = N + N := by omega
    have hb : k₀ + 1 = N := rfl
    rw [← ha, h1, ← hb, h2]
  have hK_le : (f.iter N).toMonoidHom.ker ≤ (f.iter (N + N)).toMonoidHom.ker := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx ⊢
    rw [NormalPairEnd.iter_add, hx, map_one]
  have hK_eq : (f.iter (N + N)).toMonoidHom.ker = (f.iter N).toMonoidHom.ker := by
    have h1 := Nat.card_congr (QuotientGroup.quotientKerEquivRange (f.iter N).toMonoidHom).toEquiv
    have h2 := Nat.card_congr (QuotientGroup.quotientKerEquivRange (f.iter (N + N)).toMonoidHom).toEquiv
    have hl1 := Subgroup.index_mul_card (f.iter N).toMonoidHom.ker
    have hl2 := Subgroup.index_mul_card (f.iter (N + N)).toMonoidHom.ker
    change Nat.card (G ⧸ (f.iter N).toMonoidHom.ker) = _ at h1
    change Nat.card (G ⧸ (f.iter (N + N)).toMonoidHom.ker) = _ at h2
    rw [Subgroup.index] at hl1 hl2
    rw [h1] at hl1
    rw [h2, hR] at hl2
    have hRpos : 0 < Nat.card (f.iter N).toMonoidHom.range := Nat.card_pos
    have hcard_eq : Nat.card (f.iter (N + N)).toMonoidHom.ker =
        Nat.card (f.iter N).toMonoidHom.ker :=
      Nat.eq_of_mul_eq_mul_left hRpos (hl2.trans hl1.symm)
    exact (hsub_eq_of_card _ _ hK_le hcard_eq.symm).symm
  exact ⟨N, by omega, hR, hK_eq⟩

private lemma fitting_lemma {G : Type} [Group G] [Finite G] {H : Subgroup G}
    (hcore : H.normalCore = ⊥) (hind : Indecomposable H) (f : NormalPairEnd H) :
    Function.Bijective f.toMonoidHom ∨ ∃ N : ℕ, ∀ g : G, f.toMonoidHom^[N] g = 1 := by
  obtain ⟨N, hNge, hR, hK⟩ := exists_stabilize f
  let φ := f.iter N
  let Ker := φ.toMonoidHom.ker
  let Img := φ.toMonoidHom.range
  have hImgNorm : Img.Normal := by
    refine ⟨fun y hy x => ?_⟩
    rcases hy with ⟨g, rfl⟩
    exact ⟨x * g * x⁻¹, φ.normal x g⟩
  have hdisj : Ker ⊓ Img = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨hyK, ⟨x, rfl⟩⟩
    have hx : x ∈ (f.iter (N + N)).toMonoidHom.ker := by
      rw [MonoidHom.mem_ker, NormalPairEnd.iter_add]
      exact hyK
    rw [hK] at hx
    exact hx
  have hcomm : ∀ k ∈ Ker, ∀ y ∈ Img, k * y = y * k := by
    intro k hk y hy
    have h1 : k * y * k⁻¹ * y⁻¹ ∈ Ker := by
      have hconj : y * k⁻¹ * y⁻¹ ∈ Ker := φ.toMonoidHom.normal_ker.conj_mem k⁻¹ (Ker.inv_mem hk) y
      have hmul := Ker.mul_mem hk hconj
      simpa [mul_assoc] using hmul
    have h2 : k * y * k⁻¹ * y⁻¹ ∈ Img :=
      Img.mul_mem (hImgNorm.conj_mem y hy k) (Img.inv_mem hy)
    have hbot : k * y * k⁻¹ * y⁻¹ = 1 := by
      have hm : k * y * k⁻¹ * y⁻¹ ∈ Ker ⊓ Img := ⟨h1, h2⟩
      rw [hdisj] at hm
      exact hm
    calc k * y = (k * y * k⁻¹ * y⁻¹) * (y * k) := by group
      _ = 1 * (y * k) := by rw [hbot]
      _ = y * k := one_mul _
  let mulHom : (Ker × Img) →* G :=
    { toFun := fun p => (p.fst : G) * (p.snd : G)
      map_one' := mul_one 1
      map_mul' := fun ⟨k₁, y₁⟩ ⟨k₂, y₂⟩ => by
        show (k₁ : G) * (k₂ : G) * ((y₁ : G) * (y₂ : G)) =
          (k₁ : G) * (y₁ : G) * ((k₂ : G) * (y₂ : G))
        rw [mul_assoc, ← mul_assoc (k₂ : G), hcomm k₂ k₂.property y₁ y₁.property,
          mul_assoc, ← mul_assoc] }
  have hmul_inj : Function.Injective mulHom := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    rintro ⟨⟨k, hk⟩, ⟨y, hy⟩⟩ hp
    have hky : k * y = 1 := hp
    have hk_eq : k = y⁻¹ := eq_inv_of_mul_eq_one_left hky
    have hk_in : k ∈ Ker ⊓ Img := ⟨hk, hk_eq ▸ Img.inv_mem hy⟩
    rw [hdisj] at hk_in
    have hk1 : k = 1 := hk_in
    have hy1 : y = 1 := by simpa [hk1] using hky
    ext
    · exact hk1
    · exact hy1
  have hmul_surj : Function.Surjective mulHom := by
    intro g
    have hφg : φ.toMonoidHom g ∈ (f.iter (N + N)).toMonoidHom.range := by
      rw [hR]
      exact ⟨g, rfl⟩
    rcases hφg with ⟨x, hx⟩
    let y : G := φ.toMonoidHom x
    have hy : y ∈ Img := ⟨x, rfl⟩
    have hφy : φ.toMonoidHom y = φ.toMonoidHom g := by
      simpa [y, φ, NormalPairEnd.iter_add] using hx
    let k : G := g * y⁻¹
    have hk : k ∈ Ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hφy, mul_inv_cancel]
    refine ⟨(⟨k, hk⟩, ⟨y, hy⟩), ?_⟩
    change g * y⁻¹ * y = g
    simp
  let mulEquiv := MulEquiv.ofBijective mulHom ⟨hmul_inj, hmul_surj⟩
  let HKer : Subgroup Ker := H.comap Ker.subtype
  let HImg : Subgroup Img := H.comap Img.subtype
  have hmap : (HKer.prod HImg).map mulEquiv.toMonoidHom = H := by
    ext h
    simp only [Subgroup.mem_map, Subgroup.mem_prod]
    constructor
    · rintro ⟨⟨⟨k, hk⟩, ⟨y, hy⟩⟩, ⟨hkH, hyH⟩, rfl⟩
      exact H.mul_mem hkH hyH
    · intro hh
      obtain ⟨⟨⟨k, hk⟩, ⟨y, hy⟩⟩, hky⟩ := hmul_surj h
      change k * y = h at hky
      have hφ_inj_Img : ∀ y₁ ∈ Img, ∀ y₂ ∈ Img, φ.toMonoidHom y₁ = φ.toMonoidHom y₂ → y₁ = y₂ := by
        intro y₁ hy₁ y₂ hy₂ heq
        have hd : y₁ * y₂⁻¹ ∈ Ker ⊓ Img := by
          refine ⟨?_, Img.mul_mem hy₁ (Img.inv_mem hy₂)⟩
          show y₁ * y₂⁻¹ ∈ φ.toMonoidHom.ker
          rw [MonoidHom.mem_ker, map_mul, map_inv, heq, mul_inv_cancel]
        rw [hdisj] at hd
        exact eq_of_mul_inv_eq_one hd
      let restrict : {z : Img // (z : G) ∈ H} → {z : Img // (z : G) ∈ H} :=
        fun z => ⟨⟨φ.toMonoidHom z.val.val, ⟨z.val.val, rfl⟩⟩, φ.map_mem z.val.val z.property⟩
      have hres_inj : Function.Injective restrict := by
        intro z₁ z₂ hz
        have hEq : φ.toMonoidHom z₁.val.val = φ.toMonoidHom z₂.val.val :=
          congrArg (fun t => t.val.val) hz
        exact Subtype.ext (Subtype.ext (hφ_inj_Img z₁.val.val z₁.val.property z₂.val.val z₂.val.property hEq))
      have hres_surj := Finite.surjective_of_injective hres_inj
      have hφy_eq : φ.toMonoidHom y = φ.toMonoidHom h := by
        rw [← hky, map_mul, MonoidHom.mem_ker.mp hk, one_mul]
      have hφy_H : φ.toMonoidHom y ∈ H := hφy_eq ▸ φ.map_mem h hh
      obtain ⟨⟨⟨y', hy'Img⟩, hy'H⟩, hy'Eq⟩ := hres_surj ⟨⟨φ.toMonoidHom y, ⟨y, rfl⟩⟩, hφy_H⟩
      have hφy' : φ.toMonoidHom y' = φ.toMonoidHom y := congrArg (fun t => t.val.val) hy'Eq
      have hy_eq : y' = y := hφ_inj_Img y' hy'Img y hy hφy'
      have hyH : y ∈ H := hy_eq ▸ hy'H
      have hkH : k ∈ H := by
        have hk_eq : k = h * y⁻¹ := eq_mul_inv_of_mul_eq hky
        exact hk_eq ▸ H.mul_mem hh (H.inv_mem hyH)
      exact ⟨(⟨k, hk⟩, ⟨y, hy⟩), ⟨hkH, hyH⟩, hky⟩
  have heq : Equiv' H (HKer.prod HImg) := equiv'_symm (equiv'_of_mulEquiv mulEquiv hmap)
  rcases hind Ker Img HKer HImg heq with hKtop | hItop
  · left
    have hKer_le_H : Ker ≤ H := by
      intro k hk
      have hmem : (⟨k, hk⟩ : Ker) ∈ HKer := by rw [hKtop]; trivial
      exact hmem
    have hKer_bot : Ker = ⊥ :=
      le_bot_iff.mp (hcore ▸ Subgroup.normal_le_normalCore.mpr hKer_le_H)
    have hφ_inj : Function.Injective φ.toMonoidHom :=
      (MonoidHom.ker_eq_bot_iff _).mp hKer_bot
    have hf_inj : Function.Injective f.toMonoidHom := by
      intro x y hxy
      apply hφ_inj
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hNge
      rw [NormalPairEnd.iter_apply, NormalPairEnd.iter_apply,
        Function.iterate_succ_apply, Function.iterate_succ_apply, hxy]
    exact ⟨hf_inj, Finite.surjective_of_injective hf_inj⟩
  · right
    have hImg_le_H : Img ≤ H := by
      intro y hy
      have hmem : (⟨y, hy⟩ : Img) ∈ HImg := by rw [hItop]; trivial
      exact hmem
    have hImg_bot : Img = ⊥ :=
      le_bot_iff.mp (hcore ▸ Subgroup.normal_le_normalCore.mpr hImg_le_H)
    refine ⟨N, fun g => ?_⟩
    rw [← NormalPairEnd.iter_apply]
    have hm : φ.toMonoidHom g ∈ Img := ⟨g, rfl⟩
    rw [hImg_bot] at hm
    exact hm

private lemma commute_iter_right {G : Type} (α β : G → G) (hcomm : ∀ g, α (β g) = β (α g)) :
    ∀ b g, β^[b] (α g) = α (β^[b] g) := by
  intro b
  induction b with
  | zero => intro g; rfl
  | succ b ih =>
    intro g
    rw [Function.iterate_succ_apply' β b (α g), ih, ← hcomm, ← Function.iterate_succ_apply' β b g]

private lemma eq_one_of_iter_prod_eq_one {G : Type} [Group G] (α β : G →* G)
    (hmul : ∀ g, α g * β g = g) (hcomm : ∀ g, α (β g) = β (α g)) :
    ∀ r : ℕ, ∀ g : G, (∀ a b : ℕ, a + b = r → α^[a] (β^[b] g) = 1) → g = 1 := by
  intro r
  induction r with
  | zero =>
    intro g h
    simpa using h 0 0 rfl
  | succ r ih =>
    intro g h
    have hα : α g = 1 := by
      apply ih
      intro a b hab
      rw [commute_iter_right α β hcomm b g, ← Function.iterate_succ_apply]
      exact h (a + 1) b (by omega)
    have hβ : β g = 1 := by
      apply ih
      intro a b hab
      rw [← Function.iterate_succ_apply]
      exact h a (b + 1) (by omega)
    rw [← hmul g, hα, hβ, mul_one]

private lemma iter_eq_one_of_le {G : Type} [Group G] (f : G →* G) {N : ℕ}
    (hN : ∀ g : G, f^[N] g = 1) {k : ℕ} (hk : N ≤ k) (g : G) : f^[k] g = 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Function.iterate_add_apply, hN]
  clear g hk hN N
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply', ih, map_one]

private lemma bijective_or_bijective_of_mul_bijective {G : Type} [Group G] [Finite G]
    {H : Subgroup G} (hcore : H.normalCore = ⊥) (hH : H ≠ ⊤) (hind : Indecomposable H)
    (α β : NormalPairEnd H)
    (hcomm : ∀ x y : G, Commute (α.toMonoidHom x) (β.toMonoidHom y))
    (hbij : Function.Bijective (α.mulComm β hcomm).toMonoidHom) :
    Function.Bijective α.toMonoidHom ∨ Function.Bijective β.toMonoidHom := by
  let γ := α.mulComm β hcomm
  obtain ⟨γinv, hleft, hright⟩ := γ.inv_of_bijective hbij
  let α' := α.comp γinv
  let β' := β.comp γinv
  have hmul : ∀ g : G, α'.toMonoidHom g * β'.toMonoidHom g = g := fun g => hright g
  have hαβ : ∀ g : G, α'.toMonoidHom (β'.toMonoidHom g) = β'.toMonoidHom (α'.toMonoidHom g) := by
    intro g
    have hβ_eq : ∀ x : G, β'.toMonoidHom x = (α'.toMonoidHom x)⁻¹ * x := fun x =>
      eq_inv_mul_of_mul_eq (hmul x)
    rw [hβ_eq g, hβ_eq (α'.toMonoidHom g), map_mul, map_inv]
  rcases fitting_lemma hcore hind α' with hα' | ⟨N₁, hN₁⟩
  · left
    have hα_eq : α.toMonoidHom = α'.toMonoidHom.comp γ.toMonoidHom := by
      ext x
      exact congrArg α.toMonoidHom (hleft x).symm
    rw [hα_eq]
    exact hα'.comp hbij
  · rcases fitting_lemma hcore hind β' with hβ' | ⟨N₂, hN₂⟩
    · right
      have hβ_eq : β.toMonoidHom = β'.toMonoidHom.comp γ.toMonoidHom := by
        ext x
        exact congrArg β.toMonoidHom (hleft x).symm
      rw [hβ_eq]
      exact hβ'.comp hbij
    · exfalso
      have hall : ∀ g : G, g = 1 := by
        intro g
        apply eq_one_of_iter_prod_eq_one α'.toMonoidHom β'.toMonoidHom hmul hαβ (N₁ + N₂)
        intro a b hab
        by_cases ha : N₁ ≤ a
        · exact iter_eq_one_of_le α'.toMonoidHom hN₁ ha _
        · have hb : N₂ ≤ b := by omega
          rw [iter_eq_one_of_le β'.toMonoidHom hN₂ hb g]
          clear hab ha hb b g
          induction a with
          | zero => rfl
          | succ a ih => rw [Function.iterate_succ_apply', ih, map_one]
      apply hH
      rw [eq_top_iff]
      intro g _
      rw [hall g]
      exact H.one_mem

private lemma list_prod_comm {G : Type} [Group G] {H : Subgroup G}
    (a y : G) :
    ∀ (fs : List (NormalPairEnd H)),
      (∀ f ∈ fs, Commute a (f.toMonoidHom y)) →
      Commute a (fs.map (fun f => f.toMonoidHom y)).prod
  | [], _ => Commute.one_right a
  | f :: rest, h =>
    (h f List.mem_cons_self).mul_right
      (list_prod_comm a y rest (fun g hg => h g (List.mem_cons_of_mem _ hg)))

private lemma list_prod_mul {G : Type} [Group G] {H : Subgroup G} (x y : G) :
    ∀ (fs : List (NormalPairEnd H)),
      fs.Pairwise (fun f₁ f₂ => ∀ u v : G, Commute (f₁.toMonoidHom u) (f₂.toMonoidHom v)) →
      (fs.map (fun f => f.toMonoidHom (x * y))).prod =
        (fs.map (fun f => f.toMonoidHom x)).prod * (fs.map (fun f => f.toMonoidHom y)).prod
  | [], _ => (mul_one 1).symm
  | f :: rest, hp => by
    have hhead := (List.pairwise_cons.mp hp).left
    have hrest := (List.pairwise_cons.mp hp).right
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      List.map_cons, List.prod_cons, map_mul, list_prod_mul x y rest hrest]
    have hc : Commute (f.toMonoidHom y) (rest.map (fun g => g.toMonoidHom x)).prod :=
      list_prod_comm (f.toMonoidHom y) x rest (fun g hg => hhead g hg y x)
    rw [mul_assoc, ← mul_assoc (f.toMonoidHom y), hc.eq, mul_assoc, ← mul_assoc]

private lemma list_prod_normal {G : Type} [Group G] {H : Subgroup G} (x g : G) :
    ∀ (fs : List (NormalPairEnd H)),
      (fs.map (fun f => f.toMonoidHom (x * g * x⁻¹))).prod =
        x * (fs.map (fun f => f.toMonoidHom g)).prod * x⁻¹
  | [] => by simp
  | f :: rest => by
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      f.normal, list_prod_normal x g rest]
    group

private lemma list_prod_mem {G : Type} [Group G] {H : Subgroup G} (h : G) (hh : h ∈ H) :
    ∀ (fs : List (NormalPairEnd H)), (fs.map (fun f => f.toMonoidHom h)).prod ∈ H
  | [] => H.one_mem
  | f :: rest => by
    rw [List.map_cons, List.prod_cons]
    exact H.mul_mem (f.map_mem h hh) (list_prod_mem h hh rest)

private def prodEndList {G : Type} [Group G] {H : Subgroup G}
    (fs : List (NormalPairEnd H))
    (hp : fs.Pairwise (fun f₁ f₂ => ∀ x y : G, Commute (f₁.toMonoidHom x) (f₂.toMonoidHom y))) :
    NormalPairEnd H where
  toMonoidHom :=
    { toFun := fun g => (fs.map (fun f => f.toMonoidHom g)).prod
      map_one' := by
        clear hp
        induction fs with
        | nil => rfl
        | cons f rest ih =>
          rw [List.map_cons, List.prod_cons, map_one, one_mul, ih]
      map_mul' := fun x y => list_prod_mul x y fs hp }
  normal := fun x g => list_prod_normal x g fs
  map_mem := fun h hh => list_prod_mem h hh fs

private lemma prodEndList_apply {G : Type} [Group G] {H : Subgroup G}
    (fs : List (NormalPairEnd H))
    (hp : fs.Pairwise (fun f₁ f₂ => ∀ x y : G, Commute (f₁.toMonoidHom x) (f₂.toMonoidHom y)))
    (g : G) :
    (prodEndList fs hp).toMonoidHom g = (fs.map (fun f => f.toMonoidHom g)).prod :=
  rfl

private lemma exists_bijective_of_prodEndList_bijective {G : Type} [Group G] [Finite G]
    {H : Subgroup G} (hcore : H.normalCore = ⊥) (hH : H ≠ ⊤) (hind : Indecomposable H) :
    ∀ (fs : List (NormalPairEnd H))
      (hp : fs.Pairwise (fun f₁ f₂ => ∀ x y : G, Commute (f₁.toMonoidHom x) (f₂.toMonoidHom y))),
      Function.Bijective (prodEndList fs hp).toMonoidHom →
      ∃ f ∈ fs, Function.Bijective f.toMonoidHom
  | [], _, hbij => by
    exfalso
    apply hH
    rw [eq_top_iff]
    intro g _
    have hg : g = 1 :=
      hbij.left (rfl : (prodEndList [] List.Pairwise.nil).toMonoidHom g =
        (prodEndList [] List.Pairwise.nil).toMonoidHom 1)
    rw [hg]
    exact H.one_mem
  | f :: rest, hp, hbij => by
    have hhead := (List.pairwise_cons.mp hp).left
    have hrest := (List.pairwise_cons.mp hp).right
    have hcomm : ∀ x y : G, Commute (f.toMonoidHom x) ((prodEndList rest hrest).toMonoidHom y) :=
      fun x y => list_prod_comm (f.toMonoidHom x) y rest (fun g hg => hhead g hg x y)
    have hbij' : Function.Bijective (f.mulComm (prodEndList rest hrest) hcomm).toMonoidHom := by
      have heq : (f.mulComm (prodEndList rest hrest) hcomm).toMonoidHom =
          (prodEndList (f :: rest) hp).toMonoidHom := by
        ext g
        rfl
      rw [heq]
      exact hbij
    rcases bijective_or_bijective_of_mul_bijective hcore hH hind f (prodEndList rest hrest)
        hcomm hbij' with hf | htail
    · exact ⟨f, List.mem_cons_self, hf⟩
    · obtain ⟨f', hf'mem, hf'bij⟩ :=
        exists_bijective_of_prodEndList_bijective hcore hH hind rest hrest htail
      exact ⟨f', List.mem_cons_of_mem _ hf'mem, hf'bij⟩

private def piSingleHom {ι : Type} [DecidableEq ι] (G : ι → Type) [∀ i, Group (G i)] (i : ι) :
    G i →* (∀ j, G j) where
  toFun := Pi.mulSingle i
  map_one' := Pi.mulSingle_one i
  map_mul' := Pi.mulSingle_mul i

private lemma list_prod_piSingle_eval {n : ℕ} {L : Fin n → Type} [∀ j, Group (L j)]
    (u : ∀ j, L j) :
    ∀ (l : List (Fin n)), l.Nodup →
      ∀ k : Fin n, ((l.map (fun j => Pi.mulSingle j (u j))).prod) k =
        if k ∈ l then u k else 1
  | [], _, k => by simp
  | j :: tl, hnd, k => by
    have hjn : j ∉ tl := (List.nodup_cons.mp hnd).left
    have htl : tl.Nodup := (List.nodup_cons.mp hnd).right
    rw [List.map_cons, List.prod_cons, Pi.mul_apply, list_prod_piSingle_eval u tl htl k]
    by_cases hkj : k = j
    · subst hkj
      simp [hjn]
    · simp [hkj]

private lemma finRange_prod_piSingle {n : ℕ} {L : Fin n → Type} [∀ j, Group (L j)]
    (u : ∀ j, L j) :
    ((List.finRange n).map (fun j => Pi.mulSingle j (u j))).prod = u := by
  funext k
  rw [list_prod_piSingle_eval u (List.finRange n) (List.nodup_finRange n) k]
  simp

private def inducedEnd {m n : ℕ}
    {G : Fin m → Type} [∀ i, Group (G i)] {H : ∀ i, Subgroup (G i)}
    {L : Fin n → Type} [∀ j, Group (L j)] {K : ∀ j, Subgroup (L j)}
    (Φ : (∀ i, G i) ≃* (∀ j, L j))
    (hΦ : (Subgroup.pi Set.univ H).map Φ.toMonoidHom = Subgroup.pi Set.univ K)
    (i : Fin m) (j : Fin n) : NormalPairEnd (H i) where
  toMonoidHom :=
    (Pi.evalMonoidHom G i).comp
      (Φ.symm.toMonoidHom.comp
        ((piSingleHom L j).comp
          ((Pi.evalMonoidHom L j).comp
            (Φ.toMonoidHom.comp (piSingleHom G i)))))
  normal := fun x g => by
    change (Φ.symm (Pi.mulSingle j (Φ (Pi.mulSingle i (x * g * x⁻¹)) j))) i =
      x * (Φ.symm (Pi.mulSingle j (Φ (Pi.mulSingle i g) j))) i * x⁻¹
    have hconj : Pi.mulSingle j (Φ (Pi.mulSingle i (x * g * x⁻¹)) j) =
        Φ (Pi.mulSingle i x) * Pi.mulSingle j (Φ (Pi.mulSingle i g) j) *
          (Φ (Pi.mulSingle i x))⁻¹ := by
      have hmul : Φ (Pi.mulSingle i (x * g * x⁻¹)) =
          Φ (Pi.mulSingle i x) * Φ (Pi.mulSingle i g) * (Φ (Pi.mulSingle i x))⁻¹ := by
        show Φ (piSingleHom G i (x * g * x⁻¹)) =
          Φ (piSingleHom G i x) * Φ (piSingleHom G i g) * (Φ (piSingleHom G i x))⁻¹
        simp only [map_mul, map_inv]
      rw [hmul]
      funext k
      by_cases hkj : k = j
      · rcases hkj with rfl
        simp
      · simp [hkj]
    rw [hconj, map_mul, map_mul, map_inv, Φ.symm_apply_apply]
    simp
  map_mem := fun h hh => by
    have h1 : Pi.mulSingle i h ∈ Subgroup.pi Set.univ H := by
      intro k _
      by_cases hki : k = i
      · rcases hki with rfl; simpa using hh
      · simp [hki]
    have h2 : Φ (Pi.mulSingle i h) ∈ Subgroup.pi Set.univ K := by
      rw [← hΦ]
      exact Subgroup.mem_map.mpr ⟨_, h1, rfl⟩
    have h3 : Pi.mulSingle j (Φ (Pi.mulSingle i h) j) ∈ Subgroup.pi Set.univ K := by
      intro k _
      by_cases hkj : k = j
      · rcases hkj with rfl; simpa using h2 _ trivial
      · simp [hkj]
    have h4 : Φ.symm (Pi.mulSingle j (Φ (Pi.mulSingle i h) j)) ∈ Subgroup.pi Set.univ H := by
      rw [← hΦ, Subgroup.mem_map] at h3
      rcases h3 with ⟨u, hu, huEq⟩
      have hsymm : Φ.symm (Pi.mulSingle j (Φ (Pi.mulSingle i h) j)) = u := by
        apply Φ.injective
        rw [Φ.apply_symm_apply]
        exact huEq.symm
      exact hsymm ▸ hu
    exact h4 i trivial

private lemma krs_coreFree :
    ∀ (m n : ℕ)
      (G : Fin m → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)] (H : ∀ i, Subgroup (G i))
      (L : Fin n → Type) [∀ j, Group (L j)] [∀ j, Finite (L j)] (K : ∀ j, Subgroup (L j)),
      (∀ i, H i ≠ ⊤ ∧ Indecomposable (H i) ∧ (H i).normalCore = ⊥) →
      (∀ j, K j ≠ ⊤ ∧ Indecomposable (K j) ∧ (K j).normalCore = ⊥) →
      ∀ (Φ : (∀ i, G i) ≃* (∀ j, L j)),
        (Subgroup.pi Set.univ H).map Φ.toMonoidHom = Subgroup.pi Set.univ K →
        ∃ σ : Fin m ≃ Fin n, ∀ i : Fin m, Equiv' (H i) (K (σ i)) := by
  intro m
  induction m with
  | zero =>
    intro n G _ _ H L _ _ K _ hK Φ _
    cases n with
    | zero => exact ⟨Equiv.refl (Fin 0), fun i => Fin.elim0 i⟩
    | succ n' =>
      exfalso
      have hK0 : K 0 ≠ ⊤ := (hK 0).left
      have ⟨y, hy⟩ : ∃ y : L 0, y ∉ K 0 := by
        by_contra hall
        push Not at hall
        exact hK0 (eq_top_iff.mpr fun z _ => hall z)
      have hyne : y ≠ 1 := fun h => hy (h ▸ (K 0).one_mem)
      have hsub : Subsingleton (∀ i : Fin 0, G i) :=
        ⟨fun _ _ => funext (fun i => Fin.elim0 i)⟩
      have h1 : Φ.symm (Pi.mulSingle (0 : Fin (n' + 1)) y) = Φ.symm 1 :=
        Subsingleton.elim _ _
      have h2 := Φ.symm.injective h1
      have h3 := congrFun h2 (0 : Fin (n' + 1))
      simp at h3
      exact hyne h3
  | succ m ih =>
    intro n G _ _ H L _ _ K hH hK Φ hΦ
    let φs : Fin n → NormalPairEnd (H 0) := fun j => inducedEnd Φ hΦ 0 j
    let fs : List (NormalPairEnd (H 0)) := (List.finRange n).map φs
    have hpair : fs.Pairwise
        (fun f₁ f₂ => ∀ x y : G 0, Commute (f₁.toMonoidHom x) (f₂.toMonoidHom y)) := by
      rw [List.pairwise_map]
      refine (List.nodup_finRange n).imp ?_
      intro j₁ j₂ hne x y
      have hcommL : Commute (Pi.mulSingle j₁ (Φ (Pi.mulSingle 0 x) j₁))
          (Pi.mulSingle j₂ (Φ (Pi.mulSingle 0 y) j₂)) := by
        change Pi.mulSingle j₁ _ * Pi.mulSingle j₂ _ = Pi.mulSingle j₂ _ * Pi.mulSingle j₁ _
        funext k
        by_cases hk1 : k = j₁
        · rcases hk1 with rfl
          simp [hne]
        · by_cases hk2 : k = j₂
          · rcases hk2 with rfl
            simp [hk1]
          · simp [hk1, hk2]
      exact hcommL.map ((Pi.evalMonoidHom G 0).comp Φ.symm.toMonoidHom)
    have hprod_id : ∀ g : G 0, (prodEndList fs hpair).toMonoidHom g = g := by
      intro g
      rw [prodEndList_apply]
      have hmap_eq : fs.map (fun f => f.toMonoidHom g) =
          ((List.finRange n).map (fun j => Pi.mulSingle j (Φ (Pi.mulSingle 0 g) j))).map
            ((Pi.evalMonoidHom G 0).comp Φ.symm.toMonoidHom) := by
        simp [fs, φs, inducedEnd, piSingleHom]
      rw [hmap_eq, ← map_list_prod, finRange_prod_piSingle]
      simp
    have hprod_bij : Function.Bijective (prodEndList fs hpair).toMonoidHom := by
      refine ⟨fun x y hxy => by simpa [hprod_id] using hxy, fun y => ⟨y, hprod_id y⟩⟩
    obtain ⟨f0, hf0_mem, hf0_bij⟩ :=
      exists_bijective_of_prodEndList_bijective (hH 0).right.right (hH 0).left (hH 0).right.left
        fs hpair hprod_bij
    rw [List.mem_map] at hf0_mem
    rcases hf0_mem with ⟨j₀, _, rfl⟩
    cases n with
    | zero => exact Fin.elim0 j₀
    | succ n' =>
      let α : G 0 →* L j₀ :=
        (Pi.evalMonoidHom L j₀).comp (Φ.toMonoidHom.comp (piSingleHom G 0))
      let β : L j₀ →* G 0 :=
        (Pi.evalMonoidHom G 0).comp (Φ.symm.toMonoidHom.comp (piSingleHom L j₀))
      have hΦsymm : (Subgroup.pi Set.univ K).map Φ.symm.toMonoidHom = Subgroup.pi Set.univ H := by
        rw [← hΦ, Subgroup.map_map]
        have hcomp : Φ.symm.toMonoidHom.comp Φ.toMonoidHom = MonoidHom.id _ := by
          ext x
          simp
        rw [hcomp, Subgroup.map_id]
      let ψ : NormalPairEnd (K j₀) := inducedEnd Φ.symm hΦsymm j₀ 0
      have hα_mem : ∀ h ∈ H 0, α h ∈ K j₀ := by
        intro h hh
        have h1 : Pi.mulSingle (0 : Fin (m + 1)) h ∈ Subgroup.pi Set.univ H := by
          intro k _
          by_cases hk : k = 0
          · rcases hk with rfl; simpa using hh
          · simp [hk]
        have h2 : Φ (Pi.mulSingle 0 h) ∈ Subgroup.pi Set.univ K := by
          rw [← hΦ]
          exact Subgroup.mem_map.mpr ⟨_, h1, rfl⟩
        exact h2 j₀ trivial
      have hβ_mem : ∀ k ∈ K j₀, β k ∈ H 0 := by
        intro k hk
        have h1 : Pi.mulSingle j₀ k ∈ Subgroup.pi Set.univ K := by
          intro j _
          by_cases hj : j = j₀
          · rcases hj with rfl; simpa using hk
          · simp [hj]
        have h2 : Φ.symm (Pi.mulSingle j₀ k) ∈ Subgroup.pi Set.univ H := by
          rw [← hΦsymm]
          exact Subgroup.mem_map.mpr ⟨_, h1, rfl⟩
        exact h2 0 trivial
      have hψ_bij : Function.Bijective ψ.toMonoidHom := by
        rcases fitting_lemma (hK j₀).right.right (hK j₀).right.left ψ with hbij | ⟨N, hN⟩
        · exact hbij
        · exfalso
          have hiter : ∀ r : ℕ, ∀ g : G 0,
              ψ.toMonoidHom^[r] (α g) = α ((φs j₀).toMonoidHom^[r] g) := by
            intro r
            induction r with
            | zero => intro g; rfl
            | succ r ihr =>
              intro g
              rw [Function.iterate_succ_apply', ihr, Function.iterate_succ_apply']
              rfl
          have hα_inj : Function.Injective α := by
            intro x y hxy
            apply hf0_bij.left
            change β (α x) = β (α y)
            rw [hxy]
          have hφN_inj : Function.Injective ((φs j₀).toMonoidHom^[N]) :=
            hf0_bij.left.iterate N
          apply (hH 0).left
          rw [eq_top_iff]
          intro g _
          have h1 : α ((φs j₀).toMonoidHom^[N] g) = α ((φs j₀).toMonoidHom^[N] 1) := by
            rw [← hiter N g, ← hiter N 1, hN (α g), hN (α 1)]
          have hg1 : g = 1 := hφN_inj (hα_inj h1)
          rw [hg1]
          exact (H 0).one_mem
      have hα_bij : Function.Bijective α :=
        ⟨fun x y hxy => hf0_bij.left (congrArg β hxy),
         fun y => by
           obtain ⟨z, hz⟩ := hψ_bij.right y
           exact ⟨β z, hz⟩⟩
      have hβ_bij : Function.Bijective β :=
        ⟨fun x y hxy => hψ_bij.left (congrArg α hxy),
         fun x => by
           obtain ⟨z, hz⟩ := hf0_bij.right x
           exact ⟨α z, hz⟩⟩
      have hα_map : (H 0).map α = K j₀ := by
        ext y
        simp only [Subgroup.mem_map]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact hα_mem x hx
        · intro hy
          let restrict : K j₀ → K j₀ := fun z => ⟨ψ.toMonoidHom z.val, ψ.map_mem z.val z.property⟩
          have hinj : Function.Injective restrict := fun z₁ z₂ hz =>
            Subtype.ext (hψ_bij.left (congrArg Subtype.val hz))
          obtain ⟨⟨z, hz⟩, hzEq⟩ := (Finite.surjective_of_injective hinj) ⟨y, hy⟩
          exact ⟨β z, hβ_mem z hz, congrArg Subtype.val hzEq⟩
      have hβ_surj_H : ∀ h ∈ H 0, ∃ k ∈ K j₀, β k = h := by
        intro h hh
        let restrict : H 0 → H 0 :=
          fun z => ⟨(φs j₀).toMonoidHom z.val, (φs j₀).map_mem z.val z.property⟩
        have hinj : Function.Injective restrict := fun z₁ z₂ hz =>
          Subtype.ext (hf0_bij.left (congrArg Subtype.val hz))
        obtain ⟨⟨z, hz⟩, hzEq⟩ := (Finite.surjective_of_injective hinj) ⟨h, hh⟩
        exact ⟨α z, hα_mem z hz, congrArg Subtype.val hzEq⟩
      have heq0 : Equiv' (H 0) (K j₀) :=
        equiv'_of_mulEquiv (MulEquiv.ofBijective α hα_bij) hα_map
      let consOne : (∀ i : Fin m, G i.succ) →* (∀ i : Fin (m + 1), G i) :=
        { toFun := fun x => Fin.cons (1 : G 0) x
          map_one' := by
            funext i
            refine Fin.cases ?_ ?_ i <;> simp
          map_mul' := fun x y => by
            funext i
            refine Fin.cases ?_ ?_ i <;> simp }
      let Ψ : (∀ i : Fin m, G i.succ) →* (∀ k : Fin n', L (j₀.succAbove k)) :=
        { toFun := fun x k => Φ (consOne x) (j₀.succAbove k)
          map_one' := by
            funext k
            simp
          map_mul' := fun x y => by
            funext k
            simp }
      have hΨ_inj : Function.Injective Ψ := by
        rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
        intro x hx
        have hxk : ∀ k : Fin n', Φ (consOne x) (j₀.succAbove k) = 1 := fun k => congrFun hx k
        let y : L j₀ := Φ (consOne x) j₀
        have hΦeq : Φ (consOne x) = Pi.mulSingle j₀ y := by
          funext j
          by_cases hjj : j = j₀
          · rcases hjj with rfl
            simp [y]
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hjj
            simp [Fin.succAbove_ne, hxk k]
        have hβy : β y = 1 := by
          change (Φ.symm (Pi.mulSingle j₀ y)) 0 = 1
          rw [← hΦeq, Φ.symm_apply_apply]
          simp [consOne]
        have hy1 : y = 1 := hβ_bij.left (by simpa using hβy)
        have hcx1 : consOne x = 1 := by
          apply Φ.injective
          rw [hΦeq, hy1, Pi.mulSingle_one, map_one]
        funext i
        have hi := congrFun hcx1 i.succ
        simpa [consOne] using hi
      have hΨ_surj : Function.Surjective Ψ := by
        intro z
        let z' : ∀ j : Fin (n' + 1), L j := j₀.succAboveCases (1 : L j₀) z
        let u : ∀ i : Fin (m + 1), G i := Φ.symm z'
        obtain ⟨y₀, hy₀⟩ := hβ_bij.right (u 0)
        let u' : ∀ i : Fin (m + 1), G i := u * (Φ.symm (Pi.mulSingle j₀ y₀))⁻¹
        have hu'0 : u' 0 = 1 := by
          change u 0 * (β y₀)⁻¹ = 1
          rw [hy₀, mul_inv_cancel]
        let x : ∀ i : Fin m, G i.succ := fun i => u' i.succ
        have hcons : consOne x = u' := by
          funext i
          refine Fin.cases ?_ ?_ i
          · simpa [consOne] using hu'0.symm
          · intro i'
            simp [consOne, x]
        refine ⟨x, ?_⟩
        funext k
        change Φ (consOne x) (j₀.succAbove k) = z k
        rw [hcons]
        have hΦu' : Φ u' = z' * (Pi.mulSingle j₀ y₀)⁻¹ := by
          simp [u', u, map_mul, map_inv]
        rw [hΦu']
        change z' (j₀.succAbove k) * (Pi.mulSingle j₀ y₀ (j₀.succAbove k))⁻¹ = z k
        simp [z', Fin.succAbove_ne]
      let ΨEquiv := MulEquiv.ofBijective Ψ ⟨hΨ_inj, hΨ_surj⟩
      have hΨ_map : (Subgroup.pi Set.univ (fun i : Fin m => H i.succ)).map ΨEquiv.toMonoidHom =
          Subgroup.pi Set.univ (fun k : Fin n' => K (j₀.succAbove k)) := by
        ext z
        simp only [Subgroup.mem_map, Subgroup.mem_pi, Set.mem_univ, forall_true_left]
        constructor
        · rintro ⟨x, hx, rfl⟩ k
          have hcx : consOne x ∈ Subgroup.pi Set.univ H := by
            intro i _
            refine Fin.cases ?_ ?_ i
            · simp [consOne]
            · intro i'
              simpa [consOne] using hx i'
          have hΦcx : Φ (consOne x) ∈ Subgroup.pi Set.univ K := by
            rw [← hΦ]
            exact Subgroup.mem_map.mpr ⟨_, hcx, rfl⟩
          exact hΦcx (j₀.succAbove k) trivial
        · intro hz
          let z' : ∀ j : Fin (n' + 1), L j := j₀.succAboveCases (1 : L j₀) z
          have hz' : z' ∈ Subgroup.pi Set.univ K := by
            intro j _
            refine j₀.succAboveCases ?_ ?_ j
            · simp [z']
            · intro k
              simpa [z'] using hz k
          let u : ∀ i : Fin (m + 1), G i := Φ.symm z'
          have hu : u ∈ Subgroup.pi Set.univ H := by
            rw [← hΦsymm]
            exact Subgroup.mem_map.mpr ⟨z', hz', rfl⟩
          obtain ⟨y₀, hy₀K, hy₀Eq⟩ := hβ_surj_H (u 0) (hu 0 trivial)
          have hpy : Pi.mulSingle j₀ y₀ ∈ Subgroup.pi Set.univ K := by
            intro j _
            by_cases hjj : j = j₀
            · rcases hjj with rfl; simpa using hy₀K
            · simp [hjj]
          have hΦpy : Φ.symm (Pi.mulSingle j₀ y₀) ∈ Subgroup.pi Set.univ H := by
            rw [← hΦsymm]
            exact Subgroup.mem_map.mpr ⟨_, hpy, rfl⟩
          let u' : ∀ i : Fin (m + 1), G i := u * (Φ.symm (Pi.mulSingle j₀ y₀))⁻¹
          have hu' : u' ∈ Subgroup.pi Set.univ H :=
            (Subgroup.pi Set.univ H).mul_mem hu ((Subgroup.pi Set.univ H).inv_mem hΦpy)
          have hu'0 : u' 0 = 1 := by
            change u 0 * (β y₀)⁻¹ = 1
            rw [hy₀Eq, mul_inv_cancel]
          let x : ∀ i : Fin m, G i.succ := fun i => u' i.succ
          have hcons : consOne x = u' := by
            funext i
            refine Fin.cases ?_ ?_ i
            · simpa [consOne] using hu'0.symm
            · intro i'
              simp [consOne, x]
          refine ⟨x, fun i => hu' i.succ trivial, ?_⟩
          funext k
          change Φ (consOne x) (j₀.succAbove k) = z k
          rw [hcons]
          have hΦu' : Φ u' = z' * (Pi.mulSingle j₀ y₀)⁻¹ := by
            simp [u', u, map_mul, map_inv]
          rw [hΦu']
          change z' (j₀.succAbove k) * (Pi.mulSingle j₀ y₀ (j₀.succAbove k))⁻¹ = z k
          simp [z', Fin.succAbove_ne]
      obtain ⟨σ', hσ'⟩ := ih n'
        (fun i => G i.succ) (fun i => H i.succ)
        (fun k => L (j₀.succAbove k)) (fun k => K (j₀.succAbove k))
        (fun i => hH i.succ) (fun k => hK (j₀.succAbove k))
        ΨEquiv hΨ_map
      let toF : Fin (m + 1) → Fin (n' + 1) := Fin.cases j₀ (fun i => j₀.succAbove (σ' i))
      have htoF_inj : Function.Injective toF := by
        intro a b hab
        cases a using Fin.cases with
        | zero =>
          cases b using Fin.cases with
          | zero => rfl
          | succ b' =>
            exfalso
            exact (Fin.succAbove_ne j₀ (σ' b')).symm hab
        | succ a' =>
          cases b using Fin.cases with
          | zero =>
            exfalso
            exact Fin.succAbove_ne j₀ (σ' a') hab
          | succ b' =>
            have h1 : σ' a' = σ' b' := Fin.succAbove_right_injective hab
            exact congrArg Fin.succ (σ'.injective h1)
      have htoF_surj : Function.Surjective toF := by
        intro j
        by_cases hjj : j = j₀
        · exact ⟨0, hjj.symm⟩
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hjj
          refine ⟨(σ'.symm k).succ, ?_⟩
          simp [toF]
      refine ⟨Equiv.ofBijective toF ⟨htoF_inj, htoF_surj⟩, ?_⟩
      intro i
      refine Fin.cases ?_ ?_ i
      · exact heq0
      · intro i'
        exact hσ' i'

private theorem clause4 (m n : ℕ)
    (G : Fin m → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)] (H : ∀ i, Subgroup (G i))
    (L : Fin n → Type) [∀ j, Group (L j)] [∀ j, Finite (L j)] (K : ∀ j, Subgroup (L j))
    (hH : ∀ i, H i ≠ ⊤ ∧ Indecomposable (H i))
    (hK : ∀ j, K j ≠ ⊤ ∧ Indecomposable (K j))
    (heq : Equiv' (Subgroup.pi Set.univ H) (Subgroup.pi Set.univ K)) :
    ∃ σ : Fin m ≃ Fin n, ∀ i : Fin m, Equiv' (H i) (K (σ i)) := by
  let G' : Fin m → Type := fun i => G i ⧸ (H i).normalCore
  let H' : ∀ i, Subgroup (G' i) := fun i => coreQuot (H i)
  let L' : Fin n → Type := fun j => L j ⧸ (K j).normalCore
  let K' : ∀ j, Subgroup (L' j) := fun j => coreQuot (K j)
  have heq' : Equiv' (Subgroup.pi Set.univ H') (Subgroup.pi Set.univ K') :=
    equiv'_trans (equiv'_symm (equiv'_pi_coreQuot H))
      (equiv'_trans heq (equiv'_pi_coreQuot K))
  have hcoreH' : (Subgroup.pi Set.univ H').normalCore = ⊥ := by
    rw [normalCore_pi, eq_bot_iff]
    intro x hx
    ext i
    have hi : x i ∈ (H' i).normalCore := hx i trivial
    rw [coreQuot_normalCore] at hi
    exact hi
  have hcoreK' : (Subgroup.pi Set.univ K').normalCore = ⊥ := by
    rw [normalCore_pi, eq_bot_iff]
    intro x hx
    ext j
    have hj : x j ∈ (K' j).normalCore := hx j trivial
    rw [coreQuot_normalCore] at hj
    exact hj
  obtain ⟨Φ, hΦ⟩ := mulEquiv_of_equiv'_of_coreFree hcoreH' hcoreK' heq'
  obtain ⟨σ, hσ⟩ := krs_coreFree m n G' H' L' K'
    (fun i => ⟨mt (coreQuot_eq_top_iff (H i)).mp (hH i).left,
      indecomposable_of_equiv' (equiv'_coreQuot (H i)) (hH i).right,
      coreQuot_normalCore (H i)⟩)
    (fun j => ⟨mt (coreQuot_eq_top_iff (K j)).mp (hK j).left,
      indecomposable_of_equiv' (equiv'_coreQuot (K j)) (hK j).right,
      coreQuot_normalCore (K j)⟩)
    Φ hΦ
  refine ⟨σ, fun i => ?_⟩
  exact equiv'_trans (equiv'_coreQuot (H i))
    (equiv'_trans (hσ i) (equiv'_symm (equiv'_coreQuot (K (σ i)))))

end Clause4

section Clause5

private lemma card_le_index_factorial {Q : Type} [Group Q] [Finite Q]
    (K : Subgroup Q) (hcore : K.normalCore = ⊥) :
    Nat.card Q ≤ K.index.factorial := by
  let f : Q →* Equiv.Perm (Q ⧸ K) := MulAction.toPermHom Q (Q ⧸ K)
  have hf_inj : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff, ← Subgroup.normalCore_eq_ker, hcore]
  have hle := Nat.card_le_card_of_injective f hf_inj
  rwa [Nat.card_perm] at hle

private lemma diagS3_ne_top : diagS3 ≠ ⊤ := by
  intro htop
  have hmem : ((1 : Equiv.Perm (Fin 3)), Equiv.swap (0 : Fin 3) 1) ∈ diagS3 := by
    rw [htop]
    trivial
  have h1 : (1 : Equiv.Perm (Fin 3)) = Equiv.swap 0 1 := hmem
  have h0 : ((1 : Equiv.Perm (Fin 3)) 0) = (Equiv.swap (0 : Fin 3) 1) 0 :=
    congrArg (fun e => e 0) h1
  revert h0
  decide

private lemma perm_fin3_center_trivial :
    ∀ g : Equiv.Perm (Fin 3), (∀ x : Equiv.Perm (Fin 3), x * g * x⁻¹ = g) → g = 1 := by
  decide

private lemma diagS3_normalCore : diagS3.normalCore = ⊥ := by
  rw [eq_bot_iff]
  rintro ⟨g₁, g₂⟩ hp
  have hdiag : g₁ = g₂ := Subgroup.normalCore_le diagS3 hp
  have hcent : ∀ x : Equiv.Perm (Fin 3), x * g₁ * x⁻¹ = g₁ := by
    intro x
    have hx : (x, (1 : Equiv.Perm (Fin 3))) * (g₁, g₂) * (x, 1)⁻¹ ∈ diagS3 :=
      mem_normalCore_iff.mp hp (x, 1)
    have hx' : x * g₁ * x⁻¹ = 1 * g₂ * 1⁻¹ := hx
    simpa [hdiag] using hx'
  have hg1 : g₁ = 1 := perm_fin3_center_trivial g₁ hcent
  have hg2 : g₂ = 1 := hdiag.symm.trans hg1
  exact Prod.ext hg1 hg2

private lemma diagS3_indecomposable : Indecomposable diagS3 := by
  intro G₁ G₂ _ _ _ _ H₁ H₂ heq
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h1, h2⟩
  let Q₁ := G₁ ⧸ H₁.normalCore
  let Q₂ := G₂ ⧸ H₂.normalCore
  let H₁' := coreQuot H₁
  let H₂' := coreQuot H₂
  have h1' : H₁' ≠ ⊤ := mt (coreQuot_eq_top_iff H₁).mp h1
  have h2' : H₂' ≠ ⊤ := mt (coreQuot_eq_top_iff H₂).mp h2
  have hcore1 : H₁'.normalCore = ⊥ := coreQuot_normalCore H₁
  have hcore2 : H₂'.normalCore = ⊥ := coreQuot_normalCore H₂
  have hcoreP : (H₁'.prod H₂').normalCore = ⊥ := by
    rw [normalCore_prod, hcore1, hcore2]
    ext ⟨a, b⟩
    simp
  have heq' : Equiv' diagS3 (H₁'.prod H₂') :=
    equiv'_trans heq (equiv'_prod_congr (equiv'_coreQuot H₁) (equiv'_coreQuot H₂))
  obtain ⟨φ, hφ⟩ := mulEquiv_of_equiv'_of_coreFree diagS3_normalCore hcoreP heq'
  have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have hcardQ : Nat.card Q₁ * Nat.card Q₂ = 36 := by
    have h1 := Nat.card_congr φ.toEquiv
    rw [Nat.card_prod, Nat.card_prod, hcardS3] at h1
    change 6 * 6 = Nat.card Q₁ * Nat.card Q₂ at h1
    omega
  have hcardDiag : Nat.card diagS3 = 6 := by
    let e : Equiv.Perm (Fin 3) ≃ diagS3 :=
      { toFun := fun g => ⟨(g, g), rfl⟩
        invFun := fun p => p.val.fst
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨a, b⟩, hab⟩ => Subtype.ext (Prod.ext rfl hab) }
    rw [← Nat.card_congr e, hcardS3]
  have hcardH : Nat.card H₁' * Nat.card H₂' = 6 := by
    let e1 : diagS3 ≃ (H₁'.prod H₂') :=
      { toFun := fun p => ⟨φ p.val, by rw [← hφ]; exact Subgroup.mem_map.mpr ⟨p.val, p.property, rfl⟩⟩
        invFun := fun q => ⟨φ.symm q.val, by
          have hq : q.val ∈ diagS3.map φ.toMonoidHom := hφ.symm ▸ q.property
          rcases Subgroup.mem_map.mp hq with ⟨p, hp, hpq⟩
          have hsymm : φ.symm q.val = p := by
            apply φ.injective
            rw [φ.apply_symm_apply]
            exact hpq.symm
          exact hsymm ▸ hp⟩
        left_inv := fun p => Subtype.ext (φ.symm_apply_apply p.val)
        right_inv := fun q => Subtype.ext (φ.apply_symm_apply q.val) }
    let e2 : (H₁'.prod H₂') ≃ (H₁' × H₂') :=
      { toFun := fun p => (⟨p.val.fst, p.property.left⟩, ⟨p.val.snd, p.property.right⟩)
        invFun := fun p => ⟨(p.fst.val, p.snd.val), ⟨p.fst.property, p.snd.property⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    have h1 := Nat.card_congr (e1.trans e2)
    rw [hcardDiag, Nat.card_prod] at h1
    exact h1.symm
  have hlag1 := Subgroup.index_mul_card H₁'
  have hlag2 := Subgroup.index_mul_card H₂'
  have hidx_mul : H₁'.index * H₂'.index = 6 := by
    have hmul : (H₁'.index * H₂'.index) * (Nat.card H₁' * Nat.card H₂') =
        Nat.card Q₁ * Nat.card Q₂ := by
      calc (H₁'.index * H₂'.index) * (Nat.card H₁' * Nat.card H₂')
          = (H₁'.index * Nat.card H₁') * (H₂'.index * Nat.card H₂') := by ring
        _ = Nat.card Q₁ * Nat.card Q₂ := by rw [hlag1, hlag2]
    rw [hcardH, hcardQ] at hmul
    omega
  have hi1_ne1 : H₁'.index ≠ 1 := mt Subgroup.index_eq_one.mp h1'
  have hi2_ne1 : H₂'.index ≠ 1 := mt Subgroup.index_eq_one.mp h2'
  have hi1_pos : 0 < H₁'.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hi2_pos : 0 < H₂'.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hbound1 := card_le_index_factorial H₁' hcore1
  have hbound2 := card_le_index_factorial H₂' hcore2
  have hbound_prod : 36 ≤ H₁'.index.factorial * H₂'.index.factorial := by
    rw [← hcardQ]
    exact Nat.mul_le_mul hbound1 hbound2
  have hcases : (H₁'.index = 2 ∧ H₂'.index = 3) ∨ (H₁'.index = 3 ∧ H₂'.index = 2) := by
    have hge1 : 2 ≤ H₁'.index := by omega
    have hge2 : 2 ≤ H₂'.index := by omega
    have hle1 : H₁'.index ≤ 3 := by nlinarith
    interval_cases H₁'.index
    · left; refine ⟨rfl, by omega⟩
    · right; refine ⟨rfl, by omega⟩
  rcases hcases with ⟨h1v, h2v⟩ | ⟨h1v, h2v⟩
  · rw [h1v, h2v] at hbound_prod
    norm_num [Nat.factorial] at hbound_prod
  · rw [h1v, h2v] at hbound_prod
    norm_num [Nat.factorial] at hbound_prod

private lemma diagS3_not_isCoatom : ¬ IsCoatom diagS3 := by
  intro hco
  let M : Subgroup (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) :=
    { carrier := {p | Equiv.Perm.sign p.fst = Equiv.Perm.sign p.snd}
      mul_mem' := fun {a b} ha hb => by
        show Equiv.Perm.sign (a.fst * b.fst) = Equiv.Perm.sign (a.snd * b.snd)
        rw [map_mul, map_mul, ha, hb]
      one_mem' := rfl
      inv_mem' := fun {a} ha => by
        show Equiv.Perm.sign a.fst⁻¹ = Equiv.Perm.sign a.snd⁻¹
        rw [map_inv, map_inv, ha] }
  have hle : diagS3 ≤ M := fun p hp => congrArg Equiv.Perm.sign hp
  have hlt : diagS3 < M := by
    refine lt_of_le_of_ne hle ?_
    intro heq
    let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    have hcM : (c, (1 : Equiv.Perm (Fin 3))) ∈ M := by
      show Equiv.Perm.sign c = Equiv.Perm.sign 1
      decide
    have hcD : (c, (1 : Equiv.Perm (Fin 3))) ∈ diagS3 := heq ▸ hcM
    have hc1 : c = 1 := hcD
    revert hc1
    decide
  have hMtop : M = ⊤ := hco.right M hlt
  have hsM : (Equiv.swap (0 : Fin 3) 1, (1 : Equiv.Perm (Fin 3))) ∈ M := by
    rw [hMtop]
    trivial
  have hsign : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) :=
    hsM
  revert hsign
  decide

private theorem clause5 :
    diagS3 ≠ ⊤ ∧ diagS3.normalCore = ⊥ ∧ Indecomposable diagS3 ∧ ¬ IsCoatom diagS3 :=
  ⟨diagS3_ne_top, diagS3_normalCore, diagS3_indecomposable, diagS3_not_isCoatom⟩

end Clause5

end OMA.P_mo_180418_c2

theorem OMA.solution : type_of% @OMA.S_mo_180418_c2.main :=
  ⟨OMA.P_mo_180418_c2.clause1,
   fun _ _ _ _ H₁ H₂ => OMA.P_mo_180418_c2.normalCore_prod H₁ H₂,
   OMA.P_mo_180418_c2.clause3,
   OMA.P_mo_180418_c2.clause4,
   OMA.P_mo_180418_c2.clause5⟩
