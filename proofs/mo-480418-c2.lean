import OMAStatements.S_mo_480418_c2

namespace OMA.P_mo_480418_c2

open OMA.S_mo_480418_c2

/-! ## Section 1: Funayama-Nakayama Distributivity of `LatCon L` -/

section LatConDistributive

variable {L : Type} [Lattice L]

private lemma latCon_inf_sup_iff (θ : LatCon L) {a b : L} :
    θ.1 a b ↔ θ.1 (a ⊓ b) (a ⊔ b) := by
  constructor
  · intro h
    have h1 : θ.1 (a ⊓ b) b := by
      simpa [inf_idem] using θ.2.2.1 a b b b h (θ.2.1.1 b)
    have h2 : θ.1 (a ⊔ b) b := by
      simpa [sup_idem] using θ.2.2.2 a b b b h (θ.2.1.1 b)
    exact θ.2.1.3 h1 (θ.2.1.2 h2)
  · intro h
    have ha : θ.1 a (a ⊔ b) := by
      have h1 := θ.2.2.2 a a (a ⊓ b) (a ⊔ b) (θ.2.1.1 a) h
      simpa [sup_inf_self, ← sup_assoc, sup_idem] using h1
    have hb : θ.1 b (a ⊔ b) := by
      have h1 := θ.2.2.2 b b (a ⊓ b) (a ⊔ b) (θ.2.1.1 b) h
      have hba : b ⊔ (a ⊓ b) = b := by rw [inf_comm]; exact sup_inf_self
      have hbb : b ⊔ (a ⊔ b) = a ⊔ b := by rw [sup_comm a b, ← sup_assoc, sup_idem, sup_comm]
      rwa [hba, hbb] at h1
    exact θ.2.1.3 ha (θ.2.1.2 hb)

private lemma latCon_convex (θ : LatCon L) {x y z : L} (hxy : x ≤ y) (hyz : y ≤ z)
    (hxz : θ.1 x z) : θ.1 x y ∧ θ.1 y z := by
  have h1 : θ.1 x y := by
    have h := θ.2.2.1 x z y y hxz (θ.2.1.1 y)
    rwa [inf_eq_left.mpr hxy, inf_eq_right.mpr hyz] at h
  exact ⟨h1, θ.2.1.3 (θ.2.1.2 h1) hxz⟩

private def latConInf (θ₁ θ₂ : LatCon L) : LatCon L :=
  ⟨fun a b => θ₁.1 a b ∧ θ₂.1 a b,
    ⟨fun a => ⟨θ₁.2.1.1 a, θ₂.2.1.1 a⟩,
     fun h => ⟨θ₁.2.1.2 h.1, θ₂.2.1.2 h.2⟩,
     fun h1 h2 => ⟨θ₁.2.1.3 h1.1 h2.1, θ₂.2.1.3 h1.2 h2.2⟩⟩,
    fun _ _ _ _ h1 h2 => ⟨θ₁.2.2.1 _ _ _ _ h1.1 h2.1, θ₂.2.2.1 _ _ _ _ h1.2 h2.2⟩,
    fun _ _ _ _ h1 h2 => ⟨θ₁.2.2.2 _ _ _ _ h1.1 h2.1, θ₂.2.2.2 _ _ _ _ h1.2 h2.2⟩⟩

private def latConSupRel (θ₁ θ₂ : LatCon L) : L → L → Prop :=
  Relation.TransGen (fun a b => θ₁.1 a b ∨ θ₂.1 a b)

private lemma latConSupRel_refl (θ₁ θ₂ : LatCon L) (a : L) : latConSupRel θ₁ θ₂ a a :=
  Relation.TransGen.single (Or.inl (θ₁.2.1.1 a))

private lemma latConSupRel_symm (θ₁ θ₂ : LatCon L) {a b : L} (h : latConSupRel θ₁ θ₂ a b) :
    latConSupRel θ₁ θ₂ b a := by
  induction h with
  | single hab =>
    exact hab.elim (fun h1 => Relation.TransGen.single (Or.inl (θ₁.2.1.2 h1)))
      (fun h2 => Relation.TransGen.single (Or.inr (θ₂.2.1.2 h2)))
  | tail _ hbc ih =>
    have hcb : latConSupRel θ₁ θ₂ _ _ :=
      hbc.elim (fun h1 => Relation.TransGen.single (Or.inl (θ₁.2.1.2 h1)))
        (fun h2 => Relation.TransGen.single (Or.inr (θ₂.2.1.2 h2)))
    exact Relation.TransGen.trans hcb ih

private lemma latConSupRel_inf_right (θ₁ θ₂ : LatCon L) {a b : L} (h : latConSupRel θ₁ θ₂ a b)
    (c : L) : latConSupRel θ₁ θ₂ (a ⊓ c) (b ⊓ c) := by
  induction h with
  | single hab =>
    exact hab.elim
      (fun h1 => Relation.TransGen.single (Or.inl (θ₁.2.2.1 _ _ _ _ h1 (θ₁.2.1.1 c))))
      (fun h2 => Relation.TransGen.single (Or.inr (θ₂.2.2.1 _ _ _ _ h2 (θ₂.2.1.1 c))))
  | tail _ hbc ih =>
    exact Relation.TransGen.tail ih (hbc.elim
      (fun h1 => Or.inl (θ₁.2.2.1 _ _ _ _ h1 (θ₁.2.1.1 c)))
      (fun h2 => Or.inr (θ₂.2.2.1 _ _ _ _ h2 (θ₂.2.1.1 c))))

private lemma latConSupRel_sup_right (θ₁ θ₂ : LatCon L) {a b : L} (h : latConSupRel θ₁ θ₂ a b)
    (c : L) : latConSupRel θ₁ θ₂ (a ⊔ c) (b ⊔ c) := by
  induction h with
  | single hab =>
    exact hab.elim
      (fun h1 => Relation.TransGen.single (Or.inl (θ₁.2.2.2 _ _ _ _ h1 (θ₁.2.1.1 c))))
      (fun h2 => Relation.TransGen.single (Or.inr (θ₂.2.2.2 _ _ _ _ h2 (θ₂.2.1.1 c))))
  | tail _ hbc ih =>
    exact Relation.TransGen.tail ih (hbc.elim
      (fun h1 => Or.inl (θ₁.2.2.2 _ _ _ _ h1 (θ₁.2.1.1 c)))
      (fun h2 => Or.inr (θ₂.2.2.2 _ _ _ _ h2 (θ₂.2.1.1 c))))

private def latConSup (θ₁ θ₂ : LatCon L) : LatCon L :=
  ⟨latConSupRel θ₁ θ₂,
    ⟨latConSupRel_refl θ₁ θ₂,
     fun h => latConSupRel_symm θ₁ θ₂ h,
     fun h1 h2 => Relation.TransGen.trans h1 h2⟩,
    fun a b c d hab hcd => by
      have h1 := latConSupRel_inf_right θ₁ θ₂ hab c
      have h2 := latConSupRel_inf_right θ₁ θ₂ hcd b
      rw [inf_comm c b, inf_comm d b] at h2
      exact Relation.TransGen.trans h1 h2,
    fun a b c d hab hcd => by
      have h1 := latConSupRel_sup_right θ₁ θ₂ hab c
      have h2 := latConSupRel_sup_right θ₁ θ₂ hcd b
      rw [sup_comm c b, sup_comm d b] at h2
      exact Relation.TransGen.trans h1 h2⟩

private lemma latCon_inf_sup_le (θ₁ θ₂ θ₃ : LatCon L) :
    latConInf θ₁ (latConSup θ₂ θ₃) ≤ latConSup (latConInf θ₁ θ₂) (latConInf θ₁ θ₃) := by
  intro a b ⟨h1, h23⟩
  let u : L := a ⊓ b
  let v : L := a ⊔ b
  have h1uv : θ₁.1 u v := (latCon_inf_sup_iff θ₁).mp h1
  have h23uv : (latConSup θ₂ θ₃).1 u v := (latCon_inf_sup_iff (latConSup θ₂ θ₃)).mp h23
  let p : L → L := fun z => (z ⊓ v) ⊔ u
  have hp1 : ∀ z : L, θ₁.1 u (p z) := fun z => by
    have hu : (z ⊓ u) ⊔ u = u := sup_eq_right.mpr inf_le_right
    have h := θ₁.2.2.2 (z ⊓ u) (z ⊓ v) u u (θ₁.2.2.1 z z u v (θ₁.2.1.1 z) h1uv) (θ₁.2.1.1 u)
    rwa [hu] at h
  have hp1_pair : ∀ x y : L, θ₁.1 (p x) (p y) := fun x y =>
    θ₁.2.1.3 (θ₁.2.1.2 (hp1 x)) (hp1 y)
  have hstep : ∀ x y : L, (latConSup θ₂ θ₃).1 x y →
      (latConSup (latConInf θ₁ θ₂) (latConInf θ₁ θ₃)).1 (p x) (p y) := by
    intro x y hxy
    induction hxy with
    | single h =>
      refine Relation.TransGen.single ?_
      rcases h with h2 | h3
      · exact Or.inl ⟨hp1_pair _ _,
          θ₂.2.2.2 _ _ u u (θ₂.2.2.1 _ _ v v h2 (θ₂.2.1.1 v)) (θ₂.2.1.1 u)⟩
      · exact Or.inr ⟨hp1_pair _ _,
          θ₃.2.2.2 _ _ u u (θ₃.2.2.1 _ _ v v h3 (θ₃.2.1.1 v)) (θ₃.2.1.1 u)⟩
    | tail _ hbc ih =>
      refine Relation.TransGen.tail ih ?_
      rcases hbc with h2 | h3
      · exact Or.inl ⟨hp1_pair _ _,
          θ₂.2.2.2 _ _ u u (θ₂.2.2.1 _ _ v v h2 (θ₂.2.1.1 v)) (θ₂.2.1.1 u)⟩
      · exact Or.inr ⟨hp1_pair _ _,
          θ₃.2.2.2 _ _ u u (θ₃.2.2.1 _ _ v v h3 (θ₃.2.1.1 v)) (θ₃.2.1.1 u)⟩
  have huv := hstep u v h23uv
  have hpu : p u = u := sup_eq_right.mpr inf_le_left
  have hpv : p v = v := by
    show (v ⊓ v) ⊔ u = v
    rw [inf_idem]
    exact sup_eq_left.mpr inf_le_sup
  rw [hpu, hpv] at huv
  exact (latCon_inf_sup_iff (latConSup (latConInf θ₁ θ₂) (latConInf θ₁ θ₃))).mpr huv

private instance latConDistribLattice (L : Type) [Lattice L] : DistribLattice (LatCon L) :=
  let L0 : Lattice (LatCon L) :=
    { (inferInstance : PartialOrder (LatCon L)) with
      inf := latConInf
      sup := latConSup
      inf_le_left := fun _ _ _ _ h => h.1
      inf_le_right := fun _ _ _ _ h => h.2
      le_inf := fun _ _ _ h1 h2 a b hab => ⟨h1 a b hab, h2 a b hab⟩
      le_sup_left := fun _ _ _ _ h => Relation.TransGen.single (Or.inl h)
      le_sup_right := fun _ _ _ _ h => Relation.TransGen.single (Or.inr h)
      sup_le := fun _ _ θ₃ h1 h2 a b hab => by
        induction hab with
        | single h => exact h.elim (fun h' => h1 _ _ h') (fun h' => h2 _ _ h')
        | tail _ hbc ih => exact θ₃.2.1.3 ih (hbc.elim (fun h' => h1 _ _ h') (fun h' => h2 _ _ h')) }
  { L0 with
    le_sup_inf := fun x y z => by
      let : Lattice (LatCon L) := L0
      have h1 : (x ⊔ y) ⊓ (x ⊔ z) ≤ ((x ⊔ y) ⊓ x) ⊔ ((x ⊔ y) ⊓ z) :=
        latCon_inf_sup_le (x ⊔ y) x z
      have h2 : (x ⊔ y) ⊓ x = x := inf_eq_right.mpr le_sup_left
      have h3 : (x ⊔ y) ⊓ z ≤ (z ⊓ x) ⊔ (z ⊓ y) := by
        rw [inf_comm]
        exact latCon_inf_sup_le z x y
      have h4 : x ⊔ ((z ⊓ x) ⊔ (z ⊓ y)) ≤ x ⊔ (y ⊓ z) := by
        have hx : x ⊔ (z ⊓ x) = x := sup_eq_left.mpr inf_le_right
        rw [← sup_assoc, hx, inf_comm z y]
      exact le_trans h1 (by rw [h2]; exact le_trans (sup_le_sup_left h3 x) h4) }

end LatConDistributive

/-! ## Section 2: Naturality (`relMap`) and Surjective Pullback (`relPullback`) -/

section Functoriality

private lemma isLatCon_relMap {L₁ L₂ : Type} [Lattice L₁] [Lattice L₂] (e : L₁ ≃o L₂)
    (θ : LatCon L₁) : IsLatCon (relMap e θ.1) := by
  refine ⟨⟨fun a => θ.2.1.1 (e.symm a),
           fun h => θ.2.1.2 h,
           fun h1 h2 => θ.2.1.3 h1 h2⟩, ?_, ?_⟩
  · intro a b c d hab hcd
    show θ.1 (e.symm (a ⊓ c)) (e.symm (b ⊓ d))
    rw [map_inf, map_inf]
    exact θ.2.2.1 _ _ _ _ hab hcd
  · intro a b c d hab hcd
    show θ.1 (e.symm (a ⊔ c)) (e.symm (b ⊔ d))
    rw [map_sup, map_sup]
    exact θ.2.2.2 _ _ _ _ hab hcd

private def conIso {L₁ L₂ : Type} [Lattice L₁] [Lattice L₂] (e : L₁ ≃o L₂) :
    LatCon L₁ ≃o LatCon L₂ where
  toFun θ := ⟨relMap e θ.1, isLatCon_relMap e θ⟩
  invFun θ := ⟨relMap e.symm θ.1, isLatCon_relMap e.symm θ⟩
  left_inv θ := by
    apply Subtype.ext
    funext a b
    exact propext (by simp [relMap])
  right_inv θ := by
    apply Subtype.ext
    funext a b
    exact propext (by simp [relMap])
  map_rel_iff' := by
    intro θ₁ θ₂
    constructor
    · intro h a b hab
      have := h (e a) (e b) (by simpa [relMap] using hab)
      simpa [relMap] using this
    · intro h a b hab
      exact h (e.symm a) (e.symm b) hab

private lemma isLatCon_relPullback {L₁ L₂ : Type} [Lattice L₁] [Lattice L₂]
    (φ : LatticeHom L₁ L₂) (θ : LatCon L₂) : IsLatCon (relPullback φ θ.1) := by
  refine ⟨⟨fun a => θ.2.1.1 (φ a),
           fun h => θ.2.1.2 h,
           fun h1 h2 => θ.2.1.3 h1 h2⟩, ?_, ?_⟩
  · intro a b c d hab hcd
    show θ.1 (φ (a ⊓ c)) (φ (b ⊓ d))
    rw [map_inf, map_inf]
    exact θ.2.2.1 _ _ _ _ hab hcd
  · intro a b c d hab hcd
    show θ.1 (φ (a ⊔ c)) (φ (b ⊔ d))
    rw [map_sup, map_sup]
    exact θ.2.2.2 _ _ _ _ hab hcd

private lemma lattice_inf_eq_of_le_iff {α : Type} [PartialOrder α] (L₁ L₂ : Lattice α)
    (h₁ : ∀ x y, L₁.le x y ↔ x ≤ y) (h₂ : ∀ x y, L₂.le x y ↔ x ≤ y) (x y : α) :
    L₁.inf x y = L₂.inf x y := by
  apply le_antisymm
  · rw [← h₂]
    exact L₂.le_inf _ _ _ ((h₂ _ _).mpr ((h₁ _ _).mp (L₁.inf_le_left x y)))
      ((h₂ _ _).mpr ((h₁ _ _).mp (L₁.inf_le_right x y)))
  · rw [← h₁]
    exact L₁.le_inf _ _ _ ((h₁ _ _).mpr ((h₂ _ _).mp (L₂.inf_le_left x y)))
      ((h₁ _ _).mpr ((h₂ _ _).mp (L₂.inf_le_right x y)))

private lemma lattice_sup_eq_of_le_iff {α : Type} [PartialOrder α] (L₁ L₂ : Lattice α)
    (h₁ : ∀ x y, L₁.le x y ↔ x ≤ y) (h₂ : ∀ x y, L₂.le x y ↔ x ≤ y) (x y : α) :
    L₁.sup x y = L₂.sup x y := by
  apply le_antisymm
  · rw [← h₁]
    exact L₁.sup_le _ _ _ ((h₁ _ _).mpr ((h₂ _ _).mp (L₂.le_sup_left x y)))
      ((h₁ _ _).mpr ((h₂ _ _).mp (L₂.le_sup_right x y)))
  · rw [← h₂]
    exact L₂.sup_le _ _ _ ((h₂ _ _).mpr ((h₁ _ _).mp (L₁.le_sup_left x y)))
      ((h₂ _ _).mpr ((h₁ _ _).mp (L₁.le_sup_right x y)))

private lemma conPullback_part {L₁ L₂ : Type} [Lattice L₁] [Lattice L₂]
    (φ : LatticeHom L₁ L₂) (hsurj : Function.Surjective φ) :
    (∀ θ : LatCon L₂, IsLatCon (relPullback φ θ.1)) ∧
    ∀ (DC₁ : DistribLattice (LatCon L₁)) (DC₂ : DistribLattice (LatCon L₂)),
      (∀ θ₁ θ₂, DC₁.le θ₁ θ₂ ↔ θ₁ ≤ θ₂) →
      (∀ θ₁ θ₂, DC₂.le θ₁ θ₂ ↔ θ₁ ≤ θ₂) →
      ∃ (ψ : @LatticeHom (LatCon L₂) (LatCon L₁) DC₂.toLattice DC₁.toLattice),
        Function.Injective ψ ∧ ∀ θ, (ψ θ).1 = relPullback φ θ.1 := by
  refine ⟨isLatCon_relPullback φ, ?_⟩
  intro DC₁ DC₂ hDC₁ hDC₂
  let pull : LatCon L₂ → LatCon L₁ := fun θ => ⟨relPullback φ θ.1, isLatCon_relPullback φ θ⟩
  have hinf : ∀ θ₁ θ₂ : LatCon L₂,
      pull (DC₂.toLattice.inf θ₁ θ₂) = DC₁.toLattice.inf (pull θ₁) (pull θ₂) := by
    intro θ₁ θ₂
    have e2 := lattice_inf_eq_of_le_iff DC₂.toLattice (latConDistribLattice L₂).toLattice
      hDC₂ (fun _ _ => Iff.rfl) θ₁ θ₂
    have e1 := lattice_inf_eq_of_le_iff DC₁.toLattice (latConDistribLattice L₁).toLattice
      hDC₁ (fun _ _ => Iff.rfl) (pull θ₁) (pull θ₂)
    rw [e2, e1]
    rfl
  have hsup : ∀ θ₁ θ₂ : LatCon L₂,
      pull (DC₂.toLattice.sup θ₁ θ₂) = DC₁.toLattice.sup (pull θ₁) (pull θ₂) := by
    intro θ₁ θ₂
    have e2 := lattice_sup_eq_of_le_iff DC₂.toLattice (latConDistribLattice L₂).toLattice
      hDC₂ (fun _ _ => Iff.rfl) θ₁ θ₂
    have e1 := lattice_sup_eq_of_le_iff DC₁.toLattice (latConDistribLattice L₁).toLattice
      hDC₁ (fun _ _ => Iff.rfl) (pull θ₁) (pull θ₂)
    rw [e2, e1]
    apply Subtype.ext
    funext a b
    apply propext
    constructor
    · intro hab
      have hlift : ∀ y₁ y₂ : L₂, latConSupRel θ₁ θ₂ y₁ y₂ →
          ∀ u v : L₁, φ u = y₁ → φ v = y₂ → latConSupRel (pull θ₁) (pull θ₂) u v := by
        intro y₁ y₂ hy
        induction hy with
        | single h =>
          intro u v hu hv
          subst hu; subst hv
          exact Relation.TransGen.single h
        | tail _ hbc ih =>
          intro u v hu hv
          rcases hsurj _ with ⟨w, hw⟩
          have h1 := ih u w hu hw
          have h2 : (pull θ₁).1 w v ∨ (pull θ₂).1 w v := by
            simpa [pull, relPullback, hw, hv] using hbc
          exact Relation.TransGen.tail h1 h2
      exact hlift (φ a) (φ b) hab a b rfl rfl
    · intro hab
      induction hab with
      | single h => exact Relation.TransGen.single h
      | tail _ hbc ih => exact Relation.TransGen.tail ih hbc
  let ψ : @LatticeHom (LatCon L₂) (LatCon L₁) DC₂.toLattice DC₁.toLattice :=
    { toFun := pull
      map_sup' := hsup
      map_inf' := hinf }
  refine ⟨ψ, ?_, fun _ => rfl⟩
  intro θ₁ θ₂ heq
  apply Subtype.ext
  funext y₁ y₂
  rcases hsurj y₁ with ⟨a, rfl⟩
  rcases hsurj y₂ with ⟨b, rfl⟩
  have hrel : relPullback φ θ₁.1 = relPullback φ θ₂.1 := congrArg Subtype.val heq
  exact congrFun (congrFun hrel a) b

end Functoriality

/-! ## Section 3: Lattice Structures on `D n`, `I n`, `T n` and Non-modularity of `T n` -/

section TDIStructures

private lemma mem_Tset_iff {n : ℕ} {f : Fin n → Fin n} :
    f ∈ Tset n ↔ (∀ i, i ≤ f i) ∧ ∀ i j, i ≤ j → j ≤ f i → f j ≤ f i := by
  simp [Tset]

private lemma mem_Dset_iff {n : ℕ} {f : Fin n → Fin n} :
    f ∈ Dset n ↔ (∀ i, i ≤ f i) ∧ Monotone f := by
  simp only [Dset, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hinf, hloc⟩
    refine ⟨hinf, fun i j hij => ?_⟩
    by_cases hji : j ≤ f i
    · exact hloc i j hij hji
    · exact le_trans (le_of_not_ge hji) (hinf j)
  · rintro ⟨hinf, hmono⟩
    exact ⟨hinf, fun i j hij _ => hmono hij⟩

private lemma mem_Iset_iff {n : ℕ} {f : Fin n → Fin n} :
    f ∈ Iset n ↔ ∀ i, i ≤ f i := by
  simp [Iset]

private instance D_distribLattice (n : ℕ) : DistribLattice (D n) :=
  { (inferInstance : PartialOrder (D n)) with
    inf := fun f g => ⟨fun i => min (f.1 i) (g.1 i), by
      rw [mem_Dset_iff]
      have hf := mem_Dset_iff.mp f.2
      have hg := mem_Dset_iff.mp g.2
      exact ⟨fun i => le_min (hf.1 i) (hg.1 i),
        fun i j hij => min_le_min (hf.2 hij) (hg.2 hij)⟩⟩
    sup := fun f g => ⟨fun i => max (f.1 i) (g.1 i), by
      rw [mem_Dset_iff]
      have hf := mem_Dset_iff.mp f.2
      have hg := mem_Dset_iff.mp g.2
      exact ⟨fun i => le_trans (hf.1 i) (le_max_left _ _),
        fun i j hij => max_le_max (hf.2 hij) (hg.2 hij)⟩⟩
    inf_le_left := fun f g i => min_le_left (f.1 i) (g.1 i)
    inf_le_right := fun f g i => min_le_right (f.1 i) (g.1 i)
    le_inf := fun _ _ _ h1 h2 i => le_min (h1 i) (h2 i)
    le_sup_left := fun f g i => le_max_left (f.1 i) (g.1 i)
    le_sup_right := fun f g i => le_max_right (f.1 i) (g.1 i)
    sup_le := fun _ _ _ h1 h2 i => max_le (h1 i) (h2 i)
    le_sup_inf := fun x y z i => le_sup_inf (x := x.1 i) (y := y.1 i) (z := z.1 i) }

private instance I_distribLattice (n : ℕ) : DistribLattice (I n) :=
  { (inferInstance : PartialOrder (I n)) with
    inf := fun f g => ⟨fun i => min (f.1 i) (g.1 i), by
      rw [mem_Iset_iff]
      exact fun i => le_min (mem_Iset_iff.mp f.2 i) (mem_Iset_iff.mp g.2 i)⟩
    sup := fun f g => ⟨fun i => max (f.1 i) (g.1 i), by
      rw [mem_Iset_iff]
      exact fun i => le_trans (mem_Iset_iff.mp f.2 i) (le_max_left _ _)⟩
    inf_le_left := fun f g i => min_le_left (f.1 i) (g.1 i)
    inf_le_right := fun f g i => min_le_right (f.1 i) (g.1 i)
    le_inf := fun _ _ _ h1 h2 i => le_min (h1 i) (h2 i)
    le_sup_left := fun f g i => le_max_left (f.1 i) (g.1 i)
    le_sup_right := fun f g i => le_max_right (f.1 i) (g.1 i)
    sup_le := fun _ _ _ h1 h2 i => max_le (h1 i) (h2 i)
    le_sup_inf := fun x y z i => le_sup_inf (x := x.1 i) (y := y.1 i) (z := z.1 i) }

/-- One Tamari closure step: replace `w i` by the maximum of `w j` for `i ≤ j ≤ max i (w i)`. -/
private def tStep {n : ℕ} (w : Fin n → Fin n) (i : Fin n) : Fin n :=
  (Finset.Icc i (max i (w i))).sup' (Finset.nonempty_Icc.mpr (le_max_left i (w i))) w

private lemma le_tStep {n : ℕ} (w : Fin n → Fin n) : w ≤ tStep w := by
  intro i
  exact Finset.le_sup' w (Finset.mem_Icc.mpr ⟨le_rfl, le_max_left i (w i)⟩)

private lemma tStep_mono {n : ℕ} {w₁ w₂ : Fin n → Fin n} (h : w₁ ≤ w₂) :
    tStep w₁ ≤ tStep w₂ := by
  intro i
  refine Finset.sup'_le _ _ fun j hj => ?_
  rw [Finset.mem_Icc] at hj
  have hj2 : j ∈ Finset.Icc i (max i (w₂ i)) :=
    Finset.mem_Icc.mpr ⟨hj.1, le_trans hj.2 (max_le_max_left i (h i))⟩
  exact le_trans (h j) (Finset.le_sup' w₂ hj2)

private lemma tStep_eq_self_of_mem_Tset {n : ℕ} {f : Fin n → Fin n} (hf : f ∈ Tset n) :
    tStep f = f := by
  rcases mem_Tset_iff.mp hf with ⟨hinf, htam⟩
  funext i
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun j hj => ?_
    rw [Finset.mem_Icc, max_eq_right (hinf i)] at hj
    exact htam i j hj.1 hj.2
  · exact le_tStep f i

private lemma mem_Tset_of_tStep_eq_self {n : ℕ} {w : Fin n → Fin n}
    (hw : ∀ i, i ≤ w i) (hfix : tStep w = w) : w ∈ Tset n := by
  rw [mem_Tset_iff]
  refine ⟨hw, fun i j hij hji => ?_⟩
  have hj : j ∈ Finset.Icc i (max i (w i)) :=
    Finset.mem_Icc.mpr ⟨hij, le_trans hji (le_max_right i (w i))⟩
  calc w j ≤ tStep w i := Finset.le_sup' w hj
    _ = w i := congrFun hfix i

private def tWeight {n : ℕ} (w : Fin n → Fin n) : ℕ :=
  ∑ i : Fin n, (w i).val

private lemma tWeight_le {n : ℕ} (w : Fin n → Fin n) : tWeight w ≤ n * n := by
  calc ∑ i : Fin n, (w i).val ≤ ∑ _i : Fin n, n :=
        Finset.sum_le_sum fun i _ => le_of_lt (w i).isLt
    _ = n * n := by simp

private lemma tWeight_lt_of_lt {n : ℕ} {w₁ w₂ : Fin n → Fin n} (hle : w₁ ≤ w₂) (hne : w₁ ≠ w₂) :
    tWeight w₁ < tWeight w₂ := by
  have hex : ∃ i : Fin n, w₁ i ≠ w₂ i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hex with ⟨i, hi⟩
  have hlt : (w₁ i).val < (w₂ i).val :=
    lt_of_le_of_ne (hle i) (fun h => hi (Fin.ext h))
  exact Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩

private lemma tStep_iter_le_succ {n : ℕ} (w : Fin n → Fin n) (k : ℕ) :
    tStep^[k] w ≤ tStep^[k + 1] w := by
  induction k with
  | zero => exact le_tStep w
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact tStep_mono ih

private lemma tStep_iter_fixed_of_le {n : ℕ} (w : Fin n → Fin n) {k m : ℕ} (hkm : k ≤ m)
    (hk : tStep (tStep^[k] w) = tStep^[k] w) : tStep (tStep^[m] w) = tStep^[m] w := by
  induction m with
  | zero =>
    have : k = 0 := Nat.eq_zero_of_le_zero hkm
    subst this; exact hk
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
    · exact hk
    · have hm := ih (Nat.le_of_lt_succ hlt)
      rw [Function.iterate_succ_apply', hm, hm]

private lemma tStep_iter_fixed {n : ℕ} (w : Fin n → Fin n) :
    tStep (tStep^[n * n] w) = tStep^[n * n] w := by
  by_contra hne
  have hne_all : ∀ k ≤ n * n, tStep^[k] w ≠ tStep^[k + 1] w := fun k hk heq => by
    rw [Function.iterate_succ_apply'] at heq
    exact hne (tStep_iter_fixed_of_le w hk heq.symm)
  have hgrow : ∀ k ≤ n * n + 1, k ≤ tWeight (tStep^[k] w) := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hk' : k ≤ n * n := Nat.le_of_succ_le_succ hk
      have hlt := tWeight_lt_of_lt (tStep_iter_le_succ w k) (hne_all k hk')
      have hprev := ih (Nat.le_trans hk' (Nat.le_succ _))
      omega
  have hbad := hgrow (n * n + 1) le_rfl
  have hbd := tWeight_le (tStep^[n * n + 1] w)
  omega

private def tClosure {n : ℕ} (w : Fin n → Fin n) : Fin n → Fin n :=
  tStep^[n * n] w

private lemma le_tClosure {n : ℕ} (w : Fin n → Fin n) : w ≤ tClosure w := by
  have h : ∀ k : ℕ, w ≤ tStep^[k] w := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact le_trans ih (tStep_iter_le_succ w k)
  exact h (n * n)

private lemma tClosure_mem_Tset {n : ℕ} {w : Fin n → Fin n} (hw : ∀ i, i ≤ w i) :
    tClosure w ∈ Tset n :=
  mem_Tset_of_tStep_eq_self (fun i => le_trans (hw i) (le_tClosure w i)) (tStep_iter_fixed w)

private lemma tClosure_le_of_mem_Tset {n : ℕ} {w f : Fin n → Fin n}
    (hf : f ∈ Tset n) (h : w ≤ f) : tClosure w ≤ f := by
  have hiter : ∀ k : ℕ, tStep^[k] w ≤ f := by
    intro k
    induction k with
    | zero => exact h
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      calc tStep (tStep^[k] w) ≤ tStep f := tStep_mono ih
        _ = f := tStep_eq_self_of_mem_Tset hf
  exact hiter (n * n)

private instance T_lattice (n : ℕ) : Lattice (T n) :=
  { (inferInstance : PartialOrder (T n)) with
    inf := fun f g => ⟨fun i => min (f.1 i) (g.1 i), by
      rw [mem_Tset_iff]
      rcases mem_Tset_iff.mp f.2 with ⟨hf1, hf2⟩
      rcases mem_Tset_iff.mp g.2 with ⟨hg1, hg2⟩
      refine ⟨fun i => le_min (hf1 i) (hg1 i), fun i j hij hji => ?_⟩
      exact min_le_min (hf2 i j hij (le_trans hji (min_le_left _ _)))
        (hg2 i j hij (le_trans hji (min_le_right _ _)))⟩
    sup := fun f g => ⟨tClosure (fun i => max (f.1 i) (g.1 i)),
      tClosure_mem_Tset (fun i => le_trans ((mem_Tset_iff.mp f.2).1 i) (le_max_left _ _))⟩
    inf_le_left := fun f g i => min_le_left (f.1 i) (g.1 i)
    inf_le_right := fun f g i => min_le_right (f.1 i) (g.1 i)
    le_inf := fun _ _ _ h1 h2 i => le_min (h1 i) (h2 i)
    le_sup_left := fun f g i =>
      le_trans (le_max_left (f.1 i) (g.1 i)) (le_tClosure (fun j => max (f.1 j) (g.1 j)) i)
    le_sup_right := fun f g i =>
      le_trans (le_max_right (f.1 i) (g.1 i)) (le_tClosure (fun j => max (f.1 j) (g.1 j)) i)
    sup_le := fun _ _ h h1 h2 => tClosure_le_of_mem_Tset h.2 (fun i => max_le (h1 i) (h2 i)) }

private def tElem {n : ℕ} (i m : Fin n) (him : i ≤ m) : T n :=
  ⟨fun k => if k = i then m else k, by
    rw [mem_Tset_iff]
    refine ⟨fun k => ?_, fun a b hab hba => ?_⟩
    · by_cases hk : k = i
      · subst hk; simpa using him
      · simp [hk]
    · by_cases ha : a = i
      · subst ha
        simp only [ite_true] at hba ⊢
        by_cases hb : b = a
        · simp [hb]
        · simpa [hb] using hba
      · simp only [ha, ite_false] at hba ⊢
        have : b = a := le_antisymm hba hab
        simp [this, ha]⟩

private lemma T_not_modular {n : ℕ} (hn : 3 ≤ n) : ¬ @IsModularLat (T n) (T_lattice n) := by
  intro hmod
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let a : T n := tElem i0 i1 (by show (0 : ℕ) ≤ 1; omega)
  let c : T n := tElem i0 i2 (by show (0 : ℕ) ≤ 2; omega)
  let b : T n := tElem i1 i2 (by show (1 : ℕ) ≤ 2; omega)
  have hac : a ≤ c := fun k => by
    by_cases hk : k = i0
    · subst hk; show (1 : ℕ) ≤ 2; omega
    · simp [a, c, tElem, hk]
  have hbc : b ⊓ c ≤ a := fun k => by
    show min (b.1 k) (c.1 k) ≤ a.1 k
    by_cases hk0 : k = i0
    · subst hk0
      have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
      simp only [a, b, c, tElem, h01, ite_false, ite_true]
      exact min_le_of_left_le (by show (0 : ℕ) ≤ 1; omega)
    · by_cases hk1 : k = i1
      · subst hk1
        have h10 : i1 ≠ i0 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
        simp [a, b, c, tElem, h10]
      · simp [a, b, c, tElem, hk0, hk1]
  have hlhs : (a ⊔ (b ⊓ c)).1 i0 = i1 := by
    have heq : a ⊔ (b ⊓ c) = a := sup_eq_left.mpr hbc
    rw [heq]
    simp [a, tElem]
  have hrhs : ((a ⊔ b) ⊓ c).1 i0 = i2 := by
    have h1 : i1 ≤ (a ⊔ b).1 i0 := by
      have := (le_sup_left : a ≤ a ⊔ b) i0
      simpa [a, tElem] using this
    have h2 : i2 ≤ (a ⊔ b).1 i1 := by
      have := (le_sup_right : b ≤ a ⊔ b) i1
      simpa [b, tElem] using this
    have h3 : (a ⊔ b).1 i1 ≤ (a ⊔ b).1 i0 :=
      (mem_Tset_iff.mp (a ⊔ b).2).2 i0 i1 (by show (0 : ℕ) ≤ 1; omega) h1
    have h4 : i2 ≤ (a ⊔ b).1 i0 := le_trans h2 h3
    show min ((a ⊔ b).1 i0) (c.1 i0) = i2
    have hc0 : c.1 i0 = i2 := by simp [c, tElem]
    rw [hc0, min_eq_right h4]
  have hEq := congrArg (fun x : T n => x.1 i0) (hmod a b c hac)
  rw [hlhs, hrhs] at hEq
  have := congrArg Fin.val hEq
  simp [i1, i2] at this

end TDIStructures

/-! ## Section 4: Congruence Lattice of `T n` Isomorphic to `(D n)^op` -/

section TamariCongruences

private lemma min_sup'_eq {α : Type} {n : ℕ} {s : Finset α} (hs : s.Nonempty)
    (f : α → Fin n) (c : Fin n) :
    min (s.sup' hs f) c = s.sup' hs (fun j => min (f j) c) := by
  refine Finset.Nonempty.cons_induction (fun a => by simp) ?_ hs
  intro a t hat ht ih
  rw [Finset.sup'_cons ht, Finset.sup'_cons ht]
  show (f a ⊔ t.sup' ht f) ⊓ c = (f a ⊓ c) ⊔ t.sup' ht (fun j => f j ⊓ c)
  rw [inf_sup_right, ← ih]

private lemma min_tStep_eq_of_min_eq {n : ℕ} {g : Fin n → Fin n} (hg : g ∈ Dset n)
    {w₁ w₂ : Fin n → Fin n} (hw₁ : ∀ k, k ≤ w₁ k)
    (h : ∀ k, min (w₁ k) (g k) = min (w₂ k) (g k)) :
    ∀ i, min (tStep w₁ i) (g i) = min (tStep w₂ i) (g i) := by
  have hgmono : Monotone g := (mem_Dset_iff.mp hg).2
  intro i
  by_cases hgi : g i ≤ w₁ i
  · have hgi2 : g i ≤ w₂ i := by
      have hi := h i
      rw [min_eq_right hgi] at hi
      exact le_trans (le_of_eq hi) (min_le_left _ _)
    rw [min_eq_right (le_trans hgi (le_tStep w₁ i)),
        min_eq_right (le_trans hgi2 (le_tStep w₂ i))]
  · have hlt1 : w₁ i < g i := lt_of_not_ge hgi
    have hw_eq : w₁ i = w₂ i := by
      have hi := h i
      rw [min_eq_left (le_of_lt hlt1)] at hi
      have hlt2 : w₂ i < g i := by
        by_contra hge2
        rw [min_eq_right (le_of_not_gt hge2)] at hi
        exact ne_of_lt hlt1 hi
      rwa [min_eq_left (le_of_lt hlt2)] at hi
    unfold tStep
    have hmax1 : max i (w₁ i) = w₁ i := max_eq_right (hw₁ i)
    have hmax2 : max i (w₂ i) = w₁ i := by rw [← hw_eq, max_eq_right (hw₁ i)]
    simp only [hmax1, hmax2]
    rw [min_sup'_eq, min_sup'_eq]
    have hpt : ∀ j ∈ Finset.Icc i (w₁ i), min (w₁ j) (g i) = min (w₂ j) (g i) := by
      intro j hj
      have hgle : g i ≤ g j := hgmono (Finset.mem_Icc.mp hj).1
      calc min (w₁ j) (g i) = min (w₁ j) (min (g j) (g i)) := by rw [min_eq_right hgle]
        _ = min (min (w₁ j) (g j)) (g i) := (min_assoc _ _ _).symm
        _ = min (min (w₂ j) (g j)) (g i) := by rw [h j]
        _ = min (w₂ j) (min (g j) (g i)) := min_assoc _ _ _
        _ = min (w₂ j) (g i) := by rw [min_eq_right hgle]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun j hj => ?_
      rw [hpt j hj]
      exact Finset.le_sup' (fun j => min (w₂ j) (g i)) hj
    · refine Finset.sup'_le _ _ fun j hj => ?_
      rw [← hpt j hj]
      exact Finset.le_sup' (fun j => min (w₁ j) (g i)) hj

private lemma min_tStep_iter_eq {n : ℕ} {g : Fin n → Fin n} (hg : g ∈ Dset n)
    {w₁ w₂ : Fin n → Fin n} (hw₁ : ∀ k, k ≤ w₁ k)
    (h : ∀ k, min (w₁ k) (g k) = min (w₂ k) (g k)) (m : ℕ) :
    ∀ i, min ((tStep^[m] w₁) i) (g i) = min ((tStep^[m] w₂) i) (g i) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    have hw1m : ∀ k, k ≤ (tStep^[m] w₁) k := fun k => by
      have : ∀ t, w₁ ≤ tStep^[t] w₁ := fun t => by
        induction t with
        | zero => exact le_rfl
        | succ t iht => exact le_trans iht (tStep_iter_le_succ w₁ t)
      exact le_trans (hw₁ k) (this m k)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact min_tStep_eq_of_min_eq hg hw1m ih

private def thetaCon {n : ℕ} (g : D n) : LatCon (T n) :=
  ⟨fun f₁ f₂ => ∀ i, min (f₁.1 i) (g.1 i) = min (f₂.1 i) (g.1 i),
    ⟨fun _ _ => rfl,
     fun h i => (h i).symm,
     fun h1 h2 i => (h1 i).trans (h2 i)⟩,
    fun a b c d hab hcd i => by
      have hdist : ∀ x y z : Fin n, min (min x y) z = min (min x z) (min y z) := fun x y z =>
        le_antisymm
          (le_min (min_le_min_right z (min_le_left x y)) (min_le_min_right z (min_le_right x y)))
          (le_min (le_min (le_trans (min_le_left _ _) (min_le_left _ _))
            (le_trans (min_le_right _ _) (min_le_left _ _)))
            (le_trans (min_le_left _ _) (min_le_right _ _)))
      show min (min (a.1 i) (c.1 i)) (g.1 i) = min (min (b.1 i) (d.1 i)) (g.1 i)
      rw [hdist (a.1 i) (c.1 i) (g.1 i), hdist (b.1 i) (d.1 i) (g.1 i), hab i, hcd i],
    fun a b c d hab hcd => by
      have hmax : ∀ i, min (max (a.1 i) (c.1 i)) (g.1 i) = min (max (b.1 i) (d.1 i)) (g.1 i) := by
        intro i
        show (a.1 i ⊔ c.1 i) ⊓ g.1 i = (b.1 i ⊔ d.1 i) ⊓ g.1 i
        rw [inf_sup_right, inf_sup_right]
        exact congrArg₂ (· ⊔ ·) (hab i) (hcd i)
      exact min_tStep_iter_eq g.2
        (fun i => le_trans ((mem_Tset_iff.mp a.2).1 i) (le_max_left _ _))
        hmax (n * n)⟩

private def tU {n : ℕ} (i j : Fin n) (hij : i < j) : T n :=
  tElem i ⟨j.val - 1, by omega⟩ (by
    show i.val ≤ j.val - 1
    have : i.val < j.val := hij
    omega)

private def tV {n : ℕ} (i j : Fin n) (hij : i < j) : T n :=
  tElem i j (le_of_lt hij)

private lemma thetaCon_u_v_iff {n : ℕ} (g : D n) {i j : Fin n} (hij : i < j) :
    (thetaCon g).1 (tU i j hij) (tV i j hij) ↔ g.1 i < j := by
  have hijv : i.val < j.val := hij
  constructor
  · intro h
    have hi := h i
    simp only [tU, tV, tElem, ite_true] at hi
    by_contra hge
    have hle : j ≤ g.1 i := le_of_not_gt hge
    have hle' : (⟨j.val - 1, by omega⟩ : Fin n) ≤ g.1 i :=
      le_trans (by show j.val - 1 ≤ j.val; omega) hle
    rw [min_eq_left hle', min_eq_left hle] at hi
    have := congrArg Fin.val hi
    dsimp at this
    omega
  · intro hlt k
    by_cases hk : k = i
    · subst hk
      simp only [tU, tV, tElem, ite_true]
      have h1 : g.1 k ≤ (⟨j.val - 1, by omega⟩ : Fin n) := by
        show (g.1 k).val ≤ j.val - 1
        have : (g.1 k).val < j.val := hlt
        omega
      rw [min_eq_right h1, min_eq_right (le_of_lt hlt)]
    · simp [tU, tV, tElem, hk]

private lemma con_right_ext {n : ℕ} (θ : LatCon (T n))
    {i j j' : Fin n} (hij : i < j) (hjj' : j < j')
    (h : θ.1 (tU i j hij) (tV i j hij)) :
    θ.1 (tU i j' (lt_trans hij hjj')) (tV i j' (lt_trans hij hjj')) := by
  have hij' : i < j' := lt_trans hij hjj'
  let w : T n := tElem j j' (le_of_lt hjj')
  have h1 : θ.1 ((tU i j hij ⊔ w) ⊓ tV i j' hij') ((tV i j hij ⊔ w) ⊓ tV i j' hij') :=
    θ.2.2.1 _ _ _ _ (θ.2.2.2 _ _ _ _ h (θ.2.1.1 w)) (θ.2.1.1 (tV i j' hij'))
  have hrhs : (tV i j hij ⊔ w) ⊓ tV i j' hij' = tV i j' hij' := by
    apply inf_eq_right.mpr
    intro k
    by_cases hk : k = i
    · subst hk
      have hji : j ≤ (tV k j hij ⊔ w).1 k := by
        have := (le_sup_left : tV k j hij ≤ tV k j hij ⊔ w) k
        simpa [tV, tElem] using this
      have hj'j : j' ≤ (tV k j hij ⊔ w).1 j := by
        have := (le_sup_right : w ≤ tV k j hij ⊔ w) j
        simpa [w, tElem] using this
      have htam := (mem_Tset_iff.mp (tV k j hij ⊔ w).2).2 k j (le_of_lt hij) hji
      simpa [tV, tElem] using le_trans hj'j htam
    · simp only [tV, tElem, hk, ite_false]
      exact (mem_Tset_iff.mp (tV i j hij ⊔ w).2).1 k
  have hlhs : (tU i j hij ⊔ w) ⊓ tV i j' hij' = tU i j hij := by
    let z : T n := ⟨fun k => if k = i then ⟨j.val - 1, by omega⟩ else if k = j then j' else k, by
      rw [mem_Tset_iff]
      refine ⟨fun k => ?_, fun a b hab hba => ?_⟩
      · by_cases hki : k = i
        · subst hki
          simp only [ite_true]
          show k.val ≤ j.val - 1; have : k.val < j.val := hij; omega
        · by_cases hkj : k = j
          · subst hkj; simp [hki, le_of_lt hjj']
          · simp [hki, hkj]
      · by_cases hai : a = i
        · subst hai
          simp only [ite_true] at hba ⊢
          have hbj : b ≠ j := by
            intro hb
            rw [hb] at hba
            have h1 : j.val ≤ j.val - 1 := hba
            have h2 : a.val < j.val := hij
            omega
          by_cases hbi : b = a
          · simp [hbi]
          · simpa [hbi, hbj] using hba
        · by_cases haj : a = j
          · subst haj
            simp only [hai, ite_false, ite_true] at hba ⊢
            have hbi : b ≠ i := by
              intro hb
              rw [hb] at hab
              exact not_le_of_gt hij hab
            by_cases hbj : b = a
            · simp [hbj, hai]
            · simpa [hbi, hbj] using hba
          · simp only [hai, haj, ite_false] at hba ⊢
            have : b = a := le_antisymm hba hab
            simp [this, hai, haj]⟩
    have huz : tU i j hij ≤ z := fun k => by
      by_cases hki : k = i
      · simp [tU, tElem, z, hki]
      · by_cases hkj : k = j
        · subst hkj; simp [tU, tElem, z, hki, le_of_lt hjj']
        · simp [tU, tElem, z, hki, hkj]
    have hwz : w ≤ z := fun k => by
      by_cases hki : k = i
      · subst hki
        have hkne : k ≠ j := ne_of_lt hij
        simp only [w, tElem, z, hkne, ite_false, ite_true]
        show k.val ≤ j.val - 1; have : k.val < j.val := hij; omega
      · by_cases hkj : k = j
        · subst hkj; simp [w, tElem, z, hki]
        · simp [w, tElem, z, hki, hkj]
    have hsupz : tU i j hij ⊔ w ≤ z := sup_le huz hwz
    apply le_antisymm
    · intro k
      show min ((tU i j hij ⊔ w).1 k) ((tV i j' hij').1 k) ≤ (tU i j hij).1 k
      by_cases hki : k = i
      · subst hki
        calc min ((tU k j hij ⊔ w).1 k) ((tV k j' hij').1 k)
            ≤ (tU k j hij ⊔ w).1 k := min_le_left _ _
          _ ≤ z.1 k := hsupz k
          _ = (tU k j hij).1 k := by simp [z, tU, tElem]
      · calc min ((tU i j hij ⊔ w).1 k) ((tV i j' hij').1 k)
            ≤ (tV i j' hij').1 k := min_le_right _ _
          _ = (tU i j hij).1 k := by simp [tV, tU, tElem, hki]
    · refine le_inf le_sup_left (fun k => ?_)
      by_cases hki : k = i
      · subst hki
        simp only [tU, tV, tElem, ite_true]
        show j.val - 1 ≤ j'.val
        have : j.val < j'.val := hjj'
        omega
      · simp [tU, tV, tElem, hki]
  rw [hlhs, hrhs] at h1
  have hle1 : tU i j hij ≤ tU i j' hij' := fun k => by
    by_cases hki : k = i
    · subst hki
      simp only [tU, tElem, ite_true]
      show j.val - 1 ≤ j'.val - 1
      have : j.val < j'.val := hjj'
      omega
    · simp [tU, tElem, hki]
  have hle2 : tU i j' hij' ≤ tV i j' hij' := fun k => by
    by_cases hki : k = i
    · subst hki
      simp only [tU, tV, tElem, ite_true]
      show j'.val - 1 ≤ j'.val
      omega
    · simp [tU, tV, tElem, hki]
  exact (latCon_convex θ hle1 hle2 h1).2

private lemma con_left_ext {n : ℕ} (θ : LatCon (T n))
    {i' i j : Fin n} (hi'i : i' < i) (hij : i < j)
    (h : θ.1 (tU i j hij) (tV i j hij)) :
    θ.1 (tU i' j (lt_trans hi'i hij)) (tV i' j (lt_trans hi'i hij)) := by
  have hi'j : i' < j := lt_trans hi'i hij
  let w : T n := tElem i' i (le_of_lt hi'i)
  have h1 : θ.1 ((tU i j hij ⊔ w) ⊓ tV i' j hi'j) ((tV i j hij ⊔ w) ⊓ tV i' j hi'j) :=
    θ.2.2.1 _ _ _ _ (θ.2.2.2 _ _ _ _ h (θ.2.1.1 w)) (θ.2.1.1 (tV i' j hi'j))
  have hrhs : (tV i j hij ⊔ w) ⊓ tV i' j hi'j = tV i' j hi'j := by
    apply inf_eq_right.mpr
    intro k
    by_cases hk : k = i'
    · subst hk
      have hi_le : i ≤ (tV i j hij ⊔ w).1 k := by
        have := (le_sup_right : w ≤ tV i j hij ⊔ w) k
        simpa [w, tElem] using this
      have hj_le : j ≤ (tV i j hij ⊔ w).1 i := by
        have := (le_sup_left : tV i j hij ≤ tV i j hij ⊔ w) i
        simpa [tV, tElem] using this
      have htam := (mem_Tset_iff.mp (tV i j hij ⊔ w).2).2 k i (le_of_lt hi'i) hi_le
      simpa [tV, tElem] using le_trans hj_le htam
    · simp only [tV, tElem, hk, ite_false]
      exact (mem_Tset_iff.mp (tV i j hij ⊔ w).2).1 k
  have hlhs : (tU i j hij ⊔ w) ⊓ tV i' j hi'j = tU i' j hi'j := by
    let jm1 : Fin n := ⟨j.val - 1, by omega⟩
    have him : i ≤ jm1 := by show i.val ≤ j.val - 1; have : i.val < j.val := hij; omega
    have hi'm : i' ≤ jm1 := le_trans (le_of_lt hi'i) him
    let z : T n := ⟨fun k => if k = i' ∨ k = i then jm1 else k, by
      rw [mem_Tset_iff]
      refine ⟨fun k => ?_, fun a b hab hba => ?_⟩
      · by_cases hk : k = i' ∨ k = i
        · rcases hk with rfl | rfl
          · simpa using hi'm
          · simpa using him
        · simp [hk]
      · by_cases ha : a = i' ∨ a = i
        · simp only [ha, ite_true] at hba ⊢
          by_cases hb : b = i' ∨ b = i
          · simp [hb]
          · simpa [hb] using hba
        · simp only [ha, ite_false] at hba ⊢
          have : b = a := le_antisymm hba hab
          simp [this, ha]⟩
    have huz : tU i j hij ≤ z := fun k => by
      by_cases hki : k = i
      · subst hki; simp [tU, tElem, z, jm1]
      · by_cases hki' : k = i'
        · subst hki'; simp [tU, tElem, z, hki, hi'm]
        · simp [tU, tElem, z, hki, hki']
    have hwz : w ≤ z := fun k => by
      by_cases hki' : k = i'
      · subst hki'; simp [w, tElem, z, him]
      · by_cases hki : k = i
        · subst hki; simp [w, tElem, z, hki', him]
        · simp [w, tElem, z, hki', hki]
    have hsupz : tU i j hij ⊔ w ≤ z := sup_le huz hwz
    apply le_antisymm
    · intro k
      show min ((tU i j hij ⊔ w).1 k) ((tV i' j hi'j).1 k) ≤ (tU i' j hi'j).1 k
      by_cases hki' : k = i'
      · subst hki'
        calc min ((tU i j hij ⊔ w).1 k) ((tV k j hi'j).1 k)
            ≤ (tU i j hij ⊔ w).1 k := min_le_left _ _
          _ ≤ z.1 k := hsupz k
          _ = (tU k j hi'j).1 k := by simp [z, tU, tElem, jm1]
      · calc min ((tU i j hij ⊔ w).1 k) ((tV i' j hi'j).1 k)
            ≤ (tV i' j hi'j).1 k := min_le_right _ _
          _ = (tU i' j hi'j).1 k := by simp [tV, tU, tElem, hki']
    · refine le_inf ?_ (fun k => ?_)
      · intro k
        by_cases hki' : k = i'
        · subst hki'
          have hi_le : i ≤ (tU i j hij ⊔ w).1 k := by
            have := (le_sup_right : w ≤ tU i j hij ⊔ w) k
            simpa [w, tElem] using this
          have hjm1_le : jm1 ≤ (tU i j hij ⊔ w).1 i := by
            have := (le_sup_left : tU i j hij ≤ tU i j hij ⊔ w) i
            simpa [tU, tElem, jm1] using this
          have htam := (mem_Tset_iff.mp (tU i j hij ⊔ w).2).2 k i (le_of_lt hi'i) hi_le
          simpa [tU, tElem, jm1] using le_trans hjm1_le htam
        · simp only [tU, tElem, hki', ite_false]
          exact (mem_Tset_iff.mp (tU i j hij ⊔ w).2).1 k
      · by_cases hki' : k = i'
        · subst hki'
          simp only [tU, tV, tElem, ite_true]
          show j.val - 1 ≤ j.val; omega
        · simp [tU, tV, tElem, hki']
  rwa [hlhs, hrhs] at h1

private noncomputable def conSet {n : ℕ} (θ : LatCon (T n)) (i : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun m : Fin n =>
    i ≤ m ∧ ∀ (j : Fin n) (hij : i < j), j ≤ m → ¬ θ.1 (tU i j hij) (tV i j hij))

private lemma conSet_nonempty {n : ℕ} (θ : LatCon (T n)) (i : Fin n) :
    (conSet θ i).Nonempty := by
  classical
  refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl, fun j hij hji => ?_⟩⟩
  exact absurd hji (not_le_of_gt hij)

private noncomputable def conToD {n : ℕ} (θ : LatCon (T n)) : D n :=
  ⟨fun i => (conSet θ i).max' (conSet_nonempty θ i), by
    classical
    rw [mem_Dset_iff]
    refine ⟨fun i => ?_, fun i₁ i₂ hi12 => ?_⟩
    · exact (Finset.mem_filter.mp (Finset.max'_mem (conSet θ i) (conSet_nonempty θ i))).2.1
    · rcases eq_or_lt_of_le hi12 with rfl | hlt
      · exact le_rfl
      · let m₁ := (conSet θ i₁).max' (conSet_nonempty θ i₁)
        by_cases hmi : i₂ ≤ m₁
        · refine Finset.le_max' (conSet θ i₂) m₁ ?_
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ m₁, hmi, fun j hi2j hjm hcon => ?_⟩
          have hmem1 := (Finset.mem_filter.mp (Finset.max'_mem (conSet θ i₁) (conSet_nonempty θ i₁))).2.2
          exact hmem1 j (lt_trans hlt hi2j) hjm (con_left_ext θ hlt hi2j hcon)
        · have hinf2 : i₂ ≤ (conSet θ i₂).max' (conSet_nonempty θ i₂) :=
            (Finset.mem_filter.mp (Finset.max'_mem (conSet θ i₂) (conSet_nonempty θ i₂))).2.1
          exact le_trans (le_of_not_ge hmi) hinf2⟩

private lemma conToD_spec {n : ℕ} (θ : LatCon (T n))
    {i j : Fin n} (hij : i < j) :
    θ.1 (tU i j hij) (tV i j hij) ↔ (conToD θ).1 i < j := by
  classical
  constructor
  · intro hcon
    by_contra hge
    have hle : j ≤ (conToD θ).1 i := le_of_not_gt hge
    have hmem := (Finset.mem_filter.mp (Finset.max'_mem (conSet θ i) (conSet_nonempty θ i))).2.2
    exact hmem j hij hle hcon
  · intro hlt
    have hltv : ((conToD θ).1 i).val < j.val := hlt
    let m : Fin n := ⟨((conToD θ).1 i).val + 1, by omega⟩
    have hmval : m.val = ((conToD θ).1 i).val + 1 := rfl
    have hm_gt : (conToD θ).1 i < m := by show ((conToD θ).1 i).val < ((conToD θ).1 i).val + 1; omega
    have hm_not : m ∉ conSet θ i := fun hmem =>
      not_le_of_gt hm_gt (Finset.le_max' (conSet θ i) m hmem)
    have him : i ≤ m := le_trans ((mem_Dset_iff.mp (conToD θ).2).1 i) (le_of_lt hm_gt)
    have hex : ∃ (j₀ : Fin n) (hij0 : i < j₀), j₀ ≤ m ∧ θ.1 (tU i j₀ hij0) (tV i j₀ hij0) := by
      by_contra hall
      push Not at hall
      exact hm_not (Finset.mem_filter.mpr ⟨Finset.mem_univ m, him, hall⟩)
    rcases hex with ⟨j₀, hij0, hj0m, hcon0⟩
    have hj0_gt : (conToD θ).1 i < j₀ := by
      by_contra hle
      have hmem := (Finset.mem_filter.mp (Finset.max'_mem (conSet θ i) (conSet_nonempty θ i))).2.2
      exact hmem j₀ hij0 (le_of_not_gt hle) hcon0
    have hj0_eq : j₀ = m := Fin.ext (by
      have h1 : ((conToD θ).1 i).val < j₀.val := hj0_gt
      have h2 : j₀.val ≤ m.val := hj0m
      omega)
    have hmj : m ≤ j := by show m.val ≤ j.val; omega
    rcases eq_or_lt_of_le hmj with heq | hltmj
    · have : j₀ = j := hj0_eq.trans heq
      subst this; exact hcon0
    · have hconm : θ.1 (tU i m (lt_of_le_of_lt ((mem_Dset_iff.mp (conToD θ).2).1 i) hm_gt))
          (tV i m (lt_of_le_of_lt ((mem_Dset_iff.mp (conToD θ).2).1 i) hm_gt)) := by
        subst hj0_eq; exact hcon0
      exact con_right_ext θ _ hltmj hconm

private lemma con_le_theta_conToD {n : ℕ} (θ : LatCon (T n)) :
    θ ≤ thetaCon (conToD θ) := by
  intro f₁ f₂ hf12 i
  let h : T n := f₁ ⊓ f₂
  let f : T n := f₁ ⊔ f₂
  have hhf : θ.1 h f := (latCon_inf_sup_iff θ).mp hf12
  have hle : h ≤ f := inf_le_sup
  have hmin_eq : min (h.1 i) ((conToD θ).1 i) = min (f.1 i) ((conToD θ).1 i) := by
    by_contra hne
    have hlt : min (h.1 i) ((conToD θ).1 i) < min (f.1 i) ((conToD θ).1 i) :=
      lt_of_le_of_ne (min_le_min_right _ (hle i)) hne
    have hlt_g : h.1 i < (conToD θ).1 i := by
      by_contra hge
      have h1 : (conToD θ).1 i ≤ h.1 i := le_of_not_gt hge
      exact hne (by rw [min_eq_right h1, min_eq_right (le_trans h1 (hle i))])
    have hlt_f : h.1 i < f.1 i := by
      rw [min_eq_left (le_of_lt hlt_g)] at hlt
      exact lt_of_lt_of_le hlt (min_le_left (f.1 i) ((conToD θ).1 i))
    have hltfv : (h.1 i).val < (f.1 i).val := hlt_f
    let j : Fin n := ⟨(h.1 i).val + 1, by omega⟩
    have hij : i < j := lt_of_le_of_lt ((mem_Tset_iff.mp h.2).1 i)
      (by show (h.1 i).val < (h.1 i).val + 1; omega)
    have hjf : j ≤ f.1 i := by show (h.1 i).val + 1 ≤ (f.1 i).val; omega
    have hjg : j ≤ (conToD θ).1 i := by
      show (h.1 i).val + 1 ≤ ((conToD θ).1 i).val
      have : (h.1 i).val < ((conToD θ).1 i).val := hlt_g
      omega
    have h1 : h ⊓ tV i j hij = tU i j hij := by
      apply Subtype.ext; funext k
      show min (h.1 k) ((tV i j hij).1 k) = (tU i j hij).1 k
      by_cases hk : k = i
      · subst hk
        simp only [tV, tU, tElem, ite_true]
        have hle_hj : h.1 k ≤ j := by show (h.1 k).val ≤ (h.1 k).val + 1; omega
        rw [min_eq_left hle_hj]
        exact Fin.ext (by show (h.1 k).val = (h.1 k).val + 1 - 1; omega)
      · simp only [tV, tU, tElem, hk, ite_false]
        exact min_eq_right ((mem_Tset_iff.mp h.2).1 k)
    have h2 : f ⊓ tV i j hij = tV i j hij := by
      apply Subtype.ext; funext k
      show min (f.1 k) ((tV i j hij).1 k) = (tV i j hij).1 k
      by_cases hk : k = i
      · subst hk
        simp only [tV, tElem, ite_true]
        exact min_eq_right hjf
      · simp only [tV, tElem, hk, ite_false]
        exact min_eq_right ((mem_Tset_iff.mp f.2).1 k)
    have hcon : θ.1 (tU i j hij) (tV i j hij) := by
      have := θ.2.2.1 h f (tV i j hij) (tV i j hij) hhf (θ.2.1.1 (tV i j hij))
      rwa [h1, h2] at this
    exact not_le_of_gt ((conToD_spec θ hij).mp hcon) hjg
  have h1 : min (h.1 i) ((conToD θ).1 i) ≤ min (f₁.1 i) ((conToD θ).1 i) :=
    min_le_min_right _ ((inf_le_left : h ≤ f₁) i)
  have h2 : min (f₁.1 i) ((conToD θ).1 i) ≤ min (f.1 i) ((conToD θ).1 i) :=
    min_le_min_right _ ((le_sup_left : f₁ ≤ f) i)
  have h3 : min (h.1 i) ((conToD θ).1 i) ≤ min (f₂.1 i) ((conToD θ).1 i) :=
    min_le_min_right _ ((inf_le_right : h ≤ f₂) i)
  have h4 : min (f₂.1 i) ((conToD θ).1 i) ≤ min (f.1 i) ((conToD θ).1 i) :=
    min_le_min_right _ ((le_sup_right : f₂ ≤ f) i)
  have eq1 : min (f₁.1 i) ((conToD θ).1 i) = min (h.1 i) ((conToD θ).1 i) :=
    le_antisymm (hmin_eq ▸ h2) h1
  have eq2 : min (f₂.1 i) ((conToD θ).1 i) = min (h.1 i) ((conToD θ).1 i) :=
    le_antisymm (hmin_eq ▸ h4) h3
  exact eq1.trans eq2.symm

private lemma theta_conToD_le_con {n : ℕ} (θ : LatCon (T n)) :
    thetaCon (conToD θ) ≤ θ := by
  have hle_case : ∀ d : ℕ, ∀ h f : T n, h ≤ f → (thetaCon (conToD θ)).1 h f →
      (∑ k : Fin n, ((f.1 k).val - (h.1 k).val)) = d → θ.1 h f := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro h f hhf hth hd
      by_cases heq : h = f
      · subst heq; exact θ.2.1.1 h
      · have hex : ∃ i : Fin n, h.1 i < f.1 i := by
          by_contra hall
          push Not at hall
          exact heq (Subtype.ext (funext fun i => le_antisymm (hhf i) (hall i)))
        rcases hex with ⟨i, hilt⟩
        have hiltv : (h.1 i).val < (f.1 i).val := hilt
        let j : Fin n := ⟨(h.1 i).val + 1, by omega⟩
        have hjval : j.val = (h.1 i).val + 1 := rfl
        have hij : i < j := lt_of_le_of_lt ((mem_Tset_iff.mp h.2).1 i)
          (by show (h.1 i).val < (h.1 i).val + 1; omega)
        have hgj : (conToD θ).1 i < j := by
          have hi := hth i
          by_contra hge
          have hltg : h.1 i < (conToD θ).1 i := by
            show (h.1 i).val < ((conToD θ).1 i).val
            have : j.val ≤ ((conToD θ).1 i).val := le_of_not_gt hge
            omega
          rw [min_eq_left (le_of_lt hltg)] at hi
          have : h.1 i < min (f.1 i) ((conToD θ).1 i) := lt_min hilt hltg
          exact ne_of_lt this hi
        have hconuv : θ.1 (tU i j hij) (tV i j hij) := (conToD_spec θ hij).mpr hgj
        have huh : tU i j hij ≤ h := fun k => by
          by_cases hk : k = i
          · subst hk
            simp only [tU, tElem, ite_true]
            show (h.1 k).val + 1 - 1 ≤ (h.1 k).val; omega
          · simp only [tU, tElem, hk, ite_false]
            exact (mem_Tset_iff.mp h.2).1 k
        have hvf : tV i j hij ≤ f := fun k => by
          by_cases hk : k = i
          · subst hk
            simp only [tV, tElem, ite_true]
            show (h.1 k).val + 1 ≤ (f.1 k).val; omega
          · simp only [tV, tElem, hk, ite_false]
            exact (mem_Tset_iff.mp f.2).1 k
        let h' : T n := h ⊔ tV i j hij
        have hh'f : h' ≤ f := sup_le hhf hvf
        have hcon_hh' : θ.1 h h' := by
          have := θ.2.2.2 h h (tU i j hij) (tV i j hij) (θ.2.1.1 h) hconuv
          rwa [sup_eq_left.mpr huh] at this
        have hth_h'f : (thetaCon (conToD θ)).1 h' f :=
          (thetaCon (conToD θ)).2.1.3
            ((thetaCon (conToD θ)).2.1.2 (con_le_theta_conToD θ _ _ hcon_hh')) hth
        have hdist_lt : (∑ k : Fin n, ((f.1 k).val - (h'.1 k).val)) < d := by
          rw [← hd]
          refine Finset.sum_lt_sum (fun k _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
          · have hk : (h.1 k).val ≤ (h'.1 k).val := (le_sup_left : h ≤ h') k
            omega
          · have h1 : j.val ≤ (h'.1 i).val := by
              have hle' : (tV i j hij).1 i ≤ h'.1 i := (le_sup_right : tV i j hij ≤ h') i
              have hj_eq : (tV i j hij).1 i = j := by simp [tV, tElem]
              rw [hj_eq] at hle'
              exact hle'
            have h2 : (h'.1 i).val ≤ (f.1 i).val := hh'f i
            change (f.1 i).val - (h'.1 i).val < (f.1 i).val - (h.1 i).val
            omega
        exact θ.2.1.3 hcon_hh' (ih _ hdist_lt h' f hh'f hth_h'f rfl)
  intro f₁ f₂ hth
  have h1 : (thetaCon (conToD θ)).1 (f₁ ⊓ f₂) f₁ := by
    have := (thetaCon (conToD θ)).2.2.1 f₁ f₁ f₂ f₁ ((thetaCon (conToD θ)).2.1.1 f₁)
      ((thetaCon (conToD θ)).2.1.2 hth)
    simpa [inf_idem] using this
  have h2 : (thetaCon (conToD θ)).1 (f₁ ⊓ f₂) f₂ := by
    have := (thetaCon (conToD θ)).2.2.1 f₁ f₂ f₂ f₂ hth ((thetaCon (conToD θ)).2.1.1 f₂)
    simpa [inf_idem] using this
  have hθ1 := hle_case _ (f₁ ⊓ f₂) f₁ inf_le_left h1 rfl
  have hθ2 := hle_case _ (f₁ ⊓ f₂) f₂ inf_le_right h2 rfl
  exact θ.2.1.3 (θ.2.1.2 hθ1) hθ2

private lemma thetaCon_conToD {n : ℕ} (θ : LatCon (T n)) :
    thetaCon (conToD θ) = θ :=
  le_antisymm (theta_conToD_le_con θ) (con_le_theta_conToD θ)

private lemma conToD_thetaCon {n : ℕ} (g : D n) : conToD (thetaCon g) = g := by
  classical
  apply Subtype.ext; funext i
  apply le_antisymm
  · have hmem := Finset.mem_filter.mp
      (Finset.max'_mem (conSet (thetaCon g) i) (conSet_nonempty (thetaCon g) i))
    by_contra hgt
    have hlt : g.1 i < (conToD (thetaCon g)).1 i := lt_of_not_ge hgt
    have hi_lt : i < (conToD (thetaCon g)).1 i :=
      lt_of_le_of_lt ((mem_Dset_iff.mp g.2).1 i) hlt
    exact hmem.2.2 ((conToD (thetaCon g)).1 i) hi_lt le_rfl ((thetaCon_u_v_iff g hi_lt).mpr hlt)
  · refine Finset.le_max' (conSet (thetaCon g) i) (g.1 i) ?_
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_Dset_iff.mp g.2).1 i,
      fun j hij hle hcon => ?_⟩
    exact not_le_of_gt ((thetaCon_u_v_iff g hij).mp hcon) hle

private lemma thetaCon_le_iff {n : ℕ} (g₁ g₂ : D n) :
    thetaCon g₂ ≤ thetaCon g₁ ↔ g₁ ≤ g₂ := by
  constructor
  · intro h i
    by_contra hgt
    have hlt : g₂.1 i < g₁.1 i := lt_of_not_ge hgt
    have hi : i < g₁.1 i := lt_of_le_of_lt ((mem_Dset_iff.mp g₂.2).1 i) hlt
    have h2 : (thetaCon g₂).1 (tU i (g₁.1 i) hi) (tV i (g₁.1 i) hi) :=
      (thetaCon_u_v_iff g₂ hi).mpr hlt
    have h1 : (thetaCon g₁).1 (tU i (g₁.1 i) hi) (tV i (g₁.1 i) hi) := h _ _ h2
    exact lt_irrefl _ ((thetaCon_u_v_iff g₁ hi).mp h1)
  · intro hle f₁ f₂ hf i
    calc min (f₁.1 i) (g₁.1 i)
        = min (f₁.1 i) (min (g₂.1 i) (g₁.1 i)) := by rw [min_eq_right (hle i)]
      _ = min (min (f₁.1 i) (g₂.1 i)) (g₁.1 i) := (min_assoc _ _ _).symm
      _ = min (min (f₂.1 i) (g₂.1 i)) (g₁.1 i) := by rw [hf i]
      _ = min (f₂.1 i) (min (g₂.1 i) (g₁.1 i)) := min_assoc _ _ _
      _ = min (f₂.1 i) (g₁.1 i) := by rw [min_eq_right (hle i)]

private noncomputable def latConDualIsoD (n : ℕ) :
    OrderDual (LatCon (T n)) ≃o D n where
  toFun d := conToD (OrderDual.ofDual d)
  invFun g := OrderDual.toDual (thetaCon g)
  left_inv d := by
    change OrderDual.toDual (thetaCon (conToD (OrderDual.ofDual d))) = d
    rw [thetaCon_conToD]
    rfl
  right_inv g := conToD_thetaCon g
  map_rel_iff' := by
    intro d₁ d₂
    change conToD (OrderDual.ofDual d₁) ≤ conToD (OrderDual.ofDual d₂) ↔
      OrderDual.ofDual d₂ ≤ OrderDual.ofDual d₁
    rw [← thetaCon_le_iff, thetaCon_conToD, thetaCon_conToD]

/-- First-order invariant distinguishing `OrderDual (D 3)` from `D 3`: existence of a unique atom
sitting below every non-bottom element. -/
private def HasUniqueMinAboveBot (α : Type) [PartialOrder α] : Prop :=
  ∃ b a : α, (∀ x, b ≤ x) ∧ b < a ∧ ∀ x, b < x → a ≤ x

private lemma hasUniqueMinAboveBot_of_iso {α β : Type} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) (h : HasUniqueMinAboveBot α) : HasUniqueMinAboveBot β := by
  rcases h with ⟨b, a, hb, hba, hmin⟩
  refine ⟨e b, e a, fun y => ?_, e.lt_iff_lt.mpr hba, fun y hy => ?_⟩
  · simpa using e.le_iff_le.mpr (hb (e.symm y))
  · have hlt : b < e.symm y := by
      rw [← e.lt_iff_lt, e.apply_symm_apply]
      exact hy
    have hle := hmin (e.symm y) hlt
    simpa using e.le_iff_le.mpr hle

private lemma D3_dual_hasUniqueMinAboveBot : HasUniqueMinAboveBot (OrderDual (D 3)) := by
  let top3 : D 3 := ⟨fun _ => 2, by decide⟩
  let mid3 : D 3 := ⟨fun i => if i = 0 then 1 else 2, by decide⟩
  refine ⟨OrderDual.toDual top3, OrderDual.toDual mid3, fun x => ?_, ?_, fun x hx => ?_⟩
  · show (OrderDual.ofDual x).1 ≤ top3.1
    intro i; exact Fin.le_last _
  · show mid3 < top3
    refine lt_of_le_of_ne (fun i => Fin.le_last _) ?_
    intro heq
    have := congrArg (fun f : D 3 => (f.1 0).val) heq
    simp [mid3, top3] at this
  · show (OrderDual.ofDual x).1 ≤ mid3.1
    have hne : OrderDual.ofDual x ≠ top3 := ne_of_lt hx
    intro i
    fin_cases i
    · change (OrderDual.ofDual x).1 0 ≤ (1 : Fin 3)
      by_contra hgt
      have hx0 : (OrderDual.ofDual x).1 0 = 2 := by
        have : 1 < ((OrderDual.ofDual x).1 0).val := lt_of_not_ge hgt
        exact Fin.ext (by omega)
      have hmono := (mem_Dset_iff.mp (OrderDual.ofDual x).2).2
      apply hne
      apply Subtype.ext; funext j
      have hle : (2 : Fin 3) ≤ (OrderDual.ofDual x).1 j := by
        rw [← hx0]; exact hmono (Fin.zero_le j)
      exact le_antisymm (Fin.le_last _) hle
    · exact Fin.le_last _
    · exact Fin.le_last _

private lemma D3_not_hasUniqueMinAboveBot : ¬ HasUniqueMinAboveBot (D 3) := by
  rintro ⟨b, a, hb, hba, hmin⟩
  let bot3 : D 3 := ⟨fun i => i, by decide⟩
  let x1 : D 3 := ⟨fun i => if i = 0 then 0 else 2, by decide⟩
  let x2 : D 3 := ⟨fun i => if i = 2 then 2 else 1, by decide⟩
  have hb_eq : b = bot3 := le_antisymm (hb bot3) (fun i => (mem_Dset_iff.mp b.2).1 i)
  subst hb_eq
  have hbx1 : bot3 < x1 := lt_of_le_of_ne (fun i => (mem_Dset_iff.mp x1.2).1 i) (by
    intro heq; have := congrArg (fun f : D 3 => (f.1 1).val) heq; simp [bot3, x1] at this)
  have hbx2 : bot3 < x2 := lt_of_le_of_ne (fun i => (mem_Dset_iff.mp x2.2).1 i) (by
    intro heq; have := congrArg (fun f : D 3 => (f.1 0).val) heq; simp [bot3, x2] at this)
  have hax1 : a ≤ x1 := hmin x1 hbx1
  have hax2 : a ≤ x2 := hmin x2 hbx2
  have habot : a ≤ bot3 := fun i => by
    fin_cases i
    · exact hax1 0
    · exact hax2 1
    · exact Fin.le_last _
  exact not_le_of_gt hba habot

private lemma T3_not_iso_D3 : ¬ Nonempty (LatCon (T 3) ≃o D 3) := by
  rintro ⟨e⟩
  let eDual : OrderDual (D 3) ≃o LatCon (T 3) :=
    (latConDualIsoD 3).symm.dual.trans (OrderIso.refl _)
  exact D3_not_hasUniqueMinAboveBot
    (hasUniqueMinAboveBot_of_iso (eDual.trans e) D3_dual_hasUniqueMinAboveBot)

end TamariCongruences

/-! ## Section 5: Catalan Counts, Factorial Count, Product Iso, and Closure Operators -/

section EnumerationAndStructure

private def dFixSet {n : ℕ} (f : D (n + 1)) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun j : Fin (n + 1) => f.1 j = j)

private lemma dFixSet_nonempty {n : ℕ} (f : D (n + 1)) : (dFixSet f).Nonempty :=
  ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    le_antisymm (Fin.le_last _) ((mem_Dset_iff.mp f.2).1 (Fin.last n))⟩⟩

private def dFirstFix {n : ℕ} (f : D (n + 1)) : Fin (n + 1) :=
  (dFixSet f).min' (dFixSet_nonempty f)

private lemma dFirstFix_eq {n : ℕ} (f : D (n + 1)) : f.1 (dFirstFix f) = dFirstFix f :=
  (Finset.mem_filter.mp (Finset.min'_mem (dFixSet f) (dFixSet_nonempty f))).2

private lemma dFirstFix_le {n : ℕ} (f : D (n + 1)) {j : Fin (n + 1)} (hj : f.1 j = j) :
    dFirstFix f ≤ j :=
  Finset.min'_le (dFixSet f) j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)

private lemma dFirstFix_lt {n : ℕ} (f : D (n + 1)) {i : Fin (n + 1)} (hi : i < dFirstFix f) :
    i < f.1 i :=
  lt_of_le_of_ne ((mem_Dset_iff.mp f.2).1 i) (fun heq =>
    not_le_of_gt hi (dFirstFix_le f heq.symm))

private def dSplit {n : ℕ} (f : D (n + 1)) : Σ k : Fin (n + 1), D k.val × D (n - k.val) :=
  let k : Fin (n + 1) := dFirstFix f
  let g : D k.val :=
    ⟨fun i => ⟨(f.1 ⟨i.val, by omega⟩).val - 1, by
        have hle : f.1 ⟨i.val, by omega⟩ ≤ f.1 k :=
          (mem_Dset_iff.mp f.2).2 (by show i.val ≤ k.val; omega)
        rw [dFirstFix_eq f] at hle
        have hlt := dFirstFix_lt f (i := ⟨i.val, by omega⟩) (by show i.val < k.val; exact i.isLt)
        have h1 : i.val < (f.1 ⟨i.val, by omega⟩).val := hlt
        have h2 : (f.1 ⟨i.val, by omega⟩).val ≤ k.val := hle
        omega⟩, by
      rw [mem_Dset_iff]
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · have hlt := dFirstFix_lt f (i := ⟨i.val, by omega⟩) (by show i.val < k.val; exact i.isLt)
        have : i.val < (f.1 ⟨i.val, by omega⟩).val := hlt
        show i.val ≤ (f.1 ⟨i.val, by omega⟩).val - 1; omega
      · have hm : (f.1 ⟨i.val, by omega⟩).val ≤ (f.1 ⟨j.val, by omega⟩).val :=
          (mem_Dset_iff.mp f.2).2 hij
        show (f.1 ⟨i.val, by omega⟩).val - 1 ≤ (f.1 ⟨j.val, by omega⟩).val - 1; omega⟩
  let h : D (n - k.val) :=
    ⟨fun j => ⟨(f.1 ⟨k.val + 1 + j.val, by have := j.isLt; omega⟩).val - (k.val + 1), by
        have hj := j.isLt
        have hbd := (f.1 ⟨k.val + 1 + j.val, by omega⟩).isLt
        omega⟩, by
      rw [mem_Dset_iff]
      refine ⟨fun j => ?_, fun i j hij => ?_⟩
      · have hj := j.isLt
        have hinf : k.val + 1 + j.val ≤ (f.1 ⟨k.val + 1 + j.val, by omega⟩).val :=
          (mem_Dset_iff.mp f.2).1 ⟨k.val + 1 + j.val, by omega⟩
        show j.val ≤ (f.1 ⟨k.val + 1 + j.val, by omega⟩).val - (k.val + 1); omega
      · have hi := i.isLt; have hj := j.isLt
        have hm : (f.1 ⟨k.val + 1 + i.val, by omega⟩).val ≤
            (f.1 ⟨k.val + 1 + j.val, by omega⟩).val :=
          (mem_Dset_iff.mp f.2).2 (by show k.val + 1 + i.val ≤ k.val + 1 + j.val; omega)
        show (f.1 ⟨k.val + 1 + i.val, by omega⟩).val - (k.val + 1) ≤
          (f.1 ⟨k.val + 1 + j.val, by omega⟩).val - (k.val + 1); omega⟩
  ⟨k, g, h⟩

private def dJoin {n : ℕ} (p : Σ k : Fin (n + 1), D k.val × D (n - k.val)) : D (n + 1) :=
  let k := p.1
  let g := p.2.1
  let h := p.2.2
  ⟨fun i =>
    if hi : i.val < k.val then
      ⟨(g.1 ⟨i.val, hi⟩).val + 1, by omega⟩
    else if he : i.val = k.val then
      k
    else
      ⟨(h.1 ⟨i.val - (k.val + 1), by omega⟩).val + (k.val + 1), by omega⟩, by
    rw [mem_Dset_iff]
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · split_ifs with hi he
      · have hg : i.val ≤ (g.1 ⟨i.val, hi⟩).val := (mem_Dset_iff.mp g.2).1 ⟨i.val, hi⟩
        show i.val ≤ (g.1 ⟨i.val, hi⟩).val + 1; omega
      · show i.val ≤ k.val; omega
      · have hh : i.val - (k.val + 1) ≤ (h.1 ⟨i.val - (k.val + 1), by omega⟩).val :=
          (mem_Dset_iff.mp h.2).1 ⟨i.val - (k.val + 1), by omega⟩
        show i.val ≤ (h.1 ⟨i.val - (k.val + 1), by omega⟩).val + (k.val + 1); omega
    · dsimp only
      have hijv : i.val ≤ j.val := hij
      by_cases hi : i.val < k.val
      · rw [dif_pos hi]
        by_cases hj : j.val < k.val
        · rw [dif_pos hj]
          have hm : (g.1 ⟨i.val, hi⟩).val ≤ (g.1 ⟨j.val, hj⟩).val :=
            (mem_Dset_iff.mp g.2).2 hij
          show (g.1 ⟨i.val, hi⟩).val + 1 ≤ (g.1 ⟨j.val, hj⟩).val + 1; omega
        · rw [dif_neg hj]
          by_cases hej : j.val = k.val
          · rw [dif_pos hej]
            have hbd := (g.1 ⟨i.val, hi⟩).isLt
            show (g.1 ⟨i.val, hi⟩).val + 1 ≤ k.val; omega
          · rw [dif_neg hej]
            have hbd := (g.1 ⟨i.val, hi⟩).isLt
            show (g.1 ⟨i.val, hi⟩).val + 1 ≤
              (h.1 ⟨j.val - (k.val + 1), by omega⟩).val + (k.val + 1); omega
      · rw [dif_neg hi]
        by_cases hei : i.val = k.val
        · rw [dif_pos hei]
          have hj1 : ¬ (j.val < k.val) := by omega
          rw [dif_neg hj1]
          by_cases hej : j.val = k.val
          · rw [dif_pos hej]
          · rw [dif_neg hej]
            show k.val ≤ (h.1 ⟨j.val - (k.val + 1), by omega⟩).val + (k.val + 1); omega
        · rw [dif_neg hei]
          have hj1 : ¬ (j.val < k.val) := by omega
          have hj2 : ¬ (j.val = k.val) := by omega
          rw [dif_neg hj1, dif_neg hj2]
          have hm : (h.1 ⟨i.val - (k.val + 1), by omega⟩).val ≤
              (h.1 ⟨j.val - (k.val + 1), by omega⟩).val :=
            (mem_Dset_iff.mp h.2).2 (by
              show i.val - (k.val + 1) ≤ j.val - (k.val + 1); omega)
          show (h.1 ⟨i.val - (k.val + 1), by omega⟩).val + (k.val + 1) ≤
            (h.1 ⟨j.val - (k.val + 1), by omega⟩).val + (k.val + 1); omega⟩

private lemma sigma_prod_ext {α : Type} {P Q : α → Type} {u v : Σ c, P c × Q c}
    (hab : u.1 = v.1) (h1 : hab ▸ u.2.1 = v.2.1) (h2 : hab ▸ u.2.2 = v.2.2) :
    u = v := by
  rcases u with ⟨a, x1, x2⟩
  rcases v with ⟨b, y1, y2⟩
  dsimp only at hab h1 h2
  subst hab; subst h1; subst h2; rfl

private lemma D_eqRec_val_fst {n : ℕ} {k₁ k₂ : Fin (n + 1)} (h : k₁ = k₂)
    (x : D k₁.val) (i : Fin k₂.val) :
    ((h ▸ x : D k₂.val).1 i).val = (x.1 ⟨i.val, h ▸ i.isLt⟩).val := by
  subst h; rfl

private lemma D_eqRec_val_snd {n : ℕ} {k₁ k₂ : Fin (n + 1)} (h : k₁ = k₂)
    (x : D (n - k₁.val)) (j : Fin (n - k₂.val)) :
    ((h ▸ x : D (n - k₂.val)).1 j).val = (x.1 ⟨j.val, h ▸ j.isLt⟩).val := by
  subst h; rfl

private lemma T_eqRec_val_fst {n : ℕ} {k₁ k₂ : Fin (n + 1)} (h : k₁ = k₂)
    (x : T k₁.val) (i : Fin k₂.val) :
    ((h ▸ x : T k₂.val).1 i).val = (x.1 ⟨i.val, h ▸ i.isLt⟩).val := by
  subst h; rfl

private lemma T_eqRec_val_snd {n : ℕ} {k₁ k₂ : Fin (n + 1)} (h : k₁ = k₂)
    (x : T (n - k₁.val)) (j : Fin (n - k₂.val)) :
    ((h ▸ x : T (n - k₂.val)).1 j).val = (x.1 ⟨j.val, h ▸ j.isLt⟩).val := by
  subst h; rfl

private def dEquiv (n : ℕ) : D (n + 1) ≃ Σ k : Fin (n + 1), D k.val × D (n - k.val) where
  toFun := dSplit
  invFun := dJoin
  left_inv f := by
    apply Subtype.ext; funext i
    dsimp only [dJoin, dSplit]
    split_ifs with hi he
    · apply Fin.ext
      have hlt : i.val < (f.1 i).val := dFirstFix_lt f hi
      change (f.1 i).val - 1 + 1 = (f.1 i).val
      omega
    · have hi_eq : i = dFirstFix f := Fin.ext he
      rw [hi_eq]
      exact (dFirstFix_eq f).symm
    · apply Fin.ext
      have hi_lt := i.isLt
      have hidx : (⟨(dFirstFix f).val + 1 + (i.val - ((dFirstFix f).val + 1)), by omega⟩ :
          Fin (n + 1)) = i := Fin.ext (by dsimp; omega)
      have hinf : i.val ≤ (f.1 i).val := (mem_Dset_iff.mp f.2).1 i
      change (f.1 ⟨(dFirstFix f).val + 1 + (i.val - ((dFirstFix f).val + 1)), by omega⟩).val -
          ((dFirstFix f).val + 1) + ((dFirstFix f).val + 1) = (f.1 i).val
      rw [hidx]; omega
  right_inv p := by
    rcases p with ⟨k, g, h⟩
    have hk_eq : (dSplit (dJoin ⟨k, g, h⟩)).1 = k := by
      dsimp only [dSplit]
      apply le_antisymm
      · refine dFirstFix_le _ ?_
        dsimp only [dJoin]
        have hlt : ¬ (k.val < k.val) := lt_irrefl _
        rw [dif_neg hlt, dif_pos rfl]
      · refine Finset.le_min' (dFixSet (dJoin ⟨k, g, h⟩)) (dFixSet_nonempty _) k fun j hj => ?_
        have hfj := (Finset.mem_filter.mp hj).2
        by_contra hlt
        have hjk : j.val < k.val := lt_of_not_ge hlt
        dsimp only [dJoin] at hfj
        rw [dif_pos hjk] at hfj
        have hg : j.val ≤ (g.1 ⟨j.val, hjk⟩).val := (mem_Dset_iff.mp g.2).1 ⟨j.val, hjk⟩
        have := congrArg Fin.val hfj
        dsimp at this
        omega
    refine sigma_prod_ext hk_eq ?_ ?_
    · apply Subtype.ext; funext i
      apply Fin.ext
      rw [D_eqRec_val_fst hk_eq]
      dsimp only [dSplit, dJoin]
      have hi : i.val < k.val := i.isLt
      rw [dif_pos hi]
      change (g.1 i).val + 1 - 1 = (g.1 i).val
      omega
    · apply Subtype.ext; funext j
      apply Fin.ext
      rw [D_eqRec_val_snd hk_eq]
      dsimp only [dSplit]
      have hj : j.val < n - k.val := j.isLt
      have hk0 : (dFirstFix (dJoin ⟨k, g, h⟩)).val = k.val := congrArg Fin.val hk_eq
      have hidx : (⟨(dFirstFix (dJoin ⟨k, g, h⟩)).val + 1 + j.val, by omega⟩ : Fin (n + 1)) =
          ⟨k.val + 1 + j.val, by omega⟩ := Fin.ext (by dsimp; omega)
      change ((dJoin ⟨k, g, h⟩).1 ⟨(dFirstFix (dJoin ⟨k, g, h⟩)).val + 1 + j.val, by omega⟩).val -
          ((dFirstFix (dJoin ⟨k, g, h⟩)).val + 1) = (h.1 j).val
      rw [hidx, hk0]
      dsimp only [dJoin]
      have h1 : ¬ (k.val + 1 + j.val < k.val) := by omega
      have h2 : ¬ (k.val + 1 + j.val = k.val) := by omega
      rw [dif_neg h1, dif_neg h2]
      have hj_eq : (⟨k.val + 1 + j.val - (k.val + 1), by omega⟩ :
          Fin (n - k.val)) = j := Fin.ext (by dsimp; omega)
      change (h.1 ⟨k.val + 1 + j.val - (k.val + 1), by omega⟩).val +
        (k.val + 1) - (k.val + 1) = (h.1 j).val
      rw [hj_eq]; omega

private def tSplit {n : ℕ} (f : T (n + 1)) : Σ k : Fin (n + 1), T k.val × T (n - k.val) :=
  let k : Fin (n + 1) := f.1 0
  let g : T k.val :=
    ⟨fun i => ⟨(f.1 ⟨i.val + 1, by omega⟩).val - 1, by
        have htam : (f.1 ⟨i.val + 1, by omega⟩).val ≤ k.val :=
          (mem_Tset_iff.mp f.2).2 0 ⟨i.val + 1, by omega⟩
            (Nat.zero_le _) (by show i.val + 1 ≤ k.val; omega)
        have hinf : i.val + 1 ≤ (f.1 ⟨i.val + 1, by omega⟩).val :=
          (mem_Tset_iff.mp f.2).1 ⟨i.val + 1, by omega⟩
        omega⟩, by
      rw [mem_Tset_iff]
      refine ⟨fun i => ?_, fun i j hij hji => ?_⟩
      · have hinf : i.val + 1 ≤ (f.1 ⟨i.val + 1, by omega⟩).val :=
          (mem_Tset_iff.mp f.2).1 ⟨i.val + 1, by omega⟩
        show i.val ≤ (f.1 ⟨i.val + 1, by omega⟩).val - 1; omega
      · have hinf : i.val + 1 ≤ (f.1 ⟨i.val + 1, by omega⟩).val :=
          (mem_Tset_iff.mp f.2).1 ⟨i.val + 1, by omega⟩
        have hji' : j.val ≤ (f.1 ⟨i.val + 1, by omega⟩).val - 1 := hji
        have htam := (mem_Tset_iff.mp f.2).2 ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
          (by show i.val + 1 ≤ j.val + 1; exact Nat.add_le_add_right hij 1)
          (by show j.val + 1 ≤ (f.1 ⟨i.val + 1, by omega⟩).val; omega)
        have htamv : (f.1 ⟨j.val + 1, by omega⟩).val ≤ (f.1 ⟨i.val + 1, by omega⟩).val := htam
        show (f.1 ⟨j.val + 1, by omega⟩).val - 1 ≤ (f.1 ⟨i.val + 1, by omega⟩).val - 1; omega⟩
  let h : T (n - k.val) :=
    ⟨fun j => ⟨(f.1 ⟨k.val + 1 + j.val, by have := j.isLt; omega⟩).val - (k.val + 1), by
        have hj := j.isLt
        have hbd := (f.1 ⟨k.val + 1 + j.val, by omega⟩).isLt
        omega⟩, by
      rw [mem_Tset_iff]
      refine ⟨fun j => ?_, fun i j hij hji => ?_⟩
      · have hj := j.isLt
        have hinf : k.val + 1 + j.val ≤ (f.1 ⟨k.val + 1 + j.val, by omega⟩).val :=
          (mem_Tset_iff.mp f.2).1 ⟨k.val + 1 + j.val, by omega⟩
        show j.val ≤ (f.1 ⟨k.val + 1 + j.val, by omega⟩).val - (k.val + 1); omega
      · have hi := i.isLt; have hj := j.isLt
        have hinf : k.val + 1 + i.val ≤ (f.1 ⟨k.val + 1 + i.val, by omega⟩).val :=
          (mem_Tset_iff.mp f.2).1 ⟨k.val + 1 + i.val, by omega⟩
        have hji' : j.val ≤ (f.1 ⟨k.val + 1 + i.val, by omega⟩).val - (k.val + 1) := hji
        have htam := (mem_Tset_iff.mp f.2).2 ⟨k.val + 1 + i.val, by omega⟩
          ⟨k.val + 1 + j.val, by omega⟩
          (by show k.val + 1 + i.val ≤ k.val + 1 + j.val; omega)
          (by show k.val + 1 + j.val ≤ (f.1 ⟨k.val + 1 + i.val, by omega⟩).val; omega)
        have htamv : (f.1 ⟨k.val + 1 + j.val, by omega⟩).val ≤
            (f.1 ⟨k.val + 1 + i.val, by omega⟩).val := htam
        show (f.1 ⟨k.val + 1 + j.val, by omega⟩).val - (k.val + 1) ≤
          (f.1 ⟨k.val + 1 + i.val, by omega⟩).val - (k.val + 1); omega⟩
  ⟨k, g, h⟩

private def tJoin {n : ℕ} (p : Σ k : Fin (n + 1), T k.val × T (n - k.val)) : T (n + 1) :=
  let k := p.1
  let g := p.2.1
  let h := p.2.2
  ⟨fun i =>
    if h0 : i.val = 0 then
      k
    else if hi : i.val ≤ k.val then
      ⟨(g.1 ⟨i.val - 1, by omega⟩).val + 1, by omega⟩
    else
      ⟨(h.1 ⟨i.val - (k.val + 1), by omega⟩).val + (k.val + 1), by omega⟩, by
    rw [mem_Tset_iff]
    refine ⟨fun i => ?_, fun a b hab hba => ?_⟩
    · split_ifs with h0 hi
      · show i.val ≤ k.val; omega
      · have hg : i.val - 1 ≤ (g.1 ⟨i.val - 1, by omega⟩).val :=
          (mem_Tset_iff.mp g.2).1 ⟨i.val - 1, by omega⟩
        show i.val ≤ (g.1 ⟨i.val - 1, by omega⟩).val + 1; omega
      · have hh : i.val - (k.val + 1) ≤ (h.1 ⟨i.val - (k.val + 1), by omega⟩).val :=
          (mem_Tset_iff.mp h.2).1 ⟨i.val - (k.val + 1), by omega⟩
        show i.val ≤ (h.1 ⟨i.val - (k.val + 1), by omega⟩).val + (k.val + 1); omega
    · have habv : a.val ≤ b.val := hab
      by_cases ha0 : a.val = 0
      · simp only [ha0, dite_true] at hba ⊢
        have hbk' : b.val ≤ k.val := hba
        by_cases hb0 : b.val = 0
        · simp only [hb0, dite_true]; exact le_rfl
        · simp only [hb0, hbk', dite_false, dite_true]
          have hbd := (g.1 ⟨b.val - 1, by omega⟩).isLt
          show (g.1 ⟨b.val - 1, by omega⟩).val + 1 ≤ k.val; omega
      · by_cases hak : a.val ≤ k.val
        · simp only [ha0, hak, dite_false, dite_true] at hba ⊢
          have hbd := (g.1 ⟨a.val - 1, by omega⟩).isLt
          have hba' : b.val ≤ (g.1 ⟨a.val - 1, by omega⟩).val + 1 := hba
          have hb0 : ¬ (b.val = 0) := by omega
          have hbk : b.val ≤ k.val := by omega
          simp only [hb0, hbk, dite_false, dite_true]
          have htam := (mem_Tset_iff.mp g.2).2 ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩
            (by show a.val - 1 ≤ b.val - 1; omega)
            (by show b.val - 1 ≤ (g.1 ⟨a.val - 1, by omega⟩).val; omega)
          have htamv : (g.1 ⟨b.val - 1, by omega⟩).val ≤ (g.1 ⟨a.val - 1, by omega⟩).val := htam
          show (g.1 ⟨b.val - 1, by omega⟩).val + 1 ≤ (g.1 ⟨a.val - 1, by omega⟩).val + 1; omega
        · simp only [ha0, hak, dite_false] at hba ⊢
          have hb0 : ¬ (b.val = 0) := by omega
          have hbk : ¬ (b.val ≤ k.val) := by omega
          simp only [hb0, hbk, dite_false]
          have hba' : b.val ≤ (h.1 ⟨a.val - (k.val + 1), by omega⟩).val + (k.val + 1) := hba
          have htam := (mem_Tset_iff.mp h.2).2 ⟨a.val - (k.val + 1), by omega⟩
            ⟨b.val - (k.val + 1), by omega⟩
            (by show a.val - (k.val + 1) ≤ b.val - (k.val + 1); omega)
            (by show b.val - (k.val + 1) ≤ (h.1 ⟨a.val - (k.val + 1), by omega⟩).val; omega)
          have htamv : (h.1 ⟨b.val - (k.val + 1), by omega⟩).val ≤
              (h.1 ⟨a.val - (k.val + 1), by omega⟩).val := htam
          show (h.1 ⟨b.val - (k.val + 1), by omega⟩).val + (k.val + 1) ≤
            (h.1 ⟨a.val - (k.val + 1), by omega⟩).val + (k.val + 1); omega⟩

private def tEquiv (n : ℕ) : T (n + 1) ≃ Σ k : Fin (n + 1), T k.val × T (n - k.val) where
  toFun := tSplit
  invFun := tJoin
  left_inv f := by
    apply Subtype.ext; funext i
    dsimp only [tJoin, tSplit]
    split_ifs with h0 hi
    · have : i = 0 := Fin.ext h0
      rw [this]
    · apply Fin.ext
      have hi_lt := i.isLt
      have hidx : (⟨i.val - 1 + 1, by omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp; omega)
      have hinf : i.val ≤ (f.1 i).val := (mem_Tset_iff.mp f.2).1 i
      change (f.1 ⟨i.val - 1 + 1, by omega⟩).val - 1 + 1 = (f.1 i).val
      rw [hidx]; omega
    · apply Fin.ext
      have hi_lt := i.isLt
      have hidx : (⟨(f.1 0).val + 1 + (i.val - ((f.1 0).val + 1)), by omega⟩ : Fin (n + 1)) = i :=
        Fin.ext (by dsimp; omega)
      have hinf : i.val ≤ (f.1 i).val := (mem_Tset_iff.mp f.2).1 i
      change (f.1 ⟨(f.1 0).val + 1 + (i.val - ((f.1 0).val + 1)), by omega⟩).val -
          ((f.1 0).val + 1) + ((f.1 0).val + 1) = (f.1 i).val
      rw [hidx]; omega
  right_inv p := by
    rcases p with ⟨k, g, h⟩
    have hk_eq : (tSplit (tJoin ⟨k, g, h⟩)).1 = k := by simp [tSplit, tJoin]
    refine sigma_prod_ext hk_eq ?_ ?_
    · apply Subtype.ext; funext i
      apply Fin.ext
      rw [T_eqRec_val_fst hk_eq]
      dsimp only [tSplit, tJoin]
      have h1 : ¬ (i.val + 1 = 0) := by omega
      have h2 : i.val + 1 ≤ k.val := i.isLt
      rw [dif_neg h1, dif_pos h2]
      have hidx : (⟨i.val + 1 - 1, by omega⟩ : Fin k.val) = i := Fin.ext (Nat.add_sub_cancel _ 1)
      change (g.1 ⟨i.val + 1 - 1, by omega⟩).val + 1 - 1 = (g.1 i).val
      rw [hidx]; omega
    · apply Subtype.ext; funext j
      apply Fin.ext
      rw [T_eqRec_val_snd hk_eq]
      dsimp only [tSplit]
      have hj : j.val < n - k.val := j.isLt
      have hk0 : ((tJoin ⟨k, g, h⟩).1 0).val = k.val := congrArg Fin.val hk_eq
      have hidx : (⟨((tJoin ⟨k, g, h⟩).1 0).val + 1 + j.val, by omega⟩ : Fin (n + 1)) =
          ⟨k.val + 1 + j.val, by omega⟩ := Fin.ext (by dsimp; omega)
      change ((tJoin ⟨k, g, h⟩).1 ⟨((tJoin ⟨k, g, h⟩).1 0).val + 1 + j.val, by omega⟩).val -
          (((tJoin ⟨k, g, h⟩).1 0).val + 1) = (h.1 j).val
      rw [hidx, hk0]
      dsimp only [tJoin]
      have h1 : ¬ (k.val + 1 + j.val = 0) := by omega
      have h2 : ¬ (k.val + 1 + j.val ≤ k.val) := by omega
      rw [dif_neg h1, dif_neg h2]
      have hj_eq : (⟨k.val + 1 + j.val - (k.val + 1), by omega⟩ :
          Fin (n - k.val)) = j := Fin.ext (by dsimp; omega)
      change (h.1 ⟨k.val + 1 + j.val - (k.val + 1), by omega⟩).val +
        (k.val + 1) - (k.val + 1) = (h.1 j).val
      rw [hj_eq]; omega

private lemma catalan_succ_fin (n : ℕ) :
    catalan (n + 1) = ∑ k : Fin (n + 1), catalan k.val * catalan (n - k.val) := by
  rw [catalan_succ', Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => catalan a * catalan b),
      ← Fin.sum_univ_eq_sum_range]

private lemma card_Dset (n : ℕ) : (Dset n).card = catalan n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have : Dset 0 = Finset.univ := by
        ext f; simp [Dset]
      rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, catalan_zero]
      rfl
    | succ n =>
      rw [← Fintype.card_coe, Fintype.card_congr (dEquiv n), Fintype.card_sigma, catalan_succ_fin]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
          ih k.val (Nat.lt_succ_of_le (Nat.le_of_lt_succ k.isLt)),
          ih (n - k.val) (Nat.lt_succ_of_le (Nat.sub_le n k.val))]

private lemma card_Tset (n : ℕ) : (Tset n).card = catalan n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have : Tset 0 = Finset.univ := by
        ext f; simp [Tset]
      rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, catalan_zero]
      rfl
    | succ n =>
      rw [← Fintype.card_coe, Fintype.card_congr (tEquiv n), Fintype.card_sigma, catalan_succ_fin]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
          ih k.val (Nat.lt_succ_of_le (Nat.le_of_lt_succ k.isLt)),
          ih (n - k.val) (Nat.lt_succ_of_le (Nat.sub_le n k.val))]

private def I_iso_prod (n : ℕ) : I n ≃o (∀ i : Fin n, { j : Fin n // i ≤ j }) where
  toFun f i := ⟨f.1 i, mem_Iset_iff.mp f.2 i⟩
  invFun g := ⟨fun i => (g i).1, mem_Iset_iff.mpr fun i => (g i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma prod_sub_fin (n : ℕ) : (∏ i : Fin n, (n - i.val)) = Nat.factorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub, ih,
      Nat.factorial_succ]

private lemma card_Iset (n : ℕ) : (Iset n).card = Nat.factorial n := by
  rw [← Fintype.card_coe, Fintype.card_congr (I_iso_prod n).toEquiv, Fintype.card_pi]
  have hfiber : ∀ i : Fin n, Fintype.card { j : Fin n // i ≤ j } = n - i.val := fun i => by
    let e : { j : Fin n // i ≤ j } ≃ Fin (n - i.val) :=
      { toFun := fun j => ⟨j.1.val - i.val, by have := j.1.isLt; omega⟩
        invFun := fun k => ⟨⟨i.val + k.val, by omega⟩, by show i.val ≤ i.val + k.val; omega⟩
        left_inv := fun j => Subtype.ext (Fin.ext (by
          have : i.val ≤ j.1.val := j.2
          dsimp; omega))
        right_inv := fun k => Fin.ext (by dsimp; omega) }
    rw [Fintype.card_congr e, Fintype.card_fin]
  simp_rw [hfiber]
  exact prod_sub_fin n

private lemma mem_TD_iff {n : ℕ} {f : Fin n → Fin n} :
    (f ∈ Tset n ∧ f ∈ Dset n) ↔ (∀ i, i ≤ f i) ∧ ∀ i j, i ≤ j → j ≤ f i → f j = f i := by
  simp only [Tset, Dset, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hinf, ht⟩, ⟨_, hd⟩⟩
    exact ⟨hinf, fun i j hij hji => le_antisymm (ht i j hij hji) (hd i j hij hji)⟩
  · rintro ⟨hinf, heq⟩
    exact ⟨⟨hinf, fun i j hij hji => le_of_eq (heq i j hij hji)⟩,
           ⟨hinf, fun i j hij hji => le_of_eq (heq i j hij hji).symm⟩⟩

private def tdStops {n : ℕ} (A : Finset (Fin (n - 1))) (k : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n => k ≤ j ∧ ∀ h : j.val < n - 1, ⟨j.val, h⟩ ∉ A)

private lemma tdStops_mem_iff {n : ℕ} {A : Finset (Fin (n - 1))} {k j : Fin n} :
    j ∈ tdStops A k ↔ k ≤ j ∧ ∀ h : j.val < n - 1, ⟨j.val, h⟩ ∉ A := by
  simp [tdStops]

private lemma tdStops_nonempty {n : ℕ} (hn : 1 ≤ n) (A : Finset (Fin (n - 1))) (k : Fin n) :
    (tdStops A k).Nonempty := by
  refine ⟨⟨n - 1, by omega⟩, tdStops_mem_iff.mpr ⟨?_, ?_⟩⟩
  · show k.val ≤ n - 1; have := k.isLt; omega
  · intro h; dsimp at h; omega

private def TD_iso_finset {n : ℕ} (hn : 1 ≤ n) :
    { f : Fin n → Fin n // f ∈ Tset n ∧ f ∈ Dset n } ≃o Finset (Fin (n - 1)) where
  toFun f := Finset.univ.filter (fun i : Fin (n - 1) => i.val < (f.1 ⟨i.val, by omega⟩).val)
  invFun A := ⟨fun k => (tdStops A k).min' (tdStops_nonempty hn A k), by
    rw [mem_TD_iff]
    refine ⟨fun k => (tdStops_mem_iff.mp
        (Finset.min'_mem (tdStops A k) (tdStops_nonempty hn A k))).1, fun i j hij hji => ?_⟩
    have hi_mem := tdStops_mem_iff.mp (Finset.min'_mem (tdStops A i) (tdStops_nonempty hn A i))
    have hj_mem := tdStops_mem_iff.mp (Finset.min'_mem (tdStops A j) (tdStops_nonempty hn A j))
    apply le_antisymm
    · exact Finset.min'_le (tdStops A j) _ (tdStops_mem_iff.mpr ⟨hji, hi_mem.2⟩)
    · exact Finset.min'_le (tdStops A i) _
        (tdStops_mem_iff.mpr ⟨le_trans hij hj_mem.1, hj_mem.2⟩)⟩
  left_inv f := by
    apply Subtype.ext; funext k
    rcases mem_TD_iff.mp f.2 with ⟨hinf, heq⟩
    set A := Finset.univ.filter (fun i : Fin (n - 1) => i.val < (f.1 ⟨i.val, by omega⟩).val)
    apply le_antisymm
    · refine Finset.min'_le (tdStops A k) (f.1 k)
        (tdStops_mem_iff.mpr ⟨hinf k, fun hlt hmem => ?_⟩)
      have h1 : (f.1 k).val < (f.1 (f.1 k)).val := (Finset.mem_filter.mp hmem).2
      have h2 : f.1 (f.1 k) = f.1 k := heq k (f.1 k) (hinf k) le_rfl
      rw [h2] at h1
      exact lt_irrefl _ h1
    · refine Finset.le_min' (tdStops A k) (tdStops_nonempty hn A k) (f.1 k) fun j hj => ?_
      have hj' := tdStops_mem_iff.mp hj
      by_contra hlt
      have hjlt : j.val < (f.1 k).val := lt_of_not_ge hlt
      have hjlt_n : j.val < n - 1 := by have := (f.1 k).isLt; omega
      have hnot : (⟨j.val, hjlt_n⟩ : Fin (n - 1)) ∉ A := hj'.2 hjlt_n
      have hfj : f.1 j = f.1 k := heq k j hj'.1 (le_of_lt hjlt)
      apply hnot
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change j.val < (f.1 j).val
      rw [hfj]; exact hjlt
  right_inv A := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    let i' : Fin n := ⟨i.val, by omega⟩
    constructor
    · intro hlt
      by_contra hnot
      have hmem : i' ∈ tdStops A i' :=
        tdStops_mem_iff.mpr ⟨le_rfl, fun h => by
          have : (⟨i'.val, h⟩ : Fin (n - 1)) = i := Fin.ext rfl
          rwa [this]⟩
      have hle : (tdStops A i').min' (tdStops_nonempty hn A i') ≤ i' :=
        Finset.min'_le _ _ hmem
      exact not_le_of_gt hlt hle
    · intro hiA
      have hmin := tdStops_mem_iff.mp (Finset.min'_mem (tdStops A i') (tdStops_nonempty hn A i'))
      refine lt_of_le_of_ne hmin.1 ?_
      intro heq
      have hnot := hmin.2 (by rw [← heq]; exact i.isLt)
      have heqi : (⟨((tdStops A i').min' (tdStops_nonempty hn A i')).val, by
          rw [← heq]; exact i.isLt⟩ : Fin (n - 1)) = i := Fin.ext (by rw [← heq])
      rw [heqi] at hnot
      exact hnot hiA
  map_rel_iff' := by
    intro f g
    constructor
    · intro hsub k
      rcases mem_TD_iff.mp f.2 with ⟨hinf_f, heq_f⟩
      rcases mem_TD_iff.mp g.2 with ⟨hinf_g, heq_g⟩
      have hstep : ∀ t : ℕ, k.val + t ≤ (f.1 k).val → k.val + t ≤ (g.1 k).val := by
        intro t
        induction t with
        | zero => intro _; simpa using hinf_g k
        | succ t iht =>
          intro hle
          have hprev : k.val + t ≤ (g.1 k).val := iht (by omega)
          have hlt_f : k.val + t < (f.1 k).val := by omega
          have hlt_n : k.val + t < n - 1 := by have := (f.1 k).isLt; omega
          let r : Fin n := ⟨k.val + t, by omega⟩
          have hfr : f.1 r = f.1 k := heq_f k r (by show k.val ≤ k.val + t; omega) (le_of_lt hlt_f)
          have hmem_f : (⟨k.val + t, hlt_n⟩ : Fin (n - 1)) ∈
              Finset.univ.filter (fun i : Fin (n - 1) => i.val < (f.1 ⟨i.val, by omega⟩).val) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            change k.val + t < (f.1 r).val
            rw [hfr]; exact hlt_f
          have hmem_g := hsub hmem_f
          have hlt_gr : k.val + t < (g.1 r).val := (Finset.mem_filter.mp hmem_g).2
          have hgr : g.1 r = g.1 k := heq_g k r (by show k.val ≤ k.val + t; omega) hprev
          rw [hgr] at hlt_gr
          omega
      have hk := hstep ((f.1 k).val - k.val) (by have : k.val ≤ (f.1 k).val := hinf_f k; omega)
      have hinfk : k.val ≤ (f.1 k).val := hinf_f k
      show (f.1 k).val ≤ (g.1 k).val
      omega
    · intro hle i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_lt_of_le (Finset.mem_filter.mp hi).2 (hle ⟨i.val, by omega⟩)⟩

end EnumerationAndStructure

/-! ## Section 6: Sharp Contrast for `WeakPerm 3` vs `I 3` -/

section WeakPerm3AndI3

private inductive Hex : Type
  | hE | hS1 | hS2 | hB | hA | hW0
  deriving DecidableEq

private def hexToFin : Hex ≃ Fin 6 where
  toFun
    | .hE => 0
    | .hS1 => 1
    | .hS2 => 2
    | .hB => 3
    | .hA => 4
    | .hW0 => 5
  invFun
    | ⟨0, _⟩ => .hE
    | ⟨1, _⟩ => .hS1
    | ⟨2, _⟩ => .hS2
    | ⟨3, _⟩ => .hB
    | ⟨4, _⟩ => .hA
    | ⟨5, _⟩ => .hW0
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def hexLe : Hex → Hex → Bool
  | .hE, _ => true
  | _, .hW0 => true
  | .hS1, .hS1 => true
  | .hS1, .hB => true
  | .hB, .hB => true
  | .hS2, .hS2 => true
  | .hS2, .hA => true
  | .hA, .hA => true
  | _, _ => false

private def hexInf : Hex → Hex → Hex
  | .hW0, x => x
  | x, .hW0 => x
  | .hE, _ => .hE
  | _, .hE => .hE
  | .hS1, .hS1 => .hS1
  | .hS1, .hB => .hS1
  | .hB, .hS1 => .hS1
  | .hB, .hB => .hB
  | .hS2, .hS2 => .hS2
  | .hS2, .hA => .hS2
  | .hA, .hS2 => .hS2
  | .hA, .hA => .hA
  | _, _ => .hE

private def hexSup : Hex → Hex → Hex
  | .hE, x => x
  | x, .hE => x
  | .hW0, _ => .hW0
  | _, .hW0 => .hW0
  | .hS1, .hS1 => .hS1
  | .hS1, .hB => .hB
  | .hB, .hS1 => .hB
  | .hB, .hB => .hB
  | .hS2, .hS2 => .hS2
  | .hS2, .hA => .hA
  | .hA, .hS2 => .hA
  | .hA, .hA => .hA
  | _, _ => .hW0

private instance hexLattice : Lattice Hex where
  le x y := hexLe x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  inf := hexInf
  sup := hexSup
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide

private instance : DecidableRel (α := Hex) (· ≤ ·) :=
  fun x y => inferInstanceAs (Decidable (hexLe x y = true))

private def hexToWeakPerm : Hex → WeakPerm 3
  | .hE => ⟨1⟩
  | .hS1 => ⟨Equiv.swap 0 1⟩
  | .hS2 => ⟨Equiv.swap 1 2⟩
  | .hB => ⟨Equiv.swap 0 2 * Equiv.swap 1 2⟩
  | .hA => ⟨Equiv.swap 1 2 * Equiv.swap 0 2⟩
  | .hW0 => ⟨Equiv.swap 0 2⟩

private def weakPermToHex (σ : WeakPerm 3) : Hex :=
  match σ.perm 0, σ.perm 1 with
  | 0, 1 => .hE
  | 1, 0 => .hS1
  | 0, 2 => .hS2
  | 2, 0 => .hB
  | 1, 2 => .hA
  | _, _ => .hW0

private lemma weakPerm_eq_of_01 (σ τ : WeakPerm 3)
    (h0 : σ.perm 0 = τ.perm 0) (h1 : σ.perm 1 = τ.perm 1) : σ = τ := by
  cases σ with | mk p =>
  cases τ with | mk q =>
  congr 1
  ext i
  fin_cases i
  · exact congrArg Fin.val h0
  · exact congrArg Fin.val h1
  · have hp02 : p 0 ≠ p 2 := fun h => by have := p.injective h; simp at this
    have hp12 : p 1 ≠ p 2 := fun h => by have := p.injective h; simp at this
    have hq02 : q 0 ≠ q 2 := fun h => by have := q.injective h; simp at this
    have hq12 : q 1 ≠ q 2 := fun h => by have := q.injective h; simp at this
    have hp01 : p 0 ≠ p 1 := fun h => by have := p.injective h; simp at this
    have h0' : (p 0).val = (q 0).val := congrArg Fin.val h0
    have h1' : (p 1).val = (q 1).val := congrArg Fin.val h1
    have hp02' : (p 0).val ≠ (p 2).val := fun h => hp02 (Fin.ext h)
    have hp12' : (p 1).val ≠ (p 2).val := fun h => hp12 (Fin.ext h)
    have hq02' : (q 0).val ≠ (q 2).val := fun h => hq02 (Fin.ext h)
    have hq12' : (q 1).val ≠ (q 2).val := fun h => hq12 (Fin.ext h)
    have hp01' : (p 0).val ≠ (p 1).val := fun h => hp01 (Fin.ext h)
    have := (p 0).isLt; have := (p 1).isLt; have := (p 2).isLt
    have := (q 2).isLt
    change (p 2).val = (q 2).val
    omega

private lemma weakPermToHex_left_inv (σ : WeakPerm 3) :
    hexToWeakPerm (weakPermToHex σ) = σ := by
  have h01 : σ.perm 0 ≠ σ.perm 1 := fun h => by have := σ.perm.injective h; simp at this
  generalize h0 : σ.perm 0 = a
  generalize h1 : σ.perm 1 = b
  rw [h0, h1] at h01
  fin_cases a <;> fin_cases b
  · exact absurd rfl h01
  · apply weakPerm_eq_of_01 <;> (simp only [weakPermToHex, h0, h1, hexToWeakPerm]; decide)
  · apply weakPerm_eq_of_01 <;> (simp only [weakPermToHex, h0, h1, hexToWeakPerm]; decide)
  · apply weakPerm_eq_of_01 <;> (simp only [weakPermToHex, h0, h1, hexToWeakPerm]; decide)
  · exact absurd rfl h01
  · apply weakPerm_eq_of_01 <;> (simp only [weakPermToHex, h0, h1, hexToWeakPerm]; decide)
  · apply weakPerm_eq_of_01 <;> (simp only [weakPermToHex, h0, h1, hexToWeakPerm]; decide)
  · apply weakPerm_eq_of_01 <;> (simp only [weakPermToHex, h0, h1, hexToWeakPerm]; decide)
  · exact absurd rfl h01

private lemma weakPermToHex_right_inv (x : Hex) :
    weakPermToHex (hexToWeakPerm x) = x := by
  cases x <;> decide

private def hexIsoWeakPerm : Hex ≃o WeakPerm 3 where
  toFun := hexToWeakPerm
  invFun := weakPermToHex
  left_inv := weakPermToHex_right_inv
  right_inv := weakPermToHex_left_inv
  map_rel_iff' := by
    intro x y
    change invSet (hexToWeakPerm x).perm ⊆ invSet (hexToWeakPerm y).perm ↔ hexLe x y = true
    cases x <;> cases y <;> decide

private instance weakPerm3Lattice : Lattice (WeakPerm 3) :=
  { (inferInstance : PartialOrder (WeakPerm 3)) with
    inf := fun σ τ => hexIsoWeakPerm (hexIsoWeakPerm.symm σ ⊓ hexIsoWeakPerm.symm τ)
    sup := fun σ τ => hexIsoWeakPerm (hexIsoWeakPerm.symm σ ⊔ hexIsoWeakPerm.symm τ)
    inf_le_left := fun σ τ => by
      rw [← hexIsoWeakPerm.symm.le_iff_le]
      simp only [OrderIso.symm_apply_apply]
      exact inf_le_left
    inf_le_right := fun σ τ => by
      rw [← hexIsoWeakPerm.symm.le_iff_le]
      simp only [OrderIso.symm_apply_apply]
      exact inf_le_right
    le_inf := fun ρ σ τ h1 h2 => by
      rw [← hexIsoWeakPerm.symm.le_iff_le]
      simp only [OrderIso.symm_apply_apply]
      exact le_inf (hexIsoWeakPerm.symm.le_iff_le.mpr h1) (hexIsoWeakPerm.symm.le_iff_le.mpr h2)
    le_sup_left := fun σ τ => by
      rw [← hexIsoWeakPerm.symm.le_iff_le]
      simp only [OrderIso.symm_apply_apply]
      exact le_sup_left
    le_sup_right := fun σ τ => by
      rw [← hexIsoWeakPerm.symm.le_iff_le]
      simp only [OrderIso.symm_apply_apply]
      exact le_sup_right
    sup_le := fun σ τ ρ h1 h2 => by
      rw [← hexIsoWeakPerm.symm.le_iff_le]
      simp only [OrderIso.symm_apply_apply]
      exact sup_le (hexIsoWeakPerm.symm.le_iff_le.mpr h1) (hexIsoWeakPerm.symm.le_iff_le.mpr h2) }

private lemma hex_not_modular : ¬ IsModularLat Hex := by
  intro hmod
  have h := hmod Hex.hS1 Hex.hS2 Hex.hB rfl
  have hne : Hex.hS1 ⊔ (Hex.hS2 ⊓ Hex.hB) ≠ (Hex.hS1 ⊔ Hex.hS2) ⊓ Hex.hB := by decide
  exact hne h

private lemma weakPerm3_not_modular : ¬ @IsModularLat (WeakPerm 3) weakPerm3Lattice := by
  intro hmod
  apply hex_not_modular
  intro x y z hxz
  have h := hmod (hexIsoWeakPerm x) (hexIsoWeakPerm y) (hexIsoWeakPerm z)
    (hexIsoWeakPerm.le_iff_le.mpr hxz)
  have hmap_inf : ∀ u v : Hex, hexIsoWeakPerm u ⊓ hexIsoWeakPerm v = hexIsoWeakPerm (u ⊓ v) := by
    intro u v; change hexIsoWeakPerm (hexIsoWeakPerm.symm (hexIsoWeakPerm u) ⊓
      hexIsoWeakPerm.symm (hexIsoWeakPerm v)) = _; simp
  have hmap_sup : ∀ u v : Hex, hexIsoWeakPerm u ⊔ hexIsoWeakPerm v = hexIsoWeakPerm (u ⊔ v) := by
    intro u v; change hexIsoWeakPerm (hexIsoWeakPerm.symm (hexIsoWeakPerm u) ⊔
      hexIsoWeakPerm.symm (hexIsoWeakPerm v)) = _; simp
  rw [hmap_inf, hmap_sup, hmap_sup, hmap_inf] at h
  exact hexIsoWeakPerm.injective h

private def hexConOfRep (rep : Hex → Hex)
    (hinf : ∀ x y : Hex, rep (x ⊓ y) = rep (rep x ⊓ rep y))
    (hsup : ∀ x y : Hex, rep (x ⊔ y) = rep (rep x ⊔ rep y)) : LatCon Hex :=
  ⟨fun x y => rep x = rep y,
    ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩,
    fun x y z w h1 h2 => by dsimp only at h1 h2 ⊢; rw [hinf x z, hinf y w, h1, h2],
    fun x y z w h1 h2 => by dsimp only at h1 h2 ⊢; rw [hsup x z, hsup y w, h1, h2]⟩

private def hexConRep : Fin 7 → Hex → Hex
  | ⟨0, _⟩ => id
  | ⟨1, _⟩ => fun | .hB => .hS1 | x => x
  | ⟨2, _⟩ => fun | .hA => .hS2 | x => x
  | ⟨3, _⟩ => fun | .hB => .hS1 | .hA => .hS2 | x => x
  | ⟨4, _⟩ => fun | .hE | .hS1 | .hB => .hE | _ => .hW0
  | ⟨5, _⟩ => fun | .hE | .hS2 | .hA => .hE | _ => .hW0
  | ⟨6, _⟩ => fun _ => .hE

private def hexConList (k : Fin 7) : LatCon Hex :=
  hexConOfRep (hexConRep k)
    (by fin_cases k <;> intro x y <;> cases x <;> cases y <;> rfl)
    (by fin_cases k <;> intro x y <;> cases x <;> cases y <;> rfl)

private lemma hexCon_force_L1 (θ : LatCon Hex) (h : θ.1 .hE .hS1) :
    θ.1 .hE .hB ∧ θ.1 .hS2 .hW0 := by
  have h1 : θ.1 .hS2 .hW0 := θ.2.2.2 .hE .hS1 .hS2 .hS2 h (θ.2.1.1 .hS2)
  have h2 : θ.1 .hE .hB := θ.2.2.1 .hS2 .hW0 .hB .hB h1 (θ.2.1.1 .hB)
  exact ⟨h2, h1⟩

private lemma hexCon_force_R1 (θ : LatCon Hex) (h : θ.1 .hE .hS2) :
    θ.1 .hE .hA ∧ θ.1 .hS1 .hW0 := by
  have h1 : θ.1 .hS1 .hW0 := θ.2.2.2 .hE .hS2 .hS1 .hS1 h (θ.2.1.1 .hS1)
  have h2 : θ.1 .hE .hA := θ.2.2.1 .hS1 .hW0 .hA .hA h1 (θ.2.1.1 .hA)
  exact ⟨h2, h1⟩

private lemma hexCon_force_L3 (θ : LatCon Hex) (h : θ.1 .hB .hW0) : θ.1 .hE .hS2 := by
  have h1 : θ.1 .hE .hA := θ.2.2.1 .hB .hW0 .hA .hA h (θ.2.1.1 .hA)
  exact (latCon_convex θ (rfl : Hex.hE ≤ Hex.hS2) (rfl : Hex.hS2 ≤ Hex.hA) h1).1

private lemma hexCon_force_R3 (θ : LatCon Hex) (h : θ.1 .hA .hW0) : θ.1 .hE .hS1 := by
  have h1 : θ.1 .hE .hB := θ.2.2.1 .hA .hW0 .hB .hB h (θ.2.1.1 .hB)
  exact (latCon_convex θ (rfl : Hex.hE ≤ Hex.hS1) (rfl : Hex.hS1 ≤ Hex.hB) h1).1

private lemma hexCon_incomp (θ : LatCon Hex) {x y : Hex}
    (hinf : x ⊓ y = .hE) (hsup : x ⊔ y = .hW0) (h : θ.1 x y) : θ.1 .hE .hW0 := by
  have := (latCon_inf_sup_iff θ).mp h
  rwa [hinf, hsup] at this

private noncomputable def hexConToFin (θ : LatCon Hex) : Fin 7 := by
  classical
  exact
    if θ.1 .hE .hS1 then
      if θ.1 .hE .hS2 then 6 else 4
    else if θ.1 .hE .hS2 then 5
    else if θ.1 .hS1 .hB then
      if θ.1 .hS2 .hA then 3 else 1
    else if θ.1 .hS2 .hA then 2 else 0

private lemma hexConList_inj : Function.Injective hexConList := by
  intro i j hij
  have hiff : ∀ x y : Hex, hexConRep i x = hexConRep i y ↔ hexConRep j x = hexConRep j y := by
    intro x y
    change (hexConList i).1 x y ↔ (hexConList j).1 x y
    rw [hij]
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    exfalso
    first
    | exact absurd (hiff .hE .hS1) (by decide)
    | exact absurd (hiff .hE .hS2) (by decide)
    | exact absurd (hiff .hS1 .hB) (by decide)
    | exact absurd (hiff .hS2 .hA) (by decide)

private lemma hexConList_surj : Function.Surjective hexConList := by
  intro θ
  classical
  refine ⟨hexConToFin θ, ?_⟩
  have h_eq : ∀ (k : Fin 7), (∀ x y : Hex, (hexConList k).1 x y ↔ θ.1 x y) → hexConList k = θ := by
    intro k hk; apply Subtype.ext; funext x y; exact propext (hk x y)
  by_cases hL1 : θ.1 .hE .hS1
  · rcases hexCon_force_L1 θ hL1 with ⟨hEb, hS2w⟩
    by_cases hR1 : θ.1 .hE .hS2
    · rcases hexCon_force_R1 θ hR1 with ⟨_, hS1w⟩
      have hEw : θ.1 .hE .hW0 := θ.2.1.3 hL1 hS1w
      have hidx : hexConToFin θ = 6 := by simp [hexConToFin, hL1, hR1]
      rw [hidx]
      refine h_eq 6 fun x y => ⟨fun _ => ?_, fun _ => rfl⟩
      have hx : θ.1 .hE x := (latCon_convex θ (by cases x <;> rfl) (by cases x <;> rfl) hEw).1
      have hy : θ.1 .hE y := (latCon_convex θ (by cases y <;> rfl) (by cases y <;> rfl) hEw).1
      exact θ.2.1.3 (θ.2.1.2 hx) hy
    · have hidx : hexConToFin θ = 4 := by simp [hexConToFin, hL1, hR1]
      rw [hidx]
      have hS1b : θ.1 .hS1 .hB := θ.2.1.3 (θ.2.1.2 hL1) hEb
      have hS2a : θ.1 .hS2 .hA := (latCon_convex θ (rfl : Hex.hS2 ≤ Hex.hA)
        (rfl : Hex.hA ≤ Hex.hW0) hS2w).1
      have hAw : θ.1 .hA .hW0 := (latCon_convex θ (rfl : Hex.hS2 ≤ Hex.hA)
        (rfl : Hex.hA ≤ Hex.hW0) hS2w).2
      have hN : ∀ x ∈ ({Hex.hE, Hex.hS1, Hex.hB} : Finset Hex),
          ∀ y ∈ ({Hex.hS2, Hex.hA, Hex.hW0} : Finset Hex), ¬ θ.1 x y := by
        intro x hx y hy hxy
        have hx0 : θ.1 .hE x := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact θ.2.1.1 .hE
          · exact hL1
          · exact hEb
        have hy0 : θ.1 y .hS2 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact θ.2.1.1 .hS2
          · exact θ.2.1.2 hS2a
          · exact θ.2.1.2 hS2w
        exact hR1 (θ.2.1.3 hx0 (θ.2.1.3 hxy hy0))
      refine h_eq 4 fun x y => ?_
      cases x <;> cases y <;> simp [hexConList, hexConOfRep, hexConRep]
      all_goals first
        | exact θ.2.1.1 _
        | exact hL1 | exact θ.2.1.2 hL1
        | exact hEb | exact θ.2.1.2 hEb
        | exact hS1b | exact θ.2.1.2 hS1b
        | exact hS2a | exact θ.2.1.2 hS2a
        | exact hS2w | exact θ.2.1.2 hS2w
        | exact hAw | exact θ.2.1.2 hAw
        | exact hN _ (by decide) _ (by decide)
        | exact fun h => hN _ (by decide) _ (by decide) (θ.2.1.2 h)
  · by_cases hR1 : θ.1 .hE .hS2
    · rcases hexCon_force_R1 θ hR1 with ⟨hEa, hS1w⟩
      have hidx : hexConToFin θ = 5 := by simp [hexConToFin, hL1, hR1]
      rw [hidx]
      have hS2a : θ.1 .hS2 .hA := θ.2.1.3 (θ.2.1.2 hR1) hEa
      have hS1b : θ.1 .hS1 .hB := (latCon_convex θ (rfl : Hex.hS1 ≤ Hex.hB)
        (rfl : Hex.hB ≤ Hex.hW0) hS1w).1
      have hBw : θ.1 .hB .hW0 := (latCon_convex θ (rfl : Hex.hS1 ≤ Hex.hB)
        (rfl : Hex.hB ≤ Hex.hW0) hS1w).2
      have hN : ∀ x ∈ ({Hex.hE, Hex.hS2, Hex.hA} : Finset Hex),
          ∀ y ∈ ({Hex.hS1, Hex.hB, Hex.hW0} : Finset Hex), ¬ θ.1 x y := by
        intro x hx y hy hxy
        have hx0 : θ.1 .hE x := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact θ.2.1.1 .hE
          · exact hR1
          · exact hEa
        have hy0 : θ.1 y .hS1 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact θ.2.1.1 .hS1
          · exact θ.2.1.2 hS1b
          · exact θ.2.1.2 hS1w
        exact hL1 (θ.2.1.3 hx0 (θ.2.1.3 hxy hy0))
      refine h_eq 5 fun x y => ?_
      cases x <;> cases y <;> simp [hexConList, hexConOfRep, hexConRep]
      all_goals first
        | exact θ.2.1.1 _
        | exact hR1 | exact θ.2.1.2 hR1
        | exact hEa | exact θ.2.1.2 hEa
        | exact hS2a | exact θ.2.1.2 hS2a
        | exact hS1b | exact θ.2.1.2 hS1b
        | exact hS1w | exact θ.2.1.2 hS1w
        | exact hBw | exact θ.2.1.2 hBw
        | exact hN _ (by decide) _ (by decide)
        | exact fun h => hN _ (by decide) _ (by decide) (θ.2.1.2 h)
    · have hNL3 : ¬ θ.1 .hB .hW0 := fun h => hR1 (hexCon_force_L3 θ h)
      have hNR3 : ¬ θ.1 .hA .hW0 := fun h => hL1 (hexCon_force_R3 θ h)
      have hNEb : ¬ θ.1 .hE .hB := fun h => hL1 (latCon_convex θ (rfl : Hex.hE ≤ Hex.hS1) rfl h).1
      have hNEa : ¬ θ.1 .hE .hA := fun h => hR1 (latCon_convex θ (rfl : Hex.hE ≤ Hex.hS2) rfl h).1
      have hNEw : ¬ θ.1 .hE .hW0 := fun h => hL1 (latCon_convex θ (rfl : Hex.hE ≤ Hex.hS1) rfl h).1
      have hNS1w : ¬ θ.1 .hS1 .hW0 := fun h => hNL3 (latCon_convex θ (rfl : Hex.hS1 ≤ Hex.hB) rfl h).2
      have hNS2w : ¬ θ.1 .hS2 .hW0 := fun h => hNR3 (latCon_convex θ (rfl : Hex.hS2 ≤ Hex.hA) rfl h).2
      have hNS1s2 : ¬ θ.1 .hS1 .hS2 := fun h => hNEw (hexCon_incomp θ rfl rfl h)
      have hNS1a : ¬ θ.1 .hS1 .hA := fun h => hNEw (hexCon_incomp θ rfl rfl h)
      have hNBs2 : ¬ θ.1 .hB .hS2 := fun h => hNEw (hexCon_incomp θ rfl rfl h)
      have hNBa : ¬ θ.1 .hB .hA := fun h => hNEw (hexCon_incomp θ rfl rfl h)
      by_cases hL2 : θ.1 .hS1 .hB <;> by_cases hR2 : θ.1 .hS2 .hA
      · have hidx : hexConToFin θ = 3 := by simp [hexConToFin, hL1, hR1, hL2, hR2]
        rw [hidx]; refine h_eq 3 fun x y => ?_
        cases x <;> cases y <;> simp [hexConList, hexConOfRep, hexConRep]
        all_goals first
          | exact θ.2.1.1 _ | exact hL2 | exact θ.2.1.2 hL2 | exact hR2 | exact θ.2.1.2 hR2
          | exact hL1 | exact fun h => hL1 (θ.2.1.2 h)
          | exact hR1 | exact fun h => hR1 (θ.2.1.2 h)
          | exact hNL3 | exact fun h => hNL3 (θ.2.1.2 h)
          | exact hNR3 | exact fun h => hNR3 (θ.2.1.2 h)
          | exact hNEb | exact fun h => hNEb (θ.2.1.2 h)
          | exact hNEa | exact fun h => hNEa (θ.2.1.2 h)
          | exact hNEw | exact fun h => hNEw (θ.2.1.2 h)
          | exact hNS1w | exact fun h => hNS1w (θ.2.1.2 h)
          | exact hNS2w | exact fun h => hNS2w (θ.2.1.2 h)
          | exact hNS1s2 | exact fun h => hNS1s2 (θ.2.1.2 h)
          | exact hNS1a | exact fun h => hNS1a (θ.2.1.2 h)
          | exact hNBs2 | exact fun h => hNBs2 (θ.2.1.2 h)
          | exact hNBa | exact fun h => hNBa (θ.2.1.2 h)
      · have hidx : hexConToFin θ = 1 := by simp [hexConToFin, hL1, hR1, hL2, hR2]
        rw [hidx]; refine h_eq 1 fun x y => ?_
        cases x <;> cases y <;> simp [hexConList, hexConOfRep, hexConRep]
        all_goals first
          | exact θ.2.1.1 _ | exact hL2 | exact θ.2.1.2 hL2
          | exact hR2 | exact fun h => hR2 (θ.2.1.2 h)
          | exact hL1 | exact fun h => hL1 (θ.2.1.2 h)
          | exact hR1 | exact fun h => hR1 (θ.2.1.2 h)
          | exact hNL3 | exact fun h => hNL3 (θ.2.1.2 h)
          | exact hNR3 | exact fun h => hNR3 (θ.2.1.2 h)
          | exact hNEb | exact fun h => hNEb (θ.2.1.2 h)
          | exact hNEa | exact fun h => hNEa (θ.2.1.2 h)
          | exact hNEw | exact fun h => hNEw (θ.2.1.2 h)
          | exact hNS1w | exact fun h => hNS1w (θ.2.1.2 h)
          | exact hNS2w | exact fun h => hNS2w (θ.2.1.2 h)
          | exact hNS1s2 | exact fun h => hNS1s2 (θ.2.1.2 h)
          | exact hNS1a | exact fun h => hNS1a (θ.2.1.2 h)
          | exact hNBs2 | exact fun h => hNBs2 (θ.2.1.2 h)
          | exact hNBa | exact fun h => hNBa (θ.2.1.2 h)
      · have hidx : hexConToFin θ = 2 := by simp [hexConToFin, hL1, hR1, hL2, hR2]
        rw [hidx]; refine h_eq 2 fun x y => ?_
        cases x <;> cases y <;> simp [hexConList, hexConOfRep, hexConRep]
        all_goals first
          | exact θ.2.1.1 _ | exact hR2 | exact θ.2.1.2 hR2
          | exact hL2 | exact fun h => hL2 (θ.2.1.2 h)
          | exact hL1 | exact fun h => hL1 (θ.2.1.2 h)
          | exact hR1 | exact fun h => hR1 (θ.2.1.2 h)
          | exact hNL3 | exact fun h => hNL3 (θ.2.1.2 h)
          | exact hNR3 | exact fun h => hNR3 (θ.2.1.2 h)
          | exact hNEb | exact fun h => hNEb (θ.2.1.2 h)
          | exact hNEa | exact fun h => hNEa (θ.2.1.2 h)
          | exact hNEw | exact fun h => hNEw (θ.2.1.2 h)
          | exact hNS1w | exact fun h => hNS1w (θ.2.1.2 h)
          | exact hNS2w | exact fun h => hNS2w (θ.2.1.2 h)
          | exact hNS1s2 | exact fun h => hNS1s2 (θ.2.1.2 h)
          | exact hNS1a | exact fun h => hNS1a (θ.2.1.2 h)
          | exact hNBs2 | exact fun h => hNBs2 (θ.2.1.2 h)
          | exact hNBa | exact fun h => hNBa (θ.2.1.2 h)
      · have hidx : hexConToFin θ = 0 := by simp [hexConToFin, hL1, hR1, hL2, hR2]
        rw [hidx]; refine h_eq 0 fun x y => ?_
        cases x <;> cases y <;> simp [hexConList, hexConOfRep, hexConRep]
        all_goals first
          | exact θ.2.1.1 _
          | exact hL2 | exact fun h => hL2 (θ.2.1.2 h)
          | exact hR2 | exact fun h => hR2 (θ.2.1.2 h)
          | exact hL1 | exact fun h => hL1 (θ.2.1.2 h)
          | exact hR1 | exact fun h => hR1 (θ.2.1.2 h)
          | exact hNL3 | exact fun h => hNL3 (θ.2.1.2 h)
          | exact hNR3 | exact fun h => hNR3 (θ.2.1.2 h)
          | exact hNEb | exact fun h => hNEb (θ.2.1.2 h)
          | exact hNEa | exact fun h => hNEa (θ.2.1.2 h)
          | exact hNEw | exact fun h => hNEw (θ.2.1.2 h)
          | exact hNS1w | exact fun h => hNS1w (θ.2.1.2 h)
          | exact hNS2w | exact fun h => hNS2w (θ.2.1.2 h)
          | exact hNS1s2 | exact fun h => hNS1s2 (θ.2.1.2 h)
          | exact hNS1a | exact fun h => hNS1a (θ.2.1.2 h)
          | exact hNBs2 | exact fun h => hNBs2 (θ.2.1.2 h)
          | exact hNBa | exact fun h => hNBa (θ.2.1.2 h)

private def hexSwap : Hex ≃o Hex where
  toFun
    | .hE => .hE
    | .hS1 => .hS2
    | .hS2 => .hS1
    | .hB => .hA
    | .hA => .hB
    | .hW0 => .hW0
  invFun
    | .hE => .hE
    | .hS1 => .hS2
    | .hS2 => .hS1
    | .hB => .hA
    | .hA => .hB
    | .hW0 => .hW0
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl
  map_rel_iff' := by intro x y; cases x <;> cases y <;> decide

private lemma hex_aut_eq (f : Hex ≃o Hex) : f = OrderIso.refl Hex ∨ f = hexSwap := by
  have hfe : f .hE = .hE := by
    have hle : f .hE ≤ .hE := by
      have := f.le_iff_le.mpr (by cases f.symm .hE <;> rfl : Hex.hE ≤ f.symm .hE)
      simpa using this
    exact le_antisymm hle (by cases f .hE <;> rfl)
  have hfw : f .hW0 = .hW0 := by
    have hle : .hW0 ≤ f .hW0 := by
      have := f.le_iff_le.mpr (by cases f.symm .hW0 <;> rfl : f.symm .hW0 ≤ Hex.hW0)
      simpa using this
    exact le_antisymm (by cases f .hW0 <;> rfl) hle
  have h_chain_s1 : Hex.hE < f .hS1 ∧ f .hS1 < f .hB ∧ f .hB < Hex.hW0 := by
    rw [← hfe, ← hfw]
    exact ⟨f.lt_iff_lt.mpr (lt_of_le_of_ne rfl (by decide)),
           f.lt_iff_lt.mpr (lt_of_le_of_ne rfl (by decide)),
           f.lt_iff_lt.mpr (lt_of_le_of_ne rfl (by decide))⟩
  have h_chain_s2 : Hex.hE < f .hS2 ∧ f .hS2 < f .hA ∧ f .hA < Hex.hW0 := by
    rw [← hfe, ← hfw]
    exact ⟨f.lt_iff_lt.mpr (lt_of_le_of_ne rfl (by decide)),
           f.lt_iff_lt.mpr (lt_of_le_of_ne rfl (by decide)),
           f.lt_iff_lt.mpr (lt_of_le_of_ne rfl (by decide))⟩
  have h_pair : ∀ x y : Hex, Hex.hE < x → x < y → y < Hex.hW0 →
      (x = .hS1 ∧ y = .hB) ∨ (x = .hS2 ∧ y = .hA) := by
    intro x y h1 h2 h3
    rw [lt_iff_le_not_ge] at h1 h2 h3
    cases x <;> cases y <;> (revert h1 h2 h3; decide)
  have hp1 := h_pair (f .hS1) (f .hB) h_chain_s1.1 h_chain_s1.2.1 h_chain_s1.2.2
  have hp2 := h_pair (f .hS2) (f .hA) h_chain_s2.1 h_chain_s2.2.1 h_chain_s2.2.2
  have hne : f .hS1 ≠ f .hS2 := fun h => by have := f.injective h; cases this
  rcases hp1 with ⟨hs1, hb⟩ | ⟨hs1, hb⟩
  · rcases hp2 with ⟨hs2, ha⟩ | ⟨hs2, ha⟩
    · exact absurd (hs1.trans hs2.symm) hne
    · left; ext x; cases x <;> simp [hfe, hfw, hs1, hb, hs2, ha]
  · rcases hp2 with ⟨hs2, ha⟩ | ⟨hs2, ha⟩
    · right; ext x; cases x <;> simp [hexSwap, hfe, hfw, hs1, hb, hs2, ha]
    · exact absurd (hs1.trans hs2.symm) hne

private def hexAutEquivBool : (Hex ≃o Hex) ≃ Bool :=
  Equiv.symm
    { toFun := fun b => if b then hexSwap else OrderIso.refl Hex
      invFun := fun f => if f .hS1 = .hS2 then true else false
      left_inv := fun b => by cases b <;> decide
      right_inv := fun f => by
        rcases hex_aut_eq f with rfl | rfl <;> rfl }

private def I3IsoProd : I 3 ≃o (Fin 3 × Fin 2) where
  toFun f := (f.1 0, ⟨(f.1 1).val - 1, by
    have h1 : 1 ≤ (f.1 1).val := mem_Iset_iff.mp f.2 1
    have h2 := (f.1 1).isLt; omega⟩)
  invFun p := ⟨fun i =>
      if i = 0 then p.1
      else if i = 1 then ⟨p.2.val + 1, by omega⟩
      else 2, by
    rw [mem_Iset_iff]
    intro i; fin_cases i
    · exact Fin.zero_le _
    · show (1 : ℕ) ≤ p.2.val + 1; omega
    · exact le_rfl⟩
  left_inv f := by
    apply Subtype.ext; funext i
    fin_cases i
    · rfl
    · apply Fin.ext
      have h1 : 1 ≤ (f.1 1).val := mem_Iset_iff.mp f.2 1
      change (f.1 1).val - 1 + 1 = (f.1 1).val; omega
    · change (2 : Fin 3) = f.1 2
      exact le_antisymm (mem_Iset_iff.mp f.2 2) (Fin.le_last _)
  right_inv p := by
    ext
    · rfl
    · change p.2.val + 1 - 1 = p.2.val; omega
  map_rel_iff' := by
    intro f g
    constructor
    · rintro ⟨h0, h1⟩ i
      fin_cases i
      · exact h0
      · have hf1 : 1 ≤ (f.1 1).val := mem_Iset_iff.mp f.2 1
        have hg1 : 1 ≤ (g.1 1).val := mem_Iset_iff.mp g.2 1
        have h1' : (f.1 1).val - 1 ≤ (g.1 1).val - 1 := h1
        show (f.1 1).val ≤ (g.1 1).val; omega
      · change f.1 2 ≤ g.1 2
        have hg2 : g.1 2 = 2 := le_antisymm (Fin.le_last _) (mem_Iset_iff.mp g.2 2)
        rw [hg2]; exact Fin.le_last _
    · intro h
      refine ⟨h 0, ?_⟩
      have h1 : (f.1 1).val ≤ (g.1 1).val := h 1
      show (f.1 1).val - 1 ≤ (g.1 1).val - 1; omega

private instance : DecidableRel (α := Fin 3 × Fin 2) (· < ·) :=
  fun x y => decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

private lemma prod32_unique_10 (x y₁ y₂ : Fin 3 × Fin 2)
    (h0 : (0, 0) < x) (h1a : x < y₁) (h1b : y₁ < (2, 1))
    (h2a : x < y₂) (h2b : y₂ < (2, 1)) (hne : y₁ ≠ y₂) : x = (1, 0) := by
  rcases x with ⟨a, b⟩
  fin_cases a <;> fin_cases b
  · exfalso; exact lt_irrefl _ h0
  · have honly : ∀ y : Fin 3 × Fin 2, (0, 1) < y → y < (2, 1) → y = (1, 1) := by
      rintro ⟨u, v⟩ hu1 hu2
      fin_cases u <;> fin_cases v
      all_goals first | rfl | (exfalso; revert hu1 hu2; decide)
    exact absurd ((honly y₁ h1a h1b).trans (honly y₂ h2a h2b).symm) hne
  · rfl
  · exfalso; rcases y₁ with ⟨u, v⟩; fin_cases u <;> fin_cases v <;> (revert h1a h1b; decide)
  · exfalso; rcases y₁ with ⟨u, v⟩; fin_cases u <;> fin_cases v <;> (revert h1a h1b; decide)
  · exfalso; rcases y₁ with ⟨u, v⟩; fin_cases u <;> fin_cases v <;> (revert h1a h1b; decide)

private lemma prod32_aut_eq_refl (f : (Fin 3 × Fin 2) ≃o (Fin 3 × Fin 2)) :
    f = OrderIso.refl (Fin 3 × Fin 2) := by
  have hbot : f (0, 0) = (0, 0) := by
    have hle : f (0, 0) ≤ (0, 0) := by
      have := f.le_iff_le.mpr (show (0, 0) ≤ f.symm (0, 0) from ⟨Fin.zero_le _, Fin.zero_le _⟩)
      simpa using this
    exact le_antisymm hle ⟨Fin.zero_le _, Fin.zero_le _⟩
  have htop : f (2, 1) = (2, 1) := by
    have hle : (2, 1) ≤ f (2, 1) := by
      have := f.le_iff_le.mpr (show f.symm (2, 1) ≤ (2, 1) from ⟨Fin.le_last _, Fin.le_last _⟩)
      simpa using this
    exact le_antisymm (show f (2, 1) ≤ (2, 1) from ⟨Fin.le_last _, Fin.le_last _⟩) hle
  have hf10 : f (1, 0) = (1, 0) := by
    have h0 : (0, 0) < f (1, 0) := by rw [← hbot]; exact f.lt_iff_lt.mpr (by decide)
    have h1a : f (1, 0) < f (2, 0) := f.lt_iff_lt.mpr (by decide)
    have h1b : f (2, 0) < (2, 1) := by rw [← htop]; exact f.lt_iff_lt.mpr (by decide)
    have h2a : f (1, 0) < f (1, 1) := f.lt_iff_lt.mpr (by decide)
    have h2b : f (1, 1) < (2, 1) := by rw [← htop]; exact f.lt_iff_lt.mpr (by decide)
    have hne : f (2, 0) ≠ f (1, 1) := fun h => absurd (f.injective h) (by decide)
    exact prod32_unique_10 (f (1, 0)) (f (2, 0)) (f (1, 1)) h0 h1a h1b h2a h2b hne
  have hf01 : f (0, 1) = (0, 1) := by
    have hne0 : f (0, 1) ≠ (0, 0) := fun h => by
      rw [← hbot] at h; exact absurd (f.injective h) (by decide)
    have hnot : ¬ ((1, 0) ≤ f (0, 1)) := fun h => by
      rw [← hf10] at h
      exact absurd (f.le_iff_le.mp h) (by decide)
    rcases h01 : f (0, 1) with ⟨a, b⟩
    rw [h01] at hne0 hnot
    fin_cases a <;> fin_cases b
    all_goals first | rfl | (exfalso; revert hne0 hnot; decide)
  have hf11 : f (1, 1) = (1, 1) := by
    have h1 : (0, 1) < f (1, 1) := by rw [← hf01]; exact f.lt_iff_lt.mpr (by decide)
    have h2 : f (1, 1) < (2, 1) := by rw [← htop]; exact f.lt_iff_lt.mpr (by decide)
    rcases h11 : f (1, 1) with ⟨a, b⟩
    rw [h11] at h1 h2
    fin_cases a <;> fin_cases b
    all_goals first | rfl | (exfalso; revert h1 h2; decide)
  have hf20 : f (2, 0) = (2, 0) := by
    have h1 : (1, 0) < f (2, 0) := by rw [← hf10]; exact f.lt_iff_lt.mpr (by decide)
    have h2 : f (2, 0) < (2, 1) := by rw [← htop]; exact f.lt_iff_lt.mpr (by decide)
    have hne : f (2, 0) ≠ (1, 1) := fun h => by
      rw [← hf11] at h; exact absurd (f.injective h) (by decide)
    rcases h20 : f (2, 0) with ⟨a, b⟩
    rw [h20] at h1 h2 hne
    fin_cases a <;> fin_cases b
    all_goals first | rfl | (exfalso; revert h1 h2 hne; decide)
  apply OrderIso.ext
  funext ⟨a, b⟩
  fin_cases a <;> fin_cases b
  · exact hbot
  · exact hf01
  · exact hf10
  · exact hf11
  · exact hf20
  · exact htop

private def autEquivOfOrderIso {α β : Type} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) : (α ≃o α) ≃ (β ≃o β) where
  toFun f := e.symm.trans (f.trans e)
  invFun g := e.trans (g.trans e.symm)
  left_inv f := by ext x; simp
  right_inv g := by ext x; simp

private lemma weakPerm3_part :
    ∃ (LP : Lattice (WeakPerm 3)),
      (∀ σ τ : WeakPerm 3, LP.le σ τ ↔ invSet σ.perm ⊆ invSet τ.perm) ∧
      ¬ @IsModularLat (WeakPerm 3) LP ∧
      (∃ _ : Fintype (WeakPerm 3), @Fintype.card (WeakPerm 3) ‹_› = 6) ∧
      (∃ _ : Fintype (@LatCon (WeakPerm 3) LP),
        @Fintype.card (@LatCon (WeakPerm 3) LP) ‹_› = 7) ∧
      (∃ _ : Fintype (WeakPerm 3 ≃o WeakPerm 3),
        @Fintype.card (WeakPerm 3 ≃o WeakPerm 3) ‹_› = 2) ∧
      (∃ _ : Fintype (I 3 ≃o I 3),
        @Fintype.card (I 3 ≃o I 3) ‹_› = 1) := by
  refine ⟨weakPerm3Lattice, fun _ _ => Iff.rfl, weakPerm3_not_modular, ?_, ?_, ?_, ?_⟩
  · let e : WeakPerm 3 ≃ Fin 6 := hexIsoWeakPerm.symm.toEquiv.trans hexToFin
    let ft : Fintype (WeakPerm 3) := Fintype.ofEquiv (Fin 6) e.symm
    exact ⟨ft, by rw [@Fintype.card_congr _ _ ft _ e, Fintype.card_fin]⟩
  · have eHexCon : Fin 7 ≃ LatCon Hex := Equiv.ofBijective hexConList ⟨hexConList_inj, hexConList_surj⟩
    have eCon : LatCon Hex ≃o @LatCon (WeakPerm 3) weakPerm3Lattice := conIso hexIsoWeakPerm
    let eAll : Fin 7 ≃ @LatCon (WeakPerm 3) weakPerm3Lattice := eHexCon.trans eCon.toEquiv
    let ft : Fintype (@LatCon (WeakPerm 3) weakPerm3Lattice) := Fintype.ofEquiv (Fin 7) eAll
    exact ⟨ft, by rw [@Fintype.card_congr _ _ ft _ eAll.symm, Fintype.card_fin]⟩
  · let eAut : (WeakPerm 3 ≃o WeakPerm 3) ≃ Bool :=
      (autEquivOfOrderIso hexIsoWeakPerm.symm).trans hexAutEquivBool
    let ft : Fintype (WeakPerm 3 ≃o WeakPerm 3) := Fintype.ofEquiv Bool eAut.symm
    exact ⟨ft, by rw [@Fintype.card_congr _ _ ft _ eAut, Fintype.card_bool]⟩
  · let eAut : (I 3 ≃o I 3) ≃ Unit :=
      (autEquivOfOrderIso I3IsoProd).trans
        { toFun := fun _ => ()
          invFun := fun _ => OrderIso.refl _
          left_inv := fun f => (prod32_aut_eq_refl f).symm
          right_inv := fun u => by cases u; rfl }
    let ft : Fintype (I 3 ≃o I 3) := Fintype.ofEquiv Unit eAut.symm
    exact ⟨ft, by rw [@Fintype.card_congr _ _ ft _ eAut, Fintype.card_unit]⟩

end WeakPerm3AndI3

end OMA.P_mo_480418_c2

theorem OMA.solution : type_of% @OMA.S_mo_480418_c2.main := by
  open OMA.S_mo_480418_c2 OMA.P_mo_480418_c2 in
  refine ⟨?_, ?_, ?_, weakPerm3_part⟩
  · intro L₁ L₂ _ _ e
    exact ⟨isLatCon_relMap e, ⟨conIso e, fun _ => rfl⟩⟩
  · intro L₁ L₂ _ _ φ hsurj
    exact conPullback_part φ hsurj
  · intro n
    refine ⟨?_, ⟨D_distribLattice n, fun _ _ => Iff.rfl⟩,
      ⟨I_distribLattice n, fun _ _ => Iff.rfl⟩,
      card_Tset n, card_Dset n, card_Iset n, ⟨I_iso_prod n⟩, fun hn => ⟨TD_iso_finset hn⟩⟩
    refine ⟨T_lattice n, fun _ _ => Iff.rfl, fun _ _ _ => rfl, T_not_modular,
      ⟨latConDualIsoD n, fun _ _ _ => Iff.rfl⟩, ?_, ?_⟩
    · intro hn
      subst hn
      exact T3_not_iso_D3
    · let e : D n ≃ @LatCon (T n) (T_lattice n) :=
        (latConDualIsoD n).symm.toEquiv.trans OrderDual.ofDual
      let ft : Fintype (@LatCon (T n) (T_lattice n)) := Fintype.ofEquiv (D n) e
      exact ⟨ft, by
        rw [@Fintype.card_congr _ _ ft _ e.symm, Fintype.card_coe, card_Dset n]⟩
