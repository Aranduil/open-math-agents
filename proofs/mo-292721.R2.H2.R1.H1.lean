import OMAReductions.R_mo_292721_R2_H2_R1

-- Step mo-292721.R2.H2.R1.H1: hypothesis H1 of reduction mo-292721.R2.H2.R1
-- Credit: @CainMinami
-- H1 := ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), Nat.card G ≤ 100 → H ≠ ⊤ → H.normalCore = ⊥ →     (∃ M : Subgroup G, IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal) →     (∃ x : G, H ⊔ Subgroup.zpowers x = ⊤) → DoubleCosetCond H →     ∃ x : G, ∀ M : Subgroup G, IsCoatom M → H ≤ M → ∀ p : G ⧸ M, x • p ≠ p

namespace OMA_mo292721_R2_H2_R1_H1

open OMA.S_mo_292721 (DoubleCosetCond)
open scoped Pointwise

/-! ### Section 1: Basic utilities and DoubleCosetCond lemmas -/

lemma subgroup_eq_of_le_of_card_ge {G : Type*} [Group G] [Finite G] {A B : Subgroup G}
    (hle : A ≤ B) (hcard : Nat.card B ≤ Nat.card A) : A = B := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  have hsub : (Finset.univ.filter (· ∈ A)) ⊆ (Finset.univ.filter (· ∈ B)) :=
    fun x hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hle hx
  have hcA : (Finset.univ.filter (· ∈ A)).card = Nat.card A := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  have hcB : (Finset.univ.filter (· ∈ B)).card = Nat.card B := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcA, hcB]; exact hcard)
  ext x
  have := Finset.ext_iff.mp heq x
  simpa using this

lemma card_sup_mul_card_inf {G : Type*} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] :
    Nat.card (H ⊔ N : Subgroup G) * Nat.card (H ⊓ N : Subgroup G) =
      Nat.card H * Nat.card N := by
  have e := QuotientGroup.quotientInfEquivProdNormalQuotient H N
  have h1 : Nat.card (H ⧸ N.subgroupOf H) = Nat.card ((H ⊔ N : Subgroup G) ⧸ N.subgroupOf (H ⊔ N)) :=
    Nat.card_congr e.toEquiv
  have h2 : Nat.card (H ⧸ N.subgroupOf H) * Nat.card (N.subgroupOf H) = Nat.card H := by
    rw [← Subgroup.index_eq_card, Subgroup.index_mul_card]
  have h3 : Nat.card ((H ⊔ N : Subgroup G) ⧸ N.subgroupOf (H ⊔ N)) *
      Nat.card (N.subgroupOf (H ⊔ N)) = Nat.card (H ⊔ N : Subgroup G) := by
    rw [← Subgroup.index_eq_card, Subgroup.index_mul_card]
  have h4 : Nat.card (N.subgroupOf H) = Nat.card (H ⊓ N : Subgroup G) := by
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have h5 : Nat.card (N.subgroupOf (H ⊔ N)) = Nat.card N := by
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, (le_sup_right : N ≤ H ⊔ N) x.2⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h4] at h2
  rw [h5] at h3
  have hmul : Nat.card (H ⊔ N : Subgroup G) * Nat.card (H ⊓ N : Subgroup G) =
      (Nat.card ((H ⊔ N : Subgroup G) ⧸ N.subgroupOf (H ⊔ N)) * Nat.card N) *
        Nat.card (H ⊓ N : Subgroup G) := by rw [h3]
  rw [hmul, ← h1]
  calc
    Nat.card (H ⧸ N.subgroupOf H) * Nat.card N * Nat.card (H ⊓ N : Subgroup G)
        = (Nat.card (H ⧸ N.subgroupOf H) * Nat.card (H ⊓ N : Subgroup G)) * Nat.card N := by ring
    _ = Nat.card H * Nat.card N := by rw [h2]

lemma index_sup_mul_index_inf {G : Type*} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] :
    (H ⊔ N).index * (H ⊓ N).index = H.index * N.index := by
  have hmul := card_sup_mul_card_inf H N
  have h1 := Subgroup.index_mul_card (H ⊔ N)
  have h2 := Subgroup.index_mul_card (H ⊓ N)
  have h3 := Subgroup.index_mul_card H
  have h4 := Subgroup.index_mul_card N
  have hprod : ((H ⊔ N).index * (H ⊓ N).index) *
      (Nat.card (H ⊔ N : Subgroup G) * Nat.card (H ⊓ N : Subgroup G)) =
      (H.index * N.index) * (Nat.card H * Nat.card N) := by
    calc
      ((H ⊔ N).index * (H ⊓ N).index) *
          (Nat.card (H ⊔ N : Subgroup G) * Nat.card (H ⊓ N : Subgroup G))
          = ((H ⊔ N).index * Nat.card (H ⊔ N : Subgroup G)) *
              ((H ⊓ N).index * Nat.card (H ⊓ N : Subgroup G)) := by ring
      _ = Nat.card G * Nat.card G := by rw [h1, h2]
      _ = (H.index * Nat.card H) * (N.index * Nat.card N) := by rw [h3, h4]
      _ = (H.index * N.index) * (Nat.card H * Nat.card N) := by ring
  rw [hmul] at hprod
  have hpos : 0 < Nat.card H * Nat.card N := Nat.mul_pos Nat.card_pos Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_right hpos hprod

lemma doubleCosetCond_map {G Q : Type} [Group G] [Group Q]
    {H : Subgroup G} (f : G →* Q) (hf : Function.Surjective f) (h : DoubleCosetCond H) :
    DoubleCosetCond (H.map f) := by
  intro K hK q
  obtain ⟨g, rfl⟩ := hf q
  have heq := congrArg (fun s : Set G => f '' s)
    (h (K.comap f) (Subgroup.map_le_iff_le_comap.mp hK) g)
  simpa only [Set.image_mul, Set.image_singleton, ← Subgroup.coe_map,
    Subgroup.map_comap_eq_self_of_surjective hf] using heq

lemma coatom_map_quotient {G : Type} [Group G] {N M : Subgroup G} [N.Normal]
    (hNM : N ≤ M) (hM : IsCoatom M) : IsCoatom (M.map (QuotientGroup.mk' N)) := by
  let f := QuotientGroup.mk' N
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective N
  have hback : (M.map f).comap f = M := by
    change (M.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = M
    rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr hNM]
  apply isCoatom_iff_ge_of_le.mpr
  constructor
  · intro ht
    change M.map f = ⊤ at ht
    rw [ht, Subgroup.comap_top] at hback
    exact hM.ne_top hback.symm
  · intro K hK hle
    have hproper : K.comap f ≠ ⊤ := by
      intro ht
      have he := congrArg (Subgroup.map f) ht
      rw [Subgroup.map_comap_eq_self_of_surjective hf, Subgroup.map_top_of_surjective f hf] at he
      exact hK he
    have hle' : M ≤ K.comap f := Subgroup.map_le_iff_le_comap.mp hle
    have hKM : K.comap f ≤ M := (isCoatom_iff_ge_of_le.mp hM).2 _ hproper hle'
    simpa only [Subgroup.map_comap_eq_self_of_surjective hf] using Subgroup.map_mono (f := f) hKM

lemma fixed_coset_iff {G : Type*} [Group G] (M : Subgroup G) (x g : G) :
    x • (QuotientGroup.mk g : G ⧸ M) = QuotientGroup.mk g ↔ g⁻¹ * x * g ∈ M := by
  change (QuotientGroup.mk (x * g) : G ⧸ M) = QuotientGroup.mk g ↔ g⁻¹ * x * g ∈ M
  rw [QuotientGroup.eq]
  constructor
  · intro h
    have h' := M.inv_mem h
    simpa [mul_assoc] using h'
  · intro h
    have h' := M.inv_mem h
    simpa [mul_assoc] using h'

lemma comm_of_normal_coatom {G : Type*} [Group G] {N : Subgroup G}
    [N.Normal] (hN : IsCoatom N) (a b : G) : a * b * a⁻¹ * b⁻¹ ∈ N := by
  let f := QuotientGroup.mk' N
  have hcomm : f a * f b = f b * f a := by
    by_cases ha : f a = 1
    · simp [ha]
    · have hgt : N < (Subgroup.zpowers (f a)).comap f := by
        refine lt_of_le_of_ne ?_ ?_
        · intro x hx
          change f x ∈ Subgroup.zpowers (f a)
          have hfx : f x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
          rw [hfx]
          exact one_mem _
        · intro heq
          have ha_mem : a ∈ (Subgroup.zpowers (f a)).comap f := Subgroup.mem_zpowers (f a)
          rw [← heq] at ha_mem
          exact ha ((QuotientGroup.eq_one_iff a).mpr ha_mem)
      have htop : (Subgroup.zpowers (f a)).comap f = ⊤ := hN.2 _ hgt
      have hb_mem : f b ∈ Subgroup.zpowers (f a) := by
        have : b ∈ (Subgroup.zpowers (f a)).comap f := htop ▸ trivial
        exact this
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hb_mem
      rw [← hk, ← zpow_one_add, ← zpow_add_one, add_comm]
  have h1 : f (a * b * a⁻¹ * b⁻¹) = 1 := by
    calc
      f (a * b * a⁻¹ * b⁻¹) = (f a * f b) * (f a)⁻¹ * (f b)⁻¹ := by simp [map_mul, map_inv]
      _ = (f b * f a) * (f a)⁻¹ * (f b)⁻¹ := by rw [hcomm]
      _ = 1 := by group
  exact (QuotientGroup.eq_one_iff _).mp h1

lemma doubleCosetCond_mul_mem {G : Type} [Group G] {H K : Subgroup G}
    (hHK : H ≤ K) (hdouble : DoubleCosetCond H) (g : G) (k : G) (hk : k ∈ K) :
    ∃ h ∈ H, ∃ k' ∈ K, k * g = h * g * k' := by
  have h1 : k * g * 1 ∈ (K : Set G) * {g} * (H : Set G) :=
    ⟨k * g, ⟨k, hk, g, Set.mem_singleton _, rfl⟩, 1, H.one_mem, rfl⟩
  rw [hdouble K hHK g] at h1
  rcases h1 with ⟨_, ⟨h, hh, _, rfl, rfl⟩, k', hk', heq⟩
  exact ⟨h, hh, k', hk', by simpa [mul_assoc] using heq.symm⟩

lemma doubleCosetCond_mul_mem_symm {G : Type} [Group G] {H K : Subgroup G}
    (hHK : H ≤ K) (hdouble : DoubleCosetCond H) (g : G) (k : G) (hk : k ∈ K) :
    ∃ k' ∈ K, ∃ h ∈ H, g * k = k' * g * h := by
  have h1 : 1 * g * k ∈ (H : Set G) * {g} * (K : Set G) :=
    ⟨1 * g, ⟨1, H.one_mem, g, Set.mem_singleton _, rfl⟩, k, hk, rfl⟩
  rw [← hdouble K hHK g] at h1
  rcases h1 with ⟨_, ⟨k', hk', _, rfl, rfl⟩, h, hh, heq⟩
  exact ⟨k', hk', h, hh, by simpa [mul_assoc] using heq.symm⟩

lemma not_conj_of_doubleCosetCond {G : Type} [Group G] [Finite G]
    {H M : Subgroup G} (hHM : H ≤ M) (hdouble : DoubleCosetCond H)
    {g : G} (hconj : H ≤ M.map (MulAut.conj g).toMonoidHom) :
    M.map (MulAut.conj g).toMonoidHom = M := by
  have hle : M ≤ M.map (MulAut.conj g).toMonoidHom := by
    intro m hm
    obtain ⟨m', hm', h, hh, heq⟩ := doubleCosetCond_mul_mem_symm hHM hdouble g⁻¹ m hm
    have hh_conj : g⁻¹ * h * g ∈ M := by
      rcases hconj hh with ⟨x, hx, hxeq⟩
      have h1 : g * x * g⁻¹ = h := hxeq
      have h2 : g⁻¹ * h * g = x := by rw [← h1]; group
      rw [h2]
      exact hx
    have hginv : g⁻¹ * m * g ∈ M := by
      have : g⁻¹ * m * g = m' * (g⁻¹ * h * g) := by
        calc
          g⁻¹ * m * g = (g⁻¹ * m) * g := rfl
          _ = (m' * g⁻¹ * h) * g := by rw [heq]
          _ = m' * (g⁻¹ * h * g) := by group
      rw [this]
      exact M.mul_mem hm' hh_conj
    exact ⟨g⁻¹ * m * g, hginv, by change g * (g⁻¹ * m * g) * g⁻¹ = m; group⟩
  have hcard : Nat.card (M.map (MulAut.conj g).toMonoidHom : Subgroup G) = Nat.card M :=
    Nat.card_congr (Subgroup.equivMapOfInjective M (MulAut.conj g).toMonoidHom
      (MulAut.conj g).injective).symm.toEquiv
  exact (subgroup_eq_of_le_of_card_ge hle hcard.le).symm

lemma normalizer_of_nonnormal_coatom {G : Type*} [Group G] {M : Subgroup G}
    (hM : IsCoatom M) (hnM : ¬ M.Normal) {g : G}
    (hconj : M.map (MulAut.conj g).toMonoidHom = M) : g ∈ M := by
  by_contra hg
  have hnorm : M.Normal := by
    have hgt : M < Subgroup.normalizer M := by
      refine lt_of_le_of_ne Subgroup.le_normalizer ?_
      intro heq
      have hgN : g ∈ Subgroup.normalizer M := by
        intro x
        constructor
        · intro hx
          have : g * x * g⁻¹ ∈ M.map (MulAut.conj g).toMonoidHom := ⟨x, hx, rfl⟩
          rwa [hconj] at this
        · intro hx
          rw [← hconj] at hx
          rcases hx with ⟨y, hy, hyx⟩
          have h1 : g * y * g⁻¹ = g * x * g⁻¹ := hyx
          have : y = x := by
            calc
              y = g⁻¹ * (g * y * g⁻¹) * g := by group
              _ = g⁻¹ * (g * x * g⁻¹) * g := by rw [h1]
              _ = x := by group
          rwa [← this]
      rw [← heq] at hgN
      exact hg hgN
    have htop : Subgroup.normalizer M = ⊤ := hM.2 _ hgt
    constructor
    intro m hm k
    have hk : k ∈ Subgroup.normalizer M := htop ▸ trivial
    exact (hk m).mp hm
  exact hnM hnorm

lemma doubleCosetCond_bot_normal {G : Type} [Group G]
    (hdouble : DoubleCosetCond (⊥ : Subgroup G)) (M : Subgroup G) : M.Normal := by
  constructor
  intro m hm g
  obtain ⟨h, hh, m', hm', heq⟩ := doubleCosetCond_mul_mem (bot_le : ⊥ ≤ M) hdouble g⁻¹ m hm
  rw [Subgroup.mem_bot] at hh
  subst hh
  have hgm : g * m * g⁻¹ = m' := by
    calc
      g * m * g⁻¹ = g * (m * g⁻¹) := by group
      _ = g * (1 * g⁻¹ * m') := by rw [heq]
      _ = m' := by group
  rw [hgm]
  exact hm'

lemma doubleCosetCond_same_orbits {G : Type} [Group G] {H N M : Subgroup G}
    [N.Normal] (hNM : N ⊓ M = ⊥) (hHM : H ≤ M) (hdouble : DoubleCosetCond H)
    {n : G} (hn : n ∈ N) {m : G} (hm : m ∈ M) :
    ∃ h ∈ H, m * n * m⁻¹ = h * n * h⁻¹ := by
  obtain ⟨h, hh, m', hm', heq⟩ := doubleCosetCond_mul_mem hHM hdouble n m hm
  refine ⟨h, hh, ?_⟩
  have h1 : (m * n * m⁻¹)⁻¹ * (h * n * h⁻¹) = m * m'⁻¹ * h⁻¹ := by
    calc
      (m * n * m⁻¹)⁻¹ * (h * n * h⁻¹) = m * (m * n)⁻¹ * (h * n) * h⁻¹ := by group
      _ = m * (h * n * m')⁻¹ * (h * n) * h⁻¹ := by rw [heq]
      _ = m * m'⁻¹ * h⁻¹ := by group
  have hN1 : (m * n * m⁻¹)⁻¹ * (h * n * h⁻¹) ∈ N :=
    N.mul_mem (N.inv_mem (Subgroup.Normal.conj_mem ‹N.Normal› n hn m))
      (Subgroup.Normal.conj_mem ‹N.Normal› n hn h)
  have hM1 : m * m'⁻¹ * h⁻¹ ∈ M :=
    M.mul_mem (M.mul_mem hm (M.inv_mem hm')) (M.inv_mem (hHM hh))
  rw [← h1] at hM1
  have hbot : (m * n * m⁻¹)⁻¹ * (h * n * h⁻¹) ∈ (⊥ : Subgroup G) := hNM ▸ ⟨hN1, hM1⟩
  rw [Subgroup.mem_bot] at hbot
  exact eq_of_inv_mul_eq_one hbot

lemma index_modEq_one_of_prime_H {G : Type} [Group G] [Finite G] {H M : Subgroup G}
    {p : ℕ} [Fact p.Prime] (hcardH : Nat.card H = p)
    (hM : IsCoatom M) (hHM : H ≤ M) (hnM : ¬ M.Normal) (hdouble : DoubleCosetCond H) :
    M.index ≡ 1 [MOD p] := by
  have hpH : IsPGroup p H := IsPGroup.of_card (by rw [hcardH, pow_one])
  have hmod := hpH.card_modEq_card_fixedPoints (G ⧸ M)
  rw [← Subgroup.index_eq_card] at hmod
  have hfix : Nat.card (MulAction.fixedPoints H (G ⧸ M)) = 1 := by
    have huniq : ∀ x : MulAction.fixedPoints H (G ⧸ M), x = ⟨QuotientGroup.mk 1, fun h => by
        change (h : G) • (QuotientGroup.mk 1 : G ⧸ M) = QuotientGroup.mk 1
        rw [fixed_coset_iff]
        simpa using hHM h.2⟩ := by
      intro ⟨q, hq⟩
      ext
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      have hconj : H ≤ M.map (MulAut.conj g).toMonoidHom := by
        intro h hh
        have hfix_h : h • (QuotientGroup.mk g : G ⧸ M) = QuotientGroup.mk g := hq ⟨h, hh⟩
        have hg_mem : g⁻¹ * h * g ∈ M := (fixed_coset_iff M h g).mp hfix_h
        exact ⟨g⁻¹ * h * g, hg_mem, by change g * (g⁻¹ * h * g) * g⁻¹ = h; group⟩
      have hMeq := not_conj_of_doubleCosetCond hHM hdouble hconj
      have hgM : g ∈ M := normalizer_of_nonnormal_coatom hM hnM hMeq
      rw [QuotientGroup.eq]
      simpa using M.inv_mem hgM
    let _ : Unique (MulAction.fixedPoints H (G ⧸ M)) :=
      { default := ⟨QuotientGroup.mk 1, fun h => by
          change (h : G) • (QuotientGroup.mk 1 : G ⧸ M) = QuotientGroup.mk 1
          rw [fixed_coset_iff]
          simpa using hHM h.2⟩
        uniq := huniq }
    exact Nat.card_unique
  rwa [hfix] at hmod

/-! ### Section 2: Branches 1, 3, and 4 (General Finite Groups) -/

lemma branch1_all_normal {G : Type} [Group G] {H : Subgroup G}
    (hgen : ∃ x : G, H ⊔ Subgroup.zpowers x = ⊤)
    (hnorm : ∀ M : Subgroup G, IsCoatom M → H ≤ M → M.Normal) :
    ∃ x : G, ∀ M : Subgroup G, IsCoatom M → H ≤ M → ∀ p : G ⧸ M, x • p ≠ p := by
  obtain ⟨x, hx⟩ := hgen
  refine ⟨x, fun M hM hHM p hp => ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
  have hmem : g⁻¹ * x * g ∈ M := (fixed_coset_iff M x g).mp hp
  have hxM : x ∈ M := by
    have h := (hnorm M hM hHM).conj_mem _ hmem g
    simpa [mul_assoc] using h
  have htop : (⊤ : Subgroup G) ≤ M := hx ▸ sup_le hHM (Subgroup.zpowers_le.mpr hxM)
  exact hM.ne_top (top_le_iff.mp htop)

lemma branch4_abelian_normal_supplement {G : Type} [Group G] {H A : Subgroup G}
    [A.Normal] (hcomm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hsup : A ⊔ H = ⊤) (hgen : ∃ x : G, H ⊔ Subgroup.zpowers x = ⊤) :
    ∃ x : G, ∀ M : Subgroup G, IsCoatom M → H ≤ M → ∀ p : G ⧸ M, x • p ≠ p := by
  obtain ⟨x0, hx0⟩ := hgen
  have hx0_mem : x0 ∈ (A : Set G) * (H : Set G) := by
    rw [← Subgroup.normal_mul A H, hsup]
    trivial
  rcases hx0_mem with ⟨a, ha, h, hh, rfl⟩
  have hgen_a : H ⊔ Subgroup.zpowers a = ⊤ := by
    rw [eq_top_iff, ← hx0]
    refine sup_le le_sup_left (Subgroup.zpowers_le.mpr ?_)
    have ha_in : a ∈ H ⊔ Subgroup.zpowers a :=
      (le_sup_right : Subgroup.zpowers a ≤ H ⊔ Subgroup.zpowers a) (Subgroup.mem_zpowers a)
    have hh_in : h ∈ H ⊔ Subgroup.zpowers a :=
      (le_sup_left : H ≤ H ⊔ Subgroup.zpowers a) hh
    exact Subgroup.mul_mem _ ha_in hh_in
  refine ⟨a, fun M hM hHM p hp => ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
  have hmem : g⁻¹ * a * g ∈ M := (fixed_coset_iff M a g).mp hp
  have haM : a ∉ M := by
    intro h_in
    exact hM.ne_top (top_le_iff.mp (hgen_a ▸ sup_le hHM (Subgroup.zpowers_le.mpr h_in)))
  have hMA_norm : (M ⊓ A).Normal := by
    by_cases hAM : A ≤ M
    · rw [inf_eq_right.mpr hAM]
      infer_instance
    · have htop : A ⊔ M = ⊤ := hM.2 (A ⊔ M) (lt_of_le_of_ne le_sup_right
        (fun heq => hAM (le_sup_left.trans heq.symm.le)))
      constructor
      intro y hy k
      have hk : k ∈ (A : Set G) * (M : Set G) := by
        rw [← Subgroup.normal_mul A M, htop]
        trivial
      rcases hk with ⟨a', ha', m, hm, rfl⟩
      have hmy_A : m * y * m⁻¹ ∈ A := Subgroup.Normal.conj_mem ‹A.Normal› y hy.2 m
      have hmy_M : m * y * m⁻¹ ∈ M := M.mul_mem (M.mul_mem hm hy.1) (M.inv_mem hm)
      have heq : (a' * m) * y * (a' * m)⁻¹ = m * y * m⁻¹ := by
        calc
          (a' * m) * y * (a' * m)⁻¹ = a' * (m * y * m⁻¹) * a'⁻¹ := by group
          _ = (m * y * m⁻¹) * a' * a'⁻¹ := by rw [hcomm a' ha' _ hmy_A]
          _ = m * y * m⁻¹ := by group
      rw [heq]
      exact ⟨hmy_M, hmy_A⟩
  have hconj_MA : g⁻¹ * a * g ∈ M ⊓ A := ⟨hmem, Subgroup.Normal.conj_mem' ‹A.Normal› a ha g⟩
  have ha_MA : a ∈ M ⊓ A := by
    have h := hMA_norm.conj_mem _ hconj_MA g
    simpa [mul_assoc] using h
  exact haM ha_MA.1

lemma branch3_unique_nonnormal {G : Type} [Group G] [Finite G] {H M0 : Subgroup G}
    (hM0 : IsCoatom M0) (hHM0 : H ≤ M0) (hnM0 : ¬ M0.Normal)
    (huniq : ∀ M : Subgroup G, IsCoatom M → H ≤ M → ¬ M.Normal → M = M0)
    (hgen : ∃ x : G, H ⊔ Subgroup.zpowers x = ⊤) (hdouble : DoubleCosetCond H) :
    ∃ x : G, ∀ M : Subgroup G, IsCoatom M → H ≤ M → ∀ p : G ⧸ M, x • p ≠ p := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨x0, hx0⟩ := hgen
  let D : Subgroup G := ⨅ (N : Subgroup G) (_ : IsCoatom N ∧ H ≤ N ∧ N.Normal), N
  have hDnorm : D.Normal := by
    refine Subgroup.normal_iInf_normal (fun N => ?_)
    exact Subgroup.normal_iInf_normal (fun h => h.2.2)
  have hHD : H ≤ D := le_iInf fun N => le_iInf fun h => h.2.1
  have hDM0 : D ⊔ M0 = ⊤ := by
    by_contra hne
    have hle : D ≤ M0 := by
      by_contra hnle
      have hgt : M0 < D ⊔ M0 := lt_of_le_of_ne le_sup_right
        (fun h => hnle (le_sup_left.trans h.symm.le))
      exact hne (hM0.2 _ hgt)
    apply hnM0
    constructor
    intro m hm g
    have hcomm : g * m * g⁻¹ * m⁻¹ ∈ D := by
      refine Subgroup.mem_iInf.mpr fun N => Subgroup.mem_iInf.mpr fun h => ?_
      have _ : N.Normal := h.2.2
      exact comm_of_normal_coatom h.1 g m
    have h1 := M0.mul_mem (hle hcomm) hm
    simpa [mul_assoc] using h1
  let _ : Fintype D := Fintype.ofFinite D
  let _ : Fintype (G ⧸ M0) := Fintype.ofFinite (G ⧸ M0)
  have hcount_fiber : ∀ p : G ⧸ M0,
      (Finset.univ.filter (fun d : D => (x0 * (d : G)) • p = p)).card =
        Nat.card (D ⊓ M0 : Subgroup G) := by
    intro p
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
    have hex : ∃ d0 : D, g⁻¹ * (x0 * (d0 : G)) * g ∈ M0 := by
      have hmem : g⁻¹ * x0⁻¹ * g ∈ (D : Set G) * (M0 : Set G) := by
        rw [← Subgroup.normal_mul D M0, hDM0]
        trivial
      rcases hmem with ⟨d', hd', m, hm, heq⟩
      refine ⟨⟨g * d' * g⁻¹, hDnorm.conj_mem d' hd' g⟩, ?_⟩
      have : g⁻¹ * (x0 * (g * d' * g⁻¹)) * g = m⁻¹ := by
        calc
          g⁻¹ * (x0 * (g * d' * g⁻¹)) * g = (g⁻¹ * x0⁻¹ * g)⁻¹ * d' := by group
          _ = (d' * m)⁻¹ * d' := by rw [← heq]
          _ = m⁻¹ * (d'⁻¹ * d') := by group
          _ = m⁻¹ := by group
      rw [this]
      exact M0.inv_mem hm
    obtain ⟨d0, hd0⟩ := hex
    have hcard_eq : (Finset.univ.filter (fun d : D =>
        (x0 * (d : G)) • (QuotientGroup.mk g : G ⧸ M0) = QuotientGroup.mk g)).card =
        Nat.card {d : D // g⁻¹ * (x0 * (d : G)) * g ∈ M0} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fixed_coset_iff M0 (x0 * (d : G)) g
    rw [hcard_eq]
    refine Nat.card_congr
      { toFun := fun d =>
          ⟨g⁻¹ * ((d0 : G)⁻¹ * (d.1 : G)) * g,
            hDnorm.conj_mem' _ (D.mul_mem (D.inv_mem d0.2) d.1.2) g,
            by
              have h1 := M0.mul_mem (M0.inv_mem hd0) d.2
              simpa [mul_assoc] using h1⟩
        invFun := fun y =>
          ⟨⟨(d0 : G) * (g * y.1 * g⁻¹), D.mul_mem d0.2 (hDnorm.conj_mem y.1 y.2.1 g)⟩,
            by
              have h1 := M0.mul_mem hd0 y.2.2
              simpa [mul_assoc] using h1⟩
        left_inv := fun d => by ext; simp [mul_assoc]
        right_inv := fun y => by ext; simp [mul_assoc] }
  have hsum : ∑ d : D, (Finset.univ.filter (fun p : G ⧸ M0 => (x0 * (d : G)) • p = p)).card =
      Fintype.card D := by
    have hswap : ∑ d : D, (Finset.univ.filter (fun p : G ⧸ M0 => (x0 * (d : G)) • p = p)).card =
        ∑ p : G ⧸ M0, (Finset.univ.filter (fun d : D => (x0 * (d : G)) • p = p)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    simp_rw [hcount_fiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
    have hprod := card_sup_mul_card_inf M0 D
    rw [sup_comm, hDM0, Subgroup.card_top, inf_comm] at hprod
    have hidx := Subgroup.index_mul_card M0
    have h1 : M0.index * Nat.card (D ⊓ M0 : Subgroup G) * Nat.card M0 =
        Nat.card D * Nat.card M0 := by
      calc
        M0.index * Nat.card (D ⊓ M0 : Subgroup G) * Nat.card M0
            = (M0.index * Nat.card M0) * Nat.card (D ⊓ M0 : Subgroup G) := by ring
        _ = Nat.card G * Nat.card (D ⊓ M0 : Subgroup G) := by rw [hidx]
        _ = Nat.card M0 * Nat.card D := hprod
        _ = Nat.card D * Nat.card M0 := by ring
    have h2 : M0.index * Nat.card (D ⊓ M0 : Subgroup G) = Nat.card D :=
      Nat.eq_of_mul_eq_mul_right Nat.card_pos h1
    rw [h2, Nat.card_eq_fintype_card]
  have hex2 : ∃ d1 : D, 2 ≤ (Finset.univ.filter (fun p : G ⧸ M0 => (x0 * (d1 : G)) • p = p)).card := by
    have hg_ex : ∃ g : G, g ∉ M0 := by
      by_contra hall
      push Not at hall
      exact hM0.ne_top (eq_top_iff.mpr fun g _ => hall g)
    obtain ⟨g, hg⟩ := hg_ex
    have hm1_ex : ∃ d2 : D, x0 * (d2 : G) ∈ M0 := by
      have hmem : x0⁻¹ ∈ (D : Set G) * (M0 : Set G) := by
        rw [← Subgroup.normal_mul D M0, hDM0]
        trivial
      rcases hmem with ⟨d2, hd2, m1, hm1, heq⟩
      refine ⟨⟨d2, hd2⟩, ?_⟩
      have : x0 * d2 = m1⁻¹ := by
        calc
          x0 * d2 = (x0⁻¹)⁻¹ * d2 := by group
          _ = (d2 * m1)⁻¹ * d2 := by rw [← heq]
          _ = m1⁻¹ * (d2⁻¹ * d2) := by group
          _ = m1⁻¹ := by group
      rw [this]
      exact M0.inv_mem hm1
    obtain ⟨d2, hd2⟩ := hm1_ex
    obtain ⟨h, hh, m2, hm2, heq⟩ := doubleCosetCond_mul_mem hHM0 hdouble g (x0 * (d2 : G)) hd2
    let d1 : D := ⟨x0⁻¹ * h⁻¹ * x0 * (d2 : G),
      D.mul_mem (hDnorm.conj_mem' h⁻¹ (D.inv_mem (hHD hh)) x0) d2.2⟩
    have hx0d1 : x0 * (d1 : G) = h⁻¹ * (x0 * (d2 : G)) := by
      change x0 * (x0⁻¹ * h⁻¹ * x0 * (d2 : G)) = h⁻¹ * (x0 * (d2 : G))
      group
    have hx0d1_M0 : x0 * (d1 : G) ∈ M0 := by
      rw [hx0d1]
      exact M0.mul_mem (M0.inv_mem (hHM0 hh)) hd2
    have hx0d1_gM0 : g⁻¹ * (x0 * (d1 : G)) * g ∈ M0 := by
      have : g⁻¹ * (x0 * (d1 : G)) * g = m2 := by
        rw [hx0d1]
        calc
          g⁻¹ * (h⁻¹ * (x0 * (d2 : G))) * g = g⁻¹ * h⁻¹ * (x0 * (d2 : G) * g) := by group
          _ = g⁻¹ * h⁻¹ * (h * g * m2) := by rw [heq]
          _ = m2 := by group
      rw [this]
      exact hm2
    refine ⟨d1, ?_⟩
    have hp1 : (QuotientGroup.mk 1 : G ⧸ M0) ∈
        Finset.univ.filter (fun p : G ⧸ M0 => (x0 * (d1 : G)) • p = p) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [fixed_coset_iff]
      simpa using hx0d1_M0
    have hp2 : (QuotientGroup.mk g : G ⧸ M0) ∈
        Finset.univ.filter (fun p : G ⧸ M0 => (x0 * (d1 : G)) • p = p) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (fixed_coset_iff M0 (x0 * (d1 : G)) g).mpr hx0d1_gM0
    have hne : (QuotientGroup.mk 1 : G ⧸ M0) ≠ QuotientGroup.mk g := by
      intro heq'
      rw [QuotientGroup.eq] at heq'
      simpa using hg (by simpa using heq')
    have hsub : ({QuotientGroup.mk 1, QuotientGroup.mk g} : Finset (G ⧸ M0)) ⊆
        Finset.univ.filter (fun p : G ⧸ M0 => (x0 * (d1 : G)) • p = p) := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact hp1
      · exact hp2
    calc
      2 = ({QuotientGroup.mk 1, QuotientGroup.mk g} : Finset (G ⧸ M0)).card :=
        (Finset.card_pair hne).symm
      _ ≤ _ := Finset.card_le_card hsub
  obtain ⟨d1, hd1⟩ := hex2
  have hex0 : ∃ d : D, (Finset.univ.filter (fun p : G ⧸ M0 => (x0 * (d : G)) • p = p)).card = 0 := by
    by_contra hall
    push Not at hall
    have hge1 : ∀ d : D, 1 ≤ (Finset.univ.filter (fun p : G ⧸ M0 => (x0 * (d : G)) • p = p)).card :=
      fun d => Nat.pos_of_ne_zero (hall d)
    have hlt : Fintype.card D < ∑ d : D,
        (Finset.univ.filter (fun p : G ⧸ M0 => (x0 * (d : G)) • p = p)).card := by
      have h1 : Fintype.card D = ∑ _d : D, (1 : ℕ) := by simp
      rw [h1]
      exact Finset.sum_lt_sum (fun d _ => hge1 d) ⟨d1, Finset.mem_univ d1, hd1⟩
    omega
  obtain ⟨d, hd⟩ := hex0
  refine ⟨x0 * (d : G), fun M hM hHM p hp => ?_⟩
  by_cases hMn : M.Normal
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
    have hmem : g⁻¹ * (x0 * (d : G)) * g ∈ M := (fixed_coset_iff M (x0 * (d : G)) g).mp hp
    have hx0d_M : x0 * (d : G) ∈ M := by
      have h := hMn.conj_mem _ hmem g
      simpa [mul_assoc] using h
    have hd_M : (d : G) ∈ M := (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp d.2 M)) ⟨hM, hHM, hMn⟩
    have hx0_M : x0 ∈ M := by
      have h := M.mul_mem hx0d_M (M.inv_mem hd_M)
      simpa [mul_assoc] using h
    exact hM.ne_top (top_le_iff.mp (hx0 ▸ sup_le hHM (Subgroup.zpowers_le.mpr hx0_M)))
  · have heqM : M = M0 := huniq M hM hHM hMn
    subst heqM
    have hmem : p ∈ Finset.univ.filter (fun q : G ⧸ M => (x0 * (d : G)) • q = q) := by
      simp [hp]
    have hpos : 0 < (Finset.univ.filter (fun q : G ⧸ M => (x0 * (d : G)) • q = q)).card :=
      Finset.card_pos.mpr ⟨p, hmem⟩
    omega

/-! ### Section 3: Solvability for |G| ≤ 100 and Simple Order 60 -/

lemma sign_fpf_involution : ∀ (m : ℕ) {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α), Fintype.card α = 2 * m →
    (∀ x, σ (σ x) = x) → (∀ x, σ x ≠ x) → Equiv.Perm.sign σ = (-1 : ℤˣ) ^ m
  | 0, α, _, _, σ, hcard, _, _ => by
      have _ : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard
      have h1 : σ = 1 := by ext x; exact IsEmpty.elim ‹IsEmpty α› x
      simp [h1]
  | m + 1, α, _, _, σ, hcard, hinv, hfpf => by
      have hpos : 0 < Fintype.card α := by omega
      obtain ⟨a⟩ := Fintype.card_pos_iff.mp hpos
      let b := σ a
      have hab : a ≠ b := (hfpf a).symm
      let τ : Equiv.Perm α := Equiv.swap a b
      let ρ : Equiv.Perm α := τ * σ
      have hρa : ρ a = a := by
        change τ (σ a) = a
        exact Equiv.swap_apply_right a b
      have hρb : ρ b = b := by
        change τ (σ (σ a)) = b
        rw [hinv a]
        exact Equiv.swap_apply_left a b
      let P : α → Prop := fun x => x ≠ a ∧ x ≠ b
      have hρP : ∀ x, P (ρ x) ↔ P x := by
        intro x
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun hxa => h1 (by rw [hxa, hρa]), fun hxb => h2 (by rw [hxb, hρb])⟩
        · rintro ⟨h1, h2⟩
          refine ⟨fun h => h1 (ρ.injective (h.trans hρa.symm)),
            fun h => h2 (ρ.injective (h.trans hρb.symm))⟩
      have hρ_other : ∀ x, P x → ρ x = σ x := by
        intro x ⟨hxa, hxb⟩
        have h1 : σ x ≠ a := fun h => hxb (by rw [← hinv x, h])
        have h2 : σ x ≠ b := fun h => hxa (σ.injective h)
        change Equiv.swap a b (σ x) = σ x
        exact Equiv.swap_apply_of_ne_of_ne h1 h2
      let σ' : Equiv.Perm {x : α // P x} :=
        { toFun := fun x => ⟨ρ x.1, (hρP x.1).mpr x.2⟩
          invFun := fun x => ⟨ρ⁻¹ x.1, (hρP (ρ⁻¹ x.1)).mp (by simpa using x.2)⟩
          left_inv := fun x => by ext; simp
          right_inv := fun x => by ext; simp }
      have hof : Equiv.Perm.ofSubtype σ' = ρ := by
        ext x
        by_cases hx : P x
        · simp [Equiv.Perm.ofSubtype_apply_of_mem _ hx, σ']
        · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hx]
          have hdisj : x = a ∨ x = b := by
            by_contra h
            push Not at h
            exact hx h
          rcases hdisj with rfl | rfl
          · exact hρa.symm
          · exact hρb.symm
      have hcard' : Fintype.card {x : α // P x} = 2 * m := by
        have h1 : Fintype.card {x : α // P x} = (Finset.univ.filter P).card :=
          Fintype.card_subtype P
        have h2 : Finset.univ.filter P = Finset.univ \ {a, b} := by
          ext x
          simp [P]
        rw [h1, h2, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
          Finset.card_pair hab, hcard]
        omega
      have hinv' : ∀ x : {x : α // P x}, σ' (σ' x) = x := by
        intro x
        ext
        change ρ (ρ x.1) = x.1
        rw [hρ_other x.1 x.2, hρ_other (σ x.1) ((hρP x.1).mpr x.2 |> fun h => by
          rwa [hρ_other x.1 x.2] at h), hinv x.1]
      have hfpf' : ∀ x : {x : α // P x}, σ' x ≠ x := by
        intro x h
        have h1 : ρ x.1 = x.1 := congrArg Subtype.val h
        rw [hρ_other x.1 x.2] at h1
        exact hfpf x.1 h1
      have hih := sign_fpf_involution m σ' hcard' hinv' hfpf'
      have hsign_ρ : Equiv.Perm.sign ρ = (-1 : ℤˣ) ^ m := by
        rw [← hof, Equiv.Perm.sign_ofSubtype, hih]
      have hsign_τ : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hab
      have hmul : Equiv.Perm.sign ρ = Equiv.Perm.sign τ * Equiv.Perm.sign σ :=
        Equiv.Perm.sign_mul τ σ
      rw [hsign_ρ, hsign_τ] at hmul
      calc
        Equiv.Perm.sign σ = (-1 : ℤˣ) * ((-1 : ℤˣ) * Equiv.Perm.sign σ) := by simp
        _ = (-1 : ℤˣ) * (-1 : ℤˣ) ^ m := by rw [← hmul]
        _ = (-1 : ℤˣ) ^ (m + 1) := by rw [pow_succ']

lemma not_simple_of_two_mul_odd {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    {m : ℕ} (hcard : Nat.card G = 2 * m) (hodd : m % 2 = 1) (hm : 1 < m) : False := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have h2dvd : 2 ∣ Fintype.card G := by
    rw [← Nat.card_eq_fintype_card, hcard]
    exact dvd_mul_right 2 m
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card 2 h2dvd
  have ht2 : t * t = 1 := by
    have : t ^ 2 = 1 := by rw [← ht]; exact pow_orderOf_eq_one t
    simpa [pow_two] using this
  have htne : t ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at ht
    omega
  let φ : G →* Equiv.Perm G := MulAction.toPermHom G G
  let ψ : G →* ℤˣ := Equiv.Perm.sign.comp φ
  have hsign : ψ t = -1 := by
    have h1 := sign_fpf_involution m (φ t) (by rw [← Nat.card_eq_fintype_card, hcard])
      (fun x => by change t * (t * x) = x; rw [← mul_assoc, ht2, one_mul])
      (fun x h => htne (mul_right_cancel (show t * x = 1 * x by simpa [φ] using h)))
    change Equiv.Perm.sign (φ t) = -1
    rw [h1]
    have hodd' : Odd m := Nat.odd_iff.mpr hodd
    exact hodd'.neg_one_pow
  have hker_ne_top : ψ.ker ≠ ⊤ := by
    intro htop
    have : t ∈ ψ.ker := htop ▸ trivial
    change ψ t = 1 at this
    rw [hsign] at this
    exact absurd this (by decide)
  have hker_eq_bot : ψ.ker = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker ψ.normal_ker).resolve_right hker_ne_top
  have hinj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hker_eq_bot
  have hle : Nat.card G ≤ Nat.card ℤˣ := Nat.card_le_card_of_injective ψ hinj
  have hZ : Nat.card ℤˣ = 2 := by
    rw [Nat.card_eq_fintype_card]
    decide
  omega

lemma not_simple_of_sylow_bound {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    {p a m : ℕ} (hp : p.Prime) (hcard : Nat.card G = p ^ a * m)
    (hndvd : ¬ p ∣ m) (hm : 1 < m) (ha : 0 < a) :
    ∃ d : ℕ, d ∣ m ∧ 1 < d ∧ d % p = 1 ∧ Nat.card G ∣ d.factorial := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  have hfac : (Nat.card G).factorization p = a := by
    rw [hcard, Nat.factorization_mul (pow_ne_zero a hp.ne_zero) (by omega),
      Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
  have hPcard : Nat.card P.toSubgroup = p ^ a := by
    rw [Sylow.card_eq_multiplicity P, hfac]
  have hPidx : P.toSubgroup.index = m := by
    have hmul := Subgroup.index_mul_card P.toSubgroup
    rw [hPcard, hcard] at hmul
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos a) (by rw [hmul, mul_comm])
  let d := Nat.card (Sylow p G)
  have hdvd : d ∣ m := hPidx ▸ Sylow.card_dvd_index P
  have hmod : d % p = 1 := by
    have h := card_sylow_modEq_one p G
    change d % p = 1 % p at h
    rwa [Nat.mod_eq_of_lt hp.one_lt] at h
  have hd_gt1 : 1 < d := by
    have hd_pos : 0 < d := Nat.card_pos
    by_contra hle
    have hd1 : d = 1 := by omega
    have _ : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp hd1).1
    have hPnorm : P.toSubgroup.Normal := Sylow.normal_of_subsingleton P
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup hPnorm with hbot | htop
    · have : Nat.card P.toSubgroup = 1 := by rw [hbot]; exact Subgroup.card_bot
      have : 1 < p ^ a := one_lt_pow₀ hp.one_lt (by omega)
      omega
    · have : Nat.card P.toSubgroup = Nat.card G := by rw [htop]; exact Subgroup.card_top
      have : p ^ a < p ^ a * m := lt_mul_of_one_lt_right (pow_pos hp.pos a) hm
      omega
  let ψ : G →* Equiv.Perm (Sylow p G) := MulAction.toPermHom G (Sylow p G)
  have hker_ne_top : ψ.ker ≠ ⊤ := by
    intro htop
    have _ : Nontrivial (Sylow p G) := Finite.one_lt_card_iff_nontrivial.mp hd_gt1
    obtain ⟨Q1, Q2, hne⟩ := exists_pair_ne (Sylow p G)
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G Q1 Q2
    have hg : g ∈ ψ.ker := htop ▸ trivial
    have h1 : ψ g = 1 := hg
    have : g • Q1 = Q1 := by
      change (ψ g) Q1 = Q1
      rw [h1]
      rfl
    exact hne this.symm
  have hker_bot : ψ.ker = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker ψ.normal_ker).resolve_right hker_ne_top
  have hinj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hker_bot
  have hcard_range : Nat.card ψ.range = Nat.card G :=
    Nat.card_congr (Equiv.ofBijective (ψ.rangeRestrict) ⟨fun a b h => hinj (congrArg Subtype.val h),
      ψ.rangeRestrict_surjective⟩).symm
  have hdvd_perm : Nat.card G ∣ Nat.card (Equiv.Perm (Sylow p G)) := by
    rw [← hcard_range]
    exact Subgroup.card_subgroup_dvd_card ψ.range
  have hperm_card : Nat.card (Equiv.Perm (Sylow p G)) = d.factorial := by
    let _ : Fintype (Sylow p G) := Fintype.ofFinite (Sylow p G)
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card]
  rw [hperm_card] at hdvd_perm
  exact ⟨d, hdvd, hd_gt1, hmod, hdvd_perm⟩

lemma not_simple_of_card_pq {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    {p a q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (ha : 0 < a)
    (hcard : Nat.card G = p ^ a * q)
    (honly : ∀ d : ℕ, d ∣ p ^ a → 1 < d → d % q = 1 → d = p ^ a) : False := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : Fact q.Prime := ⟨hq⟩
  have hndvd_q : ¬ q ∣ p ^ a := fun h => hpq ((hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow h))
  have hndvd_p : ¬ p ∣ q := fun h => hpq ((hq.dvd_iff_eq hp.ne_one).mp h).symm
  have hQcard_all : ∀ Q : Sylow q G, Nat.card Q.toSubgroup = q := by
    intro Q
    have hfac : (Nat.card G).factorization q = 1 := by
      rw [hcard, Nat.factorization_mul (pow_ne_zero a hp.ne_zero) hq.ne_zero,
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hndvd_q, zero_add,
        hq.factorization_self]
    rw [Sylow.card_eq_multiplicity Q, hfac, pow_one]
  have hnq_eq : Nat.card (Sylow q G) = p ^ a := by
    obtain ⟨Q0⟩ := (inferInstance : Nonempty (Sylow q G))
    have hQcard : Nat.card Q0.toSubgroup = q := hQcard_all Q0
    have hQidx : Q0.toSubgroup.index = p ^ a := by
      have hmul := Subgroup.index_mul_card Q0.toSubgroup
      rw [hQcard, hcard] at hmul
      exact Nat.eq_of_mul_eq_mul_right hq.pos hmul
    have hdvd : Nat.card (Sylow q G) ∣ p ^ a := hQidx ▸ Sylow.card_dvd_index Q0
    have hmod : Nat.card (Sylow q G) % q = 1 := by
      have h := card_sylow_modEq_one q G
      change Nat.card (Sylow q G) % q = 1 % q at h
      rwa [Nat.mod_eq_of_lt hq.one_lt] at h
    have hgt1 : 1 < Nat.card (Sylow q G) := by
      have hpos : 0 < Nat.card (Sylow q G) := Nat.card_pos
      by_contra hle
      have h1 : Nat.card (Sylow q G) = 1 := by omega
      have _ : Subsingleton (Sylow q G) := (Nat.card_eq_one_iff_unique.mp h1).1
      have hnorm : Q0.toSubgroup.Normal := Sylow.normal_of_subsingleton Q0
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal Q0.toSubgroup hnorm with hbot | htop
      · have : Nat.card Q0.toSubgroup = 1 := by rw [hbot]; exact Subgroup.card_bot
        have := hq.one_lt; omega
      · have htop_c : Nat.card Q0.toSubgroup = Nat.card G := by rw [htop]; exact Subgroup.card_top
        rw [hQcard, hcard] at htop_c
        have hpa : 1 < p ^ a := one_lt_pow₀ hp.one_lt (by omega)
        have hqp : 0 < q := hq.pos
        nlinarith
    exact honly _ hdvd hgt1 hmod
  let _ : Fintype (Sylow q G) := Fintype.ofFinite (Sylow q G)
  let S : Sylow q G → Finset G := fun Q => (Finset.univ.filter (· ∈ Q.toSubgroup)).erase 1
  have hScard : ∀ Q : Sylow q G, (S Q).card = q - 1 := by
    intro Q
    have h1 : (1 : G) ∈ Finset.univ.filter (· ∈ Q.toSubgroup) := by simp
    rw [Finset.card_erase_of_mem h1]
    have h2 : (Finset.univ.filter (· ∈ Q.toSubgroup)).card = Nat.card Q.toSubgroup := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    rw [h2, hQcard_all Q]
  have hSdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Sylow q G)) S := by
    intro Q1 _ Q2 _ hne
    change Disjoint (S Q1) (S Q2)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    have hinf_le : Q1.toSubgroup ⊓ Q2.toSubgroup ≤ Q1.toSubgroup := inf_le_left
    have hdvd1 : Nat.card (Q1.toSubgroup ⊓ Q2.toSubgroup : Subgroup G) ∣ q := by
      have h := Subgroup.card_dvd_of_le hinf_le
      rwa [hQcard_all Q1] at h
    have hgt1 : 1 < Nat.card (Q1.toSubgroup ⊓ Q2.toSubgroup : Subgroup G) := by
      have _ : Nontrivial (Q1.toSubgroup ⊓ Q2.toSubgroup : Subgroup G) :=
        ⟨⟨⟨x, hx1.2, hx2.2⟩, 1, fun h => hx1.1 (congrArg Subtype.val h)⟩⟩
      exact Finite.one_lt_card
    have heq_q : Nat.card (Q1.toSubgroup ⊓ Q2.toSubgroup : Subgroup G) = q :=
      (hq.eq_one_or_self_of_dvd _ hdvd1).resolve_left (by omega)
    have h1 : Q1.toSubgroup ⊓ Q2.toSubgroup = Q1.toSubgroup :=
      subgroup_eq_of_le_of_card_ge inf_le_left (by rw [hQcard_all Q1, heq_q])
    have h2 : Q1.toSubgroup ⊓ Q2.toSubgroup = Q2.toSubgroup :=
      subgroup_eq_of_le_of_card_ge inf_le_right (by rw [hQcard_all Q2, heq_q])
    exact hne (Sylow.ext (by rw [← h1, h2]))
  let U : Finset G := Finset.univ.biUnion S
  have hUcard : U.card = p ^ a * (q - 1) := by
    rw [Finset.card_biUnion hSdisj]
    simp_rw [hScard, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card, hnq_eq]
  have hUord : ∀ x ∈ U, orderOf x = q := by
    intro x hx
    simp only [U, Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.mem_erase,
      Finset.mem_filter] at hx
    rcases hx with ⟨Q, hxne, hxQ⟩
    have hdvd : orderOf x ∣ Nat.card Q.toSubgroup := by
      change orderOf ((⟨x, hxQ⟩ : Q.toSubgroup) : G) ∣ Nat.card Q.toSubgroup
      rw [Subgroup.orderOf_coe, Nat.card_eq_fintype_card]
      exact orderOf_dvd_card
    rw [hQcard_all Q] at hdvd
    have hne1 : orderOf x ≠ 1 := fun h => hxne (orderOf_eq_one_iff.mp h)
    exact (hq.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  have hPcard_all : ∀ R : Sylow p G, Nat.card R.toSubgroup = p ^ a := by
    intro R
    have hfac : (Nat.card G).factorization p = a := by
      rw [hcard, Nat.factorization_mul (pow_ne_zero a hp.ne_zero) hq.ne_zero,
        Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hndvd_p, add_zero]
    rw [Sylow.card_eq_multiplicity R, hfac]
  have hdisj_R : ∀ R : Sylow p G, Disjoint U (Finset.univ.filter (· ∈ R.toSubgroup)) := by
    intro R
    rw [Finset.disjoint_left]
    intro x hxU hxR
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxR
    have hord_q : orderOf x = q := hUord x hxU
    have hdvd : orderOf x ∣ Nat.card R.toSubgroup := by
      change orderOf ((⟨x, hxR⟩ : R.toSubgroup) : G) ∣ Nat.card R.toSubgroup
      rw [Subgroup.orderOf_coe, Nat.card_eq_fintype_card]
      exact orderOf_dvd_card
    rw [hPcard_all R, hord_q] at hdvd
    exact hndvd_q hdvd
  have hPset : Finset.univ.filter (· ∈ P.toSubgroup) = Finset.univ \ U := by
    have hsub : Finset.univ.filter (· ∈ P.toSubgroup) ⊆ Finset.univ \ U := by
      intro x hx
      rw [Finset.mem_sdiff]
      exact ⟨Finset.mem_univ x, Finset.disjoint_right.mp (hdisj_R P) hx⟩
    have hc1 : (Finset.univ.filter (· ∈ P.toSubgroup)).card = p ^ a := by
      rw [← hPcard_all P, Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    have hc2 : (Finset.univ \ U).card = p ^ a := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        ← Nat.card_eq_fintype_card, hcard, hUcard]
      have hq1 : 1 ≤ q := hq.one_lt.le
      have hle : p ^ a * (q - 1) ≤ p ^ a * q := Nat.mul_le_mul_left _ (Nat.sub_le q 1)
      zify [hq1, hle]
      ring
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hc1, hc2])
  have _ : Subsingleton (Sylow p G) := by
    refine ⟨fun R1 R2 => ?_⟩
    have hle_P : ∀ R : Sylow p G, R.toSubgroup ≤ P.toSubgroup := by
      intro R x hx
      have hx_notU : x ∉ U := Finset.disjoint_right.mp (hdisj_R R) (by simp [hx])
      have hx_mem : x ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx_notU⟩
      rw [← hPset] at hx_mem
      simpa using hx_mem
    have h1 : R1.toSubgroup = P.toSubgroup :=
      subgroup_eq_of_le_of_card_ge (hle_P R1) (by rw [hPcard_all R1, hPcard_all P])
    have h2 : R2.toSubgroup = P.toSubgroup :=
      subgroup_eq_of_le_of_card_ge (hle_P R2) (by rw [hPcard_all R2, hPcard_all P])
    exact Sylow.ext (h1.trans h2.symm)
  have hPnorm : P.toSubgroup.Normal := Sylow.normal_of_subsingleton P
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup hPnorm with hbot | htop
  · have hbot_c : Nat.card P.toSubgroup = 1 := by rw [hbot]; exact Subgroup.card_bot
    have hlt : 1 < p ^ a := one_lt_pow₀ hp.one_lt (by omega)
    rw [hPcard_all P] at hbot_c
    omega
  · have htop_c : Nat.card P.toSubgroup = Nat.card G := by rw [htop]; exact Subgroup.card_top
    rw [hPcard_all P, hcard] at htop_c
    have : p ^ a < p ^ a * q := lt_mul_of_one_lt_right (pow_pos hp.pos a) hq.one_lt
    omega

def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range p).all (fun d => decide (d < 2) || decide (p % d ≠ 0))

lemma prime_of_isPrimeB {p : ℕ} (h : isPrimeB p = true) : Nat.Prime p := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true] at h
  rw [Nat.prime_def_lt]
  refine ⟨h.1, fun m hmlt hmdvd => ?_⟩
  by_contra hm1
  have hm0 : m ≠ 0 := by intro h0; rw [h0, zero_dvd_iff] at hmdvd; omega
  rcases h.2 m hmlt with hlt2 | hmod
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hmdvd)

def isSimpleExcludedB (n : ℕ) : Bool :=
  decide (n ≤ 1) || decide (n = 60) || decide (n = 56) || decide (n = 80) ||
  (decide (n % 4 = 2) && decide (2 < n)) ||
  (List.range 101).any (fun p => isPrimeB p && (List.range 8).any (fun k => decide (n = p ^ k))) ||
  (List.range 101).any (fun p => isPrimeB p && (List.range 8).any (fun a =>
    (List.range 101).any (fun m =>
      decide (n = p ^ a * m) && decide (m % p ≠ 0) && decide (1 < m) && decide (0 < a) &&
      (List.range (m + 1)).all (fun d =>
        !(decide (m % d = 0) && decide (1 < d) && decide (d % p = 1)) ||
        (decide (d ≤ 4) && decide (d.factorial % n ≠ 0))))))

lemma isSimpleExcludedB_all : (List.range 101).all isSimpleExcludedB = true := by
  decide

lemma arith_simple_le_100 (n : ℕ) (hn : n ≤ 100) :
    n ≤ 1 ∨ n = 60 ∨ n = 56 ∨ n = 80 ∨ (n % 4 = 2 ∧ 2 < n) ∨
    (∃ p, Nat.Prime p ∧ ∃ k, n = p ^ k) ∨
    (∃ p a m, Nat.Prime p ∧ n = p ^ a * m ∧ ¬ p ∣ m ∧ 1 < m ∧ 0 < a ∧
      ∀ d, d ∣ m → 1 < d → d % p = 1 → ¬ n ∣ d.factorial) := by
  have h := List.all_eq_true.mp isSimpleExcludedB_all n (List.mem_range.mpr (by omega))
  simp only [isSimpleExcludedB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    Bool.and_eq_false_imp, decide_eq_false_iff_not] at h
  rcases h with (((((h1 | h60) | h56) | h80) | ⟨h4, h2⟩) | ⟨p, _, hpB, k, _, hk⟩) |
    ⟨p, _, hpB, a, _, m, _, ⟨⟨⟨hfac, hndvd⟩, hm⟩, ha⟩, hall⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h60)
  · exact Or.inr (Or.inr (Or.inl h56))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h80)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, h2⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, prime_of_isPrimeB hpB, k, hk⟩)))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨p, a, m, prime_of_isPrimeB hpB, hfac, fun hd => hndvd (Nat.mod_eq_zero_of_dvd hd), hm, ha, ?_⟩)))))
    intro d hdvd h1 hmod hd_fac
    have hd_le : d ≤ m := Nat.le_of_dvd (by omega) hdvd
    rcases hall d (by omega) with hfalse | ⟨_, hne⟩
    · exact hfalse ⟨Nat.mod_eq_zero_of_dvd hdvd, h1⟩ hmod
    · exact hne (Nat.mod_eq_zero_of_dvd hd_fac)

lemma isSolvable_or_simple_60 : ∀ n ≤ 100, ∀ (G : Type) [Group G] [Finite G],
    Nat.card G = n → Group.IsSolvable G ∨ (IsSimpleGroup G ∧ Nat.card G = 60) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn100 G _ _ hcard
    by_cases h1 : n ≤ 1
    · left
      have _ : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp (by omega)
      let _ : CommGroup G := { mul_comm := fun a b => Subsingleton.elim _ _ }
      infer_instance
    · by_cases hexN : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤
      · left
        obtain ⟨N, hNnorm, hNbot, hNtop⟩ := hexN
        have hN_gt1 : 1 < Nat.card N := by
          have _ : Nontrivial N := by
            by_contra hnt
            rw [not_nontrivial_iff_subsingleton] at hnt
            apply hNbot
            ext x
            simp only [Subgroup.mem_bot]
            exact ⟨fun hx => congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : N) 1),
              fun hx => hx ▸ N.one_mem⟩
          exact Finite.one_lt_card
        have hQ_gt1 : 1 < Nat.card (G ⧸ N) := by
          rw [← Subgroup.index_eq_card]
          by_contra hle
          have hpos : 0 < N.index := Nat.card_pos
          have hi1 : N.index = 1 := by omega
          exact hNtop (Subgroup.index_eq_one.mp hi1)
        have hmul : Nat.card (G ⧸ N) * Nat.card N = n := by
          rw [← Subgroup.index_eq_card, Subgroup.index_mul_card, hcard]
        have hN_lt : Nat.card N < n := by nlinarith
        have hQ_lt : Nat.card (G ⧸ N) < n := by nlinarith
        have hN_le50 : Nat.card N ≤ 50 := by nlinarith
        have hQ_le50 : Nat.card (G ⧸ N) ≤ 50 := by nlinarith
        have hN_sol : Group.IsSolvable N :=
          (ih (Nat.card N) hN_lt (by omega) N rfl).resolve_right (fun h => by omega)
        have hQ_sol : Group.IsSolvable (G ⧸ N) :=
          (ih (Nat.card (G ⧸ N)) hQ_lt (by omega) (G ⧸ N) rfl).resolve_right (fun h => by omega)
        exact Group.isSolvable_of_ker_le_range N.subtype (QuotientGroup.mk' N)
          (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype])
      · push Not at hexN
        have _ : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
        have hsimple : IsSimpleGroup G :=
          IsSimpleGroup.mk fun N hN => by
            by_cases hb : N = ⊥
            · exact Or.inl hb
            · exact Or.inr (hexN N hN hb)
        rcases arith_simple_le_100 n hn100 with
          h0 | h60 | h56 | h80 | ⟨hmod4, hgt2⟩ |
          ⟨p, hp, k, hpow⟩ | ⟨p, a, m, hp, hfac, hndvd, hm, ha, hno⟩
        · omega
        · exact Or.inr ⟨hsimple, hcard.trans h60⟩
        · exact absurd (not_simple_of_card_pq Nat.prime_two (by decide : Nat.Prime 7)
            (by decide) (by omega) (a := 3) (by simpa using hcard.trans h56)
            (fun d hd h1 hm7 => by
              have hle : d ≤ 8 := Nat.le_of_dvd (by decide) hd
              interval_cases d <;> omega)) id
        · exact absurd (not_simple_of_card_pq Nat.prime_two (by decide : Nat.Prime 5)
            (by decide) (by omega) (a := 4) (by simpa using hcard.trans h80)
            (fun d hd h1 hm5 => by
              have hle : d ≤ 16 := Nat.le_of_dvd (by decide) hd
              interval_cases d <;> omega)) id
        · exact absurd (not_simple_of_two_mul_odd (m := n / 2)
            (by rw [hcard]; omega) (by omega) (by omega)) id
        · left
          have _ : Fact p.Prime := ⟨hp⟩
          have _ : Group.IsNilpotent G := (IsPGroup.of_card (hcard.trans hpow)).isNilpotent
          infer_instance
        · exfalso
          obtain ⟨d, hdvd, hd_gt1, hd_mod, hd_fac⟩ :=
            not_simple_of_sylow_bound hp (hcard.trans hfac) hndvd hm ha
          rw [hcard] at hd_fac
          exact hno d hdvd hd_gt1 hd_mod hd_fac

lemma card_A5_stab (p0 : Fin 5) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) =>
      Equiv.Perm.sign σ = 1 ∧ σ p0 = p0)).card = 12 := by
  revert p0
  decide

lemma card_A5_stab_ord3 (p0 : Fin 5) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) =>
      Equiv.Perm.sign σ = 1 ∧ σ p0 = p0)).filter (fun σ => σ ≠ 1 ∧ σ ^ 3 = 1)).card = 8 := by
  revert p0
  decide

lemma simple_60_contradiction {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hcard : Nat.card G = 60) {H M1 M2 : Subgroup G}
    (hM1 : IsCoatom M1) (hHM1 : H ≤ M1) (hnM1 : ¬ M1.Normal)
    (hM2 : IsCoatom M2) (hHM2 : H ≤ M2) (hnM2 : ¬ M2.Normal)
    (hne : M1 ≠ M2) (hdouble : DoubleCosetCond H) : False := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hindex_ge5 : ∀ M : Subgroup G, M ≠ ⊤ → 5 ≤ M.index := by
    intro M hMtop
    let ψ : G →* Equiv.Perm (G ⧸ M) := MulAction.toPermHom G (G ⧸ M)
    have hker_ne_top : ψ.ker ≠ ⊤ := by
      intro htop
      apply hMtop
      rw [eq_top_iff]
      intro g _
      have hg : g ∈ ψ.ker := htop ▸ trivial
      have hfix : g • (QuotientGroup.mk 1 : G ⧸ M) = QuotientGroup.mk 1 := by
        change (ψ g) (QuotientGroup.mk 1) = QuotientGroup.mk 1
        rw [show ψ g = 1 from hg]
        rfl
      simpa using (fixed_coset_iff M g 1).mp hfix
    have hker_bot : ψ.ker = ⊥ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker ψ.normal_ker).resolve_right hker_ne_top
    have hinj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hker_bot
    have hle : Nat.card G ≤ Nat.card (Equiv.Perm (G ⧸ M)) :=
      Nat.card_le_card_of_injective ψ hinj
    let _ : Fintype (G ⧸ M) := Fintype.ofFinite (G ⧸ M)
    have hperm : Nat.card (Equiv.Perm (G ⧸ M)) = M.index.factorial := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card,
        ← Subgroup.index_eq_card]
    rw [hperm, hcard] at hle
    by_contra hlt
    have : M.index ≤ 4 := by omega
    have : M.index.factorial ≤ 24 := by
      interval_cases M.index <;> decide
    omega
  have hcard_le12 : ∀ M : Subgroup G, M ≠ ⊤ → Nat.card M ≤ 12 := by
    intro M hMtop
    have h5 := hindex_ge5 M hMtop
    have hmul := Subgroup.index_mul_card M
    rw [hcard] at hmul
    nlinarith
  have hA4_props : ∀ M : Subgroup G, Nat.card M = 12 →
      (∀ K : Subgroup G, K ≤ M → Nat.card K ≠ 6) ∧
      (∀ K : Subgroup G, K ≤ M → Nat.card K = 4 →
        ∀ m ∈ M, ∀ k ∈ K, m * k * m⁻¹ ∈ K) := by
    intro M hMcard
    have hMidx : M.index = 5 := by
      have hmul := Subgroup.index_mul_card M
      rw [hMcard, hcard] at hmul
      omega
    let _ : Fintype (G ⧸ M) := Fintype.ofFinite (G ⧸ M)
    have hcard_q : Fintype.card (G ⧸ M) = 5 := by
      rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hMidx]
    let e5 : G ⧸ M ≃ Fin 5 := Fintype.equivFinOfCardEq hcard_q
    let ψ0 : G →* Equiv.Perm (G ⧸ M) := MulAction.toPermHom G (G ⧸ M)
    let ψ : G →* Equiv.Perm (Fin 5) :=
      { toFun := fun g => e5.permCongr (ψ0 g)
        map_one' := by ext i; simp [Equiv.permCongr_apply]
        map_mul' := fun a b => by ext i; simp [Equiv.permCongr_apply] }
    have hker_ne_top : ψ.ker ≠ ⊤ := by
      intro htop
      have hne1 : M ≠ ⊤ := by
        intro ht
        rw [ht, Subgroup.card_top] at hMcard
        omega
      have hex : ∃ g : G, g ∉ M := by
        by_contra hall; push Not at hall; exact hne1 (eq_top_iff.mpr fun g _ => hall g)
      obtain ⟨g, hg⟩ := hex
      have hmem : g ∈ ψ.ker := htop ▸ trivial
      have h1 : ψ g = 1 := hmem
      have h0 : ψ0 g = 1 := e5.permCongr.injective (by
        rw [show e5.permCongr (ψ0 g) = 1 from h1]
        ext i; simp [Equiv.permCongr_apply])
      have hfix : g • (QuotientGroup.mk 1 : G ⧸ M) = QuotientGroup.mk 1 := by
        change (ψ0 g) (QuotientGroup.mk 1) = QuotientGroup.mk 1
        rw [h0]; rfl
      exact hg (by simpa using (fixed_coset_iff M g 1).mp hfix)
    have hker_bot : ψ.ker = ⊥ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker ψ.normal_ker).resolve_right hker_ne_top
    have hinj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hker_bot
    have hsign_triv : ∀ g : G, Equiv.Perm.sign (ψ g) = 1 := by
      let sgn := Equiv.Perm.sign.comp ψ
      have hker_ne_bot : sgn.ker ≠ ⊥ := by
        intro hb
        have hinj_s := (MonoidHom.ker_eq_bot_iff sgn).mp hb
        have hle := Nat.card_le_card_of_injective sgn hinj_s
        have hZ : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
        omega
      have hker_top : sgn.ker = ⊤ :=
        (IsSimpleGroup.eq_bot_or_eq_top_of_normal sgn.ker sgn.normal_ker).resolve_left hker_ne_bot
      intro g
      have hmem : g ∈ sgn.ker := hker_top ▸ trivial
      exact hmem
    let p0 : Fin 5 := e5 (QuotientGroup.mk 1)
    let A5p0 : Finset (Equiv.Perm (Fin 5)) :=
      Finset.univ.filter (fun σ => Equiv.Perm.sign σ = 1 ∧ σ p0 = p0)
    have hA5p0_card : A5p0.card = 12 := card_A5_stab p0
    have hA5p0_ord3 : (A5p0.filter (fun σ => σ ≠ 1 ∧ σ ^ 3 = 1)).card = 8 :=
      card_A5_stab_ord3 p0
    have hM_in : ∀ m ∈ M, ψ m ∈ A5p0 := by
      intro m hm
      simp only [A5p0, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hsign_triv m, ?_⟩
      change e5 (m • (e5.symm p0)) = p0
      simp only [p0, Equiv.symm_apply_apply]
      congr 1
      rw [fixed_coset_iff]
      simpa using hm
    let _ : Fintype M := Fintype.ofFinite M
    have hM_bij : Finset.image (fun m : M => ψ m.1) Finset.univ = A5p0 := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro σ hσ
        rcases Finset.mem_image.mp hσ with ⟨m, _, rfl⟩
        exact hM_in m.1 m.2
      · rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (hinj h)),
          Finset.card_univ, ← Nat.card_eq_fintype_card, hMcard, hA5p0_card]
    have hM_ord3 : (Finset.univ.filter (fun m : M => m.1 ≠ 1 ∧ m.1 ^ 3 = 1)).card = 8 := by
      have himg : Finset.image (fun m : M => ψ m.1)
          (Finset.univ.filter (fun m : M => m.1 ≠ 1 ∧ m.1 ^ 3 = 1)) =
          A5p0.filter (fun σ => σ ≠ 1 ∧ σ ^ 3 = 1) := by
        ext σ
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨m, ⟨hne1, hpow3⟩, rfl⟩
          refine ⟨hM_in m.1 m.2, fun h => hne1 (hinj (by rw [h, map_one])), ?_⟩
          rw [← map_pow, hpow3, map_one]
        · rintro ⟨hσA, hne1, hpow3⟩
          rw [← hM_bij] at hσA
          rcases Finset.mem_image.mp hσA with ⟨m, _, rfl⟩
          refine ⟨m, ⟨fun h => hne1 (by rw [h, map_one]), ?_⟩, rfl⟩
          exact hinj (by rw [map_pow, map_one]; exact hpow3)
      rw [← Finset.card_image_of_injective _ (fun a b h => Subtype.ext (hinj h)), himg, hA5p0_ord3]
    constructor
    · intro K hKM hKcard
      have hKidx : (K.subgroupOf M).index = 2 := by
        have hmul := Subgroup.index_mul_card (K.subgroupOf M)
        have hc : Nat.card (K.subgroupOf M) = Nat.card K := by
          refine Nat.card_congr
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun x => ⟨⟨x.1, hKM x.2⟩, x.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [hc, hKcard, hMcard] at hmul
        omega
      have hKnorm_M : (K.subgroupOf M).Normal := Subgroup.normal_of_index_eq_two hKidx
      have hsq : ∀ m : M, m ^ 2 ∈ K.subgroupOf M := by
        intro m
        let q : M ⧸ K.subgroupOf M := QuotientGroup.mk m
        have hqcard : Nat.card (M ⧸ K.subgroupOf M) = 2 := by
          rw [← Subgroup.index_eq_card, hKidx]
        let _ : Fintype (M ⧸ K.subgroupOf M) := Fintype.ofFinite _
        have hq2 : q ^ 2 = 1 := by
          rw [← hqcard, Nat.card_eq_fintype_card]
          exact pow_card_eq_one
        have : (QuotientGroup.mk (m ^ 2) : M ⧸ K.subgroupOf M) = 1 := by
          simpa using hq2
        exact (QuotientGroup.eq_one_iff _).mp this
      have hsub : Finset.univ.filter (fun m : M => m.1 ≠ 1 ∧ m.1 ^ 3 = 1) ⊆
          Finset.univ.filter (fun m : M => m.1 ∈ K) := by
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        have h2 : (m ^ 2) ^ 2 ∈ K.subgroupOf M := hsq (m ^ 2)
        have h4 : m.1 ^ 4 = m.1 := by
          calc
            m.1 ^ 4 = m.1 ^ 3 * m.1 := by rw [pow_succ]
            _ = 1 * m.1 := by rw [hm.2]
            _ = m.1 := one_mul _
        have hmem : m.1 ^ 4 ∈ K := by
          have h2' : (m.1 ^ 2) ^ 2 ∈ K := by
            change ((m ^ 2) ^ 2).1 ∈ K at h2
            simpa using h2
          rwa [← pow_mul] at h2'
        rwa [h4] at hmem
      have hle := Finset.card_le_card hsub
      let _ : Fintype K := Fintype.ofFinite K
      have hcK : (Finset.univ.filter (fun m : M => m.1 ∈ K)).card = 6 := by
        rw [← hKcard, Nat.card_eq_fintype_card, ← Fintype.card_subtype]
        exact Fintype.card_congr
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun x => ⟨⟨x.1, hKM x.2⟩, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      omega
    · intro K hKM hKcard
      let _ : Fintype K := Fintype.ofFinite K
      have hdisj : ∀ m : M, m.1 ∈ K → ¬ (m.1 ≠ 1 ∧ m.1 ^ 3 = 1) := by
        intro m hm ⟨hne1, h3⟩
        have h4 : m.1 ^ 4 = 1 := by
          have h1 : (⟨m.1, hm⟩ : K) ^ Fintype.card K = 1 := pow_card_eq_one
          rw [← Nat.card_eq_fintype_card, hKcard] at h1
          exact congrArg Subtype.val h1
        have : m.1 = 1 := by
          calc
            m.1 = 1 * m.1 := (one_mul _).symm
            _ = m.1 ^ 3 * m.1 := by rw [h3]
            _ = m.1 ^ 4 := (pow_succ m.1 3).symm
            _ = 1 := h4
        exact hne1 this
      have hsub : Finset.univ.filter (fun m : M => m.1 ∈ K) ⊆
          Finset.univ.filter (fun m : M => ¬ (m.1 ≠ 1 ∧ m.1 ^ 3 = 1)) := by
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        exact hdisj m hm
      have hcK : (Finset.univ.filter (fun m : M => m.1 ∈ K)).card = 4 := by
        rw [← hKcard, Nat.card_eq_fintype_card, ← Fintype.card_subtype]
        exact Fintype.card_congr
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun x => ⟨⟨x.1, hKM x.2⟩, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      have hcNot3 : (Finset.univ.filter (fun m : M => ¬ (m.1 ≠ 1 ∧ m.1 ^ 3 = 1))).card = 4 := by
        have hadd := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset M)) (p := fun m : M => m.1 ≠ 1 ∧ m.1 ^ 3 = 1)
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hMcard, hM_ord3] at hadd
        omega
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcK, hcNot3])
      intro m hm k hk
      have hk_in : (⟨k, hKM hk⟩ : M) ∈ Finset.univ.filter (fun x : M => ¬ (x.1 ≠ 1 ∧ x.1 ^ 3 = 1)) := by
        rw [← heq]; simp [hk]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk_in
      have hconj_in : (⟨m * k * m⁻¹, M.mul_mem (M.mul_mem hm (hKM hk)) (M.inv_mem hm)⟩ : M) ∈
          Finset.univ.filter (fun x : M => ¬ (x.1 ≠ 1 ∧ x.1 ^ 3 = 1)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rintro ⟨hne1, h3⟩
        apply hk_in
        refine ⟨fun h1 => hne1 (by simp [h1]), ?_⟩
        have hconj3 : m * k ^ 3 * m⁻¹ = 1 := by
          rw [← conj_pow, h3]
        calc
          k ^ 3 = m⁻¹ * (m * k ^ 3 * m⁻¹) * m := by group
          _ = m⁻¹ * 1 * m := by rw [hconj3]
          _ = 1 := by group
      rw [← heq] at hconj_in
      simpa using hconj_in
  have hH_ne_bot : H ≠ ⊥ := by
    intro hb
    rw [hb] at hdouble
    exact hnM1 (doubleCosetCond_bot_normal hdouble M1)
  have hH_gt1 : 1 < Nat.card H := by
    have _ : Nontrivial H := by
      by_contra hnt
      rw [not_nontrivial_iff_subsingleton] at hnt
      apply hH_ne_bot
      ext x
      simp only [Subgroup.mem_bot]
      exact ⟨fun hx => congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : H) 1),
        fun hx => hx ▸ H.one_mem⟩
    exact Finite.one_lt_card
  have hH_lt1 : Nat.card H < Nat.card M1 := by
    have hlt : H < M1 := lt_of_le_of_ne hHM1 fun heq => by
      subst heq
      have h21 : M2 ≤ H := (isCoatom_iff_ge_of_le.mp hM1).2 M2 hM2.ne_top hHM2
      exact hne (le_antisymm hHM2 h21)
    by_contra hge
    exact hlt.ne (subgroup_eq_of_le_of_card_ge hlt.le (by omega))
  have hH_lt2 : Nat.card H < Nat.card M2 := by
    have hlt : H < M2 := lt_of_le_of_ne hHM2 fun heq => by
      subst heq
      have h12 : M1 ≤ H := (isCoatom_iff_ge_of_le.mp hM2).2 M1 hM1.ne_top hHM1
      exact hne (le_antisymm h12 hHM1)
    by_contra hge
    exact hlt.ne (subgroup_eq_of_le_of_card_ge hlt.le (by omega))
  have hM1_le12 : Nat.card M1 ≤ 12 := hcard_le12 M1 hM1.ne_top
  have hM2_le12 : Nat.card M2 ≤ 12 := hcard_le12 M2 hM2.ne_top
  have hM1_dvd : Nat.card M1 ∣ 60 := hcard ▸ Subgroup.card_subgroup_dvd_card M1
  have hM2_dvd : Nat.card M2 ∣ 60 := hcard ▸ Subgroup.card_subgroup_dvd_card M2
  have hH_dvd1 : Nat.card H ∣ Nat.card M1 := Subgroup.card_dvd_of_le hHM1
  have hH_dvd2 : Nat.card H ∣ Nat.card M2 := Subgroup.card_dvd_of_le hHM2
  have hnorm_both : (∀ m ∈ M1, ∀ h ∈ H, m * h * m⁻¹ ∈ H) →
      (∀ m ∈ M2, ∀ h ∈ H, m * h * m⁻¹ ∈ H) → False := by
    intro h1 h2
    have hsup : M1 ⊔ M2 = ⊤ := hM1.2 (M1 ⊔ M2) (lt_of_le_of_ne le_sup_left
      fun heq => hne (le_antisymm ((isCoatom_iff_ge_of_le.mp hM2).2 M1 hM1.ne_top
        (le_sup_right.trans heq.symm.le)) (le_sup_right.trans heq.symm.le)))
    have hle_norm : M1 ⊔ M2 ≤ Subgroup.normalizer H := sup_le
      (fun m hm x => ⟨fun hx => h1 m hm x hx, fun hx => by
        have := h1 m⁻¹ (M1.inv_mem hm) (m * x * m⁻¹) hx
        simpa [mul_assoc] using this⟩)
      (fun m hm x => ⟨fun hx => h2 m hm x hx, fun hx => by
        have := h2 m⁻¹ (M2.inv_mem hm) (m * x * m⁻¹) hx
        simpa [mul_assoc] using this⟩)
    have hHnorm : H.Normal := by
      constructor
      intro h hh g
      have hg : g ∈ Subgroup.normalizer H := hle_norm (hsup ▸ trivial)
      exact (hg h).mp hh
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H hHnorm with hb | ht
    · exact hH_ne_bot hb
    · rw [ht, Subgroup.card_top, hcard] at hH_lt1
      omega
  have hnorm_idx2 : ∀ M : Subgroup G, H ≤ M → Nat.card M = 2 * Nat.card H →
      ∀ m ∈ M, ∀ h ∈ H, m * h * m⁻¹ ∈ H := by
    intro M hHM h2
    have hidx : (H.subgroupOf M).index = 2 := by
      have hmul := Subgroup.index_mul_card (H.subgroupOf M)
      have hc : Nat.card (H.subgroupOf M) = Nat.card H :=
        Nat.card_congr
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun x => ⟨⟨x.1, hHM x.2⟩, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [hc, h2] at hmul
      have hpos : 0 < Nat.card H := Nat.card_pos
      nlinarith
    have hN := Subgroup.normal_of_index_eq_two hidx
    intro m hm h hh
    exact hN.conj_mem ⟨h, hHM hh⟩ hh ⟨m, hm⟩
  have hH_le6 : Nat.card H ≤ 6 := by
    rcases hH_dvd1 with ⟨k, hk⟩
    have : 2 ≤ k := by nlinarith
    nlinarith
  interval_cases hH : Nat.card H
  · have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hM_odd : ∀ M : Subgroup G, IsCoatom M → H ≤ M → ¬ M.Normal →
        Nat.card M ∣ 60 → Nat.card M ≤ 12 → 2 < Nat.card M → Nat.card M = 4 := by
      intro M hM hHM hnM hMdvd hMle hMgt
      have hmod := index_modEq_one_of_prime_H hH hM hHM hnM hdouble
      have hmul := Subgroup.index_mul_card M
      rw [hcard] at hmul
      have h2dvd : 2 ∣ Nat.card M := hH ▸ Subgroup.card_dvd_of_le hHM
      change M.index % 2 = 1 % 2 at hmod
      have hM_cases : Nat.card M = 4 ∨ Nat.card M = 12 := by
        interval_cases hMc : Nat.card M <;> omega
      rcases hM_cases with h4 | h12
      · exact h4
      · have hg_ex : ∃ g : G, g ∉ M := by
          by_contra hall; push Not at hall; exact hM.ne_top (eq_top_iff.mpr fun g _ => hall g)
        obtain ⟨g, hg⟩ := hg_ex
        let Mg : Subgroup G := M.map (MulAut.conj g).toMonoidHom
        have hI_lt : M ⊓ Mg < M := by
          refine lt_of_le_of_ne inf_le_left fun heq => ?_
          have hle : M ≤ Mg := heq ▸ inf_le_right
          have hc : Nat.card Mg = Nat.card M :=
            Nat.card_congr (Subgroup.equivMapOfInjective M (MulAut.conj g).toMonoidHom
              (MulAut.conj g).injective).symm.toEquiv
          have hMg_eq : Mg = M := (subgroup_eq_of_le_of_card_ge hle hc.le).symm
          exact hg (normalizer_of_nonnormal_coatom hM hnM hMg_eq)
        have hmul_H : ∀ m ∈ M, ∃ h ∈ H, ∃ y ∈ M ⊓ Mg, m = h * y := by
          intro m hm
          obtain ⟨h, hh, m', hm', heq⟩ := doubleCosetCond_mul_mem hHM hdouble g m hm
          refine ⟨h, hh, h⁻¹ * m, ⟨M.mul_mem (M.inv_mem (hHM hh)) hm, ?_⟩, by group⟩
          refine ⟨m', hm', ?_⟩
          change g * m' * g⁻¹ = h⁻¹ * m
          calc
            g * m' * g⁻¹ = h⁻¹ * (h * g * m') * g⁻¹ := by group
            _ = h⁻¹ * (m * g) * g⁻¹ := by rw [← heq]
            _ = h⁻¹ * m := by group
        let φ : H × (M ⊓ Mg : Subgroup G) → M :=
          fun p => ⟨p.1.1 * p.2.1, M.mul_mem (hHM p.1.2) p.2.2.1⟩
        have hsurj : Function.Surjective φ := by
          intro ⟨m, hm⟩
          obtain ⟨h, hh, y, hy, rfl⟩ := hmul_H m hm
          exact ⟨(⟨h, hh⟩, ⟨y, hy⟩), rfl⟩
        have hle_card : Nat.card M ≤ Nat.card H * Nat.card (M ⊓ Mg : Subgroup G) := by
          rw [← Nat.card_prod]
          exact Nat.card_le_card_of_surjective φ hsurj
        have hdvdI : Nat.card (M ⊓ Mg : Subgroup G) ∣ 12 :=
          h12 ▸ Subgroup.card_dvd_of_le inf_le_left
        have hltI : Nat.card (M ⊓ Mg : Subgroup G) < 12 := by
          by_contra hge
          exact hI_lt.ne (subgroup_eq_of_le_of_card_ge inf_le_left (by omega))
        have hI6 : Nat.card (M ⊓ Mg : Subgroup G) = 6 := by
          rw [h12, hH] at hle_card
          rcases hdvdI with ⟨k, hk⟩
          have : k = 2 := by nlinarith
          nlinarith
        exact absurd hI6 ((hA4_props M h12).1 (M ⊓ Mg) inf_le_left)
    have h1 := hM_odd M1 hM1 hHM1 hnM1 hM1_dvd hM1_le12 (by omega)
    have h2 := hM_odd M2 hM2 hHM2 hnM2 hM2_dvd hM2_le12 (by omega)
    exact hnorm_both (hnorm_idx2 M1 hHM1 (by omega)) (hnorm_idx2 M2 hHM2 (by omega))
  · have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hM_6 : ∀ M : Subgroup G, IsCoatom M → H ≤ M → ¬ M.Normal →
        Nat.card M ∣ 60 → Nat.card M ≤ 12 → 3 < Nat.card M → Nat.card M = 6 := by
      intro M hM hHM hnM hMdvd hMle hMgt
      have hmod := index_modEq_one_of_prime_H hH hM hHM hnM hdouble
      have hmul := Subgroup.index_mul_card M
      rw [hcard] at hmul
      have h3dvd : 3 ∣ Nat.card M := hH ▸ Subgroup.card_dvd_of_le hHM
      change M.index % 3 = 1 % 3 at hmod
      interval_cases hMc : Nat.card M <;> omega
    have h1 := hM_6 M1 hM1 hHM1 hnM1 hM1_dvd hM1_le12 (by omega)
    have h2 := hM_6 M2 hM2 hHM2 hnM2 hM2_dvd hM2_le12 (by omega)
    exact hnorm_both (hnorm_idx2 M1 hHM1 (by omega)) (hnorm_idx2 M2 hHM2 (by omega))
  · have h1 : Nat.card M1 = 12 := by
      interval_cases hMc : Nat.card M1 <;> omega
    have h2 : Nat.card M2 = 12 := by
      interval_cases hMc : Nat.card M2 <;> omega
    exact hnorm_both ((hA4_props M1 h1).2 H hHM1 hH) ((hA4_props M2 h2).2 H hHM2 hH)
  · have h1 : Nat.card M1 = 10 := by
      interval_cases hMc : Nat.card M1 <;> omega
    have h2 : Nat.card M2 = 10 := by
      interval_cases hMc : Nat.card M2 <;> omega
    exact hnorm_both (hnorm_idx2 M1 hHM1 (by omega)) (hnorm_idx2 M2 hHM2 (by omega))
  · have h1 : Nat.card M1 = 12 := by
      interval_cases hMc : Nat.card M1 <;> omega
    have h2 : Nat.card M2 = 12 := by
      interval_cases hMc : Nat.card M2 <;> omega
    exact hnorm_both (hnorm_idx2 M1 hHM1 (by omega)) (hnorm_idx2 M2 hHM2 (by omega))


/-! ### Section 4: Solvable Primitive Quotients and Incomparable Cores -/

structure SolvPrimData {G : Type} [Group G] (M : Subgroup G) where
  N : Subgroup G
  p : ℕ
  d : ℕ
  hp : p.Prime
  hd : 1 ≤ d
  hNnorm : N.Normal
  hNne : N ≠ ⊥
  hNcomm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a
  hNexp : ∀ a ∈ N, a ^ p = 1
  hNcard : Nat.card N = p ^ d
  hNinf : N ⊓ M = ⊥
  hNsup : N ⊔ M = ⊤
  hNmin : ∀ L : Subgroup G, L.Normal → L ≠ ⊥ → N ≤ L
  hMfaith : ∀ m ∈ M, (∀ n ∈ N, m * n * m⁻¹ = n) → m = 1
  hMirred : ∀ W : Subgroup G, W ≤ N → (∀ m ∈ M, ∀ w ∈ W, m * w * m⁻¹ ∈ W) → W = ⊥ ∨ W = N

lemma exists_solvPrimData {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    {M : Subgroup G} (hM : IsCoatom M) (hcore : M.normalCore = ⊥) (_hnM : ¬ M.Normal) :
    Nonempty (SolvPrimData M) := by
  classical
  have hG_ne_bot : (⊤ : Subgroup G) ≠ ⊥ := by
    intro h
    exact hM.ne_top (eq_top_iff.mpr (h ▸ bot_le))
  have hex : ∃ k : ℕ, ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ Nat.card N = k :=
    ⟨Nat.card (⊤ : Subgroup G), ⊤, inferInstance, hG_ne_bot, rfl⟩
  let k0 := Nat.find hex
  obtain ⟨N, hNnorm, hNne, hNk⟩ := Nat.find_spec hex
  have hNmin_le : ∀ L : Subgroup G, L.Normal → L ≤ N → L = ⊥ ∨ L = N := by
    intro L hLnorm hLN
    by_cases hb : L = ⊥
    · exact Or.inl hb
    · right
      have hge : k0 ≤ Nat.card L := Nat.find_min' hex ⟨L, hLnorm, hb, rfl⟩
      exact subgroup_eq_of_le_of_card_ge hLN (hNk ▸ hge)
  -- N is abelian: if ⁅N, N⁆ = N, then N ≤ derivedSeries G m for all m, contradicting IsSolvable G
  have hNcomm_bot : ⁅N, N⁆ = ⊥ := by
    have hle : ⁅N, N⁆ ≤ N := by
      rw [Subgroup.commutator_le]
      intro a ha b hb
      change a * b * a⁻¹ * b⁻¹ ∈ N
      exact N.mul_mem (N.mul_mem (N.mul_mem ha hb) (N.inv_mem ha)) (N.inv_mem hb)
    have hnormC : ⁅N, N⁆.Normal := Subgroup.commutator_normal N N
    rcases hNmin_le ⁅N, N⁆ hnormC hle with hb | heq
    · exact hb
    · exfalso
      have hds : ∀ m : ℕ, N ≤ derivedSeries G m := by
        intro m
        induction m with
        | zero => exact le_top
        | succ m ihm =>
          rw [derivedSeries_succ, ← heq]
          exact Subgroup.commutator_mono ihm ihm
      obtain ⟨m, hm⟩ := Group.IsSolvable.solvable (G := G)
      exact hNne (le_bot_iff.mp (hm ▸ hds m))
  have hNcomm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a := by
    have hcent : N ≤ Subgroup.centralizer (N : Set G) :=
      Subgroup.commutator_eq_bot_iff_le_centralizer.mp hNcomm_bot
    intro a ha b hb
    exact (hcent ha b hb).symm
  -- N has prime exponent p and card p^d
  have hN_gt1 : 1 < Nat.card N := by
    have _ : Nontrivial N := by
      by_contra hnt
      rw [not_nontrivial_iff_subsingleton] at hnt
      apply hNne
      ext x
      simp only [Subgroup.mem_bot]
      exact ⟨fun hx => congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : N) 1),
        fun hx => hx ▸ N.one_mem⟩
    exact Finite.one_lt_card
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.card N ≠ 1)
  have _ : Fact p.Prime := ⟨hp⟩
  let P : Subgroup G :=
    { carrier := {x : G | x ∈ N ∧ x ^ p = 1}
      one_mem' := ⟨N.one_mem, one_pow p⟩
      mul_mem' := fun {a b} ⟨haN, hap⟩ ⟨hbN, hbp⟩ =>
        ⟨N.mul_mem haN hbN, by
          have hcomm_ab : Commute a b := hNcomm a haN b hbN
          rw [hcomm_ab.mul_pow, hap, hbp, mul_one]⟩
      inv_mem' := fun {a} ⟨haN, hap⟩ =>
        ⟨N.inv_mem haN, by rw [inv_pow, hap, inv_one]⟩ }
  have hPnorm : P.Normal := by
    constructor
    intro x ⟨hxN, hxp⟩ g
    refine ⟨hNnorm.conj_mem x hxN g, ?_⟩
    rw [conj_pow, hxp, mul_one, mul_inv_cancel]
  have hPne : P ≠ ⊥ := by
    let _ : Fintype N := Fintype.ofFinite N
    have hpdvd' : p ∣ Fintype.card N := by rwa [← Nat.card_eq_fintype_card]
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card p hpdvd'
    intro hb
    have hxP : x.1 ∈ P := ⟨x.2, by
      have : x ^ p = 1 := by rw [← hx]; exact pow_orderOf_eq_one x
      exact congrArg Subtype.val this⟩
    rw [hb, Subgroup.mem_bot] at hxP
    have : x = 1 := Subtype.ext hxP
    rw [this, orderOf_one] at hx
    have := hp.one_lt
    omega
  have hPN : P = N := (hNmin_le P hPnorm (fun _ hx => hx.1)).resolve_left hPne
  have hNexp : ∀ a ∈ N, a ^ p = 1 := fun a ha => (hPN.symm ▸ ha).2
  have hNcard : Nat.card N = p ^ (Nat.card N).factorization p := by
    let _ : Fintype N := Fintype.ofFinite N
    have hno_other : ∀ q : ℕ, q.Prime → q ∣ Nat.card N → q = p := by
      intro q hq hqdvd
      have _ : Fact q.Prime := ⟨hq⟩
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card q (G := N) (by rwa [← Nat.card_eq_fintype_card])
      have hxp : x ^ p = 1 := Subtype.ext (hNexp x.1 x.2)
      have hord_dvd : orderOf x ∣ p := orderOf_dvd_of_pow_eq_one hxp
      rw [hx] at hord_dvd
      exact (hp.eq_one_or_self_of_dvd q hord_dvd).resolve_left hq.ne_one
    have hprod := Nat.prod_factorization_pow_eq_self (by omega : Nat.card N ≠ 0)
    rw [Finsupp.prod] at hprod
    have hsupp : (Nat.card N).factorization.support = {p} := by
      ext q
      simp only [Nat.support_factorization, Nat.mem_primeFactors, Finset.mem_singleton]
      constructor
      · rintro ⟨hq, hqdvd, _⟩; exact hno_other q hq hqdvd
      · rintro rfl; exact ⟨hp, hpdvd, by omega⟩
    rw [hsupp, Finset.prod_singleton] at hprod
    exact hprod.symm
  have hd : 1 ≤ (Nat.card N).factorization p := by
    by_contra h0
    have hz : (Nat.card N).factorization p = 0 := by omega
    rw [hz, pow_zero] at hNcard
    omega
  -- N ⊔ M = ⊤ and N ⊓ M = ⊥
  have hN_not_le : ¬ N ≤ M := by
    intro hle
    have : N ≤ M.normalCore := Subgroup.normal_le_normalCore.mpr hle
    rw [hcore] at this
    exact hNne (le_bot_iff.mp this)
  have hNsup : N ⊔ M = ⊤ := hM.2 (N ⊔ M) (lt_of_le_of_ne le_sup_right
    (fun heq => hN_not_le (le_sup_left.trans heq.symm.le)))
  have hMirred : ∀ W : Subgroup G, W ≤ N → (∀ m ∈ M, ∀ w ∈ W, m * w * m⁻¹ ∈ W) →
      W = ⊥ ∨ W = N := by
    intro W hWN hMinv
    have hWnorm : W.Normal := by
      constructor
      intro w hw g
      have hg : g ∈ (N : Set G) * (M : Set G) := by
        rw [← Subgroup.normal_mul N M, hNsup]
        trivial
      rcases hg with ⟨n, hn, m, hm, rfl⟩
      have hmw : m * w * m⁻¹ ∈ W := hMinv m hm w hw
      have heq : (n * m) * w * (n * m)⁻¹ = m * w * m⁻¹ := by
        calc
          (n * m) * w * (n * m)⁻¹ = n * (m * w * m⁻¹) * n⁻¹ := by group
          _ = (m * w * m⁻¹) * n * n⁻¹ := by rw [hNcomm n hn _ (hWN hmw)]
          _ = m * w * m⁻¹ := by group
      rwa [heq]
    exact hNmin_le W hWnorm hWN
  have hNinf : N ⊓ M = ⊥ := by
    rcases hMirred (N ⊓ M) inf_le_left (fun m hm w hw =>
      ⟨hNnorm.conj_mem w hw.1 m, M.mul_mem (M.mul_mem hm hw.2) (M.inv_mem hm)⟩) with hb | heq
    · exact hb
    · exact absurd (heq ▸ inf_le_right) hN_not_le
  -- Faithful action of M on N
  have hMfaith : ∀ m ∈ M, (∀ n ∈ N, m * n * m⁻¹ = n) → m = 1 := by
    let C : Subgroup G := M ⊓ Subgroup.centralizer (N : Set G)
    have hCnorm : C.Normal := by
      constructor
      intro c ⟨hcM, hcZ⟩ g
      have hg : g ∈ (N : Set G) * (M : Set G) := by
        rw [← Subgroup.normal_mul N M, hNsup]
        trivial
      rcases hg with ⟨n, hn, m, hm, rfl⟩
      have hnc : n * (m * c * m⁻¹) * n⁻¹ = m * c * m⁻¹ := by
        have hmcZ : m * c * m⁻¹ ∈ Subgroup.centralizer (N : Set G) := by
          intro x hx
          have h1 : c * (m⁻¹ * x * m) = (m⁻¹ * x * m) * c :=
            (hcZ _ (hNnorm.conj_mem' x hx m)).symm
          calc
            x * (m * c * m⁻¹) = m * ((m⁻¹ * x * m) * c) * m⁻¹ := by group
            _ = m * (c * (m⁻¹ * x * m)) * m⁻¹ := by rw [← h1]
            _ = (m * c * m⁻¹) * x := by group
        have hcomm_n : n * (m * c * m⁻¹) = (m * c * m⁻¹) * n := hmcZ n hn
        calc
          n * (m * c * m⁻¹) * n⁻¹ = (m * c * m⁻¹) * n * n⁻¹ := by rw [hcomm_n]
          _ = m * c * m⁻¹ := by group
      have heq : (n * m) * c * (n * m)⁻¹ = m * c * m⁻¹ := by
        calc
          (n * m) * c * (n * m)⁻¹ = n * (m * c * m⁻¹) * n⁻¹ := by group
          _ = m * c * m⁻¹ := hnc
      rw [heq]
      refine ⟨M.mul_mem (M.mul_mem hm hcM) (M.inv_mem hm), fun x hx => ?_⟩
      have h1 : c * (m⁻¹ * x * m) = (m⁻¹ * x * m) * c :=
        (hcZ _ (hNnorm.conj_mem' x hx m)).symm
      calc
        x * (m * c * m⁻¹) = m * ((m⁻¹ * x * m) * c) * m⁻¹ := by group
        _ = m * (c * (m⁻¹ * x * m)) * m⁻¹ := by rw [← h1]
        _ = (m * c * m⁻¹) * x := by group
    have hCbot : C = ⊥ := le_bot_iff.mp (hcore ▸ Subgroup.normal_le_normalCore.mpr inf_le_left)
    intro m hm hcent
    have hmC : m ∈ C := ⟨hm, fun n hn => by
      have h := hcent n hn
      calc
        n * m = (m * n * m⁻¹) * m := by rw [h]
        _ = m * n := by group⟩
    rw [hCbot, Subgroup.mem_bot] at hmC
    exact hmC
  -- Unique minimal normal: every nontrivial normal subgroup L contains N
  have hNmin : ∀ L : Subgroup G, L.Normal → L ≠ ⊥ → N ≤ L := by
    intro L hLnorm hLne
    by_contra hnle
    have hinf_lt : N ⊓ L ≠ N := fun h => hnle (h ▸ inf_le_right)
    have hinf_bot : N ⊓ L = ⊥ :=
      (hNmin_le (N ⊓ L) inferInstance inf_le_left).resolve_right hinf_lt
    have hLcent : ∀ l ∈ L, ∀ n ∈ N, l * n * l⁻¹ = n := by
      intro l hl n hn
      have hcomm_ln : l * n * l⁻¹ * n⁻¹ ∈ N ⊓ L :=
        ⟨N.mul_mem (hNnorm.conj_mem n hn l) (N.inv_mem hn), by
          have h1 : l * (n * l⁻¹ * n⁻¹) ∈ L := L.mul_mem hl (hLnorm.conj_mem l⁻¹ (L.inv_mem hl) n)
          simpa [mul_assoc] using h1⟩
      rw [hinf_bot, Subgroup.mem_bot] at hcomm_ln
      exact eq_of_mul_inv_eq_one hcomm_ln
    have hLleN : L ≤ N := by
      intro l hl
      have hmem : l ∈ (N : Set G) * (M : Set G) := by
        rw [← Subgroup.normal_mul N M, hNsup]
        trivial
      rcases hmem with ⟨n, hn, m, hm, rfl⟩
      have hm1 : m = 1 := hMfaith m hm fun x hx => by
        have h1 := hLcent (n * m) hl x hx
        calc
          m * x * m⁻¹ = n⁻¹ * ((n * m) * x * (n * m)⁻¹) * n := by group
          _ = n⁻¹ * x * n := by rw [h1]
          _ = x * n⁻¹ * n := by rw [hNcomm n⁻¹ (N.inv_mem hn) x hx]
          _ = x := by group
      subst hm1
      simpa using hn
    exact hLne (le_bot_iff.mp (hinf_bot ▸ le_inf hLleN le_rfl))
  exact ⟨⟨N, p, (Nat.card N).factorization p, hp, hd, hNnorm, hNne, hNcomm, hNexp,
    hNcard, hNinf, hNsup, hNmin, hMfaith, hMirred⟩⟩

lemma solvPrim_card_mul {G : Type} [Group G] [Finite G] {M : Subgroup G}
    (D : SolvPrimData M) : Nat.card G = Nat.card D.N * Nat.card M := by
  have _ : D.N.Normal := D.hNnorm
  have h := card_sup_mul_card_inf M D.N
  rw [sup_comm, D.hNsup, inf_comm, D.hNinf, Subgroup.card_top, Subgroup.card_bot, mul_one] at h
  linarith

lemma solvPrim_index_eq {G : Type} [Group G] [Finite G] {M : Subgroup G}
    (D : SolvPrimData M) : M.index = Nat.card D.N := by
  have h1 := Subgroup.index_mul_card M
  have h2 := solvPrim_card_mul D
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h1.trans h2)

lemma solvPrim_N_ge3 {G : Type} [Group G] [Finite G] {M : Subgroup G}
    (hnM : ¬ M.Normal) (D : SolvPrimData M) : 3 ≤ Nat.card D.N := by
  have hidx := solvPrim_index_eq D
  have hge2 : 2 ≤ Nat.card D.N := by
    rw [D.hNcard]
    have h1 : 2 ≤ D.p := D.hp.two_le
    calc
      2 ≤ D.p := h1
      _ = D.p ^ 1 := (pow_one D.p).symm
      _ ≤ D.p ^ D.d := Nat.pow_le_pow_right D.hp.pos D.hd
  by_contra hlt
  have h2 : M.index = 2 := by omega
  exact hnM (Subgroup.normal_of_index_eq_two h2)

lemma solvPrim_M_ge2 {G : Type} [Group G] [Finite G] {M : Subgroup G}
    (hnM : ¬ M.Normal) : 2 ≤ Nat.card M := by
  by_contra hlt
  have hpos : 0 < Nat.card M := Nat.card_pos
  have h1 : Nat.card M = 1 := by omega
  have hbot : M = ⊥ := subgroup_eq_of_le_of_card_ge bot_le (by rw [Subgroup.card_bot]; omega) |>.symm
  exact hnM (hbot ▸ inferInstance)

lemma solvPrim_not_normal_pGroup_action {G : Type} [Group G] [Finite G] {M : Subgroup G}
    (D : SolvPrimData M) {P : Subgroup G} {r : ℕ} (hr : r.Prime)
    (hPM : P ≤ M) (hPne : P ≠ ⊥) (hPnorm : ∀ m ∈ M, ∀ x ∈ P, m * x * m⁻¹ ∈ P)
    (hPp : IsPGroup r P) (hndvd : ¬ r ∣ (Nat.card D.N - 1)) : False := by
  have _ : Fact r.Prime := ⟨hr⟩
  have _ : D.N.Normal := D.hNnorm
  -- P acts on D.N by conjugation
  let _ : MulAction P D.N :=
    { smul := fun x n => ⟨x.1 * n.1 * x.1⁻¹, D.hNnorm.conj_mem n.1 n.2 x.1⟩
      one_smul := fun n => by ext; change (1 : G) * n.1 * (1 : G)⁻¹ = n.1; group
      mul_smul := fun x y n => by
        ext; change (x.1 * y.1) * n.1 * (x.1 * y.1)⁻¹ = x.1 * (y.1 * n.1 * y.1⁻¹) * x.1⁻¹; group }
  have hmod := hPp.card_modEq_card_fixedPoints D.N
  let W : Subgroup G :=
    { carrier := {n : G | n ∈ D.N ∧ ∀ x ∈ P, x * n * x⁻¹ = n}
      one_mem' := ⟨D.N.one_mem, fun x _ => by group⟩
      mul_mem' := fun {a b} ⟨haN, haP⟩ ⟨hbN, hbP⟩ =>
        ⟨D.N.mul_mem haN hbN, fun x hx => by
          calc
            x * (a * b) * x⁻¹ = (x * a * x⁻¹) * (x * b * x⁻¹) := by group
            _ = a * b := by rw [haP x hx, hbP x hx]⟩
      inv_mem' := fun {a} ⟨haN, haP⟩ =>
        ⟨D.N.inv_mem haN, fun x hx => by
          calc
            x * a⁻¹ * x⁻¹ = (x * a * x⁻¹)⁻¹ := by group
            _ = a⁻¹ := by rw [haP x hx]⟩ }
  have hWcard : Nat.card W = Nat.card (MulAction.fixedPoints P D.N) := by
    refine Nat.card_congr
      { toFun := fun w => ⟨⟨w.1, w.2.1⟩, fun x => Subtype.ext (w.2.2 x.1 x.2)⟩
        invFun := fun y => ⟨y.1.1, y.1.2, fun x hx => congrArg Subtype.val (y.2 ⟨x, hx⟩)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hWne : W ≠ ⊥ := by
    intro hb
    have hW1 : Nat.card (MulAction.fixedPoints P D.N) = 1 := by
      rw [← hWcard, hb, Subgroup.card_bot]
    rw [hW1] at hmod
    have h1 : Nat.card D.N % r = 1 % r := hmod
    rw [Nat.mod_eq_of_lt hr.one_lt] at h1
    have hdiv : Nat.card D.N = r * (Nat.card D.N / r) + 1 := by
      rw [← h1]; exact (Nat.div_add_mod _ _).symm
    exact hndvd ⟨Nat.card D.N / r, by omega⟩
  have hWinv : ∀ m ∈ M, ∀ w ∈ W, m * w * m⁻¹ ∈ W := by
    intro m hm w ⟨hwN, hwP⟩
    refine ⟨D.hNnorm.conj_mem w hwN m, fun x hx => ?_⟩
    have hx' : m⁻¹ * x * m ∈ P := by
      have := hPnorm m⁻¹ (M.inv_mem hm) x hx
      simpa [mul_assoc] using this
    have h1 := hwP (m⁻¹ * x * m) hx'
    calc
      x * (m * w * m⁻¹) * x⁻¹ = m * ((m⁻¹ * x * m) * w * (m⁻¹ * x * m)⁻¹) * m⁻¹ := by group
      _ = m * w * m⁻¹ := by rw [h1]
  have hWN : W = D.N := (D.hMirred W (fun _ h => h.1) hWinv).resolve_left hWne
  have hPbot : P = ⊥ := by
    ext x
    simp only [Subgroup.mem_bot]
    refine ⟨fun hx => D.hMfaith x (hPM hx) fun n hn => (hWN.symm ▸ hn).2 x hx,
      fun hx => hx ▸ P.one_mem⟩
  exact hPne hPbot

lemma solvPrim_not_pGroup_M {G : Type} [Group G] [Finite G] {M : Subgroup G}
    (hnM : ¬ M.Normal) (D : SolvPrimData M) (hMp : IsPGroup D.p M) : False := by
  have hMne : M ≠ ⊥ := fun hb => hnM (hb ▸ inferInstance)
  have hndvd : ¬ D.p ∣ (Nat.card D.N - 1) := by
    rw [D.hNcard]
    intro hdvd
    have hpdvd : D.p ∣ D.p ^ D.d := dvd_pow_self D.p (by have := D.hd; omega)
    have h1 : D.p ∣ 1 := by
      have hge1 : 1 ≤ D.p ^ D.d := Nat.one_le_pow D.d D.p D.hp.pos
      have hsub := Nat.dvd_sub hpdvd hdvd
      rwa [Nat.sub_sub_self hge1] at hsub
    exact D.hp.not_dvd_one h1
  exact solvPrim_not_normal_pGroup_action D D.hp le_rfl hMne
    (fun m hm x hx => M.mul_mem (M.mul_mem hm hx) (M.inv_mem hm)) hMp hndvd

lemma solvPrim_abelian_free {G : Type} [Group G] [Finite G] {M : Subgroup G}
    (D : SolvPrimData M) (hMcomm : ∀ a ∈ M, ∀ b ∈ M, a * b = b * a)
    {n : G} (hn : n ∈ D.N) (hn1 : n ≠ 1) {m : G} (hm : m ∈ M)
    (hfix : m * n * m⁻¹ = n) : m = 1 := by
  let W : Subgroup G :=
    { carrier := {x : G | x ∈ D.N ∧ m * x * m⁻¹ = x}
      one_mem' := ⟨D.N.one_mem, by group⟩
      mul_mem' := fun {a b} ⟨haN, ha⟩ ⟨hbN, hb⟩ =>
        ⟨D.N.mul_mem haN hbN, by
          calc
            m * (a * b) * m⁻¹ = (m * a * m⁻¹) * (m * b * m⁻¹) := by group
            _ = a * b := by rw [ha, hb]⟩
      inv_mem' := fun {a} ⟨haN, ha⟩ =>
        ⟨D.N.inv_mem haN, by
          calc
            m * a⁻¹ * m⁻¹ = (m * a * m⁻¹)⁻¹ := by group
            _ = a⁻¹ := by rw [ha]⟩ }
  have hWne : W ≠ ⊥ := fun hb => hn1 (by
    have : n ∈ (⊥ : Subgroup G) := hb ▸ ⟨hn, hfix⟩
    exact Subgroup.mem_bot.mp this)
  have hWinv : ∀ k ∈ M, ∀ w ∈ W, k * w * k⁻¹ ∈ W := by
    intro k hk w ⟨hwN, hwm⟩
    refine ⟨D.hNnorm.conj_mem w hwN k, ?_⟩
    have hkm : m * k = k * m := hMcomm m hm k hk
    calc
      m * (k * w * k⁻¹) * m⁻¹ = (m * k) * w * (m * k)⁻¹ := by group
      _ = (k * m) * w * (k * m)⁻¹ := by rw [hkm]
      _ = k * (m * w * m⁻¹) * k⁻¹ := by group
      _ = k * w * k⁻¹ := by rw [hwm]
  have hWN : W = D.N := (D.hMirred W (fun _ h => h.1) hWinv).resolve_left hWne
  exact D.hMfaith m hm fun x hx => (hWN.symm ▸ hx).2

lemma solvPrim_abelian_H_eq_M {G : Type} [Group G] [Finite G] {H M : Subgroup G}
    (D : SolvPrimData M) (hHM : H ≤ M) (hdouble : DoubleCosetCond H)
    (hMcomm : ∀ a ∈ M, ∀ b ∈ M, a * b = b * a) : H = M := by
  have _ : D.N.Normal := D.hNnorm
  have hex_n : ∃ n ∈ D.N, n ≠ 1 := by
    by_contra hall
    push Not at hall
    apply D.hNne
    ext x
    simp only [Subgroup.mem_bot]
    exact ⟨fun hx => hall x hx, fun hx => hx ▸ D.N.one_mem⟩
  obtain ⟨n, hn, hn1⟩ := hex_n
  refine le_antisymm hHM fun m hm => ?_
  obtain ⟨h, hh, heq⟩ := doubleCosetCond_same_orbits D.hNinf hHM hdouble hn hm
  have hfix : (h⁻¹ * m) * n * (h⁻¹ * m)⁻¹ = n := by
    calc
      (h⁻¹ * m) * n * (h⁻¹ * m)⁻¹ = h⁻¹ * (m * n * m⁻¹) * h := by group
      _ = h⁻¹ * (h * n * h⁻¹) * h := by rw [heq]
      _ = n := by group
  have h1 : h⁻¹ * m = 1 :=
    solvPrim_abelian_free D hMcomm hn hn1 (M.mul_mem (M.inv_mem (hHM hh)) hm) hfix
  have hmh : m = h := eq_of_inv_mul_eq_one h1 |>.symm
  exact hmh ▸ hh

lemma solvPrim_d_eq_one_comm {G : Type} [Group G] [Finite G] {M : Subgroup G}
    (D : SolvPrimData M) (hd1 : D.d = 1) :
    ∀ a ∈ M, ∀ b ∈ M, a * b = b * a := by
  -- N has prime order p, so N is cyclic, and Aut(N) is abelian, hence M is abelian!
  have hNp : Nat.card D.N = D.p := by rw [D.hNcard, hd1, pow_one]
  have _ : Fact D.p.Prime := ⟨D.hp⟩
  let _ : Fintype D.N := Fintype.ofFinite D.N
  obtain ⟨g0, hg0⟩ := exists_prime_orderOf_dvd_card D.p (G := D.N)
    (by rw [← Nat.card_eq_fintype_card, hNp])
  have hgen : ∀ x : D.N, ∃ k : ℕ, x = g0 ^ k := by
    intro x
    have hpow : Subgroup.zpowers g0 = ⊤ := by
      have hc : Nat.card (Subgroup.zpowers g0) = D.p := by
        rw [Nat.card_zpowers, hg0]
      exact subgroup_eq_of_le_of_card_ge le_top (by rw [Subgroup.card_top, hNp, hc])
    have hx : x ∈ Subgroup.zpowers g0 := hpow ▸ trivial
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hx
    have hmod : g0 ^ (z % (D.p : ℤ)).toNat = x := by
      have hnn : 0 ≤ z % (D.p : ℤ) := Int.emod_nonneg z (by exact_mod_cast D.hp.ne_zero)
      have hdiv : (D.p : ℤ) * (z / (D.p : ℤ)) + z % (D.p : ℤ) = z := Int.mul_ediv_add_emod z D.p
      have hgp : g0 ^ (D.p : ℤ) = 1 := by
        rw [zpow_natCast, ← hg0, pow_orderOf_eq_one]
      calc
        g0 ^ (z % (D.p : ℤ)).toNat = g0 ^ ((z % (D.p : ℤ)).toNat : ℤ) := (zpow_natCast _ _).symm
        _ = g0 ^ (z % (D.p : ℤ)) := by rw [Int.toNat_of_nonneg hnn]
        _ = (g0 ^ (D.p : ℤ)) ^ (z / (D.p : ℤ)) * g0 ^ (z % (D.p : ℤ)) := by
          rw [hgp, one_zpow, one_mul]
        _ = g0 ^ ((D.p : ℤ) * (z / (D.p : ℤ)) + z % (D.p : ℤ)) := by rw [zpow_add, zpow_mul]
        _ = g0 ^ z := by rw [hdiv]
        _ = x := hz
    exact ⟨(z % (D.p : ℤ)).toNat, hmod.symm⟩
  intro a ha b hb
  obtain ⟨ka, hka⟩ := hgen ⟨a * g0.1 * a⁻¹, D.hNnorm.conj_mem g0.1 g0.2 a⟩
  obtain ⟨kb, hkb⟩ := hgen ⟨b * g0.1 * b⁻¹, D.hNnorm.conj_mem g0.1 g0.2 b⟩
  have hka' : a * g0.1 * a⁻¹ = g0.1 ^ ka := by
    have := congrArg Subtype.val hka; simpa using this
  have hkb' : b * g0.1 * b⁻¹ = g0.1 ^ kb := by
    have := congrArg Subtype.val hkb; simpa using this
  have hconj_pow : ∀ m ∈ M, ∀ k : ℕ, m * (g0.1 ^ k) * m⁻¹ = (m * g0.1 * m⁻¹) ^ k :=
    fun m _ k => (conj_pow (a := m) (b := g0.1)).symm
  let c := (b * a)⁻¹ * (a * b)
  have hcM : c ∈ M := M.mul_mem (M.inv_mem (M.mul_mem hb ha)) (M.mul_mem ha hb)
  have hcomm_g0 : c * g0.1 * c⁻¹ = g0.1 := by
    have h1 : (a * b) * g0.1 * (a * b)⁻¹ = g0.1 ^ (ka * kb) := by
      calc
        (a * b) * g0.1 * (a * b)⁻¹ = a * (b * g0.1 * b⁻¹) * a⁻¹ := by group
        _ = a * (g0.1 ^ kb) * a⁻¹ := by rw [hkb']
        _ = (a * g0.1 * a⁻¹) ^ kb := hconj_pow a ha kb
        _ = (g0.1 ^ ka) ^ kb := by rw [hka']
        _ = g0.1 ^ (ka * kb) := (pow_mul g0.1 ka kb).symm
    have h2 : (b * a) * g0.1 * (b * a)⁻¹ = g0.1 ^ (ka * kb) := by
      calc
        (b * a) * g0.1 * (b * a)⁻¹ = b * (a * g0.1 * a⁻¹) * b⁻¹ := by group
        _ = b * (g0.1 ^ ka) * b⁻¹ := by rw [hka']
        _ = (b * g0.1 * b⁻¹) ^ ka := hconj_pow b hb ka
        _ = (g0.1 ^ kb) ^ ka := by rw [hkb']
        _ = g0.1 ^ (kb * ka) := (pow_mul g0.1 kb ka).symm
        _ = g0.1 ^ (ka * kb) := by rw [mul_comm]
    calc
      c * g0.1 * c⁻¹
          = (b * a)⁻¹ * ((a * b) * g0.1 * (a * b)⁻¹) * (b * a) := by simp only [c]; group
      _ = (b * a)⁻¹ * ((b * a) * g0.1 * (b * a)⁻¹) * (b * a) := by rw [h1, ← h2]
      _ = g0.1 := by group
  have hcomm_all : ∀ n ∈ D.N, c * n * c⁻¹ = n := by
    intro n hn
    obtain ⟨k, hk⟩ := hgen ⟨n, hn⟩
    have hn' : n = g0.1 ^ k := by have := congrArg Subtype.val hk; simpa using this
    rw [hn', hconj_pow c hcM k, hcomm_g0]
  have h1 := D.hMfaith c hcM hcomm_all
  exact (eq_of_inv_mul_eq_one h1).symm

lemma solvPrim_unique_sylow_normal {G : Type} [Group G] [Finite G] {M : Subgroup G}
    {r a m : ℕ} (hr : r.Prime) (hMcard : Nat.card M = r ^ a * m)
    (hndvd : ¬ r ∣ m) (ha : 0 < a) (honly1 : ∀ d : ℕ, d ∣ m → d % r = 1 → d = 1) :
    ∃ P : Subgroup G, P ≤ M ∧ P ≠ ⊥ ∧ Nat.card P = r ^ a ∧ IsPGroup r P ∧
      (∀ x ∈ M, ∀ y ∈ P, x * y * x⁻¹ ∈ P) := by
  have _ : Fact r.Prime := ⟨hr⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow r M))
  have hfac : (Nat.card M).factorization r = a := by
    rw [hMcard, Nat.factorization_mul (pow_ne_zero a hr.ne_zero) (by
      intro hm0; rw [hm0, mul_zero] at hMcard; exact absurd hMcard (Nat.card_pos.ne')),
      Finsupp.add_apply, hr.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
  have hPcard : Nat.card P.toSubgroup = r ^ a := by
    rw [Sylow.card_eq_multiplicity P, hfac]
  have hPidx : P.toSubgroup.index = m := by
    have hmul := Subgroup.index_mul_card P.toSubgroup
    rw [hPcard, hMcard] at hmul
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hr.pos a) (by rw [hmul, mul_comm])
  have hd1 : Nat.card (Sylow r M) = 1 := by
    have hdvd : Nat.card (Sylow r M) ∣ m := hPidx ▸ Sylow.card_dvd_index P
    have hmod : Nat.card (Sylow r M) % r = 1 := by
      have h := card_sylow_modEq_one r M
      change Nat.card (Sylow r M) % r = 1 % r at h
      rwa [Nat.mod_eq_of_lt hr.one_lt] at h
    exact honly1 _ hdvd hmod
  have _ : Subsingleton (Sylow r M) := (Nat.card_eq_one_iff_unique.mp hd1).1
  have hPnorm : P.toSubgroup.Normal := Sylow.normal_of_subsingleton P
  let PG : Subgroup G := P.toSubgroup.map M.subtype
  have hPGcard : Nat.card PG = r ^ a := by
    rw [← hPcard]
    exact Nat.card_congr (Subgroup.equivMapOfInjective P.toSubgroup M.subtype
      Subtype.val_injective).symm.toEquiv
  refine ⟨PG, fun x hx => by rcases hx with ⟨y, _, rfl⟩; exact y.2, ?_, hPGcard,
    IsPGroup.of_card hPGcard, fun x hx y hy => ?_⟩
  · intro hb
    rw [hb, Subgroup.card_bot] at hPGcard
    have : 1 < r ^ a := one_lt_pow₀ hr.one_lt (by omega)
    omega
  · rcases hy with ⟨z, hz, rfl⟩
    refine ⟨⟨x, hx⟩ * z * ⟨x, hx⟩⁻¹, hPnorm.conj_mem z hz ⟨x, hx⟩, rfl⟩

lemma solvPrim_no_irred_8_9_16 {G : Type} [Group G] [Finite G] {M : Subgroup G}
    (D : SolvPrimData M) :
    (Nat.card D.N = 8 → Nat.card M ≠ 6 ∧ Nat.card M ≠ 10 ∧ Nat.card M ≠ 12) ∧
    (Nat.card D.N = 9 → Nat.card M ≠ 6 ∧ Nat.card M ≠ 10) ∧
    (Nat.card D.N = 16 → Nat.card M ≠ 6) := by
  refine ⟨fun hN8 => ⟨fun hM6 => ?_, fun hM10 => ?_, fun hM12 => ?_⟩,
    fun hN9 => ⟨fun hM6 => ?_, fun hM10 => ?_⟩, fun hN16 hM6 => ?_⟩
  · -- (8, 6): normal Sylow 3
    obtain ⟨P, hPM, hPne, _, hPp, hPnorm⟩ := solvPrim_unique_sylow_normal (r := 3) (a := 1) (m := 2)
      Nat.prime_three (by simpa using hM6) (by decide) (by decide)
      (fun d hd hm => by have := Nat.le_of_dvd (by decide) hd; interval_cases d <;> omega)
    exact solvPrim_not_normal_pGroup_action D Nat.prime_three hPM hPne hPnorm hPp (by omega)
  · -- (8, 10): normal Sylow 5
    obtain ⟨P, hPM, hPne, _, hPp, hPnorm⟩ := solvPrim_unique_sylow_normal (r := 5) (a := 1) (m := 2)
      (by decide : Nat.Prime 5) (by simpa using hM10) (by decide) (by decide)
      (fun d hd hm => by have := Nat.le_of_dvd (by decide) hd; interval_cases d <;> omega)
    exact solvPrim_not_normal_pGroup_action D (by decide : Nat.Prime 5) hPM hPne hPnorm hPp (by omega)
  · -- (8, 12): either normal Sylow 3 or normal Sylow 2!
    classical
    have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    by_cases hn3 : Nat.card (Sylow 3 M) = 1
    · obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 3 M))
      have _ : Subsingleton (Sylow 3 M) := (Nat.card_eq_one_iff_unique.mp hn3).1
      have hPnorm : P.toSubgroup.Normal := Sylow.normal_of_subsingleton P
      let PG : Subgroup G := P.toSubgroup.map M.subtype
      have hfac3 : (12 : ℕ).factorization 3 = 1 := by
        rw [show (12 : ℕ) = 3 ^ 1 * 4 by decide,
          Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
          Nat.prime_three.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
      have hPcard : Nat.card P.toSubgroup = 3 := by
        rw [Sylow.card_eq_multiplicity P, hM12, hfac3, pow_one]
      have hPGcard : Nat.card PG = 3 := by
        rw [← hPcard]
        exact Nat.card_congr (Subgroup.equivMapOfInjective P.toSubgroup M.subtype
          Subtype.val_injective).symm.toEquiv
      exact solvPrim_not_normal_pGroup_action D (P := PG) Nat.prime_three
        (fun x hx => by rcases hx with ⟨y, _, rfl⟩; exact y.2)
        (fun hb => by rw [hb, Subgroup.card_bot] at hPGcard; omega)
        (fun x hx y hy => by rcases hy with ⟨z, hz, rfl⟩; exact ⟨⟨x, hx⟩ * z * ⟨x, hx⟩⁻¹, hPnorm.conj_mem z hz ⟨x, hx⟩, rfl⟩)
        (IsPGroup.of_card (n := 1) (by simpa using hPGcard)) (by omega)
    · -- n_3 = 4, so 8 elements of order 3, leaving unique Sylow 2-subgroup!
      obtain ⟨Q0⟩ := (inferInstance : Nonempty (Sylow 3 M))
      have hfac3 : (12 : ℕ).factorization 3 = 1 := by
        rw [show (12 : ℕ) = 3 ^ 1 * 4 by decide,
          Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
          Nat.prime_three.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
      have hQcard_all : ∀ Q : Sylow 3 M, Nat.card Q.toSubgroup = 3 := fun Q => by
        rw [Sylow.card_eq_multiplicity Q, hM12, hfac3, pow_one]
      have hQidx : Q0.toSubgroup.index = 4 := by
        have h := Subgroup.index_mul_card Q0.toSubgroup
        rw [hQcard_all Q0, hM12] at h; omega
      have hdvd : Nat.card (Sylow 3 M) ∣ 4 := hQidx ▸ Sylow.card_dvd_index Q0
      have hmod : Nat.card (Sylow 3 M) % 3 = 1 := by
        have h := card_sylow_modEq_one 3 M
        change Nat.card (Sylow 3 M) % 3 = 1 % 3 at h
        simpa using h
      have hn3_eq : Nat.card (Sylow 3 M) = 4 := by
        have hle : Nat.card (Sylow 3 M) ≤ 4 := Nat.le_of_dvd (by decide) hdvd
        interval_cases h : Nat.card (Sylow 3 M) <;> omega
      let _ : Fintype M := Fintype.ofFinite M
      let _ : Fintype (Sylow 3 M) := Fintype.ofFinite (Sylow 3 M)
      let S : Sylow 3 M → Finset M := fun Q => (Finset.univ.filter (· ∈ Q.toSubgroup)).erase 1
      have hScard : ∀ Q : Sylow 3 M, (S Q).card = 2 := fun Q => by
        have h1 : (1 : M) ∈ Finset.univ.filter (· ∈ Q.toSubgroup) := by simp
        rw [Finset.card_erase_of_mem h1,
          show (Finset.univ.filter (· ∈ Q.toSubgroup)).card = Nat.card Q.toSubgroup by
            rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype], hQcard_all Q]
      have hSdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Sylow 3 M)) S := by
        intro Q1 _ Q2 _ hne
        change Disjoint (S Q1) (S Q2)
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
        have hdvd1 := Subgroup.card_dvd_of_le (inf_le_left : Q1.toSubgroup ⊓ Q2.toSubgroup ≤ Q1.toSubgroup)
        rw [hQcard_all Q1] at hdvd1
        have hgt1 : 1 < Nat.card (Q1.toSubgroup ⊓ Q2.toSubgroup : Subgroup M) := by
          have _ : Nontrivial (Q1.toSubgroup ⊓ Q2.toSubgroup : Subgroup M) :=
            ⟨⟨⟨x, hx1.2, hx2.2⟩, 1, fun h => hx1.1 (congrArg Subtype.val h)⟩⟩
          exact Finite.one_lt_card
        have heq3 : Nat.card (Q1.toSubgroup ⊓ Q2.toSubgroup : Subgroup M) = 3 :=
          (Nat.prime_three.eq_one_or_self_of_dvd _ hdvd1).resolve_left (by omega)
        have h1 := subgroup_eq_of_le_of_card_ge (inf_le_left : Q1.toSubgroup ⊓ Q2.toSubgroup ≤ Q1.toSubgroup)
          (by rw [hQcard_all Q1, heq3])
        have h2 := subgroup_eq_of_le_of_card_ge (inf_le_right : Q1.toSubgroup ⊓ Q2.toSubgroup ≤ Q2.toSubgroup)
          (by rw [hQcard_all Q2, heq3])
        exact hne (Sylow.ext (by rw [← h1, h2]))
      let U : Finset M := Finset.univ.biUnion S
      have hUcard : U.card = 8 := by
        rw [Finset.card_biUnion hSdisj]
        simp_rw [hScard, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          ← Nat.card_eq_fintype_card, hn3_eq]
      have hUord : ∀ x ∈ U, orderOf x = 3 := by
        intro x hx
        simp only [U, Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.mem_erase,
          Finset.mem_filter] at hx
        rcases hx with ⟨Q, hxne, hxQ⟩
        have hdvd : orderOf x ∣ Nat.card Q.toSubgroup := by
          change orderOf ((⟨x, hxQ⟩ : Q.toSubgroup) : M) ∣ Nat.card Q.toSubgroup
          rw [Subgroup.orderOf_coe, Nat.card_eq_fintype_card]
          exact orderOf_dvd_card
        rw [hQcard_all Q] at hdvd
        exact (Nat.prime_three.eq_one_or_self_of_dvd _ hdvd).resolve_left
          (fun h => hxne (orderOf_eq_one_iff.mp h))
      obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 M))
      have hfac2 : (12 : ℕ).factorization 2 = 2 := by
        rw [show (12 : ℕ) = 2 ^ 2 * 3 by decide,
          Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
          Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
      have hPcard_all : ∀ R : Sylow 2 M, Nat.card R.toSubgroup = 4 := fun R => by
        rw [Sylow.card_eq_multiplicity R, hM12, hfac2]; norm_num
      have hdisj_R : ∀ R : Sylow 2 M, Disjoint U (Finset.univ.filter (· ∈ R.toSubgroup)) := by
        intro R
        rw [Finset.disjoint_left]
        intro x hxU hxR
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxR
        have h3 := hUord x hxU
        have hdvd : orderOf x ∣ Nat.card R.toSubgroup := by
          change orderOf ((⟨x, hxR⟩ : R.toSubgroup) : M) ∣ Nat.card R.toSubgroup
          rw [Subgroup.orderOf_coe, Nat.card_eq_fintype_card]
          exact orderOf_dvd_card
        rw [hPcard_all R, h3] at hdvd
        exact absurd hdvd (by decide)
      have hPset : Finset.univ.filter (· ∈ P.toSubgroup) = Finset.univ \ U := by
        refine Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ x, Finset.disjoint_right.mp (hdisj_R P) hx⟩) ?_
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ← Nat.card_eq_fintype_card,
          hM12, hUcard, show (Finset.univ.filter (· ∈ P.toSubgroup)).card = Nat.card P.toSubgroup by
            rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype], hPcard_all P]
      have _ : Subsingleton (Sylow 2 M) := ⟨fun R1 R2 => by
        have hle : ∀ R : Sylow 2 M, R.toSubgroup ≤ P.toSubgroup := fun R x hx => by
          have : x ∈ Finset.univ \ U := Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ x, Finset.disjoint_right.mp (hdisj_R R) (by simp [hx])⟩
          rw [← hPset] at this; simpa using this
        exact Sylow.ext ((subgroup_eq_of_le_of_card_ge (hle R1) (by rw [hPcard_all R1, hPcard_all P])).trans
          (subgroup_eq_of_le_of_card_ge (hle R2) (by rw [hPcard_all R2, hPcard_all P])).symm)⟩
      have hPnorm : P.toSubgroup.Normal := Sylow.normal_of_subsingleton P
      let PG : Subgroup G := P.toSubgroup.map M.subtype
      have hPGcard : Nat.card PG = 4 := by
        rw [← hPcard_all P]
        exact Nat.card_congr (Subgroup.equivMapOfInjective P.toSubgroup M.subtype
          Subtype.val_injective).symm.toEquiv
      exact solvPrim_not_normal_pGroup_action D (P := PG) Nat.prime_two
        (fun x hx => by rcases hx with ⟨y, _, rfl⟩; exact y.2)
        (fun hb => by rw [hb, Subgroup.card_bot] at hPGcard; omega)
        (fun x hx y hy => by rcases hy with ⟨z, hz, rfl⟩; exact ⟨⟨x, hx⟩ * z * ⟨x, hx⟩⁻¹, hPnorm.conj_mem z hz ⟨x, hx⟩, rfl⟩)
        (IsPGroup.of_card (n := 2) (by simpa using hPGcard)) (by omega)
  · -- (9, 6): normal Sylow 3
    obtain ⟨P, hPM, hPne, _, hPp, hPnorm⟩ := solvPrim_unique_sylow_normal (r := 3) (a := 1) (m := 2)
      Nat.prime_three (by simpa using hM6) (by decide) (by decide)
      (fun d hd hm => by have := Nat.le_of_dvd (by decide) hd; interval_cases d <;> omega)
    exact solvPrim_not_normal_pGroup_action D Nat.prime_three hPM hPne hPnorm hPp (by omega)
  · -- (9, 10): normal Sylow 5
    obtain ⟨P, hPM, hPne, _, hPp, hPnorm⟩ := solvPrim_unique_sylow_normal (r := 5) (a := 1) (m := 2)
      (by decide : Nat.Prime 5) (by simpa using hM10) (by decide) (by decide)
      (fun d hd hm => by have := Nat.le_of_dvd (by decide) hd; interval_cases d <;> omega)
    exact solvPrim_not_normal_pGroup_action D (by decide : Nat.Prime 5) hPM hPne hPnorm hPp (by omega)
  · -- (16, 6): normal Sylow 3 = <r> and involution s fixing v ∈ N \ {1}; W = <v, rvr⁻¹, r²vr⁻²> has |W| ≤ 8 < 16!
    classical
    have _ : D.N.Normal := D.hNnorm
    have hDp2 : D.p = 2 := by
      have h16 : D.p ^ D.d = 2 ^ 4 := D.hNcard.symm.trans hN16
      have hdvd : D.p ∣ 2 ^ 4 := h16 ▸ dvd_pow_self D.p (by have := D.hd; omega)
      exact (Nat.prime_two.eq_one_or_self_of_dvd D.p (D.hp.dvd_of_dvd_pow hdvd)).resolve_left D.hp.ne_one
    have hNexp2 : ∀ x ∈ D.N, x * x = 1 := fun x hx => by
      have h := D.hNexp x hx
      rw [hDp2, pow_two] at h
      exact h
    obtain ⟨P3, hP3M, hP3ne, hP3card', hP3p, hP3norm⟩ := solvPrim_unique_sylow_normal (r := 3) (a := 1) (m := 2)
      Nat.prime_three (by simpa using hM6) (by decide) (by decide)
      (fun d hd hm => by have := Nat.le_of_dvd (by decide) hd; interval_cases d <;> omega)
    have hP3card : Nat.card P3 = 3 := by simpa using hP3card'
    let _ : Fintype M := Fintype.ofFinite M
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨s0, hs0⟩ := exists_prime_orderOf_dvd_card 2 (G := M)
      (by rw [← Nat.card_eq_fintype_card, hM6]; decide)
    let s : G := s0.1
    have hsM : s ∈ M := s0.2
    have hs2 : s * s = 1 := by
      have : s0 ^ 2 = 1 := by rw [← hs0]; exact pow_orderOf_eq_one s0
      simpa [pow_two, s] using congrArg Subtype.val this
    have hsne1 : s ≠ 1 := fun h => by
      have : s0 = 1 := Subtype.ext h
      rw [this, orderOf_one] at hs0; omega
    let _ : Fintype P3 := Fintype.ofFinite P3
    obtain ⟨r0, hr0⟩ := exists_prime_orderOf_dvd_card 3 (G := P3)
      (by rw [← Nat.card_eq_fintype_card, hP3card])
    let r : G := r0.1
    have hrP3 : r ∈ P3 := r0.2
    have hrM : r ∈ M := hP3M hrP3
    have hr3 : r ^ 3 = 1 := by
      have : r0 ^ 3 = 1 := by rw [← hr0]; exact pow_orderOf_eq_one r0
      exact congrArg Subtype.val this
    have hrne1 : r ≠ 1 := fun h => by
      have : r0 = 1 := Subtype.ext h
      rw [this, orderOf_one] at hr0; omega
    -- P3 = {1, r, r^2}, so s * r * s⁻¹ ∈ {r, r^2}
    have hP3_eq : ∀ x ∈ P3, x = 1 ∨ x = r ∨ x = r ^ 2 := by
      intro x hx
      have hzp : Subgroup.zpowers r0 = ⊤ :=
        subgroup_eq_of_le_of_card_ge le_top (by rw [Subgroup.card_top, Nat.card_zpowers, hr0, hP3card])
      have hx' : (⟨x, hx⟩ : P3) ∈ Subgroup.zpowers r0 := hzp ▸ trivial
      obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hx'
      have hmod : r0 ^ (z % (3 : ℤ)).toNat = ⟨x, hx⟩ := by
        have hnn : 0 ≤ z % (3 : ℤ) := Int.emod_nonneg z (by decide)
        have hdiv : (3 : ℤ) * (z / 3) + z % 3 = z := Int.mul_ediv_add_emod z 3
        have hr03 : r0 ^ (3 : ℤ) = 1 := by
          change r0 ^ ((3 : ℕ) : ℤ) = 1
          rw [zpow_natCast, ← hr0, pow_orderOf_eq_one]
        calc
          r0 ^ (z % (3 : ℤ)).toNat = r0 ^ ((z % (3 : ℤ)).toNat : ℤ) := (zpow_natCast _ _).symm
          _ = r0 ^ (z % (3 : ℤ)) := by rw [Int.toNat_of_nonneg hnn]
          _ = (r0 ^ (3 : ℤ)) ^ (z / 3) * r0 ^ (z % (3 : ℤ)) := by rw [hr03, one_zpow, one_mul]
          _ = r0 ^ ((3 : ℤ) * (z / 3) + z % 3) := by rw [zpow_add, zpow_mul]
          _ = r0 ^ z := by rw [hdiv]
          _ = ⟨x, hx⟩ := hz
      have hlt3 : (z % (3 : ℤ)).toNat < 3 := by omega
      have hval := congrArg Subtype.val hmod
      interval_cases hq : (z % (3 : ℤ)).toNat
      · left; simpa [hq] using hval.symm
      · right; left; simpa [hq, r] using hval.symm
      · right; right; simpa [hq, r] using hval.symm
    have hsrs : s * r * s⁻¹ = r ∨ s * r * s⁻¹ = r ^ 2 := by
      have hmem : s * r * s⁻¹ ∈ P3 := hP3norm s hsM r hrP3
      rcases hP3_eq _ hmem with h1 | hr1 | hr2
      · exfalso; apply hrne1
        calc r = s⁻¹ * (s * r * s⁻¹) * s := by group
        _ = s⁻¹ * 1 * s := by rw [h1]
        _ = 1 := by group
      · exact Or.inl hr1
      · exact Or.inr hr2
    -- M = P3 ⊔ zpowers s
    have hMgen : P3 ⊔ Subgroup.zpowers s = M := by
      have hle : P3 ⊔ Subgroup.zpowers s ≤ M := sup_le hP3M (Subgroup.zpowers_le.mpr hsM)
      have h3dvd : 3 ∣ Nat.card (P3 ⊔ Subgroup.zpowers s : Subgroup G) :=
        hP3card ▸ Subgroup.card_dvd_of_le le_sup_left
      have h2dvd : 2 ∣ Nat.card (P3 ⊔ Subgroup.zpowers s : Subgroup G) := by
        have hz2 : Nat.card (Subgroup.zpowers s) = 2 := by
          rw [Nat.card_zpowers, show orderOf s = 2 by
            change orderOf (s0 : G) = 2; rw [Subgroup.orderOf_coe, hs0]]
        exact hz2 ▸ Subgroup.card_dvd_of_le le_sup_right
      have h6dvd : 6 ∣ Nat.card (P3 ⊔ Subgroup.zpowers s : Subgroup G) :=
        Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2dvd h3dvd
      have hge6 : 6 ≤ Nat.card (P3 ⊔ Subgroup.zpowers s : Subgroup G) :=
        Nat.le_of_dvd Nat.card_pos h6dvd
      exact subgroup_eq_of_le_of_card_ge hle (by omega)
    -- <s0> (2-group) acts on D.N (order 16), so fixes some v ∈ D.N \ {1}
    let S2 : Subgroup G := Subgroup.zpowers s
    have hS2p : IsPGroup 2 S2 := IsPGroup.of_card (n := 1) (by
      rw [pow_one, Nat.card_zpowers]
      change orderOf (s0 : G) = 2; rw [Subgroup.orderOf_coe, hs0])
    let _ : MulAction S2 D.N :=
      { smul := fun x n => ⟨x.1 * n.1 * x.1⁻¹, D.hNnorm.conj_mem n.1 n.2 x.1⟩
        one_smul := fun n => by ext; change (1 : G) * n.1 * (1 : G)⁻¹ = n.1; group
        mul_smul := fun x y n => by
          ext; change (x.1 * y.1) * n.1 * (x.1 * y.1)⁻¹ = x.1 * (y.1 * n.1 * y.1⁻¹) * x.1⁻¹; group }
    have hmod2 := hS2p.card_modEq_card_fixedPoints D.N
    rw [hN16] at hmod2
    have hfix_ge2 : 2 ≤ Nat.card (MulAction.fixedPoints S2 D.N) := by
      have hpos : 0 < Nat.card (MulAction.fixedPoints S2 D.N) := by
        have _ : Nonempty (MulAction.fixedPoints S2 D.N) :=
          ⟨⟨1, fun x => by ext; change x.1 * 1 * x.1⁻¹ = 1; group⟩⟩
        exact Nat.card_pos
      change 16 % 2 = Nat.card (MulAction.fixedPoints S2 D.N) % 2 at hmod2
      omega
    have _ : Nontrivial (MulAction.fixedPoints S2 D.N) :=
      Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨v0, hv0ne⟩ := exists_ne (⟨1, fun x => by ext; change x.1 * 1 * x.1⁻¹ = 1; group⟩ :
      MulAction.fixedPoints S2 D.N)
    let v : G := v0.1.1
    have hvN : v ∈ D.N := v0.1.2
    have hvne1 : v ≠ 1 := fun h => hv0ne (Subtype.ext (Subtype.ext h))
    have hvs : s * v * s⁻¹ = v :=
      congrArg Subtype.val (v0.2 ⟨s, Subgroup.mem_zpowers s⟩)
    -- Let v0' = v, v1 = r*v*r⁻¹, v2 = r^2*v*(r^2)⁻¹. Let W = {v^a * v1^b * v2^c | a,b,c ∈ Fin 2}
    let v1 : G := r * v * r⁻¹
    let v2 : G := r ^ 2 * v * (r ^ 2)⁻¹
    have hv1N : v1 ∈ D.N := D.hNnorm.conj_mem v hvN r
    have hv2N : v2 ∈ D.N := D.hNnorm.conj_mem v hvN (r ^ 2)
    let W : Subgroup G := Subgroup.closure ({v, v1, v2} : Set G)
    have hWN : W ≤ D.N := by
      rw [Subgroup.closure_le]
      intro x hx
      rcases hx with rfl | rfl | rfl
      · exact hvN
      · exact hv1N
      · exact hv2N
    have hWne : W ≠ ⊥ := fun hb => hvne1 (Subgroup.mem_bot.mp (hb ▸ Subgroup.subset_closure (by simp)))
    have hW_lt16 : Nat.card W ≤ 8 := by
      let f : Fin 2 × Fin 2 × Fin 2 → G := fun ⟨a, b, c⟩ => v ^ a.1 * v1 ^ b.1 * v2 ^ c.1
      have hWsub : ∀ x ∈ W, ∃ t : Fin 2 × Fin 2 × Fin 2, f t = x := by
        let T : Subgroup G :=
          { carrier := Set.range f
            one_mem' := ⟨(0, 0, 0), by simp [f]⟩
            mul_mem' := by
              rintro _ _ ⟨⟨a1, b1, c1⟩, rfl⟩ ⟨⟨a2, b2, c2⟩, rfl⟩
              refine ⟨(⟨(a1.1 + a2.1) % 2, Nat.mod_lt _ (by decide)⟩,
                ⟨(b1.1 + b2.1) % 2, Nat.mod_lt _ (by decide)⟩,
                ⟨(c1.1 + c2.1) % 2, Nat.mod_lt _ (by decide)⟩), ?_⟩
              have hpow2 : ∀ u ∈ D.N, ∀ k : ℕ, u ^ (k % 2) = u ^ k := by
                intro u hu k
                have h2 : u ^ 2 = 1 := by rw [pow_two]; exact hNexp2 u hu
                have hdiv := Nat.div_add_mod k 2
                conv_rhs => rw [← hdiv, pow_add, pow_mul, h2, one_pow, one_mul]
              have hv_comm : ∀ x ∈ D.N, ∀ y ∈ D.N, x * y = y * x := D.hNcomm
              have h1 := hpow2 v hvN (a1.1 + a2.1)
              have h2 := hpow2 v1 hv1N (b1.1 + b2.1)
              have h3 := hpow2 v2 hv2N (c1.1 + c2.1)
              simp only [f]
              rw [h1, h2, h3, pow_add, pow_add, pow_add]
              -- All factors lie in the abelian subgroup D.N
              have ha1N : v ^ a1.1 ∈ D.N := D.N.pow_mem hvN _
              have ha2N : v ^ a2.1 ∈ D.N := D.N.pow_mem hvN _
              have hb1N : v1 ^ b1.1 ∈ D.N := D.N.pow_mem hv1N _
              have hb2N : v1 ^ b2.1 ∈ D.N := D.N.pow_mem hv1N _
              have hc1N : v2 ^ c1.1 ∈ D.N := D.N.pow_mem hv2N _
              have hc2N : v2 ^ c2.1 ∈ D.N := D.N.pow_mem hv2N _
              -- Equate products inside abelian subgroup D.N via subtype CommGroup!
              have hsub_eq : (⟨v ^ a1.1, ha1N⟩ : D.N) * ⟨v ^ a2.1, ha2N⟩ *
                  (⟨v1 ^ b1.1, hb1N⟩ * ⟨v1 ^ b2.1, hb2N⟩) *
                  (⟨v2 ^ c1.1, hc1N⟩ * ⟨v2 ^ c2.1, hc2N⟩) =
                  (⟨v ^ a1.1, ha1N⟩ * ⟨v1 ^ b1.1, hb1N⟩ * ⟨v2 ^ c1.1, hc1N⟩) *
                  (⟨v ^ a2.1, ha2N⟩ * ⟨v1 ^ b2.1, hb2N⟩ * ⟨v2 ^ c2.1, hc2N⟩) := by
                let _ : CommGroup D.N := { mul_comm := fun x y => Subtype.ext (D.hNcomm x.1 x.2 y.1 y.2) }
                ac_rfl
              exact congrArg Subtype.val hsub_eq
            inv_mem' := by
              rintro _ ⟨t, rfl⟩
              refine ⟨t, ?_⟩
              have htN : f t ∈ D.N := D.N.mul_mem (D.N.mul_mem (D.N.pow_mem hvN _) (D.N.pow_mem hv1N _)) (D.N.pow_mem hv2N _)
              exact eq_inv_of_mul_eq_one_left (hNexp2 (f t) htN) }
        have hWT : W ≤ T := by
          rw [Subgroup.closure_le]
          intro x hx
          rcases hx with rfl | rfl | rfl
          · exact ⟨(1, 0, 0), by simp [f]⟩
          · exact ⟨(0, 1, 0), by simp [f]⟩
          · exact ⟨(0, 0, 1), by simp [f]⟩
        exact fun x hx => hWT hx
      let g : Fin 2 × Fin 2 × Fin 2 → W := fun t =>
        ⟨f t, W.mul_mem (W.mul_mem (W.pow_mem (Subgroup.subset_closure (by simp)) _)
          (W.pow_mem (Subgroup.subset_closure (by simp)) _))
          (W.pow_mem (Subgroup.subset_closure (by simp)) _)⟩
      have hsurj : Function.Surjective g := fun ⟨x, hx⟩ => by
        obtain ⟨t, ht⟩ := hWsub x hx
        exact ⟨t, Subtype.ext ht⟩
      calc
        Nat.card W ≤ Nat.card (Fin 2 × Fin 2 × Fin 2) := Nat.card_le_card_of_surjective g hsurj
        _ = 8 := by rw [Nat.card_eq_fintype_card]; decide
    -- W is normalized by r and by s, hence by M = P3 ⊔ zpowers s!
    have hW_conj_r : ∀ w ∈ W, r * w * r⁻¹ ∈ W := by
      intro w hw
      have hle : W ≤ W.map (MulAut.conj r⁻¹).toMonoidHom := by
        rw [Subgroup.closure_le]
        intro x hx
        rcases hx with rfl | rfl | rfl
        · refine ⟨v1, Subgroup.subset_closure (by simp), ?_⟩
          change r⁻¹ * (r * v * r⁻¹) * r⁻¹⁻¹ = v; group
        · refine ⟨v2, Subgroup.subset_closure (by simp), ?_⟩
          change r⁻¹ * (r ^ 2 * v * (r ^ 2)⁻¹) * r⁻¹⁻¹ = r * v * r⁻¹
          rw [pow_two, mul_inv_rev, inv_inv]; group
        · refine ⟨v, Subgroup.subset_closure (by simp), ?_⟩
          change r⁻¹ * v * r⁻¹⁻¹ = r ^ 2 * v * (r ^ 2)⁻¹
          have hr_inv : r⁻¹ = r ^ 2 := by
            calc r⁻¹ = r⁻¹ * 1 := (mul_one _).symm
            _ = r⁻¹ * r ^ 3 := by rw [hr3]
            _ = r⁻¹ * (r * r ^ 2) := by rw [pow_succ']
            _ = r ^ 2 := by group
          rw [hr_inv]
      rcases hle hw with ⟨y, hy, hyw⟩
      have : r * w * r⁻¹ = y := by
        have h1 : r⁻¹ * y * r = w := by simpa using hyw
        rw [← h1]; group
      rwa [this]
    have hW_conj_s : ∀ w ∈ W, s * w * s⁻¹ ∈ W := by
      intro w hw
      have hle : W ≤ W.map (MulAut.conj s⁻¹).toMonoidHom := by
        rw [Subgroup.closure_le]
        intro x hx
        have hs_inv : s⁻¹ = s := (eq_inv_of_mul_eq_one_left hs2).symm
        rcases hx with rfl | rfl | rfl
        · refine ⟨v, Subgroup.subset_closure (by simp), ?_⟩
          change s⁻¹ * v * s⁻¹⁻¹ = v
          rw [inv_inv, hs_inv]; simpa [hs_inv] using hvs
        · rcases hsrs with hsr1 | hsr2
          · refine ⟨v1, Subgroup.subset_closure (by simp), ?_⟩
            change s⁻¹ * (r * v * r⁻¹) * s⁻¹⁻¹ = r * v * r⁻¹
            rw [inv_inv]
            have hss : s⁻¹ * (r * v * r⁻¹) * s = s * (r * v * r⁻¹) * s⁻¹ := by rw [hs_inv]
            calc
              s⁻¹ * (r * v * r⁻¹) * s = s * (r * v * r⁻¹) * s⁻¹ := hss
              _ = (s * r * s⁻¹) * (s * v * s⁻¹) * (s * r * s⁻¹)⁻¹ := by group
              _ = r * v * r⁻¹ := by rw [hsr1, hvs]
          · refine ⟨v2, Subgroup.subset_closure (by simp), ?_⟩
            change s⁻¹ * (r ^ 2 * v * (r ^ 2)⁻¹) * s⁻¹⁻¹ = r * v * r⁻¹
            have hsr2' : s * r ^ 2 * s⁻¹ = r := by
              calc
                s * r ^ 2 * s⁻¹ = (s * r * s⁻¹) ^ 2 := (conj_pow (a := s) (b := r)).symm
                _ = (r ^ 2) ^ 2 := by rw [hsr2]
                _ = r ^ 3 * r := by rw [← pow_mul, show 2 * 2 = 3 + 1 by decide, pow_add, pow_one]
                _ = r := by rw [hr3, one_mul]
            rw [inv_inv]
            have hss : s⁻¹ * (r ^ 2 * v * (r ^ 2)⁻¹) * s = s * (r ^ 2 * v * (r ^ 2)⁻¹) * s⁻¹ := by rw [hs_inv]
            calc
              s⁻¹ * (r ^ 2 * v * (r ^ 2)⁻¹) * s = s * (r ^ 2 * v * (r ^ 2)⁻¹) * s⁻¹ := hss
              _ = (s * r ^ 2 * s⁻¹) * (s * v * s⁻¹) * (s * r ^ 2 * s⁻¹)⁻¹ := by group
              _ = r * v * r⁻¹ := by rw [hsr2', hvs]
        · rcases hsrs with hsr1 | hsr2
          · refine ⟨v2, Subgroup.subset_closure (by simp), ?_⟩
            change s⁻¹ * (r ^ 2 * v * (r ^ 2)⁻¹) * s⁻¹⁻¹ = r ^ 2 * v * (r ^ 2)⁻¹
            have hsr1' : s * r ^ 2 * s⁻¹ = r ^ 2 := by
              rw [← conj_pow, hsr1]
            rw [inv_inv]
            have hss : s⁻¹ * (r ^ 2 * v * (r ^ 2)⁻¹) * s = s * (r ^ 2 * v * (r ^ 2)⁻¹) * s⁻¹ := by rw [hs_inv]
            calc
              s⁻¹ * (r ^ 2 * v * (r ^ 2)⁻¹) * s = s * (r ^ 2 * v * (r ^ 2)⁻¹) * s⁻¹ := hss
              _ = (s * r ^ 2 * s⁻¹) * (s * v * s⁻¹) * (s * r ^ 2 * s⁻¹)⁻¹ := by group
              _ = r ^ 2 * v * (r ^ 2)⁻¹ := by rw [hsr1', hvs]
          · refine ⟨v1, Subgroup.subset_closure (by simp), ?_⟩
            change s⁻¹ * (r * v * r⁻¹) * s⁻¹⁻¹ = r ^ 2 * v * (r ^ 2)⁻¹
            rw [inv_inv]
            have hss : s⁻¹ * (r * v * r⁻¹) * s = s * (r * v * r⁻¹) * s⁻¹ := by rw [hs_inv]
            calc
              s⁻¹ * (r * v * r⁻¹) * s = s * (r * v * r⁻¹) * s⁻¹ := hss
              _ = (s * r * s⁻¹) * (s * v * s⁻¹) * (s * r * s⁻¹)⁻¹ := by group
              _ = r ^ 2 * v * (r ^ 2)⁻¹ := by rw [hsr2, hvs]
      rcases hle hw with ⟨y, hy, hyw⟩
      have : s * w * s⁻¹ = y := by
        have h1 : s⁻¹ * y * s = w := by simpa using hyw
        rw [← h1]; group
      rwa [this]
    have hMinv : ∀ m ∈ M, ∀ w ∈ W, m * w * m⁻¹ ∈ W := by
      have hr_norm : r ∈ Subgroup.normalizer W := by
        intro w
        refine ⟨fun hw => hW_conj_r w hw, fun hw => ?_⟩
        have h3 := hW_conj_r _ (hW_conj_r _ hw)
        have : r * (r * (r * w * r⁻¹) * r⁻¹) * r⁻¹ = w := by
          calc
            r * (r * (r * w * r⁻¹) * r⁻¹) * r⁻¹ = r ^ 3 * w * (r ^ 3)⁻¹ := by
              rw [pow_three]; group
            _ = w := by rw [hr3]; group
        rwa [this] at h3
      have hs_norm : s ∈ Subgroup.normalizer W := by
        intro w
        refine ⟨fun hw => hW_conj_s w hw, fun hw => ?_⟩
        have h2 := hW_conj_s _ hw
        have : s * (s * w * s⁻¹) * s⁻¹ = w := by
          calc
            s * (s * w * s⁻¹) * s⁻¹ = (s * s) * w * (s * s)⁻¹ := by group
            _ = w := by rw [hs2]; group
        rwa [this] at h2
      have hMle : M ≤ Subgroup.normalizer W := by
        rw [← hMgen]
        refine sup_le ?_ (Subgroup.zpowers_le.mpr hs_norm)
        intro x hx
        rcases hP3_eq x hx with rfl | rfl | rfl
        · exact one_mem _
        · exact hr_norm
        · rw [pow_two]; exact Subgroup.mul_mem _ hr_norm hr_norm
      intro m hm w hw
      exact (hMle hm w).mp hw
    have hWN_eq : W = D.N := (D.hMirred W hWN hMinv).resolve_left hWne
    rw [hWN_eq, hN16] at hW_lt16
    omega

lemma complements_conj_of_coprime {G : Type} [Group G] [Finite G]
    {N M1 M2 : Subgroup G} [N.Normal]
    (hNcomm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a)
    (h1inf : N ⊓ M1 = ⊥) (h1sup : N ⊔ M1 = ⊤)
    (h2inf : N ⊓ M2 = ⊥) (h2sup : N ⊔ M2 = ⊤)
    (hcop : Nat.Coprime (Nat.card N) (Nat.card M1)) :
    ∃ u ∈ N, M2 = M1.map (MulAut.conj u).toMonoidHom := by
  classical
  let _ : Fintype M1 := Fintype.ofFinite M1
  let _ : CommGroup N := { mul_comm := fun a b => Subtype.ext (hNcomm a.1 a.2 b.1 b.2) }
  -- Every m ∈ M1 has a unique f m ∈ N such that (f m : G) * m ∈ M2
  have hex_f : ∀ m : M1, ∃ n : N, n.1 * m.1 ∈ M2 := by
    intro m
    have hmem : m.1 ∈ (N : Set G) * (M2 : Set G) := by
      rw [← Subgroup.normal_mul N M2, h2sup]
      trivial
    rcases hmem with ⟨n, hn, m2, hm2, heq⟩
    refine ⟨⟨n⁻¹, N.inv_mem hn⟩, ?_⟩
    have : n⁻¹ * m.1 = m2 := by rw [← heq]; group
    rwa [this]
  choose f hf using hex_f
  have hcocycle : ∀ x y : M1,
      f (x * y) = f x * ⟨x.1 * (f y).1 * x.1⁻¹, ‹N.Normal›.conj_mem _ (f y).2 x.1⟩ := by
    intro x y
    apply Subtype.ext
    have h1 : (f (x * y)).1 * (x.1 * y.1) ∈ M2 := hf (x * y)
    have h2 : ((f x).1 * (x.1 * (f y).1 * x.1⁻¹)) * (x.1 * y.1) ∈ M2 := by
      have : ((f x).1 * (x.1 * (f y).1 * x.1⁻¹)) * (x.1 * y.1) =
          ((f x).1 * x.1) * ((f y).1 * y.1) := by group
      rw [this]
      exact M2.mul_mem (hf x) (hf y)

    have hAB : (f (x * y)).1 * ((f x).1 * (x.1 * (f y).1 * x.1⁻¹))⁻¹ ∈ N ⊓ M2 := by
      refine ⟨N.mul_mem (f (x * y)).2 (N.inv_mem (N.mul_mem (f x).2 (‹N.Normal›.conj_mem _ (f y).2 x.1))), ?_⟩
      have heq : (f (x * y)).1 * ((f x).1 * (x.1 * (f y).1 * x.1⁻¹))⁻¹ =
          ((f (x * y)).1 * (x.1 * y.1)) * (((f x).1 * (x.1 * (f y).1 * x.1⁻¹)) * (x.1 * y.1))⁻¹ := by
        group
      rw [heq]
      exact M2.mul_mem h1 (M2.inv_mem h2)
    rw [h2inf, Subgroup.mem_bot] at hAB
    exact eq_of_mul_inv_eq_one hAB
  -- Let s = ∏ y : M1, f y ∈ N
  let s : N := ∏ y : M1, f y
  have hs_conj : ∀ x : M1,
      (⟨x.1 * s.1 * x.1⁻¹, ‹N.Normal›.conj_mem s.1 s.2 x.1⟩ : N) = (f x)⁻¹ ^ Fintype.card M1 * s := by
    intro x
    let conj_x : N →* N :=
      { toFun := fun n => ⟨x.1 * n.1 * x.1⁻¹, ‹N.Normal›.conj_mem n.1 n.2 x.1⟩
        map_one' := by ext; simp
        map_mul' := fun a b => by
          ext; change x.1 * (a.1 * b.1) * x.1⁻¹ = (x.1 * a.1 * x.1⁻¹) * (x.1 * b.1 * x.1⁻¹); group }
    have h1 : conj_x s = ∏ y : M1, conj_x (f y) := map_prod conj_x f Finset.univ
    have h2 : ∀ y : M1, conj_x (f y) = (f x)⁻¹ * f (x * y) := fun y => by
      have hc := hcocycle x y
      exact eq_inv_mul_of_mul_eq hc.symm
    change conj_x s = _
    rw [h1]
    simp_rw [h2, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    congr 1
    exact Fintype.prod_equiv (Equiv.mulLeft x) (fun y => f (x * y)) f (fun _ => rfl)
  -- Pick k : ℕ with k * Fintype.card M1 ≡ 1 [MOD Nat.card N]
  have hcop' : Nat.Coprime (Fintype.card M1) (Nat.card N) := by
    rw [← Nat.card_eq_fintype_card]; exact hcop.symm
  let k := Nat.gcdA (Fintype.card M1) (Nat.card N)
  have hbez : (Fintype.card M1 : ℤ) * k + (Nat.card N : ℤ) * Nat.gcdB (Fintype.card M1) (Nat.card N) = 1 := by
    have := Nat.gcd_eq_gcd_ab (Fintype.card M1) (Nat.card N)
    rw [hcop'.gcd_eq_one, Nat.cast_one] at this
    exact this.symm
  let u : N := s ^ k
  have hfu : ∀ x : M1, f x = u * (⟨x.1 * u.1⁻¹ * x.1⁻¹, ‹N.Normal›.conj_mem _ (N.inv_mem u.2) x.1⟩ : N) := by
    intro x
    have hpowN : ∀ n : N, n ^ (Nat.card N : ℤ) = 1 := fun n => by
      let _ : Fintype N := Fintype.ofFinite N
      rw [zpow_natCast, Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    have h1 : (f x) ^ (Fintype.card M1 : ℤ) =
        s * (⟨x.1 * s.1⁻¹ * x.1⁻¹, ‹N.Normal›.conj_mem _ (N.inv_mem s.2) x.1⟩ : N) := by
      have hs := hs_conj x
      have hs_inv : (⟨x.1 * s.1⁻¹ * x.1⁻¹, ‹N.Normal›.conj_mem _ (N.inv_mem s.2) x.1⟩ : N) =
          (⟨x.1 * s.1 * x.1⁻¹, ‹N.Normal›.conj_mem s.1 s.2 x.1⟩ : N)⁻¹ := by
        ext; change x.1 * s.1⁻¹ * x.1⁻¹ = (x.1 * s.1 * x.1⁻¹)⁻¹; group
      rw [hs_inv, hs, mul_inv, inv_pow, inv_inv, zpow_natCast]
      rw [mul_comm, mul_assoc, inv_mul_cancel, mul_one]
    have hfx_eq : f x = ((f x) ^ (Fintype.card M1 : ℤ)) ^ k := by
      rw [← zpow_mul]
      calc
        f x = (f x) ^ (1 : ℤ) := (zpow_one _).symm
        _ = (f x) ^ ((Fintype.card M1 : ℤ) * k + (Nat.card N : ℤ) * Nat.gcdB (Fintype.card M1) (Nat.card N)) := by
          rw [hbez]
        _ = (f x) ^ ((Fintype.card M1 : ℤ) * k) * ((f x) ^ (Nat.card N : ℤ)) ^ Nat.gcdB (Fintype.card M1) (Nat.card N) := by
          rw [zpow_add, zpow_mul, zpow_mul]
        _ = (f x) ^ ((Fintype.card M1 : ℤ) * k) := by rw [hpowN, one_zpow, mul_one]
    rw [hfx_eq, h1, mul_zpow]
    congr 1
    let conj_x : N →* N :=
      { toFun := fun n => ⟨x.1 * n.1 * x.1⁻¹, ‹N.Normal›.conj_mem n.1 n.2 x.1⟩
        map_one' := by ext; simp
        map_mul' := fun a b => by
          ext; change x.1 * (a.1 * b.1) * x.1⁻¹ = (x.1 * a.1 * x.1⁻¹) * (x.1 * b.1 * x.1⁻¹); group }
    have : (conj_x s⁻¹) ^ k = conj_x (s⁻¹ ^ k) := (map_zpow conj_x s⁻¹ k).symm
    simpa [conj_x, u, inv_zpow] using this
  -- Therefore u * m * u⁻¹ = (f m) * m ∈ M2 for all m ∈ M1!
  have hle : M1.map (MulAut.conj u.1).toMonoidHom ≤ M2 := by
    rintro _ ⟨m, hm, rfl⟩
    have hfm : (f ⟨m, hm⟩).1 = u.1 * (m * u.1⁻¹ * m⁻¹) :=
      congrArg Subtype.val (hfu ⟨m, hm⟩)
    have hconj : u.1 * m * u.1⁻¹ = (f ⟨m, hm⟩).1 * m := by
      rw [hfm]; group
    change u.1 * m * u.1⁻¹ ∈ M2
    rw [hconj]
    exact hf ⟨m, hm⟩
  have hcard12 : Nat.card M1 = Nat.card M2 := by
    have c1 := card_sup_mul_card_inf M1 N
    have c2 := card_sup_mul_card_inf M2 N
    rw [sup_comm, h1sup, inf_comm, h1inf, Subgroup.card_top, Subgroup.card_bot, mul_one] at c1
    rw [sup_comm, h2sup, inf_comm, h2inf, Subgroup.card_top, Subgroup.card_bot, mul_one] at c2
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (c1.symm.trans c2)
  have hcard_conj : Nat.card (M1.map (MulAut.conj u.1).toMonoidHom : Subgroup G) = Nat.card M2 := by
    rw [← hcard12]
    exact Nat.card_congr (Subgroup.equivMapOfInjective M1 (MulAut.conj u.1).toMonoidHom
      (MulAut.conj u.1).injective).symm.toEquiv
  exact ⟨u.1, u.2, (subgroup_eq_of_le_of_card_ge hle hcard_conj.ge).symm⟩

lemma complements_conj_card_24 {G : Type} [Group G] [Finite G]
    {M1 M2 : Subgroup G} (hcardG : Nat.card G = 24)
    (hcard1 : Nat.card M1 = 6) (hcard2 : Nat.card M2 = 6)
    (hcore1 : M1.normalCore = ⊥) :
    ∃ g : G, M2 = M1.map (MulAut.conj g).toMonoidHom := by
  -- M2 has a unique Sylow 3-subgroup P3 ◁ M2 (order 3)
  obtain ⟨P3, hP3M2, hP3ne, _, hP3p, hP3norm⟩ := solvPrim_unique_sylow_normal (r := 3) (a := 1) (m := 2)
    Nat.prime_three (by simpa using hcard2) (by decide) (by decide)
    (fun d hd hm => by have := Nat.le_of_dvd (by decide) hd; interval_cases d <;> omega)
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  -- P3 acts on G ⧸ M1 (card 4): |Fix(P3)| ≡ 4 ≡ 1 [MOD 3], so |Fix(P3)| = 1 or 4
  have hidx1 : M1.index = 4 := by
    have h := Subgroup.index_mul_card M1
    rw [hcard1, hcardG] at h; omega
  have hmod := hP3p.card_modEq_card_fixedPoints (G ⧸ M1)
  rw [← Subgroup.index_eq_card, hidx1] at hmod
  have hfix_le4 : Nat.card (MulAction.fixedPoints P3 (G ⧸ M1)) ≤ 4 := by
    calc
      Nat.card (MulAction.fixedPoints P3 (G ⧸ M1)) ≤ Nat.card (G ⧸ M1) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = 4 := by rw [← Subgroup.index_eq_card, hidx1]
  have hfix_ne4 : Nat.card (MulAction.fixedPoints P3 (G ⧸ M1)) ≠ 4 := by
    intro h4
    -- Every coset g M1 is fixed by P3, so P3 ≤ M1.normalCore = ⊥!
    have hall : ∀ q : G ⧸ M1, q ∈ MulAction.fixedPoints P3 (G ⧸ M1) := by
      let _ : Fintype (G ⧸ M1) := Fintype.ofFinite (G ⧸ M1)
      let _ : DecidablePred (· ∈ MulAction.fixedPoints P3 (G ⧸ M1)) := Classical.decPred _
      have heq : Finset.univ.filter (· ∈ MulAction.fixedPoints P3 (G ⧸ M1)) = Finset.univ := by
        refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hidx1,
          ← h4, Nat.card_eq_fintype_card, ← Fintype.card_subtype]
      intro q
      have : q ∈ Finset.univ.filter (· ∈ MulAction.fixedPoints P3 (G ⧸ M1)) := by
        rw [heq]; exact Finset.mem_univ q
      simpa using this
    have hP3_core : P3 ≤ M1.normalCore := by
      let Q : Subgroup G :=
        { carrier := {x : G | ∀ g : G, g⁻¹ * x * g ∈ M1}
          one_mem' := fun g => by simp
          mul_mem' := fun {a b} ha hb g => by
            have : g⁻¹ * (a * b) * g = (g⁻¹ * a * g) * (g⁻¹ * b * g) := by group
            rw [this]; exact M1.mul_mem (ha g) (hb g)
          inv_mem' := fun {a} ha g => by
            have : g⁻¹ * a⁻¹ * g = (g⁻¹ * a * g)⁻¹ := by group
            rw [this]; exact M1.inv_mem (ha g) }
      have hQnorm : Q.Normal := by
        constructor
        intro x hx k g
        have h1 := hx (k⁻¹ * g)
        have : g⁻¹ * (k * x * k⁻¹) * g = (k⁻¹ * g)⁻¹ * x * (k⁻¹ * g) := by group
        rwa [this]
      have hQM1 : Q ≤ M1 := fun x hx => by simpa using hx 1
      have hP3Q : P3 ≤ Q := fun x hx g => by
        have hfix : (⟨x, hx⟩ : P3) • (QuotientGroup.mk g : G ⧸ M1) = QuotientGroup.mk g :=
          hall (QuotientGroup.mk g) ⟨x, hx⟩
        exact (fixed_coset_iff M1 x g).mp hfix
      exact hP3Q.trans (Subgroup.normal_le_normalCore.mpr hQM1)
    rw [hcore1] at hP3_core
    exact hP3ne (le_bot_iff.mp hP3_core)
  have hfix1 : Nat.card (MulAction.fixedPoints P3 (G ⧸ M1)) = 1 := by
    change 4 % 3 = Nat.card (MulAction.fixedPoints P3 (G ⧸ M1)) % 3 at hmod
    omega
  have ⟨hsub_fix, hne_fix⟩ := Nat.card_eq_one_iff_unique.mp hfix1
  obtain ⟨⟨p0, hp0⟩⟩ := hne_fix
  have huniq : ∀ y : MulAction.fixedPoints P3 (G ⧸ M1), y = ⟨p0, hp0⟩ := fun y => hsub_fix.elim y _
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p0
  -- Since P3 ◁ M2, M2 preserves Fix(P3) = {QuotientGroup.mk g}, so M2 fixes QuotientGroup.mk g!
  have hM2le : M2 ≤ M1.map (MulAut.conj g).toMonoidHom := by
    intro m hm
    have hm_fix : m • (QuotientGroup.mk g : G ⧸ M1) ∈ MulAction.fixedPoints P3 (G ⧸ M1) := by
      intro ⟨x, hx⟩
      have hx' : m⁻¹ * x * m ∈ P3 := by
        have := hP3norm m⁻¹ (M2.inv_mem hm) x hx
        simpa [mul_assoc] using this
      have h1 : (m⁻¹ * x * m) • (QuotientGroup.mk g : G ⧸ M1) = QuotientGroup.mk g :=
        hp0 ⟨m⁻¹ * x * m, hx'⟩
      change x • (m • (QuotientGroup.mk g : G ⧸ M1)) = m • QuotientGroup.mk g
      calc
        x • (m • (QuotientGroup.mk g : G ⧸ M1))
            = (m * (m⁻¹ * x * m)) • (QuotientGroup.mk g : G ⧸ M1) := by
          rw [← mul_smul]; congr 1; group
        _ = m • ((m⁻¹ * x * m) • (QuotientGroup.mk g : G ⧸ M1)) := mul_smul _ _ _
        _ = m • QuotientGroup.mk g := by rw [h1]
    have heq : m • (QuotientGroup.mk g : G ⧸ M1) = QuotientGroup.mk g :=
      congrArg Subtype.val (huniq ⟨m • QuotientGroup.mk g, hm_fix⟩)
    have hmem : g⁻¹ * m * g ∈ M1 := (fixed_coset_iff M1 m g).mp heq
    exact ⟨g⁻¹ * m * g, hmem, by change g * (g⁻¹ * m * g) * g⁻¹ = m; group⟩
  have hcard_conj : Nat.card (M1.map (MulAut.conj g).toMonoidHom : Subgroup G) = Nat.card M2 := by
    rw [hcard2, ← hcard1]
    exact Nat.card_congr (Subgroup.equivMapOfInjective M1 (MulAut.conj g).toMonoidHom
      (MulAut.conj g).injective).symm.toEquiv
  exact ⟨g, subgroup_eq_of_le_of_card_ge hM2le hcard_conj.le⟩

lemma solvPrim_card_N4_le6 {G : Type} [Group G] [Finite G] {M : Subgroup G}
    (D : SolvPrimData M) (hN4 : Nat.card D.N = 4) : Nat.card M ≤ 6 := by
  classical
  let φ : M →* Equiv.Perm {n : D.N // n.1 ≠ 1} :=
    { toFun := fun m =>
        { toFun := fun n => ⟨⟨m.1 * n.1.1 * m.1⁻¹, D.hNnorm.conj_mem n.1.1 n.1.2 m.1⟩,
            fun h1 => n.2 (by
              have h1' : m.1 * n.1.1 * m.1⁻¹ = 1 := h1
              calc n.1.1 = m.1⁻¹ * (m.1 * n.1.1 * m.1⁻¹) * m.1 := by group
              _ = m.1⁻¹ * 1 * m.1 := by rw [h1']
              _ = 1 := by group)⟩
          invFun := fun n => ⟨⟨m.1⁻¹ * n.1.1 * m.1, D.hNnorm.conj_mem' n.1.1 n.1.2 m.1⟩,
            fun h1 => n.2 (by
              have h1' : m.1⁻¹ * n.1.1 * m.1 = 1 := h1
              calc n.1.1 = m.1 * (m.1⁻¹ * n.1.1 * m.1) * m.1⁻¹ := by group
              _ = m.1 * 1 * m.1⁻¹ := by rw [h1']
              _ = 1 := by group)⟩
          left_inv := fun n => by
            ext; change m.1⁻¹ * (m.1 * n.1.1 * m.1⁻¹) * m.1 = n.1.1; group
          right_inv := fun n => by
            ext; change m.1 * (m.1⁻¹ * n.1.1 * m.1) * m.1⁻¹ = n.1.1; group }
      map_one' := by
        ext n; change (1 : G) * n.1.1 * (1 : G)⁻¹ = n.1.1; group
      map_mul' := fun a b => by
        ext n; change (a.1 * b.1) * n.1.1 * (a.1 * b.1)⁻¹ = a.1 * (b.1 * n.1.1 * b.1⁻¹) * a.1⁻¹; group }
  have hinj : Function.Injective φ := by
    intro a b hab
    apply Subtype.ext
    have h1 : a.1⁻¹ * b.1 = 1 := D.hMfaith _ (M.mul_mem (M.inv_mem a.2) b.2) fun n hn => by
      by_cases hn1 : n = 1
      · subst hn1; group
      · have h2 := congrArg (fun σ => (σ ⟨⟨n, hn⟩, hn1⟩).1.1) hab
        change a.1 * n * a.1⁻¹ = b.1 * n * b.1⁻¹ at h2
        calc
          (a.1⁻¹ * b.1) * n * (a.1⁻¹ * b.1)⁻¹ = a.1⁻¹ * (b.1 * n * b.1⁻¹) * a.1 := by group
          _ = a.1⁻¹ * (a.1 * n * a.1⁻¹) * a.1 := by rw [← h2]
          _ = n := by group
    exact eq_of_inv_mul_eq_one h1
  have h1 := Nat.card_le_card_of_injective φ hinj
  let _ : Fintype D.N := Fintype.ofFinite D.N
  have hc3 : Nat.card {n : D.N // n.1 ≠ 1} = 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h2 : Finset.univ.filter (fun n : D.N => n.1 ≠ 1) = Finset.univ.erase 1 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        Subtype.ext_iff, OneMemClass.coe_one, and_true]
    rw [h2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ← Nat.card_eq_fintype_card, hN4]
  let _ : Fintype {n : D.N // n.1 ≠ 1} := Fintype.ofFinite _
  have hperm6 : Nat.card (Equiv.Perm {n : D.N // n.1 ≠ 1}) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card, hc3]; decide
  omega

lemma cores_incomparable {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    (hcardG : Nat.card G ≤ 100) {H M1 M2 : Subgroup G}
    (hM1 : IsCoatom M1) (hHM1 : H ≤ M1) (hnM1 : ¬ M1.Normal)
    (hM2 : IsCoatom M2) (hHM2 : H ≤ M2) (hnM2 : ¬ M2.Normal)
    (hne : M1 ≠ M2) (hdouble : DoubleCosetCond H) :
    ¬ M2.normalCore ≤ M1.normalCore := by
  classical
  intro hK2leK1
  let K := M2.normalCore
  let f := QuotientGroup.mk' K
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective K
  let Gq := G ⧸ K
  let M1q := M1.map f
  let M2q := M2.map f
  let Hq := H.map f
  have hKM2 : K ≤ M2 := M2.normalCore_le
  have hKM1 : K ≤ M1 := hK2leK1.trans M1.normalCore_le
  have hback1 : M1q.comap f = M1 := by
    change (M1.map (QuotientGroup.mk' K)).comap (QuotientGroup.mk' K) = M1
    rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr hKM1]
  have hback2 : M2q.comap f = M2 := by
    change (M2.map (QuotientGroup.mk' K)).comap (QuotientGroup.mk' K) = M2
    rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr hKM2]
  have hM1q : IsCoatom M1q := coatom_map_quotient hKM1 hM1
  have hM2q : IsCoatom M2q := coatom_map_quotient hKM2 hM2
  have hnM1q : ¬ M1q.Normal := fun hn => hnM1 (hback1 ▸ (inferInstance : (M1q.comap f).Normal))
  have hnM2q : ¬ M2q.Normal := fun hn => hnM2 (hback2 ▸ (inferInstance : (M2q.comap f).Normal))
  have hne_q : M1q ≠ M2q := fun h => by
    have h' := congrArg (Subgroup.comap f) h
    rw [hback1, hback2] at h'
    exact hne h'
  have hcore2q : M2q.normalCore = ⊥ := by
    have hle : M2q.normalCore.comap f ≤ M2 :=
      (Subgroup.comap_mono M2q.normalCore_le).trans_eq hback2
    have hleK : M2q.normalCore.comap f ≤ K := Subgroup.normal_le_normalCore.mpr hle
    have heq : M2q.normalCore.comap f = f.ker := by
      change M2q.normalCore.comap (QuotientGroup.mk' K) = (QuotientGroup.mk' K).ker
      rw [QuotientGroup.ker_mk']
      exact le_antisymm hleK (QuotientGroup.le_comap_mk' K M2q.normalCore)
    exact (Subgroup.comap_eq_ker_of_surjective hf).mp heq
  have hcardGq : Nat.card Gq ≤ 100 := by
    have h := Subgroup.index_mul_card K
    rw [Subgroup.index_eq_card] at h
    have hpos : 0 < Nat.card K := Nat.card_pos
    nlinarith
  have hdoubleq : DoubleCosetCond Hq := doubleCosetCond_map f hf hdouble
  have hHq1 : Hq ≤ M1q := Subgroup.map_mono hHM1
  have hHq2 : Hq ≤ M2q := Subgroup.map_mono hHM2
  obtain ⟨D⟩ := exists_solvPrimData hM2q hcore2q hnM2q
  have hcard_mul := solvPrim_card_mul D
  have hN_ge3 := solvPrim_N_ge3 hnM2q D
  have hM2_ge2 := solvPrim_M_ge2 hnM2q
  have hno := solvPrim_no_irred_8_9_16 D
  by_cases hKeq : M1.normalCore = M2.normalCore
  · -- Case 1: Same core, so M1q is also core-free, hence both M1q and M2q complement D.N!
    have hcore1q : M1q.normalCore = ⊥ := by
      have hle : M1q.normalCore.comap f ≤ M1 :=
        (Subgroup.comap_mono M1q.normalCore_le).trans_eq hback1
      have hleK : M1q.normalCore.comap f ≤ K := by
        change M1q.normalCore.comap f ≤ M2.normalCore
        rw [← hKeq]; exact Subgroup.normal_le_normalCore.mpr hle
      have heq : M1q.normalCore.comap f = f.ker := by
        change M1q.normalCore.comap (QuotientGroup.mk' K) = (QuotientGroup.mk' K).ker
        rw [QuotientGroup.ker_mk']
        exact le_antisymm hleK (QuotientGroup.le_comap_mk' K M1q.normalCore)
      exact (Subgroup.comap_eq_ker_of_surjective hf).mp heq
    have hN_not_M1 : ¬ D.N ≤ M1q := by
      intro hle
      have _ : D.N.Normal := D.hNnorm
      have := Subgroup.normal_le_normalCore.mpr hle
      rw [hcore1q] at this
      exact D.hNne (le_bot_iff.mp this)
    have h1sup : D.N ⊔ M1q = ⊤ := hM1q.2 (D.N ⊔ M1q) (lt_of_le_of_ne le_sup_right
      (fun h => hN_not_M1 (le_sup_left.trans h.symm.le)))
    have h1inf : D.N ⊓ M1q = ⊥ := by
      have hnorm : (D.N ⊓ M1q).Normal := by
        constructor
        intro x hx g
        have _ : D.N.Normal := D.hNnorm
        have hg : g ∈ (D.N : Set Gq) * (M1q : Set Gq) := by
          rw [← Subgroup.normal_mul D.N M1q, h1sup]; trivial
        rcases hg with ⟨n, hn, m, hm, rfl⟩
        have hmx1 : m * x * m⁻¹ ∈ D.N := D.hNnorm.conj_mem x hx.1 m
        have hmx2 : m * x * m⁻¹ ∈ M1q := M1q.mul_mem (M1q.mul_mem hm hx.2) (M1q.inv_mem hm)
        have heq : (n * m) * x * (n * m)⁻¹ = m * x * m⁻¹ := by
          calc
            (n * m) * x * (n * m)⁻¹ = n * (m * x * m⁻¹) * n⁻¹ := by group
            _ = (m * x * m⁻¹) * n * n⁻¹ := by rw [D.hNcomm n hn _ hmx1]
            _ = m * x * m⁻¹ := by group
        rw [heq]; exact ⟨hmx1, hmx2⟩
      by_contra hne_bot
      exact hN_not_M1 ((D.hNmin (D.N ⊓ M1q) hnorm hne_bot).trans inf_le_right)
    -- Show M1q and M2q are conjugate in Gq (contradicting not_conj_of_doubleCosetCond!)
    have hconj_ex : ∃ g : Gq, M1q = M2q.map (MulAut.conj g).toMonoidHom := by
      by_cases hcop : Nat.Coprime (Nat.card D.N) (Nat.card M2q)
      · have _ : D.N.Normal := D.hNnorm
        obtain ⟨u, _, hu⟩ := complements_conj_of_coprime D.hNcomm D.hNinf D.hNsup h1inf h1sup hcop
        exact ⟨u, hu⟩
      · -- p ∣ |M2q|
        have hpdvdM : D.p ∣ Nat.card M2q := by
          rw [D.hNcard] at hcop
          have h1 : ¬ Nat.Coprime D.p (Nat.card M2q) := fun h => hcop (h.pow_left D.d)
          exact (D.hp.coprime_iff_not_dvd.not.mp h1) |> not_not.mp
        -- If d = 1, M2q is abelian and acts faithfully on C_p, so p ∤ |M2q|!
        have hd_ge2 : 2 ≤ D.d := by
          by_contra hlt
          have hd1 : D.d = 1 := by have := D.hd; omega
          have hcomm := solvPrim_d_eq_one_comm D hd1
          have _ : Fact D.p.Prime := ⟨D.hp⟩
          let _ : Fintype M2q := Fintype.ofFinite M2q
          obtain ⟨m0, hm0⟩ := exists_prime_orderOf_dvd_card D.p (G := M2q)
            (by rwa [← Nat.card_eq_fintype_card])
          have hm1 : m0.1 ≠ 1 := fun h => by
            have : m0 = 1 := Subtype.ext h
            rw [this, orderOf_one] at hm0; have := D.hp.one_lt; omega
          let P : Subgroup Gq := Subgroup.zpowers m0.1
          have hPp : IsPGroup D.p P := IsPGroup.of_card (n := 1) (by
            rw [pow_one, Nat.card_zpowers]
            change orderOf (m0 : Gq) = D.p; rw [Subgroup.orderOf_coe, hm0])
          exact solvPrim_not_normal_pGroup_action D D.hp (Subgroup.zpowers_le.mpr m0.2)
            (fun hb => hm1 (Subgroup.mem_bot.mp (hb ▸ Subgroup.mem_zpowers m0.1)))
            (fun x hx y hy => by
              have hxy : x * y * x⁻¹ = y := by
                have hc := hcomm x hx y (Subgroup.zpowers_le.mpr m0.2 hy)
                rw [hc]; group
              rwa [hxy]) hPp (by
                rw [D.hNcard, hd1, pow_one]
                intro hdvd
                have h1 : D.p ∣ 1 := by
                  have := Nat.dvd_sub (dvd_refl D.p) hdvd
                  rwa [Nat.sub_sub_self D.hp.one_lt.le] at this
                exact D.hp.not_dvd_one h1)
        -- M2q is NOT a p-group!
        have hnot_p : ¬ IsPGroup D.p M2q := fun hp => solvPrim_not_pGroup_M hnM2q D hp
        -- So |M2q| has another prime factor q ≠ p, hence |M2q| ≥ 2 * p (or ≥ 6 if p = 2)
        have hM2_ge : (D.p = 2 → 6 ≤ Nat.card M2q) ∧ (D.p ≠ 2 → 2 * D.p ≤ Nat.card M2q) := by
          rcases hpdvdM with ⟨k, hk⟩
          have hk_ne_pow : ∀ j : ℕ, k ≠ D.p ^ j := by
            intro j hj
            apply hnot_p
            exact IsPGroup.of_card (n := j + 1) (by rw [hk, hj, pow_succ'])
          have hk_ge2 : 2 ≤ k := by
            by_contra hlt
            have hk0 : k ≠ 0 := fun h0 => by rw [h0, mul_zero] at hk; exact Nat.card_pos.ne' hk
            have hk1 : k = 1 := by omega
            exact hk_ne_pow 0 (by simpa using hk1)
          refine ⟨fun hp2 => ?_, fun hpne2 => by nlinarith⟩
          have hk_ge3 : 3 ≤ k := by
            by_contra hlt
            have hk2 : k = 2 := by omega
            exact hk_ne_pow 1 (by rw [hp2, pow_one]; exact hk2)
          nlinarith
        -- Now D.p^D.d * |M2q| ≤ 100 restricts (D.p, D.d) to (2,2), (2,3), (2,4), (3,2)!
        have hp_le3 : D.p ≤ 3 := by
          by_contra hgt
          have hp5 : 5 ≤ D.p := by
            have := D.hp.two_le
            have : D.p ≠ 4 := fun h4 => absurd (h4 ▸ D.hp) (by decide)
            omega
          have hN25 : 25 ≤ Nat.card D.N := by
            rw [D.hNcard]
            calc 25 = 5 ^ 2 := by decide
            _ ≤ D.p ^ 2 := Nat.pow_le_pow_left hp5 2
            _ ≤ D.p ^ D.d := Nat.pow_le_pow_right D.hp.pos hd_ge2
          have hM10 : 10 ≤ Nat.card M2q := by have := hM2_ge.2 (by omega); omega
          nlinarith
        have hp23 : D.p = 2 ∨ D.p = 3 := by have := D.hp.two_le; omega
        rcases hp23 with hp2 | hp3
        · have hM6 : 6 ≤ Nat.card M2q := hM2_ge.1 hp2
          have hN_le16 : Nat.card D.N ≤ 16 := by nlinarith
          have hd_le4 : D.d ≤ 4 := by
            by_contra hgt
            have : 32 ≤ Nat.card D.N := by
              rw [D.hNcard, hp2]
              calc 32 = 2 ^ 5 := by decide
              _ ≤ 2 ^ D.d := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          interval_cases hd_val : D.d
          · -- (p=2, d=2, |N|=4): M2q acts faithfully on N \ {1} (3 elts), so |M2q| ∣ 6, hence |M2q| = 6!
            have hN4 : Nat.card D.N = 4 := by rw [D.hNcard, hp2, hd_val]; norm_num
            have hle6 : Nat.card M2q ≤ 6 := solvPrim_card_N4_le6 D hN4
            have hM2_6 : Nat.card M2q = 6 := by omega
            have hGq24 : Nat.card Gq = 24 := by rw [hcard_mul, hN4, hM2_6]
            have hM1_6 : Nat.card M1q = 6 := by
              have _ : D.N.Normal := D.hNnorm
              have c1 := card_sup_mul_card_inf M1q D.N
              rw [sup_comm, h1sup, inf_comm, h1inf, Subgroup.card_top, Subgroup.card_bot, mul_one,
                hGq24, hN4] at c1
              omega
            exact complements_conj_card_24 hGq24 hM2_6 hM1_6 hcore2q
          · -- (p=2, d=3, |N|=8): |M2q| ∈ {6, 10, 12} (even, not 8, ≤ 12)
            have hN8 : Nat.card D.N = 8 := by rw [D.hNcard, hp2, hd_val]; norm_num
            have hle12 : Nat.card M2q ≤ 12 := by nlinarith
            have hne8 : Nat.card M2q ≠ 8 := fun h8 => hnot_p (IsPGroup.of_card (n := 3) (by rw [hp2]; exact h8))
            have h2dvd : 2 ∣ Nat.card M2q := hp2 ▸ hpdvdM
            rcases h2dvd with ⟨k, hk⟩
            have : Nat.card M2q = 6 ∨ Nat.card M2q = 10 ∨ Nat.card M2q = 12 := by omega
            rcases this with h6 | h10 | h12
            · exact absurd h6 (hno.1 hN8).1
            · exact absurd h10 (hno.1 hN8).2.1
            · exact absurd h12 (hno.1 hN8).2.2
          · -- (p=2, d=4, |N|=16): |M2q| = 6
            have hN16 : Nat.card D.N = 16 := by rw [D.hNcard, hp2, hd_val]; norm_num
            have h6 : Nat.card M2q = 6 := by nlinarith
            exact absurd h6 (hno.2.2 hN16)
        · -- p = 3: d = 2, |N| = 9, |M2q| ∈ {6} (divisible by 3, ≥ 6, ≠ 9, ≤ 11)
          have hM6 : 6 ≤ Nat.card M2q := by have := hM2_ge.2 (by omega); omega
          have hd2 : D.d = 2 := by
            by_contra hne2
            have : 3 ≤ D.d := by omega
            have : 27 ≤ Nat.card D.N := by
              rw [D.hNcard, hp3]
              calc 27 = 3 ^ 3 := by decide
              _ ≤ 3 ^ D.d := Nat.pow_le_pow_right (by decide) (by omega)
            nlinarith
          have hN9 : Nat.card D.N = 9 := by rw [D.hNcard, hp3, hd2]; norm_num
          have hne9 : Nat.card M2q ≠ 9 := fun h9 => hnot_p (IsPGroup.of_card (n := 2) (by rw [hp3]; exact h9))
          have h3dvd : 3 ∣ Nat.card M2q := hp3 ▸ hpdvdM
          rcases h3dvd with ⟨k, hk⟩
          have hle11 : Nat.card M2q ≤ 11 := by nlinarith
          have h6 : Nat.card M2q = 6 := by omega
          exact absurd h6 (hno.2.1 hN9).1
    obtain ⟨g, hg⟩ := hconj_ex
    have hconj : Hq ≤ M2q.map (MulAut.conj g).toMonoidHom := hg ▸ hHq1
    have hMeq := not_conj_of_doubleCosetCond hHq2 hdoubleq hconj
    exact hne_q (hg.trans hMeq)
  · -- Case 2: K2 < K1, so M1q.normalCore ≠ ⊥, so D.N ≤ M1q, so L := M1q ⊓ M2q is a non-normal coatom of M2q!
    have hK1q_ne : M1q.normalCore ≠ ⊥ := by
      intro hb
      have hK1_le : M1.normalCore.map f ≤ M1q.normalCore := by
        have hN : (M1.normalCore.map f).Normal := M1.normalCore_normal.map f hf
        exact Subgroup.normal_le_normalCore.mpr (Subgroup.map_mono M1.normalCore_le)
      rw [hb] at hK1_le
      have hK1_ker : M1.normalCore ≤ f.ker := by
        intro x hx
        have : f x ∈ (⊥ : Subgroup Gq) := hK1_le ⟨x, hx, rfl⟩
        exact Subgroup.mem_bot.mp this
      rw [QuotientGroup.ker_mk'] at hK1_ker
      exact hKeq (le_antisymm hK1_ker hK2leK1)
    have hN_le_M1 : D.N ≤ M1q :=
      (D.hNmin M1q.normalCore inferInstance hK1q_ne).trans M1q.normalCore_le
    let L : Subgroup Gq := M1q ⊓ M2q
    have hHL : Hq ≤ L := le_inf hHq1 hHq2
    have hL_lt : L < M2q := lt_of_le_of_ne inf_le_right fun heq => by
      have hM2le1 : M2q ≤ M1q := heq ▸ inf_le_left
      exact hne_q (le_antisymm ((isCoatom_iff_ge_of_le.mp hM2q).2 M1q hM1q.ne_top hM2le1) hM2le1)
    have hM1_eq_NL : D.N ⊔ L = M1q := by
      refine le_antisymm (sup_le hN_le_M1 inf_le_left) fun x hx => ?_
      have _ : D.N.Normal := D.hNnorm
      have hmem : x ∈ (D.N : Set Gq) * (M2q : Set Gq) := by
        rw [← Subgroup.normal_mul D.N M2q, D.hNsup]; trivial
      rcases hmem with ⟨n, hn, m, hm, rfl⟩
      have hmM1 : m ∈ M1q := by
        have := M1q.mul_mem (M1q.inv_mem (hN_le_M1 hn)) hx
        simpa [mul_assoc] using this
      exact Subgroup.mul_mem _ ((le_sup_left : D.N ≤ D.N ⊔ L) hn)
        ((le_sup_right : L ≤ D.N ⊔ L) ⟨hmM1, hm⟩)
    -- L is NOT normal in M2q (else M1q = N * L would be normal in N * M2q = Gq!)
    have hL_not_norm : ¬ (L.subgroupOf M2q).Normal := by
      intro hLnorm
      apply hnM1q
      constructor
      intro x hx g
      have _ : D.N.Normal := D.hNnorm
      have hg : g ∈ (D.N : Set Gq) * (M2q : Set Gq) := by
        rw [← Subgroup.normal_mul D.N M2q, D.hNsup]; trivial
      rcases hg with ⟨n, hn, m, hm, rfl⟩
      have hx' : x ∈ (D.N : Set Gq) * (L : Set Gq) := by
        rw [← Subgroup.normal_mul D.N L, hM1_eq_NL]; exact hx
      rcases hx' with ⟨n1, hn1, l, hl, rfl⟩
      have hmlm : m * l * m⁻¹ ∈ L := hLnorm.conj_mem ⟨l, hl.2⟩ hl ⟨m, hm⟩
      have hmn1m : m * n1 * m⁻¹ ∈ D.N := D.hNnorm.conj_mem n1 hn1 m
      have h1 : (n * m) * (n1 * l) * (n * m)⁻¹ =
          n * ((m * n1 * m⁻¹) * (m * l * m⁻¹)) * n⁻¹ := by group
      rw [h1]
      -- Note: n ∈ D.N ≤ M1q, m * n1 * m⁻¹ ∈ D.N ≤ M1q, m * l * m⁻¹ ∈ L ≤ M1q!
      exact M1q.mul_mem (M1q.mul_mem (hN_le_M1 hn)
        (M1q.mul_mem (hN_le_M1 hmn1m) hmlm.1)) (M1q.inv_mem (hN_le_M1 hn))
    -- Therefore M2q is NOT nilpotent (in particular NOT abelian and NOT a p-group!)
    have hM2_not_comm : ¬ (∀ a ∈ M2q, ∀ b ∈ M2q, a * b = b * a) := by
      intro hcomm
      apply hL_not_norm
      constructor
      intro l hl m
      change m.1 * l.1 * m.1⁻¹ ∈ L
      rw [hcomm m.1 m.2 l.1 l.2, mul_inv_cancel_right]
      exact hl
    have hM2_not_prime_pow : ∀ r k : ℕ, r.Prime → Nat.card M2q ≠ r ^ k := by
      intro r k hr hk
      have _ : Fact r.Prime := ⟨hr⟩
      -- If M2q is an r-group, it is nilpotent, so every maximal subgroup (in particular L.subgroupOf M2q) is normal!
      -- Even simpler: prove L.subgroupOf M2q is a coatom of M2q, then nilpotent -> normal!
      have hLcoatom : IsCoatom (L.subgroupOf M2q) := by
        apply isCoatom_iff_ge_of_le.mpr
        refine ⟨fun ht => hL_lt.ne (le_antisymm hL_lt.le fun m hm => by
          have hmem : (⟨m, hm⟩ : M2q) ∈ L.subgroupOf M2q := ht ▸ trivial
          exact hmem), fun K' hK' hle => ?_⟩
        let KG : Subgroup Gq := K'.map M2q.subtype
        have hLleKG : L ≤ KG := fun x hx => ⟨⟨x, hx.2⟩, hle hx, rfl⟩
        have hM1le : M1q ≤ D.N ⊔ KG := hM1_eq_NL ▸ sup_le le_sup_left (hLleKG.trans le_sup_right)
        have hNKG_ne : D.N ⊔ KG ≠ ⊤ := by
          intro htop
          apply hK'
          rw [eq_top_iff]
          intro m _
          have _ : D.N.Normal := D.hNnorm
          have hm : m.1 ∈ (D.N : Set Gq) * (KG : Set Gq) := by
            rw [← Subgroup.normal_mul D.N KG, htop]; trivial
          rcases hm with ⟨n, hn, y, ⟨m', hm', rfl⟩, heq⟩
          have hn1 : n = 1 := by
            have hnM2 : n ∈ M2q := by
              have : n = m.1 * m'.1⁻¹ := eq_mul_inv_of_mul_eq heq
              rw [this]; exact M2q.mul_mem m.2 (M2q.inv_mem m'.2)
            exact Subgroup.mem_bot.mp (D.hNinf ▸ ⟨hn, hnM2⟩)
          subst hn1
          have : m = m' := Subtype.ext (by simpa using heq.symm)
          rwa [this]
        have hleM1 : D.N ⊔ KG ≤ M1q := (isCoatom_iff_ge_of_le.mp hM1q).2 _ hNKG_ne hM1le
        intro m hm
        exact ⟨hleM1 ((le_sup_right : KG ≤ D.N ⊔ KG) ⟨m, hm, rfl⟩), m.2⟩
      -- In a finite r-group M2q, any coatom L' has L' < normalizer L' by p-group fixed points on M2q ⧸ L'!
      let L' : Subgroup M2q := L.subgroupOf M2q
      have hM2p : IsPGroup r M2q := IsPGroup.of_card hk
      have hL'p : IsPGroup r L' := hM2p.to_subgroup L'
      have hmod := hL'p.card_modEq_card_fixedPoints (M2q ⧸ L')
      rw [← Subgroup.index_eq_card] at hmod
      have hidx_gt1 : 1 < L'.index := by
        have hpos : 0 < L'.index := Nat.card_pos
        by_contra hle
        have hi1 : L'.index = 1 := by omega
        exact hLcoatom.ne_top (Subgroup.index_eq_one.mp hi1)
      have hidx_dvd : L'.index ∣ r ^ k := hk ▸ Subgroup.index_dvd_card L'
      have hr_dvd_idx : r ∣ L'.index := by
        obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hidx_gt1)
        have hqr : q = r := (hr.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow (hqdvd.trans hidx_dvd))).resolve_left hq.ne_one
        exact hqr ▸ hqdvd
      have hfix_ge2 : 2 ≤ Nat.card (MulAction.fixedPoints L' (M2q ⧸ L')) := by
        have hpos : 0 < Nat.card (MulAction.fixedPoints L' (M2q ⧸ L')) := by
          have _ : Nonempty (MulAction.fixedPoints L' (M2q ⧸ L')) :=
            ⟨⟨QuotientGroup.mk 1, fun l => by
              change (l : M2q) • (QuotientGroup.mk 1 : M2q ⧸ L') = QuotientGroup.mk 1
              rw [fixed_coset_iff]; simp [l.2]⟩⟩
          exact Nat.card_pos
        have h0 : L'.index % r = 0 := Nat.mod_eq_zero_of_dvd hr_dvd_idx
        change L'.index % r = Nat.card (MulAction.fixedPoints L' (M2q ⧸ L')) % r at hmod
        have h0' : Nat.card (MulAction.fixedPoints L' (M2q ⧸ L')) % r = 0 := by omega
        have hrdvd : r ∣ Nat.card (MulAction.fixedPoints L' (M2q ⧸ L')) := Nat.dvd_of_mod_eq_zero h0'
        have hr2 : 2 ≤ r := hr.two_le
        have hle := Nat.le_of_dvd hpos hrdvd
        omega
      have _ : Nontrivial (MulAction.fixedPoints L' (M2q ⧸ L')) :=
        Finite.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨⟨q, hqfix⟩, hqne⟩ := exists_ne (⟨QuotientGroup.mk 1, fun l => by
        change (l : M2q) • (QuotientGroup.mk 1 : M2q ⧸ L') = QuotientGroup.mk 1
        rw [fixed_coset_iff]; simp [l.2]⟩ : MulAction.fixedPoints L' (M2q ⧸ L'))
      obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective q
      have hm_not : m ∉ L' := by
        intro hmL
        apply hqne; ext
        rw [QuotientGroup.eq]
        simpa using L'.inv_mem hmL
      have hm_norm : m ∈ Subgroup.normalizer L' := by
        have hle_conj : L' ≤ L'.map (MulAut.conj m).toMonoidHom := by
          intro l hl
          have hfix_l : (⟨l, hl⟩ : L') • (QuotientGroup.mk m : M2q ⧸ L') = QuotientGroup.mk m :=
            hqfix ⟨l, hl⟩
          have hmem : m⁻¹ * l * m ∈ L' := (fixed_coset_iff L' l m).mp hfix_l
          exact ⟨m⁻¹ * l * m, hmem, by change m * (m⁻¹ * l * m) * m⁻¹ = l; group⟩
        have hcard_conj : Nat.card (L'.map (MulAut.conj m).toMonoidHom : Subgroup M2q) = Nat.card L' :=
          Nat.card_congr (Subgroup.equivMapOfInjective L' (MulAut.conj m).toMonoidHom
            (MulAut.conj m).injective).symm.toEquiv
        have heq_conj : L'.map (MulAut.conj m).toMonoidHom = L' :=
          (subgroup_eq_of_le_of_card_ge hle_conj hcard_conj.le).symm
        intro x
        constructor
        · intro hx
          have : m * x * m⁻¹ ∈ L'.map (MulAut.conj m).toMonoidHom := ⟨x, hx, rfl⟩
          rwa [heq_conj] at this
        · intro hx
          rw [← heq_conj] at hx
          rcases hx with ⟨y, hy, hyx⟩
          have : y = x := by
            have h1 : m * y * m⁻¹ = m * x * m⁻¹ := hyx
            calc y = m⁻¹ * (m * y * m⁻¹) * m := by group
            _ = m⁻¹ * (m * x * m⁻¹) * m := by rw [h1]
            _ = x := by group
          rwa [← this]
      have hlt_norm : L' < Subgroup.normalizer L' :=
        lt_of_le_of_ne Subgroup.le_normalizer fun heq => hm_not (heq ▸ hm_norm)
      have htop_norm : Subgroup.normalizer L' = ⊤ := hLcoatom.2 _ hlt_norm
      apply hL_not_norm
      constructor
      intro x hx g
      have hg : g ∈ Subgroup.normalizer L' := htop_norm ▸ trivial
      exact (hg x).mp hx
    -- Hence |M2q| ≥ 6 (since 1, 2, 3, 4, 5 are all prime powers!)
    have hM2_ge6 : 6 ≤ Nat.card M2q := by
      by_contra hlt
      interval_cases Nat.card M2q
      · exact hM2_not_prime_pow 2 1 Nat.prime_two (by decide)
      · exact hM2_not_prime_pow 3 1 Nat.prime_three (by decide)
      · exact hM2_not_prime_pow 2 2 Nat.prime_two (by decide)
      · exact hM2_not_prime_pow 5 1 (by decide) (by decide)
    -- And D.d ≥ 2 (since D.d = 1 -> M2q abelian!)
    have hd_ge2 : 2 ≤ D.d := by
      by_contra hlt
      exact hM2_not_comm (solvPrim_d_eq_one_comm D (by have := D.hd; omega))
    -- Since |N| * |M2q| ≤ 100 and |M2q| ≥ 6, |N| ≤ 16, so |N| ∈ {4, 8, 9, 16}!
    have hN_le16 : Nat.card D.N ≤ 16 := by nlinarith
    have hN_cases : Nat.card D.N = 4 ∨ Nat.card D.N = 8 ∨ Nat.card D.N = 9 ∨ Nat.card D.N = 16 := by
      have hp_le4 : D.p ≤ 4 := by
        by_contra hgt
        have : 25 ≤ Nat.card D.N := by
          rw [D.hNcard]
          calc 25 = 5 ^ 2 := by decide
          _ ≤ D.p ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ D.p ^ D.d := Nat.pow_le_pow_right D.hp.pos hd_ge2
        omega
      have hp23 : D.p = 2 ∨ D.p = 3 := by
        have := D.hp.two_le; have : D.p ≠ 4 := fun h4 => absurd (h4 ▸ D.hp) (by decide); omega
      rcases hp23 with hp2 | hp3
      · have hd4 : D.d ≤ 4 := by
          by_contra hgt
          have : 32 ≤ Nat.card D.N := by
            rw [D.hNcard, hp2]
            calc 32 = 2 ^ 5 := by decide
            _ ≤ 2 ^ D.d := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        interval_cases hd_val : D.d
        · left; rw [D.hNcard, hp2, hd_val]; norm_num
        · right; left; rw [D.hNcard, hp2, hd_val]; norm_num
        · right; right; right; rw [D.hNcard, hp2, hd_val]; norm_num
      · have hd2 : D.d = 2 := by
          by_contra hne2
          have : 3 ≤ D.d := by omega
          have : 27 ≤ Nat.card D.N := by
            rw [D.hNcard, hp3]
            calc 27 = 3 ^ 3 := by decide
            _ ≤ 3 ^ D.d := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        right; right; left; rw [D.hNcard, hp3, hd2]; norm_num
    rcases hN_cases with hN4 | hN8 | hN9 | hN16
    · -- |N| = 4: |M2q| = 6
      have hle6 : Nat.card M2q ≤ 6 := solvPrim_card_N4_le6 D hN4
      have hM6 : Nat.card M2q = 6 := by omega
      -- Show 3 ≤ |Hq| (since Hq has same orbits as M2q on N \ {1}, which has size 3 and no fixed points!)
      have hHq_ge3 : 3 ≤ Nat.card Hq := by
        have _ : D.N.Normal := D.hNnorm
        have hex_n : ∃ n ∈ D.N, n ≠ 1 := by
          by_contra hall; push Not at hall; apply D.hNne; ext x
          simp only [Subgroup.mem_bot]; exact ⟨fun hx => hall x hx, fun hx => hx ▸ D.N.one_mem⟩
        obtain ⟨n, hn, hn1⟩ := hex_n
        -- Orbit of n under M2q has size 3! (Wait: let's show every n' ∈ D.N \ {1} is in the M2q-orbit of n!)
        -- Even simpler: |C_{M2q}(n)| divides 6, ≠ 6 (else {1, n} is M2q-invariant of order 2!), and if |C_{M2q}(n)| = 3 then orbit size is 2, leaving a fixed point in N \ {1}!
        -- Since Hq has the SAME orbit as M2q on n, |M2q-orbit(n)| ≤ |Hq|, and |M2q-orbit(n)| = 3!
        let _ : Fintype Gq := Fintype.ofFinite Gq
        let _ : Fintype D.N := Fintype.ofFinite D.N
        let _ : Fintype M2q := Fintype.ofFinite M2q
        let orb : Finset Gq := Finset.univ.image (fun m : M2q => m.1 * n * m.1⁻¹)
        have horb_sub : orb ⊆ (Finset.univ.filter (· ∈ D.N)).erase 1 := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun h1 => hn1 (by
            calc n = m.1⁻¹ * (m.1 * n * m.1⁻¹) * m.1 := by group
            _ = m.1⁻¹ * 1 * m.1 := by rw [h1]
            _ = 1 := by group), D.hNnorm.conj_mem n hn m.1⟩
        have horb_le_Hq : orb.card ≤ Nat.card Hq := by
          let _ : Fintype Hq := Fintype.ofFinite Hq
          have hsub : orb ⊆ Finset.univ.image (fun h : Hq => h.1 * n * h.1⁻¹) := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
            obtain ⟨h, hh, heq⟩ := doubleCosetCond_same_orbits D.hNinf hHq2 hdoubleq hn m.2
            exact Finset.mem_image.mpr ⟨⟨h, hh⟩, Finset.mem_univ _, heq.symm⟩
          calc
            orb.card ≤ (Finset.univ.image (fun h : Hq => h.1 * n * h.1⁻¹)).card := Finset.card_le_card hsub
            _ ≤ (Finset.univ : Finset Hq).card := Finset.card_image_le
            _ = Nat.card Hq := by rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
        have horb_eq3 : orb.card = 3 := by
          -- If orb.card < 3, since orb.card ∈ {1, 2}, wait:
          -- If orb.card = 1: {1, n} is M2q-invariant of size 2 < 4!
          -- If orb.card = 2: the unique element y ∈ (N \ {1}) \ orb is fixed by M2q, so {1, y} is M2q-invariant of size 2 < 4!
          have hc3 : ((Finset.univ.filter (· ∈ D.N)).erase 1).card = 3 := by
            rw [Finset.card_erase_of_mem (by simp),
              show (Finset.univ.filter (· ∈ D.N)).card = Nat.card D.N by
                rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype], hN4]
          have horb_le3 : orb.card ≤ 3 := hc3 ▸ Finset.card_le_card horb_sub
          have horb_pos : 0 < orb.card := Finset.card_pos.mpr ⟨n, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩⟩
          by_contra hne3
          have hex_fix : ∃ y ∈ D.N, y ≠ 1 ∧ ∀ m ∈ M2q, m * y * m⁻¹ = y := by
            have horb_lt3 : orb.card ≤ 2 := by omega
            interval_cases hc : orb.card
            · refine ⟨n, hn, hn1, fun m hm => ?_⟩
              have hn_in : n ∈ orb := Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩
              have hm_in : m * n * m⁻¹ ∈ orb := Finset.mem_image.mpr ⟨⟨m, hm⟩, Finset.mem_univ _, rfl⟩
              exact Finset.card_le_one_iff.mp (by omega : orb.card ≤ 1) hm_in hn_in
            · have hsdiff : (((Finset.univ.filter (· ∈ D.N)).erase 1) \ orb).card = 1 := by
                rw [Finset.card_sdiff, Finset.inter_eq_left.mpr horb_sub, hc3, hc]
              obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hsdiff
              have hy_in : y ∈ ((Finset.univ.filter (· ∈ D.N)).erase 1) \ orb := by rw [hy]; simp
              rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter] at hy_in
              refine ⟨y, hy_in.1.2.2, hy_in.1.1, fun m hm => ?_⟩
              have hmy_in : m * y * m⁻¹ ∈ ((Finset.univ.filter (· ∈ D.N)).erase 1) \ orb := by
                rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter]
                refine ⟨⟨fun h1 => hy_in.1.1 (by
                  calc y = m⁻¹ * (m * y * m⁻¹) * m := by group
                  _ = m⁻¹ * 1 * m := by rw [h1]
                  _ = 1 := by group), Finset.mem_univ _, D.hNnorm.conj_mem y hy_in.1.2.2 m⟩, ?_⟩
                intro hmem
                rcases Finset.mem_image.mp hmem with ⟨m', _, hm'⟩
                apply hy_in.2
                exact Finset.mem_image.mpr ⟨⟨m⁻¹ * m'.1, M2q.mul_mem (M2q.inv_mem hm) m'.2⟩,
                  Finset.mem_univ _, by
                    calc
                      (m⁻¹ * m'.1) * n * (m⁻¹ * m'.1)⁻¹ = m⁻¹ * (m'.1 * n * m'.1⁻¹) * m := by group
                      _ = m⁻¹ * (m * y * m⁻¹) * m := by rw [hm']
                      _ = y := by group⟩
              rw [hy, Finset.mem_singleton] at hmy_in
              exact hmy_in
          obtain ⟨y, hyN, hy1, hyfix⟩ := hex_fix
          let W : Subgroup Gq := Subgroup.zpowers y
          have hWN : W ≤ D.N := Subgroup.zpowers_le.mpr hyN
          have hWne : W ≠ ⊥ := fun hb => hy1 (Subgroup.mem_bot.mp (hb ▸ Subgroup.mem_zpowers y))
          have hWinv : ∀ m ∈ M2q, ∀ w ∈ W, m * w * m⁻¹ ∈ W := by
            intro m hm w hw
            obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
            have : m * y ^ z * m⁻¹ = y ^ z := by
              rw [← conj_zpow, hyfix m hm]
            rw [this]
            exact Subgroup.mem_zpowers_iff.mpr ⟨z, rfl⟩
          have hWN_eq : W = D.N := (D.hMirred W hWN hWinv).resolve_left hWne
          have hWcard : Nat.card W ≤ 2 := by
            rw [Nat.card_zpowers]
            have hDp2 : D.p = 2 := by
              have h4 : D.p ^ D.d = 2 ^ 2 := D.hNcard.symm.trans hN4
              have hdvd : D.p ∣ 2 ^ 2 := h4 ▸ dvd_pow_self D.p (by omega)
              exact (Nat.prime_two.eq_one_or_self_of_dvd D.p (D.hp.dvd_of_dvd_pow hdvd)).resolve_left D.hp.ne_one
            have hy2 : y ^ 2 = 1 := hDp2 ▸ D.hNexp y hyN
            exact Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hy2)
          rw [hWN_eq, hN4] at hWcard
          omega
        omega
      have hLcard_dvd : Nat.card L ∣ 6 := hM6 ▸ Subgroup.card_dvd_of_le hL_lt.le
      have hL_ge3 : 3 ≤ Nat.card L := by
        have h1 : Nat.card Hq ≤ Nat.card L := Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hHL)
        omega
      have hL_lt6 : Nat.card L < 6 := by
        by_contra hge
        exact hL_lt.ne (subgroup_eq_of_le_of_card_ge hL_lt.le (by rw [hM6]; omega))
      have hL3 : Nat.card L = 3 := by
        rcases hLcard_dvd with ⟨k, hk⟩
        have : k = 2 := by nlinarith
        nlinarith
      have hLidx2 : (L.subgroupOf M2q).index = 2 := by
        have hmul := Subgroup.index_mul_card (L.subgroupOf M2q)
        have hc : Nat.card (L.subgroupOf M2q) = Nat.card L :=
          Nat.card_congr
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun x => ⟨⟨x.1, hL_lt.le x.2⟩, x.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [hc, hL3, hM6] at hmul
        omega
      exact hL_not_norm (Subgroup.normal_of_index_eq_two hLidx2)
    · -- |N| = 8: |M2q| ∈ [6, 12] and not a prime power -> |M2q| ∈ {6, 10, 12}
      have hle12 : Nat.card M2q ≤ 12 := by nlinarith
      interval_cases Nat.card M2q
      · exact (hno.1 hN8).1 rfl
      · exact hM2_not_prime_pow 7 1 (by decide) (by decide)
      · exact hM2_not_prime_pow 2 3 Nat.prime_two (by decide)
      · exact hM2_not_prime_pow 3 2 Nat.prime_three (by decide)
      · exact (hno.1 hN8).2.1 rfl
      · exact hM2_not_prime_pow 11 1 (by decide) (by decide)
      · exact (hno.1 hN8).2.2 rfl
    · -- |N| = 9: |M2q| ∈ [6, 11] and not a prime power -> |M2q| ∈ {6, 10}
      have hle11 : Nat.card M2q ≤ 11 := by nlinarith
      interval_cases Nat.card M2q
      · exact (hno.2.1 hN9).1 rfl
      · exact hM2_not_prime_pow 7 1 (by decide) (by decide)
      · exact hM2_not_prime_pow 2 3 Nat.prime_two (by decide)
      · exact hM2_not_prime_pow 3 2 Nat.prime_three (by decide)
      · exact (hno.2.1 hN9).2 rfl
      · exact hM2_not_prime_pow 11 1 (by decide) (by decide)
    · -- |N| = 16: |M2q| = 6
      have hM6 : Nat.card M2q = 6 := by nlinarith
      exact absurd hM6 (hno.2.2 hN16)


/-! ### Section 5: Core-index ≤ 33, Non-Abelian Classification, and Abelian Finale -/

lemma comm_of_card_le_five {X : Type*} [Group X] [Finite X] (hcard : Nat.card X ≤ 5) :
    ∀ a b : X, a * b = b * a := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  have hcyc : ∀ (p : ℕ), Nat.card X = p → (p ≤ 1 ∨ p.Prime) → ∀ a b : X, a * b = b * a := by
    intro p hp hpr a b
    rcases hpr with hle1 | hprime
    · have _ : Subsingleton X := Finite.card_le_one_iff_subsingleton.mp (by omega)
      exact Subsingleton.elim _ _
    · have _ : Fact p.Prime := ⟨hprime⟩
      obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card p (G := X) (by rw [← Nat.card_eq_fintype_card, hp])
      have htop : Subgroup.zpowers g = ⊤ :=
        subgroup_eq_of_le_of_card_ge le_top (by rw [Subgroup.card_top, Nat.card_zpowers, hg, hp])
      obtain ⟨ka, hka⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ trivial : a ∈ Subgroup.zpowers g)
      obtain ⟨kb, hkb⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ trivial : b ∈ Subgroup.zpowers g)
      rw [← hka, ← hkb, ← zpow_add, ← zpow_add, add_comm]
  have hpos : 0 < Nat.card X := Nat.card_pos
  interval_cases hc : Nat.card X
  · exact hcyc 1 rfl (Or.inl le_rfl)
  · exact hcyc 2 rfl (Or.inr Nat.prime_two)
  · exact hcyc 3 rfl (Or.inr Nat.prime_three)
  · -- |X| = 4: either exists element of order 4 (cyclic), or every x has x^2 = 1 (hence abelian!)
    by_cases hex4 : ∃ g : X, orderOf g = 4
    · obtain ⟨g, hg⟩ := hex4
      have htop : Subgroup.zpowers g = ⊤ :=
        subgroup_eq_of_le_of_card_ge le_top (by rw [Subgroup.card_top, Nat.card_zpowers, hg, hc])
      intro a b
      obtain ⟨ka, hka⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ trivial : a ∈ Subgroup.zpowers g)
      obtain ⟨kb, hkb⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ trivial : b ∈ Subgroup.zpowers g)
      rw [← hka, ← hkb, ← zpow_add, ← zpow_add, add_comm]
    · push Not at hex4
      have hsq : ∀ x : X, x * x = 1 := by
        intro x
        have hdvd : orderOf x ∣ 4 := by
          rw [← hc, Nat.card_eq_fintype_card]; exact orderOf_dvd_card
        have hle4 : orderOf x ≤ 4 := Nat.le_of_dvd (by decide) hdvd
        have hpos_o : 0 < orderOf x := orderOf_pos x
        have hne4 := hex4 x
        have h12 : orderOf x = 1 ∨ orderOf x = 2 := by
          interval_cases h : orderOf x <;> omega
        rcases h12 with h1 | h2
        · have hx1 : x = 1 := orderOf_eq_one_iff.mp h1
          simp [hx1]
        · have : x ^ 2 = 1 := h2 ▸ pow_orderOf_eq_one x
          simpa [pow_two] using this
      intro a b
      have hinv : ∀ x : X, x⁻¹ = x := fun x => (eq_inv_of_mul_eq_one_left (hsq x)).symm
      calc
        a * b = (a * b)⁻¹ := (hinv (a * b)).symm
        _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
        _ = b * a := by rw [hinv b, hinv a]
  · exact hcyc 5 rfl (Or.inr (by decide))

lemma not_normal_card_2_of_noncomm_card_6 {X : Type*} [Group X] [Finite X]
    (hcard : Nat.card X = 6) (hnc : ¬ ∀ a b : X, a * b = b * a)
    (Z : Subgroup X) [Z.Normal] (hZ2 : Nat.card Z = 2) : False := by
  classical
  -- Z has order 2 and is normal, so Z ≤ center X!
  have hZcent : ∀ z ∈ Z, ∀ g : X, g * z = z * g := by
    intro z hz g
    by_cases hz1 : z = 1
    · subst hz1; simp
    · have hconj_mem : g * z * g⁻¹ ∈ Z := ‹Z.Normal›.conj_mem z hz g
      have hconj_ne1 : g * z * g⁻¹ ≠ 1 := fun h1 => hz1 (by
        calc z = g⁻¹ * (g * z * g⁻¹) * g := by group
        _ = g⁻¹ * 1 * g := by rw [h1]
        _ = 1 := by group)
      -- Z has only 2 elements, 1 and z, so g * z * g⁻¹ = z!
      let _ : Fintype Z := Fintype.ofFinite Z
      have hc1 : ((Finset.univ : Finset Z).erase 1).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          ← Nat.card_eq_fintype_card, hZ2]
      have heq_sub : (⟨g * z * g⁻¹, hconj_mem⟩ : Z) = ⟨z, hz⟩ :=
        Finset.card_le_one_iff.mp hc1.le
          (Finset.mem_erase.mpr ⟨fun h => hconj_ne1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
          (Finset.mem_erase.mpr ⟨fun h => hz1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
      have heq : g * z * g⁻¹ = z := congrArg Subtype.val heq_sub
      calc g * z = (g * z * g⁻¹) * g := by group
      _ = z * g := by rw [heq]
  -- X ⧸ Z has order 3 (prime!), hence cyclic: pick g0 generating X ⧸ Z!
  have hQ3 : Nat.card (X ⧸ Z) = 3 := by
    have h := Subgroup.index_mul_card Z
    rw [Subgroup.index_eq_card, hZ2, hcard] at h; omega
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : Fintype (X ⧸ Z) := Fintype.ofFinite (X ⧸ Z)
  obtain ⟨q0, hq0⟩ := exists_prime_orderOf_dvd_card 3 (G := X ⧸ Z)
    (by rw [← Nat.card_eq_fintype_card, hQ3])
  obtain ⟨g0, rfl⟩ := QuotientGroup.mk_surjective q0
  have htop : Subgroup.zpowers (QuotientGroup.mk g0 : X ⧸ Z) = ⊤ :=
    subgroup_eq_of_le_of_card_ge le_top (by rw [Subgroup.card_top, Nat.card_zpowers, hq0, hQ3])
  have hrep : ∀ x : X, ∃ (k : ℤ) (z : X), z ∈ Z ∧ x = g0 ^ k * z := by
    intro x
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
      (htop ▸ trivial : (QuotientGroup.mk x : X ⧸ Z) ∈ Subgroup.zpowers (QuotientGroup.mk g0))
    have hq_eq : (QuotientGroup.mk (g0 ^ k) : X ⧸ Z) = QuotientGroup.mk x := by simpa using hk
    rw [QuotientGroup.eq] at hq_eq
    exact ⟨k, (g0 ^ k)⁻¹ * x, hq_eq, by group⟩
  apply hnc
  intro a b
  obtain ⟨ka, za, hza, rfl⟩ := hrep a
  obtain ⟨kb, zb, hzb, rfl⟩ := hrep b
  have h1 : g0 ^ ka * za * (g0 ^ kb * zb) = (g0 ^ ka * g0 ^ kb) * (za * zb) := by
    calc
      g0 ^ ka * za * (g0 ^ kb * zb) = g0 ^ ka * (za * g0 ^ kb) * zb := by group
      _ = g0 ^ ka * (g0 ^ kb * za) * zb := by rw [(hZcent za hza (g0 ^ kb)).symm]
      _ = (g0 ^ ka * g0 ^ kb) * (za * zb) := by group
  have h2 : g0 ^ kb * zb * (g0 ^ ka * za) = (g0 ^ kb * g0 ^ ka) * (zb * za) := by
    calc
      g0 ^ kb * zb * (g0 ^ ka * za) = g0 ^ kb * (zb * g0 ^ ka) * za := by group
      _ = g0 ^ kb * (g0 ^ ka * zb) * za := by rw [(hZcent zb hzb (g0 ^ ka)).symm]
      _ = (g0 ^ kb * g0 ^ ka) * (zb * za) := by group
  rw [h1, h2, ← zpow_add, ← zpow_add, add_comm ka kb, hZcent za hza zb]

structure CoatomLiftData {G : Type} [Group G] (M : Subgroup G) where
  N : Subgroup G
  D : SolvPrimData (M.map (QuotientGroup.mk' M.normalCore))
  hNdef : N = D.N.comap (QuotientGroup.mk' M.normalCore)
  hNnorm : N.Normal
  hKN : M.normalCore ≤ N
  hNM_inf : N ⊓ M = M.normalCore
  hNM_sup : N ⊔ M = ⊤
  hN_comm_mod : ∀ a ∈ N, ∀ b ∈ N, a * b * a⁻¹ * b⁻¹ ∈ M.normalCore
  hN_min : ∀ L : Subgroup G, L.Normal → ¬ L ≤ M.normalCore → N ≤ L ⊔ M.normalCore
  hq_eq : Nat.card D.N = M.index
  hm_eq : Nat.card (M.map (QuotientGroup.mk' M.normalCore)) = N.index
  hKidx : M.normalCore.index = M.index * N.index
  hM_ge3 : 3 ≤ M.index
  hN_ge2 : 2 ≤ N.index

lemma exists_coatomLiftData {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    {M : Subgroup G} (hM : IsCoatom M) (hnM : ¬ M.Normal) :
    Nonempty (CoatomLiftData M) := by
  let K := M.normalCore
  let f := QuotientGroup.mk' K
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective K
  have hKM : K ≤ M := M.normalCore_le
  let Mq := M.map f
  have hback : Mq.comap f = M := by
    change (M.map (QuotientGroup.mk' K)).comap (QuotientGroup.mk' K) = M
    rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr hKM]
  have hMq : IsCoatom Mq := coatom_map_quotient hKM hM
  have hnMq : ¬ Mq.Normal := fun hn => hnM (hback ▸ (inferInstance : (Mq.comap f).Normal))
  have hcoreq : Mq.normalCore = ⊥ := by
    have hle : Mq.normalCore.comap f ≤ M := (Subgroup.comap_mono Mq.normalCore_le).trans_eq hback
    have hleK : Mq.normalCore.comap f ≤ K := Subgroup.normal_le_normalCore.mpr hle
    have heq : Mq.normalCore.comap f = f.ker := by
      change Mq.normalCore.comap (QuotientGroup.mk' K) = (QuotientGroup.mk' K).ker
      rw [QuotientGroup.ker_mk']
      exact le_antisymm hleK (QuotientGroup.le_comap_mk' K Mq.normalCore)
    exact (Subgroup.comap_eq_ker_of_surjective hf).mp heq
  obtain ⟨D⟩ := exists_solvPrimData hMq hcoreq hnMq
  let N : Subgroup G := D.N.comap f
  have _ : D.N.Normal := D.hNnorm
  have hNnorm : N.Normal := inferInstance
  have hKN : K ≤ N := QuotientGroup.le_comap_mk' K D.N
  have hNmap : N.map f = D.N := Subgroup.map_comap_eq_self_of_surjective hf D.N
  have hNM_inf : N ⊓ M = K := by
    have h1 : (N ⊓ M).map f ≤ D.N ⊓ Mq := le_inf (hNmap ▸ Subgroup.map_mono inf_le_left)
      (Subgroup.map_mono inf_le_right)
    rw [D.hNinf] at h1
    refine le_antisymm (fun x hx => ?_) (le_inf hKN hKM)
    have : f x ∈ (⊥ : Subgroup (G ⧸ K)) := h1 ⟨x, hx, rfl⟩
    exact (QuotientGroup.eq_one_iff x).mp (Subgroup.mem_bot.mp this)
  have hNM_sup : N ⊔ M = ⊤ := by
    have h1 : (N ⊔ M).map f = ⊤ := by
      rw [Subgroup.map_sup, hNmap, D.hNsup]
    have h2 := congrArg (Subgroup.comap f) h1
    rw [Subgroup.comap_top] at h2
    change ((N ⊔ M).map (QuotientGroup.mk' K)).comap (QuotientGroup.mk' K) = ⊤ at h2
    rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr (hKM.trans le_sup_right)] at h2
    exact h2
  have hN_comm_mod : ∀ a ∈ N, ∀ b ∈ N, a * b * a⁻¹ * b⁻¹ ∈ K := by
    intro a ha b hb
    have h1 : f a * f b = f b * f a := D.hNcomm (f a) ha (f b) hb
    have h2 : f (a * b * a⁻¹ * b⁻¹) = 1 := by
      calc
        f (a * b * a⁻¹ * b⁻¹) = (f a * f b) * (f a)⁻¹ * (f b)⁻¹ := by simp [map_mul, map_inv]
        _ = (f b * f a) * (f a)⁻¹ * (f b)⁻¹ := by rw [h1]
        _ = 1 := by group
    exact (QuotientGroup.eq_one_iff _).mp h2
  have hN_min : ∀ L : Subgroup G, L.Normal → ¬ L ≤ K → N ≤ L ⊔ K := by
    intro L hLnorm hLnot
    have hLq_norm : (L.map f).Normal := hLnorm.map f hf
    have hLq_ne : L.map f ≠ ⊥ := by
      intro hb
      apply hLnot
      intro x hx
      have : f x ∈ (⊥ : Subgroup (G ⧸ K)) := hb ▸ ⟨x, hx, rfl⟩
      exact (QuotientGroup.eq_one_iff x).mp (Subgroup.mem_bot.mp this)
    have hle : D.N ≤ L.map f := D.hNmin (L.map f) hLq_norm hLq_ne
    have hcomap := Subgroup.comap_mono (f := f) hle
    change N ≤ (L.map (QuotientGroup.mk' K)).comap (QuotientGroup.mk' K) at hcomap
    rwa [QuotientGroup.comap_map_mk', sup_comm] at hcomap
  have hMidx_eq : Mq.index = M.index := by
    have h := Subgroup.index_comap_of_surjective Mq hf
    rw [hback] at h
    exact h.symm
  have hq_eq : Nat.card D.N = M.index := by
    rw [← hMidx_eq, solvPrim_index_eq D]
  have hNidx_eq : D.N.index = N.index :=
    (Subgroup.index_comap_of_surjective D.N hf).symm
  have hm_eq : Nat.card Mq = N.index := by
    rw [← hNidx_eq]
    have h1 := Subgroup.index_mul_card D.N
    have h2 := solvPrim_card_mul D
    exact Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := D.N)) (by linarith)
  have hKidx : K.index = M.index * N.index := by
    rw [Subgroup.index_eq_card, solvPrim_card_mul D, hq_eq, hm_eq]
  have hM_ge3 : 3 ≤ M.index := hq_eq ▸ solvPrim_N_ge3 hnMq D
  have hN_ge2 : 2 ≤ N.index := hm_eq ▸ solvPrim_M_ge2 hnMq
  exact ⟨⟨N, D, rfl, hNnorm, hKN, hNM_inf, hNM_sup, hN_comm_mod, hN_min,
    hq_eq, hm_eq, hKidx, hM_ge3, hN_ge2⟩⟩

lemma liftData_comm_imp_H {G : Type} [Group G] [Finite G] {H M : Subgroup G}
    (L : CoatomLiftData M) (hHM : H ≤ M) (hdouble : DoubleCosetCond H)
    (hcomm : ∀ a ∈ M, ∀ b ∈ M, a * b * a⁻¹ * b⁻¹ ∈ M.normalCore) :
    H ⊔ M.normalCore = M := by
  let K := M.normalCore
  let f := QuotientGroup.mk' K
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective K
  have hMcomm : ∀ a ∈ M.map f, ∀ b ∈ M.map f, a * b = b * a := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have h1 : f (a * b * a⁻¹ * b⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr (hcomm a ha b hb)
    simp only [map_mul, map_inv] at h1
    calc f a * f b = (f a * f b * (f a)⁻¹ * (f b)⁻¹) * (f b * f a) := by group
    _ = 1 * (f b * f a) := by rw [h1]
    _ = f b * f a := one_mul _
  have hHq_eq : H.map f = M.map f :=
    solvPrim_abelian_H_eq_M L.D (Subgroup.map_mono hHM) (doubleCosetCond_map f hf hdouble) hMcomm
  have hcomap := congrArg (Subgroup.comap f) hHq_eq
  change (H.map (QuotientGroup.mk' K)).comap (QuotientGroup.mk' K) =
      (M.map (QuotientGroup.mk' K)).comap (QuotientGroup.mk' K) at hcomap
  rw [QuotientGroup.comap_map_mk', QuotientGroup.comap_map_mk',
    sup_eq_right.mpr M.normalCore_le, sup_comm] at hcomap
  exact hcomap

lemma liftData_comm_free {G : Type} [Group G] [Finite G] {M : Subgroup G}
    (L : CoatomLiftData M)
    (hcomm : ∀ a ∈ M, ∀ b ∈ M, a * b * a⁻¹ * b⁻¹ ∈ M.normalCore)
    {a : G} (haN : a ∈ L.N) (haK : a ∉ M.normalCore)
    {z : G} (hzM : z ∈ M) (hfix : z⁻¹ * a⁻¹ * z * a ∈ M.normalCore) :
    z ∈ M.normalCore := by
  let K := M.normalCore
  let f := QuotientGroup.mk' K
  have hMcomm : ∀ x ∈ M.map f, ∀ y ∈ M.map f, x * y = y * x := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have h1 : f (x * y * x⁻¹ * y⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr (hcomm x hx y hy)
    simp only [map_mul, map_inv] at h1
    calc f x * f y = (f x * f y * (f x)⁻¹ * (f y)⁻¹) * (f y * f x) := by group
    _ = 1 * (f y * f x) := by rw [h1]
    _ = f y * f x := one_mul _
  have hfa_N : f a ∈ L.D.N := by rw [L.hNdef] at haN; exact haN
  have hfa_ne1 : f a ≠ 1 := fun h => haK ((QuotientGroup.eq_one_iff a).mp h)
  have hfz_M : f z ∈ M.map f := Subgroup.mem_map_of_mem f hzM
  have hfz_fix : f z * f a * (f z)⁻¹ = f a := by
    have h1 : f (z⁻¹ * a⁻¹ * z * a) = 1 := (QuotientGroup.eq_one_iff _).mpr hfix
    simp only [map_mul, map_inv] at h1
    have h2 : f z * f a = f a * f z := by
      calc
        f z * f a = (f a * f z) * ((f z)⁻¹ * (f a)⁻¹ * f z * f a) := by group
        _ = (f a * f z) * 1 := by rw [h1]
        _ = f a * f z := mul_one _
    rw [h2]; group
  have hfz1 : f z = 1 := solvPrim_abelian_free L.D hMcomm hfa_N hfa_ne1 hfz_M hfz_fix
  exact (QuotientGroup.eq_one_iff z).mp hfz1

lemma liftData_comm_G_mod_N {G : Type} [Group G] [Finite G] {M : Subgroup G}
    (L : CoatomLiftData M)
    (hcomm : ∀ a ∈ M, ∀ b ∈ M, a * b * a⁻¹ * b⁻¹ ∈ M.normalCore)
    (a b : G) : a * b * a⁻¹ * b⁻¹ ∈ L.N := by
  have _ : L.N.Normal := L.hNnorm
  have ha : a ∈ (L.N : Set G) * (M : Set G) := by
    rw [← Subgroup.normal_mul L.N M, L.hNM_sup]; trivial
  have hb : b ∈ (L.N : Set G) * (M : Set G) := by
    rw [← Subgroup.normal_mul L.N M, L.hNM_sup]; trivial
  rcases ha with ⟨na, hna, ma, hma, rfl⟩
  rcases hb with ⟨nb, hnb, mb, hmb, rfl⟩
  let g := QuotientGroup.mk' L.N
  have hna1 : g na = 1 := (QuotientGroup.eq_one_iff na).mpr hna
  have hnb1 : g nb = 1 := (QuotientGroup.eq_one_iff nb).mpr hnb
  have h1 : g na * g ma = g ma := by rw [hna1, one_mul]
  have h2 : g nb * g mb = g mb := by rw [hnb1, one_mul]
  have h3 : g (ma * mb * ma⁻¹ * mb⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (L.hKN (hcomm ma hma mb hmb))
  have h4 : g ((na * ma) * (nb * mb) * (na * ma)⁻¹ * (nb * mb)⁻¹) = 1 := by
    simp only [map_mul, map_inv] at h3 ⊢
    rw [h1, h2]
    exact h3
  exact (QuotientGroup.eq_one_iff _).mp h4

lemma index_core_le_33 {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    (hcardG : Nat.card G ≤ 100) {H M1 M2 : Subgroup G}
    (hM1 : IsCoatom M1) (hHM1 : H ≤ M1) (hnM1 : ¬ M1.Normal)
    (hM2 : IsCoatom M2) (hHM2 : H ≤ M2) (hnM2 : ¬ M2.Normal)
    (hne : M1 ≠ M2) (hdouble : DoubleCosetCond H)
    (_L1 : CoatomLiftData M1) (L2 : CoatomLiftData M2) :
    M1.normalCore.index ≤ 33 := by
  have hnot12 : ¬ M1.normalCore ≤ M2.normalCore :=
    cores_incomparable hcardG hM2 hHM2 hnM2 hM1 hHM1 hnM1 hne.symm hdouble
  have hN2le : L2.N ≤ M1.normalCore ⊔ M2.normalCore :=
    L2.hN_min M1.normalCore inferInstance hnot12
  have hdvd : (M1.normalCore ⊔ M2.normalCore).index ∣ L2.N.index :=
    Subgroup.index_dvd_of_le hN2le
  have hle_sup : (M1.normalCore ⊔ M2.normalCore).index ≤ L2.N.index :=
    Nat.le_of_dvd Nat.card_pos hdvd
  have hmul := index_sup_mul_index_inf M1.normalCore M2.normalCore
  have hinf_le : (M1.normalCore ⊓ M2.normalCore).index ≤ 100 :=
    (Nat.le_of_dvd Nat.card_pos (Subgroup.index_dvd_card _)).trans hcardG
  have hK2 := L2.hKidx
  have hM2_ge3 := L2.hM_ge3
  have hN2_pos : 0 < L2.N.index := Nat.card_pos
  have hsup_pos : 0 < (M1.normalCore ⊔ M2.normalCore).index := Nat.card_pos
  -- (K1 ⊔ K2).index * (K1 ⊓ K2).index = K1.index * M2.index * N2.index ≥ K1.index * 3 * (K1 ⊔ K2).index!
  nlinarith

lemma liftData_abelian_or_24 {G : Type} [Group G] [Finite G] {M : Subgroup G}
    (L : CoatomLiftData M) (hle33 : M.normalCore.index ≤ 33) :
    (∀ a ∈ M, ∀ b ∈ M, a * b * a⁻¹ * b⁻¹ ∈ M.normalCore) ∨
    (M.index = 4 ∧ L.N.index = 6 ∧ M.normalCore.index = 24) := by
  by_cases hcomm : ∀ a ∈ M, ∀ b ∈ M, a * b * a⁻¹ * b⁻¹ ∈ M.normalCore
  · exact Or.inl hcomm
  · right
    let K := M.normalCore
    let f := QuotientGroup.mk' K
    let Mq := M.map f
    have hMq_nc : ¬ ∀ a ∈ Mq, ∀ b ∈ Mq, a * b = b * a := by
      intro hc
      apply hcomm
      intro a ha b hb
      have h1 := hc (f a) (Subgroup.mem_map_of_mem f ha) (f b) (Subgroup.mem_map_of_mem f hb)
      have h2 : f (a * b * a⁻¹ * b⁻¹) = 1 := by
        calc
          f (a * b * a⁻¹ * b⁻¹) = (f a * f b) * (f a)⁻¹ * (f b)⁻¹ := by simp [map_mul, map_inv]
          _ = (f b * f a) * (f a)⁻¹ * (f b)⁻¹ := by rw [h1]
          _ = 1 := by group
      exact (QuotientGroup.eq_one_iff _).mp h2
    have hMq_ge6 : 6 ≤ Nat.card Mq := by
      by_contra hlt
      apply hMq_nc
      intro a ha b hb
      have := comm_of_card_le_five (X := Mq) (by omega) ⟨a, ha⟩ ⟨b, hb⟩
      exact congrArg Subtype.val this
    have hd_ge2 : 2 ≤ L.D.d := by
      by_contra hlt
      have hd1 : L.D.d = 1 := by have := L.D.hd; omega
      exact hMq_nc (solvPrim_d_eq_one_comm L.D hd1)
    have hN_ge4 : 4 ≤ Nat.card L.D.N := by
      rw [L.D.hNcard]
      calc 4 = 2 ^ 2 := by decide
      _ ≤ L.D.p ^ 2 := Nat.pow_le_pow_left L.D.hp.two_le 2
      _ ≤ L.D.p ^ L.D.d := Nat.pow_le_pow_right L.D.hp.pos hd_ge2
    have hKidx := L.hKidx
    have hq_eq := L.hq_eq
    have hm_eq := L.hm_eq
    have hN_le5 : Nat.card L.D.N ≤ 5 := by nlinarith
    have hN4 : Nat.card L.D.N = 4 := by
      -- Only prime power p^d with d ≥ 2 in {4, 5} is 4!
      have hp2 : L.D.p = 2 := by
        by_contra hne2
        have hp3 : 3 ≤ L.D.p := by have := L.D.hp.two_le; omega
        have : 9 ≤ Nat.card L.D.N := by
          rw [L.D.hNcard]
          calc 9 = 3 ^ 2 := by decide
          _ ≤ L.D.p ^ 2 := Nat.pow_le_pow_left hp3 2
          _ ≤ L.D.p ^ L.D.d := Nat.pow_le_pow_right L.D.hp.pos hd_ge2
        omega
      have hd2 : L.D.d = 2 := by
        by_contra hne2
        have : 8 ≤ Nat.card L.D.N := by
          rw [L.D.hNcard, hp2]
          calc 8 = 2 ^ 3 := by decide
          _ ≤ 2 ^ L.D.d := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      rw [L.D.hNcard, hp2, hd2]; norm_num
    have hMq_le6 : Nat.card Mq ≤ 6 := solvPrim_card_N4_le6 L.D hN4
    have hMq6 : Nat.card Mq = 6 := by omega
    refine ⟨by rw [← hq_eq, hN4], by rw [← hm_eq, hMq6], by rw [hKidx, ← hq_eq, hN4, ← hm_eq, hMq6]⟩

lemma liftData_N4_H_card_ge3 {G : Type} [Group G] [Finite G] {H M : Subgroup G}
    (L : CoatomLiftData M) (hHM : H ≤ M) (hdouble : DoubleCosetCond H)
    (hM4 : M.index = 4) :
    3 ≤ Nat.card (H.map (QuotientGroup.mk' M.normalCore)) := by
  classical
  let K := M.normalCore
  let f := QuotientGroup.mk' K
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective K
  let Gq := G ⧸ K
  let Mq := M.map f
  let Hq := H.map f
  have hHqM : Hq ≤ Mq := Subgroup.map_mono hHM
  have hdoubleq : DoubleCosetCond Hq := doubleCosetCond_map f hf hdouble
  have hN4 : Nat.card L.D.N = 4 := L.hq_eq.trans hM4
  have _ : L.D.N.Normal := L.D.hNnorm
  have hex_n : ∃ n ∈ L.D.N, n ≠ 1 := by
    by_contra hall; push Not at hall; apply L.D.hNne; ext x
    simp only [Subgroup.mem_bot]; exact ⟨fun hx => hall x hx, fun hx => hx ▸ L.D.N.one_mem⟩
  obtain ⟨n, hn, hn1⟩ := hex_n
  let _ : Fintype Gq := Fintype.ofFinite Gq
  let _ : Fintype L.D.N := Fintype.ofFinite L.D.N
  let _ : Fintype Mq := Fintype.ofFinite Mq
  let _ : Fintype Hq := Fintype.ofFinite Hq
  let orb : Finset Gq := Finset.univ.image (fun m : Mq => m.1 * n * m.1⁻¹)
  have horb_sub : orb ⊆ (Finset.univ.filter (· ∈ L.D.N)).erase 1 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h1 => hn1 (by
      calc n = m.1⁻¹ * (m.1 * n * m.1⁻¹) * m.1 := by group
      _ = m.1⁻¹ * 1 * m.1 := by rw [h1]
      _ = 1 := by group), L.D.hNnorm.conj_mem n hn m.1⟩
  have horb_le_Hq : orb.card ≤ Nat.card Hq := by
    have hsub : orb ⊆ Finset.univ.image (fun h : Hq => h.1 * n * h.1⁻¹) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
      obtain ⟨h, hh, heq⟩ := doubleCosetCond_same_orbits L.D.hNinf hHqM hdoubleq hn m.2
      exact Finset.mem_image.mpr ⟨⟨h, hh⟩, Finset.mem_univ _, heq.symm⟩
    calc
      orb.card ≤ (Finset.univ.image (fun h : Hq => h.1 * n * h.1⁻¹)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset Hq).card := Finset.card_image_le
      _ = Nat.card Hq := by rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
  have horb_eq3 : orb.card = 3 := by
    have hc3 : ((Finset.univ.filter (· ∈ L.D.N)).erase 1).card = 3 := by
      rw [Finset.card_erase_of_mem (by simp),
        show (Finset.univ.filter (· ∈ L.D.N)).card = Nat.card L.D.N by
          rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype], hN4]
    have horb_le3 : orb.card ≤ 3 := hc3 ▸ Finset.card_le_card horb_sub
    have horb_pos : 0 < orb.card := Finset.card_pos.mpr ⟨n, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩⟩
    by_contra hne3
    have horb_lt3 : orb.card ≤ 2 := by omega
    have hex_fix : ∃ y ∈ L.D.N, y ≠ 1 ∧ ∀ m ∈ Mq, m * y * m⁻¹ = y := by
      interval_cases hc : orb.card
      · refine ⟨n, hn, hn1, fun m hm => ?_⟩
        have hn_in : n ∈ orb := Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩
        have hm_in : m * n * m⁻¹ ∈ orb := Finset.mem_image.mpr ⟨⟨m, hm⟩, Finset.mem_univ _, rfl⟩
        exact Finset.card_le_one_iff.mp (by omega : orb.card ≤ 1) hm_in hn_in
      · have hsdiff : (((Finset.univ.filter (· ∈ L.D.N)).erase 1) \ orb).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr horb_sub, hc3, hc]
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hsdiff
        have hy_in : y ∈ ((Finset.univ.filter (· ∈ L.D.N)).erase 1) \ orb := by rw [hy]; simp
        rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter] at hy_in
        refine ⟨y, hy_in.1.2.2, hy_in.1.1, fun m hm => ?_⟩
        have hmy_in : m * y * m⁻¹ ∈ ((Finset.univ.filter (· ∈ L.D.N)).erase 1) \ orb := by
          rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter]
          refine ⟨⟨fun h1 => hy_in.1.1 (by
            calc y = m⁻¹ * (m * y * m⁻¹) * m := by group
            _ = m⁻¹ * 1 * m := by rw [h1]
            _ = 1 := by group), Finset.mem_univ _, L.D.hNnorm.conj_mem y hy_in.1.2.2 m⟩, ?_⟩
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨m', _, hm'⟩
          apply hy_in.2
          exact Finset.mem_image.mpr ⟨⟨m⁻¹ * m'.1, Mq.mul_mem (Mq.inv_mem hm) m'.2⟩,
            Finset.mem_univ _, by
              calc
                (m⁻¹ * m'.1) * n * (m⁻¹ * m'.1)⁻¹ = m⁻¹ * (m'.1 * n * m'.1⁻¹) * m := by group
                _ = m⁻¹ * (m * y * m⁻¹) * m := by rw [hm']
                _ = y := by group⟩
        rw [hy, Finset.mem_singleton] at hmy_in
        exact hmy_in
    obtain ⟨y, hyN, hy1, hyfix⟩ := hex_fix
    let W : Subgroup Gq := Subgroup.zpowers y
    have hWN : W ≤ L.D.N := Subgroup.zpowers_le.mpr hyN
    have hWne : W ≠ ⊥ := fun hb => hy1 (Subgroup.mem_bot.mp (hb ▸ Subgroup.mem_zpowers y))
    have hWinv : ∀ m ∈ Mq, ∀ w ∈ W, m * w * m⁻¹ ∈ W := by
      intro m hm w hw
      obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
      have : m * y ^ z * m⁻¹ = y ^ z := by rw [← conj_zpow, hyfix m hm]
      rw [this]; exact Subgroup.mem_zpowers_iff.mpr ⟨z, rfl⟩
    have hWN_eq : W = L.D.N := (L.D.hMirred W hWN hWinv).resolve_left hWne
    have hWcard : Nat.card W ≤ 2 := by
      rw [Nat.card_zpowers]
      have hDp2 : L.D.p = 2 := by
        have h4 : L.D.p ^ L.D.d = 2 ^ 2 := L.D.hNcard.symm.trans hN4
        have hdvd : L.D.p ∣ 2 ^ 2 := h4 ▸ dvd_pow_self L.D.p (by have := L.D.hd; omega)
        exact (Nat.prime_two.eq_one_or_self_of_dvd L.D.p (L.D.hp.dvd_of_dvd_pow hdvd)).resolve_left L.D.hp.ne_one
      have hy2 : y ^ 2 = 1 := hDp2 ▸ L.D.hNexp y hyN
      exact Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hy2)
    rw [hWN_eq, hN4] at hWcard
    omega
  rw [horb_eq3] at horb_le_Hq
  exact horb_le_Hq

lemma eq_of_card3_le_card6 {X : Type*} [Group X] [Finite X] {A B M : Subgroup X}
    (hAM : A ≤ M) (hBM : B ≤ M) (hM6 : Nat.card M = 6)
    (hA3 : Nat.card A = 3) (hB3 : Nat.card B = 3) : A = B := by
  classical
  have hinf_ge2 : 2 ≤ Nat.card (A ⊓ B : Subgroup X) := by
    by_contra hlt2
    have hpos : 0 < Nat.card (A ⊓ B : Subgroup X) := Nat.card_pos
    have hinf1 : Nat.card (A ⊓ B : Subgroup X) = 1 := by omega
    have hinf_bot : A ⊓ B = ⊥ :=
      (subgroup_eq_of_le_of_card_ge bot_le (by rw [Subgroup.card_bot]; omega)).symm
    let mulMap : A × B → M := fun p => ⟨p.1.1 * p.2.1, M.mul_mem (hAM p.1.2) (hBM p.2.2)⟩
    have hinj : Function.Injective mulMap := by
      rintro ⟨a1, b1⟩ ⟨a2, b2⟩ heq
      have h1 : a1.1 * b1.1 = a2.1 * b2.1 := congrArg Subtype.val heq
      have hmem : a2.1⁻¹ * a1.1 ∈ A ⊓ B := by
        refine ⟨A.mul_mem (A.inv_mem a2.2) a1.2, ?_⟩
        have : a2.1⁻¹ * a1.1 = b2.1 * b1.1⁻¹ := by
          calc a2.1⁻¹ * a1.1 = a2.1⁻¹ * (a1.1 * b1.1) * b1.1⁻¹ := by group
          _ = a2.1⁻¹ * (a2.1 * b2.1) * b1.1⁻¹ := by rw [h1]
          _ = b2.1 * b1.1⁻¹ := by group
        rw [this]; exact B.mul_mem b2.2 (B.inv_mem b1.2)
      rw [hinf_bot, Subgroup.mem_bot] at hmem
      have ha : a1 = a2 := Subtype.ext (eq_of_inv_mul_eq_one hmem).symm
      subst ha
      have hb : b1 = b2 := Subtype.ext (mul_left_cancel h1)
      subst hb; rfl
    have hle := Nat.card_le_card_of_injective mulMap hinj
    rw [Nat.card_prod, hA3, hB3, hM6] at hle
    omega
  have hdvd3 : Nat.card (A ⊓ B : Subgroup X) ∣ 3 := hA3 ▸ Subgroup.card_dvd_of_le inf_le_left
  have hinf3 : Nat.card (A ⊓ B : Subgroup X) = 3 :=
    (Nat.prime_three.eq_one_or_self_of_dvd _ hdvd3).resolve_left (by omega)
  have h1 := subgroup_eq_of_le_of_card_ge (inf_le_left : A ⊓ B ≤ A) (by omega)
  have h2 := subgroup_eq_of_le_of_card_ge (inf_le_right : A ⊓ B ≤ B) (by omega)
  rw [← h1, h2]

lemma nonabelian_case_sup2 {G : Type} [Group G] [Finite G]
    (hcardG : Nat.card G ≤ 100) {H M1 M2 : Subgroup G}
    (hHM1 : H ≤ M1) (hHM2 : H ≤ M2) (hnM2 : ¬ M2.Normal) (hdouble : DoubleCosetCond H)
    (L1 : CoatomLiftData M1) (L2 : CoatomLiftData M2)
    (hM1_4 : M1.index = 4) (hN1_6 : L1.N.index = 6) (hK1_24 : M1.normalCore.index = 24)
    (hN1le : L1.N ≤ M1.normalCore ⊔ M2.normalCore)
    (hN2le : L2.N ≤ M1.normalCore ⊔ M2.normalCore)
    (hsup2 : (M1.normalCore ⊔ M2.normalCore).index = 2) :
    ∃ A : Subgroup G, A.Normal ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ A ⊔ H = ⊤ := by
  classical
  have hmul := index_sup_mul_index_inf M1.normalCore M2.normalCore
  rw [hK1_24, hsup2] at hmul
  have hinf_le100 : (M1.normalCore ⊓ M2.normalCore).index ≤ 100 :=
    (Nat.le_of_dvd Nat.card_pos (Subgroup.index_dvd_card _)).trans hcardG
  have hK2_le8 : M2.normalCore.index ≤ 8 := by nlinarith
  have hM2_3_N2_2 : M2.index = 3 ∧ L2.N.index = 2 ∧ M2.normalCore.index = 6 := by
    have hK2 := L2.hKidx
    have h3 := L2.hM_ge3
    have h2 := L2.hN_ge2
    have hnot42 : ¬ (M2.index = 4 ∧ L2.N.index = 2) := by
      rintro ⟨h4, h2'⟩
      have hDp2 : L2.D.p = 2 := by
        have h4' : L2.D.p ^ L2.D.d = 2 ^ 2 := L2.D.hNcard.symm.trans (L2.hq_eq.trans h4)
        have hdvd : L2.D.p ∣ 2 ^ 2 := h4' ▸ dvd_pow_self L2.D.p (by have := L2.D.hd; omega)
        exact (Nat.prime_two.eq_one_or_self_of_dvd L2.D.p (L2.D.hp.dvd_of_dvd_pow hdvd)).resolve_left L2.D.hp.ne_one
      have hM2p : IsPGroup L2.D.p (M2.map (QuotientGroup.mk' M2.normalCore)) :=
        IsPGroup.of_card (n := 1) (by rw [L2.hm_eq, h2', hDp2, pow_one])
      have hnM2q : ¬ (M2.map (QuotientGroup.mk' M2.normalCore)).Normal := by
        intro hn
        apply hnM2
        have hback : (M2.map (QuotientGroup.mk' M2.normalCore)).comap (QuotientGroup.mk' M2.normalCore) = M2 := by
          rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr M2.normalCore_le]
        exact hback ▸ (inferInstance : ((M2.map (QuotientGroup.mk' M2.normalCore)).comap (QuotientGroup.mk' M2.normalCore)).Normal)
      exact solvPrim_not_pGroup_M hnM2q L2.D hM2p
    have hM2_le4 : M2.index ≤ 4 := by nlinarith
    have h4_le : M2.index = 3 ∨ M2.index = 4 := by omega
    rcases h4_le with h3' | h4'
    · have hN2_2 : L2.N.index = 2 := by nlinarith
      exact ⟨h3', hN2_2, by rw [hK2, h3', hN2_2]⟩
    · have hN2_2 : L2.N.index = 2 := by nlinarith
      exact absurd ⟨h4', hN2_2⟩ hnot42
  have hinf72 : (M1.normalCore ⊓ M2.normalCore).index = 72 := by
    rw [hM2_3_N2_2.2.2] at hmul; omega
  have hG72 : Nat.card G = 72 := by
    have hdvd : 72 ∣ Nat.card G := hinf72 ▸ Subgroup.index_dvd_card _
    rcases hdvd with ⟨k, hk⟩
    have hk1 : k = 1 := by have hpos : 0 < Nat.card G := Nat.card_pos; nlinarith
    omega
  have hinf_bot : M1.normalCore ⊓ M2.normalCore = ⊥ := by
    have hmul_inf := Subgroup.index_mul_card (M1.normalCore ⊓ M2.normalCore)
    rw [hinf72, hG72] at hmul_inf
    exact (subgroup_eq_of_le_of_card_ge bot_le (by rw [Subgroup.card_bot]; omega)).symm
  have hHK1 : H ⊔ M1.normalCore = M1 := by
    let K1 := M1.normalCore
    let f1 := QuotientGroup.mk' K1
    have hf1 : Function.Surjective f1 := QuotientGroup.mk'_surjective K1
    have hHq_ge3 : 3 ≤ Nat.card (H.map f1) := liftData_N4_H_card_ge3 L1 hHM1 hdouble hM1_4
    have hMq6 : Nat.card (M1.map f1) = 6 := L1.hm_eq.trans hN1_6
    have hHq_dvd : Nat.card (H.map f1) ∣ 6 := hMq6 ▸ Subgroup.card_dvd_of_le (Subgroup.map_mono hHM1)
    have hHq_36 : Nat.card (H.map f1) = 3 ∨ Nat.card (H.map f1) = 6 := by
      rcases hHq_dvd with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by nlinarith
      have hk2 : k ≤ 2 := by nlinarith
      interval_cases k <;> omega
    rcases hHq_36 with hHq3 | hHq6
    · exfalso
      let J : Subgroup G := (M1.normalCore ⊔ M2.normalCore) ⊓ M1
      have hJcard : Nat.card (J.map f1) = 3 := by
        have hJM1_sup : (M1.normalCore ⊔ M2.normalCore) ⊔ M1 = ⊤ :=
          top_le_iff.mp (L1.hNM_sup ▸ sup_le (hN1le.trans le_sup_left) le_sup_right)
        have hprod := index_sup_mul_index_inf M1 (M1.normalCore ⊔ M2.normalCore)
        rw [sup_comm, hJM1_sup, Subgroup.index_top, one_mul, hM1_4, hsup2] at hprod
        have hJidx : J.index = 8 := by
          change ((M1.normalCore ⊔ M2.normalCore) ⊓ M1).index = 8
          rw [inf_comm]; exact hprod
        have hK1leJ : K1 ≤ J := le_inf le_sup_left M1.normalCore_le
        have hbackJ : (J.map f1).comap f1 = J := by
          change (J.map (QuotientGroup.mk' K1)).comap (QuotientGroup.mk' K1) = J
          rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr hK1leJ]
        have hidx_eq : (J.map f1).index = J.index := by
          have h := Subgroup.index_comap_of_surjective (J.map f1) hf1
          rw [hbackJ] at h; exact h.symm
        have hGq24 : Nat.card (G ⧸ K1) = 24 := by rw [← Subgroup.index_eq_card, hK1_24]
        have hmulJ := Subgroup.index_mul_card (J.map f1)
        rw [hidx_eq, hJidx, hGq24] at hmulJ
        omega
      have h_eq3 : H.map f1 = J.map f1 :=
        eq_of_card3_le_card6 (Subgroup.map_mono hHM1) (Subgroup.map_mono inf_le_right) hMq6 hHq3 hJcard
      have hH_le_sup : H ≤ M1.normalCore ⊔ M2.normalCore := by
        intro h hh
        have hf_in : f1 h ∈ J.map f1 := h_eq3 ▸ Subgroup.mem_map_of_mem f1 hh
        rcases hf_in with ⟨j, hj, hjh⟩
        have h1 : f1 (j⁻¹ * h) = 1 := by rw [map_mul, map_inv, hjh, inv_mul_cancel]
        have hmemK : j⁻¹ * h ∈ K1 := (QuotientGroup.eq_one_iff _).mp h1
        have hhj : h = j * (j⁻¹ * h) := by group
        rw [hhj]
        exact Subgroup.mul_mem _ hj.1 ((le_sup_left : K1 ≤ K1 ⊔ M2.normalCore) hmemK)
      have hN2_eq : L2.N = M1.normalCore ⊔ M2.normalCore := by
        have hc1 : Nat.card L2.N = 36 := by
          have h := Subgroup.index_mul_card L2.N; rw [hM2_3_N2_2.2.1, hG72] at h; omega
        have hc2 : Nat.card (M1.normalCore ⊔ M2.normalCore : Subgroup G) = 36 := by
          have h := Subgroup.index_mul_card (M1.normalCore ⊔ M2.normalCore); rw [hsup2, hG72] at h; omega
        exact subgroup_eq_of_le_of_card_ge hN2le (by omega)
      have hH_le_K2 : H ≤ M2.normalCore := L2.hNM_inf ▸ le_inf (hN2_eq ▸ hH_le_sup) hHM2
      let f2 := QuotientGroup.mk' M2.normalCore
      have hf2 : Function.Surjective f2 := QuotientGroup.mk'_surjective M2.normalCore
      have hH2_bot : H.map f2 = ⊥ := by
        rw [eq_bot_iff]
        rintro _ ⟨h, hh, rfl⟩
        exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff h).mpr (hH_le_K2 hh))
      have hdouble2 := doubleCosetCond_map f2 hf2 hdouble
      rw [hH2_bot] at hdouble2
      have hM2q_norm : (M2.map f2).Normal := doubleCosetCond_bot_normal hdouble2 (M2.map f2)
      have hback2 : (M2.map f2).comap f2 = M2 := by
        change (M2.map (QuotientGroup.mk' M2.normalCore)).comap (QuotientGroup.mk' M2.normalCore) = M2
        rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr M2.normalCore_le]
      exact hnM2 (hback2 ▸ (inferInstance : ((M2.map f2).comap f2).Normal))
    · have hMq_eq : H.map f1 = M1.map f1 :=
        subgroup_eq_of_le_of_card_ge (Subgroup.map_mono hHM1) (by omega)
      have hcomap := congrArg (Subgroup.comap f1) hMq_eq
      change (H.map (QuotientGroup.mk' K1)).comap (QuotientGroup.mk' K1) =
          (M1.map (QuotientGroup.mk' K1)).comap (QuotientGroup.mk' K1) at hcomap
      rw [QuotientGroup.comap_map_mk', QuotientGroup.comap_map_mk',
        sup_eq_right.mpr M1.normalCore_le, sup_comm] at hcomap
      exact hcomap
  have hN1_supH : L1.N ⊔ H = ⊤ := by
    have h1 : L1.N ⊔ H = L1.N ⊔ (M1.normalCore ⊔ H) := by
      rw [← sup_assoc, sup_eq_left.mpr L1.hKN]
    rw [h1, sup_comm (a := M1.normalCore), hHK1, L1.hNM_sup]
  have hN1_comm : ∀ a ∈ L1.N, ∀ b ∈ L1.N, a * b = b * a := by
    have _ : L1.N.Normal := L1.hNnorm
    let W : Subgroup G := L1.N ⊓ M2.normalCore
    have hWnorm : W.Normal := inferInstance
    have hN1c : Nat.card L1.N = 12 := by
      have h := Subgroup.index_mul_card L1.N; rw [hN1_6, hG72] at h; omega
    have hK2c : Nat.card M2.normalCore = 12 := by
      have h := Subgroup.index_mul_card M2.normalCore; rw [hM2_3_N2_2.2.2, hG72] at h; omega
    have hK1c : Nat.card M1.normalCore = 3 := by
      have h := Subgroup.index_mul_card M1.normalCore; rw [hK1_24, hG72] at h; omega
    have hsupc : Nat.card (M1.normalCore ⊔ M2.normalCore : Subgroup G) = 36 := by
      have h := Subgroup.index_mul_card (M1.normalCore ⊔ M2.normalCore); rw [hsup2, hG72] at h; omega
    have hN1K2_le : L1.N ⊔ M2.normalCore ≤ M1.normalCore ⊔ M2.normalCore := sup_le hN1le le_sup_right
    have hN1K2_c : Nat.card (L1.N ⊔ M2.normalCore : Subgroup G) ≤ 36 :=
      hsupc ▸ Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hN1K2_le)
    have hprod := card_sup_mul_card_inf L1.N M2.normalCore
    have hWc_ge4 : 4 ≤ Nat.card W := by
      change Nat.card (L1.N ⊔ M2.normalCore : Subgroup G) * Nat.card W = Nat.card L1.N * Nat.card M2.normalCore at hprod
      rw [hN1c, hK2c] at hprod
      nlinarith
    have hWK1_inf : W ⊓ M1.normalCore = ⊥ := by
      rw [eq_bot_iff]
      intro x ⟨⟨_, hx2⟩, hx1⟩
      exact hinf_bot ▸ ⟨hx1, hx2⟩
    have hWK1_sup : W ⊔ M1.normalCore = L1.N := by
      have hle : W ⊔ M1.normalCore ≤ L1.N := sup_le inf_le_left L1.hKN
      have hp := card_sup_mul_card_inf W M1.normalCore
      rw [hWK1_inf, Subgroup.card_bot, mul_one, hK1c] at hp
      exact subgroup_eq_of_le_of_card_ge hle (by omega)
    have hW_comm : ∀ x ∈ W, ∀ y ∈ W, x * y = y * x := by
      intro x hx y hy
      have h1 : x * y * x⁻¹ * y⁻¹ ∈ W ⊓ M1.normalCore :=
        ⟨W.mul_mem (W.mul_mem (W.mul_mem hx hy) (W.inv_mem hx)) (W.inv_mem hy),
          L1.hN_comm_mod x hx.1 y hy.1⟩
      rw [hWK1_inf, Subgroup.mem_bot] at h1
      calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
      _ = 1 * (y * x) := by rw [h1]
      _ = y * x := one_mul _
    have hK1_comm : ∀ x ∈ M1.normalCore, ∀ y ∈ M1.normalCore, x * y = y * x := fun x hx y hy =>
      congrArg Subtype.val (comm_of_card_le_five (X := M1.normalCore) (by omega) ⟨x, hx⟩ ⟨y, hy⟩)
    have hWK1_comm : ∀ w ∈ W, ∀ k ∈ M1.normalCore, w * k = k * w := by
      intro w hw k hk
      have h1 : w * k * w⁻¹ * k⁻¹ ∈ W ⊓ M1.normalCore :=
        ⟨by
            have h2 : w * (k * w⁻¹ * k⁻¹) ∈ W := W.mul_mem hw (hWnorm.conj_mem w⁻¹ (W.inv_mem hw) k)
            simpa [mul_assoc] using h2,
          M1.normalCore.mul_mem (M1.normalCore_normal.conj_mem k hk w) (M1.normalCore.inv_mem hk)⟩
      rw [hWK1_inf, Subgroup.mem_bot] at h1
      calc w * k = (w * k * w⁻¹ * k⁻¹) * (k * w) := by group
      _ = 1 * (k * w) := by rw [h1]
      _ = k * w := one_mul _
    intro a ha b hb
    have ha' : a ∈ (W : Set G) * (M1.normalCore : Set G) := by
      rw [← Subgroup.mul_normal W M1.normalCore, hWK1_sup]; exact ha
    have hb' : b ∈ (W : Set G) * (M1.normalCore : Set G) := by
      rw [← Subgroup.mul_normal W M1.normalCore, hWK1_sup]; exact hb
    rcases ha' with ⟨wa, hwa, ka, hka, rfl⟩
    rcases hb' with ⟨wb, hwb, kb, hkb, rfl⟩
    calc
      (wa * ka) * (wb * kb) = wa * (ka * wb) * kb := by group
      _ = wa * (wb * ka) * kb := by rw [(hWK1_comm wb hwb ka hka).symm]
      _ = (wa * wb) * (ka * kb) := by group
      _ = (wb * wa) * (kb * ka) := by rw [hW_comm wa hwa wb hwb, hK1_comm ka hka kb hkb]
      _ = wb * (wa * kb) * ka := by group
      _ = wb * (kb * wa) * ka := by rw [hWK1_comm wa hwa kb hkb]
      _ = (wb * kb) * (wa * ka) := by group
  exact ⟨L1.N, L1.hNnorm, hN1_comm, hN1_supH⟩

lemma nonabelian_case_sup6_CKa {G : Type} [Group G] [Finite G]
    {M1 M2 : Subgroup G}
    (L1 : CoatomLiftData M1) (L2 : CoatomLiftData M2)
    (hM2_4 : M2.index = 4) (hN2_6 : L2.N.index = 6) (hN2_eq_N1 : L2.N = L1.N)
    (hinf_bot : M1.normalCore ⊓ M2.normalCore = ⊥)
    (hN1K_inf : L1.N ⊓ (M1 ⊓ M2) = ⊥)
    (hK1c : Nat.card M1.normalCore = 4) (hK6 : Nat.card (M1 ⊓ M2 : Subgroup G) = 6)
    {a s : G} (haK1 : a ∈ M1.normalCore) (ha1 : a ≠ 1)
    (hsK : s ∈ M1 ⊓ M2) (hs1 : s ≠ 1) (hsa : s * a * s⁻¹ = a) :
    ∀ k ∈ M1 ⊓ M2, k * a * k⁻¹ = a → k = 1 ∨ k = s := by
  classical
  let K : Subgroup G := M1 ⊓ M2
  let K1 : Subgroup G := M1.normalCore
  let K2 : Subgroup G := M2.normalCore
  let CKa : Subgroup G :=
    { carrier := {k : G | k ∈ K ∧ k * a * k⁻¹ = a}
      one_mem' := ⟨K.one_mem, by group⟩
      mul_mem' := fun {x y} ⟨hxK, hxa⟩ ⟨hyK, hya⟩ =>
        ⟨K.mul_mem hxK hyK, by
          calc (x * y) * a * (x * y)⁻¹ = x * (y * a * y⁻¹) * x⁻¹ := by group
          _ = x * a * x⁻¹ := by rw [hya]
          _ = a := hxa⟩
      inv_mem' := fun {x} ⟨hxK, hxa⟩ =>
        ⟨K.inv_mem hxK, by
          calc x⁻¹ * a * x⁻¹⁻¹ = x⁻¹ * (x * a * x⁻¹) * x := by rw [hxa]; group
          _ = a := by group⟩ }
  have hCKa_le : CKa ≤ K := fun _ h => h.1
  have hCKa_ge2 : 2 ≤ Nat.card CKa := by
    have _ : Nontrivial CKa := ⟨⟨⟨s, hsK, hsa⟩, 1, fun h => hs1 (congrArg Subtype.val h)⟩⟩
    exact Finite.one_lt_card
  have hCKa_le2 : Nat.card CKa ≤ 2 := by
    by_contra hgt2
    let _ : Fintype G := Fintype.ofFinite G
    let _ : Fintype K := Fintype.ofFinite K
    let _ : Fintype K1 := Fintype.ofFinite K1
    let orbA : Finset G := Finset.univ.image (fun k : K => k.1 * a * k.1⁻¹)
    have horbA_sub : orbA ⊆ (Finset.univ.filter (· ∈ K1)).erase 1 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h1 => ha1 (by
        calc a = k.1⁻¹ * (k.1 * a * k.1⁻¹) * k.1 := by group
        _ = k.1⁻¹ * 1 * k.1 := by rw [h1]
        _ = 1 := by group), M1.normalCore_normal.conj_mem a haK1 k.1⟩
    have horbA_le2 : orbA.card ≤ 2 := by
      let φA : K ⧸ CKa.subgroupOf K → G :=
        Quotient.lift (fun k : K => k.1 * a * k.1⁻¹) fun k1 k2 hrel => by
          have hmem : k1⁻¹ * k2 ∈ CKa.subgroupOf K := QuotientGroup.leftRel_apply.mp hrel
          have h1 : (k1.1⁻¹ * k2.1) * a * (k1.1⁻¹ * k2.1)⁻¹ = a := hmem.2
          calc
            k1.1 * a * k1.1⁻¹ = k1.1 * ((k1.1⁻¹ * k2.1) * a * (k1.1⁻¹ * k2.1)⁻¹) * k1.1⁻¹ := by rw [h1]
            _ = k2.1 * a * k2.1⁻¹ := by group
      have hsub_img : orbA ⊆ Finset.univ.image φA := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
        exact Finset.mem_image.mpr ⟨QuotientGroup.mk k, Finset.mem_univ _, rfl⟩
      have hidx_le2 : Nat.card (K ⧸ CKa.subgroupOf K) ≤ 2 := by
        rw [← Subgroup.index_eq_card]
        have hmul_c := Subgroup.index_mul_card (CKa.subgroupOf K)
        have hc : Nat.card (CKa.subgroupOf K) = Nat.card CKa :=
          Nat.card_congr
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun x => ⟨⟨x.1, hCKa_le x.2⟩, x.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [hc, hK6] at hmul_c
        nlinarith
      calc
        orbA.card ≤ (Finset.univ.image φA).card := Finset.card_le_card hsub_img
        _ ≤ (Finset.univ : Finset (K ⧸ CKa.subgroupOf K)).card := Finset.card_image_le
        _ = Nat.card (K ⧸ CKa.subgroupOf K) := by rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
        _ ≤ 2 := hidx_le2
    have hc3 : ((Finset.univ.filter (· ∈ K1)).erase 1).card = 3 := by
      rw [Finset.card_erase_of_mem (by simp),
        show (Finset.univ.filter (· ∈ K1)).card = Nat.card K1 by
          rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype], hK1c]
    have horbA_pos : 0 < orbA.card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩⟩
    have hex_fix : ∃ y ∈ K1, y ≠ 1 ∧ ∀ k ∈ K, k * y * k⁻¹ = y := by
      interval_cases hc : orbA.card
      · refine ⟨a, haK1, ha1, fun k hk => ?_⟩
        exact Finset.card_le_one_iff.mp (by omega : orbA.card ≤ 1)
          (Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩)
          (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩)
      · have hsdiff : (((Finset.univ.filter (· ∈ K1)).erase 1) \ orbA).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr horbA_sub, hc3, hc]
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hsdiff
        have hy_in : y ∈ ((Finset.univ.filter (· ∈ K1)).erase 1) \ orbA := by rw [hy]; simp
        rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter] at hy_in
        refine ⟨y, hy_in.1.2.2, hy_in.1.1, fun k hk => ?_⟩
        have hky_in : k * y * k⁻¹ ∈ ((Finset.univ.filter (· ∈ K1)).erase 1) \ orbA := by
          rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter]
          refine ⟨⟨fun h1 => hy_in.1.1 (by
            calc y = k⁻¹ * (k * y * k⁻¹) * k := by group
            _ = k⁻¹ * 1 * k := by rw [h1]
            _ = 1 := by group), Finset.mem_univ _, M1.normalCore_normal.conj_mem y hy_in.1.2.2 k⟩, ?_⟩
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨k', _, hk'⟩
          apply hy_in.2
          exact Finset.mem_image.mpr ⟨⟨k⁻¹ * k'.1, K.mul_mem (K.inv_mem hk) k'.2⟩,
            Finset.mem_univ _, by
              calc (k⁻¹ * k'.1) * a * (k⁻¹ * k'.1)⁻¹ = k⁻¹ * (k'.1 * a * k'.1⁻¹) * k := by group
              _ = k⁻¹ * (k * y * k⁻¹) * k := by rw [hk']
              _ = y := by group⟩
        rw [hy, Finset.mem_singleton] at hky_in
        exact hky_in
    obtain ⟨y, hyK1, hy1, hyfix⟩ := hex_fix
    let f2 := QuotientGroup.mk' K2
    have hKmap2 : K.map f2 = M2.map f2 := by
      have hle : K.map f2 ≤ M2.map f2 := Subgroup.map_mono inf_le_right
      have hcardK2 : Nat.card (K.map f2) = 6 := by
        rw [← hK6]
        refine (Nat.card_congr (Equiv.ofBijective
          (fun k : K => (⟨f2 k.1, Subgroup.mem_map_of_mem f2 k.2⟩ : K.map f2))
          ⟨fun k1 k2 heq => Subtype.ext ?_, fun ⟨_, k, hk, rfl⟩ => ⟨⟨k, hk⟩, rfl⟩⟩)).symm
        have h1 : f2 (k1.1⁻¹ * k2.1) = 1 := by
          have heq' : f2 k1.1 = f2 k2.1 := congrArg Subtype.val heq
          rw [map_mul, map_inv, heq', inv_mul_cancel]
        have hmem : k1.1⁻¹ * k2.1 ∈ L1.N ⊓ K :=
          ⟨hN2_eq_N1 ▸ L2.hKN ((QuotientGroup.eq_one_iff _).mp h1), K.mul_mem (K.inv_mem k1.2) k2.2⟩
        rw [hN1K_inf, Subgroup.mem_bot] at hmem
        exact eq_of_inv_mul_eq_one hmem
      exact subgroup_eq_of_le_of_card_ge hle (by rw [L2.hm_eq, hN2_6, hcardK2])
    let W : Subgroup (G ⧸ K2) := Subgroup.zpowers (f2 y)
    have hfyN : f2 y ∈ L2.D.N := by
      have : y ∈ L2.N := hN2_eq_N1.symm ▸ L1.hKN hyK1
      rw [L2.hNdef] at this; exact this
    have hfy1 : f2 y ≠ 1 := fun h => by
      have hmem : y ∈ M1.normalCore ⊓ M2.normalCore := ⟨hyK1, (QuotientGroup.eq_one_iff y).mp h⟩
      rw [hinf_bot, Subgroup.mem_bot] at hmem
      exact hy1 hmem
    have hWne : W ≠ ⊥ := fun hb => hfy1 (Subgroup.mem_bot.mp (hb ▸ Subgroup.mem_zpowers (f2 y)))
    have hWinv : ∀ m ∈ M2.map f2, ∀ w ∈ W, m * w * m⁻¹ ∈ W := by
      intro m hm w hw
      rw [← hKmap2] at hm
      rcases hm with ⟨k, hk, rfl⟩
      obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
      have hfix2 : f2 k * f2 y * (f2 k)⁻¹ = f2 y := by
        rw [← map_inv, ← map_mul, ← map_mul, hyfix k hk]
      have : f2 k * (f2 y) ^ z * (f2 k)⁻¹ = (f2 y) ^ z := by rw [← conj_zpow, hfix2]
      rw [this]; exact Subgroup.mem_zpowers_iff.mpr ⟨z, rfl⟩
    have hWN_eq : W = L2.D.N := (L2.D.hMirred W (Subgroup.zpowers_le.mpr hfyN) hWinv).resolve_left hWne
    have hWcard : Nat.card W ≤ 2 := by
      rw [Nat.card_zpowers]
      have hDp2 : L2.D.p = 2 := by
        have h4 : L2.D.p ^ L2.D.d = 2 ^ 2 := L2.D.hNcard.symm.trans (L2.hq_eq.trans hM2_4)
        have hdvd : L2.D.p ∣ 2 ^ 2 := h4 ▸ dvd_pow_self L2.D.p (by have := L2.D.hd; omega)
        exact (Nat.prime_two.eq_one_or_self_of_dvd L2.D.p (L2.D.hp.dvd_of_dvd_pow hdvd)).resolve_left L2.D.hp.ne_one
      have hy2 : (f2 y) ^ 2 = 1 := hDp2 ▸ L2.D.hNexp (f2 y) hfyN
      exact Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hy2)
    rw [hWN_eq, L2.hq_eq, hM2_4] at hWcard
    omega
  have hCKa2 : Nat.card CKa = 2 := by omega
  let _ : Fintype CKa := Fintype.ofFinite CKa
  have hpair : ({1, ⟨s, hsK, hsa⟩} : Finset CKa) = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hCKa2,
      Finset.card_pair (fun h => hs1 (congrArg Subtype.val h).symm)]
  intro k hk hka
  have hmem : (⟨k, hk, hka⟩ : CKa) ∈ ({1, ⟨s, hsK, hsa⟩} : Finset CKa) := hpair ▸ Finset.mem_univ _
  simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, OneMemClass.coe_one] at hmem
  exact hmem

lemma nonabelian_case_sup6 {G : Type} [Group G] [Finite G]
    (hcardG : Nat.card G ≤ 100) {H M1 M2 : Subgroup G}
    (hHM1 : H ≤ M1) (hHM2 : H ≤ M2) (hdouble : DoubleCosetCond H)
    (L1 : CoatomLiftData M1) (L2 : CoatomLiftData M2)
    (hnc1 : ¬ ∀ a ∈ M1, ∀ b ∈ M1, a * b * a⁻¹ * b⁻¹ ∈ M1.normalCore)
    (hM1_4 : M1.index = 4) (hN1_6 : L1.N.index = 6) (hK1_24 : M1.normalCore.index = 24)
    (hle33_2 : M2.normalCore.index ≤ 33)
    (hN1le : L1.N ≤ M1.normalCore ⊔ M2.normalCore)
    (hN2le : L2.N ≤ M1.normalCore ⊔ M2.normalCore)
    (hsup6 : (M1.normalCore ⊔ M2.normalCore).index = 6) :
    ∃ A : Subgroup G, A.Normal ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ A ⊔ H = ⊤ := by
  classical
  have hmul := index_sup_mul_index_inf M1.normalCore M2.normalCore
  rw [hK1_24, hsup6] at hmul
  have hsup_eq_N1 : M1.normalCore ⊔ M2.normalCore = L1.N := by
    have hc1 : Nat.card L1.N = Nat.card (M1.normalCore ⊔ M2.normalCore : Subgroup G) := by
      have h1 := Subgroup.index_mul_card L1.N
      have h2 := Subgroup.index_mul_card (M1.normalCore ⊔ M2.normalCore)
      rw [hN1_6] at h1; rw [hsup6] at h2; omega
    exact (subgroup_eq_of_le_of_card_ge hN1le hc1.ge).symm
  have hN2leN1 : L2.N ≤ L1.N := hsup_eq_N1 ▸ hN2le
  have hnc2 : ¬ ∀ a ∈ M2, ∀ b ∈ M2, a * b * a⁻¹ * b⁻¹ ∈ M2.normalCore := by
    intro hcomm2
    apply hnc1
    intro a ha b hb
    have hmemN : a * b * a⁻¹ * b⁻¹ ∈ L1.N := hN2leN1 (liftData_comm_G_mod_N L2 hcomm2 a b)
    have hmemM : a * b * a⁻¹ * b⁻¹ ∈ M1 :=
      M1.mul_mem (M1.mul_mem (M1.mul_mem ha hb) (M1.inv_mem ha)) (M1.inv_mem hb)
    have hinf := L1.hNM_inf
    rw [← hinf]
    exact ⟨hmemN, hmemM⟩
  obtain ⟨hM2_4, hN2_6, hK2_24⟩ := (liftData_abelian_or_24 L2 hle33_2).resolve_left hnc2
  have hN2_eq_N1 : L2.N = L1.N := by
    have hc : Nat.card L1.N = Nat.card L2.N := by
      have h1 := Subgroup.index_mul_card L1.N
      have h2 := Subgroup.index_mul_card L2.N
      rw [hN1_6] at h1; rw [hN2_6] at h2; omega
    exact subgroup_eq_of_le_of_card_ge hN2leN1 hc.le
  have hinf96 : (M1.normalCore ⊓ M2.normalCore).index = 96 := by rw [hK2_24] at hmul; omega
  have hG96 : Nat.card G = 96 := by
    have hdvd : 96 ∣ Nat.card G := hinf96 ▸ Subgroup.index_dvd_card _
    rcases hdvd with ⟨k, hk⟩
    have hk1 : k = 1 := by have hpos : 0 < Nat.card G := Nat.card_pos; nlinarith
    omega
  have hinf_bot : M1.normalCore ⊓ M2.normalCore = ⊥ := by
    have hmul_inf := Subgroup.index_mul_card (M1.normalCore ⊓ M2.normalCore)
    rw [hinf96, hG96] at hmul_inf
    exact (subgroup_eq_of_le_of_card_ge bot_le (by rw [Subgroup.card_bot]; omega)).symm
  have hN1_comm : ∀ a ∈ L1.N, ∀ b ∈ L1.N, a * b = b * a := by
    intro a ha b hb
    have h1 : a * b * a⁻¹ * b⁻¹ ∈ M1.normalCore ⊓ M2.normalCore :=
      ⟨L1.hN_comm_mod a ha b hb, L2.hN_comm_mod a (hN2_eq_N1.symm ▸ ha) b (hN2_eq_N1.symm ▸ hb)⟩
    rw [hinf_bot, Subgroup.mem_bot] at h1
    calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
    _ = 1 * (b * a) := by rw [h1]
    _ = b * a := one_mul _
  have hHK1 : H ⊔ M1.normalCore = M1 := by
    let K1 := M1.normalCore
    let K2 := M2.normalCore
    let f1 := QuotientGroup.mk' K1
    have hHq_ge3 : 3 ≤ Nat.card (H.map f1) := liftData_N4_H_card_ge3 L1 hHM1 hdouble hM1_4
    have hMq6 : Nat.card (M1.map f1) = 6 := L1.hm_eq.trans hN1_6
    have hHq_dvd : Nat.card (H.map f1) ∣ 6 := hMq6 ▸ Subgroup.card_dvd_of_le (Subgroup.map_mono hHM1)
    have hHq_36 : Nat.card (H.map f1) = 3 ∨ Nat.card (H.map f1) = 6 := by
      rcases hHq_dvd with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by nlinarith
      have hk2 : k ≤ 2 := by nlinarith
      interval_cases k <;> omega
    rcases hHq_36 with hHq3 | hHq6
    · exfalso
      let K : Subgroup G := M1 ⊓ M2
      have hHK : H ≤ K := le_inf hHM1 hHM2
      have hN1K_inf : L1.N ⊓ K = ⊥ := by
        rw [eq_bot_iff]
        intro x ⟨hxN, hx1, hx2⟩
        have hxK1 : x ∈ M1.normalCore := by
          have hinf1 := L1.hNM_inf; rw [← hinf1]; exact ⟨hxN, hx1⟩
        have hxK2 : x ∈ M2.normalCore := by
          have hinf2 := L2.hNM_inf; rw [← hinf2]; exact ⟨hN2_eq_N1.symm ▸ hxN, hx2⟩
        have hmem : x ∈ M1.normalCore ⊓ M2.normalCore := ⟨hxK1, hxK2⟩
        rw [hinf_bot, Subgroup.mem_bot] at hmem
        exact hmem
      have hN1c : Nat.card L1.N = 16 := by
        have h := Subgroup.index_mul_card L1.N; rw [hN1_6, hG96] at h; omega
      have hK1c : Nat.card M1.normalCore = 4 := by
        have h := Subgroup.index_mul_card M1.normalCore; rw [hK1_24, hG96] at h; omega
      have hK2c : Nat.card M2.normalCore = 4 := by
        have h := Subgroup.index_mul_card M2.normalCore; rw [hK2_24, hG96] at h; omega
      have hM1c : Nat.card M1 = 24 := by
        have h := Subgroup.index_mul_card M1; rw [hM1_4, hG96] at h; omega
      have hK_le6 : Nat.card K ≤ 6 := by
        have _ : L1.N.Normal := L1.hNnorm
        have hp := card_sup_mul_card_inf K L1.N
        rw [inf_comm, hN1K_inf, Subgroup.card_bot, mul_one, hN1c] at hp
        have hle96 : Nat.card (K ⊔ L1.N : Subgroup G) ≤ 96 :=
          hG96 ▸ Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card _)
        nlinarith
      have hK_ge6 : 6 ≤ Nat.card K := by
        let ι : M1 ⧸ K.subgroupOf M1 → G ⧸ M2 :=
          Quotient.lift (fun m : M1 => (QuotientGroup.mk m.1 : G ⧸ M2)) fun a b hab => by
            apply Quotient.sound
            have h1 : a⁻¹ * b ∈ K.subgroupOf M1 := QuotientGroup.leftRel_apply.mp hab
            change QuotientGroup.leftRel M2 a.1 b.1
            rw [QuotientGroup.leftRel_apply]
            exact h1.2
        have hinj : Function.Injective ι := by
          intro q1 q2 hq
          obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q1
          obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q2
          apply Quotient.sound
          change QuotientGroup.leftRel (K.subgroupOf M1) a b
          rw [QuotientGroup.leftRel_apply]
          have h1 : a.1⁻¹ * b.1 ∈ M2 := QuotientGroup.eq.mp hq
          exact ⟨M1.mul_mem (M1.inv_mem a.2) b.2, h1⟩
        have hle4 : (K.subgroupOf M1).index ≤ 4 := by
          rw [Subgroup.index_eq_card, ← hM2_4, Subgroup.index_eq_card]
          exact Nat.card_le_card_of_injective ι hinj
        have hmulK := Subgroup.index_mul_card (K.subgroupOf M1)
        have hcK : Nat.card (K.subgroupOf M1) = Nat.card K :=
          Nat.card_congr
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [hcK, hM1c] at hmulK
        nlinarith
      have hK6 : Nat.card K = 6 := by omega
      have hHK1_inf : H ⊓ K1 = ⊥ := by
        rw [eq_bot_iff]
        intro x ⟨hxH, hxK1⟩
        have hmem : x ∈ L1.N ⊓ K := ⟨L1.hKN hxK1, hHK hxH⟩
        rw [hN1K_inf, Subgroup.mem_bot] at hmem
        exact hmem
      have hHcard3 : Nat.card H = 3 := by
        rw [← hHq3]
        refine Nat.card_congr (Equiv.ofBijective (fun x : H => (⟨f1 x.1, Subgroup.mem_map_of_mem f1 x.2⟩ : H.map f1))
          ⟨fun a b hab => Subtype.ext ?_, fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩⟩)
        have h1 : f1 (a.1⁻¹ * b.1) = 1 := by
          have hab' : f1 a.1 = f1 b.1 := congrArg Subtype.val hab
          rw [map_mul, map_inv, hab', inv_mul_cancel]
        have hmem : a.1⁻¹ * b.1 ∈ H ⊓ K1 := ⟨H.mul_mem (H.inv_mem a.2) b.2, (QuotientGroup.eq_one_iff _).mp h1⟩
        rw [hHK1_inf, Subgroup.mem_bot] at hmem
        exact eq_of_inv_mul_eq_one hmem
      have hex_a : ∃ a ∈ K1, a ≠ 1 := by
        have _ : Nontrivial K1 := Finite.one_lt_card_iff_nontrivial.mp (by change 1 < Nat.card M1.normalCore; omega)
        obtain ⟨a, ha⟩ := exists_ne (1 : K1)
        exact ⟨a.1, a.2, fun h => ha (Subtype.ext h)⟩
      obtain ⟨a, haK1, ha1⟩ := hex_a
      have hex_s : ∃ s ∈ K, s ≠ 1 ∧ s * a * s⁻¹ = a := by
        let _ : Fintype K := Fintype.ofFinite K
        let _ : Fintype K1 := Fintype.ofFinite K1
        let φ : K → {x : K1 // x.1 ≠ 1} := fun k =>
          ⟨⟨k.1 * a * k.1⁻¹, M1.normalCore_normal.conj_mem a haK1 k.1⟩, fun h1 => ha1 (by
            have h1' : k.1 * a * k.1⁻¹ = 1 := h1
            calc a = k.1⁻¹ * (k.1 * a * k.1⁻¹) * k.1 := by group
            _ = k.1⁻¹ * 1 * k.1 := by rw [h1']
            _ = 1 := by group)⟩
        have hc3 : Nat.card {x : K1 // x.1 ≠ 1} = 3 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          have h2 : Finset.univ.filter (fun n : K1 => n.1 ≠ 1) = Finset.univ.erase 1 := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
              Subtype.ext_iff, OneMemClass.coe_one, and_true]
          rw [h2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            ← Nat.card_eq_fintype_card, hK1c]
        have hnot_inj : ¬ Function.Injective φ := fun hinj => by
          have := Nat.card_le_card_of_injective φ hinj; omega
        rw [Function.Injective] at hnot_inj
        push Not at hnot_inj
        obtain ⟨k1, k2, heq, hne12⟩ := hnot_inj
        have hconj : k1.1 * a * k1.1⁻¹ = k2.1 * a * k2.1⁻¹ := congrArg (fun p => p.1.1) heq
        refine ⟨k2.1⁻¹ * k1.1, K.mul_mem (K.inv_mem k2.2) k1.2,
          fun h1 => hne12 (Subtype.ext (eq_of_inv_mul_eq_one h1).symm), ?_⟩
        calc
          (k2.1⁻¹ * k1.1) * a * (k2.1⁻¹ * k1.1)⁻¹ = k2.1⁻¹ * (k1.1 * a * k1.1⁻¹) * k2.1 := by group
          _ = k2.1⁻¹ * (k2.1 * a * k2.1⁻¹) * k2.1 := by rw [hconj]
          _ = a := by group
      obtain ⟨s, hsK, hs1, hsa⟩ := hex_s
      have hex_b : ∃ b ∈ K2, s * b * s⁻¹ ≠ b := by
        by_contra hall
        push Not at hall
        have hs_cent : ∀ n ∈ L1.D.N, f1 s * n * (f1 s)⁻¹ = n := by
          intro n hn
          obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K1 n
          have hxN1 : x ∈ L1.N := by rw [L1.hNdef]; exact hn
          have hx_mul : x ∈ (K1 : Set G) * (K2 : Set G) := by
            rw [← Subgroup.normal_mul K1 K2, hsup_eq_N1]; exact hxN1
          rcases hx_mul with ⟨x1, hx1, x2, hx2, rfl⟩
          have h1 : f1 x1 = 1 := (QuotientGroup.eq_one_iff x1).mpr hx1
          rw [map_mul, h1, one_mul, ← map_inv, ← map_mul, ← map_mul, hall x2 hx2]
        have hfs1 : f1 s = 1 := L1.D.hMfaith (f1 s) (Subgroup.mem_map_of_mem f1 hsK.1) hs_cent
        have hsK1 : s ∈ K1 := (QuotientGroup.eq_one_iff s).mp hfs1
        have hmem : s ∈ L1.N ⊓ K := ⟨L1.hKN hsK1, hsK⟩
        rw [hN1K_inf, Subgroup.mem_bot] at hmem
        exact hs1 hmem
      obtain ⟨b, hbK2, hsb⟩ := hex_b
      have hCKa_eq : ∀ k ∈ K, k * a * k⁻¹ = a → k = 1 ∨ k = s :=
        nonabelian_case_sup6_CKa L1 L2 hM2_4 hN2_6 hN2_eq_N1 hinf_bot hN1K_inf hK1c hK6 haK1 ha1 hsK hs1 hsa
      have hCKab : ∀ k ∈ K, k * (a * b) * k⁻¹ = a * b → k = 1 := by
        intro k hk hab
        have hcomm_ab : (k * a * k⁻¹) * (k * b * k⁻¹) = a * b := by
          calc (k * a * k⁻¹) * (k * b * k⁻¹) = k * (a * b) * k⁻¹ := by group
          _ = a * b := hab
        have hdiff : a⁻¹ * (k * a * k⁻¹) ∈ K1 ⊓ K2 := by
          refine ⟨K1.mul_mem (K1.inv_mem haK1) (M1.normalCore_normal.conj_mem a haK1 k), ?_⟩
          have heq : a⁻¹ * (k * a * k⁻¹) = b * (k * b * k⁻¹)⁻¹ := by
            calc
              a⁻¹ * (k * a * k⁻¹) = a⁻¹ * ((k * a * k⁻¹) * (k * b * k⁻¹)) * (k * b * k⁻¹)⁻¹ := by group
              _ = a⁻¹ * (a * b) * (k * b * k⁻¹)⁻¹ := by rw [hcomm_ab]
              _ = b * (k * b * k⁻¹)⁻¹ := by group
          rw [heq]
          exact K2.mul_mem hbK2 (K2.inv_mem (M2.normalCore_normal.conj_mem b hbK2 k))
        rw [hinf_bot, Subgroup.mem_bot] at hdiff
        have hka : k * a * k⁻¹ = a := (eq_of_inv_mul_eq_one hdiff).symm
        have hkb : k * b * k⁻¹ = b := by
          rw [hka] at hcomm_ab
          exact mul_left_cancel hcomm_ab
        rcases hCKa_eq k hk hka with rfl | rfl
        · rfl
        · exact absurd hkb hsb
      have _ : L1.N.Normal := L1.hNnorm
      have habN1 : a * b ∈ L1.N := L1.N.mul_mem (L1.hKN haK1) (hN2_eq_N1 ▸ L2.hKN hbK2)
      let _ : Fintype K := Fintype.ofFinite K
      let _ : Fintype H := Fintype.ofFinite H
      have hsurj_orb : ∀ k : K, ∃ h : H, h.1 * (a * b) * h.1⁻¹ = k.1 * (a * b) * k.1⁻¹ := fun k => by
        obtain ⟨h, hh, heq⟩ := doubleCosetCond_same_orbits hN1K_inf hHK hdouble habN1 k.2
        exact ⟨⟨h, hh⟩, heq.symm⟩
      let orbK : Finset G := Finset.univ.image (fun k : K => k.1 * (a * b) * k.1⁻¹)
      let orbH : Finset G := Finset.univ.image (fun h : H => h.1 * (a * b) * h.1⁻¹)
      have hsubKH : orbK ⊆ orbH := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
        obtain ⟨h, hh⟩ := hsurj_orb k
        exact Finset.mem_image.mpr ⟨h, Finset.mem_univ _, hh⟩
      have hinjK : Function.Injective (fun k : K => k.1 * (a * b) * k.1⁻¹) := by
        intro k1 k2 heq
        dsimp only at heq
        apply Subtype.ext
        have h1 : k2.1⁻¹ * k1.1 = 1 := hCKab _ (K.mul_mem (K.inv_mem k2.2) k1.2) (by
          calc (k2.1⁻¹ * k1.1) * (a * b) * (k2.1⁻¹ * k1.1)⁻¹
              = k2.1⁻¹ * (k1.1 * (a * b) * k1.1⁻¹) * k2.1 := by group
          _ = k2.1⁻¹ * (k2.1 * (a * b) * k2.1⁻¹) * k2.1 := by rw [heq]
          _ = a * b := by group)
        exact (eq_of_inv_mul_eq_one h1).symm
      have hcard_orbK : orbK.card = 6 := by
        rw [Finset.card_image_of_injective _ hinjK, Finset.card_univ, ← Nat.card_eq_fintype_card, hK6]
      have hcard_orbH : orbH.card ≤ 3 := by
        calc orbH.card ≤ (Finset.univ : Finset H).card := Finset.card_image_le
        _ = Nat.card H := by rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
        _ = 3 := hHcard3
      have hle := Finset.card_le_card hsubKH
      omega
    · have hMq_eq : H.map f1 = M1.map f1 :=
        subgroup_eq_of_le_of_card_ge (Subgroup.map_mono hHM1) (by omega)
      have hcomap := congrArg (Subgroup.comap f1) hMq_eq
      change (H.map (QuotientGroup.mk' K1)).comap (QuotientGroup.mk' K1) =
          (M1.map (QuotientGroup.mk' K1)).comap (QuotientGroup.mk' K1) at hcomap
      rw [QuotientGroup.comap_map_mk', QuotientGroup.comap_map_mk',
        sup_eq_right.mpr M1.normalCore_le, sup_comm] at hcomap
      exact hcomap
  have hN1_supH : L1.N ⊔ H = ⊤ := by
    have h1 : L1.N ⊔ H = L1.N ⊔ (M1.normalCore ⊔ H) := by
      rw [← sup_assoc, sup_eq_left.mpr L1.hKN]
    rw [h1, sup_comm (a := M1.normalCore), hHK1, L1.hNM_sup]
  exact ⟨L1.N, L1.hNnorm, hN1_comm, hN1_supH⟩

lemma nonabelian_implies_abelian_normal_supplement {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    (hcardG : Nat.card G ≤ 100) {H M1 M2 : Subgroup G}
    (hM1 : IsCoatom M1) (hHM1 : H ≤ M1) (hnM1 : ¬ M1.Normal)
    (hM2 : IsCoatom M2) (hHM2 : H ≤ M2) (hnM2 : ¬ M2.Normal)
    (hne : M1 ≠ M2) (hdouble : DoubleCosetCond H)
    (L1 : CoatomLiftData M1) (L2 : CoatomLiftData M2)
    (hnc1 : ¬ ∀ a ∈ M1, ∀ b ∈ M1, a * b * a⁻¹ * b⁻¹ ∈ M1.normalCore) :
    ∃ A : Subgroup G, A.Normal ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ A ⊔ H = ⊤ := by
  have hle33_1 : M1.normalCore.index ≤ 33 :=
    index_core_le_33 hcardG hM1 hHM1 hnM1 hM2 hHM2 hnM2 hne hdouble L1 L2
  have hle33_2 : M2.normalCore.index ≤ 33 :=
    index_core_le_33 hcardG hM2 hHM2 hnM2 hM1 hHM1 hnM1 hne.symm hdouble L2 L1
  obtain ⟨hM1_4, hN1_6, hK1_24⟩ := (liftData_abelian_or_24 L1 hle33_1).resolve_left hnc1
  have hnot21 : ¬ M2.normalCore ≤ M1.normalCore :=
    cores_incomparable hcardG hM1 hHM1 hnM1 hM2 hHM2 hnM2 hne hdouble
  have hnot12 : ¬ M1.normalCore ≤ M2.normalCore :=
    cores_incomparable hcardG hM2 hHM2 hnM2 hM1 hHM1 hnM1 hne.symm hdouble
  have hN1le : L1.N ≤ M1.normalCore ⊔ M2.normalCore :=
    sup_comm (a := M1.normalCore) (b := M2.normalCore) ▸ L1.hN_min M2.normalCore inferInstance hnot21
  have hN2le : L2.N ≤ M1.normalCore ⊔ M2.normalCore :=
    L2.hN_min M1.normalCore inferInstance hnot12
  have hsup_dvd6 : (M1.normalCore ⊔ M2.normalCore).index ∣ 6 :=
    hN1_6 ▸ Subgroup.index_dvd_of_le hN1le
  have hmul := index_sup_mul_index_inf M1.normalCore M2.normalCore
  rw [hK1_24] at hmul
  have hinf_le100 : (M1.normalCore ⊓ M2.normalCore).index ≤ 100 :=
    (Nat.le_of_dvd Nat.card_pos (Subgroup.index_dvd_card _)).trans hcardG
  have hK2_ge6 : 6 ≤ M2.normalCore.index := by
    have := L2.hKidx; have := L2.hM_ge3; have := L2.hN_ge2; nlinarith
  have hsup_le6 : (M1.normalCore ⊔ M2.normalCore).index ≤ 6 := Nat.le_of_dvd (by decide) hsup_dvd6
  have hsup_pos : 0 < (M1.normalCore ⊔ M2.normalCore).index := Nat.card_pos
  have hsup_ne1 : (M1.normalCore ⊔ M2.normalCore).index ≠ 1 := by
    intro h1; rw [h1, one_mul] at hmul; nlinarith
  have hsup_ne3 : (M1.normalCore ⊔ M2.normalCore).index ≠ 3 := by
    intro h3
    have _ : L1.N.Normal := L1.hNnorm
    let g := QuotientGroup.mk' L1.N
    have hg : Function.Surjective g := QuotientGroup.mk'_surjective L1.N
    have hGN6 : Nat.card (G ⧸ L1.N) = 6 := by rw [← Subgroup.index_eq_card, hN1_6]
    have hGN_nc : ¬ ∀ x y : G ⧸ L1.N, x * y = y * x := by
      intro hcomm
      apply hnc1
      intro a ha b hb
      have h1 : g (a * b * a⁻¹ * b⁻¹) = 1 := by
        simp only [map_mul, map_inv]
        rw [hcomm (g a) (g b)]; group
      have hmemN : a * b * a⁻¹ * b⁻¹ ∈ L1.N := (QuotientGroup.eq_one_iff _).mp h1
      have hmemM : a * b * a⁻¹ * b⁻¹ ∈ M1 :=
        M1.mul_mem (M1.mul_mem (M1.mul_mem ha hb) (M1.inv_mem ha)) (M1.inv_mem hb)
      exact L1.hNM_inf ▸ ⟨hmemN, hmemM⟩
    let Z : Subgroup (G ⧸ L1.N) := (M1.normalCore ⊔ M2.normalCore).map g
    have _ : Z.Normal := (inferInstance : (M1.normalCore ⊔ M2.normalCore).Normal).map g hg
    have hZidx : Z.index = 3 := by
      have hback : Z.comap g = M1.normalCore ⊔ M2.normalCore := by
        change ((M1.normalCore ⊔ M2.normalCore).map (QuotientGroup.mk' L1.N)).comap (QuotientGroup.mk' L1.N) = _
        rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr hN1le]
      have h := Subgroup.index_comap_of_surjective Z hg
      rw [hback, h3] at h; exact h.symm
    have hZ2 : Nat.card Z = 2 := by
      have h := Subgroup.index_mul_card Z
      rw [hZidx, hGN6] at h; omega
    exact not_normal_card_2_of_noncomm_card_6 hGN6 hGN_nc Z hZ2
  have hsup_26 : (M1.normalCore ⊔ M2.normalCore).index = 2 ∨ (M1.normalCore ⊔ M2.normalCore).index = 6 := by
    interval_cases h : (M1.normalCore ⊔ M2.normalCore).index <;> omega
  rcases hsup_26 with hsup2 | hsup6
  · exact nonabelian_case_sup2 hcardG hHM1 hHM2 hnM2 hdouble L1 L2 hM1_4 hN1_6 hK1_24 hN1le hN2le hsup2
  · exact nonabelian_case_sup6 hcardG hHM1 hHM2 hdouble L1 L2 hnc1 hM1_4 hN1_6 hK1_24 hle33_2 hN1le hN2le hsup6

lemma finale_all_abelian {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    {H : Subgroup G} (hgen : ∃ x : G, H ⊔ Subgroup.zpowers x = ⊤) (hdouble : DoubleCosetCond H)
    (hR : (⨅ (M : Subgroup G) (_ : IsCoatom M ∧ H ≤ M), M.normalCore) = ⊥)
    (L : ∀ M : Subgroup G, IsCoatom M → H ≤ M → ¬ M.Normal → CoatomLiftData M)
    (hall_comm : ∀ M : Subgroup G, (hM : IsCoatom M) → (hHM : H ≤ M) → (hnM : ¬ M.Normal) →
      ∀ a ∈ M, ∀ b ∈ M, a * b * a⁻¹ * b⁻¹ ∈ M.normalCore) :
    ∃ A : Subgroup G, A.Normal ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ A ⊔ H = ⊤ := by
  classical
  let _ : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  let S : Finset (Subgroup G) := Finset.univ.filter (fun M : Subgroup G => IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal)
  let Nof : Subgroup G → Subgroup G := fun M =>
    if h : IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal then (L M h.1 h.2.1 h.2.2).N else ⊤
  have hNof_norm : ∀ M : Subgroup G, (Nof M).Normal := fun M => by
    dsimp only [Nof]
    split_ifs with h
    · exact (L M h.1 h.2.1 h.2.2).hNnorm
    · infer_instance
  let A : Subgroup G := ⨅ M ∈ S, Nof M
  have hAnorm : A.Normal :=
    Subgroup.normal_iInf_normal fun M => Subgroup.normal_iInf_normal fun _ => hNof_norm M
  -- A is abelian (since [A, A] ≤ R = ⊥!)
  have hAcomm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
    intro a ha b hb
    have hmemR : a * b * a⁻¹ * b⁻¹ ∈ ⨅ (M : Subgroup G) (_ : IsCoatom M ∧ H ≤ M), M.normalCore := by
      refine Subgroup.mem_iInf.mpr fun M => Subgroup.mem_iInf.mpr fun ⟨hM, hHM⟩ => ?_
      by_cases hMn : M.Normal
      · have : M.normalCore = M := le_antisymm M.normalCore_le (Subgroup.normal_le_normalCore.mpr le_rfl)
        rw [this]
        exact comm_of_normal_coatom hM a b
      · have hMS : M ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM, hHM, hMn⟩
        have haN : a ∈ (L M hM hHM hMn).N := by
          have := Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp ha M) hMS
          simpa [Nof, hM, hHM, hMn] using this
        have hbN : b ∈ (L M hM hHM hMn).N := by
          have := Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hb M) hMS
          simpa [Nof, hM, hHM, hMn] using this
        exact (L M hM hHM hMn).hN_comm_mod a haN b hbN
    rw [hR, Subgroup.mem_bot] at hmemR
    calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
    _ = 1 * (b * a) := by rw [hmemR]
    _ = b * a := one_mul _
  -- [G, G] ≤ A!
  have hGcomm_A : ∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ A := by
    intro a b
    refine Subgroup.mem_iInf.mpr fun M => Subgroup.mem_iInf.mpr fun hMS => ?_
    obtain ⟨hM, hHM, hMn⟩ := (Finset.mem_filter.mp hMS).2
    simpa [Nof, hM, hHM, hMn] using
      liftData_comm_G_mod_N (L M hM hHM hMn) (hall_comm M hM hHM hMn) a b
  -- For any T ⊆ S, A ⊔ (⨅ M ∈ T, M) = ⊤ (by Finset induction!)
  have hAK_ind : ∀ T : Finset (Subgroup G), T ⊆ S → A ⊔ (⨅ M ∈ T, M) = ⊤ := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert M T hMT ih =>
      intro hsub
      have hTS : T ⊆ S := (Finset.subset_insert M T).trans hsub
      have hMS : M ∈ S := hsub (Finset.mem_insert_self M T)
      obtain ⟨hM, hHM, hMn⟩ := (Finset.mem_filter.mp hMS).2
      let KT : Subgroup G := ⨅ M' ∈ T, M'
      have hAKT : A ⊔ KT = ⊤ := ih hTS
      have hHKT : H ≤ KT := le_iInf fun M' => le_iInf fun hM' => (Finset.mem_filter.mp (hTS hM')).2.2.1
      have hHKM : H ⊔ M.normalCore = M :=
        liftData_comm_imp_H (L M hM hHM hMn) hHM hdouble (hall_comm M hM hHM hMn)
      -- Show A ⊓ KT is normal in G!
      have hAKT_norm : (A ⊓ KT).Normal := by
        by_cases hTe : T = ∅
        · have hKT_top : KT = ⊤ := by simp [KT, hTe]
          rw [hKT_top, inf_top_eq]
          exact hAnorm
        · have heq : A ⊓ KT = ⨅ M' ∈ T, A ⊓ M'.normalCore := by
            ext x
            simp only [Subgroup.mem_inf, KT, Subgroup.mem_iInf]
            constructor
            · rintro ⟨hxA, hxT⟩ M' hM'T
              obtain ⟨hM'c, hHM', hM'n⟩ := (Finset.mem_filter.mp (hTS hM'T)).2
              have hxN' : x ∈ (L M' hM'c hHM' hM'n).N := by
                have := Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hxA M') (hTS hM'T)
                simpa [Nof, hM'c, hHM', hM'n] using this
              have hinf := (L M' hM'c hHM' hM'n).hNM_inf
              refine ⟨hxA, ?_⟩
              rw [← hinf]
              exact ⟨hxN', hxT M' hM'T⟩
            · intro h
              obtain ⟨M0, hM0⟩ := Finset.nonempty_iff_ne_empty.mpr hTe
              exact ⟨(h M0 hM0).1, fun M' hM' => M'.normalCore_le (h M' hM').2⟩
          rw [heq]
          exact Subgroup.normal_iInf_normal fun M' => Subgroup.normal_iInf_normal fun _ => inferInstance
      have hgoal_eq : (⨅ M' ∈ insert M T, M') = KT ⊓ M := by
        ext x
        simp only [Finset.mem_insert, Subgroup.mem_iInf, Subgroup.mem_inf, KT]
        constructor
        · intro hx
          exact ⟨fun M' hM' => hx M' (Or.inr hM'), hx M (Or.inl rfl)⟩
        · rintro ⟨h1, h2⟩ M' (rfl | hM')
          · exact h2
          · exact h1 M' hM'
      rw [hgoal_eq]
      by_cases hleK : A ⊓ KT ≤ M.normalCore
      · -- Case (b): KT.map (mk' K_M) is abelian, contains coatom M / K_M, ≠ ⊤ -> KT ≤ M!
        let f := QuotientGroup.mk' M.normalCore
        have hf : Function.Surjective f := QuotientGroup.mk'_surjective M.normalCore
        have hKT_comm : ∀ x ∈ KT.map f, ∀ y ∈ KT.map f, x * y = y * x := by
          rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
          have hmem : x * y * x⁻¹ * y⁻¹ ∈ A ⊓ KT :=
            ⟨hGcomm_A x y, KT.mul_mem (KT.mul_mem (KT.mul_mem hx hy) (KT.inv_mem hx)) (KT.inv_mem hy)⟩
          have h1 : f (x * y * x⁻¹ * y⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr (hleK hmem)
          simp only [map_mul, map_inv] at h1
          calc f x * f y = (f x * f y * (f x)⁻¹ * (f y)⁻¹) * (f y * f x) := by group
          _ = 1 * (f y * f x) := by rw [h1]
          _ = f y * f x := one_mul _
        have hKT_ne_top : KT.map f ≠ ⊤ := by
          intro htop
          apply hMn
          constructor
          intro m hm g
          have hgm : f g * f m = f m * f g :=
            hKT_comm (f g) (htop ▸ trivial) (f m) (htop ▸ trivial)
          have h1 : f (g * m * g⁻¹ * m⁻¹) = 1 := by
            simp only [map_mul, map_inv]; rw [hgm]; group
          have hmem : g * m * g⁻¹ * m⁻¹ ∈ M := M.normalCore_le ((QuotientGroup.eq_one_iff _).mp h1)
          have h2 := M.mul_mem hmem hm
          simpa [mul_assoc] using h2
        have hMleKT : M.map f ≤ KT.map f := by
          have : M.map f = H.map f := by
            have h1 : M.map f = (H ⊔ M.normalCore).map f := congrArg (Subgroup.map f) hHKM.symm
            rw [h1, Subgroup.map_sup]
            have hKbot : M.normalCore.map f = ⊥ := by
              rw [eq_bot_iff]; rintro _ ⟨x, hx, rfl⟩
              exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr hx)
            rw [hKbot, sup_bot_eq]
          rw [this]; exact Subgroup.map_mono hHKT
        have hMq_coatom : IsCoatom (M.map f) := coatom_map_quotient M.normalCore_le hM
        have hKT_le_M : KT.map f ≤ M.map f := (isCoatom_iff_ge_of_le.mp hMq_coatom).2 _ hKT_ne_top hMleKT
        have hKTleM : KT ≤ M := by
          intro x hx
          have hfx : f x ∈ M.map f := hKT_le_M (Subgroup.mem_map_of_mem f hx)
          rcases hfx with ⟨m, hm, hmx⟩
          have h1 : f (m⁻¹ * x) = 1 := by rw [map_mul, map_inv, hmx, inv_mul_cancel]
          have hK : m⁻¹ * x ∈ M.normalCore := (QuotientGroup.eq_one_iff _).mp h1
          have : x = m * (m⁻¹ * x) := by group
          rw [this]; exact M.mul_mem hm (M.normalCore_le hK)
        rwa [inf_eq_left.mpr hKTleM]
      · -- Case (a): N_M ≤ (A ⊓ KT) ⊔ K_M, so KT ≤ (A ⊓ KT) ⊔ (KT ⊓ M) ≤ A ⊔ (KT ⊓ M)!
        have hNMle : (L M hM hHM hMn).N ≤ (A ⊓ KT) ⊔ M.normalCore :=
          (L M hM hHM hMn).hN_min (A ⊓ KT) hAKT_norm hleK
        have htop_eq : (A ⊓ KT) ⊔ M = ⊤ := by
          rw [eq_top_iff, ← (L M hM hHM hMn).hNM_sup]
          refine sup_le (hNMle.trans (sup_le le_sup_left (M.normalCore_le.trans le_sup_right))) le_sup_right
        have hKTle : KT ≤ A ⊔ (KT ⊓ M) := by
          intro x hx
          have hx_mul : x ∈ ((A ⊓ KT : Subgroup G) : Set G) * (M : Set G) := by
            rw [← Subgroup.normal_mul (A ⊓ KT) M, htop_eq]; trivial
          rcases hx_mul with ⟨a, ha, m, hm, rfl⟩
          have hmKT : m ∈ KT := by
            have := KT.mul_mem (KT.inv_mem ha.2) hx
            simpa [mul_assoc] using this
          exact Subgroup.mul_mem _ ((le_sup_left : A ≤ A ⊔ (KT ⊓ M)) ha.1)
            ((le_sup_right : KT ⊓ M ≤ A ⊔ (KT ⊓ M)) ⟨hmKT, hm⟩)
        rw [eq_top_iff, ← hAKT]
        exact sup_le le_sup_left hKTle
  let K : Subgroup G := ⨅ M ∈ S, M
  let L0 : Subgroup G := ⨅ M ∈ S, M.normalCore
  have hAK_top : A ⊔ K = ⊤ := hAK_ind S Finset.Subset.rfl
  have hHK : H ≤ K := le_iInf fun M => le_iInf fun hMS => (Finset.mem_filter.mp hMS).2.2.1
  have hAK_inf : A ⊓ K = L0 := by
    ext x
    simp only [Subgroup.mem_inf, A, K, L0, Subgroup.mem_iInf]
    constructor
    · rintro ⟨hxA, hxK⟩ M hMS
      obtain ⟨hM, hHM, hMn⟩ := (Finset.mem_filter.mp hMS).2
      have hxN : x ∈ (L M hM hHM hMn).N := by
        simpa [Nof, hM, hHM, hMn] using hxA M hMS
      exact (L M hM hHM hMn).hNM_inf ▸ ⟨hxN, hxK M hMS⟩
    · intro hx
      refine ⟨fun M hMS => ?_, fun M hMS => M.normalCore_le (hx M hMS)⟩
      obtain ⟨hM, hHM, hMn⟩ := (Finset.mem_filter.mp hMS).2
      simpa [Nof, hM, hHM, hMn] using (L M hM hHM hMn).hKN (hx M hMS)
  have hL0A : L0 ≤ A := hAK_inf ▸ inf_le_left
  -- Write x0 = a * k with a ∈ A, k ∈ K!
  obtain ⟨x0, hx0⟩ := hgen
  have hx0_mul : x0 ∈ (A : Set G) * (K : Set G) := by
    rw [← Subgroup.normal_mul A K, hAK_top]; trivial
  rcases hx0_mul with ⟨a, haA, k, hkK, rfl⟩
  have ha_not_K : ∀ M ∈ S, a ∉ M.normalCore := by
    intro M hMS haKM
    obtain ⟨hM, hHM, _⟩ := (Finset.mem_filter.mp hMS).2
    have hakM : a * k ∈ M := M.mul_mem (M.normalCore_le haKM) (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hkK M) hMS)
    exact hM.ne_top (top_le_iff.mp (hx0 ▸ sup_le hHM (Subgroup.zpowers_le.mpr hakM)))
  -- Prove K ≤ A ⊔ H using DoubleCosetCond H on K and a!
  have hKle : K ≤ A ⊔ H := by
    intro y hyK
    obtain ⟨h, hhH, y', hy'K, heq⟩ := doubleCosetCond_mul_mem hHK hdouble a y hyK
    let z : G := h⁻¹ * y
    have hzK : z ∈ K := K.mul_mem (K.inv_mem (hHK hhH)) hyK
    have hcomm_za : z⁻¹ * a⁻¹ * z * a ∈ L0 := by
      rw [← hAK_inf]
      refine ⟨A.mul_mem (hAnorm.conj_mem' a⁻¹ (A.inv_mem haA) z) haA, ?_⟩
      have h1 : z⁻¹ * a⁻¹ * z * a = z⁻¹ * y' := by
        have hza : z * a = a * y' := by
          calc z * a = h⁻¹ * (y * a) := by simp only [z]; group
          _ = h⁻¹ * (h * a * y') := by rw [heq]
          _ = a * y' := by group
        calc
          z⁻¹ * a⁻¹ * z * a = z⁻¹ * a⁻¹ * (z * a) := by group
          _ = z⁻¹ * a⁻¹ * (a * y') := by rw [hza]
          _ = z⁻¹ * y' := by group
      rw [h1]
      exact K.mul_mem (K.inv_mem hzK) hy'K
    have hzL0 : z ∈ L0 := by
      refine Subgroup.mem_iInf.mpr fun M => Subgroup.mem_iInf.mpr fun hMS => ?_
      obtain ⟨hM, hHM, hMn⟩ := (Finset.mem_filter.mp hMS).2
      have haN : a ∈ (L M hM hHM hMn).N := by
        simpa [Nof, hM, hHM, hMn] using Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp haA M) hMS
      have hzM : z ∈ M := Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hzK M) hMS
      have hfix : z⁻¹ * a⁻¹ * z * a ∈ M.normalCore :=
        Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hcomm_za M) hMS
      exact liftData_comm_free (L M hM hHM hMn) (hall_comm M hM hHM hMn) haN (ha_not_K M hMS) hzM hfix
    have hy_eq : y = h * z := by simp only [z]; group
    rw [hy_eq]
    exact Subgroup.mul_mem _ ((le_sup_right : H ≤ A ⊔ H) hhH) ((le_sup_left : A ≤ A ⊔ H) (hL0A hzL0))
  refine ⟨A, hAnorm, hAcomm, ?_⟩
  rw [eq_top_iff, ← hAK_top]
  exact sup_le le_sup_left hKle

/-! ### Section 6: Strong Induction and OMA.solution -/

lemma main_le_100 : ∀ n ≤ 100, ∀ (G : Type) [Group G] [Finite G],
    Nat.card G = n → ∀ (H : Subgroup G), H ≠ ⊤ →
    (∃ x : G, H ⊔ Subgroup.zpowers x = ⊤) → DoubleCosetCond H →
    ∃ x : G, ∀ M : Subgroup G, IsCoatom M → H ≤ M → ∀ p : G ⧸ M, x • p ≠ p := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn100 G _ _ hcard H hH hgen hdouble
    -- Branch 1: all coatoms above H are normal
    by_cases hnorm : ∀ M : Subgroup G, IsCoatom M → H ≤ M → M.Normal
    · exact branch1_all_normal hgen hnorm
    -- Branch 2: R = ⋂_{M ≥ H coatom} M.normalCore ≠ ⊥ -> quotient and induct!
    let R : Subgroup G := ⨅ (M : Subgroup G) (_ : IsCoatom M ∧ H ≤ M), M.normalCore
    have hRnorm : R.Normal :=
      Subgroup.normal_iInf_normal fun M => Subgroup.normal_iInf_normal fun _ => inferInstance
    by_cases hRne : R ≠ ⊥
    · let f := QuotientGroup.mk' R
      have hf : Function.Surjective f := QuotientGroup.mk'_surjective R
      have hR_gt1 : 1 < Nat.card R := by
        have _ : Nontrivial R := by
          by_contra hnt; rw [not_nontrivial_iff_subsingleton] at hnt
          apply hRne; ext x; simp only [Subgroup.mem_bot]
          exact ⟨fun hx => congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : R) 1),
            fun hx => hx ▸ R.one_mem⟩
        exact Finite.one_lt_card
      have hQ_lt : Nat.card (G ⧸ R) < n := by
        have hmul := Subgroup.index_mul_card R
        rw [Subgroup.index_eq_card, hcard] at hmul
        have hpos : 0 < Nat.card (G ⧸ R) := Nat.card_pos
        nlinarith
      have hHq_ne : H.map f ≠ ⊤ := by
        rcases IsCoatomic.eq_top_or_exists_le_coatom H with ht | ⟨M, hM, hHM⟩
        · exact absurd ht hH
        · have hRM : R ≤ M := (iInf_le_of_le M (iInf_le_of_le ⟨hM, hHM⟩ le_rfl)).trans M.normalCore_le
          have hMq : IsCoatom (M.map f) := coatom_map_quotient hRM hM
          intro ht
          exact hMq.ne_top (top_le_iff.mp (ht ▸ Subgroup.map_mono hHM))
      have hHq_gen : ∃ y : G ⧸ R, H.map f ⊔ Subgroup.zpowers y = ⊤ := by
        obtain ⟨x, hx⟩ := hgen
        refine ⟨f x, ?_⟩
        have he := congrArg (Subgroup.map f) hx
        simpa only [Subgroup.map_sup, MonoidHom.map_zpowers, Subgroup.map_top_of_surjective f hf] using he
      obtain ⟨y, hy⟩ := ih (Nat.card (G ⧸ R)) hQ_lt (by omega) (G ⧸ R) rfl (H.map f)
        hHq_ne hHq_gen (doubleCosetCond_map f hf hdouble)
      obtain ⟨x, rfl⟩ := hf y
      refine ⟨x, fun M hM hHM p hp => ?_⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
      have hmem : g⁻¹ * x * g ∈ M := (fixed_coset_iff M x g).mp hp
      have hRM : R ≤ M := (iInf_le_of_le M (iInf_le_of_le ⟨hM, hHM⟩ le_rfl)).trans M.normalCore_le
      have hfix' : f x • (QuotientGroup.mk (f g) : (G ⧸ R) ⧸ M.map f) = QuotientGroup.mk (f g) := by
        rw [fixed_coset_iff]
        have h1 : (f g)⁻¹ * f x * f g = f (g⁻¹ * x * g) := by simp [map_mul, map_inv]
        rw [h1]
        exact Subgroup.mem_map_of_mem f hmem
      exact hy (M.map f) (coatom_map_quotient hRM hM) (Subgroup.map_mono hHM) _ hfix'
    · push Not at hRne
      push Not at hnorm
      obtain ⟨M1, hM1, hHM1, hnM1⟩ := hnorm
      -- Branch 3: unique non-normal coatom above H
      by_cases huniq : ∀ M : Subgroup G, IsCoatom M → H ≤ M → ¬ M.Normal → M = M1
      · exact branch3_unique_nonnormal hM1 hHM1 hnM1 huniq hgen hdouble
      push Not at huniq
      obtain ⟨M2, hM2, hHM2, hnM2, hne21⟩ := huniq
      -- Branch 4: if there exists an abelian normal supplement A with A ⊔ H = ⊤, done!
      -- We show that in fact such an abelian normal supplement ALWAYS exists when |G| ≤ 100 and M1 ≠ M2!
      have hsolv : Group.IsSolvable G := by
        rcases isSolvable_or_simple_60 n hn100 G hcard with hsol | ⟨hsimp, h60⟩
        · exact hsol
        · exact absurd (simple_60_contradiction h60 hM1 hHM1 hnM1 hM2 hHM2 hnM2 hne21.symm hdouble) id
      let L : ∀ M : Subgroup G, IsCoatom M → H ≤ M → ¬ M.Normal → CoatomLiftData M :=
        fun M hM _ hnM => Classical.choice (exists_coatomLiftData hM hnM)
      have hex_A : ∃ A : Subgroup G, A.Normal ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ A ⊔ H = ⊤ := by
        by_cases hall_comm : ∀ M : Subgroup G, (hM : IsCoatom M) → (hHM : H ≤ M) → (hnM : ¬ M.Normal) →
            ∀ a ∈ M, ∀ b ∈ M, a * b * a⁻¹ * b⁻¹ ∈ M.normalCore
        · exact finale_all_abelian hgen hdouble hRne L hall_comm
        · push Not at hall_comm
          obtain ⟨Ma, hMa, hHMa, hnMa, hnca⟩ := hall_comm
          have hother : ∃ Mb : Subgroup G, IsCoatom Mb ∧ H ≤ Mb ∧ ¬ Mb.Normal ∧ Ma ≠ Mb := by
            by_cases h1 : Ma = M1
            · exact ⟨M2, hM2, hHM2, hnM2, h1 ▸ hne21.symm⟩
            · exact ⟨M1, hM1, hHM1, hnM1, h1⟩
          obtain ⟨Mb, hMb, hHMb, hnMb, hneab⟩ := hother
          exact nonabelian_implies_abelian_normal_supplement (hcard ▸ hn100)
            hMa hHMa hnMa hMb hHMb hnMb hneab hdouble
            (L Ma hMa hHMa hnMa) (L Mb hMb hHMb hnMb)
            (fun hc => by rcases hnca with ⟨a, ha, b, hb, hnot⟩; exact hnot (hc a ha b hb))
      obtain ⟨A, hAnorm, hAcomm, hAsup⟩ := hex_A
      exact branch4_abelian_normal_supplement hAcomm hAsup hgen

end OMA_mo292721_R2_H2_R1_H1

theorem OMA.solution : OMA.R_mo_292721_R2_H2_R1.H1 := by
  intro G _ _ H hle100 hH _ _ hgen hdouble
  exact OMA_mo292721_R2_H2_R1_H1.main_le_100 (Nat.card G) hle100 G rfl H hH hgen hdouble


