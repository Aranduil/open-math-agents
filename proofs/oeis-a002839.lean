-- Credit: @GusEllerm
import OMAStatements.S_oeis_a002839

namespace OMA.A002839.Core

def SameOrbit {α : Type*} (π : Equiv.Perm α) (x y : α) : Prop :=
  ∃ k : ℤ, (π ^ k) x = y

lemma sameOrbit_equivalence {α : Type*} (π : Equiv.Perm α) :
    Equivalence (SameOrbit π) where
  refl x := ⟨0, by simp⟩
  symm := by
    rintro x y ⟨k, rfl⟩
    exact ⟨-k, by rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl⟩
  trans := by
    rintro x y z ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
    exact ⟨k₂ + k₁, by rw [zpow_add, Equiv.Perm.mul_apply]⟩

def orbitSetoid {α : Type*} (π : Equiv.Perm α) : Setoid α :=
  ⟨SameOrbit π, sameOrbit_equivalence π⟩

abbrev OrbitSet {α : Type*} (π : Equiv.Perm α) : Type _ :=
  Quotient (orbitSetoid π)

noncomputable def numOrbits {α : Type*} (π : Equiv.Perm α) : ℕ :=
  Nat.card (OrbitSet π)

structure LabeledMap (m : ℕ) where
  hm : 0 < m
  α : Equiv.Perm (Fin (2 * m))
  σ : Equiv.Perm (Fin (2 * m))
  α_invol : ∀ d, α (α d) = d
  α_fpfree : ∀ d, α d ≠ d
  connected : ∀ d₁ d₂ : Fin (2 * m),
    Relation.ReflTransGen (fun a b => b = α a ∨ b = σ a) d₁ d₂
  planar : numOrbits σ + numOrbits (σ * α) = m + 2

def rootDart {m : ℕ} (M : LabeledMap m) : Fin (2 * m) :=
  ⟨0, by have := M.hm; omega⟩

abbrev Vertex {m : ℕ} (M : LabeledMap m) : Type := OrbitSet M.σ

def vertexOf {m : ℕ} (M : LabeledMap m) (d : Fin (2 * m)) : Vertex M :=
  Quotient.mk (orbitSetoid M.σ) d

abbrev Face {m : ℕ} (M : LabeledMap m) : Type := OrbitSet (M.σ * M.α)

def faceOf {m : ℕ} (M : LabeledMap m) (d : Fin (2 * m)) : Face M :=
  Quotient.mk (orbitSetoid (M.σ * M.α)) d

noncomputable def rootFaceDeg {m : ℕ} (M : LabeledMap m) : ℕ :=
  Nat.card {d : Fin (2 * m) // faceOf M d = faceOf M (rootDart M)}

def underlyingGraph {m : ℕ} (M : LabeledMap m) : SimpleGraph (Vertex M) where
  Adj u v := u ≠ v ∧ ∃ d : Fin (2 * m), vertexOf M d = u ∧ vertexOf M (M.α d) = v
  symm := ⟨by
    rintro u v ⟨hne, d, rfl, rfl⟩
    exact ⟨hne.symm, M.α d, rfl, by rw [M.α_invol]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def IsTwoConnected {m : ℕ} (M : LabeledMap m) : Prop :=
  2 ≤ m ∧
  (∀ d : Fin (2 * m), vertexOf M d ≠ vertexOf M (M.α d)) ∧
  (∀ w : Vertex M, ((underlyingGraph M).induce {v : Vertex M | v ≠ w}).Connected)

def IsBlockMap {m : ℕ} (M : LabeledMap m) : Prop :=
  m = 1 ∨ IsTwoConnected M

def IsThreeConnected {m : ℕ} (M : LabeledMap m) : Prop :=
  4 ≤ numOrbits M.σ ∧
  (∀ d : Fin (2 * m), vertexOf M d ≠ vertexOf M (M.α d)) ∧
  (∀ d₁ d₂ : Fin (2 * m), vertexOf M d₁ = vertexOf M d₂ →
    vertexOf M (M.α d₁) = vertexOf M (M.α d₂) → d₁ = d₂) ∧
  (∀ u v : Vertex M, ((underlyingGraph M).induce {w : Vertex M | w ≠ u ∧ w ≠ v}).Connected)

def HasInteriorPatchB {m : ℕ} (M : LabeledMap m) : Prop :=
  ∃ v : Fin 7 → Vertex M, Function.Injective v ∧
    (∀ k : Fin 4,
      v ⟨k.val + 3, by omega⟩ ≠ vertexOf M (rootDart M) ∧
      v ⟨k.val + 3, by omega⟩ ≠ vertexOf M (M.α (rootDart M))) ∧
    (∀ w, (underlyingGraph M).Adj (v 3) w ↔ w = v 0 ∨ w = v 1 ∨ w = v 4) ∧
    (∀ w, (underlyingGraph M).Adj (v 4) w ↔ w = v 0 ∨ w = v 1 ∨ w = v 3 ∨ w = v 5) ∧
    (∀ w, (underlyingGraph M).Adj (v 5) w ↔ w = v 0 ∨ w = v 2 ∨ w = v 4 ∨ w = v 6) ∧
    (∀ w, (underlyingGraph M).Adj (v 6) w ↔ w = v 0 ∨ w = v 2 ∨ w = v 5)

def MapIso {m : ℕ} (M₁ M₂ : LabeledMap m) : Prop :=
  ∃ π : Equiv.Perm (Fin (2 * m)),
    π (rootDart M₁) = rootDart M₂ ∧
    (∀ d, π (M₁.α d) = M₂.α (π d)) ∧
    (∀ d, π (M₁.σ d) = M₂.σ (π d))

lemma mapIso_equivalence (m : ℕ) : Equivalence (@MapIso m) where
  refl M := ⟨1, rfl, fun _ => rfl, fun _ => rfl⟩
  symm := by
    rintro M₁ M₂ ⟨π, h0, hα, hσ⟩
    refine ⟨π.symm, ?_, ?_, ?_⟩
    · rw [← h0, Equiv.symm_apply_apply]
    · intro d
      apply π.injective
      rw [Equiv.apply_symm_apply, hα, Equiv.apply_symm_apply]
    · intro d
      apply π.injective
      rw [Equiv.apply_symm_apply, hσ, Equiv.apply_symm_apply]
  trans := by
    rintro M₁ M₂ M₃ ⟨π₁, h01, hα1, hσ1⟩ ⟨π₂, h02, hα2, hσ2⟩
    refine ⟨π₁.trans π₂, ?_, ?_, ?_⟩
    · simp [h01, h02]
    · intro d; simp [hα1, hα2]
    · intro d; simp [hσ1, hσ2]

def mapIsoSetoid (m : ℕ) : Setoid (LabeledMap m) :=
  ⟨MapIso, mapIso_equivalence m⟩

abbrev RootedMap (m : ℕ) : Type := Quotient (mapIsoSetoid m)

lemma mapIso_zpow_comm {α : Type*} {π₁ π₂ τ : Equiv.Perm α}
    (h : ∀ x, τ (π₁ x) = π₂ (τ x)) (k : ℤ) (x : α) :
    τ ((π₁ ^ k) x) = (π₂ ^ k) (τ x) := by
  have hconj : τ * π₁ * τ⁻¹ = π₂ := by
    ext y
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
    have := h (τ.symm y)
    simpa using this
  have hpow : (τ * π₁ * τ⁻¹) ^ k = τ * π₁ ^ k * τ⁻¹ := by
    rw [conj_zpow]
  have heq : (π₂ ^ k) (τ x) = (τ * π₁ ^ k * τ⁻¹) (τ x) := by rw [← hpow, hconj]
  rw [heq]
  simp [Equiv.Perm.mul_apply]

lemma mapIso_sameOrbit_σ {m : ℕ} {M₁ M₂ : LabeledMap m} {π : Equiv.Perm (Fin (2 * m))}
    (hσ : ∀ d, π (M₁.σ d) = M₂.σ (π d)) (d₁ d₂ : Fin (2 * m)) :
    SameOrbit M₁.σ d₁ d₂ ↔ SameOrbit M₂.σ (π d₁) (π d₂) := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← mapIso_zpow_comm hσ, hk]⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, π.injective ?_⟩
    rw [mapIso_zpow_comm hσ, hk]

lemma mapIso_sameOrbit_φ {m : ℕ} {M₁ M₂ : LabeledMap m} {π : Equiv.Perm (Fin (2 * m))}
    (hα : ∀ d, π (M₁.α d) = M₂.α (π d)) (hσ : ∀ d, π (M₁.σ d) = M₂.σ (π d))
    (d₁ d₂ : Fin (2 * m)) :
    SameOrbit (M₁.σ * M₁.α) d₁ d₂ ↔ SameOrbit (M₂.σ * M₂.α) (π d₁) (π d₂) := by
  have hφ : ∀ d, π ((M₁.σ * M₁.α) d) = (M₂.σ * M₂.α) (π d) := by
    intro d; simp [Equiv.Perm.mul_apply, hα, hσ]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← mapIso_zpow_comm hφ, hk]⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, π.injective ?_⟩
    rw [mapIso_zpow_comm hφ, hk]

noncomputable def mapIso_vertexEquiv {m : ℕ} {M₁ M₂ : LabeledMap m}
    {π : Equiv.Perm (Fin (2 * m))} (hσ : ∀ d, π (M₁.σ d) = M₂.σ (π d)) :
    Vertex M₁ ≃ Vertex M₂ :=
  Equiv.ofBijective
    (Quotient.lift (fun d => vertexOf M₂ (π d)) fun a b hab =>
      Quotient.sound ((mapIso_sameOrbit_σ hσ a b).mp hab))
    ⟨by
      intro u v huv
      induction u using Quotient.ind with | _ a =>
      induction v using Quotient.ind with | _ b =>
      exact Quotient.sound ((mapIso_sameOrbit_σ hσ a b).mpr (Quotient.exact huv)),
     by
      intro v
      induction v using Quotient.ind with | _ b =>
      exact ⟨vertexOf M₁ (π.symm b), by simp [vertexOf]⟩⟩

lemma mapIso_vertexEquiv_apply {m : ℕ} {M₁ M₂ : LabeledMap m}
    {π : Equiv.Perm (Fin (2 * m))} (hσ : ∀ d, π (M₁.σ d) = M₂.σ (π d)) (d : Fin (2 * m)) :
    mapIso_vertexEquiv hσ (vertexOf M₁ d) = vertexOf M₂ (π d) := rfl

lemma mapIso_adj_iff {m : ℕ} {M₁ M₂ : LabeledMap m} {π : Equiv.Perm (Fin (2 * m))}
    (hα : ∀ d, π (M₁.α d) = M₂.α (π d)) (hσ : ∀ d, π (M₁.σ d) = M₂.σ (π d))
    (u v : Vertex M₁) :
    (underlyingGraph M₁).Adj u v ↔
      (underlyingGraph M₂).Adj (mapIso_vertexEquiv hσ u) (mapIso_vertexEquiv hσ v) := by
  let e := mapIso_vertexEquiv hσ
  constructor
  · rintro ⟨hne, d, rfl, rfl⟩
    refine ⟨fun h => hne (e.injective h), π d, rfl, ?_⟩
    rw [← hα d]
    rfl
  · rintro ⟨hne, d', hd1, hd2⟩
    refine ⟨fun h => hne (congr_arg e h), π.symm d', ?_, ?_⟩
    · apply e.injective
      change vertexOf M₂ (π (π.symm d')) = e u
      rw [Equiv.apply_symm_apply, hd1]
    · apply e.injective
      change vertexOf M₂ (π (M₁.α (π.symm d'))) = e v
      rw [hα, Equiv.apply_symm_apply, hd2]

lemma mapIso_rootFaceDeg {m : ℕ} {M₁ M₂ : LabeledMap m} (h : MapIso M₁ M₂) :
    rootFaceDeg M₁ = rootFaceDeg M₂ := by
  obtain ⟨π, h0, hα, hσ⟩ := h
  unfold rootFaceDeg
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨d, hd⟩ => ⟨π d, by
        rw [← h0]
        exact Quotient.sound ((mapIso_sameOrbit_φ hα hσ d (rootDart M₁)).mp (Quotient.exact hd))⟩
      invFun := fun ⟨d, hd⟩ => ⟨π.symm d, by
        have hd' : SameOrbit (M₂.σ * M₂.α) (π (π.symm d)) (π (rootDart M₁)) := by
          rw [Equiv.apply_symm_apply, h0]; exact Quotient.exact hd
        exact Quotient.sound ((mapIso_sameOrbit_φ hα hσ (π.symm d) (rootDart M₁)).mpr hd')⟩
      left_inv := fun ⟨d, _⟩ => Subtype.ext (π.symm_apply_apply d)
      right_inv := fun ⟨d, _⟩ => Subtype.ext (π.apply_symm_apply d) }

lemma mapIso_isTwoConnected {m : ℕ} {M₁ M₂ : LabeledMap m} (h : MapIso M₁ M₂) :
    IsTwoConnected M₁ ↔ IsTwoConnected M₂ := by
  have hdir : ∀ {A B : LabeledMap m}, MapIso A B → IsTwoConnected A → IsTwoConnected B := by
    rintro A B ⟨π, _, hα, hσ⟩ ⟨hm2, hnl, hconn⟩
    let e := mapIso_vertexEquiv hσ
    refine ⟨hm2, ?_, ?_⟩
    · intro d hloop
      apply hnl (π.symm d)
      apply e.injective
      change vertexOf B (π (π.symm d)) = vertexOf B (π (A.α (π.symm d)))
      rw [hα, Equiv.apply_symm_apply]
      exact hloop
    · intro w
      have hGiso : (underlyingGraph A).induce {v : Vertex A | v ≠ e.symm w} ≃g
          (underlyingGraph B).induce {v : Vertex B | v ≠ w} :=
        { toFun := fun ⟨v, hv⟩ => ⟨e v, fun he => hv (e.injective (by simpa using he))⟩
          invFun := fun ⟨v, hv⟩ => ⟨e.symm v, fun he => hv (e.symm.injective he)⟩
          left_inv := fun ⟨v, _⟩ => Subtype.ext (e.symm_apply_apply v)
          right_inv := fun ⟨v, _⟩ => Subtype.ext (e.apply_symm_apply v)
          map_rel_iff' := by
            intro ⟨a, _⟩ ⟨b, _⟩
            exact (mapIso_adj_iff hα hσ a b).symm }
      exact hGiso.connected_iff.mp (hconn (e.symm w))
  exact ⟨hdir h, hdir ((mapIso_equivalence m).symm h)⟩

lemma mapIso_isBlockMap {m : ℕ} {M₁ M₂ : LabeledMap m} (h : MapIso M₁ M₂) :
    IsBlockMap M₁ ↔ IsBlockMap M₂ := by
  unfold IsBlockMap
  rw [mapIso_isTwoConnected h]

lemma mapIso_isThreeConnected {m : ℕ} {M₁ M₂ : LabeledMap m} (h : MapIso M₁ M₂) :
    IsThreeConnected M₁ ↔ IsThreeConnected M₂ := by
  have hdir : ∀ {A B : LabeledMap m}, MapIso A B → IsThreeConnected A → IsThreeConnected B := by
    rintro A B ⟨π, _, hα, hσ⟩ ⟨h4, hnl, hnp, hconn⟩
    let e := mapIso_vertexEquiv hσ
    refine ⟨by unfold numOrbits at h4 ⊢; rwa [← Nat.card_congr e], ?_, ?_, ?_⟩
    · intro d hloop
      apply hnl (π.symm d)
      apply e.injective
      change vertexOf B (π (π.symm d)) = vertexOf B (π (A.α (π.symm d)))
      rw [hα, Equiv.apply_symm_apply]
      exact hloop
    · intro d₁ d₂ h1 h2
      have h1' : vertexOf A (π.symm d₁) = vertexOf A (π.symm d₂) := by
        apply e.injective
        change vertexOf B (π (π.symm d₁)) = vertexOf B (π (π.symm d₂))
        simpa using h1
      have h2' : vertexOf A (A.α (π.symm d₁)) = vertexOf A (A.α (π.symm d₂)) := by
        apply e.injective
        change vertexOf B (π (A.α (π.symm d₁))) = vertexOf B (π (A.α (π.symm d₂)))
        rw [hα, hα, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact h2
      have heq := hnp (π.symm d₁) (π.symm d₂) h1' h2'
      exact π.symm.injective heq
    · intro u v
      have hGiso : (underlyingGraph A).induce {w : Vertex A | w ≠ e.symm u ∧ w ≠ e.symm v} ≃g
          (underlyingGraph B).induce {w : Vertex B | w ≠ u ∧ w ≠ v} :=
        { toFun := fun ⟨w, hw⟩ => ⟨e w,
            ⟨fun he => hw.1 (e.injective (by simpa using he)),
             fun he => hw.2 (e.injective (by simpa using he))⟩⟩
          invFun := fun ⟨w, hw⟩ => ⟨e.symm w,
            ⟨fun he => hw.1 (e.symm.injective he),
             fun he => hw.2 (e.symm.injective he)⟩⟩
          left_inv := fun ⟨w, _⟩ => Subtype.ext (e.symm_apply_apply w)
          right_inv := fun ⟨w, _⟩ => Subtype.ext (e.apply_symm_apply w)
          map_rel_iff' := by
            intro ⟨a, _⟩ ⟨b, _⟩
            exact (mapIso_adj_iff hα hσ a b).symm }
      exact hGiso.connected_iff.mp (hconn (e.symm u) (e.symm v))
  exact ⟨hdir h, hdir ((mapIso_equivalence m).symm h)⟩

lemma mapIso_hasInteriorPatchB {m : ℕ} {M₁ M₂ : LabeledMap m} (h : MapIso M₁ M₂) :
    HasInteriorPatchB M₁ ↔ HasInteriorPatchB M₂ := by
  have hdir : ∀ {A B : LabeledMap m}, MapIso A B → HasInteriorPatchB A → HasInteriorPatchB B := by
    rintro A B ⟨π, h0, hα, hσ⟩ ⟨v, hinj, hnr, h3, h4, h5, h6⟩
    let e := mapIso_vertexEquiv hσ
    refine ⟨e ∘ v, e.injective.comp hinj, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      refine ⟨?_, ?_⟩
      · intro heq
        apply (hnr k).1
        apply e.injective
        change e (v ⟨k.val + 3, _⟩) = vertexOf B (π (rootDart A))
        rw [h0]; exact heq
      · intro heq
        apply (hnr k).2
        apply e.injective
        change e (v ⟨k.val + 3, _⟩) = vertexOf B (π (A.α (rootDart A)))
        rw [hα, h0]; exact heq
    · intro w
      have hw : w = e (e.symm w) := (e.apply_symm_apply w).symm
      rw [hw]
      simp only [Function.comp_apply]
      dsimp only [e]
      rw [← mapIso_adj_iff hα hσ, h3]
      simp only [Equiv.symm_apply_eq, Equiv.apply_symm_apply]
    · intro w
      have hw : w = e (e.symm w) := (e.apply_symm_apply w).symm
      rw [hw]
      simp only [Function.comp_apply]
      dsimp only [e]
      rw [← mapIso_adj_iff hα hσ, h4]
      simp only [Equiv.symm_apply_eq, Equiv.apply_symm_apply]
    · intro w
      have hw : w = e (e.symm w) := (e.apply_symm_apply w).symm
      rw [hw]
      simp only [Function.comp_apply]
      dsimp only [e]
      rw [← mapIso_adj_iff hα hσ, h5]
      simp only [Equiv.symm_apply_eq, Equiv.apply_symm_apply]
    · intro w
      have hw : w = e (e.symm w) := (e.apply_symm_apply w).symm
      rw [hw]
      simp only [Function.comp_apply]
      dsimp only [e]
      rw [← mapIso_adj_iff hα hσ, h6]
      simp only [Equiv.symm_apply_eq, Equiv.apply_symm_apply]
  exact ⟨hdir h, hdir ((mapIso_equivalence m).symm h)⟩

noncomputable def rootFaceDegQ {m : ℕ} : RootedMap m → ℕ :=
  Quotient.lift rootFaceDeg fun _ _ h => mapIso_rootFaceDeg h

def IsBlockMapQ {m : ℕ} : RootedMap m → Prop :=
  Quotient.lift IsBlockMap fun _ _ h => propext (mapIso_isBlockMap h)

def IsThreeConnectedQ {m : ℕ} : RootedMap m → Prop :=
  Quotient.lift IsThreeConnected fun _ _ h => propext (mapIso_isThreeConnected h)

def HasInteriorPatchBQ {m : ℕ} : RootedMap m → Prop :=
  Quotient.lift HasInteriorPatchB fun _ _ h => propext (mapIso_hasInteriorPatchB h)

noncomputable def mapCount (m : ℕ) : ℕ :=
  if m = 0 then 1 else Nat.card (RootedMap m)

noncomputable def mapCountDeg (m d : ℕ) : ℕ :=
  if m = 0 then (if d = 0 then 1 else 0)
  else Nat.card {x : RootedMap m // rootFaceDegQ x = d}

noncomputable def blockCount (m : ℕ) : ℕ :=
  Nat.card {x : RootedMap m // IsBlockMapQ x}

noncomputable def threeConnCount (m : ℕ) : ℕ :=
  Nat.card {x : RootedMap m // IsThreeConnectedQ x}

noncomputable def patchBFreeCount (m : ℕ) : ℕ :=
  Nat.card {x : RootedMap m // IsThreeConnectedQ x ∧ ¬ HasInteriorPatchBQ x}

end OMA.A002839.Core

namespace OMA.A002839.Tutte
open OMA.A002839.Core
open Sum (inl inr)
open Equiv (Perm swap swap_apply_left swap_apply_right swap_apply_of_ne_of_ne coe_fn_mk subtypeEquivRight ofBijective sumCongr)
open Equiv.Perm (mul_apply one_apply)
open Finset (range sum_congr sum_eq_zero sum_eq_single sum_range_succ sum_range_succ' mem_range mem_sigma mem_product mem_image sum_mul mul_sum)
open Relation (ReflTransGen)
open Function (minimalPeriod)
open Classical (choose choose_spec)
open Nat (card card_congr card_pos_iff card_sum)
open Quotient (out)
open PowerSeries (coeff_mk coeff_map coeff_C coeff_X coeff_one map_X)
open Polynomial (evalRingHom coeff_C_mul_X_pow coeff_C_mul coeff_X_pow_mul' coeff_X_mul_zero coeff_X_mul coeff_mul_X coeff_mul_X_pow' coeff_X_pow finsetSum_coeff eval_finsetSum)
private abbrev sN:=@Equiv.swap_apply_of_ne_of_ne
private abbrev sL:=@Equiv.swap_apply_left
private abbrev sR:=@Equiv.swap_apply_right
private abbrev mA:=@Equiv.Perm.mul_apply
private abbrev oA:=@Equiv.Perm.one_apply
private abbrev sE:=@sameOrbit_equivalence
private abbrev cA:=@congr_arg
private abbrev sX:=@Subtype.ext
private abbrev sV:=@Subtype.val
private abbrev qM:=@Quotient.mk
private abbrev qS:=@Quotient.sound
private abbrev qE:=@Quotient.exact
private abbrev rR:=@Relation.ReflTransGen.refl
private abbrev rS:=@Relation.ReflTransGen.single
private abbrev rT:=@Relation.ReflTransGen.tail
private abbrev rTr:=@Relation.ReflTransGen.trans
private abbrev pS:=@pow_succ'
private abbrev dP:=@dif_pos
private abbrev dN:=@dif_neg
private abbrev iP:=@if_pos
private abbrev iN:=@if_neg
private abbrev cC:=@Nat.card_congr
private abbrev qI:=@Quotient.ind
private abbrev qO:=@Quotient.out_eq
private abbrev sI:=@Sum.inr.inj
private abbrev sJ:=@Sum.inl.inj
private abbrev fM:=@Function.iterate_injOn_Iio_minimalPeriod
private abbrev sA:=@Equiv.Perm.sumCongr_apply
private lemma jD {D:Type*} (π:Perm D) (k:ℕ) (x:D):(π^k) x=π^[k] x:=by
 induction k with
|zero=>rfl
|succ k ih=>
  rw[pS,mA,ih,Function.iterate_succ_apply']
private lemma kd {D:Type*} [Finite D] (π:Perm D) (x:D):x∈Function.periodicPts π:=by
 have hpos:0 < orderOf π:=orderOf_pos π;refine ⟨orderOf π,hpos,?_⟩;rw[Function.IsPeriodicPt,Function.IsFixedPt,<-jD,pow_orderOf_eq_one];rfl
private lemma jj {D:Type*} [Finite D] {π:Perm D} {x y:D}:SameOrbit π x y↔∃ k:ℕ,(π^k) x=y:=by
 constructor
 .
  rintro ⟨k,rfl⟩;have hpos:0 < orderOf π:=orderOf_pos π;have hposZ:(0:ℤ) < orderOf π:=Int.natCast_pos.mpr hpos;refine ⟨(k % (orderOf π:ℤ)).toNat,?_⟩;have hmod:0<=k % (orderOf π:ℤ):=Int.emod_nonneg k (ne_of_gt hposZ);have h1:((k % (orderOf π:ℤ)).toNat:ℤ)=k % (orderOf π:ℤ) :=Int.toNat_of_nonneg hmod
  have hpow:π^((k % (orderOf π:ℤ)).toNat)=π^k:=by rw[<-zpow_natCast,h1];have hdiv:=Int.emod_add_mul_ediv k (orderOf π:ℤ);conv_rhs=>rw[<-hdiv,zpow_add,zpow_mul,zpow_natCast,pow_orderOf_eq_one,one_zpow,mul_one]
  rw[hpow]
 . rintro ⟨k,rfl⟩;exact ⟨k,by rw[zpow_natCast]⟩
private lemma kS {D:Type*} [Finite D] {π:Perm D} {x y:D}:SameOrbit π x y↔∃ k < minimalPeriod π x,(π^k) x=y:=by
 have hp:0 < minimalPeriod π x :=Function.minimalPeriod_pos_of_mem_periodicPts (kd π x);constructor
 . intro h;obtain ⟨k,rfl⟩:=jj.mp h;refine ⟨k % minimalPeriod π x,Nat.mod_lt k hp,?_⟩;rw[jD,jD,Function.iterate_mod_minimalPeriod_eq]
 . rintro ⟨k,_,rfl⟩;exact jj.mpr ⟨k,rfl⟩
private noncomputable def lV {D:Type*} [Finite D] (π:Perm D) (x:D) :
  Fin (minimalPeriod π x)≃{y:D // SameOrbit π y x} :=
 ofBijective
  (fun i=>⟨(π^i.val) x,(sE π).symm (jj.mpr ⟨i.val,rfl⟩)⟩)
  ⟨by
    intro i j hij
    have heq:π^[i.val] x=π^[j.val] x:=by
     simpa [jD] using cA sV hij
    ext
    exact fM i.isLt j.isLt heq,
   by
    rintro ⟨y,hy⟩
    obtain ⟨k,hk,rfl⟩:=kS.mp ((sE π).symm hy)
    exact ⟨⟨k,hk⟩,rfl⟩⟩
private lemma ky {D:Type*} [Finite D] (π:Perm D) (x:D):card {y:D // SameOrbit π y x}=minimalPeriod π x:=by
 rw[<-cC (lV π x),Nat.card_fin]
private lemma k8 {D1 D2:Type*} (e:D1≃D2) {w1:Perm D1} {w2:Perm D2} (h:∀ x,e (w1 x)=w2 (e x)) (k:ℤ) (x:D1):e ((w1^k) x)=(w2^k) (e x):=by
 have hinv:∀ y,e (w1⁻¹ y)=w2⁻¹ (e y):=fun y=>by
  apply w2.injective;rw[<-h (w1⁻¹ y)];change e ((w1*w1⁻¹) y)=(w2*w2⁻¹) (e y);simp
 induction k using Int.induction_on generalizing x with
|zero=>simp
|succ n ih=>
  rw[zpow_add_one,zpow_add_one,mA,mA,ih (w1 x),h x]
|pred n ih=>
  rw[zpow_sub_one,zpow_sub_one,mA,mA,ih (w1⁻¹ x),hinv x]
private lemma km {D1 D2:Type*} (e:D1≃D2) (w1:Perm D1) (w2:Perm D2) (h:∀ x,e (w1 x)=w2 (e x)):numOrbits w1=numOrbits w2:=by
 unfold numOrbits
 refine cC (ofBijective
  (Quotient.lift (fun x=>qM (orbitSetoid w2) (e x)) fun a b hab=>by
    obtain ⟨k,rfl⟩:=hab
    exact qS ⟨k,(k8 e h k a).symm⟩)
  ⟨by
    intro u v huv
    induction u using qI with|_ a=>
    induction v using qI with|_ b=>
    obtain ⟨k,hk⟩:=qE huv;exact qS ⟨k,e.injective (by rw[k8 e h k a,hk])⟩,
   by
    intro v
    induction v using qI with|_ b=>
    exact ⟨qM (orbitSetoid w1) (e.symm b),by simp⟩⟩)
private def js {D:Type*} (π:Perm D) (P:D->Prop)
  (hP:∀ x,P (π x)↔P x):Perm {x // P x} where
 toFun x:=⟨π x.1,(hP x.1).mpr x.2⟩
 invFun x:=⟨π⁻¹ x.1,by
  have h1:=hP (π⁻¹ x.1)
  have h2:π (π⁻¹ x.1)=x.1:=π.apply_symm_apply x.1
  rw[h2] at h1
  exact h1.mp x.2⟩
 left_inv x:=sX (π.symm_apply_apply x.1)
 right_inv x:=sX (π.apply_symm_apply x.1)
private lemma lu {D:Type*} (π:Perm D) (P:D->Prop) (hP:∀ x,P (π x)↔P x) (k:ℤ) (x:{x // P x}):((js π P hP^k) x).1=(π^k) x.1:=by
 induction k using Int.induction_on generalizing x with
|zero=>simp
|succ n ih=>
  rw[zpow_add_one,zpow_add_one,mA,mA,ih];rfl
|pred n ih=>
  rw[zpow_sub_one,zpow_sub_one,mA,mA,ih];rfl
private lemma jM {D:Type*} (π:Perm D) (P:D->Prop) (hP:∀ x,P (π x)↔P x) (x y:{x // P x}):SameOrbit (js π P hP) x y↔SameOrbit π x.1 y.1:=by
 constructor
 . rintro ⟨k,hk⟩;exact ⟨k,by rw[<-lu π P hP k x,hk]⟩
 . rintro ⟨k,hk⟩;exact ⟨k,sX (by rw[lu π P hP k x,hk])⟩
private lemma kg {D:Type*} {π:Perm D} {P:D->Prop} (hP:∀ x,P (π x)↔P x) {x y:D} (h:SameOrbit π x y):P x↔P y:=by
 obtain ⟨k,rfl⟩:=h
 induction k using Int.induction_on generalizing x with
|zero=>simp
|succ n ih=>
  rw[zpow_add_one,mA];exact (hP x).symm.trans (@ih (π x))
|pred n ih=>
  rw[zpow_sub_one,mA]
  have hinv:∀ z,P (π⁻¹ z)↔P z:=fun z=>by
   have h1:=hP (π⁻¹ z);have h2:π (π⁻¹ z)=z:=π.apply_symm_apply z;rw[h2] at h1;exact h1.symm
  exact (hinv x).symm.trans (@ih (π⁻¹ x))
private lemma k4 {D:Type*} [Finite D] (π:Perm D) (P:D->Prop) (hP:∀ x,P (π x)↔P x):numOrbits π=numOrbits (js π P hP)+numOrbits (js π (fun x=>¬ P x) (fun x=>not_congr (hP x))):=by
 classical
 unfold numOrbits;have hP':∀ x,¬ P (π x)↔¬ P x:=fun x=>not_congr (hP x)
 rw[<-card_sum]
 refine cC (ofBijective
  (Quotient.lift
    (fun x=>if hx:P x then
      inl (qM (orbitSetoid (js π P hP)) ⟨x,hx⟩)
     else
      inr (qM (orbitSetoid (js π (fun y=>¬ P y) hP')) ⟨x,hx⟩))
    (fun a b hab=>by
     have hiff:=kg hP hab
     by_cases ha:P a
     . have hb:P b:=hiff.mp ha;simp only[dif_pos ha,dif_pos hb];exact cA inl (qS ((jM π P hP ⟨a,ha⟩ ⟨b,hb⟩).mpr hab))
     .
      have hb:¬ P b:=fun h=>ha (hiff.mpr h)
      simp only[dif_neg ha,dif_neg hb]
      exact cA inr
       (qS ((jM π (fun y=>¬ P y) hP' ⟨a,ha⟩ ⟨b,hb⟩).mpr hab))))
  ⟨by
    intro u v huv
    induction u using qI with|_ a=>
    induction v using qI with|_ b=>
    by_cases ha:P a <;> by_cases hb:P b
    .
     simp only[Quotient.lift_mk,dif_pos ha,dif_pos hb] at huv
     injection huv with h1
     exact qS ((jM π P hP ⟨a,ha⟩ ⟨b,hb⟩).mp (qE h1))
    . simp only[Quotient.lift_mk,dif_pos ha,dif_neg hb] at huv;cases huv
    . simp only[Quotient.lift_mk,dif_neg ha,dif_pos hb] at huv;cases huv
    .
     simp only[Quotient.lift_mk,dif_neg ha,dif_neg hb] at huv
     injection huv with h1
     exact qS ((jM π (fun y=>¬ P y) hP' ⟨a,ha⟩ ⟨b,hb⟩).mp (qE h1)),
   by
    rintro (u|u)
    .
     induction u using qI with|_ a=>
     exact ⟨qM (orbitSetoid π) a.1,by simp[a.2]⟩
    .
     induction u using qI with|_ a=>
     exact ⟨qM (orbitSetoid π) a.1,by simp[a.2]⟩⟩)
private lemma lT {D:Type*} [DecidableEq D] (π:Perm D) (a b:D):numOrbits (swap a b*π)=numOrbits (π*swap a b):=by
 refine km (swap a b) (swap a b*π) (π*swap a b) (fun x=>?_)
 simp[mul_apply]
private lemma ka {D:Type*} [Finite D] [DecidableEq D]
  (π:Perm D) {a b:D} (hab:a≠b) (hso:SameOrbit π a b) :
  let ψ:=π*swap a b
  ¬ SameOrbit ψ a b /\
  (∀ x,SameOrbit ψ x a\/SameOrbit ψ x b↔SameOrbit π x a) /\
  (∀ x,¬ SameOrbit π x a->∀ y,SameOrbit ψ x y↔SameOrbit π x y) /\
  card {y:D // SameOrbit ψ y a}+card {y:D // SameOrbit ψ y b} =
    card {y:D // SameOrbit π y a} /\
  numOrbits ψ=numOrbits π+1:=by
 intro ψ;set p:=minimalPeriod π a;have hp:0 < p:=Function.minimalPeriod_pos_of_mem_periodicPts (kd π a);obtain ⟨k,hkp,hka⟩:=kS.mp hso
 have hk0:0 < k:=by
  by_contra hk;have:k=0:=by omega
  subst this;exact hab (by simpa using hka)
 have hinj:∀ {i j},i < p->j < p->(π^i) a=(π^j) a->i=j:=by intro i j hi hj h;exact fM hi hj (by simpa [jD] using h)
 have a6:∀ m,1 <= m->m<=k->(ψ^m) b=(π^m) a:=by
  intro m hm1 hmk
  induction m with
 |zero=>omega
 |succ m ih=>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl|hmpos
    . simp[ψ,mul_apply,swap_apply_right]
    .
      have hprev:=ih (by omega) (by omega);rw[pS,mA,hprev]
      have hne_a:(π^m) a≠a:=fun h=>by
        have:=@hinj m 0 (by omega) hp (by simpa using h);omega
      have hne_b:(π^m) a≠b:=fun h=>by
        have:=@hinj m k (by omega) hkp (h.trans hka.symm);omega
      simp[ψ,mul_apply,swap_apply_of_ne_of_ne hne_a hne_b,pow_succ']
 have a7:∀ m,1 <= m->m<=p-k->(ψ^m) a=(π^(k+m)) a:=by
  intro m hm1 hmpk
  induction m with
 |zero=>omega
 |succ m ih=>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl|hmpos
    . simp[ψ,mul_apply,swap_apply_left,<-hka,pow_succ']
    .
      have hprev:=ih (by omega) (by omega);rw[pS,mA,hprev]
      have hne_a:(π^(k+m)) a≠a:=fun h=>by
        have:=@hinj (k+m) 0 (by omega) hp (by simpa using h);omega
      have hne_b:(π^(k+m)) a≠b:=fun h=>by
        have:=@hinj (k+m) k (by omega) hkp (h.trans hka.symm);omega
      simp[ψ,mul_apply,swap_apply_of_ne_of_ne hne_a hne_b,<-Nat.add_assoc,pow_succ']
 have a0:(ψ^k) b=b:=(a6 k hk0 (le_refl k)).trans hka
 have a1:(ψ^(p-k)) a=a:=by rw[a7 (p-k) (by omega) (le_refl _),Nat.add_sub_of_le (le_of_lt hkp),jD,Function.iterate_minimalPeriod]
 have hOrbB:∀ y,SameOrbit ψ y b↔∃ m,1 <= m/\m<=k/\(π^m) a=y:=by
  intro y;constructor
  .
    intro hy;obtain ⟨n,hn⟩:=jj.mp ((sE ψ).symm hy)
    have hmod:(ψ^(n % k)) b=y:=by
      have hper:∀ q,(ψ^(k*q)) b=b:=fun q=>by
        induction q with
       |zero=>simp
       |succ q ih=>rw[Nat.mul_succ,pow_add,mA,a0,ih]
      rw[<-hn];conv_rhs=>rw[<-Nat.div_add_mod n k,add_comm,pow_add,mA,hper]
    rcases eq_or_lt_of_le (Nat.zero_le (n % k)) with h0|hpos
    . exact ⟨k,hk0,le_refl k,hka.trans (by simpa [<-h0] using hmod)⟩
    . refine ⟨n % k,hpos,le_of_lt (Nat.mod_lt n hk0),?_⟩;rw[<-a6 (n % k) hpos (le_of_lt (Nat.mod_lt n hk0)),hmod]
  . rintro ⟨m,hm1,hmk,rfl⟩;exact (sE ψ).symm (jj.mpr ⟨m,a6 m hm1 hmk⟩)
 have hOrbA:∀ y,SameOrbit ψ y a↔∃ m,1 <= m/\m<=p-k/\(π^(k+m)) a=y:=by
  intro y;constructor
  .
    intro hy;obtain ⟨n,hn⟩:=jj.mp ((sE ψ).symm hy);have hpk:0 < p-k:=by omega
    have hmod:(ψ^(n % (p-k))) a=y:=by
      have hper:∀ q,(ψ^((p-k)*q)) a=a:=fun q=>by
        induction q with
       |zero=>simp
       |succ q ih=>rw[Nat.mul_succ,pow_add,mA,a1,ih]
      rw[<-hn];conv_rhs=>rw[<-Nat.div_add_mod n (p-k),add_comm,pow_add,mA,hper]
    rcases eq_or_lt_of_le (Nat.zero_le (n % (p-k))) with h0|hpos
    . refine ⟨p-k,hpk,le_refl _,?_⟩;rw[Nat.add_sub_of_le (le_of_lt hkp),jD,Function.iterate_minimalPeriod];simpa [<-h0] using hmod
    . refine ⟨n % (p-k),hpos,le_of_lt (Nat.mod_lt n hpk),?_⟩;rw[<-a7 (n % (p-k)) hpos (le_of_lt (Nat.mod_lt n hpk)),hmod]
  . rintro ⟨m,hm1,hmk,rfl⟩;exact (sE ψ).symm (jj.mpr ⟨m,a7 m hm1 hmk⟩)
 have hnot_ab:¬ SameOrbit ψ a b:=by intro h;obtain ⟨m,hm1,hmk,hma⟩:=(hOrbB a).mp h;have:=@hinj m 0 (by omega) hp (by simpa using hma);omega
 have hunion:∀ x,SameOrbit ψ x a\/SameOrbit ψ x b↔SameOrbit π x a:=by
  intro x;constructor
  .
    rintro (ha|hb)
    . obtain ⟨m,_,_,rfl⟩:=(hOrbA x).mp ha;exact (sE π).symm (jj.mpr ⟨k+m,rfl⟩)
    . obtain ⟨m,_,_,rfl⟩:=(hOrbB x).mp hb;exact (sE π).symm (jj.mpr ⟨m,rfl⟩)
  .
    intro hx;obtain ⟨j,hjp,rfl⟩:=kS.mp ((sE π).symm hx)
    by_cases hj0:j=0
    . left;subst hj0;exact (sE ψ).refl a
    .
      by_cases hjk:j<=k
      . right;exact (hOrbB _).mpr ⟨j,by omega,hjk,rfl⟩
      . left;exact (hOrbA _).mpr ⟨j-k,by omega,by omega,by rw[Nat.add_sub_of_le (by omega)]⟩
 have hout:∀ x,¬ SameOrbit π x a->∀ y,SameOrbit ψ x y↔SameOrbit π x y:=by
  intro x hx
  have hstep:∀ z,¬ SameOrbit π z a->ψ z=π z:=by
    intro z hz;have hza:z≠a:=fun h=>hz (h▸(sE π).refl a)
    have hzb:z≠b:=fun h=>hz (h▸(sE π).symm hso)
    simp[ψ,mul_apply,swap_apply_of_ne_of_ne hza hzb]
  have hpow:∀ n:ℕ,(ψ^n) x=(π^n) x:=by
    intro n
    induction n with
   |zero=>rfl
   |succ n ih=>
      rw[pS,mA,ih,hstep]
      . rw[pS,mA]
      . intro h;exact hx ((sE π).trans (jj.mpr ⟨n,rfl⟩) h)
  intro y;rw[jj,jj];exact exists_congr fun n=>by rw[hpow n]
 have hcard:card {y:D // SameOrbit ψ y a}+card {y:D // SameOrbit ψ y b} =
    card {y:D // SameOrbit π y a}:=by
  rw[<-card_sum]
  refine cC (ofBijective
    (fun s=>match s with
     |inl ⟨y,hy⟩=>⟨y,(hunion y).mp (Or.inl hy)⟩
     |inr ⟨y,hy⟩=>⟨y,(hunion y).mp (Or.inr hy)⟩)
    ⟨by
      rintro (⟨y1,hy1⟩|⟨y1,hy1⟩) (⟨y2,hy2⟩|⟨y2,hy2⟩) h
      . injection h with h;exact cA inl (sX h)
      .
        injection h with h;subst h
        exact absurd ((sE ψ).trans ((sE ψ).symm hy1) hy2) hnot_ab
      .
        injection h with h;subst h
        exact absurd ((sE ψ).trans ((sE ψ).symm hy2) hy1) hnot_ab
      . injection h with h;exact cA inr (sX h),
     by
      rintro ⟨y,hy⟩;rcases (hunion y).mpr hy with ha|hb
      . exact ⟨inl ⟨y,ha⟩,rfl⟩
      . exact ⟨inr ⟨y,hb⟩,rfl⟩⟩)
 have a4:∀ x,SameOrbit π (π x) a↔SameOrbit π x a:=fun x=>
  ⟨fun h=>(sE π).trans (jj.mpr ⟨1,by simp⟩) h,
   fun h=>(sE π).trans ((sE π).symm
     (jj.mpr ⟨1,by simp⟩)) h⟩
 have a5:∀ x,SameOrbit π (ψ x) a↔SameOrbit π x a:=fun x=>by
  rw[<-hunion (ψ x),<-hunion x]
  have hs:∀ c,SameOrbit ψ (ψ x) c↔SameOrbit ψ x c:=fun c=>
    ⟨fun h=>(sE ψ).trans (jj.mpr ⟨1,by simp⟩) h,
     fun h=>(sE ψ).trans ((sE ψ).symm
       (jj.mpr ⟨1,by simp⟩)) h⟩
  rw[hs a,hs b]
 have hnum:numOrbits ψ=numOrbits π+1:=by
  rw[k4 ψ (fun x=>SameOrbit π x a) a5,k4 π (fun x=>SameOrbit π x a) a4]
  have hout_eq :
      numOrbits (js ψ (fun x=>¬ SameOrbit π x a) (fun x=>not_congr (a5 x))) =
      numOrbits (js π (fun x=>¬ SameOrbit π x a) (fun x=>not_congr (a4 x))):=by
    unfold numOrbits
    refine cC (ofBijective
      (Quotient.lift (fun x=>qM _ x) fun x y hxy=>
        qS ((jM π _ _ x y).mpr
          ((hout x.1 x.2 y.1).mp ((jM ψ _ _ x y).mp hxy))))
      ⟨by
        intro u v huv
        induction u using qI with|_ x=>
        induction v using qI with|_ y=>
        exact qS ((jM ψ _ _ x y).mpr ((hout x.1 x.2 y.1).mpr ((jM π _ _ x y).mp (qE huv)))),
       by
        intro v
        induction v using qI with|_ x=>
        exact ⟨qM _ x,rfl⟩⟩)
  have a2:numOrbits (js π (fun x=>SameOrbit π x a) a4)=1:=by
    unfold numOrbits
    have:Unique (OrbitSet (js π (fun x=>SameOrbit π x a) a4)) :=
      {
        default:=qM _ ⟨a,(sE π).refl a⟩
        uniq:=fun u=>by
          induction u using qI with|_ x=>
          exact qS ((jM π _ _ x _).mpr x.2) }
    exact Nat.card_unique
  have a3:numOrbits (js ψ (fun x=>SameOrbit π x a) a5)=2:=by
    classical
    unfold numOrbits
    have e:OrbitSet (js ψ (fun x=>SameOrbit π x a) a5)≃Bool :=
      ofBijective
        (Quotient.lift (fun x=>decide (SameOrbit ψ x.1 a)) fun x y hxy=>by
          have h1:=(jM ψ _ _ x y).mp hxy;have hiff:SameOrbit ψ x.1 a↔SameOrbit ψ y.1 a :=⟨fun h=>(sE ψ).trans ((sE ψ).symm h1) h,fun h=>(sE ψ).trans h1 h⟩
          simp[hiff])
        ⟨by
          intro u v huv
          induction u using qI with|_ x=>
          induction v using qI with|_ y=>
          have hxy:SameOrbit ψ x.1 a↔SameOrbit ψ y.1 a:=by simpa [decide_eq_decide] using huv
          by_cases hx:SameOrbit ψ x.1 a
          . have hy:SameOrbit ψ y.1 a:=hxy.mp hx;exact qS ((jM ψ _ _ x y).mpr ((sE ψ).trans hx ((sE ψ).symm hy)))
          .
           have hy:¬ SameOrbit ψ y.1 a:=fun h=>hx (hxy.mpr h)
           have hxb:SameOrbit ψ x.1 b:=((hunion x.1).mpr x.2).resolve_left hx;have hyb:SameOrbit ψ y.1 b:=((hunion y.1).mpr y.2).resolve_left hy;exact qS ((jM ψ _ _ x y).mpr ((sE ψ).trans hxb ((sE ψ).symm hyb))),
         by
          rintro (_|_)
          .
           exact ⟨qM _ ⟨b,(sE π).symm hso⟩,by
             have hba:¬ SameOrbit ψ b a:=fun h=>hnot_ab ((sE ψ).symm h)
             simp[hba]⟩
          .
           exact ⟨qM _ ⟨a,(sE π).refl a⟩,by
             simp[(sameOrbit_equivalence ψ).refl]⟩⟩
    rw[cC e,Nat.card_eq_fintype_card,Fintype.card_bool]
  rw[hout_eq,a2,a3];omega
 exact ⟨hnot_ab,hunion,hout,hcard,hnum⟩
private lemma kk {D:Type*} [Finite D] [DecidableEq D]
  (π:Perm D) {a b:D} (hnot:¬ SameOrbit π a b) :
  let ψ:=π*swap a b
  SameOrbit ψ a b /\
  (∀ x,SameOrbit ψ x a↔SameOrbit π x a\/SameOrbit π x b) /\
  card {y:D // SameOrbit ψ y a} =
   card {y:D // SameOrbit π y a}+card {y:D // SameOrbit π y b} /\
  numOrbits ψ+1=numOrbits π:=by
 intro ψ;have hab:a≠b:=fun h=>hnot (h▸(sE π).refl a)
 set pb:=minimalPeriod π b;have hpb:0 < pb:=Function.minimalPeriod_pos_of_mem_periodicPts (kd π b)
 have hinjb:∀ {i j},i < pb->j < pb->(π^i) b=(π^j) b->i=j:=by intro i j hi hj h;exact fM hi hj (by simpa [jD] using h)
 have a1:∀ m,1 <= m->m<=pb->(ψ^m) a=(π^m) b:=by
  intro m hm1 hmpb
  induction m with
 |zero=>omega
 |succ m ih=>
   rcases eq_or_lt_of_le (Nat.zero_le m) with rfl|hmpos
   . simp[ψ,mul_apply,swap_apply_left]
   .
    have hprev:=ih (by omega) (by omega);rw[pS,mA,hprev]
    have hne_a:(π^m) b≠a:=fun h=>
     hnot ((sE π).symm (jj.mpr ⟨m,h⟩))
    have hne_b:(π^m) b≠b:=fun h=>by
     have:=@hinjb m 0 (by omega) hpb (by simpa using h);omega
    simp[ψ,mul_apply,swap_apply_of_ne_of_ne hne_a hne_b,pow_succ']
 have a0:SameOrbit ψ a b:=by refine jj.mpr ⟨pb,?_⟩;rw[a1 pb hpb (le_refl pb),jD,Function.iterate_minimalPeriod]
 have hback:ψ*swap a b=π:=by simp[ψ,mul_assoc]
 obtain ⟨_,hunion,_,hcard,hnum⟩:=ka ψ hab a0;rw[hback] at hunion hcard hnum;exact ⟨a0,fun x=>(hunion x).symm,hcard.symm,hnum.symm⟩
private lemma k0 {D:Type*} [Finite D] [DecidableEq D]
  (π:Perm D) {z y:D} (hz:π z=z) (hzy:z≠y) :
  let ψ:=swap z y*π
  (∀ x,SameOrbit ψ x y↔x=z\/SameOrbit π x y) /\
  card {x:D // SameOrbit ψ x y}=card {x:D // SameOrbit π x y}+1 /\
  numOrbits ψ+1=numOrbits π:=by
 intro ψ
 have hnot:¬ SameOrbit π z y:=by
  intro h;obtain ⟨k,hk⟩:=jj.mp h
  have hfix:∀ n:ℕ,(π^n) z=z:=fun n=>by
   induction n with
  |zero=>rfl
  |succ n ih=>rw[pS,mA,ih,hz]
  exact hzy ((hfix k).symm.trans hk)
 set q':=π*swap z y;obtain ⟨hso',hunion',hcard',hnum'⟩:=kk π hnot
 have hconj:∀ x,swap z y (ψ x)=q' (swap z y x):=fun x=>by
  simp[ψ,q',mul_apply]
 have hso_iff:∀ x w,SameOrbit ψ x w↔SameOrbit q' (swap z y x) (swap z y w):=by
  intro x w;constructor
  . rintro ⟨k,hk⟩;exact ⟨k,by rw[<-mapIso_zpow_comm hconj,hk]⟩
  . rintro ⟨k,hk⟩;exact ⟨k,(swap z y).injective (by rw[mapIso_zpow_comm hconj,hk])⟩
 have hz_orb:∀ x,SameOrbit π x z↔x=z:=fun x=>by
  constructor
  .
   intro h;obtain ⟨k,hk⟩:=jj.mp ((sE π).symm h)
   have hfix:∀ n:ℕ,(π^n) z=z:=fun n=>by
    induction n with
   |zero=>rfl
   |succ n ih=>rw[pS,mA,ih,hz]
   exact hk.symm.trans (hfix k)
  . rintro rfl;exact (sE π).refl _
 have hunion:∀ x,SameOrbit ψ x y↔x=z\/SameOrbit π x y:=by
  intro x;rw[hso_iff x y,sR,hunion' (swap z y x),hz_orb]
  by_cases hxz:x=z
  . subst hxz;simp[swap_apply_left,(sameOrbit_equivalence π).refl]
  .
   by_cases hxy:x=y
   . subst hxy;simp[swap_apply_right,(sameOrbit_equivalence π).refl]
   . simp[swap_apply_of_ne_of_ne hxz hxy,hxz]
 have hcard:card {x:D // SameOrbit ψ x y}=card {x:D // SameOrbit π x y}+1:=by
  have hz_card:card {x:D // SameOrbit π x z}=1:=by
   have:Unique {x:D // SameOrbit π x z} :=
    {
     default:=⟨z,(sE π).refl z⟩
     uniq:=fun⟨x,hx⟩=>sX ((hz_orb x).mp hx) }
   exact Nat.card_unique
  have e:{x:D // SameOrbit ψ x y}≃{x:D // SameOrbit q' x z} :=
   {
    toFun:=fun⟨x,hx⟩=>⟨swap z y x,by
     have:=(hso_iff x y).mp hx;rwa [sR] at this⟩
    invFun:=fun⟨x,hx⟩=>⟨swap z y x,(hso_iff _ y).mpr (by simpa using hx)⟩
    left_inv:=fun⟨x,_⟩=>sX (Equiv.swap_apply_self z y x)
    right_inv:=fun⟨x,_⟩=>sX (Equiv.swap_apply_self z y x) }
  rw[cC e,hcard',hz_card,Nat.add_comm]
 have hnum:numOrbits ψ+1=numOrbits π:=by rw[lT];exact hnum'
 exact ⟨hunion,hcard,hnum⟩
private lemma ku {D:Type*} [Finite D] (π:Perm D) (P:D->Prop) (x:{x // P x}):∃ k:ℕ,0 < k/\P ((π^k) x.1):=by
 refine ⟨minimalPeriod π x.1,Function.minimalPeriod_pos_of_mem_periodicPts (kd π x.1),?_⟩;rw[jD,Function.iterate_minimalPeriod];exact x.2
private noncomputable def jC {D:Type*} [Finite D] (π:Perm D)
  (P:D->Prop) (x:{x // P x}):ℕ :=
 @Nat.find _ (Classical.decPred _) (ku π P x)
private lemma jO {D:Type*} [Finite D] (π:Perm D)
  (P:D->Prop) (x:{x // P x}) :
  0 < jC π P x/\P ((π^jC π P x) x.1) :=
 @Nat.find_spec _ (Classical.decPred _) (ku π P x)
private lemma jY {D:Type*} [Finite D] (π:Perm D)
  (P:D->Prop) (x:{x // P x}) {k:ℕ} (hk:k < jC π P x) :
  ¬ (0 < k/\P ((π^k) x.1)) :=
 @Nat.find_min _ (Classical.decPred _) (ku π P x) k hk
private lemma kJ {D:Type*} [Finite D] (π:Perm D)
  (P:D->Prop) (x:{x // P x}) {k:ℕ} (hk0:0 < k) (hkP:P ((π^k) x.1)) :
  jC π P x<=k :=
 @Nat.find_min' _ (Classical.decPred _) (ku π P x) k ⟨hk0,hkP⟩
private noncomputable def k9 {D:Type*} [Finite D] (π:Perm D)
  (P:D->Prop) (x:{x // P x}):{x // P x} :=
 ⟨(π^jC π P x) x.1,(jO π P x).2⟩
private lemma lf {D:Type*} [Finite D] (π:Perm D) (P:D->Prop) (x:{x // P x}):k9 π⁻¹ P (k9 π P x)=x:=by
 set k:=jC π P x;have hk:=jO π P x;set y:{x // P x}:=k9 π P x;have hy_val:y.1=(π^k) x.1:=rfl
 have hret:((π⁻¹^k) y.1)=x.1:=by rw[hy_val,inv_pow,<-mA,inv_mul_cancel];rfl
 have hfind_eq:jC π⁻¹ P y=k:=by
  apply le_antisymm
  . exact kJ π⁻¹ P y hk.1 (hret.symm▸x.2)
  .
   by_contra hlt;push Not at hlt;set j:=jC π⁻¹ P y;have hj:=jO π⁻¹ P y
   have hkj:(π^(k-j)) x.1=(π⁻¹^j) y.1:=by
    rw[hy_val,inv_pow,<-mA]
    have h1:(π^j)⁻¹*π^k=π^(k-j):=by conv_lhs=>rw[<-Nat.add_sub_of_le (le_of_lt hlt),pow_add,<-mul_assoc,inv_mul_cancel,one_mul]
    rw[h1]
   exact jY π P x (show k-j < k by omega) ⟨by omega,hkj.symm▸hj.2⟩
 ext;simp only[k9,hfind_eq];exact hret
private noncomputable def jk {D:Type*} [Finite D] (π:Perm D) (P:D->Prop) :
  Perm {x // P x} where
 toFun:=k9 π P
 invFun:=k9 π⁻¹ P
 left_inv:=lf π P
 right_inv:=fun x=>by
  have:=lf π⁻¹ P x
  rwa [inv_inv] at this
private lemma lg {D:Type*} [Finite D] (π:Perm D) (P:D->Prop)
 (x:{x // P x}):(jk π P x).1=(π^jC π P x) x.1:=rfl
private lemma kf {D:Type*} [Finite D] (π:Perm D) (P:D->Prop) (x y:{x // P x}):SameOrbit (jk π P) x y↔SameOrbit π x.1 y.1:=by
 constructor
 .
  intro h;obtain ⟨n,hn⟩:=jj.mp h;clear h
  induction n generalizing x with
 |zero=>
   have:x=y:=by simpa using hn
   subst this;exact (sE π).refl x.1
 |succ n ih=>
   rw[pow_succ,mA] at hn;have hstep:SameOrbit π x.1 ((jk π P) x).1 :=jj.mpr ⟨jC π P x,rfl⟩;exact (sE π).trans hstep (ih ((jk π P) x) hn)
 .
  intro h;obtain ⟨n,hn⟩:=jj.mp h;clear h
  induction n using Nat.strongRecOn generalizing x with
 |ind n ih=>
   rcases eq_or_lt_of_le (Nat.zero_le n) with rfl|hn0
   . have:x=y:=sX (by simpa using hn);subst this;exact (sE _).refl x
   .
    set k:=jC π P x;have hk:=jO π P x;have hkn:k<=n:=kJ π P x hn0 (hn.symm▸y.2)
    have hrest:(π^(n-k)) ((jk π P) x).1=y.1:=by rw[lg,<-mA,<-pow_add,Nat.sub_add_cancel hkn,hn]
    have hsub:=ih (n-k) (by omega) ((jk π P) x) hrest;exact (sE _).trans (jj.mpr ⟨1,by simp⟩) hsub
private lemma lh {D:Type*} [Finite D] (π:Perm D) (P:D->Prop) (x:{x // P x}):card {y:{x // P x} // SameOrbit (jk π P) y x}=card {y:D // P y/\SameOrbit π y x.1}:=by
 refine cC
  {
   toFun:=fun⟨y,hy⟩=>⟨y.1,y.2,(kf π P y x).mp hy⟩
   invFun:=fun⟨y,hyP,hyO⟩=>⟨⟨y,hyP⟩,(kf π P ⟨y,hyP⟩ x).mpr hyO⟩
   left_inv:=fun⟨⟨_,_⟩,_⟩=>rfl
   right_inv:=fun⟨_,_,_⟩=>rfl }
private lemma kb {D:Type*} [Finite D] (π:Perm D) (P:D->Prop):numOrbits (jk π P)+card {o:OrbitSet π // ∀ x:D,qM (orbitSetoid π) x=o->¬ P x}=numOrbits π:=by
 classical
 unfold numOrbits;rw[<-card_sum]
 refine cC (ofBijective
  (fun s=>match s with
   |inl u=>Quotient.lift (fun x:{x // P x}=>qM (orbitSetoid π) x.1)
      (fun a b hab=>qS ((kf π P a b).mp hab)) u
   |inr ⟨o,_⟩=>o)
  ⟨by
    rintro (u|⟨o1,ho1⟩) (v|⟨o2,ho2⟩) h
    .
     induction u using qI with|_ a=>
     induction v using qI with|_ b=>
     exact cA inl (qS ((kf π P a b).mpr (qE h)))
    .
     induction u using qI with|_ a=>
     exact absurd a.2 (ho2 a.1 h)
    .
     induction v using qI with|_ b=>
     exact absurd b.2 (ho1 b.1 h.symm)
    . exact cA inr (sX h),
   by
    intro o
    by_cases h:∃ x:D,qM (orbitSetoid π) x=o/\P x
    . obtain ⟨x,hx,hPx⟩:=h;exact ⟨inl (qM (orbitSetoid (jk π P)) ⟨x,hPx⟩),hx⟩
    .
     push Not at h
     exact ⟨inr ⟨o,h⟩,rfl⟩⟩)
private lemma jy {D:Type*} [Finite D] (π:Perm D) (P:D->Prop) (x y:{x // P x}) (k:ℕ) (hk0:0 < k) (hk:(π^k) x.1=y.1) (hmid:∀ j,0 < j->j < k->¬ P ((π^j) x.1)):jk π P x=y:=by
 have hfind:jC π P x=k:=by
  apply le_antisymm
  . exact kJ π P x hk0 (hk.symm▸y.2)
  . by_contra hlt;push Not at hlt;have hspec:=jO π P x;exact hmid _ hspec.1 hlt hspec.2
 ext;rw[lg,hfind,hk]
private lemma lN {D:Type*} [Finite D] [DecidableEq D]
  (σ α:Perm D) (hα:∀ d,α (α d)=d) (r:D) (hr:α r≠r) :
  let P:D->Prop:=fun d=>d≠r/\d≠α r
  have hPα:∀ d,P (α d)↔P d:=fun d=>by
   simp only[P]
   constructor
   ·
    rintro ⟨h1,h2⟩
    exact ⟨fun hd=>h2 (hd▸rfl),fun hd=>h1 (by rw[hd,hα])⟩
   ·
    rintro ⟨h1,h2⟩
    exact ⟨fun hd=>h2 (by rw[<-hα d,hd]),fun hd=>h1 (α.injective hd)⟩
  jk (σ*α*swap r (α r)) P=jk σ P*js α P hPα:=by
 intro P hPα;set ψ:=σ*α*swap r (α r);ext x;set y:{d // P d}:=js α P hPα x;set k:=jC σ P y;have hk:=jO σ P y
 have a0:∀ z,¬ P z->ψ z=σ z:=by
  intro z hz
  have hzor:z=r\/z=α r:=by simp only[P,not_and_or,not_ne_iff] at hz;exact hz
  rcases hzor with rfl|rfl
  . simp[ψ,mul_apply,swap_apply_left,hα]
  . simp[ψ,mul_apply,swap_apply_right]
 have hpow:∀ j,1<=j->j<=k->(ψ^j) x.1=(σ^j) y.1:=by
  intro j hj1 hjk
  induction j with
 |zero=>omega
 |succ j ih=>
   rcases eq_or_lt_of_le (Nat.zero_le j) with rfl|hjpos
   . simp[ψ,y,js,mul_apply,swap_apply_of_ne_of_ne x.2.1 x.2.2]
   .
    have hprev:=ih (by omega) (by omega)
    have hnotP:¬ P ((σ^j) y.1):=fun hP=>
     jY σ P y (show j < k by omega) ⟨hjpos,hP⟩
    rw[pS,mA,hprev,a0 _ hnotP,pS,mA]
 have hres:=jy ψ P x (jk σ P y) k hk.1
  (hpow k hk.1 (le_refl k))
  (fun j hj0 hjk=>by
   rw[hpow j hj0 (le_of_lt hjk)]
   exact fun hP=>jY σ P y hjk ⟨hj0,hP⟩)
 exact cA sV hres
private structure jl (D:Type*) where
 α:Perm D
 σ:Perm D
 α_invol:∀ d,α (α d)=d
 α_fpfree:∀ d,α d≠d
private def jl.j0 {D:Type*} (R:jl D) (x y:D):Prop :=
 ReflTransGen (fun a b=>b=R.α a\/b=R.σ a) x y
private def jl.j2 {D:Type*} (R:jl D):Prop :=
 ∀ x y:D,R.j0 x y
private lemma jl.jhσ_pow {D:Type*} (R:jl D) (n:ℕ) (x:D):R.j0 x ((R.σ^n) x):=by
 induction n with
|zero=>exact rR
|succ n ih=>
  rw[pS,mA];exact rT ih (Or.inr rfl)
private lemma jl.jfσ {D:Type*} [Finite D] (R:jl D) {x y:D} (h:SameOrbit R.σ x y):R.j0 x y:=by
 obtain ⟨k,rfl⟩:=jj.mp h;exact R.jhσ_pow k x
private lemma jl.j1 {D:Type*} [Finite D] (R:jl D) :
  Equivalence R.j0 where
 refl _:=rR
 trans:=rTr
 symm:=by
  intro x y h
  induction h with
 |refl=>exact rR
 |tail _ hstep ih=>
   refine rTr ?_ ih;rcases hstep with rfl|rfl
   . exact rS (Or.inl (R.α_invol _).symm)
   . exact R.jfσ ((sE R.σ).symm (jj.mpr ⟨1,by simp⟩))
private lemma jl.j7 {D:Type*} (R:jl D) (hconn:R.j2) (P:D->Prop) (hα:∀ x,P (R.α x)↔P x) (hσ:∀ x,P (R.σ x)↔P x) {x y:D}:P x↔P y:=by
 have hdir:∀ {a b},R.j0 a b->P a->P b:=by
  intro a b h
  induction h with
 |refl=>exact id
 |tail _ hstep ih=>
   intro ha;rcases hstep with rfl|rfl
   . exact (hα _).mpr (ih ha)
   . exact (hσ _).mpr (ih ha)
 exact ⟨hdir (hconn x y),hdir (hconn y x)⟩
private lemma jl.j5 {D:Type*} [Finite D] (R:jl D):2 ∣ card D:=by
 classical
 refine ⟨numOrbits R.α,?_⟩;unfold numOrbits;rw[mul_comm,<-Fintype.card_bool,<-Nat.card_eq_fintype_card (α:=Bool),<-Nat.card_prod]
 refine cC (ofBijective
  (fun p:OrbitSet R.α × Bool=>if p.2 then p.1.out else R.α p.1.out)
  ⟨by
    rintro ⟨o1,b1⟩ ⟨o2,b2⟩ h
    have hmk:∀ o:OrbitSet R.α,∀ b:Bool,
      qM (orbitSetoid R.α) (if b then o.out else R.α o.out)=o:=fun o b=>by
     cases b
     . simp only[Bool.false_eq_true,↓reduceIte];have h1:SameOrbit R.α (R.α o.out) o.out :=jj.mpr ⟨1,by simp[R.α_invol]⟩;exact (qS h1).trans (qO o)
     . exact qO o
    have ho:o1=o2:=by dsimp only at h;rw[<-hmk o1 b1,<-hmk o2 b2,h]
    subst ho;cases b1 <;> cases b2
    . rfl
    . exact absurd h.symm (R.α_fpfree o1.out).symm
    . exact absurd h (R.α_fpfree o1.out).symm
    . rfl,
   by
    intro d;set o:=qM (orbitSetoid R.α) d;have hso:SameOrbit R.α o.out d:=qE (qO o);obtain ⟨k,hk⟩:=jj.mp hso
    have hpow:∀ n:ℕ,(R.α^n) o.out=if Even n then o.out else R.α o.out:=fun n=>by
     induction n with
    |zero=>simp
    |succ n ih=>
      rw[pS,mA,ih]
      by_cases hn:Even n
      . simp[hn,Nat.even_add_one]
      . simp[hn,Nat.even_add_one,R.α_invol]
    rw[hpow k] at hk
    by_cases hk2:Even k
    . exact ⟨(o,true),by simpa [hk2] using hk⟩
    . exact ⟨(o,false),by simpa [hk2] using hk⟩⟩).symm
private def jl.j4 {D:Type*} (R:jl D) (P:D->Prop)
  (hPα:∀ d,P (R.α d)↔P d) (hPσ:∀ d,P (R.σ d)↔P d):jl {d // P d} where
 α:=js R.α P hPα
 σ:=js R.σ P hPσ
 α_invol d:=sX (R.α_invol d.1)
 α_fpfree d h:=R.α_fpfree d.1 (cA sV h)
private lemma jl.j8 {D:Type*} (R:jl D) (P:D->Prop) (hPα:∀ d,P (R.α d)↔P d) (hPσ:∀ d,P (R.σ d)↔P d):(R.j4 P hPα hPσ).σ*(R.j4 P hPα hPσ).α=js (R.σ*R.α) P (fun d=>(hPσ (R.α d)).trans (hPα d)):=by
 ext d;rfl
private lemma jl.ja {D:Type*} (R:jl D) (P:D->Prop) (hPα:∀ d,P (R.α d)↔P d) (hPσ:∀ d,P (R.σ d)↔P d) (x y:{d // P d}):(R.j4 P hPα hPσ).j0 x y↔R.j0 x.1 y.1:=by
 constructor
 .
  intro h
  induction h with
 |refl=>exact rR
 |tail _ hstep ih=>
   rcases hstep with rfl|rfl
   . exact rT ih (Or.inl rfl)
   . exact rT ih (Or.inr rfl)
 .
  intro h;obtain ⟨x,hx⟩:=x;obtain ⟨y,hy⟩:=y;dsimp only at h
  induction h with
 |refl=>exact rR
 |@tail b c _ hstep ih=>
   have hb:P b:=by
    rcases hstep with rfl|rfl
    . exact (hPα b).mp hy
    . exact (hPσ b).mp hy
   have h1:=ih hb;rcases hstep with rfl|rfl
   . exact rT h1 (Or.inl rfl)
   . exact rT h1 (Or.inr rfl)
private noncomputable def jl.j3 {D:Type*} [Finite D] (R:jl D) (r:D) :
  jl {d:D // d≠r/\d≠R.α r} where
 α:=js R.α (fun d=>d≠r/\d≠R.α r) (fun d=>by
  constructor
  ·
   rintro ⟨h1,h2⟩
   exact ⟨fun hd=>h2 (hd▸rfl),fun hd=>h1 (by rw[hd,R.α_invol])⟩
  ·
   rintro ⟨h1,h2⟩
   exact ⟨fun hd=>h2 (by rw[<-R.α_invol d,hd]),fun hd=>h1 (R.α.injective hd)⟩)
 σ:=jk R.σ (fun d=>d≠r/\d≠R.α r)
 α_invol d:=sX (R.α_invol d.1)
 α_fpfree d h:=R.α_fpfree d.1 (cA sV h)
private lemma jl.j9 {D:Type*} [Finite D] [DecidableEq D]
  (R:jl D) (r:D) :
  (R.j3 r).σ*(R.j3 r).α =
   jk (R.σ*R.α*swap r (R.α r)) (fun d=>d≠r/\d≠R.α r) :=
 (lN R.σ R.α R.α_invol r (R.α_fpfree r)).symm
private lemma jl.jc {D:Type*} [Finite D] [DecidableEq D]
  (R:jl D) (r:D) :
  let P:D->Prop:=fun d=>d≠r/\d≠R.α r
  let ψ:=R.σ*R.α*swap r (R.α r)
  card {o:OrbitSet R.σ // ∀ x,qM (orbitSetoid R.σ) x=o->¬ P x} =
  card {o:OrbitSet ψ // ∀ x,qM (orbitSetoid ψ) x=o->¬ P x}:=by
 intro P ψ
 have a0:∀ z,¬ P z->ψ z=R.σ z:=fun z hz=>by
  have hzor:z=r\/z=R.α r:=by simp only[P,not_and_or,not_ne_iff] at hz;exact hz
  rcases hzor with rfl|rfl
  . simp[ψ,mul_apply,swap_apply_left,R.α_invol]
  . simp[ψ,mul_apply,swap_apply_right]
 have hsame:∀ a,(∀ x,SameOrbit R.σ x a->¬ P x)->∀ x,SameOrbit ψ x a↔SameOrbit R.σ x a:=by
  intro a ha
  have hpow:∀ n:ℕ,(ψ^n) a=(R.σ^n) a:=fun n=>by
    induction n with
   |zero=>rfl
   |succ n ih=>
     rw[pS,mA,ih,a0]
     . rw[pS,mA]
     . exact ha _ ((sE R.σ).symm (jj.mpr ⟨n,rfl⟩))
  intro x;have hsym1:SameOrbit ψ x a↔SameOrbit ψ a x :=⟨(sE ψ).symm,(sE ψ).symm⟩;have hsym2:SameOrbit R.σ x a↔SameOrbit R.σ a x :=⟨(sE R.σ).symm,(sE R.σ).symm⟩;rw[hsym1,hsym2,jj,jj];exact exists_congr fun n=>by rw[hpow n]
 have hsame':∀ a,(∀ x,SameOrbit ψ x a->¬ P x)->∀ x,SameOrbit R.σ x a↔SameOrbit ψ x a:=by
  intro a ha
  have hpow:∀ n:ℕ,(R.σ^n) a=(ψ^n) a:=fun n=>by
    induction n with
   |zero=>rfl
   |succ n ih=>
     rw[pS,mA,ih,<-a0]
     . rw[pS];rfl
     . exact ha _ ((sE ψ).symm (jj.mpr ⟨n,rfl⟩))
  intro x;have hsym1:SameOrbit R.σ x a↔SameOrbit R.σ a x :=⟨(sE R.σ).symm,(sE R.σ).symm⟩;have hsym2:SameOrbit ψ x a↔SameOrbit ψ a x :=⟨(sE ψ).symm,(sE ψ).symm⟩;rw[hsym1,hsym2,jj,jj];exact exists_congr fun n=>by rw[hpow n]
 refine cC (ofBijective
  (fun⟨o,ho⟩=>⟨qM (orbitSetoid ψ) o.out,fun x hx=>by
    have ha:∀ y,SameOrbit R.σ y o.out->¬ P y:=fun y hy=>
     ho y ((qS hy).trans (qO o))
    have h1:SameOrbit R.σ x o.out:=(hsame o.out ha x).mp (qE hx)
    exact ha x h1⟩)
  ⟨by
    rintro ⟨o1,ho1⟩ ⟨o2,ho2⟩ h
    have a1:∀ y,SameOrbit R.σ y o1.out->¬ P y:=fun y hy=>
     ho1 y ((qS hy).trans (qO o1))
    have h1:SameOrbit ψ o1.out o2.out:=qE (cA sV h);have h2:SameOrbit R.σ o2.out o1.out :=(hsame o1.out a1 o2.out).mp ((sE ψ).symm h1);exact sX ((qO o1).symm.trans ((qS ((sE R.σ).symm h2)).trans (qO o2))),
   by
    rintro ⟨o,ho⟩
    have ha:∀ y,SameOrbit ψ y o.out->¬ P y:=fun y hy=>
     ho y ((qS hy).trans (qO o))
    refine ⟨⟨qM (orbitSetoid R.σ) o.out,fun x hx=>
     ha x ((hsame' o.out ha x).mp (qE hx))⟩,sX ?_⟩
    have h1:SameOrbit R.σ (qM (orbitSetoid R.σ) o.out).out o.out :=qE (qO (qM (orbitSetoid R.σ) o.out))
    exact (qS ((hsame' o.out ha _).mp h1)).trans (qO o)⟩)
private lemma jl.jb {D:Type*} [Finite D] [DecidableEq D]
  (R:jl D) (hconn:R.j2) (r:D)
  (hT:∃ d:D,d≠r/\d≠R.α r) :
  let P:D->Prop:=fun d=>d≠r/\d≠R.α r
  (¬ (R.σ r=r/\R.σ (R.α r)=R.α r)) /\
  card {o:OrbitSet R.σ // ∀ x,qM (orbitSetoid R.σ) x=o->¬ P x} =
   if R.σ r=r\/R.σ (R.α r)=R.α r then 1 else 0:=by
 intro P;obtain ⟨d0,hd0⟩:=hT
 have hnot_inv:¬ (∀ x,¬ P (R.σ x)↔¬ P x):=by
  intro hσP
  have a0:∀ x,¬ P (R.α x)↔¬ P x:=fun x=>by
   simp only[P,not_and_or,not_ne_iff];constructor
   .
    rintro (h|h)
    . right;rw[<-R.α_invol x,h]
    . left;exact R.α.injective h
   .
    rintro (rfl|rfl)
    . right;rfl
    . left;exact R.α_invol r
  have hconst:=R.j7 hconn (fun x=>¬ P x) a0 hσP (x:=r) (y:=d0)
  exact (hconst.mp (by simp[P])) hd0
 have hnotboth:¬ (R.σ r=r/\R.σ (R.α r)=R.α r):=by
  rintro ⟨h1,h2⟩;apply hnot_inv;intro x;simp only[P,not_and_or,not_ne_iff];constructor
  .
   rintro (hx|hx)
   . left;exact R.σ.injective (hx.trans h1.symm)
   . right;exact R.σ.injective (hx.trans h2.symm)
  .
   rintro (rfl|rfl)
   . exact Or.inl h1
   . exact Or.inr h2
 have hnot2cyc:¬ (R.σ r=R.α r/\R.σ (R.α r)=r):=by
  rintro ⟨h1,h2⟩;apply hnot_inv;intro x;simp only[P,not_and_or,not_ne_iff];constructor
  .
   rintro (hx|hx)
   . right;exact R.σ.injective (hx.trans h2.symm)
   . left;exact R.σ.injective (hx.trans h1.symm)
  .
   rintro (rfl|rfl)
   . exact Or.inr h1
   . exact Or.inl h2
 refine ⟨hnotboth,?_⟩
 have hchar:∀ o:OrbitSet R.σ,
   (∀ x,qM (orbitSetoid R.σ) x=o->¬ P x) ↔
   (R.σ r=r/\o=qM (orbitSetoid R.σ) r) \/
   (R.σ (R.α r)=R.α r/\o=qM (orbitSetoid R.σ) (R.α r)):=by
  intro o;constructor
  .
   intro ho
   have hout:o.out=r\/o.out=R.α r:=by have:=ho o.out (qO o);simp only[P,not_and_or,not_ne_iff] at this;exact this
   rcases hout with h|h
   .
    have hsr:R.σ r=r\/R.σ r=R.α r:=by have:=ho (R.σ r) ((qS ((sE R.σ).symm (jj.mpr ⟨1,by simp⟩))).trans (h▸qO o));simp only[P,not_and_or,not_ne_iff] at this;exact this
    rcases hsr with h1|h1
    . exact Or.inl ⟨h1,(qO o).symm.trans (by rw[h])⟩
    .
     have hs2:R.σ (R.α r)=r\/R.σ (R.α r)=R.α r:=by
      have:=ho (R.σ (R.α r)) ((qS ((sE R.σ).symm
       (jj.mpr ⟨2,by rw[pow_two,mA,h1]⟩))).trans
       (h▸qO o))
      simp only[P,not_and_or,not_ne_iff] at this;exact this
     rcases hs2 with h2|h2
     . exact absurd ⟨h1,h2⟩ hnot2cyc
     . exact absurd (R.σ.injective (h1.trans h2.symm)) (R.α_fpfree r).symm
   .
    have hsar:R.σ (R.α r)=r\/R.σ (R.α r)=R.α r:=by have:=ho (R.σ (R.α r)) ((qS ((sE R.σ).symm (jj.mpr ⟨1,by simp⟩))).trans (h▸qO o));simp only[P,not_and_or,not_ne_iff] at this;exact this
    rcases hsar with h1|h1
    .
     have hs2:R.σ r=r\/R.σ r=R.α r:=by
      have:=ho (R.σ r) ((qS ((sE R.σ).symm
       (jj.mpr ⟨2,by rw[pow_two,mA,h1]⟩))).trans
       (h▸qO o))
      simp only[P,not_and_or,not_ne_iff] at this;exact this
     rcases hs2 with h2|h2
     . exact absurd (R.σ.injective (h1.trans h2.symm)) (R.α_fpfree r)
     . exact absurd ⟨h2,h1⟩ hnot2cyc
    . exact Or.inr ⟨h1,(qO o).symm.trans (by rw[h])⟩
  .
   rintro (⟨h1,rfl⟩|⟨h1,rfl⟩) x hx
   .
    obtain ⟨k,hk⟩:=jj.mp ((sE R.σ).symm (qE hx))
    have hfix:∀ n,(R.σ^n) r=r:=fun n=>by
     induction n with
    |zero=>rfl
    |succ n ih=>rw[pS,mA,ih,h1]
    have:x=r:=hk.symm.trans (hfix k);subst this;simp[P]
   .
    obtain ⟨k,hk⟩:=jj.mp ((sE R.σ).symm (qE hx))
    have hfix:∀ n,(R.σ^n) (R.α r)=R.α r:=fun n=>by
     induction n with
    |zero=>rfl
    |succ n ih=>rw[pS,mA,ih,h1]
    have:x=R.α r:=hk.symm.trans (hfix k);subst this;simp[P]
 by_cases hcase:R.σ r=r\/R.σ (R.α r)=R.α r
 .
  simp only[if_pos hcase];rcases hcase with h1|h2
  .
   have:Unique {o:OrbitSet R.σ // ∀ x,qM (orbitSetoid R.σ) x=o->¬ P x} :=
    {
     default:=⟨qM (orbitSetoid R.σ) r,(hchar _).mpr (Or.inl ⟨h1,rfl⟩)⟩
     uniq:=fun⟨o,ho⟩=>by
      rcases (hchar o).mp ho with ⟨_,rfl⟩|⟨h2,_⟩
      . rfl
      . exact absurd ⟨h1,h2⟩ hnotboth }
   exact Nat.card_unique
  .
   have:Unique {o:OrbitSet R.σ // ∀ x,qM (orbitSetoid R.σ) x=o->¬ P x} :=
    {
     default:=⟨qM (orbitSetoid R.σ) (R.α r),(hchar _).mpr (Or.inr ⟨h2,rfl⟩)⟩
     uniq:=fun⟨o,ho⟩=>by
      rcases (hchar o).mp ho with ⟨h1,_⟩|⟨_,rfl⟩
      . exact absurd ⟨h1,h2⟩ hnotboth
      . rfl }
   exact Nat.card_unique
 .
  simp only[if_neg hcase]
  have:IsEmpty {o:OrbitSet R.σ // ∀ x,qM (orbitSetoid R.σ) x=o->¬ P x} :=
   ⟨fun⟨o,ho⟩=>by
    rcases (hchar o).mp ho with ⟨h1,_⟩|⟨h2,_⟩
    . exact hcase (Or.inl h1)
    . exact hcase (Or.inr h2)⟩
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)
private lemma jl.je {D:Type*} [Finite D] [DecidableEq D]
  (R:jl D) (hconn:R.j2) (r:D)
  (C:{d:D // d≠r/\d≠R.α r}->Prop)
  (hCα:∀ x,C ((R.j3 r).α x)↔C x)
  (hCσ:∀ x,C ((R.j3 r).σ x)↔C x)
  (hC_pos:∃ x,C x) (hC_neg:∃ x,¬ C x) :
  let P:D->Prop:=fun d=>d≠r/\d≠R.α r
  (P (R.σ r)/\P (R.σ (R.α r))) /\
  (∀(hr:P (R.σ r)) (har:P (R.σ (R.α r))),¬ (C ⟨R.σ r,hr⟩↔C ⟨R.σ (R.α r),har⟩)) /\
  SameOrbit (R.σ*R.α) r (R.α r):=by
 intro P;let E:D->Prop:=fun d=>∃ y:{d:D // P d},SameOrbit R.σ d y.1/\C y
 have a0:∀ d,E (R.σ d)↔E d:=fun d=>by
  refine exists_congr fun y=>and_congr_left fun _=>?_
  exact ⟨fun h=>(sE R.σ).trans (jj.mpr ⟨1,by simp⟩) h,
      fun h=>(sE R.σ).trans ((sE R.σ).symm
       (jj.mpr ⟨1,by simp⟩)) h⟩
 have hE_T:∀ y:{d:D // P d},E y.1↔C y:=fun y=>by
  constructor
  . rintro ⟨z,hso,hCz⟩;have hso':SameOrbit (R.j3 r).σ y z:=(kf R.σ P y z).mpr hso;exact (kg hCσ hso').mpr hCz
  . intro hCy;exact ⟨y,(sE R.σ).refl y.1,hCy⟩
 have hE_not_const:¬ (∀ d1 d2,E d1↔E d2):=by intro h;obtain ⟨x,hx⟩:=hC_pos;obtain ⟨y,hy⟩:=hC_neg;exact hy ((hE_T y).mp ((h x.1 y.1).mp ((hE_T x).mpr hx)))
 have a1:∀ y:{d:D // P d},E (R.α y.1)↔E y.1:=fun y=>by
  have b3:P (R.α y.1):=((R.j3 r).α y).2;rw[hE_T ⟨R.α y.1,b3⟩,hE_T y];exact hCα y
 have hE_diff:¬ (E r↔E (R.α r)):=by
  intro heq
  have b2:∀ d,E (R.α d)↔E d:=fun d=>by
   by_cases hd:P d
   . exact a1 ⟨d,hd⟩
   .
    have hdor:d=r\/d=R.α r:=by simp only[P,not_and_or,not_ne_iff] at hd;exact hd
    rcases hdor with h|h
    . rw[h];exact heq.symm
    . rw[h,R.α_invol];exact heq
  exact hE_not_const fun d1 d2=>R.j7 hconn E b2 a0
 have a7:R.σ r≠r:=by
  intro hfix;let E':D->Prop:=fun d=>if d=r then E (R.α r) else E d
  have a5:∀ d,E' (R.σ d)↔E' d:=fun d=>by
   by_cases hd:d=r
   . rw[hd];simp[E',hfix]
   .
    have a8:R.σ d≠r:=fun h=>hd (R.σ.injective (h.trans hfix.symm))
    simp[E',hd,a8,a0]
  have a6:∀ d,E' (R.α d)↔E' d:=fun d=>by
   by_cases hd:P d
   . have a9:P (R.α d):=((R.j3 r).α ⟨d,hd⟩).2;simp[E',hd.1,a9.1,a1 ⟨d,hd⟩]
   .
    have hdor:d=r\/d=R.α r:=by simp only[P,not_and_or,not_ne_iff] at hd;exact hd
    rcases hdor with h|h
    . rw[h];simp[E']
    . rw[h];simp[E',R.α_invol]
  obtain ⟨x,hx⟩:=hC_pos;obtain ⟨y,hy⟩:=hC_neg;have hxy:=R.j7 hconn E' a6 a5 (x:=x.1) (y:=y.1);simp only[E',if_neg x.2.1,if_neg y.2.1,hE_T] at hxy;exact hy (hxy.mp hx)
 have a2:R.σ (R.α r)≠R.α r:=by
  intro hfix;let E':D->Prop:=fun d=>if d=R.α r then E r else E d
  have a5:∀ d,E' (R.σ d)↔E' d:=fun d=>by
   by_cases hd:d=R.α r
   . rw[hd];simp[E',hfix]
   .
    have a8:R.σ d≠R.α r:=fun h=>hd (R.σ.injective (h.trans hfix.symm))
    simp[E',hd,a8,a0]
  have a6:∀ d,E' (R.α d)↔E' d:=fun d=>by
   by_cases hd:P d
   . have a9:P (R.α d):=((R.j3 r).α ⟨d,hd⟩).2;simp[E',hd.2,a9.2,a1 ⟨d,hd⟩]
   .
    have hdor:d=r\/d=R.α r:=by simp only[P,not_and_or,not_ne_iff] at hd;exact hd
    rcases hdor with h|h
    . rw[h];simp[E']
    . rw[h];simp[E',R.α_invol]
  obtain ⟨x,hx⟩:=hC_pos;obtain ⟨y,hy⟩:=hC_neg;have hxy:=R.j7 hconn E' a6 a5 (x:=x.1) (y:=y.1);simp only[E',if_neg x.2.2,if_neg y.2.2,hE_T] at hxy;exact hy (hxy.mp hx)
 have a3:R.σ r≠R.α r:=fun h=>hE_diff ((a0 r).symm.trans (by rw[h]))
 have a4:R.σ (R.α r)≠r:=fun h=>hE_diff (((a0 (R.α r)).symm.trans (by rw[h])).symm)
 have hP1:P (R.σ r):=⟨a7,a3⟩;have hP2:P (R.σ (R.α r)):=⟨a4,a2⟩
 have hdiffC:∀(hr:P (R.σ r)) (har:P (R.σ (R.α r))),
   ¬ (C ⟨R.σ r,hr⟩↔C ⟨R.σ (R.α r),har⟩):=fun hr har hiff=>by
  apply hE_diff;rw[<-a0 r,<-a0 (R.α r),hE_T ⟨R.σ r,hr⟩,hE_T ⟨R.σ (R.α r),har⟩];exact hiff
 set ψ:=R.σ*R.α*swap r (R.α r)
 have b4:∀ d,E (ψ d)↔E d:=fun d=>by
  by_cases hd:P d
  .
   have h1:ψ d=R.σ (R.α d):=by simp[ψ,mul_apply,swap_apply_of_ne_of_ne hd.1 hd.2]
   rw[h1,a0,a1 ⟨d,hd⟩]
  .
   have hdor:d=r\/d=R.α r:=by simp only[P,not_and_or,not_ne_iff] at hd;exact hd
   rcases hdor with h|h
   .
    rw[h]
    have h1:ψ r=R.σ r:=by simp[ψ,mul_apply,swap_apply_left,R.α_invol]
    rw[h1,a0]
   .
    rw[h]
    have h1:ψ (R.α r)=R.σ (R.α r):=by simp[ψ,mul_apply,swap_apply_right]
    rw[h1,a0]
 have b0:¬ SameOrbit ψ r (R.α r):=fun h=>hE_diff (kg b4 h)
 have b1:SameOrbit (R.σ*R.α) r (R.α r):=by
  have hmul:=(kk ψ b0).1;have hback:ψ*swap r (R.α r)=R.σ*R.α:=by simp[ψ,mul_assoc]
  rwa [hback] at hmul
 exact ⟨⟨hP1,hP2⟩,hdiffC,b1⟩
private lemma jl.j6 {D:Type*} [Finite D] [DecidableEq D]
  (R:jl D) (hconn:R.j2) (r:D)
  (hdisc:¬ (R.j3 r).j2) :
  let P:D->Prop:=fun d=>d≠r/\d≠R.α r
  ∃ (hr:P (R.σ r)) (har:P (R.σ (R.α r))),
    let C1:{d // P d}->Prop:=fun x=>(R.j3 r).j0 x ⟨R.σ r,hr⟩
    (∀ x,C1 ((R.j3 r).α x)↔C1 x) /\
    (∀ x,C1 ((R.j3 r).σ x)↔C1 x) /\
    ¬ C1 ⟨R.σ (R.α r),har⟩ /\
    (∀ x,¬ C1 x↔(R.j3 r).j0 x ⟨R.σ (R.α r),har⟩) /\
    SameOrbit (R.σ*R.α) r (R.α r):=by
 intro P;set R_T:=R.j3 r
 have hstep_inv:∀ y:{d // P d},
    (∀ x,R_T.j0 (R_T.α x) y↔R_T.j0 x y) /\
    (∀ x,R_T.j0 (R_T.σ x) y↔R_T.j0 x y):=fun y=>
  ⟨fun x=>⟨fun h=>(R_T.j1.trans (rS (Or.inl rfl))) h,
        fun h=>(R_T.j1.trans
         (rS (Or.inl (R_T.α_invol x).symm))) h⟩,
   fun x=>⟨fun h=>(R_T.j1.trans (rS (Or.inr rfl))) h,
        fun h=>(R_T.j1.trans (R_T.j1.symm
         (rS (Or.inr rfl)))) h⟩⟩
 unfold jl.j2 at hdisc;push Not at hdisc;obtain ⟨x0,y0,hxy0⟩:=hdisc;set C0:{d // P d}->Prop:=fun x=>R_T.j0 x x0
 have hC0_pos:∃ x,C0 x:=⟨x0,rR⟩;have hC0_neg:∃ x,¬ C0 x:=⟨y0,fun h=>hxy0 (R_T.j1.symm h)⟩
 obtain ⟨⟨hr,har⟩,hdiff0,hso_p⟩ :=R.je hconn r C0 (hstep_inv x0).1 (hstep_inv x0).2 hC0_pos hC0_neg;refine ⟨hr,har,(hstep_inv ⟨R.σ r,hr⟩).1,(hstep_inv ⟨R.σ r,hr⟩).2,?_,?_,hso_p⟩
 . intro hsame;apply hdiff0 hr har;exact ⟨fun h=>(R_T.j1.trans hsame) h,fun h=>(R_T.j1.trans (R_T.j1.symm hsame)) h⟩
 .
  intro x;constructor
  .
    intro hnotC1;by_contra hnotC2;set U:{d // P d}->Prop :=fun z=>R_T.j0 z ⟨R.σ r,hr⟩\/R_T.j0 z ⟨R.σ (R.α r),har⟩
    have a1:∀ z,U (R_T.α z)↔U z:=fun z=>
     or_congr ((hstep_inv _).1 z) ((hstep_inv _).1 z)
    have a0:∀ z,U (R_T.σ z)↔U z:=fun z=>
     or_congr ((hstep_inv _).2 z) ((hstep_inv _).2 z)
    have hUpos:∃ z,U z:=⟨⟨R.σ r,hr⟩,Or.inl rR⟩;have hUneg:∃ z,¬ U z:=⟨x,fun h=>h.elim hnotC1 hnotC2⟩
    have hdiffU:=(R.je hconn r U a1 a0 hUpos hUneg).2.1 hr har;exact hdiffU ⟨fun _=>Or.inr rR,fun _=>Or.inl rR⟩
  . intro hC2 hC1;have hsame:R_T.j0 ⟨R.σ (R.α r),har⟩ ⟨R.σ r,hr⟩ :=R_T.j1.trans (R_T.j1.symm hC2) hC1;apply hdiff0 hr har;exact ⟨fun h=>(R_T.j1.trans hsame) h,fun h=>(R_T.j1.trans (R_T.j1.symm hsame)) h⟩
private lemma jl.jg:∀ n:ℕ,∀(D:Type*) [Finite D] [DecidableEq D] (R:jl D),R.j2->card D=n->0 < n -> numOrbits R.σ+numOrbits (R.σ*R.α)<=n / 2+2:=by
 intro n
 induction n using Nat.strongRecOn with
|ind n ih=>
  intro D _ _ R hconn hn hn0;have heven:2 ∣ n:=hn▸R.j5;have hne:Nonempty D:=card_pos_iff.mp (hn.symm▸hn0) |>.1;obtain ⟨r⟩:=hne
  by_cases hn2:n<=2
  .
   have hn_eq:n=2:=by obtain ⟨k,hk⟩:=heven;omega
   have hD_sub:∀ d:D,d=r\/d=R.α r:=by
    intro d;by_contra hd;push Not at hd
    have hcard3:3<=card D:=by
     have:Fintype D:=Fintype.ofFinite D;rw[Nat.card_eq_fintype_card];have hsub:({r,R.α r,d}:Finset D).card<=Fintype.card D:=Finset.card_le_univ _
     have h3:({r,R.α r,d}:Finset D).card=3:=by
      rw[Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,Finset.card_singleton]
      . simp[hd.2.symm]
      . simp[(R.α_fpfree r).symm,hd.1.symm]
     omega
    omega
   have a0:R.σ=1\/R.σ=R.α:=by
    rcases hD_sub (R.σ r) with h1|h1
    .
     left;ext d;rcases hD_sub d with rfl|rfl
     . exact h1
     .
      rcases hD_sub (R.σ (R.α r)) with h2|h2
      . exact absurd (R.σ.injective (h2.trans h1.symm)) (R.α_fpfree r)
      . exact h2
    .
     right;ext d;rcases hD_sub d with rfl|rfl
     . exact h1
     .
      rcases hD_sub (R.σ (R.α r)) with h2|h2
      . exact h2.trans (R.α_invol r).symm
      . exact absurd (R.σ.injective (h2.trans h1.symm)) (R.α_fpfree r)
   have hnum1:numOrbits (1:Perm D)=2:=by
    unfold numOrbits
    have e:OrbitSet (1:Perm D)≃D :=
     ofBijective (Quotient.lift id fun a b ⟨k,hk⟩=>by simpa using hk)
      ⟨fun u v huv=>by
        induction u using qI with|_ a=>
        induction v using qI with|_ b=>
        exact qS ⟨0,by simpa using huv⟩,
       fun d=>⟨qM _ d,rfl⟩⟩
    rw[cC e,hn,hn_eq]
   have a2:numOrbits R.α=1:=by
    unfold numOrbits
    have:Unique (OrbitSet R.α) :=
     {
      default:=qM _ r
      uniq:=fun u=>by
        induction u using qI with|_ d=>
        rcases hD_sub d with rfl|rfl
        . rfl
        . exact qS (jj.mpr ⟨1,by simp[R.α_invol]⟩) }
    exact Nat.card_unique
   rcases a0 with hσ1|hσα
   . rw[hσ1,one_mul,hnum1,a2,hn_eq]
   .
    have hmul:R.σ*R.α=1:=by rw[hσα];ext d;simp[mul_apply,R.α_invol]
    rw[hmul,hσα,a2,hnum1,hn_eq]
  .
   have hn4:4<=n:=by obtain ⟨k,hk⟩:=heven;omega
   set P:D->Prop:=fun d=>d≠r/\d≠R.α r
   set T:={d:D // P d}
   have hcardT:card T=n-2:=by
    have:Fintype D:=Fintype.ofFinite D;have:Fintype T:=Fintype.ofFinite T;rw[Nat.card_eq_fintype_card]
    have hcompl:card T+card {d:D // ¬ P d}=card D:=by
     rw[<-card_sum]
     refine cC
      {
        toFun:=fun s=>match s with|inl x=>x.1|inr x=>x.1
        invFun:=fun d=>if hd:P d then inl ⟨d,hd⟩ else inr ⟨d,hd⟩
        left_inv:=fun s=>by rcases s with ⟨d,hd⟩|⟨d,hd⟩ <;> simp[hd]
        right_inv:=fun d=>by by_cases hd:P d <;> simp[hd] }
    have h2:card {d:D // ¬ P d}=2:=by
     have e:{d:D // ¬ P d}≃Bool :=
      ofBijective (fun x=>decide (x.1=r))
        ⟨fun⟨a,ha⟩ ⟨b,hb⟩ h=>by
          have ha':a=r\/a=R.α r:=by simp only[P,not_and_or,not_ne_iff] at ha;exact ha
          have hb':b=r\/b=R.α r:=by simp only[P,not_and_or,not_ne_iff] at hb;exact hb
          rcases ha' with ha1|ha1 <;> rcases hb' with hb1|hb1
          . exact sX (ha1.trans hb1.symm)
          . simp[ha1,hb1,R.α_fpfree r] at h
          . simp[ha1,hb1,R.α_fpfree r] at h
          . exact sX (ha1.trans hb1.symm),
         fun b=>by
          cases b
          . exact ⟨⟨R.α r,by simp[P]⟩,by simp[R.α_fpfree r]⟩
          . exact ⟨⟨r,by simp[P]⟩,by simp⟩⟩
     rw[cC e,Nat.card_eq_fintype_card,Fintype.card_bool]
    rw[Nat.card_eq_fintype_card] at hcompl;omega
   have hT_nonempty:∃ d:D,P d:=by
    have hpos:0 < card T:=by omega
    obtain ⟨⟨d,hd⟩⟩:=(card_pos_iff.mp hpos).1;exact ⟨d,hd⟩
   set R_T:=R.j3 r;set ψ:=R.σ*R.α*swap r (R.α r);have hlost_eq:=R.jc r;obtain ⟨_,hlost_card⟩:=R.jb hconn r hT_nonempty
   have hV_rel:numOrbits R_T.σ +
     card {o:OrbitSet R.σ // ∀ x,qM (orbitSetoid R.σ) x=o->¬ P x} =
     numOrbits R.σ:=kb R.σ P
   have hF_rel:numOrbits (R_T.σ*R_T.α) +
     card {o:OrbitSet ψ // ∀ x,qM (orbitSetoid ψ) x=o->¬ P x} =
     numOrbits ψ:=by
    rw[R.j9 r];exact kb ψ P
   by_cases hTconn:R_T.j2
   .
    have hIH:=ih (n-2) (by omega) T R_T hTconn hcardT (by omega)
    by_cases hleaf:R.σ r=r\/R.σ (R.α r)=R.α r
    .
     have a1:SameOrbit (R.σ*R.α) r (R.α r):=by
      rcases hleaf with h1|h1
      . exact (sE _).symm (jj.mpr ⟨1,by simp[mul_apply,R.α_invol,h1]⟩)
      . exact jj.mpr ⟨1,by simp[mul_apply,h1]⟩
     have a5:numOrbits ψ=numOrbits (R.σ*R.α)+1 :=(ka (R.σ*R.α) (R.α_fpfree r).symm a1).2.2.2.2;rw[iP hleaf] at hlost_card;rw[<-hlost_eq,hlost_card] at hF_rel;rw[hlost_card] at hV_rel;omega
    .
     rw[iN hleaf] at hlost_card;rw[<-hlost_eq,hlost_card] at hF_rel;rw[hlost_card] at hV_rel
     have hq_le:numOrbits (R.σ*R.α)<=numOrbits ψ+1:=by
      by_cases hso:SameOrbit (R.σ*R.α) r (R.α r)
      . have h1:numOrbits ψ=numOrbits (R.σ*R.α)+1 :=(ka (R.σ*R.α) (R.α_fpfree r).symm hso).2.2.2.2;omega
      . have h1:numOrbits ψ+1=numOrbits (R.σ*R.α) :=(kk (R.σ*R.α) hso).2.2.2;omega
     omega
   .
    obtain ⟨hr,har,hC1α,hC1σ,hnotC₁,hcomp2,a1⟩ :=R.j6 hconn r hTconn;set C1:T->Prop:=fun x=>R_T.j0 x ⟨R.σ r,hr⟩
    have a4:∀ x,¬ C1 (R_T.α x)↔¬ C1 x:=fun x=>not_congr (hC1α x)
    have a3:∀ x,¬ C1 (R_T.σ x)↔¬ C1 x:=fun x=>not_congr (hC1σ x)
    set R1:=R_T.j4 C1 hC1α hC1σ;set R2:=R_T.j4 (fun x=>¬ C1 x) a4 a3
    have a7:R1.j2:=fun x y=>by
     rw[R_T.ja];exact R_T.j1.trans x.2 (R_T.j1.symm y.2)
    have a6:R2.j2:=fun x y=>by
     rw[R_T.ja];exact R_T.j1.trans ((hcomp2 x.1).mp x.2) (R_T.j1.symm ((hcomp2 y.1).mp y.2))
    set n1:=card {x:T // C1 x};set n2:=card {x:T // ¬ C1 x}
    have hcard12:n1+n2=n-2:=by
     rw[<-hcardT,<-card_sum]
     classical
     refine cC
      {
        toFun:=fun s=>match s with|inl x=>x.1|inr x=>x.1
        invFun:=fun x=>if hx:C1 x then inl ⟨x,hx⟩ else inr ⟨x,hx⟩
        left_inv:=fun s=>by rcases s with ⟨x,hx⟩|⟨x,hx⟩ <;> simp[hx]
        right_inv:=fun x=>by by_cases hx:C1 x <;> simp[hx] }
    have hpos1:0 < n1 :=card_pos_iff.mpr ⟨⟨⟨⟨R.σ r,hr⟩,rR⟩⟩,inferInstance⟩;have hpos2:0 < n2 :=card_pos_iff.mpr ⟨⟨⟨⟨R.σ (R.α r),har⟩,hnotC₁⟩⟩,inferInstance⟩;have heven1:2 ∣ n1:=R1.j5;have heven2:2 ∣ n2:=R2.j5;have hIH1:=ih n1 (by omega) {x:T // C1 x} R1 a7 rfl hpos1;have hIH2:=ih n2 (by omega) {x:T // ¬ C1 x} R2 a6 rfl hpos2;have hV_part:numOrbits R_T.σ=numOrbits R1.σ+numOrbits R2.σ :=k4 R_T.σ C1 hC1σ
    have hF_part:numOrbits (R_T.σ*R_T.α) =
      numOrbits (R1.σ*R1.α)+numOrbits (R2.σ*R2.α):=by
     rw[R_T.j8 C1 hC1α hC1σ,R_T.j8 (fun x=>¬ C1 x) a4 a3]
     exact k4 (R_T.σ*R_T.α) C1 (fun x=>(hC1σ (R_T.α x)).trans (hC1α x))
    have hno_leaf:¬ (R.σ r=r\/R.σ (R.α r)=R.α r):=by
     rintro (h1|h1)
     . exact hr.1 h1
     . exact har.2 h1
    rw[iN hno_leaf] at hlost_card;rw[<-hlost_eq,hlost_card] at hF_rel;rw[hlost_card] at hV_rel;have a5:numOrbits ψ=numOrbits (R.σ*R.α)+1 :=(ka (R.σ*R.α) (R.α_fpfree r).symm a1).2.2.2.2;obtain ⟨k1,hk1⟩:=heven1;obtain ⟨k2,hk2⟩:=heven2;omega
private lemma jl.jd {D:Type*} [Finite D] [DecidableEq D]
  (R:jl D) (hconn:R.j2) [Nonempty D] :
  numOrbits R.σ+numOrbits (R.σ*R.α)<=card D / 2+2 :=
 jl.jg (card D) D R hconn rfl Nat.card_pos
private def jJ {m:ℕ} (M:LabeledMap m):jl (Fin (2*m)) where
 α:=M.α
 σ:=M.σ
 α_invol:=M.α_invol
 α_fpfree:=M.α_fpfree
private lemma jN {D:Type*} [Finite D] [DecidableEq D]
  (r:D) (k:ℕ) (hk:0 < k) (hcard:card D=2*k) :
  ∃ e:Fin (2*k)≃D,e ⟨0,by omega⟩=r:=by
 have h0:0 < 2*k:=by omega
 let e0:Fin (2*k)≃D:=(Finite.equivFinOfCardEq hcard).symm;refine ⟨(swap (⟨0,h0⟩:Fin (2*k)) (e0.symm r)).trans e0,?_⟩;simp[Equiv.trans_apply]
private noncomputable def ke {D:Type*} [Finite D] [DecidableEq D]
  (R:jl D) (r:D) (k:ℕ) (hk:0 < k) (hcard:card D=2*k)
  (hconn:R.j2) (hplan:numOrbits R.σ+numOrbits (R.σ*R.α)=k+2) :
  LabeledMap k :=
 let e:Fin (2*k)≃D:=choose (jN r k hk hcard)
 {
  hm:=hk
  α:=(e.trans R.α).trans e.symm
  σ:=(e.trans R.σ).trans e.symm
  α_invol:=fun d=>by simp[R.α_invol]
  α_fpfree:=fun d h=>R.α_fpfree (e d) (e.symm.injective (by simpa using h))
  connected:=fun d₁ d₂=>by
   have hpath:=hconn (e d₁) (e d₂)
   suffices ∀ a b,R.j0 a b ->
     ReflTransGen (fun x y=>y=e.symm (R.α (e x))\/y=e.symm (R.σ (e x)))
      (e.symm a) (e.symm b) by
    simpa using this (e d₁) (e d₂) hpath
   intro a b h
   induction h with
  |refl=>exact rR
  |tail _ hstep ih=>
    rcases hstep with rfl|rfl
    · exact rT ih (Or.inl (by simp))
    · exact rT ih (Or.inr (by simp))
  planar:=by
   have h1:numOrbits ((e.trans R.σ).trans e.symm)=numOrbits R.σ :=
    km e _ R.σ (fun x=>by simp)
   have h2:numOrbits (((e.trans R.σ).trans e.symm)*((e.trans R.α).trans e.symm)) =
     numOrbits (R.σ*R.α) :=
    km e _ (R.σ*R.α) (fun x=>by simp[mul_apply])
   rw[h1,h2,hplan] }
private noncomputable def jw {D:Type*} [Finite D] [DecidableEq D]
  (R:jl D) (r:D) (k:ℕ) (hk:0 < k) (hcard:card D=2*k)
  (hconn:R.j2) (hplan:numOrbits R.σ+numOrbits (R.σ*R.α)=k+2) :
  RootedMap k :=
 qM (mapIsoSetoid k) (ke R r k hk hcard hconn hplan)
private lemma kA {D1 D2:Type*} [Finite D1] [DecidableEq D1] [Finite D2] [DecidableEq D2] (R1:jl D1) (r1:D1) (R2:jl D2) (r2:D2) (k:ℕ) (hk:0 < k) (hc1:card D1=2*k) (hconn1:R1.j2) (hp₁:numOrbits R1.σ+numOrbits (R1.σ*R1.α)=k+2) (hc2:card D2=2*k) (hconn2:R2.j2) (hp₂:numOrbits R2.σ+numOrbits (R2.σ*R2.α)=k+2) (f:D1≃D2) (hr:f r1=r2) (hα:∀ x,f (R1.α x)=R2.α (f x)) (hσ:∀ x,f (R1.σ x)=R2.σ (f x)):jw R1 r1 k hk hc1 hconn1 hp₁=jw R2 r2 k hk hc2 hconn2 hp₂:=by
 apply qS;let a1:=choose (jN r1 k hk hc1);have a2:a1 ⟨0,by omega⟩=r1:=choose_spec (jN r1 k hk hc1);let a0:=choose (jN r2 k hk hc2);have a3:a0 ⟨0,by omega⟩=r2:=choose_spec (jN r2 k hk hc2);refine ⟨(a1.trans f).trans a0.symm,?_,?_,?_⟩
 . change a0.symm (f (a1 ⟨0,by omega⟩))=⟨0,by omega⟩;rw[a2,hr,<-a3,a0.symm_apply_apply]
 . intro d;change a0.symm (f (a1 (a1.symm (R1.α (a1 d))))) = a0.symm (R2.α (a0 (a0.symm (f (a1 d)))));simp[hα]
 . intro d;change a0.symm (f (a1 (a1.symm (R1.σ (a1 d))))) = a0.symm (R2.σ (a0 (a0.symm (f (a1 d)))));simp[hσ]
private lemma k6 {D:Type*} [Finite D] [DecidableEq D] (R:jl D) (r:D) (k:ℕ) (hk:0 < k) (hcard:card D=2*k) (hconn:R.j2) (hplan:numOrbits R.σ+numOrbits (R.σ*R.α)=k+2):rootFaceDegQ (jw R r k hk hcard hconn hplan)=card {d:D // SameOrbit (R.σ*R.α) d r}:=by
 change rootFaceDeg (ke R r k hk hcard hconn hplan)=_;unfold rootFaceDeg;let e:=choose (jN r k hk hcard);have he:e ⟨0,by omega⟩=r:=choose_spec (jN r k hk hcard);let M:=ke R r k hk hcard hconn hplan
 have a0:∀ d,e ((M.σ*M.α) d)=(R.σ*R.α) (e d):=fun d=>by
  change e (e.symm (R.σ (e (e.symm (R.α (e d))))))=R.σ (R.α (e d));simp
 refine cC
  {
   toFun:=fun⟨d,hd⟩=>⟨e d,by
    obtain ⟨n,hn⟩:=qE hd
    exact ⟨n,by rw[<-k8 e a0 n d,hn,<-he];rfl⟩⟩
   invFun:=fun⟨x,hx⟩=>⟨e.symm x,by
    obtain ⟨n,hn⟩:=hx
    exact qS ⟨n,e.injective (by
     rw[k8 e a0 n (e.symm x),e.apply_symm_apply,hn,<-he];rfl)⟩⟩
   left_inv:=fun⟨d,_⟩=>sX (e.symm_apply_apply d)
   right_inv:=fun⟨x,_⟩=>sX (e.apply_symm_apply x) }
private lemma kq {k:ℕ} (M:LabeledMap k) :
  jw (jJ M) (rootDart M) k M.hm (by simp) M.connected M.planar =
   qM (mapIsoSetoid k) M:=by
 apply qS
 refine ⟨choose (jN (rootDart M) k M.hm (by simp)),
  choose_spec (jN (rootDart M) k M.hm (by simp)),
  fun d=>by simp[ke,jJ],
  fun d=>by simp[ke,jJ]⟩
private lemma lM (m:ℕ):Finite (LabeledMap m) :=
 Finite.of_injective (fun M:LabeledMap m=>(M.α,M.σ)) fun M₁ M₂ h=>by
  cases M₁;cases M₂;simp only[Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩;rfl
private lemma kI (m:ℕ):Finite (RootedMap m):=by
 have:Finite (LabeledMap m):=lM m;exact Quotient.finite (mapIsoSetoid m)
private lemma m0 {m:ℕ} (M:LabeledMap m):0 < rootFaceDeg M:=by
 unfold rootFaceDeg;exact card_pos_iff.mpr ⟨⟨⟨rootDart M,rfl⟩⟩,inferInstance⟩
private lemma kR {m:ℕ} (M:LabeledMap m):rootFaceDeg M<=2*m:=by
 unfold rootFaceDeg
 have h:=Nat.card_le_card_of_injective
  (sV:{d:Fin (2*m) // faceOf M d=faceOf M (rootDart M)}->Fin (2*m))
  Subtype.val_injective
 simpa using h
private lemma lk (m:ℕ):mapCount m=∑ d∈range (2*m+1),mapCountDeg m d:=by
 cases m with
|zero=>simp[mapCount,mapCountDeg]
|succ m=>
  have:Finite (RootedMap (m+1)):=kI (m+1);unfold mapCount mapCountDeg;simp only[Nat.succ_ne_zero,↓reduceIte]
  have hcard:card (RootedMap (m+1)) =
    card (Σ d:Fin (2*(m+1)+1),{x:RootedMap (m+1) // rootFaceDegQ x=d.val}):=by
   refine cC
    {
     toFun:=fun x=>⟨⟨rootFaceDegQ x,by
      induction x using qI with|_ M=>
      exact Nat.lt_succ_of_le (kR M)⟩,⟨x,rfl⟩⟩
     invFun:=fun p=>p.2.1
     left_inv:=fun _=>rfl
     right_inv:=fun⟨d,⟨x,hx⟩⟩=>by
      ext
      . exact hx
      . simp }
  rw[hcard,Nat.card_sigma,Fin.sum_univ_eq_sum_range (fun d=>card {x:RootedMap (m+1) // rootFaceDegQ x=d})]
private lemma kL (m d:ℕ) (hd:2*m < d):mapCountDeg m d=0:=by
 cases m with
|zero=>simp[mapCountDeg];omega
|succ m=>
  unfold mapCountDeg;simp only[Nat.succ_ne_zero,↓reduceIte]
  have:IsEmpty {x:RootedMap (m+1) // rootFaceDegQ x=d} :=
   ⟨fun⟨x,hx⟩=>by
    induction x using qI with|_ M=>
    have hle:=kR M;change rootFaceDeg M=d at hx
    omega⟩
  exact Nat.card_eq_zero.mpr (Or.inl this)
private lemma lO (d:ℕ):mapCountDeg 1 d=(if d=1 then 1 else 0)+(if d=2 then 1 else 0):=by
 let a0:Perm (Fin 2):=swap 0 1;have hfin2:∀ x:Fin 2,x=0\/x=1:=fun x=>by fin_cases x <;> simp
 have a2:∀ M:LabeledMap 1,M.α=a0:=fun M=>by
  ext i;rcases hfin2 i with rfl|rfl
  .
   rcases hfin2 (M.α 0) with h|h
   . exact absurd h (M.α_fpfree 0)
   . rw[h];decide
  .
   rcases hfin2 (M.α 1) with h|h
   . rw[h];decide
   . exact absurd h (M.α_fpfree 1)
 have a1:∀ M:LabeledMap 1,M.σ=1\/M.σ=a0:=fun M=>by
  rcases hfin2 (M.σ 0) with h|h
  .
   left;ext i;rcases hfin2 i with rfl|rfl
   . rw[h];decide
   .
    rcases hfin2 (M.σ 1) with h1|h1
    . exact absurd (M.σ.injective (h1.trans h.symm)) (by decide)
    . rw[h1];decide
  .
   right;ext i;rcases hfin2 i with rfl|rfl
   . rw[h];decide
   .
    rcases hfin2 (M.σ 1) with h1|h1
    . rw[h1];decide
    . exact absurd (M.σ.injective (h1.trans h.symm)) (by decide)
 have hnum1:numOrbits (1:Perm (Fin 2))=2:=by
  unfold numOrbits
  have e:OrbitSet (1:Perm (Fin 2))≃Fin 2 :=
   ofBijective (Quotient.lift id fun a b ⟨k,hk⟩=>by simpa using hk)
    ⟨fun u v huv=>by
      induction u using qI with|_ a=>
      induction v using qI with|_ b=>
      exact qS ⟨0,by simpa using huv⟩,
     fun x=>⟨qM _ x,rfl⟩⟩
  rw[cC e,Nat.card_fin]
 have a3:numOrbits a0=1:=by
  unfold numOrbits
  have:Unique (OrbitSet a0) :=
   {
    default:=qM _ 0
    uniq:=fun u=>by
      induction u using qI with|_ i=>
      fin_cases i
      . rfl
      . exact qS (jj.mpr ⟨1,by decide⟩) }
  exact Nat.card_unique
 let M_loop:LabeledMap 1 :=
  {
   hm:=Nat.one_pos,α:=a0,σ:=a0
   α_invol:=fun i=>by fin_cases i <;> decide
   α_fpfree:=fun i=>by fin_cases i <;> decide
   connected:=fun i j=>by
    fin_cases i <;> fin_cases j
    . exact rR
    . exact rS (Or.inl (by decide))
    . exact rS (Or.inl (by decide))
    . exact rR
   planar:=by
    have hm:a0*a0=1:=by ext i;fin_cases i <;> decide
    rw[hm,a3,hnum1] }
 let M_edge:LabeledMap 1 :=
  {
   hm:=Nat.one_pos,α:=a0,σ:=1
   α_invol:=fun i=>by fin_cases i <;> decide
   α_fpfree:=fun i=>by fin_cases i <;> decide
   connected:=fun i j=>by
    fin_cases i <;> fin_cases j
    . exact rR
    . exact rS (Or.inl (by decide))
    . exact rS (Or.inl (by decide))
    . exact rR
   planar:=by rw[one_mul,hnum1,a3] }
 have hdeg_loop:rootFaceDeg M_loop=1:=by
  unfold rootFaceDeg
  have hmul:M_loop.σ*M_loop.α=1:=by change a0*a0=1;ext i;fin_cases i <;> decide
  have:Unique {x:Fin 2 // faceOf M_loop x=faceOf M_loop (rootDart M_loop)} :=
   {
    default:=⟨0,rfl⟩
    uniq:=fun⟨x,hx⟩=>by
      obtain ⟨k,hk⟩:=qE hx;rw[hmul] at hk
      exact sX (by simpa [rootDart] using hk) }
  exact Nat.card_unique
 have hdeg_edge:rootFaceDeg M_edge=2:=by
  unfold rootFaceDeg;have hmul:M_edge.σ*M_edge.α=a0:=one_mul a0
  have e:{x:Fin 2 // faceOf M_edge x=faceOf M_edge (rootDart M_edge)}≃Fin 2 :=
   ofBijective sV
    ⟨Subtype.val_injective,fun x=>⟨⟨x,by
      fin_cases x
      . rfl
      .
       exact qS (by
        rw[hmul];exact jj.mpr ⟨1,by simp[a0,rootDart]⟩)⟩,rfl⟩⟩
  rw[cC e,Nat.card_fin]
 have huniq:∀ M:LabeledMap 1,M=M_loop\/M=M_edge:=fun M=>by
  have hα:=a2 M;rcases a1 M with hσ|hσ
  . right;cases M;congr
  . left;cases M;congr
 unfold mapCountDeg;simp only[Nat.one_ne_zero,↓reduceIte]
 by_cases hd1:d=1
 .
  subst hd1;simp only[↓reduceIte,OfNat.one_ne_ofNat,add_zero]
  have:Unique {x:RootedMap 1 // rootFaceDegQ x=1} :=
   {
    default:=⟨qM _ M_loop,hdeg_loop⟩
    uniq:=fun⟨x,hx⟩=>by
      induction x using qI with|_ M=>
      rcases huniq M with rfl|rfl
      . rfl
      . change rootFaceDeg M_edge=1 at hx;omega }
  exact Nat.card_unique
 .
  by_cases hd2:d=2
  .
   subst hd2;simp only[OfNat.ofNat_ne_one,↓reduceIte,zero_add]
   have:Unique {x:RootedMap 1 // rootFaceDegQ x=2} :=
    {
      default:=⟨qM _ M_edge,hdeg_edge⟩
      uniq:=fun⟨x,hx⟩=>by
       induction x using qI with|_ M=>
       rcases huniq M with rfl|rfl
       . change rootFaceDeg M_loop=2 at hx;omega
       . rfl }
   exact Nat.card_unique
  .
   simp only[hd1,hd2,↓reduceIte,add_zero]
   have:IsEmpty {x:RootedMap 1 // rootFaceDegQ x=d} :=
    ⟨fun⟨x,hx⟩=>by
      induction x using qI with|_ M=>
      rcases huniq M with rfl|rfl
      . exact hd1 (hx.symm.trans hdeg_loop)
      . exact hd2 (hx.symm.trans hdeg_edge)⟩
   exact Nat.card_eq_zero.mpr (Or.inl this)
private def jo:ℕ->Type
|0=>Unit
|k+1=>RootedMap (k+1)
private noncomputable def jx:(k:ℕ)->jo k->ℕ
|0,_=>0
|_+1,x=>rootFaceDegQ x
private lemma lj (k d:ℕ):mapCountDeg k d=card {x:jo k // jx k x=d}:=by
 cases k with
|zero=>
  unfold mapCountDeg;simp only[↓reduceIte]
  by_cases hd:d=0
  .
   subst hd;simp only[↓reduceIte]
   have:Unique {x:jo 0 // jx 0 x=0} :=
    { default:=⟨(),rfl⟩,uniq:=fun⟨(),_⟩=>rfl }
   exact Nat.card_unique.symm
  .
   simp only[hd,↓reduceIte];have:IsEmpty {x:jo 0 // jx 0 x=d} :=⟨fun⟨_,h⟩=>hd h.symm⟩
   exact (Nat.card_eq_zero.mpr (Or.inl this)).symm
|succ k=>
  rfl
private noncomputable def ju {D:Type*} [Finite D] (π:Perm D)
  (P:D->Prop) [DecidablePred P]:Perm D :=
 let π_T:=jk π P
 {
  toFun:=fun d=>if hd:P d then (π_T ⟨d,hd⟩).1 else d
  invFun:=fun d=>if hd:P d then (π_T⁻¹ ⟨d,hd⟩).1 else d
  left_inv:=fun d=>by
   by_cases hd:P d
   ·
    simp only[dif_pos hd,dif_pos (π_T ⟨d,hd⟩).2]
    exact cA sV (π_T.symm_apply_apply ⟨d,hd⟩)
   · simp[hd]
  right_inv:=fun d=>by
   by_cases hd:P d
   ·
    simp only[dif_pos hd,dif_pos (π_T⁻¹ ⟨d,hd⟩).2]
    exact cA sV (π_T.apply_symm_apply ⟨d,hd⟩)
   · simp[hd] }
private lemma lo {D:Type*} [Finite D] [DecidableEq D]
  (σ:Perm D) {a b:D} (hab:a≠b)
  (ha:σ a=a) (hb:σ b≠a/\σ b≠b) :
  let P:D->Prop:=fun d=>d≠a/\d≠b
  σ=swap b (σ b)*ju σ P:=by
 intro P;ext x;simp only[mul_apply,ju,coe_fn_mk]
 by_cases hxa:x=a
 .
  rw[hxa];have hnP:¬ P a:=by simp[P]
  simp[hnP,swap_apply_of_ne_of_ne hab hb.1.symm,ha]
 .
  by_cases hxb:x=b
  .
   rw[hxb];have hnP:¬ P b:=by simp[P]
   simp[hnP]
  .
   have hxP:P x:=⟨hxa,hxb⟩;simp only[dif_pos hxP]
   by_cases a0:σ x=b
   .
    have hfr:(jk σ P ⟨x,hxP⟩).1=σ b:=by
     have h:=jy σ P ⟨x,hxP⟩ ⟨σ b,hb⟩ 2 (by omega)
      (by rw[pow_two,mA,a0])
      (fun j hj0 hj2=>by
       have:j=1:=by omega
       subst this;simp[P,a0])
     exact cA sV h
    rw[hfr,sR,a0]
   .
    have a2:σ x≠a:=fun h=>hxa (σ.injective (h.trans ha.symm))
    have a3:P (σ x):=⟨a2,a0⟩
    have hfr:(jk σ P ⟨x,hxP⟩).1=σ x:=by
     have h:=jy σ P ⟨x,hxP⟩ ⟨σ x,a3⟩ 1 (by omega) (by simp) (fun j hj0 hj1=>by omega)
     exact cA sV h
    have a1:σ x≠σ b:=fun h=>hxb (σ.injective h)
    rw[hfr,sN a0 a1]
private lemma lq {D:Type*} [Finite D] [DecidableEq D]
  (σ:Perm D) {a b:D} (hab:a≠b)
  (ha:σ a≠a/\σ a≠b) (hb:σ b≠a/\σ b≠b) :
  let P:D->Prop:=fun d=>d≠a/\d≠b
  σ=swap a (σ a)*swap b (σ b)*ju σ P:=by
 intro P;have a4:σ a≠σ b:=fun h=>hab (σ.injective h)
 ext x;simp only[mul_apply,ju,coe_fn_mk]
 by_cases hxa:x=a
 .
  rw[hxa];have hnP:¬ P a:=by simp[P]
  simp[hnP,swap_apply_of_ne_of_ne hab hb.1.symm]
 .
  by_cases hxb:x=b
  .
   rw[hxb];have hnP:¬ P b:=by simp[P]
   simp[hnP,swap_apply_of_ne_of_ne hb.1 a4.symm]
  .
   have hxP:P x:=⟨hxa,hxb⟩;simp only[dif_pos hxP]
   by_cases a1:σ x=a
   .
    have hfr:(jk σ P ⟨x,hxP⟩).1=σ a:=by
     have h:=jy σ P ⟨x,hxP⟩ ⟨σ a,ha⟩ 2 (by omega)
      (by rw[pow_two,mA,a1])
      (fun j hj0 hj2=>by
       have:j=1:=by omega
       subst this;simp[P,a1])
     exact cA sV h
    rw[hfr,sN ha.2 a4,sR,a1]
   .
    by_cases a0:σ x=b
    .
     have hfr:(jk σ P ⟨x,hxP⟩).1=σ b:=by
      have h:=jy σ P ⟨x,hxP⟩ ⟨σ b,hb⟩ 2 (by omega)
       (by rw[pow_two,mA,a0])
       (fun j hj0 hj2=>by
        have:j=1:=by omega
        subst this;simp[P,a0])
      exact cA sV h
     rw[hfr,sR,sN hab.symm ha.2.symm,a0]
    .
     have a5:P (σ x):=⟨a1,a0⟩
     have hfr:(jk σ P ⟨x,hxP⟩).1=σ x:=by
      have h:=jy σ P ⟨x,hxP⟩ ⟨σ x,a5⟩ 1 (by omega) (by simp) (fun j hj0 hj1=>by omega)
      exact cA sV h
     have a3:σ x≠σ a:=fun h=>hxa (σ.injective h)
     have a2:σ x≠σ b:=fun h=>hxb (σ.injective h)
     rw[hfr,sN a0 a2,sN a1 a3]
private lemma lp {D:Type*} [Finite D] [DecidableEq D]
  (σ:Perm D) {a b:D} (hab:a≠b)
  (hba:σ b=a) (ha:σ a≠a/\σ a≠b) :
  let P:D->Prop:=fun d=>d≠a/\d≠b
  σ=swap b a*swap a (σ a)*ju σ P:=by
 intro P;ext x;simp only[mul_apply,ju,coe_fn_mk]
 by_cases hxa:x=a
 .
  rw[hxa];have hnP:¬ P a:=by simp[P]
  simp[hnP,swap_apply_of_ne_of_ne ha.2 ha.1]
 .
  by_cases hxb:x=b
  .
   rw[hxb];have hnP:¬ P b:=by simp[P]
   simp[hnP,swap_apply_of_ne_of_ne hab.symm ha.2.symm,hba]
  .
   have hxP:P x:=⟨hxa,hxb⟩;simp only[dif_pos hxP]
   by_cases a0:σ x=b
   .
    have hfr:(jk σ P ⟨x,hxP⟩).1=σ a:=by
     have h:=jy σ P ⟨x,hxP⟩ ⟨σ a,ha⟩ 3 (by omega)
      (by rw[pS,pow_two,mA,mA,a0,hba])
      (fun j hj0 hj3=>by
       have:j=1\/j=2:=by omega
       rcases this with rfl|rfl
       . simp[P,a0]
       . simp[P,pow_two,mul_apply,a0,hba])
     exact cA sV h
    rw[hfr,sR,sR,a0]
   .
    have a1:σ x≠a:=fun h=>hxb (σ.injective (h.trans hba.symm))
    have a3:P (σ x):=⟨a1,a0⟩
    have hfr:(jk σ P ⟨x,hxP⟩).1=σ x:=by
     have h:=jy σ P ⟨x,hxP⟩ ⟨σ x,a3⟩ 1 (by omega) (by simp) (fun j hj0 hj1=>by omega)
     exact cA sV h
    have a2:σ x≠σ a:=fun h=>hxa (σ.injective h)
    rw[hfr,sN a1 a2,sN a0 a1]
private lemma kK {D:Type*} [Finite D] [DecidableEq D]
  (π:Perm D) {a b y1 y2:D} (hab:a≠b) (ha:π a=a) (hb:π b=b)
  (hy1:y1≠a/\y1≠b) (hy2:y2≠a/\y2≠b) (hy12:y1≠y2) :
  have hP:∀ d,(π d≠a/\π d≠b)↔(d≠a/\d≠b):=fun _=>
   ⟨fun⟨h1,h2⟩=>⟨fun hd=>h1 (hd▸ha),fun hd=>h2 (hd▸hb)⟩,
    fun⟨h1,h2⟩=>⟨fun hd=>h1 (π.injective (hd.trans ha.symm)),
       fun hd=>h2 (π.injective (hd.trans hb.symm))⟩⟩
  jk (swap a y1*swap b y2*π) (fun d=>d≠a/\d≠b) =
   js π (fun d=>d≠a/\d≠b) hP:=by
 intro hP;set σ:=swap a y1*swap b y2*π;ext x;have a0:π x.1≠a/\π x.1≠b:=(hP x.1).mpr x.2
 by_cases h1:π x.1=y2
 .
  have hs1:σ x.1=b:=by simp[σ,mul_apply,h1,swap_apply_of_ne_of_ne hab.symm hy1.2.symm]
  have hs2:(σ^2) x.1=π x.1:=by rw[pow_two,mA,hs1];simp[σ,mul_apply,hb,swap_apply_of_ne_of_ne hy2.1 hy12.symm,h1]
  exact cA sV (jy σ (fun d=>d≠a/\d≠b)
   x (js π _ hP x) 2 (by omega) hs2 fun j hj0 hj2=>by
     have:j=1:=by omega
     subst this;simp[hs1])
 .
  by_cases h2:π x.1=y1
  .
   have hs1:σ x.1=a:=by simp[σ,mul_apply,h2,swap_apply_of_ne_of_ne hy1.2 hy12]
   have hs2:(σ^2) x.1=π x.1:=by rw[pow_two,mA,hs1];simp[σ,mul_apply,ha,swap_apply_of_ne_of_ne hab hy2.1.symm,h2]
   exact cA sV (jy σ (fun d=>d≠a/\d≠b)
     x (js π _ hP x) 2 (by omega) hs2 fun j hj0 hj2=>by
      have:j=1:=by omega
      subst this;simp[hs1])
  .
   have hs1:σ x.1=π x.1:=by simp[σ,mul_apply,swap_apply_of_ne_of_ne a0.2 h1,swap_apply_of_ne_of_ne a0.1 h2]
   exact cA sV (jy σ (fun d=>d≠a/\d≠b)
     x (js π _ hP x) 1 (by omega) (by simpa [js] using hs1)
     fun j hj0 hj1=>by omega)
private lemma kv {D:Type*} [Finite D] [DecidableEq D]
  (π:Perm D) {a b y:D} (hab:a≠b) (ha:π a=a) (hb:π b=b)
  (hy:y≠a/\y≠b) :
  have hP:∀ d,(π d≠a/\π d≠b)↔(d≠a/\d≠b):=fun _=>
   ⟨fun⟨h1,h2⟩=>⟨fun hd=>h1 (hd▸ha),fun hd=>h2 (hd▸hb)⟩,
    fun⟨h1,h2⟩=>⟨fun hd=>h1 (π.injective (hd.trans ha.symm)),
      fun hd=>h2 (π.injective (hd.trans hb.symm))⟩⟩
  jk (swap b a*swap a y*π) (fun d=>d≠a/\d≠b) =
   js π (fun d=>d≠a/\d≠b) hP:=by
 intro hP;set σ:=swap b a*swap a y*π;ext x;have a0:π x.1≠a/\π x.1≠b:=(hP x.1).mpr x.2
 by_cases h1:π x.1=y
 .
  have hs1:σ x.1=b:=by simp[σ,mul_apply,h1]
  have hs2:(σ^2) x.1=a:=by rw[pow_two,mA,hs1];simp[σ,mul_apply,hb,swap_apply_of_ne_of_ne hab.symm hy.2.symm]
  have hs3:(σ^3) x.1=π x.1:=by rw[pS,mA,hs2];simp[σ,mul_apply,ha,swap_apply_of_ne_of_ne hy.2 hy.1,h1]
  exact cA sV (jy σ (fun d=>d≠a/\d≠b)
   x (js π _ hP x) 3 (by omega) hs3 fun j hj0 hj3=>by
     have:j=1\/j=2:=by omega
     rcases this with rfl|rfl
     . simp[hs1]
     . simp[hs2])
 .
  have hs1:σ x.1=π x.1:=by simp[σ,mul_apply,swap_apply_of_ne_of_ne a0.1 h1,swap_apply_of_ne_of_ne a0.2 a0.1]
  exact cA sV (jy σ (fun d=>d≠a/\d≠b)
   x (js π _ hP x) 1 (by omega) (by simpa [js] using hs1)
   fun j hj0 hj1=>by omega)
private lemma li {D:Type*} [Finite D] [DecidableEq D]
  (π:Perm D) {a b y:D} (ha:π a=a) (hb:π b=b) :
  have hP:∀ d,(π d≠a/\π d≠b)↔(d≠a/\d≠b):=fun _=>
   ⟨fun⟨h1,h2⟩=>⟨fun hd=>h1 (hd▸ha),fun hd=>h2 (hd▸hb)⟩,
    fun⟨h1,h2⟩=>⟨fun hd=>h1 (π.injective (hd.trans ha.symm)),
      fun hd=>h2 (π.injective (hd.trans hb.symm))⟩⟩
  jk (swap b y*π) (fun d=>d≠a/\d≠b) =
   js π (fun d=>d≠a/\d≠b) hP:=by
 intro hP;set σ:=swap b y*π;ext x;have a0:π x.1≠a/\π x.1≠b:=(hP x.1).mpr x.2
 by_cases h1:π x.1=y
 .
  have hs1:σ x.1=b:=by simp[σ,mul_apply,h1]
  have hs2:(σ^2) x.1=π x.1:=by rw[pow_two,mA,hs1];simp[σ,mul_apply,hb,h1]
  exact cA sV (jy σ (fun d=>d≠a/\d≠b)
   x (js π _ hP x) 2 (by omega) hs2 fun j hj0 hj2=>by
     have:j=1:=by omega
     subst this;simp[hs1])
 .
  have hs1:σ x.1=π x.1:=by simp[σ,mul_apply,swap_apply_of_ne_of_ne a0.2 h1]
  exact cA sV (jy σ (fun d=>d≠a/\d≠b)
   x (js π _ hP x) 1 (by omega) (by simpa [js] using hs1)
   fun j hj0 hj1=>by omega)
private def jv {A B C:Type*} (pA:Perm A) (pB:Perm B) (pC:Perm C) :
  Perm (A⊕B⊕C) :=
 sumCongr pA (sumCongr pB pC)
private lemma m1 {A B C:Type*} (pA:Perm A) (pB:Perm B) (pC:Perm C) (b:B) :
 jv pA pB pC (inr (inl b))=inr (inl (pB b)):=rfl
private lemma m2 {A B C:Type*} (pA:Perm A) (pB:Perm B) (pC:Perm C) (c:C) :
 jv pA pB pC (inr (inr c))=inr (inr (pC c)):=rfl
private def jR:Perm Bool:=swap false true
private lemma l3 (b:Bool):jR (jR b)=b:=by cases b <;> rfl
private lemma l2 (b:Bool):jR b≠b:=by cases b <;> decide
private lemma kN {A B:Type*} [Finite A] [Finite B] (pA:Perm A) (pB:Perm B):numOrbits (sumCongr pA pB)=numOrbits pA+numOrbits pB:=by
 have hP:∀ x:A⊕B,Sum.isLeft (sumCongr pA pB x)=true↔Sum.isLeft x=true:=by rintro (a|b) <;> simp
 rw[k4 (sumCongr pA pB) (fun x=>Sum.isLeft x=true) hP]
 let eA:{x:A⊕B // Sum.isLeft x=true}≃A :=
  {
   toFun:=fun⟨x,hx⟩=>match x,hx with|inl a,_=>a
   invFun:=fun a=>⟨inl a,rfl⟩
   left_inv:=fun⟨x,hx⟩=>by rcases x with a|b;rfl;simp at hx
   right_inv:=fun _=>rfl }
 let eB:{x:A⊕B // ¬ Sum.isLeft x=true}≃B :=
  {
   toFun:=fun⟨x,hx⟩=>match x,hx with|inr b,_=>b
   invFun:=fun b=>⟨inr b,by simp⟩
   left_inv:=fun⟨x,hx⟩=>by rcases x with a|b;simp at hx;rfl
   right_inv:=fun _=>rfl }
 rw[km eA _ pA (fun⟨x,hx⟩=>by rcases x with a|b;simp[eA,js];simp at hx),km eB _ pB (fun⟨x,hx⟩=>by rcases x with a|b;simp at hx;simp[eB,js])]
private lemma ln:numOrbits (1:Perm Bool)=2:=by
 unfold numOrbits
 have e:OrbitSet (1:Perm Bool)≃Bool :=
  ofBijective (Quotient.lift id fun a b ⟨k,hk⟩=>by simpa using hk)
   ⟨fun u v huv=>by
     induction u using qI with|_ a=>
     induction v using qI with|_ b=>
     exact qS ⟨0,by simpa using huv⟩,
    fun b=>⟨qM _ b,rfl⟩⟩
 rw[cC e,Nat.card_eq_fintype_card,Fintype.card_bool]
private lemma lS (π:Perm (Fin 0)):numOrbits π=0:=by
 unfold numOrbits;have:IsEmpty (OrbitSet π):=⟨fun u=>by induction u using qI with|_ x=>exact Fin.elim0 x⟩
 exact Nat.card_eq_zero.mpr (Or.inl this)
private lemma kG {k:ℕ} (hk:k=0) (x:jo k):jx k x=0:=by
 subst hk;rfl
private noncomputable def jm (k:ℕ) (x:jo k):jl (Fin (2*k)) :=
 match k,x with
|0,_=>⟨1,1,fun d=>Fin.elim0 d,fun d=>Fin.elim0 d⟩
|_+1,x=>jJ (out x)
private lemma kH {k:ℕ} (hk:0 < k) (x:jo k):(jm k x).j2:=by
 cases k with
|zero=>omega
|succ k=>exact (out x).connected
private lemma la (k:ℕ) (x:jo k):numOrbits (jm k x).σ+numOrbits ((jm k x).σ*(jm k x).α)=if k=0 then 0 else k+2:=by
 cases k with
|zero=>simp[jm,lS]
|succ k=>
  simp only[Nat.succ_ne_zero,↓reduceIte];exact (out x).planar
private lemma lb {k:ℕ} (hk:0 < k) (x:jo k) :
  card {d:Fin (2*k) // SameOrbit ((jm k x).σ*(jm k x).α) d ⟨0,by omega⟩} =
   jx k x:=by
 cases k with
|zero=>omega
|succ k=>
  change card {d:Fin (2*(k+1)) //
    SameOrbit ((out x).σ*(out x).α) d (rootDart (out x))} =
   rootFaceDegQ x
  have hx:qM (mapIsoSetoid (k+1)) (out x)=x:=qO x;conv_rhs=>rw[<-hx]
  change card _=rootFaceDeg (out x);unfold rootFaceDeg
  refine cC
   {
    toFun:=fun⟨d,hd⟩=>⟨d,qS hd⟩
    invFun:=fun⟨d,hd⟩=>⟨d,qE hd⟩
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl }
private noncomputable def jp {m:ℕ} (i:Fin (m+2))
  (x₁:jo i.val) (x₂:jo (m+1-i.val)) :
  jl (Bool⊕Fin (2*i.val)⊕Fin (2*(m+1-i.val))) :=
 let R₁:=jm i.val x₁
 let R₂:=jm (m+1-i.val) x₂
 let α_ext:=jv jR R₁.α R₂.α
 let σ_ext:=jv 1 R₁.σ R₂.σ
 let τ₁:Perm (Bool⊕Fin (2*i.val)⊕Fin (2*(m+1-i.val))) :=
  if h₁:0 < i.val then swap (inl false) (inr (inl ⟨0,by omega⟩)) else 1
 let τ₂:Perm (Bool⊕Fin (2*i.val)⊕Fin (2*(m+1-i.val))) :=
  if h₂:0 < m+1-i.val then swap (inl true) (inr (inr ⟨0,by omega⟩)) else 1
 {
  α:=α_ext
  σ:=τ₂*τ₁*σ_ext
  α_invol:=fun d=>by
   rcases d with b|(d₁|d₂)
   · exact cA inl (l3 b)
   · exact cA (inr∘inl) (R₁.α_invol d₁)
   · exact cA (inr∘inr) (R₂.α_invol d₂)
  α_fpfree:=fun d h=>by
   rcases d with b|(d₁|d₂)
   · exact l2 b (sJ h)
   · exact R₁.α_fpfree d₁ (sJ (sI h))
   · exact R₂.α_fpfree d₂ (sI (sI h)) }
private lemma kc {D:Type*} [Finite D] (π:Perm D) {a:D} (h:π a=a):card {x // SameOrbit π x a}=1:=by
 have:Unique {x // SameOrbit π x a} :=
  {
   default:=⟨a,(sE _).refl _⟩
   uniq:=fun⟨x,hx⟩=>by
    obtain ⟨k,hk⟩:=jj.mp ((sE _).symm hx)
    have hp:∀ n,(π^n) a=a:=fun n=>by
     induction n with|zero=>rfl|succ n ih=>rw[pS,mA,ih,h]
    exact sX (hk.symm.trans (hp k)) }
 exact Nat.card_unique
private lemma kO {D:Type*} (π:Perm D) {a b:D} (h:SameOrbit π a b) :
  card {x // SameOrbit π x a}=card {x // SameOrbit π x b} :=
 cC (subtypeEquivRight fun _=>
  ⟨fun hx=>(sE _).trans hx h,
   fun hx=>(sE _).trans hx ((sE _).symm h)⟩)
private lemma kz {A B:Type*} [Finite A] [Finite B] (p:Perm A) (q:Perm B) (b:B):card {x // SameOrbit (sumCongr p q) x (inr b)}=card {y // SameOrbit q y b}:=by
 have hL:∀(n:ℕ) (a:A),(sumCongr p q^n) (inl a)=inl ((p^n) a):=fun n a=>by
  induction n with|zero=>rfl|succ n ih=>rw[pS,pS,mA,mA,ih];rfl
 have hR:∀(n:ℕ) (y:B),(sumCongr p q^n) (inr y)=inr ((q^n) y):=fun n y=>by
  induction n with|zero=>rfl|succ n ih=>rw[pS,pS,mA,mA,ih];rfl
 exact (cC (ofBijective
  (fun y:{y // SameOrbit q y b}=>(⟨inr y.1,by
    obtain ⟨k,hk⟩:=jj.mp y.2
    exact jj.mpr ⟨k,by rw[hR k,hk]⟩⟩:{x // SameOrbit (sumCongr p q) x (inr b)}))
  ⟨fun⟨_,_⟩ ⟨_,_⟩ h=>sX (sI (cA sV h)),
   fun⟨x,hx⟩=>by
    obtain ⟨k,hk⟩:=jj.mp hx;rcases x with a|y
    . rw[hL k] at hk;cases hk
    . rw[hR k] at hk;exact ⟨⟨y,jj.mpr ⟨k,sI hk⟩⟩,rfl⟩⟩)).symm
private lemma lW {A B:Type*} [Finite A] [Finite B] (p:Perm A) (q:Perm B) (a:A):card {x // SameOrbit (sumCongr p q) x (inl a)}=card {y // SameOrbit p y a}:=by
 have hL:∀(n:ℕ) (y:A),(sumCongr p q^n) (inl y)=inl ((p^n) y):=fun n y=>by
  induction n with|zero=>rfl|succ n ih=>rw[pS,pS,mA,mA,ih];rfl
 have hR:∀(n:ℕ) (b:B),(sumCongr p q^n) (inr b)=inr ((q^n) b):=fun n b=>by
  induction n with|zero=>rfl|succ n ih=>rw[pS,pS,mA,mA,ih];rfl
 exact (cC (ofBijective
  (fun y:{y // SameOrbit p y a}=>(⟨inl y.1,by
    obtain ⟨k,hk⟩:=jj.mp y.2
    exact jj.mpr ⟨k,by rw[hL k,hk]⟩⟩:{x // SameOrbit (sumCongr p q) x (inl a)}))
  ⟨fun⟨_,_⟩ ⟨_,_⟩ h=>sX (sJ (cA sV h)),
   fun⟨x,hx⟩=>by
    obtain ⟨k,hk⟩:=jj.mp hx;rcases x with y|b
    . rw[hL k] at hk;exact ⟨⟨y,jj.mpr ⟨k,sJ hk⟩⟩,rfl⟩
    . rw[hR k] at hk;cases hk⟩)).symm
private lemma ld {D:Type*} [Finite D] [DecidableEq D] (σ:Perm D) (a b z:D):ju σ (fun w=>w≠b/\w≠a) z=ju σ (fun w=>w≠a/\w≠b) z:=by
 simp only[ju,coe_fn_mk]
 by_cases hz:z≠a/\z≠b
 .
  have hz':z≠b/\z≠a:=⟨hz.2,hz.1⟩;simp only[dif_pos hz,dif_pos hz']
  exact cA sV (jy σ (fun w=>w≠b/\w≠a) ⟨z,hz'⟩
   ⟨(jk σ (fun w=>w≠a/\w≠b) ⟨z,hz⟩).1,
    (jk σ (fun w=>w≠a/\w≠b) ⟨z,hz⟩).2.2,
    (jk σ (fun w=>w≠a/\w≠b) ⟨z,hz⟩).2.1⟩
   (jC σ (fun w=>w≠a/\w≠b) ⟨z,hz⟩) (jO σ _ _).1 rfl
   (fun j hj0 hj h=>jY σ _ _ hj ⟨hj0,h.2,h.1⟩))
 .
  have hz':¬ (z≠b/\z≠a):=fun h=>hz ⟨h.2,h.1⟩
  simp[hz,hz']
private lemma lw {D:Type*} [Finite D] (w1 w2:Perm D) (S:D->Prop) (hS:∀ x,S (w1 x)↔S x) (hag:∀ x,S x->w1 x=w2 x) {a:D} (ha:S a):∀ d,SameOrbit w1 d a↔SameOrbit w2 d a:=by
 have hpow:∀ n:ℕ,(w1^n) a=(w2^n) a:=fun n=>by
  induction n with
 |zero=>rfl
 |succ n ih=>
   have hSn:S ((w1^n) a):=(kg hS (jj.mpr ⟨n,rfl⟩)).mp ha;rw[pS,pS,mA,mA,hag _ hSn,ih]
 intro d;have h1:SameOrbit w1 d a↔SameOrbit w1 a d:=⟨(sE _).symm,(sE _).symm⟩;have h2:SameOrbit w2 d a↔SameOrbit w2 a d:=⟨(sE _).symm,(sE _).symm⟩;rw[h1,h2,jj,jj];exact exists_congr fun n=>by rw[hpow n]
private lemma jS {m:ℕ} (i:Fin (m+2))
  (x1:jo i.val) (x2:jo (m+1-i.val)) :
  let R:=jp i x1 x2
  R.j2 /\
  numOrbits R.σ+numOrbits (R.σ*R.α)=(m+2)+2 /\
  SameOrbit (R.σ*R.α) (inl false) (inl true) /\
  card {d // SameOrbit (R.σ*R.α) d (inl false)} =
   jx i.val x1+jx (m+1-i.val) x2+2:=by
 intro R;let R1:=jm i.val x1;let R2:=jm (m+1-i.val) x2;let b3:Perm (Bool⊕Fin (2*i.val)⊕Fin (2*(m+1-i.val))) :=jv jR R1.α R2.α;let a0:Perm (Bool⊕Fin (2*i.val)⊕Fin (2*(m+1-i.val))) :=jv 1 R1.σ R2.σ;let a2:Perm (Bool⊕Fin (2*i.val)⊕Fin (2*(m+1-i.val))) :=jv 1 (R1.σ*R1.α) (R2.σ*R2.α);let t1:Perm (Bool⊕Fin (2*i.val)⊕Fin (2*(m+1-i.val))) :=if a1:0 < i.val then swap (inl false) (inr (inl ⟨0,by omega⟩)) else 1;let t2:Perm (Bool⊕Fin (2*i.val)⊕Fin (2*(m+1-i.val))) :=if a3:0 < m+1-i.val then swap (inl true) (inr (inr ⟨0,by omega⟩)) else 1;let ψ:Perm (Bool⊕Fin (2*i.val)⊕Fin (2*(m+1-i.val))):=t2*t1*a2
 have c1:R.σ*R.α*swap (inl false) (inl true)=ψ:=by
  have hcore:a0*b3*swap (inl false) (inl true)=a2:=by
   ext d;rcases d with b|(d1|d2)
   . cases b <;> rfl
   . change jv 1 R1.σ R2.σ (jv jR R1.α R2.α (swap (inl false) (inl true) (inr (inl d1))))=_;rw[sN (by simp) (by simp)];rfl
   . change jv 1 R1.σ R2.σ (jv jR R1.α R2.α (swap (inl false) (inl true) (inr (inr d2))))=_;rw[sN (by simp) (by simp)];rfl
  change t2*t1*a0*b3*swap (inl false) (inl true)=t2*t1*a2;rw[mul_assoc (t2*t1),mul_assoc (t2*t1),hcore]
 have hnum_ext:∀(p₁:Perm (Fin (2*i.val))) (p₂:Perm (Fin (2*(m+1-i.val)))),
   numOrbits (jv 1 p₁ p₂)=2+numOrbits p₁+numOrbits p₂:=fun p₁ p₂=>by
  unfold jv;rw[kN (1:Perm Bool) (sumCongr p₁ p₂),kN p₁ p₂,ln,add_assoc]
 have b4:∀(p₁:Perm (Fin (2*i.val))) (p₂:Perm (Fin (2*(m+1-i.val)))),
   numOrbits (t2*t1*jv 1 p₁ p₂)+(if 0 < i.val then 1 else 0) + (if 0 < m+1-i.val then 1 else 0) =
   2+numOrbits p₁+numOrbits p₂:=fun p₁ p₂=>by
  set w0:Perm (Bool⊕Fin (2*i.val)⊕Fin (2*(m+1-i.val))):=jv 1 p₁ p₂
  have hstep1:numOrbits (t1*w0)+(if 0 < i.val then 1 else 0)=numOrbits w0:=by
   by_cases a1:0 < i.val
   . simp only[t1,dif_pos a1,if_pos a1];exact (k0 w0 rfl (by simp)).2.2
   . simp only[t1,dif_neg a1,if_neg a1,one_mul,add_zero]
  have hstep2:numOrbits (t2*(t1*w0))+(if 0 < m+1-i.val then 1 else 0) =
    numOrbits (t1*w0):=by
   by_cases a3:0 < m+1-i.val
   .
    simp only[t2,dif_pos a3,if_pos a3]
    have hfix:(t1*w0) (inl true)=inl true:=by
     rw[mA];have h0:w0 (inl true)=inl true:=rfl;rw[h0]
     by_cases a1:0 < i.val
     . simp only[t1,dif_pos a1];exact sN (by simp) (by simp)
     . simp only[t1,dif_neg a1,one_apply]
    exact (k0 (t1*w0) hfix (by simp)).2.2
   . simp only[t2,dif_neg a3,if_neg a3,one_mul,add_zero]
  have hnum0:numOrbits w0=2+numOrbits p₁+numOrbits p₂:=hnum_ext p₁ p₂;rw[mul_assoc];change numOrbits (t2*(t1*w0))+_+_=_;omega
 let Side:Bool⊕Fin (2*i.val)⊕Fin (2*(m+1-i.val))->Prop:=fun d=>match d with
 |inl false=>True
 |inl true=>False
 |inr (inl _)=>True
 |inr (inr _)=>False
 have b0:∀ x,Side (a2 x)↔Side x:=by
  rintro (b|(d1|d2))
  . cases b <;> rfl
  . rfl
  . rfl
 have b7:∀ x,Side (t1 x)↔Side x:=fun x=>by
  by_cases a1:0 < i.val
  .
   simp only[t1,dif_pos a1];rcases x with (b|(d1|d2))
   .
    cases b
    . simp[Side]
    . rw[sN (by simp) (by simp)]
   .
    by_cases hd:d1=⟨0,by omega⟩
    . subst hd;simp[Side]
    . rw[sN (by simp) (by simp[hd])]
   . rw[sN (by simp) (by simp)]
  . simp[t1,dif_neg a1]
 have a9:∀ x,Side (t2 x)↔Side x:=fun x=>by
  by_cases a3:0 < m+1-i.val
  .
   simp only[t2,dif_pos a3];rcases x with (b|(d1|d2))
   .
    cases b
    . rw[sN (by simp) (by simp)]
    . simp[Side]
   . rw[sN (by simp) (by simp)]
   .
    by_cases hd:d2=⟨0,by omega⟩
    . subst hd;simp[Side]
    . rw[sN (by simp) (by simp[hd])]
  . simp[t2,dif_neg a3]
 have a4:∀ d,Side (ψ d)↔Side d:=fun d=>by
  simp[ψ,mul_apply,a9,b7,b0]
 have c0:¬ SameOrbit ψ (inl false) (inl true):=fun h=>
  (kg a4 h).mp trivial
 have c2:ψ*swap (inl false) (inl true)=R.σ*R.α:=by rw[<-c1,mul_assoc];simp
 obtain ⟨hso_p,_,hcard_p,hnum_p⟩:=kk ψ c0;rw[c2] at hso_p hcard_p hnum_p;have hV:=b4 R1.σ R2.σ;have hF:=b4 (R1.σ*R1.α) (R2.σ*R2.α);have hp1:numOrbits R1.σ+numOrbits (R1.σ*R1.α)=if i.val=0 then 0 else i.val+2 :=la i.val x1
 have hp2:numOrbits R2.σ+numOrbits (R2.σ*R2.α) =
   if m+1-i.val=0 then 0 else m+1-i.val+2 :=
  la (m+1-i.val) x2
 have hplan:numOrbits R.σ+numOrbits (R.σ*R.α)=(m+2)+2:=by
  change numOrbits (t2*t1*a0)+numOrbits (R.σ*R.α)=(m+2)+2;change numOrbits (t2*t1*a0)+_+_=_ at hV;change numOrbits ψ+_+_=_ at hF;have hi:i.val < m+2:=i.isLt
  by_cases h1:i.val=0 <;> by_cases h2:m+1-i.val=0
  . omega
  .
   have h1':¬ 0 < i.val:=by omega
   have h2':0 < m+1-i.val:=by omega
   rw[iP h1] at hp1;rw[iN h2] at hp2;rw[iN h1',iP h2'] at hV hF;omega
  .
   have h1':0 < i.val:=by omega
   have h2':¬ 0 < m+1-i.val:=by omega
   rw[iN h1] at hp1;rw[iP h2] at hp2;rw[iP h1',iN h2'] at hV hF;omega
  .
   have h1':0 < i.val:=by omega
   have h2':0 < m+1-i.val:=by omega
   rw[iN h1] at hp1;rw[iN h2] at hp2;rw[iP h1',iP h2'] at hV hF;omega
 have b6:card {d // SameOrbit ψ d (inl false)}=jx i.val x1+1:=by
  by_cases a1:0 < i.val
  .
   have b8:∀ d,Side d->t2 d=d:=fun d hd=>by
    by_cases a3:0 < m+1-i.val
    .
     simp only[t2,dif_pos a3];rcases d with (b|(d1|d2))
     .
       cases b
       . exact sN (by simp) (by simp)
       . exact False.elim hd
     . exact sN (by simp) (by simp)
     . exact False.elim hd
    . simp[t2,dif_neg a3]
   have a8:∀ d,SameOrbit ψ d (inl false)↔SameOrbit (t1*a2) d (inl false) :=lw ψ (t1*a2) Side a4 (fun x hx=>b8 _ ((a9 _).mp ((a4 x).mpr hx))) trivial
   have hcard_eq:card {d // SameOrbit ψ d (inl false)} =
     card {d // SameOrbit (t1*a2) d (inr (inl ⟨0,by omega⟩))}:=by
    have h0:SameOrbit (t1*a2) (inl false) (inr (inl ⟨0,by omega⟩)) :=
     jj.mpr ⟨1,by
       change t1 (a2 (inl false))=_;have c3:a2 (inl false)=inl false:=rfl
       rw[c3];simp[t1,dif_pos a1]⟩
    refine cC (subtypeEquivRight fun d=>(a8 d).trans
     ⟨fun h=>(sE _).trans h h0,
      fun h=>(sE _).trans h ((sE _).symm h0)⟩)
   rw[hcard_eq];have hsw:=(k0 a2 (z:=inl false) (y:=inr (inl ⟨0,by omega⟩)) rfl (by simp)).2.1;simp only[t1,dif_pos a1];rw[hsw];congr 1;rw[<-lb a1 x1];change card {d // SameOrbit (sumCongr (1:Perm Bool) (sumCongr (R1.σ*R1.α) (R2.σ*R2.α))) d (inr (inl ⟨0,by omega⟩))}=_;rw[kz,lW]
  .
   have hi0:i.val=0:=by omega
   rw[kG hi0 x1,zero_add]
   have hfix:ψ (inl false)=inl false:=by
    change t2 (t1 (a2 (inl false)))=inl false;have h0:a2 (inl false)=inl false:=rfl;rw[h0];simp only[t1,dif_neg a1,one_apply]
    by_cases a3:0 < m+1-i.val
    . simp only[t2,dif_pos a3];exact sN (by simp) (by simp)
    . simp[t2,dif_neg a3]
   exact kc ψ hfix
 have b5:card {d // SameOrbit ψ d (inl true)} =
   jx (m+1-i.val) x2+1:=by
  by_cases a3:0 < m+1-i.val
  .
   have b9:∀ d,¬ Side d->t1 d=d:=fun d hd=>by
    by_cases a1:0 < i.val
    .
     simp only[t1,dif_pos a1];rcases d with (b|(d1|d2))
     .
       cases b
       . exact False.elim (hd trivial)
       . exact sN (by simp) (by simp)
     . exact False.elim (hd trivial)
     . exact sN (by simp) (by simp)
    . simp[t1,dif_neg a1]
   have a8:∀ d,SameOrbit ψ d (inl true)↔SameOrbit (t2*a2) d (inl true) :=lw ψ (t2*a2) (fun d=>¬ Side d) (fun d=>not_congr (a4 d)) (fun x hx=>cA t2 (b9 _ (fun h=>hx ((b0 x).mp h)))) id
   have hcard_eq:card {d // SameOrbit ψ d (inl true)} =
     card {d // SameOrbit (t2*a2) d (inr (inr ⟨0,by omega⟩))}:=by
    have h0:SameOrbit (t2*a2) (inl true) (inr (inr ⟨0,by omega⟩)) :=
     jj.mpr ⟨1,by
       change t2 (a2 (inl true))=_;have c3:a2 (inl true)=inl true:=rfl
       rw[c3];simp[t2,dif_pos a3]⟩
    refine cC (subtypeEquivRight fun d=>(a8 d).trans
     ⟨fun h=>(sE _).trans h h0,
      fun h=>(sE _).trans h ((sE _).symm h0)⟩)
   rw[hcard_eq];have hsw:=(k0 a2 (z:=inl true) (y:=inr (inr ⟨0,by omega⟩)) rfl (by simp)).2.1;simp only[t2,dif_pos a3];rw[hsw];congr 1;rw[<-lb a3 x2];change card {d // SameOrbit (sumCongr (1:Perm Bool) (sumCongr (R1.σ*R1.α) (R2.σ*R2.α))) d (inr (inr ⟨0,by omega⟩))}=_;rw[kz,kz]
  .
   have hj0:m+1-i.val=0:=by omega
   rw[kG hj0 x2,zero_add]
   have hfix:ψ (inl true)=inl true:=by
    change t2 (t1 (a2 (inl true)))=inl true;have h0:a2 (inl true)=inl true:=rfl;rw[h0];simp only[t2,dif_neg a3,one_apply]
    by_cases a1:0 < i.val
    . simp only[t1,dif_pos a1];exact sN (by simp) (by simp)
    . simp[t1,dif_neg a1]
   exact kc ψ hfix
 have hreach_all:∀ d,R.j0 d (inl false):=by
  have hft:R.j0 (inl true) (inl false) :=rS (Or.inl rfl)
  have b2:∀ d1:Fin (2*i.val),
    R.j0 (inr (inl d1)) (inr (inl (R1.σ d1))):=fun d1=>by
   have a1:0 < i.val:=by have:=d1.isLt;omega
   have a6:∀ d:Bool⊕Fin (2*i.val)⊕Fin (2*(m+1-i.val)),
     (∃ x,d=inr (inl x))\/d=inl false->t2 d=d:=by
    intro d hd
    by_cases a3:0 < m+1-i.val
    . simp only[t2,dif_pos a3];rcases hd with ⟨x,rfl⟩|rfl <;> exact sN (by simp) (by simp)
    . simp[t2,dif_neg a3]
   by_cases h0:R1.σ d1=⟨0,by omega⟩
   .
    have hs1:R.σ (inr (inl d1))=inl false:=by
     change t2 (t1 (a0 (inr (inl d1))))=inl false;have a5:a0 (inr (inl d1))=inr (inl (R1.σ d1)):=rfl;rw[a5,h0];have h1:t1 (inr (inl ⟨0,by omega⟩))=inl false:=by simp[t1,dif_pos a1]
     rw[h1,a6 _ (Or.inr rfl)]
    have hs2:R.σ (inl false)=inr (inl ⟨0,by omega⟩):=by
     change t2 (t1 (a0 (inl false)))=_;have a5:a0 (inl false)=inl false:=rfl;rw[a5];have h1:t1 (inl false)=inr (inl ⟨0,by omega⟩):=by simp[t1,dif_pos a1]
     rw[h1,a6 _ (Or.inl ⟨_,rfl⟩)]
    rw[h0];exact rTr (rS (Or.inr hs1.symm)) (rS (Or.inr hs2.symm))
   .
    have hs1:R.σ (inr (inl d1))=inr (inl (R1.σ d1)):=by
     change t2 (t1 (a0 (inr (inl d1))))=_;have a5:a0 (inr (inl d1))=inr (inl (R1.σ d1)):=rfl;rw[a5]
     have h1:t1 (inr (inl (R1.σ d1)))=inr (inl (R1.σ d1)):=by simp only[t1,dif_pos a1];exact sN (by simp) (by simp[h0])
     rw[h1,a6 _ (Or.inl ⟨_,rfl⟩)]
    exact rS (Or.inr hs1.symm)
  have b1:∀ d2:Fin (2*(m+1-i.val)),
    R.j0 (inr (inr d2)) (inr (inr (R2.σ d2))):=fun d2=>by
   have a3:0 < m+1-i.val:=by have:=d2.isLt;omega
   have a7:∀ d:Bool⊕Fin (2*i.val)⊕Fin (2*(m+1-i.val)),
     (∃ x,d=inr (inr x))\/d=inl true->t1 d=d:=by
    intro d hd
    by_cases a1:0 < i.val
    . simp only[t1,dif_pos a1];rcases hd with ⟨x,rfl⟩|rfl <;> exact sN (by simp) (by simp)
    . simp[t1,dif_neg a1]
   by_cases h0:R2.σ d2=⟨0,by omega⟩
   .
    have hs1:R.σ (inr (inr d2))=inl true:=by change t2 (t1 (a0 (inr (inr d2))))=inl true;have h1:a0 (inr (inr d2))=inr (inr (R2.σ d2)):=rfl;rw[h1,a7 _ (Or.inl ⟨_,rfl⟩)];simp[t2,dif_pos a3,h0]
    have hs2:R.σ (inl true)=inr (inr ⟨0,by omega⟩):=by change t2 (t1 (a0 (inl true)))=_;have h1:a0 (inl true)=inl true:=rfl;rw[h1,a7 _ (Or.inr rfl)];simp[t2,dif_pos a3]
    rw[h0];exact rTr (rS (Or.inr hs1.symm)) (rS (Or.inr hs2.symm))
   .
    have hs1:R.σ (inr (inr d2))=inr (inr (R2.σ d2)):=by change t2 (t1 (a0 (inr (inr d2))))=_;have h1:a0 (inr (inr d2))=inr (inr (R2.σ d2)):=rfl;rw[h1,a7 _ (Or.inl ⟨_,rfl⟩)];simp only[t2,dif_pos a3];exact sN (by simp) (by simp[h0])
    exact rS (Or.inr hs1.symm)
  intro d;rcases d with (b|(d1|d2))
  .
   cases b
   . exact rR
   . exact hft
  .
   have a1:0 < i.val:=by have:=d1.isLt;omega
   have hlift:∀ a b,R1.j0 a b->R.j0 (inr (inl a)) (inr (inl b)):=by
    intro a b h
    induction h with
   |refl=>exact rR
   |tail _ hstep ih=>
     rcases hstep with rfl|rfl
     . exact rT ih (Or.inl rfl)
     . exact rTr ih (b2 _)
   have h0:R.j0 (inl false) (inr (inl ⟨0,by omega⟩)):=by
    have hs:R.σ (inl false)=inr (inl ⟨0,by omega⟩):=by
     change t2 (t1 (a0 (inl false)))=_;have a5:a0 (inl false)=inl false:=rfl;rw[a5];have h1:t1 (inl false)=inr (inl ⟨0,by omega⟩):=by simp[t1,dif_pos a1]
     rw[h1]
     by_cases a3:0 < m+1-i.val
     . simp only[t2,dif_pos a3];exact sN (by simp) (by simp)
     . simp[t2,dif_neg a3]
    exact rS (Or.inr hs.symm)
   exact R.j1.trans (hlift d1 ⟨0,by omega⟩ (kH a1 x1 d1 _)) (R.j1.symm h0)
  .
   have a3:0 < m+1-i.val:=by have:=d2.isLt;omega
   have hlift:∀ a b,R2.j0 a b->R.j0 (inr (inr a)) (inr (inr b)):=by
    intro a b h
    induction h with
   |refl=>exact rR
   |tail _ hstep ih=>
     rcases hstep with rfl|rfl
     . exact rT ih (Or.inl rfl)
     . exact rTr ih (b1 _)
   have h0:R.j0 (inl true) (inr (inr ⟨0,by omega⟩)):=by
    have hs:R.σ (inl true)=inr (inr ⟨0,by omega⟩):=by
     change t2 (t1 (a0 (inl true)))=_;have a5:a0 (inl true)=inl true:=rfl;rw[a5]
     have h1:t1 (inl true)=inl true:=by
       by_cases a1:0 < i.val
       . simp only[t1,dif_pos a1];exact sN (by simp) (by simp)
       . simp[t1,dif_neg a1]
     rw[h1];simp[t2,dif_pos a3]
    exact rS (Or.inr hs.symm)
   exact R.j1.trans (hlift d2 ⟨0,by omega⟩ (kH a3 x2 d2 _)) (R.j1.trans (R.j1.symm h0) hft)
 refine ⟨fun a b=>R.j1.trans (hreach_all a) (R.j1.symm (hreach_all b)),hplan,hso_p,?_⟩
 rw[hcard_p,b6,b5];omega
private noncomputable def jr {m:ℕ} (M':LabeledMap (m+1)) (d:ℕ) :
  Perm (Bool⊕Fin (2*(m+1))) :=
 let r':Bool⊕Fin (2*(m+1)):=inr (rootDart M')
 let w:Bool⊕Fin (2*(m+1)):=inr (((M'.σ*M'.α)^(d-1)) (rootDart M'))
 if d=1 then
  swap (inl true) (inl false)*swap (inl false) r'
 else if d=rootFaceDeg M'+1 then
  swap (inl false) (inl true)*swap (inl true) r'
 else
  swap (inl false) w*swap (inl true) r'
private noncomputable def jz {m:ℕ} (M':LabeledMap (m+1)) (d:ℕ) :
  jl (Bool⊕Fin (2*(m+1))) where
 α:=sumCongr jR M'.α
 σ:=jr M' d*sumCongr 1 M'.σ
 α_invol d:=by
  rcases d with b|x
  · exact cA inl (l3 b)
  · exact cA inr (M'.α_invol x)
 α_fpfree d h:=by
  rcases d with b|x
  · exact l2 b (sJ h)
  · exact M'.α_fpfree x (sI h)
private lemma jZ {m:ℕ} (M:LabeledMap m):rootFaceDeg M=minimalPeriod (M.σ*M.α) (rootDart M):=by
 rw[<-ky];unfold rootFaceDeg
 refine cC
  {
   toFun:=fun⟨d,hd⟩=>⟨d,qE hd⟩
   invFun:=fun⟨d,hd⟩=>⟨d,qS hd⟩
   left_inv:=fun _=>rfl
   right_inv:=fun _=>rfl }
private lemma kE {D:Type*} [Finite D] [DecidableEq D]
  (π:Perm D) {a b y c:D}
  (ha:π a=a) (hb:π b=b) (hab:a≠b) (hby:b≠y) (hay:a≠y) (hac:a≠c)
  (hcy:c=b\/SameOrbit π c y) :
  let ψ:=swap a c*swap b y*π
  SameOrbit ψ a b /\
  card {x // SameOrbit ψ x a}=card {x // SameOrbit π x y}+2 /\
  numOrbits ψ+2=numOrbits π:=by
 intro ψ
 have h1:=k0 π hb hby
 have hfix:(swap b y*π) a=a:=by rw[mA,ha];exact sN hab hay
 have h2:=k0 (swap b y*π) hfix hac;have a0:ψ=swap a c*(swap b y*π):=mul_assoc _ _ _;have hso_b:SameOrbit (swap b y*π) b y:=(h1.1 b).mpr (Or.inl rfl);have hso_c:SameOrbit (swap b y*π) c y:=hcy.elim (fun h=>h▸hso_b) (fun h=>(h1.1 c).mpr (Or.inr h))
 have hso_cb:SameOrbit (swap b y*π) b c :=(sE _).trans hso_b ((sE _).symm hso_c);have hso_ac:SameOrbit ψ a c:=a0▸(h2.1 a).mpr (Or.inl rfl);have hso_ab:SameOrbit ψ a b :=(sE _).trans hso_ac ((sE _).symm (a0▸(h2.1 b).mpr (Or.inr hso_cb)));refine ⟨hso_ab,?_,?_⟩
 . rw[kO ψ hso_ac,a0,h2.2.1,kO _ hso_c,h1.2.1]
 . rw[a0];have:=h1.2.2;have:=h2.2.2;omega
private lemma kM {m d:ℕ} (M':LabeledMap (m+1))
  (hd1:1<=d) (hd2:d<=rootFaceDeg M'+1) :
  let R:=jz M' d
  R.j2 /\
  numOrbits R.σ+numOrbits (R.σ*R.α)=(m+2)+2 /\
  ¬ SameOrbit (R.σ*R.α) (inl false) (inl true) /\
  card {x // SameOrbit (R.σ*R.α) x (inl false)}=d:=by
 intro R;let r':Bool⊕Fin (2*(m+1)):=inr (rootDart M');let p':Perm (Fin (2*(m+1))):=M'.σ*M'.α;let w:Bool⊕Fin (2*(m+1)):=inr ((p'^(d-1)) (rootDart M'));let a0:Perm (Bool⊕Fin (2*(m+1))):=sumCongr 1 M'.σ;let a1:Perm (Bool⊕Fin (2*(m+1))):=sumCongr 1 p';let ψ:Perm (Bool⊕Fin (2*(m+1))):=jr M' d*a1
 have a9:R.σ*R.α*swap (inl false) (inl true)=ψ:=by
  have hcore:a0*sumCongr jR M'.α *
    swap (inl false) (inl true)=a1:=by
   ext x;rcases x with b|y
   . cases b <;> rfl
   . change a0 (sumCongr jR M'.α (swap (inl false) (inl true) (inr y)))=_;rw[sN (by simp) (by simp)];rfl
  change jr M' d*a0*sumCongr jR M'.α * swap (inl false) (inl true)=jr M' d*a1;rw[mul_assoc (jr M' d),mul_assoc (jr M' d),hcore]
 have a4:ψ*swap (inl false) (inl true)=R.σ*R.α:=by rw[<-a9,mul_assoc];simp
 have hnum_tau:∀ p:Perm (Fin (2*(m+1))),
   numOrbits (jr M' d*sumCongr 1 p)=numOrbits p:=fun p=>by
  let w0:Perm (Bool⊕Fin (2*(m+1))):=sumCongr 1 p
  have hnum0:numOrbits w0=2+numOrbits p:=by rw[kN (1:Perm Bool) p,ln]
  have hstep:∀ {a b y c:Bool⊕Fin (2*(m+1))},
    w0 a=a->w0 b=b->a≠b->b≠y->a≠y->a≠c ->
    numOrbits (swap a c*swap b y*w0)=numOrbits p :=
   fun {a b y c} ha hb hab hby hay hac=>by
    have h1:=(k0 w0 hb hby).2.2
    have hfix:(swap b y*w0) a=a:=by rw[mA,ha];exact sN hab hay
    have h2:=(k0 (swap b y*w0) hfix hac).2.2;rw[mul_assoc];omega
  unfold jr
  split_ifs
  . exact hstep rfl rfl (by simp) (by simp) (by simp) (by simp)
  . exact hstep rfl rfl (by simp) (by simp) (by simp) (by simp)
  . exact hstep rfl rfl (by simp) (by simp) (by simp) (by simp)
 have a5:SameOrbit a1 w r':=by
  have hpow:∀ n:ℕ,(a1^n) r'=inr ((p'^n) (rootDart M')):=fun n=>by
   induction n with
  |zero=>rfl
  |succ n ih=>rw[pS,pS,mA,mA,ih];rfl
  exact (sE _).symm (jj.mpr ⟨d-1,hpow (d-1)⟩)
 have a3:card {x // SameOrbit a1 x r'}=rootFaceDeg M':=by rw[jZ,<-ky];exact kz 1 p' (rootDart M')
 have a6:SameOrbit ψ (inl false) (inl true) /\
   card {x // SameOrbit ψ x (inl false)}=rootFaceDeg M'+2:=by
  have a8:ψ=jr M' d*a1:=rfl;rw[a8];unfold jr
  split_ifs
  . obtain ⟨hso,hc,_⟩:=kE a1 (a:=inl true) (b:=inl false) (y:=r') (c:=inl false) rfl rfl (by simp) (by simp[r']) (by simp[r']) (by simp) (Or.inl rfl);exact ⟨(sE _).symm hso,by rw[<-kO _ hso,hc,a3]⟩
  . obtain ⟨hso,hc,_⟩:=kE a1 (a:=inl false) (b:=inl true) (y:=r') (c:=inl true) rfl rfl (by simp) (by simp[r']) (by simp[r']) (by simp) (Or.inl rfl);exact ⟨hso,by rw[hc,a3]⟩
  . obtain ⟨hso,hc,_⟩:=kE a1 (a:=inl false) (b:=inl true) (y:=r') (c:=w) rfl rfl (by simp) (by simp[r']) (by simp[r']) (by simp[w]) (Or.inr a5);exact ⟨hso,by rw[hc,a3]⟩
 obtain ⟨hnot_p,_,_,hcard_p,hnum_p⟩:=ka ψ (by simp) a6.1;rw[a4] at hnot_p hcard_p hnum_p
 have hplan:numOrbits R.σ+numOrbits (R.σ*R.α)=(m+2)+2:=by have hV:numOrbits R.σ=numOrbits M'.σ:=hnum_tau M'.σ;have hF:numOrbits ψ=numOrbits (M'.σ*M'.α):=hnum_tau p';have hMp:=M'.planar;omega
 have hdeg:card {x // SameOrbit (R.σ*R.α) x (inl false)}=d:=by
  by_cases hd_eq1:d=1
  .
   subst hd_eq1
   have hfix:(R.σ*R.α) (inl false)=inl false:=by rw[<-a4,mA,sL];change jr M' 1 (a1 (inl true))=inl false;have h0:a1 (inl true)=inl true:=rfl;rw[h0];simp only[jr,↓reduceIte,mul_apply];have h1:swap (inl false) r' (inl true)=inl true :=sN (by simp) (by simp[r']);rw[show swap (inl false) (inr (rootDart M')) (inl true)=inl true from h1,sL]
   exact kc (R.σ*R.α) hfix
  .
   by_cases hd_top:d=rootFaceDeg M'+1
   .
    have hfix:(R.σ*R.α) (inl true)=inl true:=by rw[<-a4,mA,sR];change jr M' d (a1 (inl false))=inl true;have h0:a1 (inl false)=inl false:=rfl;rw[h0];simp only[jr,if_neg hd_eq1,if_pos hd_top,mul_apply];have h1:swap (inl true) r' (inl false)=inl false :=sN (by simp) (by simp[r']);rw[show swap (inl true) (inr (rootDart M')) (inl false)=inl false from h1,sL]
    have hcard_t:card {x // SameOrbit (R.σ*R.α) x (inl true)}=1 :=kc (R.σ*R.α) hfix;rw[a6.2,hcard_t] at hcard_p;omega
   .
    have hD:minimalPeriod p' (rootDart M')=rootFaceDeg M' :=(jZ M').symm
    have hinj:∀ {a b},a < rootFaceDeg M'->b < rootFaceDeg M' ->
      (p'^a) (rootDart M')=(p'^b) (rootDart M')->a=b:=fun ha hb h=>
     fM (hD.symm▸ha) (hD.symm▸hb) (by simpa [jD] using h)
    have htau:jr M' d=swap (inl false) w*swap (inl true) r':=by unfold jr;rw[iN hd_eq1,iN hd_top]
    have a2:w≠r':=fun h=>by
     have:=@hinj (d-1) 0 (by omega) (by omega) (by simpa [w,r'] using sI h);omega
    have a7:∀ j,1<=j->j < d ->
      ((R.σ*R.α)^j) (inl false)=inr ((p'^(j-1)) (rootDart M')):=by
     intro j hj1 hjd
     induction j with
    |zero=>omega
    |succ j ih=>
      rcases eq_or_lt_of_le (Nat.zero_le j) with rfl|hjpos
      . rw[zero_add,pow_one,Nat.sub_self,pow_zero,oA];rw[<-a4,mA,sL];change jr M' d (a1 (inl true))=r';have h0:a1 (inl true)=inl true:=rfl;rw[h0,htau,mA,sL,sN (by simp[r']) a2.symm]
      .
       have hprev:=ih hjpos (by omega);rw[pS,mA,hprev,<-a4,mA,sN (by simp) (by simp)];change jr M' d (a1 (inr ((p'^(j-1)) (rootDart M'))))=_
       have hstep:a1 (inr ((p'^(j-1)) (rootDart M'))) =
         inr ((p'^j) (rootDart M')):=by
        change inr (p' ((p'^(j-1)) (rootDart M')))=_;rw[<-mA,<-pS,Nat.sub_add_cancel hjpos]
       rw[hstep,htau,mA]
       have hne_r':inr ((p'^j) (rootDart M'))≠r':=fun h=>by
        have:=@hinj j 0 (by omega) (by omega) (by simpa [r'] using sI h);omega
       have hne_w:inr ((p'^j) (rootDart M'))≠w:=fun h=>by
        have:=@hinj j (d-1) (by omega) (by omega) (by simpa [w] using sI h);omega
       rw[sN (by simp) hne_r',sN (by simp) hne_w];simp
    have hret:((R.σ*R.α)^d) (inl false)=inl false:=by
     have hd_sub:d=(d-1)+1:=by omega
     conv_lhs=>rw[hd_sub,pS,mA]
     rw[a7 (d-1) (by omega) (by omega),<-a4,mA,sN (by simp) (by simp)];change jr M' d (a1 (inr ((p'^(d-1-1)) (rootDart M'))))=inl false
     have hstep:a1 (inr ((p'^(d-1-1)) (rootDart M')))=w:=by change inr (p' ((p'^(d-1-1)) (rootDart M')))=inr ((p'^(d-1)) (rootDart M'));rw[<-mA,<-pS,Nat.sub_add_cancel (by omega)]
     rw[hstep,htau,mA,sN (by simp[w]) a2,sR]
    rw[ky]
    have hper:Function.IsPeriodicPt (R.σ*R.α) d (inl false):=by rw[Function.IsPeriodicPt,Function.IsFixedPt,<-jD];exact hret
    have hle:minimalPeriod (R.σ*R.α) (inl false)<=d :=Nat.le_of_dvd (by omega) hper.minimalPeriod_dvd;have hpos:0 < minimalPeriod (R.σ*R.α) (inl false) :=Function.minimalPeriod_pos_of_mem_periodicPts (kd _ _);by_contra hne;have hlt:minimalPeriod (R.σ*R.α) (inl false) < d:=by omega
    have h1:=a7 (minimalPeriod (R.σ*R.α) (inl false)) hpos hlt;rw[jD,Function.iterate_minimalPeriod] at h1;cases h1
 have hconn:R.j2:=by
  have hfr:∀ x:Fin (2*(m+1)),SameOrbit R.σ (inr x) (inr (M'.σ x)):=fun x=>by
   let P:Bool⊕Fin (2*(m+1))->Prop:=fun z=>z≠inl false/\z≠inl true
   have hP:∀ z,P (a0 z)↔P z:=fun z=>by
    rcases z with b|y
    . cases b <;> rfl
    . simp[P,a0]
   have hfr_eq:jk R.σ P=js a0 P hP:=by
    change jk (jr M' d*a0) P=_;unfold jr
    split_ifs with h1 h2
    . exact kv a0 (by simp) rfl rfl (by simp)
    .
     let π:=swap (inl false) (inl true) * swap (inl true) (inr (rootDart M'))*a0;have hc:=kv a0 (a:=inl true) (b:=inl false) (y:=inr (rootDart M')) (by simp) rfl rfl (by simp);ext z;let Q:Bool⊕Fin (2*(m+1))->Prop:=fun d=>d≠inl true/\d≠inl false
     have hPQ:∀ d,P d↔Q d:=fun _=>and_comm
     have hstep:jk π P z =
       ⟨(jk π Q ⟨z.1,(hPQ _).mp z.2⟩).1,(hPQ _).mpr (jk π Q ⟨z.1,(hPQ _).mp z.2⟩).2⟩:=by
      refine jy π P z _ (jC π Q ⟨z.1,(hPQ _).mp z.2⟩)
       (jO π Q _).1 rfl (fun j hj0 hj=>fun hPj=>
        jY π Q _ hj ⟨hj0,(hPQ _).mp hPj⟩)
     change (jk π P z).1=_;rw[hstep];have hc':=cA (fun f=>(f ⟨z.1,(hPQ _).mp z.2⟩).1) hc
     exact hc'
    .
     have hD:minimalPeriod p' (rootDart M')=rootFaceDeg M' :=(jZ M').symm
     have a2:w≠r':=fun h=>by
      have:=fM
       (show d-1 < minimalPeriod p' (rootDart M') by omega)
       (show 0 < minimalPeriod p' (rootDart M') by omega)
       (by simpa [jD,w,r'] using sI h)
      omega
     exact kK a0 (by simp) rfl rfl (by simp) (by simp) a2
   have h1:SameOrbit (jk R.σ P) ⟨inr x,by simp[P]⟩
     ⟨inr (M'.σ x),by simp[P]⟩:=by
    rw[hfr_eq];exact jj.mpr ⟨1,by ext;rfl⟩
   exact (kf R.σ P _ _).mp h1
  have hreach_r':∀ x:Fin (2*(m+1)),R.j0 (inr x) r':=fun x=>by
   have hpath:=M'.connected x (rootDart M')
   suffices ∀ a b,ReflTransGen (fun u v=>v=M'.α u\/v=M'.σ u) a b -> R.j0 (inr a) (inr b) from this x (rootDart M') hpath
   intro a b h
   induction h with
  |refl=>exact rR
  |tail _ hstep ih=>
    rcases hstep with rfl|rfl
    . exact rT ih (Or.inl rfl)
    . exact rTr ih (R.jfσ (hfr _))
  have hft:R.j0 (inl false) (inl true) :=rS (Or.inl rfl)
  have hbool:R.j0 (inl false) r'\/R.j0 (inl true) r':=by
   by_cases h1:d=1
   .
    left
    have hs:R.σ (inl false)=r':=by change jr M' d (a0 (inl false))=r';have h0:a0 (inl false)=inl false:=rfl;rw[h0];simp only[jr,if_pos h1,mul_apply,swap_apply_left];exact sN (by simp) (by simp)
    exact rS (Or.inr hs.symm)
   .
    right
    by_cases h2:d=rootFaceDeg M'+1
    .
     have hs:R.σ (inl true)=r':=by change jr M' d (a0 (inl true))=r';have h0:a0 (inl true)=inl true:=rfl;rw[h0];simp only[jr,if_neg h1,if_pos h2,mul_apply,swap_apply_left];exact sN (by simp) (by simp)
     exact rS (Or.inr hs.symm)
    .
     have hD:minimalPeriod p' (rootDart M')=rootFaceDeg M' :=(jZ M').symm
     have a2:w≠r':=fun h=>by
      have:=fM
       (show d-1 < minimalPeriod p' (rootDart M') by omega)
       (show 0 < minimalPeriod p' (rootDart M') by omega)
       (by simpa [jD,w,r'] using sI h)
      omega
     have hs:R.σ (inl true)=r':=by change jr M' d (a0 (inl true))=r';have h0:a0 (inl true)=inl true:=rfl;rw[h0];simp only[jr,if_neg h1,if_neg h2,mul_apply,swap_apply_left];exact sN (by simp) a2.symm
     exact rS (Or.inr hs.symm)
  have hall:∀ z,R.j0 z r':=fun z=>by
   rcases z with b|x
   .
    cases b
    . exact hbool.elim id (fun h=>R.j1.trans hft h)
    . exact hbool.elim (fun h=>R.j1.trans (R.j1.symm hft) h) id
   . exact hreach_r' x
  exact fun a b=>R.j1.trans (hall a) (R.j1.symm (hall b))
 exact ⟨hconn,hplan,hnot_p,hdeg⟩
private abbrev kT (m d:ℕ):Type :=
 Σ (i:Fin (m+2)) (d₁:Fin (d-1)),
  {x₁:jo i.val // jx i.val x₁=d₁.val} ×
  {x₂:jo (m+1-i.val) // jx (m+1-i.val) x₂=d-2-d₁.val}
private abbrev ks (m d:ℕ):Type :=
 {x':RootedMap (m+1) // 1<=d/\d-1<=rootFaceDegQ x'}
private lemma kp {D1 D2:Type*} [Finite D1] [DecidableEq D1] [Finite D2] [DecidableEq D2] (R1:jl D1) (r1:D1) (R2:jl D2) (r2:D2) (k:ℕ) (hk:0 < k) (hc1:card D1=2*k) (hconn1:R1.j2) (hp₁:numOrbits R1.σ+numOrbits (R1.σ*R1.α)=k+2) (hc2:card D2=2*k) (hconn2:R2.j2) (hp₂:numOrbits R2.σ+numOrbits (R2.σ*R2.α)=k+2) (heq:jw R1 r1 k hk hc1 hconn1 hp₁=jw R2 r2 k hk hc2 hconn2 hp₂):∃ f:D1≃D2,f r1=r2/\(∀ x,f (R1.α x)=R2.α (f x))/\(∀ x,f (R1.σ x)=R2.σ (f x)):=by
 obtain ⟨π,h0,hα,hσ⟩:=qE heq;let a0:=choose (jN r1 k hk hc1);have a2:a0 ⟨0,by omega⟩=r1:=choose_spec (jN r1 k hk hc1);let a1:=choose (jN r2 k hk hc2);have a3:a1 ⟨0,by omega⟩=r2:=choose_spec (jN r2 k hk hc2);refine ⟨(a0.symm.trans π).trans a1,?_,?_,?_⟩
 . change a1 (π (a0.symm r1))=r2;rw[<-a2,a0.symm_apply_apply];change a1 (π (rootDart (ke R1 r1 k hk hc1 hconn1 hp₁)))=r2;rw[h0];exact a3
 . intro x;have h1:=hα (a0.symm x);change π (a0.symm (R1.α (a0 (a0.symm x))))=a1.symm (R2.α (a1 (π (a0.symm x)))) at h1;rw[a0.apply_symm_apply] at h1;change a1 (π (a0.symm (R1.α x)))=R2.α (a1 (π (a0.symm x)));rw[h1,a1.apply_symm_apply]
 . intro x;have h1:=hσ (a0.symm x);change π (a0.symm (R1.σ (a0 (a0.symm x))))=a1.symm (R2.σ (a1 (π (a0.symm x)))) at h1;rw[a0.apply_symm_apply] at h1;change a1 (π (a0.symm (R1.σ x)))=R2.σ (a1 (π (a0.symm x)));rw[h1,a1.apply_symm_apply]
private lemma kj {m:ℕ} (i:Fin (m+2)):card (Bool⊕Fin (2*i.val)⊕Fin (2*(m+1-i.val)))=2*(m+2):=by
 rw[card_sum,card_sum,Nat.card_eq_fintype_card,Fintype.card_bool,Nat.card_fin,Nat.card_fin];have:=i.isLt;omega
private lemma ki (m:ℕ):card (Bool⊕Fin (2*(m+1)))=2*(m+2):=by
 rw[card_sum,Nat.card_eq_fintype_card,Fintype.card_bool,Nat.card_fin];omega
private noncomputable def jV (m d:ℕ) :
  kT m d⊕ks m d->{x:RootedMap (m+2) // rootFaceDegQ x=d}
|inl ⟨i,d₁,⟨x₁,hx₁⟩,⟨x₂,hx₂⟩⟩=>
  let hp:=jS i x₁ x₂
  ⟨jw (jp i x₁ x₂) (inl false) (m+2) (by omega)
    (kj i) hp.1 hp.2.1,
   by
    rw[k6,hp.2.2.2,hx₁,hx₂]
    have hd₁:=d₁.isLt
    omega⟩
|inr ⟨x',hd1,hd2⟩=>
  let M':=out x'
  have hdegM':rootFaceDeg M'=rootFaceDegQ x':=by
    have hx:qM (mapIsoSetoid (m+1)) M'=x':=qO x'
    conv_rhs=>rw[<-hx]
    rfl
  let hp:=kM M' hd1 (by omega)
  ⟨jw (jz M' d) (inl false) (m+2) (by omega)
    (ki m) hp.1 hp.2.1,
   by rw[k6,hp.2.2.2]⟩
private lemma l8 {k:ℕ} (hk:0 < k) (x y:jo k)
  (f:Fin (2*k)≃Fin (2*k))
  (h0:f ⟨0,by omega⟩=⟨0,by omega⟩)
  (hα:∀ d,f ((jm k x).α d)=(jm k y).α (f d))
  (hσ:∀ d,f ((jm k x).σ d)=(jm k y).σ (f d)):x=y:=by
 cases k with
|zero=>omega
|succ k=>
  have hx:qM (mapIsoSetoid (k+1)) (out x)=x:=qO x;have hy:qM (mapIsoSetoid (k+1)) (out y)=y:=qO y;rw[<-hx,<-hy];exact qS ⟨f,h0,hα,hσ⟩
private lemma l9 {k:ℕ} (hk:k=0) (a b:jo k):a=b:=by
 subst hk;cases a;cases b;rfl
private lemma ko {k:ℕ} (x:RootedMap k):rootFaceDeg (out x)=rootFaceDegQ x:=by
 conv_rhs=>rw[<-qO x]
 rfl
private lemma k7 {m:ℕ} (i:Fin (m+2))
  (x1:jo i.val) (x2:jo (m+1-i.val)) :
  let R:=jp i x1 x2
  let σ_ext:=jv (1:Perm Bool) (jm i.val x1).σ (jm (m+1-i.val) x2).σ
  ∀ x:{d // d≠inl false/\d≠R.α (inl false)},
   ((R.j3 (inl false)).σ x).1=σ_ext x.1:=by
 intro R σ_ext x;let P:Bool⊕Fin (2*i.val)⊕Fin (2*(m+1-i.val))->Prop :=fun d=>d≠inl false/\d≠inl true
 have hPα:R.α (inl false)=inl true:=rfl;change (jk R.σ P x).1=σ_ext x.1
 have a2:∀ d,P (σ_ext d)↔P d:=fun d=>by
  rcases d with b|(d1|d2)
  . cases b <;> rfl
  . simp[P,σ_ext,m1]
  . simp[P,σ_ext,m2]
 have hi:=i.isLt
 by_cases a1:0 < i.val <;> by_cases a0:0 < m+1-i.val
 .
  have heq:jk R.σ P=js σ_ext P a2:=by
   change jk ((if h:0 < m+1-i.val then
     swap (inl true) (inr (inr ⟨0,by omega⟩)) else 1) *
    (if h:0 < i.val then
     swap (inl false) (inr (inl ⟨0,by omega⟩)) else 1)*σ_ext) P=_
   rw[dP a0,dP a1]
   have hcomm:swap (inl true) (inr (inr (⟨0,by omega⟩:Fin (2*(m+1-i.val))))) *
     swap (inl false) (inr (inl (⟨0,by omega⟩:Fin (2*i.val)))) =
     swap (inl false) (inr (inl (⟨0,by omega⟩:Fin (2*i.val)))) *
     swap (inl true) (inr (inr (⟨0,by omega⟩:Fin (2*(m+1-i.val))))):=by
    ext z;rcases z with b|(d1|d2)
    .
     cases b
     . simp[mul_apply,swap_apply_of_ne_of_ne]
     . simp[mul_apply,swap_apply_of_ne_of_ne]
    .
     by_cases hd:d1=⟨0,by omega⟩
     . subst hd;simp[mul_apply,swap_apply_of_ne_of_ne]
     . simp[mul_apply,swap_apply_of_ne_of_ne,hd]
    .
     by_cases hd:d2=⟨0,by omega⟩
     . subst hd;simp[mul_apply,swap_apply_of_ne_of_ne]
     . simp[mul_apply,swap_apply_of_ne_of_ne,hd]
   rw[hcomm];exact kK σ_ext (by simp) rfl rfl (by simp) (by simp) (by simp)
  rw[heq];rfl
 .
  have heq:jk R.σ P=js σ_ext P a2:=by
   change jk ((if h:0 < m+1-i.val then
     swap (inl true) (inr (inr ⟨0,by omega⟩)) else 1) *
    (if h:0 < i.val then
     swap (inl false) (inr (inl ⟨0,by omega⟩)) else 1)*σ_ext) P=_
   rw[dN a0,dP a1,one_mul];let π:=swap (inl false) (inr (inl (⟨0,by omega⟩:Fin (2*i.val))))*σ_ext;have hc:=li σ_ext (a:=inl true) (b:=inl false) (y:=inr (inl (⟨0,by omega⟩:Fin (2*i.val)))) rfl rfl;ext z;let Q:Bool⊕Fin (2*i.val)⊕Fin (2*(m+1-i.val))->Prop :=fun d=>d≠inl true/\d≠inl false
   have hPQ:∀ d,P d↔Q d:=fun _=>and_comm
   have hstep:jk π P z =
     ⟨(jk π Q ⟨z.1,(hPQ _).mp z.2⟩).1,(hPQ _).mpr (jk π Q ⟨z.1,(hPQ _).mp z.2⟩).2⟩:=by
    refine jy π P z _ (jC π Q ⟨z.1,(hPQ _).mp z.2⟩)
     (jO π Q _).1 rfl (fun j hj0 hj=>fun hPj=>
      jY π Q _ hj ⟨hj0,(hPQ _).mp hPj⟩)
   change (jk π P z).1=_;rw[hstep];exact cA (fun f=>(f ⟨z.1,(hPQ _).mp z.2⟩).1) hc
  rw[heq];rfl
 .
  have heq:jk R.σ P=js σ_ext P a2:=by
   change jk ((if h:0 < m+1-i.val then
     swap (inl true) (inr (inr ⟨0,by omega⟩)) else 1) *
    (if h:0 < i.val then
     swap (inl false) (inr (inl ⟨0,by omega⟩)) else 1)*σ_ext) P=_
   rw[dP a0,dN a1,mul_one];exact li σ_ext (a:=inl false) (b:=inl true) (y:=inr (inr (⟨0,by omega⟩:Fin (2*(m+1-i.val))))) rfl rfl
  rw[heq];rfl
 . omega
private noncomputable def kF {A B C D:Type*} (f:C≃D)
  (ι₁:A->C) (ι₂:B->D) (hι₁:Function.Injective ι₁) (hι₂:Function.Injective ι₂)
  (h1:∀ a,∃ b,f (ι₁ a)=ι₂ b) (h2:∀ b,∃ a,f.symm (ι₂ b)=ι₁ a):A≃B where
 toFun a:=choose (h1 a)
 invFun b:=choose (h2 b)
 left_inv a:=by
  have ha:=choose_spec (h1 a)
  have hb:=choose_spec (h2 (choose (h1 a)))
  have h3:=(cA f.symm ha).trans hb
  rw[f.symm_apply_apply] at h3
  exact hι₁ h3.symm
 right_inv b:=by
  have hb:=choose_spec (h2 b)
  have ha:=choose_spec (h1 (choose (h2 b)))
  have h3:=(cA f hb).trans ha
  rw[f.apply_symm_apply] at h3
  exact hι₂ h3.symm
private lemma l4 {m:ℕ} {i i':Fin (m+2)}
  {x1:jo i.val} {x2:jo (m+1-i.val)}
  {x1':jo i'.val} {x2':jo (m+1-i'.val)}
  (f:(Bool⊕Fin (2*i.val)⊕Fin (2*(m+1-i.val))) ≃
     (Bool⊕Fin (2*i'.val)⊕Fin (2*(m+1-i'.val))))
  (hf0:f (inl false)=inl false)
  (hfα:∀ z,f ((jp i x1 x2).α z)=(jp i' x1' x2').α (f z))
  (hfσ:∀ z,f ((jp i x1 x2).σ z)=(jp i' x1' x2').σ (f z))
  (hσf:∀(j:Fin (m+2)) (y1:jo j.val) (y2:jo (m+1-j.val)),
   (jp j y1 y2).σ (inl false) =
    if h:0 < j.val then inr (inl ⟨0,by omega⟩) else inl false)
  (hpos1:0 < i.val->0 < i'.val)
  (hf_fr:∀ z (hz:z≠inl false/\z≠inl true),
   f (((jp i x1 x2).j3 (inl false)).σ ⟨z,hz⟩).1 =
    (((jp i' x1' x2').j3 (inl false)).σ ⟨f z,
      ⟨fun h=>hz.1 (f.injective (h.trans hf0.symm)),
       fun h=>hz.2 (f.injective (h.trans (by
        have h1:f (inl true)=inl true:=by
         have:=hfα (inl false);rw[hf0] at this;exact this
        exact h1.symm)))⟩⟩).1)
  (d1:Fin (2*i.val)) :
  ∃ d1':Fin (2*i'.val),f (inr (inl d1))=inr (inl d1'):=by
 have a0:0 < i.val:=by have:=d1.isLt;omega
 have h1':0 < i'.val:=hpos1 a0
 have h0eq:f (inr (inl ⟨0,by omega⟩))=inr (inl ⟨0,by omega⟩):=by have h:=hfσ (inl false);rw[hf0,hσf i x1 x2,hσf i' x1' x2',dP a0,dP h1'] at h;exact h
 suffices ∀ a b,(jm i.val x1).j0 a b ->
   (∃ a',f (inr (inl a))=inr (inl a')) ->
   ∃ b',f (inr (inl b))=inr (inl b') from
  this ⟨0,by omega⟩ d1 (kH a0 x1 ⟨0,by omega⟩ d1) ⟨⟨0,by omega⟩,h0eq⟩
 intro a b hp ha
 induction hp with
|refl=>exact ha
|@tail u v _ hstep ih=>
  obtain ⟨u',hu'⟩:=ih;rcases hstep with rfl|rfl
  . refine ⟨(jm i'.val x1').α u',?_⟩;have h1:=hfα (inr (inl u));rw[hu'] at h1;exact h1
  . refine ⟨(jm i'.val x1').σ u',?_⟩;have h1:=hf_fr (inr (inl u)) (by simp);rw[k7 i x1 x2,k7 i' x1' x2'] at h1;dsimp only at h1;change f (inr (inl ((jm i.val x1).σ u)))=_ at h1;rw[h1,hu'];rfl
private lemma m4 (m d:ℕ):Function.Injective (jV m d):=by
 rintro (⟨i,d1,⟨x1,hx₁⟩,⟨x2,hx₂⟩⟩|⟨x',hd1,hd2⟩) (⟨i',d1',⟨x1',hx1'⟩,⟨x2',hx2'⟩⟩|⟨x'',hd1',hd2'⟩) heq
 .
  have hrm:jw (jp i x1 x2) (inl false) (m+2) (by omega)
     (kj i) (jS i x1 x2).1 (jS i x1 x2).2.1 =
   jw (jp i' x1' x2') (inl false) (m+2) (by omega) (kj i') (jS i' x1' x2').1 (jS i' x1' x2').2.1 :=
   cA sV heq
  obtain ⟨f,hf0,a2,a1⟩:=kp _ _ _ _ _ _ _ _ _ _ _ _ hrm;set R:=jp i x1 x2;set R':=jp i' x1' x2'
  have hf1:f (inl true)=inl true:=by have:=a2 (inl false);rwa [hf0] at this
  have hfP:∀ z,(z≠inl false/\z≠inl true) ↔
     (f z≠inl false/\f z≠inl true):=fun z=>
   ⟨fun⟨h1,h2⟩=>⟨fun h=>h1 (f.injective (h.trans hf0.symm)),
            fun h=>h2 (f.injective (h.trans hf1.symm))⟩,
    fun⟨h1,h2⟩=>⟨fun h=>h1 (h▸hf0),fun h=>h2 (h▸hf1)⟩⟩
  have hf_fr:∀ z (hz:z≠inl false/\z≠inl true),
     f ((R.j3 (inl false)).σ ⟨z,hz⟩).1 =
     ((R'.j3 (inl false)).σ ⟨f z,(hfP z).mp hz⟩).1:=by
   intro z hz;set P:=fun w=>w≠(inl false:Bool⊕Fin (2*i.val)⊕Fin (2*(m+1-i.val))) /\ w≠inl true
   set P':=fun w=>w≠(inl false:Bool⊕Fin (2*i'.val)⊕Fin (2*(m+1-i'.val))) /\ w≠inl true
   have hpow:∀ n:ℕ,f ((R.σ^n) z)=(R'.σ^n) (f z):=fun n=>by
     induction n with
    |zero=>rfl
    |succ n ih=>rw[pS,pS,mA,mA,a1,ih]
   set k:=jC R.σ P ⟨z,hz⟩;have hk:=jO R.σ P ⟨z,hz⟩
   have hres:=jy R'.σ P' ⟨f z,(hfP z).mp hz⟩
     ⟨f ((jk R.σ P ⟨z,hz⟩).1),(hfP _).mp (jk R.σ P ⟨z,hz⟩).2⟩ k hk.1
     (by rw[<-hpow k];rfl)
     (fun j hj0 hj hP'=>jY R.σ P ⟨z,hz⟩ hj ⟨hj0,(hfP _).mpr (by rwa [hpow j])⟩)
   exact (cA sV hres).symm
  have a5:∀(k:Fin (m+2)) (y1:jo k.val) (y2:jo (m+1-k.val)),
     (jp k y1 y2).σ (inl false) =
     if h:0 < k.val then inr (inl ⟨0,by omega⟩) else inl false:=fun k y1 y2=>by
   dsimp only[jp];rw[mA,mA];have h0:jv (1:Perm Bool) (jm k.val y1).σ (jm (m+1-k.val) y2).σ (inl false)=inl false:=rfl;rw[h0]
   by_cases a0:0 < k.val
   .
     rw[dP a0,dP a0,sL]
     by_cases a3:0 < m+1-k.val
     . rw[dP a3];exact sN (by simp) (by simp)
     . rw[dN a3];rfl
   .
     rw[dN a0,dN a0,oA]
     by_cases a3:0 < m+1-k.val
     . rw[dP a3];exact sN (by simp) (by simp)
     . rw[dN a3];rfl
  have a9:∀(k:Fin (m+2)) (y1:jo k.val) (y2:jo (m+1-k.val)),
     (jp k y1 y2).σ (inl true) =
     if h:0 < m+1-k.val then inr (inr ⟨0,by omega⟩) else inl true:=fun k y1 y2=>by
   dsimp only[jp];rw[mA,mA];have h0:jv (1:Perm Bool) (jm k.val y1).σ (jm (m+1-k.val) y2).σ (inl true)=inl true:=rfl;rw[h0]
   have h1:(if a0:0 < k.val then
       swap (inl false:Bool⊕Fin (2*k.val)⊕Fin (2*(m+1-k.val)))
         (inr (inl ⟨0,by omega⟩)) else 1)
       (inl true)=inl true:=by
     by_cases a0:0 < k.val
     . rw[dP a0];exact sN (by simp) (by simp)
     . rw[dN a0];rfl
   rw[h1]
   by_cases a3:0 < m+1-k.val
   . rw[dP a3,dP a3,sL]
   . rw[dN a3,dN a3];rfl
  have hpos1_iff:0 < i.val↔0 < i'.val:=by
   have h:=a1 (inl false);rw[hf0] at h;change f ((jp i x1 x2).σ (inl false))=(jp i' x1' x2').σ (inl false) at h;rw[a5 i x1 x2,a5 i' x1' x2'] at h
   by_cases a0:0 < i.val <;> by_cases h1':0 < i'.val
   . simp[a0,h1']
   . rw[dP a0,dN h1'] at h;exact absurd (f.injective (h.trans hf0.symm)) (by simp)
   . rw[dN a0,dP h1',hf0] at h;cases h
   . simp[a0,h1']
  have hf_inl:∀ d1:Fin (2*i.val),∃ d1':Fin (2*i'.val),f (inr (inl d1))=inr (inl d1') :=l4 f hf0 a2 a1 a5 hpos1_iff.mp (fun z hz=>hf_fr z hz)
  have hf_inv_inl:∀ d1':Fin (2*i'.val),∃ d1:Fin (2*i.val),f.symm (inr (inl d1'))=inr (inl d1):=by
   have hfα':∀ x,f.symm (R'.α x)=R.α (f.symm x):=fun x=>
     f.injective (by rw[f.apply_symm_apply,a2,f.apply_symm_apply])
   have hfσ':∀ x,f.symm (R'.σ x)=R.σ (f.symm x):=fun x=>
     f.injective (by rw[f.apply_symm_apply,a1,f.apply_symm_apply])
   have hf0':f.symm (inl false)=inl false:=f.injective (by rw[f.apply_symm_apply,hf0])
   exact l4 f.symm hf0' hfα' hfσ' a5 hpos1_iff.mpr (fun z hz=>by
     apply f.injective;rw[f.apply_symm_apply];have hfz:f.symm z≠inl false/\f.symm z≠inl true :=(hfP (f.symm z)).mpr (by rw[f.apply_symm_apply];exact hz);have h1:=hf_fr (f.symm z) hfz;dsimp only[R,R'] at h1
     have h2:((jp i' x1' x2').j3 (inl false)).σ ⟨f (f.symm z),(hfP _).mp hfz⟩ =
         ((jp i' x1' x2').j3 (inl false)).σ ⟨z,hz⟩ :=
       cA ((jp i' x1' x2').j3 (inl false)).σ (sX (f.apply_symm_apply z))
     exact (cA sV h2).symm.trans h1.symm)
  let e1:Fin (2*i.val)≃Fin (2*i'.val) :=kF f (inr∘inl) (inr∘inl) (Sum.inr_injective.comp Sum.inl_injective) (Sum.inr_injective.comp Sum.inl_injective) hf_inl hf_inv_inl
  have hi_eq:i=i':=by have hc:=cC e1;rw[Nat.card_fin,Nat.card_fin] at hc;exact Fin.ext (by omega)
  subst hi_eq
  have hx1_eq:x1=x1':=by
   by_cases a0:0 < i.val
   .
     refine l8 a0 x1 x1' e1 ?_ ?_ ?_
     .
       have h1:=choose_spec (hf_inl ⟨0,by omega⟩)
       have h0eq:f (inr (inl ⟨0,by omega⟩))=inr (inl ⟨0,by omega⟩):=by have h:=a1 (inl false);rw[hf0] at h;change f ((jp i x1 x2).σ (inl false))=(jp i x1' x2').σ (inl false) at h;rw[a5 i x1 x2,a5 i x1' x2',dP a0] at h;exact h
       exact sJ (sI (h1.symm.trans h0eq))
     . intro a;have ha:=choose_spec (hf_inl a);have a8:=choose_spec (hf_inl ((jm i.val x1).α a));have h1:=a2 (inr (inl a));change f (inr (inl ((jm i.val x1).α a)))=R'.α (f (inr (inl a))) at h1;rw[ha,a8] at h1;exact sJ (sI h1)
     . intro a;have ha:=choose_spec (hf_inl a);have a7:=choose_spec (hf_inl ((jm i.val x1).σ a));have h1:=hf_fr (inr (inl a)) (by simp);dsimp only[R,R'] at h1;rw[k7 i x1 x2,k7 i x1' x2'] at h1;dsimp only at h1;change f (inr (inl ((jm i.val x1).σ a)))=_ at h1;rw[ha,a7] at h1;exact sJ (sI h1)
   . exact l9 (by omega) x1 x1'
  have hx2_eq:x2=x2':=by
   by_cases a3:0 < m+1-i.val
   .
     have hf_inr:∀ d2:Fin (2*(m+1-i.val)),
         ∃ d2':Fin (2*(m+1-i.val)),f (inr (inr d2))=inr (inr d2'):=fun d2=>by
       rcases h:f (inr (inr d2)) with b|(d1'|d2')
       .
         cases b
         . exact absurd (f.injective (h.trans hf0.symm)) (by simp)
         . exact absurd (f.injective (h.trans hf1.symm)) (by simp)
       .
         obtain ⟨d1,hd₁⟩:=hf_inv_inl d1';have:f (inr (inl d1))=inr (inl d1'):=by rw[<-hd₁,f.apply_symm_apply]
         exact absurd (f.injective (h.trans this.symm)) (by simp)
       . exact ⟨d2',rfl⟩
     have hf_inv_inr:∀ d2':Fin (2*(m+1-i.val)),
         ∃ d2:Fin (2*(m+1-i.val)),f.symm (inr (inr d2'))=inr (inr d2):=fun d2'=>by
       rcases h:f.symm (inr (inr d2')) with b|(d1|d2)
       .
         have h':inr (inr d2')=f (inl b):=by rw[<-h,f.apply_symm_apply]
         cases b
         . rw[hf0] at h';cases h'
         . rw[hf1] at h';cases h'
       .
         obtain ⟨d1',hd₁'⟩:=hf_inl d1;have h':inr (inr d2')=f (inr (inl d1)):=by rw[<-h,f.apply_symm_apply]
         rw[hd₁'] at h';cases h'
       . exact ⟨d2,rfl⟩
     let e2:Fin (2*(m+1-i.val))≃Fin (2*(m+1-i.val)) :=kF f (inr∘inr) (inr∘inr) (Sum.inr_injective.comp Sum.inr_injective) (Sum.inr_injective.comp Sum.inr_injective) hf_inr hf_inv_inr;refine l8 a3 x2 x2' e2 ?_ ?_ ?_
     .
       have h1:=choose_spec (hf_inr ⟨0,by omega⟩)
       have h0eq:f (inr (inr ⟨0,by omega⟩))=inr (inr ⟨0,by omega⟩):=by have h:=a1 (inl true);rw[hf1] at h;change f ((jp i x1 x2).σ (inl true))=(jp i x1' x2').σ (inl true) at h;rw[a9 i x1 x2,a9 i x1' x2',dP a3] at h;exact h
       exact sI (sI (h1.symm.trans h0eq))
     . intro a;have ha:=choose_spec (hf_inr a);have a8:=choose_spec (hf_inr ((jm (m+1-i.val) x2).α a));have h1:=a2 (inr (inr a));change f (inr (inr ((jm (m+1-i.val) x2).α a)))=R'.α (f (inr (inr a))) at h1;rw[ha,a8] at h1;exact sI (sI h1)
     . intro a;have ha:=choose_spec (hf_inr a);have a7:=choose_spec (hf_inr ((jm (m+1-i.val) x2).σ a));have h1:=hf_fr (inr (inr a)) (by simp);dsimp only[R,R'] at h1;rw[k7 i x1 x2,k7 i x1' x2'] at h1;dsimp only at h1;change f (inr (inr ((jm (m+1-i.val) x2).σ a)))=_ at h1;rw[ha,a7] at h1;exact sI (sI h1)
   . exact l9 (by omega) x2 x2'
  have hd1_eq:d1=d1':=Fin.ext (by rw[<-hx₁,<-hx1',hx1_eq]);subst hd1_eq hx1_eq hx2_eq;rfl
 .
  exfalso
  have hrm:jw (jp i x1 x2) (inl false) (m+2) (by omega)
     (kj i) (jS i x1 x2).1 (jS i x1 x2).2.1 =
   jw (jz (out x'') d) (inl false) (m+2) (by omega) (ki m) _ _:=cA sV heq
  obtain ⟨f,hf0,a2,a1⟩:=kp _ _ _ _ _ _ _ _ _ _ _ _ hrm;have hf1:f (inl true)=inl true:=by have:=a2 (inl false);rwa [hf0] at this
  obtain ⟨k,hk⟩:=(jS i x1 x2).2.2.1;have hdegM'':=ko x'';exact (kM (out x'') hd1' (by omega)).2.2.1 ⟨k,by rw[<-hf0,<-k8 (w1:=(jp i x1 x2).σ*(jp i x1 x2).α) f (fun z=>by simp[mul_apply,a2,a1]) k (inl false),hk,hf1]⟩
 .
  exfalso
  have hrm:jw (jz (out x') d) (inl false) (m+2) (by omega)
     (ki m) _ _ =
   jw (jp i' x1' x2') (inl false) (m+2) (by omega) (kj i') (jS i' x1' x2').1 (jS i' x1' x2').2.1 :=
   cA sV heq
  obtain ⟨f,hf0,a2,a1⟩:=kp _ _ _ _ _ _ _ _ _ _ _ _ hrm.symm;have hf1:f (inl true)=inl true:=by have:=a2 (inl false);rwa [hf0] at this
  obtain ⟨k,hk⟩:=(jS i' x1' x2').2.2.1;have hdegM':=ko x';exact (kM (out x') hd1 (by omega)).2.2.1 ⟨k,by rw[<-hf0,<-k8 (w1:=(jp i' x1' x2').σ*(jp i' x1' x2').α) f (fun z=>by simp[mul_apply,a2,a1]) k (inl false),hk,hf1]⟩
 .
  set M':=out x';set M'':=out x'';have hdegM':rootFaceDeg M'=rootFaceDegQ x':=ko x';have hdegM'':rootFaceDeg M''=rootFaceDegQ x'':=ko x''
  have hrm:jw (jz M' d) (inl false) (m+2) (by omega)
     (ki m) _ _ =
   jw (jz M'' d) (inl false) (m+2) (by omega) (ki m) _ _:=cA sV heq
  obtain ⟨f,hf0,a2,a1⟩:=kp _ _ _ _ _ _ _ _ _ _ _ _ hrm
  have hf1:f (inl true)=inl true:=by have:=a2 (inl false);rwa [hf0] at this
  have hf_inr:∀ y:Fin (2*(m+1)),∃ y':Fin (2*(m+1)),f (inr y)=inr y':=fun y=>by
   rcases h:f (inr y) with b|y'
   .
     cases b
     . exact absurd (f.injective (h.trans hf0.symm)) (by simp)
     . exact absurd (f.injective (h.trans hf1.symm)) (by simp)
   . exact ⟨y',rfl⟩
  have hf_inv_inr:∀ y':Fin (2*(m+1)),∃ y:Fin (2*(m+1)),f.symm (inr y')=inr y:=fun y'=>by
   rcases h:f.symm (inr y') with b|y
   .
     have h':inr y'=f (inl b):=by rw[<-h,f.apply_symm_apply]
     cases b
     . rw[hf0] at h';cases h'
     . rw[hf1] at h';cases h'
   . exact ⟨y,rfl⟩
  let g:Perm (Fin (2*(m+1))) :=kF f inr inr Sum.inr_injective Sum.inr_injective hf_inr hf_inv_inr;have hg_def:∀ a,f (inr a)=inr (g a):=fun a=>choose_spec (hf_inr a)
  have hnb_fr:∀(N:LabeledMap (m+1)) (hN:d<=rootFaceDeg N+1) (a:Fin (2*(m+1))),
     (jk (jz N d).σ (fun z=>z≠inl false/\z≠inl true)
       ⟨inr a,by simp⟩).1=inr (N.σ a):=fun N hN a=>by
   let P:Bool⊕Fin (2*(m+1))->Prop:=fun z=>z≠inl false/\z≠inl true
   let a6:Perm (Bool⊕Fin (2*(m+1))):=sumCongr 1 N.σ
   have hP:∀ z,P (a6 z)↔P z:=fun z=>by
     rcases z with b|y
     . cases b <;> rfl
     . simp[P,a6]
   have hfr_eq:jk (jz N d).σ P=js a6 P hP:=by
     change jk (jr N d*a6) P=_;unfold jr
     split_ifs with h1 h2
     . exact kv a6 (by simp) rfl rfl (by simp)
     .
       let π:=swap (inl false) (inl true) * swap (inl true) (inr (rootDart N))*a6;have hc:=kv a6 (a:=inl true) (b:=inl false) (y:=inr (rootDart N)) (by simp) rfl rfl (by simp);ext z;let Q:Bool⊕Fin (2*(m+1))->Prop:=fun w=>w≠inl true/\w≠inl false
       have hPQ:∀ w,P w↔Q w:=fun _=>and_comm
       have hstep:jk π P z =
          ⟨(jk π Q ⟨z.1,(hPQ _).mp z.2⟩).1,(hPQ _).mpr (jk π Q ⟨z.1,(hPQ _).mp z.2⟩).2⟩:=by
         refine jy π P z _ (jC π Q ⟨z.1,(hPQ _).mp z.2⟩)
          (jO π Q _).1 rfl (fun j hj0 hj=>fun hPj=>
           jY π Q _ hj ⟨hj0,(hPQ _).mp hPj⟩)
       change (jk π P z).1=_;rw[hstep];exact cA (fun fn=>(fn ⟨z.1,(hPQ _).mp z.2⟩).1) hc
     .
       have hD:minimalPeriod (N.σ*N.α) (rootDart N)=rootFaceDeg N :=(jZ N).symm
       have a4:(inr (((N.σ*N.α)^(d-1)) (rootDart N)):Bool⊕Fin (2*(m+1))) ≠
          inr (rootDart N):=fun h=>by
         have:=fM
          (show d-1 < minimalPeriod (N.σ*N.α) (rootDart N) by omega)
          (show 0 < minimalPeriod (N.σ*N.α) (rootDart N) by omega)
          (by simpa [jD] using sI h)
         omega
       exact kK a6 (by simp) rfl rfl (by simp) (by simp) a4
   rw[hfr_eq];rfl
  have hroot_step:∀(N:LabeledMap (m+1)) (hN:d<=rootFaceDeg N+1),
     (if d=1 then (jz N d).σ (inl false) else (jz N d).σ (inl true)) =
     inr (rootDart N):=fun N hN=>by
   by_cases h1:d=1
   . rw[iP h1];change jr N d (sumCongr 1 N.σ (inl false))=_;have h0:sumCongr 1 N.σ (inl false)=inl false:=rfl;rw[h0];simp only[jr,if_pos h1,mul_apply,swap_apply_left];exact sN (by simp) (by simp)
   .
     rw[iN h1];change jr N d (sumCongr 1 N.σ (inl true))=_;have h0:sumCongr 1 N.σ (inl true)=inl true:=rfl;rw[h0];simp only[jr,if_neg h1]
     split_ifs with h2
     . simp only[mul_apply,swap_apply_left];exact sN (by simp) (by simp)
     .
       have hD:minimalPeriod (N.σ*N.α) (rootDart N)=rootFaceDeg N :=(jZ N).symm
       have a4:(inr (((N.σ*N.α)^(d-1)) (rootDart N)):Bool⊕Fin (2*(m+1))) ≠
          inr (rootDart N):=fun h=>by
         have:=fM
          (show d-1 < minimalPeriod (N.σ*N.α) (rootDart N) by omega)
          (show 0 < minimalPeriod (N.σ*N.α) (rootDart N) by omega)
          (by simpa [jD] using sI h)
         omega
       simp only[mul_apply,swap_apply_left];exact sN (by simp) a4.symm
  have hx_eq:x'=x'':=by
   have hx1:=qO x';have hx2:=qO x'';rw[<-hx1,<-hx2];apply qS;refine ⟨g,?_,?_,?_⟩
   .
     have hr1:=hroot_step M' (by omega);have hr2:=hroot_step M'' (by omega)
     have hfr:f (if d=1 then (jz M' d).σ (inl false)
         else (jz M' d).σ (inl true)) =
         (if d=1 then (jz M'' d).σ (inl false)
         else (jz M'' d).σ (inl true)):=by
       by_cases h1:d=1
       . simp only[if_pos h1,a1,hf0]
       . simp only[if_neg h1,a1,hf1]
     rw[hr1,hr2,hg_def] at hfr;exact sI hfr
   . intro a;have h1:=a2 (inr a);change f (inr (M'.α a))=(jz M'' d).α (f (inr a)) at h1;rw[hg_def,hg_def] at h1;exact sI h1
   .
     intro a;let P:Bool⊕Fin (2*(m+1))->Prop:=fun z=>z≠inl false/\z≠inl true
     have hfP:∀ z,P z↔P (f z):=fun z=>
       ⟨fun⟨h1,h2⟩=>⟨fun h=>h1 (f.injective (h.trans hf0.symm)),
             fun h=>h2 (f.injective (h.trans hf1.symm))⟩,
        fun⟨h1,h2⟩=>⟨fun h=>h1 (h▸hf0),fun h=>h2 (h▸hf1)⟩⟩
     have hpow:∀ n:ℕ,f (((jz M' d).σ^n) (inr a)) =
         ((jz M'' d).σ^n) (inr (g a)):=fun n=>by
       induction n with
      |zero=>exact hg_def a
      |succ n ih=>rw[pS,pS,mA,mA,a1,ih]
     set k:=jC (jz M' d).σ P ⟨inr a,by simp[P]⟩;have hk:=jO (jz M' d).σ P ⟨inr a,by simp[P]⟩;have hfr1:(jk (jz M' d).σ P ⟨inr a,by simp[P]⟩).1 = inr (M'.σ a):=hnb_fr M' (by omega) a;have hfr2:(jk (jz M'' d).σ P ⟨inr (g a),by simp[P]⟩).1 = inr (M''.σ (g a)):=hnb_fr M'' (by omega) (g a)
     have hstep:=jy (jz M'' d).σ P
       ⟨inr (g a),by simp[P]⟩
       ⟨f (inr (M'.σ a)),(hfP _).mp (by simp[P])⟩ k hk.1
       (by rw[<-hpow k];exact cA f hfr1)
       (fun j hj0 hj hP'=>jY (jz M' d).σ P ⟨inr a,by simp[P]⟩ hj ⟨hj0,(hfP _).mpr (by rwa [hpow j])⟩)
     have h2:inr (M''.σ (g a))=f (inr (M'.σ a)):=by have:=cA sV hstep;exact hfr2.symm.trans this
     rw[hg_def] at h2;exact sI h2.symm
  exact cA inr (sX hx_eq)
private lemma kr {D:Type*} [Finite D] [DecidableEq D]
  (R:jl D) (r:D) (k:ℕ) (hk:0 < k) (hc:card D=2*k)
  (hconn:R.j2) (hp:numOrbits R.σ+numOrbits (R.σ*R.α)=k+2) :
  let x:=jw R r k hk hc hconn hp
  let M_out:=out x
  ∃ e:Fin (2*k)≃D,
   e ⟨0,by omega⟩=r /\
   (∀ d,e (M_out.α d)=R.α (e d)) /\
   (∀ d,e (M_out.σ d)=R.σ (e d)):=by
 intro x M_out
 have h1:jw (jJ M_out) (rootDart M_out) k M_out.hm (by simp)
   M_out.connected M_out.planar=jw R r k hk hc hconn hp:=by
  rw[kq];exact qO x
 exact kp _ _ _ _ k hk _ _ _ hc hconn hp h1
private lemma l5 {m:ℕ} (M:LabeledMap (m+2)):card {z:Fin (2*(m+2)) // z≠rootDart M/\z≠M.α (rootDart M)}=2*(m+1):=by
 let r:=rootDart M;let P:Fin (2*(m+2))->Prop:=fun z=>z≠r/\z≠M.α r
 have hcompl:card {z // P z}+card {z // ¬ P z}=card (Fin (2*(m+2))):=by
  rw[<-card_sum]
  refine cC
   {
    toFun:=fun s=>match s with|inl x=>x.1|inr x=>x.1
    invFun:=fun z=>if hz:P z then inl ⟨z,hz⟩ else inr ⟨z,hz⟩
    left_inv:=fun s=>by rcases s with ⟨z,hz⟩|⟨z,hz⟩ <;> simp[hz]
    right_inv:=fun z=>by by_cases hz:P z <;> simp[hz] }
 have h2:card {z // ¬ P z}=2:=by
  have e:{z // ¬ P z}≃Bool :=
   ofBijective (fun x=>decide (x.1=r))
    ⟨fun⟨a,ha⟩ ⟨b,hb⟩ h=>by
      have ha':a=r\/a=M.α r:=by simp only[P,not_and_or,not_ne_iff] at ha;exact ha
      have hb':b=r\/b=M.α r:=by simp only[P,not_and_or,not_ne_iff] at hb;exact hb
      rcases ha' with ha1|ha1 <;> rcases hb' with hb1|hb1
      . exact sX (ha1.trans hb1.symm)
      . simp[ha1,hb1,M.α_fpfree r] at h
      . simp[ha1,hb1,M.α_fpfree r] at h
      . exact sX (ha1.trans hb1.symm),
     fun b=>by
      cases b
      . exact ⟨⟨M.α r,by simp[P]⟩,by simp[M.α_fpfree r]⟩
      . exact ⟨⟨r,by simp[P]⟩,by simp⟩⟩
  rw[cC e,Nat.card_eq_fintype_card,Fintype.card_bool]
 rw[Nat.card_fin] at hcompl;change card {z // P z}=2*(m+1);omega
private lemma kD {D:Type*} [Finite D] [DecidableEq D] (Q:D->Prop) (a:D) (ha:Q a):card {z:D // z≠a/\Q z}+1=card {z:D // Q z}:=by
 classical
 have e:{z:D // Q z}≃{z:D // z≠a/\Q z}⊕Unit :=
  {
   toFun:=fun⟨z,hz⟩=>if h:z=a then inr () else inl ⟨z,h,hz⟩
   invFun:=fun s=>match s with|inl ⟨z,_,hz⟩=>⟨z,hz⟩|inr ()=>⟨a,ha⟩
   left_inv:=fun⟨z,hz⟩=>by by_cases h:z=a <;> simp[h]
   right_inv:=fun s=>by
    rcases s with ⟨z,hne,hz⟩|u
    . simp[hne]
    . cases u;simp }
 rw[cC e,card_sum,Nat.card_unique (α:=Unit)]
private def kB:{k:ℕ}->0 < k->RootedMap k->jo k
|0,hk,_=>absurd hk (Nat.lt_irrefl 0)
|_+1,_,x=>x
private lemma l7 {k:ℕ} (hk:0 < k) (x:RootedMap k):jx k (kB hk x)=rootFaceDegQ x:=by
 cases k with
|zero=>omega
|succ _=>rfl
private lemma lc {k:ℕ} (hk:0 < k) (x:RootedMap k):jm k (kB hk x)=jJ (out x):=by
 cases k with
|zero=>omega
|succ _=>rfl
private lemma lv {D:Type*} (R:jl D) (C:D->Prop) (hCα:∀ z,C (R.α z)↔C z) (hCσ:∀ z,C (R.σ z)↔C z) (x:{z // C z}):card {a:{z // C z} // SameOrbit ((R.j4 C hCα hCσ).σ*(R.j4 C hCα hCσ).α) a x}=card {z:D // SameOrbit (R.σ*R.α) z x.1}:=by
 have hinv:∀ u,C ((R.σ*R.α) u)↔C u:=fun u=>(hCσ (R.α u)).trans (hCα u)
 have hphi:=R.j8 C hCα hCσ
 refine cC (ofBijective
  (fun a=>⟨a.1.1,(jM (R.σ*R.α) C hinv a.1 x).mp (hphi▸a.2)⟩)
  ⟨fun⟨⟨_,_⟩,_⟩ ⟨⟨_,_⟩,_⟩ h=>sX (sX (Subtype.mk.inj h)),
   fun⟨z,hz⟩=>by
    have hCz:C z:=(kg hinv hz).mpr x.2
    exact ⟨⟨⟨z,hCz⟩,hphi.symm▸(jM (R.σ*R.α) C hinv ⟨z,hCz⟩ x).mpr hz⟩,rfl⟩⟩)
private lemma jU {A B:Type*} [DecidableEq A] [DecidableEq B] (f:A≃B) (a b x:A):f (swap a b x)=swap (f a) (f b) (f x):=by
 by_cases h1:x=a
 . subst h1;simp
 .
  by_cases h2:x=b
  . subst h2;simp
  . rw[sN h1 h2,sN (fun h=>h1 (f.injective h)) (fun h=>h2 (f.injective h))]
private lemma m3 {A:Type*} [DecidableEq A] {a b c d:A} (hac:a≠c) (had:a≠d) (hbc:b≠c) (hbd:b≠d) (x:A):swap a b (swap c d x)=swap c d (swap a b x):=by
 by_cases h1:x=a
 . subst h1;rw[sN hac had,sL,sN hbc hbd]
 .
  by_cases h2:x=b
  . subst h2;rw[sN hbc hbd,sR,sN hac had]
  .
   by_cases h3:x=c
   . subst h3;rw[sL,sN had.symm hbd.symm,sN hac.symm hbc.symm,sL]
   .
    by_cases h4:x=d
    . subst h4;rw[sR,sN hac.symm hbc.symm,sN had.symm hbd.symm,sR]
    . rw[sN h3 h4,sN h1 h2,sN h3 h4]
private lemma kw {D:Type*} [Finite D] [DecidableEq D] (ψ:Perm D) (P:D->Prop) (a b s:D) (hP:∀ y,P y↔y≠a/\y≠b) (hnot:¬ SameOrbit ψ a b) (hsa:ψ a=s) (hsP:P s):card {z:{d // P d} // SameOrbit (jk ψ P) z ⟨s,hsP⟩}+1=card {y // SameOrbit ψ y a}:=by
 rw[lh ψ P ⟨s,hsP⟩];have hso:SameOrbit ψ s a:=(sE ψ).symm (jj.mpr ⟨1,by simpa using hsa⟩)
 have heq1:card {y // P y/\SameOrbit ψ y s}=card {y // y≠a/\SameOrbit ψ y a} :=
  cC (subtypeEquivRight fun y=>by
   have hy:SameOrbit ψ y s↔SameOrbit ψ y a :=⟨fun h=>(sE _).trans h hso,fun h=>(sE _).trans h ((sE _).symm hso)⟩
   rw[hy,hP]
   exact ⟨fun⟨⟨h1,_⟩,h3⟩=>⟨h1,h3⟩,
      fun⟨h1,h3⟩=>⟨⟨h1,fun hyb=>hnot ((sE _).symm (hyb▸h3))⟩,h3⟩⟩)
 rw[heq1];exact kD (fun y=>SameOrbit ψ y a) a ((sE _).refl a)
private lemma lr {D:Type*} [Finite D] (π:Perm D) (x:D):π x=x↔minimalPeriod π x=1:=by
 constructor
 .
  intro h;have h1:Function.IsPeriodicPt π 1 x:=by simpa [Function.IsPeriodicPt,Function.IsFixedPt] using h
  have hle:=Nat.le_of_dvd Nat.one_pos h1.minimalPeriod_dvd;have hpos:=Function.minimalPeriod_pos_of_mem_periodicPts (kd π x);omega
 . intro h;have:=Function.iterate_minimalPeriod (f:=⇑π) (x:=x);rw[h] at this;simpa using this
private lemma m5 (m d:ℕ) (M:LabeledMap (m+2)) (hx:rootFaceDeg M=d) (hbr:SameOrbit (M.σ*M.α) (rootDart M) (M.α (rootDart M))):∃ a,jV m d a=⟨qM (mapIsoSetoid (m+2)) M,hx⟩:=by
 let R:=jJ M;let r:=rootDart M;let ar:=M.α r;have har_ne:ar≠r:=M.α_fpfree r;let P:Fin (2*(m+2))->Prop:=fun z=>z≠r/\z≠ar
 let R_T:=R.j3 r;have hcardT:card {d:Fin (2*(m+2)) // d≠r/\d≠R.α r}=2*(m+1):=l5 M
 have hT_ne:∃ z:Fin (2*(m+2)),P z:=by
  have hpos:0 < card {d:Fin (2*(m+2)) // d≠r/\d≠R.α r}:=by omega
  obtain ⟨⟨z,hz⟩⟩:=(card_pos_iff.mp hpos).1;exact ⟨z,hz⟩
 let ψ:Perm (Fin (2*(m+2))):=M.σ*M.α*swap r ar;have hdel_phi:R_T.σ*R_T.α=jk ψ (fun d=>d≠r/\d≠R.α r):=R.j9 r
 have a5:ψ r=M.σ r:=by simp[ψ,mul_apply,swap_apply_left,ar,M.α_invol]
 have a2:ψ ar=M.σ ar:=by simp[ψ,mul_apply,swap_apply_right,ar]
 have hV_rel:numOrbits R_T.σ +
   card {o:OrbitSet M.σ // ∀ z,qM (orbitSetoid M.σ) z=o->¬ P z} =
   numOrbits M.σ:=kb M.σ P
 have hF_rel:numOrbits (R_T.σ*R_T.α) +
   card {o:OrbitSet ψ // ∀ z,qM (orbitSetoid ψ) z=o->¬ P z} =
   numOrbits ψ:=by
  rw[hdel_phi];exact kb ψ P
 have hlost_eq:card {o:OrbitSet M.σ // ∀ z,qM (orbitSetoid M.σ) z=o->¬ P z} =
   card {o:OrbitSet ψ // ∀ z,qM (orbitSetoid ψ) z=o->¬ P z} :=
  R.jc r
 obtain ⟨hnotboth,hlost_card⟩:=R.jb M.connected r hT_ne;change card {o:OrbitSet M.σ // ∀ z,qM (orbitSetoid M.σ) z=o->¬ P z} = if M.σ r=r\/M.σ ar=ar then 1 else 0 at hlost_card
 have hdeg_card:card {z:Fin (2*(m+2)) // SameOrbit (M.σ*M.α) z r}=d:=by rw[<-hx];unfold rootFaceDeg;exact cC ⟨fun⟨z,hz⟩=>⟨z,qS hz⟩,fun⟨z,hz⟩=>⟨z,qE hz⟩,fun _=>rfl,fun _=>rfl⟩
 have hM_plan:=M.planar;obtain ⟨hq_not,_,_,hq_card,hq_num⟩:=ka (M.σ*M.α) har_ne.symm hbr;change ¬ SameOrbit ψ r ar at hq_not;change card {y // SameOrbit ψ y r}+card {y // SameOrbit ψ y ar} = card {y // SameOrbit (M.σ*M.α) y r} at hq_card;change numOrbits ψ=numOrbits (M.σ*M.α)+1 at hq_num
 by_cases a4:M.σ r=r
 .
  have a7:M.σ ar≠ar:=fun h=>hnotboth ⟨a4,h⟩
  have a8:M.σ ar≠r:=fun h=>har_ne (M.σ.injective (h.trans a4.symm))
  have a0:M.σ ar≠r/\M.σ ar≠R.α r:=⟨a8,a7⟩
  have hTconn:R_T.j2:=by by_contra hdisc;exact (R.j6 M.connected r hdisc).1.1 a4
  have hleaf:M.σ r=r\/M.σ ar=ar:=Or.inl a4;rw[iP hleaf] at hlost_card;rw[<-hlost_eq,hlost_card] at hF_rel;rw[hlost_card] at hV_rel;have hTplan:numOrbits R_T.σ+numOrbits (R_T.σ*R_T.α)=(m+1)+2:=by omega
  have c3:ψ r=r:=a5.trans a4;have hcard_r:card {y // SameOrbit ψ y r}=1:=kc ψ c3
  have hd2_card:card {z:{d // d≠r/\d≠R.α r} // SameOrbit (R_T.σ*R_T.α) z ⟨M.σ ar,a0⟩}+2=d:=by
   have h1:=kw ψ (fun d=>d≠r/\d≠R.α r) ar r (M.σ ar) (fun _=>and_comm) (fun h=>hq_not ((sE _).symm h)) a2 a0
   rw[<-hdel_phi] at h1;omega
  let x2:RootedMap (m+1):=jw R_T ⟨M.σ ar,a0⟩ (m+1) (by omega) hcardT hTconn hTplan
  have c1:jx (m+1) x2=d-2:=by change rootFaceDegQ x2=d-2;dsimp only[x2];rw[k6];change card {z:{d // d≠r/\d≠R.α r} // SameOrbit (R_T.σ*R_T.α) z ⟨M.σ ar,a0⟩}=d-2;omega
  have hd_ge2:2<=d:=by omega
  refine ⟨inl ⟨⟨0,by omega⟩,⟨0,by omega⟩,⟨(),rfl⟩,⟨x2,by simpa using c1⟩⟩,sX ?_⟩;obtain ⟨e₂,he20,he2α,he2σ⟩:=kr R_T ⟨M.σ ar,a0⟩ (m+1) (by omega) hcardT hTconn hTplan
  let f:(Bool⊕Fin 0⊕Fin (2*(m+1)))≃Fin (2*(m+2)) :=
   {
    toFun:=fun s=>match s with
    |inl false=>r
    |inl true=>ar
    |inr (inl a)=>Fin.elim0 a
    |inr (inr b)=>(e₂ b).1
    invFun:=fun z=>
     if h1:z=r then inl false
     else if h2:z=ar then inl true
     else inr (inr (e₂.symm ⟨z,h1,h2⟩))
    left_inv:=fun s=>by
     rcases s with (b|(a|b))
     .
      cases b
      . simp
      . simp[har_ne]
     . exact Fin.elim0 a
     . simp only[dif_neg (e₂ b).2.1,dif_neg (show (e₂ b).1≠ar from (e₂ b).2.2)];exact cA (inr∘inr) (e₂.symm_apply_apply b)
    right_inv:=fun z=>by
     by_cases h1:z=r
     . subst h1;simp
     .
      by_cases h2:z=ar
      . subst h2;simp[har_ne]
      .
       simp only[dif_neg h1,dif_neg h2]
       exact cA sV (e₂.apply_symm_apply ⟨z,h1,h2⟩) }
  have b1:=lo M.σ har_ne.symm a4 a0;dsimp only[jV];rw[<-kq M];refine kA _ _ _ _ (m+2) (by omega) _ _ _ _ _ _ f rfl ?_ ?_
  .
   intro s;rcases s with (b|(a|b))
   .
    cases b
    . rfl
    . exact (M.α_invol r).symm
   . exact Fin.elim0 a
   . exact cA sV (he2α b)
  .
   intro s;have h0neg:¬ 0 < (⟨0,by omega⟩:Fin (m+2)).val:=by simp
   have h1pos:0 < m+1-(⟨0,by omega⟩:Fin (m+2)).val:=by simp
   have hf_ext:f (jv (1:Perm Bool) (jm 0 ()).σ (jm (m+1-0) x2).σ s) =
     ju M.σ (fun z=>z≠r/\z≠ar) (f s):=by
    rcases s with (b|(a|b))
    . cases b <;> simp[f,ju,har_ne,jv]
    . exact Fin.elim0 a
    . simp only[f,coe_fn_mk,ju,dif_pos (show (e₂ b).1≠r/\(e₂ b).1≠ar from (e₂ b).2)];exact cA sV (he2σ b)
   change f ((jp ⟨0,by omega⟩ () x2).σ s)=M.σ (f s);rw[b1];dsimp only[jp];rw[mA,mA,dN h0neg,dP h1pos,oA,mA,jU,hf_ext];have hfa:f (inl true)=ar:=rfl;have hfb:f (inr (inr ⟨0,by omega⟩))=M.σ ar:=cA sV he20;rw[hfa,hfb]
 .
  by_cases a3:M.σ ar=ar
  .
   have a1:M.σ r≠ar:=fun h=>har_ne.symm (M.σ.injective (h.trans a3.symm))
   have a6:M.σ r≠r/\M.σ r≠R.α r:=⟨a4,a1⟩
   have hTconn:R_T.j2:=by by_contra hdisc;exact (R.j6 M.connected r hdisc).2.1.2 a3
   have hleaf:M.σ r=r\/M.σ ar=ar:=Or.inr a3;rw[iP hleaf] at hlost_card;rw[<-hlost_eq,hlost_card] at hF_rel;rw[hlost_card] at hV_rel;have hTplan:numOrbits R_T.σ+numOrbits (R_T.σ*R_T.α)=(m+1)+2:=by omega
   have b5:ψ ar=ar:=a2.trans a3;have hcard_ar:card {y // SameOrbit ψ y ar}=1:=kc ψ b5
   have hd1_card:card {z:{d // d≠r/\d≠R.α r} // SameOrbit (R_T.σ*R_T.α) z ⟨M.σ r,a6⟩}+2=d:=by
    have h1:=kw ψ (fun d=>d≠r/\d≠R.α r) r ar (M.σ r) (fun _=>Iff.rfl) hq_not a5 a6
    rw[<-hdel_phi] at h1;omega
   let x1:RootedMap (m+1):=jw R_T ⟨M.σ r,a6⟩ (m+1) (by omega) hcardT hTconn hTplan
   have c2:jx (m+1) x1=d-2:=by change rootFaceDegQ x1=d-2;dsimp only[x1];rw[k6];change card {z:{d // d≠r/\d≠R.α r} // SameOrbit (R_T.σ*R_T.α) z ⟨M.σ r,a6⟩}=d-2;omega
   have hd_ge2:2<=d:=by omega
   let b8:jo (m+1-(m+1)):=by rw[Nat.sub_self];exact ()
   have b4:jx (m+1-(m+1)) b8=d-2-(d-2):=by rw[kG (Nat.sub_self _) b8,Nat.sub_self]
   refine ⟨inl ⟨⟨m+1,by omega⟩,⟨d-2,by omega⟩,⟨x1,c2⟩,⟨b8,b4⟩⟩,sX ?_⟩;obtain ⟨e₁,he10,he1α,he1σ⟩:=kr R_T ⟨M.σ r,a6⟩ (m+1) (by omega) hcardT hTconn hTplan
   let f:(Bool⊕Fin (2*(m+1))⊕Fin (2*(m+1-(m+1))))≃Fin (2*(m+2)) :=
    {
     toFun:=fun s=>match s with
     |inl false=>r
     |inl true=>ar
     |inr (inl a)=>(e₁ a).1
     |inr (inr b)=>Fin.elim0 (b.cast (by omega))
     invFun:=fun z=>
      if h1:z=r then inl false
      else if h2:z=ar then inl true
      else inr (inl (e₁.symm ⟨z,h1,h2⟩))
     left_inv:=fun s=>by
      rcases s with (b|(a|b))
      .
       cases b
       . simp
       . simp[har_ne]
      . simp only[dif_neg (e₁ a).2.1,dif_neg (show (e₁ a).1≠ar from (e₁ a).2.2)];exact cA (inr∘inl) (e₁.symm_apply_apply a)
      . exact Fin.elim0 (b.cast (by omega))
     right_inv:=fun z=>by
      by_cases h1:z=r
      . subst h1;simp
      .
       by_cases h2:z=ar
       . subst h2;simp[har_ne]
       .
        simp only[dif_neg h1,dif_neg h2]
        exact cA sV (e₁.apply_symm_apply ⟨z,h1,h2⟩) }
   have b1:=lo M.σ har_ne a3 ⟨a1,a4⟩;dsimp only at b1;have hext_eq:∀ z,ju M.σ (fun w=>w≠ar/\w≠r) z=ju M.σ P z :=ld M.σ r ar
   dsimp only[jV];rw[<-kq M];refine kA _ _ _ _ (m+2) (by omega) _ _ _ _ _ _ f rfl ?_ ?_
   .
    intro s;rcases s with (b|(a|b))
    .
     cases b
     . rfl
     . exact (M.α_invol r).symm
    . exact cA sV (he1α a)
    . exact Fin.elim0 (b.cast (by omega))
   .
    intro s;have h1pos:0 < (⟨m+1,by omega⟩:Fin (m+2)).val:=by simp
    have h0neg:¬ 0 < m+1-(⟨m+1,by omega⟩:Fin (m+2)).val:=by simp
    have hf_ext:f (jv (1:Perm Bool) (jm (m+1) x1).σ (jm (m+1-(m+1)) b8).σ s) =
      ju M.σ (fun w=>w≠ar/\w≠r) (f s):=by
     rw[hext_eq];rcases s with (b|(a|b))
     . cases b <;> simp[f,P,ju,har_ne,jv]
     . simp only[f,coe_fn_mk,ju,dif_pos (show P (e₁ a).1 from (e₁ a).2)];exact cA sV (he1σ a)
     . exact Fin.elim0 (b.cast (by omega))
    change f ((jp ⟨m+1,by omega⟩ x1 b8).σ s)=M.σ (f s);rw[b1];dsimp only[jp];rw[mA,mA,dN h0neg,dP h1pos,oA,mA,jU,hf_ext];have hfa:f (inl false)=r:=rfl;have hfb:f (inr (inl ⟨0,by omega⟩))=M.σ r:=cA sV he10;rw[hfa,hfb]
  .
   have hno_leaf:¬ (M.σ r=r\/M.σ ar=ar):=fun h=>h.elim a4 a3
   rw[iN hno_leaf] at hlost_card;rw[<-hlost_eq,hlost_card] at hF_rel;rw[hlost_card] at hV_rel
   have hTdisc:¬ R_T.j2:=by intro hTc;have:Nonempty {d:Fin (2*(m+2)) // d≠r/\d≠R.α r}:=⟨⟨hT_ne.choose,hT_ne.choose_spec⟩⟩;have hle:=R_T.jd hTc;have hcardT':card {d:Fin (2*(m+2)) // d≠r/\d≠R.α r}=2*(m+1):=hcardT;rw[hcardT'] at hle;omega
   obtain ⟨hr,har,hC1α,hC1σ,hnotC₁,hcomp2,_⟩ :=R.j6 M.connected r hTdisc;set C1:{d:Fin (2*(m+2)) // d≠r/\d≠R.α r}->Prop:=fun z=>R_T.j0 z ⟨M.σ r,hr⟩
   have b3:∀ z,¬ C1 (R_T.α z)↔¬ C1 z:=fun z=>not_congr (hC1α z)
   have b2:∀ z,¬ C1 (R_T.σ z)↔¬ C1 z:=fun z=>not_congr (hC1σ z)
   set R1:=R_T.j4 C1 hC1α hC1σ;set R2:=R_T.j4 (fun z=>¬ C1 z) b3 b2
   have b0:R1.j2:=fun a b=>
    (R_T.ja C1 hC1α hC1σ a b).mpr (R_T.j1.trans a.2 (R_T.j1.symm b.2))
   have a9:R2.j2:=fun a b=>
    (R_T.ja (fun z=>¬ C1 z) b3 b2 a b).mpr (R_T.j1.trans ((hcomp2 a.1).mp a.2) (R_T.j1.symm ((hcomp2 b.1).mp b.2)))
   obtain ⟨k₁,hk₁⟩:=R1.j5;obtain ⟨k₂,hk₂⟩:=R2.j5
   have hpos1:0 < k₁:=by have:0 < card {z:{d // d≠r/\d≠R.α r} // C1 z} :=card_pos_iff.mpr ⟨⟨⟨⟨M.σ r,hr⟩,rR⟩⟩,inferInstance⟩;omega
   have hpos2:0 < k₂:=by have:0 < card {z:{d // d≠r/\d≠R.α r} // ¬ C1 z} :=card_pos_iff.mpr ⟨⟨⟨⟨M.σ ar,har⟩,hnotC₁⟩⟩,inferInstance⟩;omega
   have hcard12:card {z:{d // d≠r/\d≠R.α r} // C1 z} +
     card {z:{d // d≠r/\d≠R.α r} // ¬ C1 z}=2*(m+1):=by
    rw[<-hcardT,<-card_sum]
    classical
    exact cC
     {
      toFun:=fun s=>match s with|inl a=>a.1|inr b=>b.1
      invFun:=fun z=>if hz:C1 z then inl ⟨z,hz⟩ else inr ⟨z,hz⟩
      left_inv:=fun s=>by rcases s with ⟨z,hz⟩|⟨z,hz⟩ <;> simp[hz]
      right_inv:=fun z=>by by_cases hz:C1 z <;> simp[hz] }
   have hk12:k₁+k₂=m+1:=by omega
   have:Nonempty {z:{d // d≠r/\d≠R.α r} // C1 z}:=⟨⟨⟨M.σ r,hr⟩,rR⟩⟩;have:Nonempty {z:{d // d≠r/\d≠R.α r} // ¬ C1 z}:=⟨⟨⟨M.σ ar,har⟩,hnotC₁⟩⟩;have hle1:=R1.jd b0;have hle2:=R2.jd a9;rw[hk₁] at hle1;rw[hk₂] at hle2;have hV_part:numOrbits R_T.σ=numOrbits R1.σ+numOrbits R2.σ :=k4 R_T.σ C1 hC1σ
   have hF_part:numOrbits (R_T.σ*R_T.α) =
     numOrbits (R1.σ*R1.α)+numOrbits (R2.σ*R2.α):=by
    rw[R_T.j8 C1 hC1α hC1σ,R_T.j8 (fun z=>¬ C1 z) b3 b2]
    exact k4 (R_T.σ*R_T.α) C1 (fun z=>(hC1σ (R_T.α z)).trans (hC1α z))
   have hplan1:numOrbits R1.σ+numOrbits (R1.σ*R1.α)=k₁+2:=by omega
   have hplan2:numOrbits R2.σ+numOrbits (R2.σ*R2.α)=k₂+2:=by omega
   have hd1_eq:card {a:{z:{d // d≠r/\d≠R.α r} // C1 z} //
     SameOrbit (R1.σ*R1.α) a ⟨⟨M.σ r,hr⟩,rR⟩}+1 =
     card {y // SameOrbit ψ y r}:=by
    rw[lv R_T C1 hC1α hC1σ ⟨⟨M.σ r,hr⟩,rR⟩,hdel_phi];exact kw ψ (fun d=>d≠r/\d≠R.α r) r ar (M.σ r) (fun _=>Iff.rfl) hq_not a5 hr
   have hd2_eq:card {a:{z:{d // d≠r/\d≠R.α r} // ¬ C1 z} //
     SameOrbit (R2.σ*R2.α) a ⟨⟨M.σ ar,har⟩,hnotC₁⟩}+1 =
     card {y // SameOrbit ψ y ar}:=by
    rw[lv R_T (fun z=>¬ C1 z) b3 b2 ⟨⟨M.σ ar,har⟩,hnotC₁⟩,hdel_phi]
    exact kw ψ (fun d=>d≠r/\d≠R.α r) ar r (M.σ ar) (fun _=>and_comm) (fun h=>hq_not ((sE _).symm h)) a2 har
   have hk2_eq:m+1-k₁=k₂:=by omega
   have hk2':card {z:{d // d≠r/\d≠R.α r} // ¬ C1 z}=2*(m+1-k₁):=by rw[hk2_eq];exact hk₂
   have hplan2':numOrbits R2.σ+numOrbits (R2.σ*R2.α)=(m+1-k₁)+2:=by rw[hk2_eq];exact hplan2
   let x1:RootedMap k₁:=jw R1 ⟨⟨M.σ r,hr⟩,rR⟩ k₁ hpos1 hk₁ b0 hplan1;let x2:RootedMap (m+1-k₁):=jw R2 ⟨⟨M.σ ar,har⟩,hnotC₁⟩ (m+1-k₁) (by omega) hk2' a9 hplan2';set d1:=rootFaceDegQ x1;set d2:=rootFaceDegQ x2
   have hd1_val:d1+1=card {y // SameOrbit ψ y r}:=by dsimp only[d1,x1];rw[k6];exact hd1_eq
   have hd2_val:d2+1=card {y // SameOrbit ψ y ar}:=by dsimp only[d2,x2];rw[k6];exact hd2_eq
   have hd12:d1+d2+2=d:=by omega
   let c0:jo k₁:=kB hpos1 x1;let b9:jo (m+1-k₁):=kB (by omega) x2;have b7:jx k₁ c0=d1:=l7 hpos1 x1
   have b6:jx (m+1-k₁) b9=d-2-d1:=by rw[l7];omega
   refine ⟨inl ⟨⟨k₁,by omega⟩,⟨d1,by omega⟩,⟨c0,b7⟩,⟨b9,b6⟩⟩,sX ?_⟩;obtain ⟨e₁,he10,he1α,he1σ⟩:=kr R1 ⟨⟨M.σ r,hr⟩,rR⟩ k₁ hpos1 hk₁ b0 hplan1;obtain ⟨e₂,he20,he2α,he2σ⟩:=kr R2 ⟨⟨M.σ ar,har⟩,hnotC₁⟩ (m+1-k₁) (by omega) hk2' a9 hplan2';have hR1_eq:jm k₁ c0=jJ (out x1):=lc hpos1 x1;have hR2_eq:jm (m+1-k₁) b9=jJ (out x2):=lc (by omega) x2
   classical
   let f:(Bool⊕Fin (2*k₁)⊕Fin (2*(m+1-k₁)))≃Fin (2*(m+2)) :=
    {
     toFun:=fun s=>match s with
     |inl false=>r
     |inl true=>ar
     |inr (inl a)=>(e₁ a).1.1
     |inr (inr b)=>(e₂ b).1.1
     invFun:=fun z=>
      if h1:z=r then inl false
      else if h2:z=ar then inl true
      else if hC:C1 ⟨z,h1,h2⟩ then inr (inl (e₁.symm ⟨⟨z,h1,h2⟩,hC⟩))
      else inr (inr (e₂.symm ⟨⟨z,h1,h2⟩,hC⟩))
     left_inv:=fun s=>by
      rcases s with (b|(a|b))
      .
       cases b
       . simp
       . simp[har_ne]
      . simp only[dif_neg (e₁ a).1.2.1,dif_neg (show (e₁ a).1.1≠ar from (e₁ a).1.2.2),dif_pos (e₁ a).2];exact cA (inr∘inl) (e₁.symm_apply_apply a)
      . simp only[dif_neg (e₂ b).1.2.1,dif_neg (show (e₂ b).1.1≠ar from (e₂ b).1.2.2),dif_neg (e₂ b).2];exact cA (inr∘inr) (e₂.symm_apply_apply b)
     right_inv:=fun z=>by
      by_cases h1:z=r
      . subst h1;simp
      .
       by_cases h2:z=ar
       . subst h2;simp[har_ne]
       .
        by_cases hC:C1 ⟨z,h1,h2⟩
        . simp only[dif_neg h1,dif_neg h2,dif_pos hC];exact cA (fun w=>w.1.1) (e₁.apply_symm_apply ⟨⟨z,h1,h2⟩,hC⟩)
        .
         simp only[dif_neg h1,dif_neg h2,dif_neg hC]
         exact cA (fun w=>w.1.1) (e₂.apply_symm_apply ⟨⟨z,h1,h2⟩,hC⟩) }
   have b1:=lq M.σ har_ne.symm hr har;dsimp only at b1;dsimp only[jV];rw[<-kq M];refine kA _ _ _ _ (m+2) (by omega) _ _ _ _ _ _ f rfl ?_ ?_
   .
    intro s;rcases s with (b|(a|b))
    .
     cases b
     . rfl
     . exact (M.α_invol r).symm
    . rw[show (jp ⟨k₁,by omega⟩ c0 b9).α (inr (inl a)) = inr (inl ((jm k₁ c0).α a)) from rfl,hR1_eq];exact cA (fun z=>z.1.1) (he1α a)
    . rw[show (jp ⟨k₁,by omega⟩ c0 b9).α (inr (inr b)) = inr (inr ((jm (m+1-k₁) b9).α b)) from rfl,hR2_eq];exact cA (fun z=>z.1.1) (he2α b)
   .
    intro s;have c4:M.σ r≠M.σ ar:=fun h=>har_ne.symm (M.σ.injective h)
    have h1pos:0 < (⟨k₁,by omega⟩:Fin (m+2)).val:=hpos1;have h2pos:0 < m+1-(⟨k₁,by omega⟩:Fin (m+2)).val:=by dsimp;omega
    have hf_ext:f (jv (1:Perm Bool) (jm k₁ c0).σ (jm (m+1-k₁) b9).σ s) =
      ju M.σ (fun z=>z≠r/\z≠ar) (f s):=by
     rcases s with (b|(a|b))
     . cases b <;> simp[f,ju,har_ne,jv]
     . simp only[f,coe_fn_mk,ju,dif_pos (show (e₁ a).1.1≠r/\(e₁ a).1.1≠ar from (e₁ a).1.2)];rw[show (jv (1:Perm Bool) (jm k₁ c0).σ (jm (m+1-k₁) b9).σ) (inr (inl a)) = inr (inl ((jm k₁ c0).σ a)) from rfl,hR1_eq];exact cA (fun z=>z.1.1) (he1σ a)
     . simp only[f,coe_fn_mk,ju,dif_pos (show (e₂ b).1.1≠r/\(e₂ b).1.1≠ar from (e₂ b).1.2)];rw[show (jv (1:Perm Bool) (jm k₁ c0).σ (jm (m+1-k₁) b9).σ) (inr (inr b)) = inr (inr ((jm (m+1-k₁) b9).σ b)) from rfl,hR2_eq];exact cA (fun z=>z.1.1) (he2σ b)
    change f ((jp ⟨k₁,by omega⟩ c0 b9).σ s)=M.σ (f s);rw[b1];dsimp only[jp];rw[mA,mA,dP h2pos,dP h1pos,mA,mA,jU,jU,hf_ext];have hfa:f (inl false)=r:=rfl;have hfb:f (inl true)=ar:=rfl;have hfc:f (inr (inl ⟨0,by omega⟩))=M.σ r:=cA (fun z=>z.1.1) he10
    have hfd:f (inr (inr ⟨0,by omega⟩))=M.σ ar:=cA (fun z=>z.1.1) he20
    rw[hfa,hfb,hfc,hfd];exact m3 har_ne (show ar≠M.σ r from hr.2.symm) har.1 c4.symm _
private lemma lR {m d:ℕ} (M:LabeledMap (m+2)) (hx:rootFaceDeg M=d) (hbr:¬ SameOrbit (M.σ*M.α) (rootDart M) (M.α (rootDart M))) (hd2:2<=d) (hσrP:M.σ (rootDart M)≠rootDart M/\M.σ (rootDart M)≠(jJ M).α (rootDart M)) (hσarP:M.σ (M.α (rootDart M))≠rootDart M/\M.σ (M.α (rootDart M))≠(jJ M).α (rootDart M)):(((((jJ M).j3 (rootDart M)).σ*((jJ M).j3 (rootDart M)).α)^(d-1)) ⟨M.σ (M.α (rootDart M)),hσarP⟩).1=M.σ (rootDart M):=by
 let R:=jJ M;let r:=rootDart M;let ar:=M.α r;let R_T:=R.j3 r;let ψ:Perm (Fin (2*(m+2))):=M.σ*M.α*swap r ar;have hdel_phi:R_T.σ*R_T.α=jk ψ (fun z=>z≠r/\z≠R.α r):=R.j9 r
 have a1:ψ r=M.σ r:=by simp[ψ,mul_apply,swap_apply_left,ar,M.α_invol]
 set φ:=M.σ*M.α
 have hd_per:minimalPeriod φ r=d:=by rw[<-jZ M];exact hx
 have a0:∀ j,1<=j->j < d->(φ^j) r≠r/\(φ^j) r≠R.α r:=fun j hj1 hjd=>by
  refine ⟨fun h=>?_,fun h=>hbr (jj.mpr ⟨j,h⟩)⟩
  have:=fM (hd_per.symm▸hjd) (show 0 < minimalPeriod φ r by omega) (by simpa [jD] using h);omega
 let r0:{z:Fin (2*(m+2)) // z≠r/\z≠R.α r}:=⟨M.σ ar,hσarP⟩
 have hstep_j:∀ j,j<=d-2->(((R_T.σ*R_T.α)^j) r0).1=(φ^(j+1)) r:=fun j hj=>by
  induction j with
 |zero=>rw[pow_zero,oA,zero_add,pow_one];rfl
 |succ j ih=>
   have hprev:=ih (by omega);rw[pS,mA,cA (fun g=>(g (((R_T.σ*R_T.α)^j) r0)).1) hdel_phi]
   have hnextP:=a0 (j+2) (by omega) (by omega)
   have a2:ψ (((R_T.σ*R_T.α)^j) r0).1=(φ^(j+2)) r:=by rw[hprev];have hcurP:=a0 (j+1) (by omega) (by omega);have hsw:swap r ar ((φ^(j+1)) r)=(φ^(j+1)) r :=sN hcurP.1 hcurP.2;simp only[ψ,mul_apply];rw[hsw];change φ ((φ^(j+1)) r)=(φ^(j+2)) r;rw[<-mA,<-pS]
   exact cA sV (jy ψ (fun z=>z≠r/\z≠R.α r)
    (((R_T.σ*R_T.α)^j) r0) ⟨(φ^(j+2)) r,hnextP⟩ 1 (by omega)
    (by simpa using a2) (fun _ _ _=>by omega))
 have hd_sub:d-1=(d-2)+1:=by omega
 change (((R_T.σ*R_T.α)^(d-1)) r0).1=M.σ r;rw[hd_sub,pS,mA,cA (fun g=>(g (((R_T.σ*R_T.α)^(d-2)) r0)).1) hdel_phi]
 have hprev:(((R_T.σ*R_T.α)^(d-2)) r0).1=(φ^(d-1)) r:=by rw[hstep_j (d-2) (le_refl _),<-hd_sub]
 have a2:ψ (((R_T.σ*R_T.α)^(d-2)) r0).1=r:=by rw[hprev];have hcurP:=a0 (d-1) (by omega) (by omega);have hsw:swap r ar ((φ^(d-1)) r)=(φ^(d-1)) r :=sN hcurP.1 hcurP.2;simp only[ψ,mul_apply];rw[hsw];change φ ((φ^(d-1)) r)=r;rw[<-mA,<-pS,show d-1+1=d by omega,jD,<-hd_per,Function.iterate_minimalPeriod]
 have a3:(ψ^2) (((R_T.σ*R_T.α)^(d-2)) r0).1=M.σ r:=by rw[pow_two,mA,a2];exact a1
 exact cA sV (jy ψ (fun z=>z≠r/\z≠R.α r)
  (((R_T.σ*R_T.α)^(d-2)) r0) ⟨M.σ r,hσrP⟩ 2 (by omega) a3 (fun j hj0 hj2=>by
   have:j=1:=by omega
   subst this;simp[a2]))
private lemma m6 (m d:ℕ) (M:LabeledMap (m+2)) (hx:rootFaceDeg M=d) (hbr:¬ SameOrbit (M.σ*M.α) (rootDart M) (M.α (rootDart M))):∃ a,jV m d a=⟨qM (mapIsoSetoid (m+2)) M,hx⟩:=by
 let R:=jJ M;let r:=rootDart M;let ar:=M.α r;have har_ne:ar≠r:=M.α_fpfree r;let P:Fin (2*(m+2))->Prop:=fun z=>z≠r/\z≠ar
 let R_T:=R.j3 r;have hcardT:card {d:Fin (2*(m+2)) // d≠r/\d≠R.α r}=2*(m+1):=l5 M
 have hT_ne:∃ z:Fin (2*(m+2)),P z:=by
  have hpos:0 < card {d:Fin (2*(m+2)) // d≠r/\d≠R.α r}:=by omega
  obtain ⟨⟨z,hz⟩⟩:=(card_pos_iff.mp hpos).1;exact ⟨z,hz⟩
 let ψ:Perm (Fin (2*(m+2))):=M.σ*M.α*swap r ar;have hdel_phi:R_T.σ*R_T.α=jk ψ (fun d=>d≠r/\d≠R.α r):=R.j9 r
 have b4:ψ r=M.σ r:=by simp[ψ,mul_apply,swap_apply_left,ar,M.α_invol]
 have b3:ψ ar=M.σ ar:=by simp[ψ,mul_apply,swap_apply_right,ar]
 have hV_rel:numOrbits R_T.σ +
   card {o:OrbitSet M.σ // ∀ z,qM (orbitSetoid M.σ) z=o->¬ P z} =
   numOrbits M.σ:=kb M.σ P
 have hF_rel:numOrbits (R_T.σ*R_T.α) +
   card {o:OrbitSet ψ // ∀ z,qM (orbitSetoid ψ) z=o->¬ P z} =
   numOrbits ψ:=by
  rw[hdel_phi];exact kb ψ P
 have hlost_eq:card {o:OrbitSet M.σ // ∀ z,qM (orbitSetoid M.σ) z=o->¬ P z} =
   card {o:OrbitSet ψ // ∀ z,qM (orbitSetoid ψ) z=o->¬ P z} :=
  R.jc r
 obtain ⟨_,hlost_card⟩:=R.jb M.connected r hT_ne;change card {o:OrbitSet M.σ // ∀ z,qM (orbitSetoid M.σ) z=o->¬ P z} = if M.σ r=r\/M.σ ar=ar then 1 else 0 at hlost_card
 have hdeg_card:card {z:Fin (2*(m+2)) // SameOrbit (M.σ*M.α) z r}=d:=by rw[<-hx];unfold rootFaceDeg;exact cC ⟨fun⟨z,hz⟩=>⟨z,qS hz⟩,fun⟨z,hz⟩=>⟨z,qE hz⟩,fun _=>rfl,fun _=>rfl⟩
 have hM_plan:=M.planar
 have a2:M.σ r≠r:=fun h=>
  hbr ((sE _).symm (jj.mpr ⟨1,by
   rw[pow_one,mA,M.α_invol];exact h⟩))
 have a0:M.σ ar≠ar:=fun h=>
  hbr (jj.mpr ⟨1,by rw[pow_one,mA];exact h⟩)
 have hno_leaf:¬ (M.σ r=r\/M.σ ar=ar):=fun h=>h.elim a2 a0
 have hTconn:R_T.j2:=by by_contra hdisc;exact hbr (R.j6 M.connected r hdisc).2.2.2.2.2.2
 obtain ⟨hq_so,_,hq_card,hq_num⟩:=kk (M.σ*M.α) hbr;change SameOrbit ψ r ar at hq_so;change card {y // SameOrbit ψ y r} = card {y // SameOrbit (M.σ*M.α) y r}+card {y // SameOrbit (M.σ*M.α) y ar} at hq_card;change numOrbits ψ+1=numOrbits (M.σ*M.α) at hq_num;rw[iN hno_leaf] at hlost_card;rw[<-hlost_eq,hlost_card] at hF_rel;rw[hlost_card] at hV_rel;have hTplan:numOrbits R_T.σ+numOrbits (R_T.σ*R_T.α)=(m+1)+2:=by omega
 have hnot2cyc:¬ (M.σ r=ar/\M.σ ar=r):=by
  rintro ⟨h1,h2⟩
  have b5:∀ z,¬ P (M.σ z)↔¬ P z:=fun z=>by
   simp only[P,not_and_or,not_ne_iff]
   exact ⟨fun h=>h.elim (fun hz=>Or.inr (M.σ.injective (hz.trans h2.symm)))
          (fun hz=>Or.inl (M.σ.injective (hz.trans h1.symm))),
        fun h=>h.elim (fun hz=>Or.inr (hz▸h1)) (fun hz=>Or.inl (hz▸h2))⟩
  have b6:∀ z,¬ P (M.α z)↔¬ P z:=fun z=>by
   simp only[P,not_and_or,not_ne_iff]
   exact ⟨fun h=>h.elim (fun hz=>Or.inr (by rw[<-M.α_invol z,hz]))
          (fun hz=>Or.inl (M.α.injective hz)),
        fun h=>h.elim (fun hz=>Or.inr (hz▸rfl)) (fun hz=>Or.inl (hz▸M.α_invol r))⟩
  exact (R.j7 M.connected (fun z=>¬ P z) b6 b5 (x:=r) (y:=hT_ne.choose)).mp (by simp[P]) hT_ne.choose_spec
 let r':{d:Fin (2*(m+2)) // d≠r/\d≠R.α r} :=
  if h:M.σ ar≠r then ⟨M.σ ar,h,a0⟩
  else ⟨M.σ r,a2,fun h2=>hnot2cyc ⟨h2,not_ne_iff.mp h⟩⟩
 have b2:SameOrbit ψ r'.1 r:=by
  by_cases h:M.σ ar≠r
  .
   simp only[r',dif_pos h]
   exact (sE _).trans
    ((sE _).symm (jj.mpr ⟨1,by simpa using b3⟩))
    ((sE _).symm hq_so)
  . simp only[r',dif_neg h];exact (sE _).symm (jj.mpr ⟨1,by simpa using b4⟩)
 let x':RootedMap (m+1):=jw R_T r' (m+1) (by omega) hcardT hTconn hTplan;set D:=rootFaceDegQ x'
 have hD_eq:D+2=d+card {y // SameOrbit (M.σ*M.α) y ar}:=by
  have hD1:D=card {y // (y≠r/\y≠R.α r)/\SameOrbit ψ y r'.1}:=by dsimp only[D,x'];rw[k6,hdel_phi,lh ψ (fun d=>d≠r/\d≠R.α r) r']
  have hD2:card {y // (y≠r/\y≠R.α r)/\SameOrbit ψ y r'.1} =
    card {y // (y≠r/\y≠R.α r)/\SameOrbit ψ y r} :=
   cC (subtypeEquivRight fun y=>and_congr_right fun _=>
    ⟨fun h=>(sE _).trans h b2,
     fun h=>(sE _).trans h ((sE _).symm b2)⟩)
  have hrem1:=kD (fun y=>SameOrbit ψ y r) r ((sE _).refl r)
  have hrem2:=kD (fun y=>y≠r/\SameOrbit ψ y r) ar ⟨har_ne,(sE _).symm hq_so⟩
  have hPeq:card {y // y≠ar/\y≠r/\SameOrbit ψ y r} =
    card {y // (y≠r/\y≠R.α r)/\SameOrbit ψ y r} :=
   cC (subtypeEquivRight fun y=>⟨fun⟨h1,h2,h3⟩=>⟨⟨h2,h1⟩,h3⟩,fun⟨⟨h1,h2⟩,h3⟩=>⟨h2,h1,h3⟩⟩)
  omega
 have har_pos:1<=card {y // SameOrbit (M.σ*M.α) y ar} :=card_pos_iff.mpr ⟨⟨⟨ar,(sE _).refl ar⟩⟩,inferInstance⟩;have hd_pos:1<=d:=by rw[<-hx];exact m0 M
 have hd_le:d-1<=D:=by omega
 refine ⟨inr ⟨x',hd_pos,hd_le⟩,sX ?_⟩;obtain ⟨e',he'0,he'α,he'σ⟩:=kr R_T r' (m+1) (by omega) hcardT hTconn hTplan;let M':=out x';have hdegM':rootFaceDeg M'=D:=ko x'
 let f:(Bool⊕Fin (2*(m+1)))≃Fin (2*(m+2)) :=
  {
   toFun:=fun s=>match s with
   |inl false=>r
   |inl true=>ar
   |inr a=>(e' a).1
   invFun:=fun z=>
    if h1:z=r then inl false
    else if h2:z=ar then inl true
    else inr (e'.symm ⟨z,h1,h2⟩)
   left_inv:=fun s=>by
    rcases s with b|a
    .
      cases b
      . simp
      . simp[har_ne]
    . simp only[dif_neg (e' a).2.1,dif_neg (show (e' a).1≠ar from (e' a).2.2)];exact cA inr (e'.symm_apply_apply a)
   right_inv:=fun z=>by
    by_cases h1:z=r
    . subst h1;simp
    .
      by_cases h2:z=ar
      . subst h2;simp[har_ne]
      .
       simp only[dif_neg h1,dif_neg h2]
       exact cA sV (e'.apply_symm_apply ⟨z,h1,h2⟩) }
 dsimp only[jV];rw[<-kq M];refine kA _ _ _ _ (m+2) (by omega) _ _ _ _ _ _ f rfl ?_ ?_
 .
  intro s;rcases s with b|a
  .
   cases b
   . rfl
   . exact (M.α_invol r).symm
  . exact cA sV (he'α a)
 .
  have a8:(M.σ*M.α) r=r↔d=1:=by rw[<-hx,jZ];exact lr (M.σ*M.α) r
  have a7:(M.σ*M.α) ar=ar↔d=D+1:=by
   have hiff:(M.σ*M.α) ar=ar↔card {y // SameOrbit (M.σ*M.α) y ar}=1:=by rw[ky];exact lr (M.σ*M.α) ar
   rw[hiff];omega
  have hf_ext:∀ s,f (sumCongr (1:Perm Bool) M'.σ s) =
    ju M.σ (fun z=>z≠r/\z≠ar) (f s):=fun s=>by
   rcases s with b|a
   . cases b <;> simp[f,ju,har_ne]
   . simp only[f,coe_fn_mk,Equiv.sumCongr_apply,Sum.map_inr,ju,dif_pos (show (e' a).1≠r/\(e' a).1≠ar from (e' a).2)];exact cA sV (he'σ a)
  have hfa:f (inl false)=r:=rfl;have hfb:f (inl true)=ar:=rfl
  by_cases hd1:d=1
  .
   have a3:M.σ ar=r:=a8.mpr hd1;have a9:P (M.σ r):=⟨a2,fun h=>hnot2cyc ⟨h,a3⟩⟩
   have a4:r'=⟨M.σ r,a9⟩:=by simp[r',a3]
   have b0:=lp M.σ har_ne.symm a3 a9;dsimp only at b0;have hfc:f (inr (rootDart M'))=M.σ r :=(cA sV he'0).trans (cA sV a4);intro s;change f ((jr M' d*sumCongr (1:Perm Bool) M'.σ) s)=M.σ (f s);rw[b0];unfold jr;rw[iP hd1];rw[mA,mA,mA,mA,jU,jU,hf_ext,hfa,hfb,hfc]
  .
   by_cases hd_top:d=D+1
   .
    have a5:M.σ r=ar:=by have:=a7.mpr hd_top;simpa [mA,ar,M.α_invol] using this
    have a1:P (M.σ ar):=⟨fun h=>hnot2cyc ⟨a5,h⟩,a0⟩
    have a4:r'=⟨M.σ ar,a1⟩:=by simp[r',a1.1]
    have b0:=lp M.σ har_ne a5 ⟨a1.2,a1.1⟩;dsimp only at b0;have hext_eq:∀ z,ju M.σ (fun w=>w≠ar/\w≠r) z=ju M.σ P z :=ld M.σ r ar
    have hfc:f (inr (rootDart M'))=M.σ ar :=(cA sV he'0).trans (cA sV a4);intro s;change f ((jr M' d*sumCongr (1:Perm Bool) M'.σ) s)=M.σ (f s);rw[b0];unfold jr;rw[iN hd1,iP (hdegM'.symm▸hd_top)];rw[mA,mA,mA,mA,jU,jU,hf_ext,hext_eq,hfa,hfb,hfc]
   .
    have a6:M.σ ar≠r:=fun h=>hd1 (a8.mp h)
    have b1:M.σ r≠ar:=fun h=>hd_top (a7.mp (by
      simp[mul_apply,ar,M.α_invol,h]))
    have a9:P (M.σ r):=⟨a2,b1⟩;have a1:M.σ ar≠r/\M.σ ar≠R.α r:=⟨a6,a0⟩;have a4:r'=⟨M.σ ar,a1⟩:=by simp[r',a6]
    have hw_eq:(e' (((M'.σ*M'.α)^(d-1)) (rootDart M'))).1=M.σ r:=by
      have b7:∀ a,e' ((M'.σ*M'.α) a)=(R_T.σ*R_T.α) (e' a):=fun a=>by
       rw[mA,mA,he'σ,he'α]
      have hpow_e:∀ n:ℕ,e' (((M'.σ*M'.α)^n) (rootDart M')) =
         ((R_T.σ*R_T.α)^n) r':=fun n=>by
       induction n with
      |zero=>exact he'0
      |succ n ih=>
         rw[pS,mA,b7,ih,<-mA,<-pS]
      rw[hpow_e (d-1),a4];exact lR M hx hbr (by omega) a9 a1
    have b0:=lq M.σ har_ne.symm a9 a1;dsimp only at b0;have hfc:f (inr (((M'.σ*M'.α)^(d-1)) (rootDart M')))=M.σ r:=hw_eq;have hfd:f (inr (rootDart M'))=M.σ ar :=(cA sV he'0).trans (cA sV a4);intro s;change f ((jr M' d*sumCongr (1:Perm Bool) M'.σ) s)=M.σ (f s);rw[b0];unfold jr;rw[iN hd1,iN (hdegM'.symm▸hd_top)];rw[mA,mA,mA,mA,jU,jU,hf_ext,hfa,hfb,hfc,hfd]
private lemma m7 (m d:ℕ):Function.Surjective (jV m d):=by
 rintro ⟨x,hx⟩
 induction x using qI with|_ M=>
 by_cases hbr:SameOrbit (M.σ*M.α) (rootDart M) (M.α (rootDart M))
 . exact m5 m d M hx hbr
 . exact m6 m d M hx hbr
private lemma lL (k:ℕ):Finite (jo k):=by
 cases k with
|zero=>exact Finite.of_fintype Unit
|succ k=>exact kI (k+1)
private lemma lP (m d:ℕ):mapCountDeg (m+1) d=(if 2<=d then ∑ i∈range (m+1),∑ d1∈range (d-1),mapCountDeg i d1*mapCountDeg (m-i) (d-2-d1) else 0)+(if 1<=d then ∑ D∈Finset.Ico (d-1) (2*m+1),mapCountDeg m D else 0):=by
 cases m with
|zero=>
  rw[lO d]
  by_cases hd0:d=0
  . subst hd0;simp
  .
   by_cases hd1:d=1
   . subst hd1;simp[mapCountDeg]
   .
     by_cases hd2:d=2
     . subst hd2;simp[mapCountDeg]
     .
      have hge3:3<=d:=by omega
      have hbr0:∑ d1∈range (d-1),mapCountDeg 0 d1*mapCountDeg 0 (d-2-d1)=0:=by
       refine sum_eq_zero fun d1 _=>?_
       by_cases h0:d1=0
       . subst h0;simp[mapCountDeg];omega
       . simp[mapCountDeg,h0]
      have hIco:Finset.Ico (d-1) 1=∅:=Finset.Ico_eq_empty (by omega);simp[hd1,hd2,show 2<=d by omega,show 1<=d by omega,hbr0,hIco]
|succ m=>
  have:Finite (RootedMap (m+1)):=kI (m+1);have:∀ k,Finite (jo k):=lL;have hbij:Function.Bijective (jV m d) :=⟨m4 m d,m7 m d⟩
  have hcard:mapCountDeg (m+2) d=card (kT m d)+card (ks m d):=by rw[<-card_sum];exact (cC (ofBijective (jV m d) hbij)).symm
  rw[hcard];congr 1
  .
   rw[Nat.card_sigma,Fin.sum_univ_eq_sum_range (fun i=>
     card (Σ d1:Fin (d-1),
      {x1:jo i // jx i x1=d1.val} ×
      {x2:jo (m+1-i) // jx (m+1-i) x2=d-2-d1.val}))]
   by_cases hd2:2<=d
   .
     rw[iP hd2];refine sum_congr rfl fun i _=>?_
     rw[Nat.card_sigma,Fin.sum_univ_eq_sum_range (fun d1=>
      card ({x1:jo i // jx i x1=d1} ×
       {x2:jo (m+1-i) // jx (m+1-i) x2=d-2-d1}))]
     refine sum_congr rfl fun d1 _=>?_
     rw[Nat.card_prod,lj,lj]
   .
     rw[iN hd2];have hd10:d-1=0:=by omega
     refine sum_eq_zero fun i _=>?_
     rw[Nat.card_sigma,Fin.sum_univ_eq_sum_range (fun d1=>
      card ({x1:jo i // jx i x1=d1} ×
       {x2:jo (m+1-i) // jx (m+1-i) x2=d-2-d1})),
      hd10,Finset.range_zero,Finset.sum_empty]
  .
   by_cases hd1:1<=d
   .
     rw[iP hd1]
     have hnb:card (ks m d) =
       card (Σ D:Finset.Ico (d-1) (2*(m+1)+1),
        {x':RootedMap (m+1) // rootFaceDegQ x'=D.1}):=by
      refine cC
       {
        toFun:=fun⟨x',_,hle⟩=>⟨⟨rootFaceDegQ x',Finset.mem_Ico.mpr ⟨hle,by
         induction x' using qI with|_ M'=>
         exact Nat.lt_succ_of_le (kR M')⟩⟩,⟨x',rfl⟩⟩
        invFun:=fun⟨D,⟨x',hx'⟩⟩=>⟨x',hd1,by rw[hx'];exact (Finset.mem_Ico.mp D.2).1⟩
        left_inv:=fun⟨_,_,_⟩=>rfl
        right_inv:=fun⟨D,⟨x',hx'⟩⟩=>by ext;exact hx';simp }
     rw[hnb,Nat.card_sigma,Finset.sum_coe_sort (Finset.Ico (d-1) (2*(m+1)+1)) (fun D=>card {x':RootedMap (m+1) // rootFaceDegQ x'=D})]
     rfl
   .
     rw[iN hd1];have:IsEmpty (ks m d):=⟨fun⟨_,h1,_⟩=>hd1 h1⟩
     exact Nat.card_eq_zero.mpr (Or.inl this)
private lemma jG {R:Type*} [Semiring R] (f g:PowerSeries R) (n:ℕ):PowerSeries.coeff n (f*g)=∑ i∈range (n+1),PowerSeries.coeff i f*PowerSeries.coeff (n-i) g:=by
 rw[PowerSeries.coeff_mul];exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>PowerSeries.coeff i f*PowerSeries.coeff j g) n
private lemma jF {R:Type*} [Semiring R] (c:R) (f:PowerSeries R) (n:ℕ):PowerSeries.coeff n (PowerSeries.C c*f)=c*PowerSeries.coeff n f:=by
 rw[jG,sum_eq_single 0]
 . simp
 . intro k _ hk;simp[coeff_C,hk]
 . intro h;exact absurd (mem_range.mpr (Nat.zero_lt_succ n)) h
private lemma kQ {R:Type*} [CommSemiring R] (f:PowerSeries R) (c:R) (n:ℕ):PowerSeries.coeff n (f*PowerSeries.C c)=PowerSeries.coeff n f*c:=by
 rw[mul_comm,jF,mul_comm]
private lemma kP {R:Type*} [Semiring R] (f:PowerSeries R):PowerSeries.coeff 0 (PowerSeries.X*f)=0:=by
 rw[jG];simp
private lemma kn {R:Type*} [Semiring R] (f:PowerSeries R) (m:ℕ):PowerSeries.coeff (m+1) (PowerSeries.X*f)=PowerSeries.coeff m f:=by
 rw[jG,sum_eq_single 1]
 . simp
 . intro k _ hk;rw[coeff_X,iN hk,zero_mul]
 . intro h;exact absurd (mem_range.mpr (by omega)) h
private lemma ls {R:Type*} [Semiring R] (f g:PowerSeries R):PowerSeries.coeff 0 (f*g)=PowerSeries.coeff 0 f*PowerSeries.coeff 0 g:=by
 rw[jG];simp
private lemma k5 {R:Type*} [CommRing R] (k:ℕ) [k.AtLeastTwo] (f:PowerSeries R) (n:ℕ):PowerSeries.coeff n ((OfNat.ofNat k:PowerSeries R)*f)=OfNat.ofNat k*PowerSeries.coeff n f:=by
 rw[show (OfNat.ofNat k:PowerSeries R)=PowerSeries.C (OfNat.ofNat k) from (map_ofNat (PowerSeries.C:R →+* PowerSeries R) k).symm,jF]
private noncomputable def jE (m:ℕ):Polynomial ℚ :=
 ∑ d∈range (2*m+1),Polynomial.C (mapCountDeg m d:ℚ)*Polynomial.X^d
private lemma lB (m d:ℕ):(jE m).coeff d=(mapCountDeg m d:ℚ):=by
 unfold jE;rw[finsetSum_coeff];simp_rw[coeff_C_mul_X_pow]
 by_cases hd:d < 2*m+1
 .
  rw[sum_eq_single d]
  . simp
  . intro b _ hb;simp[hb.symm]
  . intro h;exact absurd (mem_range.mpr hd) h
 .
  rw[sum_eq_zero]
  . exact (Nat.cast_eq_zero.mpr (kL m d (by omega))).symm
  . intro b hb;rw[mem_range] at hb;simp[show d≠b by omega]
private lemma lC (m:ℕ):(jE m).eval 1=(mapCount m:ℚ):=by
 unfold jE;rw[eval_finsetSum];simp_rw[Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,one_pow,mul_one];rw[lk,Nat.cast_sum]
private lemma lD:jE 0=1:=by
 unfold jE;simp[mapCountDeg]
private noncomputable def ji:PowerSeries (Polynomial ℚ):=PowerSeries.C Polynomial.X
private noncomputable def jK:PowerSeries (Polynomial ℚ):=PowerSeries.mk jE
private noncomputable def k3:PowerSeries ℚ:=PowerSeries.mk (fun n=>(mapCount n:ℚ))
private lemma kW:PowerSeries.map (evalRingHom 1) jK=k3:=by
 apply PowerSeries.ext;intro n;rw[coeff_map,jK,k3,coeff_mk,coeff_mk];exact lC n
private lemma lY (D:ℕ):∑ d∈Finset.Icc 1 (D+1),(Polynomial.X-1:Polynomial ℚ)*Polynomial.X^d=Polynomial.X^(D+2)-Polynomial.X:=by
 induction D with
|zero=>simp;ring
|succ D ih=>rw[Finset.sum_Icc_succ_top (by omega),ih];ring
private lemma lF:(ji-1)*jK=(ji-1)+PowerSeries.X*ji^2*(ji-1)*jK^2+PowerSeries.X*ji^2*jK-PowerSeries.X*ji*PowerSeries.map Polynomial.C k3:=by
 have hYsub:ji-1=PowerSeries.C (Polynomial.X-1:Polynomial ℚ):=by simp[ji,map_sub,map_one]
 have hYsq:ji^2=PowerSeries.C (Polynomial.X^2:Polynomial ℚ):=by simp[ji,map_pow]
 apply PowerSeries.ext;intro n
 cases n with
|zero=>
  rw[map_sub,map_add,map_add,hYsub,jF,coeff_C,iP rfl];simp only[mul_assoc,kP,sub_zero,add_zero];rw[jK,coeff_mk,lD,mul_one]
|succ m=>
  rw[map_sub,map_add,map_add,hYsub,jF,coeff_C,iN (Nat.succ_ne_zero m),zero_add];simp only[mul_assoc,kn]
  rw[hYsq,ji,jF,jF,jF,jF,
   show jK^2=jK*jK from sq jK,jG,
   jK,coeff_mk,coeff_mk,coeff_map,k3,coeff_mk]
  simp only[coeff_mk]
  let B_poly:Polynomial ℚ :=
   ∑ d∈range (2*(m+1)+1),
    Polynomial.C (if 2<=d then
     ∑ i∈range (m+1),∑ d1∈range (d-1),(mapCountDeg i d1:ℚ)*(mapCountDeg (m-i) (d-2-d1):ℚ)
    else 0)*Polynomial.X^d
  let NB_poly:Polynomial ℚ :=
   ∑ d∈range (2*(m+1)+1),
    Polynomial.C (if 1<=d then
     ∑ D∈Finset.Ico (d-1) (2*m+1),(mapCountDeg m D:ℚ)
    else 0)*Polynomial.X^d
  have hsplit:jE (m+1)=B_poly+NB_poly:=by
   unfold jE;dsimp only[B_poly,NB_poly];rw[<-Finset.sum_add_distrib];refine sum_congr rfl fun d _=>?_
   rw[<-add_mul,<-map_add,lP m d,Nat.cast_add];congr 1;apply cA Polynomial.C;congr 1
   . split_ifs <;> simp[Nat.cast_sum,Nat.cast_mul]
   . split_ifs <;> simp[Nat.cast_sum]
  have hB_eq:B_poly=Polynomial.X^2*∑ i∈range (m+1),jE i*jE (m-i):=by
   apply Polynomial.ext;intro d;dsimp only[B_poly];rw[finsetSum_coeff,coeff_X_pow_mul'];simp_rw[coeff_C_mul_X_pow]
   by_cases hd2:2<=d
   .
    rw[iP hd2,finsetSum_coeff]
    have hpmul:∀ i,(jE i*jE (m-i)).coeff (d-2) =
      ∑ d1∈range (d-2+1),(mapCountDeg i d1:ℚ)*(mapCountDeg (m-i) (d-2-d1):ℚ):=by
     intro i;rw[Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b=>(jE i).coeff a*(jE (m-i)).coeff b)]
     simp_rw[lB]
    simp_rw[hpmul]
    by_cases hd_le:d < 2*(m+1)+1
    .
     rw[sum_eq_single d]
     . simp[hd2,show d-2+1=d-1 by omega]
     . intro b _ hb;simp[hb.symm]
     . intro h;exact absurd (mem_range.mpr hd_le) h
    .
     rw[sum_eq_zero]
     .
      symm
      refine sum_eq_zero fun i hi=>sum_eq_zero fun d1 hd₁=>?_
      rw[mem_range] at hi hd₁
      by_cases h1:2*i < d1
      . rw[kL i d1 h1];simp
      . rw[kL (m-i) (d-2-d1) (by omega)];simp
     . intro b hb;rw[mem_range] at hb;simp[show d≠b by omega]
   .
    rw[iN hd2];refine sum_eq_zero fun b _=>?_
    split_ifs with h1 h2
    . omega
    . rfl
    . rfl
  have hNB_eq:(Polynomial.X-1:Polynomial ℚ)*NB_poly =
    Polynomial.X^2*jE m-Polynomial.X*Polynomial.C (mapCount m:ℚ):=by
   dsimp only[NB_poly];rw[mul_sum]
   have h1:∀ d∈range (2*(m+1)+1),
     (Polynomial.X-1:Polynomial ℚ) * (Polynomial.C (if 1<=d then ∑ D∈Finset.Ico (d-1) (2*m+1),(mapCountDeg m D:ℚ) else 0) * Polynomial.X^d) =
     ∑ D∈range (2*m+1),
      if 1<=d/\d-1<=D then Polynomial.C (mapCountDeg m D:ℚ)*((Polynomial.X-1)*Polynomial.X^d)
      else 0:=fun d _=>by
    by_cases hd1:1<=d
    .
     rw[iP hd1,map_sum,sum_mul,mul_sum,<-Finset.sum_filter]
     have hfilt:(range (2*m+1)).filter (fun D=>1<=d/\d-1<=D) =
       Finset.Ico (d-1) (2*m+1):=by
      ext D;simp[Finset.mem_Ico,hd1,and_comm]
     rw[hfilt];refine sum_congr rfl fun D _=>by ring
    . rw[iN hd1];simp[hd1]
   rw[sum_congr rfl h1,Finset.sum_comm]
   have h2:∀ D∈range (2*m+1),
     (∑ d∈range (2*(m+1)+1),
      if 1<=d/\d-1<=D then Polynomial.C (mapCountDeg m D:ℚ)*((Polynomial.X-1)*Polynomial.X^d)
      else 0) =
     Polynomial.C (mapCountDeg m D:ℚ)*(Polynomial.X^(D+2)-Polynomial.X):=fun D hD=>by
    rw[mem_range] at hD;rw[<-Finset.sum_filter]
    have hfilt:(range (2*(m+1)+1)).filter (fun d=>1<=d/\d-1<=D) =
      Finset.Icc 1 (D+1):=by
     ext d;simp only[Finset.mem_filter,mem_range,Finset.mem_Icc];omega
    rw[hfilt,<-mul_sum,lY D]
   rw[sum_congr rfl h2];simp_rw[mul_sub,Finset.sum_sub_distrib];congr 1
   . unfold jE;rw[mul_sum];refine sum_congr rfl fun D _=>by ring
   . rw[lk,Nat.cast_sum,map_sum,mul_sum];refine sum_congr rfl fun D _=>by ring
  rw[hsplit,mul_add,hB_eq,hNB_eq];ring
private def jn:ℕ->ℚ
|0=>0
|1=>1
|n+2=>3*∑ i:Fin (n+1),jn (i.val+1)*jn (n+1-i.val)
private lemma kt (n:ℕ):0<=jn n:=by
 induction n using Nat.strong_induction_on with
|_ n ih=>
  match n with
 |0=>simp[jn]
 |1=>simp[jn]
 |n+2=>
   rw[jn]
   exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _=>
    mul_nonneg (ih _ (by omega)) (ih _ (by omega)))
private noncomputable def jq:PowerSeries ℚ:=PowerSeries.mk jn
private lemma kZ:jq=PowerSeries.X+3*jq^2:=by
 apply PowerSeries.ext;intro n;rw[map_add,k5,sq,jG];simp only[jq,coeff_mk,coeff_X]
 match n with
|0=>simp[jn]
|1=>simp[jn,sum_range_succ]
|n+2=>
  rw[iN (by omega),zero_add,jn,Fin.sum_univ_eq_sum_range (fun i=>jn (i+1)*jn (n+1-i))]
  congr 1;symm;rw[sum_range_succ',sum_range_succ];have hT0:jn 0=0:=by simp[jn]
  simp[hT0]
private def jA:ℕ->ℚ
|0=>1
|n+1=>3*∑ i:Fin (n+1),jn (i.val+1)*jA (n-i.val)
private lemma l0 (n:ℕ):0<=jA n:=by
 induction n using Nat.strong_induction_on with
|_ n ih=>
  match n with
 |0=>simp[jA]
 |n+1=>
   rw[jA]
   exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _=>
    mul_nonneg (kt _) (ih _ (by omega)))
private noncomputable def jL:PowerSeries ℚ:=PowerSeries.mk jA
private lemma l1:jL=1+3*jq*jL:=by
 apply PowerSeries.ext;intro n;rw[map_add,coeff_one,mul_assoc,k5,jG];simp only[jq,jL,coeff_mk]
 match n with
|0=>simp[jA,jn]
|n+1=>
  rw[iN (Nat.succ_ne_zero n),zero_add,jA,Fin.sum_univ_eq_sum_range (fun i=>jn (i+1)*jA (n-i))]
  congr 1;symm;rw[sum_range_succ'];have hT0:jn 0=0:=by simp[jn]
  simp[hT0]
private lemma lU:(1-3*jq)*jL=1:=by
 linear_combination l1
private noncomputable def jH:PowerSeries ℚ:=(1-4*jq)*jL^2
private lemma lz:(1-3*jq)^2*jH=1-4*jq:=by
  unfold jH
  calc (1-3*jq)^2*((1-4*jq)*jL^2)
     =(1-4*jq)*((1-3*jq)*jL)^2:=by ring
    _=(1-4*jq)*1^2:=by rw[lU]
    _=1-4*jq:=by ring
private lemma kC:(PowerSeries.X:PowerSeries ℚ)=jq*(1-3*jq):=by
 linear_combination -kZ
private lemma lI:PowerSeries.X^2*jH=jq^2*(1-4*jq):=by
  calc PowerSeries.X^2*jH
     =(jq*(1-3*jq))^2*jH:=by rw[kC]
    _=jq^2*((1-3*jq)^2*jH):=by ring
    _=jq^2*(1-4*jq):=by rw[lz]
private noncomputable def jB:PowerSeries (Polynomial ℚ):=PowerSeries.map Polynomial.C jq
private noncomputable def jX:PowerSeries (Polynomial ℚ):=PowerSeries.map Polynomial.C jH
private noncomputable def jP:PowerSeries (Polynomial ℚ) :=
 1-2*jB*ji-4*jB*ji^2+9*jB^2*ji^2
private lemma lJ:PowerSeries.coeff 0 jP=1:=by
 have hT0:PowerSeries.coeff 0 jB=0:=by rw[jB,coeff_map,jq,coeff_mk,jn,map_zero]
 unfold jP;simp only[map_add,map_sub,ls,sq,coeff_one,ite_true,hT0,mul_zero,zero_mul,sub_zero,add_zero]
private noncomputable def jt:ℕ->Polynomial ℚ
|0=>1
|n+1=>Polynomial.C (1 / 2:ℚ) *
  (PowerSeries.coeff (n+1) jP - ∑ k:Fin n,jt (k.val+1)*jt (n-k.val))
private noncomputable def jQ:PowerSeries (Polynomial ℚ):=PowerSeries.mk jt
private lemma kX:jQ^2=jP:=by
 apply PowerSeries.ext;intro n;rw[sq,jG];simp only[jQ,coeff_mk]
 cases n with
|zero=>rw[lJ];simp[jt]
|succ n=>
  rw[sum_range_succ',sum_range_succ];simp only[Nat.sub_zero,Nat.sub_self,Nat.succ_sub_succ_eq_sub];have hS0:jt 0=1:=by simp[jt]
  rw[hS0,one_mul,mul_one,jt,Fin.sum_univ_eq_sum_range (fun k=>jt (k+1)*jt (n-k))]
  have h2:Polynomial.C (1 / 2:ℚ)+Polynomial.C (1 / 2:ℚ)=1:=by rw[<-map_add];norm_num
  linear_combination (PowerSeries.coeff (n+1) jP - ∑ k∈range n,jt (k+1)*jt (n-k))*h2
private lemma lZ {R:Type*} [CommRing R] [IsDomain R] [CharZero R] {f g:PowerSeries R} (hf0:PowerSeries.coeff 0 f=1) (hg0:PowerSeries.coeff 0 g=1) (hsq:f^2=g^2):f=g:=by
 have hprod:(f-g)*(f+g)=0:=by linear_combination hsq
 apply PowerSeries.ext;intro n
 suffices h:PowerSeries.coeff n (f-g)=0 by
  rw[map_sub,sub_eq_zero] at h;exact h
 induction n using Nat.strong_induction_on with
|_ n ih=>
  have h0:PowerSeries.coeff n ((f-g)*(f+g))=0:=by rw[hprod,map_zero]
  rw[jG,sum_range_succ] at h0
  have hprev:∑ x∈range n,PowerSeries.coeff x (f-g)*PowerSeries.coeff (n-x) (f+g)=0 :=
   sum_eq_zero fun x hx=>by rw[ih x (mem_range.mp hx),zero_mul]
  rw[hprev,zero_add,Nat.sub_self,map_add,hf0,hg0] at h0;have h2:(1:R)+1≠0:=by norm_num
  exact (mul_eq_zero.mp h0).resolve_right h2
private lemma lG:PowerSeries.map (evalRingHom 1) jQ=1-3*jq:=by
 have hmap_T:PowerSeries.map (evalRingHom 1) jB=jq:=by apply PowerSeries.ext;intro n;simp[jB,coeff_map]
 have hmap_Y:PowerSeries.map (evalRingHom 1) ji=1:=by apply PowerSeries.ext;intro n;simp[ji,coeff_one]
 have hQ1:PowerSeries.map (evalRingHom 1) jP=(1-3*jq)^2:=by unfold jP;simp only[map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,hmap_T,hmap_Y];ring
 refine lZ ?_ ?_ ?_
 . rw[coeff_map,jQ,coeff_mk,jt,map_one]
 . rw[map_sub,coeff_one,iP rfl,k5,jq,coeff_mk,jn,mul_zero,sub_zero]
 . rw[<-map_pow,kX,hQ1]
private lemma kh (n:ℕ):(jt n).coeff 0=(if n=0 then 1 else 0)/\(jt n).coeff 1=-jn n:=by
 have hQ_low:∀ k:ℕ,0 < k ->
   (PowerSeries.coeff k jP).coeff 0=0 /\
   (PowerSeries.coeff k jP).coeff 1=-2*jn k:=fun k hk=>by
  have hYsq:ji^2=PowerSeries.C (Polynomial.X^2:Polynomial ℚ):=by simp[ji,map_pow]
  unfold jP;rw[map_add,map_sub,map_sub,coeff_one,iN (by omega),hYsq,ji,kQ,kQ,kQ]
  have h2T:PowerSeries.coeff k (2*jB)=Polynomial.C (2*jn k):=by rw[k5,jB,coeff_map,jq,coeff_mk,map_mul];rfl
  rw[h2T];constructor
  . simp
  . simp[coeff_mul_X,coeff_mul_X_pow']
 induction n using Nat.strong_induction_on with
|_ n ih=>
  cases n with
 |zero=>simp[jt,jn,Polynomial.coeff_one]
 |succ n=>
   obtain ⟨hQ0,hQ1⟩:=hQ_low (n+1) (Nat.succ_pos n)
   have hsum0:(∑ k:Fin n,jt (k.val+1)*jt (n-k.val)).coeff 0=0:=by
    rw[finsetSum_coeff];refine sum_eq_zero fun k _=>?_
    rw[Polynomial.mul_coeff_zero,(ih (k.val+1) (by omega)).1,iN (by omega),zero_mul]
   have hsum1:(∑ k:Fin n,jt (k.val+1)*jt (n-k.val)).coeff 1=0:=by
    rw[finsetSum_coeff];refine sum_eq_zero fun k _=>?_
    rw[Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
     (fun a b=>(jt (k.val+1)).coeff a*(jt (n-k.val)).coeff b),
     sum_range_succ,Finset.sum_range_one]
    simp only[Nat.sub_zero,Nat.sub_self];rw[(ih (k.val+1) (by omega)).1,iN (by omega),(ih (n-k.val) (by omega)).1,iN (by omega)];ring
   rw[jt];constructor
   . rw[iN (Nat.succ_ne_zero n),coeff_C_mul,Polynomial.coeff_sub,hQ0,hsum0];ring
   . rw[coeff_C_mul,Polynomial.coeff_sub,hQ1,hsum1];ring
private noncomputable def jW:PowerSeries (Polynomial ℚ) :=
 (1-ji+jB*ji)*jQ
private noncomputable def jT:PowerSeries (Polynomial ℚ) :=
 jW-(PowerSeries.X*ji^2-ji+1)
private lemma m8 {R:Type*} [CommRing R] {X T Y M1:R} (hX:X=T*(1-3*T)) (hXM1:X^2*M1=T^2*(1-4*T)):(1-Y+T*Y)^2*(1-2*T*Y-4*T*Y^2+9*T^2*Y^2)=(X*Y^2-Y+1)^2-4*X*Y^2*(Y-1)^2+4*X^2*Y^3*(Y-1)*M1:=by
 have h1:4*X^2*Y^3*(Y-1)*M1=4*Y^3*(Y-1)*(X^2*M1):=by ring
 rw[h1,hXM1,hX];ring
private lemma m9 {R:Type*} [CommRing R] (X Y M M1:R):(2*X*Y^2*(Y-1)*M+(X*Y^2-Y+1))^2-((X*Y^2-Y+1)^2-4*X*Y^2*(Y-1)^2+4*X^2*Y^3*(Y-1)*M1)=-(4*X*Y^2*(Y-1)*((Y-1)*M-((Y-1)+X*Y^2*(Y-1)*M^2+X*Y^2*M-X*Y*M1))):=by
 ring
private lemma ly:jW^2=(PowerSeries.X*ji^2-ji+1)^2-4*PowerSeries.X*ji^2*(ji-1)^2+4*PowerSeries.X^2*ji^3*(ji-1)*jX:=by
 have hX:(PowerSeries.X:PowerSeries (Polynomial ℚ))=jB*(1-3*jB):=by have h:=cA (PowerSeries.map Polynomial.C) kC;rw[map_X,map_mul,map_sub,map_one,map_mul,map_ofNat] at h;exact h
 have hXM1:PowerSeries.X^2*jX=jB^2*(1-4*jB):=by have h:=cA (PowerSeries.map Polynomial.C) lI;rw[map_mul,map_pow,map_X,map_mul,map_pow,map_sub,map_one,map_mul,map_ofNat] at h;exact h
 unfold jW;rw[mul_pow,kX];unfold jP;exact m8 hX hXM1
private lemma lX (p:Polynomial ℚ) (h0:p.coeff 0=0) (h1:p.coeff 1=0) (he1:p.eval 1=0):∃ q:Polynomial ℚ,p=Polynomial.C (2:ℚ)*Polynomial.X^2*(Polynomial.X-1)*q:=by
 obtain ⟨p1,hp1⟩:=Polynomial.X_dvd_iff.mpr h0
 have hp1_0:p1.coeff 0=0:=by
  have:=cA (fun f=>Polynomial.coeff f 1) hp1
  simpa [coeff_X_mul,h1] using this.symm
 obtain ⟨p2,hp2⟩:=Polynomial.X_dvd_iff.mpr hp1_0
 have hp2_e1:p2.eval 1=0:=by have:=cA (Polynomial.eval 1) (hp1.trans (by rw[hp2]));simpa [he1] using this.symm
 obtain ⟨r,hr⟩:=Polynomial.dvd_iff_isRoot.mpr hp2_e1;refine ⟨Polynomial.C (1 / 2:ℚ)*r,?_⟩;rw[hp1,hp2,hr,map_one]
 have h2:Polynomial.C (2:ℚ)*Polynomial.C (1 / 2:ℚ)=1:=by rw[<-map_mul];norm_num
 linear_combination (Polynomial.X^2*(Polynomial.X-1)*r)*h2.symm
private lemma lK:PowerSeries.coeff 0 jT=0:=by
 have hT0:PowerSeries.coeff 0 jB=0:=by rw[jB,coeff_map,jq,coeff_mk,jn,map_zero]
 have hS0:PowerSeries.coeff 0 jQ=1:=by rw[jQ,coeff_mk,jt]
 have hY0:PowerSeries.coeff 0 ji=Polynomial.X:=by simp[ji]
 unfold jT jW
 simp only[map_add,map_sub,ls,coeff_one,coeff_X,
  ite_true,show (0:ℕ)≠1 by omega,ite_false,hT0,hS0,hY0,zero_mul,mul_one,add_zero]
 ring
private lemma l6 (m:ℕ):∃ q:Polynomial ℚ,PowerSeries.coeff (m+1) jT=Polynomial.C (2:ℚ)*Polynomial.X^2*(Polynomial.X-1)*q:=by
 have hR_eval1:(PowerSeries.coeff (m+1) jT).eval 1=0:=by
  have hmap_T:PowerSeries.map (evalRingHom 1) jB=jq:=by apply PowerSeries.ext;intro n;simp[jB,coeff_map]
  have hmap_Y:PowerSeries.map (evalRingHom 1) ji=1:=by apply PowerSeries.ext;intro n;simp[ji,coeff_one]
  have hR1:PowerSeries.map (evalRingHom 1) jT=0:=by unfold jT jW;simp only[map_add,map_sub,map_mul,map_pow,map_one,map_X,hmap_T,hmap_Y,lG,kC];ring
  have:=cA (PowerSeries.coeff (m+1)) hR1;simpa [coeff_map] using this
 have hL_coeff:PowerSeries.coeff (m+1) jW =
   (1-Polynomial.X)*jt (m+1) +
    Polynomial.X*∑ i∈range (m+2),Polynomial.C (jn i)*jt (m+1-i):=by
  have hL:jW=PowerSeries.C (1-Polynomial.X:Polynomial ℚ)*jQ +
    PowerSeries.C Polynomial.X*(jB*jQ):=by
   unfold jW ji;simp only[map_sub,map_one];ring
  rw[hL,map_add,jF,jF,jG];congr 1
  . rw[jQ,coeff_mk]
  .
   congr 1;refine sum_congr rfl fun i _=>?_
   rw[jB,coeff_map,jq,jQ,coeff_mk,coeff_mk]
 have hsub_low:(PowerSeries.coeff (m+1) (PowerSeries.X*ji^2-ji+1)).coeff 0=0 /\
   (PowerSeries.coeff (m+1) (PowerSeries.X*ji^2-ji+1)).coeff 1=0:=by
  have hYsq:ji^2=PowerSeries.C (Polynomial.X^2:Polynomial ℚ):=by simp[ji,map_pow]
  rw[map_add,map_sub,kn,hYsq,coeff_C,coeff_one,iN (Nat.succ_ne_zero m),add_zero]
  have hY_succ:PowerSeries.coeff (m+1) ji=0:=by rw[ji,coeff_C,iN (Nat.succ_ne_zero m)]
  rw[hY_succ,sub_zero]
  split_ifs <;> simp[coeff_X_pow]
 have hsum_c0:(∑ i∈range (m+2),Polynomial.C (jn i)*jt (m+1-i)).coeff 0 =
   jn (m+1):=by
  rw[finsetSum_coeff,sum_range_succ]
  have hprev:∑ x∈range (m+1),(Polynomial.C (jn x)*jt (m+1-x)).coeff 0=0 :=
   sum_eq_zero fun x hx=>by
    rw[mem_range] at hx;rw[coeff_C_mul,(kh (m+1-x)).1,iN (by omega),mul_zero]
  rw[hprev,zero_add,Nat.sub_self,coeff_C_mul,(kh 0).1,iP rfl,mul_one]
 refine lX _ ?_ ?_ hR_eval1
 .
  rw[jT,map_sub,Polynomial.coeff_sub,hsub_low.1,sub_zero,hL_coeff,
   Polynomial.coeff_add,sub_mul,one_mul,Polynomial.coeff_sub,
   coeff_X_mul_zero,coeff_X_mul_zero,(kh (m+1)).1,
   iN (Nat.succ_ne_zero m)]
  ring
 .
  rw[jT,map_sub,Polynomial.coeff_sub,hsub_low.2,sub_zero,hL_coeff,
   Polynomial.coeff_add,sub_mul,one_mul,Polynomial.coeff_sub,
   coeff_X_mul,coeff_X_mul,hsum_c0,
   (kh (m+1)).1,iN (Nat.succ_ne_zero m),(kh (m+1)).2]
  ring
private noncomputable def jI:PowerSeries (Polynomial ℚ) :=
 PowerSeries.mk (fun m=>(l6 m).choose)
private lemma lA:2*PowerSeries.X*ji^2*(ji-1)*jI=jT:=by
 have hY2:(2:PowerSeries (Polynomial ℚ))*PowerSeries.X*ji^2*(ji-1) =
   PowerSeries.X*PowerSeries.C (Polynomial.C (2:ℚ)*Polynomial.X^2*(Polynomial.X-1)):=by
  unfold ji;simp only[map_mul,map_sub,map_pow,map_one,map_ofNat];ring
 rw[hY2,mul_assoc];apply PowerSeries.ext;intro n
 cases n with
|zero=>rw[lK,kP]
|succ m=>
  rw[kn,jF,jI,coeff_mk];exact (l6 m).choose_spec.symm
private lemma kV:(ji-1)*jI=(ji-1)+PowerSeries.X*ji^2*(ji-1)*jI^2+PowerSeries.X*ji^2*jI-PowerSeries.X*ji*jX:=by
 have hL:jW=2*PowerSeries.X*ji^2*(ji-1)*jI +
   (PowerSeries.X*ji^2-ji+1):=by
  have h:=lA;unfold jT at h
  linear_combination -h
 have hprod:4*PowerSeries.X*ji^2*(ji-1) *
   ((ji-1)*jI -
    ((ji-1)+PowerSeries.X*ji^2*(ji-1)*jI^2 +
     PowerSeries.X*ji^2*jI-PowerSeries.X*ji*jX))=0:=by
  have hsq:=ly;rw[hL] at hsq;have hneg:=m9 PowerSeries.X ji jI jX;rw[hsq,sub_self] at hneg;exact neg_eq_zero.mp hneg.symm
 have hne:(4:PowerSeries (Polynomial ℚ))*PowerSeries.X*ji^2*(ji-1)≠0:=by
  intro h
  have hY:(4:PowerSeries (Polynomial ℚ))*PowerSeries.X*ji^2*(ji-1) =
    PowerSeries.X*PowerSeries.C (Polynomial.C (4:ℚ)*Polynomial.X^2*(Polynomial.X-1)):=by
   unfold ji;simp only[map_mul,map_sub,map_pow,map_one,map_ofNat];ring
  rw[hY] at h;have h1:=cA (PowerSeries.coeff 1) h;rw[map_zero,kn,coeff_C,iP rfl] at h1;have h2:=cA (Polynomial.eval 2) h1;norm_num at h2
 exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hne)
private lemma kU:PowerSeries.map (evalRingHom 1) jI=jH:=by
 have hmap_Y:PowerSeries.map (evalRingHom 1) ji=1:=by apply PowerSeries.ext;intro n;simp[ji,coeff_one]
 have hmap_M1:PowerSeries.map (evalRingHom 1) jX=jH:=by apply PowerSeries.ext;intro n;simp[jX,coeff_map]
 have h:=cA (PowerSeries.map (evalRingHom 1)) kV;simp only[map_add,map_sub,map_mul,map_pow,map_one,map_X,hmap_Y,hmap_M1,sub_self,zero_mul,mul_zero,zero_add,one_pow,mul_one] at h
 have hX:PowerSeries.X*(PowerSeries.map (evalRingHom 1) jI-jH)=0:=by linear_combination -h
 have hXne:(PowerSeries.X:PowerSeries ℚ)≠0:=by intro hx;have:=cA (PowerSeries.coeff 1) hx;simp at this
 exact sub_eq_zero.mp ((mul_eq_zero.mp hX).resolve_left hXne)
private lemma lE:jK=jI:=by
 have hYsub:ji-1=PowerSeries.C (Polynomial.X-1:Polynomial ℚ):=by simp[ji,map_sub,map_one]
 have hYsq:ji^2=PowerSeries.C (Polynomial.X^2:Polynomial ℚ):=by simp[ji,map_pow]
 have hXsub_ne:(Polynomial.X-1:Polynomial ℚ)≠0:=fun h=>by
  have:=cA (Polynomial.eval 0) h;norm_num at this
 apply PowerSeries.ext;intro n
 induction n using Nat.strong_induction_on with
|_ n ih=>
  have h1:=cA (PowerSeries.coeff n) lF;have h2:=cA (PowerSeries.coeff n) kV
  cases n with
 |zero=>
   rw[map_sub,map_add,map_add,hYsub,jF] at h1 h2;simp only[mul_assoc,kP,add_zero,sub_zero] at h1 h2;exact mul_left_cancel₀ hXsub_ne (h1.trans h2.symm)
 |succ m=>
   have hM1_eq:PowerSeries.coeff m (PowerSeries.map Polynomial.C k3) =
     PowerSeries.coeff m jX:=by
    rw[<-kW,jX,<-kU,coeff_map,coeff_map,coeff_map,coeff_map,ih m (Nat.lt_succ_self m)]
   have hsq_eq:PowerSeries.coeff m (jK^2)=PowerSeries.coeff m (jI^2):=by
    rw[sq,sq,jG,jG];refine sum_congr rfl fun i hi=>?_
    rw[mem_range] at hi;rw[ih i (by omega),ih (m-i) (by omega)]
   have hm_eq:PowerSeries.coeff m jK=PowerSeries.coeff m jI:=ih m (Nat.lt_succ_self m);rw[map_sub,map_add,map_add,hYsub,jF,coeff_C,iN (Nat.succ_ne_zero m),zero_add] at h1 h2;simp only[mul_assoc,kn] at h1 h2;rw[hYsq,ji,jF,jF,jF,jF] at h1 h2;rw[hsq_eq,hm_eq,hM1_eq] at h1;exact mul_left_cancel₀ hXsub_ne (h1.trans h2.symm)
private lemma lQ (n:ℕ):(mapCount n:ℚ)=PowerSeries.coeff n jH:=by
 have h:k3=jH:=by rw[<-kW,lE,kU]
 simpa [k3] using cA (PowerSeries.coeff n) h
private lemma lm {a b:ℕ->ℝ} (ha0:∀ n,0<=a n) (hb0:∀ n,0<=b n) (N:ℕ):∑ n∈range N,∑ i∈range (n+1),a i*b (n-i)<=(∑ i∈range N,a i)*(∑ j∈range N,b j):=by
  have hprod:(∑ i∈range N,a i)*(∑ j∈range N,b j) =
      ∑ p∈range N×ˢrange N,a p.1*b p.2:=by
    rw[Finset.sum_product,sum_mul];simp_rw[mul_sum]
  rw[hprod,<-Finset.sum_sigma (range N) (fun n=>range (n+1)) (fun p=>a p.2*b (p.1-p.2))]
  let f:(Σ n:ℕ,ℕ)->ℕ × ℕ:=fun x=>(x.2,x.1-x.2)
  have hsub:Finset.image f ((range N).sigma (fun n=>range (n+1))) ⊆
      range N×ˢrange N:=by
    intro p hp;rcases mem_image.mp hp with ⟨⟨n,i⟩,hni,rfl⟩;rw[mem_sigma,mem_range,mem_range] at hni;dsimp only[f] at hni ⊢;exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  have hinj:Set.InjOn f ↑((range N).sigma (fun n=>range (n+1))):=by
    rintro ⟨n1,i1⟩ h1 ⟨n2,i2⟩ h2 heq;rw[Finset.mem_coe,mem_sigma,mem_range,mem_range] at h1 h2;dsimp only[f] at h1 h2 heq;have hi:i1=i2:=cA Prod.fst heq;have hd:n1-i1=n2-i2:=cA Prod.snd heq;have hn:n1=n2:=by omega
    subst hi;subst hn;rfl
  calc ∑ x∈(range N).sigma (fun n=>range (n+1)),a x.2*b (x.1-x.2)
     =∑ p∈Finset.image f ((range N).sigma (fun n=>range (n+1))),a p.1*b p.2 :=(Finset.sum_image (f:=fun p:ℕ × ℕ=>a p.1*b p.2) (fun x hx y hy h=>hinj hx hy h)).symm
    _<=∑ p∈range N×ˢrange N,a p.1*b p.2 :=Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _=>mul_nonneg (ha0 p.1) (hb0 p.2))
private lemma kl {a b:ℕ->ℝ}
  (ha0:∀ n,0<=a n) (hb0:∀ n,0<=b n) (ha:Summable a) (hb:Summable b) :
  Summable (fun n=>∑ i∈range (n+1),a i*b (n-i)) :=
 summable_of_sum_range_le
  (fun n=>Finset.sum_nonneg fun i _=>mul_nonneg (ha0 i) (hb0 (n-i)))
  (c:=(∑' i,a i)*(∑' j,b j))
  (fun N=>(lm ha0 hb0 N).trans
   (mul_le_mul (ha.sum_le_tsum _ fun _ _=>ha0 _) (hb.sum_le_tsum _ fun _ _=>hb0 _)
    (Finset.sum_nonneg fun _ _=>hb0 _) (tsum_nonneg ha0)))
private lemma kx {a b:ℕ->ℝ} (ha0:∀ n,0<=a n) (hb0:∀ n,0<=b n) (ha:Summable a) (hb:Summable b):(∑' n,∑ i∈range (n+1),a i*b (n-i))=(∑' i,a i)*(∑' j,b j):=by
  have hc:=kl ha0 hb0 ha hb
  have hc0:∀ n,0<=∑ i∈range (n+1),a i*b (n-i):=fun n=>
    Finset.sum_nonneg fun i _=>mul_nonneg (ha0 i) (hb0 (n-i))
  apply le_antisymm
  . exact hc.tsum_le_of_sum_range_le fun N=>
      (lm ha0 hb0 N).trans (mul_le_mul (ha.sum_le_tsum _ fun _ _=>ha0 _) (hb.sum_le_tsum _ fun _ _=>hb0 _) (Finset.sum_nonneg fun _ _=>hb0 _) (tsum_nonneg ha0))
  . refine le_of_tendsto (ha.hasSum.tendsto_sum_nat.mul hb.hasSum.tendsto_sum_nat)
      (Filter.Eventually.of_forall fun N=>?_)
    have hle2:(∑ i∈range N,a i)*(∑ j∈range N,b j) ≤
        ∑ n∈range (2*N),∑ i∈range (n+1),a i*b (n-i):=by
      have hprod:(∑ i∈range N,a i)*(∑ j∈range N,b j) =
          ∑ p∈range N×ˢrange N,a p.1*b p.2:=by
        rw[Finset.sum_product,sum_mul];simp_rw[mul_sum]
      rw[hprod,<-Finset.sum_sigma (range (2*N)) (fun n=>range (n+1)) (fun p=>a p.2*b (p.1-p.2))]
      let g:ℕ × ℕ->Σ n:ℕ,ℕ:=fun p=>⟨p.1+p.2,p.1⟩
      have hsub:Finset.image g (range N×ˢrange N) ⊆
          (range (2*N)).sigma (fun n=>range (n+1)):=by
        intro x hx;rcases mem_image.mp hx with ⟨p,hp,rfl⟩;rw[mem_product,mem_range,mem_range] at hp;exact mem_sigma.mpr ⟨mem_range.mpr (by dsimp[g];omega),mem_range.mpr (by dsimp[g];omega)⟩
      have hinj:Set.InjOn g ↑(range N×ˢrange N):=by
        rintro ⟨i1,j₁⟩ _ ⟨i2,j₂⟩ _ heq;have h1:i1+j₁=i2+j₂:=cA Sigma.fst heq;have h2:i1=i2:=by injection heq
        exact Prod.ext h2 (by omega)
      calc ∑ p∈range N×ˢrange N,a p.1*b p.2
         =∑ x∈Finset.image g (range N×ˢrange N),a x.2*b (x.1-x.2):=by
            rw[Finset.sum_image (fun x hx y hy h=>hinj hx hy h)]
            refine sum_congr rfl fun p _=>by simp[g]
        _<=∑ x∈(range (2*N)).sigma (fun n=>range (n+1)),a x.2*b (x.1-x.2) :=Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _=>mul_nonneg (ha0 x.2) (hb0 (x.1-x.2)))
    exact hle2.trans (hc.sum_le_tsum _ fun _ _=>hc0 _)
private lemma lx {a b:ℕ->ℝ} (ha0:∀ n,0<=a n) (hb0:∀ n,0<=b n) (N c:ℕ) (hc:c<=1):∑ n∈range N,∑ i∈range (n+1),a (i+1)*b (n+c-i)<=(∑ k∈range (N+1),a k)*(∑ k∈range (N+1),b k):=by
  have hprod:(∑ k∈range (N+1),a k)*(∑ k∈range (N+1),b k) =
      ∑ q∈range (N+1)×ˢrange (N+1),a q.1*b q.2:=by
    rw[Finset.sum_product,sum_mul];simp_rw[mul_sum]
  rw[hprod,<-Finset.sum_sigma (range N) (fun n=>range (n+1)) (fun p=>a (p.2+1)*b (p.1+c-p.2))]
  let g:(Σ _:ℕ,ℕ)->ℕ × ℕ:=fun p=>(p.2+1,p.1+c-p.2)
  have hsub:Finset.image g ((range N).sigma (fun n=>range (n+1))) ⊆
      range (N+1)×ˢrange (N+1):=by
    intro q hq;rcases mem_image.mp hq with ⟨⟨n,i⟩,hni,rfl⟩;rw[mem_sigma,mem_range,mem_range] at hni;dsimp only[g] at hni ⊢;exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  have hinj:Set.InjOn g ↑((range N).sigma (fun n=>range (n+1))):=by
    rintro ⟨n1,i1⟩ h1 ⟨n2,i2⟩ h2 heq;rw[Finset.mem_coe,mem_sigma,mem_range,mem_range] at h1 h2;dsimp only[g] at h1 h2 heq;have hi:i1=i2:=by have:=cA Prod.fst heq;omega
    have hn:n1=n2:=by have:=cA Prod.snd heq;omega
    subst hi;subst hn;rfl
  calc ∑ p∈(range N).sigma (fun n=>range (n+1)),a (p.2+1)*b (p.1+c-p.2)
     =∑ q∈Finset.image g ((range N).sigma (fun n=>range (n+1))),a q.1*b q.2 :=(Finset.sum_image (f:=fun q:ℕ × ℕ=>a q.1*b q.2) (fun x hx y hy h=>hinj hx hy h)).symm
    _<=∑ q∈range (N+1)×ˢrange (N+1),a q.1*b q.2 :=Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _=>mul_nonneg (ha0 q.1) (hb0 q.2))
private lemma kY {t:ℝ} (ht0:0<=t) (ht:t < 1 / 6):Summable (fun n:ℕ=>(jn n:ℝ)*(t*(1-3*t))^n) /\ (∑' n:ℕ,(jn n:ℝ)*(t*(1-3*t))^n)=t:=by
  set x:ℝ:=t*(1-3*t);have hx0:0<=x:=mul_nonneg ht0 (by linarith);let aT:ℕ->ℝ:=fun n=>(jn n:ℝ)*x^n
  have haT0:∀ n,0<=aT n:=fun n=>
    mul_nonneg (Rat.cast_nonneg.mpr (kt n)) (pow_nonneg hx0 n)
  have hbound:∀ N:ℕ,∑ n∈range N,aT n<=t:=fun N=>by
    induction N with
   |zero=>simpa using ht0
   |succ N ih=>
      cases N with
     |zero=>simp[aT,jn,ht0]
     |succ N=>
        rw[sum_range_succ',sum_range_succ'];have h0:aT 0=0:=by simp[aT,jn]
        have h1:aT 1=x:=by simp[aT,jn]
        rw[h0,h1,add_zero]
        have hrest:∑ n∈range N,aT (n+2)<=3*(∑ k∈range (N+1),aT k)^2:=by
          have heq:∑ n∈range N,aT (n+2) =
              3*∑ n∈range N,∑ i∈range (n+1),aT (i+1)*aT (n+1-i):=by
            rw[mul_sum];refine sum_congr rfl fun n _=>?_
            simp only[aT,jn,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_sum,sum_mul,mul_sum]
            rw[Fin.sum_univ_eq_sum_range (fun i=>
              (3:ℝ)*((jn (i+1):ℝ)*(jn (n+1-i):ℝ))*x^(n+2))]
            refine sum_congr rfl fun i hi=>?_
            rw[mem_range] at hi
            have hexp:x^(n+2)=x^(i+1)*x^(n+1-i):=by rw[<-pow_add];congr 1;omega
            rw[hexp];ring
          rw[heq,sq];exact mul_le_mul_of_nonneg_left (lx haT0 haT0 N 1 (le_refl 1)) (by norm_num)
        have hsum_nonneg:0<=∑ k∈range (N+1),aT k:=Finset.sum_nonneg fun _ _=>haT0 _
        have hsq:(∑ k∈range (N+1),aT k)^2<=t^2 :=sq_le_sq' (by linarith) ih
        nlinarith [hrest,hsq]
  have hsum:Summable aT:=summable_of_sum_range_le haT0 hbound;refine ⟨hsum,?_⟩;have htsum_le:(∑' n,aT n)<=t:=hsum.tsum_le_of_sum_range_le hbound;have hc:=kl haT0 haT0 hsum hsum;have hct:=kx haT0 haT0 hsum hsum
  have heq_fn:∀ n,aT n=(if n=1 then x else 0) +
      3*∑ i∈range (n+1),aT i*aT (n-i):=fun n=>by
    have hcoeff:=cA (fun f=>((PowerSeries.coeff n f:ℚ):ℝ)*x^n) kZ
    rw[map_add,k5,sq,jG,coeff_X] at hcoeff;simp only[jq,coeff_mk,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_sum,add_mul] at hcoeff;convert hcoeff using 1;congr 1
    . split_ifs with h1 <;> simp[h1]
    . rw[mul_assoc,sum_mul]
      congr 1;refine sum_congr rfl fun i hi=>?_
      rw[mem_range] at hi;have:x^n=x^i*x^(n-i):=by rw[<-pow_add];congr 1;omega
      rw[this];dsimp only[aT];ring
  have htsum_eq:(∑' n,aT n)=x+3*(∑' n,aT n)^2:=by
    calc (∑' n,aT n)
       =∑' n,((if n=1 then x else 0)+3*∑ i∈range (n+1),aT i*aT (n-i)) :=tsum_congr heq_fn
      _=(∑' n,if n=1 then x else 0)+∑' n,(3*∑ i∈range (n+1),aT i*aT (n-i)) :=(summable_of_ne_finset_zero (s:={1}) fun b hb=>iN (fun h=>hb (Finset.mem_singleton.mpr h))).tsum_add (hc.mul_left 3)
      _=x+3*(∑' n,∑ i∈range (n+1),aT i*aT (n-i)):=by rw[tsum_ite_eq,tsum_mul_left]
      _=x+3*(∑' n,aT n)^2:=by rw[hct,sq]
  have htsum_nonneg:0<=∑' n,aT n:=tsum_nonneg haT0;have hfac:((∑' n,aT n)-t)*(1-3*((∑' n,aT n)+t))=0:=by nlinarith
  have hpos:0 < 1-3*((∑' n,aT n)+t):=by linarith
  linarith [(mul_eq_zero.mp hfac).resolve_right (ne_of_gt hpos)]
private lemma lH {t:ℝ} (ht0:0<=t) (ht:t < 1 / 6):Summable (fun n:ℕ=>(jA n:ℝ)*(t*(1-3*t))^n) /\ (∑' n:ℕ,(jA n:ℝ)*(t*(1-3*t))^n)=1 / (1-3*t):=by
  set x:ℝ:=t*(1-3*t);have hx0:0<=x:=mul_nonneg ht0 (by linarith);let aT:ℕ->ℝ:=fun n=>(jn n:ℝ)*x^n
  let aU:ℕ->ℝ:=fun n=>(jA n:ℝ)*x^n
  have haT0:∀ n,0<=aT n:=fun n=>
    mul_nonneg (Rat.cast_nonneg.mpr (kt n)) (pow_nonneg hx0 n)
  have haU0:∀ n,0<=aU n:=fun n=>
    mul_nonneg (Rat.cast_nonneg.mpr (l0 n)) (pow_nonneg hx0 n)
  obtain ⟨hTsum,hTtsum⟩:=kY ht0 ht
  have hTbound:∀ N,∑ k∈range N,aT k<=t:=fun N=>
    (hTsum.sum_le_tsum _ fun _ _=>haT0 _).trans_eq hTtsum
  have hbound:∀ N:ℕ,∑ n∈range N,aU n<=1 / (1-3*t):=fun N=>by
    cases N with
   |zero=>
      simp only[Finset.range_zero,Finset.sum_empty];exact div_nonneg zero_le_one (by linarith)
   |succ N=>
      rw[sum_range_succ'];have h0:aU 0=1:=by simp[aU,jA]
      rw[h0]
      have hrest:∑ n∈range N,aU (n+1) ≤
          3*(∑ k∈range (N+1),aT k)*(∑ k∈range (N+1),aU k):=by
        have heq:∑ n∈range N,aU (n+1) =
            3*∑ n∈range N,∑ i∈range (n+1),aT (i+1)*aU (n-i):=by
          rw[mul_sum];refine sum_congr rfl fun n _=>?_
          simp only[aU,aT,jA,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_sum,sum_mul,mul_sum]
          rw[Fin.sum_univ_eq_sum_range (fun i=>
            (3:ℝ)*((jn (i+1):ℝ)*(jA (n-i):ℝ))*x^(n+1))]
          refine sum_congr rfl fun i hi=>?_
          rw[mem_range] at hi
          have hexp:x^(n+1)=x^(i+1)*x^(n-i):=by rw[<-pow_add];congr 1;omega
          rw[hexp];ring
        rw[heq,mul_assoc];exact mul_le_mul_of_nonneg_left (by simpa using lx haT0 haU0 N 0 (Nat.zero_le 1)) (by norm_num)
      have hU_nonneg:0<=∑ k∈range (N+1),aU k:=Finset.sum_nonneg fun _ _=>haU0 _
      have hstep:∑ n∈range N,aU (n+1)+1=∑ k∈range (N+1),aU k:=by rw[sum_range_succ',h0]
      have hTle:=hTbound (N+1)
      have h1:(1-3*t)*(∑ k∈range (N+1),aU k)<=1:=by nlinarith [hrest,hstep,hTle,hU_nonneg]
      rw[hstep,le_div_iff₀ (by linarith)];linarith
  have hsum:Summable aU:=summable_of_sum_range_le haU0 hbound;refine ⟨hsum,?_⟩;have hc:=kl haT0 haU0 hTsum hsum;have hct:=kx haT0 haU0 hTsum hsum
  have heq_fn:∀ n,aU n=(if n=0 then (1:ℝ) else 0) +
      3*∑ i∈range (n+1),aT i*aU (n-i):=fun n=>by
    have hcoeff:=cA (fun f=>((PowerSeries.coeff n f:ℚ):ℝ)*x^n) l1
    rw[map_add,mul_assoc,k5,jG,coeff_one] at hcoeff;simp only[jq,jL,coeff_mk,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_sum,add_mul] at hcoeff;convert hcoeff using 1;congr 1
    . split_ifs with h0 <;> simp[h0]
    . rw[mul_assoc,sum_mul]
      congr 1;refine sum_congr rfl fun i hi=>?_
      rw[mem_range] at hi;have:x^n=x^i*x^(n-i):=by rw[<-pow_add];congr 1;omega
      rw[this];dsimp only[aT,aU];ring
  have htsum_eq:(∑' n,aU n)=1+3*t*(∑' n,aU n):=by
    calc (∑' n,aU n)
       =∑' n,((if n=0 then (1:ℝ) else 0)+3*∑ i∈range (n+1),aT i*aU (n-i)) :=tsum_congr heq_fn
      _=(∑' n,if n=0 then (1:ℝ) else 0)+∑' n,(3*∑ i∈range (n+1),aT i*aU (n-i)) :=(summable_of_ne_finset_zero (s:={0}) fun b hb=>iN (fun h=>hb (Finset.mem_singleton.mpr h))).tsum_add (hc.mul_left 3)
      _=1+3*(∑' n,∑ i∈range (n+1),aT i*aU (n-i)):=by rw[tsum_ite_eq,tsum_mul_left]
      _=1+3*t*(∑' n,aU n):=by rw[hct,hTtsum];ring
  rw[eq_div_iff (by linarith)];linarith
private lemma ll (x:ℝ) (n:ℕ):(mapCount n:ℝ)*x^n=(∑ i∈range (n+1),((jA i:ℝ)*x^i)*((jA (n-i):ℝ)*x^(n-i)))-4*∑ i∈range (n+1),((jn i:ℝ)*x^i)*(∑ j∈range (n-i+1),((jA j:ℝ)*x^j)*((jA (n-i-j):ℝ)*x^(n-i-j))):=by
 have hm:(mapCount n:ℝ)=((PowerSeries.coeff n jH:ℚ):ℝ):=by exact_mod_cast lQ n
 rw[hm]
 have hM1:jH=jL^2-(4:PowerSeries ℚ)*(jq*jL^2):=by unfold jH;ring
 have hU2c:∀ k,((PowerSeries.coeff k (jL^2):ℚ):ℝ)*x^k =
   ∑ i∈range (k+1),((jA i:ℝ)*x^i)*((jA (k-i):ℝ)*x^(k-i)):=fun k=>by
  rw[sq,jG,Rat.cast_sum,sum_mul];refine sum_congr rfl fun i hi=>?_
  rw[mem_range] at hi;have:x^k=x^i*x^(k-i):=by rw[<-pow_add];congr 1;omega
  simp only[jL,coeff_mk,Rat.cast_mul];rw[this];ring
 rw[hM1,map_sub,k5,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,sub_mul,hU2c n,mul_assoc];congr 2;rw[jG,Rat.cast_sum,sum_mul];refine sum_congr rfl fun i hi=>?_
 rw[mem_range] at hi;have:x^n=x^i*x^(n-i):=by rw[<-pow_add];congr 1;omega
 rw[Rat.cast_mul,this,
  show ((PowerSeries.coeff i jq:ℚ):ℝ)*((PowerSeries.coeff (n-i) (jL^2):ℚ):ℝ) *
   (x^i*x^(n-i))=((jn i:ℝ)*x^i)*(((PowerSeries.coeff (n-i) (jL^2):ℚ):ℝ)*x^(n-i)) by
    simp only[jq,coeff_mk];ring,hU2c (n-i)]
private lemma ma {t:ℝ} (ht0:0<=t) (ht:t < 1 / 6):Summable (fun n:ℕ=>(mapCount n:ℝ)*(t*(1-3*t))^n) /\ (∑' n:ℕ,(mapCount n:ℝ)*(t*(1-3*t))^n)=(1-4*t) / (1-3*t)^2:=by
 set x:ℝ:=t*(1-3*t);have hx0:0<=x:=mul_nonneg ht0 (by linarith);let aT:ℕ->ℝ:=fun n=>(jn n:ℝ)*x^n
 let aU:ℕ->ℝ:=fun n=>(jA n:ℝ)*x^n
 have haT0:∀ n,0<=aT n:=fun n=>
  mul_nonneg (Rat.cast_nonneg.mpr (kt n)) (pow_nonneg hx0 n)
 have haU0:∀ n,0<=aU n:=fun n=>
  mul_nonneg (Rat.cast_nonneg.mpr (l0 n)) (pow_nonneg hx0 n)
 obtain ⟨hTsum,hTtsum⟩:=kY ht0 ht;obtain ⟨hUsum,hUtsum⟩:=lH ht0 ht;let aU2:ℕ->ℝ:=fun n=>∑ i∈range (n+1),aU i*aU (n-i)
 have haU20:∀ n,0<=aU2 n:=fun n=>
  Finset.sum_nonneg fun i _=>mul_nonneg (haU0 i) (haU0 (n-i))
 have hU2sum:Summable aU2:=kl haU0 haU0 hUsum hUsum
 have hU2tsum:(∑' n,aU2 n)=(1 / (1-3*t))^2:=by rw[kx haU0 haU0 hUsum hUsum,hUtsum,sq]
 let aTU2:ℕ->ℝ:=fun n=>∑ i∈range (n+1),aT i*aU2 (n-i)
 have hTU2sum:Summable aTU2:=kl haT0 haU20 hTsum hU2sum
 have hTU2tsum:(∑' n,aTU2 n)=t*(1 / (1-3*t))^2:=by rw[kx haT0 haU20 hTsum hU2sum,hTtsum,hU2tsum]
 refine ⟨?_,?_⟩
 .
  rw[show (fun n:ℕ=>(mapCount n:ℝ)*x^n)=fun n=>aU2 n-4*aTU2 n from
   funext (ll x)]
  exact hU2sum.sub (hTU2sum.mul_left 4)
 .
  rw[tsum_congr (ll x),hU2sum.tsum_sub (hTU2sum.mul_left 4),tsum_mul_left,hU2tsum,hTU2tsum];have hne:(1-3*t)≠0:=by linarith
  field_simp[hne]
theorem tutte_map_summable {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1 / 6) :
    Summable (fun n : ℕ => (mapCount n : ℝ) * (t * (1 - 3 * t)) ^ n) :=
  (ma ht0 ht).1
theorem tutte_map_sum_eq {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1 / 6) :
    (∑' n : ℕ, (mapCount n : ℝ) * (t * (1 - 3 * t)) ^ n) = (1 - 4 * t) / (1 - 3 * t) ^ 2 :=
  (ma ht0 ht).2
end OMA.A002839.Tutte

namespace OMA.A002839.Blocks
open OMA.A002839.Core
open SimpleGraph (Walk)
open Finset (univ)
private abbrev LM:=LabeledMap
private abbrev RM:=RootedMap
private abbrev I2C:=@IsTwoConnected
private abbrev I3C:=@IsThreeConnected
private abbrev IBQ:=@IsBlockMapQ
private abbrev sO:=@sameOrbit_equivalence
private abbrev qS:=@Quotient.sound
private abbrev qE:=@Quotient.exact
private abbrev rT:=@Relation.ReflTransGen.trans
private abbrev rS:=@Relation.ReflTransGen.single
private abbrev rR:=@Relation.ReflTransGen.refl
private abbrev rL:=@Relation.ReflTransGen.tail
private abbrev RT:=@Relation.ReflTransGen
private abbrev Pm:=Equiv.Perm
private abbrev pM:=@Equiv.Perm.mul_apply
private abbrev eA:=@Equiv.apply_symm_apply
private abbrev eS:=@Equiv.symm_apply_apply
private abbrev sW:=@Equiv.swap_apply_of_ne_of_ne
private abbrev eSw:=@Equiv.swap
private abbrev cA:=@congr_arg
private abbrev sE:=@Subtype.ext
private abbrev sR:=@SimpleGraph.Reachable.refl
private abbrev aR:=@SimpleGraph.Adj.reachable
private abbrev mC:=@List.mem_cons_of_mem
private abbrev sgE:=@Sigma.ext
private abbrev sgI:=@Sigma.mk.inj
private abbrev hEq:=@heq_of_eq
private abbrev eHq:=@eq_of_heq
private abbrev slI:=@Sum.inl.inj
private abbrev srI:=@Sum.inr.inj
private abbrev nCC:=@Nat.card_congr
private abbrev zNC:=@zpow_natCast
private abbrev pSc:=@pow_succ'
private lemma Z0 {D:Type*} [Finite D] (π:Pm D) (x y:D) :
    SameOrbit π x y↔∃k:ℕ,(π ^ k) x=y:=by
  constructor
  . rintro ⟨k,rfl⟩;have hpos:0 < orderOf π:=(isOfFinOrder_of_finite π).orderOf_pos
    have h7:π ^ k=π ^ (k % (orderOf π:ℤ)).toNat:=by
      have h8:0≤ k % (orderOf π:ℤ):=Int.emod_nonneg k (by positivity);rw [<- zNC,Int.toNat_of_nonneg h8]
      conv_lhs=>rw [<- Int.emod_add_mul_ediv k (orderOf π:ℤ)]
      rw [zpow_add,zpow_mul,zNC,pow_orderOf_eq_one,one_zpow,mul_one]
    exact ⟨(k % (orderOf π:ℤ)).toNat,by rw [<- h7]⟩
  . rintro ⟨k,rfl⟩;exact ⟨k,by rw [zNC]⟩
private lemma Z1 {D:Type*} [Finite D] (π:Pm D) (a:D) :
    ∃m:ℕ,0 < m/\(π ^ m) a=a:=
  ⟨orderOf π,(isOfFinOrder_of_finite π).orderOf_pos,by rw [pow_orderOf_eq_one];rfl⟩
private lemma Z2 {D:Type*} (π:Pm D) (a:D) {L:ℕ}
    (hL:(π ^ L) a=a) (n:ℕ):(π ^ n) a=(π ^ (n % L)) a:=by
  have hq:∀q:ℕ,(π ^ (L*q)) a=a:=fun q=>by
    induction q with
    | zero=>simp
    | succ q ih=>rw [Nat.mul_succ,pow_add,pM,hL,ih]
  conv_lhs=>rw [<- Nat.div_add_mod n L,Nat.add_comm]
  rw [pow_add,pM,hq]
private lemma Z3 {h7 h8:Type*} (e:h7 ≃ h8)
    (π₁:Pm h7) (π₂:Pm h8)
    (h:∀x,e (π₁ x)=π₂ (e x)) (x y:h7) :
    SameOrbit π₁ x y↔SameOrbit π₂ (e x) (e y):=by
  have hz:∀(k:ℤ) (a:h7),e ((π₁ ^ k) a)=(π₂ ^ k) (e a):=by
    intro k;induction k using Int.induction_on with
    | zero=>intro a;simp
    | succ n ih=>
      intro a;rw [zpow_add_one,pM,zpow_add_one,pM,<- h,ih]
    | pred n ih=>
      intro a
      have h9:∀b,e (π₁⁻¹ b)=π₂⁻¹ (e b):=fun b=>π₂.injective (by
        change π₂ (e (π₁.symm b))=π₂ (π₂.symm (e b));rw [eA,<- h,eA])
      rw [zpow_sub_one,pM,zpow_sub_one,pM,ih,h9]
  exact ⟨fun ⟨k,hk⟩=>⟨k,by rw [<- hz,hk]⟩,fun ⟨k,hk⟩=>⟨k,e.injective (by rw [hz,hk])⟩⟩
private lemma Z4 {h8 h7:Type*} (e:h8 ≃ h7)
    (π₁:Pm h8) (π₂:Pm h7) (h:∀x,e (π₁ x)=π₂ (e x)) :
    numOrbits π₁=numOrbits π₂:=by
  unfold numOrbits
  refine nCC (Equiv.ofBijective
    (Quotient.lift (fun x=>Quotient.mk (orbitSetoid π₂) (e x)) fun a b hab=>
      qS ((Z3 e π₁ π₂ h a b).mp hab)) ⟨?_,?_⟩)
  . intro u v huv;induction u using Quotient.ind with | _ a=>
    induction v using Quotient.ind with | _ b=>
    exact qS ((Z3 e π₁ π₂ h a b).mpr (qE huv))
  . intro v;induction v using Quotient.ind with | _ b=>
    exact ⟨Quotient.mk (orbitSetoid π₁) (e.symm b),by simp⟩
private lemma Z5 {D:Type*} (τ π:Pm D) :
    numOrbits (τ*π*τ⁻¹)=numOrbits π:=
  (Z4 τ π (τ*π*τ⁻¹) (fun _=>by simp [pM])).symm
private lemma Z6 {h8 h7:Type*} [Finite h8] [Finite h7]
    (π₁:Pm h8) (π₂:Pm h7) :
    numOrbits (Equiv.Perm.sumCongr π₁ π₂)=numOrbits π₁+numOrbits π₂:=by
  have h1:∀(k:ℤ) (x:h8),(Equiv.Perm.sumCongr π₁ π₂ ^ k) (Sum.inl x)=Sum.inl ((π₁ ^ k) x):=by
    intro k;induction k using Int.induction_on with
    | zero=>intro x;simp
    | succ n ih=>intro x;rw [zpow_add_one,pM,zpow_add_one,pM];exact ih (π₁ x)
    | pred n ih=>intro x;rw [zpow_sub_one,pM,zpow_sub_one,pM];exact ih (π₁⁻¹ x)
  have h2:∀(k:ℤ) (y:h7),(Equiv.Perm.sumCongr π₁ π₂ ^ k) (Sum.inr y)=Sum.inr ((π₂ ^ k) y):=by
    intro k;induction k using Int.induction_on with
    | zero=>intro y;simp
    | succ n ih=>intro y;rw [zpow_add_one,pM,zpow_add_one,pM];exact ih (π₂ y)
    | pred n ih=>intro y;rw [zpow_sub_one,pM,zpow_sub_one,pM];exact ih (π₂⁻¹ y)
  unfold numOrbits;rw [<- Nat.card_sum]
  refine nCC ⟨
    Quotient.lift (Sum.elim (fun x=>Sum.inl (Quotient.mk (orbitSetoid π₁) x))
      (fun y=>Sum.inr (Quotient.mk (orbitSetoid π₂) y))) (by
        rintro (x₁ | y₁) (x₂ | y₂) ⟨k,hk⟩
        . rw [h1] at hk;injection hk with h;exact cA Sum.inl (qS ⟨k,h⟩)
        . rw [h1] at hk;cases hk
        . rw [h2] at hk;cases hk
        . rw [h2] at hk;injection hk with h;exact cA Sum.inr (qS ⟨k,h⟩)),
    Sum.elim (Quotient.lift (fun x=>Quotient.mk (orbitSetoid _) (Sum.inl x))
        fun _ _ ⟨k,hk⟩=>qS ⟨k,by rw [h1,hk]⟩)
      (Quotient.lift (fun y=>Quotient.mk (orbitSetoid _) (Sum.inr y))
        fun _ _ ⟨k,hk⟩=>qS ⟨k,by rw [h2,hk]⟩),
    fun u=>by induction u using Quotient.ind with | _ d=>cases d <;> rfl,
    fun v=>by rcases v with u | u <;> induction u using Quotient.ind with | _ d=>rfl⟩
private lemma Z7 {D:Type*} [Finite D] [DecidableEq D]
    (π:Pm D) {a b:D} (hab:a≠b) (k8:SameOrbit π a b) :
    numOrbits (π*eSw a b)=numOrbits π+1:=by
  classical
  let h7:=π*eSw a b;have k2:=Z1 π a;let L:=Nat.find k2;have hz:0 < L:=(Nat.find_spec k2).1;have hg:(π ^ L) a=a:=(Nat.find_spec k2).2;have hp:∀m,0 < m->m < L->(π ^ m) a≠a:=fun m hm k6 h=>Nat.find_min k2 k6 ⟨hm,h⟩
  have h9:∀i j,i < L->j < L->(π ^ i) a=(π ^ j) a->i=j:=by
    intro i j hi hj hij;by_contra hne
    wlog k6:i < j generalizing i j
    . exact this j i hj hi hij.symm (Ne.symm hne) (by omega)
    exact hp (j - i) (by omega) (by omega) ((π ^ i).injective (by
      rw [<- pM,<- pow_add,Nat.add_sub_cancel' (by omega),hij]))
  obtain ⟨k0,hk0⟩:=(Z0 π a b).mp k8;let k:=k0 % L;have ht:k < L:=Nat.mod_lt k0 hz
  have h8:(π ^ k) a=b:=by rw [<- Z2 π a hg k0,hk0]
  have hc:0 < k:=by
    by_contra h0;have:k=0:=by omega
    rw [this,pow_zero] at h8;exact hab h8
  have hl:∀i,1≤ i->i≤ k->(h7 ^ i) b=(π ^ i) a:=fun i hi hik=>by
    induction i with
    | zero=>omega
    | succ j ih=>
      by_cases hj:j=0
      . subst hj;simp [h7,pM,Equiv.swap_apply_right]
      . rw [pSc,pM,ih (by omega) (by omega)];have hs:(π ^ j) a≠a:=hp j (by omega) (by omega)
        have hq:(π ^ j) a≠b:=fun h=>by have:=h9 j k (by omega) ht (h.trans h8.symm);omega
        simp [h7,pM,sW hs hq,pSc]
  have ho:∀i,1≤ i->i≤ L - k->(h7 ^ i) a=(π ^ (k+i)) a:=fun i hi hil=>by
    induction i with
    | zero=>omega
    | succ j ih=>
      by_cases hj:j=0
      . subst hj;simp [h7,pM,Equiv.swap_apply_left,<- h8,pSc]
      . rw [pSc,pM,ih (by omega) (by omega)];have hs:(π ^ (k+j)) a≠a:=hp (k+j) (by omega) (by omega)
        have hq:(π ^ (k+j)) a≠b:=fun h=>by
          have:=h9 (k+j) k (by omega) ht (h.trans h8.symm);omega
        simp [h7,pM,sW hs hq,<- Nat.add_assoc,pSc]
  have kb:(h7 ^ k) b=b:=by rw [hl k hc le_rfl,h8]
  have kc:(h7 ^ (L - k)) a=a:=by rw [ho (L - k) (by omega) le_rfl,Nat.add_sub_cancel' (by omega),hg]
  have k5:∀n:ℕ,∃i,1≤ i/\i≤ k/\(h7 ^ n) b=(π ^ i) a:=fun n=>by
    rw [Z2 h7 b kb n]
    by_cases hr:n % k=0
    . exact ⟨k,hc,le_rfl,by rw [hr,pow_zero,Equiv.Perm.one_apply,h8]⟩
    . exact ⟨n % k,by omega,le_of_lt (Nat.mod_lt n hc),hl _ (by omega) (le_of_lt (Nat.mod_lt n hc))⟩
  have k3:∀n:ℕ,∃i,1≤ i/\i≤ L - k/\(h7 ^ n) a=(π ^ (k+i)) a:=fun n=>by
    rw [Z2 h7 a kc n]
    by_cases hr:n % (L - k)=0
    . exact ⟨L - k,by omega,le_rfl,by rw [hr,pow_zero,Equiv.Perm.one_apply,Nat.add_sub_cancel' (by omega),hg]⟩
    . have k6:=Nat.mod_lt n (show 0 < L - k by omega)
      exact ⟨n % (L - k),by omega,le_of_lt k6,ho _ (by omega) (le_of_lt k6)⟩
  have k1:¬ SameOrbit h7 a b:=fun h=>by
    obtain ⟨n,hn⟩:=(Z0 h7 a b).mp h;obtain ⟨i,hi1,hil,hEq⟩:=k3 n;rw [hn] at hEq
    by_cases k7:i=L - k
    . subst k7;rw [Nat.add_sub_cancel' (by omega),hg] at hEq;exact hab hEq.symm
    . have:=h9 (k+i) k (by omega) ht (hEq.symm.trans h8.symm);omega
  have ha:∀x,SameOrbit π a x->SameOrbit h7 a x\/SameOrbit h7 b x:=fun x hx=>by
    obtain ⟨n,hn⟩:=(Z0 π a x).mp hx;let r:=n % L
    have hr:(π ^ r) a=x:=by rw [<- Z2 π a hg n,hn]
    have hr_lt:r < L:=Nat.mod_lt n hz
    by_cases ke:r=0
    . left;rw [ke,pow_zero] at hr;exact ⟨0,by simpa using hr⟩
    . by_cases kd:r≤ k
      . exact Or.inr ((Z0 h7 b x).mpr ⟨r,by rw [hl r (by omega) kd,hr]⟩)
      . exact Or.inl ((Z0 h7 a x).mpr
          ⟨r - k,by rw [ho (r - k) (by omega) (by omega),Nat.add_sub_cancel' (by omega),hr]⟩)
  have hf:∀x,¬ SameOrbit π a x->∀n:ℕ,(h7 ^ n) x=(π ^ n) x:=fun x hx n=>by
    induction n with
    | zero=>simp
    | succ m ih=>
      rw [pSc,pM,ih,pSc,pM];have hs:(π ^ m) x≠a:=fun h=>hx ((sO π).symm ((Z0 π x a).mpr ⟨m,h⟩))
      have hq:(π ^ m) x≠b:=fun h=>hx ((sO π).trans k8
        ((sO π).symm ((Z0 π x b).mpr ⟨m,h⟩)))
      simp [pM,sW hs hq]
  have hb:∀x y,SameOrbit h7 x y->SameOrbit π x y:=fun x y hxy=>by
    by_cases hx:SameOrbit π a x
    . rcases ha x hx with hh | hy
      . obtain ⟨n,hn⟩:=(Z0 h7 a y).mp ((sO h7).trans hh hxy);obtain ⟨i,_,_,hi⟩:=k3 n
        exact (sO π).trans ((sO π).symm hx)
          ((Z0 π a y).mpr ⟨k+i,hi.symm.trans hn⟩)
      . obtain ⟨n,hn⟩:=(Z0 h7 b y).mp ((sO h7).trans hy hxy);obtain ⟨i,_,_,hi⟩:=k5 n
        exact (sO π).trans ((sO π).symm hx)
          ((Z0 π a y).mpr ⟨i,hi.symm.trans hn⟩)
    . obtain ⟨n,hn⟩:=(Z0 h7 x y).mp hxy;rw [hf x hx n] at hn;exact (Z0 π x y).mpr ⟨n,hn⟩
  unfold numOrbits
  have k4:Nat.card (OrbitSet π ⊕ Unit)=Nat.card (OrbitSet π)+1:=by rw [Nat.card_sum];simp
  rw [<- k4]
  let f:OrbitSet h7->OrbitSet π ⊕ Unit:=
    Quotient.lift (fun x=>if SameOrbit h7 b x then Sum.inr () else Sum.inl (Quotient.mk (orbitSetoid π) x))
      (fun x y hxy=>by
        have hu:SameOrbit h7 b x↔SameOrbit h7 b y:=⟨fun h=>(sO h7).trans h hxy,fun h=>(sO h7).trans h ((sO h7).symm hxy)⟩
        by_cases hy:SameOrbit h7 b x
        . simp [hy,hu.mp hy]
        . simp [hy,mt hu.mpr hy];exact qS (hb x y hxy))
  let g:OrbitSet π ⊕ Unit->OrbitSet h7:=
    Sum.elim (Quotient.lift (fun x=>if SameOrbit π a x then Quotient.mk (orbitSetoid h7) a
        else Quotient.mk (orbitSetoid h7) x) (fun x y hxy=>by
          have hu:SameOrbit π a x↔SameOrbit π a y:=⟨fun h=>(sO π).trans h hxy,fun h=>(sO π).trans h ((sO π).symm hxy)⟩
          by_cases hh:SameOrbit π a x
          . simp [hh,hu.mp hh]
          . simp [hh,mt hu.mpr hh];obtain ⟨n,hn⟩:=(Z0 π x y).mp hxy;exact qS ((Z0 h7 x y).mpr ⟨n,by rw [hf x hh n,hn]⟩)))
      (fun _=>Quotient.mk (orbitSetoid h7) b)
  refine nCC ⟨f,g,?_,?_⟩
  . intro u;induction u using Quotient.ind with | _ x=>
    change g (if SameOrbit h7 b x then Sum.inr () else Sum.inl (Quotient.mk (orbitSetoid π) x))=_
    by_cases hy:SameOrbit h7 b x
    . simp only [hy,↓reduceIte,g,Sum.elim_inr];exact qS hy
    . simp only [hy,↓reduceIte,g,Sum.elim_inl,Quotient.lift_mk]
      by_cases hh:SameOrbit π a x
      . simp only [hh,↓reduceIte];exact qS ((ha x hh).resolve_right hy)
      . simp only [hh,↓reduceIte];rfl
  . rintro (u | ⟨⟩)
    . induction u using Quotient.ind with | _ x=>
      change f (if SameOrbit π a x then Quotient.mk (orbitSetoid h7) a else Quotient.mk (orbitSetoid h7) x)=_
      by_cases hh:SameOrbit π a x
      . have ka:¬ SameOrbit h7 b a:=fun h=>k1 ((sO h7).symm h);simp only [hh,↓reduceIte,f,Quotient.lift_mk,ka];exact cA Sum.inl (qS hh)
      . have k9:¬ SameOrbit h7 b x:=fun h=>
          hh ((sO π).trans k8 (hb b x h))
        simp [f,hh,k9]
    . change f (Quotient.mk (orbitSetoid h7) b)=Sum.inr ();simp [f,(sO h7).refl b]
private lemma Z8 {D:Type*} [Finite D] [DecidableEq D]
    (π:Pm D) {a b:D} (hf:¬ SameOrbit π a b) :
    numOrbits (π*eSw a b)+1=numOrbits π:=by
  have hab:a≠b:=fun h=>hf (h ▸ (sO π).refl a);let h7:=π*eSw a b;have h9:=Z1 π b;let L:=Nat.find h9
  have h8:∀i,1≤ i->i≤ L->(h7 ^ i) a=(π ^ i) b:=fun i hi hil=>by
    induction i with
    | zero=>omega
    | succ j ih=>
      by_cases hj:j=0
      . subst hj;simp [h7,pM,Equiv.swap_apply_left]
      . rw [pSc,pM,ih (by omega) (by omega)];have hb:(π ^ j) b≠b:=fun h=>Nat.find_min h9 (by omega) ⟨by omega,h⟩
        have hc:(π ^ j) b≠a:=fun h=>hf ((sO π).symm
          ((Z0 π b a).mpr ⟨j,h⟩))
        simp [h7,pM,sW hc hb,pSc]
  have ha:SameOrbit h7 a b:=(Z0 h7 a b).mpr ⟨L,by rw [h8 L (Nat.find_spec h9).1 le_rfl,(Nat.find_spec h9).2]⟩;have h:=Z7 h7 hab ha
  rw [show h7*eSw a b=π by simp [h7,mul_assoc]] at h
  exact h.symm
private lemma Z9 {D:Type*} [Finite D] [DecidableEq D]
    (π:Pm D) {a b:D} (h7:¬ SameOrbit π a b) :
    numOrbits (eSw a b*π)+1=numOrbits π:=by
  rw [show eSw a b*π=eSw a b*(π*eSw a b)*(eSw a b)⁻¹ by simp [mul_assoc],Z5]
  exact Z8 π h7
private def Za {D:Type*} [DecidableEq D] (π:Pm D) (a:D):Pm D:=π*eSw a (π⁻¹ a)
private lemma Zb {D:Type*} [DecidableEq D] (π:Pm D) (a:D) :
    Za π a a=a:=by
  simp [Za,pM]
private lemma Zc {D:Type*} [DecidableEq D] (π:Pm D) {a x:D} (hx:x≠a) :
    Za π a x=if π x=a then π a else π x:=by
  unfold Za
  by_cases h:π x=a
  . have h7:x=π⁻¹ a:=by rw [<- h];simp
    rw [if_pos h,h7,pM,Equiv.swap_apply_right]
  . have h7:x≠π⁻¹ a:=fun he=>h (by rw [he];simp);rw [if_neg h,pM,sW hx h7]
private lemma Zd {D:Type*} [DecidableEq D] (π:Pm D) {a b:D} (hb:π b=b) :
    Za π a b=b:=by
  by_cases h:b=a
  . exact h ▸ Zb π a
  . rw [Zc π h,hb,if_neg h]
private lemma Ze {D:Type*} [Finite D] [DecidableEq D] (π:Pm D) (a:D) :
    numOrbits (Za π a)=numOrbits π+if π a=a then 0 else 1:=by
  unfold Za
  by_cases h:π a=a
  . have hi:π⁻¹ a=a:=by apply π.injective;simp [h]
    have h7:eSw a (π⁻¹ a)=1:=by rw [hi];exact Equiv.swap_self a
    rw [h7,mul_one,if_pos h,add_zero]
  . have hne:a≠π⁻¹ a:=fun he=>h (by
      have:=cA π he
      change π a=π (π.symm a) at this;rw [eA] at this;exact this)
    rw [if_neg h,Z7 π hne ⟨-1,by simp⟩]
private lemma Zf {D:Type*} [Finite D] [DecidableEq D]
    (π:Pm D) {a x y:D} (hx:x≠a) (hy:y≠a) :
    SameOrbit (Za π a) x y↔SameOrbit π x y:=by
  constructor
  . intro h;obtain ⟨n,rfl⟩:=(Z0 (Za π a) x y).mp h;clear h hy
    have hb:∀m,(Za π a ^ m) a=a:=fun m=>by
      induction m with | zero=>simp | succ m ih=>rw [pSc,pM,ih,Zb]
    have hne:∀m,(Za π a ^ m) x≠a:=fun m he=>hx ((Za π a ^ m).injective (he.trans (hb m).symm))
    induction n with
    | zero=>exact (sO π).refl x
    | succ m ih=>
      rw [pSc,pM,Zc π (hne m)]
      split_ifs with hp
      . exact (sO π).trans ih ⟨2,by rw [show (2:ℤ)=1+1 by rfl,zpow_add,pM,zpow_one,hp]⟩
      . exact (sO π).trans ih ⟨1,by simp⟩
  . intro h;obtain ⟨m,hm⟩:=(Z0 π x y).mp h;clear h
    induction m using Nat.strongRecOn generalizing x with
    | ind m ih=>
      by_cases hc:m=0
      . subst hc;exact (by simpa using hm:x=y) ▸ (sO _).refl x
      . by_cases h7:π x=a
        . have hm2:2≤ m:=by
            by_contra hlt;have:m=1:=by omega
            subst this;rw [pow_one] at hm;exact hy (hm.symm.trans h7)
          have h9:π a≠a:=fun h=>hx (π.injective (h7.trans h.symm))
          have h8:Za π a x=π a:=by rw [Zc π hx,if_pos h7]
          have ha:(π ^ (m - 2)) (π a)=y:=by
            rw [<- h7,show π (π x)=(π ^ 2) x by rw [pow_two,pM],<- pM,<- pow_add,Nat.sub_add_cancel hm2,hm]
          exact (sO _).trans ⟨1,by simpa using h8⟩ (ih (m - 2) (by omega) h9 ha)
        . have h8:Za π a x=π x:=by rw [Zc π hx,if_neg h7]
          have ha:(π ^ (m - 1)) (π x)=y:=by
            rw [show π x=(π ^ 1) x by simp,<- pM,<- pow_add,Nat.sub_add_cancel (by omega),hm]
          exact (sO _).trans ⟨1,by simpa using h8⟩ (ih (m - 1) (by omega) h7 ha)
private structure Zg (D:Type*) where
  α:Pm D
  σ:Pm D
  α_invol:∀d,α (α d)=d
  fix_imp:∀d,α d=d->σ d=d
private def Zg.step {D:Type*} (M:Zg D) (a b:D):Prop:=b=M.α a\/b=M.σ a
private def Zg.m4 {D:Type*} (M:Zg D) (a b:D):Prop:=RT M.step a b
private lemma Zg.m5 {D:Type*} [Finite D] (M:Zg D)
    {a b:D} (h:SameOrbit M.σ a b):M.m4 a b:=by
  obtain ⟨k,rfl⟩:=(Z0 M.σ a b).mp h;clear h
  induction k with
  | zero=>exact rR
  | succ k ih=>rw [pSc,pM];exact rL ih (Or.inr rfl)
private lemma Zg.m6 {D:Type*} [Finite D] (M:Zg D) :
    Equivalence M.m4 where
  refl _:=rR
  trans:=rT
  symm:=fun hab=>by
    induction hab with
    | refl=>exact rR
    | tail _ hstep ih=>
      refine rT ?_ ih;rcases hstep with rfl | rfl
      . exact rS (Or.inl (M.α_invol _).symm)
      . exact M.m5 ⟨-1,by simp⟩
private def Zg.m7 {D:Type*} [Finite D] (M:Zg D):Setoid D:=⟨M.m4,M.m6⟩
private noncomputable def Zg.m8 {D:Type*} [Finite D] (M:Zg D):ℕ:=Nat.card (Quotient M.m7)
private noncomputable def Zg.m9 {D:Type*} [Finite D] (M:Zg D):ℕ:=Nat.card {d:D // M.α d≠d}
private def Zg.ma {D:Type*} [DecidableEq D] (M:Zg D) (d:D):Zg D where
  α:=M.α*eSw d (M.α d)
  σ:=Za (Za M.σ d) (M.α d)
  α_invol:=fun x=>by
    by_cases h1:x=d
    . subst h1;simp [pM,M.α_invol]
    . by_cases h2:x=M.α d
      . subst h2;simp [pM]
      . have hα1:M.α x≠d:=fun h=>h2 (by rw [<- h,M.α_invol]);have hα2:M.α x≠M.α d:=fun h=>h1 (M.α.injective h);simp [pM,sW h1 h2,sW hα1 hα2,M.α_invol]
  fix_imp:=fun x hx=>by
    by_cases h1:x=d
    . subst h1;exact Zd _ (Zb M.σ x)
    . by_cases h2:x=M.α d
      . subst h2;exact Zb _ _
      . rw [pM,sW h1 h2] at hx;exact Zd _ (Zd _ (M.fix_imp x hx))
private lemma Zg.mb {D:Type*} [DecidableEq D] (M:Zg D) {d:D}
    (hd:M.α d≠d) :
    (M.ma d).σ*(M.ma d).α=
      Za (Za (M.σ*M.α*eSw d (M.α d)) d) (M.α d):=by
  let d':=M.α d;let ψ:Pm D:=M.σ*M.α*eSw d d';have hb:d≠d':=hd.symm
  have ha:ψ d=M.σ d:=by simp [ψ,d',pM,Equiv.swap_apply_left,M.α_invol]
  have h7:ψ d'=M.σ d':=by simp [ψ,d',pM,Equiv.swap_apply_right]
  have h8:∀(π:Pm D) (z:D),z≠d->z≠d'->
      Za (Za π d) d' z=
        if (if π z=d then π d else π z)=d' then (if π d'=d then π d else π d')
        else (if π z=d then π d else π z):=fun π z hz1 hz2=>by
    rw [Zc _ hz2,Zc _ hz1,Zc _ hb.symm]
  ext x
  by_cases h1:x=d
  . subst h1;change Za (Za M.σ x) d' ((M.α*eSw x d') x)=Za (Za ψ x) d' x;rw [pM,Equiv.swap_apply_left,show M.α d'=x from M.α_invol x,Zd _ (Zb M.σ x),Zd _ (Zb ψ x)]
  . by_cases h2:x=d'
    . subst h2;change Za (Za M.σ d) d' ((M.α*eSw d d') d')=Za (Za ψ d) d' d';rw [pM,Equiv.swap_apply_right,Zb,Zb]
    . have hα1:M.α x≠d:=fun h=>h2 (by have h':=cA M.α h;rwa [M.α_invol] at h');have hα2:M.α x≠d':=fun h=>h1 (M.α.injective h)
      have h9:ψ x=M.σ (M.α x):=by simp [ψ,pM,sW h1 h2]
      change Za (Za M.σ d) d' ((M.α*eSw d d') x)=Za (Za ψ d) d' x;rw [pM,sW h1 h2,h8 M.σ (M.α x) hα1 hα2,h8 ψ x h1 h2,h9,ha,h7]
private lemma Zg.mc {D:Type*} [Finite D] [DecidableEq D]
    (M:Zg D) {d:D} (hd:M.α d≠d) :
    (M.ma d).m9+2=M.m9:=by
  let d':=M.α d;have h8:d≠d':=hd.symm
  have h7:∀x,(M.ma d).α x≠x↔(M.α x≠x/\x≠d/\x≠d'):=fun x=>by
    by_cases h1:x=d
    . subst h1;simp [Zg.ma,pM,M.α_invol]
    . by_cases h2:x=d'
      . subst h2;simp [Zg.ma,pM,d']
      . have ha:eSw d (M.α d) x=x:=sW h1 h2;simp [Zg.ma,pM,ha,h1,h2]
  have h9:Nat.card ({x:D // (M.ma d).α x≠x} ⊕ Bool)=(M.ma d).m9+2:=by
    unfold Zg.m9;rw [Nat.card_sum];simp
  rw [<- h9]
  exact nCC ⟨Sum.elim (fun x=>⟨x.1,(h7 x.1).mp x.2 |>.1⟩)
      (fun b=>if b then ⟨d,hd⟩ else ⟨d',fun h=>
        h8 ((M.α_invol d).symm.trans h)⟩),
    fun x=>if h1:x.1=d then Sum.inr true else if h2:x.1=d' then Sum.inr false
             else Sum.inl ⟨x.1,(h7 x.1).mpr ⟨x.2,h1,h2⟩⟩,
    by rintro (⟨x,hx⟩ | (true | false))
       . obtain ⟨_,h1,h2⟩:=(h7 x).mp hx;simp [h1,h2]
       . simp [h8.symm]
       . simp,
    fun ⟨x,_⟩=>by
      by_cases h1:x=d
      . subst h1;simp
      . by_cases h2:x=d'
        . subst h2;simp [h8.symm]
        . simp [h1,h2]⟩
private lemma Zg.md {D:Type*} [Finite D] [DecidableEq D]
    (M:Zg D) {d:D} (hd:M.α d≠d) :
    2*(numOrbits M.σ+numOrbits (M.σ*M.α))+4*(M.ma d).m8+(M.ma d).m9≤ 
      2*(numOrbits (M.ma d).σ+numOrbits ((M.ma d).σ*(M.ma d).α))+
        4*M.m8+M.m9:=by
  classical
  let d':=M.α d;let M':=M.ma d;let φ:Pm D:=M.σ*M.α;let ψ:Pm D:=φ*eSw d d';have h9:d≠d':=hd.symm;have hact:M'.m9+2=M.m9:=M.mc hd
  have ka:ψ d=M.σ d:=by simp [ψ,φ,d',pM,Equiv.swap_apply_left,M.α_invol]
  have k9:ψ d'=M.σ d':=by simp [ψ,φ,d',pM,Equiv.swap_apply_right]
  let δ:=(if M.σ d=d then 0 else 1)+(if Za M.σ d d'=d' then 0 else 1)
  have hV:numOrbits M'.σ=numOrbits M.σ+δ:=by
    change numOrbits (Za (Za M.σ d) d')=_;rw [Ze,Ze];omega
  have hF:numOrbits (M'.σ*M'.α)=numOrbits ψ+δ:=by
    rw [M.mb hd];change numOrbits (Za (Za ψ d) d')=_
    have k0:Za ψ d d'=Za M.σ d d':=by
      rw [Zc ψ h9.symm,Zc M.σ h9.symm,ka,k9]
    rw [Ze,Ze,ka,k0];omega
  have hψ_bound:numOrbits φ≤ numOrbits ψ+1:=by
    by_cases kr:SameOrbit φ d d'
    . have:=Z7 φ h9 kr;dsimp only [ψ];omega
    . have:=Z8 φ kr;dsimp only [ψ];omega
  have k1:∀a,a=d\/a=d'->∀x,M'.m4 a x->x=a:=by
    intro a ha x h
    induction h with
    | refl=>rfl
    | tail _ hs ih=>
      subst ih;rcases ha with ha | ha <;> rcases hs with rfl | rfl
      . rw [ha];simp [M',Zg.ma,pM,M.α_invol]
      . rw [ha];exact Zd _ (Zb M.σ d)
      . rw [ha];simp [M',Zg.ma,pM,d']
      . rw [ha];exact Zb _ d'
  have hr:∀x y,M'.m4 x y->M.m4 x y:=fun x y h=>by
    induction h with
    | refl=>exact rR
    | @tail u v _ hs ih=>
      refine rT ih ?_
      by_cases h1:u=d
      . rw [k1 d (Or.inl rfl) v (h1 ▸ rS hs),h1]
      . by_cases h2:u=d'
        . rw [k1 d' (Or.inr rfl) v (h2 ▸ rS hs),h2]
        . rcases hs with rfl | rfl
          . have kb:eSw d (M.α d) u=u:=sW h1 h2;exact rS (Or.inl (by simp [M',Zg.ma,pM,kb]))
          . have kn:M'.σ u≠d:=fun he=>h1 (k1 d (Or.inl rfl) u
              (M'.m6.symm (rS (Or.inr he.symm))))
            have km:M'.σ u≠d':=fun he=>h2 (k1 d' (Or.inr rfl) u
              (M'.m6.symm (rS (Or.inr he.symm))))
            exact M.m5 ((Zf M.σ h1 kn).mp
              ((Zf (Za M.σ d) h2 km).mp ⟨1,by rfl⟩))
  let h7:Quotient M'.m7->Quotient M.m7:=Quotient.lift (Quotient.mk M.m7) (fun _ _ h=>qS (hr _ _ h));let hl:Quotient M.m7:=Quotient.mk M.m7 d
  have hy:∀x y:D,M.m4 x y->x≠d->x≠d'->(y≠d/\y≠d'/\M'.m4 x y)\/
      ∃u:D,u≠d/\u≠d'/\M'.m4 x u/\(SameOrbit M.σ d u\/SameOrbit M.σ d' u):=by
    intro x y hxy;induction hxy using Relation.ReflTransGen.head_induction_on with
    | refl=>intro h1 h2;exact Or.inl ⟨h1,h2,rR⟩
    | @head a b hs _ ih=>
      intro ha1 ha2
      by_cases kl:b=d
      . rcases hs with rfl | rfl
        . exact absurd (by have h':=cA M.α kl;rwa [M.α_invol] at h') ha2
        . exact Or.inr ⟨a,ha1,ha2,rR,Or.inl ⟨-1,by rw [<- kl];simp⟩⟩
      . by_cases kk:b=d'
        . rcases hs with rfl | rfl
          . exact absurd (M.α.injective kk) ha1
          . exact Or.inr ⟨a,ha1,ha2,rR,Or.inr ⟨-1,by rw [<- kk];simp⟩⟩
        . have hz:M'.m4 a b:=by
            rcases hs with rfl | rfl
            . have kb:eSw d (M.α d) a=a:=sW ha1 ha2;exact rS (Or.inl (by simp [M',Zg.ma,pM,kb]))
            . exact M'.m5 ((Zf (Za M.σ d) ha2 kk).mpr
                ((Zf M.σ ha1 kl).mpr ⟨1,by simp⟩))
          rcases ih kl kk with ⟨hy1,hy2,hby⟩ | ⟨u,hu1,hu2,kf,hu⟩
          . exact Or.inl ⟨hy1,hy2,rT hz hby⟩
          . exact Or.inr ⟨u,hu1,hu2,rT hz kf,hu⟩
  have hMpos:1≤ M.m8:=by unfold Zg.m8;have:Nonempty (Quotient M.m7):=⟨hl⟩;exact Nat.card_pos
  have hcomp_card:M'.m8=(M.m8 - 1)+Nat.card {c:Quotient M'.m7 // h7 c=hl}:=by
    have hrest:Nat.card {c:Quotient M.m7 // c≠hl}+1=M.m8:=by
      unfold Zg.m8
      have:Nat.card ({c:Quotient M.m7 // c≠hl} ⊕ Unit)=Nat.card {c:Quotient M.m7 // c≠hl}+1:=by rw [Nat.card_sum];simp
      rw [<- this]
      exact nCC ⟨Sum.elim Subtype.val (fun _=>hl),fun c=>if h:c=hl then Sum.inr () else Sum.inl ⟨c,h⟩,by rintro (⟨c,hc⟩ | ⟨⟩);simp [hc];simp,fun c=>by by_cases h:c=hl <;> simp [h]⟩
    have k7:{c:Quotient M'.m7 // h7 c≠hl} ≃ {c:Quotient M.m7 // c≠hl}:=
      Equiv.ofBijective (fun c=>⟨h7 c.1,c.2⟩) ⟨by
        rintro ⟨a,ha⟩ ⟨b,hb⟩ hab;apply sE
        induction a using Quotient.ind with | _ x=>
        induction b using Quotient.ind with | _ y=>
        have ku:x≠d:=fun h=>ha (qS (h ▸ rR));have kt:x≠d':=fun h=>ha (qS (h ▸ rS (Or.inl (M.α_invol d).symm)))
        refine qS ((hy x y (qE (cA Subtype.val hab)) ku kt).elim
          (fun ⟨_,_,h⟩=>h) (fun ⟨u,_,_,hxu,hu⟩=>absurd ?_ ha))
        rw [cA h7 (qS hxu)]
        exact qS (hu.elim (fun h=>M.m6.symm (M.m5 h))
          (fun h=>M.m6.symm (rT
            (rS (Or.inl rfl)) (M.m5 h)))),
      by rintro ⟨c,hc⟩;induction c using Quotient.ind with | _ x=>exact ⟨⟨Quotient.mk M'.m7 x,hc⟩,rfl⟩⟩
    have k5:M'.m8=Nat.card {c:Quotient M'.m7 // h7 c≠hl}+
        Nat.card {c:Quotient M'.m7 // h7 c=hl}:=by
      unfold Zg.m8;rw [<- Nat.card_sum]
      exact nCC ⟨fun c=>if h:h7 c=hl then Sum.inr ⟨c,h⟩ else Sum.inl ⟨c,h⟩,Sum.elim Subtype.val Subtype.val,fun c=>by by_cases h:h7 c=hl <;> simp [h],by rintro (⟨c,hc⟩ | ⟨c,hc⟩) <;> simp [hc]⟩
    rw [k5,nCC k7];omega
  let q:D->Quotient M'.m7:=Quotient.mk M'.m7;let S:Finset (Quotient M'.m7):={q d,q d',q (M.σ d),q (M.σ d')}
  have h8:∀a u v,u≠d->u≠d'->v≠d->v≠d'->SameOrbit M.σ a u->SameOrbit M.σ a v->M'.m4 u v:=fun a u v hu1 hu2 kn km hau hav=>
    M'.m5 ((Zf (Za M.σ d) hu2 km).mpr
      ((Zf M.σ hu1 kn).mpr ((sO M.σ).trans
        ((sO M.σ).symm hau) hav)))
  have hfib_le:Nat.card {c:Quotient M'.m7 // h7 c=hl}≤ S.card:=by
    have k8:Nat.card {x:Quotient M'.m7 // x ∈ S}=S.card:=by simp
    rw [<- k8]
    refine Nat.card_le_card_of_injective (fun c=>⟨c.1,?_⟩)
      (fun a b h=>sE (cA (fun z:{x:Quotient M'.m7 // x ∈ S}=>z.1) h))
    rcases c with ⟨c,hc⟩;induction c using Quotient.ind with | _ x=>
    by_cases h1:x=d;· simp [S,q,h1]
    by_cases h2:x=d';· simp [S,q,h2]
    obtain ⟨u,hu1,hu2,hxu,hu⟩:=(hy x d (qE hc) h1 h2).resolve_left (fun h=>h.1 rfl);have kc:q x=q u:=qS hxu;change q x ∈ S;rw [kc]
    have ke:∀a b,(a=d/\b=d'\/a=d'/\b=d)->SameOrbit M.σ a u->
        q u=q (M.σ a)\/q u=q (M.σ b):=fun a b hab hau=>by
      have k3:M.σ a≠a:=fun h=>by
        obtain ⟨k,hk⟩:=(Z0 M.σ a u).mp hau
        have:∀k,(M.σ ^ k) a=a:=fun k=>by
          induction k with | zero=>simp | succ k ih=>rw [pSc,pM,ih,h]
        rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> [exact hu1 ((this k).symm.trans hk).symm;exact hu2 ((this k).symm.trans hk).symm]
      by_cases ho:M.σ a=b
      . right;have kf:SameOrbit M.σ b u:=(sO M.σ).trans ⟨-1,by rw [<- ho];simp⟩ hau
        have hg:M.σ b≠b:=fun h=>by
          obtain ⟨k,hk⟩:=(Z0 M.σ b u).mp kf
          have:∀k,(M.σ ^ k) b=b:=fun k=>by
            induction k with | zero=>simp | succ k ih=>rw [pSc,pM,ih,h]
          rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> [exact hu2 ((this k).symm.trans hk).symm;exact hu1 ((this k).symm.trans hk).symm]
        have hh:M.σ b≠a:=fun h=>by
          obtain ⟨k,hk⟩:=(Z0 M.σ a u).mp hau
          have kx:∀k,(M.σ ^ k) a=a\/(M.σ ^ k) a=b:=fun k=>by
            induction k with
            | zero=>exact Or.inl rfl
            | succ k ih=>
              rw [pSc,pM];rcases ih with ih | ih
              . exact Or.inr (by rw [ih,ho])
              . exact Or.inl (by rw [ih,h])
          rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases kx k with e | e
          . exact hu1 (hk.symm.trans e)
          . exact hu2 (hk.symm.trans e)
          . exact hu2 (hk.symm.trans e)
          . exact hu1 (hk.symm.trans e)
        rcases hab with ⟨ha',hb'⟩ | ⟨ha',hb'⟩
        . exact qS (h8 b u (M.σ b) hu1 hu2 (ha' ▸ hh) (hb' ▸ hg) kf ⟨1,by simp⟩)
        . exact qS (h8 b u (M.σ b) hu1 hu2 (hb' ▸ hg) (ha' ▸ hh) kf ⟨1,by simp⟩)
      . left;rcases hab with ⟨ha',hb'⟩ | ⟨ha',hb'⟩
        . exact qS (h8 a u (M.σ a) hu1 hu2 (ha' ▸ k3) (hb' ▸ ho) hau ⟨1,by simp⟩)
        . exact qS (h8 a u (M.σ a) hu1 hu2 (hb' ▸ ho) (ha' ▸ k3) hau ⟨1,by simp⟩)
    rcases hu with hu | hu
    . rcases ke d d' (Or.inl ⟨rfl,rfl⟩) hu with h | h <;> simp [S,h]
    . rcases ke d' d (Or.inr ⟨rfl,rfl⟩) hu with h | h <;> simp [S,h]
  have kg:∀{a b c e:Quotient M'.m7},({a,b,c,e}:Finset _).card≤ 4:=fun {a b c e}=>by
    have:=Finset.card_insert_le a {b,c,e};have:=Finset.card_insert_le b {c,e}
    have:=Finset.card_insert_le c {e};simp at*;omega
  have kh:∀{a b c:Quotient M'.m7},({a,b,c}:Finset _).card≤ 3:=fun {a b c}=>by
    have:=Finset.card_insert_le a {b,c};have:=Finset.card_insert_le b {c};simp at*;omega
  change 2*(numOrbits M.σ+numOrbits φ)+4*M'.m8+M'.m9≤ 
      2*(numOrbits M'.σ+numOrbits (M'.σ*M'.α))+4*M.m8+M.m9
  by_cases h1:M.σ d=d
  . by_cases h2:M.σ d'=d'
    . have kw:S.card≤ 2:=by
        have hf:S={q d,q d'}:=by ext z;simp [S,h1,h2]
        rw [hf];have:=Finset.card_insert_le (q d) {q d'};simp at*;omega
      have hi:numOrbits ψ=numOrbits φ+1:=Z7 φ h9 ⟨1,by simp [φ,d',pM,h2]⟩;omega
    . have k0:Za M.σ d d'=M.σ d':=by
        rw [Zc M.σ h9.symm,if_neg (fun h=>h9.symm (M.σ.injective (h.trans h1.symm)))]
      have hδ1:δ=1:=by simp [δ,h1,k0,h2]
      have k2:S.card≤ 3:=by
        have hf:S={q d,q d',q (M.σ d')}:=by ext z;simp [S,h1];tauto
        rw [hf];exact kh
      have hi:numOrbits ψ=numOrbits φ+1:=
        Z7 φ h9 ((sO φ).symm
          ⟨1,by simp [φ,d',pM,M.α_invol,h1]⟩)
      omega
  . by_cases h2:M.σ d'=d'
    . have hδ1:δ=1:=by simp [δ,h1,Zd M.σ h2]
      have k2:S.card≤ 3:=by
        have hf:S={q d,q d',q (M.σ d)}:=by ext z;simp [S,h2];tauto
        rw [hf];exact kh
      have hi:numOrbits ψ=numOrbits φ+1:=Z7 φ h9 ⟨1,by simp [φ,d',pM,h2]⟩;omega
    . by_cases ki:M.σ d=d'
      . by_cases k4:M.σ d'=d
        . have k0:Za M.σ d d'=d':=by rw [Zc M.σ h9.symm,if_pos k4,ki]
          have hδ1:δ=1:=by simp [δ,h1,k0]
          have kw:S.card≤ 2:=by
            have hf:S={q d,q d'}:=by ext z;simp [S,ki,k4];tauto
            rw [hf];have:=Finset.card_insert_le (q d) {q d'};simp at*;omega
          omega
        . have k0:Za M.σ d d'=M.σ d':=by rw [Zc M.σ h9.symm,if_neg k4]
          have hδ2:δ=2:=by simp [δ,h1,k0,h2]
          have k2:S.card≤ 3:=by
            have hf:S={q d,q d',q (M.σ d')}:=by ext z;simp [S,ki]
            rw [hf];exact kh
          omega
      . by_cases k4:M.σ d'=d
        . have k0:Za M.σ d d'=M.σ d:=by rw [Zc M.σ h9.symm,if_pos k4]
          have hδ2:δ=2:=by simp [δ,h1,k0,ki]
          have k2:S.card≤ 3:=by
            have hf:S={q d,q d',q (M.σ d)}:=by ext z;simp [S,k4];tauto
            rw [hf];exact kh
          omega
        ·
          have k0:Za M.σ d d'=M.σ d':=by rw [Zc M.σ h9.symm,if_neg k4]
          have hδ2:δ=2:=by simp [δ,h1,k0,h2]
          by_cases ks:M'.m4 (M.σ d) (M.σ d')
          . have ko:q (M.σ d)=q (M.σ d'):=qS ks
            have k2:S.card≤ 3:=by
              have hf:S={q d,q d',q (M.σ d')}:=by ext z;simp [S,ko]
              rw [hf];exact kh
            omega
          ·
            have hS4:S.card≤ 4:=kg
            have k6:SameOrbit φ d d':=by
              let A:Set D:={y:D | y≠d/\y≠d'/\M'.m4 (M.σ d) y}
              have hq:φ d' ∈ A:=by
                rw [show φ d'=M.σ d by simp [φ,d',pM,M.α_invol]]
                exact ⟨h1,ki,rR⟩
              have ht:∀y ∈ A,φ y ∈ A\/φ y=d:=by
                rintro y ⟨hy1,hy2,hxy⟩;have hα1:M.α y≠d:=fun h=>hy2 (by have h':=cA M.α h;rwa [M.α_invol] at h');have hα2:M.α y≠d':=fun h=>hy1 (M.α.injective h);have kb:eSw d (M.α d) y=y:=sW hy1 hy2
                have hx:M'.m4 (M.σ d) (M.α y):=rT hxy
                  (rS (Or.inl (by simp [M',Zg.ma,pM,kb])))
                by_cases kq:φ y=d
                . exact Or.inr kq
                . by_cases kp:φ y=d'
                  . exfalso;exact ks (rT hx
                      (h8 d' (M.α y) (M.σ d') hα1 hα2 k4 h2
                        ⟨-1,by rw [<- kp];simp [φ,pM]⟩ ⟨1,by simp⟩))
                  . exact Or.inl ⟨kq,kp,rT hx
                      (M'.m5 ((Zf (Za M.σ d) hα2 kp).mpr
                        ((Zf M.σ hα1 kq).mpr ⟨1,by rfl⟩)))⟩
              obtain ⟨m,hmpos,hmeq⟩:=Z1 φ d';have kj:∃k:ℕ,1≤ k/\(φ ^ k) d' ∉ A:=⟨m,hmpos,fun h=>h.2.1 hmeq⟩;let k:=Nat.find kj;have hj:(φ ^ k) d' ∉ A:=(Nat.find_spec kj).2
              have hk_gt1:1 < k:=by
                by_contra hle;have kv:k=1:=by have:=(Nat.find_spec kj).1;omega
                rw [kv,pow_one] at hj;exact hj hq
              have kd:(φ ^ (k - 1)) d' ∈ A:=by_contra fun hn=>Nat.find_min kj (by omega) ⟨by omega,hn⟩
              have hp:=ht ((φ ^ (k - 1)) d') kd
              rw [show φ ((φ ^ (k - 1)) d')=(φ ^ k) d' by rw [<- pM,<- pSc,Nat.sub_add_cancel (by omega)]] at hp
              exact (sO φ).symm ((Z0 φ d' d).mpr ⟨k,hp.resolve_left hj⟩)
            have hi:numOrbits ψ=numOrbits φ+1:=Z7 φ h9 k6;omega
private lemma Zg.me {D:Type*} [Finite D] (M:Zg D) :
    2*(numOrbits M.σ+numOrbits (M.σ*M.α))≤ M.m9+4*M.m8:=by
  classical
  suffices h:∀(n:ℕ) (M:Zg D),M.m9=n->2*(numOrbits M.σ+numOrbits (M.σ*M.α))≤ M.m9+4*M.m8 from
    h M.m9 M rfl
  intro n;induction n using Nat.strongRecOn with
  | ind n ih=>
    intro M hn
    by_cases h7:∀d:D,M.α d=d
    . have hV:numOrbits M.σ=Nat.card D:=by
        rw [show M.σ=1 from Equiv.ext fun d=>M.fix_imp d (h7 d)];unfold numOrbits
        exact (nCC (Equiv.ofBijective (Quotient.mk (orbitSetoid 1))
          ⟨fun _ _ h=>by obtain ⟨_,hk⟩:=qE h;simpa using hk,fun u=>by induction u using Quotient.ind with | _ d=>exact ⟨d,rfl⟩⟩)).symm
      have hF:numOrbits (M.σ*M.α)=Nat.card D:=by
        rw [show M.σ=1 from Equiv.ext fun d=>M.fix_imp d (h7 d),show M.α=1 from Equiv.ext h7,mul_one];unfold numOrbits
        exact (nCC (Equiv.ofBijective (Quotient.mk (orbitSetoid 1))
          ⟨fun _ _ h=>by obtain ⟨_,hk⟩:=qE h;simpa using hk,fun u=>by induction u using Quotient.ind with | _ d=>exact ⟨d,rfl⟩⟩)).symm
      have hC:M.m8=Nat.card D:=by
        unfold Zg.m8
        refine (nCC (Equiv.ofBijective (Quotient.mk M.m7) ⟨fun _ _ h=>?_,fun u=>by induction u using Quotient.ind with | _ d=>exact ⟨d,rfl⟩⟩)).symm
        have hab:=qE h;clear h
        induction hab with
        | refl=>rfl
        | tail _ hs ih=>subst ih;rcases hs with rfl | rfl <;> [exact (h7 _).symm;exact (M.fix_imp _ (h7 _)).symm]
      omega
    . push Not at h7;obtain ⟨d,hd⟩:=h7
      have:=M.mc hd;have:=M.md hd
      have:=ih _ (by omega) (M.ma d) rfl;omega
private lemma Zg.mf {D:Type*} [Finite D] [DecidableEq D]
    (M:Zg D) (hr:2*(numOrbits M.σ+numOrbits (M.σ*M.α))=M.m9+4*M.m8)
    (P:D->Prop) (hα:∀d,P d->P (M.α d)) :
    ∃M':Zg D,(∀d,P d->M'.α d=M.α d)/\(∀d,¬ P d->M'.α d=d)/\(∀x y,P x->P y->(SameOrbit M'.σ x y↔SameOrbit M.σ x y))/\(∀x,P x->∀k:ℕ,0 < k->P ((M.σ ^ k) x)->(∀j,0 < j->j < k->¬ P ((M.σ ^ j) x))->M'.σ x=(M.σ ^ k) x)/\
      2*(numOrbits M'.σ+numOrbits (M'.σ*M'.α))=M'.m9+4*M'.m8:=by
  classical
  have h9:∀(π:Pm D) (a:D),¬ P a->∀m:ℕ,∀x,x≠a->0 < m->P ((π ^ m) x)->(∀j,0 < j->j < m->¬ P ((π ^ j) x))->
      ∃m':ℕ,0 < m'/\((Za π a) ^ m') x=(π ^ m) x/\
        ∀j,0 < j->j < m'->¬ P (((Za π a) ^ j) x):=by
    intro π a hna m;induction m using Nat.strongRecOn with
    | ind m ihm=>
      intro x hxa hm0 hPm hmin
      by_cases h8:π x=a
      . have hm2:2≤ m:=by_contra fun h=>by
          have:m=1:=by omega
          subst this;rw [pow_one,h8] at hPm;exact hna hPm
        have h7:Za π a x=(π ^ 2) x:=by
          rw [Zc π hxa,if_pos h8,pow_two,pM,h8]
        by_cases h2:m=2
        . subst h2;exact ⟨1,Nat.zero_lt_one,by rw [pow_one,h7],fun _ h0 h1=>by omega⟩
        . have hne:(π ^ 2) x≠a:=fun h=>hxa (π.injective (h8.trans (by
            rw [pow_two,pM,h8] at h;exact h.symm)))
          obtain ⟨r,hr0,hreq,hrmin⟩:=ihm (m - 2) (by omega) ((π ^ 2) x) hne (by omega)
            (by rw [<- pM,<- pow_add,Nat.sub_add_cancel hm2];exact hPm)
            (fun j hj0 hjlt=>by rw [<- pM,<- pow_add];exact hmin (j+2) (by omega) (by omega))
          refine ⟨r+1,by omega,by rw [pow_succ,pM,h7,hreq,<- pM,<- pow_add,Nat.sub_add_cancel hm2],fun j hj0 hjlt=>?_⟩
          by_cases hi:j=1
          . subst hi;rw [pow_one,h7];exact hmin 2 (by omega) (by omega)
          . rw [show j=(j - 1)+1 by omega,pow_succ,pM,h7];exact hrmin (j - 1) (by omega) (by omega)
      . have h7:Za π a x=π x:=by rw [Zc π hxa,if_neg h8]
        by_cases h1:m=1
        . subst h1;exact ⟨1,Nat.zero_lt_one,by rw [pow_one,pow_one,h7],fun _ h0 h1=>by omega⟩
        . obtain ⟨r,hr0,hreq,hrmin⟩:=ihm (m - 1) (by omega) (π x) h8 (by omega)
            (by rw [show π x=(π ^ 1) x by simp,<- pM,<- pow_add,Nat.sub_add_cancel (by omega)];exact hPm)
            (fun j hj0 hjlt=>by rw [show π x=(π ^ 1) x by simp,<- pM,<- pow_add];exact hmin (j+1) (by omega) (by omega))
          refine ⟨r+1,by omega,by rw [pow_succ,pM,h7,hreq,show π x=(π ^ 1) x by simp,<- pM,<- pow_add,Nat.sub_add_cancel (by omega)],fun j hj0 hjlt=>?_⟩
          by_cases hi:j=1
          . subst hi;rw [pow_one,h7];exact hmin 1 (by omega) (by omega)
          . rw [show j=(j - 1)+1 by omega,pow_succ,pM,h7];exact hrmin (j - 1) (by omega) (by omega)
  suffices h:∀(n:ℕ) (X:Zg D),Nat.card {d:D // X.α d≠d/\¬ P d}=n->(∀d,P d->X.α d=M.α d)->(∀x y,P x->P y->(SameOrbit X.σ x y↔SameOrbit M.σ x y))->(∀x,P x->∀k:ℕ,0 < k->P ((M.σ ^ k) x)->(∀j,0 < j->j < k->¬ P ((M.σ ^ j) x))->∃m:ℕ,0 < m/\(X.σ ^ m) x=(M.σ ^ k) x/\∀j,0 < j->j < m->¬ P ((X.σ ^ j) x))->2*(numOrbits X.σ+numOrbits (X.σ*X.α))=X.m9+4*X.m8->
      ∃M':Zg D,(∀d,P d->M'.α d=M.α d)/\(∀d,¬ P d->M'.α d=d)/\(∀x y,P x->P y->(SameOrbit M'.σ x y↔SameOrbit M.σ x y))/\(∀x,P x->∀k:ℕ,0 < k->P ((M.σ ^ k) x)->(∀j,0 < j->j < k->¬ P ((M.σ ^ j) x))->M'.σ x=(M.σ ^ k) x)/\2*(numOrbits M'.σ+numOrbits (M'.σ*M'.α))=M'.m9+4*M'.m8 from
    h _ M rfl (fun _ _=>rfl) (fun _ _ _ _=>Iff.rfl) (fun _ _ k hk _ hmin=>⟨k,hk,rfl,hmin⟩) hr
  intro n;induction n using Nat.strongRecOn with
  | ind n ih=>
    intro X hn hαX horbX hhitX hplX
    by_cases hc:∃d:D,X.α d≠d/\¬ P d
    . obtain ⟨d,hd,hnd⟩:=hc;let d':=X.α d;let X':=X.ma d;have ha:¬ P d':=fun hp=>hnd (by have:=hα d' hp;rw [<- hαX d' hp,X.α_invol] at this;exact this)
      have hg:2*(numOrbits X'.σ+numOrbits (X'.σ*X'.α))=X'.m9+4*X'.m8:=by
        have h1:=X'.me;have h2:=X.md hd;dsimp only [X'] at h1 ⊢;omega
      have ht:Nat.card {u:D // X'.α u≠u/\¬ P u} < n:=by
        rw [<- hn]
        have hsum:Nat.card ({u:D // X'.α u≠u/\¬ P u} ⊕ Unit)=Nat.card {u:D // X'.α u≠u/\¬ P u}+1:=by rw [Nat.card_sum];simp
        have hle:=Nat.card_le_card_of_injective
          (Sum.elim (fun u:{u:D // X'.α u≠u/\¬ P u}=>(⟨u.1,by
              by_cases h1:u.1=d
              . exfalso;apply u.2.1;rw [h1];simp [X',Zg.ma,pM,X.α_invol]
              . by_cases h2:u.1=d'
                . exfalso;apply u.2.1;rw [h2];simp [X',Zg.ma,pM,d']
                . have hu:=u.2.1;have hh:eSw d (X.α d) u.1=u.1:=sW h1 h2;simp only [X',Zg.ma,pM,hh] at hu;exact hu,u.2.2⟩:{u:D // X.α u≠u/\¬ P u}))
            (fun _:Unit=>(⟨d,hd,hnd⟩:{u:D // X.α u≠u/\¬ P u}))) (by
              rintro (a | ⟨⟩) (b | ⟨⟩) h
              . exact cA Sum.inl (sE (cA (fun z:{u:D // X.α u≠u/\¬ P u}=>z.1) h))
              . exfalso;apply a.2.1;rw [show a.1=d from cA (fun z:{u:D // X.α u≠u/\¬ P u}=>z.1) h];simp [X',Zg.ma,pM,X.α_invol]
              . exfalso;apply b.2.1;rw [show b.1=d from (cA (fun z:{u:D // X.α u≠u/\¬ P u}=>z.1) h).symm];simp [X',Zg.ma,pM,X.α_invol]
              . rfl)
        omega
      refine ih _ ht X' rfl (fun u hu=>?_) (fun x y hx hy=>?_) (fun x hx k hk0 hPk hmin=>?_) hg
      . have h1:u≠d:=fun h=>hnd (h ▸ hu);have h2:u≠d':=fun h=>ha (h ▸ hu);have hh:eSw d (X.α d) u=u:=sW h1 h2;simp only [X',Zg.ma,pM,hh];exact hαX u hu
      . have ho:x≠d':=fun h=>ha (h ▸ hx);have hj:y≠d':=fun h=>ha (h ▸ hy);have hq:x≠d:=fun h=>hnd (h ▸ hx);have hl:y≠d:=fun h=>hnd (h ▸ hy);change SameOrbit (Za (Za X.σ d) d') x y↔_;rw [Zf _ ho hj,Zf _ hq hl,horbX x y hx hy]
      . obtain ⟨m1,hm10,hm1eq,hm1min⟩:=hhitX x hx k hk0 hPk hmin
        obtain ⟨m2,hm20,hm2eq,hm2min⟩:=h9 X.σ d hnd m1 x (fun h=>hnd (h ▸ hx)) hm10 (hm1eq.symm ▸ hPk) hm1min
        obtain ⟨m3,hm30,hm3eq,hm3min⟩:=h9 (Za X.σ d) d' ha m2 x (fun h=>ha (h ▸ hx))
          hm20 (hm2eq.symm ▸ hm1eq.symm ▸ hPk) hm2min
        exact ⟨m3,hm30,hm3eq.trans (hm2eq.trans hm1eq),hm3min⟩
    . have hf:∀u,¬ P u->X.α u=u:=fun u hu=>by_contra fun h=>hc ⟨u,h,hu⟩
      refine ⟨X,hαX,hf,horbX,fun x hx k hk0 hPk hmin=>?_,hplX⟩
      obtain ⟨m,hm0,hmeq,hmmin⟩:=hhitX x hx k hk0 hPk hmin
      have hs:m=1:=by_contra fun hne=>by
        have hb:¬ P (X.σ x):=by simpa using hmmin 1 (by omega) (by omega)
        have hz:X.σ (X.σ x)=X.σ x:=X.fix_imp _ (hf _ hb);have heq:X.σ x=x:=X.σ.injective hz;exact hb (heq.symm ▸ hx)
      rw [hs,pow_one] at hmeq;exact hmeq
private structure Zh (D:Type*) [Finite D] extends Zg D where
  α_fpfree:∀d,α d≠d
  root:D
  connected:∀d₁ d₂:D,toZg.m4 d₁ d₂
  planar:2*(numOrbits σ+numOrbits (σ*α))=Nat.card D+4
private def Zi {m:ℕ} (M:LM m):Zh (Fin (2*m)) where
  α:=M.α;σ:=M.σ;α_invol:=M.α_invol;fix_imp:=fun d h=>absurd h (M.α_fpfree d)
  α_fpfree:=M.α_fpfree;root:=rootDart M;connected:=M.connected
  planar:=by have:=Nat.card_fin (2*m);have:=M.planar;omega
private lemma Zh.mg {D:Type*} [Finite D] (A:Zh D) :
    2*(numOrbits A.σ+numOrbits (A.σ*A.α))=A.toZg.m9+4*A.toZg.m8:=by
  have h7:A.toZg.m9=Nat.card D:=nCC ⟨Subtype.val,fun d=>⟨d,A.α_fpfree d⟩,fun _=>rfl,fun _=>rfl⟩
  have hC:A.toZg.m8=1:=by
    unfold Zg.m8
    have:Nonempty (Quotient A.toZg.m7):=⟨Quotient.mk _ A.root⟩
    have:Subsingleton (Quotient A.toZg.m7):=⟨fun u v=>by
      induction u using Quotient.ind with | _ a=>
      induction v using Quotient.ind with | _ b=>exact qS (A.connected a b)⟩
    exact Nat.card_unique
  rw [h7,hC,mul_one];exact A.planar
private def Zh.Iso {h8 h7:Type*} [Finite h8] [Finite h7]
    (ha:Zh h8) (h9:Zh h7):Prop:=
  ∃e:h8 ≃ h7,e ha.root=h9.root/\(∀d,e (ha.α d)=h9.α (e d))/\(∀d,e (ha.σ d)=h9.σ (e d))
private lemma Zh.mh {hi hh:Type*} [Finite hi] [Finite hh]
    (h7:Zh hi) (ha:Zh hh) {h9 h8:hi ≃ hh}
    (hl:h9 h7.root=ha.root) (hg:∀d,h9 (h7.α d)=ha.α (h9 d)) (hc:∀d,h9 (h7.σ d)=ha.σ (h9 d))
    (hj:h8 h7.root=ha.root) (hf:∀d,h8 (h7.α d)=ha.α (h8 d)) (hb:∀d,h8 (h7.σ d)=ha.σ (h8 d)) :
    h9=h8:=by
  ext d
  induction h7.connected h7.root d with
  | refl=>exact hl.trans hj.symm
  | tail _ hs ih=>rcases hs with rfl | rfl <;> [rw [hg,hf,ih];rw [hc,hb,ih]]
private def Zh.mi {D:Type*} [Finite D] {m:ℕ}
    (A:Zh D) (hm:0 < m) (e:D ≃ Fin (2*m)) (_hroot:e A.root=⟨0,by omega⟩) :
    LM m where
  hm:=hm;α:=e.symm.trans (A.α.trans e);σ:=e.symm.trans (A.σ.trans e)
  α_invol:=fun d=>by simp [A.α_invol]
  α_fpfree:=fun d h=>A.α_fpfree (e.symm d) (e.injective (by simpa using h))
  connected:=fun d₁ d₂=>by
    have h7:∀a b:D,A.toZg.m4 a b->
        RT (fun x y=>y=(e.symm.trans (A.α.trans e)) x\/y=(e.symm.trans (A.σ.trans e)) x)
          (e a) (e b):=fun a b hab=>by
      induction hab with
      | refl=>exact rR
      | tail _ hstep ih=>
        refine rT ih (rS ?_);rcases hstep with rfl | rfl <;> [exact Or.inl (by simp);exact Or.inr (by simp)]
    simpa using h7 (e.symm d₁) (e.symm d₂) (A.connected (e.symm d₁) (e.symm d₂))
  planar:=by
    have hcard:Nat.card D=2*m:=by rw [nCC e,Nat.card_fin]
    have hv:=(Z4 e A.σ (e.symm.trans (A.σ.trans e)) (fun _=>by simp)).symm
    have hf:=(Z4 e (A.σ*A.α)
      ((e.symm.trans (A.σ.trans e))*(e.symm.trans (A.α.trans e)))
      (fun _=>by simp [pM])).symm
    have hp:=A.planar;omega
private lemma Zh.mj {D:Type*} [Finite D] {m:ℕ}
    (A:Zh D) (hcard:Nat.card D=2*m) :
    ∃(hm:0 < m) (e:D ≃ Fin (2*m)),e A.root=⟨0,by omega⟩:=by
  have:Nonempty D:=⟨A.root⟩
  have hpos:0 < Nat.card D:=Nat.card_pos
  have hm:0 < m:=by omega
  have:Fintype D:=Fintype.ofFinite D
  let e0:D ≃ Fin (2*m):=Fintype.equivFinOfCardEq (by rwa [<- Nat.card_eq_fintype_card]);exact ⟨hm,e0.trans (eSw (e0 A.root) ⟨0,by omega⟩),by simp⟩
private noncomputable def Zh.ml {D:Type*} [Finite D] {m:ℕ}
    (A:Zh D) (h7:Nat.card D=2*m):RM m:=
  let h:=A.mj h7
  Quotient.mk (mapIsoSetoid m) (A.mi h.choose h.choose_spec.choose h.choose_spec.choose_spec)
private lemma Zh.mm {D:Type*} [Finite D] {m:ℕ}
    (A:Zh D) (h7:Nat.card D=2*m) (hm:0 < m)
    (e:D ≃ Fin (2*m)) (h8:e A.root=⟨0,by omega⟩) :
    A.ml h7=Quotient.mk (mapIsoSetoid m) (A.mi hm e h8):=by
  unfold Zh.ml;apply qS
  refine ⟨(A.mj h7).choose_spec.choose.symm.trans e,?_,fun _=>by simp [Zh.mi],fun _=>by simp [Zh.mi]⟩
  change e ((A.mj h7).choose_spec.choose.symm ⟨0,_⟩)=⟨0,_⟩
  exact (congrArg (fun z=>e ((A.mj h7).choose_spec.choose.symm z))
    (A.mj h7).choose_spec.choose_spec.symm).trans (by rw [eS,h8])
private lemma Zh.mn {hi hh:Type*} [Finite hi] [Finite hh] {m:ℕ}
    (ha:Zh hi) (h9:Zh hh) (hg:Nat.card hi=2*m) (hf:Nat.card hh=2*m) :
    ha.ml hg=h9.ml hf↔ha.Iso h9:=by
  obtain ⟨hm,h7,hb⟩:=ha.mj hg;obtain ⟨_,h8,hc⟩:=h9.mj hf;rw [ha.mm hg hm h7 hb,h9.mm hf hm h8 hc];constructor
  . intro hq;obtain ⟨π,hπ0,hπα,hπσ⟩:=qE hq;refine ⟨h7.trans (π.trans h8.symm),?_,?_,?_⟩
    . change h8.symm (π (h7 ha.root))=h9.root;rw [hb];change h8.symm (π (rootDart (ha.mi hm h7 hb)))=h9.root;rw [hπ0];change h8.symm ⟨0,_⟩=h9.root;rw [<- hc,eS]
    . intro d;change h8.symm (π (h7 (ha.α d)))=h9.α (h8.symm (π (h7 d)))
      have:=hπα (h7 d);simp only [Zh.mi,Equiv.trans_apply,eS] at this
      rw [this,eS]
    . intro d;change h8.symm (π (h7 (ha.σ d)))=h9.σ (h8.symm (π (h7 d)))
      have:=hπσ (h7 d);simp only [Zh.mi,Equiv.trans_apply,eS] at this
      rw [this,eS]
  . rintro ⟨f,hfr,hfα,hfσ⟩;apply qS
    refine ⟨h7.symm.trans (f.trans h8),?_,fun _=>by simp [Zh.mi,hfα],fun _=>by simp [Zh.mi,hfσ]⟩
    change h8 (f (h7.symm ⟨0,_⟩))=⟨0,_⟩;exact (congrArg (fun z=>h8 (f (h7.symm z))) hb.symm).trans (by rw [eS,hfr,hc])
private lemma Zj {m:ℕ} (M:LM m) :
    (Zi M).ml (Nat.card_fin (2*m))=Quotient.mk (mapIsoSetoid m) M:=by
  rw [(Zi M).mm (Nat.card_fin (2*m)) M.hm (Equiv.refl _) rfl];exact qS ⟨1,rfl,fun _=>rfl,fun _=>rfl⟩
private lemma Zk:blockCount 1=2:=by
  let s:Pm (Fin 2):=eSw 0 1;have hc:s 0=1:=Equiv.swap_apply_left 0 1;have hb:s 1=0:=Equiv.swap_apply_right 0 1
  have hf:∀d:Fin 2,s (s d)=d:=fun d=>by fin_cases d <;> simp [s]
  have hh:∀d:Fin 2,s d≠d:=fun d=>by fin_cases d <;> decide
  have ha:numOrbits (1:Pm (Fin 2))=2:=by
    calc numOrbits (1:Pm (Fin 2))
        =Nat.card (Fin 2):=(nCC (Equiv.ofBijective (Quotient.mk (orbitSetoid (1:Pm (Fin 2))))
            ⟨fun _ _ h=>by obtain ⟨_,hk⟩:=qE h;simpa using hk,fun u=>by induction u using Quotient.ind with | _ d=>exact ⟨d,rfl⟩⟩)).symm
      _=2:=Nat.card_fin 2
  have h9:numOrbits s=1:=by
    unfold numOrbits
    have:Nonempty (OrbitSet s):=⟨Quotient.mk _ 0⟩
    have:Subsingleton (OrbitSet s):=⟨fun u v=>by
      induction u using Quotient.ind with | _ a=>
      induction v using Quotient.ind with | _ b=>
      apply qS
      fin_cases a <;> fin_cases b
      . exact ⟨0,rfl⟩
      . exact ⟨1,by simpa using hc⟩
      . exact ⟨1,by simpa using hb⟩
      . exact ⟨0,rfl⟩⟩
    exact Nat.card_unique
  let h7:LM 1:=
    { hm:=Nat.zero_lt_one,α:=s,σ:=1,α_invol:=hf,α_fpfree:=hh
      connected:=fun a b=>by
        fin_cases a <;> fin_cases b
        . exact rR
        . exact rS (Or.inl hc.symm)
        . exact rS (Or.inl hb.symm)
        . exact rR
      planar:=by rw [one_mul,ha,h9] }
  let h8:LM 1:=
    { hm:=Nat.zero_lt_one,α:=s,σ:=s,α_invol:=hf,α_fpfree:=hh
      connected:=fun a b=>by
        fin_cases a <;> fin_cases b
        . exact rR
        . exact rS (Or.inl hc.symm)
        . exact rS (Or.inl hb.symm)
        . exact rR
      planar:=by
        have hi:s*s=1:=Equiv.ext fun d=>hf d;rw [hi,h9,ha] }
  have hne:Quotient.mk (mapIsoSetoid 1) h7≠Quotient.mk (mapIsoSetoid 1) h8:=fun h=>by
    obtain ⟨π,_,_,hσ⟩:=qE h;have heq:=Z4 π h7.σ h8.σ hσ;change numOrbits (1:Pm (Fin 2))=numOrbits s at heq;omega
  have hg:∀M:LM 1,M=h7\/M=h8:=fun M=>by
    have hα:M.α=s:=Equiv.ext fun d=>by
      fin_cases d
      . have h0:=M.α_fpfree 0;rcases Fin.eq_zero_or_eq_succ (M.α 0) with h | ⟨j,h⟩
        . exact absurd h h0
        . fin_cases j;exact h.trans hc.symm
      . have h1:=M.α_fpfree 1;rcases Fin.eq_zero_or_eq_succ (M.α 1) with h | ⟨j,h⟩
        . exact h.trans hb.symm
        . fin_cases j;exact absurd h h1
    have hσ:M.σ=1\/M.σ=s:=by
      rcases Fin.eq_zero_or_eq_succ (M.σ 0) with h0 | ⟨j0,h0⟩
      . left;apply Equiv.ext;intro d;fin_cases d
        . exact h0
        . rcases Fin.eq_zero_or_eq_succ (M.σ 1) with h1 | ⟨j1,h1⟩
          . exact absurd (M.σ.injective (h0.trans h1.symm)) (by decide)
          . fin_cases j1;exact h1
      . fin_cases j0;right;apply Equiv.ext;intro d;fin_cases d
        . exact h0.trans hc.symm
        . rcases Fin.eq_zero_or_eq_succ (M.σ 1) with h1 | ⟨j1,h1⟩
          . exact h1.trans hb.symm
          . fin_cases j1;exact absurd (M.σ.injective (h0.trans h1.symm)) (by decide)
    rcases hσ with hσ | hσ
    . left;cases M;congr
    . right;cases M;congr
  classical
  unfold blockCount
  have:Nat.card Bool=2:=by simp
  rw [<- this]
  refine nCC (Equiv.symm ⟨
    fun b=>if b then ⟨Quotient.mk _ h7,Or.inl rfl⟩ else ⟨Quotient.mk _ h8,Or.inl rfl⟩,
    fun x=>decide (x.1=Quotient.mk _ h7),
    fun b=>by cases b <;> simp [hne.symm],
    fun ⟨x,_⟩=>by
      induction x using Quotient.ind with | _ M=>
      rcases hg M with rfl | rfl <;> apply sE <;> simp [hne.symm]⟩)
private lemma Zl {m:ℕ} (M:LM m) :
    (underlyingGraph M).Connected:=by
  have:Nonempty (Vertex M):=⟨vertexOf M (rootDart M)⟩
  refine ⟨fun u v=>?_⟩
  induction u using Quotient.ind with | _ a=>
  induction v using Quotient.ind with | _ b=>
  have hc:=M.connected a b
  induction hc with
  | refl=>exact sR _
  | @tail x y _ hs ih=>
    rcases hs with rfl | rfl
    . by_cases heq:vertexOf M x=vertexOf M (M.α x)
      . change (underlyingGraph M).Reachable (vertexOf M a) (vertexOf M (M.α x));rwa [<- heq]
      . exact ih.trans (aR ⟨heq,x,rfl,rfl⟩)
    . have hσ:vertexOf M x=vertexOf M (M.σ x):=qS ⟨1,by simp⟩;change (underlyingGraph M).Reachable (vertexOf M a) (vertexOf M (M.σ x));rwa [<- hσ]
private lemma Zm {V:Type*} [Finite V] (G:SimpleGraph V) (hG:G.Connected)
    {h8 hh:V} (huv:G.Adj h8 hh) :
    let hf:V->V->Prop:=fun c x=>
      x≠c/\∀z,(z=h8\/z=hh)->z≠c->∀(hx:x≠c) (hz:z≠c),¬ (G.induce {w | w≠c}).Reachable ⟨x,hx⟩ ⟨z,hz⟩
    let VK:Set V:={x | ∀c,¬ hf c x}
    h8 ∈ VK/\hh ∈ VK/\
    (∀y,y ∉ VK->∃c ∈ VK,hf c y)/\
    (∀c x y,hf c x->G.Adj x y->y≠c->hf c y)/\
    (∀c x,hf c x->x ∉ VK)/\
    (∀w ∈ VK,((G.induce VK).induce {x:VK | x.1≠w}).Connected):=by
  classical
  intro hf VK;have k8:h8≠hh:=huv.ne
  have h7:∀c,¬ hf c h8/\¬ hf c hh:=fun c=>
    ⟨fun h=>h.2 h8 (Or.inl rfl) h.1 h.1 h.1 (sR _),fun h=>h.2 hh (Or.inr rfl) h.1 h.1 h.1 (sR _)⟩
  have k5:h8 ∈ VK:=fun c=>(h7 c).1;have k4:hh ∈ VK:=fun c=>(h7 c).2
  have kp:∀c x y,hf c x->G.Adj x y->y≠c->hf c y:=fun c x y hx hxy hyc=>
    ⟨hyc,fun z hz ki _ hz' hr=>by
      have hj:(G.induce {w | w≠c}).Adj ⟨x,hx.1⟩ ⟨y,hyc⟩:=hxy;exact hx.2 z hz ki hx.1 hz' ((aR hj).trans hr)⟩
  have h9:∀c x,hf c x->x ∉ VK:=fun c x h hvk=>hvk c h
  have k0:∀c c',hf c' c->¬ hf c c'/\∀x,hf c x->hf c' x:=fun c c' hcc'=>by
    have hi:c≠h8:=fun h=>(h7 c').1 (h ▸ hcc');have ke:c≠hh:=fun h=>(h7 c').2 (h ▸ hcc')
    have hn:¬ hf c c':=fun hc'c=>by
      obtain ⟨w⟩:=hG.preconnected c h8;let p:=w.toPath
      have kf:∀v ∈ p.1.support,¬ hf c v:=by
        intro v hv hsep;let k7:=p.1.dropUntil v hv
        have hq:c ∉ k7.support:=by
          intro hcin
          have kt:=p.2.support_nodup;have kq:=p.1.take_spec hv;have ks:=Walk.support_append (p.1.takeUntil v hv) k7;rw [kq] at ks;have kx:v≠c:=hsep.1
          have k1:c ∈ k7.support.tail:=by
            rcases h:k7.support with _ | ⟨hd,tl⟩
            . simp [h] at hcin
            . have v0:hd=v:=by
                have:=Walk.head_support k7;simp [h] at this;exact this
              rw [h] at hcin;simp only [List.mem_cons] at hcin
              exact hcin.resolve_left (v0 ▸ kx.symm)
          rw [ks] at kt;have kl:c ∈ (p.1.takeUntil v hv).support:=Walk.start_mem_support _;exact (List.nodup_append.mp kt).2.2 c kl c k1 rfl
        have hp:(G.induce {x | x≠c}).Reachable ⟨v,hsep.1⟩ ⟨h8,hi.symm⟩:=by
          have:∀{a b:V} (q:G.Walk a b),c ∉ q.support->
              ∀(ha:a≠c) (hb:b≠c),(G.induce {x | x≠c}).Reachable ⟨a,ha⟩ ⟨b,hb⟩:=by
            intro a b q;induction q with
            | nil=>intro _ _ _;exact sR _
            | @cons a b d hj q' ih=>
              intro hnc ha hd;have kd:b≠c:=fun h=>hnc (mC _ (h ▸ Walk.start_mem_support q'));have k6:c ∉ q'.support:=fun h=>hnc (mC _ h);have ho:(G.induce {x | x≠c}).Adj ⟨a,ha⟩ ⟨b,kd⟩:=hj;exact (aR ho).trans (ih k6 kd hd)
          exact this k7 hq hsep.1 hi.symm
        exact hsep.2 h8 (Or.inl rfl) hi.symm hsep.1 hi.symm hp
      have k2:c' ∉ p.1.support:=fun h=>kf c' h hc'c;have hg:h8≠c':=fun h=>(h7 c).1 (h ▸ hc'c)
      have hp:(G.induce {x | x≠c'}).Reachable ⟨c,hcc'.1⟩ ⟨h8,hg⟩:=by
        have:∀{a b:V} (q:G.Walk a b),c' ∉ q.support->
            ∀(ha:a≠c') (hb:b≠c'),(G.induce {x | x≠c'}).Reachable ⟨a,ha⟩ ⟨b,hb⟩:=by
          intro a b q;induction q with
          | nil=>intro _ _ _;exact sR _
          | @cons a b d hj q' ih=>
            intro hnc ha hd;have kd:b≠c':=fun h=>hnc (mC _ (h ▸ Walk.start_mem_support q'));have k6:c' ∉ q'.support:=fun h=>hnc (mC _ h);have ho:(G.induce {x | x≠c'}).Adj ⟨a,ha⟩ ⟨b,kd⟩:=hj;exact (aR ho).trans (ih k6 kd hd)
        exact this p.1 k2 hcc'.1 hg
      exact hcc'.2 h8 (Or.inl rfl) hg hcc'.1 hg hp
    refine ⟨hn,fun x hx=>?_⟩;have ko:x≠c':=fun h=>hn (h ▸ hx);refine ⟨ko,fun z hz hzc' hx' hz' hr=>?_⟩;obtain ⟨w⟩:=hr
    have ki:z≠c:=fun h=>by
      rcases hz with rfl | rfl <;> [exact hi h.symm;exact ke h.symm]
    by_cases kv:(⟨c,hcc'.1⟩:{v | v≠c'}) ∈ w.support
    . exact hcc'.2 z hz hzc' hcc'.1 hz' ⟨w.dropUntil ⟨c,hcc'.1⟩ kv⟩
    . have:∀{a b:{v | v≠c'}} (q:(G.induce {v | v≠c'}).Walk a b),(⟨c,hcc'.1⟩:{v | v≠c'}) ∉ q.support->
          ∀(ha:a.1≠c) (hb:b.1≠c),(G.induce {v | v≠c}).Reachable ⟨a.1,ha⟩ ⟨b.1,hb⟩:=by
        intro a b q;induction q with
        | nil=>intro _ _ _;exact sR _
        | @cons a b d hj q' ih=>
          intro hnc ha hd
          have kd:b.1≠c:=fun h=>hnc (mC _
            ((show (⟨c,hcc'.1⟩:{v | v≠c'})=b from sE h.symm) ▸ Walk.start_mem_support q'))
          have k6:(⟨c,hcc'.1⟩:{v | v≠c'}) ∉ q'.support:=fun h=>hnc (mC _ h);have ho:(G.induce {v | v≠c}).Adj ⟨a.1,ha⟩ ⟨b.1,kd⟩:=hj;exact (aR ho).trans (ih k6 kd hd)
      exact hx.2 z hz ki hx.1 ki (this w kv hx.1 ki)
  have hs:∀y,y ∉ VK->∃c ∈ VK,hf c y:=fun y hy=>by
    have:Fintype V:=Fintype.ofFinite V
    have hne:(Finset.univ.filter (fun c:V=>hf c y)).Nonempty:=by
      have:∃c,hf c y:=by by_contra hc;push Not at hc;exact hy hc
      obtain ⟨c,hc⟩:=this;exact ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ c,hc⟩⟩
    obtain ⟨c,hc_mem,hc_max⟩:=Finset.exists_max_image (Finset.univ.filter (fun c:V=>hf c y))
      (fun c=>(Finset.univ.filter (fun x:V=>hf c x)).card) hne
    have ku:hf c y:=(Finset.mem_filter.mp hc_mem).2;refine ⟨c,?_,ku⟩;intro c' hcc';obtain ⟨_,hsub⟩:=k0 c c' hcc';have ka:c' ∈ Finset.univ.filter (fun c:V=>hf c y):=Finset.mem_filter.mpr ⟨Finset.mem_univ c',hsub y ku⟩
    have ky:Finset.univ.filter (fun x:V=>hf c x) ⊂ Finset.univ.filter (fun x:V=>hf c' x):=by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx=>
        Finset.mem_filter.mpr ⟨Finset.mem_univ x,hsub x (Finset.mem_filter.mp hx).2⟩,fun heq=>?_⟩
      have kc:c ∈ Finset.univ.filter (fun x:V=>hf c' x):=Finset.mem_filter.mpr ⟨Finset.mem_univ c,hcc'⟩;rw [<- heq] at kc;exact (Finset.mem_filter.mp kc).2.1 rfl
    exact absurd (Finset.card_lt_card ky) (not_lt.mpr (hc_max c' ka))
  refine ⟨k5,k4,hs,kp,h9,fun w hw=>?_⟩
  have hu:∀(kg:ℕ) (a b:{v:V | v≠w}) (p:(G.induce {v:V | v≠w}).Walk a b),p.length=kg->∀(ha:a.1 ∈ VK) (hb:b.1 ∈ VK),
      ((G.induce VK).induce {x:VK | x.1≠w}).Reachable ⟨⟨a.1,ha⟩,a.2⟩ ⟨⟨b.1,hb⟩,b.2⟩:=by
    intro kg;induction kg using Nat.strongRecOn with
    | ind kg ih=>
      intro a b p hlen ha hb
      cases p with
      | nil=>exact sR _
      | @cons a d b hj p'=>
        by_cases hd:d.1 ∈ VK
        . have h1:((G.induce VK).induce {x:VK | x.1≠w}).Adj
              ⟨⟨a.1,ha⟩,a.2⟩ ⟨⟨d.1,hd⟩,d.2⟩:=hj
          exact (aR h1).trans (ih p'.length (by simp [<- hlen]) d b p' rfl hd hb)
        . obtain ⟨c,hcVK,hcd⟩:=hs d.1 hd
          have v2:a.1=c:=by_contra fun hne=>h9 c a.1 (kp c d.1 a.1 hcd hj.symm hne) ha
          have km:a ∈ p'.support:=by
            have ht:∀{x y:{v:V | v≠w}} (q:(G.induce {v:V | v≠w}).Walk x y),
                hf c x.1->¬ hf c y.1->a ∈ q.support:=by
              intro x y q;induction q with
              | nil=>intro h1 h2;exact absurd h1 h2
              | @cons x y z hxy q' ihq=>
                intro hx hz
                by_cases hy:y.1=c
                . exact mC _ (sE (hy.trans v2.symm) ▸ Walk.start_mem_support q')
                . exact mC _ (ihq (kp c x.1 y.1 hx hxy hy) hz)
            exact ht p' hcd (fun h=>h9 c b.1 h hb)
          let k7:=p'.dropUntil a km
          have kz:k7.length < kg:=by
            have hle:=Walk.length_dropUntil_le_length p' km;simp [<- hlen];omega
          exact ih k7.length kz a b k7 rfl ha hb
  have kw:∃hl:V,(hl=h8\/hl=hh)/\hl≠w:=
    if h:h8=w then ⟨hh,Or.inr rfl,h ▸ k8.symm⟩ else ⟨h8,Or.inl rfl,h⟩
  obtain ⟨hl,hz0_uv,hz0_ne⟩:=kw;have k3:hl ∈ VK:=hz0_uv.elim (fun h=>h ▸ k5) (fun h=>h ▸ k4)
  have:Nonempty {x:VK | x.1≠w}:=⟨⟨⟨hl,k3⟩,hz0_ne⟩⟩
  refine ⟨fun x y=>?_⟩
  have kk:∀x:{v:VK | v.1≠w},
      ((G.induce VK).induce {v:VK | v.1≠w}).Reachable x ⟨⟨hl,k3⟩,hz0_ne⟩:=by
    rintro ⟨⟨x,hxVK⟩,hxw⟩;have k9:¬ hf w x:=hxVK w
    have v1:∃(z:V) (kh:z≠w),(z=h8\/z=hh)/\
        (G.induce {v | v≠w}).Reachable ⟨x,hxw⟩ ⟨z,kh⟩:=by
      by_contra hc;push Not at hc
      exact k9 ⟨hxw,fun z hz kh _ hz' hr=>hc z kh hz hr⟩
    obtain ⟨z,kh,hz_uv,⟨p⟩⟩:=v1;have kj:z ∈ VK:=hz_uv.elim (fun h=>h ▸ k5) (fun h=>h ▸ k4);have kr:=hu p.length ⟨x,hxw⟩ ⟨z,kh⟩ p rfl hxVK kj
    by_cases kn:z=hl
    . convert kr using 1;exact sE (sE kn.symm)
    . have kb:G.Adj z hl:=by
        rcases hz_uv with rfl | rfl <;> rcases hz0_uv with rfl | rfl
        . exact absurd rfl kn
        . exact huv
        . exact huv.symm
        . exact absurd rfl kn
      exact kr.trans (aR kb)
  exact (kk x).trans (kk y).symm
private lemma Zn {n:ℕ} (M:LM n)
    {s t:ℕ} (hs:1≤ s) (ht:1≤ t)
    (a:Fin s->Fin (2*n)) (b:Fin t->Fin (2*n))
    (km:Function.Injective (fun x:(Fin s ⊕ Fin s) ⊕ (Fin t ⊕ Fin t)=>
      match x with
      | Sum.inl (Sum.inl i)=>a i
      | Sum.inl (Sum.inr i)=>M.α (a i)
      | Sum.inr (Sum.inl j)=>b j
      | Sum.inr (Sum.inr j)=>M.α (b j)))
    (h9:Unit ⊕ Fin (s - 1) ⊕ Fin (t - 1)->Vertex M)
    (h7:Function.Injective h9)
    (kp:∀i:Fin s,vertexOf M (a i)=
      if h:i.val=0 then h9 (Sum.inl ())
      else h9 (Sum.inr (Sum.inl ⟨i.val - 1,by omega⟩)))
    (kk:∀i:Fin s,vertexOf M (M.α (a i))=
      if h:i.val+1 < s then h9 (Sum.inr (Sum.inl ⟨i.val,by omega⟩))
      else h9 (Sum.inl ()))
    (kt:∀j:Fin t,vertexOf M (b j)=
      if h:j.val=0 then h9 (Sum.inl ())
      else h9 (Sum.inr (Sum.inr ⟨j.val - 1,by omega⟩)))
    (kj:∀j:Fin t,vertexOf M (M.α (b j))=
      if h:j.val+1 < t then h9 (Sum.inr (Sum.inr ⟨j.val,by omega⟩))
      else h9 (Sum.inl ()))
    {L hq ho hl:ℕ} (hp:0 < hq/\hq < ho/\ho < hl/\hl < L)
    (hL:(M.σ ^ L) (a ⟨0,hs⟩)=a ⟨0,hs⟩)
    (kq:∀r,0 < r->r < L->(M.σ ^ r) (a ⟨0,hs⟩)≠a ⟨0,hs⟩)
    (k7:(M.σ ^ hq) (a ⟨0,hs⟩)=b ⟨0,ht⟩)
    (k6:(M.σ ^ ho) (a ⟨0,hs⟩)=M.α (a ⟨s - 1,by omega⟩))
    (k5:(M.σ ^ hl) (a ⟨0,hs⟩)=M.α (b ⟨t - 1,by omega⟩)) :
    False:=by
  classical
  let f:(Fin s ⊕ Fin s) ⊕ (Fin t ⊕ Fin t)->Fin (2*n):=fun x=>
    match x with
    | Sum.inl (Sum.inl i)=>a i
    | Sum.inl (Sum.inr i)=>M.α (a i)
    | Sum.inr (Sum.inl j)=>b j
    | Sum.inr (Sum.inr j)=>M.α (b j)
  let P:Fin (2*n)->Prop:=fun d=>∃x,f x=d
  have kw:∀d,P d->P (M.α d):=by
    rintro d ⟨x,rfl⟩;rcases x with (i | i) | (j | j)
    . exact ⟨Sum.inl (Sum.inr i),rfl⟩
    . exact ⟨Sum.inl (Sum.inl i),(M.α_invol (a i)).symm⟩
    . exact ⟨Sum.inr (Sum.inr j),rfl⟩
    . exact ⟨Sum.inr (Sum.inl j),(M.α_invol (b j)).symm⟩
  obtain ⟨M',hα_in,hα_out,horb,hhit,hpl⟩:=(Zi M).toZg.mf (Zi M).mg P kw;let d₁:=a ⟨0,hs⟩;let hh:=b ⟨0,ht⟩;let d₂:=M.α (a ⟨s - 1,by omega⟩);let hf:=M.α (b ⟨t - 1,by omega⟩)
  have h8:∀x,vertexOf M (f x)=h9 (match x with
      | Sum.inl (Sum.inl i)=>if h:i.val=0 then Sum.inl () else Sum.inr (Sum.inl ⟨i.val - 1,by omega⟩)
      | Sum.inl (Sum.inr i)=>if h:i.val+1 < s then Sum.inr (Sum.inl ⟨i.val,by omega⟩) else Sum.inl ()
      | Sum.inr (Sum.inl j)=>if h:j.val=0 then Sum.inl () else Sum.inr (Sum.inr ⟨j.val - 1,by omega⟩)
      | Sum.inr (Sum.inr j)=>if h:j.val+1 < t then Sum.inr (Sum.inr ⟨j.val,by omega⟩) else Sum.inl ()):=by
    rintro ((i | i) | (j | j))
    . dsimp only [f];rw [kp];split_ifs <;> rfl
    . dsimp only [f];rw [kk];split_ifs <;> rfl
    . dsimp only [f];rw [kt];split_ifs <;> rfl
    . dsimp only [f];rw [kj];split_ifs <;> rfl
  have ku:∀d,P d->vertexOf M d=h9 (Sum.inl ())->d=d₁\/d=hh\/d=d₂\/d=hf:=by
    rintro d ⟨x,rfl⟩ hv;rw [h8] at hv;have hx:=h7 hv;rcases x with (i | i) | (j | j)
    . dsimp only at hx;split_ifs at hx with h;exact Or.inl (cA a (Fin.ext h))
    . dsimp only at hx;split_ifs at hx with h
      have:=i.isLt
      exact Or.inr (Or.inr (Or.inl (cA (fun k=>M.α (a k)) (Fin.ext (by simp;omega)))))
    . dsimp only at hx;split_ifs at hx with h;exact Or.inr (Or.inl (cA b (Fin.ext h)))
    . dsimp only at hx;split_ifs at hx with h
      have:=j.isLt
      exact Or.inr (Or.inr (Or.inr (cA (fun k=>M.α (b k)) (Fin.ext (by simp;omega)))))
  have hb:∀i j,i < L->j < L->(M.σ ^ i) d₁=(M.σ ^ j) d₁->i=j:=fun i j hi hj hij=>by
    by_contra hne;wlog hlt:i < j generalizing i j
    . exact this j i hj hi hij.symm (Ne.symm hne) (by omega)
    exact kq (j - i) (by omega) (by omega) ((M.σ ^ i).injective
      (by rw [<- pM,<- pow_add,Nat.add_sub_cancel' (by omega),hij]))
  have hu:∀r,r < L->P ((M.σ ^ r) d₁)->r=0\/r=hq\/r=ho\/r=hl:=fun r hr hPr=>by
    have hv:vertexOf M ((M.σ ^ r) d₁)=h9 (Sum.inl ()):=by
      have h1:vertexOf M ((M.σ ^ r) d₁)=vertexOf M d₁:=qS ((sO M.σ).symm ((Z0 M.σ _ _).mpr ⟨r,rfl⟩));rw [h1];simpa [d₁] using kp ⟨0,hs⟩
    rcases ku _ hPr hv with h | h | h | h
    . exact Or.inl (hb r 0 hr (by omega) (by simpa using h))
    . exact Or.inr (Or.inl (hb r hq hr (by omega) (h.trans k7.symm)))
    . exact Or.inr (Or.inr (Or.inl (hb r ho hr (by omega) (h.trans k6.symm))))
    . exact Or.inr (Or.inr (Or.inr (hb r hl hr (by omega) (h.trans k5.symm))))
  have ke:M'.σ d₁=hh:=by
    have heq:(M.σ ^ hq) d₁=hh:=k7;rw [<- heq];refine hhit d₁ ⟨Sum.inl (Sum.inl ⟨0,hs⟩),rfl⟩ hq hp.1 (heq.symm ▸ ⟨Sum.inr (Sum.inl ⟨0,ht⟩),rfl⟩) ?_;intro j hj0 hjlt hPj;rcases hu j (by omega) hPj with h | h | h | h <;> omega
  have kf:M'.σ hh=d₂:=by
    have heq:(M.σ ^ (ho - hq)) hh=d₂:=by
      dsimp only [hh,d₂];rw [<- k7,<- pM,<- pow_add,Nat.sub_add_cancel (by omega),k6]
    rw [<- heq];refine hhit hh ⟨Sum.inr (Sum.inl ⟨0,ht⟩),rfl⟩ (ho - hq) (by omega)
      (heq.symm ▸ ⟨Sum.inl (Sum.inr ⟨s - 1,by omega⟩),rfl⟩) ?_
    intro j hj0 hjlt hPj;change P ((M.σ ^ j) hh) at hPj;dsimp only [hh] at hPj;rw [<- k7,<- pM,<- pow_add] at hPj;rcases hu (j+hq) (by omega) hPj with h | h | h | h <;> omega
  have kd:M'.σ d₂=hf:=by
    have heq:(M.σ ^ (hl - ho)) d₂=hf:=by
      dsimp only [d₂,hf];rw [<- k6,<- pM,<- pow_add,Nat.sub_add_cancel (by omega),k5]
    rw [<- heq];refine hhit d₂ ⟨Sum.inl (Sum.inr ⟨s - 1,by omega⟩),rfl⟩ (hl - ho) (by omega)
      (heq.symm ▸ ⟨Sum.inr (Sum.inr ⟨t - 1,by omega⟩),rfl⟩) ?_
    intro j hj0 hjlt hPj;change P ((M.σ ^ j) d₂) at hPj;dsimp only [d₂] at hPj;rw [<- k6,<- pM,<- pow_add] at hPj;rcases hu (j+ho) (by omega) hPj with h | h | h | h <;> omega
  have hσ_c₂:M'.σ hf=d₁:=by
    have heq:(M.σ ^ (L - hl)) hf=d₁:=by
      dsimp only [hf,d₁];rw [<- k5,<- pM,<- pow_add,Nat.sub_add_cancel (by omega),hL]
    rw [<- heq];refine hhit hf ⟨Sum.inr (Sum.inr ⟨t - 1,by omega⟩),rfl⟩ (L - hl) (by omega)
      (heq.symm ▸ ⟨Sum.inl (Sum.inl ⟨0,hs⟩),rfl⟩) ?_
    intro j hj0 hjlt hPj;change P ((M.σ ^ j) hf) at hPj;dsimp only [hf] at hPj;rw [<- k5,<- pM,<- pow_add] at hPj;rcases hu (j+hl) (by omega) hPj with h | h | h | h <;> omega
  have kg:∀u w:Fin (2*n),P u->P w->u≠w->vertexOf M u=vertexOf M w->
      (∀z,P z->vertexOf M z=vertexOf M u->z=u\/z=w)->M'.σ u=w/\M'.σ w=u:=by
    intro u w hPu hPw huw hvu h2;have kz:SameOrbit M'.σ u w:=(horb u w hPu hPw).mpr (qE hvu)
    have kl:∀z,P z->P (M'.σ z):=fun z hPz=>by_contra fun hn=>by
      have ki:M'.σ (M'.σ z)=M'.σ z:=M'.fix_imp _ (hα_out _ hn);have heq:M'.σ z=z:=M'.σ.injective ki;exact hn (heq.symm ▸ hPz)
    have kv:∀z,P z->vertexOf M (M'.σ z)=vertexOf M z:=fun z hPz=>
      qS ((sO M.σ).symm ((horb z (M'.σ z) hPz (kl z hPz)).mp ⟨1,by simp⟩))
    have h1:M'.σ u=w:=by
      rcases h2 (M'.σ u) (kl u hPu) (kv u hPu) with heq | heq
      . exfalso;obtain ⟨k,hk⟩:=(Z0 M'.σ u w).mp kz
        have:∀k,(M'.σ ^ k) u=u:=fun k=>by
          induction k with | zero=>simp | succ k ih=>rw [pSc,pM,ih,heq]
        exact huw ((this k).symm.trans hk)
      . exact heq
    have h2':M'.σ w=u:=by
      rcases h2 (M'.σ w) (kl w hPw) ((kv w hPw).trans hvu.symm) with heq | heq
      . exact heq
      . exact absurd (M'.σ.injective (h1.trans heq.symm)) huw
    exact ⟨h1,h2'⟩
  have k1:∀(i:ℕ) (hi:i+1 < s),
      M'.σ (M.α (a ⟨i,by omega⟩))=a ⟨i+1,hi⟩/\M'.σ (a ⟨i+1,hi⟩)=M.α (a ⟨i,by omega⟩):=by
    intro i hi;have k4:Function.Injective f:=km;let i0:Fin s:=⟨i,by omega⟩;let i1:Fin s:=⟨i+1,hi⟩
    refine kg (M.α (a i0)) (a i1) ⟨Sum.inl (Sum.inr i0),rfl⟩ ⟨Sum.inl (Sum.inl i1),rfl⟩
      (fun h=>by have:=@k4 (Sum.inl (Sum.inr i0)) (Sum.inl (Sum.inl i1)) h;cases this)
      (by rw [kk,kp];simp [i0,i1,hi]) ?_
    rintro z ⟨x,rfl⟩ hz;rw [h8,kk] at hz;simp only [i0,hi,↓reduceDIte] at hz;have hx:=h7 hz;rcases x with (k | k) | (k | k)
    . dsimp only at hx;split_ifs at hx with h0;right;exact cA a (Fin.ext (by simp only [Sum.inr.injEq,Sum.inl.injEq,Fin.mk.injEq] at hx;dsimp [i1];omega))
    . dsimp only at hx;split_ifs at hx with h0;left;exact cA (fun r=>M.α (a r)) (Fin.ext (by simp only [Sum.inr.injEq,Sum.inl.injEq,Fin.mk.injEq] at hx;exact hx))
    . dsimp only at hx;split_ifs at hx;simp at hx
    . dsimp only at hx;split_ifs at hx;simp at hx
  have k0:∀(j:ℕ) (hj:j+1 < t),
      M'.σ (M.α (b ⟨j,by omega⟩))=b ⟨j+1,hj⟩/\M'.σ (b ⟨j+1,hj⟩)=M.α (b ⟨j,by omega⟩):=by
    intro j hj;have k4:Function.Injective f:=km;let j0:Fin t:=⟨j,by omega⟩;let j1:Fin t:=⟨j+1,hj⟩
    refine kg (M.α (b j0)) (b j1) ⟨Sum.inr (Sum.inr j0),rfl⟩ ⟨Sum.inr (Sum.inl j1),rfl⟩
      (fun h=>by have:=@k4 (Sum.inr (Sum.inr j0)) (Sum.inr (Sum.inl j1)) h;cases this)
      (by rw [kj,kt];simp [j0,j1,hj]) ?_
    rintro z ⟨x,rfl⟩ hz;rw [h8,kj] at hz;simp only [j0,hj,↓reduceDIte] at hz;have hx:=h7 hz;rcases x with (k | k) | (k | k)
    . dsimp only at hx;split_ifs at hx;simp at hx
    . dsimp only at hx;split_ifs at hx;simp at hx
    . dsimp only at hx;split_ifs at hx with h0;right;exact cA b (Fin.ext (by simp only [Sum.inr.injEq,Fin.mk.injEq] at hx;dsimp [j1];omega))
    . dsimp only at hx;split_ifs at hx with h0;left;exact cA (fun r=>M.α (b r)) (Fin.ext (by simp only [Sum.inr.injEq,Fin.mk.injEq] at hx;exact hx))
  have ha:∀d,P d->M'.α d=M.α d:=hα_in
  let hc:=M'.σ*M'.α
  have kn:∀i:Fin s,SameOrbit hc d₁ (a i):=fun ⟨i,hi⟩=>by
    induction i with
    | zero=>exact (sO hc).refl d₁
    | succ i ih=>
      refine (sO hc).trans (ih (by omega)) ⟨1,?_⟩;change M'.σ (M'.α (a ⟨i,by omega⟩))=a ⟨i+1,hi⟩;rw [ha _ ⟨Sum.inl (Sum.inl ⟨i,by omega⟩),rfl⟩];exact (k1 i hi).1
  have k9:SameOrbit hc d₁ hf:=
    (sO hc).trans (kn ⟨s - 1,by omega⟩) ⟨1,by
      change M'.σ (M'.α (a ⟨s - 1,by omega⟩))=hf;rw [ha _ ⟨Sum.inl (Sum.inl ⟨s - 1,by omega⟩),rfl⟩];exact kd⟩
  have kb:∀j:Fin t,SameOrbit hc d₁ (M.α (b j)):=fun ⟨j,hj⟩=>by
    suffices ∀r:ℕ,r≤ t - 1->SameOrbit hc d₁ (M.α (b ⟨t - 1 - r,by omega⟩)) by
      convert this (t - 1 - j) (by omega) using 3;exact Fin.ext (by dsimp;omega)
    intro r hr;induction r with
    | zero=>exact k9
    | succ r ih=>
      refine (sO hc).trans (ih (by omega)) ⟨1,?_⟩;change M'.σ (M'.α (M.α (b ⟨t - 1 - r,by omega⟩)))=M.α (b ⟨t - 1 - (r+1),by omega⟩);rw [ha _ ⟨Sum.inr (Sum.inr ⟨t - 1 - r,by omega⟩),rfl⟩,M.α_invol];have kh:=(k0 (t - 1 - (r+1)) (by omega)).2
      convert kh using 3;exact Fin.ext (by dsimp only;omega)
  have k8:SameOrbit hc d₁ d₂:=
    (sO hc).trans (kb ⟨0,ht⟩) ⟨1,by
      change M'.σ (M'.α (M.α (b ⟨0,ht⟩)))=d₂;rw [ha _ ⟨Sum.inr (Sum.inr ⟨0,ht⟩),rfl⟩,M.α_invol];exact kf⟩
  have kc:∀i:Fin s,SameOrbit hc d₁ (M.α (a i)):=fun ⟨i,hi⟩=>by
    suffices ∀r:ℕ,r≤ s - 1->SameOrbit hc d₁ (M.α (a ⟨s - 1 - r,by omega⟩)) by
      convert this (s - 1 - i) (by omega) using 3;exact Fin.ext (by dsimp;omega)
    intro r hr;induction r with
    | zero=>exact k8
    | succ r ih=>
      refine (sO hc).trans (ih (by omega)) ⟨1,?_⟩;change M'.σ (M'.α (M.α (a ⟨s - 1 - r,by omega⟩)))=M.α (a ⟨s - 1 - (r+1),by omega⟩);rw [ha _ ⟨Sum.inl (Sum.inr ⟨s - 1 - r,by omega⟩),rfl⟩,M.α_invol];have kh:=(k1 (s - 1 - (r+1)) (by omega)).2
      convert kh using 3;exact Fin.ext (by dsimp only;omega)
  have ka:SameOrbit hc d₁ hh:=
    (sO hc).trans (kc ⟨0,hs⟩) ⟨1,by
      change M'.σ (M'.α (M.α (a ⟨0,hs⟩)))=hh;rw [ha _ ⟨Sum.inl (Sum.inr ⟨0,hs⟩),rfl⟩,M.α_invol];exact ke⟩
  have kr:∀j:Fin t,SameOrbit hc d₁ (b j):=fun ⟨j,hj⟩=>by
    induction j with
    | zero=>exact ka
    | succ j ih=>
      refine (sO hc).trans (ih (by omega)) ⟨1,?_⟩;change M'.σ (M'.α (b ⟨j,by omega⟩))=b ⟨j+1,hj⟩;rw [ha _ ⟨Sum.inr (Sum.inl ⟨j,by omega⟩),rfl⟩];exact (k0 j hj).1
  let I:=Nat.card {d:Fin (2*n) // ¬ P d}
  have hact_eq:M'.m9=2*(s+t):=by
    have ks:∀d,M'.α d≠d↔P d:=fun d=>
      ⟨fun h=>by_contra fun hn=>h (hα_out d hn),fun h=>by rw [hα_in d h];exact M.α_fpfree d⟩
    unfold Zg.m9
    have h1:Nat.card ((Fin s ⊕ Fin s) ⊕ (Fin t ⊕ Fin t))=2*(s+t):=by
      simp;omega
    rw [<- h1]
    exact (nCC (Equiv.ofBijective
      (fun x=>(⟨f x,(ks (f x)).mpr ⟨x,rfl⟩⟩:{d // M'.α d≠d}))
      ⟨fun x y h=>km (cA Subtype.val h),fun ⟨d,hd⟩=>by
        obtain ⟨x,rfl⟩:=(ks d).mp hd;exact ⟨x,rfl⟩⟩)).symm
  have hV_le:numOrbits M'.σ≤ (s+t - 1)+I:=by
    unfold numOrbits
    have k2:Nat.card ((Unit ⊕ Fin (s - 1) ⊕ Fin (t - 1)) ⊕ {d:Fin (2*n) // ¬ P d})=(s+t - 1)+I:=by simp [I];omega
    rw [<- k2]
    refine Nat.card_le_card_of_injective
      (Quotient.lift (fun d=>
        if h:P d then
          Sum.inl (match Classical.choose h with
            | Sum.inl (Sum.inl i)=>if hi:i.val=0 then Sum.inl () else Sum.inr (Sum.inl ⟨i.val - 1,by have:=i.isLt;omega⟩)
            | Sum.inl (Sum.inr i)=>if hi:i.val+1 < s then Sum.inr (Sum.inl ⟨i.val,by omega⟩) else Sum.inl ()
            | Sum.inr (Sum.inl j)=>if hj:j.val=0 then Sum.inl () else Sum.inr (Sum.inr ⟨j.val - 1,by have:=j.isLt;omega⟩)
            | Sum.inr (Sum.inr j)=>if hj:j.val+1 < t then Sum.inr (Sum.inr ⟨j.val,by omega⟩) else Sum.inl ())
        else Sum.inr ⟨d,h⟩) ?_) ?_
    . intro x y hxy
      by_cases hx:P x
      . have hy:P y:=by_contra fun ko=>by
          obtain ⟨k,hk⟩:=(Z0 M'.σ y x).mp ((sO M'.σ).symm hxy)
          have ki:∀k,(M'.σ ^ k) y=y:=fun k=>by
            induction k with | zero=>simp | succ k ih=>rw [pSc,pM,ih,M'.fix_imp y (hα_out y ko)]
          exact ko (by rwa [<- hk,ki k] at hx)
        simp only [hx,hy,↓reduceDIte,Sum.inl.injEq];apply h7;rw [<- h8 (Classical.choose hx),<- h8 (Classical.choose hy),Classical.choose_spec hx,Classical.choose_spec hy];exact qS ((horb x y hx hy).mp hxy)
      . have ko:¬ P y:=fun hy=>by
          obtain ⟨k,hk⟩:=(Z0 M'.σ x y).mp hxy
          have ki:∀k,(M'.σ ^ k) x=x:=fun k=>by
            induction k with | zero=>simp | succ k ih=>rw [pSc,pM,ih,M'.fix_imp x (hα_out x hx)]
          exact hx (by rwa [<- hk,ki k] at hy)
        have k3:x=y:=by
          obtain ⟨k,hk⟩:=(Z0 M'.σ x y).mp hxy
          have ki:∀k,(M'.σ ^ k) x=x:=fun k=>by
            induction k with | zero=>simp | succ k ih=>rw [pSc,pM,ih,M'.fix_imp x (hα_out x hx)]
          exact (ki k).symm.trans hk
        subst k3;simp [hx]
    . intro u v huv
      induction u using Quotient.ind with | _ x=>
      induction v using Quotient.ind with | _ y=>
      by_cases hx:P x <;> by_cases hy:P y <;> simp only [Quotient.lift_mk,hx,hy,↓reduceDIte] at huv
      . injection huv with huv'
        have kx:vertexOf M x=vertexOf M y:=by
          rw [<- Classical.choose_spec hx,<- Classical.choose_spec hy,h8,h8,huv']
        exact qS ((horb x y hx hy).mpr (qE kx))
      . cases huv
      . cases huv
      . injection huv with hxy
        have heq:x=y:=cA Subtype.val hxy;exact qS (heq ▸ (sO _).refl x)
  have hF_le:numOrbits hc≤ 1+I:=by
    unfold numOrbits
    have k2:Nat.card (Unit ⊕ {d:Fin (2*n) // ¬ P d})=1+I:=by rw [Nat.card_sum];simp [I]
    rw [<- k2]
    refine Nat.card_le_card_of_injective
      (Quotient.lift (fun d=>if h:P d then Sum.inl () else Sum.inr ⟨d,h⟩) ?_) ?_
    . intro x y hxy
      by_cases hx:P x
      . have hy:P y:=by_contra fun ko=>by
          obtain ⟨k,hk⟩:=(Z0 hc y x).mp ((sO hc).symm hxy)
          have ki:∀k,(hc ^ k) y=y:=fun k=>by
            induction k with | zero=>simp | succ k ih=>
              rw [pSc,pM,ih];change M'.σ (M'.α y)=y;rw [hα_out y ko,M'.fix_imp y (hα_out y ko)]
          exact ko (by rwa [<- hk,ki k] at hx)
        simp [hx,hy]
      . have k3:x=y:=by
          obtain ⟨k,hk⟩:=(Z0 hc x y).mp hxy
          have ki:∀k,(hc ^ k) x=x:=fun k=>by
            induction k with | zero=>simp | succ k ih=>
              rw [pSc,pM,ih];change M'.σ (M'.α x)=x;rw [hα_out x hx,M'.fix_imp x (hα_out x hx)]
          exact (ki k).symm.trans hk
        subst k3;simp [hx]
    . intro u v huv
      induction u using Quotient.ind with | _ x=>
      induction v using Quotient.ind with | _ y=>
      by_cases hx:P x <;> by_cases hy:P y <;> simp only [Quotient.lift_mk,hx,hy,↓reduceDIte] at huv
      . have ky:∀d,P d->SameOrbit hc d₁ d:=by
          rintro d ⟨((i | i) | (j | j)),rfl⟩
          . exact kn i
          . exact kc i
          . exact kr j
          . exact kb j
        exact qS ((sO hc).trans ((sO hc).symm (ky x hx)) (ky y hy))
      . cases huv
      . cases huv
      . injection huv with hxy
        have heq:x=y:=cA Subtype.val hxy;exact qS (heq ▸ (sO _).refl x)
  have hC_ge:1+I≤ M'.m8:=by
    unfold Zg.m8
    have k2:Nat.card (Unit ⊕ {d:Fin (2*n) // ¬ P d})=1+I:=by rw [Nat.card_sum];simp [I]
    rw [<- k2]
    refine Nat.card_le_card_of_injective
      (Sum.elim (fun _=>Quotient.mk M'.m7 d₁) (fun d=>Quotient.mk M'.m7 d.1)) ?_
    have hg:∀x,¬ P x->∀y,M'.m4 x y->y=x:=fun x hnx y hxy=>by
      induction hxy with
      | refl=>rfl
      | tail _ hs ih=>subst ih;rcases hs with rfl | rfl <;> [exact hα_out _ hnx;exact M'.fix_imp _ (hα_out _ hnx)]
    rintro (⟨⟩ | ⟨x,hx⟩) (⟨⟩ | ⟨y,hy⟩) h
    . rfl
    . exact absurd (hg y hy d₁ (M'.m6.symm (qE h)) ▸
        ⟨Sum.inl (Sum.inl ⟨0,hs⟩),rfl⟩) hy
    . exact absurd (hg x hx d₁ (qE h) ▸ ⟨Sum.inl (Sum.inl ⟨0,hs⟩),rfl⟩) hx
    . exact cA Sum.inr (sE (hg x hx y (qE h)).symm)
  change 2*(numOrbits M'.σ+numOrbits hc)=M'.m9+4*M'.m8 at hpl;omega
open Classical in
private noncomputable def Zo {n:ℕ} (M:LM n):Set (Vertex M):=
  let h7:=vertexOf M (rootDart M);let h8:=vertexOf M (M.α (rootDart M))
  if h7=h8 then {h7}
  else {x | ∀c:Vertex M,¬ (x≠c/\∀z,(z=h7\/z=h8)->z≠c->∀(hx:x≠c) (hz:z≠c),¬ ((underlyingGraph M).induce {w | w≠c}).Reachable ⟨x,hx⟩ ⟨z,hz⟩)}
open Classical in
private noncomputable def Zp {n:ℕ} (M:LM n):Set (Fin (2*n)):=
  let h8:=vertexOf M (rootDart M);let h7:=vertexOf M (M.α (rootDart M))
  if h8=h7 then {rootDart M,M.α (rootDart M)}
  else {d | vertexOf M d ∈ Zo M/\vertexOf M (M.α d) ∈ Zo M/\vertexOf M d≠vertexOf M (M.α d)}
private lemma Zq {n:ℕ} (M:LM n):rootDart M ∈ Zp M:=by
  unfold Zp;dsimp only
  split_ifs with h
  . exact Or.inl rfl
  . have h7:=Zm (underlyingGraph M) (Zl M) ⟨h,rootDart M,rfl,rfl⟩;refine ⟨?_,?_,h⟩
    . unfold Zo;dsimp only;rw [if_neg h];exact h7.1
    . unfold Zo;dsimp only;rw [if_neg h];exact h7.2.1
private lemma rootBlockD_α {n:ℕ} (M:LM n) {d:Fin (2*n)} (hd:d ∈ Zp M) :
    M.α d ∈ Zp M:=by
  unfold Zp at hd ⊢;dsimp only at hd ⊢
  split_ifs at hd ⊢ with h
  . rcases hd with rfl | rfl
    . exact Or.inr rfl
    . exact Or.inl (M.α_invol _)
  . exact ⟨hd.2.1,by rw [M.α_invol];exact hd.1,by rw [M.α_invol];exact hd.2.2.symm⟩
private lemma Zr {n:ℕ} (M:LM n) {d:Fin (2*n)} (hd:d ∈ Zp M) :
    vertexOf M d ∈ Zo M:=by
  unfold Zp at hd;dsimp only at hd
  split_ifs at hd with h
  . unfold Zo;dsimp only;rw [if_pos h];rcases hd with rfl | rfl;exact rfl;exact h.symm
  . exact hd.1
private lemma Zs {n:ℕ} (M:LM n) {v:Vertex M} (hv:v ∈ Zo M) :
    ∃d ∈ Zp M,vertexOf M d=v:=by
  by_cases huv:vertexOf M (rootDart M)=vertexOf M (M.α (rootDart M))
  . unfold Zo at hv;dsimp only at hv;rw [if_pos huv] at hv;exact ⟨rootDart M,Zq M,hv.symm⟩
  . by_cases ha:v=vertexOf M (rootDart M)
    . exact ⟨rootDart M,Zq M,ha.symm⟩
    . by_cases h9:v=vertexOf M (M.α (rootDart M))
      . exact ⟨M.α (rootDart M),rootBlockD_α M (Zq M),h9.symm⟩
      . have h8:=Zm (underlyingGraph M) (Zl M) ⟨huv,rootDart M,rfl,rfl⟩
        have h7:Zo M={x | ∀c:Vertex M,¬ (x≠c/\∀z,(z=vertexOf M (rootDart M)\/z=vertexOf M (M.α (rootDart M)))->z≠c->
            ∀(hx:x≠c) (hz:z≠c),¬ ((underlyingGraph M).induce {w | w≠c}).Reachable ⟨x,hx⟩ ⟨z,hz⟩)}:=by
          unfold Zo;dsimp only;rw [if_neg huv]
        have hu_in:vertexOf M (rootDart M) ∈ Zo M:=by rw [h7];exact h8.1
        have hv0_in:vertexOf M (M.α (rootDart M)) ∈ Zo M:=by rw [h7];exact h8.2.1
        have hconn:=h8.2.2.2.2.2 (vertexOf M (rootDart M)) h8.1;obtain ⟨p⟩:=hconn.preconnected ⟨⟨v,h7 ▸ hv⟩,ha⟩ ⟨⟨vertexOf M (M.α (rootDart M)),h8.2.1⟩,Ne.symm huv⟩
        cases p with
        | nil=>exact absurd rfl h9
        | @cons _ w _ hadj _=>
          obtain ⟨hne,d,hd1,hd2⟩:=hadj;refine ⟨d,?_,hd1⟩;unfold Zp;dsimp only;rw [if_neg huv];exact ⟨hd1.symm ▸ hv,hd2.symm ▸ (h7.symm ▸ w.1.2),hd1.symm ▸ hd2.symm ▸ hne⟩
private def Zt {n:ℕ} (M:LM n) (a b:Fin (2*n)):Prop:=a ∉ Zp M/\b ∉ Zp M/\(b=M.α a\/(vertexOf M a ∉ Zo M/\vertexOf M a=vertexOf M b))
private def Zu {n:ℕ} (M:LM n):Fin (2*n)->Fin (2*n)->Prop:=RT (Zt M)
private lemma Zv {n:ℕ} (M:LM n) {a b:Fin (2*n)} (h:Zu M a b) :
    Zu M b a:=by
  induction h with
  | refl=>exact rR
  | tail _ hs ih=>
    refine rT (rS ?_) ih;refine ⟨hs.2.1,hs.1,?_⟩;rcases hs.2.2 with rfl | ⟨hnv,heq⟩
    . exact Or.inl (M.α_invol _).symm
    . exact Or.inr ⟨heq ▸ hnv,heq.symm⟩
private lemma Zw {n:ℕ} (M:LM n) {a:Fin (2*n)} (ha:a ∉ Zp M) :
    ∃b,Zu M a b/\b ∉ Zp M/\vertexOf M b ∈ Zo M:=by
  have hc:=M.connected a (rootDart M)
  suffices ∀x y,RT (fun u v=>v=M.α u\/v=M.σ u) x y->x ∉ Zp M->vertexOf M y ∈ Zo M->∃b,Zu M x b/\b ∉ Zp M/\vertexOf M b ∈ Zo M from
    this a (rootDart M) hc ha (Zr M (Zq M))
  intro x y hxy
  induction hxy using Relation.ReflTransGen.head_induction_on with
  | refl=>intro hy1 hy2;exact ⟨y,rR,hy1,hy2⟩
  | @head u w hs _ ih=>
    intro hu hy
    by_cases huv:vertexOf M u ∈ Zo M
    . exact ⟨u,rR,hu,huv⟩
    . have hw:w ∉ Zp M:=fun hwd=>by
        rcases hs with rfl | rfl
        . exact hu (M.α_invol u ▸ rootBlockD_α M hwd)
        . have h8:vertexOf M u=vertexOf M (M.σ u):=qS ⟨1,by simp⟩;exact huv (h8.symm ▸ Zr M hwd)
      have h7:Zt M u w:=⟨hu,hw,by
        rcases hs with rfl | rfl
        . exact Or.inl rfl
        . exact Or.inr ⟨huv,qS ⟨1,by simp⟩⟩⟩
      obtain ⟨b,hwb,hb1,hb2⟩:=ih hw hy;exact ⟨b,Relation.ReflTransGen.head h7 hwb,hb1,hb2⟩
private lemma Zx {n:ℕ} (M:LM n) {h9 h7:Fin (2*n)}
    (ha:Zu M h9 h7) (h8:vertexOf M (M.α h9) ∉ Zo M) :
    vertexOf M (M.α h7) ∉ Zo M\/vertexOf M h7 ∉ Zo M:=by
  induction ha with
  | refl=>exact Or.inl h8
  | @tail x y _ hs ih=>
    rcases hs.2.2 with rfl | ⟨hnv,heq⟩
    . rcases ih with h | h
      . exact Or.inr h
      . exact Or.inl (by rwa [M.α_invol])
    . exact Or.inr (heq ▸ hnv)
private lemma Zy {n:ℕ} (M:LM n) {h7 hf:Fin (2*n)}
    (hq:Zu M h7 hf) (hn:h7 ∉ Zp M)
    (h8:vertexOf M h7 ∈ Zo M) (h9:vertexOf M hf ∈ Zo M) :
    vertexOf M h7=vertexOf M hf:=by
  by_cases huv:vertexOf M (rootDart M)=vertexOf M (M.α (rootDart M))
  . unfold Zo at h8 h9;dsimp only at h8 h9;rw [if_pos huv] at h8 h9;exact h8.trans h9.symm
  ·
    by_cases hα1:vertexOf M (M.α h7) ∈ Zo M
    . have hloop:vertexOf M h7=vertexOf M (M.α h7):=by_contra fun hne=>by
        apply hn;unfold Zp;dsimp only;rw [if_neg huv];exact ⟨h8,hα1,hne⟩
      have hl:∀y,Zu M h7 y->y=h7\/y=M.α h7:=fun y h=>by
        induction h with
        | refl=>exact Or.inl rfl
        | tail _ hs ih=>
          rcases ih with rfl | rfl
          . rcases hs.2.2 with rfl | ⟨hnv,_⟩
            . exact Or.inr rfl
            . exact absurd h8 hnv
          . rcases hs.2.2 with rfl | ⟨hnv,_⟩
            . exact Or.inl (M.α_invol _)
            . exact absurd hα1 hnv
      rcases hl hf hq with rfl | rfl;rfl;exact hloop
    ·
      have hh:=Zm (underlyingGraph M) (Zl M) ⟨huv,rootDart M,rfl,rfl⟩
      have ha:Zo M={x | ∀c:Vertex M,¬ (x≠c/\∀z,(z=vertexOf M (rootDart M)\/z=vertexOf M (M.α (rootDart M)))->z≠c->
          ∀(hx:x≠c) (hz:z≠c),¬ ((underlyingGraph M).induce {w | w≠c}).Reachable ⟨x,hx⟩ ⟨z,hz⟩)}:=by
        unfold Zo;dsimp only;rw [if_neg huv]
      obtain ⟨c,hcVK,hsep1⟩:=hh.2.2.1 (vertexOf M (M.α h7)) (ha ▸ hα1)
      have hc:vertexOf M h7=c:=by_contra fun hne=>
        hh.2.2.2.2.1 c (vertexOf M h7)
          (hh.2.2.2.1 c (vertexOf M (M.α h7)) (vertexOf M h7) hsep1
            ⟨fun h=>hα1 (h ▸ h8),M.α h7,rfl,by rw [M.α_invol]⟩ hne) (ha ▸ h8)
      let hp:=fun x=>x≠c/\∀z,(z=vertexOf M (rootDart M)\/z=vertexOf M (M.α (rootDart M)))->z≠c->∀(hx:x≠c) (hz:z≠c),¬ ((underlyingGraph M).induce {w | w≠c}).Reachable ⟨x,hx⟩ ⟨z,hz⟩
      have hb:∀y,Zu M h7 y->(vertexOf M y ∈ Zo M->vertexOf M y=c/\hp (vertexOf M (M.α y)))/\
          (vertexOf M y ∉ Zo M->hp (vertexOf M y)):=fun y hy=>by
        induction hy with
        | refl=>exact ⟨fun _=>⟨hc,hsep1⟩,fun h=>absurd h8 h⟩
        | @tail x y _ hs ih=>
          rcases hs.2.2 with rfl | ⟨hnv,heq⟩
          . by_cases ho:vertexOf M x ∈ Zo M
            . obtain ⟨hxc,hαx⟩:=ih.1 ho;have hg:vertexOf M (M.α x) ∉ Zo M:=fun h=>hh.2.2.2.2.1 c _ hαx (ha ▸ h);exact ⟨fun h=>absurd h hg,fun _=>hαx⟩
            . have hi:=ih.2 ho
              by_cases hj:vertexOf M (M.α x) ∈ Zo M
              . have ht:vertexOf M (M.α x)=c:=by_contra fun hne=>
                  hh.2.2.2.2.1 c _ (hh.2.2.2.1 c _ _ hi ⟨fun h=>ho (h ▸ hj),x,rfl,rfl⟩ hne) (ha ▸ hj)
                exact ⟨fun _=>⟨ht,by rw [M.α_invol];exact hi⟩,fun h=>absurd hj h⟩
              . have hr:hp (vertexOf M (M.α x)):=by
                  by_cases heq:vertexOf M x=vertexOf M (M.α x)
                  . exact heq ▸ hi
                  . exact hh.2.2.2.1 c _ _ hi ⟨heq,x,rfl,rfl⟩ (fun h=>hj (h ▸ ha.symm ▸ hcVK))
                exact ⟨fun h=>absurd h hj,fun _=>hr⟩
          . have hi:=ih.2 hnv;exact ⟨fun h=>absurd (heq ▸ h) hnv,fun _=>heq ▸ hi⟩
      exact hc.trans (hb hf hq |>.1 h9).1.symm
private noncomputable def Zz {n:ℕ} (M:LM n) {c:Fin (2*n)}
    (hv:vertexOf M c ∈ Zo M):ℕ:=by
  classical
  exact Nat.find (show ∃k:ℕ,0 < k/\(M.σ⁻¹ ^ k) c ∈ Zp M from by
    obtain ⟨d,hd,hdv⟩:=Zs M hv
    obtain ⟨m,hm⟩:=(Z0 M.σ⁻¹ c d).mp
      ((sO M.σ⁻¹).symm (by
        obtain ⟨z,hz⟩:=qE hdv;exact ⟨-z,by simpa using hz⟩))
    by_cases h7:m=0
    . obtain ⟨L,hLpos,hLeq⟩:=Z1 M.σ⁻¹ c;subst h7;simp at hm;exact ⟨L,hLpos,by rw [hLeq,hm];exact hd⟩
    . exact ⟨m,Nat.pos_of_ne_zero h7,hm.symm ▸ hd⟩)
private noncomputable def Q0 {n:ℕ} (M:LM n) {c:Fin (2*n)}
    (hv:vertexOf M c ∈ Zo M):Fin (2*n):=
  (M.σ⁻¹ ^ Zz M hv) c
private lemma Q1 {n:ℕ} (M:LM n) {c:Fin (2*n)} (hv:vertexOf M c ∈ Zo M) :
    Q0 M hv ∈ Zp M:=by
  classical
  exact (Nat.find_spec (show ∃k:ℕ,0 < k/\(M.σ⁻¹ ^ k) c ∈ Zp M from by
    obtain ⟨d,hd,hdv⟩:=Zs M hv
    obtain ⟨m,hm⟩:=(Z0 M.σ⁻¹ c d).mp
      ((sO M.σ⁻¹).symm (by obtain ⟨z,hz⟩:=qE hdv;exact ⟨-z,by simpa using hz⟩))
    by_cases h7:m=0
    . obtain ⟨L,hLpos,hLeq⟩:=Z1 M.σ⁻¹ c;subst h7;simp at hm;exact ⟨L,hLpos,by rw [hLeq,hm];exact hd⟩
    . exact ⟨m,Nat.pos_of_ne_zero h7,hm.symm ▸ hd⟩)).2
private lemma Q2 {n:ℕ} (M:LM n) {c:Fin (2*n)} (hv:vertexOf M c ∈ Zo M) :
    0 < Zz M hv:=by
  classical
  exact (Nat.find_spec (show ∃k:ℕ,0 < k/\(M.σ⁻¹ ^ k) c ∈ Zp M from by
    obtain ⟨d,hd,hdv⟩:=Zs M hv
    obtain ⟨m,hm⟩:=(Z0 M.σ⁻¹ c d).mp
      ((sO M.σ⁻¹).symm (by obtain ⟨z,hz⟩:=qE hdv;exact ⟨-z,by simpa using hz⟩))
    by_cases h7:m=0
    . obtain ⟨L,hLpos,hLeq⟩:=Z1 M.σ⁻¹ c;subst h7;simp at hm;exact ⟨L,hLpos,by rw [hLeq,hm];exact hd⟩
    . exact ⟨m,Nat.pos_of_ne_zero h7,hm.symm ▸ hd⟩)).1
private lemma Q3 {n:ℕ} (M:LM n) {c:Fin (2*n)} (hv:vertexOf M c ∈ Zo M)
    {j:ℕ} (h9:0 < j) (h7:j < Zz M hv):(M.σ⁻¹ ^ j) c ∉ Zp M:=by
  classical
  exact fun hp=>Nat.find_min (show ∃k:ℕ,0 < k/\(M.σ⁻¹ ^ k) c ∈ Zp M from by
    obtain ⟨d,hd,hdv⟩:=Zs M hv
    obtain ⟨m,hm⟩:=(Z0 M.σ⁻¹ c d).mp
      ((sO M.σ⁻¹).symm (by obtain ⟨z,hz⟩:=qE hdv;exact ⟨-z,by simpa using hz⟩))
    by_cases h8:m=0
    . obtain ⟨L,hLpos,hLeq⟩:=Z1 M.σ⁻¹ c;subst h8;simp at hm;exact ⟨L,hLpos,by rw [hLeq,hm];exact hd⟩
    . exact ⟨m,Nat.pos_of_ne_zero h8,hm.symm ▸ hd⟩) h7 ⟨h9,hp⟩
private lemma Q4 {n:ℕ} (M:LM n) {c:Fin (2*n)} (hv:vertexOf M c ∈ Zo M) :
    vertexOf M (Q0 M hv)=vertexOf M c:=by
  apply qS
  exact ⟨Zz M hv,by
    change (M.σ ^ (Zz M hv:ℤ)) ((M.σ⁻¹ ^ Zz M hv) c)=c;rw [zNC,inv_pow,<- pM,mul_inv_cancel,Equiv.Perm.one_apply]⟩
private lemma Q5 {n:ℕ} (M:LM n) {c:Fin (2*n)} (hv:vertexOf M c ∈ Zo M) :
    (M.σ ^ Zz M hv) (Q0 M hv)=c:=by
  change (M.σ ^ Zz M hv) ((M.σ⁻¹ ^ Zz M hv) c)=c;rw [inv_pow,<- pM,mul_inv_cancel,Equiv.Perm.one_apply]
private lemma Q6 {n:ℕ} (M:LM n) {hb hf:Fin (2*n)}
    (vc:Zu M hb hf) (kg:hb ∉ Zp M) (kz:hf ∉ Zp M)
    (h7:vertexOf M hb ∈ Zo M) (h8:vertexOf M hf ∈ Zo M) :
    Q0 M h7=Q0 M h8:=by
  classical
  by_contra hne_d
  let d₁:=Q0 M h7;let d₂:=Q0 M h8;have hc:d₁ ∈ Zp M:=Q1 M h7;have hh:d₂ ∈ Zp M:=Q1 M h8;have hg:vertexOf M hb=vertexOf M hf:=Zy M vc kg h7 h8;let v:=vertexOf M hb;have ki:vertexOf M d₁=v:=Q4 M h7;have kh:vertexOf M d₂=v:=(Q4 M h8).trans hg.symm;have v2:=Z1 M.σ d₁;let L:=Nat.find v2;have v8:0 < L:=(Nat.find_spec v2).1;have v4:(M.σ ^ L) d₁=d₁:=(Nat.find_spec v2).2;have kk:∀r,0 < r->r < L->(M.σ ^ r) d₁≠d₁:=fun r hr hlt h=>Nat.find_min v2 hlt ⟨hr,h⟩
  have kj:∀x,vertexOf M x=v->∃p < L,(M.σ ^ p) d₁=x:=fun x hx=>by
    obtain ⟨k,hk⟩:=(Z0 M.σ d₁ x).mp (qE (ki.trans hx.symm));exact ⟨k % L,Nat.mod_lt k v8,by rw [<- Z2 M.σ d₁ v4 k,hk]⟩
  obtain ⟨hn,hp₁_lt,k8⟩:=kj hb rfl;obtain ⟨hl,hp₂_lt,k5⟩:=kj d₂ kh;obtain ⟨k3,hp₃_lt,ke⟩:=kj hf hg.symm
  have kf:0 < hn:=by_contra fun h=>by
    have:hn=0:=by omega
    subst this;simp at k8;exact kg (k8 ▸ hc)
  have hp₂_pos:0 < hl:=by_contra fun h=>by
    have:hl=0:=by omega
    subst this;simp at k5;exact hne_d k5
  have kr:0 < k3:=by_contra fun h=>by
    have:k3=0:=by omega
    subst this;simp at ke;exact kz (ke ▸ hc)
  have kc:Zz M h7=hn:=by
    have hle:Zz M h7≤ hn:=by
      by_contra hlt
      exact Q3 M h7 kf (Nat.lt_of_not_ge hlt) (by
        have:(M.σ⁻¹ ^ hn) hb=d₁:=by rw [<- k8,inv_pow,<- pM,inv_mul_cancel,Equiv.Perm.one_apply]
        rw [this];exact hc)
    have vh:hn≤ Zz M h7:=by
      by_contra hlt
      have h1:=Q5 M h7;change (M.σ ^ Zz M h7) d₁=hb at h1
      have hlt2:Zz M h7 < L:=by omega
      have vf:(M.σ ^ (hn - Zz M h7)) d₁=d₁:=(M.σ ^ Zz M h7).injective (by
        rw [<- pM,<- pow_add,Nat.add_sub_cancel' (by omega),k8,h1])
      exact kk (hn - Zz M h7) (by omega) (by omega) vf
    omega
  have kb:hn < hl:=by
    by_contra vh
    have hne12:hn≠hl:=fun h=>kg (by rw [<- k8,h,k5];exact hh)
    have hlt21:hl < hn:=by omega
    exact Q3 M h7 (show 0 < hn - hl by omega) (by rw [kc];omega) (by
      have:(M.σ⁻¹ ^ (hn - hl)) hb=d₂:=by
        have ks:M.σ ^ hn=M.σ ^ (hn - hl)*M.σ ^ hl:=by
          rw [<- pow_add,Nat.sub_add_cancel (by omega)]
        rw [<- k8,<- k5,ks,inv_pow,<- pM,<- mul_assoc,inv_mul_cancel,one_mul]
      rw [this];exact hh)
  have ka:hl < k3:=by
    by_contra vh
    have hne23:k3≠hl:=fun h=>kz (by rw [<- ke,h,k5];exact hh)
    have hlt32:k3 < hl:=by omega
    have kw:Zz M h8≤ k3:=by
      by_contra hlt
      exact Q3 M h8 kr (Nat.lt_of_not_ge hlt) (by
        have:(M.σ⁻¹ ^ k3) hf=d₁:=by rw [<- ke,inv_pow,<- pM,inv_mul_cancel,Equiv.Perm.one_apply]
        rw [this];exact hc)
    have hstep_eq:Zz M h8 < L:=by omega
    have v3:(M.σ ^ (k3 - Zz M h8)) d₁=d₂:=by
      apply (M.σ ^ Zz M h8).injective;rw [<- pM,<- pow_add,Nat.add_sub_cancel' kw,ke];exact (Q5 M h8).symm
    have heq_pos:k3 - Zz M h8=hl:=by
      by_contra hne
      wlog hlt:k3 - Zz M h8 < hl generalizing hl
      . exact kk ((k3 - Zz M h8) - hl) (by omega) (by omega) ((M.σ ^ hl).injective (by
          rw [<- pM,<- pow_add,Nat.add_sub_cancel' (by omega),v3,k5]))
      . exact kk (hl - (k3 - Zz M h8)) (by omega) (by omega) ((M.σ ^ (k3 - Zz M h8)).injective (by
          rw [<- pM,<- pow_add,Nat.add_sub_cancel' (by omega),k5,v3]))
    omega
  have vj:∃(s:ℕ) (hs:1≤ s) (a:Fin s->Fin (2*n)) (vA:Fin (s - 1)->Vertex M),a ⟨0,hs⟩=d₁/\M.α (a ⟨s - 1,by omega⟩)=d₂/\(∀i,a i ∈ Zp M)/\Function.Injective vA/\(∀k,vA k ∈ Zo M/\vA k≠v)/\(∀i:Fin s,vertexOf M (a i)=if h:i.val=0 then v else vA ⟨i.val - 1,by have:=i.isLt;omega⟩)/\
      (∀i:Fin s,vertexOf M (M.α (a i))=if h:i.val+1 < s then vA ⟨i.val,by omega⟩ else v):=by
    by_cases hloop:M.α d₁=d₂
    . exact ⟨1,le_rfl,fun _=>d₁,fun k=>Fin.elim0 k,rfl,hloop,fun _=>hc,fun k=>Fin.elim0 k,fun k=>Fin.elim0 k,fun i=>by fin_cases i;simp [ki],fun i=>by fin_cases i;simp [hloop,kh]⟩
    . have huv:vertexOf M (rootDart M)≠vertexOf M (M.α (rootDart M)):=fun h=>by
        unfold Zp at hc hh;dsimp only at hc hh;rw [if_pos h] at hc hh;rcases hc with h1 | h1 <;> rcases hh with h2 | h2
        . exact hne_d (h1.trans h2.symm)
        . exact hloop (by rw [h1,h2])
        . exact hloop (by rw [h1,M.α_invol,h2])
        . exact hne_d (h1.trans h2.symm)
      have vi:=Zm (underlyingGraph M) (Zl M) ⟨huv,rootDart M,rfl,rfl⟩
      have hg:Zo M={x | ∀c:Vertex M,¬ (x≠c/\∀z,(z=vertexOf M (rootDart M)\/z=vertexOf M (M.α (rootDart M)))->z≠c->
          ∀(hx:x≠c) (hz:z≠c),¬ ((underlyingGraph M).induce {w | w≠c}).Reachable ⟨x,hx⟩ ⟨z,hz⟩)}:=by
        unfold Zo;dsimp only;rw [if_neg huv]
      have k2:vertexOf M (M.α d₁) ∈ Zo M/\vertexOf M (M.α d₁)≠v:=by
        unfold Zp at hc;dsimp only at hc;rw [if_neg huv] at hc;exact ⟨hc.2.1,(ki ▸ hc.2.2).symm⟩
      have k1:vertexOf M (M.α d₂) ∈ Zo M/\vertexOf M (M.α d₂)≠v:=by
        unfold Zp at hh;dsimp only at hh;rw [if_neg huv] at hh;exact ⟨hh.2.1,(kh ▸ hh.2.2).symm⟩
      have hconn:=vi.2.2.2.2.2 v (hg ▸ h7)
      obtain ⟨w⟩:=hconn.preconnected
        ⟨⟨vertexOf M (M.α d₁),hg ▸ k2.1⟩,k2.2⟩
        ⟨⟨vertexOf M (M.α d₂),hg ▸ k1.1⟩,k1.2⟩
      let p:=w.toPath;let L':=p.1.length
      have k9:∀i:Fin L',∃d ∈ Zp M,
          vertexOf M d=(p.1.getVert i.val).1.1/\vertexOf M (M.α d)=(p.1.getVert (i.val+1)).1.1:=fun i=>by
        obtain ⟨hne,d,h1,h2⟩:=p.1.adj_getVert_succ i.isLt;refine ⟨d,?_,h1,h2⟩;unfold Zp;dsimp only;rw [if_neg huv];exact ⟨h1.symm ▸ (Set.ext_iff.mp hg _).mpr (p.1.getVert i.val).1.2,h2.symm ▸ (Set.ext_iff.mp hg _).mpr (p.1.getVert (i.val+1)).1.2,h1.symm ▸ h2.symm ▸ hne⟩
      let e:Fin L'->Fin (2*n):=fun i=>Classical.choose (k9 i);have he:∀i:Fin L',e i ∈ Zp M/\vertexOf M (e i)=(p.1.getVert i.val).1.1/\vertexOf M (M.α (e i))=(p.1.getVert (i.val+1)).1.1:=fun i=>Classical.choose_spec (k9 i);refine ⟨L'+2,by omega,fun i=>if h0:i.val=0 then d₁ else if h1:i.val≤ L' then e ⟨i.val - 1,by omega⟩ else M.α d₂,fun k=>(p.1.getVert k.val).1.1,by simp,by simp [M.α_invol],?_,?_,?_,?_,?_⟩
      . intro i;dsimp only;split_ifs with h0 h1
        . exact hc
        . exact (he _).1
        . exact rootBlockD_α M hh
      . intro k₁ k₂ hk;have ve:=p.2.support_nodup;have ky:∀k:Fin (L'+1),p.1.support[k.val]'(by rw [Walk.length_support];omega)=p.1.getVert k.val:=fun k=>(Walk.getVert_eq_support_getElem p.1 (by omega)).symm;have k0:p.1.getVert k₁.val=p.1.getVert k₂.val:=sE (sE hk);rw [<- ky k₁,<- ky k₂] at k0;exact Fin.ext ((List.Nodup.getElem_inj_iff ve).mp k0)
      . intro k;exact ⟨(Set.ext_iff.mp hg _).mpr (p.1.getVert k.val).1.2,(p.1.getVert k.val).2⟩
      . intro i;dsimp only;split_ifs with h0 h1
        . exact ki
        . exact (he ⟨i.val - 1,by omega⟩).2.1
        . have hi:i.val=L'+1:=by have:=i.isLt;omega
          have v6:p.1.getVert L'=⟨⟨vertexOf M (M.α d₂),hg ▸ k1.1⟩,k1.2⟩:=Walk.getVert_length p.1;change vertexOf M (M.α d₂)=(p.1.getVert (i.val - 1)).1.1
          rw [show i.val - 1=L' by omega,v6]
      . intro i;dsimp only;split_ifs with h0 h1 h2
        . have v6:p.1.getVert 0=⟨⟨vertexOf M (M.α d₁),hg ▸ k2.1⟩,k2.2⟩:=Walk.getVert_zero p.1;change vertexOf M (M.α d₁)=(p.1.getVert i.val).1.1;rw [h0,v6]
        . omega
        . have:=(he ⟨i.val - 1,by omega⟩).2.2
          rwa [show i.val - 1+1=i.val by omega] at this
        . omega
        . omega
        . rw [M.α_invol];exact kh
  have vk:∃(t:ℕ) (ht:1≤ t) (b:Fin t->Fin (2*n)) (vB:Fin (t - 1)->Vertex M),b ⟨0,ht⟩=hb/\M.α (b ⟨t - 1,by omega⟩)=hf/\(∀j,b j ∉ Zp M)/\Function.Injective vB/\(∀k,vB k ∉ Zo M)/\(∀j:Fin t,vertexOf M (b j)=if h:j.val=0 then v else vB ⟨j.val - 1,by have:=j.isLt;omega⟩)/\
      (∀j:Fin t,vertexOf M (M.α (b j))=if h:j.val+1 < t then vB ⟨j.val,by omega⟩ else v):=by
    by_cases hloop:M.α hb=hf
    . exact ⟨1,le_rfl,fun _=>hb,fun k=>Fin.elim0 k,rfl,hloop,fun _=>kg,fun k=>Fin.elim0 k,fun k=>Fin.elim0 k,fun j=>by fin_cases j;simp [v],fun j=>by fin_cases j;simp [hloop,hg.symm,v]⟩
    . have kd:hb≠hf:=fun h=>hne_d (by subst h;rfl)
      have hα1:vertexOf M (M.α hb) ∉ Zo M:=fun hin=>by
        have hlv:vertexOf M hb=vertexOf M (M.α hb):=by
          by_cases huv:vertexOf M (rootDart M)=vertexOf M (M.α (rootDart M))
          . unfold Zo at h7 hin;dsimp only at h7 hin;rw [if_pos huv] at h7 hin;exact h7.trans hin.symm
          . exact by_contra fun hne=>kg (by unfold Zp;dsimp only;rw [if_neg huv];exact ⟨h7,hin,hne⟩)
        have v9:∀y,Zu M hb y->y=hb\/y=M.α hb:=fun y h=>by
          induction h with
          | refl=>exact Or.inl rfl
          | tail _ hs ih=>
            rcases ih with rfl | rfl
            . rcases hs.2.2 with rfl | ⟨hnv,_⟩;exact Or.inr rfl;exact absurd h7 hnv
            . rcases hs.2.2 with rfl | ⟨hnv,_⟩;exact Or.inl (M.α_invol _);exact absurd hin hnv
        rcases v9 hf vc with h | h;exact kd h.symm;exact hloop h.symm
      have hα2:vertexOf M (M.α hf) ∉ Zo M:=by
        rcases Zx M vc hα1 with h | h;exact h;exact absurd h8 h
      let h9:Fin (2*n)->Vertex M:=fun x=>
        if vertexOf M x ∈ Zo M then vertexOf M (M.α x) else vertexOf M x
      have ko:∀y,Zu M hb y->
          ∃hy:h9 y ∉ Zo M,
            ((underlyingGraph M).induce {w | w ∉ Zo M}).Reachable
              ⟨vertexOf M (M.α hb),hα1⟩ ⟨h9 y,hy⟩:=fun y hy=>by
        induction hy with
        | refl=>exact ⟨by simp [h9,h7,hα1],by simp only [h9,h7,↓reduceIte];exact sR _⟩
        | @tail x y _ hs ih=>
          obtain ⟨hxo,hrx⟩:=ih;rcases hs.2.2 with rfl | ⟨hnv,heq⟩
          . by_cases vb:vertexOf M x ∈ Zo M
            . have ha:h9 (M.α x)=h9 x:=by
                have vd:vertexOf M (M.α x) ∉ Zo M:=by simpa [h9,vb] using hxo
                simp [h9,vb,vd]
              refine ⟨by rw [ha];exact hxo,?_⟩
              convert hrx using 1;exact sE ha
            . by_cases va:vertexOf M (M.α x) ∈ Zo M
              . have ha:h9 (M.α x)=h9 x:=by simp [h9,vb,va,M.α_invol]
                refine ⟨by rw [ha];exact hxo,?_⟩
                convert hrx using 1;exact sE ha
              . have ha:h9 (M.α x)=vertexOf M (M.α x):=by simp [h9,va]
                have kv:h9 x=vertexOf M x:=by simp [h9,vb]
                refine ⟨by rw [ha];exact va,?_⟩
                by_cases heq:vertexOf M x=vertexOf M (M.α x)
                . convert hrx using 1;exact sE (by change h9 (M.α x)=h9 x;rw [ha,kv,heq])
                . have vg:((underlyingGraph M).induce {w | w ∉ Zo M}).Adj
                      ⟨h9 x,hxo⟩ ⟨h9 (M.α x),by rw [ha];exact va⟩:=by
                    change (underlyingGraph M).Adj (h9 x) (h9 (M.α x));rw [kv,ha];exact ⟨heq,x,rfl,rfl⟩
                  exact hrx.trans (aR vg)
          . have ha:h9 y=h9 x:=by simp [h9,hnv,<- heq]
            refine ⟨by rw [ha];exact hxo,?_⟩
            convert hrx using 1;exact sE ha
      obtain ⟨hc₂_n,⟨w⟩⟩:=ko hf vc
      have kt:h9 hf=vertexOf M (M.α hf):=by simp [h9,h8]
      let p:=(w.copy rfl (sE (show (⟨h9 hf,hc₂_n⟩:{w | w ∉ Zo M}).1=(⟨vertexOf M (M.α hf),hα2⟩:{w | w ∉ Zo M}).1 from kt))).toPath;let L':=p.1.length
      have k9:∀j:Fin L',∃d ∉ Zp M,
          vertexOf M d=(p.1.getVert j.val).1/\vertexOf M (M.α d)=(p.1.getVert (j.val+1)).1:=fun j=>by
        obtain ⟨_,d,h1,h2⟩:=p.1.adj_getVert_succ j.isLt
        exact ⟨d,fun hd=>(p.1.getVert j.val).2 (by
          change vertexOf M d=(p.1.getVert j.val).1 at h1;rw [<- h1];exact Zr M hd),h1,h2⟩
      let e:Fin L'->Fin (2*n):=fun j=>Classical.choose (k9 j);have he:∀j:Fin L',e j ∉ Zp M/\vertexOf M (e j)=(p.1.getVert j.val).1/\vertexOf M (M.α (e j))=(p.1.getVert (j.val+1)).1:=fun j=>Classical.choose_spec (k9 j);refine ⟨L'+2,by omega,fun j=>if h0:j.val=0 then hb else if h1:j.val≤ L' then e ⟨j.val - 1,by omega⟩ else M.α hf,fun k=>(p.1.getVert k.val).1,by simp,by simp [M.α_invol],?_,?_,?_,?_,?_⟩
      . intro j;dsimp only;split_ifs with h0 h1
        . exact kg
        . exact (he _).1
        . exact fun hd=>kz (M.α_invol hf ▸ rootBlockD_α M hd)
      . intro k₁ k₂ hk;have ve:=p.2.support_nodup;have ky:∀k:Fin (L'+1),p.1.support[k.val]'(by rw [Walk.length_support];omega)=p.1.getVert k.val:=fun k=>(Walk.getVert_eq_support_getElem p.1 (by omega)).symm;have k0:p.1.getVert k₁.val=p.1.getVert k₂.val:=sE hk;rw [<- ky k₁,<- ky k₂] at k0;exact Fin.ext ((List.Nodup.getElem_inj_iff ve).mp k0)
      . intro k;exact (p.1.getVert k.val).2
      . intro j;dsimp only;split_ifs with h0 h1
        . rfl
        . exact (he ⟨j.val - 1,by omega⟩).2.1
        . have hj:j.val=L'+1:=by have:=j.isLt;omega
          have v6:p.1.getVert L'=⟨vertexOf M (M.α hf),hα2⟩:=Walk.getVert_length p.1;change vertexOf M (M.α hf)=(p.1.getVert (j.val - 1)).1
          rw [show j.val - 1=L' by omega,v6]
      . intro j;dsimp only;split_ifs with h0 h1 h2
        . have v6:p.1.getVert 0=⟨vertexOf M (M.α hb),hα1⟩:=Walk.getVert_zero p.1;change vertexOf M (M.α hb)=(p.1.getVert j.val).1;rw [h0,v6]
        . omega
        . have:=(he ⟨j.val - 1,by omega⟩).2.2
          rwa [show j.val - 1+1=j.val by omega] at this
        . omega
        . omega
        . rw [M.α_invol];exact hg.symm
  obtain ⟨s,hs,a,vA,ha0,ha_end,haD,hvA_inj,hvA_prop,ha_v,ha'_v⟩:=vj;obtain ⟨t,ht,b,vB,hb0,hb_end,hbD,hvB_inj,hvB_prop,hb_v,hb'_v⟩:=vk;have k4:v ∈ Zo M:=h7;let ku:Unit ⊕ Fin (s - 1) ⊕ Fin (t - 1)->Vertex M:=Sum.elim (fun _=>v) (Sum.elim vA vB)
  have kn:Function.Injective ku:=by
    rintro (⟨⟩ | (k₁ | k₁)) (⟨⟩ | (k₂ | k₂)) h <;> dsimp only [ku,Sum.elim] at h
    . rfl
    . exact absurd h.symm (hvA_prop k₂).2
    . exact absurd (h ▸ k4) (hvB_prop k₂)
    . exact absurd h (hvA_prop k₁).2
    . exact cA Sum.inr (cA Sum.inl (hvA_inj h))
    . exact absurd (h ▸ (hvA_prop k₁).1) (hvB_prop k₂)
    . exact absurd (h.symm ▸ k4) (hvB_prop k₁)
    . exact absurd (h.symm ▸ (hvA_prop k₂).1) (hvB_prop k₁)
    . exact cA Sum.inr (cA Sum.inr (hvB_inj h))
  have v7:Function.Injective (fun x:(Fin s ⊕ Fin s) ⊕ (Fin t ⊕ Fin t)=>
      match x with
      | Sum.inl (Sum.inl i)=>a i
      | Sum.inl (Sum.inr i)=>M.α (a i)
      | Sum.inr (Sum.inl j)=>b j
      | Sum.inr (Sum.inr j)=>M.α (b j)):=by
    have k6:∀(i:Fin s) (j:Fin t),a i≠b j/\a i≠M.α (b j)/\M.α (a i)≠b j/\M.α (a i)≠M.α (b j):=fun i j=>
      ⟨fun h=>hbD j (h ▸ haD i),fun h=>hbD j (M.α_invol (b j) ▸ rootBlockD_α M (h ▸ haD i)),fun h=>hbD j (h ▸ rootBlockD_α M (haD i)),fun h=>hbD j (M.α.injective h ▸ haD i)⟩
    have v1:Function.Injective a:=fun hu hq h=>by
      have hv:=cA (vertexOf M) h;rw [ha_v,ha_v] at hv
      split_ifs at hv with h1 h2
      . exact Fin.ext (by omega)
      . exact absurd hv.symm (hvA_prop _).2
      . exact absurd hv (hvA_prop _).2
      . have:=hvA_inj hv;simp only [Fin.mk.injEq] at this;exact Fin.ext (by omega)
    have km:∀hu hq:Fin s,a hu≠M.α (a hq):=fun hu hq h=>by
      have hv:=cA (vertexOf M) h;rw [ha_v,ha'_v] at hv;have k7:=cA (fun d=>vertexOf M (M.α d)) h;rw [M.α_invol,ha'_v,ha_v] at k7
      split_ifs at hv with h1 h2
      . exact absurd hv.symm (hvA_prop _).2
      . have kq:hu=⟨0,hs⟩:=Fin.ext h1;have kp:hq=⟨s - 1,by omega⟩:=Fin.ext (by have:=hq.isLt;dsimp;omega);rw [kq,kp,ha0,ha_end] at h;exact hne_d h
      . have v5:=hvA_inj hv;simp only [Fin.mk.injEq] at v5
        split_ifs at k7 with h3 h4 h5
        . exact absurd k7 (hvA_prop _).2
        . have kx:=hvA_inj k7;simp only [Fin.mk.injEq] at kx;omega
        . have kq:M.α (a hu)=d₂:=by
            have:hu=⟨s - 1,by omega⟩:=Fin.ext (by have:=hu.isLt;dsimp;omega)
            rw [this,ha_end]
          have kp:a hq=d₁:=by
            have:hq=⟨0,hs⟩:=Fin.ext h5
            rw [this,ha0]
          have h':=cA M.α h;rw [M.α_invol,kq,kp] at h';exact hne_d h'.symm
        . exact absurd k7.symm (hvA_prop _).2
      . exact absurd hv (hvA_prop _).2
    have v0:Function.Injective b:=fun hp ho h=>by
      have hv:=cA (vertexOf M) h;rw [hb_v,hb_v] at hv
      split_ifs at hv with h1 h2
      . exact Fin.ext (by omega)
      . exact absurd (hv ▸ k4) (hvB_prop _)
      . exact absurd (hv.symm ▸ k4) (hvB_prop _)
      . have:=hvB_inj hv;simp only [Fin.mk.injEq] at this;exact Fin.ext (by omega)
    have kl:∀hp ho:Fin t,b hp≠M.α (b ho):=fun hp ho h=>by
      have hv:=cA (vertexOf M) h;rw [hb_v,hb'_v] at hv;have k7:=cA (fun d=>vertexOf M (M.α d)) h;rw [M.α_invol,hb'_v,hb_v] at k7
      split_ifs at hv with h1 h2
      . exact absurd (hv ▸ k4) (hvB_prop _)
      . have kq:hp=⟨0,ht⟩:=Fin.ext h1;have kp:ho=⟨t - 1,by omega⟩:=Fin.ext (by have:=ho.isLt;dsimp;omega);rw [kq,kp,hb0,hb_end] at h;exact hne_d (by subst h;rfl)
      . have v5:=hvB_inj hv;simp only [Fin.mk.injEq] at v5
        split_ifs at k7 with h3 h4 h5
        . exact absurd (k7.symm ▸ k4) (hvB_prop _)
        . have kx:=hvB_inj k7;simp only [Fin.mk.injEq] at kx;omega
        . have kq:M.α (b hp)=hf:=by
            have:hp=⟨t - 1,by omega⟩:=Fin.ext (by have:=hp.isLt;dsimp;omega)
            rw [this,hb_end]
          have kp:b ho=hb:=by
            have:ho=⟨0,ht⟩:=Fin.ext h5
            rw [this,hb0]
          have h':=cA M.α h;rw [M.α_invol,kq,kp] at h';exact hne_d (by subst h';rfl)
        . exact absurd (k7 ▸ k4) (hvB_prop _)
      . exact absurd (hv.symm ▸ k4) (hvB_prop _)
    rintro ((hu | hu) | (hp | hp)) ((hq | hq) | (ho | ho)) h
    . exact cA (Sum.inl ∘ Sum.inl) (v1 h)
    . exact absurd h (km hu hq)
    . exact absurd h (k6 hu ho).1
    . exact absurd h (k6 hu ho).2.1
    . exact absurd h.symm (km hq hu)
    . exact cA (Sum.inl ∘ Sum.inr) (v1 (M.α.injective h))
    . exact absurd h (k6 hu ho).2.2.1
    . exact absurd h (k6 hu ho).2.2.2
    . exact absurd h.symm (k6 hq hp).1
    . exact absurd h.symm (k6 hq hp).2.2.1
    . exact cA (Sum.inr ∘ Sum.inl) (v0 h)
    . exact absurd h (kl hp ho)
    . exact absurd h.symm (k6 hq hp).2.1
    . exact absurd h.symm (k6 hq hp).2.2.2
    . exact absurd h.symm (kl ho hp)
    . exact cA (Sum.inr ∘ Sum.inr) (v0 (M.α.injective h))
  exact Zn M hs ht a b v7 ku kn
    (fun i=>by rw [ha_v i];split_ifs <;> rfl)
    (fun i=>by rw [ha'_v i];split_ifs <;> rfl)
    (fun j=>by rw [hb_v j];split_ifs <;> rfl)
    (fun j=>by rw [hb'_v j];split_ifs <;> rfl)
    ⟨kf,kb,ka,hp₃_lt⟩
    (ha0.symm ▸ v4) (fun r hr hlt=>ha0.symm ▸ kk r hr hlt)
    (by rw [ha0,hb0];exact k8)
    (by rw [ha0,ha_end];exact k5)
    (by rw [ha0,hb_end];exact ke)
private lemma Q7 {α β:Type*} (f:α->β) (π:Pm α) (ρ:Pm β)
    (hf:∀x,f (π x)=ρ (f x)) (z:ℤ) (x:α):f ((π ^ z) x)=(ρ ^ z) (f x):=by
  have h7:∀x,f (π⁻¹ x)=ρ⁻¹ (f x):=fun x=>ρ.injective (by
    have h1:ρ (ρ⁻¹ (f x))=f x:=by change ρ (ρ.symm (f x))=f x;simp
    have h2:π (π⁻¹ x)=x:=by change π (π.symm x)=x;simp
    rw [h1,<- hf,h2])
  induction z using Int.induction_on with
  | zero=>simp
  | succ n ih=>
    rw [add_comm,zpow_add,zpow_one,zpow_add,zpow_one,pM,pM,hf,ih]
  | pred n ih=>
    rw [sub_eq_add_neg,add_comm,zpow_add,zpow_neg_one,zpow_add,zpow_neg_one,pM,pM,h7,ih]
private lemma Q8 {D:Type*} [Finite D] (α:Pm D)
    (ha:∀d,α (α d)=d) (hg:∀d,α d≠d):2 ∣ Nat.card D:=by
  classical
  have:Fintype D:=Fintype.ofFinite D
  let e:D ≃ Fin (Fintype.card D):=Fintype.equivFin D;let h7:Pm (Fin (Fintype.card D)):=e.symm.trans (α.trans e)
  have h8:∀x,h7 (h7 x)=x:=fun x=>by simp [h7,ha]
  have hb:∀x,h7 x≠x:=fun x h=>hg (e.symm x) (e.injective (by simpa [h7] using h));let S:Finset (Fin (Fintype.card D)):=Finset.univ.filter (fun x=>x < h7 x)
  have hf:Nat.card D=2*S.card:=by
    rw [Nat.card_eq_fintype_card]
    have hc:Disjoint S (S.image h7):=by
      rw [Finset.disjoint_left];intro x hx1 hx2;rw [Finset.mem_image] at hx2;obtain ⟨y,hy,rfl⟩:=hx2;rw [Finset.mem_filter] at hx1 hy
      have:h7 (h7 y)=y:=h8 y
      rw [this] at hx1;exact lt_asymm hy.2 hx1.2
    have h9:S ∪ S.image h7=univ:=by
      ext x;simp only [S,Finset.mem_union,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,iff_true];rcases lt_trichotomy x (h7 x) with h | h | h
      . exact Or.inl h
      . exact absurd h.symm (hb x)
      . exact Or.inr ⟨h7 x,by rwa [h8],h8 x⟩
    have h1:=cA Finset.card h9;rw [Finset.card_union_of_disjoint hc,Finset.card_image_of_injective _ h7.injective,Finset.card_univ,Fintype.card_fin] at h1;omega
  exact ⟨S.card,hf⟩
private noncomputable def Zg.mo {D:Type*} [Finite D] [DecidableEq D]
    (M:Zg D) (k7:2*(numOrbits M.σ+numOrbits (M.σ*M.α))=M.m9+4*M.m8)
    (P:D->Prop) [DecidablePred P] (hα:∀d,P d->P (M.α d)) (k4:∀d,P d->M.α d≠d)
    (r:D) (hr:P r)
    (hconn:∀(M':Zg D),(∀d,P d->M'.α d=M.α d)->(∀d,¬ P d->M'.α d=d)->(∀x y,P x->P y->(SameOrbit M'.σ x y↔SameOrbit M.σ x y))->∀x y,P x->P y->M'.m4 x y) :
    { A:Zh {d:D // P d} //
      (∀x:{d // P d},(A.α x).1=M.α x.1)/\
      A.root=⟨r,hr⟩/\
      (∀x y:{d // P d},SameOrbit A.σ x y↔SameOrbit M.σ x.1 y.1)/\
      (∀x:{d // P d},∀k:ℕ,0 < k->P ((M.σ ^ k) x.1)->
        (∀j,0 < j->j < k->¬ P ((M.σ ^ j) x.1))->(A.σ x).1=(M.σ ^ k) x.1) }:=by
  classical
  have k5:=M.mf k7 P hα;let M':Zg D:=k5.choose;have k3:=k5.choose_spec;have hf:∀d,P d->M'.α d=M.α d:=k3.1;have hg:∀d,¬ P d->M'.α d=d:=k3.2.1;have hl:∀x y,P x->P y->(SameOrbit M'.σ x y↔SameOrbit M.σ x y):=k3.2.2.1;have k2:∀x,P x->∀k:ℕ,0 < k->P ((M.σ ^ k) x)->(∀j,0 < j->j < k->¬ P ((M.σ ^ j) x))->M'.σ x=(M.σ ^ k) x:=k3.2.2.2.1;have hpl':2*(numOrbits M'.σ+numOrbits (M'.σ*M'.α))=M'.m9+4*M'.m8:=k3.2.2.2.2;have hi:∀d,¬ P d->M'.σ d=d:=fun d hd=>M'.fix_imp d (hg d hd)
  have h7:∀d,P d->P (M'.α d):=fun d hd=>by rw [hf d hd];exact hα d hd
  have hc:∀d,P d->P (M'.σ d):=fun d hd=>by_contra fun hn=>by
    have h1:=hi (M'.σ d) hn;exact hn (by rw [M'.σ.injective h1];exact hd)
  have hh:∀d,P d->P (M'.σ⁻¹ d):=fun d hd=>by_contra fun hn=>by
    have h1:=hi (M'.σ⁻¹ d) hn
    have h2:M'.σ (M'.σ⁻¹ d)=d:=by change M'.σ (M'.σ.symm d)=d;simp
    exact hn (by rw [<- h1,h2];exact hd)
  let k0:Pm {d // P d}:=
    { toFun:=fun x=>⟨M'.α x.1,h7 x.1 x.2⟩
      invFun:=fun x=>⟨M'.α x.1,h7 x.1 x.2⟩
      left_inv:=fun x=>sE (M'.α_invol x.1)
      right_inv:=fun x=>sE (M'.α_invol x.1) }
  let hj:Pm {d // P d}:=
    { toFun:=fun x=>⟨M'.σ x.1,hc x.1 x.2⟩
      invFun:=fun x=>⟨M'.σ⁻¹ x.1,hh x.1 x.2⟩
      left_inv:=fun x=>sE (by change M'.σ.symm (M'.σ x.1)=x.1;simp)
      right_inv:=fun x=>sE (by change M'.σ (M'.σ.symm x.1)=x.1;simp) }
  have h9:∀(z:ℤ) (x:{d // P d}),((hj ^ z) x).1=(M'.σ ^ z) x.1:=fun z x=>
    Q7 Subtype.val hj M'.σ (fun _=>rfl) z x
  have k1:∀x y:{d // P d},SameOrbit hj x y↔SameOrbit M.σ x.1 y.1:=fun x y=>by
    rw [<- hl x.1 y.1 x.2 y.2];exact ⟨fun ⟨z,hz⟩=>⟨z,by rw [<- h9 z x,hz]⟩,fun ⟨z,hz⟩=>⟨z,sE (by rw [h9 z x,hz])⟩⟩
  let e:{d // P d} ⊕ {d // ¬ P d} ≃ D:=Equiv.sumCompl P
  have hq:numOrbits (1:Pm {d // ¬ P d})=Nat.card {d // ¬ P d}:=by
    unfold numOrbits
    exact (nCC (Equiv.ofBijective (Quotient.mk (orbitSetoid 1))
      ⟨fun _ _ h=>by obtain ⟨_,hk⟩:=qE h;simpa using hk,fun u=>by induction u using Quotient.ind with | _ d=>exact ⟨d,rfl⟩⟩)).symm
  have hV:numOrbits M'.σ=numOrbits hj+Nat.card {d // ¬ P d}:=by
    rw [<- hq,<- Z6 hj 1]
    exact (Z4 e (Equiv.Perm.sumCongr hj 1) M'.σ (by
      rintro (x | y)
      . rfl
      . exact (hi y.1 y.2).symm)).symm
  have hF:numOrbits (M'.σ*M'.α)=numOrbits (hj*k0)+Nat.card {d // ¬ P d}:=by
    rw [<- hq,<- Z6 (hj*k0) 1]
    exact (Z4 e (Equiv.Perm.sumCongr (hj*k0) 1) (M'.σ*M'.α) (by
      rintro (x | y)
      . rfl
      . simp only [Equiv.Perm.sumCongr_apply,Sum.map_inr,Equiv.Perm.one_apply,e,Equiv.sumCompl_apply_inr,pM];rw [hg y.1 y.2,hi y.1 y.2])).symm
  have hact:M'.m9=Nat.card {d // P d}:=by
    unfold Zg.m9;refine nCC ⟨fun x=>⟨x.1,by_contra fun hn=>x.2 (hg x.1 hn)⟩,fun x=>⟨x.1,by rw [hf x.1 x.2];exact k4 x.1 x.2⟩,fun _=>rfl,fun _=>rfl⟩
  have h8:∀a b,M'.m4 a b->(P a↔P b):=fun a b hab=>by
    induction hab with
    | refl=>exact Iff.rfl
    | tail _ hs ih=>
      rcases hs with rfl | rfl
      . exact ih.trans ⟨fun h=>h7 _ h,fun h=>by_contra fun hn=>hn (hg _ hn ▸ h)⟩
      . exact ih.trans ⟨fun h=>hc _ h,fun h=>by_contra fun hn=>hn (hi _ hn ▸ h)⟩
  have hx:∀a b,¬ P a->M'.m4 a b->a=b:=fun a b hna hab=>by
    induction hab with
    | refl=>rfl
    | tail _ hs ih=>
      subst ih;rcases hs with rfl | rfl
      . exact (hg a hna).symm
      . exact (hi a hna).symm
  have hC:M'.m8=1+Nat.card {d // ¬ P d}:=by
    unfold Zg.m8
    have ho:Unit ⊕ {d // ¬ P d} ≃ Quotient M'.m7:=
      Equiv.ofBijective (Sum.elim (fun _=>Quotient.mk M'.m7 r) (fun y=>Quotient.mk M'.m7 y.1))
        ⟨by
          rintro (⟨⟩ | ht) (⟨⟩ | hy) h
          . rfl
          . exfalso;exact hy.2 ((h8 r hy.1 (qE h)).mp hr)
          . exfalso;exact ht.2 ((h8 ht.1 r (qE h)).mpr hr)
          . exact cA Sum.inr (sE (hx ht.1 hy.1 ht.2 (qE h))),
         by
          intro q;induction q using Quotient.ind with | _ d=>
          by_cases hd:P d
          . exact ⟨Sum.inl (),qS (hconn M' hf hg hl r d hr hd)⟩
          . exact ⟨Sum.inr ⟨d,hd⟩,rfl⟩⟩
    rw [<- nCC ho,Nat.card_sum];simp
  let PM:Zg {d // P d}:={ α:=k0,σ:=hj,α_invol:=fun x=>sE (M'.α_invol x.1),fix_imp:=fun x h=>absurd (cA Subtype.val h) (by change M'.α x.1≠x.1;rw [hf x.1 x.2];exact k4 x.1 x.2) }
  have hp:∀x y:{d // P d},PM.m4 x y:=fun x y=>by
    have k6:=hconn M' hf hg hl x.1 y.1 x.2 y.2
    suffices ∀a b:D,M'.m4 a b->∀(ha:P a) (hb:P b),PM.m4 ⟨a,ha⟩ ⟨b,hb⟩ from
      this x.1 y.1 k6 x.2 y.2
    intro a b hab
    induction hab with
    | refl=>intro ha hb;exact rR
    | @tail u w h1 hs ih=>
      intro ha hw;have hu:P u:=(h8 a u h1).mp ha;refine rT (ih ha hu) (rS ?_);rcases hs with rfl | rfl
      . exact Or.inl (sE rfl)
      . exact Or.inr (sE rfl)
  refine ⟨{ toZg:=PM
            α_fpfree:=fun x h=>k4 x.1 x.2 (by rw [<- hf x.1 x.2];exact cA Subtype.val h)
            root:=⟨r,hr⟩
            connected:=hp
            planar:=by change 2*(numOrbits hj+numOrbits (hj*k0))=Nat.card {d // P d}+4;omega },
    fun x=>hf x.1 x.2,rfl,k1,fun x k hk0 hPk hmin=>k2 x.1 x.2 k hk0 hPk hmin⟩
private lemma Q9 (m:ℕ):Finite (LM m):=by
  refine Finite.of_injective (fun M:LM m=>(M.α,M.σ)) fun M₁ M₂ h=>?_
  cases M₁;cases M₂;simp only [Prod.mk.injEq] at h;rcases h with ⟨rfl,rfl⟩;rfl
private lemma Qa (m:ℕ):Finite (RM m):=have:=Q9 m;Quotient.finite _
private def Qb:ℕ->Type
  | 0=>Unit
  | m+1=>RM (m+1)
private lemma Qc (m:ℕ):Finite (Qb m):=by
  cases m;exact inferInstanceAs (Finite Unit);exact Qa _
private lemma Qd (m:ℕ):Nat.card (Qb m)=mapCount m:=by
  cases m <;> simp [Qb,mapCount]
private noncomputable def Qe:∀{m:ℕ},Qb m->(0 < m->LM m)
  | 0,_,h=>absurd h (Nat.not_lt_zero 0)
  | _+1,q,_=>q.out
private lemma Qf {n:ℕ} {M₁ M₂:LM n} {π:Pm (Fin (2*n))}
    (h0:π (rootDart M₁)=rootDart M₂) (hα:∀d,π (M₁.α d)=M₂.α (π d))
    (hσ:∀d,π (M₁.σ d)=M₂.σ (π d)) (d:Fin (2*n)) :
    d ∈ Zp M₁↔π d ∈ Zp M₂:=by
  let e:=mapIso_vertexEquiv hσ;have hb:∀x,e (vertexOf M₁ x)=vertexOf M₂ (π x):=fun _=>rfl
  have h9:e (vertexOf M₁ (rootDart M₁))=vertexOf M₂ (rootDart M₂):=by rw [hb,h0]
  have ha:e (vertexOf M₁ (M₁.α (rootDart M₁)))=vertexOf M₂ (M₂.α (rootDart M₂)):=by rw [hb,hα,h0]
  have hh:∀v:Vertex M₁,v ∈ Zo M₁↔e v ∈ Zo M₂:=fun v=>by
    unfold Zo;dsimp only
    have h7:vertexOf M₁ (rootDart M₁)=vertexOf M₁ (M₁.α (rootDart M₁))↔
        vertexOf M₂ (rootDart M₂)=vertexOf M₂ (M₂.α (rootDart M₂)):=by
      rw [<- h9,<- ha];exact e.injective.eq_iff.symm
    by_cases huv:vertexOf M₁ (rootDart M₁)=vertexOf M₁ (M₁.α (rootDart M₁))
    . rw [if_pos huv,if_pos (h7.mp huv)];simp only [Set.mem_singleton_iff,<- h9];exact e.injective.eq_iff.symm
    . rw [if_neg huv,if_neg (mt h7.mpr huv)];dsimp only [Set.mem_ofPred_eq]
      let ho:∀c:Vertex M₁,(underlyingGraph M₁).induce {w | w≠c} →g
          (underlyingGraph M₂).induce {w | w≠e c}:=fun c=>
        { toFun:=fun ⟨w,hw⟩=>⟨e w,fun h=>hw (e.injective h)⟩
          map_rel':=fun {a b} hab=>(mapIso_adj_iff hα hσ a.1 b.1).mp hab }
      let hf:∀c:Vertex M₁,(underlyingGraph M₂).induce {w | w≠e c} →g
          (underlyingGraph M₁).induce {w | w≠c}:=fun c=>
        { toFun:=fun ⟨w,hw⟩=>⟨e.symm w,fun h=>hw (by rw [<- h,e.apply_symm_apply])⟩
          map_rel':=fun {a b} hab=>(mapIso_adj_iff hα hσ (e.symm a.1) (e.symm b.1)).mpr (by
            change (underlyingGraph M₂).Adj (e (e.symm a.1)) (e (e.symm b.1));rw [e.apply_symm_apply,e.apply_symm_apply];exact hab) }
      constructor
      . intro h h8 ⟨hne,hnr⟩;have hc:e (e.symm h8)=h8:=e.apply_symm_apply h8;apply h (e.symm h8);refine ⟨fun heq=>hne (by rw [<- hc,heq]),fun z hz hzc hx hz' ⟨w⟩=>?_⟩
        have hq:e z=vertexOf M₂ (rootDart M₂)\/e z=vertexOf M₂ (M₂.α (rootDart M₂)):=by
          rcases hz with rfl | rfl;exact Or.inl h9;exact Or.inr ha
        have hi:e z≠h8:=fun heq=>hzc (e.injective (heq.trans hc.symm))
        have hl:((underlyingGraph M₂).induce {w | w≠e (e.symm h8)}).Reachable
            ⟨e v,fun h=>hne (h.trans hc)⟩ ⟨e z,fun h=>hi (h.trans hc)⟩:=
          ⟨(w.map (ho (e.symm h8))).copy (sE rfl) (sE rfl)⟩
        have hp:((underlyingGraph M₂).induce {w | w≠h8}).Reachable ⟨e v,hne⟩ ⟨e z,hi⟩:=by
          revert hl;generalize e (e.symm h8)=c' at hc;subst hc;exact id
        exact hnr (e z) hq hi hne hi hp
      . intro h hg ⟨hne,hnr⟩;apply h (e hg);refine ⟨fun heq=>hne (e.injective heq),fun z hz hzc hx hz' ⟨w⟩=>?_⟩
        have hr:e.symm z=vertexOf M₁ (rootDart M₁)\/e.symm z=vertexOf M₁ (M₁.α (rootDart M₁)):=by
          rcases hz with rfl | rfl
          . exact Or.inl (e.injective (by rw [e.apply_symm_apply,h9]))
          . exact Or.inr (e.injective (by rw [e.apply_symm_apply,ha]))
        have hj:e.symm z≠hg:=fun heq=>hzc (by rw [<- heq,e.apply_symm_apply])
        have hn:((underlyingGraph M₁).induce {w | w≠hg}).Reachable
            ⟨e.symm (e v),fun h=>hne (by rwa [e.symm_apply_apply] at h)⟩ ⟨e.symm z,hj⟩:=
          ⟨(w.map (hf hg)).copy (sE rfl) (sE rfl)⟩
        have hp:((underlyingGraph M₁).induce {w | w≠hg}).Reachable ⟨v,hne⟩ ⟨e.symm z,hj⟩:=by
          have:(⟨e.symm (e v),fun h=>hne (by rwa [e.symm_apply_apply] at h)⟩:{w | w≠hg})=⟨v,hne⟩:=sE (e.symm_apply_apply v)
          rwa [this] at hn
        exact hnr (e.symm z) hr hj hne hj hp
  unfold Zp;dsimp only
  have h7:vertexOf M₁ (rootDart M₁)=vertexOf M₁ (M₁.α (rootDart M₁))↔
      vertexOf M₂ (rootDart M₂)=vertexOf M₂ (M₂.α (rootDart M₂)):=by
    rw [<- h9,<- ha];exact e.injective.eq_iff.symm
  by_cases huv:vertexOf M₁ (rootDart M₁)=vertexOf M₁ (M₁.α (rootDart M₁))
  . rw [if_pos huv,if_pos (h7.mp huv)];simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rw [<- h0,<- hα];exact ⟨fun h=>by rcases h with rfl | rfl;exact Or.inl rfl;exact Or.inr rfl,fun h=>by rcases h with h | h;exact Or.inl (π.injective h);exact Or.inr (π.injective h)⟩
  . rw [if_neg huv,if_neg (mt h7.mpr huv)];dsimp only [Set.mem_ofPred_eq];rw [hh,hh,hb,hb,hα]
    have:vertexOf M₁ d≠vertexOf M₁ (M₁.α d)↔vertexOf M₂ (π d)≠vertexOf M₂ (M₂.α (π d)):=by
      rw [<- hα,<- hb,<- hb];exact not_congr e.injective.eq_iff.symm
    rw [this]
private abbrev Qg (k:ℕ) (e:Fin (2*k)->ℕ):=Fin (2*k) ⊕ Σ i:Fin (2*k),Fin (2*e i)
private lemma Qh (k:ℕ) (e:Fin (2*k)->ℕ) :
    Nat.card (Qg k e)=2*(k+∑ i:Fin (2*k),e i):=by
  rw [Nat.card_sum,Nat.card_fin,Nat.card_eq_fintype_card];simp only [Fintype.card_sigma,Fintype.card_fin];rw [<- Finset.mul_sum];omega
private noncomputable def Qi {k:ℕ} (K:LM k) (e:Fin (2*k)->ℕ)
    (Ms:∀i:Fin (2*k),Qb (e i)) :
    { G:Zh (Qg k e) //
      G.root=Sum.inl (rootDart K)/\
      (∀i,G.α (Sum.inl i)=Sum.inl (K.α i))/\
      (∀(i:Fin (2*k)) (d:Fin (2*e i)) (hi:0 < e i),G.α (Sum.inr ⟨i,d⟩)=Sum.inr ⟨i,(Qe (Ms i) hi).α d⟩)/\
      (∀i,G.σ (Sum.inl i)=if hi:0 < e i then Sum.inr ⟨i,rootDart (Qe (Ms i) hi)⟩ else Sum.inl (K.σ i))/\
      (∀(i:Fin (2*k)) (d:Fin (2*e i)) (hi:0 < e i),
        G.σ (Sum.inr ⟨i,d⟩)=
          if d=(Qe (Ms i) hi).σ⁻¹ (rootDart (Qe (Ms i) hi)) then Sum.inl (K.σ i)
          else Sum.inr ⟨i,(Qe (Ms i) hi).σ d⟩) }:=by
  classical
  let h7:∀(i:Fin (2*k)),0 < e i->LM (e i):=fun i hi=>Qe (Ms i) hi
  let hg:Pm (Qg k e):=
    Equiv.Perm.sumCongr K.α
      (Equiv.sigmaCongrRight fun i=>
        if hi:0 < e i then (h7 i hi).α else 1)
  let hc:Pm (Qg k e):=
    Equiv.Perm.sumCongr K.σ
      (Equiv.sigmaCongrRight fun i=>
        if hi:0 < e i then (h7 i hi).σ else 1)
  have hf:∀(i:Fin (2*k)) (d:Fin (2*e i)) (hi:0 < e i),
      hg (Sum.inr ⟨i,d⟩)=Sum.inr ⟨i,(h7 i hi).α d⟩:=fun i d hi=>by
    simp only [hg,Equiv.Perm.sumCongr_apply,Sum.map_inr,Equiv.sigmaCongrRight_apply,dif_pos hi]
  have hh:∀(i:Fin (2*k)) (d:Fin (2*e i)) (hi:0 < e i),
      hc (Sum.inr ⟨i,d⟩)=Sum.inr ⟨i,(h7 i hi).σ d⟩:=fun i d hi=>by
    simp only [hc,Equiv.Perm.sumCongr_apply,Sum.map_inr,Equiv.sigmaCongrRight_apply,dif_pos hi]
  have hb:∀x,hg (hg x)=x:=by
    rintro (i | ⟨i,d⟩)
    . exact cA Sum.inl (K.α_invol i)
    . have hi:0 < e i:=by have:=d.isLt;omega
      rw [hf i d hi,hf i _ hi,(h7 i hi).α_invol]
  have k1:∀x,hg x≠x:=by
    rintro (i | ⟨i,d⟩) h
    . exact K.α_fpfree i (slI h)
    . have hi:0 < e i:=by have:=d.isLt;omega
      rw [hf i d hi] at h;exact (h7 i hi).α_fpfree d (eHq (sgI (srI h)).2)
  let hy:∀(i:Fin (2*k)),0 < e i->Fin (2*e i):=fun i hi=>(h7 i hi).σ⁻¹ (rootDart (h7 i hi))
  let sw:Fin (2*k)->Pm (Qg k e):=fun i=>
    if hi:0 < e i then eSw (Sum.inl i) (Sum.inr ⟨i,hy i hi⟩) else 1
  let h9:Finset (Fin (2*k))->Qg k e->Qg k e:=fun S x=>
    match x with
    | Sum.inl i=>if h:i ∈ S/\0 < e i then Sum.inr ⟨i,hy i h.2⟩ else Sum.inl i
    | Sum.inr ⟨i,d⟩=>if h:i ∈ S/\0 < e i then if d=hy i h.2 then Sum.inl i else Sum.inr ⟨i,d⟩ else Sum.inr ⟨i,d⟩
  have hx:∀S x,h9 S (h9 S x)=x:=fun S x=>by
    rcases x with i | ⟨i,d⟩
    . dsimp only [h9];split_ifs <;> simp_all
    . dsimp only [h9];split_ifs <;> simp_all
  let h8:Finset (Fin (2*k))->Pm (Qg k e):=fun S=>
    { toFun:=h9 S,invFun:=h9 S,left_inv:=hx S,right_inv:=hx S }
  have k4:h8 ∅=1:=by
    ext x;rcases x with i | ⟨i,d⟩ <;> simp [h8,h9]
  have k2:∀(S:Finset (Fin (2*k))) (a:Fin (2*k)),a ∉ S->
      h8 (insert a S)=h8 S*sw a:=fun S a ha=>by
    ext x;simp only [pM,h8,Equiv.coe_fn_mk,sw];rcases x with i | ⟨i,d⟩
    . by_cases kf:i=a
      . subst kf
        by_cases hi:0 < e i
        . simp [h9,hi,ha]
        . simp [h9,hi,ha]
      . by_cases ko:0 < e a
        . rw [dif_pos ko,sW (fun h=>kf (slI h)) (by simp)];simp [h9,kf]
        . rw [dif_neg ko];simp [h9,kf]
    . by_cases kf:i=a
      . subst kf
        have hi:0 < e i:=by have:=d.isLt;omega
        rw [dif_pos hi]
        by_cases hd:d=hy i hi
        . rw [hd,Equiv.swap_apply_right];simp [h9,hi,ha]
        . rw [sW (by simp)
            (fun h:(Sum.inr ⟨i,d⟩:Qg k e)=Sum.inr ⟨i,hy i hi⟩=>hd (eHq (sgI (srI h)).2))]
          simp [h9,hi,ha,hd]
      . by_cases ko:0 < e a
        . rw [dif_pos ko,sW (by simp) (fun h=>kf (cA Sigma.fst (srI h)))];simp [h9,kf]
        . rw [dif_neg ko];simp [h9,kf]
  let k5:Pm (Qg k e):=hc*h8 univ
  have hn:∀i,k5 (Sum.inl i)=
      if hi:0 < e i then Sum.inr ⟨i,rootDart (h7 i hi)⟩ else Sum.inl (K.σ i):=fun i=>by
    simp only [k5,pM,h8,Equiv.coe_fn_mk,h9,Finset.mem_univ,true_and]
    split_ifs with hi
    . rw [hh i _ hi]
      exact cA Sum.inr (sgE rfl (hEq (by
        change (h7 i hi).σ ((h7 i hi).σ.symm (rootDart (h7 i hi)))=_;exact eA _ _)))
    . rfl
  have hl:∀(i:Fin (2*k)) (d:Fin (2*e i)),
      let hi:0 < e i:=by have:=d.isLt;omega
      k5 (Sum.inr ⟨i,d⟩)=
        if d=hy i hi then Sum.inl (K.σ i) else Sum.inr ⟨i,(h7 i hi).σ d⟩:=fun i d=>by
    have hi:0 < e i:=by have:=d.isLt;omega
    dsimp only;simp only [k5,pM,h8,Equiv.coe_fn_mk,h9,Finset.mem_univ,true_and,dif_pos hi]
    split_ifs with hd
    . rfl
    . exact hh i d hi
  have k3:∀(i:Fin (2*k)) (hi:0 < e i),SameOrbit k5 (Sum.inl i) (Sum.inr ⟨i,rootDart (h7 i hi)⟩):=fun i hi=>
    ⟨1,by simp [hn,dif_pos hi]⟩
  have k0:∀i,SameOrbit k5 (Sum.inl i) (Sum.inl (K.σ i)):=fun i=>by
    by_cases hi:0 < e i
    . have kn:∀m:ℕ,(∀j < m,((h7 i hi).σ ^ j) (rootDart (h7 i hi))≠hy i hi)->
          SameOrbit k5 (Sum.inr ⟨i,rootDart (h7 i hi)⟩) (Sum.inr ⟨i,((h7 i hi).σ ^ m) (rootDart (h7 i hi))⟩):=by
        intro m;induction m with
        | zero=>intro _;simp;exact (sO k5).refl _
        | succ m ih=>
          intro hne;have h1:=ih (fun j hj=>hne j (Nat.lt_succ_of_lt hj))
          have kl:k5 (Sum.inr ⟨i,((h7 i hi).σ ^ m) (rootDart (h7 i hi))⟩)=
              Sum.inr ⟨i,((h7 i hi).σ ^ (m+1)) (rootDart (h7 i hi))⟩:=by
            rw [hl,if_neg (hne m (Nat.lt_succ_self m)),pSc,pM]
          exact (sO k5).trans h1 ⟨1,by simpa using kl⟩
      obtain ⟨m,hm⟩:=(Z0 (h7 i hi).σ (rootDart (h7 i hi)) (hy i hi)).mp ⟨-1,by simp [hy]⟩;have ky:∃m,((h7 i hi).σ ^ m) (rootDart (h7 i hi))=hy i hi:=⟨m,hm⟩;let m0:=Nat.find ky;have v1:((h7 i hi).σ ^ m0) (rootDart (h7 i hi))=hy i hi:=Nat.find_spec ky;have kx:∀j < m0,((h7 i hi).σ ^ j) (rootDart (h7 i hi))≠hy i hi:=fun j hj h=>Nat.find_min ky hj h;have h1:=k3 i hi;have h2:=kn m0 kx;rw [v1] at h2;have h3:SameOrbit k5 (Sum.inr ⟨i,hy i hi⟩) (Sum.inl (K.σ i)):=⟨1,by simp [hl]⟩
      exact (sO k5).trans ((sO k5).trans h1 h2) h3
    . exact ⟨1,by simp [hn,dif_neg hi]⟩
  let PM:Zg (Qg k e):={ α:=hg,σ:=k5,α_invol:=hb,fix_imp:=fun x h=>absurd h (k1 x) }
  have ht:∀i j:Fin (2*k),PM.m4 (Sum.inl i) (Sum.inl j):=fun i j=>by
    induction K.connected i j with
    | refl=>exact rR
    | tail _ hs ih=>
      rcases hs with rfl | rfl
      . exact rT ih (rS (Or.inl rfl))
      . exact rT ih (PM.m5 (k0 _))
  have ka:∀(i:Fin (2*k)) (d:Fin (2*e i)),
      PM.m4 (Sum.inl i) (Sum.inr ⟨i,d⟩):=fun i d=>by
    have hi:0 < e i:=by have:=d.isLt;omega
    have k8:∀a b:Fin (2*e i),RT (fun x y=>y=(h7 i hi).α x\/y=(h7 i hi).σ x) a b->
        PM.m4 (Sum.inr ⟨i,a⟩) (Sum.inr ⟨i,b⟩):=fun a b hab=>by
      induction hab with
      | refl=>exact rR
      | @tail u w _ hs ih=>
        refine rT ih ?_;rcases hs with rfl | rfl
        . exact rS (Or.inl (hf i u hi).symm)
        . by_cases hu:u=hy i hi
          . subst hu;have h1:PM.m4 (Sum.inr ⟨i,hy i hi⟩) (Sum.inl (K.σ i)):=rS (Or.inr (by simp [PM,hl]));have h2:PM.m4 (Sum.inl (K.σ i)) (Sum.inl i):=ht (K.σ i) i;have h3:PM.m4 (Sum.inl i) (Sum.inr ⟨i,rootDart (h7 i hi)⟩):=rS (Or.inr (by simp [PM,hn,dif_pos hi]))
            have h4:(h7 i hi).σ (hy i hi)=rootDart (h7 i hi):=by
              change (h7 i hi).σ ((h7 i hi).σ.symm _)=_;simp
            rw [h4];exact rT (rT h1 h2) h3
          . exact rS (Or.inr (by simp [PM,hl,if_neg hu]))
    exact rT
      (rS (Or.inr (by simp [PM,hn,dif_pos hi])))
      (k8 (rootDart (h7 i hi)) d ((h7 i hi).connected _ d))
  have hconn:∀x y:Qg k e,PM.m4 x y:=fun x y=>by
    have v0:∀z:Qg k e,PM.m4 (Sum.inl (rootDart K)) z:=by
      rintro (i | ⟨i,d⟩)
      . exact ht _ i
      . exact rT (ht _ i) (ka i d)
    exact rT (PM.m7.iseqv.symm (v0 x)) (v0 y)
  have k9:∀S:Finset (Fin (2*k)),numOrbits (hc*h8 S)+(S.filter (fun i=>0 < e i)).card=numOrbits hc/\
      numOrbits ((hc*h8 S)*hg)+(S.filter (fun i=>0 < e i)).card=numOrbits (hc*hg):=by
    intro S;induction S using Finset.induction_on with
    | empty=>simp [k4]
    | @insert a S ha ih=>
      rw [k2 S a ha,Finset.filter_insert]
      by_cases hr:0 < e a
      . rw [if_pos hr,Finset.card_insert_of_notMem (by simp [ha])];let ho:Fin (2*e a)->Qg k e:=fun d=>Sum.inr ⟨a,d⟩
        have k7:∀d:Fin (2*e a),ho ((h7 a hr).σ d)=(hc*h8 S) (ho d):=fun d=>by
          simp only [pM,h8,Equiv.coe_fn_mk,h9,ho,ha,false_and,↓reduceDIte];exact (hh a d hr).symm
        have kd:¬ SameOrbit (hc*h8 S) (Sum.inl a) (ho (hy a hr)):=by
          intro h;obtain ⟨z,hz⟩:=(sO _).symm h
          have:=Q7 ho (h7 a hr).σ (hc*h8 S) k7 z (hy a hr)
          rw [<- this] at hz;cases hz
        have hVstep:numOrbits ((hc*h8 S)*sw a)+1=numOrbits (hc*h8 S):=by
          simp only [sw,dif_pos hr];exact Z8 (hc*h8 S) kd
        let kg:=(hc*h8 S)*hg
        have ki:((hc*h8 S)*sw a)*hg=kg*eSw (Sum.inl (K.α a)) (ho ((h7 a hr).α (hy a hr))):=by
          ext x;have h1:hg (Sum.inl a)=Sum.inl (K.α a):=rfl;have h2:hg (ho (hy a hr))=ho ((h7 a hr).α (hy a hr)):=hf a _ hr;simp only [kg,pM,sw,dif_pos hr];congr 1
          by_cases kq:hg x=Sum.inl a
          . have kv:x=Sum.inl (K.α a):=by rw [<- hb x,kq,h1]
            rw [kq,kv,Equiv.swap_apply_left,Equiv.swap_apply_left,<- h2,hb]
          . by_cases kp:hg x=ho (hy a hr)
            . have kv:x=ho ((h7 a hr).α (hy a hr)):=by rw [<- hb x,kp,h2]
              rw [kp,kv,Equiv.swap_apply_right,Equiv.swap_apply_right,<- h1,hb]
            . rw [sW kq kp,
                sW (fun h=>kq (by rw [h,<- h1,hb]))
                  (fun h=>kp (by rw [h,<- h2,hb]))]
        have ke:∀d:Fin (2*e a),ho (((h7 a hr).σ*(h7 a hr).α) d)=kg (ho d):=fun d=>by
          change ho ((h7 a hr).σ ((h7 a hr).α d))=(hc*h8 S) (hg (ho d));rw [hf a d hr,k7]
        have kc:¬ SameOrbit kg (Sum.inl (K.α a)) (ho ((h7 a hr).α (hy a hr))):=by
          intro h;obtain ⟨z,hz⟩:=(sO _).symm h
          have:=Q7 ho ((h7 a hr).σ*(h7 a hr).α) kg ke z ((h7 a hr).α (hy a hr))
          rw [<- this] at hz;cases hz
        have kk:numOrbits (((hc*h8 S)*sw a)*hg)+1=numOrbits kg:=by
          rw [ki];exact Z8 kg kc
        rw [<- mul_assoc];dsimp only [kg] at kk;change numOrbits ((hc*h8 S)*sw a)+_=_/\numOrbits (((hc*h8 S)*sw a)*hg)+_=_;omega
      . rw [if_neg hr,show sw a=1 from dif_neg hr,mul_one];exact ih
  have hq:∀(π:∀i:Fin (2*k),Pm (Fin (2*e i))),
      numOrbits (Equiv.sigmaCongrRight π)=∑ i:Fin (2*k),numOrbits (π i):=by
    intro π
    have kh:∀(i:Fin (2*k)) (z:ℤ) (x:Fin (2*e i)),(⟨i,((π i) ^ z) x⟩:Σ j,Fin (2*e j))=((Equiv.sigmaCongrRight π) ^ z) ⟨i,x⟩:=fun i z x=>
      Q7 (fun y=>(⟨i,y⟩:Σ j,Fin (2*e j))) (π i) (Equiv.sigmaCongrRight π) (fun _=>rfl) z x
    let f:(Σ i:Fin (2*k),Quotient (orbitSetoid (π i)))->Quotient (orbitSetoid (Equiv.sigmaCongrRight π)):=
      fun ⟨i,q⟩=>Quotient.liftOn q (fun d=>Quotient.mk _ (⟨i,d⟩:Σ j,Fin (2*e j)))
        (fun a b ⟨z,hz⟩=>qS ⟨z,by rw [<- kh,hz]⟩)
    have kj:Function.Bijective f:=⟨by
      rintro ⟨ku,ks⟩ ⟨kt,kr⟩ h
      induction ks using Quotient.ind with | _ a=>
      induction kr using Quotient.ind with | _ b=>
      obtain ⟨z,hz⟩:=qE h;rw [<- kh] at hz;have hi:ku=kt:=cA Sigma.fst hz;subst hi
      exact sgE rfl (hEq (qS ⟨z,eHq (sgI hz).2⟩)),
      fun q=>by induction q using Quotient.ind with | _ x=>exact ⟨⟨x.1,Quotient.mk _ x.2⟩,rfl⟩⟩
    unfold numOrbits;rw [<- nCC (Equiv.ofBijective f kj),Nat.card_eq_fintype_card,Fintype.card_sigma];simp [Nat.card_eq_fintype_card]
  have km:2*(numOrbits k5+numOrbits (k5*hg))=Nat.card (Qg k e)+4:=by
    have ⟨hV,hF⟩:=k9 univ
    have hV0:numOrbits hc=numOrbits K.σ+∑ i:Fin (2*k),numOrbits (if hi:0 < e i then (h7 i hi).σ else 1):=by
      dsimp only [hc];rw [Z6,hq]
    have hF0:numOrbits (hc*hg)=numOrbits (K.σ*K.α)+
        ∑ i:Fin (2*k),numOrbits (if hi:0 < e i then (h7 i hi).σ*(h7 i hi).α else 1):=by
      have kw:hc*hg=Equiv.Perm.sumCongr (K.σ*K.α)
          (Equiv.sigmaCongrRight fun i=>if hi:0 < e i then (h7 i hi).σ*(h7 i hi).α else 1):=by
        ext (i | ⟨i,d⟩)
        . rfl
        . have hi:0 < e i:=by have:=d.isLt;omega
          simp only [pM,hf i d hi,hh i _ hi,Equiv.Perm.sumCongr_apply,Sum.map_inr,Equiv.sigmaCongrRight_apply,dif_pos hi]
      rw [kw,Z6,hq]
    have kb:∑ i:Fin (2*k),2*(numOrbits (if hi:0 < e i then (h7 i hi).σ else 1)+numOrbits (if hi:0 < e i then (h7 i hi).σ*(h7 i hi).α else 1))=
        ∑ i:Fin (2*k),(2*e i+if 0 < e i then 4 else 0):=by
      apply Finset.sum_congr rfl;intro i _
      split_ifs with hi
      . have hp:=(h7 i hi).planar;omega
      . have v2:e i=0:=by omega
        have kz:IsEmpty (Quotient (orbitSetoid (1:Pm (Fin (2*e i))))):=⟨fun q=>by induction q using Quotient.ind with | _ x=>exact absurd x.isLt (by omega)⟩
        have h0:numOrbits (1:Pm (Fin (2*e i)))=0:=Nat.card_eq_zero.mpr (Or.inl kz);rw [h0,v2]
    have k6:∑ i:Fin (2*k),(2*e i+if 0 < e i then 4 else 0)=
        2*(∑ i:Fin (2*k),e i)+4*(Finset.univ.filter (fun i:Fin (2*k)=>0 < e i)).card:=by
      rw [Finset.sum_add_distrib,<- Finset.mul_sum,Finset.sum_ite,Finset.sum_const,Finset.sum_const_zero,add_zero,smul_eq_mul];omega
    have hcard:=Qh k e;have hKp:=K.planar
    have hsum2:2*(∑ i:Fin (2*k),numOrbits (if hi:0 < e i then (h7 i hi).σ else 1)+∑ i:Fin (2*k),numOrbits (if hi:0 < e i then (h7 i hi).σ*(h7 i hi).α else 1))=
        2*(∑ i:Fin (2*k),e i)+4*(Finset.univ.filter (fun i:Fin (2*k)=>0 < e i)).card:=by
      rw [<- k6,<- kb,<- Finset.mul_sum,Finset.sum_add_distrib]
    change 2*(numOrbits (hc*h8 univ)+numOrbits ((hc*h8 univ)*hg))=_;omega
  exact ⟨
    { toZg:=PM
      α_fpfree:=k1
      root:=Sum.inl (rootDart K)
      connected:=hconn
      planar:=km },
    rfl,fun _=>rfl,hf,hn,fun i d _=>hl i d⟩
private def Qj:=
  Σ (k:{k:ℕ // 1≤ k}) (_K:{x:RM k.1 // IBQ x})
    (e:Fin (2*k.1)->ℕ),∀i:Fin (2*k.1),Qb (e i)
private def Qk (z:Qj):ℕ:=z.1.1+∑ i:Fin (2*z.1.1),z.2.2.1 i
private lemma Ql (z:Qj):1≤ Qk z:=by
  have:=z.1.2;unfold Qk;omega
private noncomputable def Qm (z:Qj):Σ n:{n:ℕ // 1≤ n},RM n.1:=⟨⟨Qk z,Ql z⟩,(Qi z.2.1.1.out z.2.2.1 z.2.2.2).1.ml (Qh z.1.1 z.2.2.1)⟩
private lemma Qn {k:ℕ} (K:LM k) (e:Fin (2*k)->ℕ)
    (Ms:∀i:Fin (2*k),Qb (e i)) :
    (∀i j,SameOrbit (Qi K e Ms).1.σ (Sum.inl i) (Sum.inl j)↔SameOrbit K.σ i j)/\
    (∀(i j:Fin (2*k)) (d:Fin (2*e j)) (hj:0 < e j),SameOrbit (Qi K e Ms).1.σ (Sum.inl i) (Sum.inr ⟨j,d⟩)↔SameOrbit K.σ i j/\SameOrbit (Qe (Ms j) hj).σ (rootDart (Qe (Ms j) hj)) d)/\
    (∀(h8 hf:Fin (2*k)) (d₁:Fin (2*e h8)) (d₂:Fin (2*e hf)) (ha:0 < e h8) (_h₂:0 < e hf),¬ SameOrbit (Qe (Ms h8) ha).σ (rootDart (Qe (Ms h8) ha)) d₁->
      (SameOrbit (Qi K e Ms).1.σ (Sum.inr ⟨h8,d₁⟩) (Sum.inr ⟨hf,d₂⟩)↔
        ∃heq:h8=hf,SameOrbit (Qe (Ms h8) ha).σ d₁ (heq ▸ d₂))):=by
  classical
  set G:=(Qi K e Ms).1
  obtain ⟨_,_,_,hσ_inl,hσ_inr⟩:=(Qi K e Ms).2;change ∀i,G.σ (Sum.inl i)=_ at hσ_inl;change ∀i d hi,G.σ (Sum.inr ⟨i,d⟩)=_ at hσ_inr;let h7:∀(i:Fin (2*k)),0 < e i->LM (e i):=fun i hi=>Qe (Ms i) hi;let hq:∀(i:Fin (2*k)),0 < e i->Fin (2*e i):=fun i hi=>(h7 i hi).σ⁻¹ (rootDart (h7 i hi))
  have h9:∀(i:Fin (2*k)) (hi:0 < e i) (d:Fin (2*e i)),SameOrbit (h7 i hi).σ (rootDart (h7 i hi)) d->
      SameOrbit G.σ (Sum.inl i) (Sum.inr ⟨i,d⟩):=fun i hi d hd=>by
    obtain ⟨m,hm⟩:=(Z0 (h7 i hi).σ (rootDart (h7 i hi)) d).mp hd;have h1:SameOrbit G.σ (Sum.inl i) (Sum.inr ⟨i,rootDart (h7 i hi)⟩):=⟨1,by rw [zpow_one,hσ_inl,dif_pos hi]⟩
    have h2:∀(t:ℕ) (x:Fin (2*e i)),(∀s < t,((h7 i hi).σ ^ s) (rootDart (h7 i hi))≠hq i hi)->((h7 i hi).σ ^ t) (rootDart (h7 i hi))=x->
        SameOrbit G.σ (Sum.inr ⟨i,rootDart (h7 i hi)⟩) (Sum.inr ⟨i,x⟩):=by
      intro t;induction t with
      | zero=>intro x _ hx;simp at hx;subst hx;exact (sO G.σ).refl _
      | succ t ih=>
        intro x hne hx;have hr:=ih _ (fun s hs=>hne s (Nat.lt_succ_of_lt hs)) rfl
        have k0:G.σ (Sum.inr ⟨i,((h7 i hi).σ ^ t) (rootDart (h7 i hi))⟩)=Sum.inr ⟨i,x⟩:=by
          rw [hσ_inr i _ hi,if_neg (hne t (Nat.lt_succ_self t)),<- hx,pSc,pM]
        exact (sO G.σ).trans hr ⟨1,by simpa using k0⟩
    have k1:∃t,((h7 i hi).σ ^ t) (rootDart (h7 i hi))=d:=⟨m,hm⟩;let t0:=Nat.find k1;have k2:((h7 i hi).σ ^ t0) (rootDart (h7 i hi))=d:=Nat.find_spec k1
    have ht:∀s < t0,((h7 i hi).σ ^ s) (rootDart (h7 i hi))≠hq i hi:=fun s hs hsb=>by
      have k4:((h7 i hi).σ ^ (s+1)) (rootDart (h7 i hi))=rootDart (h7 i hi):=by
        rw [pSc,pM,hsb];change (h7 i hi).σ ((h7 i hi).σ.symm _)=_;simp
      have k3:(h7 i hi).σ ^ t0=(h7 i hi).σ ^ (t0 - (s+1))*(h7 i hi).σ ^ (s+1):=by
        rw [<- pow_add,Nat.sub_add_cancel (by omega)]
      have hu:((h7 i hi).σ ^ (t0 - (s+1))) (rootDart (h7 i hi))=d:=by
        rw [<- k2,k3,pM,k4]
      exact Nat.find_min k1 (show t0 - (s+1) < t0 by omega) hu
    exact (sO G.σ).trans h1 (h2 t0 d ht k2)
  have hg:∀i:Fin (2*k),SameOrbit G.σ (Sum.inl i) (Sum.inl (K.σ i)):=fun i=>by
    by_cases hi:0 < e i
    . have h1:=h9 i hi (hq i hi) ⟨-1,by simp [hq]⟩;have h2:SameOrbit G.σ (Sum.inr ⟨i,hq i hi⟩) (Sum.inl (K.σ i)):=⟨1,by rw [zpow_one,hσ_inr i _ hi,if_pos rfl]⟩;exact (sO G.σ).trans h1 h2
    . exact ⟨1,by rw [zpow_one,hσ_inl,dif_neg hi]⟩
  have hb:∀{i j},SameOrbit K.σ i j->SameOrbit G.σ (Sum.inl i) (Sum.inl j):=fun {i j} h=>by
    obtain ⟨m,hm⟩:=(Z0 K.σ i j).mp h;subst hm;clear h
    induction m with
    | zero=>simp;exact (sO G.σ).refl _
    | succ m ih=>
      rw [pSc,pM];exact (sO G.σ).trans ih (hg _)
  let U:Fin (2*k)->Qg k e->Prop:=fun i x=>
    match x with
    | Sum.inl j=>SameOrbit K.σ i j
    | Sum.inr ⟨j,d⟩=>∃hj:0 < e j,SameOrbit K.σ i j/\SameOrbit (h7 j hj).σ (rootDart (h7 j hj)) d
  have ho:∀i x,U i x↔U i (G.σ x):=fun i x=>by
    rcases x with j | ⟨j,d⟩
    . rw [hσ_inl];split_ifs with hj <;> dsimp only [U]
      . exact ⟨fun h=>⟨hj,h,(sO _).refl _⟩,fun ⟨_,h,_⟩=>h⟩
      . exact ⟨fun h=>(sO K.σ).trans h ⟨1,by simp⟩,fun h=>(sO K.σ).trans h ⟨-1,by simp⟩⟩
    . have hj:0 < e j:=by have:=d.isLt;omega
      rw [hσ_inr j d hj];split_ifs with hd <;> dsimp only [U]
      . constructor
        . rintro ⟨_,hK,_⟩;exact (sO K.σ).trans hK ⟨1,by simp⟩
        . intro hK;exact ⟨hj,(sO K.σ).trans hK ⟨-1,by simp⟩,by rw [hd];exact ⟨-1,by simp [h7]⟩⟩
      . exact ⟨fun ⟨_,hK,hM⟩=>⟨hj,hK,(sO _).trans hM ⟨1,by simp [h7]⟩⟩,fun ⟨_,hK,hM⟩=>⟨hj,hK,(sO _).trans hM ⟨-1,by simp [h7]⟩⟩⟩
  have hc:∀i (z:ℤ) x,U i x↔U i ((G.σ ^ z) x):=fun i z=>by
    induction z using Int.induction_on with
    | zero=>intro x;simp
    | succ m ih=>
      intro x;rw [add_comm,zpow_add,zpow_one,pM];exact (ih x).trans (ho i _)
    | pred m ih=>
      intro x;rw [sub_eq_add_neg,add_comm,zpow_add,zpow_neg_one,pM]
      have hp:∀y,U i y↔U i (G.σ⁻¹ y):=fun y=>by
        have h1:=ho i (G.σ⁻¹ y)
        have h2:G.σ (G.σ⁻¹ y)=y:=by change G.σ (G.σ.symm y)=y;simp
        rw [h2] at h1;exact h1.symm
      exact (ih x).trans (hp _)
  refine ⟨fun i j=>⟨fun ⟨z,hz⟩=>?_,hb⟩,fun i j d hj=>⟨fun ⟨z,hz⟩=>?_,fun ⟨hK,hM⟩=>
      (sO G.σ).trans (hb hK) (h9 j hj d hM)⟩,
    fun h8 hf d₁ d₂ ha h₂ hnr=>?_⟩
  . have hh:U i (Sum.inl j):=hz ▸ (hc i z (Sum.inl i)).mp ((sO K.σ).refl i);exact hh
  . have hh:U i (Sum.inr ⟨j,d⟩):=hz ▸ (hc i z (Sum.inl i)).mp ((sO K.σ).refl i);exact ⟨hh.2.1,hh.2.2⟩
  . let W:Qg k e->Prop:=fun x=>
      match x with
      | Sum.inl _=>False
      | Sum.inr ⟨j,y⟩=>∃heq:h8=j,SameOrbit (h7 h8 ha).σ d₁ (heq ▸ y)
    have hn:∀x,W x↔W (G.σ x):=fun x=>by
      rcases x with j | ⟨j,y⟩
      . rw [hσ_inl];split_ifs with hj <;> dsimp only [W]
        . exact ⟨False.elim,fun ⟨heq,horb⟩=>by
            subst heq;exact hnr ((sO _).symm horb)⟩
        . exact Iff.rfl
      . have hj:0 < e j:=by have:=y.isLt;omega
        rw [hσ_inr j y hj];split_ifs with hy <;> dsimp only [W]
        . exact ⟨fun ⟨heq,horb⟩=>by
            subst heq;apply hnr
            exact (sO _).trans ⟨-1,by simp⟩ ((sO _).symm (hy ▸ horb)),
            False.elim⟩
        . constructor
          . rintro ⟨heq,horb⟩;subst heq;exact ⟨rfl,(sO _).trans horb ⟨1,by simp [h7]⟩⟩
          . rintro ⟨heq,horb⟩;subst heq;exact ⟨rfl,(sO _).trans horb ⟨-1,by simp [h7]⟩⟩
    have hl:∀(z:ℤ) x,W x↔W ((G.σ ^ z) x):=fun z=>by
      induction z using Int.induction_on with
      | zero=>intro x;simp
      | succ m ih=>
        intro x;rw [add_comm,zpow_add,zpow_one,pM];exact (ih x).trans (hn _)
      | pred m ih=>
        intro x;rw [sub_eq_add_neg,add_comm,zpow_add,zpow_neg_one,pM]
        have hp:∀y,W y↔W (G.σ⁻¹ y):=fun y=>by
          have h1:=hn (G.σ⁻¹ y)
          have h2:G.σ (G.σ⁻¹ y)=y:=by change G.σ (G.σ.symm y)=y;simp
          rw [h2] at h1;exact h1.symm
        exact (ih x).trans (hp _)
    constructor
    . rintro ⟨z,hz⟩;have hh:W (Sum.inr ⟨hf,d₂⟩):=hz ▸ (hl z (Sum.inr ⟨h8,d₁⟩)).mp ⟨rfl,(sO _).refl _⟩;exact hh
    . rintro ⟨heq,horb⟩;subst heq;obtain ⟨m,hm⟩:=(Z0 (h7 h8 ha).σ d₁ d₂).mp horb;subst hm;clear horb
      induction m with
      | zero=>simp;exact (sO G.σ).refl _
      | succ m ih=>
        have hne:((h7 h8 ha).σ ^ m) d₁≠hq h8 ha:=fun h=>hnr (by
          rw [<- (show (h7 h8 ha).σ (hq h8 ha)=rootDart (h7 h8 ha) by
            change (h7 h8 ha).σ ((h7 h8 ha).σ.symm _)=_;simp),<- h]
          exact ⟨-((m+1:ℕ):ℤ),by
            dsimp only [h7];rw [zpow_neg,zNC,<- pM,<- pM,mul_assoc,<- pSc,inv_mul_cancel,Equiv.Perm.one_apply]⟩)
        have k0:G.σ (Sum.inr ⟨h8,((h7 h8 ha).σ ^ m) d₁⟩)=Sum.inr ⟨h8,((h7 h8 ha).σ ^ (m+1)) d₁⟩:=by
          rw [hσ_inr h8 _ ha,if_neg hne,pSc,pM]
        exact (sO G.σ).trans ih ⟨1,by simpa using k0⟩
private lemma Qo {k:ℕ} (K:LM k) (km:IsBlockMap K)
    (e:Fin (2*k)->ℕ) (Ms:∀i:Fin (2*k),Qb (e i))
    {n:ℕ} (hn:0 < n) (φ:Qg k e ≃ Fin (2*n))
    (k3:φ (Sum.inl (rootDart K))=⟨0,by omega⟩) :
    ∀x:Qg k e,
      φ x ∈ Zp ((Qi K e Ms).1.mi hn φ (by rw [(Qi K e Ms).2.1];exact k3))↔
        ∃i:Fin (2*k),x=Sum.inl i:=by
  classical
  set G:=(Qi K e Ms).1
  obtain ⟨hG_root,hα_inl,hα_inr,_,_⟩:=(Qi K e Ms).2;change G.root=_ at hG_root;change ∀i,G.α (Sum.inl i)=_ at hα_inl;change ∀i d hi,G.α (Sum.inr ⟨i,d⟩)=_ at hα_inr
  set M:=G.mi hn φ (by rw [hG_root];exact k3)
  obtain ⟨horb_inl,horb_mix,horb_inr⟩:=Qn K e Ms;change ∀i j,SameOrbit G.σ _ _↔_ at horb_inl;change ∀i j d hj,SameOrbit G.σ _ _↔_ at horb_mix;change ∀i₁ i₂ d₁ d₂ kb ka,_->(SameOrbit G.σ _ _↔_) at horb_inr;have h8:rootDart M=φ (Sum.inl (rootDart K)):=k3.symm
  have hf:∀x:Qg k e,M.α (φ x)=φ (G.α x):=fun x=>by simp [M,Zh.mi]
  have k7:∀x:Qg k e,φ (G.σ x)=M.σ (φ x):=fun x=>by simp [M,Zh.mi]
  have h7:∀x y:Qg k e,vertexOf M (φ x)=vertexOf M (φ y)↔SameOrbit G.σ x y:=fun x y=>by
    constructor
    . intro h;obtain ⟨z,hz⟩:=qE h;exact ⟨z,φ.injective (by rw [Q7 φ G.σ M.σ k7 z x];exact hz)⟩
    . rintro ⟨z,hz⟩;exact qS ⟨z,by rw [<- Q7 φ G.σ M.σ k7 z x,hz]⟩
  by_cases hloop:vertexOf K (rootDart K)=vertexOf K (K.α (rootDart K))
  . have k5:vertexOf M (rootDart M)=vertexOf M (M.α (rootDart M)):=by
      rw [h8,hf,hα_inl,h7,horb_inl];exact qE hloop
    have ki:k=1:=by
      rcases km with h | h;exact h;exact absurd hloop (h.2.1 (rootDart K))
    intro x;unfold Zp;dsimp only;rw [if_pos k5];simp only [Set.mem_insert_iff,Set.mem_singleton_iff,h8,hf,hα_inl];rw [φ.injective.eq_iff,φ.injective.eq_iff];constructor
    . rintro (rfl | rfl) <;> exact ⟨_,rfl⟩
    . rintro ⟨i,rfl⟩;have hne:rootDart K≠K.α (rootDart K):=(K.α_fpfree _).symm
      have hi:i=rootDart K\/i=K.α (rootDart K):=by
        have h1:=i.isLt;have h2:=(rootDart K).isLt;have h3:=(K.α (rootDart K)).isLt;have h4:(rootDart K).val≠(K.α (rootDart K)).val:=fun h=>hne (Fin.ext h)
        by_cases h5:i.val=(rootDart K).val
        . exact Or.inl (Fin.ext h5)
        . exact Or.inr (Fin.ext (by omega))
      rcases hi with rfl | rfl;exact Or.inl rfl;exact Or.inr rfl
  . have hh:vertexOf M (rootDart M)≠vertexOf M (M.α (rootDart M)):=by
      intro h;rw [h8,hf,hα_inl,h7,horb_inl] at h;exact hloop (qS h)
    have hs:∀i:Fin (2*k),vertexOf M (φ (Sum.inl i)) ∈ Zo M:=fun i=>by
      have kn:=Zm (underlyingGraph M) (Zl M) ⟨hh,rootDart M,rfl,rfl⟩
      have kf:Zo M={x | ∀c:Vertex M,¬ (x≠c/\∀z,(z=vertexOf M (rootDart M)\/z=vertexOf M (M.α (rootDart M)))->z≠c->
          ∀(hx:x≠c) (hz:z≠c),¬ ((underlyingGraph M).induce {w | w≠c}).Reachable ⟨x,hx⟩ ⟨z,hz⟩)}:=by
        unfold Zo;dsimp only;rw [if_neg hh]
      rw [kf]
      by_cases ki:k=1
      . have hne:rootDart K≠K.α (rootDart K):=(K.α_fpfree _).symm
        have hi:i=rootDart K\/i=K.α (rootDart K):=by
          have h1:=i.isLt;have h2:=(rootDart K).isLt;have h3:=(K.α (rootDart K)).isLt;have h4:(rootDart K).val≠(K.α (rootDart K)).val:=fun h=>hne (Fin.ext h)
          by_cases h5:i.val=(rootDart K).val
          . exact Or.inl (Fin.ext h5)
          . exact Or.inr (Fin.ext (by omega))
        rcases hi with rfl | rfl
        . rw [<- h8];exact kn.1
        . rw [<- hα_inl,<- hf,<- h8];exact kn.2.1
      . have kq:I2C K:=km.resolve_left ki
        let h9:Vertex K->Vertex M:=Quotient.lift (fun j=>vertexOf M (φ (Sum.inl j)))
          (fun a b h=>(h7 _ _).mpr ((horb_inl a b).mpr h))
        have hg:Function.Injective h9:=fun ho hl h=>by
          induction ho using Quotient.ind with | _ a=>
          induction hl using Quotient.ind with | _ b=>
          exact qS ((horb_inl a b).mp ((h7 _ _).mp h))
        have hy:∀ho hl:Vertex K,(underlyingGraph K).Adj ho hl->(underlyingGraph M).Adj (h9 ho) (h9 hl):=fun ho hl ⟨hne,d,h1,h2⟩=>
          ⟨fun h=>hne (hg h),φ (Sum.inl d),h1.symm ▸ rfl,by rw [hf,hα_inl];exact h2.symm ▸ rfl⟩
        intro c ⟨hne,hnr⟩
        have k0:∃zK:Vertex K,(zK=vertexOf K (rootDart K)\/zK=vertexOf K (K.α (rootDart K)))/\h9 zK≠c:=by
          by_cases h1:h9 (vertexOf K (rootDart K))=c
          . exact ⟨vertexOf K (K.α (rootDart K)),Or.inr rfl,fun h2=>hloop (hg (h1.trans h2.symm))⟩
          . exact ⟨vertexOf K (rootDart K),Or.inl rfl,h1⟩
        obtain ⟨zK,hzK_or,hzK_ne⟩:=k0
        have k8:h9 zK=vertexOf M (rootDart M)\/h9 zK=vertexOf M (M.α (rootDart M)):=by
          rcases hzK_or with rfl | rfl
          . exact Or.inl (by change vertexOf M (φ (Sum.inl (rootDart K)))=_;rw [<- h8])
          . exact Or.inr (by change vertexOf M (φ (Sum.inl (K.α (rootDart K))))=_;rw [<- hα_inl,<- hf,<- h8])
        have ke:∃w:(underlyingGraph K).Walk (vertexOf K i) zK,∀u ∈ w.support,h9 u≠c:=by
          by_cases hc:∃cK:Vertex K,h9 cK=c
          . obtain ⟨cK,rfl⟩:=hc;have k9:=kq.2.2 cK;have kk:h9 (vertexOf K i)≠h9 cK:=hne
            obtain ⟨w⟩:=k9.preconnected ⟨vertexOf K i,fun h=>kk (cA h9 h)⟩
              ⟨zK,fun h=>hzK_ne (cA h9 h)⟩
            have ht:∀{a b:{v:Vertex K // v≠cK}},((underlyingGraph K).induce {v | v≠cK}).Walk a b->
                ∃q:(underlyingGraph K).Walk a.1 b.1,∀u ∈ q.support,h9 u≠h9 cK:=by
              intro a b p;induction p with
              | @nil v=>exact ⟨Walk.nil,fun u hu h=>v.2 (hg (by
                  rw [Walk.support_nil,List.mem_singleton] at hu;rw [<- hu];exact h))⟩
              | @cons kj v₂ v₃ hab _ ih=>
                obtain ⟨q,hq⟩:=ih;refine ⟨Walk.cons hab q,fun u hu h=>?_⟩
                cases hu with
                | head=>exact kj.2 (hg h)
                | tail _ hu=>exact hq u hu h
            exact ht w
          . push Not at hc;obtain ⟨w⟩:=(Zl K).preconnected (vertexOf K i) zK;exact ⟨w,fun u _=>hc u⟩
        obtain ⟨w,hw⟩:=ke
        have kh:∀{ho hl:Vertex K} (p:(underlyingGraph K).Walk ho hl),(∀u ∈ p.support,h9 u≠c)->
            ∀(kb:h9 ho≠c) (ka:h9 hl≠c),
              ((underlyingGraph M).induce {w | w≠c}).Reachable ⟨h9 ho,kb⟩ ⟨h9 hl,ka⟩:=by
          intro ho hl p;induction p with
          | nil=>intro _ _ _;exact sR _
          | @cons a b d hab p' ih=>
            intro hp ha hd;have hb:h9 b≠c:=hp b (by simp);have kl:((underlyingGraph M).induce {w | w≠c}).Adj ⟨h9 a,ha⟩ ⟨h9 b,hb⟩:=hy a b hab;exact (aR kl).trans (ih (fun u hu=>hp u (by simp [hu])) hb hd)
        exact hnr (h9 zK) k8 hzK_ne hne hzK_ne (kh w hw hne hzK_ne)
    have hr:∀(i:Fin (2*k)) (d:Fin (2*e i)) (hi:0 < e i),¬ SameOrbit (Qe (Ms i) hi).σ (rootDart (Qe (Ms i) hi)) d->
        vertexOf M (φ (Sum.inr ⟨i,d⟩)) ∉ Zo M:=fun i d hi hnr=>by
      unfold Zo;dsimp only;rw [if_neg hh];intro hmem;let c:=vertexOf M (φ (Sum.inl i))
      have kg:vertexOf M (φ (Sum.inr ⟨i,d⟩))≠c:=fun h=>
        hnr ((horb_mix i i d hi).mp ((h7 _ _).mp h.symm)).2
      apply hmem c;refine ⟨kg,fun z hz hzc _ _ ⟨w⟩=>?_⟩
      let k4:Vertex M->Prop:=fun u=>
        ∃y:Fin (2*e i),¬ SameOrbit (Qe (Ms i) hi).σ (rootDart (Qe (Ms i) hi)) y/\u=vertexOf M (φ (Sum.inr ⟨i,y⟩))
      have k2:∀ho hl:{w:Vertex M // w≠c},((underlyingGraph M).induce {w | w≠c}).Adj ho hl->
          k4 ho.1->k4 hl.1:=fun ho hl ⟨_,x,hx1,hx2⟩ ⟨y,hynr,hyu⟩=>by
        change vertexOf M x=ho.1 at hx1;change vertexOf M (M.α x)=hl.1 at hx2;obtain ⟨x',rfl⟩:=φ.surjective x;have k6:SameOrbit G.σ (Sum.inr ⟨i,y⟩) x':=(h7 _ _).mp (hyu.symm.trans hx1.symm);rcases x' with j | ⟨j,y'⟩
        . exact absurd ((horb_mix j i y hi).mp ((sO G.σ).symm k6)).2 hynr
        . have hj:0 < e j:=by have:=y'.isLt;omega
          obtain ⟨rfl,hyy'⟩:=(horb_inr i j y y' hi hj hynr).mp k6
          have kc:M.α (φ (Sum.inr ⟨i,y'⟩))=φ (Sum.inr ⟨i,(Qe (Ms i) hi).α y'⟩):=by
            rw [hf,hα_inr i y' hi]
          by_cases kd:SameOrbit (Qe (Ms i) hi).σ (rootDart (Qe (Ms i) hi)) ((Qe (Ms i) hi).α y')
          . exfalso;apply hl.2;rw [<- hx2,kc];exact ((h7 _ _).mpr ((horb_mix i i _ hi).mpr ⟨(sO _).refl i,kd⟩)).symm
          . exact ⟨(Qe (Ms i) hi).α y',kd,hx2.symm.trans (by rw [kc])⟩
      have k1:∀{a b:{w:Vertex M // w≠c}},
          ((underlyingGraph M).induce {w | w≠c}).Walk a b->k4 a.1->k4 b.1:=by
        intro a b p;induction p with
        | nil=>exact id
        | cons hab _ ih=>intro ha;exact ih (k2 _ _ hab ha)
      obtain ⟨y,hynr,hyz⟩:=k1 w ⟨d,hnr,rfl⟩;rcases hz with rfl | rfl
      . have h1:vertexOf M (φ (Sum.inl (rootDart K)))=vertexOf M (φ (Sum.inr ⟨i,y⟩)):=by
          rw [<- h8];exact hyz
        exact hynr ((horb_mix (rootDart K) i y hi).mp ((h7 _ _).mp h1)).2
      . have h1:vertexOf M (φ (Sum.inl (K.α (rootDart K))))=vertexOf M (φ (Sum.inr ⟨i,y⟩)):=by
          rw [<- hα_inl,<- hf,<- h8];exact hyz
        exact hynr ((horb_mix (K.α (rootDart K)) i y hi).mp ((h7 _ _).mp h1)).2
    intro x;unfold Zp;dsimp only;rw [if_neg hh];rcases x with i | ⟨i,d⟩
    . refine ⟨fun _=>⟨i,rfl⟩,fun _=>⟨hs i,?_,?_⟩⟩
      . rw [hf,hα_inl];exact hs (K.α i)
      . intro horb;rw [hf,hα_inl,h7,horb_inl] at horb
        by_cases ki:k=1
        . have hne:rootDart K≠K.α (rootDart K):=(K.α_fpfree _).symm
          have hi:i=rootDart K\/i=K.α (rootDart K):=by
            have h1:=i.isLt;have h2:=(rootDart K).isLt;have h3:=(K.α (rootDart K)).isLt;have h4:(rootDart K).val≠(K.α (rootDart K)).val:=fun h=>hne (Fin.ext h)
            by_cases h5:i.val=(rootDart K).val
            . exact Or.inl (Fin.ext h5)
            . exact Or.inr (Fin.ext (by omega))
          rcases hi with rfl | rfl
          . exact hloop (qS horb)
          . rw [K.α_invol] at horb;exact hloop (qS ((sO K.σ).symm horb))
        . exact (km.resolve_left ki).2.1 i (qS horb)
    . refine ⟨fun ⟨hv1,hv2,hne⟩=>?_,fun ⟨j,h⟩=>by cases h⟩
      exfalso
      have hi:0 < e i:=by have:=d.isLt;omega
      have kp:SameOrbit (Qe (Ms i) hi).σ (rootDart (Qe (Ms i) hi)) d:=
        by_contra fun h=>hr i d hi h hv1
      have ko:SameOrbit (Qe (Ms i) hi).σ (rootDart (Qe (Ms i) hi)) ((Qe (Ms i) hi).α d):=
        by_contra fun h=>hr i _ hi h (by rw [<- hα_inr i d hi,<- hf];exact hv2)
      apply hne;have h1:vertexOf M (φ (Sum.inr ⟨i,d⟩))=vertexOf M (φ (Sum.inl i)):=((h7 _ _).mpr ((horb_mix i i d hi).mpr ⟨(sO _).refl i,kp⟩)).symm
      have h2:vertexOf M (M.α (φ (Sum.inr ⟨i,d⟩)))=vertexOf M (φ (Sum.inl i)):=by
        rw [hf,hα_inr i d hi];exact ((h7 _ _).mpr ((horb_mix i i _ hi).mpr ⟨(sO _).refl i,ko⟩)).symm
      exact h1.trans h2.symm
private lemma Qp {hg hf:Type*} [Finite hg] [Finite hf]
    {h8 h7:ℕ} {hi:1≤ h8} {hh:1≤ h7}
    (hc:Zh hg) (hb:Zh hf)
    (ha:Nat.card hg=2*h8) (h9:Nat.card hf=2*h7)
    (h:(⟨⟨h8,hi⟩,hc.ml ha⟩:Σ n:{n:ℕ // 1≤ n},RM n.1)=⟨⟨h7,hh⟩,hb.ml h9⟩) :
    h8=h7/\hc.Iso hb:=by
  have hn:h8=h7:=cA (fun p=>p.1.1) h;subst hn;have hq:hc.ml ha=hb.ml h9:=eHq (sgI h).2;exact ⟨rfl,(Zh.mn hc hb ha h9).mp hq⟩
private lemma Qq:Function.Injective Qm:=by
  classical
  rintro ⟨⟨k₁,hk₁⟩,⟨kr,v4⟩,h7,hz⟩ ⟨⟨k₂,hk₂⟩,⟨kq,v3⟩,h8,hx⟩ hglue;let k0:=kr.out;let k8:=kq.out
  have va:IsBlockMap k0:=by
    have hq:Quotient.mk (mapIsoSetoid k₁) k0=kr:=Quotient.out_eq kr;rw [<- hq] at v4;exact v4
  have v9:IsBlockMap k8:=by
    have hq:Quotient.mk (mapIsoSetoid k₂) k8=kq:=Quotient.out_eq kq;rw [<- hq] at v3;exact v3
  set k5:=(Qi k0 h7 hz).1;set k6:=(Qi k8 h8 hx).1
  obtain ⟨hn_eq,hG_iso⟩:=Qp k5 k6 (Qh k₁ h7) (Qh k₂ h8) hglue;obtain ⟨π,hπ_root,hπ_α,hπ_σ⟩:=hG_iso
  have k2:∀x:Qg k₁ h7,(∃i:Fin (2*k₁),x=Sum.inl i)↔(∃j:Fin (2*k₂),π x=Sum.inl j):=by
    set n:=k₁+∑ i:Fin (2*k₁),h7 i
    have v1:Nat.card (Qg k₁ h7)=2*n:=Qh k₁ h7
    have v0:Nat.card (Qg k₂ h8)=2*n:=by
      have h:=Qh k₂ h8;omega
    obtain ⟨hn_pos,ho,hφ₁_r⟩:=k5.mj v1;obtain ⟨_,hp,hφ₂_r⟩:=k6.mj v0
    set M₁:=k5.mi hn_pos ho hφ₁_r
    set M₂:=k6.mi hn_pos hp hφ₂_r
    let vc:Pm (Fin (2*n)):=ho.symm.trans (π.trans hp)
    have vd:vc (rootDart M₁)=rootDart M₂:=by
      have h01:rootDart M₁=ho k5.root:=hφ₁_r.symm;have h02:rootDart M₂=hp k6.root:=hφ₂_r.symm;rw [h01,h02];simp [vc,hπ_root]
    have v8:∀d,vc (M₁.α d)=M₂.α (vc d):=fun d=>by
      change hp (π (ho.symm (ho (k5.α (ho.symm d)))))=hp (k6.α (hp.symm (hp (π (ho.symm d)))));simp [hπ_α]
    have v7:∀d,vc (M₁.σ d)=M₂.σ (vc d):=fun d=>by
      change hp (π (ho.symm (ho (k5.σ (ho.symm d)))))=hp (k6.σ (hp.symm (hp (π (ho.symm d)))));simp [hπ_σ]
    have vf:=Qo k0 va h7 hz hn_pos ho (by rw [<- (Qi k0 h7 hz).2.1];exact hφ₁_r);have ve:=Qo k8 v9 h8 hx hn_pos hp (by rw [<- (Qi k8 h8 hx).2.1];exact hφ₂_r);intro x;rw [<- vf x,<- ve (π x)]
    exact Qf vd v8 v7 (ho x) |> fun h=>by
      simpa only [vc,Equiv.trans_apply,eS] using h
  have k7:∀i:Fin (2*k₁),∃j:Fin (2*k₂),π (Sum.inl i)=Sum.inl j:=fun i=>(k2 (Sum.inl i)).mp ⟨i,rfl⟩
  have kf:∀j:Fin (2*k₂),∃i:Fin (2*k₁),π.symm (Sum.inl j)=Sum.inl i:=fun j=>
    (k2 (π.symm (Sum.inl j))).mpr ⟨j,by simp⟩
  let fK:Fin (2*k₁)->Fin (2*k₂):=fun i=>(k7 i).choose;let gK:Fin (2*k₂)->Fin (2*k₁):=fun j=>(kf j).choose;have vw:∀i,π (Sum.inl i)=Sum.inl (fK i):=fun i=>(k7 i).choose_spec;have vu:∀j,π.symm (Sum.inl j)=Sum.inl (gK j):=fun j=>(kf j).choose_spec
  let kv:Fin (2*k₁) ≃ Fin (2*k₂):=
    { toFun:=fK,invFun:=gK
      left_inv:=fun i=>slI (by have h1:=vw i;have h2:=vu (fK i);rw [<- h1,eS] at h2;exact h2.symm)
      right_inv:=fun j=>slI (by have h1:=vu j;have h2:=vw (gK j);rw [<- h1,eA] at h2;exact h2.symm) }
  have hb:∀i:Fin (2*k₁),π (Sum.inl i)=Sum.inl (kv i):=fun i=>(k7 i).choose_spec
  have vo:k₁=k₂:=by
    have v2:=nCC kv;simp only [Nat.card_fin] at v2;omega
  subst vo
  have ky:kv (rootDart k0)=rootDart k8:=slI (by
    rw [<- hb,<- (Qi k0 h7 hz).2.1,hπ_root,(Qi k8 h8 hx).2.1])
  have kt:∀i,kv (k0.α i)=k8.α (kv i):=fun i=>slI (by
    rw [<- hb,<- (Qi k0 h7 hz).2.2.1,hπ_α,hb,(Qi k8 h8 hx).2.2.1])
  have kd:∀(K:LM k₁) (e:Fin (2*k₁)->ℕ) (Ms:∀i,Qb (e i)) (i:Fin (2*k₁)),
      ∃m:ℕ,0 < m/\((Qi K e Ms).1.σ ^ m) (Sum.inl i)=Sum.inl (K.σ i)/\
        ∀r,0 < r->r < m->∀j,((Qi K e Ms).1.σ ^ r) (Sum.inl i)≠Sum.inl j:=fun K e Ms i=>by
    obtain ⟨_,_,_,hσi,hσr⟩:=(Qi K e Ms).2
    by_cases hi:0 < e i
    . let sub:=Qe (Ms i) hi;let r0:=rootDart sub;let b0:=sub.σ⁻¹ r0;obtain ⟨t,ht⟩:=(Z0 sub.σ r0 b0).mp ⟨-1,by simp [b0]⟩;have vs:∃t,(sub.σ ^ t) r0=b0:=⟨t,ht⟩;let t0:=Nat.find vs;have vz:(sub.σ ^ t0) r0=b0:=Nat.find_spec vs;have hne:∀s < t0,(sub.σ ^ s) r0≠b0:=fun s hs h=>Nat.find_min vs hs h
      have hpow:∀s≤ t0,((Qi K e Ms).1.σ ^ (s+1)) (Sum.inl i)=Sum.inr ⟨i,(sub.σ ^ s) r0⟩:=by
        intro s;induction s with
        | zero=>intro _;simp [hσi,dif_pos hi,sub,r0]
        | succ s ih=>
          intro hs;rw [pSc,pM,ih (by omega),hσr i _ hi,if_neg (hne s (by omega)),pSc,pM]
      refine ⟨t0+2,by omega,?_,fun r hr hlt j=>?_⟩
      . rw [pSc,pM,hpow t0 le_rfl,vz,hσr i _ hi,if_pos rfl]
      . have h1:=hpow (r - 1) (by omega);rw [Nat.sub_add_cancel (by omega)] at h1;rw [h1];simp
    . exact ⟨1,Nat.zero_lt_one,by simp [hσi,dif_neg hi],fun r hr hlt=>by omega⟩
  have ks:∀i,kv (k0.σ i)=k8.σ (kv i):=fun i=>by
    obtain ⟨k3,vh,hm₁eq,hm₁min⟩:=kd k0 h7 hz i;obtain ⟨k4,vg,hm₂eq,hm₂min⟩:=kd k8 h8 hx (kv i)
    have kl:∀r,π ((k5.σ ^ r) (Sum.inl i))=(k6.σ ^ r) (Sum.inl (kv i)):=fun r=>by
      have:=Q7 π k5.σ k6.σ hπ_σ (r:ℤ) (Sum.inl i)
      simpa [hb] using this
    have vn:k3=k4:=by
      rcases lt_trichotomy k3 k4 with hlt | heq | hgt
      . exfalso;have h1:=kl k3;rw [hm₁eq,hb] at h1;exact hm₂min k3 vh hlt (kv (k0.σ i)) h1.symm
      . exact heq
      . exfalso;have h1:=kl k4;rw [hm₂eq] at h1;have h2:=(k2 ((k5.σ ^ k4) (Sum.inl i))).mpr ⟨k8.σ (kv i),h1⟩;obtain ⟨j,hj⟩:=h2;exact hm₁min k4 vg hgt j hj
    have h1:=kl k3;rw [hm₁eq,hb,vn,hm₂eq] at h1;exact slI h1
  have vj:kr=kq:=by
    rw [<- Quotient.out_eq kr,<- Quotient.out_eq kq];exact qS ⟨kv,ky,kt,ks⟩
  subst vj;have v6:kv=Equiv.refl _:=Zh.mh (Zi k0) (Zi k0) ky kt ks rfl (fun _=>rfl) (fun _=>rfl)
  have hc:∀i:Fin (2*k₁),π (Sum.inl i)=Sum.inl i:=fun i=>by
    rw [hb,v6];rfl
  have ki:∀i:Fin (2*k₁),∃heq:h7 i=h8 i,HEq (hz i) (hx i):=fun i=>by
    obtain ⟨_,_,kk,kc,kb⟩:=(Qi k0 h7 hz).2;obtain ⟨_,_,kj,ka,k9⟩:=(Qi k0 h8 hx).2
    have kp:0 < h7 i↔0 < h8 i:=by
      have h1:0 < h7 i↔¬ ∃j,k5.σ (Sum.inl i)=Sum.inl j:=by
        rw [kc];split_ifs with hi <;> simp [hi]
      have h2:0 < h8 i↔¬ ∃j,k6.σ (Sum.inl i)=Sum.inl j:=by
        rw [ka];split_ifs with hi <;> simp [hi]
      rw [h1,h2,<- hc i,<- hπ_σ (Sum.inl i),<- k2]
    by_cases kw:0 < h7 i
    . have kx:0 < h8 i:=kp.mp kw;let ha:=Qe (hz i) kw;let h9:=Qe (hx i) kx;let vb:=ha.σ⁻¹ (rootDart ha);let v5:=h9.σ⁻¹ (rootDart h9)
      let hl:Qg k₁ h7->Qg k₁ h7->Prop:=fun x y=>
        (¬ ∃j,x=Sum.inl j)/\(¬ ∃j,y=Sum.inl j)/\(y=k5.α x\/y=k5.σ x\/k5.σ y=x)
      let hh:Qg k₁ h8->Qg k₁ h8->Prop:=fun x y=>
        (¬ ∃j,x=Sum.inl j)/\(¬ ∃j,y=Sum.inl j)/\(y=k6.α x\/y=k6.σ x\/k6.σ y=x)
      have kh:∀x:Qg k₁ h7,RT hl (k5.σ (Sum.inl i)) x↔
          ∃d:Fin (2*h7 i),x=Sum.inr ⟨i,d⟩:=fun x=>by
        rw [kc,dif_pos kw];constructor
        . intro hr;induction hr with
          | refl=>exact ⟨rootDart ha,rfl⟩
          | @tail u w _ hs ih=>
            obtain ⟨d,rfl⟩:=ih;rcases hs.2.2 with rfl | rfl | hσw
            . rw [kk i d kw];exact ⟨ha.α d,rfl⟩
            . rw [kb i d kw] at hs ⊢;split_ifs at hs ⊢ with hd
              . exact absurd ⟨k0.σ i,rfl⟩ hs.2.1
              . exact ⟨ha.σ d,rfl⟩
            . rcases w with j | ⟨j,y⟩
              . exact absurd ⟨j,rfl⟩ hs.2.1
              . have hj:0 < h7 j:=by have:=y.isLt;omega
                rw [kb j y hj] at hσw;split_ifs at hσw with hy;have vr:j=i:=cA Sigma.fst (srI hσw);subst vr;exact ⟨y,rfl⟩
        . rintro ⟨d,rfl⟩
          induction ha.connected (rootDart ha) d with
          | refl=>exact rR
          | @tail u w _ hs ih=>
            rcases hs with rfl | rfl
            . exact rT ih (rS
                ⟨by simp,by simp,Or.inl (kk i u kw).symm⟩)
            . by_cases hu:u=vb
              . subst hu
                have vq:ha.σ vb=rootDart ha:=by change ha.σ (ha.σ.symm _)=_;simp
                rw [vq]
              . exact rT ih (rS
                  ⟨by simp,by simp,Or.inr (Or.inl (by rw [kb i u kw,if_neg hu]))⟩)
      have kg:∀y:Qg k₁ h8,RT hh (k6.σ (Sum.inl i)) y↔
          ∃d:Fin (2*h8 i),y=Sum.inr ⟨i,d⟩:=fun y=>by
        rw [ka,dif_pos kx];constructor
        . intro hr;induction hr with
          | refl=>exact ⟨rootDart h9,rfl⟩
          | @tail u w _ hs ih=>
            obtain ⟨d,rfl⟩:=ih;rcases hs.2.2 with rfl | rfl | hσw
            . rw [kj i d kx];exact ⟨h9.α d,rfl⟩
            . rw [k9 i d kx] at hs ⊢;split_ifs at hs ⊢ with hd
              . exact absurd ⟨k0.σ i,rfl⟩ hs.2.1
              . exact ⟨h9.σ d,rfl⟩
            . rcases w with j | ⟨j,y'⟩
              . exact absurd ⟨j,rfl⟩ hs.2.1
              . have hj:0 < h8 j:=by have:=y'.isLt;omega
                rw [k9 j y' hj] at hσw;split_ifs at hσw with hy;have vr:j=i:=cA Sigma.fst (srI hσw);subst vr;exact ⟨y',rfl⟩
        . rintro ⟨d,rfl⟩
          induction h9.connected (rootDart h9) d with
          | refl=>exact rR
          | @tail u w _ hs ih=>
            rcases hs with rfl | rfl
            . exact rT ih (rS
                ⟨by simp,by simp,Or.inl (kj i u kx).symm⟩)
            . by_cases hu:u=v5
              . subst hu
                have vq:h9.σ v5=rootDart h9:=by change h9.σ (h9.σ.symm _)=_;simp
                rw [vq]
              . exact rT ih (rS
                  ⟨by simp,by simp,Or.inr (Or.inl (by rw [k9 i u kx,if_neg hu]))⟩)
      have ko:∀x y:Qg k₁ h7,hl x y↔hh (π x) (π y):=fun x y=>by
        dsimp only [hl,hh];rw [<- k2 x,<- k2 y,<- hπ_α x,<- hπ_σ x,<- hπ_σ y,π.injective.eq_iff,π.injective.eq_iff,π.injective.eq_iff]
      have ke:∀x:Qg k₁ h7,RT hl (k5.σ (Sum.inl i)) x↔
          RT hh (k6.σ (Sum.inl i)) (π x):=fun x=>by
        rw [<- hc i,<- hπ_σ (Sum.inl i)];constructor
        . intro hr;induction hr with
          | refl=>exact rR
          | tail _ hs ih=>exact rT ih (rS ((ko _ _).mp hs))
        . intro hr
          have vp:∀a b:Qg k₁ h8,RT hh a b->
              RT hl (π.symm a) (π.symm b):=fun a b hab=>by
            induction hab with
            | refl=>exact rR
            | tail _ hs ih=>
              refine rT ih (rS ?_);rw [ko,eA,eA];exact hs
          simpa using vp _ _ hr
      have hf:∀d:Fin (2*h7 i),∃d':Fin (2*h8 i),π (Sum.inr ⟨i,d⟩)=Sum.inr ⟨i,d'⟩:=fun d=>
        (kg _).mp ((ke _).mp ((kh _).mpr ⟨d,rfl⟩))
      have hg:∀d':Fin (2*h8 i),∃d:Fin (2*h7 i),π.symm (Sum.inr ⟨i,d'⟩)=Sum.inr ⟨i,d⟩:=fun d'=>
        (kh _).mp ((ke _).mpr (by rw [eA];exact (kg _).mpr ⟨d',rfl⟩))
      let fi:Fin (2*h7 i)->Fin (2*h8 i):=fun d=>(hf d).choose;let gi:Fin (2*h8 i)->Fin (2*h7 i):=fun d'=>(hg d').choose;have vv:∀d,π (Sum.inr ⟨i,d⟩)=Sum.inr ⟨i,fi d⟩:=fun d=>(hf d).choose_spec;have vt:∀d',π.symm (Sum.inr ⟨i,d'⟩)=Sum.inr ⟨i,gi d'⟩:=fun d'=>(hg d').choose_spec
      let vl:Fin (2*h7 i) ≃ Fin (2*h8 i):=
        { toFun:=fi,invFun:=gi
          left_inv:=fun d=>by
            have h1:=vv d;have h2:=vt (fi d);rw [<- h1,eS] at h2;have h3:(⟨i,gi (fi d)⟩:Σ j,Fin (2*h7 j))=⟨i,d⟩:=srI h2.symm;exact eHq (sgI h3).2
          right_inv:=fun d'=>by
            have h1:=vt d';have h2:=vv (gi d');rw [<- h1,eA] at h2;have h3:(⟨i,fi (gi d')⟩:Σ j,Fin (2*h8 j))=⟨i,d'⟩:=srI h2.symm;exact eHq (sgI h3).2 }
      have k1:∀d,π (Sum.inr ⟨i,d⟩)=Sum.inr ⟨i,vl d⟩:=fun d=>(hf d).choose_spec
      have ku:h7 i=h8 i:=by
        have v2:=nCC vl;simp only [Nat.card_fin] at v2;omega
      refine ⟨ku,?_⟩
      have kz:∀(k3 k4:ℕ) (hm:k3=k4) (vk:0 < k3) (hm2:0 < k4)
          (kn:Qb k3) (km:Qb k4) (ψ:Fin (2*k3) ≃ Fin (2*k4)),
          ψ (rootDart (Qe kn vk))=rootDart (Qe km hm2)->
          (∀d,ψ ((Qe kn vk).α d)=(Qe km hm2).α (ψ d))->
          (∀d,ψ ((Qe kn vk).σ d)=(Qe km hm2).σ (ψ d))->
          HEq kn km:=fun k3 k4 hm vk hm2 kn km ψ h0 hα hσ=>by
        subst hm
        cases k3 with
        | zero=>exact absurd vk (Nat.not_lt_zero 0)
        | succ m=>
          have ha3:Quotient.mk (mapIsoSetoid (m+1)) (Qe kn vk)=kn:=Quotient.out_eq kn;have ha2:Quotient.mk (mapIsoSetoid (m+1)) (Qe km hm2)=km:=Quotient.out_eq km;exact hEq (by rw [<- ha3,<- ha2];exact qS ⟨ψ,h0,hα,hσ⟩)
      refine kz (h7 i) (h8 i) ku kw kx (hz i) (hx i) vl ?_ ?_ ?_
      . have h1:=hπ_σ (Sum.inl i);rw [hc i,kc,ka,dif_pos kw,dif_pos kx,k1] at h1;exact eHq (sgI (srI h1)).2
      . intro d;have h1:=hπ_α (Sum.inr ⟨i,d⟩);rw [kk i d kw,k1,k1,kj i _ kx] at h1;exact eHq (sgI (srI h1)).2
      . intro d;have h1:=hπ_σ (Sum.inr ⟨i,d⟩);rw [kb i d kw,k1,k9 i _ kx] at h1
        by_cases hd:d=vb
        . rw [if_pos hd,hc] at h1
          have hd2:vl d=v5:=by_contra fun hn=>by rw [if_neg hn] at h1;cases h1
          rw [hd] at hd2 ⊢;rw [hd2]
          have ha1:ha.σ vb=rootDart ha:=by change ha.σ (ha.σ.symm _)=_;simp
          have ha0:h9.σ v5=rootDart h9:=by change h9.σ (h9.σ.symm _)=_;simp
          rw [ha1,ha0];have h0:=hπ_σ (Sum.inl i);rw [hc i,kc,ka,dif_pos kw,dif_pos kx,k1] at h0;exact eHq (sgI (srI h0)).2
        . rw [if_neg hd,k1] at h1
          have hd2:vl d≠v5:=fun hn=>by rw [if_pos hn] at h1;cases h1
          rw [if_neg hd2] at h1;exact eHq (sgI (srI h1)).2
    . have kx:¬ 0 < h8 i:=fun h=>kw (kp.mpr h)
      have vy:h7 i=0:=by omega
      have vx:h8 i=0:=by omega
      refine ⟨vy.trans vx.symm,?_⟩
      have vm:∀(k3 k4:ℕ) (h1:k3=0) (h2:k4=0) (a:Qb k3) (b:Qb k4),HEq a b:=fun k3 k4 h1 h2=>by subst h1;subst h2;intro () ();exact HEq.rfl
      exact vm (h7 i) (h8 i) vy vx (hz i) (hx i)
  have ku:h7=h8:=funext fun i=>(ki i).1;subst ku;have vi:hz=hx:=funext fun i=>eHq (ki i).2;subst vi;rfl
private noncomputable def Qr {n:ℕ} (M:LM n) {x:Fin (2*n)}
    (hx:x ∉ Zp M):Fin (2*n):=
  let h:=Zw M hx
  Q0 M h.choose_spec.2.2
private lemma Qs {n:ℕ} (M:LM n) {x:Fin (2*n)} (hx:x ∉ Zp M) :
    Qr M hx ∈ Zp M:=
  Q1 M (Zw M hx).choose_spec.2.2
private lemma Qt {n:ℕ} (M:LM n) {x y:Fin (2*n)}
    (h9:Zu M x y) (hx:x ∉ Zp M) (hy:y ∉ Zp M) :
    Qr M hx=Qr M hy:=by
  have h8:=(Zw M hx).choose_spec;have h7:=(Zw M hy).choose_spec
  exact Q6 M
    (rT (Zv M h8.1) (rT h9 h7.1))
    h8.2.1 h7.2.1 h8.2.2 h7.2.2
private lemma Qu {n:ℕ} (M:LM n) {x:Fin (2*n)}
    (hx:x ∉ Zp M) (hv:vertexOf M x ∈ Zo M) :
    Qr M hx=Q0 M hv:=by
  have h7:=(Zw M hx).choose_spec;exact Q6 M (Zv M h7.1) h7.2.1 hx h7.2.2 hv
private def Qv {n:ℕ} (M:LM n) (d:Fin (2*n)):Set (Fin (2*n)):={x | ∃hx:x ∉ Zp M,Qr M hx=d}
private lemma Qw:Function.Surjective Qm:=by
  classical
  rintro ⟨⟨n,hn⟩,q⟩;let M:LM n:=q.out;have vi:=(Zi M).mg;let PK:Fin (2*n)->Prop:=fun d=>d ∈ Zp M
  have v8:∀(M':Zg (Fin (2*n))),(∀d,PK d->M'.α d=M.α d)->(∀d,¬ PK d->M'.α d=d)->(∀x y,PK x->PK y->(SameOrbit M'.σ x y↔SameOrbit M.σ x y))->
      ∀x y,PK x->PK y->M'.m4 x y:=by
    intro M' hαP _ horbP x y hx hy
    by_cases huv:vertexOf M (rootDart M)=vertexOf M (M.α (rootDart M))
    . have k9:∀z,PK z->z=rootDart M\/z=M.α (rootDart M):=fun z hz=>by
        dsimp only [PK] at hz;unfold Zp at hz;dsimp only at hz;rw [if_pos huv] at hz;exact hz
      have h0:M'.m4 (rootDart M) (M.α (rootDart M)):=rS (Or.inl (hαP (rootDart M) (Zq M)).symm)
      have haf:∀z,PK z->M'.m4 (rootDart M) z:=fun z hz=>by
        rcases k9 z hz with rfl | rfl;exact rR;exact h0
      exact rT (M'.m7.iseqv.symm (haf x hx)) (haf y hy)
    . have ha9:=Zm (underlyingGraph M) (Zl M) ⟨huv,rootDart M,rfl,rfl⟩
      have k0:Zo M={x | ∀c:Vertex M,¬ (x≠c/\∀z,(z=vertexOf M (rootDart M)\/z=vertexOf M (M.α (rootDart M)))->z≠c->
          ∀(hx:x≠c) (hz:z≠c),¬ ((underlyingGraph M).induce {w | w≠c}).Reachable ⟨x,hx⟩ ⟨z,hz⟩)}:=by
        unfold Zo;dsimp only;rw [if_neg huv]
      have v3:∀(u w:Vertex M) (hu:u ∈ Zo M) (hw:w ∈ Zo M),
          ((underlyingGraph M).induce (Zo M)).Reachable ⟨u,hu⟩ ⟨w,hw⟩:=fun u w hu hw=>by
        have kp:∀z (hz:z ∈ Zo M),
            ((underlyingGraph M).induce (Zo M)).Reachable
              ⟨vertexOf M (rootDart M),Zr M (Zq M)⟩ ⟨z,hz⟩:=fun z hz=>by
          by_cases hao:z=vertexOf M (rootDart M)
          . subst hao;exact sR _
          . have kv:=ha9.2.2.2.2.2 (vertexOf M (rootDart M)) ha9.1
            obtain ⟨p⟩:=kv.preconnected
              ⟨⟨vertexOf M (M.α (rootDart M)),ha9.2.1⟩,Ne.symm huv⟩
              ⟨⟨z,(Set.ext_iff.mp k0 z).mp hz⟩,hao⟩
            have vq:((underlyingGraph M).induce (Zo M)).Adj
                ⟨vertexOf M (rootDart M),Zr M (Zq M)⟩
                ⟨vertexOf M (M.α (rootDart M)),Zr M (rootBlockD_α M (Zq M))⟩:=
              ⟨huv,rootDart M,rfl,rfl⟩
            have ha7:∀{a b:{v:{w // w ∈ _} // v.1≠vertexOf M (rootDart M)}},((underlyingGraph M).induce _ |>.induce _).Walk a b->
                ((underlyingGraph M).induce (Zo M)).Reachable
                  ⟨a.1.1,(Set.ext_iff.mp k0 _).mpr a.1.2⟩ ⟨b.1.1,(Set.ext_iff.mp k0 _).mpr b.1.2⟩:=by
              intro a b p';induction p' with
              | nil=>exact sR _
              | @cons a b c hab _ ih=>
                exact (aR (show ((underlyingGraph M).induce (Zo M)).Adj
                  ⟨a.1.1,(Set.ext_iff.mp k0 _).mpr a.1.2⟩ ⟨b.1.1,(Set.ext_iff.mp k0 _).mpr b.1.2⟩ from hab)).trans ih
            exact (aR vq).trans (ha7 p)
        exact (kp u hu).symm.trans (kp w hw)
      obtain ⟨w⟩:=v3 (vertexOf M x) (vertexOf M y) (Zr M hx) (Zr M hy)
      have kg:∀{a b:{v:Vertex M // v ∈ Zo M}},((underlyingGraph M).induce (Zo M)).Walk a b->
          ∀(da db:Fin (2*n)),PK da->PK db->vertexOf M da=a.1->vertexOf M db=b.1->
            M'.m4 da db:=by
        intro a b p;induction p with
        | nil=>
          intro da db hda hdb ha hb;exact M'.m5 ((horbP da db hda hdb).mpr (qE (ha.trans hb.symm)))
        | @cons a b c hab _ ih=>
          intro da dc hda hak ha hc;obtain ⟨hne,d,hd1,hd2⟩:=hab
          have k1:PK d:=by
            dsimp only [PK];unfold Zp;dsimp only;rw [if_neg huv];exact ⟨hd1.symm ▸ a.2,hd2.symm ▸ b.2,hd1.symm ▸ hd2.symm ▸ hne⟩
          have h1:M'.m4 da d:=M'.m5 ((horbP da d hda k1).mpr (qE (ha.trans hd1.symm)));have h2:M'.m4 d (M.α d):=rS (Or.inl (hαP d k1).symm)
          exact rT (rT h1 h2)
            (ih (M.α d) dc (rootBlockD_α M k1) hak hd2 hc)
      exact kg w x y hx hy rfl rfl
  let ha1:=(Zi M).toZg.mo vi PK
    (fun d hd=>rootBlockD_α M hd) (fun d _=>M.α_fpfree d) (rootDart M) (Zq M) v8
  let AK:Zh {d // PK d}:=ha1.1;obtain ⟨hAK_α,hAK_root,hAK_orb,hAK_hit⟩:=ha1.2;have v0:2 ∣ Nat.card {d // PK d}:=Q8 AK.α AK.α_invol AK.α_fpfree;let k:=Nat.card {d // PK d} / 2
  have v1:Nat.card {d // PK d}=2*k:=by obtain ⟨m,hm⟩:=v0;dsimp only [k];omega
  obtain ⟨hk_pos,φK0,hφK0_r⟩:=AK.mj v1;let h7:LM k:=AK.mi hk_pos φK0 hφK0_r
  have kz:IsBlockMap h7:=by
    by_cases hau:k=1
    . exact Or.inl hau
    . right
      have hat:2≤ k:=by omega
      have huv:vertexOf M (rootDart M)≠vertexOf M (M.α (rootDart M)):=fun h=>by
        have hsub:Nat.card {d // PK d}≤ 2:=by
          have:Fintype {d // PK d}:=Fintype.ofFinite _
          rw [Nat.card_eq_fintype_card]
          have haq:Fintype.card {d // PK d}≤ Fintype.card Bool:=
            Fintype.card_le_of_injective (fun x=>decide (x.1=rootDart M)) (fun a b hab=>by
              have ha:a.1 ∈ Zp M:=a.2;have hb:b.1 ∈ Zp M:=b.2;unfold Zp at ha hb;dsimp only at ha hb;rw [if_pos h] at ha hb;rcases ha with ha | ha <;> rcases hb with hb | hb
              . exact sE (ha.trans hb.symm)
              . exfalso;simp only [ha,decide_true] at hab;exact M.α_fpfree (rootDart M) (hb.symm.trans (of_decide_eq_true hab.symm))
              . exfalso;simp only [hb,decide_true] at hab;exact M.α_fpfree (rootDart M) (ha.symm.trans (of_decide_eq_true hab))
              . exact sE (ha.trans hb.symm))
          simpa using haq
        omega
      have k7:∀x y:{d // PK d},vertexOf h7 (φK0 x)=vertexOf h7 (φK0 y)↔vertexOf M x.1=vertexOf M y.1:=fun x y=>by
        have vb:∀z:{d // PK d},φK0 (AK.σ z)=h7.σ (φK0 z):=fun z=>by simp [h7,Zh.mi]
        constructor
        . intro h;obtain ⟨z,hz⟩:=qE h;have h1:SameOrbit AK.σ x y:=⟨z,φK0.injective (by rw [Q7 φK0 AK.σ h7.σ vb z x];exact hz)⟩;exact qS ((hAK_orb x y).mp h1)
        . intro h;obtain ⟨z,hz⟩:=(hAK_orb x y).mpr (qE h);exact qS ⟨z,by rw [<- Q7 φK0 AK.σ h7.σ vb z x,hz]⟩
      have km:∀i:Fin (2*k),vertexOf h7 i≠vertexOf h7 (h7.α i):=fun i h=>by
        obtain ⟨x,rfl⟩:=φK0.surjective i
        have kn:h7.α (φK0 x)=φK0 (AK.α x):=by simp [h7,Zh.mi]
        rw [kn,k7,hAK_α] at h;have hx:x.1 ∈ Zp M:=x.2;unfold Zp at hx;dsimp only at hx;rw [if_neg huv] at hx;exact hx.2.2 h
      let han:Vertex h7->{v:Vertex M // v ∈ Zo M}:=
        Quotient.lift (fun i=>⟨vertexOf M (φK0.symm i).1,Zr M (φK0.symm i).2⟩)
          (fun a b h=>sE ((k7 (φK0.symm a) (φK0.symm b)).mp (by
            rw [eA,eA];exact qS h)))
      have kq:Function.Bijective han:=⟨by
        intro kl kk h
        induction kl using Quotient.ind with | _ a=>
        induction kk using Quotient.ind with | _ b=>
        have h1:vertexOf M (φK0.symm a).1=vertexOf M (φK0.symm b).1:=cA Subtype.val h;have h2:=(k7 (φK0.symm a) (φK0.symm b)).mpr h1
        rw [eA,eA] at h2;exact h2,
        fun ⟨v,hv⟩=>by
          obtain ⟨d,hd,hdv⟩:=Zs M hv;exact ⟨vertexOf h7 (φK0 ⟨d,hd⟩),sE (by change vertexOf M (φK0.symm (φK0 ⟨d,hd⟩)).1=v;simpa using hdv)⟩⟩
      let eV:Vertex h7 ≃ {v:Vertex M // v ∈ Zo M}:=Equiv.ofBijective han kq
      have v5:∀kl kk:Vertex h7,
          (underlyingGraph h7).Adj kl kk↔((underlyingGraph M).induce (Zo M)).Adj (eV kl) (eV kk):=fun kl kk=>by
        induction kl using Quotient.ind with | _ a=>
        induction kk using Quotient.ind with | _ b=>
        constructor
        . rintro ⟨hne,d,hd1,hd2⟩;refine ⟨fun h=>hne (eV.injective (sE h)),(φK0.symm d).1,?_,?_⟩
          . have h1:=cA (fun u=>(eV u).1) hd1;exact h1
          . have h2:=cA (fun u=>(eV u).1) hd2
            have vp:(φK0.symm (h7.α d)).1=M.α (φK0.symm d).1:=by
              have h3:φK0.symm (h7.α d)=AK.α (φK0.symm d):=by
                change φK0.symm (φK0 (AK.α (φK0.symm d)))=_;simp
              rw [h3,hAK_α];rfl
            rwa [<- vp]
        . rintro ⟨hne,d,hd1,hd2⟩;change vertexOf M d=vertexOf M (φK0.symm a).1 at hd1;change vertexOf M (M.α d)=vertexOf M (φK0.symm b).1 at hd2
          have k1:PK d:=by
            dsimp only [PK];unfold Zp;dsimp only;rw [if_neg huv];exact ⟨hd1.symm ▸ Zr M (φK0.symm a).2,hd2.symm ▸ Zr M (φK0.symm b).2,hd1.symm ▸ hd2.symm ▸ hne⟩
          refine ⟨fun h=>hne (cA (fun u=>(eV u).1) h),φK0 ⟨d,k1⟩,?_,?_⟩
          . change vertexOf h7 (φK0 ⟨d,k1⟩)=vertexOf h7 a;rw [<- eA φK0 a,k7];exact hd1
          . have vp:h7.α (φK0 ⟨d,k1⟩)=φK0 (AK.α ⟨d,k1⟩):=by simp [h7,Zh.mi]
            change vertexOf h7 (h7.α (φK0 ⟨d,k1⟩))=vertexOf h7 b;rw [vp,<- eA φK0 b,k7,hAK_α];exact hd2
      refine ⟨hat,km,fun w=>?_⟩;have ha9:=Zm (underlyingGraph M) (Zl M) ⟨huv,rootDart M,rfl,rfl⟩
      have k0:Zo M={x | ∀c:Vertex M,¬ (x≠c/\∀z,(z=vertexOf M (rootDart M)\/z=vertexOf M (M.α (rootDart M)))->z≠c->
          ∀(hx:x≠c) (hz:z≠c),¬ ((underlyingGraph M).induce {w | w≠c}).Reachable ⟨x,hx⟩ ⟨z,hz⟩)}:=by
        unfold Zo;dsimp only;rw [if_neg huv]
      have v6:=ha9.2.2.2.2.2 (eV w).1 ((Set.ext_iff.mp k0 _).mp (eV w).2)
      let hal:(underlyingGraph h7).induce {v | v≠w} ≃g
          ((underlyingGraph M).induce _).induce {x | x.1≠(eV w).1}:=
        { toFun:=fun ⟨v,hv⟩=>⟨⟨(eV v).1,(Set.ext_iff.mp k0 _).mp (eV v).2⟩,fun h=>hv (eV.injective (sE h))⟩
          invFun:=fun ⟨⟨v,hv⟩,hne⟩=>⟨eV.symm ⟨v,(Set.ext_iff.mp k0 _).mpr hv⟩,fun h=>hne (by have:=cA (fun u=>(eV u).1) h;simpa using this)⟩
          left_inv:=fun ⟨v,_⟩=>sE (by simp)
          right_inv:=fun ⟨⟨v,_⟩,_⟩=>sE (sE (by simp))
          map_rel_iff':=fun {a b}=>(v5 a.1 b.1).symm }
      exact hal.connected_iff.mpr v6
  let ham:{x:RM k // IBQ x}:=⟨Quotient.mk (mapIsoSetoid k) h7,kz⟩;let hl:LM k:=ham.1.out;have vx:MapIso h7 hl:=qE (Quotient.out_eq ham.1).symm;obtain ⟨ψK,hψK_0,hψK_α,hψK_σ⟩:=vx;let k2:{d // PK d} ≃ Fin (2*k):=φK0.trans ψK
  have vm:k2 AK.root=rootDart hl:=by
    change ψK (φK0 AK.root)=rootDart hl;rw [<- hψK_0];exact cA ψK hφK0_r
  have v2:∀x,k2 (AK.α x)=hl.α (k2 x):=fun x=>by
    change ψK (φK0 (AK.α x))=hl.α (ψK (φK0 x));rw [<- hψK_α];exact cA ψK (by simp [h7,Zh.mi])
  have ki:∀x,k2 (AK.σ x)=hl.σ (k2 x):=fun x=>by
    change ψK (φK0 (AK.σ x))=hl.σ (ψK (φK0 x));rw [<- hψK_σ];exact cA ψK (by simp [h7,Zh.mi])
  have ht:∀(d x:Fin (2*n)),x ∈ Qv M d->M.α x ∈ Qv M d:=fun d x ⟨hx,hcx⟩=>by
    have kn:M.α x ∉ Zp M:=fun h=>hx (M.α_invol x ▸ rootBlockD_α M h);refine ⟨kn,(Qt M (rS ⟨hx,kn,Or.inl rfl⟩) hx kn).symm.trans hcx⟩
  have hq:∀d ∈ Zp M,(Qv M d).Nonempty↔M.σ d ∉ Zp M:=fun d hd=>by
    constructor
    . rintro ⟨x,hx,hcx⟩;have ko:=(Zw M hx).choose_spec;let b:=(Zw M hx).choose;have hay:Q0 M ko.2.2=d:=hcx;have ke:0 < Zz M ko.2.2:=Q2 M ko.2.2;have hpow:(M.σ ^ Zz M ko.2.2) d=b:=hay ▸ Q5 M ko.2.2
      by_cases hag:Zz M ko.2.2=1
      . rw [hag,pow_one] at hpow;rw [hpow];exact ko.2.1
      . have kx:(M.σ⁻¹ ^ (Zz M ko.2.2 - 1)) b=M.σ d:=by
          rw [<- hpow,inv_pow,<- pM]
          have v4:M.σ ^ Zz M ko.2.2=M.σ ^ (Zz M ko.2.2 - 1)*M.σ:=by
            rw [<- pow_succ,Nat.sub_add_cancel ke]
          rw [v4,<- mul_assoc,inv_mul_cancel,one_mul]
        rw [<- kx];exact Q3 M ko.2.2 (by omega) (by omega)
    . intro kd
      have hf:vertexOf M (M.σ d) ∈ Zo M:=by
        have:vertexOf M (M.σ d)=vertexOf M d:=qS ⟨-1,by simp⟩
        rw [this];exact Zr M hd
      have k4:Zz M hf=1:=by
        have ke:=Q2 M hf
        by_contra hne
        exact Q3 M hf Nat.zero_lt_one (by omega) (by
          rw [pow_one];change M.σ.symm (M.σ d) ∈ Zp M;simpa using hd)
      have kw:Q0 M hf=d:=by
        unfold Q0;rw [k4,pow_one];change M.σ.symm (M.σ d)=d;simp
      exact ⟨M.σ d,kd,(Qu M kd hf).trans kw⟩
  let h8:Fin (2*k)->Fin (2*n):=fun i=>(k2.symm i).1;have hh:∀i,h8 i ∈ Zp M:=fun i=>(k2.symm i).2;let e:Fin (2*k)->ℕ:=fun i=>Nat.card {x // x ∈ Qv M (h8 i)} / 2
  have h9:∀i,Nat.card {x // x ∈ Qv M (h8 i)}=2*e i:=fun i=>by
    let har:Pm {x // x ∈ Qv M (h8 i)}:=
      { toFun:=fun x=>⟨M.α x.1,ht (h8 i) x.1 x.2⟩
        invFun:=fun x=>⟨M.α x.1,ht (h8 i) x.1 x.2⟩
        left_inv:=fun x=>sE (M.α_invol x.1)
        right_inv:=fun x=>sE (M.α_invol x.1) }
    have haw:=Q8 har (fun x=>sE (M.α_invol x.1))
      (fun x h=>M.α_fpfree x.1 (cA Subtype.val h))
    obtain ⟨m,hm⟩:=haw;dsimp only [e];omega
  have hp:∀i,0 < e i↔M.σ (h8 i) ∉ Zp M:=fun i=>by
    rw [<- hq (h8 i) (hh i)];constructor
    . intro h
      have ke:0 < Nat.card {x // x ∈ Qv M (h8 i)}:=by have:=h9 i;omega
      have:Nonempty {x // x ∈ Qv M (h8 i)}:=Nat.card_pos_iff.mp ke |>.1
      obtain ⟨⟨x,hx⟩⟩:=this;exact ⟨x,hx⟩
    . rintro ⟨x,hx⟩
      have:Nonempty {x // x ∈ Qv M (h8 i)}:=⟨⟨x,hx⟩⟩
      have ke:0 < Nat.card {x // x ∈ Qv M (h8 i)}:=Nat.card_pos
      have:=h9 i;omega
  have v9:∀(i:Fin (2*k)) (hi:0 < e i) (M':Zg (Fin (2*n))),(∀x,x ∈ Qv M (h8 i)->M'.α x=M.α x)->(∀x,x ∉ Qv M (h8 i)->M'.α x=x)->(∀x y,x ∈ Qv M (h8 i)->y ∈ Qv M (h8 i)->(SameOrbit M'.σ x y↔SameOrbit M.σ x y))->
      ∀x y,x ∈ Qv M (h8 i)->y ∈ Qv M (h8 i)->M'.m4 x y:=by
    intro i hi M' hαP _ horbP x y hx hy
    have ha4:M.σ (h8 i) ∈ Qv M (h8 i):=by
      have kd:=(hp i).mp hi
      have hf:vertexOf M (M.σ (h8 i)) ∈ Zo M:=by
        have:vertexOf M (M.σ (h8 i))=vertexOf M (h8 i):=qS ⟨-1,by simp⟩
        rw [this];exact Zr M (hh i)
      have k4:Zz M hf=1:=by
        have ke:=Q2 M hf
        by_contra hne
        exact Q3 M hf Nat.zero_lt_one (by omega) (by
          rw [pow_one];change M.σ.symm (M.σ (h8 i)) ∈ Zp M;simpa using hh i)
      have kw:Q0 M hf=h8 i:=by
        unfold Q0;rw [k4,pow_one];change M.σ.symm (M.σ (h8 i))=h8 i;simp
      exact ⟨kd,(Qu M kd hf).trans kw⟩
    have vc:∀z,z ∈ Qv M (h8 i)->M'.m4 z (M.σ (h8 i)):=fun z ⟨hz,hcz⟩=>by
      have ha2:=(Zw M hz).choose_spec;let b:=(Zw M hz).choose
      have kt:∀u w,Zu M u w->u ∈ Qv M (h8 i)->M'.m4 u w:=fun u w hfl=>by
        induction hfl with
        | refl=>intro _;exact rR
        | @tail a c h1 hs ih=>
          intro hu;have ky:a ∈ Qv M (h8 i):=⟨hs.1,(Qt M h1 hu.1 hs.1).symm.trans hu.2⟩;have hac:c ∈ Qv M (h8 i):=⟨hs.2.1,(Qt M (rS hs) hs.1 hs.2.1).symm.trans ky.2⟩;refine rT (ih hu) ?_;rcases hs.2.2 with rfl | ⟨_,heq⟩
          . exact rS (Or.inl (hαP a ky).symm)
          . exact M'.m5 ((horbP a c ky hac).mpr (qE heq))
      have h1:M'.m4 z b:=kt z b ha2.1 ⟨hz,hcz⟩;have hae:b ∈ Qv M (h8 i):=⟨ha2.2.1,(Qt M ha2.1 hz ha2.2.1).symm.trans hcz⟩
      have hb1:vertexOf M b=vertexOf M (M.σ (h8 i)):=by
        have h1:vertexOf M (h8 i)=vertexOf M b:=(hcz ▸ Q4 M ha2.2.2);have h2:vertexOf M (h8 i)=vertexOf M (M.σ (h8 i)):=qS ⟨1,by simp⟩;exact h1.symm.trans h2
      have h2:M'.m4 b (M.σ (h8 i)):=M'.m5 ((horbP b (M.σ (h8 i)) hae ha4).mpr (qE hb1));exact rT h1 h2
    exact rT (vc x hx) (M'.m7.iseqv.symm (vc y hy))
  have kc:∀(i:Fin (2*k)) (hi:0 < e i),M.σ (h8 i) ∈ Qv M (h8 i):=fun i hi=>by
    have kd:=(hp i).mp hi
    have hf:vertexOf M (M.σ (h8 i)) ∈ Zo M:=by
      have:vertexOf M (M.σ (h8 i))=vertexOf M (h8 i):=qS ⟨-1,by simp⟩
      rw [this];exact Zr M (hh i)
    have k4:Zz M hf=1:=by
      have ke:=Q2 M hf
      by_contra hne
      exact Q3 M hf Nat.zero_lt_one (by omega) (by
        rw [pow_one];change M.σ.symm (M.σ (h8 i)) ∈ Zp M;simpa using hh i)
    have kw:Q0 M hf=h8 i:=by
      unfold Q0;rw [k4,pow_one];change M.σ.symm (M.σ (h8 i))=h8 i;simp
    exact ⟨kd,(Qu M kd hf).trans kw⟩
  let ho:∀(i:Fin (2*k)) (hi:0 < e i),
      { A:Zh {x // x ∈ Qv M (h8 i)} //
        (∀x,(A.α x).1=M.α x.1)/\A.root=⟨M.σ (h8 i),kc i hi⟩/\
        (∀x y,SameOrbit A.σ x y↔SameOrbit M.σ x.1 y.1)/\
        (∀x,∀m:ℕ,0 < m->(M.σ ^ m) x.1 ∈ Qv M (h8 i)->(∀j,0 < j->j < m->(M.σ ^ j) x.1 ∉ Qv M (h8 i))->(A.σ x).1=(M.σ ^ m) x.1) }:=
    fun i hi=>(Zi M).toZg.mo vi (fun x=>x ∈ Qv M (h8 i))
      (fun x hx=>ht (h8 i) x hx) (fun x _=>M.α_fpfree x) (M.σ (h8 i)) (kc i hi) (v9 i hi)
  let va:∀(m:ℕ) (h:∀_:0 < m,RM m),Qb m:=fun m h=>
    match m,h with
    | 0,_=>()
    | m'+1,h=>h (Nat.succ_pos m')
  let Ms:∀i:Fin (2*k),Qb (e i):=fun i=>
    va (e i) (fun hi=>(ho i hi).1.ml (h9 i))
  have kj:∀(i:Fin (2*k)) (hi:0 < e i),
      (ho i hi).1.Iso (Zi (Qe (Ms i) hi)):=fun i hi=>by
    have ve:(ho i hi).1.ml (h9 i)=
        Quotient.mk (mapIsoSetoid (e i)) (Qe (Ms i) hi):=by
      have haj:∀(m:ℕ) (hm:0 < m) (r:RM m),
          r=Quotient.mk (mapIsoSetoid m) (Qe (va m (fun _=>r)) hm):=by
        intro m hm r;cases m with
        | zero=>exact absurd hm (Nat.not_lt_zero 0)
        | succ m'=>exact (Quotient.out_eq r).symm
      exact haj (e i) hi ((ho i hi).1.ml (h9 i))
    have vv:Nat.card (Fin (2*e i))=2*e i:=Nat.card_fin _;have haf:=Zj (Qe (Ms i) hi);rw [<- haf] at ve;exact (Zh.mn (ho i hi).1 (Zi (Qe (Ms i) hi)) (h9 i) vv).mp ve
  let k8:∀(i:Fin (2*k)) (hi:0 < e i),{x // x ∈ Qv M (h8 i)} ≃ Fin (2*e i):=fun i hi=>(kj i hi).choose;have hg:∀(i:Fin (2*k)) (hi:0 < e i),k8 i hi (ho i hi).1.root=rootDart (Qe (Ms i) hi)/\(∀x,k8 i hi ((ho i hi).1.α x)=(Qe (Ms i) hi).α (k8 i hi x))/\(∀x,k8 i hi ((ho i hi).1.σ x)=(Qe (Ms i) hi).σ (k8 i hi x)):=fun i hi=>(kj i hi).choose_spec
  let vj:Qg k e->Fin (2*n):=fun x=>
    match x with
    | Sum.inl i=>h8 i
    | Sum.inr ⟨i,y⟩=>((k8 i (by have:=y.isLt;omega)).symm y).1
  let kb:Fin (2*n)->Qg k e:=fun x=>
    if hx:x ∈ Zp M then Sum.inl (k2 ⟨x,hx⟩)
    else
      let i:=k2 ⟨Qr M hx,Qs M hx⟩
      have hax:h8 i=Qr M hx:=by dsimp only [h8,i];rw [eS]
      have hap:x ∈ Qv M (h8 i):=⟨hx,hax.symm⟩;have hi:0 < e i:=(hp i).mpr ((hq (h8 i) (hh i)).mp ⟨x,hap⟩)
      Sum.inr ⟨i,k8 i hi ⟨x,hap⟩⟩
  have hΦ_left:Function.LeftInverse kb vj:=fun x=>by
    rcases x with i | ⟨i,y⟩
    . dsimp only [vj,kb];rw [dif_pos (hh i)];exact cA Sum.inl (by change k2 (k2.symm i)=i;exact eA k2 i)
    . have hi:0 < e i:=by have:=y.isLt;omega
      let c:=(k8 i hi).symm y;have ha0:c.1 ∉ Zp M:=c.2.1;have hak:Qr M ha0=h8 i:=c.2.2
      have vg:k2 ⟨Qr M ha0,Qs M ha0⟩=i:=by
        have:(⟨Qr M ha0,Qs M ha0⟩:{d // PK d})=k2.symm i:=sE hak
        rw [this,eA]
      dsimp only [vj,kb];rw [dif_neg ha0];apply cA Sum.inr;refine sgE vg ?_
      have h1:∀(j:Fin (2*k)) (hj:0 < e j) (heq:j=i) (hc:c.1 ∈ Qv M (h8 j)),
          HEq (k8 j hj ⟨c.1,hc⟩) y:=fun j hj heq hc=>by
        subst heq;exact hEq (by
          have:(⟨c.1,hc⟩:{x // x ∈ Qv M (h8 j)})=(k8 j hi).symm y:=sE rfl
          rw [this,eA])
      exact h1 _ _ vg _
  have hΦ_right:Function.RightInverse kb vj:=fun x=>by
    dsimp only [kb]
    split_ifs with hx
    . simp only [vj,h8,eS]
    . simp only [vj,eS]
  let Φ:Qg k e ≃ Fin (2*n):={ toFun:=vj,invFun:=kb,left_inv:=hΦ_left,right_inv:=hΦ_right };let z:Qj:=⟨⟨k,hk_pos⟩,ham,e,Ms⟩
  have k5:Nat.card (Qg k e)=2*n:=by
    rw [nCC Φ,Nat.card_fin]
  have vf:Qk z=n:=by
    have h1:=Qh k e;dsimp only [Qk,z];omega
  let G:=(Qi hl e Ms).1;obtain ⟨hG_root,hG_αi,hG_αr,hG_σi,hG_σr⟩:=(Qi hl e Ms).2;change G.root=_ at hG_root;change ∀i,G.α (Sum.inl i)=_ at hG_αi;change ∀i y hi,G.α (Sum.inr ⟨i,y⟩)=_ at hG_αr;change ∀i,G.σ (Sum.inl i)=_ at hG_σi;change ∀i y hi,G.σ (Sum.inr ⟨i,y⟩)=_ at hG_σr
  have hΦ_root:Φ G.root=(Zi M).root:=by
    rw [hG_root];change (k2.symm (rootDart hl)).1=rootDart M;rw [<- vm,eS,hAK_root]
  have hΦ_α:∀x:Qg k e,Φ (G.α x)=M.α (Φ x):=fun x=>by
    rcases x with i | ⟨i,y⟩
    . rw [hG_αi];change (k2.symm (hl.α i)).1=M.α (k2.symm i).1
      have h1:hl.α i=k2 (AK.α (k2.symm i)):=by rw [v2,eA]
      rw [h1,eS,hAK_α];rfl
    . have hi:0 < e i:=by have:=y.isLt;omega
      rw [hG_αr i y hi];change ((k8 i hi).symm ((Qe (Ms i) hi).α y)).1=M.α ((k8 i hi).symm y).1
      have h1:(k8 i hi).symm ((Qe (Ms i) hi).α y)=(ho i hi).1.α ((k8 i hi).symm y):=by
        apply (k8 i hi).injective;rw [eA,(hg i hi).2.1,eA]
      rw [h1,(ho i hi).2.1]
  have hΦ_σ:∀x:Qg k e,Φ (G.σ x)=M.σ (Φ x):=fun x=>by
    rcases x with i | ⟨i,y⟩
    . rw [hG_σi]
      split_ifs with hi
      . change ((k8 i hi).symm (rootDart (Qe (Ms i) hi))).1=M.σ (h8 i);rw [<- (hg i hi).1,eS,(ho i hi).2.2.1]
      . have vo:M.σ (h8 i) ∈ Zp M:=by_contra fun h=>hi ((hp i).mpr h)
        change (k2.symm (hl.σ i)).1=M.σ (h8 i)
        have h1:hl.σ i=k2 (AK.σ (k2.symm i)):=by rw [ki,eA]
        rw [h1,eS]
        have vt:=hAK_hit (k2.symm i) 1 Nat.zero_lt_one
          (by change (M.σ ^ 1) (h8 i) ∈ Zp M;simpa using vo) (fun j h1 h2=>by omega)
        exact vt.trans (by simp [Zi,h8])
    . have hi:0 < e i:=by have:=y.isLt;omega
      rw [hG_σr i y hi];let c:=(k8 i hi).symm y;have had:Φ (Sum.inr ⟨i,y⟩)=c.1:=rfl;rw [had]
      by_cases vn:M.σ c.1 ∈ Qv M (h8 i)
      . have vh:((ho i hi).1.σ c).1=M.σ c.1:=by
          simpa using (ho i hi).2.2.2.2 c 1 Nat.zero_lt_one (by simpa using vn) (fun j h1 h2=>by omega)
        have ha5:y≠(Qe (Ms i) hi).σ⁻¹ (rootDart (Qe (Ms i) hi)):=fun h=>by
          have h1:(Qe (Ms i) hi).σ y=rootDart (Qe (Ms i) hi):=by
            rw [h];change (Qe (Ms i) hi).σ ((Qe (Ms i) hi).σ.symm _)=_;simp
          have h2:(ho i hi).1.σ c=(ho i hi).1.root:=(k8 i hi).injective (by
            rw [(hg i hi).2.2,(hg i hi).1,eA];exact h1)
          have h3:M.σ c.1=M.σ (h8 i):=by rw [<- vh,h2,(ho i hi).2.2.1]
          have h4:c.1=h8 i:=M.σ.injective h3;exact c.2.1 (h4.symm ▸ hh i)
        rw [if_neg ha5];change ((k8 i hi).symm ((Qe (Ms i) hi).σ y)).1=M.σ c.1
        have h1:(k8 i hi).symm ((Qe (Ms i) hi).σ y)=(ho i hi).1.σ c:=(k8 i hi).injective (by
          rw [eA,(hg i hi).2.2,eA])
        rw [h1,vh]
      ·
        have k3:vertexOf M c.1 ∈ Zo M:=by_contra fun hnv=>vn (by
          have hr:M.σ c.1 ∉ Zp M:=fun hd=>hnv (by
            have:vertexOf M c.1=vertexOf M (M.σ c.1):=qS ⟨1,by simp⟩
            rw [this];exact Zr M hd)
          exact ⟨hr,(Qt M
            (rS ⟨c.2.1,hr,Or.inr ⟨hnv,qS ⟨1,by simp⟩⟩⟩) c.2.1 hr).symm.trans c.2.2⟩)
        have kf:M.σ c.1 ∈ Zp M:=by_contra fun hr=>vn (by
          have hf:vertexOf M (M.σ c.1) ∈ Zo M:=by
            have:vertexOf M (M.σ c.1)=vertexOf M c.1:=qS ⟨-1,by simp⟩
            rw [this];exact k3
          have kr:Zz M hf=Zz M k3+1:=by
            have haq:Zz M hf≤ Zz M k3+1:=by
              by_contra hlt
              exact Q3 M hf (by omega) (Nat.lt_of_not_ge hlt) (by
                rw [pow_succ,pM,show M.σ⁻¹ (M.σ c.1)=c.1 by change M.σ.symm (M.σ c.1)=_;simp]
                exact Q1 M k3)
            have hav:Zz M k3+1≤ Zz M hf:=by
              by_contra hlt
              have ke:=Q2 M hf
              by_cases hag:Zz M hf=1
              . have k9:=Q1 M hf;unfold Q0 at k9;rw [hag,pow_one] at k9
                have:M.σ⁻¹ (M.σ c.1)=c.1:=by change M.σ.symm (M.σ c.1)=_;simp
                rw [this] at k9;exact c.2.1 k9
              . have k9:=Q1 M hf;unfold Q0 at k9
                rw [show Zz M hf=(Zz M hf - 1)+1 by omega,pow_succ,pM,show M.σ⁻¹ (M.σ c.1)=c.1 by change M.σ.symm (M.σ c.1)=_;simp] at k9
                exact Q3 M k3 (by omega) (by omega) k9
            omega
          have v7:Q0 M hf=Q0 M k3:=by
            unfold Q0;rw [kr,pow_succ,pM]
            rw [show M.σ⁻¹ (M.σ c.1)=c.1 by change M.σ.symm (M.σ c.1)=_;simp]
          exact ⟨hr,(Qu M hr hf).trans (v7.trans ((Qu M c.2.1 k3).symm.trans c.2.2))⟩)
        have vw:Q0 M k3=h8 i:=(Qu M c.2.1 k3).symm.trans c.2.2;have k6:(M.σ ^ Zz M k3) (h8 i)=c.1:=(cA (M.σ ^ Zz M k3) vw).symm.trans (Q5 M k3)
        have vy:(AK.σ (k2.symm i)).1=M.σ c.1:=by
          have vt:=hAK_hit (k2.symm i) (Zz M k3+1) (by omega)
            (by change (M.σ ^ (Zz M k3+1)) (h8 i) ∈ Zp M
                rw [pSc,pM,k6];exact kf)
            (fun j hj0 hjlt=>by
              change (M.σ ^ j) (h8 i) ∉ Zp M
              by_cases ha8:j=Zz M k3
              . rw [ha8,k6];exact c.2.1
              . have kx:(M.σ⁻¹ ^ (Zz M k3 - j)) c.1=(M.σ ^ j) (h8 i):=by
                  have v4:M.σ ^ Zz M k3=M.σ ^ (Zz M k3 - j)*M.σ ^ j:=by
                    rw [<- pow_add,Nat.sub_add_cancel (by omega)]
                  calc (M.σ⁻¹ ^ (Zz M k3 - j)) c.1
                      =(M.σ⁻¹ ^ (Zz M k3 - j)) ((M.σ ^ Zz M k3) (h8 i)):=by rw [k6]
                    _=((M.σ ^ (Zz M k3 - j))⁻¹*(M.σ ^ (Zz M k3 - j)*M.σ ^ j)) (h8 i):=by
                        rw [v4,inv_pow,<- pM]
                    _=(M.σ ^ j) (h8 i):=by rw [<- mul_assoc,inv_mul_cancel,one_mul]
                rw [<- kx];exact Q3 M k3 (by omega) (by omega))
          rw [vt];change (M.σ ^ (Zz M k3+1)) (h8 i)=M.σ c.1;rw [pSc,pM,k6]
        have vz:(ho i hi).1.σ c=(ho i hi).1.root:=by
          obtain ⟨m0,hm0⟩:=(Z0 M.σ c.1 (M.σ (h8 i))).mp (by
            have h1:SameOrbit M.σ (h8 i) c.1:=⟨Zz M k3,by rw [zNC,k6]⟩;exact (sO M.σ).trans ((sO M.σ).symm h1) ⟨1,by simp⟩)
          have ku:∃r,0 < r/\(M.σ ^ r) c.1=M.σ (h8 i):=by
            by_cases ha6:m0=0
            . subst ha6;simp at hm0;obtain ⟨L,hLpos,hLeq⟩:=Z1 M.σ c.1;exact ⟨L,hLpos,hLeq.trans hm0⟩
            . exact ⟨m0,Nat.pos_of_ne_zero ha6,hm0⟩
          let r:=Nat.find ku;have vr:0 < r:=(Nat.find_spec ku).1;have vd:(M.σ ^ r) c.1=M.σ (h8 i):=(Nat.find_spec ku).2
          have vs:∀j,0 < j->j < r->(M.σ ^ j) c.1 ∉ Qv M (h8 i):=fun j hj0 hjlt hjC=>by
            have ka:vertexOf M ((M.σ ^ j) c.1) ∈ Zo M:=by
              have:vertexOf M ((M.σ ^ j) c.1)=vertexOf M c.1:=qS ⟨-(j:ℤ),by
                rw [zpow_neg,zNC,<- pM,inv_mul_cancel,Equiv.Perm.one_apply]⟩
              rw [this];exact k3
            have ks:Q0 M ka=h8 i:=(Qu M hjC.1 ka).symm.trans hjC.2
            have hj_step:Zz M ka < j:=by
              by_contra hav
              have hne1:j≠1:=fun h=>by subst h;rw [pow_one] at hjC;exact hjC.1 kf
              have hai:0 < j - 1:=by omega
              have hah:j - 1 < Zz M ka:=by
                by_contra hge2
                have vu:Zz M ka=j - 1:=by omega
                have h1:(M.σ⁻¹ ^ (j - 1)) ((M.σ ^ j) c.1)=M.σ c.1:=by
                  have v4:M.σ ^ j=M.σ ^ (j - 1)*M.σ:=by rw [<- pow_succ,Nat.sub_add_cancel (by omega)]
                  rw [v4,inv_pow,<- pM,<- mul_assoc,inv_mul_cancel,one_mul]
                have h2:h8 i=M.σ c.1:=
                  calc h8 i=Q0 M ka:=ks.symm
                    _=(M.σ⁻¹ ^ Zz M ka) ((M.σ ^ j) c.1):=rfl
                    _=(M.σ⁻¹ ^ (j - 1)) ((M.σ ^ j) c.1):=by rw [vu]
                    _=M.σ c.1:=h1
                have has:(M.σ ^ 2) c.1=M.σ (h8 i):=by
                  rw [pow_two,pM,<- h2]
                exact Nat.find_min ku (show 2 < r by omega) ⟨by omega,has⟩
              exact Q3 M ka hai hah (by
                have v4:M.σ ^ j=M.σ ^ (j - 1)*M.σ:=by rw [<- pow_succ,Nat.sub_add_cancel (by omega)]
                rw [v4,inv_pow,<- pM,<- mul_assoc,inv_mul_cancel,one_mul];exact kf)
            have kh:(M.σ ^ (j - Zz M ka+1)) c.1=M.σ (h8 i):=by
              have h1:(M.σ ^ (j - Zz M ka)) c.1=h8 i:=by
                have v4:M.σ ^ j=M.σ ^ Zz M ka*M.σ ^ (j - Zz M ka):=by
                  rw [<- pow_add,Nat.add_sub_cancel' (by omega)]
                calc (M.σ ^ (j - Zz M ka)) c.1
                    =((M.σ ^ Zz M ka)⁻¹*(M.σ ^ Zz M ka*M.σ ^ (j - Zz M ka))) c.1:=by
                        rw [<- mul_assoc,inv_mul_cancel,one_mul]
                  _=(M.σ⁻¹ ^ Zz M ka) ((M.σ ^ j) c.1):=by
                        rw [<- v4,inv_pow,<- pM]
                  _=Q0 M ka:=rfl
                  _=h8 i:=ks
              rw [pSc,pM,h1]
            have hst_pos:=Q2 M ka
            exact Nat.find_min ku (show j - Zz M ka+1 < r by omega) ⟨by omega,kh⟩
          apply sE;rw [(ho i hi).2.2.2.2 c r vr (vd.symm ▸ kc i hi) vs,vd,(ho i hi).2.2.1]
        have ha3:y=(Qe (Ms i) hi).σ⁻¹ (rootDart (Qe (Ms i) hi)):=by
          apply (Qe (Ms i) hi).σ.injective
          have h1:(Qe (Ms i) hi).σ ((Qe (Ms i) hi).σ⁻¹ (rootDart (Qe (Ms i) hi)))=rootDart (Qe (Ms i) hi):=by
            change (Qe (Ms i) hi).σ ((Qe (Ms i) hi).σ.symm _)=_;simp
          rw [h1,<- (hg i hi).1,<- vz,(hg i hi).2.2,eA]
        rw [if_pos ha3];change (k2.symm (hl.σ i)).1=M.σ c.1
        have h1:hl.σ i=k2 (AK.σ (k2.symm i)):=by rw [ki,eA]
        rw [h1,eS,vy]
  refine ⟨z,?_⟩;apply sgE (sE vf)
  have h1:(Qi hl e Ms).1.ml k5=q:=by
    rw [<- Quotient.out_eq q,<- Zj M]
    exact (Zh.mn G (Zi M) k5 (Nat.card_fin _)).mpr
      ⟨Φ,hΦ_root,hΦ_α,hΦ_σ⟩
  have haa:∀(vl vk:ℕ) (hm:vl=vk) (A:Zh (Qg k e))
      (hb0:Nat.card (Qg k e)=2*vl) (haz:Nat.card (Qg k e)=2*vk),
      HEq (A.ml hb0) (A.ml haz):=fun vl vk hm=>by subst hm;intros;exact HEq.rfl
  exact (haa (Qk z) n vf G (Qh k e) k5).trans (hEq h1)
private lemma Qx {α:Type*} [Finite α] (c:ENNReal) :
    (∑' _:α,c)=(Nat.card α:ENNReal)*c:=by
  have:Fintype α:=Fintype.ofFinite α
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
private lemma Qy {α:Type*} (f:Option α->ENNReal) :
    (∑' o:Option α,f o)=f none+∑' a:α,f (some a):=by
  classical
  rw [ENNReal.tsum_eq_add_tsum_ite none];congr 1
  let e:↑{o:Option α | o≠none} ≃ α:=
    { toFun:=fun ⟨o,ho⟩=>o.get (Option.isSome_iff_ne_none.mpr ho)
      invFun:=fun a=>⟨some a,Option.some_ne_none a⟩
      left_inv:=fun ⟨o,ho⟩=>by cases o with | none=>exact absurd rfl ho | some a=>rfl
      right_inv:=fun _=>rfl }
  rw [<- tsum_subtype_eq_of_support_subset (s:={o:Option α | o≠none})
    (fun o ho h=>ho (by simp [h]))]
  trans (∑' x:↑{o:Option α | o≠none},f x.1)
  . congr 1;ext ⟨o,ho⟩;exact if_neg ho
  . rw [<- Equiv.tsum_eq e.symm];rfl
private lemma Qz (m:ℕ) (f:ℕ->ENNReal) :
    (∑' e:Fin m->ℕ,∏ i:Fin m,f (e i))=(∑' r:ℕ,f r) ^ m:=by
  induction m with
  | zero=>
    rw [tsum_fintype,Fintype.sum_unique];simp
  | succ m ih=>
    let h7:(ℕ × (Fin m->ℕ)) ≃ (Fin (m+1)->ℕ):=Fin.consEquiv (fun _=>ℕ);rw [<- Equiv.tsum_eq h7];simp only [h7,Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ];rw [ENNReal.tsum_prod'];simp_rw [ENNReal.tsum_mul_left,ih];rw [ENNReal.tsum_mul_right,pSc]
private lemma X0
    (hM_sum:∀{t:ℝ},0≤ t->t < 1 / 6->Summable (fun n:ℕ=>(mapCount n:ℝ)*(t*(1 - 3*t)) ^ n))
    (hM_eq:∀{t:ℝ},0≤ t->t < 1 / 6->(∑' n:ℕ,(mapCount n:ℝ)*(t*(1 - 3*t)) ^ n)=(1 - 4*t) / (1 - 3*t) ^ 2)
    {t:ℝ} (k7:0 < t) (kc:t < 1 / 6) :
    let y:ℝ:=t*(1 - 3*t)*((1 - 4*t) / (1 - 3*t) ^ 2) ^ 2
    0 < y/\
    Summable (fun m:ℕ=>(blockCount (m+2):ℝ)*y ^ (m+1))/\
    (∑' m:ℕ,(blockCount (m+2):ℝ)*y ^ (m+1))=t*(1 - 5*t) / (1 - 4*t) ^ 2:=by
  let k2:ℝ:=t*(1 - 3*t);let hl:ℝ:=(1 - 4*t) / (1 - 3*t) ^ 2;let h8:ℝ:=k2*hl ^ 2;have hf:0 < k2:=mul_pos k7 (by linarith);have hh:0 < hl:=div_pos (by linarith) (pow_pos (by linarith) 2);have h7:0 < h8:=mul_pos hf (pow_pos hh 2);let hb:ENNReal:=ENNReal.ofReal k2;let hz:ENNReal:=∑' n:ℕ,(mapCount n:ENNReal)*hb ^ n;let ho:ENNReal:=hb*hz ^ 2
  have hi:hz=ENNReal.ofReal hl:=by
    have k8:=hM_sum (le_of_lt k7) kc;have heq:=hM_eq (le_of_lt k7) kc
    have k3:∀n:ℕ,(mapCount n:ENNReal)*hb ^ n=ENNReal.ofReal ((mapCount n:ℝ)*k2 ^ n):=fun n=>by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,ENNReal.ofReal_pow (le_of_lt hf)]
    simp_rw [hz,k3];rw [<- ENNReal.ofReal_tsum_of_nonneg (fun n=>mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hf) n)) k8,heq]
  have hc:ho=ENNReal.ofReal h8:=by
    dsimp only [ho,h8,hb];rw [hi,<- ENNReal.ofReal_pow (le_of_lt hh),<- ENNReal.ofReal_mul (le_of_lt hf)]
  have h9:hz=1+∑' k:{k:ℕ // 1≤ k},(blockCount k.1:ENNReal)*ho ^ k.1:=by
    let kg:Qj ≃ (Σ n:{n:ℕ // 1≤ n},RM n.1):=Equiv.ofBijective Qm ⟨Qq,Qw⟩
    have kb:(∑' p:(Σ n:{n:ℕ // 1≤ n},RM n.1),hb ^ p.1.1)=
        ∑' n:{n:ℕ // 1≤ n},(mapCount n.1:ENNReal)*hb ^ n.1:=by
      rw [ENNReal.tsum_sigma'];congr 1;ext ⟨n,hn⟩
      have:=Qa n
      dsimp only;rw [Qx]
      have hm:Nat.card (RM n)=mapCount n:=by unfold mapCount;rw [if_neg (by omega)]
      rw [hm]
    have ka:(∑' z:Qj,hb ^ Qk z)=
        ∑' k:{k:ℕ // 1≤ k},(blockCount k.1:ENNReal)*ho ^ k.1:=by
      unfold Qj;rw [ENNReal.tsum_sigma'];congr 1;ext ⟨k,hk⟩;rw [ENNReal.tsum_sigma'];have hK_fin:Finite {x:RM k // IBQ x}:=have:=Qa k;Subtype.finite
      have k0:∀K:{x:RM k // IBQ x},
          (∑' p:(Σ e:Fin (2*k)->ℕ,∀i:Fin (2*k),Qb (e i)),
            hb ^ Qk ⟨⟨k,hk⟩,K,p.1,p.2⟩)=hb ^ k*hz ^ (2*k):=fun K=>by
        rw [ENNReal.tsum_sigma']
        have k4:∀e:Fin (2*k)->ℕ,(∑' _:(∀i:Fin (2*k),Qb (e i)),hb ^ (k+∑ i:Fin (2*k),e i))=
            hb ^ k*∏ i:Fin (2*k),((mapCount (e i):ENNReal)*hb ^ (e i)):=fun e=>by
          have:∀i:Fin (2*k),Finite (Qb (e i)):=fun i=>Qc (e i)
          have:Finite (∀i:Fin (2*k),Qb (e i)):=Pi.finite
          rw [Qx,pow_add,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
          have hu:Nat.card (∀i:Fin (2*k),Qb (e i))=∏ i:Fin (2*k),mapCount (e i):=by
            have:∀i,Fintype (Qb (e i)):=fun i=>Fintype.ofFinite _
            rw [Nat.card_eq_fintype_card,Fintype.card_pi];apply Finset.prod_congr rfl;intro i _;rw [<- Nat.card_eq_fintype_card,Qd]
          rw [hu,Nat.cast_prod];ring
        calc (∑' e:Fin (2*k)->ℕ,∑' _:(∀i:Fin (2*k),Qb (e i)),hb ^ (k+∑ i:Fin (2*k),e i))
            =∑' e:Fin (2*k)->ℕ,hb ^ k*∏ i:Fin (2*k),((mapCount (e i):ENNReal)*hb ^ (e i)):=by
                congr 1;ext e;exact k4 e
          _=hb ^ k*hz ^ (2*k):=by
                rw [ENNReal.tsum_mul_left,Qz (2*k) (fun r=>(mapCount r:ENNReal)*hb ^ r)]
      simp_rw [k0,Qx];unfold blockCount;dsimp only [ho];rw [mul_pow,<- pow_mul]
    have ht:(∑' z:Qj,hb ^ Qk z)=
        ∑' p:(Σ n:{n:ℕ // 1≤ n},RM n.1),hb ^ p.1.1:=by
      have h1:=Equiv.tsum_eq kg (fun p:(Σ n:{n:ℕ // 1≤ n},RM n.1)=>hb ^ p.1.1);exact h1
    have hq:hz=1+∑' n:{n:ℕ // 1≤ n},(mapCount n.1:ENNReal)*hb ^ n.1:=by
      dsimp only [hz]
      let eN:Option {n:ℕ // 1≤ n} ≃ ℕ:=
        { toFun:=fun o=>match o with | none=>0 | some ⟨n,_⟩=>n
          invFun:=fun n=>if h:1≤ n then some ⟨n,h⟩ else none
          left_inv:=fun o=>by cases o with | none=>simp | some a=>simp [a.2]
          right_inv:=fun n=>by dsimp only;split_ifs with h;rfl;dsimp only;omega }
      rw [<- Equiv.tsum_eq eN,Qy];simp [eN,mapCount]
    rw [hq,<- kb,<- ht,ka]
  have hr:(∑' k:{k:ℕ // 1≤ k},(blockCount k.1:ENNReal)*ho ^ k.1)=
      2*ho+∑' m:ℕ,(blockCount (m+2):ENNReal)*ho ^ (m+2):=by
    let eK:Option ℕ ≃ {k:ℕ // 1≤ k}:=
      { toFun:=fun o=>match o with | none=>⟨1,le_rfl⟩ | some m=>⟨m+2,by omega⟩
        invFun:=fun ⟨k,hk⟩=>if k=1 then none else some (k - 2)
        left_inv:=fun o=>by cases o with | none=>simp | some m=>simp
        right_inv:=fun ⟨k,hk⟩=>by
          dsimp only;split_ifs with h
          . exact sE h.symm
          . exact sE (by dsimp only;omega) }
    rw [<- Equiv.tsum_eq eK,Qy];simp only [eK,Equiv.coe_fn_mk,pow_one,Zk];norm_num
  rw [hr] at h9
  have ha:(∑' m:ℕ,(blockCount (m+2):ENNReal)*ho ^ (m+2))≠⊤:=by
    intro htop;rw [htop,add_top,add_top,hi] at h9;exact ENNReal.ofReal_ne_top h9
  have hj:∀m:ℕ,(blockCount (m+2):ENNReal)*ho ^ (m+2)=
      ENNReal.ofReal ((blockCount (m+2):ℝ)*h8 ^ (m+2)):=fun m=>by
    rw [hc,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,ENNReal.ofReal_pow (le_of_lt h7)]
  have hg:Summable (fun m:ℕ=>(blockCount (m+2):ℝ)*h8 ^ (m+2)):=by
    have h1:=ENNReal.summable_toReal ha;refine h1.congr fun m=>?_;rw [hj,ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt h7) _))]
  have hy:Summable (fun m:ℕ=>(blockCount (m+2):ℝ)*h8 ^ (m+1)):=by
    have h:=hg.mul_right h8⁻¹;refine h.congr fun m=>?_;rw [pow_succ,mul_assoc,mul_assoc,mul_inv_cancel₀ (ne_of_gt h7),mul_one]
  have heq_y2:hl=1+2*h8+∑' m:ℕ,(blockCount (m+2):ℝ)*h8 ^ (m+2):=by
    have h2:(∑' m:ℕ,(blockCount (m+2):ENNReal)*ho ^ (m+2)).toReal=
        ∑' m:ℕ,(blockCount (m+2):ℝ)*h8 ^ (m+2):=by
      simp_rw [hj];rw [<- ENNReal.ofReal_tsum_of_nonneg (fun m=>mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt h7) _)) hg,ENNReal.toReal_ofReal (tsum_nonneg fun m=>mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt h7) _))]
    have h1:=cA ENNReal.toReal h9;rw [hi,ENNReal.toReal_ofReal (le_of_lt hh),ENNReal.toReal_add (by simp) (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) (hc ▸ ENNReal.ofReal_ne_top),ha⟩),ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (hc ▸ ENNReal.ofReal_ne_top)) ha,ENNReal.toReal_one,ENNReal.toReal_mul,h2,hc,ENNReal.toReal_ofReal (le_of_lt h7)] at h1;simp only [ENNReal.toReal_ofNat] at h1;linarith
  have k1:(∑' m:ℕ,(blockCount (m+2):ℝ)*h8 ^ (m+1))=t*(1 - 5*t) / (1 - 4*t) ^ 2:=by
    have hmul:(∑' m:ℕ,(blockCount (m+2):ℝ)*h8 ^ (m+1))*h8=
        ∑' m:ℕ,(blockCount (m+2):ℝ)*h8 ^ (m+2):=by
      rw [<- tsum_mul_right];congr 1;ext m;rw [pow_succ];ring
    have k5:h8≠0:=ne_of_gt h7
    have hs:1 - 3*t≠0:=by linarith
    have k6:1 - 4*t≠0:=by linarith
    have h1:(∑' m:ℕ,(blockCount (m+2):ℝ)*h8 ^ (m+1))*h8=hl - 1 - 2*h8:=by linarith
    rw [eq_div_iff (pow_ne_zero 2 k6)];have h2:(∑' m:ℕ,(blockCount (m+2):ℝ)*h8 ^ (m+1))*h8*(1 - 4*t) ^ 2=(hl - 1 - 2*h8)*(1 - 4*t) ^ 2:=cA (·*(1 - 4*t) ^ 2) h1
    have k9:(hl - 1 - 2*h8)*(1 - 4*t) ^ 2=t*(1 - 5*t)*h8:=by
      have kf:(1 - 3*t) ^ 2≠0:=pow_ne_zero 2 hs;have ke:(1 - 3*t) ^ 3≠0:=pow_ne_zero 3 hs;have hx:hl*(1 - 3*t) ^ 2=1 - 4*t:=div_mul_cancel₀ _ kf
      have hp:h8*(1 - 3*t) ^ 3=t*(1 - 4*t) ^ 2:=by
        have h1:h8*((1 - 3*t) ^ 2) ^ 2=t*(1 - 3*t)*(1 - 4*t) ^ 2:=by
          dsimp only [h8,k2];rw [mul_assoc,<- mul_pow,hx]
        exact mul_right_cancel₀ hs (by nlinarith [h1])
      exact mul_right_cancel₀ ke (by
        have kd:hl*(1 - 3*t) ^ 3=(1 - 4*t)*(1 - 3*t):=by
          calc hl*(1 - 3*t) ^ 3=(hl*(1 - 3*t) ^ 2)*(1 - 3*t):=by ring
            _=(1 - 4*t)*(1 - 3*t):=by rw [hx]
        calc ((hl - 1 - 2*h8)*(1 - 4*t) ^ 2)*(1 - 3*t) ^ 3
            =(hl*(1 - 3*t) ^ 3 - (1 - 3*t) ^ 3 - 2*(h8*(1 - 3*t) ^ 3))*(1 - 4*t) ^ 2:=by ring
          _=((1 - 4*t)*(1 - 3*t) - (1 - 3*t) ^ 3 - 2*(t*(1 - 4*t) ^ 2))*(1 - 4*t) ^ 2:=by rw [kd,hp]
          _=t*(1 - 5*t)*(t*(1 - 4*t) ^ 2):=by ring
          _=(t*(1 - 5*t)*h8)*(1 - 3*t) ^ 3:=by rw [<- hp];ring)
    rw [k9] at h2;exact mul_right_cancel₀ k5 (by linarith)
  exact ⟨h7,hy,k1⟩
private lemma X1 {k:ℕ} (K:LM k) (hK:I3C K)
    (a b c:Vertex K):∃w:Vertex K,w≠a/\w≠b/\w≠c:=by
  classical
  have:Fintype (Vertex K):=Fintype.ofFinite _
  have hcard:4≤ Fintype.card (Vertex K):=by rw [<- Nat.card_eq_fintype_card];exact hK.1
  have hsub:({a,b,c}:Finset (Vertex K)).card≤ 3:=by
    calc ({a,b,c}:Finset (Vertex K)).card≤ ({b,c}:Finset (Vertex K)).card+1:=Finset.card_insert_le _ _
      _≤ ({c}:Finset (Vertex K)).card+1+1:=by linarith [Finset.card_insert_le b {c}]
      _=3:=by simp
  have hne:(univ \ ({a,b,c}:Finset (Vertex K))).Nonempty:=by
    rw [Finset.nonempty_iff_ne_empty];intro hemp;have h1:univ ⊆ ({a,b,c}:Finset (Vertex K)):=Finset.sdiff_eq_empty_iff_subset.mp hemp;have h2:=Finset.card_le_card h1;rw [Finset.card_univ] at h2;omega
  obtain ⟨w,hw⟩:=hne;simp only [Finset.mem_sdiff,Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_and,not_or] at hw;exact ⟨w,hw.1,hw.2.1,hw.2.2⟩
private lemma threeConn_σ_ne_self {k:ℕ} (K:LM k) (hK:I3C K) (d:Fin (2*k)) :
    K.σ d≠d:=by
  intro hfix;let v:=vertexOf K d;let u:=vertexOf K (K.α d);obtain ⟨w,hwv,hwu,_⟩:=X1 K hK v u u;obtain ⟨p⟩:=(hK.2.2.2 u u).preconnected ⟨v,hK.2.1 d,hK.2.1 d⟩ ⟨w,hwu,hwu⟩
  cases p with
  | nil=>exact hwv rfl
  | @cons _ b _ hab _=>
    obtain ⟨hne,d',hd1,hd2⟩:=hab
    have h7:d'=d:=by
      obtain ⟨z,hz⟩:=qE (hd1:vertexOf K d'=v)
      have h8:∀z:ℤ,(K.σ ^ z) d=d:=fun z=>by
        simpa using (Q7 (fun _:Unit=>d) (1:Pm Unit) K.σ (fun _=>hfix.symm) z ()).symm
      have h1:=cA (K.σ ^ (-z)) hz;rw [<- pM,<- zpow_add,neg_add_cancel,zpow_zero,Equiv.Perm.one_apply,h8 (-z)] at h1;exact h1
    subst h7;exact b.2.1 hd2.symm
private lemma X2 {k:ℕ} (K:LM k) (hK:I3C K)
    (b h8 h7:Vertex K) {x y:Vertex K} (hx:x≠b) (hy:y≠b) :
    ∃p:(underlyingGraph K).Walk x y,(∀w ∈ p.support,w≠b)/\
      ∀e ∈ p.edges,e≠s(h8,h7):=by
  have ha:h8≠b->h7≠b->∃q:(underlyingGraph K).Walk h8 h7,
      (∀w ∈ q.support,w≠b)/\∀e ∈ q.edges,e≠s(h8,h7):=fun hu1 hv1=>by
    obtain ⟨w,hwb,hwu,hwv⟩:=X1 K hK b h8 h7
    have hh:∀(hg hf:Vertex K) {a c:{v:Vertex K // v≠hg/\v≠hf}},((underlyingGraph K).induce {v | v≠hg/\v≠hf}).Walk a c->
        ∃q:(underlyingGraph K).Walk a.1 c.1,∀v ∈ q.support,v≠hg/\v≠hf:=by
      intro hg hf a c p;induction p with
      | @nil v=>exact ⟨Walk.nil,fun t ht=>by
          rw [Walk.support_nil,List.mem_singleton] at ht;rw [ht];exact v.2⟩
      | @cons h7 v₂ _ hab _ ih=>
        obtain ⟨q,hq⟩:=ih;refine ⟨Walk.cons hab q,fun t ht=>?_⟩
        cases ht with
        | head=>exact h7.2
        | tail _ ht=>exact hq t ht
    by_cases huv:h8=h7
    . subst huv;exact ⟨Walk.nil,fun t ht=>by
        rw [Walk.support_nil,List.mem_singleton] at ht;rw [ht];exact hu1,fun e he=>by simp at he⟩
    . obtain ⟨p1⟩:=(hK.2.2.2 b h7).preconnected ⟨h8,hu1,huv⟩ ⟨w,hwb,hwv⟩;obtain ⟨p2⟩:=(hK.2.2.2 b h8).preconnected ⟨w,hwb,hwu⟩ ⟨h7,hv1,Ne.symm huv⟩;obtain ⟨q1,hq1⟩:=hh b h7 p1;obtain ⟨q2,hq2⟩:=hh b h8 p2;refine ⟨q1.append q2,fun t ht=>?_,fun e he=>?_⟩
      . rw [Walk.support_append,List.mem_append] at ht;rcases ht with ht | ht
        . exact (hq1 t ht).1
        . exact (hq2 t (List.mem_of_mem_tail ht)).1
      . rw [Walk.edges_append,List.mem_append] at he;rcases he with he | he
        . intro heq;rw [heq] at he;exact (hq1 h7 (Walk.snd_mem_support_of_mem_edges _ he)).2 rfl
        . intro heq;rw [heq] at he;exact (hq2 h8 (Walk.fst_mem_support_of_mem_edges _ he)).2 rfl
  obtain ⟨p0⟩:=(hK.2.2.2 b b).preconnected ⟨x,hx,hx⟩ ⟨y,hy,hy⟩
  have hc:∀{a c:{v:Vertex K // v≠b/\v≠b}},((underlyingGraph K).induce {v | v≠b/\v≠b}).Walk a c->
      ∃p:(underlyingGraph K).Walk a.1 c.1,(∀w ∈ p.support,w≠b)/\∀e ∈ p.edges,e≠s(h8,h7):=by
    intro a c p;induction p with
    | @nil v=>exact ⟨Walk.nil,fun t ht=>by
        rw [Walk.support_nil,List.mem_singleton] at ht;rw [ht];exact v.2.1,fun e he=>by simp at he⟩
    | @cons h9 hb v₃' hab _ ih=>
      obtain ⟨q,hq_b,hq_e⟩:=ih
      by_cases hi:s(h9.1,hb.1)=s(h8,h7)
      . have hj:=Sym2.eq_iff.mp hi;rcases hj with ⟨h1,h2⟩ | ⟨h1,h2⟩
        . obtain ⟨d,hd_b,hd_e⟩:=ha (h1 ▸ h9.2.1) (h2 ▸ hb.2.1);refine ⟨(d.copy h1.symm h2.symm).append q,fun t ht=>?_,fun e he=>?_⟩
          . rw [Walk.support_append,List.mem_append] at ht;rcases ht with ht | ht
            . rw [Walk.support_copy] at ht;exact hd_b t ht
            . exact hq_b t (List.mem_of_mem_tail ht)
          . rw [Walk.edges_append,List.mem_append] at he;rcases he with he | he
            . rw [Walk.edges_copy] at he;exact hd_e e he
            . exact hq_e e he
        . obtain ⟨d,hd_b,hd_e⟩:=ha (h2 ▸ hb.2.1) (h1 ▸ h9.2.1);refine ⟨(d.reverse.copy h1.symm h2.symm).append q,fun t ht=>?_,fun e he=>?_⟩
          . rw [Walk.support_append,List.mem_append] at ht;rcases ht with ht | ht
            . rw [Walk.support_copy,Walk.support_reverse,List.mem_reverse] at ht;exact hd_b t ht
            . exact hq_b t (List.mem_of_mem_tail ht)
          . rw [Walk.edges_append,List.mem_append] at he;rcases he with he | he
            . rw [Walk.edges_copy,Walk.edges_reverse,List.mem_reverse] at he;exact hd_e e he
            . exact hq_e e he
      . refine ⟨Walk.cons hab q,fun t ht=>?_,fun e he=>?_⟩
        . cases ht with
          | head=>exact h9.2.1
          | tail _ ht=>exact hq_b t ht
        . cases he with
          | head=>exact hi
          | tail _ he=>exact hq_e e he
  exact hc p0
private lemma X3 {k:ℕ} (K:LM k) (hK:I3C K)
    (hl hi hj hh x y:Vertex K) :
    ∃p:(underlyingGraph K).Walk x y,∀e ∈ p.edges,e≠s(hl,hi)/\e≠s(hj,hh):=by
  have hf:∀(h7 h8 h9 hc:Vertex K),
      ∃q:(underlyingGraph K).Walk h7 h8,∀e ∈ q.edges,e≠s(h7,h8)/\e≠s(h9,hc):=fun h7 h8 h9 hc=>by
    by_cases hg:s(h7,h8)=s(h9,hc)
    . obtain ⟨b,hb1,hb2,_⟩:=X1 K hK h7 h8 h7;obtain ⟨q,_,hqe⟩:=X2 K hK b h7 h8 (Ne.symm hb1) (Ne.symm hb2);exact ⟨q,fun e he=>⟨hqe e he,hg ▸ hqe e he⟩⟩
    . by_cases ho:h9=hc
      . obtain ⟨b,hb1,hb2,_⟩:=X1 K hK h7 h8 h7;obtain ⟨q,_,hqe⟩:=X2 K hK b h7 h8 (Ne.symm hb1) (Ne.symm hb2);refine ⟨q,fun e he=>⟨hqe e he,fun he2=>?_⟩⟩;subst ho;rw [he2] at he;exact (underlyingGraph K).loopless.irrefl h9 (Walk.adj_of_mem_edges _ he)
      . have hp:∃b,(b=h9\/b=hc)/\b≠h7/\b≠h8:=by
          by_cases ha:h9≠h7/\h9≠h8
          . exact ⟨h9,Or.inl rfl,ha.1,ha.2⟩
          . by_cases hb:hc≠h7/\hc≠h8
            . exact ⟨hc,Or.inr rfl,hb.1,hb.2⟩
            . exfalso
              by_cases h1:h9=h7 <;> by_cases h2:hc=h8
              . exact hg (by rw [h1,h2])
              . have h3:hc=h7:=by by_contra hn;exact hb ⟨hn,h2⟩
                exact ho (h1.trans h3.symm)
              . have h3:h9=h8:=by by_contra hn;exact ha ⟨h1,hn⟩
                exact ho (h3.trans h2.symm)
              . have h3:h9=h8:=by by_contra hn;exact ha ⟨h1,hn⟩
                have h4:hc=h7:=by by_contra hn;exact hb ⟨hn,h2⟩
                exact hg (by rw [h3,h4,Sym2.eq_swap])
        obtain ⟨b,hb_or,hba,hbb⟩:=hp;obtain ⟨q,hqb,hqe⟩:=X2 K hK b h7 h8 (Ne.symm hba) (Ne.symm hbb);refine ⟨q,fun e he=>⟨hqe e he,fun he2=>?_⟩⟩;rw [he2] at he;rcases hb_or with hba2 | hbb2
        . exact hqb h9 (Walk.fst_mem_support_of_mem_edges _ he) hba2.symm
        . exact hqb hc (Walk.snd_mem_support_of_mem_edges _ he) hbb2.symm
  obtain ⟨p0⟩:=(Zl K).preconnected x y
  induction p0 with
  | nil=>exact ⟨Walk.nil,fun e he=>by simp at he⟩
  | @cons a b c hab _ ih=>
    obtain ⟨q,hq⟩:=ih
    by_cases h1:s(a,b)=s(hl,hi)
    . obtain ⟨d,hd⟩:=hf a b hj hh;refine ⟨d.append q,fun e he=>?_⟩;rw [Walk.edges_append,List.mem_append] at he;rcases he with he | he
      . exact ⟨h1 ▸ (hd e he).1,(hd e he).2⟩
      . exact hq e he
    . by_cases h2:s(a,b)=s(hj,hh)
      . obtain ⟨d,hd⟩:=hf a b hl hi;refine ⟨d.append q,fun e he=>?_⟩;rw [Walk.edges_append,List.mem_append] at he;rcases he with he | he
        . exact ⟨(hd e he).2,h2 ▸ (hd e he).1⟩
        . exact hq e he
      . refine ⟨Walk.cons hab q,fun e he=>?_⟩
        cases he with
        | head=>exact ⟨h1,h2⟩
        | tail _ he=>exact hq e he
private lemma X4 {m:ℕ} (H:LM m) (hH:I2C H) :
    let hf:=vertexOf H (rootDart H);let h9:=vertexOf H (H.α (rootDart H))
    (∀w:Vertex H,w≠h9->∃p:(underlyingGraph H).Walk w hf,∀x ∈ p.support,x≠h9)/\
    (∀w:Vertex H,w≠hf->∃p:(underlyingGraph H).Walk w h9,∀x ∈ p.support,x≠hf)/\
    (∃d:Fin (2*m),d≠rootDart H/\d≠H.α (rootDart H)/\vertexOf H d=hf)/\
    (∃d:Fin (2*m),d≠rootDart H/\d≠H.α (rootDart H)/\vertexOf H d=h9)/\
    (∀x y:Fin (2*m),x≠rootDart H->x≠H.α (rootDart H)->y≠rootDart H->y≠H.α (rootDart H)->
      RT (fun a b=>a≠rootDart H/\a≠H.α (rootDart H)/\
        b≠rootDart H/\b≠H.α (rootDart H)/\(b=H.α a\/vertexOf H a=vertexOf H b)) x y):=by
  classical
  let hf:=vertexOf H (rootDart H);let h9:=vertexOf H (H.α (rootDart H));have huv:hf≠h9:=hH.2.1 (rootDart H)
  have hr:∀(c:Vertex H) {a b:{v:Vertex H // v≠c}},((underlyingGraph H).induce {v | v≠c}).Walk a b->
      ∃p:(underlyingGraph H).Walk a.1 b.1,∀x ∈ p.support,x≠c:=by
    intro c a b p;induction p with
    | @nil v=>exact ⟨Walk.nil,fun t ht=>by
        rw [Walk.support_nil,List.mem_singleton] at ht;rw [ht];exact v.2⟩
    | @cons k1 v₂ _ hab _ ih=>
      obtain ⟨q,hq⟩:=ih;refine ⟨Walk.cons hab q,fun t ht=>?_⟩
      cases ht with
      | head=>exact k1.2
      | tail _ ht=>exact hq t ht
  have hu:∀w:Vertex H,w≠h9->∃p:(underlyingGraph H).Walk w hf,∀x ∈ p.support,x≠h9:=fun w hw=>by
    obtain ⟨p⟩:=(hH.2.2 h9).preconnected ⟨w,hw⟩ ⟨hf,huv⟩;exact hr h9 p
  have k0:∀w:Vertex H,w≠hf->∃p:(underlyingGraph H).Walk w h9,∀x ∈ p.support,x≠hf:=fun w hw=>by
    obtain ⟨p⟩:=(hH.2.2 hf).preconnected ⟨w,hw⟩ ⟨h9,Ne.symm huv⟩;exact hr hf p
  let hc:Fin (2*m)->Fin (2*m)->Prop:=fun a b=>
    a≠rootDart H/\a≠H.α (rootDart H)/\b≠rootDart H/\b≠H.α (rootDart H)/\(b=H.α a\/vertexOf H a=vertexOf H b)
  have hg:∀a b,RT hc a b->RT hc b a:=fun a b h=>by
    induction h with
    | refl=>exact rR
    | tail _ hs ih=>
      refine rT (rS ?_) ih;refine ⟨hs.2.2.1,hs.2.2.2.1,hs.1,hs.2.1,?_⟩;rcases hs.2.2.2.2 with rfl | heq
      . exact Or.inl (H.α_invol _).symm
      . exact Or.inr heq.symm
  have hj:∃(du dv:Fin (2*m)),du≠rootDart H/\du≠H.α (rootDart H)/\vertexOf H du=hf/\dv≠rootDart H/\dv≠H.α (rootDart H)/\vertexOf H dv=h9/\
      RT hc du dv:=by
    by_cases hh:∃w:Vertex H,w≠hf/\w≠h9
    . obtain ⟨w,hwu,hwv⟩:=hh;obtain ⟨pu,hpu⟩:=hu w hwv;obtain ⟨pv,hpv⟩:=k0 w hwu
      have hi:∀{a b:Vertex H} (p:(underlyingGraph H).Walk a b),(∀x ∈ p.support,x≠hf)\/(∀x ∈ p.support,x≠h9)->a≠b->
          ∃da db:Fin (2*m),da≠rootDart H/\da≠H.α (rootDart H)/\vertexOf H da=a/\db≠rootDart H/\db≠H.α (rootDart H)/\vertexOf H db=b/\
            RT hc da db:=by
        intro a b p;induction p with
        | nil=>intro _ hne;exact absurd rfl hne
        | @cons a b c hab p' ih=>
          intro hav _;have hp:a ∈ (Walk.cons hab p').support:=List.mem_cons_self;have ho:b ∈ (Walk.cons hab p').support:=mC a (Walk.start_mem_support p')
          have hy:(∀x ∈ p'.support,x≠hf)\/(∀x ∈ p'.support,x≠h9):=by
            rcases hav with h | h
            . exact Or.inl (fun x hx=>h x (mC a hx))
            . exact Or.inr (fun x hx=>h x (mC a hx))
          obtain ⟨hne_ab,d,hd1,hd2⟩:=hab
          have h8:d≠rootDart H/\d≠H.α (rootDart H):=by
            rcases hav with hav | hav
            . have ha:=hav a hp;have hb:=hav b ho;exact ⟨fun h=>ha (hd1.symm.trans (h ▸ rfl)),fun h=>hb (hd2.symm.trans (by rw [h,H.α_invol]))⟩
            . have ha:=hav a hp;have hb:=hav b ho;exact ⟨fun h=>hb (hd2.symm.trans (h ▸ rfl)),fun h=>ha (hd1.symm.trans (h ▸ rfl))⟩
          have h7:H.α d≠rootDart H/\H.α d≠H.α (rootDart H):=⟨fun h=>h8.2 (by rw [<- H.α_invol d,h]),fun h=>h8.1 (H.α.injective h)⟩
          by_cases k6:b=c
          . subst k6;exact ⟨d,H.α d,h8.1,h8.2,hd1,h7.1,h7.2,hd2,rS ⟨h8.1,h8.2,h7.1,h7.2,Or.inl rfl⟩⟩
          . obtain ⟨db,dc,hdb1,hdb2,hdbv,hdc1,hdc2,hdcv,hreach⟩:=ih hy k6;refine ⟨d,dc,h8.1,h8.2,hd1,hdc1,hdc2,hdcv,?_⟩;have h1:RT hc d (H.α d):=rS ⟨h8.1,h8.2,h7.1,h7.2,Or.inl rfl⟩;have h2:RT hc (H.α d) db:=rS ⟨h7.1,h7.2,hdb1,hdb2,Or.inr (hd2.trans hdbv.symm)⟩;exact rT (rT h1 h2) hreach
      obtain ⟨dw1,du,hdw1a,hdw1b,hdw1v,hdua,hdub,hduv,hr1⟩:=hi pu (Or.inr hpu) hwu;obtain ⟨dw2,dv,hdw2a,hdw2b,hdw2v,hdva,hdvb,hdvv,hr2⟩:=hi pv (Or.inl hpv) hwv;have k2:RT hc dw1 dw2:=rS ⟨hdw1a,hdw1b,hdw2a,hdw2b,Or.inr (hdw1v.trans hdw2v.symm)⟩;exact ⟨du,dv,hdua,hdub,hduv,hdva,hdvb,hdvv,rT (hg _ _ hr1) (rT k2 hr2)⟩
    ·
      push Not at hh;have hm2:2≤ m:=hH.1
      have hcard_fin:4≤ Fintype.card (Fin (2*m)):=by rw [Fintype.card_fin];omega
      have hne:(univ \ ({rootDart H,H.α (rootDart H)}:Finset (Fin (2*m)))).Nonempty:=by
        rw [Finset.nonempty_iff_ne_empty];intro hemp;have h1:=Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp);rw [Finset.card_univ] at h1;have h2:({rootDart H,H.α (rootDart H)}:Finset (Fin (2*m))).card≤ 2:=(Finset.card_insert_le _ _).trans (by simp);omega
      obtain ⟨d,hd⟩:=hne;simp only [Finset.mem_sdiff,Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_and,not_or] at hd;have h7:H.α d≠rootDart H/\H.α d≠H.α (rootDart H):=⟨fun h=>hd.2 (by rw [<- H.α_invol d,h]),fun h=>hd.1 (H.α.injective h)⟩
      have k8:vertexOf H d=hf\/vertexOf H d=h9:=by
        by_cases h1:vertexOf H d=hf;exact Or.inl h1;exact Or.inr (hh _ h1)
      have hz:vertexOf H (H.α d)=hf\/vertexOf H (H.α d)=h9:=by
        by_cases h1:vertexOf H (H.α d)=hf;exact Or.inl h1;exact Or.inr (hh _ h1)
      rcases k8 with h1 | h1 <;> rcases hz with h2 | h2
      . exact absurd (h1.trans h2.symm) (hH.2.1 d)
      . exact ⟨d,H.α d,hd.1,hd.2,h1,h7.1,h7.2,h2,rS ⟨hd.1,hd.2,h7.1,h7.2,Or.inl rfl⟩⟩
      . exact ⟨H.α d,d,h7.1,h7.2,h2,hd.1,hd.2,h1,rS ⟨h7.1,h7.2,hd.1,hd.2,Or.inl (H.α_invol d).symm⟩⟩
      . exact absurd (h1.trans h2.symm) (hH.2.1 d)
  obtain ⟨du,dv,hdua,hdub,hduv,hdva,hdvb,hdvv,hr_udv⟩:=hj
  have hl:∀x:Fin (2*m),x≠rootDart H->x≠H.α (rootDart H)->RT hc x du:=fun x hx1 hx2=>by
    by_cases k7:vertexOf H x=hf
    . exact rS ⟨hx1,hx2,hdua,hdub,Or.inr (k7.trans hduv.symm)⟩
    . by_cases k5:vertexOf H x=h9
      . exact rT
          (rS ⟨hx1,hx2,hdva,hdvb,Or.inr (k5.trans hdvv.symm)⟩)
          (hg _ _ hr_udv)
      . obtain ⟨pu,hpu⟩:=hu (vertexOf H x) k5
        have hn:∀{a b:Vertex H} (p:(underlyingGraph H).Walk a b),(∀t ∈ p.support,t≠h9)->
            ∀(da db:Fin (2*m)),da≠rootDart H->da≠H.α (rootDart H)->vertexOf H da=a->db≠rootDart H->db≠H.α (rootDart H)->vertexOf H db=b->
              RT hc da db:=by
          intro a b p;induction p with
          | nil=>intro _ da db h1 h2 ha h3 h4 hb;exact rS ⟨h1,h2,h3,h4,Or.inr (ha.trans hb.symm)⟩
          | @cons a b c hab p' ih=>
            intro hav da dc hda1 hda2 hda hdc1 hdc2 hdc;have k4:a≠h9:=hav a List.mem_cons_self;have k3:b≠h9:=hav b (mC a (Walk.start_mem_support p'));have hy:∀t ∈ p'.support,t≠h9:=fun t ht=>hav t (mC a ht);obtain ⟨_,d,hd1,hd2⟩:=hab;have h8:d≠rootDart H/\d≠H.α (rootDart H):=⟨fun h=>k3 (hd2.symm.trans (h ▸ rfl)),fun h=>k4 (hd1.symm.trans (h ▸ rfl))⟩;have h7:H.α d≠rootDart H/\H.α d≠H.α (rootDart H):=⟨fun h=>h8.2 (by rw [<- H.α_invol d,h]),fun h=>h8.1 (H.α.injective h)⟩
            have h1:RT hc da d:=rS ⟨hda1,hda2,h8.1,h8.2,Or.inr (hda.trans hd1.symm)⟩;have h2:RT hc d (H.α d):=rS ⟨h8.1,h8.2,h7.1,h7.2,Or.inl rfl⟩
            exact rT (rT h1 h2)
              (ih hy (H.α d) dc h7.1 h7.2 hd2 hdc1 hdc2 hdc)
        exact hn pu hpu x du hx1 hx2 rfl hdua hdub hduv
  exact ⟨hu,k0,⟨du,hdua,hdub,hduv⟩,⟨dv,hdva,hdvb,hdvv⟩,fun x y hx1 hx2 hy1 hy2=>rT (hl x hx1 hx2) (hg _ _ (hl y hy1 hy2))⟩
private abbrev X5 {k:ℕ} (K:LM k):={d:Fin (2*k) // d≠rootDart K/\d≠K.α (rootDart K)/\d < K.α d}
private lemma X6 {k:ℕ} (K:LM k) :
    Fintype.card (X5 K)=k - 1:=by
  classical
  let S:Finset (Fin (2*k)):=Finset.univ.filter (fun d=>d < K.α d)
  have hS:2*S.card=2*k:=by
    have hb:Disjoint S (S.image K.α):=by
      rw [Finset.disjoint_left];intro x hx1 hx2;rw [Finset.mem_image] at hx2;obtain ⟨y,hy,rfl⟩:=hx2;rw [Finset.mem_filter] at hx1 hy;rw [K.α_invol] at hx1;exact lt_asymm hy.2 hx1.2
    have ha:S ∪ S.image K.α=univ:=by
      ext x;simp only [S,Finset.mem_union,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,iff_true];rcases lt_trichotomy x (K.α x) with h | h | h
      . exact Or.inl h
      . exact absurd h.symm (K.α_fpfree x)
      . exact Or.inr ⟨K.α x,by rwa [K.α_invol],K.α_invol x⟩
    have h1:=cA Finset.card ha;rw [Finset.card_union_of_disjoint hb,Finset.card_image_of_injective _ K.α.injective,Finset.card_univ,Fintype.card_fin] at h1;omega
  have h7:rootDart K < K.α (rootDart K):=by
    have hne:rootDart K≠K.α (rootDart K):=(K.α_fpfree _).symm;have h0:(rootDart K).val=0:=rfl;exact Fin.lt_def.mpr (by have:(K.α (rootDart K)).val≠0:=fun h=>hne (Fin.ext (h0.trans h.symm));omega)
  have h8:rootDart K ∈ S:=by simp [S,h7]
  have h9:(Finset.univ.filter (fun d:Fin (2*k)=>d≠rootDart K/\d≠K.α (rootDart K)/\d < K.α d))=
      S.erase (rootDart K):=by
    ext d;simp only [S,Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,true_and];constructor
    . rintro ⟨h1,_,h3⟩;exact ⟨h1,h3⟩
    . rintro ⟨h1,h3⟩;refine ⟨h1,fun h2=>?_,h3⟩;rw [h2,K.α_invol] at h3;exact lt_asymm h7 h3
  rw [Fintype.card_subtype,h9,Finset.card_erase_of_mem h8];omega
private noncomputable def X7 {k:ℕ} (K:LM k):Fin (k - 1) ≃ X5 K:=(Fintype.equivFinOfCardEq (X6 K)).symm
private abbrev X8 (k:ℕ) (e:Fin (k - 1)->ℕ):=Fin (2*k) ⊕ Σ i:Fin (k - 1),Fin (2*(e i+2))
private def X9 {k:ℕ} (K:LM k) (e:Fin (k - 1)->ℕ)
    (Hs:∀i:Fin (k - 1),{x:RM (e i+2) // IBQ x}) (x:X8 k e):Prop:=
  match x with
  | Sum.inl d=>d=rootDart K\/d=K.α (rootDart K)
  | Sum.inr ⟨i,y⟩=>y≠rootDart (Hs i).1.out/\y≠(Hs i).1.out.α (rootDart (Hs i).1.out)
private abbrev Xa {k:ℕ} (K:LM k) (e:Fin (k - 1)->ℕ)
    (Hs:∀i:Fin (k - 1),{x:RM (e i+2) // IBQ x}):=
  {x:X8 k e // X9 K e Hs x}
private lemma Xb {k:ℕ} (K:LM k) (e:Fin (k - 1)->ℕ)
    (Hs:∀i:Fin (k - 1),{x:RM (e i+2) // IBQ x}) :
    Nat.card (Xa K e Hs)=2*(1+∑ i:Fin (k - 1),(e i+1)):=by
  classical
  let h7:Xa K e Hs ≃
      ({d:Fin (2*k) // d=rootDart K\/d=K.α (rootDart K)} ⊕
       Σ i:Fin (k - 1),{y:Fin (2*(e i+2)) // y≠rootDart (Hs i).1.out/\y≠(Hs i).1.out.α (rootDart (Hs i).1.out)}):=
    { toFun:=fun ⟨x,hx⟩=>match x,hx with
        | Sum.inl d,hx=>Sum.inl ⟨d,hx⟩
        | Sum.inr ⟨i,y⟩,hx=>Sum.inr ⟨i,⟨y,hx⟩⟩
      invFun:=fun z=>match z with
        | Sum.inl ⟨d,hd⟩=>⟨Sum.inl d,hd⟩
        | Sum.inr ⟨i,⟨y,hy⟩⟩=>⟨Sum.inr ⟨i,y⟩,hy⟩
      left_inv:=fun ⟨x,hx⟩=>by cases x with | inl d=>rfl | inr p=>rfl
      right_inv:=fun z=>by rcases z with ⟨d,hd⟩ | ⟨i,⟨y,hy⟩⟩ <;> rfl }
  rw [nCC h7,Nat.card_sum]
  have h1:Nat.card {d:Fin (2*k) // d=rootDart K\/d=K.α (rootDart K)}=2:=by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    have hs:Finset.univ.filter (fun d:Fin (2*k)=>d=rootDart K\/d=K.α (rootDart K))={rootDart K,K.α (rootDart K)}:=by ext d;simp
    rw [hs,Finset.card_pair (K.α_fpfree (rootDart K)).symm]
  have h2:Nat.card (Σ i:Fin (k - 1),{y:Fin (2*(e i+2)) // y≠rootDart (Hs i).1.out/\y≠(Hs i).1.out.α (rootDart (Hs i).1.out)})=
      ∑ i:Fin (k - 1),2*(e i+1):=by
    rw [Nat.card_eq_fintype_card,Fintype.card_sigma];apply Finset.sum_congr rfl;intro i _;rw [Fintype.card_subtype]
    have hs:Finset.univ.filter (fun y:Fin (2*(e i+2))=>
        y≠rootDart (Hs i).1.out/\y≠(Hs i).1.out.α (rootDart (Hs i).1.out))=
        univ \ {rootDart (Hs i).1.out,(Hs i).1.out.α (rootDart (Hs i).1.out)}:=by
      ext y;simp [not_or]
    rw [hs,Finset.card_sdiff,Finset.inter_univ,Finset.card_univ,Fintype.card_fin,Finset.card_pair ((Hs i).1.out.α_fpfree (rootDart (Hs i).1.out)).symm];omega
  rw [h1,h2,<- Finset.mul_sum];omega
private lemma Xc {m:ℕ} (q:{x:RM (m+2) // IBQ x}) :
    I2C q.1.out:=by
  have hb:IsBlockMap q.1.out:=by
    have hq:Quotient.mk (mapIsoSetoid (m+2)) q.1.out=q.1:=Quotient.out_eq q.1;have h:=q.2;rw [<- hq] at h;exact h
  exact hb.resolve_left (by omega)
open Classical in
private noncomputable def Xd {k:ℕ} (K:LM k) (e:Fin (k - 1)->ℕ)
    (Hs:∀i:Fin (k - 1),{x:RM (e i+2) // IBQ x})
    (x:Xa K e Hs):Option (Fin (2*k)):=
  match x.1 with
  | Sum.inl d=>some d
  | Sum.inr ⟨i,y⟩=>
      if SameOrbit (Hs i).1.out.σ (rootDart (Hs i).1.out) y then some (X7 K i).1
      else if SameOrbit (Hs i).1.out.σ ((Hs i).1.out.α (rootDart (Hs i).1.out)) y then some (K.α (X7 K i).1)
      else none
private def Xe {k:ℕ} (K:LM k)
    (e:Fin (k - 1)->ℕ) (Hs:∀i:Fin (k - 1),{x:RM (e i+2) // IBQ x})
    (A:Zh (Xa K e Hs)):Prop:=
  A.root=⟨Sum.inl (rootDart K),Or.inl rfl⟩/\
  (∀d (hd:X9 K e Hs (Sum.inl d)),(A.α ⟨Sum.inl d,hd⟩).1=Sum.inl (K.α d))/\
  (∀i y (hy:X9 K e Hs (Sum.inr ⟨i,y⟩)),(A.α ⟨Sum.inr ⟨i,y⟩,hy⟩).1=Sum.inr ⟨i,(Hs i).1.out.α y⟩)/\
  (∀h8 h7:Xa K e Hs,∀d₁ d₂,Xd K e Hs h8=some d₁->Xd K e Hs h7=some d₂->(SameOrbit A.σ h8 h7↔SameOrbit K.σ d₁ d₂))/\
  (∀h8 h7:Xa K e Hs,∀d₁,Xd K e Hs h8=some d₁->Xd K e Hs h7=none->¬ SameOrbit A.σ h8 h7)/\
  (∀h9 hc ha hb hf hg,Xd K e Hs ⟨Sum.inr ⟨h9,ha⟩,hf⟩=none->(SameOrbit A.σ ⟨Sum.inr ⟨h9,ha⟩,hf⟩ ⟨Sum.inr ⟨hc,hb⟩,hg⟩↔∃heq:h9=hc,SameOrbit (Hs h9).1.out.σ ha (heq ▸ hb)))/\
  (∀i y h,y≠(Hs i).1.out.σ⁻¹ (rootDart (Hs i).1.out)->y≠(Hs i).1.out.σ⁻¹ ((Hs i).1.out.α (rootDart (Hs i).1.out))->(A.σ ⟨Sum.inr ⟨i,y⟩,h⟩).1=Sum.inr ⟨i,(Hs i).1.out.σ y⟩)/\
  (∀d (hd:X9 K e Hs (Sum.inl d)),Xd K e Hs (A.σ ⟨Sum.inl d,hd⟩)=some (K.σ d))/\
  (∀i h,Xd K e Hs (A.σ ⟨Sum.inr ⟨i,(Hs i).1.out.σ⁻¹ (rootDart (Hs i).1.out)⟩,h⟩)=some (K.σ (X7 K i).1))/\
  (∀i h,Xd K e Hs (A.σ ⟨Sum.inr ⟨i,(Hs i).1.out.σ⁻¹ ((Hs i).1.out.α (rootDart (Hs i).1.out))⟩,h⟩)=some (K.σ (K.α (X7 K i).1)))
private lemma Xf {k:ℕ} (K:LM k) (_hK:I3C K)
    (e:Fin (k - 1)->ℕ) (Hs:∀i:Fin (k - 1),{x:RM (e i+2) // IBQ x}) :
    ∃A:Zh (Xa K e Hs),Xe K e Hs A:=by
  classical
  let H:∀i:Fin (k - 1),LM (e i+2):=fun i=>(Hs i).1.out;have k8:∀i,I2C (H i):=fun i=>Xc (Hs i);let hp:Fin (k - 1)->Fin (2*k):=fun i=>(X7 K i).1;let hg:Fin (k - 1)->Fin (2*k):=fun i=>K.α (hp i);let hh:∀i,Fin (2*(e i+2)):=fun i=>rootDart (H i);let h8:∀i,Fin (2*(e i+2)):=fun i=>(H i).α (hh i);have kp:Function.Injective hp:=fun i j h=>(X7 K).injective (sE h);have kk:Function.Injective hg:=fun i j h=>kp (K.α.injective h)
  have kd:∀i j,hp i≠hg j:=fun i j h=>by
    have hi:=(X7 K i).2.2.2;have hj:=(X7 K j).2.2.2;change hp i < hg i at hi;change hp j < hg j at hj;dsimp only [hg] at hi hj h;rw [h,K.α_invol] at hi;exact lt_asymm hi hj
  have kt:∀i,hp i≠rootDart K/\hp i≠K.α (rootDart K):=fun i=>
    ⟨(X7 K i).2.1,(X7 K i).2.2.1⟩
  have kj:∀i,hg i≠rootDart K/\hg i≠K.α (rootDart K):=fun i=>
    ⟨fun h=>(kt i).2 (by dsimp only [hg] at h;rw [<- K.α_invol (hp i),h]),fun h=>(kt i).1 (K.α.injective h)⟩
  have vf:∀i,hh i≠h8 i:=fun i=>((H i).α_fpfree (hh i)).symm
  have ks:∀{i j:Fin (k - 1)},i=j->(Sum.inr ⟨i,hh i⟩:X8 k e)=Sum.inr ⟨j,hh j⟩:=fun h=>by subst h;rfl
  have ki:∀{i j:Fin (k - 1)},i=j->(Sum.inr ⟨i,h8 i⟩:X8 k e)=Sum.inr ⟨j,h8 j⟩:=fun h=>by subst h;rfl
  let k0:Pm (X8 k e):=Equiv.Perm.sumCongr K.α (Equiv.sigmaCongrRight fun i=>(H i).α);let hq:Pm (X8 k e):=Equiv.Perm.sumCongr K.σ (Equiv.sigmaCongrRight fun i=>(H i).σ)
  have v5:∀x,k0 (k0 x)=x:=by
    rintro (d | ⟨i,y⟩);exact cA Sum.inl (K.α_invol d);simp [k0,(H i).α_invol]
  have km:∀x,k0 x≠x:=by
    rintro (d | ⟨i,y⟩) h
    . exact K.α_fpfree d (slI h)
    . exact (H i).α_fpfree y (eHq (sgI (srI h)).2)
  let hc:Finset (Fin (k - 1))->X8 k e->X8 k e:=fun S x=>
    match x with
    | Sum.inl d=>if h:∃i ∈ S,hp i=d then Sum.inr ⟨h.choose,hh h.choose⟩ else Sum.inl d
    | Sum.inr ⟨i,y⟩=>if i ∈ S/\y=hh i then Sum.inl (hp i) else Sum.inr ⟨i,y⟩
  have kw:∀S x,hc S (hc S x)=x:=fun S x=>by
    rcases x with d | ⟨i,y⟩
    . dsimp only [hc];by_cases h1:∃i ∈ S,hp i=d
      . rw [dif_pos h1];dsimp only [hc];rw [if_pos ⟨h1.choose_spec.1,rfl⟩];exact cA Sum.inl h1.choose_spec.2
      . rw [dif_neg h1];dsimp only [hc];rw [dif_neg h1]
    . dsimp only [hc];by_cases h1:i ∈ S/\y=hh i
      . rw [if_pos h1];dsimp only [hc];have h2:∃j ∈ S,hp j=hp i:=⟨i,h1.1,rfl⟩;rw [dif_pos h2];have hi:h2.choose=i:=kp h2.choose_spec.2;rw [ks hi,h1.2]
      . rw [if_neg h1];dsimp only [hc];rw [if_neg h1]
  let k3:Finset (Fin (k - 1))->Pm (X8 k e):=fun S=>
    { toFun:=hc S,invFun:=hc S,left_inv:=kw S,right_inv:=kw S }
  let h9:Finset (Fin (k - 1))->X8 k e->X8 k e:=fun S x=>
    match x with
    | Sum.inl d=>if h:∃i ∈ S,hg i=d then Sum.inr ⟨h.choose,h8 h.choose⟩ else Sum.inl d
    | Sum.inr ⟨i,y⟩=>if i ∈ S/\y=h8 i then Sum.inl (hg i) else Sum.inr ⟨i,y⟩
  have k5:∀S x,h9 S (h9 S x)=x:=fun S x=>by
    rcases x with d | ⟨i,y⟩
    . dsimp only [h9];by_cases h1:∃i ∈ S,hg i=d
      . rw [dif_pos h1];dsimp only [h9];rw [if_pos ⟨h1.choose_spec.1,rfl⟩];exact cA Sum.inl h1.choose_spec.2
      . rw [dif_neg h1];dsimp only [h9];rw [dif_neg h1]
    . dsimp only [h9];by_cases h1:i ∈ S/\y=h8 i
      . rw [if_pos h1];dsimp only [h9];have h2:∃j ∈ S,hg j=hg i:=⟨i,h1.1,rfl⟩;rw [dif_pos h2];have hi:h2.choose=i:=kk h2.choose_spec.2;rw [ki hi,h1.2]
      . rw [if_neg h1];dsimp only [h9];rw [if_neg h1]
  let k2:Finset (Fin (k - 1))->Pm (X8 k e):=fun S=>
    { toFun:=h9 S,invFun:=h9 S,left_inv:=k5 S,right_inv:=k5 S }
  let kf:=k3 univ;let ho:=k2 univ
  have kx:∀i,kf (Sum.inl (hp i))=Sum.inr ⟨i,hh i⟩:=fun i=>by
    have h2:∃j ∈ univ,hp j=hp i:=⟨i,Finset.mem_univ _,rfl⟩;simp only [kf,k3,Equiv.coe_fn_mk,hc,dif_pos h2];exact ks (kp h2.choose_spec.2)
  have kh:∀i,ho (Sum.inl (hg i))=Sum.inr ⟨i,h8 i⟩:=fun i=>by
    have h2:∃j ∈ univ,hg j=hg i:=⟨i,Finset.mem_univ _,rfl⟩;simp only [ho,k2,Equiv.coe_fn_mk,h9,dif_pos h2];exact ki (kk h2.choose_spec.2)
  have v9:kf*k0=k0*ho:=by
    ext x;simp only [pM];rcases x with d | ⟨i,y⟩
    . by_cases hd':∃i:Fin (k - 1),hg i=d
      . obtain ⟨i,rfl⟩:=hd';have h1:k0 (Sum.inl (hg i))=Sum.inl (hp i):=cA Sum.inl (K.α_invol (hp i));rw [h1,kx i,kh i];simp [k0,h8,(H i).α_invol]
      . push Not at hd'
        have haw:ho (Sum.inl d)=Sum.inl d:=by
          simp only [ho,k2,Equiv.coe_fn_mk,h9,dif_neg (show ¬ ∃i ∈ univ,hg i=d from fun ⟨i,_,h⟩=>hd' i h)]
        have haa:kf (Sum.inl (K.α d))=Sum.inl (K.α d):=by
          simp only [kf,k3,Equiv.coe_fn_mk,hc,dif_neg (show ¬ ∃i ∈ univ,hp i=K.α d from
            fun ⟨i,_,h⟩=>hd' i (by dsimp only [hg];rw [h,K.α_invol]))]
        rw [haw];exact haa
    . by_cases hy:y=h8 i
      . subst hy
        have h1:k0 (Sum.inr ⟨i,h8 i⟩)=Sum.inr ⟨i,hh i⟩:=by simp [k0,h8,(H i).α_invol]
        have h2:kf (Sum.inr ⟨i,hh i⟩)=Sum.inl (hp i):=by simp [kf,k3,hc]
        have h3:ho (Sum.inr ⟨i,h8 i⟩)=Sum.inl (hg i):=by simp [ho,k2,h9]
        rw [h1,h2,h3];exact (cA Sum.inl (K.α_invol (hp i))).symm
      . have hb6:(H i).α y≠hh i:=fun h=>hy (by dsimp only [h8];rw [<- (H i).α_invol y,h]);have h1:k0 (Sum.inr ⟨i,y⟩)=Sum.inr ⟨i,(H i).α y⟩:=rfl
        have h2:kf (Sum.inr ⟨i,(H i).α y⟩)=Sum.inr ⟨i,(H i).α y⟩:=by simp [kf,k3,hc,hb6]
        have h3:ho (Sum.inr ⟨i,y⟩)=Sum.inr ⟨i,y⟩:=by simp [ho,k2,h9,hy]
        rw [h1,h2,h3];rfl
  let h7:Pm (X8 k e):=ho*hq*kf
  have hF₂:numOrbits (h7*k0)=numOrbits (hq*k0):=by
    have ky:ho⁻¹=ho:=Equiv.ext fun x=>(ho.injective (by
      have h1:ho (ho⁻¹ x)=x:=by change ho (ho.symm x)=x;simp
      rw [h1];exact (k5 univ x).symm))
    have hconj:h7*k0=ho*(hq*k0)*ho⁻¹:=by
      rw [ky];simp only [h7,mul_assoc,v9]
    rw [hconj];exact Z5 ho (hq*k0)
  have vx:∀S:Finset (Fin (k - 1)),
      numOrbits (hq*k3 S*k2 S)+2*S.card=numOrbits hq:=by
    intro S;induction S using Finset.induction_on with
    | empty=>
      have hbm:k3 ∅=1:=by ext (d | ⟨i,y⟩) <;> simp [k3,hc]
      have hbn:k2 ∅=1:=by ext (d | ⟨i,y⟩) <;> simp [k2,h9]
      simp [hbm,hbn]
    | @insert a S ha ih=>
      rw [Finset.card_insert_of_notMem ha];let vl:Pm (X8 k e):=eSw (Sum.inl (hp a)) (Sum.inr ⟨a,hh a⟩);let hb1:Pm (X8 k e):=eSw (Sum.inl (hg a)) (Sum.inr ⟨a,h8 a⟩)
      have hau:k3 (insert a S)=k3 S*vl:=by
        ext x;simp only [pM,k3,Equiv.coe_fn_mk,vl];rcases x with d | ⟨i,y⟩
        . by_cases ha6:d=hp a
          . subst ha6;rw [Equiv.swap_apply_left];have h2:∃j ∈ insert a S,hp j=hp a:=⟨a,Finset.mem_insert_self _ _,rfl⟩;simp only [hc,dif_pos h2,ha,false_and,↓reduceIte];exact ks (kp h2.choose_spec.2)
          . rw [sW (fun h=>ha6 (slI h)) (by simp)];dsimp only [hc]
            by_cases h1:∃j ∈ insert a S,hp j=d
            . have h2:∃j ∈ S,hp j=d:=by
                obtain ⟨j,hj,hjd⟩:=h1;rcases Finset.mem_insert.mp hj with rfl | hjS
                . exact absurd hjd.symm ha6
                . exact ⟨j,hjS,hjd⟩
              rw [dif_pos h1,dif_pos h2];exact ks (kp (h1.choose_spec.2.trans h2.choose_spec.2.symm))
            . have h2:¬ ∃j ∈ S,hp j=d:=fun ⟨j,hj,hjd⟩=>h1 ⟨j,Finset.mem_insert_of_mem hj,hjd⟩;rw [dif_neg h1,dif_neg h2]
        . by_cases ha5:i=a
          . subst ha5
            by_cases hy:y=hh i
            . subst hy;rw [Equiv.swap_apply_right];simp only [hc,Finset.mem_insert_self,and_self,↓reduceIte,dif_neg (show ¬ ∃j ∈ S,hp j=hp i from fun ⟨j,hj,hjd⟩=>ha (kp hjd ▸ hj))]
            . rw [sW (by simp)
                (fun h:(Sum.inr ⟨i,y⟩:X8 k e)=Sum.inr ⟨i,hh i⟩=>hy (eHq (sgI (srI h)).2))]
              simp [hc,hy]
          . rw [sW (by simp) (fun h=>ha5 (cA Sigma.fst (srI h)))];simp [hc,ha5]
      have hav:k2 (insert a S)=k2 S*hb1:=by
        ext x;simp only [pM,k2,Equiv.coe_fn_mk,hb1];rcases x with d | ⟨i,y⟩
        . by_cases ha6:d=hg a
          . subst ha6;rw [Equiv.swap_apply_left];have h2:∃j ∈ insert a S,hg j=hg a:=⟨a,Finset.mem_insert_self _ _,rfl⟩;simp only [h9,dif_pos h2,ha,false_and,↓reduceIte];exact ki (kk h2.choose_spec.2)
          . rw [sW (fun h=>ha6 (slI h)) (by simp)];dsimp only [h9]
            by_cases h1:∃j ∈ insert a S,hg j=d
            . have h2:∃j ∈ S,hg j=d:=by
                obtain ⟨j,hj,hjd⟩:=h1;rcases Finset.mem_insert.mp hj with rfl | hjS
                . exact absurd hjd.symm ha6
                . exact ⟨j,hjS,hjd⟩
              rw [dif_pos h1,dif_pos h2];exact ki (kk (h1.choose_spec.2.trans h2.choose_spec.2.symm))
            . have h2:¬ ∃j ∈ S,hg j=d:=fun ⟨j,hj,hjd⟩=>h1 ⟨j,Finset.mem_insert_of_mem hj,hjd⟩;rw [dif_neg h1,dif_neg h2]
        . by_cases ha5:i=a
          . subst ha5
            by_cases hy:y=h8 i
            . subst hy;rw [Equiv.swap_apply_right];simp only [h9,Finset.mem_insert_self,and_self,↓reduceIte,dif_neg (show ¬ ∃j ∈ S,hg j=hg i from fun ⟨j,hj,hjd⟩=>ha (kk hjd ▸ hj))]
            . rw [sW (by simp)
                (fun h:(Sum.inr ⟨i,y⟩:X8 k e)=Sum.inr ⟨i,h8 i⟩=>hy (eHq (sgI (srI h)).2))]
              simp [h9,hy]
          . rw [sW (by simp) (fun h=>ha5 (cA Sigma.fst (srI h)))];simp [h9,ha5]
      have ve:vl*k2 S=k2 S*vl:=by
        ext x;simp only [pM,vl,k2,Equiv.coe_fn_mk];rcases x with d | ⟨i,y⟩
        . by_cases ha6:d=hp a
          . subst ha6;rw [Equiv.swap_apply_left]
            have h1:h9 S (Sum.inl (hp a))=Sum.inl (hp a):=by
              simp only [h9,dif_neg (show ¬ ∃j ∈ S,hg j=hp a from fun ⟨j,_,h⟩=>kd a j h.symm)]
            have h2:h9 S (Sum.inr ⟨a,hh a⟩)=Sum.inr ⟨a,hh a⟩:=by simp [h9,ha]
            rw [h1,h2,Equiv.swap_apply_left]
          . rw [sW (fun h=>ha6 (slI h)) (by simp)];dsimp only [h9];split_ifs with h1
            . rw [sW (by simp) (fun h=>ha (by
                have h2:h1.choose=a:=cA Sigma.fst (srI h);rw [<- h2];exact h1.choose_spec.1))]
            . rw [sW (fun h=>ha6 (slI h)) (by simp)]
        . by_cases ha5:i=a
          . subst ha5
            by_cases hy:y=hh i
            . subst hy;rw [Equiv.swap_apply_right]
              have h1:h9 S (Sum.inr ⟨i,hh i⟩)=Sum.inr ⟨i,hh i⟩:=by simp [h9,ha]
              have h2:h9 S (Sum.inl (hp i))=Sum.inl (hp i):=by
                simp only [h9,dif_neg (show ¬ ∃j ∈ S,hg j=hp i from fun ⟨j,_,h⟩=>kd i j h.symm)]
              rw [h1,h2,Equiv.swap_apply_right]
            . rw [sW (by simp)
                (fun h:(Sum.inr ⟨i,y⟩:X8 k e)=Sum.inr ⟨i,hh i⟩=>hy (eHq (sgI (srI h)).2))]
              simp only [h9,ha,false_and,↓reduceIte]
              rw [sW (by simp)
                (fun h:(Sum.inr ⟨i,y⟩:X8 k e)=Sum.inr ⟨i,hh i⟩=>hy (eHq (sgI (srI h)).2))]
          . rw [sW (by simp) (fun h=>ha5 (cA Sigma.fst (srI h)))];dsimp only [h9];split_ifs with h1
            . rw [sW (fun h=>kd a i (slI h).symm) (by simp)]
            . rw [sW (by simp) (fun h=>ha5 (cA Sigma.fst (srI h)))]
      let v8:=hq*k3 S*k2 S
      have ha0:hq*k3 (insert a S)*k2 (insert a S)=(v8*vl)*hb1:=by
        rw [hau,hav];simp only [v8,mul_assoc];rw [<- mul_assoc vl (k2 S),ve];simp [mul_assoc]
      let kv:Fin (2*(e a+2))->X8 k e:=fun y=>Sum.inr ⟨a,y⟩
      have vb:∀y:Fin (2*(e a+2)),kv ((H a).σ y)=v8 (kv y):=fun y=>by
        simp only [v8,pM,k2,k3,Equiv.coe_fn_mk,h9,hc,kv,ha,false_and,↓reduceIte];rfl
      have har:¬ SameOrbit v8 (Sum.inl (hp a)) (kv (hh a)):=fun h=>by
        obtain ⟨z,hz⟩:=(sO v8).symm h
        have:=Q7 kv (H a).σ v8 vb z (hh a)
        rw [<- this] at hz;cases hz
      have hV1:numOrbits (v8*vl)+1=numOrbits v8:=Z8 v8 har
      have v4:∀y:Fin (2*(e a+2)),SameOrbit (H a).σ (h8 a) y->
          kv ((H a).σ y)=(v8*vl) (kv y):=fun y hy=>by
        have ha2:y≠hh a:=fun h=>by
          subst h;exact (k8 a).2.1 (hh a) (qS ((sO _).symm hy))
        have hbk:vl (kv y)=kv y:=sW (by simp)
          (fun h:(Sum.inr ⟨a,y⟩:X8 k e)=Sum.inr ⟨a,hh a⟩=>ha2 (eHq (sgI (srI h)).2))
        simp only [pM,hbk,<- vb]
      let hak:={y:Fin (2*(e a+2)) // SameOrbit (H a).σ (h8 a) y}
      let hb3:Pm hak:=
        { toFun:=fun ⟨y,hy⟩=>⟨(H a).σ y,(sO _).trans hy ⟨1,by simp⟩⟩
          invFun:=fun ⟨y,hy⟩=>⟨(H a).σ⁻¹ y,(sO _).trans hy ⟨-1,by simp⟩⟩
          left_inv:=fun ⟨y,_⟩=>sE (by change (H a).σ.symm ((H a).σ y)=y;simp)
          right_inv:=fun ⟨y,_⟩=>sE (by change (H a).σ ((H a).σ.symm y)=y;simp) }
      have haq:¬ SameOrbit (v8*vl) (Sum.inl (hg a)) (kv (h8 a)):=fun h=>by
        obtain ⟨z,hz⟩:=(sO _).symm h
        have:=Q7 (fun u:hak=>kv u.1) hb3 (v8*vl) (fun u=>v4 u.1 u.2)
          z ⟨h8 a,(sO _).refl _⟩
        rw [<- this] at hz;cases hz
      have hV2:numOrbits ((v8*vl)*hb1)+1=numOrbits (v8*vl):=Z8 (v8*vl) haq;rw [ha0];change numOrbits v8+2*S.card=numOrbits hq at ih;omega
  have hV₂:numOrbits h7+2*(k - 1)=numOrbits hq:=by
    have hac:ho*ho=1:=Equiv.ext (k5 _)
    have ky:ho⁻¹=ho:=Equiv.ext fun x=>ho.injective (by
      have h1:ho (ho⁻¹ x)=x:=by change ho (ho.symm x)=x;simp
      rw [h1];exact (k5 univ x).symm)
    have hconj:h7=ho*(hq*kf*ho)*ho⁻¹:=by
      rw [ky];simp only [h7,mul_assoc,hac,mul_one]
    rw [hconj,Z5];have h:=vx univ;rw [Finset.card_univ,Fintype.card_fin] at h;exact h
  have ke:∀(π:∀i:Fin (k - 1),Pm (Fin (2*(e i+2)))),
      numOrbits (Equiv.sigmaCongrRight π)=∑ i:Fin (k - 1),numOrbits (π i):=by
    intro π
    have hai:∀(i:Fin (k - 1)) (z:ℤ) (x:Fin (2*(e i+2))),(⟨i,((π i) ^ z) x⟩:Σ j,Fin (2*(e j+2)))=((Equiv.sigmaCongrRight π) ^ z) ⟨i,x⟩:=fun i z x=>
      Q7 (fun y=>(⟨i,y⟩:Σ j,Fin (2*(e j+2)))) (π i) (Equiv.sigmaCongrRight π) (fun _=>rfl) z x
    let f:(Σ i:Fin (k - 1),Quotient (orbitSetoid (π i)))->Quotient (orbitSetoid (Equiv.sigmaCongrRight π)):=
      fun ⟨i,q⟩=>Quotient.liftOn q (fun d=>Quotient.mk _ (⟨i,d⟩:Σ j,Fin (2*(e j+2))))
        (fun a b ⟨z,hz⟩=>qS ⟨z,by rw [<- hai,hz]⟩)
    have hap:Function.Bijective f:=⟨by
      rintro ⟨hn,hb5⟩ ⟨ha9,hb4⟩ h
      induction hb5 using Quotient.ind with | _ a=>
      induction hb4 using Quotient.ind with | _ b=>
      obtain ⟨z,hz⟩:=qE h;rw [<- hai] at hz;have hi:hn=ha9:=cA Sigma.fst hz;subst hi
      exact sgE rfl (hEq (qS ⟨z,eHq (sgI hz).2⟩)),
      fun q=>by induction q using Quotient.ind with | _ x=>exact ⟨⟨x.1,Quotient.mk _ x.2⟩,rfl⟩⟩
    unfold numOrbits;rw [<- nCC (Equiv.ofBijective f hap),Nat.card_eq_fintype_card,Fintype.card_sigma];simp [Nat.card_eq_fintype_card]
  let hl:Zg (X8 k e):={ α:=k0,σ:=h7,α_invol:=v5,fix_imp:=fun x h=>absurd h (km x) }
  have ka:∀i,(H i).σ (hh i)≠hh i/\(H i).σ (h8 i)≠h8 i:=fun i=>by
    obtain ⟨_,_,⟨du,hdu1,hdu2,hduv⟩,⟨dv,hdv1,hdv2,hdvv⟩,_⟩:=X4 (H i) (k8 i)
    refine ⟨fun hfix=>hdu1 (by
      obtain ⟨z,hz⟩:=qE hduv
      have h1:∀w:ℤ,((H i).σ ^ w) (hh i)=hh i:=fun w=>by
        simpa using (Q7 (fun _:Unit=>hh i) (1:Pm Unit) (H i).σ (fun _=>hfix.symm) w ()).symm
      have h2:=cA ((H i).σ ^ (-z)) hz
      rw [<- pM,<- zpow_add,neg_add_cancel,zpow_zero,Equiv.Perm.one_apply,h1 (-z)] at h2;exact h2),
      fun hfix=>hdv2 (by
      obtain ⟨z,hz⟩:=qE hdvv
      have h1:∀w:ℤ,((H i).σ ^ w) (h8 i)=h8 i:=fun w=>by
        simpa using (Q7 (fun _:Unit=>h8 i) (1:Pm Unit) (H i).σ (fun _=>hfix.symm) w ()).symm
      have h2:=cA ((H i).σ ^ (-z)) hz;rw [<- pM,<- zpow_add,neg_add_cancel,zpow_zero,Equiv.Perm.one_apply,h1 (-z)] at h2;exact h2)⟩
  have hf:∀(i:Fin (k - 1)) (y:Fin (2*(e i+2))),
      y≠hh i->(H i).σ y≠h8 i->h7 (Sum.inr ⟨i,y⟩)=Sum.inr ⟨i,(H i).σ y⟩:=fun i y hy1 hy2=>by
    simp only [h7,pM]
    have h1:kf (Sum.inr ⟨i,y⟩)=Sum.inr ⟨i,y⟩:=by simp [kf,k3,hc,hy1]
    have h2:hq (Sum.inr ⟨i,y⟩)=Sum.inr ⟨i,(H i).σ y⟩:=rfl
    have h3:ho (Sum.inr ⟨i,(H i).σ y⟩)=Sum.inr ⟨i,(H i).σ y⟩:=by simp [ho,k2,h9,hy2]
    rw [h1,h2,h3]
  have kz:∀i,h7 (Sum.inl (hp i))=Sum.inr ⟨i,(H i).σ (hh i)⟩:=fun i=>by
    simp only [h7,pM,kx i];have h1:hq (Sum.inr ⟨i,hh i⟩)=Sum.inr ⟨i,(H i).σ (hh i)⟩:=rfl;have hne:(H i).σ (hh i)≠h8 i:=fun h=>(k8 i).2.1 (hh i) (qS ⟨1,by simpa using h⟩);rw [h1];simp [ho,k2,h9,hne]
  have kl:∀i,h7 (Sum.inr ⟨i,h8 i⟩)=Sum.inr ⟨i,(H i).σ (h8 i)⟩:=fun i=>by
    simp only [h7,pM]
    have h1:kf (Sum.inr ⟨i,h8 i⟩)=Sum.inr ⟨i,h8 i⟩:=by simp [kf,k3,hc,(vf i).symm]
    rw [h1];change ho (Sum.inr ⟨i,(H i).σ (h8 i)⟩)=_;simp [ho,k2,h9,(ka i).2]
  have kb:∀i,h7 (Sum.inr ⟨i,(H i).σ⁻¹ (h8 i)⟩)=Sum.inl (hg i):=fun i=>by
    simp only [h7,pM]
    have hne:(H i).σ⁻¹ (h8 i)≠hh i:=fun h=>
      (k8 i).2.1 (hh i) (qS ⟨1,by
        rw [zpow_one];exact (cA (H i).σ h.symm).trans (eA (H i).σ (h8 i))⟩)
    have h1:kf (Sum.inr ⟨i,(H i).σ⁻¹ (h8 i)⟩)=Sum.inr ⟨i,(H i).σ⁻¹ (h8 i)⟩:=by
      simp only [kf,k3,Equiv.coe_fn_mk,hc,Finset.mem_univ,true_and,if_neg hne]
    rw [h1]
    have h2:hq (Sum.inr ⟨i,(H i).σ⁻¹ (h8 i)⟩)=Sum.inr ⟨i,h8 i⟩:=by
      change (Sum.inr ⟨i,(H i).σ ((H i).σ.symm (h8 i))⟩:X8 k e)=_;exact cA Sum.inr (sgE rfl (hEq (eA _ _)))
    rw [h2];simp [ho,k2,h9]
  have v0:∀i,h7 (Sum.inr ⟨i,(H i).σ⁻¹ (hh i)⟩)=Sum.inr ⟨i,hh i⟩:=fun i=>by
    have v6:(H i).σ⁻¹ (hh i)≠hh i:=fun h=>(ka i).1 (by
      have:=cA (H i).σ h;change (H i).σ ((H i).σ.symm _)=_ at this;simpa using this.symm)
    have h2:(H i).σ ((H i).σ⁻¹ (hh i))=hh i:=by change (H i).σ ((H i).σ.symm _)=_;simp
    rw [hf i _ v6 (by rw [h2];exact vf i),h2]
  have k7:∀(i:Fin (k - 1)) (y:Fin (2*(e i+2))),
      SameOrbit (H i).σ (hh i) y->SameOrbit h7 (Sum.inl (hp i)) (Sum.inr ⟨i,y⟩):=fun i y hy=>by
    obtain ⟨m,hm⟩:=(Z0 (H i).σ (hh i) y).mp hy
    have k6:∀t:ℕ,1≤ t->SameOrbit h7 (Sum.inl (hp i)) (Sum.inr ⟨i,((H i).σ ^ t) (hh i)⟩):=by
      intro t ht;induction t with
      | zero=>omega
      | succ t ih=>
        by_cases haz:t=0
        . subst haz;exact ⟨1,by rw [zpow_one,pow_one];exact kz i⟩
        . have ha1:=ih (by omega)
          have vo:(H i).σ (((H i).σ ^ t) (hh i))≠h8 i:=fun h=>
            (k8 i).2.1 (hh i) (qS ⟨(t+1:ℕ),by rw [zNC,pSc,pM];exact h⟩)
          by_cases hay:((H i).σ ^ t) (hh i)=hh i
          . rw [pSc,pM,hay];exact ⟨1,by rw [zpow_one];exact kz i⟩
          . exact (sO h7).trans ha1
              ⟨1,by rw [zpow_one,hf i _ hay vo,<- pM,<- pSc]⟩
    by_cases hbl:m=0
    . subst hbl;simp at hm;subst hm;obtain ⟨L,hLpos,hLeq⟩:=Z1 (H i).σ (hh i);rw [<- hLeq];exact k6 L hLpos
    . rw [<- hm];exact k6 m (by omega)
  have k4:∀(i:Fin (k - 1)) (y:Fin (2*(e i+2))),
      SameOrbit (H i).σ (h8 i) y->SameOrbit h7 (Sum.inl (hg i)) (Sum.inr ⟨i,y⟩):=fun i y hy=>by
    obtain ⟨m,hm⟩:=(Z0 (H i).σ (h8 i) y).mp hy;have h1:SameOrbit h7 (Sum.inl (hg i)) (Sum.inr ⟨i,(H i).σ⁻¹ (h8 i)⟩):=(sO h7).symm ⟨1,by rw [zpow_one];exact kb i⟩
    have h2:SameOrbit h7 (Sum.inl (hg i)) (Sum.inr ⟨i,h8 i⟩):=by
      have hax:∀t:ℕ,(∀s < t,((H i).σ ^ s) (h8 i)≠(H i).σ⁻¹ (h8 i))->
          SameOrbit h7 (Sum.inr ⟨i,h8 i⟩) (Sum.inr ⟨i,((H i).σ ^ t) (h8 i)⟩):=by
        intro t;induction t with
        | zero=>intro _;simp;exact (sO h7).refl _
        | succ t ih=>
          intro hne;have ha1:=ih (fun s hs=>hne s (Nat.lt_succ_of_lt hs))
          by_cases haz:t=0
          . subst haz;simp;exact ⟨1,by rw [zpow_one];exact kl i⟩
          . have v6:((H i).σ ^ t) (h8 i)≠hh i:=fun h=>
              (k8 i).2.1 (hh i) (qS ((sO _).symm ⟨t,by rw [zNC];exact h⟩))
            have vp:(H i).σ (((H i).σ ^ t) (h8 i))≠h8 i:=fun h=>
              hne t (Nat.lt_succ_self t) ((H i).σ.injective (by
                rw [h];change _=(H i).σ ((H i).σ.symm _);simp))
            exact (sO h7).trans ha1
              ⟨1,by rw [zpow_one,hf i _ v6 vp,<- pM,<- pSc]⟩
      obtain ⟨t,ht⟩:=(Z0 (H i).σ (h8 i) ((H i).σ⁻¹ (h8 i))).mp ⟨-1,by simp⟩;have hbe:∃t,((H i).σ ^ t) (h8 i)=(H i).σ⁻¹ (h8 i):=⟨t,ht⟩;have h3:=hax (Nat.find hbe) (fun s hs h=>Nat.find_min hbe hs h);rw [Nat.find_spec hbe] at h3;exact (sO h7).trans h1 ((sO h7).symm h3)
    have k6:∀t:ℕ,SameOrbit h7 (Sum.inl (hg i)) (Sum.inr ⟨i,((H i).σ ^ t) (h8 i)⟩):=by
      intro t;induction t with
      | zero=>simpa using h2
      | succ t ih=>
        by_cases hay:((H i).σ ^ t) (h8 i)=(H i).σ⁻¹ (h8 i)
        . rw [pSc,pM,hay,show (H i).σ ((H i).σ⁻¹ (h8 i))=h8 i by
            change (H i).σ ((H i).σ.symm _)=_;simp];exact h2
        . by_cases haz:((H i).σ ^ t) (h8 i)=h8 i
          . rw [pSc,pM,haz];exact (sO h7).trans h2 ⟨1,by rw [zpow_one];exact kl i⟩
          . have v6:((H i).σ ^ t) (h8 i)≠hh i:=fun h=>
              (k8 i).2.1 (hh i) (qS ((sO _).symm ⟨t,by rw [zNC];exact h⟩))
            have vp:(H i).σ (((H i).σ ^ t) (h8 i))≠h8 i:=fun h=>
              hay ((H i).σ.injective (by rw [h];change _=(H i).σ ((H i).σ.symm _);simp))
            exact (sO h7).trans ih
              ⟨1,by rw [zpow_one,hf i _ v6 vp,<- pM,<- pSc]⟩
    rw [<- hm];exact k6 m
  have kc:∀d:Fin (2*k),SameOrbit h7 (Sum.inl d) (Sum.inl (K.σ d)):=fun d=>by
    have hb0:∃x:X8 k e,SameOrbit h7 (Sum.inl d) x/\kf x=Sum.inl d:=by
      by_cases hd:∃i,hp i=d
      . obtain ⟨i,rfl⟩:=hd;exact ⟨Sum.inr ⟨i,hh i⟩,k7 i (hh i) ((sO _).refl _),by simp [kf,k3,hc]⟩
      . push Not at hd;exact ⟨Sum.inl d,(sO _).refl _,by simp only [kf,k3,Equiv.coe_fn_mk,hc,dif_neg (show ¬ ∃i ∈ univ,hp i=d from fun ⟨i,_,h⟩=>hd i h)]⟩
    have hao:SameOrbit h7 (ho (Sum.inl (K.σ d))) (Sum.inl (K.σ d)):=by
      by_cases han:∃j,hg j=K.σ d
      . obtain ⟨j,hj⟩:=han;rw [<- hj,kh j];exact (sO h7).symm (k4 j (h8 j) ((sO _).refl _))
      . push Not at han
        have h1:ho (Sum.inl (K.σ d))=Sum.inl (K.σ d):=by
          simp only [ho,k2,Equiv.coe_fn_mk,h9,dif_neg (show ¬ ∃j ∈ univ,hg j=K.σ d from fun ⟨j,_,h⟩=>han j h)]
        rw [h1];exact (sO h7).refl _
    obtain ⟨x,hx_orb,hx_τR⟩:=hb0
    have k6:h7 x=ho (Sum.inl (K.σ d)):=by simp only [h7,pM,hx_τR];rfl
    exact (sO h7).trans ((sO h7).trans hx_orb ⟨1,by rw [zpow_one,k6]⟩) hao
  let U:Fin (2*k)->X8 k e->Prop:=fun d x=>
    match x with
    | Sum.inl d'=>SameOrbit K.σ d d'
    | Sum.inr ⟨i,y⟩=>
        (SameOrbit K.σ d (hp i)/\SameOrbit (H i).σ (hh i) y)\/
        (SameOrbit K.σ d (hg i)/\SameOrbit (H i).σ (h8 i) y)
  have vj:∀d x,U d x↔U d (h7 x):=fun d x=>by
    have has:∀z,U d z↔U d (kf z):=fun z=>by
      rcases z with d' | ⟨i,y⟩
      . by_cases h:∃i,hp i=d'
        . obtain ⟨i,rfl⟩:=h;rw [kx i];dsimp only [U]
          exact ⟨fun hK=>Or.inl ⟨hK,(sO _).refl _⟩,fun h=>by
            rcases h with ⟨hK,_⟩ | ⟨_,hloop⟩
            . exact hK
            . exact absurd (qS ((sO _).symm hloop)) ((k8 i).2.1 (hh i))⟩
        . push Not at h
          have h1:kf (Sum.inl d')=Sum.inl d':=by
            simp only [kf,k3,Equiv.coe_fn_mk,hc,dif_neg (show ¬ ∃i ∈ univ,hp i=d' from fun ⟨i,_,hi⟩=>h i hi)]
          rw [h1]
      . by_cases hy:y=hh i
        . subst hy;have h1:kf (Sum.inr ⟨i,hh i⟩)=Sum.inl (hp i):=by simp [kf,k3,hc]
          rw [h1];dsimp only [U]
          exact ⟨fun h=>by
            rcases h with ⟨hK,_⟩ | ⟨_,hloop⟩
            . exact hK
            . exact absurd (qS ((sO _).symm hloop)) ((k8 i).2.1 (hh i)),
            fun hK=>Or.inl ⟨hK,(sO _).refl _⟩⟩
        . have h1:kf (Sum.inr ⟨i,y⟩)=Sum.inr ⟨i,y⟩:=by simp [kf,k3,hc,hy]
          rw [h1]
    have ha7:∀z,U d z↔U d (hq z):=fun z=>by
      rcases z with d' | ⟨i,y⟩
      . dsimp only [U,hq,Equiv.Perm.sumCongr_apply,Sum.map_inl];exact ⟨fun h=>(sO K.σ).trans h ⟨1,by simp⟩,fun h=>(sO K.σ).trans h ⟨-1,by simp⟩⟩
      . have va:∀a b,SameOrbit (H i).σ a b↔SameOrbit (H i).σ a ((H i).σ b):=fun a b=>
          ⟨fun h=>(sO _).trans h ⟨1,by simp⟩,fun h=>(sO _).trans h ⟨-1,by change (H i).σ.symm ((H i).σ b)=b;simp⟩⟩
        change (_\/_)↔(_\/_);exact or_congr (and_congr_right fun _=>va _ _) (and_congr_right fun _=>va _ _)
    have hat:∀z,U d z↔U d (ho z):=fun z=>by
      rcases z with d' | ⟨i,y⟩
      . by_cases h:∃i,hg i=d'
        . obtain ⟨i,rfl⟩:=h;rw [kh i];dsimp only [U]
          exact ⟨fun hK=>Or.inr ⟨hK,(sO _).refl _⟩,fun h=>by
            rcases h with ⟨_,hloop⟩ | ⟨hK,_⟩
            . exact absurd (qS hloop) ((k8 i).2.1 (hh i))
            . exact hK⟩
        . push Not at h
          have h1:ho (Sum.inl d')=Sum.inl d':=by
            simp only [ho,k2,Equiv.coe_fn_mk,h9,dif_neg (show ¬ ∃i ∈ univ,hg i=d' from fun ⟨i,_,hi⟩=>h i hi)]
          rw [h1]
      . by_cases hy:y=h8 i
        . subst hy;have h1:ho (Sum.inr ⟨i,h8 i⟩)=Sum.inl (hg i):=by simp [ho,k2,h9]
          rw [h1];dsimp only [U]
          exact ⟨fun h=>by
            rcases h with ⟨_,hloop⟩ | ⟨hK,_⟩
            . exact absurd (qS hloop) ((k8 i).2.1 (hh i))
            . exact hK,
            fun hK=>Or.inr ⟨hK,(sO _).refl _⟩⟩
        . have h1:ho (Sum.inr ⟨i,y⟩)=Sum.inr ⟨i,y⟩:=by simp [ho,k2,h9,hy]
          rw [h1]
    simp only [h7,pM];exact (has x).trans ((ha7 _).trans (hat _))
  have vt:∀d (z:ℤ) x,U d x↔U d ((h7 ^ z) x):=fun d z=>by
    induction z using Int.induction_on with
    | zero=>intro x;simp
    | succ m ih=>intro x;rw [add_comm,zpow_add,zpow_one,pM];exact (ih x).trans (vj d _)
    | pred m ih=>
      intro x;rw [sub_eq_add_neg,add_comm,zpow_add,zpow_neg_one,pM]
      have ha4:∀u,U d u↔U d (h7⁻¹ u):=fun u=>by
        have h1:=vj d (h7⁻¹ u);have h2:h7 (h7⁻¹ u)=u:=by change h7 (h7.symm u)=u;simp
        rw [h2] at h1;exact h1.symm
      exact (ih x).trans (ha4 _)
  have vk:∀x y:X8 k e,hl.m4 x y:=by
    have vr:∀d₁ d₂:Fin (2*k),hl.m4 (Sum.inl d₁) (Sum.inl d₂):=fun d₁ d₂=>by
      induction K.connected d₁ d₂ with
      | refl=>exact rR
      | tail _ hs ih=>
        rcases hs with rfl | rfl
        . exact rT ih (rS (Or.inl rfl))
        . exact rT ih (hl.m5 (kc _))
    have had:∀(i:Fin (k - 1)) (y:Fin (2*(e i+2))),hl.m4 (Sum.inl (hp i)) (Sum.inr ⟨i,y⟩):=fun i y=>by
      have h1:hl.m4 (Sum.inl (hp i)) (Sum.inr ⟨i,hh i⟩):=hl.m5 (k7 i (hh i) ((sO _).refl _))
      have h2:∀a b:Fin (2*(e i+2)),RT (fun u v=>v=(H i).α u\/v=(H i).σ u) a b->
          hl.m4 (Sum.inr ⟨i,a⟩) (Sum.inr ⟨i,b⟩):=fun a b hab=>by
        induction hab with
        | refl=>exact rR
        | @tail u w _ hs ih=>
          refine rT ih ?_;rcases hs with rfl | rfl
          . exact rS (Or.inl rfl)
          . by_cases hbb:SameOrbit (H i).σ (hh i) u
            . exact hl.m5 ((sO h7).trans
                ((sO h7).symm (k7 i u hbb))
                (k7 i ((H i).σ u) ((sO _).trans hbb ⟨1,by simp⟩)))
            . by_cases hba:SameOrbit (H i).σ (h8 i) u
              . exact hl.m5 ((sO h7).trans
                  ((sO h7).symm (k4 i u hba))
                  (k4 i ((H i).σ u) ((sO _).trans hba ⟨1,by simp⟩)))
              . have v6:u≠hh i:=fun h=>hbb (h ▸ (sO _).refl _);have vp:(H i).σ u≠h8 i:=fun h=>hba ⟨-1,by rw [<- h];simp⟩;exact rS (Or.inr (hf i u v6 vp).symm)
      exact rT h1 (h2 (hh i) y ((H i).connected _ y))
    intro x y
    have hbh:∀z:X8 k e,hl.m4 (Sum.inl (rootDart K)) z:=by
      rintro (d | ⟨i,y⟩)
      . exact vr _ d
      . exact rT (vr _ (hp i)) (had i y)
    exact rT (hl.m7.iseqv.symm (hbh x)) (hbh y)
  have vy:2*(numOrbits hl.σ+numOrbits (hl.σ*hl.α))=hl.m9+4*hl.m8:=by
    have hbf:hl.m9=Nat.card (X8 k e):=nCC ⟨Subtype.val,fun d=>⟨d,km d⟩,fun _=>rfl,fun _=>rfl⟩
    have hC:hl.m8=1:=by
      unfold Zg.m8
      have:Nonempty (Quotient hl.m7):=⟨Quotient.mk _ (Sum.inl (rootDart K))⟩
      have:Subsingleton (Quotient hl.m7):=⟨fun u v=>by
        induction u using Quotient.ind with | _ a=>
        induction v using Quotient.ind with | _ b=>exact qS (vk a b)⟩
      exact Nat.card_unique
    have hV0:numOrbits hq=numOrbits K.σ+∑ i:Fin (k - 1),numOrbits (H i).σ:=by
      dsimp only [hq];rw [Z6,ke]
    have hF0:numOrbits (hq*k0)=numOrbits (K.σ*K.α)+∑ i:Fin (k - 1),numOrbits ((H i).σ*(H i).α):=by
      have hbd:hq*k0=Equiv.Perm.sumCongr (K.σ*K.α) (Equiv.sigmaCongrRight fun i=>(H i).σ*(H i).α):=by
        ext (d | ⟨i,y⟩) <;> rfl
      rw [hbd,Z6,ke]
    have hcard:Nat.card (X8 k e)=2*k+∑ i:Fin (k - 1),2*(e i+2):=by
      rw [Nat.card_sum,Nat.card_fin,Nat.card_eq_fintype_card];simp [Fintype.card_sigma]
    have hsum_H:2*(∑ i:Fin (k - 1),numOrbits (H i).σ+∑ i:Fin (k - 1),numOrbits ((H i).σ*(H i).α))=
        (∑ i:Fin (k - 1),2*(e i+2))+4*(k - 1):=by
      rw [<- Finset.sum_add_distrib,Finset.mul_sum]
      have h1:∀i:Fin (k - 1),2*(numOrbits (H i).σ+numOrbits ((H i).σ*(H i).α))=2*(e i+2)+4:=fun i=>by
        have:=(H i).planar;omega
      simp_rw [h1,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]
    have hKp:=K.planar;have hb2:1≤ k:=K.hm;rw [hbf,hC,mul_one];change 2*(numOrbits h7+numOrbits (h7*k0))=_;omega
  have vh:∀x,X9 K e Hs x->X9 K e Hs (hl.α x):=by
    rintro (d | ⟨i,y⟩) hx
    . rcases hx with rfl | rfl;exact Or.inr rfl;exact Or.inl (K.α_invol _)
    . exact ⟨fun h=>hx.2 (by rw [<- (H i).α_invol y,h]),fun h=>hx.1 ((H i).α.injective h)⟩
  have vu:∀(M':Zg (X8 k e)),(∀d,X9 K e Hs d->M'.α d=hl.α d)->(∀d,¬ X9 K e Hs d->M'.α d=d)->(∀x y,X9 K e Hs x->X9 K e Hs y->(SameOrbit M'.σ x y↔SameOrbit hl.σ x y))->
      ∀x y,X9 K e Hs x->X9 K e Hs y->M'.m4 x y:=by
    intro M' hαP _ horbP x y hx hy
    have v7:∀(i:Fin (k - 1)) (a b:Fin (2*(e i+2))),X9 K e Hs (Sum.inr ⟨i,a⟩)->X9 K e Hs (Sum.inr ⟨i,b⟩)->
        M'.m4 (Sum.inr ⟨i,a⟩) (Sum.inr ⟨i,b⟩):=fun i a b ha hb=>by
      have hr:=(X4 (H i) (k8 i)).2.2.2.2 a b ha.1 ha.2 hb.1 hb.2
      induction hr with
      | refl=>exact rR
      | @tail u w _ hs ih=>
        have hu:X9 K e Hs (Sum.inr ⟨i,u⟩):=⟨hs.1,hs.2.1⟩;have hw:X9 K e Hs (Sum.inr ⟨i,w⟩):=⟨hs.2.2.1,hs.2.2.2.1⟩;refine rT (ih hu) ?_;rcases hs.2.2.2.2 with rfl | heq
        . exact rS (Or.inl (hαP _ hu).symm)
        . have v1:SameOrbit h7 (Sum.inr ⟨i,u⟩) (Sum.inr ⟨i,w⟩):=by
            by_cases h1:SameOrbit (H i).σ (hh i) u
            . exact (sO h7).trans ((sO h7).symm (k7 i u h1))
                (k7 i w ((sO _).trans h1 (qE heq)))
            . by_cases h2:SameOrbit (H i).σ (h8 i) u
              . exact (sO h7).trans ((sO h7).symm (k4 i u h2))
                  (k4 i w ((sO _).trans h2 (qE heq)))
              . obtain ⟨m,hm⟩:=(Z0 (H i).σ u w).mp (qE heq)
                have k6:∀n:ℕ,SameOrbit h7 (Sum.inr ⟨i,u⟩) (Sum.inr ⟨i,((H i).σ ^ n) u⟩):=by
                  intro n;induction n with
                  | zero=>simp;exact (sO h7).refl _
                  | succ n ihn=>
                    have v6:((H i).σ ^ n) u≠hh i:=fun h=>h1 ((sO _).symm ⟨n,by rw [zNC];exact h⟩)
                    have vp:(H i).σ (((H i).σ ^ n) u)≠h8 i:=fun h=>h2 ((sO _).symm ⟨(n+1:ℕ),by
                      rw [zNC,pSc,pM];exact h⟩)
                    exact (sO h7).trans ihn
                      ⟨1,by rw [zpow_one,hf i _ v6 vp,<- pM,<- pSc]⟩
                exact hm ▸ k6 m
          exact M'.m5 ((horbP _ _ hu hw).mpr v1)
    have vs:∀d:Fin (2*k),∃z:X8 k e,X9 K e Hs z/\SameOrbit h7 (Sum.inl d) z:=fun d=>by
      by_cases hr:d=rootDart K\/d=K.α (rootDart K)
      . exact ⟨Sum.inl d,hr,(sO _).refl _⟩
      . push Not at hr
        by_cases hae:d < K.α d
        . let i:=(X7 K).symm ⟨d,hr.1,hr.2,hae⟩;have vw:hp i=d:=cA Subtype.val (eA (X7 K) ⟨d,hr.1,hr.2,hae⟩);obtain ⟨du,hdu1,hdu2,hduv⟩:=(X4 (H i) (k8 i)).2.2.1;exact ⟨Sum.inr ⟨i,du⟩,show X9 K e Hs (Sum.inr ⟨i,du⟩) from ⟨hdu1,hdu2⟩,vw ▸ k7 i du ((sO _).symm (qE hduv))⟩
        . have hbi:K.α d < d:=lt_of_le_of_ne (not_lt.mp hae) (K.α_fpfree d);have kq:K.α d≠rootDart K/\K.α d≠K.α (rootDart K):=⟨fun h=>hr.2 (by rw [<- K.α_invol d,h]),fun h=>hr.1 (K.α.injective h)⟩;let i:=(X7 K).symm ⟨K.α d,kq.1,kq.2,by rwa [K.α_invol]⟩
          have vw:hg i=d:=by
            dsimp only [hg,hp];rw [show ((X7 K) i).1=K.α d from cA Subtype.val (eA (X7 K) _),K.α_invol]
          obtain ⟨dv,hdv1,hdv2,hdvv⟩:=(X4 (H i) (k8 i)).2.2.2.1;exact ⟨Sum.inr ⟨i,dv⟩,show X9 K e Hs (Sum.inr ⟨i,dv⟩) from ⟨hdv1,hdv2⟩,vw ▸ k4 i dv ((sO _).symm (qE hdvv))⟩
    let kg:Fin (2*k)->X8 k e:=fun d=>(vs d).choose;have k1:∀d,X9 K e Hs (kg d)/\SameOrbit h7 (Sum.inl d) (kg d):=fun d=>(vs d).choose_spec
    have v3:∀d₁ d₂:Fin (2*k),M'.m4 (kg d₁) (kg d₂):=fun d₁ d₂=>by
      induction K.connected d₁ d₂ with
      | refl=>exact rR
      | @tail u w _ hs ih=>
        refine rT ih ?_;rcases hs with rfl | rfl
        . by_cases hr:u=rootDart K\/u=K.α (rootDart K)
          . have hbc:X9 K e Hs (Sum.inl u):=hr
            have h1:M'.m4 (kg u) (Sum.inl u):=M'.m5
              ((horbP _ _ (k1 u).1 hbc).mpr ((sO h7).symm (k1 u).2))
            have h2:M'.m4 (Sum.inl u) (Sum.inl (K.α u)):=rS (Or.inl (hαP _ hbc).symm)
            have h3:M'.m4 (Sum.inl (K.α u)) (kg (K.α u)):=M'.m5
              ((horbP _ _ (vh _ hbc) (k1 (K.α u)).1).mpr (k1 (K.α u)).2)
            exact rT (rT h1 h2) h3
          . push Not at hr
            by_cases hae:u < K.α u
            . let i:=(X7 K).symm ⟨u,hr.1,hr.2,hae⟩;have vw:hp i=u:=cA Subtype.val (eA (X7 K) _);obtain ⟨du,hdu1,hdu2,hduv⟩:=(X4 (H i) (k8 i)).2.2.1;obtain ⟨dv,hdv1,hdv2,hdvv⟩:=(X4 (H i) (k8 i)).2.2.2.1;have kr:X9 K e Hs (Sum.inr ⟨i,du⟩):=⟨hdu1,hdu2⟩;have vi:X9 K e Hs (Sum.inr ⟨i,dv⟩):=⟨hdv1,hdv2⟩
              have h1:M'.m4 (kg u) (Sum.inr ⟨i,du⟩):=M'.m5
                ((horbP _ _ (k1 u).1 kr).mpr ((sO h7).trans
                  ((sO h7).symm (k1 u).2) (vw ▸ k7 i du ((sO _).symm (qE hduv)))))
              have h2:M'.m4 (Sum.inr ⟨i,du⟩) (Sum.inr ⟨i,dv⟩):=v7 i du dv kr vi
              have h3:M'.m4 (Sum.inr ⟨i,dv⟩) (kg (K.α u)):=M'.m5
                ((horbP _ _ vi (k1 (K.α u)).1).mpr ((sO h7).trans
                  ((sO h7).symm (by rw [<- vw];exact k4 i dv ((sO _).symm (qE hdvv))))
                  (k1 (K.α u)).2))
              exact rT (rT h1 h2) h3
            . have hbi:K.α u < u:=lt_of_le_of_ne (not_lt.mp hae) (K.α_fpfree u);have kq:K.α u≠rootDart K/\K.α u≠K.α (rootDart K):=⟨fun h=>hr.2 (by rw [<- K.α_invol u,h]),fun h=>hr.1 (K.α.injective h)⟩;let i:=(X7 K).symm ⟨K.α u,kq.1,kq.2,by rwa [K.α_invol]⟩;have vw:hp i=K.α u:=cA Subtype.val (eA (X7 K) _)
              have hag:hg i=u:=by dsimp only [hg];rw [vw,K.α_invol]
              obtain ⟨du,hdu1,hdu2,hduv⟩:=(X4 (H i) (k8 i)).2.2.1;obtain ⟨dv,hdv1,hdv2,hdvv⟩:=(X4 (H i) (k8 i)).2.2.2.1;have kr:X9 K e Hs (Sum.inr ⟨i,du⟩):=⟨hdu1,hdu2⟩;have vi:X9 K e Hs (Sum.inr ⟨i,dv⟩):=⟨hdv1,hdv2⟩
              have h1:M'.m4 (kg u) (Sum.inr ⟨i,dv⟩):=M'.m5
                ((horbP _ _ (k1 u).1 vi).mpr ((sO h7).trans
                  ((sO h7).symm (k1 u).2) (hag ▸ k4 i dv ((sO _).symm (qE hdvv)))))
              have h2:M'.m4 (Sum.inr ⟨i,dv⟩) (Sum.inr ⟨i,du⟩):=v7 i dv du vi kr
              have h3:M'.m4 (Sum.inr ⟨i,du⟩) (kg (K.α u)):=M'.m5
                ((horbP _ _ kr (k1 (K.α u)).1).mpr ((sO h7).trans
                  ((sO h7).symm (vw ▸ k7 i du ((sO _).symm (qE hduv))))
                  (k1 (K.α u)).2))
              exact rT (rT h1 h2) h3
        . exact M'.m5 ((horbP _ _ (k1 u).1 (k1 (K.σ u)).1).mpr
            ((sO h7).trans ((sO h7).symm (k1 u).2)
              ((sO h7).trans (kc u) (k1 (K.σ u)).2)))
    have vd:∀z,X9 K e Hs z->M'.m4 (kg (rootDart K)) z:=fun z hz=>by
      rcases z with d | ⟨i,y⟩
      . exact rT (v3 (rootDart K) d)
          (M'.m5 ((horbP _ _ (k1 d).1 hz).mpr ((sO h7).symm (k1 d).2)))
      . obtain ⟨du,hdu1,hdu2,hduv⟩:=(X4 (H i) (k8 i)).2.2.1;have kr:X9 K e Hs (Sum.inr ⟨i,du⟩):=⟨hdu1,hdu2⟩;have h1:M'.m4 (kg (rootDart K)) (kg (hp i)):=v3 _ _
        have h2:M'.m4 (kg (hp i)) (Sum.inr ⟨i,du⟩):=M'.m5
          ((horbP _ _ (k1 (hp i)).1 kr).mpr ((sO h7).trans
            ((sO h7).symm (k1 (hp i)).2) (k7 i du ((sO _).symm (qE hduv)))))
        exact rT (rT h1 h2) (v7 i du y kr hz)
    exact rT (M'.m7.iseqv.symm (vd x hx)) (vd y hy)
  let v2:=hl.mo vy (X9 K e Hs) vh (fun x _=>km x)
    (Sum.inl (rootDart K)) (Or.inl rfl) vu
  have kn:∀(x:Xa K e Hs) (d:Fin (2*k)),
      Xd K e Hs x=some d->SameOrbit h7 (Sum.inl d) x.1:=fun x d hx=>by
    rcases x with ⟨d' | ⟨i,y⟩,hkeep⟩
    . simp only [Xd,Option.some.injEq] at hx;subst hx;exact (sO _).refl _
    . simp only [Xd] at hx;split_ifs at hx with h1 h2 <;> cases hx
      . exact k7 i y h1
      . exact k4 i y h2
  have k9:∀d:Fin (2*k),(X9 K e Hs (ho (Sum.inl d))/\∀(h:X9 K e Hs (ho (Sum.inl d))),Xd K e Hs ⟨ho (Sum.inl d),h⟩=some d)\/
      (¬ X9 K e Hs (ho (Sum.inl d))/\X9 K e Hs (h7 (ho (Sum.inl d)))/\
        ∀(h:X9 K e Hs (h7 (ho (Sum.inl d)))),Xd K e Hs ⟨h7 (ho (Sum.inl d)),h⟩=some d):=fun d=>by
    by_cases hr:d=rootDart K\/d=K.α (rootDart K)
    . left
      have vm:¬ ∃i ∈ univ,hg i=d:=fun ⟨i,_,hi⟩=>by
        rcases hr with rfl | rfl;exact (kj i).1 hi;exact (kj i).2 hi
      have h1:ho (Sum.inl d)=Sum.inl d:=by simp only [ho,k2,Equiv.coe_fn_mk,h9,dif_neg vm]
      refine ⟨by rw [h1];exact hr,fun h=>?_⟩;simp only [Xd,h1]
    . right;push Not at hr
      by_cases hae:d < K.α d
      . let i:=(X7 K).symm ⟨d,hr.1,hr.2,hae⟩;have vw:hp i=d:=cA Subtype.val (eA (X7 K) _);have vm:¬ ∃j ∈ univ,hg j=d:=fun ⟨j,_,hj⟩=>kd i j (vw.trans hj.symm)
        have h1:ho (Sum.inl d)=Sum.inl d:=by simp only [ho,k2,Equiv.coe_fn_mk,h9,dif_neg vm]
        have h2:h7 (ho (Sum.inl d))=Sum.inr ⟨i,(H i).σ (hh i)⟩:=by rw [h1,<- vw,kz i]
        have vo:(H i).σ (hh i)≠h8 i:=fun h=>(k8 i).2.1 (hh i) (qS ⟨1,by simpa using h⟩);have vq:X9 K e Hs (Sum.inr ⟨i,(H i).σ (hh i)⟩):=⟨(ka i).1,vo⟩
        refine ⟨by rw [h1];exact fun h=>by rcases h with h | h;exact hr.1 h;exact hr.2 h,by rw [h2];exact vq,fun h=>?_⟩
        dsimp only [Xd];rw [h2];dsimp only;rw [if_pos (show SameOrbit (H i).σ (hh i) ((H i).σ (hh i)) from ⟨1,by simp⟩)];exact cA some vw
      . have hbi:K.α d < d:=lt_of_le_of_ne (not_lt.mp hae) (K.α_fpfree d);have kq:K.α d≠rootDart K/\K.α d≠K.α (rootDart K):=⟨fun h=>hr.2 (by rw [<- K.α_invol d,h]),fun h=>hr.1 (K.α.injective h)⟩;let i:=(X7 K).symm ⟨K.α d,kq.1,kq.2,by rwa [K.α_invol]⟩
        have hag:hg i=d:=by
          dsimp only [hg,hp];rw [show ((X7 K) i).1=K.α d from cA Subtype.val (eA (X7 K) _),K.α_invol]
        have h1:ho (Sum.inl d)=Sum.inr ⟨i,h8 i⟩:=by rw [<- hag,kh i]
        have h2:h7 (ho (Sum.inl d))=Sum.inr ⟨i,(H i).σ (h8 i)⟩:=by rw [h1,kl i]
        have ha2:(H i).σ (h8 i)≠hh i:=fun h=>(k8 i).2.1 (hh i) (qS ((sO _).symm ⟨1,by simpa using h⟩));have vq:X9 K e Hs (Sum.inr ⟨i,(H i).σ (h8 i)⟩):=⟨ha2,(ka i).2⟩;refine ⟨by rw [h1];exact fun h=>h.2 rfl,by rw [h2];exact vq,fun h=>?_⟩
        have vv:¬ SameOrbit (H i).σ (hh i) ((H i).σ (h8 i)):=fun v1=>
          (k8 i).2.1 (hh i) (qS ((sO _).trans v1
            ⟨-1,by change (H i).σ.symm ((H i).σ (h8 i))=h8 i;simp⟩))
        dsimp only [Xd];rw [h2];dsimp only;rw [if_neg vv,if_pos (show SameOrbit (H i).σ (h8 i) ((H i).σ (h8 i)) from ⟨1,by simp⟩)];exact cA some hag
  refine ⟨v2.1,v2.2.2.1,fun d hd=>v2.2.1 ⟨Sum.inl d,hd⟩,fun i y hy=>v2.2.1 ⟨Sum.inr ⟨i,y⟩,hy⟩,?_,?_,?_,?_,?_,?_,?_⟩
  ·
    intro ham ha8 d₁ d₂ vz vc;rw [v2.2.2.2.1];have h1:=kn ham d₁ vz;have h2:=kn ha8 d₂ vc;constructor
    . intro v1;have hbg:SameOrbit h7 (Sum.inl d₁) (Sum.inl d₂):=(sO h7).trans h1 ((sO h7).trans v1 ((sO h7).symm h2));obtain ⟨z,hz⟩:=hbg;have ha3:U d₁ (Sum.inl d₂):=hz ▸ (vt d₁ z (Sum.inl d₁)).mp ((sO K.σ).refl d₁);exact ha3
    . intro hKorb
      have hbg:SameOrbit h7 (Sum.inl d₁) (Sum.inl d₂):=by
        obtain ⟨m,hm⟩:=(Z0 K.σ d₁ d₂).mp hKorb
        have k6:∀n:ℕ,SameOrbit h7 (Sum.inl d₁) (Sum.inl ((K.σ ^ n) d₁)):=by
          intro n;induction n with
          | zero=>simp;exact (sO h7).refl _
          | succ n ihn=>rw [pSc,pM];exact (sO h7).trans ihn (kc _)
        exact hm ▸ k6 m
      exact (sO h7).trans ((sO h7).symm h1) ((sO h7).trans hbg h2)
  ·
    intro ham ha8 d₁ vz vc v1;rw [v2.2.2.2.1] at v1;have h1:=(sO h7).trans (kn ham d₁ vz) v1;obtain ⟨z,hz⟩:=h1;have ha3:U d₁ ha8.1:=hz ▸ (vt d₁ z (Sum.inl d₁)).mp ((sO K.σ).refl d₁);rcases ha8 with ⟨d' | ⟨i,y⟩,hkeep⟩
    . simp [Xd] at vc
    . simp only [Xd] at vc;split_ifs at vc with h1 h2;rcases ha3 with ⟨_,ha⟩ | ⟨_,hb⟩;exact h1 ha;exact h2 hb
  ·
    intro hn ha9 ku hal h₁ h₂ hnone;simp only [Xd] at hnone;split_ifs at hnone with vv hnr2;change ¬ SameOrbit (H hn).σ (hh hn) ku at vv;change ¬ SameOrbit (H hn).σ (h8 hn) ku at hnr2;rw [v2.2.2.2.1]
    let W:X8 k e->Prop:=fun z=>
      match z with
      | Sum.inl _=>False
      | Sum.inr ⟨j,w⟩=>∃heq:hn=j,SameOrbit (H hn).σ ku (heq ▸ w)
    have haj:∀z,W z↔W (h7 z):=fun z=>by
      constructor
      . intro hz;rcases z with _ | ⟨j,w⟩
        . exact False.elim hz
        . obtain ⟨rfl,hw⟩:=hz;have hb9:w≠hh hn:=fun h=>vv ((sO _).symm (by rw [<- h];exact hw))
          have hb8:(H hn).σ w≠h8 hn:=fun h=>hnr2 ((sO _).symm
            ((sO _).trans hw ⟨1,by simpa using h⟩))
          rw [hf hn w hb9 hb8];exact ⟨rfl,(sO _).trans hw ⟨1,by simp⟩⟩
      . intro hz
        have ha4:∀w,SameOrbit (H hn).σ ku w->h7 (Sum.inr ⟨hn,(H hn).σ⁻¹ w⟩)=Sum.inr ⟨hn,w⟩:=fun w hw=>by
          have h1:(H hn).σ⁻¹ w≠hh hn:=fun h=>vv ((sO _).symm
            ((sO _).trans hw ⟨-1,by simpa using h⟩))
          have h2:(H hn).σ ((H hn).σ⁻¹ w)=w:=by change (H hn).σ ((H hn).σ.symm w)=w;simp
          have h3:(H hn).σ ((H hn).σ⁻¹ w)≠h8 hn:=by
            rw [h2];exact fun h=>hnr2 ((sO _).symm (by rw [<- h];exact hw))
          rw [hf hn _ h1 h3,h2]
        rcases hsz:h7 z with _ | ⟨j,w⟩
        . rw [hsz] at hz;exact False.elim hz
        . rw [hsz] at hz;obtain ⟨rfl,hw⟩:=hz;have hb7:z=Sum.inr ⟨hn,(H hn).σ⁻¹ w⟩:=h7.injective (hsz.trans (ha4 w hw).symm);rw [hb7];exact ⟨rfl,(sO _).trans hw ⟨-1,by simp⟩⟩
    have hah:∀(z:ℤ) x,W x↔W ((h7 ^ z) x):=fun z=>by
      induction z using Int.induction_on with
      | zero=>intro x;simp
      | succ m ih=>intro x;rw [add_comm,zpow_add,zpow_one,pM];exact (ih x).trans (haj _)
      | pred m ih=>
        intro x;rw [sub_eq_add_neg,add_comm,zpow_add,zpow_neg_one,pM]
        have ha4:∀u,W u↔W (h7⁻¹ u):=fun u=>by
          have h1:=haj (h7⁻¹ u);have h2:h7 (h7⁻¹ u)=u:=by change h7 (h7.symm u)=u;simp
          rw [h2] at h1;exact h1.symm
        exact (ih x).trans (ha4 _)
    constructor
    . rintro ⟨z,hz⟩;have hbj:(h7 ^ z) (Sum.inr ⟨hn,ku⟩)=Sum.inr ⟨ha9,hal⟩:=hz;have ha3:W (Sum.inr ⟨ha9,hal⟩):=hbj ▸ (hah z (Sum.inr ⟨hn,ku⟩)).mp ⟨rfl,(sO _).refl _⟩;exact ha3
    . rintro ⟨rfl,v1⟩;obtain ⟨m,hm⟩:=(Z0 (H hn).σ ku hal).mp v1
      have k6:∀n:ℕ,SameOrbit h7 (Sum.inr ⟨hn,ku⟩) (Sum.inr ⟨hn,((H hn).σ ^ n) ku⟩):=by
        intro n;induction n with
        | zero=>simp;exact (sO h7).refl _
        | succ n ihn=>
          have hb9:((H hn).σ ^ n) ku≠hh hn:=fun h=>vv ((sO _).symm ⟨n,by rw [zNC];exact h⟩)
          have hb8:(H hn).σ (((H hn).σ ^ n) ku)≠h8 hn:=fun h=>hnr2 ((sO _).symm
            ⟨(n+1:ℕ),by rw [zNC,pSc,pM];exact h⟩)
          exact (sO h7).trans ihn
            ⟨1,by rw [zpow_one,hf hn _ hb9 hb8,<- pM,<- pSc]⟩
      exact hm ▸ k6 m
  ·
    intro i y h hy1 hy2;have hσ1:(H i).σ y≠hh i:=fun h1=>hy1 ((H i).σ.injective (h1.trans (eA (H i).σ _).symm));have hσ2:(H i).σ y≠h8 i:=fun h1=>hy2 ((H i).σ.injective (h1.trans (eA (H i).σ _).symm));have k6:h7 (Sum.inr ⟨i,y⟩)=Sum.inr ⟨i,(H i).σ y⟩:=hf i y h.1 hσ2;have haf:X9 K e Hs (Sum.inr ⟨i,(H i).σ y⟩):=⟨hσ1,hσ2⟩
    have ko:=v2.2.2.2.2 ⟨Sum.inr ⟨i,y⟩,h⟩ 1 Nat.zero_lt_one (by simpa [hl,k6] using haf) (fun j h1 h2=>by omega)
    simpa [hl,k6] using ko
  ·
    intro d hd
    have vm:¬ ∃i ∈ univ,hp i=d:=fun ⟨i,_,hi⟩=>by
      rcases hd with rfl | rfl;exact (kt i).1 hi;exact (kt i).2 hi
    have h1:h7 (Sum.inl d)=ho (Sum.inl (K.σ d)):=by
      simp only [h7,pM,kf,k3,Equiv.coe_fn_mk,hc,dif_neg vm];rfl
    rcases k9 (K.σ d) with ⟨hb2,hs1⟩ | ⟨vn,hk2,hs2⟩
    . have ko:=v2.2.2.2.2 ⟨Sum.inl d,hd⟩ 1 Nat.zero_lt_one (by simpa [hl,h1] using hb2) (fun j h1' h2'=>by omega)
      have heq:v2.1.σ ⟨Sum.inl d,hd⟩=⟨ho (Sum.inl (K.σ d)),hb2⟩:=sE (by simpa [hl,h1] using ko);rw [heq];exact hs1 hb2
    . have ko:=v2.2.2.2.2 ⟨Sum.inl d,hd⟩ 2 (by omega)
        (by change X9 K e Hs ((h7 ^ 2) (Sum.inl d));rw [pow_two,pM,h1];exact hk2)
        (fun j hj1 hj2=>by
          have hj:j=1:=by omega
          subst hj;change ¬ X9 K e Hs ((h7 ^ 1) (Sum.inl d));rw [pow_one,h1];exact vn)
      have heq:v2.1.σ ⟨Sum.inl d,hd⟩=⟨h7 (ho (Sum.inl (K.σ d))),hk2⟩:=sE (by
        rw [ko];change (h7 ^ 2) (Sum.inl d)=_;rw [pow_two,pM,h1])
      rw [heq];exact hs2 hk2
  ·
    intro i h;have h1:h7 (Sum.inr ⟨i,(H i).σ⁻¹ (hh i)⟩)=Sum.inr ⟨i,hh i⟩:=v0 i
    have h2:h7 (Sum.inr ⟨i,hh i⟩)=ho (Sum.inl (K.σ (hp i))):=by
      simp only [h7,pM,kf,k3,Equiv.coe_fn_mk,hc,Finset.mem_univ,and_self,↓reduceIte];rfl
    have vn:¬ X9 K e Hs (Sum.inr ⟨i,hh i⟩):=fun hk=>hk.1 rfl;rcases k9 (K.σ (hp i)) with ⟨hk2,hs2⟩ | ⟨hnk2,hk3,hs3⟩
    . have ko:=v2.2.2.2.2 ⟨Sum.inr ⟨i,(H i).σ⁻¹ (hh i)⟩,h⟩ 2 (by omega)
        (by change X9 K e Hs ((h7 ^ 2) _);rw [pow_two,pM,h1,h2];exact hk2)
        (fun j hj1 hj2=>by
          have hj:j=1:=by omega
          subst hj;change ¬ X9 K e Hs ((h7 ^ 1) _);rw [pow_one,h1];exact vn)
      have heq:v2.1.σ ⟨Sum.inr ⟨i,(H i).σ⁻¹ (hh i)⟩,h⟩=⟨ho (Sum.inl (K.σ (hp i))),hk2⟩:=sE (by
        rw [ko];change (h7 ^ 2) _=_;rw [pow_two,pM,h1,h2])
      rw [heq];exact hs2 hk2
    . have vg:∀z,(h7 ^ 3) z=h7 (h7 (h7 z)):=fun z=>by
        rw [show (3:ℕ)=1+1+1 by rfl,pow_add,pow_add,pow_one];rfl
      have ko:=v2.2.2.2.2 ⟨Sum.inr ⟨i,(H i).σ⁻¹ (hh i)⟩,h⟩ 3 (by omega)
        (by change X9 K e Hs ((h7 ^ 3) _);rw [vg,h1,h2];exact hk3)
        (fun j hj1 hj2=>by
          have hj:j=1\/j=2:=by omega
          rcases hj with rfl | rfl
          . change ¬ X9 K e Hs ((h7 ^ 1) _);rw [pow_one,h1];exact vn
          . change ¬ X9 K e Hs ((h7 ^ 2) _);rw [pow_two,pM,h1,h2];exact hnk2)
      have heq:v2.1.σ ⟨Sum.inr ⟨i,(H i).σ⁻¹ (hh i)⟩,h⟩=⟨h7 (ho (Sum.inl (K.σ (hp i)))),hk3⟩:=sE (by
        rw [ko];change (h7 ^ 3) _=_;rw [vg,h1,h2])
      rw [heq];exact hs3 hk3
  ·
    intro i h;have h1:h7 (Sum.inr ⟨i,(H i).σ⁻¹ (h8 i)⟩)=Sum.inl (hg i):=kb i;have vm:¬ ∃j ∈ univ,hp j=hg i:=fun ⟨j,_,hj⟩=>kd j i hj
    have h2:h7 (Sum.inl (hg i))=ho (Sum.inl (K.σ (hg i))):=by
      simp only [h7,pM,kf,k3,Equiv.coe_fn_mk,hc,dif_neg vm];rfl
    have vn:¬ X9 K e Hs (Sum.inl (hg i)):=fun hk=>by
      rcases hk with hk | hk;exact (kj i).1 hk;exact (kj i).2 hk
    rcases k9 (K.σ (hg i)) with ⟨hk2,hs2⟩ | ⟨hnk2,hk3,hs3⟩
    . have ko:=v2.2.2.2.2 ⟨Sum.inr ⟨i,(H i).σ⁻¹ (h8 i)⟩,h⟩ 2 (by omega)
        (by change X9 K e Hs ((h7 ^ 2) _);rw [pow_two,pM,h1,h2];exact hk2)
        (fun j hj1 hj2=>by
          have hj:j=1:=by omega
          subst hj;change ¬ X9 K e Hs ((h7 ^ 1) _);rw [pow_one,h1];exact vn)
      have heq:v2.1.σ ⟨Sum.inr ⟨i,(H i).σ⁻¹ (h8 i)⟩,h⟩=⟨ho (Sum.inl (K.σ (hg i))),hk2⟩:=sE (by
        rw [ko];change (h7 ^ 2) _=_;rw [pow_two,pM,h1,h2])
      rw [heq];exact hs2 hk2
    . have vg:∀z,(h7 ^ 3) z=h7 (h7 (h7 z)):=fun z=>by
        rw [show (3:ℕ)=1+1+1 by rfl,pow_add,pow_add,pow_one];rfl
      have ko:=v2.2.2.2.2 ⟨Sum.inr ⟨i,(H i).σ⁻¹ (h8 i)⟩,h⟩ 3 (by omega)
        (by change X9 K e Hs ((h7 ^ 3) _);rw [vg,h1,h2];exact hk3)
        (fun j hj1 hj2=>by
          have hj:j=1\/j=2:=by omega
          rcases hj with rfl | rfl
          . change ¬ X9 K e Hs ((h7 ^ 1) _);rw [pow_one,h1];exact vn
          . change ¬ X9 K e Hs ((h7 ^ 2) _);rw [pow_two,pM,h1,h2];exact hnk2)
      have heq:v2.1.σ ⟨Sum.inr ⟨i,(H i).σ⁻¹ (h8 i)⟩,h⟩=⟨h7 (ho (Sum.inl (K.σ (hg i)))),hk3⟩:=sE (by
        rw [ko];change (h7 ^ 3) _=_;rw [vg,h1,h2])
      rw [heq];exact hs3 hk3
private noncomputable def Xg {k:ℕ} (K:LM k) (hK:I3C K)
    (e:Fin (k - 1)->ℕ) (Hs:∀i:Fin (k - 1),{x:RM (e i+2) // IBQ x}) :
    { A:Zh (Xa K e Hs) // Xe K e Hs A }:=
  ⟨(Xf K hK e Hs).choose,(Xf K hK e Hs).choose_spec⟩
private lemma Xh {k:ℕ} (K:LM k) (e:Fin (k - 1)->ℕ)
    (Hs:∀i:Fin (k - 1),{x:RM (e i+2) // IBQ x})
    (d:Fin (2*k)):∃x:Xa K e Hs,Xd K e Hs x=some d:=by
  classical
  by_cases hr:d=rootDart K\/d=K.α (rootDart K)
  . exact ⟨⟨Sum.inl d,hr⟩,rfl⟩
  . push Not at hr
    by_cases h9:d < K.α d
    . let i:=(X7 K).symm ⟨d,hr.1,hr.2,h9⟩;have ha:(X7 K i).1=d:=cA Subtype.val (eA (X7 K) _);obtain ⟨du,hdu1,hdu2,hduv⟩:=(X4 (Hs i).1.out (Xc (Hs i))).2.2.1;refine ⟨⟨Sum.inr ⟨i,du⟩,⟨hdu1,hdu2⟩⟩,?_⟩;dsimp only [Xd];rw [if_pos ((sO _).symm (qE hduv)),ha]
    . have hgt:K.α d < d:=lt_of_le_of_ne (not_lt.mp h9) (K.α_fpfree d);have h7:K.α d≠rootDart K/\K.α d≠K.α (rootDart K):=⟨fun h=>hr.2 (by rw [<- K.α_invol d,h]),fun h=>hr.1 (K.α.injective h)⟩;let i:=(X7 K).symm ⟨K.α d,h7.1,h7.2,by rwa [K.α_invol]⟩
      have h8:K.α (X7 K i).1=d:=by
        rw [show (X7 K i).1=K.α d from cA Subtype.val (eA (X7 K) _),K.α_invol]
      obtain ⟨dv,hdv1,hdv2,hdvv⟩:=(X4 (Hs i).1.out (Xc (Hs i))).2.2.2.1
      have hnr:¬ SameOrbit (Hs i).1.out.σ (rootDart (Hs i).1.out) dv:=fun h=>
        (Xc (Hs i)).2.1 (rootDart (Hs i).1.out)
          (qS ((sO _).trans h (qE hdvv)))
      refine ⟨⟨Sum.inr ⟨i,dv⟩,⟨hdv1,hdv2⟩⟩,?_⟩;dsimp only [Xd];rw [if_neg hnr,if_pos ((sO _).symm (qE hdvv)),h8]
private lemma Xi {k m:ℕ} (K:LM k) (hK:I3C K)
    (e:Fin (k - 1)->ℕ) (Hs:∀i:Fin (k - 1),{x:RM (e i+2) // IBQ x})
    (N:LM m) (φ:Xa K e Hs ≃ Fin (2*m))
    (hf:∀x,φ ((Xg K hK e Hs).1.α x)=N.α (φ x))
    (h9:∀x,φ ((Xg K hK e Hs).1.σ x)=N.σ (φ x)) :
    ∀d:Fin (2*m),vertexOf N d≠vertexOf N (N.α d):=by
  classical
  let S:=Xg K hK e Hs
  have h8:∀x y:Xa K e Hs,SameOrbit N.σ (φ x) (φ y)↔SameOrbit S.1.σ x y:=fun x y=>by
    constructor
    . rintro ⟨z,hz⟩;exact ⟨z,φ.injective (by rw [Q7 φ S.1.σ N.σ h9,hz])⟩
    . rintro ⟨z,hz⟩;exact ⟨z,by rw [<- Q7 φ S.1.σ N.σ h9,hz]⟩
  intro d hloop;let x:=φ.symm d;have hx:φ x=d:=φ.apply_symm_apply d;rw [<- hx,<- hf] at hloop;have h7:SameOrbit S.1.σ x (S.1.α x):=(h8 x (S.1.α x)).mp (qE hloop);rcases hx1:x with ⟨a | ⟨i,y⟩,hkeep⟩
  . have hα1:(S.1.α ⟨Sum.inl a,hkeep⟩).1=Sum.inl (K.α a):=S.2.2.1 a hkeep;have hh:Xd K e Hs ⟨Sum.inl a,hkeep⟩=some a:=rfl
    have hg:Xd K e Hs (S.1.α ⟨Sum.inl a,hkeep⟩)=some (K.α a):=by
      dsimp only [Xd];rw [hα1]
    rw [hx1] at h7;exact hK.2.1 a (qS ((S.2.2.2.2.1 _ _ a (K.α a) hh hg).mp h7))
  . have hα1:(S.1.α ⟨Sum.inr ⟨i,y⟩,hkeep⟩).1=Sum.inr ⟨i,(Hs i).1.out.α y⟩:=S.2.2.2.1 i y hkeep;rw [hx1] at h7;have hc:=Xc (Hs i)
    cases hsk1:Xd K e Hs ⟨Sum.inr ⟨i,y⟩,hkeep⟩ with
    | none=>
      have hb:S.1.α ⟨Sum.inr ⟨i,y⟩,hkeep⟩=⟨Sum.inr ⟨i,(Hs i).1.out.α y⟩,hα1 ▸ (S.1.α ⟨Sum.inr ⟨i,y⟩,hkeep⟩).2⟩:=sE hα1;rw [hb] at h7;obtain ⟨_,horbH⟩:=(S.2.2.2.2.2.2.1 i i y ((Hs i).1.out.α y) hkeep _ hsk1).mp h7;exact hc.2.1 y (qS horbH)
    | some d₁=>
      cases hsk2:Xd K e Hs (S.1.α ⟨Sum.inr ⟨i,y⟩,hkeep⟩) with
      | none=>exact S.2.2.2.2.2.1 _ _ d₁ hsk1 hsk2 h7
      | some d₂=>
        have ha:SameOrbit K.σ d₁ d₂:=(S.2.2.2.2.1 _ _ d₁ d₂ hsk1 hsk2).mp h7;dsimp only [Xd] at hsk1 hsk2;rw [hα1] at hsk2;dsimp only at hsk2
        split_ifs at hsk1 with h1 h2
        . split_ifs at hsk2 with h3 h4
          . exact hc.2.1 y (qS ((sO _).trans ((sO _).symm h1) h3))
          . cases hsk1;cases hsk2;exact hK.2.1 (X7 K i).1 (qS ha)
        . split_ifs at hsk2 with h3 h4
          . cases hsk1;cases hsk2
            exact hK.2.1 (X7 K i).1 (qS ((sO _).symm ha))
          . exact hc.2.1 y (qS ((sO _).trans ((sO _).symm h2) h4))
private noncomputable def Xj {k m:ℕ} (K:LM k) (hK:I3C K)
    (e:Fin (k - 1)->ℕ) (Hs:∀i:Fin (k - 1),{x:RM (e i+2) // IBQ x})
    (N:LM m) (φ:Xa K e Hs ≃ Fin (2*m))
    (h7:∀x,φ ((Xg K hK e Hs).1.σ x)=N.σ (φ x)):Vertex K->Vertex N:=
  Quotient.lift (fun d=>vertexOf N (φ (Xh K e Hs d).choose)) (fun d₁ d₂ h=>by
    let S:=Xg K hK e Hs
    have h8:SameOrbit S.1.σ (Xh K e Hs d₁).choose (Xh K e Hs d₂).choose:=
      (S.2.2.2.2.1 _ _ d₁ d₂ (Xh K e Hs d₁).choose_spec
        (Xh K e Hs d₂).choose_spec).mpr h
    obtain ⟨z,hz⟩:=h8;exact qS ⟨z,by rw [<- Q7 φ S.1.σ N.σ h7,hz]⟩)
private lemma Xk {k m:ℕ} (K:LM k) (hK:I3C K)
    (e:Fin (k - 1)->ℕ) (Hs:∀i:Fin (k - 1),{x:RM (e i+2) // IBQ x})
    (N:LM m) (φ:Xa K e Hs ≃ Fin (2*m))
    (h8:∀x,φ ((Xg K hK e Hs).1.σ x)=N.σ (φ x)) :
    Function.Injective (Xj K hK e Hs N φ h8)/\
    (∀(x:Xa K e Hs) (d:Fin (2*k)),Xd K e Hs x=some d->Xj K hK e Hs N φ h8 (vertexOf K d)=vertexOf N (φ x))/\
    (∀(x:Xa K e Hs) (v:Vertex K),
      Xd K e Hs x=none->Xj K hK e Hs N φ h8 v≠vertexOf N (φ x)):=by
  let S:=Xg K hK e Hs
  have h7:∀x y:Xa K e Hs,SameOrbit N.σ (φ x) (φ y)↔SameOrbit S.1.σ x y:=fun x y=>by
    constructor
    . rintro ⟨z,hz⟩;exact ⟨z,φ.injective (by rw [Q7 φ S.1.σ N.σ h8,hz])⟩
    . rintro ⟨z,hz⟩;exact ⟨z,by rw [<- Q7 φ S.1.σ N.σ h8,hz]⟩
  refine ⟨?_,?_,?_⟩
  . intro u v huv
    induction u using Quotient.ind with | _ d₁=>
    induction v using Quotient.ind with | _ d₂=>
    have h1:SameOrbit S.1.σ (Xh K e Hs d₁).choose (Xh K e Hs d₂).choose:=(h7 _ _).mp (qE huv)
    exact qS ((S.2.2.2.2.1 _ _ d₁ d₂ (Xh K e Hs d₁).choose_spec
      (Xh K e Hs d₂).choose_spec).mp h1)
  . intro x d hx;have h1:SameOrbit S.1.σ (Xh K e Hs d).choose x:=(S.2.2.2.2.1 _ _ d d (Xh K e Hs d).choose_spec hx).mpr ((sO K.σ).refl d);exact qS ((h7 _ _).mpr h1)
  . intro x v hnone heq
    induction v using Quotient.ind with | _ d=>
    have h1:SameOrbit S.1.σ (Xh K e Hs d).choose x:=(h7 _ _).mp (qE heq);exact S.2.2.2.2.2.1 _ _ d (Xh K e Hs d).choose_spec hnone h1
private noncomputable def Xl {k m:ℕ} (K:LM k) (hK:I3C K)
    (e:Fin (k - 1)->ℕ) (Hs:∀i:Fin (k - 1),{x:RM (e i+2) // IBQ x})
    (N:LM m) (φ:Xa K e Hs ≃ Fin (2*m))
    (h9:∀x,φ ((Xg K hK e Hs).1.σ x)=N.σ (φ x))
    (i:Fin (k - 1)):Vertex (Hs i).1.out->Vertex N:=
  open Classical in
  Quotient.lift (fun y=>
    if h1:SameOrbit (Hs i).1.out.σ (rootDart (Hs i).1.out) y then
      Xj K hK e Hs N φ h9 (vertexOf K (X7 K i).1)
    else if h2:SameOrbit (Hs i).1.out.σ ((Hs i).1.out.α (rootDart (Hs i).1.out)) y then
      Xj K hK e Hs N φ h9 (vertexOf K (K.α (X7 K i).1))
    else
      vertexOf N (φ ⟨Sum.inr ⟨i,y⟩,⟨fun h=>h1 (h ▸ (sO _).refl _),fun h=>h2 (h ▸ (sO _).refl _)⟩⟩))
    (fun h7 h8 hy=>by
      let S:=Xg K hK e Hs;have hb:SameOrbit (Hs i).1.out.σ (rootDart (Hs i).1.out) h7↔SameOrbit (Hs i).1.out.σ (rootDart (Hs i).1.out) h8:=⟨fun h=>(sO _).trans h hy,fun h=>(sO _).trans h ((sO _).symm hy)⟩;have ha:SameOrbit (Hs i).1.out.σ ((Hs i).1.out.α (rootDart (Hs i).1.out)) h7↔SameOrbit (Hs i).1.out.σ ((Hs i).1.out.α (rootDart (Hs i).1.out)) h8:=⟨fun h=>(sO _).trans h hy,fun h=>(sO _).trans h ((sO _).symm hy)⟩
      by_cases h1:SameOrbit (Hs i).1.out.σ (rootDart (Hs i).1.out) h7
      . rw [dif_pos h1,dif_pos (hb.mp h1)]
      . rw [dif_neg h1,dif_neg (mt hb.mpr h1)]
        by_cases h2:SameOrbit (Hs i).1.out.σ ((Hs i).1.out.α (rootDart (Hs i).1.out)) h7
        . rw [dif_pos h2,dif_pos (ha.mp h2)]
        . rw [dif_neg h2,dif_neg (mt ha.mpr h2)];have hf:X9 K e Hs (Sum.inr ⟨i,h7⟩):=⟨fun h=>h1 (h ▸ (sO _).refl _),fun h=>h2 (h ▸ (sO _).refl _)⟩;have hh:X9 K e Hs (Sum.inr ⟨i,h8⟩):=⟨fun h=>mt hb.mpr h1 (h ▸ (sO _).refl _),fun h=>mt ha.mpr h2 (h ▸ (sO _).refl _)⟩
          have hc:Xd K e Hs ⟨Sum.inr ⟨i,h7⟩,hf⟩=none:=by
            dsimp only [Xd];rw [if_neg h1,if_neg h2]
          have hg:SameOrbit S.1.σ ⟨Sum.inr ⟨i,h7⟩,hf⟩ ⟨Sum.inr ⟨i,h8⟩,hh⟩:=(S.2.2.2.2.2.2.1 i i h7 h8 hf hh hc).mpr ⟨rfl,hy⟩;obtain ⟨z,hz⟩:=hg;exact qS ⟨z,by rw [<- Q7 φ S.1.σ N.σ h9,hz]⟩)
private lemma Xm {k m:ℕ} (K:LM k) (hK:I3C K)
    (e:Fin (k - 1)->ℕ) (Hs:∀i:Fin (k - 1),{x:RM (e i+2) // IBQ x})
    (N:LM m) (φ:Xa K e Hs ≃ Fin (2*m))
    (hq:∀x,φ ((Xg K hK e Hs).1.α x)=N.α (φ x))
    (h7:∀x,φ ((Xg K hK e Hs).1.σ x)=N.σ (φ x)) :
    (∀i,Function.Injective (Xl K hK e Hs N φ h7 i))/\
    (∀i,Xl K hK e Hs N φ h7 i (vertexOf (Hs i).1.out (rootDart (Hs i).1.out))=Xj K hK e Hs N φ h7 (vertexOf K (X7 K i).1))/\
    (∀i,Xl K hK e Hs N φ h7 i (vertexOf (Hs i).1.out ((Hs i).1.out.α (rootDart (Hs i).1.out)))=Xj K hK e Hs N φ h7 (vertexOf K (K.α (X7 K i).1)))/\
    (∀i y (hy:X9 K e Hs (Sum.inr ⟨i,y⟩)),Xl K hK e Hs N φ h7 i (vertexOf (Hs i).1.out y)=vertexOf N (φ ⟨Sum.inr ⟨i,y⟩,hy⟩))/\
    (∀i j (u:Vertex (Hs i).1.out) (v:Vertex (Hs j).1.out),u≠vertexOf (Hs i).1.out (rootDart (Hs i).1.out)->u≠vertexOf (Hs i).1.out ((Hs i).1.out.α (rootDart (Hs i).1.out))->Xl K hK e Hs N φ h7 i u=Xl K hK e Hs N φ h7 j v->i=j)/\
    (∀i (u:Vertex (Hs i).1.out) (v:Vertex K),u≠vertexOf (Hs i).1.out (rootDart (Hs i).1.out)->u≠vertexOf (Hs i).1.out ((Hs i).1.out.α (rootDart (Hs i).1.out))->Xl K hK e Hs N φ h7 i u≠Xj K hK e Hs N φ h7 v)/\
    (∀i (u v:Vertex (Hs i).1.out),(underlyingGraph (Hs i).1.out).Adj u v->¬ ((u=vertexOf (Hs i).1.out (rootDart (Hs i).1.out)/\v=vertexOf (Hs i).1.out ((Hs i).1.out.α (rootDart (Hs i).1.out)))\/(u=vertexOf (Hs i).1.out ((Hs i).1.out.α (rootDart (Hs i).1.out))/\v=vertexOf (Hs i).1.out (rootDart (Hs i).1.out)))->
      (underlyingGraph N).Adj (Xl K hK e Hs N φ h7 i u) (Xl K hK e Hs N φ h7 i v)):=by
  classical
  let S:=Xg K hK e Hs
  have hh:∀x y:Xa K e Hs,SameOrbit N.σ (φ x) (φ y)↔SameOrbit S.1.σ x y:=fun x y=>by
    constructor
    . rintro ⟨z,hz⟩;exact ⟨z,φ.injective (by rw [Q7 φ S.1.σ N.σ h7,hz])⟩
    . rintro ⟨z,hz⟩;exact ⟨z,by rw [<- Q7 φ S.1.σ N.σ h7,hz]⟩
  have hc:=Xk K hK e Hs N φ h7;have hu:=Xi K hK e Hs N φ hq h7
  have hf:∀i y (hy:X9 K e Hs (Sum.inr ⟨i,y⟩)),
      Xl K hK e Hs N φ h7 i (vertexOf (Hs i).1.out y)=vertexOf N (φ ⟨Sum.inr ⟨i,y⟩,hy⟩):=by
    intro i y hy
    change (if h1:SameOrbit (Hs i).1.out.σ (rootDart (Hs i).1.out) y then _
            else if h2:SameOrbit (Hs i).1.out.σ ((Hs i).1.out.α (rootDart (Hs i).1.out)) y then _
            else _)=_
    split_ifs with h1 h2
    . exact hc.2.1 ⟨Sum.inr ⟨i,y⟩,hy⟩ (X7 K i).1 (by dsimp only [Xd];rw [if_pos h1])
    . exact hc.2.1 ⟨Sum.inr ⟨i,y⟩,hy⟩ (K.α (X7 K i).1) (by dsimp only [Xd];rw [if_neg h1,if_pos h2])
    . rfl
  have hb:∀i y (hy:X9 K e Hs (Sum.inr ⟨i,y⟩)),Xl K hK e Hs N φ h7 i ⟦y⟧=vertexOf N (φ ⟨Sum.inr ⟨i,y⟩,hy⟩):=hf
  have h9:∀i (u:Vertex (Hs i).1.out) (v:Vertex K),u≠vertexOf (Hs i).1.out (rootDart (Hs i).1.out)->u≠vertexOf (Hs i).1.out ((Hs i).1.out.α (rootDart (Hs i).1.out))->
      Xl K hK e Hs N φ h7 i u≠Xj K hK e Hs N φ h7 v:=by
    intro i u v hi hj
    induction u using Quotient.ind with | _ y=>
    have h1:¬ SameOrbit (Hs i).1.out.σ (rootDart (Hs i).1.out) y:=fun h=>hi (qS ((sO _).symm h));have h2:¬ SameOrbit (Hs i).1.out.σ ((Hs i).1.out.α (rootDart (Hs i).1.out)) y:=fun h=>hj (qS ((sO _).symm h));have hy:X9 K e Hs (Sum.inr ⟨i,y⟩):=⟨fun h=>h1 (h ▸ (sO _).refl _),fun h=>h2 (h ▸ (sO _).refl _)⟩;rw [hb i y hy];exact (hc.2.2 ⟨Sum.inr ⟨i,y⟩,hy⟩ v (by dsimp only [Xd];rw [if_neg h1,if_neg h2])).symm
  refine ⟨?_,?_,?_,hf,?_,h9,?_⟩
  ·
    intro i k0 hx heq
    induction k0 using Quotient.ind with | _ ha=>
    induction hx using Quotient.ind with | _ h8=>
    by_cases hi:SameOrbit (Hs i).1.out.σ (rootDart (Hs i).1.out) ha
    . have hL:Xl K hK e Hs N φ h7 i ⟦ha⟧=
          Xj K hK e Hs N φ h7 (vertexOf K (X7 K i).1):=by
        change (if h:SameOrbit _ _ ha then _ else _)=_;rw [dif_pos hi]
      by_cases hg:SameOrbit (Hs i).1.out.σ (rootDart (Hs i).1.out) h8
      . exact qS ((sO _).trans ((sO _).symm hi) hg)
      . by_cases hn:SameOrbit (Hs i).1.out.σ ((Hs i).1.out.α (rootDart (Hs i).1.out)) h8
        . have hR:Xl K hK e Hs N φ h7 i ⟦h8⟧=
              Xj K hK e Hs N φ h7 (vertexOf K (K.α (X7 K i).1)):=by
            change (if h:SameOrbit _ _ h8 then _ else if h':SameOrbit _ _ h8 then _ else _)=_;rw [dif_neg hg,dif_pos hn]
          rw [hL,hR] at heq;exact absurd (hc.1 heq) (hK.2.1 (X7 K i).1)
        . exact absurd (hL ▸ heq.symm) (h9 i ⟦h8⟧ (vertexOf K (X7 K i).1)
            (fun h=>hg ((sO _).symm (qE h)))
            (fun h=>hn ((sO _).symm (qE h))))
    . by_cases hj:SameOrbit (Hs i).1.out.σ ((Hs i).1.out.α (rootDart (Hs i).1.out)) ha
      . have hL:Xl K hK e Hs N φ h7 i ⟦ha⟧=
            Xj K hK e Hs N φ h7 (vertexOf K (K.α (X7 K i).1)):=by
          change (if h:SameOrbit _ _ ha then _ else if h':SameOrbit _ _ ha then _ else _)=_;rw [dif_neg hi,dif_pos hj]
        by_cases hg:SameOrbit (Hs i).1.out.σ (rootDart (Hs i).1.out) h8
        . have hR:Xl K hK e Hs N φ h7 i ⟦h8⟧=
              Xj K hK e Hs N φ h7 (vertexOf K (X7 K i).1):=by
            change (if h:SameOrbit _ _ h8 then _ else _)=_;rw [dif_pos hg]
          rw [hL,hR] at heq;exact absurd (hc.1 heq).symm (hK.2.1 (X7 K i).1)
        . by_cases hn:SameOrbit (Hs i).1.out.σ ((Hs i).1.out.α (rootDart (Hs i).1.out)) h8
          . exact qS ((sO _).trans ((sO _).symm hj) hn)
          . exact absurd (hL ▸ heq.symm) (h9 i ⟦h8⟧ (vertexOf K (K.α (X7 K i).1))
              (fun h=>hg ((sO _).symm (qE h)))
              (fun h=>hn ((sO _).symm (qE h))))
      . have hl:X9 K e Hs (Sum.inr ⟨i,ha⟩):=⟨fun h=>hi (h ▸ (sO _).refl _),fun h=>hj (h ▸ (sO _).refl _)⟩
        by_cases hg:SameOrbit (Hs i).1.out.σ (rootDart (Hs i).1.out) h8
        . have hR:Xl K hK e Hs N φ h7 i ⟦h8⟧=
              Xj K hK e Hs N φ h7 (vertexOf K (X7 K i).1):=by
            change (if h:SameOrbit _ _ h8 then _ else _)=_;rw [dif_pos hg]
          exact absurd (hR ▸ heq) (h9 i ⟦ha⟧ _
            (fun h=>hi ((sO _).symm (qE h)))
            (fun h=>hj ((sO _).symm (qE h))))
        . by_cases hn:SameOrbit (Hs i).1.out.σ ((Hs i).1.out.α (rootDart (Hs i).1.out)) h8
          . have hR:Xl K hK e Hs N φ h7 i ⟦h8⟧=
                Xj K hK e Hs N φ h7 (vertexOf K (K.α (X7 K i).1)):=by
              change (if h:SameOrbit _ _ h8 then _ else if h':SameOrbit _ _ h8 then _ else _)=_;rw [dif_neg hg,dif_pos hn]
            exact absurd (hR ▸ heq) (h9 i ⟦ha⟧ _
              (fun h=>hi ((sO _).symm (qE h)))
              (fun h=>hj ((sO _).symm (qE h))))
          . have hp:X9 K e Hs (Sum.inr ⟨i,h8⟩):=⟨fun h=>hg (h ▸ (sO _).refl _),fun h=>hn (h ▸ (sO _).refl _)⟩;rw [hb i ha hl,hb i h8 hp] at heq;have ht:=(hh _ _).mp (qE heq)
            have ho:Xd K e Hs ⟨Sum.inr ⟨i,ha⟩,hl⟩=none:=by dsimp only [Xd];rw [if_neg hi,if_neg hj]
            obtain ⟨_,horbH⟩:=(S.2.2.2.2.2.2.1 i i ha h8 hl hp ho).mp ht;exact qS horbH
  . intro i;change (if h:SameOrbit _ _ _ then _ else _)=_;rw [dif_pos ((sO _).refl _)]
  . intro i
    have hnr:¬ SameOrbit (Hs i).1.out.σ (rootDart (Hs i).1.out) ((Hs i).1.out.α (rootDart (Hs i).1.out)):=fun h=>
      (Xc (Hs i)).2.1 (rootDart (Hs i).1.out) (qS h)
    change (if h:SameOrbit _ _ _ then _ else if h':SameOrbit _ _ _ then _ else _)=_;rw [dif_neg hnr,dif_pos ((sO _).refl _)]
  ·
    intro i j u v hi hj heq
    induction u using Quotient.ind with | _ ha=>
    induction v using Quotient.ind with | _ h8=>
    have h1:¬ SameOrbit (Hs i).1.out.σ (rootDart (Hs i).1.out) ha:=fun h=>hi (qS ((sO _).symm h));have h2:¬ SameOrbit (Hs i).1.out.σ ((Hs i).1.out.α (rootDart (Hs i).1.out)) ha:=fun h=>hj (qS ((sO _).symm h));have hl:X9 K e Hs (Sum.inr ⟨i,ha⟩):=⟨fun h=>h1 (h ▸ (sO _).refl _),fun h=>h2 (h ▸ (sO _).refl _)⟩
    by_cases hg:SameOrbit (Hs j).1.out.σ (rootDart (Hs j).1.out) h8
    . have hR:Xl K hK e Hs N φ h7 j ⟦h8⟧=
          Xj K hK e Hs N φ h7 (vertexOf K (X7 K j).1):=by
        change (if h:SameOrbit _ _ h8 then _ else _)=_;rw [dif_pos hg]
      exact absurd (hR ▸ heq) (h9 i _ _ hi hj)
    . by_cases hn:SameOrbit (Hs j).1.out.σ ((Hs j).1.out.α (rootDart (Hs j).1.out)) h8
      . have hR:Xl K hK e Hs N φ h7 j ⟦h8⟧=
            Xj K hK e Hs N φ h7 (vertexOf K (K.α (X7 K j).1)):=by
          change (if h:SameOrbit _ _ h8 then _ else if h':SameOrbit _ _ h8 then _ else _)=_;rw [dif_neg hg,dif_pos hn]
        exact absurd (hR ▸ heq) (h9 i _ _ hi hj)
      . have hp:X9 K e Hs (Sum.inr ⟨j,h8⟩):=⟨fun h=>hg (h ▸ (sO _).refl _),fun h=>hn (h ▸ (sO _).refl _)⟩;rw [hb i ha hl,hb j h8 hp] at heq;have ht:=(hh _ _).mp (qE heq)
        have ho:Xd K e Hs ⟨Sum.inr ⟨i,ha⟩,hl⟩=none:=by dsimp only [Xd];rw [if_neg h1,if_neg h2]
        exact ((S.2.2.2.2.2.2.1 i j ha h8 hl hp ho).mp ht).choose
  ·
    intro i u v ⟨_,y,hl,hp⟩ hnr;have hs:X9 K e Hs (Sum.inr ⟨i,y⟩):=⟨fun h=>hnr (Or.inl ⟨by rw [<- hl,h],by rw [<- hp,h]⟩),fun h=>hnr (Or.inr ⟨by rw [<- hl,h],by rw [<- hp,h,(Hs i).1.out.α_invol]⟩)⟩;have k1:X9 K e Hs (Sum.inr ⟨i,(Hs i).1.out.α y⟩):=⟨fun h=>hs.2 (by rw [<- (Hs i).1.out.α_invol y,h]),fun h=>hs.1 ((Hs i).1.out.α.injective h)⟩;have hr:S.1.α ⟨Sum.inr ⟨i,y⟩,hs⟩=⟨Sum.inr ⟨i,(Hs i).1.out.α y⟩,k1⟩:=sE (S.2.2.2.1 i y hs)
    have k3:vertexOf N (φ ⟨Sum.inr ⟨i,y⟩,hs⟩)=Xl K hK e Hs N φ h7 i u:=by rw [<- hl,hf]
    have k2:vertexOf N (N.α (φ ⟨Sum.inr ⟨i,y⟩,hs⟩))=Xl K hK e Hs N φ h7 i v:=by
      rw [<- hq,hr,<- hp,hf]
    exact ⟨by rw [<- k3,<- k2];exact hu _,φ ⟨Sum.inr ⟨i,y⟩,hs⟩,k3,k2⟩
private lemma Xn {k m:ℕ} (K:LM k) (hK:I3C K)
    (e:Fin (k - 1)->ℕ) (Hs:∀i:Fin (k - 1),{x:RM (e i+2) // IBQ x})
    (N:LM m) (φ:Xa K e Hs ≃ Fin (2*m))
    (hf:∀x,φ ((Xg K hK e Hs).1.α x)=N.α (φ x))
    (h7:∀x,φ ((Xg K hK e Hs).1.σ x)=N.σ (φ x))
    (P:Vertex N->Prop) (d:Fin (2*k))
    (k0:P (Xj K hK e Hs N φ h7 (vertexOf K d)))
    (hz:P (Xj K hK e Hs N φ h7 (vertexOf K (K.α d))))
    (k5:∀i:Fin (k - 1),((X7 K i).1=d\/K.α (X7 K i).1=d)->∀z:Vertex (Hs i).1.out,z≠vertexOf (Hs i).1.out (rootDart (Hs i).1.out)->z≠vertexOf (Hs i).1.out ((Hs i).1.out.α (rootDart (Hs i).1.out))->P (Xl K hK e Hs N φ h7 i z)) :
    ((underlyingGraph N).induce {x:Vertex N | P x}).Reachable
      ⟨Xj K hK e Hs N φ h7 (vertexOf K d),k0⟩
      ⟨Xj K hK e Hs N φ h7 (vertexOf K (K.α d)),hz⟩:=by
  classical
  let S:=Xg K hK e Hs;have hq:=Xk K hK e Hs N φ h7;have h9:=Xm K hK e Hs N φ hf h7;have hn:=Xi K hK e Hs N φ hf h7
  by_cases hr:d=rootDart K\/d=K.α (rootDart K)
  . have hc:S.1.α ⟨Sum.inl d,hr⟩=⟨Sum.inl (K.α d),by rcases hr with rfl | rfl;exact Or.inr rfl;exact Or.inl (K.α_invol _)⟩:=sE (S.2.2.1 d hr);have k4:vertexOf N (φ ⟨Sum.inl d,hr⟩)=Xj K hK e Hs N φ h7 (vertexOf K d):=(hq.2.1 _ d rfl).symm
    have k3:vertexOf N (N.α (φ ⟨Sum.inl d,hr⟩))=Xj K hK e Hs N φ h7 (vertexOf K (K.α d)):=by
      rw [<- hf,hc];exact (hq.2.1 _ (K.α d) rfl).symm
    have hu:(underlyingGraph N).Adj (Xj K hK e Hs N φ h7 (vertexOf K d))
        (Xj K hK e Hs N φ h7 (vertexOf K (K.α d))):=
      ⟨by rw [<- k4,<- k3];exact hn _,φ ⟨Sum.inl d,hr⟩,k4,k3⟩
    exact aR (show ((underlyingGraph N).induce {x:Vertex N | P x}).Adj ⟨_,k0⟩ ⟨_,hz⟩ from hu)
  . push Not at hr
    have k2:∃i:Fin (k - 1),(X7 K i).1=d\/K.α (X7 K i).1=d:=by
      by_cases k9:d < K.α d
      . exact ⟨(X7 K).symm ⟨d,hr.1,hr.2,k9⟩,Or.inl (cA Subtype.val (eA (X7 K) _))⟩
      . have hgt:K.α d < d:=lt_of_le_of_ne (not_lt.mp k9) (K.α_fpfree d);have hg:K.α d≠rootDart K/\K.α d≠K.α (rootDart K):=⟨fun h=>hr.2 (by rw [<- K.α_invol d,h]),fun h=>hr.1 (K.α.injective h)⟩;refine ⟨(X7 K).symm ⟨K.α d,hg.1,hg.2,by rwa [K.α_invol]⟩,Or.inr ?_⟩
        rw [show ((X7 K) ((X7 K).symm ⟨K.α d,hg.1,hg.2,by rwa [K.α_invol]⟩)).1=K.α d from
          cA Subtype.val (eA (X7 K) _),K.α_invol]
    obtain ⟨i,hi⟩:=k2;let uH:=vertexOf (Hs i).1.out (rootDart (Hs i).1.out);let vH:=vertexOf (Hs i).1.out ((Hs i).1.out.α (rootDart (Hs i).1.out))
    have h8:∀z:Vertex (Hs i).1.out,P (Xl K hK e Hs N φ h7 i z):=fun z=>by
      by_cases k8:z=uH
      . subst k8;rw [h9.2.1 i];rcases hi with h | h
        . rw [h];exact k0
        . rw [<- K.α_invol (X7 K i).1,h];exact hz
      . by_cases k7:z=vH
        . subst k7;rw [h9.2.2.1 i];rcases hi with h | h
          . rw [h];exact hz
          . rw [h];exact k0
        . exact k5 i hi z k8 k7
    have k6:=Xc (Hs i);obtain ⟨du,hdu1,hdu2,hduv⟩:=(X4 (Hs i).1.out k6).2.2.1;let w':=vertexOf (Hs i).1.out ((Hs i).1.out.α du);have hl:w'≠uH:=fun h=>k6.2.1 du (hduv.trans h.symm)
    have ho:(underlyingGraph N).Adj (Xl K hK e Hs N φ h7 i uH) (Xl K hK e Hs N φ h7 i w'):=by
      have hb:X9 K e Hs (Sum.inr ⟨i,du⟩):=⟨hdu1,hdu2⟩;have ht:X9 K e Hs (Sum.inr ⟨i,(Hs i).1.out.α du⟩):=⟨fun h=>hdu2 (by rw [<- (Hs i).1.out.α_invol du,h]),fun h=>hdu1 ((Hs i).1.out.α.injective h)⟩;have hc:S.1.α ⟨Sum.inr ⟨i,du⟩,hb⟩=⟨Sum.inr ⟨i,(Hs i).1.out.α du⟩,ht⟩:=sE (S.2.2.2.1 i du hb)
      have k4:vertexOf N (φ ⟨Sum.inr ⟨i,du⟩,hb⟩)=Xl K hK e Hs N φ h7 i uH:=by
        dsimp only [uH];rw [<- hduv,h9.2.2.2.1]
      have k3:vertexOf N (N.α (φ ⟨Sum.inr ⟨i,du⟩,hb⟩))=Xl K hK e Hs N φ h7 i w':=by
        rw [<- hf,hc,h9.2.2.2.1]
      exact ⟨by rw [<- k4,<- k3];exact hn _,φ ⟨Sum.inr ⟨i,du⟩,hb⟩,k4,k3⟩
    have hh:((underlyingGraph N).induce {x:Vertex N | P x}).Reachable
        ⟨Xl K hK e Hs N φ h7 i w',h8 w'⟩ ⟨Xl K hK e Hs N φ h7 i vH,h8 vH⟩:=by
      obtain ⟨p,hp⟩:=(X4 (Hs i).1.out k6).2.1 w' hl
      have k1:∀{a b:Vertex (Hs i).1.out} (wp:(underlyingGraph (Hs i).1.out).Walk a b),(∀x ∈ wp.support,x≠uH)->
          ((underlyingGraph N).induce {x:Vertex N | P x}).Reachable
            ⟨Xl K hK e Hs N φ h7 i a,h8 a⟩ ⟨Xl K hK e Hs N φ h7 i b,h8 b⟩:=by
        intro a b wp;induction wp with
        | nil=>intro _;exact sR _
        | @cons hj hs _ hy wp' ih=>
          intro hsup;have kb:hj≠uH:=hsup hj (List.mem_cons_self ..);have ka:hs≠uH:=hsup hs (mC hj (Walk.start_mem_support wp'))
          have hu:((underlyingGraph N).induce {x:Vertex N | P x}).Adj ⟨_,h8 hj⟩ ⟨_,h8 hs⟩:=h9.2.2.2.2.2.2 i hj hs hy (fun h=>by rcases h with ⟨h1,_⟩ | ⟨_,h2⟩;exact kb h1;exact ka h2)
          exact (aR hu).trans (ih (fun x hx=>hsup x (mC hj hx)))
      exact k1 p hp
    have ha:((underlyingGraph N).induce {x:Vertex N | P x}).Reachable
        ⟨Xl K hK e Hs N φ h7 i uH,h8 uH⟩ ⟨Xl K hK e Hs N φ h7 i vH,h8 vH⟩:=
      (aR (show ((underlyingGraph N).induce {x:Vertex N | P x}).Adj
        ⟨_,h8 uH⟩ ⟨_,h8 w'⟩ from ho)).trans hh
    rcases hi with h | h
    . have h1:(⟨Xl K hK e Hs N φ h7 i uH,h8 uH⟩:{x | P x})=⟨Xj K hK e Hs N φ h7 (vertexOf K d),k0⟩:=sE (show Xl K hK e Hs N φ h7 i uH=Xj K hK e Hs N φ h7 (vertexOf K d) by rw [h9.2.1 i,h])
      have h2:(⟨Xl K hK e Hs N φ h7 i vH,h8 vH⟩:{x | P x})=⟨Xj K hK e Hs N φ h7 (vertexOf K (K.α d)),hz⟩:=sE (show Xl K hK e Hs N φ h7 i vH=Xj K hK e Hs N φ h7 (vertexOf K (K.α d)) by rw [h9.2.2.1 i,h])
      rw [h1,h2] at ha;exact ha
    . have h1:(⟨Xl K hK e Hs N φ h7 i uH,h8 uH⟩:{x | P x})=⟨Xj K hK e Hs N φ h7 (vertexOf K (K.α d)),hz⟩:=sE (show Xl K hK e Hs N φ h7 i uH=Xj K hK e Hs N φ h7 (vertexOf K (K.α d)) by rw [h9.2.1 i,<- K.α_invol (X7 K i).1,h])
      have h2:(⟨Xl K hK e Hs N φ h7 i vH,h8 vH⟩:{x | P x})=⟨Xj K hK e Hs N φ h7 (vertexOf K d),k0⟩:=sE (show Xl K hK e Hs N φ h7 i vH=Xj K hK e Hs N φ h7 (vertexOf K d) by rw [h9.2.2.1 i,h])
      rw [h1,h2] at ha;exact ha.symm
private lemma Xo {k m:ℕ} (K:LM k) (hK:I3C K)
    (e:Fin (k - 1)->ℕ) (Hs:∀i:Fin (k - 1),{x:RM (e i+2) // IBQ x})
    (N:LM m) (φ:Xa K e Hs ≃ Fin (2*m))
    (h7:∀x,φ ((Xg K hK e Hs).1.σ x)=N.σ (φ x)) (w:Vertex N) :
    (∃v:Vertex K,Xj K hK e Hs N φ h7 v=w)\/
    (∃(i:Fin (k - 1)) (z:Vertex (Hs i).1.out),z≠vertexOf (Hs i).1.out (rootDart (Hs i).1.out)/\z≠vertexOf (Hs i).1.out ((Hs i).1.out.α (rootDart (Hs i).1.out))/\
      Xl K hK e Hs N φ h7 i z=w):=by
  classical
  have h8:=Xk K hK e Hs N φ h7
  induction w using Quotient.ind with | _ d=>
  let x:=φ.symm d;have hx:φ x=d:=φ.apply_symm_apply d
  cases hsk:Xd K e Hs x with
  | some dK=>exact Or.inl ⟨vertexOf K dK,(h8.2.1 x dK hsk).trans (cA (vertexOf N) hx)⟩
  | none=>
    rcases hx1:x with ⟨a | ⟨i,y⟩,hy⟩
    . rw [hx1] at hsk;simp [Xd] at hsk
    . rw [hx1] at hsk;dsimp only [Xd] at hsk
      by_cases h1:SameOrbit (Hs i).1.out.σ (rootDart (Hs i).1.out) y
      . rw [if_pos h1] at hsk;cases hsk
      . by_cases h2:SameOrbit (Hs i).1.out.σ ((Hs i).1.out.α (rootDart (Hs i).1.out)) y
        . rw [if_neg h1,if_pos h2] at hsk;cases hsk
        . refine Or.inr ⟨i,vertexOf (Hs i).1.out y,fun h=>h1 ((sO _).symm (qE h)),fun h=>h2 ((sO _).symm (qE h)),?_⟩;change (if h:SameOrbit _ _ y then _ else if h':SameOrbit _ _ y then _ else _)=_;rw [dif_neg h1,dif_neg h2];have heq:(⟨Sum.inr ⟨i,y⟩,hy⟩:Xa K e Hs)=x:=hx1.symm;rw [heq,hx];rfl
private lemma Xp {k m:ℕ} (K:LM k) (hK:I3C K)
    (e:Fin (k - 1)->ℕ) (Hs:∀i:Fin (k - 1),{x:RM (e i+2) // IBQ x})
    (N:LM m) (φ:Xa K e Hs ≃ Fin (2*m))
    (k0:∀x,φ ((Xg K hK e Hs).1.α x)=N.α (φ x))
    (h7:∀x,φ ((Xg K hK e Hs).1.σ x)=N.σ (φ x)) :
    I2C N:=by
  classical
  have ht:=Xk K hK e Hs N φ h7;have h8:=Xm K hK e Hs N φ k0 h7;have kb:=Xi K hK e Hs N φ k0 h7;refine ⟨?_,kb,?_⟩
  ·
    have hF:1≤ numOrbits (K.σ*K.α):=by
      unfold numOrbits;have:Nonempty (OrbitSet (K.σ*K.α)):=⟨Quotient.mk _ (rootDart K)⟩;exact Nat.card_pos
    have hk3:3≤ k:=by have:=hK.1;have:=K.planar;omega
    have h2m:2*m=2*(1+∑ i:Fin (k - 1),(e i+1)):=by
      rw [<- Nat.card_fin (2*m),<- nCC φ,Xb]
    have hsum:1≤ ∑ i:Fin (k - 1),(e i+1):=by
      calc 1≤ k - 1:=by omega
        _=∑ _i:Fin (k - 1),1:=by simp
        _≤ ∑ i:Fin (k - 1),(e i+1):=Finset.sum_le_sum fun _ _=>by omega
    omega
  ·
    intro w
    have hne_sub:Nonempty {v:Vertex N | v≠w}:=by
      have hne:Xj K hK e Hs N φ h7 (vertexOf K (rootDart K))≠
          Xj K hK e Hs N φ h7 (vertexOf K (K.α (rootDart K))):=
        fun h=>hK.2.1 (rootDart K) (ht.1 h)
      by_cases h1:Xj K hK e Hs N φ h7 (vertexOf K (rootDart K))=w
      . exact ⟨⟨_,fun h=>hne (h1.trans h.symm)⟩⟩
      . exact ⟨⟨_,h1⟩⟩
    refine ⟨fun x y=>?_⟩
    have hn:∀(i:Fin (k - 1)) (z:Vertex (Hs i).1.out)
        (k3:z≠vertexOf (Hs i).1.out (rootDart (Hs i).1.out))
        (k2:z≠vertexOf (Hs i).1.out ((Hs i).1.out.α (rootDart (Hs i).1.out)))
        (k1:∀q:Vertex (Hs i).1.out,q≠vertexOf (Hs i).1.out (rootDart (Hs i).1.out)->q≠vertexOf (Hs i).1.out ((Hs i).1.out.α (rootDart (Hs i).1.out))->Xl K hK e Hs N φ h7 i q≠w),
        ∃(vK:Vertex K) (hv:Xj K hK e Hs N φ h7 vK≠w),
          ((underlyingGraph N).induce {v:Vertex N | v≠w}).Reachable
            ⟨Xl K hK e Hs N φ h7 i z,k1 z k3 k2⟩
            ⟨Xj K hK e Hs N φ h7 vK,hv⟩:=fun i z k3 k2 k1=>by
      let uH:=vertexOf (Hs i).1.out (rootDart (Hs i).1.out);let vH:=vertexOf (Hs i).1.out ((Hs i).1.out.α (rootDart (Hs i).1.out));have ke:=Xc (Hs i)
      by_cases kf:Xj K hK e Hs N φ h7 (vertexOf K (X7 K i).1)≠w
      . refine ⟨vertexOf K (X7 K i).1,kf,?_⟩;obtain ⟨p,hp⟩:=(X4 (Hs i).1.out ke).1 z k2
        have hP:∀q:Vertex (Hs i).1.out,q≠vH->Xl K hK e Hs N φ h7 i q≠w:=fun q hq=>by
          by_cases kk:q=uH
          . rw [kk,h8.2.1 i];exact kf
          . exact k1 q kk hq
        have hx:∀{a b:Vertex (Hs i).1.out} (wp:(underlyingGraph (Hs i).1.out).Walk a b)
            (ha:a≠vH) (hb:b≠vH),(∀q ∈ wp.support,q≠vH)->
            ((underlyingGraph N).induce {v:Vertex N | v≠w}).Reachable
              ⟨Xl K hK e Hs N φ h7 i a,hP a ha⟩ ⟨Xl K hK e Hs N φ h7 i b,hP b hb⟩:=by
          intro a b wp;induction wp with
          | nil=>intro _ _ _;exact sR _
          | @cons hc hf _ hh wp' ih=>
            intro k9 hb1 hsup;have hz:hf≠vH:=hsup hf (mC hc (Walk.start_mem_support wp'))
            have kd:((underlyingGraph N).induce {v:Vertex N | v≠w}).Adj ⟨_,hP hc k9⟩ ⟨_,hP hf hz⟩:=h8.2.2.2.2.2.2 i hc hf hh (fun h=>by rcases h with ⟨_,h2⟩ | ⟨h1,_⟩;exact hz h2;exact k9 h1)
            exact (aR kd).trans (ih hz hb1 (fun q hq=>hsup q (mC hc hq)))
        have hr:=hx p k2 (ke.2.1 _) hp;have kc:(⟨Xl K hK e Hs N φ h7 i uH,hP uH (ke.2.1 _)⟩:{v | v≠w})=⟨Xj K hK e Hs N φ h7 (vertexOf K (X7 K i).1),kf⟩:=sE (h8.2.1 i);rw [kc] at hr;exact hr
      . push Not at kf
        have ki:Xj K hK e Hs N φ h7 (vertexOf K (K.α (X7 K i).1))≠w:=fun h=>
          hK.2.1 (X7 K i).1 (ht.1 (kf.trans h.symm))
        refine ⟨vertexOf K (K.α (X7 K i).1),ki,?_⟩;obtain ⟨p,hp⟩:=(X4 (Hs i).1.out ke).2.1 z k3
        have hP:∀q:Vertex (Hs i).1.out,q≠uH->Xl K hK e Hs N φ h7 i q≠w:=fun q hq=>by
          by_cases kj:q=vH
          . rw [kj,h8.2.2.1 i];exact ki
          . exact k1 q hq kj
        have hx:∀{a b:Vertex (Hs i).1.out} (wp:(underlyingGraph (Hs i).1.out).Walk a b)
            (ha:a≠uH) (hb:b≠uH),(∀q ∈ wp.support,q≠uH)->
            ((underlyingGraph N).induce {v:Vertex N | v≠w}).Reachable
              ⟨Xl K hK e Hs N φ h7 i a,hP a ha⟩ ⟨Xl K hK e Hs N φ h7 i b,hP b hb⟩:=by
          intro a b wp;induction wp with
          | nil=>intro _ _ _;exact sR _
          | @cons hc hf _ hh wp' ih=>
            intro k9 hb1 hsup;have hz:hf≠uH:=hsup hf (mC hc (Walk.start_mem_support wp'))
            have kd:((underlyingGraph N).induce {v:Vertex N | v≠w}).Adj ⟨_,hP hc k9⟩ ⟨_,hP hf hz⟩:=h8.2.2.2.2.2.2 i hc hf hh (fun h=>by rcases h with ⟨h1,_⟩ | ⟨_,h2⟩;exact k9 h1;exact hz h2)
            exact (aR kd).trans (ih hz hb1 (fun q hq=>hsup q (mC hc hq)))
        have hr:=hx p k3 (ke.2.1 _).symm hp;have kc:(⟨Xl K hK e Hs N φ h7 i vH,hP vH (ke.2.1 _).symm⟩:{v | v≠w})=⟨Xj K hK e Hs N φ h7 (vertexOf K (K.α (X7 K i).1)),ki⟩:=sE (h8.2.2.1 i);rw [kc] at hr;exact hr
    rcases Xo K hK e Hs N φ h7 w with ⟨wK,rfl⟩ | ⟨hs,hg,hz01,hz02,rfl⟩
    ·
      have ho:∀(u v:Vertex K) (hu:Xj K hK e Hs N φ h7 u≠Xj K hK e Hs N φ h7 wK)
          (hv:Xj K hK e Hs N φ h7 v≠Xj K hK e Hs N φ h7 wK),
          ((underlyingGraph N).induce {x | x≠Xj K hK e Hs N φ h7 wK}).Reachable ⟨_,hu⟩ ⟨_,hv⟩:=fun u v hu hv=>by
        obtain ⟨p⟩:=(hK.2.2.2 wK wK).preconnected ⟨u,⟨fun h=>hu (cA _ h),fun h=>hu (cA _ h)⟩⟩
          ⟨v,⟨fun h=>hv (cA _ h),fun h=>hv (cA _ h)⟩⟩
        have hx:∀(a b:{q:Vertex K | q≠wK/\q≠wK}),((underlyingGraph K).induce {q | q≠wK/\q≠wK}).Walk a b->
            ((underlyingGraph N).induce {x | x≠Xj K hK e Hs N φ h7 wK}).Reachable
              ⟨Xj K hK e Hs N φ h7 a.1,fun h=>a.2.1 (ht.1 h)⟩
              ⟨Xj K hK e Hs N φ h7 b.1,fun h=>b.2.1 (ht.1 h)⟩:=by
          intro a b wp;induction wp with
          | nil=>exact sR _
          | @cons hc hf _ hh _ ih=>
            obtain ⟨_,d,hd1,hd2⟩:=hh;have kn:Xj K hK e Hs N φ h7 hc.1≠Xj K hK e Hs N φ h7 wK:=fun h=>hc.2.1 (ht.1 h);have km:Xj K hK e Hs N φ h7 hf.1≠Xj K hK e Hs N φ h7 wK:=fun h=>hf.2.1 (ht.1 h)
            have k7:=Xn K hK e Hs N φ k0 h7 (·≠Xj K hK e Hs N φ h7 wK) d
              (by rw [hd1];exact kn) (by rw [hd2];exact km)
              (fun i _ z k3 k2=>h8.2.2.2.2.2.1 i z wK k3 k2)
            have hy:((underlyingGraph N).induce {x | x≠Xj K hK e Hs N φ h7 wK}).Reachable
                ⟨Xj K hK e Hs N φ h7 hc.1,kn⟩ ⟨Xj K hK e Hs N φ h7 hf.1,km⟩:=by
              convert k7 using 1
              . exact sE (cA (Xj K hK e Hs N φ h7) hd1.symm)
              . exact sE (cA (Xj K hK e Hs N φ h7) hd2.symm)
            exact hy.trans ih
        exact hx _ _ p
      have hl:∀a:{v:Vertex N | v≠Xj K hK e Hs N φ h7 wK},
          ∃(vK:Vertex K) (hv:Xj K hK e Hs N φ h7 vK≠Xj K hK e Hs N φ h7 wK),
            ((underlyingGraph N).induce {x | x≠Xj K hK e Hs N φ h7 wK}).Reachable a ⟨_,hv⟩:=fun a=>by
        rcases Xo K hK e Hs N φ h7 a.1 with ⟨vK,hvK⟩ | ⟨i,z,k3,k2,hiz⟩
        . have hv:Xj K hK e Hs N φ h7 vK≠Xj K hK e Hs N φ h7 wK:=hvK.symm ▸ a.2;refine ⟨vK,hv,?_⟩;have ha:a=⟨Xj K hK e Hs N φ h7 vK,hv⟩:=sE hvK.symm;exact ha ▸ sR _
        . obtain ⟨vK,hvK,hr⟩:=hn i z k3 k2 (fun q hq1 hq2=>h8.2.2.2.2.2.1 i q wK hq1 hq2);refine ⟨vK,hvK,?_⟩;have ha:a=⟨Xl K hK e Hs N φ h7 i z,hiz.symm ▸ a.2⟩:=sE hiz.symm;rw [ha];exact hr
      obtain ⟨vx,hvx,hrx⟩:=hl x;obtain ⟨vy,hvy,hry⟩:=hl y;exact hrx.trans ((ho vx vy hvx hvy).trans hry.symm)
    ·
      have h9:∀v:Vertex K,Xj K hK e Hs N φ h7 v≠Xl K hK e Hs N φ h7 hs hg:=fun v h=>h8.2.2.2.2.2.1 hs hg v hz01 hz02 h.symm
      have ho:∀u v:Vertex K,
          ((underlyingGraph N).induce {x | x≠Xl K hK e Hs N φ h7 hs hg}).Reachable
            ⟨_,h9 u⟩ ⟨_,h9 v⟩:=fun u v=>by
        let k5:=vertexOf K (X7 K hs).1;let k4:=vertexOf K (K.α (X7 K hs).1);obtain ⟨p,hp⟩:=X3 K hK k5 k4 k5 k4 u v
        have hx:∀{a b:Vertex K} (wp:(underlyingGraph K).Walk a b),(∀ed ∈ wp.edges,ed≠s(k5,k4)/\ed≠s(k5,k4))->
            ((underlyingGraph N).induce {x | x≠Xl K hK e Hs N φ h7 hs hg}).Reachable
              ⟨_,h9 a⟩ ⟨_,h9 b⟩:=by
          intro a b wp;induction wp with
          | nil=>intro _;exact sR _
          | @cons hc hf _ hh wp' ih=>
            intro hedges;have kg:s(hc,hf)≠s(k5,k4):=(hedges _ (List.mem_cons_self ..)).1;obtain ⟨_,d,hd1,hd2⟩:=hh
            have k7:=Xn K hK e Hs N φ k0 h7 (·≠Xl K hK e Hs N φ h7 hs hg) d
              (h9 _) (h9 _) (fun j hj z k3 k2 h=>by
                have ko:j=hs:=h8.2.2.2.2.1 j hs z hg k3 k2 h;subst ko;apply kg;rcases hj with hj | hj
                . rw [<- hd1,<- hd2,<- hj]
                . rw [<- hd1,<- hd2,<- hj,K.α_invol,Sym2.eq_swap])
            have hy:((underlyingGraph N).induce {x | x≠Xl K hK e Hs N φ h7 hs hg}).Reachable
                ⟨_,h9 hc⟩ ⟨_,h9 hf⟩:=by
              convert k7 using 1
              . exact sE (cA (Xj K hK e Hs N φ h7) hd1.symm)
              . exact sE (cA (Xj K hK e Hs N φ h7) hd2.symm)
            exact hy.trans (ih (fun ed hed=>hedges ed (mC _ hed)))
        exact hx p hp
      have hl:∀a:{v:Vertex N | v≠Xl K hK e Hs N φ h7 hs hg},
          ∃vK:Vertex K,((underlyingGraph N).induce {x | x≠Xl K hK e Hs N φ h7 hs hg}).Reachable
            a ⟨_,h9 vK⟩:=fun a=>by
        rcases Xo K hK e Hs N φ h7 a.1 with ⟨vK,hvK⟩ | ⟨i,z,k3,k2,hiz⟩
        . refine ⟨vK,?_⟩;have ha:a=⟨Xj K hK e Hs N φ h7 vK,h9 vK⟩:=sE hvK.symm;exact ha ▸ sR _
        . by_cases hi:i=hs
          . subst hi;let uH:=vertexOf (Hs i).1.out (rootDart (Hs i).1.out);let vH:=vertexOf (Hs i).1.out ((Hs i).1.out.α (rootDart (Hs i).1.out));have k6:z≠hg:=fun h=>a.2 (hiz.symm.trans (cA _ h));obtain ⟨p⟩:=(Xc (Hs i)).2.2 hg |>.preconnected ⟨z,k6⟩ ⟨uH,hz01.symm⟩
            have k8:∀(q r:{v:Vertex (Hs i).1.out | v≠hg})
                (w_p:((underlyingGraph (Hs i).1.out).induce {v | v≠hg}).Walk q r),r.1=uH->
                ∃(vK:Vertex K),((underlyingGraph N).induce {x | x≠Xl K hK e Hs N φ h7 i hg}).Reachable
                  ⟨Xl K hK e Hs N φ h7 i q.1,fun h=>q.2 (h8.1 i h)⟩ ⟨_,h9 vK⟩:=by
              intro q r wp
              induction wp with
              | @nil ka=>
                intro hq1;refine ⟨vertexOf K (X7 K i).1,?_⟩
                have h1:(⟨Xl K hK e Hs N φ h7 i ka.1,fun h=>ka.2 (h8.1 i h)⟩:{x | x≠Xl K hK e Hs N φ h7 i hg})=⟨_,h9 _⟩:=sE (show Xl K hK e Hs N φ h7 i ka.1=_ by rw [hq1,h8.2.1 i])
                exact h1 ▸ sR _
              | @cons hc hf _ hh wp' ih=>
                intro hr
                by_cases k9:hc.1=uH
                . refine ⟨vertexOf K (X7 K i).1,?_⟩
                  have h1:(⟨Xl K hK e Hs N φ h7 i hc.1,fun h=>hc.2 (h8.1 i h)⟩:{x | x≠Xl K hK e Hs N φ h7 i hg})=⟨_,h9 _⟩:=sE (show Xl K hK e Hs N φ h7 i hc.1=_ by rw [k9,h8.2.1 i])
                  exact h1 ▸ sR _
                . by_cases kl:hc.1=vH
                  . refine ⟨vertexOf K (K.α (X7 K i).1),?_⟩
                    have h1:(⟨Xl K hK e Hs N φ h7 i hc.1,fun h=>hc.2 (h8.1 i h)⟩:{x | x≠Xl K hK e Hs N φ h7 i hg})=⟨_,h9 _⟩:=sE (show Xl K hK e Hs N φ h7 i hc.1=_ by rw [kl,h8.2.2.1 i])
                    exact h1 ▸ sR _
                  . obtain ⟨vK,hr'⟩:=ih hr
                    have kh:((underlyingGraph N).induce {x | x≠Xl K hK e Hs N φ h7 i hg}).Adj
                        ⟨Xl K hK e Hs N φ h7 i hc.1,fun h=>hc.2 (h8.1 i h)⟩
                        ⟨Xl K hK e Hs N φ h7 i hf.1,fun h=>hf.2 (h8.1 i h)⟩:=
                      h8.2.2.2.2.2.2 i hc.1 hf.1 hh (fun h=>by rcases h with ⟨h1,_⟩ | ⟨h1,_⟩;exact k9 h1;exact kl h1)
                    exact ⟨vK,(aR kh).trans hr'⟩
            obtain ⟨vK,hr⟩:=k8 ⟨z,k6⟩ ⟨uH,hz01.symm⟩ p rfl;refine ⟨vK,?_⟩;have ha:a=⟨Xl K hK e Hs N φ h7 i z,fun h=>k6 (h8.1 i h)⟩:=sE hiz.symm;rw [ha];exact hr
          . obtain ⟨vK,_,hr⟩:=hn i z k3 k2 (fun q hq1 hq2 h=>hi (h8.2.2.2.2.1 i hs q hg hq1 hq2 h));refine ⟨vK,?_⟩;have ha:a=⟨Xl K hK e Hs N φ h7 i z,hiz.symm ▸ a.2⟩:=sE hiz.symm;rw [ha];exact hr
      obtain ⟨vx,hrx⟩:=hl x;obtain ⟨vy,hry⟩:=hl y;exact hrx.trans ((ho vx vy).trans hry.symm)
private def Xq {m:ℕ} (N:LM m) (w:Vertex N):Prop:=
  let h8:=vertexOf N (rootDart N);let h7:=vertexOf N (N.α (rootDart N))
  ∀a b:Vertex N,(hc:w≠a)->(hb:w≠b)->∀z:Vertex N,(z=h8\/z=h7)->(ha:z≠a)->(h9:z≠b)->((underlyingGraph N).induce {x:Vertex N | x≠a/\x≠b}).Reachable ⟨w,⟨hc,hb⟩⟩ ⟨z,⟨ha,h9⟩⟩
private lemma Xr {m:ℕ} {h7 h8:LM m}
    {π:Pm (Fin (2*m))} (h0:π (rootDart h7)=rootDart h8)
    (hα:∀d,π (h7.α d)=h8.α (π d)) (hσ:∀d,π (h7.σ d)=h8.σ (π d)) (w:Vertex h7) :
    Xq h7 w↔Xq h8 (mapIso_vertexEquiv hσ w):=by
  have hdir:∀{A B:LM m} {τ:Pm (Fin (2*m))}
      (hh:τ (rootDart A)=rootDart B) (ha:∀d,τ (A.α d)=B.α (τ d))
      (h9:∀d,τ (A.σ d)=B.σ (τ d)) (u:Vertex A),
      Xq A u->Xq B (mapIso_vertexEquiv h9 u):=by
    intro A B τ hh ha h9 u h a b hwa hwb z hz hza hzb;let e:=mapIso_vertexEquiv h9;have hl:e (vertexOf A (rootDart A))=vertexOf B (rootDart B):=cA (vertexOf B) hh
    have hj:e (vertexOf A (A.α (rootDart A)))=vertexOf B (B.α (rootDart B)):=by
      change vertexOf B (τ (A.α (rootDart A)))=_;rw [ha,hh]
    have ho:e.symm z=vertexOf A (rootDart A)\/e.symm z=vertexOf A (A.α (rootDart A)):=by
      rcases hz with rfl | rfl
      . exact Or.inl (e.injective (by rw [e.apply_symm_apply,hl]))
      . exact Or.inr (e.injective (by rw [e.apply_symm_apply,hj]))
    obtain ⟨p⟩:=h (e.symm a) (e.symm b) (fun h1=>hwa (by rw [h1,e.apply_symm_apply]))
      (fun h1=>hwb (by rw [h1,e.apply_symm_apply])) (e.symm z) ho
      (fun h1=>hza (e.symm.injective h1)) (fun h1=>hzb (e.symm.injective h1))
    let hf:((underlyingGraph A).induce {x | x≠e.symm a/\x≠e.symm b}) →g
        ((underlyingGraph B).induce {x | x≠a/\x≠b}):=
      { toFun:=fun x=>⟨e x.1,⟨fun h1=>x.2.1 (e.injective (by rw [h1,e.apply_symm_apply])),fun h1=>x.2.2 (e.injective (by rw [h1,e.apply_symm_apply]))⟩⟩
        map_rel':=fun {x y} hxy=>(mapIso_adj_iff ha h9 x.1 y.1).mp hxy }
    have hn:e.symm z≠e.symm a/\e.symm z≠e.symm b:=⟨fun h1=>hza (e.symm.injective h1),fun h1=>hzb (e.symm.injective h1)⟩;have hr:=(p.map hf).reachable;have hi:hf ⟨e.symm z,hn⟩=⟨z,⟨hza,hzb⟩⟩:=sE (e.apply_symm_apply z);rw [hi] at hr;exact hr
  refine ⟨hdir h0 hα hσ w,fun h=>?_⟩;have hp:π.symm (rootDart h8)=rootDart h7:=π.injective (by rw [eA,h0]);have hg:∀d,π.symm (h8.α d)=h7.α (π.symm d):=fun d=>π.injective (by rw [eA,hα,eA]);have hb:∀d,π.symm (h8.σ d)=h7.σ (π.symm d):=fun d=>π.injective (by rw [eA,hσ,eA]);have hc:=hdir hp hg hb (mapIso_vertexEquiv hσ w) h
  have heq:mapIso_vertexEquiv hb (mapIso_vertexEquiv hσ w)=w:=by
    induction w using Quotient.ind with | _ d=>
    change vertexOf h7 (π.symm (π d))=vertexOf h7 d;simp
  rwa [heq] at hc
private lemma Xs {k m:ℕ} (K:LM k) (hK:I3C K)
    (e:Fin (k - 1)->ℕ) (Hs:∀i:Fin (k - 1),{x:RM (e i+2) // IBQ x})
    (N:LM m) (φ:Xa K e Hs ≃ Fin (2*m))
    (k2:φ (Xg K hK e Hs).1.root=rootDart N)
    (hg:∀x,φ ((Xg K hK e Hs).1.α x)=N.α (φ x))
    (h7:∀x,φ ((Xg K hK e Hs).1.σ x)=N.σ (φ x)) (w:Vertex N) :
    Xq N w↔∃v:Vertex K,Xj K hK e Hs N φ h7 v=w:=by
  classical
  let S:=Xg K hK e Hs;have h8:=Xk K hK e Hs N φ h7;have h9:=Xm K hK e Hs N φ hg h7
  have kd:vertexOf N (rootDart N)=Xj K hK e Hs N φ h7 (vertexOf K (rootDart K)):=by
    rw [<- k2,S.2.1];exact (h8.2.1 _ (rootDart K) rfl).symm
  have kc:vertexOf N (N.α (rootDart N))=Xj K hK e Hs N φ h7 (vertexOf K (K.α (rootDart K))):=by
    rw [<- k2,<- hg,S.2.1];have hj:S.1.α ⟨Sum.inl (rootDart K),Or.inl rfl⟩=⟨Sum.inl (K.α (rootDart K)),Or.inr rfl⟩:=sE (S.2.2.1 (rootDart K) (Or.inl rfl));rw [hj];exact (h8.2.1 _ (K.α (rootDart K)) rfl).symm
  constructor
  . intro hskel;rcases Xo K hK e Hs N φ h7 w with h | ⟨i,z,hz1,hz2,rfl⟩
    . exact h
    ·
      let a:=Xj K hK e Hs N φ h7 (vertexOf K (X7 K i).1);let b:=Xj K hK e Hs N φ h7 (vertexOf K (K.α (X7 K i).1));have k0:Xl K hK e Hs N φ h7 i z≠a:=h9.2.2.2.2.2.1 i z _ hz1 hz2;have hz:Xl K hK e Hs N φ h7 i z≠b:=h9.2.2.2.2.2.1 i z _ hz1 hz2
      have k6:∃zN:Vertex N,(zN=vertexOf N (rootDart N)\/zN=vertexOf N (N.α (rootDart N)))/\
          zN≠a/\zN≠b:=by
        by_cases h1:vertexOf N (rootDart N)≠a/\vertexOf N (rootDart N)≠b
        . exact ⟨vertexOf N (rootDart N),Or.inl rfl,h1.1,h1.2⟩
        . by_cases h2:vertexOf N (N.α (rootDart N))≠a/\vertexOf N (N.α (rootDart N))≠b
          . exact ⟨vertexOf N (N.α (rootDart N)),Or.inr rfl,h2.1,h2.2⟩
          . exfalso;rw [kd] at h1;rw [kc] at h2
            have h1':vertexOf K (rootDart K)=vertexOf K (X7 K i).1\/
                vertexOf K (rootDart K)=vertexOf K (K.α (X7 K i).1):=by
              by_contra hc;push Not at hc;exact h1 ⟨fun h=>hc.1 (h8.1 h),fun h=>hc.2 (h8.1 h)⟩
            have h2':vertexOf K (K.α (rootDart K))=vertexOf K (X7 K i).1\/
                vertexOf K (K.α (rootDart K))=vertexOf K (K.α (X7 K i).1):=by
              by_contra hc;push Not at hc;exact h2 ⟨fun h=>hc.1 (h8.1 h),fun h=>hc.2 (h8.1 h)⟩
            rcases h1' with hu | hu <;> rcases h2' with hv | hv
            . exact hK.2.1 (rootDart K) (hu.trans hv.symm)
            . exact (X7 K i).2.1 (hK.2.2.1 _ _ hu.symm hv.symm)
            . have heq:=hK.2.2.1 (K.α (X7 K i).1) (rootDart K) hu.symm (by rw [K.α_invol];exact hv.symm);exact (X7 K i).2.2.1 (K.α.injective (by rw [K.α_invol];exact heq))
            . exact hK.2.1 (rootDart K) (hu.trans hv.symm)
      obtain ⟨zN,hzN_uv,hzNa,hzNb⟩:=k6;obtain ⟨p⟩:=hskel a b k0 hz zN hzN_uv hzNa hzNb;let ho:Vertex N->Prop:=fun x=>∃q:Vertex (Hs i).1.out,q≠vertexOf (Hs i).1.out (rootDart (Hs i).1.out)/\q≠vertexOf (Hs i).1.out ((Hs i).1.out.α (rootDart (Hs i).1.out))/\Xl K hK e Hs N φ h7 i q=x
      have hq:∀x y:{v:Vertex N | v≠a/\v≠b},
          ((underlyingGraph N).induce {v:Vertex N | v≠a/\v≠b}).Adj x y->ho x.1->ho y.1:=by
        rintro x y ⟨_,d,hd1,hd2⟩ ⟨q,hq1,hq2,hqx⟩;change vertexOf N d=x.1 at hd1;change vertexOf N (N.α d)=y.1 at hd2;let dx:=φ.symm d;have ke:φ dx=d:=φ.apply_symm_apply d;rcases hdx1:dx with ⟨dK | ⟨j,yj⟩,hyj⟩
        . exfalso;have h1:=h8.2.1 dx dK (by rw [hdx1];rfl);rw [ke,hd1,<- hqx] at h1;exact h9.2.2.2.2.2.1 i q (vertexOf K dK) hq1 hq2 h1.symm
        . have kf:j=i:=by
            have h1:Xl K hK e Hs N φ h7 j (vertexOf (Hs j).1.out yj)=Xl K hK e Hs N φ h7 i q:=by
              rw [h9.2.2.2.1 j yj hyj,<- hdx1,ke,hd1,<- hqx]
            exact (h9.2.2.2.2.1 i j q _ hq1 hq2 h1.symm).symm
          subst kf;have k3:X9 K e Hs (Sum.inr ⟨j,(Hs j).1.out.α yj⟩):=⟨fun h=>hyj.2 (by rw [<- (Hs j).1.out.α_invol yj,h]),fun h=>hyj.1 ((Hs j).1.out.α.injective h)⟩;have hj:S.1.α ⟨Sum.inr ⟨j,yj⟩,hyj⟩=⟨Sum.inr ⟨j,(Hs j).1.out.α yj⟩,k3⟩:=sE (S.2.2.2.1 j yj hyj)
          have hh:Xl K hK e Hs N φ h7 j (vertexOf (Hs j).1.out ((Hs j).1.out.α yj))=y.1:=by
            rw [h9.2.2.2.1 j _ k3,<- hj,hg,<- hdx1,ke,hd2]
          refine ⟨vertexOf (Hs j).1.out ((Hs j).1.out.α yj),?_,?_,hh⟩
          . intro h;rw [h,h9.2.1 j] at hh;exact y.2.1 hh.symm
          . intro h;rw [h,h9.2.2.1 j] at hh;exact y.2.2 hh.symm
      have hp:∀(x y:{v:Vertex N | v≠a/\v≠b}),
          ((underlyingGraph N).induce {v:Vertex N | v≠a/\v≠b}).Walk x y->ho x.1->ho y.1:=by
        intro x y wp;induction wp with
        | nil=>exact id
        | cons hab _ ih=>intro hx;exact ih (hq _ _ hab hx)
      obtain ⟨q,hq1,hq2,hqz⟩:=hp _ _ p ⟨z,hz1,hz2,rfl⟩;dsimp only at hqz;exfalso;rcases hzN_uv with rfl | rfl
      . rw [kd] at hqz;exact h9.2.2.2.2.2.1 i q _ hq1 hq2 hqz
      . rw [kc] at hqz;exact h9.2.2.2.2.2.1 i q _ hq1 hq2 hqz
  ·
    rintro ⟨vK,rfl⟩ a b k0 hz zN hzN hza hzb
    have ⟨zK,hzK⟩:∃zK:Vertex K,Xj K hK e Hs N φ h7 zK=zN:=by
      rcases hzN with rfl | rfl;exact ⟨_,kd.symm⟩;exact ⟨_,kc.symm⟩
    have ha:∀{x y:Vertex K} (wp:(underlyingGraph K).Walk x y)
        (hx:Xj K hK e Hs N φ h7 x≠a/\Xj K hK e Hs N φ h7 x≠b)
        (hy:Xj K hK e Hs N φ h7 y≠a/\Xj K hK e Hs N φ h7 y≠b),
        (∀v ∈ wp.support,Xj K hK e Hs N φ h7 v≠a/\Xj K hK e Hs N φ h7 v≠b)->
        (∀(ed:Sym2 (Vertex K)),ed ∈ wp.edges->∀(i:Fin (k - 1)),ed=s(vertexOf K (X7 K i).1,vertexOf K (K.α (X7 K i).1))->∀q:Vertex (Hs i).1.out,q≠vertexOf (Hs i).1.out (rootDart (Hs i).1.out)->q≠vertexOf (Hs i).1.out ((Hs i).1.out.α (rootDart (Hs i).1.out))->Xl K hK e Hs N φ h7 i q≠a/\Xl K hK e Hs N φ h7 i q≠b)->
        ((underlyingGraph N).induce {v:Vertex N | v≠a/\v≠b}).Reachable ⟨_,hx⟩ ⟨_,hy⟩:=by
      intro x y wp;induction wp with
      | nil=>intro _ _ _ _;exact sR _
      | @cons hb hf _ hxy wp' ih=>
        intro hx hy hsup hedges;have k9:=hsup hf (mC hb (Walk.start_mem_support wp'));have kg:=hedges s(hb,hf) (List.mem_cons_self ..);obtain ⟨_,d,hd1,hd2⟩:=hxy
        have ht:=Xn K hK e Hs N φ hg h7 (fun v=>v≠a/\v≠b) d
          (by rw [hd1];exact hx) (by rw [hd2];exact k9)
          (fun i hi q hq1 hq2=>kg i (by
            rcases hi with hi | hi
            . rw [<- hd1,<- hd2,<- hi]
            . rw [<- hd1,<- hd2,<- hi,K.α_invol,Sym2.eq_swap]) q hq1 hq2)
        have hl:((underlyingGraph N).induce {v:Vertex N | v≠a/\v≠b}).Reachable ⟨_,hx⟩ ⟨_,k9⟩:=by
          convert ht using 1
          . exact sE (cA (Xj K hK e Hs N φ h7) hd1.symm)
          . exact sE (cA (Xj K hK e Hs N φ h7) hd2.symm)
        exact hl.trans (ih k9 hy (fun v hv=>hsup v (mC hb hv))
          (fun ed hed=>hedges ed (mC _ hed)))
    rcases Xo K hK e Hs N φ h7 a with ⟨aK,rfl⟩ | ⟨ia,za,hza1,hza2,rfl⟩
    . rcases Xo K hK e Hs N φ h7 b with ⟨bK,rfl⟩ | ⟨ib,zb,hzb1,hzb2,rfl⟩
      . have k4:vK≠aK/\vK≠bK:=⟨fun h=>k0 (cA _ h),fun h=>hz (cA _ h)⟩;have hs:zK≠aK/\zK≠bK:=⟨fun h=>hza (by rw [<- hzK,h]),fun h=>hzb (by rw [<- hzK,h])⟩;obtain ⟨p⟩:=(hK.2.2.2 aK bK).preconnected ⟨vK,k4⟩ ⟨zK,hs⟩
        have k5:∀(x y:{v:Vertex K | v≠aK/\v≠bK}),((underlyingGraph K).induce {v | v≠aK/\v≠bK}).Walk x y->
            ((underlyingGraph N).induce {v | v≠Xj K hK e Hs N φ h7 aK/\v≠Xj K hK e Hs N φ h7 bK}).Reachable
              ⟨Xj K hK e Hs N φ h7 x.1,⟨fun h=>x.2.1 (h8.1 h),fun h=>x.2.2 (h8.1 h)⟩⟩
              ⟨Xj K hK e Hs N φ h7 y.1,⟨fun h=>y.2.1 (h8.1 h),fun h=>y.2.2 (h8.1 h)⟩⟩:=by
          intro x y wp;induction wp with
          | nil=>exact sR _
          | @cons hb hf _ hxy _ ih=>
            obtain ⟨_,d,hd1,hd2⟩:=hxy
            have ht:=Xn K hK e Hs N φ hg h7 (fun v=>v≠Xj K hK e Hs N φ h7 aK/\v≠Xj K hK e Hs N φ h7 bK) d
              ⟨by rw [hd1];exact fun h=>hb.2.1 (h8.1 h),by rw [hd1];exact fun h=>hb.2.2 (h8.1 h)⟩
              ⟨by rw [hd2];exact fun h=>hf.2.1 (h8.1 h),by rw [hd2];exact fun h=>hf.2.2 (h8.1 h)⟩
              (fun i _ q hq1 hq2=>⟨h9.2.2.2.2.2.1 i q aK hq1 hq2,h9.2.2.2.2.2.1 i q bK hq1 hq2⟩)
            have hl:((underlyingGraph N).induce {v | v≠Xj K hK e Hs N φ h7 aK/\v≠Xj K hK e Hs N φ h7 bK}).Reachable
                ⟨Xj K hK e Hs N φ h7 hb.1,⟨fun h=>hb.2.1 (h8.1 h),fun h=>hb.2.2 (h8.1 h)⟩⟩
                ⟨Xj K hK e Hs N φ h7 hf.1,⟨fun h=>hf.2.1 (h8.1 h),fun h=>hf.2.2 (h8.1 h)⟩⟩:=by
              convert ht using 1
              . exact sE (cA (Xj K hK e Hs N φ h7) hd1.symm)
              . exact sE (cA (Xj K hK e Hs N φ h7) hd2.symm)
            exact hl.trans ih
        have hr:=k5 _ _ p;have hn:(⟨Xj K hK e Hs N φ h7 zK,⟨fun h=>hs.1 (h8.1 h),fun h=>hs.2 (h8.1 h)⟩⟩:{v | v≠_/\v≠_})=⟨zN,⟨hza,hzb⟩⟩:=sE hzK;rw [hn] at hr;exact hr
      . have kb:vK≠aK:=fun h=>k0 (cA _ h);have k8:zK≠aK:=fun h=>hza (by rw [<- hzK,h]);obtain ⟨p,hpv,hpe⟩:=X2 K hK aK (vertexOf K (X7 K ib).1) (vertexOf K (K.α (X7 K ib).1)) kb k8
        have hr:=ha p ⟨k0,hz⟩ ⟨hzK.symm ▸ hza,hzK.symm ▸ hzb⟩
          (fun v hv=>⟨fun h=>hpv v hv (h8.1 h),fun h=>h9.2.2.2.2.2.1 ib zb v hzb1 hzb2 h.symm⟩)
          (fun ed hed i hei q hq1 hq2=>⟨h9.2.2.2.2.2.1 i q aK hq1 hq2,fun h=>by
            have k1:i=ib:=h9.2.2.2.2.1 i ib q zb hq1 hq2 h;subst k1;exact hpe ed hed hei⟩)
        have hn:(⟨Xj K hK e Hs N φ h7 zK,⟨hzK.symm ▸ hza,hzK.symm ▸ hzb⟩⟩:{v | v≠_/\v≠_})=⟨zN,⟨hza,hzb⟩⟩:=sE hzK;rw [hn] at hr;exact hr
    . rcases Xo K hK e Hs N φ h7 b with ⟨bK,rfl⟩ | ⟨ib,zb,hzb1,hzb2,rfl⟩
      . have ka:vK≠bK:=fun h=>hz (cA _ h);have k7:zK≠bK:=fun h=>hzb (by rw [<- hzK,h]);obtain ⟨p,hpv,hpe⟩:=X2 K hK bK (vertexOf K (X7 K ia).1) (vertexOf K (K.α (X7 K ia).1)) ka k7
        have hr:=ha p ⟨k0,hz⟩ ⟨hzK.symm ▸ hza,hzK.symm ▸ hzb⟩
          (fun v hv=>⟨fun h=>h9.2.2.2.2.2.1 ia za v hza1 hza2 h.symm,fun h=>hpv v hv (h8.1 h)⟩)
          (fun ed hed i hei q hq1 hq2=>⟨fun h=>by
            have k1:i=ia:=h9.2.2.2.2.1 i ia q za hq1 hq2 h;subst k1;exact hpe ed hed hei,h9.2.2.2.2.2.1 i q bK hq1 hq2⟩)
        have hn:(⟨Xj K hK e Hs N φ h7 zK,⟨hzK.symm ▸ hza,hzK.symm ▸ hzb⟩⟩:{v | v≠_/\v≠_})=⟨zN,⟨hza,hzb⟩⟩:=sE hzK;rw [hn] at hr;exact hr
      . obtain ⟨p,hpe⟩:=X3 K hK (vertexOf K (X7 K ia).1) (vertexOf K (K.α (X7 K ia).1))
          (vertexOf K (X7 K ib).1) (vertexOf K (K.α (X7 K ib).1)) vK zK
        have hr:=ha p ⟨k0,hz⟩ ⟨hzK.symm ▸ hza,hzK.symm ▸ hzb⟩
          (fun v _=>⟨fun h=>h9.2.2.2.2.2.1 ia za v hza1 hza2 h.symm,fun h=>h9.2.2.2.2.2.1 ib zb v hzb1 hzb2 h.symm⟩)
          (fun ed hed i hei q hq1 hq2=>⟨fun h=>by
            have k1:i=ia:=h9.2.2.2.2.1 i ia q za hq1 hq2 h
            subst k1;exact (hpe ed hed).1 hei,fun h=>by
            have k1:i=ib:=h9.2.2.2.2.1 i ib q zb hq1 hq2 h;subst k1;exact (hpe ed hed).2 hei⟩)
        have hn:(⟨Xj K hK e Hs N φ h7 zK,⟨hzK.symm ▸ hza,hzK.symm ▸ hzb⟩⟩:{v | v≠_/\v≠_})=⟨zN,⟨hza,hzb⟩⟩:=sE hzK;rw [hn] at hr;exact hr
private def Xt {m:ℕ} (N:LM m) (a b:Fin (2*m)):Prop:=a≠rootDart N/\a≠N.α (rootDart N)/\b≠rootDart N/\b≠N.α (rootDart N)/\(b=N.α a\/(vertexOf N a=vertexOf N b/\¬ Xq N (vertexOf N a)))
private def Xu {m:ℕ} (N:LM m):Fin (2*m)->Fin (2*m)->Prop:=RT (Xt N)
private def Xv {m:ℕ} (N:LM m) (x:Fin (2*m)):Set (Vertex N):={w:Vertex N | Xq N w/\∃y:Fin (2*m),Xu N x y/\vertexOf N y=w}
private lemma Xw {m:ℕ} {h8 h7:LM m}
    {π:Pm (Fin (2*m))} (h0:π (rootDart h8)=rootDart h7)
    (hα:∀d,π (h8.α d)=h7.α (π d)) (hσ:∀d,π (h8.σ d)=h7.σ (π d))
    (x:Fin (2*m)) (w:Vertex h8) :
    w ∈ Xv h8 x↔mapIso_vertexEquiv hσ w ∈ Xv h7 (π x):=by
  let e:=mapIso_vertexEquiv hσ
  have hf:∀a b,Xt h8 a b->Xt h7 (π a) (π b):=by
    rintro a b ⟨ha1,ha2,hb1,hb2,h⟩;refine ⟨fun h1=>ha1 (π.injective (h1.trans h0.symm)),fun h1=>ha2 (π.injective (h1.trans (by rw [<- h0,<- hα]))),fun h1=>hb1 (π.injective (h1.trans h0.symm)),fun h1=>hb2 (π.injective (h1.trans (by rw [<- h0,<- hα]))),?_⟩;rcases h with rfl | ⟨hv,hns⟩
    . exact Or.inl (hα a)
    . exact Or.inr ⟨cA e hv,fun h=>hns ((Xr h0 hα hσ _).mpr h)⟩
  have h9:∀a b,Xt h7 (π a) (π b)->Xt h8 a b:=by
    rintro a b ⟨ha1,ha2,hb1,hb2,h⟩;refine ⟨fun h1=>ha1 (by rw [h1,h0]),fun h1=>ha2 (by rw [h1,hα,h0]),fun h1=>hb1 (by rw [h1,h0]),fun h1=>hb2 (by rw [h1,hα,h0]),?_⟩;rcases h with h1 | ⟨hv,hns⟩
    . exact Or.inl (π.injective (h1.trans (hα a).symm))
    . exact Or.inr ⟨e.injective hv,fun h=>hns ((Xr h0 hα hσ _).mp h)⟩
  have hb:∀u v:Fin (2*m),Xu h8 u v->Xu h7 (π u) (π v):=fun u v huv=>by
    induction huv with
    | refl=>exact rR
    | tail _ hs ih=>exact rL ih (hf _ _ hs)
  have hg:∀u v:Fin (2*m),Xu h7 u v->Xu h8 (π.symm u) (π.symm v):=fun u v huv=>by
    induction huv with
    | refl=>exact rR
    | @tail p q _ hs ih=>
      refine rL ih (h9 _ _ ?_);simpa using hs
  constructor
  . rintro ⟨hw,y,hy,rfl⟩;exact ⟨(Xr h0 hα hσ _).mp hw,π y,hb x y hy,rfl⟩
  . rintro ⟨hw,ha,hc,hyeq⟩;refine ⟨(Xr h0 hα hσ _).mpr hw,π.symm ha,by simpa using hg (π x) ha hc,e.injective (by change vertexOf h7 (π (π.symm ha))=_;rw [eA];exact hyeq)⟩
private lemma Xx {k m:ℕ} (K:LM k) (hK:I3C K)
    (e:Fin (k - 1)->ℕ) (Hs:∀i:Fin (k - 1),{x:RM (e i+2) // IBQ x})
    (N:LM m) (φ:Xa K e Hs ≃ Fin (2*m))
    (k9:φ (Xg K hK e Hs).1.root=rootDart N)
    (hj:∀x,φ ((Xg K hK e Hs).1.α x)=N.α (φ x))
    (hi:∀x,φ ((Xg K hK e Hs).1.σ x)=N.σ (φ x))
    (i:Fin (k - 1)) (y:Fin (2*(e i+2))) (hy:X9 K e Hs (Sum.inr ⟨i,y⟩)) (w:Vertex N) :
    w ∈ Xv N (φ ⟨Sum.inr ⟨i,y⟩,hy⟩)↔w=Xj K hK e Hs N φ hi (vertexOf K (X7 K i).1)\/
      w=Xj K hK e Hs N φ hi (vertexOf K (K.α (X7 K i).1)):=by
  classical
  let S:=Xg K hK e Hs;have hq:=Xk K hK e Hs N φ hi;have h7:=Xm K hK e Hs N φ hj hi;have hg:=Xs K hK e Hs N φ k9 hj hi
  have h8:∀(j:Fin (k - 1)) (a:Fin (2*(e j+2))) (ha:X9 K e Hs (Sum.inr ⟨j,a⟩)),
      φ ⟨Sum.inr ⟨j,a⟩,ha⟩≠rootDart N/\φ ⟨Sum.inr ⟨j,a⟩,ha⟩≠N.α (rootDart N):=fun j a ha=>by
    refine ⟨fun h=>?_,fun h=>?_⟩
    . rw [<- k9] at h;have h1:=cA Subtype.val (φ.injective h);rw [S.2.1] at h1;cases h1
    . rw [<- k9,<- hj] at h;have h1:=cA Subtype.val (φ.injective h)
      have kl:(S.1.α S.1.root).1=Sum.inl (K.α (rootDart K)):=by rw [S.2.1];exact S.2.2.1 _ (Or.inl rfl)
      rw [kl] at h1;cases h1
  constructor
  . rintro ⟨hw,d₂,kj,rfl⟩
    have ki:∀d:Fin (2*m),Xu N (φ ⟨Sum.inr ⟨i,y⟩,hy⟩) d->
        ∃(y':Fin (2*(e i+2))) (k1:X9 K e Hs (Sum.inr ⟨i,y'⟩)),
          d=φ ⟨Sum.inr ⟨i,y'⟩,k1⟩:=fun d hd=>by
      induction hd with
      | refl=>exact ⟨y,hy,rfl⟩
      | @tail a b _ hstep ih=>
        obtain ⟨hn,hh,rfl⟩:=ih;rcases hstep.2.2.2.2 with rfl | ⟨hv,kn⟩
        . have ka:X9 K e Hs (Sum.inr ⟨i,(Hs i).1.out.α hn⟩):=⟨fun h=>hh.2 (by rw [<- (Hs i).1.out.α_invol hn,h]),fun h=>hh.1 ((Hs i).1.out.α.injective h)⟩;exact ⟨(Hs i).1.out.α hn,ka,by rw [<- hj];exact cA φ (sE (S.2.2.2.1 i hn hh))⟩
        . let xb:=φ.symm b;have kp:φ xb=b:=φ.apply_symm_apply b
          have k7:Xd K e Hs ⟨Sum.inr ⟨i,hn⟩,hh⟩=none:=by
            cases hsk:Xd K e Hs ⟨Sum.inr ⟨i,hn⟩,hh⟩ with
            | none=>rfl
            | some dK=>exact absurd ((hg _).mpr ⟨vertexOf K dK,hq.2.1 _ dK hsk⟩) kn
          have ke:SameOrbit S.1.σ ⟨Sum.inr ⟨i,hn⟩,hh⟩ xb:=by
            obtain ⟨z,hz⟩:=qE (kp ▸ hv);exact ⟨z,φ.injective (by rw [Q7 φ S.1.σ N.σ hi,hz])⟩
          rcases hxb1:xb with ⟨dK | ⟨j,kf⟩,k4⟩
          . exact absurd ((sO _).symm ke) (S.2.2.2.2.2.1 xb _ dK (by rw [hxb1];rfl) k7)
          . rw [hxb1] at ke;have kq:i=j:=((S.2.2.2.2.2.2.1 i j hn kf hh k4 k7).mp ke).choose;subst kq;exact ⟨kf,k4,kp.symm.trans (cA φ hxb1)⟩
    obtain ⟨y',k1,rfl⟩:=ki d₂ kj
    cases hsk:Xd K e Hs ⟨Sum.inr ⟨i,y'⟩,k1⟩ with
    | none=>
      obtain ⟨vK,hvK⟩:=(hg _).mp hw;exact absurd hvK (hq.2.2 _ vK hsk)
    | some dK=>
      have k5:=(hq.2.1 ⟨Sum.inr ⟨i,y'⟩,k1⟩ dK hsk).symm;dsimp only [Xd] at hsk;split_ifs at hsk with h1 h2 <;> cases hsk
      . exact Or.inl k5
      . exact Or.inr k5
  ·
    let uH:=vertexOf (Hs i).1.out (rootDart (Hs i).1.out);let vH:=vertexOf (Hs i).1.out ((Hs i).1.out.α (rootDart (Hs i).1.out));have kk:=Xc (Hs i)
    have h9:∀(forb target:Vertex (Hs i).1.out),(forb=uH/\target=vH)\/(forb=vH/\target=uH)->
        ∀(a:Fin (2*(e i+2))) (ha:X9 K e Hs (Sum.inr ⟨i,a⟩)),vertexOf (Hs i).1.out a≠uH->vertexOf (Hs i).1.out a≠vH->
          ∃(b:Fin (2*(e i+2))) (hb:X9 K e Hs (Sum.inr ⟨i,b⟩)),Xu N (φ ⟨Sum.inr ⟨i,a⟩,ha⟩) (φ ⟨Sum.inr ⟨i,b⟩,hb⟩)/\
            vertexOf (Hs i).1.out b=target:=by
      intro forb target hft a ha ha1 ha2
      have k8:vertexOf (Hs i).1.out a≠forb:=by rcases hft with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> assumption
      have kd:∃p:(underlyingGraph (Hs i).1.out).Walk (vertexOf (Hs i).1.out a) target,
          ∀x ∈ p.support,x≠forb:=by
        rcases hft with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact (X4 (Hs i).1.out kk).2.1 _ k8
        . exact (X4 (Hs i).1.out kk).1 _ k8
      obtain ⟨p,hp⟩:=kd
      have ko:∀{q r:Vertex (Hs i).1.out} (wp:(underlyingGraph (Hs i).1.out).Walk q r),r=target->(∀x ∈ wp.support,x≠forb)->∀(c:Fin (2*(e i+2))) (hc:X9 K e Hs (Sum.inr ⟨i,c⟩)),vertexOf (Hs i).1.out c=q->
          ∃(b:Fin (2*(e i+2))) (hb:X9 K e Hs (Sum.inr ⟨i,b⟩)),Xu N (φ ⟨Sum.inr ⟨i,c⟩,hc⟩) (φ ⟨Sum.inr ⟨i,b⟩,hb⟩)/\
            vertexOf (Hs i).1.out b=target:=by
        intro q r wp;induction wp with
        | nil=>intro hr _ c hc hcq;exact ⟨c,hc,rR,hcq.trans hr⟩
        | @cons ho q₂ _ hq12 wp' ih=>
          intro hr hsup c hc hcq
          by_cases km:ho=target
          . exact ⟨c,hc,rR,hcq.trans km⟩
          . have k6:ho≠forb:=hsup ho (List.mem_cons_self ..)
            have hu:ho≠uH:=by rcases hft with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩;exact k6;exact km
            have ht:ho≠vH:=by rcases hft with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩;exact km;exact k6
            obtain ⟨_,d,hd1,hd2⟩:=hq12;have hl:X9 K e Hs (Sum.inr ⟨i,d⟩):=⟨fun h=>hu (by rw [<- hd1,h]),fun h=>ht (by rw [<- hd1,h])⟩;have k0:X9 K e Hs (Sum.inr ⟨i,(Hs i).1.out.α d⟩):=⟨fun h=>hl.2 (by rw [<- (Hs i).1.out.α_invol d,h]),fun h=>hl.1 ((Hs i).1.out.α.injective h)⟩
            have kn:¬ Xq N (vertexOf N (φ ⟨Sum.inr ⟨i,c⟩,hc⟩)):=fun hs=>by
              obtain ⟨vK,hvK⟩:=(hg _).mp hs;rw [<- h7.2.2.2.1 i c hc,hcq] at hvK;exact h7.2.2.2.2.2.1 i ho vK hu ht hvK.symm
            have kc:Xt N (φ ⟨Sum.inr ⟨i,c⟩,hc⟩) (φ ⟨Sum.inr ⟨i,d⟩,hl⟩):=⟨(h8 i c hc).1,(h8 i c hc).2,(h8 i d hl).1,(h8 i d hl).2,Or.inr ⟨by rw [<- h7.2.2.2.1,<- h7.2.2.2.1,hcq,hd1],kn⟩⟩;have kb:Xt N (φ ⟨Sum.inr ⟨i,d⟩,hl⟩) (φ ⟨Sum.inr ⟨i,(Hs i).1.out.α d⟩,k0⟩):=⟨(h8 i d hl).1,(h8 i d hl).2,(h8 i _ k0).1,(h8 i _ k0).2,Or.inl (by rw [<- hj];exact cA φ (sE (S.2.2.2.1 i d hl)).symm)⟩;obtain ⟨b,hb,hnet,hbt⟩:=ih hr (fun x hx=>hsup x (mC ho hx)) ((Hs i).1.out.α d) k0 hd2
            exact ⟨b,hb,rT (rS kc)
              (rT (rS kb) hnet),hbt⟩
      exact ko p rfl hp a ha rfl
    have k1:X9 K e Hs (Sum.inr ⟨i,(Hs i).1.out.α y⟩):=⟨fun h=>hy.2 (by rw [<- (Hs i).1.out.α_invol y,h]),fun h=>hy.1 ((Hs i).1.out.α.injective h)⟩;have hf:Xu N (φ ⟨Sum.inr ⟨i,y⟩,hy⟩) (φ ⟨Sum.inr ⟨i,(Hs i).1.out.α y⟩,k1⟩):=rS ⟨(h8 i y hy).1,(h8 i y hy).2,(h8 i _ k1).1,(h8 i _ k1).2,Or.inl (by rw [<- hj];exact cA φ (sE (S.2.2.2.1 i y hy)).symm)⟩;rintro (rfl | rfl)
    . refine ⟨(hg _).mpr ⟨_,rfl⟩,?_⟩
      by_cases kh:vertexOf (Hs i).1.out y=uH
      . exact ⟨φ ⟨Sum.inr ⟨i,y⟩,hy⟩,rR,by rw [<- h7.2.2.2.1,kh,h7.2.1 i]⟩
      . by_cases kg:vertexOf (Hs i).1.out y=vH
        . by_cases k3:vertexOf (Hs i).1.out ((Hs i).1.out.α y)=uH
          . exact ⟨φ ⟨Sum.inr ⟨i,(Hs i).1.out.α y⟩,k1⟩,hf,by rw [<- h7.2.2.2.1,k3,h7.2.1 i]⟩
          . have k2:vertexOf (Hs i).1.out ((Hs i).1.out.α y)≠vH:=fun h=>kk.2.1 y (kg.trans h.symm);obtain ⟨b,hb,hnet,hbu⟩:=h9 vH uH (Or.inr ⟨rfl,rfl⟩) _ k1 k3 k2;exact ⟨φ ⟨Sum.inr ⟨i,b⟩,hb⟩,rT hf hnet,by rw [<- h7.2.2.2.1,hbu,h7.2.1 i]⟩
        . obtain ⟨b,hb,hnet,hbu⟩:=h9 vH uH (Or.inr ⟨rfl,rfl⟩) y hy kh kg;exact ⟨φ ⟨Sum.inr ⟨i,b⟩,hb⟩,hnet,by rw [<- h7.2.2.2.1,hbu,h7.2.1 i]⟩
    . refine ⟨(hg _).mpr ⟨_,rfl⟩,?_⟩
      by_cases kg:vertexOf (Hs i).1.out y=vH
      . exact ⟨φ ⟨Sum.inr ⟨i,y⟩,hy⟩,rR,by rw [<- h7.2.2.2.1,kg,h7.2.2.1 i]⟩
      . by_cases kh:vertexOf (Hs i).1.out y=uH
        . by_cases k2:vertexOf (Hs i).1.out ((Hs i).1.out.α y)=vH
          . exact ⟨φ ⟨Sum.inr ⟨i,(Hs i).1.out.α y⟩,k1⟩,hf,by rw [<- h7.2.2.2.1,k2,h7.2.2.1 i]⟩
          . have k3:vertexOf (Hs i).1.out ((Hs i).1.out.α y)≠uH:=fun h=>kk.2.1 y (kh.trans h.symm);obtain ⟨b,hb,hnet,hbv⟩:=h9 uH vH (Or.inl ⟨rfl,rfl⟩) _ k1 k3 k2;exact ⟨φ ⟨Sum.inr ⟨i,b⟩,hb⟩,rT hf hnet,by rw [<- h7.2.2.2.1,hbv,h7.2.2.1 i]⟩
        . obtain ⟨b,hb,hnet,hbv⟩:=h9 uH vH (Or.inl ⟨rfl,rfl⟩) y hy kh kg;exact ⟨φ ⟨Sum.inr ⟨i,b⟩,hb⟩,hnet,by rw [<- h7.2.2.2.1,hbv,h7.2.2.1 i]⟩
private abbrev Xy (k:ℕ):=Σ (_K:{x:RM k // IsThreeConnectedQ x}) (e:Fin (k - 1)->ℕ),∀i:Fin (k - 1),{x:RM (e i+2) // IBQ x}
private lemma Xz {k:ℕ} (Kq:{x:RM k // IsThreeConnectedQ x}) :
    I3C Kq.1.out:=by
  have hq:Quotient.mk (mapIsoSetoid k) Kq.1.out=Kq.1:=Quotient.out_eq Kq.1;have h:=Kq.2;rw [<- hq] at h;exact h
private lemma J0 {k:ℕ} (hk:4≤ k) (e:Fin (k - 1)->ℕ) :
    1≤ ∑ i:Fin (k - 1),(e i+1):=by
  calc 1≤ k - 1:=by omega
    _=∑ _i:Fin (k - 1),1:=by simp
    _≤ ∑ i:Fin (k - 1),(e i+1):=Finset.sum_le_sum fun i _=>by omega
private noncomputable def subst (k:ℕ) (hk:4≤ k) (z:Xy k) :
    Σ m:ℕ,{x:RM (m+2) // IBQ x}:=
  let K:=z.1.1.out;let hK:=Xz z.1;let e:=z.2.1;let Hs:=z.2.2;let m:=(∑ i:Fin (k - 1),(e i+1)) - 1;have hsum:=J0 hk e
  have h7:Nat.card (Xa K e Hs)=2*(m+2):=by
    rw [Xb];dsimp only [m];omega
  let A:=(Xg K hK e Hs).1
  ⟨m,⟨A.ml h7,by
    obtain ⟨hm,φ,hφ0⟩:=A.mj h7;rw [A.mm h7 hm φ hφ0]
    exact Or.inr (Xp K hK e Hs (A.mi hm φ hφ0) φ
      (fun _=>by dsimp only [A,Zh.mi];simp)
      (fun _=>by dsimp only [A,Zh.mi];simp))⟩⟩
private lemma J1 (k:ℕ) (hk:4≤ k):Function.Injective (subst k hk):=by
  classical
  rintro ⟨v0,hi,h8⟩ ⟨kz,k3,hf⟩ heq;have hao:(∑ i:Fin (k - 1),(hi i+1)) - 1=(∑ i:Fin (k - 1),(k3 i+1)) - 1:=cA Sigma.fst heq;have hsum1:=J0 hk hi;have hsum2:=J0 hk k3;let m:=(∑ i:Fin (k - 1),(hi i+1)) - 1
  have vh:Nat.card (Xa v0.1.out hi h8)=2*(m+2):=by
    rw [Xb];dsimp only [m];omega
  have v4:Nat.card (Xa kz.1.out k3 hf)=2*(m+2):=by
    rw [Xb];dsimp only [m];omega
  let h7:=v0.1.out;have k4:=Xz v0;let ho:=kz.1.out;have kh:=Xz kz;let hq:=Xg h7 k4 hi h8;let hp:=Xg ho kh k3 hf
  have hae:hq.1.ml vh=hp.1.ml v4:=by
    have h1:(subst k hk ⟨v0,hi,h8⟩).2.1 ≍ (subst k hk ⟨kz,k3,hf⟩).2.1:=by rw [heq]
    have h2:∀(hac ham:ℕ) (_hn:hac=ham) (hbf:Nat.card (Xa ho k3 hf)=2*(hac+2))
        (hbe:Nat.card (Xa ho k3 hf)=2*(ham+2)),
        hp.1.ml hbf ≍ hp.1.ml hbe:=by
      rintro hac _ rfl _ _;rfl
    exact eHq (h1.trans (h2 _ _ hao.symm (by rw [Xb];omega) v4))
  obtain ⟨π,hπ0,hπα,hπσ⟩:=(hq.1.mn hp.1 vh v4).mp hae;obtain ⟨hm,ht,kl⟩:=hq.1.mj vh;obtain ⟨_,k0,kk⟩:=hp.1.mj v4;let kd:=hq.1.mi hm ht kl;let ka:=hp.1.mi hm k0 kk
  have kt:∀x,ht (hq.1.α x)=kd.α (ht x):=fun _=>by simp [kd,Zh.mi]
  have k7:∀x,ht (hq.1.σ x)=kd.σ (ht x):=fun _=>by simp [kd,Zh.mi]
  have ks:∀x,k0 (hp.1.α x)=ka.α (k0 x):=fun _=>by simp [ka,Zh.mi]
  have k6:∀x,k0 (hp.1.σ x)=ka.σ (k0 x):=fun _=>by simp [ka,Zh.mi]
  let ha3:Pm (Fin (2*(m+2))):=ht.symm.trans (π.trans k0)
  have vo:ha3 (rootDart kd)=rootDart ka:=by
    have hbb:ht hq.1.root=rootDart kd:=Fin.ext (cA Fin.val kl);have hba:k0 hp.1.root=rootDart ka:=Fin.ext (cA Fin.val kk);change k0 (π (ht.symm (rootDart kd)))=rootDart ka;rw [<- hbb,eS,hπ0,hba]
  have va:∀d,ha3 (kd.α d)=ka.α (ha3 d):=fun d=>by
    change k0 (π (ht.symm (ht (hq.1.α (ht.symm d)))))=k0 (hp.1.α (k0.symm (k0 (π (ht.symm d)))));simp [hπα]
  have v1:∀d,ha3 (kd.σ d)=ka.σ (ha3 d):=fun d=>by
    change k0 (π (ht.symm (ht (hq.1.σ (ht.symm d)))))=k0 (hp.1.σ (k0.symm (k0 (π (ht.symm d)))));simp [hπσ]
  let eN:=mapIso_vertexEquiv v1
  have vg:∀x,eN (vertexOf kd (ht x))=vertexOf ka (k0 (π x)):=fun x=>by
    change vertexOf ka (k0 (π (ht.symm (ht x))))=_;simp
  have ky:=Xk h7 k4 hi h8 kd ht k7;have ke:=Xk ho kh k3 hf ka k0 k6;have ha0:=Xs h7 k4 hi h8 kd ht kl kt k7;have vz:=Xs ho kh k3 hf ka k0 kk ks k6
  have v5:∀v:Vertex h7,∃v':Vertex ho,Xj ho kh k3 hf ka k0 k6 v'=eN (Xj h7 k4 hi h8 kd ht k7 v):=fun v=>
    (vz _).mp ((Xr vo va v1 _).mp ((ha0 _).mpr ⟨v,rfl⟩))
  let kw:Vertex h7->Vertex ho:=fun v=>(v5 v).choose;have ku:∀v,Xj ho kh k3 hf ka k0 k6 (kw v)=eN (Xj h7 k4 hi h8 kd ht k7 v):=fun v=>(v5 v).choose_spec;have kg:Function.Injective kw:=fun u v h=>ky.1 (eN.injective (by rw [<- ku u,<- ku v,h]))
  have ko:∀(x:Xa h7 hi h8) (d₁:Fin (2*k)),Xd h7 hi h8 x=some d₁->
      ∃d₂:Fin (2*k),Xd ho k3 hf (π x)=some d₂/\vertexOf ho d₂=kw (vertexOf h7 d₁)/\
        vertexOf ho (ho.α d₂)=kw (vertexOf h7 (h7.α d₁)):=by
    intro x d₁ hx
    have hb5:Xj ho kh k3 hf ka k0 k6 (kw (vertexOf h7 d₁))=vertexOf ka (k0 (π x)):=by
      rw [ku,ky.2.1 x d₁ hx,vg]
    cases k1:Xd ho k3 hf (π x) with
    | none=>exact absurd hb5 (ke.2.2 (π x) _ k1)
    | some d₂=>
      have vr:vertexOf ho d₂=kw (vertexOf h7 d₁):=ke.1 ((ke.2.1 (π x) d₂ k1).trans hb5.symm);refine ⟨d₂,rfl,vr,?_⟩;rcases hx1:x with ⟨a | ⟨i,y⟩,hkeep⟩
      . rw [hx1] at hx;simp only [Xd,Option.some.injEq] at hx;subst hx;rcases hkeep with rfl | rfl
        . have vn:π ⟨Sum.inl (rootDart h7),Or.inl rfl⟩=⟨Sum.inl (rootDart ho),Or.inl rfl⟩:=by
            rw [<- hq.2.1,hπ0,hp.2.1]
          rw [hx1,vn] at k1;simp only [Xd,Option.some.injEq] at k1;subst k1
          have vm:π ⟨Sum.inl (h7.α (rootDart h7)),Or.inr rfl⟩=⟨Sum.inl (ho.α (rootDart ho)),Or.inr rfl⟩:=by
            have h1:hq.1.α hq.1.root=⟨Sum.inl (h7.α (rootDart h7)),Or.inr rfl⟩:=sE (by rw [hq.2.1];exact hq.2.2.1 _ (Or.inl rfl));have h2:hp.1.α hp.1.root=⟨Sum.inl (ho.α (rootDart ho)),Or.inr rfl⟩:=sE (by rw [hp.2.1];exact hp.2.2.1 _ (Or.inl rfl));rw [<- h1,hπα,hπ0,h2]
          exact ke.1 (by rw [ku,ky.2.1 ⟨Sum.inl (h7.α (rootDart h7)),Or.inr rfl⟩ _ rfl,vg,vm];exact (ke.2.1 _ _ rfl))
        . have vm:π ⟨Sum.inl (h7.α (rootDart h7)),Or.inr rfl⟩=⟨Sum.inl (ho.α (rootDart ho)),Or.inr rfl⟩:=by
            have h1:hq.1.α hq.1.root=⟨Sum.inl (h7.α (rootDart h7)),Or.inr rfl⟩:=sE (by rw [hq.2.1];exact hq.2.2.1 _ (Or.inl rfl));have h2:hp.1.α hp.1.root=⟨Sum.inl (ho.α (rootDart ho)),Or.inr rfl⟩:=sE (by rw [hp.2.1];exact hp.2.2.1 _ (Or.inl rfl));rw [<- h1,hπα,hπ0,h2]
          rw [hx1,vm] at k1;simp only [Xd,Option.some.injEq] at k1;subst k1;rw [h7.α_invol,ho.α_invol]
          have vn:π ⟨Sum.inl (rootDart h7),Or.inl rfl⟩=⟨Sum.inl (rootDart ho),Or.inl rfl⟩:=by
            rw [<- hq.2.1,hπ0,hp.2.1]
          exact ke.1 (by rw [ku,ky.2.1 ⟨Sum.inl (rootDart h7),Or.inl rfl⟩ _ rfl,vg,vn];exact (ke.2.1 _ _ rfl))
      ·
        rcases hπx:π x with ⟨b | ⟨j,y₂⟩,hkeep₂⟩
        . exfalso;rcases hkeep₂ with rfl | rfl
          . have h1:x=hq.1.root:=π.injective (hπx.trans (hp.2.1.symm.trans hπ0.symm));rw [hx1,hq.2.1] at h1;exact Sum.inr_ne_inl (cA Subtype.val h1)
          . have h2:hp.1.α hp.1.root=⟨Sum.inl (ho.α (rootDart ho)),Or.inr rfl⟩:=sE (by rw [hp.2.1];exact hp.2.2.1 _ (Or.inl rfl));have h1:x=hq.1.α hq.1.root:=π.injective (hπx.trans (h2.symm.trans (by rw [<- hπ0,<- hπα])))
            have h1':(hq.1.α hq.1.root).1=Sum.inl (h7.α (rootDart h7)):=by rw [hq.2.1];exact hq.2.2.1 _ (Or.inl rfl)
            have h3:=cA Subtype.val h1;rw [hx1,h1'] at h3;cases h3
        . have hai:d₁=(X7 h7 i).1\/d₁=h7.α (X7 h7 i).1:=by
            rw [hx1] at hx;dsimp only [Xd] at hx;split_ifs at hx with h1 h2 <;> cases hx;exact Or.inl rfl;exact Or.inr rfl
          have v3:d₂=(X7 ho j).1\/d₂=ho.α (X7 ho j).1:=by
            rw [hπx] at k1;dsimp only [Xd] at k1;split_ifs at k1 with h1 h2 <;> cases k1;exact Or.inl rfl;exact Or.inr rfl
          have v7:Xj ho kh k3 hf ka k0 k6 (kw (vertexOf h7 (h7.α d₁))) ∈ Xv ka (k0 (π x)):=by
            rw [ku,show k0 (π x)=ha3 (ht x) from by simp [ha3]]
            rw [<- Xw vo va v1,hx1,Xx h7 k4 hi h8 kd ht kl kt k7];rcases hai with rfl | rfl
            . exact Or.inr rfl
            . rw [h7.α_invol];exact Or.inl rfl
          rw [hπx,Xx ho kh k3 hf ka k0 kk ks k6] at v7;rcases v7 with h | h
          . have vy:=ke.1 h;rcases v3 with rfl | rfl
            . exact absurd (kg (vy.trans vr).symm) (k4.2.1 d₁)
            . rw [ho.α_invol];exact vy.symm
          . have vy:=ke.1 h;rcases v3 with rfl | rfl
            . exact vy.symm
            . exact absurd (kg (vy.trans vr).symm) (k4.2.1 d₁)
  let fK:Fin (2*k)->Fin (2*k):=fun d=>
    (ko (Xh h7 hi h8 d).choose d (Xh h7 hi h8 d).choose_spec).choose
  have k2:∀d,vertexOf ho (fK d)=kw (vertexOf h7 d)/\vertexOf ho (ho.α (fK d))=kw (vertexOf h7 (h7.α d)):=fun d=>
    (ko _ d (Xh h7 hi h8 d).choose_spec).choose_spec.2
  have kn:∀(x:Xa h7 hi h8) (d:Fin (2*k)),
      Xd h7 hi h8 x=some d->Xd ho k3 hf (π x)=some (fK d):=fun x d hx=>by
    obtain ⟨d₂,k1,hv1,hv2⟩:=ko x d hx;have v3:d₂=fK d:=kh.2.2.1 d₂ (fK d) (hv1.trans (k2 d).1.symm) (hv2.trans (k2 d).2.symm);rw [k1,v3]
  have ha8:Function.Injective fK:=fun a b h=>
    k4.2.2.1 a b (kg ((k2 a).1.symm.trans (by rw [h];exact (k2 b).1)))
      (kg ((k2 a).2.symm.trans (by rw [h];exact (k2 b).2)))
  let vi:Pm (Fin (2*k)):=Equiv.ofBijective fK ((Finite.injective_iff_bijective).mp ha8)
  have ha9:vi (rootDart h7)=rootDart ho:=by
    have h1:=kn ⟨Sum.inl (rootDart h7),Or.inl rfl⟩ (rootDart h7) rfl
    have vn:π ⟨Sum.inl (rootDart h7),Or.inl rfl⟩=⟨Sum.inl (rootDart ho),Or.inl rfl⟩:=by
      rw [<- hq.2.1,hπ0,hp.2.1]
    rw [vn] at h1;exact Option.some.inj h1.symm
  have vq:∀d,vi (h7.α d)=ho.α (vi d):=fun d=>
    kh.2.2.1 _ _ ((k2 (h7.α d)).1.trans (k2 d).2.symm)
      (by rw [ho.α_invol];exact (k2 (h7.α d)).2.trans (by rw [h7.α_invol];exact (k2 d).1.symm))
  have kr:∀(y:Xa ho k3 hf) (d₂:Fin (2*k)),Xd ho k3 hf y=some d₂->Xd ho k3 hf (hp.1.σ y)≠some d₂->
      Xd ho k3 hf (hp.1.σ y)=some (ho.σ d₂):=by
    intro y d₂ hy hne;rcases y with ⟨a | ⟨j,w⟩,hkeep⟩
    . simp only [Xd,Option.some.injEq] at hy;subst hy;exact hp.2.2.2.2.2.2.2.2.1 a hkeep
    . by_cases hb7:w=(hf j).1.out.σ⁻¹ (rootDart (hf j).1.out)
      . subst hb7
        have hb1:d₂=(X7 ho j).1:=by
          dsimp only [Xd] at hy;rw [if_pos ⟨-1,rfl⟩] at hy;exact Option.some.inj hy.symm
        subst hb1;exact hp.2.2.2.2.2.2.2.2.2.1 j hkeep
      . by_cases hb6:w=(hf j).1.out.σ⁻¹ ((hf j).1.out.α (rootDart (hf j).1.out))
        . subst hb6
          have hnr:¬ SameOrbit (hf j).1.out.σ (rootDart (hf j).1.out)
              ((hf j).1.out.σ⁻¹ ((hf j).1.out.α (rootDart (hf j).1.out))):=fun h=>
            (Xc (hf j)).2.1 (rootDart (hf j).1.out)
              (qS ((sO _).trans h ⟨1,by rw [zpow_one];exact eA _ _⟩))
          have hb1:d₂=ho.α (X7 ho j).1:=by
            dsimp only [Xd] at hy;rw [if_neg hnr,if_pos ⟨-1,rfl⟩] at hy;exact Option.some.inj hy.symm
          subst hb1;exact hp.2.2.2.2.2.2.2.2.2.2 j hkeep
        . exfalso;apply hne;have v6:=hp.2.2.2.2.2.2.2.1 j w hkeep hb7 hb6;dsimp only [Xd] at hy ⊢;rw [v6];dsimp only;have v9:SameOrbit (hf j).1.out.σ (rootDart (hf j).1.out) w↔SameOrbit (hf j).1.out.σ (rootDart (hf j).1.out) ((hf j).1.out.σ w):=⟨fun h=>(sO _).trans h ⟨1,by simp⟩,fun h=>(sO _).trans h ⟨-1,by change (hf j).1.out.σ.symm ((hf j).1.out.σ w)=w;simp⟩⟩
          have v8:SameOrbit (hf j).1.out.σ ((hf j).1.out.α (rootDart (hf j).1.out)) w↔SameOrbit (hf j).1.out.σ ((hf j).1.out.α (rootDart (hf j).1.out)) ((hf j).1.out.σ w):=⟨fun h=>(sO _).trans h ⟨1,by simp⟩,fun h=>(sO _).trans h ⟨-1,by change (hf j).1.out.σ.symm ((hf j).1.out.σ w)=w;simp⟩⟩;rw [<- v9,<- v8];exact hy
  have vp:∀d,vi (h7.σ d)=ho.σ (vi d):=fun d=>by
    have vw:∃x:Xa h7 hi h8,Xd h7 hi h8 x=some d/\
        Xd h7 hi h8 (hq.1.σ x)=some (h7.σ d):=by
      by_cases hr:d=rootDart h7\/d=h7.α (rootDart h7)
      . exact ⟨⟨Sum.inl d,hr⟩,rfl,hq.2.2.2.2.2.2.2.2.1 d hr⟩
      . push Not at hr
        by_cases hb8:d < h7.α d
        . let i:=(X7 h7).symm ⟨d,hr.1,hr.2,hb8⟩;have hb9:(X7 h7 i).1=d:=cA Subtype.val (eA (X7 h7) _);have hal:=Xc (h8 i);obtain ⟨du,hdu1,_,hduv⟩:=(X4 (h8 i).1.out hal).2.2.1
          have vu:(h8 i).1.out.σ⁻¹ (rootDart (h8 i).1.out)≠rootDart (h8 i).1.out:=fun h=>hdu1 (by
            have kv:(h8 i).1.out.σ (rootDart (h8 i).1.out)=rootDart (h8 i).1.out:=(cA (h8 i).1.out.σ h.symm).trans (eA _ _);obtain ⟨z,hz⟩:=qE hduv
            have h1:∀w:ℤ,((h8 i).1.out.σ ^ w) (rootDart (h8 i).1.out)=rootDart (h8 i).1.out:=fun w=>by
              simpa using (Q7 (fun _:Unit=>rootDart (h8 i).1.out) (1:Pm Unit) (h8 i).1.out.σ
                (fun _=>kv.symm) w ()).symm
            have h2:=cA ((h8 i).1.out.σ ^ (-z)) hz;rw [<- pM,<- zpow_add,neg_add_cancel,zpow_zero,Equiv.Perm.one_apply,h1 (-z)] at h2;exact h2)
          have vc:(h8 i).1.out.σ⁻¹ (rootDart (h8 i).1.out)≠(h8 i).1.out.α (rootDart (h8 i).1.out):=fun h=>
            hal.2.1 (rootDart (h8 i).1.out) (qS ⟨-1,by rw [zpow_neg_one];exact h⟩)
          refine ⟨⟨Sum.inr ⟨i,(h8 i).1.out.σ⁻¹ (rootDart (h8 i).1.out)⟩,⟨vu,vc⟩⟩,?_,?_⟩
          . dsimp only [Xd];rw [if_pos ⟨-1,rfl⟩,hb9]
          . rw [<- hb9];exact hq.2.2.2.2.2.2.2.2.2.1 i _
        . have hgt:h7.α d < d:=lt_of_le_of_ne (not_lt.mp hb8) (h7.α_fpfree d);have haa:h7.α d≠rootDart h7/\h7.α d≠h7.α (rootDart h7):=⟨fun h=>hr.2 (by rw [<- h7.α_invol d,h]),fun h=>hr.1 (h7.α.injective h)⟩;let i:=(X7 h7).symm ⟨h7.α d,haa.1,haa.2,by rwa [h7.α_invol]⟩
          have har:h7.α (X7 h7 i).1=d:=by
            rw [show (X7 h7 i).1=h7.α d from cA Subtype.val (eA (X7 h7) _),h7.α_invol]
          have hal:=Xc (h8 i);obtain ⟨dv,_,hdv2,hdvv⟩:=(X4 (h8 i).1.out hal).2.2.2.1
          have vc:(h8 i).1.out.σ⁻¹ ((h8 i).1.out.α (rootDart (h8 i).1.out))≠(h8 i).1.out.α (rootDart (h8 i).1.out):=fun h=>hdv2 (by
            have kv:(h8 i).1.out.σ ((h8 i).1.out.α (rootDart (h8 i).1.out))=(h8 i).1.out.α (rootDart (h8 i).1.out):=(cA (h8 i).1.out.σ h.symm).trans (eA _ _);obtain ⟨z,hz⟩:=qE hdvv
            have h1:∀w:ℤ,((h8 i).1.out.σ ^ w) ((h8 i).1.out.α (rootDart (h8 i).1.out))=
                (h8 i).1.out.α (rootDart (h8 i).1.out):=fun w=>by
              simpa using (Q7 (fun _:Unit=>(h8 i).1.out.α (rootDart (h8 i).1.out)) (1:Pm Unit)
                (h8 i).1.out.σ (fun _=>kv.symm) w ()).symm
            have h2:=cA ((h8 i).1.out.σ ^ (-z)) hz;rw [<- pM,<- zpow_add,neg_add_cancel,zpow_zero,Equiv.Perm.one_apply,h1 (-z)] at h2;exact h2)
          have vu:(h8 i).1.out.σ⁻¹ ((h8 i).1.out.α (rootDart (h8 i).1.out))≠rootDart (h8 i).1.out:=fun h=>
            hal.2.1 (rootDart (h8 i).1.out) (qS ⟨1,by rw [zpow_one];exact (cA (h8 i).1.out.σ h.symm).trans (eA _ _)⟩)
          have hnr:¬ SameOrbit (h8 i).1.out.σ (rootDart (h8 i).1.out)
              ((h8 i).1.out.σ⁻¹ ((h8 i).1.out.α (rootDart (h8 i).1.out))):=fun h=>
            hal.2.1 (rootDart (h8 i).1.out) (qS ((sO _).trans h
              ⟨1,by rw [zpow_one];exact eA _ _⟩))
          refine ⟨⟨Sum.inr ⟨i,(h8 i).1.out.σ⁻¹ ((h8 i).1.out.α (rootDart (h8 i).1.out))⟩,⟨vu,vc⟩⟩,?_,?_⟩
          . dsimp only [Xd];rw [if_neg hnr,if_pos ⟨-1,rfl⟩,har]
          . rw [<- har];exact hq.2.2.2.2.2.2.2.2.2.2 i _
    obtain ⟨x,hx1,hx2⟩:=vw;have h1:Xd ho k3 hf (π x)=some (vi d):=kn x d hx1
    have h2:Xd ho k3 hf (hp.1.σ (π x))=some (vi (h7.σ d)):=by rw [<- hπσ];exact kn _ _ hx2
    have hne:Xd ho k3 hf (hp.1.σ (π x))≠some (vi d):=by
      rw [h2];exact fun h=>threeConn_σ_ne_self h7 k4 d (vi.injective (Option.some.inj h))
    exact Option.some.inj (h2.symm.trans (kr (π x) (vi d) h1 hne))
  have hat:v0=kz:=sE (by
    rw [<- Quotient.out_eq v0.1,<- Quotient.out_eq kz.1];exact qS ⟨vi,ha9,vq,vp⟩)
  subst hat
  have vj:vi=Equiv.refl _:=Zh.mh (Zi h7) (Zi h7) ha9 vq vp rfl (fun _=>rfl) (fun _=>rfl)
  have vs:∀v,kw v=v:=fun v=>by
    induction v using Quotient.ind with | _ d=>
    have h1:=(k2 d).1;change vertexOf h7 (vi d)=_ at h1;rw [vj] at h1;exact h1.symm
  have kc:∀(x:Xa h7 hi h8) (d:Fin (2*k)),
      Xd h7 hi h8 x=some d->Xd h7 k3 hf (π x)=some d:=fun x d hx=>by
    have h1:=kn x d hx;change _=some (vi d) at h1;rwa [vj] at h1
  have hn:∀(i:Fin (k - 1)) (y:Fin (2*(hi i+2))) (hy:X9 h7 hi h8 (Sum.inr ⟨i,y⟩)),
      ∃(y':Fin (2*(k3 i+2))) (kx:X9 h7 k3 hf (Sum.inr ⟨i,y'⟩)),
        π ⟨Sum.inr ⟨i,y⟩,hy⟩=⟨Sum.inr ⟨i,y'⟩,kx⟩:=fun i y hy=>by
    rcases hπx:π ⟨Sum.inr ⟨i,y⟩,hy⟩ with ⟨b | ⟨j,y'⟩,kx⟩
    . exfalso;rcases kx with rfl | rfl
      . have h1:(⟨Sum.inr ⟨i,y⟩,hy⟩:Xa h7 hi h8)=hq.1.root:=π.injective (hπx.trans (hp.2.1.symm.trans hπ0.symm));rw [hq.2.1] at h1;exact Sum.inr_ne_inl (cA Subtype.val h1)
      . have h2:hp.1.α hp.1.root=⟨Sum.inl (h7.α (rootDart h7)),Or.inr rfl⟩:=sE (by rw [hp.2.1];exact hp.2.2.1 _ (Or.inl rfl));have h1:(⟨Sum.inr ⟨i,y⟩,hy⟩:Xa h7 hi h8)=hq.1.α hq.1.root:=π.injective (hπx.trans (h2.symm.trans (by rw [<- hπ0,<- hπα])))
        have h1':(hq.1.α hq.1.root).1=Sum.inl (h7.α (rootDart h7)):=by rw [hq.2.1];exact hq.2.2.1 _ (Or.inl rfl)
        have h3:=cA Subtype.val h1;rw [h1'] at h3;cases h3
    . have vk:∀v:Vertex h7,(v=vertexOf h7 (X7 h7 i).1\/v=vertexOf h7 (h7.α (X7 h7 i).1))↔
          (v=vertexOf h7 (X7 h7 j).1\/v=vertexOf h7 (h7.α (X7 h7 j).1)):=fun v=>by
        have h1:Xj h7 k4 hi h8 kd ht k7 v ∈ Xv kd (ht ⟨Sum.inr ⟨i,y⟩,hy⟩)↔eN (Xj h7 k4 hi h8 kd ht k7 v) ∈ Xv ka (ha3 (ht ⟨Sum.inr ⟨i,y⟩,hy⟩)):=Xw vo va v1 _ _
        have h2:ha3 (ht ⟨Sum.inr ⟨i,y⟩,hy⟩)=k0 ⟨Sum.inr ⟨j,y'⟩,kx⟩:=by simp [ha3,hπx]
        have h3:eN (Xj h7 k4 hi h8 kd ht k7 v)=Xj h7 k4 k3 hf ka k0 k6 v:=by
          rw [<- ku,vs]
        rw [h2,h3,Xx h7 k4 hi h8 kd ht kl kt k7,Xx h7 k4 k3 hf ka k0 kk ks k6] at h1
        exact ⟨fun h=>by
          have:=h1.mp (h.imp (cA _) (cA _))
          exact this.imp (fun h'=>ke.1 h') (fun h'=>ke.1 h'),
          fun h=>by
          have:=h1.mpr (h.imp (cA _) (cA _))
          exact this.imp (fun h'=>ky.1 h') (fun h'=>ky.1 h')⟩
      have hbd:i=j:=by
        have hu:=(vk (vertexOf h7 (X7 h7 i).1)).mp (Or.inl rfl);have hv:=(vk (vertexOf h7 (h7.α (X7 h7 i).1))).mp (Or.inr rfl);rcases hu with hu | hu <;> rcases hv with hv | hv
        . exact absurd (hu.trans hv.symm) (k4.2.1 _)
        . exact (X7 h7).injective (sE (k4.2.2.1 _ _ hu hv))
        . have hb2:=k4.2.2.1 (X7 h7 i).1 (h7.α (X7 h7 j).1) hu (by rwa [h7.α_invol]);have hap:=(X7 h7 i).2.2.2;have hb0:=(X7 h7 j).2.2.2;rw [hb2,h7.α_invol] at hap;exact absurd hap (lt_asymm hb0)
        . exact absurd (hu.trans hv.symm) (k4.2.1 _)
      subst hbd;exact ⟨y',kx,rfl⟩
  have hl:∀(i:Fin (k - 1)) (y':Fin (2*(k3 i+2))) (kx:X9 h7 k3 hf (Sum.inr ⟨i,y'⟩)),
      ∃(y:Fin (2*(hi i+2))) (hy:X9 h7 hi h8 (Sum.inr ⟨i,y⟩)),
        π.symm ⟨Sum.inr ⟨i,y'⟩,kx⟩=⟨Sum.inr ⟨i,y⟩,hy⟩:=fun i y' kx=>by
    rcases hx:π.symm ⟨Sum.inr ⟨i,y'⟩,kx⟩ with ⟨b | ⟨j,y⟩,hy⟩
    . exfalso;have h1:=cA π hx;rw [eA] at h1;rcases hy with rfl | rfl
      . have h2:π ⟨Sum.inl (rootDart h7),Or.inl rfl⟩=⟨Sum.inl (rootDart h7),Or.inl rfl⟩:=by rw [<- hq.2.1,hπ0,hp.2.1]
        rw [h2] at h1;exact Sum.inr_ne_inl (cA Subtype.val h1)
      . have h2:π ⟨Sum.inl (h7.α (rootDart h7)),Or.inr rfl⟩=⟨Sum.inl (h7.α (rootDart h7)),Or.inr rfl⟩:=by
          have hbh:hq.1.α hq.1.root=⟨Sum.inl (h7.α (rootDart h7)),Or.inr rfl⟩:=sE (by rw [hq.2.1];exact hq.2.2.1 _ (Or.inl rfl));have hbg:hp.1.α hp.1.root=⟨Sum.inl (h7.α (rootDart h7)),Or.inr rfl⟩:=sE (by rw [hp.2.1];exact hp.2.2.1 _ (Or.inl rfl));rw [<- hbh,hπα,hπ0,hbg]
        rw [h2] at h1;exact Sum.inr_ne_inl (cA Subtype.val h1)
    . obtain ⟨y'',hy'',hπy⟩:=hn j y hy;have h1:=cA π hx;rw [eA,hπy] at h1;have hbc:j=i:=(cA Sigma.fst (srI (cA Subtype.val h1))).symm;subst hbc;exact ⟨y,hy,rfl⟩
  have haq:hi=k3:=by
    funext i;let hb4:={y:Fin (2*(hi i+2)) // X9 h7 hi h8 (Sum.inr ⟨i,y⟩)};let hb3:={y:Fin (2*(k3 i+2)) // X9 h7 k3 hf (Sum.inr ⟨i,y⟩)}
    let hau:hb4 ≃ hb3:=
      { toFun:=fun ⟨y,hy⟩=>⟨(hn i y hy).choose,(hn i y hy).choose_spec.choose⟩
        invFun:=fun ⟨y',kx⟩=>⟨(hl i y' kx).choose,(hl i y' kx).choose_spec.choose⟩
        left_inv:=fun ⟨y,hy⟩=>sE (by
          have h1:=(hn i y hy).choose_spec.choose_spec;have h2:=(hl i _ (hn i y hy).choose_spec.choose).choose_spec.choose_spec;have h3:=(cA π.symm h1).trans h2;rw [eS] at h3;exact eHq (sgI (srI (cA Subtype.val h3))).2.symm)
        right_inv:=fun ⟨y',kx⟩=>sE (by
          have h1:=(hl i y' kx).choose_spec.choose_spec;have h2:=(hn i _ (hl i y' kx).choose_spec.choose).choose_spec.choose_spec;have h3:=(cA π h1).trans h2;rw [eA] at h3;exact eHq (sgI (srI (cA Subtype.val h3))).2.symm) }
    have vl:∀(n:ℕ) (H:LM (n+2)),
        Nat.card {y:Fin (2*(n+2)) // y≠rootDart H/\y≠H.α (rootDart H)}=2*(n+1):=fun n H=>by
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
      have hs:Finset.univ.filter (fun y:Fin (2*(n+2))=>y≠rootDart H/\y≠H.α (rootDart H))=univ \ {rootDart H,H.α (rootDart H)}:=by ext y;simp [not_or]
      rw [hs,Finset.card_sdiff,Finset.inter_univ,Finset.card_univ,Fintype.card_fin,Finset.card_pair (H.α_fpfree (rootDart H)).symm];omega
    have has:=nCC hau;change Nat.card {y // y≠rootDart (h8 i).1.out/\y≠(h8 i).1.out.α (rootDart (h8 i).1.out)}=Nat.card {y // y≠rootDart (hf i).1.out/\y≠(hf i).1.out.α (rootDart (hf i).1.out)} at has;rw [vl,vl] at has;omega
  subst haq
  have haj:h8=hf:=by
    funext i;let h9:=(h8 i).1.out;let hh:=(hf i).1.out;let hj:=rootDart h9;let hg:=h9.α hj;let k9:=rootDart hh;let k5:=hh.α k9;have vt:hj≠hg:=(h9.α_fpfree hj).symm;have haf:k9≠k5:=(hh.α_fpfree k9).symm
    let hak:Fin (2*(hi i+2))->Fin (2*(hi i+2)):=fun y=>
      if h1:y=hj then k9
      else if h2:y=hg then k5
      else (hn i y ⟨h1,h2⟩).choose
    let had:Fin (2*(hi i+2))->Fin (2*(hi i+2)):=fun y'=>
      if h1:y'=k9 then hj
      else if h2:y'=k5 then hg
      else (hl i y' ⟨h1,h2⟩).choose
    let k8:Pm (Fin (2*(hi i+2))):=
      { toFun:=hak,invFun:=had
        left_inv:=fun y=>by
          dsimp only [hak,had]
          by_cases h1:y=hj
          . rw [dif_pos h1,dif_pos rfl];exact h1.symm
          . rw [dif_neg h1]
            by_cases h2:y=hg
            . rw [dif_pos h2,dif_neg haf.symm,dif_pos rfl];exact h2.symm
            . rw [dif_neg h2];have hc:=(hn i y ⟨h1,h2⟩).choose_spec.choose;rw [dif_neg hc.1,dif_neg hc.2];have ha:=(hn i y ⟨h1,h2⟩).choose_spec.choose_spec;have hb:=(hl i _ hc).choose_spec.choose_spec;have h3:=(cA π.symm ha).trans hb;rw [eS] at h3;exact eHq (sgI (srI (cA Subtype.val h3))).2.symm
        right_inv:=fun y'=>by
          dsimp only [hak,had]
          by_cases h1:y'=k9
          . rw [dif_pos h1,dif_pos rfl];exact h1.symm
          . rw [dif_neg h1]
            by_cases h2:y'=k5
            . rw [dif_pos h2,dif_neg vt.symm,dif_pos rfl];exact h2.symm
            . rw [dif_neg h2];have hc:=(hl i y' ⟨h1,h2⟩).choose_spec.choose;rw [dif_neg hc.1,dif_neg hc.2];have ha:=(hl i y' ⟨h1,h2⟩).choose_spec.choose_spec;have hb:=(hn i _ hc).choose_spec.choose_spec;have h3:=(cA π ha).trans hb;rw [eA] at h3;exact eHq (sgI (srI (cA Subtype.val h3))).2.symm }
    have kj:k8 hj=k9:=by simp [k8,hak]
    have kf:k8 hg=k5:=by simp [k8,hak,vt.symm]
    have kb:∀(y:Fin (2*(hi i+2))) (hy:X9 h7 hi h8 (Sum.inr ⟨i,y⟩)),
        ∃kx:X9 h7 hi hf (Sum.inr ⟨i,k8 y⟩),
          π ⟨Sum.inr ⟨i,y⟩,hy⟩=⟨Sum.inr ⟨i,k8 y⟩,kx⟩:=fun y hy=>by
      have heq:k8 y=(hn i y hy).choose:=by
        dsimp only [k8,hak,Equiv.coe_fn_mk];rw [dif_neg hy.1,dif_neg hy.2]
      refine ⟨heq ▸ (hn i y hy).choose_spec.choose,?_⟩;simpa [heq] using (hn i y hy).choose_spec.choose_spec
    have ha5:∀y,k8 (h9.α y)=hh.α (k8 y):=fun y=>by
      by_cases h1:y=hj
      . subst h1;rw [kj];exact kf
      . by_cases h2:y=hg
        . subst h2;rw [kf,h9.α_invol,hh.α_invol];exact kj
        . have hy:X9 h7 hi h8 (Sum.inr ⟨i,y⟩):=⟨h1,h2⟩;have kx:X9 h7 hi h8 (Sum.inr ⟨i,h9.α y⟩):=⟨fun h=>h2 (by rw [<- h9.α_invol y,h]),fun h=>h1 (h9.α.injective h)⟩;obtain ⟨hπy_k,hπy⟩:=kb y hy;obtain ⟨hπy'_k,hπy'⟩:=kb (h9.α y) kx;have hα1:hq.1.α ⟨Sum.inr ⟨i,y⟩,hy⟩=⟨Sum.inr ⟨i,h9.α y⟩,kx⟩:=sE (hq.2.2.2.1 i y hy);have h1':=cA Subtype.val (hπα ⟨Sum.inr ⟨i,y⟩,hy⟩);rw [hα1,hπy',hπy,hp.2.2.2.1 i (k8 y) hπy_k] at h1';exact eHq (sgI (srI h1')).2
    have kq:k8 (h9.σ⁻¹ hj)=hh.σ⁻¹ k9:=by
      have kp:=Xc (h8 i);obtain ⟨du,hdu1,_,hduv⟩:=(X4 h9 kp).2.2.1
      have vf:h9.σ⁻¹ hj≠hj:=fun h=>hdu1 (by
        have kv:h9.σ hj=hj:=(cA h9.σ h.symm).trans (eA _ _);obtain ⟨z,hz⟩:=qE hduv
        have h1:∀w:ℤ,(h9.σ ^ w) hj=hj:=fun w=>by
          simpa using (Q7 (fun _:Unit=>hj) (1:Pm Unit) h9.σ (fun _=>kv.symm) w ()).symm
        have h2:=cA (h9.σ ^ (-z)) hz;rw [<- pM,<- zpow_add,neg_add_cancel,zpow_zero,Equiv.Perm.one_apply,h1 (-z)] at h2;exact h2)
      have ve:h9.σ⁻¹ hj≠hg:=fun h=>kp.2.1 hj (qS ⟨-1,by rw [zpow_neg_one];exact h⟩);have hy:X9 h7 hi h8 (Sum.inr ⟨i,h9.σ⁻¹ hj⟩):=⟨vf,ve⟩;obtain ⟨hπy_k,hπy⟩:=kb (h9.σ⁻¹ hj) hy
      have vb:Xd h7 hi h8 ⟨Sum.inr ⟨i,h9.σ⁻¹ hj⟩,hy⟩=some (X7 h7 i).1:=by
        dsimp only [Xd];rw [if_pos ⟨-1,rfl⟩]
      have k1:Xd h7 hi hf ⟨Sum.inr ⟨i,k8 (h9.σ⁻¹ hj)⟩,hπy_k⟩=some (X7 h7 i).1:=by
        rw [<- hπy];exact kc _ _ vb
      have v2:Xd h7 hi hf (hp.1.σ ⟨Sum.inr ⟨i,k8 (h9.σ⁻¹ hj)⟩,hπy_k⟩)≠some (X7 h7 i).1:=by
        rw [<- hπy,<- hπσ,kc _ _ (hq.2.2.2.2.2.2.2.2.2.1 i hy)];exact fun h=>threeConn_σ_ne_self h7 k4 _ (Option.some.inj h)
      by_contra vv
      have vd:k8 (h9.σ⁻¹ hj)≠hh.σ⁻¹ k5:=fun h=>by
        have hnr:¬ SameOrbit hh.σ k9 (hh.σ⁻¹ k5):=fun horb=>
          (Xc (hf i)).2.1 k9 (qS ((sO _).trans horb
            ⟨1,by rw [zpow_one];exact eA _ _⟩))
        dsimp only [Xd] at k1;rw [h,if_neg hnr,if_pos ⟨-1,rfl⟩] at k1;exact h7.α_fpfree (X7 h7 i).1 (Option.some.inj k1)
      have v6:=hp.2.2.2.2.2.2.2.1 i _ hπy_k vv vd;apply v2;dsimp only [Xd] at k1 ⊢;rw [v6];dsimp only;have v9:SameOrbit hh.σ k9 (k8 (h9.σ⁻¹ hj))↔SameOrbit hh.σ k9 (hh.σ (k8 (h9.σ⁻¹ hj))):=⟨fun h=>(sO _).trans h ⟨1,by simp⟩,fun h=>(sO _).trans h ⟨-1,by change hh.σ.symm (hh.σ _)=_;simp⟩⟩;have v8:SameOrbit hh.σ k5 (k8 (h9.σ⁻¹ hj))↔SameOrbit hh.σ k5 (hh.σ (k8 (h9.σ⁻¹ hj))):=⟨fun h=>(sO _).trans h ⟨1,by simp⟩,fun h=>(sO _).trans h ⟨-1,by change hh.σ.symm (hh.σ _)=_;simp⟩⟩;rw [<- v9,<- v8];exact k1
    have km:k8 (h9.σ⁻¹ hg)=hh.σ⁻¹ k5:=by
      have kp:=Xc (h8 i);obtain ⟨dv,_,hdv2,hdvv⟩:=(X4 h9 kp).2.2.2.1
      have ve:h9.σ⁻¹ hg≠hg:=fun h=>hdv2 (by
        have kv:h9.σ hg=hg:=(cA h9.σ h.symm).trans (eA _ _);obtain ⟨z,hz⟩:=qE hdvv
        have h1:∀w:ℤ,(h9.σ ^ w) hg=hg:=fun w=>by
          simpa using (Q7 (fun _:Unit=>hg) (1:Pm Unit) h9.σ (fun _=>kv.symm) w ()).symm
        have h2:=cA (h9.σ ^ (-z)) hz;rw [<- pM,<- zpow_add,neg_add_cancel,zpow_zero,Equiv.Perm.one_apply,h1 (-z)] at h2;exact h2)
      have vf:h9.σ⁻¹ hg≠hj:=fun h=>kp.2.1 hj (qS ⟨1,by rw [zpow_one];exact (cA h9.σ h.symm).trans (eA _ _)⟩);have hy:X9 h7 hi h8 (Sum.inr ⟨i,h9.σ⁻¹ hg⟩):=⟨vf,ve⟩;obtain ⟨hπy_k,hπy⟩:=kb (h9.σ⁻¹ hg) hy
      have hag:¬ SameOrbit h9.σ hj (h9.σ⁻¹ hg):=fun horb=>
        kp.2.1 hj (qS ((sO _).trans horb ⟨1,by rw [zpow_one];exact eA _ _⟩))
      have vb:Xd h7 hi h8 ⟨Sum.inr ⟨i,h9.σ⁻¹ hg⟩,hy⟩=some (h7.α (X7 h7 i).1):=by
        dsimp only [Xd];rw [if_neg hag,if_pos ⟨-1,rfl⟩]
      have k1:Xd h7 hi hf ⟨Sum.inr ⟨i,k8 (h9.σ⁻¹ hg)⟩,hπy_k⟩=some (h7.α (X7 h7 i).1):=by
        rw [<- hπy];exact kc _ _ vb
      have v2:Xd h7 hi hf (hp.1.σ ⟨Sum.inr ⟨i,k8 (h9.σ⁻¹ hg)⟩,hπy_k⟩)≠some (h7.α (X7 h7 i).1):=by
        rw [<- hπy,<- hπσ,kc _ _ (hq.2.2.2.2.2.2.2.2.2.2 i hy)];exact fun h=>threeConn_σ_ne_self h7 k4 _ (Option.some.inj h)
      by_contra vd
      have vv:k8 (h9.σ⁻¹ hg)≠hh.σ⁻¹ k9:=fun h=>by
        dsimp only [Xd] at k1;rw [h,if_pos ⟨-1,rfl⟩] at k1;exact (h7.α_fpfree (X7 h7 i).1).symm (Option.some.inj k1)
      have v6:=hp.2.2.2.2.2.2.2.1 i _ hπy_k vv vd;apply v2;dsimp only [Xd] at k1 ⊢;rw [v6];dsimp only;have v9:SameOrbit hh.σ k9 (k8 (h9.σ⁻¹ hg))↔SameOrbit hh.σ k9 (hh.σ (k8 (h9.σ⁻¹ hg))):=⟨fun h=>(sO _).trans h ⟨1,by simp⟩,fun h=>(sO _).trans h ⟨-1,by change hh.σ.symm (hh.σ _)=_;simp⟩⟩;have v8:SameOrbit hh.σ k5 (k8 (h9.σ⁻¹ hg))↔SameOrbit hh.σ k5 (hh.σ (k8 (h9.σ⁻¹ hg))):=⟨fun h=>(sO _).trans h ⟨1,by simp⟩,fun h=>(sO _).trans h ⟨-1,by change hh.σ.symm (hh.σ _)=_;simp⟩⟩;rw [<- v9,<- v8];exact k1
    have ki:∀y,y≠hj->y≠hg->k8 (h9.σ y)=hh.σ (k8 y):=fun y h1 h2=>by
      by_cases hay:y=h9.σ⁻¹ hj
      . subst hay;rw [kq];change k8 (h9.σ (h9.σ.symm hj))=hh.σ (hh.σ.symm k9);simp [kj]
      . by_cases hax:y=h9.σ⁻¹ hg
        . subst hax;rw [km];change k8 (h9.σ (h9.σ.symm hg))=hh.σ (hh.σ.symm k5);simp [kf]
        . have hy:X9 h7 hi h8 (Sum.inr ⟨i,y⟩):=⟨h1,h2⟩;have hσ1:h9.σ y≠hj:=fun h=>hay (h9.σ.injective (h.trans (eA _ _).symm));have hσ2:h9.σ y≠hg:=fun h=>hax (h9.σ.injective (h.trans (eA _ _).symm));have han:X9 h7 hi h8 (Sum.inr ⟨i,h9.σ y⟩):=⟨hσ1,hσ2⟩;obtain ⟨hπy_k,hπy⟩:=kb y hy;obtain ⟨hπyσ_k,hπyσ⟩:=kb (h9.σ y) han;have ha7:k8 y≠hh.σ⁻¹ k9:=fun h=>hay (k8.injective (h.trans kq.symm));have ha6:k8 y≠hh.σ⁻¹ k5:=fun h=>hax (k8.injective (h.trans km.symm))
          have h1':=cA Subtype.val (hπσ ⟨Sum.inr ⟨i,y⟩,hy⟩);have hbi:hq.1.σ ⟨Sum.inr ⟨i,y⟩,hy⟩=⟨Sum.inr ⟨i,h9.σ y⟩,han⟩:=sE (hq.2.2.2.2.2.2.2.1 i y hy hay hax);rw [hbi,hπyσ,hπy,hp.2.2.2.2.2.2.2.1 i (k8 y) hπy_k ha7 ha6] at h1';exact eHq (sgI (srI h1')).2
    have ha4:∀y,k8 (h9.σ y)=hh.σ (k8 y):=fun y=>by
      by_cases h1:y=hj
      . subst h1;rw [kj]
        have hah:k8 (h9.σ hj)=hh.σ k9\/k8 (h9.σ hj)=hh.σ k5:=by
          by_contra hc;push Not at hc
          let z:=k8.symm (hh.σ⁻¹ (k8 (h9.σ hj)))
          have haw:z≠hj:=fun h=>hc.1 (by
            have h2:=cA k8 h;rw [eA,kj] at h2;exact (eA hh.σ _).symm.trans (cA hh.σ h2))
          have hav:z≠hg:=fun h=>hc.2 (by
            have h2:=cA k8 h;rw [eA,kf] at h2;exact (eA hh.σ _).symm.trans (cA hh.σ h2))
          have vx:k8 (h9.σ z)=k8 (h9.σ hj):=by
            rw [ki z haw hav];dsimp only [z];rw [eA];exact eA hh.σ _
          exact haw (h9.σ.injective (k8.injective vx))
        rcases hah with h | h
        . exact h
        . exfalso;have kp:=Xc (h8 i);obtain ⟨du,hdu1,_,hduv⟩:=(X4 h9 kp).2.2.1
          have vf:h9.σ hj≠hj:=fun kv=>hdu1 (by
            obtain ⟨z,hz⟩:=qE hduv
            have h1':∀w:ℤ,(h9.σ ^ w) hj=hj:=fun w=>by
              simpa using (Q7 (fun _:Unit=>hj) (1:Pm Unit) h9.σ (fun _=>kv.symm) w ()).symm
            have h2':=cA (h9.σ ^ (-z)) hz;rw [<- pM,<- zpow_add,neg_add_cancel,zpow_zero,Equiv.Perm.one_apply,h1' (-z)] at h2';exact h2')
          have ve:h9.σ hj≠hg:=fun h'=>kp.2.1 hj (qS ⟨1,by simpa using h'⟩);have hy:X9 h7 hi h8 (Sum.inr ⟨i,h9.σ hj⟩):=⟨vf,ve⟩;obtain ⟨hπy_k,hπy⟩:=kb (h9.σ hj) hy
          have vb:Xd h7 hi h8 ⟨Sum.inr ⟨i,h9.σ hj⟩,hy⟩=some (X7 h7 i).1:=by
            dsimp only [Xd];rw [if_pos (show SameOrbit h9.σ hj (h9.σ hj) from ⟨1,by simp⟩)]
          have k1:=kc _ _ vb;rw [hπy] at k1
          have haz:¬ SameOrbit hh.σ k9 (hh.σ k5):=fun horb=>
            (Xc (hf i)).2.1 k9 (qS ((sO _).trans horb
              ⟨-1,by change hh.σ.symm (hh.σ k5)=k5;simp⟩))
          dsimp only [Xd] at k1;rw [h,if_neg haz,if_pos (show SameOrbit hh.σ k5 (hh.σ k5) from ⟨1,by simp⟩)] at k1;exact h7.α_fpfree (X7 h7 i).1 (Option.some.inj k1)
      . by_cases h2:y=hg
        . subst h2;rw [kf]
          have hah:k8 (h9.σ hg)=hh.σ k9\/k8 (h9.σ hg)=hh.σ k5:=by
            by_contra hc;push Not at hc
            let z:=k8.symm (hh.σ⁻¹ (k8 (h9.σ hg)))
            have haw:z≠hj:=fun h=>hc.1 (by
              have h2:=cA k8 h;rw [eA,kj] at h2;exact (eA hh.σ _).symm.trans (cA hh.σ h2))
            have hav:z≠hg:=fun h=>hc.2 (by
              have h2:=cA k8 h;rw [eA,kf] at h2;exact (eA hh.σ _).symm.trans (cA hh.σ h2))
            have vx:k8 (h9.σ z)=k8 (h9.σ hg):=by
              rw [ki z haw hav];dsimp only [z];rw [eA];exact eA hh.σ _
            exact hav (h9.σ.injective (k8.injective vx))
          rcases hah with h | h
          . exfalso;have kp:=Xc (h8 i);obtain ⟨dv,_,hdv2,hdvv⟩:=(X4 h9 kp).2.2.2.1
            have ve:h9.σ hg≠hg:=fun kv=>hdv2 (by
              obtain ⟨z,hz⟩:=qE hdvv
              have h1':∀w:ℤ,(h9.σ ^ w) hg=hg:=fun w=>by
                simpa using (Q7 (fun _:Unit=>hg) (1:Pm Unit) h9.σ (fun _=>kv.symm) w ()).symm
              have h2':=cA (h9.σ ^ (-z)) hz;rw [<- pM,<- zpow_add,neg_add_cancel,zpow_zero,Equiv.Perm.one_apply,h1' (-z)] at h2';exact h2')
            have vf:h9.σ hg≠hj:=fun h'=>kp.2.1 hj (qS ((sO _).symm ⟨1,by simpa using h'⟩));have hy:X9 h7 hi h8 (Sum.inr ⟨i,h9.σ hg⟩):=⟨vf,ve⟩;obtain ⟨hπy_k,hπy⟩:=kb (h9.σ hg) hy
            have hag:¬ SameOrbit h9.σ hj (h9.σ hg):=fun horb=>
              kp.2.1 hj (qS ((sO _).trans horb ⟨-1,by change h9.σ.symm (h9.σ hg)=hg;simp⟩))
            have vb:Xd h7 hi h8 ⟨Sum.inr ⟨i,h9.σ hg⟩,hy⟩=some (h7.α (X7 h7 i).1):=by
              dsimp only [Xd];rw [if_neg hag,if_pos (show SameOrbit h9.σ hg (h9.σ hg) from ⟨1,by simp⟩)]
            have k1:=kc _ _ vb;rw [hπy] at k1;dsimp only [Xd] at k1;rw [h,if_pos (show SameOrbit hh.σ k9 (hh.σ k9) from ⟨1,by simp⟩)] at k1;exact (h7.α_fpfree (X7 h7 i).1).symm (Option.some.inj k1)
          . exact h
        . exact ki y h1 h2
    exact sE (by
      rw [<- Quotient.out_eq (h8 i).1,<- Quotient.out_eq (hf i).1];exact qS ⟨k8,kj,ha5,ha4⟩)
  subst haj;rfl
private lemma J2 {α β:Type*} {f:α->β} (hf:Function.Injective f)
    (g:β->ENNReal):(∑' a:α,g (f a))≤ ∑' b:β,g b:=by
  classical
  rw [ENNReal.tsum_eq_iSup_sum];refine iSup_le fun s=>?_
  calc ∑ a ∈ s,g (f a)
      =∑ b ∈ s.image f,g b:=(Finset.sum_image (fun _ _ _ _ h=>hf h)).symm
    _≤ ∑' b:β,g b:=ENNReal.sum_le_tsum (s.image f)
theorem threeConnCount_le_four_pow
    (hM_sum : ∀ {t : ℝ}, 0 ≤ t → t < 1 / 6 →
      Summable (fun n : ℕ => (mapCount n : ℝ) * (t * (1 - 3 * t)) ^ n))
    (hM_eq : ∀ {t : ℝ}, 0 ≤ t → t < 1 / 6 →
      (∑' n : ℕ, (mapCount n : ℝ) * (t * (1 - 3 * t)) ^ n) = (1 - 4 * t) / (1 - 3 * t) ^ 2) :
    ∀ k : ℕ, 4 ≤ k → (threeConnCount k : ℝ) ≤ (4 : ℝ) ^ k := by
  intro k hk
  have hy:∀t:ℝ,0 < t->t < 1 / 6->
      (threeConnCount k:ℝ)*(t*(1 - 5*t) / (1 - 4*t) ^ 2) ^ (k - 2)≤ 1:=by
    intro t ht0 ht6;obtain ⟨hy_pos,hD_sum,hD_eq⟩:=X0 hM_sum hM_eq ht0 ht6;let k7:ℝ:=t*(1 - 3*t)*((1 - 4*t) / (1 - 3*t) ^ 2) ^ 2;let hj:ENNReal:=ENNReal.ofReal k7;let ho:ℝ:=t*(1 - 5*t) / (1 - 4*t) ^ 2;let k1:ENNReal:=ENNReal.ofReal ho;have h9:0 < ho:=div_pos (mul_pos ht0 (by linarith)) (sq_pos_of_pos (by linarith))
    have hb:(∑' m:ℕ,(blockCount (m+2):ENNReal)*hj ^ (m+1))=k1:=by
      have k0:∀m:ℕ,(blockCount (m+2):ENNReal)*hj ^ (m+1)=
          ENNReal.ofReal ((blockCount (m+2):ℝ)*k7 ^ (m+1)):=fun m=>by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,ENNReal.ofReal_pow (le_of_lt hy_pos)]
      simp_rw [k0];rw [<- ENNReal.ofReal_tsum_of_nonneg (fun m=>mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hy_pos) _)) hD_sum,hD_eq]
    let g:(Σ m:ℕ,{x:RM (m+2) // IBQ x})->ENNReal:=fun p=>hj ^ (p.1+1);have k4:(∑' z:Xy k,g (subst k hk z))≤ ∑' p,g p:=J2 (J1 k hk) g
    have k5:(∑' p:(Σ m:ℕ,{x:RM (m+2) // IBQ x}),g p)=k1:=by
      rw [ENNReal.tsum_sigma']
      have hg:∀m:ℕ,(∑' _:{x:RM (m+2) // IBQ x},hj ^ (m+1))=
          (blockCount (m+2):ENNReal)*hj ^ (m+1):=fun m=>by
        have:Finite (RM (m+2)):=Qa (m+2)
        rw [Qx];rfl
      simp_rw [g,hg];exact hb
    have k6:(∑' z:Xy k,g (subst k hk z))=(threeConnCount k:ENNReal)*k1 ^ (k - 1):=by
      have k2:∀z:Xy k,g (subst k hk z)=hj ^ (∑ i:Fin (k - 1),(z.2.1 i+1)):=fun z=>by
        dsimp only [g,subst];have k3:=J0 hk z.2.1;rw [Nat.sub_add_cancel k3]
      simp_rw [k2];rw [ENNReal.tsum_sigma']
      have hu :
          (∑' p:(Σ e:Fin (k - 1)->ℕ,∀i:Fin (k - 1),{x:RM (e i+2) // IBQ x}),
            hj ^ (∑ i:Fin (k - 1),(p.1 i+1)))=k1 ^ (k - 1):=by
        rw [ENNReal.tsum_sigma']
        have hg:∀e:Fin (k - 1)->ℕ,(∑' _:(∀i:Fin (k - 1),{x:RM (e i+2) // IBQ x}),hj ^ (∑ i:Fin (k - 1),(e i+1)))=
            ∏ i:Fin (k - 1),((blockCount (e i+2):ENNReal)*hj ^ (e i+1)):=fun e=>by
          have:∀i:Fin (k - 1),Finite (RM (e i+2)):=fun i=>Qa (e i+2)
          have:Finite (∀i:Fin (k - 1),{x:RM (e i+2) // IBQ x}):=Pi.finite
          rw [Qx,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
          have hi:Nat.card (∀i:Fin (k - 1),{x:RM (e i+2) // IBQ x})=
              ∏ i:Fin (k - 1),blockCount (e i+2):=by
            have:∀i,Fintype {x:RM (e i+2) // IBQ x}:=fun i=>Fintype.ofFinite _
            rw [Nat.card_eq_fintype_card,Fintype.card_pi];apply Finset.prod_congr rfl;intro i _;rw [<- Nat.card_eq_fintype_card];rfl
          rw [hi,Nat.cast_prod]
        simp_rw [hg];rw [Qz (k - 1) (fun r=>(blockCount (r+2):ENNReal)*hj ^ (r+1)),hb]
      dsimp only;simp_rw [hu]
      have:Finite (RM k):=Qa k
      rw [Qx];rfl
    rw [k6,k5] at k4
    have h8:(threeConnCount k:ℝ)*ho ^ (k - 1)≤ ho:=by
      have h1:(threeConnCount k:ENNReal)*k1 ^ (k - 1)=
          ENNReal.ofReal ((threeConnCount k:ℝ)*ho ^ (k - 1)):=by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,ENNReal.ofReal_pow (le_of_lt h9)]
      rw [h1] at k4;exact (ENNReal.ofReal_le_ofReal_iff (le_of_lt h9)).mp k4
    have ht:ho ^ (k - 1)=ho ^ (k - 2)*ho:=by
      rw [show k - 1=(k - 2)+1 by omega,pow_succ]
    rw [ht,<- mul_assoc] at h8;exact le_of_mul_le_mul_right (by rw [one_mul];exact h8) h9
  let f:ℝ->ℝ:=fun t=>(threeConnCount k:ℝ)*(t*(1 - 5*t) / (1 - 4*t) ^ 2) ^ (k - 2)
  have hn:ContinuousAt f (1 / 6):=by
    dsimp only [f];refine ContinuousAt.mul continuousAt_const (ContinuousAt.pow ?_ (k - 2))
    refine ContinuousAt.div (continuousAt_id.mul (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)))
      ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).pow 2) ?_
    norm_num
  let hp:ℕ->ℝ:=fun n=>(1 / 6:ℝ) - 1 / ((n:ℝ)+7)
  have hf:Filter.Tendsto hp Filter.atTop (nhds (1 / 6)):=by
    have h1:Filter.Tendsto (fun n:ℕ=>(1:ℝ) / ((n:ℝ)+7)) Filter.atTop (nhds 0):=by
      have h0:=tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ);have hq:Filter.Tendsto (fun n:ℕ=>n+6) Filter.atTop Filter.atTop:=Filter.tendsto_add_atTop_nat 6;have hc:=h0.comp hq;refine hc.congr fun n=>?_;dsimp only [Function.comp_apply];push_cast;ring_nf
    simpa [hp] using tendsto_const_nhds.sub h1
  have ha:f (1 / 6)≤ 1:=by
    refine le_of_tendsto (hn.tendsto.comp hf) (Filter.Eventually.of_forall fun n=>?_)
    have hr:(0:ℝ) < (n:ℝ)+7:=by positivity
    have hl:hp n < 1 / 6:=by dsimp only [hp];linarith [div_pos one_pos hr]
    have hh:0 < hp n:=by
      dsimp only [hp]
      have h7:(6:ℝ) < (n:ℝ)+7:=by linarith [Nat.cast_nonneg (α:=ℝ) n]
      have hlt:1 / ((n:ℝ)+7) < 1 / 6:=one_div_lt_one_div_of_lt (by norm_num) h7;linarith
    exact hy (hp n) hh hl
  have hx:f (1 / 6)=(threeConnCount k:ℝ)*(1 / 4:ℝ) ^ (k - 2):=by
    dsimp only [f];norm_num
  rw [hx] at ha
  have hz:(0:ℝ) < (4:ℝ) ^ (k - 2):=by positivity
  have hs:(threeConnCount k:ℝ)≤ (4:ℝ) ^ (k - 2):=by
    have h1:=mul_le_mul_of_nonneg_right ha (le_of_lt hz)
    rw [mul_assoc,<- mul_pow,show (1 / 4:ℝ)*4=1 by norm_num,one_pow,mul_one,one_mul] at h1
    exact h1
  exact hs.trans (pow_le_pow_right₀ (by norm_num:(1:ℝ)≤ 4) (by omega))
end OMA.A002839.Blocks



namespace OMA.A002839.Patch
open OMA.A002839.Core Equiv Sum Function Relation Finset
private abbrev uG:=@underlyingGraph
private abbrev SO:=@SameOrbit
private abbrev ca:=@congr_arg
private abbrev pc:=@permCongr
private abbrev Qs:=@Quotient.sound
private abbrev Qe:=@Quotient.exact
private abbrev fO:=@faceOf
private abbrev LM:=@LabeledMap
private abbrev M3:=@IsThreeConnected
private abbrev PB':=@HasInteriorPatchB
private abbrev F22:=Fin 22
private abbrev F7:=Fin 7
private abbrev F4:=Fin 4
private abbrev F3:=Fin 3
private lemma oR {α:Type*} {p:Perm α} (x:α):SO p x x:=(sameOrbit_equivalence p).refl x
private lemma oS {α:Type*} {p:Perm α} {x y:α} (h:SO p x y):SO p y x:=(sameOrbit_equivalence p).symm h
private lemma oT {α:Type*} {p:Perm α} {x y z:α} (a:SO p x y) (b:SO p y z):SO p x z:=(sameOrbit_equivalence p).trans a b
private lemma o1 {α:Type*} {p:Perm α} {x y:α} (h:p x=y):SO p x y:=⟨1,by simpa using h⟩
private lemma soApp {α:Type*} (p:Perm α) (x:α):SO p x (p x):=o1 rfl
private lemma soNat {α:Type*} [Finite α] (p:Perm α) (x y:α):SO p x y↔∃ k:Nat,(p ^ k) x=y:=by
 refine ⟨fun ⟨k,hk⟩=>?_,fun ⟨k,hk⟩=>⟨k,by simpa using hk⟩⟩
 subst hk;let q:=k.natAbs
 have:(q:Int)<=(orderOf p:Int)*q:=le_mul_of_one_le_left (Int.natCast_nonneg q) (by exact_mod_cast (isOfFinOrder_of_finite p).orderOf_pos)
 have:-(q:Int)<=k:=by simpa [q] using neg_abs_le k
 refine ⟨(k+(orderOf p:Int)*q).toNat,?_⟩
 rw [<- zpow_natCast,Int.toNat_of_nonneg (by linarith),zpow_add,zpow_mul,zpow_natCast,zpow_natCast,pow_orderOf_eq_one,one_pow,mul_one]
private noncomputable def oEq {α T:Type*} [Finite α] (p:Perm α) (f:α->T)
  (hf:∀ x,f (p x)=f x) (hs:∀ {x y},f x=f y->SO p x y) (hu:Surjective f):OrbitSet p ≃ T :=
 ofBijective (Quotient.lift f fun x y (h:SO p x y)=>by
  obtain ⟨k,rfl⟩:=(soNat p x y).mp h;clear h
  induction k with | zero=>simp | succ k ih=>rw [pow_succ',Perm.mul_apply,hf,ih])
  ⟨fun u v h=>by induction u using Quotient.ind with | _ x=>induction v using Quotient.ind with | _ y=>exact Qs (hs h),
   fun t=>let ⟨x,hx⟩:=hu t;⟨Quotient.mk _ x,hx⟩⟩
private noncomputable def oPc {α β:Type*} [Finite β] (e:α ≃ β) (p:Perm α):OrbitSet (pc e p) ≃ OrbitSet p :=
 oEq (pc e p) (fun y=>Quotient.mk (orbitSetoid p) (e.symm y))
  (fun y=>Qs (s:=orbitSetoid p) (oS (by simpa [permCongr_apply] using soApp p (e.symm y))))
  (fun {x y} h=>by
   obtain ⟨k,hk⟩:=Qe h;refine ⟨k,?_⟩
   rw [show (pc e p) ^ k=pc e (p ^ k) from (map_zpow (permCongrHom e) p k).symm,permCongr_apply,hk,e.apply_symm_apply])
  (fun u=>by induction u using Quotient.ind with | _ a=>exact ⟨e a,by simp⟩)
private lemma ne3 {α:Type*} [Finite α] (h4:4<=Nat.card α) (a b c:α):∃ z,z≠a/\z≠b/\z≠c:=by
 classical
 have:Fintype α:=Fintype.ofFinite α
 have:4<=Fintype.card α:=by simpa [Nat.card_eq_fintype_card] using h4
 have:=card_insert_le a {b,c};have:=card_insert_le b {c}
 obtain ⟨z,_,hz⟩:=exists_mem_notMem_of_card_lt_card (show ({a,b,c}:Finset α).card<(univ:Finset α).card by rw [Finset.card_univ];simp at *;omega)
 simp only [mem_insert,mem_singleton,not_or] at hz;exact ⟨z,hz.1,hz.2.1,hz.2.2⟩
private lemma adj3 {n:Nat} {M:LM n} (h3:M3 M) (v:Vertex M) :
  ∃ a b c,a≠b/\a≠c/\b≠c/\(uG M).Adj v a/\(uG M).Adj v b/\(uG M).Adj v c:=by
 have:Finite (Vertex M):=Quotient.finite _
 have av:∀ u1 u2,v≠u1->v≠u2->∃ w,w≠u1/\w≠u2/\(uG M).Adj v w:=fun u1 u2 h1 h2=>by
  obtain ⟨z,hz,z1,z2⟩:=ne3 h3.1 v u1 u2;obtain ⟨p⟩:=h3.2.2.2 u1 u2 ⟨v,h1,h2⟩ ⟨z,z1,z2⟩
  cases p with | nil=>exact (hz rfl).elim | @cons _ w _ ha _=>exact ⟨w.1,w.2.1,w.2.2,ha⟩
 obtain ⟨u,hu,_,_⟩:=ne3 h3.1 v v v;obtain ⟨a,_,_,ha⟩:=av u u hu.symm hu.symm
 obtain ⟨b,hb,_,h2⟩:=av a a ha.ne ha.ne;obtain ⟨c,hc1,hc2,h3'⟩:=av a b ha.ne h2.ne
 exact ⟨a,b,c,hb.symm,hc1.symm,hc2.symm,ha,h2,h3'⟩
private lemma deg3 {n:Nat} {M:LM n} (h3:M3 M) (v:Vertex M):3<=Nat.card {d:Fin (2*n) // vertexOf M d=v}:=by
 obtain ⟨a,b,c,h1,h2,h3',⟨_,d1,hd1,ha1⟩,⟨_,d2,hd2,ha2⟩,⟨_,d3,hd3,ha3⟩⟩:=adj3 h3 v
 let f:F3->{d:Fin (2*n) // vertexOf M d=v}:=![⟨d1,hd1⟩,⟨d2,hd2⟩,⟨d3,hd3⟩]
 simpa using Nat.card_le_card_of_injective f fun i j h=>by
  have hv:=ca (fun x:{d // vertexOf M d=v}=>vertexOf M (M.α x.1)) h;fin_cases i <;> fin_cases j <;> simp_all [f]
private lemma fcGe {n:Nat} {M:LM n} (h3:M3 M):n / 3+2<=numOrbits (M.σ*M.α):=by
 classical
 have:Fintype (Vertex M):=Fintype.ofFinite _
 have hs:∑ v:Vertex M,Fintype.card {d:Fin (2*n) // vertexOf M d=v}=2*n:=by rw [<- Fintype.card_sigma,Fintype.card_congr (sigmaFiberEquiv (vertexOf M)),Fintype.card_fin]
 have hl:∑ _v:Vertex M,3<=∑ v:Vertex M,Fintype.card {d:Fin (2*n) // vertexOf M d=v}:=sum_le_sum fun v _=>by simpa [Nat.card_eq_fintype_card] using deg3 h3 v
 simp only [sum_const,Finset.card_univ,smul_eq_mul] at hl
 have:numOrbits M.σ=Fintype.card (Vertex M):=Nat.card_eq_fintype_card;have:=M.planar;omega
private lemma cDist {n:Nat} {M:LM n} (h3:M3 M) (e1:Fin (2*n)) :
  let e2:=(M.σ*M.α) e1;let e3:=(M.σ*M.α) e2
  vertexOf M (M.α e3)≠vertexOf M (M.α e2)/\vertexOf M (M.α e3)≠vertexOf M (M.α e1) /\
  vertexOf M (M.α e2)≠vertexOf M (M.α e1)/\e1≠e2/\e1≠e3/\e2≠e3:=by
 have hns:∀ d,M.σ d≠d:=fun d hf=>by
  have hs:∀ d',vertexOf M d'=vertexOf M d->d'=d:=fun d' hd=>by
   obtain ⟨k,hk⟩:=(soNat M.σ d d').mp (oS (Qe hd))
   have hp:∀ r:Nat,(M.σ ^ r) d=d:=fun r=>by induction r with | zero=>simp | succ r ih=>rw [pow_succ',Perm.mul_apply,ih,hf]
   rw [<- hk,hp]
  have h1:Nat.card {d' // vertexOf M d'=vertexOf M d}<=1:=by
   simpa using Nat.card_le_card_of_injective (fun _:{d' // vertexOf M d'=vertexOf M d}=>()) fun x y _=>Subtype.ext (by rw [hs x.1 x.2,hs y.1 y.2])
  have:=deg3 h3 (vertexOf M d);omega
 intro e2 e3
 have v2:vertexOf M e2=vertexOf M (M.α e1):=Qs (oS (soApp M.σ (M.α e1)))
 have v3:vertexOf M e3=vertexOf M (M.α e2):=Qs (oS (soApp M.σ (M.α e2)))
 have bc:vertexOf M (M.α e2)≠vertexOf M (M.α e1):=fun h=>h3.2.1 e2 (by rw [v2,<- h])
 refine ⟨fun h=>h3.2.1 e3 (by rw [v3,<- h]),fun h=>hns (M.α e2) ?_,bc,
  fun h=>h3.2.1 e1 ((ca (vertexOf M) h).trans v2),fun h=>hns (M.α e1) ?_,
  fun h=>bc (v3.symm.trans ((ca (vertexOf M) h.symm).trans v2))⟩
 . have:=h3.2.2.1 (M.α e3) e2 (by rw [v2];exact h) (by rw [M.α_invol];exact v3);change e3=M.α e2;rw [<- this,M.α_invol]
 . exact (h3.2.2.1 (M.α e1) e2 v2.symm (by rw [M.α_invol,h];exact v3)).symm
private def pA:Perm F22:=let f:F22->F22:=![1,0,3,2,5,4,7,6,9,8,11,10,13,12,15,14,17,16,19,18,21,20];⟨f,f,by decide,by decide⟩
private def pS:Perm F22 :=
 ⟨(![2,9,4,17,6,19,0,21,10,16,8,18,14,20,12,7,1,11,3,13,5,15]:F22->F22),
  (![6,16,0,18,2,20,4,15,10,1,8,17,14,19,12,21,9,3,11,5,13,7]:F22->F22),by decide,by decide⟩
private def pE:F22->F7:=![0,3,0,4,0,5,0,6,1,3,1,4,2,5,2,6,3,4,4,5,5,6]
private def pF:F22->Option F7:=![some 1,some 2,some 2,some 3,some 3,some 4,some 4,none,some 5,some 1,some 0,some 5,some 6,some 0,none,some 6,some 5,some 2,some 0,some 3,some 6,some 4]
private def pPh (k:F22):=pS (pA k)
private lemma pAi:∀ k:F22,pA (pA k)=k:=by decide
private lemma pAf:∀ k:F22,pA k≠k:=by decide
private lemma pEn:∀ k:F22,pE k≠pE (pA k):=by decide
private lemma pEp:∀ a b:F22,pE a=pE b->pE (pA a)=pE (pA b)->a=b:=by decide
private lemma pEi:∀ k:F22,3<=(pE k).val\/3<=(pE (pA k)).val:=by decide
private lemma pEs:∀ k:F22,pE (pS k)=pE k:=by decide
private lemma pFp:∀ k:F22,k≠7/\k≠9/\k≠13->pF (pPh k)=pF k:=by decide
private def pAB (r:F4) (s:F7):Bool:=match r.val with
 | 0=>s == 0 || s == 1 || s == 4 | 1=>s == 0 || s == 1 || s == 3 || s == 5
 | 2=>s == 0 || s == 2 || s == 4 || s == 6 | _=>s == 0 || s == 2 || s == 5
private lemma pAj:∀ (r:F4) (s:F7),(∃ k:F22,pE k=⟨r.val+3,by omega⟩/\pE (pA k)=s)↔pAB r s=true:=by decide
private lemma pFc:∀ q:F4,(univ.filter fun s:F7=>pAB q s=true).card<=4:=by decide
private lemma pC2:∀ c:F3,∃ r1 r2:F4,r1≠r2 /\
  (∃ k:F22,pE k=⟨c.val,by omega⟩/\pE (pA k)=⟨r1.val+3,by omega⟩) /\
  (∃ k:F22,pE k=⟨c.val,by omega⟩/\pE (pA k)=⟨r2.val+3,by omega⟩):=by decide
private def pT (r:F4):F7 × F7 × F7 × F7 × F7:=match r.val with | 0 | 1=>(0,1,2,4,5) | _=>(0,2,1,5,4)
private lemma pTk:∀ r:F4,let (a,b,c,x,y):=pT r;let s:F7:=⟨r.val+3,by omega⟩
  a≠b/\c≠a/\c≠b/\x≠a/\x≠b/\y≠a/\y≠b/\a.val<3/\b.val<3/\c.val<3 /\
  (∃ k,pE k=s/\pE (pA k)=a)/\(∃ k,pE k=s/\pE (pA k)=b) /\
  (s=x\/∃ k,pE k=s/\pE (pA k)=x)/\(∃ k,pE k=x/\pE (pA k)=y)/\(∃ k,pE k=y/\pE (pA k)=c):=by decide
private def sV:F4->F22:=![1,3,5,7]
private def sR (k:F22):F22:=(![0,10,14,1,3,5,7]:F7->F22) (pE k)
private def sN:F22->Nat:=![0,0,1,0,2,0,3,0,1,1,0,2,1,2,0,2,2,1,3,1,3,1]
private lemma pSk:∀ k:F22,sN k<=3/\(pS^[sN k]) (sR k)=k/\∀ j:F4,j.val<sN k->let x:=(pS^[j.val]) (sR k);x≠6/\x≠8/\x≠12:=by decide
private def fV:F7->F22:=![10,0,1,3,5,16,20]
private def fR (k:F22):F22:=match pF k with | none=>14 | some r=>fV r
private def fN:F22->Nat:=![0,0,1,0,1,0,1,1,2,1,0,1,2,2,0,1,0,2,1,2,0,2]
private lemma pPk:∀ k:F22,fN k<=2/\(pPh^[fN k]) (fR k)=k/\∀ j:F3,j.val<fN k->let x:=(pPh^[j.val]) (fR k);x≠7/\x≠9/\x≠13:=by decide
private abbrev PD (n m:Nat):Type:=Fin (2*n) ⊕ (Fin m × F22)
private def tD:F3->F22:=![6,8,12]
private def Dq (n m:Nat):PD n m ≃ Fin (2*(n+11*m)) where
 toFun | inl d=>⟨d.val,by omega⟩ | inr (i,k)=>⟨2*n+22*i.val+k.val,by omega⟩
 invFun x:=if h:x.val<2*n then inl ⟨x.val,h⟩ else inr (⟨(x.val - 2*n) / 22,by omega⟩,⟨(x.val - 2*n) % 22,by omega⟩)
 left_inv:=by
  rintro (d | ⟨i,k⟩)
  . simp [d.isLt]
  . have h:¬ (2*n+22*i.val+k.val<2*n):=by omega
    simp only [h,↓reduceDIte];congr 1;ext <;> simp <;> omega
 right_inv x:=by
  by_cases h:x.val<2*n
  . simp [h]
  . simp only [h,↓reduceDIte];ext;simp;omega
private lemma rIt {n m:Nat} {p:Perm (PD n m)} {g:F22->F22} {Q:F22->Prop}
  (h:∀ i k,Q k->p (inr (i,k))=inr (i,g k)) (i:Fin m) (k:F22) (r:Nat) (hq:∀ j<r,Q ((g^[j]) k)) :
  (p ^ r) (inr (i,k))=inr (i,(g^[r]) k):=by
 induction r with | zero=>simp | succ r ih=>rw [pow_succ',Perm.mul_apply,ih fun j hj=>hq j (by omega),iterate_succ_apply',h i _ (hq r (by omega))]
private structure PS (n m:Nat) where
 M:LM n
 h3:M3 M
 e:Fin m->Fin (2*n)
 he:Injective (fun i=>fO M (e i))
namespace PS
variable {n m:Nat} (P:PS n m)
private def e2 (i:Fin m):=(P.M.σ*P.M.α) (P.e i)
private def e3 (i:Fin m):=(P.M.σ*P.M.α) (P.e2 i)
private def eD:Fin m × F3->Fin (2*n) | (i,0)=>P.e3 i | (i,1)=>P.e2 i | (i,2)=>P.e i
private def cD (p:Fin m × F3):=P.M.α (P.eD p)
private lemma feD (i:Fin m) (r:F3):fO P.M (P.eD (i,r))=fO P.M (P.e i):=by
 have h2:fO P.M (P.e2 i)=fO P.M (P.e i):=Qs (oS (soApp _ (P.e i)))
 fin_cases r
 . exact (Qs (oS (soApp _ (P.e2 i)))).trans h2
 . exact h2
 . rfl
private lemma eDi:Injective P.eD:=by
 rintro ⟨i,r⟩ ⟨j,s⟩ h
 have:i=j:=P.he (show fO P.M (P.e i)=fO P.M (P.e j) by rw [<- P.feD i r,<- P.feD j s,h])
 subst this;obtain ⟨_,_,_,h1,h2,h3⟩:=cDist P.h3 (P.e i);fin_cases r <;> fin_cases s <;> simp_all [eD,e2,e3]
private noncomputable def sw (x:PD n m):PD n m:=by
 classical
 exact match x with
 | inl d=>if h:∃ p,P.cD p=d then let p:=Classical.choose h;inr (p.1,tD p.2) else inl d
 | inr (i,k)=>if k=6 then inl (P.cD (i,0)) else if k=8 then inl (P.cD (i,1)) else if k=12 then inl (P.cD (i,2)) else inr (i,k)
private lemma swc (i:Fin m) (r:F3):P.sw (inl (P.cD (i,r)))=inr (i,tD r):=by
 classical
 have h:∃ p,P.cD p=P.cD (i,r):=⟨(i,r),rfl⟩;simp only [sw,h,↓reduceDIte];rw [(P.M.α.injective.comp P.eDi) (Classical.choose_spec h)]
private lemma swo {d} (hd:∀ p,P.cD p≠d):P.sw (inl d)=inl d:=by
 classical
 simp [sw,show ¬ ∃ p,P.cD p=d from fun ⟨p,hp⟩=>hd p hp]
private lemma swi (x:PD n m):P.sw (P.sw x)=x:=by
 classical
 cases x with
 | inl d =>
  by_cases h:∃ p,P.cD p=d
  . rcases h with ⟨⟨i,r⟩,rfl⟩;rw [P.swc];fin_cases r <;> simp [tD,sw]
  . push Not at h;rw [P.swo h,P.swo h]
 | inr ik =>
  rcases ik with ⟨i,k⟩
  by_cases h6:k=6
  . subst h6;exact P.swc i 0
  by_cases h8:k=8
  . subst h8;exact P.swc i 1
  by_cases h12:k=12
  . subst h12;exact P.swc i 2
  simp [sw,h6,h8,h12]
private def aS:Perm (PD n m):=sumCongr P.M.α (prodCongr (Equiv.refl _) pA)
private def tS:Perm (PD n m):=sumCongr P.M.σ (prodCongr (Equiv.refl _) pS)
private noncomputable def sS:Perm (PD n m):=P.tS*⟨P.sw,P.sw,P.swi,P.swi⟩
private noncomputable def fS:Perm (PD n m):=P.sS*P.aS
private lemma sa (x):P.sS x=P.tS (P.sw x):=rfl
private lemma sc (i:Fin m) (r:F3):P.sS (inl (P.cD (i,r)))=inr (i,pS (tD r)):=by rw [P.sa,P.swc];rfl
private lemma so {d} (hd:∀ p,P.cD p≠d):P.sS (inl d)=inl (P.M.σ d):=by rw [P.sa,P.swo hd];rfl
private lemma st (i:Fin m) (r:F3):P.sS (inr (i,tD r))=inl (P.M.σ (P.cD (i,r))):=by rw [P.sa];fin_cases r <;> simp [sw,tS,tD]
private lemma sr (i:Fin m) {k:F22} (h:k≠6/\k≠8/\k≠12):P.sS (inr (i,k))=inr (i,pS k):=by rw [P.sa];simp [sw,tS,h.1,h.2.1,h.2.2]
private def pV (i:Fin m) (s:F7):Vertex P.M ⊕ (Fin m × F4):=if h:s.val<3 then inl (vertexOf P.M (P.cD (i,⟨s.val,h⟩))) else inr (i,⟨s.val - 3,by omega⟩)
private lemma pVi (i:Fin m):Injective (P.pV i):=by obtain ⟨h1,h2,h3,_⟩:=cDist P.h3 (P.e i);intro a b h;fin_cases a <;> fin_cases b <;> simp_all [pV,cD,eD,e2,e3]
private lemma pVr (i:Fin m) (s:F7):(P.pV i s).isRight↔3<=s.val:=by unfold pV;split_ifs <;> simp <;> omega
private lemma pVn (i:Fin m) {s:F7} (h:3<=s.val) (a:Vertex P.M):P.pV i s≠inl a:=fun he=>by have:=(P.pVr i s).mpr h;rw [he] at this;exact absurd this (by simp)
private def vM:PD n m->Vertex P.M ⊕ (Fin m × F4) | inl d=>inl (vertexOf P.M d) | inr (i,k)=>P.pV i (pE k)
private lemma si (i:Fin m) (k:F22) (r:Nat) (hr:r<=sN k):(P.sS ^ r) (inr (i,sR k))=inr (i,(pS^[r]) (sR k)) :=
 rIt (fun j _ h=>P.sr j h) i (sR k) r fun j hj=>(pSk k).2.2 ⟨j,by have:=(pSk k).1;omega⟩ (by simpa using Nat.lt_of_lt_of_le hj hr)
private lemma sRp (i:Fin m) (k:F22):SO P.sS (inr (i,sR k)) (inr (i,k)):=⟨(sN k:Nat),by simpa [(pSk k).2.1] using P.si i k (sN k) le_rfl⟩
private lemma sFO (d:Fin (2*n)):∃ r:Nat,0<r/\(P.sS ^ r) (inl d)=inl (P.M.σ d)/\∀ j,0<j->j<r->((P.sS ^ j) (inl d)).isRight:=by
 classical
 by_cases h:∃ p,P.cD p=d
 . rcases h with ⟨⟨i,c⟩,rfl⟩
   have hr:sR (tD c)=pS (tD c):=by fin_cases c <;> decide
   refine ⟨sN (tD c)+2,by omega,?_,fun j h1 h2=>?_⟩
   . rw [pow_succ',Perm.mul_apply,pow_succ,Perm.mul_apply,P.sc,<- hr,P.si i (tD c) _ le_rfl,(pSk (tD c)).2.1,P.st]
   . obtain ⟨j',rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:j≠0);rw [pow_succ,Perm.mul_apply,P.sc,<- hr,P.si i (tD c) j' (by omega)];rfl
 . push Not at h;exact ⟨1,by omega,by simpa using P.so h,fun _ h1 h2=>by omega⟩
private noncomputable def vEq:OrbitSet P.sS ≃ Vertex P.M ⊕ (Fin m × F4):=by
 refine oEq P.sS P.vM (fun x=>?_) (fun {x y} h=>?_) ?_
 . classical
   cases x with
   | inl d =>
    by_cases h:∃ p,P.cD p=d
    . rcases h with ⟨⟨i,r⟩,rfl⟩;rw [P.sc];fin_cases r <;> rfl
    . push Not at h;rw [P.so h];exact ca inl (Qs (oS (soApp _ d)))
   | inr ik =>
    rcases ik with ⟨i,k⟩
    by_cases ht:∃ r:F3,tD r=k
    . rcases ht with ⟨r,rfl⟩;rw [P.st]
      have hl:P.vM (inr (i,tD r))=inl (vertexOf P.M (P.cD (i,r))):=by fin_cases r <;> rfl
      rw [hl];exact ca inl (Qs (oS (soApp _ _)))
    . push Not at ht;rw [P.sr i ⟨(ht 0).symm,(ht 1).symm,(ht 2).symm⟩];simp [vM,pEs]
 . have hl:∀ {a b},SO P.M.σ a b->SO P.sS (inl a) (inl b):=fun {a b} hs=>by
    obtain ⟨k,rfl⟩:=(soNat P.M.σ a b).mp hs;clear hs
    induction k with | zero=>exact oR _ | succ k ih=>rw [pow_succ',Perm.mul_apply];obtain ⟨r,_,hr,_⟩:=P.sFO ((P.M.σ ^ k) a);exact oT ih ⟨r,by simpa using hr⟩
   have toR:∀ z:PD n m,match P.vM z with | inl v=>∃ d,vertexOf P.M d=v/\SO P.sS (inl d) z | inr (i,r)=>SO P.sS (inr (i,sV r)) z:=fun z=>by
    cases z with
    | inl d=>exact ⟨d,rfl,oR _⟩
    | inr ik =>
     rcases ik with ⟨i,k⟩;have hr:=P.sRp i k;simp only [vM,pV,sR] at hr ⊢;generalize pE k=s at hr ⊢
     fin_cases s
     . exact ⟨P.cD (i,0),rfl,oT (o1 (P.sc i 0)) hr⟩
     . exact ⟨P.cD (i,1),rfl,oT (o1 (P.sc i 1)) hr⟩
     . exact ⟨P.cD (i,2),rfl,oT (o1 (P.sc i 2)) hr⟩
     all_goals exact hr
   have hx:=toR x;have hy:=toR y;rw [h] at hx
   cases hv:P.vM y with
   | inl v=>rw [hv] at hx hy;obtain ⟨a,ha,oa⟩:=hx;obtain ⟨b,hb,ob⟩:=hy;exact oT (oS oa) (oT (hl (Qe (ha.trans hb.symm))) ob)
   | inr ir=>rw [hv] at hx hy;exact oT (oS hx) hy
 . rintro (v | ⟨i,r⟩)
   . induction v using Quotient.ind with | _ d=>exact ⟨inl d,rfl⟩
   . exact ⟨inr (i,sV r),by fin_cases r <;> rfl⟩
private lemma nf:numOrbits P.fS=numOrbits (P.M.σ*P.M.α)+7*m:=by
 classical
 let f:=P.M.σ*P.M.α;let N (d:Fin (2*n)):=∀ j,d≠P.e3 j/\d≠P.e2 j
 have hoI:∀ {d},(∀ p,P.eD p≠d)->P.fS (inl d)=inl (f d):=fun hd=>P.so fun p h=>hd p (P.M.α.injective h)
 have hoR:∀ i {k:F22},k≠7/\k≠9/\k≠13->P.fS (inr (i,k))=inr (i,pPh k):=fun i k h =>
  P.sr i ⟨fun e=>h.1 (by rw [<- pAi k,e];decide),fun e=>h.2.1 (by rw [<- pAi k,e];decide),fun e=>h.2.2 (by rw [<- pAi k,e];decide)⟩
 have ne:∀ {i j} {r s:F3},r≠s->P.eD (i,r)≠P.eD (j,s):=fun h e=>h (ca Prod.snd (P.eDi e))
 have h1:∀ i,N (P.e i):=fun i j=>⟨ne (r:=2) (s:=0) (by decide),ne (r:=2) (s:=1) (by decide)⟩
 have h3:∀ i,N (f (P.e3 i)):=fun i j=>⟨fun h=>ne (r:=0) (s:=1) (by decide) (f.injective h),fun h=>ne (r:=0) (s:=2) (by decide) (f.injective h)⟩
 let fm:PD n m->Face P.M ⊕ (Fin m × F7)
  | inl d=>if h:∃ p,P.eD p=d then match Classical.choose h with | (i,0)=>inr (i,1) | (i,1)=>inr (i,0) | (i,2)=>inl (fO P.M (P.e i)) else inl (fO P.M d)
  | inr (i,k)=>match pF k with | none=>inl (fO P.M (P.e i)) | some r=>inr (i,r)
 have fE:∀ i r,fm (inl (P.eD (i,r)))=match r with | 0=>inr (i,1) | 1=>inr (i,0) | 2=>inl (fO P.M (P.e i)):=fun i r=>by
  have h:∃ p,P.eD p=P.eD (i,r):=⟨(i,r),rfl⟩;simp only [fm,h,↓reduceDIte];rw [P.eDi (Classical.choose_spec h)];fin_cases r <;> rfl
 have fo:∀ {d},N d->fm (inl d)=inl (fO P.M d):=fun {d} hd=>by
  by_cases h:∃ p,P.eD p=d
  . rcases h with ⟨⟨i,r⟩,rfl⟩;rw [fE];fin_cases r
    . exact ((hd i).1 rfl).elim
    . exact ((hd i).2 rfl).elim
    . rfl
  . simp only [fm,h,↓reduceDIte]
 have hl:∀ {a b},N a->N b->SO f a b->SO P.fS (inl a) (inl b):=fun {a b} ha hb h=>by
  obtain ⟨k,hk⟩:=(soNat f a b).mp h;clear h
  induction k using Nat.strong_induction_on generalizing a with
  | h k ih =>
   cases k with
   | zero=>rw [pow_zero,Perm.one_apply] at hk;subst hk;exact oR _
   | succ k' =>
    by_cases he:∃ i,a=P.e i
    . rcases he with ⟨i,rfl⟩
      match k' with
      | 0=>exact ((hb i).2 hk.symm).elim
      | 1=>exact ((hb i).1 hk.symm).elim
      | k''+2 =>
       have hj:(P.fS ^ (3:Nat)) (inl (P.e i))=inl ((f ^ (3:Nat)) (P.e i)):=by
        change P.fS (P.fS (P.fS _))=_;rw [show P.fS (inl (P.e i))=inr (i,14) from P.sc i 2,hoR i (by decide)];exact P.st i 0
       exact oT ⟨(3:Nat),by rw [zpow_natCast];exact hj⟩
        (ih k'' (by omega) (h3 i) (by change (f ^ k'') ((f ^ (3:Nat)) (P.e i))=b;rw [<- Perm.mul_apply,<- pow_add];simpa [Nat.add_assoc] using hk))
    . push Not at he
      exact oT (o1 (hoI fun ⟨i,r⟩ e=>match r with | 0=>(ha i).1 e.symm | 1=>(ha i).2 e.symm | 2=>he i e.symm))
       (ih k' (by omega) (fun j=>⟨fun e=>(ha j).2 (f.injective e),fun e=>he j (f.injective e)⟩) (by simpa [pow_succ,Perm.mul_apply] using hk))
 have hir:∀ i k,SO P.fS (inr (i,fR k)) (inr (i,k)):=fun i k =>
  ⟨(fN k:Nat),by simpa [(pPk k).2.1] using rIt (fun j _ h=>hoR j h) i (fR k) (fN k) fun j hj=>(pPk k).2.2 ⟨j,by have:=(pPk k).1;omega⟩ (by simpa using hj)⟩
 have feq:OrbitSet P.fS ≃ Face P.M ⊕ (Fin m × F7):=oEq P.fS fm
  (fun x=>by
   cases x with
   | inl d =>
    by_cases h:∃ p,P.eD p=d
    . rcases h with ⟨⟨i,r⟩,rfl⟩;rw [show P.fS (inl (P.eD (i,r)))=inr (i,pS (tD r)) from P.sc i r,fE];fin_cases r <;> rfl
    . push Not at h
      rw [hoI h,fo fun j=>⟨fun e=>h (j,1) (f.injective e.symm),fun e=>h (j,2) (f.injective e.symm)⟩,fo fun j=>⟨(h (j,0)).symm,(h (j,1)).symm⟩]
      exact ca inl (Qs (oS (soApp f d)))
   | inr ik =>
    rcases ik with ⟨i,k⟩
    by_cases h7:k=7
    . subst h7;rw [show P.fS (inr (i,7))=inl (f (P.e3 i)) from P.st i 0,fo (h3 i)];exact ca inl ((Qs (oS (soApp f (P.e3 i)))).trans (P.feD i 0))
    by_cases h9:k=9
    . subst h9;rw [show P.fS (inr (i,9))=inl (P.eD (i,0)) from P.st i 1,fE];rfl
    by_cases h13:k=13
    . subst h13;rw [show P.fS (inr (i,13))=inl (P.eD (i,1)) from P.st i 2,fE];rfl
    rw [hoR i ⟨h7,h9,h13⟩];simp only [fm];rw [pFp k ⟨h7,h9,h13⟩])
  (fun {x y} h=>by
   let rep:Fin m × F7->PD n m:=fun (i,r)=>match r.val with | 0=>inl (P.e2 i) | 1=>inl (P.e3 i) | _=>inr (i,fV r)
   have toR:∀ z,match fm z with | inl q=>∃ d,fO P.M d=q/\N d/\SO P.fS (inl d) z | inr ir=>SO P.fS (rep ir) z:=fun z=>by
    cases z with
    | inl d =>
     by_cases h:∃ p,P.eD p=d
     . rcases h with ⟨⟨i,r⟩,rfl⟩;rw [fE];fin_cases r
       . exact oR _
       . exact oR _
       . exact ⟨P.e i,rfl,h1 i,oR _⟩
     . push Not at h;have hd:N d:=fun j=>⟨(h (j,0)).symm,(h (j,1)).symm⟩;rw [fo hd];exact ⟨d,rfl,hd,oR _⟩
    | inr ik =>
     rcases ik with ⟨i,k⟩;have hr:=hir i k;simp only [fm,fR] at hr ⊢;generalize pF k=o at hr ⊢
     cases o with
     | none=>exact ⟨P.e i,rfl,h1 i,oT (o1 (P.sc i 2)) hr⟩
     | some r =>
      fin_cases r
      . exact oT (o1 (P.sc i 1)) hr
      . exact oT (o1 (P.sc i 0)) hr
      all_goals exact hr
   have hx:=toR x;have hy:=toR y;rw [h] at hx
   cases hv:fm y with
   | inl q=>rw [hv] at hx hy;obtain ⟨a,fa,na,oa⟩:=hx;obtain ⟨b,fb,nb,ob⟩:=hy;exact oT (oS oa) (oT (hl na nb (Qe (fa.trans fb.symm))) ob)
   | inr ir=>rw [hv] at hx hy;exact oT (oS hx) hy)
  (by
   rintro (q | ⟨i,r⟩)
   . by_cases hi:∃ i,fO P.M (P.e i)=q
     . rcases hi with ⟨i,rfl⟩;exact ⟨inr (i,14),rfl⟩
     . induction q using Quotient.ind with | _ d =>
       exact ⟨inl d,fo fun j=>⟨fun h=>hi ⟨j,(P.feD j 0).symm.trans (ca _ h.symm)⟩,fun h=>hi ⟨j,(P.feD j 1).symm.trans (ca _ h.symm)⟩⟩⟩
   . exact ⟨inr (i,fV r),by fin_cases r <;> rfl⟩)
 unfold numOrbits;rw [Nat.card_congr feq,Nat.card_sum,Nat.card_prod];simp [Nat.mul_comm]
private noncomputable def G:LM (n+11*m) where
 hm:=by have:=P.M.hm;omega
 α:=pc (Dq n m) P.aS
 σ:=pc (Dq n m) P.sS
 α_invol d:=by
  simp only [permCongr_apply,symm_apply_apply]
  have h:∀ x,P.aS (P.aS x)=x:=fun x=>by cases x with | inl a=>exact ca inl (P.M.α_invol a) | inr ik=>exact ca inr (Prod.ext rfl (pAi ik.2))
  rw [h,apply_symm_apply]
 α_fpfree d h:=by
  have h':P.aS ((Dq n m).symm d)=(Dq n m).symm d:=by have:=ca (Dq n m).symm h;simpa [permCongr_apply] using this
  cases hx:(Dq n m).symm d with
  | inl a=>rw [hx] at h';exact P.M.α_fpfree a (inl.inj h')
  | inr ik=>rw [hx] at h';exact pAf ik.2 (ca Prod.snd (inr.inj h'))
 connected d1 d2:=by
  let D:=Dq n m;let R:=ReflTransGen (fun a b:PD n m=>b=P.aS a\/b=P.sS a)
  have hso:∀ {a b},SO P.sS a b->R a b:=fun {a b} h=>by
   obtain ⟨k,rfl⟩:=(soNat P.sS a b).mp h;clear h;induction k with | zero=>exact .refl | succ k ih=>rw [pow_succ',Perm.mul_apply];exact .tail ih (Or.inr rfl)
  have hsym:∀ {a b},R a b->R b a:=fun hab=>by
   induction hab with
   | refl=>exact .refl
   | @tail c d _ hcd ih =>
    refine ReflTransGen.trans ?_ ih
    rcases hcd with rfl | rfl
    . refine .single (Or.inl ?_);cases c with | inl a=>exact ca inl (P.M.α_invol a).symm | inr ik=>exact ca inr (Prod.ext rfl (pAi ik.2).symm)
    . exact hso (oS (soApp P.sS c))
  have hl:∀ a b,R (inl a) (inl b):=fun a b=>by
   induction P.M.connected a b with
   | refl=>exact .refl
   | @tail c d _ hcd ih =>
    rcases hcd with rfl | rfl
    . exact ih.tail (Or.inl rfl)
    . obtain ⟨r,_,hr,_⟩:=P.sFO c;exact ih.trans (hso ⟨r,by simpa using hr⟩)
  have hto:∀ z:PD n m,∃ d,R (inl d) z:=fun z=>by
   cases z with
   | inl d=>exact ⟨d,.refl⟩
   | inr ik =>
    rcases ik with ⟨i,k⟩;refine ⟨P.cD (i,0),?_⟩
    have h0:R (inl (P.cD (i,0))) (inr (i,0)):=.single (Or.inr (P.sc i 0).symm)
    have hr:=hso (P.sRp i k);simp only [sR] at hr;generalize pE k=s at hr
    fin_cases s
    . exact h0.trans hr
    . exact ((hl _ _).tail (Or.inr (P.sc i 1).symm)).trans hr
    . exact ((hl _ _).tail (Or.inr (P.sc i 2).symm)).trans hr
    . exact (h0.tail (Or.inl rfl)).trans hr
    . exact ((h0.trans (hso (P.sRp i 2))).tail (Or.inl rfl)).trans hr
    . exact ((h0.trans (hso (P.sRp i 4))).tail (Or.inl rfl)).trans hr
    . exact ((h0.trans (hso (P.sRp i 6))).tail (Or.inl rfl)).trans hr
  obtain ⟨dx,hdx⟩:=hto (D.symm d1);obtain ⟨dy,hdy⟩:=hto (D.symm d2)
  have hm:∀ a b,R a b->ReflTransGen (fun u v=>v=pc D P.aS u\/v=pc D P.sS u) (D a) (D b):=fun a b hab=>by
   induction hab with | refl=>exact .refl | @tail c d _ hcd ih=>rcases hcd with rfl | rfl <;> exact .tail ih (by simp [permCongr_apply])
  simpa using hm _ _ ((hsym hdx).trans ((hl dx dy).trans hdy))
 planar:=by
  have h1:numOrbits (pc (Dq n m) P.sS)=numOrbits P.M.σ+4*m:=by unfold numOrbits;rw [Nat.card_congr ((oPc (Dq n m) P.sS).trans P.vEq),Nat.card_sum,Nat.card_prod];simp [Nat.mul_comm]
  have h2:numOrbits (pc (Dq n m) P.sS*pc (Dq n m) P.aS)=numOrbits (P.M.σ*P.M.α)+7*m:=by
   rw [show pc (Dq n m) P.sS*pc (Dq n m) P.aS=pc (Dq n m) P.fS from (map_mul (permCongrHom (Dq n m)) P.sS P.aS).symm];exact (Nat.card_congr (oPc (Dq n m) P.fS)).trans P.nf
  have:=P.M.planar;omega
private noncomputable def V:Vertex P.G ≃ Vertex P.M ⊕ (Fin m × F4):=(oPc (Dq n m) P.sS).trans P.vEq
private noncomputable def oV (a:Vertex P.M):Vertex P.G:=P.V.symm (inl a)
private noncomputable def nV (i:Fin m) (r:F4):Vertex P.G:=P.V.symm (inr (i,r))
private lemma oVi:Injective P.oV:=P.V.symm.injective.comp inl_injective
private lemma Va (x:PD n m):P.V (vertexOf P.G (Dq n m x))=P.vM x:=by change P.vM ((Dq n m).symm (Dq n m x))=_;simp
private lemma Ga (x:PD n m):P.G.α (Dq n m x)=Dq n m (P.aS x):=by simp [G,permCongr_apply]
private lemma Dr:Dq n m (inl (rootDart P.M))=rootDart P.G:=by ext;rfl
private lemma adjI (u v:Vertex P.G):(uG P.G).Adj u v↔P.V u≠P.V v /\
  ((∃ d,P.V u=inl (vertexOf P.M d)/\P.V v=inl (vertexOf P.M (P.M.α d)))\/(∃ i k,P.V u=P.pV i (pE k)/\P.V v=P.pV i (pE (pA k)))):=by
 let D:=Dq n m;refine ⟨fun ⟨ne,d,hu,hv⟩=>?_,fun ⟨ne,h⟩=>?_⟩
 . subst hu hv;refine ⟨fun h=>ne (P.V.injective h),?_⟩;rw [<- D.apply_symm_apply d,P.Ga]
   cases D.symm d with | inl a=>exact Or.inl ⟨a,P.Va _,P.Va _⟩ | inr ik=>exact Or.inr ⟨ik.1,ik.2,P.Va _,P.Va _⟩
 . rcases h with ⟨a,hu,hv⟩ | ⟨i,k,hu,hv⟩
   . exact ⟨fun h=>ne (ca P.V h),D (inl a),P.V.injective (by rw [P.Va,hu];rfl),P.V.injective (by rw [P.Ga,P.Va,hv];rfl)⟩
   . exact ⟨fun h=>ne (ca P.V h),D (inr (i,k)),P.V.injective (by rw [P.Va,hu];rfl),P.V.injective (by rw [P.Ga,P.Va,hv];rfl)⟩
private lemma adjO (a b:Vertex P.M):(uG P.G).Adj (P.oV a) (P.oV b)↔(uG P.M).Adj a b:=by
 rw [P.adjI];simp only [oV,apply_symm_apply,ne_eq,inl.injEq]
 refine ⟨fun ⟨ne,h⟩=>?_,fun ⟨ne,d,ha,hb⟩=>⟨ne,Or.inl ⟨d,ha.symm,hb.symm⟩⟩⟩
 rcases h with ⟨d,ha,hb⟩ | ⟨i,k,ha,hb⟩
 . exact ⟨ne,d,ha.symm,hb.symm⟩
 . exact (pEi k).elim (fun h=>(P.pVn i h a ha.symm).elim) (fun h=>(P.pVn i h b hb.symm).elim)
private lemma adjN (i:Fin m) (r:F4) (w:Vertex P.G) :
  (uG P.G).Adj (P.nV i r) w↔∃ s:F7,(∃ k:F22,pE k=⟨r.val+3,by omega⟩/\pE (pA k)=s)/\P.V w=P.pV i s:=by
 have hp:P.pV i ⟨r.val+3,by omega⟩=inr (i,r):=by simp [pV]
 rw [P.adjI];simp only [nV,apply_symm_apply]
 refine ⟨?_,fun ⟨s,⟨k,k1,k2⟩,hw⟩=>⟨fun e=>pEn k (by rw [k1,k2];exact P.pVi i (by rw [hp,e,hw])),Or.inr ⟨i,k,by rw [k1,hp],by rw [k2,hw]⟩⟩⟩
 rintro ⟨_,⟨_,h,_⟩ | ⟨j,k,hu,hv⟩⟩
 . exact absurd h (by simp)
 . unfold pV at hu;split_ifs at hu with hlt;simp only [inr.injEq,Prod.mk.injEq] at hu
   rcases hu with ⟨rfl,hr⟩;exact ⟨pE (pA k),⟨k,Fin.ext (by have:=ca Fin.val hr;dsimp at this ⊢;omega),rfl⟩,hv⟩
private lemma adjP (i:Fin m) {s t:F7} (h:∃ k:F22,pE k=s/\pE (pA k)=t):(uG P.G).Adj (P.V.symm (P.pV i s)) (P.V.symm (P.pV i t)):=by
 obtain ⟨k,k1,k2⟩:=h;rw [P.adjI];simp only [apply_symm_apply];exact ⟨fun e=>pEn k (by rw [k1,k2];exact P.pVi i e),Or.inr ⟨i,k,by rw [k1],by rw [k2]⟩⟩
private lemma h3G:M3 P.G:=by
 let D:=Dq n m
 have hn:numOrbits P.G.σ=numOrbits P.M.σ+4*m:=by unfold numOrbits;rw [Nat.card_congr P.V,Nat.card_sum,Nat.card_prod];simp [Nat.mul_comm]
 refine ⟨by have:=P.h3.1;omega,?_,?_,?_⟩
 . intro d hl;have h:=ca P.V hl;rw [<- D.apply_symm_apply d,P.Ga,P.Va,P.Va] at h
   cases hx:D.symm d with | inl a=>rw [hx] at h;exact P.h3.2.1 a (inl.inj h) | inr ik=>rw [hx] at h;exact pEn ik.2 (P.pVi ik.1 h)
 . intro d1 d2 h1 h2;have v1:=ca P.V h1;have v2:=ca P.V h2
   rw [<- D.apply_symm_apply d1,<- D.apply_symm_apply d2] at v1 v2;rw [P.Ga,P.Ga,P.Va,P.Va] at v2;rw [P.Va,P.Va] at v1
   have hlr:∀ (a:Fin (2*n)) (i:Fin m) (k:F22),inl (vertexOf P.M a)=P.pV i (pE k)->inl (vertexOf P.M (P.M.α a))=P.pV i (pE (pA k))->False :=
    fun _ i k e1 e2=>(pEi k).elim (fun h=>P.pVn i h _ e1.symm) (fun h=>P.pVn i h _ e2.symm)
   suffices D.symm d1=D.symm d2 from D.symm.injective this
   cases x1:D.symm d1 with
   | inl a1=>cases x2:D.symm d2 with
     | inl a2=>rw [x1,x2] at v1 v2;exact ca inl (P.h3.2.2.1 a1 a2 (inl.inj v1) (inl.inj v2))
     | inr ik=>rw [x1,x2] at v1 v2;exact (hlr a1 ik.1 ik.2 v1 v2).elim
   | inr ik1=>cases x2:D.symm d2 with
     | inl a2=>rw [x1,x2] at v1 v2;exact (hlr a2 ik1.1 ik1.2 v1.symm v2.symm).elim
     | inr ik2 =>
      rcases ik1 with ⟨i1,k1⟩;rcases ik2 with ⟨i2,k2⟩;rw [x1,x2] at v1 v2
      have hg:∀ {s1 s2:F7},3<=s1.val->P.pV i1 s1=P.pV i2 s2->i1=i2:=fun {s1 s2} hs he=>by unfold pV at he;split_ifs at he <;> simp at he <;> omega
      have:i1=i2:=(pEi k1).elim (fun h=>hg h v1) (fun h=>hg h v2);subst this;rw [pEp k1 k2 (P.pVi i1 v1) (P.pVi i1 v2)]
 . intro u v
   let W:={w:Vertex P.G // w≠u/\w≠v};let H:=(uG P.G).induce {w | w≠u/\w≠v}
   have:Finite (Vertex P.M):=Quotient.finite _
   have hO:∀ a b (ha:P.oV a≠u/\P.oV a≠v) (hb:P.oV b≠u/\P.oV b≠v),H.Reachable ⟨P.oV a,ha⟩ ⟨P.oV b,hb⟩:=fun a b ha hb=>by
    have ex:∀ x,P.oV a≠x->P.oV b≠x->∃ c,c≠a/\c≠b/\∀ w,w≠c->P.oV w≠x:=fun x ax bx=>by
     cases hx:P.V x with
     | inl c=>have hx':x=P.oV c:=P.V.injective (by simp [oV,hx]);exact ⟨c,by rintro rfl;exact ax hx'.symm,by rintro rfl;exact bx hx'.symm,fun w hw e=>hw (P.oVi (e.trans hx'))⟩
     | inr _=>obtain ⟨c,ca',cb',_⟩:=ne3 P.h3.1 a b a;exact ⟨c,ca',cb',fun w _ e=>by have:=ca P.V e;simp [oV,hx] at this⟩
    obtain ⟨u0,ua,ub,hu⟩:=ex u ha.1 hb.1;obtain ⟨v0,va,vb,hv⟩:=ex v ha.2 hb.2
    obtain ⟨p⟩:=P.h3.2.2.2 u0 v0 ⟨a,ua.symm,va.symm⟩ ⟨b,ub.symm,vb.symm⟩
    let f:{w:Vertex P.M // w≠u0/\w≠v0}->W:=fun x=>⟨P.oV x.1,hu x.1 x.2.1,hv x.1 x.2.2⟩
    have lt:∀ {x y},((uG P.M).induce {w | w≠u0/\w≠v0}).Walk x y->H.Reachable (f x) (f y):=fun w=>by
     induction w with | nil=>exact .refl _ | @cons _ _ _ h _ ih=>exact (show H.Adj (f _) (f _) from (P.adjO _ _).mpr h).reachable.trans ih
    exact lt p
   have hT:∀ x:W,∃ (a:Vertex P.M) (ha:P.oV a≠u/\P.oV a≠v),H.Reachable x ⟨P.oV a,ha⟩:=fun ⟨xw,x2⟩=>by
    cases hx:P.V xw with
    | inl a=>have hx':xw=P.oV a:=P.V.injective (by simp [oV,hx]);subst hx';exact ⟨a,x2,.refl _⟩
    | inr ir =>
     rcases ir with ⟨i,r⟩;let q:F7->Vertex P.G:=fun s=>P.V.symm (P.pV i s);have qi:Injective q:=P.V.symm.injective.comp (P.pVi i)
     have sv:∀ {s t:F7},s≠t->¬ (q s≠u/\q s≠v)->¬ (q t≠u/\q t≠v)->∀ c,c≠s->c≠t->q c≠u/\q c≠v:=fun hst h1 h2 c cs ct=>by
      by_contra hc;simp only [not_and_or,not_not] at h1 h2 hc
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases hc with hc | hc <;> first | exact hst (qi (h1.trans h2.symm)) | exact cs (qi (hc.trans h1.symm)) | exact ct (qi (hc.trans h2.symm))
     let s:F7:=⟨r.val+3,by omega⟩;have xs:xw=q s:=P.V.injective (by simp [q,s,pV,hx])
     obtain ⟨ab,ca',cb',xa,xb,ya,yb,a3,b3,c3,sa',sb',sx,xy,yc⟩:=pTk r
     set t:=pT r;set a:=t.1;set b:=t.2.1;set c:=t.2.2.1;set x1:=t.2.2.2.1;set y1:=t.2.2.2.2
     have ed:∀ {z1 z2} (h1:q z1≠u/\q z1≠v) (h2:q z2≠u/\q z2≠v),(∃ k,pE k=z1/\pE (pA k)=z2)->H.Reachable ⟨q z1,h1⟩ ⟨q z2,h2⟩ :=
      fun h1 h2 ha=>(show H.Adj ⟨q _,h1⟩ ⟨q _,h2⟩ from P.adjP i ha).reachable
     subst xs
     have mk:∀ {z:F7} (hz:z.val<3) (hq:q z≠u/\q z≠v),H.Reachable ⟨q s,x2⟩ ⟨q z,hq⟩->∃ (w:Vertex P.M) (hw:P.oV w≠u/\P.oV w≠v),H.Reachable ⟨q s,x2⟩ ⟨P.oV w,hw⟩ :=
      fun {z} hz hq hr=>by have he:q z=P.oV (vertexOf P.M (P.cD (i,⟨z.val,hz⟩))):=(by simp [q,oV,pV,hz]);exact ⟨_,he ▸ hq,by simpa [he] using hr⟩
     by_cases qa:q a≠u/\q a≠v
     . exact mk a3 qa (ed x2 qa sa')
     . by_cases qb:q b≠u/\q b≠v
       . exact mk b3 qb (ed x2 qb sb')
       . have hx1:=sv ab qa qb x1 xa xb;have hy1:=sv ab qa qb y1 ya yb;have hc1:=sv ab qa qb c ca' cb'
         have rx:H.Reachable ⟨q s,x2⟩ ⟨q x1,hx1⟩:=sx.elim (fun h=>by rw [show (⟨q s,x2⟩:W)=⟨q x1,hx1⟩ from Subtype.ext (ca q h)]) (ed x2 hx1)
         exact mk c3 hc1 (rx.trans ((ed hx1 hy1 xy).trans (ed hy1 hc1 yc)))
   have hne:Nonempty W:=by have:Finite (Vertex P.G):=Quotient.finite _;obtain ⟨w,wu,wv,_⟩:=ne3 (show 4<=Nat.card (Vertex P.G) by have:=P.h3.1;change 4<=numOrbits P.G.σ;omega) u v u;exact ⟨⟨w,wu,wv⟩⟩
   exact @SimpleGraph.Connected.mk _ H (fun x y=>by obtain ⟨a,ha,xa⟩:=hT x;obtain ⟨b,hb,yb⟩:=hT y;exact xa.trans ((hO a b ha hb).trans yb.symm)) hne
end PS
private def IsPBV {k:Nat} (N:LM k) (u:Vertex N):Prop :=
 ∃ v:F7->Vertex N,Injective v /\
  (∀ j:F4,v ⟨j.val+3,by omega⟩≠vertexOf N (rootDart N)/\v ⟨j.val+3,by omega⟩≠vertexOf N (N.α (rootDart N))) /\
  (∀ q:F4,∀ w,(uG N).Adj (v ⟨q.val+3,by omega⟩) w↔∃ s:F7,pAB q s=true/\w=v s)/\∃ j:F4,u=v ⟨j.val+3,by omega⟩
private lemma isoPBV {k:Nat} {A B:LM k} {p:Perm (Fin (2*k))}
  (h0:p (rootDart A)=rootDart B) (ha:∀ d,p (A.α d)=B.α (p d)) (hs:∀ d,p (A.σ d)=B.σ (p d)) (u:Vertex A):IsPBV A u↔IsPBV B (mapIso_vertexEquiv hs u):=by
 have hd:∀ {X Y:LM k} {t:Perm (Fin (2*k))} (_:t (rootDart X)=rootDart Y)
   (ha':∀ d,t (X.α d)=Y.α (t d)) (hs':∀ d,t (X.σ d)=Y.σ (t d)) (x:Vertex X),IsPBV X x->IsPBV Y (mapIso_vertexEquiv hs' x):=by
  rintro X Y t h0' ha' hs' x ⟨v,hi,hnr,hA,j,rfl⟩;let e:=mapIso_vertexEquiv hs'
  refine ⟨e ∘ v,e.injective.comp hi,fun q =>
   ⟨fun he=>(hnr q).1 (e.injective (by change e _=vertexOf Y (t (rootDart X));rw [h0'];exact he)),
    fun he=>(hnr q).2 (e.injective (by change e _=vertexOf Y (t (X.α (rootDart X)));rw [ha',h0'];exact he))⟩,
   fun q w=>by rw [<- e.apply_symm_apply w,show (e ∘ v) _=e (v _) from rfl,<- mapIso_adj_iff ha' hs',hA];simp [e,symm_apply_eq],⟨j,rfl⟩⟩
 refine ⟨hd h0 ha hs u,fun hB=>?_⟩
 have hss:∀ d,p.symm (B.σ d)=A.σ (p.symm d):=fun d=>p.injective (by rw [apply_symm_apply,hs,apply_symm_apply])
 have hid:mapIso_vertexEquiv hss (mapIso_vertexEquiv hs u)=u:=by induction u using Quotient.ind with | _ d=>change vertexOf A (p.symm (p d))=vertexOf A d;simp
 simpa [hid] using hd (by rw [<- h0,symm_apply_apply]) (fun d=>p.injective (by rw [apply_symm_apply,ha,apply_symm_apply])) hss _ hB
private lemma psPBV {n m:Nat} (P:PS n m) (hf:¬ PB' P.M) (u:Vertex P.G):IsPBV P.G u↔(P.V u).isRight:=by
 have hrt:P.V (vertexOf P.G (rootDart P.G))=inl (vertexOf P.M (rootDart P.M)):=by rw [<- P.Dr,P.Va];rfl
 have hart:P.V (vertexOf P.G (P.G.α (rootDart P.G)))=inl (vertexOf P.M (P.M.α (rootDart P.M))):=by rw [<- P.Dr,P.Ga,P.Va];rfl
 constructor
 . rintro ⟨v,hi,hnr,ha,hm⟩
   let NA (x:Vertex P.G):=∀ i (c:F3),P.V x≠inl (vertexOf P.M (P.cD (i,c)));let R (s:F7):=(P.V (v s)).isRight
   have hA:∀ q:F4,NA (v ⟨q.val+3,by omega⟩):=fun q i col hqx=>by
    classical
    let x:=vertexOf P.M (P.cD (i,col));have hq:v ⟨q.val+3,by omega⟩=P.oV x:=P.V.injective (by simp [PS.oV,x,hqx])
    obtain ⟨w1,w2,w3,h1,h2,h3,hw1,hw2,hw3⟩:=adj3 P.h3 x;obtain ⟨r1,r2,hr,k1,k2⟩:=pC2 col
    have a1:(uG P.G).Adj (P.oV x) (P.nV i r1):=by simpa [PS.oV,PS.nV,PS.pV,x] using P.adjP i k1
    have a2:(uG P.G).Adj (P.oV x) (P.nV i r2):=by simpa [PS.oV,PS.nV,PS.pV,x] using P.adjP i k2
    have hon:∀ y r,P.oV y≠P.nV i r:=fun y r h=>by have:=ca P.V h;simp [PS.oV,PS.nV] at this
    have hnn:P.nV i r1≠P.nV i r2:=fun h=>hr (by have:=ca P.V h;simpa [PS.nV] using this)
    have h5:({P.oV w1,P.oV w2,P.oV w3,P.nV i r1,P.nV i r2}:Finset _).card=5:=by simp [P.oVi.eq_iff,hon,hnn,h1,h2,h3]
    have hsub:({P.oV w1,P.oV w2,P.oV w3,P.nV i r1,P.nV i r2}:Finset _) ⊆ image v (univ.filter fun s=>pAB q s=true):=fun y hy=>by
     obtain ⟨s,hs,rfl⟩:=(ha q y).mp (by rw [hq];simp only [mem_insert,mem_singleton] at hy;rcases hy with rfl | rfl | rfl | rfl | rfl <;> first | exact (P.adjO _ _).mpr hw1 | exact (P.adjO _ _).mpr hw2 | exact (P.adjO _ _).mpr hw3 | exact a1 | exact a2)
     exact mem_image.mpr ⟨s,mem_filter.mpr ⟨mem_univ s,hs⟩,rfl⟩
    have:=(card_le_card hsub).trans (card_image_le.trans (pFc q));omega
   have hN:∀ {x y},(P.V x).isRight=false->NA x->(uG P.G).Adj x y->(P.V y).isRight=false:=fun {x y} xf nx xy=>by
    cases hx:P.V x with
    | inr _=>simp [hx] at xf
    | inl a=>cases hy:P.V y with
      | inl _=>rfl
      | inr ir =>
       have xy':(uG P.G).Adj (P.nV ir.1 ir.2) x:=by rw [<- P.V.injective (by simp [PS.nV,hy]:P.V y=P.V (P.nV ir.1 ir.2))];exact xy.symm
       rw [P.adjN] at xy';obtain ⟨s,_,hs⟩:=xy';rw [hx] at hs;unfold PS.pV at hs;split_ifs at hs with hlt
       exact (nx ir.1 ⟨s.val,hlt⟩ (by rw [hx,hs])).elim
   have hS:∀ {x y},NA x->NA y->(uG P.G).Adj x y->(P.V x).isRight=(P.V y).isRight:=fun {x y} nx ny xy=>by
    cases hx:(P.V x).isRight
    . exact (hN hx nx xy).symm
    . cases hy:(P.V y).isRight
      . have:=hN hy ny xy.symm;rw [hx] at this;exact absurd this (by decide)
      . rfl
   have e34:R 3=R 4:=hS (hA 0) (hA 1) ((ha 0 (v 4)).mpr ⟨4,by decide,rfl⟩)
   have e45:R 4=R 5:=hS (hA 1) (hA 2) ((ha 1 (v 5)).mpr ⟨5,by decide,rfl⟩)
   have e56:R 5=R 6:=hS (hA 2) (hA 3) ((ha 2 (v 6)).mpr ⟨6,by decide,rfl⟩)
   by_cases hr3:R 3=true
   . rcases hm with ⟨j,rfl⟩;fin_cases j <;> first | exact hr3 | exact e34.symm.trans hr3 | exact e45.symm.trans (e34.symm.trans hr3) | exact e56.symm.trans (e45.symm.trans (e34.symm.trans hr3))
   . exfalso;apply hf
     have f3:R 3=false:=Bool.eq_false_iff.mpr hr3;have f4:R 4=false:=e34.symm.trans f3;have f5:R 5=false:=e45.symm.trans f4;have f6:R 6=false:=e56.symm.trans f5
     have hO:∀ s:F7,∃ a,P.V (v s)=inl a:=fun s=>by
      have sf:R s=false:=by
       fin_cases s
       . exact hN f3 (hA 0) ((ha 0 (v 0)).mpr ⟨0,by decide,rfl⟩)
       . exact hN f3 (hA 0) ((ha 0 (v 1)).mpr ⟨1,by decide,rfl⟩)
       . exact hN f6 (hA 3) ((ha 3 (v 2)).mpr ⟨2,by decide,rfl⟩)
       . exact f3
       . exact f4
       . exact f5
       . exact f6
      cases h:P.V (v s) with | inl a=>exact ⟨a,rfl⟩ | inr _=>dsimp [R] at sf;rw [h] at sf;simp at sf
     choose v0 hv0 using hO;have hve:∀ s,v s=P.oV (v0 s):=fun s=>P.V.injective (by simp [PS.oV,hv0 s])
     have ho:∀ (q:F4) w,(uG P.M).Adj (v0 ⟨q.val+3,by omega⟩) w↔∃ s:F7,pAB q s=true/\w=v0 s:=fun q w=>by rw [<- P.adjO,<- hve,ha q];simp [hve,PS.oV]
     refine ⟨v0,fun a b h=>hi (by rw [hve a,hve b,h]),
      fun j=>⟨fun e=>(hnr j).1 (P.V.injective (by rw [hv0,hrt,e])),fun e=>(hnr j).2 (P.V.injective (by rw [hv0,hart,e]))⟩,
      fun w=>by simpa [pAB,or_assoc] using ho 0 w,fun w=>by simpa [pAB,or_assoc] using ho 1 w,
      fun w=>by simpa [pAB,or_assoc] using ho 2 w,fun w=>by simpa [pAB,or_assoc] using ho 3 w⟩
 . intro hr
   cases hu:P.V u with
   | inl _=>simp [hu] at hr
   | inr ir =>
    rcases ir with ⟨i,r⟩;let v:F7->Vertex P.G:=fun s=>P.V.symm (P.pV i s)
    have hnr:∀ (j:F4) (z:Vertex P.G) (a:Vertex P.M),P.V z=inl a->v ⟨j.val+3,by omega⟩≠z:=fun j z a hz he =>
     P.pVn i (s:=⟨j.val+3,by omega⟩) (by dsimp;omega) a (by have:=ca P.V he;simpa [v,hz] using this)
    refine ⟨v,P.V.symm.injective.comp (P.pVi i),fun j=>⟨hnr j _ _ hrt,hnr j _ _ hart⟩,fun q w=>?_,⟨r,P.V.injective (by simp [v,PS.pV,hu])⟩⟩
    rw [show v ⟨q.val+3,by omega⟩=P.nV i q by simp [v,PS.nV,PS.pV],P.adjN]
    exact exists_congr fun s=>and_congr (pAj q s) ⟨fun hw=>P.V.injective (by simp [v,hw]),fun hw=>by simp [v,hw]⟩
private lemma psRec {n m:Nat} (P1 P2:PS n m) (hf1:¬ PB' P1.M) (hf2:¬ PB' P2.M) (hiso:MapIso P1.G P2.G) :
  MapIso P1.M P2.M/\(P1.M=P2.M->∀ f:Face P1.M,(∃ i,fO P1.M (P1.e i)=f)↔∃ i,fO P1.M (P2.e i)=f):=by
 let D:=Dq n m;obtain ⟨p,h0,ha,hs⟩:=hiso;let qS:Perm (PD n m):=D.symm.permCongr p
 have hp:∀ x,D (qS x)=p (D x):=fun x=>by simp [qS,permCongr_apply]
 have hI:∀ (P:PS n m) (_:¬ PB' P.M) (x:PD n m),(¬ IsPBV P.G (vertexOf P.G (D x))/\¬ IsPBV P.G (vertexOf P.G (P.G.α (D x))))↔x.isLeft:=fun P hf x=>by
  rw [P.Ga,psPBV P hf,psPBV P hf,P.Va,P.Va]
  cases x with
  | inl d=>simp [PS.vM,PS.aS]
  | inr ik=>simp only [PS.vM,PS.aS,sumCongr_apply,map_inr,prodCongr_apply,isLeft_inr,Bool.false_eq_true,iff_false];rintro ⟨h1,h2⟩;exact (pEi ik.2).elim (fun h=>h1 ((P.pVr ik.1 _).mpr h)) (fun h=>h2 ((P.pVr ik.1 _).mpr h))
 have hL:∀ x,(qS x).isLeft↔x.isLeft:=fun x=>by rw [<- hI P2 hf2 (qS x),<- hI P1 hf1 x,hp x,<- ha,isoPBV h0 ha hs,isoPBV h0 ha hs];rfl
 have hR:∀ x,(qS x).isRight↔x.isRight:=fun x=>by have hl:=hL x;cases px:qS x <;> cases hx:x <;> rw [px,hx] at hl <;> simp at hl ⊢
 have hD:∀ (q:Perm (PD n m)),(∀ x,(q x).isLeft↔x.isLeft)->∀ d,∃ d',q (inl d)=inl d':=fun q hq d=>by
  have hl:(q (inl d)).isLeft:=(hq _).mpr rfl;cases h:q (inl d) with | inl d'=>exact ⟨d',rfl⟩ | inr _=>simp [h] at hl
 choose f0 hf0 using hD qS hL;choose g0 hg0 using hD qS.symm fun x=>by simpa using (hL (qS.symm x)).symm
 let p0:Perm (Fin (2*n)):=⟨f0,g0,fun d=>inl.inj (by rw [<- hg0,<- hf0,symm_apply_apply]),fun d=>inl.inj (by rw [<- hf0,<- hg0,apply_symm_apply])⟩
 have hp0:∀ d,qS (inl d)=inl (p0 d):=hf0
 have h0':p0 (rootDart P1.M)=rootDart P2.M:=inl.inj (by rw [<- hp0];exact D.injective (by rw [hp,P1.Dr,h0,P2.Dr]))
 have hC:∀ {f1 f2:Perm (PD n m)},(∀ d,p (pc D f1 d)=pc D f2 (p d))->∀ x,qS (f1 x)=f2 (qS x):=fun hf x =>
  D.injective (by have:=hf (D x);simp only [permCongr_apply,symm_apply_apply] at this;rw [hp,this,<- hp,permCongr_apply,symm_apply_apply])
 have hA:=hC ha;have hS:=hC hs
 have ha':∀ d,p0 (P1.M.α d)=P2.M.α (p0 d):=fun d=>inl.inj (by rw [<- hp0];change qS (P1.aS (inl d))=P2.aS (inl (p0 d));rw [hA,hp0])
 have hs':∀ d,p0 (P1.M.σ d)=P2.M.σ (p0 d):=fun d=>by
  obtain ⟨r,hr,he,hm⟩:=P1.sFO d;obtain ⟨r0,hr0,he0,hm0⟩:=P2.sFO (p0 d)
  have hpw:∀ k:Nat,qS ((P1.sS ^ k) (inl d))=(P2.sS ^ k) (inl (p0 d)):=fun k=>by simpa [hp0] using mapIso_zpow_comm hS (k:Int) (inl d)
  have he':(P2.sS ^ r) (inl (p0 d))=inl (p0 (P1.M.σ d)):=by rw [<- hpw r,he,hp0]
  rcases lt_trichotomy r r0 with hlt | rfl | hgt
  . have:=hm0 r hr hlt;rw [he'] at this;simp at this
  . exact inl.inj (he'.symm.trans he0)
  . have:=(hR _).mpr (hm r0 hr0 hgt);rw [hpw r0,he0] at this;simp at this
 refine ⟨⟨p0,h0',ha',hs'⟩,fun hEq=>?_⟩
 cases P1 with | mk M1 h31 e1 he1=>cases P2 with | mk M2 h32 e2 he2 =>
 dsimp only at hEq;subst hEq
 have hid:∀ d,p0 d=d:=fun d=>by induction M1.connected (rootDart M1) d with | refl=>exact h0' | @tail _ _ _ hab ih=>rcases hab with rfl | rfl <;> simp [ha',hs',ih]
 have hF:∀ (P:PS n m) (f:Face P.M),(∃ i,fO P.M (P.e i)=f)↔∃ d,fO P.M d=f/\(P.sS (inl (P.M.α d))).isRight:=fun P f=>by
  refine ⟨fun ⟨i,hi⟩=>⟨P.e i,hi,by rw [show P.M.α (P.e i)=P.cD (i,2) from rfl,P.sc];rfl⟩,fun ⟨d,hd,hRd⟩=>?_⟩
  classical
  by_cases hc:∃ p,P.cD p=P.M.α d
  . rcases hc with ⟨⟨i,c⟩,hp⟩;exact ⟨i,by rw [<- hd,<- P.M.α.injective hp,P.feD]⟩
  . push Not at hc;rw [P.so hc] at hRd;simp at hRd
 intro f;rw [hF ⟨M1,h31,e1,he1⟩ f,hF ⟨M1,h32,e2,he2⟩ f]
 exact exists_congr fun d=>and_congr_right fun _=>by rw [<- hR,hS,hp0,hid]
private lemma pbChoose {n m:Nat}:patchBFreeCount n*Nat.choose (n / 3) m<=threeConnCount (n+11*m):=by
 classical
 have finRM:∀ k,Finite (RootedMap k):=fun k=>by have:Finite (LM k):=Finite.of_injective (fun M:LM k=>(M.α,M.σ)) fun a b h=>(by cases a;cases b;simp_all);exact Quotient.finite _
 let PB:={x:RootedMap n // IsThreeConnectedQ x/\¬ HasInteriorPatchBQ x};let TC:={y:RootedMap (n+11*m) // IsThreeConnectedQ y}
 let S:=((univ:Finset (Fin (n / 3))).powersetCard m:Type _);let M:PB->LM n:=fun x=>Quotient.out x.1
 have:=finRM n;have:=finRM (n+11*m)
 have hM3:∀ x:PB,M3 (M x):=fun x=>by have:=x.2.1;rwa [<- Quotient.out_eq x.1] at this
 have hMf:∀ x:PB,¬ PB' (M x):=fun x=>by have:=x.2.2;rwa [<- Quotient.out_eq x.1] at this
 have hEx:∀ x:PB,Nonempty (Fin (n / 3) ↪ Face (M x)):=fun x=>by
  have:Finite (Face (M x)):=Quotient.finite _;have:Fintype (Face (M x)):=Fintype.ofFinite _
  have:=fcGe (hM3 x);have:numOrbits ((M x).σ*(M x).α)=Fintype.card (Face (M x)):=Nat.card_eq_fintype_card
  let e:=(Fintype.equivFin (Face (M x))).symm;exact ⟨⟨fun j=>e ⟨j.val,by omega⟩,fun a b h=>Fin.ext (by simpa using ca Fin.val (e.injective h))⟩⟩
 let fE:∀ x:PB,Fin (n / 3) ↪ Face (M x):=fun x=>Classical.choice (hEx x)
 let eqI:∀ I:S,Fin m ≃ I.1:=fun I=>(Fintype.equivFinOfCardEq (by simpa using (mem_powersetCard.mp I.2).2)).symm
 let mkP:PB × S->PS n m:=fun ⟨x,I⟩=>⟨M x,hM3 x,fun i=>Quotient.out (fE x (eqI I i).1),fun i j h=>(eqI I).injective (Subtype.ext ((fE x).injective (by simpa [faceOf] using h)))⟩
 let Φ:PB × S->TC:=fun p=>⟨Quotient.mk (mapIsoSetoid _) (mkP p).G,(mkP p).h3G⟩
 have hP:Injective Φ:=by
  rintro ⟨x1,I1⟩ ⟨x2,I2⟩ h
  have ⟨hMi,hfs⟩:=psRec (mkP (x1,I1)) (mkP (x2,I2)) (hMf x1) (hMf x2) (Qe (ca Subtype.val h))
  have:x1=x2:=Subtype.ext (by rw [<- Quotient.out_eq x1.1,<- Quotient.out_eq x2.1];exact Qs hMi)
  subst this;refine Prod.ext rfl (Subtype.ext (Finset.ext fun a=>?_))
  have hm:∀ I:S,a ∈ I.1↔∃ i,fO (M x1) ((mkP (x1,I)).e i)=fE x1 a:=fun I =>
   ⟨fun ha=>⟨(eqI I).symm ⟨a,ha⟩,by change fO _ (Quotient.out (fE x1 (eqI I ((eqI I).symm ⟨a,ha⟩)).1))=_;simp [faceOf]⟩,
    fun ⟨i,hi⟩=>by have ha':(eqI I i).1=a:=(fE x1).injective (by simpa [mkP,faceOf] using hi);rw [<- ha'];exact (eqI I i).2⟩
  rw [hm I1,hm I2];exact hfs rfl (fE x1 a)
 have hc:=Nat.card_le_card_of_injective Φ hP;rw [Nat.card_prod] at hc
 rwa [show Nat.card S=Nat.choose (n / 3) m by rw [Nat.card_eq_fintype_card,Fintype.card_coe,card_powersetCard,Finset.card_univ,Fintype.card_fin]] at hc
private lemma expAux (M0:Nat) (hM0:1<=M0) (hR:(M0:ℝ)=2*4 ^ (11:Nat))
  (h3c:∀ k:Nat,4<=k->(threeConnCount k:ℝ)<=4 ^ k) :
  ∃ C ρ:ℝ,0<C/\0<ρ/\ρ<4/\∀ n:Nat,4<=n->(patchBFreeCount n:ℝ)<=C*ρ ^ n:=by
 have hpC:∀ m:Nat,M0 ^ m<=Nat.choose (M0*m) m:=fun m=>by
  induction m with
  | zero=>simp
  | succ m ih =>
   have h1:1<=M0*(m+1):=Nat.one_le_iff_ne_zero.mpr (by positivity)
   have h2:=Nat.add_one_mul_choose_eq (M0*(m+1) - 1) m;rw [Nat.sub_add_cancel h1] at h2
   rw [show Nat.choose (M0*(m+1)) (m+1)=M0*Nat.choose (M0*(m+1) - 1) m from (Nat.mul_right_cancel (Nat.succ_pos m) (by linarith)).symm,pow_succ']
   exact Nat.mul_le_mul_left M0 (ih.trans (Nat.choose_le_choose m (by rw [Nat.mul_add_one];omega)))
 let D:Nat:=3*M0;have hDN:0<D:=Nat.mul_pos (by decide) hM0;have hD:(0:ℝ)<D:=Nat.cast_pos.mpr hDN
 let r:ℝ:=4*(1 / 2:ℝ) ^ (1 / (D:ℝ))
 refine ⟨2,r,by norm_num,by positivity,?_,fun n hn=>?_⟩
 . have:(1 / 2:ℝ) ^ (1 / (D:ℝ))<1:=Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity);dsimp [r];linarith
 . let m:=(n / 3) / M0
   have hc:(patchBFreeCount n:ℝ)*(M0:ℝ) ^ m<=4 ^ (n+11*m):=by
    have h1:((patchBFreeCount n*M0 ^ m:Nat):ℝ)<=threeConnCount (n+11*m):=by
     exact_mod_cast (Nat.mul_le_mul_left _ ((hpC m).trans (Nat.choose_le_choose m (Nat.mul_div_le (n / 3) M0)))).trans pbChoose
    push_cast at h1;exact h1.trans (h3c _ (Nat.le_trans hn (Nat.le_add_right n _)))
   rw [hR,mul_pow,pow_add,pow_mul] at hc
   have:(0:ℝ)<((4:ℝ) ^ (11:Nat)) ^ m:=by positivity
   have hM:(patchBFreeCount n:ℝ)*2 ^ m<=4 ^ n:=by nlinarith
   have hlt:n<D*(m+1):=by rw [show m=n / D by simp only [m,D,Nat.div_div_eq_div_mul]];have:=Nat.div_add_mod n D;have:=Nat.mod_lt n hDN;linarith
   have he:(n:ℝ) / D - 1<=m:=by rw [sub_le_iff_le_add];exact (div_le_iff₀ hD).mpr (by have:(n:ℝ)<=D*((m:ℝ)+1):=(by exact_mod_cast hlt.le);linarith)
   have h2:(2:ℝ) ^ ((n:ℝ) / D - 1)<=2 ^ m:=by rw [<- Real.rpow_natCast (2:ℝ) m];exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he
   calc (patchBFreeCount n:ℝ)<=4 ^ n / 2 ^ m:=(le_div_iff₀ (by positivity)).mpr hM
    _<=4 ^ n / (2:ℝ) ^ ((n:ℝ) / D - 1):=div_le_div_of_nonneg_left (by positivity) (by positivity) h2
    _=2*r ^ n:=by dsimp [r];rw [mul_pow,<- Real.rpow_natCast ((1 / 2:ℝ) ^ (1 / (D:ℝ))) n,<- Real.rpow_mul (by norm_num:(0:ℝ)<=1 / 2),one_div_mul_eq_div,one_div,Real.inv_rpow (by norm_num:(0:ℝ)<=2),Real.rpow_sub (by norm_num:(0:ℝ)<2),Real.rpow_one];field_simp
theorem patchBFreeCount_exp_bound
    (h3c : ∀ k : ℕ, 4 ≤ k → (threeConnCount k : ℝ) ≤ (4 : ℝ) ^ k) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 4 ∧
      ∀ n : ℕ, 4 ≤ n → (patchBFreeCount n : ℝ) ≤ C * ρ ^ n :=
  expAux (2 * 4 ^ 11) (by norm_num) (by norm_num) h3c
end OMA.A002839.Patch

namespace OMA.A002839.Rect

open OMA.S_oeis_a002839 OMA.A002839.Core
open scoped BigOperators

/-! ### Section 1: Unit grid cell partition of a `SquaredRect n` -/

private def cellSet (q : ℕ × ℕ × ℕ) : Finset (ℕ × ℕ) :=
  Finset.Ico q.1 (q.1 + q.2.2) ×ˢ Finset.Ico q.2.1 (q.2.1 + q.2.2)

private lemma mem_cellSet {q : ℕ × ℕ × ℕ} {c : ℕ × ℕ} :
    c ∈ cellSet q ↔ q.1 ≤ c.1 ∧ c.1 < q.1 + q.2.2 ∧ q.2.1 ≤ c.2 ∧ c.2 < q.2.1 + q.2.2 := by
  simp [cellSet, Finset.mem_product, Finset.mem_Ico, and_assoc]

private lemma card_cellSet (q : ℕ × ℕ × ℕ) : (cellSet q).card = q.2.2 ^ 2 := by
  simp [cellSet, Nat.card_Ico, sq]

private lemma cellSet_subset_rect {n : ℕ} (R : SquaredRect n) {q : ℕ × ℕ × ℕ}
    (hq : q ∈ R.squares) :
    cellSet q ⊆ Finset.Ico 0 R.W ×ˢ Finset.Ico 0 R.H := by
  intro c hc
  rw [mem_cellSet] at hc
  have hb := R.hBound q hq
  simp only [Finset.mem_product, Finset.mem_Ico, zero_le, true_and]
  omega

private lemma cellSet_disjoint {n : ℕ} (R : SquaredRect n) {p q : ℕ × ℕ × ℕ}
    (hp : p ∈ R.squares) (hq : q ∈ R.squares) (hne : p ≠ q) :
    Disjoint (cellSet p) (cellSet q) := by
  rw [Finset.disjoint_left]
  intro c hcp hcq
  rw [mem_cellSet] at hcp hcq
  rcases R.hDisj p hp q hq hne with h | h | h | h <;> omega

private lemma biUnion_cellSet {n : ℕ} (R : SquaredRect n) :
    R.squares.biUnion cellSet = Finset.Ico 0 R.W ×ˢ Finset.Ico 0 R.H := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · rw [Finset.biUnion_subset]
    intro q hq
    exact cellSet_subset_rect R hq
  · rw [Finset.card_biUnion (fun p hp q hq hne => cellSet_disjoint R hp hq hne)]
    simp only [card_cellSet, R.hArea, Finset.card_product, Nat.card_Ico, tsub_zero, le_refl]

private lemma exists_unique_square_of_cell {n : ℕ} (R : SquaredRect n) {i j : ℕ}
    (hi : i < R.W) (hj : j < R.H) :
    ∃! q : ℕ × ℕ × ℕ, q ∈ R.squares ∧ (i, j) ∈ cellSet q := by
  have hmem : (i, j) ∈ R.squares.biUnion cellSet := by
    rw [biUnion_cellSet]
    simp [Finset.mem_product, hi, hj]
  rw [Finset.mem_biUnion] at hmem
  obtain ⟨q, hq, hcq⟩ := hmem
  refine ⟨q, ⟨hq, hcq⟩, ?_⟩
  rintro p ⟨hp, hcp⟩
  by_contra hne
  exact Finset.disjoint_left.mp (cellSet_disjoint R hp hq hne) hcp hcq

private noncomputable def sqOfCell {n : ℕ} (R : SquaredRect n) (i j : ℕ) : ℕ × ℕ × ℕ :=
  if h : i < R.W ∧ j < R.H then
    (exists_unique_square_of_cell R h.1 h.2).choose
  else (0, 0, 0)

private lemma sqOfCell_mem {n : ℕ} (R : SquaredRect n) {i j : ℕ}
    (hi : i < R.W) (hj : j < R.H) :
    sqOfCell R i j ∈ R.squares := by
  unfold sqOfCell
  rw [dif_pos ⟨hi, hj⟩]
  exact (exists_unique_square_of_cell R hi hj).choose_spec.1.1

private lemma mem_cellSet_sqOfCell {n : ℕ} (R : SquaredRect n) {i j : ℕ}
    (hi : i < R.W) (hj : j < R.H) :
    (i, j) ∈ cellSet (sqOfCell R i j) := by
  unfold sqOfCell
  rw [dif_pos ⟨hi, hj⟩]
  exact (exists_unique_square_of_cell R hi hj).choose_spec.1.2

private lemma sqOfCell_eq_of_mem {n : ℕ} (R : SquaredRect n) {q : ℕ × ℕ × ℕ}
    (hq : q ∈ R.squares) {i j : ℕ} (hc : (i, j) ∈ cellSet q) :
    sqOfCell R i j = q := by
  have hrect := cellSet_subset_rect R hq hc
  simp only [Finset.mem_product, Finset.mem_Ico, zero_le, true_and] at hrect
  unfold sqOfCell
  rw [dif_pos hrect]
  exact ((exists_unique_square_of_cell R hrect.1 hrect.2).choose_spec.2 q ⟨hq, hc⟩).symm

/-! ### Section 2: Maximal horizontal segments and discrete harmonicity -/

private def IsHorizBdry {n : ℕ} (R : SquaredRect n) (y i : ℕ) : Prop :=
  i < R.W ∧ (y = 0 ∨ y = R.H ∨ (0 < y ∧ y < R.H ∧ sqOfCell R i (y - 1) ≠ sqOfCell R i y))

private lemma isHorizBdry_bot {n : ℕ} (R : SquaredRect n) {q : ℕ × ℕ × ℕ}
    (hq : q ∈ R.squares) {i : ℕ} (hi1 : q.1 ≤ i) (hi2 : i < q.1 + q.2.2) :
    IsHorizBdry R q.2.1 i := by
  have hb := R.hBound q hq
  have hp := R.hPos q hq
  refine ⟨by omega, ?_⟩
  by_cases hy : q.2.1 = 0
  · exact Or.inl hy
  · refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
    intro heq
    have h1 : sqOfCell R i q.2.1 = q :=
      sqOfCell_eq_of_mem R hq (mem_cellSet.mpr ⟨hi1, hi2, le_rfl, by omega⟩)
    rw [h1] at heq
    have hc := mem_cellSet_sqOfCell R (i := i) (j := q.2.1 - 1) (by omega) (by omega)
    rw [heq, mem_cellSet] at hc
    omega

private lemma isHorizBdry_top {n : ℕ} (R : SquaredRect n) {q : ℕ × ℕ × ℕ}
    (hq : q ∈ R.squares) {i : ℕ} (hi1 : q.1 ≤ i) (hi2 : i < q.1 + q.2.2) :
    IsHorizBdry R (q.2.1 + q.2.2) i := by
  have hb := R.hBound q hq
  have hp := R.hPos q hq
  refine ⟨by omega, ?_⟩
  by_cases hy : q.2.1 + q.2.2 = R.H
  · exact Or.inr (Or.inl hy)
  · refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
    intro heq
    have h1 : sqOfCell R i (q.2.1 + q.2.2 - 1) = q :=
      sqOfCell_eq_of_mem R hq (mem_cellSet.mpr ⟨hi1, hi2, by omega, by omega⟩)
    rw [h1] at heq
    have hc := mem_cellSet_sqOfCell R (i := i) (j := q.2.1 + q.2.2) (by omega) (by omega)
    rw [← heq, mem_cellSet] at hc
    omega

private structure HSeg {n : ℕ} (R : SquaredRect n) where
  y : ℕ
  a : ℕ
  b : ℕ
  hy : y ≤ R.H
  hab : a < b
  hbW : b ≤ R.W
  hbdry : ∀ i, a ≤ i → i < b → IsHorizBdry R y i
  hleft : a = 0 ∨ ¬ IsHorizBdry R y (a - 1)
  hright : b = R.W ∨ ¬ IsHorizBdry R y b

private lemma HSeg.ext_iff {n : ℕ} {R : SquaredRect n} {I J : HSeg R} :
    I = J ↔ I.y = J.y ∧ I.a = J.a ∧ I.b = J.b := by
  cases I; cases J; simp

private lemma hseg_eq_of_mem {n : ℕ} {R : SquaredRect n} {I J : HSeg R}
    (hy : I.y = J.y) {i : ℕ} (hI : I.a ≤ i ∧ i < I.b) (hJ : J.a ≤ i ∧ i < J.b) :
    I = J := by
  rw [HSeg.ext_iff]
  refine ⟨hy, ?_, ?_⟩
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases J.hleft with h0 | hnot
      · omega
      · exact hnot (hy ▸ I.hbdry (J.a - 1) (by omega) (by omega))
    · rcases I.hleft with h0 | hnot
      · omega
      · exact hnot (hy.symm ▸ J.hbdry (I.a - 1) (by omega) (by omega))
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases I.hright with hW | hnot
      · have := J.hbW; omega
      · exact hnot (hy.symm ▸ J.hbdry I.b (by omega) (by omega))
    · rcases J.hright with hW | hnot
      · have := I.hbW; omega
      · exact hnot (hy ▸ I.hbdry J.b (by omega) (by omega))

private lemma hseg_finite {n : ℕ} (R : SquaredRect n) : Finite (HSeg R) := by
  let f : HSeg R → Fin (R.H + 1) × Fin (R.W + 1) × Fin (R.W + 1) :=
    fun I => (⟨I.y, by have := I.hy; omega⟩, ⟨I.a, by have := I.hab; have := I.hbW; omega⟩, ⟨I.b, by have := I.hbW; omega⟩)
  refine Finite.of_injective f ?_
  intro I J h
  rw [HSeg.ext_iff]
  have h1 := congr_arg (fun t => t.1.val) h
  have h2 := congr_arg (fun t => t.2.1.val) h
  have h3 := congr_arg (fun t => t.2.2.val) h
  exact ⟨h1, h2, h3⟩

private lemma exists_hseg_of_bdry {n : ℕ} (R : SquaredRect n) {y i : ℕ}
    (hy : y ≤ R.H) (h : IsHorizBdry R y i) :
    ∃ I : HSeg R, I.y = y ∧ I.a ≤ i ∧ i < I.b := by
  classical
  -- Find minimal a ≤ i with ∀ k ∈ [a, i], IsHorizBdry R y k
  have hA_ne : ({a ∈ Finset.range (i + 1) | ∀ k, a ≤ k → k ≤ i → IsHorizBdry R y k}).Nonempty := by
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun k h1 h2 => ?_⟩⟩
    have : k = i := by omega
    subst this; exact h
  let a := ({a ∈ Finset.range (i + 1) | ∀ k, a ≤ k → k ≤ i → IsHorizBdry R y k}).min' hA_ne
  have ha_mem := Finset.mem_filter.mp (Finset.min'_mem _ hA_ne)
  have ha_le : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha_mem.1)
  have ha_bdry : ∀ k, a ≤ k → k ≤ i → IsHorizBdry R y k := ha_mem.2
  have ha_left : a = 0 ∨ ¬ IsHorizBdry R y (a - 1) := by
    by_cases h0 : a = 0
    · exact Or.inl h0
    · refine Or.inr fun hprev => ?_
      have hmem' : a - 1 ∈ ({a ∈ Finset.range (i + 1) | ∀ k, a ≤ k → k ≤ i → IsHorizBdry R y k}) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun k hk1 hk2 => ?_⟩
        by_cases hk : k = a - 1
        · subst hk; exact hprev
        · exact ha_bdry k (by omega) hk2
      have hle := Finset.min'_le _ _ hmem'
      omega
  -- Find maximal b ≤ R.W with i < b and ∀ k ∈ [i, b), IsHorizBdry R y k
  have hB_ne : ({b ∈ Finset.range (R.W + 1) | i < b ∧ ∀ k, i ≤ k → k < b → IsHorizBdry R y k}).Nonempty := by
    refine ⟨i + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := h.1; omega), by omega, fun k h1 h2 => ?_⟩⟩
    have : k = i := by omega
    subst this; exact h
  let b := ({b ∈ Finset.range (R.W + 1) | i < b ∧ ∀ k, i ≤ k → k < b → IsHorizBdry R y k}).max' hB_ne
  have hb_mem := Finset.mem_filter.mp (Finset.max'_mem _ hB_ne)
  have hb_leW : b ≤ R.W := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb_mem.1)
  have hb_gt : i < b := hb_mem.2.1
  have hb_bdry : ∀ k, i ≤ k → k < b → IsHorizBdry R y k := hb_mem.2.2
  have hb_right : b = R.W ∨ ¬ IsHorizBdry R y b := by
    by_cases hW : b = R.W
    · exact Or.inl hW
    · refine Or.inr fun hnext => ?_
      have hmem' : b + 1 ∈ ({b ∈ Finset.range (R.W + 1) | i < b ∧ ∀ k, i ≤ k → k < b → IsHorizBdry R y k}) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, fun k hk1 hk2 => ?_⟩
        by_cases hk : k = b
        · subst hk; exact hnext
        · exact hb_bdry k hk1 (by omega)
      have hle := Finset.le_max' _ _ hmem'
      omega
  refine ⟨⟨y, a, b, hy, by omega, hb_leW, fun k hk1 hk2 => ?_, ha_left, hb_right⟩, rfl, ha_le, hb_gt⟩
  by_cases hki : k ≤ i
  · exact ha_bdry k hk1 hki
  · exact hb_bdry k (by omega) hk2

private def vBot {n : ℕ} (R : SquaredRect n) : HSeg R where
  y := 0
  a := 0
  b := R.W
  hy := Nat.zero_le _
  hab := R.hW
  hbW := le_rfl
  hbdry := fun _ _ hi => ⟨hi, Or.inl rfl⟩
  hleft := Or.inl rfl
  hright := Or.inl rfl

private def vTop {n : ℕ} (R : SquaredRect n) : HSeg R where
  y := R.H
  a := 0
  b := R.W
  hy := le_rfl
  hab := R.hW
  hbW := le_rfl
  hbdry := fun _ _ hi => ⟨hi, Or.inr (Or.inl rfl)⟩
  hleft := Or.inl rfl
  hright := Or.inl rfl

private lemma vBot_ne_vTop {n : ℕ} (R : SquaredRect n) : vBot R ≠ vTop R := by
  intro h
  have hy : (vBot R).y = (vTop R).y := congr_arg HSeg.y h
  change (0 : ℕ) = R.H at hy
  have := R.hH
  omega

private lemma hseg_eq_vBot_of_y_zero {n : ℕ} {R : SquaredRect n} {I : HSeg R} (hy : I.y = 0) :
    I = vBot R :=
  hseg_eq_of_mem hy ⟨le_rfl, I.hab⟩ ⟨Nat.zero_le _, by change I.a < R.W; have := I.hab; have := I.hbW; omega⟩

private lemma hseg_eq_vTop_of_y_H {n : ℕ} {R : SquaredRect n} {I : HSeg R} (hy : I.y = R.H) :
    I = vTop R :=
  hseg_eq_of_mem hy ⟨le_rfl, I.hab⟩ ⟨Nat.zero_le _, by change I.a < R.W; have := I.hab; have := I.hbW; omega⟩

private noncomputable def hsegOf {n : ℕ} (R : SquaredRect n) (y i : ℕ)
    (hy : y ≤ R.H) (h : IsHorizBdry R y i) : HSeg R :=
  (exists_hseg_of_bdry R hy h).choose

private lemma hsegOf_spec {n : ℕ} (R : SquaredRect n) {y i : ℕ}
    (hy : y ≤ R.H) (h : IsHorizBdry R y i) :
    (hsegOf R y i hy h).y = y ∧ (hsegOf R y i hy h).a ≤ i ∧ i < (hsegOf R y i hy h).b :=
  (exists_hseg_of_bdry R hy h).choose_spec

private noncomputable def botSeg {n : ℕ} (R : SquaredRect n) (q : ℕ × ℕ × ℕ) : HSeg R :=
  if hq : q ∈ R.squares then
    hsegOf R q.2.1 q.1 (by have := R.hBound q hq; have := R.hPos q hq; omega)
      (isHorizBdry_bot R hq le_rfl (by have := R.hPos q hq; omega))
  else vBot R

private noncomputable def topSeg {n : ℕ} (R : SquaredRect n) (q : ℕ × ℕ × ℕ) : HSeg R :=
  if hq : q ∈ R.squares then
    hsegOf R (q.2.1 + q.2.2) q.1 (by have := R.hBound q hq; omega)
      (isHorizBdry_top R hq le_rfl (by have := R.hPos q hq; omega))
  else vTop R

private lemma botSeg_spec {n : ℕ} (R : SquaredRect n) {q : ℕ × ℕ × ℕ} (hq : q ∈ R.squares) :
    (botSeg R q).y = q.2.1 ∧ (botSeg R q).a ≤ q.1 ∧ q.1 + q.2.2 ≤ (botSeg R q).b := by
  unfold botSeg
  rw [dif_pos hq]
  have hI := hsegOf_spec R (y := q.2.1) (i := q.1)
    (by have := R.hBound q hq; have := R.hPos q hq; omega)
    (isHorizBdry_bot R hq le_rfl (by have := R.hPos q hq; omega))
  set I := hsegOf R q.2.1 q.1
    (by have := R.hBound q hq; have := R.hPos q hq; omega)
    (isHorizBdry_bot R hq le_rfl (by have := R.hPos q hq; omega))
  refine ⟨hI.1, hI.2.1, ?_⟩
  by_contra hlt
  push Not at hlt
  have h1 : I.b < q.1 + q.2.2 := hlt
  have hbd : IsHorizBdry R q.2.1 I.b := isHorizBdry_bot R hq (by omega) h1
  rcases I.hright with hW | hnot
  · have := R.hBound q hq; omega
  · exact hnot (hI.1.symm ▸ hbd)

private lemma topSeg_spec {n : ℕ} (R : SquaredRect n) {q : ℕ × ℕ × ℕ} (hq : q ∈ R.squares) :
    (topSeg R q).y = q.2.1 + q.2.2 ∧ (topSeg R q).a ≤ q.1 ∧ q.1 + q.2.2 ≤ (topSeg R q).b := by
  unfold topSeg
  rw [dif_pos hq]
  have hI := hsegOf_spec R (y := q.2.1 + q.2.2) (i := q.1)
    (by have := R.hBound q hq; omega)
    (isHorizBdry_top R hq le_rfl (by have := R.hPos q hq; omega))
  set I := hsegOf R (q.2.1 + q.2.2) q.1
    (by have := R.hBound q hq; omega)
    (isHorizBdry_top R hq le_rfl (by have := R.hPos q hq; omega))
  refine ⟨hI.1, hI.2.1, ?_⟩
  by_contra hlt
  push Not at hlt
  have h1 : I.b < q.1 + q.2.2 := hlt
  have hbd : IsHorizBdry R (q.2.1 + q.2.2) I.b := isHorizBdry_top R hq (by omega) h1
  rcases I.hright with hW | hnot
  · have := R.hBound q hq; omega
  · exact hnot (hI.1.symm ▸ hbd)

private lemma botSeg_ne_topSeg {n : ℕ} (R : SquaredRect n) {q : ℕ × ℕ × ℕ} (hq : q ∈ R.squares) :
    botSeg R q ≠ topSeg R q := by
  intro h
  have hy := congr_arg HSeg.y h
  rw [(botSeg_spec R hq).1, (topSeg_spec R hq).1] at hy
  have := R.hPos q hq
  omega

private noncomputable def aboveSqs {n : ℕ} (R : SquaredRect n) (I : HSeg R) : Finset (ℕ × ℕ × ℕ) := by
  classical
  exact R.squares.filter (fun q => botSeg R q = I)

private noncomputable def belowSqs {n : ℕ} (R : SquaredRect n) (I : HSeg R) : Finset (ℕ × ℕ × ℕ) := by
  classical
  exact R.squares.filter (fun q => topSeg R q = I)

private lemma mem_aboveSqs {n : ℕ} {R : SquaredRect n} {I : HSeg R} {q : ℕ × ℕ × ℕ} :
    q ∈ aboveSqs R I ↔ q ∈ R.squares ∧ botSeg R q = I := by
  classical
  simp [aboveSqs]

private lemma mem_belowSqs {n : ℕ} {R : SquaredRect n} {I : HSeg R} {q : ℕ × ℕ × ℕ} :
    q ∈ belowSqs R I ↔ q ∈ R.squares ∧ topSeg R q = I := by
  classical
  simp [belowSqs]

private lemma sum_above_eq_len {n : ℕ} (R : SquaredRect n) (I : HSeg R) (hI : I ≠ vTop R) :
    ∑ q ∈ aboveSqs R I, q.2.2 = I.b - I.a := by
  classical
  have hyH : I.y < R.H := by
    have := I.hy
    by_contra hge
    exact hI (hseg_eq_vTop_of_y_H (by omega))
  have hdisj : Set.PairwiseDisjoint (aboveSqs R I : Set (ℕ × ℕ × ℕ)) (fun q => Finset.Ico q.1 (q.1 + q.2.2)) := by
    intro p hp q hq hne
    rw [Finset.mem_coe, mem_aboveSqs] at hp hq
    rw [Function.onFun, Finset.disjoint_left]
    intro i hip hiq
    rw [Finset.mem_Ico] at hip hiq
    have hpy : p.2.1 = I.y := by rw [← (botSeg_spec R hp.1).1, hp.2]
    have hqy : q.2.1 = I.y := by rw [← (botSeg_spec R hq.1).1, hq.2]
    have hp_pos := R.hPos p hp.1
    have hq_pos := R.hPos q hq.1
    have hcp : (i, I.y) ∈ cellSet p := mem_cellSet.mpr ⟨hip.1, hip.2, by omega, by omega⟩
    have hcq : (i, I.y) ∈ cellSet q := mem_cellSet.mpr ⟨hiq.1, hiq.2, by omega, by omega⟩
    exact Finset.disjoint_left.mp (cellSet_disjoint R hp.1 hq.1 hne) hcp hcq
  have hunion : (aboveSqs R I).biUnion (fun q => Finset.Ico q.1 (q.1 + q.2.2)) = Finset.Ico I.a I.b := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_Ico, mem_aboveSqs]
    constructor
    · rintro ⟨q, ⟨hq, hbot⟩, hi1, hi2⟩
      have hs := botSeg_spec R hq
      rw [hbot] at hs
      omega
    · rintro ⟨hi1, hi2⟩
      have hiW : i < R.W := lt_of_lt_of_le hi2 I.hbW
      set q := sqOfCell R i I.y with hq_def
      have hq : q ∈ R.squares := sqOfCell_mem R hiW hyH
      have hcq := mem_cellSet.mp (mem_cellSet_sqOfCell R hiW hyH)
      rw [← hq_def] at hcq
      have hqy : q.2.1 = I.y := by
        have hbd := I.hbdry i hi1 hi2
        rcases hbd.2 with hy0 | hyH' | ⟨hy0, _, hne⟩
        · omega
        · omega
        · by_contra hne_y
          have hcm : (i, I.y - 1) ∈ cellSet q := mem_cellSet.mpr ⟨hcq.1, hcq.2.1, by omega, by omega⟩
          have heq := sqOfCell_eq_of_mem R hq hcm
          rw [hq_def] at heq
          exact hne heq
      have hbot : botSeg R q = I := by
        have hs := botSeg_spec R hq
        exact hseg_eq_of_mem (by rw [hs.1, hqy]) ⟨by omega, by omega⟩ ⟨hi1, hi2⟩
      exact ⟨q, ⟨hq, hbot⟩, hcq.1, hcq.2.1⟩
  have hcard := congr_arg Finset.card hunion
  rw [Finset.card_biUnion hdisj, Nat.card_Ico] at hcard
  simpa [Nat.card_Ico] using hcard

private lemma sum_below_eq_len {n : ℕ} (R : SquaredRect n) (I : HSeg R) (hI : I ≠ vBot R) :
    ∑ q ∈ belowSqs R I, q.2.2 = I.b - I.a := by
  classical
  have hy0 : 0 < I.y := by
    by_contra hle
    exact hI (hseg_eq_vBot_of_y_zero (by omega))
  have hdisj : Set.PairwiseDisjoint (belowSqs R I : Set (ℕ × ℕ × ℕ)) (fun q => Finset.Ico q.1 (q.1 + q.2.2)) := by
    intro p hp q hq hne
    rw [Finset.mem_coe, mem_belowSqs] at hp hq
    rw [Function.onFun, Finset.disjoint_left]
    intro i hip hiq
    rw [Finset.mem_Ico] at hip hiq
    have hpy : p.2.1 + p.2.2 = I.y := by rw [← (topSeg_spec R hp.1).1, hp.2]
    have hqy : q.2.1 + q.2.2 = I.y := by rw [← (topSeg_spec R hq.1).1, hq.2]
    have hp_pos := R.hPos p hp.1
    have hq_pos := R.hPos q hq.1
    have hcp : (i, I.y - 1) ∈ cellSet p := mem_cellSet.mpr ⟨hip.1, hip.2, by omega, by omega⟩
    have hcq : (i, I.y - 1) ∈ cellSet q := mem_cellSet.mpr ⟨hiq.1, hiq.2, by omega, by omega⟩
    exact Finset.disjoint_left.mp (cellSet_disjoint R hp.1 hq.1 hne) hcp hcq
  have hunion : (belowSqs R I).biUnion (fun q => Finset.Ico q.1 (q.1 + q.2.2)) = Finset.Ico I.a I.b := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_Ico, mem_belowSqs]
    constructor
    · rintro ⟨q, ⟨hq, htop⟩, hi1, hi2⟩
      have hs := topSeg_spec R hq
      rw [htop] at hs
      omega
    · rintro ⟨hi1, hi2⟩
      have hiW : i < R.W := lt_of_lt_of_le hi2 I.hbW
      have hyH : I.y - 1 < R.H := by have := I.hy; omega
      set q := sqOfCell R i (I.y - 1) with hq_def
      have hq : q ∈ R.squares := sqOfCell_mem R hiW hyH
      have hcq := mem_cellSet.mp (mem_cellSet_sqOfCell R hiW hyH)
      rw [← hq_def] at hcq
      have hqy : q.2.1 + q.2.2 = I.y := by
        have hbd := I.hbdry i hi1 hi2
        rcases hbd.2 with hy0' | hyH' | ⟨_, _, hne⟩
        · omega
        · have := R.hBound q hq; omega
        · by_contra hne_y
          have hcm : (i, I.y) ∈ cellSet q := mem_cellSet.mpr ⟨hcq.1, hcq.2.1, by omega, by omega⟩
          have heq := sqOfCell_eq_of_mem R hq hcm
          rw [hq_def] at heq
          exact hne heq.symm
      have htop : topSeg R q = I := by
        have hs := topSeg_spec R hq
        exact hseg_eq_of_mem (by rw [hs.1, hqy]) ⟨by omega, by omega⟩ ⟨hi1, hi2⟩
      exact ⟨q, ⟨hq, htop⟩, hcq.1, hcq.2.1⟩
  have hcard := congr_arg Finset.card hunion
  rw [Finset.card_biUnion hdisj, Nat.card_Ico] at hcard
  simpa [Nat.card_Ico] using hcard

private lemma harmonic_hSeg {n : ℕ} (R : SquaredRect n) (I : HSeg R)
    (hbot : I ≠ vBot R) (htop : I ≠ vTop R) :
    ∑ q ∈ aboveSqs R I, ((topSeg R q).y - (I.y : ℝ)) +
    ∑ q ∈ belowSqs R I, ((botSeg R q).y - (I.y : ℝ)) = 0 := by
  have hab : ∑ q ∈ aboveSqs R I, ((topSeg R q).y - (I.y : ℝ)) =
      ((I.b - I.a : ℕ) : ℝ) := by
    rw [← sum_above_eq_len R I htop, Nat.cast_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [mem_aboveSqs] at hq
    have h1 := (botSeg_spec R hq.1).1
    have h2 := (topSeg_spec R hq.1).1
    rw [hq.2] at h1
    rw [h2, ← h1]
    push_cast; ring
  have hbl : ∑ q ∈ belowSqs R I, ((botSeg R q).y - (I.y : ℝ)) =
      -((I.b - I.a : ℕ) : ℝ) := by
    rw [← sum_below_eq_len R I hbot, Nat.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [mem_belowSqs] at hq
    have h1 := (botSeg_spec R hq.1).1
    have h2 := (topSeg_spec R hq.1).1
    rw [hq.2] at h2
    rw [h1, h2]
    push_cast; ring
  rw [hab, hbl, add_neg_cancel]

/-! ### Section 3: Explicit combinatorial map `rectLabeledMap` and Euler's formula -/

private lemma above_sq_at_left {n : ℕ} (R : SquaredRect n) {I : HSeg R} (hI : I ≠ vTop R)
    {i : ℕ} (hi1 : I.a ≤ i) (hi2 : i < I.b) :
    let q := sqOfCell R i I.y
    q ∈ R.squares ∧ botSeg R q = I ∧ q.2.1 = I.y ∧ q.1 ≤ i ∧ i < q.1 + q.2.2 := by
  have hyH : I.y < R.H := by
    have := I.hy; by_contra hge; exact hI (hseg_eq_vTop_of_y_H (by omega))
  have hiW : i < R.W := lt_of_lt_of_le hi2 I.hbW
  set q := sqOfCell R i I.y with hq_def
  have hq : q ∈ R.squares := sqOfCell_mem R hiW hyH
  have hcq := mem_cellSet.mp (mem_cellSet_sqOfCell R hiW hyH)
  rw [← hq_def] at hcq
  have hqy : q.2.1 = I.y := by
    have hbd := I.hbdry i hi1 hi2
    rcases hbd.2 with hy0 | hyH' | ⟨hy0, _, hne⟩
    · omega
    · omega
    · by_contra hne_y
      have hcm : (i, I.y - 1) ∈ cellSet q := mem_cellSet.mpr ⟨hcq.1, hcq.2.1, by omega, by omega⟩
      have heq := sqOfCell_eq_of_mem R hq hcm
      rw [hq_def] at heq
      exact hne heq
  have hbot : botSeg R q = I := by
    have hs := botSeg_spec R hq
    exact hseg_eq_of_mem (by rw [hs.1, hqy]) ⟨by omega, by omega⟩ ⟨hi1, hi2⟩
  exact ⟨hq, hbot, hqy, hcq.1, hcq.2.1⟩

private lemma below_sq_at_left {n : ℕ} (R : SquaredRect n) {I : HSeg R} (hI : I ≠ vBot R)
    {i : ℕ} (hi1 : I.a ≤ i) (hi2 : i < I.b) :
    let q := sqOfCell R i (I.y - 1)
    q ∈ R.squares ∧ topSeg R q = I ∧ q.2.1 + q.2.2 = I.y ∧ q.1 ≤ i ∧ i < q.1 + q.2.2 := by
  have hy0 : 0 < I.y := by
    by_contra hle; exact hI (hseg_eq_vBot_of_y_zero (by omega))
  have hiW : i < R.W := lt_of_lt_of_le hi2 I.hbW
  have hyH : I.y - 1 < R.H := by have := I.hy; omega
  set q := sqOfCell R i (I.y - 1) with hq_def
  have hq : q ∈ R.squares := sqOfCell_mem R hiW hyH
  have hcq := mem_cellSet.mp (mem_cellSet_sqOfCell R hiW hyH)
  rw [← hq_def] at hcq
  have hqy : q.2.1 + q.2.2 = I.y := by
    have hbd := I.hbdry i hi1 hi2
    rcases hbd.2 with hy0' | hyH' | ⟨_, _, hne⟩
    · omega
    · have := R.hBound q hq; omega
    · by_contra hne_y
      have hcm : (i, I.y) ∈ cellSet q := mem_cellSet.mpr ⟨hcq.1, hcq.2.1, by omega, by omega⟩
      have heq := sqOfCell_eq_of_mem R hq hcm
      rw [hq_def] at heq
      exact hne heq.symm
  have htop : topSeg R q = I := by
    have hs := topSeg_spec R hq
    exact hseg_eq_of_mem (by rw [hs.1, hqy]) ⟨by omega, by omega⟩ ⟨hi1, hi2⟩
  exact ⟨hq, htop, hqy, hcq.1, hcq.2.1⟩

private noncomputable def sqEquiv {n : ℕ} (R : SquaredRect n) : Fin n ≃ {q // q ∈ R.squares} :=
  (R.squares.equivFin.trans (finCongr R.hCard)).symm

private noncomputable def sqOf {n : ℕ} (R : SquaredRect n) (k : Fin n) : ℕ × ℕ × ℕ :=
  (sqEquiv R k).1

private lemma sqOf_mem {n : ℕ} (R : SquaredRect n) (k : Fin n) : sqOf R k ∈ R.squares :=
  (sqEquiv R k).2

private noncomputable def idxOfSq {n : ℕ} (R : SquaredRect n) {q : ℕ × ℕ × ℕ}
    (hq : q ∈ R.squares) : Fin n :=
  (sqEquiv R).symm ⟨q, hq⟩

private lemma sqOf_idxOfSq {n : ℕ} (R : SquaredRect n) {q : ℕ × ℕ × ℕ} (hq : q ∈ R.squares) :
    sqOf R (idxOfSq R hq) = q := by
  unfold sqOf idxOfSq
  simp

private lemma idxOfSq_sqOf {n : ℕ} (R : SquaredRect n) (k : Fin n) :
    idxOfSq R (sqOf_mem R k) = k := by
  unfold idxOfSq
  have h : (⟨sqOf R k, sqOf_mem R k⟩ : {q // q ∈ R.squares}) = sqEquiv R k := rfl
  rw [h, Equiv.symm_apply_apply]

private def botDart {n : ℕ} (k : Fin n) : Fin (2 * (n + 1)) :=
  ⟨2 * k.val + 2, by omega⟩

private def topDart {n : ℕ} (k : Fin n) : Fin (2 * (n + 1)) :=
  ⟨2 * k.val + 3, by omega⟩

private def dartAlpha (n : ℕ) : Equiv.Perm (Fin (2 * (n + 1))) where
  toFun d := if h : d.val % 2 = 0 then ⟨d.val + 1, by omega⟩ else ⟨d.val - 1, by omega⟩
  invFun d := if h : d.val % 2 = 0 then ⟨d.val + 1, by omega⟩ else ⟨d.val - 1, by omega⟩
  left_inv d := by
    ext
    by_cases h : d.val % 2 = 0
    · simp only [dif_pos h]; have h1 : ¬ (d.val + 1) % 2 = 0 := by omega
      simp [dif_neg h1]
    · simp only [dif_neg h]; have h1 : (d.val - 1) % 2 = 0 := by omega
      simp only [dif_pos h1]; omega
  right_inv d := by
    ext
    by_cases h : d.val % 2 = 0
    · simp only [dif_pos h]; have h1 : ¬ (d.val + 1) % 2 = 0 := by omega
      simp [dif_neg h1]
    · simp only [dif_neg h]; have h1 : (d.val - 1) % 2 = 0 := by omega
      simp only [dif_pos h1]; omega

private lemma dartAlpha_invol (n : ℕ) (d : Fin (2 * (n + 1))) :
    dartAlpha n (dartAlpha n d) = d :=
  (dartAlpha n).left_inv d

private lemma dartAlpha_fpfree (n : ℕ) (d : Fin (2 * (n + 1))) :
    dartAlpha n d ≠ d := by
  intro h
  have hv := congr_arg Fin.val h
  simp only [dartAlpha, Equiv.coe_fn_mk] at hv
  split_ifs at hv <;> simp only at hv <;> omega

private lemma dartAlpha_zero (n : ℕ) :
    dartAlpha n ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
  ext; simp only [dartAlpha, Equiv.coe_fn_mk]; norm_num; exact Nat.mod_eq_of_lt (by omega)

private lemma dartAlpha_one (n : ℕ) :
    dartAlpha n ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
  ext; simp only [dartAlpha, Equiv.coe_fn_mk]; simp

private lemma dartAlpha_botDart {n : ℕ} (k : Fin n) :
    dartAlpha n (botDart k) = topDart k := by
  ext; simp [dartAlpha, botDart, topDart]

private lemma dartAlpha_topDart {n : ℕ} (k : Fin n) :
    dartAlpha n (topDart k) = botDart k := by
  ext; simp [dartAlpha, botDart, topDart]

private lemma dart_cases {n : ℕ} (d : Fin (2 * (n + 1))) :
    d = ⟨0, by omega⟩ ∨ d = ⟨1, by omega⟩ ∨
    (∃ k : Fin n, d = botDart k) ∨ (∃ k : Fin n, d = topDart k) := by
  by_cases h0 : d.val = 0
  · exact Or.inl (Fin.ext h0)
  · by_cases h1 : d.val = 1
    · exact Or.inr (Or.inl (Fin.ext h1))
    · by_cases hev : d.val % 2 = 0
      · refine Or.inr (Or.inr (Or.inl ⟨⟨(d.val - 2) / 2, by omega⟩, ?_⟩))
        ext; simp only [botDart]; omega
      · refine Or.inr (Or.inr (Or.inr ⟨⟨(d.val - 2) / 2, by omega⟩, ?_⟩))
        ext; simp only [topDart]; omega

private noncomputable def dartSeg {n : ℕ} (R : SquaredRect n) (d : Fin (2 * (n + 1))) : HSeg R :=
  if h0 : d.val = 0 then vBot R
  else if h1 : d.val = 1 then vTop R
  else
    let k : Fin n := ⟨(d.val - 2) / 2, by omega⟩
    if d.val % 2 = 0 then botSeg R (sqOf R k) else topSeg R (sqOf R k)

private lemma dartSeg_zero {n : ℕ} (R : SquaredRect n) : dartSeg R ⟨0, by omega⟩ = vBot R := by
  simp [dartSeg]

private lemma dartSeg_one {n : ℕ} (R : SquaredRect n) : dartSeg R ⟨1, by omega⟩ = vTop R := by
  simp [dartSeg]

private lemma dartSeg_botDart {n : ℕ} (R : SquaredRect n) (k : Fin n) :
    dartSeg R (botDart k) = botSeg R (sqOf R k) := by
  unfold dartSeg botDart
  have h0 : 2 * k.val + 2 ≠ 0 := by omega
  have h1 : 2 * k.val + 2 ≠ 1 := by omega
  have hev : (2 * k.val + 2) % 2 = 0 := by omega
  rw [dif_neg h0, dif_neg h1, if_pos hev]
  congr 2; ext; dsimp only; omega

private lemma dartSeg_topDart {n : ℕ} (R : SquaredRect n) (k : Fin n) :
    dartSeg R (topDart k) = topSeg R (sqOf R k) := by
  unfold dartSeg topDart
  have h0 : 2 * k.val + 3 ≠ 0 := by omega
  have h1 : 2 * k.val + 3 ≠ 1 := by omega
  have hodd : ¬ (2 * k.val + 3) % 2 = 0 := by omega
  rw [dif_neg h0, dif_neg h1, if_neg hodd]
  congr 2; ext; dsimp only; omega

/-- Counterclockwise rotation `σ` around horizontal segments. -/
private noncomputable def sigmaFun {n : ℕ} (R : SquaredRect n) (d : Fin (2 * (n + 1))) :
    Fin (2 * (n + 1)) := by
  classical
  by_cases h0 : d.val = 0
  · have hq := (above_sq_at_left R (vBot_ne_vTop R) (i := R.W - 1) (by change 0 ≤ R.W - 1; omega)
      (by change R.W - 1 < R.W; have := R.hW; omega)).1
    exact botDart (idxOfSq R hq)
  · by_cases h1 : d.val = 1
    · have hq := (below_sq_at_left R (vBot_ne_vTop R).symm (i := 0) (by change 0 ≤ 0; omega)
        (by change 0 < R.W; exact R.hW)).1
      exact topDart (idxOfSq R hq)
    · let k : Fin n := ⟨(d.val - 2) / 2, by omega⟩
      let q := sqOf R k
      have hq : q ∈ R.squares := sqOf_mem R k
      by_cases hev : d.val % 2 = 0
      · set I := botSeg R q with hI_def
        have hs := botSeg_spec R hq
        rw [← hI_def] at hs
        have hI_ntop : I ≠ vTop R := by
          intro h; have hy := congr_arg HSeg.y h
          change I.y = R.H at hy; have := R.hPos q hq; have := R.hBound q hq; omega
        by_cases hleft : I.a < q.1
        · have hq' := (above_sq_at_left R hI_ntop (i := q.1 - 1) (by omega)
            (by have := R.hPos q hq; omega)).1
          exact botDart (idxOfSq R hq')
        · by_cases hbot : I = vBot R
          · exact ⟨0, by omega⟩
          · have hq' := (below_sq_at_left R hbot (i := I.a) le_rfl I.hab).1
            exact topDart (idxOfSq R hq')
      · set I := topSeg R q with hI_def
        have hs := topSeg_spec R hq
        rw [← hI_def] at hs
        have hI_nbot : I ≠ vBot R := by
          intro h; have hy := congr_arg HSeg.y h
          change I.y = 0 at hy; have := R.hPos q hq; omega
        by_cases hright : q.1 + q.2.2 < I.b
        · have hq' := (below_sq_at_left R hI_nbot (i := q.1 + q.2.2) (by omega) hright).1
          exact topDart (idxOfSq R hq')
        · by_cases htop : I = vTop R
          · exact ⟨1, by omega⟩
          · have hq' := (above_sq_at_left R htop (i := I.b - 1) (by have := I.hab; omega)
              (by have := I.hab; omega)).1
            exact botDart (idxOfSq R hq')

private lemma botSeg_ne_vTop {n : ℕ} (R : SquaredRect n) {q : ℕ × ℕ × ℕ} (hq : q ∈ R.squares) :
    botSeg R q ≠ vTop R := by
  intro h
  have hy := congr_arg HSeg.y h
  rw [(botSeg_spec R hq).1] at hy
  change q.2.1 = R.H at hy
  have := R.hPos q hq; have := R.hBound q hq; omega

private lemma topSeg_ne_vBot {n : ℕ} (R : SquaredRect n) {q : ℕ × ℕ × ℕ} (hq : q ∈ R.squares) :
    topSeg R q ≠ vBot R := by
  intro h
  have hy := congr_arg HSeg.y h
  rw [(topSeg_spec R hq).1] at hy
  change q.2.1 + q.2.2 = 0 at hy
  have := R.hPos q hq; omega

private lemma sigmaFun_zero {n : ℕ} (R : SquaredRect n) :
    ∃ k : Fin n, sigmaFun R ⟨0, by omega⟩ = botDart k ∧
      botSeg R (sqOf R k) = vBot R ∧ (sqOf R k).1 + (sqOf R k).2.2 = R.W := by
  classical
  have hspec := above_sq_at_left R (vBot_ne_vTop R) (i := R.W - 1)
    (by change 0 ≤ R.W - 1; omega) (by change R.W - 1 < R.W; have := R.hW; omega)
  refine ⟨idxOfSq R hspec.1, ?_, ?_, ?_⟩
  · unfold sigmaFun; simp
  · rw [sqOf_idxOfSq]; exact hspec.2.1
  · rw [sqOf_idxOfSq]
    have hb := R.hBound _ hspec.1
    omega

private lemma sigmaFun_one {n : ℕ} (R : SquaredRect n) :
    ∃ k : Fin n, sigmaFun R ⟨1, by omega⟩ = topDart k ∧
      topSeg R (sqOf R k) = vTop R ∧ (sqOf R k).1 = 0 := by
  classical
  have hspec := below_sq_at_left R (vBot_ne_vTop R).symm (i := 0)
    (by change 0 ≤ 0; omega) (by change 0 < R.W; exact R.hW)
  refine ⟨idxOfSq R hspec.1, ?_, ?_, ?_⟩
  · unfold sigmaFun; simp
  · rw [sqOf_idxOfSq]; exact hspec.2.1
  · rw [sqOf_idxOfSq]; omega

private lemma sigmaFun_botDart_left {n : ℕ} (R : SquaredRect n) (k : Fin n)
    (hleft : (botSeg R (sqOf R k)).a < (sqOf R k).1) :
    ∃ k' : Fin n, sigmaFun R (botDart k) = botDart k' ∧
      botSeg R (sqOf R k') = botSeg R (sqOf R k) ∧
      (sqOf R k').1 + (sqOf R k').2.2 = (sqOf R k).1 := by
  classical
  set q := sqOf R k
  have hq : q ∈ R.squares := sqOf_mem R k
  set I := botSeg R q with hI_def
  have hs := botSeg_spec R hq; rw [← hI_def] at hs
  have hI_ntop : I ≠ vTop R := botSeg_ne_vTop R hq
  have hspec := above_sq_at_left R hI_ntop (i := q.1 - 1) (by omega)
    (by have := R.hPos q hq; omega)
  refine ⟨idxOfSq R hspec.1, ?_, ?_, ?_⟩
  · unfold sigmaFun
    have h0 : (botDart k).val ≠ 0 := by simp [botDart]
    have h1 : (botDart k).val ≠ 1 := by simp [botDart]
    have hev : (botDart k).val % 2 = 0 := by simp [botDart]
    rw [dif_neg h0, dif_neg h1, dif_pos hev]
    have hk_eq : (⟨((botDart k).val - 2) / 2, by omega⟩ : Fin n) = k := by
      ext; simp only [botDart]; omega
    simp only [hk_eq]
    rw [dif_pos hleft]
  · rw [sqOf_idxOfSq]; exact hspec.2.1
  · rw [sqOf_idxOfSq]
    set q' := sqOfCell R (q.1 - 1) I.y
    have hq' := hspec.1
    have hqy' : q'.2.1 = q.2.1 := by rw [hspec.2.2.1, hs.1]
    have hne : q' ≠ q := by intro h; rw [h] at hspec; omega
    have hdisj := R.hDisj q' hq' q hq hne
    have hp1 := R.hPos q' hq'; have hp2 := R.hPos q hq
    omega

private lemma sigmaFun_botDart_vBot {n : ℕ} (R : SquaredRect n) (k : Fin n)
    (hbot : botSeg R (sqOf R k) = vBot R) (hleft : (sqOf R k).1 = 0) :
    sigmaFun R (botDart k) = ⟨0, by omega⟩ := by
  classical
  unfold sigmaFun
  have h0 : (botDart k).val ≠ 0 := by simp [botDart]
  have h1 : (botDart k).val ≠ 1 := by simp [botDart]
  have hev : (botDart k).val % 2 = 0 := by simp [botDart]
  rw [dif_neg h0, dif_neg h1, dif_pos hev]
  have hk_eq : (⟨((botDart k).val - 2) / 2, by omega⟩ : Fin n) = k := by
    ext; simp only [botDart]; omega
  simp only [hk_eq]
  have hnl : ¬ (botSeg R (sqOf R k)).a < (sqOf R k).1 := by rw [hbot, hleft]; change ¬ (0 : ℕ) < 0; omega
  rw [dif_neg hnl, dif_pos hbot]

private lemma sigmaFun_botDart_turn {n : ℕ} (R : SquaredRect n) (k : Fin n)
    (hnbot : botSeg R (sqOf R k) ≠ vBot R) (hleft : (sqOf R k).1 = (botSeg R (sqOf R k)).a) :
    ∃ k' : Fin n, sigmaFun R (botDart k) = topDart k' ∧
      topSeg R (sqOf R k') = botSeg R (sqOf R k) ∧
      (sqOf R k').1 = (botSeg R (sqOf R k)).a := by
  classical
  set q := sqOf R k
  have hq : q ∈ R.squares := sqOf_mem R k
  set I := botSeg R q with hI_def
  have hspec := below_sq_at_left R hnbot (i := I.a) le_rfl I.hab
  refine ⟨idxOfSq R hspec.1, ?_, ?_, ?_⟩
  · unfold sigmaFun
    have h0 : (botDart k).val ≠ 0 := by simp [botDart]
    have h1 : (botDart k).val ≠ 1 := by simp [botDart]
    have hev : (botDart k).val % 2 = 0 := by simp [botDart]
    rw [dif_neg h0, dif_neg h1, dif_pos hev]
    have hk_eq : (⟨((botDart k).val - 2) / 2, by omega⟩ : Fin n) = k := by
      ext; simp only [botDart]; omega
    simp only [hk_eq]
    have hnl : ¬ I.a < q.1 := by omega
    rw [dif_neg hnl, dif_neg hnbot]
  · rw [sqOf_idxOfSq]; exact hspec.2.1
  · rw [sqOf_idxOfSq]
    have hts := topSeg_spec R hspec.1
    rw [hspec.2.1] at hts
    omega

private lemma sigmaFun_topDart_right {n : ℕ} (R : SquaredRect n) (k : Fin n)
    (hright : (sqOf R k).1 + (sqOf R k).2.2 < (topSeg R (sqOf R k)).b) :
    ∃ k' : Fin n, sigmaFun R (topDart k) = topDart k' ∧
      topSeg R (sqOf R k') = topSeg R (sqOf R k) ∧
      (sqOf R k').1 = (sqOf R k).1 + (sqOf R k).2.2 := by
  classical
  set q := sqOf R k
  have hq : q ∈ R.squares := sqOf_mem R k
  set I := topSeg R q with hI_def
  have hs := topSeg_spec R hq; rw [← hI_def] at hs
  have hI_nbot : I ≠ vBot R := topSeg_ne_vBot R hq
  have hspec := below_sq_at_left R hI_nbot (i := q.1 + q.2.2) (by omega) hright
  refine ⟨idxOfSq R hspec.1, ?_, ?_, ?_⟩
  · unfold sigmaFun
    have h0 : (topDart k).val ≠ 0 := by simp [topDart]
    have h1 : (topDart k).val ≠ 1 := by simp [topDart]
    have hodd : ¬ (topDart k).val % 2 = 0 := by simp [topDart]
    rw [dif_neg h0, dif_neg h1, dif_neg hodd]
    have hk_eq : (⟨((topDart k).val - 2) / 2, by omega⟩ : Fin n) = k := by
      ext; simp only [topDart]; omega
    simp only [hk_eq]
    rw [dif_pos hright]
  · rw [sqOf_idxOfSq]; exact hspec.2.1
  · rw [sqOf_idxOfSq]
    set q' := sqOfCell R (q.1 + q.2.2) (I.y - 1)
    have hq' := hspec.1
    have hqy' : q'.2.1 + q'.2.2 = q.2.1 + q.2.2 := by rw [hspec.2.2.1, hs.1]
    have hne : q' ≠ q := by intro h; rw [h] at hspec; omega
    have hdisj := R.hDisj q' hq' q hq hne
    have hp1 := R.hPos q' hq'; have hp2 := R.hPos q hq
    omega

private lemma sigmaFun_topDart_vTop {n : ℕ} (R : SquaredRect n) (k : Fin n)
    (htop : topSeg R (sqOf R k) = vTop R) (hright : (sqOf R k).1 + (sqOf R k).2.2 = R.W) :
    sigmaFun R (topDart k) = ⟨1, by omega⟩ := by
  classical
  unfold sigmaFun
  have h0 : (topDart k).val ≠ 0 := by simp [topDart]
  have h1 : (topDart k).val ≠ 1 := by simp [topDart]
  have hodd : ¬ (topDart k).val % 2 = 0 := by simp [topDart]
  rw [dif_neg h0, dif_neg h1, dif_neg hodd]
  have hk_eq : (⟨((topDart k).val - 2) / 2, by omega⟩ : Fin n) = k := by
    ext; simp only [topDart]; omega
  simp only [hk_eq]
  have hnr : ¬ (sqOf R k).1 + (sqOf R k).2.2 < (topSeg R (sqOf R k)).b := by
    rw [htop, hright]; change ¬ R.W < R.W; omega
  rw [dif_neg hnr, dif_pos htop]

private lemma sigmaFun_topDart_turn {n : ℕ} (R : SquaredRect n) (k : Fin n)
    (hntop : topSeg R (sqOf R k) ≠ vTop R)
    (hright : (sqOf R k).1 + (sqOf R k).2.2 = (topSeg R (sqOf R k)).b) :
    ∃ k' : Fin n, sigmaFun R (topDart k) = botDart k' ∧
      botSeg R (sqOf R k') = topSeg R (sqOf R k) ∧
      (sqOf R k').1 + (sqOf R k').2.2 = (topSeg R (sqOf R k)).b := by
  classical
  set q := sqOf R k
  have hq : q ∈ R.squares := sqOf_mem R k
  set I := topSeg R q with hI_def
  have hspec := above_sq_at_left R hntop (i := I.b - 1) (by have := I.hab; omega)
    (by have := I.hab; omega)
  refine ⟨idxOfSq R hspec.1, ?_, ?_, ?_⟩
  · unfold sigmaFun
    have h0 : (topDart k).val ≠ 0 := by simp [topDart]
    have h1 : (topDart k).val ≠ 1 := by simp [topDart]
    have hodd : ¬ (topDart k).val % 2 = 0 := by simp [topDart]
    rw [dif_neg h0, dif_neg h1, dif_neg hodd]
    have hk_eq : (⟨((topDart k).val - 2) / 2, by omega⟩ : Fin n) = k := by
      ext; simp only [topDart]; omega
    simp only [hk_eq]
    have hnr : ¬ q.1 + q.2.2 < I.b := by omega
    rw [dif_neg hnr, dif_neg hntop]
  · rw [sqOf_idxOfSq]; exact hspec.2.1
  · rw [sqOf_idxOfSq]
    have hbs := botSeg_spec R hspec.1
    rw [hspec.2.1] at hbs
    omega

private lemma sigmaFun_surjective {n : ℕ} (R : SquaredRect n) :
    Function.Surjective (sigmaFun R) := by
  have h_above_xr : ∀ {k₁ k₂ : Fin n},
      botSeg R (sqOf R k₁) = botSeg R (sqOf R k₂) →
      (sqOf R k₁).1 + (sqOf R k₁).2.2 = (sqOf R k₂).1 + (sqOf R k₂).2.2 → k₁ = k₂ := by
    intro k₁ k₂ hb hx
    have h1 := sqOf_mem R k₁; have h2 := sqOf_mem R k₂
    have hy1 := (botSeg_spec R h1).1; have hy2 := (botSeg_spec R h2).1
    have hp1 := R.hPos _ h1; have hp2 := R.hPos _ h2
    exact (sqEquiv R).injective (Subtype.ext (by
      by_contra hne; rcases R.hDisj _ h1 _ h2 hne with h | h | h | h <;> rw [hb] at hy1 <;> omega))
  have h_below_x : ∀ {k₁ k₂ : Fin n},
      topSeg R (sqOf R k₁) = topSeg R (sqOf R k₂) → (sqOf R k₁).1 = (sqOf R k₂).1 → k₁ = k₂ := by
    intro k₁ k₂ ht hx
    have h1 := sqOf_mem R k₁; have h2 := sqOf_mem R k₂
    have hy1 := (topSeg_spec R h1).1; have hy2 := (topSeg_spec R h2).1
    have hp1 := R.hPos _ h1; have hp2 := R.hPos _ h2
    exact (sqEquiv R).injective (Subtype.ext (by
      by_contra hne; rcases R.hDisj _ h1 _ h2 hne with h | h | h | h <;> rw [ht] at hy1 <;> omega))
  intro y
  rcases dart_cases y with rfl | rfl | ⟨k', rfl⟩ | ⟨k', rfl⟩
  · have h := above_sq_at_left R (vBot_ne_vTop R) (i := 0) le_rfl R.hW
    let k := idxOfSq R h.1
    refine ⟨botDart k, sigmaFun_botDart_vBot R k (by rw [sqOf_idxOfSq]; exact h.2.1) ?_⟩
    rw [sqOf_idxOfSq]; have := h.2.2.2.1; omega
  · have h := below_sq_at_left R (vBot_ne_vTop R).symm (i := R.W - 1)
      (by change 0 ≤ R.W - 1; omega) (by change R.W - 1 < R.W; have := R.hW; omega)
    let k := idxOfSq R h.1
    refine ⟨topDart k, sigmaFun_topDart_vTop R k (by rw [sqOf_idxOfSq]; exact h.2.1) ?_⟩
    rw [sqOf_idxOfSq]; have := R.hBound _ h.1; have := h.2.2.2.2; omega
  · set I := botSeg R (sqOf R k') with hI_def
    have hs := botSeg_spec R (sqOf_mem R k'); rw [← hI_def] at hs
    have hp' := R.hPos _ (sqOf_mem R k')
    by_cases hr : (sqOf R k').1 + (sqOf R k').2.2 < I.b
    · have h := above_sq_at_left R (hI_def ▸ botSeg_ne_vTop R (sqOf_mem R k'))
        (i := (sqOf R k').1 + (sqOf R k').2.2) (by omega) hr
      let k := idxOfSq R h.1
      have hkb : botSeg R (sqOf R k) = I := by rw [sqOf_idxOfSq]; exact h.2.1
      have hkx : (sqOf R k).1 = (sqOf R k').1 + (sqOf R k').2.2 := by
        have hne : sqOf R k ≠ sqOf R k' := fun heq => by
          have := h.2.2.2.2; rw [sqOf_idxOfSq] at heq; rw [heq] at this; omega
        have hy1 := (botSeg_spec R h.1).1; rw [h.2.1] at hy1
        have hp := R.hPos _ h.1; have h1 := h.2.2.2.1; have h2 := h.2.2.2.2
        rcases R.hDisj _ h.1 _ (sqOf_mem R k') (by rwa [sqOf_idxOfSq] at hne) with h0 | h0 | h0 | h0 <;>
          rw [sqOf_idxOfSq] <;> omega
      obtain ⟨k'', hk'', hb'', hxr''⟩ := sigmaFun_botDart_left R k (by rw [hkb, hkx]; omega)
      exact ⟨botDart k, by rw [hk'', h_above_xr (hb''.trans (hkb.trans hI_def)) (by omega)]⟩
    · have hxr : (sqOf R k').1 + (sqOf R k').2.2 = I.b := by omega
      by_cases hbot : I = vBot R
      · obtain ⟨k'', hk'', hb'', hxr''⟩ := sigmaFun_zero R
        have hW : (sqOf R k').1 + (sqOf R k').2.2 = R.W := by rw [hxr, hbot]; rfl
        exact ⟨⟨0, by omega⟩, by rw [hk'', h_above_xr (hb''.trans (hbot.symm.trans hI_def)) (by omega)]⟩
      · have h := below_sq_at_left R hbot (i := I.b - 1) (by have := I.hab; omega) (by have := I.hab; omega)
        let k := idxOfSq R h.1
        have hkt : topSeg R (sqOf R k) = I := by rw [sqOf_idxOfSq]; exact h.2.1
        have hts := topSeg_spec R h.1; rw [h.2.1] at hts
        have hkxr : (sqOf R k).1 + (sqOf R k).2.2 = (topSeg R (sqOf R k)).b := by
          rw [hkt, sqOf_idxOfSq]; have := h.2.2.2.2; omega
        obtain ⟨k'', hk'', hb'', hxr''⟩ := sigmaFun_topDart_turn R k
          (by rw [hkt, hI_def]; exact botSeg_ne_vTop R (sqOf_mem R k')) hkxr
        exact ⟨topDart k, by rw [hk'', h_above_xr (hb''.trans (hkt.trans hI_def)) (by rw [hkt] at hxr''; omega)]⟩
  · set I := topSeg R (sqOf R k') with hI_def
    have hs := topSeg_spec R (sqOf_mem R k'); rw [← hI_def] at hs
    have hp' := R.hPos _ (sqOf_mem R k')
    by_cases hl : I.a < (sqOf R k').1
    · have h := below_sq_at_left R (hI_def ▸ topSeg_ne_vBot R (sqOf_mem R k'))
        (i := (sqOf R k').1 - 1) (by omega) (by omega)
      let k := idxOfSq R h.1
      have hkt : topSeg R (sqOf R k) = I := by rw [sqOf_idxOfSq]; exact h.2.1
      have hkxr : (sqOf R k).1 + (sqOf R k).2.2 = (sqOf R k').1 := by
        have hne : sqOf R k ≠ sqOf R k' := fun heq => by
          have := h.2.2.2.1; rw [sqOf_idxOfSq] at heq; rw [heq] at this; omega
        have hy1 := (topSeg_spec R h.1).1; rw [h.2.1] at hy1
        have hp := R.hPos _ h.1; have h1 := h.2.2.2.1; have h2 := h.2.2.2.2
        rcases R.hDisj _ h.1 _ (sqOf_mem R k') (by rwa [sqOf_idxOfSq] at hne) with h0 | h0 | h0 | h0 <;>
          rw [sqOf_idxOfSq] <;> omega
      obtain ⟨k'', hk'', ht'', hx''⟩ := sigmaFun_topDart_right R k (by rw [hkt, hkxr]; omega)
      exact ⟨topDart k, by rw [hk'', h_below_x (ht''.trans (hkt.trans hI_def)) (by omega)]⟩
    · have hx : (sqOf R k').1 = I.a := by omega
      by_cases htop : I = vTop R
      · obtain ⟨k'', hk'', ht'', hx''⟩ := sigmaFun_one R
        have h0 : (sqOf R k').1 = 0 := by rw [hx, htop]; rfl
        exact ⟨⟨1, by omega⟩, by rw [hk'', h_below_x (ht''.trans (htop.symm.trans hI_def)) (by omega)]⟩
      · have h := above_sq_at_left R htop (i := I.a) le_rfl I.hab
        let k := idxOfSq R h.1
        have hkb : botSeg R (sqOf R k) = I := by rw [sqOf_idxOfSq]; exact h.2.1
        have hbs := botSeg_spec R h.1; rw [h.2.1] at hbs
        have hkx : (sqOf R k).1 = (botSeg R (sqOf R k)).a := by
          rw [hkb, sqOf_idxOfSq]; have := h.2.2.2.1; omega
        obtain ⟨k'', hk'', ht'', hx''⟩ := sigmaFun_botDart_turn R k
          (by rw [hkb, hI_def]; exact topSeg_ne_vBot R (sqOf_mem R k')) hkx
        exact ⟨botDart k, by rw [hk'', h_below_x (ht''.trans (hkb.trans hI_def)) (by rw [hkb] at hx''; omega)]⟩

private noncomputable def dartSigma {n : ℕ} (R : SquaredRect n) : Equiv.Perm (Fin (2 * (n + 1))) :=
  Equiv.ofBijective (sigmaFun R) ((Finite.surjective_iff_bijective).mp (sigmaFun_surjective R))

private lemma dartSigma_apply {n : ℕ} (R : SquaredRect n) (d : Fin (2 * (n + 1))) :
    dartSigma R d = sigmaFun R d := rfl

private lemma dartSeg_dartSigma {n : ℕ} (R : SquaredRect n) (d : Fin (2 * (n + 1))) :
    dartSeg R (dartSigma R d) = dartSeg R d := by
  rw [dartSigma_apply]
  rcases dart_cases d with rfl | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · obtain ⟨k', hk', hb', _⟩ := sigmaFun_zero R
    rw [hk', dartSeg_botDart, hb', dartSeg_zero]
  · obtain ⟨k', hk', ht', _⟩ := sigmaFun_one R
    rw [hk', dartSeg_topDart, ht', dartSeg_one]
  · by_cases hleft : (botSeg R (sqOf R k)).a < (sqOf R k).1
    · obtain ⟨k', hk', hb', _⟩ := sigmaFun_botDart_left R k hleft
      rw [hk', dartSeg_botDart, dartSeg_botDart, hb']
    · have hs := botSeg_spec R (sqOf_mem R k)
      have ha : (sqOf R k).1 = (botSeg R (sqOf R k)).a := by omega
      by_cases hbot : botSeg R (sqOf R k) = vBot R
      · have h0 : (sqOf R k).1 = 0 := by rw [ha, hbot]; rfl
        rw [sigmaFun_botDart_vBot R k hbot h0, dartSeg_zero, dartSeg_botDart, hbot]
      · obtain ⟨k', hk', ht', _⟩ := sigmaFun_botDart_turn R k hbot ha
        rw [hk', dartSeg_topDart, dartSeg_botDart, ht']
  · by_cases hright : (sqOf R k).1 + (sqOf R k).2.2 < (topSeg R (sqOf R k)).b
    · obtain ⟨k', hk', ht', _⟩ := sigmaFun_topDart_right R k hright
      rw [hk', dartSeg_topDart, dartSeg_topDart, ht']
    · have hs := topSeg_spec R (sqOf_mem R k)
      have hb : (sqOf R k).1 + (sqOf R k).2.2 = (topSeg R (sqOf R k)).b := by omega
      by_cases htop : topSeg R (sqOf R k) = vTop R
      · have hW : (sqOf R k).1 + (sqOf R k).2.2 = R.W := by rw [hb, htop]; rfl
        rw [sigmaFun_topDart_vTop R k htop hW, dartSeg_one, dartSeg_topDart, htop]
      · obtain ⟨k', hk', hb', _⟩ := sigmaFun_topDart_turn R k htop hb
        rw [hk', dartSeg_botDart, dartSeg_topDart, hb']

private lemma sameOrbit_of_pow {α : Type*} (π : Equiv.Perm α) (m : ℕ) (x : α) :
    SameOrbit π x ((π ^ m) x) := ⟨(m : ℤ), by simp⟩

private lemma sameOrbit_of_step {α : Type*} (π : Equiv.Perm α) (x : α) :
    SameOrbit π x (π x) := ⟨1, by simp⟩

private lemma sameOrbit_dartSigma_iff {n : ℕ} (R : SquaredRect n)
    (d₁ d₂ : Fin (2 * (n + 1))) :
    SameOrbit (dartSigma R) d₁ d₂ ↔ dartSeg R d₁ = dartSeg R d₂ := by
  constructor
  · rintro ⟨k, rfl⟩
    have hinv : ∀ m : ℕ, ∀ x, dartSeg R ((dartSigma R ^ m) x) = dartSeg R x := by
      intro m; induction m with
      | zero => intro x; rfl
      | succ m ih =>
        intro x; rw [pow_succ', Equiv.Perm.mul_apply, dartSeg_dartSigma, ih]
    have hinv_neg : ∀ m : ℕ, ∀ x, dartSeg R ((dartSigma R ^ (-(m : ℤ))) x) = dartSeg R x := by
      intro m x
      have := hinv m ((dartSigma R ^ (-(m : ℤ))) x)
      rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero] at this
      exact this.symm
    cases k with
    | ofNat m => simpa using (hinv m d₁).symm
    | negSucc m =>
      have : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
      rw [this]; exact (hinv_neg (m + 1) d₁).symm
  · intro hseg_eq
    set I := dartSeg R d₁
    -- Every dart on I reaches a canonical dart rep(I) under dartSigma R!
    -- Helper 1: every botDart k on I reaches the leftmost botDart on I (hence 0 if vBot, or leftmost topDart below I)
    have hbot_reach_left : ∀ (t : ℕ) (k : Fin n),
        botSeg R (sqOf R k) = I → (sqOf R k).1 - I.a ≤ t →
        ∃ k₀ : Fin n, SameOrbit (dartSigma R) (botDart k) (botDart k₀) ∧
          botSeg R (sqOf R k₀) = I ∧ (sqOf R k₀).1 = I.a := by
      intro t; induction t with
      | zero =>
        intro k hb hle
        have hs := botSeg_spec R (sqOf_mem R k); rw [hb] at hs
        exact ⟨k, (sameOrbit_equivalence _).refl _, hb, by omega⟩
      | succ t ih =>
        intro k hb hle
        have hs := botSeg_spec R (sqOf_mem R k); rw [hb] at hs
        by_cases hleft : I.a < (sqOf R k).1
        · obtain ⟨k', hk', hb', hxr'⟩ := sigmaFun_botDart_left R k (hb.symm ▸ hleft)
          have hp' := R.hPos _ (sqOf_mem R k')
          have hs' := botSeg_spec R (sqOf_mem R k'); rw [hb', hb] at hs'
          obtain ⟨k₀, horb, hb₀, hx₀⟩ := ih k' (hb'.trans hb) (by omega)
          exact ⟨k₀, (sameOrbit_equivalence _).trans (hk' ▸ sameOrbit_of_step _ _) horb, hb₀, hx₀⟩
        · exact ⟨k, (sameOrbit_equivalence _).refl _, hb, by omega⟩
    -- Helper 2: every topDart k on I reaches the rightmost topDart on I (hence 1 if vTop, or rightmost botDart above I)
    have htop_reach_right : ∀ (t : ℕ) (k : Fin n),
        topSeg R (sqOf R k) = I → I.b - ((sqOf R k).1 + (sqOf R k).2.2) ≤ t →
        ∃ k₀ : Fin n, SameOrbit (dartSigma R) (topDart k) (topDart k₀) ∧
          topSeg R (sqOf R k₀) = I ∧ (sqOf R k₀).1 + (sqOf R k₀).2.2 = I.b := by
      intro t; induction t with
      | zero =>
        intro k ht hle
        have hs := topSeg_spec R (sqOf_mem R k); rw [ht] at hs
        exact ⟨k, (sameOrbit_equivalence _).refl _, ht, by omega⟩
      | succ t ih =>
        intro k ht hle
        have hs := topSeg_spec R (sqOf_mem R k); rw [ht] at hs
        by_cases hright : (sqOf R k).1 + (sqOf R k).2.2 < I.b
        · obtain ⟨k', hk', ht', hx'⟩ := sigmaFun_topDart_right R k (ht.symm ▸ hright)
          have hp' := R.hPos _ (sqOf_mem R k')
          have hs' := topSeg_spec R (sqOf_mem R k'); rw [ht', ht] at hs'
          obtain ⟨k₀, horb, ht₀, hxr₀⟩ := ih k' (ht'.trans ht) (by omega)
          exact ⟨k₀, (sameOrbit_equivalence _).trans (hk' ▸ sameOrbit_of_step _ _) horb, ht₀, hxr₀⟩
        · exact ⟨k, (sameOrbit_equivalence _).refl _, ht, by omega⟩
    -- Uniqueness of leftmost botDart on I
    have hleft_bot_uniq : ∀ {k₁ k₂ : Fin n},
        botSeg R (sqOf R k₁) = I → botSeg R (sqOf R k₂) = I →
        (sqOf R k₁).1 = I.a → (sqOf R k₂).1 = I.a → k₁ = k₂ := by
      intro k₁ k₂ hb1 hb2 hx1 hx2
      have h1 := sqOf_mem R k₁; have h2 := sqOf_mem R k₂
      have hy1 := (botSeg_spec R h1).1; have hy2 := (botSeg_spec R h2).1
      have hp1 := R.hPos _ h1; have hp2 := R.hPos _ h2
      have hsq : sqOf R k₁ = sqOf R k₂ := by
        by_contra hne
        rcases R.hDisj _ h1 _ h2 hne with h | h | h | h <;> rw [hb1] at hy1 <;> rw [hb2] at hy2 <;> omega
      exact (sqEquiv R).injective (Subtype.ext hsq)
    -- Now show every dart d with dartSeg R d = I is in the same orbit as a canonical dart of I!
    have hreach : ∀ d, dartSeg R d = I →
        (I = vBot R → SameOrbit (dartSigma R) d ⟨0, by omega⟩) ∧
        (I = vTop R → SameOrbit (dartSigma R) d ⟨1, by omega⟩) ∧
        (I ≠ vBot R → I ≠ vTop R → ∃ k₀ : Fin n, botSeg R (sqOf R k₀) = I ∧ (sqOf R k₀).1 = I.a ∧
          SameOrbit (dartSigma R) d (botDart k₀)) := by
      intro d hd
      refine ⟨fun hI => ?_, fun hI => ?_, fun hnb hnt => ?_⟩
      · rcases dart_cases d with rfl | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact (sameOrbit_equivalence _).refl _
        · rw [dartSeg_one] at hd; exact absurd (hd.trans hI).symm (vBot_ne_vTop R)
        · rw [dartSeg_botDart] at hd
          obtain ⟨k₀, horb, hb₀, hx₀⟩ := hbot_reach_left ((sqOf R k).1 - I.a) k hd le_rfl
          have h0 : (sqOf R k₀).1 = 0 := by rw [hx₀, hI]; rfl
          have hstep := sigmaFun_botDart_vBot R k₀ (hb₀.trans hI) h0
          exact (sameOrbit_equivalence _).trans horb (hstep ▸ sameOrbit_of_step _ _)
        · rw [dartSeg_topDart] at hd
          exact absurd (hd.trans hI) (topSeg_ne_vBot R (sqOf_mem R k))
      · rcases dart_cases d with rfl | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
        · rw [dartSeg_zero] at hd; exact absurd (hd.trans hI) (vBot_ne_vTop R)
        · exact (sameOrbit_equivalence _).refl _
        · rw [dartSeg_botDart] at hd
          exact absurd (hd.trans hI) (botSeg_ne_vTop R (sqOf_mem R k))
        · rw [dartSeg_topDart] at hd
          obtain ⟨k₀, horb, ht₀, hxr₀⟩ := htop_reach_right (I.b - ((sqOf R k).1 + (sqOf R k).2.2)) k hd le_rfl
          have hW : (sqOf R k₀).1 + (sqOf R k₀).2.2 = R.W := by rw [hxr₀, hI]; rfl
          have hstep := sigmaFun_topDart_vTop R k₀ (ht₀.trans hI) hW
          exact (sameOrbit_equivalence _).trans horb (hstep ▸ sameOrbit_of_step _ _)
      · rcases dart_cases d with rfl | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
        · rw [dartSeg_zero] at hd; exact absurd hd.symm hnb
        · rw [dartSeg_one] at hd; exact absurd hd.symm hnt
        · rw [dartSeg_botDart] at hd
          obtain ⟨k₀, horb, hb₀, hx₀⟩ := hbot_reach_left ((sqOf R k).1 - I.a) k hd le_rfl
          exact ⟨k₀, hb₀, hx₀, horb⟩
        · rw [dartSeg_topDart] at hd
          obtain ⟨k₁, horb1, ht₁, hxr₁⟩ := htop_reach_right (I.b - ((sqOf R k).1 + (sqOf R k).2.2)) k hd le_rfl
          obtain ⟨k₂, hk₂, hb₂, _⟩ := sigmaFun_topDart_turn R k₁ (ht₁.symm ▸ hnt) (ht₁.symm ▸ hxr₁)
          obtain ⟨k₀, horb2, hb₀, hx₀⟩ := hbot_reach_left ((sqOf R k₂).1 - I.a) k₂ (hb₂.trans ht₁) le_rfl
          exact ⟨k₀, hb₀, hx₀,
            (sameOrbit_equivalence _).trans horb1
              ((sameOrbit_equivalence _).trans (hk₂ ▸ sameOrbit_of_step _ _) horb2)⟩
    by_cases hbot : I = vBot R
    · exact (sameOrbit_equivalence _).trans ((hreach d₁ rfl).1 hbot)
        ((sameOrbit_equivalence _).symm ((hreach d₂ hseg_eq.symm).1 hbot))
    · by_cases htop : I = vTop R
      · exact (sameOrbit_equivalence _).trans ((hreach d₁ rfl).2.1 htop)
          ((sameOrbit_equivalence _).symm ((hreach d₂ hseg_eq.symm).2.1 htop))
      · obtain ⟨k₁, hb1, hx1, ho1⟩ := (hreach d₁ rfl).2.2 hbot htop
        obtain ⟨k₂, hb2, hx2, ho2⟩ := (hreach d₂ hseg_eq.symm).2.2 hbot htop
        have hk := hleft_bot_uniq hb1 hb2 hx1 hx2
        subst hk
        exact (sameOrbit_equivalence _).trans ho1 ((sameOrbit_equivalence _).symm ho2)

private lemma rect_dartSeg_surj {n : ℕ} (R : SquaredRect n) :
    Function.Surjective (dartSeg R) := by
  intro I
  by_cases htop : I = vTop R
  · exact ⟨⟨1, by omega⟩, by rw [dartSeg_one, htop]⟩
  · have hspec := above_sq_at_left R htop le_rfl I.hab
    exact ⟨botDart (idxOfSq R hspec.1), by rw [dartSeg_botDart, sqOf_idxOfSq]; exact hspec.2.1⟩

private noncomputable def orbitSigmaEquivHSeg {n : ℕ} (R : SquaredRect n) :
    OrbitSet (dartSigma R) ≃ HSeg R :=
  Equiv.ofBijective
    (Quotient.lift (dartSeg R) fun _ _ h => (sameOrbit_dartSigma_iff R _ _).mp h)
    ⟨by
      intro u v huv
      induction u using Quotient.ind with | _ a =>
      induction v using Quotient.ind with | _ b =>
      exact Quotient.sound ((sameOrbit_dartSigma_iff R a b).mpr huv),
     by
      intro I
      obtain ⟨d, hd⟩ := rect_dartSeg_surj R I
      exact ⟨Quotient.mk _ d, hd⟩⟩

private lemma numOrbits_dartSigma {n : ℕ} (R : SquaredRect n) :
    numOrbits (dartSigma R) = Nat.card (HSeg R) :=
  Nat.card_congr (orbitSigmaEquivHSeg R)

private lemma rect_connected {n : ℕ} (R : SquaredRect n) :
    ∀ d₁ d₂ : Fin (2 * (n + 1)),
      Relation.ReflTransGen (fun a b => b = dartAlpha n a ∨ b = dartSigma R a) d₁ d₂ := by
  have hsymm : ∀ a b, Relation.ReflTransGen (fun x y => y = dartAlpha n x ∨ y = dartSigma R x) a b →
      Relation.ReflTransGen (fun x y => y = dartAlpha n x ∨ y = dartSigma R x) b a := by
    intro a b hab
    induction hab with
    | refl => exact .refl
    | @tail x y _ hstep ih =>
      refine Relation.ReflTransGen.trans ?_ ih
      rcases hstep with rfl | rfl
      · exact Relation.ReflTransGen.single (Or.inl (dartAlpha_invol n x).symm)
      · obtain ⟨m, hmpos, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (dartSigma R))
        have hreach_pow : ∀ k : ℕ, ∀ z,
            Relation.ReflTransGen (fun u v => v = dartAlpha n u ∨ v = dartSigma R u) z ((dartSigma R ^ k) z) := by
          intro k; induction k with
          | zero => intro z; exact .refl
          | succ k ihk =>
            intro z
            exact Relation.ReflTransGen.tail (ihk z) (Or.inr (by rw [pow_succ', Equiv.Perm.mul_apply]))
        have hstep_back := hreach_pow (m - 1) (dartSigma R x)
        have heq : (dartSigma R ^ (m - 1)) (dartSigma R x) = x := by
          rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hmpos, hpow]; rfl
        rwa [heq] at hstep_back
  have hsame_seg : ∀ a b, dartSeg R a = dartSeg R b →
      Relation.ReflTransGen (fun x y => y = dartAlpha n x ∨ y = dartSigma R x) a b := by
    intro a b hab
    have hpow_pos : ∀ k : ℕ, ∀ x,
        Relation.ReflTransGen (fun x y => y = dartAlpha n x ∨ y = dartSigma R x) x ((dartSigma R ^ k) x) := by
      intro k; induction k with
      | zero => intro x; exact .refl
      | succ k ihk =>
        intro x; exact Relation.ReflTransGen.tail (ihk x) (Or.inr (by rw [pow_succ', Equiv.Perm.mul_apply]))
    obtain ⟨k, hk⟩ := (sameOrbit_dartSigma_iff R a b).mpr hab
    cases k with
    | ofNat m => simpa [← hk] using hpow_pos m a
    | negSucc m =>
      have hk' : (dartSigma R ^ (m + 1)) b = a := by
        have : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
        rw [this] at hk
        rw [← hk, ← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero]
        rfl
      exact hsymm b a (hk' ▸ hpow_pos (m + 1) b)
  -- Every dart reaches ⟨0, _⟩ by strong induction on (dartSeg R d).y!
  have hto0 : ∀ (y : ℕ) (d : Fin (2 * (n + 1))), (dartSeg R d).y ≤ y →
      Relation.ReflTransGen (fun x y => y = dartAlpha n x ∨ y = dartSigma R x) d ⟨0, by omega⟩ := by
    intro y; induction y with
    | zero =>
      intro d hd
      have hI : dartSeg R d = vBot R := hseg_eq_vBot_of_y_zero (by omega)
      exact hsame_seg d ⟨0, by omega⟩ (hI.trans (dartSeg_zero R).symm)
    | succ y ih =>
      intro d hd
      set I := dartSeg R d with hI_def
      by_cases hy0 : I.y = 0
      · exact hsame_seg d ⟨0, by omega⟩ ((hseg_eq_vBot_of_y_zero hy0).trans (dartSeg_zero R).symm)
      · have hnbot : I ≠ vBot R := fun h => hy0 (by rw [h]; rfl)
        have hspec := below_sq_at_left R hnbot le_rfl I.hab
        let k := idxOfSq R hspec.1
        have htop : dartSeg R (topDart k) = I := by
          rw [dartSeg_topDart, sqOf_idxOfSq]; exact hspec.2.1
        have hstep1 := hsame_seg d (topDart k) htop.symm
        have hstep2 : Relation.ReflTransGen (fun x y => y = dartAlpha n x ∨ y = dartSigma R x)
            (topDart k) (botDart k) :=
          Relation.ReflTransGen.single (Or.inl (dartAlpha_topDart k).symm)
        have hbot_y : (dartSeg R (botDart k)).y ≤ y := by
          rw [dartSeg_botDart, (botSeg_spec R (sqOf_mem R k)).1, sqOf_idxOfSq]
          have hp := R.hPos _ hspec.1
          have htop_y := hspec.2.2.1
          omega
        exact Relation.ReflTransGen.trans hstep1 (Relation.ReflTransGen.trans hstep2 (ih (botDart k) hbot_y))
  intro d₁ d₂
  exact Relation.ReflTransGen.trans (hto0 (dartSeg R d₁).y d₁ le_rfl)
    (hsymm d₂ ⟨0, by omega⟩ (hto0 (dartSeg R d₂).y d₂ le_rfl))

private noncomputable def dartX {n : ℕ} (R : SquaredRect n) (d : Fin (2 * (n + 1))) : ℕ :=
  if h0 : d.val = 0 then 0
  else if h1 : d.val = 1 then R.W
  else
    let k : Fin n := ⟨(d.val - 2) / 2, by omega⟩
    if d.val % 2 = 0 then (sqOf R k).1 + (sqOf R k).2.2 else (sqOf R k).1

private lemma dartX_zero {n : ℕ} (R : SquaredRect n) : dartX R ⟨0, by omega⟩ = 0 := by
  simp [dartX]

private lemma dartX_one {n : ℕ} (R : SquaredRect n) : dartX R ⟨1, by omega⟩ = R.W := by
  simp [dartX]

private lemma dartX_botDart {n : ℕ} (R : SquaredRect n) (k : Fin n) :
    dartX R (botDart k) = (sqOf R k).1 + (sqOf R k).2.2 := by
  unfold dartX botDart
  have h0 : 2 * k.val + 2 ≠ 0 := by omega
  have h1 : 2 * k.val + 2 ≠ 1 := by omega
  have hev : (2 * k.val + 2) % 2 = 0 := by omega
  rw [dif_neg h0, dif_neg h1, if_pos hev]
  have hk : (⟨(2 * k.val + 2 - 2) / 2, by omega⟩ : Fin n) = k := by ext; dsimp only; omega
  rw [hk]

private lemma dartX_topDart {n : ℕ} (R : SquaredRect n) (k : Fin n) :
    dartX R (topDart k) = (sqOf R k).1 := by
  unfold dartX topDart
  have h0 : 2 * k.val + 3 ≠ 0 := by omega
  have h1 : 2 * k.val + 3 ≠ 1 := by omega
  have hodd : ¬ (2 * k.val + 3) % 2 = 0 := by omega
  rw [dif_neg h0, dif_neg h1, if_neg hodd]
  have hk : (⟨(2 * k.val + 3 - 2) / 2, by omega⟩ : Fin n) = k := by ext; dsimp only; omega
  rw [hk]

private lemma dartX_phi {n : ℕ} (R : SquaredRect n) (d : Fin (2 * (n + 1))) :
    dartX R ((dartSigma R * dartAlpha n) d) = dartX R d := by
  rw [Equiv.Perm.mul_apply, dartSigma_apply]
  rcases dart_cases d with rfl | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [dartAlpha_zero, dartX_zero]
    obtain ⟨k', hk', _, hx'⟩ := sigmaFun_one R
    rw [hk', dartX_topDart, hx']
  · rw [dartAlpha_one, dartX_one]
    obtain ⟨k', hk', _, hxr'⟩ := sigmaFun_zero R
    rw [hk', dartX_botDart, hxr']
  · rw [dartAlpha_botDart, dartX_botDart]
    by_cases hr : (sqOf R k).1 + (sqOf R k).2.2 < (topSeg R (sqOf R k)).b
    · obtain ⟨k', hk', _, hx'⟩ := sigmaFun_topDart_right R k hr
      rw [hk', dartX_topDart, hx']
    · have hs := topSeg_spec R (sqOf_mem R k)
      have hb : (sqOf R k).1 + (sqOf R k).2.2 = (topSeg R (sqOf R k)).b := by omega
      by_cases htop : topSeg R (sqOf R k) = vTop R
      · have hW : (sqOf R k).1 + (sqOf R k).2.2 = R.W := by rw [hb, htop]; rfl
        rw [sigmaFun_topDart_vTop R k htop hW, dartX_one, hW]
      · obtain ⟨k', hk', _, hxr'⟩ := sigmaFun_topDart_turn R k htop hb
        rw [hk', dartX_botDart, hxr', hb]
  · rw [dartAlpha_topDart, dartX_topDart]
    by_cases hl : (botSeg R (sqOf R k)).a < (sqOf R k).1
    · obtain ⟨k', hk', _, hxr'⟩ := sigmaFun_botDart_left R k hl
      rw [hk', dartX_botDart, hxr']
    · have hs := botSeg_spec R (sqOf_mem R k)
      have ha : (sqOf R k).1 = (botSeg R (sqOf R k)).a := by omega
      by_cases hbot : botSeg R (sqOf R k) = vBot R
      · have h0 : (sqOf R k).1 = 0 := by rw [ha, hbot]; rfl
        rw [sigmaFun_botDart_vBot R k hbot h0, dartX_zero, h0]
      · obtain ⟨k', hk', _, hx'⟩ := sigmaFun_botDart_turn R k hbot ha
        rw [hk', dartX_topDart, hx', ha]

private def IsTopTurn {n : ℕ} (R : SquaredRect n) (d : Fin (2 * (n + 1))) : Prop :=
  d = ⟨0, by omega⟩ ∨ d = ⟨1, by omega⟩ ∨
    ∃ k : Fin n, d = botDart k ∧ (sqOf R k).1 + (sqOf R k).2.2 < (topSeg R (sqOf R k)).b

private lemma card_topTurns {n : ℕ} (R : SquaredRect n) :
    Nat.card {d : Fin (2 * (n + 1)) // IsTopTurn R d} + Nat.card (HSeg R) = n + 3 := by
  classical
  have : Finite (HSeg R) := hseg_finite R
  -- Split top turns into {0, 1} (card 2) and botDarts with xr < topSeg.b
  let eTT : {d : Fin (2 * (n + 1)) // IsTopTurn R d} ≃
      Bool ⊕ {k : Fin n // (sqOf R k).1 + (sqOf R k).2.2 < (topSeg R (sqOf R k)).b} :=
    { toFun := fun ⟨d, hd⟩ =>
        if h0 : d = ⟨0, by omega⟩ then Sum.inl false
        else if h1 : d = ⟨1, by omega⟩ then Sum.inl true
        else
          have hd2 : 2 ≤ d.val := by
            by_contra hlt
            have hcases : d.val = 0 ∨ d.val = 1 := by omega
            rcases hcases with hv0 | hv1
            · exact h0 (Fin.ext hv0)
            · exact h1 (Fin.ext hv1)
          let k : Fin n := ⟨(d.val - 2) / 2, by omega⟩
          Sum.inr ⟨k, by
            rcases hd with rfl | rfl | ⟨k', rfl, hlt⟩
            · exact absurd rfl h0
            · exact absurd rfl h1
            · have hk' : k = k' := by ext; simp [k, botDart]
              rwa [hk']⟩
      invFun := fun
        | Sum.inl false => ⟨⟨0, by omega⟩, Or.inl rfl⟩
        | Sum.inl true => ⟨⟨1, by omega⟩, Or.inr (Or.inl rfl)⟩
        | Sum.inr ⟨k, hk⟩ => ⟨botDart k, Or.inr (Or.inr ⟨k, rfl, hk⟩)⟩
      left_inv := fun ⟨d, hd⟩ => by
        rcases hd with rfl | rfl | ⟨k, rfl, hlt⟩
        · simp
        · simp
        · have h0 : botDart k ≠ ⟨0, by omega⟩ := by intro h; have := congr_arg Fin.val h; simp [botDart] at this
          have h1 : botDart k ≠ ⟨1, by omega⟩ := by intro h; have := congr_arg Fin.val h; simp [botDart] at this
          simp only [dif_neg h0, dif_neg h1]
          apply Subtype.ext; ext; simp [botDart]
      right_inv := fun x => by
        rcases x with (b | ⟨k, hk⟩)
        · cases b <;> simp
        · have h0 : botDart k ≠ ⟨0, by omega⟩ := by intro h; have := congr_arg Fin.val h; simp [botDart] at this
          have h1 : botDart k ≠ ⟨1, by omega⟩ := by intro h; have := congr_arg Fin.val h; simp [botDart] at this
          simp only [dif_neg h0, dif_neg h1]
          congr 1; apply Subtype.ext; ext; simp [botDart] }
  -- Bijection between non-top-turn k : Fin n and {I : HSeg R // I ≠ vBot R}
  let eNT : {k : Fin n // ¬ ((sqOf R k).1 + (sqOf R k).2.2 < (topSeg R (sqOf R k)).b)} ≃
      {I : HSeg R // I ≠ vBot R} :=
    { toFun := fun ⟨k, _⟩ => ⟨topSeg R (sqOf R k), topSeg_ne_vBot R (sqOf_mem R k)⟩
      invFun := fun ⟨I, hI⟩ =>
        let hspec := below_sq_at_left R hI (i := I.b - 1) (by have := I.hab; omega) (by have := I.hab; omega)
        ⟨idxOfSq R hspec.1, by
          rw [sqOf_idxOfSq, hspec.2.1]
          have hts := topSeg_spec R hspec.1; rw [hspec.2.1] at hts
          omega⟩
      left_inv := fun ⟨k, hk⟩ => by
        apply Subtype.ext
        set I := topSeg R (sqOf R k) with hI_def
        have hs := topSeg_spec R (sqOf_mem R k); rw [← hI_def] at hs
        have hxr : (sqOf R k).1 + (sqOf R k).2.2 = I.b := by omega
        have hspec := below_sq_at_left R (topSeg_ne_vBot R (sqOf_mem R k)) (i := I.b - 1)
          (by rw [← hI_def]; have := I.hab; omega) (by rw [← hI_def]; have := I.hab; omega)
        have hmem : (I.b - 1, I.y - 1) ∈ cellSet (sqOf R k) := by
          have hp := R.hPos _ (sqOf_mem R k)
          exact mem_cellSet.mpr ⟨by omega, by omega, by omega, by omega⟩
        have heq : sqOfCell R (I.b - 1) (I.y - 1) = sqOf R k := sqOfCell_eq_of_mem R (sqOf_mem R k) hmem
        have hmem_cell : sqOfCell R (I.b - 1) ((topSeg R (sqOf R k)).y - 1) = sqOf R k := by
          rw [← hI_def]; exact heq
        show idxOfSq R hspec.1 = k
        have : (⟨sqOfCell R (I.b - 1) ((topSeg R (sqOf R k)).y - 1), hspec.1⟩ : {q // q ∈ R.squares}) = sqEquiv R k :=
          Subtype.ext hmem_cell
        unfold idxOfSq; rw [this, Equiv.symm_apply_apply]
      right_inv := fun ⟨I, hI⟩ => by
        apply Subtype.ext
        have hspec := below_sq_at_left R hI (i := I.b - 1) (by have := I.hab; omega) (by have := I.hab; omega)
        show topSeg R (sqOf R (idxOfSq R hspec.1)) = I
        rw [sqOf_idxOfSq]; exact hspec.2.1 }
  -- Also HSeg R ≃ Unit ⊕ {I : HSeg R // I ≠ vBot R}
  let eH : HSeg R ≃ Unit ⊕ {I : HSeg R // I ≠ vBot R} :=
    { toFun := fun I => if h : I = vBot R then Sum.inl () else Sum.inr ⟨I, h⟩
      invFun := fun | Sum.inl () => vBot R | Sum.inr ⟨I, _⟩ => I
      left_inv := fun I => by by_cases h : I = vBot R <;> simp [h]
      right_inv := fun x => by
        cases x with
        | inl u => cases u; simp
        | inr s => rcases s with ⟨I, hI⟩; simp [hI] }
  have h1 : Nat.card {d : Fin (2 * (n + 1)) // IsTopTurn R d} =
      2 + Nat.card {k : Fin n // (sqOf R k).1 + (sqOf R k).2.2 < (topSeg R (sqOf R k)).b} := by
    rw [Nat.card_congr eTT, Nat.card_sum]; simp
  have h2 : Nat.card (HSeg R) =
      1 + Nat.card {k : Fin n // ¬ ((sqOf R k).1 + (sqOf R k).2.2 < (topSeg R (sqOf R k)).b)} := by
    rw [Nat.card_congr eH, Nat.card_sum, Nat.card_congr eNT.symm]; simp
  have h3 : Nat.card {k : Fin n // (sqOf R k).1 + (sqOf R k).2.2 < (topSeg R (sqOf R k)).b} +
      Nat.card {k : Fin n // ¬ ((sqOf R k).1 + (sqOf R k).2.2 < (topSeg R (sqOf R k)).b)} = n := by
    let eS : Fin n ≃ {k : Fin n // (sqOf R k).1 + (sqOf R k).2.2 < (topSeg R (sqOf R k)).b} ⊕
        {k : Fin n // ¬ ((sqOf R k).1 + (sqOf R k).2.2 < (topSeg R (sqOf R k)).b)} :=
      Equiv.sumCompl _ |>.symm
    have := Nat.card_congr eS
    rw [Nat.card_sum] at this
    simpa using this.symm
  omega

private lemma perm_invariant_orbit {α : Type*} [Finite α] (π : Equiv.Perm α) (S : Set α)
    (hS : ∀ x ∈ S, π x ∈ S) {x y : α} (hx : x ∈ S) (hxy : SameOrbit π x y) : y ∈ S := by
  have hpow : ∀ m : ℕ, ∀ z ∈ S, (π ^ m) z ∈ S := by
    intro m; induction m with
    | zero => intro z hz; exact hz
    | succ m ih => intro z hz; rw [pow_succ', Equiv.Perm.mul_apply]; exact hS _ (ih z hz)
  obtain ⟨o, hopos, ho⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite π)
  obtain ⟨k, rfl⟩ := hxy
  cases k with
  | ofNat m => simpa using hpow m x hx
  | negSucc m =>
    -- π^(-(m+1)) = π^(o * (m+1) - (m+1))
    have hpow_eq : π ^ Int.negSucc m = π ^ (o * (m + 1) - (m + 1)) := by
      have h1 : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
      rw [h1, ← zpow_natCast]
      have hmul : π ^ ((o * (m + 1) : ℕ) : ℤ) = 1 := by
        rw [zpow_natCast, pow_mul, ho, one_pow]
      have hle : m + 1 ≤ o * (m + 1) := Nat.le_mul_of_pos_left _ hopos
      calc π ^ (-((m + 1 : ℕ) : ℤ))
          = π ^ ((o * (m + 1) : ℕ) : ℤ) * π ^ (-((m + 1 : ℕ) : ℤ)) := by rw [hmul, one_mul]
        _ = π ^ (((o * (m + 1) : ℕ) : ℤ) + -((m + 1 : ℕ) : ℤ)) := by rw [← zpow_add]
        _ = π ^ (((o * (m + 1) - (m + 1) : ℕ) : ℤ)) := by congr 1; omega
    rw [hpow_eq]
    exact hpow _ x hx

private lemma rect_planar {n : ℕ} (R : SquaredRect n) :
    numOrbits (dartSigma R) + numOrbits (dartSigma R * dartAlpha n) = (n + 1) + 2 := by
  classical
  set φ := dartSigma R * dartAlpha n
  -- Prove every φ-orbit contains a UNIQUE top-turn dart!
  -- Step 1: Existence of a top-turn dart in every φ-orbit
  have hexist : ∀ d : Fin (2 * (n + 1)), ∃ t : Fin (2 * (n + 1)),
      IsTopTurn R t ∧ SameOrbit φ d t := by
    -- First show every botDart reaches a top-turn (either 1 or a top-turn botDart) by decreasing R.H - y
    have hbot : ∀ (m : ℕ) (k : Fin n), R.H - (sqOf R k).2.1 ≤ m →
        ∃ t, IsTopTurn R t ∧ SameOrbit φ (botDart k) t := by
      intro m; induction m with
      | zero =>
        intro k hk
        have := R.hPos _ (sqOf_mem R k); have := R.hBound _ (sqOf_mem R k); omega
      | succ m ih =>
        intro k hk
        by_cases hr : (sqOf R k).1 + (sqOf R k).2.2 < (topSeg R (sqOf R k)).b
        · exact ⟨botDart k, Or.inr (Or.inr ⟨k, rfl, hr⟩), (sameOrbit_equivalence _).refl _⟩
        · have hs := topSeg_spec R (sqOf_mem R k)
          have hb : (sqOf R k).1 + (sqOf R k).2.2 = (topSeg R (sqOf R k)).b := by omega
          by_cases htop : topSeg R (sqOf R k) = vTop R
          · have hstep : φ (botDart k) = ⟨1, by omega⟩ := by
              rw [show φ = dartSigma R * dartAlpha n from rfl, Equiv.Perm.mul_apply,
                dartAlpha_botDart, dartSigma_apply]
              exact sigmaFun_topDart_vTop R k htop (by rw [hb, htop]; rfl)
            exact ⟨⟨1, by omega⟩, Or.inr (Or.inl rfl), hstep ▸ sameOrbit_of_step φ _⟩
          · obtain ⟨k', hk', hb', _⟩ := sigmaFun_topDart_turn R k htop hb
            have hstep : φ (botDart k) = botDart k' := by
              rw [show φ = dartSigma R * dartAlpha n from rfl, Equiv.Perm.mul_apply,
                dartAlpha_botDart, dartSigma_apply]; exact hk'
            have hy' : (sqOf R k').2.1 = (sqOf R k).2.1 + (sqOf R k).2.2 := by
              rw [← (botSeg_spec R (sqOf_mem R k')).1, hb', hs.1]
            have hp := R.hPos _ (sqOf_mem R k)
            obtain ⟨t, ht, horb⟩ := ih k' (by omega)
            exact ⟨t, ht, (sameOrbit_equivalence _).trans (hstep ▸ sameOrbit_of_step φ _) horb⟩
    -- Next show every topDart reaches either 0 or a botDart (hence a top-turn!) by decreasing y + s
    have htop : ∀ (m : ℕ) (k : Fin n), (sqOf R k).2.1 + (sqOf R k).2.2 ≤ m →
        ∃ t, IsTopTurn R t ∧ SameOrbit φ (topDart k) t := by
      intro m; induction m with
      | zero =>
        intro k hk; have := R.hPos _ (sqOf_mem R k); omega
      | succ m ih =>
        intro k hk
        by_cases hl : (botSeg R (sqOf R k)).a < (sqOf R k).1
        · obtain ⟨k', hk', _, _⟩ := sigmaFun_botDart_left R k hl
          have hstep : φ (topDart k) = botDart k' := by
            rw [show φ = dartSigma R * dartAlpha n from rfl, Equiv.Perm.mul_apply,
              dartAlpha_topDart, dartSigma_apply]; exact hk'
          obtain ⟨t, ht, horb⟩ := hbot (R.H - (sqOf R k').2.1) k' le_rfl
          exact ⟨t, ht, (sameOrbit_equivalence _).trans (hstep ▸ sameOrbit_of_step φ _) horb⟩
        · have hs := botSeg_spec R (sqOf_mem R k)
          have ha : (sqOf R k).1 = (botSeg R (sqOf R k)).a := by omega
          by_cases hbot0 : botSeg R (sqOf R k) = vBot R
          · have hstep : φ (topDart k) = ⟨0, by omega⟩ := by
              rw [show φ = dartSigma R * dartAlpha n from rfl, Equiv.Perm.mul_apply,
                dartAlpha_topDart, dartSigma_apply]
              exact sigmaFun_botDart_vBot R k hbot0 (by rw [ha, hbot0]; rfl)
            exact ⟨⟨0, by omega⟩, Or.inl rfl, hstep ▸ sameOrbit_of_step φ _⟩
          · obtain ⟨k', hk', ht', _⟩ := sigmaFun_botDart_turn R k hbot0 ha
            have hstep : φ (topDart k) = topDart k' := by
              rw [show φ = dartSigma R * dartAlpha n from rfl, Equiv.Perm.mul_apply,
                dartAlpha_topDart, dartSigma_apply]; exact hk'
            have hy' : (sqOf R k').2.1 + (sqOf R k').2.2 = (sqOf R k).2.1 := by
              rw [← (topSeg_spec R (sqOf_mem R k')).1, ht', hs.1]
            have hp := R.hPos _ (sqOf_mem R k)
            obtain ⟨t, ht, horb⟩ := ih k' (by omega)
            exact ⟨t, ht, (sameOrbit_equivalence _).trans (hstep ▸ sameOrbit_of_step φ _) horb⟩
    intro d
    rcases dart_cases d with rfl | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨⟨0, by omega⟩, Or.inl rfl, (sameOrbit_equivalence _).refl _⟩
    · exact ⟨⟨1, by omega⟩, Or.inr (Or.inl rfl), (sameOrbit_equivalence _).refl _⟩
    · exact hbot (R.H - (sqOf R k).2.1) k le_rfl
    · exact htop ((sqOf R k).2.1 + (sqOf R k).2.2) k le_rfl
  -- Step 2: Uniqueness of top-turn dart in every φ-orbit via φ-invariant sets!
  have huniq : ∀ t₁ t₂ : Fin (2 * (n + 1)),
      IsTopTurn R t₁ → IsTopTurn R t₂ → SameOrbit φ t₁ t₂ → t₁ = t₂ := by
    have hX_orb : ∀ a b, SameOrbit φ a b → dartX R a = dartX R b := by
      intro a b hab
      have hS : ∀ x ∈ {d | dartX R d = dartX R a}, φ x ∈ {d | dartX R d = dartX R a} := by
        intro x hx; show dartX R (φ x) = dartX R a; rw [dartX_phi, hx]
      exact (perm_invariant_orbit φ {d | dartX R d = dartX R a} hS rfl hab).symm
    -- Orbit of 0 stays inside {d | dartX R d = 0} and every top-turn has dartX = 0 ONLY for 0!
    -- Orbit of 1 stays inside {d | dartX R d = R.W} and every top-turn has dartX = R.W ONLY for 1!
    have hX_pos : ∀ k : Fin n,
        (sqOf R k).1 + (sqOf R k).2.2 < (topSeg R (sqOf R k)).b →
        0 < dartX R (botDart k) ∧ dartX R (botDart k) < R.W := by
      intro k hk
      rw [dartX_botDart]
      have hp := R.hPos _ (sqOf_mem R k)
      have hbW := (topSeg R (sqOf R k)).hbW
      omega
    intro t₁ t₂ ht1 ht2 horb
    have hxeq := hX_orb t₁ t₂ horb
    rcases ht1 with rfl | rfl | ⟨k₁, rfl, hk1⟩
    · rcases ht2 with rfl | rfl | ⟨k₂, rfl, hk2⟩
      · rfl
      · rw [dartX_zero, dartX_one] at hxeq; have := R.hW; omega
      · rw [dartX_zero] at hxeq; have := (hX_pos k₂ hk2).1; omega
    · rcases ht2 with rfl | rfl | ⟨k₂, rfl, hk2⟩
      · rw [dartX_one, dartX_zero] at hxeq; have := R.hW; omega
      · rfl
      · rw [dartX_one] at hxeq; have := (hX_pos k₂ hk2).2; omega
    · rcases ht2 with rfl | rfl | ⟨k₂, rfl, hk2⟩
      · rw [dartX_zero] at hxeq; have := (hX_pos k₁ hk1).1; omega
      · rw [dartX_one] at hxeq; have := (hX_pos k₁ hk1).2; omega
      · -- Both are interior top-turns at the same x = (sqOf k₁).1 + (sqOf k₁).2.2!
        set x := (sqOf R k₁).1 + (sqOf R k₁).2.2
        have hx0 : 0 < x := by have := R.hPos _ (sqOf_mem R k₁); omega
        have hxW : x < R.W := lt_of_lt_of_le hk1 (topSeg R (sqOf R k₁)).hbW
        set ytop := (sqOf R k₁).2.1 + (sqOf R k₁).2.2
        have hytop_pos : 0 < ytop := by have := R.hPos _ (sqOf_mem R k₁); omega
        have hytop_bdry : IsHorizBdry R ytop (x - 1) ∧ IsHorizBdry R ytop x := by
          have hs := topSeg_spec R (sqOf_mem R k₁)
          refine ⟨?_, ?_⟩
          · have h := (topSeg R (sqOf R k₁)).hbdry (x - 1) (by have := R.hPos _ (sqOf_mem R k₁); omega) (by omega)
            rwa [hs.1] at h
          · have h := (topSeg R (sqOf R k₁)).hbdry x (by omega) hk1
            rwa [hs.1] at h
        let Yset := {y ∈ Finset.range ytop | IsHorizBdry R y (x - 1) ∧ IsHorizBdry R y x}
        have hY_ne : Yset.Nonempty := by
          refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hytop_pos, ?_, ?_⟩⟩
          · exact ⟨by omega, Or.inl rfl⟩
          · exact ⟨hxW, Or.inl rfl⟩
        set ybot := Yset.max' hY_ne
        have hybot_mem := Finset.mem_filter.mp (Finset.max'_mem Yset hY_ne)
        have hybot_lt : ybot < ytop := Finset.mem_range.mp hybot_mem.1
        have hybot_bdry : IsHorizBdry R ybot (x - 1) ∧ IsHorizBdry R ybot x := hybot_mem.2
        have hybot_max : ∀ y, ybot < y → y < ytop → ¬ (IsHorizBdry R y (x - 1) ∧ IsHorizBdry R y x) := by
          intro y h1 h2 hbd
          have hmem : y ∈ Yset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2, hbd⟩
          have hle := Finset.le_max' Yset y hmem
          omega
        -- Helper: no square at column c crosses a horizontal boundary at y
        have hno_cross : ∀ {q : ℕ × ℕ × ℕ} (_ : q ∈ R.squares) {c y : ℕ},
            q.1 ≤ c → c < q.1 + q.2.2 → IsHorizBdry R y c → ¬ (q.2.1 < y ∧ y < q.2.1 + q.2.2) := by
          intro q hq c y hc1 hc2 hbd ⟨hlt1, hlt2⟩
          rcases hbd.2 with rfl | rfl | ⟨_, _, hne⟩
          · omega
          · have := R.hBound q hq; omega
          · have h1 : sqOfCell R c (y - 1) = q :=
              sqOfCell_eq_of_mem R hq (mem_cellSet.mpr ⟨hc1, hc2, by omega, by omega⟩)
            have h2 : sqOfCell R c y = q :=
              sqOfCell_eq_of_mem R hq (mem_cellSet.mpr ⟨hc1, hc2, by omega, by omega⟩)
            exact hne (h1.trans h2.symm)
        -- Define the φ-invariant strip S!
        let S : Set (Fin (2 * (n + 1))) := fun d =>
          (∃ k : Fin n, d = botDart k ∧ (sqOf R k).1 + (sqOf R k).2.2 = x ∧
            ybot ≤ (sqOf R k).2.1 ∧ (sqOf R k).2.1 + (sqOf R k).2.2 ≤ ytop) ∨
          (∃ k : Fin n, d = topDart k ∧ (sqOf R k).1 = x ∧
            ybot ≤ (sqOf R k).2.1 ∧ (sqOf R k).2.1 + (sqOf R k).2.2 ≤ ytop)
        have hS_inv : ∀ d ∈ S, φ d ∈ S := by
          intro d hd
          rcases hd with ⟨k, rfl, hxr, hy1, hy2⟩ | ⟨k, rfl, hx, hy1, hy2⟩
          · -- botDart k
            have hq := sqOf_mem R k; have hp := R.hPos _ hq
            have hs := topSeg_spec R hq
            by_cases htop_eq : (sqOf R k).2.1 + (sqOf R k).2.2 = ytop
            · -- At ytop: both sides have horiz bdry, so x < (topSeg q).b!
              have hlt_b : (sqOf R k).1 + (sqOf R k).2.2 < (topSeg R (sqOf R k)).b := by
                by_contra hge
                have hbe : (topSeg R (sqOf R k)).b = x := by omega
                rcases (topSeg R (sqOf R k)).hright with hW | hnot
                · omega
                · exact hnot (by rw [hs.1, htop_eq, hbe]; exact hytop_bdry.2)
              obtain ⟨k', hk', ht', hx'⟩ := sigmaFun_topDart_right R k hlt_b
              have hstep : φ (botDart k) = topDart k' := by
                rw [show φ = dartSigma R * dartAlpha n from rfl, Equiv.Perm.mul_apply,
                  dartAlpha_botDart, dartSigma_apply]; exact hk'
              rw [hstep]
              refine Or.inr ⟨k', rfl, by omega, ?_, ?_⟩
              · have hq' := sqOf_mem R k'; have hp' := R.hPos _ hq'
                have hytop' : (sqOf R k').2.1 + (sqOf R k').2.2 = ytop := by
                  rw [← (topSeg_spec R hq').1, ht', hs.1, htop_eq]
                by_contra hlt; push Not at hlt
                exact hno_cross hq' (by omega) (by omega) hybot_bdry.2 ⟨hlt, by omega⟩
              · rw [← (topSeg_spec R (sqOf_mem R k')).1, ht', hs.1, htop_eq]
            · -- Strictly below ytop: cannot be a top-turn by maximality of ybot!
              have hlt_y : (sqOf R k).2.1 + (sqOf R k).2.2 < ytop := by omega
              have hgt_y : ybot < (sqOf R k).2.1 + (sqOf R k).2.2 := by omega
              have hnb : ¬ IsHorizBdry R ((sqOf R k).2.1 + (sqOf R k).2.2) x := fun h =>
                hybot_max _ hgt_y hlt_y
                  ⟨isHorizBdry_top R hq (by omega) (by omega), h⟩
              have hbe : (sqOf R k).1 + (sqOf R k).2.2 = (topSeg R (sqOf R k)).b := by
                by_contra hne
                have hlt : x < (topSeg R (sqOf R k)).b := by omega
                exact hnb (hs.1 ▸ (topSeg R (sqOf R k)).hbdry x (by omega) hlt)
              have hntop : topSeg R (sqOf R k) ≠ vTop R := by
                intro h; have hy := congr_arg HSeg.y h
                rw [hs.1] at hy; change _ = R.H at hy; have := R.hBound _ (sqOf_mem R k₁); omega
              obtain ⟨k', hk', hb', hxr'⟩ := sigmaFun_topDart_turn R k hntop hbe
              have hstep : φ (botDart k) = botDart k' := by
                rw [show φ = dartSigma R * dartAlpha n from rfl, Equiv.Perm.mul_apply,
                  dartAlpha_botDart, dartSigma_apply]; exact hk'
              rw [hstep]
              have hq' := sqOf_mem R k'; have hp' := R.hPos _ hq'
              have hybot' : (sqOf R k').2.1 = (sqOf R k).2.1 + (sqOf R k).2.2 := by
                rw [← (botSeg_spec R hq').1, hb', hs.1]
              refine Or.inl ⟨k', rfl, by omega, by omega, ?_⟩
              by_contra hgt; push Not at hgt
              exact hno_cross hq' (by omega) (by omega) hytop_bdry.1 ⟨by omega, hgt⟩
          · -- topDart k
            have hq := sqOf_mem R k; have hp := R.hPos _ hq
            have hs := botSeg_spec R hq
            by_cases hbot_eq : (sqOf R k).2.1 = ybot
            · have hgt_a : (botSeg R (sqOf R k)).a < (sqOf R k).1 := by
                by_contra hge
                have hae : (botSeg R (sqOf R k)).a = x := by omega
                rcases (botSeg R (sqOf R k)).hleft with h0 | hnot
                · omega
                · exact hnot (by rw [hs.1, hbot_eq, hae]; exact hybot_bdry.1)
              obtain ⟨k', hk', hb', hxr'⟩ := sigmaFun_botDart_left R k hgt_a
              have hstep : φ (topDart k) = botDart k' := by
                rw [show φ = dartSigma R * dartAlpha n from rfl, Equiv.Perm.mul_apply,
                  dartAlpha_topDart, dartSigma_apply]; exact hk'
              rw [hstep]
              have hq' := sqOf_mem R k'; have hp' := R.hPos _ hq'
              have hybot' : (sqOf R k').2.1 = ybot := by
                rw [← (botSeg_spec R hq').1, hb', hs.1, hbot_eq]
              refine Or.inl ⟨k', rfl, by omega, by omega, ?_⟩
              by_contra hgt; push Not at hgt
              exact hno_cross hq' (by omega) (by omega) hytop_bdry.1 ⟨by omega, hgt⟩
            · have hgt_y : ybot < (sqOf R k).2.1 := by omega
              have hlt_y : (sqOf R k).2.1 < ytop := by omega
              have hnb : ¬ IsHorizBdry R (sqOf R k).2.1 (x - 1) := fun h =>
                hybot_max _ hgt_y hlt_y ⟨h, isHorizBdry_bot R hq (by omega) (by omega)⟩
              have hae : (sqOf R k).1 = (botSeg R (sqOf R k)).a := by
                by_contra hne
                have hlt : (botSeg R (sqOf R k)).a ≤ x - 1 := by omega
                exact hnb (hs.1 ▸ (botSeg R (sqOf R k)).hbdry (x - 1) hlt (by omega))
              have hnbot : botSeg R (sqOf R k) ≠ vBot R := by
                intro h; have hy := congr_arg HSeg.y h
                rw [hs.1] at hy; change (sqOf R k).2.1 = 0 at hy; omega
              obtain ⟨k', hk', ht', hx'⟩ := sigmaFun_botDart_turn R k hnbot hae
              have hstep : φ (topDart k) = topDart k' := by
                rw [show φ = dartSigma R * dartAlpha n from rfl, Equiv.Perm.mul_apply,
                  dartAlpha_topDart, dartSigma_apply]; exact hk'
              rw [hstep]
              have hq' := sqOf_mem R k'; have hp' := R.hPos _ hq'
              have hytop' : (sqOf R k').2.1 + (sqOf R k').2.2 = (sqOf R k).2.1 := by
                rw [← (topSeg_spec R hq').1, ht', hs.1]
              refine Or.inr ⟨k', rfl, by omega, ?_, by omega⟩
              by_contra hlt; push Not at hlt
              exact hno_cross hq' (by omega) (by omega) hybot_bdry.2 ⟨hlt, by omega⟩
        have ht1_mem : botDart k₁ ∈ S := by
          refine Or.inl ⟨k₁, rfl, rfl, ?_, le_rfl⟩
          by_contra hlt; push Not at hlt
          exact hno_cross (sqOf_mem R k₁) (by have := R.hPos _ (sqOf_mem R k₁); omega)
            (by omega) hybot_bdry.1 ⟨hlt, hybot_lt⟩
        have ht2_mem := perm_invariant_orbit φ S hS_inv ht1_mem horb
        rcases ht2_mem with ⟨k₂', hk2', hxr2, hy12, hy22⟩ | ⟨k₂', hk2', _, _, _⟩
        · have hkeq : k₂' = k₂ := by
            ext; have := congr_arg Fin.val hk2'; simp [botDart] at this; omega
          subst k₂'
          have hytop2 : (sqOf R k₂).2.1 + (sqOf R k₂).2.2 = ytop := by
            by_contra hne
            have hlt : (sqOf R k₂).2.1 + (sqOf R k₂).2.2 < ytop := by omega
            have hgt : ybot < (sqOf R k₂).2.1 + (sqOf R k₂).2.2 := by
              have := R.hPos _ (sqOf_mem R k₂); omega
            have hs2 := topSeg_spec R (sqOf_mem R k₂)
            exact hybot_max _ hgt hlt
              ⟨isHorizBdry_top R (sqOf_mem R k₂) (by have := R.hPos _ (sqOf_mem R k₂); omega) (by omega),
               hs2.1 ▸ (topSeg R (sqOf R k₂)).hbdry x (by omega) (by omega)⟩
          have hcell1 : (x - 1, ytop - 1) ∈ cellSet (sqOf R k₁) :=
            mem_cellSet.mpr ⟨by have := R.hPos _ (sqOf_mem R k₁); omega, by omega,
              by have := R.hPos _ (sqOf_mem R k₁); omega, by omega⟩
          have hcell2 : (x - 1, ytop - 1) ∈ cellSet (sqOf R k₂) :=
            mem_cellSet.mpr ⟨by have := R.hPos _ (sqOf_mem R k₂); omega, by omega,
              by have := R.hPos _ (sqOf_mem R k₂); omega, by omega⟩
          have hsq : sqOf R k₁ = sqOf R k₂ :=
            (sqOfCell_eq_of_mem R (sqOf_mem R k₁) hcell1).symm.trans
              (sqOfCell_eq_of_mem R (sqOf_mem R k₂) hcell2)
          congr 1; exact (sqEquiv R).injective (Subtype.ext hsq)
        · have := congr_arg Fin.val hk2'; simp [botDart, topDart] at this; omega
  -- Step 3: Bijection between {d // IsTopTurn R d} and OrbitSet φ!
  let eF : {d : Fin (2 * (n + 1)) // IsTopTurn R d} ≃ OrbitSet φ :=
    Equiv.ofBijective (fun ⟨d, _⟩ => Quotient.mk (orbitSetoid φ) d)
      ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ h => Subtype.ext (huniq a b ha hb (Quotient.exact h)),
       fun f => by
         induction f using Quotient.ind with | _ d =>
         obtain ⟨t, ht, horb⟩ := hexist d
         exact ⟨⟨t, ht⟩, Quotient.sound ((sameOrbit_equivalence φ).symm horb)⟩⟩
  rw [numOrbits_dartSigma]
  unfold numOrbits
  rw [← Nat.card_congr eF, add_comm, card_topTurns R]

private noncomputable def rectLabeledMap {n : ℕ} (R : SquaredRect n) : LabeledMap (n + 1) where
  hm := Nat.succ_pos n
  α := dartAlpha n
  σ := dartSigma R
  α_invol := dartAlpha_invol n
  α_fpfree := dartAlpha_fpfree n
  connected := rect_connected R
  planar := rect_planar R

/-! ### Section 4: 3-connectedness and Patch-B avoidance -/

private lemma rect_vertex_adj_iff {n : ℕ} (R : SquaredRect n)
    (u v : Vertex (rectLabeledMap R)) :
    (underlyingGraph (rectLabeledMap R)).Adj u v ↔
      let I := orbitSigmaEquivHSeg R u
      let J := orbitSigmaEquivHSeg R v
      I ≠ J ∧ ((I = vBot R ∧ J = vTop R) ∨ (I = vTop R ∧ J = vBot R) ∨
        ∃ q ∈ R.squares, (botSeg R q = I ∧ topSeg R q = J) ∨ (topSeg R q = I ∧ botSeg R q = J)) := by
  let e := orbitSigmaEquivHSeg R
  have he : ∀ d, e (vertexOf (rectLabeledMap R) d) = dartSeg R d := fun _ => rfl
  constructor
  · rintro ⟨hne, d, rfl, rfl⟩
    refine ⟨fun h => hne (e.injective h), ?_⟩
    rw [he, he]
    change (dartSeg R d = vBot R ∧ dartSeg R (dartAlpha n d) = vTop R) ∨
      (dartSeg R d = vTop R ∧ dartSeg R (dartAlpha n d) = vBot R) ∨
      ∃ q ∈ R.squares, (botSeg R q = dartSeg R d ∧ topSeg R q = dartSeg R (dartAlpha n d)) ∨
        (topSeg R q = dartSeg R d ∧ botSeg R q = dartSeg R (dartAlpha n d))
    rcases dart_cases d with rfl | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left; rw [dartSeg_zero, dartAlpha_zero, dartSeg_one]; exact ⟨rfl, rfl⟩
    · right; left; rw [dartSeg_one, dartAlpha_one, dartSeg_zero]; exact ⟨rfl, rfl⟩
    · right; right; refine ⟨sqOf R k, sqOf_mem R k, Or.inl ?_⟩
      rw [dartSeg_botDart, dartAlpha_botDart, dartSeg_topDart]; exact ⟨rfl, rfl⟩
    · right; right; refine ⟨sqOf R k, sqOf_mem R k, Or.inr ?_⟩
      rw [dartSeg_topDart, dartAlpha_topDart, dartSeg_botDart]; exact ⟨rfl, rfl⟩
  · rintro ⟨hne, h⟩
    refine ⟨fun huv => hne (congr_arg e huv), ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨q, hq, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · refine ⟨⟨0, by omega⟩, e.injective ?_, e.injective ?_⟩
      · rw [he, dartSeg_zero, h1]
      · rw [he, show (rectLabeledMap R).α ⟨0, by omega⟩ = dartAlpha n ⟨0, by omega⟩ from rfl,
          dartAlpha_zero, dartSeg_one, h2]
    · refine ⟨⟨1, by omega⟩, e.injective ?_, e.injective ?_⟩
      · rw [he, dartSeg_one, h1]
      · rw [he, show (rectLabeledMap R).α ⟨1, by omega⟩ = dartAlpha n ⟨1, by omega⟩ from rfl,
          dartAlpha_one, dartSeg_zero, h2]
    · refine ⟨botDart (idxOfSq R hq), e.injective ?_, e.injective ?_⟩
      · rw [he, dartSeg_botDart, sqOf_idxOfSq, h1]
      · rw [he, show (rectLabeledMap R).α (botDart (idxOfSq R hq)) = dartAlpha n (botDart (idxOfSq R hq)) from rfl,
          dartAlpha_botDart, dartSeg_topDart, sqOf_idxOfSq, h2]
    · refine ⟨topDart (idxOfSq R hq), e.injective ?_, e.injective ?_⟩
      · rw [he, dartSeg_topDart, sqOf_idxOfSq, h1]
      · rw [he, show (rectLabeledMap R).α (topDart (idxOfSq R hq)) = dartAlpha n (topDart (idxOfSq R hq)) from rfl,
          dartAlpha_topDart, dartSeg_botDart, sqOf_idxOfSq, h2]

private lemma rect_no_full_height_sq {n : ℕ} (hn : 3 ≤ n) (R : SquaredRect n)
    {q : ℕ × ℕ × ℕ} (hq : q ∈ R.squares) :
    ¬ (botSeg R q = vBot R ∧ topSeg R q = vTop R) := by
  classical
  rintro ⟨hbot, htop⟩
  have hqy : q.2.1 = 0 := by rw [← (botSeg_spec R hq).1, hbot]; rfl
  have hqs : q.2.2 = R.H := by
    have := (topSeg_spec R hq).1; rw [htop] at this; change R.H = q.2.1 + q.2.2 at this; omega
  let TL := R.squares.filter (fun p => p.1 < q.1)
  let TR := R.squares.filter (fun p => q.1 + q.2.2 ≤ p.1)
  have hsplit : ∀ p ∈ R.squares, p ≠ q → p ∈ TL ∨ p ∈ TR := by
    intro p hp hne
    have hpb := R.hBound p hp; have hpp := R.hPos p hp
    rcases R.hDisj p hp q hq hne with h | h | h | h
    · left; exact Finset.mem_filter.mpr ⟨hp, by omega⟩
    · right; exact Finset.mem_filter.mpr ⟨hp, h⟩
    · omega
    · omega
  have hTL_bound : ∀ p ∈ TL, 0 ≤ p.1 ∧ p.1 + p.2.2 ≤ q.1 ∧ 0 ≤ p.2.1 ∧ p.2.1 + p.2.2 ≤ R.H := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hne : p ≠ q := by intro h; rw [h] at hp; omega
    have hpb := R.hBound p hp.1; have hpp := R.hPos p hp.1
    rcases R.hDisj p hp.1 q hq hne with h | h | h | h <;> omega
  have hTR_bound : ∀ p ∈ TR, q.1 + q.2.2 ≤ p.1 ∧ p.1 + p.2.2 ≤ R.W ∧ 0 ≤ p.2.1 ∧ p.2.1 + p.2.2 ≤ R.H := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hpb := R.hBound p hp.1; omega
  have hdisj_LR : Disjoint TL TR := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    rw [Finset.mem_filter] at hp1 hp2; omega
  have hunion_LR : TL ∪ TR = R.squares.erase q := by
    ext p
    simp only [Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro (hp | hp)
      · rw [Finset.mem_filter] at hp; exact ⟨by intro h; rw [h] at hp; omega, hp.1⟩
      · rw [Finset.mem_filter] at hp; have := R.hPos q hq; exact ⟨by intro h; rw [h] at hp; omega, hp.1⟩
    · rintro ⟨hne, hp⟩; exact hsplit p hp hne
  have hcards : TL.card + TR.card = n - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj_LR, hunion_LR, Finset.card_erase_of_mem hq, R.hCard]
  -- Area of TL = q.1 * R.H and area of TR = (R.W - (q.1 + q.2.2)) * R.H
  have harea_L : ∑ p ∈ TL, p.2.2 ^ 2 = q.1 * R.H := by
    have hbi : TL.biUnion cellSet = Finset.Ico 0 q.1 ×ˢ Finset.Ico 0 R.H := by
      ext ⟨i, j⟩
      simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_Ico, zero_le, true_and, mem_cellSet]
      constructor
      · rintro ⟨p, hp, h1, h2, h3, h4⟩
        have hb := hTL_bound p hp; omega
      · rintro ⟨hi, hj⟩
        have hqb := R.hBound q hq
        have hiW : i < R.W := by omega
        have hp_mem : sqOfCell R i j ∈ R.squares := sqOfCell_mem R hiW hj
        have hcp := mem_cellSet.mp (mem_cellSet_sqOfCell R hiW hj)
        refine ⟨sqOfCell R i j, Finset.mem_filter.mpr ⟨hp_mem, by omega⟩, hcp⟩
    have hcard := congr_arg Finset.card hbi
    rw [Finset.card_biUnion (fun a ha b hb hne => cellSet_disjoint R (Finset.mem_filter.mp ha).1
      (Finset.mem_filter.mp hb).1 hne), Finset.card_product, Nat.card_Ico, Nat.card_Ico] at hcard
    simpa [card_cellSet] using hcard
  have harea_R : ∑ p ∈ TR, p.2.2 ^ 2 = (R.W - (q.1 + q.2.2)) * R.H := by
    have hbi : TR.biUnion cellSet = Finset.Ico (q.1 + q.2.2) R.W ×ˢ Finset.Ico 0 R.H := by
      ext ⟨i, j⟩
      simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_Ico, zero_le, true_and, mem_cellSet]
      constructor
      · rintro ⟨p, hp, h1, h2, h3, h4⟩
        have hb := hTR_bound p hp; omega
      · rintro ⟨⟨hi1, hi2⟩, hj⟩
        have hp_mem : sqOfCell R i j ∈ R.squares := sqOfCell_mem R hi2 hj
        have hcp := mem_cellSet.mp (mem_cellSet_sqOfCell R hi2 hj)
        have hne : sqOfCell R i j ≠ q := by intro h; rw [h] at hcp; omega
        have hp_in : sqOfCell R i j ∈ TR := by
          rcases hsplit _ hp_mem hne with hL | hR
          · have hb := hTL_bound _ hL; omega
          · exact hR
        exact ⟨sqOfCell R i j, hp_in, hcp⟩
    have hcard := congr_arg Finset.card hbi
    rw [Finset.card_biUnion (fun a ha b hb hne => cellSet_disjoint R (Finset.mem_filter.mp ha).1
      (Finset.mem_filter.mp hb).1 hne), Finset.card_product, Nat.card_Ico, Nat.card_Ico] at hcard
    simpa [card_cellSet] using hcard
  by_cases hL2 : 2 ≤ TL.card
  · have hlt := R.hSimple TL (Finset.filter_subset _ _) hL2 (by omega) 0 q.1 0 R.H hTL_bound
    simp only [Nat.sub_zero] at hlt; omega
  · by_cases hR2 : 2 ≤ TR.card
    · have hlt := R.hSimple TR (Finset.filter_subset _ _) hR2 (by omega) (q.1 + q.2.2) R.W 0 R.H hTR_bound
      simp only [Nat.sub_zero] at hlt; omega
    · have hL1 : TL.card = 1 := by omega
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hL1
      have hp_in : p ∈ TL := by rw [hp_eq]; exact Finset.mem_singleton_self p
      have hp_sq : p ∈ R.squares := (Finset.mem_filter.mp hp_in).1
      have hp_ne : p ≠ q := by intro h; rw [h] at hp_in; exact lt_irrefl _ (Finset.mem_filter.mp hp_in).2
      rw [hp_eq, Finset.sum_singleton] at harea_L
      have hpb := hTL_bound p hp_in
      have hpp := R.hPos p hp_sq
      -- p.2.2 ≤ q.1 and p.2.2 ≤ R.H and p.2.2^2 = q.1 * R.H forces p.2.2 = R.H = q.2.2!
      have hps : p.2.2 = R.H := by nlinarith
      exact hp_ne (R.hPerfect p hp_sq q hq (by omega))

private lemma rect_isThreeConnected {n : ℕ} (hn : 3 ≤ n) (R : SquaredRect n) :
    IsThreeConnected (rectLabeledMap R) := by
  classical
  let M := rectLabeledMap R
  let e : Vertex (rectLabeledMap R) ≃ HSeg R := orbitSigmaEquivHSeg R
  have he : ∀ d, e (vertexOf M d) = dartSeg R d := fun _ => rfl
  -- Step 1: No loops
  have hnl : ∀ d : Fin (2 * (n + 1)), vertexOf M d ≠ vertexOf M (M.α d) := by
    intro d h
    have hseg : dartSeg R d = dartSeg R (dartAlpha n d) := congr_arg e h
    rcases dart_cases d with rfl | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [dartSeg_zero, dartAlpha_zero, dartSeg_one] at hseg; exact vBot_ne_vTop R hseg
    · rw [dartSeg_one, dartAlpha_one, dartSeg_zero] at hseg; exact (vBot_ne_vTop R).symm hseg
    · rw [dartSeg_botDart, dartAlpha_botDart, dartSeg_topDart] at hseg
      exact botSeg_ne_topSeg R (sqOf_mem R k) hseg
    · rw [dartSeg_topDart, dartAlpha_topDart, dartSeg_botDart] at hseg
      exact (botSeg_ne_topSeg R (sqOf_mem R k)).symm hseg
  -- Step 2: No parallel edges
  have hnp : ∀ d₁ d₂ : Fin (2 * (n + 1)),
      vertexOf M d₁ = vertexOf M d₂ → vertexOf M (M.α d₁) = vertexOf M (M.α d₂) → d₁ = d₂ := by
    have hup : ∀ d₁ d₂ : Fin (2 * (n + 1)),
        dartSeg R d₁ = dartSeg R d₂ → dartSeg R (dartAlpha n d₁) = dartSeg R (dartAlpha n d₂) →
        (dartSeg R d₁).y < (dartSeg R (dartAlpha n d₁)).y → d₁ = d₂ := by
      intro d₁ d₂ hs1 hs2 hlt1
      have hlt2 : (dartSeg R d₂).y < (dartSeg R (dartAlpha n d₂)).y := by rwa [← hs1, ← hs2]
      have hup_cases : ∀ d, (dartSeg R d).y < (dartSeg R (dartAlpha n d)).y →
          d = ⟨0, Nat.mul_pos (by decide) (Nat.succ_pos n)⟩ ∨ ∃ k : Fin n, d = botDart k := fun d hlt => by
        rcases dart_cases d with rfl | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact Or.inl rfl
        · rw [dartSeg_one, dartAlpha_one, dartSeg_zero] at hlt; change R.H < 0 at hlt; omega
        · exact Or.inr ⟨k, rfl⟩
        · rw [dartSeg_topDart, dartAlpha_topDart, dartSeg_botDart, (topSeg_spec R (sqOf_mem R k)).1,
            (botSeg_spec R (sqOf_mem R k)).1] at hlt; omega
      rcases hup_cases d₁ hlt1 with rfl | ⟨k₁, rfl⟩ <;> rcases hup_cases d₂ hlt2 with rfl | ⟨k₂, rfl⟩
      · rfl
      · rw [dartSeg_zero, dartSeg_botDart] at hs1; rw [dartAlpha_zero, dartAlpha_botDart, dartSeg_one, dartSeg_topDart] at hs2
        exact absurd ⟨hs1.symm, hs2.symm⟩ (rect_no_full_height_sq hn R (sqOf_mem R k₂))
      · rw [dartSeg_botDart, dartSeg_zero] at hs1; rw [dartAlpha_botDart, dartAlpha_zero, dartSeg_topDart, dartSeg_one] at hs2
        exact absurd ⟨hs1, hs2⟩ (rect_no_full_height_sq hn R (sqOf_mem R k₁))
      · rw [dartSeg_botDart, dartSeg_botDart] at hs1; rw [dartAlpha_botDart, dartAlpha_botDart, dartSeg_topDart, dartSeg_topDart] at hs2
        have h1b := (botSeg_spec R (sqOf_mem R k₁)).1; have h1t := (topSeg_spec R (sqOf_mem R k₁)).1
        have h2b := (botSeg_spec R (sqOf_mem R k₂)).1; have h2t := (topSeg_spec R (sqOf_mem R k₂)).1
        have hy1 : (sqOf R k₁).2.1 = (sqOf R k₂).2.1 := by rw [← h1b, ← h2b, hs1]
        have hy2 : (sqOf R k₁).2.1 + (sqOf R k₁).2.2 = (sqOf R k₂).2.1 + (sqOf R k₂).2.2 := by rw [← h1t, ← h2t, hs2]
        have hsq := R.hPerfect (sqOf R k₁) (sqOf_mem R k₁) (sqOf R k₂) (sqOf_mem R k₂) (by omega)
        congr 1; exact (sqEquiv R).injective (Subtype.ext hsq)
    intro d₁ d₂ h1 h2
    have hs1 : dartSeg R d₁ = dartSeg R d₂ := congr_arg e h1
    have hs2 : dartSeg R (dartAlpha n d₁) = dartSeg R (dartAlpha n d₂) := congr_arg e h2
    by_cases hlt : (dartSeg R d₁).y < (dartSeg R (dartAlpha n d₁)).y
    · exact hup d₁ d₂ hs1 hs2 hlt
    · have hgt : (dartSeg R (dartAlpha n d₁)).y < (dartSeg R d₁).y := by
        rcases dart_cases d₁ with rfl | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
        · rw [dartSeg_zero, dartAlpha_zero, dartSeg_one] at hlt; change ¬ 0 < R.H at hlt; have := R.hH; omega
        · rw [dartSeg_one, dartAlpha_one, dartSeg_zero]; exact R.hH
        · rw [dartSeg_botDart, dartAlpha_botDart, dartSeg_topDart, (botSeg_spec R (sqOf_mem R k)).1,
            (topSeg_spec R (sqOf_mem R k)).1] at hlt; have := R.hPos _ (sqOf_mem R k); omega
        · rw [dartSeg_topDart, dartAlpha_topDart, dartSeg_botDart, (botSeg_spec R (sqOf_mem R k)).1,
            (topSeg_spec R (sqOf_mem R k)).1]; have := R.hPos _ (sqOf_mem R k); omega
      exact (dartAlpha n).injective (hup (dartAlpha n d₁) (dartAlpha n d₂) hs2
        (by simpa [dartAlpha_invol] using hs1) (by simpa [dartAlpha_invol] using hgt))
  -- Step 3: 4 ≤ numOrbits M.σ
  have : Finite (HSeg R) := hseg_finite R
  have h4 : 4 ≤ numOrbits M.σ := by
    have : Finite (Vertex M) := Finite.of_equiv _ e.symm
    let f : Fin (2 * (n + 1)) → {p : Vertex M × Vertex M // p.1 ≠ p.2} :=
      fun d => ⟨(vertexOf M d, vertexOf M (M.α d)), hnl d⟩
    have hf : Function.Injective f := fun a b h => by
      have hp := congr_arg Subtype.val h
      exact hnp a b (congr_arg Prod.fst hp) (congr_arg Prod.snd hp)
    have hcard_le := Nat.card_le_card_of_injective f hf
    have hcard_fin : Nat.card (Fin (2 * (n + 1))) = 2 * (n + 1) := by simp
    rw [hcard_fin] at hcard_le
    -- Since diag has card V, card {p | p.1 ≠ p.2} + V = V * V
    have hdiag : Nat.card {p : Vertex M × Vertex M // p.1 ≠ p.2} + numOrbits M.σ =
        numOrbits M.σ * numOrbits M.σ := by
      let eD : Vertex M × Vertex M ≃ Vertex M ⊕ {p : Vertex M × Vertex M // p.1 ≠ p.2} :=
        { toFun := fun p => if h : p.1 = p.2 then Sum.inl p.1 else Sum.inr ⟨p, h⟩
          invFun := fun | Sum.inl v => (v, v) | Sum.inr ⟨p, _⟩ => p
          left_inv := fun ⟨a, b⟩ => by by_cases h : a = b <;> simp [h]
          right_inv := fun x => by
            cases x with
            | inl v => simp
            | inr s => rcases s with ⟨⟨a, b⟩, hab⟩; simp [hab] }
      have hcongr := Nat.card_congr eD
      rw [Nat.card_prod, Nat.card_sum] at hcongr
      change numOrbits M.σ * numOrbits M.σ = numOrbits M.σ + Nat.card {p : Vertex M × Vertex M // p.1 ≠ p.2} at hcongr
      omega
    -- If V ≤ 3, V*(V-1) ≤ 6 < 8 ≤ 2*(n+1)!
    by_contra hlt
    have hV3 : numOrbits M.σ ≤ 3 := by omega
    nlinarith
  -- Step 4: 3-connectedness via Fin W × Fin H grid column invariance!
  refine ⟨h4, hnl, hnp, fun u v => ?_⟩
  let U := e u
  let V := e v
  -- Nonempty surviving set since |V| ≥ 4!
  have hnonempty : Nonempty {w : Vertex M // w ≠ u ∧ w ≠ v} := by
    by_contra hemp
    have hall : ∀ w : Vertex M, w = u ∨ w = v := fun w => by
      by_contra h; push Not at h; exact hemp ⟨⟨w, h⟩⟩
    have hle2 : numOrbits M.σ ≤ 2 := by
      have hcard : Nat.card (Vertex M) ≤ 2 := by
        let f' : Vertex M → Bool := fun w => if w = u then false else true
        have hinj : Function.Injective f' := by
          intro a b hab
          by_cases h : a = b
          · exact h
          · rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl
            · exact absurd rfl h
            · simp [f', Ne.symm h] at hab
            · simp [f', h] at hab
            · exact absurd rfl h
        have := Nat.card_le_card_of_injective f' hinj
        simpa using this
      exact hcard
    omega
  refine { preconnected := ?_, nonempty := hnonempty }
  by_contra hnot
  unfold SimpleGraph.Preconnected at hnot
  push Not at hnot
  obtain ⟨w₁, w₂, hnreach⟩ := hnot
  -- Let C be the connected component of w₁ in G \ {u, v} (or of w₂, whichever avoids {vBot, vTop}!)
  let Gsub := (underlyingGraph (rectLabeledMap R)).induce {w : Vertex (rectLabeledMap R) | w ≠ u ∧ w ≠ v}
  have hroot_adj : (underlyingGraph (rectLabeledMap R)).Adj (e.symm (vBot R)) (e.symm (vTop R)) := by
    rw [rect_vertex_adj_iff]
    have he1 : orbitSigmaEquivHSeg R (e.symm (vBot R)) = vBot R := e.apply_symm_apply _
    have he2 : orbitSigmaEquivHSeg R (e.symm (vTop R)) = vTop R := e.apply_symm_apply _
    simp [he1, he2, vBot_ne_vTop R]
  -- Pick a vertex w0 ∈ {w₁, w₂} whose component C_set in HSeg R avoids BOTH vBot R and vTop R!
  have hex_comp : ∃ C : Set (HSeg R), C.Nonempty ∧
      (∀ I ∈ C, I ≠ U ∧ I ≠ V ∧ I ≠ vBot R ∧ I ≠ vTop R) ∧
      (∃ I₀ : HSeg R, I₀ ∉ C ∧ I₀ ≠ U ∧ I₀ ≠ V) ∧
      (∀ I ∈ C, ∀ J : HSeg R, J ≠ U → J ≠ V →
        (∃ q ∈ R.squares, (botSeg R q = I ∧ topSeg R q = J) ∨ (topSeg R q = I ∧ botSeg R q = J)) →
        J ∈ C) := by
    let C₁ : Set (HSeg R) := fun I => ∃ hw : e.symm I ≠ u ∧ e.symm I ≠ v, Gsub.Reachable w₁ ⟨e.symm I, hw⟩
    let C₂ : Set (HSeg R) := fun I => ∃ hw : e.symm I ≠ u ∧ e.symm I ≠ v, Gsub.Reachable w₂ ⟨e.symm I, hw⟩
    have hdisj_C : ∀ I, ¬ (I ∈ C₁ ∧ I ∈ C₂) := by
      rintro I ⟨⟨hw, hr1⟩, ⟨_, hr2⟩⟩
      exact hnreach (hr1.trans hr2.symm)
    have hclosed : ∀ (w₀ : {w : Vertex (rectLabeledMap R) // w ≠ u ∧ w ≠ v}),
        ∀ I, (∃ hw : e.symm I ≠ u ∧ e.symm I ≠ v, Gsub.Reachable w₀ ⟨e.symm I, hw⟩) →
        ∀ J : HSeg R, J ≠ U → J ≠ V →
        (∃ q ∈ R.squares, (botSeg R q = I ∧ topSeg R q = J) ∨ (topSeg R q = I ∧ botSeg R q = J)) →
        ∃ hw' : e.symm J ≠ u ∧ e.symm J ≠ v, Gsub.Reachable w₀ ⟨e.symm J, hw'⟩ := by
      rintro w₀ I ⟨hw, hr⟩ J hJU hJV hq
      have hw' : e.symm J ≠ u ∧ e.symm J ≠ v :=
        ⟨fun h => hJU (by change J = e u; rw [← h, e.apply_symm_apply]),
         fun h => hJV (by change J = e v; rw [← h, e.apply_symm_apply])⟩
      refine ⟨hw', hr.trans (SimpleGraph.Adj.reachable ?_)⟩
      change (underlyingGraph (rectLabeledMap R)).Adj (e.symm I) (e.symm J)
      rw [rect_vertex_adj_iff]
      have heI : orbitSigmaEquivHSeg R (e.symm I) = I := e.apply_symm_apply I
      have heJ : orbitSigmaEquivHSeg R (e.symm J) = J := e.apply_symm_apply J
      simp only [heI, heJ]
      rcases hq with ⟨q, hqm, ⟨hb, ht⟩ | ⟨ht, hb⟩⟩
      · exact ⟨by rw [← hb, ← ht]; exact botSeg_ne_topSeg R hqm, Or.inr (Or.inr ⟨q, hqm, Or.inl ⟨hb, ht⟩⟩)⟩
      · exact ⟨by rw [← hb, ← ht]; exact (botSeg_ne_topSeg R hqm).symm, Or.inr (Or.inr ⟨q, hqm, Or.inr ⟨ht, hb⟩⟩)⟩
    have hroot_same : ∀ (w₀ : {w : Vertex (rectLabeledMap R) // w ≠ u ∧ w ≠ v}),
        (∃ hw, Gsub.Reachable w₀ ⟨e.symm (vBot R), hw⟩) →
        vTop R ≠ U → vTop R ≠ V →
        (∃ hw, Gsub.Reachable w₀ ⟨e.symm (vTop R), hw⟩) := by
      rintro w₀ ⟨hw, hr⟩ hTU hTV
      have hw' : e.symm (vTop R) ≠ u ∧ e.symm (vTop R) ≠ v :=
        ⟨fun h => hTU (by change vTop R = e u; rw [← h, e.apply_symm_apply]),
         fun h => hTV (by change vTop R = e v; rw [← h, e.apply_symm_apply])⟩
      exact ⟨hw', hr.trans (SimpleGraph.Adj.reachable hroot_adj)⟩
    have hw1_in : e w₁.1 ∈ C₁ := by
      have hw1 : e.symm (e w₁.1) ≠ u ∧ e.symm (e w₁.1) ≠ v := by rw [e.symm_apply_apply]; exact w₁.2
      refine ⟨hw1, ?_⟩
      have heq : (⟨e.symm (e w₁.1), hw1⟩ : {w : Vertex (rectLabeledMap R) // w ≠ u ∧ w ≠ v}) = w₁ :=
        Subtype.ext (e.symm_apply_apply w₁.1)
      rw [heq]
    have hw2_in : e w₂.1 ∈ C₂ := by
      have hw2 : e.symm (e w₂.1) ≠ u ∧ e.symm (e w₂.1) ≠ v := by rw [e.symm_apply_apply]; exact w₂.2
      refine ⟨hw2, ?_⟩
      have heq : (⟨e.symm (e w₂.1), hw2⟩ : {w : Vertex (rectLabeledMap R) // w ≠ u ∧ w ≠ v}) = w₂ :=
        Subtype.ext (e.symm_apply_apply w₂.1)
      rw [heq]
    by_cases h1 : vBot R ∉ C₁ ∧ vTop R ∉ C₁
    · refine ⟨C₁, ⟨e w₁.1, hw1_in⟩,
        fun I ⟨hw, _⟩ => ⟨fun h => hw.1 (e.injective (by simpa [U] using h)),
          fun h => hw.2 (e.injective (by simpa [V] using h)),
          fun h => h1.1 (h ▸ ⟨hw, by assumption⟩), fun h => h1.2 (h ▸ ⟨hw, by assumption⟩)⟩,
        ⟨e w₂.1, fun h => hdisj_C (e w₂.1) ⟨h, hw2_in⟩,
          fun h => w₂.2.1 (e.injective (by simpa [U] using h)),
          fun h => w₂.2.2 (e.injective (by simpa [V] using h))⟩,
        fun I hI J hJU hJV hq => hclosed w₁ I hI J hJU hJV hq⟩
    · -- C₁ contains vBot or vTop, so C₂ contains NEITHER!
      have h2 : vBot R ∉ C₂ ∧ vTop R ∉ C₂ := by
        refine ⟨fun hb2 => ?_, fun ht2 => ?_⟩
        · rcases not_and_or.mp h1 with hb1 | ht1
          · exact hdisj_C (vBot R) ⟨not_not.mp hb1, hb2⟩
          · have ht1' : vTop R ∈ C₁ := not_not.mp ht1
            have ht2' : vTop R ∈ C₂ := hroot_same w₂ hb2
              (fun h => ht1'.1.1 (e.injective (by simpa [U] using h)))
              (fun h => ht1'.1.2 (e.injective (by simpa [V] using h)))
            exact hdisj_C (vTop R) ⟨ht1', ht2'⟩
        · rcases not_and_or.mp h1 with hb1 | ht1
          · have hb1' : vBot R ∈ C₁ := not_not.mp hb1
            have hb2' : vBot R ∈ C₂ := by
              obtain ⟨hw, hr⟩ := ht2
              have hw' : e.symm (vBot R) ≠ u ∧ e.symm (vBot R) ≠ v := hb1'.1
              exact ⟨hw', hr.trans (SimpleGraph.Adj.reachable hroot_adj.symm)⟩
            exact hdisj_C (vBot R) ⟨hb1', hb2'⟩
          · exact hdisj_C (vTop R) ⟨not_not.mp ht1, ht2⟩
      refine ⟨C₂, ⟨e w₂.1, hw2_in⟩,
        fun I ⟨hw, _⟩ => ⟨fun h => hw.1 (e.injective (by simpa [U] using h)),
          fun h => hw.2 (e.injective (by simpa [V] using h)),
          fun h => h2.1 (h ▸ ⟨hw, by assumption⟩), fun h => h2.2 (h ▸ ⟨hw, by assumption⟩)⟩,
        ⟨e w₁.1, fun h => hdisj_C (e w₁.1) ⟨hw1_in, h⟩,
          fun h => w₁.2.1 (e.injective (by simpa [U] using h)),
          fun h => w₁.2.2 (e.injective (by simpa [V] using h))⟩,
        fun I hI J hJU hJV hq => hclosed w₂ I hI J hJU hJV hq⟩
  obtain ⟨C, hC_ne, hC_prop, ⟨I₀, hI₀_not, hI₀_U, hI₀_V⟩, hC_closed⟩ := hex_comp
  -- Build a Finset of C using Finite (HSeg R)!
  let _ : Fintype (HSeg R) := Fintype.ofFinite (HSeg R)
  let Cf : Finset (HSeg R) := Finset.univ.filter (fun I => I ∈ C)
  have hCf_ne : Cf.Nonempty := by
    obtain ⟨I, hI⟩ := hC_ne; exact ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI⟩⟩
  obtain ⟨Imin, hImin_mem, hImin_le⟩ := Finset.exists_min_image Cf HSeg.y hCf_ne
  obtain ⟨Imax, hImax_mem, hImax_ge⟩ := Finset.exists_max_image Cf HSeg.y hCf_ne
  have hIminC : Imin ∈ C := (Finset.mem_filter.mp hImin_mem).2
  have hImaxC : Imax ∈ C := (Finset.mem_filter.mp hImax_mem).2
  -- Square below Imin has botSeg ∈ {U, V} with y < Imin.y
  have hlow := below_sq_at_left R (hC_prop Imin hIminC).2.2.1 le_rfl Imin.hab
  have hlow_in_UV : botSeg R (sqOfCell R Imin.a (Imin.y - 1)) = U ∨
      botSeg R (sqOfCell R Imin.a (Imin.y - 1)) = V := by
    by_contra hnot_uv
    push Not at hnot_uv
    have hmemC := hC_closed Imin hIminC _ hnot_uv.1 hnot_uv.2
      ⟨_, hlow.1, Or.inr ⟨hlow.2.1, rfl⟩⟩
    have hle := hImin_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmemC⟩)
    have h1 := (botSeg_spec R hlow.1).1; have hp := R.hPos _ hlow.1; have h2 := hlow.2.2.1
    omega
  -- Square above Imax has topSeg ∈ {U, V} with y > Imax.y
  have hhigh := above_sq_at_left R (hC_prop Imax hImaxC).2.2.2 le_rfl Imax.hab
  have hhigh_in_UV : topSeg R (sqOfCell R Imax.a Imax.y) = U ∨
      topSeg R (sqOfCell R Imax.a Imax.y) = V := by
    by_contra hnot_uv
    push Not at hnot_uv
    have hmemC := hC_closed Imax hImaxC _ hnot_uv.1 hnot_uv.2
      ⟨_, hhigh.1, Or.inl ⟨hhigh.2.1, rfl⟩⟩
    have hge := hImax_ge _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmemC⟩)
    have h1 := (topSeg_spec R hhigh.1).1; have hp := R.hPos _ hhigh.1; have h2 := hhigh.2.2.1
    omega
  let y0 := min U.y V.y
  let y1 := max U.y V.y
  have hC_strip : ∀ I ∈ C, y0 < I.y ∧ I.y < y1 := by
    intro I hI
    have hle := hImin_le I (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩)
    have hge := hImax_ge I (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩)
    have hlow_y : (botSeg R (sqOfCell R Imin.a (Imin.y - 1))).y < Imin.y := by
      have h1 := (botSeg_spec R hlow.1).1; have hp := R.hPos _ hlow.1; have h2 := hlow.2.2.1; omega
    have hhigh_y : Imax.y < (topSeg R (sqOfCell R Imax.a Imax.y)).y := by
      have h1 := (topSeg_spec R hhigh.1).1; have hp := R.hPos _ hhigh.1; have h2 := hhigh.2.2.1; omega
    have hy0_lt : y0 < Imin.y := by
      rcases hlow_in_UV with h | h <;> rw [h] at hlow_y <;> omega
    have hy1_gt : Imax.y < y1 := by
      rcases hhigh_in_UV with h | h <;> rw [h] at hhigh_y <;> omega
    omega
  have hy01 : y0 < y1 := by
    have := hC_strip Imin hIminC; omega
  have hUV_y : ∀ I : HSeg R, y0 < I.y → I.y < y1 → I ≠ U ∧ I ≠ V := by
    intro I h1 h2; refine ⟨fun h => ?_, fun h => ?_⟩ <;> subst h <;> omega
  -- Define T = squares incident to C!
  let T : Finset (ℕ × ℕ × ℕ) := R.squares.filter (fun q => botSeg R q ∈ C ∨ topSeg R q ∈ C)
  have hT_sub : T ⊆ R.squares := Finset.filter_subset _ _
  have hT_y : ∀ q ∈ T, y0 ≤ q.2.1 ∧ q.2.1 + q.2.2 ≤ y1 := by
    intro q hq
    rw [Finset.mem_filter] at hq
    have hbs := (botSeg_spec R hq.1).1; have hts := (topSeg_spec R hq.1).1
    rcases hq.2 with hb | ht
    · have h1 := hC_strip _ hb
      have ht_le : (topSeg R q).y ≤ y1 := by
        by_cases htu : topSeg R q = U ∨ topSeg R q = V
        · rcases htu with h | h <;> rw [h] <;> omega
        · push Not at htu
          have htC := hC_closed _ hb _ htu.1 htu.2 ⟨q, hq.1, Or.inl ⟨rfl, rfl⟩⟩
          exact le_of_lt (hC_strip _ htC).2
      omega
    · have h2 := hC_strip _ ht
      have hb_ge : y0 ≤ (botSeg R q).y := by
        by_cases hbu : botSeg R q = U ∨ botSeg R q = V
        · rcases hbu with h | h <;> rw [h] <;> omega
        · push Not at hbu
          have hbC := hC_closed _ ht _ hbu.1 hbu.2 ⟨q, hq.1, Or.inr ⟨rfl, rfl⟩⟩
          exact le_of_lt (hC_strip _ hbC).1
      omega
  have hT_lt_n : T.card < n := by
    -- Pick a square incident to I₀ (exists since I₀ is either ≠ vTop or ≠ vBot); it's NOT in T!
    have hex_out : ∃ q ∈ R.squares, q ∉ T := by
      by_cases htop0 : I₀ = vTop R
      · have hs := below_sq_at_left R (htop0.symm ▸ (vBot_ne_vTop R).symm) le_rfl I₀.hab
        refine ⟨_, hs.1, fun hmem => ?_⟩
        rw [Finset.mem_filter] at hmem
        rcases hmem.2 with hb | ht
        · exact hI₀_not (hC_closed _ hb I₀ hI₀_U hI₀_V ⟨_, hs.1, Or.inl ⟨rfl, hs.2.1⟩⟩)
        · exact hI₀_not (hs.2.1 ▸ ht)
      · have hs := above_sq_at_left R htop0 le_rfl I₀.hab
        refine ⟨_, hs.1, fun hmem => ?_⟩
        rw [Finset.mem_filter] at hmem
        rcases hmem.2 with hb | ht
        · exact hI₀_not (hs.2.1 ▸ hb)
        · exact hI₀_not (hC_closed _ ht I₀ hI₀_U hI₀_V ⟨_, hs.1, Or.inr ⟨rfl, hs.2.1⟩⟩)
    obtain ⟨qout, hqout_sq, hqout_not⟩ := hex_out
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hT_sub, fun h => hqout_not (h ▸ hqout_sq)⟩)
    rwa [R.hCard] at hlt
  -- Column invariance: for i < R.W and y0 ≤ j < y1 - 1, sqOfCell R i j ∈ T ↔ sqOfCell R i (j + 1) ∈ T!
  have hcol_step : ∀ (i j : ℕ), i < R.W → y0 ≤ j → j + 1 < y1 →
      (sqOfCell R i j ∈ T ↔ sqOfCell R i (j + 1) ∈ T) := by
    intro i j hi hj1 hj2
    have hy1_le : y1 ≤ R.H := max_le U.hy V.hy
    by_cases heq : sqOfCell R i j = sqOfCell R i (j + 1)
    · rw [heq]
    · have hbd : IsHorizBdry R (j + 1) i := ⟨hi, Or.inr (Or.inr ⟨by omega, by omega, by simpa using heq⟩)⟩
      set I := hsegOf R (j + 1) i (by omega) hbd with hI_def
      have hIs := hsegOf_spec R (y := j + 1) (i := i) (by omega) hbd
      rw [← hI_def] at hIs
      have hI_UV := hUV_y I (by omega) (by omega)
      have hI_nbot : I ≠ vBot R := fun h => by have := congr_arg HSeg.y h; rw [hIs.1] at this; change j + 1 = 0 at this; omega
      have hI_ntop : I ≠ vTop R := fun h => by have := congr_arg HSeg.y h; rw [hIs.1] at this; change j + 1 = R.H at this; omega
      have hbelow := below_sq_at_left R hI_nbot hIs.2.1 hIs.2.2
      have habove := above_sq_at_left R hI_ntop hIs.2.1 hIs.2.2
      have hq1_top : topSeg R (sqOfCell R i j) = I := by
        have : sqOfCell R i (I.y - 1) = sqOfCell R i j := by rw [hIs.1]; simp
        rw [← this]; exact hbelow.2.1
      have hq2_bot : botSeg R (sqOfCell R i (j + 1)) = I := by
        have : sqOfCell R i I.y = sqOfCell R i (j + 1) := by rw [hIs.1]
        rw [← this]; exact habove.2.1
      have hq1_sq : sqOfCell R i j ∈ R.squares := sqOfCell_mem R hi (by omega)
      have hq2_sq : sqOfCell R i (j + 1) ∈ R.squares := sqOfCell_mem R hi (by omega)
      constructor
      · intro h1
        rw [Finset.mem_filter] at h1 ⊢
        refine ⟨hq2_sq, Or.inl ?_⟩
        rw [hq2_bot]
        rcases h1.2 with hb | ht
        · exact hC_closed _ hb I hI_UV.1 hI_UV.2 ⟨_, hq1_sq, Or.inl ⟨rfl, hq1_top⟩⟩
        · exact hq1_top ▸ ht
      · intro h2
        rw [Finset.mem_filter] at h2 ⊢
        refine ⟨hq1_sq, Or.inr ?_⟩
        rw [hq1_top]
        rcases h2.2 with hb | ht
        · exact hq2_bot ▸ hb
        · exact hC_closed _ ht I hI_UV.1 hI_UV.2 ⟨_, hq2_sq, Or.inr ⟨rfl, hq2_bot⟩⟩
  have hcol_inv : ∀ (i j : ℕ), i < R.W → y0 ≤ j → j < y1 →
      (sqOfCell R i j ∈ T ↔ sqOfCell R i y0 ∈ T) := by
    intro i j hi hj1 hj2
    have hind : ∀ d : ℕ, y0 + d < y1 → (sqOfCell R i (y0 + d) ∈ T ↔ sqOfCell R i y0 ∈ T) := by
      intro d; induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hlt
        exact (hcol_step i (y0 + d) hi (by omega) (by omega)).symm.trans (ih (by omega))
    simpa [Nat.add_sub_of_le hj1] using hind (j - y0) (by omega)
  -- Pick a column i0 with sqOfCell R i0 y0 ∈ T!
  have hex_col : ∃ i0 < R.W, sqOfCell R i0 y0 ∈ T := by
    have hq := hlow.1
    have hq_in : sqOfCell R Imin.a (Imin.y - 1) ∈ T :=
      Finset.mem_filter.mpr ⟨hq, Or.inr (hlow.2.1.symm ▸ hIminC)⟩
    have hqy := hT_y _ hq_in
    have hp := R.hPos _ hq; have hb := R.hBound _ hq
    have hi0 : Imin.a < R.W := lt_of_lt_of_le Imin.hab Imin.hbW
    have hj_eq : sqOfCell R Imin.a (Imin.y - 1) ∈ T := hq_in
    have h1 := (hcol_inv Imin.a (Imin.y - 1) hi0 (by have := hlow.2.2.1; omega)
      (by have := (hC_strip Imin hIminC).2; omega)).mp hj_eq
    exact ⟨Imin.a, hi0, h1⟩
  obtain ⟨i0, hi0_W, hi0_T⟩ := hex_col
  -- Take maximal contiguous interval [x0, x1) of columns around i0 with sqOfCell R i y0 ∈ T!
  let Xleft := {a ∈ Finset.range (i0 + 1) | ∀ k, a ≤ k → k ≤ i0 → sqOfCell R k y0 ∈ T}
  have hXL_ne : Xleft.Nonempty := ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    fun k h1 h2 => by have hk : k = i0 := le_antisymm h2 h1; rw [hk]; exact hi0_T⟩⟩
  let x0 := Xleft.min' hXL_ne
  have hx0_mem := Finset.mem_filter.mp (Finset.min'_mem Xleft hXL_ne)
  have hx0_le : x0 ≤ i0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx0_mem.1)
  have hx0_left : x0 = 0 ∨ sqOfCell R (x0 - 1) y0 ∉ T := by
    by_cases h0 : x0 = 0
    · exact Or.inl h0
    · refine Or.inr fun hprev => ?_
      have hmem' : x0 - 1 ∈ Xleft := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        fun k hk1 hk2 => by
          by_cases hk : k = x0 - 1
          · subst hk; exact hprev
          · exact hx0_mem.2 k (by omega) hk2⟩
      have := Finset.min'_le Xleft _ hmem'; omega
  let Xright := {b ∈ Finset.range (R.W + 1) | i0 < b ∧ ∀ k, i0 ≤ k → k < b → sqOfCell R k y0 ∈ T}
  have hXR_ne : Xright.Nonempty := ⟨i0 + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    (by omega), fun k h1 h2 => by have hk : k = i0 := (by omega); rw [hk]; exact hi0_T⟩⟩
  let x1 := Xright.max' hXR_ne
  have hx1_mem := Finset.mem_filter.mp (Finset.max'_mem Xright hXR_ne)
  have hx1_leW : x1 ≤ R.W := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx1_mem.1)
  have hx1_gt : i0 < x1 := hx1_mem.2.1
  have hx1_right : x1 = R.W ∨ sqOfCell R x1 y0 ∉ T := by
    by_cases hW : x1 = R.W
    · exact Or.inl hW
    · refine Or.inr fun hnext => ?_
      have hmem' : x1 + 1 ∈ Xright := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        by omega, fun k hk1 hk2 => by
          by_cases hk : k = x1
          · subst hk; exact hnext
          · exact hx1_mem.2.2 k hk1 (by omega)⟩
      have := Finset.le_max' Xright _ hmem'; omega
  have hx01_in : ∀ k, x0 ≤ k → k < x1 → sqOfCell R k y0 ∈ T := fun k hk1 hk2 => by
    by_cases hki : k ≤ i0
    · exact hx0_mem.2 k hk1 hki
    · exact hx1_mem.2.2 k (by omega) hk2
  -- Define T' = squares in T contained in [x0, x1) × [y0, y1)
  let T' := T.filter (fun q => x0 ≤ q.1 ∧ q.1 + q.2.2 ≤ x1)
  have hT'_sub : T' ⊆ R.squares := (Finset.filter_subset _ _).trans hT_sub
  have hT'_bound : ∀ q ∈ T', x0 ≤ q.1 ∧ q.1 + q.2.2 ≤ x1 ∧ y0 ≤ q.2.1 ∧ q.2.1 + q.2.2 ≤ y1 := by
    intro q hq
    rw [Finset.mem_filter] at hq
    have hy := hT_y q hq.1
    exact ⟨hq.2.1, hq.2.2, hy.1, hy.2⟩
  have hT'_biUnion : T'.biUnion cellSet = Finset.Ico x0 x1 ×ˢ Finset.Ico y0 y1 := by
    ext ⟨i, j⟩
    simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_Ico, mem_cellSet]
    constructor
    · rintro ⟨q, hq, h1, h2, h3, h4⟩
      have hb := hT'_bound q hq; omega
    · rintro ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩
      have hiW : i < R.W := lt_of_lt_of_le hi2 hx1_leW
      have hy1H : y1 ≤ R.H := max_le U.hy V.hy
      set q := sqOfCell R i j with hq_def
      have hq_T : q ∈ T := (hcol_inv i j hiW hj1 hj2).mpr (hx01_in i hi1 hi2)
      have hq_sq : q ∈ R.squares := hT_sub hq_T
      have hjH : j < R.H := by omega
      have hcq := mem_cellSet.mp (mem_cellSet_sqOfCell R hiW hjH)
      rw [← hq_def] at hcq
      have hqx0 : x0 ≤ q.1 := by
        by_contra hlt; push Not at hlt
        rcases hx0_left with h0 | hnot
        · omega
        · have hcm : (x0 - 1, j) ∈ cellSet q := mem_cellSet.mpr ⟨by omega, by omega, hcq.2.2.1, hcq.2.2.2⟩
          have heq := sqOfCell_eq_of_mem R hq_sq hcm
          have hT' := (hcol_inv (x0 - 1) j (by omega) hj1 hj2).mp (heq.symm ▸ hq_T)
          exact hnot hT'
      have hqx1 : q.1 + q.2.2 ≤ x1 := by
        by_contra hgt; push Not at hgt
        have hqb := R.hBound q hq_sq
        rcases hx1_right with hW | hnot
        · omega
        · have hcm : (x1, j) ∈ cellSet q := mem_cellSet.mpr ⟨by omega, by omega, hcq.2.2.1, hcq.2.2.2⟩
          have heq := sqOfCell_eq_of_mem R hq_sq hcm
          have hT' := (hcol_inv x1 j (by omega) hj1 hj2).mp (heq.symm ▸ hq_T)
          exact hnot hT'
      exact ⟨q, Finset.mem_filter.mpr ⟨hq_T, hqx0, hqx1⟩, hcq⟩
  have hT'_area : ∑ q ∈ T', q.2.2 ^ 2 = (x1 - x0) * (y1 - y0) := by
    have hcard := congr_arg Finset.card hT'_biUnion
    rw [Finset.card_biUnion (fun a ha b hb hne => cellSet_disjoint R (hT'_sub ha) (hT'_sub hb) hne),
      Finset.card_product, Nat.card_Ico, Nat.card_Ico] at hcard
    simpa [card_cellSet] using hcard
  have hT'_lt_n : T'.card < n := lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset _ _)) hT_lt_n
  have hT'_ge2 : 2 ≤ T'.card := by
    by_contra hlt
    have hpos : 0 < T'.card := by
      have : 0 < (x1 - x0) * (y1 - y0) := Nat.mul_pos (by omega) (by omega)
      by_contra h0; have he : T' = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [he, Finset.sum_empty] at hT'_area; omega
    have hcard1 : T'.card = 1 := by omega
    obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcard1
    have hq_in : q ∈ T' := by rw [hq_eq]; exact Finset.mem_singleton_self q
    have hq_T : q ∈ T := (Finset.mem_filter.mp hq_in).1
    have hqb := hT'_bound q hq_in
    rw [hq_eq, Finset.sum_singleton] at hT'_area
    have hq_sq := hT_sub hq_T
    have hqp := R.hPos q hq_sq
    have hqx : q.2.2 ≤ x1 - x0 := by omega
    have hqy' : q.2.2 ≤ y1 - y0 := by omega
    -- q.2.2 ≤ x1 - x0 and q.2.2 ≤ y1 - y0 and q.2.2^2 = (x1 - x0) * (y1 - y0) ⇒ q.2.2 = y1 - y0!
    have hqs : q.2.2 = y1 - y0 := by nlinarith
    have hqy0 : q.2.1 = y0 := by omega
    have hqy1 : q.2.1 + q.2.2 = y1 := by omega
    have hbot_y : (botSeg R q).y = y0 := by rw [(botSeg_spec R hq_sq).1, hqy0]
    have htop_y : (topSeg R q).y = y1 := by rw [(topSeg_spec R hq_sq).1, hqy1]
    rcases (Finset.mem_filter.mp hq_T).2 with hb | ht
    · have := (hC_strip _ hb).1; omega
    · have := (hC_strip _ ht).2; omega
  have hsimp := R.hSimple T' hT'_sub hT'_ge2 hT'_lt_n x0 x1 y0 y1 hT'_bound
  omega

private lemma rect_not_hasInteriorPatchB {n : ℕ} (hn : 3 ≤ n) (R : SquaredRect n) :
    ¬ HasInteriorPatchB (rectLabeledMap R) := by
  classical
  rintro ⟨v, hinj, hnr, h3, h4, h5, h6⟩
  let e : Vertex (rectLabeledMap R) ≃ HSeg R := orbitSigmaEquivHSeg R
  let I : Fin 7 → HSeg R := fun k => e (v k)
  have hI_inj : Function.Injective I := e.injective.comp hinj
  have hI_ntop_nbot : ∀ k : Fin 4, I ⟨k.val + 3, by omega⟩ ≠ vBot R ∧ I ⟨k.val + 3, by omega⟩ ≠ vTop R := by
    intro k
    have hk := hnr k
    refine ⟨fun h => hk.1 (e.injective ?_), fun h => hk.2 (e.injective ?_)⟩
    · change e (v ⟨k.val + 3, by omega⟩) = e (vertexOf (rectLabeledMap R) (rootDart (rectLabeledMap R)))
      rw [show e (vertexOf (rectLabeledMap R) (rootDart (rectLabeledMap R))) = vBot R from dartSeg_zero R]
      exact h
    · change e (v ⟨k.val + 3, by omega⟩) = e (vertexOf (rectLabeledMap R) ((rectLabeledMap R).α (rootDart (rectLabeledMap R))))
      rw [show e (vertexOf (rectLabeledMap R) ((rectLabeledMap R).α (rootDart (rectLabeledMap R)))) = vTop R by
        change dartSeg R (dartAlpha n ⟨0, by omega⟩) = vTop R; rw [dartAlpha_zero, dartSeg_one]]
      exact h
  have hsum_nbrs : ∀ (k : Fin 4) (S : Finset (HSeg R)),
      (∀ J : HSeg R, J ∈ S ↔ (underlyingGraph (rectLabeledMap R)).Adj (v ⟨k.val + 3, by omega⟩) (e.symm J)) →
      ∑ J ∈ S, ((J.y : ℝ) - ((I ⟨k.val + 3, by omega⟩).y : ℝ)) = 0 := by
    intro k S hS
    set I₀ := I ⟨k.val + 3, by omega⟩ with hI₀_def
    have hnb := (hI_ntop_nbot k).1
    have hnt := (hI_ntop_nbot k).2
    have hharm := harmonic_hSeg R I₀ hnb hnt
    let Sa := (aboveSqs R I₀).image (topSeg R)
    let Sb := (belowSqs R I₀).image (botSeg R)
    have hdisj : Disjoint Sa Sb := by
      rw [Finset.disjoint_left]
      intro J hJa hJb
      rw [Finset.mem_image] at hJa hJb
      obtain ⟨q₁, hq1, rfl⟩ := hJa
      obtain ⟨q₂, hq2, hqeq⟩ := hJb
      rw [mem_aboveSqs] at hq1; rw [mem_belowSqs] at hq2
      have := (botSeg_spec R hq1.1).1; have := (topSeg_spec R hq1.1).1
      have := (botSeg_spec R hq2.1).1; have := (topSeg_spec R hq2.1).1
      have := R.hPos _ hq1.1; have := R.hPos _ hq2.1
      have hy := congr_arg HSeg.y hqeq
      rw [hq1.2] at *; rw [hq2.2] at *; omega
    have hunion : Sa ∪ Sb = S := by
      ext J
      rw [Finset.mem_union, hS, rect_vertex_adj_iff]
      have he_symm : ∀ K : HSeg R, orbitSigmaEquivHSeg R (e.symm K) = K := fun K => e.apply_symm_apply K
      simp only [he_symm, show orbitSigmaEquivHSeg R (v ⟨k.val + 3, by omega⟩) = I₀ from hI₀_def.symm]
      constructor
      · rintro (hJa | hJb)
        · rw [Finset.mem_image] at hJa
          obtain ⟨q, hq, rfl⟩ := hJa; rw [mem_aboveSqs] at hq
          exact ⟨hq.2 ▸ botSeg_ne_topSeg R hq.1, Or.inr (Or.inr ⟨q, hq.1, Or.inl ⟨hq.2, rfl⟩⟩)⟩
        · rw [Finset.mem_image] at hJb
          obtain ⟨q, hq, rfl⟩ := hJb; rw [mem_belowSqs] at hq
          exact ⟨hq.2 ▸ (botSeg_ne_topSeg R hq.1).symm, Or.inr (Or.inr ⟨q, hq.1, Or.inr ⟨hq.2, rfl⟩⟩)⟩
      · rintro ⟨hne, h⟩
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨q, hq, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact absurd h1 hnb
        · exact absurd h1 hnt
        · left; exact Finset.mem_image.mpr ⟨q, mem_aboveSqs.mpr ⟨hq, h1⟩, h2⟩
        · right; exact Finset.mem_image.mpr ⟨q, mem_belowSqs.mpr ⟨hq, h1⟩, h2⟩
    have hinj_a : Set.InjOn (topSeg R) (aboveSqs R I₀ : Set (ℕ × ℕ × ℕ)) := by
      intro p hp q hq heq
      rw [Finset.mem_coe, mem_aboveSqs] at hp hq
      have := (botSeg_spec R hp.1).1; have := (topSeg_spec R hp.1).1
      have := (botSeg_spec R hq.1).1; have := (topSeg_spec R hq.1).1
      have hy := congr_arg HSeg.y heq
      rw [hp.2] at *; rw [hq.2] at *
      exact R.hPerfect p hp.1 q hq.1 (by omega)
    have hinj_b : Set.InjOn (botSeg R) (belowSqs R I₀ : Set (ℕ × ℕ × ℕ)) := by
      intro p hp q hq heq
      rw [Finset.mem_coe, mem_belowSqs] at hp hq
      have := (botSeg_spec R hp.1).1; have := (topSeg_spec R hp.1).1
      have := (botSeg_spec R hq.1).1; have := (topSeg_spec R hq.1).1
      have hy := congr_arg HSeg.y heq
      rw [hp.2] at *; rw [hq.2] at *
      exact R.hPerfect p hp.1 q hq.1 (by omega)
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_image hinj_a, Finset.sum_image hinj_b]
    exact hharm
  -- Apply hsum_nbrs to v 3, v 4, v 5, v 6!
  have heq3 : ∑ J ∈ ({I 0, I 1, I 4} : Finset (HSeg R)), ((J.y : ℝ) - ((I 3).y : ℝ)) = 0 := by
    refine hsum_nbrs ⟨0, by omega⟩ {I 0, I 1, I 4} fun J => ?_
    change J ∈ ({I 0, I 1, I 4} : Finset (HSeg R)) ↔ (underlyingGraph (rectLabeledMap R)).Adj (v 3) (e.symm J)
    rw [h3]; simp only [Finset.mem_insert, Finset.mem_singleton, I, Equiv.symm_apply_eq]
  have heq4 : ∑ J ∈ ({I 0, I 1, I 3, I 5} : Finset (HSeg R)), ((J.y : ℝ) - ((I 4).y : ℝ)) = 0 := by
    refine hsum_nbrs ⟨1, by omega⟩ {I 0, I 1, I 3, I 5} fun J => ?_
    change J ∈ ({I 0, I 1, I 3, I 5} : Finset (HSeg R)) ↔ (underlyingGraph (rectLabeledMap R)).Adj (v 4) (e.symm J)
    rw [h4]; simp only [Finset.mem_insert, Finset.mem_singleton, I, Equiv.symm_apply_eq]
  have heq5 : ∑ J ∈ ({I 0, I 2, I 4, I 6} : Finset (HSeg R)), ((J.y : ℝ) - ((I 5).y : ℝ)) = 0 := by
    refine hsum_nbrs ⟨2, by omega⟩ {I 0, I 2, I 4, I 6} fun J => ?_
    change J ∈ ({I 0, I 2, I 4, I 6} : Finset (HSeg R)) ↔ (underlyingGraph (rectLabeledMap R)).Adj (v 5) (e.symm J)
    rw [h5]; simp only [Finset.mem_insert, Finset.mem_singleton, I, Equiv.symm_apply_eq]
  have heq6 : ∑ J ∈ ({I 0, I 2, I 5} : Finset (HSeg R)), ((J.y : ℝ) - ((I 6).y : ℝ)) = 0 := by
    refine hsum_nbrs ⟨3, by omega⟩ {I 0, I 2, I 5} fun J => ?_
    change J ∈ ({I 0, I 2, I 5} : Finset (HSeg R)) ↔ (underlyingGraph (rectLabeledMap R)).Adj (v 6) (e.symm J)
    rw [h6]; simp only [Finset.mem_insert, Finset.mem_singleton, I, Equiv.symm_apply_eq]
  have hne_I : ∀ a b : Fin 7, a ≠ b → I a ≠ I b := fun a b hab h => hab (hI_inj h)
  rw [Finset.sum_insert (by simp [hne_I 0 1 (by decide), hne_I 0 4 (by decide)]),
      Finset.sum_insert (by simp [hne_I 1 4 (by decide)]), Finset.sum_singleton] at heq3
  rw [Finset.sum_insert (by simp [hne_I 0 1 (by decide), hne_I 0 3 (by decide), hne_I 0 5 (by decide)]),
      Finset.sum_insert (by simp [hne_I 1 3 (by decide), hne_I 1 5 (by decide)]),
      Finset.sum_insert (by simp [hne_I 3 5 (by decide)]), Finset.sum_singleton] at heq4
  rw [Finset.sum_insert (by simp [hne_I 0 2 (by decide), hne_I 0 4 (by decide), hne_I 0 6 (by decide)]),
      Finset.sum_insert (by simp [hne_I 2 4 (by decide), hne_I 2 6 (by decide)]),
      Finset.sum_insert (by simp [hne_I 4 6 (by decide)]), Finset.sum_singleton] at heq5
  rw [Finset.sum_insert (by simp [hne_I 0 2 (by decide), hne_I 0 5 (by decide)]),
      Finset.sum_insert (by simp [hne_I 2 5 (by decide)]), Finset.sum_singleton] at heq6
  -- 2-line linarith miracle: h(I 3) - h(I 4) = h(I 5) - h(I 6)!
  have hdiff_eq : ((I 3).y : ℝ) - ((I 4).y : ℝ) = ((I 5).y : ℝ) - ((I 6).y : ℝ) := by linarith
  -- Extract the two squares corresponding to edges (I 3, I 4) and (I 5, I 6)!
  have hadj34 : (underlyingGraph (rectLabeledMap R)).Adj (v 3) (v 4) := (h3 (v 4)).mpr (Or.inr (Or.inr rfl))
  have hadj56 : (underlyingGraph (rectLabeledMap R)).Adj (v 5) (v 6) := (h5 (v 6)).mpr (Or.inr (Or.inr (Or.inr rfl)))
  rw [rect_vertex_adj_iff] at hadj34 hadj56
  obtain ⟨_, h34⟩ := hadj34
  obtain ⟨_, h56⟩ := hadj56
  have hnb3 := (hI_ntop_nbot ⟨0, by omega⟩).1; have hnt3 := (hI_ntop_nbot ⟨0, by omega⟩).2
  have hnb5 := (hI_ntop_nbot ⟨2, by omega⟩).1; have hnt5 := (hI_ntop_nbot ⟨2, by omega⟩).2
  rcases h34 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨q₁, hq1, hq1_ends⟩
  · exact hnb3 h
  · exact hnt3 h
  rcases h56 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨q₂, hq2, hq2_ends⟩
  · exact hnb5 h
  · exact hnt5 h
  have hside : ∀ {q : ℕ × ℕ × ℕ} (_ : q ∈ R.squares) {A B : HSeg R},
      (botSeg R q = A ∧ topSeg R q = B) ∨ (topSeg R q = A ∧ botSeg R q = B) →
      (q.2.2 : ℝ) = |(A.y : ℝ) - (B.y : ℝ)| := fun {q} hq {A B} hends => by
    have hb := (botSeg_spec R hq).1; have ht := (topSeg_spec R hq).1
    have hnn : (0 : ℝ) ≤ (q.2.2 : ℝ) := Nat.cast_nonneg _
    rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at hb; rw [h2] at ht
      have hb' : (A.y : ℝ) = (q.2.1 : ℝ) := by exact_mod_cast hb
      have ht' : (B.y : ℝ) = (q.2.1 : ℝ) + (q.2.2 : ℝ) := by exact_mod_cast ht
      rw [hb', ht', show (q.2.1 : ℝ) - ((q.2.1 : ℝ) + (q.2.2 : ℝ)) = -(q.2.2 : ℝ) by ring, abs_neg, abs_of_nonneg hnn]
    · rw [h2] at hb; rw [h1] at ht
      have hb' : (B.y : ℝ) = (q.2.1 : ℝ) := by exact_mod_cast hb
      have ht' : (A.y : ℝ) = (q.2.1 : ℝ) + (q.2.2 : ℝ) := by exact_mod_cast ht
      rw [hb', ht', show (q.2.1 : ℝ) + (q.2.2 : ℝ) - (q.2.1 : ℝ) = (q.2.2 : ℝ) by ring, abs_of_nonneg hnn]
  have hs1 : (q₁.2.2 : ℝ) = |((I 3).y : ℝ) - ((I 4).y : ℝ)| := hside hq1 hq1_ends
  have hs2 : (q₂.2.2 : ℝ) = |((I 5).y : ℝ) - ((I 6).y : ℝ)| := hside hq2 hq2_ends
  have hsq_eq : q₁.2.2 = q₂.2.2 := by
    have : (q₁.2.2 : ℝ) = (q₂.2.2 : ℝ) := by rw [hs1, hs2, hdiff_eq]
    exact_mod_cast this
  have hq_eq : q₁ = q₂ := R.hPerfect q₁ hq1 q₂ hq2 hsq_eq
  subst hq_eq
  rcases hq1_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hq2_ends with ⟨h3', h4'⟩ | ⟨h3', h4'⟩
  · exact hne_I 3 5 (by decide) (h1.symm.trans h3')
  · exact hne_I 3 6 (by decide) (h1.symm.trans h4')
  · exact hne_I 4 5 (by decide) (h2.symm.trans h3')
  · exact hne_I 3 5 (by decide) (h1.symm.trans h3')

/-! ### Section 5: Injectivity of `rectLabeledMap` up to `MapIso` -/

private lemma finset_gcd_mul_right {α : Type*} (s : Finset α) (f : α → ℕ) (c : ℕ) :
    s.gcd (fun x => f x * c) = s.gcd f * c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.gcd_insert, Finset.gcd_insert, ih]
    exact Nat.gcd_mul_right (f a) c (s.gcd f)

private lemma harmonic_darts {n : ℕ} (R : SquaredRect n) [DecidableEq (HSeg R)] (I : HSeg R)
    (hnb : I ≠ vBot R) (hnt : I ≠ vTop R) :
    ∑ d ∈ Finset.univ.filter (fun d : Fin (2 * (n + 1)) => dartSeg R d = I),
      (((dartSeg R (dartAlpha n d)).y : ℝ) - (I.y : ℝ)) = 0 := by
  classical
  let Da := (aboveSqs R I).image (fun q => if h : q ∈ R.squares then botDart (idxOfSq R h) else ⟨0, by omega⟩)
  let Db := (belowSqs R I).image (fun q => if h : q ∈ R.squares then topDart (idxOfSq R h) else ⟨0, by omega⟩)
  have hdisj : Disjoint Da Db := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    rw [Finset.mem_image] at h1 h2
    obtain ⟨q₁, hq1, rfl⟩ := h1
    obtain ⟨q₂, hq2, hqeq⟩ := h2
    rw [mem_aboveSqs] at hq1; rw [mem_belowSqs] at hq2
    simp only [dif_pos hq1.1, dif_pos hq2.1] at hqeq
    have := congr_arg Fin.val hqeq; simp [botDart, topDart] at this; omega
  have hunion : Da ∪ Db = Finset.univ.filter (fun d : Fin (2 * (n + 1)) => dartSeg R d = I) := by
    ext d
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h)
      · rw [Finset.mem_image] at h; obtain ⟨q, hq, rfl⟩ := h
        rw [mem_aboveSqs] at hq
        rw [dif_pos hq.1, dartSeg_botDart, sqOf_idxOfSq]; exact hq.2
      · rw [Finset.mem_image] at h; obtain ⟨q, hq, rfl⟩ := h
        rw [mem_belowSqs] at hq
        rw [dif_pos hq.1, dartSeg_topDart, sqOf_idxOfSq]; exact hq.2
    · intro hd
      rcases dart_cases d with rfl | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [dartSeg_zero] at hd; exact absurd hd.symm hnb
      · rw [dartSeg_one] at hd; exact absurd hd.symm hnt
      · left; rw [Finset.mem_image]
        refine ⟨sqOf R k, mem_aboveSqs.mpr ⟨sqOf_mem R k, by rwa [dartSeg_botDart] at hd⟩, ?_⟩
        rw [dif_pos (sqOf_mem R k), idxOfSq_sqOf]
      · right; rw [Finset.mem_image]
        refine ⟨sqOf R k, mem_belowSqs.mpr ⟨sqOf_mem R k, by rwa [dartSeg_topDart] at hd⟩, ?_⟩
        rw [dif_pos (sqOf_mem R k), idxOfSq_sqOf]
  have hinj_a : Set.InjOn (fun q => if h : q ∈ R.squares then botDart (idxOfSq R h) else ⟨0, by omega⟩)
      (aboveSqs R I : Set (ℕ × ℕ × ℕ)) := by
    intro p hp q hq heq
    rw [Finset.mem_coe, mem_aboveSqs] at hp hq
    simp only [dif_pos hp.1, dif_pos hq.1] at heq
    have hidx : idxOfSq R hp.1 = idxOfSq R hq.1 := by
      ext; have := congr_arg Fin.val heq; simp [botDart] at this; omega
    have := congr_arg (sqOf R) hidx
    rwa [sqOf_idxOfSq, sqOf_idxOfSq] at this
  have hinj_b : Set.InjOn (fun q => if h : q ∈ R.squares then topDart (idxOfSq R h) else ⟨0, by omega⟩)
      (belowSqs R I : Set (ℕ × ℕ × ℕ)) := by
    intro p hp q hq heq
    rw [Finset.mem_coe, mem_belowSqs] at hp hq
    simp only [dif_pos hp.1, dif_pos hq.1] at heq
    have hidx : idxOfSq R hp.1 = idxOfSq R hq.1 := by
      ext; have := congr_arg Fin.val heq; simp [topDart] at this; omega
    have := congr_arg (sqOf R) hidx
    rwa [sqOf_idxOfSq, sqOf_idxOfSq] at this
  rw [← hunion, Finset.sum_union hdisj, Finset.sum_image hinj_a, Finset.sum_image hinj_b]
  have h1 : ∑ q ∈ aboveSqs R I,
      (((dartSeg R (dartAlpha n (if h : q ∈ R.squares then botDart (idxOfSq R h) else ⟨0, by omega⟩))).y : ℝ) - (I.y : ℝ)) =
      ∑ q ∈ aboveSqs R I, (((topSeg R q).y : ℝ) - (I.y : ℝ)) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqs := (mem_aboveSqs.mp hq).1
    rw [dif_pos hqs, dartAlpha_botDart, dartSeg_topDart, sqOf_idxOfSq]
  have h2 : ∑ q ∈ belowSqs R I,
      (((dartSeg R (dartAlpha n (if h : q ∈ R.squares then topDart (idxOfSq R h) else ⟨0, by omega⟩))).y : ℝ) - (I.y : ℝ)) =
      ∑ q ∈ belowSqs R I, (((botSeg R q).y : ℝ) - (I.y : ℝ)) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqs := (mem_belowSqs.mp hq).1
    rw [dif_pos hqs, dartAlpha_topDart, dartSeg_botDart, sqOf_idxOfSq]
  rw [h1, h2]
  exact harmonic_hSeg R I hnb hnt

private lemma rectLabeledMap_injective {n : ℕ} {R₁ R₂ : SquaredRect n}
    (iso : MapIso (rectLabeledMap R₁) (rectLabeledMap R₂)) : R₁ = R₂ := by
  classical
  obtain ⟨π, h0, hα, hσ⟩ := iso
  have h0' : π ⟨0, by omega⟩ = ⟨0, by omega⟩ := h0
  have hα' : ∀ d : Fin (2 * (n + 1)), π (dartAlpha n d) = dartAlpha n (π d) := hα
  have hσ' : ∀ d : Fin (2 * (n + 1)), π (dartSigma R₁ d) = dartSigma R₂ (π d) := hσ
  have h1' : π ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
    have := hα' ⟨0, by omega⟩
    rw [h0', dartAlpha_zero] at this
    exact this
  let e₁ : Vertex (rectLabeledMap R₁) ≃ HSeg R₁ := orbitSigmaEquivHSeg R₁
  let e₂ : Vertex (rectLabeledMap R₂) ≃ HSeg R₂ := orbitSigmaEquivHSeg R₂
  let eV : HSeg R₁ ≃ HSeg R₂ := e₁.symm.trans ((mapIso_vertexEquiv hσ).trans e₂)
  have heV_dart : ∀ d : Fin (2 * (n + 1)), eV (dartSeg R₁ d) = dartSeg R₂ (π d) := fun d => by
    change e₂ ((mapIso_vertexEquiv hσ) (e₁.symm (e₁ (vertexOf (rectLabeledMap R₁) d)))) = dartSeg R₂ (π d)
    rw [e₁.symm_apply_apply]
    rfl
  have heV_bot : eV (vBot R₁) = vBot R₂ := by
    rw [← dartSeg_zero R₁, heV_dart, h0', dartSeg_zero R₂]
  have heV_top : eV (vTop R₁) = vTop R₂ := by
    rw [← dartSeg_one R₁, heV_dart, h1', dartSeg_one R₂]
  -- Step 1: Discrete maximum principle for g I = I.y / R₁.H - (eV I).y / R₂.H
  let g : HSeg R₁ → ℝ := fun I => (I.y : ℝ) / (R₁.H : ℝ) - ((eV I).y : ℝ) / (R₂.H : ℝ)
  have hg_bot : g (vBot R₁) = 0 := by
    simp only [g, heV_bot]
    change ((0 : ℕ) : ℝ) / (R₁.H : ℝ) - ((0 : ℕ) : ℝ) / (R₂.H : ℝ) = 0
    simp
  have hg_top : g (vTop R₁) = 0 := by
    simp only [g, heV_top]
    have hH1 : (R₁.H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt R₁.hH)
    have hH2 : (R₂.H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt R₂.hH)
    change (R₁.H : ℝ) / (R₁.H : ℝ) - (R₂.H : ℝ) / (R₂.H : ℝ) = 0
    rw [div_self hH1, div_self hH2, sub_self]
  have hg_harm : ∀ I : HSeg R₁, I ≠ vBot R₁ → I ≠ vTop R₁ →
      ∑ d ∈ Finset.univ.filter (fun d : Fin (2 * (n + 1)) => dartSeg R₁ d = I),
        (g (dartSeg R₁ (dartAlpha n d)) - g I) = 0 := by
    intro I hnb hnt
    have hnb2 : eV I ≠ vBot R₂ := fun h => hnb (eV.injective (h.trans heV_bot.symm))
    have hnt2 : eV I ≠ vTop R₂ := fun h => hnt (eV.injective (h.trans heV_top.symm))
    have h1 := harmonic_darts R₁ I hnb hnt
    have h2 := harmonic_darts R₂ (eV I) hnb2 hnt2
    have h2' : ∑ d ∈ Finset.univ.filter (fun d : Fin (2 * (n + 1)) => dartSeg R₁ d = I),
        (((eV (dartSeg R₁ (dartAlpha n d))).y : ℝ) - ((eV I).y : ℝ)) = 0 := by
      rw [← h2]
      refine Finset.sum_bij (fun d _ => π d) ?_ ?_ ?_ ?_
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        rw [← heV_dart, hd]
      · intro a _ b _ hab; exact π.injective hab
      · intro d' hd'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd'
        refine ⟨π.symm d', Finset.mem_filter.mpr ⟨Finset.mem_univ _, eV.injective ?_⟩, π.apply_symm_apply d'⟩
        rw [heV_dart, π.apply_symm_apply, hd']
      · intro d _
        have hda : dartSeg R₂ (dartAlpha n (π d)) = eV (dartSeg R₁ (dartAlpha n d)) := by
          rw [heV_dart, hα' d]
        rw [hda]
    have hsub : ∑ d ∈ Finset.univ.filter (fun d : Fin (2 * (n + 1)) => dartSeg R₁ d = I),
        (g (dartSeg R₁ (dartAlpha n d)) - g I) =
        (∑ d ∈ Finset.univ.filter (fun d : Fin (2 * (n + 1)) => dartSeg R₁ d = I),
          (((dartSeg R₁ (dartAlpha n d)).y : ℝ) - (I.y : ℝ))) / (R₁.H : ℝ) -
        (∑ d ∈ Finset.univ.filter (fun d : Fin (2 * (n + 1)) => dartSeg R₁ d = I),
          (((eV (dartSeg R₁ (dartAlpha n d))).y : ℝ) - ((eV I).y : ℝ))) / (R₂.H : ℝ) := by
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [g]; ring
    rw [hsub, h1, h2']; ring
  -- Maximum principle for any harmonic function f with f(vBot) = f(vTop) = 0
  have hmax_le_zero : ∀ f : HSeg R₁ → ℝ, f (vBot R₁) = 0 → f (vTop R₁) = 0 →
      (∀ I : HSeg R₁, I ≠ vBot R₁ → I ≠ vTop R₁ →
        ∑ d ∈ Finset.univ.filter (fun d : Fin (2 * (n + 1)) => dartSeg R₁ d = I),
          (f (dartSeg R₁ (dartAlpha n d)) - f I) = 0) →
      ∀ I : HSeg R₁, f I ≤ 0 := by
    intro f hfb hft hfh
    have : Finite (HSeg R₁) := hseg_finite R₁
    let _ : Fintype (HSeg R₁) := Fintype.ofFinite (HSeg R₁)
    have huniv_ne : (Finset.univ : Finset (HSeg R₁)).Nonempty := ⟨vBot R₁, Finset.mem_univ _⟩
    obtain ⟨Imax, _, hImax⟩ := Finset.exists_max_image (Finset.univ : Finset (HSeg R₁)) f huniv_ne
    by_contra hnot
    push Not at hnot
    obtain ⟨I₁, hI1⟩ := hnot
    have hMpos : 0 < f Imax := lt_of_lt_of_le hI1 (hImax I₁ (Finset.mem_univ _))
    let Smax := Finset.univ.filter (fun I : HSeg R₁ => f I = f Imax)
    have hSmax_ne : Smax.Nonempty := ⟨Imax, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    obtain ⟨I₀, hI0_mem, hI0_min⟩ := Finset.exists_min_image Smax HSeg.y hSmax_ne
    have hI0_eq : f I₀ = f Imax := (Finset.mem_filter.mp hI0_mem).2
    have hI0_nb : I₀ ≠ vBot R₁ := fun h => by rw [h, hfb] at hI0_eq; linarith
    have hI0_nt : I₀ ≠ vTop R₁ := fun h => by rw [h, hft] at hI0_eq; linarith
    have hsum0 := hfh I₀ hI0_nb hI0_nt
    have hlow := below_sq_at_left R₁ hI0_nb le_rfl I₀.hab
    let d₀ : Fin (2 * (n + 1)) := topDart (idxOfSq R₁ hlow.1)
    have hd0_mem : d₀ ∈ Finset.univ.filter (fun d : Fin (2 * (n + 1)) => dartSeg R₁ d = I₀) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, d₀, dartSeg_topDart, sqOf_idxOfSq]
      exact hlow.2.1
    have hle_zero : ∀ d ∈ Finset.univ.filter (fun d : Fin (2 * (n + 1)) => dartSeg R₁ d = I₀),
        f (dartSeg R₁ (dartAlpha n d)) - f I₀ ≤ 0 := fun d _ => by
      have := hImax (dartSeg R₁ (dartAlpha n d)) (Finset.mem_univ _); linarith
    have hterm0 : f (dartSeg R₁ (dartAlpha n d₀)) - f I₀ = 0 := by
      by_contra hne
      have hlt : f (dartSeg R₁ (dartAlpha n d₀)) - f I₀ < 0 :=
        lt_of_le_of_ne (hle_zero d₀ hd0_mem) hne
      have hsum_neg : ∑ d ∈ Finset.univ.filter (fun d : Fin (2 * (n + 1)) => dartSeg R₁ d = I₀),
          (f (dartSeg R₁ (dartAlpha n d)) - f I₀) < 0 := by
        rw [← Finset.add_sum_erase _ _ hd0_mem]
        have hrest : ∑ d ∈ (Finset.univ.filter (fun d : Fin (2 * (n + 1)) => dartSeg R₁ d = I₀)).erase d₀,
            (f (dartSeg R₁ (dartAlpha n d)) - f I₀) ≤ 0 :=
          Finset.sum_nonpos fun d hd => hle_zero d (Finset.mem_of_mem_erase hd)
        linarith
      linarith
    have hbot_in : botSeg R₁ (sqOfCell R₁ I₀.a (I₀.y - 1)) ∈ Smax := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hd0_a : dartSeg R₁ (dartAlpha n d₀) = botSeg R₁ (sqOfCell R₁ I₀.a (I₀.y - 1)) := by
        simp only [d₀, dartAlpha_topDart, dartSeg_botDart, sqOf_idxOfSq]
      rw [← hd0_a]; linarith
    have hmin := hI0_min _ hbot_in
    have h1 := (botSeg_spec R₁ hlow.1).1; have hp := R₁.hPos _ hlow.1; have h2 := hlow.2.2.1
    omega
  have hg_zero : ∀ I : HSeg R₁, g I = 0 := fun I => by
    have hle := hmax_le_zero g hg_bot hg_top hg_harm I
    have hge := hmax_le_zero (fun J => -g J) (by simp [hg_bot]) (by simp [hg_top]) (fun J hnb hnt => by
      have h := hg_harm J hnb hnt
      have : ∑ d ∈ Finset.univ.filter (fun d : Fin (2 * (n + 1)) => dartSeg R₁ d = J),
          (-g (dartSeg R₁ (dartAlpha n d)) - -g J) =
          -(∑ d ∈ Finset.univ.filter (fun d : Fin (2 * (n + 1)) => dartSeg R₁ d = J),
            (g (dartSeg R₁ (dartAlpha n d)) - g J)) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun d _ => by ring
      rw [this, h, neg_zero]) I
    linarith
  have hy_prop : ∀ I : HSeg R₁, I.y * R₂.H = (eV I).y * R₁.H := fun I => by
    have h := hg_zero I
    simp only [g] at h
    have hH1 : (R₁.H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt R₁.hH)
    have hH2 : (R₂.H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt R₂.hH)
    have hr : (I.y : ℝ) * (R₂.H : ℝ) = ((eV I).y : ℝ) * (R₁.H : ℝ) := by
      have hdiv : (I.y : ℝ) / (R₁.H : ℝ) = ((eV I).y : ℝ) / (R₂.H : ℝ) := sub_eq_zero.mp h
      rwa [div_eq_div_iff hH1 hH2] at hdiv
    exact_mod_cast hr
  -- Step 2: π preserves botDart/topDart polarity and induces a square bijection f : Fin n ≃ Fin n!
  have hpi_bot : ∀ k : Fin n, ∃ k' : Fin n, π (botDart k) = botDart k' := by
    intro k
    rcases dart_cases (π (botDart k)) with h | h | ⟨k', hk'⟩ | ⟨k', hk'⟩
    · exfalso
      have := π.injective (h.trans h0'.symm)
      have := congr_arg Fin.val this; simp [botDart] at this
    · exfalso
      have := π.injective (h.trans h1'.symm)
      have := congr_arg Fin.val this; simp [botDart] at this
    · exact ⟨k', hk'⟩
    · exfalso
      have hbot_y := hy_prop (botSeg R₁ (sqOf R₁ k))
      have htop_y := hy_prop (topSeg R₁ (sqOf R₁ k))
      have he1 : eV (botSeg R₁ (sqOf R₁ k)) = topSeg R₂ (sqOf R₂ k') := by
        rw [← dartSeg_botDart R₁ k, heV_dart, hk', dartSeg_topDart]
      have he2 : eV (topSeg R₁ (sqOf R₁ k)) = botSeg R₂ (sqOf R₂ k') := by
        rw [← dartSeg_topDart R₁ k, ← dartAlpha_botDart k, heV_dart, hα', hk', dartAlpha_topDart, dartSeg_botDart]
      rw [he1] at hbot_y; rw [he2] at htop_y
      have hb1 := (botSeg_spec R₁ (sqOf_mem R₁ k)).1; have ht1 := (topSeg_spec R₁ (sqOf_mem R₁ k)).1
      have hb2 := (botSeg_spec R₂ (sqOf_mem R₂ k')).1; have ht2 := (topSeg_spec R₂ (sqOf_mem R₂ k')).1
      have hp1 := R₁.hPos _ (sqOf_mem R₁ k); have hp2 := R₂.hPos _ (sqOf_mem R₂ k')
      have hH1 := R₁.hH; have hH2 := R₂.hH
      rw [hb1, ht2] at hbot_y; rw [ht1, hb2] at htop_y
      nlinarith
  let fFun : Fin n → Fin n := fun k => Classical.choose (hpi_bot k)
  have hfFun_bot : ∀ k : Fin n, π (botDart k) = botDart (fFun k) :=
    fun k => Classical.choose_spec (hpi_bot k)
  have hfFun_top : ∀ k : Fin n, π (topDart k) = topDart (fFun k) := fun k => by
    have := hα (botDart k)
    change π (dartAlpha n (botDart k)) = dartAlpha n (π (botDart k)) at this
    rw [dartAlpha_botDart, hfFun_bot, dartAlpha_botDart] at this
    exact this
  have hfFun_inj : Function.Injective fFun := fun a b hab => by
    have h : π (botDart a) = π (botDart b) := by rw [hfFun_bot, hfFun_bot, hab]
    have := congr_arg Fin.val (π.injective h); simp [botDart] at this; exact Fin.ext (by omega)
  let f : Fin n ≃ Fin n := Equiv.ofBijective fFun (Finite.injective_iff_bijective.mp hfFun_inj)
  have hf_bot : ∀ k : Fin n, π (botDart k) = botDart (f k) := hfFun_bot
  have hf_top : ∀ k : Fin n, π (topDart k) = topDart (f k) := hfFun_top
  have hs_prop : ∀ k : Fin n, (sqOf R₁ k).2.2 * R₂.H = (sqOf R₂ (f k)).2.2 * R₁.H := fun k => by
    have h1 := hy_prop (botSeg R₁ (sqOf R₁ k))
    have h2 := hy_prop (topSeg R₁ (sqOf R₁ k))
    have he1 : eV (botSeg R₁ (sqOf R₁ k)) = botSeg R₂ (sqOf R₂ (f k)) := by
      rw [← dartSeg_botDart R₁ k, heV_dart, hf_bot, dartSeg_botDart]
    have he2 : eV (topSeg R₁ (sqOf R₁ k)) = topSeg R₂ (sqOf R₂ (f k)) := by
      rw [← dartSeg_topDart R₁ k, heV_dart, hf_top, dartSeg_topDart]
    rw [he1] at h1; rw [he2] at h2
    rw [(botSeg_spec R₁ (sqOf_mem R₁ k)).1, (botSeg_spec R₂ (sqOf_mem R₂ (f k))).1] at h1
    rw [(topSeg_spec R₁ (sqOf_mem R₁ k)).1, (topSeg_spec R₂ (sqOf_mem R₂ (f k))).1] at h2
    linarith
  -- Step 3: R₁.H = R₂.H via gcd = 1 (R₁.hPrim and R₂.hPrim)!
  have hH_eq : R₁.H = R₂.H := by
    have hdvd1 : R₁.H ∣ R₂.H := by
      have h : R₁.H ∣ R₁.squares.gcd (fun q => q.2.2 * R₂.H) := by
        refine Finset.dvd_gcd fun q hq => ?_
        have hk := hs_prop (idxOfSq R₁ hq)
        rw [sqOf_idxOfSq] at hk
        exact ⟨(sqOf R₂ (f (idxOfSq R₁ hq))).2.2, by linarith⟩
      rw [finset_gcd_mul_right, R₁.hPrim, one_mul] at h
      exact h
    have hdvd2 : R₂.H ∣ R₁.H := by
      have h : R₂.H ∣ R₂.squares.gcd (fun q => q.2.2 * R₁.H) := by
        refine Finset.dvd_gcd fun q hq => ?_
        have hk := hs_prop (f.symm (idxOfSq R₂ hq))
        rw [Equiv.apply_symm_apply, sqOf_idxOfSq] at hk
        exact ⟨(sqOf R₁ (f.symm (idxOfSq R₂ hq))).2.2, by linarith⟩
      rw [finset_gcd_mul_right, R₂.hPrim, one_mul] at h
      exact h
    exact Nat.dvd_antisymm hdvd1 hdvd2
  have hy_eq : ∀ I : HSeg R₁, (eV I).y = I.y := fun I => by
    have h := hy_prop I; rw [hH_eq] at h
    exact (Nat.mul_right_cancel R₂.hH h).symm
  have hsq_ys : ∀ k : Fin n,
      (sqOf R₁ k).2.1 = (sqOf R₂ (f k)).2.1 ∧ (sqOf R₁ k).2.2 = (sqOf R₂ (f k)).2.2 := fun k => by
    have h1 := hy_eq (botSeg R₁ (sqOf R₁ k))
    have h2 := hy_eq (topSeg R₁ (sqOf R₁ k))
    have he1 : eV (botSeg R₁ (sqOf R₁ k)) = botSeg R₂ (sqOf R₂ (f k)) := by
      rw [← dartSeg_botDart R₁ k, heV_dart, hf_bot, dartSeg_botDart]
    have he2 : eV (topSeg R₁ (sqOf R₁ k)) = topSeg R₂ (sqOf R₂ (f k)) := by
      rw [← dartSeg_topDart R₁ k, heV_dart, hf_top, dartSeg_topDart]
    rw [he1, (botSeg_spec R₁ (sqOf_mem R₁ k)).1, (botSeg_spec R₂ (sqOf_mem R₂ (f k))).1] at h1
    rw [he2, (topSeg_spec R₁ (sqOf_mem R₁ k)).1, (topSeg_spec R₂ (sqOf_mem R₂ (f k))).1] at h2
    omega
  -- Step 4: Δx d = dartX R₁ d - dartX R₂ (π d) = 0 for ALL d!
  let Δx : Fin (2 * (n + 1)) → ℤ := fun d => (dartX R₁ d : ℤ) - (dartX R₂ (π d) : ℤ)
  have hΔx_zero : Δx ⟨0, by omega⟩ = 0 := by
    simp only [Δx]; rw [h0', dartX_zero, dartX_zero, sub_self]
  have hΔx_phi : ∀ d : Fin (2 * (n + 1)), Δx ((dartSigma R₁ * dartAlpha n) d) = Δx d := fun d => by
    simp only [Δx]
    have hpi_phi : π ((dartSigma R₁ * dartAlpha n) d) = (dartSigma R₂ * dartAlpha n) (π d) := by
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hσ', hα']
    rw [hpi_phi, dartX_phi R₁, dartX_phi R₂]
  have hΔx_alpha : ∀ d : Fin (2 * (n + 1)), d ≠ ⟨0, by omega⟩ → d ≠ ⟨1, by omega⟩ →
      Δx (dartAlpha n d) = Δx d := fun d hd0 hd1 => by
    rcases dart_cases d with rfl | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact absurd rfl hd0
    · exact absurd rfl hd1
    · simp only [Δx, dartAlpha_botDart, hf_top, hf_bot, dartX_topDart, dartX_botDart]
      have hs := (hsq_ys k).2; omega
    · simp only [Δx, dartAlpha_topDart, hf_bot, hf_top, dartX_botDart, dartX_topDart]
      have hs := (hsq_ys k).2; omega
  have hΔx_sigma : ∀ d : Fin (2 * (n + 1)), d ≠ ⟨0, by omega⟩ → d ≠ ⟨1, by omega⟩ →
      Δx (dartSigma R₁ d) = Δx d := fun d hd0 hd1 => by
    have h1 : dartSigma R₁ d = (dartSigma R₁ * dartAlpha n) (dartAlpha n d) := by
      rw [Equiv.Perm.mul_apply, dartAlpha_invol n d]
    rw [h1, hΔx_phi, hΔx_alpha d hd0 hd1]
  have hΔx_vBot : ∀ (m : ℕ) (k : Fin n),
      botSeg R₁ (sqOf R₁ k) = vBot R₁ → (sqOf R₁ k).1 ≤ m → Δx (botDart k) = 0 := by
    intro m; induction m with
    | zero =>
      intro k hb hx
      have h0x : (sqOf R₁ k).1 = 0 := by omega
      have hne0 : botDart k ≠ ⟨0, by omega⟩ := by intro h; have := congr_arg Fin.val h; simp [botDart] at this
      have hne1 : botDart k ≠ ⟨1, by omega⟩ := by intro h; have := congr_arg Fin.val h; simp [botDart] at this
      rw [← hΔx_sigma (botDart k) hne0 hne1, dartSigma_apply, sigmaFun_botDart_vBot R₁ k hb h0x, hΔx_zero]
    | succ m ih =>
      intro k hb hx
      by_cases h0x : (sqOf R₁ k).1 = 0
      · exact ih k hb (by omega)
      · have hlt : (botSeg R₁ (sqOf R₁ k)).a < (sqOf R₁ k).1 := by rw [hb]; change 0 < _; omega
        obtain ⟨k', hk', hb', hxr'⟩ := sigmaFun_botDart_left R₁ k hlt
        have hne0 : botDart k ≠ ⟨0, by omega⟩ := by intro h; have := congr_arg Fin.val h; simp [botDart] at this
        have hne1 : botDart k ≠ ⟨1, by omega⟩ := by intro h; have := congr_arg Fin.val h; simp [botDart] at this
        have hp' := R₁.hPos _ (sqOf_mem R₁ k')
        rw [← hΔx_sigma (botDart k) hne0 hne1, dartSigma_apply, hk']
        exact ih k' (hb'.trans hb) (by omega)
  have hΔx_same_seg : ∀ (I : HSeg R₁), I ≠ vBot R₁ → I ≠ vTop R₁ →
      ∀ d₁ d₂ : Fin (2 * (n + 1)), dartSeg R₁ d₁ = I → dartSeg R₁ d₂ = I → Δx d₁ = Δx d₂ := by
    intro I hnb hnt d₁ d₂ h1 h2
    have hS_inv : ∀ d ∈ {d | dartSeg R₁ d = I ∧ Δx d = Δx d₁},
        dartSigma R₁ d ∈ {d | dartSeg R₁ d = I ∧ Δx d = Δx d₁} := by
      rintro d ⟨hdI, hdΔ⟩
      have hd0 : d ≠ ⟨0, by omega⟩ := fun h => hnb (by rw [← hdI, h, dartSeg_zero])
      have hd1 : d ≠ ⟨1, by omega⟩ := fun h => hnt (by rw [← hdI, h, dartSeg_one])
      exact ⟨by rw [dartSeg_dartSigma, hdI], by rw [hΔx_sigma d hd0 hd1, hdΔ]⟩
    have horb : SameOrbit (dartSigma R₁) d₁ d₂ :=
      Quotient.exact ((orbitSigmaEquivHSeg R₁).injective (h1.trans h2.symm))
    exact (perm_invariant_orbit (dartSigma R₁) _ hS_inv ⟨h1, rfl⟩ horb).2.symm
  have hΔx_nonroot : ∀ (y : ℕ) (d : Fin (2 * (n + 1))),
      d ≠ ⟨0, by omega⟩ → d ≠ ⟨1, by omega⟩ → (dartSeg R₁ d).y ≤ y → Δx d = 0 := by
    intro y; induction y with
    | zero =>
      intro d hd0 hd1 hy
      have hvb : dartSeg R₁ d = vBot R₁ := hseg_eq_vBot_of_y_zero (by omega)
      rcases dart_cases d with rfl | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact absurd rfl hd0
      · exact absurd rfl hd1
      · rw [dartSeg_botDart] at hvb
        exact hΔx_vBot (sqOf R₁ k).1 k hvb le_rfl
      · rw [dartSeg_topDart] at hvb
        exact absurd hvb (topSeg_ne_vBot R₁ (sqOf_mem R₁ k))
    | succ y ih =>
      intro d hd0 hd1 hy
      by_cases hy0 : (dartSeg R₁ d).y = 0
      · exact ih d hd0 hd1 (by omega)
      · rcases dart_cases d with rfl | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact absurd rfl hd0
        · exact absurd rfl hd1
        · set I := botSeg R₁ (sqOf R₁ k) with hI_def
          have hI_nb : I ≠ vBot R₁ := fun h => hy0 (by rw [dartSeg_botDart, ← hI_def, h]; rfl)
          have hI_nt : I ≠ vTop R₁ := botSeg_ne_vTop R₁ (sqOf_mem R₁ k)
          have hlow := below_sq_at_left R₁ hI_nb le_rfl I.hab
          let k' := idxOfSq R₁ hlow.1
          have htop' : dartSeg R₁ (topDart k') = I := by rw [dartSeg_topDart, sqOf_idxOfSq]; exact hlow.2.1
          have hstep1 := hΔx_same_seg I hI_nb hI_nt (botDart k) (topDart k') (dartSeg_botDart R₁ k) htop'
          have hne0' : topDart k' ≠ ⟨0, by omega⟩ := by intro h; have := congr_arg Fin.val h; simp [topDart] at this
          have hne1' : topDart k' ≠ ⟨1, by omega⟩ := by intro h; have := congr_arg Fin.val h; simp [topDart] at this
          have hne0b : botDart k' ≠ ⟨0, by omega⟩ := by intro h; have := congr_arg Fin.val h; simp [botDart] at this
          have hne1b : botDart k' ≠ ⟨1, by omega⟩ := by intro h; have := congr_arg Fin.val h; simp [botDart] at this
          rw [hstep1, ← hΔx_alpha (topDart k') hne0' hne1', dartAlpha_topDart]
          refine ih (botDart k') hne0b hne1b ?_
          rw [dartSeg_botDart, (botSeg_spec R₁ (sqOf_mem R₁ k')).1, sqOf_idxOfSq]
          have hp := R₁.hPos _ hlow.1; have hty := hlow.2.2.1
          rw [dartSeg_botDart] at hy; rw [← hI_def] at hy; omega
        · have hne0b : botDart k ≠ ⟨0, by omega⟩ := by intro h; have := congr_arg Fin.val h; simp [botDart] at this
          have hne1b : botDart k ≠ ⟨1, by omega⟩ := by intro h; have := congr_arg Fin.val h; simp [botDart] at this
          rw [← hΔx_alpha (topDart k) hd0 hd1, dartAlpha_topDart]
          refine ih (botDart k) hne0b hne1b ?_
          rw [dartSeg_botDart, (botSeg_spec R₁ (sqOf_mem R₁ k)).1]
          rw [dartSeg_topDart, (topSeg_spec R₁ (sqOf_mem R₁ k)).1] at hy
          have hp := R₁.hPos _ (sqOf_mem R₁ k); omega
  -- Step 5: Deduce W₁ = W₂ and sqOf R₁ k = sqOf R₂ (f k) for all k, hence R₁ = R₂!
  have hsq_eq : ∀ k : Fin n, sqOf R₁ k = sqOf R₂ (f k) := fun k => by
    have hne0 : topDart k ≠ ⟨0, by omega⟩ := by intro h; have := congr_arg Fin.val h; simp [topDart] at this
    have hne1 : topDart k ≠ ⟨1, by omega⟩ := by intro h; have := congr_arg Fin.val h; simp [topDart] at this
    have hx0 := hΔx_nonroot (dartSeg R₁ (topDart k)).y (topDart k) hne0 hne1 le_rfl
    simp only [Δx, hf_top, dartX_topDart] at hx0
    have hxs : (sqOf R₁ k).1 = (sqOf R₂ (f k)).1 := by omega
    have hys := hsq_ys k
    exact Prod.ext hxs (Prod.ext hys.1 hys.2)
  have hW_eq : R₁.W = R₂.W := by
    have h1 := hΔx_phi ⟨1, by omega⟩
    obtain ⟨kR, hkR, _, _⟩ := sigmaFun_zero R₁
    have hstep : (dartSigma R₁ * dartAlpha n) ⟨1, by omega⟩ = botDart kR := by
      rw [Equiv.Perm.mul_apply, dartAlpha_one, dartSigma_apply]; exact hkR
    rw [hstep] at h1
    have hne0 : botDart kR ≠ ⟨0, by omega⟩ := by intro h; have := congr_arg Fin.val h; simp [botDart] at this
    have hne1 : botDart kR ≠ ⟨1, by omega⟩ := by intro h; have := congr_arg Fin.val h; simp [botDart] at this
    have h0b := hΔx_nonroot (dartSeg R₁ (botDart kR)).y (botDart kR) hne0 hne1 le_rfl
    rw [h0b] at h1
    simp only [Δx, h1', dartX_one] at h1
    omega
  have hSqs_eq : R₁.squares = R₂.squares := by
    ext q
    constructor
    · intro hq
      have h := hsq_eq (idxOfSq R₁ hq)
      rw [sqOf_idxOfSq] at h
      rw [h]; exact sqOf_mem R₂ _
    · intro hq
      have h := hsq_eq (f.symm (idxOfSq R₂ hq))
      rw [Equiv.apply_symm_apply, sqOf_idxOfSq] at h
      rw [← h]; exact sqOf_mem R₁ _
  cases R₁; cases R₂
  simp only [SquaredRect.mk.injEq] at hW_eq hH_eq hSqs_eq ⊢
  exact ⟨hW_eq, hH_eq, hSqs_eq⟩

/-! ### Section 6: Final count inequality and disproof of `OMA.S_oeis_a002839.main` -/

private lemma finite_rootedMap (m : ℕ) : Finite (RootedMap m) := by
  have hfinL : Finite (LabeledMap m) := by
    refine Finite.of_injective (fun M : LabeledMap m => (M.α, M.σ)) ?_
    intro M₁ M₂ h
    cases M₁; cases M₂
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  exact Finite.of_surjective (Quotient.mk (mapIsoSetoid m)) Quotient.mk_surjective

theorem squaredRect_count_le_patchBFree (n : ℕ) (hn : 3 ≤ n) :
    simplePerfectSquaredRectCount n ≤ patchBFreeCount (n + 1) := by
  have : Finite (RootedMap (n + 1)) := finite_rootedMap (n + 1)
  let F : SquaredRect n → {x : RootedMap (n + 1) // IsThreeConnectedQ x ∧ ¬ HasInteriorPatchBQ x} :=
    fun R => ⟨Quotient.mk (mapIsoSetoid (n + 1)) (rectLabeledMap R),
      rect_isThreeConnected hn R, rect_not_hasInteriorPatchB hn R⟩
  have hF_inj : Function.Injective F := fun R₁ R₂ h =>
    rectLabeledMap_injective (Quotient.exact (congr_arg Subtype.val h))
  have : Finite (SquaredRect n) := Finite.of_injective F hF_inj
  have h1 : simplePerfectSquaredRectCount n ≤ Nat.card (SquaredRect n) :=
    Nat.card_le_card_of_surjective (Quot.mk (@RectSymEq n)) Quot.exists_rep
  have h2 : Nat.card (SquaredRect n) ≤ patchBFreeCount (n + 1) :=
    Nat.card_le_card_of_injective F hF_inj
  exact le_trans h1 h2

private lemma tendsto_cube_mul_pow_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (3 : ℕ) * r ^ n) Filter.atTop (nhds 0) := by
  set δ : ℝ := 1 / r - 1 with hδ_def
  have hδ_pos : 0 < δ := by
    rw [hδ_def, sub_pos, lt_div_iff₀ hr0]; linarith
  have h1δ : 1 + δ = 1 / r := by rw [hδ_def]; ring
  have hinv : ∀ n : ℕ, r ^ n = 1 / (1 + δ) ^ n := fun n => by
    rw [h1δ, one_div_pow, one_div_one_div]
  have hdom : ∀ n : ℕ, 8 ≤ n → (n : ℝ) ^ (3 : ℕ) * r ^ n ≤ ((8 / δ) ^ (4 : ℕ)) / (n : ℝ) := by
    intro n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h4m : 4 * (n / 4) ≤ n := by omega
    have h1δ_ge1 : (1 : ℝ) ≤ 1 + δ := by linarith
    have hpow_le : (1 + δ) ^ (4 * (n / 4)) ≤ (1 + δ) ^ n :=
      pow_le_pow_right₀ h1δ_ge1 h4m
    have hbern : 1 + ((n / 4 : ℕ) : ℝ) * δ ≤ (1 + δ) ^ (n / 4) :=
      one_add_mul_le_pow (by linarith : -2 ≤ δ) (n / 4)
    have hm_ge : (n : ℝ) / 8 ≤ ((n / 4 : ℕ) : ℝ) := by
      have : n ≤ 8 * (n / 4) := by omega
      have hcast : (n : ℝ) ≤ 8 * ((n / 4 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hbase : (n : ℝ) * (δ / 8) ≤ (1 + δ) ^ (n / 4) := by nlinarith
    have hbase_nn : 0 ≤ (n : ℝ) * (δ / 8) := by positivity
    have hpow4 : ((n : ℝ) * (δ / 8)) ^ (4 : ℕ) ≤ (1 + δ) ^ (4 * (n / 4)) := by
      rw [mul_comm 4 (n / 4), pow_mul]
      exact pow_le_pow_left₀ hbase_nn hbase 4
    have hden_ge : ((n : ℝ) * (δ / 8)) ^ (4 : ℕ) ≤ (1 + δ) ^ n := le_trans hpow4 hpow_le
    have hden_pos : 0 < ((n : ℝ) * (δ / 8)) ^ (4 : ℕ) := by positivity
    rw [hinv, mul_one_div]
    calc (n : ℝ) ^ (3 : ℕ) / (1 + δ) ^ n
        ≤ (n : ℝ) ^ (3 : ℕ) / ((n : ℝ) * (δ / 8)) ^ (4 : ℕ) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
      _ = ((8 / δ) ^ (4 : ℕ)) / (n : ℝ) := by
          have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
          have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
          field_simp
  have ht_top : Filter.Tendsto (fun n : ℕ => ((8 / δ) ^ (4 : ℕ)) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat ((8 / δ) ^ (4 : ℕ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_top ?_ ?_
  · exact Filter.Eventually.of_forall fun n => by positivity
  · exact Filter.eventually_atTop.mpr ⟨8, hdom⟩

theorem disproof_of_exp_bound
    (hbound : ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 4 ∧
      ∀ m ≥ 4, (patchBFreeCount m : ℝ) ≤ C * ρ ^ m) :
    ¬ Filter.Tendsto
      (fun n : ℕ =>
        (simplePerfectSquaredRectCount n : ℝ) /
          ((n : ℝ) ^ (-(5 : ℝ) / 2) * (4 : ℝ) ^ n / (243 * Real.sqrt Real.pi)))
      Filter.atTop (nhds 1) := by
  intro htend
  obtain ⟨C, ρ, hC, hρ0, hρ4, hle⟩ := hbound
  let f : ℕ → ℝ := fun n =>
    (simplePerfectSquaredRectCount n : ℝ) /
      ((n : ℝ) ^ (-(5 : ℝ) / 2) * (4 : ℝ) ^ n / (243 * Real.sqrt Real.pi))
  let K : ℝ := C * ρ * (243 * Real.sqrt Real.pi)
  let g : ℕ → ℝ := fun n => K * ((n : ℝ) ^ (3 : ℕ) * (ρ / 4) ^ n)
  have hf_le_g : ∀ᶠ n : ℕ in Filter.atTop, f n ≤ g n := by
    refine Filter.eventually_atTop.mpr ⟨3, fun n hn => ?_⟩
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hcnt : (simplePerfectSquaredRectCount n : ℝ) ≤ C * ρ ^ (n + 1) := by
      have h1 : (simplePerfectSquaredRectCount n : ℝ) ≤ (patchBFreeCount (n + 1) : ℝ) := by
        exact_mod_cast squaredRect_count_le_patchBFree n hn
      exact le_trans h1 (hle (n + 1) (by omega))
    have hpi : 0 < 243 * Real.sqrt Real.pi := by
      have : 0 < Real.pi := Real.pi_pos
      positivity
    have hrpow_pos : 0 < (n : ℝ) ^ (-(5 : ℝ) / 2) := Real.rpow_pos_of_pos hnpos _
    have hden_pos : 0 < (n : ℝ) ^ (-(5 : ℝ) / 2) * (4 : ℝ) ^ n / (243 * Real.sqrt Real.pi) := by
      positivity
    have h1 : f n ≤ (C * ρ ^ (n + 1)) / ((n : ℝ) ^ (-(5 : ℝ) / 2) * (4 : ℝ) ^ n / (243 * Real.sqrt Real.pi)) :=
      div_le_div_of_nonneg_right hcnt (le_of_lt hden_pos)
    have hinv_rpow : ((n : ℝ) ^ (-(5 : ℝ) / 2))⁻¹ = (n : ℝ) ^ ((5 : ℝ) / 2) := by
      rw [← Real.rpow_neg (le_of_lt hnpos)]
      congr 1; ring
    have hrpow_le : (n : ℝ) ^ ((5 : ℝ) / 2) ≤ (n : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast (n : ℝ) 3]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hrew : (C * ρ ^ (n + 1)) / ((n : ℝ) ^ (-(5 : ℝ) / 2) * (4 : ℝ) ^ n / (243 * Real.sqrt Real.pi)) =
        K * ((n : ℝ) ^ ((5 : ℝ) / 2) * (ρ / 4) ^ n) := by
      rw [div_div_eq_mul_div, div_eq_mul_inv, mul_inv, hinv_rpow, pow_succ, div_pow]
      simp only [K]; ring
    rw [hrew] at h1
    have hK_nn : 0 ≤ K := by positivity
    have h2 : K * ((n : ℝ) ^ ((5 : ℝ) / 2) * (ρ / 4) ^ n) ≤ K * ((n : ℝ) ^ (3 : ℕ) * (ρ / 4) ^ n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrpow_le (by positivity)) hK_nn
    exact le_trans h1 h2
  have hf_nn : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ f n := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hpi : 0 < 243 * Real.sqrt Real.pi := by
      have : 0 < Real.pi := Real.pi_pos
      positivity
    have hrpow_pos : 0 < (n : ℝ) ^ (-(5 : ℝ) / 2) := Real.rpow_pos_of_pos hnpos _
    exact div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hg_zero : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have h0 := tendsto_cube_mul_pow_zero (r := ρ / 4) (by linarith) (by linarith)
    simpa [g, mul_zero] using h0.const_mul K
  have hf_zero : Filter.Tendsto f Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg_zero hf_nn hf_le_g
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique htend hf_zero
  norm_num at h10

end OMA.A002839.Rect

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a002839.main) :=
  OMA.A002839.Rect.disproof_of_exp_bound
    (OMA.A002839.Patch.patchBFreeCount_exp_bound
      (OMA.A002839.Blocks.threeConnCount_le_four_pow
        OMA.A002839.Tutte.tutte_map_summable
        OMA.A002839.Tutte.tutte_map_sum_eq))
