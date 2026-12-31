import OMAStatements.S_mo_460505

-- Reduction mo-460505.R2 of Existence of finite 3-dimensional hyperbolic balanced geometry
-- Credit: @thatoneguy006
-- Thanks to @Harry-Jing for the closed-subspace idea and @para1lel for the pencil approach.

namespace OMA.R_mo_460505_R2

open OMA.S_mo_460505 Set

/-- Seek a uniform linear space admitting local covers in a size gap.
For instance k = 3, m = 13 or k = 4, m = 25 would fit. No rank, generation
or uniqueness of the covers is prescribed. Existence remains conjectural. -/
def H1 : Prop :=
  ∃ (T : Type) (_ : Fintype T) (L : Set (Set T)) (k m : ℕ),
    2 ≤ k ∧ k * k < m ∧ m < 1 + (k - 1) * (1 + (k - 1) * k) ∧ m < Nat.card T ∧
    IsLinearSpace L ∧ (∀ A ∈ L, A.ncard = k) ∧
    ∀ x y z : T, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear L {x, y, z} →
      ∃ D : Set T, IsClosed L D ∧ {x, y, z} ⊆ D ∧ D.ncard = m

/-- Count the lines through x in D, separating those meeting C from those missing C.
Each meeting line hits the closed subset C exactly once. -/
def H2 : Prop :=
  ∀ (T : Type) [Fintype T] (L : Set (Set T)) (k : ℕ), IsLinearSpace L →
    (∀ A ∈ L, A.ncard = k) → ∀ C D : Set T, IsClosed L C → IsClosed L D → C ⊆ D →
      ∀ x ∈ D \ C, D.ncard = 1 + (k - 1) *
        (C.ncard + {A ∈ L | x ∈ A ∧ A ⊆ D \ C}.ncard)

/-- The hull formed inside a closed subspace maps onto the ambient hull. -/
def H3 : Prop :=
  ∀ (T : Type) (L : Set (Set T)), IsLinearSpace L → ∀ U : Set T, IsClosed L U →
    ∀ A : Set U, Subtype.val '' hull {B : Set U | Subtype.val '' B ∈ L} A =
      hull L (Subtype.val '' A)

lemma in_hull {T : Type} (L : Set (Set T)) (A : Set T) : A ⊆ hull L A := by
  intro x hx
  exact mem_sInter.mpr fun _ h => h.1 hx

lemma hull_closed {T : Type} (L : Set (Set T)) (A : Set T) : IsClosed L (hull L A) := by
  intro B hB x hx y hy hxy hxB hyB z hz
  refine mem_sInter.mpr fun C hC => ?_
  exact hC.2 B hB x (mem_sInter.mp hx C hC) y (mem_sInter.mp hy C hC) hxy hxB hyB hz

lemma line_closed {T : Type} {L : Set (Set T)} (hl : IsLinearSpace L)
    {A : Set T} (hA : A ∈ L) : IsClosed L A := by
  intro B hB x hx y hy hxy hxB hyB
  obtain ⟨_, _, hu⟩ := hl.2 x y hxy
  exact ((hu B ⟨hB, hxB, hyB⟩).trans (hu A ⟨hA, hx, hy⟩).symm).subset

lemma gap (h : H2) {T : Type} [Fintype T] {L : Set (Set T)} {k m : ℕ}
    (hl : IsLinearSpace L) (hs : ∀ A ∈ L, A.ncard = k)
    (hm : m < 1 + (k - 1) * (1 + (k - 1) * k))
    (cover : ∀ x y z : T, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear L {x, y, z} →
      ∃ D : Set T, IsClosed L D ∧ {x, y, z} ⊆ D ∧ D.ncard = m)
    (P : Set T) (hP : IsPlane L P) : P.ncard = m := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hn, rfl⟩ := hP
  obtain ⟨D, hD, hsub, hsize⟩ := cover x y z hxy hxz hyz hn
  let C := hull L {x, y, z}
  have hc : IsClosed L C := hull_closed L _
  have hcd : C ⊆ D := fun _ hu => mem_sInter.mp hu D ⟨hsub, hD⟩
  have hxyz : ({x, y, z} : Set T) ⊆ C := in_hull L _
  obtain ⟨A, ⟨ha, hx, hy⟩, _⟩ := hl.2 x y hxy
  have hz : z ∉ A := fun hz =>
    hn ⟨A, ha, insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))⟩
  have hac : A ⊆ C := hc A ha x (hxyz (by simp)) y (hxyz (by simp)) hxy hx hy
  have lower : 1 + (k - 1) * k ≤ C.ncard := by
    rw [h T L k hl hs A C (line_closed hl ha) hc hac z ⟨hxyz (by simp), hz⟩, hs A ha]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _
  have hdc : D ⊆ C := by
    intro w hw
    by_contra hwc
    apply (not_le.mpr hm)
    rw [← hsize, h T L k hl hs C D hc hD hcd w ⟨hw, hwc⟩]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (lower.trans (Nat.le_add_right _ _))) _
  exact (congrArg Set.ncard (Subset.antisymm hcd hdc)).trans hsize

lemma avoid (h : H2) {T : Type} [Fintype T] {L : Set (Set T)} {k m : ℕ}
    (hl : IsLinearSpace L) (hs : ∀ A ∈ L, A.ncard = k)
    (hp : ∀ P, IsPlane L P → P.ncard = m) (hk : 2 ≤ k) (hm : k * k < m) :
    IsLobachevsky L := by
  intro P hP A ha hap x hx
  have hc : IsClosed L P := by
    obtain ⟨a, b, c, _, _, _, _, rfl⟩ := hP
    exact hull_closed L _
  let V := {B ∈ L | x ∈ B ∧ B ⊆ P \ A}
  have he : P.ncard = 1 + (k - 1) * (A.ncard + V.ncard) :=
    h T L k hl hs A P (line_closed hl ha) hc hap x hx
  rw [hs A ha, hp P hP] at he
  have htwo : 1 < V.ncard := by
    by_contra! hsmall
    apply (not_le.mpr hm)
    calc
      m = _ := he
      _ ≤ 1 + (k - 1) * (k + 1) := by gcongr
      _ = k * k := by
        have ht : k - 1 + 1 = k := by omega
        nlinarith
  obtain ⟨B, C, hB, hC, hne⟩ := (Set.one_lt_ncard_iff (s := V)).mp htwo
  exact ⟨B, hB.1, C, hC.1, hne, hB.2.1, hC.2.1, hB.2.2, hC.2.2⟩

lemma restrict_linear {T : Type} {L : Set (Set T)} (hl : IsLinearSpace L)
    (U : Set T) (hc : IsClosed L U) : IsLinearSpace {B : Set U | Subtype.val '' B ∈ L} := by
  constructor
  · intro B hB
    obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy⟩ := hl.1 (Subtype.val '' B) hB
    exact ⟨x, hx, y, hy, fun e => hxy (congrArg Subtype.val e)⟩
  · intro x y hxy
    have hne : x.val ≠ y.val := fun e => hxy (Subtype.ext e)
    obtain ⟨A, ⟨ha, hx, hy⟩, hu⟩ := hl.2 x.val y.val hne
    have hsub := hc A ha x.val x.property y.val y.property hne hx hy
    have him : (Subtype.val : U → T) '' (Subtype.val ⁻¹' A : Set U) = A :=
      image_preimage_eq_of_subset (fun t ht => ⟨⟨t, hsub ht⟩, rfl⟩)
    refine ⟨Subtype.val ⁻¹' A, ⟨?_, hx, hy⟩, ?_⟩
    · change (Subtype.val : U → T) '' (Subtype.val ⁻¹' A : Set U) ∈ L
      rwa [him]
    · rintro B ⟨hB, hbx, hby⟩
      apply Set.image_injective.mpr
        (show Function.Injective (Subtype.val : U → T) from Subtype.val_injective)
      rw [him]
      exact hu _ ⟨hB, ⟨x, hbx, rfl⟩, ⟨y, hby, rfl⟩⟩

lemma outside {T : Type} [Fintype T] {A : Set T} (h : A.ncard < Nat.card T) :
    ∃ x, x ∉ A := by
  by_contra! hall
  have he : A = univ := Set.eq_univ_of_forall hall
  rw [he, Set.ncard_univ] at h
  exact lt_irrefl _ h

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_460505.main := by
  classical
  rintro ⟨T, inst, L, k, m, hk, hm, hgap, hbig, hl, hs, cover⟩ h₂ h₃
  have hp := gap h₂ hl hs hgap cover
  have hkbig : k < Nat.card T := lt_trans (by nlinarith : k < m) hbig
  have htwo : 1 < (univ : Set T).ncard := by rw [Set.ncard_univ]; omega
  obtain ⟨a, b, _, _, hab⟩ := (Set.one_lt_ncard_iff (s := (univ : Set T))).mp htwo
  obtain ⟨A, ⟨ha, haa, hba⟩, hu⟩ := hl.2 a b hab
  obtain ⟨c, hc⟩ := outside (A := A) (by rw [hs A ha]; exact hkbig)
  have hac : a ≠ c := fun e => hc (e ▸ haa)
  have hbc : b ≠ c := fun e => hc (e ▸ hba)
  have hn : ¬ Collinear L {a, b, c} := by
    rintro ⟨B, hb, sub⟩
    have he := hu B ⟨hb, sub (by simp), sub (by simp)⟩
    exact hc (he ▸ sub (show c ∈ ({a, b, c} : Set T) by simp))
  let P := hull L {a, b, c}
  have hP : IsPlane L P := ⟨a, b, c, hab, hac, hbc, hn, rfl⟩
  obtain ⟨d, hd⟩ := outside (A := P) (by rw [hp P hP]; exact hbig)
  have htri : ({a, b, c} : Set T) ⊆ P := in_hull L _
  let U := hull L {a, b, c, d}
  have hU : IsClosed L U := hull_closed L _
  have hgen : ({a, b, c, d} : Set T) ⊆ U := in_hull L _
  have hPU : P ⊆ U := by
    intro t ht
    have hs₀ : ({a, b, c} : Set T) ⊆ {a, b, c, d} := by
      simp [insert_subset_iff, singleton_subset_iff]
    exact mem_sInter.mp ht U ⟨hs₀.trans hgen, hU⟩
  have hmU : m < U.ncard := by
    rw [← hp P hP]
    exact Set.ncard_lt_ncard ⟨hPU, fun h => hd (h (hgen (by simp)))⟩
  let i : U → T := Subtype.val
  let M := {B : Set U | i '' B ∈ L}
  have hi : Function.Injective i := Subtype.val_injective
  have hmline : IsLinearSpace M := restrict_linear hl U hU
  have hms : ∀ B ∈ M, B.ncard = k := by
    intro B hB
    exact (Set.ncard_image_of_injective B hi).symm.trans (hs _ hB)
  have hmp : ∀ Q, IsPlane M Q → Q.ncard = m := by
    rintro Q ⟨x, y, z, hxy, hxz, hyz, hnq, rfl⟩
    rw [← Set.ncard_image_of_injective _ hi]
    have he : i '' hull M {x, y, z} = hull L {i x, i y, i z} := by
      change Subtype.val '' hull M {x, y, z} = _
      refine (h₃ T L hl U hU {x, y, z}).trans ?_
      rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
    rw [he]
    refine hp _ ⟨i x, i y, i z, hi.ne hxy, hi.ne hxz, hi.ne hyz, ?_, rfl⟩
    rintro ⟨B, hB, sub⟩
    have hx := sub (show i x ∈ ({i x, i y, i z} : Set T) by simp)
    have hy := sub (show i y ∈ ({i x, i y, i z} : Set T) by simp)
    have hz := sub (show i z ∈ ({i x, i y, i z} : Set T) by simp)
    have hbU := hU B hB (i x) x.property (i y) y.property (hi.ne hxy) hx hy
    have him : i '' (i ⁻¹' B) = B := image_preimage_eq_of_subset
      (fun t ht => ⟨⟨t, hbU ht⟩, rfl⟩)
    apply hnq
    refine ⟨i ⁻¹' B, ?_, by simp [insert_subset_iff, singleton_subset_iff, hx, hy, hz]⟩
    change i '' (i ⁻¹' B) ∈ L
    rwa [him]
  refine ⟨U, inferInstance, M, hmline, ?_, ⟨?_, ?_⟩, avoid h₂ hmline hms hmp hk hm⟩
  · let x : U := ⟨a, hgen (by simp)⟩
    let y : U := ⟨b, hgen (by simp)⟩
    let z : U := ⟨c, hgen (by simp)⟩
    let w : U := ⟨d, hgen (by simp)⟩
    have he : i '' hull M {x, y, z, w} = U := by
      refine (h₃ T L hl U hU {x, y, z, w}).trans ?_
      rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
    have allU : hull M {x, y, z, w} = univ := by
      apply Set.eq_univ_of_forall
      intro t
      obtain ⟨r, hr, eq⟩ := (show i t ∈ i '' hull M {x, y, z, w} by rw [he]; exact t.property)
      exact hi eq ▸ hr
    have had : a ≠ d := fun e => hd (e ▸ htri (show a ∈ ({a, b, c} : Set T) by simp))
    have hbd : b ≠ d := fun e => hd (e ▸ htri (show b ∈ ({a, b, c} : Set T) by simp))
    have hcd : c ≠ d := fun e => hd (e ▸ htri (show c ∈ ({a, b, c} : Set T) by simp))
    refine ⟨x, y, z, w, ?_, ?_, ?_, allU⟩
    · simp [x, y, z, w, hab, hac, hbc, had, hbd, hcd]
    · rintro ⟨B, hB, sub⟩
      apply hn
      have hsub : ({x, y, z} : Set U) ⊆ {x, y, z, w} := by
        simp [insert_subset_iff, singleton_subset_iff]
      have him : i '' ({x, y, z} : Set U) ⊆ i '' B := image_mono (hsub.trans sub)
      rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton] at him
      exact ⟨i '' B, hB, him⟩
    · intro Q hQ sub
      have hcQ : IsClosed M Q := by
        obtain ⟨r, s, t, _, _, _, _, rfl⟩ := hQ
        exact hull_closed M _
      have ht : hull M {x, y, z, w} ⊆ Q := fun _ ht => mem_sInter.mp ht Q ⟨sub, hcQ⟩
      rw [allU] at ht
      have hQU : U ⊆ i '' Q := fun t h => ⟨⟨t, h⟩, ht (mem_univ _), rfl⟩
      have hb := Set.ncard_le_ncard hQU
      rw [Set.ncard_image_of_injective Q hi, hmp Q hQ] at hb
      exact hmU.not_ge hb
  · intro B hB C hC
    exact (hms B hB).trans (hms C hC).symm
  · intro Q R hQ hR
    exact (hmp Q hQ).trans (hmp R hR).symm

end OMA.R_mo_460505_R2
