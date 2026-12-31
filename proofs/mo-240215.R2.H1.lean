import OMAReductions.R_mo_240215_R2
import Mathlib

-- Credit: @GusEllerm

-- Credit: @bigdegenenergy

namespace OMA.P_mo_240215_R2_H1

open Set TopologicalSpace OMA.S_mo_240215

private structure OpenCover (Z : Type) [TopologicalSpace Z] (k : ℕ) where
  sets : Fin k → Set Z
  isOpen : ∀ j, IsOpen (sets j)
  cover : (⋃ j, sets j) = univ

private lemma consolidate {X : Type*} [TopologicalSpace X] {n k : ℕ}
    (hdim : CoveringDimensionLE X n) (U : Fin k → Set X)
    (ho : ∀ i, IsOpen (U i)) (hc : (⋃ i, U i) = univ) :
    ∃ W : Fin k → Set X, (∀ i, IsOpen (W i)) ∧ (⋃ i, W i) = univ ∧ (∀ i, W i ⊆ U i) ∧
      ∀ x : X, Nat.card {i : Fin k // x ∈ W i} ≤ n + 1 := by
  obtain ⟨m, V, hv, hall, ref, mult⟩ := hdim k U ho hc
  choose φ hφ using ref
  let W : Fin k → Set X := fun i => ⋃ (j : Fin m) (_ : φ j = i), V j
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · intro i
    exact isOpen_iUnion fun j => isOpen_iUnion fun _ => hv j
  · apply eq_univ_of_forall
    intro x
    have hx : x ∈ ⋃ j, V j := by rw [hall]; trivial
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨φ j, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨rfl, hj⟩⟩⟩
  · intro i x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    obtain ⟨rfl, hvj⟩ := mem_iUnion.mp hj
    exact hφ j hvj
  · intro x
    have hsub : ∀ i : {i : Fin k // x ∈ W i}, ∃ j : {j : Fin m // x ∈ V j}, φ j.1 = i.1 := by
      rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp hi
      obtain ⟨hji, hvj⟩ := mem_iUnion.mp hj
      exact ⟨⟨j, hvj⟩, hji⟩
    choose g hg using hsub
    have hinj : Function.Injective g := by
      intro a b hab
      apply Subtype.ext
      have ha := hg a
      have hb := hg b
      rw [hab] at ha
      exact ha.symm.trans hb
    exact (Nat.card_le_card_of_injective g hinj).trans (mult x)

private lemma step_exists {Z : Type} [TopologicalSpace Z] [NormalSpace Z]
    {n k : ℕ} (F : Set Z) (hF : IsClosed F) (hFdim : CoveringDimensionLE F n)
    (C : OpenCover Z k) :
    ∃ p : OpenCover Z k × Set Z,
      (∀ j, p.1.sets j ⊆ C.sets j) ∧
      IsOpen p.2 ∧ F ⊆ p.2 ∧
      ∀ x ∈ p.2, Nat.card {j : Fin k // x ∈ p.1.sets j} ≤ n + 1 := by
  classical
  let UF : Fin k → Set F := fun j => (Subtype.val : F → Z) ⁻¹' C.sets j
  have hUFo : ∀ j, IsOpen (UF j) := fun j => (C.isOpen j).preimage continuous_subtype_val
  have hUFc : (⋃ j, UF j) = univ := by
    rw [← preimage_iUnion, C.cover, preimage_univ]
  obtain ⟨W, hWo, hWc, hWsub, hWmult⟩ := consolidate hFdim UF hUFo hUFc
  choose O hOo hOeq using fun j => isOpen_induced_iff.mp (hWo j)
  let P : Fin k → Set Z := fun j => (O j ∪ Fᶜ) ∩ C.sets j
  have hPo : ∀ j, IsOpen (P j) := fun j => ((hOo j).union hF.isOpen_compl).inter (C.isOpen j)
  have hPc : (⋃ j, P j) = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ F
    · have hmem : (⟨x, hx⟩ : F) ∈ ⋃ j, W j := by rw [hWc]; trivial
      obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
      refine mem_iUnion.mpr ⟨j, ?_, hWsub j hj⟩
      left
      rw [← hOeq j] at hj
      exact hj
    · have hmem : x ∈ ⋃ j, C.sets j := by rw [C.cover]; trivial
      obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
      exact mem_iUnion.mpr ⟨j, Or.inr hx, hj⟩
  have hPfin : ∀ x : Z, {j : Fin k | x ∈ P j}.Finite := fun _ => Set.toFinite _
  obtain ⟨V', hV'c, hV'o, hV'cl⟩ := exists_iUnion_eq_closure_subset hPo hPfin hPc
  let H : Set Z := ⋃ (S : Finset (Fin k)) (_ : S.card = n + 2), ⋂ j ∈ S, closure (V' j)
  let G : Set Z := Hᶜ
  have hHcl : IsClosed H :=
    isClosed_iUnion_of_finite fun S =>
      isClosed_iUnion_of_finite fun _ =>
        isClosed_biInter fun j _ => isClosed_closure
  have hGo : IsOpen G := hHcl.isOpen_compl
  have hFG : F ⊆ G := by
    intro x hx hmem
    obtain ⟨S, hS⟩ := mem_iUnion.mp hmem
    obtain ⟨hScard, hSint⟩ := mem_iUnion.mp hS
    have hinW : ∀ j ∈ S, (⟨x, hx⟩ : F) ∈ W j := by
      intro j hj
      have hxj : x ∈ closure (V' j) := (mem_iInter₂.mp hSint) j hj
      have hP : x ∈ P j := hV'cl j hxj
      have hO : x ∈ O j := hP.1.resolve_right (not_not.mpr hx)
      rw [← hOeq j]
      exact hO
    let f : S → {j : Fin k // (⟨x, hx⟩ : F) ∈ W j} := fun j => ⟨j.1, hinW j.1 j.2⟩
    have hfinj : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.mk.inj h)
    have hle : Nat.card S ≤ Nat.card {j : Fin k // (⟨x, hx⟩ : F) ∈ W j} :=
      Nat.card_le_card_of_injective f hfinj
    have hcardS : Nat.card S = n + 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, hScard]
    have hmul := hWmult ⟨x, hx⟩
    omega
  have hGmult : ∀ x ∈ G, Nat.card {j : Fin k // x ∈ V' j} ≤ n + 1 := by
    intro x hxG
    by_contra hgt
    have hgt : n + 1 < Nat.card {j : Fin k // x ∈ V' j} := Nat.lt_of_not_le hgt
    let A : Finset (Fin k) := Finset.univ.filter (fun j => x ∈ V' j)
    have hAcard : Nat.card {j : Fin k // x ∈ V' j} = A.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hAcard] at hgt
    obtain ⟨S, hSA, hScard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
    apply hxG
    refine mem_iUnion.mpr ⟨S, mem_iUnion.mpr ⟨hScard, mem_iInter₂.mpr ?_⟩⟩
    intro j hj
    have hjA : j ∈ A := hSA hj
    have hxj : x ∈ V' j := (Finset.mem_filter.mp hjA).2
    exact subset_closure hxj
  exact ⟨(⟨V', hV'o, hV'c⟩, G),
    fun j => subset_closure.trans ((hV'cl j).trans Set.inter_subset_right),
    hGo, hFG, hGmult⟩

private noncomputable def stepPair {Z : Type} [TopologicalSpace Z] [NormalSpace Z]
    {n k : ℕ} (F : Set Z) (hF : IsClosed F) (hFdim : CoveringDimensionLE F n)
    (C : OpenCover Z k) : OpenCover Z k × Set Z :=
  Classical.choose (step_exists F hF hFdim C)

private lemma countable_sum_nat {Z : Type} [TopologicalSpace Z] [NormalSpace Z]
    (F : ℕ → Set Z) (n : ℕ)
    (hF : ∀ i, IsClosed (F i)) (hcov : (⋃ i, F i) = univ)
    (hFdim : ∀ i, CoveringDimensionLE (F i) n) :
    CoveringDimensionLE Z n := by
  classical
  intro k U ho hc
  let C0 : OpenCover Z k := ⟨U, ho, hc⟩
  let seq : ℕ → OpenCover Z k :=
    Nat.rec C0 (fun i C => (stepPair (F i) (hF i) (hFdim i) C).1)
  let G : ℕ → Set Z := fun i => (stepPair (F i) (hF i) (hFdim i) (seq i)).2
  have hspec : ∀ i,
      (∀ j, (seq (i + 1)).sets j ⊆ (seq i).sets j) ∧
      IsOpen (G i) ∧ F i ⊆ G i ∧
      ∀ x ∈ G i, Nat.card {j : Fin k // x ∈ (seq (i + 1)).sets j} ≤ n + 1 :=
    fun i => Classical.choose_spec (step_exists (F i) (hF i) (hFdim i) (seq i))
  have hmono : ∀ {a b : ℕ}, a ≤ b → ∀ j, (seq b).sets j ⊆ (seq a).sets j := by
    intro a b hab
    induction hab with
    | refl => intro j; exact Subset.rfl
    | @step m _ ih => intro j; exact (hspec m).1 j |>.trans (ih j)
  let W : Fin k → Set Z := fun j => ⋃ i : ℕ, G i ∩ (seq (i + 1)).sets j
  refine ⟨k, W, ?_, ?_, ?_, ?_⟩
  · intro j
    exact isOpen_iUnion fun i => (hspec i).2.1.inter ((seq (i + 1)).isOpen j)
  · apply eq_univ_of_forall
    intro x
    have hxF : x ∈ ⋃ i, F i := by rw [hcov]; trivial
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxF
    have hxG : x ∈ G i := (hspec i).2.2.1 hi
    have hxS : x ∈ ⋃ j, (seq (i + 1)).sets j := by rw [(seq (i + 1)).cover]; trivial
    obtain ⟨j, hj⟩ := mem_iUnion.mp hxS
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨i, hxG, hj⟩⟩
  · intro j
    refine ⟨j, iUnion_subset fun i => inter_subset_right.trans (hmono (Nat.zero_le (i + 1)) j)⟩
  · intro x
    have hex : ∃ i : ℕ, x ∈ G i := by
      have hxF : x ∈ ⋃ i, F i := by rw [hcov]; trivial
      obtain ⟨i, hi⟩ := mem_iUnion.mp hxF
      exact ⟨i, (hspec i).2.2.1 hi⟩
    let i0 := Nat.find hex
    have hi0 : x ∈ G i0 := Nat.find_spec hex
    have hmin : ∀ i : ℕ, x ∈ G i → i0 ≤ i := fun i hi => Nat.find_min' hex hi
    have hsub : ∀ j : Fin k, x ∈ W j → x ∈ (seq (i0 + 1)).sets j := by
      intro j hj
      obtain ⟨i, hxiG, hxiS⟩ := mem_iUnion.mp hj
      have hle : i0 + 1 ≤ i + 1 := Nat.succ_le_succ (hmin i hxiG)
      exact hmono hle j hxiS
    let f : {j : Fin k // x ∈ W j} → {j : Fin k // x ∈ (seq (i0 + 1)).sets j} :=
      fun j => ⟨j.1, hsub j.1 j.2⟩
    have hfinj : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.mk.inj h)
    exact (Nat.card_le_card_of_injective f hfinj).trans ((hspec i0).2.2.2 x hi0)

end OMA.P_mo_240215_R2_H1

theorem OMA.solution : OMA.R_mo_240215_R2.H1 := by
  intro Z _ _ _ ι _ F n hF hcov hFdim
  let _ : MetricSpace Z := TopologicalSpace.metrizableSpaceMetric Z
  rcases isEmpty_or_nonempty ι with hι | hι
  · intro k U _ _
    have hZ : IsEmpty Z := by
      refine ⟨fun x => ?_⟩
      have hx : x ∈ ⋃ i, F i := by rw [hcov]; trivial
      obtain ⟨i, _⟩ := Set.mem_iUnion.mp hx
      exact IsEmpty.false i
    refine ⟨0, Fin.elim0, fun j => Fin.elim0 j, ?_, fun j => Fin.elim0 j, fun x => hZ.elim x⟩
    ext x
    exact hZ.elim x
  · obtain ⟨e, he⟩ := exists_surjective_nat ι
    have hcov' : (⋃ i : ℕ, F (e i)) = Set.univ := by
      rw [← hcov]
      ext x
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨i, hi⟩; exact ⟨e i, hi⟩
      · rintro ⟨j, hj⟩
        obtain ⟨i, rfl⟩ := he j
        exact ⟨i, hj⟩
    exact OMA.P_mo_240215_R2_H1.countable_sum_nat (fun i => F (e i)) n
      (fun i => hF (e i)) hcov' (fun i => hFdim (e i))
