import OMAReductions.R_mo_478297_R1_H2_R1_H4_R1_H4_R1

-- Credit: @s618392
-- The statement of mo-478297.R1.H2.R1.H4.R1.H4.R1.H1 is word for word the statement of mo-478297.R2.H3.R1.H1;
-- the merged proof of that step (by @bigdegenenergy) is reused here with only the names changed.

-- The free-product corner estimate in Theorem 3.1 of OpenAI's
-- Kadison's similarity theorem through uniform derivation estimates (2026).
-- https://github.com/openai/math/tree/main/preprints/Kadisons-similarity-theorem-through-uniform-derivation-estimates-September-23-2026

namespace FreeProductCorner

-- Reduced-word calculations common to the credited proofs of symmetrization,
-- columns, propagation, free compression, and matrix entries below.
namespace ReducedWords

open scoped InnerProductSpace ComplexOrder BigOperators
open Complex ContinuousLinearMap

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma adjL (x : E →L[ℂ] E) (ξ η : E) : ⟪x ξ, η⟫_ℂ = ⟪ξ, (star x) η⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

private lemma adjR (x : E →L[ℂ] E) (ξ η : E) : ⟪ξ, x η⟫_ℂ = ⟪(star x) ξ, η⟫_ℂ := by
  rw [adjL, star_star]

/-- A closed subspace that is invariant under `g` and `star g` has a projection that commutes with `g`. -/
private lemma proj_commute (Z : Submodule ℂ E) [Z.HasOrthogonalProjection] (g : E →L[ℂ] E)
    (h1 : ∀ z ∈ Z, g z ∈ Z) (h2 : ∀ z ∈ Z, (star g) z ∈ Z) :
    g * Z.starProjection = Z.starProjection * g := by
  ext ξ
  change g (Z.starProjection ξ) = Z.starProjection (g ξ)
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact h1 _ (Submodule.starProjection_apply_mem _ _)
  · intro w hw
    rw [← map_sub, adjL]
    exact Submodule.starProjection_inner_eq_zero ξ _ (h2 w hw)

private lemma insq (ξ : E) : ⟪ξ, ξ⟫_ℂ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

/-- Alternating words of centered letters. -/
private def Good (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (l : List (Bool × (E →L[ℂ] E))) :
    Prop :=
  l.IsChain (fun a b => a.1 ≠ b.1) ∧ ∀ a ∈ l, a.2 ∈ Y a.1 ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0

private def wv (Ω : E) (l : List (Bool × (E →L[ℂ] E))) : E := (l.map Prod.snd).prod Ω

/-- Closed span of the words that do not start with a letter of colour `c`. -/
private def US (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (c : Bool) : Submodule ℂ E :=
  (Submodule.span ℂ {ξ | ∃ l, Good Y Ω l ∧ (∀ a ∈ l.head?, a.1 ≠ c) ∧ ξ = wv Ω l}).topologicalClosure

/-- Closed span of the words that start with a letter of colour `c`. -/
private def VS (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (c : Bool) : Submodule ℂ E :=
  (Submodule.span ℂ {ξ | ∃ l, Good Y Ω l ∧ (∃ a ∈ l.head?, a.1 = c) ∧ ξ = wv Ω l}).topologicalClosure
variable {Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E}


private lemma clspan_map {S : Set E} {W : Submodule ℂ E} (hW : IsClosed (W : Set E)) (x : E →L[ℂ] E)
    (h : ∀ ξ ∈ S, x ξ ∈ W) {ξ : E} (hξ : ξ ∈ (Submodule.span ℂ S).topologicalClosure) : x ξ ∈ W := by
  have h1 : Submodule.span ℂ S ≤ W.comap (x : E →ₗ[ℂ] E) := Submodule.span_le.mpr h
  have h2 : IsClosed ((W.comap (x : E →ₗ[ℂ] E) : Submodule ℂ E) : Set E) :=
    hW.preimage x.continuous
  exact Submodule.topologicalClosure_minimal _ h1 h2 hξ

private lemma wv_mem_U {c : Bool} {l} (h : Good Y Ω l) (h' : ∀ a ∈ l.head?, a.1 ≠ c) :
    wv Ω l ∈ US Y Ω c :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨l, h, h', rfl⟩)

private lemma wv_mem_V {c : Bool} {l} (h : Good Y Ω l) (h' : ∃ a ∈ l.head?, a.1 = c) :
    wv Ω l ∈ VS Y Ω c :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨l, h, h', rfl⟩)

private lemma good_nil : Good Y Ω [] := ⟨List.isChain_nil, by simp⟩

private lemma vac_mem_U (c : Bool) : Ω ∈ US Y Ω c := by
  have h := wv_mem_U (Y := Y) (Ω := Ω) (c := c) (l := []) good_nil (by simp)
  have e : wv Ω [] = Ω := by simp [wv]
  rwa [e] at h

private lemma good_cons {c : Bool} {x : E →L[ℂ] E} {l} (hx : x ∈ Y c) (h0 : ⟪x Ω, Ω⟫_ℂ = 0)
    (h : Good Y Ω l) (h' : ∀ a ∈ l.head?, a.1 ≠ c) : Good Y Ω ((c, x) :: l) := by
  refine ⟨List.isChain_cons.mpr ⟨fun a ha => (h' a ha).symm, h.1⟩, ?_⟩
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨hx, h0⟩
  · exact h.2 a ha

private lemma mul_U {c : Bool} {x : E →L[ℂ] E} (hx : x ∈ Y c) (h0 : ⟪x Ω, Ω⟫_ℂ = 0) {u : E}
    (hu : u ∈ US Y Ω c) : x u ∈ VS Y Ω c := by
  refine clspan_map (Submodule.isClosed_topologicalClosure _) x ?_ hu
  rintro _ ⟨l, hl, hl', rfl⟩
  have h := wv_mem_V (good_cons hx h0 hl hl') ⟨(c, x), by simp, rfl⟩
  have e : wv Ω ((c, x) :: l) = x (wv Ω l) := by simp [wv]
  rwa [e] at h

private lemma V_le_U {c c' : Bool} (h : c ≠ c') : VS Y Ω c ≤ US Y Ω c' := by
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro _ ⟨l, hl, ⟨a, ha, hac⟩, rfl⟩
  refine ⟨l, hl, ?_, rfl⟩
  intro b hb
  have : a = b := Option.mem_unique ha hb
  rw [← this, hac]; exact h

private lemma center_zero (hΩ : ‖Ω‖ = 1) (x : E →L[ℂ] E) :
    ⟪(x - (starRingEnd ℂ ⟪x Ω, Ω⟫_ℂ) • (1 : E →L[ℂ] E)) Ω, Ω⟫_ℂ = 0 := by
  rw [ContinuousLinearMap.sub_apply, inner_sub_left, ContinuousLinearMap.smul_apply,
    inner_smul_left, one_apply_eq_self, insq, hΩ]
  simp

private lemma center_mem {c : Bool} {x : E →L[ℂ] E} (hx : x ∈ Y c) (t : ℂ) :
    x - t • (1 : E →L[ℂ] E) ∈ Y c :=
  sub_mem hx ((Y c).smul_mem (one_mem _) t)

private lemma wv_star (l : List (Bool × (E →L[ℂ] E))) :
    ((l.map fun a => (a.1, star a.2)).reverse.map Prod.snd).prod = star (l.map Prod.snd).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.reverse_cons, List.map_append, List.prod_append, List.prod_cons,
      star_mul, List.map_nil, List.prod_nil, mul_one]
    rw [ih]

private lemma words_orth (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) {c : Bool}
    {l m} (hl : Good Y Ω l) (hl' : ∀ a ∈ l.head?, a.1 ≠ c) (hm : Good Y Ω m)
    (hm' : ∃ a ∈ m.head?, a.1 = c) : ⟪wv Ω l, wv Ω m⟫_ℂ = 0 := by
  have key := hfree ((m.map fun a => (a.1, star a.2)).reverse ++ l) ?_ ⟨?_, ?_⟩
  · unfold wv at key ⊢
    rw [List.map_append, List.prod_append, wv_star, mul_apply_eq_comp, adjL, star_star] at key
    exact key
  · obtain ⟨a, ha, -⟩ := hm'
    intro h
    have h2 := (List.append_eq_nil_iff.mp h).1
    simp only [List.reverse_eq_nil_iff, List.map_eq_nil_iff] at h2
    subst h2; simp at ha
  · rw [List.isChain_append]
    refine ⟨?_, hl.1, ?_⟩
    · rw [List.isChain_reverse, List.isChain_map]
      exact hm.1.imp fun a b h => h.symm
    · intro x hx y hy
      obtain ⟨a, ha, hac⟩ := hm'
      rw [List.getLast?_reverse, List.head?_map] at hx
      rw [Option.mem_def] at ha
      rw [ha] at hx
      simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hx
      rw [← hx]
      change a.1 ≠ y.1
      rw [hac]; exact (hl' y hy).symm
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · rw [List.mem_reverse, List.mem_map] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      refine ⟨star_mem (hm.2 b hb).1, ?_⟩
      change ⟪(star b.2) Ω, Ω⟫_ℂ = 0
      rw [adjL, star_star]
      exact inner_eq_zero_symm.mp (hm.2 b hb).2
    · exact hl.2 a ha

private lemma U_orth_V (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) {c : Bool}
    {u v : E} (hu : u ∈ US Y Ω c) (hv : v ∈ VS Y Ω c) : ⟪u, v⟫_ℂ = 0 := by
  have h1 : VS Y Ω c ≤ (US Y Ω c)ᗮ := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_orthogonal _)
    rintro _ ⟨m, hm, hm', rfl⟩
    rw [US, Submodule.orthogonal_closure]
    refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨l, hl, hl', rfl⟩ := hx; exact words_orth hfree hl hl' hm hm'
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  exact (Submodule.mem_orthogonal _ _).mp (h1 hv) u hu

/-- All words together. -/
private lemma words_dense {L : StarSubalgebra ℂ (E →L[ℂ] E)} (hΩ : ‖Ω‖ = 1)
    (hcyc : Dense {ξ : E | ∃ x ∈ L, ξ = x Ω})
    (hL : Set.centralizer (Set.centralizer ((Y true : Set (E →L[ℂ] E)) ∪ Y false)) = L) :
    (Submodule.span ℂ {ξ | ∃ l, Good Y Ω l ∧ ξ = wv Ω l}).topologicalClosure = ⊤ := by
  set Z := (Submodule.span ℂ {ξ | ∃ l, Good Y Ω l ∧ ξ = wv Ω l}).topologicalClosure with hZ
  have hZc : IsClosed (Z : Set E) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace Z := hZc.completeSpace_coe
  have hmem : ∀ l, Good Y Ω l → wv Ω l ∈ Z := fun l hl =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨l, hl, rfl⟩)
  have hinv : ∀ c, ∀ x ∈ Y c, ∀ z ∈ Z, x z ∈ Z := by
    intro c x hx z hz
    refine clspan_map hZc x ?_ hz
    rintro _ ⟨l, hl, rfl⟩
    have gen : ∀ (y : E →L[ℂ] E), y ∈ Y c → ∀ m, Good Y Ω m → (∀ a ∈ m.head?, a.1 ≠ c) →
        y (wv Ω m) ∈ Z := by
      intro y hy m hm hm'
      set t := (starRingEnd ℂ ⟪y Ω, Ω⟫_ℂ)
      have h1 := hmem _ (good_cons (center_mem hy t) (center_zero hΩ y) hm hm')
      have h2 := Z.add_mem h1 (Z.smul_mem t (hmem m hm))
      have h3 : wv Ω ((c, y - t • (1 : E →L[ℂ] E)) :: m) + t • wv Ω m = y (wv Ω m) := by
        simp [wv, sub_mul]
      rwa [h3] at h2
    cases l with
    | nil => exact gen x hx [] good_nil (by simp)
    | cons a m =>
      by_cases hac : a.1 = c
      · obtain ⟨c', y⟩ := a
        simp only at hac
        subst hac
        have hgm : Good Y Ω m := ⟨(List.isChain_cons.mp hl.1).2, fun b hb => hl.2 b (by simp [hb])⟩
        have := gen (x * y) (mul_mem hx (hl.2 (c', y) (by simp)).1) m hgm
          (fun b hb => ((List.isChain_cons.mp hl.1).1 b hb).symm)
        have e : (x * y) (wv Ω m) = x (wv Ω ((c', y) :: m)) := by simp [wv]
        rwa [e] at this
      · exact gen x hx (a :: m) hl (by simpa using hac)
  have hcom : ∀ g ∈ (Y true : Set (E →L[ℂ] E)) ∪ Y false,
      g * Z.starProjection = Z.starProjection * g := by
    rintro g (hg | hg)
    · exact proj_commute Z g (hinv true g hg) (hinv true _ (star_mem hg))
    · exact proj_commute Z g (hinv false g hg) (hinv false _ (star_mem hg))
  have hΩZ : Ω ∈ Z := by
    have h := hmem [] good_nil
    have e : wv Ω [] = Ω := by simp [wv]
    rwa [e] at h
  have hsub : {ξ : E | ∃ x ∈ L, ξ = x Ω} ⊆ (Z : Set E) := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ Set.centralizer (Set.centralizer ((Y true : Set (E →L[ℂ] E)) ∪ Y false)) := by
      rw [hL]; exact hx
    have h1 := hx' Z.starProjection (fun g hg => hcom g hg)
    have h2 := congrArg (fun f : E →L[ℂ] E => f Ω) h1
    simp only [mul_apply_eq_comp] at h2
    rw [Submodule.starProjection_eq_self_iff.mpr hΩZ] at h2
    rw [← h2]
    exact Submodule.starProjection_apply_mem _ _
  rw [eq_top_iff]
  intro ξ _
  exact hZc.closure_subset_iff.mpr hsub (hcyc ξ)

private lemma Uperp_le_V {L : StarSubalgebra ℂ (E →L[ℂ] E)} (hΩ : ‖Ω‖ = 1)
    (hcyc : Dense {ξ : E | ∃ x ∈ L, ξ = x Ω})
    (hL : Set.centralizer (Set.centralizer ((Y true : Set (E →L[ℂ] E)) ∪ Y false)) = L)
    (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) (c : Bool) :
    (US Y Ω c)ᗮ ≤ VS Y Ω c := by
  intro z hz
  have hVc : IsClosed (VS Y Ω c : Set E) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace (VS Y Ω c) := hVc.completeSpace_coe
  set v := (VS Y Ω c).starProjection z with hv
  have hvV : v ∈ VS Y Ω c := Submodule.starProjection_apply_mem _ _
  have h1 : ∀ w ∈ (Submodule.span ℂ {ξ | ∃ l, Good Y Ω l ∧ ξ = wv Ω l}).topologicalClosure,
      w ∈ (Submodule.span ℂ {z - v})ᗮ := by
    refine fun w hw => Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_orthogonal _) hw
    rintro _ ⟨l, hl, rfl⟩
    refine Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ?_
    by_cases h : ∃ a ∈ l.head?, a.1 = c
    · exact Submodule.starProjection_inner_eq_zero z _ (wv_mem_V hl h)
    · push_neg at h
      have hu := wv_mem_U hl h
      rw [inner_sub_left, inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hz _ hu),
        inner_eq_zero_symm.mp (U_orth_V hfree hu hvV), sub_zero]
  rw [words_dense hΩ hcyc hL] at h1
  have h2 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (h1 (z - v) trivial)
  have h3 : z = v := sub_eq_zero.mp (inner_self_eq_zero.mp h2)
  rw [h3]; exact hvV

/-- Slicing: a letter of colour `c` acts on `US c` by its trace, up to orthogonal terms. -/
private lemma slice (hΩ : ‖Ω‖ = 1)
    (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) {c : Bool} {x : E →L[ℂ] E}
    (hx : x ∈ Y c) {u w : E} (hu : u ∈ US Y Ω c) (hw : w ∈ US Y Ω c) :
    ⟪x u, w⟫_ℂ = ⟪x Ω, Ω⟫_ℂ * ⟪u, w⟫_ℂ := by
  set t := (starRingEnd ℂ ⟪x Ω, Ω⟫_ℂ) with ht
  have h1 := mul_U (center_mem hx t) (center_zero hΩ x) hu
  have h2 := inner_eq_zero_symm.mp (U_orth_V hfree hw h1)
  rw [ContinuousLinearMap.sub_apply, inner_sub_left, ContinuousLinearMap.smul_apply,
    inner_smul_left, one_apply_eq_self, sub_eq_zero] at h2
  rw [h2, ht, RingHomCompTriple.comp_apply, RingHom.id_apply]

private lemma slice_norm (hΩ : ‖Ω‖ = 1)
    (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) {c : Bool} {x : E →L[ℂ] E}
    (hx : x ∈ Y c) {u : E} (hu : u ∈ US Y Ω c) : ‖x u‖ = ‖x Ω‖ * ‖u‖ := by
  have h1 := slice hΩ hfree (mul_mem (star_mem hx) hx) hu hu
  rw [mul_apply_eq_comp, mul_apply_eq_comp, adjL (star x), adjL (star x), star_star, insq,
    insq, insq] at h1
  have h2 : ‖x u‖ ^ 2 = ‖x Ω‖ ^ 2 * ‖u‖ ^ 2 := by exact_mod_cast h1
  rw [← mul_pow] at h2
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2

end

end ReducedWords

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4e3f2ae8e5cd6433495f0b70baf278e8c8eb6c04/reductions/mo-478297.R1.H2.R1.H4.R1.H4.R1.H1.R1.lean
/-!
Reduction of the free-product corner estimate `mo-478297.R1.H2.R1.H4.R1.H4.R1.H1` to four lemmas.
The mathematical route is that of Sections 3 to 5 of the preprint
`Kadison's similarity theorem through uniform derivation estimates` (OpenAI, 23 September 2026).

- `H1`: symmetrization and word structure (Lemmas 3.3 to 3.5 there).
- `H2`: full columns from a small corner (Lemma 4.1 there).
- `H3`: propagation along repeated letters (Lemma 4.2 there).
- `H4`: free compression and Fourier coefficients (Lemmas 5.1 and 5.2 and formula (32) there).

`main` compares `K` with its values on the words `e (s d)^k`, `k < N`, and tests the commutator with
the corner element `h` of `H4` against the constant vector; the Hankel part has a uniform lower bound.
-/


namespace Corner

open scoped InnerProductSpace ComplexOrder BigOperators
open Complex ContinuousLinearMap

/-- Symmetrization and word structure: `G` may be replaced by an operator `K` that also commutes with
the conjugation action of the unitary groups of the matrix algebras. By invariant theory `K` and `K*`
preserve the word levels and act only on the `A` letters of a word with one repeated `D` letter. -/
def H1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (L D A : StarSubalgebra ℂ (E →L[ℂ] E)) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (N : ℕ) (ε : ℝ) (G e s : E →L[ℂ] E),
    ‖Ω‖ = 1 → (∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) →
    Dense {ξ : E | ∃ x ∈ L, ξ = x Ω} →
    Set.centralizer (Set.centralizer ((D : Set (E →L[ℂ] E)) ∪ A)) = L →
    Monotone F → (∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) →
    Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = D →
    Set.centralizer (Set.centralizer (A : Set (E →L[ℂ] E))) = A →
    (∀ l : List (Bool × (E →L[ℂ] E)), l ≠ [] → l.IsChain (fun a b => a.1 ≠ b.1) →
      (∀ a ∈ l, (a.1 = true → a.2 ∈ D) ∧ (a.1 = false → a.2 ∈ A) ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0) →
      ⟪(l.map Prod.snd).prod Ω, Ω⟫_ℂ = 0) →
    2 ≤ N → 0 ≤ ε → (∀ x ∈ D, G * x = x * G) → e ∈ D → IsStarProjection e → ⟪e Ω, Ω⟫_ℂ = 1 / (N : ℂ) →
    (∀ x ∈ L, e * x = x → x * e = x → ‖G * x - x * G‖ ≤ ε * ‖x‖) → s ∈ A → star s = s → s * s = 1 → ⟪s Ω, Ω⟫_ℂ = 0 →
    ∃ K : E →L[ℂ] E, (∀ x ∈ D, K * x = x * K) ∧
      (∀ x ∈ L, e * x = x → x * e = x → ‖K * x - x * K‖ ≤ ε * ‖x‖) ∧
      (∀ a ∈ A, ∀ b ∈ A, ⟪(K * s - s * K) (a Ω), b Ω⟫_ℂ = ⟪(G * s - s * G) (a Ω), b Ω⟫_ℂ) ∧
      ∀ T : E →L[ℂ] E, (T = K ∨ T = star K) →
        (∀ a ∈ A, T (a Ω) ∈ closure {ξ : E | ∃ b ∈ A, ξ = b Ω}) ∧
        (∀ (k : ℕ), ∀ a ∈ A, ∀ u ∈ D, ∀ v ∈ D, ∀ x ∈ D, ∀ y ∈ D,
          ‖x Ω‖ = 1 → ‖y Ω‖ = 1 → ⟪x Ω, Ω⟫_ℂ = 0 → ⟪y Ω, Ω⟫_ℂ = 0 →
          ‖(T * (u * (s * x) ^ k) - u * (s * x) ^ k * T) (a Ω)‖ * ‖v Ω‖ =
            ‖(T * (v * (s * y) ^ k) - v * (s * y) ^ k * T) (a Ω)‖ * ‖u Ω‖) ∧
        ∀ (j k : ℕ), j ≠ k → ∀ a ∈ A, ∀ u ∈ D, ∀ x ∈ D, ‖x Ω‖ = 1 → ⟪x Ω, Ω⟫_ℂ = 0 →
          ⟪(T * (u * (s * x) ^ j) - u * (s * x) ^ j * T) (a Ω),
            (T * (u * (s * x) ^ k) - u * (s * x) ^ k * T) (a Ω)⟫_ℂ = 0

/-- Full columns: an operator that commutes with `D` and has small commutators with one corner of `L`
is close to a right multiplication on each column `L r` with `r` of small trace. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (L D A : StarSubalgebra ℂ (E →L[ℂ] E)) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (N : ℕ) (ε : ℝ) (G e : E →L[ℂ] E),
    ‖Ω‖ = 1 → (∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) →
    Dense {ξ : E | ∃ x ∈ L, ξ = x Ω} →
    Set.centralizer (Set.centralizer ((D : Set (E →L[ℂ] E)) ∪ A)) = L →
    Monotone F → (∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) →
    Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = D →
    Set.centralizer (Set.centralizer (A : Set (E →L[ℂ] E))) = A →
    (∀ l : List (Bool × (E →L[ℂ] E)), l ≠ [] → l.IsChain (fun a b => a.1 ≠ b.1) →
      (∀ a ∈ l, (a.1 = true → a.2 ∈ D) ∧ (a.1 = false → a.2 ∈ A) ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0) →
      ⟪(l.map Prod.snd).prod Ω, Ω⟫_ℂ = 0) →
    2 ≤ N → 0 ≤ ε → (∀ x ∈ D, G * x = x * G) → e ∈ D → IsStarProjection e → ⟪e Ω, Ω⟫_ℂ = 1 / (N : ℂ) →
    (∀ x ∈ L, e * x = x → x * e = x → ‖G * x - x * G‖ ≤ ε * ‖x‖) →
    ∀ r ∈ L, IsStarProjection r → (⟪r Ω, Ω⟫_ℂ).re ≤ 1 / (N : ℝ) →
      ∃ b ∈ L, r * b = b ∧ ∀ x ∈ L, ‖G ((x * r) Ω) - (x * b) Ω‖ ≤ c * ε * ‖(x * r) Ω‖

/-- Propagation: the column estimate controls the commutator with the words `u (s x)^k` for suitable
unit letters `u, x ∈ D`, with an error that does not depend on `k`. -/
def H3 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (L D A : StarSubalgebra ℂ (E →L[ℂ] E)) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (t δ : ℝ) (T s : E →L[ℂ] E),
    ‖Ω‖ = 1 → (∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) →
    Dense {ξ : E | ∃ x ∈ L, ξ = x Ω} →
    Set.centralizer (Set.centralizer ((D : Set (E →L[ℂ] E)) ∪ A)) = L →
    Monotone F → (∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) →
    Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = D →
    Set.centralizer (Set.centralizer (A : Set (E →L[ℂ] E))) = A →
    (∀ l : List (Bool × (E →L[ℂ] E)), l ≠ [] → l.IsChain (fun a b => a.1 ≠ b.1) →
      (∀ a ∈ l, (a.1 = true → a.2 ∈ D) ∧ (a.1 = false → a.2 ∈ A) ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0) →
      ⟪(l.map Prod.snd).prod Ω, Ω⟫_ℂ = 0) →
    s ∈ A → star s = s → s * s = 1 → ⟪s Ω, Ω⟫_ℂ = 0 → 0 < t → 0 ≤ δ → (∀ x ∈ D, T * x = x * T) →
    (∀ a ∈ A, T (a Ω) ∈ closure {ξ : E | ∃ b ∈ A, ξ = b Ω}) →
    (∀ r ∈ L, IsStarProjection r → (⟪r Ω, Ω⟫_ℂ).re ≤ t →
      ∃ b ∈ L, r * b = b ∧ ∀ x ∈ L, ‖T ((x * r) Ω) - (x * b) Ω‖ ≤ δ * ‖(x * r) Ω‖) →
    ∀ (k : ℕ), ∀ a ∈ A, ∀ η : ℝ, 0 < η → ∃ u ∈ D, ∃ x ∈ D,
      ‖u Ω‖ = 1 ∧ ‖x Ω‖ = 1 ∧ ⟪x Ω, Ω⟫_ℂ = 0 ∧
      ‖(T * (u * (s * x) ^ k) - u * (s * x) ^ k * T) (a Ω)‖ ≤ 2 * δ * ‖a Ω‖ + η

/-- Free compression and Hankel form: the corner `e L e` contains an element of norm at most `6 / N`
whose compression to the words `e (s d)^k` is an explicit Toeplitz plus Hankel form. -/
def H4 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (L D A : StarSubalgebra ℂ (E →L[ℂ] E)) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (N : ℕ) (e s : E →L[ℂ] E),
    ‖Ω‖ = 1 → (∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) →
    Dense {ξ : E | ∃ x ∈ L, ξ = x Ω} →
    Set.centralizer (Set.centralizer ((D : Set (E →L[ℂ] E)) ∪ A)) = L →
    Monotone F → (∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) →
    Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = D →
    Set.centralizer (Set.centralizer (A : Set (E →L[ℂ] E))) = A →
    (∀ l : List (Bool × (E →L[ℂ] E)), l ≠ [] → l.IsChain (fun a b => a.1 ≠ b.1) →
      (∀ a ∈ l, (a.1 = true → a.2 ∈ D) ∧ (a.1 = false → a.2 ∈ A) ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0) →
      ⟪(l.map Prod.snd).prod Ω, Ω⟫_ℂ = 0) →
    2 ≤ N → e ∈ D → IsStarProjection e → ⟪e Ω, Ω⟫_ℂ = 1 / (N : ℂ) →
    s ∈ A → star s = s → s * s = 1 → ⟪s Ω, Ω⟫_ℂ = 0 →
    ∃ d ∈ D, star d = d ∧ d * d = 1 ∧ ⟪d Ω, Ω⟫_ℂ = 0 ∧ d * e = e ∧
      (∀ a ∈ A, ‖(∑ k ∈ Finset.range N, e * (s * d) ^ k) (a Ω)‖ ≤ ‖a Ω‖) ∧
      ∃ h ∈ L, e * h = h ∧ h * e = h ∧ ‖h‖ ≤ 6 / (N : ℝ) ∧
        ∀ (j k : ℕ), ∀ a ∈ A, ∀ b ∈ A,
          ⟪(h * (e * (s * d) ^ k)) (a Ω), (e * (s * d) ^ j) (b Ω)⟫_ℂ =
            ((2 / (N : ℝ) ^ 2 * (Real.sin (((j : ℝ) - k) / (2 * N)) / (Real.pi * ((j : ℝ) - k))) : ℝ) : ℂ)
              * ⟪a Ω, b Ω⟫_ℂ +
            ((2 / (N : ℝ) ^ 2 * (Real.sin (((j : ℝ) + k + 1) / (2 * N)) /
              (Real.pi * ((j : ℝ) + k + 1))) : ℝ) : ℂ) * ⟪(s * a) Ω, b Ω⟫_ℂ

section Helpers

private lemma norm_sum_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (R : ℕ → E) (N : ℕ) (C : ℝ) (hC : 0 ≤ C) (hR : ∀ k, ‖R k‖ ^ 2 ≤ C ^ 2 / N) (hN : 0 < N)
    (ho : ∀ j k, j ≠ k → ⟪R j, R k⟫_ℂ = 0) : ‖∑ k ∈ Finset.range N, R k‖ ≤ C := by
  have h1 : ∀ n : ℕ, ‖∑ k ∈ Finset.range n, R k‖ ^ 2 ≤ n * (C ^ 2 / N) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h0 : ⟪∑ k ∈ Finset.range n, R k, R n⟫_ℂ = 0 := by
        rw [sum_inner]
        exact Finset.sum_eq_zero fun k hk => ho k n (by have := Finset.mem_range.mp hk; omega)
      have h2 := norm_add_sq (𝕜 := ℂ) (∑ k ∈ Finset.range n, R k) (R n)
      rw [h0] at h2
      simp only [map_zero, mul_zero, add_zero] at h2
      rw [h2]
      push_cast
      nlinarith [hR n]
  have h2 := h1 N
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [mul_div_cancel₀ _ hN'.ne'] at h2
  exact (sq_le_sq₀ (norm_nonneg _) hC).mp h2

private lemma hankel_lower (N : ℕ) (hN : 2 ≤ N) (j k : ℕ) (hj : j < N) (hk : k < N) :
    1 / (Real.pi ^ 2 * N) ≤ Real.sin (((j : ℝ) + k + 1) / (2 * N)) / (Real.pi * ((j : ℝ) + k + 1)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hpi := Real.pi_pos
  have hl : (0 : ℝ) < (j : ℝ) + k + 1 := by positivity
  have hjk : (j : ℝ) + k + 1 ≤ 2 * N := by exact_mod_cast (by omega : j + k + 1 ≤ 2 * N)
  have hx1 : ((j : ℝ) + k + 1) / (2 * N) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact hjk
  have hs := Real.mul_le_sin (x := ((j : ℝ) + k + 1) / (2 * N)) (by positivity)
    (by linarith [Real.pi_gt_three])
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) hs
  field_simp

private lemma word_bound {E : Type*} [NormedAddCommGroup E] {R Q : E} {p q δ α : ℝ}
    (hq : q = 1) (hp : 0 ≤ p) (h : ‖R‖ * q = ‖Q‖ * p) (hQ : ‖Q‖ ≤ α + δ) :
    ‖R‖ ≤ (α + δ) * p := by
  rw [hq, mul_one] at h
  rw [h]
  exact mul_le_mul_of_nonneg_right hQ hp

private lemma final_arith {n X x y ε c σ : ℝ} (hn : 0 < n) (hσ : 2 / (Real.pi ^ 2 * n) ≤ σ)
    (hX : 0 ≤ X)
    (h : σ * X ≤ 6 / n * (ε + 4 * (c * ε)) * x * y) :
    X ≤ 3 * Real.pi ^ 2 * (1 + 4 * c) * ε * x * y := by
  have hpi := Real.pi_pos
  have h1 : 2 / (Real.pi ^ 2 * n) * X ≤ 6 / n * (ε + 4 * (c * ε)) * x * y :=
    (mul_le_mul_of_nonneg_right hσ hX).trans h
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Real.pi ^ 2 * n / 2)
  have e1 : Real.pi ^ 2 * n / 2 * (2 / (Real.pi ^ 2 * n) * X) = X := by field_simp
  have e2 : Real.pi ^ 2 * n / 2 * (6 / n * (ε + 4 * (c * ε)) * x * y) =
      3 * Real.pi ^ 2 * (1 + 4 * c) * ε * x * y := by field_simp; ring
  rwa [e1, e2] at h2

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4
  obtain ⟨c, hc, h2⟩ := h2
  refine ⟨3 * Real.pi ^ 2 * (1 + 4 * c), by positivity, ?_⟩
  intro E _ _ _ L D A F Ω N ε G e s hΩ htr hcyc hL hF hFm hD hA hfree hN hε hG heD hep heτ hcor
    hsA hss hs2 hs0 a ha b hb
  obtain ⟨K, hKD, hKcor, hKeq, hKT⟩ := h1 E L D A F Ω N ε G e s hΩ htr hcyc hL hF hFm hD hA hfree
    hN hε hG heD hep heτ hcor hsA hss hs2 hs0
  obtain ⟨d, hdD, hds, hd2, hd0, hde, hWn, h, hhL, heh, hhe, hhn, hform⟩ :=
    h4 E L D A F Ω N e s hΩ htr hcyc hL hF hFm hD hA hfree hN heD hep heτ hsA hss hs2 hs0
  rw [← hKeq a ha b hb]
  have hN0 : 0 < N := by omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hδ : 0 ≤ c * ε := by positivity
  -- the letters `e` and `d`
  have hadj : ∀ (x : E →L[ℂ] E) (ξ η : E), ⟪x ξ, η⟫_ℂ = ⟪ξ, (star x) η⟫_ℂ := by
    intro x ξ η
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have hdn : ‖d Ω‖ = 1 := by
    have h5 : ⟪d Ω, d Ω⟫_ℂ = 1 := by
      rw [hadj, hds, ← mul_apply_eq_comp, hd2, one_apply_eq_self,
        inner_self_eq_norm_sq_to_K, hΩ]
      norm_num
    rw [inner_self_eq_norm_sq_to_K] at h5
    have h6 : ((‖d Ω‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by push_cast; exact h5
    have h7 : ‖d Ω‖ ^ 2 = 1 := Complex.ofReal_injective h6
    nlinarith [norm_nonneg (d Ω)]
  have hen : ‖e Ω‖ ^ 2 = 1 / N := by
    have h5 : ⟪e Ω, e Ω⟫_ℂ = 1 / (N : ℂ) := by
      rw [hadj, hep.isSelfAdjoint.star_eq]
      rw [← heτ, hadj e Ω Ω, hep.isSelfAdjoint.star_eq, ← mul_apply_eq_comp,
        hep.isIdempotentElem.eq]
    rw [inner_self_eq_norm_sq_to_K] at h5
    have h6 : ((‖e Ω‖ ^ 2 : ℝ) : ℂ) = ((1 / N : ℝ) : ℂ) := by push_cast; exact h5
    exact_mod_cast h6
  set W : E →L[ℂ] E := ∑ k ∈ Finset.range N, e * (s * d) ^ k with hW
  -- error of the two operators on the word sum
  have herr : ∀ T : E →L[ℂ] E, (T = K ∨ T = star K) → (∀ x ∈ D, T * x = x * T) →
      (∀ x ∈ L, e * x = x → x * e = x → ‖T * x - x * T‖ ≤ ε * ‖x‖) →
      ∀ v ∈ A, ‖(T * W - W * T) (v Ω)‖ ≤ 2 * (c * ε) * ‖v Ω‖ := by
    intro T hT hTD hTcor v hv
    obtain ⟨t1, t2, t3⟩ := hKT T hT
    have hcol := h2 E L D A F Ω N ε T e hΩ htr hcyc hL hF hFm hD hA hfree hN hε hTD heD hep heτ hTcor
    have hprop := h3 E L D A F Ω (1 / (N : ℝ)) (c * ε) T s hΩ htr hcyc hL hF hFm hD hA hfree
      hsA hss hs2 hs0 (by positivity) hδ hTD t1 hcol
    have hk : ∀ k : ℕ, ‖(T * (e * (s * d) ^ k) - e * (s * d) ^ k * T) (v Ω)‖ ≤
        2 * (c * ε) * ‖v Ω‖ * ‖e Ω‖ := by
      intro k
      have h7 : ∀ η : ℝ, 0 < η → ‖(T * (e * (s * d) ^ k) - e * (s * d) ^ k * T) (v Ω)‖ ≤
          (2 * (c * ε) * ‖v Ω‖ + η) * ‖e Ω‖ := by
        intro η hη
        obtain ⟨u, huD, x, hxD, hu, hx, hx0, hb⟩ := hprop k v hv η hη
        exact word_bound hu (norm_nonneg _)
          (t2 k v hv e heD u huD d hdD x hxD hdn hx hd0 hx0) hb
      apply le_of_forall_pos_le_add
      intro η hη
      have hp : 0 < ‖e Ω‖ + 1 := by positivity
      refine (h7 (η / (‖e Ω‖ + 1)) (by positivity)).trans ?_
      have h8 : η / (‖e Ω‖ + 1) * ‖e Ω‖ ≤ η := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hp]
        nlinarith [norm_nonneg (e Ω)]
      linarith [add_mul (2 * (c * ε) * ‖v Ω‖) (η / (‖e Ω‖ + 1)) ‖e Ω‖]
    have hsum : (T * W - W * T) (v Ω) =
        ∑ k ∈ Finset.range N, (T * (e * (s * d) ^ k) - e * (s * d) ^ k * T) (v Ω) := by
      rw [hW, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
        ContinuousLinearMap.sum_apply]
    rw [hsum]
    refine norm_sum_orth _ N _ (by positivity) (fun k => ?_) hN0
      (fun j k hjk => t3 j k hjk v hv e heD d hdD hdn hd0)
    have h9 := pow_le_pow_left₀ (norm_nonneg _) (hk k) 2
    refine h9.trans (le_of_eq ?_)
    rw [mul_pow, hen]; ring
  have hsD : ∀ x ∈ D, star K * x = x * star K := by
    intro x hx
    have h5 := congrArg star (hKD (star x) (star_mem hx))
    rw [star_mul, star_mul, star_star] at h5
    exact h5.symm
  have hscor : ∀ x ∈ L, e * x = x → x * e = x → ‖star K * x - x * star K‖ ≤ ε * ‖x‖ := by
    intro x hx hx1 hx2
    have h5 := hKcor (star x) (star_mem hx)
      (by have := congrArg star hx2; rwa [star_mul, hep.isSelfAdjoint.star_eq] at this)
      (by have := congrArg star hx1; rwa [star_mul, hep.isSelfAdjoint.star_eq] at this)
    rw [norm_star] at h5
    have h6 : star K * x - x * star K = -star (K * star x - star x * K) := by
      rw [star_sub, star_mul, star_mul, star_star]; abel
    rw [h6, norm_neg, norm_star]
    exact h5
  have hR := herr K (Or.inl rfl) hKD hKcor a ha
  have hR' := herr (star K) (Or.inr rfl) hsD hscor b hb
  -- the sesquilinear form of the corner element on word sums
  obtain ⟨σ₀, σ, hσ, hB⟩ : ∃ σ₀ σ : ℝ, 2 / (Real.pi ^ 2 * N) ≤ σ ∧ ∀ v ∈ A, ∀ z ∈ A,
      ⟪(h * W) (v Ω), W (z Ω)⟫_ℂ = (σ₀ : ℂ) * ⟪v Ω, z Ω⟫_ℂ + (σ : ℂ) * ⟪s (v Ω), z Ω⟫_ℂ := by
    refine ⟨∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
        2 / (N : ℝ) ^ 2 * (Real.sin (((j : ℝ) - k) / (2 * N)) / (Real.pi * ((j : ℝ) - k))),
      ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
        2 / (N : ℝ) ^ 2 * (Real.sin (((j : ℝ) + k + 1) / (2 * N)) /
              (Real.pi * ((j : ℝ) + k + 1))), ?_, ?_⟩
    · have h5 : ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
          2 / (N : ℝ) ^ 2 * (1 / (Real.pi ^ 2 * N)) = 2 / (Real.pi ^ 2 * N) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
      rw [← h5]
      refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun j hj => ?_
      exact mul_le_mul_of_nonneg_left
        (hankel_lower N hN j k (Finset.mem_range.mp hj) (Finset.mem_range.mp hk)) (by positivity)
    · intro v hv z hz
      have e1 : (h * W) (v Ω) = ∑ k ∈ Finset.range N, (h * (e * (s * d) ^ k)) (v Ω) := by
        rw [hW, Finset.mul_sum, ContinuousLinearMap.sum_apply]
      have e2 : W (z Ω) = ∑ j ∈ Finset.range N, (e * (s * d) ^ j) (z Ω) := by
        rw [hW, ContinuousLinearMap.sum_apply]
      rw [e1, e2, sum_inner]
      simp_rw [inner_sum]
      rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact hform j k v hv z hz
  have hcl1 : ∀ z ∈ A, ∀ ξ ∈ closure {ξ : E | ∃ b ∈ A, ξ = b Ω},
      ⟪(h * W) ξ, W (z Ω)⟫_ℂ = (σ₀ : ℂ) * ⟪ξ, z Ω⟫_ℂ + (σ : ℂ) * ⟪s ξ, z Ω⟫_ℂ := by
    intro z hz ξ hξ
    refine closure_minimal (t := {ξ : E | ⟪(h * W) ξ, W (z Ω)⟫_ℂ =
      (σ₀ : ℂ) * ⟪ξ, z Ω⟫_ℂ + (σ : ℂ) * ⟪s ξ, z Ω⟫_ℂ}) ?_ ?_ hξ
    · rintro _ ⟨v, hv, rfl⟩; exact hB v hv z hz
    · exact isClosed_eq (by fun_prop) (by fun_prop)
  have hcl2 : ∀ v ∈ A, ∀ ξ ∈ closure {ξ : E | ∃ b ∈ A, ξ = b Ω},
      ⟪(h * W) (v Ω), W ξ⟫_ℂ = (σ₀ : ℂ) * ⟪v Ω, ξ⟫_ℂ + (σ : ℂ) * ⟪s (v Ω), ξ⟫_ℂ := by
    intro v hv ξ hξ
    refine closure_minimal (t := {ξ : E | ⟪(h * W) (v Ω), W ξ⟫_ℂ =
      (σ₀ : ℂ) * ⟪v Ω, ξ⟫_ℂ + (σ : ℂ) * ⟪s (v Ω), ξ⟫_ℂ}) ?_ ?_ hξ
    · rintro _ ⟨z, hz, rfl⟩; exact hB v hv z hz
    · exact isClosed_eq (by fun_prop) (by fun_prop)
  have k1 := hcl1 b hb _ ((hKT K (Or.inl rfl)).1 a ha)
  have k2 := hcl2 a ha _ ((hKT (star K) (Or.inr rfl)).1 b hb)
  -- the identity
  have key : (σ : ℂ) * ⟪(K * s - s * K) (a Ω), b Ω⟫_ℂ =
      ⟪(K * h - h * K) (W (a Ω)), W (b Ω)⟫_ℂ + ⟪h ((K * W - W * K) (a Ω)), W (b Ω)⟫_ℂ
        - ⟪h (W (a Ω)), (star K * W - W * star K) (b Ω)⟫_ℂ := by
    simp only [ContinuousLinearMap.sub_apply, mul_apply_eq_comp, map_sub, inner_sub_left,
      inner_sub_right] at k1 k2 ⊢
    rw [k1, k2, hadj K (h (W (a Ω))) (W (b Ω)), hadj K (s (a Ω)) (b Ω), hadj K (a Ω) (b Ω)]
    ring
  have hWa := hWn a ha
  have hWb := hWn b hb
  have hhc : ‖K * h - h * K‖ ≤ ε * (6 / N) :=
    (hKcor h hhL heh hhe).trans (mul_le_mul_of_nonneg_left hhn hε)
  have b1 : ‖⟪(K * h - h * K) (W (a Ω)), W (b Ω)⟫_ℂ‖ ≤ ε * (6 / N) * ‖a Ω‖ * ‖b Ω‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    refine mul_le_mul (((K * h - h * K).le_opNorm _).trans ?_) hWb (norm_nonneg _) (by positivity)
    exact mul_le_mul hhc hWa (norm_nonneg _) (by positivity)
  have b2 : ‖⟪h ((K * W - W * K) (a Ω)), W (b Ω)⟫_ℂ‖ ≤
      6 / N * (2 * (c * ε) * ‖a Ω‖) * ‖b Ω‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    refine mul_le_mul ((h.le_opNorm _).trans ?_) hWb (norm_nonneg _) (by positivity)
    exact mul_le_mul hhn hR (norm_nonneg _) (by positivity)
  have b3 : ‖⟪h (W (a Ω)), (star K * W - W * star K) (b Ω)⟫_ℂ‖ ≤
      6 / N * ‖a Ω‖ * (2 * (c * ε) * ‖b Ω‖) := by
    refine (norm_inner_le_norm _ _).trans ?_
    refine mul_le_mul ((h.le_opNorm _).trans ?_) hR' (norm_nonneg _) (by positivity)
    exact mul_le_mul hhn hWa (norm_nonneg _) (by positivity)
  have hσ0 : 0 ≤ σ := le_trans (by positivity) hσ
  refine final_arith hN' hσ (norm_nonneg _) ?_
  have h10 : σ * ‖⟪(K * s - s * K) (a Ω), b Ω⟫_ℂ‖ =
      ‖(σ : ℂ) * ⟪(K * s - s * K) (a Ω), b Ω⟫_ℂ‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ0]
  rw [h10, key]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add b1 b2) b3).trans (le_of_eq ?_)
  ring

end Corner

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4e3f2ae8e5cd6433495f0b70baf278e8c8eb6c04/reductions/mo-478297.R1.H2.R1.H4.R1.H4.R1.H1.R1.H4.R1.lean
/-!
Reduction of the free compression and Hankel form lemma to four parts (Section 5 of the preprint
`Kadison's similarity theorem through uniform derivation estimates`, OpenAI, 23 September 2026).

`main` takes trigonometric polynomials `f_n` that approximate the centered indicator function of an arc,
bounds the corner elements `e f_n(d s) e`, computes their entries and passes to a weak limit.
-/


namespace Compression

open scoped InnerProductSpace ComplexOrder BigOperators
open Complex ContinuousLinearMap

/-- A projection of trace `1 / N` in `D` lies under a projection of trace `1 / 2`; `d` is the symmetry of
that projection. -/
def H1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (L D A : StarSubalgebra ℂ (E →L[ℂ] E)) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (N : ℕ) (e : E →L[ℂ] E),
    ‖Ω‖ = 1 → (∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) →
    Dense {ξ : E | ∃ x ∈ L, ξ = x Ω} →
    Set.centralizer (Set.centralizer ((D : Set (E →L[ℂ] E)) ∪ A)) = L →
    Monotone F → (∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) →
    Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = D →
    Set.centralizer (Set.centralizer (A : Set (E →L[ℂ] E))) = A →
    (∀ l : List (Bool × (E →L[ℂ] E)), l ≠ [] → l.IsChain (fun a b => a.1 ≠ b.1) →
      (∀ a ∈ l, (a.1 = true → a.2 ∈ D) ∧ (a.1 = false → a.2 ∈ A) ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0) →
      ⟪(l.map Prod.snd).prod Ω, Ω⟫_ℂ = 0) →
    2 ≤ N → e ∈ D → IsStarProjection e → ⟪e Ω, Ω⟫_ℂ = 1 / (N : ℂ) →
    ∃ d ∈ D, star d = d ∧ d * d = 1 ∧ ⟪d Ω, Ω⟫_ℂ = 0 ∧ d * e = e

/-- Free compression: norm bound for `e f(d s) e` with `f` an even real trigonometric polynomial without
constant term, by the sup norm and the `L^2` norm of `f`. -/
def H2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (L D A : StarSubalgebra ℂ (E →L[ℂ] E)) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (N : ℕ) (e s d : E →L[ℂ] E),
    ‖Ω‖ = 1 → (∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) →
    Dense {ξ : E | ∃ x ∈ L, ξ = x Ω} →
    Set.centralizer (Set.centralizer ((D : Set (E →L[ℂ] E)) ∪ A)) = L →
    Monotone F → (∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) →
    Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = D →
    Set.centralizer (Set.centralizer (A : Set (E →L[ℂ] E))) = A →
    (∀ l : List (Bool × (E →L[ℂ] E)), l ≠ [] → l.IsChain (fun a b => a.1 ≠ b.1) →
      (∀ a ∈ l, (a.1 = true → a.2 ∈ D) ∧ (a.1 = false → a.2 ∈ A) ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0) →
      ⟪(l.map Prod.snd).prod Ω, Ω⟫_ℂ = 0) →
    2 ≤ N → e ∈ D → IsStarProjection e → ⟪e Ω, Ω⟫_ℂ = 1 / (N : ℂ) →
    s ∈ A → star s = s → s * s = 1 → ⟪s Ω, Ω⟫_ℂ = 0 →
    d ∈ D → star d = d → d * d = 1 → ⟪d Ω, Ω⟫_ℂ = 0 → d * e = e →
    ∀ (m : ℕ) (c : ℕ → ℝ) (B : ℝ),
      (∀ θ : ℝ, |∑ l ∈ Finset.range m, 2 * c l * Real.cos (((l : ℝ) + 1) * θ)| ≤ B) →
      ‖∑ l ∈ Finset.range m, ((2 * c l : ℝ) : ℂ) • (e * (d * s) ^ (l + 1) * e)‖ ≤
        2 * Real.sqrt (2 / N) * Real.sqrt (∑ l ∈ Finset.range m, 2 * c l ^ 2) + 2 / N * B

/-- Matrix entries of `e (d s)^(l+1) e` on the words `e (s d)^k`, and orthogonality of those words. -/
def H3 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (L D A : StarSubalgebra ℂ (E →L[ℂ] E)) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (N : ℕ) (e s d : E →L[ℂ] E),
    ‖Ω‖ = 1 → (∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) →
    Dense {ξ : E | ∃ x ∈ L, ξ = x Ω} →
    Set.centralizer (Set.centralizer ((D : Set (E →L[ℂ] E)) ∪ A)) = L →
    Monotone F → (∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) →
    Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = D →
    Set.centralizer (Set.centralizer (A : Set (E →L[ℂ] E))) = A →
    (∀ l : List (Bool × (E →L[ℂ] E)), l ≠ [] → l.IsChain (fun a b => a.1 ≠ b.1) →
      (∀ a ∈ l, (a.1 = true → a.2 ∈ D) ∧ (a.1 = false → a.2 ∈ A) ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0) →
      ⟪(l.map Prod.snd).prod Ω, Ω⟫_ℂ = 0) →
    2 ≤ N → e ∈ D → IsStarProjection e → ⟪e Ω, Ω⟫_ℂ = 1 / (N : ℂ) →
    s ∈ A → star s = s → s * s = 1 → ⟪s Ω, Ω⟫_ℂ = 0 →
    d ∈ D → star d = d → d * d = 1 → ⟪d Ω, Ω⟫_ℂ = 0 → d * e = e →
    (∀ a ∈ A, ‖(∑ k ∈ Finset.range N, e * (s * d) ^ k) (a Ω)‖ ≤ ‖a Ω‖) ∧
      ∀ (l j k : ℕ), ∀ a ∈ A, ∀ b ∈ A,
        ⟪(e * (d * s) ^ (l + 1) * e) ((e * (s * d) ^ k) (a Ω)), (e * (s * d) ^ j) (b Ω)⟫_ℂ =
          1 / (N : ℂ) ^ 2 * ((if j = k + (l + 1) ∨ k = j + (l + 1) then 1 else 0) * ⟪a Ω, b Ω⟫_ℂ +
            (if l = j + k then 1 else 0) * ⟪(s * a) Ω, b Ω⟫_ℂ)

/-- Fejer means of the centered indicator function of the arc `|α| ≤ 1 / (2 N)`. -/
def H4 : Prop :=
  ∀ (N : ℕ), 2 ≤ N → ∀ (M : ℕ) (ε : ℝ), 0 < ε → ∃ (m : ℕ) (c : ℕ → ℝ), M ≤ m ∧
    (∀ θ : ℝ, |∑ l ∈ Finset.range m, 2 * c l * Real.cos (((l : ℝ) + 1) * θ)| ≤ 1) ∧
    ∑ l ∈ Finset.range m, 2 * c l ^ 2 ≤ 2 / (N : ℝ) ∧
    ∀ l < M, |c l - Real.sin (((l : ℝ) + 1) / (2 * N)) / (Real.pi * ((l : ℝ) + 1))| ≤ ε

section Helpers

noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isCompact_closedBall_wot (T : H →L[ℂ] H) {r : ℝ} (hr : 0 ≤ r) :
    IsCompact (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r : Set (H →WOT[ℂ] H)) := by
  have hshift : (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r : Set (H →WOT[ℂ] H)) =
      (fun A : H →WOT[ℂ] H => ContinuousLinearMapWOT.ofCLM T + A) ''
        (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) r) := by
    ext A
    simp only [Set.mem_image, Metric.mem_closedBall, dist_eq_norm, sub_zero]
    constructor
    · rintro ⟨X, hX, rfl⟩
      refine ⟨ContinuousLinearMapWOT.ofCLM (X - T), ⟨X - T, hX, rfl⟩, ?_⟩
      apply ContinuousLinearMapWOT.toCLM_injective
      change T + (X - T) = X
      abel
    · rintro ⟨_, ⟨Z, hZ, rfl⟩, rfl⟩
      refine ⟨T + Z, ?_, ?_⟩
      · simpa using hZ
      · rfl
  rw [hshift]
  apply IsCompact.image _ (continuous_const.add continuous_id)
  set K : Set (H →WOT[ℂ] H) := ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) r
  set ind := ContinuousLinearMapWOT.inducingFn (RingHom.id ℂ) H H
  rw [(ContinuousLinearMapWOT.isInducing_inducingFn (σ := RingHom.id ℂ) (E := H) (F := H)).isCompact_iff]
  set B : Set ((H × StrongDual ℂ H) → ℂ) :=
    Set.univ.pi (fun p => Metric.closedBall (0 : ℂ) (r * ‖p.1‖ * ‖p.2‖))
  have hB_cpct : IsCompact B := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hsub : ind '' K ⊆ B := by
    rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩ p _
    simp only [Metric.mem_closedBall, dist_zero_right] at hA ⊢
    change ‖p.2 (A p.1)‖ ≤ r * ‖p.1‖ * ‖p.2‖
    calc ‖p.2 (A p.1)‖ ≤ ‖p.2‖ * ‖A p.1‖ := p.2.le_opNorm _
      _ ≤ ‖p.2‖ * (‖A‖ * ‖p.1‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖p.2‖ * (r * ‖p.1‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) (norm_nonneg _)
      _ = r * ‖p.1‖ * ‖p.2‖ := by ring
  have hclosed : IsClosed (ind '' K) := by
    rw [← closure_subset_iff_isClosed]
    intro φ hφ
    have hpt : ∀ (F : ((H × StrongDual ℂ H) → ℂ) → ℂ), Continuous F →
        (∀ A : H →L[ℂ] H, ‖A‖ ≤ r → F (ind (ContinuousLinearMapWOT.ofCLM A)) = 0) →
        F φ = 0 := by
      intro F hF hzero
      have hmem : φ ∈ closure (F ⁻¹' {0}) := by
        apply closure_mono _ hφ
        rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
        simp only [Metric.mem_closedBall, dist_zero_right] at hA
        exact hzero A hA
      have hcl : IsClosed (F ⁻¹' {0}) := isClosed_singleton.preimage hF
      rw [hcl.closure_eq] at hmem
      exact hmem
    have hbound : ∀ x y, ‖φ (x, y)‖ ≤ r * ‖x‖ * ‖y‖ := by
      intro x y
      have hcl : IsClosed {ψ : (H × StrongDual ℂ H) → ℂ | ‖ψ (x, y)‖ ≤ r * ‖x‖ * ‖y‖} :=
        isClosed_le (continuous_norm.comp (continuous_apply (x, y))) continuous_const
      have hmem : φ ∈ closure {ψ : (H × StrongDual ℂ H) → ℂ | ‖ψ (x, y)‖ ≤ r * ‖x‖ * ‖y‖} := by
        apply closure_mono _ hφ
        rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
        have hb := hsub ⟨ContinuousLinearMapWOT.ofCLM A, ⟨A, hA, rfl⟩, rfl⟩ (x, y) trivial
        simpa [Metric.mem_closedBall, dist_zero_right] using hb
      rw [hcl.closure_eq] at hmem
      exact hmem
    have hadd_x : ∀ x₁ x₂ y, φ (x₁ + x₂, y) = φ (x₁, y) + φ (x₂, y) := fun x₁ x₂ y =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (x₁ + x₂, y) - (ψ (x₁, y) + ψ (x₂, y)))
        ((continuous_apply _).sub ((continuous_apply _).add (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn, map_add])
    have hsmul_x : ∀ (c : ℂ) x y, φ (c • x, y) = c * φ (x, y) := fun c x y =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (c • x, y) - c * ψ (x, y))
        ((continuous_apply _).sub (continuous_const.mul (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn, map_smul])
    have hadd_y : ∀ x y₁ y₂, φ (x, y₁ + y₂) = φ (x, y₁) + φ (x, y₂) := fun x y₁ y₂ =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (x, y₁ + y₂) - (ψ (x, y₁) + ψ (x, y₂)))
        ((continuous_apply _).sub ((continuous_apply _).add (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn])
    have hsmul_y : ∀ (c : ℂ) x y, φ (x, c • y) = c * φ (x, y) := fun c x y =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (x, c • y) - c * ψ (x, y))
        ((continuous_apply _).sub (continuous_const.mul (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn])
    let lfun : H → StrongDual ℂ H := fun x =>
      LinearMap.mkContinuous
        { toFun := fun z => star (φ (x, innerSL ℂ z))
          map_add' := fun z₁ z₂ => by simp [map_add, hadd_y]
          map_smul' := fun c z => by
            simp only [map_smulₛₗ, RingHom.id_apply, starRingEnd_apply, hsmul_y, star_mul',
              star_star, smul_eq_mul] }
        (r * ‖x‖)
        (fun z => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_star]
          have := hbound x (innerSL ℂ z)
          rwa [innerSL_apply_norm] at this)
    let Af : H → H := fun x => (InnerProductSpace.toDual ℂ H).symm (lfun x)
    have hAf_inner : ∀ x z : H, ⟪z, Af x⟫_ℂ = φ (x, innerSL ℂ z) := by
      intro x z
      have h1 : ⟪Af x, z⟫_ℂ = lfun x z := InnerProductSpace.toDual_symm_apply
      have h2 : ⟪z, Af x⟫_ℂ = star (⟪Af x, z⟫_ℂ) := (inner_conj_symm z (Af x)).symm
      rw [h2, h1]
      change star (star (φ (x, innerSL ℂ z))) = φ (x, innerSL ℂ z)
      exact star_star _
    let A : H →L[ℂ] H := LinearMap.mkContinuous
      { toFun := Af
        map_add' := fun x₁ x₂ => by
          apply ext_inner_left ℂ
          intro z
          rw [inner_add_right, hAf_inner, hAf_inner, hAf_inner, hadd_x]
        map_smul' := fun c x => by
          apply ext_inner_left ℂ
          intro z
          rw [inner_smul_right, hAf_inner, hAf_inner, hsmul_x]; rfl }
      r
      (fun x => by
        change ‖Af x‖ ≤ r * ‖x‖
        have h1 : ‖Af x‖ = ‖lfun x‖ := (InnerProductSpace.toDual ℂ H).symm.norm_map _
        rw [h1]
        exact LinearMap.mkContinuous_norm_le _ (mul_nonneg hr (norm_nonneg x)) _)
    have hAn : ‖A‖ ≤ r := LinearMap.mkContinuous_norm_le _ hr _
    refine ⟨ContinuousLinearMapWOT.ofCLM A, ⟨A, by simpa [Metric.mem_closedBall] using hAn, rfl⟩, ?_⟩
    funext ⟨x, y⟩
    set z : H := (InnerProductSpace.toDual ℂ H).symm y
    have hy_eq : y = innerSL ℂ z := by
      ext w
      change y w = ⟪z, w⟫_ℂ
      exact (InnerProductSpace.toDual_symm_apply).symm
    rw [hy_eq]
    exact hAf_inner x z
  exact hB_cpct.of_isClosed_subset hclosed hsub

private lemma exists_weak_limit (h : ℕ → H →L[ℂ] H) {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ‖h n‖ ≤ r) :
    ∃ K : H →L[ℂ] H, ‖K‖ ≤ r ∧ ∀ ξ η, Filter.Tendsto (fun n => ⟪h n ξ, η⟫_ℂ)
      (Filter.hyperfilter ℕ : Filter ℕ) (nhds ⟪K ξ, η⟫_ℂ) := by
  have hc := isCompact_closedBall_wot (0 : H →L[ℂ] H) hr
  obtain ⟨_, ⟨K, hK, rfl⟩, hle⟩ := hc.ultrafilter_le_nhds
    ((Filter.hyperfilter ℕ).map fun n => ContinuousLinearMapWOT.ofCLM (h n)) (by
      rw [Filter.le_principal_iff]
      refine Filter.mem_map.mpr (Filter.univ_mem' fun n => ?_)
      exact ⟨h n, by simpa [Metric.mem_closedBall] using hb n, rfl⟩)
  refine ⟨K, by simpa [Metric.mem_closedBall] using hK, fun ξ η => ?_⟩
  have h1 : Filter.Tendsto (fun n => ContinuousLinearMapWOT.ofCLM (h n))
      (Filter.hyperfilter ℕ : Filter ℕ) (nhds (ContinuousLinearMapWOT.ofCLM K)) := hle
  have h2 := ((ContinuousLinearMapWOT.continuous_dual_apply ξ (innerSL ℂ η)).tendsto
    (ContinuousLinearMapWOT.ofCLM K)).comp h1
  have h3 := (Complex.continuous_conj.tendsto _).comp h2
  have e1 : ∀ T : H →L[ℂ] H, (starRingEnd ℂ) ⟪η, T ξ⟫_ℂ = ⟪T ξ, η⟫_ℂ := fun T => inner_conj_symm _ _
  have e2 : (fun n => ⟪h n ξ, η⟫_ℂ) = fun n => (starRingEnd ℂ) ⟪η, h n ξ⟫_ℂ := by
    funext n; exact (e1 _).symm
  rw [e2, ← e1 K]
  exact h3

private lemma limit_identity {h : ℕ → H →L[ℂ] H} {K : H →L[ℂ] H}
    (hK : ∀ ξ η, Filter.Tendsto (fun n => ⟪h n ξ, η⟫_ℂ)
      (Filter.hyperfilter ℕ : Filter ℕ) (nhds ⟪K ξ, η⟫_ℂ))
    (P Q P' Q' : H →L[ℂ] H) (hn : ∀ n, P * h n * Q = P' * h n * Q') : P * K * Q = P' * K * Q' := by
  ext ξ
  refine ext_inner_right ℂ fun η => ?_
  have e : ∀ P Q T : H →L[ℂ] H, ⟪(P * T * Q) ξ, η⟫_ℂ = ⟪T (Q ξ), (star P) η⟫_ℂ := by
    intro P Q T
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]; rfl
  rw [e, e]
  have h1 := hK (Q ξ) ((star P) η)
  have h2 := hK (Q' ξ) ((star P') η)
  have h3 : (fun n => ⟪h n (Q ξ), (star P) η⟫_ℂ) = fun n => ⟪h n (Q' ξ), (star P') η⟫_ℂ := by
    funext n; rw [← e, ← e, hn]
  rw [h3] at h1
  exact tendsto_nhds_unique h1 h2

private lemma sum_pick (m : ℕ) (c : ℕ → ℝ) (p : ℕ) (hp : p < m) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ l, P l ↔ l = p) (z : ℂ) :
    ∑ l ∈ Finset.range m, ((2 * c l : ℝ) : ℂ) * ((if P l then 1 else 0) * z) =
      ((2 * c p : ℝ) : ℂ) * z := by
  rw [Finset.sum_eq_single p]
  · rw [if_pos ((hP p).mpr rfl), one_mul]
  · intro l _ hl
    rw [if_neg fun h => hl ((hP l).mp h)]; simp
  · intro h; exact absurd (Finset.mem_range.mpr hp) h

end

end Helpers

theorem main : H1 → H2 → H3 → H4 → Corner.H4 := by
  intro h1 h2 h3 h4
  unfold Corner.H4
  intro E _ _ _ L D A F Ω N e s hΩ htr hcyc hL hF hFm hD hA hfree hN heD hep heτ hsA hss hs2 hs0
  obtain ⟨d, hdD, hds, hd2, hd0, hde⟩ :=
    h1 E L D A F Ω N e hΩ htr hcyc hL hF hFm hD hA hfree hN heD hep heτ
  obtain ⟨g1, g2⟩ := h3 E L D A F Ω N e s d hΩ htr hcyc hL hF hFm hD hA hfree hN heD hep heτ
    hsA hss hs2 hs0 hdD hds hd2 hd0 hde
  have hnorm := h2 E L D A F Ω N e s d hΩ htr hcyc hL hF hFm hD hA hfree hN heD hep heτ
    hsA hss hs2 hs0 hdD hds hd2 hd0 hde
  refine ⟨d, hdD, hds, hd2, hd0, hde, g1, ?_⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  choose m c hm hsup hl2 hcf using fun n : ℕ => h4 N hN n (1 / ((n : ℝ) + 1)) (by positivity)
  set h : ℕ → E →L[ℂ] E := fun n =>
    ∑ l ∈ Finset.range (m n), ((2 * c n l : ℝ) : ℂ) • (e * (d * s) ^ (l + 1) * e) with hh
  have hee : e * e = e := hep.isIdempotentElem.eq
  have hb : ∀ n, ‖h n‖ ≤ 6 / (N : ℝ) := by
    intro n
    refine (hnorm (m n) (c n) 1 (hsup n)).trans ?_
    have h5 : Real.sqrt (∑ l ∈ Finset.range (m n), 2 * c n l ^ 2) ≤ Real.sqrt (2 / N) :=
      Real.sqrt_le_sqrt (hl2 n)
    have h6 : Real.sqrt (2 / (N : ℝ)) * Real.sqrt (2 / N) = 2 / N :=
      Real.mul_self_sqrt (by positivity)
    calc _ ≤ 2 * Real.sqrt (2 / (N : ℝ)) * Real.sqrt (2 / N) + 2 / N * 1 := by gcongr
      _ = 2 * (2 / (N : ℝ)) + 2 / N * 1 := by rw [mul_assoc, h6]
      _ = _ := by ring
  obtain ⟨K, hKn, hK⟩ := exists_weak_limit h (by positivity : 0 ≤ 6 / (N : ℝ)) hb
  have hsub : ((D : Set (E →L[ℂ] E)) ∪ A) ⊆ L := by
    rw [← hL]; exact Set.subset_centralizer_centralizer
  have heL : e ∈ L := hsub (Or.inl heD)
  have hhL : ∀ n, h n ∈ L := by
    intro n
    refine sum_mem fun l _ => L.smul_mem ?_ _
    exact mul_mem (mul_mem heL (pow_mem (mul_mem (hsub (Or.inl hdD)) (hsub (Or.inr hsA))) _)) heL
  have hKL : K ∈ L := by
    rw [← SetLike.mem_coe, ← hL]
    intro g hg
    have h5 := limit_identity hK g 1 1 g fun n => by
      rw [mul_one, one_mul]
      have h6 : h n ∈ Set.centralizer (Set.centralizer ((D : Set (E →L[ℂ] E)) ∪ A)) := by
        rw [hL]; exact hhL n
      exact h6 g hg
    rwa [mul_one, one_mul] at h5
  have heh : ∀ n, e * h n = h n := by
    intro n
    rw [hh, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, hee]
  have hhe : ∀ n, h n * e = h n := by
    intro n
    rw [hh, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_mul_assoc, mul_assoc, hee]
  refine ⟨K, hKL, ?_, ?_, hKn, ?_⟩
  · have h5 := limit_identity hK e 1 1 1 fun n => by rw [heh, one_mul]
    rwa [mul_one, one_mul, mul_one] at h5
  · have h5 := limit_identity hK 1 e 1 1 fun n => by rw [one_mul, hhe, mul_one]
    rwa [one_mul, mul_one] at h5
  intro j k a ha b hb'
  -- convergence of the coefficients
  set γ : ℕ → ℝ := fun l => Real.sin (((l : ℝ) + 1) / (2 * N)) / (Real.pi * ((l : ℝ) + 1)) with hγ
  have hU : (Filter.hyperfilter ℕ : Filter ℕ) ≤ Filter.atTop := Nat.hyperfilter_le_atTop
  have hcl : ∀ l, Filter.Tendsto (fun n => c n l) (Filter.hyperfilter ℕ : Filter ℕ) (nhds (γ l)) := by
    intro l
    refine Filter.Tendsto.mono_left ?_ hU
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun n => norm_nonneg _) ?_
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    filter_upwards [Filter.eventually_gt_atTop l] with n hn
    exact hcf n l hn
  set α := ⟪a Ω, b Ω⟫_ℂ with hα
  set β := ⟪(s * a) Ω, b Ω⟫_ℂ with hβ
  set X : E := (e * (s * d) ^ k) (a Ω) with hX
  set Z : E := (e * (s * d) ^ j) (b Ω) with hZ
  have hform : ∀ n, ⟪h n X, Z⟫_ℂ = 1 / (N : ℂ) ^ 2 *
      (∑ l ∈ Finset.range (m n), ((2 * c n l : ℝ) : ℂ) *
          ((if j = k + (l + 1) ∨ k = j + (l + 1) then 1 else 0) * α) +
        ∑ l ∈ Finset.range (m n), ((2 * c n l : ℝ) : ℂ) * ((if l = j + k then 1 else 0) * β)) := by
    intro n
    rw [hh, ContinuousLinearMap.sum_apply, sum_inner, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ContinuousLinearMap.smul_apply, inner_smul_left, Complex.conj_ofReal, hX, hZ,
      g2 l j k a ha b hb']
    ring
  have hsecond : ∀ n, j + k < n → ∑ l ∈ Finset.range (m n), ((2 * c n l : ℝ) : ℂ) *
      ((if l = j + k then 1 else 0) * β) = ((2 * c n (j + k) : ℝ) : ℂ) * β := fun n hn =>
    sum_pick (m n) (c n) (j + k) (lt_of_lt_of_le hn (hm n)) (fun l => l = j + k) (fun l => Iff.rfl) β
  have hlimc : ∀ (l : ℕ) (z : ℂ), Filter.Tendsto (fun n => ((2 * c n l : ℝ) : ℂ) * z)
      (Filter.hyperfilter ℕ : Filter ℕ) (nhds (((2 * γ l : ℝ) : ℂ) * z)) := by
    intro l z
    exact ((Complex.continuous_ofReal.tendsto _).comp ((hcl l).const_mul 2)).mul_const z
  -- the first sum
  obtain ⟨G, hG, hfirst⟩ : ∃ G : ℝ,
      G = Real.sin (((j : ℝ) - k) / (2 * N)) / (Real.pi * ((j : ℝ) - k)) ∧
      Filter.Tendsto (fun n => ∑ l ∈ Finset.range (m n), ((2 * c n l : ℝ) : ℂ) *
          ((if j = k + (l + 1) ∨ k = j + (l + 1) then 1 else 0) * α))
        (Filter.hyperfilter ℕ : Filter ℕ) (nhds (((2 * G : ℝ) : ℂ) * α)) := by
    have hev : ∀ p : ℕ, p ≤ j + k → (∀ l, (j = k + (l + 1) ∨ k = j + (l + 1)) ↔ l = p) →
        Filter.Tendsto (fun n => ∑ l ∈ Finset.range (m n), ((2 * c n l : ℝ) : ℂ) *
          ((if j = k + (l + 1) ∨ k = j + (l + 1) then 1 else 0) * α))
        (Filter.hyperfilter ℕ : Filter ℕ) (nhds (((2 * γ p : ℝ) : ℂ) * α)) := by
      intro p hp hP
      refine (hlimc p α).congr' (Filter.Eventually.filter_mono hU ?_)
      filter_upwards [Filter.eventually_gt_atTop (j + k)] with n hn
      exact (sum_pick (m n) (c n) p (by have := hm n; omega) _ hP α).symm
    rcases lt_trichotomy j k with hjk | hjk | hjk
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt hjk
      refine ⟨γ p, ?_, hev p (by omega) fun l => by omega⟩
      have e1 : ((j : ℝ) - ((j + p + 1 : ℕ) : ℝ)) = -((p : ℝ) + 1) := by push_cast; ring
      rw [e1, neg_div, Real.sin_neg, mul_neg, neg_div_neg_eq]
    · refine ⟨0, by rw [hjk]; simp, ?_⟩
      have e1 : ∀ n, ∑ l ∈ Finset.range (m n), ((2 * c n l : ℝ) : ℂ) *
          ((if j = k + (l + 1) ∨ k = j + (l + 1) then 1 else 0) * α) = 0 := by
        intro n
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [if_neg (by omega)]; simp
      simp_rw [e1]
      simp
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt hjk
      refine ⟨γ p, ?_, hev p (by omega) fun l => by omega⟩
      have e1 : (((k + p + 1 : ℕ) : ℝ) - (k : ℝ)) = (p : ℝ) + 1 := by push_cast; ring
      rw [e1]
  have hsec : Filter.Tendsto (fun n => ∑ l ∈ Finset.range (m n), ((2 * c n l : ℝ) : ℂ) *
      ((if l = j + k then 1 else 0) * β)) (Filter.hyperfilter ℕ : Filter ℕ)
      (nhds (((2 * γ (j + k) : ℝ) : ℂ) * β)) := by
    refine (hlimc (j + k) β).congr' (Filter.Eventually.filter_mono hU ?_)
    filter_upwards [Filter.eventually_gt_atTop (j + k)] with n hn
    exact (hsecond n hn).symm
  have hlim := (hfirst.add hsec).const_mul (1 / (N : ℂ) ^ 2)
  have huniq := tendsto_nhds_unique (hK X Z) (hlim.congr fun n => (hform n).symm)
  change ⟪K X, Z⟫_ℂ = _
  rw [huniq, ← hG]
  have e3 : Real.sin (((j : ℝ) + k + 1) / (2 * N)) / (Real.pi * ((j : ℝ) + k + 1)) = γ (j + k) := by
    rw [hγ]; push_cast; rfl
  rw [e3]
  push_cast
  ring

end Compression

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4e3f2ae8e5cd6433495f0b70baf278e8c8eb6c04/proofs/mo-478297.R1.H2.R1.H4.R1.H4.R1.H1.R1.H1.lean

namespace Symmetrization
open scoped InnerProductSpace ComplexOrder BigOperators
open Complex ContinuousLinearMap
noncomputable section
section MatPart
open Matrix

/-- Conjugation by a unitary matrix, as a linear map. -/
private def AdM {k : ℕ} (u : Matrix.unitaryGroup (Fin k) ℂ) :
    Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ :=
  (LinearMap.mulLeft ℂ (u : Matrix (Fin k) (Fin k) ℂ)).comp
    (LinearMap.mulRight ℂ (star (u : Matrix (Fin k) (Fin k) ℂ)))

private lemma AdM_apply {k : ℕ} (u : Matrix.unitaryGroup (Fin k) ℂ) (z : Matrix (Fin k) (Fin k) ℂ) :
    AdM u z = (u : Matrix (Fin k) (Fin k) ℂ) * (z * star (u : Matrix (Fin k) (Fin k) ℂ)) := rfl

private def AA (k : ℕ) : Submodule ℂ (Module.End ℂ (Matrix (Fin k) (Fin k) ℂ)) :=
  Submodule.span ℂ (Set.range AdM)

private lemma AdM_mem {k : ℕ} (u : Matrix.unitaryGroup (Fin k) ℂ) : AdM u ∈ AA k :=
  Submodule.subset_span ⟨u, rfl⟩

private lemma AA_mul {k : ℕ} {S T : Module.End ℂ (Matrix (Fin k) (Fin k) ℂ)} (hS : S ∈ AA k)
    (hT : T ∈ AA k) : S * T ∈ AA k := by
  have h : S * T ∈ AA k * AA k := Submodule.mul_mem_mul hS hT
  rw [AA, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨u, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
  refine ⟨u * w, ?_⟩
  ext1 z
  change AdM (u * w) z = AdM u (AdM w z)
  simp only [AdM_apply, Submonoid.coe_mul, star_mul, Matrix.mul_assoc]

private lemma AA_one {k : ℕ} : (1 : Module.End ℂ (Matrix (Fin k) (Fin k) ℂ)) ∈ AA k := by
  have h := AdM_mem (1 : Matrix.unitaryGroup (Fin k) ℂ)
  have e : AdM (1 : Matrix.unitaryGroup (Fin k) ℂ) = 1 := by
    ext1 z; change AdM _ z = z; simp [AdM_apply]
  rwa [e] at h

private lemma diag_unit {k : ℕ} (d : Fin k → ℂ) (hd : ∀ i, d i * star (d i) = 1) :
    Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin k) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i; exact hd i

private lemma AdM_diag {k : ℕ} (d : Fin k → ℂ) (hd : ∀ i, d i * star (d i) = 1)
    (z : Matrix (Fin k) (Fin k) ℂ) (i j : Fin k) :
    AdM ⟨Matrix.diagonal d, diag_unit d hd⟩ z i j = d i * (z i j * star (d j)) := by
  rw [AdM_apply]
  simp [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
    Matrix.mul_diagonal]

/-- The diagonal unitary with one entry `I`. -/
private def dI {k : ℕ} (c : Fin k) : Fin k → ℂ := fun i => if i = c then Complex.I else 1

private lemma dI_unit {k : ℕ} (c i : Fin k) : dI c i * star (dI c i) = 1 := by
  unfold dI; split_ifs <;> simp

/-- Row projection without the diagonal entry (`s = 1`), or column projection (`s = -1`). -/
private lemma row_mem {k : ℕ} (c : Fin k) : ∃ R ∈ AA k, ∀ z i j,
    R z i j = if i = c ∧ j ≠ c then z i j else 0 := by
  set X := AdM ⟨Matrix.diagonal (dI c), diag_unit _ (dI_unit c)⟩ with hX
  refine ⟨((1 / ((Complex.I - 1) * (2 * Complex.I)) : ℂ)) • ((X - 1) * (X + Complex.I • 1)), ?_, ?_⟩
  · refine Submodule.smul_mem _ _ (AA_mul (sub_mem (AdM_mem _) AA_one)
      (add_mem (AdM_mem _) (Submodule.smul_mem _ _ AA_one)))
  · intro z i j
    have h1 : ∀ w : Matrix (Fin k) (Fin k) ℂ, ∀ i j, X w i j = dI c i * (w i j * star (dI c j)) :=
      fun w i j => AdM_diag _ (dI_unit c) w i j
    have hI : (Complex.I - 1) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this
    change (1 / ((Complex.I - 1) * (2 * Complex.I)) : ℂ) *
      (X (X z + Complex.I • z) i j - (X z + Complex.I • z) i j) = _
    rw [h1]
    simp only [Matrix.add_apply, Matrix.smul_apply, h1, smul_eq_mul]
    unfold dI
    have h2 := Complex.I_mul_I
    by_cases hi : i = c <;> by_cases hj : j = c <;> simp [hi, hj]
    · right; linear_combination (z c c * (Complex.I ^ 2 - Complex.I)) * h2
    · field_simp
      linear_combination (-2 * z c j) * h2
    · right; linear_combination (z i c) * 0

private lemma col_mem {k : ℕ} (c : Fin k) : ∃ R ∈ AA k, ∀ z i j,
    R z i j = if i ≠ c ∧ j = c then z i j else 0 := by
  set X := AdM ⟨Matrix.diagonal (dI c), diag_unit _ (dI_unit c)⟩ with hX
  refine ⟨((1 / ((-Complex.I - 1) * (-(2 * Complex.I))) : ℂ)) • ((X - 1) * (X - Complex.I • 1)), ?_, ?_⟩
  · refine Submodule.smul_mem _ _ (AA_mul (sub_mem (AdM_mem _) AA_one)
      (sub_mem (AdM_mem _) (Submodule.smul_mem _ _ AA_one)))
  · intro z i j
    have h1 : ∀ w : Matrix (Fin k) (Fin k) ℂ, ∀ i j, X w i j = dI c i * (w i j * star (dI c j)) :=
      fun w i j => AdM_diag _ (dI_unit c) w i j
    have hI : (-Complex.I - 1) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this
    change (1 / ((-Complex.I - 1) * (-(2 * Complex.I))) : ℂ) *
      (X (X z - Complex.I • z) i j - (X z - Complex.I • z) i j) = _
    rw [h1]
    simp only [Matrix.sub_apply, Matrix.smul_apply, h1, smul_eq_mul]
    unfold dI
    have h2 := Complex.I_mul_I
    by_cases hi : i = c <;> by_cases hj : j = c <;> simp [hi, hj]
    · right; linear_combination (z c c * (Complex.I ^ 2 + Complex.I)) * h2
    · field_simp
      first
        | linear_combination (2 * z i c) * h2
        | linear_combination (-2 * z i c) * h2
        | linear_combination (z i c) * h2
        | linear_combination (-z i c) * h2
        | linear_combination (2 * z i c * (Complex.I + 1)) * h2
        | linear_combination (-2 * z i c * (Complex.I + 1)) * h2
        | linear_combination (z i c * (Complex.I + 1)) * h2
        | linear_combination (-z i c * (Complex.I + 1)) * h2

/-- The operators `z ↦ z p q • x` that belong to the span. -/
private def RK {k : ℕ} (p q : Fin k) (x : Matrix (Fin k) (Fin k) ℂ) :
    Module.End ℂ (Matrix (Fin k) (Fin k) ℂ) where
  toFun z := z p q • x
  map_add' a b := by simp [add_smul]
  map_smul' a b := by simp [mul_smul]

private lemma RK_ad {k : ℕ} (p q : Fin k) (x : Matrix (Fin k) (Fin k) ℂ)
    (u : Matrix.unitaryGroup (Fin k) ℂ) : AdM u * RK p q x = RK p q (AdM u x) := by
  ext1 z
  change AdM u (z p q • x) = z p q • AdM u x
  rw [map_smul]

private def QQ {k : ℕ} (p q : Fin k) : Submodule ℂ (Matrix (Fin k) (Fin k) ℂ) where
  carrier := {x | RK p q x ∈ AA k}
  add_mem' {a b} ha hb := by
    have e : RK p q (a + b) = RK p q a + RK p q b := by
      ext1 z; change z p q • (a + b) = z p q • a + z p q • b; rw [smul_add]
    change RK p q (a + b) ∈ AA k
    rw [e]; exact add_mem ha hb
  zero_mem' := by
    have e : RK p q (0 : Matrix (Fin k) (Fin k) ℂ) = 0 := by
      ext1 z; change z p q • (0 : Matrix (Fin k) (Fin k) ℂ) = 0; rw [smul_zero]
    change RK p q (0 : Matrix (Fin k) (Fin k) ℂ) ∈ AA k
    rw [e]; exact zero_mem _
  smul_mem' c {a} ha := by
    have e : RK p q (c • a) = c • RK p q a := by
      ext1 z; change z p q • (c • a) = c • (z p q • a); rw [smul_comm]
    change RK p q (c • a) ∈ AA k
    rw [e]; exact Submodule.smul_mem _ _ ha

private lemma QQ_ad {k : ℕ} {p q : Fin k} {x : Matrix (Fin k) (Fin k) ℂ} (hx : x ∈ QQ p q)
    (u : Matrix.unitaryGroup (Fin k) ℂ) : AdM u x ∈ QQ p q := by
  change RK p q (AdM u x) ∈ AA k
  rw [← RK_ad]; exact AA_mul (AdM_mem u) hx

private lemma QQ_pq {k : ℕ} {p q : Fin k} (hpq : p ≠ q) : Matrix.single p q (1 : ℂ) ∈ QQ p q := by
  obtain ⟨R, hR, hR'⟩ := row_mem p
  obtain ⟨S, hS, hS'⟩ := col_mem q
  have e : RK p q (Matrix.single p q (1 : ℂ)) = R * S := by
    ext1 z
    ext i j
    change (z p q • Matrix.single p q (1 : ℂ)) i j = R (S z) i j
    rw [hR', hS', Matrix.smul_apply, Matrix.single_apply]
    by_cases hi : i = p <;> by_cases hj : j = q <;>
      simp [hi, hj, hpq, Ne.symm hpq, eq_comm]
    all_goals (intros; simp_all)
  change RK p q (Matrix.single p q (1 : ℂ)) ∈ AA k
  rw [e]; exact AA_mul hR hS

private lemma perm_unit {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    (σ.permMatrix ℂ) ∈ Matrix.unitaryGroup (Fin k) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
    ← Matrix.permMatrix_mul]
  simp

private lemma AdM_perm {k : ℕ} (σ : Equiv.Perm (Fin k)) (z : Matrix (Fin k) (Fin k) ℂ) (i j : Fin k) :
    AdM ⟨σ.permMatrix ℂ, perm_unit σ⟩ z i j = z (σ i) (σ j) := by
  rw [AdM_apply]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix]
  rw [Matrix.mul_apply]
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Matrix.mul_apply, Equiv.toPEquiv_apply,
    Equiv.symm_apply_eq, eq_comm]
  rw [Finset.sum_eq_single (σ j)]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h; exact hb (by rw [h]; simp)
  · simp

private lemma QQ_cd {k : ℕ} {p q : Fin k} (hpq : p ≠ q) {c d : Fin k} (hcd : c ≠ d) :
    Matrix.single c d (1 : ℂ) ∈ QQ p q := by
  obtain ⟨σ, h1, h2⟩ : ∃ σ : Equiv.Perm (Fin k), σ c = p ∧ σ d = q := by
    refine ⟨(Equiv.swap c p).trans (Equiv.swap ((Equiv.swap c p) d) q), ?_, ?_⟩
    · have h3 : (Equiv.swap c p) d ≠ p := by
        intro h; apply hcd
        have : (Equiv.swap c p) d = (Equiv.swap c p) c := by rw [h, Equiv.swap_apply_left]
        exact ((Equiv.swap c p).injective this).symm
      simp only [Equiv.trans_apply, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne (Ne.symm h3) hpq
    · simp
  have h3 := QQ_ad (QQ_pq hpq) ⟨σ.permMatrix ℂ, perm_unit σ⟩
  convert h3 using 1
  ext i j
  rw [AdM_perm, Matrix.single_apply, Matrix.single_apply, ← h1, ← h2]
  simp [σ.injective.eq_iff]

/-- A reflection in the plane of two coordinates. -/
private def hv {k : ℕ} (c d : Fin k) : Fin k → ℂ :=
  fun i => if i = c then 1 else if i = d then 2 else 0

private def hh {k : ℕ} (c d : Fin k) : Matrix (Fin k) (Fin k) ℂ :=
  1 - (2 / 5 : ℂ) • Matrix.vecMulVec (hv c d) (hv c d)

private lemma hv_dot {k : ℕ} {c d : Fin k} (hcd : c ≠ d) : hv c d ⬝ᵥ hv c d = 5 := by
  have e : ∀ i, hv c d i * hv c d i = (if i = c then 1 else 0) + (if i = d then 4 else 0) := by
    intro i; unfold hv
    by_cases h1 : i = c
    · subst h1; simp [hcd]
    · by_cases h2 : i = d
      · have h3 : ¬ d = c := Ne.symm hcd
        rw [h2]; simp only [h3, if_false, if_true]; norm_num
      · simp [h1, h2]
  rw [dotProduct]
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num

private lemma hh_star {k : ℕ} (c d : Fin k) : star (hh c d) = hh c d := by
  ext i j
  rw [Matrix.star_apply]
  simp only [hh, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply,
    smul_eq_mul]
  unfold hv
  by_cases h : i = j
  · subst h; split_ifs <;> simp
  · rw [if_neg h, if_neg (Ne.symm h)]
    split_ifs <;> simp

private lemma hh_unit {k : ℕ} {c d : Fin k} (hcd : c ≠ d) : hh c d ∈ Matrix.unitaryGroup (Fin k) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, hh_star, hh]
  have h1 : Matrix.vecMulVec (hv c d) (hv c d) * Matrix.vecMulVec (hv c d) (hv c d) =
      (5 : ℂ) • Matrix.vecMulVec (hv c d) (hv c d) := by
    rw [Matrix.vecMulVec_mul_vecMulVec, hv_dot hcd]
    ext i j; simp [Matrix.vecMulVec_apply]; ring
  rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, smul_mul_smul_comm, h1, smul_smul]
  module

private lemma QQ_diag {k : ℕ} {p q : Fin k} (hpq : p ≠ q) {c d : Fin k} (hcd : c ≠ d) :
    Matrix.single c c (1 : ℂ) - Matrix.single d d 1 ∈ QQ p q := by
  have h1 := QQ_ad (QQ_cd hpq hcd) ⟨hh c d, hh_unit hcd⟩
  have e : AdM ⟨hh c d, hh_unit hcd⟩ (Matrix.single c d (1 : ℂ)) =
      (-12 / 25 : ℂ) • (Matrix.single c c 1 - Matrix.single d d 1) + (-9 / 25 : ℂ) • Matrix.single c d 1
        + (16 / 25 : ℂ) • Matrix.single d c 1 := by
    have h2 : AdM ⟨hh c d, hh_unit hcd⟩ (Matrix.single c d (1 : ℂ)) =
        Matrix.of fun i j => hh c d i c * hh c d d j := by
      rw [AdM_apply]
      simp only [hh_star]
      ext i j
      rw [← Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single d]
      · simp
      · intro b _ hb; simp [Matrix.mul_single_apply_of_ne, hb]
      · simp
    have hdc : ¬ d = c := Ne.symm hcd
    have c1 : ∀ i, hh c d i c = if i = c then 3 / 5 else if i = d then -4 / 5 else 0 := by
      intro i
      simp only [hh, hv, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply,
        smul_eq_mul, if_true]
      split_ifs <;> norm_num
    have c2 : ∀ j, hh c d d j = if j = c then -4 / 5 else if j = d then -3 / 5 else 0 := by
      intro j
      simp only [hh, hv, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply,
        smul_eq_mul, hdc, if_true, if_false, eq_comm (a := d) (b := j)]
      split_ifs <;> first | (norm_num; done) | (exfalso; apply hcd; subst_vars; rfl)
    have c3 : ∀ a b i j : Fin k, Matrix.single a b (1 : ℂ) i j = if i = a then (if j = b then 1 else 0) else 0 := by
      intro a b i j
      rw [Matrix.single_apply]
      by_cases h1 : i = a
      · subst h1
        by_cases h2 : j = b
        · subst h2; simp
        · simp [h2, Ne.symm h2]
      · simp [h1, Ne.symm h1]
    rw [h2]
    ext i j
    simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c1, c2, c3]
    split_ifs <;> first | (norm_num; done) | (exfalso; apply hcd; subst_vars; rfl)
  have h3 := QQ_cd hpq hcd
  have h4 := QQ_cd hpq (Ne.symm hcd)
  rw [e] at h1
  have h5 := Submodule.smul_mem _ (-25 / 12 : ℂ) (sub_mem (sub_mem h1 (Submodule.smul_mem _ (16 / 25 : ℂ) h4))
    (Submodule.smul_mem _ (-9 / 25 : ℂ) h3))
  convert h5 using 1
  module

private lemma QQ_all {k : ℕ} {p q : Fin k} (hpq : p ≠ q) {x : Matrix (Fin k) (Fin k) ℂ}
    (hx : x.trace = 0) : x ∈ QQ p q := by
  have e : x = ∑ i, ∑ j, x i j • (Matrix.single i j (1 : ℂ) - if i = j then Matrix.single p p 1 else 0) := by
    have h1 : ∑ i, ∑ j, x i j • (if i = j then Matrix.single p p (1 : ℂ) else 0) = 0 := by
      simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [← Finset.sum_smul]
      have : ∑ i, x i i = 0 := hx
      rw [this, zero_smul]
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [h1, sub_zero]
    conv_lhs => rw [Matrix.matrix_eq_sum_single x]
    simp
  rw [e]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    by_cases hi : i = p
    · subst hi; rw [sub_self]; exact zero_mem _
    · exact QQ_diag hpq hi
  · rw [if_neg hij, sub_zero]; exact QQ_cd hpq hij

private lemma adj_entry {k n : ℕ} (u : Fin n → Matrix.unitaryGroup (Fin k) ℂ) (c : Fin n → ℂ)
    (y : Matrix (Fin k) (Fin k) ℂ) (a b : Fin k) :
    (∑ i, star (c i) • (star (u i : Matrix (Fin k) (Fin k) ℂ) * y * (u i : Matrix (Fin k) (Fin k) ℂ))) a b =
      (star (∑ i, c i • ((u i : Matrix (Fin k) (Fin k) ℂ) * Matrix.single a b (1 : ℂ) *
        star (u i : Matrix (Fin k) (Fin k) ℂ))) * y).trace := by
  have h5 : ∀ M : Matrix (Fin k) (Fin k) ℂ, M a b = (star (Matrix.single a b (1 : ℂ)) * M).trace := by
    intro M
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, star_one, Matrix.trace_single_mul]
    simp
  refine (h5 _).trans ?_
  rw [Finset.mul_sum, Matrix.trace_sum, star_sum, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_smul, smul_mul_assoc, mul_smul_comm, Matrix.trace_smul, Matrix.trace_smul]
  congr 1
  simp only [star_mul, star_star]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Rank one maps as complex combinations of conjugations. -/
private lemma rank_one {k : ℕ} {p q : Fin k} (hpq : p ≠ q) {x : Matrix (Fin k) (Fin k) ℂ}
    (hx : x.trace = 0) : ∃ (n : ℕ) (u : Fin n → Matrix.unitaryGroup (Fin k) ℂ) (c : Fin n → ℂ), 0 < n ∧
      (∀ z : Matrix (Fin k) (Fin k) ℂ, ∑ i, c i • ((u i : Matrix (Fin k) (Fin k) ℂ) * z *
        star (u i : Matrix (Fin k) (Fin k) ℂ)) = z p q • x) ∧
      ∀ y : Matrix (Fin k) (Fin k) ℂ, ∑ i, star (c i) • (star (u i : Matrix (Fin k) (Fin k) ℂ) * y *
        (u i : Matrix (Fin k) (Fin k) ℂ)) = (star x * y).trace • Matrix.single p q 1 := by
  have h1 : RK p q x ∈ Submodule.span ℂ (Set.range AdM) := QQ_all hpq hx
  obtain ⟨n, c, g, h2⟩ := Submodule.mem_span_set'.mp h1
  choose u hu using fun i => (g i).2
  have h3 : ∀ z : Matrix (Fin k) (Fin k) ℂ, ∑ i, c i • ((u i : Matrix (Fin k) (Fin k) ℂ) * z *
        star (u i : Matrix (Fin k) (Fin k) ℂ)) = z p q • x := by
    intro z
    have h4 := congrArg (fun f : Module.End ℂ (Matrix (Fin k) (Fin k) ℂ) => f z) h2
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, ← hu, AdM_apply] at h4
    simp only [Matrix.mul_assoc]
    exact h4
  have h4 : ∀ y : Matrix (Fin k) (Fin k) ℂ, ∑ i, star (c i) • (star (u i : Matrix (Fin k) (Fin k) ℂ) * y *
        (u i : Matrix (Fin k) (Fin k) ℂ)) = (star x * y).trace • Matrix.single p q 1 := by
    intro y
    ext a b
    rw [adj_entry u c y a b, h3, star_smul, smul_mul_assoc, Matrix.trace_smul, Matrix.smul_apply]
    simp only [Matrix.single_apply, smul_eq_mul]
    by_cases h : a = p ∧ b = q
    · rw [if_pos h, if_pos ⟨h.1.symm, h.2.symm⟩]; simp
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩)]; simp
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    have h5 := h3 (Matrix.single p q 1)
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Matrix.single_apply_same, one_smul] at h5
    refine ⟨1, fun _ => 1, fun _ => 0, one_pos, fun z => ?_, fun y => ?_⟩
    · rw [← h5]; simp
    · rw [← h5]; simp
  · exact ⟨n, u, c, h0, h3, h4⟩

/-- A finite family of unitary matrices whose average is the normalized trace. -/
private lemma avg_trace (k : ℕ) [NeZero k] : ∃ (n : ℕ) (u : Fin n → Matrix.unitaryGroup (Fin k) ℂ), 0 < n ∧
    ∀ z : Matrix (Fin k) (Fin k) ℂ, ∑ i, (u i : Matrix (Fin k) (Fin k) ℂ) * z *
        star (u i : Matrix (Fin k) (Fin k) ℂ) = ((n : ℂ) * (z.trace / k)) • (1 : Matrix (Fin k) (Fin k) ℂ) := by
  let ι := (Fin k → Bool) × Fin k
  let sg : Bool → ℂ := fun b => if b then 1 else -1
  have hsg : ∀ b, sg b * star (sg b) = 1 := by intro b; cases b <;> simp [sg]
  let U : ι → Matrix.unitaryGroup (Fin k) ℂ := fun p =>
    ⟨Matrix.diagonal (fun i => sg (p.1 i)), diag_unit _ fun i => hsg _⟩ *
      ⟨(Equiv.addRight p.2).permMatrix ℂ, perm_unit _⟩
  have hU : ∀ (p : ι) (z : Matrix (Fin k) (Fin k) ℂ) (i j : Fin k), ((U p : Matrix (Fin k) (Fin k) ℂ) * z * star (U p : Matrix (Fin k) (Fin k) ℂ)) i j =
      sg (p.1 i) * (z (i + p.2) (j + p.2) * star (sg (p.1 j))) := by
    intro p z i j
    have e : (U p : Matrix (Fin k) (Fin k) ℂ) * z * star (U p : Matrix (Fin k) (Fin k) ℂ) =
        AdM ⟨Matrix.diagonal (fun i => sg (p.1 i)), diag_unit _ fun i => hsg _⟩
          (AdM ⟨(Equiv.addRight p.2).permMatrix ℂ, perm_unit _⟩ z) := by
      simp only [U, AdM_apply, Submonoid.coe_mul, star_mul, Matrix.mul_assoc]
    rw [e, AdM_diag, AdM_perm]
    · rfl
    · exact fun i => hsg _
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
  have hs : ∀ z : Matrix (Fin k) (Fin k) ℂ, ∑ p, (U p : Matrix (Fin k) (Fin k) ℂ) * z *
      star (U p : Matrix (Fin k) (Fin k) ℂ) =
      ((Fintype.card ι : ℂ) * (z.trace / k)) • (1 : Matrix (Fin k) (Fin k) ℂ) := by
    intro z
    ext i j
    rw [Matrix.sum_apply]
    simp only [hU]
    rw [Matrix.smul_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      have e : ∀ p : ι, sg (p.1 i) * (z (i + p.2) (i + p.2) * star (sg (p.1 i))) = z (i + p.2) (i + p.2) := by
        intro p
        calc _ = (sg (p.1 i) * star (sg (p.1 i))) * z (i + p.2) (i + p.2) := by ring
          _ = _ := by rw [hsg, one_mul]
      simp only [e]
      rw [Fintype.sum_prod_type]
      have e2 : ∑ y : Fin k, z (i + y) (i + y) = z.trace :=
        Equiv.sum_comp (Equiv.addLeft i) fun y => z y y
      simp only [e2, Finset.sum_const, Finset.card_univ, ι, Fintype.card_prod, Fintype.card_fin]
      simp only [if_true, smul_eq_mul, nsmul_eq_mul, mul_one]
      push_cast
      field_simp
    · rw [if_neg hij, smul_zero, Fintype.sum_prod_type_right]
      refine Finset.sum_eq_zero fun y _ => ?_
      -- flip the sign at `i`
      let fl : (Fin k → Bool) → (Fin k → Bool) := fun f => Function.update f i (!f i)
      have hfl : Function.Involutive fl := by
        intro f; funext l
        by_cases h : l = i
        · subst h; simp [fl]
        · simp [fl, h]
      let P : Equiv.Perm (Fin k → Bool) := Function.Involutive.toPerm fl hfl
      have h1 := Equiv.sum_comp P (fun f : Fin k → Bool =>
        sg (f i) * (z (i + y) (j + y) * star (sg (f j))))
      have h2 : ∀ f : Fin k → Bool, sg ((P f) i) * (z (i + y) (j + y) * star (sg ((P f) j))) =
          -(sg (f i) * (z (i + y) (j + y) * star (sg (f j)))) := by
        intro f
        have h3 : (P f) i = !f i := by simp [P, fl]
        have h4 : (P f) j = f j := by simp [P, fl, Ne.symm hij]
        rw [h3, h4]
        cases f i <;> simp [sg]
      simp only [h2, Finset.sum_neg_distrib] at h1
      have h5 := neg_eq_iff_add_eq_zero.mp h1
      exact add_self_eq_zero.mp h5
  let eqv := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => U (eqv.symm i), Fintype.card_pos, fun z => ?_⟩
  rw [← hs z]
  exact Equiv.sum_comp eqv.symm fun p => (U p : Matrix (Fin k) (Fin k) ℂ) * z *
      star (U p : Matrix (Fin k) (Fin k) ℂ)

private lemma avg_trace_adj {k n : ℕ} (u : Fin n → Matrix.unitaryGroup (Fin k) ℂ)
    (hu : ∀ z : Matrix (Fin k) (Fin k) ℂ, ∑ i, (u i : Matrix (Fin k) (Fin k) ℂ) * z *
        star (u i : Matrix (Fin k) (Fin k) ℂ) = ((n : ℂ) * (z.trace / k)) • (1 : Matrix (Fin k) (Fin k) ℂ))
    {y : Matrix (Fin k) (Fin k) ℂ} (hy : y.trace = 0) :
    ∑ i, star (u i : Matrix (Fin k) (Fin k) ℂ) * y * (u i : Matrix (Fin k) (Fin k) ℂ) = 0 := by
  ext a b
  have h1 := adj_entry u (fun _ => 1) y a b
  simp only [star_one, one_smul] at h1
  rw [h1, hu, star_smul, star_one, smul_mul_assoc, one_mul, Matrix.trace_smul, hy, smul_zero]; rfl

end MatPart


section Kit

open ReducedWords (adjL adjR proj_commute insq Good wv)
open ReducedWords (US VS clspan_map wv_mem_U wv_mem_V good_nil)
open ReducedWords (vac_mem_U good_cons mul_U V_le_U center_zero center_mem)
open ReducedWords (wv_star words_orth U_orth_V words_dense Uperp_le_V slice)
open ReducedWords (slice_norm)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E}

private lemma sl2 (hΩ : ‖Ω‖ = 1)
    (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) {c : Bool} {x x' : E →L[ℂ] E}
    (hx : x ∈ Y c) (hx' : x' ∈ Y c) {u w : E} (hu : u ∈ US Y Ω c) (hw : w ∈ US Y Ω c) :
    ⟪x u, x' w⟫_ℂ = ⟪x Ω, x' Ω⟫_ℂ * ⟪u, w⟫_ℂ := by
  rw [adjR, ← mul_apply_eq_comp, slice hΩ hfree (mul_mem (star_mem hx') hx) hu hw,
    mul_apply_eq_comp, ← adjR]

/-- The word `a 0 d 0 a 1 d 1 ... b Ω`. -/
private def WW (Ω : E) : (k : ℕ) → (Fin k → E →L[ℂ] E) → (Fin k → E →L[ℂ] E) → (E →L[ℂ] E) → E
  | 0, _, _, b => b Ω
  | k + 1, a, d, b => a 0 (d 0 (WW Ω k (fun i => a i.succ) (fun i => d i.succ) b))

/-- Centered elements of colour `c`. -/
private def Cen (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (c : Bool) (x : E →L[ℂ] E) : Prop :=
  x ∈ Y c ∧ ⟪x Ω, Ω⟫_ℂ = 0

private def ValA (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) {k : ℕ} (a : Fin k → E →L[ℂ] E) :
    Prop := (∀ i, a i ∈ Y false) ∧ ∀ i, i.val ≠ 0 → ⟪(a i) Ω, Ω⟫_ℂ = 0

private lemma ValA.tail {k : ℕ} {a : Fin (k + 1) → E →L[ℂ] E} (h : ValA Y Ω a) :
    ∀ i, Cen Y Ω false ((fun i : Fin k => a i.succ) i) :=
  fun i => ⟨h.1 _, h.2 _ (by simp)⟩

private lemma ValA.of_cen {k : ℕ} {a : Fin k → E →L[ℂ] E} (h : ∀ i, Cen Y Ω false (a i)) :
    ValA Y Ω a := ⟨fun i => (h i).1, fun i _ => (h i).2⟩

private lemma base_mem_U (hΩ : ‖Ω‖ = 1) {b : E →L[ℂ] E} (hb : b ∈ Y false) : b Ω ∈ US Y Ω true := by
  set t := (starRingEnd ℂ ⟪b Ω, Ω⟫_ℂ) with ht
  have h1 := V_le_U (Y := Y) (Ω := Ω) (c := false) (c' := true) (by simp)
    (mul_U (center_mem hb t) (center_zero hΩ b) (vac_mem_U false))
  have h2 := (US Y Ω true).add_mem h1 ((US Y Ω true).smul_mem t (vac_mem_U true))
  have e : (b - t • (1 : E →L[ℂ] E)) Ω + t • Ω = b Ω := by simp
  rwa [e] at h2

private lemma WW_mem_U (hΩ : ‖Ω‖ = 1) {b : E →L[ℂ] E} (hb : b ∈ Y false) : ∀ (k : ℕ)
    (a d : Fin k → E →L[ℂ] E), (∀ i, Cen Y Ω false (a i)) → (∀ i, Cen Y Ω true (d i)) →
    WW Ω k a d b ∈ US Y Ω true := by
  intro k
  induction k with
  | zero => intro a d _ _; exact base_mem_U hΩ hb
  | succ k ih =>
    intro a d ha hd
    have h1 := mul_U (hd 0).1 (hd 0).2 (ih _ _ (fun i => ha i.succ) (fun i => hd i.succ))
    exact V_le_U (by simp) (mul_U (ha 0).1 (ha 0).2 (V_le_U (by simp) h1))

/-- The part of a word after the first `A` letter. -/
private lemma WW_tail_V (hΩ : ‖Ω‖ = 1) {b : E →L[ℂ] E} (hb : b ∈ Y false) {k : ℕ}
    {a d : Fin (k + 1) → E →L[ℂ] E} (ha : ValA Y Ω a) (hd : ∀ i, Cen Y Ω true (d i)) :
    d 0 (WW Ω k (fun i => a i.succ) (fun i => d i.succ) b) ∈ VS Y Ω true :=
  mul_U (hd 0).1 (hd 0).2 (WW_mem_U hΩ hb k _ _ ha.tail (fun i => hd i.succ))

private lemma WW_gram (hΩ : ‖Ω‖ = 1)
    (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) {b b' : E →L[ℂ] E} (hb : b ∈ Y false)
    (hb' : b' ∈ Y false) : ∀ (k : ℕ) (a d a' d' : Fin k → E →L[ℂ] E), ValA Y Ω a → ValA Y Ω a' →
    (∀ i, Cen Y Ω true (d i)) → (∀ i, Cen Y Ω true (d' i)) →
    ⟪WW Ω k a d b, WW Ω k a' d' b'⟫_ℂ =
      ((∏ i, ⟪a i Ω, a' i Ω⟫_ℂ) * ⟪b Ω, b' Ω⟫_ℂ) * ∏ i, ⟪d i Ω, d' i Ω⟫_ℂ := by
  intro k
  induction k with
  | zero => intro a d a' d' _ _ _ _; simp [WW]
  | succ k ih =>
    intro a d a' d' ha ha' hd hd'
    have h1 := WW_tail_V hΩ hb ha hd
    have h2 := WW_tail_V hΩ hb' ha' hd'
    have h3 := WW_mem_U hΩ hb k _ _ ha.tail (fun i => hd i.succ)
    have h4 := WW_mem_U hΩ hb' k _ _ ha'.tail (fun i => hd' i.succ)
    rw [WW, WW, sl2 hΩ hfree (ha.1 0) (ha'.1 0) (V_le_U (by simp) h1) (V_le_U (by simp) h2),
      sl2 hΩ hfree (hd 0).1 (hd' 0).1 h3 h4,
      ih _ _ _ _ (ValA.of_cen ha.tail) (ValA.of_cen ha'.tail) (fun i => hd i.succ)
        (fun i => hd' i.succ), Fin.prod_univ_succ, Fin.prod_univ_succ]
    ring

private lemma WW_orth (hΩ : ‖Ω‖ = 1)
    (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) {b b' : E →L[ℂ] E} (hb : b ∈ Y false)
    (hb' : b' ∈ Y false) : ∀ (k l : ℕ) (a d : Fin k → E →L[ℂ] E) (a' d' : Fin l → E →L[ℂ] E),
    k ≠ l → ValA Y Ω a → ValA Y Ω a' →
    (∀ i, Cen Y Ω true (d i)) → (∀ i, Cen Y Ω true (d' i)) →
    ⟪WW Ω k a d b, WW Ω l a' d' b'⟫_ℂ = 0 := by
  have key : ∀ (l : ℕ) (a' d' : Fin (l + 1) → E →L[ℂ] E) (b b' : E →L[ℂ] E), b ∈ Y false →
      b' ∈ Y false → ValA Y Ω a' → (∀ i, Cen Y Ω true (d' i)) →
      ⟪b Ω, WW Ω (l + 1) a' d' b'⟫_ℂ = 0 := by
    intro l a' d' b b' hb hb' ha' hd'
    rw [WW, adjR, ← mul_apply_eq_comp]
    exact U_orth_V hfree (base_mem_U hΩ (mul_mem (star_mem (ha'.1 0)) hb))
      (WW_tail_V hΩ hb' ha' hd')
  intro k
  induction k with
  | zero =>
    intro l a d a' d' hkl _ ha' _ hd'
    cases l with
    | zero => exact absurd rfl hkl
    | succ l => exact key l a' d' b b' hb hb' ha' hd'
  | succ k ih =>
    intro l a d a' d' hkl ha ha' hd hd'
    cases l with
    | zero => exact inner_eq_zero_symm.mp (key k a d b' b hb' hb ha hd)
    | succ l =>
      have h1 := WW_tail_V hΩ hb ha hd
      have h2 := WW_tail_V hΩ hb' ha' hd'
      have h3 := WW_mem_U hΩ hb k _ _ ha.tail (fun i => hd i.succ)
      have h4 := WW_mem_U hΩ hb' l _ _ ha'.tail (fun i => hd' i.succ)
      rw [WW, WW, sl2 hΩ hfree (ha.1 0) (ha'.1 0) (V_le_U (by simp) h1) (V_le_U (by simp) h2),
        sl2 hΩ hfree (hd 0).1 (hd' 0).1 h3 h4,
        ih l _ _ _ _ (by omega) (ValA.of_cen ha.tail) (ValA.of_cen ha'.tail) (fun i => hd i.succ)
          (fun i => hd' i.succ)]
      ring

/-- Centering with a linear scalar. -/
private def cn (Ω : E) (x : E →L[ℂ] E) : E →L[ℂ] E := x - ⟪Ω, x Ω⟫_ℂ • (1 : E →L[ℂ] E)

private lemma cn_cen (hΩ : ‖Ω‖ = 1) {c : Bool} {x : E →L[ℂ] E} (hx : x ∈ Y c) :
    Cen Y Ω c (cn Ω x) := by
  have e : ⟪Ω, x Ω⟫_ℂ = starRingEnd ℂ ⟪x Ω, Ω⟫_ℂ := (inner_conj_symm _ _).symm
  exact ⟨center_mem hx _, by rw [cn, e]; exact center_zero hΩ x⟩

private lemma exp0 (f b : E →L[ℂ] E) :
    f (WW Ω 0 Fin.elim0 Fin.elim0 b) =
      WW Ω 1 (fun _ => 1) (fun _ => cn Ω f) b + ⟪Ω, f Ω⟫_ℂ • WW Ω 0 Fin.elim0 Fin.elim0 b := by
  simp [WW, cn]

private lemma exp1 (f b : E →L[ℂ] E) (k : ℕ) (a d : Fin (k + 1) → E →L[ℂ] E) :
    f (WW Ω (k + 1) a d b) =
      WW Ω (k + 2) (Fin.cons 1 (Fin.cons (cn Ω (a 0)) fun i => a i.succ)) (Fin.cons (cn Ω f) d) b
      + ⟪Ω, f Ω⟫_ℂ • WW Ω (k + 1) (Fin.cons (cn Ω (a 0)) fun i => a i.succ) d b
      + ⟪Ω, a 0 Ω⟫_ℂ • WW Ω (k + 1) (Fin.cons 1 fun i => a i.succ)
          (Fin.cons (cn Ω (f * d 0)) fun i => d i.succ) b
      + (⟪Ω, a 0 Ω⟫_ℂ * ⟪Ω, (f * d 0) Ω⟫_ℂ) • WW Ω k (fun i => a i.succ) (fun i => d i.succ) b := by
  simp only [WW, cn, Fin.cons_zero, Fin.cons_succ, one_apply_eq_self, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, map_sub, map_smul, mul_apply_eq_comp, smul_sub, smul_smul]
  abel_nf
  try module

private lemma expA (x b : E →L[ℂ] E) (k : ℕ) (a d : Fin (k + 1) → E →L[ℂ] E) :
    x (WW Ω (k + 1) a d b) = WW Ω (k + 1) (Fin.cons (x * a 0) fun i => a i.succ) d b := by
  simp only [WW, Fin.cons_zero, Fin.cons_succ, mul_apply_eq_comp]

private lemma valA_cons {x : E →L[ℂ] E} (hx : x ∈ Y false) {k : ℕ} {a : Fin k → E →L[ℂ] E}
    (ha : ∀ i, Cen Y Ω false (a i)) : ValA Y Ω (Fin.cons x a : Fin (k + 1) → E →L[ℂ] E) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) i
    · exact hx
    · exact (ha j).1
  · revert hi
    refine Fin.cases ?_ (fun j _ => ?_) i
    · intro hi; exact absurd rfl hi
    · exact (ha j).2

private lemma cen_cons {c : Bool} {x : E →L[ℂ] E} (hx : Cen Y Ω c x) {k : ℕ} {a : Fin k → E →L[ℂ] E}
    (ha : ∀ i, Cen Y Ω c (a i)) : ∀ i, Cen Y Ω c ((Fin.cons x a : Fin (k + 1) → E →L[ℂ] E) i) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hx
  · exact ha j

/-- All words with letters in a dense star subalgebra `B` of the first algebra. -/
private def Wds (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (B : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) :
    Set E :=
  {ξ | ∃ (k : ℕ) (a d : Fin k → E →L[ℂ] E) (b : E →L[ℂ] E), ValA Y Ω a ∧
    (∀ i, Cen Y Ω true (d i)) ∧ (∀ i, d i ∈ B) ∧ b ∈ Y false ∧ ξ = WW Ω k a d b}

private lemma Wds_dense {L B : StarSubalgebra ℂ (E →L[ℂ] E)} (hΩ : ‖Ω‖ = 1)
    (hcyc : Dense {ξ : E | ∃ x ∈ L, ξ = x Ω})
    (hL : Set.centralizer (Set.centralizer ((Y true : Set (E →L[ℂ] E)) ∪ Y false)) = L)
    (hB : Set.centralizer (Set.centralizer (B : Set (E →L[ℂ] E))) = Y true) :
    (Submodule.span ℂ (Wds Y B Ω)).topologicalClosure = ⊤ := by
  have hBY : ∀ x ∈ B, x ∈ Y true := by
    intro x hx
    have : x ∈ Set.centralizer (Set.centralizer (B : Set (E →L[ℂ] E))) :=
      Set.subset_centralizer_centralizer hx
    rw [hB] at this; exact this
  set Z := (Submodule.span ℂ (Wds Y B Ω)).topologicalClosure with hZ
  have hZc : IsClosed (Z : Set E) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace Z := hZc.completeSpace_coe
  have hmem : ∀ ξ ∈ Wds Y B Ω, ξ ∈ Z := fun l hl =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span hl)
  have hcB : ∀ x ∈ B, cn Ω x ∈ B := fun x hx => sub_mem hx (B.smul_mem (one_mem _) _)
  have hinvA : ∀ x ∈ Y false, ∀ z ∈ Z, x z ∈ Z := by
    intro x hx z hz
    refine clspan_map hZc x ?_ hz
    rintro _ ⟨k, a, d, b, ha, hd, hdB, hb, rfl⟩
    cases k with
    | zero => exact hmem _ ⟨0, a, d, x * b, ha, hd, hdB, mul_mem hx hb, rfl⟩
    | succ k =>
      rw [expA]
      exact hmem _ ⟨k + 1, _, d, b, valA_cons (mul_mem hx (ha.1 0)) ha.tail, hd, hdB, hb, rfl⟩
  have hinvB : ∀ x ∈ B, ∀ z ∈ Z, x z ∈ Z := by
    intro x hx z hz
    refine clspan_map hZc x ?_ hz
    rintro _ ⟨k, a, d, b, ha, hd, hdB, hb, rfl⟩
    cases k with
    | zero =>
      have e := exp0 (Ω := Ω) x b
      have e0 : WW Ω 0 a d b = WW Ω 0 Fin.elim0 Fin.elim0 b := rfl
      rw [e0, e]
      refine Z.add_mem (hmem _ ⟨1, _, _, b, ⟨fun _ => one_mem _, fun i hi => absurd (by omega) hi⟩,
        fun _ => cn_cen hΩ (hBY x hx), fun _ => hcB x hx, hb, rfl⟩) (Z.smul_mem _ (hmem _
        ⟨0, _, _, b, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0, fun i => i.elim0, hb, rfl⟩))
    | succ k =>
      rw [exp1]
      have h0 : Cen Y Ω false (cn Ω (a 0)) := cn_cen hΩ (ha.1 0)
      have hxd : x * d 0 ∈ B := mul_mem hx (hdB 0)
      refine Z.add_mem (Z.add_mem (Z.add_mem ?_ (Z.smul_mem _ ?_)) (Z.smul_mem _ ?_)) (Z.smul_mem _ ?_)
      · refine hmem _ ⟨k + 2, _, _, b, valA_cons (one_mem _) (cen_cons h0 ha.tail),
          cen_cons (cn_cen hΩ (hBY x hx)) hd, fun i => ?_, hb, rfl⟩
        refine Fin.cases ?_ (fun j => ?_) i
        · exact hcB x hx
        · exact hdB j
      · exact hmem _ ⟨k + 1, _, _, b, valA_cons h0.1 ha.tail, hd, hdB, hb, rfl⟩
      · refine hmem _ ⟨k + 1, _, _, b, valA_cons (one_mem _) ha.tail,
          cen_cons (cn_cen hΩ (hBY _ hxd)) (fun i => hd i.succ), fun i => ?_, hb, rfl⟩
        refine Fin.cases ?_ (fun j => ?_) i
        · exact hcB _ hxd
        · exact hdB j.succ
      · exact hmem _ ⟨k, _, _, b, ValA.of_cen ha.tail, fun i => hd i.succ, fun i => hdB i.succ, hb, rfl⟩
  have hcomB : Z.starProjection ∈ Set.centralizer (B : Set (E →L[ℂ] E)) :=
    fun g hg => proj_commute Z g (hinvB g hg) (hinvB _ (star_mem hg))
  have hcom : ∀ g ∈ (Y true : Set (E →L[ℂ] E)) ∪ Y false,
      g * Z.starProjection = Z.starProjection * g := by
    rintro g (hg | hg)
    · rw [← hB] at hg
      exact (hg _ hcomB).symm
    · exact proj_commute Z g (hinvA g hg) (hinvA _ (star_mem hg))
  have hΩZ : Ω ∈ Z := by
    have h := hmem (WW Ω 0 Fin.elim0 Fin.elim0 1) ⟨0, _, _, 1, ⟨fun i => i.elim0, fun i => i.elim0⟩,
      fun i => i.elim0, fun i => i.elim0, one_mem _, rfl⟩
    simpa [WW] using h
  have hsub : {ξ : E | ∃ x ∈ L, ξ = x Ω} ⊆ (Z : Set E) := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ Set.centralizer (Set.centralizer ((Y true : Set (E →L[ℂ] E)) ∪ Y false)) := by
      rw [hL]; exact hx
    have h1 := hx' Z.starProjection (fun g hg => hcom g hg)
    have h2 := congrArg (fun f : E →L[ℂ] E => f Ω) h1
    simp only [mul_apply_eq_comp] at h2
    rw [Submodule.starProjection_eq_self_iff.mpr hΩZ] at h2
    rw [← h2]
    exact Submodule.starProjection_apply_mem _ _
  rw [eq_top_iff]
  intro ξ _
  exact hZc.closure_subset_iff.mpr hsub (hcyc ξ)


/-- The standing hypotheses. -/
private structure Ctx (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (L B : StarSubalgebra ℂ (E →L[ℂ] E))
    (Ω : E) : Prop where
  hΩ : ‖Ω‖ = 1
  htr : ∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ
  hcyc : Dense {ξ : E | ∃ x ∈ L, ξ = x Ω}
  hL : Set.centralizer (Set.centralizer ((Y true : Set (E →L[ℂ] E)) ∪ Y false)) = L
  hB : Set.centralizer (Set.centralizer (B : Set (E →L[ℂ] E))) = Y true
  hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0

variable {L B : StarSubalgebra ℂ (E →L[ℂ] E)}

private lemma Ctx.le (h : Ctx Y L B Ω) (c : Bool) {x : E →L[ℂ] E} (hx : x ∈ Y c) : x ∈ L := by
  have h1 : x ∈ Set.centralizer (Set.centralizer ((Y true : Set (E →L[ℂ] E)) ∪ Y false)) := by
    apply Set.subset_centralizer_centralizer
    cases c
    · exact Or.inr hx
    · exact Or.inl hx
  rw [h.hL] at h1; exact h1

private lemma Ctx.Ble (h : Ctx Y L B Ω) {x : E →L[ℂ] E} (hx : x ∈ B) : x ∈ Y true := by
  have h1 : x ∈ Set.centralizer (Set.centralizer (B : Set (E →L[ℂ] E))) :=
    Set.subset_centralizer_centralizer hx
  rw [h.hB] at h1; exact h1

private lemma Ctx.tr (h : Ctx Y L B Ω) {x y : E →L[ℂ] E} (hx : x ∈ Y true) (hy : y ∈ Y true) :
    ⟪Ω, (x * y) Ω⟫_ℂ = ⟪Ω, (y * x) Ω⟫_ℂ := by
  rw [← inner_conj_symm, h.htr x (h.le _ hx) y (h.le _ hy), inner_conj_symm]

/-- Two bounded operators that agree on the words are equal. -/
private lemma Ctx.ext (h : Ctx Y L B Ω) {S T : E →L[ℂ] E} (h1 : ∀ ξ ∈ Wds Y B Ω, S ξ = T ξ) : S = T := by
  have hd := Wds_dense h.hΩ h.hcyc h.hL h.hB
  ext ξ
  have hc : IsClosed {ξ : E | S ξ = T ξ} := isClosed_eq S.continuous T.continuous
  have h2 : (Submodule.span ℂ (Wds Y B Ω)) ≤ LinearMap.eqLocus (S : E →ₗ[ℂ] E) (T : E →ₗ[ℂ] E) :=
    Submodule.span_le.mpr h1
  have h3 := Submodule.topologicalClosure_minimal _ h2 hc
  rw [hd] at h3
  exact h3 (Submodule.mem_top (x := ξ))

private lemma iso_of_gram {ι : Type} (v v' : ι → E) (hg : ∀ i j, ⟪v i, v j⟫_ℂ = ⟪v' i, v' j⟫_ℂ)
    (hd : (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤) :
    ∃ V : E →L[ℂ] E, (∀ i, V (v i) = v' i) ∧ ∀ ξ η, ⟪V ξ, V η⟫_ℂ = ⟪ξ, η⟫_ℂ := by
  set e : (ι →₀ ℂ) →ₗ[ℂ] E := Finsupp.linearCombination ℂ v with he
  set f : (ι →₀ ℂ) →ₗ[ℂ] E := Finsupp.linearCombination ℂ v' with hf
  have hef : ∀ x y, ⟪f x, f y⟫_ℂ = ⟪e x, e y⟫_ℂ := by
    intro x y
    simp only [he, hf, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, hg]
  have hn : ∀ x, ‖f x‖ = ‖e x‖ := by
    intro x
    have h1 := hef x x
    rw [insq, insq] at h1
    have h2 : ‖f x‖ ^ 2 = ‖e x‖ ^ 2 := by exact_mod_cast h1
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2
  have hdr : DenseRange e := by
    have h1 : (LinearMap.range e).topologicalClosure = ⊤ := by
      rw [he, Finsupp.range_linearCombination]; exact hd
    have h2 := Submodule.dense_iff_topologicalClosure_eq_top.mpr h1
    rw [DenseRange, ← LinearMap.coe_range]; exact h2
  have hb : ∃ C, ∀ x, ‖f x‖ ≤ C * ‖e x‖ := ⟨1, fun x => by rw [hn, one_mul]⟩
  set V := f.extendOfNorm e with hV
  have hVe : ∀ x, V (e x) = f x := fun x => LinearMap.extendOfNorm_eq hdr hb x
  refine ⟨V, fun i => ?_, fun ξ η => ?_⟩
  · have := hVe (Finsupp.single i 1)
    simpa [he, hf] using this
  · have h1 : IsClosed {p : E × E | ⟪V p.1, V p.2⟫_ℂ = ⟪p.1, p.2⟫_ℂ} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    have h2 : DenseRange (Prod.map e e) := hdr.prodMap hdr
    have h3 : Set.range (Prod.map e e) ⊆ {p : E × E | ⟪V p.1, V p.2⟫_ℂ = ⟪p.1, p.2⟫_ℂ} := by
      rintro _ ⟨⟨x, y⟩, rfl⟩
      simp only [Set.mem_setOf_eq, Prod.map_apply, hVe, hef]
    exact h1.closure_subset_iff.mpr h3 (h2 (ξ, η))

/-- Unitary elements of a star subalgebra. -/
private def Un (D : StarSubalgebra ℂ (E →L[ℂ] E)) (u : E →L[ℂ] E) : Prop :=
  u ∈ D ∧ star u * u = 1 ∧ u * star u = 1

private lemma Un.star {D : StarSubalgebra ℂ (E →L[ℂ] E)} {u : E →L[ℂ] E} (h : Un D u) :
    Un D (star u) := ⟨star_mem h.1, by rw [star_star]; exact h.2.2, by rw [star_star]; exact h.2.1⟩

private lemma Un.mul {D : StarSubalgebra ℂ (E →L[ℂ] E)} {u w : E →L[ℂ] E} (h : Un D u) (h' : Un D w) :
    Un D (u * w) := by
  refine ⟨mul_mem h.1 h'.1, ?_, ?_⟩
  · rw [star_mul, mul_assoc, ← mul_assoc (Star.star u), h.2.1, one_mul, h'.2.1]
  · rw [star_mul, mul_assoc, ← mul_assoc w, h'.2.2, one_mul, h.2.2]

private lemma Ctx.UnB (h : Ctx Y L B Ω) {u : E →L[ℂ] E} (hu : Un B u) : Un (Y true) u :=
  ⟨h.Ble hu.1, hu.2⟩

/-- Conjugation. -/
private def th (u x : E →L[ℂ] E) : E →L[ℂ] E := u * x * star u

private lemma th_tr (h : Ctx Y L B Ω) {u x : E →L[ℂ] E} (hu : Un (Y true) u) (hx : x ∈ Y true) :
    ⟪Ω, th u x Ω⟫_ℂ = ⟪Ω, x Ω⟫_ℂ := by
  rw [th, h.tr (mul_mem hu.1 hx) (star_mem hu.1), ← mul_assoc, hu.2.1, one_mul]

private lemma th_cn (h : Ctx Y L B Ω) {u x : E →L[ℂ] E} (hu : Un (Y true) u) (hx : x ∈ Y true) :
    th u (cn Ω x) = cn Ω (th u x) := by
  rw [cn, cn, th_tr h hu hx, th, th, mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, hu.2.2]

private lemma th_mul {D : StarSubalgebra ℂ (E →L[ℂ] E)} {u x y : E →L[ℂ] E} (hu : Un D u) :
    th u (x * y) = th u x * th u y := by
  rw [th, th, th]
  calc u * (x * y) * star u = u * x * 1 * y * star u := by simp only [mul_assoc, one_mul]
    _ = _ := by rw [← hu.2.1]; simp only [mul_assoc]

private lemma th_mem {D : StarSubalgebra ℂ (E →L[ℂ] E)} {u x : E →L[ℂ] E} (hu : Un D u) (hx : x ∈ D) :
    th u x ∈ D := mul_mem (mul_mem hu.1 hx) (star_mem hu.1)

private lemma th_cen (h : Ctx Y L B Ω) {u x : E →L[ℂ] E} (hu : Un (Y true) u) (hx : Cen Y Ω true x) :
    Cen Y Ω true (th u x) := by
  refine ⟨th_mem hu hx.1, ?_⟩
  have h1 := th_tr h hu hx.1
  rw [inner_eq_zero_symm.mp hx.2] at h1
  exact inner_eq_zero_symm.mp h1

private lemma th_star {D : StarSubalgebra ℂ (E →L[ℂ] E)} {u x : E →L[ℂ] E} (hu : Un D u) :
    th (star u) (th u x) = x := by
  rw [th, th, star_star]
  calc star u * (u * x * star u) * u = (star u * u) * x * (star u * u) := by simp only [mul_assoc]
    _ = x := by rw [hu.2.1, one_mul, mul_one]

private lemma th_th {u w x : E →L[ℂ] E} : th u (th w x) = th (u * w) x := by
  simp only [th, star_mul, mul_assoc]

/-- Defining property of the unitary that implements `Ad u * id`. -/
private def IsV (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (u V : E →L[ℂ] E) : Prop :=
  (∀ (k : ℕ) (a d : Fin k → E →L[ℂ] E) (b : E →L[ℂ] E), ValA Y Ω a → (∀ i, Cen Y Ω true (d i)) →
    b ∈ Y false → V (WW Ω k a d b) = WW Ω k a (fun i => th u (d i)) b) ∧
  ∀ ξ η, ⟪V ξ, V η⟫_ℂ = ⟪ξ, η⟫_ℂ

private lemma exV (h : Ctx Y L B Ω) {u : E →L[ℂ] E} (hu : Un (Y true) u) : ∃ V, IsV Y Ω u V := by
  let ι := {p : Σ k : ℕ, (Fin k → E →L[ℂ] E) × (Fin k → E →L[ℂ] E) × (E →L[ℂ] E) //
    ValA Y Ω p.2.1 ∧ (∀ i, Cen Y Ω true (p.2.2.1 i)) ∧ p.2.2.2 ∈ Y false}
  have key := iso_of_gram (ι := ι) (fun p => WW Ω p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2)
    (fun p => WW Ω p.1.1 p.1.2.1 (fun i => th u (p.1.2.2.1 i)) p.1.2.2.2) ?_ ?_
  · obtain ⟨V, hV, hV'⟩ := key
    exact ⟨V, fun k a d b ha hd hb => hV ⟨⟨k, a, d, b⟩, ha, hd, hb⟩, hV'⟩
  · rintro ⟨⟨k, a, d, b⟩, ha, hd, hb⟩ ⟨⟨l, a', d', b'⟩, ha', hd', hb'⟩
    simp only at ha hd hb ha' hd' hb' ⊢
    by_cases hkl : k = l
    · subst hkl
      rw [WW_gram h.hΩ h.hfree hb hb' k _ _ _ _ ha ha' hd hd', WW_gram h.hΩ h.hfree hb hb' k _ _ _ _
        ha ha' (fun i => th_cen h hu (hd i)) (fun i => th_cen h hu (hd' i))]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      have e : star (th u (d i)) * th u (d' i) = th u (star (d i) * d' i) := by
        rw [th_mul hu]; simp only [th, star_mul, star_star, mul_assoc]
      rw [adjL, adjL (th u (d i)), ← mul_apply_eq_comp, ← mul_apply_eq_comp, e,
        th_tr h hu (mul_mem (star_mem (hd i).1) (hd' i).1)]
    · rw [WW_orth h.hΩ h.hfree hb hb' k l _ _ _ _ hkl ha ha' hd hd', WW_orth h.hΩ h.hfree hb hb' k l
        _ _ _ _ hkl ha ha' (fun i => th_cen h hu (hd i)) (fun i => th_cen h hu (hd' i))]
  · rw [eq_top_iff, ← Wds_dense h.hΩ h.hcyc h.hL h.hB]
    apply Submodule.topologicalClosure_mono
    apply Submodule.span_mono
    rintro _ ⟨k, a, d, b, ha, hd, -, hb, rfl⟩
    exact ⟨⟨⟨k, a, d, b⟩, ha, hd, hb⟩, rfl⟩

open Classical in
private def VV (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (u : E →L[ℂ] E) : E →L[ℂ] E :=
  if h : ∃ V, IsV Y Ω u V then h.choose else 0

private lemma VV_spec (h : Ctx Y L B Ω) {u : E →L[ℂ] E} (hu : Un (Y true) u) : IsV Y Ω u (VV Y Ω u) := by
  have h1 := exV h hu
  rw [VV, dif_pos h1]; exact h1.choose_spec

private lemma VV_mul (h : Ctx Y L B Ω) {u w : E →L[ℂ] E} (hu : Un (Y true) u) (hw : Un (Y true) w) :
    VV Y Ω u * VV Y Ω w = VV Y Ω (u * w) := by
  apply h.ext
  rintro _ ⟨k, a, d, b, ha, hd, -, hb, rfl⟩
  rw [mul_apply_eq_comp, (VV_spec h hw).1 k a d b ha hd hb,
    (VV_spec h hu).1 k a _ b ha (fun i => th_cen h hw (hd i)) hb,
    (VV_spec h (hu.mul hw)).1 k a d b ha hd hb]
  simp only [th_th]

private lemma VV_inv (h : Ctx Y L B Ω) {u : E →L[ℂ] E} (hu : Un (Y true) u) :
    VV Y Ω u * VV Y Ω (star u) = 1 := by
  apply h.ext
  rintro _ ⟨k, a, d, b, ha, hd, -, hb, rfl⟩
  have e : ∀ x, th u (th (star u) x) = x := fun x => by
    have := th_star (x := x) hu.star; rwa [star_star] at this
  rw [mul_apply_eq_comp, (VV_spec h hu.star).1 k a d b ha hd hb,
    (VV_spec h hu).1 k a _ b ha (fun i => th_cen h hu.star (hd i)) hb]
  simp only [e, one_apply_eq_self]

private lemma VV_star (h : Ctx Y L B Ω) {u : E →L[ℂ] E} (hu : Un (Y true) u) :
    star (VV Y Ω u) = VV Y Ω (star u) := by
  ext η
  refine ext_inner_left ℂ fun ξ => ?_
  rw [← adjL]
  have h1 : VV Y Ω u (VV Y Ω (star u) η) = η := by rw [← mul_apply_eq_comp, VV_inv h hu]; rfl
  conv_lhs => rw [← h1]
  rw [(VV_spec h hu).2]

private lemma VV_norm (h : Ctx Y L B Ω) {u : E →L[ℂ] E} (hu : Un (Y true) u) (ξ : E) :
    ‖VV Y Ω u ξ‖ = ‖ξ‖ := by
  have h1 := (VV_spec h hu).2 ξ ξ
  rw [insq, insq] at h1
  have h2 : ‖VV Y Ω u ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by exact_mod_cast h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

private lemma VV_A (h : Ctx Y L B Ω) {u x : E →L[ℂ] E} (hu : Un (Y true) u) (hx : x ∈ Y false) :
    VV Y Ω u * x = x * VV Y Ω u := by
  apply h.ext
  rintro _ ⟨k, a, d, b, ha, hd, -, hb, rfl⟩
  rw [mul_apply_eq_comp, mul_apply_eq_comp, (VV_spec h hu).1 k a d b ha hd hb]
  cases k with
  | zero => exact (VV_spec h hu).1 0 a d (x * b) ha hd (mul_mem hx hb)
  | succ k =>
    rw [expA x, expA x, (VV_spec h hu).1 (k + 1) _ d b (valA_cons (mul_mem hx (ha.1 0)) ha.tail) hd hb]

private lemma VV_b (h : Ctx Y L B Ω) {u b : E →L[ℂ] E} (hu : Un (Y true) u) (hb : b ∈ Y false) :
    VV Y Ω u (b Ω) = b Ω :=
  (VV_spec h hu).1 0 Fin.elim0 Fin.elim0 b ⟨fun i => i.elim0, fun i => i.elim0⟩ (fun i => i.elim0) hb

private lemma th_cons {k : ℕ} (u x : E →L[ℂ] E) (d : Fin k → E →L[ℂ] E) :
    (fun i => th u ((Fin.cons x d : Fin (k + 1) → E →L[ℂ] E) i)) =
      (Fin.cons (th u x) fun i => th u (d i)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

private lemma VV_D (h : Ctx Y L B Ω) {u x : E →L[ℂ] E} (hu : Un (Y true) u) (hx : x ∈ Y true) :
    VV Y Ω u * x = th u x * VV Y Ω u := by
  have hV := (VV_spec h hu).1
  apply h.ext
  rintro _ ⟨k, a, d, b, ha, hd, -, hb, rfl⟩
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hV k a d b ha hd hb]
  cases k with
  | zero =>
    have e0 : WW Ω 0 a d b = WW Ω 0 Fin.elim0 Fin.elim0 b := rfl
    have e1 : WW Ω 0 a (fun i => th u (d i)) b = WW Ω 0 Fin.elim0 Fin.elim0 b := rfl
    rw [e0, e1, exp0, exp0, map_add, map_smul, hV 1 _ _ b ⟨fun _ => one_mem _, fun i hi => absurd (by omega) hi⟩
      (fun _ => cn_cen h.hΩ hx) hb, th_tr h hu hx, th_cn h hu hx]
    congr 2
    exact VV_b h hu hb
  | succ k =>
    have h0 : Cen Y Ω false (cn Ω (a 0)) := cn_cen h.hΩ (ha.1 0)
    have hxd : x * d 0 ∈ Y true := mul_mem hx (hd 0).1
    rw [exp1, exp1, map_add, map_add, map_add, map_smul, map_smul, map_smul,
      hV (k + 2) _ _ b (valA_cons (one_mem _) (cen_cons h0 ha.tail)) (cen_cons (cn_cen h.hΩ hx) hd) hb,
      hV (k + 1) _ _ b (valA_cons h0.1 ha.tail) hd hb,
      hV (k + 1) _ _ b (valA_cons (one_mem _) ha.tail) (cen_cons (cn_cen h.hΩ hxd) (fun i => hd i.succ)) hb,
      hV k _ _ b (ValA.of_cen ha.tail) (fun i => hd i.succ) hb, th_cons, th_cons, th_cn h hu hx,
      th_cn h hu hxd, th_tr h hu hx, ← th_mul hu, th_tr h hu hxd]

private lemma WW_cont {X : Type} [TopologicalSpace X] {b : E →L[ℂ] E} : ∀ (k : ℕ)
    (a : Fin k → E →L[ℂ] E) (d : X → Fin k → E →L[ℂ] E), (∀ i, Continuous fun x => d x i) →
    Continuous fun x => WW Ω k a (d x) b := by
  intro k
  induction k with
  | zero => intro a d _; exact continuous_const
  | succ k ih =>
    intro a d hd
    exact (a 0).continuous.comp ((hd 0).clm_apply (ih _ _ fun i => hd i.succ))

/-- Equicontinuous families of operators are strongly continuous if they are so on words. -/
private lemma VV_cont (h : Ctx Y L B Ω) {X : Type} [TopologicalSpace X] {g : X → E →L[ℂ] E}
    (hg : Continuous g) (hu : ∀ x, Un (Y true) (g x)) {f : X → E} (hf : Continuous f) :
    Continuous fun x => VV Y Ω (g x) (f x) := by
  have h1 : ∀ ξ : E, Continuous fun x => VV Y Ω (g x) ξ := by
    have hd := Wds_dense h.hΩ h.hcyc h.hL h.hB
    have key : ∀ ξ ∈ Submodule.span ℂ (Wds Y B Ω), Continuous fun x => VV Y Ω (g x) ξ := by
      intro ξ hξ
      induction hξ using Submodule.span_induction with
      | mem ξ hξ =>
        obtain ⟨k, a, d, b, ha, hd, -, hb, rfl⟩ := hξ
        have e : (fun x => VV Y Ω (g x) (WW Ω k a d b)) = fun x => WW Ω k a (fun i => th (g x) (d i)) b :=
          funext fun x => (VV_spec h (hu x)).1 k a d b ha hd hb
        rw [e]
        exact WW_cont k a _ fun i => (hg.mul continuous_const).mul (continuous_star.comp hg)
      | zero => simpa using continuous_const
      | add ξ η _ _ h1 h2 => simp only [map_add]; exact h1.add h2
      | smul c ξ _ h1 => simp only [map_smul]; exact h1.const_smul c
    intro ξ
    refine continuous_iff_continuousAt.mpr fun x0 => Metric.continuousAt_iff'.mpr fun ε hε => ?_
    have hξ : ξ ∈ closure (Submodule.span ℂ (Wds Y B Ω) : Set E) := by
      have : ξ ∈ (Submodule.span ℂ (Wds Y B Ω)).topologicalClosure := by rw [hd]; trivial
      exact this
    obtain ⟨η, hη, hξη⟩ := Metric.mem_closure_iff.mp hξ (ε / 3) (by positivity)
    filter_upwards [Metric.continuousAt_iff'.mp (key η hη).continuousAt (ε / 3) (by positivity)] with x hx
    have e1 : dist (VV Y Ω (g x) ξ) (VV Y Ω (g x) η) = dist ξ η := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, VV_norm h (hu x)]
    have e2 : dist (VV Y Ω (g x0) η) (VV Y Ω (g x0) ξ) = dist ξ η := by
      rw [dist_comm, dist_eq_norm, dist_eq_norm, ← map_sub, VV_norm h (hu x0)]
    calc _ ≤ _ := dist_triangle4 _ (VV Y Ω (g x) η) (VV Y Ω (g x0) η) _
      _ < ε := by rw [e1, e2]; linarith
  refine continuous_iff_continuousAt.mpr fun x0 => ?_
  have h2 : Filter.Tendsto (fun x => VV Y Ω (g x) (f x) - VV Y Ω (g x) (f x0)) (nhds x0) (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h3 : Filter.Tendsto (fun x => ‖f x - f x0‖) (nhds x0) (nhds 0) := by
      have := ((hf.sub continuous_const).norm (E := E)).tendsto (x := x0) (f := fun x => ‖f x - f x0‖)
      simpa using this
    refine h3.congr fun x => ?_
    rw [← map_sub, VV_norm h (hu x)]
  have h4 := h2.add ((h1 (f x0)).tendsto x0)
  simpa [ContinuousAt] using h4


private lemma un_compact (k : ℕ) : CompactSpace (Matrix.unitaryGroup (Fin k) ℂ) := by
  have h1 : IsCompact ((Set.pi Set.univ fun _ : Fin k => Set.pi Set.univ fun _ : Fin k =>
      Metric.closedBall (0 : ℂ) 1) : Set (Matrix (Fin k) (Fin k) ℂ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  have h2 : IsClosed ({U | star U * U = 1} ∩ {U | U * star U = 1} : Set (Matrix (Fin k) (Fin k) ℂ)) :=
    (isClosed_eq (continuous_star.mul continuous_id) continuous_const).inter
      (isClosed_eq (continuous_id.mul continuous_star) continuous_const)
  have h3 : ((Matrix.unitaryGroup (Fin k) ℂ : Submonoid _) : Set (Matrix (Fin k) (Fin k) ℂ)) =
      {U | star U * U = 1} ∩ {U | U * star U = 1} := by
    ext U; exact Unitary.mem_iff
  refine isCompact_iff_compactSpace.mp (h1.of_isClosed_subset (h3 ▸ h2) ?_)
  intro U hU i _ j _
  simpa using entry_norm_bound_of_unitary hU i j

/-- `K` lies in the weak closed convex hull of the conjugates of `G`. -/
private def Hull (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (S : StarSubalgebra ℂ (E →L[ℂ] E))
    (G K : E →L[ℂ] E) : Prop :=
  ∀ (ξ₁ η₁ ξ₂ η₂ : E) (z : ℂ) (c : ℝ), (∀ u, Un S u →
    ‖⟪ξ₁, (VV Y Ω u * G * VV Y Ω (star u)) η₁⟫_ℂ - ⟪ξ₂, (VV Y Ω u * G * VV Y Ω (star u)) η₂⟫_ℂ - z‖ ≤ c) →
    ‖⟪ξ₁, K η₁⟫_ℂ - ⟪ξ₂, K η₂⟫_ℂ - z‖ ≤ c

private lemma avgK (h : Ctx Y L B Ω) (S : StarSubalgebra ℂ (E →L[ℂ] E)) (hS : ∀ x ∈ S, x ∈ Y true)
    (k : ℕ) (ψ : S ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ) (G : E →L[ℂ] E) :
    ∃ K : E →L[ℂ] E, (∀ v, Un S v → VV Y Ω v * K = K * VV Y Ω v) ∧ ‖K‖ ≤ ‖G‖ ∧ Hull Y Ω S G K := by
  haveI := un_compact k
  haveI : SecondCountableTopology (Matrix (Fin k) (Fin k) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin k → Fin k → ℂ))
  letI : MeasurableSpace (Matrix.unitaryGroup (Fin k) ℂ) := borel _
  haveI : BorelSpace (Matrix.unitaryGroup (Fin k) ℂ) := ⟨rfl⟩
  let μ : MeasureTheory.Measure (Matrix.unitaryGroup (Fin k) ℂ) := MeasureTheory.Measure.haarMeasure ⊤
  have hμ1 : μ Set.univ = 1 := MeasureTheory.Measure.haarMeasure_self (K₀ := ⊤)
  haveI : MeasureTheory.IsProbabilityMeasure μ := ⟨hμ1⟩
  let ψl : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] (E →L[ℂ] E) :=
    { toFun := fun M => ((ψ.symm M : S) : E →L[ℂ] E)
      map_add' := fun a b => by simp
      map_smul' := fun a b => by simp }
  let g : Matrix.unitaryGroup (Fin k) ℂ → E →L[ℂ] E := fun u => ψl (u : Matrix (Fin k) (Fin k) ℂ)
  have hgc : Continuous g := (LinearMap.continuous_of_finiteDimensional ψl).comp continuous_subtype_val
  have hgm : ∀ u w, g (u * w) = g u * g w := fun u w => by simp [g, ψl]
  have hgu : ∀ u, Un S (g u) := by
    intro u
    have h1 : star (u : Matrix (Fin k) (Fin k) ℂ) * u = 1 := (Unitary.mem_iff.mp u.2).1
    have h2 : (u : Matrix (Fin k) (Fin k) ℂ) * star (u : Matrix (Fin k) (Fin k) ℂ) = 1 :=
      (Unitary.mem_iff.mp u.2).2
    refine ⟨(ψ.symm (u : Matrix (Fin k) (Fin k) ℂ)).2, ?_, ?_⟩
    · change star ((ψ.symm (u : Matrix (Fin k) (Fin k) ℂ) : S) : E →L[ℂ] E) *
        ((ψ.symm (u : Matrix (Fin k) (Fin k) ℂ) : S) : E →L[ℂ] E) = 1
      rw [← StarMemClass.coe_star, ← map_star, ← MulMemClass.coe_mul, ← map_mul, h1, map_one]; rfl
    · change ((ψ.symm (u : Matrix (Fin k) (Fin k) ℂ) : S) : E →L[ℂ] E) *
        star ((ψ.symm (u : Matrix (Fin k) (Fin k) ℂ) : S) : E →L[ℂ] E) = 1
      rw [← StarMemClass.coe_star, ← map_star, ← MulMemClass.coe_mul, ← map_mul, h2, map_one]; rfl
  have hgT : ∀ u, Un (Y true) (g u) := fun u => ⟨hS _ (hgu u).1, (hgu u).2⟩
  let f : E → Matrix.unitaryGroup (Fin k) ℂ → E :=
    fun η u => VV Y Ω (g u) (G (VV Y Ω (star (g u)) η))
  have hfc : ∀ η, Continuous (f η) := fun η =>
    VV_cont h hgc hgT (G.continuous.comp
      (VV_cont h (continuous_star.comp hgc) (fun u => (hgT u).star) continuous_const))
  have hfi : ∀ η, MeasureTheory.Integrable (f η) μ := fun η =>
    (hfc η).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfn : ∀ η u, ‖f η u‖ ≤ ‖G‖ * ‖η‖ := by
    intro η u
    change ‖VV Y Ω (g u) (G (VV Y Ω (star (g u)) η))‖ ≤ _
    rw [VV_norm h (hgT u)]
    refine (G.le_opNorm _).trans ?_
    rw [VV_norm h (hgT u).star]
  have hKn : ∀ η, ‖∫ u, f η u ∂μ‖ ≤ ‖G‖ * ‖η‖ := by
    intro η
    have h1 := MeasureTheory.norm_integral_le_of_norm_le_const (μ := μ) (f := f η)
      (Filter.Eventually.of_forall (hfn η))
    simpa using h1
  let Kl : E →ₗ[ℂ] E :=
    { toFun := fun η => ∫ u, f η u ∂μ
      map_add' := fun a b => by
        rw [← MeasureTheory.integral_add (hfi a) (hfi b)]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        simp only [f, map_add]
      map_smul' := fun c a => by
        rw [RingHom.id_apply, ← MeasureTheory.integral_smul]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        simp only [f, map_smul] }
  let K : E →L[ℂ] E := Kl.mkContinuous ‖G‖ hKn
  have hK : ∀ η, K η = ∫ u, f η u ∂μ := fun _ => rfl
  have hin : ∀ ξ η, ⟪ξ, K η⟫_ℂ = ∫ u, ⟪ξ, f η u⟫_ℂ ∂μ := fun ξ η => (integral_inner (hfi η) ξ).symm
  refine ⟨K, ?_, Kl.mkContinuous_norm_le (norm_nonneg _) hKn, ?_⟩
  · intro v hv
    have hvT : Un (Y true) v := ⟨hS _ hv.1, hv.2⟩
    have hvu : ψ ⟨v, hv.1⟩ ∈ Matrix.unitaryGroup (Fin k) ℂ := by
      rw [Unitary.mem_iff]
      constructor
      · rw [← map_star, ← map_mul, ← map_one ψ]; congr 1; exact Subtype.ext hv.2.1
      · rw [← map_star, ← map_mul, ← map_one ψ]; congr 1; exact Subtype.ext hv.2.2
    let v0 : Matrix.unitaryGroup (Fin k) ℂ := ⟨ψ ⟨v, hv.1⟩, hvu⟩
    have hgv : g v0 = v := by simp [g, ψl, v0]
    ext η
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hK, hK, ← ContinuousLinearMap.integral_comp_comm _ (hfi η),
      ← MeasureTheory.integral_mul_left_eq_self (fun u => f (VV Y Ω v η) u) v0]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    change VV Y Ω v (VV Y Ω (g u) (G (VV Y Ω (star (g u)) η))) =
      VV Y Ω (g (v0 * u)) (G (VV Y Ω (star (g (v0 * u))) (VV Y Ω v η)))
    have e : star (v * g u) * v = star (g u) := by rw [star_mul, mul_assoc, hv.2.1, mul_one]
    rw [hgm, hgv, ← mul_apply_eq_comp (VV Y Ω (star (v * g u))), VV_mul h (hvT.mul (hgT u)).star hvT, e,
      ← VV_mul h hvT (hgT u), mul_apply_eq_comp]
  · intro ξ₁ η₁ ξ₂ η₂ z c hc
    have i1 : ∀ ξ η, MeasureTheory.Integrable (fun u => ⟪ξ, f η u⟫_ℂ) μ := fun ξ η =>
      (Continuous.inner continuous_const (hfc η)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have e : ⟪ξ₁, K η₁⟫_ℂ - ⟪ξ₂, K η₂⟫_ℂ - z = ∫ u, (⟪ξ₁, f η₁ u⟫_ℂ - ⟪ξ₂, f η₂ u⟫_ℂ - z) ∂μ := by
      have a1 : ∫ u, (⟪ξ₁, f η₁ u⟫_ℂ - ⟪ξ₂, f η₂ u⟫_ℂ - z) ∂μ =
          ∫ u, (⟪ξ₁, f η₁ u⟫_ℂ - ⟪ξ₂, f η₂ u⟫_ℂ) ∂μ - ∫ _, z ∂μ :=
        MeasureTheory.integral_sub ((i1 ξ₁ η₁).sub (i1 ξ₂ η₂)) (MeasureTheory.integrable_const z)
      have a2 : ∫ u, (⟪ξ₁, f η₁ u⟫_ℂ - ⟪ξ₂, f η₂ u⟫_ℂ) ∂μ =
          ∫ u, ⟪ξ₁, f η₁ u⟫_ℂ ∂μ - ∫ u, ⟪ξ₂, f η₂ u⟫_ℂ ∂μ :=
        MeasureTheory.integral_sub (i1 ξ₁ η₁) (i1 ξ₂ η₂)
      rw [a1, a2, hin, hin]
      simp
    rw [e]
    have h1 := MeasureTheory.norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun u => ⟪ξ₁, f η₁ u⟫_ℂ - ⟪ξ₂, f η₂ u⟫_ℂ - z)
      (Filter.Eventually.of_forall fun u => hc (g u) (hgu u))
    simpa using h1

private lemma ulim (C : ℝ) (h : ℕ → E →L[ℂ] E) (hC : ∀ n, ‖h n‖ ≤ C) :
    ∃ K : E →L[ℂ] E, ∀ ξ η, Filter.Tendsto (fun n => ⟪ξ, h n η⟫_ℂ)
      (Filter.hyperfilter ℕ : Filter ℕ) (nhds ⟪ξ, K η⟫_ℂ) := by
  have h1 : ∀ v w : E, ∃ l : ℂ, Filter.Tendsto (fun n => ⟪h n v, w⟫_ℂ)
      (Filter.hyperfilter ℕ : Filter ℕ) (nhds l) := by
    intro v w
    have hc : IsCompact (Metric.closedBall (0 : ℂ) (C * ‖v‖ * ‖w‖)) := isCompact_closedBall _ _
    obtain ⟨l, -, hl⟩ := hc.ultrafilter_le_nhds ((Filter.hyperfilter ℕ).map fun n => ⟪h n v, w⟫_ℂ) (by
      rw [Filter.le_principal_iff]
      refine Filter.mem_map.mpr (Filter.univ_mem' fun n => ?_)
      change ⟪h n v, w⟫_ℂ ∈ Metric.closedBall (0 : ℂ) (C * ‖v‖ * ‖w‖)
      rw [mem_closedBall_zero_iff]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((h n).le_of_opNorm_le (hC n) v) (norm_nonneg _)))
    exact ⟨l, hl⟩
  choose b hb using h1
  have uq : ∀ {v w : E} {l : ℂ}, Filter.Tendsto (fun n => ⟪h n v, w⟫_ℂ)
      (Filter.hyperfilter ℕ : Filter ℕ) (nhds l) → b v w = l := fun ht => tendsto_nhds_unique (hb _ _) ht
  let bl : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ := LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) b
    (fun v v' w => uq (by simpa only [map_add, inner_add_left] using (hb v w).add (hb v' w)))
    (fun c v w => uq (by simpa only [map_smul, inner_smul_left, smul_eq_mul] using (hb v w).const_mul _))
    (fun v w w' => uq (by simpa only [inner_add_right] using (hb v w).add (hb v w')))
    (fun c v w => uq (by simpa only [inner_smul_right, smul_eq_mul, RingHom.id_apply] using (hb v w).const_mul _))
  have hbn : ∀ v w, ‖bl v w‖ ≤ C * ‖v‖ * ‖w‖ := by
    intro v w
    refine le_of_tendsto (hb v w).norm (Filter.Eventually.of_forall fun n => ?_)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((h n).le_of_opNorm_le (hC n) v) (norm_nonneg _))
  let K := InnerProductSpace.continuousLinearMapOfBilin (𝕜 := ℂ) (bl.mkContinuous₂ C hbn)
  have hK : ∀ v w, ⟪K v, w⟫_ℂ = b v w := by
    intro v w
    rw [InnerProductSpace.continuousLinearMapOfBilin_apply]; rfl
  refine ⟨K, fun ξ η => ?_⟩
  have h2 := (Complex.continuous_conj.tendsto _).comp (hb η ξ)
  rw [← hK] at h2
  simpa only [Function.comp_def, inner_conj_symm] using h2

/-- The symmetrized operator. -/
private lemma symK (h : Ctx Y L B Ω) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (hF : Monotone F)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) (hFB : ∀ x, x ∈ B ↔ ∃ j, x ∈ F j)
    (G : E →L[ℂ] E) :
    ∃ K : E →L[ℂ] E, (∀ v, Un B v → VV Y Ω v * K = K * VV Y Ω v) ∧ Hull Y Ω B G K := by
  have h1 : ∀ j, ∃ K : E →L[ℂ] E, (∀ v, Un (F j) v → VV Y Ω v * K = K * VV Y Ω v) ∧ ‖K‖ ≤ ‖G‖ ∧
      Hull Y Ω (F j) G K := by
    intro j
    obtain ⟨k, -, ⟨ψ⟩⟩ := hFm j
    exact avgK h (F j) (fun x hx => h.Ble ((hFB x).mpr ⟨j, hx⟩)) k ψ G
  choose Kj hK1 hK2 hK3 using h1
  obtain ⟨K, hK⟩ := ulim ‖G‖ Kj hK2
  refine ⟨K, fun v hv => ?_, fun ξ₁ η₁ ξ₂ η₂ z c hc => ?_⟩
  · obtain ⟨j, hj⟩ := (hFB v).mp hv.1
    ext η
    refine ext_inner_left ℂ fun ξ => ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, adjR]
    refine tendsto_nhds_unique (hK _ _) ((hK _ _).congr' ?_)
    have h2 : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), j ≤ n :=
      Nat.hyperfilter_le_atTop (Filter.eventually_ge_atTop j)
    filter_upwards [h2] with n hn
    rw [← adjR, ← mul_apply_eq_comp, ← mul_apply_eq_comp, hK1 n v ⟨hF hn hj, hv.2⟩]
  · refine le_of_tendsto (((hK ξ₁ η₁).sub (hK ξ₂ η₂)).sub_const z).norm
      (Filter.Eventually.of_forall fun n => hK3 n _ _ _ _ _ _ fun u hu => hc u ⟨(hFB u).mpr ⟨n, hu.1⟩, hu.2⟩)

/-- Properties of `K` that pass to the hull. -/
private lemma hull_comm (h : Ctx Y L B Ω) {G K : E →L[ℂ] E} (hG : ∀ x ∈ Y true, G * x = x * G)
    (hK : Hull Y Ω B G K) : ∀ x ∈ Y true, K * x = x * K := by
  intro x hx
  ext η
  refine ext_inner_left ℂ fun ξ => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, adjR x, ← sub_eq_zero, ← norm_le_zero_iff]
  have h1 := hK ξ (x η) ((star x) ξ) η 0 0 ?_
  · rwa [sub_zero] at h1
  · intro u hu
    have hu' := h.UnB hu
    have e : VV Y Ω u * G * VV Y Ω (star u) * x = x * (VV Y Ω u * G * VV Y Ω (star u)) := by
      have e1 : th u (th (star u) x) = x := by
        have := th_star (x := x) hu'.star; rwa [star_star] at this
      rw [mul_assoc, VV_D h hu'.star hx, mul_assoc, ← mul_assoc G, hG _ (th_mem hu'.star hx), mul_assoc,
        ← mul_assoc, VV_D h hu' (th_mem hu'.star hx), e1]
      simp only [mul_assoc]
    rw [← adjR, ← mul_apply_eq_comp _ x, ← mul_apply_eq_comp x, e, sub_self, sub_zero, norm_zero]

private lemma VV_L (h : Ctx Y L B Ω) {u x : E →L[ℂ] E} (hu : Un (Y true) u) (hx : x ∈ L) :
    VV Y Ω (star u) * x * VV Y Ω u ∈ L := by
  have i1 := VV_inv h hu
  have i2 := VV_inv h hu.star
  rw [star_star] at i2
  rw [← SetLike.mem_coe, ← h.hL]
  intro c hc
  have hc' : VV Y Ω u * c * VV Y Ω (star u) ∈
      Set.centralizer ((Y true : Set (E →L[ℂ] E)) ∪ Y false) := by
    rintro y (hy | hy)
    · have e1 : th u (th (star u) y) = y := by
        have := th_star (x := y) hu.star; rwa [star_star] at this
      have e2 := VV_D h hu (th_mem hu.star hy)
      rw [e1] at e2
      have e3 := hc _ (Or.inl (th_mem hu.star hy))
      have e4 := VV_D h hu.star hy
      calc y * (VV Y Ω u * c * VV Y Ω (star u)) = (y * VV Y Ω u) * c * VV Y Ω (star u) := by
            simp only [mul_assoc]
        _ = VV Y Ω u * (th (star u) y * c) * VV Y Ω (star u) := by rw [← e2]; simp only [mul_assoc]
        _ = VV Y Ω u * c * (th (star u) y * VV Y Ω (star u)) := by rw [e3]; simp only [mul_assoc]
        _ = _ := by rw [← e4]; simp only [mul_assoc]
    · have e2 := VV_A h hu hy
      have e3 := hc _ (Or.inr hy)
      have e4 := VV_A h hu.star hy
      calc y * (VV Y Ω u * c * VV Y Ω (star u)) = (y * VV Y Ω u) * c * VV Y Ω (star u) := by
            simp only [mul_assoc]
        _ = VV Y Ω u * (y * c) * VV Y Ω (star u) := by rw [← e2]; simp only [mul_assoc]
        _ = VV Y Ω u * c * (y * VV Y Ω (star u)) := by rw [e3]; simp only [mul_assoc]
        _ = _ := by rw [← e4]; simp only [mul_assoc]
  have h1 : x ∈ Set.centralizer (Set.centralizer ((Y true : Set (E →L[ℂ] E)) ∪ Y false)) := by
    rw [h.hL]; exact hx
  have h2 := h1 _ hc'
  calc c * (VV Y Ω (star u) * x * VV Y Ω u)
      = (VV Y Ω (star u) * VV Y Ω u) * c * (VV Y Ω (star u) * x * VV Y Ω u) := by rw [i2, one_mul]
    _ = VV Y Ω (star u) * ((VV Y Ω u * c * VV Y Ω (star u)) * x) * VV Y Ω u := by simp only [mul_assoc]
    _ = VV Y Ω (star u) * x * VV Y Ω u * c * (VV Y Ω (star u) * VV Y Ω u) := by
        rw [h2]; simp only [mul_assoc]
    _ = _ := by rw [i2, mul_one]

private lemma VV_opnorm (h : Ctx Y L B Ω) {u : E →L[ℂ] E} (hu : Un (Y true) u) : ‖VV Y Ω u‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => by rw [VV_norm h hu, one_mul]

private lemma un_opnorm {D : StarSubalgebra ℂ (E →L[ℂ] E)} {u : E →L[ℂ] E} (hu : Un D u) : ‖u‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => ?_
  have h1 : ⟪u ξ, u ξ⟫_ℂ = ⟪ξ, ξ⟫_ℂ := by
    rw [adjL, ← mul_apply_eq_comp, hu.2.1, one_apply_eq_self]
  rw [insq, insq] at h1
  have h2 : ‖u ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by exact_mod_cast h1
  rw [one_mul]
  exact le_of_eq ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2)

private lemma sand_norm {p q x : E →L[ℂ] E} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) : ‖p * x * q‖ ≤ ‖x‖ := by
  calc ‖p * x * q‖ ≤ ‖p * x‖ * ‖q‖ := norm_mul_le _ _
    _ ≤ ‖p * x‖ * 1 := mul_le_mul_of_nonneg_left hq (norm_nonneg _)
    _ ≤ ‖p‖ * ‖x‖ := by rw [mul_one]; exact norm_mul_le _ _
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg _)
    _ = ‖x‖ := one_mul _

private lemma hull_corner (h : Ctx Y L B Ω) {G K e : E →L[ℂ] E} {ε : ℝ} (hε : 0 ≤ ε)
    (hG : ∀ x ∈ Y true, G * x = x * G) (he : e ∈ Y true)
    (hcor : ∀ x ∈ L, e * x = x → x * e = x → ‖G * x - x * G‖ ≤ ε * ‖x‖)
    (hK : Hull Y Ω B G K) : ∀ x ∈ L, e * x = x → x * e = x → ‖K * x - x * K‖ ≤ ε * ‖x‖ := by
  intro x hx hex hxe
  have key : ∀ u, Un B u → ‖VV Y Ω u * G * VV Y Ω (star u) * x - x * (VV Y Ω u * G * VV Y Ω (star u))‖ ≤
      ε * ‖x‖ := by
    intro u hu
    have hu' := h.UnB hu
    have i1 := VV_inv h hu'
    have i2 := VV_inv h hu'.star
    rw [star_star] at i2
    set V := VV Y Ω u with hV
    set W := VV Y Ω (star u) with hW
    set x' := W * x * V with hx'
    have hx'L : x' ∈ L := VV_L h hu' hx
    set y := u * x' * star u with hy
    have hyL : y ∈ L := mul_mem (mul_mem (h.le _ hu'.1) hx'L) (star_mem (h.le _ hu'.1))
    have a1 : W * e = th (star u) e * W := VV_D h hu'.star he
    have a2 : V * (th (star u) e) = e * V := by
      have := VV_D h hu' (th_mem hu'.star he)
      have e1 : th u (th (star u) e) = e := by
        have := th_star (x := e) hu'.star; rwa [star_star] at this
      rwa [e1] at this
    have t1 : e * u = u * th (star u) e := by
      rw [th, star_star]
      calc e * u = (u * star u) * e * u := by rw [hu.2.2, one_mul]
        _ = _ := by simp only [mul_assoc]
    have t2 : star u * e = th (star u) e * star u := by
      rw [th, star_star]
      calc star u * e = star u * e * (u * star u) := by rw [hu.2.2, mul_one]
        _ = _ := by simp only [mul_assoc]
    have b1 : th (star u) e * x' = x' := by
      rw [hx', ← mul_assoc, ← mul_assoc, ← a1, mul_assoc W, hex]
    have b2 : x' * th (star u) e = x' := by
      rw [hx', mul_assoc, a2, ← mul_assoc, mul_assoc W, hxe]
    have c1 : e * y = y := by
      rw [hy, ← mul_assoc, ← mul_assoc, t1, mul_assoc u, b1]
    have c2 : y * e = y := by
      rw [hy, mul_assoc, t2, ← mul_assoc, mul_assoc u, b2]
    have d1 := hcor y hyL c1 c2
    have hu1 := un_opnorm hu
    have hu2 := un_opnorm hu.star
    have hV1 := VV_opnorm h hu'
    have hW1 := VV_opnorm h hu'.star
    have d2 : ‖y‖ ≤ ‖x‖ := (sand_norm hu1 hu2).trans (sand_norm hW1 hV1)
    have d3 : G * x' - x' * G = star u * (G * y - y * G) * u := by
      have g1 := hG u hu'.1
      have g2 := hG (star u) (star_mem hu'.1)
      have s1 : star u * y * u = x' := by
        calc star u * (u * x' * star u) * u = (star u * u) * x' * (star u * u) := by simp only [mul_assoc]
          _ = x' := by rw [hu.2.1, one_mul, mul_one]
      calc G * x' - x' * G = G * (star u * y * u) - (star u * y * u) * G := by rw [s1]
        _ = (G * star u) * y * u - star u * y * (u * G) := by simp only [mul_assoc]
        _ = _ := by rw [g2, ← g1]; simp only [mul_assoc, mul_sub, sub_mul]
    have d4 : V * G * W * x - x * (V * G * W) = V * (G * x' - x' * G) * W := by
      have s1 : V * x' = x * V := by
        rw [hx', ← mul_assoc, ← mul_assoc, i1, one_mul]
      have s2 : x' * W = W * x := by
        rw [hx', mul_assoc, i1, mul_one]
      calc _ = V * G * (W * x) - (x * V) * G * W := by simp only [mul_assoc]
        _ = _ := by rw [← s1, ← s2]; simp only [mul_assoc, mul_sub, sub_mul]
    rw [d4, d3]
    calc _ ≤ ‖star u * (G * y - y * G) * u‖ := sand_norm hV1 hW1
      _ ≤ ‖G * y - y * G‖ := sand_norm hu2 hu1
      _ ≤ ε * ‖y‖ := d1
      _ ≤ _ := mul_le_mul_of_nonneg_left d2 hε
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => ?_
  have h2 : ∀ ξ, ‖⟪ξ, (K * x - x * K) η⟫_ℂ‖ ≤ ‖ξ‖ * (ε * ‖x‖ * ‖η‖) := by
    intro ξ
    have h3 := hK ξ (x η) ((star x) ξ) η 0 (‖ξ‖ * (ε * ‖x‖ * ‖η‖)) ?_
    · rw [sub_zero, ← adjR, ← inner_sub_right] at h3
      exact h3
    · intro u hu
      rw [sub_zero, ← adjR, ← inner_sub_right]
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact ContinuousLinearMap.le_of_opNorm_le _ (key u hu) η
  have h4 := h2 ((K * x - x * K) η)
  rw [insq, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h4
  by_cases h0 : ‖(K * x - x * K) η‖ = 0
  · rw [h0]; positivity
  · have h5 : 0 < ‖(K * x - x * K) η‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    rw [pow_two] at h4
    exact le_of_mul_le_mul_left h4 h5

private lemma hull_entry (h : Ctx Y L B Ω) {G K s : E →L[ℂ] E} (hs : s ∈ Y false)
    (hK : Hull Y Ω B G K) : ∀ a ∈ Y false, ∀ b ∈ Y false,
    ⟪(K * s - s * K) (a Ω), b Ω⟫_ℂ = ⟪(G * s - s * G) (a Ω), b Ω⟫_ℂ := by
  intro a ha b hb
  have h1 := hK (b Ω) (s (a Ω)) ((star s) (b Ω)) (a Ω) ⟪b Ω, (G * s - s * G) (a Ω)⟫_ℂ 0 ?_
  · rw [← adjR, ← inner_sub_right] at h1
    have h2 := sub_eq_zero.mp (norm_le_zero_iff.mp h1)
    rw [← inner_conj_symm, ← inner_conj_symm (𝕜 := ℂ) ((G * s - s * G) (a Ω)), ← h2]; rfl
  · intro u hu
    have hu' := h.UnB hu
    have e1 : VV Y Ω (star u) (s (a Ω)) = s (a Ω) := VV_b h hu'.star (mul_mem hs ha)
    have e2 : VV Y Ω (star u) (a Ω) = a Ω := VV_b h hu'.star ha
    have e3 : VV Y Ω (star u) (b Ω) = b Ω := VV_b h hu'.star hb
    have e4 : VV Y Ω (star u) ((star s) (b Ω)) = (star s) (b Ω) :=
      VV_b h hu'.star (mul_mem (star_mem hs) hb)
    have e5 : ⟪b Ω, (VV Y Ω u * G * VV Y Ω (star u)) (s (a Ω))⟫_ℂ = ⟪b Ω, G (s (a Ω))⟫_ℂ := by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, adjR, VV_star h hu', e1, e3]
    have e6 : ⟪(star s) (b Ω), (VV Y Ω u * G * VV Y Ω (star u)) (a Ω)⟫_ℂ = ⟪b Ω, s (G (a Ω))⟫_ℂ := by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, adjR, VV_star h hu', e2, e4, ← adjR]
    rw [e5, e6, ← inner_sub_right]
    have e7 : (G * s - s * G) (a Ω) = G (s (a Ω)) - s (G (a Ω)) := rfl
    rw [e7, sub_self, norm_zero]


/-- A projection of trace one half style decomposition: `r` orthogonal projections of equal trace in the
relative commutant of `F j`, with `r` as large as we want. -/
private lemma rel_proj (h : Ctx Y L B Ω) {S T : StarSubalgebra ℂ (E →L[ℂ] E)} (hST : S ≤ T)
    (hT : ∀ x ∈ T, x ∈ Y true) {k m : ℕ} (hk : 0 < k) (ψ : S ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)
    (χ : T ≃⋆ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ) :
    ∃ (r : ℕ) (q : Fin r → E →L[ℂ] E), (m : ℝ) = r * k ∧ (∀ i, q i ∈ T) ∧ (∀ i, star (q i) = q i) ∧
      (∀ i j, q i * q j = if i = j then q i else 0) ∧ ∑ i, q i = 1 ∧
      (∀ i, ∀ x ∈ S, x * q i = q i * x) ∧
      ∀ i, ∀ x ∈ S, ⟪Ω, (x * q i) Ω⟫_ℂ = ⟪Ω, x Ω⟫_ℂ * (1 / (r : ℂ)) := by
  haveI : NeZero k := ⟨hk.ne'⟩
  -- matrix units of `S`
  let e : Fin k → Fin k → E →L[ℂ] E := fun a b => ((ψ.symm (Matrix.single a b 1) : S) : E →L[ℂ] E)
  have heS : ∀ a b, e a b ∈ S := fun a b => (ψ.symm (Matrix.single a b 1)).2
  have hes : ∀ a b, star (e a b) = e b a := by
    intro a b
    change star ((ψ.symm (Matrix.single a b 1) : S) : E →L[ℂ] E) = _
    rw [← StarMemClass.coe_star, ← map_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single,
      star_one]
  have hem : ∀ a b c d, e a b * e c d = if b = c then e a d else 0 := by
    intro a b c d
    change ((ψ.symm (Matrix.single a b 1) : S) : E →L[ℂ] E) * ((ψ.symm (Matrix.single c d 1) : S) : E →L[ℂ] E) = _
    rw [← MulMemClass.coe_mul, ← map_mul]
    by_cases hbc : b = c
    · subst hbc; rw [if_pos rfl, Matrix.single_mul_single_same, one_mul]
    · rw [if_neg hbc, Matrix.single_mul_single_of_ne _ _ _ _ hbc, map_zero]; rfl
  have he1 : ∑ a, e a a = 1 := by
    have h1 : ∑ a : Fin k, Matrix.single a a (1 : ℂ) = 1 := Matrix.sum_single_one
    have h2 : ((ψ.symm (∑ a : Fin k, Matrix.single a a (1 : ℂ)) : S) : E →L[ℂ] E) = 1 := by
      rw [h1, map_one]; rfl
    rw [map_sum, AddSubmonoidClass.coe_finset_sum] at h2
    exact h2
  have hexp : ∀ x ∈ S, ∃ c : Fin k → Fin k → ℂ, x = ∑ a, ∑ b, c a b • e a b := by
    intro x hx
    refine ⟨fun a b => ψ ⟨x, hx⟩ a b, ?_⟩
    have h1 : ψ ⟨x, hx⟩ = ∑ a, ∑ b, (ψ ⟨x, hx⟩ a b) • Matrix.single a b (1 : ℂ) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single (ψ ⟨x, hx⟩)]
      simp
    have h2 := congrArg (fun M => ((ψ.symm M : S) : E →L[ℂ] E)) h1
    simp only [StarAlgEquiv.symm_apply_apply, map_sum, AddSubmonoidClass.coe_finset_sum, map_smul] at h2
    exact h2
  let o : Fin k := ⟨0, hk⟩
  -- the minimal projections of `T` below `e o o`
  let P : Matrix (Fin m) (Fin m) ℂ := χ ⟨e o o, hST (heS o o)⟩
  have hPs : star P = P := by
    change star (χ _) = χ _
    rw [← map_star]; congr 1; exact Subtype.ext (hes o o)
  have hPP : P * P = P := by
    change χ _ * χ _ = χ _
    rw [← map_mul]; congr 1; refine Subtype.ext ?_
    change e o o * e o o = e o o
    rw [hem, if_pos rfl]
  have hPH : P.IsHermitian := hPs
  let lam := Matrix.IsHermitian.eigenvalues hPH
  obtain ⟨U, hU1, hU2, hdiag⟩ : ∃ U : Matrix (Fin m) (Fin m) ℂ, star U * U = 1 ∧ U * star U = 1 ∧
      star U * P * U = Matrix.diagonal fun i => (lam i : ℂ) := by
    refine ⟨(Matrix.IsHermitian.eigenvectorUnitary hPH : Matrix (Fin m) (Fin m) ℂ),
      (Unitary.mem_iff.mp (Matrix.IsHermitian.eigenvectorUnitary hPH).2).1,
      (Unitary.mem_iff.mp (Matrix.IsHermitian.eigenvectorUnitary hPH).2).2, ?_⟩
    have h1 := Matrix.IsHermitian.conjStarAlgAut_star_eigenvectorUnitary hPH
    rw [Unitary.conjStarAlgAut_star_apply] at h1
    exact h1
  have hlam : ∀ i, (lam i : ℂ) * lam i = lam i := by
    intro i
    have h1 : (star U * P * U) * (star U * P * U) =
        star U * P * U := by
      calc _ = star U * P * (U * star U) * P * U := by
            simp only [Matrix.mul_assoc]
        _ = star U * (P * P) * U := by
            rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hPP]
    rw [hdiag, Matrix.diagonal_mul_diagonal] at h1
    have h2 := congrFun (congrFun h1 i) i
    simpa using h2
  let D : Fin m → Matrix (Fin m) (Fin m) ℂ :=
    fun i => U * Matrix.single i i 1 * star U
  let p : Fin m → E →L[ℂ] E := fun i => ((χ.symm (D i) : T) : E →L[ℂ] E)
  have hpT : ∀ i, p i ∈ T := fun i => (χ.symm (D i)).2
  have hDs : ∀ i, star (D i) = D i := by
    intro i
    simp only [D, star_mul, star_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, star_one,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hps : ∀ i, star (p i) = p i := by
    intro i
    change star ((χ.symm (D i) : T) : E →L[ℂ] E) = _
    rw [← StarMemClass.coe_star, ← map_star, hDs]
  have hDD : ∀ i j, D i * D j = if i = j then D i else 0 := by
    intro i j
    have h1 : D i * D j = U * (Matrix.single i i 1 *
        (star U * U) * Matrix.single j j 1) * star U := by
      simp only [D, Matrix.mul_assoc]
    rw [h1, hU1, Matrix.mul_one]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, Matrix.single_mul_single_same, one_mul]
    · rw [if_neg hij, Matrix.single_mul_single_of_ne _ _ _ _ hij, Matrix.mul_zero, Matrix.zero_mul]
  have hpp : ∀ i j, p i * p j = if i = j then p i else 0 := by
    intro i j
    change ((χ.symm (D i) : T) : E →L[ℂ] E) * ((χ.symm (D j) : T) : E →L[ℂ] E) = _
    rw [← MulMemClass.coe_mul, ← map_mul, hDD]
    split_ifs
    · rfl
    · rw [map_zero]; rfl
  have hPD : ∀ i, P * D i = (lam i : ℂ) • D i := by
    intro i
    have h1 : P * U = U * Matrix.diagonal fun i => (lam i : ℂ) := by
      rw [← hdiag, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
    calc P * D i = (P * U) * Matrix.single i i 1 * star U := by
          simp only [D, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (lam i : ℂ)) * Matrix.single i i 1) * star U := by
          rw [h1]; simp only [Matrix.mul_assoc]
      _ = _ := by
          have h2 : Matrix.diagonal (fun i => (lam i : ℂ)) * Matrix.single i i 1 =
              (lam i : ℂ) • Matrix.single i i (1 : ℂ) := by
            ext a b
            rw [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.single_apply]
            by_cases h3 : i = a ∧ i = b
            · rw [if_pos h3, h3.1]; rfl
            · rw [if_neg h3]; simp
          rw [h2, Matrix.mul_smul, Matrix.smul_mul]
  have hep : ∀ i, e o o * p i = (lam i : ℂ) • p i := by
    intro i
    have h1 := congrArg (fun M => ((χ.symm M : T) : E →L[ℂ] E)) (hPD i)
    simp only [map_mul, map_smul, P, StarAlgEquiv.symm_apply_apply] at h1
    exact h1
  have hpe : ∀ i, p i * e o o = (lam i : ℂ) • p i := by
    intro i
    have h1 := congrArg star (hep i)
    rw [star_mul, hps, hes, star_smul, hps] at h1
    simpa using h1
  have hsum : ∑ i, p i = 1 := by
    have h1 : ∑ i, D i = 1 := by
      simp only [D]
      rw [← Finset.sum_mul, ← Finset.mul_sum, Matrix.sum_single_one, Matrix.mul_one, hU2]
    have h2 : ((χ.symm (∑ i, D i) : T) : E →L[ℂ] E) = 1 := by rw [h1, map_one]; rfl
    rw [map_sum, AddSubmonoidClass.coe_finset_sum] at h2
    exact h2
  -- equal traces
  have htr1 : ∀ i j, ⟪Ω, p i Ω⟫_ℂ = ⟪Ω, p j Ω⟫_ℂ := by
    intro i j
    let w : Fin m → Fin m → E →L[ℂ] E := fun i j => ((χ.symm (U *
      Matrix.single i j 1 * star U) : T) : E →L[ℂ] E)
    have hw : ∀ i j, w i j * w j i = p i := by
      intro i j
      change ((χ.symm _ : T) : E →L[ℂ] E) * ((χ.symm _ : T) : E →L[ℂ] E) = ((χ.symm (D i) : T) : E →L[ℂ] E)
      rw [← MulMemClass.coe_mul, ← map_mul]
      congr 2
      calc _ = U * (Matrix.single i j 1 *
          (star U * U) * Matrix.single j i 1) * star U := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU1, Matrix.mul_one, Matrix.single_mul_single_same, one_mul]
    rw [← hw i j, h.tr (hT _ (χ.symm _).2) (hT _ (χ.symm _).2), hw j i]
  have htrp : ∀ i, (m : ℂ) * ⟪Ω, p i Ω⟫_ℂ = 1 := by
    intro i
    have h1 : ⟪Ω, (∑ j, p j) Ω⟫_ℂ = 1 := by
      rw [hsum, one_apply_eq_self, insq, h.hΩ]; norm_num
    rw [ContinuousLinearMap.sum_apply, inner_sum, Finset.sum_congr rfl fun j _ => htr1 j i] at h1
    simpa using h1
  have hm : (m : ℂ) ≠ 0 := by
    intro h0
    have hm0 : m = 0 := by exact_mod_cast h0
    subst hm0
    have h1 : (1 : E →L[ℂ] E) = 0 := by rw [← hsum]; simp
    have h2 := congrArg (fun T : E →L[ℂ] E => T Ω) h1
    simp only [one_apply_eq_self, ContinuousLinearMap.zero_apply] at h2
    have := h.hΩ; rw [h2, norm_zero] at this; exact zero_ne_one this
  -- the projections with eigenvalue one
  let I := {i : Fin m // (lam i : ℂ) = 1}
  classical
  have hlam' : ∀ i, (lam i : ℂ) = 1 ∨ (lam i : ℂ) = 0 := by
    intro i
    by_cases h0 : (lam i : ℂ) = 0
    · exact Or.inr h0
    · exact Or.inl (mul_right_cancel₀ h0 (by rw [hlam i, one_mul]))
  have hsumI : ∑ i : I, p i.1 = e o o := by
    have h1 : e o o = ∑ i, (lam i : ℂ) • p i := by
      rw [← Finset.sum_congr rfl fun i _ => hep i, ← Finset.mul_sum, hsum, mul_one]
    rw [h1]
    have h2 : ∀ i, (lam i : ℂ) • p i = if (lam i : ℂ) = 1 then p i else 0 := by
      intro i
      rcases hlam' i with h3 | h3
      · rw [if_pos h3, h3, one_smul]
      · rw [if_neg (by rw [h3]; exact zero_ne_one), h3, zero_smul]
    rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter fun i => (lam i : ℂ) = 1) (by simp) p).symm
  let q : I → E →L[ℂ] E := fun i => ∑ a, e a o * p i.1 * e o a
  have hpI : ∀ i : I, e o o * p i.1 = p i.1 := fun i => by rw [hep, i.2, one_smul]
  have hpI' : ∀ i : I, p i.1 * e o o = p i.1 := fun i => by rw [hpe, i.2, one_smul]
  have hq1 : ∑ i, q i = 1 := by
    simp only [q]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← Finset.mul_sum, hsumI, hem, if_true]
    exact he1
  have heq : ∀ a b (i : I), e a b * q i = e a o * p i.1 * e o b := by
    intro a b i
    simp only [q]
    rw [Finset.mul_sum, Finset.sum_eq_single b]
    · rw [← mul_assoc, ← mul_assoc, hem, if_pos rfl]
    · intro c _ hc
      rw [← mul_assoc, ← mul_assoc, hem, if_neg (Ne.symm hc), zero_mul, zero_mul]
    · simp
  have hqe : ∀ a b (i : I), q i * e a b = e a o * p i.1 * e o b := by
    intro a b i
    simp only [q]
    rw [Finset.sum_mul, Finset.sum_eq_single a]
    · rw [mul_assoc, hem, if_pos rfl]
    · intro c _ hc
      rw [mul_assoc, hem, if_neg hc, mul_zero]
    · simp
  have hqT : ∀ i, q i ∈ T := fun i => sum_mem fun a _ =>
    mul_mem (mul_mem (hST (heS a o)) (hpT _)) (hST (heS o a))
  have hqq : ∀ i j, q i * q j = if i = j then q i else 0 := by
    intro i j
    have h1 : q i * q j = ∑ a, e a o * (p i.1 * p j.1) * e o a := by
      conv_lhs => simp only [q]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_assoc (e a o * p i.1)]
      have h2 := heq o a j
      simp only [q] at h2
      rw [h2, hpI]
      simp only [mul_assoc]
    rw [h1]
    by_cases hij : i = j
    · subst hij; simp only [hpp, if_true]; rfl
    · have h3 : i.1 ≠ j.1 := fun h' => hij (Subtype.ext h')
      simp [hpp, if_neg h3, if_neg hij]
  have hqtr : ∀ i, ∀ a b, ⟪Ω, (e a b * q i) Ω⟫_ℂ = if a = b then ⟪Ω, p i.1 Ω⟫_ℂ else 0 := by
    intro i a b
    rw [heq, h.tr (hT _ (mul_mem (hST (heS a o)) (hpT _))) (hT _ (hST (heS o b))), ← mul_assoc, hem]
    by_cases hab : a = b
    · subst hab; rw [if_pos rfl, if_pos rfl, hpI]
    · rw [if_neg (Ne.symm hab), if_neg hab, zero_mul]; simp
  have heo : ∀ a b, ⟪Ω, e a b Ω⟫_ℂ = if a = b then ⟪Ω, e o o Ω⟫_ℂ else 0 := by
    intro a b
    have h1 : e a b = e a o * e o b := by rw [hem, if_pos rfl]
    rw [h1, h.tr (hT _ (hST (heS a o))) (hT _ (hST (heS o b))), hem]
    by_cases hab : a = b
    · subst hab; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg (Ne.symm hab), if_neg hab]; simp
  have hko : (k : ℂ) * ⟪Ω, e o o Ω⟫_ℂ = 1 := by
    have h1 : ⟪Ω, (∑ a, e a a) Ω⟫_ℂ = 1 := by
      rw [he1, one_apply_eq_self, insq, h.hΩ]; norm_num
    rw [ContinuousLinearMap.sum_apply, inner_sum] at h1
    rw [Finset.sum_congr rfl fun a _ => (heo a a).trans (if_pos rfl)] at h1
    simpa using h1
  have hro : ∀ i : I, ⟪Ω, e o o Ω⟫_ℂ = (Fintype.card I : ℂ) * ⟪Ω, p i.1 Ω⟫_ℂ := by
    intro i
    rw [← hsumI, ContinuousLinearMap.sum_apply, inner_sum,
      Finset.sum_congr rfl fun (j : I) _ => htr1 j.1 i.1]
    simp
  have hne : Nonempty I := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    have h1 : e o o = 0 := by rw [← hsumI]; simp
    rw [h1] at hko; simp at hko
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hmr : (m : ℂ) = Fintype.card I * k := by
    obtain ⟨i⟩ := hne
    have h1 := htrp i.1
    have h2 := hko
    rw [hro i] at h2
    have h3 : ⟪Ω, p i.1 Ω⟫_ℂ ≠ 0 := by intro h0; rw [h0, mul_zero] at h1; exact zero_ne_one h1
    apply mul_right_cancel₀ h3
    rw [h1]; linear_combination -h2
  let ev := Fintype.equivFin I
  have hr0 : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨Fintype.card I, fun i => q (ev.symm i), by exact_mod_cast hmr, fun i => hqT _, fun i => ?_,
    fun i j => ?_, ?_, fun i x hx => ?_, fun i x hx => ?_⟩
  · simp only [q, star_sum, star_mul, hes, hps, mul_assoc]
  · rw [hqq]; simp only [EmbeddingLike.apply_eq_iff_eq]
  · rw [← hq1]; exact Equiv.sum_comp ev.symm q
  · obtain ⟨c, hc⟩ := hexp x hx
    rw [hc]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, heq, hqe]
  · obtain ⟨c, hc⟩ := hexp x hx
    have h1 : ⟪Ω, p (ev.symm i).1 Ω⟫_ℂ = ⟪Ω, e o o Ω⟫_ℂ * (1 / (Fintype.card I : ℂ)) := by
      rw [hro (ev.symm i)]; field_simp
    rw [hc]
    simp only [Finset.sum_mul, smul_mul_assoc, ContinuousLinearMap.sum_apply, inner_sum,
      ContinuousLinearMap.smul_apply, inner_smul_right, hqtr]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [heo a b, h1]
    split_ifs <;> ring

private lemma sum_mod (N : ℕ) (f : ℕ → ℂ) (hf : ∀ i, f (i + N) = f i) (q : ℕ) :
    ∑ i ∈ Finset.range (N * q), f i = q * ∑ i ∈ Finset.range N, f i := by
  have hf' : ∀ q i, f (N * q + i) = f i := by
    intro q
    induction q with
    | zero => intro i; simp
    | succ q ih => intro i; rw [show N * (q + 1) + i = (N * q + i) + N by ring, hf, ih]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [mul_add, mul_one, Finset.sum_range_add, ih, Finset.sum_congr rfl fun i _ => hf' q i]
    push_cast; ring

/-- Averages over long periodic sequences. -/
private lemma avg_period {N : ℕ} (hN : 0 < N) (f : Fin N → ℂ) {C : ℝ} (hC : ∀ n, ‖f n‖ ≤ C) {r : ℕ}
    (hr : 0 < r) : ‖(∑ i : Fin r, f ⟨i.val % N, Nat.mod_lt _ hN⟩) * (1 / (r : ℂ)) - (1 / (N : ℂ)) * ∑ n, f n‖ ≤
      2 * N * C / r := by
  let g : ℕ → ℂ := fun i => f ⟨i % N, Nat.mod_lt _ hN⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC ⟨0, hN⟩)
  have h1 : ∑ i : Fin r, f ⟨i.val % N, Nat.mod_lt _ hN⟩ = ∑ i ∈ Finset.range r, g i :=
    Fin.sum_univ_eq_sum_range g r
  have h2 : ∑ n, f n = ∑ i ∈ Finset.range N, g i := by
    rw [← Fin.sum_univ_eq_sum_range g N]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [g]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.2).symm
  have h3 : ∑ i ∈ Finset.range r, g i = (r / N : ℕ) * ∑ n, f n +
      ∑ i ∈ Finset.range (r % N), g (N * (r / N) + i) := by
    conv_lhs => rw [← Nat.div_add_mod r N, Finset.sum_range_add]
    rw [sum_mod N g (fun i => by simp only [g, Nat.add_mod_right]), h2]
  set s := ∑ n, f n with hs
  set t := ∑ i ∈ Finset.range (r % N), g (N * (r / N) + i) with ht
  have hsn : ‖s‖ ≤ N * C := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hC i).trans (by simp))
  have hrN : r % N < N := Nat.mod_lt _ hN
  have htn : ‖t‖ ≤ N * C := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hC _).trans ?_)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hrN.le) hC0
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hdm : (r : ℂ) = N * (r / N : ℕ) + (r % N : ℕ) := by exact_mod_cast (Nat.div_add_mod r N).symm
  have e : (∑ i : Fin r, f ⟨i.val % N, Nat.mod_lt _ hN⟩) * (1 / (r : ℂ)) - (1 / (N : ℂ)) * s =
      (t - ((r % N : ℕ) / (N : ℂ)) * s) * (1 / (r : ℂ)) := by
    rw [h1, h3]
    have h5 : ((r / N : ℕ) : ℂ) = (r - (r % N : ℕ)) / N := by rw [hdm]; field_simp; push_cast; ring
    rw [h5]; field_simp; ring
  rw [e, norm_mul]
  have h6 : ‖(1 / (r : ℂ))‖ = 1 / r := by simp
  have h7 : ‖((r % N : ℕ) / (N : ℂ))‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast, Complex.norm_natCast, div_le_one (by exact_mod_cast hN)]
    exact_mod_cast hrN.le
  have h8 : ‖t - ((r % N : ℕ) / (N : ℂ)) * s‖ ≤ 2 * N * C := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have := mul_le_mul h7 hsn (norm_nonneg _) zero_le_one
    linarith
  rw [h6, mul_one_div]
  gcongr

private lemma un_opnorm' {D : StarSubalgebra ℂ (E →L[ℂ] E)} {u : E →L[ℂ] E} (hu : Un D u) : ‖u‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => ?_
  have h1 : ⟪u ξ, u ξ⟫_ℂ = ⟪ξ, ξ⟫_ℂ := by
    rw [adjL, ← mul_apply_eq_comp, hu.2.1, one_apply_eq_self]
  rw [insq, insq] at h1
  have h2 : ‖u ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by exact_mod_cast h1
  rw [one_mul]
  exact le_of_eq ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2)

/-- Block diagonal unitaries: one conjugation has almost the same matrix entries on `F j` as the average of
finitely many conjugations. -/
private lemma mix (h : Ctx Y L B Ω) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (hF : Monotone F)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) (hFB : ∀ x, x ∈ B ↔ ∃ j, x ∈ F j)
    {N : ℕ} (hN : 0 < N) (j : ℕ) (hj : 0 < j) (g : Fin N → E →L[ℂ] E) (hg : ∀ n, Un (F j) (g n)) {ε : ℝ}
    (hε : 0 < ε) : ∃ v, Un B v ∧ ∀ x ∈ F j, ∀ y ∈ F j,
      ‖⟪y Ω, th v x Ω⟫_ℂ - (1 / (N : ℂ)) * ∑ n, ⟪y Ω, th (g n) x Ω⟫_ℂ‖ ≤ ε * (‖y‖ * ‖x‖) := by
  obtain ⟨k, hjk, ⟨ψ⟩⟩ := hFm j
  have hk : 0 < k := by omega
  obtain ⟨M, hM⟩ := exists_nat_gt (k * (2 * N) / ε)
  obtain ⟨m, hMm, ⟨χ⟩⟩ := hFm (max j M)
  have hFjY : ∀ i, ∀ x ∈ F i, x ∈ Y true := fun i x hx => h.Ble ((hFB x).mpr ⟨i, hx⟩)
  obtain ⟨r, q, hmr, hqT, hqs, hqq, hq1, hqc, hqt⟩ :=
    rel_proj h (hF (le_max_left j M)) (hFjY _) hk ψ χ
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hMm' : (M : ℝ) ≤ m := by exact_mod_cast (le_max_right j M).trans hMm
  have hrbig : 2 * N / ε < r := by
    have h1 : k * (2 * N) / ε < r * k := by rw [← hmr]; linarith
    have h2 : k * (2 * N) / ε = (2 * N / ε) * k := by ring
    rw [h2] at h1
    exact lt_of_mul_lt_mul_right h1 hk'.le
  have hr0 : (0 : ℝ) < r := lt_of_le_of_lt (by positivity) hrbig
  have hr : 0 < r := by exact_mod_cast hr0
  let σ : Fin r → Fin N := fun i => ⟨i.val % N, Nat.mod_lt _ hN⟩
  let v : E →L[ℂ] E := ∑ i, g (σ i) * q i
  have hgq : ∀ n i, g n * q i = q i * g n := fun n i => hqc i _ (hg n).1
  have hgq' : ∀ n i, star (g n) * q i = q i * star (g n) := fun n i => hqc i _ (star_mem (hg n).1)
  have hvs : star v = ∑ i, q i * star (g (σ i)) := by
    simp only [v, star_sum, star_mul, hqs]
  have hvx : ∀ x ∈ F j, th v x = ∑ i, th (g (σ i)) x * q i := by
    intro x hx
    rw [th, hvs]
    simp only [v]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · have h1 := hqc i x hx
      calc g (σ i) * q i * x * (q i * star (g (σ i))) = g (σ i) * (q i * (x * q i)) * star (g (σ i)) := by
            simp only [mul_assoc]
        _ = g (σ i) * (q i * q i * x) * star (g (σ i)) := by rw [h1]; simp only [mul_assoc]
        _ = g (σ i) * (x * q i) * star (g (σ i)) := by rw [hqq, if_pos rfl, h1]
        _ = g (σ i) * x * (q i * star (g (σ i))) := by simp only [mul_assoc]
        _ = _ := by rw [← hgq', th]; simp only [mul_assoc]
    · intro b _ hb
      have h1 := hqc b x hx
      calc g (σ i) * q i * x * (q b * star (g (σ b))) = g (σ i) * (q i * (x * q b)) * star (g (σ b)) := by
            simp only [mul_assoc]
        _ = g (σ i) * (q i * q b * x) * star (g (σ b)) := by rw [h1]; simp only [mul_assoc]
        _ = 0 := by rw [hqq, if_neg (Ne.symm hb)]; simp
    · simp
  have hv1 : v * star v = 1 := by
    have h1 := hvx 1 (one_mem _)
    rw [th, mul_one] at h1
    have h2 : ∀ i, th (g (σ i)) 1 * q i = q i := fun i => by rw [th, mul_one, (hg _).2.2, one_mul]
    rw [h1, Finset.sum_congr rfl fun i _ => h2 i, hq1]
  have hv2 : star v * v = 1 := by
    rw [hvs]
    simp only [v]
    rw [Finset.sum_mul, ← hq1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · calc q i * star (g (σ i)) * (g (σ i) * q i) = q i * (star (g (σ i)) * g (σ i)) * q i := by
            simp only [mul_assoc]
        _ = q i := by rw [(hg _).2.1, mul_one, hqq, if_pos rfl]
    · intro b _ hb
      calc q i * star (g (σ i)) * (g (σ b) * q b) = q i * (star (g (σ i)) * (g (σ b) * q b)) := by
            simp only [mul_assoc]
        _ = q i * (star (g (σ i)) * (q b * g (σ b))) := by rw [hgq]
        _ = q i * (star (g (σ i)) * q b) * g (σ b) := by simp only [mul_assoc]
        _ = (q i * q b) * star (g (σ i)) * g (σ b) := by rw [hgq']; simp only [mul_assoc]
        _ = 0 := by rw [hqq, if_neg (Ne.symm hb)]; simp
    · simp
  have hvB : v ∈ B := (hFB v).mpr ⟨max j M, sum_mem fun i _ =>
    mul_mem (hF (le_max_left j M) (hg _).1) (hqT i)⟩
  refine ⟨v, ⟨hvB, hv2, hv1⟩, fun x hx y hy => ?_⟩
  let f : Fin N → ℂ := fun n => ⟪y Ω, th (g n) x Ω⟫_ℂ
  have hf : ∀ n, ‖f n‖ ≤ ‖y‖ * ‖x‖ := by
    intro n
    refine (norm_inner_le_norm _ _).trans ?_
    have h1 : ‖y Ω‖ ≤ ‖y‖ := by simpa [h.hΩ] using y.le_opNorm Ω
    have h2 : ‖th (g n) x Ω‖ ≤ ‖x‖ := by
      have h3 : ‖th (g n) x‖ ≤ ‖x‖ := by
        calc ‖g n * x * star (g n)‖ ≤ ‖g n * x‖ * ‖star (g n)‖ := norm_mul_le _ _
          _ ≤ (‖g n‖ * ‖x‖) * ‖star (g n)‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
          _ ≤ (1 * ‖x‖) * 1 := by
              have a1 := un_opnorm' (hg n)
              have a2 := un_opnorm' (hg n).star
              gcongr
          _ = ‖x‖ := by ring
      have h4 : ‖th (g n) x Ω‖ ≤ ‖th (g n) x‖ := by simpa [h.hΩ] using (th (g n) x).le_opNorm Ω
      exact h4.trans h3
    exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
  have e1 : ⟪y Ω, th v x Ω⟫_ℂ = (∑ i : Fin r, f (σ i)) * (1 / (r : ℂ)) := by
    rw [hvx x hx, ContinuousLinearMap.sum_apply, inner_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := hqt i (star y * th (g (σ i)) x) (mul_mem (star_mem hy) (th_mem (hg _) hx))
    rw [adjL]
    change ⟪Ω, (star y * (th (g (σ i)) x * q i)) Ω⟫_ℂ = _
    rw [← mul_assoc, h1]
    congr 1
    change _ = ⟪y Ω, th (g (σ i)) x Ω⟫_ℂ
    rw [adjL]; rfl
  rw [e1]
  refine (avg_period hN f hf hr).trans ?_
  have h2 : 2 * (N : ℝ) ≤ ε * r := by
    have := (div_lt_iff₀ hε).mp hrbig; linarith
  rw [div_le_iff₀ hr0]
  have h3 : 0 ≤ ‖y‖ * ‖x‖ := by positivity
  calc 2 * (N : ℝ) * (‖y‖ * ‖x‖) ≤ (ε * r) * (‖y‖ * ‖x‖) := mul_le_mul_of_nonneg_right h2 h3
    _ = _ := by ring


/-- The words as a multilinear map in the `D` letters. -/
private def WL (Ω : E) (k : ℕ) (a : Fin k → E →L[ℂ] E) (b : E →L[ℂ] E) :
    MultilinearMap ℂ (fun _ : Fin k => E →L[ℂ] E) E :=
  (ContinuousLinearMap.apply ℂ E (b Ω) : (E →L[ℂ] E) →ₗ[ℂ] E).compMultilinearMap
    ((MultilinearMap.mkPiAlgebraFin ℂ k (E →L[ℂ] E)).compLinearMap fun i => LinearMap.mulLeft ℂ (a i))

private lemma WL_apply (k : ℕ) (a d : Fin k → E →L[ℂ] E) (b : E →L[ℂ] E) : WL Ω k a b d = WW Ω k a d b := by
  change (List.ofFn fun i => a i * d i).prod (b Ω) = _
  induction k with
  | zero => simp [WW]
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp, ih (fun i => a i.succ) (fun i => d i.succ)]; rfl

private lemma WW_smul (k : ℕ) (a d : Fin k → E →L[ℂ] E) (b : E →L[ℂ] E) (c : Fin k → ℂ) :
    WW Ω k a (fun i => c i • d i) b = (∏ i, c i) • WW Ω k a d b := by
  rw [← WL_apply, ← WL_apply, MultilinearMap.map_smul_univ]

private lemma WW_sum (k n : ℕ) (a : Fin k → E →L[ℂ] E) (b : E →L[ℂ] E) (c : Fin n → ℂ)
    (z : Fin k → Fin n → E →L[ℂ] E) :
    WW Ω k a (fun i => ∑ m, c m • z i m) b =
      ∑ σ : Fin k → Fin n, (∏ i, c (σ i)) • WW Ω k a (fun i => z i (σ i)) b := by
  rw [← WL_apply, MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [MultilinearMap.map_smul_univ, WL_apply]

private lemma weak_dense {S : Set E} (hS : (Submodule.span ℂ S).topologicalClosure = ⊤) {ξ : ℕ → E} {ζ : E}
    {C : ℝ} (hC : ∀ n, ‖ξ n‖ ≤ C)
    (h : ∀ η ∈ S, Filter.Tendsto (fun n => ⟪η, ξ n⟫_ℂ) Filter.atTop (nhds ⟪η, ζ⟫_ℂ)) (η : E) :
    Filter.Tendsto (fun n => ⟪η, ξ n⟫_ℂ) Filter.atTop (nhds ⟪η, ζ⟫_ℂ) := by
  have h1 : ∀ η ∈ Submodule.span ℂ S, Filter.Tendsto (fun n => ⟪η, ξ n⟫_ℂ) Filter.atTop (nhds ⟪η, ζ⟫_ℂ) := by
    intro η hη
    induction hη using Submodule.span_induction with
    | mem η hη => exact h η hη
    | zero => simp only [inner_zero_left]; exact tendsto_const_nhds
    | add x y _ _ hx hy => simp only [inner_add_left]; exact hx.add hy
    | smul c x _ hx => simp only [inner_smul_left]; exact hx.const_mul _
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hη : η ∈ closure (Submodule.span ℂ S : Set E) := by
    have : η ∈ (Submodule.span ℂ S).topologicalClosure := by rw [hS]; trivial
    exact this
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpos : 0 < C + ‖ζ‖ + 1 := by positivity
  obtain ⟨η', hη', hd⟩ := Metric.mem_closure_iff.mp hη (ε / (2 * (C + ‖ζ‖ + 1))) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (h1 η' hη') (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h2 := hN n hn
  rw [dist_eq_norm] at h2 hd ⊢
  have e : ⟪η, ξ n⟫_ℂ - ⟪η, ζ⟫_ℂ = (⟪η - η', ξ n⟫_ℂ - ⟪η - η', ζ⟫_ℂ) + (⟪η', ξ n⟫_ℂ - ⟪η', ζ⟫_ℂ) := by
    simp only [inner_sub_left]; ring
  rw [e]
  have h3 : ‖⟪η - η', ξ n⟫_ℂ‖ ≤ ‖η - η'‖ * C :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _))
  have h4 : ‖⟪η - η', ζ⟫_ℂ‖ ≤ ‖η - η'‖ * ‖ζ‖ := norm_inner_le_norm _ _
  have h5 : ‖η - η'‖ * (C + ‖ζ‖) ≤ ε / 2 := by
    calc ‖η - η'‖ * (C + ‖ζ‖) ≤ (ε / (2 * (C + ‖ζ‖ + 1))) * (C + ‖ζ‖ + 1) :=
          mul_le_mul hd.le (by linarith) (by positivity) (by positivity)
      _ = ε / 2 := by field_simp
  calc _ ≤ ‖⟪η - η', ξ n⟫_ℂ - ⟪η - η', ζ⟫_ℂ‖ + ‖⟪η', ξ n⟫_ℂ - ⟪η', ζ⟫_ℂ‖ := norm_add_le _ _
    _ ≤ (‖⟪η - η', ξ n⟫_ℂ‖ + ‖⟪η - η', ζ⟫_ℂ‖) + ‖⟪η', ξ n⟫_ℂ - ⟪η', ζ⟫_ℂ‖ := by
        gcongr; exact norm_sub_le _ _
    _ < ε := by linarith

private lemma weak_word (h : Ctx Y L B Ω) {k : ℕ} {a : Fin k → E →L[ℂ] E} {b : E →L[ℂ] E} (ha : ValA Y Ω a)
    (hb : b ∈ Y false) {x : ℕ → Fin k → E →L[ℂ] E} {x' : Fin k → E →L[ℂ] E}
    (hx : ∀ n i, Cen Y Ω true (x n i)) (hx' : ∀ i, Cen Y Ω true (x' i)) {C : ℝ}
    (hC : ∀ n, ‖WW Ω k a (x n) b‖ ≤ C)
    (hw : ∀ i, ∀ y ∈ B, Filter.Tendsto (fun n => ⟪y Ω, x n i Ω⟫_ℂ) Filter.atTop (nhds ⟪y Ω, x' i Ω⟫_ℂ)) (η : E) :
    Filter.Tendsto (fun n => ⟪η, WW Ω k a (x n) b⟫_ℂ) Filter.atTop (nhds ⟪η, WW Ω k a x' b⟫_ℂ) := by
  refine weak_dense (Wds_dense h.hΩ h.hcyc h.hL h.hB) hC ?_ η
  rintro _ ⟨l, a', d', b', ha', hd', hdB, hb', rfl⟩
  by_cases hkl : l = k
  · subst hkl
    simp only [WW_gram h.hΩ h.hfree hb' hb l _ _ _ _ ha' ha hd' (hx _),
      WW_gram h.hΩ h.hfree hb' hb l _ _ _ _ ha' ha hd' hx']
    exact (tendsto_finset_prod _ fun i _ => hw i _ (hdB i)).const_mul _
  · simp only [WW_orth h.hΩ h.hfree hb' hb l k _ _ _ _ hkl ha' ha hd' (hx _),
      WW_orth h.hΩ h.hfree hb' hb l k _ _ _ _ hkl ha' ha hd' hx']
    exact tendsto_const_nhds

private lemma th_adj (h : Ctx Y L B Ω) {u x y : E →L[ℂ] E} (hu : Un (Y true) u) (hx : x ∈ Y true)
    (hy : y ∈ Y true) : ⟪x Ω, th (star u) y Ω⟫_ℂ = starRingEnd ℂ ⟪y Ω, th u x Ω⟫_ℂ := by
  rw [inner_conj_symm, adjL, adjL (th u x), ← mul_apply_eq_comp, ← mul_apply_eq_comp]
  have e1 : star x * th (star u) y = (star x * star u) * (y * u) := by
    simp only [th, star_star, mul_assoc]
  have e2 : star (th u x) * y = u * (star x * star u * y) := by
    simp only [th, star_mul, star_star, mul_assoc]
  rw [e1, e2, h.tr hu.1 (mul_mem (mul_mem (star_mem hx) (star_mem hu.1)) hy)]
  simp only [mul_assoc]

private def Av {ι : Type} [Fintype ι] (g : ι → E →L[ℂ] E) (x : E →L[ℂ] E) : E →L[ℂ] E :=
  (1 / (Fintype.card ι : ℂ)) • ∑ n, th (g n) x

private lemma Av_cen (h : Ctx Y L B Ω) {ι : Type} [Fintype ι] {g : ι → E →L[ℂ] E} (hg : ∀ n, Un (Y true) (g n))
    {x : E →L[ℂ] E} (hx : Cen Y Ω true x) : Cen Y Ω true (Av g x) := by
  refine ⟨(Y true).smul_mem (sum_mem fun n _ => (th_cen h (hg n) hx).1) _, ?_⟩
  rw [Av, ContinuousLinearMap.smul_apply, inner_smul_left, ContinuousLinearMap.sum_apply, sum_inner,
    Finset.sum_eq_zero fun n _ => (th_cen h (hg n) hx).2, mul_zero]

/-- Invariance under averages of conjugations. -/
private lemma inv_avg (h : Ctx Y L B Ω) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (hF : Monotone F)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) (hFB : ∀ x, x ∈ B ↔ ∃ j, x ∈ F j)
    {T : E →L[ℂ] E} (hT : ∀ v, Un B v → VV Y Ω v * T = T * VV Y Ω v)
    {ι : Type} [Fintype ι] [Nonempty ι] (j : ℕ) (g : ι → E →L[ℂ] E) (hg : ∀ n, Un (F j) (g n))
    {k l : ℕ} {a x : Fin k → E →L[ℂ] E} {a' y : Fin l → E →L[ℂ] E} {b b' : E →L[ℂ] E} (ha : ValA Y Ω a)
    (ha' : ValA Y Ω a') (hb : b ∈ Y false) (hb' : b' ∈ Y false) (hx : ∀ i, Cen Y Ω true (x i))
    (hy : ∀ i, Cen Y Ω true (y i)) (hxF : ∀ i, x i ∈ F j) (hyF : ∀ i, y i ∈ F j) :
    ⟪WW Ω l a' (fun i => Av (fun n => star (g n)) (y i)) b', T (WW Ω k a x b)⟫_ℂ =
      ⟪WW Ω l a' y b', T (WW Ω k a (fun i => Av g (x i)) b)⟫_ℂ := by
  have hFY : ∀ i, ∀ x ∈ F i, x ∈ B := fun i x hx => (hFB x).mpr ⟨i, hx⟩
  have hgY : ∀ n, Un (Y true) (g n) := fun n => h.UnB ⟨hFY _ _ (hg n).1, (hg n).2⟩
  have hN : 0 < Fintype.card ι := Fintype.card_pos
  let ev := Fintype.equivFin ι
  have hv : ∀ n : ℕ, ∃ v, Un B v ∧ ∀ x ∈ F (max n j + 1), ∀ y ∈ F (max n j + 1),
      ‖⟪y Ω, th v x Ω⟫_ℂ - (1 / (Fintype.card ι : ℂ)) * ∑ i, ⟪y Ω, th (g i) x Ω⟫_ℂ‖ ≤
        (1 / ((n : ℝ) + 1)) * (‖y‖ * ‖x‖) := by
    intro n
    obtain ⟨v, hv1, hv2⟩ := mix h F hF hFm hFB hN (max n j + 1) (by omega) (fun i => g (ev.symm i))
      (fun i => ⟨hF (by omega) (hg _).1, (hg _).2⟩) (ε := 1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨v, hv1, fun x hx y hy => ?_⟩
    have h1 := hv2 x hx y hy
    rwa [Equiv.sum_comp ev.symm fun i => ⟪y Ω, th (g i) x Ω⟫_ℂ] at h1
  choose v hvB hv using hv
  have hvY : ∀ n, Un (Y true) (v n) := fun n => h.UnB (hvB n)
  have key : ∀ x ∈ B, ∀ y ∈ B, Filter.Tendsto (fun n => ⟪y Ω, th (v n) x Ω⟫_ℂ) Filter.atTop
      (nhds ((1 / (Fintype.card ι : ℂ)) * ∑ i, ⟪y Ω, th (g i) x Ω⟫_ℂ)) := by
    intro x hx y hy
    obtain ⟨j1, hj1⟩ := (hFB x).mp hx
    obtain ⟨j2, hj2⟩ := (hFB y).mp hy
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Filter.Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) * (‖y‖ * ‖x‖)) Filter.atTop (nhds 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (‖y‖ * ‖x‖)
      rwa [zero_mul] at this
    refine squeeze_zero' (Filter.Eventually.of_forall fun n => norm_nonneg _) ?_ h1
    filter_upwards [Filter.eventually_ge_atTop (max j1 j2)] with n hn
    exact hv n x (hF (by omega) hj1) y (hF (by omega) hj2)
  have hAv : ∀ (g : ι → E →L[ℂ] E) (x y : E →L[ℂ] E),
      ⟪y Ω, Av g x Ω⟫_ℂ = (1 / (Fintype.card ι : ℂ)) * ∑ i, ⟪y Ω, th (g i) x Ω⟫_ℂ := by
    intro g x y
    rw [Av, ContinuousLinearMap.smul_apply, inner_smul_right, ContinuousLinearMap.sum_apply, inner_sum]
  have l1 := weak_word h ha hb (x := fun n i => th (v n) (x i)) (x' := fun i => Av g (x i))
    (fun n i => th_cen h (hvY n) (hx i)) (fun i => Av_cen h hgY (hx i)) (C := ‖WW Ω k a x b‖)
    (fun n => by rw [← (VV_spec h (hvY n)).1 k a x b ha hx hb, VV_norm h (hvY n)])
    (fun i y hy => by rw [hAv]; exact key _ (hFY _ _ (hxF i)) y hy) ((star T) (WW Ω l a' y b'))
  have l2 := weak_word h ha' hb' (x := fun n i => th (star (v n)) (y i))
    (x' := fun i => Av (fun n => star (g n)) (y i))
    (fun n i => th_cen h (hvY n).star (hy i)) (fun i => Av_cen h (fun n => (hgY n).star) (hy i))
    (C := ‖WW Ω l a' y b'‖)
    (fun n => by rw [← (VV_spec h (hvY n).star).1 l a' y b' ha' hy hb', VV_norm h (hvY n).star])
    (fun i z hz => by
      rw [hAv]
      have hzY := h.Ble hz
      simp only [th_adj h (hvY _) hzY (hy i).1, th_adj h (hgY _) hzY (hy i).1]
      have h1 := (Complex.continuous_conj.tendsto _).comp (key z hz (y i) (hFY _ _ (hyF i)))
      simpa [Function.comp_def, map_mul, map_sum] using h1) (T (WW Ω k a x b))
  have l3 := (Complex.continuous_conj.tendsto _).comp l2
  simp only [Function.comp_def, inner_conj_symm] at l3
  have e : ∀ n, ⟪(star T) (WW Ω l a' y b'), WW Ω k a (fun i => th (v n) (x i)) b⟫_ℂ =
      ⟪WW Ω l a' (fun i => th (star (v n)) (y i)) b', T (WW Ω k a x b)⟫_ℂ := by
    intro n
    rw [← adjR, ← (VV_spec h (hvY n)).1 k a x b ha hx hb, ← mul_apply_eq_comp T, ← hT _ (hvB n),
      mul_apply_eq_comp, adjR, VV_star h (hvY n), (VV_spec h (hvY n).star).1 l a' y b' ha' hy hb']
  simp only [e] at l1
  have h5 := tendsto_nhds_unique l3 l1
  rw [h5, ← adjR]

/-- Complex combinations of conjugations. -/
private lemma inv_comb (h : Ctx Y L B Ω) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (hF : Monotone F)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) (hFB : ∀ x, x ∈ B ↔ ∃ j, x ∈ F j)
    {T : E →L[ℂ] E} (hT : ∀ v, Un B v → VV Y Ω v * T = T * VV Y Ω v)
    {n : ℕ} (hn : 0 < n) (j : ℕ) (g : Fin n → E →L[ℂ] E) (hg : ∀ m, Un (F j) (g m)) (c : Fin n → ℂ)
    {k : ℕ} {a x a' y : Fin k → E →L[ℂ] E} {b b' : E →L[ℂ] E} (ha : ValA Y Ω a)
    (ha' : ValA Y Ω a') (hb : b ∈ Y false) (hb' : b' ∈ Y false) (hx : ∀ i, Cen Y Ω true (x i))
    (hy : ∀ i, Cen Y Ω true (y i)) (hxF : ∀ i, x i ∈ F j) (hyF : ∀ i, y i ∈ F j) :
    ⟪WW Ω k a' (fun i => ∑ m, star (c m) • th (star (g m)) (y i)) b', T (WW Ω k a x b)⟫_ℂ =
      ⟪WW Ω k a' y b', T (WW Ω k a (fun i => ∑ m, c m • th (g m) (x i)) b)⟫_ℂ := by
  let P : MvPolynomial (Fin n) ℂ := ∑ σ : Fin k → Fin n, MvPolynomial.C
    ⟪WW Ω k a' (fun i => th (star (g (σ i))) (y i)) b', T (WW Ω k a x b)⟫_ℂ * ∏ i, MvPolynomial.X (σ i)
  let Q : MvPolynomial (Fin n) ℂ := ∑ σ : Fin k → Fin n, MvPolynomial.C
    ⟪WW Ω k a' y b', T (WW Ω k a (fun i => th (g (σ i)) (x i)) b)⟫_ℂ * ∏ i, MvPolynomial.X (σ i)
  have hP : ∀ c : Fin n → ℂ, MvPolynomial.eval c P =
      ⟪WW Ω k a' (fun i => ∑ m, star (c m) • th (star (g m)) (y i)) b', T (WW Ω k a x b)⟫_ℂ := by
    intro c
    rw [WW_sum, sum_inner]
    simp only [P, map_sum, map_mul, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [inner_smul_left, map_prod]
    simp only [RCLike.star_def, Complex.conj_conj]
    ring
  have hQ : ∀ c : Fin n → ℂ, MvPolynomial.eval c Q =
      ⟪WW Ω k a' y b', T (WW Ω k a (fun i => ∑ m, c m • th (g m) (x i)) b)⟫_ℂ := by
    intro c
    rw [WW_sum, map_sum T, inner_sum]
    simp only [Q, map_sum, map_mul, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_smul, inner_smul_right]
    ring
  rw [← hP, ← hQ]
  congr 1
  refine MvPolynomial.funext_set (fun _ => {z : ℂ | ∃ q : ℕ, z = ((q + 1 : ℕ) : ℂ)}) (fun _ => ?_) fun z hz => ?_
  · have h1 : {z : ℂ | ∃ q : ℕ, z = ((q + 1 : ℕ) : ℂ)} = Set.range fun q : ℕ => ((q + 1 : ℕ) : ℂ) := by
      ext z; simp [eq_comm]
    rw [h1]
    refine Set.infinite_range_of_injective fun p q hpq => ?_
    have : p + 1 = q + 1 := by exact_mod_cast hpq
    omega
  · choose q hq using fun m => hz m trivial
    let ι := Σ m : Fin n, Fin (q m + 1)
    haveI : Nonempty ι := ⟨⟨⟨0, hn⟩, 0⟩⟩
    have hcard : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have h1 := inv_avg h F hF hFm hFB hT j (fun p : ι => g p.1) (fun p => hg p.1) ha ha' hb hb' hx hy hxF hyF
    have e1 : ∀ w : E →L[ℂ] E, Av (fun p : ι => g p.1) w =
        (1 / (Fintype.card ι : ℂ)) • ∑ m, z m • th (g m) w := by
      intro w
      rw [Av, Fintype.sum_sigma]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hq m]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [Nat.cast_smul_eq_nsmul]
    have e2 : ∀ w : E →L[ℂ] E, Av (fun p : ι => star (g p.1)) w =
        (1 / (Fintype.card ι : ℂ)) • ∑ m, star (z m) • th (star (g m)) w := by
      intro w
      rw [Av, Fintype.sum_sigma]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hq m]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, star_natCast]
      rw [Nat.cast_smul_eq_nsmul]
    simp only [e1, e2] at h1
    rw [WW_smul, WW_smul, map_smul, inner_smul_left, inner_smul_right] at h1
    rw [hP, hQ]
    have h2 : (starRingEnd ℂ) (∏ _i : Fin k, (1 / (Fintype.card ι : ℂ))) = ∏ _i : Fin k, (1 / (Fintype.card ι : ℂ)) := by
      simp
    rw [h2] at h1
    refine mul_left_cancel₀ ?_ h1
    rw [Finset.prod_const]
    exact pow_ne_zero _ (by simpa using hcard)


/-- Matrices as operators. -/
private def up {S : StarSubalgebra ℂ (E →L[ℂ] E)} {k : ℕ} (ψ : S ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ) :
    Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] (E →L[ℂ] E) where
  toFun M := ((ψ.symm M : S) : E →L[ℂ] E)
  map_add' a b := by simp
  map_smul' a b := by simp

section Up
variable {S : StarSubalgebra ℂ (E →L[ℂ] E)} {k : ℕ} (ψ : S ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)

private lemma up_mem (M : Matrix (Fin k) (Fin k) ℂ) : up ψ M ∈ S := (ψ.symm M).2

private lemma up_mul (M N : Matrix (Fin k) (Fin k) ℂ) : up ψ (M * N) = up ψ M * up ψ N := by
  change ((ψ.symm (M * N) : S) : E →L[ℂ] E) = _
  rw [map_mul]; rfl

private lemma up_star (M : Matrix (Fin k) (Fin k) ℂ) : up ψ (star M) = star (up ψ M) := by
  change ((ψ.symm (star M) : S) : E →L[ℂ] E) = _
  rw [map_star]; rfl

private lemma up_one : up ψ (1 : Matrix (Fin k) (Fin k) ℂ) = 1 := by
  change ((ψ.symm 1 : S) : E →L[ℂ] E) = _
  rw [map_one]; rfl

private lemma up_surj {x : E →L[ℂ] E} (hx : x ∈ S) : ∃ M, x = up ψ M :=
  ⟨ψ ⟨x, hx⟩, by change x = ((ψ.symm (ψ ⟨x, hx⟩) : S) : E →L[ℂ] E); rw [StarAlgEquiv.symm_apply_apply]⟩

private lemma up_un (u : Matrix.unitaryGroup (Fin k) ℂ) : Un S (up ψ u) := by
  refine ⟨up_mem ψ _, ?_, ?_⟩
  · rw [← up_star, ← up_mul, (Unitary.mem_iff.mp u.2).1, up_one]
  · rw [← up_star, ← up_mul, (Unitary.mem_iff.mp u.2).2, up_one]

private lemma up_th (u : Matrix.unitaryGroup (Fin k) ℂ) (M : Matrix (Fin k) (Fin k) ℂ) :
    th (up ψ u) (up ψ M) = up ψ ((u : Matrix (Fin k) (Fin k) ℂ) * M * star (u : Matrix (Fin k) (Fin k) ℂ)) := by
  rw [th, up_mul, up_mul, up_star]

private lemma up_th' (u : Matrix.unitaryGroup (Fin k) ℂ) (M : Matrix (Fin k) (Fin k) ℂ) :
    th (star (up ψ u)) (up ψ M) = up ψ (star (u : Matrix (Fin k) (Fin k) ℂ) * M * (u : Matrix (Fin k) (Fin k) ℂ)) := by
  rw [th, up_mul, up_mul, up_star, star_star]

private lemma up_tr (h : Ctx Y L B Ω) (hS : ∀ x ∈ S, x ∈ Y true) [NeZero k] (M : Matrix (Fin k) (Fin k) ℂ) :
    ⟪Ω, up ψ M Ω⟫_ℂ = M.trace / k := by
  obtain ⟨n, u, hn, hu⟩ := avg_trace k
  have h1 := congrArg (fun M => ⟪Ω, up ψ M Ω⟫_ℂ) (hu M)
  simp only [map_sum, map_smul, up_one, ← up_th, ContinuousLinearMap.sum_apply, inner_sum,
    ContinuousLinearMap.smul_apply, inner_smul_right, one_apply_eq_self, insq, h.hΩ] at h1
  rw [Finset.sum_congr rfl fun i _ => th_tr h (u := up ψ (u i)) ⟨hS _ (up_un ψ (u i)).1, (up_un ψ (u i)).2⟩
    (hS _ (up_mem ψ M))] at h1
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have h2 := mul_left_cancel₀ hn' (h1.trans (by push_cast; ring) : (n : ℂ) * _ = n * (M.trace / k))
  exact h2

private lemma up_tr0 (h : Ctx Y L B Ω) (hS : ∀ x ∈ S, x ∈ Y true) [NeZero k] {M : Matrix (Fin k) (Fin k) ℂ}
    (hM : ⟪up ψ M Ω, Ω⟫_ℂ = 0) : M.trace = 0 := by
  have h1 := up_tr ψ h hS M
  rw [inner_eq_zero_symm.mp hM] at h1
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
  exact (div_eq_zero_iff.mp h1.symm).resolve_right hk

end Up

/-- `T` does not mix levels, on letters in `F j`. -/
private lemma level_F (h : Ctx Y L B Ω) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (hF : Monotone F)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) (hFB : ∀ x, x ∈ B ↔ ∃ j, x ∈ F j)
    {T : E →L[ℂ] E} (hT : ∀ v, Un B v → VV Y Ω v * T = T * VV Y Ω v) {j : ℕ} (hj : 0 < j)
    {k l : ℕ} (hkl : k ≠ l) {a x : Fin k → E →L[ℂ] E} {a' y : Fin l → E →L[ℂ] E} {b b' : E →L[ℂ] E}
    (ha : ValA Y Ω a) (ha' : ValA Y Ω a') (hb : b ∈ Y false) (hb' : b' ∈ Y false)
    (hx : ∀ i, Cen Y Ω true (x i)) (hy : ∀ i, Cen Y Ω true (y i)) (hxF : ∀ i, x i ∈ F j) (hyF : ∀ i, y i ∈ F j) :
    ⟪WW Ω l a' y b', T (WW Ω k a x b)⟫_ℂ = 0 := by
  obtain ⟨m, hjm, ⟨ψ⟩⟩ := hFm j
  haveI : NeZero m := ⟨by omega⟩
  have hS : ∀ x ∈ F j, x ∈ Y true := fun x hx => h.Ble ((hFB x).mpr ⟨j, hx⟩)
  obtain ⟨n, u, hn, hu⟩ := avg_trace m
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let g : Fin n ⊕ Fin n → E →L[ℂ] E := Sum.elim (fun i => up ψ (u i)) (fun _ => 1)
  have hg : ∀ i, Un (F j) (g i) := by
    rintro (i | i)
    · exact up_un ψ (u i)
    · exact ⟨one_mem _, by simp [g], by simp [g]⟩
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : (Fintype.card (Fin n ⊕ Fin n) : ℂ) = 2 * n := by simp; ring
  have e1 : ∀ z, Cen Y Ω true z → z ∈ F j → Av g z = (1 / 2 : ℂ) • z := by
    intro z hz hzF
    obtain ⟨M, rfl⟩ := up_surj ψ hzF
    have h0 := up_tr0 ψ h hS hz.2
    have h1 : ∑ i, th (up ψ (u i)) (up ψ M) = 0 := by
      simp only [up_th]; rw [← map_sum, hu, h0]; simp
    rw [Av, hc, Fintype.sum_sum_type]
    simp only [g, Sum.elim_inl, Sum.elim_inr]
    rw [h1, zero_add]
    simp only [th, star_one, one_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1; field_simp
  have e2 : ∀ z, Cen Y Ω true z → z ∈ F j → Av (fun i => star (g i)) z = (1 / 2 : ℂ) • z := by
    intro z hz hzF
    obtain ⟨M, rfl⟩ := up_surj ψ hzF
    have h0 := up_tr0 ψ h hS hz.2
    have h1 : ∑ i, th (star (up ψ (u i))) (up ψ M) = 0 := by
      simp only [up_th']; rw [← map_sum, avg_trace_adj u hu h0, map_zero]
    rw [Av, hc, Fintype.sum_sum_type]
    simp only [g, Sum.elim_inl, Sum.elim_inr]
    rw [h1, zero_add]
    simp only [th, star_one, one_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1; field_simp
  have h1 := inv_avg h F hF hFm hFB hT j g hg ha ha' hb hb' hx hy hxF hyF
  have e3 : (fun i => Av g (x i)) = fun i => (1 / 2 : ℂ) • x i := funext fun i => e1 _ (hx i) (hxF i)
  have e4 : (fun i => Av (fun n => star (g n)) (y i)) = fun i => (1 / 2 : ℂ) • y i :=
    funext fun i => e2 _ (hy i) (hyF i)
  rw [e3, e4, WW_smul k a x b (fun _ => 1 / 2), WW_smul l a' y b' (fun _ => 1 / 2), map_smul, inner_smul_left,
    inner_smul_right] at h1
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_pow, map_div₀, map_one,
    Complex.conj_ofNat] at h1
  by_contra h0
  have h2 := mul_right_cancel₀ h0 h1
  have h3 : ((1 / 2 : ℝ)) ^ l = (1 / 2 : ℝ) ^ k := by
    have h4 := congrArg (fun z : ℂ => ‖z‖) h2
    simpa using h4
  exact hkl (pow_right_injective₀ (by norm_num) (by norm_num) h3).symm

/-- The rank one formula, on letters in `F j`. -/
private lemma form_F (h : Ctx Y L B Ω) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (hF : Monotone F)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) (hFB : ∀ x, x ∈ B ↔ ∃ j, x ∈ F j)
    {T : E →L[ℂ] E} (hT : ∀ v, Un B v → VV Y Ω v * T = T * VV Y Ω v) {j : ℕ} (hj : 2 ≤ j)
    {k : ℕ} {a a' : Fin k → E →L[ℂ] E} {b b' : E →L[ℂ] E}
    (ha : ValA Y Ω a) (ha' : ValA Y Ω a') (hb : b ∈ Y false) (hb' : b' ∈ Y false) :
    (∃ x0, Cen Y Ω true x0 ∧ x0 ∈ F j ∧ ⟪x0 Ω, x0 Ω⟫_ℂ ≠ 0) ∧
    ∃ κ : ℂ, ∀ x, Cen Y Ω true x → x ∈ F j → ∀ y : Fin k → E →L[ℂ] E, (∀ i, Cen Y Ω true (y i)) →
      (∀ i, y i ∈ F j) → ⟪WW Ω k a' y b', T (WW Ω k a (fun _ => x) b)⟫_ℂ = κ * ∏ i, ⟪y i Ω, x Ω⟫_ℂ := by
  obtain ⟨m, hjm, ⟨ψ⟩⟩ := hFm j
  haveI : NeZero m := ⟨by omega⟩
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hS : ∀ x ∈ F j, x ∈ Y true := fun x hx => h.Ble ((hFB x).mpr ⟨j, hx⟩)
  let p : Fin m := ⟨0, by omega⟩
  let q : Fin m := ⟨1, by omega⟩
  have hpq : p ≠ q := by intro h0; have := congrArg Fin.val h0; simp [p, q] at this
  let e := up ψ (Matrix.single p q 1)
  have heF : e ∈ F j := up_mem ψ _
  have heC : Cen Y Ω true e := by
    refine ⟨hS _ heF, inner_eq_zero_symm.mp ?_⟩
    rw [up_tr ψ h hS, Matrix.trace_single_eq_of_ne _ _ _ hpq, zero_div]
  have hpair : ∀ M N : Matrix (Fin m) (Fin m) ℂ, ⟪up ψ M Ω, up ψ N Ω⟫_ℂ = (star M * N).trace / m := by
    intro M N
    rw [adjL, ← mul_apply_eq_comp, ← up_star, ← up_mul, up_tr ψ h hS]
  refine ⟨⟨e, heC, heF, ?_⟩, (m : ℂ) ^ k * ⟪WW Ω k a' (fun _ => e) b', T (WW Ω k a (fun _ => e) b)⟫_ℂ, ?_⟩
  · rw [hpair, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, star_one,
      Matrix.single_mul_single_same, one_mul, Matrix.trace_single_eq_same]
    exact div_ne_zero one_ne_zero hm0
  · intro x hx hxF y hy hyF
    obtain ⟨X, rfl⟩ := up_surj ψ hxF
    choose N hN using fun i => up_surj ψ (hyF i)
    obtain ⟨n, u, c, hn, h1, h2⟩ := rank_one hpq (up_tr0 ψ h hS hx.2)
    have h3 := inv_comb h F hF hFm hFB hT hn j (fun i => up ψ (u i)) (fun i => up_un ψ (u i)) c
      (x := fun _ => e) ha ha' hb hb' (fun _ => heC) hy (fun _ => heF) hyF
    have e1 : ∑ i, c i • th (up ψ (u i)) e = up ψ X := by
      simp only [e, up_th, ← map_smul]
      rw [← map_sum, h1, Matrix.single_apply_same, one_smul]
    have e2 : ∀ i, ∑ l, star (c l) • th (star (up ψ (u l))) (y i) =
        ((m : ℂ) * ⟪up ψ X Ω, y i Ω⟫_ℂ) • e := by
      intro i
      rw [hN i, hpair]
      simp only [up_th', ← map_smul]
      rw [← map_sum, h2, map_smul]
      congr 1; field_simp
    simp only [e1, e2] at h3
    rw [← h3, WW_smul, inner_smul_left, map_prod]
    simp only [map_mul, inner_conj_symm, Finset.prod_mul_distrib, Complex.conj_natCast, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    ring

private lemma dense_B (h : Ctx Y L B Ω) {x : E →L[ℂ] E} (hx : Cen Y Ω true x) :
    ∃ w : ℕ → E →L[ℂ] E, (∀ n, w n ∈ B ∧ Cen Y Ω true (w n)) ∧
      Filter.Tendsto (fun n => w n Ω) Filter.atTop (nhds (x Ω)) := by
  let Z := (Submodule.map (ContinuousLinearMap.apply ℂ E Ω : (E →L[ℂ] E) →ₗ[ℂ] E)
    (B.toSubalgebra.toSubmodule)).topologicalClosure
  have hZc : IsClosed (Z : Set E) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace Z := hZc.completeSpace_coe
  have hinv : ∀ x ∈ B, ∀ z ∈ Z, x z ∈ Z := by
    intro x hx z hz
    have h1 : ∀ ξ ∈ Submodule.map (ContinuousLinearMap.apply ℂ E Ω : (E →L[ℂ] E) →ₗ[ℂ] E)
        (B.toSubalgebra.toSubmodule), x ξ ∈ Z := by
      rintro _ ⟨y, hy, rfl⟩
      exact Submodule.le_topologicalClosure _ ⟨x * y, mul_mem (S := StarSubalgebra ℂ (E →L[ℂ] E)) hx hy, rfl⟩
    have h2 : IsClosed (x ⁻¹' (Z : Set E)) := hZc.preimage x.continuous
    exact closure_minimal (fun ξ hξ => h1 ξ hξ) h2 hz
  have hP : Z.starProjection ∈ Set.centralizer (B : Set (E →L[ℂ] E)) :=
    fun g hg => proj_commute Z g (hinv g hg) (hinv _ (star_mem hg))
  have hΩZ : Ω ∈ Z := Submodule.le_topologicalClosure _
    ⟨1, one_mem (S := StarSubalgebra ℂ (E →L[ℂ] E)) B, by simp⟩
  have hx1 : x ∈ Set.centralizer (Set.centralizer (B : Set (E →L[ℂ] E))) := by rw [h.hB]; exact hx.1
  have h2 := congrArg (fun f : E →L[ℂ] E => f Ω) (hx1 _ hP)
  simp only [mul_apply_eq_comp] at h2
  rw [Submodule.starProjection_eq_self_iff.mpr hΩZ] at h2
  have h3 : x Ω ∈ Z := by rw [← h2]; exact Submodule.starProjection_apply_mem _ _
  have h4 : x Ω ∈ closure ((Submodule.map (ContinuousLinearMap.apply ℂ E Ω : (E →L[ℂ] E) →ₗ[ℂ] E)
    (B.toSubalgebra.toSubmodule) : Submodule ℂ E) : Set E) := h3
  obtain ⟨ζ, hζ, hlim⟩ := mem_closure_iff_seq_limit.mp h4
  choose w hw hwζ using hζ
  have hwB : ∀ n, w n ∈ B := hw
  have hwζ' : ∀ n, w n Ω = ζ n := hwζ
  refine ⟨fun n => cn Ω (w n), fun n => ⟨sub_mem (hwB n) (B.smul_mem (one_mem _) _),
    cn_cen h.hΩ (h.Ble (hwB n))⟩, ?_⟩
  have h5 : ∀ n, cn Ω (w n) Ω = ζ n - ⟪Ω, ζ n⟫_ℂ • Ω := by
    intro n; rw [← hwζ' n]; simp [cn]
  simp only [h5]
  have h6 : Filter.Tendsto (fun n => ζ n - ⟪Ω, ζ n⟫_ℂ • Ω) Filter.atTop (nhds (x Ω - ⟪Ω, x Ω⟫_ℂ • Ω)) :=
    hlim.sub ((Filter.Tendsto.inner tendsto_const_nhds hlim).smul_const Ω)
  rwa [inner_eq_zero_symm.mp hx.2, zero_smul, sub_zero] at h6

private lemma WW_lim (h : Ctx Y L B Ω) {k : ℕ} {a : Fin k → E →L[ℂ] E} {b : E →L[ℂ] E} (ha : ValA Y Ω a)
    (hb : b ∈ Y false) {x : ℕ → Fin k → E →L[ℂ] E} {x' : Fin k → E →L[ℂ] E}
    (hx : ∀ n i, Cen Y Ω true (x n i)) (hx' : ∀ i, Cen Y Ω true (x' i))
    (hl : ∀ i, Filter.Tendsto (fun n => x n i Ω) Filter.atTop (nhds (x' i Ω))) :
    Filter.Tendsto (fun n => WW Ω k a (x n) b) Filter.atTop (nhds (WW Ω k a x' b)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set c := (∏ i, ⟪a i Ω, a i Ω⟫_ℂ) * ⟪b Ω, b Ω⟫_ℂ with hc
  have g1 : ∀ d d' : Fin k → E →L[ℂ] E, (∀ i, Cen Y Ω true (d i)) → (∀ i, Cen Y Ω true (d' i)) →
      ⟪WW Ω k a d b, WW Ω k a d' b⟫_ℂ = c * ∏ i, ⟪d i Ω, d' i Ω⟫_ℂ :=
    fun d d' hd hd' => WW_gram h.hΩ h.hfree hb hb k _ _ _ _ ha ha hd hd'
  have h1 : ∀ n, ((‖WW Ω k a (x n) b - WW Ω k a x' b‖ ^ 2 : ℝ) : ℂ) =
      c * ∏ i, ⟪x n i Ω, x n i Ω⟫_ℂ - c * ∏ i, ⟪x n i Ω, x' i Ω⟫_ℂ - (c * ∏ i, ⟪x' i Ω, x n i Ω⟫_ℂ -
        c * ∏ i, ⟪x' i Ω, x' i Ω⟫_ℂ) := by
    intro n
    rw [← insq, inner_sub_left, inner_sub_right, inner_sub_right, g1 _ _ (hx n) (hx n), g1 _ _ (hx n) hx',
      g1 _ _ hx' (hx n), g1 _ _ hx' hx']
  have t1 : ∀ (f g : ℕ → Fin k → E) (f' g' : Fin k → E), (∀ i, Filter.Tendsto (fun n => f n i) Filter.atTop (nhds (f' i))) →
      (∀ i, Filter.Tendsto (fun n => g n i) Filter.atTop (nhds (g' i))) →
      Filter.Tendsto (fun n => c * ∏ i, ⟪f n i, g n i⟫_ℂ) Filter.atTop (nhds (c * ∏ i, ⟪f' i, g' i⟫_ℂ)) :=
    fun f g f' g' hf hg => (tendsto_finset_prod _ fun i _ => (hf i).inner (hg i)).const_mul _
  have h2 := ((t1 (fun n i => x n i Ω) (fun n i => x n i Ω) (fun i => x' i Ω) (fun i => x' i Ω) hl hl).sub
    (t1 (fun n i => x n i Ω) (fun _ i => x' i Ω) (fun i => x' i Ω) (fun i => x' i Ω) hl
      (fun i => tendsto_const_nhds))).sub
    ((t1 (fun _ i => x' i Ω) (fun n i => x n i Ω) (fun i => x' i Ω) (fun i => x' i Ω)
      (fun i => tendsto_const_nhds) hl).sub (tendsto_const_nhds (x := c * ∏ i, ⟪x' i Ω, x' i Ω⟫_ℂ)))
  simp only [← h1, sub_self] at h2
  have h3 := (Complex.continuous_re.tendsto _).comp h2
  simp only [Function.comp_def, Complex.ofReal_re, Complex.zero_re] at h3
  have h4 := (Real.continuous_sqrt.tendsto _).comp h3
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h4

/-- Common index for finitely many elements of the union. -/
private lemma common {F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)} (hF : Monotone F) {k : ℕ} {x : Fin k → E →L[ℂ] E}
    (hx : ∀ i, ∃ j, x i ∈ F j) (m : ℕ) : ∃ j, m ≤ j ∧ ∀ i, x i ∈ F j := by
  choose j hj using hx
  refine ⟨m + ∑ i, j i, by omega, fun i => hF ?_ (hj i)⟩
  have := Finset.single_le_sum (f := j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

private lemma level_D (h : Ctx Y L B Ω) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (hF : Monotone F)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) (hFB : ∀ x, x ∈ B ↔ ∃ j, x ∈ F j)
    {T : E →L[ℂ] E} (hT : ∀ v, Un B v → VV Y Ω v * T = T * VV Y Ω v)
    {k l : ℕ} (hkl : k ≠ l) {a x : Fin k → E →L[ℂ] E} {a' y : Fin l → E →L[ℂ] E} {b b' : E →L[ℂ] E}
    (ha : ValA Y Ω a) (ha' : ValA Y Ω a') (hb : b ∈ Y false) (hb' : b' ∈ Y false)
    (hx : ∀ i, Cen Y Ω true (x i)) (hy : ∀ i, Cen Y Ω true (y i)) :
    ⟪WW Ω l a' y b', T (WW Ω k a x b)⟫_ℂ = 0 := by
  choose x' hx' hxl using fun i => dense_B h (hx i)
  choose y' hy' hyl using fun i => dense_B h (hy i)
  have l1 := WW_lim h ha hb (x := fun n i => x' i n) (fun n i => (hx' i n).2) hx hxl
  have l2 := WW_lim h ha' hb' (x := fun n i => y' i n) (fun n i => (hy' i n).2) hy hyl
  have l3 := l2.inner (𝕜 := ℂ) ((T.continuous.tendsto _).comp l1)
  refine tendsto_nhds_unique l3 (tendsto_const_nhds.congr fun n => ?_)
  obtain ⟨j1, hj1, hx1⟩ := common hF (fun i => (hFB _).mp (hx' i n).1) 1
  obtain ⟨j2, hj2, hy1⟩ := common hF (fun i => (hFB _).mp (hy' i n).1) j1
  exact (level_F h F hF hFm hFB hT (j := j2) (by omega) hkl ha ha' hb hb' (fun i => (hx' i n).2)
    (fun i => (hy' i n).2) (fun i => hF hj2 (hx1 i)) hy1).symm

private lemma form_D (h : Ctx Y L B Ω) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (hF : Monotone F)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) (hFB : ∀ x, x ∈ B ↔ ∃ j, x ∈ F j)
    {T : E →L[ℂ] E} (hT : ∀ v, Un B v → VV Y Ω v * T = T * VV Y Ω v)
    {k : ℕ} {a a' : Fin k → E →L[ℂ] E} {b b' : E →L[ℂ] E}
    (ha : ValA Y Ω a) (ha' : ValA Y Ω a') (hb : b ∈ Y false) (hb' : b' ∈ Y false) :
    ∃ κ : ℂ, ∀ x, Cen Y Ω true x → ∀ y : Fin k → E →L[ℂ] E, (∀ i, Cen Y Ω true (y i)) →
      ⟪WW Ω k a' y b', T (WW Ω k a (fun _ => x) b)⟫_ℂ = κ * ∏ i, ⟪y i Ω, x Ω⟫_ℂ := by
  obtain ⟨⟨x0, hx0, hx0F, hx0n⟩, κ, hκ⟩ := form_F h F hF hFm hFB hT (j := 2) le_rfl ha ha' hb hb'
  have hall : ∀ x, Cen Y Ω true x → x ∈ B → ∀ y : Fin k → E →L[ℂ] E, (∀ i, Cen Y Ω true (y i)) →
      (∀ i, y i ∈ B) → ⟪WW Ω k a' y b', T (WW Ω k a (fun _ => x) b)⟫_ℂ = κ * ∏ i, ⟪y i Ω, x Ω⟫_ℂ := by
    intro x hx hxB y hy hyB
    obtain ⟨j1, hj1⟩ := (hFB x).mp hxB
    obtain ⟨j2, hj2, hy1⟩ := common hF (fun i => (hFB _).mp (hyB i)) (max 2 j1)
    obtain ⟨-, κ', hκ'⟩ := form_F h F hF hFm hFB hT (j := j2) (by omega) ha ha' hb hb'
    have h1 := hκ x0 hx0 hx0F (fun _ => x0) (fun _ => hx0) (fun _ => hx0F)
    have hx0' := hF (show 2 ≤ j2 by omega) hx0F
    have h2 := hκ' x0 hx0 hx0' (fun _ => x0) (fun _ => hx0) (fun _ => hx0')
    rw [h1] at h2
    have h3 : κ = κ' := mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr fun _ _ => hx0n) h2
    rw [h3]
    exact hκ' x hx (hF (by omega) hj1) y hy hy1
  refine ⟨κ, fun x hx y hy => ?_⟩
  obtain ⟨x', hx', hxl⟩ := dense_B h hx
  choose y' hy' hyl using fun i => dense_B h (hy i)
  have l1 := WW_lim h ha hb (x := fun n _ => x' n) (x' := fun _ => x) (fun n _ => (hx' n).2) (fun _ => hx) (fun _ => hxl)
  have l2 := WW_lim h ha' hb' (x := fun n i => y' i n) (fun n i => (hy' i n).2) hy hyl
  have l3 := l2.inner (𝕜 := ℂ) ((T.continuous.tendsto _).comp l1)
  have l4 : Filter.Tendsto (fun n => κ * ∏ i, ⟪y' i n Ω, x' n Ω⟫_ℂ) Filter.atTop
      (nhds (κ * ∏ i, ⟪y i Ω, x Ω⟫_ℂ)) :=
    (tendsto_finset_prod _ fun i _ => (hyl i).inner hxl).const_mul _
  exact tendsto_nhds_unique l3 (l4.congr fun n =>
    (hall _ (hx' n).2 (hx' n).1 _ (fun i => (hy' i n).2) (fun i => (hy' i n).1)).symm)


/-- The word commutator. -/
private def ZT (Ω : E) (T s x a : E →L[ℂ] E) (k : ℕ) : E :=
  T (((s * x) ^ k) (a Ω)) - ((s * x) ^ k) (T (a Ω))

private lemma WW_pow (s x b : E →L[ℂ] E) (k : ℕ) :
    WW Ω k (fun _ => s) (fun _ => x) b = ((s * x) ^ k) (b Ω) := by
  induction k with
  | zero => simp [WW]
  | succ k ih => rw [WW, ih, pow_succ']; rfl

private lemma WW_pow' (s x z b : E →L[ℂ] E) (k : ℕ) :
    WW Ω (k + 1) (Fin.cons 1 fun _ => s) (Fin.cons z fun _ => x) b = z (((s * x) ^ k) (b Ω)) := by
  rw [WW]; simp only [Fin.cons_zero, Fin.cons_succ, one_apply_eq_self]; rw [WW_pow]

private def Sk (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (k : ℕ) : Set E :=
  {ξ | ∃ (a d : Fin k → E →L[ℂ] E) (b : E →L[ℂ] E), ValA Y Ω a ∧ (∀ i, Cen Y Ω true (d i)) ∧ b ∈ Y false ∧
    ξ = WW Ω k a d b}

/-- Vectors orthogonal to all levels except `k`. -/
private def Lv (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (k : ℕ) (ζ : E) : Prop :=
  ∀ l, l ≠ k → ∀ ξ ∈ Sk Y Ω l, ⟪ξ, ζ⟫_ℂ = 0

private lemma perp_cl {S : Set E} {ζ η : E} (h : ∀ ξ ∈ S, ⟪ζ, ξ⟫_ℂ = 0)
    (hη : η ∈ (Submodule.span ℂ S).topologicalClosure) : ⟪ζ, η⟫_ℂ = 0 := by
  have h1 : (Submodule.span ℂ S).topologicalClosure ≤ (Submodule.span ℂ {ζ})ᗮ := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr fun ξ hξ => ?_)
      (Submodule.isClosed_orthogonal _)
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (h ξ hξ)
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (h1 hη)

private lemma zero_of_perp (h : Ctx Y L B Ω) {ζ : E} (h0 : ∀ l, ∀ ξ ∈ Sk Y Ω l, ⟪ξ, ζ⟫_ℂ = 0) : ζ = 0 := by
  have h1 : ⟪ζ, ζ⟫_ℂ = 0 := by
    refine perp_cl (S := Wds Y B Ω) ?_ (by rw [Wds_dense h.hΩ h.hcyc h.hL h.hB]; trivial)
    rintro _ ⟨k, a, d, b, ha, hd, -, hb, rfl⟩
    exact inner_eq_zero_symm.mp (h0 k _ ⟨a, d, b, ha, hd, hb, rfl⟩)
  exact inner_self_eq_zero.mp h1

private lemma Sk_orth (h : Ctx Y L B Ω) {k l : ℕ} (hkl : k ≠ l) {ξ η : E} (hξ : ξ ∈ Sk Y Ω k)
    (hη : η ∈ Sk Y Ω l) : ⟪ξ, η⟫_ℂ = 0 := by
  obtain ⟨a, d, b, ha, hd, hb, rfl⟩ := hξ
  obtain ⟨a', d', b', ha', hd', hb', rfl⟩ := hη
  exact WW_orth h.hΩ h.hfree hb hb' k l _ _ _ _ hkl ha ha' hd hd'

private lemma Lv_mem (h : Ctx Y L B Ω) {k : ℕ} {ζ : E} (hζ : Lv Y Ω k ζ) :
    ζ ∈ (Submodule.span ℂ (Sk Y Ω k)).topologicalClosure := by
  set Z := (Submodule.span ℂ (Sk Y Ω k)).topologicalClosure with hZ
  have hZc : IsClosed (Z : Set E) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace Z := hZc.completeSpace_coe
  have hp : Z.starProjection ζ ∈ Z := Submodule.starProjection_apply_mem _ _
  have h1 : ζ - Z.starProjection ζ = 0 := by
    refine zero_of_perp h fun l ξ hξ => ?_
    by_cases hlk : l = k
    · subst hlk
      exact inner_eq_zero_symm.mp (Submodule.starProjection_inner_eq_zero ζ _
        (Submodule.le_topologicalClosure _ (Submodule.subset_span hξ)))
    · rw [inner_sub_right, hζ l hlk ξ hξ, perp_cl (fun η hη => Sk_orth h hlk hξ hη) hp, sub_zero]
  rw [sub_eq_zero.mp h1]; exact hp

private lemma Lv_orth (h : Ctx Y L B Ω) {j k : ℕ} (hjk : j ≠ k) {ζ η : E} (hζ : Lv Y Ω j ζ) (hη : Lv Y Ω k η) :
    ⟪ζ, η⟫_ℂ = 0 :=
  perp_cl (fun ξ hξ => inner_eq_zero_symm.mp (hζ k (Ne.symm hjk) ξ hξ)) (Lv_mem h hη)

/-- The data of a symmetrized operator. -/
private structure TT (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (T : E →L[ℂ] E) : Prop where
  hD : ∀ x ∈ Y true, T * x = x * T
  hlev : ∀ {k l : ℕ}, k ≠ l → ∀ {a x : Fin k → E →L[ℂ] E} {a' y : Fin l → E →L[ℂ] E} {b b' : E →L[ℂ] E},
    ValA Y Ω a → ValA Y Ω a' → b ∈ Y false → b' ∈ Y false → (∀ i, Cen Y Ω true (x i)) →
    (∀ i, Cen Y Ω true (y i)) → ⟪WW Ω l a' y b', T (WW Ω k a x b)⟫_ℂ = 0
  hform : ∀ {k : ℕ} {a a' : Fin k → E →L[ℂ] E} {b b' : E →L[ℂ] E}, ValA Y Ω a → ValA Y Ω a' → b ∈ Y false →
    b' ∈ Y false → ∃ κ : ℂ, ∀ x, Cen Y Ω true x → ∀ y : Fin k → E →L[ℂ] E, (∀ i, Cen Y Ω true (y i)) →
      ⟪WW Ω k a' y b', T (WW Ω k a (fun _ => x) b)⟫_ℂ = κ * ∏ i, ⟪y i Ω, x Ω⟫_ℂ

variable {T : E →L[ℂ] E}

private lemma val0 : ValA Y Ω (Fin.elim0 : Fin 0 → E →L[ℂ] E) := ⟨fun i => i.elim0, fun i => i.elim0⟩

private lemma TT.vac (hT : TT Y Ω T) (h : Ctx Y L B Ω) {a : E →L[ℂ] E} (ha : a ∈ Y false) :
    T (a Ω) ∈ closure {ξ : E | ∃ b ∈ Y false, ξ = b Ω} := by
  have h1 : Lv Y Ω 0 (T (a Ω)) := by
    rintro l hl _ ⟨a', d', b', ha', hd', hb', rfl⟩
    exact hT.hlev (Ne.symm hl) (a := Fin.elim0) (x := Fin.elim0) val0 ha' ha hb' (fun i => i.elim0) hd'
  have h2 := Lv_mem h h1
  let M : Submodule ℂ E := Submodule.map (ContinuousLinearMap.apply ℂ E Ω : (E →L[ℂ] E) →ₗ[ℂ] E)
    ((Y false).toSubalgebra.toSubmodule)
  have h3 : Submodule.span ℂ (Sk Y Ω 0) ≤ M := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a', d', b', -, -, hb', rfl⟩
    exact ⟨b', hb', rfl⟩
  have h4 := Submodule.topologicalClosure_mono h3 h2
  have h5 : (M : Set E) ⊆ {ξ : E | ∃ b ∈ Y false, ξ = b Ω} := by
    rintro _ ⟨b, hb, rfl⟩; exact ⟨b, hb, rfl⟩
  exact closure_mono h5 h4

/-- Closed conditions extend from `A Ω` to `T a Ω`. -/
private lemma TT.vac_ind (hT : TT Y Ω T) (h : Ctx Y L B Ω) {a : E →L[ℂ] E} (ha : a ∈ Y false)
    {P : E → Prop} (hP : IsClosed {ξ | P ξ}) (h1 : ∀ b ∈ Y false, P (b Ω)) : P (T (a Ω)) := by
  refine hP.closure_subset_iff.mpr ?_ (hT.vac h ha)
  rintro _ ⟨b, hb, rfl⟩; exact h1 b hb

variable {s x : E →L[ℂ] E}

private lemma val_s (hs : Cen Y Ω false s) (k : ℕ) : ValA Y Ω (fun _ : Fin k => s) := ValA.of_cen fun _ => hs

private lemma ZT_lv (hT : TT Y Ω T) (h : Ctx Y L B Ω) (hs : Cen Y Ω false s) (hx : Cen Y Ω true x)
    {a : E →L[ℂ] E} (ha : a ∈ Y false) (k : ℕ) : Lv Y Ω k (ZT Ω T s x a k) := by
  rintro l hl _ ⟨a', d', b', ha', hd', hb', rfl⟩
  have h1 := hT.hlev (Ne.symm hl) (val_s hs k) ha' ha hb' (fun _ => hx) hd'
  rw [WW_pow] at h1
  rw [ZT, inner_sub_right, h1, zero_sub, neg_eq_zero]
  refine hT.vac_ind h ha (P := fun ξ => ⟪WW Ω l a' d' b', ((s * x) ^ k) ξ⟫_ℂ = 0)
    (isClosed_eq (by fun_prop) continuous_const) fun b hb => ?_
  rw [← WW_pow]
  exact WW_orth h.hΩ h.hfree hb' hb l k _ _ _ _ hl ha' (val_s hs k) hd' (fun _ => hx)

private lemma ZT_lv' (hT : TT Y Ω T) (h : Ctx Y L B Ω) (hs : Cen Y Ω false s) (hx : Cen Y Ω true x)
    {a z : E →L[ℂ] E} (ha : a ∈ Y false) (hz : Cen Y Ω true z) (k : ℕ) :
    Lv Y Ω (k + 1) (z (ZT Ω T s x a k)) := by
  rintro l hl _ ⟨a', d', b', ha', hd', hb', rfl⟩
  have hva : ValA Y Ω (Fin.cons 1 fun _ : Fin k => s : Fin (k + 1) → E →L[ℂ] E) :=
    valA_cons (one_mem _) fun _ => hs
  have hvd := cen_cons hz (fun _ : Fin k => hx)
  have h1 := hT.hlev (Ne.symm hl) hva ha' ha hb' hvd hd'
  rw [WW_pow'] at h1
  have e : z (T (((s * x) ^ k) (a Ω))) = T (z (((s * x) ^ k) (a Ω))) := by
    rw [← mul_apply_eq_comp, ← hT.hD z hz.1]; rfl
  rw [ZT, map_sub, e, inner_sub_right, h1, zero_sub, neg_eq_zero]
  refine hT.vac_ind h ha (P := fun ξ => ⟪WW Ω l a' d' b', z (((s * x) ^ k) ξ)⟫_ℂ = 0)
    (isClosed_eq (by fun_prop) continuous_const) fun b hb => ?_
  rw [← WW_pow']
  exact WW_orth h.hΩ h.hfree hb' hb l (k + 1) _ _ _ _ hl ha' hva hd' hvd

private lemma ZT_form (hT : TT Y Ω T) (h : Ctx Y L B Ω) (hs : Cen Y Ω false s)
    {a : E →L[ℂ] E} (ha : a ∈ Y false) {k : ℕ} {a' : Fin k → E →L[ℂ] E} {b' : E →L[ℂ] E} (ha' : ValA Y Ω a')
    (hb' : b' ∈ Y false) : ∃ κ : ℂ, ∀ x, Cen Y Ω true x → ∀ y : Fin k → E →L[ℂ] E, (∀ i, Cen Y Ω true (y i)) →
      ⟪WW Ω k a' y b', ZT Ω T s x a k⟫_ℂ = κ * ∏ i, ⟪y i Ω, x Ω⟫_ℂ := by
  obtain ⟨κ, hκ⟩ := hT.hform (val_s hs k) ha' ha hb'
  refine ⟨κ - (∏ i, ⟪a' i Ω, s Ω⟫_ℂ) * ⟪b' Ω, T (a Ω)⟫_ℂ, fun x hx y hy => ?_⟩
  have h1 := hκ x hx y hy
  rw [WW_pow] at h1
  have h2 : ⟪WW Ω k a' y b', ((s * x) ^ k) (T (a Ω))⟫_ℂ =
      ((∏ i, ⟪a' i Ω, s Ω⟫_ℂ) * ⟪b' Ω, T (a Ω)⟫_ℂ) * ∏ i, ⟪y i Ω, x Ω⟫_ℂ := by
    refine hT.vac_ind h ha (P := fun ξ => ⟪WW Ω k a' y b', ((s * x) ^ k) ξ⟫_ℂ =
      ((∏ i, ⟪a' i Ω, s Ω⟫_ℂ) * ⟪b' Ω, ξ⟫_ℂ) * ∏ i, ⟪y i Ω, x Ω⟫_ℂ)
      (isClosed_eq (by fun_prop) (by fun_prop)) fun b hb => ?_
    rw [← WW_pow]
    exact WW_gram h.hΩ h.hfree hb' hb k _ _ _ _ ha' (val_s hs k) hy (fun _ => hx)
  rw [ZT, inner_sub_right, h1, h2]; ring

/-- A letter `u ∈ D` in front acts by its two-norm. -/
private lemma ZT_fac (hT : TT Y Ω T) (h : Ctx Y L B Ω) (hs : Cen Y Ω false s) (hx : Cen Y Ω true x)
    {a u : E →L[ℂ] E} (ha : a ∈ Y false) (hu : u ∈ Y true) (j k : ℕ) :
    ⟪u (ZT Ω T s x a j), u (ZT Ω T s x a k)⟫_ℂ = ⟪u Ω, u Ω⟫_ℂ * ⟪ZT Ω T s x a j, ZT Ω T s x a k⟫_ℂ := by
  have huu : star u * u ∈ Y true := mul_mem (star_mem hu) hu
  have hz : Cen Y Ω true (cn Ω (star u * u)) := cn_cen h.hΩ huu
  have hzs : star (cn Ω (star u * u)) = cn Ω (star u * u) := by
    have e : starRingEnd ℂ ⟪Ω, (star u * u) Ω⟫_ℂ = ⟪Ω, (star u * u) Ω⟫_ℂ := by
      rw [inner_conj_symm, adjL, star_mul, star_star]
    rw [cn, star_sub, star_smul, star_one, star_mul, star_star]
    congr 2
  have e1 : ∀ ξ η : E, ⟪u ξ, u η⟫_ℂ = ⟪ξ, cn Ω (star u * u) η⟫_ℂ + ⟪u Ω, u Ω⟫_ℂ * ⟪ξ, η⟫_ℂ := by
    intro ξ η
    rw [adjL, adjL u Ω]
    simp only [cn, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, one_apply_eq_self,
      inner_sub_right, inner_smul_right, mul_apply_eq_comp]
    ring
  rw [e1]
  have h1 : ⟪ZT Ω T s x a j, cn Ω (star u * u) (ZT Ω T s x a k)⟫_ℂ = 0 := by
    by_cases hjk : j = k + 1
    · rw [adjR, hzs]
      exact Lv_orth h (by omega) (ZT_lv' hT h hs hx ha hz j) (ZT_lv hT h hs hx ha k)
    · exact Lv_orth h hjk (ZT_lv hT h hs hx ha j) (ZT_lv' hT h hs hx ha hz k)
  rw [h1, zero_add]

private lemma one_inner (hx1 : ‖x Ω‖ = 1) : ⟪x Ω, x Ω⟫_ℂ = 1 := by rw [insq, hx1]; norm_num

private lemma ZT_norm_le (hT : TT Y Ω T) (h : Ctx Y L B Ω) (hs : Cen Y Ω false s) (hx : Cen Y Ω true x)
    (hx1 : ‖x Ω‖ = 1) {y : E →L[ℂ] E} (hy : Cen Y Ω true y) (hy1 : ‖y Ω‖ = 1)
    {a : E →L[ℂ] E} (ha : a ∈ Y false) (k : ℕ) : ‖ZT Ω T s x a k‖ ≤ ‖ZT Ω T s y a k‖ := by
  let ι := {p : (Fin k → E →L[ℂ] E) × (E →L[ℂ] E) // ValA Y Ω p.1 ∧ p.2 ∈ Y false}
  let v : (E →L[ℂ] E) → ι → E := fun x p => WW Ω k p.1.1 (fun _ => x) p.1.2
  set M := (Submodule.span ℂ (Set.range (v x))).topologicalClosure with hM
  have hMc : IsClosed (M : Set E) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace M := hMc.completeSpace_coe
  have hvM : ∀ p, v x p ∈ M := fun p => Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨p, rfl⟩)
  -- slices of `M`
  have sl : ∀ (p : ι) (w : Fin k → E →L[ℂ] E), (∀ i, Cen Y Ω true (w i)) → ∀ m ∈ M,
      ⟪WW Ω k p.1.1 w p.1.2, m⟫_ℂ = (∏ i, ⟪w i Ω, x Ω⟫_ℂ) * ⟪v x p, m⟫_ℂ := by
    intro p w hw m hm
    have h1 : ⟪WW Ω k p.1.1 w p.1.2 - (starRingEnd ℂ) (∏ i, ⟪w i Ω, x Ω⟫_ℂ) • v x p, m⟫_ℂ = 0 := by
      refine perp_cl ?_ hm
      rintro _ ⟨q, rfl⟩
      rw [inner_sub_left, inner_smul_left, Complex.conj_conj]
      simp only [v]
      rw [WW_gram h.hΩ h.hfree p.2.2 q.2.2 k _ _ _ _ p.2.1 q.2.1 hw (fun _ => hx),
        WW_gram h.hΩ h.hfree p.2.2 q.2.2 k _ _ _ _ p.2.1 q.2.1 (fun _ => hx) (fun _ => hx)]
      simp only [one_inner hx1, Finset.prod_const_one]
      ring
    rw [inner_sub_left, inner_smul_left, Complex.conj_conj, sub_eq_zero] at h1
    exact h1
  have hmem : ZT Ω T s x a k ∈ M := by
    have hp : M.starProjection (ZT Ω T s x a k) ∈ M := Submodule.starProjection_apply_mem _ _
    have h1 : ZT Ω T s x a k - M.starProjection (ZT Ω T s x a k) = 0 := by
      refine zero_of_perp h fun l ξ hξ => ?_
      by_cases hlk : l = k
      · subst hlk
        obtain ⟨a', d', b', ha', hd', hb', rfl⟩ := hξ
        obtain ⟨κ, hκ⟩ := ZT_form hT h hs ha ha' hb'
        have h2 := sl ⟨(a', b'), ha', hb'⟩ d' hd' _ hp
        have h3 : ⟪v x ⟨(a', b'), ha', hb'⟩, ZT Ω T s x a l - M.starProjection (ZT Ω T s x a l)⟫_ℂ = 0 :=
          inner_eq_zero_symm.mp (Submodule.starProjection_inner_eq_zero _ _ (hvM _))
        rw [inner_sub_right, sub_eq_zero] at h3
        have h4 := hκ x hx (fun _ => x) (fun _ => hx)
        simp only [one_inner hx1, Finset.prod_const_one, mul_one] at h4
        rw [inner_sub_right, hκ x hx d' hd', h2, ← h3]
        simp only [v]
        rw [h4]; ring
      · rw [inner_sub_right, ZT_lv hT h hs hx ha k l hlk ξ hξ, zero_sub, neg_eq_zero]
        refine perp_cl ?_ hp
        rintro _ ⟨q, rfl⟩
        exact Sk_orth h hlk hξ ⟨_, _, _, q.2.1, fun _ => hx, q.2.2, rfl⟩
    rw [sub_eq_zero.mp h1]; exact hp
  have hbd : ∀ w ∈ M, ‖⟪w, ZT Ω T s x a k⟫_ℂ‖ ≤ ‖w‖ * ‖ZT Ω T s y a k‖ := by
    intro w hw
    have hcl : IsClosed {w : E | ‖⟪w, ZT Ω T s x a k⟫_ℂ‖ ≤ ‖w‖ * ‖ZT Ω T s y a k‖} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have hw' : w ∈ closure (Submodule.span ℂ (Set.range (v x)) : Set E) := hw
    refine hcl.closure_subset_iff.mpr ?_ hw'
    intro w hw
    obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hw
    have e1 : ⟪c.sum fun i a => a • v x i, ZT Ω T s x a k⟫_ℂ = ⟪c.sum fun i a => a • v y i, ZT Ω T s y a k⟫_ℂ := by
      simp only [Finsupp.sum, sum_inner, inner_smul_left]
      refine Finset.sum_congr rfl fun p _ => ?_
      congr 1
      obtain ⟨κ, hκ⟩ := ZT_form hT h hs ha p.2.1 p.2.2
      simp only [v]
      rw [hκ x hx _ (fun _ => hx), hκ y hy _ (fun _ => hy)]
      simp only [one_inner hx1, one_inner hy1]
    have e2 : ‖c.sum fun i a => a • v x i‖ = ‖c.sum fun i a => a • v y i‖ := by
      have e3 : ⟪c.sum fun i a => a • v x i, c.sum fun i a => a • v x i⟫_ℂ =
          ⟪c.sum fun i a => a • v y i, c.sum fun i a => a • v y i⟫_ℂ := by
        simp only [Finsupp.sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
        refine Finset.sum_congr rfl fun p _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun q _ => ?_
        congr 1
        simp only [v]
        rw [WW_gram h.hΩ h.hfree q.2.2 p.2.2 k _ _ _ _ q.2.1 p.2.1 (fun _ => hx) (fun _ => hx),
          WW_gram h.hΩ h.hfree q.2.2 p.2.2 k _ _ _ _ q.2.1 p.2.1 (fun _ => hy) (fun _ => hy)]
        simp only [one_inner hx1, one_inner hy1]
      rw [insq, insq] at e3
      have e4 : ‖c.sum fun i a => a • v x i‖ ^ 2 = ‖c.sum fun i a => a • v y i‖ ^ 2 := by exact_mod_cast e3
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp e4
    change ‖⟪c.sum fun i a => a • v x i, ZT Ω T s x a k⟫_ℂ‖ ≤ ‖c.sum fun i a => a • v x i‖ * _
    rw [e1, e2]
    exact norm_inner_le_norm _ _
  have h1 := hbd _ hmem
  rw [insq, Complex.norm_real, Real.norm_of_nonneg (by positivity), pow_two] at h1
  by_cases h0 : ‖ZT Ω T s x a k‖ = 0
  · rw [h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_left h1 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

private lemma comm_eq (hT : TT Y Ω T) {u a : E →L[ℂ] E} (hu : u ∈ Y true) (k : ℕ) :
    (T * (u * (s * x) ^ k) - u * (s * x) ^ k * T) (a Ω) = u (ZT Ω T s x a k) := by
  have e : T (u (((s * x) ^ k) (a Ω))) = u (T (((s * x) ^ k) (a Ω))) := by
    rw [← mul_apply_eq_comp, hT.hD u hu]; rfl
  rw [ZT, map_sub, ← e]; rfl

private lemma fin1 (hT : TT Y Ω T) (h : Ctx Y L B Ω) (hs : Cen Y Ω false s) {a u v x y : E →L[ℂ] E}
    (ha : a ∈ Y false) (hu : u ∈ Y true) (hv : v ∈ Y true) (hx : Cen Y Ω true x) (hy : Cen Y Ω true y)
    (hx1 : ‖x Ω‖ = 1) (hy1 : ‖y Ω‖ = 1) (k : ℕ) :
    ‖(T * (u * (s * x) ^ k) - u * (s * x) ^ k * T) (a Ω)‖ * ‖v Ω‖ =
      ‖(T * (v * (s * y) ^ k) - v * (s * y) ^ k * T) (a Ω)‖ * ‖u Ω‖ := by
  rw [comm_eq hT hu, comm_eq hT hv]
  have key : ∀ {u x : E →L[ℂ] E}, u ∈ Y true → Cen Y Ω true x → ‖u (ZT Ω T s x a k)‖ = ‖u Ω‖ * ‖ZT Ω T s x a k‖ := by
    intro u x hu hx
    have h1 := ZT_fac hT h hs hx ha hu k k
    rw [insq, insq, insq] at h1
    have h2 : ‖u (ZT Ω T s x a k)‖ ^ 2 = (‖u Ω‖ * ‖ZT Ω T s x a k‖) ^ 2 := by
      rw [mul_pow]; exact_mod_cast h1
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2
  rw [key hu hx, key hv hy, le_antisymm (ZT_norm_le hT h hs hx hx1 hy hy1 ha k)
    (ZT_norm_le hT h hs hy hy1 hx hx1 ha k)]
  ring

private lemma fin2 (hT : TT Y Ω T) (h : Ctx Y L B Ω) (hs : Cen Y Ω false s) {a u x : E →L[ℂ] E}
    (ha : a ∈ Y false) (hu : u ∈ Y true) (hx : Cen Y Ω true x) {j k : ℕ} (hjk : j ≠ k) :
    ⟪(T * (u * (s * x) ^ j) - u * (s * x) ^ j * T) (a Ω), (T * (u * (s * x) ^ k) - u * (s * x) ^ k * T) (a Ω)⟫_ℂ = 0 := by
  rw [comm_eq hT hu, comm_eq hT hu, ZT_fac hT h hs hx ha hu,
    Lv_orth h hjk (ZT_lv hT h hs hx ha j) (ZT_lv hT h hs hx ha k), mul_zero]


private lemma mkTT (h : Ctx Y L B Ω) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (hF : Monotone F)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) (hFB : ∀ x, x ∈ B ↔ ∃ j, x ∈ F j)
    {T : E →L[ℂ] E} (hTD : ∀ x ∈ Y true, T * x = x * T) (hT : ∀ v, Un B v → VV Y Ω v * T = T * VV Y Ω v) :
    TT Y Ω T :=
  ⟨hTD, fun hkl _ _ _ _ _ _ ha ha' hb hb' hx hy => level_D h F hF hFm hFB hT hkl ha ha' hb hb' hx hy,
    fun ha ha' hb hb' => form_D h F hF hFm hFB hT ha ha' hb hb'⟩

private def Bun (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (hF : Monotone F) : StarSubalgebra ℂ (E →L[ℂ] E) where
  carrier := ⋃ j, (F j : Set (E →L[ℂ] E))
  mul_mem' := by
    intro a b ha hb
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hb
    exact Set.mem_iUnion.mpr ⟨max i j, mul_mem (hF (le_max_left i j) hi) (hF (le_max_right i j) hj)⟩
  one_mem' := Set.mem_iUnion.mpr ⟨0, one_mem _⟩
  add_mem' := by
    intro a b ha hb
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hb
    exact Set.mem_iUnion.mpr ⟨max i j, add_mem (hF (le_max_left i j) hi) (hF (le_max_right i j) hj)⟩
  zero_mem' := Set.mem_iUnion.mpr ⟨0, zero_mem _⟩
  algebraMap_mem' := fun c => Set.mem_iUnion.mpr ⟨0, (F 0).algebraMap_mem c⟩
  star_mem' := by
    intro a ha
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨i, star_mem hi⟩


end Kit
end
end Symmetrization

open Symmetrization in
open scoped InnerProductSpace in
theorem Symmetrization.result : Corner.H1 := by
  intro E _ _ _ L D A F Ω N ε G e s hΩ htr hcyc hL hF hFm hD hA hfree hN hε hG heD hep heτ hcor hsA hss hs2 hs0
  let Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E) := fun c => bif c then D else A
  have h : Ctx Y L (Bun F hF) Ω := by
    refine ⟨hΩ, htr, hcyc, hL, hD, fun l hl hg => hfree l hl hg.1 fun a ha => ⟨fun h1 => ?_, fun h1 => ?_, ?_⟩⟩
    · have h2 := (hg.2 a ha).1; rw [h1] at h2; exact h2
    · have h2 := (hg.2 a ha).1; rw [h1] at h2; exact h2
    · exact (hg.2 a ha).2
  have hFB : ∀ x, x ∈ Bun F hF ↔ ∃ j, x ∈ F j := fun x => Set.mem_iUnion
  obtain ⟨K, hKV, hKH⟩ := symK h F hF hFm hFB G
  have hKD := hull_comm h hG hKH
  have hK1 : TT Y Ω K := mkTT h F hF hFm hFB hKD hKV
  have hK2 : TT Y Ω (star K) := by
    refine mkTT h F hF hFm hFB (fun x hx => ?_) (fun v hv => ?_)
    · have h1 := congrArg star (hKD (star x) (star_mem hx))
      rw [star_mul, star_mul, star_star] at h1; exact h1.symm
    · have h1 := congrArg star (hKV (star v) hv.star)
      rw [star_mul, star_mul, VV_star h (h.UnB hv.star), star_star] at h1; exact h1.symm
  have hsC : Cen Y Ω false s := ⟨hsA, hs0⟩
  refine ⟨K, hKD, hull_corner h hε hG heD hcor hKH, hull_entry h hsA hKH, fun T hT => ?_⟩
  have hTT : TT Y Ω T := by rcases hT with rfl | rfl <;> assumption
  refine ⟨fun a ha => hTT.vac h ha, fun k a ha u hu v hv x hx y hy hx1 hy1 hx0 hy0 => ?_,
    fun j k hjk a ha u hu x hx hx1 hx0 => ?_⟩
  · exact fin1 hTT h hsC ha hu hv ⟨hx, hx0⟩ ⟨hy, hy0⟩ hx1 hy1 k
  · exact fin2 hTT h hsC ha hu ⟨hx, hx0⟩ hjk

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4e3f2ae8e5cd6433495f0b70baf278e8c8eb6c04/proofs/mo-478297.R1.H2.R1.H4.R1.H4.R1.H1.R1.H2.lean
/-!
Full columns from a small corner of a free product.
1. `center_triv`: the relative commutant of the hyperfinite factor `D` in the free product is trivial.
2. `compare`: comparison of projections in a factor, from an extreme point of a weakly compact set.
3. `amplified_comm_bound_of_cyclic`, `dist_of_amp`: Christensen's cyclic vector bound (noncommutative little
   Grothendieck inequality), here for an operator that lives on a cyclic part of the space.
4. `columns`: matrix units of `D` move the estimate from the corner `e` to the full column.
-/


namespace Columns

open Compression (isCompact_closedBall_wot)
open scoped InnerProductSpace ComplexOrder BigOperators
open Complex ContinuousLinearMap
noncomputable section
section Groth

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

omit [CompleteSpace K] in
private lemma groth_parallelogram (a b : E) :
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have := parallelogram_law_with_norm ℂ a b
  nlinarith

private lemma groth_fourth (x h : K →L[ℂ] K) (hx : IsSelfAdjoint x) (hh : IsSelfAdjoint h) :
    (x + h) * (x + h) * ((x + h) * (x + h)) + (x - h) * (x - h) * ((x - h) * (x - h)) ≤
      (2 : ℕ) • (x * x * (x * x) + h * h * (h * h) + x * x * (h * h) + h * h * (x * x) +
        (2 : ℕ) • (x * (h * h) * x) + (2 : ℕ) • (h * (x * x) * h)) := by
  have hpos : 0 ≤ star (h * x - x * h) * (h * x - x * h) := star_mul_self_nonneg _
  rw [star_sub, star_mul, star_mul, hx.star_eq, hh.star_eq] at hpos
  rw [← sub_nonneg]
  have heq : (2 : ℕ) • (x * x * (x * x) + h * h * (h * h) + x * x * (h * h) + h * h * (x * x) +
        (2 : ℕ) • (x * (h * h) * x) + (2 : ℕ) • (h * (x * x) * h)) -
      ((x + h) * (x + h) * ((x + h) * (x + h)) + (x - h) * (x - h) * ((x - h) * (x - h))) =
      (2 : ℕ) • ((x * h - h * x) * (h * x - x * h)) := by
    noncomm_ring
  rw [heq]
  exact nsmul_nonneg hpos 2

private lemma groth_signs (M : StarSubalgebra ℂ (K →L[ℂ] K)) (u : (K →L[ℂ] K) →L[ℂ] E) :
    ∀ (n : ℕ) (h : Fin n → K →L[ℂ] K), (∀ j, h j ∈ M) → (∀ j, IsSelfAdjoint (h j)) →
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → K →L[ℂ] K), 0 < Fintype.card ι ∧
      (∀ i, x i ∈ M) ∧ (∀ i, IsSelfAdjoint (x i)) ∧
      ∑ i, ‖u (x i)‖ ^ 2 = (Fintype.card ι : ℝ) * ∑ j, ‖u (h j)‖ ^ 2 ∧
      (∀ a : K →L[ℂ] K, ∑ i, x i * a * x i = Fintype.card ι • ∑ j, h j * a * h j) ∧
      ∑ i, x i * x i * (x i * x i) ≤ Fintype.card ι •
        ((∑ j, h j * h j) * (∑ j, h j * h j) +
          (2 : ℕ) • ∑ j, h j * (∑ k, h k * h k) * h j) := by
  intro n
  induction n with
  | zero =>
    intro h _ _
    refine ⟨Unit, inferInstance, fun _ => 0, by simp, fun _ => M.zero_mem,
      fun _ => IsSelfAdjoint.zero _, by simp, by simp, by simp⟩
  | succ n ih =>
    intro h hM hsa
    obtain ⟨ι, inst, x, hcard, hxM, hxsa, hu, hq, h4⟩ :=
      ih (fun j => h j.castSucc) (fun j => hM _) (fun j => hsa _)
    set g := h (Fin.last n) with hg
    set S := ∑ j : Fin n, h j.castSucc * h j.castSucc with hS
    set N := Fintype.card ι with hN
    have hgsa : IsSelfAdjoint g := hsa _
    have hx2 : ∑ i, x i * x i = N • S := by
      have := hq 1
      simpa using this
    refine ⟨ι ⊕ ι, inferInstance, Sum.elim (fun i => x i + g) (fun i => x i - g), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Fintype.card_sum]; omega
    · rintro (i | i)
      · exact add_mem (hxM i) (hM _)
      · exact sub_mem (hxM i) (hM _)
    · rintro (i | i)
      · exact (hxsa i).add hgsa
      · exact (hxsa i).sub hgsa
    · rw [Fintype.sum_sum_type, Fin.sum_univ_castSucc, ← Finset.sum_add_distrib, Fintype.card_sum]
      simp only [Sum.elim_inl, Sum.elim_inr, map_add, map_sub, groth_parallelogram]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hu, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      push_cast
      ring
    · intro a
      rw [Fintype.sum_sum_type, Fin.sum_univ_castSucc, ← Finset.sum_add_distrib, Fintype.card_sum]
      simp only [Sum.elim_inl, Sum.elim_inr]
      have ht : ∀ i, (x i + g) * a * (x i + g) + (x i - g) * a * (x i - g) =
          (2 : ℕ) • (x i * a * x i) + (2 : ℕ) • (g * a * g) := fun i => by noncomm_ring
      simp only [ht]
      rw [Finset.sum_add_distrib, ← Finset.smul_sum, hq a, Finset.sum_const, Finset.card_univ]
      simp only [← hN, ← hg]
      module
    · rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, Fintype.card_sum]
      simp only [Sum.elim_inl, Sum.elim_inr]
      refine (Finset.sum_le_sum fun i _ => groth_fourth (x i) g (hxsa i) hgsa).trans ?_
      have hmid : ∑ i, x i * (g * g) * x i = N • ∑ j : Fin n, h j.castSucc * (g * g) * h j.castSucc :=
        hq (g * g)
      have hL : ∑ i, (2 : ℕ) • (x i * x i * (x i * x i) + g * g * (g * g) + x i * x i * (g * g) +
            g * g * (x i * x i) + (2 : ℕ) • (x i * (g * g) * x i) +
            (2 : ℕ) • (g * (x i * x i) * g)) =
          (2 : ℕ) • (∑ i, x i * x i * (x i * x i)) + (2 : ℕ) • (N • (g * g * (g * g)) +
            N • (S * (g * g)) + N • (g * g * S) +
            (2 : ℕ) • (N • ∑ j : Fin n, h j.castSucc * (g * g) * h j.castSucc) +
            (2 : ℕ) • (N • (g * S * g))) := by
        rw [← Finset.smul_sum]
        simp only [Finset.sum_add_distrib, ← Finset.smul_sum, hmid, ← Finset.sum_mul,
          ← Finset.mul_sum, hx2, Finset.sum_const, Finset.card_univ]
        rw [← hN]
        simp only [smul_mul_assoc, mul_smul_comm]
        module
      rw [hL]
      have hR : (N + N) • ((∑ j : Fin (n + 1), h j * h j) * (∑ j : Fin (n + 1), h j * h j) +
            (2 : ℕ) • ∑ j : Fin (n + 1), h j * (∑ k : Fin (n + 1), h k * h k) * h j) =
          (2 : ℕ) • (N • (S * S + (2 : ℕ) • ∑ j : Fin n, h j.castSucc * S * h j.castSucc)) +
          (2 : ℕ) • (N • (g * g * (g * g)) +
            N • (S * (g * g)) + N • (g * g * S) +
            (2 : ℕ) • (N • ∑ j : Fin n, h j.castSucc * (g * g) * h j.castSucc) +
            (2 : ℕ) • (N • (g * S * g))) + (4 * N) • (g * g * (g * g)) := by
        simp only [Fin.sum_univ_castSucc, ← hS, ← hg, mul_add, add_mul, Finset.sum_add_distrib]
        have : g * (g * g) * g = g * g * (g * g) := by noncomm_ring
        rw [this]
        module
      rw [hR]
      have hg4 : 0 ≤ g * g * (g * g) := by
        have := star_mul_self_nonneg (g * g)
        rwa [star_mul, hgsa.star_eq] at this
      have h5 := nsmul_le_nsmul_right h4 2
      have h6 := nsmul_nonneg hg4 (4 * N)
      calc _ ≤ _ := add_le_add_left h5 _
        _ ≤ _ := le_add_of_nonneg_right h6

private lemma groth_norm_fourth {n : ℕ} (h : Fin n → K →L[ℂ] K) (hsa : ∀ j, IsSelfAdjoint (h j)) :
    ‖(∑ j, h j * h j) * (∑ j, h j * h j) + (2 : ℕ) • ∑ j, h j * (∑ k, h k * h k) * h j‖ ≤
      3 * ‖∑ j, h j * h j‖ ^ 2 := by
  set S := ∑ j, h j * h j with hS
  have hsq : ∀ j, 0 ≤ h j * h j := fun j => by
    have := star_mul_self_nonneg (h j)
    rwa [(hsa j).star_eq] at this
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => hsq j
  have hSle : S ≤ algebraMap ℝ (K →L[ℂ] K) ‖S‖ :=
    IsSelfAdjoint.le_algebraMap_norm_self (IsSelfAdjoint.of_nonneg hS0)
  have h1 : 0 ≤ ∑ j, h j * S * h j := Finset.sum_nonneg fun j _ => by
    have := star_left_conjugate_nonneg hS0 (h j)
    rwa [(hsa j).star_eq] at this
  have h2 : ∑ j, h j * S * h j ≤ ‖S‖ • S := by
    rw [hS, Finset.smul_sum]
    apply Finset.sum_le_sum
    intro j _
    have := star_left_conjugate_le_conjugate hSle (h j)
    rw [(hsa j).star_eq] at this
    refine this.trans (le_of_eq ?_)
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc]
  have h3 : ‖∑ j, h j * S * h j‖ ≤ ‖S‖ ^ 2 := by
    refine (CStarAlgebra.norm_le_norm_of_nonneg_of_le h1 h2).trans ?_
    rw [norm_smul, norm_norm, sq]
  have h4 : ‖S * S‖ ≤ ‖S‖ ^ 2 := by rw [sq]; exact norm_mul_le _ _
  have h5 : ‖(2 : ℕ) • ∑ j, h j * S * h j‖ ≤ 2 * ‖∑ j, h j * S * h j‖ := by
    rw [two_nsmul, two_mul]; exact norm_add_le _ _
  linarith [norm_add_le (S * S) ((2 : ℕ) • ∑ j, h j * S * h j)]

private lemma groth_trunc {x : K →L[ℂ] K} (hx : IsSelfAdjoint x) {s : ℝ} (hs : 0 < s) :
    ∃ f : ℝ → ℝ, ‖cfc f x‖ ≤ Real.sqrt s ∧
      (x - cfc f x) * (x - cfc f x) ≤ (16 * s)⁻¹ • (x * x * (x * x)) := by
  set l := Real.sqrt s with hl
  have hl0 : 0 < l := Real.sqrt_pos.mpr hs
  have hl2 : l ^ 2 = s := Real.sq_sqrt hs.le
  let f : ℝ → ℝ := fun t => max (-l) (min l t)
  have hf : Continuous f := by fun_prop
  refine ⟨f, ?_, ?_⟩
  · apply norm_cfc_le hl0.le
    intro t _
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · have hr : x - cfc f x = cfc (fun t => t - f t) x := by
      rw [cfc_sub (fun t : ℝ => t) f x continuousOn_id hf.continuousOn, cfc_id' ℝ x]
    have hr2 : (x - cfc f x) * (x - cfc f x) = cfc (fun t => (t - f t) * (t - f t)) x := by
      rw [hr]
      exact (cfc_mul (fun t : ℝ => t - f t) (fun t : ℝ => t - f t) x
        (continuous_id.sub hf).continuousOn (continuous_id.sub hf).continuousOn).symm
    have hx2 : x * x = cfc (fun t : ℝ => t * t) x := by
      rw [cfc_mul (fun t : ℝ => t) (fun t : ℝ => t) x continuousOn_id continuousOn_id, cfc_id' ℝ x]
    have hx4 : (16 * s)⁻¹ • (x * x * (x * x)) =
        cfc (fun t : ℝ => (16 * s)⁻¹ • (t * t * (t * t))) x := by
      rw [cfc_smul (16 * s)⁻¹ (fun t : ℝ => t * t * (t * t)) x (by fun_prop),
        cfc_mul (fun t : ℝ => t * t) (fun t : ℝ => t * t) x (by fun_prop) (by fun_prop), ← hx2]
    rw [hr2, hx4]
    apply cfc_mono _ (by fun_prop) (by fun_prop)
    intro t _
    change (t - f t) * (t - f t) ≤ (16 * s)⁻¹ * (t * t * (t * t))
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity), ← hl2]
    have hkey : |t - f t| * (4 * l) ≤ t ^ 2 := by
      by_cases h1 : t ≤ -l
      · have hft : f t = -l := by
          simp only [f]; rw [min_eq_right (by linarith), max_eq_left h1]
        rw [hft, abs_of_nonpos (by linarith)]
        nlinarith [sq_nonneg (t + 2 * l)]
      · by_cases h2 : t ≤ l
        · have hft : f t = t := by
            simp only [f]; rw [min_eq_right h2, max_eq_right (by linarith)]
          rw [hft, sub_self, abs_zero, zero_mul]; positivity
        · have hft : f t = l := by
            simp only [f]; rw [min_eq_left (by linarith), max_eq_right (by linarith)]
          rw [hft, abs_of_nonneg (by linarith)]
          nlinarith [sq_nonneg (t - 2 * l)]
    have hk2 := mul_self_le_mul_self (by positivity) hkey
    have habs : |t - f t| * |t - f t| = (t - f t) * (t - f t) := abs_mul_abs_self _
    calc (t - f t) * (t - f t) * (16 * l ^ 2)
        = |t - f t| * (4 * l) * (|t - f t| * (4 * l)) := by rw [← habs]; ring
      _ ≤ t ^ 2 * t ^ 2 := hk2
      _ = t * t * (t * t) := by ring

/-- `C` is an admissible constant for `u` on `M`. -/
private def GrothAdm (M : StarSubalgebra ℂ (K →L[ℂ] K)) (u : (K →L[ℂ] K) →L[ℂ] E) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (h : Fin n → K →L[ℂ] K), (∀ j, h j ∈ M) → (∀ j, IsSelfAdjoint (h j)) →
    ∑ j, ‖u (h j)‖ ^ 2 ≤ C * ‖∑ j, h j * h j‖

private lemma groth_improve {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    (hcfc : ∀ x ∈ M, ∀ f : ℝ → ℝ, cfc f x ∈ M)
    {u : (K →L[ℂ] K) →L[ℂ] E} {B : ℝ} (hB : 0 ≤ B) (hu : ∀ x ∈ M, ‖u x‖ ≤ B * ‖x‖)
    {C : ℝ} (hC : 0 ≤ C) (hadm : GrothAdm M u C) :
    GrothAdm M u (2 * B ^ 2 + 3 / 8 * C) := by
  intro n h hM hsa
  by_cases hS0 : ‖∑ j, h j * h j‖ = 0
  · have := hadm n h hM hsa
    rw [hS0, mul_zero] at this ⊢
    exact this
  obtain ⟨ι, inst, x, hcard, hxM, hxsa, hux, -, h4⟩ := groth_signs M u n h hM hsa
  have hN4 := groth_norm_fourth h hsa
  set s := ‖∑ j, h j * h j‖ with hs
  have hspos : 0 < s := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hS0)
  set N := Fintype.card ι
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hcard
  choose f hf1 hf2 using fun i => groth_trunc (hxsa i) hspos
  let y : ι → K →L[ℂ] K := fun i => cfc (f i) (x i)
  let r : ι → K →L[ℂ] K := fun i => x i - y i
  have hyM : ∀ i, y i ∈ M := fun i => hcfc _ (hxM i) _
  have hrM : ∀ i, r i ∈ M := fun i => sub_mem (hxM i) (hyM i)
  have hysa : ∀ i, IsSelfAdjoint (y i) := fun i => IsSelfAdjoint.cfc
  have hrsa : ∀ i, IsSelfAdjoint (r i) := fun i => (hxsa i).sub (hysa i)
  have hy2 : ∀ i, ‖u (y i)‖ ^ 2 ≤ B ^ 2 * s := fun i => by
    have h1 : ‖u (y i)‖ ≤ B * Real.sqrt s :=
      (hu _ (hyM i)).trans (mul_le_mul_of_nonneg_left (hf1 i) hB)
    calc ‖u (y i)‖ ^ 2 ≤ (B * Real.sqrt s) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = B ^ 2 * s := by rw [mul_pow, Real.sq_sqrt hspos.le]
  have hx2 : ∀ i, ‖u (x i)‖ ^ 2 ≤ 2 * (B ^ 2 * s) + 2 * ‖u (r i)‖ ^ 2 := fun i => by
    have h1 : u (x i) = u (y i) + u (r i) := by rw [← map_add]; congr 1; simp [r]
    have h2 := groth_parallelogram (u (y i)) (u (r i))
    rw [h1]
    nlinarith [hy2 i, sq_nonneg ‖u (y i) - u (r i)‖]
  have hrr0 : 0 ≤ ∑ i, r i * r i := Finset.sum_nonneg fun i _ => by
    have := star_mul_self_nonneg (r i)
    rwa [(hrsa i).star_eq] at this
  have hrr : ‖∑ i, r i * r i‖ ≤ (16 * s)⁻¹ * (N * (3 * s ^ 2)) := by
    have h1 : ∑ i, r i * r i ≤ (16 * s)⁻¹ • ∑ i, x i * x i * (x i * x i) := by
      rw [Finset.smul_sum]; exact Finset.sum_le_sum fun i _ => hf2 i
    have h2 := h1.trans (smul_le_smul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ (16 * s)⁻¹))
    refine (CStarAlgebra.norm_le_norm_of_nonneg_of_le hrr0 h2).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (16 * s)⁻¹)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (norm_nsmul_le).trans ?_
    exact mul_le_mul_of_nonneg_left hN4 hNpos.le
  have hur : ∑ i, ‖u (r i)‖ ^ 2 ≤ C * ‖∑ i, r i * r i‖ := by
    let e := Fintype.equivFin ι
    have := hadm N (fun j => r (e.symm j)) (fun j => hrM _) (fun j => hrsa _)
    rw [e.symm.sum_comp (fun i => ‖u (r i)‖ ^ 2), e.symm.sum_comp (fun i => r i * r i)] at this
    exact this
  have hsum : (N : ℝ) * ∑ j, ‖u (h j)‖ ^ 2 ≤ N * ((2 * B ^ 2 + 3 / 8 * C) * s) := by
    rw [← hux]
    calc ∑ i, ‖u (x i)‖ ^ 2 ≤ ∑ i, (2 * (B ^ 2 * s) + 2 * ‖u (r i)‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => hx2 i
      _ = N * (2 * (B ^ 2 * s)) + 2 * ∑ i, ‖u (r i)‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            Finset.mul_sum]
      _ ≤ N * (2 * (B ^ 2 * s)) + 2 * (C * ((16 * s)⁻¹ * (N * (3 * s ^ 2)))) := by
          have := hur.trans (mul_le_mul_of_nonneg_left hrr hC)
          linarith
      _ = N * ((2 * B ^ 2 + 3 / 8 * C) * s) := by field_simp; ring
  exact le_of_mul_le_mul_left hsum hNpos

private lemma groth_four {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    (hcfc : ∀ x ∈ M, ∀ f : ℝ → ℝ, cfc f x ∈ M)
    {u : (K →L[ℂ] K) →L[ℂ] E} {B : ℝ} (hB : 0 ≤ B) (hu : ∀ x ∈ M, ‖u x‖ ≤ B * ‖x‖)
    {C : ℝ} (hC : 0 ≤ C) (hadm : GrothAdm M u C) : GrothAdm M u (4 * B ^ 2) := by
  have hiter : ∀ k : ℕ, GrothAdm M u (4 * B ^ 2 + (3 / 8 : ℝ) ^ k * C) := by
    intro k
    induction k with
    | zero =>
      intro n h hM hsa
      refine (hadm n h hM hsa).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      nlinarith [sq_nonneg B]
    | succ k ih =>
      intro n h hM hsa
      refine (groth_improve hcfc hB hu (by positivity) ih n h hM hsa).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [pow_succ (3 / 8 : ℝ) k]
      nlinarith [sq_nonneg B]
  intro n h hM hsa
  have hlim : Filter.Tendsto (fun k : ℕ => (4 * B ^ 2 + (3 / 8 : ℝ) ^ k * C) * ‖∑ j, h j * h j‖)
      Filter.atTop (nhds ((4 * B ^ 2 + 0 * C) * ‖∑ j, h j * h j‖)) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const C).const_add
      _).mul_const _
  have := ge_of_tendsto' hlim (fun k => hiter k n h hM hsa)
  simpa using this

private lemma groth_functional {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    (φ : (K →L[ℂ] K) →L[ℂ] ℂ) {B : ℝ} (hB : 0 ≤ B) (hφ : ∀ x ∈ M, ‖φ x‖ ≤ B * ‖x‖)
    (n : ℕ) (h : Fin n → K →L[ℂ] K) (hM : ∀ j, h j ∈ M) (hsa : ∀ j, IsSelfAdjoint (h j)) :
    ∑ j, ‖φ (h j)‖ ^ 2 ≤ B ^ 2 * ‖∑ j, h j * h j‖ := by
  set L := ∑ j, ‖φ (h j)‖ ^ 2 with hL
  set S := ∑ j, h j * h j with hS
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun j _ => sq_nonneg _
  let z : K →L[ℂ] K := ∑ j, (starRingEnd ℂ (φ (h j))) • h j
  have hzM : z ∈ M := sum_mem fun j _ => M.smul_mem (hM j) _
  have hφz : φ z = (L : ℂ) := by
    simp only [z, map_sum, map_smul, smul_eq_mul, hL, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hrow : ∀ ξ : K, ∑ j, ‖h j ξ‖ ^ 2 ≤ ‖S‖ * ‖ξ‖ ^ 2 := by
    intro ξ
    have h1 : ∑ j, ‖h j ξ‖ ^ 2 = (⟪S ξ, ξ⟫_ℂ).re := by
      rw [hS, _root_.sum_apply, sum_inner, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hadj : ContinuousLinearMap.adjoint (h j) = h j := hsa j
      have h2 : ⟪(h j * h j) ξ, ξ⟫_ℂ = ⟪h j ξ, h j ξ⟫_ℂ := by
        change ⟪h j (h j ξ), ξ⟫_ℂ = _
        conv_lhs => rw [← hadj]
        rw [adjoint_inner_left, hadj]
      rw [h2, inner_self_eq_norm_sq_to_K]
      change _ = (((‖h j ξ‖ : ℝ) : ℂ) ^ 2).re
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [h1]
    calc (⟪S ξ, ξ⟫_ℂ).re ≤ ‖⟪S ξ, ξ⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖S ξ‖ * ‖ξ‖ := norm_inner_le_norm _ _
      _ ≤ ‖S‖ * ‖ξ‖ * ‖ξ‖ := mul_le_mul_of_nonneg_right (S.le_opNorm ξ) (norm_nonneg _)
      _ = ‖S‖ * ‖ξ‖ ^ 2 := by ring
  have hz : ‖z‖ ≤ Real.sqrt (L * ‖S‖) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro ξ
    have h1 : ‖z ξ‖ ≤ ∑ j, ‖φ (h j)‖ * ‖h j ξ‖ := by
      simp only [z, _root_.sum_apply]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      apply Finset.sum_congr rfl
      intro j _
      change ‖(starRingEnd ℂ (φ (h j))) • (h j ξ)‖ = _
      rw [norm_smul, RCLike.norm_conj]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖φ (h j)‖) (fun j => ‖h j ξ‖)
    have h3 : ‖z ξ‖ ^ 2 ≤ L * ‖S‖ * ‖ξ‖ ^ 2 := by
      calc ‖z ξ‖ ^ 2 ≤ (∑ j, ‖φ (h j)‖ * ‖h j ξ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ L * ∑ j, ‖h j ξ‖ ^ 2 := h2
        _ ≤ L * (‖S‖ * ‖ξ‖ ^ 2) := mul_le_mul_of_nonneg_left (hrow ξ) hL0
        _ = _ := by ring
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hL0 (norm_nonneg _))]
    exact h3
  have hfin : L ≤ B * Real.sqrt (L * ‖S‖) := by
    have h1 := (hφ z hzM).trans (mul_le_mul_of_nonneg_left hz hB)
    rwa [hφz, Complex.norm_real, Real.norm_of_nonneg hL0] at h1
  have hsq : L ^ 2 ≤ B ^ 2 * (L * ‖S‖) := by
    calc L ^ 2 ≤ (B * Real.sqrt (L * ‖S‖)) ^ 2 := pow_le_pow_left₀ hL0 hfin 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt (mul_nonneg hL0 (norm_nonneg _))]
  rcases hL0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have : L * L ≤ L * (B ^ 2 * ‖S‖) := by nlinarith
    exact le_of_mul_le_mul_left this h0

private lemma groth_finite [FiniteDimensional ℂ E] {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    {u : (K →L[ℂ] K) →L[ℂ] E} {B : ℝ} (hB : 0 ≤ B) (hu : ∀ x ∈ M, ‖u x‖ ≤ B * ‖x‖) :
    GrothAdm M u (Module.finrank ℂ E * B ^ 2) := by
  intro n h hM hsa
  let b := stdOrthonormalBasis ℂ E
  have hb : ∀ i, ∑ j, ‖⟪b i, u (h j)⟫_ℂ‖ ^ 2 ≤ B ^ 2 * ‖∑ j, h j * h j‖ := by
    intro i
    refine groth_functional ((innerSL ℂ (b i)).comp u) hB ?_ n h hM hsa
    intro x hx
    change ‖⟪b i, u x⟫_ℂ‖ ≤ _
    refine (norm_inner_le_norm _ _).trans ?_
    rw [b.orthonormal.1 i, one_mul]
    exact hu x hx
  calc ∑ j, ‖u (h j)‖ ^ 2 = ∑ j, ∑ i, ‖⟪b i, u (h j)⟫_ℂ‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ => (b.sum_sq_norm_inner_right (u (h j))).symm
    _ = ∑ i, ∑ j, ‖⟪b i, u (h j)⟫_ℂ‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ _i : Fin (Module.finrank ℂ E), B ^ 2 * ‖∑ j, h j * h j‖ :=
        Finset.sum_le_sum fun i _ => hb i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Self-adjoint noncommutative little Grothendieck inequality with constant `4`. -/
private lemma groth_main {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    (hVNA : Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M)
    (u : (K →L[ℂ] K) →L[ℂ] K) (B : ℝ) (hB : 0 ≤ B) (hu : ∀ x ∈ M, ‖u x‖ ≤ B * ‖x‖)
    (n : ℕ) (h : Fin n → K →L[ℂ] K) (hM : ∀ j, h j ∈ M) (hsa : ∀ j, IsSelfAdjoint (h j)) :
    ∑ j, ‖u (h j)‖ ^ 2 ≤ 4 * B ^ 2 * ‖∑ j, h j * h j‖ := by
  have hcfc : ∀ x ∈ M, ∀ f : ℝ → ℝ, cfc f x ∈ M := by
    intro x hx f
    change cfc f x ∈ (M : Set (K →L[ℂ] K))
    rw [← hVNA]
    intro Z hZ
    exact (Commute.cfc_real (a := x) (b := Z) (hZ x hx) f).eq.symm
  let V : Submodule ℂ K := Submodule.span ℂ (Set.range fun j => u (h j))
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let u' : (K →L[ℂ] K) →L[ℂ] V := V.orthogonalProjectionOnto.comp u
  have hu' : ∀ x ∈ M, ‖u' x‖ ≤ B * ‖x‖ := fun x hx =>
    (V.norm_orthogonalProjectionOnto_apply_le (u x)).trans (hu x hx)
  have heq : ∀ j, ‖u' (h j)‖ = ‖u (h j)‖ := fun j => by
    have hm : u (h j) ∈ V := Submodule.subset_span ⟨j, rfl⟩
    change ‖V.starProjection (u (h j))‖ = _
    rw [Submodule.starProjection_eq_self_iff.mpr hm]
  have := groth_four hcfc hB hu' (by positivity) (groth_finite hB hu') n h hM hsa
  simpa only [heq] using this

end Groth

section SecB

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def diagOp (n : ℕ) (T : H →L[ℂ] H) :
    PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => T.comp (PiLp.proj 2 (fun _ : Fin n => H) i))

private lemma diagOp_apply (n : ℕ) (T : H →L[ℂ] H) (w : PiLp 2 (fun _ : Fin n => H)) (i : Fin n) :
    diagOp n T w i = T (w i) := rfl

private lemma diagOp_adjoint (n : ℕ) (X : H →L[ℂ] H) :
    ContinuousLinearMap.adjoint (diagOp n X) = diagOp n (ContinuousLinearMap.adjoint X) := by
  apply ContinuousLinearMap.ext
  intro w₁
  apply ext_inner_right ℂ
  intro w₂
  rw [adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact (adjoint_inner_left X (w₂ i) (w₁ i)).symm

private lemma diagOp_mul (n : ℕ) (X Y : H →L[ℂ] H) :
    diagOp n (X * Y) = diagOp n X * diagOp n Y := by
  ext w i; rfl

private lemma diagOp_one (n : ℕ) :
    diagOp n (1 : H →L[ℂ] H) = 1 := by
  ext w i; rfl

private lemma isSelfAdjoint_starProjection_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (L : Submodule ℂ E) [L.HasOrthogonalProjection] :
    IsSelfAdjoint L.starProjection := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  exact Submodule.inner_starProjection_left_eq_right L x y

private lemma isStarProjection_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (L : Submodule ℂ E) [L.HasOrthogonalProjection] :
    IsStarProjection L.starProjection :=
  ⟨Submodule.isIdempotentElem_starProjection L, isSelfAdjoint_starProjection_sub L⟩

private lemma starProjection_norm_apply_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {P : E →L[ℂ] E} (hP : IsStarProjection P) (x : E) :
    ‖P x‖ ≤ ‖x‖ := by
  have hsa : ContinuousLinearMap.adjoint P = P := hP.isSelfAdjoint
  have hsq : ‖P x‖ ^ 2 ≤ ‖P x‖ * ‖x‖ := by
    have h1 : (‖P x‖ : ℝ) ^ 2 = RCLike.re ⟪P x, P x⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]
      change ‖P x‖ ^ 2 = (((‖P x‖ : ℝ) : ℂ) ^ 2).re
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have h2 : ⟪P x, P x⟫_ℂ = ⟪P x, x⟫_ℂ := by
      calc ⟪P x, P x⟫_ℂ = ⟪ContinuousLinearMap.adjoint P (P x), x⟫_ℂ := by
            rw [← adjoint_inner_left]
        _ = ⟪(P * P) x, x⟫_ℂ := by rw [hsa]; rfl
        _ = ⟪P x, x⟫_ℂ := by rw [hP.isIdempotentElem.eq]
    rw [h1, h2]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  by_cases hx : ‖P x‖ = 0
  · rw [hx]; exact norm_nonneg x
  · have hpos : 0 < ‖P x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
    nlinarith

private lemma isClosed_centralizer_wot (M : Set (H →L[ℂ] H)) :
    IsClosed (ContinuousLinearMapWOT.ofCLM '' Set.centralizer M : Set (H →WOT[ℂ] H)) := by
  have heq : (ContinuousLinearMapWOT.ofCLM '' Set.centralizer M : Set (H →WOT[ℂ] H)) =
      ⋂ Y ∈ M, ⋂ a : H, ⋂ b : H,
        {A : H →WOT[ℂ] H |
          (innerSL ℂ b) (A (Y a)) = (innerSL ℂ (ContinuousLinearMap.adjoint Y b)) (A a)} := by
    ext A
    simp only [Set.mem_image, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · rintro ⟨X, hX, rfl⟩ Y hY a b
      have hYX : Y * X = X * Y := hX Y hY
      change ⟪b, X (Y a)⟫_ℂ = ⟪ContinuousLinearMap.adjoint Y b, X a⟫_ℂ
      rw [adjoint_inner_left]
      exact congrArg (fun f : H →L[ℂ] H => ⟪b, f a⟫_ℂ) hYX.symm
    · intro h
      refine ⟨A.toCLM, ?_, rfl⟩
      intro Y hY
      ext a
      apply ext_inner_left ℂ
      intro b
      have hab := h Y hY a b
      change ⟪b, A.toCLM (Y a)⟫_ℂ = ⟪ContinuousLinearMap.adjoint Y b, A.toCLM a⟫_ℂ at hab
      rw [adjoint_inner_left] at hab
      exact hab.symm
  rw [heq]
  apply isClosed_biInter
  intro Y _
  apply isClosed_iInter
  intro a
  apply isClosed_iInter
  intro b
  exact isClosed_eq
    (ContinuousLinearMapWOT.continuous_dual_apply (Y a) (innerSL ℂ b))
    (ContinuousLinearMapWOT.continuous_dual_apply a (innerSL ℂ (ContinuousLinearMap.adjoint Y b)))

private lemma wot_functional_eq_fin_sum (f : StrongDual ℂ (H →WOT[ℂ] H)) :
    ∃ (m : ℕ) (x y : Fin m → H), ∀ A : H →L[ℂ] H,
      f (ContinuousLinearMapWOT.ofCLM A) = ∑ i : Fin m, ⟪y i, A (x i)⟫_ℂ := by
  classical
  have hmem : f ⁻¹' Metric.ball (0 : ℂ) 1 ∈ nhds (0 : H →WOT[ℂ] H) :=
    f.continuous.continuousAt.preimage_mem_nhds (by simp [Metric.ball_mem_nhds])
  rw [(ContinuousLinearMapWOT.hasBasis_seminorms (σ := RingHom.id ℂ) (E := H) (F := H)).mem_iff] at hmem
  rcases hmem with ⟨U, hU, hsub⟩
  rw [SeminormFamily.basisSets_iff] at hU
  rcases hU with ⟨s, r, hr, rfl⟩
  let Φ : (H →WOT[ℂ] H) →ₗ[ℂ] (s → ℂ) :=
    { toFun := fun A p => p.1.2 (A p.1.1)
      map_add' := fun A B => by ext p; simp
      map_smul' := fun c A => by ext p; simp }
  have hker : LinearMap.ker Φ ≤ LinearMap.ker f.toLinearMap := by
    intro A hA
    rw [LinearMap.mem_ker] at hA ⊢
    by_contra hfA
    have hfpos : 0 < ‖f A‖ := norm_pos_iff.mpr hfA
    set c : ℂ := ((‖f A‖⁻¹ * 2 : ℝ) : ℂ)
    have hcA : c • A ∈ (s.sup (ContinuousLinearMapWOT.seminormFamily (RingHom.id ℂ) H H)).ball 0 r := by
      rw [Seminorm.mem_ball_zero]
      have hsup0 : (s.sup (ContinuousLinearMapWOT.seminormFamily (RingHom.id ℂ) H H)) (c • A) = 0 := by
        apply le_antisymm _ (apply_nonneg _ _)
        rw [Seminorm.finset_sup_apply]
        have hle_nn : (s.sup (fun p => (⟨ContinuousLinearMapWOT.seminormFamily (RingHom.id ℂ) H H p (c • A),
            apply_nonneg _ _⟩ : NNReal))) ≤ (0 : NNReal) := by
          apply Finset.sup_le
          intro p hp
          change ContinuousLinearMapWOT.seminormFamily (RingHom.id ℂ) H H p (c • A) ≤ 0
          have hp0 : p.2 (A p.1) = 0 := congrFun hA ⟨p, hp⟩
          change ‖p.2 ((c • A) p.1)‖ ≤ 0
          have : p.2 ((c • A) p.1) = c * p.2 (A p.1) := by simp
          rw [this, hp0, mul_zero, norm_zero]
        exact_mod_cast hle_nn
      rw [hsup0]
      exact hr
    have hball := hsub hcA
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, map_smul, norm_smul] at hball
    have hc_norm : ‖c‖ = ‖f A‖⁻¹ * 2 := by
      simp [c, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hfpos.le) (by norm_num : (0 : ℝ) ≤ 2))]
    rw [hc_norm, mul_assoc, mul_comm 2, ← mul_assoc, inv_mul_cancel₀ hfpos.ne', one_mul] at hball
    linarith
  let fQ : ((H →WOT[ℂ] H) ⧸ LinearMap.ker Φ) →ₗ[ℂ] ℂ :=
    Submodule.liftQ (LinearMap.ker Φ) f.toLinearMap hker
  let eRange : ((H →WOT[ℂ] H) ⧸ LinearMap.ker Φ) ≃ₗ[ℂ] LinearMap.range Φ := Φ.quotKerEquivRange
  let fR : LinearMap.range Φ →ₗ[ℂ] ℂ := fQ.comp eRange.symm.toLinearMap
  obtain ⟨g, hg⟩ := LinearMap.exists_extend fR
  let eFin : s ≃ Fin (Fintype.card s) := Fintype.equivFin s
  refine ⟨Fintype.card s, fun i => (eFin.symm i).1.1,
    fun i => star (g (Pi.single (M := fun _ : s => ℂ) (eFin.symm i) (1 : ℂ))) •
      (InnerProductSpace.toDual ℂ H).symm (eFin.symm i).1.2, ?_⟩
  intro A
  have hf_eq : f (ContinuousLinearMapWOT.ofCLM A) = g (Φ (ContinuousLinearMapWOT.ofCLM A)) := by
    have h1 : f (ContinuousLinearMapWOT.ofCLM A) =
        fR (LinearMap.rangeRestrict Φ (ContinuousLinearMapWOT.ofCLM A)) := by
      change f.toLinearMap (ContinuousLinearMapWOT.ofCLM A) =
        fQ (eRange.symm (LinearMap.rangeRestrict Φ (ContinuousLinearMapWOT.ofCLM A)))
      have h2 : eRange.symm (LinearMap.rangeRestrict Φ (ContinuousLinearMapWOT.ofCLM A)) =
          Submodule.Quotient.mk (ContinuousLinearMapWOT.ofCLM A) := by
        apply eRange.injective
        rw [LinearEquiv.apply_symm_apply]
        rfl
      rw [h2]
      rfl
    rw [h1]
    exact (LinearMap.congr_fun hg (LinearMap.rangeRestrict Φ (ContinuousLinearMapWOT.ofCLM A))).symm
  rw [hf_eq]
  have hpi : Φ (ContinuousLinearMapWOT.ofCLM A) =
      ∑ p : s, (Φ (ContinuousLinearMapWOT.ofCLM A) p) • Pi.single (M := fun _ : s => ℂ) p (1 : ℂ) := by
    ext q
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hpi, map_sum]
  rw [← eFin.symm.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_smul, smul_eq_mul, inner_smul_left, star_star, Φ, LinearMap.coe_mk, AddHom.coe_mk]
  have hdual : ⟪(InnerProductSpace.toDual ℂ H).symm (eFin.symm i).1.2, A (eFin.symm i).1.1⟫_ℂ =
      (eFin.symm i).1.2 (A (eFin.symm i).1.1) := InnerProductSpace.toDual_symm_apply
  rw [hdual, mul_comm, ← Complex.star_def, star_star]
  rfl

private lemma finite_rank_svd_normalize {m : ℕ} (x y : Fin m → H) (T : H →L[ℂ] H)
    {S : Set (H →L[ℂ] H)} {r' δ : ℝ} (hr'0 : 0 < r') (hδ : 0 < δ)
    (hann : ∀ X ∈ S, ∑ i : Fin m, ⟪y i, X (x i)⟫_ℂ = 0)
    (hsep : ∀ Z : H →L[ℂ] H, ‖Z‖ ≤ 1 →
      r' * ‖∑ i : Fin m, ⟪y i, Z (x i)⟫_ℂ‖ ≤ ‖∑ i : Fin m, ⟪y i, T (x i)⟫_ℂ‖ - δ) :
    ∃ (n : ℕ) (u v : Fin n → H),
      (∑ j, ‖u j‖ ^ 2 ≤ 1) ∧ (∑ j, ‖v j‖ ^ 2 ≤ 1) ∧
      (∀ X ∈ S, ∑ j, ⟪X (u j), v j⟫_ℂ = 0) ∧
      r' < ‖∑ j, ⟪T (u j), v j⟫_ℂ‖ := by
  let φ : (H →L[ℂ] H) → ℂ := fun A => ∑ i : Fin m, ⟪y i, A (x i)⟫_ℂ
  let F : H →L[ℂ] H := ∑ i : Fin m, (innerSL ℂ (y i)).smulRight (x i)
  have hF_apply : ∀ w : H, F w = ∑ i : Fin m, ⟪y i, w⟫_ℂ • x i := by
    intro w; simp [F]
  let W : Submodule ℂ H := Submodule.span ℂ (Set.range y)
  haveI : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range y)
  have hFadj_mem : ∀ z : H, ContinuousLinearMap.adjoint F z ∈ W := by
    intro z
    have hFadj : ContinuousLinearMap.adjoint F z = ∑ i : Fin m, ⟪x i, z⟫_ℂ • y i := by
      apply ext_inner_right ℂ
      intro w
      rw [adjoint_inner_left, hF_apply, inner_sum, sum_inner]
      apply Finset.sum_congr rfl
      intro i _
      simp only [inner_smul_right, inner_smul_left, inner_conj_symm]
      ring
    rw [hFadj]
    exact Submodule.sum_mem W fun i _ => Submodule.smul_mem W _ (Submodule.subset_span ⟨i, rfl⟩)
  let G : W →ₗ[ℂ] W :=
    { toFun := fun w => ⟨ContinuousLinearMap.adjoint F (F w.1), hFadj_mem _⟩
      map_add' := fun w₁ w₂ => by ext; simp [map_add]
      map_smul' := fun c w => by ext; simp [map_smul] }
  have hG_sym : G.IsSymmetric := by
    intro w₁ w₂
    change ⟪ContinuousLinearMap.adjoint F (F w₁.1), w₂.1⟫_ℂ =
      ⟪w₁.1, ContinuousLinearMap.adjoint F (F w₂.1)⟫_ℂ
    rw [adjoint_inner_left, adjoint_inner_right]
  set d : ℕ := Module.finrank ℂ W
  let b : OrthonormalBasis (Fin d) ℂ W := hG_sym.eigenvectorBasis rfl
  let ev : Fin d → ℝ := hG_sym.eigenvalues rfl
  have hGb : ∀ j : Fin d, G (b j) = (ev j : ℂ) • b j := fun j => by
    apply b.repr.injective
    ext k
    rw [hG_sym.eigenvectorBasis_apply_self_apply rfl (b j) k, map_smul, PiLp.smul_apply]
    simp only [smul_eq_mul]
    rw [b.repr_self]
    by_cases hkj : k = j
    · subst hkj; simp [ev]
    · simp [EuclideanSpace.single_apply, hkj]
  have hFF : ∀ j k : Fin d, ⟪F (b j).1, F (b k).1⟫_ℂ = if j = k then (ev j : ℂ) else 0 := by
    intro j k
    have h1 : ⟪F (b j).1, F (b k).1⟫_ℂ = ⟪(G (b j)).1, (b k).1⟫_ℂ := by
      rw [← adjoint_inner_left]; rfl
    rw [h1, hGb j]
    change ⟪(ev j : ℂ) • (b j), b k⟫_ℂ = _
    rw [inner_smul_left, Complex.conj_ofReal, orthonormal_iff_ite.mp b.orthonormal j k]
    split_ifs <;> simp
  have hev_nn : ∀ j : Fin d, 0 ≤ ev j := by
    intro j
    have h1 := hFF j j
    simp only [↓reduceIte] at h1
    have hre := congrArg Complex.re h1
    rw [inner_self_eq_norm_sq_to_K] at hre
    change (((‖F (b j).1‖ : ℝ) : ℂ) ^ 2).re = ev j at hre
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
    rw [← hre]
    exact sq_nonneg _
  let σ : Fin d → ℝ := fun j => Real.sqrt (ev j)
  have hσ_sq : ∀ j : Fin d, σ j ^ 2 = ev j := fun j => Real.sq_sqrt (hev_nn j)
  have hσ_nn : ∀ j : Fin d, 0 ≤ σ j := fun j => Real.sqrt_nonneg _
  have hF_norm : ∀ j : Fin d, ‖F (b j).1‖ = σ j := by
    intro j
    have h1 := hFF j j
    simp only [↓reduceIte] at h1
    have hre := congrArg Complex.re h1
    rw [inner_self_eq_norm_sq_to_K] at hre
    change (((‖F (b j).1‖ : ℝ) : ℂ) ^ 2).re = ev j at hre
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
    rw [← hσ_sq j] at hre
    nlinarith [norm_nonneg (F (b j).1), hσ_nn j]
  let gvec : Fin d → H := fun j => if σ j = 0 then 0 else ((σ j : ℂ)⁻¹) • F (b j).1
  have hg_inner : ∀ j k : Fin d, ⟪gvec j, gvec k⟫_ℂ = if j = k ∧ σ j ≠ 0 then 1 else 0 := by
    intro j k
    by_cases hj : σ j = 0
    · simp [gvec, hj]
    by_cases hk : σ k = 0
    · by_cases hjk : j = k
      · subst hjk; exact absurd hk hj
      · simp [gvec, hj, hk, hjk]
    simp only [gvec, hj, hk, ↓reduceIte, inner_smul_left, inner_smul_right, hFF j k]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, hj, ne_eq, not_false_eq_true, and_self, map_inv₀, Complex.conj_ofReal]
      rw [← hσ_sq j]
      have hσc : (σ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj
      push_cast
      field_simp [hσc]
    · simp [hjk]
  have hg_norm_le : ∀ j : Fin d, ‖gvec j‖ ≤ 1 := by
    intro j
    by_cases hj : σ j = 0
    · simp [gvec, hj]
    · simp only [gvec, hj, ↓reduceIte, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (hσ_nn j), hF_norm j, inv_mul_cancel₀ hj, le_refl]
  have hφ_svd : ∀ A : H →L[ℂ] H, φ A = ∑ j : Fin d, (σ j : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ := by
    intro A
    have hstep1 : ∑ j : Fin d, (σ j : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ =
        ∑ j : Fin d, ⟪(b j).1, A (F (b j).1)⟫_ℂ := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : σ j = 0
      · have hFj0 : F (b j).1 = 0 := norm_eq_zero.mp (by rw [hF_norm j, hj])
        simp [gvec, hj, hFj0]
      · simp only [gvec, hj, ↓reduceIte, map_smul, inner_smul_right]
        have hσc : (σ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj
        rw [← mul_assoc, mul_inv_cancel₀ hσc, one_mul]
    rw [hstep1]
    simp_rw [hF_apply, map_sum, map_smul, inner_sum, inner_smul_right]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    have hyi_mem : y i ∈ W := Submodule.subset_span ⟨i, rfl⟩
    have hyi_rep : (⟨y i, hyi_mem⟩ : W) = ∑ j : Fin d, ⟪b j, ⟨y i, hyi_mem⟩⟫_ℂ • b j :=
      (b.sum_repr' ⟨y i, hyi_mem⟩).symm
    have hyi_eq : y i = ∑ j : Fin d, ⟪(b j).1, y i⟫_ℂ • (b j).1 := by
      have := congrArg Subtype.val hyi_rep
      simpa using this
    conv_lhs => rw [hyi_eq]
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro j _
    rw [inner_smul_left, inner_conj_symm]
  let Z : H →L[ℂ] H := ∑ j : Fin d, (innerSL ℂ (gvec j)).smulRight (b j).1
  have hZ_norm : ‖Z‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    rw [one_mul]
    have hZw : Z w = ∑ j : Fin d, ⟪gvec j, w⟫_ℂ • (b j).1 := by simp [Z]
    have hZw_sq : ‖Z w‖ ^ 2 = ∑ j : Fin d, ‖⟪gvec j, w⟫_ℂ‖ ^ 2 := by
      have h1 : ‖(∑ j : Fin d, ⟪gvec j, w⟫_ℂ • b j : W)‖ ^ 2 = ∑ j : Fin d, ‖⟪gvec j, w⟫_ℂ‖ ^ 2 := by
        have h2 := b.repr.norm_map (∑ j : Fin d, ⟪gvec j, w⟫_ℂ • b j)
        rw [← h2, PiLp.norm_sq_eq_of_L2]
        apply Finset.sum_congr rfl
        intro j _
        rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
        have hsum : ∑ k : Fin d, (b.repr (⟪gvec k, w⟫_ℂ • b k)) j = ⟪gvec j, w⟫_ℂ := by
          rw [Finset.sum_eq_single j]
          · simp [b.repr_self]
          · intro k _ hkj
            simp [map_smul, b.repr_self, EuclideanSpace.single_apply, Ne.symm hkj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        exact congrArg (fun z => ‖z‖ ^ 2) hsum
      simpa [hZw] using h1
    have hbessel : ∑ j : Fin d, ‖⟪gvec j, w⟫_ℂ‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      let J : Set (Fin d) := {j | σ j ≠ 0}
      have horth : Orthonormal ℂ (fun j : J => gvec j.1) := by
        rw [orthonormal_iff_ite]
        intro j k
        rw [hg_inner j.1 k.1]
        by_cases hjk : j = k
        · subst hjk
          have hj2 : σ j.1 ≠ 0 := j.2
          simp [hj2]
        · have hne : j.1 ≠ k.1 := fun h => hjk (Subtype.ext h)
          simp [hjk, hne]
      have hsum_eq : ∑ j : Fin d, ‖⟪gvec j, w⟫_ℂ‖ ^ 2 =
          ∑ j : J, ‖⟪gvec j.1, w⟫_ℂ‖ ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d => σ j ≠ 0)]
        have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin d => ¬ σ j ≠ 0), ‖⟪gvec j, w⟫_ℂ‖ ^ 2 = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hσ0 : σ j = 0 := by simpa using (Finset.mem_filter.mp hj).2
          simp [gvec, hσ0]
        rw [hzero, add_zero]
        refine Finset.sum_bij (fun (j : Fin d) (hj : j ∈ Finset.univ.filter (fun j => σ j ≠ 0)) =>
            (⟨j, (Finset.mem_filter.mp hj).2⟩ : J)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro j _; exact ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
        · intro _ _; rfl
      rw [hsum_eq]
      exact horth.sum_inner_products_le w
    have hle_sq : ‖Z w‖ ^ 2 ≤ ‖w‖ ^ 2 := hZw_sq.le.trans hbessel
    nlinarith [norm_nonneg (Z w), norm_nonneg w]
  set C : ℝ := ∑ j : Fin d, σ j
  have hφZ : φ Z = (C : ℂ) := by
    rw [hφ_svd Z]
    simp only [C, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : σ j = 0
    · simp [hj]
    · have hZg : Z (gvec j) = (b j).1 := by
        simp only [Z, ContinuousLinearMap.sum_apply, smulRight_apply, innerSL_apply_apply]
        rw [Finset.sum_eq_single j]
        · rw [hg_inner j j]; simp [hj]
        · intro k _ hkj
          rw [hg_inner k j]; simp [hkj]
        · intro hmj; exact absurd (Finset.mem_univ j) hmj
      rw [hZg]
      have hb1 : ⟪(b j).1, (b j).1⟫_ℂ = 1 := by
        have h1 : ‖(b j).1‖ = 1 := b.orthonormal.1 j
        rw [inner_self_eq_norm_sq_to_K, h1]
        simp
      rw [hb1, mul_one]
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun j _ => hσ_nn j
  have hsepZ := hsep Z hZ_norm
  have hφZ_norm : ‖φ Z‖ = C := by
    rw [hφZ, Complex.norm_real, Real.norm_of_nonneg hC_nn]
  rw [hφZ_norm] at hsepZ
  have hφT_pos : 0 < ‖φ T‖ := by
    have : 0 ≤ r' * C := mul_nonneg hr'0.le hC_nn
    linarith
  have hC_pos : 0 < C := by
    by_contra hC0
    have hCeq0 : C = 0 := le_antisymm (not_lt.mp hC0) hC_nn
    have hσ0 : ∀ j : Fin d, σ j = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hσ_nn k)).mp hCeq0 j (Finset.mem_univ j)
    have hφT0 : φ T = 0 := by rw [hφ_svd T]; simp [hσ0]
    rw [hφT0, norm_zero] at hφT_pos
    exact lt_irrefl 0 hφT_pos
  let u : Fin d → H := fun j => ((Real.sqrt (σ j / C) : ℝ) : ℂ) • gvec j
  let v : Fin d → H := fun j => ((Real.sqrt (σ j / C) : ℝ) : ℂ) • (b j).1
  refine ⟨d, u, v, ?_, ?_, ?_, ?_⟩
  · calc ∑ j : Fin d, ‖u j‖ ^ 2
        = ∑ j : Fin d, (Real.sqrt (σ j / C) * ‖gvec j‖) ^ 2 := by
            apply Finset.sum_congr rfl; intro j _
            simp [u, norm_smul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ ∑ j : Fin d, (σ j / C) := by
            apply Finset.sum_le_sum; intro j _
            rw [mul_pow, Real.sq_sqrt (div_nonneg (hσ_nn j) hC_pos.le)]
            have hg2 : ‖gvec j‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (gvec j), hg_norm_le j]
            nlinarith [div_nonneg (hσ_nn j) hC_pos.le]
      _ = 1 := by rw [← Finset.sum_div, div_self hC_pos.ne']
  · apply le_of_eq
    calc ∑ j : Fin d, ‖v j‖ ^ 2
        = ∑ j : Fin d, (σ j / C) := by
            apply Finset.sum_congr rfl; intro j _
            have hb1 : ‖(b j).1‖ = 1 := b.orthonormal.1 j
            have hvj : ‖v j‖ = Real.sqrt (σ j / C) := by
              dsimp only [v]
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hb1, mul_one]
            rw [hvj]
            exact Real.sq_sqrt (div_nonneg (hσ_nn j) hC_pos.le)
      _ = 1 := by rw [← Finset.sum_div, div_self hC_pos.ne']
  · have hsum_uv : ∀ A : H →L[ℂ] H, ∑ j : Fin d, ⟪v j, A (u j)⟫_ℂ = ((C⁻¹ : ℝ) : ℂ) * φ A := by
      intro A
      rw [hφ_svd A, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [u, v, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      have hsq : ((Real.sqrt (σ j / C) : ℝ) : ℂ) * ((Real.sqrt (σ j / C) : ℝ) : ℂ) =
          ((σ j / C : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (hσ_nn j) hC_pos.le)]
      calc ((Real.sqrt (σ j / C) : ℝ) : ℂ) * (((Real.sqrt (σ j / C) : ℝ) : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ)
          = (((Real.sqrt (σ j / C) : ℝ) : ℂ) * ((Real.sqrt (σ j / C) : ℝ) : ℂ)) * ⟪(b j).1, A (gvec j)⟫_ℂ := by ring
        _ = ((σ j / C : ℝ) : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ := by rw [hsq]
        _ = ((C⁻¹ : ℝ) : ℂ) * ((σ j : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ) := by push_cast; ring
    intro X hX
    have h1 : ∑ j : Fin d, ⟪v j, X (u j)⟫_ℂ = 0 := by
      rw [hsum_uv X]
      have hφX : φ X = 0 := hann X hX
      rw [hφX, mul_zero]
    have h2 : ∑ j : Fin d, ⟪X (u j), v j⟫_ℂ = star (∑ j : Fin d, ⟪v j, X (u j)⟫_ℂ) := by
      rw [star_sum]; apply Finset.sum_congr rfl; intro j _; exact (inner_conj_symm _ _).symm
    rw [h2, h1, star_zero]
  · have hsum_uv : ∑ j : Fin d, ⟪v j, T (u j)⟫_ℂ = ((C⁻¹ : ℝ) : ℂ) * φ T := by
      rw [hφ_svd T, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [u, v, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      have hsq : ((Real.sqrt (σ j / C) : ℝ) : ℂ) * ((Real.sqrt (σ j / C) : ℝ) : ℂ) =
          ((σ j / C : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (hσ_nn j) hC_pos.le)]
      calc ((Real.sqrt (σ j / C) : ℝ) : ℂ) * (((Real.sqrt (σ j / C) : ℝ) : ℂ) * ⟪(b j).1, T (gvec j)⟫_ℂ)
          = (((Real.sqrt (σ j / C) : ℝ) : ℂ) * ((Real.sqrt (σ j / C) : ℝ) : ℂ)) * ⟪(b j).1, T (gvec j)⟫_ℂ := by ring
        _ = ((σ j / C : ℝ) : ℂ) * ⟪(b j).1, T (gvec j)⟫_ℂ := by rw [hsq]
        _ = ((C⁻¹ : ℝ) : ℂ) * ((σ j : ℂ) * ⟪(b j).1, T (gvec j)⟫_ℂ) := by push_cast; ring
    have h2 : ∑ j : Fin d, ⟪T (u j), v j⟫_ℂ = star (∑ j : Fin d, ⟪v j, T (u j)⟫_ℂ) := by
      rw [star_sum]; apply Finset.sum_congr rfl; intro j _; exact (inner_conj_symm _ _).symm
    rw [h2, norm_star, hsum_uv, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hC_pos.le)]
    rw [lt_inv_mul_iff₀' hC_pos]
    linarith

private def centralizerStarSubalgebra (M : StarSubalgebra ℂ (H →L[ℂ] H)) :
    StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := Set.centralizer (M : Set (H →L[ℂ] H))
  mul_mem' := fun {a b} ha hb X hX => by
    rw [← mul_assoc, ha X hX, mul_assoc, hb X hX, ← mul_assoc]
  one_mem' := fun X _ => by simp
  add_mem' := fun {a b} ha hb X hX => by rw [mul_add, add_mul, ha X hX, hb X hX]
  zero_mem' := fun X _ => by simp
  algebraMap_mem' := fun c X _ => by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  star_mem' := fun {a} ha X hX => by
    have h := congrArg star (ha (star X) (star_mem hX))
    simpa [star_mul] using h.symm

private lemma exists_finite_rank_annihilator
    (M : StarSubalgebra ℂ (H →L[ℂ] H))
    (T : H →L[ℂ] H) {r' : ℝ} (hr'0 : 0 < r')
    (hr' : r' < sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (H →L[ℂ] H)))) :
    ∃ (n : ℕ) (u v : Fin n → H),
      (∑ i, ‖u i‖ ^ 2 ≤ 1) ∧ (∑ i, ‖v i‖ ^ 2 ≤ 1) ∧
      (∀ Z ∈ Set.centralizer (M : Set (H →L[ℂ] H)), ∑ i, ⟪Z (u i), v i⟫_ℂ = 0) ∧
      r' < ‖∑ i, ⟪T (u i), v i⟫_ℂ‖ := by
  let S : StarSubalgebra ℂ (H →L[ℂ] H) := centralizerStarSubalgebra M
  set sW : Set (H →WOT[ℂ] H) := ContinuousLinearMapWOT.ofCLM '' (S : Set (H →L[ℂ] H))
  set tW : Set (H →WOT[ℂ] H) := ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r'
  have hs_conv : Convex ℝ sW := by
    intro a ha b hb u v hu hv huv
    rcases ha with ⟨X, hX, rfl⟩
    rcases hb with ⟨Y, hY, rfl⟩
    refine ⟨(u : ℂ) • X + (v : ℂ) • Y, S.add_mem (S.smul_mem hX _) (S.smul_mem hY _), ?_⟩
    apply ContinuousLinearMapWOT.toCLM_injective
    ext z; simp [Complex.real_smul]
  have hs_closed : IsClosed sW := isClosed_centralizer_wot (M : Set (H →L[ℂ] H))
  have ht_conv : Convex ℝ tW := by
    intro a ha b hb u v hu hv huv
    rcases ha with ⟨X, hX, rfl⟩
    rcases hb with ⟨Y, hY, rfl⟩
    refine ⟨u • X + v • Y, (convex_closedBall T r') hX hY hu hv huv, ?_⟩
    rfl
  have ht_cpct : IsCompact tW := isCompact_closedBall_wot T hr'0.le
  have hdisj : Disjoint sW tW := by
    rw [Set.disjoint_left]
    rintro _ ⟨X, hX, rfl⟩ ⟨Y, hY, hXY⟩
    have heq : X = Y := ContinuousLinearMapWOT.ofCLM_injective hXY.symm
    subst heq
    have hdist : ‖T - X‖ ≤ r' := by
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hY
      exact hY
    have hinf_le : sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (H →L[ℂ] H))) ≤ ‖T - X‖ :=
      csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨X, hX, rfl⟩
    linarith
  obtain ⟨f, a, b, hfa, hab, hfb⟩ :=
    RCLike.geometric_hahn_banach_closed_compact (𝕜 := ℂ) hs_conv hs_closed ht_conv ht_cpct hdisj
  have hfS : ∀ X ∈ S, f (ContinuousLinearMapWOT.ofCLM X) = 0 := by
    intro X hX
    by_contra hne
    set c : ℂ := ((a + 1 : ℝ) : ℂ) * (f (ContinuousLinearMapWOT.ofCLM X))⁻¹
    have hcX : c • X ∈ S := S.smul_mem hX c
    have h1 := hfa (ContinuousLinearMapWOT.ofCLM (c • X)) ⟨c • X, hcX, rfl⟩
    have h2 : f (ContinuousLinearMapWOT.ofCLM (c • X)) = ((a + 1 : ℝ) : ℂ) := by
      change f (c • ContinuousLinearMapWOT.ofCLM X) = _
      rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hne, mul_one]
    rw [h2, RCLike.re_to_complex, Complex.ofReal_re] at h1
    linarith
  have ha_pos : 0 < a := by
    have h0 := hfa (ContinuousLinearMapWOT.ofCLM 0) ⟨0, S.zero_mem, rfl⟩
    rw [hfS 0 S.zero_mem, map_zero] at h0
    exact h0
  have hb_pos : 0 < b := lt_trans ha_pos hab
  obtain ⟨m, x, y, hf_rep⟩ := wot_functional_eq_fin_sum f
  apply finite_rank_svd_normalize x y T hr'0 hb_pos
  · intro X hX
    rw [← hf_rep X, hfS X hX]
  · intro Z hZ
    rw [← hf_rep Z, ← hf_rep T]
    by_cases hfZ : f (ContinuousLinearMapWOT.ofCLM Z) = 0
    · rw [hfZ, norm_zero, mul_zero]
      have hT := hfb (ContinuousLinearMapWOT.ofCLM T) ⟨T, Metric.mem_closedBall_self hr'0.le, rfl⟩
      have hle : RCLike.re (f (ContinuousLinearMapWOT.ofCLM T)) ≤ ‖f (ContinuousLinearMapWOT.ofCLM T)‖ :=
        Complex.re_le_norm (f (ContinuousLinearMapWOT.ofCLM T))
      linarith
    have hfZ_pos : 0 < ‖f (ContinuousLinearMapWOT.ofCLM Z)‖ := norm_pos_iff.mpr hfZ
    set phase : ℂ := star (f (ContinuousLinearMapWOT.ofCLM Z)) / (‖f (ContinuousLinearMapWOT.ofCLM Z)‖ : ℂ)
    have hphase_norm : ‖phase‖ = 1 := by
      simp [phase, norm_div, norm_star, Real.norm_of_nonneg hfZ_pos.le, div_self hfZ_pos.ne']
    set W_op : H →L[ℂ] H := T - ((r' : ℂ) * phase) • Z
    have hW_ball : W_op ∈ Metric.closedBall T r' := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have : W_op - T = -(((r' : ℂ) * phase) • Z) := by simp [W_op]
      rw [this, norm_neg, norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr'0.le,
        hphase_norm, mul_one]
      calc r' * ‖Z‖ ≤ r' * 1 := mul_le_mul_of_nonneg_left hZ hr'0.le
        _ = r' := mul_one r'
    have hW_gt := hfb (ContinuousLinearMapWOT.ofCLM W_op) ⟨W_op, hW_ball, rfl⟩
    have hfW : f (ContinuousLinearMapWOT.ofCLM W_op) =
        f (ContinuousLinearMapWOT.ofCLM T) - ((r' * ‖f (ContinuousLinearMapWOT.ofCLM Z)‖ : ℝ) : ℂ) := by
      have hW_eq : ContinuousLinearMapWOT.ofCLM W_op =
          ContinuousLinearMapWOT.ofCLM T - ((r' : ℂ) * phase) • ContinuousLinearMapWOT.ofCLM Z := rfl
      rw [hW_eq, map_sub, map_smul, smul_eq_mul]
      congr 1
      have hmul : phase * f (ContinuousLinearMapWOT.ofCLM Z) = (‖f (ContinuousLinearMapWOT.ofCLM Z)‖ : ℂ) := by
        simp only [phase]
        have h1 : star (f (ContinuousLinearMapWOT.ofCLM Z)) * f (ContinuousLinearMapWOT.ofCLM Z) =
            ((‖f (ContinuousLinearMapWOT.ofCLM Z)‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [div_mul_eq_mul_div, h1]
        have hne : (‖f (ContinuousLinearMapWOT.ofCLM Z)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfZ_pos.ne'
        push_cast
        field_simp [hne]
      rw [mul_assoc, hmul, Complex.ofReal_mul]
    rw [hfW, map_sub] at hW_gt
    simp only [RCLike.re_to_complex, Complex.ofReal_re] at hW_gt
    have hle : (f (ContinuousLinearMapWOT.ofCLM T)).re ≤ ‖f (ContinuousLinearMapWOT.ofCLM T)‖ :=
      Complex.re_le_norm (f (ContinuousLinearMapWOT.ofCLM T))
    linarith

private lemma exists_block_commutant_proj
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) (n : ℕ) (u v : Fin n → H)
    (hann : ∀ X ∈ S, ∑ i, ⟪X (u i), v i⟫_ℂ = 0) :
    ∃ (Q_big : PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H))
      (Q : Matrix (Fin n) (Fin n) (H →L[ℂ] H)),
      ‖Q_big‖ ≤ 1 ∧
      (∀ i j, Q i j ∈ Set.centralizer (S : Set (H →L[ℂ] H))) ∧
      (∀ w i, Q_big w i = ∑ j : Fin n, Q i j (w j)) ∧
      (∀ T : H →L[ℂ] H, ∑ i, ⟪T (u i), v i⟫_ℂ =
        ⟪(diagOp n T * Q_big - Q_big * diagOp n T) (WithLp.toLp 2 u), WithLp.toLp 2 v⟫_ℂ) := by
  set u_vec : PiLp 2 (fun _ : Fin n => H) := WithLp.toLp 2 u
  set v_vec : PiLp 2 (fun _ : Fin n => H) := WithLp.toLp 2 v
  let L_gen : Set (PiLp 2 (fun _ : Fin n => H)) := {w | ∃ X ∈ S, w = diagOp n X u_vec}
  let L_sub : Submodule ℂ (PiLp 2 (fun _ : Fin n => H)) := (Submodule.span ℂ L_gen).topologicalClosure
  haveI : CompleteSpace L_sub := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  haveI : L_sub.HasOrthogonalProjection := inferInstance
  let Q_big : PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H) := L_sub.starProjection
  have hQ_proj : IsStarProjection Q_big := isStarProjection_sub L_sub
  have hQ_norm : ‖Q_big‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w; rw [one_mul]; exact starProjection_norm_apply_le hQ_proj w
  have hu_mem : u_vec ∈ L_sub :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, S.one_mem, by simp [diagOp_one]⟩)
  have hQu : Q_big u_vec = u_vec := Submodule.starProjection_eq_self_iff.mpr hu_mem
  have hv_orth : v_vec ∈ L_subᗮ := by
    intro w hw
    have hcl : IsClosed {z : PiLp 2 (fun _ : Fin n => H) | ⟪z, v_vec⟫_ℂ = 0} :=
      isClosed_singleton.preimage (continuous_id.inner continuous_const)
    have hspan : (Submodule.span ℂ L_gen : Set (PiLp 2 (fun _ : Fin n => H))) ⊆
        {z | ⟪z, v_vec⟫_ℂ = 0} := by
      intro z hz
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by
          change ⟪a, v_vec⟫_ℂ = 0 at ha; change ⟪b, v_vec⟫_ℂ = 0 at hb
          change ⟪a + b, v_vec⟫_ℂ = 0; rw [inner_add_left, ha, hb, add_zero])
        (fun c a _ ha => by
          change ⟪a, v_vec⟫_ℂ = 0 at ha
          change ⟪c • a, v_vec⟫_ℂ = 0; rw [inner_smul_left, ha, mul_zero]) hz
      rintro _ ⟨X, hX, rfl⟩
      show ⟪diagOp n X u_vec, v_vec⟫_ℂ = 0
      rw [PiLp.inner_apply]
      exact hann X hX
    have := closure_mono hspan hw
    rwa [hcl.closure_eq] at this
  have hQv : Q_big v_vec = 0 := L_sub.starProjection_apply_eq_zero_iff.mpr hv_orth
  have hL_inv : ∀ X ∈ S, ∀ z ∈ L_sub, diagOp n X z ∈ L_sub := by
    intro X hX z hz
    have hpre : (Submodule.span ℂ L_gen : Set _) ⊆ (diagOp n X) ⁻¹' (L_sub : Set _) := by
      intro w hw
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by simp only [Set.mem_preimage, map_add]; exact L_sub.add_mem ha hb)
        (fun c a _ ha => by simp only [Set.mem_preimage, map_smul]; exact L_sub.smul_mem c ha) hw
      rintro _ ⟨Y, hY, rfl⟩
      show diagOp n X (diagOp n Y u_vec) ∈ L_sub
      have hmul : diagOp n X (diagOp n Y u_vec) = diagOp n (X * Y) u_vec := by
        rw [diagOp_mul]; rfl
      rw [hmul]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨X * Y, S.mul_mem hX hY, rfl⟩)
    have hcl : IsClosed ((diagOp n X) ⁻¹' (L_sub : Set _)) :=
      (Submodule.isClosed_topologicalClosure _).preimage (diagOp n X).continuous
    have := closure_mono hpre hz
    rwa [hcl.closure_eq] at this
  have hQ_comm : ∀ X ∈ S, Commute Q_big (diagOp n X) := by
    intro X hX
    have hL_orth_inv : ∀ z ∈ L_subᗮ, diagOp n X z ∈ L_subᗮ := by
      intro z hz w hw
      have hXw : diagOp n (star X) w ∈ L_sub := hL_inv (star X) (star_mem hX) w hw
      have hadj : ContinuousLinearMap.adjoint (diagOp n X) w = diagOp n (star X) w := by
        rw [diagOp_adjoint]; rfl
      calc ⟪w, diagOp n X z⟫_ℂ = ⟪ContinuousLinearMap.adjoint (diagOp n X) w, z⟫_ℂ :=
            (adjoint_inner_left _ _ _).symm
        _ = ⟪diagOp n (star X) w, z⟫_ℂ := by rw [hadj]
        _ = 0 := hz _ hXw
    apply ContinuousLinearMap.ext
    intro w
    set p := Q_big w
    set q := w - p
    have hp : p ∈ L_sub := Submodule.starProjection_apply_mem L_sub w
    have hq : q ∈ L_subᗮ := Submodule.sub_starProjection_mem_orthogonal w
    have hw : w = p + q := (add_sub_cancel p w).symm
    have hXq0 : Q_big (diagOp n X q) = 0 :=
      L_sub.starProjection_apply_eq_zero_iff.mpr (hL_orth_inv q hq)
    have hQq0 : Q_big q = 0 := L_sub.starProjection_apply_eq_zero_iff.mpr hq
    have hQp : Q_big p = p := Submodule.starProjection_eq_self_iff.mpr hp
    have hQXp : Q_big (diagOp n X p) = diagOp n X p :=
      Submodule.starProjection_eq_self_iff.mpr (hL_inv X hX p hp)
    change Q_big (diagOp n X w) = diagOp n X (Q_big w)
    rw [hw, map_add, map_add, map_add, hQXp, hXq0, add_zero, hQp, hQq0, add_zero]
  let incl : Fin n → (H →L[ℂ] PiLp 2 (fun _ : Fin n => H)) := fun j =>
    LinearMap.mkContinuous
      { toFun := fun x => WithLp.toLp 2 (Pi.single (M := fun _ => H) j x)
        map_add' := fun x y => by
          ext i; simp only [PiLp.add_apply, PiLp.toLp_apply, Pi.single_apply]; split_ifs <;> simp
        map_smul' := fun c x => by
          ext i; simp only [PiLp.smul_apply, PiLp.toLp_apply, Pi.single_apply]; split_ifs <;> simp }
      1
      (fun x => by
        rw [one_mul]
        have hsq : ‖WithLp.toLp 2 (Pi.single (M := fun _ => H) j x)‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Pi.single_eq_of_ne hij]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        have hnn1 : 0 ≤ ‖WithLp.toLp 2 (Pi.single (M := fun _ => H) j x)‖ := norm_nonneg _
        have hnn2 : 0 ≤ ‖x‖ := norm_nonneg x
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        nlinarith)
  let proj : Fin n → (PiLp 2 (fun _ : Fin n => H) →L[ℂ] H) := fun i =>
    LinearMap.mkContinuous
      { toFun := fun w => w i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1
      (fun w => by
        rw [one_mul]
        have hsq : ‖w i‖ ^ 2 ≤ ‖w‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          exact Finset.single_le_sum (f := fun k => ‖w k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
        have hnn1 : 0 ≤ ‖w i‖ := norm_nonneg _
        have hnn2 : 0 ≤ ‖w‖ := norm_nonneg w
        change ‖w i‖ ≤ ‖w‖
        nlinarith)
  let Q : Matrix (Fin n) (Fin n) (H →L[ℂ] H) := fun i j => (proj i).comp (Q_big.comp (incl j))
  refine ⟨Q_big, Q, hQ_norm, ?_, ?_, ?_⟩
  · intro i j X hX
    ext x
    have h1 : diagOp n X (incl j x) = incl j (X x) := by
      ext k; simp only [diagOp_apply, incl, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
        AddHom.coe_mk, PiLp.toLp_apply, Pi.single_apply]; split_ifs <;> simp
    have h2 : proj i (diagOp n X (Q_big (incl j x))) = X (proj i (Q_big (incl j x))) := rfl
    have hcomm := congrArg (fun f : PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H) =>
      f (incl j x)) (hQ_comm X hX).eq
    change X (proj i (Q_big (incl j x))) = proj i (Q_big (incl j (X x)))
    rw [← h2, ← h1]
    exact congrArg (proj i) hcomm.symm
  · intro w i
    have hw_sum : w = ∑ j : Fin n, incl j (w j) := by
      ext k
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k]
      · simp [incl]
      · intro j _ hjk
        change (WithLp.toLp 2 (Pi.single (M := fun _ => H) j (w j))).ofLp k = 0
        simp [Pi.single_eq_of_ne (Ne.symm hjk)]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    conv_lhs => rw [hw_sum, map_sum]
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  · intro T
    have h1 : ⟪(diagOp n T * Q_big - Q_big * diagOp n T) u_vec, v_vec⟫_ℂ =
        ⟪diagOp n T u_vec, v_vec⟫_ℂ := by
      change ⟪diagOp n T (Q_big u_vec) - Q_big (diagOp n T u_vec), v_vec⟫_ℂ =
        ⟪diagOp n T u_vec, v_vec⟫_ℂ
      rw [hQu, inner_sub_left]
      have h2 : ⟪Q_big (diagOp n T u_vec), v_vec⟫_ℂ = 0 := by
        have hsa : ContinuousLinearMap.adjoint Q_big = Q_big := hQ_proj.isSelfAdjoint
        rw [← adjoint_inner_right, hsa, hQv, inner_zero_right]
      rw [h2, sub_zero]
    rw [h1, PiLp.inner_apply]
    rfl


end SecB

section SecC

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private def commSeminorm (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) : ℝ :=
  sSup {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖}

omit [CompleteSpace K] in
private lemma commSeminorm_nonneg (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    0 ≤ commSeminorm M T := by
  apply Real.sSup_nonneg
  rintro r ⟨_, _, _, rfl⟩
  exact norm_nonneg _

omit [CompleteSpace K] in
private lemma commSeminorm_bddAbove (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    BddAbove {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖} := by
  refine ⟨2 * ‖T‖, ?_⟩
  rintro r ⟨Y, -, hY, rfl⟩
  calc ‖T * Y - Y * T‖ ≤ ‖T * Y‖ + ‖Y * T‖ := norm_sub_le _ _
    _ ≤ ‖T‖ * ‖Y‖ + ‖Y‖ * ‖T‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖T‖ * ‖Y‖ := by ring
    _ ≤ 2 * ‖T‖ * 1 := mul_le_mul_of_nonneg_left hY (mul_nonneg (by norm_num) (norm_nonneg T))
    _ = 2 * ‖T‖ := mul_one _

private lemma norm_comm_le_commSeminorm {M : StarSubalgebra ℂ (K →L[ℂ] K)} {T Y : K →L[ℂ] K}
    (hY : Y ∈ M) (hYn : ‖Y‖ ≤ 1) :
    ‖T * Y - Y * T‖ ≤ commSeminorm (M : Set (K →L[ℂ] K)) T :=
  le_csSup (commSeminorm_bddAbove _ _) ⟨Y, hY, hYn, rfl⟩

private lemma norm_comm_le_commSeminorm_mul {M : StarSubalgebra ℂ (K →L[ℂ] K)} {T Y : K →L[ℂ] K}
    (hY : Y ∈ M) :
    ‖T * Y - Y * T‖ ≤ commSeminorm (M : Set (K →L[ℂ] K)) T * ‖Y‖ := by
  by_cases h0 : Y = 0
  · simp [h0]
  have hpos : 0 < ‖Y‖ := norm_pos_iff.mpr h0
  set Y1 : K →L[ℂ] K := ((‖Y‖⁻¹ : ℝ) : ℂ) • Y
  have hY1M : Y1 ∈ M := M.smul_mem hY _
  have hY1n : ‖Y1‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']
  have hb := norm_comm_le_commSeminorm (T := T) hY1M hY1n
  have hrew : T * Y1 - Y1 * T = ((‖Y‖⁻¹ : ℝ) : ℂ) • (T * Y - Y * T) := by
    simp only [Y1, mul_smul_comm, smul_mul_assoc, smul_sub]
  rw [hrew, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)] at hb
  rwa [inv_mul_le_iff₀ hpos, mul_comm] at hb

private lemma norm_le_of_selfAdjoint_abs_re_inner_le {D : K →L[ℂ] K} (hD : IsSelfAdjoint D)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ x : K, |RCLike.re ⟪D x, x⟫_ℂ| ≤ c * ‖x‖ ^ 2) :
    ‖D‖ ≤ c := by
  have hsym : ∀ x y : K, ⟪D x, y⟫_ℂ = ⟪x, D y⟫_ℂ := fun x y => by
    have hsa : ContinuousLinearMap.adjoint D = D := hD
    rw [← adjoint_inner_right, hsa]
  have hre : ∀ x y : K, RCLike.re ⟪D x, y⟫_ℂ ≤ c / 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    intro x y
    have hpol : 4 * RCLike.re ⟪D x, y⟫_ℂ =
        RCLike.re ⟪D (x + y), x + y⟫_ℂ - RCLike.re ⟪D (x - y), x - y⟫_ℂ := by
      have h1 : ⟪D (x + y), x + y⟫_ℂ = ⟪D x, x⟫_ℂ + ⟪D x, y⟫_ℂ + ⟪D y, x⟫_ℂ + ⟪D y, y⟫_ℂ := by
        simp [map_add, inner_add_left, inner_add_right]; ring
      have h2 : ⟪D (x - y), x - y⟫_ℂ = ⟪D x, x⟫_ℂ - ⟪D x, y⟫_ℂ - ⟪D y, x⟫_ℂ + ⟪D y, y⟫_ℂ := by
        simp [map_sub, inner_sub_left, inner_sub_right]; ring
      have h3 : RCLike.re ⟪D y, x⟫_ℂ = RCLike.re ⟪D x, y⟫_ℂ := by
        rw [hsym y x, ← inner_conj_symm]
        exact Complex.conj_re _
      rw [h1, h2]
      simp only [map_add, map_sub, h3]
      ring
    have hb1 := (le_abs_self _).trans (h (x + y))
    have hb2 := (neg_le_abs _).trans (h (x - y))
    have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      have := parallelogram_law_with_norm ℂ x y
      nlinarith
    nlinarith
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  by_cases hDx : D x = 0
  · simp [hDx, mul_nonneg hc (norm_nonneg x)]
  by_cases hx : x = 0
  · simp [hx]
  have hDx_pos : 0 < ‖D x‖ := norm_pos_iff.mpr hDx
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set y : K := ((‖x‖ / ‖D x‖ : ℝ) : ℂ) • D x
  have hy_norm : ‖y‖ = ‖x‖ := by
    simp [y, norm_smul, abs_of_nonneg (div_nonneg hx_pos.le hDx_pos.le)]
    field_simp
  have hinner : RCLike.re ⟪D x, y⟫_ℂ = ‖x‖ * ‖D x‖ := by
    simp only [y, inner_smul_right, inner_self_eq_norm_sq_to_K]
    change ((((‖x‖ / ‖D x‖ : ℝ) : ℂ) * ((‖D x‖ : ℂ) ^ 2)).re) = ‖x‖ * ‖D x‖
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    field_simp
  have hbound := hre x y
  rw [hinner, hy_norm] at hbound
  nlinarith

private lemma re_inner_self_eq_norm_sq (x : K) :
    (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  change (((‖x‖ : ℝ) : ℂ) ^ 2).re = ‖x‖ ^ 2
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- Regularized square root and inverse square root of a positive operator `A ∈ M` via `cfc`. -/
private lemma exists_reg_sqrt {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    (hVNA : Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M)
    {A : K →L[ℂ] K} (hAM : A ∈ M) (hA_nonneg : 0 ≤ A) (hA_sa : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h hinv : K →L[ℂ] K,
      h ∈ M ∧ hinv ∈ M ∧ IsSelfAdjoint h ∧ IsSelfAdjoint hinv ∧
      h * h = A + ((ε ^ 2 : ℝ) : ℂ) • (1 : K →L[ℂ] K) ∧
      hinv * h = 1 ∧ h * hinv = 1 := by
  let f : ℝ → ℝ := fun s => Real.sqrt (max 0 s + ε ^ 2)
  let g : ℝ → ℝ := fun s => (Real.sqrt (max 0 s + ε ^ 2))⁻¹
  have hpos : ∀ s : ℝ, 0 < max 0 s + ε ^ 2 := fun s =>
    add_pos_of_nonneg_of_pos (le_max_left 0 s) (sq_pos_of_pos hε)
  have hf_cont : Continuous f :=
    Real.continuous_sqrt.comp ((continuous_const.max continuous_id).add continuous_const)
  have hg_cont : Continuous g :=
    hf_cont.inv₀ (fun s => (Real.sqrt_pos.mpr (hpos s)).ne')
  let h : K →L[ℂ] K := cfc f A
  let hinv : K →L[ℂ] K := cfc g A
  have hhM : h ∈ M := by
    change h ∈ (M : Set (K →L[ℂ] K))
    rw [← hVNA]
    intro Z hZ
    exact (Commute.cfc_real (a := A) (b := Z) (hZ A hAM) f).eq.symm
  have hhinvM : hinv ∈ M := by
    change hinv ∈ (M : Set (K →L[ℂ] K))
    rw [← hVNA]
    intro Z hZ
    exact (Commute.cfc_real (a := A) (b := Z) (hZ A hAM) g).eq.symm
  have hh_sa : IsSelfAdjoint h := IsSelfAdjoint.cfc (a := A) (f := f)
  have hhinv_sa : IsSelfAdjoint hinv := IsSelfAdjoint.cfc (a := A) (f := g)
  have hhh : h * h = A + ((ε ^ 2 : ℝ) : ℂ) • (1 : K →L[ℂ] K) := by
    have hmul : h * h = cfc (fun s => f s * f s) A :=
      (cfc_mul (R := ℝ) (a := A) (f := f) (g := f)
        (hf := hf_cont.continuousOn) (hg := hf_cont.continuousOn)).symm
    have hcongr : cfc (fun s => f s * f s) A = cfc (fun s : ℝ => s + ε ^ 2) A := by
      apply cfc_congr
      intro s hs
      have hs0 : 0 ≤ s := spectrum_nonneg_of_nonneg hA_nonneg hs
      simp only [f, max_eq_right hs0]
      exact Real.mul_self_sqrt (add_nonneg hs0 (sq_nonneg ε))
    have hadd : cfc (fun s : ℝ => s + ε ^ 2) A = A + algebraMap ℝ (K →L[ℂ] K) (ε ^ 2) := by
      have h0 := cfc_add_const (R := ℝ) (ε ^ 2) (fun s : ℝ => s) A
      rw [h0, cfc_id' ℝ A]
    have halg : algebraMap ℝ (K →L[ℂ] K) (ε ^ 2) = ((ε ^ 2 : ℝ) : ℂ) • (1 : K →L[ℂ] K) := by
      rw [Algebra.algebraMap_eq_smul_one]
      ext x
      change (ε ^ 2 : ℝ) • x = ((ε ^ 2 : ℝ) : ℂ) • x
      exact (Complex.coe_smul _ _).symm
    rw [hmul, hcongr, hadd, halg]
  have hhinv_h : hinv * h = 1 := by
    have hmul : hinv * h = cfc (fun s => g s * f s) A :=
      (cfc_mul (R := ℝ) (a := A) (f := g) (g := f)
        (hf := hg_cont.continuousOn) (hg := hf_cont.continuousOn)).symm
    have hcongr : cfc (fun s => g s * f s) A = cfc (fun _ : ℝ => (1 : ℝ)) A := by
      apply cfc_congr
      intro s _
      exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hpos s)).ne'
    rw [hmul, hcongr, cfc_const_one ℝ A]
  have hh_hinv : h * hinv = 1 := by
    have hmul : h * hinv = cfc (fun s => f s * g s) A :=
      (cfc_mul (R := ℝ) (a := A) (f := f) (g := g)
        (hf := hf_cont.continuousOn) (hg := hg_cont.continuousOn)).symm
    have hcongr : cfc (fun s => f s * g s) A = cfc (fun _ : ℝ => (1 : ℝ)) A := by
      apply cfc_congr
      intro s _
      exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hpos s)).ne'
    rw [hmul, hcongr, cfc_const_one ℝ A]
  exact ⟨h, hinv, hhM, hhinvM, hh_sa, hhinv_sa, hhh, hhinv_h, hh_hinv⟩

private lemma inner_star_mul_self (a : K →L[ℂ] K) (z : K) :
    ⟪(star a * a) z, z⟫_ℂ = ⟪a z, a z⟫_ℂ := by
  change ⟪ContinuousLinearMap.adjoint a (a z), z⟫_ℂ = ⟪a z, a z⟫_ℂ
  rw [adjoint_inner_left]

private lemma column_derivation_bound
    {C : ℝ} (hC : 0 < C)
    (h1 : ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (M : StarSubalgebra ℂ (K →L[ℂ] K)),
      Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M →
      ∀ (u : (K →L[ℂ] K) →L[ℂ] K) (B : ℝ), 0 ≤ B →
        (∀ x ∈ M, ‖u x‖ ≤ B * ‖x‖) →
        ∀ (n : ℕ) (h : Fin n → K →L[ℂ] K),
          (∀ j, h j ∈ M) → (∀ j, IsSelfAdjoint (h j)) →
          ∑ j : Fin n, ‖u (h j)‖ ^ 2 ≤ C * B ^ 2 * ‖∑ j : Fin n, h j * h j‖)
    {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    (hVNA : Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M)
    (T : K →L[ℂ] K) (η : K) (n : ℕ) (c : Fin n → K →L[ℂ] K)
    (hcM : ∀ j, c j ∈ M) (hcol : ∀ z : K, ∑ j : Fin n, ‖c j z‖ ^ 2 ≤ ‖z‖ ^ 2) :
    ∑ j : Fin n, ‖(T * c j - c j * T) η‖ ^ 2 ≤
      2 * (1 + C) * (commSeminorm (M : Set (K →L[ℂ] K)) T * ‖η‖) ^ 2 := by
  set δ := commSeminorm (M : Set (K →L[ℂ] K)) T
  have hδ_nn : 0 ≤ δ := commSeminorm_nonneg _ _
  have hB_nn : 0 ≤ δ * ‖η‖ := mul_nonneg hδ_nn (norm_nonneg η)
  let u_map : (K →L[ℂ] K) →L[ℂ] K :=
    LinearMap.mkContinuous
      { toFun := fun Y => (T * Y - Y * T) η
        map_add' := fun X Y => by
          simp [mul_add, add_mul, sub_add_sub_comm]
        map_smul' := fun r X => by
          have : T * (r • X) - (r • X) * T = r • (T * X - X * T) := by
            rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
          change (T * (r • X) - (r • X) * T) η = r • ((T * X - X * T) η)
          rw [this]; rfl }
      (2 * ‖T‖ * ‖η‖)
      (fun Y => by
        change ‖(T * Y - Y * T) η‖ ≤ 2 * ‖T‖ * ‖η‖ * ‖Y‖
        calc ‖(T * Y - Y * T) η‖ ≤ ‖T * Y - Y * T‖ * ‖η‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖T * Y‖ + ‖Y * T‖) * ‖η‖ :=
              mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg η)
          _ ≤ (‖T‖ * ‖Y‖ + ‖Y‖ * ‖T‖) * ‖η‖ :=
              mul_le_mul_of_nonneg_right (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
                (norm_nonneg η)
          _ = 2 * ‖T‖ * ‖η‖ * ‖Y‖ := by ring)
  have hu_bound : ∀ x ∈ M, ‖u_map x‖ ≤ (δ * ‖η‖) * ‖x‖ := by
    intro x hx
    change ‖(T * x - x * T) η‖ ≤ (δ * ‖η‖) * ‖x‖
    calc ‖(T * x - x * T) η‖ ≤ ‖T * x - x * T‖ * ‖η‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (δ * ‖x‖) * ‖η‖ :=
          mul_le_mul_of_nonneg_right (norm_comm_le_commSeminorm_mul hx) (norm_nonneg η)
      _ = (δ * ‖η‖) * ‖x‖ := by ring
  have heps : ∀ ε : ℝ, 0 < ε →
      ∑ j : Fin n, ‖(T * c j - c j * T) η‖ ^ 2 ≤
        2 * (1 + C) * (δ * ‖η‖) ^ 2 * (1 + (n : ℝ) * ε ^ 2) := by
    intro ε hε
    have hex : ∀ j : Fin n, ∃ h hinv : K →L[ℂ] K,
        h ∈ M ∧ hinv ∈ M ∧ IsSelfAdjoint h ∧ IsSelfAdjoint hinv ∧
        h * h = star (c j) * c j + ((ε ^ 2 : ℝ) : ℂ) • (1 : K →L[ℂ] K) ∧
        hinv * h = 1 ∧ h * hinv = 1 := fun j =>
      exists_reg_sqrt hVNA (mul_mem (star_mem (hcM j)) (hcM j))
        (star_mul_self_nonneg (c j)) (IsSelfAdjoint.star_mul_self (c j)) hε
    choose h hinv hhM hhinvM hh_sa hhinv_sa hhh hhinv_h hh_hinv using hex
    let v : Fin n → K →L[ℂ] K := fun j => c j * hinv j
    have hvM : ∀ j, v j ∈ M := fun j => M.mul_mem (hcM j) (hhinvM j)
    have hh_norm_sq : ∀ (j : Fin n) (z : K), ‖h j z‖ ^ 2 = ‖c j z‖ ^ 2 + ε ^ 2 * ‖z‖ ^ 2 := by
      intro j z
      have h1_eq : ⟪h j z, h j z⟫_ℂ = ⟪(h j * h j) z, z⟫_ℂ := by
        have hsa : ContinuousLinearMap.adjoint (h j) = h j := hh_sa j
        calc ⟪h j z, h j z⟫_ℂ = ⟪ContinuousLinearMap.adjoint (h j) (h j z), z⟫_ℂ := by
              rw [← adjoint_inner_left]
          _ = ⟪(h j * h j) z, z⟫_ℂ := by rw [hsa]; rfl
      have hre := congrArg Complex.re h1_eq
      rw [re_inner_self_eq_norm_sq, hhh j] at hre
      simp only [_root_.add_apply, _root_.smul_apply,
        one_apply_eq_self, inner_add_left, inner_smul_left,
        inner_star_mul_self, Complex.add_re, Complex.conj_ofReal,
        Complex.re_ofReal_mul, re_inner_self_eq_norm_sq] at hre
      exact hre
    have hv_norm : ∀ j, ‖v j‖ ≤ 1 := by
      intro j
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro z; rw [one_mul]
      have hsq : ‖v j z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        have h1_le : ‖c j (hinv j z)‖ ^ 2 ≤ ‖h j (hinv j z)‖ ^ 2 := by
          rw [hh_norm_sq j (hinv j z)]
          linarith [mul_nonneg (sq_nonneg ε) (sq_nonneg ‖hinv j z‖)]
        have h2_eq : h j (hinv j z) = z := by
          change (h j * hinv j) z = z
          rw [hh_hinv j]; rfl
        rw [h2_eq] at h1_le
        exact h1_le
      nlinarith [norm_nonneg (v j z), norm_nonneg z]
    have hvc : ∀ j, c j = v j * h j := fun j => by
      dsimp only [v]
      rw [mul_assoc, hhinv_h j, mul_one]
    have hterm_le : ∀ j, ‖(T * c j - c j * T) η‖ ^ 2 ≤
        2 * δ ^ 2 * ‖h j η‖ ^ 2 + 2 * ‖u_map (h j)‖ ^ 2 := by
      intro j
      have hderiv : T * c j - c j * T =
          (T * v j - v j * T) * h j + v j * (T * h j - h j * T) := by
        rw [hvc j]; noncomm_ring
      have htri : ‖(T * c j - c j * T) η‖ ≤
          ‖(T * v j - v j * T) (h j η)‖ + ‖v j ((T * h j - h j * T) η)‖ := by
        rw [hderiv]; exact norm_add_le _ _
      have hb1 : ‖(T * v j - v j * T) (h j η)‖ ≤ δ * ‖h j η‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (norm_comm_le_commSeminorm (hvM j) (hv_norm j)) (norm_nonneg _))
      have hb2 : ‖v j ((T * h j - h j * T) η)‖ ≤ ‖u_map (h j)‖ := by
        calc ‖v j ((T * h j - h j * T) η)‖ ≤ ‖v j‖ * ‖(T * h j - h j * T) η‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * ‖u_map (h j)‖ :=
              mul_le_mul_of_nonneg_right (hv_norm j) (norm_nonneg _)
          _ = ‖u_map (h j)‖ := one_mul _
      have hle : ‖(T * c j - c j * T) η‖ ≤ δ * ‖h j η‖ + ‖u_map (h j)‖ :=
        htri.trans (add_le_add hb1 hb2)
      nlinarith [norm_nonneg ((T * c j - c j * T) η),
        mul_nonneg hδ_nn (norm_nonneg (h j η)), norm_nonneg (u_map (h j)),
        sq_nonneg (δ * ‖h j η‖ - ‖u_map (h j)‖)]
    have hsum_h_eta : ∑ j : Fin n, ‖h j η‖ ^ 2 ≤ (1 + (n : ℝ) * ε ^ 2) * ‖η‖ ^ 2 := by
      calc ∑ j : Fin n, ‖h j η‖ ^ 2
          = ∑ j : Fin n, (‖c j η‖ ^ 2 + ε ^ 2 * ‖η‖ ^ 2) :=
              Finset.sum_congr rfl fun j _ => hh_norm_sq j η
        _ = (∑ j : Fin n, ‖c j η‖ ^ 2) + (n : ℝ) * (ε ^ 2 * ‖η‖ ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
        _ ≤ ‖η‖ ^ 2 + (n : ℝ) * (ε ^ 2 * ‖η‖ ^ 2) := by linarith [hcol η]
        _ = (1 + (n : ℝ) * ε ^ 2) * ‖η‖ ^ 2 := by ring
    have hsum_h2_norm : ‖∑ j : Fin n, h j * h j‖ ≤ 1 + (n : ℝ) * ε ^ 2 := by
      have hsa_sum : IsSelfAdjoint (∑ j : Fin n, h j * h j) := by
        change star (∑ j : Fin n, h j * h j) = ∑ j : Fin n, h j * h j
        rw [star_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [star_mul, (hh_sa j).star_eq]
      apply norm_le_of_selfAdjoint_abs_re_inner_le hsa_sum (by positivity)
      intro z
      have hinner_eq : RCLike.re ⟪(∑ j : Fin n, h j * h j) z, z⟫_ℂ =
          ∑ j : Fin n, ‖h j z‖ ^ 2 := by
        rw [_root_.sum_apply, sum_inner, map_sum]
        apply Finset.sum_congr rfl; intro j _
        have hsa : ContinuousLinearMap.adjoint (h j) = h j := hh_sa j
        have h1_eq : ⟪(h j * h j) z, z⟫_ℂ = ⟪h j z, h j z⟫_ℂ := by
          calc ⟪(h j * h j) z, z⟫_ℂ = ⟪ContinuousLinearMap.adjoint (h j) (h j z), z⟫_ℂ := by
                rw [hsa]; rfl
            _ = ⟪h j z, h j z⟫_ℂ := adjoint_inner_left _ _ _
        rw [h1_eq]
        exact re_inner_self_eq_norm_sq (h j z)
      rw [hinner_eq]
      have hnn : 0 ≤ ∑ j : Fin n, ‖h j z‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
      rw [abs_of_nonneg hnn]
      calc ∑ j : Fin n, ‖h j z‖ ^ 2
          = ∑ j : Fin n, (‖c j z‖ ^ 2 + ε ^ 2 * ‖z‖ ^ 2) :=
              Finset.sum_congr rfl fun j _ => hh_norm_sq j z
        _ = (∑ j : Fin n, ‖c j z‖ ^ 2) + (n : ℝ) * (ε ^ 2 * ‖z‖ ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
        _ ≤ ‖z‖ ^ 2 + (n : ℝ) * (ε ^ 2 * ‖z‖ ^ 2) := by linarith [hcol z]
        _ = (1 + (n : ℝ) * ε ^ 2) * ‖z‖ ^ 2 := by ring
    have hnclgi : ∑ j : Fin n, ‖u_map (h j)‖ ^ 2 ≤
        C * (δ * ‖η‖) ^ 2 * (1 + (n : ℝ) * ε ^ 2) :=
      (h1 K M hVNA u_map (δ * ‖η‖) hB_nn hu_bound n h hhM hh_sa).trans
        (mul_le_mul_of_nonneg_left hsum_h2_norm (mul_nonneg hC.le (sq_nonneg _)))
    calc ∑ j : Fin n, ‖(T * c j - c j * T) η‖ ^ 2
        ≤ ∑ j : Fin n, (2 * δ ^ 2 * ‖h j η‖ ^ 2 + 2 * ‖u_map (h j)‖ ^ 2) :=
            Finset.sum_le_sum fun j _ => hterm_le j
      _ = 2 * δ ^ 2 * (∑ j : Fin n, ‖h j η‖ ^ 2) + 2 * (∑ j : Fin n, ‖u_map (h j)‖ ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * δ ^ 2 * ((1 + (n : ℝ) * ε ^ 2) * ‖η‖ ^ 2) +
            2 * (C * (δ * ‖η‖) ^ 2 * (1 + (n : ℝ) * ε ^ 2)) :=
            add_le_add
              (mul_le_mul_of_nonneg_left hsum_h_eta (mul_nonneg (by norm_num) (sq_nonneg δ)))
              (mul_le_mul_of_nonneg_left hnclgi (by norm_num))
      _ = 2 * (1 + C) * (δ * ‖η‖) ^ 2 * (1 + (n : ℝ) * ε ^ 2) := by ring
  by_contra hlt
  push Not at hlt
  set L := ∑ j : Fin n, ‖(T * c j - c j * T) η‖ ^ 2
  set R := 2 * (1 + C) * (δ * ‖η‖) ^ 2
  have hR_nn : 0 ≤ R := by positivity
  set d := L - R
  have hd_pos : 0 < d := by linarith
  set denom := 2 * (R * (n : ℝ) + 1)
  have hdenom_pos : 0 < denom := by positivity
  set ε := Real.sqrt (d / denom)
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (div_pos hd_pos hdenom_pos)
  have hε_sq : ε ^ 2 = d / denom := Real.sq_sqrt (div_nonneg hd_pos.le hdenom_pos.le)
  have hbd := heps ε hε_pos
  have hR_n : R * ((n : ℝ) * ε ^ 2) ≤ d / 2 := by
    rw [hε_sq]
    have hle : R * (n : ℝ) ≤ R * (n : ℝ) + 1 := by linarith
    have hmul : R * ((n : ℝ) * (d / denom)) = (R * (n : ℝ)) * d / (2 * (R * (n : ℝ) + 1)) := by
      dsimp only [denom]; ring
    rw [hmul, div_le_div_iff₀ hdenom_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  linarith

private lemma amplified_comm_bound_of_cyclic
    {C : ℝ} (hC : 0 < C)
    (h1 : ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (M : StarSubalgebra ℂ (K →L[ℂ] K)),
      Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M →
      ∀ (u : (K →L[ℂ] K) →L[ℂ] K) (B : ℝ), 0 ≤ B →
        (∀ x ∈ M, ‖u x‖ ≤ B * ‖x‖) →
        ∀ (n : ℕ) (h : Fin n → K →L[ℂ] K),
          (∀ j, h j ∈ M) → (∀ j, IsSelfAdjoint (h j)) →
          ∑ j : Fin n, ‖u (h j)‖ ^ 2 ≤ C * B ^ 2 * ‖∑ j : Fin n, h j * h j‖)
    {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    (hVNA : Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M)
    {ξ : K} (p : K →L[ℂ] K) (hpM : ∀ x ∈ M, p * x = x * p) (hp1 : ‖p‖ ≤ 1) (hidem : p * p = p)
    (hCyc : ∀ w : K, p w ∈ closure (Set.range (fun x : M => (x : K →L[ℂ] K) ξ)))
    (T : K →L[ℂ] K) (hTp : T * p = T) (n : ℕ) (X : Matrix (Fin n) (Fin n) (K →L[ℂ] K))
    (D Q : PiLp 2 (fun _ : Fin n => K) →L[ℂ] PiLp 2 (fun _ : Fin n => K))
    (hX : ∀ i j, X i j ∈ M) (hD : ∀ w i, D w i = T (w i))
    (hQ : ∀ w i, Q w i = ∑ j, X i j (w j)) :
    ‖D * Q - Q * D‖ ≤
      2 * Real.sqrt (2 * (1 + C)) * commSeminorm (M : Set (K →L[ℂ] K)) T * ‖Q‖ := by
  set δ := commSeminorm (M : Set (K →L[ℂ] K)) T
  set K_col := Real.sqrt (2 * (1 + C))
  set B := 2 * K_col * δ
  have hδ_nn : 0 ≤ δ := commSeminorm_nonneg _ _
  have hK_nn : 0 ≤ K_col := Real.sqrt_nonneg _
  have hB_nn : 0 ≤ B := by positivity
  by_cases hQ0 : Q = 0
  · simp [hQ0]
  have hQ_pos : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
  have hinner_bound0 : ∀ w v : PiLp 2 (fun _ : Fin n => K), (∀ j, p (w j) = w j) →
      ‖⟪(D * Q - Q * D) w, v⟫_ℂ‖ ≤ B * ‖Q‖ * ‖w‖ * ‖v‖ := by
    intro w v hpw
    have heps : ∀ ε : ℝ, 0 < ε →
        ‖⟪(D * Q - Q * D) w, v⟫_ℂ‖ ≤
          B * ‖Q‖ * ‖w‖ * ‖v‖ +
            (B * ‖Q‖ * (Real.sqrt (n : ℝ) + ‖ξ‖) +
              ‖D * Q - Q * D‖ * Real.sqrt (n : ℝ)) * ‖v‖ * ε := by
      intro ε hε
      have happrox : ∀ j : Fin n, ∃ a : M, ‖w j - (a : K →L[ℂ] K) ξ‖ < ε := by
        intro j
        have h0 := hCyc (w j)
        rw [hpw j] at h0
        obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp h0 ε hε
        exact ⟨a, by rwa [dist_eq_norm] at ha⟩
      choose a_sub ha_dist using happrox
      let a : Fin n → K →L[ℂ] K := fun j => (a_sub j : K →L[ℂ] K)
      have haM : ∀ j, a j ∈ M := fun j => (a_sub j).2
      let w' : PiLp 2 (fun _ : Fin n => K) := WithLp.toLp 2 (fun j => a j ξ)
      have hw_diff : ‖w - w'‖ ≤ Real.sqrt (n : ℝ) * ε := by
        have hsq : ‖w - w'‖ ^ 2 ≤ (Real.sqrt (n : ℝ) * ε) ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
          calc ∑ j : Fin n, ‖(w - w') j‖ ^ 2
              = ∑ j : Fin n, ‖w j - a j ξ‖ ^ 2 := rfl
            _ ≤ ∑ _j : Fin n, ε ^ 2 :=
                Finset.sum_le_sum fun j _ =>
                  pow_le_pow_left₀ (norm_nonneg _) (ha_dist j).le 2
            _ = (n : ℝ) * ε ^ 2 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        nlinarith [norm_nonneg (w - w'), mul_nonneg (Real.sqrt_nonneg (n : ℝ)) hε.le]
      have hw'_le : ‖w'‖ ≤ ‖w‖ + Real.sqrt (n : ℝ) * ε := by
        have h1_tri : ‖w'‖ ≤ ‖w‖ + ‖w - w'‖ := by
          calc ‖w'‖ = ‖w - (w - w')‖ := by abel_nf
            _ ≤ ‖w‖ + ‖w - w'‖ := norm_sub_le _ _
        linarith
      let A : K →L[ℂ] K := ∑ j : Fin n, star (a j) * a j
      have hAM : A ∈ M := M.sum_mem fun j _ => M.mul_mem (M.star_mem' (haM j)) (haM j)
      have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun j _ => star_mul_self_nonneg (a j)
      have hA_sa : IsSelfAdjoint A := by
        change star (∑ j : Fin n, star (a j) * a j) = ∑ j : Fin n, star (a j) * a j
        rw [star_sum]
        apply Finset.sum_congr rfl; intro j _
        exact (IsSelfAdjoint.star_mul_self (a j)).star_eq
      obtain ⟨h, hinv, hhM, hhinvM, hh_sa, _hhinv_sa, hhh, hhinv_h, hh_hinv⟩ :=
        exists_reg_sqrt hVNA hAM hA_nonneg hA_sa hε
      have hh_norm_sq : ∀ z : K, ‖h z‖ ^ 2 = (∑ j : Fin n, ‖a j z‖ ^ 2) + ε ^ 2 * ‖z‖ ^ 2 := by
        intro z
        have h1_eq : ⟪h z, h z⟫_ℂ = ⟪(h * h) z, z⟫_ℂ := by
          have hsa : ContinuousLinearMap.adjoint h = h := hh_sa
          calc ⟪h z, h z⟫_ℂ = ⟪ContinuousLinearMap.adjoint h (h z), z⟫_ℂ := by
                rw [← adjoint_inner_left]
            _ = ⟪(h * h) z, z⟫_ℂ := by rw [hsa]; rfl
        have hre := congrArg Complex.re h1_eq
        rw [re_inner_self_eq_norm_sq, hhh] at hre
        simp only [A, _root_.add_apply, _root_.sum_apply,
          _root_.smul_apply, one_apply_eq_self,
          inner_add_left, sum_inner, inner_smul_left, inner_star_mul_self,
          Complex.add_re, Complex.re_sum, Complex.conj_ofReal,
          Complex.re_ofReal_mul, re_inner_self_eq_norm_sq] at hre
        exact hre
      let ta : Fin n → K →L[ℂ] K := fun j => a j * hinv
      have htaM : ∀ j, ta j ∈ M := fun j => M.mul_mem (haM j) hhinvM
      set η : K := h ξ
      have hta_eta : ∀ j, ta j η = a j ξ := fun j => by
        change (a j * hinv * h) ξ = a j ξ
        rw [mul_assoc, hhinv_h, mul_one]
      have hta_col : ∀ z : K, ∑ j : Fin n, ‖ta j z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        intro z
        have h1_le : ∑ j : Fin n, ‖a j (hinv z)‖ ^ 2 ≤ ‖h (hinv z)‖ ^ 2 := by
          rw [hh_norm_sq (hinv z)]
          linarith [mul_nonneg (sq_nonneg ε) (sq_nonneg ‖hinv z‖)]
        have h2_eq : h (hinv z) = z := by
          change (h * hinv) z = z; rw [hh_hinv]; rfl
        rw [h2_eq] at h1_le
        exact h1_le
      have hη_le : ‖η‖ ≤ ‖w‖ + (Real.sqrt (n : ℝ) + ‖ξ‖) * ε := by
        have hsq : ‖η‖ ^ 2 = ‖w'‖ ^ 2 + ε ^ 2 * ‖ξ‖ ^ 2 := by
          rw [hh_norm_sq ξ, PiLp.norm_sq_eq_of_L2]
        have h1_le : ‖η‖ ≤ ‖w'‖ + ε * ‖ξ‖ := by
          nlinarith [norm_nonneg η, norm_nonneg w', mul_nonneg hε.le (norm_nonneg ξ)]
        linarith
      let y : Fin n → K →L[ℂ] K := fun i => ((‖Q‖⁻¹ : ℝ) : ℂ) • ∑ j : Fin n, X i j * ta j
      have hyM : ∀ i, y i ∈ M := fun i =>
        M.smul_mem (M.sum_mem fun j _ => M.mul_mem (hX i j) (htaM j)) _
      have hy_col : ∀ z : K, ∑ i : Fin n, ‖y i z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        intro z
        let vz : PiLp 2 (fun _ : Fin n => K) := WithLp.toLp 2 (fun j => ta j z)
        have hQvz : ∀ i, Q vz i = (∑ j : Fin n, X i j * ta j) z := by
          intro i
          rw [hQ vz i, _root_.sum_apply]
          rfl
        have hQvz_sq : ∑ i : Fin n, ‖(∑ j : Fin n, X i j * ta j) z‖ ^ 2 ≤ ‖Q‖ ^ 2 * ‖z‖ ^ 2 := by
          calc ∑ i : Fin n, ‖(∑ j : Fin n, X i j * ta j) z‖ ^ 2
              = ∑ i : Fin n, ‖Q vz i‖ ^ 2 := Finset.sum_congr rfl fun i _ => by rw [hQvz i]
            _ = ‖Q vz‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]
            _ ≤ (‖Q‖ * ‖vz‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (Q.le_opNorm vz) 2
            _ = ‖Q‖ ^ 2 * (∑ j : Fin n, ‖ta j z‖ ^ 2) := by
                rw [mul_pow, PiLp.norm_sq_eq_of_L2]
            _ ≤ ‖Q‖ ^ 2 * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left (hta_col z) (sq_nonneg ‖Q‖)
        calc ∑ i : Fin n, ‖y i z‖ ^ 2
            = ∑ i : Fin n, (‖Q‖⁻¹ ^ 2 * ‖(∑ j : Fin n, X i j * ta j) z‖ ^ 2) := by
                apply Finset.sum_congr rfl; intro i _
                dsimp only [y]
                rw [_root_.smul_apply, norm_smul, Complex.norm_real,
                  Real.norm_of_nonneg (inv_nonneg.mpr hQ_pos.le), mul_pow]
          _ = ‖Q‖⁻¹ ^ 2 * ∑ i : Fin n, ‖(∑ j : Fin n, X i j * ta j) z‖ ^ 2 := by
                rw [← Finset.mul_sum]
          _ ≤ ‖Q‖⁻¹ ^ 2 * (‖Q‖ ^ 2 * ‖z‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hQvz_sq (sq_nonneg _)
          _ = ‖z‖ ^ 2 := by field_simp [hQ_pos.ne']
      let d_ta_vec : PiLp 2 (fun _ : Fin n => K) :=
        WithLp.toLp 2 (fun j => (T * ta j - ta j * T) η)
      have hdecomp : ⟪(D * Q - Q * D) w', v⟫_ℂ =
          ((‖Q‖ : ℝ) : ℂ) * (∑ i : Fin n, ⟪(T * y i - y i * T) η, v i⟫_ℂ) -
            ⟪Q d_ta_vec, v⟫_ℂ := by
        rw [PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _
        have hLHS_i : ((D * Q - Q * D) w') i =
            ∑ j : Fin n, (T * X i j - X i j * T) (ta j η) := by
          change D (Q w') i - Q (D w') i = _
          rw [hD (Q w') i, hQ w' i, hQ (D w') i, map_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro j _
          rw [hD w' j]
          change T (X i j (a j ξ)) - X i j (T (a j ξ)) = T (X i j (ta j η)) - X i j (T (ta j η))
          rw [hta_eta j]
        have hRHS1_i : ((‖Q‖ : ℝ) : ℂ) • ((T * y i - y i * T) η) =
            ∑ j : Fin n, (T * (X i j * ta j) - (X i j * ta j) * T) η := by
          have hcomm_y : ((‖Q‖ : ℝ) : ℂ) • (T * y i - y i * T) =
              ∑ j : Fin n, (T * (X i j * ta j) - (X i j * ta j) * T) := by
            dsimp only [y]
            rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul,
              ← Complex.ofReal_mul, mul_inv_cancel₀ hQ_pos.ne', Complex.ofReal_one, one_smul,
              Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
          simpa using congrArg (fun F : K →L[ℂ] K => F η) hcomm_y
        have hRHS2_i : Q d_ta_vec i = ∑ j : Fin n, (X i j * (T * ta j - ta j * T)) η := by
          rw [hQ d_ta_vec i]; rfl
        have hvec_eq : ((D * Q - Q * D) w') i =
            ((‖Q‖ : ℝ) : ℂ) • ((T * y i - y i * T) η) - Q d_ta_vec i := by
          rw [hLHS_i, hRHS1_i, hRHS2_i, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro j _
          have hid : (T * X i j - X i j * T) * ta j =
              (T * (X i j * ta j) - (X i j * ta j) * T) - X i j * (T * ta j - ta j * T) := by
            noncomm_ring
          exact congrArg (fun F : K →L[ℂ] K => F η) hid
        rw [hvec_eq, inner_sub_left, inner_smul_left, Complex.conj_ofReal]
      have hcol_y : ∑ i : Fin n, ‖(T * y i - y i * T) η‖ ^ 2 ≤ (K_col * δ * ‖η‖) ^ 2 := by
        have hb := column_derivation_bound hC h1 hVNA T η n y hyM hy_col
        have hsq : K_col ^ 2 = 2 * (1 + C) := Real.sq_sqrt (by positivity)
        calc ∑ i : Fin n, ‖(T * y i - y i * T) η‖ ^ 2
            ≤ 2 * (1 + C) * (δ * ‖η‖) ^ 2 := hb
          _ = K_col ^ 2 * (δ * ‖η‖) ^ 2 := by rw [hsq]
          _ = (K_col * δ * ‖η‖) ^ 2 := by ring
      have hcol_ta : ∑ j : Fin n, ‖(T * ta j - ta j * T) η‖ ^ 2 ≤ (K_col * δ * ‖η‖) ^ 2 := by
        have hb := column_derivation_bound hC h1 hVNA T η n ta htaM hta_col
        have hsq : K_col ^ 2 = 2 * (1 + C) := Real.sq_sqrt (by positivity)
        calc ∑ j : Fin n, ‖(T * ta j - ta j * T) η‖ ^ 2
            ≤ 2 * (1 + C) * (δ * ‖η‖) ^ 2 := hb
          _ = K_col ^ 2 * (δ * ‖η‖) ^ 2 := by rw [hsq]
          _ = (K_col * δ * ‖η‖) ^ 2 := by ring
      have hterm1 : ‖((‖Q‖ : ℝ) : ℂ) * (∑ i : Fin n, ⟪(T * y i - y i * T) η, v i⟫_ℂ)‖ ≤
          K_col * δ * ‖Q‖ * ‖η‖ * ‖v‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hQ_pos.le]
        let dy_vec : PiLp 2 (fun _ : Fin n => K) :=
          WithLp.toLp 2 (fun i => (T * y i - y i * T) η)
        have hsum_inner : ∑ i : Fin n, ⟪(T * y i - y i * T) η, v i⟫_ℂ = ⟪dy_vec, v⟫_ℂ := by
          rw [PiLp.inner_apply]
        have hdy_le : ‖dy_vec‖ ≤ K_col * δ * ‖η‖ := by
          have hsq : ‖dy_vec‖ ^ 2 ≤ (K_col * δ * ‖η‖) ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2]; exact hcol_y
          nlinarith [norm_nonneg dy_vec, mul_nonneg (mul_nonneg hK_nn hδ_nn) (norm_nonneg η)]
        rw [hsum_inner]
        calc ‖Q‖ * ‖⟪dy_vec, v⟫_ℂ‖ ≤ ‖Q‖ * (‖dy_vec‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) hQ_pos.le
          _ ≤ ‖Q‖ * ((K_col * δ * ‖η‖) * ‖v‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdy_le (norm_nonneg v)) hQ_pos.le
          _ = K_col * δ * ‖Q‖ * ‖η‖ * ‖v‖ := by ring
      have hterm2 : ‖⟪Q d_ta_vec, v⟫_ℂ‖ ≤ K_col * δ * ‖Q‖ * ‖η‖ * ‖v‖ := by
        have hdta_le : ‖d_ta_vec‖ ≤ K_col * δ * ‖η‖ := by
          have hsq : ‖d_ta_vec‖ ^ 2 ≤ (K_col * δ * ‖η‖) ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2]; exact hcol_ta
          nlinarith [norm_nonneg d_ta_vec, mul_nonneg (mul_nonneg hK_nn hδ_nn) (norm_nonneg η)]
        calc ‖⟪Q d_ta_vec, v⟫_ℂ‖ ≤ ‖Q d_ta_vec‖ * ‖v‖ := norm_inner_le_norm _ _
          _ ≤ (‖Q‖ * ‖d_ta_vec‖) * ‖v‖ :=
              mul_le_mul_of_nonneg_right (Q.le_opNorm _) (norm_nonneg v)
          _ ≤ (‖Q‖ * (K_col * δ * ‖η‖)) * ‖v‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdta_le hQ_pos.le) (norm_nonneg v)
          _ = K_col * δ * ‖Q‖ * ‖η‖ * ‖v‖ := by ring
      have hw'_bound : ‖⟪(D * Q - Q * D) w', v⟫_ℂ‖ ≤ B * ‖Q‖ * ‖η‖ * ‖v‖ := by
        rw [hdecomp]
        calc ‖((‖Q‖ : ℝ) : ℂ) * (∑ i : Fin n, ⟪(T * y i - y i * T) η, v i⟫_ℂ) - ⟪Q d_ta_vec, v⟫_ℂ‖
            ≤ ‖((‖Q‖ : ℝ) : ℂ) * (∑ i : Fin n, ⟪(T * y i - y i * T) η, v i⟫_ℂ)‖ +
                ‖⟪Q d_ta_vec, v⟫_ℂ‖ := norm_sub_le _ _
          _ ≤ K_col * δ * ‖Q‖ * ‖η‖ * ‖v‖ + K_col * δ * ‖Q‖ * ‖η‖ * ‖v‖ :=
              add_le_add hterm1 hterm2
          _ = B * ‖Q‖ * ‖η‖ * ‖v‖ := by dsimp only [B]; ring
      have hdiff_bound : ‖⟪(D * Q - Q * D) (w - w'), v⟫_ℂ‖ ≤
          ‖D * Q - Q * D‖ * Real.sqrt (n : ℝ) * ‖v‖ * ε := by
        calc ‖⟪(D * Q - Q * D) (w - w'), v⟫_ℂ‖
            ≤ ‖(D * Q - Q * D) (w - w')‖ * ‖v‖ := norm_inner_le_norm _ _
          _ ≤ (‖D * Q - Q * D‖ * ‖w - w'‖) * ‖v‖ :=
              mul_le_mul_of_nonneg_right ((D * Q - Q * D).le_opNorm _) (norm_nonneg v)
          _ ≤ (‖D * Q - Q * D‖ * (Real.sqrt (n : ℝ) * ε)) * ‖v‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hw_diff (norm_nonneg _)) (norm_nonneg v)
          _ = ‖D * Q - Q * D‖ * Real.sqrt (n : ℝ) * ‖v‖ * ε := by ring
      have hsplit : ⟪(D * Q - Q * D) w, v⟫_ℂ =
          ⟪(D * Q - Q * D) w', v⟫_ℂ + ⟪(D * Q - Q * D) (w - w'), v⟫_ℂ := by
        rw [← inner_add_left, ← map_add, add_sub_cancel]
      calc ‖⟪(D * Q - Q * D) w, v⟫_ℂ‖
          ≤ ‖⟪(D * Q - Q * D) w', v⟫_ℂ‖ + ‖⟪(D * Q - Q * D) (w - w'), v⟫_ℂ‖ := by
              rw [hsplit]; exact norm_add_le _ _
        _ ≤ B * ‖Q‖ * ‖η‖ * ‖v‖ + ‖D * Q - Q * D‖ * Real.sqrt (n : ℝ) * ‖v‖ * ε :=
              add_le_add hw'_bound hdiff_bound
        _ ≤ B * ‖Q‖ * (‖w‖ + (Real.sqrt (n : ℝ) + ‖ξ‖) * ε) * ‖v‖ +
              ‖D * Q - Q * D‖ * Real.sqrt (n : ℝ) * ‖v‖ * ε := by
              have hmul_nn : 0 ≤ B * ‖Q‖ := mul_nonneg hB_nn hQ_pos.le
              have hle1 : B * ‖Q‖ * ‖η‖ * ‖v‖ ≤
                  B * ‖Q‖ * (‖w‖ + (Real.sqrt (n : ℝ) + ‖ξ‖) * ε) * ‖v‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_le hmul_nn) (norm_nonneg v)
              linarith
        _ = B * ‖Q‖ * ‖w‖ * ‖v‖ +
              (B * ‖Q‖ * (Real.sqrt (n : ℝ) + ‖ξ‖) +
                ‖D * Q - Q * D‖ * Real.sqrt (n : ℝ)) * ‖v‖ * ε := by ring
    by_contra hlt
    push Not at hlt
    set L := ‖⟪(D * Q - Q * D) w, v⟫_ℂ‖
    set R := B * ‖Q‖ * ‖w‖ * ‖v‖
    set M_const := (B * ‖Q‖ * (Real.sqrt (n : ℝ) + ‖ξ‖) +
      ‖D * Q - Q * D‖ * Real.sqrt (n : ℝ)) * ‖v‖
    have hM_nn : 0 ≤ M_const := by positivity
    set ε := (L - R) / (2 * (M_const + 1))
    have hε_pos : 0 < ε := div_pos (by linarith) (by positivity)
    have hbd := heps ε hε_pos
    have hMeps : M_const * ε ≤ (L - R) / 2 := by
      dsimp only [ε]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    linarith
  have hpp : p * p = p := hidem
  have hinner_bound : ∀ w v : PiLp 2 (fun _ : Fin n => K),
      ‖⟪(D * Q - Q * D) w, v⟫_ℂ‖ ≤ B * ‖Q‖ * ‖w‖ * ‖v‖ := by
    intro w v
    let w' : PiLp 2 (fun _ : Fin n => K) := WithLp.toLp 2 (fun j => p (w j))
    have h1 : (D * Q - Q * D) w = (D * Q - Q * D) w' := by
      have hTX : ∀ i j, ∀ z, T (X i j (p z)) = T (X i j z) := by
        intro i j z
        have h2 := hpM _ (hX i j)
        change T ((X i j * p) z) = _
        rw [← h2]
        change (T * p) (X i j z) = _
        rw [hTp]
      have hT1 : ∀ z, T (p z) = T z := fun z => by
        change (T * p) z = _
        rw [hTp]
      ext i
      change D (Q w) i - Q (D w) i = D (Q w') i - Q (D w') i
      rw [hD, hD, hQ, hQ, hQ, hQ, map_sum, map_sum]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => (hTX i j (w j)).symm
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [hD, hD]
        change X i j (T (w j)) = X i j (T (p (w j)))
        rw [hT1]
    have h2 : ‖w'‖ ≤ ‖w‖ := by
      have hsq : ‖w'‖ ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        exact (p.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hp1)
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    rw [h1]
    refine (hinner_bound0 w' v fun j => ?_).trans ?_
    · change p (p (w j)) = p (w j)
      change (p * p) (w j) = _
      rw [hpp]
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (mul_nonneg hB_nn hQ_pos.le)) (norm_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB_nn hQ_pos.le)
  intro w
  set y := (D * Q - Q * D) w
  have hb := hinner_bound w y
  have hnorm_inner : ‖⟪y, y⟫_ℂ‖ = ‖y‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  rw [hnorm_inner] at hb
  by_cases hy : ‖y‖ = 0
  · rw [hy]; exact mul_nonneg (mul_nonneg hB_nn hQ_pos.le) (norm_nonneg w)
  have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)
  nlinarith


end SecC

private lemma dist_of_amp (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (M : StarSubalgebra ℂ (K →L[ℂ] K))
    (hVNA : Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M)
    (T : K →L[ℂ] K) (B : ℝ) (hB : 0 ≤ B)
    (hamp : ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) (K →L[ℂ] K))
        (D Q : PiLp 2 (fun _ : Fin n => K) →L[ℂ] PiLp 2 (fun _ : Fin n => K)),
        (∀ i j, X i j ∈ M) → (∀ w i, D w i = T (w i)) →
        (∀ w i, Q w i = ∑ j, X i j (w j)) →
        ‖D * Q - Q * D‖ ≤ B * ‖Q‖) :
    sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (K →L[ℂ] K))) ≤ B := by
  by_contra hlt
  push Not at hlt
  set d := sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (K →L[ℂ] K)))
  set r' := (B + d) / 2
  have hr'_pos : 0 < r' := by dsimp only [r']; linarith
  have hr'_gt : B < r' := by dsimp only [r']; linarith
  have hr'_lt : r' < d := by dsimp only [r']; linarith
  obtain ⟨n, u, v, hu, hv, hann, hT_gt⟩ :=
    exists_finite_rank_annihilator M T hr'_pos hr'_lt
  let S : StarSubalgebra ℂ (K →L[ℂ] K) :=
    centralizerStarSubalgebra M
  obtain ⟨Q_big, Q, hQ_norm, hQ_cent, hQ_entry, hT_comm⟩ :=
    exists_block_commutant_proj S n u v hann
  have hQ_M : ∀ i j, Q i j ∈ M := by
    intro i j
    change Q i j ∈ (M : Set (K →L[ℂ] K))
    rw [← hVNA]
    exact hQ_cent i j
  have hcomm_le :
      ‖diagOp n T * Q_big -
        Q_big * diagOp n T‖ ≤ B := by
    calc ‖diagOp n T * Q_big -
            Q_big * diagOp n T‖
        ≤ B * ‖Q_big‖ :=
          hamp n Q (diagOp n T) Q_big hQ_M
            (diagOp_apply n T) hQ_entry
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left hQ_norm hB
      _ = B := mul_one B
  have hu_norm : ‖WithLp.toLp 2 u‖ ≤ 1 := by
    have hsq : ‖WithLp.toLp 2 u‖ ^ 2 ≤ 1 := by rw [PiLp.norm_sq_eq_of_L2]; exact hu
    nlinarith [norm_nonneg (WithLp.toLp 2 u)]
  have hv_norm : ‖WithLp.toLp 2 v‖ ≤ 1 := by
    have hsq : ‖WithLp.toLp 2 v‖ ^ 2 ≤ 1 := by rw [PiLp.norm_sq_eq_of_L2]; exact hv
    nlinarith [norm_nonneg (WithLp.toLp 2 v)]
  have hval_le : ‖∑ i, ⟪T (u i), v i⟫_ℂ‖ ≤
      ‖diagOp n T * Q_big -
        Q_big * diagOp n T‖ := by
    rw [hT_comm T]
    calc ‖⟪(diagOp n T * Q_big -
              Q_big * diagOp n T)
            (WithLp.toLp 2 u), WithLp.toLp 2 v⟫_ℂ‖
        ≤ ‖(diagOp n T * Q_big -
              Q_big * diagOp n T)
            (WithLp.toLp 2 u)‖ * ‖WithLp.toLp 2 v‖ := norm_inner_le_norm _ _
      _ ≤ (‖diagOp n T * Q_big -
              Q_big * diagOp n T‖ *
            ‖WithLp.toLp 2 u‖) * ‖WithLp.toLp 2 v‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (‖diagOp n T * Q_big -
              Q_big * diagOp n T‖ * 1) * 1 := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hu_norm (norm_nonneg _)
          · exact hv_norm
          · exact norm_nonneg _
          · exact mul_nonneg (norm_nonneg _) zero_le_one
      _ = ‖diagOp n T * Q_big -
            Q_big * diagOp n T‖ := by ring
  linarith


section Kit

open ReducedWords (adjL adjR proj_commute insq Good wv)
open ReducedWords (US VS clspan_map wv_mem_U wv_mem_V good_nil)
open ReducedWords (vac_mem_U good_cons mul_U V_le_U center_zero center_mem)
open ReducedWords (wv_star words_orth U_orth_V words_dense Uperp_le_V slice)
open ReducedWords (slice_norm)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E}

/-- The commutant as a star subalgebra. -/
private def Cmt (M : StarSubalgebra ℂ (E →L[ℂ] E)) : StarSubalgebra ℂ (E →L[ℂ] E) where
  carrier := Set.centralizer (M : Set (E →L[ℂ] E))
  mul_mem' := fun {a b} ha hb X hX => by
    rw [← mul_assoc, ha X hX, mul_assoc, hb X hX, ← mul_assoc]
  one_mem' := fun X _ => by simp
  add_mem' := fun {a b} ha hb X hX => by rw [mul_add, add_mul, ha X hX, hb X hX]
  zero_mem' := fun X _ => by simp
  algebraMap_mem' := fun c X _ => by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  star_mem' := fun {a} ha X hX => by
    have h := congrArg star (ha (star X) (star_mem hX))
    simpa [star_mul] using h.symm

private lemma ip_sq {x : E →L[ℂ] E} (Ω : E) : ⟪(star x * x) Ω, Ω⟫_ℂ = ((‖x Ω‖ ^ 2 : ℝ) : ℂ) := by
  rw [← insq, mul_apply_eq_comp, adjL, star_star]

private lemma star_norm {L : StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E}
    (htr : ∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) {x : E →L[ℂ] E} (hx : x ∈ L) :
    ‖(star x) Ω‖ = ‖x Ω‖ := by
  have h1 := htr _ (star_mem hx) _ hx
  have h2 := ip_sq (x := star x) Ω
  rw [star_star] at h2
  rw [ip_sq, h2] at h1
  have h3 : ‖x Ω‖ ^ 2 = ‖(star x) Ω‖ ^ 2 := by exact_mod_cast h1
  exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h3).symm

private lemma rmul {L : StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E}
    (htr : ∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) {x g : E →L[ℂ] E} (hx : x ∈ L)
    (hg : g ∈ L) : ‖x (g Ω)‖ ≤ ‖g‖ * ‖x Ω‖ := by
  have h1 := star_norm htr (mul_mem hx hg)
  rw [star_mul, mul_apply_eq_comp, mul_apply_eq_comp] at h1
  rw [← h1, ← star_norm htr hx, ← norm_star g]
  exact (star g).le_opNorm _

private lemma sepL {L : StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E}
    (htr : ∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hcyc : Dense {ξ : E | ∃ x ∈ L, ξ = x Ω}) {x : E →L[ℂ] E} (hx : x ∈ L) (h0 : x Ω = 0) : x = 0 := by
  have hc : IsClosed {ξ : E | x ξ = 0} := isClosed_eq x.continuous continuous_const
  have h1 : {ξ : E | ∃ x ∈ L, ξ = x Ω} ⊆ {ξ : E | x ξ = 0} := by
    rintro _ ⟨g, hg, rfl⟩
    have h2 := rmul htr hx hg
    rw [h0, norm_zero, mul_zero] at h2
    exact norm_le_zero_iff.mp h2
  ext ξ
  have h3 := hc.closure_subset_iff.mpr h1 (hcyc ξ)
  exact h3

/-- An operator in the commutant acts on the trace vector as an element of the algebra. -/
private lemma cmt_vec {L : StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E}
    (htr : ∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hcyc : Dense {ξ : E | ∃ x ∈ L, ξ = x Ω})
    (hLL : Set.centralizer (Set.centralizer (L : Set (E →L[ℂ] E))) = L)
    {S : E →L[ℂ] E} (hS : S ∈ Cmt L) : ∃ b ∈ L, S Ω = b Ω := by
  have hst : ∀ X ∈ Cmt L, ‖(star X) Ω‖ ≤ ‖X Ω‖ := by
    intro X hX
    have hid : ∀ y ∈ L, ⟪(star X) Ω, y Ω⟫_ℂ = ⟪(star y) Ω, X Ω⟫_ℂ := by
      intro y hy
      have h1 : y * X = X * y := hX y hy
      rw [← adjR, ← mul_apply_eq_comp, ← h1, mul_apply_eq_comp, adjR]
    have hcl : IsClosed {w : E | ‖⟪(star X) Ω, w⟫_ℂ‖ ≤ ‖X Ω‖ * ‖w‖} :=
      isClosed_le (continuous_const.inner continuous_id).norm (continuous_const.mul continuous_norm)
    have h1 : {ξ : E | ∃ x ∈ L, ξ = x Ω} ⊆ {w : E | ‖⟪(star X) Ω, w⟫_ℂ‖ ≤ ‖X Ω‖ * ‖w‖} := by
      rintro _ ⟨y, hy, rfl⟩
      change ‖⟪(star X) Ω, y Ω⟫_ℂ‖ ≤ _
      rw [hid y hy, ← star_norm htr hy, mul_comm]
      exact norm_inner_le_norm _ _
    have h2 : ‖⟪(star X) Ω, (star X) Ω⟫_ℂ‖ ≤ ‖X Ω‖ * ‖(star X) Ω‖ :=
      hcl.closure_subset_iff.mpr h1 (hcyc ((star X) Ω))
    rw [insq, Complex.norm_real, Real.norm_of_nonneg (by positivity), sq] at h2
    by_cases h0 : ‖(star X) Ω‖ = 0
    · rw [h0]; exact norm_nonneg _
    · exact le_of_mul_le_mul_right h2 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
  let e : Cmt L →ₗ[ℂ] E :=
    { toFun := fun T => (T : E →L[ℂ] E) Ω
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f : Cmt L →ₗ[ℂ] E :=
    { toFun := fun T => (T : E →L[ℂ] E) (S Ω)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hd : DenseRange e := by
    set Z := (LinearMap.range e).topologicalClosure with hZ
    have hZc : IsClosed (Z : Set E) := Submodule.isClosed_topologicalClosure _
    haveI : CompleteSpace Z := hZc.completeSpace_coe
    have hinv : ∀ T ∈ Cmt L, ∀ z ∈ Z, T z ∈ Z := by
      intro T hT z hz
      have h1 : Set.MapsTo T (LinearMap.range e : Set E) (LinearMap.range e : Set E) := by
        rintro _ ⟨R, rfl⟩
        exact ⟨⟨T, hT⟩ * R, rfl⟩
      exact h1.closure T.continuous hz
    have hPL : Z.starProjection ∈ L := by
      rw [← SetLike.mem_coe, ← hLL]
      intro T hT
      exact proj_commute Z T (hinv T hT) (hinv _ (star_mem (show T ∈ Cmt L from hT)))
    have hΩZ : Ω ∈ Z := Submodule.le_topologicalClosure _ ⟨1, rfl⟩
    have h1 : (1 - Z.starProjection : E →L[ℂ] E) = 0 := by
      refine sepL htr hcyc (sub_mem (one_mem _) hPL) ?_
      rw [ContinuousLinearMap.sub_apply, one_apply_eq_self, Submodule.starProjection_eq_self_iff.mpr hΩZ,
        sub_self]
    intro ξ
    have h2 := congrArg (fun g : E →L[ℂ] E => g ξ) h1
    have h3 : ξ - Z.starProjection ξ = 0 := h2
    have h4 : ξ ∈ Z := by rw [sub_eq_zero.mp h3]; exact Submodule.starProjection_apply_mem _ _
    exact h4
  have hn : ∀ T, ‖f T‖ ≤ ‖S‖ * ‖e T‖ := by
    intro T
    have h1 := hst (star ((T : E →L[ℂ] E) * S)) (star_mem (mul_mem T.2 hS))
    rw [star_star, star_mul, mul_apply_eq_comp, mul_apply_eq_comp] at h1
    calc ‖f T‖ ≤ ‖(star S) ((star (T : E →L[ℂ] E)) Ω)‖ := h1
      _ ≤ ‖star S‖ * ‖(star (T : E →L[ℂ] E)) Ω‖ := (star S).le_opNorm _
      _ ≤ ‖S‖ * ‖e T‖ := by rw [norm_star]; exact mul_le_mul_of_nonneg_left (hst _ T.2) (norm_nonneg _)
  have hb : ∀ T, f.extendOfNorm e (e T) = f T := fun T => f.extendOfNorm_eq hd ⟨_, hn⟩ T
  refine ⟨f.extendOfNorm e, ?_, ?_⟩
  · rw [← SetLike.mem_coe, ← hLL]
    intro R hR
    have h1 : (fun ξ => (R * f.extendOfNorm e) ξ) = fun ξ => (f.extendOfNorm e * R) ξ := by
      refine DenseRange.equalizer hd (R * f.extendOfNorm e).continuous (f.extendOfNorm e * R).continuous ?_
      funext T
      change R (f.extendOfNorm e (e T)) = f.extendOfNorm e (R (e T))
      have h2 : R (e T) = e (⟨R, hR⟩ * T) := rfl
      rw [h2, hb, hb]; rfl
    ext ξ
    exact congrFun h1 ξ
  · have h1 := hb 1
    exact h1.symm

private lemma proj_norm_le {p : E →L[ℂ] E} (hp : IsStarProjection p) (ξ : E) : ‖p ξ‖ ≤ ‖ξ‖ := by
  have h1 : star p * p = p := by rw [hp.isSelfAdjoint.star_eq]; exact hp.isIdempotentElem.eq
  have h2 : ⟪p ξ, p ξ⟫_ℂ = ⟪p ξ, ξ⟫_ℂ := by
    rw [adjR, ← mul_apply_eq_comp, h1]
  have h3 : ‖⟪p ξ, p ξ⟫_ℂ‖ ≤ ‖p ξ‖ * ‖ξ‖ := by rw [h2]; exact norm_inner_le_norm _ _
  rw [insq, Complex.norm_real, Real.norm_of_nonneg (by positivity), sq] at h3
  by_cases h0 : ‖p ξ‖ = 0
  · rw [h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_left h3 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

private lemma tr_proj {p : E →L[ℂ] E} (hp : IsStarProjection p) (Ω : E) :
    (⟪p Ω, Ω⟫_ℂ).re = ‖p Ω‖ ^ 2 := by
  have h1 : star p * p = p := by rw [hp.isSelfAdjoint.star_eq]; exact hp.isIdempotentElem.eq
  rw [← h1, ip_sq, h1, Complex.ofReal_re]

/-- In a factor two nonzero projections are connected. -/
private lemma fac_conn {M : StarSubalgebra ℂ (E →L[ℂ] E)}
    (hM : Set.centralizer (Set.centralizer (M : Set (E →L[ℂ] E))) = M)
    (hfac : ∀ z ∈ M, (∀ x ∈ M, x * z = z * x) → ∃ c : ℂ, z = c • (1 : E →L[ℂ] E))
    {p q : E →L[ℂ] E} (hp : p ∈ M) (h : ∀ x ∈ M, q * x * p = 0) : p = 0 ∨ q = 0 := by
  set Z := (Submodule.span ℂ {ξ : E | ∃ x ∈ M, ∃ ζ, ξ = x (p ζ)}).topologicalClosure with hZ
  have hZc : IsClosed (Z : Set E) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace Z := hZc.completeSpace_coe
  have hmem : ∀ x ∈ M, ∀ ζ, x (p ζ) ∈ Z := fun x hx ζ =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, hx, ζ, rfl⟩)
  have hinv : ∀ y ∈ M, ∀ z ∈ Z, y z ∈ Z := by
    intro y hy z hz
    refine clspan_map hZc y ?_ hz
    rintro _ ⟨x, hx, ζ, rfl⟩
    exact hmem (y * x) (mul_mem hy hx) ζ
  have hinv' : ∀ T ∈ Cmt M, ∀ z ∈ Z, T z ∈ Z := by
    intro T hT z hz
    refine clspan_map hZc T ?_ hz
    rintro _ ⟨x, hx, ζ, rfl⟩
    have h1 : (x * p) * T = T * (x * p) := hT (x * p) (mul_mem hx hp)
    have h2 := congrArg (fun g : E →L[ℂ] E => g ζ) h1
    have h3 : x (p (T ζ)) = T (x (p ζ)) := h2
    rw [← h3]; exact hmem x hx _
  have hZM : Z.starProjection ∈ M := by
    rw [← SetLike.mem_coe, ← hM]
    intro T hT
    exact proj_commute Z T (hinv' T hT) (hinv' _ (star_mem (show T ∈ Cmt M from hT)))
  obtain ⟨c, hc⟩ := hfac _ hZM fun x hx => proj_commute Z x (hinv x hx) (hinv _ (star_mem hx))
  have hq : ∀ z ∈ Z, q z = 0 := by
    intro z hz
    have h1 := clspan_map (W := (⊥ : Submodule ℂ E)) isClosed_singleton q (S := {ξ : E | ∃ x ∈ M, ∃ ζ, ξ = x (p ζ)}) ?_ hz
    · exact h1
    · rintro _ ⟨x, hx, ζ, rfl⟩
      exact congrArg (fun g : E →L[ℂ] E => g ζ) (h x hx)
  by_cases hc0 : c = 0
  · left
    ext ζ
    have h1 : p ζ ∈ Z := hmem 1 (one_mem _) ζ
    rw [← Submodule.starProjection_eq_self_iff.mpr h1, hc, hc0, zero_smul]; rfl
  · right
    ext ζ
    have h1 := hq _ (Submodule.starProjection_apply_mem Z (c⁻¹ • ζ))
    rw [hc] at h1
    have h2 : (c • (1 : E →L[ℂ] E)) (c⁻¹ • ζ) = ζ := by
      change c • (c⁻¹ • ζ) = ζ
      rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]
    rw [h2] at h1; exact h1

private lemma sqle {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (sq_le_sq₀ ha hb).mp h

private lemma resq (ξ : E) : (⟪ξ, ξ⟫_ℂ).re = ‖ξ‖ ^ 2 := by rw [insq, Complex.ofReal_re]

/-- A contraction stays a contraction after the push `v (1 + (1 - v* v) / 2)`. -/
private lemma push1 {v : E →L[ℂ] E} (hv : ‖v‖ ≤ 1) :
    ‖v + (1 / 2 : ℂ) • (v * (1 - star v * v))‖ ≤ 1 := by
  set b : E →L[ℂ] E := 1 - star v * v with hb
  have hvb : star v * v = 1 - b := by rw [hb]; abel
  have hbs : star b = b := by rw [hb]; simp
  have hx : v + (1 / 2 : ℂ) • (v * b) = v * (1 + (1 / 2 : ℂ) • b) := by
    rw [mul_add, mul_one, mul_smul_comm]
  have hpos : ∀ ξ, 0 ≤ (⟪b ξ, ξ⟫_ℂ).re := by
    intro ξ
    have h1 : ‖v ξ‖ ≤ ‖ξ‖ := (v.le_opNorm ξ).trans (mul_le_of_le_one_left (norm_nonneg _) hv)
    rw [hb, ContinuousLinearMap.sub_apply, one_apply_eq_self, inner_sub_left, Complex.sub_re, resq, ip_sq,
      Complex.ofReal_re]
    nlinarith [norm_nonneg (v ξ)]
  have hid : star (v * (1 + (1 / 2 : ℂ) • b)) * (v * (1 + (1 / 2 : ℂ) • b)) =
      1 - (3 / 4 : ℂ) • (star b * b) - (1 / 4 : ℂ) • (star b * b * b) := by
    have h1 : star (v * (1 + (1 / 2 : ℂ) • b)) = (1 + (1 / 2 : ℂ) • b) * star v := by
      rw [star_mul, star_add, star_smul, hbs]; simp
    rw [h1, mul_assoc, ← mul_assoc (star v), hvb, hbs]
    simp only [mul_add, add_mul, sub_mul, mul_sub, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub,
      smul_smul, mul_assoc]
    module
  rw [hx]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => ?_
  rw [one_mul]
  refine sqle (norm_nonneg _) (norm_nonneg _) ?_
  have h1 := congrArg Complex.re (ip_sq (x := v * (1 + (1 / 2 : ℂ) • b)) ξ)
  rw [hid, Complex.ofReal_re, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply, inner_sub_left,
    inner_sub_left, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, inner_smul_left, inner_smul_left,
    one_apply_eq_self, insq, ip_sq] at h1
  have h2 : ⟪(star b * b * b) ξ, ξ⟫_ℂ = ⟪b (b ξ), b ξ⟫_ℂ := by
    rw [mul_assoc, mul_apply_eq_comp, adjL, star_star]; rfl
  rw [h2] at h1
  have h3 : (starRingEnd ℂ) (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) := by
    rw [show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
  have h4 : (starRingEnd ℂ) (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
  rw [h3, h4, Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re,
    Complex.ofReal_re] at h1
  rw [← h1]
  nlinarith [hpos (b ξ), sq_nonneg ‖b ξ‖]

private lemma push2 {v : E →L[ℂ] E} (hv : ‖v‖ ≤ 1) :
    ‖v - (1 / 2 : ℂ) • (v * (1 - star v * v))‖ ≤ 1 := by
  have hx : v - (1 / 2 : ℂ) • (v * (1 - star v * v)) = (1 / 2 : ℂ) • (v + v * (star v * v)) := by
    rw [mul_sub, mul_one]; module
  have h1 : ‖v * (star v * v)‖ ≤ 1 := by
    calc _ ≤ ‖v‖ * (‖star v‖ * ‖v‖) := (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 := by
        rw [norm_star]
        exact mul_le_one₀ hv (by positivity) (mul_le_one₀ hv (norm_nonneg _) hv)
  rw [hx, norm_smul]
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h2]
  linarith [norm_add_le v (v * (star v * v))]

/-- Comparison of projections in a factor, from an extreme point of a weakly compact set. -/
private lemma compare {M : StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E}
    (hM : Set.centralizer (Set.centralizer (M : Set (E →L[ℂ] E))) = M)
    (hfac : ∀ z ∈ M, (∀ x ∈ M, x * z = z * x) → ∃ c : ℂ, z = c • (1 : E →L[ℂ] E))
    (htr : ∀ x ∈ M, ∀ y ∈ M, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hsep : ∀ x ∈ M, x Ω = 0 → x = 0)
    {p q : E →L[ℂ] E} (hp : p ∈ M) (hq : q ∈ M) (hpp : IsStarProjection p) (hqp : IsStarProjection q)
    (hle : (⟪p Ω, Ω⟫_ℂ).re ≤ (⟪q Ω, Ω⟫_ℂ).re) : ∃ v ∈ M, star v * v = p ∧ q * v = v := by
  have hps := hpp.isSelfAdjoint.star_eq
  have hqs := hqp.isSelfAdjoint.star_eq
  have hp2 := hpp.isIdempotentElem.eq
  have hq2 := hqp.isIdempotentElem.eq
  let S : Set (E →L[ℂ] E) := {v | v ∈ M ∧ ‖v‖ ≤ 1 ∧ q * v = v ∧ v * p = v}
  have hScpt : IsCompact (ContinuousLinearMapWOT.ofCLM '' S : Set (E →WOT[ℂ] E)) := by
    have h1 : (ContinuousLinearMapWOT.ofCLM '' S : Set (E →WOT[ℂ] E)) =
        (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : E →L[ℂ] E) 1) ∩
        ((ContinuousLinearMapWOT.ofCLM '' Set.centralizer (Set.centralizer (M : Set (E →L[ℂ] E)))) ∩
        ((⋂ a : E, ⋂ b : E, {A : E →WOT[ℂ] E | (innerSL ℂ (q b)) (A a) = (innerSL ℂ b) (A a)}) ∩
         (⋂ a : E, ⋂ b : E, {A : E →WOT[ℂ] E | (innerSL ℂ b) (A (p a)) = (innerSL ℂ b) (A a)}))) := by
      ext A
      constructor
      · rintro ⟨v, ⟨h1, h2, h3, h4⟩, rfl⟩
        refine ⟨⟨v, by simpa using h2, rfl⟩, ⟨v, by rw [hM]; exact h1, rfl⟩, ?_, ?_⟩
        · refine Set.mem_iInter.mpr fun a => Set.mem_iInter.mpr fun b => ?_
          change ⟪q b, v a⟫_ℂ = ⟪b, v a⟫_ℂ
          rw [adjL, hqs, ← mul_apply_eq_comp, h3]
        · refine Set.mem_iInter.mpr fun a => Set.mem_iInter.mpr fun b => ?_
          change ⟪b, v (p a)⟫_ℂ = ⟪b, v a⟫_ℂ
          rw [← mul_apply_eq_comp, h4]
      · rintro ⟨⟨v, hv1, rfl⟩, ⟨w, hw, hvw⟩, h3, h4⟩
        have hwv : w = v := ContinuousLinearMapWOT.ofCLM_injective hvw
        subst hwv
        rw [hM] at hw
        refine ⟨w, ⟨hw, by simpa using hv1, ?_, ?_⟩, rfl⟩
        · ext a
          refine ext_inner_left ℂ fun b => ?_
          have h5 : ⟪q b, w a⟫_ℂ = ⟪b, w a⟫_ℂ := Set.mem_iInter.mp (Set.mem_iInter.mp h3 a) b
          rw [mul_apply_eq_comp, adjR, hqs, h5]
        · ext a
          refine ext_inner_left ℂ fun b => ?_
          exact Set.mem_iInter.mp (Set.mem_iInter.mp h4 a) b
    rw [h1]
    refine (isCompact_closedBall_wot 0 zero_le_one).inter_right ?_
    refine (isClosed_centralizer_wot _).inter (IsClosed.inter ?_ ?_)
    · exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq
        (ContinuousLinearMapWOT.continuous_dual_apply a (innerSL ℂ (q b)))
        (ContinuousLinearMapWOT.continuous_dual_apply a (innerSL ℂ b))
    · exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq
        (ContinuousLinearMapWOT.continuous_dual_apply (p a) (innerSL ℂ b))
        (ContinuousLinearMapWOT.continuous_dual_apply a (innerSL ℂ b))
  have hSne : (ContinuousLinearMapWOT.ofCLM '' S : Set (E →WOT[ℂ] E)).Nonempty :=
    ⟨_, 0, ⟨zero_mem _, by simp, by simp, by simp⟩, rfl⟩
  obtain ⟨_, ⟨v, hvS, rfl⟩, hext⟩ := hScpt.extremePoints_nonempty (E := E →WOT[ℂ] E) hSne
  have hex : ∀ c : E →L[ℂ] E, v + c ∈ S → v - c ∈ S → c = 0 := by
    intro c h1 h2
    have h3 := hext (Set.mem_image_of_mem _ h1) (Set.mem_image_of_mem _ h2) ⟨1 / 2, 1 / 2, by norm_num, by norm_num,
      by norm_num, by
        apply ContinuousLinearMapWOT.toCLM_injective
        change (1 / 2 : ℝ) • (v + c) + (1 / 2 : ℝ) • (v - c) = v
        module⟩
    have h4 : v + c = v := ContinuousLinearMapWOT.ofCLM_injective (by first | exact h3 | exact h3.1)
    simpa using h4
  obtain ⟨hvM, hv1, hqv, hvp⟩ := hvS
  set a := star v * v with ha
  have haM : a ∈ M := mul_mem (star_mem hvM) hvM
  have hpa : p * a = a := by
    have h1 := congrArg star hvp
    rw [star_mul, hps] at h1
    rw [ha, ← mul_assoc, h1]
  have hap : a * p = a := by rw [ha, mul_assoc, hvp]
  have hcM : v * (1 - a) ∈ M := mul_mem hvM (sub_mem (one_mem _) haM)
  have hc1 : q * (v * (1 - a)) = v * (1 - a) := by rw [← mul_assoc, hqv]
  have hc2 : (v * (1 - a)) * p = v * (1 - a) := by
    rw [mul_assoc, sub_mul, one_mul, hap, mul_sub, mul_sub, hvp, mul_one]
  have hva : v * a = v := by
    have h1 := hex ((1 / 2 : ℂ) • (v * (1 - a)))
      ⟨add_mem hvM (M.smul_mem hcM _), push1 hv1, by rw [mul_add, mul_smul_comm, hc1, hqv],
        by rw [add_mul, smul_mul_assoc, hc2, hvp]⟩
      ⟨sub_mem hvM (M.smul_mem hcM _), push2 hv1, by rw [mul_sub, mul_smul_comm, hc1, hqv],
        by rw [sub_mul, smul_mul_assoc, hc2, hvp]⟩
    have h2 : v * (1 - a) = 0 := (smul_eq_zero.mp h1).resolve_left (by norm_num)
    rw [mul_sub, mul_one, sub_eq_zero] at h2
    exact h2.symm
  have has : star a = a := by rw [ha, star_mul, star_star]
  have haa : a * a = a := by
    calc a * a = star v * (v * a) := by rw [ha, mul_assoc]
      _ = a := by rw [hva]
  have hav : a * star v = star v := by
    have h1 := congrArg star hva
    rwa [star_mul, has] at h1
  have hvv : star v * (q - v * star v) = 0 := by
    have h1 := congrArg star hqv
    rw [star_mul, hqs] at h1
    rw [mul_sub, h1, ← mul_assoc, ← ha, hav, sub_self]
  have hkey : ∀ x ∈ M, (q - v * star v) * x * (p - a) = 0 := by
    intro x hx
    set c := (q - v * star v) * x * (p - a) with hc
    have hcM : c ∈ M := mul_mem (mul_mem (sub_mem hq (mul_mem hvM (star_mem hvM))) hx) (sub_mem hp haM)
    have hqd : q * (q - v * star v) = q - v * star v := by rw [mul_sub, hq2, ← mul_assoc, hqv]
    have hdp : (p - a) * p = p - a := by rw [sub_mul, hp2, hap]
    have hda : (p - a) * a = 0 := by rw [sub_mul, hpa, haa, sub_self]
    have hqc : q * c = c := by rw [hc, ← mul_assoc, ← mul_assoc, hqd]
    have hcp : c * p = c := by rw [hc, mul_assoc, hdp]
    have hvc : star v * c = 0 := by rw [hc, ← mul_assoc, ← mul_assoc, hvv, zero_mul, zero_mul]
    have hca : c * a = 0 := by rw [hc, mul_assoc, hda, mul_zero]
    have hbd : ∀ t : ℂ, ‖t‖ * ‖c‖ ≤ 1 → ‖v + t • c‖ ≤ 1 := by
      intro t ht
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => ?_
      rw [one_mul]
      refine sqle (norm_nonneg _) (norm_nonneg _) ?_
      have e1 : v ξ = v (a ξ) := by rw [← mul_apply_eq_comp, hva]
      have e2 : c ξ = c (ξ - a ξ) := by rw [map_sub, ← mul_apply_eq_comp c a, hca]; simp
      have e3 : ⟪v ξ, (t • c) ξ⟫_ℂ = 0 := by
        have h1 : (star v) (c ξ) = 0 := congrArg (fun g : E →L[ℂ] E => g ξ) hvc
        rw [ContinuousLinearMap.smul_apply, inner_smul_right, adjL, h1, inner_zero_right, mul_zero]
      have e4 : ⟪a ξ, ξ - a ξ⟫_ℂ = 0 := by
        rw [adjL, has, map_sub, ← mul_apply_eq_comp a a, haa, sub_self, inner_zero_right]
      have n1 := norm_add_sq (𝕜 := ℂ) (v ξ) ((t • c) ξ)
      have n2 := norm_add_sq (𝕜 := ℂ) (a ξ) (ξ - a ξ)
      rw [e3] at n1
      rw [e4, add_sub_cancel] at n2
      simp only [map_zero, mul_zero, add_zero] at n1 n2
      have b1 : ‖v ξ‖ ≤ ‖a ξ‖ := by
        rw [e1]; exact (v.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hv1)
      have b2 : ‖(t • c) ξ‖ ≤ ‖ξ - a ξ‖ := by
        rw [ContinuousLinearMap.smul_apply, e2, norm_smul]
        calc ‖t‖ * ‖c (ξ - a ξ)‖ ≤ ‖t‖ * (‖c‖ * ‖ξ - a ξ‖) :=
              mul_le_mul_of_nonneg_left (c.le_opNorm _) (norm_nonneg _)
          _ = (‖t‖ * ‖c‖) * ‖ξ - a ξ‖ := by ring
          _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) ht
      rw [ContinuousLinearMap.add_apply, n1, n2]
      nlinarith [norm_nonneg (v ξ), norm_nonneg ((t • c) ξ)]
    have hmem : ∀ t : ℂ, ‖t‖ * ‖c‖ ≤ 1 → v + t • c ∈ S := fun t ht =>
      ⟨add_mem hvM (M.smul_mem hcM _), hbd t ht, by rw [mul_add, mul_smul_comm, hqc, hqv],
        by rw [add_mul, smul_mul_assoc, hcp, hvp]⟩
    set t : ℂ := (((‖c‖ + 1)⁻¹ : ℝ) : ℂ) with ht
    have htn : ‖t‖ * ‖c‖ ≤ 1 := by
      rw [ht, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
      linarith
    have h1 := hex (t • c) (hmem t htn) (by
      have := hmem (-t) (by rwa [norm_neg])
      rwa [neg_smul, ← sub_eq_add_neg] at this)
    refine (smul_eq_zero.mp h1).resolve_left ?_
    rw [ht]
    exact_mod_cast (by positivity : ((‖c‖ + 1)⁻¹ : ℝ) ≠ 0)
  rcases fac_conn hM hfac (sub_mem hp haM) hkey with h1 | h1
  · exact ⟨v, hvM, (sub_eq_zero.mp h1).symm, hqv⟩
  · refine ⟨v, hvM, ?_, hqv⟩
    have hqe : q = v * star v := sub_eq_zero.mp h1
    have t1 : ⟪a Ω, Ω⟫_ℂ = ⟪q Ω, Ω⟫_ℂ := by rw [hqe, ha]; exact htr _ (star_mem hvM) _ hvM
    have hdp : IsStarProjection (p - a) := by
      refine ⟨?_, ?_⟩
      · change (p - a) * (p - a) = p - a
        rw [mul_sub, sub_mul, sub_mul, hp2, hap, hpa, haa, sub_self, sub_zero]
      · change star (p - a) = p - a
        rw [star_sub, hps, has]
    have t2 := tr_proj hdp Ω
    rw [ContinuousLinearMap.sub_apply, inner_sub_left, Complex.sub_re, t1] at t2
    have t3 : ‖p Ω - a Ω‖ = 0 := by
      have := sq_nonneg ‖p Ω - a Ω‖
      exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    exact (sub_eq_zero.mp (hsep _ (sub_mem hp haM) (norm_eq_zero.mp t3))).symm

private lemma isom_e {v e : E →L[ℂ] E} (hee : e * e = e) (hes : star e = e) (h : star v * v = e) : v * e = v := by
  have h1 : star (v * e - v) * (v * e - v) = 0 := by
    rw [star_sub, star_mul, hes, sub_mul, mul_sub, mul_sub]
    have a1 : e * star v * (v * e) = e := by
      rw [mul_assoc, ← mul_assoc (star v), h, hee, hee]
    have a2 : e * star v * v = e := by rw [mul_assoc, h, hee]
    have a3 : star v * (v * e) = e := by rw [← mul_assoc, h, hee]
    rw [a1, a2, a3, h]; simp
  exact sub_eq_zero.mp ((CStarRing.star_mul_self_eq_zero_iff _).mp h1)

/-- Range projections of a finite orthogonal family of isometries on `e E`. -/
private lemma psum {M : StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E}
    (htr : ∀ x ∈ M, ∀ y ∈ M, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) {e : E →L[ℂ] E}
    (hep : IsStarProjection e) (v : ℕ → E →L[ℂ] E) (k : ℕ)
    (h1 : ∀ i < k, v i ∈ M ∧ star (v i) * v i = e) (h2 : ∀ i < k, ∀ j < k, i ≠ j → star (v i) * v j = 0) :
    ∃ P ∈ M, P = ∑ i ∈ Finset.range k, v i * star (v i) ∧ IsStarProjection P ∧
      (∀ j < k, P * v j = v j) ∧ ⟪P Ω, Ω⟫_ℂ = k * ⟪e Ω, Ω⟫_ℂ := by
  set P := ∑ i ∈ Finset.range k, v i * star (v i) with hP
  have hPM : P ∈ M := sum_mem fun i hi =>
    mul_mem (h1 i (Finset.mem_range.mp hi)).1 (star_mem (h1 i (Finset.mem_range.mp hi)).1)
  have hPs : star P = P := by rw [hP, star_sum]; simp
  have hPv : ∀ j < k, P * v j = v j := by
    intro j hj
    rw [hP, Finset.sum_mul, Finset.sum_eq_single j]
    · rw [mul_assoc, (h1 j hj).2]
      exact isom_e hep.isIdempotentElem.eq hep.isSelfAdjoint.star_eq (h1 j hj).2
    · intro i hi hij
      rw [mul_assoc, h2 i (Finset.mem_range.mp hi) j hj hij, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr hj) h
  have hPP : P * P = P := by
    nth_rewrite 2 [hP]
    rw [Finset.mul_sum, hP]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← hP, ← mul_assoc, hPv i (Finset.mem_range.mp hi)]
  refine ⟨P, hPM, rfl, ⟨hPP, hPs⟩, hPv, ?_⟩
  rw [hP, ContinuousLinearMap.sum_apply, sum_inner, Finset.sum_congr rfl (g := fun _ => ⟪e Ω, Ω⟫_ℂ)]
  · simp
  · intro i hi
    have h3 := h1 i (Finset.mem_range.mp hi)
    rw [htr _ h3.1 _ (star_mem h3.1), h3.2]

private lemma units {M : StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E} (hΩ : ‖Ω‖ = 1)
    (hM : Set.centralizer (Set.centralizer (M : Set (E →L[ℂ] E))) = M)
    (hfac : ∀ z ∈ M, (∀ x ∈ M, x * z = z * x) → ∃ c : ℂ, z = c • (1 : E →L[ℂ] E))
    (htr : ∀ x ∈ M, ∀ y ∈ M, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hsep : ∀ x ∈ M, x Ω = 0 → x = 0) {e : E →L[ℂ] E} (he : e ∈ M) (hep : IsStarProjection e) {N : ℕ}
    (hN : 0 < N) (heτ : ⟪e Ω, Ω⟫_ℂ = 1 / (N : ℂ)) :
    ∃ v : ℕ → E →L[ℂ] E, (∀ i < N, v i ∈ M ∧ star (v i) * v i = e) ∧
      (∀ i < N, ∀ j < N, i ≠ j → star (v i) * v j = 0) ∧ ∑ i ∈ Finset.range N, v i * star (v i) = 1 := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h11 : ⟪(1 : E →L[ℂ] E) Ω, Ω⟫_ℂ = 1 := by rw [one_apply_eq_self, insq, hΩ]; simp
  have main : ∀ k ≤ N, ∃ v : ℕ → E →L[ℂ] E, (∀ i < k, v i ∈ M ∧ star (v i) * v i = e) ∧
      (∀ i < k, ∀ j < k, i ≠ j → star (v i) * v j = 0) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨fun _ => 0, by simp, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨v, h1, h2⟩ := ih (by omega)
      obtain ⟨P, hPM, -, hPp, hPv, hPτ⟩ := psum htr hep v k h1 h2
      have hQp : IsStarProjection (1 - P) := hPp.one_sub
      have hle : (⟪e Ω, Ω⟫_ℂ).re ≤ (⟪(1 - P) Ω, Ω⟫_ℂ).re := by
        rw [ContinuousLinearMap.sub_apply, inner_sub_left, h11, hPτ, heτ]
        have e1 : (1 : ℂ) / (N : ℂ) = ((1 / N : ℝ) : ℂ) := by push_cast; rfl
        have e2 : (1 : ℂ) - k * (1 / (N : ℂ)) = ((1 - k * (1 / N) : ℝ) : ℂ) := by push_cast; rfl
        rw [e2, e1, Complex.ofReal_re, Complex.ofReal_re]
        have hk' : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
        have : ((k : ℝ) + 1) * (1 / N) ≤ 1 := by
          rw [mul_one_div, div_le_one hNr]; exact hk'
        linarith
      obtain ⟨w, hwM, hw1, hw2⟩ := compare hM hfac htr hsep he (sub_mem (one_mem _) hPM) hep hQp hle
      have hvw : ∀ i < k, star (v i) * w = 0 := by
        intro i hi
        have h3 : star (v i) * P = star (v i) := by
          have := congrArg star (hPv i hi)
          rwa [star_mul, hPp.isSelfAdjoint.star_eq] at this
        rw [← hw2, ← mul_assoc, mul_sub, mul_one, h3, sub_self, zero_mul]
      have hwv : ∀ i < k, star w * v i = 0 := by
        intro i hi
        have := congrArg star (hvw i hi)
        rwa [star_mul, star_star, star_zero] at this
      refine ⟨fun i => if i = k then w else v i, ?_, ?_⟩
      · intro i hi
        by_cases hik : i = k
        · simp only [hik, if_true]; exact ⟨hwM, hw1⟩
        · simp only [hik, if_false]; exact h1 i (by omega)
      · intro i hi j hj hij
        by_cases hik : i = k
        · have hjk : j ≠ k := by omega
          simp only [hik, hjk, if_true, if_false]; exact hwv j (by omega)
        · by_cases hjk : j = k
          · simp only [hik, hjk, if_true, if_false]; exact hvw i (by omega)
          · simp only [hik, hjk, if_false]; exact h2 i (by omega) j (by omega) hij
  obtain ⟨v, h1, h2⟩ := main N le_rfl
  obtain ⟨P, hPM, hPe, hPp, hPv, hPτ⟩ := psum htr hep v N h1 h2
  refine ⟨v, h1, h2, ?_⟩
  rw [← hPe]
  have h3 := tr_proj hPp.one_sub Ω
  rw [ContinuousLinearMap.sub_apply, inner_sub_left, h11, hPτ, heτ, mul_one_div_cancel hNc, sub_self, Complex.zero_re] at h3
  have h4 : (1 - P) Ω = 0 := by
    rw [ContinuousLinearMap.sub_apply]
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h3.symm)
  exact (sub_eq_zero.mp (hsep _ (sub_mem (one_mem _) hPM) h4)).symm

/-- Diagonal matrices of arbitrarily large size inside `D`, with the normalized trace. -/
private lemma exists_diag {D : StarSubalgebra ℂ (E →L[ℂ] E)} {F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)}
    {Ω : E} (hΩ : ‖Ω‖ = 1)
    (htr : ∀ x ∈ D, ∀ y ∈ D, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ))
    (hD : Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = D) (n₀ : ℕ) :
    ∃ n, n₀ ≤ n ∧ 0 < n ∧ ∃ Δ : (Fin n → ℂ) → (E →L[ℂ] E), (∀ g, Δ g ∈ D) ∧
      (∀ g h, Δ (g * h) = Δ g * Δ h) ∧ (∀ g, Δ (star g) = star (Δ g)) ∧ (∀ (a : ℂ) g, Δ (a • g) = a • Δ g) ∧
      (∀ g, ⟪(Δ g) Ω, Ω⟫_ℂ = starRingEnd ℂ ((∑ i, g i) / n)) ∧
      ∀ x : E →L[ℂ] E, (∀ i, Δ (Pi.single i 1) * x = 0) → x = 0 := by
  obtain ⟨n, hn, ⟨φ⟩⟩ := hFm (n₀ + 1)
  have hn0 : 0 < n := by omega
  have hFD : ∀ x ∈ F (n₀ + 1), x ∈ D := by
    intro x hx
    rw [← SetLike.mem_coe, ← hD]
    exact Set.subset_centralizer_centralizer (Set.mem_iUnion.mpr ⟨_, hx⟩)
  let ψ : Matrix (Fin n) (Fin n) ℂ → (E →L[ℂ] E) := fun X => (φ.symm X : E →L[ℂ] E)
  have hψD : ∀ X, ψ X ∈ D := fun X => hFD _ (φ.symm X).2
  have hψm : ∀ X Y, ψ (X * Y) = ψ X * ψ Y := by intro X Y; simp [ψ]
  have hψa : ∀ X Y, ψ (X + Y) = ψ X + ψ Y := by intro X Y; simp [ψ]
  have hψs : ∀ (a : ℂ) X, ψ (a • X) = a • ψ X := by intro a X; simp [ψ]
  have hψst : ∀ X, ψ (star X) = star (ψ X) := by
    intro X; change ((φ.symm (star X) : F (n₀ + 1)) : E →L[ℂ] E) = _; rw [map_star]; rfl
  have hψ1 : ψ 1 = 1 := by simp [ψ]
  let f : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun X => ⟪Ω, (ψ X) Ω⟫_ℂ
      map_add' := by intro X Y; rw [hψa, ContinuousLinearMap.add_apply, inner_add_right]
      map_smul' := by
        intro a X; rw [hψs, ContinuousLinearMap.smul_apply, inner_smul_right]; rfl }
  have hfc : ∀ X, ⟪(ψ X) Ω, Ω⟫_ℂ = starRingEnd ℂ (f X) := by
    intro X; exact (inner_conj_symm _ _).symm
  have hft : ∀ X Y, f (X * Y) = f (Y * X) := by
    intro X Y
    have h1 := htr _ (hψD X) _ (hψD Y)
    rw [← hψm, ← hψm, hfc, hfc] at h1
    exact (starRingEnd ℂ).injective h1
  have hf1 : f 1 = 1 := by
    change ⟪Ω, (ψ 1) Ω⟫_ℂ = 1
    rw [hψ1, one_apply_eq_self, inner_self_eq_norm_sq_to_K, hΩ]; simp
  have hdd : ∀ a b : Fin n, f (Matrix.single a a 1) = f (Matrix.single b b 1) := by
    intro a b
    have h1 := hft (Matrix.single a b 1) (Matrix.single b a 1)
    simpa using h1
  have hdiag : ∀ g : Fin n → ℂ, Matrix.diagonal g = ∑ i, g i • Matrix.single i i (1 : ℂ) := by
    intro g
    rw [← Matrix.sum_single_eq_diagonal]
    simp
  let a₀ : Fin n := ⟨0, hn0⟩
  have hfd : ∀ g : Fin n → ℂ, f (Matrix.diagonal g) = (∑ i, g i) * f (Matrix.single a₀ a₀ 1) := by
    intro g
    rw [hdiag, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, hdd i a₀]
  have hval : f (Matrix.single a₀ a₀ 1) = 1 / n := by
    have h1 := hfd (fun _ => 1)
    rw [show (Matrix.diagonal (fun _ : Fin n => (1 : ℂ))) = 1 from Matrix.diagonal_one, hf1] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    rw [eq_div_iff this, mul_comm]; exact h1.symm
  refine ⟨n, by omega, hn0, fun g => ψ (Matrix.diagonal g), fun g => hψD _, ?_, ?_, ?_, ?_, ?_⟩
  · intro g h
    rw [← hψm, Matrix.diagonal_mul_diagonal]; rfl
  · intro g
    rw [← hψst, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  · intro a g
    rw [← hψs, ← Matrix.diagonal_smul]
  · intro g
    rw [hfc, hfd, hval, mul_one_div]
  · intro x hx
    have h1 : ψ (∑ i : Fin n, Matrix.diagonal (Pi.single i (1 : ℂ))) = 1 := by
      rw [← hψ1]; congr 1
      ext a b
      rw [Matrix.sum_apply]
      by_cases hab : a = b
      · subst hab; simp [Matrix.diagonal_apply_eq, Pi.single_apply]
      · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
    have h2 : ∀ s : Finset (Fin n), ψ (∑ i ∈ s, Matrix.diagonal (Pi.single i (1 : ℂ))) * x = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [ψ]
      | insert a s ha ih => rw [Finset.sum_insert ha, hψa, add_mul, ih, add_zero]; exact hx a
    have h3 := h2 Finset.univ
    rwa [h1, one_mul] at h3

/-- `D` has unitaries that are almost orthogonal to a given finite set. -/
private lemma small_unitary {D : StarSubalgebra ℂ (E →L[ℂ] E)} {F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)}
    {Ω : E} (hΩ : ‖Ω‖ = 1)
    (htr : ∀ x ∈ D, ∀ y ∈ D, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ))
    (hD : Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = D)
    (S : Finset E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u ∈ D, star u * u = 1 ∧ ∀ s ∈ S, ‖⟪u Ω, s⟫_ℂ‖ ≤ δ := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge ((∑ s ∈ S, ‖s‖ ^ 2) / δ ^ 2)
  obtain ⟨n, hn, hn0, Δ, hΔD, hΔm, hΔst, -, hΔτ, hΔ1⟩ := exists_diag hΩ htr hFm hD n₀
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hone : Δ 1 = 1 := by
    have h1 : (1 - Δ 1 : E →L[ℂ] E) = 0 := hΔ1 _ fun i => by
      rw [mul_sub, mul_one, ← hΔm, mul_one, sub_self]
    exact (sub_eq_zero.mp h1).symm
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n) with hζ
  have hprim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn0.ne'
  have hζn : ‖ζ‖ = 1 := hprim.norm'_eq_one hn0.ne'
  have hcz : starRingEnd ℂ ζ * ζ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζn]; simp
  let g : ℕ → Fin n → ℂ := fun m i => (ζ ^ m) ^ (i : ℕ)
  have hgu : ∀ m, star (g m) * g m = 1 := by
    intro m
    funext i
    change starRingEnd ℂ ((ζ ^ m) ^ (i : ℕ)) * (ζ ^ m) ^ (i : ℕ) = 1
    rw [map_pow, map_pow, ← mul_pow, ← mul_pow, hcz, one_pow, one_pow]
  have hsum : ∀ m < n, ∀ l < n, m ≠ l → ∑ i, (star (g l) * g m) i = 0 := by
    intro m hm l hl hml
    set w : ℂ := (starRingEnd ℂ ζ) ^ l * ζ ^ m with hw
    have h1 : ∀ i : Fin n, (star (g l) * g m) i = w ^ (i : ℕ) := by
      intro i
      change starRingEnd ℂ ((ζ ^ l) ^ (i : ℕ)) * (ζ ^ m) ^ (i : ℕ) = _
      rw [map_pow, map_pow, ← mul_pow]
    rw [Finset.sum_congr rfl fun i _ => h1 i, Fin.sum_univ_eq_sum_range (fun i => w ^ i) n]
    have hw1 : w ≠ 1 := by
      intro h
      have h2 : ζ ^ l * w = ζ ^ m := by
        rw [hw, ← mul_assoc, ← mul_pow, mul_comm ζ, hcz, one_pow, one_mul]
      rw [h, mul_one] at h2
      exact hml (hprim.pow_inj hm hl h2.symm)
    have hwn : w ^ n = 1 := by
      rw [hw, mul_pow, ← pow_mul, ← pow_mul, mul_comm l, mul_comm m, pow_mul, pow_mul, ← map_pow, hprim.pow_eq_one]
      simp
    have h3 := mul_geom_sum w n
    rw [hwn, sub_self] at h3
    exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hw1)
  have hip : ∀ m l, ⟪(Δ (g m)) Ω, (Δ (g l)) Ω⟫_ℂ = starRingEnd ℂ ((∑ i, (star (g l) * g m) i) / n) := by
    intro m l
    rw [← hΔτ, hΔm, hΔst, mul_apply_eq_comp, adjL (star _), star_star]
  have hU : ∀ m, star (Δ (g m)) * Δ (g m) = 1 := fun m => by rw [← hΔst, ← hΔm, hgu, hone]
  have hon : Orthonormal ℂ (fun m : Fin n => (Δ (g m)) Ω) := by
    rw [orthonormal_iff_ite]
    intro m l
    rw [hip]
    by_cases hml : m = l
    · subst hml
      rw [hgu]; simp [hnc]
    · rw [hsum m m.2 l l.2 (fun h => hml (Fin.ext h))]; simp [hml]
  have hB : ∑ m : Fin n, ∑ s ∈ S, ‖⟪(Δ (g m)) Ω, s⟫_ℂ‖ ^ 2 ≤ ∑ s ∈ S, ‖s‖ ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun s _ => hon.sum_inner_products_le s
  by_contra hno
  push Not at hno
  have hbig : ∀ m : Fin n, δ ^ 2 < ∑ s ∈ S, ‖⟪(Δ (g m)) Ω, s⟫_ℂ‖ ^ 2 := by
    intro m
    obtain ⟨s, hs, h1⟩ := hno _ (hΔD (g m)) (hU m)
    calc δ ^ 2 < ‖⟪(Δ (g m)) Ω, s⟫_ℂ‖ ^ 2 := pow_lt_pow_left₀ h1 hδ.le two_ne_zero
      _ ≤ _ := Finset.single_le_sum (f := fun s => ‖⟪(Δ (g m)) Ω, s⟫_ℂ‖ ^ 2) (fun _ _ => sq_nonneg _) hs
  haveI : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have h2 : ∑ m : Fin n, δ ^ 2 < ∑ m : Fin n, ∑ s ∈ S, ‖⟪(Δ (g m)) Ω, s⟫_ℂ‖ ^ 2 :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun m _ => hbig m
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have h3 : (∑ s ∈ S, ‖s‖ ^ 2) ≤ n * δ ^ 2 := by
    rw [div_le_iff₀ (by positivity)] at hn₀
    refine hn₀.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact_mod_cast hn
  linarith

/-- A trace zero element that commutes with `D` is orthogonal to `D Ω`. -/
private lemma orth_D {L D : StarSubalgebra ℂ (E →L[ℂ] E)} {F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)}
    {Ω : E} (hDL : ∀ x ∈ D, x ∈ L)
    (htr : ∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) (hF : Monotone F)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ))
    (hD : Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = D)
    {z : E →L[ℂ] E} (hz : z ∈ L) (hzD : ∀ x ∈ D, x * z = z * x) (hz0 : ⟪z Ω, Ω⟫_ℂ = 0) :
    ∀ d ∈ D, ⟪z Ω, d Ω⟫_ℂ = 0 := by
  have hFD : ∀ j, ∀ x ∈ F j, x ∈ D := by
    intro j x hx
    rw [← SetLike.mem_coe, ← hD]
    exact Set.subset_centralizer_centralizer (Set.mem_iUnion.mpr ⟨_, hx⟩)
  have hswap : ∀ x ∈ D, ∀ y ∈ D, ⟪z Ω, (x * y) Ω⟫_ℂ = ⟪z Ω, (y * x) Ω⟫_ℂ := by
    intro x hx y hy
    have h1 : ∀ x ∈ D, ∀ y ∈ D, ⟪z Ω, (x * y) Ω⟫_ℂ = ⟪(z * (star y * star x)) Ω, Ω⟫_ℂ := by
      intro x hx y hy
      have h2 := hzD (star (x * y)) (star_mem (mul_mem hx hy))
      rw [adjR, ← mul_apply_eq_comp, h2, star_mul]
    rw [h1 x hx y hy, h1 y hy x hx, ← mul_assoc, htr _ (mul_mem hz (hDL _ (star_mem hy))) _ (hDL _ (star_mem hx)),
      ← mul_assoc, hzD _ (star_mem hx), mul_assoc]
  have hFj : ∀ j, ∀ x ∈ F j, ⟪z Ω, x Ω⟫_ℂ = 0 := by
    intro j x hx
    obtain ⟨n, -, ⟨φ⟩⟩ := hFm j
    let ψ : Matrix (Fin n) (Fin n) ℂ → (E →L[ℂ] E) := fun X => (φ.symm X : E →L[ℂ] E)
    have hψD : ∀ X, ψ X ∈ D := fun X => hFD _ _ (φ.symm X).2
    have hψm : ∀ X Y, ψ (X * Y) = ψ X * ψ Y := by intro X Y; simp [ψ]
    let f : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun X => ⟪z Ω, (ψ X) Ω⟫_ℂ
        map_add' := by
          intro X Y
          have : ψ (X + Y) = ψ X + ψ Y := by simp [ψ]
          rw [this, ContinuousLinearMap.add_apply, inner_add_right]
        map_smul' := by
          intro a X
          have : ψ (a • X) = a • ψ X := by simp [ψ]
          rw [this, ContinuousLinearMap.smul_apply, inner_smul_right]; rfl }
    have hft : ∀ X Y, f (X * Y) = f (Y * X) := by
      intro X Y
      change ⟪z Ω, (ψ (X * Y)) Ω⟫_ℂ = ⟪z Ω, (ψ (Y * X)) Ω⟫_ℂ
      rw [hψm, hψm]; exact hswap _ (hψD X) _ (hψD Y)
    have hf1 : f 1 = 0 := by
      change ⟪z Ω, (ψ 1) Ω⟫_ℂ = 0
      have : ψ 1 = 1 := by simp [ψ]
      rw [this]; exact hz0
    have hdd : ∀ a b : Fin n, f (Matrix.single a a 1) = f (Matrix.single b b 1) := by
      intro a b
      have h1 := hft (Matrix.single a b 1) (Matrix.single b a 1)
      simpa using h1
    have hoff : ∀ a b : Fin n, a ≠ b → f (Matrix.single a b 1) = 0 := by
      intro a b hab
      have h1 := hft (Matrix.single a a 1) (Matrix.single a b 1)
      rw [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hab.symm, map_zero, mul_one] at h1
      exact h1
    have hdz : ∀ a : Fin n, f (Matrix.single a a 1) = 0 := by
      intro a
      have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) = ∑ b, Matrix.single b b 1 := by
        rw [Matrix.sum_single_eq_diagonal]; exact Matrix.diagonal_one.symm
      rw [h1, map_sum, Finset.sum_congr rfl fun b _ => hdd b a, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hf1
      have hn : (n : ℂ) ≠ 0 := by
        have := a.pos
        exact_mod_cast this.ne'
      exact (mul_eq_zero.mp hf1).resolve_left hn
    have hf0 : ∀ X, f X = 0 := by
      intro X
      rw [Matrix.matrix_eq_sum_single X, map_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [map_sum]
      refine Finset.sum_eq_zero fun b _ => ?_
      have h1 : Matrix.single a b (X a b) = X a b • Matrix.single a b (1 : ℂ) := by simp
      rw [h1, map_smul]
      by_cases hab : a = b
      · subst hab; rw [hdz, smul_zero]
      · rw [hoff a b hab, smul_zero]
    have h1 := hf0 (φ ⟨x, hx⟩)
    have h2 : ψ (φ ⟨x, hx⟩) = x := by simp [ψ]
    change ⟪z Ω, (ψ (φ ⟨x, hx⟩)) Ω⟫_ℂ = 0 at h1
    rwa [h2] at h1
  set Z := (Submodule.span ℂ {ξ : E | ∃ j, ∃ x ∈ F j, ξ = x Ω}).topologicalClosure with hZ
  have hZc : IsClosed (Z : Set E) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace Z := hZc.completeSpace_coe
  have hmem : ∀ j, ∀ x ∈ F j, x Ω ∈ Z := fun j x hx =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j, x, hx, rfl⟩)
  have hinv : ∀ i, ∀ y ∈ F i, ∀ w ∈ Z, y w ∈ Z := by
    intro i y hy w hw
    refine clspan_map hZc y ?_ hw
    rintro _ ⟨j, x, hx, rfl⟩
    exact hmem (max i j) (y * x) (mul_mem (hF (le_max_left i j) hy) (hF (le_max_right i j) hx))
  have hP : Z.starProjection ∈ Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E))) := by
    intro g hg
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hg
    exact proj_commute Z g (hinv j g hj) (hinv j _ (star_mem hj))
  intro d hd
  have hd' : d ∈ Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) := by rw [hD]; exact hd
  have h1 := congrArg (fun g : E →L[ℂ] E => g Ω) (hd' _ hP)
  have h2 : Z.starProjection (d Ω) = d (Z.starProjection Ω) := h1
  have hΩZ : Ω ∈ Z := hmem 0 1 (one_mem _)
  rw [Submodule.starProjection_eq_self_iff.mpr hΩZ] at h2
  have h3 : d Ω ∈ Z := by rw [← h2]; exact Submodule.starProjection_apply_mem _ _
  have h4 := clspan_map (W := (⊥ : Submodule ℂ ℂ).comap ((innerSL ℂ (z Ω)).toLinearMap)) (S := {ξ : E | ∃ j, ∃ x ∈ F j, ξ = x Ω})
    (isClosed_singleton.preimage (innerSL ℂ (z Ω)).continuous) 1 ?_ h3
  · exact h4
  · rintro _ ⟨j, x, hx, rfl⟩
    exact hFj j x hx

private lemma good_tail {a : Bool × (E →L[ℂ] E)} {m} (hl : Good Y Ω (a :: m)) :
    Good Y Ω m ∧ (∀ b ∈ m.head?, b.1 ≠ a.1) ∧ a.2 ∈ Y a.1 ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0 :=
  ⟨⟨(List.isChain_cons.mp hl.1).2, fun b hb => hl.2 b (by simp [hb])⟩,
    fun b hb => ((List.isChain_cons.mp hl.1).1 b hb).symm, hl.2 a (by simp)⟩

private lemma vac_U (hΩ : ‖Ω‖ = 1) {c c' : Bool} (hcc : c ≠ c') {g : E →L[ℂ] E} (hg : g ∈ Y c) :
    g Ω ∈ US Y Ω c' := by
  set t := (starRingEnd ℂ ⟪g Ω, Ω⟫_ℂ) with ht
  have h1 := mul_U (center_mem hg t) (center_zero hΩ g) (vac_mem_U (Y := Y) (Ω := Ω) c)
  have h2 := (US Y Ω c').add_mem (V_le_U hcc h1) ((US Y Ω c').smul_mem t (vac_mem_U c'))
  have h3 : (g - t • (1 : E →L[ℂ] E)) Ω + t • Ω = g Ω := by
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, one_apply_eq_self, sub_add_cancel]
  rwa [h3] at h2

/-- A word applied to a vector of `D Ω`. -/
private lemma pre_word (hΩ : ‖Ω‖ = 1) {g : E →L[ℂ] E} (hg : g ∈ Y true) :
    ∀ l, Good Y Ω l → ((∀ a ∈ l.head?, a.1 ≠ false) → (l.map Prod.snd).prod (g Ω) ∈ US Y Ω false) ∧
      ((∃ a ∈ l.head?, a.1 = false) → (l.map Prod.snd).prod (g Ω) ∈ VS Y Ω false) := by
  intro l
  induction l with
  | nil =>
    intro _
    refine ⟨fun _ => ?_, fun h => by simp at h⟩
    simpa using vac_U (Y := Y) hΩ (c := true) (c' := false) (by decide) hg
  | cons a m ih =>
    intro hl
    obtain ⟨hm, hh, hx, hx0⟩ := good_tail hl
    obtain ⟨c, x⟩ := a
    have e1 : (((c, x) :: m).map Prod.snd).prod (g Ω) = x ((m.map Prod.snd).prod (g Ω)) := by simp
    rw [e1]
    cases c with
    | false =>
      exact ⟨fun h => absurd rfl (h (false, x) (by simp)), fun _ => mul_U hx hx0 ((ih hm).1 hh)⟩
    | true =>
      refine ⟨fun _ => ?_, fun h => by simp at h⟩
      cases m with
      | nil =>
        have h1 := vac_U (Y := Y) hΩ (c := true) (c' := false) (by decide) (mul_mem hx hg)
        simpa using h1
      | cons b m' =>
        have hb : b.1 = false := by simpa using hh b (by simp)
        exact V_le_U (c := true) (c' := false) (by decide) (mul_U hx hx0 (V_le_U (c := false) (c' := true) (by decide) ((ih hm).2 ⟨b, by simp, hb⟩)))

/-- The relative commutant of `D` is trivial. -/
private lemma key_orth {L : StarSubalgebra ℂ (E →L[ℂ] E)} (hΩ : ‖Ω‖ = 1)
    (htr : ∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hcyc : Dense {ξ : E | ∃ x ∈ L, ξ = x Ω})
    (hL : Set.centralizer (Set.centralizer ((Y true : Set (E →L[ℂ] E)) ∪ Y false)) = L)
    (hYL : ∀ c, ∀ x ∈ Y c, x ∈ L)
    (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0)
    (hsm : ∀ (S : Finset E) (δ : ℝ), 0 < δ → ∃ u ∈ Y true, star u * u = 1 ∧ ∀ s ∈ S, ‖⟪u Ω, s⟫_ℂ‖ ≤ δ)
    {z : E →L[ℂ] E} (hz : z ∈ L) (hzD : ∀ x ∈ Y true, x * z = z * x)
    {d : E →L[ℂ] E} (hd : d ∈ Y true) {w : E} (hw : w ∈ VS Y Ω false) : ⟪z Ω, d w⟫_ℂ = 0 := by
  have hu1 : ∀ u : E →L[ℂ] E, star u * u = 1 → ∀ ξ η, ⟪u ξ, u η⟫_ℂ = ⟪ξ, η⟫_ℂ := by
    intro u hu ξ η
    rw [adjR, ← mul_apply_eq_comp, hu, one_apply_eq_self]
  have hun : ∀ u : E →L[ℂ] E, star u * u = 1 → ∀ ξ, ‖u ξ‖ = ‖ξ‖ := by
    intro u hu ξ
    have h1 := congrArg Complex.re (hu1 u hu ξ ξ)
    rw [insq, insq, Complex.ofReal_re, Complex.ofReal_re] at h1
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1
  let P : (E →L[ℂ] E) → Prop := fun y => y ∈ L ∧ ∃ (S : Finset E) (C : ℝ), 0 ≤ C ∧
    ∀ u ∈ Y true, star u * u = 1 → ∀ δ : ℝ, (∀ s ∈ S, ‖⟪u Ω, s⟫_ℂ‖ ≤ δ) → 0 ≤ δ →
      ‖⟪y (u ((star d) Ω)), u w⟫_ℂ‖ ≤ C * δ
  have case1 : ∀ x ∈ Y true, P x := by
    intro x hx
    refine ⟨hYL _ x hx, ∅, 0, le_rfl, fun u hu huu δ _ _ => ?_⟩
    have h1 : ⟪x (u ((star d) Ω)), u w⟫_ℂ = ⟪(star u * x * u * star d) Ω, w⟫_ℂ := by
      rw [adjR]; rfl
    rw [h1, U_orth_V hfree (vac_U (Y := Y) hΩ (c := true) (c' := false) (by decide)
      (mul_mem (mul_mem (mul_mem (star_mem hu) hx) hu) (star_mem hd))) hw]
    simp
  have case2 : ∀ x ∈ Y true, ∀ m, Good Y Ω m → (∃ a ∈ m.head?, a.1 = false) → (m.map Prod.snd).prod ∈ L →
      P (x * (m.map Prod.snd).prod) := by
    intro x hx m hm hm' hmL
    set q := (m.map Prod.snd).prod with hq
    refine ⟨mul_mem (hYL _ x hx) hmL, {x Ω}, ‖q‖ * ‖(star d) Ω‖ * ‖w‖, by positivity, fun u hu huu δ hδ hδ0 => ?_⟩
    have hη : q (u ((star d) Ω)) ∈ VS Y Ω false :=
      (pre_word hΩ (mul_mem hu (star_mem hd)) m hm).2 hm'
    set η := q (u ((star d) Ω)) with hηd
    have hηn : ‖η‖ ≤ ‖q‖ * ‖(star d) Ω‖ := by
      rw [hηd, ← hun u huu ((star d) Ω)]; exact q.le_opNorm _
    have h1 : ⟪(x * q) (u ((star d) Ω)), u w⟫_ℂ = ⟪(star u * x) η, w⟫_ℂ := by
      rw [adjR]; rfl
    have h2 : ⟪(star u * x) Ω, Ω⟫_ℂ = ⟪x Ω, u Ω⟫_ℂ := by
      rw [adjR]; rfl
    rw [h1, slice hΩ hfree (mul_mem (star_mem hu) hx) (V_le_U (c' := true) (by decide) hη) (V_le_U (by decide) hw), h2, norm_mul]
    have h3 : ‖⟪x Ω, u Ω⟫_ℂ‖ ≤ δ := by rw [norm_inner_symm]; exact hδ _ (by simp)
    calc ‖⟪x Ω, u Ω⟫_ℂ‖ * ‖⟪η, w⟫_ℂ‖ ≤ δ * (‖η‖ * ‖w‖) :=
          mul_le_mul h3 (norm_inner_le_norm _ _) (norm_nonneg _) hδ0
      _ ≤ δ * (‖q‖ * ‖(star d) Ω‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hηn (norm_nonneg _)) hδ0
      _ = _ := by ring
  have hwL : ∀ l, Good Y Ω l → (l.map Prod.snd).prod ∈ L := by
    intro l hl
    refine list_prod_mem fun x hx => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact hYL _ _ (hl.2 a ha).1
  have hword : ∀ l, Good Y Ω l → P (l.map Prod.snd).prod := by
    intro l hl
    cases l with
    | nil => simpa using case1 1 (one_mem _)
    | cons a m =>
      obtain ⟨hm, hh, hx, hx0⟩ := good_tail hl
      obtain ⟨c, x⟩ := a
      cases c with
      | false =>
        have h1 := case2 1 (one_mem _) _ hl ⟨(false, x), by simp, rfl⟩ (hwL _ hl)
        rwa [one_mul] at h1
      | true =>
        cases m with
        | nil => simpa using case1 x hx
        | cons b m' =>
          have hb : b.1 = false := by simpa using hh b (by simp)
          have h1 := case2 x hx _ hm ⟨b, by simp, hb⟩ (hwL _ hm)
          rwa [List.map_cons, List.prod_cons]
  have hspan : ∀ v ∈ Submodule.span ℂ {ξ | ∃ l, Good Y Ω l ∧ ξ = wv Ω l}, ∃ y, P y ∧ v = y Ω := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨l, hl, rfl⟩ := hv
      exact ⟨_, hword l hl, rfl⟩
    | zero => exact ⟨0, ⟨zero_mem _, ∅, 0, le_rfl, fun u _ _ δ _ _ => by simp⟩, by simp⟩
    | add v v' _ _ h1 h2 =>
      classical
      obtain ⟨y, ⟨hy, S, C, hC, h⟩, rfl⟩ := h1
      obtain ⟨y', ⟨hy', S', C', hC', h'⟩, rfl⟩ := h2
      refine ⟨y + y', ⟨add_mem hy hy', S ∪ S', C + C', add_nonneg hC hC', fun u hu huu δ hδ hδ0 => ?_⟩, rfl⟩
      rw [ContinuousLinearMap.add_apply, inner_add_left, add_mul]
      exact (norm_add_le _ _).trans (add_le_add
        (h u hu huu δ (fun s hs => hδ s (Finset.mem_union_left _ hs)) hδ0)
        (h' u hu huu δ (fun s hs => hδ s (Finset.mem_union_right _ hs)) hδ0))
    | smul a v _ h1 =>
      obtain ⟨y, ⟨hy, S, C, hC, h⟩, rfl⟩ := h1
      refine ⟨a • y, ⟨L.smul_mem hy a, S, ‖a‖ * C, by positivity, fun u hu huu δ hδ hδ0 => ?_⟩, rfl⟩
      rw [ContinuousLinearMap.smul_apply, inner_smul_left, norm_mul, RCLike.norm_conj, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h u hu huu δ hδ hδ0) (norm_nonneg _)
  have hα : ∀ u ∈ Y true, star u * u = 1 → ⟪z Ω, d w⟫_ℂ = ⟪z (u ((star d) Ω)), u w⟫_ℂ := by
    intro u hu huu
    have h1 : z (u ((star d) Ω)) = u (z ((star d) Ω)) :=
      congrArg (fun g : E →L[ℂ] E => g ((star d) Ω)) (hzD u hu).symm
    have h2 : z ((star d) Ω) = (star d) (z Ω) :=
      congrArg (fun g : E →L[ℂ] E => g Ω) (hzD _ (star_mem hd)).symm
    rw [h1, hu1 u huu, h2, adjR]
  have hbound : ∀ ε : ℝ, 0 < ε → ‖⟪z Ω, d w⟫_ℂ‖ ≤ (‖star d‖ * ‖w‖ + 1) * ε := by
    intro ε hε
    have h0 : z Ω ∈ (Submodule.span ℂ {ξ | ∃ l, Good Y Ω l ∧ ξ = wv Ω l}).topologicalClosure := by
      rw [words_dense hΩ hcyc hL]; trivial
    obtain ⟨v, hv, hvd⟩ := Metric.mem_closure_iff.mp h0 ε hε
    obtain ⟨y, ⟨hyL, S, C, hC, h⟩, rfl⟩ := hspan v hv
    obtain ⟨u, hu, huu, hus⟩ := hsm S (ε / (C + 1)) (by positivity)
    have h1 := h u hu huu _ hus (by positivity)
    have h2 : C * (ε / (C + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    have h3 : ‖(z - y) ((u * star d) Ω)‖ ≤ ‖star d‖ * ε := by
      have h4 := rmul htr (sub_mem hz hyL) (mul_mem (hYL _ u hu) (hYL _ _ (star_mem hd)))
      have h5 : ‖u * star d‖ ≤ ‖star d‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ξ => by
          rw [mul_apply_eq_comp, hun u huu]; exact (star d).le_opNorm _
      refine h4.trans (mul_le_mul h5 ?_ (norm_nonneg _) (norm_nonneg _))
      rw [ContinuousLinearMap.sub_apply, ← dist_eq_norm]; exact hvd.le
    have h6 : ⟪z (u ((star d) Ω)), u w⟫_ℂ = ⟪(z - y) ((u * star d) Ω), u w⟫_ℂ + ⟪y (u ((star d) Ω)), u w⟫_ℂ := by
      rw [ContinuousLinearMap.sub_apply, inner_sub_left, mul_apply_eq_comp, sub_add_cancel]
    rw [hα u hu huu, h6]
    refine (norm_add_le _ _).trans ?_
    have h7 : ‖⟪(z - y) ((u * star d) Ω), u w⟫_ℂ‖ ≤ ‖star d‖ * ε * ‖w‖ := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [hun u huu]; exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    linarith
  by_contra hne
  have hp : 0 < ‖⟪z Ω, d w⟫_ℂ‖ := norm_pos_iff.mpr hne
  set K := ‖star d‖ * ‖w‖ + 1 with hK
  have hKp : 0 < K := by positivity
  have h1 := hbound (‖⟪z Ω, d w⟫_ℂ‖ / (2 * K)) (by positivity)
  have h2 : K * (‖⟪z Ω, d w⟫_ℂ‖ / (2 * K)) = ‖⟪z Ω, d w⟫_ℂ‖ / 2 := by field_simp
  rw [h2] at h1
  linarith

private lemma center_triv {L : StarSubalgebra ℂ (E →L[ℂ] E)} {F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)}
    (hΩ : ‖Ω‖ = 1) (htr : ∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hcyc : Dense {ξ : E | ∃ x ∈ L, ξ = x Ω})
    (hL : Set.centralizer (Set.centralizer ((Y true : Set (E →L[ℂ] E)) ∪ Y false)) = L)
    (hYL : ∀ c, ∀ x ∈ Y c, x ∈ L)
    (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) (hF : Monotone F)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ))
    (hD : Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = Y true)
    {z : E →L[ℂ] E} (hz : z ∈ L) (hzD : ∀ x ∈ Y true, x * z = z * x) :
    ∃ c : ℂ, z = c • (1 : E →L[ℂ] E) := by
  set t := (starRingEnd ℂ ⟪z Ω, Ω⟫_ℂ) with ht
  set z' := z - t • (1 : E →L[ℂ] E) with hz'
  have h0 : ⟪z' Ω, Ω⟫_ℂ = 0 := center_zero hΩ z
  have hzL : z' ∈ L := sub_mem hz (L.smul_mem (one_mem _) t)
  have hzD' : ∀ x ∈ Y true, x * z' = z' * x := by
    intro x hx
    rw [hz', mul_sub, sub_mul, hzD x hx, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have hO := orth_D (hYL true) htr hF hFm hD hzL hzD' h0
  have hsm : ∀ (S : Finset E) (δ : ℝ), 0 < δ → ∃ u ∈ Y true, star u * u = 1 ∧ ∀ s ∈ S, ‖⟪u Ω, s⟫_ℂ‖ ≤ δ :=
    fun S δ hδ => small_unitary hΩ (fun x hx y hy => htr x (hYL _ x hx) y (hYL _ y hy)) hFm hD S hδ
  have hK : ∀ d ∈ Y true, ∀ w ∈ VS Y Ω false, ⟪z' Ω, d w⟫_ℂ = 0 := fun d hd w hw =>
    key_orth hΩ htr hcyc hL hYL hfree hsm hzL hzD' hd hw
  have hall : ∀ l, Good Y Ω l → ⟪z' Ω, wv Ω l⟫_ℂ = 0 := by
    intro l hl
    cases l with
    | nil => simpa [wv] using h0
    | cons a m =>
      obtain ⟨hm, hh, hx, hx0⟩ := good_tail hl
      obtain ⟨c, x⟩ := a
      cases c with
      | false =>
        have h1 := hK 1 (one_mem _) _ (wv_mem_V hl ⟨(false, x), by simp, rfl⟩)
        exact h1
      | true =>
        have e1 : wv Ω ((true, x) :: m) = x (wv Ω m) := by simp [wv]
        rw [e1]
        cases m with
        | nil => simpa [wv] using hO x hx
        | cons b m' =>
          have hb : b.1 = false := by simpa using hh b (by simp)
          exact hK x hx _ (wv_mem_V hm ⟨b, by simp, hb⟩)
  have h1 : z' Ω ∈ (Submodule.span ℂ {ξ | ∃ l, Good Y Ω l ∧ ξ = wv Ω l}).topologicalClosure := by
    rw [words_dense hΩ hcyc hL]; trivial
  have h2 := clspan_map (W := (⊥ : Submodule ℂ ℂ).comap ((innerSL ℂ (z' Ω)).toLinearMap))
    (isClosed_singleton.preimage (innerSL ℂ (z' Ω)).continuous) 1 (by
      rintro _ ⟨l, hl, rfl⟩
      exact hall l hl) h1
  have h3 : ⟪z' Ω, z' Ω⟫_ℂ = 0 := h2
  exact ⟨t, sub_eq_zero.mp (sepL htr hcyc hzL (inner_self_eq_zero.mp h3))⟩

private lemma pm_norm {v e : E →L[ℂ] E} (hep : IsStarProjection e) (h : star v * v = e) (ξ : E) :
    ‖v ξ‖ ≤ ‖ξ‖ := by
  have h1 := congrArg Complex.re (ip_sq (x := v) ξ)
  rw [h, tr_proj hep, Complex.ofReal_re] at h1
  exact sqle (norm_nonneg _) (norm_nonneg _) (h1 ▸ pow_le_pow_left₀ (norm_nonneg _) (proj_norm_le hep ξ) 2)

private lemma sum_orth_sq (N : ℕ) (R : ℕ → E) (h : ∀ i < N, ∀ j < N, i ≠ j → ⟪R i, R j⟫_ℂ = 0) :
    ‖∑ i ∈ Finset.range N, R i‖ ^ 2 = ∑ i ∈ Finset.range N, ‖R i‖ ^ 2 := by
  have h1 : ⟪∑ i ∈ Finset.range N, R i, ∑ i ∈ Finset.range N, R i⟫_ℂ = ∑ i ∈ Finset.range N, ⟪R i, R i⟫_ℂ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · intro j hj hij
      exact h i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hij.symm
    · intro h'; exact absurd hi h'
  have h2 := congrArg Complex.re h1
  rw [resq, Complex.re_sum] at h2
  rw [h2]
  exact Finset.sum_congr rfl fun i _ => resq _

/-- Right multiplication by `r` as a projection in the commutant. -/
private lemma right_proj {L : StarSubalgebra ℂ (E →L[ℂ] E)} (Ω : E) (r : E →L[ℂ] E) :
    ∃ Z : Submodule ℂ E, ∃ q : E →L[ℂ] E, IsStarProjection q ∧ (∀ x ∈ L, x * q = q * x) ∧
      (∀ ξ, q ξ ∈ Z) ∧ (∀ x ∈ L, q (x (r Ω)) = x (r Ω)) ∧
      Z = (Submodule.span ℂ {ξ : E | ∃ x ∈ L, ξ = x (r Ω)}).topologicalClosure := by
  set Z := (Submodule.span ℂ {ξ : E | ∃ x ∈ L, ξ = x (r Ω)}).topologicalClosure with hZ
  have hZc : IsClosed (Z : Set E) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace Z := hZc.completeSpace_coe
  have hmem : ∀ x ∈ L, x (r Ω) ∈ Z := fun x hx =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, hx, rfl⟩)
  have hinv : ∀ y ∈ L, ∀ z ∈ Z, y z ∈ Z := by
    intro y hy z hz
    refine clspan_map hZc y ?_ hz
    rintro _ ⟨x, hx, rfl⟩
    exact hmem (y * x) (mul_mem hy hx)
  exact ⟨Z, Z.starProjection, isStarProjection_starProjection,
    fun x hx => proj_commute Z x (hinv x hx) (hinv _ (star_mem hx)),
    fun ξ => Submodule.starProjection_apply_mem _ _,
    fun x hx => Submodule.starProjection_eq_self_iff.mpr (hmem x hx), rfl⟩

private def K0 : ℝ := 2 * Real.sqrt (2 * (1 + 4))

private lemma K0_nonneg : 0 ≤ K0 := by unfold K0; positivity

/-- On the part of `e E` under the right projection the operator is close to the commutant of the corner. -/
private lemma corner_dist {L M : StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E} {G e a r q : E →L[ℂ] E} {ε : ℝ} (hε : 0 ≤ ε)
    (hM : Set.centralizer (Set.centralizer (M : Set (E →L[ℂ] E))) = M)
    (hML : ∀ x ∈ M, x ∈ L ∧ e * x = x * e) (hLM : ∀ x ∈ L, e * x = x → x * e = x → x ∈ M)
    (heL : e ∈ L) (hep : IsStarProjection e) (hGe : G * e = e * G)
    (hcor : ∀ x ∈ L, e * x = x → x * e = x → ‖G * x - x * G‖ ≤ ε * ‖x‖)
    (haL : a ∈ L) (haa : star a * a = r) (hea : e * a = a)
    {Z : Submodule ℂ E} (hqp : IsStarProjection q) (hqL : ∀ x ∈ L, x * q = q * x) (hqZ : ∀ ξ, q ξ ∈ Z)
    (hZ : Z = (Submodule.span ℂ {ξ : E | ∃ x ∈ L, ξ = x (r Ω)}).topologicalClosure) :
    ∃ S : E →L[ℂ] E, (∀ x ∈ M, x * S = S * x) ∧ ‖G * (e * q) - S‖ ≤ (K0 + 1) * ε := by
  have hee := hep.isIdempotentElem.eq
  have hqq := hqp.isIdempotentElem.eq
  have hes := hep.isSelfAdjoint.star_eq
  have hen : ‖e‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => by
    rw [one_mul]; exact proj_norm_le hep ξ
  have hqn : ‖q‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => by
    rw [one_mul]; exact proj_norm_le hqp ξ
  set p := e * q with hp
  set T := G * p with hT
  have hpp : p * p = p := by
    rw [hp, mul_assoc, ← mul_assoc q, ← hqL e heL, mul_assoc e q q, hqq, ← mul_assoc, hee]
  have hpM : ∀ x ∈ M, p * x = x * p := by
    intro x hx
    obtain ⟨hxL, hxe⟩ := hML x hx
    rw [hp, mul_assoc, ← hqL x hxL, ← mul_assoc, hxe, mul_assoc]
  have hpn : ‖p‖ ≤ 1 := (norm_mul_le _ _).trans (mul_le_one₀ hen (norm_nonneg _) hqn)
  have hTp : T * p = T := by rw [hT, mul_assoc, hpp]
  have hcomm : ∀ x ∈ M, ‖x‖ ≤ 1 → ‖T * x - x * T‖ ≤ ε := by
    intro x hx hx1
    obtain ⟨hxL, hxe⟩ := hML x hx
    set y := e * x with hy
    have hyL : y ∈ L := mul_mem heL hxL
    have hy1 : e * y = y := by rw [hy, ← mul_assoc, hee]
    have hy2 : y * e = y := by rw [hy, mul_assoc, ← hxe, ← mul_assoc, hee]
    have hid : T * x - x * T = (G * y - y * G) * q := by
      have e1 : T * x = G * y * q := by
        rw [hT, mul_assoc, hp, mul_assoc e, ← hqL x hxL, ← mul_assoc e, ← mul_assoc G]
      have e2 : x * T = y * G * q := by
        rw [hT, hp, ← mul_assoc G, hGe, ← mul_assoc x, ← mul_assoc x, ← hxe]
      rw [e1, e2, sub_mul]
    have hyn : ‖y‖ ≤ 1 := (norm_mul_le _ _).trans (mul_le_one₀ hen (norm_nonneg _) hx1)
    rw [hid]
    calc _ ≤ ‖G * y - y * G‖ * ‖q‖ := norm_mul_le _ _
      _ ≤ (ε * ‖y‖) * 1 := mul_le_mul (hcor y hyL hy1 hy2) hqn (norm_nonneg _) (by positivity)
      _ ≤ ε := by rw [mul_one]; exact mul_le_of_le_one_right hε hyn
  have hδ : commSeminorm (M : Set (E →L[ℂ] E)) T ≤ ε := by
    refine Real.sSup_le ?_ hε
    rintro _ ⟨x, hx, hx1, rfl⟩
    exact hcomm x hx hx1
  have hCyc : ∀ w : E, p w ∈ closure (Set.range (fun x : M => (x : E →L[ℂ] E) (a Ω))) := by
    intro w
    let f : M →ₗ[ℂ] E :=
      { toFun := fun x => (x : E →L[ℂ] E) (a Ω)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have h1 : e (q w) ∈ (LinearMap.range f).topologicalClosure := by
      have h2 := hqZ w
      rw [hZ] at h2
      refine clspan_map (Submodule.isClosed_topologicalClosure _) e ?_ h2
      rintro _ ⟨x, hx, rfl⟩
      refine Submodule.le_topologicalClosure _ ?_
      have hse : star a * e = star a := by
        have := congrArg star hea
        rwa [star_mul, hes] at this
      refine ⟨⟨e * x * star a, hLM _ (mul_mem (mul_mem heL hx) (star_mem haL)) ?_ ?_⟩, ?_⟩
      · rw [← mul_assoc, ← mul_assoc, hee]
      · rw [mul_assoc, hse]
      · change (e * x * star a) (a Ω) = e (x (r Ω))
        rw [← haa]; rfl
    exact h1
  have hT1 : sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (E →L[ℂ] E))) ≤ K0 * ε := by
    refine dist_of_amp E M hM T (K0 * ε) (mul_nonneg K0_nonneg hε) ?_
    intro n X D Q hX hD hQ
    refine (amplified_comm_bound_of_cyclic (C := 4) (by norm_num)
      (fun K _ _ _ M hV u B hB hu n h hM hsa => groth_main hV u B hB hu n h hM hsa) hM p hpM hpn hpp hCyc T hTp
      n X D Q hX hD hQ).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ K0_nonneg) (norm_nonneg _)
  rcases hε.eq_or_lt with h0 | h0
  · refine ⟨T, fun x hx => ?_, ?_⟩
    · have h1 := norm_comm_le_commSeminorm_mul (T := T) hx
      have h2 : ‖T * x - x * T‖ ≤ 0 := by
        refine h1.trans ?_
        exact mul_nonpos_of_nonpos_of_nonneg (hδ.trans h0.symm.le) (norm_nonneg _)
      exact (sub_eq_zero.mp (norm_le_zero_iff.mp h2)).symm
    · rw [sub_self, norm_zero, ← h0, mul_zero]
  · have h1 : sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (E →L[ℂ] E))) < (K0 + 1) * ε :=
      hT1.trans_lt (by nlinarith)
    have hne : ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (E →L[ℂ] E))).Nonempty :=
      Set.Nonempty.image _ ⟨1, fun x _ => by simp⟩
    obtain ⟨_, ⟨S, hS, rfl⟩, h2⟩ := exists_lt_of_csInf_lt hne h1
    exact ⟨S, fun x hx => hS x hx, h2.le⟩

private lemma columns {L D : StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E} (hΩ : ‖Ω‖ = 1)
    (htr : ∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hcyc : Dense {ξ : E | ∃ x ∈ L, ξ = x Ω})
    (hLL : Set.centralizer (Set.centralizer (L : Set (E →L[ℂ] E))) = L)
    (hDD : Set.centralizer (Set.centralizer (D : Set (E →L[ℂ] E))) = D) (hDL : ∀ x ∈ D, x ∈ L)
    (hcen : ∀ z ∈ L, (∀ x ∈ D, x * z = z * x) → ∃ c : ℂ, z = c • (1 : E →L[ℂ] E))
    {N : ℕ} {ε : ℝ} {G e : E →L[ℂ] E} (hN : 0 < N) (hε : 0 ≤ ε) (hG : ∀ x ∈ D, G * x = x * G) (heD : e ∈ D)
    (hep : IsStarProjection e) (heτ : ⟪e Ω, Ω⟫_ℂ = 1 / (N : ℂ))
    (hcor : ∀ x ∈ L, e * x = x → x * e = x → ‖G * x - x * G‖ ≤ ε * ‖x‖)
    {r : E →L[ℂ] E} (hr : r ∈ L) (hrp : IsStarProjection r) (hrτ : (⟪r Ω, Ω⟫_ℂ).re ≤ 1 / (N : ℝ)) :
    ∃ b ∈ L, r * b = b ∧ ∀ x ∈ L, ‖G ((x * r) Ω) - (x * b) Ω‖ ≤ (K0 + 1) * ε * ‖(x * r) Ω‖ := by
  have hsep : ∀ x ∈ L, x Ω = 0 → x = 0 := fun x hx h => sepL htr hcyc hx h
  have hee := hep.isIdempotentElem.eq
  have hes := hep.isSelfAdjoint.star_eq
  obtain ⟨v, hv1, hv2, hv3⟩ := units hΩ hDD (fun z hz h => hcen z (hDL z hz) h)
    (fun x hx y hy => htr x (hDL x hx) y (hDL y hy)) (fun x hx h => hsep x (hDL x hx) h) heD hep hN heτ
  have hle : (⟪r Ω, Ω⟫_ℂ).re ≤ (⟪e Ω, Ω⟫_ℂ).re := by
    rw [heτ, show (1 : ℂ) / (N : ℂ) = ((1 / N : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]; exact hrτ
  obtain ⟨a, haL, haa, hea⟩ := compare hLL (fun z hz h => hcen z hz fun x hx => h x (hDL x hx)) htr hsep hr
    (hDL e heD) hrp hep hle
  obtain ⟨Z, q, hqp, hqL, hqZ, hqr, hZ⟩ := right_proj (L := L) Ω r
  let M : StarSubalgebra ℂ (E →L[ℂ] E) := StarSubalgebra.centralizer ℂ ((Cmt L : Set (E →L[ℂ] E)) ∪ {e})
  have hM : Set.centralizer (Set.centralizer (M : Set (E →L[ℂ] E))) = M := by
    rw [StarSubalgebra.coe_centralizer, Set.centralizer_centralizer_centralizer]
  have hML : ∀ x ∈ M, x ∈ L ∧ e * x = x * e := by
    intro x hx
    have h1 := (StarSubalgebra.mem_centralizer_iff ℂ).mp hx
    refine ⟨?_, (h1 e (Or.inr rfl)).1⟩
    rw [← SetLike.mem_coe, ← hLL]
    exact fun g hg => (h1 g (Or.inl hg)).1
  have hLM : ∀ x ∈ L, e * x = x → x * e = x → x ∈ M := by
    intro x hx h1 h2
    refine (StarSubalgebra.mem_centralizer_iff ℂ).mpr ?_
    rintro g (hg | hg)
    · exact ⟨((show g ∈ Cmt L from hg) x hx).symm, ((star_mem (show g ∈ Cmt L from hg)) x hx).symm⟩
    · rw [Set.mem_singleton_iff.mp hg, hes, h1, h2]; exact ⟨rfl, rfl⟩
  obtain ⟨S₀, hS₀, hS₀n⟩ := corner_dist (Ω := Ω) hε hM hML hLM (hDL e heD) hep (hG e heD) hcor haL haa hea hqp hqL hqZ hZ
  have hve : ∀ i < N, v i * e = v i := fun i hi => isom_e hee hes (hv1 i hi).2
  have hev : ∀ i < N, e * star (v i) = star (v i) := by
    intro i hi
    have := congrArg star (hve i hi)
    rwa [star_mul, hes] at this
  set S : E →L[ℂ] E := ∑ i ∈ Finset.range N, v i * S₀ * star (v i) with hS
  have hSL : S ∈ Cmt L := by
    intro x hx
    have h1 : ∀ i < N, ∀ j < N, S₀ * (star (v i) * x * v j) = (star (v i) * x * v j) * S₀ := by
      intro i hi j hj
      refine (hS₀ _ (hLM _ (mul_mem (mul_mem (star_mem (hDL _ (hv1 i hi).1)) hx) (hDL _ (hv1 j hj).1)) ?_ ?_)).symm
      · rw [← mul_assoc, ← mul_assoc, hev i hi]
      · rw [mul_assoc, hve j hj]
    have e1 : S * x = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, v i * (S₀ * (star (v i) * x * v j)) * star (v j) := by
      rw [hS, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      calc v i * S₀ * star (v i) * x = v i * S₀ * star (v i) * x * ∑ j ∈ Finset.range N, v j * star (v j) := by
            rw [hv3, mul_one]
        _ = _ := by rw [Finset.mul_sum]; simp only [mul_assoc]
    have e2 : x * S = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, v i * ((star (v i) * x * v j) * S₀) * star (v j) := by
      calc x * S = (∑ i ∈ Finset.range N, v i * star (v i)) * (x * S) := by rw [hv3, one_mul]
        _ = _ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hS, Finset.mul_sum, Finset.mul_sum]
          simp only [mul_assoc]
    rw [e1, e2]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [h1 i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)]
  obtain ⟨b', hb'L, hb'⟩ := cmt_vec htr hcyc hLL hSL
  refine ⟨r * b', mul_mem hr hb'L, by rw [← mul_assoc, hrp.isIdempotentElem.eq], fun x hx => ?_⟩
  set ζ := (x * r) Ω with hζ
  have hqζ : q ζ = ζ := hqr x hx
  have hSζ : (x * (r * b')) Ω = S ζ := by
    have h1 := congrArg (fun g : E →L[ℂ] E => g Ω) (hSL (x * r) (mul_mem hx hr))
    have h2 : (x * r) (S Ω) = S ((x * r) Ω) := h1
    rw [hζ, ← h2, hb', ← mul_assoc]; rfl
  set H := G * (e * q) - S₀ with hH
  have hdiff : G ζ - S ζ = ∑ i ∈ Finset.range N, v i (H ((star (v i)) ζ)) := by
    have e1 : G ζ = ∑ i ∈ Finset.range N, v i (G ((star (v i)) ζ)) := by
      calc G ζ = (∑ i ∈ Finset.range N, v i * star (v i)) (G ζ) := by rw [hv3, one_apply_eq_self]
        _ = _ := by
          rw [ContinuousLinearMap.sum_apply]
          refine Finset.sum_congr rfl fun i hi => ?_
          have h1 := congrArg (fun g : E →L[ℂ] E => g ζ) (hG _ (star_mem (hv1 i (Finset.mem_range.mp hi)).1))
          have h2 : G ((star (v i)) ζ) = (star (v i)) (G ζ) := h1
          rw [h2]; rfl
    rw [e1, hS, ContinuousLinearMap.sum_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have h3 : (star (v i)) (q ζ) = q ((star (v i)) ζ) :=
      congrArg (fun g : E →L[ℂ] E => g ζ) (hqL _ (star_mem (hDL _ (hv1 i hi').1)))
    have h4 : e ((star (v i)) ζ) = (star (v i)) ζ := congrArg (fun g : E →L[ℂ] E => g ζ) (hev i hi')
    have h5 : (G * (e * q)) ((star (v i)) ζ) = G ((star (v i)) ζ) := by
      change G (e (q ((star (v i)) ζ))) = _
      rw [← h3, hqζ, h4]
    rw [hH, ContinuousLinearMap.sub_apply, h5, map_sub]; rfl
  have hc : 0 ≤ (K0 + 1) * ε := mul_nonneg (by linarith [K0_nonneg]) hε
  rw [hSζ, hdiff]
  refine sqle (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)) ?_
  rw [sum_orth_sq]
  · have h1 : ∑ i ∈ Finset.range N, ‖(star (v i)) ζ‖ ^ 2 = ‖ζ‖ ^ 2 := by
      have h2 : ⟪(∑ i ∈ Finset.range N, v i * star (v i)) ζ, ζ⟫_ℂ = ((‖ζ‖ ^ 2 : ℝ) : ℂ) := by
        rw [hv3, one_apply_eq_self, insq]
      rw [ContinuousLinearMap.sum_apply, sum_inner] at h2
      have h3 : ∀ i ∈ Finset.range N, ⟪(v i * star (v i)) ζ, ζ⟫_ℂ = ((‖(star (v i)) ζ‖ ^ 2 : ℝ) : ℂ) := by
        intro i _
        rw [← ip_sq, star_star]
      rw [Finset.sum_congr rfl h3] at h2
      exact_mod_cast h2
    calc ∑ i ∈ Finset.range N, ‖v i (H ((star (v i)) ζ))‖ ^ 2
        ≤ ∑ i ∈ Finset.range N, ((K0 + 1) * ε) ^ 2 * ‖(star (v i)) ζ‖ ^ 2 := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [← mul_pow]
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          refine (pm_norm hep (hv1 i (Finset.mem_range.mp hi)).2 _).trans ?_
          exact (H.le_opNorm _).trans (mul_le_mul_of_nonneg_right hS₀n (norm_nonneg _))
      _ = ((K0 + 1) * ε * ‖ζ‖) ^ 2 := by rw [← Finset.mul_sum, h1, mul_pow _ ‖ζ‖]
  · intro i hi j hj hij
    have h1 : (star (v i)) ((v j) (H ((star (v j)) ζ))) = 0 :=
      congrArg (fun g : E →L[ℂ] E => g (H ((star (v j)) ζ))) (hv2 i hi j hj hij)
    rw [adjL, h1, inner_zero_right]

end Kit
end
end Columns

open Columns in
open scoped InnerProductSpace in
theorem Columns.result : Corner.H2 := by
  refine ⟨K0 + 1, by linarith [K0_nonneg], ?_⟩
  intro E _ _ _ L D A F Ω N ε G e hΩ htr hcyc hL hF hFm hD hA hfree hN hε hG heD hep heτ hcor r hr hrp hrτ
  let Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E) := fun c => bif c then D else A
  have hYL : ∀ c, ∀ x ∈ Y c, x ∈ L := by
    intro c x hx
    rw [← SetLike.mem_coe, ← hL]
    apply Set.subset_centralizer_centralizer
    cases c with
    | false => exact Or.inr hx
    | true => exact Or.inl hx
  have hLL : Set.centralizer (Set.centralizer (L : Set (E →L[ℂ] E))) = L := by
    rw [← hL, Set.centralizer_centralizer_centralizer]
  have hDD : Set.centralizer (Set.centralizer (D : Set (E →L[ℂ] E))) = D := by
    rw [← hD, Set.centralizer_centralizer_centralizer]
  refine columns hΩ htr hcyc hLL hDD (hYL true) (fun z hz hzD => ?_) (by omega) hε hG heD hep heτ hcor hr hrp hrτ
  exact center_triv (Y := Y) hΩ htr hcyc hL hYL (fun l hl hg => hfree l hl hg.1 fun a ha => ⟨fun h1 => by
    have h2 := (hg.2 a ha).1; rw [h1] at h2; exact h2, fun h1 => by
    have h2 := (hg.2 a ha).1; rw [h1] at h2; exact h2, (hg.2 a ha).2⟩) hF hFm hD hz hzD

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4e3f2ae8e5cd6433495f0b70baf278e8c8eb6c04/proofs/mo-478297.R1.H2.R1.H4.R1.H4.R1.H1.R1.H3.lean
/-!
Propagation along repeated letters in the tracial free product `D * A` (Lemma 4.2 of the preprint
`Kadison's similarity theorem through uniform derivation estimates`, OpenAI, 23 September 2026).

The proof here is finite: the weak limit along the powers of a Haar unitary in the paper is replaced
by a Bessel inequality for the vacuum slices of finitely many orthonormal diagonal letters that sit in
one large matrix algebra (`slice_bessel`, `exists_letters`). Other parts:
- `words_dense`, `U_orth_V`, `slice`: word geometry of a free pair, from the moment condition only;
- `right_support`: the right support of `c = q c` has trace at most the trace of `q` (resolvents).
-/


namespace Propagation

open scoped InnerProductSpace ComplexOrder BigOperators
open Complex ContinuousLinearMap

noncomputable section

section Kit

open ReducedWords (adjL adjR proj_commute insq Good wv)
open ReducedWords (US VS clspan_map wv_mem_U wv_mem_V good_nil)
open ReducedWords (vac_mem_U good_cons mul_U V_le_U center_zero center_mem)
open ReducedWords (wv_star words_orth U_orth_V words_dense Uperp_le_V slice)
open ReducedWords (slice_norm)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E}

/-- Bessel inequality for the vacuum slices of an orthonormal family of letters. -/
private lemma slice_bessel (hΩ : ‖Ω‖ = 1)
    (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) {c : Bool} {ι : Type} [Fintype ι]
    [DecidableEq ι] (x : ι → E →L[ℂ] E) (hx : ∀ i, x i ∈ Y c)
    (ho : ∀ i j, ⟪(x j * star (x i)) Ω, Ω⟫_ℂ = if i = j then 1 else 0) (y : E)
    (z : ι → E) (hz : ∀ i, z i ∈ US Y Ω c) (hzz : ∀ i, ⟪z i, x i y⟫_ℂ = ⟪z i, z i⟫_ℂ) :
    ∑ i, ‖z i‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  set w := ∑ i, (star (x i)) (z i) with hw
  have h1 : ⟪w, y⟫_ℂ = ((∑ i, ‖z i‖ ^ 2 : ℝ) : ℂ) := by
    rw [hw, sum_inner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [adjL, star_star, hzz, insq]
  have h2 : ⟪w, w⟫_ℂ = ((∑ i, ‖z i‖ ^ 2 : ℝ) : ℂ) := by
    rw [hw, sum_inner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [adjR, star_star, ← mul_apply_eq_comp, slice hΩ hfree (mul_mem (hx i) (star_mem (hx i)))
        (hz i) (hz i), ho, if_pos rfl, one_mul, insq]
    · intro j _ hj
      rw [adjR, star_star, ← mul_apply_eq_comp, slice hΩ hfree (mul_mem (hx j) (star_mem (hx i)))
        (hz i) (hz j), ho, if_neg (Ne.symm hj), zero_mul]
    · simp
  rw [insq] at h2
  have h3 : ‖w‖ ^ 2 = ∑ i, ‖z i‖ ^ 2 := by exact_mod_cast h2
  have h4 := norm_inner_le_norm (𝕜 := ℂ) w y
  have h5 : 0 ≤ ∑ i, ‖z i‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  rw [h1, Complex.norm_real, Real.norm_of_nonneg h5] at h4
  rw [← h3] at h4 ⊢
  by_cases hw0 : ‖w‖ = 0
  · rw [hw0]; nlinarith [sq_nonneg ‖y‖]
  · have : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
    have : ‖w‖ ≤ ‖y‖ := by nlinarith
    gcongr

/-- The right support of `c = q c` has trace at most the trace of `q`. -/
private lemma right_support {L : StarSubalgebra ℂ (E →L[ℂ] E)} {S : Set (E →L[ℂ] E)} {Ω : E}
    (hS : ∀ g ∈ S, star g ∈ S) (hL : Set.centralizer S = L)
    (htr : ∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    {c q : E →L[ℂ] E} (hc : c ∈ L) (hqp : IsStarProjection q) (hqc : q * c = c) :
    ∃ r ∈ L, IsStarProjection r ∧ c * r = c ∧ (⟪r Ω, Ω⟫_ℂ).re ≤ (⟪q Ω, Ω⟫_ℂ).re := by
  have hcomm : ∀ x ∈ L, ∀ g ∈ S, g * x = x * g := by
    intro x hx g hg
    have hx' : x ∈ Set.centralizer S := by rw [hL]; exact hx
    exact hx' g hg
  set B : E →L[ℂ] E := star c * c with hB
  have hBL : B ∈ L := mul_mem (star_mem hc) hc
  have hBc : ∀ ξ η, ⟪B ξ, η⟫_ℂ = ⟪c ξ, c η⟫_ℂ := by
    intro ξ η; rw [hB, mul_apply_eq_comp, adjL, star_star]
  have hBs : ∀ ξ η, ⟪B ξ, η⟫_ℂ = ⟪ξ, B η⟫_ℂ := by
    intro ξ η; rw [hBc, hB, mul_apply_eq_comp, adjL c, ]
  set Z : Submodule ℂ E := (LinearMap.ker (B : E →ₗ[ℂ] E))ᗮ with hZ
  set r := Z.starProjection with hr
  have hker : ∀ ξ, B ξ = 0 → c ξ = 0 := by
    intro ξ h
    have := hBc ξ ξ
    rw [h, inner_zero_left] at this
    exact inner_self_eq_zero.mp this.symm
  have hkc : IsClosed ((LinearMap.ker (B : E →ₗ[ℂ] E) : Submodule ℂ E) : Set E) :=
    B.isClosed_ker
  haveI : CompleteSpace (LinearMap.ker (B : E →ₗ[ℂ] E)) := hkc.completeSpace_coe
  have hBr : ∀ ξ, B (r ξ) = B ξ := by
    intro ξ
    have h1 : ξ - r ξ ∈ Zᗮ := Submodule.sub_starProjection_mem_orthogonal ξ
    rw [hZ, Submodule.orthogonal_orthogonal] at h1
    have h2 : B (ξ - r ξ) = 0 := h1
    rw [map_sub, sub_eq_zero] at h2
    exact h2.symm
  have hcr : c * r = c := by
    ext ξ
    have h1 : c (ξ - r ξ) = 0 := hker _ (by rw [map_sub, hBr, sub_self])
    rw [map_sub, sub_eq_zero] at h1
    exact h1.symm
  have hrL : r ∈ L := by
    rw [← SetLike.mem_coe, ← hL]
    intro g hg
    refine proj_commute Z g ?_ ?_
    · intro z hz
      refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
      rw [adjR]
      refine (Submodule.mem_orthogonal _ _).mp hz _ ?_
      change B ((star g) u) = 0
      have h1 := hcomm B hBL (star g) (hS g hg)
      rw [← mul_apply_eq_comp, ← h1, mul_apply_eq_comp, show B u = 0 from hu, map_zero]
    · intro z hz
      refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
      rw [adjR, star_star]
      refine (Submodule.mem_orthogonal _ _).mp hz _ ?_
      change B (g u) = 0
      have h1 := hcomm B hBL g hg
      rw [← mul_apply_eq_comp, ← h1, mul_apply_eq_comp, show B u = 0 from hu, map_zero]
  refine ⟨r, hrL, isStarProjection_starProjection, hcr, ?_⟩
  -- the resolvent estimate
  have hpos : ∀ ξ, 0 ≤ (⟪B ξ, ξ⟫_ℂ).re := by
    intro ξ; rw [hBc]; exact inner_self_nonneg (𝕜 := ℂ)
  have hres : ∀ ε : ℝ, 0 < ε → ∃ R ∈ L, (∀ ξ, B (R ξ) + (ε : ℂ) • R ξ = ξ) ∧
      (∀ ξ, R (B ξ) = B (R ξ)) := by
    intro ε hε
    have hBp : (0 : E →L[ℂ] E) ≤ B := star_mul_self_nonneg c
    have hu : IsUnit (B + (ε : ℂ) • (1 : E →L[ℂ] E)) := by
      have h1 : ((ε : ℝ) • (1 : E →L[ℂ] E)) ≤ B + (ε : ℂ) • (1 : E →L[ℂ] E) := by
        have : ((ε : ℂ) • (1 : E →L[ℂ] E)) = ((ε : ℝ) • (1 : E →L[ℂ] E)) := by
          ext; simp
        rw [this]; exact le_add_of_nonneg_left hBp
      refine CStarAlgebra.isUnit_of_le _ h1 ?_
      exact IsStrictlyPositive.smul hε isStrictlyPositive_one
    obtain ⟨u, hu⟩ := hu
    have huL : ∀ g ∈ S, g * (u : E →L[ℂ] E) = u * g := by
      intro g hg
      rw [hu, mul_add, add_mul, hcomm B hBL g hg]
      simp
    have huB : B * (u : E →L[ℂ] E) = u * B := by
      rw [hu, mul_add, add_mul]; simp
    have hinv : ∀ g : E →L[ℂ] E, g * (u : E →L[ℂ] E) = u * g →
        g * ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) = (u⁻¹ : (E →L[ℂ] E)ˣ) * g := by
      intro g hg
      exact (Commute.units_inv_right (show Commute g (u : E →L[ℂ] E) from hg)).eq
    refine ⟨((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E), ?_, ?_, ?_⟩
    · rw [← SetLike.mem_coe, ← hL]
      intro g hg
      exact hinv g (huL g hg)
    · intro ξ
      have h1 := congrArg (fun f : E →L[ℂ] E => f ξ) u.mul_inv
      rw [hu] at h1
      simpa using h1
    · intro ξ
      have h1 := congrArg (fun f : E →L[ℂ] E => f ξ) (hinv B huB)
      simpa using h1.symm
  have hcontr : ∀ ε : ℝ, 0 < ε → ∀ w : E, ‖B w‖ ≤ ‖B w + (ε : ℂ) • w‖ := by
    intro ε hε w
    have h1 := norm_add_sq (𝕜 := ℂ) (B w) ((ε : ℂ) • w)
    rw [inner_smul_right] at h1
    have h2 : 0 ≤ RCLike.re ((ε : ℂ) * ⟪B w, w⟫_ℂ) := by
      change 0 ≤ ((ε : ℂ) * ⟪B w, w⟫_ℂ).re
      rw [Complex.re_ofReal_mul]; exact mul_nonneg hε.le (hpos w)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖(ε : ℂ) • w‖])
  have htrace : ∀ ε : ℝ, 0 < ε → ∀ R ∈ L, (∀ ξ, B (R ξ) + (ε : ℂ) • R ξ = ξ) →
      (⟪(B * R) Ω, Ω⟫_ℂ).re ≤ (⟪q Ω, Ω⟫_ℂ).re := by
    intro ε hε R hR hRe
    have h1 : ⟪(B * R) Ω, Ω⟫_ℂ = ⟪(c * R * star c) Ω, Ω⟫_ℂ := by
      rw [hB, mul_assoc, htr _ (star_mem hc) _ (mul_mem hc hR)]
    set ζ := R ((star c) Ω) with hζ
    have h2 := hRe ((star c) Ω)
    rw [← hζ] at h2
    have h3 : ⟪(c * R * star c) Ω, Ω⟫_ℂ = ⟪c ζ, Ω⟫_ℂ := rfl
    have h4 : c ζ = q (c ζ) := by
      conv_lhs => rw [← hqc]
      rfl
    have h5 : ⟪c ζ, Ω⟫_ℂ = ⟪c ζ, q Ω⟫_ℂ := by
      conv_lhs => rw [h4, adjL, hqp.isSelfAdjoint.star_eq]
    have h6 : ⟪c ζ, Ω⟫_ℂ = ⟪ζ, B ζ⟫_ℂ + (ε : ℂ) * ⟪ζ, ζ⟫_ℂ := by
      rw [adjL, ← h2, inner_add_right, inner_smul_right]
    have h7 : ‖c ζ‖ ^ 2 ≤ (⟪c ζ, Ω⟫_ℂ).re := by
      rw [h6, ← hBs, hBc, insq, insq]
      have : (((‖c ζ‖ ^ 2 : ℝ) : ℂ) + (ε : ℂ) * ((‖ζ‖ ^ 2 : ℝ) : ℂ)) =
        ((‖c ζ‖ ^ 2 + ε * ‖ζ‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      refine le_of_le_of_eq ?_ (congrArg Complex.re this).symm
      rw [Complex.ofReal_re]
      nlinarith [sq_nonneg ‖ζ‖]
    have h8 : (⟪c ζ, Ω⟫_ℂ).re ≤ ‖c ζ‖ * ‖q Ω‖ := by
      rw [h5]; exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have h9 : (⟪q Ω, Ω⟫_ℂ).re = ‖q Ω‖ ^ 2 := by
      have : ⟪q Ω, Ω⟫_ℂ = ⟪q Ω, q Ω⟫_ℂ := by
        conv_rhs => rw [adjL, hqp.isSelfAdjoint.star_eq, ← mul_apply_eq_comp,
          hqp.isIdempotentElem.eq]
        rw [adjL, hqp.isSelfAdjoint.star_eq]
      rw [this, insq, Complex.ofReal_re]
    rw [h1, h3, h9]
    nlinarith [sq_nonneg (‖c ζ‖ - ‖q Ω‖), norm_nonneg (c ζ), norm_nonneg (q Ω)]
  -- the resolvents converge to the support
  have hrZ : r Ω ∈ closure (Set.range B) := by
    have h1 : r Ω ∈ Z := Submodule.starProjection_apply_mem _ _
    have h2 : Zᗮ = LinearMap.ker (B : E →ₗ[ℂ] E) := Submodule.orthogonal_orthogonal _
    have h3 : (LinearMap.range (B : E →ₗ[ℂ] E))ᗮ ≤ Zᗮ := by
      rw [h2]
      intro w hw
      change B w = 0
      have := (Submodule.mem_orthogonal _ _).mp hw (B (B w)) ⟨B w, rfl⟩
      rw [hBs] at this
      exact inner_self_eq_zero.mp this
    have h4 := Submodule.orthogonal_le h3
    have h5 := h4 (Submodule.le_orthogonal_orthogonal Z h1)
    rw [Submodule.orthogonal_orthogonal_eq_closure] at h5
    exact h5
  apply le_of_forall_pos_le_add
  intro η hη
  set M := ‖Ω‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨_, ⟨ζ, rfl⟩, hζ⟩ := Metric.mem_closure_iff.mp hrZ (η / (4 * M)) (by positivity)
  rw [dist_eq_norm] at hζ
  set ε := η / (4 * M * (‖ζ‖ + 1)) with hεd
  have hε : 0 < ε := by positivity
  obtain ⟨R, hR, hRe, hRB⟩ := hres ε hε
  have hBR : ∀ ξ, ‖B (R ξ)‖ ≤ ‖ξ‖ := fun ξ => by
    have := hcontr ε hε (R ξ); rwa [hRe] at this
  have e1 : B (R Ω) = B (R (r Ω)) := by rw [← hRB, ← hRB, hBr]
  have e2 : B (R (B ζ)) - B ζ = -((ε : ℂ) • B (R ζ)) := by
    have h1 := hRe (B ζ)
    rw [hRB ζ] at h1 ⊢
    rw [eq_neg_iff_add_eq_zero]
    rw [← sub_eq_zero] at h1
    rw [← h1]; abel
  have e3 : ‖r Ω - B (R Ω)‖ ≤ 3 * η / (4 * M) := by
    have h1 : r Ω - B (R Ω) = (r Ω - B ζ) - B (R (r Ω - B ζ)) - (B (R (B ζ)) - B ζ) := by
      rw [e1, map_sub, map_sub]; abel
    rw [h1, e2, sub_neg_eq_add]
    have h2 : ‖(ε : ℂ) • B (R ζ)‖ ≤ η / (4 * M) := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le]
      calc ε * ‖B (R ζ)‖ ≤ ε * (‖ζ‖ + 1) := by
            gcongr; linarith [hBR ζ]
        _ = _ := by rw [hεd]; field_simp
    calc _ ≤ ‖r Ω - B ζ‖ + ‖B (R (r Ω - B ζ))‖ + ‖(ε : ℂ) • B (R ζ)‖ :=
          (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ η / (4 * M) + η / (4 * M) + η / (4 * M) :=
          add_le_add (add_le_add hζ.le ((hBR _).trans hζ.le)) h2
      _ = _ := by ring
  have e4 : (⟪r Ω, Ω⟫_ℂ).re = (⟪(B * R) Ω, Ω⟫_ℂ).re + (⟪r Ω - B (R Ω), Ω⟫_ℂ).re := by
    rw [inner_sub_left, Complex.sub_re, mul_apply_eq_comp]; ring
  have e5 : (⟪r Ω - B (R Ω), Ω⟫_ℂ).re ≤ η := by
    refine ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans ?_
    calc _ ≤ 3 * η / (4 * M) * M := by
            gcongr; simp [M]
      _ ≤ η := by
            have : 3 * η / (4 * M) * M = 3 * η / 4 := by field_simp
            rw [this]; linarith
  rw [e4]
  exact add_le_add (htrace ε hε R hR hRe) e5

/-- Diagonal matrices of arbitrarily large size inside `D`, with the normalized trace. -/
private lemma exists_diag {D : StarSubalgebra ℂ (E →L[ℂ] E)} {F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)}
    {Ω : E} (hΩ : ‖Ω‖ = 1)
    (htr : ∀ x ∈ D, ∀ y ∈ D, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ))
    (hD : Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = D) (n₀ : ℕ) :
    ∃ n, n₀ ≤ n ∧ 0 < n ∧ ∃ Δ : (Fin n → ℂ) → (E →L[ℂ] E), (∀ g, Δ g ∈ D) ∧
      (∀ g h, Δ (g * h) = Δ g * Δ h) ∧ (∀ g, Δ (star g) = star (Δ g)) ∧ (∀ (a : ℂ) g, Δ (a • g) = a • Δ g) ∧
      ∀ g, ⟪(Δ g) Ω, Ω⟫_ℂ = starRingEnd ℂ ((∑ i, g i) / n) := by
  obtain ⟨n, hn, ⟨φ⟩⟩ := hFm (n₀ + 1)
  have hn0 : 0 < n := by omega
  have hFD : ∀ x ∈ F (n₀ + 1), x ∈ D := by
    intro x hx
    rw [← SetLike.mem_coe, ← hD]
    exact Set.subset_centralizer_centralizer (Set.mem_iUnion.mpr ⟨_, hx⟩)
  let ψ : Matrix (Fin n) (Fin n) ℂ → (E →L[ℂ] E) := fun X => (φ.symm X : E →L[ℂ] E)
  have hψD : ∀ X, ψ X ∈ D := fun X => hFD _ (φ.symm X).2
  have hψm : ∀ X Y, ψ (X * Y) = ψ X * ψ Y := by intro X Y; simp [ψ]
  have hψa : ∀ X Y, ψ (X + Y) = ψ X + ψ Y := by intro X Y; simp [ψ]
  have hψs : ∀ (a : ℂ) X, ψ (a • X) = a • ψ X := by intro a X; simp [ψ]
  have hψst : ∀ X, ψ (star X) = star (ψ X) := by
    intro X; change ((φ.symm (star X) : F (n₀ + 1)) : E →L[ℂ] E) = _; rw [map_star]; rfl
  have hψ1 : ψ 1 = 1 := by simp [ψ]
  let f : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun X => ⟪Ω, (ψ X) Ω⟫_ℂ
      map_add' := by intro X Y; rw [hψa, ContinuousLinearMap.add_apply, inner_add_right]
      map_smul' := by
        intro a X; rw [hψs, ContinuousLinearMap.smul_apply, inner_smul_right]; rfl }
  have hfc : ∀ X, ⟪(ψ X) Ω, Ω⟫_ℂ = starRingEnd ℂ (f X) := by
    intro X; exact (inner_conj_symm _ _).symm
  have hft : ∀ X Y, f (X * Y) = f (Y * X) := by
    intro X Y
    have h1 := htr _ (hψD X) _ (hψD Y)
    rw [← hψm, ← hψm, hfc, hfc] at h1
    exact (starRingEnd ℂ).injective h1
  have hf1 : f 1 = 1 := by
    change ⟪Ω, (ψ 1) Ω⟫_ℂ = 1
    rw [hψ1, one_apply_eq_self, inner_self_eq_norm_sq_to_K, hΩ]; simp
  have hdd : ∀ a b : Fin n, f (Matrix.single a a 1) = f (Matrix.single b b 1) := by
    intro a b
    have h1 := hft (Matrix.single a b 1) (Matrix.single b a 1)
    simpa using h1
  have hdiag : ∀ g : Fin n → ℂ, Matrix.diagonal g = ∑ i, g i • Matrix.single i i (1 : ℂ) := by
    intro g
    rw [← Matrix.sum_single_eq_diagonal]
    simp
  let a₀ : Fin n := ⟨0, hn0⟩
  have hfd : ∀ g : Fin n → ℂ, f (Matrix.diagonal g) = (∑ i, g i) * f (Matrix.single a₀ a₀ 1) := by
    intro g
    rw [hdiag, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, hdd i a₀]
  have hval : f (Matrix.single a₀ a₀ 1) = 1 / n := by
    have h1 := hfd (fun _ => 1)
    rw [show (Matrix.diagonal (fun _ : Fin n => (1 : ℂ))) = 1 from Matrix.diagonal_one, hf1] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    rw [eq_div_iff this, mul_comm]; exact h1.symm
  refine ⟨n, by omega, hn0, fun g => ψ (Matrix.diagonal g), fun g => hψD _, ?_, ?_, ?_, ?_⟩
  · intro g h
    rw [← hψm, Matrix.diagonal_mul_diagonal]; rfl
  · intro g
    rw [← hψst, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  · intro a g
    rw [← hψs, ← Matrix.diagonal_smul]
  · intro g
    rw [hfc, hfd, hval, mul_one_div]

/-- Orthonormal unitary letters in a corner of `D` of prescribed size. -/
private lemma exists_letters {D : StarSubalgebra ℂ (E →L[ℂ] E)}
    {F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)}
    {Ω : E} (hΩ : ‖Ω‖ = 1)
    (htr : ∀ x ∈ D, ∀ y ∈ D, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ))
    (hD : Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = D)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (M : ℕ) :
    ∃ (q : E →L[ℂ] E) (α : ℝ) (x : Fin (M + 1) → (E →L[ℂ] E)), q ∈ D ∧ IsStarProjection q ∧
      t / 2 ≤ α ∧ α ≤ t ∧ ⟪q Ω, Ω⟫_ℂ = (α : ℂ) ∧ (∀ i, x i ∈ D) ∧ (∀ i, x i * q = x i) ∧
      (∀ i, star (x i) * x i = ((α⁻¹ : ℝ) : ℂ) • q) ∧ (∀ i, ⟪(x i) Ω, Ω⟫_ℂ = 0) ∧
      ∀ i j, ⟪(x j * star (x i)) Ω, Ω⟫_ℂ = if i = j then 1 else 0 := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 * (M + 3) / t)
  obtain ⟨n, hn, hn0, Δ, hΔD, hΔm, hΔs, hΔsm, hΔt⟩ := exists_diag hΩ htr hFm hD n₀
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnt : 2 * (M + 3) < t * n := by
    have h1 : 2 * ((M : ℝ) + 3) / t < n := hn₀.trans_le (by exact_mod_cast hn)
    rw [div_lt_iff₀ ht] at h1; linarith
  set m := ⌊t * n⌋₊ with hm
  have hm1 : (m : ℝ) ≤ t * n := Nat.floor_le (by positivity)
  have hm2 : t * n < m + 1 := Nat.lt_floor_add_one _
  have hmM : M + 2 < m := by
    have : (M : ℝ) + 2 < m := by linarith
    exact_mod_cast this
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hmn : m ≤ n := by
    have : (m : ℝ) ≤ n := hm1.trans (by nlinarith)
    exact_mod_cast this
  set α : ℝ := m / n with hα
  have hα0 : 0 < α := by positivity
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hω : IsPrimitiveRoot ω m := Complex.isPrimitiveRoot_exp m hm0.ne'
  have hω1 : star ω * ω = 1 := by
    have h1 : ‖ω‖ = 1 := hω.norm'_eq_one hm0.ne'
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, h1]; simp
  let ρ : ℂ := ((Real.sqrt α)⁻¹ : ℝ)
  have hρ : ρ * ρ = ((α⁻¹ : ℝ) : ℂ) := by
    change (((Real.sqrt α)⁻¹ : ℝ) : ℂ) * (((Real.sqrt α)⁻¹ : ℝ) : ℂ) = _
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hα0.le]
  have hρs : star ρ = ρ := Complex.conj_ofReal _
  let χ : Fin n → ℂ := fun l => if (l : ℕ) < m then 1 else 0
  let ξ : ℕ → Fin n → ℂ := fun i l => if (l : ℕ) < m then ρ * ω ^ (i * l) else 0
  have hsum : ∀ h : ℕ → ℂ, ∑ l : Fin n, (if (l : ℕ) < m then h l else 0) =
      ∑ l ∈ Finset.range m, h l := by
    intro h
    rw [Fin.sum_univ_eq_sum_range (fun l => if l < m then h l else 0) n, ← Finset.sum_filter]
    congr 1
    ext l; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have hgeo : ∀ i : ℕ, 0 < i → i < m → ∑ l ∈ Finset.range m, ω ^ (i * l) = 0 := by
    intro i hi him
    have h1 : ω ^ i ≠ 1 := hω.pow_ne_one_of_pos_of_lt hi.ne' him
    have h2 := geom_sum_mul (ω ^ i) m
    rw [← pow_mul, mul_comm i m, pow_mul, hω.pow_eq_one, one_pow, sub_self] at h2
    have h3 := (mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr h1)
    simpa [pow_mul] using h3
  have hstarpow : ∀ a : ℕ, star (ω ^ a) * ω ^ a = 1 := by
    intro a; rw [star_pow, ← mul_pow, hω1, one_pow]
  have hcα : (α : ℂ) = (m : ℂ) / n := by rw [hα]; push_cast; rfl
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  have hoff : ∀ i j : ℕ, i < j → j < m →
      ∑ l ∈ Finset.range m, ω ^ (j * l) * star (ω ^ (i * l)) = 0 := by
    intro i j hij hj
    rw [← hgeo (j - i) (by omega) (by omega)]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 : j * l = (j - i) * l + i * l := by
      rw [← add_mul]; congr 1; omega
    rw [h1, pow_add, mul_assoc, mul_comm (ω ^ (i * l)), hstarpow, mul_one]
  refine ⟨Δ χ, α, fun i => Δ (ξ (i + 1)), hΔD _, ⟨?_, ?_⟩, ?_, ?_, ?_, fun i => hΔD _, ?_, ?_, ?_, ?_⟩
  · change Δ χ * Δ χ = Δ χ
    rw [← hΔm]; congr 1; ext l; simp only [χ, Pi.mul_apply]; split_ifs <;> simp
  · change star (Δ χ) = Δ χ
    rw [← hΔs]; congr 1; ext l; simp only [χ, Pi.star_apply]; split_ifs <;> simp
  · rw [hα, le_div_iff₀ hnR]; nlinarith
  · rw [hα, div_le_iff₀ hnR]; exact hm1
  · rw [hΔt, hsum (fun _ => 1)]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [← hcα, Complex.conj_ofReal]
  · intro i
    change Δ _ * Δ χ = Δ _
    rw [← hΔm]; congr 1; ext l; simp only [χ, ξ, Pi.mul_apply]; split_ifs <;> simp
  · intro i
    change star (Δ _) * Δ _ = _
    have hsm : Δ (((α⁻¹ : ℝ) : ℂ) • χ) = ((α⁻¹ : ℝ) : ℂ) • Δ χ := hΔsm _ _
    rw [← hsm, ← hΔs, ← hΔm]; congr 1; ext l
    simp only [χ, ξ, Pi.mul_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · rw [star_mul, hρs, mul_one, ← hρ]
      calc _ = ρ * ρ * (star (ω ^ ((i + 1 : ℕ) * (l : ℕ))) * ω ^ ((i + 1 : ℕ) * (l : ℕ))) := by ring
        _ = _ := by rw [hstarpow, mul_one]
    · simp
  · intro i
    change ⟪(Δ _) Ω, Ω⟫_ℂ = 0
    rw [hΔt, hsum (fun l => ρ * ω ^ ((i + 1 : ℕ) * l)), ← Finset.mul_sum,
      hgeo _ (by omega) (by have := i.2; omega)]
    simp
  · intro i j
    change ⟪(Δ _ * star (Δ _)) Ω, Ω⟫_ℂ = _
    rw [← hΔs, ← hΔm, hΔt]
    have h1 : ∀ l : Fin n, (ξ (j + 1) * star (ξ (i + 1))) l =
        if (l : ℕ) < m then ρ * ρ * (ω ^ ((j + 1 : ℕ) * (l : ℕ)) * star (ω ^ ((i + 1 : ℕ) * (l : ℕ))))
          else 0 := by
      intro l
      simp only [ξ, Pi.mul_apply, Pi.star_apply]
      split_ifs
      · rw [star_mul, hρs]; ring
      · simp
    simp_rw [h1]
    rw [hsum (fun l => ρ * ρ * (ω ^ ((j + 1 : ℕ) * l) * star (ω ^ ((i + 1 : ℕ) * l)))),
      ← Finset.mul_sum]
    split_ifs with hij
    · subst hij
      have h2 : ∀ l ∈ Finset.range m, ω ^ ((i + 1 : ℕ) * l) * star (ω ^ ((i + 1 : ℕ) * l)) = 1 := by
        intro l _; rw [mul_comm, hstarpow]
      rw [Finset.sum_congr rfl h2, hρ]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [Complex.ofReal_inv, hcα]
      have : ((m : ℂ) / n)⁻¹ * m / n = 1 := by field_simp
      rw [this, map_one]
    · have hne : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      have hi := i.2; have hj := j.2
      rcases lt_or_gt_of_ne hne with h | h
      · rw [hoff _ _ (by omega : (i : ℕ) + 1 < j + 1) (by omega)]; simp
      · have h3 := hoff _ _ (by omega : (j : ℕ) + 1 < i + 1) (by omega)
        have h4 := congrArg star h3
        rw [star_sum, star_zero] at h4
        have h5 : ∑ l ∈ Finset.range m, ω ^ ((j + 1 : ℕ) * l) * star (ω ^ ((i + 1 : ℕ) * l)) = 0 := by
          rw [← h4]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [star_mul, star_star]
        rw [h5]; simp

/-- The propagation estimate, for one fixed vector `v Ω`. -/
private theorem propagation {L D A : StarSubalgebra ℂ (E →L[ℂ] E)}
    {F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E} {t δ : ℝ} {T s : E →L[ℂ] E}
    (hΩ : ‖Ω‖ = 1) (htr : ∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hcyc : Dense {ξ : E | ∃ x ∈ L, ξ = x Ω})
    (hL : Set.centralizer (Set.centralizer ((D : Set (E →L[ℂ] E)) ∪ A)) = L)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ))
    (hD : Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = D)
    (hfree : ∀ l : List (Bool × (E →L[ℂ] E)), l ≠ [] → l.IsChain (fun a b => a.1 ≠ b.1) →
      (∀ a ∈ l, (a.1 = true → a.2 ∈ D) ∧ (a.1 = false → a.2 ∈ A) ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0) →
      ⟪(l.map Prod.snd).prod Ω, Ω⟫_ℂ = 0)
    (hsA : s ∈ A) (hss : star s = s) (hs2 : s * s = 1) (hs0 : ⟪s Ω, Ω⟫_ℂ = 0)
    (ht : 0 < t) (hδ : 0 ≤ δ) (hTD : ∀ x ∈ D, T * x = x * T)
    (hcol : ∀ r ∈ L, IsStarProjection r → (⟪r Ω, Ω⟫_ℂ).re ≤ t →
      ∃ b ∈ L, r * b = b ∧ ∀ x ∈ L, ‖T ((x * r) Ω) - (x * b) Ω‖ ≤ δ * ‖(x * r) Ω‖)
    (k : ℕ) (v : E →L[ℂ] E) (hv : v ∈ A) (η : ℝ) (hη : 0 < η) :
    ∃ x ∈ D, ‖x Ω‖ = 1 ∧ ⟪x Ω, Ω⟫_ℂ = 0 ∧
      ‖T (((s * x) ^ (k + 1) * v) Ω) - ((s * x) ^ (k + 1)) (T (v Ω))‖ ≤
        2 * δ * ‖v Ω‖ + η := by
  set Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E) := fun c => if c then D else A with hY
  have hYt : Y true = D := rfl
  have hYf : Y false = A := rfl
  have hfree' : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0 := by
    intro l hl hg
    refine hfree l hl hg.1 fun a ha => ?_
    have h1 := hg.2 a ha
    refine ⟨fun h => ?_, fun h => ?_, h1.2⟩
    · have := h1.1; rw [h] at this; exact this
    · have := h1.1; rw [h] at this; exact this
  have hL' : Set.centralizer (Set.centralizer ((Y true : Set (E →L[ℂ] E)) ∪ Y false)) = L := hL
  have hsub : ((D : Set (E →L[ℂ] E)) ∪ A) ⊆ L := by
    rw [← hL]; exact Set.subset_centralizer_centralizer
  have hDL : ∀ x ∈ D, x ∈ L := fun x hx => hsub (Or.inl hx)
  have hAL : ∀ x ∈ A, x ∈ L := fun x hx => hsub (Or.inr hx)
  -- norms of `s`
  have hsn : ∀ ξ, ‖s ξ‖ = ‖ξ‖ := by
    intro ξ
    have h1 : ⟪s ξ, s ξ⟫_ℂ = ⟪ξ, ξ⟫_ℂ := by
      rw [adjL, hss, ← mul_apply_eq_comp, hs2, one_apply_eq_self]
    rw [insq, insq] at h1
    have h2 : ‖s ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by exact_mod_cast h1
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2
  have hsop : ‖s‖ ≤ 1 := s.opNorm_le_bound zero_le_one fun ξ => by rw [hsn, one_mul]
  -- choice of the size
  set t' := min t 1 with ht'
  have ht'0 : 0 < t' := lt_min ht one_pos
  set C : ℝ := (Real.sqrt (t' / 2))⁻¹ ^ k with hC
  have hC0 : 0 < C := by positivity
  set P := C * (δ * ‖v Ω‖) with hP
  have hP0 : 0 ≤ P := by positivity
  obtain ⟨M, hM⟩ := exists_nat_gt ((P / η) ^ 2)
  obtain ⟨q, α, x, hqD, hqp, hα1, hα2, hqt, hxD, hxq, hxx, hx0, hxo⟩ :=
    exists_letters hΩ (fun a ha b hb => htr a (hDL a ha) b (hDL b hb)) hFm hD t' ht'0
      (min_le_right _ _) M
  have hα0 : 0 < α := lt_of_lt_of_le (by positivity) hα1
  have hx1 : ∀ i, ‖(x i) Ω‖ = 1 := by
    intro i
    have h1 : ⟪(x i) Ω, (x i) Ω⟫_ℂ = 1 := by
      rw [adjR, ← mul_apply_eq_comp, hxx, ContinuousLinearMap.smul_apply, inner_smul_left, hqt,
        Complex.conj_ofReal, ← Complex.ofReal_mul, inv_mul_cancel₀ hα0.ne', Complex.ofReal_one]
    rw [insq] at h1
    have h2 : ‖(x i) Ω‖ ^ 2 = 1 := by exact_mod_cast h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2
  have hvU : v Ω ∈ US Y Ω true := by
    have h1 : v Ω ∈ VS Y Ω false ⊔ US Y Ω true := by
      set c := (starRingEnd ℂ ⟪v Ω, Ω⟫_ℂ)
      have h2 : (v - c • (1 : E →L[ℂ] E)) Ω ∈ VS Y Ω false :=
        mul_U (center_mem (Y := Y) (c := false) hv c) (center_zero hΩ v) (vac_mem_U _)
      have h3 : v Ω = (v - c • (1 : E →L[ℂ] E)) Ω + c • Ω := by simp
      rw [h3]
      exact Submodule.add_mem_sup h2 (Submodule.smul_mem _ _ (vac_mem_U _))
    have h4 : VS Y Ω false ≤ US Y Ω true := V_le_U (by decide)
    exact (sup_le h4 le_rfl) h1
  have hqn : ‖q Ω‖ = Real.sqrt α := by
    have h1 : ⟪q Ω, q Ω⟫_ℂ = (α : ℂ) := by
      rw [adjR, hqp.isSelfAdjoint.star_eq, ← mul_apply_eq_comp, hqp.isIdempotentElem.eq, hqt]
    rw [insq] at h1
    have h2 : ‖q Ω‖ ^ 2 = α := by exact_mod_cast h1
    rw [← h2, Real.sqrt_sq (norm_nonneg _)]
  -- the right support of `q v` and the column approximation
  have hqqv : q * (q * v) = q * v := by rw [← mul_assoc, hqp.isIdempotentElem.eq]
  have hSst : ∀ g ∈ Set.centralizer ((D : Set (E →L[ℂ] E)) ∪ A),
      star g ∈ Set.centralizer ((D : Set (E →L[ℂ] E)) ∪ A) := by
    intro g hg y hy
    have h1 : star y ∈ ((D : Set (E →L[ℂ] E)) ∪ A) := by
      rcases hy with hy | hy
      · exact Or.inl (star_mem hy)
      · exact Or.inr (star_mem hy)
    have h2 := congrArg star (hg _ h1)
    rw [star_mul, star_mul, star_star] at h2
    exact h2.symm
  obtain ⟨r, hrL, hrp, hcr, hrt⟩ := right_support hSst hL htr
    (mul_mem (hDL q hqD) (hAL v hv)) hqp hqqv
  obtain ⟨b, hbL, -, hb⟩ := hcol r hrL hrp (hrt.trans (by
    rw [hqt, Complex.ofReal_re]; exact hα2.trans (min_le_left _ _)))
  -- the error vector
  set y : E := (q * v * b) Ω - q (T (v Ω)) with hy
  have hqy : q y = y := by
    have h1 : ∀ ξ, q (q ξ) = q ξ := fun ξ => by
      rw [← mul_apply_eq_comp, hqp.isIdempotentElem.eq]
    rw [hy, map_sub, h1]
    congr 1
    exact h1 _
  have hyn : ‖y‖ ≤ δ * (Real.sqrt α * ‖v Ω‖) := by
    have h1 := hb (q * v) (mul_mem (hDL q hqD) (hAL v hv))
    rw [hcr] at h1
    have h2 : T ((q * v) Ω) = q (T (v Ω)) :=
      congrArg (fun f : E →L[ℂ] E => f (v Ω)) (hTD q hqD)
    rw [h2, norm_sub_rev] at h1
    have h3 : ‖(q * v) Ω‖ = Real.sqrt α * ‖v Ω‖ := by
      rw [← hqn]; exact slice_norm (Y := Y) (c := true) hΩ hfree' hqD hvU
    rwa [h3] at h1
  -- a letter with a small slice
  have hUc : IsClosed (US Y Ω true : Set E) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace (US Y Ω true) := hUc.completeSpace_coe
  set z : Fin (M + 1) → E := fun i => (US Y Ω true).starProjection (x i y) with hz
  have hbes : ∑ i, ‖z i‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    refine slice_bessel (Y := Y) (c := true) hΩ hfree' x hxD hxo y z
      (fun i => Submodule.starProjection_apply_mem _ _) fun i => ?_
    have h1 := Submodule.starProjection_inner_eq_zero (K := US Y Ω true) (x i y) (z i)
      (Submodule.starProjection_apply_mem _ _)
    rw [inner_sub_left, sub_eq_zero] at h1
    have h2 := congrArg (starRingEnd ℂ) h1
    rw [inner_conj_symm, inner_conj_symm] at h2
    exact h2
  obtain ⟨i, hi⟩ : ∃ i, ‖z i‖ ^ 2 ≤ ‖y‖ ^ 2 / (M + 1) := by
    by_contra hcon
    push_neg at hcon
    have h1 := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) ⟨(0 : Fin (M + 1)), Finset.mem_univ _⟩
      (fun i _ => hcon i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    push_cast at h1
    rw [mul_div_cancel₀ _ (by positivity : (M : ℝ) + 1 ≠ 0)] at h1
    linarith
  refine ⟨x i, hxD i, hx1 i, hx0 i, ?_⟩
  -- word isometries
  have hstep : ∀ ζ ∈ US Y Ω true, (s * x i) ζ ∈ US Y Ω true ∧ ‖(s * x i) ζ‖ = ‖ζ‖ := by
    intro ζ hζ
    have h1 : x i ζ ∈ VS Y Ω true := mul_U (Y := Y) (c := true) (hxD i) (hx0 i) hζ
    have h2 : s (x i ζ) ∈ VS Y Ω false :=
      mul_U (Y := Y) (c := false) hsA hs0 (V_le_U (by decide) h1)
    refine ⟨V_le_U (by decide) h2, ?_⟩
    rw [mul_apply_eq_comp, hsn, slice_norm (Y := Y) (c := true) hΩ hfree' (hxD i) hζ, hx1, one_mul]
  have hpow : ∀ n, ∀ ζ ∈ US Y Ω true, ((s * x i) ^ n) ζ ∈ US Y Ω true ∧
      ‖((s * x i) ^ n) ζ‖ = ‖ζ‖ := by
    intro n
    induction n with
    | zero => intro ζ hζ; simpa using hζ
    | succ n ih =>
      intro ζ hζ
      obtain ⟨h1, h2⟩ := hstep ζ hζ
      obtain ⟨h3, h4⟩ := ih _ h1
      rw [pow_succ, mul_apply_eq_comp]
      exact ⟨h3, h4.trans h2⟩
  -- operator norm of the letters
  have hxn : ‖x i‖ ≤ (Real.sqrt (t' / 2))⁻¹ := by
    refine (x i).opNorm_le_bound (by positivity) fun ξ => ?_
    have h1 : ⟪x i ξ, x i ξ⟫_ℂ = ((α⁻¹ : ℝ) : ℂ) * ⟪q ξ, q ξ⟫_ℂ := by
      rw [adjR, ← mul_apply_eq_comp, hxx, ContinuousLinearMap.smul_apply, inner_smul_left,
        Complex.conj_ofReal, adjR q, hqp.isSelfAdjoint.star_eq, ← mul_apply_eq_comp,
        hqp.isIdempotentElem.eq]
    rw [insq, insq] at h1
    have h2 : ‖x i ξ‖ ^ 2 = α⁻¹ * ‖q ξ‖ ^ 2 := by exact_mod_cast h1
    have h3 : ‖q ξ‖ ≤ ‖ξ‖ := by
      have h4 : ⟪q ξ, q ξ⟫_ℂ = ⟪ξ, q ξ⟫_ℂ := by
        rw [adjL, hqp.isSelfAdjoint.star_eq, ← mul_apply_eq_comp, hqp.isIdempotentElem.eq]
      have h5 := norm_inner_le_norm (𝕜 := ℂ) ξ (q ξ)
      rw [← h4, insq] at h5
      have h6 : ‖q ξ‖ ^ 2 ≤ ‖ξ‖ * ‖q ξ‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h5; exact h5
      rcases (norm_nonneg (q ξ)).eq_or_lt with h7 | h7
      · rw [← h7]; positivity
      · nlinarith
    have h8 : α⁻¹ ≤ ((Real.sqrt (t' / 2))⁻¹) ^ 2 := by
      rw [inv_pow, Real.sq_sqrt (by positivity)]
      exact inv_anti₀ (by positivity) hα1
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [h2, mul_pow]
    gcongr
  have hAn : ‖(s * x i) ^ k‖ ≤ C := by
    have h1 : ‖s * x i‖ ≤ (Real.sqrt (t' / 2))⁻¹ :=
      (norm_mul_le _ _).trans ((mul_le_mul hsop hxn (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _))
    have h2 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have h3 : ∀ n : ℕ, ‖(s * x i) ^ n‖ ≤ ((Real.sqrt (t' / 2))⁻¹) ^ n := by
      intro n
      induction n with
      | zero => simpa using h2
      | succ n ih =>
        rw [pow_succ, pow_succ]
        exact (norm_mul_le _ _).trans (mul_le_mul ih h1 (norm_nonneg _) (by positivity))
    exact h3 k
  -- first part: the column bound
  set w := (s * x i) ^ (k + 1) * v with hw
  have hxqv : x i * v = x i * (q * v) := by rw [← mul_assoc, hxq]
  have hwr : w * r = w := by
    rw [hw, pow_succ]
    simp only [mul_assoc]
    rw [show x i * (v * r) = x i * (q * v * r) by rw [← mul_assoc, hxqv, mul_assoc], hcr, ← hxqv]
  have hwL : w ∈ L := mul_mem (pow_mem (mul_mem (hAL s hsA) (hDL _ (hxD i))) _) (hAL v hv)
  have hwn : ‖w Ω‖ = ‖v Ω‖ := (hpow (k + 1) _ hvU).2
  have c1 : ‖T (w Ω) - (w * b) Ω‖ ≤ δ * ‖v Ω‖ := by
    have h1 := hb w hwL
    rwa [hwr, hwn] at h1
  -- second part
  have hxqξ : ∀ ξ, x i (q ξ) = x i ξ := fun ξ => by rw [← mul_apply_eq_comp, hxq]
  have c2 : (w * b) Ω - ((s * x i) ^ (k + 1)) (T (v Ω)) = ((s * x i) ^ k) (s (x i y)) := by
    have h1 : x i y = x i (v (b Ω)) - x i (T (v Ω)) := by
      rw [hy, map_sub, hxqξ]
      congr 1
      exact hxqξ _
    rw [h1, hw, pow_succ, map_sub, map_sub]
    rfl
  have hxy : ‖x i y‖ ≤ δ * ‖v Ω‖ := by
    have h1 : ⟪x i y, x i y⟫_ℂ = ((α⁻¹ : ℝ) : ℂ) * ⟪y, y⟫_ℂ := by
      rw [adjR, ← mul_apply_eq_comp, hxx, ContinuousLinearMap.smul_apply, inner_smul_left,
        Complex.conj_ofReal, hqy]
    rw [insq, insq] at h1
    have h2 : ‖x i y‖ ^ 2 = α⁻¹ * ‖y‖ ^ 2 := by exact_mod_cast h1
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [h2]
    calc α⁻¹ * ‖y‖ ^ 2 ≤ α⁻¹ * (δ * (Real.sqrt α * ‖v Ω‖)) ^ 2 := by gcongr
      _ = α⁻¹ * (Real.sqrt α) ^ 2 * (δ * ‖v Ω‖) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hα0.le, inv_mul_cancel₀ hα0.ne', one_mul]
  have hyn' : ‖y‖ ≤ δ * ‖v Ω‖ := by
    refine hyn.trans ?_
    have h1 : Real.sqrt α ≤ 1 := Real.sqrt_le_one.mpr (hα2.trans (min_le_right _ _))
    have h2 : Real.sqrt α * ‖v Ω‖ ≤ 1 * ‖v Ω‖ := by gcongr
    rw [one_mul] at h2
    gcongr
  have c3 : ‖((s * x i) ^ k) (s (x i y))‖ ≤ δ * ‖v Ω‖ + η := by
    have h0 : x i y = (x i y - z i) + z i := by abel
    have h1 : x i y - z i ∈ VS Y Ω true :=
      Uperp_le_V hΩ hcyc hL' hfree' true (Submodule.sub_starProjection_mem_orthogonal _)
    have h2 : s (x i y - z i) ∈ US Y Ω true :=
      V_le_U (by decide) (mul_U (Y := Y) (c := false) hsA hs0 (V_le_U (by decide) h1))
    have h3 : ‖((s * x i) ^ k) (s (x i y - z i))‖ ≤ ‖x i y‖ := by
      rw [(hpow k _ h2).2, hsn]
      have h4 : ⟪z i, x i y - z i⟫_ℂ = 0 := U_orth_V hfree' (Submodule.starProjection_apply_mem _ _) h1
      have h5 := norm_add_sq (𝕜 := ℂ) (z i) (x i y - z i)
      rw [h4, add_sub_cancel] at h5
      simp only [map_zero, mul_zero, add_zero] at h5
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [h5]; nlinarith [sq_nonneg ‖z i‖]
    have h6 : ‖((s * x i) ^ k) (s (z i))‖ ≤ η := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [hsn]
      refine (mul_le_mul_of_nonneg_right hAn (norm_nonneg _)).trans ?_
      refine (sq_le_sq₀ (by positivity) hη.le).mp ?_
      have hM1 : (0 : ℝ) < M + 1 := by positivity
      have h7 : (P / η) ^ 2 < M + 1 := hM.trans (by linarith)
      rw [div_pow, div_lt_iff₀ (by positivity)] at h7
      calc (C * ‖z i‖) ^ 2 = C ^ 2 * ‖z i‖ ^ 2 := by ring
        _ ≤ C ^ 2 * ((δ * ‖v Ω‖) ^ 2 / (M + 1)) := by
            gcongr
            exact hi.trans (by gcongr)
        _ = P ^ 2 / (M + 1) := by rw [hP]; ring
        _ ≤ η ^ 2 := by
            rw [div_le_iff₀ hM1]; linarith
    calc _ = ‖((s * x i) ^ k) (s (x i y - z i)) + ((s * x i) ^ k) (s (z i))‖ := by
            rw [← map_add, ← map_add, ← h0]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (h3.trans hxy) h6)
  calc _ = ‖(T (w Ω) - (w * b) Ω) + ((w * b) Ω - ((s * x i) ^ (k + 1)) (T (v Ω)))‖ := by
          congr 1; change T (w Ω) - _ = _; abel
    _ ≤ δ * ‖v Ω‖ + (δ * ‖v Ω‖ + η) := by
          refine (norm_add_le _ _).trans (add_le_add c1 ?_)
          rw [c2]; exact c3
    _ = _ := by ring

end Kit

end

end Propagation

open scoped InnerProductSpace ComplexOrder BigOperators in
theorem Propagation.result : Corner.H3 := by
  unfold Corner.H3
  intro E _ _ _ L D A F Ω t δ T s hΩ htr hcyc hL _ hFm hD _ hfree hsA hss hs2 hs0 ht hδ hTD _ hcol
    k a ha η hη
  refine ⟨1, one_mem D, ?_⟩
  have h1 : ‖(1 : E →L[ℂ] E) Ω‖ = 1 := hΩ
  cases k with
  | zero =>
    obtain ⟨x, hxD, hx1, hx0, -⟩ := Propagation.propagation
      hΩ htr hcyc hL hFm hD hfree hsA hss hs2 hs0 ht hδ hTD hcol 0 a ha η hη
    refine ⟨x, hxD, h1, hx1, hx0, ?_⟩
    simp only [pow_zero, mul_one, one_mul, sub_self, ContinuousLinearMap.zero_apply, norm_zero]
    positivity
  | succ k =>
    obtain ⟨x, hxD, hx1, hx0, hx⟩ := Propagation.propagation
      hΩ htr hcyc hL hFm hD hfree hsA hss hs2 hs0 ht hδ hTD hcol k a ha η hη
    refine ⟨x, hxD, h1, hx1, hx0, ?_⟩
    rw [one_mul]
    exact hx

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4e3f2ae8e5cd6433495f0b70baf278e8c8eb6c04/proofs/mo-478297.R1.H2.R1.H4.R1.H4.R1.H1.R1.H4.R1.H1.lean
/-!
A projection of trace one half above `e` in a hyperfinite tracial algebra. Zorn's lemma gives a maximal
projection above `e` of trace at most one half. If its trace were smaller, the right support of a small
diagonal matrix unit times the complement could be added.
-/


namespace Symmetry

open scoped InnerProductSpace ComplexOrder BigOperators
open Complex ContinuousLinearMap

noncomputable section

section Kit

open ReducedWords (adjL adjR proj_commute insq)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The right support of `c = q c` has trace at most the trace of `q`. -/
private lemma right_support {L : StarSubalgebra ℂ (E →L[ℂ] E)} {S : Set (E →L[ℂ] E)} {Ω : E}
    (hS : ∀ g ∈ S, star g ∈ S) (hL : Set.centralizer S = L)
    (htr : ∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    {c q : E →L[ℂ] E} (hc : c ∈ L) (hqp : IsStarProjection q) (hqc : q * c = c) :
    ∃ r ∈ L, IsStarProjection r ∧ c * r = c ∧ (∀ g : E →L[ℂ] E, c * g = 0 → r * g = 0) ∧
      (⟪r Ω, Ω⟫_ℂ).re ≤ (⟪q Ω, Ω⟫_ℂ).re := by
  have hcomm : ∀ x ∈ L, ∀ g ∈ S, g * x = x * g := by
    intro x hx g hg
    have hx' : x ∈ Set.centralizer S := by rw [hL]; exact hx
    exact hx' g hg
  set B : E →L[ℂ] E := star c * c with hB
  have hBL : B ∈ L := mul_mem (star_mem hc) hc
  have hBc : ∀ ξ η, ⟪B ξ, η⟫_ℂ = ⟪c ξ, c η⟫_ℂ := by
    intro ξ η; rw [hB, mul_apply_eq_comp, adjL, star_star]
  have hBs : ∀ ξ η, ⟪B ξ, η⟫_ℂ = ⟪ξ, B η⟫_ℂ := by
    intro ξ η; rw [hBc, hB, mul_apply_eq_comp, adjL c, ]
  set Z : Submodule ℂ E := (LinearMap.ker (B : E →ₗ[ℂ] E))ᗮ with hZ
  set r := Z.starProjection with hr
  have hker : ∀ ξ, B ξ = 0 → c ξ = 0 := by
    intro ξ h
    have := hBc ξ ξ
    rw [h, inner_zero_left] at this
    exact inner_self_eq_zero.mp this.symm
  have hkc : IsClosed ((LinearMap.ker (B : E →ₗ[ℂ] E) : Submodule ℂ E) : Set E) :=
    B.isClosed_ker
  haveI : CompleteSpace (LinearMap.ker (B : E →ₗ[ℂ] E)) := hkc.completeSpace_coe
  have hBr : ∀ ξ, B (r ξ) = B ξ := by
    intro ξ
    have h1 : ξ - r ξ ∈ Zᗮ := Submodule.sub_starProjection_mem_orthogonal ξ
    rw [hZ, Submodule.orthogonal_orthogonal] at h1
    have h2 : B (ξ - r ξ) = 0 := h1
    rw [map_sub, sub_eq_zero] at h2
    exact h2.symm
  have hcr : c * r = c := by
    ext ξ
    have h1 : c (ξ - r ξ) = 0 := hker _ (by rw [map_sub, hBr, sub_self])
    rw [map_sub, sub_eq_zero] at h1
    exact h1.symm
  have hrL : r ∈ L := by
    rw [← SetLike.mem_coe, ← hL]
    intro g hg
    refine proj_commute Z g ?_ ?_
    · intro z hz
      refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
      rw [adjR]
      refine (Submodule.mem_orthogonal _ _).mp hz _ ?_
      change B ((star g) u) = 0
      have h1 := hcomm B hBL (star g) (hS g hg)
      rw [← mul_apply_eq_comp, ← h1, mul_apply_eq_comp, show B u = 0 from hu, map_zero]
    · intro z hz
      refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
      rw [adjR, star_star]
      refine (Submodule.mem_orthogonal _ _).mp hz _ ?_
      change B (g u) = 0
      have h1 := hcomm B hBL g hg
      rw [← mul_apply_eq_comp, ← h1, mul_apply_eq_comp, show B u = 0 from hu, map_zero]
  have hrg : ∀ g : E →L[ℂ] E, c * g = 0 → r * g = 0 := by
    intro g hg
    ext ξ
    have h1 : c (g ξ) = 0 := by
      have := congrArg (fun f : E →L[ℂ] E => f ξ) hg
      simpa using this
    have h2 : g ξ ∈ Zᗮ := by
      rw [hZ, Submodule.orthogonal_orthogonal]
      change B (g ξ) = 0
      rw [hB, mul_apply_eq_comp, h1, map_zero]
    change Z.starProjection (g ξ) = 0
    exact (Submodule.starProjection_apply_eq_zero_iff Z).mpr h2
  refine ⟨r, hrL, isStarProjection_starProjection, hcr, hrg, ?_⟩
  -- the resolvent estimate
  have hpos : ∀ ξ, 0 ≤ (⟪B ξ, ξ⟫_ℂ).re := by
    intro ξ; rw [hBc]; exact inner_self_nonneg (𝕜 := ℂ)
  have hres : ∀ ε : ℝ, 0 < ε → ∃ R ∈ L, (∀ ξ, B (R ξ) + (ε : ℂ) • R ξ = ξ) ∧
      (∀ ξ, R (B ξ) = B (R ξ)) := by
    intro ε hε
    have hBp : (0 : E →L[ℂ] E) ≤ B := star_mul_self_nonneg c
    have hu : IsUnit (B + (ε : ℂ) • (1 : E →L[ℂ] E)) := by
      have h1 : ((ε : ℝ) • (1 : E →L[ℂ] E)) ≤ B + (ε : ℂ) • (1 : E →L[ℂ] E) := by
        have : ((ε : ℂ) • (1 : E →L[ℂ] E)) = ((ε : ℝ) • (1 : E →L[ℂ] E)) := by
          ext; simp
        rw [this]; exact le_add_of_nonneg_left hBp
      refine CStarAlgebra.isUnit_of_le _ h1 ?_
      exact IsStrictlyPositive.smul hε isStrictlyPositive_one
    obtain ⟨u, hu⟩ := hu
    have huL : ∀ g ∈ S, g * (u : E →L[ℂ] E) = u * g := by
      intro g hg
      rw [hu, mul_add, add_mul, hcomm B hBL g hg]
      simp
    have huB : B * (u : E →L[ℂ] E) = u * B := by
      rw [hu, mul_add, add_mul]; simp
    have hinv : ∀ g : E →L[ℂ] E, g * (u : E →L[ℂ] E) = u * g →
        g * ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) = (u⁻¹ : (E →L[ℂ] E)ˣ) * g := by
      intro g hg
      exact (Commute.units_inv_right (show Commute g (u : E →L[ℂ] E) from hg)).eq
    refine ⟨((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E), ?_, ?_, ?_⟩
    · rw [← SetLike.mem_coe, ← hL]
      intro g hg
      exact hinv g (huL g hg)
    · intro ξ
      have h1 := congrArg (fun f : E →L[ℂ] E => f ξ) u.mul_inv
      rw [hu] at h1
      simpa using h1
    · intro ξ
      have h1 := congrArg (fun f : E →L[ℂ] E => f ξ) (hinv B huB)
      simpa using h1.symm
  have hcontr : ∀ ε : ℝ, 0 < ε → ∀ w : E, ‖B w‖ ≤ ‖B w + (ε : ℂ) • w‖ := by
    intro ε hε w
    have h1 := norm_add_sq (𝕜 := ℂ) (B w) ((ε : ℂ) • w)
    rw [inner_smul_right] at h1
    have h2 : 0 ≤ RCLike.re ((ε : ℂ) * ⟪B w, w⟫_ℂ) := by
      change 0 ≤ ((ε : ℂ) * ⟪B w, w⟫_ℂ).re
      rw [Complex.re_ofReal_mul]; exact mul_nonneg hε.le (hpos w)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖(ε : ℂ) • w‖])
  have htrace : ∀ ε : ℝ, 0 < ε → ∀ R ∈ L, (∀ ξ, B (R ξ) + (ε : ℂ) • R ξ = ξ) →
      (⟪(B * R) Ω, Ω⟫_ℂ).re ≤ (⟪q Ω, Ω⟫_ℂ).re := by
    intro ε hε R hR hRe
    have h1 : ⟪(B * R) Ω, Ω⟫_ℂ = ⟪(c * R * star c) Ω, Ω⟫_ℂ := by
      rw [hB, mul_assoc, htr _ (star_mem hc) _ (mul_mem hc hR)]
    set ζ := R ((star c) Ω) with hζ
    have h2 := hRe ((star c) Ω)
    rw [← hζ] at h2
    have h3 : ⟪(c * R * star c) Ω, Ω⟫_ℂ = ⟪c ζ, Ω⟫_ℂ := rfl
    have h4 : c ζ = q (c ζ) := by
      conv_lhs => rw [← hqc]
      rfl
    have h5 : ⟪c ζ, Ω⟫_ℂ = ⟪c ζ, q Ω⟫_ℂ := by
      conv_lhs => rw [h4, adjL, hqp.isSelfAdjoint.star_eq]
    have h6 : ⟪c ζ, Ω⟫_ℂ = ⟪ζ, B ζ⟫_ℂ + (ε : ℂ) * ⟪ζ, ζ⟫_ℂ := by
      rw [adjL, ← h2, inner_add_right, inner_smul_right]
    have h7 : ‖c ζ‖ ^ 2 ≤ (⟪c ζ, Ω⟫_ℂ).re := by
      rw [h6, ← hBs, hBc, insq, insq]
      have : (((‖c ζ‖ ^ 2 : ℝ) : ℂ) + (ε : ℂ) * ((‖ζ‖ ^ 2 : ℝ) : ℂ)) =
        ((‖c ζ‖ ^ 2 + ε * ‖ζ‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      refine le_of_le_of_eq ?_ (congrArg Complex.re this).symm
      rw [Complex.ofReal_re]
      nlinarith [sq_nonneg ‖ζ‖]
    have h8 : (⟪c ζ, Ω⟫_ℂ).re ≤ ‖c ζ‖ * ‖q Ω‖ := by
      rw [h5]; exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have h9 : (⟪q Ω, Ω⟫_ℂ).re = ‖q Ω‖ ^ 2 := by
      have : ⟪q Ω, Ω⟫_ℂ = ⟪q Ω, q Ω⟫_ℂ := by
        conv_rhs => rw [adjL, hqp.isSelfAdjoint.star_eq, ← mul_apply_eq_comp,
          hqp.isIdempotentElem.eq]
        rw [adjL, hqp.isSelfAdjoint.star_eq]
      rw [this, insq, Complex.ofReal_re]
    rw [h1, h3, h9]
    nlinarith [sq_nonneg (‖c ζ‖ - ‖q Ω‖), norm_nonneg (c ζ), norm_nonneg (q Ω)]
  -- the resolvents converge to the support
  have hrZ : r Ω ∈ closure (Set.range B) := by
    have h1 : r Ω ∈ Z := Submodule.starProjection_apply_mem _ _
    have h2 : Zᗮ = LinearMap.ker (B : E →ₗ[ℂ] E) := Submodule.orthogonal_orthogonal _
    have h3 : (LinearMap.range (B : E →ₗ[ℂ] E))ᗮ ≤ Zᗮ := by
      rw [h2]
      intro w hw
      change B w = 0
      have := (Submodule.mem_orthogonal _ _).mp hw (B (B w)) ⟨B w, rfl⟩
      rw [hBs] at this
      exact inner_self_eq_zero.mp this
    have h4 := Submodule.orthogonal_le h3
    have h5 := h4 (Submodule.le_orthogonal_orthogonal Z h1)
    rw [Submodule.orthogonal_orthogonal_eq_closure] at h5
    exact h5
  apply le_of_forall_pos_le_add
  intro η hη
  set M := ‖Ω‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨_, ⟨ζ, rfl⟩, hζ⟩ := Metric.mem_closure_iff.mp hrZ (η / (4 * M)) (by positivity)
  rw [dist_eq_norm] at hζ
  set ε := η / (4 * M * (‖ζ‖ + 1)) with hεd
  have hε : 0 < ε := by positivity
  obtain ⟨R, hR, hRe, hRB⟩ := hres ε hε
  have hBR : ∀ ξ, ‖B (R ξ)‖ ≤ ‖ξ‖ := fun ξ => by
    have := hcontr ε hε (R ξ); rwa [hRe] at this
  have e1 : B (R Ω) = B (R (r Ω)) := by rw [← hRB, ← hRB, hBr]
  have e2 : B (R (B ζ)) - B ζ = -((ε : ℂ) • B (R ζ)) := by
    have h1 := hRe (B ζ)
    rw [hRB ζ] at h1 ⊢
    rw [eq_neg_iff_add_eq_zero]
    rw [← sub_eq_zero] at h1
    rw [← h1]; abel
  have e3 : ‖r Ω - B (R Ω)‖ ≤ 3 * η / (4 * M) := by
    have h1 : r Ω - B (R Ω) = (r Ω - B ζ) - B (R (r Ω - B ζ)) - (B (R (B ζ)) - B ζ) := by
      rw [e1, map_sub, map_sub]; abel
    rw [h1, e2, sub_neg_eq_add]
    have h2 : ‖(ε : ℂ) • B (R ζ)‖ ≤ η / (4 * M) := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le]
      calc ε * ‖B (R ζ)‖ ≤ ε * (‖ζ‖ + 1) := by
            gcongr; linarith [hBR ζ]
        _ = _ := by rw [hεd]; field_simp
    calc _ ≤ ‖r Ω - B ζ‖ + ‖B (R (r Ω - B ζ))‖ + ‖(ε : ℂ) • B (R ζ)‖ :=
          (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ η / (4 * M) + η / (4 * M) + η / (4 * M) :=
          add_le_add (add_le_add hζ.le ((hBR _).trans hζ.le)) h2
      _ = _ := by ring
  have e4 : (⟪r Ω, Ω⟫_ℂ).re = (⟪(B * R) Ω, Ω⟫_ℂ).re + (⟪r Ω - B (R Ω), Ω⟫_ℂ).re := by
    rw [inner_sub_left, Complex.sub_re, mul_apply_eq_comp]; ring
  have e5 : (⟪r Ω - B (R Ω), Ω⟫_ℂ).re ≤ η := by
    refine ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans ?_
    calc _ ≤ 3 * η / (4 * M) * M := by
            gcongr; simp [M]
      _ ≤ η := by
            have : 3 * η / (4 * M) * M = 3 * η / 4 := by field_simp
            rw [this]; linarith
  rw [e4]
  exact add_le_add (htrace ε hε R hR hRe) e5

/-- Diagonal matrices of arbitrarily large size inside `D`, with the normalized trace. -/
private lemma exists_diag {D : StarSubalgebra ℂ (E →L[ℂ] E)} {F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)}
    {Ω : E} (hΩ : ‖Ω‖ = 1)
    (htr : ∀ x ∈ D, ∀ y ∈ D, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ))
    (hD : Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = D) (n₀ : ℕ) :
    ∃ n, n₀ ≤ n ∧ 0 < n ∧ ∃ Δ : (Fin n → ℂ) → (E →L[ℂ] E), (∀ g, Δ g ∈ D) ∧
      (∀ g h, Δ (g * h) = Δ g * Δ h) ∧ (∀ g, Δ (star g) = star (Δ g)) ∧ (∀ (a : ℂ) g, Δ (a • g) = a • Δ g) ∧
      (∀ g, ⟪(Δ g) Ω, Ω⟫_ℂ = starRingEnd ℂ ((∑ i, g i) / n)) ∧
      ∀ x : E →L[ℂ] E, (∀ i, Δ (Pi.single i 1) * x = 0) → x = 0 := by
  obtain ⟨n, hn, ⟨φ⟩⟩ := hFm (n₀ + 1)
  have hn0 : 0 < n := by omega
  have hFD : ∀ x ∈ F (n₀ + 1), x ∈ D := by
    intro x hx
    rw [← SetLike.mem_coe, ← hD]
    exact Set.subset_centralizer_centralizer (Set.mem_iUnion.mpr ⟨_, hx⟩)
  let ψ : Matrix (Fin n) (Fin n) ℂ → (E →L[ℂ] E) := fun X => (φ.symm X : E →L[ℂ] E)
  have hψD : ∀ X, ψ X ∈ D := fun X => hFD _ (φ.symm X).2
  have hψm : ∀ X Y, ψ (X * Y) = ψ X * ψ Y := by intro X Y; simp [ψ]
  have hψa : ∀ X Y, ψ (X + Y) = ψ X + ψ Y := by intro X Y; simp [ψ]
  have hψs : ∀ (a : ℂ) X, ψ (a • X) = a • ψ X := by intro a X; simp [ψ]
  have hψst : ∀ X, ψ (star X) = star (ψ X) := by
    intro X; change ((φ.symm (star X) : F (n₀ + 1)) : E →L[ℂ] E) = _; rw [map_star]; rfl
  have hψ1 : ψ 1 = 1 := by simp [ψ]
  let f : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun X => ⟪Ω, (ψ X) Ω⟫_ℂ
      map_add' := by intro X Y; rw [hψa, ContinuousLinearMap.add_apply, inner_add_right]
      map_smul' := by
        intro a X; rw [hψs, ContinuousLinearMap.smul_apply, inner_smul_right]; rfl }
  have hfc : ∀ X, ⟪(ψ X) Ω, Ω⟫_ℂ = starRingEnd ℂ (f X) := by
    intro X; exact (inner_conj_symm _ _).symm
  have hft : ∀ X Y, f (X * Y) = f (Y * X) := by
    intro X Y
    have h1 := htr _ (hψD X) _ (hψD Y)
    rw [← hψm, ← hψm, hfc, hfc] at h1
    exact (starRingEnd ℂ).injective h1
  have hf1 : f 1 = 1 := by
    change ⟪Ω, (ψ 1) Ω⟫_ℂ = 1
    rw [hψ1, one_apply_eq_self, inner_self_eq_norm_sq_to_K, hΩ]; simp
  have hdd : ∀ a b : Fin n, f (Matrix.single a a 1) = f (Matrix.single b b 1) := by
    intro a b
    have h1 := hft (Matrix.single a b 1) (Matrix.single b a 1)
    simpa using h1
  have hdiag : ∀ g : Fin n → ℂ, Matrix.diagonal g = ∑ i, g i • Matrix.single i i (1 : ℂ) := by
    intro g
    rw [← Matrix.sum_single_eq_diagonal]
    simp
  let a₀ : Fin n := ⟨0, hn0⟩
  have hfd : ∀ g : Fin n → ℂ, f (Matrix.diagonal g) = (∑ i, g i) * f (Matrix.single a₀ a₀ 1) := by
    intro g
    rw [hdiag, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, hdd i a₀]
  have hval : f (Matrix.single a₀ a₀ 1) = 1 / n := by
    have h1 := hfd (fun _ => 1)
    rw [show (Matrix.diagonal (fun _ : Fin n => (1 : ℂ))) = 1 from Matrix.diagonal_one, hf1] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    rw [eq_div_iff this, mul_comm]; exact h1.symm
  refine ⟨n, by omega, hn0, fun g => ψ (Matrix.diagonal g), fun g => hψD _, ?_, ?_, ?_, ?_, ?_⟩
  · intro g h
    rw [← hψm, Matrix.diagonal_mul_diagonal]; rfl
  · intro g
    rw [← hψst, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  · intro a g
    rw [← hψs, ← Matrix.diagonal_smul]
  · intro g
    rw [hfc, hfd, hval, mul_one_div]
  · intro x hx
    have h1 : ψ (∑ i : Fin n, Matrix.diagonal (Pi.single i (1 : ℂ))) = 1 := by
      rw [← hψ1]; congr 1
      ext a b
      rw [Matrix.sum_apply]
      by_cases hab : a = b
      · subst hab; simp [Matrix.diagonal_apply_eq, Pi.single_apply]
      · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
    have h2 : ∀ s : Finset (Fin n), ψ (∑ i ∈ s, Matrix.diagonal (Pi.single i (1 : ℂ))) * x = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [ψ]
      | insert a s ha ih => rw [Finset.sum_insert ha, hψa, add_mul, ih, add_zero]; exact hx a
    have h3 := h2 Finset.univ
    rwa [h1, one_mul] at h3


private lemma tr_proj {p : E →L[ℂ] E} (hp : IsStarProjection p) (Ω : E) :
    ⟪p Ω, Ω⟫_ℂ = ((‖p Ω‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : p (p Ω) = p Ω := by
    rw [← mul_apply_eq_comp, hp.isIdempotentElem.eq]
  rw [← insq]
  conv_rhs => rw [adjR, hp.isSelfAdjoint.star_eq, h1]

/-- Upper bounds of chains of projections: the projection onto the closed union of the ranges. -/
private lemma chain_sup {D : StarSubalgebra ℂ (E →L[ℂ] E)} {S : Set (E →L[ℂ] E)} {Ω : E}
    (hS : ∀ g ∈ S, star g ∈ S) (hD : Set.centralizer S = D)
    (c : Set (E →L[ℂ] E)) (hne : c.Nonempty) (hcD : ∀ p ∈ c, p ∈ D)
    (hdir : ∀ p ∈ c, ∀ q ∈ c, q * p = p ∨ p * q = q) (K : ℝ) (hK : ∀ p ∈ c, IsStarProjection p ∧ ‖p Ω‖ ≤ K) :
    ∃ P ∈ D, IsStarProjection P ∧ (∀ p ∈ c, P * p = p) ∧ ‖P Ω‖ ≤ K := by
  have hcomm : ∀ x ∈ D, ∀ g ∈ S, g * x = x * g := by
    intro x hx g hg
    have hx' : x ∈ Set.centralizer S := by rw [hD]; exact hx
    exact hx' g hg
  let Y : Submodule ℂ E :=
    { carrier := {ξ | ∃ p ∈ c, p ξ = ξ}
      zero_mem' := by obtain ⟨p, hp⟩ := hne; exact ⟨p, hp, map_zero p⟩
      add_mem' := by
        rintro a b ⟨p, hp, ha⟩ ⟨q, hq, hb⟩
        rcases hdir p hp q hq with h | h
        · refine ⟨q, hq, ?_⟩
          have : q a = a := by rw [← ha, ← mul_apply_eq_comp, h]
          rw [map_add, this, hb]
        · refine ⟨p, hp, ?_⟩
          have : p b = b := by rw [← hb, ← mul_apply_eq_comp, h]
          rw [map_add, this, ha]
      smul_mem' := by
        rintro a b ⟨p, hp, hb⟩
        exact ⟨p, hp, by rw [map_smul, hb]⟩ }
  set Z := Y.topologicalClosure with hZ
  haveI : CompleteSpace Z := Y.isClosed_topologicalClosure.completeSpace_coe
  have hinv : ∀ g ∈ S, ∀ z ∈ Z, g z ∈ Z := by
    intro g hg z hz
    have h1 : Set.MapsTo g (Y : Set E) (Y : Set E) := by
      rintro ξ ⟨p, hp, h⟩
      refine ⟨p, hp, ?_⟩
      rw [← mul_apply_eq_comp, ← hcomm p (hcD p hp) g hg, mul_apply_eq_comp, h]
    exact h1.closure g.continuous hz
  have hYZ : ∀ p ∈ c, ∀ ξ, p ξ ∈ Z := by
    intro p hp ξ
    refine Y.le_topologicalClosure ⟨p, hp, ?_⟩
    rw [← mul_apply_eq_comp, (hK p hp).1.isIdempotentElem.eq]
  refine ⟨Z.starProjection, ?_, isStarProjection_starProjection, ?_, ?_⟩
  · rw [← SetLike.mem_coe, ← hD]
    intro g hg
    exact proj_commute Z g (hinv g hg) (hinv _ (hS g hg))
  · intro p hp
    ext ξ
    change Z.starProjection (p ξ) = p ξ
    exact Submodule.starProjection_eq_self_iff.mpr (hYZ p hp ξ)
  · refine le_of_forall_pos_le_add fun δ hδ => ?_
    have h1 : Z.starProjection Ω ∈ closure (Y : Set E) := Submodule.starProjection_apply_mem Z Ω
    obtain ⟨ζ, ⟨p, hp, hζp⟩, hζ⟩ := Metric.mem_closure_iff.mp h1 δ hδ
    rw [dist_eq_norm] at hζ
    have hpp := (hK p hp).1
    -- the inner product with vectors in the range of `p` only sees `p Ω`
    have hsub : Ω - Z.starProjection Ω ∈ Zᗮ := Submodule.sub_starProjection_mem_orthogonal Ω
    have hpP : p (Z.starProjection Ω) = p Ω := by
      have h2 : p (Ω - Z.starProjection Ω) = 0 := by
        rw [← inner_self_eq_zero (𝕜 := ℂ), adjR, hpp.isSelfAdjoint.star_eq, ← mul_apply_eq_comp,
          hpp.isIdempotentElem.eq]
        exact (Submodule.mem_orthogonal _ _).mp hsub _ (hYZ p hp _)
      rw [map_sub, sub_eq_zero] at h2
      exact h2.symm
    set v := Z.starProjection Ω with hv
    have hort : ⟪p v, v - p v⟫_ℂ = 0 := by
      rw [adjL, hpp.isSelfAdjoint.star_eq, map_sub, ← mul_apply_eq_comp p p,
        hpp.isIdempotentElem.eq, sub_self, inner_zero_right]
    have hdist : ‖v - p v‖ ≤ ‖v - ζ‖ := by
      have h3 : v - ζ = (v - p v) + p (v - ζ) := by rw [map_sub, hζp]; abel
      have h4 : ⟪v - p v, p (v - ζ)⟫_ℂ = 0 := by
        rw [adjR, hpp.isSelfAdjoint.star_eq, map_sub, ← mul_apply_eq_comp p p,
          hpp.isIdempotentElem.eq, sub_self, inner_zero_left]
      have h5 := norm_add_sq (𝕜 := ℂ) (v - p v) (p (v - ζ))
      rw [h4, ← h3] at h5
      simp only [map_zero, mul_zero, add_zero] at h5
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖p (v - ζ)‖])
    calc ‖v‖ = ‖p v + (v - p v)‖ := by congr 1; abel
      _ ≤ ‖p v‖ + ‖v - p v‖ := norm_add_le _ _
      _ ≤ K + δ := add_le_add (by rw [hpP]; exact (hK p hp).2) (hdist.trans hζ.le)

private theorem half_trace {D : StarSubalgebra ℂ (E →L[ℂ] E)} {F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)}
    {S : Set (E →L[ℂ] E)} {Ω : E} (hΩ : ‖Ω‖ = 1)
    (hS : ∀ g ∈ S, star g ∈ S) (hDS : Set.centralizer S = D)
    (htr : ∀ x ∈ D, ∀ y ∈ D, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ))
    (hD : Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = D)
    {N : ℕ} (hN : 2 ≤ N) {e : E →L[ℂ] E} (heD : e ∈ D) (hep : IsStarProjection e)
    (heτ : ⟪e Ω, Ω⟫_ℂ = 1 / (N : ℂ)) :
    ∃ d ∈ D, star d = d ∧ d * d = 1 ∧ ⟪d Ω, Ω⟫_ℂ = 0 ∧ d * e = e := by
  set K : ℝ := Real.sqrt (1 / 2) with hKd
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have hK2 : K ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have heK : ‖e Ω‖ ≤ K := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 := tr_proj hep Ω
    rw [heτ] at h1
    have h2 : (1 / (N : ℝ)) = ‖e Ω‖ ^ 2 := by
      apply Complex.ofReal_injective
      rw [← h1]; push_cast; rfl
    rw [← h2]
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    exact one_div_le_one_div_of_le (by norm_num) this
  let T := {p : E →L[ℂ] E // p ∈ D ∧ IsStarProjection p ∧ p * e = e ∧ ‖p Ω‖ ≤ K}
  let r : T → T → Prop := fun p q => q.1 * p.1 = p.1
  have hzorn : ∃ m : T, ∀ a, r m a → r a m := by
    refine exists_maximal_of_chains_bounded (r := r) ?_ ?_
    · intro c hc
      by_cases hne : c.Nonempty
      · have hdir : ∀ p ∈ Subtype.val '' c, ∀ q ∈ Subtype.val '' c, q * p = p ∨ p * q = q := by
          rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
          by_cases hpq : p = q
          · subst hpq; exact Or.inl p.2.2.1.isIdempotentElem.eq
          · exact hc hp hq hpq
        obtain ⟨P, hPD, hPp, hPc, hPK⟩ := chain_sup (Ω := Ω) hS hDS (Subtype.val '' c) (hne.image _)
          (by rintro _ ⟨p, _, rfl⟩; exact p.2.1) hdir K
          (by rintro _ ⟨p, _, rfl⟩; exact ⟨p.2.2.1, p.2.2.2.2⟩)
        obtain ⟨p₀, hp₀⟩ := hne
        refine ⟨⟨P, hPD, hPp, ?_, hPK⟩, fun a ha => hPc _ ⟨a, ha, rfl⟩⟩
        rw [← p₀.2.2.2.1, ← mul_assoc, hPc _ ⟨p₀, hp₀, rfl⟩]
      · exact ⟨⟨e, heD, hep, hep.isIdempotentElem.eq, heK⟩, fun a ha => (hne ⟨a, ha⟩).elim⟩
    · intro a b c hab hbc
      change c.1 * a.1 = a.1
      have hab' : b.1 * a.1 = a.1 := hab
      have hbc' : c.1 * b.1 = b.1 := hbc
      rw [← hab', ← mul_assoc, hbc']
  obtain ⟨⟨m, hmD, hmp, hme, hmK⟩, hmax⟩ := hzorn
  have hmm : m * m = m := hmp.isIdempotentElem.eq
  have hms : star m = m := hmp.isSelfAdjoint.star_eq
  have hmeq : ‖m Ω‖ ^ 2 = 1 / 2 := by
    by_contra hne
    have hlt : ‖m Ω‖ ^ 2 < 1 / 2 := by
      refine lt_of_le_of_ne ?_ hne
      rw [← hK2]; exact pow_le_pow_left₀ (norm_nonneg _) hmK 2
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt (1 / (1 / 2 - ‖m Ω‖ ^ 2))
    obtain ⟨n, hn, hn0, Δ, hΔD, hΔm, hΔs, hΔsm, hΔt, hΔ0⟩ := exists_diag hΩ htr hFm hD n₀
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hnl : 1 / (n : ℝ) ≤ 1 / 2 - ‖m Ω‖ ^ 2 := by
      have h1 : 1 / (1 / 2 - ‖m Ω‖ ^ 2) < n := hn₀.trans_le (by exact_mod_cast hn)
      have h0 : 0 < 1 / 2 - ‖m Ω‖ ^ 2 := by linarith
      rw [div_lt_iff₀ h0] at h1
      rw [div_le_iff₀ hnR]; nlinarith
    have h1m : (1 : E →L[ℂ] E) - m ≠ 0 := by
      intro h
      have h2 : m = 1 := (sub_eq_zero.mp h).symm
      rw [h2, one_apply_eq_self, hΩ] at hlt
      norm_num at hlt
    obtain ⟨i, hi⟩ : ∃ i, Δ (Pi.single i 1) * (1 - m) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact h1m (hΔ0 _ hcon)
    have hfp : IsStarProjection (Δ (Pi.single i 1)) := by
      refine ⟨?_, ?_⟩
      · change Δ _ * Δ _ = Δ _
        rw [← hΔm]; congr 1; ext l; by_cases hl : l = i
        · subst hl; simp
        · simp [hl]
      · change star (Δ _) = Δ _
        rw [← hΔs]; congr 1; ext l; by_cases hl : l = i
        · subst hl; simp
        · simp [hl]
    obtain ⟨g, hgD, hgp, hcg, hg0, hgt⟩ := right_support hS hDS htr
      (mul_mem (hΔD (Pi.single i 1)) (sub_mem (one_mem D) hmD)) hfp
      (by rw [← mul_assoc, hfp.isIdempotentElem.eq])
    have hgm : g * m = 0 := by
      apply hg0
      rw [mul_assoc, sub_mul, one_mul, hmm, sub_self, mul_zero]
    have hgs : star g = g := hgp.isSelfAdjoint.star_eq
    have hgg : g * g = g := hgp.isIdempotentElem.eq
    have hmg : m * g = 0 := by
      have := congrArg star hgm
      rwa [star_mul, hms, hgs, star_zero] at this
    have hsp : IsStarProjection (m + g) := by
      refine ⟨?_, ?_⟩
      · change (m + g) * (m + g) = m + g
        rw [mul_add, add_mul, add_mul, hmm, hgm, hmg, hgg]; simp
      · change star (m + g) = m + g
        rw [star_add, hms, hgs]
    have hgn : ‖g Ω‖ ^ 2 ≤ 1 / n := by
      rw [tr_proj hgp, Complex.ofReal_re, hΔt] at hgt
      have h5 : (∑ l, (Pi.single i (1 : ℂ) : Fin n → ℂ) l) = 1 := by simp
      rw [h5] at hgt
      have h6 : starRingEnd ℂ ((1 : ℂ) / n) = ((1 / n : ℝ) : ℂ) := by
        have : ((1 : ℂ) / n) = ((1 / n : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.conj_ofReal]
      rwa [h6, Complex.ofReal_re] at hgt
    have hsum : ‖(m + g) Ω‖ ^ 2 = ‖m Ω‖ ^ 2 + ‖g Ω‖ ^ 2 := by
      have h7 := tr_proj hsp Ω
      rw [ContinuousLinearMap.add_apply, inner_add_left, tr_proj hmp, tr_proj hgp] at h7
      exact_mod_cast h7.symm
    have hsK : ‖(m + g) Ω‖ ≤ K := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [hsum]; linarith
    have hge : g * e = 0 := by rw [← hme, ← mul_assoc, hgm, zero_mul]
    have h8 := hmax ⟨m + g, add_mem hmD hgD, hsp, by rw [add_mul, hme, hge, add_zero], hsK⟩
      (show (m + g) * m = m by rw [add_mul, hmm, hgm, add_zero])
    have h9 : m * (m + g) = m + g := h8
    rw [mul_add, hmm, hmg, add_zero] at h9
    have h10 : g = 0 := by simpa using h9
    rw [h10, mul_zero] at hcg
    exact hi hcg.symm
  refine ⟨(2 : ℂ) • m - 1, sub_mem (D.smul_mem hmD 2) (one_mem D), ?_, ?_, ?_, ?_⟩
  · rw [star_sub, star_smul, hms, star_one]; simp
  · rw [mul_sub, sub_mul, smul_mul_smul_comm, hmm, mul_one, one_mul]
    module
  · rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, inner_sub_left, inner_smul_left,
      tr_proj hmp, hmeq, one_apply_eq_self, insq, hΩ]
    have h2 : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
    rw [h2]
    norm_num
  · rw [sub_mul, smul_mul_assoc, hme, one_mul]
    module

end Kit

end

end Symmetry

open scoped InnerProductSpace ComplexOrder BigOperators in
theorem Symmetry.result : Compression.H1 := by
  unfold Compression.H1
  intro E _ _ _ L D A F Ω N e hΩ htr _ hL _ hFm hD _ _ hN heD hep heτ
  have hDL : ∀ x ∈ D, x ∈ L := by
    intro x hx
    rw [← SetLike.mem_coe, ← hL]
    exact Set.subset_centralizer_centralizer (Or.inl hx)
  refine Symmetry.half_trace (S := Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) hΩ ?_ hD
    (fun x hx y hy => htr x (hDL x hx) y (hDL y hy)) hFm hD hN heD hep heτ
  intro g hg x hx
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
  have h1 := hg (star x) (Set.mem_iUnion.mpr ⟨j, star_mem (show x ∈ F j from hj)⟩)
  have h2 := congrArg star h1
  rw [star_mul, star_mul, star_star] at h2
  exact h2.symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4e3f2ae8e5cd6433495f0b70baf278e8c8eb6c04/proofs/mo-478297.R1.H2.R1.H4.R1.H4.R1.H1.R1.H4.R1.H2.lean
/-!
Norm bound for the free compression `e f(d s) e`, by reduced-word geometry only (Section 5 of the preprint
`Kadison's similarity theorem through uniform derivation estimates`, OpenAI, 23 September 2026).

`V` is the closed span of the words that start with a letter of `D` orthogonal to `1` and `d`. On the complement
of `V` the projection `e` has norm at most `sqrt (2 / N)`. On `V` the operator `f(d s)` is a multiple of an
isometry, by the `L^2` norm of `f`, and it maps `V` into the complement of `V`.
-/


namespace FreeCompression

open scoped InnerProductSpace ComplexOrder BigOperators
open Complex ContinuousLinearMap

noncomputable section

section Kit

open ReducedWords (adjL adjR proj_commute insq Good wv)
open ReducedWords (US VS clspan_map wv_mem_U wv_mem_V good_nil)
open ReducedWords (vac_mem_U good_cons mul_U V_le_U center_zero center_mem)
open ReducedWords (wv_star words_orth U_orth_V words_dense)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E}

section Trig

private lemma trig_norm {w : E →L[ℂ] E} (hw : w ∈ unitary (E →L[ℂ] E)) (m : ℕ) (c : ℕ → ℝ) (B : ℝ)
    (hB : ∀ θ : ℝ, |∑ l ∈ Finset.range m, 2 * c l * Real.cos (((l : ℝ) + 1) * θ)| ≤ B) :
    ‖∑ l ∈ Finset.range m, (c l : ℂ) • (w ^ (l + 1) + (star w) ^ (l + 1))‖ ≤ B := by
  haveI hn : IsStarNormal w := ⟨by
    rw [Commute, SemiconjBy, (Unitary.mem_iff.mp hw).1, (Unitary.mem_iff.mp hw).2]⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have e1 : ∑ l ∈ Finset.range m, (c l : ℂ) • (w ^ (l + 1) + (star w) ^ (l + 1)) =
      cfc (fun z : ℂ => ∑ l ∈ Finset.range m, (c l : ℂ) • (z ^ (l + 1) + (star z) ^ (l + 1))) w := by
    have h := cfc_sum (R := ℂ) (a := w) (fun l => fun z : ℂ => (c l : ℂ) • (z ^ (l + 1) + (star z) ^ (l + 1)))
      (Finset.range m) (fun l _ => by fun_prop)
    have h2 : (∑ l ∈ Finset.range m, fun z : ℂ => (c l : ℂ) • (z ^ (l + 1) + (star z) ^ (l + 1))) =
        fun z : ℂ => ∑ l ∈ Finset.range m, (c l : ℂ) • (z ^ (l + 1) + (star z) ^ (l + 1)) := by
      funext z; simp
    rw [h2] at h
    rw [h]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [cfc_smul (R := ℂ) (c l : ℂ) (fun z : ℂ => z ^ (l + 1) + (star z) ^ (l + 1)) w (by fun_prop),
      cfc_add (R := ℂ) (a := w) (fun z : ℂ => z ^ (l + 1)) (fun z : ℂ => (star z) ^ (l + 1)) (by fun_prop)
        (by fun_prop), cfc_pow (R := ℂ) (fun z : ℂ => z) (l + 1) w (by fun_prop),
      cfc_pow (R := ℂ) (fun z : ℂ => star z) (l + 1) w (by fun_prop), cfc_star (fun z : ℂ => z) w,
      cfc_id' ℂ w]
  rw [e1]
  refine norm_cfc_le hB0 fun z hz => ?_
  have hz1 : ‖z‖ = 1 := by
    have := spectrum.subset_circle_of_unitary hw hz
    simpa using this
  have hz2 : z = Complex.exp (z.arg * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hz1] at this; simpa using this.symm
  have e2 : ∑ l ∈ Finset.range m, (c l : ℂ) • (z ^ (l + 1) + (star z) ^ (l + 1)) =
      ((∑ l ∈ Finset.range m, 2 * c l * Real.cos (((l : ℝ) + 1) * z.arg) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h3 : z ^ (l + 1) = Complex.exp ((((l : ℝ) + 1) * z.arg : ℝ) * Complex.I) := by
      conv_lhs => rw [hz2]
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have h4 : z ^ (l + 1) + (star z) ^ (l + 1) = ((2 * (z ^ (l + 1)).re : ℝ) : ℂ) := by
      rw [← star_pow]; exact Complex.add_conj _
    rw [h4, h3, Complex.exp_ofReal_mul_I_re, smul_eq_mul]
    push_cast; ring
  rw [e2, Complex.norm_real]
  exact hB _

end Trig

/-- Words that start with a letter of `D` orthogonal to `1` and `d`. -/
private def VV (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (d : E →L[ℂ] E) : Submodule ℂ E :=
  (Submodule.span ℂ {ξ | ∃ x ∈ Y true, ⟪x Ω, Ω⟫_ℂ = 0 ∧ ⟪(d * x) Ω, Ω⟫_ℂ = 0 ∧
    ∃ u ∈ US Y Ω true, ξ = x u}).topologicalClosure

/-- The complement: `u` and `d u`, where `u` does not start with a letter of `D`. -/
private def ZZ (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (d : E →L[ℂ] E) : Submodule ℂ E :=
  (Submodule.span ℂ {ξ | ∃ u ∈ US Y Ω true, ξ = u ∨ ξ = d u}).topologicalClosure

private lemma Z_orth_V {d : E →L[ℂ] E} (hdD : d ∈ Y true) (hds : star d = d)
    (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) {z v : E} (hz : z ∈ ZZ Y Ω d)
    (hv : v ∈ VV Y Ω d) : ⟪z, v⟫_ℂ = 0 := by
  have h1 : VV Y Ω d ≤ (ZZ Y Ω d)ᗮ := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_orthogonal _)
    rintro _ ⟨x, hx, hx0, hx1, u', hu', rfl⟩
    rw [ZZ, Submodule.orthogonal_closure]
    refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
    induction hu using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨u, hu, rfl | rfl⟩ := hy
      · exact U_orth_V hfree hu (mul_U hx hx0 hu')
      · rw [adjL, hds, ← mul_apply_eq_comp]
        exact U_orth_V hfree hu (mul_U (mul_mem hdD hx) hx1 hu')
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  exact (Submodule.mem_orthogonal _ _).mp (h1 hv) z hz

private lemma Vperp_le_Z {L : StarSubalgebra ℂ (E →L[ℂ] E)} {d : E →L[ℂ] E} (hΩ : ‖Ω‖ = 1)
    (hcyc : Dense {ξ : E | ∃ x ∈ L, ξ = x Ω})
    (hL : Set.centralizer (Set.centralizer ((Y true : Set (E →L[ℂ] E)) ∪ Y false)) = L)
    (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0)
    (hdD : d ∈ Y true) (hds : star d = d) (hd2 : d * d = 1) (hd0 : ⟪d Ω, Ω⟫_ℂ = 0) :
    (VV Y Ω d)ᗮ ≤ ZZ Y Ω d := by
  intro z hz
  have hZc : IsClosed (ZZ Y Ω d : Set E) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace (ZZ Y Ω d) := hZc.completeSpace_coe
  set v := (ZZ Y Ω d).starProjection z with hv
  have hvZ : v ∈ ZZ Y Ω d := Submodule.starProjection_apply_mem _ _
  have hZ : ∀ w ∈ ZZ Y Ω d, ⟪z - v, w⟫_ℂ = 0 := fun w hw =>
    Submodule.starProjection_inner_eq_zero z _ hw
  have hV : ∀ w ∈ VV Y Ω d, ⟪z - v, w⟫_ℂ = 0 := fun w hw => by
    rw [inner_sub_left, inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hz _ hw),
      Z_orth_V hdD hds hfree hvZ hw, sub_zero]
  have hUZ : ∀ u ∈ US Y Ω true, u ∈ ZZ Y Ω d := fun u hu =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, hu, Or.inl rfl⟩)
  have hdUZ : ∀ u ∈ US Y Ω true, d u ∈ ZZ Y Ω d := fun u hu =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, hu, Or.inr rfl⟩)
  have h1 : ∀ w ∈ (Submodule.span ℂ {ξ | ∃ l, Good Y Ω l ∧ ξ = wv Ω l}).topologicalClosure,
      w ∈ (Submodule.span ℂ {z - v})ᗮ := by
    refine fun w hw => Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_orthogonal _) hw
    rintro _ ⟨l, hl, rfl⟩
    refine Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ?_
    by_cases h : ∀ a ∈ l.head?, a.1 ≠ true
    · exact hZ _ (hUZ _ (wv_mem_U hl h))
    · cases l with
      | nil => simp at h
      | cons a m =>
        obtain ⟨b, x⟩ := a
        have hb : b = true := by simpa using h
        subst hb
        have hgm : Good Y Ω m := ⟨(List.isChain_cons.mp hl.1).2, fun b hb => hl.2 b (by simp [hb])⟩
        have hu := wv_mem_U (c := true) hgm (fun b hb => ((List.isChain_cons.mp hl.1).1 b hb).symm)
        have hx := hl.2 (true, x) (by simp)
        simp only at hx
        set u := wv Ω m with hudef
        set t := (starRingEnd ℂ ⟪(d * x) Ω, Ω⟫_ℂ) with ht
        have hin : (x - t • d) u ∈ VV Y Ω d := by
          refine Submodule.le_topologicalClosure _ (Submodule.subset_span
            ⟨x - t • d, sub_mem hx.1 ((Y true).smul_mem hdD t), ?_, ?_, u, hu, rfl⟩)
          · rw [ContinuousLinearMap.sub_apply, inner_sub_left, ContinuousLinearMap.smul_apply,
              inner_smul_left, hx.2, hd0]; simp
          · rw [mul_sub, mul_smul_comm, hd2, ContinuousLinearMap.sub_apply, inner_sub_left,
              ContinuousLinearMap.smul_apply, inner_smul_left, one_apply_eq_self, insq, hΩ, ht]
            simp
        have e : wv Ω ((true, x) :: m) = (x - t • d) u + t • d u := by simp [wv, hudef]
        rw [e, inner_add_right, inner_smul_right, hV _ hin, hZ _ (hdUZ u hu)]; simp
  rw [words_dense hΩ hcyc hL] at h1
  have h2 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (h1 (z - v) trivial)
  have h3 : z = v := sub_eq_zero.mp (inner_self_eq_zero.mp h2)
  rw [h3]; exact hvZ

private lemma sum_norm_sq (g : ℕ → E) (q : ℝ) (hg : ∀ i j, ⟪g i, g j⟫_ℂ = if i = j then ((q : ℝ) : ℂ) else 0)
    (m : ℕ) (c : ℕ → ℝ) :
    ⟪∑ l ∈ Finset.range m, (c l : ℂ) • g l, ∑ l ∈ Finset.range m, (c l : ℂ) • g l⟫_ℂ =
      (((∑ l ∈ Finset.range m, c l ^ 2) * q : ℝ) : ℂ) := by
  rw [sum_inner, Finset.sum_mul, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_left, inner_smul_right, hg, if_pos rfl, Complex.conj_ofReal]; push_cast; ring
  · intro j _ hj
    rw [inner_smul_left, inner_smul_right, hg, if_neg (Ne.symm hj)]; simp
  · exact fun h => absurd hi h

private theorem compress {L D A : StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E} {N : ℕ} {e s d : E →L[ℂ] E}
    (hΩ : ‖Ω‖ = 1) (hcyc : Dense {ξ : E | ∃ x ∈ L, ξ = x Ω})
    (hL : Set.centralizer (Set.centralizer ((D : Set (E →L[ℂ] E)) ∪ A)) = L)
    (hfree : ∀ l : List (Bool × (E →L[ℂ] E)), l ≠ [] → l.IsChain (fun a b => a.1 ≠ b.1) →
      (∀ a ∈ l, (a.1 = true → a.2 ∈ D) ∧ (a.1 = false → a.2 ∈ A) ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0) →
      ⟪(l.map Prod.snd).prod Ω, Ω⟫_ℂ = 0)
    (hN : 2 ≤ N) (heD : e ∈ D) (hep : IsStarProjection e) (heτ : ⟪e Ω, Ω⟫_ℂ = 1 / (N : ℂ))
    (hsA : s ∈ A) (hss : star s = s) (hs2 : s * s = 1) (hs0 : ⟪s Ω, Ω⟫_ℂ = 0)
    (hdD : d ∈ D) (hds : star d = d) (hd2 : d * d = 1) (hd0 : ⟪d Ω, Ω⟫_ℂ = 0) (hde : d * e = e)
    (m : ℕ) (c : ℕ → ℝ) (B : ℝ)
    (hB : ∀ θ : ℝ, |∑ l ∈ Finset.range m, 2 * c l * Real.cos (((l : ℝ) + 1) * θ)| ≤ B) :
    ‖∑ l ∈ Finset.range m, ((2 * c l : ℝ) : ℂ) • (e * (d * s) ^ (l + 1) * e)‖ ≤
      2 * Real.sqrt (2 / N) * Real.sqrt (∑ l ∈ Finset.range m, 2 * c l ^ 2) + 2 / N * B := by
  set Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E) := fun c => if c then D else A with hY
  have hfree' : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0 := by
    intro l hl hg
    refine hfree l hl hg.1 fun a ha => ?_
    have h1 := hg.2 a ha
    refine ⟨fun h => ?_, fun h => ?_, h1.2⟩
    · have := h1.1; rw [h] at this; exact this
    · have := h1.1; rw [h] at this; exact this
  have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hes : star e = e := hep.isSelfAdjoint.star_eq
  have hee : e * e = e := hep.isIdempotentElem.eq
  have hed : e * d = e := by
    have := congrArg star hde
    rwa [star_mul, hes, hds] at this
  set w : E →L[ℂ] E := d * s with hw
  have hws : star w = s * d := by rw [hw, star_mul, hss, hds]
  have hwu1 : star w * w = 1 := by
    rw [hws, hw, mul_assoc, ← mul_assoc d d s, hd2, one_mul, hs2]
  have hwu2 : w * star w = 1 := by
    rw [hws, hw, mul_assoc, ← mul_assoc s s d, hs2, one_mul, hd2]
  have hwu : w ∈ unitary (E →L[ℂ] E) := Unitary.mem_iff.mpr ⟨hwu1, hwu2⟩
  set T : E →L[ℂ] E := ∑ l ∈ Finset.range m, (c l : ℂ) • (w ^ (l + 1) + (star w) ^ (l + 1)) with hT
  have hTB : ‖T‖ ≤ B := trig_norm hwu m c B hB
  have hTs : star T = T := by
    rw [hT, star_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [star_smul, star_add, star_pow, star_pow, star_star, add_comm]
    congr 1
    exact Complex.conj_ofReal _
  -- corner form
  have hflip : ∀ n : ℕ, e * (star w) ^ n * e = e * w ^ n * e := by
    intro n
    have h1 : ∀ n : ℕ, d * w ^ n * d = (star w) ^ n := by
      intro n
      induction n with
      | zero => simp [hd2]
      | succ n ih =>
        rw [pow_succ, pow_succ, ← ih, hws, hw]
        have : d * (d * s) ^ n * d * (s * d) = d * ((d * s) ^ n * (d * s)) * d := by
          simp only [mul_assoc]
        rw [this]
    rw [← h1 n]
    calc e * (d * w ^ n * d) * e = (e * d) * w ^ n * (d * e) := by simp only [mul_assoc]
      _ = _ := by rw [hed, hde]
  have hcorner : ∑ l ∈ Finset.range m, ((2 * c l : ℝ) : ℂ) • (e * w ^ (l + 1) * e) = e * T * e := by
    rw [hT, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hflip, ← two_smul ℂ, smul_smul]
    congr 1; push_cast; ring
  rw [hcorner]
  -- the two subspaces
  have hdY : d ∈ Y true := hdD
  have heY : e ∈ Y true := heD
  have hsY : s ∈ Y false := hsA
  have hVcl : IsClosed (VV Y Ω d : Set E) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace (VV Y Ω d) := hVcl.completeSpace_coe
  have hperp := Vperp_le_Z (Y := Y) hΩ hcyc hL hfree' hdY hds hd2 hd0
  have hV1 : ∀ v ∈ VV Y Ω d, v ∈ VS Y Ω true := fun v hv => by
    have := clspan_map (W := VS Y Ω true) (Submodule.isClosed_topologicalClosure _) (1 : E →L[ℂ] E)
      (by rintro _ ⟨x, hx, hx0, -, u, hu, rfl⟩; exact mul_U hx hx0 hu) hv
    simpa using this
  have hV2 : ∀ v ∈ VV Y Ω d, d v ∈ VS Y Ω true := fun v hv =>
    clspan_map (W := VS Y Ω true) (Submodule.isClosed_topologicalClosure _) d
      (by rintro _ ⟨x, hx, -, hx1, u, hu, rfl⟩
          rw [← mul_apply_eq_comp]; exact mul_U (mul_mem hdY hx) hx1 hu) hv
  have hVU : VS Y Ω false ≤ US Y Ω true := V_le_U (by decide)
  have hVU' : VS Y Ω true ≤ US Y Ω false := V_le_U (by decide)
  have hsV : ∀ ζ ∈ VS Y Ω true, s ζ ∈ US Y Ω true := fun ζ hζ =>
    hVU (mul_U (Y := Y) (c := false) hsY hs0 (hVU' hζ))
  have hpowV : ∀ n : ℕ, ∀ v ∈ VS Y Ω true, (w ^ n) v ∈ VS Y Ω true := by
    intro n
    induction n with
    | zero => intro v hv; simpa using hv
    | succ n ih =>
      intro v hv
      rw [pow_succ', mul_apply_eq_comp, hw, mul_apply_eq_comp]
      exact mul_U hdY hd0 (hsV _ (ih v hv))
  have horth : ∀ n : ℕ, ∀ v ∈ VV Y Ω d, ∀ v' ∈ VV Y Ω d, ⟪(w ^ (n + 1)) v, v'⟫_ℂ = 0 := by
    intro n v hv v' hv'
    rw [pow_succ', mul_apply_eq_comp, hw, mul_apply_eq_comp, adjL d, hds]
    exact U_orth_V hfree' (hsV _ (hpowV n v (hV1 v hv))) (hV2 v' hv')
  have horth' : ∀ n : ℕ, ∀ v ∈ VV Y Ω d, ∀ v' ∈ VV Y Ω d, ⟪((star w) ^ (n + 1)) v, v'⟫_ℂ = 0 := by
    intro n v hv v' hv'
    rw [adjL, star_pow, star_star]
    exact inner_eq_zero_symm.mp (horth n v' hv' v hv)
  have hTV : ∀ v ∈ VV Y Ω d, ∀ v' ∈ VV Y Ω d, ⟪T v, v'⟫_ℂ = 0 := by
    intro v hv v' hv'
    rw [hT, ContinuousLinearMap.sum_apply, sum_inner]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [ContinuousLinearMap.smul_apply, inner_smul_left, ContinuousLinearMap.add_apply,
      inner_add_left, horth l v hv v' hv', horth' l v hv v' hv']; simp
  have hiso : ∀ n : ℕ, ∀ ξ η, ⟪(w ^ n) ξ, (w ^ n) η⟫_ℂ = ⟪ξ, η⟫_ℂ := by
    intro n ξ η
    have : star (w ^ n) * w ^ n = 1 := (Unitary.mem_iff.mp (pow_mem hwu n)).1
    rw [adjR, ← mul_apply_eq_comp, this, one_apply_eq_self]
  have hiso' : ∀ n : ℕ, ∀ ξ η, ⟪((star w) ^ n) ξ, ((star w) ^ n) η⟫_ℂ = ⟪ξ, η⟫_ℂ := by
    intro n ξ η
    have : star ((star w) ^ n) * (star w) ^ n = 1 :=
      (Unitary.mem_iff.mp (pow_mem (Unitary.star_mem hwu) n)).1
    rw [adjR, ← mul_apply_eq_comp, this, one_apply_eq_self]
  have hgram : ∀ v ∈ VV Y Ω d, ∀ i j : ℕ, ⟪(w ^ (i + 1)) v, (w ^ (j + 1)) v⟫_ℂ =
      if i = j then ((‖v‖ ^ 2 : ℝ) : ℂ) else 0 := by
    intro v hv i j
    rcases lt_trichotomy i j with h | h | h
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [if_neg (by omega), show i + p + 1 + 1 = (i + 1) + (p + 1) by ring, pow_add w (i + 1),
        mul_apply_eq_comp, hiso]
      exact inner_eq_zero_symm.mp (horth p v hv v hv)
    · subst h; rw [if_pos rfl, hiso, insq]
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [if_neg (by omega), show j + p + 1 + 1 = (j + 1) + (p + 1) by ring, pow_add w (j + 1),
        mul_apply_eq_comp, hiso]
      exact horth p v hv v hv
  have hgram' : ∀ v ∈ VV Y Ω d, ∀ i j : ℕ, ⟪((star w) ^ (i + 1)) v, ((star w) ^ (j + 1)) v⟫_ℂ =
      if i = j then ((‖v‖ ^ 2 : ℝ) : ℂ) else 0 := by
    intro v hv i j
    rcases lt_trichotomy i j with h | h | h
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [if_neg (by omega), show i + p + 1 + 1 = (i + 1) + (p + 1) by ring,
        pow_add (star w) (i + 1), mul_apply_eq_comp, hiso']
      exact inner_eq_zero_symm.mp (horth' p v hv v hv)
    · subst h; rw [if_pos rfl, hiso', insq]
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [if_neg (by omega), show j + p + 1 + 1 = (j + 1) + (p + 1) by ring,
        pow_add (star w) (j + 1), mul_apply_eq_comp, hiso']
      exact horth' p v hv v hv
  set S := Real.sqrt (∑ l ∈ Finset.range m, 2 * c l ^ 2) with hS
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hSS : S ^ 2 = ∑ l ∈ Finset.range m, 2 * c l ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)
  have hTn : ∀ v ∈ VV Y Ω d, ‖T v‖ = S * ‖v‖ := by
    intro v hv
    set g := ∑ l ∈ Finset.range m, (c l : ℂ) • (w ^ (l + 1)) v with hg
    set g' := ∑ l ∈ Finset.range m, (c l : ℂ) • ((star w) ^ (l + 1)) v with hg'
    have e1 : T v = g + g' := by
      rw [hT, ContinuousLinearMap.sum_apply, hg, hg', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_add]
    have e2 : ⟪g, g'⟫_ℂ = 0 := by
      rw [hg, hg', sum_inner]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [inner_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [inner_smul_left, inner_smul_right, adjR, star_pow, star_star, ← mul_apply_eq_comp,
        ← pow_add, show j + 1 + (i + 1) = (j + i + 1) + 1 by ring, horth _ v hv v hv]
      simp
    have h1 := sum_norm_sq _ _ (hgram v hv) m c
    have h2 := sum_norm_sq _ _ (hgram' v hv) m c
    have h3 : ⟪T v, T v⟫_ℂ = (((S * ‖v‖) ^ 2 : ℝ) : ℂ) := by
      rw [e1, inner_add_left, inner_add_right, inner_add_right, e2, inner_eq_zero_symm.mp e2,
        h1, h2, mul_pow, hSS, ← Finset.mul_sum]
      push_cast; ring
    rw [insq] at h3
    have h4 : ‖T v‖ ^ 2 = (S * ‖v‖) ^ 2 := by exact_mod_cast h3
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h4
  -- `e` on the complement
  set r := Real.sqrt (2 / N) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrr : r ^ 2 = 2 / N := Real.sq_sqrt (by positivity)
  set b : E →L[ℂ] E := e - (1 / (N : ℂ)) • (1 + d) with hb
  have hconj : (starRingEnd ℂ) (1 / (N : ℂ)) = 1 / (N : ℂ) := by simp
  have hbY : b ∈ Y true :=
    sub_mem heY ((Y true).smul_mem (add_mem (one_mem _) hdY) _)
  have hb0 : ⟪b Ω, Ω⟫_ℂ = 0 := by
    rw [hb, ContinuousLinearMap.sub_apply, inner_sub_left, ContinuousLinearMap.smul_apply,
      inner_smul_left, ContinuousLinearMap.add_apply, inner_add_left, one_apply_eq_self, insq, hΩ,
      hd0, heτ, hconj]
    simp
  have hdb : d * b = b := by
    rw [hb, mul_sub, mul_smul_comm, mul_add, hd2, mul_one, hde, add_comm d 1]
  have hbd : b * d = b := by
    rw [hb, sub_mul, smul_mul_assoc, add_mul, hd2, one_mul, hed, add_comm d 1]
  have hbZ : ∀ z ∈ ZZ Y Ω d, b z ∈ VV Y Ω d := by
    intro z hz
    refine clspan_map hVcl b ?_ hz
    have key : ∀ u ∈ US Y Ω true, b u ∈ VV Y Ω d := fun u hu =>
      Submodule.le_topologicalClosure _ (Submodule.subset_span
        ⟨b, hbY, hb0, by rw [hdb]; exact hb0, u, hu, rfl⟩)
    rintro _ ⟨u, hu, rfl | rfl⟩
    · exact key _ hu
    · rw [← mul_apply_eq_comp, hbd]; exact key u hu
  have hdn : ∀ z, ‖d z‖ = ‖z‖ := by
    intro z
    have h1 : ⟪d z, d z⟫_ℂ = ⟪z, z⟫_ℂ := by
      rw [adjR, hds, ← mul_apply_eq_comp, hd2, one_apply_eq_self]
    rw [insq, insq] at h1
    have h2 : ‖d z‖ ^ 2 = ‖z‖ ^ 2 := by exact_mod_cast h1
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2
  have heZ : ∀ z ∈ ZZ Y Ω d, ‖e z‖ ≤ r * ‖z‖ := by
    intro z hz
    have h1 : ⟪e z, e z⟫_ℂ = ⟪z, e z⟫_ℂ := by
      rw [adjL, hes, ← mul_apply_eq_comp, hee]
    have h2 : e z = b z + (1 / (N : ℂ)) • (z + d z) := by
      rw [hb]; simp
    have h3 : ⟪z, e z⟫_ℂ = 1 / (N : ℂ) * ⟪z, z + d z⟫_ℂ := by
      conv_lhs => rw [h2]
      rw [inner_add_right, Z_orth_V hdY hds hfree' hz (hbZ z hz), zero_add, inner_smul_right]
    have h4 : ‖e z‖ ^ 2 ≤ 1 / N * (‖z‖ * (‖z‖ + ‖z‖)) := by
      have h5 : ‖⟪e z, e z⟫_ℂ‖ = ‖e z‖ ^ 2 := by
        rw [insq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [← h5, h1, h3, norm_mul]
      have h6 : ‖(1 / (N : ℂ))‖ = 1 / N := by simp
      rw [h6]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact (norm_add_le _ _).trans (by rw [hdn])
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, hrr]
    refine h4.trans (le_of_eq ?_); ring
  have hen : ∀ ξ, ‖e ξ‖ ≤ ‖ξ‖ := by
    intro ξ
    have h1 : ⟪e ξ, e ξ⟫_ℂ = ⟪ξ, e ξ⟫_ℂ := by
      rw [adjL, hes, ← mul_apply_eq_comp, hee]
    have h2 := norm_inner_le_norm (𝕜 := ℂ) ξ (e ξ)
    rw [← h1, insq, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
    by_contra h
    push_neg at h
    nlinarith [norm_nonneg ξ]
  -- splitting of `e ξ`
  have hsplit : ∀ ξ, ∃ a0 a1 : E, e ξ = a0 + a1 ∧ a1 ∈ VV Y Ω d ∧ ‖a0‖ ≤ r * ‖ξ‖ ∧ ‖a1‖ ≤ ‖ξ‖ := by
    intro ξ
    set a1 := (VV Y Ω d).starProjection (e ξ) with ha1
    have hm1 : a1 ∈ VV Y Ω d := Submodule.starProjection_apply_mem _ _
    have hort : ∀ v ∈ VV Y Ω d, ⟪e ξ - a1, v⟫_ℂ = 0 := fun v hv =>
      Submodule.starProjection_inner_eq_zero _ _ hv
    have hm0 : e ξ - a1 ∈ ZZ Y Ω d := hperp ((Submodule.mem_orthogonal _ _).mpr fun v hv =>
      inner_eq_zero_symm.mp (hort v hv))
    refine ⟨e ξ - a1, a1, by abel, hm1, ?_, ?_⟩
    · set a0 := e ξ - a1 with ha0
      have h1 : ⟪a0, a0⟫_ℂ = ⟪e a0, ξ⟫_ℂ := by
        conv_lhs => rw [ha0]
        rw [← ha0, ha0, inner_sub_right, hort a1 hm1, sub_zero, ← ha0, adjL e, hes]
      have h2 := norm_inner_le_norm (𝕜 := ℂ) (e a0) ξ
      rw [← h1, insq, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
      have h3 := heZ a0 hm0
      by_contra h
      push_neg at h
      have h4 : 0 < ‖a0‖ := lt_of_le_of_lt (by positivity) h
      have h5 : ‖e a0‖ * ‖ξ‖ ≤ r * ‖a0‖ * ‖ξ‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      nlinarith
    · exact ((VV Y Ω d).norm_starProjection_apply_le _).trans (hen ξ)
  set K := 2 * r * S + 2 / N * B with hK
  have hK0 : 0 ≤ K := by positivity
  have hbil : ∀ ξ η, ‖⟪T (e ξ), e η⟫_ℂ‖ ≤ K * (‖ξ‖ * ‖η‖) := by
    intro ξ η
    obtain ⟨a0, a1, ha, ha1, han0, han1⟩ := hsplit ξ
    obtain ⟨b0, b1, hb', hb1, hbn0, hbn1⟩ := hsplit η
    have e1 : ⟪T (e ξ), e η⟫_ℂ = ⟪T a0, b0⟫_ℂ + ⟪a0, T b1⟫_ℂ + ⟪T a1, b0⟫_ℂ := by
      rw [ha, hb', map_add, inner_add_left, inner_add_right, inner_add_right, hTV a1 ha1 b1 hb1,
        adjR T a0 b1, hTs]
      ring
    have h1 : ‖⟪T a0, b0⟫_ℂ‖ ≤ (B * (r * ‖ξ‖)) * (r * ‖η‖) := by
      refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ hbn0 (norm_nonneg _) (by positivity))
      exact (T.le_opNorm _).trans (mul_le_mul hTB han0 (norm_nonneg _) hB0)
    have h2 : ‖⟪a0, T b1⟫_ℂ‖ ≤ (r * ‖ξ‖) * (S * ‖η‖) := by
      refine (norm_inner_le_norm _ _).trans (mul_le_mul han0 ?_ (norm_nonneg _) (by positivity))
      rw [hTn b1 hb1]; exact mul_le_mul_of_nonneg_left hbn1 hS0
    have h3 : ‖⟪T a1, b0⟫_ℂ‖ ≤ (S * ‖ξ‖) * (r * ‖η‖) := by
      refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ hbn0 (norm_nonneg _) (by positivity))
      rw [hTn a1 ha1]; exact mul_le_mul_of_nonneg_left han1 hS0
    rw [e1]
    refine (norm_add₃_le).trans ((add_le_add_three h1 h2 h3).trans (le_of_eq ?_))
    rw [hK, ← hrr]; ring
  refine ContinuousLinearMap.opNorm_le_bound _ hK0 fun ξ => ?_
  set x := (e * T * e) ξ with hx
  have h1 : ⟪x, x⟫_ℂ = ⟪T (e ξ), e x⟫_ℂ := by
    conv_lhs => rw [hx, mul_apply_eq_comp, mul_apply_eq_comp, adjL e, hes]
    rfl
  have h2 := hbil ξ x
  rw [← h1, insq, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
  by_contra h
  push_neg at h
  have h4 : 0 < ‖x‖ := lt_of_le_of_lt (by positivity) h
  nlinarith

end Kit

end

end FreeCompression

open scoped InnerProductSpace ComplexOrder BigOperators in
theorem FreeCompression.result : Compression.H2 := by
  unfold Compression.H2
  intro E _ _ _ L D A F Ω N e s d hΩ _ hcyc hL _ _ _ _ hfree hN heD hep heτ hsA hss hs2 hs0 hdD hds hd2 hd0 hde m c B hB
  exact FreeCompression.compress hΩ hcyc hL hfree hN heD hep heτ hsA hss hs2 hs0 hdD hds hd2 hd0 hde m c B hB

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4e3f2ae8e5cd6433495f0b70baf278e8c8eb6c04/proofs/mo-478297.R1.H2.R1.H4.R1.H4.R1.H1.R1.H4.R1.H3.lean
/-!
Entries of the corner words on the alternating words of a free pair, by reduced-word geometry only.
Follows formula (32) of the preprint `Kadison's similarity theorem through uniform derivation estimates`
(OpenAI, 23 September 2026), without the conditional expectations used there.
-/


namespace MatrixEntries

open scoped InnerProductSpace ComplexOrder BigOperators
open Complex ContinuousLinearMap

noncomputable section

section Kit

open ReducedWords (adjL adjR proj_commute insq Good wv)
open ReducedWords (US VS clspan_map wv_mem_U wv_mem_V good_nil)
open ReducedWords (vac_mem_U good_cons mul_U V_le_U center_zero center_mem)
open ReducedWords (wv_star words_orth U_orth_V words_dense Uperp_le_V slice)
open ReducedWords (slice_norm)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E}

/-- Bessel inequality for the vacuum slices of an orthonormal family of letters. -/
private lemma slice_bessel (hΩ : ‖Ω‖ = 1)
    (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) {c : Bool} {ι : Type} [Fintype ι]
    [DecidableEq ι] (x : ι → E →L[ℂ] E) (hx : ∀ i, x i ∈ Y c)
    (ho : ∀ i j, ⟪(x j * star (x i)) Ω, Ω⟫_ℂ = if i = j then 1 else 0) (y : E)
    (z : ι → E) (hz : ∀ i, z i ∈ US Y Ω c) (hzz : ∀ i, ⟪z i, x i y⟫_ℂ = ⟪z i, z i⟫_ℂ) :
    ∑ i, ‖z i‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  set w := ∑ i, (star (x i)) (z i) with hw
  have h1 : ⟪w, y⟫_ℂ = ((∑ i, ‖z i‖ ^ 2 : ℝ) : ℂ) := by
    rw [hw, sum_inner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [adjL, star_star, hzz, insq]
  have h2 : ⟪w, w⟫_ℂ = ((∑ i, ‖z i‖ ^ 2 : ℝ) : ℂ) := by
    rw [hw, sum_inner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [adjR, star_star, ← mul_apply_eq_comp, slice hΩ hfree (mul_mem (hx i) (star_mem (hx i)))
        (hz i) (hz i), ho, if_pos rfl, one_mul, insq]
    · intro j _ hj
      rw [adjR, star_star, ← mul_apply_eq_comp, slice hΩ hfree (mul_mem (hx j) (star_mem (hx i)))
        (hz i) (hz j), ho, if_neg (Ne.symm hj), zero_mul]
    · simp
  rw [insq] at h2
  have h3 : ‖w‖ ^ 2 = ∑ i, ‖z i‖ ^ 2 := by exact_mod_cast h2
  have h4 := norm_inner_le_norm (𝕜 := ℂ) w y
  have h5 : 0 ≤ ∑ i, ‖z i‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  rw [h1, Complex.norm_real, Real.norm_of_nonneg h5] at h4
  rw [← h3] at h4 ⊢
  by_cases hw0 : ‖w‖ = 0
  · rw [hw0]; nlinarith [sq_nonneg ‖y‖]
  · have : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
    have : ‖w‖ ≤ ‖y‖ := by nlinarith
    gcongr

private lemma norm_sum_orth (R : ℕ → E) (N : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hR : ∀ k, ‖R k‖ ^ 2 ≤ C ^ 2 / N) (hN : 0 < N)
    (ho : ∀ j k, j ≠ k → ⟪R j, R k⟫_ℂ = 0) : ‖∑ k ∈ Finset.range N, R k‖ ≤ C := by
  have h1 : ∀ n : ℕ, ‖∑ k ∈ Finset.range n, R k‖ ^ 2 ≤ n * (C ^ 2 / N) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h0 : ⟪∑ k ∈ Finset.range n, R k, R n⟫_ℂ = 0 := by
        rw [sum_inner]
        exact Finset.sum_eq_zero fun k hk => ho k n (by have := Finset.mem_range.mp hk; omega)
      have h2 := norm_add_sq (𝕜 := ℂ) (∑ k ∈ Finset.range n, R k) (R n)
      rw [h0] at h2
      simp only [map_zero, mul_zero, add_zero] at h2
      rw [h2]
      push_cast
      nlinarith [hR n]
  have h2 := h1 N
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [mul_div_cancel₀ _ hN'.ne'] at h2
  exact (sq_le_sq₀ (norm_nonneg _) hC).mp h2

private theorem entries {D A : StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E} {N : ℕ} {e s d : E →L[ℂ] E}
    (hΩ : ‖Ω‖ = 1)
    (hfree : ∀ l : List (Bool × (E →L[ℂ] E)), l ≠ [] → l.IsChain (fun a b => a.1 ≠ b.1) →
      (∀ a ∈ l, (a.1 = true → a.2 ∈ D) ∧ (a.1 = false → a.2 ∈ A) ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0) →
      ⟪(l.map Prod.snd).prod Ω, Ω⟫_ℂ = 0)
    (hN : 2 ≤ N) (heD : e ∈ D) (hep : IsStarProjection e) (heτ : ⟪e Ω, Ω⟫_ℂ = 1 / (N : ℂ))
    (hsA : s ∈ A) (hss : star s = s) (hs2 : s * s = 1) (hs0 : ⟪s Ω, Ω⟫_ℂ = 0)
    (hdD : d ∈ D) (hds : star d = d) (hd2 : d * d = 1) (hd0 : ⟪d Ω, Ω⟫_ℂ = 0) (hde : d * e = e) :
    (∀ a ∈ A, ‖(∑ k ∈ Finset.range N, e * (s * d) ^ k) (a Ω)‖ ≤ ‖a Ω‖) ∧
      ∀ (l j k : ℕ), ∀ a ∈ A, ∀ b ∈ A,
        ⟪(e * (d * s) ^ (l + 1) * e) ((e * (s * d) ^ k) (a Ω)), (e * (s * d) ^ j) (b Ω)⟫_ℂ =
          1 / (N : ℂ) ^ 2 * ((if j = k + (l + 1) ∨ k = j + (l + 1) then 1 else 0) * ⟪a Ω, b Ω⟫_ℂ +
            (if l = j + k then 1 else 0) * ⟪(s * a) Ω, b Ω⟫_ℂ) := by
  set Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E) := fun c => if c then D else A with hY
  have hfree' : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0 := by
    intro l hl hg
    refine hfree l hl hg.1 fun a ha => ?_
    have h1 := hg.2 a ha
    refine ⟨fun h => ?_, fun h => ?_, h1.2⟩
    · have := h1.1; rw [h] at this; exact this
    · have := h1.1; rw [h] at this; exact this
  have hVU : VS Y Ω false ≤ US Y Ω true := V_le_U (by decide)
  have hVU' : VS Y Ω true ≤ US Y Ω false := V_le_U (by decide)
  have hbase : ∀ v ∈ A, v Ω ∈ US Y Ω true := by
    intro v hv
    set c := (starRingEnd ℂ ⟪v Ω, Ω⟫_ℂ)
    have h2 : (v - c • (1 : E →L[ℂ] E)) Ω ∈ VS Y Ω false :=
      mul_U (center_mem (Y := Y) (c := false) hv c) (center_zero hΩ v) (vac_mem_U _)
    have h3 : v Ω = (v - c • (1 : E →L[ℂ] E)) Ω + c • Ω := by simp
    rw [h3]
    exact Submodule.add_mem _ (hVU h2) (Submodule.smul_mem _ _ (vac_mem_U _))
  have hdU : ∀ ζ ∈ US Y Ω true, d ζ ∈ VS Y Ω true := fun ζ hζ =>
    mul_U (Y := Y) (c := true) hdD hd0 hζ
  have hsV : ∀ ζ ∈ VS Y Ω true, s ζ ∈ US Y Ω true := fun ζ hζ =>
    hVU (mul_U (Y := Y) (c := false) hsA hs0 (hVU' hζ))
  set u : E →L[ℂ] E := s * d with hu
  have hpow : ∀ n, ∀ ζ ∈ US Y Ω true, (u ^ n) ζ ∈ US Y Ω true := by
    intro n
    induction n with
    | zero => intro ζ hζ; simpa using hζ
    | succ n ih =>
      intro ζ hζ
      rw [pow_succ', mul_apply_eq_comp]
      exact hsV _ (hdU _ (ih ζ hζ))
  have huinv : d * s * u = 1 := by
    rw [hu, mul_assoc, ← mul_assoc s s d, hs2, one_mul, hd2]
  have huiso : ∀ n, ∀ ξ η, ⟪(u ^ n) ξ, (u ^ n) η⟫_ℂ = ⟪ξ, η⟫_ℂ := by
    intro n
    induction n with
    | zero => intro ξ η; simp
    | succ n ih =>
      intro ξ η
      have hp : ∀ ζ, (u ^ (n + 1)) ζ = (u ^ n) (u ζ) := fun ζ => by rw [pow_succ]; rfl
      rw [hp, hp, ih, adjL, ← mul_apply_eq_comp]
      have : star u * u = 1 := by rw [hu, star_mul, hss, hds, ← hu, huinv]
      rw [this, one_apply_eq_self]
  -- words that start with `s d` or `s V` are orthogonal to the base
  have horth : ∀ ζ ∈ VS Y Ω true, ∀ b ∈ A, ⟪s ζ, b Ω⟫_ℂ = 0 := by
    intro ζ hζ b hb
    rw [adjL, hss]
    exact inner_eq_zero_symm.mp (U_orth_V hfree' (hbase (s * b) (mul_mem hsA hb)) hζ)
  have hoff : ∀ n, ∀ ζ ∈ VS Y Ω true, ∀ b ∈ A, ⟪(u ^ n) (s ζ), b Ω⟫_ℂ = 0 := by
    intro n ζ hζ b hb
    cases n with
    | zero => simpa using horth ζ hζ b hb
    | succ n =>
      rw [pow_succ', mul_apply_eq_comp]
      exact horth _ (hdU _ (hpow n _ (hsV _ hζ))) b hb
  have hoff' : ∀ n, ∀ a ∈ A, ∀ b ∈ A, ⟪(u ^ (n + 1)) (a Ω), b Ω⟫_ℂ = 0 := by
    intro n a ha b hb
    rw [pow_succ', mul_apply_eq_comp]
    exact horth _ (hdU _ (hpow n _ (hbase a ha))) b hb
  have hin : ∀ k j, ∀ a ∈ A, ∀ b ∈ A, ⟪(u ^ k) (a Ω), (u ^ j) (b Ω)⟫_ℂ =
      if k = j then ⟪a Ω, b Ω⟫_ℂ else 0 := by
    intro k j a ha b hb
    rcases lt_trichotomy k j with h | h | h
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [if_neg (by omega), add_assoc, pow_add, mul_apply_eq_comp, huiso]
      exact inner_eq_zero_symm.mp (hoff' p b hb a ha)
    · rw [if_pos h, h, huiso]
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [if_neg (by omega), add_assoc, pow_add, mul_apply_eq_comp, huiso]
      exact hoff' p a ha b hb
  have hes : star e = e := hep.isSelfAdjoint.star_eq
  have hee : e * e = e := hep.isIdempotentElem.eq
  have hee' : ∀ ξ, e (e ξ) = e ξ := fun ξ => by rw [← mul_apply_eq_comp, hee]
  have hed : e * d = e := by
    have := congrArg star hde
    rwa [star_mul, hes, hds] at this
  set τ : ℂ := 1 / (N : ℂ) with hτ
  have hsl : ∀ ζ ∈ US Y Ω true, ∀ ζ' ∈ US Y Ω true, ⟪e ζ, ζ'⟫_ℂ = τ * ⟪ζ, ζ'⟫_ℂ := by
    intro ζ hζ ζ' hζ'
    rw [slice (Y := Y) (c := true) hΩ hfree' heD hζ hζ', heτ]
  have hτr : (starRingEnd ℂ) τ = τ := by rw [hτ]; simp
  have hein : ∀ ζ ∈ US Y Ω true, ∀ ζ' ∈ US Y Ω true, ⟪e ζ, e ζ'⟫_ℂ = τ * ⟪ζ, ζ'⟫_ℂ := by
    intro ζ hζ ζ' hζ'
    rw [adjR, hes, hee', hsl ζ hζ ζ' hζ']
  constructor
  · intro a ha
    rw [ContinuousLinearMap.sum_apply]
    refine norm_sum_orth _ N _ (norm_nonneg _) (fun k => ?_) (by omega) fun j k hjk => ?_
    · have h1 := hein _ (hpow k _ (hbase a ha)) _ (hpow k _ (hbase a ha))
      rw [huiso, insq, insq] at h1
      have h2 : ((‖e ((u ^ k) (a Ω))‖ ^ 2 : ℝ) : ℂ) = ((‖a Ω‖ ^ 2 / N : ℝ) : ℂ) := by
        rw [h1, hτ]; push_cast; ring
      exact (Complex.ofReal_injective h2).le
    · change ⟪e ((u ^ j) (a Ω)), e ((u ^ k) (a Ω))⟫_ℂ = 0
      rw [hein _ (hpow j _ (hbase a ha)) _ (hpow k _ (hbase a ha)), hin j k a ha a ha, if_neg hjk,
        mul_zero]
  intro l j k a ha b hb
  set X := (u ^ k) (a Ω) with hX
  set Z := (u ^ j) (b Ω) with hZ
  have hXU : X ∈ US Y Ω true := hpow k _ (hbase a ha)
  have hZU : Z ∈ US Y Ω true := hpow j _ (hbase b hb)
  -- `(d s)^(l+1) = d (s d)^l s`
  have hw : ∀ n : ℕ, (d * s) ^ (n + 1) = d * (u ^ n * s) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', ih, pow_succ', hu]; simp only [mul_assoc]
  have hwu : ∀ n : ℕ, (d * s) ^ n * u ^ n = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc (d * s) u, huinv, one_mul, ih]
  set e₀ : E →L[ℂ] E := e - τ • (1 : E →L[ℂ] E) with he₀
  have he₀D : e₀ ∈ D := sub_mem heD (D.smul_mem (one_mem _) τ)
  have he₀0 : ⟪e₀ Ω, Ω⟫_ℂ = 0 := by
    have := center_zero hΩ e
    rwa [heτ, hτr] at this
  have he₀X : e₀ X ∈ VS Y Ω true := mul_U (Y := Y) (c := true) he₀D he₀0 hXU
  have hsplit : e X = e₀ X + τ • X := by simp [he₀]
  have hL : ⟪(e * (d * s) ^ (l + 1) * e) ((e * u ^ k) (a Ω)), (e * u ^ j) (b Ω)⟫_ℂ =
      ⟪e (((d * s) ^ (l + 1)) (e₀ X)), Z⟫_ℂ + τ * ⟪e (((d * s) ^ (l + 1)) X), Z⟫_ℂ := by
    have h1 : (e * (d * s) ^ (l + 1) * e) ((e * u ^ k) (a Ω)) = e (((d * s) ^ (l + 1)) (e X)) := by
      change e (((d * s) ^ (l + 1)) (e (e X))) = _
      rw [hee']
    have h2 : (e * u ^ j) (b Ω) = e Z := rfl
    rw [h1, h2, adjR e, hes, hee', hsplit, map_add, map_add, map_smul, map_smul, inner_add_left,
      inner_smul_left, hτr]
  have hedξ : ∀ ξ, e (d ξ) = e ξ := fun ξ => by rw [← mul_apply_eq_comp, hed]
  -- the part with the centered endpoint
  have hA : ⟪e (((d * s) ^ (l + 1)) (e₀ X)), Z⟫_ℂ =
      τ ^ 2 * ((if j = k + (l + 1) then 1 else 0) * ⟪a Ω, b Ω⟫_ℂ) := by
    have h1 : e (((d * s) ^ (l + 1)) (e₀ X)) = e ((u ^ l) (s (e₀ X))) := by
      rw [hw]; exact hedξ _
    rw [h1, hsl _ (hpow l _ (hsV _ he₀X)) _ hZU]
    rcases lt_or_ge l j with h | h
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h
      have h2 : Z = (u ^ l) (s (d ((u ^ p) (b Ω)))) := by
        rw [hZ, add_assoc, pow_add, pow_succ']; rfl
      have h3 : ⟪e₀ X, d ((u ^ p) (b Ω))⟫_ℂ = τ * ⟪X, (u ^ p) (b Ω)⟫_ℂ := by
        rw [adjR, hds, ← mul_apply_eq_comp,
          slice (Y := Y) (c := true) hΩ hfree' (mul_mem hdD he₀D) hXU (hpow p _ (hbase b hb))]
        congr 1
        have h4 : d * e₀ = e - τ • d := by rw [he₀, mul_sub, hde, mul_smul_comm, mul_one]
        rw [h4, ContinuousLinearMap.sub_apply, inner_sub_left, ContinuousLinearMap.smul_apply,
          inner_smul_left, hd0, heτ, mul_zero, sub_zero]
      rw [h2, huiso, adjR s, hss, ← mul_apply_eq_comp s s, hs2, one_apply_eq_self, h3, hX,
        hin k p a ha b hb]
      by_cases hkp : k = p
      · rw [if_pos hkp, if_pos (by omega)]; ring
      · rw [if_neg hkp, if_neg (by omega)]; ring
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [hZ, pow_add, mul_apply_eq_comp, huiso, hoff p _ he₀X b hb, if_neg (by omega)]
      ring
  have hB : ⟪e (((d * s) ^ (l + 1)) X), Z⟫_ℂ =
      τ * ((if k = j + (l + 1) then 1 else 0) * ⟪a Ω, b Ω⟫_ℂ +
        (if l = j + k then 1 else 0) * ⟪(s * a) Ω, b Ω⟫_ℂ) := by
    rcases lt_or_ge l k with h | h
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h
      have h2 : ((d * s) ^ (l + 1)) X = (u ^ p) (a Ω) := by
        rw [hX, show l + p + 1 = (l + 1) + p by ring, pow_add u (l + 1) p, mul_apply_eq_comp,
          ← mul_apply_eq_comp ((d * s) ^ (l + 1)), hwu, one_apply_eq_self]
      rw [h2, hsl _ (hpow p _ (hbase a ha)) _ hZU, hZ, hin p j a ha b hb,
        if_neg (by omega : ¬ l = j + (l + p + 1))]
      by_cases hpj : p = j
      · rw [if_pos hpj, if_pos (by omega)]; ring
      · rw [if_neg hpj, if_neg (by omega)]; ring
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h
      have h2 : ((d * s) ^ (k + p + 1)) X = d ((u ^ p) ((s * a) Ω)) := by
        rw [hX, show k + p + 1 = (p + 1) + k by ring, pow_add (d * s) (p + 1) k, mul_apply_eq_comp,
          ← mul_apply_eq_comp ((d * s) ^ k), hwu, one_apply_eq_self, hw]
        rfl
      have hsa : s * a ∈ A := mul_mem hsA ha
      rw [h2, hedξ, hsl _ (hpow p _ (hbase _ hsa)) _ hZU, hZ, hin p j _ hsa b hb,
        if_neg (by omega : ¬ k = j + (k + p + 1))]
      by_cases hpj : p = j
      · rw [if_pos hpj, if_pos (by omega)]; ring
      · rw [if_neg hpj, if_neg (by omega)]; ring
  rw [hL, hA, hB]
  have hN2 : 1 / (N : ℂ) ^ 2 = τ ^ 2 := by rw [hτ, div_pow, one_pow]
  rw [hN2]
  by_cases h1 : j = k + (l + 1)
  · rw [if_pos h1, if_neg (by omega : ¬ k = j + (l + 1)), if_pos (Or.inl h1)]; ring
  · by_cases h2 : k = j + (l + 1)
    · rw [if_neg h1, if_pos h2, if_pos (Or.inr h2)]; ring
    · rw [if_neg h1, if_neg h2, if_neg (not_or.mpr ⟨h1, h2⟩)]; ring

end Kit

end

end MatrixEntries

open scoped InnerProductSpace ComplexOrder BigOperators in
theorem MatrixEntries.result : Compression.H3 := by
  unfold Compression.H3
  intro E _ _ _ L D A F Ω N e s d hΩ _ _ _ _ _ _ _ hfree hN heD hep heτ hsA hss hs2 hs0 hdD hds hd2 hd0 hde
  exact MatrixEntries.entries hΩ hfree hN heD hep heτ hsA hss hs2 hs0 hdD hds hd2 hd0 hde

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4e3f2ae8e5cd6433495f0b70baf278e8c8eb6c04/proofs/mo-478297.R1.H2.R1.H4.R1.H4.R1.H1.R1.H4.R1.H4.lean
/-!
Fejer means of the centered indicator function of a short arc. The sup bound uses the monotone primitive
of the Fejer kernel, and the square sum bound is a telescoping estimate.
-/


namespace Fejer

open scoped InnerProductSpace ComplexOrder BigOperators
open Complex ContinuousLinearMap

noncomputable section

private lemma fejer_nonneg (m : ℕ) (t : ℝ) :
    (m : ℝ) + ∑ l ∈ Finset.range m, 2 * ((m : ℝ) - ((l : ℝ) + 1)) * Real.cos (((l : ℝ) + 1) * t) =
      (∑ j ∈ Finset.range m, Real.cos ((j : ℝ) * t)) ^ 2 +
        (∑ j ∈ Finset.range m, Real.sin ((j : ℝ) * t)) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : ∑ l ∈ Finset.range m, Real.cos (((l : ℝ) + 1) * t) =
        ∑ j ∈ Finset.range m, (Real.cos ((j : ℝ) * t) * Real.cos ((m : ℝ) * t) +
          Real.sin ((j : ℝ) * t) * Real.sin ((m : ℝ) * t)) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      have e1 : ((m - 1 - j : ℕ) : ℝ) = (m : ℝ) - 1 - j := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      rw [e1, show ((m : ℝ) - 1 - j + 1) * t = (m : ℝ) * t - (j : ℝ) * t by ring, Real.cos_sub]
      ring
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at h1
    have h2 := Real.sin_sq_add_cos_sq ((m : ℝ) * t)
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun j : ℕ => Real.cos ((j : ℝ) * t)),
      Finset.sum_range_succ (fun j : ℕ => Real.sin ((j : ℝ) * t))]
    have h3 : ∑ l ∈ Finset.range m,
        2 * (((m + 1 : ℕ) : ℝ) - ((l : ℝ) + 1)) * Real.cos (((l : ℝ) + 1) * t) =
        ∑ l ∈ Finset.range m, 2 * ((m : ℝ) - ((l : ℝ) + 1)) * Real.cos (((l : ℝ) + 1) * t) +
          2 * ∑ l ∈ Finset.range m, Real.cos (((l : ℝ) + 1) * t) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      push_cast; ring
    rw [h3, h1]
    push_cast
    linear_combination ih + (-1 : ℝ) * h2

private lemma fejer_sup (m : ℕ) (hm : 0 < m) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (θ : ℝ) :
    |∑ l ∈ Finset.range m, 2 * ((1 - ((l : ℝ) + 1) / m) *
      (Real.sin (((l : ℝ) + 1) * a) / (Real.pi * ((l : ℝ) + 1)))) *
        Real.cos (((l : ℝ) + 1) * θ)| ≤ 1 := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set S := ∑ l ∈ Finset.range m, 2 * ((1 - ((l : ℝ) + 1) / m) *
      (Real.sin (((l : ℝ) + 1) * a) / (Real.pi * ((l : ℝ) + 1)))) *
        Real.cos (((l : ℝ) + 1) * θ) with hS
  let Φ : ℝ → ℝ := fun t => t + ∑ l ∈ Finset.range m,
    2 * (1 - ((l : ℝ) + 1) / m) * (Real.sin (((l : ℝ) + 1) * t) / ((l : ℝ) + 1))
  have hder : ∀ t, HasDerivAt Φ (1 + ∑ l ∈ Finset.range m,
      2 * (1 - ((l : ℝ) + 1) / m) * Real.cos (((l : ℝ) + 1) * t)) t := by
    intro t
    refine (hasDerivAt_id t).add (HasDerivAt.fun_sum fun l _ => ?_)
    refine HasDerivAt.const_mul _ ?_
    have hl : ((l : ℝ) + 1) ≠ 0 := by positivity
    have h1 := (((hasDerivAt_id t).const_mul ((l : ℝ) + 1)).sin).div_const ((l : ℝ) + 1)
    convert h1 using 1
    simp only [id, mul_one]
    field_simp
    try rfl
  have hmono : Monotone Φ := by
    refine monotone_of_deriv_nonneg (fun t => (hder t).differentiableAt) fun t => ?_
    rw [(hder t).deriv]
    have h1 := fejer_nonneg m t
    have h2 : 1 + ∑ l ∈ Finset.range m,
        2 * (1 - ((l : ℝ) + 1) / m) * Real.cos (((l : ℝ) + 1) * t) =
        ((m : ℝ) + ∑ l ∈ Finset.range m,
          2 * ((m : ℝ) - ((l : ℝ) + 1)) * Real.cos (((l : ℝ) + 1) * t)) / m := by
      rw [add_div, div_self hmR.ne', Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      field_simp
    rw [h2, h1]; positivity
  have hper : ∀ t, Φ (t + 2 * Real.pi) = Φ t + 2 * Real.pi := by
    intro t
    have h1 : ∀ l : ℕ, Real.sin (((l : ℝ) + 1) * (t + 2 * Real.pi)) =
        Real.sin (((l : ℝ) + 1) * t) := by
      intro l
      have := Real.sin_add_nat_mul_two_pi (((l : ℝ) + 1) * t) (l + 1)
      rw [← this]; congr 1; push_cast; ring
    simp only [Φ, h1]; ring
  have hdiff : Φ (θ + a) - Φ (θ - a) = 2 * a + 2 * Real.pi * S := by
    have h1 : ∀ l : ℕ, Real.sin (((l : ℝ) + 1) * (θ + a)) - Real.sin (((l : ℝ) + 1) * (θ - a)) =
        2 * Real.sin (((l : ℝ) + 1) * a) * Real.cos (((l : ℝ) + 1) * θ) := by
      intro l
      rw [mul_add, mul_sub, Real.sin_add, Real.sin_sub]; ring
    have h2 : Φ (θ + a) - Φ (θ - a) = 2 * a + ∑ l ∈ Finset.range m,
        2 * (1 - ((l : ℝ) + 1) / m) * ((Real.sin (((l : ℝ) + 1) * (θ + a)) -
          Real.sin (((l : ℝ) + 1) * (θ - a))) / ((l : ℝ) + 1)) := by
      have : ∀ l : ℕ, 2 * (1 - ((l : ℝ) + 1) / m) * ((Real.sin (((l : ℝ) + 1) * (θ + a)) -
          Real.sin (((l : ℝ) + 1) * (θ - a))) / ((l : ℝ) + 1)) =
          2 * (1 - ((l : ℝ) + 1) / m) * (Real.sin (((l : ℝ) + 1) * (θ + a)) / ((l : ℝ) + 1)) -
          2 * (1 - ((l : ℝ) + 1) / m) * (Real.sin (((l : ℝ) + 1) * (θ - a)) / ((l : ℝ) + 1)) := by
        intro l; ring
      simp_rw [this]
      rw [Finset.sum_sub_distrib]
      simp only [Φ]; ring
    rw [h2, hS, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [h1]
    have hl : ((l : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  have hlow : 0 ≤ Φ (θ + a) - Φ (θ - a) := sub_nonneg.mpr (hmono (by linarith))
  have hup : Φ (θ + a) - Φ (θ - a) ≤ 2 * Real.pi := by
    have h1 := hmono (show θ + a ≤ (θ - a) + 2 * Real.pi by linarith)
    rw [hper] at h1; linarith
  rw [hdiff] at hlow hup
  rw [abs_le]
  constructor
  · by_contra hc
    push_neg at hc
    nlinarith
  · by_contra hc
    push_neg at hc
    nlinarith

private lemma l2_bound (N : ℕ) (hN : 2 ≤ N) (m : ℕ) (c : ℕ → ℝ)
    (hc : ∀ l, |c l| ≤ |Real.sin (((l : ℝ) + 1) / (2 * N)) / (Real.pi * ((l : ℝ) + 1))|) :
    ∑ l ∈ Finset.range m, 2 * c l ^ 2 ≤ 2 / (N : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hpi3 := Real.pi_gt_three
  have hterm : ∀ l : ℕ, 2 * c l ^ 2 ≤
      (2 / ((l : ℝ) + 2 * N) - 2 / (((l + 1 : ℕ) : ℝ) + 2 * N)) := by
    intro l
    have hl : (0 : ℝ) < (l : ℝ) + 1 := by positivity
    set x := (l : ℝ) + 1 with hx
    set b := (2 : ℝ) * N with hb
    have hb0 : 0 < b := by positivity
    have h1 : c l ^ 2 ≤ (Real.sin (x / b) / (Real.pi * x)) ^ 2 := sq_le_sq.mpr (hc l)
    have hs1 : Real.sin (x / b) ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq (x / b), sq_nonneg (Real.cos (x / b))]
    have hs2 : Real.sin (x / b) ^ 2 ≤ (x / b) ^ 2 := by
      have h5 := Real.abs_sin_le_abs (x := x / b)
      exact sq_le_sq.mpr h5
    have h2 : Real.sin (x / b) ^ 2 * (x + b) ^ 2 ≤ 4 * x ^ 2 := by
      rcases le_total x b with h | h
      · calc Real.sin (x / b) ^ 2 * (x + b) ^ 2 ≤ (x / b) ^ 2 * (2 * b) ^ 2 := by
              gcongr; linarith
          _ = 4 * x ^ 2 := by field_simp; ring
      · calc Real.sin (x / b) ^ 2 * (x + b) ^ 2 ≤ 1 * (2 * x) ^ 2 := by
              gcongr; linarith
          _ = 4 * x ^ 2 := by ring
    have h3 : (Real.sin (x / b) / (Real.pi * x)) ^ 2 ≤ 1 / (x + b) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_pow]
      have : 4 * x ^ 2 ≤ Real.pi ^ 2 * x ^ 2 := by gcongr; nlinarith
      linarith
    have h4 : 2 / ((l : ℝ) + b) - 2 / (((l + 1 : ℕ) : ℝ) + b) =
        2 / (((l : ℝ) + b) * (x + b)) := by
      rw [hx]; push_cast; field_simp; ring
    rw [h4]
    calc 2 * c l ^ 2 ≤ 2 * (1 / (x + b) ^ 2) := by linarith [h1.trans h3]
      _ = 2 / ((x + b) * (x + b)) := by ring
      _ ≤ 2 / (((l : ℝ) + b) * (x + b)) := by gcongr; linarith
  refine (Finset.sum_le_sum fun l _ => hterm l).trans ?_
  have := Finset.sum_range_sub' (fun l : ℕ => 2 / ((l : ℝ) + 2 * N)) m
  rw [this]
  have h6 : 0 ≤ 2 / ((m : ℝ) + 2 * N) := by positivity
  have h7 : 2 / (((0 : ℕ) : ℝ) + 2 * N) ≤ 2 / (N : ℝ) := by
    push_cast; rw [zero_add]; gcongr; linarith
  linarith

private theorem fejer_main : ∀ (N : ℕ), 2 ≤ N → ∀ (M : ℕ) (ε : ℝ), 0 < ε →
    ∃ (m : ℕ) (c : ℕ → ℝ), M ≤ m ∧
    (∀ θ : ℝ, |∑ l ∈ Finset.range m, 2 * c l * Real.cos (((l : ℝ) + 1) * θ)| ≤ 1) ∧
    ∑ l ∈ Finset.range m, 2 * c l ^ 2 ≤ 2 / (N : ℝ) ∧
    ∀ l < M, |c l - Real.sin (((l : ℝ) + 1) / (2 * N)) / (Real.pi * ((l : ℝ) + 1))| ≤ ε := by
  intro N hN M ε hε
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hpi3 := Real.pi_gt_three
  obtain ⟨n, hn⟩ := exists_nat_gt (M / ε)
  set m := M + n + 1 with hm
  have hmR : (0 : ℝ) < m := by rw [hm]; positivity
  have hmε : (M : ℝ) ≤ ε * m := by
    rw [div_lt_iff₀ hε] at hn
    have : (n : ℝ) ≤ m := by rw [hm]; push_cast; linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    nlinarith
  set g : ℕ → ℝ := fun l => Real.sin (((l : ℝ) + 1) / (2 * N)) / (Real.pi * ((l : ℝ) + 1)) with hg
  have hg1 : ∀ l, |g l| ≤ 1 := by
    intro l
    have hl : (1 : ℝ) ≤ (l : ℝ) + 1 := by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
    rw [hg]
    simp only
    rw [abs_div, div_le_one (by positivity)]
    refine (Real.abs_sin_le_one _).trans ?_
    rw [abs_of_pos (by positivity)]
    nlinarith
  refine ⟨m, fun l => if l < m then (1 - ((l : ℝ) + 1) / m) * g l else 0, by omega, ?_, ?_, ?_⟩
  · intro θ
    have h1 := fejer_sup m (by omega) (1 / (2 * N)) (by positivity)
      (by rw [div_le_one (by positivity)]; linarith) θ
    refine le_of_eq_of_le ?_ h1
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    simp only [if_pos (Finset.mem_range.mp hl), hg, mul_one_div]
  · refine l2_bound N hN m _ fun l => ?_
    split_ifs with hl
    · rw [abs_mul]
      have h2 : ((l : ℝ) + 1) / m ≤ 1 := by
        rw [div_le_one hmR]; exact_mod_cast hl
      have h3 : 0 ≤ ((l : ℝ) + 1) / m := by positivity
      refine mul_le_of_le_one_left (abs_nonneg _) ?_
      rw [abs_le]; constructor <;> linarith
    · rw [abs_zero]; exact abs_nonneg _
  · intro l hl
    change |(if l < m then (1 - ((l : ℝ) + 1) / m) * g l else 0) - g l| ≤ ε
    rw [if_pos (by omega)]
    have h1 : (1 - ((l : ℝ) + 1) / m) * g l - g l = -(((l : ℝ) + 1) / m * g l) := by ring
    rw [h1, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
    have h2 : ((l : ℝ) + 1) / m ≤ ε := by
      rw [div_le_iff₀ hmR]
      have : (l : ℝ) + 1 ≤ M := by exact_mod_cast hl
      linarith
    calc _ ≤ ((l : ℝ) + 1) / m * 1 := by gcongr; exact hg1 l
      _ ≤ ε := by linarith


end

end Fejer

open scoped InnerProductSpace ComplexOrder BigOperators in
theorem Fejer.result : Compression.H4 := by
  unfold Compression.H4
  exact Fejer.fejer_main

end FreeProductCorner

open FreeProductCorner in
theorem OMA.solution : OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1.H1 :=
  Corner.main Symmetrization.result Columns.result Propagation.result
    (Compression.main Symmetry.result FreeCompression.result MatrixEntries.result Fejer.result)
