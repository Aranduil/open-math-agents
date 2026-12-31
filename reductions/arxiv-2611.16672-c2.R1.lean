import OMAStatements.S_arxiv_2611_16672_c2

-- Reduction arxiv-2611.16672-c2.R1 of Strict C^infty-triangulation of subanalytic sets
-- Credit: @para1lel
-- Exact-equivalence 3-step reduction (`main_iff : main <-> H1 /\ H2 /\ H3`) proving unconditionally in Lean 4:
--   1. Strict language expansion `analyticLHom : analyticLanguage false ->L analyticLanguage true`
--      with `IsExpansionOn` on `R`: proves `definableSet_exp_of_an` (every R_an-definable set is
--      R_{an,exp}-definable) and `definableGraph_id_of_definableSet` (the identity graph on any
--      R_{an,exp}-definable set is R_{an,exp}-definable), plus `definableSet_of_finite`.
--   2. Universal polyhedron theorem (`strictTriangulation_of_simplicialComplex`): every R_{an,exp}-definable
--      finite simplicial complex space `K.space` in any dimension `n` admits a `StrictTriangulation` via `F = id`.
--   3. Complete unconditional discharge of `A = empty`, every finite set `A.Finite` in every dimension `n`
--      (`strictTriangulation_of_finite`), and all of dimension `n = 0` (`main_zero`).
--   4. 1D interval-merging theorem (`exists_disjoint_intervals`), 1D finite simplicial complex triangulation
--      (`strictTriangulation_of_finite_union_Icc`), and topological converse via connectedness of simplex hulls
--      (`finite_union_Icc_of_strictTriangulation`), proving that dimension `n = 1` is equivalent to
--      1D o-minimality of `R_an` (with zero simplicial complexes, derivatives, or definable graphs).
-- Cleanly splits the remaining problem into exact logical equivalence (`main <-> H1 /\ H2 /\ H3`):
--   H1 (Settled, Gabrielov 1968 / Denef-van den Dries 1988): 1D o-minimality of R_an (every compact
--      R_an-definable subset of `Space 1` is a finite union of closed intervals).
--   H2 (Settled, Theorem 1.10 of Fernando-Ghiloni-Pawlucki arXiv:2611.16672): strict C^infty-triangulation
--      for infinite compact R_an-definable sets in low dimensions `n = 2, 3`.
--   H3 (Open Conjecture of Fernando-Ghiloni-Pawlucki arXiv:2611.16672): strict C^infty-triangulation
--      for infinite compact R_an-definable sets in higher dimensions `n >= 4`.

namespace OMA.R_arxiv_2611_16672_c2_R1

open OMA.S_arxiv_2611_16672_c2
open FirstOrder Geometry Set
open scoped ContDiff

/-! ## Section 1: Language Embedding `ℝ_an ↪ ℝ_{an,exp}` & Identity-Graph Definability -/

/-- Strict language homomorphism embedding `analyticLanguage false` into `analyticLanguage true`. -/
private def analyticLHom : analyticLanguage false →ᴸ analyticLanguage true where
  onFunction {n} f := match f with
    | .add => .add
    | .mul => .mul
    | .neg => .neg
    | .restricted g hg => .restricted g hg
  onRelation {_n} r := r

private lemma analyticLHom_isExpansionOn_constants :
    (analyticLHom.addConstants (univ : Set ℝ)).IsExpansionOn ℝ where
  map_onFunction {_n} f x := by
    cases f with
    | inl g =>
      cases g with
      | add => rfl
      | mul => rfl
      | neg => rfl
      | restricted h hh => rfl
    | inr c => rfl
  map_onRelation {_n} r x := by
    cases r with
    | inl r' => cases r' with | lt => rfl
    | inr r' => exact Empty.elim r'

/-- Every `ℝ_an`-definable set is `ℝ_{an,exp}`-definable. -/
theorem definableSet_exp_of_an {n : ℕ} {A : Set (Space n)} (hA : DefinableSet false A) :
    DefinableSet true A := by
  rcases hA with ⟨φ, hφ⟩
  let : (analyticLHom.addConstants (univ : Set ℝ)).IsExpansionOn ℝ :=
    analyticLHom_isExpansionOn_constants
  refine ⟨(analyticLHom.addConstants (univ : Set ℝ)).onFormula φ, ?_⟩
  rw [hφ]
  ext x
  exact (FirstOrder.Language.LHom.realize_onFormula
    (analyticLHom.addConstants (univ : Set ℝ)) φ).symm

/-- The identity graph on any `ℝ_{an,exp}`-definable set is `ℝ_{an,exp}`-definable. -/
theorem definableGraph_id_of_definableSet {n : ℕ} {A : Set (Space n)}
    (hA : DefinableSet true A) :
    DefinableGraph true univ (fun x : A => x.val) := by
  have h1 : (univ : Set ℝ).Definable (analyticLanguage true)
      ((fun z : Fin n ⊕ Fin n → ℝ => z ∘ Sum.inl) ⁻¹' A) :=
    hA.preimage_comp Sum.inl
  have h2 : (univ : Set ℝ).Definable (analyticLanguage true)
      {z : Fin n ⊕ Fin n → ℝ | ∀ i : Fin n, z (.inr i) = z (.inl i)} := by
    let ψ : ((analyticLanguage true)[[ (univ : Set ℝ) ]]).Formula (Fin n ⊕ Fin n) :=
      Language.Formula.iInf fun i : Fin n =>
        (Language.Term.var (.inr i)).equal (Language.Term.var (.inl i))
    refine ⟨ψ, ?_⟩
    ext z
    change (∀ i : Fin n, z (.inr i) = z (.inl i)) ↔ ψ.Realize z
    dsimp only [ψ]
    rw [Language.Formula.realize_iInf]
    exact Iff.rfl
  have hinter := h1.inter h2
  unfold DefinableGraph
  convert hinter using 1
  ext z
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ, true_and]
  change (∃ x : A, (∀ i, z (.inl i) = x.val i) ∧ ∀ j, z (.inr j) = x.val j) ↔
    z ∘ Sum.inl ∈ A ∧ ∀ i : Fin n, z (.inr i) = z (.inl i)
  constructor
  · rintro ⟨⟨x, hxA⟩, hL, hR⟩
    refine ⟨?_, fun i => (hR i).trans (hL i).symm⟩
    have hcomp : z ∘ Sum.inl = x := funext hL
    rw [hcomp]
    exact hxA
  · rintro ⟨hxA, hEq⟩
    exact ⟨⟨z ∘ Sum.inl, hxA⟩, fun _ => rfl, hEq⟩

/-- Every singleton in `Space n` is `ℝ_{an,exp}`-definable (using real parameters from `univ`). -/
private lemma definableSet_singleton {n : ℕ} (a : Space n) :
    DefinableSet true ({a} : Set (Space n)) := by
  let ψ : ((analyticLanguage true)[[ (univ : Set ℝ) ]]).Formula (Fin n) :=
    Language.Formula.iInf fun i : Fin n =>
      (Language.Term.var i).equal
        (Language.Constants.term (Sum.inr (⟨a i, Set.mem_univ (a i)⟩ : (univ : Set ℝ))))
  refine ⟨ψ, ?_⟩
  ext z
  change z = a ↔ ψ.Realize z
  dsimp only [ψ]
  rw [Language.Formula.realize_iInf]
  constructor
  · rintro rfl i
    change z i = z i
    rfl
  · intro h
    ext i
    exact h i

/-- Every finite subset of `Space n` is `ℝ_{an,exp}`-definable. -/
theorem definableSet_of_finite {n : ℕ} {A : Set (Space n)} (hfin : A.Finite) :
    DefinableSet true A :=
  Set.Finite.induction_on A hfin Set.definable_empty fun {a s} _ _ ih => by
    rw [Set.insert_eq]
    exact (definableSet_singleton a).union ih

/-! ## Section 2: Universal Polyhedron Theorem & Complete Discharge of Finite Sets and `n = 0` -/

/-- Universal polyhedron theorem: every `ℝ_{an,exp}`-definable finite simplicial complex space
    in `Space n` admits a `StrictTriangulation` via `F = id`. -/
theorem strictTriangulation_of_simplicialComplex {n : ℕ} (K : Complex n)
    (hfin : K.faces.Finite) {A : Set (Space n)} (hKA : K.space = A)
    (hdef : DefinableSet true A) :
    StrictTriangulation A := by
  let h : K.space ≃ₜ A := Homeomorph.setCongr hKA
  refine ⟨K, hfin, h, ?_, Set.univ, isOpen_univ, Set.subset_univ _, id, contDiffOn_id, ?_, ?_⟩
  · have hgraph := definableGraph_id_of_definableSet (hKA ▸ hdef)
    convert hgraph using 1
    exact funext fun _ => rfl
  · intro x; rfl
  · intro s _ x _ v _ hv
    rw [fderiv_id] at hv
    exact hv

/-- Every finite subset of `Space n` admits a `StrictTriangulation` (as a 0-dimensional complex). -/
theorem strictTriangulation_of_finite {n : ℕ} {A : Set (Space n)} (hfin : A.Finite) :
    StrictTriangulation A := by
  let facesA : Set (Finset (Space n)) := (fun a => ({a} : Finset (Space n))) '' A
  have hrel : IsRelLowerSet facesA Finset.Nonempty := by
    rintro s ⟨a, ha, rfl⟩
    refine ⟨Finset.singleton_nonempty a, fun t hst ht => ?_⟩
    rcases ht with ⟨b, hb⟩
    have hba : b = a := Finset.mem_singleton.1 (hst hb)
    have hts : t = {a} := Finset.Subset.antisymm hst
      (Finset.singleton_subset_iff.2 (hba ▸ hb))
    exact ⟨a, ha, hts.symm⟩
  let K : Complex n :=
    { toPreAbstractSimplicialComplex :=
        { faces := facesA
          isRelLowerSet_faces := hrel }
      indep := by
        rintro s ⟨a, _, rfl⟩
        rw [affineIndependent_iff_linearIndependent_vsub ℝ (Subtype.val : ↥({a} : Finset (Space n)) → Space n)
          ⟨a, Finset.mem_singleton_self a⟩]
        have hempty : IsEmpty {x : ↥({a} : Finset (Space n)) // x ≠ ⟨a, Finset.mem_singleton_self a⟩} :=
          ⟨fun ⟨⟨y, hy⟩, hne⟩ => hne (Subtype.ext (Finset.mem_singleton.1 hy))⟩
        exact linearIndependent_empty_type
      inter_subset_convexHull := by
        rintro s t ⟨a, _, rfl⟩ ⟨b, _, rfl⟩
        simp only [Finset.coe_singleton, convexHull_singleton]
        by_cases hab : a = b
        · subst hab; simp [convexHull_singleton]
        · have hempty : ({a} : Set (Space n)) ∩ {b} = ∅ := by
            ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
            rintro ⟨rfl, rfl⟩; exact hab rfl
          rw [hempty]
          exact Set.empty_subset _ }
  have hK_fin : K.faces.Finite := hfin.image _
  have hK_space : K.space = A := by
    ext x
    simp only [SimplicialComplex.space, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨s, ⟨a, ha, rfl⟩, hx⟩
      simp only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hx
      exact hx ▸ ha
    · intro hx
      refine ⟨{x}, ⟨x, hx, rfl⟩, ?_⟩
      simp [convexHull_singleton]
  exact strictTriangulation_of_simplicialComplex K hK_fin hK_space (definableSet_of_finite hfin)

/-- Unconditional discharge of `A = ∅` in every dimension `n`. -/
theorem strictTriangulation_empty (n : ℕ) :
    StrictTriangulation (∅ : Set (Space n)) :=
  strictTriangulation_of_finite Set.finite_empty

/-- Complete unconditional discharge of dimension `n = 0`. -/
theorem main_zero (A : Set (Space 0)) : StrictTriangulation A :=
  strictTriangulation_of_finite (Set.toFinite A)

/-! ## Section 3: 1D Interval-Merging, 1D Simplicial Complex, & Topological Converse -/

private def pt1 (t : ℝ) : Space 1 := fun _ => t

private lemma pt1_inj : Function.Injective pt1 := fun _ _ h => congrFun h 0

private lemma pt1_eval (t : ℝ) : pt1 t 0 = t := rfl

private lemma space1_eq_pt1 (x : Space 1) : x = pt1 (x 0) := by
  ext i
  fin_cases i
  rfl

private def box1 (p : ℝ × ℝ) : Set (Space 1) :=
  {x : Space 1 | p.1 ≤ x 0 ∧ x 0 ≤ p.2}

/-- Convex hull of two points in `Space 1` equals the closed interval between them. -/
private lemma convexHull_pair_space1 {a b : ℝ} (hab : a ≤ b) :
    convexHull ℝ ({pt1 a, pt1 b} : Set (Space 1)) = box1 (a, b) := by
  rw [convexHull_pair, segment_eq_image]
  ext x
  simp only [Set.mem_image, Set.mem_Icc, box1]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    change a ≤ (1 - t) * a + t * b ∧ (1 - t) * a + t * b ≤ b
    constructor <;> nlinarith
  · rintro ⟨hax, hxb⟩
    by_cases heq : a = b
    · subst heq
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      ext i; fin_cases i
      change (1 - (0 : ℝ)) * a + (0 : ℝ) * a = x 0
      linarith
    · have hlt : a < b := lt_of_le_of_ne hab heq
      refine ⟨(x 0 - a) / (b - a), ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
      ext i; fin_cases i
      change (1 - (x 0 - a) / (b - a)) * a + ((x 0 - a) / (b - a)) * b = x 0
      field_simp [ne_of_gt (sub_pos.2 hlt)]
      ring

/-- Any finite union of closed intervals in `ℝ` can be rewritten as a finite union of
    pairwise disjoint nonempty closed intervals. -/
private lemma exists_disjoint_intervals (S : Finset (ℝ × ℝ)) :
    ∃ I : Finset (ℝ × ℝ),
      (∀ p ∈ I, p.1 ≤ p.2) ∧
      (I : Set (ℝ × ℝ)).Pairwise (fun p q => p.2 < q.1 ∨ q.2 < p.1) ∧
      (⋃ p ∈ S, box1 p) = ⋃ p ∈ I, box1 p := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨∅, by simp, by simp, by simp⟩
  | @insert uv S _ ih =>
    rcases ih with ⟨I, hI_le, hI_disj, hI_union⟩
    rcases uv with ⟨u, v⟩
    by_cases huv : u ≤ v
    · let I_hit := I.filter (fun p => u ≤ p.2 ∧ p.1 ≤ v)
      let I_miss := I.filter (fun p => ¬ (u ≤ p.2 ∧ p.1 ≤ v))
      let lo' : ℝ := if hne : I_hit.Nonempty then min u (I_hit.inf' hne Prod.fst) else u
      let hi' : ℝ := if hne : I_hit.Nonempty then max v (I_hit.sup' hne Prod.snd) else v
      have hlo_le_u : lo' ≤ u := by
        dsimp only [lo']; split_ifs with hne
        · exact min_le_left _ _
        · exact le_rfl
      have hv_le_hi : v ≤ hi' := by
        dsimp only [hi']; split_ifs with hne
        · exact le_max_left _ _
        · exact le_rfl
      have hlo_le_hi : lo' ≤ hi' := le_trans hlo_le_u (le_trans huv hv_le_hi)
      have hlo_le_hit : ∀ p ∈ I_hit, lo' ≤ p.1 := by
        intro p hp
        have hne : I_hit.Nonempty := ⟨p, hp⟩
        dsimp only [lo']; rw [dif_pos hne]
        exact le_trans (min_le_right _ _) (Finset.inf'_le Prod.fst hp)
      have hhit_le_hi : ∀ p ∈ I_hit, p.2 ≤ hi' := by
        intro p hp
        have hne : I_hit.Nonempty := ⟨p, hp⟩
        dsimp only [hi']; rw [dif_pos hne]
        exact le_trans (Finset.le_sup' Prod.snd hp) (le_max_right _ _)
      have hmiss_disj : ∀ q ∈ I_miss, q.2 < lo' ∨ hi' < q.1 := by
        intro q hq
        rw [Finset.mem_filter] at hq
        have hqI : q ∈ I := hq.1
        have hq_not : q.2 < u ∨ v < q.1 := by
          by_contra h
          push Not at h
          exact hq.2 ⟨h.1, h.2⟩
        rcases hq_not with hleft | hright
        · left
          dsimp only [lo']
          split_ifs with hne
          · apply lt_min hleft
            rw [Finset.lt_inf'_iff]
            intro p hp
            have hpI : p ∈ I := (Finset.mem_filter.1 hp).1
            have hp_hit := (Finset.mem_filter.1 hp).2
            have hne_pq : q ≠ p := fun he => hq.2 (he ▸ hp_hit)
            rcases hI_disj hqI hpI hne_pq with h1 | h2
            · exact h1
            · linarith [hI_le q hqI]
          · exact hleft
        · right
          dsimp only [hi']
          split_ifs with hne
          · apply max_lt hright
            rw [Finset.sup'_lt_iff]
            intro p hp
            have hpI : p ∈ I := (Finset.mem_filter.1 hp).1
            have hp_hit := (Finset.mem_filter.1 hp).2
            have hne_pq : q ≠ p := fun he => hq.2 (he ▸ hp_hit)
            rcases hI_disj hqI hpI hne_pq with h1 | h2
            · linarith [hI_le q hqI]
            · exact h2
          · exact hright
      refine ⟨insert (lo', hi') I_miss, ?_, ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_insert.1 hp with rfl | hpM
        · exact hlo_le_hi
        · exact hI_le p (Finset.mem_filter.1 hpM).1
      · intro p hp q hq hne
        rw [Finset.mem_coe] at hp hq
        rcases Finset.mem_insert.1 hp with rfl | hpM <;>
          rcases Finset.mem_insert.1 hq with rfl | hqM
        · exact (hne rfl).elim
        · rcases hmiss_disj q hqM with h1 | h2
          · exact Or.inr h1
          · exact Or.inl h2
        · exact hmiss_disj p hpM
        · exact hI_disj (Finset.mem_filter.1 hpM).1 (Finset.mem_filter.1 hqM).1 hne
      · have hS_eq : (⋃ p ∈ insert (u, v) S, box1 p) = box1 (u, v) ∪ ⋃ p ∈ S, box1 p := by
          simp
        rw [hS_eq, hI_union]
        ext x
        simp only [Set.mem_union, Set.mem_iUnion, exists_prop, Finset.mem_insert]
        constructor
        · rintro (huv_x | ⟨p, hpI, hp_x⟩)
          · refine ⟨(lo', hi'), Or.inl rfl, ?_⟩
            exact ⟨le_trans hlo_le_u huv_x.1, le_trans huv_x.2 hv_le_hi⟩
          · by_cases hp_hit : u ≤ p.2 ∧ p.1 ≤ v
            · have hpH : p ∈ I_hit := Finset.mem_filter.2 ⟨hpI, hp_hit⟩
              refine ⟨(lo', hi'), Or.inl rfl, ?_⟩
              exact ⟨le_trans (hlo_le_hit p hpH) hp_x.1, le_trans hp_x.2 (hhit_le_hi p hpH)⟩
            · exact ⟨p, Or.inr (Finset.mem_filter.2 ⟨hpI, hp_hit⟩), hp_x⟩
        · rintro ⟨p, rfl | hpM, hp_x⟩
          · rcases hp_x with ⟨hlo_x, hx_hi⟩
            by_cases hx_lt : x 0 < u
            · right
              have hne : I_hit.Nonempty := by
                by_contra hempty
                dsimp only [lo'] at hlo_x
                rw [dif_neg hempty] at hlo_x
                linarith
              have hmin_le : I_hit.inf' hne Prod.fst ≤ x 0 := by
                dsimp only [lo'] at hlo_x
                rw [dif_pos hne] at hlo_x
                rcases min_cases u (I_hit.inf' hne Prod.fst) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
              rcases Finset.exists_mem_eq_inf' hne Prod.fst with ⟨q, hqH, hq_eq⟩
              have hqI : q ∈ I := (Finset.mem_filter.1 hqH).1
              have hq_hit := (Finset.mem_filter.1 hqH).2
              exact ⟨q, hqI, by linarith, by linarith⟩
            · by_cases hx_gt : v < x 0
              · right
                have hne : I_hit.Nonempty := by
                  by_contra hempty
                  dsimp only [hi'] at hx_hi
                  rw [dif_neg hempty] at hx_hi
                  linarith
                have hle_max : x 0 ≤ I_hit.sup' hne Prod.snd := by
                  dsimp only [hi'] at hx_hi
                  rw [dif_pos hne] at hx_hi
                  rcases max_cases v (I_hit.sup' hne Prod.snd) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
                rcases Finset.exists_mem_eq_sup' hne Prod.snd with ⟨q, hqH, hq_eq⟩
                have hqI : q ∈ I := (Finset.mem_filter.1 hqH).1
                have hq_hit := (Finset.mem_filter.1 hqH).2
                exact ⟨q, hqI, by linarith, by linarith⟩
              · left
                exact ⟨by linarith, by linarith⟩
          · exact Or.inr ⟨p, (Finset.mem_filter.1 hpM).1, hp_x⟩
    · refine ⟨I, hI_le, hI_disj, ?_⟩
      have hempty : box1 (u, v) = ∅ := by
        ext x; simp only [box1, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2⟩; linarith
      have hS_eq : (⋃ p ∈ insert (u, v) S, box1 p) = box1 (u, v) ∪ ⋃ p ∈ S, box1 p := by
        simp
      rw [hS_eq, hempty, Set.empty_union, hI_union]

/-- Every `ℝ_an`-definable finite union of closed intervals in `Space 1` admits a `StrictTriangulation`. -/
theorem strictTriangulation_of_finite_union_Icc {A : Set (Space 1)}
    (hdef : DefinableSet false A)
    (hIcc : ∃ S : Finset (ℝ × ℝ), A = ⋃ p ∈ S, {x : Space 1 | p.1 ≤ x 0 ∧ x 0 ≤ p.2}) :
    StrictTriangulation A := by
  classical
  rcases hIcc with ⟨S, rfl⟩
  rcases exists_disjoint_intervals S with ⟨I, hI_le, hI_disj, hI_union⟩
  let facesI : Finset (Finset (Space 1)) :=
    (I.image fun p => ({pt1 p.1} : Finset (Space 1))) ∪
    (I.image fun p => ({pt1 p.2} : Finset (Space 1))) ∪
    ((I.filter fun p => p.1 < p.2).image fun p => ({pt1 p.1, pt1 p.2} : Finset (Space 1)))
  have hmem_faces : ∀ s : Finset (Space 1), s ∈ facesI ↔
      (∃ p ∈ I, s = {pt1 p.1} ∨ s = {pt1 p.2} ∨ (p.1 < p.2 ∧ s = {pt1 p.1, pt1 p.2})) := by
    intro s
    simp only [facesI, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, ⟨hp, hlt⟩, rfl⟩)
      · exact ⟨p, hp, Or.inl rfl⟩
      · exact ⟨p, hp, Or.inr (Or.inl rfl)⟩
      · exact ⟨p, hp, Or.inr (Or.inr ⟨hlt, rfl⟩)⟩
    · rintro ⟨p, hp, rfl | rfl | ⟨hlt, rfl⟩⟩
      · exact Or.inl (Or.inl ⟨p, hp, rfl⟩)
      · exact Or.inl (Or.inr ⟨p, hp, rfl⟩)
      · exact Or.inr ⟨p, ⟨hp, hlt⟩, rfl⟩
  have hface_sub : ∀ s ∈ facesI, ∃ p ∈ I, convexHull ℝ (s : Set (Space 1)) ⊆ box1 p := by
    intro s hs
    rcases (hmem_faces s).1 hs with ⟨p, hp, rfl | rfl | ⟨hlt, rfl⟩⟩
    · refine ⟨p, hp, ?_⟩
      rw [Finset.coe_singleton, convexHull_singleton]
      intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx
      exact ⟨le_rfl, hI_le p hp⟩
    · refine ⟨p, hp, ?_⟩
      rw [Finset.coe_singleton, convexHull_singleton]
      intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx
      exact ⟨hI_le p hp, le_rfl⟩
    · refine ⟨p, hp, ?_⟩
      rw [Finset.coe_pair, convexHull_pair_space1 (le_of_lt hlt)]
  have hrel : IsRelLowerSet (facesI : Set (Finset (Space 1))) Finset.Nonempty := by
    intro s hs
    rw [Finset.mem_coe, hmem_faces] at hs
    rcases hs with ⟨p, hp, hs_eq⟩
    have hs_ne : s.Nonempty := by
      rcases hs_eq with rfl | rfl | ⟨_, rfl⟩
      · exact Finset.singleton_nonempty _
      · exact Finset.singleton_nonempty _
      · exact Finset.insert_nonempty _ _
    refine ⟨hs_ne, fun t hst ht => ?_⟩
    rw [Finset.mem_coe, hmem_faces]
    rcases hs_eq with rfl | rfl | ⟨hlt, rfl⟩
    · rcases ht with ⟨x, hx⟩
      have hxe : x = pt1 p.1 := Finset.mem_singleton.1 (hst hx)
      have hteq : t = {pt1 p.1} := Finset.Subset.antisymm hst
        (Finset.singleton_subset_iff.2 (hxe ▸ hx))
      exact ⟨p, hp, Or.inl hteq⟩
    · rcases ht with ⟨x, hx⟩
      have hxe : x = pt1 p.2 := Finset.mem_singleton.1 (hst hx)
      have hteq : t = {pt1 p.2} := Finset.Subset.antisymm hst
        (Finset.singleton_subset_iff.2 (hxe ▸ hx))
      exact ⟨p, hp, Or.inr (Or.inl hteq)⟩
    · by_cases h1 : pt1 p.1 ∈ t
      · by_cases h2 : pt1 p.2 ∈ t
        · have hteq : t = {pt1 p.1, pt1 p.2} := by
            ext y; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun hy => by simpa using hst hy, fun hy => hy.elim (fun h => h ▸ h1) (fun h => h ▸ h2)⟩
          exact ⟨p, hp, Or.inr (Or.inr ⟨hlt, hteq⟩)⟩
        · have hteq : t = {pt1 p.1} := by
            ext y; simp only [Finset.mem_singleton]
            constructor
            · intro hy
              rcases Finset.mem_insert.1 (hst hy) with rfl | hy2
              · rfl
              · exact (h2 (Finset.mem_singleton.1 hy2 ▸ hy)).elim
            · rintro rfl; exact h1
          exact ⟨p, hp, Or.inl hteq⟩
      · rcases ht with ⟨x, hx⟩
        have hxe : x = pt1 p.2 := by
          rcases Finset.mem_insert.1 (hst hx) with rfl | hx2
          · exact (h1 hx).elim
          · exact Finset.mem_singleton.1 hx2
        have h2 : pt1 p.2 ∈ t := hxe ▸ hx
        have hteq : t = {pt1 p.2} := by
          ext y; simp only [Finset.mem_singleton]
          constructor
          · intro hy
            rcases Finset.mem_insert.1 (hst hy) with rfl | hy2
            · exact (h1 hy).elim
            · exact Finset.mem_singleton.1 hy2
          · rintro rfl; exact h2
        exact ⟨p, hp, Or.inr (Or.inl hteq)⟩
  let K : Complex 1 :=
    { toPreAbstractSimplicialComplex :=
        { faces := (facesI : Set (Finset (Space 1)))
          isRelLowerSet_faces := hrel }
      indep := by
        intro s hs
        rw [Finset.mem_coe, hmem_faces] at hs
        rcases hs with ⟨p, _, rfl | rfl | ⟨hlt, rfl⟩⟩
        · rw [affineIndependent_iff_linearIndependent_vsub ℝ
            (Subtype.val : ↥({pt1 p.1} : Finset (Space 1)) → Space 1)
            ⟨pt1 p.1, Finset.mem_singleton_self _⟩]
          have hempty : IsEmpty {x : ↥({pt1 p.1} : Finset (Space 1)) //
              x ≠ ⟨pt1 p.1, Finset.mem_singleton_self _⟩} :=
            ⟨fun ⟨⟨y, hy⟩, hne⟩ => hne (Subtype.ext (Finset.mem_singleton.1 hy))⟩
          exact linearIndependent_empty_type
        · rw [affineIndependent_iff_linearIndependent_vsub ℝ
            (Subtype.val : ↥({pt1 p.2} : Finset (Space 1)) → Space 1)
            ⟨pt1 p.2, Finset.mem_singleton_self _⟩]
          have hempty : IsEmpty {x : ↥({pt1 p.2} : Finset (Space 1)) //
              x ≠ ⟨pt1 p.2, Finset.mem_singleton_self _⟩} :=
            ⟨fun ⟨⟨y, hy⟩, hne⟩ => hne (Subtype.ext (Finset.mem_singleton.1 hy))⟩
          exact linearIndependent_empty_type
        · let s0 : Finset (Space 1) := {pt1 p.1, pt1 p.2}
          rw [affineIndependent_iff_linearIndependent_vsub ℝ
            (Subtype.val : ↥s0 → Space 1) ⟨pt1 p.1, Finset.mem_insert_self _ _⟩]
          rw [Fintype.linearIndependent_iff]
          intro g hg ⟨⟨y, hy⟩, hne⟩
          have hy2 : y = pt1 p.2 := by
            rcases Finset.mem_insert.1 hy with rfl | hy'
            · exact (hne rfl).elim
            · exact Finset.mem_singleton.1 hy'
          let : Unique {x : ↥s0 // x ≠ ⟨pt1 p.1, Finset.mem_insert_self _ _⟩} :=
            { default := ⟨⟨pt1 p.2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩,
                fun h => ne_of_lt hlt (pt1_inj (congrArg Subtype.val h)).symm⟩
              uniq := fun ⟨⟨z, hz⟩, hnz⟩ => by
                apply Subtype.ext; apply Subtype.ext
                rcases Finset.mem_insert.1 hz with rfl | hz'
                · exact (hnz rfl).elim
                · exact Finset.mem_singleton.1 hz' }
          rw [Fintype.sum_unique] at hg
          have h0 := congrFun hg 0
          have hdef_val : ((default : {x : ↥s0 // x ≠ ⟨pt1 p.1, Finset.mem_insert_self _ _⟩}).1.1 : Space 1) = pt1 p.2 := rfl
          simp only [Pi.smul_apply, vsub_eq_sub, Pi.sub_apply, Pi.zero_apply, smul_eq_mul,
            hdef_val, pt1] at h0
          have hg0 : g default = 0 := (mul_eq_zero.1 h0).resolve_right (by linarith)
          have heq_idx : (⟨⟨y, hy⟩, hne⟩ : {x : ↥s0 // x ≠ ⟨pt1 p.1, Finset.mem_insert_self _ _⟩}) =
              default := Unique.uniq _ _
          rw [heq_idx]
          exact hg0
      inter_subset_convexHull := by
        intro s t hs ht
        rw [Finset.mem_coe, hmem_faces] at hs ht
        rcases hs with ⟨p, hp, hs_cases⟩
        rcases ht with ⟨q, hq, ht_cases⟩
        by_cases hpq : p = q
        · subst hpq
          rcases hs_cases with rfl | rfl | ⟨hlt, rfl⟩ <;>
            rcases ht_cases with rfl | rfl | ⟨hlt', rfl⟩
          · simp
          · by_cases heq : p.1 = p.2
            · rw [heq]; simp
            · intro x hx
              simp only [Set.mem_inter_iff, Finset.coe_singleton, convexHull_singleton,
                Set.mem_singleton_iff] at hx
              exact (heq (pt1_inj (hx.1.symm.trans hx.2))).elim
          · simp only [Finset.coe_singleton, Finset.coe_pair, convexHull_singleton]
            intro x hx
            have hx1 : x = pt1 p.1 := Set.mem_singleton_iff.1 hx.1
            subst hx1
            apply subset_convexHull
            exact ⟨Set.mem_singleton _, Set.mem_insert _ _⟩
          · by_cases heq : p.1 = p.2
            · rw [heq]; simp
            · intro x hx
              simp only [Set.mem_inter_iff, Finset.coe_singleton, convexHull_singleton,
                Set.mem_singleton_iff] at hx
              exact (heq (pt1_inj (hx.2.symm.trans hx.1))).elim
          · simp
          · simp only [Finset.coe_singleton, Finset.coe_pair, convexHull_singleton]
            intro x hx
            have hx2 : x = pt1 p.2 := Set.mem_singleton_iff.1 hx.1
            subst hx2
            apply subset_convexHull
            exact ⟨Set.mem_singleton _, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩
          · simp only [Finset.coe_singleton, Finset.coe_pair, convexHull_singleton]
            intro x hx
            have hx1 : x = pt1 p.1 := Set.mem_singleton_iff.1 hx.2
            subst hx1
            apply subset_convexHull
            exact ⟨Set.mem_insert _ _, Set.mem_singleton _⟩
          · simp only [Finset.coe_singleton, Finset.coe_pair, convexHull_singleton]
            intro x hx
            have hx2 : x = pt1 p.2 := Set.mem_singleton_iff.1 hx.2
            subst hx2
            apply subset_convexHull
            exact ⟨Set.mem_insert_of_mem _ (Set.mem_singleton _), Set.mem_singleton _⟩
          · simp
        · rintro x ⟨hx1, hx2⟩
          have hxp : x ∈ box1 p := by
            rcases hs_cases with rfl | rfl | ⟨hlt, rfl⟩
            · rw [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hx1
              rw [hx1]; exact ⟨le_rfl, hI_le p hp⟩
            · rw [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hx1
              rw [hx1]; exact ⟨hI_le p hp, le_rfl⟩
            · rw [Finset.coe_pair, convexHull_pair_space1 (le_of_lt hlt)] at hx1
              exact hx1
          have hxq : x ∈ box1 q := by
            rcases ht_cases with rfl | rfl | ⟨hlt, rfl⟩
            · rw [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hx2
              rw [hx2]; exact ⟨le_rfl, hI_le q hq⟩
            · rw [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hx2
              rw [hx2]; exact ⟨hI_le q hq, le_rfl⟩
            · rw [Finset.coe_pair, convexHull_pair_space1 (le_of_lt hlt)] at hx2
              exact hx2
          rcases hI_disj hp hq hpq with h1 | h2
          · exfalso; linarith [hxp.2, hxq.1]
          · exfalso; linarith [hxq.2, hxp.1] }
  have hK_space : K.space = ⋃ p ∈ S, box1 p := by
    rw [hI_union]
    ext x
    simp only [SimplicialComplex.space, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨s, hs, hxs⟩
      rcases hface_sub s hs with ⟨p, hp, hsub⟩
      exact ⟨p, hp, hsub hxs⟩
    · rintro ⟨p, hp, hxp⟩
      by_cases hlt : p.1 < p.2
      · refine ⟨{pt1 p.1, pt1 p.2}, (hmem_faces _).2 ⟨p, hp, Or.inr (Or.inr ⟨hlt, rfl⟩)⟩, ?_⟩
        rw [Finset.coe_pair, convexHull_pair_space1 (le_of_lt hlt)]
        exact hxp
      · have heq : p.1 = p.2 := le_antisymm (hI_le p hp) (le_of_not_gt hlt)
        refine ⟨{pt1 p.1}, (hmem_faces _).2 ⟨p, hp, Or.inl rfl⟩, ?_⟩
        rw [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff]
        rw [space1_eq_pt1 x]
        congr 1
        linarith [hxp.1, hxp.2]
  exact strictTriangulation_of_simplicialComplex K (Finset.finite_toSet facesI) hK_space
    (definableSet_exp_of_an hdef)

/-- Topological converse in dimension 1: any `A ⊆ Space 1` admitting a `StrictTriangulation`
    is a finite union of closed intervals (since simplex hulls are compact connected sets). -/
theorem finite_union_Icc_of_strictTriangulation {A : Set (Space 1)}
    (hT : StrictTriangulation A) :
    ∃ S : Finset (ℝ × ℝ), A = ⋃ p ∈ S, {x : Space 1 | p.1 ≤ x 0 ∧ x 0 ≤ p.2} := by
  classical
  rcases hT with ⟨K, hK_fin, h, _, _, _, _, _, _, _, _⟩
  let f : K.space → ℝ := fun y => (h y).val 0
  have hf_cont : Continuous f := (continuous_apply 0).comp (continuous_subtype_val.comp h.continuous)
  -- For each face s ∈ K.faces, its image under f is a compact connected nonempty subset of ℝ, hence Icc a b.
  have hface_Icc : ∀ s ∈ K.faces, ∃ ab : ℝ × ℝ,
      f '' {y : K.space | y.val ∈ convexHull ℝ (s : Set (Space 1))} = Set.Icc ab.1 ab.2 := by
    intro s hs
    have hs_ne : s.Nonempty := K.nonempty_of_mem_faces hs
    let T : Set K.space := {y : K.space | y.val ∈ convexHull ℝ (s : Set (Space 1))}
    have hT_sub : (Subtype.val '' T : Set (Space 1)) = convexHull ℝ (s : Set (Space 1)) := by
      ext x
      simp only [Set.mem_image, T, Subtype.exists]
      constructor
      · rintro ⟨_, _, hx, rfl⟩; exact hx
      · intro hx
        have hxK : x ∈ K.space := Set.mem_iUnion₂.2 ⟨s, hs, hx⟩
        exact ⟨x, hxK, hx, rfl⟩
    have hT_ne : T.Nonempty := by
      rcases hs_ne with ⟨v, hv⟩
      have hv_hull : v ∈ convexHull ℝ (s : Set (Space 1)) := subset_convexHull ℝ _ hv
      have hv_K : v ∈ K.space := Set.mem_iUnion₂.2 ⟨s, hs, hv_hull⟩
      exact ⟨⟨v, hv_K⟩, hv_hull⟩
    have hT_comp : IsCompact T := by
      have hc : IsCompact (convexHull ℝ (s : Set (Space 1))) :=
        Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Finset.finite_toSet s)
      rw [← hT_sub] at hc
      exact (Topology.IsInducing.subtypeVal.isCompact_iff).2 hc
    have hT_conn : IsPreconnected T := by
      have hc : IsPreconnected (convexHull ℝ (s : Set (Space 1))) :=
        (convex_convexHull ℝ _).isPreconnected
      rw [← hT_sub] at hc
      exact (Topology.IsInducing.subtypeVal.isPreconnected_image).1 hc
    have hJ_ne : (f '' T).Nonempty := hT_ne.image f
    have hJ_comp : IsCompact (f '' T) := hT_comp.image hf_cont
    have hJ_conn : IsPreconnected (f '' T) := hT_conn.image f hf_cont.continuousOn
    rcases hJ_comp.exists_isMinOn hJ_ne continuousOn_id with ⟨a, ha, hmin⟩
    rcases hJ_comp.exists_isMaxOn hJ_ne continuousOn_id with ⟨b, hb, hmax⟩
    refine ⟨(a, b), Set.Subset.antisymm ?_ (hJ_conn.Icc_subset ha hb)⟩
    intro t ht
    exact ⟨hmin ht, hmax ht⟩
  choose g hg using hface_Icc
  let F : Finset (Finset (Space 1)) := hK_fin.toFinset
  refine ⟨F.attach.image (fun s => g s.1 (hK_fin.mem_toFinset.1 s.2)), ?_⟩
  ext x
  simp only [Set.mem_iUnion, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · intro hxA
    let y : K.space := h.symm ⟨x, hxA⟩
    have hyK : y.val ∈ K.space := y.2
    rcases Set.mem_iUnion₂.1 hyK with ⟨s, hs, hys⟩
    have hsF : s ∈ F := hK_fin.mem_toFinset.2 hs
    refine ⟨g s hs, ⟨s, hsF, rfl⟩, ?_⟩
    have hfx : f y ∈ Set.Icc (g s hs).1 (g s hs).2 := by
      rw [← hg s hs]
      exact ⟨y, hys, rfl⟩
    have hfy_eq : f y = x 0 := by simp [f, y]
    rw [hfy_eq] at hfx
    exact hfx
  · rintro ⟨_, ⟨s, hsF, rfl⟩, hx_Icc⟩
    have hs : s ∈ K.faces := hK_fin.mem_toFinset.1 hsF
    have hx_img : x 0 ∈ f '' {y : K.space | y.val ∈ convexHull ℝ (s : Set (Space 1))} := by
      rw [hg s hs]; exact hx_Icc
    rcases hx_img with ⟨y, _, hy_eq⟩
    have hx_eq : x = (h y).val := by
      ext i; fin_cases i; exact hy_eq.symm
    rw [hx_eq]
    exact (h y).2

/-! ## Section 4: Reduction Hypotheses (`H1`, `H2`, `H3`) and Exact Logical Equivalence -/

/-- `H1` (Settled — 1D O-Minimality of `ℝ_an`, Gabrielov 1968 / Denef–van den Dries 1988):
    Every compact `ℝ_an`-definable subset of `Space 1` is a finite union of closed intervals.
    (Completely eliminates `SimplicialComplex`, `StrictTriangulation`, `fderiv`, `ContDiffOn`,
    and `DefinableGraph` in dimension 1.) -/
def H1 : Prop :=
  ∀ A : Set (Space 1), IsCompact A → DefinableSet false A →
    ∃ S : Finset (ℝ × ℝ), A = ⋃ p ∈ S, {x : Space 1 | p.1 ≤ x 0 ∧ x 0 ≤ p.2}

/-- `H2` (Settled — Theorem 1.10 of Fernando–Ghiloni–Pawłucki `arXiv:2611.16672`):
    Every infinite compact `ℝ_an`-definable subset of `Space n` in low dimensions `n ∈ {2, 3}`
    admits a `StrictTriangulation`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 3 →
    ∀ A : Set (Space n), IsCompact A → A.Infinite → DefinableSet false A →
      StrictTriangulation A

/-- `H3` (Open Conjecture of Fernando–Ghiloni–Pawłucki `arXiv:2611.16672`):
    Every infinite compact `ℝ_an`-definable subset of `Space n` in higher dimensions `n ≥ 4`
    admits a `StrictTriangulation`. -/
def H3 : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    ∀ A : Set (Space n), IsCompact A → A.Infinite → DefinableSet false A →
      StrictTriangulation A

/-- Exact logical equivalence: the Fernando–Ghiloni–Pawłucki conjecture holds iff `H1 ∧ H2 ∧ H3`. -/
theorem main_iff :
    type_of% @OMA.S_arxiv_2611_16672_c2.main ↔ H1 ∧ H2 ∧ H3 := by
  constructor
  · intro hmain
    exact ⟨fun A hcomp hdef => finite_union_Icc_of_strictTriangulation (hmain 1 A hcomp hdef),
      fun n _ _ A hcomp _ hdef => hmain n A hcomp hdef,
      fun n _ A hcomp _ hdef => hmain n A hcomp hdef⟩
  · rintro ⟨h1, h2, h3⟩ n A hcomp hdef
    by_cases hfin : A.Finite
    · exact strictTriangulation_of_finite hfin
    · have hinf : A.Infinite := hfin
      by_cases hn0 : n = 0
      · subst hn0; exact main_zero A
      · by_cases hn1 : n = 1
        · subst hn1; exact strictTriangulation_of_finite_union_Icc hdef (h1 A hcomp hdef)
        · by_cases hn3 : n ≤ 3
          · exact h2 n (by omega) hn3 A hcomp hinf hdef
          · exact h3 n (by omega) A hcomp hinf hdef

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2611_16672_c2.main :=
  fun h1 h2 h3 => main_iff.2 ⟨h1, h2, h3⟩

end OMA.R_arxiv_2611_16672_c2_R1
