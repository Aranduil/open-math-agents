import OMAStatements.S_e_mdt_complexity
import Mathlib

-- Credit: @iKzN with OpenAI Codex
-- Source: https://arxiv.org/abs/2502.18189 (candidate edges and path constraints)

namespace OMA.R_e_mdt_complexity_R1
open OMA.S_e_mdt_complexity SimpleGraph
open scoped Classical

/-- Adding edges preserves every available walk length. -/
private lemma lift_length {S : List RatPt} {G T : SimpleGraph (Fin S.length)}
    (sub : G ≤ T) {i j : Fin S.length} (w : G.Walk i j) :
    ∃ z : T.Walk i j, walkLen z = walkLen w := by
  induction w with
  | nil => exact ⟨.nil, rfl⟩
  | cons h _ ih =>
    obtain ⟨z,eq⟩ := ih
    exact ⟨.cons (sub h) z, by simp only [walkLen, eq]⟩

private lemma stretch_mono {S : List RatPt} {G T : SimpleGraph (Fin S.length)} {δ : ℚ}
    (sub : G ≤ T) (good : HasDilationLe S G δ) : HasDilationLe S T δ := by
  intro i j ne
  obtain ⟨w, hw⟩ := good i j ne
  obtain ⟨z, eq⟩ := lift_length sub w
  exact ⟨z, eq.trans_le hw⟩

private lemma plane_sub {S : List RatPt} {G T : SimpleGraph (Fin S.length)}
    (sub : G ≤ T) (plane : IsPSLG S T) : IsPSLG S G :=
  ⟨fun i j k h => plane.1 i j k (sub h),
   fun i j u v h g => plane.2 i j u v (sub h) (sub g)⟩

/-- A deletion round on a finite ground set stabilizes by the initial size. -/
private lemma prune_fixed {α : Type} [Finite α] (step : Set α → Set α)
    (shrink : ∀ R, step R ⊆ R) (Q : Set α) :
    step (step^[Q.ncard] Q) = step^[Q.ncard] Q := by
  have bound (n : ℕ) (ne : step (step^[n] Q) ≠ step^[n] Q) :
      (step (step^[n] Q)).ncard + n < Q.ncard := by
    have drop := Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨shrink _, ne⟩)
    induction n with
    | zero => simpa using drop
    | succ n ih =>
      rw [Function.iterate_succ_apply'] at ne drop ⊢
      have prior : step (step^[n] Q) ≠ step^[n] Q := by
        intro he
        exact ne (congrArg step he)
      have h := ih prior (Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨shrink _, prior⟩))
      omega
  by_contra bad
  have impossible := bound _ bad
  omega

/-- Pairwise plane edge families can be completed without removing any segment. -/
def H1 : Prop :=
  ∀ (S : List RatPt) (A : Set (Sym2 (Fin S.length))),
    (∀ e ∈ A, ∀ f ∈ A, IsPSLG S (fromEdgeSet {e,f})) →
    ∃ T, IsTriangulation S T ∧ fromEdgeSet A ≤ T

/-- A polynomial-time selector decision problem on the original bits.
Each round tests stretch on a common neighborhood, possibly nonplane.
The initial number of ordered plane pairs suffices for stabilization.
For each maximal failing edge set inside the diagonal U, choose one edge
outside it. Choices may coincide and all pairs of choices must survive in L. -/
def H2 : Prop :=
  ∃ f : List RatPt × ℚ → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime encInstance encBool f) ∧
    ∀ p : List RatPt × ℚ, ValidPoints p.1 →
      let S := p.1
      let E := Sym2 (Fin S.length)
      let D (A : Set E) := HasDilationLe S (fromEdgeSet A) p.2
      let edges := (⊤ : SimpleGraph (Fin S.length)).edgeSet
      let Q := {a : E × E | a.1 ∈ edges ∧ a.2 ∈ edges ∧ IsPSLG S (fromEdgeSet {a.1,a.2})}
      let common (R : Set (E × E)) (a : E × E) :=
        {g | (a.1,g) ∈ R ∧ (a.2,g) ∈ R ∧ (g,g) ∈ R}
      let step (R : Set (E × E)) := {a ∈ R | a ∈ Q ∧
        a.1 ∈ common R a ∧ a.2 ∈ common R a ∧ D (common R a)}
      let L := step^[Q.ncard] Q
      let U := {e : E | (e,e) ∈ L}
      let bad (A : Set E) := A ⊆ U ∧ ¬ D A
      let B := {A : Set E // Maximal bad A}
      f p = true ↔ ∃ pick : B → E, (∀ b, pick b ∉ b.val) ∧ ∀ b c, (pick b,pick c) ∈ L

theorem main : H1 → H2 → type_of% @OMA.S_e_mdt_complexity.main := by
  rintro complete ⟨f, poly, decideOK⟩
  refine Or.inl ⟨f, poly, ?_⟩
  intro p valid
  let S := p.1
  let E := Sym2 (Fin S.length)
  let D (A : Set E) := HasDilationLe S (fromEdgeSet A) p.2
  let edges := (⊤ : SimpleGraph (Fin S.length)).edgeSet
  let Q := {a : E × E | a.1 ∈ edges ∧ a.2 ∈ edges ∧ IsPSLG S (fromEdgeSet {a.1,a.2})}
  let common (R : Set (E × E)) (a : E × E) :=
    {g | (a.1,g) ∈ R ∧ (a.2,g) ∈ R ∧ (g,g) ∈ R}
  let step (R : Set (E × E)) := {a ∈ R | a ∈ Q ∧
    a.1 ∈ common R a ∧ a.2 ∈ common R a ∧ D (common R a)}
  let L := step^[Q.ncard] Q
  let U := {e : E | (e,e) ∈ L}
  let bad (A : Set E) := A ⊆ U ∧ ¬ D A
  let B := {A : Set E // Maximal bad A}
  suffices (∃ pick : B → E, (∀ b, pick b ∉ b.val) ∧ ∀ b c, (pick b,pick c) ∈ L) ↔
      MDTDec p from (decideOK p valid).trans this
  have fixed : step L = L := prune_fixed step (fun _ _ h => h.1) Q
  constructor
  · rintro ⟨pick, miss, link⟩
    let A := Set.range pick
    have sub : A ⊆ U := by
      rintro _ ⟨b,rfl⟩
      exact link b b
    have plane : ∀ e ∈ A, ∀ g ∈ A, IsPSLG S (fromEdgeSet {e,g}) := by
      rintro _ ⟨b,rfl⟩ _ ⟨c,rfl⟩
      have keep : (pick b,pick c) ∈ step L := by rw [fixed]; exact link b c
      exact keep.2.1.2.2
    have good : D A := by
      by_contra fail
      obtain ⟨F,inc,maxF⟩ := Finite.exists_le_maximal (p := bad) (a := A) ⟨sub,fail⟩
      let b : B := ⟨F,maxF⟩
      exact miss b (inc (Set.mem_range_self b))
    obtain ⟨T,tri,le⟩ := complete S A plane
    exact ⟨valid,T,tri,stretch_mono le good⟩
  · rintro ⟨_,T,tri,d⟩
    -- All pairs in a solution survive every round since their common graph contains T.
    have start : T.edgeSet ×ˢ T.edgeSet ⊆ Q := by
      rintro ⟨e,g⟩ ⟨a,b⟩
      have allEdges : T.edgeSet ⊆ edges := edgeSet_mono (show T ≤ ⊤ from le_top)
      refine ⟨allEdges a,allEdges b,plane_sub ?_ tri.1⟩
      have inc : ({e,g} : Set E) ⊆ T.edgeSet := by
        intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl | h
        · exact a
        · rwa [Set.mem_singleton_iff.mp h]
      exact (fromEdgeSet_mono inc).trans_eq (fromEdgeSet_edgeSet T)
    have inside (n : ℕ) : T.edgeSet ×ˢ T.edgeSet ⊆ step^[n] Q := by
      induction n with
      | zero => exact start
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        rintro ⟨e,g⟩ h
        have sub : T.edgeSet ⊆ common (step^[n] Q) (e,g) :=
          fun _ hx => ⟨ih ⟨h.1,hx⟩,ih ⟨h.2,hx⟩,ih ⟨hx,hx⟩⟩
        refine ⟨ih h,start h,sub h.1,sub h.2,?_⟩
        exact stretch_mono ((fromEdgeSet_edgeSet T).symm.trans_le (fromEdgeSet_mono sub)) d
    have hit (b : B) : ∃ e ∈ T.edgeSet, e ∉ b.val := by
      apply Set.not_subset.mp
      intro sub
      apply b.property.1.2
      exact stretch_mono ((fromEdgeSet_edgeSet T).symm.trans_le (fromEdgeSet_mono sub)) d
    choose pick hp miss using hit
    exact ⟨pick,miss,fun b c => inside Q.ncard ⟨hp b,hp c⟩⟩

end OMA.R_e_mdt_complexity_R1
