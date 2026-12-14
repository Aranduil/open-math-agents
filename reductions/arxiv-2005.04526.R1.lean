import OMAStatements.S_arxiv_2005_04526

/-!
# From a bounded set game to one defining sentence

The game compares independence and inclusion after a sequence of set
choices on either side. The first input concerns only the logic. The
second asks for a uniform round bound for distinguishing frame matroids.
The proof compiles the finite list of tests into a binary decision tree.
-/

namespace OMA.R_arxiv_2005_04526_R1

open OMA.S_arxiv_2005_04526

/-- Finite tests for each fixed game length, independent of the sizes. -/
def H1 : Prop :=
  ∀ r : ℕ, ∃ tests : List (MSO 0), ∀ {n m : ℕ} (M : Matroid (Fin n)) (N : Matroid (Fin m)),
    (∀ p ∈ tests, Satisfies M Fin.elim0 p ↔ Satisfies N Fin.elim0 p) →
    (∃ R : ℕ → ∀ k, (Fin k → Set (Fin n)) → (Fin k → Set (Fin m)) → Prop,
      R r 0 Fin.elim0 Fin.elim0 ∧
      (∀ k x y, R 0 k x y →
        (∀ i, M.Indep (x i) ↔ N.Indep (y i)) ∧ (∀ i j, x i ⊆ x j ↔ y i ⊆ y j)) ∧
      ∀ t k x y, R (t + 1) k x y →
        (∀ A, ∃ B, R t (k + 1) (Fin.cons A x) (Fin.cons B y)) ∧
        (∀ B, ∃ A, R t (k + 1) (Fin.cons A x) (Fin.cons B y)))

/-- Bounded play suffices to transfer a framed extension. -/
def H2 : Prop :=
  ∃ r : ℕ, ∀ {n m : ℕ} (M : Matroid (Fin n)) (N : Matroid (Fin m)),
    M.E = Set.univ → N.E = Set.univ →
    (∃ R : ℕ → ∀ k, (Fin k → Set (Fin n)) → (Fin k → Set (Fin m)) → Prop,
      R r 0 Fin.elim0 Fin.elim0 ∧
      (∀ k x y, R 0 k x y →
        (∀ i, M.Indep (x i) ↔ N.Indep (y i)) ∧ (∀ i j, x i ⊆ x j ↔ y i ⊆ y j)) ∧
      ∀ t k x y, R (t + 1) k x y →
        (∀ A, ∃ B, R t (k + 1) (Fin.cons A x) (Fin.cons B y)) ∧
        (∀ B, ∃ A, R t (k + 1) (Fin.cons A x) (Fin.cons B y))) → IsFrame M → IsFrame N

lemma compileTests (tests : List (MSO 0)) (D : ∀ n, Matroid (Fin n) → Prop)
    (transfer : ∀ {n m} (M : Matroid (Fin n)) (N : Matroid (Fin m)),
      D n M → D m N → (∀ p ∈ tests, Satisfies M Fin.elim0 p ↔ Satisfies N Fin.elim0 p) → IsFrame M → IsFrame N) :
    ∃ p : MSO 0, ∀ n (M : Matroid (Fin n)), D n M → (Satisfies M Fin.elim0 p ↔ IsFrame M) := by
  classical
  induction tests generalizing D with
  | nil =>
    let top : MSO 0 := .existsSet (.subset 0 0)
    have ht : ∀ {n} (M : Matroid (Fin n)), Satisfies M Fin.elim0 top := by
      intro n M
      simp [top, Satisfies]
    by_cases h : ∃ (n : ℕ) (M : Matroid (Fin n)), D n M ∧ IsFrame M
    · obtain ⟨n, M, hM, fM⟩ := h
      exact ⟨top, fun _ N hN =>
        ⟨fun _ => transfer M N hM hN (by simp) fM, fun _ => ht N⟩⟩
    · refine ⟨.neg top, fun n M hM => ?_⟩
      change (¬ Satisfies M Fin.elim0 top) ↔ _
      exact ⟨fun hn => (hn (ht M)).elim, fun hf => (h ⟨n, M, hM, hf⟩).elim⟩
  | cons q qs ih =>
    obtain ⟨yes, hy⟩ := ih (fun n M => D n M ∧ Satisfies M Fin.elim0 q) (by
      intro n m M N hM hN agree
      apply transfer M N hM.1 hN.1
      simpa only [List.forall_mem_cons] using
        And.intro (iff_of_true hM.2 hN.2) agree)
    obtain ⟨no, hn⟩ := ih (fun n M => D n M ∧ ¬ Satisfies M Fin.elim0 q) (by
      intro n m M N hM hN agree
      apply transfer M N hM.1 hN.1
      simpa only [List.forall_mem_cons] using
        And.intro (iff_of_false hM.2 hN.2) agree)
    refine ⟨.conj (.neg (.conj q (.neg yes))) (.neg (.conj (.neg q) (.neg no))), ?_⟩
    intro n M hM
    simp only [Satisfies]
    by_cases h : Satisfies M Fin.elim0 q
    · simpa [h] using hy n M ⟨hM, h⟩
    · simpa [h] using hn n M ⟨hM, h⟩

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2005_04526.main := by
  rintro tests ⟨r, play⟩
  obtain ⟨ps, sound⟩ := tests r
  exact compileTests ps (fun _ M => M.E = Set.univ)
    (fun M N hM hN hp => play M N hM hN (sound M N hp))

end OMA.R_arxiv_2005_04526_R1
