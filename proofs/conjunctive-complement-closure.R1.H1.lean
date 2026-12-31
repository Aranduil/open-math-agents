import OMAReductions.R_conjunctive_complement_closure_R1
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Fintype.Sum

-- Credit: @mikkolaaks0
-- Source: https://doi.org/10.1007/978-0-387-09680-3_15
-- Semantic criterion from @thatoneguy006, inductive semantics by @vmancier.
-- The proof works directly on finite derivations, including unit cycles.

open OMA.S_conjunctive_complement_closure

-- The grammar need not be normalized. It suffices to track every suffix
-- of every conjunct, and individual terminals and nonterminals.
private lemma limit {T N : Type} (R : List (N × List (List (T ⊕ N)))) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ A cs, (A,cs) ∈ R → ∀ β ∈ cs, β.length ≤ k := by
  induction R with
  | nil => exact ⟨1, le_rfl, by simp⟩
  | cons r R ih =>
    obtain ⟨k,hk,h⟩ := ih
    obtain ⟨B,ds⟩ := r
    have aux (l : List (List (T ⊕ N))) : ∃ t, ∀ b ∈ l, b.length ≤ t := by
      induction l with
      | nil => exact ⟨0, by simp⟩
      | cons b l ih =>
        obtain ⟨t,ht⟩ := ih
        refine ⟨b.length + t, ?_⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | m
        · omega
        · exact (ht c m).trans (by omega)
    obtain ⟨t,ht⟩ := aux ds
    refine ⟨k+t, by omega, ?_⟩
    intro A cs mem β b
    rcases List.mem_cons.mp mem with e | e
    · cases e
      exact (ht β b).trans (by omega)
    · exact (h A cs e β b).trans (by omega)

private lemma glue {T N : Type} {R : List (N × List (List (T ⊕ N)))}
    {s : T ⊕ N} {α : List (T ⊕ N)} {u v : List T}
    (hu : Gen R [s] u) (hv : Gen R α v) : Gen R (s :: α) (u ++ v) := by
  cases hu with
  | term a tail =>
    cases tail
    exact .term a hv
  | nonterm mem ne all tail =>
    cases tail
    simpa using Gen.nonterm mem ne all hv

theorem OMA.solution : OMA.R_conjunctive_complement_closure_R1.H1 := by
  intro T N _ _ G
  obtain ⟨k,hk,cap⟩ := limit G.2
  let Q := {α : List (T ⊕ N) // α.length ≤ k}
  let L := fun w : List T => {a : Q | Gen G.2 a.val w}
  refine ⟨Q, (List.finite_length_le (T ⊕ N) k).fintype, L,
    ⟨[Sum.inr G.1],hk⟩, fun _ => Iff.rfl, ?_⟩
  intro x y hx _ pairs
  have split (s : T ⊕ N) (α : List (T ⊕ N)) (hα : α.length ≤ k)
      (u v : List T) (e : x = u ++ v) (hu : u ≠ []) (hv : v ≠ [])
      (left : Gen G.2 [s] u) (right : Gen G.2 α v) : Gen G.2 (s :: α) y := by
    obtain ⟨u',v',rfl,_,_,l,r⟩ := pairs ⟨[s],hk⟩ ⟨α,hα⟩ ⟨u,v,e,hu,hv,left,right⟩
    exact glue l r
  -- With a nullable side there is no proper split to transfer.
  -- Reuse its empty derivation and induct on the other side instead.
  have transfer {α w} (der : Gen G.2 α w) : α.length ≤ k → x = w → Gen G.2 α y := by
    induction der with
    | nil =>
      intro _ eq
      simp [eq] at hx
    | @term a α w deriv _ =>
      intro h eq
      simp only [List.length_cons] at h
      have ne : w ≠ [] := by
        intro e
        simp [eq,e] at hx
      exact split (.inl a) α (by omega) [a] w eq (by simp) ne (.term a .nil) deriv
    | @nonterm A cs α u v mem ne all tail ih it =>
      intro h eq
      simp only [List.length_cons] at h
      by_cases empty : u = []
      · subst u
        rw [List.nil_append] at eq
        simpa using Gen.nonterm mem ne all (it (by omega) eq)
      by_cases rest : v = []
      · subst v
        rw [List.append_nil] at eq
        have left : ∀ β ∈ cs, Gen G.2 β y :=
          fun β b => ih β b (cap A cs mem β b) eq
        simpa using Gen.nonterm mem ne left tail
      have one : Gen G.2 [.inr A] u := by simpa using Gen.nonterm mem ne all Gen.nil
      exact split (.inr A) α (by omega) u v eq empty rest one tail
  intro a ha
  exact transfer ha a.property rfl
