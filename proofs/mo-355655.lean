import OMAStatements.S_mo_355655
import Mathlib

open OMA.S_mo_355655 in
theorem OMA.solution : type_of% @OMA.S_mo_355655.main := by
  intro K hK
  refine ⟨?_, ?_⟩
  · intro n
    induction n with
    | zero =>
      intro V _ hne
      refine ⟨(), fun i => ?_⟩
      obtain ⟨x, hx⟩ := hne i
      exact hx
    | succ n ih =>
      intro V hthin hne
      have hthin' : ∀ i, (∀ t : K, thin n (fun x => V i (t,x))) ∧
          (∀ x : Coeff K n, (∃ t : K, ¬V i (t,x)) →
            ∃ roots : Nat → K, ∀ t : K, V i (t,x) → ∃ j, t = roots j) := fun i => hthin i
      have key : ∀ i, ∃ x0 : Coeff K n, ∃ roots : Nat → K,
          ∀ t, V i (t,x0) → ∃ j, t = roots j := by
        intro i
        obtain ⟨y, h0⟩ := hne i
        obtain ⟨roots, hr⟩ := (hthin' i).2 y.2 ⟨y.1, h0⟩
        exact ⟨y.2, roots, hr⟩
      choose x0 roots hr using key
      obtain ⟨a, ha⟩ := hK roots
      obtain ⟨x, hx⟩ := ih (fun i y => V i (a,y)) (fun i => (hthin' i).1 a)
        (fun i => ⟨x0 i, fun h => by
          obtain ⟨j, hj⟩ := hr i a h
          exact ha i j hj⟩)
      exact ⟨(a,x), hx⟩
  · intro n S
    obtain ⟨a, ha⟩ := hK (fun _ _ => S.1)
    exact ⟨S.1, rfl, (a, S.2), fun h => ha 0 0 h⟩
