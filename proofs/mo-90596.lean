import OMAStatements.S_mo_90596

namespace OMA.Mo90596

open OMA.S_mo_90596

variable {I : Type} [Fintype I] {Ω : Option I → Option I → ℤ} {a : Arr I}

/-- The entries with one, two, or three distinguished indices are filled by
the successive margin residuals. -/
private def completion (Ω : Option I → Option I → ℤ) (a : Arr I) : Arr (Option I)
  | some i, some j, some k => a i j k
  | none, some i, some j | some i, none, some j | some i, some j, none => u Ω a i j
  | some i, none, none | none, some i, none | none, none, some i => v Ω a i
  | none, none, none => w Ω a

private theorem completion_extends (hΩ : ∀ i j, Ω i j = Ω j i) (ha : Sym a)
    (habit : ∀ i j k, Bit (a i j k)) (hubit : ∀ i j, Bit (u Ω a i j))
    (hvbit : ∀ i, Bit (v Ω a i)) (hwbit : Bit (w Ω a)) :
    Extends Ω a (completion Ω a) := by
  have hu (i j : I) : u Ω a i j = u Ω a j i := by
    unfold u
    rw [hΩ (some i) (some j)]
    exact congrArg (Ω (some j) (some i) - ·) (Finset.sum_congr rfl fun k _ => ha.1 i j k)
  refine ⟨⟨?_, ?_, ?_⟩, fun _ _ _ => rfl⟩
  · constructor <;> intro i j k <;> cases i <;> cases j <;> cases k <;>
      first | rfl | apply hu | apply ha.1 | apply ha.2
  · intro i j k
    cases i <;> cases j <;> cases k <;>
      first | exact hwbit | apply hvbit | apply hubit | apply habit
  · intro i j
    cases i <;> cases j <;> rw [Fintype.sum_option]
    · exact sub_add_cancel _ _
    · rename_i j
      change v Ω a j + (∑ k, u Ω a j k) = Ω none (some j)
      rw [hΩ none (some j)]
      exact sub_add_cancel _ _
    · exact sub_add_cancel _ _
    · exact sub_add_cancel _ _

private theorem eq_completion {b : Arr (Option I)} (hb : Extends Ω a b) :
    b = completion Ω a := by
  have swapFirst (i : I) (j : Option I) :
      b none (some i) j = b (some i) none j := hb.1.1.1 _ _ _
  have swapLast (i : Option I) (j : I) :
      b i none (some j) = b i (some j) none := hb.1.1.2 _ _ _
  have hOne (i j : I) : b (some i) (some j) none = u Ω a i j := by
    have h := hb.1.2.2 (some i) (some j)
    rw [Fintype.sum_option] at h
    simp only [hb.2] at h
    exact eq_sub_of_add_eq h
  have hTwo (i : I) : b (some i) none none = v Ω a i := by
    have h := hb.1.2.2 (some i) none
    rw [Fintype.sum_option] at h
    simp only [swapLast, hOne] at h
    exact eq_sub_of_add_eq h
  have hThree : b none none none = w Ω a := by
    have h := hb.1.2.2 none none
    rw [Fintype.sum_option] at h
    simp only [swapLast, swapFirst, hTwo] at h
    exact eq_sub_of_add_eq h
  funext i j k
  cases i <;> cases j <;> cases k <;>
    simp only [completion, swapFirst, swapLast, hb.2, hOne, hTwo, hThree]

end OMA.Mo90596

open OMA.S_mo_90596 OMA.Mo90596 in
theorem OMA.solution : type_of% @OMA.S_mo_90596.main := by
  intro I _ Ω a
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨hΩ, ha, habit, hubit, hvbit, hwbit⟩
      exact ⟨completion Ω a, completion_extends hΩ ha habit hubit hvbit hwbit⟩
    · rintro ⟨b, hb⟩
      have h := eq_completion hb
      subst b
      refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · intro i j
        rw [← hb.1.2.2 i j, ← hb.1.2.2 j i]
        exact Finset.sum_congr rfl fun k _ => hb.1.1.1 i j k
      · intro i j k
        exact hb.1.1.1 (some i) (some j) (some k)
      · intro i j k
        exact hb.1.1.2 (some i) (some j) (some k)
      · intro i j k
        exact hb.1.2.1 (some i) (some j) (some k)
      · intro i j
        exact hb.1.2.1 (some i) (some j) none
      · intro i
        exact hb.1.2.1 (some i) none none
      · exact hb.1.2.1 none none none
  · intro b c hb hc
    exact (eq_completion hb).trans (eq_completion hc).symm
