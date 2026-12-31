import OMAStatements.S_mo_40866
import Mathlib
namespace Work
abbrev S := {l : List (Fin 2) // (1 : Fin 2) ∈ l}
instance : Infinite S := by
  apply Infinite.of_injective (fun n : ℕ => (⟨List.replicate n 0 ++ [1], by simp⟩ : S))
  intro n m h
  have := congrArg (fun x : S => x.val.length) h
  simpa using this
noncomputable instance : Denumerable S := by
  letI := Encodable.ofCountable S
  exact Denumerable.ofEncodableOfInfinite S
noncomputable def e : S ≃ ℤ := (Denumerable.eqv S).trans (Denumerable.eqv ℤ).symm
noncomputable def shift (g : Multiplicative ℤ) : Equiv.Perm S :=
  e.trans ((Equiv.addLeft g.toAdd).trans e.symm)
noncomputable def rho : Multiplicative ℤ →* Equiv.Perm (List (Fin 2)) where
  toFun g := (shift g).extendDomain (Equiv.refl S)
  map_one' := by
    ext l
    by_cases h : (1 : Fin 2) ∈ l <;> simp [Equiv.Perm.extendDomain, shift, h]
  map_mul' := by
    intro g k
    ext l
    by_cases h : (1 : Fin 2) ∈ l <;> simp [Equiv.Perm.extendDomain, shift, h, add_assoc]
 theorem lower (l : List (Fin 2)) (h : (1 : Fin 2) ∈ l) : List.Lex (· < ·) (0 :: l) l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : a = 0
    · subst a
      apply List.Lex.cons
      apply ih
      simpa using h
    · apply List.Lex.rel
      have := a.isLt
      have : a.val ≠ 0 := by simpa using ha
      change 0 < a.val
      omega
end Work
theorem OMA.solution : type_of% @OMA.S_mo_40866.main := by
  classical
  let w : Work.S := ⟨[1], by simp⟩
  refine ⟨Work.rho, w.val, ?_⟩
  rintro ⟨u, ⟨g, rfl⟩, hu⟩
  have hg : (1 : Fin 2) ∈ Work.rho g w.val := by
    simpa [Work.rho, Equiv.Perm.extendDomain, Work.shift, w] using
      (Work.e.symm (g.toAdd + Work.e w)).property
  let u : Work.S := ⟨Work.rho g w.val, hg⟩
  let v : Work.S := ⟨0 :: u.val, by simp [u, hg]⟩
  have hv : ∃ k : Multiplicative ℤ, Work.rho k w.val = v.val := by
    refine ⟨Multiplicative.ofAdd (Work.e v - Work.e w), ?_⟩
    simp [Work.rho, Equiv.Perm.extendDomain, Work.shift, w]
  have hne : v.val ≠ u.val := by
    intro h
    have := congrArg List.length h
    simp [v] at this
  have hh := hu v.val hv hne
  have hl := Work.lower u.val u.property
  exact asymm hl hh
