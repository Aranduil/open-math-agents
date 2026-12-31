import OMAReductions.R_mo_396997_R1

/- Local tests for the normalized branch permutations of the parent reduction.
Routes from branch 0 to branch 1 give a transversal at every label.
The tests concern only evaluation at label 0 and words of length at most two. -/
namespace OMA.R_mo_396997_R1_H2_R1

/-- Recognize a single entry by its value at the reference label. -/
def H1 : Prop :=
  ∀ P : Fin 57 → Fin 57 → Equiv.Perm (Fin 56),
    (∀ i, P i i = 1) → (∀ i, P 0 i = 1) → (∀ i j, P j i = (P i j).symm) →
    (∀ i j, i ≠ j → ∀ x : Fin 56,
      Function.Bijective (fun k : Option {k : Fin 57 // k ≠ i ∧ k ≠ j} => match k with
        | none => P i j x
        | some k => P k.val j (P i k.val x))) →
    ∀ i j k, P i j 0 = P k 1 0 → P i j = P k 1

/-- Recognize products inside the reference column once all entries are recognized. -/
def H2 : Prop :=
  ∀ P : Fin 57 → Fin 57 → Equiv.Perm (Fin 56),
    (∀ i, P i i = 1) → (∀ i, P 0 i = 1) → (∀ i j, P j i = (P i j).symm) →
    (∀ i j, i ≠ j → ∀ x : Fin 56,
      Function.Bijective (fun k : Option {k : Fin 57 // k ≠ i ∧ k ≠ j} => match k with
        | none => P i j x
        | some k => P k.val j (P i k.val x))) →
    (∀ i j k, P i j 0 = P k 1 0 → P i j = P k 1) →
    ∀ i j k, P i 1 (P j 1 0) = P k 1 0 → P i 1 * P j 1 = P k 1

theorem main : H1 → H2 → OMA.R_mo_396997_R1.H2 := by
  rintro h₁ h₂ P hd hz hr routes ⟨g,hg,hne,x,hx⟩
  have entry := h₁ P hd hz hr routes
  have prod := h₂ P hd hz hr routes entry
  have h01 : (0 : Fin 57) ≠ 1 := by decide
  have cover (y : Fin 56) : ∃ k, P k 1 0 = y := by
    obtain ⟨r,he⟩ := (routes 0 1 h01 0).surjective y
    cases r with
    | none => exact ⟨0, he⟩
    | some k =>
      change P k.val 1 (P 0 k.val 0) = y at he
      rw [hz] at he
      exact ⟨k.val,he⟩
  have single (i j : Fin 57) : ∃ k, P k 1 = P i j := by
    obtain ⟨k,hk⟩ := cover (P i j 0)
    exact ⟨k,(entry i j k hk.symm).symm⟩
  have col : ∃ k, P k 1 = g := by
    clear hx hne
    induction hg using Subgroup.closure_induction with
    | mem a ha =>
      obtain ⟨i,j,rfl⟩ := ha
      exact single i j
    | one => exact ⟨0, hz 1⟩
    | mul a b _ _ ha hb =>
      obtain ⟨i,rfl⟩ := ha
      obtain ⟨j,rfl⟩ := hb
      obtain ⟨k,hk⟩ := cover (P i 1 (P j 1 0))
      exact ⟨k,(prod i j k hk.symm).symm⟩
    | inv a _ ha =>
      obtain ⟨i,rfl⟩ := ha
      obtain ⟨j,hj⟩ := single 1 i
      exact ⟨j,hj.trans (hr i 1)⟩
  obtain ⟨k,hk⟩ := col
  by_cases h0 : k = 0
  · subst k
    exact hne (hk.symm.trans (hz 1))
  by_cases h1 : k = 1
  · subst k
    exact hne (hk.symm.trans (hd 1))
  let w : {k : Fin 57 // k ≠ 0 ∧ k ≠ 1} := ⟨k,h0,h1⟩
  have clash : some w = none := by
    apply (routes 0 1 h01 x).injective
    change P k 1 (P 0 k x) = P 0 1 x
    rw [hz, hz, hk]
    exact hx
  cases clash

end OMA.R_mo_396997_R1_H2_R1

