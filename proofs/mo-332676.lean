import OMAStatements.S_mo_332676

open OMA.S_mo_332676

open Fin renaming sum_univ_five → f5
open _root_ renaming congrFun → cgF

theorem OMA.solution : type_of% @OMA.S_mo_332676.main := by
  have B (x y : V) : q (x+y) - q x -
      q y = x 0 * y 1 + x 1 * y 0 - 2 * x 2 * y 2 := by
    simp only [q, Pi.add_apply]; ring
  have vn (x : V) (h : ∀ a b c : ℂ, x 0*b + x 1*a - 2*x 2*c = 0) :
      x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 :=
    by simpa using And.intro (h 0 1 0) (And.intro (h 1 0 0) (h 0 0 1))
  have rad {W : Set V} {x : V} (hn : x ≠ 0) (hw : x ∈ W)
      (p : x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by simp) :
      singularOn W x := by simp [singularOn, q, hn, hw, p.1, p.2.1, p.2.2]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨hx, -, -, hy⟩
      have h (a b c : ℂ) := hy ![a,b,c,0,0] trivial
      simp only [B] at h
      exact ⟨hx, vn x h⟩
    · exact λ ⟨hx,p⟩ ↦ rad hx trivial p
  · intro h _
    by_cases z : h 3 = 0
    · refine ⟨![0, 0, 0, 1, 0], rad ?_ ?_⟩
      · intro e; have := cgF e 3; simp at this
      · show hyper h _ = 0
        simp [hyper, f5, z]
    · refine ⟨![0, 0, 0, h 4, -h 3], rad ?_ ?_⟩
      · exact λ e ↦ z (by simpa using cgF e 4)
      · show hyper h _ = 0
        simp [hyper, f5]; ring
  · intro h h4
    refine ⟨![0, 0, 0, h 4, -h 3], ?_, ?_⟩
    · exact λ e ↦ h4 (by simpa using cgF e 3)
    · intro x
      constructor
      · rintro ⟨hx, hwX, -, hy⟩
        change hyper h x = 0 at hwX
        simp [hyper, f5] at hwX
        have aux (a b c : ℂ) := hy ![a,b,c,0,-((h 0*a + h 1*b + h 2*c)/h 4)]
          (by change hyper h _ = 0; simp [hyper, f5]; field_simp; ring)
        simp only [B] at aux
        obtain ⟨e0,e1,e2⟩ := vn x aux
        rw [e0, e1, e2] at hwX
        have hx4 : x 4 = -(h 3 * x 3) / h 4 := by
          field_simp; linear_combination hwX
        have he : x = (x 3 / h 4) • ![0, 0, 0, h 4, -h 3] := by
          funext i
          fin_cases i <;> simp [e0, e1, e2, hx4] <;> field_simp
        exact ⟨_, λ h ↦ hx (he.trans (by rw [h, zero_smul])), he⟩
      · rintro ⟨c, hc, rfl⟩
        refine rad ?_ ?_
        · intro e; have := cgF e 3; simp at this; tauto
        · show hyper h _ = 0
          simp [hyper, f5]; ring
