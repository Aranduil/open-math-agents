import OMAStatements.S_mo_224341
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_224341.main := by
  intro a b
  have hf : ∀ v : Bool × Bool, OMA.S_mo_224341.form a b v =
      2*b*OMA.S_mo_224341.sign v.1*OMA.S_mo_224341.sign v.2 := by
    rintro ⟨x, y⟩
    cases x <;> cases y <;> simp only [OMA.S_mo_224341.form, OMA.S_mo_224341.sign] <;> norm_num <;> ring
  unfold OMA.S_mo_224341.count
  simp only [hf]
  rcases lt_trichotomy b 0 with h | h | h
  · have e : Finset.univ.filter (fun v : Bool × Bool =>
        0 ≤ 2*b*OMA.S_mo_224341.sign v.1*OMA.S_mo_224341.sign v.2) = {(true, false), (false, true)} := by
      ext ⟨x, y⟩
      cases x <;> cases y <;> simp [OMA.S_mo_224341.sign] <;> linarith
    rw [e]
    exact ⟨by decide, fun _ => by decide⟩
  · subst h
    simp
  · have e : Finset.univ.filter (fun v : Bool × Bool =>
        0 ≤ 2*b*OMA.S_mo_224341.sign v.1*OMA.S_mo_224341.sign v.2) = {(true, true), (false, false)} := by
      ext ⟨x, y⟩
      cases x <;> cases y <;> simp [OMA.S_mo_224341.sign] <;> linarith
    rw [e]
    exact ⟨by decide, fun _ => by decide⟩
