import OMAReductions.R_b2_tcs_7179_R1
import Mathlib

-- Credit: @iKzN with OpenAI Codex
-- Tiskin's rational alignment reduction (arXiv:0707.3619), unit edit costs.
-- If only one of the first data symbols is used, restore a leading guard
-- on the skipped side. This avoids assuming any canonical LCS alignment.
open OMA.S_b2_tcs_7179 List

theorem OMA.solution : OMA.R_b2_tcs_7179_R1.H1 := by
  let m := fun x : List Bool => x.flatMap fun a => [none, some a]
  have liftGuard (v : List Bool) (a : Bool) (z : List (Option Bool))
      (h : some a :: z <+ m v) : none :: some a :: z <+ m v := by
    cases v with
    | nil => simp [m] at h
    | cons b v =>
      change some a :: z <+ none :: some b :: m v at h
      rcases sublist_cons_iff.mp h with h | ⟨_, he, _⟩
      · exact h.cons_cons none
      · simp at he
  change ∀ x y, ∃ z, z <+ m x ∧ z <+ m y ∧
    (∀ u, u <+ m x → u <+ m y → u.length ≤ z.length) ∧
    z.length + ED x y = x.length + y.length
  intro x
  induction x with
  | nil =>
    intro y
    refine ⟨[], nil_sublist _, nil_sublist _, ?_, by simp [ED]⟩
    intro u hu _
    simp [sublist_nil.mp (show u <+ [] from hu)]
  | cons a x ih =>
    intro y
    induction y with
    | nil =>
      refine ⟨[], nil_sublist _, nil_sublist _, ?_, by simp [ED]⟩
      intro u _ hu
      simp [sublist_nil.mp (show u <+ [] from hu)]
    | cons b y iy =>
      obtain ⟨d, dx, dy, hd, de⟩ := ih y
      obtain ⟨l, lx, ly, hl, leq⟩ := ih (b :: y)
      obtain ⟨r, rx, ry, hr, req⟩ := iy
      simp only [length_cons] at leq req
      have upper (u) (ux : u <+ m (a :: x)) (uy : u <+ m (b :: y)) :
          u.length ≤ l.length ∨ u.length ≤ r.length ∨
            u.length + (if a = b then 0 else 1) ≤ d.length + 2 := by
        have hx : u.tail <+ some a :: m x := ux.tail
        have hy : u.tail <+ some b :: m y := uy.tail
        have hu : u.length ≤ u.tail.length + 1 := by simp; omega
        rcases sublist_cons_iff.mp hx with sx | ⟨s, es, sx⟩ <;>
          rcases sublist_cons_iff.mp hy with sy | ⟨t, et, sy⟩
        · have := hd _ sx sy
          right; right
          split <;> omega
        · rw [et] at sx hu
          have h := hl _ (liftGuard x b t sx) ((sy.cons_cons (some b)).cons_cons none)
          simp only [length_cons] at hu h
          exact Or.inl (by omega)
        · rw [es] at sy hu
          have h := hr _ ((sx.cons_cons (some a)).cons_cons none) (liftGuard y a s sy)
          simp only [length_cons] at hu h
          exact Or.inr (Or.inl (by omega))
        · rw [es] at et hu
          cases et
          have := hd _ sx sy
          simp only [length_cons] at hu
          exact Or.inr (Or.inr (by simp; omega))
      have diag : ∃ v, v <+ m (a :: x) ∧ v <+ m (b :: y) ∧
          v.length + (if a = b then 0 else 1) = d.length + 2 := by
        by_cases hab : a = b
        · subst b
          exact ⟨none :: some a :: d, (dx.cons_cons _).cons_cons _, (dy.cons_cons _).cons_cons _, by simp⟩
        · exact ⟨none :: d, (dx.cons _).cons_cons _, (dy.cons _).cons_cons _, by simp [hab]⟩
      obtain ⟨v, vx, vy, ve⟩ := diag
      have best : ∃ z, z <+ m (a :: x) ∧ z <+ m (b :: y) ∧
          z.length = max v.length (max l.length r.length) := by
        by_cases hv : max l.length r.length ≤ v.length
        · exact ⟨v, vx, vy, (max_eq_left hv).symm⟩
        rw [max_eq_right (le_of_not_ge hv)]
        rcases le_total r.length l.length with hlr | hrl
        · exact ⟨l, (lx.cons _).cons _, ly, (max_eq_left hlr).symm⟩
        · exact ⟨r, rx, (ry.cons _).cons _, (max_eq_right hrl).symm⟩
      obtain ⟨z, zx, zy, he⟩ := best
      refine ⟨z, zx, zy, ?_, ?_⟩
      · intro u ux uy
        have := upper u ux uy
        omega
      · rw [ED, length_cons, length_cons]
        omega
