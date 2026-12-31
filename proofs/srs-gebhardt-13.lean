import OMAStatements.S_srs_gebhardt_13
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.WellFounded

-- Credit: @Qwert-ly
-- Credit: @winsid96 (simulation argument adapted from srs-gebhardt-19)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/352300

open OMA.S_srs_gebhardt_13

namespace Gebhardt13

abbrev Label := Fin 9
abbrev Score := ℕ × ℕ
abbrev Update := Label → Label × Score

-- The 18 letter/left-label pairs only require 13 different rows.
-- Each entry is ten times the additive cost plus the binary cost.
def rows : Fin 13 → Label → ℕ :=
  ![![13, 11, 21, 13, 20, 11, 11, 2, 11],
    ![12, 11, 21, 13, 20, 11, 11, 20, 11],
    ![22, 1, 11, 22, 12, 12, 2, 30, 20],
    ![22, 2, 12, 22, 11, 2, 2, 11, 2],
    ![32, 11, 21, 32, 21, 11, 12, 21, 11],
    ![22, 21, 31, 23, 30, 21, 21, 12, 21],
    ![11, 10, 2, 11, 1, 10, 10, 1, 10],
    ![40, 31, 41, 40, 40, 40, 40, 40, 40],
    ![40, 2, 12, 23, 13, 20, 30, 31, 40],
    ![40, 10, 2, 30, 20, 20, 30, 30, 40],
    ![30, 10, 11, 12, 20, 30, 22, 20, 30],
    ![21, 20, 12, 21, 11, 2, 20, 11, 20],
    ![30, 10, 2, 11, 1, 11, 21, 20, 30]]

def cell (b : Fin 2) (i j : Label) : Score :=
  let r : Label → Fin 13 :=
    if b = 0 then ![0, 1, 2, 0, 3, 4, 0, 5, 0] else ![6, 7, 7, 1, 8, 9, 10, 11, 12]
  let n := rows (r i) j
  (n / 10, n % 10)

def a1 : Update :=
  ![(6, 2, 0), (6, 2, 1), (6, 1, 1),
    (6, 2, 0), (6, 1, 1), (6, 2, 1),
    (6, 2, 1), (6, 3, 1), (6, 2, 1)]

def a2 : Update :=
  ![(3, 2, 1), (3, 2, 1), (3, 1, 1),
    (3, 2, 0), (3, 1, 2), (3, 2, 1),
    (3, 2, 1), (3, 3, 1), (3, 2, 1)]

def a3 : Update :=
  ![(0, 2, 1), (0, 2, 1), (0, 1, 1),
    (0, 2, 0), (0, 1, 2), (0, 2, 1),
    (0, 2, 1), (0, 3, 1), (0, 2, 1)]

def b1 : Update :=
  ![(7, 1, 1), (8, 2, 1), (8, 3, 1),
    (7, 1, 1), (7, 2, 1), (7, 3, 1),
    (7, 1, 2), (7, 2, 1), (7, 1, 2)]

def b2 : Update :=
  ![(4, 1, 0), (4, 4, 0), (4, 4, 0),
    (4, 1, 0), (5, 3, 0), (5, 3, 0),
    (4, 3, 0), (5, 1, 1), (5, 2, 1)]

def b3 : Update :=
  ![(1, 0, 1), (1, 4, 0), (1, 4, 0),
    (1, 2, 0), (2, 2, 1), (2, 1, 1),
    (1, 1, 0), (1, 1, 1), (1, 0, 1)]

def weigh (a s : Score) : Score := (a.1 + s.1, a.2 + 2 * s.2)

-- A path chooses one label at each cut. There is no terminal constraint.
def Path : Word → Label → Score → Prop
  | [], _, s => s = (0, 0)
  | b :: w, i, s => ∃ j t, Path w j t ∧ s = weigh (cell b i j) t

theorem inhabitedPath (w : Word) : ∃ s, Path w 0 s := by
  induction w with
  | nil => exact ⟨(0, 0), rfl⟩
  | cons b w ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨_, 0, t, ht, rfl⟩

-- The new score plus the cut correction d must be at most x.
abbrev Covers (x y d : Score) : Prop :=
  y.1 + d.1 < x.1 ∨ (y.1 + d.1 = x.1 ∧ y.2 + d.2 ≤ x.2)

def Sim (l : Update) (u v : Word) : Prop :=
  ∀ i s, Path u i s → ∃ t, Path v (l i).1 t ∧ Covers (s.1 + 2, s.2) t (l i).2

-- A single local inequality lets us prepend one cell. The correction at
-- the shared cut cancels, leaving only the new left boundary correction.
theorem prepend (l r : Update) {b c : Fin 2} {u v : Word}
    (localBound : ∀ i j, Covers (weigh (cell b i j) (r j).2)
      (cell c (l i).1 (r j).1) (l i).2)
    (tail : Sim r u v) : Sim l (b :: u) (c :: v) := by
  intro i s h
  obtain ⟨j, x, hx, rfl⟩ := h
  obtain ⟨y, hy, bound⟩ := tail j x hx
  refine ⟨_, ⟨(r j).1, y, hy, rfl⟩, ?_⟩
  have head := localBound i j
  simp only [Covers, weigh] at head bound ⊢
  omega

-- Both boundaries preserve labels. The right boundary permits equality.
-- The extra unit at the left boundary forces strict lexicographic descent.
def weak (i : Label) : Label × Score := (i, 2, 0)
def strict (i : Label) : Label × Score := (i, 2, 1)

theorem unchanged (u : Word) : Sim weak u u :=
  fun _ s h => ⟨s, h, Or.inr ⟨rfl, Nat.le_refl _⟩⟩

theorem descent {x y : Word} (h : Step x y) : Sim strict x y := by
  rcases h with ⟨u, v, a, b, hr, rfl, rfl⟩
  simp only [List.append_assoc]
  induction u with
  | cons c cs ih =>
    apply prepend strict strict _ ih
    intro i j
    refine Or.inr ⟨rfl, ?_⟩
    change (cell c i j).2 + 1 ≤ (cell c i j).2 + 2
    omega
  | nil =>
    simp only [List.nil_append]
    simp [rules] at hr
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine prepend strict a1 ?_ (prepend a1 a2 ?_ (prepend a2 a3 ?_
        (prepend a3 weak ?_ (unchanged v))))
      all_goals decide +kernel
    · refine prepend strict b1 ?_ (prepend b1 b2 ?_ (prepend b2 b3 ?_
        (prepend b3 weak ?_ (unchanged v))))
      all_goals decide +kernel

-- A hypothetical infinite derivation has a least path score among all
-- its words. The very next rewrite supplies a strictly smaller one.
theorem termination : ¬ ∃ f : ℕ → Word, ∀ n, Step (f n) (f (n + 1)) := by
  rintro ⟨f, h⟩
  obtain ⟨s, hs⟩ := inhabitedPath (f 0)
  obtain ⟨x, ⟨n, hx⟩, minimal⟩ :=
    (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf.has_min
      {t | ∃ k, Path (f k) 0 t} ⟨s, 0, hs⟩
  obtain ⟨y, hy, bound⟩ := descent (h n) 0 x hx
  apply minimal y ⟨n + 1, hy⟩
  apply Prod.lex_def.mpr
  change y.1 < x.1 ∨ y.1 = x.1 ∧ y.2 < x.2
  simp only [Covers, strict] at bound
  omega

end Gebhardt13

theorem OMA.solution : type_of% @OMA.S_srs_gebhardt_13.main :=
  Gebhardt13.termination
