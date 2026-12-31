import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Checking the two incidence tables

First choose one witness cell per direction. Only choices consistent
with a permutation need be continued. A six-element difference set
omits one label k. For each k we exhibit a second label that cannot
be omitted alone within this set. The proof allows arbitrary choices
of witnesses, including several cells of the same direction.
-/

namespace CarrierTable
open Finset

abbrev Cell := Fin 7 × Fin 7

def L (b : Bool) : Fin 6 → ℕ := if b then
    ![68727869504,558345764864,282574488338433,35321811566608,275415828480,2199056810112]
    else ![2199325245696,282025269396480,9079560863760,34364981760,137506095105,18691697803266]
def M (b : Bool) : Fin 7 → ℕ := if b then
    ![35253091581952,137975824512,274886295553,282024732590336,1099545313282,2207613191172,1052688]
    else ![17592454479872,70506720018432,141012370456704,281483600331265,67109888,2199023781890,1048592]

def ds (b : Bool) : Fin 6 → List Cell :=
  if b then
    ![[(0,6),(1,5),(3,2),(5,1)],
      [(2,0),(4,5),(5,4)],
      [(0,0),(5,5),(6,6)],
      [(0,4),(2,5),(5,2),(6,3)],
      [(1,4),(2,6),(4,1),(5,3)],
      [(1,0),(3,4),(5,6)]]
  else
    ![[(1,1),(3,4),(4,0),(5,6)],
      [(1,3),(4,1),(5,4),(6,6)],
      [(0,4),(4,5),(5,3),(6,1)],
      [(1,2),(2,6),(3,1),(5,0)],
      [(0,0),(2,1),(3,5),(5,2)],
      [(0,1),(2,3),(5,5),(6,2)]]

def cs (b : Bool) : Fin 7 → List Cell :=
  if b then
    ![[(2,0),(5,1),(6,3)],
      [(1,0),(4,1),(5,2)],
      [(0,0),(3,2),(5,3)],
      [(1,1),(2,2),(5,4),(6,6)],
      [(0,1),(2,3),(3,4),(5,5)],
      [(0,2),(1,3),(4,5),(5,6)],
      [(0,4),(1,5),(2,6)]]
  else
    ![[(4,0),(6,2)],
      [(2,0),(4,1),(5,2),(6,4)],
      [(1,0),(3,1),(5,3),(6,5)],
      [(0,0),(1,2),(2,3),(3,4),(4,5),(6,6)],
      [(1,3),(3,5)],
      [(0,1),(1,4),(2,5),(5,6)],
      [(0,4),(2,6)]]

set_option maxHeartbeats 2000000 in
theorem ds_sound : ∀ (b : Bool) (r : Fin 6) (i j : Fin 7),
    (L b r).testBit (7*i.val+j.val) = true → (i,j) ∈ ds b r := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem cs_sound : ∀ (b : Bool) (r : Fin 7) (i j : Fin 7),
    (M b r).testBit (7*i.val+j.val) = true → (i,j) ∈ cs b r := by
  decide +kernel

def other (k : Fin 7) : Fin 7 :=
  if k = 0 then 1 else if k = 2 ∨ k = 4 then 3 else 0

theorem distinct : ∀ k : Fin 7, other k ≠ k := by decide +kernel

def fits (t : List Cell) (p : Cell) : Bool :=
  t.all fun q => decide (p.1 = q.1 ↔ p.2 = q.2)

def terminal (b : Bool) (t : List Cell) : Bool :=
  (List.finRange 7).all fun k => (List.finRange 7).any fun c =>
    decide (c ≠ k ∧ c ≠ other k) && (cs b c).all fun e => !(fits t e)

def check (b : Bool) : List (Fin 6) → List Cell → Bool
  | [],t => terminal b t
  | r::l,t => (ds b r).all fun p => !(fits t p) || check b l (p::t)

set_option maxHeartbeats 2000000 in
theorem exhaust : ∀ b : Bool, check b (List.finRange 6) [] = true := by
  decide +kernel

theorem sound (b : Bool) (k : Fin 7) (g : Fin 7 → Fin 7) (gi : Function.Injective g)
    (d : ∀ r, ∃ i, (i,g i) ∈ ds b r)
    (c : ∀ j, j ≠ k → j ≠ other k → ∃ i, (i,g i) ∈ cs b j)
    (l : List (Fin 6)) (t : List Cell) (onG : ∀ p ∈ t, g p.1 = p.2)
    (ok : check b l t = true) : False := by
  induction l generalizing t with
  | nil =>
    have z := List.all_eq_true.mp (show terminal b t = true from ok) k (by simp)
    obtain ⟨j,_,h⟩ := List.any_eq_true.mp z
    rw [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨jk,jo⟩,h⟩ := h
    obtain ⟨i,hi⟩ := c j jk jo
    have w := List.all_eq_true.mp h _ hi
    have e : fits t (i,g i) = true := by
      apply List.all_eq_true.mpr
      intro p hp
      apply decide_eq_true
      rw [← onG p hp]
      exact gi.eq_iff.symm
    simp [e] at w
  | cons r l ih =>
    obtain ⟨i,hi⟩ := d r
    rw [check] at ok
    have w := List.all_eq_true.mp ok _ hi
    have e : fits t (i,g i) = true := by
      apply List.all_eq_true.mpr
      intro p hp
      apply decide_eq_true
      rw [← onG p hp]
      exact gi.eq_iff.symm
    apply ih ((i,g i)::t) _ (by simpa [e] using w)
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rfl
    exact onG p hp

end CarrierTable

open Finset CarrierTable
theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro b rev L M T ht f
  have one : (univ \ T).card = 1 := by rw [card_sdiff_of_subset (subset_univ _),ht]; simp
  obtain ⟨k,ek⟩ := card_eq_one.mp one
  have mem (i : Fin 7) (ne : i ≠ k) : i ∈ T := by
    by_contra h
    have hin : i ∈ univ \ T := mem_sdiff.mpr ⟨mem_univ _,h⟩
    rw [ek] at hin
    exact ne (mem_singleton.mp hin)
  obtain ⟨g,gi,d,c⟩ := f (other k) (mem _ (distinct k))
  cases rev
  · apply sound b k g gi _ _ (List.finRange 6) [] (by simp) (exhaust b)
    · intro r
      obtain ⟨i,hi⟩ := d r
      exact ⟨i,ds_sound b r i (g i) hi⟩
    intro j jk jo
    obtain ⟨i,hi⟩ := c j (mem_erase.mpr ⟨jo,mem _ jk⟩)
    exact ⟨i,cs_sound b j i (g i) hi⟩
  let e := Equiv.ofBijective g ⟨gi,Finite.injective_iff_surjective.mp gi⟩
  apply sound b k e.symm e.symm.injective _ _ (List.finRange 6) [] (by simp) (exhaust b)
  · intro r
    obtain ⟨i,hi⟩ := d r
    refine ⟨e i,?_⟩
    rw [e.symm_apply_apply]
    exact ds_sound b r (g i) i hi
  intro j jk jo
  obtain ⟨i,hi⟩ := c j (mem_erase.mpr ⟨jo,mem _ jk⟩)
  refine ⟨e i,?_⟩
  rw [e.symm_apply_apply]
  exact cs_sound b j (g i) i hi

