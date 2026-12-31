import OMAStatements.S_mo_386263
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/76078
/-! Different counterexample. The four triangles meet the root, and both
arcs into vertex 1 come from there. Any rooted tree contains exactly
one of these two arcs. Exchange them to pair all rooted trees. -/
namespace OMA.P386263
open OMA.S_mo_386263

abbrev C := Fin 4 × Fin 3

def tri : Fin 4 → Fin 3 → Fin (4+1) :=
  ![![0,1,2], ![0,1,3], ![0,2,4], ![0,4,2]]

def r (c : C) : C :=
  (![![(2,0),(1,1),(3,2)], ![(0,0),(0,1),(1,2)],
     ![(3,0),(0,2),(3,1)], ![(1,0),(2,2),(2,1)]] : Fin 4 → Fin 3 → C) c.1 c.2

noncomputable def rot : Equiv.Perm C := Equiv.ofBijective r (by decide)

def w (c : C) : Fin (4+1) :=
  (![![0,1,2], ![1,0,0], ![2,3,4], ![4,3,1]] : Fin 4 → Fin 3 → Fin (4+1)) c.1 c.2

lemma planar : IsPlanarCheckerboard 4 tri rot := by
  refine ⟨by decide, by decide, by decide, fun c d h => ?_, fun v => ?_,
    w, by decide, by decide, fun c d h => ?_⟩
  · have a : ∀ x y : C, tail tri x = tail tri y → ∃ k : Fin 4, (rot ^ k.val) x = y := by decide
    obtain ⟨k,hk⟩ := a c d h
    exact ⟨k,hk⟩
  · by_cases hv : v = 0
    · subst v; exact .refl
    have a : ∀ u, u ≠ 0 → ∃ c, (tail tri c = 0 ∧ head tri c = u) ∨
        (tail tri c = u ∧ head tri c = 0) := by decide
    exact .single (a v hv)
  · have a : ∀ x y : C, w x = w y → ∃ k : Fin 4, ((rot * next 4) ^ k.val) x = y := by decide
    obtain ⟨k,hk⟩ := a c d h
    exact ⟨k,hk⟩


def p : Equiv.Perm C := Equiv.swap (0,0) (1,0)

abbrev Trees := {S : Finset C // IsRootedTree tri S}

lemma hp : ∀ c, head tri (p c) = head tri c := by decide

def exchange (T : Trees) : Trees := by
  refine ⟨T.val.image p, ?_, fun v hv => ?_⟩
  · have ht : ∀ c, tail tri (p c) = tail tri c := by decide
    simpa only [Finset.exists_mem_image, ht, hp] using T.property.1
  · rw [Finset.filter_image, Finset.card_image_of_injective _ p.injective]
    simpa only [hp] using T.property.2 v hv

lemma moved (T : Trees) : exchange T ≠ T := by
  intro he
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (T.property.2 1 (by decide))
  have eq : T.val.image p = T.val := congrArg Subtype.val he
  have a := congrArg (Finset.filter (fun c => head tri c = 1)) eq
  simp only [Finset.filter_image, hp, hx, Finset.image_singleton, Finset.singleton_inj] at a
  have b : ∀ c, head tri c = 1 → p c ≠ c := by decide
  have hx' : x ∈ T.val.filter (fun c => head tri c = 1) := by simp [hx]
  exact b x (Finset.mem_filter.mp hx').2 a

end OMA.P386263

open OMA.P386263
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_386263.main) := by
  classical
  intro h
  have H := h 4 (by decide) tri rot planar
  have card : ∑ _ : Trees, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun t _ => exchange t) (fun _ _ => by decide)
      (fun t _ _ => moved t) (fun _ _ => Finset.mem_univ _) ?_
    intro t _
    apply Subtype.ext
    simp [exchange, p, Finset.image_image, Function.comp_def]
  apply Nat.not_odd_iff_even.mpr _ H
  rw [even_iff_two_dvd, Nat.card_eq_fintype_card, ← ZMod.natCast_eq_zero_iff]
  simpa [Trees] using card
