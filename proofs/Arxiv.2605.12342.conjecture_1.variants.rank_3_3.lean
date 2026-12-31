import FormalConjectures.Arxiv.«2605.12342».Conjecture1

/- A pair is equalized by two coordinate homomorphisms, one conjugated.
If a projection generates a proper subgroup of S₃, use its nontrivial
centralizer; otherwise the two same-sign generating pairs are conjugate.
A tiny finite certificate supplies a third element outside the equalizer. -/
namespace OMA.Rank33Equalizer
open Equiv.Perm Arxiv.«2605.12342»

abbrev P := Equiv.Perm (Fin 3)
abbrev G := P × P
abbrev e (x : G) := sign x.1 = sign x.2

def p (i : Bool) : G →* P :=
  bif i then MonoidHom.fst P P else MonoidHom.snd P P

abbrev f (i : Bool) (c : P) := (MulAut.conj c).toMonoidHom.comp (p i)

abbrev Q (u v : G) := e u → e v → ∃ i j c,
  f i c u = p j u ∧ f i c v = p j v ∧ ∃ w : G, e w ∧ f i c w ≠ p j w

local instance (u : G) : Decidable (∀ v : G, Q u v) := inferInstance

set_option maxRecDepth 4096 in
theorem C : ∀ u v : G, Q u v := by decide +kernel

lemma h {x : G} : x ∈ gammaSubgroup 3 3 ↔ e x := by
  simp [e, gammaSubgroup, signDiffHom, mul_eq_one_iff_eq_inv]

end OMA.Rank33Equalizer

open OMA.Rank33Equalizer Arxiv.«2605.12342» in
theorem OMA.solution : type_of% @Arxiv.«2605.12342».conjecture_1.variants.rank_3_3 := by
  intro u v t
  obtain ⟨i,j,c,a,b,w,d,n⟩ := C u.val v.val (h.1 u.property) (h.1 v.property)
  let s := (gammaSubgroup 3 3).subtype
  have E : Set.EqOn ((f i c).comp s) ((p j).comp s) ({u,v} : Set _) := by
    rintro x (rfl | rfl) <;> assumption
  exact n (DFunLike.congr_fun (MonoidHom.eq_of_eqOn_dense t E) ⟨w,h.2 d⟩)

