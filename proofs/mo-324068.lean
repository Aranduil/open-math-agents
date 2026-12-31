import OMAStatements.S_mo_324068
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_324068.main := by
  intro X _ n p hrig hres H _
  have key : ∀ g : X ≃ᵢ X, g = 1 := by
    intro g
    have hp : (fun i => g (p i)) = p := hrig _ (fun i j => g.dist_eq (p i) (p j))
    ext x
    apply hres
    intro i
    have : dist (g x) (g (p i)) = dist x (p i) := g.dist_eq x (p i)
    rw [show g (p i) = p i from congrFun hp i] at this
    simpa using this
  have : Subsingleton H := ⟨fun a b => Subtype.ext ((key a).trans (key b).symm)⟩
  infer_instance
