import OMAStatements.S_mo_291933
import Mathlib

-- Source: https://mathoverflow.net/questions/291933 (Mike Shulman's monoidal interpretation)
-- Source: Ahman, Chapman and Uustalu, https://arxiv.org/abs/1408.5809, Propositions 2.8 and 2.9
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f92b19a7ac77136f1604dbafca5be7ac37629161/proofs/mo-291933.lean

universe u
open OMA.S_mo_291933

private def Diag {A B : Container.{u}} (f g : Wire A B) : Prop :=
  ∀ (X : Type u) (v : Eval A X), run f v = run g v

private theorem wire_unique {A B : Container.{u}} {f g : Wire A B} (h : Diag f g) : f = g := by
  cases f with
  | mk fs fp =>
    cases g with
    | mk gs gp =>
      have hh (s : A.Shape) : (⟨fs s, fp s⟩ : Eval B (A.Pos s)) = ⟨gs s, gp s⟩ :=
        h (A.Pos s) ⟨s,id⟩
      have e : fs = gs := funext fun s => congrArg Sigma.fst (hh s)
      subst gs
      have pe : fp = gp := funext fun s => (Sigma.mk.inj_iff.mp (hh s)).2.eq
      subst gp
      rfl

private theorem sigma_eq {S P X : Type u} {Q : S → Type u} {x y : S}
    (f : Q x → P) (g : Q y → P) (k : P → X) (e : x = y)
    (h : ∀ p : Q x, f p = g (e ▸ p)) :
    (⟨x, k ∘ f⟩ : (s : S) × (Q s → X)) = ⟨y,k ∘ g⟩ := by
  aesop

private theorem same_diag {A B : Container.{u}} (f g : Wire A B) : Same f g ↔ Diag f g := by
  constructor
  · intro h X v
    obtain ⟨s,k⟩ := v
    obtain ⟨e,he⟩ := h s
    exact sigma_eq (f.pos s) (g.pos s) k e he
  · intro h
    cases wire_unique h
    tauto

/-- Relabeling by an equivalence can be undone independently at every position. -/
private theorem act_injective (A : Container.{u}) {X Y : Type u} (e : X ≃ Y) :
    Function.Injective (act A e) := by
  apply Function.LeftInverse.injective (g := act A e.symm)
  rintro ⟨s,k⟩
  exact congrArg (Sigma.mk s) (funext fun p => e.symm_apply_apply (k p))

theorem OMA.solution : type_of% @OMA.S_mo_291933.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B t
    constructor
    · intro ht
      let w : Wire A B := ⟨fun s => (t (A.Pos s) ⟨s,id⟩).1,
        fun s => (t (A.Pos s) ⟨s,id⟩).2⟩
      have hw (X : Type _) (v : Eval A X) : run w v = t X v := by
        obtain ⟨s,k⟩ := v
        exact ht _ _ k ⟨s,id⟩
      exact ⟨w, hw, fun g hg => wire_unique fun X v => (hg X v).trans (hw X v).symm⟩
    · rintro ⟨w, hw, _⟩ X Y f v
      rw [← hw X v, ← hw Y (act A f v)]
      rfl
  · intro A B f g
    exact (same_diag f g).trans ⟨wire_unique, fun h => by subst g; intro X v; rfl⟩
  · tauto
  · tauto
  · tauto
  · intro A η μ
    simp only [same_diag]
    apply and_congr
    · constructor
      · intro h X v
        exact h X (run (leftInv A) v)
      · intro h X v
        obtain ⟨⟨⟨⟨⟩⟩,s⟩,k⟩ := v
        exact h X (run (left A) ⟨⟨star,s⟩,k⟩)
    · apply and_congr
      · constructor
        · intro h X v
          exact h X (run (rightInv A) v)
        · intro h X v
          exact h X (run (right A) v)
      · constructor
        · intro h X v
          exact h X ((unpack (tensor A A) A X).symm ((unpack A A (Eval A X)).symm v))
        · intro h X v
          exact h X (unpack A A (Eval A X) (unpack (tensor A A) A X v))
  · intro A ε δ
    simp only [same_diag]
    apply and_congr
    · constructor
      · intro h X v
        exact congrArg (run (left A)) (h X v)
      · intro h X v
        apply (unpack I A X).injective
        apply (unitEval (Eval A X)).injective
        exact h X v
    · apply and_congr
      · constructor
        · intro h X v
          exact congrArg (run (right A)) (h X v)
        · intro h X v
          apply (unpack A I X).injective
          apply act_injective A (unitEval X)
          exact h X v
      · constructor
        · intro h X v
          exact congrArg (act A (unpack A A X) ∘ unpack A (tensor A A) X) (h X v)
        · intro h X v
          apply (unpack A (tensor A A) X).injective
          apply act_injective A (unpack A A X)
          exact h X v
