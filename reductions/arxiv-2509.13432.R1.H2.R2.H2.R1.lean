import OMAReductions.R_arxiv_2509_13432_R1_H2_R2
import Mathlib

-- Reduction arxiv-2509.13432.R1.H2.R2.H2.R1 of the exact oriented residual
-- Credit: @TheBeems
namespace OMA.R_arxiv_2509_13432_R1_H2_R2_H2_R1
open OMA.S_arxiv_2509_13432

/-- Affine translation trades with two compatible displacement cosets. The
factor group must contain all actual chart translations. No global
universality claim about an arbitrary fixed legal pair is made. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ F : Fin 2 → Equiv.Perm (Fin n),
    (∀ x, F 0 x ≠ x) → (∀ x, F 1 x ≠ x) → (∀ x, F 0 x ≠ F 1 x) →
    (∃ (A : Type) (I : AddCommGroup A), letI := I
      ∃ (e : Fin n ≃ A) (f g : A ≃+ A) (a b : A),
        (∀ t, e.symm.permCongr (Equiv.addRight t) ∈ Subgroup.closure (Set.range F)) ∧
        (∀ x, e (F 0 x) = f (e x) + a) ∧
        (∀ x, e (F 1 x) = g (e x) + b) ∧
        (f = g ∨ Disjoint (Set.range fun x : A => f x + a - x)
          (Set.range fun x : A => g x + b - x))) →
    ∃ W : Finset (List (Fin 2)), [] ∈ W ∧ (∀ i, [i] ∈ W) ∧
      ∀ v u, ∃! w, w ∈ W ∧ endpoint F w v = u

/-- The inherited oriented residual restricted to graphs admitting no
legal pair with the compatible affine translation chart. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ E : Fin n → Fin n → Prop,
    (∀ x, ¬ E x x) → (∀ x y, Relation.ReflTransGen E x y) →
    vertexTransitive E → (∀ v, {u | E v u}.ncard = 2) →
    (¬ ∃ (m k : ℕ), 2 ≤ m ∧ 0 < k ∧
      ∃ e : Fin n ≃ ZMod m × (ZMod k → ZMod 2),
        ∀ v u, E v u ↔
          (e u).1 = (e v).1 + 1 ∧
            ∀ i : ZMod k, i ≠ 0 → (e u).2 i = (e v).2 (i+1)) →
    (∀ x y, E x y → ¬ E y x) →
    (Odd n → ∀ p k : ℕ, p.Prime → n ≠ p^k) →
    (∀ G : Subgroup (Equiv.Perm (Fin n)),
      (∀ g : G, ∀ x y, E x y ↔ E (g.val x) (g.val y)) →
      (∀ x y, ∃ g : G, g.val x=y) →
      (∀ x y u v, E x y → E u v → ∃ g : G, g.val x = u ∧ g.val y = v) ∧
      (Odd n → ¬ Group.IsSolvable G) ∧
      (∀ H : Subgroup G, Odd (Nat.card H) → ¬ Nat.Coprime n H.index)) →
    (¬ ∃ F : Fin 2 → Equiv.Perm (Fin n),
      (∀ v i, E v (F i v)) ∧ (∀ v u, E v u → ∃! i, F i v = u) ∧
      ∃ (A : Type) (I : AddCommGroup A), letI := I
      ∃ (e : Fin n ≃ A) (f g : A ≃+ A) (a b : A),
        (∀ t, e.symm.permCongr (Equiv.addRight t) ∈ Subgroup.closure (Set.range F)) ∧
        (∀ x, e (F 0 x) = f (e x) + a) ∧
        (∀ x, e (F 1 x) = g (e x) + b) ∧
        (f = g ∨ Disjoint (Set.range fun x : A => f x + a - x)
          (Set.range fun x : A => g x + b - x))) →
    ∃ F : Fin 2 → Equiv.Perm (Fin n),
      (∀ v i, E v (F i v)) ∧
      (∀ v u, E v u → ∃! i, F i v = u) ∧
      ∃ W : Finset (List (Fin 2)), [] ∈ W ∧ (∀ i, [i] ∈ W) ∧
        ∀ v u, ∃! w, w ∈ W ∧ endpoint F w v = u

theorem main : H1 → H2 → OMA.R_arxiv_2509_13432_R1_H2_R2.H2 := by
  classical
  intro h1 h2 n hn E hlo hconn hvt hdeg hshift hor hp hG
  by_cases hchart : ∃ F : Fin 2 → Equiv.Perm (Fin n),
      (∀ v i, E v (F i v)) ∧ (∀ v u, E v u → ∃! i, F i v = u) ∧
      ∃ (A : Type) (I : AddCommGroup A), letI := I
      ∃ (e : Fin n ≃ A) (f g : A ≃+ A) (a b : A),
        (∀ t, e.symm.permCongr (Equiv.addRight t) ∈ Subgroup.closure (Set.range F)) ∧
        (∀ x, e (F 0 x) = f (e x) + a) ∧
        (∀ x, e (F 1 x) = g (e x) + b) ∧
        (f = g ∨ Disjoint (Set.range fun x : A => f x + a - x)
          (Set.range fun x : A => g x + b - x))
  · obtain ⟨F,hF,hlabels,hchart⟩ := hchart
    have derA (x : Fin n) : F 0 x ≠ x := by
      intro h
      exact hlo x (by simpa only [h] using hF x 0)
    have derB (x : Fin n) : F 1 x ≠ x := by
      intro h
      exact hlo x (by simpa only [h] using hF x 1)
    have disAB (x : Fin n) : F 0 x ≠ F 1 x := by
      intro h
      obtain ⟨i,hi,hu⟩ := hlabels x (F 1 x) (hF x 1)
      have h01 : (0 : Fin 2) = 1 := (hu 0 h).trans (hu 1 rfl).symm
      exact (by decide : (0 : Fin 2) ≠ 1) h01
    exact ⟨F,hF,hlabels,h1 n hn F derA derB disAB hchart⟩
  · exact h2 n hn E hlo hconn hvt hdeg hshift hor hp hG hchart
end OMA.R_arxiv_2509_13432_R1_H2_R2_H2_R1
