import Mathlib

/-!
# Connected cones in the boundary of a one-ended hyperbolic group

Source: https://mathoverflow.net/questions/221678
Problem: https://lefttosolve.com/p/mo-221678
Credit: @nlhoahiep

Does every one-ended word-hyperbolic group `G` have a finite generating set such that, in its Cayley
graph, the cone over every `g ∈ G` (the boundary points represented by a geodesic ray from `1`
through `g`) is a connected subset of the Gromov boundary?

Conventions:
* `len S g` is the word length for `S ∪ S⁻¹`, and `len S (g⁻¹ * h)` is the distance in the Cayley
  graph. A geodesic ray from the vertex `1` is given by its vertices `γ 0 = 1, γ 1, γ 2, …`.
* Hyperbolicity is Gromov's four-point condition; it does not depend on the generating set.
* The boundary is the set of geodesic rays from `1` modulo bounded distance, with the quotient of the
  topology of pointwise convergence (`G` discrete), which is the usual topology for hyperbolic `G`.
* One-ended means that the boundary is connected and nonempty, as in the problem's definition.
* No ray may pass through `g` (a dead end). The empty cone counts as connected, so
  `IsPreconnected` is used.
* `main` states that such a generating set always exists. Its negation answers the question too.
-/

namespace OMA.S_mo_221678

variable {G : Type} [Group G]

/-- The length of a shortest word in `S ∪ S⁻¹` representing `g`. -/
noncomputable def len (S : Finset G) (g : G) : ℕ :=
  sInf {n | ∃ l : List G, l.length = n ∧ (∀ x ∈ l, x ∈ S ∨ x⁻¹ ∈ S) ∧ l.prod = g}

/-- The distance of two vertices in the Cayley graph of `S`. -/
noncomputable def dist (S : Finset G) (g h : G) : ℕ := len S (g⁻¹ * h)

/-- `S` generates `G` and its Cayley graph is Gromov hyperbolic. -/
def IsHyperbolic (S : Finset G) : Prop :=
  Subgroup.closure (S : Set G) = ⊤ ∧ ∃ δ : ℕ, ∀ x y z w : G,
    dist S x y + dist S z w ≤ max (dist S x z + dist S y w) (dist S x w + dist S y z) + δ

/-- Geodesic rays from `1` in the Cayley graph of `S`. -/
def Ray (S : Finset G) : Type :=
  {γ : ℕ → G // γ 0 = 1 ∧ ∀ m n, m ≤ n → dist S (γ m) (γ n) = n - m}

/-- Pointwise convergence of rays, for the discrete topology on `G`. -/
instance (S : Finset G) : TopologicalSpace (Ray S) :=
  .induced Subtype.val (@Pi.topologicalSpace ℕ (fun _ => G) fun _ => ⊥)

/-- Two rays are asymptotic when they stay at bounded distance. -/
def Asymptotic (S : Finset G) (γ η : Ray S) : Prop :=
  ∃ C, ∀ n, dist S (γ.1 n) (η.1 n) ≤ C

/-- The Gromov boundary, with the quotient topology. -/
abbrev Boundary (S : Finset G) : Type := Quot (Asymptotic S)

/-- The boundary points represented by a ray through `g`. -/
def cone (S : Finset G) (g : G) : Set (Boundary S) :=
  {p | ∃ γ : Ray S, (∃ n, γ.1 n = g) ∧ Quot.mk _ γ = p}

/-- Every one-ended hyperbolic group has a finite generating set all of whose cones are
connected. -/
theorem main : ∀ (G : Type) [Group G] (S₀ : Finset G), IsHyperbolic S₀ →
    ConnectedSpace (Boundary S₀) →
      ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧ ∀ g, IsPreconnected (cone S g) := by
  sorry

end OMA.S_mo_221678
