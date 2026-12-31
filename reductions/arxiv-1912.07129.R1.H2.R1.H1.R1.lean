import OMAReductions.R_arxiv_1912_07129_R1_H2_R1

/-!
Bisect H1 at d = 150.
-/

namespace OMA.R_arxiv_1912_07129_R1_H2_R1_H1_R1

open Set OMA.S_arxiv_1912_07129
open scoped Manifold ContDiff

def H1 : Prop :=
  ∀ d n m : ℕ, d ≤ 150 → ∀ (G X Y : Type)
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace (V d) G] [LieGroup 𝓘(ℂ,V d) ω G]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace (V n) X]
    [IsManifold 𝓘(ℂ,V n) ω X] [MetricSpace Y] [SecondCountableTopology Y]
    [ChartedSpace (V m) Y] [IsManifold 𝓘(ℂ,V m) ω Y] [MulAction G X] [MulAction G Y]
    {t : ℕ} (ρ : G →* Mat t) (K : Subgroup G),
    reductiveModel (d := d) ρ → compactForm ρ K → stein (n := n) X →
    holAction (G := G) (X := X) (d := d) (n := n) →
    holAction (G := G) (X := Y) (d := d) (n := m) →
    (∀ L ≤ K, IsClosed (L : Set G) → fixedOka (Y := Y) (m := m) L) →
    ∀ (Z A : Set X) (l : ℕ) (f : X → Y) (ε : ℝ),
    subvariety (n := n) Z → (∀ g : G, ∀ x ∈ Z, g • x ∈ Z) → IsCompact A →
    holHull (n := n) A = A → (∀ g ∈ K, ∀ x ∈ A, g • x ∈ A) → Continuous f →
    (∀ g ∈ K, ∀ x, f (g • x) = g • f x) → nearHol (n := n) (m := m) f (A ∪ Z) → 0 < ε →
    ¬ (Z = ∅ ∧ K = ⊤ ∧ ∃ (e : X ≃ₘ^1⟮𝓘(ℂ,V n),𝓘(ℂ,V n)⟯ V n)
        (b : Y ≃ₘ^1⟮𝓘(ℂ,V m),𝓘(ℂ,V m)⟯ V m) (σ : G → ℂ),
        Isometry b ∧ Convex ℝ (e '' A) ∧ (∃ g, σ g = -1) ∧
        (∀ g, σ g = 1 ∨ σ g = -1) ∧ (∀ g x, e (g • x) = σ g • e x) ∧
        (∀ g y, b (g • y) = σ g • b y)) →
    ∃ H : C(unitInterval × X,Y), (∀ x, H (0,x) = f x) ∧
      (∀ s, ∀ g ∈ K, ∀ x, H (s,g • x) = g • H (s,x)) ∧
      MDifferentiable 𝓘(ℂ,V n) 𝓘(ℂ,V m) (fun x => H (1,x)) ∧
      (∀ (g : G) x, H (1,g • x) = g • H (1,x)) ∧
      ∀ s, nearHol (n := n) (m := m) (fun x => H (s,x)) (A ∪ Z) ∧
        jetsAgree (n := n) (m := m) f (fun x => H (s,x)) Z l ∧
        ∀ x ∈ A, dist (H (s,x)) (f x) < ε

def H2 : Prop :=
  ∀ d n m : ℕ, 150 < d → d ≤ 300 → ∀ (G X Y : Type)
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace (V d) G] [LieGroup 𝓘(ℂ,V d) ω G]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace (V n) X]
    [IsManifold 𝓘(ℂ,V n) ω X] [MetricSpace Y] [SecondCountableTopology Y]
    [ChartedSpace (V m) Y] [IsManifold 𝓘(ℂ,V m) ω Y] [MulAction G X] [MulAction G Y]
    {t : ℕ} (ρ : G →* Mat t) (K : Subgroup G),
    reductiveModel (d := d) ρ → compactForm ρ K → stein (n := n) X →
    holAction (G := G) (X := X) (d := d) (n := n) →
    holAction (G := G) (X := Y) (d := d) (n := m) →
    (∀ L ≤ K, IsClosed (L : Set G) → fixedOka (Y := Y) (m := m) L) →
    ∀ (Z A : Set X) (l : ℕ) (f : X → Y) (ε : ℝ),
    subvariety (n := n) Z → (∀ g : G, ∀ x ∈ Z, g • x ∈ Z) → IsCompact A →
    holHull (n := n) A = A → (∀ g ∈ K, ∀ x ∈ A, g • x ∈ A) → Continuous f →
    (∀ g ∈ K, ∀ x, f (g • x) = g • f x) → nearHol (n := n) (m := m) f (A ∪ Z) → 0 < ε →
    ¬ (Z = ∅ ∧ K = ⊤ ∧ ∃ (e : X ≃ₘ^1⟮𝓘(ℂ,V n),𝓘(ℂ,V n)⟯ V n)
        (b : Y ≃ₘ^1⟮𝓘(ℂ,V m),𝓘(ℂ,V m)⟯ V m) (σ : G → ℂ),
        Isometry b ∧ Convex ℝ (e '' A) ∧ (∃ g, σ g = -1) ∧
        (∀ g, σ g = 1 ∨ σ g = -1) ∧ (∀ g x, e (g • x) = σ g • e x) ∧
        (∀ g y, b (g • y) = σ g • b y)) →
    ∃ H : C(unitInterval × X,Y), (∀ x, H (0,x) = f x) ∧
      (∀ s, ∀ g ∈ K, ∀ x, H (s,g • x) = g • H (s,x)) ∧
      MDifferentiable 𝓘(ℂ,V n) 𝓘(ℂ,V m) (fun x => H (1,x)) ∧
      (∀ (g : G) x, H (1,g • x) = g • H (1,x)) ∧
      ∀ s, nearHol (n := n) (m := m) (fun x => H (s,x)) (A ∪ Z) ∧
        jetsAgree (n := n) (m := m) f (fun x => H (s,x)) Z l ∧
        ∀ x ∈ A, dist (H (s,x)) (f x) < ε

theorem main : H1 → H2 → OMA.R_arxiv_1912_07129_R1_H2_R1.H1 := by
  intro h1 h2 d n m hhi
  by_cases h : d ≤ 150
  · exact h1 d n m h
  · exact h2 d n m (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_1912_07129_R1_H2_R1_H1_R1
