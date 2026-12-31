import OMAReductions.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H4_R1_H4_R1

-- Credit: @ArneDeutsch
/- Based on the G-graph conjecture of Luc Gillibert and Claude Opus 5.5,
https://github.com/Gillibert/ConjecturesGillibert/blob/main/ggraph_lovasz_conjecture.tex.
Lean statement by @cenyejinxi. Developed with OpenAI Codex. -/

open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise

namespace OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1

/-- Forty-five distinct cyclic tag groups suffice under vertex transitivity. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G),
    (gGraph G S).Connected → IsVertexTransitive (gGraph G S) →
    Function.Injective (fun s : S => Subgroup.zpowers (s:G)) → 45 ≤ Nat.card S →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

/-- A common subgroup transversal suffices at every order, even without transitivity. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G),
    (gGraph G S).Connected → 4 ≤ Nat.card S →
    Function.Injective (fun s : S => Subgroup.zpowers (s:G)) →
    (∃ K : Subgroup G, ∀ s : S, ∀ x : G, ∃! j : K, x*(j:G)⁻¹ ∈ Subgroup.zpowers (s:G)) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

/-- The remaining range is four through forty-four, with no common subgroup transversal. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G) (r : ℕ),
    let Γ := gGraph G S
    let V := Vertex G S
    let Z := fun s : S => Subgroup.zpowers (s:G)
    let k := Nat.card S
    let C := commutator G
    let tr := fun K : Subgroup G => ∀ s x, ∃! j : K, x*(j:G)⁻¹ ∈ Z s
    let pal := ∀ u v, ∃ f : Γ ≃g Γ, f u = v ∧ ∀ x y, x.1 = y.1 ↔ (f x).1 = (f y).1
    Γ.Connected → IsVertexTransitive Γ →
    (∀ s : S, orderOf (s:G) = r) → 4 ≤ k → 3 ≤ r →
    k < 45 → 2*k < 3*r →
    Function.Injective Z →
    (∀ x, {y | Γ.neighborSet y = Γ.neighborSet x}.ncard < 2) →
    ((¬ ∃ K : Subgroup G, (∀ x ∈ K, ∀ y ∈ K, x*y = y*x) ∧ tr K) ∧
      (∀ σ : Equiv.Perm S, σ.IsCycleOn Set.univ → ∀ b : S, ∃ s : S, s ≠ b ∧
        (Z s : Set G) * (Z (σ s) : Set G) ≠
        (Z (σ s) : Set G) * (Z s : Set G))) →
    (¬ ((∃ K : Subgroup G, (∃ p : ℕ, p.Prime ∧ IsPGroup p K) ∧ tr K) ∨
    (∃ (s : S) (p n : ℕ), p.Prime ∧ Nat.card (Cycles (s:G)) = p^n ∧ ¬ p ∣ r) ∨
    (Group.IsNilpotent G ∧ r.Prime ∧ ((∀ s ∈ S, Subgroup.closure (S \ {s}) ≠ ⊤) ∨
      ((∀ s : S, (s:G) ∉ frattini G) ∧
      (∀ b : S, ∀ X : Set S, X.Nonempty → b ∉ X → X.ncard + r ≤ k →
       ¬∀ L : Subgroup G, (b:G) ∈ L → (∀ t ∈ X, (t:G) ∈ L) → L = ⊤)))))) →
    (∀ a : S, ∀ p n : ℕ, p.Prime → Nat.card (Cycles (a:G)) = p^n →
      (¬∃ m : ℕ, k = p^m) ∧
      (k ≤ p →
        ¬pal ∧
        (¬∀ s t : S, ∃ φ : MulAut G, ∀ x : G, (∃ i : ℕ, x ^ (p^i) = 1) →
          (x ∈ Z s ↔ φ x ∈ Z t))) ∧
      (k < p → r = p → Group.IsSolvable (Γ ≃g Γ) →
        ¬∀ u v w : V, Γ.Adj u v → Γ.Adj v w →
          Γ.Adj w u → ∃ x : G, Quotient.mk _ x = u.2 ∧ Quotient.mk _ x = v.2 ∧
          Quotient.mk _ x = w.2)) →
    (Group.IsNilpotent G → k ≤ 5 → pal →
      ¬∀ p : ℕ, p.Prime → p ∣ r → k ≤ p) →
    (∀ q : ℕ, q.Prime → IsCyclic C → IsPGroup q C →
      (r.Prime → k ≤ r+1 → r=q) ∧
      ((∀ p : ℕ, p.Prime → p ∣ r → k ≤ p) → ¬∀ s : S, Disjoint (Z s) C)) →
    (¬∃ K, tr K) →
    ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian

theorem main : H1 → H2 → H3 → OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro many common rest G grp fin S r
  dsimp only
  intro hc vt ord four big _ width inj twins sched reg extra nil der _
  by_cases m : 45 ≤ Nat.card S
  · exact many G S hc vt inj m
  by_cases t : ∃ K : Subgroup G, ∀ s : S, ∀ x : G, ∃! j : K, x*(j:G)⁻¹ ∈ Subgroup.zpowers (s:G)
  · exact common G S hc four inj t
  exact rest G S r hc vt ord four big (Nat.lt_of_not_ge m) width inj twins sched reg extra nil der t

end OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1
