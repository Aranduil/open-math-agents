import OMAReductions.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1

-- Credit: @ArneDeutsch
/- Based on the G-graph conjecture of Luc Gillibert and Claude Opus 5.5,
https://github.com/Gillibert/ConjecturesGillibert/blob/main/ggraph_lovasz_conjecture.tex.
Lean statement by @cenyejinxi. Developed with OpenAI Codex. -/

open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise

namespace OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1

/-- Pair the four tags so that both pairs permute, or both generate groups
of order twelve, or both generate groups of order twenty-one. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G),
    let Z := fun s : S => Subgroup.zpowers (s:G)
    (gGraph G S).Connected → (∀ s : S, orderOf (s:G) = 3) → Function.Injective Z →
    (∃ a b c d : S, (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        ∀ t : S, t = a ∨ t = b ∨ t = c ∨ t = d) ∧
      let L := Z a ⊔ Z b
      let R := Z c ⊔ Z d
      (((Z a : Set G) * (Z b : Set G) = (Z b : Set G) * (Z a : Set G) ∧
        (Z c : Set G) * (Z d : Set G) = (Z d : Set G) * (Z c : Set G)) ∨
       (Nat.card L = 12 ∧ Nat.card R = 12) ∨ (Nat.card L = 21 ∧ Nat.card R = 21))) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

/-- A triangle whose three cosets have empty common intersection. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G),
    let Γ := gGraph G S
    let V := Vertex G S
    Γ.Connected → IsVertexTransitive Γ → Nat.card S = 4 →
    (∀ s : S, orderOf (s:G) = 3) →
    Function.Injective (fun s : S => Subgroup.zpowers (s:G)) →
    (¬∀ u v w : V, Γ.Adj u v → Γ.Adj v w → Γ.Adj w u →
        ∃ x : G, Quotient.mk _ x = u.2 ∧ Quotient.mk _ x = v.2 ∧ Quotient.mk _ x = w.2) →
    ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian

/-- In order three only common-point triangles and none of the above pairings remain. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G) (r : ℕ),
  let Γ := gGraph G S
  let V := Vertex G S
  let Z := fun s : S => Subgroup.zpowers (s:G)
  let prod := fun s t => (Z s : Set G) * (Z t : Set G)
  let tri := ∀ u v w : V, Γ.Adj u v → Γ.Adj v w → Γ.Adj w u →
      ∃ x : G, Quotient.mk _ x=u.2 ∧ Quotient.mk _ x=v.2 ∧ Quotient.mk _ x=w.2
  let k := Nat.card S
  let C := commutator G
  let pal := ∀ u v, ∃ f : Γ ≃g Γ, f u=v ∧ ∀ x y, x.1=y.1 ↔ (f x).1=(f y).1
  Γ.Connected → IsVertexTransitive Γ →
  (∀ s : S, orderOf (s:G)=r) → 4≤k → 3≤r →
  k<45 → 2*k<3*r →
  Function.Injective Z →
  (∀ x, {y | Γ.neighborSet y=Γ.neighborSet x}.ncard<2) →
  (∀ σ : Equiv.Perm S, σ.IsCycleOn Set.univ → ∀ b : S, ∃ s : S, s≠b ∧
      prod s (σ s)≠prod (σ s) s) →
  (¬ ((∃ (s : S) (p n : ℕ), p.Prime ∧ Nat.card (Cycles (s:G))=p^n ∧ ¬ p∣r) ∨
  (Group.IsNilpotent G ∧ r.Prime ∧ ((∀ s∈S, Subgroup.closure (S \ {s})≠⊤) ∨
    ((∀ s : S, (s:G)∉frattini G) ∧
    (∀ b : S, ∀ X : Set S, X.Nonempty → b∉X → X.ncard + r≤k →
     ¬∀ L : Subgroup G, (b:G)∈L → (∀ t∈X, (t:G)∈L) → L=⊤)))))) →
  (∀ a : S, ∀ p n : ℕ, p.Prime → Nat.card (Cycles (a:G))=p^n →
    (¬∃ m : ℕ, k=p^m) ∧
    (k≤p →
      ¬pal ∧
      (¬∀ s t : S, ∃ φ : MulAut G, ∀ x : G, (∃ i : ℕ, x ^ (p^i)=1) →
        (x∈Z s ↔ φ x∈Z t))) ∧
    (k<p → r=p → Group.IsSolvable (Γ ≃g Γ) →
      ¬tri)) →
  (Group.IsNilpotent G → k≤5 → pal →
    ¬∀ p : ℕ, p.Prime → p∣r → k≤p) →
  (∀ q : ℕ, q.Prime → IsCyclic C → IsPGroup q C →
    (r.Prime → k≤r+1 → r=q) ∧
    ((∀ p : ℕ, p.Prime → p∣r → k≤p) → ¬∀ s : S, Disjoint (Z s) C)) →
  (¬∃ K : Subgroup G, ∀ s x, ∃! j : K, x*(j:G)⁻¹∈Z s) →
  (r=3 → tri ∧
    (¬∃ a b c d : S, (a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧
      ∀ t : S, t=a ∨ t=b ∨ t=c ∨ t=d) ∧
    let l := Nat.card ↥(Z a ⊔ Z b)
    let h := Nat.card ↥(Z c ⊔ Z d)
    ((prod a b=prod b a ∧ prod c d=prod d c) ∨
     (l=12 ∧ h=12) ∨ (l=21 ∧ h=21)))) →
  ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian

theorem main : H1 → H2 → H3 → OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro join triangle rest G grp fin S r
  dsimp only
  intro hc vt ord four big sm width inj twins sched reg extra nil der tr
  by_contra no
  apply no
  apply rest G S r hc vt ord four big sm width inj twins sched.2 (fun h => reg (.inr h)) extra nil der tr
  rintro rfl
  constructor
  · by_contra bad
    exact no (triangle G S hc vt (by omega) ord inj bad)
  intro paired
  exact no (join G S hc ord inj paired)

end OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1
