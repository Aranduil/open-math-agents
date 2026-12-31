import OMAReductions.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H3_R1_H3_R1

-- Credit: @ArneDeutsch
/- Based on the G-graph conjecture of Luc Gillibert and Claude Opus 5.5,
https://github.com/Gillibert/ConjecturesGillibert/blob/main/ggraph_lovasz_conjecture.tex.
Lean statement by @cenyejinxi. Developed with OpenAI Codex. -/

open OMA.S_gillibert_ggraph_lovasz Gillibert Finset
open scoped Classical Pointwise

namespace OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1

/- View the G-graph as the line graph of a cubic Cayley graph. Group elements
are its points and the tagged cosets are its edges. For an edge set L,
d L counts incidences, P L is its support, and link L is connectivity on
that support, expressed by binary colorings. A nonzero binary circulation
must use at least eight edges.

The local problem starts with a cycle C. The larger set L can contain chords
and three-edge stars centered off the cycle. T is the set of points of degree
two in L. From the specified r in T we seek a simple path to a different
terminal that visits all of T and meets every edge of L. -/

/-- It suffices to solve the local problem when there are at least eight terminals. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (S : Set G) [Fintype (Vertex G S)],
  let E := Vertex G S
  ∀ I : G → E → Prop, I = (fun x v => (⟨v.1, Quotient.mk _ x⟩ : E) = v) →
  let d := fun (B : Finset E) x => (B.filter (I x)).card
  let P := fun B => univ.filter fun x => 0 < d B x
  let link := fun (B : Finset E) => ∀ f : G → ZMod 2,
    (∀ i ∈ B, ∀ x y, I x i → I y i → f x = f y) → ∀ x ∈ P B, ∀ y ∈ P B, f x = f y
  let edge := fun i x y => I x i ∧ I y i ∧ x ≠ y
  Nat.card S = 3 → (∀ s : S, orderOf (s:G) = 2) →
  (gGraph G S).Connected → Subgroup.closure S = ⊤ →
  (∀ a b : S, a ≠ b → ¬ (Commute (a:G) b ∨ ((a:G)*b)^3 = 1)) →
  (¬∃ a b c : S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (∀ t : S, t = a ∨ t = b ∨ t = c) ∧
    ((c:G) ∈ Subgroup.normalizer (Subgroup.zpowers ((b:G)*a) : Set G) ∨
     ∃ K : Subgroup G, K.Normal ∧ IsMulCommutative K ∧ (a:G) ∈ K)) →
  ((∀ f : E → ZMod 2, (fun p => ∑ i ∈ univ.filter (I p), f i) = 0 → f ≠ 0 →
    8 ≤ (univ.filter fun i => f i = 1).card) →
  ∀ C L : Finset E, ∀ r : G,
  let T := univ.filter fun x => d L x = 2
  link C → (∀ x, d C x = 0 ∨ d C x = 2) → C ⊆ L →
  (∀ x ∈ P L, x ∉ P C → d L x = 3 ∧ ∀ i y, edge i x y → y ∈ P C) →
  r ∈ T → 8 ≤ T.card →
  ∃ A : Finset E, ∃ z ∈ T, A ⊆ L ∧ link A ∧ r ≠ z ∧ d A r = 1 ∧ d A z = 1 ∧
    (∀ x, x ≠ r → x ≠ z → d A x = 0 ∨ d A x = 2) ∧ T ⊆ P A ∧
    L ⊆ univ.filter fun i => ∃ p ∈ P A, I p i) →
  ∃ (u v : E) (p : (gGraph G S).Walk u v), p.IsHamiltonian

/-- After deleting the terminals, no two remaining degree-three points are adjacent.
D describes those degree-three points and B the remaining nonterminal points. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (S : Set G) [Fintype (Vertex G S)],
  let E := Vertex G S
  ∀ I : G → E → Prop, I = (fun x v => (⟨v.1, Quotient.mk _ x⟩ : E) = v) →
  let d := fun (B : Finset E) x => (B.filter (I x)).card
  let P := fun B => univ.filter fun x => 0 < d B x
  let link := fun (B : Finset E) => ∀ f : G → ZMod 2,
    (∀ i ∈ B, ∀ x y, I x i → I y i → f x = f y) → ∀ x ∈ P B, ∀ y ∈ P B, f x = f y
  let edge := fun i x y => I x i ∧ I y i ∧ x ≠ y
  Nat.card S = 3 → (∀ s : S, orderOf (s:G) = 2) →
  (∀ f : E → ZMod 2, (fun p => ∑ i ∈ univ.filter (I p), f i) = 0 → f ≠ 0 →
    8 ≤ (univ.filter fun i => f i = 1).card) →
  ∀ C L : Finset E, ∀ r : G,
  let T := univ.filter fun x => d L x = 2
  let adj := fun a b => ∃ i ∈ L, edge i a b
  let D := fun a => a ∈ P L ∧ a ∉ T ∧ ∀ b ∈ T, ¬adj a b
  let B := fun a => a ∈ P L ∧ a ∉ T ∧ ¬D a
  link C → (∀ x, d C x = 0 ∨ d C x = 2) → C ⊆ L →
  (∀ x ∈ P L, x ∉ P C → d L x = 3 ∧ ∀ i y, edge i x y → y ∈ P C) →
  r ∈ T → 8 ≤ T.card →
  (∀ a b, D a → adj a b → B b) →
  ∃ A : Finset E, ∃ z ∈ T, A ⊆ L ∧ link A ∧ r ≠ z ∧ d A r = 1 ∧ d A z = 1 ∧
    (∀ x, x ≠ r → x ≠ z → d A x = 0 ∨ d A x = 2) ∧ T ⊆ P A ∧
    L ⊆ univ.filter fun i => ∃ p ∈ P A, I p i

/-- Alternatively, every B point has two distinct D neighbors and the edges joining
D points form a perfect matching on D. Here N counts only D neighbors. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (S : Set G) [Fintype (Vertex G S)],
  let E := Vertex G S
  ∀ I : G → E → Prop, I = (fun x v => (⟨v.1, Quotient.mk _ x⟩ : E) = v) →
  let d := fun (B : Finset E) x => (B.filter (I x)).card
  let P := fun B => univ.filter fun x => 0 < d B x
  let link := fun (B : Finset E) => ∀ f : G → ZMod 2,
    (∀ i ∈ B, ∀ x y, I x i → I y i → f x = f y) → ∀ x ∈ P B, ∀ y ∈ P B, f x = f y
  let edge := fun i x y => I x i ∧ I y i ∧ x ≠ y
  Nat.card S = 3 → (∀ s : S, orderOf (s:G) = 2) →
  (∀ f : E → ZMod 2, (fun p => ∑ i ∈ univ.filter (I p), f i) = 0 → f ≠ 0 →
    8 ≤ (univ.filter fun i => f i = 1).card) →
  ∀ C L : Finset E, ∀ r : G,
  let T := univ.filter fun x => d L x = 2
  let adj := fun a b => ∃ i ∈ L, edge i a b
  let D := fun a => a ∈ P L ∧ a ∉ T ∧ ∀ b ∈ T, ¬adj a b
  let B := fun a => a ∈ P L ∧ a ∉ T ∧ ¬D a
  let N := fun b => {a | D a ∧ adj a b}
  link C → (∀ x, d C x = 0 ∨ d C x = 2) → C ⊆ L →
  (∀ x ∈ P L, x ∉ P C → d L x = 3 ∧ ∀ i y, edge i x y → y ∈ P C) →
  r ∈ T → 8 ≤ T.card →
  ((∀ b, B b → (N b).Nontrivial) ∧ (∀ b, D b → ∃! a, a ∈ N b)) →
  ∃ A : Finset E, ∃ z ∈ T, A ⊆ L ∧ link A ∧ r ≠ z ∧ d A r = 1 ∧ d A z = 1 ∧
    (∀ x, x ≠ r → x ≠ z → d A x = 0 ∨ d A x = 2) ∧ T ⊆ P A ∧
    L ⊆ univ.filter fun i => ∃ p ∈ P A, I p i

/-- The residual terminal problem, excluding both configurations. -/
def H4 : Prop :=
  ∀ (G:Type) [Group G] [Fintype G] (S:Set G) [Fintype (Vertex G S)],
  let E := Vertex G S
  ∀ I:G → E → Prop, I=(fun x v => (⟨v.1, Quotient.mk _ x⟩:E)=v) →
  let d := fun (B:Finset E) x => (B.filter (I x)).card
  let P := fun B => univ.filter fun x => 0<d B x
  let link := fun (B:Finset E) => ∀ f:G → ZMod 2,
    (∀ i∈B, ∀ x y, I x i → I y i → f x=f y) → ∀ x∈P B, ∀ y∈P B, f x=f y
  let edge := fun i x y => I x i ∧ I y i ∧ x≠y
  Nat.card S=3 → (∀ s:S, orderOf (s:G)=2) →
  (gGraph G S).Connected → IsVertexTransitive (gGraph G S) → Subgroup.closure S=⊤ →
  (¬ Group.IsNilpotent G) →
  (¬∃ l:List G, l.Nodup ∧ l.IsChain (fun x y => ∃ c∈S, y=c*x) ∧ ∀ x, x∈l) →
  (∀ a b:S, a≠b → ¬(Commute (a:G) b ∨ ((a:G)*b)^3=1)) →
  (¬∃ a b c:S, a≠b ∧ a≠c ∧ b≠c ∧ (∀ t:S, t=a ∨ t=b ∨ t=c) ∧
    let x:G := a
    let y:G := b
    let z:G := c
    let Z := fun t:G => Subgroup.zpowers t
    let H := Z x⊔Z z
    let R := Z (y*x)
    (Group.IsNilpotent ↥(Z (x*y)⊔Z (x*z)) ∨
     (H:Set G)*(R:Set G)=Set.univ ∨ z∈Subgroup.normalizer (R:Set G) ∨
     y∈Subgroup.normalizer (H:Set G) ∨ (Disjoint H (Z (x*y)) ∧ H.index≤orderOf (x*y)+1) ∨
     (∃ K:Subgroup G, K.Normal ∧ IsMulCommutative K ∧ x∈K) ∨ IsMulCommutative (commutator G))) →
  (∀ f:E → ZMod 2, (fun p => ∑ i∈univ.filter (I p), f i)=0 → f≠0 →
    8≤(univ.filter fun i => f i=1).card) →
  ∀ C L:Finset E, ∀ r:G,
  let T := univ.filter fun x => d L x=2
  let adj := fun a b => ∃ i∈L, edge i a b
  let D := fun a => a∈P L ∧ a∉T ∧ ∀ b∈T, ¬adj a b
  let B := fun a => a∈P L ∧ a∉T ∧ ¬D a
  let N := fun b => {a | D a ∧ adj a b}
  link C → (∀ x, d C x=0 ∨ d C x=2) → C⊆L →
  (∀ x∈P L, x∉P C → d L x=3 ∧ ∀ i y, edge i x y → y∈P C) →
  r∈T → 8≤T.card →
  (¬∀ a b, D a → adj a b → B b) →
  ¬((∀ b, B b → (N b).Nontrivial) ∧ (∀ b, D b → ∃! a, a∈N b)) →
  ∃ A:Finset E, ∃ z∈T, A⊆L ∧ link A ∧ r≠z ∧ d A r=1 ∧ d A z=1 ∧
    (∀ x, x≠r → x≠z → d A x=0 ∨ d A x=2) ∧ T⊆P A ∧
    L⊆univ.filter fun i => ∃ p∈P A, I p i

theorem main : H1 → H2 → H3 → H4 → OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro reduce apart paired rest G grp fin S hc vt three ord gen nilp pair even path last
  let _ := Fintype.ofFinite G
  have := finite_vertex (G:=G) (S:=S)
  let _ := Fintype.ofFinite (Vertex G S)
  let I := fun (x : G) (v : Vertex G S) => (⟨v.1, Quotient.mk _ x⟩ : Vertex G S) = v
  apply reduce G S I rfl three ord hc gen pair
  · rintro ⟨a,b,c,ab,ac,bc,all,h⟩
    apply last
    refine ⟨a,b,c,ab,ac,bc,all,?_⟩
    exact h.elim (fun q => .inr (.inl q)) (fun q => .inr (.inr (.inr (.inr (.inl q)))))
  intro girth C L r
  dsimp only
  intro link flat sub off root many
  by_contra no
  apply no
  refine rest G S I rfl three ord hc vt gen nilp path pair ?_ girth C L r link flat sub off root many ?_ ?_
  · rintro ⟨a,b,c,ab,ac,bc,all,h⟩
    exact h.elim (fun q => even ⟨a,b,c,ab,ac,all,q⟩)
      (fun q => last ⟨a,b,c,ab,ac,bc,all,q⟩)
  · exact fun sep => no (apart G S I rfl three ord girth C L r link flat sub off root many sep)
  exact fun hp => no (paired G S I rfl three ord girth C L r link flat sub off root many hp)

end OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1
