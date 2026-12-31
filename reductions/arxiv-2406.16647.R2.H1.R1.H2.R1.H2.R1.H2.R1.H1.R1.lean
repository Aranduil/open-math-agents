import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths

namespace OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
open Set Topology OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1

theorem modelComparison (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    let P := EuclideanSpace ℝ (Fin 2)
    let centre := fun i : ℕ => (!₂[3 * (i : ℝ), 0] : P)
    let mirror := fun u : P => (!₂[u 0, -u 1] : P)
    let base := fun n : ℕ => {p : OnePoint P | ∀ i < n, ∀ x : P, p = x → 1 ≤ dist x (centre i)}
    let glue := fun (a b n : ℕ) (x y : base n) =>
      (∃ i < a, ∃ u : P, ‖u‖ = 1 ∧ x.1 = ((centre (2*i) + u : P) : OnePoint P) ∧
          y.1 = ((centre (2*i+1) + mirror u : P) : OnePoint P)) ∨
      (∃ i < b, ∃ u : P, ‖u‖ = 1 ∧ x.1 = ((centre (2*a+i) + u : P) : OnePoint P) ∧
          y.1 = ((centre (2*a+i) - u : P) : OnePoint P))
    ∃ r : Prop, r ↔ ∃ a b c i j k : ℕ,
      Nonempty (X ≃ₜ Quot (glue a b (2*a+b+c))) ∧ Nonempty (Y ≃ₜ Quot (glue i j (2*i+j+k))) ∧
      a ≤ i ∧ b ≤ j ∧ 4*a+2*b+c < 4*i+2*j+k := by
  intro P centre mirror base glue
  exact ⟨_,Iff.rfl⟩

theorem admissibleMaps (α β : Type) :
    let D := ↥(finiteIncidences α β).exists.choose
    let R := Σ S : Type, TopologicalSpace S × Set S × Set S × (Set S → D) × (S → Set α) × Set S × (S → α)
    let P := EuclideanSpace ℝ (Fin 2)
    let F := fun (T : Type) [TopologicalSpace T] =>
      {x : T | ¬ ∃ A : Set T, IsOpen A ∧ x ∈ A ∧ Nonempty (A ≃ₜ Metric.ball (0 : P) 1)}
    ∃ ok : D → R → Prop, ∀ G m, ok G m ↔
      let S := m.1
      letI : TopologicalSpace S := m.2.1
      let U := m.2.2.1
      let N := m.2.2.2.1
      let A := m.2.2.2.2.1
      let b := m.2.2.2.2.2.1
      let V := m.2.2.2.2.2.2.1
      let f := m.2.2.2.2.2.2.2
      let B := fun A : Set S => Subtype.val '' F A
      let d := fun A : Set S => closure A \ A
      let C := (cellsOn S).exists.choose U N
      let cuffs := (connectedComponentIn (F S)) '' F S
      let closed := fun A : Set S => Nonempty (Metric.closedBall (0 : P) 1 ≃ₜ A)
      let ends := fun L : Set S => {x | ∃ y : S, ∃ g : unitInterval ≃ₜ L, (g 0).1 = x ∧ (g 1).1 = y}
      let cyclic := fun (T : Set S) (x y z t : S) =>
        ∃ (g : Circle ≃ₜ T) (i j k l : ℝ), i ≤ j ∧ j ≤ k ∧ k ≤ l ∧ l ≤ i + 2 * Real.pi ∧
          (g (Circle.exp i)).1 = x ∧ (g (Circle.exp j)).1 = y ∧
          (g (Circle.exp k)).1 = z ∧ (g (Circle.exp l)).1 = t
      let plus := fun n v => v ∈ b n ∨ (n ∈ V ∧ v = f n)
      (CompactSpace S ∧ T2Space S ∧ ∀ x : S, ∃ X : Set S, ∃ Y : Set (EuclideanHalfSpace 2),
        IsOpen X ∧ IsOpen Y ∧ x ∈ X ∧ Nonempty (X ≃ₜ Y)) ∧ ConnectedSpace S ∧
      IsClosed U ∧ N ⊆ U ∧ N.Finite ∧ C.Finite ∧
      (∀ c ∈ C, closed (closure c) ∧ d c ⊆ B (closure c) ∧ (d c).Finite ∧ (d c).ncard ≤ 3) ∧
      F S ⊆ U ∧
      (∀ c ∈ C, (c ∩ F S).Nonempty → (d c).ncard = 2 ∧ (d c).Finite ∧
        Nonempty (unitInterval ≃ₜ (closure c ∩ F S : Set S)) ∧ ends (closure c ∩ F S) = d c) ∧
      (∀ c ∈ C, (subIncidence α β).exists.choose (A c) G) ∧
      (∀ n ∈ N ∩ F S, b n ⊆ G.1.1) ∧ V ⊆ N ∧ (∀ n ∈ V, f n ∈ G.1.1) ∧ InjOn f V ∧
      (∀ v ∈ G.1.1, ∃ c ∈ C, v ∈ (A c).1.1) ∧ (∀ e ∈ G.1.2.1, ∃ c ∈ C, e ∈ (A c).1.2.1) ∧
      (∀ c ∈ C, ∀ e ∈ C, c ≠ e → Disjoint (A c).1.2.1 (A e).1.2.1) ∧
      (∀ c ∈ C, ∀ n ∈ d c ∩ V, f n ∈ (A c).1.1) ∧ (∀ n ∈ V ∩ F S, f n ∉ b n) ∧
      (∀ c ∈ C, (c ∩ F S).Nonempty → ∀ n ∈ d c, b n ⊆ (A c).1.1) ∧
      (∀ T ∈ cuffs, ∀ L ∈ cuffs, T ≠ L → ∀ x ∈ N ∩ T, ∀ y ∈ N ∩ L, Disjoint (b x) (b y)) ∧
      (∀ T ∈ cuffs, ∀ x ∈ N ∩ T, ∀ y ∈ V, y ∉ T → f y ∉ b x) ∧
      (∀ c ∈ C, ¬(c ∩ F S).Nonempty → ∀ v ∈ (A c).1.1,
        (∃ e ∈ C, e ≠ c ∧ v ∈ (A e).1.1) → v ∈ f '' (d c ∩ V)) ∧
      (∀ c ∈ C, (c ∩ F S).Nonempty → ∀ v ∈ (A c).1.1,
        (∃ e ∈ C, e ≠ c ∧ v ∈ (A e).1.1) → ∃ n ∈ d c, plus n v) ∧
      ∀ T ∈ cuffs, ∀ x ∈ N ∩ T, ∀ y ∈ N ∩ T, ∀ z ∈ N ∩ T, ∀ t ∈ N ∩ T,
        cyclic T x y z t → ∀ v, plus x v → plus z v → plus y v ∨ plus t v := by
  intro D R P F
  exact ⟨_,fun _ _ => Iff.rfl⟩

theorem warpsOn (α β : Type) :
    let D := ↥(finiteIncidences α β).exists.choose
    let R := Σ S : Type, TopologicalSpace S × Set S × Set S × (Set S → D) × (S → Set α) × Set S × (S → α)
    let sk := fun A : D => ({
      Adj := fun x y => x ≠ y ∧ ∃ e, A.1.2.2 e x ∧ A.1.2.2 e y
      symm := ⟨fun _ _ ⟨h,e,hx,hy⟩ => ⟨h.symm,e,hy,hx⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ } : SimpleGraph α)
    let path := fun (K : SimpleGraph α) (X Y : Set α) =>
      {p : Σ x y, K.Walk x y // p.2.2.IsPath ∧ p.1 ∈ X ∧ p.2.1 ∈ Y}
    ∃ r : (m : R) → Set m.1 → ℕ, ∀ m T, r m T =
      let S := m.1
      letI : TopologicalSpace S := m.2.1
      let U := m.2.2.1
      let N := m.2.2.2.1
      let A := m.2.2.2.2.1
      let b := m.2.2.2.2.2.1
      let V := m.2.2.2.2.2.2.1
      let f := m.2.2.2.2.2.2.2
      let B := fun n => {v | v ∈ b n ∨ (n ∈ V ∧ v = f n)}
      let d := fun A : Set S => closure A \ A
      let C := (cellsOn S).exists.choose U N
      let le := fun (c : Set S) (p : ℕ) => ∀ x ∈ d c, ∀ y ∈ d c, x ≠ y →
        (b x).ncard ≤ p ∧ (b y).ncard ≤ p ∧
        ((B x).ncard = p+1 → (B y).ncard = p+1 →
          ∀ L : Fin (p+1) → path (sk (A c)) (B x) (B y),
            (Pairwise fun i j => Disjoint {z | z ∈ (L i).1.2.2.support} {z | z ∈ (L j).1.2.2.support}) →
            ∃ i, (L i).1.1 = f x ∧ (L i).1.2.1 = f y)
      sSup {p | ∃ c ∈ C, (c ∩ T).Nonempty ∧ p = sInf {k | le c k}} := by
  intro D R sk path
  exact ⟨_,fun _ _ => rfl⟩

theorem centralMaps (α β : Type) :
    let D := ↥(finiteIncidences α β).exists.choose
    let R := Σ S : Type, TopologicalSpace S × Set S × Set S × (Set S → D) × (S → Set α) × Set S × (S → α)
    ∃ central : R → Set (D × D) → Prop, ∀ m T, central m T ↔
      letI : TopologicalSpace m.1 := m.2.1
      ∀ c ∈ (cellsOn m.1).exists.choose m.2.2.1 m.2.2.2.1,
        ∃ A, (m.2.2.2.2.1 c, A) ∈ T := by
  intro D R
  exact ⟨_,fun _ _ => Iff.rfl⟩

theorem cuffSets (S : Type) [TopologicalSpace S] :
    let F := {x : S | ¬ ∃ A : Set S, IsOpen A ∧ x ∈ A ∧
        Nonempty (A ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)}
    ∃ T : Set (Set S), T = (connectedComponentIn F) '' F :=
  ⟨_, rfl⟩

open Classical in
theorem surfaceWarp (α β : Type) :
    let D := ↥(finiteIncidences α β).exists.choose
    let R := Σ S : Type, TopologicalSpace S × Set S × Set S × (Set S → D) × (S → Set α) × Set S × (S → α)
    ∃ w : R → ℕ, ∀ m, w m =
      letI : TopologicalSpace m.1 := m.2.1
      let C := (cuffSets m.1).choose
      if C.Nonempty then max 1 (sSup {p | ∃ T ∈ C, p = (warpsOn α β).choose m T}) else 1 := by
  intro D R
  exact ⟨_,fun _ => rfl⟩

theorem rankingOn (α β : Type) :
    let D := ↥(finiteIncidences α β).exists.choose
    let R := Σ S : Type, TopologicalSpace S × Set S × Set S × (Set S → D) × (S → Set α) × Set S × (S → α)
    ∃ t : R → Fin 6 → ℕ, ∀ m i, t m i =
      let S := m.1
      letI : TopologicalSpace S := m.2.1
      let F := {x : S | ¬ ∃ A : Set S, IsOpen A ∧ x ∈ A ∧
        Nonempty (A ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)}
      let N := m.2.2.2.1
      let C := (cellsOn S).exists.choose m.2.2.1 N
      if i.1 < 4 then {c ∈ C | ¬(c ∩ F).Nonempty ∧ (closure c \ c).ncard = 3 - i.1}.ncard
      else if i.1 = 4 then (N \ F).ncard else (N ∩ F).ncard := by
  intro D R
  exact ⟨_,fun _ _ => rfl⟩

theorem simplerMaps (α β : Type) :
    let D := ↥(finiteIncidences α β).exists.choose
    let R := Σ S : Type, TopologicalSpace S × Set S × Set S × (Set S → D) × (S → Set α) × Set S × (S → α)
    let w := (surfaceWarp α β).choose
    let a := (warpsOn α β).choose
    ∃ r : R → R → Prop, ∀ m n, r m n ↔
      letI : TopologicalSpace m.1 := m.2.1
      letI : TopologicalSpace n.1 := n.2.1
      let C := (cuffSets m.1).choose
      ((modelComparison m.1 n.1).choose ∧ w m ≤ w n) ∨
        ∃ f : m.1 ≃ₜ n.1, (∀ T ∈ C, a m T ≤ a n (f '' T)) ∧ ∃ T ∈ C, a m T < a n (f '' T) := by
  intro D R w a
  exact ⟨_,fun _ _ => Iff.rfl⟩

theorem resemblesMaps (α β : Type) :
    let D := ↥(finiteIncidences α β).exists.choose
    let R := Σ S : Type, TopologicalSpace S × Set S × Set S × (Set S → D) × (S → Set α) × Set S × (S → α)
    let a := (warpsOn α β).choose
    ∃ r : R → R → Prop, ∀ m n, r m n ↔
      letI : TopologicalSpace m.1 := m.2.1
      letI : TopologicalSpace n.1 := n.2.1
      ∃ f : m.1 ≃ₜ n.1, ∀ T ∈ (cuffSets m.1).choose, a m T = a n (f '' T) := by
  intro D R a
  exact ⟨_,fun _ _ => Iff.rfl⟩

theorem trueMaps (α β : Type) :
    let D := ↥(finiteIncidences α β).exists.choose
    let R := Σ S : Type, TopologicalSpace S × Set S × Set S × (Set S → D) × (S → Set α) × Set S × (S → α)
    let valid := (admissibleMaps α β).choose
    let central := (centralMaps α β).choose
    let rank := (rankingOn α β).choose
    ∃ r : D → R → Set (D × D) → Prop, ∀ G m T, r G m T ↔
      central m T ∧ (∀ n, valid G n → central n T → ¬(simplerMaps α β).choose n m) ∧
      ∀ n, valid G n → central n T →
        (∃ k : Fin 6, (∀ i < k, rank n i = rank m i) ∧ rank n k < rank m k) →
        ¬(resemblesMaps α β).choose n m := by
  intro D R valid central rank
  exact ⟨_,fun _ _ _ => Iff.rfl⟩

theorem redundantMaps (α β : Type) :
    let D := ↥(finiteIncidences α β).exists.choose
    let R := Σ S : Type, TopologicalSpace S × Set S × Set S × (Set S → D) × (S → Set α) × Set S × (S → α)
    ∃ r : D → R → Set (D × D) → ℕ → ℕ → Prop, ∀ G m T θ z, r G m T θ z ↔
      z < θ ∧ ∀ Z ⊆ G.1.1, Z.ncard ≤ z → ∀ n,
        (admissibleMaps α β).choose ((dropVertices α β).exists.choose G Z) n →
        (centralMaps α β).choose n ((quotientsOn α β).exists.choose G T Z) →
        ¬(simplerMaps α β).choose n m := by
  intro D R
  exact ⟨_,fun _ _ _ _ _ => Iff.rfl⟩

theorem regularMaps (α β : Type) :
    let D := ↥(finiteIncidences α β).exists.choose
    let R := Σ S : Type, TopologicalSpace S × Set S × Set S × (Set S → D) × (S → Set α) × Set S × (S → α)
    ∃ s : D → R → Set (D × D) → ℕ → ℕ → ℕ → ℕ → Prop, ∀ G m T θ p r t, s G m T θ p r t ↔
      (admissibleMaps α β).choose G m ∧ (tanglesOn α β).exists.choose G θ T ∧
      (trueMaps α β).choose G m T ∧ (redundantMaps α β).choose G m T θ r ∧
      (surfaceWarp α β).choose m ≤ p ∧ t < θ := by
  intro D R
  exact ⟨_,fun _ _ _ _ _ _ _ => Iff.rfl⟩

theorem graphCondition (α β : Type) :
    let D := ↥(finiteIncidences α β).exists.choose
    ∃ graph : D → Prop, ∀ H, graph H ↔
      ∀ e ∈ H.1.2.1, {v | H.1.2.2 e v}.Nonempty ∧ {v | H.1.2.2 e v}.ncard ≤ 2 := by
  intro D
  exact ⟨_,fun _ => Iff.rfl⟩

theorem controlledBy (α β γ δ : Type) :
    let D := ↥(finiteIncidences α β).exists.choose
    let E := ↥(finiteIncidences γ δ).exists.choose
    ∃ controls : D → Set (D × D) → E → Prop, ∀ G T H, controls G T H ↔
      let K := ({
        Adj := fun x y => x ≠ y ∧ ∃ e, G.1.2.2 e x ∧ G.1.2.2 e y
        symm := ⟨fun _ _ ⟨h,e,hx,hy⟩ => ⟨h.symm,e,hy,hx⟩⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ } : SimpleGraph α)
      let V := H.1.1
      let J := H.1.2.1
      let inc := H.1.2.2
      (graphCondition γ δ).choose H ∧
      ∃ (a : γ → Set α) (b : γ → Set (Sym2 α)) (d : δ → Sym2 α),
        (∀ v ∈ V, (a v).Nonempty ∧ a v ⊆ G.1.1 ∧ b v ⊆ K.edgeSet ∧
          (∀ x y, s(x,y) ∈ b v → x ∈ a v ∧ y ∈ a v) ∧
          ∀ x ∈ a v, ∀ y ∈ a v, Relation.ReflTransGen (fun x y => s(x,y) ∈ b v) x y) ∧
        (∀ u ∈ V, ∀ v ∈ V, u ≠ v → Disjoint (a u) (a v)) ∧
        (∀ e ∈ J, d e ∈ K.edgeSet) ∧ InjOn d J ∧
        (∀ e ∈ J, ∀ u v, u ≠ v → inc e u → inc e v →
          ∃ x ∈ a u, ∃ y ∈ a v, d e = s(x,y)) ∧
        (∀ e ∈ J, ∀ v, {w | inc e w} = {v} →
          ∃ x ∈ a v, ∃ y ∈ a v, d e = s(x,y) ∧ d e ∉ b v) ∧
        ∀ A B, (A,B) ∈ T → (A.1.1 ∩ B.1.1).ncard < V.ncard → ∀ v ∈ V, ¬ a v ⊆ A.1.1 := by
  intro D E
  exact ⟨_,fun _ _ _ => Iff.rfl⟩

theorem drawableOn (S : Type) [TopologicalSpace S] (α β : Type) :
    let D := ↥(finiteIncidences α β).exists.choose
    ∃ draw : D → Prop, ∀ H, draw H ↔
      let V := H.1.1
      let E := H.1.2.1
      let inc := H.1.2.2
      ∃ (f : α → S) (g : β → Set S), InjOn f V ∧
        (∀ e ∈ E, ∀ u v, inc e u → inc e v → u ≠ v →
          ∃ t : unitInterval ≃ₜ g e, (t 0).1 = f u ∧ (t 1).1 = f v) ∧
        (∀ e ∈ E, ∀ v, {w | inc e w} = {v} → Nonempty (Circle ≃ₜ g e) ∧ f v ∈ g e) ∧
        (∀ e ∈ E, ∀ d ∈ E, e ≠ d → g e ∩ g d ⊆ f '' V) ∧
        (∀ e ∈ E, ∀ v ∈ V, f v ∈ g e → inc e v) := by
  intro D
  exact ⟨_,fun _ => Iff.rfl⟩

theorem excludedDrawings :
    ∃ ex : Type → Type → Prop, ∀ γ δ, ex γ δ ↔
      ∀ H : ↥(finiteIncidences γ δ).exists.choose, (graphCondition γ δ).choose H →
        ∃ p q z θ : ℕ, z < θ ∧ ∀ α β : Type,
          let D := ↥(finiteIncidences α β).exists.choose
          let R := Σ S : Type, TopologicalSpace S × Set S × Set S × (Set S → D) × (S → Set α) × Set S × (S → α)
          ∀ (G : D) (k : ℕ) (T : Set (D × D)), (tanglesOn α β).exists.choose G k T → θ ≤ k →
          (controlledBy α β γ δ).choose G T H ∨
          ∃ Z ⊆ G.1.1, Z.ncard ≤ z ∧ ∃ m : R,
            letI : TopologicalSpace m.1 := m.2.1
            let G' := (dropVertices α β).exists.choose G Z
            let T' := (quotientsOn α β).exists.choose G T Z
            (admissibleMaps α β).choose G' m ∧ (surfaceWarp α β).choose m ≤ p ∧
            (cuffSets m.1).choose.encard ≤ q ∧ ¬(drawableOn m.1 γ δ).choose H ∧
            (trueMaps α β).choose G' m T' ∧
            (redundantMaps α β).choose G' m T' (k-Z.ncard) (2*p+7) := by
  exact ⟨_,fun _ _ => Iff.rfl⟩

theorem regularMap82 (α β : Type) :
    let D := ↥(finiteIncidences α β).exists.choose
    let R := Σ S : Type, TopologicalSpace S × Set S × Set S × (Set S → D) × (S → Set α) × Set S × (S → α)
    ∃ rule : Prop, rule ↔ ∀ (G : D) (m : R) (𝒯 : Set (D × D)) (θ p : ℕ),
      (regularMaps α β).choose G m 𝒯 θ p (2 * p + 3) (4 * p + 5) →
      let S := m.1
      letI : TopologicalSpace S := m.2.1
      let U := m.2.2.1
      let N := m.2.2.2.1
      let tilde := fun W : Set S => closure W \ W
      let C := (cellsOn S).exists.choose U N
      let IsOArc := fun L : Set S => Nonempty (Circle ≃ₜ L)
      (∀ R ∈ ({c : Set S | c.Nonempty ∧ c ⊆ Uᶜ ∧ IsPathConnected c ∧ ∀ d : Set S, d ⊆ Uᶜ → IsPathConnected d → c ⊆ d → d = c}), IsOArc (closure R \ R)) ∧
        ∀ c ∈ C, 2 ≤ (tilde c).ncard := by
  intro D R
  exact ⟨_,Iff.rfl⟩

theorem regularMap83 (α β : Type) :
    let D := ↥(finiteIncidences α β).exists.choose
    let R := Σ S : Type, TopologicalSpace S × Set S × Set S × (Set S → D) × (S → Set α) × Set S × (S → α)
    ∃ rule : Prop, rule ↔ ∀ (G : D) (m : R) (𝒯 : Set (D × D)) (θ p : ℕ),
      (regularMaps α β).choose G m 𝒯 θ p (2 * p + 3) (4 * p + 5) →
      let S := m.1
      letI : TopologicalSpace S := m.2.1
      let U := m.2.2.1
      let N := m.2.2.2.1
      let P := EuclideanSpace ℝ (Fin 2)
      let bd := fun (T : Type) [TopologicalSpace T] => {x : T | ¬ ∃ W : Set T,
        IsOpen W ∧ x ∈ W ∧ Nonempty (W ≃ₜ Metric.ball (0 : P) 1)}
      let discBd := fun W : Set S => Subtype.val '' bd W
      let C := (cellsOn S).exists.choose U N
      let IsClosedDisc := fun W : Set S => Nonempty (Metric.closedBall (0 : P) 1 ≃ₜ W)
      let IsLine := fun L : Set S => Nonempty (unitInterval ≃ₜ L)
      let lineEnds := fun L : Set S => {x | ∃ y : S, ∃ g : unitInterval ≃ₜ L, (g 0).1 = x ∧ (g 1).1 = y}
      ∀ F : Set S, IsLine F → F ∩ U ⊆ N → F ∩ bd S = lineEnds F →
        (F ∩ N).ncard = 2 →
        ∃ Δ : Set S, IsClosedDisc Δ ∧ F ⊆ discBd Δ ∧ discBd Δ ⊆ F ∪ bd S ∧ Δ ∩ N ⊆ F ∧
          {c ∈ C | c ⊆ Δ}.ncard = 1 := by
  intro D R
  exact ⟨_,Iff.rfl⟩

theorem regularMap84 (α β : Type) :
    let D := ↥(finiteIncidences α β).exists.choose
    let R := Σ S : Type, TopologicalSpace S × Set S × Set S × (Set S → D) × (S → Set α) × Set S × (S → α)
    ∃ rule : Prop, rule ↔ ∀ (G : D) (m : R) (𝒯 : Set (D × D)) (θ p : ℕ),
      (regularMaps α β).choose G m 𝒯 θ p (2 * p + 3) (4 * p + 5) →
      let S := m.1
      letI : TopologicalSpace S := m.2.1
      let N := m.2.2.2.1
      let V := m.2.2.2.2.2.2.1
      V = N := by
  intro D R
  exact ⟨_,Iff.rfl⟩

theorem regularMap85 (α β : Type) :
    let D := ↥(finiteIncidences α β).exists.choose
    let R := Σ S : Type, TopologicalSpace S × Set S × Set S × (Set S → D) × (S → Set α) × Set S × (S → α)
    ∃ rule : Prop, rule ↔ ∀ (G : D) (m : R) (𝒯 : Set (D × D)) (θ p : ℕ),
      (regularMaps α β).choose G m 𝒯 θ p (2 * p + 3) (4 * p + 5) →
      let S := m.1
      letI : TopologicalSpace S := m.2.1
      let U := m.2.2.1
      let N := m.2.2.2.1
      let A := m.2.2.2.2.1
      let P := EuclideanSpace ℝ (Fin 2)
      let bd := fun (T : Type) [TopologicalSpace T] => {x : T | ¬ ∃ W : Set T,
        IsOpen W ∧ x ∈ W ∧ Nonempty (W ≃ₜ Metric.ball (0 : P) 1)}
      let discBd := fun W : Set S => Subtype.val '' bd W
      let tilde := fun W : Set S => closure W \ W
      let C := (cellsOn S).exists.choose U N
      let IsClosedDisc := fun W : Set S => Nonempty (Metric.closedBall (0 : P) 1 ≃ₜ W)
      let IsOArc := fun L : Set S => Nonempty (Circle ≃ₜ L)
      ∀ F : Set S, IsOArc F → F ∩ U ⊆ N → (F ∩ N).ncard ≤ 3 →
        ∃ Δ : Set S, IsClosedDisc Δ ∧ discBd Δ = F ∧
          (∃ J B, (J, B) ∈ 𝒯 ∧ J.1.1 = (⋃ c ∈ {c ∈ C | c ⊆ Δ}, (A c).1.1) ∧
            J.1.2.1 = (⋃ c ∈ {c ∈ C | c ⊆ Δ}, (A c).1.2.1)) ∧
          ((Δ ∩ N ⊆ F ∧ {c ∈ C | c ⊆ Δ}.ncard ≤ 1) ∨
            ((F ∩ N).ncard = 3 ∧ ∀ c ∈ C, c ⊆ Δ → (tilde c).ncard = 2)) := by
  intro D R
  exact ⟨_,Iff.rfl⟩

theorem regularMap87 (α β : Type) :
    let D := ↥(finiteIncidences α β).exists.choose
    let R := Σ S : Type, TopologicalSpace S × Set S × Set S × (Set S → D) × (S → Set α) × Set S × (S → α)
    ∃ rule : Prop, rule ↔ ∀ (G : D) (m : R) (𝒯 : Set (D × D)) (θ p : ℕ),
      (regularMaps α β).choose G m 𝒯 θ p (2 * p + 3) (4 * p + 5) →
      let S := m.1
      letI : TopologicalSpace S := m.2.1
      let U := m.2.2.1
      let N := m.2.2.2.1
      let P := EuclideanSpace ℝ (Fin 2)
      let bd := fun (T : Type) [TopologicalSpace T] => {x : T | ¬ ∃ W : Set T,
        IsOpen W ∧ x ∈ W ∧ Nonempty (W ≃ₜ Metric.ball (0 : P) 1)}
      let tilde := fun W : Set S => closure W \ W
      let C := (cellsOn S).exists.choose U N
      let stars := {c ∈ C | ¬ ∃ e ∈ C, e ≠ c ∧ tilde c ⊆ tilde e}
      ∀ n ∈ N, 2 ≤ {c ∈ stars | n ∈ tilde c}.ncard ∧
        ({c ∈ stars | n ∈ tilde c}.ncard = 2 →
          ∀ c ∈ stars, n ∈ tilde c → (tilde c).ncard = 2 → (c ∩ bd S).Nonempty) := by
  intro D R
  exact ⟨_,Iff.rfl⟩

theorem regularMap88 (α β : Type) :
    let D := ↥(finiteIncidences α β).exists.choose
    let R := Σ S : Type, TopologicalSpace S × Set S × Set S × (Set S → D) × (S → Set α) × Set S × (S → α)
    ∃ rule : Prop, rule ↔ ∀ (G : D) (m : R) (𝒯 : Set (D × D)) (θ p : ℕ),
      (regularMaps α β).choose G m 𝒯 θ p (2 * p + 3) (4 * p + 5) →
      let S := m.1
      letI : TopologicalSpace S := m.2.1
      let U := m.2.2.1
      let N := m.2.2.2.1
      let P := EuclideanSpace ℝ (Fin 2)
      let bd := fun (T : Type) [TopologicalSpace T] => {x : T | ¬ ∃ W : Set T,
        IsOpen W ∧ x ∈ W ∧ Nonempty (W ≃ₜ Metric.ball (0 : P) 1)}
      let tilde := fun W : Set S => closure W \ W
      let C := (cellsOn S).exists.choose U N
      ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → tilde c₁ ⊆ tilde c₂ →
        (c₁ ∩ bd S).Nonempty ∧ (tilde c₂).ncard = 3 := by
  intro D R
  exact ⟨_,Iff.rfl⟩

theorem regularMap91 (α β : Type) :
    let D := ↥(finiteIncidences α β).exists.choose
    let R := Σ S : Type, TopologicalSpace S × Set S × Set S × (Set S → D) × (S → Set α) × Set S × (S → α)
    ∃ rule : Prop, rule ↔ ∀ (G : D) (m : R) (𝒯 : Set (D × D)) (θ p : ℕ),
      (regularMaps α β).choose G m 𝒯 θ p (2 * p + 3) (4 * p + 5) →
      let S := m.1
      letI : TopologicalSpace S := m.2.1
      let U := m.2.2.1
      let N := m.2.2.2.1
      let A := m.2.2.2.2.1
      let f := m.2.2.2.2.2.2.2
      let P := EuclideanSpace ℝ (Fin 2)
      let bd := fun (T : Type) [TopologicalSpace T] => {x : T | ¬ ∃ W : Set T,
        IsOpen W ∧ x ∈ W ∧ Nonempty (W ≃ₜ Metric.ball (0 : P) 1)}
      let tilde := fun W : Set S => closure W \ W
      let C := (cellsOn S).exists.choose U N
      let sk := fun H : D => ({
        Adj := fun x y => x ≠ y ∧ ∃ e, H.1.2.2 e x ∧ H.1.2.2 e y
        symm := ⟨fun _ _ ⟨h,e,hx,hy⟩ => ⟨h.symm,e,hy,hx⟩⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ } : SimpleGraph α)
      let path := fun (K : SimpleGraph α) (X Y : Set α) =>
        {p : Σ x y, K.Walk x y // p.2.2.IsPath ∧ p.1 ∈ X ∧ p.2.1 ∈ Y}
      ∀ c₀ ∈ C, ¬ (c₀ ∩ bd S).Nonempty → ∀ n₁ ∈ tilde c₀, ∀ n₂ ∈ tilde c₀, n₁ ≠ n₂ →
        ∃ L : path (sk (A c₀)) {f n₁} {f n₂},
          ∀ z ∈ L.1.2.2.support, z ∈ f '' tilde c₀ →
            z = f n₁ ∨ z = f n₂ := by
  intro D R
  exact ⟨_,Iff.rfl⟩

theorem regularMap98 (α β : Type) :
    let D := ↥(finiteIncidences α β).exists.choose
    let R := Σ S : Type, TopologicalSpace S × Set S × Set S × (Set S → D) × (S → Set α) × Set S × (S → α)
    ∃ rule : Prop, rule ↔ ∀ (G : D) (m : R) (𝒯 : Set (D × D)) (θ p : ℕ),
      (regularMaps α β).choose G m 𝒯 θ p (2 * p + 3) (4 * p + 5) →
      let S := m.1
      letI : TopologicalSpace S := m.2.1
      let U := m.2.2.1
      let N := m.2.2.2.1
      let A := m.2.2.2.2.1
      let b := m.2.2.2.2.2.1
      let f := m.2.2.2.2.2.2.2
      let P := EuclideanSpace ℝ (Fin 2)
      let bd := fun (T : Type) [TopologicalSpace T] => {x : T | ¬ ∃ W : Set T,
        IsOpen W ∧ x ∈ W ∧ Nonempty (W ≃ₜ Metric.ball (0 : P) 1)}
      let tilde := fun W : Set S => closure W \ W
      let C := (cellsOn S).exists.choose U N
      let cuffs := (cuffSets S).choose
      let warpAt := (warpsOn α β).choose m
      let sk := fun H : D => ({
        Adj := fun x y => x ≠ y ∧ ∃ e, H.1.2.2 e x ∧ H.1.2.2 e y
        symm := ⟨fun _ _ ⟨h,e,hx,hy⟩ => ⟨h.symm,e,hy,hx⟩⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ } : SimpleGraph α)
      let path := fun (K : SimpleGraph α) (X Y : Set α) =>
        {p : Σ x y, K.Walk x y // p.2.2.IsPath ∧ p.1 ∈ X ∧ p.2.1 ∈ Y}
      ∀ Θ ∈ cuffs, ∀ c₀ ∈ C, (c₀ ∩ Θ).Nonempty → ∀ n₁ ∈ tilde c₀, ∀ n₂ ∈ tilde c₀, n₁ ≠ n₂ →
        (b n₁).ncard = warpAt Θ ∧ (b n₂).ncard = warpAt Θ ∧
        Disjoint (b n₁) (f '' N) ∧
        Disjoint (b n₂) (f '' N) ∧
        ∃ L : Fin (warpAt Θ) →
            path (sk (A c₀)) (b n₁) (b n₂),
          (Pairwise fun i j ↦ Disjoint {z | z ∈ (L i).1.2.2.support} {z | z ∈ (L j).1.2.2.support}) ∧
          (∀ i, f n₁ ∉ (L i).1.2.2.support ∧ f n₂ ∉ (L i).1.2.2.support) ∧
          ((∃ L₀ : path (sk (A c₀)) {f n₁} {f n₂},
              ∀ i, Disjoint {z | z ∈ L₀.1.2.2.support} {z | z ∈ (L i).1.2.2.support}) ∨
            ∃ c ∈ C, ¬ (c ∩ bd S).Nonempty ∧ (tilde c).ncard = 3 ∧ tilde c₀ ⊆ tilde c) := by
  intro D R
  exact ⟨_,Iff.rfl⟩

theorem regularMap117 (α β : Type) :
    let D := ↥(finiteIncidences α β).exists.choose
    let R := Σ S : Type, TopologicalSpace S × Set S × Set S × (Set S → D) × (S → Set α) × Set S × (S → α)
    ∃ rule : Prop, rule ↔ ∀ (G : D) (m : R) (𝒯 : Set (D × D)) (θ p : ℕ),
      (regularMaps α β).choose G m 𝒯 θ p (2 * p + 4) (6 * p + 8) →
      let S := m.1
      letI : TopologicalSpace S := m.2.1
      let U := m.2.2.1
      let N := m.2.2.2.1
      let A := m.2.2.2.2.1
      let C := (cellsOn S).exists.choose U N
      let other := fun c : Set S => {v | ∃ e ∈ C, e ≠ c ∧ v ∈ (A e).1.1}
      let order := fun X Y : D => (X.1.1 ∩ Y.1.1).ncard
      ∀ c₀ ∈ C, ∀ J B, (J, B) ∈ 𝒯 → (subIncidence α β).exists.choose (A c₀) J →
        order J B ≤ ((A c₀).1.1 ∩ other c₀).ncard →
        order J B = ((A c₀).1.1 ∩ other c₀).ncard := by
  intro D R
  exact ⟨_,Iff.rfl⟩

open Metric
-- Adapted from GraphMinor 89c19b2f, M. Hajiaghayi & M. JafariRaviz, Apache-2.0.
set_option maxHeartbeats 2000000 in
theorem surfaceFacts :
    let P := EuclideanSpace ℝ (Fin 2)
    let centre := fun i : ℕ => (!₂[3 * (i : ℝ), 0] : P)
    let mirror := fun u : P => (!₂[u 0, -u 1] : P)
    let base := fun n : ℕ => {p : OnePoint P | ∀ i < n, ∀ x : P, p = x → 1 ≤ dist x (centre i)}
    ∃ laws : Prop, laws ↔
    ∀ glue : (a b n : ℕ) → base n → base n → Prop,
    (∀ (a b n : ℕ) (x y : base n), glue a b n x y ↔
      (∃ i < a, ∃ u : P, ‖u‖ = 1 ∧ x.1 = ((centre (2*i) + u : P) : OnePoint P) ∧
          y.1 = ((centre (2*i+1) + mirror u : P) : OnePoint P)) ∨
      (∃ i < b, ∃ u : P, ‖u‖ = 1 ∧ x.1 = ((centre (2*a+i) + u : P) : OnePoint P) ∧
          y.1 = ((centre (2*a+i) - u : P) : OnePoint P))) →
    let EuclideanPlane := P
    let ClosedUnitDisc := Metric.closedBall (0 : P) 1
    let OpenUnitDisc := Metric.ball (0 : P) 1
    let ClosedCylinder := Set.Icc (1 : ℝ) 2 ×ˢ (Set.univ : Set Circle)
    let SurfaceModel := fun (a b c : ℕ) => Quot (glue a b (2*a+b+c))
    letI : ∀ a b c : ℕ, TopologicalSpace (SurfaceModel a b c) :=
      fun a b c => inferInstanceAs (TopologicalSpace (Quot (glue a b (2*a+b+c))))
    let componentsIn {S : Type} [TopologicalSpace S] (F : Set S) : Set (Set S) :=
      (connectedComponentIn F) '' F
    let IsInteriorPoint {S : Type} [TopologicalSpace S] (x : S) : Prop :=
      ∃ U : Set S, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ OpenUnitDisc)
    let IsManifoldPoint {S : Type} [TopologicalSpace S] (x : S) : Prop :=
      ∃ (U : Set S) (V : Set (EuclideanHalfSpace 2)),
        IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ Nonempty (U ≃ₜ V)
    let bd (S : Type) [TopologicalSpace S] : Set S :=
      {x : S | ¬ IsInteriorPoint x}
    let IsSurface (S : Type) [TopologicalSpace S] : Prop :=
      CompactSpace S ∧ T2Space S ∧ ∀ x : S, IsManifoldPoint x
    let IsClosedSurface (S : Type) [TopologicalSpace S] : Prop :=
      CompactSpace S ∧ T2Space S ∧ ∀ x : S, IsInteriorPoint x
    let IsCuff {S : Type} [TopologicalSpace S] (C : Set S) : Prop :=
      C ∈ componentsIn (bd S)
    let cuffs (S : Type) [TopologicalSpace S] : Set (Set S) :=
      componentsIn (bd S)
    let IsClosedDisc {S : Type} [TopologicalSpace S] (Δ : Set S) : Prop :=
      Nonempty (ClosedUnitDisc ≃ₜ Δ)
    let discBd {S : Type} [TopologicalSpace S] (Δ : Set S) : Set S :=
      Subtype.val '' (bd Δ)
    let IsOpenDisc {S : Type} [TopologicalSpace S] (Λ : Set S) : Prop :=
      IsOpen Λ ∧ Nonempty (OpenUnitDisc ≃ₜ Λ)
    let IsLine {S : Type} [TopologicalSpace S] (L : Set S) : Prop :=
      Nonempty (unitInterval ≃ₜ L)
    let IsLineWithEnds {S : Type} [TopologicalSpace S] (L : Set S) (u v : S) : Prop :=
      ∃ f : unitInterval ≃ₜ L, (f 0).1 = u ∧ (f 1).1 = v
    let IsOArc {S : Type} [TopologicalSpace S] (F : Set S) : Prop :=
      Nonempty (Circle ≃ₜ F)
    let IsSphere (S : Type) [TopologicalSpace S] : Prop :=
      Nonempty (S ≃ₜ OnePoint EuclideanPlane)
    let IsJordanSplit {S : Type} [TopologicalSpace S] (F A B : Set S) : Prop :=
      A ≠ B ∧ componentsIn (univ \ F) = {A, B} ∧ frontier A = F ∧ frontier B = F
    let PairsCrossOn {S : Type} [TopologicalSpace S] (C : Set S) (a c b d : S) : Prop :=
      a ∈ C ∧ b ∈ C ∧ c ∈ C ∧ d ∈ C ∧
      a ≠ c ∧ b ≠ d ∧ a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d ∧
      connectedComponentIn (C \ {a, c}) b ≠ connectedComponentIn (C \ {a, c}) d
    let IsSimplerThan (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] : Prop :=
      ∃ a b c a' b' c' : ℕ, Nonempty (X ≃ₜ SurfaceModel a b c) ∧ Nonempty (Y ≃ₜ SurfaceModel a' b' c') ∧
        a ≤ a' ∧ b ≤ b' ∧ 4 * a + 2 * b + c < 4 * a' + 2 * b' + c'
    let IsCutting {S' S : Type} [TopologicalSpace S'] [TopologicalSpace S]
        (ψ : S' → S) (F : Set S) : Prop :=
      Continuous ψ ∧ Function.Surjective ψ ∧ InjOn ψ (ψ ⁻¹' Fᶜ) ∧
        (∀ x ∈ F, (ψ ⁻¹' {x}).ncard = 2) ∧ ψ ⁻¹' F ⊆ bd S'
    let spaceComponents (S : Type) [TopologicalSpace S] : Set (Set S) :=
      componentsIn univ
    let CutIsSimpler (S' S : Type) [TopologicalSpace S'] [TopologicalSpace S] : Prop :=
      (spaceComponents S').encard ≤ 2 ∧ ∀ C ∈ spaceComponents S', IsSimplerThan C S
    let CutHasDisc (S' : Type) [TopologicalSpace S'] : Prop :=
      ∃ C₁ C₂ : Set S', C₁ ≠ C₂ ∧ spaceComponents S' = {C₁, C₂} ∧ IsClosedDisc C₁
    let CutHasCopy (S' S X : Type) [TopologicalSpace S'] [TopologicalSpace S]
        [TopologicalSpace X] : Prop :=
      ∃ C₁ C₂ : Set S', C₁ ≠ C₂ ∧ spaceComponents S' = {C₁, C₂} ∧
        Nonempty (C₁ ≃ₜ X) ∧ Nonempty (C₂ ≃ₜ S)
    let LiftPair {S S' : Type} [TopologicalSpace S] [TopologicalSpace S'] (ψ : S' → S) (Z : Set S) (u v : S) (X Y : Set S') : Prop :=
      ∃ x0 x1 y0 y1, IsLineWithEnds X x0 x1 ∧ IsLineWithEnds Y y0 y1 ∧ Disjoint X Y ∧ X ∪ Y = ψ ⁻¹' Z ∧ BijOn ψ X Z ∧
        BijOn ψ Y Z ∧ ψ x0 = u ∧ ψ y0 = u ∧ ψ x1 = v ∧ ψ y1 = v
    let discInt {S : Type} [TopologicalSpace S] (D : Set S) : Set S := D \ discBd D
    let inner (F : Set ℂ) : Set ℂ := {z | z ∉ F ∧ Bornology.IsBounded (connectedComponentIn Fᶜ z)}
    let closedInner (F : Set ℂ) : Set ℂ := inner F ∪ F
    let BdMatch (F F' : Set ℂ) (h k : ℂ → ℂ) : Prop :=
      MapsTo h F F' ∧ MapsTo k F' F ∧ LeftInvOn k h F ∧ RightInvOn k h F' ∧
        ContinuousOn h F ∧ ContinuousOn k F'
    let ClassificationStatement : Prop :=
      ∀ (S : Type) [TopologicalSpace S], IsSurface S → ConnectedSpace S →
        ∃ a b c : ℕ, Nonempty (S ≃ₜ SurfaceModel a b c)
    let CutIArcStatement : Prop :=
      ∀ (S : Type) [TopologicalSpace S] (F : Set S) (s t : S), IsSurface S → ConnectedSpace S →
        s ≠ t → F ∩ bd S = {s, t} → IsLineWithEnds F s t →
        ∃ (S' : Type) (_ : TopologicalSpace S') (ψ : S' → S), IsSurface S' ∧ IsCutting ψ F ∧
          (connectedComponentIn (bd S) s ≠ connectedComponentIn (bd S) t →
            ConnectedSpace S' ∧ ∃ a b c : ℕ, Nonempty (S ≃ₜ SurfaceModel a b (c + 1)) ∧
              Nonempty (S' ≃ₜ SurfaceModel a b c)) ∧
          (connectedComponentIn (bd S) s = connectedComponentIn (bd S) t →
            CutIsSimpler S' S ∨ CutHasCopy S' S ClosedUnitDisc) ∧
          ∃ X Y : Set S', Disjoint X Y ∧ X ∪ Y = ψ ⁻¹' F ∧ IsLine X ∧ IsLine Y ∧
            BijOn ψ X F ∧ BijOn ψ Y F
    let CutOArcStatement : Prop :=
      ∀ (S : Type) [TopologicalSpace S] (F : Set S), IsSurface S → ConnectedSpace S →
        IsOArc F → Disjoint F (bd S) →
        ∃ (S' : Type) (_ : TopologicalSpace S') (ψ : S' → S), IsSurface S' ∧ IsCutting ψ F ∧
          (CutIsSimpler S' S ∨ CutHasCopy S' S ClosedCylinder ∨ CutHasDisc S') ∧
          ((∃ X Y : Set S', Disjoint X Y ∧ X ∪ Y = ψ ⁻¹' F ∧ IsOArc X ∧ IsOArc Y ∧
            BijOn ψ X F ∧ BijOn ψ Y F) ∨ IsOArc (ψ ⁻¹' F))
    let ModelCriterionStatement : Prop :=
      (∀ a b c : ℕ, IsSurface (SurfaceModel a b c) ∧ ConnectedSpace (SurfaceModel a b c)) ∧
      ∀ a b c a' b' c' : ℕ, Nonempty (SurfaceModel a b c ≃ₜ SurfaceModel a' b' c') ↔
        c = c' ∧ 2 * a + b = 2 * a' + b' ∧ (b = 0 ↔ b' = 0)
    let OpenDiscStatement : Prop :=
      ∀ (S : Type) [TopologicalSpace S] (Y : Set S), IsClosedSurface S → ConnectedSpace S →
        IsConnected Y → IsOpen Y →
        (∀ F : Set S, F ⊆ Y → IsOArc F → ∃ Δ : Set S, Δ ⊆ Y ∧ IsClosedDisc Δ ∧ discBd Δ = F) →
        (IsSphere S ∧ Y = univ) ∨ IsOpenDisc Y
    let CuffStatement : Prop :=
      ∀ (S : Type) [TopologicalSpace S], IsSurface S →
        IsClosed (bd S) ∧ (cuffs S).Finite ∧ ∀ C ∈ cuffs S, IsOArc C
    let PasteDiscStatement : Prop :=
      ∀ (S : Type) [TopologicalSpace S] (C : Set S), IsSurface S → IsCuff C →
        ∃ (S' : Type) (_ : TopologicalSpace S') (ι : S → S') (Δ : Set S'),
          IsSurface S' ∧ IsClosedEmbedding ι ∧ IsClosedDisc Δ ∧ range ι ∪ Δ = univ ∧
          range ι ∩ Δ = ι '' C ∧ discBd Δ = ι '' C ∧ bd S' = ι '' (bd S \ C)
    let DiscCrossingStatement : Prop :=
      ∀ {S : Type} [TopologicalSpace S] (D A B : Set S) (a c b d : S),
        IsClosedDisc D → A ⊆ D → B ⊆ D → IsCompact A → IsCompact B →
        IsConnected A → IsConnected B → a ∈ A → c ∈ A → b ∈ B → d ∈ B →
        PairsCrossOn (discBd D) a c b d → (A ∩ B).Nonempty
    let DiscIArcStatement : Prop :=
      ∀ {S : Type} [TopologicalSpace S] (D F : Set S) (s t : S), IsClosedDisc D → F ⊆ D →
        s ≠ t → IsLineWithEnds F s t → F ∩ discBd D = {s, t} →
        ∃ A₁ A₂ Δ₁ Δ₂ : Set S, A₁ ≠ A₂ ∧ componentsIn (discBd D \ {s, t}) = {A₁, A₂} ∧
          IsClosedDisc Δ₁ ∧ IsClosedDisc Δ₂ ∧ Δ₁ ∪ Δ₂ = D ∧ Δ₁ ∩ Δ₂ = F ∧
          discBd Δ₁ = A₁ ∪ F ∧ discBd Δ₂ = A₂ ∪ F ∧
          componentsIn (D \ F) = {Δ₁ \ F, Δ₂ \ F}
    (ClassificationStatement) ∧
    (∀ {S : Type} [TopologicalSpace S] [ConnectedSpace S] (hS : IsSurface S) {Λ : Set S} (hΛ : IsOpenDisc Λ) (hbd : Disjoint (closure Λ) (bd S))
        (hF : IsOArc (closure Λ \ Λ)) (hout : ∀ x ∈ closure Λ \ Λ, x ∈ closure (closure Λ)ᶜ),
        IsClosedDisc (closure Λ) ∧ discBd (closure Λ) = closure Λ \ Λ) ∧
    (CutIArcStatement) ∧
    (CutOArcStatement) ∧
    (ModelCriterionStatement) ∧
    (Nonempty (SurfaceModel 0 0 2 ≃ₜ ClosedCylinder)) ∧
    (Nonempty (SurfaceModel 0 0 1 ≃ₜ ClosedUnitDisc)) ∧
    (OpenDiscStatement) ∧
    (∀ {S S' : Type} [TopologicalSpace S] [TopologicalSpace S'] (hS : IsSurface S) {C : Set S} (hC : IsCuff C) {ι : S → S'} {Δ : Set S'}
        (hS' : IsSurface S') (hι : IsClosedEmbedding ι) (hΔ : IsClosedDisc Δ) (hu : range ι ∪ Δ = univ) (hm : range ι ∩ Δ = ι '' C) (hb : discBd Δ = ι '' C)
        {a b c : ℕ} (e : S ≃ₜ SurfaceModel a b c),
        0 < c ∧ Nonempty (S' ≃ₜ SurfaceModel a b (c - 1))) ∧
    (∀ {S₁ : Type} [TopologicalSpace S₁] [T2Space S₁] (hS : IsSurface S₁) [ConnectedSpace S₁] {F : Set S₁} (hO : IsOArc F) (hd : Disjoint F (bd S₁)),
        ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (ψ : Y → S₁), IsSurface Y ∧ IsCutting ψ F ∧
          ((∃ X X', Disjoint X X' ∧ X ∪ X' = ψ ⁻¹' F ∧ IsOArc X ∧ IsOArc X' ∧ BijOn ψ X F ∧ BijOn ψ X' F) ∨ IsOArc (ψ ⁻¹' F)) ∧
          ∃ Z₁ Z₂ u c X₁ Y₁ X₂ Y₂, LiftPair ψ Z₁ u c X₁ Y₁ ∧ LiftPair ψ Z₂ c u X₂ Y₂ ∧ Z₁ ∩ Z₂ = {u, c} ∧ Z₁ ∪ Z₂ = F ∧ u ≠ c ∧
            (ψ ⁻¹' {u}).encard ≤ 2 ∧ (ψ ⁻¹' {c}).encard ≤ 2) ∧
    (∀ {R : Type} [TopologicalSpace R] (hR : IsSurface R) {E : Set R} (hE : IsClosedDisc E) (hint : ∀ x ∈ discBd E, IsInteriorPoint x),
        IsClosed (discInt E)ᶜ ∧ IsSurface ↥(discInt E)ᶜ ∧ bd ↥(discInt E)ᶜ = Subtype.val ⁻¹' (bd R ∪ discBd E)) ∧
    (∀ {S : Type} [TopologicalSpace S] [T2Space S] {Δ Δ' : Set S} (hΔ : IsClosedDisc Δ) (hΔ' : IsClosedDisc Δ')
        (hin : Δ ⊆ Δ' \ discBd Δ') (p : Circle ≃ₜ discBd Δ),
        ∃ (c : ℂ → S) (c' : S → ℂ), ContinuousOn c (closedBall 0 2) ∧ ContinuousOn c' Δ' ∧
          MapsTo c (closedBall 0 2) Δ' ∧ MapsTo c' Δ' (closedBall 0 2) ∧
          LeftInvOn c' c (closedBall 0 2) ∧ RightInvOn c' c Δ' ∧ c '' closedBall 0 1 = Δ ∧
          c '' sphere 0 2 = discBd Δ' ∧ ∀ w : Circle, c w = (p w).1) ∧
    (∀ {S : Type} [TopologicalSpace S] [T2Space S] (hman : ∀ x : S, IsManifoldPoint x) {Δ W : Set S}
        (hΔ : IsClosedDisc Δ) (hint : ∀ x ∈ discBd Δ, IsInteriorPoint x) (hW : IsOpen W)
        (hsub : discBd Δ ⊆ W),
        ∃ Δ', IsClosedDisc Δ' ∧ Δ ⊆ Δ' \ discBd Δ' ∧ Δ' ⊆ Δ ∪ W) ∧
    (∀ {F F' : Set ℂ} (hF : Nonempty (Circle ≃ₜ F))
        (hF' : Nonempty (Circle ≃ₜ F')) {h₀ k₀ : ℂ → ℂ} (m : BdMatch F F' h₀ k₀),
        ∃ ψ χ : ℂ → ℂ, BdMatch (closedInner F) (closedInner F') ψ χ ∧ EqOn ψ h₀ F) ∧
    (CuffStatement) ∧
    (PasteDiscStatement) ∧
    (∀ {F : Set ℂ} (φ : Circle ≃ₜ F),
        ∃ A B, IsJordanSplit F A B ∧ Bornology.IsBounded A ∧ ¬ Bornology.IsBounded B) ∧
    (∀ {X : Type} [TopologicalSpace X] [T2Space X] {γ : unitInterval → X} (hγ : Continuous γ) (h01 : γ 0 ≠ γ 1),
        ∃ e : unitInterval → X, Continuous e ∧ Function.Injective e ∧ e 0 = γ 0 ∧ e 1 = γ 1 ∧
          range e ⊆ range γ) ∧
    (DiscCrossingStatement) ∧
    (∀ {T : Type} [TopologicalSpace T] [T2Space T] {C X : Set T} (φ : Circle ≃ₜ C) (hX : IsOArc X) (hs : X ⊆ C),
        X = C) ∧
    (DiscIArcStatement) ∧
    (∀ {X : Type} [TopologicalSpace X] {a b c : ℕ} (e : X ≃ₜ SurfaceModel a b c),
        (cuffs X).ncard = c) := by
  intro P centre mirror base
  exact ⟨_,Iff.rfl⟩

def H1 : Prop := OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1.boundaryBase.choose → surfaceFacts.choose → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1.paintedClaim.choose ∧ ∀ γ δ : Type, excludedDrawings.choose γ δ

def H2 : Prop :=
  surfaceFacts.choose →
  (∀ α β : Type, (regularMap82 α β).choose) ∧
  (∀ α β : Type, (regularMap83 α β).choose) ∧
  (∀ α β : Type, (regularMap84 α β).choose) ∧
  (∀ α β : Type, (regularMap85 α β).choose) ∧
  (∀ α β : Type, (regularMap87 α β).choose) ∧
  (∀ α β : Type, (regularMap88 α β).choose) ∧
  (∀ α β : Type, (regularMap91 α β).choose) ∧
  (∀ α β : Type, (regularMap98 α β).choose) ∧
  (∀ α β : Type, (regularMap117 α β).choose)

def H3 : Prop :=
  (∀ γ δ : Type, excludedDrawings.choose γ δ) →
  ((∀ α β : Type, (regularMap82 α β).choose) ∧
  (∀ α β : Type, (regularMap83 α β).choose) ∧
  (∀ α β : Type, (regularMap84 α β).choose) ∧
  (∀ α β : Type, (regularMap85 α β).choose) ∧
  (∀ α β : Type, (regularMap87 α β).choose) ∧
  (∀ α β : Type, (regularMap88 α β).choose) ∧
  (∀ α β : Type, (regularMap91 α β).choose) ∧
  (∀ α β : Type, (regularMap98 α β).choose) ∧
  (∀ α β : Type, (regularMap117 α β).choose)) →
  finiteHullDecomposition.exists.choose ℕ (Sym2 ℕ)

def H4 : Prop := surfaceFacts.choose

set_option maxHeartbeats 5000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := fun a b c h e => ⟨(a e h).1,c (a e h).2 (b h)⟩

end OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
