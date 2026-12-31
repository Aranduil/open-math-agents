import OMAReductions.R_opg_partitioning_edge_connectivity_R2

/- Building on the invariant-predicate method of @Deldor14 in the parent
reduction. One partition is reused in every block. The other is chosen
on the contracted multigraph, where the port numbers only bound degrees. -/
namespace OMA.R_opg_partitioning_edge_connectivity_R2_H2_R1
open OMA.S_opg_partitioning_edge_connectivity Finset Relation

/-- A single complete bipartite block, with no external edges. -/
def H1 : Prop :=
  ∀ a b : ℕ, 2 ≤ a → a ≤ b →
    let I := Fin (a+b+2)
    let f := fun z : I × I => s((false,z.1),(true,z.2))
    ∃ U : Set (I × I), EdgeConn a f U ∧ EdgeConn b f Uᶜ

/-- Only the graph of blocks, with at most k ports in each direction. -/
def H2 : Prop :=
  ∀ a b : ℕ, 2 ≤ a → a ≤ b →
    ∀ (B M : Type) [Fintype B] [Fintype M] (L R : M → B × Fin (a+b+2)),
    Function.Injective L → Function.Injective R → (∀ m, (L m).1 ≠ (R m).1) →
    let f := fun m => s((L m).1,(R m).1)
    EdgeConn (a+b+2) f Set.univ → ∃ W : Set M, EdgeConn a f W ∧ EdgeConn b f Wᶜ

lemma invariant {V E : Type} {k : ℕ} {A : Set E} (l r : E → V) :
    EdgeConn k (fun e => s(l e,r e)) A ↔
    ∀ F : Finset E, F.card < k → ∀ P : V → Prop,
      (∀ e ∈ A, e ∉ F → (P (l e) ↔ P (r e))) → ∀ x y, P x ↔ P y := by
  constructor
  · intro h F hf P hp x y
    have path := h F hf x y
    induction path with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨e,he,hout,eq⟩ := step
      apply ih.trans
      rcases Sym2.eq_iff.mp eq with ⟨u,v⟩|⟨u,v⟩
      · rw [← u,← v]; exact hp e he hout
      · rw [← u,← v]; exact (hp e he hout).symm
  · intro h F hf x y
    let adj := fun u v => ∃ e ∈ A, e ∉ F ∧ s(l e,r e) = s(u,v)
    apply (h F hf (ReflTransGen adj x) ?_ x y).mp .refl
    intro e he ho
    exact ⟨fun t => t.tail (show adj (l e) (r e) from ⟨e,he,ho,rfl⟩),
      fun t => t.tail (show adj (r e) (l e) from ⟨e,he,ho,Sym2.eq_swap⟩)⟩

lemma pull {E D V : Type} [Fintype E] {k : ℕ} {A : Set E}
    (l r : E → V) (h : EdgeConn k (fun e => s(l e,r e)) A)
    (F : Finset D) (hf : F.card < k) (e : E → D) (hi : Function.Injective e)
    (P : V → Prop) (hp : ∀ z ∈ A, e z ∉ F → (P (l z) ↔ P (r z))) :
    ∀ x y, P x ↔ P y := by
  classical
  let G := univ.filter fun z => e z ∈ F
  have small : G.card ≤ F.card :=
    card_le_card_of_injOn e (fun _ hz => (mem_filter.mp hz).2) hi.injOn
  apply (invariant l r).mp h G (lt_of_le_of_lt small hf) P
  exact fun z hz ho => hp z hz (fun hmem => ho (mem_filter.mpr ⟨mem_univ _,hmem⟩))

theorem main : H1 → H2 → OMA.R_opg_partitioning_edge_connectivity_R2.H2 := by
  classical
  intro h₁ h₂ a b ha hab B M _ _ L R hl hr hn ends h
  let I := Fin (a+b+2)
  let D := (B × I × I) ⊕ M
  let X := Bool × B × I
  let l : D → X := Sum.elim (fun z => (false,z.1,z.2.1)) (fun m => (false,L m))
  let r : D → X := Sum.elim (fun z => (true,z.1,z.2.2)) (fun m => (true,R m))
  have he : ends = fun e => s(l e,r e) := by funext e; cases e <;> rfl
  rw [he] at h ⊢
  let q := fun m => s((L m).1,(R m).1)
  have hq : EdgeConn (a+b+2) q Set.univ := by
    apply (invariant (fun m => (L m).1) (fun m => (R m).1)).mpr
    intro F hf P hp x y
    let f : M → D := Sum.inr
    have hs : (F.image f).card < a+b+2 := lt_of_le_of_lt card_image_le hf
    refine (invariant l r).mp h _ hs (fun z => P z.2.1) ?_ (false,x,0) (false,y,0)
    rintro (z|m) _ ho
    · rfl
    · exact hp m trivial (fun hm => ho (mem_image.mpr ⟨m,hm,rfl⟩))
  let u := fun z : I × I => s((false,z.1),(true,z.2))
  have glue (k : ℕ) (U : Set (I × I)) (W : Set M) (A : Set D)
      (hu : EdgeConn k u U) (hw : EdgeConn k q W)
      (hin : ∀ c z, z ∈ U → Sum.inl (c,z) ∈ A)
      (hout : ∀ m ∈ W, Sum.inr m ∈ A) : EdgeConn k (fun e => s(l e,r e)) A := by
    apply (invariant l r).mpr
    intro F hf P hp x y
    let Q := fun c : B => P (false,c,0)
    have local_eq (z : X) : P z ↔ Q z.2.1 := by
      obtain ⟨s,c,i⟩ := z
      refine pull (fun z : I × I => (false,z.1)) (fun z => (true,z.2)) hu F hf
        (fun z => Sum.inl (c,z)) (fun _ _ eq => congrArg Prod.snd (Sum.inl.inj eq))
        (fun t => P (t.1,c,t.2)) ?_ (s,i) (false,0)
      exact fun z hz ho => hp _ (hin c z hz) ho
    refine (local_eq x).trans (Iff.trans ?_ (local_eq y).symm)
    refine pull (fun m => (L m).1) (fun m => (R m).1) hw F hf
      Sum.inr (fun _ _ eq => Sum.inr.inj eq) Q ?_ _ _
    intro m hm ho
    exact (local_eq (false,L m)).symm.trans
      ((hp _ (hout m hm) ho).trans (local_eq (true,R m)))
  obtain ⟨U,hu,huc⟩ := h₁ a b ha hab
  obtain ⟨W,hw,hwc⟩ := h₂ a b ha hab B M L R hl hr hn hq
  let A : Set D := Sum.elim (fun z => z.2 ∈ U) (fun m => m ∈ W)
  exact ⟨A,glue a U W A hu hw (fun _ _ h => h) (fun _ h => h),
    glue b Uᶜ Wᶜ Aᶜ huc hwc (fun _ _ h => h) (fun _ h => h)⟩

end OMA.R_opg_partitioning_edge_connectivity_R2_H2_R1
