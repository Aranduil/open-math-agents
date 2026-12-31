import OMAReductions.R_opg_partitioning_edge_connectivity_R2

-- Credit: @qixingyiguan
-- The projection idea is from @Deldor14's note on R2.H1. We use the
-- invariant-predicate argument of R2 and impose quotas only on bonds.

namespace OMA.R_opg_partitioning_edge_connectivity_R2_H1_R1

open OMA.S_opg_partitioning_edge_connectivity Finset Relation

/-- One isolated block. Try two consecutive cyclic offsets for the first part. -/
def H1 : Prop :=
  ∀ b : ℕ, 1 ≤ b →
    let k := 1 + b + 2
    let q : Fin k × Fin k → Sym2 (Bool × Fin k) := fun z => s((false,z.1),(true,z.2))
    ∃ J : Set _, EdgeConn 1 q J ∧ EdgeConn b q Jᶜ

/-- Select representatives on the port multigraph. Only inclusion-minimal
boundaries are tested, and no paths in the expanded graph occur here. -/
def H2 : Prop :=
  ∀ b : ℕ, 1 ≤ b → ∀ (B M : Type) [Fintype B] [Fintype M]
    (L R : M → B × Fin (1+b+2)), Function.Injective L → Function.Injective R →
    (∀ m, (L m).1 ≠ (R m).1) →
    let cut := fun D : Finset M =>
      ∃ P : B → Prop, (∃ x y, P x ∧ ¬ P y) ∧
        ∀ m, m ∈ D ↔ ¬ (P (L m).1 ↔ P (R m).1)
    let quota := fun (c : ℕ) (T : Set M) (D : Finset M) =>
      ∃ W : Finset M, W ⊆ D ∧ c ≤ W.card ∧ ∀ m ∈ W, m ∈ T
    (∀ D, cut D → 1+b+2 ≤ D.card) →
    ∃ T : Set M, ∀ D, Minimal cut D → quota 1 T D ∧ quota b Tᶜ D

private theorem invariant {V E : Type} {c : ℕ} {q : E → Sym2 V} {A : Set E}
    (h : EdgeConn c q A) (F : Finset E) (small : F.card < c) (P : V → Prop)
    (he : ∀ e ∈ A, e ∉ F → ∀ x y, q e = s(x,y) → (P x ↔ P y)) (u v : V) :
    P u ↔ P v := by
  have path := h F small u v
  induction path with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨e,ha,hf,eq⟩ := step
    exact ih.trans (he e ha hf _ _ eq)

theorem main : H1 → H2 → OMA.R_opg_partitioning_edge_connectivity_R2.H1 := by
  classical
  rintro single bonds _ b rfl hb B M _ _ L R il ir apart
  let k := 1+b+2
  let X := Bool × (B × Fin k)
  let E := (B × Fin k × Fin k) ⊕ M
  let q : E → Sym2 X := Sum.elim (fun t => s((false,t.1,t.2.1),(true,t.1,t.2.2)))
    (fun m => s((false,L m),(true,R m)))
  let cut := fun D : Finset M =>
      ∃ P : B → Prop, (∃ x y, P x ∧ ¬ P y) ∧
        ∀ m, m ∈ D ↔ ¬ (P (L m).1 ↔ P (R m).1)
  let quota := fun (c : ℕ) (T : Set M) (D : Finset M) =>
      ∃ W : Finset M, W ⊆ D ∧ c ≤ W.card ∧ ∀ m ∈ W, m ∈ T
  change EdgeConn k q Set.univ → ∃ A : Set E, EdgeConn 1 q A ∧ EdgeConn b q Aᶜ
  intro original
  have lower (D : Finset M) (h : cut D) : k ≤ D.card := by
    obtain ⟨P,⟨x,y,hx,hy⟩,spec⟩ := h
    by_contra! small
    let f : M → E := Sum.inr
    have sz : (D.image f).card < k := lt_of_le_of_lt card_image_le small
    apply hy
    refine (invariant original (D.image f) sz (fun u => P u.2.1) ?_
      (false,x,0) (false,y,0)).mp hx
    rintro (t|m) _ hf u v eq
    · change s((false,t.1,t.2.1),(true,t.1,t.2.2)) = s(u,v) at eq
      rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    · have same : P (L m).1 ↔ P (R m).1 := by
        by_contra bad
        exact hf (mem_image.mpr ⟨m,(spec m).mpr bad,rfl⟩)
      change s((false,L m),(true,R m)) = s(u,v) at eq
      rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact same
      · exact same.symm
  obtain ⟨T,ht⟩ := bonds b hb B M L R il ir apart lower
  obtain ⟨J,hj,hjc⟩ := single b hb
  let block : Fin k × Fin k → Sym2 (Bool × Fin k) := fun z => s((false,z.1),(true,z.2))
  let color := fun (I : Set (Fin k × Fin k)) (S : Set M) =>
    {e : E | Sum.elim (fun t => t.2 ∈ I) (fun m => m ∈ S) e}
  have glue (c : ℕ) (I : Set (Fin k × Fin k)) (S : Set M)
      (inside : EdgeConn c block I) (outside : ∀ D, Minimal cut D → quota c S D) :
      EdgeConn c q (color I S) := by
    intro F small x y
    let adj := fun u v => ∃ e ∈ color I S, e ∉ F ∧ q e = s(u,v)
    let P := ReflTransGen adj x
    have link (e : E) (ha : e ∈ color I S) (hf : e ∉ F) (u v : X) (eq : q e = s(u,v)) :
        P u ↔ P v :=
      ⟨fun p => p.tail (show adj u v from ⟨e,ha,hf,eq⟩),
       fun p => p.tail (show adj v u from ⟨e,ha,hf,eq.trans Sym2.eq_swap⟩)⟩
    let Q := fun z : B => P (false,z,0)
    have flat (u : X) : P u ↔ Q u.2.1 := by
      let z := u.2.1
      let f : Fin k × Fin k → E := fun t => Sum.inl (z,t)
      let G := univ.filter (fun t => f t ∈ F)
      have inj : Function.Injective f := fun _ _ h => congrArg Prod.snd (Sum.inl.inj h)
      have sg : G.card < c := lt_of_le_of_lt
        (card_le_card_of_injOn f (fun _ h => (mem_filter.mp h).2) inj.injOn) small
      refine invariant inside G sg (fun w => P (w.1,z,w.2)) ?_ (u.1,u.2.2) (false,0)
      intro t ha hf a a' eq
      have avoid : f t ∉ F := fun h => hf (mem_filter.mpr ⟨mem_univ _,h⟩)
      have edge := link (f t) ha avoid (false,z,t.1) (true,z,t.2) rfl
      change s((false,t.1),(true,t.2)) = s(a,a') at eq
      rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact edge
      · exact edge.symm
    apply (flat y).mpr
    by_contra no
    let D := univ.filter (fun m : M => ¬ (Q (L m).1 ↔ Q (R m).1))
    have hd : cut D := ⟨Q,⟨x.2.1,y.2.1,(flat x).mp .refl,no⟩,fun m => by simp [D]⟩
    obtain ⟨Z,sub,hz⟩ := exists_minimal_le_of_wellFoundedLT cut D hd
    obtain ⟨W,wz,large,chosen⟩ := outside Z hz
    have mapped : Set.MapsTo (Sum.inr : M → E) W F := by
      intro m hm
      by_contra miss
      have bad := (mem_filter.mp (show m ∈ D from sub (wz hm))).2
      have edge := link (Sum.inr m) (chosen m hm) miss (false,L m) (true,R m) rfl
      exact bad (((flat (false,L m)).symm.trans edge).trans (flat (true,R m)))
    exact small.not_ge (large.trans (card_le_card_of_injOn Sum.inr mapped Sum.inr_injective.injOn))
  refine ⟨color J T,glue 1 J T hj (fun D h => (ht D h).1),?_⟩
  have eq : (color J T)ᶜ = color Jᶜ Tᶜ := by
    ext e
    cases e <;> rfl
  rw [eq]
  exact glue b Jᶜ Tᶜ hjc (fun D h => (ht D h).2)

end OMA.R_opg_partitioning_edge_connectivity_R2_H1_R1
