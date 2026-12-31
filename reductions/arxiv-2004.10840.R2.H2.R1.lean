import OMAReductions.R_arxiv_2004_10840_R2

-- Credit: @qixingyiguan
namespace OMA.R_arxiv_2004_10840_R2_H2_R1

open Set Filter OMA.S_arxiv_2004_10840

private abbrev X := ℕ → Bool
private abbrev Date := (Cardinal.mk X).ord.ToType
private def gate (s : List Bool) : Set X :=
  {x | List.ofFn (fun i : Fin s.length => x i.val) = s}
private def Body (K : Set X) : Prop :=
  IsClosed K ∧ K.Nonempty ∧ ∀ s, (K ∩ gate s).Nonempty →
    ∃ k : ℕ, ∀ n ≥ k, ∀ b : Bool, ∃ x ∈ K ∩ gate s, x n = b
private def Small (I : Type) := ∀ f : I → ℕ → ℕ, ∃ g : ℕ → ℕ,
  ∀ i, ¬ ∀ᶠ n in atTop, g n ≤ f i n
private def Difficult (U : Set (ℕ → ℕ)) : Prop :=
  (¬ ∃ g : ℕ → ℕ, ∀ f ∈ U, ∀ᶠ n in atTop, f n ≤ g n) ∧ Small U ∧
  (∀ a : U → ℕ → ℕ, (∀ i, StrictMono (a i)) →
    ∃ x : X, ∀ i b k, ∃ n ≥ k, x (a i n) ≠ b) ∧
  (∀ a : U → Date, ∃ w, ∀ i, a i < w)
private def Thin {I : Type} (B : I → Set X) : Prop :=
  (∀ i, IsClosed (B i)) ∧ (Pairwise fun i j => Disjoint (B i) (B j)) ∧
    ∀ i K, Body K → ¬ K ⊆ B i
private def Rates {I : Type} (Q : Set X) (B : I → Set X) : Prop :=
  ∃ F : I → ℕ → ℕ, ∀ g : ℕ → ℕ, ∃ R : Set X, Body R ∧ R ⊆ Q ∧
    ∀ i, (R ∩ B i).Nonempty → g ≤ F i

private def Hollow {I : Type} (Q : Set X) (B : I → Set X) : Prop :=
  ∀ i s, (Q ∩ gate s).Nonempty → ¬ Q ∩ gate s ⊆ B i
private def Divided {I : Type} (P : Set X) (B : I → Set X) : Prop :=
  (∀ i, IsClosed (B i)) ∧ (Pairwise fun i j => Disjoint (B i) (B j)) ∧
  P ⊆ ⋃ i, B i

/-- A local covering obstruction. The candidate families themselves may
cover T. Only short subfamilies in one row at a time are tested. -/
def H1 : Prop :=
  ∀ (U : Set (ℕ → ℕ)), Difficult U →
  ∀ (I : Type) (B : U → I → Set X) (P : Set X),
    Cardinal.mk I < Cardinal.mk X → ¬ Small I → Body P →
    (∀ (J : Type) (C : J → Set X), Cardinal.mk J < Cardinal.mk X →
      Thin C → IsSPNowhereDense (⋃ j, C j)) →
    (∀ f, Divided P (B f)) →
    (∀ (f : U) i (s : List Bool), ∃ q ≥ f.val s.length, ∀ x ∈ B f i ∩ gate s, x q = false) →
    (∀ Q, Body Q → Q ⊆ P →
      (∀ f, ∃ i R, Body R ∧ R ⊆ Q ∧ R ⊆ B f i) ∧
      (∃ f, Hollow Q (B f)) ∧ (∀ f, Hollow Q (B f) → Rates Q (B f))) →
    ∃ (T : Set X) (C : U → Set (Set X)), Body T ∧ T ⊆ P ∧
      (∀ f i Q, Body Q → Q ⊆ T → Q ⊆ B f i → ∃ R ∈ C f, Body R ∧ R ⊆ Q) ∧
      ∀ Q, Body Q → Q ⊆ T → ∃ f : U, ∀ (J : Type), Cardinal.mk J < Cardinal.mk X →
        ∀ A : J → Set X, (∀ j, A j ∈ C f) → ¬ Q ⊆ ⋃ j, A j

/-- Enumerate the subbodies and thin each one away from a small point set. -/
def H2 : Prop :=
  ∀ T, Body T → ∃ E : Date → Set X,
    (∀ a, Body (E a) ∧ E a ⊆ T) ∧
    (∀ Q, Body Q → Q ⊆ T → ∃ a, E a = Q) ∧
    ∀ a (Y : Set X), Cardinal.mk Y < Cardinal.mk X →
      ∃ R, Body R ∧ R ⊆ E a ∧ Disjoint R Y

private theorem through (a : Date) : Cardinal.mk (Iic a) < Cardinal.mk X := by
  have hi : Cardinal.aleph0 ≤ Cardinal.mk Date := by
    rw [Cardinal.mk_ord_toType]
    exact Cardinal.aleph0_le_mk X
  simpa only [Cardinal.mk_ord_toType] using Cardinal.mk_Iic_lt a (by simp) hi

theorem main : H1 → H2 → OMA.R_arxiv_2004_10840_R2.H2 := by
  classical
  intro cover geom U hu I B P hi big hp clear div slow localData
  obtain ⟨T,C,ht,sub,dense,hole⟩ := cover U hu I B P hi big hp clear div slow localData
  obtain ⟨E,he,onto,avoid⟩ := geom T ht
  choose row miss using fun a => hole (E a) (he a).1 (he a).2
  let Entry := (∀ f : U, {R // R ∈ C f}) × X
  let Good (a : Date) (old : ∀ j : Date, j < a → Entry) (z : Entry) :=
    (∀ f, Body (z.1 f).val ∧ (z.1 f).val ⊆ E a ∧
      ∀ j (h : j < a), (old j h).2 ∉ (z.1 f).val) ∧
    z.2 ∈ E a ∧ z.2 ∉ (z.1 (row a)).val ∧
    ∀ j (h : j < a), z.2 ∉ ((old j h).1 (row a)).val
  have step (a : Date) (old : ∀ j : Date, j < a → Entry) : ∃ z, Good a old z := by
    let pts : Iio a → X := fun j => (old j.val j.property).2
    have hs : Cardinal.mk (Iio a) < Cardinal.mk X := by
      simpa only [Cardinal.mk_ord_toType] using Cardinal.mk_Iio_lt a (by simp)
    obtain ⟨R,hr,hrq,dis⟩ := avoid a (range pts) (Cardinal.mk_range_le.trans_lt hs)
    have pick (f : U) : ∃ S : {S // S ∈ C f}, Body S.val ∧ S.val ⊆ R := by
      obtain ⟨i,W,hw,wr,wb⟩ := (localData R hr (hrq.trans ((he a).2.trans sub))).1 f
      obtain ⟨S,hc,hb,sw⟩ := dense f i W hw (wr.trans (hrq.trans (he a).2)) wb
      exact ⟨⟨S,hc⟩,hb,sw.trans wr⟩
    choose S hS using pick
    let A : Iic a → {R // R ∈ C (row a)} :=
      fun j => if h : j.val < a then (old j.val h).1 (row a) else S (row a)
    obtain ⟨x,hx,hout⟩ := Set.not_subset.mp
      (miss a (Iic a) (through a) (fun j => (A j).val) (fun j => (A j).property))
    have no (j : Iic a) : x ∉ (A j).val := fun hxj => hout (mem_iUnion.mpr ⟨j,hxj⟩)
    refine ⟨(S,x),fun f => ⟨(hS f).1,(hS f).2.trans hrq,?_⟩,hx,?_,?_⟩
    · intro j hj hm
      exact Set.disjoint_left.mp dis ((hS f).2 hm) ⟨⟨j,hj⟩,rfl⟩
    · simpa [A] using no ⟨a,Set.mem_Iic.mpr (le_refl a)⟩
    · intro j hj
      simpa [A,hj] using no ⟨j,Set.mem_Iic.mpr hj.le⟩
  let gen (a : Date) (old : ∀ j : Date, j < a → Entry) := (step a old).choose
  let book : Date → Entry :=
    (wellFounded_lt : WellFounded ((· < ·) : Date → Date → Prop)).fix gen
  have law (a : Date) : Good a (fun j _ => book j) (book a) := by
    have eq : book a = gen a (fun j _ => book j) := WellFounded.fix_eq ..
    rw [eq]
    exact (step a _).choose_spec
  refine ⟨T,fun f => range (fun a => ((book a).1 f).val),ht,sub,?_,?_⟩
  · intro f i Q hq qt _
    obtain ⟨a,rfl⟩ := onto Q hq qt
    exact ⟨_,⟨a,rfl⟩,((law a).1 f).1,((law a).1 f).2.1⟩
  intro Q hq qt
  obtain ⟨a,rfl⟩ := onto Q hq qt
  refine ⟨(book a).2,(law a).2.1,row a,?_⟩
  rintro ⟨_,⟨j,rfl⟩,h⟩
  rcases lt_trichotomy j a with hj | rfl | hj
  · exact (law a).2.2.2 j hj h
  · exact (law j).2.2.1 h
  · exact ((law j).1 (row a)).2.2 a hj h

end OMA.R_arxiv_2004_10840_R2_H2_R1
