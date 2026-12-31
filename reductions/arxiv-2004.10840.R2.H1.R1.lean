import OMAReductions.R_arxiv_2004_10840_R2

-- Credit: @qixingyiguan
namespace OMA.R_arxiv_2004_10840_R2_H1_R1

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

private def Covered (A : Set (ℕ → ℕ)) : Prop :=
  ∃ K : ℕ → Set (ℕ → ℕ), (∀ k, IsCompact (K k)) ∧ A ⊆ ⋃ k, K k

private def requests {U : Set (ℕ → ℕ)} (e : Date ≃ X)
    (D : U → Date → Set (Set X)) (x : X) : Set (ℕ → ℕ) :=
  {g | ∃ f : U, g = f.val ∧ ∃ a ≤ e.symm x, ∃ R ∈ D f a, x ∈ R}

/-- Schedule dense refinements so every subbody has a contact whose
active requests are contained in a countable union of compact sets. -/
def H1 : Prop :=
  ∀ (U : Set (ℕ → ℕ)), Difficult U →
  ∀ (I : Type) (B : I → Set X) (P : Set X),
    Cardinal.mk I < Cardinal.mk X → ¬ Small I → Thin B → Body P →
    (∀ Q, Body Q → Q ⊆ P → (Q ∩ ⋃ i, B i).Nonempty ∧ Rates Q B) →
    (∀ J : Set I, Cardinal.mk J < Cardinal.mk I → IsSPNowhereDense (⋃ j : J, B j.val)) →
    (∀ J : U → Set I, (∀ f, Cardinal.mk (J f) < Cardinal.mk I) → ¬ univ ⊆ ⋃ f, J f) →
    ∃ (T : Set X) (e : Date ≃ X) (D : U → Date → Set (Set X)), Body T ∧ T ⊆ P ∧
      (∀ (f : U) Q, Body Q → Q ⊆ T → ∃ a R, R ∈ D f a ∧ Body R ∧ R ⊆ Q) ∧
      ∀ Q, Body Q → Q ⊆ T → ∃ x ∈ Q, x ∈ (⋃ i, B i) ∧ Covered (requests e D x)

/-- A topological bounding lemma, proved below. -/
def H2 : Prop := ∀ A : Set (ℕ → ℕ), Covered A →
  ∃ g : ℕ → ℕ, ∀ f ∈ A, ∀ᶠ n in atTop, f n ≤ g n

theorem compact_diagonal : H2 := by
  rintro A ⟨K, hk, sub⟩
  have bounds (k n : ℕ) : ∃ b : ℕ, ∀ f ∈ K k, f n ≤ b := by
    obtain ⟨b, hb⟩ := ((hk k).image (continuous_apply n)).bddAbove
    exact ⟨b, fun f hf => hb ⟨f, hf, rfl⟩⟩
  choose b hb using bounds
  refine ⟨fun n => (Finset.range (n+1)).sup (fun k => b k n), ?_⟩
  intro f hf
  obtain ⟨k, hfk⟩ := mem_iUnion.mp (sub hf)
  filter_upwards [eventually_ge_atTop k] with n hn
  exact (hb k n f hfk).trans (Finset.le_sup (f := fun j => b j n)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))

theorem main : H1 → H2 → OMA.R_arxiv_2004_10840_R2.H1 := by
  classical
  intro sched bound U hu I B P hi big thin body rates small large
  obtain ⟨T,e,D,ht,sub,dense,hit⟩ := sched U hu I B P hi big thin body rates small large
  let Y := {x | x ∈ (⋃ i, B i) ∧ Covered (requests e D x)}
  have localBound (x : X) : ∃ g : ℕ → ℕ, x ∈ Y →
      ∀ f ∈ requests e D x, ∀ᶠ n in atTop, f n ≤ g n := by
    by_cases hx : x ∈ Y
    · obtain ⟨g,hg⟩ := bound _ hx.2
      exact ⟨g, fun _ => hg⟩
    · exact ⟨fun _ => 0, fun h => (hx h).elim⟩
  choose L hL using localBound
  refine ⟨T,Y,L,ht,sub,fun _ hx => hx.1,?_,?_⟩
  · intro Q hq hqt
    obtain ⟨x,hx,hb,hc⟩ := hit Q hq hqt
    exact ⟨x,hx,hb,hc⟩
  intro f Q hq hqt
  obtain ⟨a,R,hd,hr,hrq⟩ := dense f Q hq hqt
  refine ⟨R,hr,hrq,?_⟩
  let E := {x ∈ R ∩ Y | ¬ ∀ᶠ n in atTop, f.val n ≤ L x n}
  have early (x : E) : e.symm x.val < a := by
    by_contra! h
    exact x.property.2 (hL _ x.property.1.2 f.val ⟨f,rfl,a,h,R,hd,x.property.1.1⟩)
  let embed : E → Set.Iio a := fun x => ⟨e.symm x.val, early x⟩
  have inj : Function.Injective embed := by
    intro x y h
    exact Subtype.ext (e.symm.injective (congrArg Subtype.val h))
  exact (Cardinal.mk_le_of_injective inj).trans_lt (Cardinal.mk_Iio_toType_ord_lt a)

end OMA.R_arxiv_2004_10840_R2_H1_R1
