import OMAStatements.S_mo_196419_c2
import Mathlib

/-! Proof of mo-196419-c2. A valid family splits along its distinct maximal bags into rooted
pieces (`Φ`); two families are isomorphic exactly when their multisets of piece types agree
(`inj_Φ`, `surj_Φ`), so a type is a multiset of rooted types of total weight `(n, k)`. A rooted
type on `i` marbles with `j` bags is, after removing one full bag, a type on its support of
`s ≤ i` marbles with `j - 1` bags (`Gq`), and `i` is odd; this gives `T`. Counting multisets by
how many pieces of each size they hold (`Sym`, `Nat.multichoose`) gives `R`. -/

namespace OMA.P_mo_196419_c2
open OMA.S_mo_196419_c2 Finset

section Generic

variable {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ]

/-- Validity on any finite carrier. -/
def VOn (m : Multiset (Finset α)) : Prop :=
  (∀ A ∈ m, Odd A.card) ∧
  (∀ A ∈ m, ∀ B ∈ m, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) ∧
  ∀ x : α, ∃ A ∈ m, x ∈ A

/-- Relabel the marbles along `e`. -/
def relabel (e : α ≃ β) (m : Multiset (Finset α)) : Multiset (Finset β) :=
  m.map (fun A => A.map e.toEmbedding)

@[simp] lemma relabel_card (e : α ≃ β) (m : Multiset (Finset α)) :
    Multiset.card (relabel e m) = Multiset.card m := Multiset.card_map _ _

lemma relabel_trans (e : α ≃ β) (e' : β ≃ γ) (m : Multiset (Finset α)) :
    relabel e' (relabel e m) = relabel (e.trans e') m := by
  simp only [relabel, Multiset.map_map, Function.comp_def, Finset.map_map]
  rfl

lemma relabel_refl (m : Multiset (Finset α)) : relabel (Equiv.refl α) m = m := by
  simp [relabel]

lemma relabel_symm (e : α ≃ β) (m : Multiset (Finset α)) : relabel e.symm (relabel e m) = m := by
  rw [relabel_trans, Equiv.self_trans_symm, relabel_refl]

lemma relabel_add (e : α ≃ β) (m m' : Multiset (Finset α)) :
    relabel e (m + m') = relabel e m + relabel e m' := Multiset.map_add _ _ _

lemma relabel_cons (e : α ≃ β) (A : Finset α) (m : Multiset (Finset α)) :
    relabel e (A ::ₘ m) = A.map e.toEmbedding ::ₘ relabel e m := Multiset.map_cons _ _ _

lemma mem_relabel {e : α ≃ β} {m : Multiset (Finset α)} {A : Finset β} :
    A ∈ relabel e m ↔ A.map e.symm.toEmbedding ∈ m := by
  simp only [relabel, Multiset.mem_map]
  constructor
  · rintro ⟨B, hB, rfl⟩
    rw [Finset.map_map]
    convert hB
    ext x; simp
  · intro h
    refine ⟨_, h, ?_⟩
    ext x; simp

lemma valid_relabel (e : α ≃ β) {m : Multiset (Finset α)} (hv : VOn m) : VOn (relabel e m) := by
  obtain ⟨h1, h2, h3⟩ := hv
  refine ⟨fun A hA => ?_, fun A hA B hB => ?_, fun x => ?_⟩
  · simp only [relabel, Multiset.mem_map] at hA
    obtain ⟨A', hA', rfl⟩ := hA
    rw [Finset.card_map]; exact h1 A' hA'
  · simp only [relabel, Multiset.mem_map] at hA hB
    obtain ⟨A', hA', rfl⟩ := hA
    obtain ⟨B', hB', rfl⟩ := hB
    rcases h2 A' hA' B' hB' with h | h | h
    · left; exact (Finset.disjoint_map _).2 h
    · right; left; exact (Finset.map_subset_map).2 h
    · right; right; exact (Finset.map_subset_map).2 h
  · obtain ⟨A, hA, hx⟩ := h3 (e.symm x)
    refine ⟨A.map e.toEmbedding, Multiset.mem_map_of_mem _ hA, ?_⟩
    simp only [Finset.mem_map_equiv]
    simpa using hx

/-- Isomorphic families on two carriers. -/
def IsoG (m : Multiset (Finset α)) (m' : Multiset (Finset β)) : Prop :=
  ∃ e : α ≃ β, relabel e m = m'

lemma IsoG.refl (m : Multiset (Finset α)) : IsoG m m := ⟨Equiv.refl α, relabel_refl m⟩

lemma IsoG.symm {m : Multiset (Finset α)} {m' : Multiset (Finset β)} (h : IsoG m m') :
    IsoG m' m := by
  obtain ⟨e, rfl⟩ := h; exact ⟨e.symm, relabel_symm e m⟩

lemma IsoG.trans {m : Multiset (Finset α)} {m' : Multiset (Finset β)} {m'' : Multiset (Finset γ)}
    (h : IsoG m m') (h' : IsoG m' m'') : IsoG m m'' := by
  obtain ⟨e, rfl⟩ := h; obtain ⟨e', rfl⟩ := h'; exact ⟨e.trans e', (relabel_trans e e' m).symm⟩

lemma IsoG.of_relabel (e : α ≃ β) (m : Multiset (Finset α)) : IsoG m (relabel e m) := ⟨e, rfl⟩

end Generic

/-- The type of isomorphism types. -/
abbrev Typ (n k : ℕ) := Quot (@Iso n k)

lemma iso_equiv (n k : ℕ) : Equivalence (@Iso n k) where
  refl M := ⟨Equiv.refl _, relabel_refl M.val⟩
  symm := by
    rintro M N ⟨σ, h⟩
    exact ⟨σ.symm, by rw [← h]; exact relabel_symm σ M.val⟩
  trans := by
    rintro M N P ⟨σ, h⟩ ⟨τ, h'⟩
    refine ⟨σ.trans τ, ?_⟩
    show relabel (σ.trans τ) M.val = P.val
    rw [← relabel_trans]
    exact (congrArg (relabel τ) h).trans h'

lemma iso_iff_isoG {n k : ℕ} (M N : Fam n k) : Iso M N ↔ IsoG M.val N.val := Iff.rfl

lemma typ_eq_iff {n k : ℕ} (M N : Fam n k) :
    (Quot.mk _ M : Typ n k) = Quot.mk _ N ↔ IsoG M.val N.val := by
  constructor
  · intro h
    exact (Equivalence.eqvGen_iff (iso_equiv n k)).1 (Quot.eqvGen_exact h)
  · intro h; exact Quot.sound h

section Cls

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The class of a valid family with `k` bags on a carrier with `n` marbles. -/
def cls {n k : ℕ} (e : α ≃ Fin n) (m : Multiset (Finset α)) (hv : VOn m)
    (hk : Multiset.card m = k) : Typ n k :=
  Quot.mk _ ⟨relabel e m, valid_relabel e hv, by rw [relabel_card]; exact hk⟩

lemma cls_eq_iff {n k : ℕ} (e : α ≃ Fin n) (m : Multiset (Finset α)) (hv : VOn m)
    (hk : Multiset.card m = k) (e' : β ≃ Fin n) (m' : Multiset (Finset β)) (hv' : VOn m')
    (hk' : Multiset.card m' = k) : cls e m hv hk = cls e' m' hv' hk' ↔ IsoG m m' := by
  unfold cls
  rw [typ_eq_iff]
  constructor
  · intro h
    exact ((IsoG.of_relabel e m).trans h).trans (IsoG.of_relabel e' m').symm
  · intro h
    exact ((IsoG.of_relabel e m).symm.trans h).trans (IsoG.of_relabel e' m')

lemma cls_mk {n k : ℕ} (M : Fam n k) : cls (Equiv.refl _) M.val M.2.1 M.2.2 = Quot.mk _ M := by
  unfold cls
  congr 1
  exact Subtype.ext (relabel_refl _)

end Cls


section Split

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Families on `α ⊕ β` made of a family on each side. -/
def comb (m₁ : Multiset (Finset α)) (m₂ : Multiset (Finset β)) : Multiset (Finset (α ⊕ β)) :=
  m₁.map (Finset.map Function.Embedding.inl) + m₂.map (Finset.map Function.Embedding.inr)

lemma comb_card (m₁ : Multiset (Finset α)) (m₂ : Multiset (Finset β)) :
    Multiset.card (comb m₁ m₂) = Multiset.card m₁ + Multiset.card m₂ := by
  simp [comb]

lemma relabel_comb {α' β' : Type} [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β']
    (e₁ : α ≃ α') (e₂ : β ≃ β') (m₁ : Multiset (Finset α)) (m₂ : Multiset (Finset β)) :
    relabel (e₁.sumCongr e₂) (comb m₁ m₂) = comb (relabel e₁ m₁) (relabel e₂ m₂) := by
  simp only [comb, relabel, Multiset.map_add, Multiset.map_map, Function.comp_def, Finset.map_map]
  congr 2 <;> funext A <;> congr 1 <;> ext x <;> simp

lemma isoG_comb {α' β' : Type} [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β']
    {m₁ : Multiset (Finset α)} {m₂ : Multiset (Finset β)} {m₁' : Multiset (Finset α')}
    {m₂' : Multiset (Finset β')} (h₁ : IsoG m₁ m₁') (h₂ : IsoG m₂ m₂') :
    IsoG (comb m₁ m₂) (comb m₁' m₂') := by
  obtain ⟨e₁, rfl⟩ := h₁; obtain ⟨e₂, rfl⟩ := h₂
  exact ⟨e₁.sumCongr e₂, relabel_comb e₁ e₂ m₁ m₂⟩

lemma valid_comb {m₁ : Multiset (Finset α)} {m₂ : Multiset (Finset β)} (h₁ : VOn m₁)
    (h₂ : VOn m₂) : VOn (comb m₁ m₂) := by
  obtain ⟨a1, a2, a3⟩ := h₁
  obtain ⟨b1, b2, b3⟩ := h₂
  refine ⟨fun A hA => ?_, fun A hA B hB => ?_, fun x => ?_⟩
  · simp only [comb, Multiset.mem_add, Multiset.mem_map] at hA
    rcases hA with ⟨A', h, rfl⟩ | ⟨A', h, rfl⟩
    · rw [Finset.card_map]; exact a1 A' h
    · rw [Finset.card_map]; exact b1 A' h
  · simp only [comb, Multiset.mem_add, Multiset.mem_map] at hA hB
    rcases hA with ⟨A', hA', rfl⟩ | ⟨A', hA', rfl⟩ <;>
    rcases hB with ⟨B', hB', rfl⟩ | ⟨B', hB', rfl⟩
    · rcases a2 A' hA' B' hB' with h | h | h
      · left; exact (Finset.disjoint_map _).2 h
      · right; left; exact Finset.map_subset_map.2 h
      · right; right; exact Finset.map_subset_map.2 h
    · left
      rw [Finset.disjoint_left]
      intro z hz hz'
      simp only [Finset.mem_map, Function.Embedding.inl_apply,
        Function.Embedding.inr_apply] at hz hz'
      obtain ⟨_, _, rfl⟩ := hz; obtain ⟨_, _, h⟩ := hz'; cases h
    · left
      rw [Finset.disjoint_left]
      intro z hz hz'
      simp only [Finset.mem_map, Function.Embedding.inl_apply,
        Function.Embedding.inr_apply] at hz hz'
      obtain ⟨_, _, rfl⟩ := hz; obtain ⟨_, _, h⟩ := hz'; cases h
    · rcases b2 A' hA' B' hB' with h | h | h
      · left; exact (Finset.disjoint_map _).2 h
      · right; left; exact Finset.map_subset_map.2 h
      · right; right; exact Finset.map_subset_map.2 h
  · rcases x with x | x
    · obtain ⟨A, hA, hx⟩ := a3 x
      exact ⟨A.map Function.Embedding.inl,
        Multiset.mem_add.2 (Or.inl (Multiset.mem_map_of_mem _ hA)), by simpa using hx⟩
    · obtain ⟨A, hA, hx⟩ := b3 x
      exact ⟨A.map Function.Embedding.inr,
        Multiset.mem_add.2 (Or.inr (Multiset.mem_map_of_mem _ hA)), by simpa using hx⟩

/-- Bags of `m` inside `S`, on the carrier `S`. -/
def res (S : Finset α) (m : Multiset (Finset α)) : Multiset (Finset {x // x ∈ S}) :=
  (m.filter (· ⊆ S)).map (fun A => A.subtype (· ∈ S))

/-- Bags of `m` not inside `S`, on the carrier outside `S`. -/
def resC (S : Finset α) (m : Multiset (Finset α)) : Multiset (Finset {x // x ∉ S}) :=
  (m.filter (fun A => ¬ A ⊆ S)).map (fun A => A.subtype (· ∉ S))

/-- Every bag is inside `S` or disjoint from it. -/
def Splits (S : Finset α) (m : Multiset (Finset α)) : Prop := ∀ A ∈ m, A ⊆ S ∨ Disjoint A S

lemma split_eq (S : Finset α) (m : Multiset (Finset α)) (h : Splits S m) :
    relabel (Equiv.sumCompl (· ∈ S)) (comb (res S m) (resC S m)) = m := by
  conv_rhs => rw [← Multiset.filter_add_not (· ⊆ S) m]
  simp only [relabel, comb, res, resC, Multiset.map_add, Multiset.map_map, Function.comp_def]
  congr 1
  · conv_rhs => rw [← Multiset.map_id (Multiset.filter (· ⊆ S) m)]
    refine Multiset.map_congr rfl fun A hA => ?_
    have hAS := (Multiset.mem_filter.1 hA).2
    ext x
    simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.inl_apply,
      Equiv.toEmbedding_apply, id]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
    · intro hx
      exact ⟨Sum.inl ⟨x, hAS hx⟩, ⟨⟨x, hAS hx⟩, hx, rfl⟩, by simp⟩
  · conv_rhs => rw [← Multiset.map_id (Multiset.filter (fun A => ¬ A ⊆ S) m)]
    refine Multiset.map_congr rfl fun A hA => ?_
    have hA' := Multiset.mem_filter.1 hA
    have hdis : Disjoint A S := (h A hA'.1).resolve_left hA'.2
    have hxS : ∀ x ∈ A, x ∉ S := fun x hx hxS => Finset.disjoint_left.1 hdis hx hxS
    ext x
    simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.inr_apply,
      Equiv.toEmbedding_apply, id]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
    · intro hx
      exact ⟨Sum.inr ⟨x, hxS x hx⟩, ⟨⟨x, hxS x hx⟩, hx, rfl⟩, by simp⟩

lemma isoG_split (S : Finset α) (m : Multiset (Finset α)) (h : Splits S m) :
    IsoG (comb (res S m) (resC S m)) m :=
  ⟨Equiv.sumCompl (· ∈ S), split_eq S m h⟩

/-- Gluing isomorphisms on the two sides of a split. -/
lemma glue {S : Finset α} {m : Multiset (Finset α)} {S' : Finset β} {m' : Multiset (Finset β)}
    (h : Splits S m) (h' : Splits S' m') (h1 : IsoG (res S m) (res S' m'))
    (h2 : IsoG (resC S m) (resC S' m')) : IsoG m m' :=
  ((isoG_split S m h).symm.trans (isoG_comb h1 h2)).trans (isoG_split S' m' h')

lemma res_relabel (e : α ≃ β) (S : Finset α) (m : Multiset (Finset α)) :
    IsoG (res S m) (res (S.map e.toEmbedding) (relabel e m)) := by
  refine ⟨e.subtypeEquiv (fun x => by simp), ?_⟩
  simp only [res, relabel, Multiset.filter_map, Multiset.map_map, Function.comp_def]
  rw [Multiset.filter_congr (q := (· ⊆ S)) (fun A _ => Finset.map_subset_map)]
  refine Multiset.map_congr rfl fun A _ => ?_
  ext ⟨x, hx⟩
  simp only [Finset.mem_map, Finset.mem_subtype, Equiv.toEmbedding_apply,
    Equiv.subtypeEquiv_apply, Subtype.exists, Subtype.mk.injEq]
  constructor
  · rintro ⟨y, hy, hyA, rfl⟩; exact ⟨y, hyA, rfl⟩
  · rintro ⟨y, hyA, rfl⟩
    exact ⟨y, by simpa using hx, hyA, rfl⟩

lemma resC_relabel (e : α ≃ β) (S : Finset α) (m : Multiset (Finset α)) :
    IsoG (resC S m) (resC (S.map e.toEmbedding) (relabel e m)) := by
  refine ⟨e.subtypeEquiv (fun x => by simp), ?_⟩
  simp only [resC, relabel, Multiset.filter_map, Multiset.map_map, Function.comp_def]
  rw [Multiset.filter_congr (q := fun A => ¬ A ⊆ S) (fun A _ => not_congr Finset.map_subset_map)]
  refine Multiset.map_congr rfl fun A _ => ?_
  ext ⟨x, hx⟩
  simp only [Finset.mem_map, Finset.mem_subtype, Equiv.toEmbedding_apply,
    Equiv.subtypeEquiv_apply, Subtype.exists, Subtype.mk.injEq]
  constructor
  · rintro ⟨y, hy, hyA, rfl⟩; exact ⟨y, hyA, rfl⟩
  · rintro ⟨y, hyA, rfl⟩
    exact ⟨y, by simpa using hx, hyA, rfl⟩

lemma valid_res {S : Finset α} {m : Multiset (Finset α)} (hv : VOn m) (h : Splits S m) :
    VOn (res S m) := by
  obtain ⟨h1, h2, h3⟩ := hv
  have card_sub : ∀ A : Finset α, A ⊆ S → (A.subtype (· ∈ S)).card = A.card := fun A hA => by
    rw [Finset.card_subtype]; congr 1; exact Finset.filter_true_of_mem hA
  refine ⟨fun A hA => ?_, fun A hA B hB => ?_, fun x => ?_⟩
  · simp only [res, Multiset.mem_map, Multiset.mem_filter] at hA
    obtain ⟨A', ⟨hA', hS⟩, rfl⟩ := hA
    rw [card_sub A' hS]; exact h1 A' hA'
  · simp only [res, Multiset.mem_map, Multiset.mem_filter] at hA hB
    obtain ⟨A', ⟨hA', -⟩, rfl⟩ := hA
    obtain ⟨B', ⟨hB', -⟩, rfl⟩ := hB
    rcases h2 A' hA' B' hB' with h | h | h
    · left
      exact Finset.disjoint_left.2 fun x hx hx' =>
        Finset.disjoint_left.1 h (Finset.mem_subtype.1 hx) (Finset.mem_subtype.1 hx')
    · right; left; exact Finset.subtype_mono h
    · right; right; exact Finset.subtype_mono h
  · obtain ⟨A, hA, hx⟩ := h3 x.1
    have hAS : A ⊆ S := (h A hA).resolve_right fun hd =>
      Finset.disjoint_left.1 hd hx x.2
    exact ⟨A.subtype (· ∈ S), Multiset.mem_map_of_mem _ (Multiset.mem_filter.2 ⟨hA, hAS⟩),
      by simpa using hx⟩

end Split


section Pieces

variable {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ]

lemma valid_resC {S : Finset α} {m : Multiset (Finset α)} (hv : VOn m) (h : Splits S m) :
    VOn (resC S m) := by
  obtain ⟨h1, h2, h3⟩ := hv
  have card_sub : ∀ A : Finset α, Disjoint A S → (A.subtype (· ∉ S)).card = A.card := fun A hA => by
    rw [Finset.card_subtype]; congr 1
    exact Finset.filter_true_of_mem fun x hx hxS => Finset.disjoint_left.1 hA hx hxS
  refine ⟨fun A hA => ?_, fun A hA B hB => ?_, fun x => ?_⟩
  · simp only [resC, Multiset.mem_map, Multiset.mem_filter] at hA
    obtain ⟨A', ⟨hA', hS⟩, rfl⟩ := hA
    rw [card_sub A' ((h A' hA').resolve_left hS)]; exact h1 A' hA'
  · simp only [resC, Multiset.mem_map, Multiset.mem_filter] at hA hB
    obtain ⟨A', ⟨hA', -⟩, rfl⟩ := hA
    obtain ⟨B', ⟨hB', -⟩, rfl⟩ := hB
    rcases h2 A' hA' B' hB' with h | h | h
    · left
      exact Finset.disjoint_left.2 fun x hx hx' =>
        Finset.disjoint_left.1 h (Finset.mem_subtype.1 hx) (Finset.mem_subtype.1 hx')
    · right; left; exact Finset.subtype_mono h
    · right; right; exact Finset.subtype_mono h
  · obtain ⟨A, hA, hx⟩ := h3 x.1
    have hAS : ¬ A ⊆ S := fun hAS => x.2 (hAS hx)
    exact ⟨A.subtype (· ∉ S), Multiset.mem_map_of_mem _ (Multiset.mem_filter.2 ⟨hA, hAS⟩),
      by simpa using hx⟩

lemma ne_empty_of_valid {m : Multiset (Finset α)} (hv : VOn m) {A : Finset α} (hA : A ∈ m) :
    A.Nonempty := by
  rw [← Finset.card_pos]
  have := hv.1 A hA
  rcases this with ⟨r, hr⟩; omega

/-- Restriction along an embedding. -/
lemma res_map (ι : α ↪ γ) (C : Finset α) (m₁ : Multiset (Finset α))
    (m₂ : Multiset (Finset γ)) (h₂ : ∀ A ∈ m₂, ¬ A ⊆ C.map ι) :
    IsoG (res C m₁) (res (C.map ι) (m₁.map (Finset.map ι) + m₂)) := by
  let f : {x // x ∈ C} → {z // z ∈ C.map ι} := fun x => ⟨ι x, Finset.mem_map_of_mem ι x.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      exact Subtype.ext (ι.injective (congrArg Subtype.val h))
    · rintro ⟨z, hz⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hz
      exact ⟨⟨x, hx⟩, rfl⟩
  refine ⟨Equiv.ofBijective f hf, ?_⟩
  simp only [res, relabel, Multiset.filter_add, Multiset.filter_map, Multiset.map_add,
    Multiset.map_map, Function.comp_def]
  rw [Multiset.filter_eq_nil.2 h₂, Multiset.map_zero, add_zero]
  rw [Multiset.filter_congr (q := (· ⊆ C)) (fun A _ => Finset.map_subset_map)]
  refine Multiset.map_congr rfl fun A _ => ?_
  ext ⟨z, hz⟩
  simp only [Finset.mem_map, Finset.mem_subtype, Equiv.toEmbedding_apply,
    Equiv.ofBijective_apply, Subtype.exists, Subtype.mk.injEq, f]
  constructor
  · rintro ⟨y, hy, hyA, rfl⟩; exact ⟨y, hyA, rfl⟩
  · rintro ⟨y, hyA, rfl⟩
    obtain ⟨x, hx, hxy⟩ := Finset.mem_map.1 hz
    have := ι.injective hxy; subst this
    exact ⟨x, hx, hyA, rfl⟩

lemma res_univ (m : Multiset (Finset α)) : IsoG (res Finset.univ m) m := by
  refine ⟨Equiv.subtypeUnivEquiv (fun x => Finset.mem_univ x), ?_⟩
  simp only [res, relabel, Multiset.map_map, Function.comp_def]
  rw [Multiset.filter_eq_self.2 (fun A _ => Finset.subset_univ A)]
  conv_rhs => rw [← Multiset.map_id m]
  refine Multiset.map_congr rfl fun A _ => ?_
  ext x; simp

/-- Rooted: the full set is a bag. -/
def Rooted {i j : ℕ} (t : Typ i j) : Prop :=
  Quot.lift (fun M : Fam i j => (Finset.univ : Finset (Fin i)) ∈ M.val) (by
    rintro M N ⟨σ, h⟩
    apply propext
    show Finset.univ ∈ M.val ↔ Finset.univ ∈ N.val
    rw [← h]
    show _ ↔ Finset.univ ∈ relabel σ M.val
    rw [mem_relabel, Finset.map_univ_equiv]) t

abbrev RT (i j : ℕ) := {t : Typ i j // Rooted t}

abbrev Piece := Σ u : ℕ × ℕ, RT u.1 u.2

lemma univ_mem_relabel (e : α ≃ β) (m : Multiset (Finset α)) :
    (Finset.univ : Finset β) ∈ relabel e m ↔ (Finset.univ : Finset α) ∈ m := by
  rw [mem_relabel, Finset.map_univ_equiv]

/-- The piece of a rooted family. -/
noncomputable def pc (i j : ℕ) (m : Multiset (Finset α)) (hi : Fintype.card α = i)
    (hj : Multiset.card m = j) (hv : VOn m) (hr : (Finset.univ : Finset α) ∈ m) : Piece :=
  ⟨(i, j), ⟨cls (Fintype.equivFinOfCardEq hi) m hv hj,
    (univ_mem_relabel (Fintype.equivFinOfCardEq hi) m).2 hr⟩⟩

lemma pc_iso {i j i' j' : ℕ} {m : Multiset (Finset α)} {m' : Multiset (Finset β)}
    (hi : Fintype.card α = i) (hj : Multiset.card m = j) (hv : VOn m)
    (hr : (Finset.univ : Finset α) ∈ m) (hi' : Fintype.card β = i')
    (hj' : Multiset.card m' = j') (hv' : VOn m') (hr' : (Finset.univ : Finset β) ∈ m')
    (h : IsoG m m') : pc i j m hi hj hv hr = pc i' j' m' hi' hj' hv' hr' := by
  obtain ⟨e, rfl⟩ := h
  have h1 : i = i' := by rw [← hi, ← hi']; exact Fintype.card_congr e
  have h2 : j = j' := by rw [← hj, ← hj', relabel_card]
  subst h1 h2
  unfold pc
  congr 2
  exact (cls_eq_iff _ _ _ _ _ _ _ _).2 ⟨e, rfl⟩

lemma iso_of_pc {i j : ℕ} {m : Multiset (Finset α)} {m' : Multiset (Finset β)}
    (hi : Fintype.card α = i) (hj : Multiset.card m = j) (hv : VOn m)
    (hr : (Finset.univ : Finset α) ∈ m) (hi' : Fintype.card β = i)
    (hj' : Multiset.card m' = j) (hv' : VOn m') (hr' : (Finset.univ : Finset β) ∈ m')
    (h : pc i j m hi hj hv hr = pc i j m' hi' hj' hv' hr') : IsoG m m' := by
  unfold pc at h
  have := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2)
  exact (cls_eq_iff (Fintype.equivFinOfCardEq hi) m hv hj (Fintype.equivFinOfCardEq hi') m' hv'
    hj').1 this

/-- Maximal bags. -/
def Mx (m : Multiset (Finset α)) : Finset (Finset α) :=
  m.toFinset.filter (fun B => ∀ C ∈ m, B ⊆ C → C = B)

lemma mem_Mx {m : Multiset (Finset α)} {B : Finset α} :
    B ∈ Mx m ↔ B ∈ m ∧ ∀ C ∈ m, B ⊆ C → C = B := by
  simp [Mx]

lemma splits_of_mx {m : Multiset (Finset α)} (hv : VOn m) {B : Finset α} (hB : B ∈ Mx m) :
    Splits B m := by
  rw [mem_Mx] at hB
  intro A hA
  rcases hv.2.1 A hA B hB.1 with h | h | h
  · right; exact h
  · left; exact h
  · left; rw [hB.2 A hA h]

open Classical in
/-- The piece of a maximal bag. -/
noncomputable def bt (m : Multiset (Finset α)) (B : Finset α) : Option Piece :=
  if h : VOn m ∧ B ∈ Mx m then
    some (pc B.card (Multiset.card (m.filter (· ⊆ B))) (res B m) (Fintype.card_coe B)
      (Multiset.card_map _ _) (valid_res h.1 (splits_of_mx h.1 h.2))
      (Multiset.mem_map.2 ⟨B, Multiset.mem_filter.2 ⟨(mem_Mx.1 h.2).1, subset_rfl⟩,
        by ext x; simp⟩))
  else none

/-- The multiset of pieces. -/
noncomputable def Φ (m : Multiset (Finset α)) : Multiset Piece := (Mx m).val.filterMap (bt m)

lemma filterMap_congr' {δ ε : Type} {f g : δ → Option ε} {s : Multiset δ}
    (h : ∀ x ∈ s, f x = g x) : s.filterMap f = s.filterMap g := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a s ih =>
    simp only [Multiset.filterMap_cons]
    rw [h a (Multiset.mem_cons_self a s),
      ih fun x hx => h x (Multiset.mem_cons_of_mem hx)]

end Pieces


section PhiLemmas

variable {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ]

/-- `Finset.map` along an embedding, as an embedding. -/
def mapE (ι : α ↪ γ) : Finset α ↪ Finset γ := ⟨Finset.map ι, Finset.map_injective ι⟩

lemma Mx_push (ι : α ↪ γ) (m : Multiset (Finset α)) :
    Mx (m.map (Finset.map ι)) = (Mx m).map (mapE ι) := by
  ext C
  simp only [mem_Mx, Finset.mem_map, Multiset.mem_map, mapE, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨A, hA, rfl⟩, hmax⟩
    refine ⟨A, ⟨hA, fun D hD hAD => ?_⟩, rfl⟩
    exact Finset.map_injective ι (hmax _ ⟨D, hD, rfl⟩ (Finset.map_subset_map.2 hAD))
  · rintro ⟨A, ⟨hA, hmax⟩, rfl⟩
    refine ⟨⟨A, hA, rfl⟩, ?_⟩
    rintro _ ⟨D, hD, rfl⟩ hAD
    rw [hmax D hD (Finset.map_subset_map.1 hAD)]

lemma Mx_add (m₁ m₂ : Multiset (Finset α))
    (h : ∀ A ∈ m₁, ∀ C ∈ m₂, ¬ A ⊆ C ∧ ¬ C ⊆ A) :
    Mx (m₁ + m₂) = Mx m₁ ∪ Mx m₂ := by
  ext B
  simp only [mem_Mx, Finset.mem_union, Multiset.mem_add]
  constructor
  · rintro ⟨hB | hB, hmax⟩
    · exact Or.inl ⟨hB, fun C hC => hmax C (Or.inl hC)⟩
    · exact Or.inr ⟨hB, fun C hC => hmax C (Or.inr hC)⟩
  · rintro (⟨hB, hmax⟩ | ⟨hB, hmax⟩)
    · refine ⟨Or.inl hB, fun C hC hBC => ?_⟩
      rcases hC with hC | hC
      · exact hmax C hC hBC
      · exact absurd hBC (h B hB C hC).1
    · refine ⟨Or.inr hB, fun C hC hBC => ?_⟩
      rcases hC with hC | hC
      · exact absurd hBC (h C hC B hB).2
      · exact hmax C hC hBC

lemma Mx_disj (m₁ m₂ : Multiset (Finset α))
    (h : ∀ A ∈ m₁, ∀ C ∈ m₂, ¬ A ⊆ C ∧ ¬ C ⊆ A) : Disjoint (Mx m₁) (Mx m₂) := by
  rw [Finset.disjoint_left]
  intro B h1 h2
  exact (h B (mem_Mx.1 h1).1 B (mem_Mx.1 h2).1).1 subset_rfl

lemma bt_push (ι : α ↪ γ) (m₁ : Multiset (Finset α)) (m₂ : Multiset (Finset γ)) (C : Finset α)
    (hv : VOn (m₁.map (Finset.map ι) + m₂)) (hv₁ : VOn m₁) (hC : C ∈ Mx m₁)
    (hC' : C.map ι ∈ Mx (m₁.map (Finset.map ι) + m₂))
    (h₂ : ∀ A ∈ m₂, ¬ A ⊆ C.map ι) :
    bt (m₁.map (Finset.map ι) + m₂) (C.map ι) = bt m₁ C := by
  unfold bt
  rw [dif_pos ⟨hv, hC'⟩, dif_pos ⟨hv₁, hC⟩]
  congr 1
  exact pc_iso _ _ _ _ _ _ _ _ (res_map ι C m₁ m₂ h₂).symm

lemma Φ_relabel (e : α ≃ β) {m : Multiset (Finset α)} (hv : VOn m) :
    Φ (relabel e m) = Φ m := by
  have hrel : relabel e m = m.map (Finset.map e.toEmbedding) + 0 := by
    rw [add_zero]; rfl
  unfold Φ
  rw [hrel, add_zero, Mx_push, Finset.map_val, Multiset.filterMap_map]
  refine filterMap_congr' fun C hC => ?_
  have h := bt_push e.toEmbedding m 0 C (by rw [add_zero]; exact valid_relabel e hv) hv hC
    (by rw [add_zero, Mx_push]; exact Finset.mem_map_of_mem _ hC) (by simp)
  rw [add_zero] at h
  exact h

lemma cross_comb {m₁ : Multiset (Finset α)} {m₂ : Multiset (Finset β)} (h₁ : VOn m₁)
    (h₂ : VOn m₂) : ∀ A ∈ m₁.map (Finset.map Function.Embedding.inl),
      ∀ C ∈ m₂.map (Finset.map Function.Embedding.inr), ¬ A ⊆ C ∧ ¬ C ⊆ A := by
  intro A hA C hC
  obtain ⟨A', hA', rfl⟩ := Multiset.mem_map.1 hA
  obtain ⟨C', hC', rfl⟩ := Multiset.mem_map.1 hC
  obtain ⟨a, ha⟩ := ne_empty_of_valid h₁ hA'
  obtain ⟨c, hc⟩ := ne_empty_of_valid h₂ hC'
  constructor
  · intro hs
    have := hs (Finset.mem_map_of_mem _ ha)
    simp at this
  · intro hs
    have := hs (Finset.mem_map_of_mem _ hc)
    simp at this

lemma Φ_comb {m₁ : Multiset (Finset α)} {m₂ : Multiset (Finset β)} (h₁ : VOn m₁)
    (h₂ : VOn m₂) : Φ (comb m₁ m₂) = Φ m₁ + Φ m₂ := by
  have hc := cross_comb h₁ h₂
  have hv := valid_comb h₁ h₂
  have hMx : Mx (comb m₁ m₂) = Finset.disjUnion (Mx (m₁.map (Finset.map Function.Embedding.inl)))
      (Mx (m₂.map (Finset.map Function.Embedding.inr))) (Mx_disj _ _ hc) := by
    rw [Finset.disjUnion_eq_union]; exact Mx_add _ _ hc
  unfold Φ
  rw [hMx, Finset.disjUnion_val, Multiset.filterMap_add, Mx_push, Mx_push, Finset.map_val,
    Finset.map_val, Multiset.filterMap_map, Multiset.filterMap_map]
  congr 1
  · refine filterMap_congr' fun C hC => ?_
    have hC' : C.map Function.Embedding.inl ∈ Mx (comb m₁ m₂) := by
      rw [hMx, Finset.mem_disjUnion, Mx_push]; exact Or.inl (Finset.mem_map_of_mem _ hC)
    exact bt_push _ m₁ _ C hv h₁ hC hC' fun A hA hs =>
      (hc _ (Multiset.mem_map_of_mem _ (mem_Mx.1 hC).1) A hA).2 hs
  · refine filterMap_congr' fun C hC => ?_
    have hcomm : comb m₁ m₂ = m₂.map (Finset.map Function.Embedding.inr) +
        m₁.map (Finset.map Function.Embedding.inl) := add_comm _ _
    have hC' : C.map Function.Embedding.inr ∈ Mx (comb m₁ m₂) := by
      rw [hMx, Finset.mem_disjUnion, Mx_push, Mx_push]
      exact Or.inr (Finset.mem_map_of_mem _ hC)
    show bt (comb m₁ m₂) (C.map Function.Embedding.inr) = bt m₂ C
    rw [hcomm] at hC' ⊢
    exact bt_push _ m₂ _ C (hcomm ▸ hv) h₂ hC hC' fun A hA hs =>
      (hc A hA _ (Multiset.mem_map_of_mem _ (mem_Mx.1 hC).1)).1 hs

lemma Mx_rooted {m : Multiset (Finset α)} (hr : (Finset.univ : Finset α) ∈ m) :
    Mx m = {Finset.univ} := by
  ext B
  simp only [mem_Mx, Finset.mem_singleton]
  constructor
  · rintro ⟨-, hmax⟩; exact (hmax _ hr (Finset.subset_univ B)).symm
  · rintro rfl
    exact ⟨hr, fun C _ hC => Finset.eq_univ_of_forall fun x => hC (Finset.mem_univ x)⟩

lemma Φ_rooted {m : Multiset (Finset α)} (hv : VOn m) (hr : (Finset.univ : Finset α) ∈ m) :
    Φ m = {pc (Fintype.card α) (Multiset.card m) m rfl rfl hv hr} := by
  unfold Φ
  rw [Mx_rooted hr]
  simp only [Finset.singleton_val]
  have hmx : (Finset.univ : Finset α) ∈ Mx m := by rw [Mx_rooted hr]; exact Finset.mem_singleton_self _
  obtain ⟨p, hbt, hp⟩ : ∃ p, bt m Finset.univ = some p ∧
      p = pc (Fintype.card α) (Multiset.card m) m rfl rfl hv hr :=
    ⟨_, by unfold bt; rw [dif_pos ⟨hv, hmx⟩]; rfl, pc_iso _ _ _ _ _ _ _ _ (res_univ m)⟩
  rw [← Multiset.cons_zero, Multiset.filterMap_cons_some _ _ _ hbt, Multiset.filterMap_zero, hp]
  rfl

lemma peel {m : Multiset (Finset α)} (hv : VOn m) {B : Finset α} (hB : B ∈ Mx m) :
    ∃ p, bt m B = some p ∧ Φ m = p ::ₘ Φ (resC B m) := by
  have hs := splits_of_mx hv hB
  have hres := valid_res hv hs
  have hresC := valid_resC hv hs
  have hroot : (Finset.univ : Finset {x // x ∈ B}) ∈ res B m :=
    Multiset.mem_map.2 ⟨B, Multiset.mem_filter.2 ⟨(mem_Mx.1 hB).1, subset_rfl⟩, by ext x; simp⟩
  refine ⟨_, by unfold bt; rw [dif_pos ⟨hv, hB⟩], ?_⟩
  conv_lhs => rw [← split_eq B m hs]
  rw [Φ_relabel _ (valid_comb hres hresC), Φ_comb hres hresC, Φ_rooted hres hroot,
    Multiset.singleton_add]
  congr 1
  exact pc_iso _ _ _ _ _ _ _ _ (IsoG.refl _)

end PhiLemmas


section Decomp

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

lemma Φ_zero : Φ (0 : Multiset (Finset α)) = 0 := by
  unfold Φ
  have : Mx (0 : Multiset (Finset α)) = ∅ := by ext B; simp [mem_Mx]
  rw [this]; rfl

lemma exists_mx {m : Multiset (Finset α)} {A : Finset α} (hA : A ∈ m) :
    ∃ B ∈ Mx m, A ⊆ B := by
  have hne : (m.toFinset.filter (A ⊆ ·)).Nonempty :=
    ⟨A, Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 hA, subset_rfl⟩⟩
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  rw [Finset.mem_filter, Multiset.mem_toFinset] at hB
  refine ⟨B, mem_Mx.2 ⟨hB.1, fun C hC hBC => ?_⟩, hB.2⟩
  have := hmax C (Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 hC, hB.2.trans hBC⟩)
  exact (Finset.eq_of_subset_of_card_le hBC this).symm

lemma isEmpty_of_zero {m : Multiset (Finset α)} (hv : VOn m) (h0 : m = 0) : IsEmpty α := by
  refine ⟨fun x => ?_⟩
  obtain ⟨A, hA, -⟩ := hv.2.2 x
  rw [h0] at hA; exact Multiset.notMem_zero _ hA

lemma eq_zero_of_isEmpty [IsEmpty α] {m : Multiset (Finset α)} (hv : VOn m) : m = 0 := by
  refine Multiset.eq_zero_of_forall_notMem fun A hA => ?_
  have := hv.1 A hA
  rw [Finset.eq_empty_of_isEmpty A, Finset.card_empty] at this
  exact Nat.not_odd_zero this

lemma Φ_ne_zero {m : Multiset (Finset α)} (hv : VOn m) (h0 : m ≠ 0) : Φ m ≠ 0 := by
  obtain ⟨A, hA⟩ := Multiset.exists_mem_of_ne_zero h0
  obtain ⟨B, hB, -⟩ := exists_mx hA
  obtain ⟨p, -, hp⟩ := peel hv hB
  rw [hp]; exact Multiset.cons_ne_zero

/-- The weight of a multiset of pieces: total marbles and bags. -/
def wt (X : Multiset Piece) : ℕ × ℕ :=
  ((X.map fun p => p.1.1).sum, (X.map fun p => p.1.2).sum)

lemma wt_cons (p : Piece) (X : Multiset Piece) :
    wt (p ::ₘ X) = (p.1.1 + (wt X).1, p.1.2 + (wt X).2) := by
  simp [wt]

lemma bt_fst {m : Multiset (Finset α)} {B : Finset α} {p : Piece} (h : bt m B = some p) :
    p.1 = (B.card, Multiset.card (m.filter (· ⊆ B))) := by
  unfold bt at h
  split_ifs at h
  rw [← Option.some.inj h]; rfl

theorem wt_Φ : ∀ (N : ℕ) (α : Type) [Fintype α] [DecidableEq α], Fintype.card α = N →
    ∀ m : Multiset (Finset α), VOn m → wt (Φ m) = (N, Multiset.card m) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro α _ _ hN m hv
  by_cases h0 : m = 0
  · subst h0
    have := isEmpty_of_zero hv rfl
    rw [Φ_zero, ← hN, Fintype.card_eq_zero]; simp [wt]
  · obtain ⟨A, hA⟩ := Multiset.exists_mem_of_ne_zero h0
    obtain ⟨B, hB, -⟩ := exists_mx hA
    obtain ⟨p, hbt, hp⟩ := peel hv hB
    have hs := splits_of_mx hv hB
    obtain ⟨b, hb⟩ := ne_empty_of_valid hv (mem_Mx.1 hB).1
    have hcB : B.card ≤ N := hN ▸ Finset.card_le_univ B
    have hcard : Fintype.card {x // x ∉ B} = N - B.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hN]
    have hlt : N - B.card < N := by
      have : 0 < B.card := Finset.card_pos.2 ⟨b, hb⟩
      omega
    have hrec := ih _ hlt {x // x ∉ B} hcard (resC B m) (valid_resC hv hs)
    rw [hp, wt_cons, hrec, bt_fst hbt]
    have hc : Multiset.card (resC B m) = Multiset.card (m.filter fun A => ¬ A ⊆ B) :=
      Multiset.card_map _ _
    rw [hc]
    have := Multiset.card_add (m.filter (· ⊆ B)) (m.filter fun A => ¬ A ⊆ B)
    rw [Multiset.filter_add_not] at this
    ext
    · show B.card + (N - B.card) = N; omega
    · show Multiset.card (m.filter (· ⊆ B)) + Multiset.card (m.filter fun A => ¬ A ⊆ B) = _
      exact this.symm

lemma iso_of_pc' {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {i j i' j' : ℕ} {m : Multiset (Finset α)} {m' : Multiset (Finset β)}
    (hi : Fintype.card α = i) (hj : Multiset.card m = j) (hv : VOn m)
    (hr : (Finset.univ : Finset α) ∈ m) (hi' : Fintype.card β = i')
    (hj' : Multiset.card m' = j') (hv' : VOn m') (hr' : (Finset.univ : Finset β) ∈ m')
    (h : pc i j m hi hj hv hr = pc i' j' m' hi' hj' hv' hr') : IsoG m m' := by
  have h1 : (i, j) = (i', j') := congrArg Sigma.fst h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
  exact iso_of_pc hi hj hv hr hi' hj' hv' hr' h

lemma iso_of_bt {m : Multiset (Finset α)} {m' : Multiset (Finset β)} {B : Finset α}
    {B' : Finset β} {p : Piece} (h : bt m B = some p) (h' : bt m' B' = some p) :
    IsoG (res B m) (res B' m') := by
  unfold bt at h h'
  split_ifs at h h'
  exact iso_of_pc' _ _ _ _ _ _ _ _ ((Option.some.inj h).trans (Option.some.inj h').symm)

theorem inj_Φ : ∀ (N : ℕ) (α : Type) [Fintype α] [DecidableEq α], Fintype.card α = N →
    ∀ (β : Type) [Fintype β] [DecidableEq β] (m : Multiset (Finset α))
      (m' : Multiset (Finset β)), VOn m → VOn m' → Φ m = Φ m' → IsoG m m' := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro α _ _ hN β _ _ m m' hv hv' hΦ
  by_cases h0 : m = 0
  · subst h0
    have h0' : m' = 0 := by
      by_contra hne
      exact Φ_ne_zero hv' hne (hΦ.symm.trans Φ_zero)
    subst h0'
    have := isEmpty_of_zero hv rfl
    have := isEmpty_of_zero hv' rfl
    exact ⟨Equiv.equivOfIsEmpty α β, by simp [relabel]⟩
  · obtain ⟨A, hA⟩ := Multiset.exists_mem_of_ne_zero h0
    obtain ⟨B, hB, -⟩ := exists_mx hA
    obtain ⟨p, hbt, hp⟩ := peel hv hB
    have hpm : p ∈ Φ m' := by rw [← hΦ, hp]; exact Multiset.mem_cons_self _ _
    obtain ⟨B', hB', hbt'⟩ := (Multiset.mem_filterMap _ _).1 hpm
    rw [Finset.mem_val] at hB'
    obtain ⟨p', hbt'', hp'⟩ := peel hv' hB'
    have hpp : p' = p := Option.some.inj (hbt''.symm.trans hbt')
    rw [hpp] at hp'
    have hrest : Φ (resC B m) = Φ (resC B' m') := by
      rw [hp, hp'] at hΦ; exact (Multiset.cons_inj_right p).1 hΦ
    obtain ⟨b, hb⟩ := ne_empty_of_valid hv (mem_Mx.1 hB).1
    have hcard : Fintype.card {x // x ∉ B} = N - B.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hN]
    have hlt : N - B.card < N := by
      have : 0 < B.card := Finset.card_pos.2 ⟨b, hb⟩
      have : B.card ≤ N := hN ▸ Finset.card_le_univ B
      omega
    have hs := splits_of_mx hv hB
    have hs' := splits_of_mx hv' hB'
    exact glue hs hs' (iso_of_bt hbt hbt')
      (ih _ hlt _ hcard _ _ _ (valid_resC hv hs) (valid_resC hv' hs') hrest)

end Decomp

lemma valid_empty : VOn (0 : Multiset (Finset (Fin 0))) :=
  ⟨fun _ h => absurd h (Multiset.notMem_zero _), fun _ h => absurd h (Multiset.notMem_zero _),
    fun x => x.elim0⟩

lemma pc_mk {i j : ℕ} (M : Fam i j) (hr : (Finset.univ : Finset (Fin i)) ∈ M.val) :
    pc i j M.val (Fintype.card_fin i) M.2.2 M.2.1 hr = ⟨(i, j), ⟨Quot.mk _ M, hr⟩⟩ := by
  unfold pc
  congr 2
  rw [← cls_mk M]
  exact (cls_eq_iff _ _ _ _ _ _ _ _).2 (IsoG.refl _)

theorem surj_Φ (X : Multiset Piece) : ∃ N, ∃ m : Multiset (Finset (Fin N)), VOn m ∧ Φ m = X := by
  induction X using Multiset.induction_on with
  | empty => exact ⟨0, 0, valid_empty, Φ_zero⟩
  | cons p X ih =>
    obtain ⟨N, m, hv, hΦ⟩ := ih
    obtain ⟨⟨i, j⟩, t, ht⟩ := p
    induction t using Quot.ind with
    | mk M =>
    have hr : (Finset.univ : Finset (Fin i)) ∈ M.val := ht
    have hvM : VOn M.val := M.2.1
    refine ⟨i + N, relabel finSumFinEquiv (comb M.val m),
      valid_relabel _ (valid_comb hvM hv), ?_⟩
    rw [Φ_relabel _ (valid_comb hvM hv), Φ_comb hvM hv, Φ_rooted hvM hr, hΦ,
      Multiset.singleton_add]
    congr 1
    rw [← pc_mk M hr]
    exact pc_iso _ _ _ _ _ _ _ _ (IsoG.refl _)


section Rooted

variable {α β γ δ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]

/-- Odd and nested, with no covering condition. -/
def PV (m : Multiset (Finset α)) : Prop :=
  (∀ A ∈ m, Odd A.card) ∧ (∀ A ∈ m, ∀ B ∈ m, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)

lemma pv_map (ι : α ↪ β) {m : Multiset (Finset α)} (h : PV m) : PV (m.map (Finset.map ι)) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun A hA => ?_, fun A hA B hB => ?_⟩
  · obtain ⟨A', hA', rfl⟩ := Multiset.mem_map.1 hA
    rw [Finset.card_map]; exact h1 A' hA'
  · obtain ⟨A', hA', rfl⟩ := Multiset.mem_map.1 hA
    obtain ⟨B', hB', rfl⟩ := Multiset.mem_map.1 hB
    rcases h2 A' hA' B' hB' with h | h | h
    · left; exact (Finset.disjoint_map _).2 h
    · right; left; exact Finset.map_subset_map.2 h
    · right; right; exact Finset.map_subset_map.2 h

lemma valid_root {m : Multiset (Finset α)} (h : PV m) (hα : Odd (Fintype.card α)) :
    VOn ((Finset.univ : Finset α) ::ₘ m) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun A hA => ?_, fun A hA B hB => ?_, fun x => ⟨_, Multiset.mem_cons_self _ _,
    Finset.mem_univ x⟩⟩
  · rcases Multiset.mem_cons.1 hA with rfl | hA
    · rwa [Finset.card_univ]
    · exact h1 A hA
  · rcases Multiset.mem_cons.1 hA with rfl | hA
    · right; right; exact Finset.subset_univ _
    · rcases Multiset.mem_cons.1 hB with rfl | hB
      · right; left; exact Finset.subset_univ _
      · exact h2 A hA B hB

lemma isoG_cons_univ {m : Multiset (Finset α)} {m' : Multiset (Finset β)} (h : IsoG m m') :
    IsoG ((Finset.univ : Finset α) ::ₘ m) ((Finset.univ : Finset β) ::ₘ m') := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨e, by rw [relabel_cons, Finset.map_univ_equiv]⟩

/-- The union of all bags. -/
def supp (m : Multiset (Finset α)) : Finset α := m.toFinset.sup id

lemma mem_supp {m : Multiset (Finset α)} {x : α} : x ∈ supp m ↔ ∃ A ∈ m, x ∈ A := by
  simp [supp, Finset.mem_sup]

lemma supp_relabel (e : α ≃ β) (m : Multiset (Finset α)) :
    supp (relabel e m) = (supp m).map e.toEmbedding := by
  ext x
  rw [mem_supp, Finset.mem_map_equiv, mem_supp]
  constructor
  · rintro ⟨A, hA, hx⟩
    refine ⟨_, mem_relabel.1 hA, ?_⟩
    simpa using hx
  · rintro ⟨A, hA, hx⟩
    refine ⟨A.map e.toEmbedding, Multiset.mem_map_of_mem _ hA, ?_⟩
    simpa using hx

lemma comb_zero (M : Multiset (Finset β)) :
    comb M (0 : Multiset (Finset γ)) = M.map (Finset.map Function.Embedding.inl) + 0 := rfl

lemma supp_comb0 {M : Multiset (Finset β)} (hv : VOn M) :
    supp (comb M (0 : Multiset (Finset γ))) = (Finset.univ : Finset β).map Function.Embedding.inl := by
  ext x
  rw [mem_supp, comb_zero, add_zero]
  constructor
  · rintro ⟨A, hA, hx⟩
    obtain ⟨A', -, rfl⟩ := Multiset.mem_map.1 hA
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
    exact Finset.mem_map_of_mem _ (Finset.mem_univ y)
  · intro hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨A, hA, hy⟩ := hv.2.2 y
    exact ⟨_, Multiset.mem_map_of_mem _ hA, Finset.mem_map_of_mem _ hy⟩

lemma res_comb0 {M : Multiset (Finset β)} :
    IsoG M (res ((Finset.univ : Finset β).map Function.Embedding.inl)
      (comb M (0 : Multiset (Finset γ)))) := by
  rw [comb_zero]
  exact (res_univ M).symm.trans (res_map _ _ M 0 (fun A hA => absurd hA (Multiset.notMem_zero _)))

lemma comb0_iso {M : Multiset (Finset β)} {M' : Multiset (Finset δ)} (hv : VOn M) (hv' : VOn M')
    (h : IsoG ((Finset.univ : Finset (β ⊕ γ)) ::ₘ comb M (0 : Multiset (Finset γ)))
      ((Finset.univ : Finset (δ ⊕ α)) ::ₘ comb M' (0 : Multiset (Finset α)))) :
    Fintype.card β = Fintype.card δ ∧ IsoG M M' := by
  obtain ⟨σ, hσ⟩ := h
  rw [relabel_cons, Finset.map_univ_equiv] at hσ
  have hX := (Multiset.cons_inj_right _).1 hσ
  have hS := supp_relabel σ (comb M (0 : Multiset (Finset γ)))
  rw [hX, supp_comb0 hv, supp_comb0 hv'] at hS
  refine ⟨?_, ?_⟩
  · have := congrArg Finset.card hS
    simp only [Finset.card_map, Finset.card_univ] at this
    exact this.symm
  · have h1 := res_relabel σ ((Finset.univ : Finset β).map Function.Embedding.inl)
      (comb M (0 : Multiset (Finset γ)))
    rw [hX, ← hS] at h1
    exact (res_comb0.trans h1).trans res_comb0.symm

lemma pv_of_valid {m : Multiset (Finset α)} (hv : VOn m) : PV m := ⟨hv.1, hv.2.1⟩

lemma pv_erase {m : Multiset (Finset α)} (h : PV m) (A : Finset α) : PV (m.erase A) :=
  ⟨fun B hB => h.1 B (Multiset.mem_of_mem_erase hB),
    fun B hB C hC => h.2 B (Multiset.mem_of_mem_erase hB) C (Multiset.mem_of_mem_erase hC)⟩

lemma valid_res_supp {m : Multiset (Finset α)} (h : PV m) : VOn (res (supp m) m) := by
  obtain ⟨h1, h2⟩ := h
  set S := supp m
  have hsub : ∀ A ∈ m, A ⊆ S := fun A hA x hx => mem_supp.2 ⟨A, hA, hx⟩
  have card_sub : ∀ A : Finset α, A ⊆ S → (A.subtype (· ∈ S)).card = A.card := fun A hA => by
    rw [Finset.card_subtype]; congr 1; exact Finset.filter_true_of_mem hA
  refine ⟨fun A hA => ?_, fun A hA B hB => ?_, fun x => ?_⟩
  · simp only [res, Multiset.mem_map, Multiset.mem_filter] at hA
    obtain ⟨A', ⟨hA', hS⟩, rfl⟩ := hA
    rw [card_sub A' hS]; exact h1 A' hA'
  · simp only [res, Multiset.mem_map, Multiset.mem_filter] at hA hB
    obtain ⟨A', ⟨hA', -⟩, rfl⟩ := hA
    obtain ⟨B', ⟨hB', -⟩, rfl⟩ := hB
    rcases h2 A' hA' B' hB' with h | h | h
    · left
      exact Finset.disjoint_left.2 fun x hx hx' =>
        Finset.disjoint_left.1 h (Finset.mem_subtype.1 hx) (Finset.mem_subtype.1 hx')
    · right; left; exact Finset.subtype_mono h
    · right; right; exact Finset.subtype_mono h
  · obtain ⟨A, hA, hx⟩ := mem_supp.1 x.2
    exact ⟨A.subtype (· ∈ S), Multiset.mem_map_of_mem _ (Multiset.mem_filter.2 ⟨hA, hsub A hA⟩),
      by simpa using hx⟩

lemma card_res_supp (m : Multiset (Finset α)) :
    Multiset.card (res (supp m) m) = Multiset.card m := by
  rw [res, Multiset.card_map, Multiset.filter_eq_self.2]
  intro A hA x hx; exact mem_supp.2 ⟨A, hA, hx⟩

lemma root_decomp {m : Multiset (Finset α)} (hr : (Finset.univ : Finset α) ∈ m) :
    IsoG ((Finset.univ : Finset ({x // x ∈ supp (m.erase Finset.univ)} ⊕
      {x // x ∉ supp (m.erase Finset.univ)})) ::ₘ
      comb (res (supp (m.erase Finset.univ)) (m.erase Finset.univ))
        (0 : Multiset (Finset {x // x ∉ supp (m.erase Finset.univ)}))) m := by
  set m₀ := m.erase Finset.univ
  set S := supp m₀
  have hsub : ∀ A ∈ m₀, A ⊆ S := fun A hA x hx => mem_supp.2 ⟨A, hA, hx⟩
  have hC : resC S m₀ = 0 := by
    rw [resC, Multiset.filter_eq_nil.2 (fun A hA h => h (hsub A hA)), Multiset.map_zero]
  have hsplit := isoG_split S m₀ (fun A hA => Or.inl (hsub A hA))
  rw [hC] at hsplit
  have := isoG_cons_univ hsplit
  rwa [Multiset.cons_erase hr] at this

end Rooted


instance fam_finite (n k : ℕ) : Finite (Fam n k) :=
  Finite.of_injective (β := Sym (Finset (Fin n)) k)
    (fun M : Fam n k => (⟨M.val, M.2.2⟩ : Sym (Finset (Fin n)) k)) (by
    intro M N h
    apply Subtype.ext
    exact congrArg (fun x : Sym (Finset (Fin n)) k => (x : Multiset (Finset (Fin n)))) h)

instance typ_finite (n k : ℕ) : Finite (Typ n k) :=
  Finite.of_surjective (Quot.mk _) (fun t => Quot.exists_rep t)

lemma card_split (i : ℕ) (s : Fin (i + 1)) : Fintype.card (Fin s ⊕ Fin (i - s)) = i := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; have := s.2; omega

lemma pv_comb0 {s : ℕ} {γ : Type} [Fintype γ] [DecidableEq γ] {M : Multiset (Finset (Fin s))}
    (hv : VOn M) : PV (comb M (0 : Multiset (Finset γ))) := by
  rw [comb_zero, add_zero]; exact pv_map _ (pv_of_valid hv)

/-- Add the full bag to a family on `s ≤ i` marbles. -/
noncomputable def Gf {i j : ℕ} (hi : Odd i) (hj : 1 ≤ j) (s : Fin (i + 1)) (M : Fam s (j - 1)) :
    RT i j :=
  ⟨cls (Fintype.equivFinOfCardEq (card_split i s))
      ((Finset.univ : Finset (Fin s ⊕ Fin (i - s))) ::ₘ
        comb M.val (0 : Multiset (Finset (Fin (i - s)))))
      (valid_root (pv_comb0 M.2.1) (by rw [card_split]; exact hi))
      (by rw [Multiset.card_cons, comb_card, M.2.2]; simp; omega),
    (univ_mem_relabel _ _).2 (Multiset.mem_cons_self _ _)⟩

noncomputable def Gq {i j : ℕ} (hi : Odd i) (hj : 1 ≤ j) (p : Σ s : Fin (i + 1), Typ s (j - 1)) :
    RT i j :=
  Quot.lift (Gf hi hj p.1) (fun M N h => Subtype.ext (by
    unfold Gf; dsimp only
    exact (cls_eq_iff _ _ _ _ _ _ _ _).2 (isoG_cons_univ (isoG_comb h (IsoG.refl _))))) p.2

lemma Gq_inj {i j : ℕ} (hi : Odd i) (hj : 1 ≤ j) : Function.Injective (Gq hi hj) := by
  rintro ⟨s, t⟩ ⟨s', t'⟩ h
  induction t using Quot.ind with
  | mk M =>
  induction t' using Quot.ind with
  | mk M' =>
  have h1 : (Gf hi hj s M).val = (Gf hi hj s' M').val := congrArg Subtype.val h
  unfold Gf at h1; dsimp only at h1
  have h2 := (cls_eq_iff _ _ _ _ _ _ _ _).1 h1
  obtain ⟨hc, hiso⟩ := comb0_iso M.2.1 M'.2.1 h2
  simp only [Fintype.card_fin] at hc
  obtain rfl : s = s' := Fin.ext hc
  have : (Quot.mk Iso M : Typ s (j - 1)) = Quot.mk Iso M' := Quot.sound hiso
  rw [this]

lemma zero_iso {γ δ : Type} [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    (h : Fintype.card γ = Fintype.card δ) :
    IsoG (0 : Multiset (Finset γ)) (0 : Multiset (Finset δ)) :=
  ⟨Fintype.equivOfCardEq h, by simp [relabel]⟩

lemma Gq_surj {i j : ℕ} (hi : Odd i) (hj : 1 ≤ j) : Function.Surjective (Gq hi hj) := by
  rintro ⟨t, ht⟩
  induction t using Quot.ind with
  | mk M =>
  have hr : (Finset.univ : Finset (Fin i)) ∈ M.val := ht
  set m₀ := M.val.erase Finset.univ
  set S := supp m₀
  have hsi : S.card < i + 1 := by
    have := Finset.card_le_univ S; rw [Fintype.card_fin] at this; omega
  have hcN : Multiset.card (res S m₀) = j - 1 := by
    rw [card_res_supp, Multiset.card_erase_of_mem hr, M.2.2]; rfl
  have hvN : VOn (res S m₀) := valid_res_supp (pv_erase (pv_of_valid M.2.1) _)
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let N : Fam (⟨S.card, hsi⟩ : Fin (i + 1)) (j - 1) :=
    ⟨relabel e (res S m₀), valid_relabel e hvN, by rw [relabel_card]; exact hcN⟩
  refine ⟨⟨⟨S.card, hsi⟩, Quot.mk _ N⟩, Subtype.ext ?_⟩
  change (Gf hi hj _ N).val = _
  unfold Gf; dsimp only
  rw [← cls_mk M]
  refine (cls_eq_iff _ _ _ _ _ _ _ _).2 ?_
  have hc0 : Fintype.card (Fin (i - S.card)) = Fintype.card {x // x ∉ S} := by
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  exact (isoG_cons_univ (isoG_comb (IsoG.of_relabel e (res S m₀)).symm (zero_iso hc0))).trans
    (root_decomp hr)

lemma card_RT (i j : ℕ) (hj : 1 ≤ j) : Nat.card (RT i j) = T f i j := by
  unfold T
  split_ifs with hi
  · rw [← Nat.card_congr (Equiv.ofBijective (Gq hi hj) ⟨Gq_inj hi hj, Gq_surj hi hj⟩),
      Nat.card_sigma, Fin.sum_univ_eq_sum_range (fun s => Nat.card (Typ s (j - 1))) (i + 1)]
    rfl
  · have : IsEmpty (RT i j) := by
      refine ⟨fun ⟨t, ht⟩ => ?_⟩
      induction t using Quot.ind with
      | mk M =>
      have hr : (Finset.univ : Finset (Fin i)) ∈ M.val := ht
      have := M.2.1.1 _ hr
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact hi this
    exact Nat.card_of_isEmpty


/-- Isomorphism types are multisets of rooted pieces of the right weight. -/
noncomputable def toX (n k : ℕ) : Typ n k → {X : Multiset Piece // wt X = (n, k)} :=
  Quot.lift (fun M : Fam n k => ⟨Φ M.val, by
    rw [wt_Φ n (Fin n) (Fintype.card_fin n) M.val M.2.1, M.2.2]⟩) (by
    rintro M N ⟨σ, hσ⟩
    apply Subtype.ext
    show Φ M.val = Φ N.val
    rw [← hσ]
    exact (Φ_relabel σ M.2.1).symm)

lemma toX_bij (n k : ℕ) : Function.Bijective (toX n k) := by
  constructor
  · intro t t' h
    induction t using Quot.ind with
    | mk M =>
    induction t' using Quot.ind with
    | mk M' =>
    have h1 : Φ M.val = Φ M'.val := congrArg Subtype.val h
    exact Quot.sound (inj_Φ n (Fin n) (Fintype.card_fin n) (Fin n) M.val M'.val M.2.1 M'.2.1 h1)
  · rintro ⟨X, hX⟩
    obtain ⟨N, m, hv, hΦ⟩ := surj_Φ X
    have hw := wt_Φ N (Fin N) (Fintype.card_fin N) m hv
    rw [hΦ, hX] at hw
    obtain ⟨rfl, hk⟩ := Prod.mk.inj hw
    exact ⟨Quot.mk _ ⟨m, hv, hk.symm⟩, Subtype.ext hΦ⟩

lemma f_eq (n k : ℕ) : f n k = Nat.card {X : Multiset Piece // wt X = (n, k)} :=
  Nat.card_congr (Equiv.ofBijective _ (toX_bij n k))

section Count

lemma rt_pos {i j : ℕ} (t : RT i j) : 1 ≤ i ∧ 1 ≤ j := by
  obtain ⟨t, ht⟩ := t
  induction t using Quot.ind with
  | mk M =>
  have hr : (Finset.univ : Finset (Fin i)) ∈ M.val := ht
  have h1 := M.2.1.1 _ hr
  rw [Finset.card_univ, Fintype.card_fin] at h1
  refine ⟨h1.pos, ?_⟩
  rw [← M.2.2]
  exact Multiset.card_pos_iff_exists_mem.2 ⟨_, hr⟩

variable (n k : ℕ)

/-- Index of size classes `(u.1 + 1, u.2 + 1)`. -/
abbrev Q := Fin n × Fin k

abbrev SQ (u : Q n k) := RT (u.1.val + 1) (u.2.val + 1)

abbrev P' := Σ u : Q n k, SQ n k u

noncomputable instance (u : Q n k) : Fintype (SQ n k u) := Fintype.ofFinite _

noncomputable instance (u : Q n k) : DecidableEq (SQ n k u) := Classical.decEq _

def ιP (q : P' n k) : Piece := ⟨((q.1.1 : ℕ) + 1, (q.1.2 : ℕ) + 1), q.2⟩

lemma ιP_inj : Function.Injective (ιP n k) := by
  rintro ⟨⟨a, b⟩, t⟩ ⟨⟨a', b'⟩, t'⟩ h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
  simp only [Prod.mk.injEq, add_left_inj] at h1
  obtain ⟨h1a, h1b⟩ := h1
  obtain rfl := Fin.ext h1a
  obtain rfl := Fin.ext h1b
  obtain rfl : t = t' := eq_of_heq h2
  rfl

lemma lift_ms {α β : Type} (g : α → β) :
    ∀ X : Multiset β, (∀ p ∈ X, ∃ q, g q = p) → ∃ Y : Multiset α, Y.map g = X := by
  intro X
  induction X using Multiset.induction_on with
  | empty => intro _; exact ⟨0, rfl⟩
  | cons p X ih =>
    intro h
    obtain ⟨Y, hY⟩ := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    obtain ⟨q, hq⟩ := h p (Multiset.mem_cons_self _ _)
    exact ⟨q ::ₘ Y, by rw [Multiset.map_cons, hY, hq]⟩

/-- Step 1: only size classes up to `(n, k)` occur. -/
lemma card_step1 : Nat.card {X : Multiset Piece // wt X = (n, k)} =
    Nat.card {Y : Multiset (P' n k) // wt (Y.map (ιP n k)) = (n, k)} := by
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun Y => ⟨Y.1.map (ιP n k), Y.2⟩) ⟨?_, ?_⟩)
  · intro Y Y' h
    exact Subtype.ext (Multiset.map_injective (ιP_inj n k) (congrArg Subtype.val h))
  · rintro ⟨X, hX⟩
    have hle : ∀ p ∈ X, ∃ q, ιP n k q = p := by
      rintro ⟨⟨i, j⟩, t⟩ hp
      obtain ⟨hi, hj⟩ := rt_pos t
      have h1 : i ≤ n := by
        have := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (fun p : Piece => p.1.1) hp)
        have h' : (wt X).1 = n := by rw [hX]
        exact this.trans h'.le
      have h2 : j ≤ k := by
        have := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (fun p : Piece => p.1.2) hp)
        have h' : (wt X).2 = k := by rw [hX]
        exact this.trans h'.le
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      exact ⟨⟨(⟨i', by omega⟩, ⟨j', by omega⟩), t⟩, rfl⟩
    obtain ⟨Y, hY⟩ := lift_ms _ X hle
    exact ⟨⟨Y, by rw [hY]; exact hX⟩, Subtype.ext hY⟩

/-- Multisets on a sigma type as families of multisets. -/
noncomputable def EM : Multiset (P' n k) ≃ ((u : Q n k) → Multiset (SQ n k u)) :=
  Multiset.toFinsupp.toEquiv.trans (Finsupp.sigmaFinsuppEquivPiFinsupp.trans
    (Equiv.piCongrRight fun _ => Multiset.toFinsupp.toEquiv.symm))

lemma count_EM (Y : Multiset (P' n k)) (u : Q n k) (s : SQ n k u) :
    (EM n k Y u).count s = Y.count ⟨u, s⟩ := by
  have : Multiset.toFinsupp (EM n k Y u) = Finsupp.sigmaFinsuppEquivPiFinsupp
      (Multiset.toFinsupp Y) u := by
    simp [EM]
  rw [← Multiset.toFinsupp_apply, this, Finsupp.sigmaFinsuppEquivPiFinsupp_apply,
    Multiset.toFinsupp_apply]

lemma card_eq_sum_count {α : Type} [Fintype α] [DecidableEq α] (m : Multiset α) :
    Multiset.card m = ∑ a, m.count a := by
  rw [← Multiset.toFinset_sum_count_eq]
  exact Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by
    rw [Multiset.mem_toFinset] at ha; exact Multiset.count_eq_zero.2 ha

lemma wsum (w : Q n k → ℕ) (Y : Multiset (P' n k)) :
    (Y.map fun q => w q.1).sum = ∑ u, w u * Multiset.card (EM n k Y u) := by
  rw [Finset.sum_multiset_map_count]
  rw [Finset.sum_subset (Finset.subset_univ Y.toFinset) fun a _ ha => by
    rw [Multiset.mem_toFinset] at ha; rw [Multiset.count_eq_zero.2 ha, zero_smul]]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [card_eq_sum_count, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [count_EM, smul_eq_mul, mul_comm]

/-- The weight conditions on a family of multisets. -/
def WF (F : (u : Q n k) → Multiset (SQ n k u)) : Prop :=
  (∑ u, (u.1.val + 1) * Multiset.card (F u)) = n ∧ (∑ u, (u.2.val + 1) * Multiset.card (F u)) = k

lemma card_step2 : Nat.card {Y : Multiset (P' n k) // wt (Y.map (ιP n k)) = (n, k)} =
    Nat.card {F : (u : Q n k) → Multiset (SQ n k u) // WF n k F} := by
  refine Nat.card_congr ((EM n k).subtypeEquiv fun Y => ?_)
  have h1 := wsum n k (fun u => u.1.val + 1) Y
  have h2 := wsum n k (fun u => u.2.val + 1) Y
  simp only [wt, Multiset.map_map, Function.comp_def, ιP] at h1 h2 ⊢
  rw [WF, ← h1, ← h2, Prod.mk.injEq]

lemma hbd (F : {F : (u : Q n k) → Multiset (SQ n k u) // WF n k F}) (u : Q n k) :
    Multiset.card (F.1 u) < k + 1 := by
  have := Finset.single_le_sum (f := fun u => (u.2.val + 1) * Multiset.card (F.1 u))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
  rw [F.2.2] at this
  have : Multiset.card (F.1 u) ≤ (u.2.val + 1) * Multiset.card (F.1 u) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  omega

/-- The profile of a family. -/
def prof (F : {F : (u : Q n k) → Multiset (SQ n k u) // WF n k F}) :
    {a : Profile n k // Fits a} :=
  ⟨fun u => ⟨Multiset.card (F.1 u), hbd n k F u⟩, F.2⟩

/-- The families with a given profile. -/
def efib (a : {a : Profile n k // Fits a}) :
    {F : {F : (u : Q n k) → Multiset (SQ n k u) // WF n k F} // prof n k F = a} ≃
      ((u : Q n k) → Sym (SQ n k u) (a.1 u).val) where
  toFun F u := ⟨F.1.1 u, congrArg (fun b : {a : Profile n k // Fits a} => (b.1 u).val) F.2⟩
  invFun G := ⟨⟨fun u => (G u).1, by
      have hc : ∀ u, Multiset.card (G u).1 = (a.1 u).val := fun u => (G u).2
      simp only [WF, hc]; exact a.2⟩, by
      apply Subtype.ext; funext u; apply Fin.ext; exact (G u).2⟩
  left_inv F := rfl
  right_inv G := rfl

open Classical in
lemma card_step3 : Nat.card {F : (u : Q n k) → Multiset (SQ n k u) // WF n k F} =
    ∑ a ∈ (Finset.univ : Finset (Profile n k)).filter Fits,
      ∏ u, Nat.multichoose (T f (u.1.val + 1) (u.2.val + 1)) (a u).val := by
  have hfin : ∀ a, Finite {F : {F : (u : Q n k) → Multiset (SQ n k u) // WF n k F} //
      prof n k F = a} := fun a => Finite.of_equiv _ (efib n k a).symm
  have hfib : ∀ a : {a : Profile n k // Fits a},
      Nat.card {F // prof n k F = a} = ∏ u, Nat.multichoose (T f (u.1.val + 1) (u.2.val + 1))
        (a.1 u).val := by
    intro a
    rw [Nat.card_congr (efib n k a), Nat.card_pi]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [Nat.card_eq_fintype_card, Sym.card_sym_eq_multichoose, ← Nat.card_eq_fintype_card,
      card_RT _ _ (Nat.succ_pos _)]
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (prof n k)), Nat.card_sigma]
  simp_rw [hfib]
  symm
  apply Finset.sum_subtype
  intro a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

end Count

theorem main_stmt : ∀ n k : ℕ, f n k = R f n k := by
  intro n k
  rw [f_eq, card_step1, card_step2, card_step3]
  rfl

end OMA.P_mo_196419_c2

theorem OMA.solution : type_of% @OMA.S_mo_196419_c2.main :=
  OMA.P_mo_196419_c2.main_stmt
