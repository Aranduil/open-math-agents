import OMAStatements.S_arxiv_2406_16647
import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Combinatorics.Graph.Maps
import Mathlib.Order.WellQuasiOrder
import Mathlib.Data.Countable.Basic
import Mathlib.Logic.Equiv.List
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Push

open OMA.S_arxiv_2406_16647
open Graph

namespace OMA.R_arxiv_2406_16647_R2

def H1 : Prop :=
  ∀ L : ℕ → Graph ℕ (Sym2 ℕ), (∀ i, V(L i).Finite) → (∀ i, E(L i).Finite) →
    ∃ i j, i < j ∧ ∃ K ≤ L j, ∃ C ⊆ E(K),
      let M := (K.map fun x => {y | Relation.ReflTransGen
        (fun a b => ∃ e ∈ C, K.IsLink e a b) x y}).deleteEdges C
      ∃ (v : V(L i) ≃ V(M)) (e : E(L i) ≃ E(M)),
        ∀ (t : E(L i)) (a b : V(L i)), (L i).IsLink t a b ↔ M.IsLink (e t) (v a) (v b)

def H2 : Prop :=
  ∀ (H G : FiniteGraph) (A D : Graph ℕ (Sym2 ℕ)),
    V(A) = Set.Iio H.1 → V(D) = Set.Iio G.1 →
    (∀ a b : Fin H.1, A.Adj a b ↔ H.2.Adj a b) →
    (∀ a b : Fin G.1, D.Adj a b ↔ G.2.Adj a b) →
    ∀ K ≤ D, ∀ C : Set (Sym2 ℕ),
      let M := (K.map fun x => {y | Relation.ReflTransGen
        (fun a b => ∃ e ∈ C, K.IsLink e a b) x y}).deleteEdges C
      ∀ v : V(A) ↪ V(M), (∀ a b : V(A), A.Adj a b → M.Adj (v a) (v b)) →
        IsMinor H G

theorem represent (H : FiniteGraph) :
    ∃ A : Graph ℕ (Sym2 ℕ), V(A) = Set.Iio H.1 ∧ E(A).Finite ∧
      ∀ a b : Fin H.1, A.Adj a b ↔ H.2.Adj a b := by
  let R (x y : ℕ) := ∃ (a b : Fin H.1), a.val = x ∧ b.val = y ∧ H.2.Adj a b
  let A : Graph ℕ (Sym2 ℕ) := {
    vertexSet := Set.Iio H.1
    IsLink := fun e x y => e = s(x,y) ∧ R x y
    isLink_symm := by
      intro e _
      constructor
      rintro x y ⟨rfl, a, b, rfl, rfl, h⟩
      exact ⟨Sym2.eq_swap, b, a, rfl, rfl, h.symm⟩
    eq_or_eq_of_isLink_of_isLink := by
      rintro e x y a b ⟨rfl, _⟩ ⟨he, _⟩
      exact (Sym2.eq_iff.mp he).imp And.left And.left
    left_mem_of_isLink := by
      rintro e x y ⟨_, a, b, rfl, rfl, _⟩
      exact a.isLt }
  refine ⟨A, rfl, ?_, ?_⟩
  · apply (Set.finite_range (fun p : Fin H.1 × Fin H.1 => s(p.1.val, p.2.val))).subset
    rintro e ⟨x, y, rfl, a, b, rfl, rfl, _⟩
    exact ⟨(a,b), rfl⟩
  · intro a b
    constructor
    · rintro ⟨e, _, u, v, hu, hv, h⟩
      rwa [← Fin.ext hu, ← Fin.ext hv]
    · exact fun h => ⟨_, rfl, a, b, rfl, rfl, h⟩

private theorem wqo (h₁ : H1) (h₂ : H2) : WellQuasiOrdered IsMinor := by
  intro F
  choose A hv he ha using fun i => represent (F i)
  obtain ⟨i,j,hij,K,hK,C,_,v,e,iso⟩ := h₁ A
    (fun i => by rw [hv]; exact Set.finite_Iio _) he
  refine ⟨i,j,hij,h₂ _ _ _ _ (hv i) (hv j) (ha i) (ha j) K hK C v.toEmbedding ?_⟩
  rintro a b ⟨t,ht⟩
  exact ⟨_, (iso ⟨t, ht.edge_mem⟩ a b).mp ht⟩

private theorem finiteBasis (w : WellQuasiOrdered IsMinor)
    (C : Set FiniteGraph) (hc : MinorClosed C) :
    ∃ s : Finset FiniteGraph, ∀ G, G ∈ C ↔ ∀ F ∈ s, ¬ IsMinor F G := by
  classical
  have hex : ∃ s : Finset {G : FiniteGraph // G ∉ C},
      ∀ G : {G : FiniteGraph // G ∉ C}, ∃ F ∈ s, IsMinor F.val G.val := by
    by_contra! h
    choose pick hpick using h
    let S : ℕ → Finset {G : FiniteGraph // G ∉ C} :=
      Nat.rec ∅ (fun _ s => insert (pick s) s)
    have hmono : Monotone S :=
      monotone_nat_of_le_succ fun n => Finset.subset_insert (pick (S n)) (S n)
    obtain ⟨i, j, hij, hminor⟩ := w (fun n => (pick (S n)).val)
    have hmem : pick (S i) ∈ S (i + 1) := Finset.mem_insert_self _ _
    exact hpick (S j) _ (hmono hij hmem) hminor
  obtain ⟨s, hs⟩ := hex
  refine ⟨s.image Subtype.val, fun G => ⟨?_, ?_⟩⟩
  · intro hg F hF hminor
    obtain ⟨F, _, rfl⟩ := Finset.mem_image.mp hF
    exact F.property (hc _ _ hg hminor)
  · intro h
    by_contra hg
    obtain ⟨F, hF, hminor⟩ := hs ⟨G, hg⟩
    exact h F.val (Finset.mem_image_of_mem _ hF) hminor

private theorem minorSize {A B : FiniteGraph} (h : IsMinor A B) : A.1 ≤ B.1 := by
  obtain ⟨M, hconn, hdisj, _⟩ := h
  let v (u : Fin A.1) : M u := Classical.choice (hconn u).nonempty
  have hi : Function.Injective (fun u => (v u).val) := by
    intro u t he
    change (v u).val = (v t).val at he
    by_contra hn
    exact Set.disjoint_left.mp (hdisj u t hn) (v u).property (he.symm ▸ (v t).property)
  simpa using Fintype.card_le_of_injective _ hi

private theorem exhaust (H G : FiniteGraph) : ∃ C : {C : Set FiniteGraph // MinorClosed C ∧ HasErdosPosaProperty H C}, G ∈ C.val := by
  classical
  refine ⟨⟨{A | A.1 ≤ G.1}, ?_, ?_⟩, Nat.le_refl G.1⟩
  · intro A B hB h
    exact (minorSize h).trans hB
  · refine ⟨fun _ => G.1, fun A hA k => ?_⟩
    by_cases h : Nonempty (Fin H.1)
    · obtain ⟨u⟩ := h
      refine Or.inr ⟨Finset.univ, by simpa using (show A.1 ≤ G.1 from hA), ?_⟩
      intro M hm
      obtain ⟨v⟩ := (hm.1 u).nonempty
      exact ⟨u, v.val, Finset.mem_univ _, v.property⟩
    · have := not_nonempty_iff.mp h
      exact Or.inl ⟨fun _ u => isEmptyElim u,
        fun _ => ⟨fun u => isEmptyElim u, fun u => isEmptyElim u, fun u => isEmptyElim u⟩,
        fun _ _ _ u => isEmptyElim u⟩

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2406_16647.main := by
  classical
  intro h₁ h₂ H
  have w := wqo h₁ h₂
  have hb (D : {C : Set FiniteGraph // MinorClosed C ∧ HasErdosPosaProperty H C}) := finiteBasis w D.val D.property.1
  choose basis hbasis using hb
  have hinj : Function.Injective basis := by
    intro D E he
    apply Subtype.ext
    ext G
    rw [hbasis D, hbasis E, he]
  have : Countable ({C : Set FiniteGraph // MinorClosed C ∧ HasErdosPosaProperty H C}) := hinj.countable
  have : Nonempty ({C : Set FiniteGraph // MinorClosed C ∧ HasErdosPosaProperty H C}) := (exhaust H H).nonempty
  obtain ⟨D, hD⟩ := exists_surjective_nat ({C : Set FiniteGraph // MinorClosed C ∧ HasErdosPosaProperty H C})
  have mem (G : FiniteGraph) : ∃ n, G ∈ (D n).val := by
    obtain ⟨C, hc⟩ := exhaust H G
    obtain ⟨n, rfl⟩ := hD C
    exact ⟨n, hc⟩
  let p (G : FiniteGraph) := Nat.find (mem G)
  have hp (G : FiniteGraph) : G ∈ (D (p G)).val := Nat.find_spec (mem G)
  refine ⟨p, fun A B h => Nat.find_min' (mem A) ((D (p B)).property.1 A B (hp B) h), ?_⟩
  intro C hc
  constructor
  · intro h
    obtain ⟨b, hb⟩ := hD ⟨C, hc, h⟩
    exact ⟨b, fun G hG => Nat.find_min' (mem G) (show G ∈ (D b).val by rw [hb]; exact hG)⟩
  · rintro ⟨b, h⟩
    choose f hf using fun n => (D n).property.2
    refine ⟨fun k => (Finset.range (b+1)).sup (fun n => f n k), ?_⟩
    intro G hG k
    refine (hf (p G) G (hp G) k).imp_right ?_
    rintro ⟨S, hs, hcov⟩
    exact ⟨S, hs.trans (Finset.le_sup (f := fun n => f n k)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (h G hG)))), hcov⟩

end OMA.R_arxiv_2406_16647_R2
