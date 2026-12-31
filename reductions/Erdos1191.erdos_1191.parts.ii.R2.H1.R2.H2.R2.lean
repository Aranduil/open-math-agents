import OMAReductions.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R2
import Mathlib
-- Credit: @kumagi
/-!
# Finite obstructions to simultaneous Sidon thinning

Source: https://www.erdosproblems.com/1191, part (ii). This is the
universal thinning step in @DataCraftsmanAU's reduction. Both new
finite tests remain open.

Trim each input to the minimum promised size. A minimal bad support
admits a packing after any one-block deletion. Every such packing
forces a lower bound on the number of shared differences in *every*
subset T of the missing block. First screen for this using only the
input. Each neighbor contributes at most the smaller of its raw
overlap with T and the number of pairs in its quota. For survivors
we ask for one deletion and one packing whose actual union of selected
differences comes in under the bound for some T.

The converse uses the Erdős–Turán construction to extend any finite
instance to the full tail. Thus the reduction loses no generality.
-/
namespace OMA.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R2_H2_R2
open Finset

/-- Two-block test. The quota is k+1. D records positive differences. -/
def H1 : Prop :=
  let D := fun S : Finset ℕ => ((S ×ˢ S).image fun p => p.1-p.2).erase 0
  let R := fun i j : ℕ => (j/3 < i ∧ i < j) ∨ (i/3 < j ∧ j < i)
  ∀ (I : Finset ℕ) (d : ℕ) (A : ℕ → Finset ℕ) (k : ℕ → ℕ), I.card = 2 →
    (∀ j ∈ I, 17 ≤ j ∧ A j ⊆ Ico (2^j) (2^(j+1)) ∧
      (∀ a ∈ A j, ∀ b ∈ A j, ∀ u ∈ A j, ∀ v ∈ A j,
        a+b=u+v → (a=u ∧ b=v) ∨ (a=v ∧ b=u)) ∧
      ((A j).card-1)^2 * (j+1)^(2*(d+1)) < 2^j ∧
      2^j ≤ (A j).card^2 * (j+1)^(2*(d+1)) ∧
      0 < k j ∧ k j * (j+1) < (A j).card ∧
      (k j)^2 * (j+1)^(2*(d+2)) < 2^j ∧ 2^j ≤ (k j+1)^2 * (j+1)^(2*(d+2))) →
    (∀ j ∈ I, ∀ T ⊆ A j,
      T.card^2 ≤ k j * (T.card + 2 *
        ∑ i ∈ I.filter (fun i => R i j),
          min (D T ∩ D (A i)).card ((k i+1).choose 2))) →
    let P := fun (L : Finset ℕ) (B : ℕ → Finset ℕ) =>
      (∀ j ∈ L, B j ⊆ A j ∧ (B j).card = k j + 1) ∧
      ∀ i ∈ L, ∀ j ∈ L, R i j → Disjoint (D (B i)) (D (B j))
    (∀ j ∈ I, ∃ B, P (I.erase j) B) →
    ∃ j ∈ I, ∃ B, P (I.erase j) B ∧ ∃ T ⊆ A j,
      let F := (I.filter fun i => R i j).biUnion fun i => D (B i)
      k j * (T.card + 2 * (D T ∩ F).card) < T.card^2

/-- Three or more blocks passing the overlap bound and all deletion tests. -/
def H2 : Prop :=
  let D := fun S : Finset ℕ => ((S ×ˢ S).image fun p => p.1-p.2).erase 0
  let R := fun i j : ℕ => (j/3 < i ∧ i < j) ∨ (i/3 < j ∧ j < i)
  ∀ (I : Finset ℕ) (d : ℕ) (A : ℕ → Finset ℕ) (k : ℕ → ℕ), 3 ≤ I.card →
    (∀ j ∈ I, 17 ≤ j ∧ A j ⊆ Ico (2^j) (2^(j+1)) ∧
      (∀ a ∈ A j, ∀ b ∈ A j, ∀ u ∈ A j, ∀ v ∈ A j,
        a+b=u+v → (a=u ∧ b=v) ∨ (a=v ∧ b=u)) ∧
      ((A j).card-1)^2 * (j+1)^(2*(d+1)) < 2^j ∧
      2^j ≤ (A j).card^2 * (j+1)^(2*(d+1)) ∧
      0 < k j ∧ k j * (j+1) < (A j).card ∧
      (k j)^2 * (j+1)^(2*(d+2)) < 2^j ∧ 2^j ≤ (k j+1)^2 * (j+1)^(2*(d+2))) →
    (∀ j ∈ I, ∀ T ⊆ A j,
      T.card^2 ≤ k j * (T.card + 2 *
        ∑ i ∈ I.filter (fun i => R i j),
          min (D T ∩ D (A i)).card ((k i+1).choose 2))) →
    let P := fun (L : Finset ℕ) (B : ℕ → Finset ℕ) =>
      (∀ j ∈ L, B j ⊆ A j ∧ (B j).card = k j + 1) ∧
      ∀ i ∈ L, ∀ j ∈ L, R i j → Disjoint (D (B i)) (D (B j))
    (∀ j ∈ I, ∃ B, P (I.erase j) B) →
    ∃ j ∈ I, ∃ B, P (I.erase j) B ∧ ∃ T ⊆ A j,
      let F := (I.filter fun i => R i j).biUnion fun i => D (B i)
      k j * (T.card + 2 * (D T ∩ F).card) < T.card^2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1191.erdos_1191.parts.ii.R2.H1.R2.H2.R1.H2.lean
-- Credit: @poyih. Retain the precise number of relevant lengths.
open SimpleGraph
/-- Turán's theorem (Mathlib) in the form `2 r e ≤ (r - 1) n²` for an `(r + 1)`-clique-free graph. -/
lemma turan_mul_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    (hr : 0 < r) (cf : G.CliqueFree (r + 1)) :
    2 * r * #G.edgeFinset ≤ (r - 1) * Fintype.card V ^ 2 := by
  obtain ⟨H, _, maxH⟩ := exists_isTuranMaximal (V := V) hr
  have h1 : #G.edgeFinset ≤ #H.edgeFinset := maxH.2 cf
  have h2 : #H.edgeFinset = #(turanGraph (Fintype.card V) r).edgeFinset :=
    ((isTuranMaximal_iff_nonempty_iso_turanGraph hr).mp maxH).some.card_edgeFinset_eq
  have h3 : 2 * r * #(turanGraph (Fintype.card V) r).edgeFinset ≤ (r - 1) * Fintype.card V ^ 2 :=
    mul_card_edgeFinset_turanGraph_le
  calc 2 * r * #G.edgeFinset ≤ 2 * r * #H.edgeFinset := Nat.mul_le_mul_left _ h1
    _ = 2 * r * #(turanGraph (Fintype.card V) r).edgeFinset := by rw [h2]
    _ ≤ (r - 1) * Fintype.card V ^ 2 := h3

/-- `2 e(G) + 2 e(Gᶜ) = n (n - 1)`, from the degree sums. -/
lemma two_mul_edges_add_compl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    2 * #G.edgeFinset + 2 * #Gᶜ.edgeFinset = Fintype.card V * (Fintype.card V - 1) := by
  rw [← sum_degrees_eq_twice_card_edges, ← sum_degrees_eq_twice_card_edges, ← Finset.sum_add_distrib]
  have h : ∀ v : V, G.degree v + Gᶜ.degree v = Fintype.card V - 1 := by
    intro v
    have h1 := degree_lt_card_verts (G := G) v
    rw [degree_compl]
    omega
  simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- In a Sidon set a positive difference is realised by at most one pair. -/
lemma sidon_diff {S : Finset ℕ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ u ∈ S, ∀ v ∈ S, a + b = u + v → (a = u ∧ b = v) ∨ (a = v ∧ b = u))
    {a b c d : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : b < a) (hcd : d < c) (h : a - b = c - d) : a = c ∧ b = d := by
  rcases hS a ha d hd c hc b hb (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1, h2.symm⟩
  · exfalso
    omega

/-- The conflict graph of a Sidon set has at most `|F|` edges (edge ↦ its positive difference is injective). -/
lemma card_edgeFinset_conflict_le {S F : Finset ℕ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ u ∈ S, ∀ v ∈ S, a + b = u + v → (a = u ∧ b = v) ∨ (a = v ∧ b = u))
    [DecidableRel ((SimpleGraph.fromRel fun x y : S => y.1 < x.1 ∧ x.1 - y.1 ∈ F)).Adj] :
    #((SimpleGraph.fromRel fun x y : S => y.1 < x.1 ∧ x.1 - y.1 ∈ F)).edgeFinset ≤ #F := by
  let f : Sym2 S → ℕ := Sym2.lift ⟨fun x y => Nat.dist x.1 y.1, fun x y => Nat.dist_comm _ _⟩
  have hf : ∀ x y : S, f s(x, y) = Nat.dist x.1 y.1 := fun x y => rfl
  have hadj : ∀ x y : S, ((SimpleGraph.fromRel fun x y : S => y.1 < x.1 ∧ x.1 - y.1 ∈ F)).Adj x y ↔
      x ≠ y ∧ ((y.1 < x.1 ∧ x.1 - y.1 ∈ F) ∨ (x.1 < y.1 ∧ y.1 - x.1 ∈ F)) := fun x y => by
    simp only [fromRel_adj]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | h x y =>
      rw [Finset.mem_coe, mem_edgeFinset, mem_edgeSet, hadj] at he
      rw [Finset.mem_coe, hf]
      rcases he with ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · rw [show Nat.dist x.1 y.1 = x.1 - y.1 by unfold Nat.dist; omega]
        exact h2
      · rw [show Nat.dist x.1 y.1 = y.1 - x.1 by unfold Nat.dist; omega]
        exact h2
  · intro e₁ he₁ e₂ he₂ heq
    induction e₁ using Sym2.ind with
    | h x y =>
      induction e₂ using Sym2.ind with
      | h u v =>
        rw [Finset.mem_coe, mem_edgeFinset, mem_edgeSet, hadj] at he₁ he₂
        rw [hf, hf] at heq
        unfold Nat.dist at heq
        rw [Sym2.eq_iff]
        rcases he₁ with ⟨-, ⟨h1, -⟩ | ⟨h1, -⟩⟩ <;> rcases he₂ with ⟨-, ⟨h3, -⟩ | ⟨h3, -⟩⟩
        · obtain ⟨e1, e2⟩ := sidon_diff hS x.2 y.2 u.2 v.2 h1 h3 (by omega)
          exact Or.inl ⟨Subtype.ext e1, Subtype.ext e2⟩
        · obtain ⟨e1, e2⟩ := sidon_diff hS x.2 y.2 v.2 u.2 h1 h3 (by omega)
          exact Or.inr ⟨Subtype.ext e1, Subtype.ext e2⟩
        · obtain ⟨e1, e2⟩ := sidon_diff hS y.2 x.2 u.2 v.2 h1 h3 (by omega)
          exact Or.inr ⟨Subtype.ext e2, Subtype.ext e1⟩
        · obtain ⟨e1, e2⟩ := sidon_diff hS y.2 x.2 v.2 u.2 h1 h3 (by omega)
          exact Or.inl ⟨Subtype.ext e2, Subtype.ext e1⟩


/-- Exact rational form, before rounding the edge density. -/
lemma choose_marks (S F : Finset ℕ)
    (sid : ∀ a ∈ S, ∀ b ∈ S, ∀ u ∈ S, ∀ v ∈ S,
      a+b=u+v → (a=u ∧ b=v) ∨ (a=v ∧ b=u)) :
    ∃ T ⊆ S, S.card^2 ≤ T.card*(S.card+2*F.card) ∧
      ∀ a ∈ T, ∀ b ∈ T, b < a → a-b ∉ F := by
  classical
  have hS := sid
  obtain ⟨t, ht⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := (SimpleGraph.fromRel fun x y : S => y.1 < x.1 ∧ x.1 - y.1 ∈ F))
  have hsub : t.map (Function.Embedding.subtype (· ∈ S)) ⊆ S := by
    intro a ha
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp ha
    exact y.2
  refine ⟨t.map (Function.Embedding.subtype (· ∈ S)), hsub, ?_, ?_⟩
  · rw [Finset.card_map, ht.card_eq]
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · rw [h0,zero_pow (by decide : 2 ≠ 0)]
      exact Nat.zero_le _
    · have hn : Fintype.card S = S.card := Fintype.card_coe S
      have hα : 0 < ((SimpleGraph.fromRel fun x y : S => y.1 < x.1 ∧ x.1 - y.1 ∈ F)).indepNum := by
        obtain ⟨x0, hx0⟩ := Finset.card_pos.mp hpos
        have hI : ((SimpleGraph.fromRel fun x y : S => y.1 < x.1 ∧ x.1 - y.1 ∈ F)).IsIndepSet (({⟨x0, hx0⟩} : Finset S) : Set S) := by
          rw [Finset.coe_singleton]
          exact Set.pairwise_singleton _ _
        have h1 := hI.card_le_indepNum
        rw [Finset.card_singleton] at h1
        omega
      have cf : ((SimpleGraph.fromRel fun x y : S => y.1 < x.1 ∧ x.1 - y.1 ∈ F))ᶜ.CliqueFree (((SimpleGraph.fromRel fun x y : S => y.1 < x.1 ∧ x.1 - y.1 ∈ F)).indepNum + 1) := by
        intro s hs
        have h1 : ((SimpleGraph.fromRel fun x y : S => y.1 < x.1 ∧ x.1 - y.1 ∈ F)).IsNIndepSet (((SimpleGraph.fromRel fun x y : S => y.1 < x.1 ∧ x.1 - y.1 ∈ F)).indepNum + 1) s :=
          (isNClique_compl (G := (SimpleGraph.fromRel fun x y : S => y.1 < x.1 ∧ x.1 - y.1 ∈ F))).mp hs
        have h2 := h1.isIndepSet.card_le_indepNum
        rw [h1.card_eq] at h2
        omega
      have hT := turan_mul_le ((SimpleGraph.fromRel fun x y : S => y.1 < x.1 ∧ x.1 - y.1 ∈ F))ᶜ hα cf
      have hC := two_mul_edges_add_compl ((SimpleGraph.fromRel fun x y : S => y.1 < x.1 ∧ x.1 - y.1 ∈ F))
      have hE := card_edgeFinset_conflict_le (S := S) (F := F) hS
      rw [hn] at hT hC
      have rearrange {n r e e' : ℕ} (hn : 0 < n) (hr : 0 < r)
          (tc : 2*r*e' ≤ (r-1)*n^2) (ec : 2*e+2*e'=n*(n-1)) :
          n^2 ≤ r*(n+2*e) := by
        obtain ⟨a,rfl⟩ : ∃ a, r=a+1 := ⟨r-1,by omega⟩
        obtain ⟨b,rfl⟩ : ∃ b, n=b+1 := ⟨n-1,by omega⟩
        simp only [Nat.add_sub_cancel] at tc ec
        nlinarith [congrArg (fun t => (a+1)*t) ec]
      exact (rearrange hpos hα hT hC).trans (by gcongr)
  · intro a ha b hb hba hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
    have hxy : x ≠ y := by
      intro h
      subst h
      exact lt_irrefl _ hba
    have hadj : ((SimpleGraph.fromRel fun x y : S => y.1 < x.1 ∧ x.1 - y.1 ∈ F)).Adj x y := by
      simp only [fromRel_adj]
      exact ⟨hxy, Or.inl ⟨hba, hab⟩⟩
    exact ht.isIndepSet hx hy hxy hadj

lemma avoid (S F : Finset ℕ) (k : ℕ)
    (sid : ∀ a ∈ S, ∀ b ∈ S, ∀ u ∈ S, ∀ v ∈ S,
      a+b=u+v → (a=u ∧ b=v) ∨ (a=v ∧ b=u)) :
  let D := fun S : Finset ℕ => ((S ×ˢ S).image fun p => p.1-p.2).erase 0
  k * (S.card + 2 * (D S ∩ F).card) < S.card^2 →
    ∃ U ⊆ S, U.card = k+1 ∧ Disjoint (D U) F := by
  intro D h
  obtain ⟨T,hT,bound,good⟩ := choose_marks S (D S ∩ F) sid
  have l : k < T.card := by
    by_contra! he
    exact h.not_ge (bound.trans (Nat.mul_le_mul_right _ he))
  obtain ⟨U,hU,sz⟩ := Finset.exists_subset_card_eq (show k+1 ≤ T.card from l)
  refine ⟨U,hU.trans hT,sz,Finset.disjoint_left.mpr ?_⟩
  intro n hn hf
  obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hn
  obtain ⟨⟨a,b⟩,hp,rfl⟩ := Finset.mem_image.mp hmem
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
  change a-b ≠ 0 at hne
  exact good a (hU ha) b (hU hb) (by omega) (Finset.mem_inter.mpr
    ⟨Finset.mem_erase.mpr ⟨hne,Finset.mem_image.mpr
      ⟨(a,b),Finset.mem_product.mpr ⟨hT (hU ha),hT (hU hb)⟩,rfl⟩⟩,hf⟩)

lemma bound_diff (S A : Finset ℕ) (hs : S ⊆ A) :
    let D := fun S : Finset ℕ => ((S ×ˢ S).image fun p => p.1-p.2).erase 0
    D S ⊆ D A ∧ (D S).card ≤ S.card.choose 2 := by
  intro D
  let E := (S ×ˢ S).filter fun p => p.1 < p.2
  have sub : D S ⊆ E.image (fun p => p.2-p.1) ∩ D A := by
    intro n h
    obtain ⟨ne,h⟩ := mem_erase.mp h
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    change a-b ≠ 0 at ne
    exact mem_inter.mpr ⟨mem_image.mpr ⟨(b,a),mem_filter.mpr
      ⟨mem_product.mpr ⟨hb,ha⟩,Nat.lt_of_sub_ne_zero ne⟩,rfl⟩,mem_erase.mpr
      ⟨ne,mem_image.mpr ⟨(a,b),mem_product.mpr ⟨hs ha,hs hb⟩,rfl⟩⟩⟩
  exact ⟨sub.trans inter_subset_right,
    (card_le_card (sub.trans inter_subset_left)).trans
      (card_image_le.trans (le_of_eq Finset.card_product_filter_lt))⟩

/-- Repair one deleted row. Arbitrarily many compatible choices on the
other rows are allowed, but only one has to pass the numerical test. -/
theorem pack (one : H1) (many : H2) (I : Finset ℕ) (d : ℕ)
    (A : ℕ → Finset ℕ) (k : ℕ → ℕ) :
  let D := fun S : Finset ℕ => ((S ×ˢ S).image fun p => p.1-p.2).erase 0
  let R := fun i j : ℕ => (j/3 < i ∧ i < j) ∨ (i/3 < j ∧ j < i)
;    (∀ j ∈ I, 17 ≤ j ∧ A j ⊆ Ico (2^j) (2^(j+1)) ∧
      (∀ a ∈ A j, ∀ b ∈ A j, ∀ u ∈ A j, ∀ v ∈ A j,
        a+b=u+v → (a=u ∧ b=v) ∨ (a=v ∧ b=u)) ∧
      ((A j).card-1)^2 * (j+1)^(2*(d+1)) < 2^j ∧
      2^j ≤ (A j).card^2 * (j+1)^(2*(d+1)) ∧
      0 < k j ∧ k j * (j+1) < (A j).card ∧
      (k j)^2 * (j+1)^(2*(d+2)) < 2^j ∧ 2^j ≤ (k j+1)^2 * (j+1)^(2*(d+2))) →
    let P := fun (L : Finset ℕ) (B : ℕ → Finset ℕ) =>
      (∀ j ∈ L, B j ⊆ A j ∧ (B j).card = k j + 1) ∧
      ∀ i ∈ L, ∀ j ∈ L, R i j → Disjoint (D (B i)) (D (B j))
    ∃ B, P I B := by
  classical
  intro D R data P
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    have rest (j) (hj : j ∈ I) : ∃ B, P (I.erase j) B :=
      ih _ (erase_ssubset hj) (fun i hi => data i (mem_erase.mp hi).2)
    by_cases small : I.card ≤ 1
    · have pick (j) (hj : j ∈ I) : ∃ U ⊆ A j, U.card = k j+1 := by
        have h := (data j hj).2.2.2.2.2.2.1
        have l := Nat.le_mul_of_pos_right (k j) (Nat.succ_pos j)
        exact Finset.exists_subset_card_eq (Nat.lt_of_le_of_lt l h)
      choose! B hB using pick
      refine ⟨B,hB,?_⟩
      intro i hi j hj h
      have := Finset.card_le_one.mp small i hi j hj
      unfold R at h
      omega
    have test : ∃ j ∈ I, ∃ B, P (I.erase j) B ∧ ∃ T ⊆ A j,
        let F := (I.filter fun i => R i j).biUnion fun i => D (B i)
        k j * (T.card + 2 * (D T ∩ F).card) < T.card^2 := by
      by_cases cap : ∀ j ∈ I, ∀ T ⊆ A j,
          T.card^2 ≤ k j * (T.card + 2 *
            ∑ i ∈ I.filter (fun i => R i j),
              min (D T ∩ D (A i)).card ((k i+1).choose 2))
      · rcases eq_or_lt_of_le (by omega : 2 ≤ I.card) with he | hl
        · exact one I d A k he.symm data cap rest
        · exact many I d A k hl data cap rest
      push Not at cap
      obtain ⟨j,hj,T,hT,lt⟩ := cap
      obtain ⟨B,hB⟩ := rest j hj
      refine ⟨j,hj,B,hB,T,hT,?_⟩
      let L := I.filter fun i => R i j
      have cover : D T ∩ (L.biUnion fun i => D (B i)) ⊆
          L.biUnion (fun i => D T ∩ D (B i)) := by
        intro n hn
        obtain ⟨ht,hf⟩ := mem_inter.mp hn
        obtain ⟨i,hi,hm⟩ := mem_biUnion.mp hf
        exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨ht,hm⟩⟩
      apply lt_of_le_of_lt _ lt
      apply Nat.mul_le_mul_left
      apply Nat.add_le_add_left
      apply Nat.mul_le_mul_left
      refine (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum ?_))
      intro i hi
      obtain ⟨hi',r⟩ := mem_filter.mp hi
      obtain ⟨sub,sz⟩ := hB.1 i (mem_erase.mpr ⟨by unfold R at r; omega,hi'⟩)
      obtain ⟨incl,bound⟩ := bound_diff _ _ sub
      rw [sz] at bound
      exact le_min (card_le_card (inter_subset_inter (Subset.refl _) incl))
        ((card_le_card inter_subset_right).trans bound)
    obtain ⟨j,hj,B,hB,T,hT,score⟩ := test
    let F := (I.filter fun i => R i j).biUnion fun i => D (B i)
    have sid := (data j hj).2.2.1
    obtain ⟨U,hU,sz,dis⟩ := avoid T F (k j)
      (fun a ha b hb u hu v hv => sid a (hT ha) b (hT hb) u (hT hu) v (hT hv)) score
    have ok (i) (hi : i ∈ I) (r : R i j) : Disjoint (D U) (D (B i)) := by
      apply Disjoint.mono_right _ dis
      exact fun x hx => mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,r⟩,hx⟩
    refine ⟨fun i => if i=j then U else B i,?_,?_⟩
    · intro i hi
      dsimp
      split
      next e => subst i; exact ⟨hU.trans hT,sz⟩
      next e => exact hB.1 i (mem_erase.mpr ⟨e,hi⟩)
    · intro i hi z hz h
      dsimp
      split
      next e =>
        subst i
        rw [if_neg (show z ≠ j by unfold R at h; omega)]
        exact ok z hz (Or.symm h)
      next e =>
        split
        next ez => subst z; exact (ok i hi h).symm
        next ez => exact hB.2 i (mem_erase.mpr ⟨e,hi⟩) z (mem_erase.mpr ⟨ez,hz⟩) h

open Filter Topology

-- Adapted from @mucoucah's compactness argument in the ancestor .R2.
/-- The finite choice spaces can be different at every index. -/
lemma compact_rows (A : ℕ → Finset ℕ) (P : ℕ → (ℕ → Finset ℕ) → Prop)
    (locality : ∀ n f g, (∀ i ≤ n, f i = g i) → P n f → P n g)
    (fin : ∀ N, ∃ f, (∀ i, f i ⊆ A i) ∧ ∀ n ≤ N, P n f) :
    ∃ f, (∀ i, f i ⊆ A i) ∧ ∀ n, P n f := by
  classical
  let X := fun i => ↥((A i).powerset)
  let topo (i : ℕ) : TopologicalSpace (X i) := ⊥
  let disc (i : ℕ) : DiscreteTopology (X i) := ⟨rfl⟩
  let finX (i : ℕ) : Fintype (X i) := by unfold X; infer_instance
  let unpack := fun (f : ∀ i, X i) (i : ℕ) => (f i).val
  let C (n : ℕ) : Set (∀ i, X i) := {f | P n (unpack f)}
  have closed (n) : IsClosed (C n) := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro f hf
    have ag : ∀ᶠ g in 𝓝 f, ∀ i ∈ Finset.range (n+1), g i = f i := by
      refine (eventually_all_finset _).mpr fun i _ => ?_
      have ho : IsOpen ((fun g : ∀ i, X i => g i) ⁻¹' {f i}) :=
        (isOpen_discrete _).preimage (continuous_apply i)
      exact ho.mem_nhds (by simp)
    exact ag.mono fun g hg hPg => hf (locality n (unpack g) (unpack f)
      (fun i hi => congrArg Subtype.val (hg i (mem_range.mpr (by omega)))) hPg)
  have hh := (isCompact_univ : IsCompact (Set.univ : Set (∀ i, X i))).inter_iInter_nonempty C closed ?_
  · obtain ⟨f,_,hf⟩ := hh
    exact ⟨unpack f,fun i => mem_powerset.mp (f i).property,fun i => (Set.mem_iInter.mp hf i : f ∈ C i)⟩
  · intro u
    obtain ⟨N,hN⟩ := (u.finite_toSet.bddAbove : BddAbove (u : Set ℕ))
    obtain ⟨f,hf,hp⟩ := fin N
    exact ⟨fun i => ⟨f i,mem_powerset.mpr (hf i)⟩,Set.mem_univ _,
      Set.mem_iInter₂.mpr fun n hn => hp n (hN hn)⟩

/-- Only the first integer above the lower threshold matters. The
polynomial loss gives a strict gap of a factor j+1 above k. -/
lemma normalize (j d : ℕ) (A : Finset ℕ)
    (input : 2^j ≤ A.card^2 * (j+1)^(2*(d+1)))
    (hard : (j+1)^(2*(d+2)) < 2^j) :
    ∃ S : Finset ℕ, ∃ k : ℕ, S ⊆ A ∧ 17 ≤ j ∧
      (S.card-1)^2 * (j+1)^(2*(d+1)) < 2^j ∧
      2^j ≤ S.card^2 * (j+1)^(2*(d+1)) ∧
      0 < k ∧ k * (j+1) < S.card ∧
      k^2 * (j+1)^(2*(d+2)) < 2^j ∧ 2^j ≤ (k+1)^2 * (j+1)^(2*(d+2)) := by
  have big : 17 ≤ j := by
    by_contra! lt
    have tiny : ∀ i : Fin 17, 2^i.val ≤ (i.val+1)^4 := by decide
    exact hard.not_ge ((tiny ⟨j,lt⟩).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have least (w : ℕ) (hw : 2^j ≤ A.card^2 * w) :
      ∃ n : ℕ, n ≤ A.card ∧ 0 < n ∧ (n-1)^2*w < 2^j ∧ 2^j ≤ n^2*w := by
    have ex : ∃ n : ℕ, 2^j ≤ n^2*w := ⟨_,hw⟩
    have h := Nat.find_spec ex
    have pos : 0 < Nat.find ex := by
      by_contra! bad
      rw [show Nat.find ex = 0 by omega] at h
      simp at h
    exact ⟨_,Nat.find_min' ex hw,pos,lt_of_not_ge (Nat.find_min ex
      (show Nat.find ex-1 < Nat.find ex by omega)),h⟩
  obtain ⟨n,hn,_,lo,hi⟩ := least _ input
  have wide : 2^j ≤ A.card^2 * (j+1)^(2*(d+2)) :=
    input.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
  obtain ⟨m,_,pos,u,v⟩ := least _ wide
  obtain ⟨S,sub,sz⟩ := exists_subset_card_eq hn
  refine ⟨S,m-1,sub,big,?_⟩
  rw [sz,Nat.sub_add_cancel pos]
  refine ⟨lo,hi,?_,?_,u,v⟩
  · by_contra! bad
    rw [show m=1 by omega] at v
    simp only [one_pow,one_mul] at v
    exact hard.not_ge v
  · by_contra! bad
    apply u.not_ge
    calc
      2^j ≤ n^2 * (j+1)^(2*(d+1)) := hi
      _ ≤ ((m-1)*(j+1))^2 * (j+1)^(2*(d+1)) := by gcongr
      _ = (m-1)^2 * (j+1)^(2*(d+2)) := by
        rw [mul_pow,show 2*(d+2)=2+2*(d+1) by omega,pow_add,mul_assoc]

/-- The tail also contains easy rows where one mark is enough.
Such rows constrain no other index. -/
theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R2.H2 := by
  classical
  intro one many A d J loc sid dense
  let Q := fun (j : ℕ) (B : ℕ → Finset ℕ) =>
    (J ≤ j → 2^j ≤ (B j).card^2 * (j+1)^(2*(d+2))) ∧
    ∀ i, j/3 < i → i < j → ∀ a ∈ B i, ∀ b ∈ B i, ∀ u ∈ B j, ∀ v ∈ B j,
      b < a → v < u → a-b ≠ u-v
  suffices h : ∃ B, (∀ i, B i ⊆ A i) ∧ ∀ j, Q j B by
    obtain ⟨B,hB,good⟩ := h
    exact ⟨B,hB,fun j => (good j).1,fun i j => (good j).2 i⟩
  apply compact_rows A Q
  · intro n f g eq h
    constructor
    · rw [← eq n le_rfl]
      exact h.1
    · intro i a b
      rw [← eq n le_rfl,← eq i b.le]
      exact h.2 i a b
  intro N
  let I := (range (N+1)).filter fun j => J ≤ j ∧ (j+1)^(2*(d+2)) < 2^j
  have pick (j) (hj : j ∈ I) :=
    normalize j d (A j) (dense j (mem_filter.mp hj).2.1) (mem_filter.mp hj).2.2
  choose! S k hs using pick
  obtain ⟨C,hC,dis⟩ := pack one many I d S k (by
    intro j hj
    obtain ⟨sub,big,rest⟩ := hs j hj
    exact ⟨big,sub.trans (loc j),fun a ha b hb u hu v hv =>
      sid j a (sub ha) b (sub hb) u (sub hu) v (sub hv),rest⟩)
  have non (j) (hj : J ≤ j) : ∃ c, c ∈ A j := by
    apply Finset.card_pos.mp
    by_contra! bad
    have h := dense j hj
    rw [show (A j).card = 0 by omega] at h
    simp at h
  choose! c hc using non
  let B := fun j => if j ∈ I then C j else if J ≤ j then {c j} else (∅ : Finset ℕ)
  have pair (i a b) (ha : a ∈ B i) (hb : b ∈ B i) (lt : b < a) :
      i ∈ I ∧ a-b ∈ ((C i ×ˢ C i).image fun p => p.1-p.2).erase 0 := by
    by_cases hi : i ∈ I
    · simp only [B,if_pos hi] at ha hb
      exact ⟨hi,mem_erase.mpr ⟨by omega,mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩⟩⟩
    · by_cases l : J ≤ i
      · simp [B,hi,l] at ha hb
        omega
      · simp [B,hi,l] at ha
  refine ⟨B,?_,?_⟩
  · intro i
    unfold B
    split
    next h => exact (hC i h).1.trans (hs i h).1
    next =>
      split
      next h => exact singleton_subset_iff.mpr (hc i h)
      next => exact empty_subset _
  · intro j hj
    constructor
    · intro h
      by_cases hI : j ∈ I
      · simp only [B,if_pos hI,(hC j hI).2]
        exact (hs j hI).2.2.2.2.2.2.2
      · have le : 2^j ≤ (j+1)^(2*(d+2)) := le_of_not_gt fun lt =>
          hI (mem_filter.mpr ⟨mem_range.mpr (by omega),h,lt⟩)
        simpa [B,hI,h] using le
    · intro i hnear hij a ha b hb u hu v hv hba hvu eq
      obtain ⟨hi,hab⟩ := pair i a b ha hb hba
      obtain ⟨hj',huv⟩ := pair j u v hu hv hvu
      rw [eq] at hab
      exact Finset.disjoint_left.mp (dis i hi j hj' (Or.inl ⟨hnear,hij⟩)) hab huv

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1191.erdos_1191.parts.ii.R2.H1.R2.H1.lean
-- Credit: @shingokmg. Make the starting index explicit to fill the omitted rows.
-- The Erdős–Turán construction is adapted from `proofs/Erdos44.sidon_set_lower_bound.lean`.
private lemma exists_sidon_block (p t : ℕ) (hp : p.Prime) (hp₂ : 2 < p)
    (hlen : 2 * p ^ 2 ≤ t) :
    ∃ S : Finset ℕ, S ⊆ Ico t (t + t) ∧ IsSidon (S : Set ℕ) ∧ S.card = p := by
  let r (a : ℕ) := a ^ 2 % p
  let f (a : ℕ) := t + (2 * p * a + r a)
  have hr (a : ℕ) : r a < p := Nat.mod_lt _ hp.pos
  have hrepr (a b : ℕ) :
      f a + f b = (t + t) + (2 * p * (a + b) + (r a + r b)) := by
    dsimp [f]
    ring
  -- The sum of the low digits is below the base, so it causes no carry.
  have hdiv (a b : ℕ) : (f a + f b - (t + t)) / (2 * p) = a + b := by
    have hbase : 0 < 2 * p := Nat.mul_pos (by decide) hp.pos
    have hlow : r a + r b < 2 * p := by
      have ha := hr a
      have hb := hr b
      omega
    rw [hrepr, Nat.add_sub_cancel_left, Nat.mul_add_div hbase, Nat.div_eq_of_lt hlow, Nat.add_zero]
  have hindex {a b c d : ℕ} (h : f a + f b = f c + f d) : a + b = c + d := by
    simpa only [hdiv] using congrArg (fun n : ℕ => (n - (t + t)) / (2 * p)) h
  have : Fact p.Prime := ⟨hp⟩
  have hcast := CharP.natCast_injOn_Iio (ZMod p) p
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : (2 : ℕ) = 0 := hcast hp₂ hp.pos (by simpa using h)
    omega
  refine ⟨(range p).image f, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    refine mem_Ico.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left ?_ t⟩
    calc
      2 * p * a + r a < 2 * p * (a + 1) := by
        have := hr a
        rw [Nat.mul_add, Nat.mul_one]
        omega
      _ ≤ 2 * p * p := Nat.mul_le_mul_left _ (mem_range.mp ha)
      _ ≤ t := by simpa only [pow_two, Nat.mul_assoc] using hlen
  · intro x hx z hz y hy w hw he
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (mem_coe.mp hx)
    obtain ⟨b, _, rfl⟩ := mem_image.mp (mem_coe.mp hy)
    obtain ⟨c, hc, rfl⟩ := mem_image.mp (mem_coe.mp hz)
    obtain ⟨d, hd, rfl⟩ := mem_image.mp (mem_coe.mp hw)
    have hsum := hindex he
    have hres : r a + r b = r c + r d := by
      simp only [hrepr, hsum] at he
      exact Nat.add_left_cancel (Nat.add_left_cancel he)
    have hs : (a : ZMod p) + b = (c : ZMod p) + d := by
      simpa only [Nat.cast_add] using congrArg (fun n : ℕ => (n : ZMod p)) hsum
    have hq : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 =
        (c : ZMod p) ^ 2 + (d : ZMod p) ^ 2 := by
      simpa only [r, Nat.cast_add, ZMod.natCast_mod, Nat.cast_pow] using
        congrArg (fun n : ℕ => (n : ZMod p)) hres
    have hzero : (2 : ZMod p) * (((a : ZMod p) - c) * ((a : ZMod p) - d)) = 0 := by
      linear_combination ((a : ZMod p) - b - c - d) * hs + hq
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left htwo) with hac | had
    · have h : a = c := hcast (mem_range.mp ha) (mem_range.mp hc) (sub_eq_zero.mp hac)
      exact Or.inl ⟨congrArg f h, congrArg f (by omega : b = d)⟩
    · have h : a = d := hcast (mem_range.mp ha) (mem_range.mp hd) (sub_eq_zero.mp had)
      exact Or.inr ⟨congrArg f h, congrArg f (by omega : b = c)⟩
  · rw [card_image_of_injOn, card_range]
    intro a _ b _ h
    simpa only [Nat.add_zero] using
      hindex (b := 0) (d := 0) (congrArg (fun n => n + f 0) h)

lemma baseline : ∃ A : ℕ → Finset ℕ,
    (∀ j, A j ⊆ Finset.Ico (2^j) (2^(j+1))) ∧
    (∀ j, ∀ a ∈ A j, ∀ b ∈ A j, ∀ u ∈ A j, ∀ v ∈ A j,
      a + b = u + v → (a = u ∧ b = v) ∨ (a = v ∧ b = u)) ∧
    ∀ j, 5 ≤ j → 2^j ≤ (A j).card^2 * (j+1)^2 := by
  classical
  have hex (j : ℕ) :
      ∃ S : Finset ℕ, S ⊆ Ico (2 ^ j) (2 ^ (j + 1)) ∧ IsSidon (S : Set ℕ) ∧
        (5 ≤ j → 2 ^ j ≤ S.card ^ 2 * (j + 1) ^ 2) := by
    by_cases hj : 5 ≤ j
    · let k := (j - 3) / 2
      let n : ℕ := 2 ^ k
      have hk : 1 ≤ k := by
        dsimp [k]
        omega
      have hn : 2 ≤ n := by
        simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hk
      obtain ⟨p, hp, hnp, hpn⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
      have hlo : n ^ 2 * 8 ≤ 2 ^ j := by
        change (2 ^ k : ℕ) ^ 2 * 2 ^ 3 ≤ 2 ^ j
        rw [← pow_mul, ← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        dsimp [k]
        omega
      have hhi : 2 ^ j ≤ n ^ 2 * 16 := by
        change 2 ^ j ≤ (2 ^ k : ℕ) ^ 2 * 2 ^ 4
        rw [← pow_mul, ← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        dsimp [k]
        omega
      have hfit : 2 * p ^ 2 ≤ 2 ^ j := by
        calc
          2 * p ^ 2 ≤ 2 * (2 * n) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpn _)
          _ = n ^ 2 * 8 := by ring
          _ ≤ 2 ^ j := hlo
      obtain ⟨S, hloc, hsid, hcard⟩ := exists_sidon_block p (2 ^ j) hp (by omega) hfit
      refine ⟨S, ?_, hsid, ?_⟩
      · simpa only [pow_succ, Nat.mul_two] using hloc
      · intro _
        rw [hcard]
        have hscale : 16 ≤ (j + 1) ^ 2 := Nat.pow_le_pow_left (by omega : 4 ≤ j + 1) 2
        exact hhi.trans (Nat.mul_le_mul (Nat.pow_le_pow_left hnp.le 2) hscale)
    · exact ⟨∅, empty_subset _, by simp [IsSidon], fun hj' => (hj hj').elim⟩
  choose A hloc hsid hDens using hex
  refine ⟨A, hloc, ?_, hDens⟩
  intro j a ha b hb u hu v hv hsum
  exact hsid j a ha u hu b hb v hv hsum

/-- Fill the omitted rows, thin globally, then restrict. In fact every
choice of the deleted index works in this direction. -/
lemma restore (goal : OMA.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R2.H2)
    (I : Finset ℕ) (d : ℕ) (A : ℕ → Finset ℕ) (k : ℕ → ℕ) :
  let D := fun S : Finset ℕ => ((S ×ˢ S).image fun p => p.1-p.2).erase 0
  let R := fun i j : ℕ => (j/3 < i ∧ i < j) ∨ (i/3 < j ∧ j < i)
;
    (∀ j ∈ I, 17 ≤ j ∧ A j ⊆ Ico (2^j) (2^(j+1)) ∧
      (∀ a ∈ A j, ∀ b ∈ A j, ∀ u ∈ A j, ∀ v ∈ A j,
        a+b=u+v → (a=u ∧ b=v) ∨ (a=v ∧ b=u)) ∧
      ((A j).card-1)^2 * (j+1)^(2*(d+1)) < 2^j ∧
      2^j ≤ (A j).card^2 * (j+1)^(2*(d+1)) ∧
      0 < k j ∧ k j * (j+1) < (A j).card ∧
      (k j)^2 * (j+1)^(2*(d+2)) < 2^j ∧ 2^j ≤ (k j+1)^2 * (j+1)^(2*(d+2))) →

    let P := fun (L : Finset ℕ) (B : ℕ → Finset ℕ) =>
      (∀ j ∈ L, B j ⊆ A j ∧ (B j).card = k j + 1) ∧
      ∀ i ∈ L, ∀ j ∈ L, R i j → Disjoint (D (B i)) (D (B j))

    ∀ j ∈ I, ∃ B, P (I.erase j) B ∧ ∃ T ⊆ A j,
      let F := (I.filter fun i => R i j).biUnion fun i => D (B i)
      k j * (T.card + 2 * (D T ∩ F).card) < T.card^2 := by
  classical
  intro D R data P
  obtain ⟨Z,loc,sid,dense⟩ := baseline
  let W := fun j => if j ∈ I then A j else Z j
  have eq (j) (hj : j ∈ I) : W j = A j := if_pos hj
  obtain ⟨B,sub,sz,good⟩ := goal W d 5 (by
    intro j
    unfold W
    split
    next h => exact (data j h).2.1
    next => exact loc j) (by
    intro j
    unfold W
    split
    next h => exact (data j h).2.2.1
    next => exact sid j) (by
    intro j hj
    unfold W
    split
    next h => exact (data j h).2.2.2.2.1
    next =>
      exact (dense j hj).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))
  have trim (i) (hi : i ∈ I) : ∃ U ⊆ B i, U.card = k i+1 := by
    apply exists_subset_card_eq
    have l := (data i hi).1
    have u := (data i hi).2.2.2.2.2.2.2.1
    by_contra! small
    exact u.not_ge ((sz i (by omega)).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (by omega) 2)))
  choose! C hc using trim
  have inside (i) (hi : i ∈ I) : C i ⊆ A i := by
    rw [← eq i hi]
    exact (hc i hi).1.trans (sub i)
  have apart (i) (hi : i ∈ I) (j) (hj : j ∈ I) (r : j/3 < i ∧ i < j) :
      Disjoint (D (C i)) (D (C j)) := by
    apply Finset.disjoint_left.mpr
    intro n hn hm
    obtain ⟨ne,he⟩ := mem_erase.mp hn
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp he
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    obtain ⟨⟨u,v⟩,hq,e⟩ := mem_image.mp (mem_erase.mp hm).2
    obtain ⟨hu,hv⟩ := mem_product.mp hq
    change a-b ≠ 0 at ne
    change u-v=a-b at e
    exact good i j r.1 r.2 a ((hc i hi).1 ha) b ((hc i hi).1 hb)
      u ((hc j hj).1 hu) v ((hc j hj).1 hv) (by omega) (by omega) e.symm
  have packed : P I C := by
    refine ⟨fun i hi => ⟨inside i hi,(hc i hi).2⟩,?_⟩
    intro i hi j hj r
    rcases r with r|r
    · exact apart i hi j hj r
    · exact (apart j hj i hi r).symm
  intro j hj
  refine ⟨C,⟨fun i hi => packed.1 i (mem_erase.mp hi).2,
    fun i hi z hz => packed.2 i (mem_erase.mp hi).2 z (mem_erase.mp hz).2⟩,
    C j,inside j hj,?_⟩
  intro F
  have sep : Disjoint (D (C j)) F := by
    apply Finset.disjoint_left.mpr
    intro n hn hm
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hm
    obtain ⟨hI,r⟩ := mem_filter.mp hi
    exact Finset.disjoint_left.mp (packed.2 i hI j hj r) h hn
  rw [Finset.disjoint_iff_inter_eq_empty.mp sep,card_empty,(hc j hj).2]
  nlinarith

/-- The two finite obstruction tests together are exact. -/
theorem criterion : OMA.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R2.H2 ↔ H1 ∧ H2 := by
  refine ⟨fun goal => ⟨?_,?_⟩,fun h => main h.1 h.2⟩
  all_goals
    intro I d A k size data _ P _
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < I.card by omega)
    exact ⟨j,hj,restore goal I d A k data j hj⟩

end OMA.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R2_H2_R2
