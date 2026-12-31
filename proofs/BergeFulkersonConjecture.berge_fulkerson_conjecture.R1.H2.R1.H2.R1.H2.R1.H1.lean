import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Adapted from @bdolan02 small-order cubic 3-edge-coloring classification.
/-!
Small-order elimination (3 <= m <= 4, i.e., 2 * m = 6 or 8): every simple cubic graph on 6 or 8
vertices admits a proper 3-edge-coloring (via triangle contraction and classification of K4,
triangular prism, K3,3, K4 disjoint union, triangle-diamond, Q3, and V8), contradicting
non-3-edge-colorability.
-/

open SimpleGraph Finset BergeFulkersonConjecture

namespace OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H2_R1_H1
/-  Proper 3-edge-colorings and bridge to `G.lineGraph.Colorable 3` -/

private def IsEdgeColor3 {V : Type*} (G : SimpleGraph V) (c : Sym2 V → Fin 3) : Prop :=
  ∀ v w z : V, G.Adj v w → G.Adj v z → c s(v, w) = c s(v, z) → w = z

private def HasEdgeColor3 {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ c : Sym2 V → Fin 3, IsEdgeColor3 G c

private lemma lineGraph_colorable_of_hasEdgeColor3 {V : Type} (G : SimpleGraph V)
    (h : HasEdgeColor3 G) : G.lineGraph.Colorable 3 := by
  obtain ⟨c, hc⟩ := h
  refine ⟨⟨fun e => c e.1, ?_⟩⟩
  rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hadj
  rw [SimpleGraph.lineGraph_adj_iff_exists] at hadj
  obtain ⟨hne, v, hv1, hv2⟩ := hadj
  obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hv1
  obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hv2
  dsimp only at hw hz
  intro hceq
  have h1 : G.Adj v w := by
    rw [hw] at he₁
    exact he₁
  have h2 : G.Adj v z := by
    rw [hz] at he₂
    exact he₂
  have hceq' : c s(v, w) = c s(v, z) := by
    simpa [hw, hz] using hceq
  have hwz : w = z := hc v w z h1 h2 hceq'
  apply hne
  apply Subtype.ext
  dsimp only
  rw [hw, hz, hwz]

private lemma isCubic_comap {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : W ≃ V) (hcub : IsCubic G) :
    IsCubic (G.comap e) := by
  intro w
  have hmap : (G.comap e).neighborFinset w = (G.neighborFinset (e w)).map e.symm.toEmbedding := by
    ext x
    simp [SimpleGraph.mem_neighborFinset]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hmap, Finset.card_map,
      SimpleGraph.card_neighborFinset_eq_degree, hcub (e w)]

private lemma hasEdgeColor3_of_comap {V W : Type*} (G : SimpleGraph V) (e : W ≃ V)
    (h : HasEdgeColor3 (G.comap e)) : HasEdgeColor3 G := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun s => c (Sym2.map e.symm s), ?_⟩
  intro v w z hvw hvz hceq
  have hvw' : (G.comap e).Adj (e.symm v) (e.symm w) := by simpa using hvw
  have hvz' : (G.comap e).Adj (e.symm v) (e.symm z) := by simpa using hvz
  have hceq' : c s(e.symm v, e.symm w) = c s(e.symm v, e.symm z) := by
    simpa [Sym2.map_mk] using hceq
  exact e.symm.injective (hc (e.symm v) (e.symm w) (e.symm z) hvw' hvz' hceq')

private def sym2Color {n : ℕ} (col : Fin n → Fin n → Fin 3)
    (hsym : ∀ i j, col i j = col j i) : Sym2 (Fin n) → Fin 3 :=
  Sym2.lift ⟨col, hsym⟩

private lemma hasEdgeColor3_of_finModel {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcub : IsCubic G)
    {n : ℕ} (hcard : Fintype.card V = n)
    (adj : Fin n → Fin n → Bool)
    (col : Fin n → Fin n → Fin 3)
    (hdeg : ∀ i : Fin n, ((List.finRange n).filter (fun j => adj i j)).length = 3)
    (hcsym : ∀ i j : Fin n, col i j = col j i)
    (hcol : ∀ i j k : Fin n, adj i j = true → adj i k = true → col i j = col i k → j = k)
    (f : Fin n → V) (hinj : Function.Injective f)
    (hle : ∀ i j : Fin n, adj i j = true → G.Adj (f i) (f j)) :
    HasEdgeColor3 G := by
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, by simp [hcard]⟩
  let e : Fin n ≃ V := Equiv.ofBijective f hbij
  have hadj_iff : ∀ i j : Fin n, G.Adj (e i) (e j) ↔ adj i j = true := by
    intro i
    have hsub : Finset.univ.filter (fun j : Fin n => adj i j = true) ⊆
        (G.comap e).neighborFinset i := by
      intro j hj
      rw [SimpleGraph.mem_neighborFinset]
      exact hle i j (Finset.mem_filter.1 hj).2
    have hcard_f : (Finset.univ.filter (fun j : Fin n => adj i j = true)).card = 3 := by
      have hmem : Finset.univ.filter (fun j : Fin n => adj i j = true) =
          ((List.finRange n).filter (fun j => adj i j)).toFinset := by
        ext j; simp
      rw [hmem, List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _), hdeg i]
    have heq : Finset.univ.filter (fun j : Fin n => adj i j = true) =
        (G.comap e).neighborFinset i :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [SimpleGraph.card_neighborFinset_eq_degree, isCubic_comap G e hcub i, hcard_f])
    intro j
    have := Finset.ext_iff.1 heq j
    simpa [SimpleGraph.mem_neighborFinset] using this.symm
  refine hasEdgeColor3_of_comap G e ⟨sym2Color col hcsym, ?_⟩
  intro i j k hij hik hceq
  exact hcol i j k ((hadj_iff i j).1 hij) ((hadj_iff i k).1 hik) hceq

/-  Canonical finite graphs and kernel-checked 3-edge-colorings -/

/-- `K_4` on `Fin 4`. -/
private def k4Adj (i j : Fin 4) : Bool := decide (i ≠ j)
private def k4Col (i j : Fin 4) : Fin 3 :=
  match i.val, j.val with
  | 0, 1 | 1, 0 | 2, 3 | 3, 2 => 0
  | 0, 2 | 2, 0 | 1, 3 | 3, 1 => 1
  | 0, 3 | 3, 0 | 1, 2 | 2, 1 => 2
  | _, _ => 0

private lemma k4_deg : ∀ i : Fin 4, ((List.finRange 4).filter (fun j => k4Adj i j)).length = 3 := by decide +kernel
private lemma k4_col_sym : ∀ i j : Fin 4, k4Col i j = k4Col j i := by decide +kernel
private lemma k4_col_prop : ∀ i j k : Fin 4, k4Adj i j = true → k4Adj i k = true → k4Col i j = k4Col i k → j = k := by decide +kernel

/-- Triangular prism `K_3 □ K_2` on `Fin 6`: triangles `{0,1,2}`, `{3,4,5}`, spokes `(0,3),(1,4),(2,5)`. -/
private def prismAdj (i j : Fin 6) : Bool :=
  match i.val, j.val with
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 0, 2 | 2, 0 => true
  | 3, 4 | 4, 3 | 4, 5 | 5, 4 | 3, 5 | 5, 3 => true
  | 0, 3 | 3, 0 | 1, 4 | 4, 1 | 2, 5 | 5, 2 => true
  | _, _ => false

private def prismCol (i j : Fin 6) : Fin 3 :=
  match i.val, j.val with
  | 0, 1 | 1, 0 | 3, 4 | 4, 3 | 2, 5 | 5, 2 => 0
  | 1, 2 | 2, 1 | 4, 5 | 5, 4 | 0, 3 | 3, 0 => 1
  | 0, 2 | 2, 0 | 3, 5 | 5, 3 | 1, 4 | 4, 1 => 2
  | _, _ => 0

private lemma prism_deg : ∀ i : Fin 6, ((List.finRange 6).filter (fun j => prismAdj i j)).length = 3 := by decide +kernel
private lemma prism_col_sym : ∀ i j : Fin 6, prismCol i j = prismCol j i := by decide +kernel
private lemma prism_col_prop : ∀ i j k : Fin 6, prismAdj i j = true → prismAdj i k = true → prismCol i j = prismCol i k → j = k := by decide +kernel

/-- Complete bipartite graph `K_{3,3}` on `Fin 6`: parts `{0,1,2}` and `{3,4,5}`. -/
private def k33Adj (i j : Fin 6) : Bool :=
  (i.val < 3 && 3 ≤ j.val) || (3 ≤ i.val && j.val < 3)

private def k33Col (i j : Fin 6) : Fin 3 :=
  match i.val, j.val with
  | 0, 3 | 3, 0 | 1, 4 | 4, 1 | 2, 5 | 5, 2 => 0
  | 0, 4 | 4, 0 | 1, 5 | 5, 1 | 2, 3 | 3, 2 => 1
  | 0, 5 | 5, 0 | 1, 3 | 3, 1 | 2, 4 | 4, 2 => 2
  | _, _ => 0

private lemma k33_deg : ∀ i : Fin 6, ((List.finRange 6).filter (fun j => k33Adj i j)).length = 3 := by decide +kernel
private lemma k33_col_sym : ∀ i j : Fin 6, k33Col i j = k33Col j i := by decide +kernel
private lemma k33_col_prop : ∀ i j k : Fin 6, k33Adj i j = true → k33Adj i k = true → k33Col i j = k33Col i k → j = k := by decide +kernel

/-- `K_4 ⊔ K_4` on `Fin 8`: components `{0,1,2,3}` and `{4,5,6,7}`. -/
private def k4k4Adj (i j : Fin 8) : Bool :=
  decide (i ≠ j) && ((i.val < 4 && j.val < 4) || (4 ≤ i.val && 4 ≤ j.val))

private def k4k4Col (i j : Fin 8) : Fin 3 :=
  match i.val, j.val with
  | 0, 1 | 1, 0 | 2, 3 | 3, 2 | 4, 5 | 5, 4 | 6, 7 | 7, 6 => 0
  | 0, 2 | 2, 0 | 1, 3 | 3, 1 | 4, 6 | 6, 4 | 5, 7 | 7, 5 => 1
  | 0, 3 | 3, 0 | 1, 2 | 2, 1 | 4, 7 | 7, 4 | 5, 6 | 6, 5 => 2
  | _, _ => 0

private lemma k4k4_deg : ∀ i : Fin 8, ((List.finRange 8).filter (fun j => k4k4Adj i j)).length = 3 := by decide +kernel
private lemma k4k4_col_sym : ∀ i j : Fin 8, k4k4Col i j = k4k4Col j i := by decide +kernel
private lemma k4k4_col_prop : ∀ i j k : Fin 8, k4k4Adj i j = true → k4k4Adj i k = true → k4k4Col i j = k4k4Col i k → j = k := by decide +kernel

/-- Diamond-plus-triangle cubic graph on `Fin 8`:
    `0=a, 1=b, 2=c, 3=u, 4=w, 5=x, 6=y, 7=z`. -/
private def diamondTriAdj (i j : Fin 8) : Bool :=
  match i.val, j.val with
  | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 1, 2 | 2, 1 => true
  | 0, 3 | 3, 0 | 1, 3 | 3, 1 => true
  | 3, 5 | 5, 3 | 2, 4 | 4, 2 => true
  | 5, 6 | 6, 5 | 5, 7 | 7, 5 | 6, 7 | 7, 6 | 4, 6 | 6, 4 | 4, 7 | 7, 4 => true
  | _, _ => false

private def diamondTriCol (i j : Fin 8) : Fin 3 :=
  match i.val, j.val with
  | 0, 1 | 1, 0 | 3, 5 | 5, 3 | 2, 4 | 4, 2 | 6, 7 | 7, 6 => 0
  | 0, 2 | 2, 0 | 1, 3 | 3, 1 | 5, 6 | 6, 5 | 4, 7 | 7, 4 => 1
  | 1, 2 | 2, 1 | 0, 3 | 3, 0 | 5, 7 | 7, 5 | 4, 6 | 6, 4 => 2
  | _, _ => 0

private lemma diamondTri_deg : ∀ i : Fin 8, ((List.finRange 8).filter (fun j => diamondTriAdj i j)).length = 3 := by decide +kernel
private lemma diamondTri_col_sym : ∀ i j : Fin 8, diamondTriCol i j = diamondTriCol j i := by decide +kernel
private lemma diamondTri_col_prop : ∀ i j k : Fin 8, diamondTriAdj i j = true → diamondTriAdj i k = true → diamondTriCol i j = diamondTriCol i k → j = k := by decide +kernel

/-- 3-cube `Q_3` on `Fin 8`:
    `0=v0, 1=a1, 2=a2, 3=a3, 4=b1, 5=b2, 6=b3, 7=b4` with `a1≁b3, a2≁b4, a3≁b2`. -/
private def cubeAdj (i j : Fin 8) : Bool :=
  match i.val, j.val with
  | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 0, 3 | 3, 0 => true
  | 4, 5 | 5, 4 | 4, 6 | 6, 4 | 4, 7 | 7, 4 => true
  | 1, 5 | 5, 1 | 2, 5 | 5, 2 => true
  | 2, 6 | 6, 2 | 3, 6 | 6, 3 => true
  | 3, 7 | 7, 3 | 1, 7 | 7, 1 => true
  | _, _ => false

private def cubeCol (i j : Fin 8) : Fin 3 :=
  match i.val, j.val with
  | 0, 1 | 1, 0 | 4, 6 | 6, 4 | 2, 5 | 5, 2 | 3, 7 | 7, 3 => 0
  | 0, 2 | 2, 0 | 4, 7 | 7, 4 | 1, 5 | 5, 1 | 3, 6 | 6, 3 => 1
  | 0, 3 | 3, 0 | 4, 5 | 5, 4 | 2, 6 | 6, 2 | 1, 7 | 7, 1 => 2
  | _, _ => 0

private lemma cube_deg : ∀ i : Fin 8, ((List.finRange 8).filter (fun j => cubeAdj i j)).length = 3 := by decide +kernel
private lemma cube_col_sym : ∀ i j : Fin 8, cubeCol i j = cubeCol j i := by decide +kernel
private lemma cube_col_prop : ∀ i j k : Fin 8, cubeAdj i j = true → cubeAdj i k = true → cubeCol i j = cubeCol i k → j = k := by decide +kernel

/-- Wagner graph / Möbius ladder `V_8` on `Fin 8`:
    `0=v0, 1=a1, 2=a2, 3=a3, 4=b1, 5=b2, 6=b3, 7=b4`. -/
private def wagnerAdj (i j : Fin 8) : Bool :=
  match i.val, j.val with
  | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 0, 3 | 3, 0 => true
  | 1, 5 | 5, 1 | 1, 7 | 7, 1 => true
  | 2, 6 | 6, 2 | 2, 4 | 4, 2 => true
  | 3, 4 | 4, 3 | 3, 7 | 7, 3 => true
  | 4, 5 | 5, 4 | 5, 6 | 6, 5 | 6, 7 | 7, 6 => true
  | _, _ => false

private def wagnerCol (i j : Fin 8) : Fin 3 :=
  match i.val, j.val with
  | 0, 1 | 1, 0 | 2, 4 | 4, 2 | 3, 7 | 7, 3 | 5, 6 | 6, 5 => 0
  | 0, 2 | 2, 0 | 1, 5 | 5, 1 | 3, 4 | 4, 3 | 6, 7 | 7, 6 => 1
  | 0, 3 | 3, 0 | 1, 7 | 7, 1 | 2, 6 | 6, 2 | 4, 5 | 5, 4 => 2
  | _, _ => 0

private lemma wagner_deg : ∀ i : Fin 8, ((List.finRange 8).filter (fun j => wagnerAdj i j)).length = 3 := by decide +kernel
private lemma wagner_col_sym : ∀ i j : Fin 8, wagnerCol i j = wagnerCol j i := by decide +kernel
private lemma wagner_col_prop : ∀ i j k : Fin 8, wagnerAdj i j = true → wagnerAdj i k = true → wagnerCol i j = wagnerCol i k → j = k := by decide +kernel

/-  Elementary neighbor-set helpers -/

private lemma card_neighborFinset_eq_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcub : IsCubic G) (v : V) :
    (G.neighborFinset v).card = 3 := by
  rw [SimpleGraph.card_neighborFinset_eq_degree, hcub v]

private lemma unique_third_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcub : IsCubic G)
    {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : b ≠ c) :
    ∃ u : V, G.Adj a u ∧ u ≠ b ∧ u ≠ c ∧
      ∀ z : V, G.Adj a z → z = b ∨ z = c ∨ z = u := by
  have hb : b ∈ G.neighborFinset a := (SimpleGraph.mem_neighborFinset G a b).2 hab
  have hc : c ∈ (G.neighborFinset a).erase b :=
    Finset.mem_erase.2 ⟨hbc.symm, (SimpleGraph.mem_neighborFinset G a c).2 hac⟩
  have hcard1 : (((G.neighborFinset a).erase b).erase c).card = 1 := by
    have h1 := Finset.card_erase_of_mem hb
    have h2 := Finset.card_erase_of_mem hc
    have h3 := card_neighborFinset_eq_three G hcub a
    omega
  obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hcard1
  have humem : u ∈ ((G.neighborFinset a).erase b).erase c := by rw [hu]; simp
  have huc : u ≠ c := (Finset.mem_erase.1 humem).1
  have hub : u ≠ b := (Finset.mem_erase.1 (Finset.mem_erase.1 humem).2).1
  have hau : G.Adj a u :=
    (SimpleGraph.mem_neighborFinset G a u).1 (Finset.mem_erase.1 (Finset.mem_erase.1 humem).2).2
  refine ⟨u, hau, hub, huc, ?_⟩
  intro z haz
  by_cases hzb : z = b
  · exact Or.inl hzb
  · by_cases hzc : z = c
    · exact Or.inr (Or.inl hzc)
    · right; right
      have hzmem : z ∈ ((G.neighborFinset a).erase b).erase c :=
        Finset.mem_erase.2 ⟨hzc, Finset.mem_erase.2 ⟨hzb, (SimpleGraph.mem_neighborFinset G a z).2 haz⟩⟩
      rw [hu, Finset.mem_singleton] at hzmem
      exact hzmem

private lemma neighborFinset_eq_of_subset_card_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcub : IsCubic G)
    {v : V} {S : Finset V} (hsub : G.neighborFinset v ⊆ S) (hcard : S.card = 3) :
    ∀ x ∈ S, G.Adj v x := by
  have heq : G.neighborFinset v = S :=
    Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_three G hcub v, hcard])
  intro x hx
  rw [← heq, SimpleGraph.mem_neighborFinset] at hx
  exact hx

/-  Order 4 -/

private lemma hasEdgeColor3_of_card_four {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcub : IsCubic G) (hcard : Fintype.card V = 4) :
    HasEdgeColor3 G := by
  let e : Fin 4 ≃ V := (Fintype.equivFinOfCardEq hcard).symm
  refine hasEdgeColor3_of_finModel G hcub hcard k4Adj k4Col k4_deg k4_col_sym k4_col_prop e e.injective ?_
  intro i j hij
  have hne : e i ≠ e j := fun h => by
    have : i = j := e.injective h
    simp [k4Adj, this] at hij
  have hsub : G.neighborFinset (e i) ⊆ Finset.univ.erase (e i) := by
    intro w hw
    exact Finset.mem_erase.2 ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G _ _).1 hw)).symm, Finset.mem_univ w⟩
  have hcer : (Finset.univ.erase (e i)).card = 3 := by
    have h1 := Finset.card_erase_add_one (Finset.mem_univ (e i))
    rw [Finset.card_univ, hcard] at h1
    omega
  exact neighborFinset_eq_of_subset_card_three G hcub hsub hcer (e j) (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩)

/-  Order 6 -/

private lemma hasEdgeColor3_of_card_six {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcub : IsCubic G) (hcard : Fintype.card V = 6) :
    HasEdgeColor3 G := by
  by_cases htri : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
  · -- Case A: G has a triangle {a, b, c} → uniquely the prism K_3 □ K_2
    obtain ⟨a, b, c, hab, hbc, hca⟩ := htri
    have hne_ab : a ≠ b := G.ne_of_adj hab
    have hne_bc : b ≠ c := G.ne_of_adj hbc
    have hne_ca : c ≠ a := G.ne_of_adj hca
    obtain ⟨d, had, hdb, hdc, ha_all⟩ := unique_third_neighbor G hcub hab hca.symm hne_bc
    obtain ⟨e, hbe, hea, hec, hb_all⟩ := unique_third_neighbor G hcub hab.symm hbc hne_ca.symm
    obtain ⟨f, hcf, hca', hcb, hc_all⟩ := unique_third_neighbor G hcub hca hbc.symm hne_ab
    have hda : d ≠ a := (G.ne_of_adj had).symm
    have heb : e ≠ b := (G.ne_of_adj hbe).symm
    have hfc : f ≠ c := (G.ne_of_adj hcf).symm
    let T : Finset V := {a, b, c}
    let R : Finset V := Finset.univ \ T
    have hTcard : T.card = 3 := by
      simp [T, hne_ab, hne_bc, hne_ca.symm]
    have hRcard : R.card = 3 := by
      have := Finset.card_sdiff_of_subset (Finset.subset_univ T)
      simp [R, hcard, hTcard] at this ⊢
      omega
    have hdR : d ∈ R := by simp [R, T, hda, hdb, hdc]
    have heR : e ∈ R := by simp [R, T, hea, heb, hec]
    have hfR : f ∈ R := by simp [R, T, hca', hcb, hfc]
    -- Show d, e, f are pairwise distinct (else some x ∈ R \ {d, e, f} has degree ≤ 2)
    have hdef_ne : d ≠ e ∧ d ≠ f ∧ e ≠ f := by
      have hnot_sub : ¬ ({d, e, f} : Finset V).card < 3 := by
        intro hlt
        have hsub : ({d, e, f} : Finset V) ⊆ R := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hdiff : (R \ {d, e, f}).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have : R ⊆ {d, e, f} := Finset.sdiff_eq_empty_iff_subset.1 hemp
          have := Finset.card_le_card this
          omega
        obtain ⟨x, hx⟩ := hdiff
        have hxR : x ∈ R := (Finset.mem_sdiff.1 hx).1
        have hxdef : x ∉ ({d, e, f} : Finset V) := (Finset.mem_sdiff.1 hx).2
        have hxa : ¬ G.Adj x a := fun h => by
          rcases ha_all x h.symm with rfl | rfl | rfl
          · simp [R, T] at hxR
          · simp [R, T] at hxR
          · exact hxdef (by simp)
        have hxb : ¬ G.Adj x b := fun h => by
          rcases hb_all x h.symm with rfl | rfl | rfl
          · simp [R, T] at hxR
          · simp [R, T] at hxR
          · exact hxdef (by simp)
        have hxc : ¬ G.Adj x c := fun h => by
          rcases hc_all x h.symm with rfl | rfl | rfl
          · simp [R, T] at hxR
          · simp [R, T] at hxR
          · exact hxdef (by simp)
        have hnsub : G.neighborFinset x ⊆ R.erase x := by
          intro w hw
          have hxw : G.Adj x w := (SimpleGraph.mem_neighborFinset G x w).1 hw
          refine Finset.mem_erase.2 ⟨(G.ne_of_adj hxw).symm, ?_⟩
          simp only [R, T, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
            Finset.mem_singleton, true_and, not_or]
          exact ⟨fun h => hxa (h ▸ hxw), fun h => hxb (h ▸ hxw), fun h => hxc (h ▸ hxw)⟩
        have hle := Finset.card_le_card hnsub
        rw [card_neighborFinset_eq_three G hcub x, Finset.card_erase_of_mem hxR, hRcard] at hle
        omega
      have h3 : ({d, e, f} : Finset V).card = 3 := by
        have hle : ({d, e, f} : Finset V).card ≤ 3 := by
          have := Finset.card_insert_le d {e, f}
          have := Finset.card_insert_le e {f}
          simp at *
          omega
        omega
      by_contra hbad
      push Not at hbad
      by_cases hde : d = e
      · subst hde; have : ({d, d, f} : Finset V).card ≤ 2 := by
          rw [show ({d, d, f} : Finset V) = {d, f} by ext; simp]
          exact (Finset.card_insert_le d {f}).trans (by simp)
        omega
      · by_cases hdf : d = f
        · subst hdf; have : ({d, e, d} : Finset V).card ≤ 2 := by
            rw [show ({d, e, d} : Finset V) = {d, e} by ext; simp; tauto]
            exact (Finset.card_insert_le d {e}).trans (by simp)
          omega
        · have hef : e = f := hbad hde hdf
          subst hef; have : ({d, e, e} : Finset V).card ≤ 2 := by
            rw [show ({d, e, e} : Finset V) = {d, e} by ext; simp]
            exact (Finset.card_insert_le d {e}).trans (by simp)
          omega
    obtain ⟨hde, hdf, hef⟩ := hdef_ne
    -- Hence R = {d, e, f}, and each of d, e, f has its 2 remaining neighbors inside R
    have hReq : R = {d, e, f} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · simp [hRcard, hde, hdf, hef]
    have hdb_n : ¬ G.Adj d b := fun h => by
      rcases hb_all d h.symm with rfl | rfl | rfl <;> [exact hda rfl; exact hdc rfl; exact hde rfl]
    have hdc_n : ¬ G.Adj d c := fun h => by
      rcases hc_all d h.symm with rfl | rfl | rfl <;> [exact hda rfl; exact hdb rfl; exact hdf rfl]
    have hea_n : ¬ G.Adj e a := fun h => by
      rcases ha_all e h.symm with rfl | rfl | rfl <;> [exact heb rfl; exact hec rfl; exact hde.symm rfl]
    have hec_n : ¬ G.Adj e c := fun h => by
      rcases hc_all e h.symm with rfl | rfl | rfl <;> [exact hea rfl; exact heb rfl; exact hef rfl]
    have hd_sub : G.neighborFinset d ⊆ {a, e, f} := by
      intro w hw
      have hdw : G.Adj d w := (SimpleGraph.mem_neighborFinset G d w).1 hw
      by_cases hwT : w ∈ T
      · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hwT
        rcases hwT with rfl | rfl | rfl
        · simp
        · exact (hdb_n hdw).elim
        · exact (hdc_n hdw).elim
      · have hwR : w ∈ R := Finset.mem_sdiff.2 ⟨Finset.mem_univ w, hwT⟩
        rw [hReq] at hwR
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwR ⊢
        rcases hwR with rfl | rfl | rfl
        · exact (G.ne_of_adj hdw rfl).elim
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    have hde_adj : G.Adj d e := neighborFinset_eq_of_subset_card_three G hcub hd_sub
      (by simp [hea.symm, hca'.symm, hef]) e (by simp)
    have hdf_adj : G.Adj d f := neighborFinset_eq_of_subset_card_three G hcub hd_sub
      (by simp [hea.symm, hca'.symm, hef]) f (by simp)
    have he_sub : G.neighborFinset e ⊆ {b, d, f} := by
      intro w hw
      have hew : G.Adj e w := (SimpleGraph.mem_neighborFinset G e w).1 hw
      by_cases hwT : w ∈ T
      · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hwT
        rcases hwT with rfl | rfl | rfl
        · exact (hea_n hew).elim
        · simp
        · exact (hec_n hew).elim
      · have hwR : w ∈ R := Finset.mem_sdiff.2 ⟨Finset.mem_univ w, hwT⟩
        rw [hReq] at hwR
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwR ⊢
        rcases hwR with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact (G.ne_of_adj hew rfl).elim
        · exact Or.inr (Or.inr rfl)
    have hef_adj : G.Adj e f := neighborFinset_eq_of_subset_card_three G hcub he_sub
      (by simp [hdb.symm, hcb.symm, hdf]) f (by simp)
    let fn : Fin 6 → V := ![a, b, c, d, e, f]
    refine hasEdgeColor3_of_finModel G hcub hcard prismAdj prismCol prism_deg prism_col_sym prism_col_prop fn ?_ ?_
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [fn] at hij ⊢ <;>
        first | exact hne_ab hij | exact hne_ab hij.symm | exact hne_bc hij | exact hne_bc hij.symm
              | exact hne_ca hij | exact hne_ca hij.symm | exact hda hij | exact hda hij.symm
              | exact hdb hij | exact hdb hij.symm | exact hdc hij | exact hdc hij.symm
              | exact hea hij | exact hea hij.symm | exact heb hij | exact heb hij.symm
              | exact hec hij | exact hec hij.symm | exact hca' hij | exact hca' hij.symm
              | exact hcb hij | exact hcb hij.symm | exact hfc hij | exact hfc hij.symm
              | exact hde hij | exact hde hij.symm | exact hdf hij | exact hdf hij.symm
              | exact hef hij | exact hef hij.symm
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact (Bool.false_ne_true hij).elim
        | (simp [fn];
           first | exact hab | exact hab.symm | exact hbc | exact hbc.symm
                 | exact hca | exact hca.symm | exact had | exact had.symm
                 | exact hbe | exact hbe.symm | exact hcf | exact hcf.symm
                 | exact hde_adj | exact hde_adj.symm | exact hdf_adj | exact hdf_adj.symm
                 | exact hef_adj | exact hef_adj.symm)
  · -- Case B: G is triangle-free on 6 vertices → uniquely K_{3,3}
    have hneV : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨v0⟩ := hneV
    obtain ⟨a0, a1, a2, h01, h02, h12, hN0⟩ :=
      Finset.card_eq_three.1 (card_neighborFinset_eq_three G hcub v0)
    have hv0a0 : G.Adj v0 a0 := (SimpleGraph.mem_neighborFinset G v0 a0).1 (by rw [hN0]; simp)
    have hv0a1 : G.Adj v0 a1 := (SimpleGraph.mem_neighborFinset G v0 a1).1 (by rw [hN0]; simp)
    have hv0a2 : G.Adj v0 a2 := (SimpleGraph.mem_neighborFinset G v0 a2).1 (by rw [hN0]; simp)
    have hne_v0 : v0 ≠ a0 ∧ v0 ≠ a1 ∧ v0 ≠ a2 :=
      ⟨G.ne_of_adj hv0a0, G.ne_of_adj hv0a1, G.ne_of_adj hv0a2⟩
    have hind01 : ¬ G.Adj a0 a1 := fun h => htri ⟨v0, a0, a1, hv0a0, h, hv0a1.symm⟩
    have hind02 : ¬ G.Adj a0 a2 := fun h => htri ⟨v0, a0, a2, hv0a0, h, hv0a2.symm⟩
    have hind12 : ¬ G.Adj a1 a2 := fun h => htri ⟨v0, a1, a2, hv0a1, h, hv0a2.symm⟩
    let S : Finset V := {v0, a0, a1, a2}
    let B : Finset V := Finset.univ \ S
    have hScard : S.card = 4 := by
      simp [S, hne_v0.1, hne_v0.2.1, hne_v0.2.2, h01, h02, h12]
    have hBcard : B.card = 2 := by
      have := Finset.card_sdiff_of_subset (Finset.subset_univ S)
      simp [B, hcard, hScard] at this ⊢
      omega
    obtain ⟨b0, b1, hb01, hBeq⟩ := Finset.card_eq_two.1 hBcard
    have hb0S : b0 ∉ S := (Finset.mem_sdiff.1 (by rw [hBeq]; simp : b0 ∈ B)).2
    have hb1S : b1 ∉ S := (Finset.mem_sdiff.1 (by rw [hBeq]; simp : b1 ∈ B)).2
    have hne_b0 : b0 ≠ v0 ∧ b0 ≠ a0 ∧ b0 ≠ a1 ∧ b0 ≠ a2 := by simpa [S, not_or] using hb0S
    have hne_b1 : b1 ≠ v0 ∧ b1 ≠ a0 ∧ b1 ≠ a1 ∧ b1 ≠ a2 := by simpa [S, not_or] using hb1S
    have ha_sub : ∀ x ∈ ({a0, a1, a2} : Finset V), G.neighborFinset x ⊆ {v0, b0, b1} := by
      intro x hx w hw
      have hxw : G.Adj x w := (SimpleGraph.mem_neighborFinset G x w).1 hw
      by_cases hwS : w ∈ S
      · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hwS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hwS with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · rcases hx with rfl | rfl | rfl
          · exact (G.ne_of_adj hxw rfl).elim
          · exact (hind01 hxw.symm).elim
          · exact (hind02 hxw.symm).elim
        · rcases hx with rfl | rfl | rfl
          · exact (hind01 hxw).elim
          · exact (G.ne_of_adj hxw rfl).elim
          · exact (hind12 hxw.symm).elim
        · rcases hx with rfl | rfl | rfl
          · exact (hind02 hxw).elim
          · exact (hind12 hxw).elim
          · exact (G.ne_of_adj hxw rfl).elim
      · have hwB : w ∈ B := Finset.mem_sdiff.2 ⟨Finset.mem_univ w, hwS⟩
        rw [hBeq] at hwB
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwB ⊢
        rcases hwB with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    have hcard_vbb : ({v0, b0, b1} : Finset V).card = 3 := by
      simp [hne_b0.1.symm, hne_b1.1.symm, hb01]
    have ha0b0 : G.Adj a0 b0 := neighborFinset_eq_of_subset_card_three G hcub (ha_sub a0 (by simp)) hcard_vbb b0 (by simp)
    have ha0b1 : G.Adj a0 b1 := neighborFinset_eq_of_subset_card_three G hcub (ha_sub a0 (by simp)) hcard_vbb b1 (by simp)
    have ha1b0 : G.Adj a1 b0 := neighborFinset_eq_of_subset_card_three G hcub (ha_sub a1 (by simp)) hcard_vbb b0 (by simp)
    have ha1b1 : G.Adj a1 b1 := neighborFinset_eq_of_subset_card_three G hcub (ha_sub a1 (by simp)) hcard_vbb b1 (by simp)
    have ha2b0 : G.Adj a2 b0 := neighborFinset_eq_of_subset_card_three G hcub (ha_sub a2 (by simp)) hcard_vbb b0 (by simp)
    have ha2b1 : G.Adj a2 b1 := neighborFinset_eq_of_subset_card_three G hcub (ha_sub a2 (by simp)) hcard_vbb b1 (by simp)
    let fn : Fin 6 → V := ![v0, b0, b1, a0, a1, a2]
    refine hasEdgeColor3_of_finModel G hcub hcard k33Adj k33Col k33_deg k33_col_sym k33_col_prop fn ?_ ?_
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [fn] at hij ⊢ <;>
        first | exact hne_v0.1 hij | exact hne_v0.1 hij.symm
              | exact hne_v0.2.1 hij | exact hne_v0.2.1 hij.symm
              | exact hne_v0.2.2 hij | exact hne_v0.2.2 hij.symm
              | exact h01 hij | exact h01 hij.symm | exact h02 hij | exact h02 hij.symm
              | exact h12 hij | exact h12 hij.symm | exact hb01 hij | exact hb01 hij.symm
              | exact hne_b0.1 hij | exact hne_b0.1 hij.symm
              | exact hne_b0.2.1 hij | exact hne_b0.2.1 hij.symm
              | exact hne_b0.2.2.1 hij | exact hne_b0.2.2.1 hij.symm
              | exact hne_b0.2.2.2 hij | exact hne_b0.2.2.2 hij.symm
              | exact hne_b1.1 hij | exact hne_b1.1 hij.symm
              | exact hne_b1.2.1 hij | exact hne_b1.2.1 hij.symm
              | exact hne_b1.2.2.1 hij | exact hne_b1.2.2.1 hij.symm
              | exact hne_b1.2.2.2 hij | exact hne_b1.2.2.2 hij.symm
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact (Bool.false_ne_true hij).elim
        | (simp [fn];
           first | exact hv0a0 | exact hv0a0.symm | exact hv0a1 | exact hv0a1.symm
                 | exact hv0a2 | exact hv0a2.symm | exact ha0b0 | exact ha0b0.symm
                 | exact ha0b1 | exact ha0b1.symm | exact ha1b0 | exact ha1b0.symm
                 | exact ha1b1 | exact ha1b1.symm | exact ha2b0 | exact ha2b0.symm
                 | exact ha2b1 | exact ha2b1.symm)

/-  Order 8: Triangle contraction (Subcase 1a) -/

private lemma hasEdgeColor3_of_triangle_distinct_outside {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcub : IsCubic G) (hcard : Fintype.card V = 8)
    {a b c u v w : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hau : G.Adj a u) (hbv : G.Adj b v) (hcw : G.Adj c w)
    (ha_all : ∀ z, G.Adj a z → z = b ∨ z = c ∨ z = u)
    (hb_all : ∀ z, G.Adj b z → z = a ∨ z = c ∨ z = v)
    (hc_all : ∀ z, G.Adj c z → z = a ∨ z = b ∨ z = w)
    (huT : u ≠ a ∧ u ≠ b ∧ u ≠ c)
    (hvT : v ≠ a ∧ v ≠ b ∧ v ≠ c)
    (hwT : w ≠ a ∧ w ≠ b ∧ w ≠ c)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    HasEdgeColor3 G := by
  let R := {x : V // x ≠ a ∧ x ≠ b ∧ x ≠ c}
  let u' : R := ⟨u, huT⟩
  let v' : R := ⟨v, hvT⟩
  let w' : R := ⟨w, hwT⟩
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hne_bc : b ≠ c := G.ne_of_adj hbc
  have hne_ca : c ≠ a := G.ne_of_adj hca
  have hu'v' : u' ≠ v' := fun h => huv (congrArg Subtype.val h)
  have hu'w' : u' ≠ w' := fun h => huw (congrArg Subtype.val h)
  have hv'w' : v' ≠ w' := fun h => hvw (congrArg Subtype.val h)
  -- Contract triangle {a, b, c} to `none : Option R`
  let G' : SimpleGraph (Option R) := {
    Adj := fun p q =>
      match p, q with
      | none, some x => x = u' ∨ x = v' ∨ x = w'
      | some x, none => x = u' ∨ x = v' ∨ x = w'
      | some x, some y => G.Adj x.1 y.1
      | none, none => False
    symm := ⟨by
      intro p q h
      cases p <;> cases q
      · exact h
      · exact h
      · exact h
      · exact h.symm⟩
    loopless := ⟨by
      intro p h
      cases p with
      | none => exact h
      | some x => exact G.ne_of_adj h rfl⟩
  }
  let : DecidableRel G'.Adj := fun p q => by
    cases p <;> cases q <;> dsimp [G'] <;> infer_instance
  have hcardR : Fintype.card R = 5 := by
    have hT : ({a, b, c} : Finset V).card = 3 := by simp [hne_ab, hne_bc, hne_ca.symm]
    have hR : (Finset.univ.filter (fun x : V => x ≠ a ∧ x ≠ b ∧ x ≠ c)).card =
        (Finset.univ \ ({a, b, c} : Finset V)).card := by
      congr 1; ext x; simp [not_or]
    have hsdiff := Finset.card_sdiff_of_subset (Finset.subset_univ ({a, b, c} : Finset V))
    rw [Finset.card_univ, hcard, hT] at hsdiff
    rw [Fintype.card_subtype, hR]
    omega
  have hcard6 : Fintype.card (Option R) = 6 := by
    rw [Fintype.card_option, hcardR]
  -- Prove G' is cubic
  have hcub' : IsCubic G' := by
    intro p
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    cases p with
    | none =>
      have hN : G'.neighborFinset none = {some u', some v', some w'} := by
        ext q
        cases q with
        | none => simp [SimpleGraph.mem_neighborFinset, G']
        | some x => simp [SimpleGraph.mem_neighborFinset, G']
      rw [hN]
      simp [hu'v', hu'w', hv'w']
    | some x =>
      -- Bijection between G'.neighborFinset (some x) and G.neighborFinset x.1
      have hx_not_T : x.1 ≠ a ∧ x.1 ≠ b ∧ x.1 ≠ c := x.2
      have hcard_x : (G.neighborFinset x.1).card = 3 := card_neighborFinset_eq_three G hcub x.1
      -- Map each q ∈ G'.neighborFinset (some x) to V
      let toV : Option R → V
        | some y => y.1
        | none => if x = u' then a else if x = v' then b else c
      have hbij : (G'.neighborFinset (some x)).card = (G.neighborFinset x.1).card := by
        refine Finset.card_bij (fun q _ => toV q) ?_ ?_ ?_
        · intro q hq
          rw [SimpleGraph.mem_neighborFinset] at hq ⊢
          cases q with
          | some y => exact hq
          | none =>
            dsimp [G'] at hq
            rcases hq with h | h | h
            · simp [toV, h]; exact hau.symm
            · simp [toV, h, hu'v'.symm]; exact hbv.symm
            · simp [toV, h, hu'w'.symm, hv'w'.symm]; exact hcw.symm
        · intro q1 hq1 q2 hq2 heq
          cases q1 with
          | none =>
            cases q2 with
            | none => rfl
            | some y2 =>
              exfalso
              dsimp [toV] at heq
              split_ifs at heq
              · exact y2.2.1 heq.symm
              · exact y2.2.2.1 heq.symm
              · exact y2.2.2.2 heq.symm
          | some y1 =>
            cases q2 with
            | none =>
              exfalso
              dsimp [toV] at heq
              split_ifs at heq
              · exact y1.2.1 heq
              · exact y1.2.2.1 heq
              · exact y1.2.2.2 heq
            | some y2 =>
              exact congrArg some (Subtype.ext heq)
        · intro y hy
          rw [SimpleGraph.mem_neighborFinset] at hy
          by_cases hyT : y = a ∨ y = b ∨ y = c
          · refine ⟨none, ?_, ?_⟩
            · rw [SimpleGraph.mem_neighborFinset]
              rcases hyT with rfl | rfl | rfl
              · rcases ha_all x.1 hy.symm with h | h | h
                · exact (hx_not_T.2.1 h).elim
                · exact (hx_not_T.2.2 h).elim
                · exact Or.inl (Subtype.ext h)
              · rcases hb_all x.1 hy.symm with h | h | h
                · exact (hx_not_T.1 h).elim
                · exact (hx_not_T.2.2 h).elim
                · exact Or.inr (Or.inl (Subtype.ext h))
              · rcases hc_all x.1 hy.symm with h | h | h
                · exact (hx_not_T.1 h).elim
                · exact (hx_not_T.2.1 h).elim
                · exact Or.inr (Or.inr (Subtype.ext h))
            · rcases hyT with rfl | rfl | rfl
              · have hxu : x = u' := by
                  rcases ha_all x.1 hy.symm with h | h | h
                  · exact (hx_not_T.2.1 h).elim
                  · exact (hx_not_T.2.2 h).elim
                  · exact Subtype.ext h
                simp [toV, hxu]
              · have hxv : x = v' := by
                  rcases hb_all x.1 hy.symm with h | h | h
                  · exact (hx_not_T.1 h).elim
                  · exact (hx_not_T.2.2 h).elim
                  · exact Subtype.ext h
                simp [toV, hxv, hu'v'.symm]
              · have hxw : x = w' := by
                  rcases hc_all x.1 hy.symm with h | h | h
                  · exact (hx_not_T.1 h).elim
                  · exact (hx_not_T.2.1 h).elim
                  · exact Subtype.ext h
                simp [toV, hxw, hu'w'.symm, hv'w'.symm]
          · push Not at hyT
            exact ⟨some ⟨y, hyT⟩, (SimpleGraph.mem_neighborFinset G' _ _).2 hy, rfl⟩
      omega
  -- Color G' by the 6-vertex theorem
  obtain ⟨c', hc'⟩ := hasEdgeColor3_of_card_six G' hcub' hcard6
  let c1 : Fin 3 := c' s(none, some u')
  let c2 : Fin 3 := c' s(none, some v')
  let c3 : Fin 3 := c' s(none, some w')
  have hc12 : c1 ≠ c2 := fun h => hu'v' (Option.some.inj (hc' none (some u') (some v')
    (Or.inl rfl) (Or.inr (Or.inl rfl)) h))
  have hc13 : c1 ≠ c3 := fun h => hu'w' (Option.some.inj (hc' none (some u') (some w')
    (Or.inl rfl) (Or.inr (Or.inr rfl)) h))
  have hc23 : c2 ≠ c3 := fun h => hv'w' (Option.some.inj (hc' none (some v') (some w')
    (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) h))
  -- Lift coloring c' to G
  let mapV : V → Option R := fun x =>
    if hx : x ≠ a ∧ x ≠ b ∧ x ≠ c then some ⟨x, hx⟩ else none
  let f : V → V → Fin 3 := fun x y =>
    if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then c3
    else if (x = a ∧ y = c) ∨ (x = c ∧ y = a) then c2
    else if (x = b ∧ y = c) ∨ (x = c ∧ y = b) then c1
    else c' s(mapV x, mapV y)
  have hfsym : ∀ x y, f x y = f y x := by
    intro x y
    have hsw : ∀ p q : V, ((x = p ∧ y = q) ∨ (x = q ∧ y = p)) ↔
        ((y = p ∧ x = q) ∨ (y = q ∧ x = p)) := fun _ _ =>
      ⟨fun h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩),
       fun h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩
    dsimp only [f]
    simp only [hsw a b, hsw a c, hsw b c]
    split_ifs <;> try rfl
    rw [Sym2.eq_swap]
  have hmap_a : mapV a = none := by simp [mapV]
  have hmap_b : mapV b = none := by simp [mapV]
  have hmap_c : mapV c = none := by simp [mapV]
  have hmap_u : mapV u = some u' := by simp [mapV, huT, u']
  have hmap_v : mapV v = some v' := by simp [mapV, hvT, v']
  have hmap_w : mapV w = some w' := by simp [mapV, hwT, w']
  have hfab : f a b = c3 := by simp [f]
  have hfac : f a c = c2 := by simp [f, hne_bc.symm, hne_ab]
  have hfau : f a u = c1 := by simp [f, huT.2.1, huT.2.2, hne_ab, hne_ca.symm, hmap_a, hmap_u, c1]
  have hfba : f b a = c3 := by simp [f]
  have hfbc : f b c = c1 := by simp [f, hne_ab.symm, hne_ca, hne_bc]
  have hfbv : f b v = c2 := by simp [f, hne_ab.symm, hvT.1, hne_bc, hvT.2.2, hmap_b, hmap_v, c2]
  have hfca : f c a = c2 := by simp [f, hne_ca, hne_bc.symm]
  have hfcb : f c b = c1 := by simp [f, hne_ca, hne_bc.symm, hne_ab.symm]
  have hfcw : f c w = c3 := by simp [f, hne_ca, hne_bc.symm, hwT.1, hwT.2.1, hmap_c, hmap_w, c3]
  refine ⟨Sym2.lift ⟨f, hfsym⟩, ?_⟩
  intro x y z hxy hxz hceq
  change f x y = f x z at hceq
  by_cases hxa : x = a
  · subst hxa
    have hy : y = b ∨ y = c ∨ y = u := ha_all y hxy
    have hz : z = b ∨ z = c ∨ z = u := ha_all z hxz
    rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
    · rfl
    · rw [hfab, hfac] at hceq; exact (hc23.symm hceq).elim
    · rw [hfab, hfau] at hceq; exact (hc13.symm hceq).elim
    · rw [hfac, hfab] at hceq; exact (hc23 hceq).elim
    · rfl
    · rw [hfac, hfau] at hceq; exact (hc12.symm hceq).elim
    · rw [hfau, hfab] at hceq; exact (hc13 hceq).elim
    · rw [hfau, hfac] at hceq; exact (hc12 hceq).elim
    · rfl
  · by_cases hxb : x = b
    · subst hxb
      have hy : y = a ∨ y = c ∨ y = v := hb_all y hxy
      have hz : z = a ∨ z = c ∨ z = v := hb_all z hxz
      rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
      · rfl
      · rw [hfba, hfbc] at hceq; exact (hc13.symm hceq).elim
      · rw [hfba, hfbv] at hceq; exact (hc23.symm hceq).elim
      · rw [hfbc, hfba] at hceq; exact (hc13 hceq).elim
      · rfl
      · rw [hfbc, hfbv] at hceq; exact (hc12 hceq).elim
      · rw [hfbv, hfba] at hceq; exact (hc23 hceq).elim
      · rw [hfbv, hfbc] at hceq; exact (hc12.symm hceq).elim
      · rfl
    · by_cases hxc : x = c
      · subst hxc
        have hy : y = a ∨ y = b ∨ y = w := hc_all y hxy
        have hz : z = a ∨ z = b ∨ z = w := hc_all z hxz
        rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
        · rfl
        · rw [hfca, hfcb] at hceq; exact (hc12.symm hceq).elim
        · rw [hfca, hfcw] at hceq; exact (hc23 hceq).elim
        · rw [hfcb, hfca] at hceq; exact (hc12 hceq).elim
        · rfl
        · rw [hfcb, hfcw] at hceq; exact (hc13 hceq).elim
        · rw [hfcw, hfca] at hceq; exact (hc23.symm hceq).elim
        · rw [hfcw, hfcb] at hceq; exact (hc13.symm hceq).elim
        · rfl
      · -- x ∉ {a, b, c}
        have hxR : x ≠ a ∧ x ≠ b ∧ x ≠ c := ⟨hxa, hxb, hxc⟩
        have hfxy : f x y = c' s(mapV x, mapV y) := by simp [f, hxa, hxb, hxc]
        have hfxz : f x z = c' s(mapV x, mapV z) := by simp [f, hxa, hxb, hxc]
        rw [hfxy, hfxz] at hceq
        have hadj' : ∀ t : V, G.Adj x t → G'.Adj (mapV x) (mapV t) := by
          intro t hxt
          have hmx : mapV x = some ⟨x, hxR⟩ := by simp [mapV, hxR]
          rw [hmx]
          by_cases htR : t ≠ a ∧ t ≠ b ∧ t ≠ c
          · have hmt : mapV t = some ⟨t, htR⟩ := by simp [mapV, htR]
            rw [hmt]
            exact hxt
          · have hmt : mapV t = none := by simp [mapV, htR]
            rw [hmt]
            dsimp [G']
            have htT : t = a ∨ t = b ∨ t = c := by
              by_cases h1 : t = a
              · exact Or.inl h1
              · by_cases h2 : t = b
                · exact Or.inr (Or.inl h2)
                · by_cases h3 : t = c
                  · exact Or.inr (Or.inr h3)
                  · exact (htR ⟨h1, h2, h3⟩).elim
            rcases htT with rfl | rfl | rfl
            · rcases ha_all x hxt.symm with h | h | h
              · exact (hxb h).elim
              · exact (hxc h).elim
              · exact Or.inl (Subtype.ext h)
            · rcases hb_all x hxt.symm with h | h | h
              · exact (hxa h).elim
              · exact (hxc h).elim
              · exact Or.inr (Or.inl (Subtype.ext h))
            · rcases hc_all x hxt.symm with h | h | h
              · exact (hxa h).elim
              · exact (hxb h).elim
              · exact Or.inr (Or.inr (Subtype.ext h))
        have hmyz : mapV y = mapV z := hc' (mapV x) (mapV y) (mapV z) (hadj' y hxy) (hadj' z hxz) hceq
        by_cases hyR : y ≠ a ∧ y ≠ b ∧ y ≠ c
        · by_cases hzR : z ≠ a ∧ z ≠ b ∧ z ≠ c
          · simp [mapV, hyR, hzR] at hmyz
            exact congrArg Subtype.val hmyz
          · simp [mapV, hyR, hzR] at hmyz
        · by_cases hzR : z ≠ a ∧ z ≠ b ∧ z ≠ c
          · simp [mapV, hyR, hzR] at hmyz
          · -- Both y and z are in {a, b, c} and adjacent to x ∈ R
            have hyT : y = a ∨ y = b ∨ y = c := by
              by_cases h1 : y = a
              · exact Or.inl h1
              · by_cases h2 : y = b
                · exact Or.inr (Or.inl h2)
                · by_cases h3 : y = c
                  · exact Or.inr (Or.inr h3)
                  · exact (hyR ⟨h1, h2, h3⟩).elim
            have hzT : z = a ∨ z = b ∨ z = c := by
              by_cases h1 : z = a
              · exact Or.inl h1
              · by_cases h2 : z = b
                · exact Or.inr (Or.inl h2)
                · by_cases h3 : z = c
                  · exact Or.inr (Or.inr h3)
                  · exact (hzR ⟨h1, h2, h3⟩).elim
            have hxu : G.Adj x a → x = u := fun h => by
              rcases ha_all x h.symm with h1 | h1 | h1
              · exact (hxb h1).elim
              · exact (hxc h1).elim
              · exact h1
            have hxv : G.Adj x b → x = v := fun h => by
              rcases hb_all x h.symm with h1 | h1 | h1
              · exact (hxa h1).elim
              · exact (hxc h1).elim
              · exact h1
            have hxw : G.Adj x c → x = w := fun h => by
              rcases hc_all x h.symm with h1 | h1 | h1
              · exact (hxa h1).elim
              · exact (hxb h1).elim
              · exact h1
            rcases hyT with rfl | rfl | rfl <;> rcases hzT with rfl | rfl | rfl
            · rfl
            · exact (huv ((hxu hxy).symm.trans (hxv hxz))).elim
            · exact (huw ((hxu hxy).symm.trans (hxw hxz))).elim
            · exact (huv ((hxu hxz).symm.trans (hxv hxy))).elim
            · rfl
            · exact (hvw ((hxv hxy).symm.trans (hxw hxz))).elim
            · exact (huw ((hxu hxz).symm.trans (hxw hxy))).elim
            · exact (hvw ((hxv hxz).symm.trans (hxw hxy))).elim
            · rfl

/-  Order 8: Full classification -/

private lemma hasEdgeColor3_of_triangle_two_outside {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcub : IsCubic G) (hcard : Fintype.card V = 8)
    {a b c u w : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hau : G.Adj a u) (hbu : G.Adj b u) (hcw : G.Adj c w)
    (ha_all : ∀ z, G.Adj a z → z = b ∨ z = c ∨ z = u)
    (hb_all : ∀ z, G.Adj b z → z = a ∨ z = c ∨ z = u)
    (hc_all : ∀ z, G.Adj c z → z = a ∨ z = b ∨ z = w)
    (huT : u ≠ a ∧ u ≠ b ∧ u ≠ c)
    (hwT : w ≠ a ∧ w ≠ b ∧ w ≠ c)
    (huw : u ≠ w) :
    HasEdgeColor3 G := by
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hne_bc : b ≠ c := G.ne_of_adj hbc
  have hne_ca : c ≠ a := G.ne_of_adj hca
  obtain ⟨x, hux, hxa, hxb, hu_all⟩ := unique_third_neighbor G hcub hau.symm hbu.symm hne_ab
  have hxu : x ≠ u := (G.ne_of_adj hux).symm
  have hxc : x ≠ c := fun h => by
    subst h
    rcases hc_all u hux.symm with h1 | h1 | h1
    · exact huT.1 h1
    · exact huT.2.1 h1
    · exact huw h1
  -- Show x ≠ w
  have hxw : x ≠ w := by
    intro hxeq
    subst x
    let Q : Finset V := {a, b, c, u, w}
    have hQcard : Q.card = 5 := by
      simp [Q, hne_ab, hne_bc, hne_ca.symm, huT.1.symm, huT.2.1.symm, huT.2.2.symm,
            hwT.1.symm, hwT.2.1.symm, hwT.2.2.symm, huw]
    let S : Finset V := Finset.univ \ Q
    have hScard : S.card = 3 := by
      have := Finset.card_sdiff_of_subset (Finset.subset_univ Q)
      rw [Finset.card_univ, hcard, hQcard] at this
      omega
    -- Every s ∈ S has no neighbor in {a, b, c, u}, so must connect to w
    have hall_w : ∀ s ∈ S, G.Adj w s := by
      intro s hs
      have hsQ : s ∉ Q := (Finset.mem_sdiff.1 hs).2
      have hs_ne : s ≠ a ∧ s ≠ b ∧ s ≠ c ∧ s ≠ u ∧ s ≠ w := by simpa [Q, not_or] using hsQ
      have hnsub : G.neighborFinset s ⊆ insert w (S.erase s) := by
        intro t ht
        have hst : G.Adj s t := (SimpleGraph.mem_neighborFinset G s t).1 ht
        by_cases htQ : t ∈ Q
        · simp only [Q, Finset.mem_insert, Finset.mem_singleton] at htQ
          rcases htQ with rfl | rfl | rfl | rfl | rfl
          · rcases ha_all s hst.symm with h | h | h <;>
              [exact (hs_ne.2.1 h).elim; exact (hs_ne.2.2.1 h).elim; exact (hs_ne.2.2.2.1 h).elim]
          · rcases hb_all s hst.symm with h | h | h <;>
              [exact (hs_ne.1 h).elim; exact (hs_ne.2.2.1 h).elim; exact (hs_ne.2.2.2.1 h).elim]
          · rcases hc_all s hst.symm with h | h | h <;>
              [exact (hs_ne.1 h).elim; exact (hs_ne.2.1 h).elim; exact (hs_ne.2.2.2.2 h).elim]
          · rcases hu_all s hst.symm with h | h | h <;>
              [exact (hs_ne.1 h).elim; exact (hs_ne.2.1 h).elim; exact (hs_ne.2.2.2.2 h).elim]
          · simp
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨(G.ne_of_adj hst).symm,
            Finset.mem_sdiff.2 ⟨Finset.mem_univ t, htQ⟩⟩)
      have hwS : w ∉ S.erase s := fun h =>
        (Finset.mem_sdiff.1 (Finset.mem_erase.1 h).2).2 (by simp [Q])
      have hcard3 : (insert w (S.erase s)).card = 3 := by
        rw [Finset.card_insert_of_notMem hwS, Finset.card_erase_of_mem hs, hScard]
      exact (neighborFinset_eq_of_subset_card_three G hcub hnsub hcard3 w (by simp)).symm
    have hsubw : insert c S ⊆ G.neighborFinset w := by
      intro t ht
      rw [SimpleGraph.mem_neighborFinset]
      rcases Finset.mem_insert.1 ht with rfl | htS
      · exact hcw.symm
      · exact hall_w t htS
    have hcS : c ∉ S := fun h => (Finset.mem_sdiff.1 h).2 (by simp [Q])
    have hle := Finset.card_le_card hsubw
    rw [Finset.card_insert_of_notMem hcS, hScard, card_neighborFinset_eq_three G hcub w] at hle
    omega
  -- Remaining two vertices {y, z} = univ \ {a, b, c, u, w, x}
  let Q : Finset V := {a, b, c, u, w, x}
  have hQcard : Q.card = 6 := by
    simp [Q, hne_ab, hne_bc, hne_ca.symm, huT.1.symm, huT.2.1.symm, huT.2.2.symm,
          hwT.1.symm, hwT.2.1.symm, hwT.2.2.symm, huw, hxa.symm, hxb.symm, hxc.symm, hxu.symm, hxw.symm]
  let YZ : Finset V := Finset.univ \ Q
  have hYZcard : YZ.card = 2 := by
    have := Finset.card_sdiff_of_subset (Finset.subset_univ Q)
    rw [Finset.card_univ, hcard, hQcard] at this
    omega
  obtain ⟨y, z, hyz, hYZeq⟩ := Finset.card_eq_two.1 hYZcard
  have hyQ : y ∉ Q := (Finset.mem_sdiff.1 (by rw [hYZeq]; simp : y ∈ YZ)).2
  have hzQ : z ∉ Q := (Finset.mem_sdiff.1 (by rw [hYZeq]; simp : z ∈ YZ)).2
  have hy_ne : y ≠ a ∧ y ≠ b ∧ y ≠ c ∧ y ≠ u ∧ y ≠ w ∧ y ≠ x := by simpa [Q, not_or] using hyQ
  have hz_ne : z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ u ∧ z ≠ w ∧ z ≠ x := by simpa [Q, not_or] using hzQ
  -- Neither y nor z is adjacent to {a, b, c, u}
  have hy_sub : G.neighborFinset y ⊆ {w, x, z} := by
    intro t ht
    have hyt : G.Adj y t := (SimpleGraph.mem_neighborFinset G y t).1 ht
    by_cases htQ : t ∈ Q
    · simp only [Q, Finset.mem_insert, Finset.mem_singleton] at htQ
      rcases htQ with rfl | rfl | rfl | rfl | rfl | rfl
      · rcases ha_all y hyt.symm with h | h | h <;>
          [exact (hy_ne.2.1 h).elim; exact (hy_ne.2.2.1 h).elim; exact (hy_ne.2.2.2.1 h).elim]
      · rcases hb_all y hyt.symm with h | h | h <;>
          [exact (hy_ne.1 h).elim; exact (hy_ne.2.2.1 h).elim; exact (hy_ne.2.2.2.1 h).elim]
      · rcases hc_all y hyt.symm with h | h | h <;>
          [exact (hy_ne.1 h).elim; exact (hy_ne.2.1 h).elim; exact (hy_ne.2.2.2.2.1 h).elim]
      · rcases hu_all y hyt.symm with h | h | h <;>
          [exact (hy_ne.1 h).elim; exact (hy_ne.2.1 h).elim; exact (hy_ne.2.2.2.2.2 h).elim]
      · simp
      · simp
    · have htYZ : t ∈ YZ := Finset.mem_sdiff.2 ⟨Finset.mem_univ t, htQ⟩
      rw [hYZeq] at htYZ
      simp only [Finset.mem_insert, Finset.mem_singleton] at htYZ ⊢
      rcases htYZ with rfl | rfl
      · exact (G.ne_of_adj hyt rfl).elim
      · exact Or.inr (Or.inr rfl)
  have hz_sub : G.neighborFinset z ⊆ {w, x, y} := by
    intro t ht
    have hzt : G.Adj z t := (SimpleGraph.mem_neighborFinset G z t).1 ht
    by_cases htQ : t ∈ Q
    · simp only [Q, Finset.mem_insert, Finset.mem_singleton] at htQ
      rcases htQ with rfl | rfl | rfl | rfl | rfl | rfl
      · rcases ha_all z hzt.symm with h | h | h <;>
          [exact (hz_ne.2.1 h).elim; exact (hz_ne.2.2.1 h).elim; exact (hz_ne.2.2.2.1 h).elim]
      · rcases hb_all z hzt.symm with h | h | h <;>
          [exact (hz_ne.1 h).elim; exact (hz_ne.2.2.1 h).elim; exact (hz_ne.2.2.2.1 h).elim]
      · rcases hc_all z hzt.symm with h | h | h <;>
          [exact (hz_ne.1 h).elim; exact (hz_ne.2.1 h).elim; exact (hz_ne.2.2.2.2.1 h).elim]
      · rcases hu_all z hzt.symm with h | h | h <;>
          [exact (hz_ne.1 h).elim; exact (hz_ne.2.1 h).elim; exact (hz_ne.2.2.2.2.2 h).elim]
      · simp
      · simp
    · have htYZ : t ∈ YZ := Finset.mem_sdiff.2 ⟨Finset.mem_univ t, htQ⟩
      rw [hYZeq] at htYZ
      simp only [Finset.mem_insert, Finset.mem_singleton] at htYZ ⊢
      rcases htYZ with rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact (G.ne_of_adj hzt rfl).elim
  have hcard_wxz : ({w, x, z} : Finset V).card = 3 := by simp [hxw.symm, hz_ne.2.2.2.2.1.symm, hz_ne.2.2.2.2.2.symm]
  have hcard_wxy : ({w, x, y} : Finset V).card = 3 := by simp [hxw.symm, hy_ne.2.2.2.2.1.symm, hy_ne.2.2.2.2.2.symm]
  have hyw : G.Adj y w := neighborFinset_eq_of_subset_card_three G hcub hy_sub hcard_wxz w (by simp)
  have hyx : G.Adj y x := neighborFinset_eq_of_subset_card_three G hcub hy_sub hcard_wxz x (by simp)
  have hyz_adj : G.Adj y z := neighborFinset_eq_of_subset_card_three G hcub hy_sub hcard_wxz z (by simp)
  have hzw : G.Adj z w := neighborFinset_eq_of_subset_card_three G hcub hz_sub hcard_wxy w (by simp)
  have hzx : G.Adj z x := neighborFinset_eq_of_subset_card_three G hcub hz_sub hcard_wxy x (by simp)
  let fn : Fin 8 → V := ![a, b, c, u, w, x, y, z]
  refine hasEdgeColor3_of_finModel G hcub hcard diamondTriAdj diamondTriCol diamondTri_deg diamondTri_col_sym diamondTri_col_prop fn ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [fn] at hij ⊢ <;>
      first | exact hne_ab hij | exact hne_ab hij.symm | exact hne_bc hij | exact hne_bc hij.symm
            | exact hne_ca hij | exact hne_ca hij.symm
            | exact huT.1 hij | exact huT.1 hij.symm | exact huT.2.1 hij | exact huT.2.1 hij.symm
            | exact huT.2.2 hij | exact huT.2.2 hij.symm
            | exact hwT.1 hij | exact hwT.1 hij.symm | exact hwT.2.1 hij | exact hwT.2.1 hij.symm
            | exact hwT.2.2 hij | exact hwT.2.2 hij.symm | exact huw hij | exact huw hij.symm
            | exact hxa hij | exact hxa hij.symm | exact hxb hij | exact hxb hij.symm
            | exact hxc hij | exact hxc hij.symm | exact hxu hij | exact hxu hij.symm
            | exact hxw hij | exact hxw hij.symm
            | exact hy_ne.1 hij | exact hy_ne.1 hij.symm | exact hy_ne.2.1 hij | exact hy_ne.2.1 hij.symm
            | exact hy_ne.2.2.1 hij | exact hy_ne.2.2.1 hij.symm
            | exact hy_ne.2.2.2.1 hij | exact hy_ne.2.2.2.1 hij.symm
            | exact hy_ne.2.2.2.2.1 hij | exact hy_ne.2.2.2.2.1 hij.symm
            | exact hy_ne.2.2.2.2.2 hij | exact hy_ne.2.2.2.2.2 hij.symm
            | exact hz_ne.1 hij | exact hz_ne.1 hij.symm | exact hz_ne.2.1 hij | exact hz_ne.2.1 hij.symm
            | exact hz_ne.2.2.1 hij | exact hz_ne.2.2.1 hij.symm
            | exact hz_ne.2.2.2.1 hij | exact hz_ne.2.2.2.1 hij.symm
            | exact hz_ne.2.2.2.2.1 hij | exact hz_ne.2.2.2.2.1 hij.symm
            | exact hz_ne.2.2.2.2.2 hij | exact hz_ne.2.2.2.2.2 hij.symm
            | exact hyz hij | exact hyz hij.symm
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact (Bool.false_ne_true hij).elim
      | (simp [fn];
         first | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hca | exact hca.symm
               | exact hau | exact hau.symm | exact hbu | exact hbu.symm
               | exact hux | exact hux.symm | exact hcw | exact hcw.symm
               | exact hyx | exact hyx.symm | exact hzx | exact hzx.symm
               | exact hyz_adj | exact hyz_adj.symm | exact hyw | exact hyw.symm | exact hzw | exact hzw.symm)

private lemma hasEdgeColor3_of_card_eight_triangle {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (hcub : IsCubic G) (hcard : Fintype.card V = 8)
  (htri : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) :
  HasEdgeColor3 G := by
  -- Case 1: G has a triangle {a, b, c}
  obtain ⟨a, b, c, hab, hbc, hca⟩ := htri
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hne_bc : b ≠ c := G.ne_of_adj hbc
  have hne_ca : c ≠ a := G.ne_of_adj hca
  obtain ⟨u, hau, hub, huc, ha_all⟩ := unique_third_neighbor G hcub hab hca.symm hne_bc
  obtain ⟨v, hbv, hva, hvc, hb_all⟩ := unique_third_neighbor G hcub hab.symm hbc hne_ca.symm
  obtain ⟨w, hcw, hwa, hwb, hc_all⟩ := unique_third_neighbor G hcub hca hbc.symm hne_ab
  have huT : u ≠ a ∧ u ≠ b ∧ u ≠ c := ⟨(G.ne_of_adj hau).symm, hub, huc⟩
  have hvT : v ≠ a ∧ v ≠ b ∧ v ≠ c := ⟨hva, (G.ne_of_adj hbv).symm, hvc⟩
  have hwT : w ≠ a ∧ w ≠ b ∧ w ≠ c := ⟨hwa, hwb, (G.ne_of_adj hcw).symm⟩
  by_cases huv : u = v
  · subst huv
    by_cases huw : u = w
    · -- Subcase 1b: u = v = w → K_4 ⊔ K_4
      subst huw
      let K : Finset V := {a, b, c, u}
      have hKcard : K.card = 4 := by
        simp [K, hne_ab, hne_bc, hne_ca.symm, huT.1.symm, huT.2.1.symm, huT.2.2.symm]
      let L : Finset V := Finset.univ \ K
      have hLcard : L.card = 4 := by
        have := Finset.card_sdiff_of_subset (Finset.subset_univ K)
        rw [Finset.card_univ, hcard, hKcard] at this
        omega
      have hu_all : ∀ z, G.Adj u z → z = a ∨ z = b ∨ z = c := by
        have hsub : {a, b, c} ⊆ G.neighborFinset u := by
          intro t ht; rw [SimpleGraph.mem_neighborFinset]
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> [exact hau.symm; exact hbv.symm; exact hcw.symm]
        have heq : {a, b, c} = G.neighborFinset u :=
          Finset.eq_of_subset_of_card_le hsub (by
            rw [card_neighborFinset_eq_three G hcub u]
            simp [hne_ab, hne_bc, hne_ca.symm])
        intro z hz
        have : z ∈ ({a, b, c} : Finset V) := by rw [heq, SimpleGraph.mem_neighborFinset]; exact hz
        simpa using this
      have hL_clique : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → G.Adj x y := by
        intro x hx y hy hxy
        have hsub : G.neighborFinset x ⊆ L.erase x := by
          intro t ht
          have hxt : G.Adj x t := (SimpleGraph.mem_neighborFinset G x t).1 ht
          refine Finset.mem_erase.2 ⟨(G.ne_of_adj hxt).symm, Finset.mem_sdiff.2 ⟨Finset.mem_univ t, ?_⟩⟩
          intro htK
          have hxK : x ∉ K := (Finset.mem_sdiff.1 hx).2
          have hx_ne : x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ u := by simpa [K, not_or] using hxK
          simp only [K, Finset.mem_insert, Finset.mem_singleton] at htK
          rcases htK with rfl | rfl | rfl | rfl
          · rcases ha_all x hxt.symm with h | h | h <;>
              [exact hx_ne.2.1 h; exact hx_ne.2.2.1 h; exact hx_ne.2.2.2 h]
          · rcases hb_all x hxt.symm with h | h | h <;>
              [exact hx_ne.1 h; exact hx_ne.2.2.1 h; exact hx_ne.2.2.2 h]
          · rcases hc_all x hxt.symm with h | h | h <;>
              [exact hx_ne.1 h; exact hx_ne.2.1 h; exact hx_ne.2.2.2 h]
          · rcases hu_all x hxt.symm with h | h | h <;>
              [exact hx_ne.1 h; exact hx_ne.2.1 h; exact hx_ne.2.2.1 h]
        have hcer : (L.erase x).card = 3 := by rw [Finset.card_erase_of_mem hx, hLcard]
        exact neighborFinset_eq_of_subset_card_three G hcub hsub hcer y (Finset.mem_erase.2 ⟨hxy.symm, hy⟩)
      let eL : Fin 4 ≃ {x : V // x ∈ L} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hLcard])).symm
      let fn : Fin 8 → V := fun i =>
        if h : i.val < 4 then
          match i.val with
          | 0 => a | 1 => b | 2 => c | _ => u
        else (eL ⟨i.val - 4, by omega⟩).1
      have hfnL : ∀ k : Fin 4, fn ⟨k.val + 4, by omega⟩ = (eL k).1 := by
        intro k; simp [fn]
      refine hasEdgeColor3_of_finModel G hcub hcard k4k4Adj k4k4Col k4k4_deg k4k4_col_sym k4k4_col_prop fn ?_ ?_
      · intro i j hij
        by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
        · fin_cases i <;> fin_cases j <;> simp [fn] at hi hj hij ⊢ <;>
            first | exact hne_ab hij | exact hne_ab hij.symm | exact hne_bc hij | exact hne_bc hij.symm
                  | exact hne_ca hij | exact hne_ca hij.symm
                  | exact huT.1 hij | exact huT.1 hij.symm | exact huT.2.1 hij | exact huT.2.1 hij.symm
                  | exact huT.2.2 hij | exact huT.2.2 hij.symm
        · exfalso
          have hmL : fn j ∈ L := by simp [fn, hj]
          have hmK : fn i ∈ K := by
            fin_cases i <;> simp [fn, K] at hi ⊢
          exact (Finset.mem_sdiff.1 hmL).2 (hij ▸ hmK)
        · exfalso
          have hmL : fn i ∈ L := by simp [fn, hi]
          have hmK : fn j ∈ K := by
            fin_cases j <;> simp [fn, K] at hj ⊢
          exact (Finset.mem_sdiff.1 hmL).2 (hij.symm ▸ hmK)
        · simp [fn, hi, hj] at hij
          apply Fin.ext
          omega
      · intro i j hij
        have hij' : i ≠ j ∧ ((i.val < 4 ∧ j.val < 4) ∨ (4 ≤ i.val ∧ 4 ≤ j.val)) := by
          simpa [k4k4Adj] using hij
        rcases hij'.2 with ⟨hi, hj⟩ | ⟨hi, hj⟩
        · fin_cases i <;> fin_cases j <;> simp [fn] at hi hj hij' ⊢ <;>
            first | exact hab | exact hab.symm | exact hbc | exact hbc.symm
                  | exact hca | exact hca.symm | exact hau | exact hau.symm
                  | exact hbv | exact hbv.symm | exact hcw | exact hcw.symm
        · have hi' : ¬ i.val < 4 := by omega
          have hj' : ¬ j.val < 4 := by omega
          simp only [fn, hi', hj', ↓reduceDIte]
          apply hL_clique _ (eL _).2 _ (eL _).2
          intro heq
          have hidx := congrArg Fin.val (eL.injective (Subtype.ext heq))
          dsimp at hidx
          exact hij'.1 (Fin.ext (by omega))
    · -- Subcase 1c: u = v ≠ w
      exact hasEdgeColor3_of_triangle_two_outside G hcub hcard hab hbc hca hau hbv hcw
          ha_all hb_all hc_all huT hwT huw
  · by_cases huw : u = w
    · -- Subcase 1c (symmetric): u = w ≠ v → swap b and c
      subst huw
      exact hasEdgeColor3_of_triangle_two_outside G hcub hcard hca.symm hbc.symm hab.symm hau hcw hbv
        (fun z hz => by rcases ha_all z hz with h | h | h <;> tauto)
        (fun z hz => by rcases hc_all z hz with h | h | h <;> tauto)
        (fun z hz => by rcases hb_all z hz with h | h | h <;> tauto)
        ⟨huT.1, huT.2.2, huT.2.1⟩ ⟨hvT.1, hvT.2.2, hvT.2.1⟩ huv
    · by_cases hvw : v = w
      · -- Subcase 1c (symmetric): v = w ≠ u → cycle (b, c, a)
        subst hvw
        exact hasEdgeColor3_of_triangle_two_outside G hcub hcard hbc hca hab hbv hcw hau
          (fun z hz => by rcases hb_all z hz with h | h | h <;> tauto)
          (fun z hz => by rcases hc_all z hz with h | h | h <;> tauto)
          (fun z hz => by rcases ha_all z hz with h | h | h <;> tauto)
          ⟨hvT.2.1, hvT.2.2, hvT.1⟩ ⟨huT.2.1, huT.2.2, huT.1⟩ (Ne.symm huv)
      · -- Subcase 1a: u, v, w pairwise distinct → triangle contraction
        exact hasEdgeColor3_of_triangle_distinct_outside G hcub hcard hab hbc hca hau hbv hcw
          ha_all hb_all hc_all huT hvT hwT huv huw hvw

private lemma hasEdgeColor3_of_card_eight_tf_star {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcub : IsCubic G) (hcard : Fintype.card V = 8)
    (v0 : V) (A S B : Finset V)
    (hv0a : ∀ a ∈ A, G.Adj v0 a) (hv0S : v0 ∈ S) (hAS : ∀ a ∈ A, a ∈ S)
    (hne_SB : ∀ x ∈ S, ∀ y ∈ B, x ≠ y)
    (hAcard : A.card = 3) (hBcard : B.card = 4)
    (hdegAB : ∀ a ∈ A, (G.neighborFinset a ∩ B).card = 2)
    (hdegB_split : ∀ b ∈ B, (G.neighborFinset b ∩ A).card + (G.neighborFinset b ∩ B).card = 3)
    (hsumBB : ∑ b ∈ B, (G.neighborFinset b ∩ B).card = 6)
    (hdegBB_pos : ∀ b ∈ B, 1 ≤ (G.neighborFinset b ∩ B).card)
    (hstar : ∃ b1 ∈ B, (G.neighborFinset b1 ∩ B).card = 3) :
    HasEdgeColor3 G := by
  -- Subcase 2a: Cube Q_3
  obtain ⟨b1, hb1B, hb1deg⟩ := hstar
  obtain ⟨b2, b3, b4, hb23, hb24, hb34, hB3⟩ :=
    Finset.card_eq_three.1 (show (B.erase b1).card = 3 by rw [Finset.card_erase_of_mem hb1B, hBcard])
  have hb2_er : b2 ∈ B.erase b1 := by rw [hB3]; simp
  have hb3_er : b3 ∈ B.erase b1 := by rw [hB3]; simp
  have hb4_er : b4 ∈ B.erase b1 := by rw [hB3]; simp
  have hb1_ne : b2 ≠ b1 ∧ b3 ≠ b1 ∧ b4 ≠ b1 :=
    ⟨(Finset.mem_erase.1 hb2_er).1, (Finset.mem_erase.1 hb3_er).1, (Finset.mem_erase.1 hb4_er).1⟩
  have hb1_sub : G.neighborFinset b1 ∩ B ⊆ B.erase b1 := by
    intro t ht
    exact Finset.mem_erase.2 ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G b1 t).1 (Finset.mem_inter.1 ht).1)).symm,
      (Finset.mem_inter.1 ht).2⟩
  have hb1_eq : G.neighborFinset b1 ∩ B = B.erase b1 :=
    Finset.eq_of_subset_of_card_le hb1_sub (by rw [hb1deg, Finset.card_erase_of_mem hb1B, hBcard])
  have hb1b2 : G.Adj b1 b2 := (SimpleGraph.mem_neighborFinset G b1 b2).1 (Finset.mem_inter.1 (hb1_eq ▸ hb2_er)).1
  have hb1b3 : G.Adj b1 b3 := (SimpleGraph.mem_neighborFinset G b1 b3).1 (Finset.mem_inter.1 (hb1_eq ▸ hb3_er)).1
  have hb1b4 : G.Adj b1 b4 := (SimpleGraph.mem_neighborFinset G b1 b4).1 (Finset.mem_inter.1 (hb1_eq ▸ hb4_er)).1
  have hb1A_zero : (G.neighborFinset b1 ∩ A).card = 0 := by
    have := hdegB_split b1 hb1B; omega
  have hnb1A : ∀ a ∈ A, ¬ G.Adj b1 a := fun a ha h => by
    have : a ∈ G.neighborFinset b1 ∩ A := Finset.mem_inter.2 ⟨(SimpleGraph.mem_neighborFinset G b1 a).2 h, ha⟩
    rw [Finset.card_eq_zero.1 hb1A_zero] at this
    exact Finset.notMem_empty a this
  have hdegBB_one : ∀ x ∈ B.erase b1, (G.neighborFinset x ∩ B).card = 1 := by
    have hsum3 : ∑ x ∈ B.erase b1, (G.neighborFinset x ∩ B).card = 3 := by
      have := Finset.add_sum_erase B (fun x => (G.neighborFinset x ∩ B).card) hb1B
      omega
    intro x hx
    have hge := hdegBB_pos x (Finset.mem_erase.1 hx).2
    have hrest : 2 ≤ ∑ y ∈ (B.erase b1).erase x, (G.neighborFinset y ∩ B).card := by
      calc 2 = ∑ _y ∈ (B.erase b1).erase x, 1 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem hx, Finset.card_erase_of_mem hb1B, hBcard]; rfl
        _ ≤ ∑ y ∈ (B.erase b1).erase x, (G.neighborFinset y ∩ B).card :=
            Finset.sum_le_sum (fun y hy => hdegBB_pos y (Finset.mem_erase.1 (Finset.mem_erase.1 hy).2).2)
    have hsp := Finset.add_sum_erase (B.erase b1) (fun y => (G.neighborFinset y ∩ B).card) hx
    omega
  have hdegBA_two : ∀ x ∈ B.erase b1, (G.neighborFinset x ∩ A).card = 2 := by
    intro x hx
    have h1 := hdegB_split x (Finset.mem_erase.1 hx).2
    have h2 := hdegBB_one x hx
    omega
  have huniq_missA : ∀ x ∈ B.erase b1, ∃! a ∈ A, ¬ G.Adj x a := by
    intro x hx
    have hsub : G.neighborFinset x ∩ A ⊆ A := Finset.inter_subset_right
    have hdiff : (A \ (G.neighborFinset x ∩ A)).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, hAcard, hdegBA_two x hx]
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hdiff
    have hamem : a ∈ A \ (G.neighborFinset x ∩ A) := by rw [ha]; simp
    refine ⟨a, ⟨(Finset.mem_sdiff.1 hamem).1, fun hadj => (Finset.mem_sdiff.1 hamem).2
      (Finset.mem_inter.2 ⟨(SimpleGraph.mem_neighborFinset G x a).2 hadj, (Finset.mem_sdiff.1 hamem).1⟩)⟩, ?_⟩
    rintro a' ⟨ha'A, hna'⟩
    have ha'mem : a' ∈ A \ (G.neighborFinset x ∩ A) :=
      Finset.mem_sdiff.2 ⟨ha'A, fun h => hna' ((SimpleGraph.mem_neighborFinset G x a').1 (Finset.mem_inter.1 h).1)⟩
    rw [ha, Finset.mem_singleton] at ha'mem
    exact ha'mem
  have huniq_missB : ∀ a ∈ A, ∀ x ∈ B.erase b1, ∀ y ∈ B.erase b1, ¬ G.Adj x a → ¬ G.Adj y a → x = y := by
    intro a ha x hx y hy hnx hny
    have hsub : G.neighborFinset a ∩ B ⊆ B.erase b1 := by
      intro t ht
      have hat : G.Adj a t := (SimpleGraph.mem_neighborFinset G a t).1 (Finset.mem_inter.1 ht).1
      exact Finset.mem_erase.2 ⟨fun h => hnb1A a ha (h ▸ hat.symm), (Finset.mem_inter.1 ht).2⟩
    have hdiff : ((B.erase b1) \ (G.neighborFinset a ∩ B)).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem hb1B, hBcard, hdegAB a ha]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.1 hdiff
    have hxmem : x ∈ (B.erase b1) \ (G.neighborFinset a ∩ B) :=
      Finset.mem_sdiff.2 ⟨hx, fun h => hnx ((SimpleGraph.mem_neighborFinset G a x).1 (Finset.mem_inter.1 h).1).symm⟩
    have hymem : y ∈ (B.erase b1) \ (G.neighborFinset a ∩ B) :=
      Finset.mem_sdiff.2 ⟨hy, fun h => hny ((SimpleGraph.mem_neighborFinset G a y).1 (Finset.mem_inter.1 h).1).symm⟩
    rw [hz, Finset.mem_singleton] at hxmem hymem
    exact hxmem.trans hymem.symm
  obtain ⟨m3, ⟨hm3A, hnb2m3⟩, hm3_u⟩ := huniq_missA b2 hb2_er
  obtain ⟨m1, ⟨hm1A, hnb3m1⟩, hm1_u⟩ := huniq_missA b3 hb3_er
  obtain ⟨m2, ⟨hm2A, hnb4m2⟩, hm2_u⟩ := huniq_missA b4 hb4_er
  have hm12 : m1 ≠ m2 := fun h => hb34 (huniq_missB m1 hm1A b3 hb3_er b4 hb4_er hnb3m1 (h ▸ hnb4m2))
  have hm13 : m1 ≠ m3 := fun h => hb23 (huniq_missB m1 hm1A b2 hb2_er b3 hb3_er (h ▸ hnb2m3) hnb3m1)
  have hm23 : m2 ≠ m3 := fun h => hb24 (huniq_missB m2 hm2A b2 hb2_er b4 hb4_er (h ▸ hnb2m3) hnb4m2)
  have hadj_of_ne_miss : ∀ x ∈ B.erase b1, ∀ m ∈ A, ∀ a ∈ A,
      (¬ G.Adj x m) → (∀ a' ∈ A, ¬ G.Adj x a' → a' = m) → a ≠ m → G.Adj x a := by
    intro x _ m _ a ha _ hu hne
    by_contra hna
    exact hne (hu a ha hna)
  have hm1b2 : G.Adj m1 b2 := (hadj_of_ne_miss b2 hb2_er m3 hm3A m1 hm1A hnb2m3 (fun a' ha' h => hm3_u a' ⟨ha', h⟩) hm13).symm
  have hm2b2 : G.Adj m2 b2 := (hadj_of_ne_miss b2 hb2_er m3 hm3A m2 hm2A hnb2m3 (fun a' ha' h => hm3_u a' ⟨ha', h⟩) hm23).symm
  have hm2b3 : G.Adj m2 b3 := (hadj_of_ne_miss b3 hb3_er m1 hm1A m2 hm2A hnb3m1 (fun a' ha' h => hm1_u a' ⟨ha', h⟩) hm12.symm).symm
  have hm3b3 : G.Adj m3 b3 := (hadj_of_ne_miss b3 hb3_er m1 hm1A m3 hm3A hnb3m1 (fun a' ha' h => hm1_u a' ⟨ha', h⟩) hm13.symm).symm
  have hm3b4 : G.Adj m3 b4 := (hadj_of_ne_miss b4 hb4_er m2 hm2A m3 hm3A hnb4m2 (fun a' ha' h => hm2_u a' ⟨ha', h⟩) hm23.symm).symm
  have hm1b4 : G.Adj m1 b4 := (hadj_of_ne_miss b4 hb4_er m2 hm2A m1 hm1A hnb4m2 (fun a' ha' h => hm2_u a' ⟨ha', h⟩) hm12).symm
  have hv0m1 : G.Adj v0 m1 := hv0a m1 hm1A
  have hv0m2 : G.Adj v0 m2 := hv0a m2 hm2A
  have hv0m3 : G.Adj v0 m3 := hv0a m3 hm3A
  have hne_v0m : v0 ≠ m1 ∧ v0 ≠ m2 ∧ v0 ≠ m3 := ⟨G.ne_of_adj hv0m1, G.ne_of_adj hv0m2, G.ne_of_adj hv0m3⟩
  let fn : Fin 8 → V := ![v0, m1, m2, m3, b1, b2, b3, b4]
  have hm1S : m1 ∈ S := hAS m1 hm1A
  have hm2S : m2 ∈ S := hAS m2 hm2A
  have hm3S : m3 ∈ S := hAS m3 hm3A
  have hb2B : b2 ∈ B := (Finset.mem_erase.1 hb2_er).2
  have hb3B : b3 ∈ B := (Finset.mem_erase.1 hb3_er).2
  have hb4B : b4 ∈ B := (Finset.mem_erase.1 hb4_er).2
  refine hasEdgeColor3_of_finModel G hcub hcard cubeAdj cubeCol cube_deg cube_col_sym cube_col_prop fn ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [fn] at hij ⊢ <;>
      first | exact hne_v0m.1 hij | exact hne_v0m.1 hij.symm
            | exact hne_v0m.2.1 hij | exact hne_v0m.2.1 hij.symm
            | exact hne_v0m.2.2 hij | exact hne_v0m.2.2 hij.symm
            | exact hm12 hij | exact hm12 hij.symm | exact hm13 hij | exact hm13 hij.symm
            | exact hm23 hij | exact hm23 hij.symm
            | exact hb1_ne.1 hij | exact hb1_ne.1 hij.symm
            | exact hb1_ne.2.1 hij | exact hb1_ne.2.1 hij.symm
            | exact hb1_ne.2.2 hij | exact hb1_ne.2.2 hij.symm
            | exact hb23 hij | exact hb23 hij.symm | exact hb24 hij | exact hb24 hij.symm
            | exact hb34 hij | exact hb34 hij.symm
            | exact hne_SB _ hv0S _ hb1B hij | exact (hne_SB _ hv0S _ hb1B).symm hij
            | exact hne_SB _ hv0S _ hb2B hij | exact (hne_SB _ hv0S _ hb2B).symm hij
            | exact hne_SB _ hv0S _ hb3B hij | exact (hne_SB _ hv0S _ hb3B).symm hij
            | exact hne_SB _ hv0S _ hb4B hij | exact (hne_SB _ hv0S _ hb4B).symm hij
            | exact hne_SB _ hm1S _ hb1B hij | exact (hne_SB _ hm1S _ hb1B).symm hij
            | exact hne_SB _ hm1S _ hb2B hij | exact (hne_SB _ hm1S _ hb2B).symm hij
            | exact hne_SB _ hm1S _ hb3B hij | exact (hne_SB _ hm1S _ hb3B).symm hij
            | exact hne_SB _ hm1S _ hb4B hij | exact (hne_SB _ hm1S _ hb4B).symm hij
            | exact hne_SB _ hm2S _ hb1B hij | exact (hne_SB _ hm2S _ hb1B).symm hij
            | exact hne_SB _ hm2S _ hb2B hij | exact (hne_SB _ hm2S _ hb2B).symm hij
            | exact hne_SB _ hm2S _ hb3B hij | exact (hne_SB _ hm2S _ hb3B).symm hij
            | exact hne_SB _ hm2S _ hb4B hij | exact (hne_SB _ hm2S _ hb4B).symm hij
            | exact hne_SB _ hm3S _ hb1B hij | exact (hne_SB _ hm3S _ hb1B).symm hij
            | exact hne_SB _ hm3S _ hb2B hij | exact (hne_SB _ hm3S _ hb2B).symm hij
            | exact hne_SB _ hm3S _ hb3B hij | exact (hne_SB _ hm3S _ hb3B).symm hij
            | exact hne_SB _ hm3S _ hb4B hij | exact (hne_SB _ hm3S _ hb4B).symm hij
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact (Bool.false_ne_true hij).elim
      | (simp [fn];
         first | exact hv0m1 | exact hv0m1.symm | exact hv0m2 | exact hv0m2.symm
               | exact hv0m3 | exact hv0m3.symm | exact hb1b2 | exact hb1b2.symm
               | exact hb1b3 | exact hb1b3.symm | exact hb1b4 | exact hb1b4.symm
               | exact hm1b2 | exact hm1b2.symm | exact hm2b2 | exact hm2b2.symm
               | exact hm2b3 | exact hm2b3.symm | exact hm3b3 | exact hm3b3.symm
               | exact hm3b4 | exact hm3b4.symm | exact hm1b4 | exact hm1b4.symm)

private lemma hasEdgeColor3_of_card_eight_tf_path {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcub : IsCubic G) (hcard : Fintype.card V = 8)
    (htri : ¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (v0 : V) (A S B : Finset V)
    (hv0a : ∀ a ∈ A, G.Adj v0 a) (hv0S : v0 ∈ S) (hAS : ∀ a ∈ A, a ∈ S)
    (hne_SB : ∀ x ∈ S, ∀ y ∈ B, x ≠ y)
    (hAcard : A.card = 3) (hBcard : B.card = 4)
    (hdegB_split : ∀ b ∈ B, (G.neighborFinset b ∩ A).card + (G.neighborFinset b ∩ B).card = 3)
    (hsumBB : ∑ b ∈ B, (G.neighborFinset b ∩ B).card = 6)
    (hdegBB_pos : ∀ b ∈ B, 1 ≤ (G.neighborFinset b ∩ B).card)
    (hstar : ¬ ∃ b1 ∈ B, (G.neighborFinset b1 ∩ B).card = 3) :
    HasEdgeColor3 G := by
  -- Subcase 2b: ∀ b ∈ B, deg_B(b) ∈ {1, 2} with sum 6 → P_4 → Wagner V_8
  push Not at hstar
  have hdegBB_le2 : ∀ b ∈ B, (G.neighborFinset b ∩ B).card ≤ 2 := by
    intro b hb
    have hlt4 : (G.neighborFinset b ∩ B).card ≤ 3 := by
      have := hdegB_split b hb; omega
    have hne3 := hstar b hb
    omega
  let D2 : Finset V := B.filter (fun b => (G.neighborFinset b ∩ B).card = 2)
  let D1 : Finset V := B.filter (fun b => (G.neighborFinset b ∩ B).card = 1)
  have hD_part : D2 ∪ D1 = B := by
    ext b
    simp only [Finset.mem_union, D2, D1, Finset.mem_filter]
    constructor
    · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
    · intro hb
      have h1 := hdegBB_pos b hb
      have h2 := hdegBB_le2 b hb
      rcases (show (G.neighborFinset b ∩ B).card = 2 ∨ (G.neighborFinset b ∩ B).card = 1 by omega) with h | h
      · exact Or.inl ⟨hb, h⟩
      · exact Or.inr ⟨hb, h⟩
  have hD_disj : Disjoint D2 D1 := Finset.disjoint_left.2 (fun b h2 h1 => by
    have e2 := (Finset.mem_filter.1 h2).2
    have e1 := (Finset.mem_filter.1 h1).2
    omega)
  have hD_sum_card : D2.card + D1.card = 4 := by
    rw [← Finset.card_union_of_disjoint hD_disj, hD_part, hBcard]
  have hD_sum_deg : 2 * D2.card + D1.card = 6 := by
    have h1 : ∑ b ∈ B, (G.neighborFinset b ∩ B).card =
        (∑ b ∈ D2, (G.neighborFinset b ∩ B).card) + (∑ b ∈ D1, (G.neighborFinset b ∩ B).card) := by
      rw [← Finset.sum_union hD_disj, hD_part]
    have h2 : ∑ b ∈ D2, (G.neighborFinset b ∩ B).card = 2 * D2.card := by
      rw [Finset.sum_congr rfl (fun b hb => (Finset.mem_filter.1 hb).2), Finset.sum_const, smul_eq_mul, mul_comm]
    have h3 : ∑ b ∈ D1, (G.neighborFinset b ∩ B).card = D1.card := by
      rw [Finset.sum_congr rfl (fun b hb => (Finset.mem_filter.1 hb).2), Finset.sum_const, smul_eq_mul, mul_one]
    omega
  have hD2card : D2.card = 2 := by omega
  have hD1card : D1.card = 2 := by omega
  obtain ⟨b2, b3, hb23, hD2eq⟩ := Finset.card_eq_two.1 hD2card
  obtain ⟨b1, b4, hb14, hD1eq⟩ := Finset.card_eq_two.1 hD1card
  have hb2D2 : b2 ∈ D2 := by rw [hD2eq]; simp
  have hb3D2 : b3 ∈ D2 := by rw [hD2eq]; simp
  have hb1D1 : b1 ∈ D1 := by rw [hD1eq]; simp
  have hb4D1 : b4 ∈ D1 := by rw [hD1eq]; simp
  have hb2B : b2 ∈ B := (Finset.mem_filter.1 hb2D2).1
  have hb3B : b3 ∈ B := (Finset.mem_filter.1 hb3D2).1
  have hb1B : b1 ∈ B := (Finset.mem_filter.1 hb1D1).1
  have hb4B : b4 ∈ B := (Finset.mem_filter.1 hb4D1).1
  have hb2_d : (G.neighborFinset b2 ∩ B).card = 2 := (Finset.mem_filter.1 hb2D2).2
  have hb3_d : (G.neighborFinset b3 ∩ B).card = 2 := (Finset.mem_filter.1 hb3D2).2
  have hb1_d : (G.neighborFinset b1 ∩ B).card = 1 := (Finset.mem_filter.1 hb1D1).2
  have hb4_d : (G.neighborFinset b4 ∩ B).card = 1 := (Finset.mem_filter.1 hb4D1).2
  have hBeq4 : B = {b1, b2, b3, b4} := by
    ext x
    simp only [← hD_part, hD2eq, hD1eq, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hb2b3 : G.Adj b2 b3 := by
    by_contra hna
    have hsub2 : G.neighborFinset b2 ∩ B ⊆ {b1, b4} := by
      intro t ht
      have h2t : G.Adj b2 t := (SimpleGraph.mem_neighborFinset G b2 t).1 (Finset.mem_inter.1 ht).1
      have htB : t ∈ B := (Finset.mem_inter.1 ht).2
      rw [hBeq4] at htB
      simp only [Finset.mem_insert, Finset.mem_singleton] at htB ⊢
      rcases htB with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (G.ne_of_adj h2t rfl).elim
      · exact (hna h2t).elim
      · exact Or.inr rfl
    have hsub3 : G.neighborFinset b3 ∩ B ⊆ {b1, b4} := by
      intro t ht
      have h3t : G.Adj b3 t := (SimpleGraph.mem_neighborFinset G b3 t).1 (Finset.mem_inter.1 ht).1
      have htB : t ∈ B := (Finset.mem_inter.1 ht).2
      rw [hBeq4] at htB
      simp only [Finset.mem_insert, Finset.mem_singleton] at htB ⊢
      rcases htB with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (hna h3t.symm).elim
      · exact (G.ne_of_adj h3t rfl).elim
      · exact Or.inr rfl
    have heq2 : G.neighborFinset b2 ∩ B = {b1, b4} :=
      Finset.eq_of_subset_of_card_le hsub2 (by rw [hb2_d]; simp [hb14])
    have heq3 : G.neighborFinset b3 ∩ B = {b1, b4} :=
      Finset.eq_of_subset_of_card_le hsub3 (by rw [hb3_d]; simp [hb14])
    have h21 : G.Adj b1 b2 := ((SimpleGraph.mem_neighborFinset G b2 b1).1 (Finset.mem_inter.1 (by rw [heq2]; simp)).1).symm
    have h31 : G.Adj b1 b3 := ((SimpleGraph.mem_neighborFinset G b3 b1).1 (Finset.mem_inter.1 (by rw [heq3]; simp)).1).symm
    have hsub1 : ({b2, b3} : Finset V) ⊆ G.neighborFinset b1 ∩ B := by
      intro t ht
      rcases Finset.mem_insert.1 ht with rfl | ht'
      · exact Finset.mem_inter.2 ⟨(SimpleGraph.mem_neighborFinset G b1 t).2 h21, hb2B⟩
      · rw [Finset.mem_singleton.1 ht']
        exact Finset.mem_inter.2 ⟨(SimpleGraph.mem_neighborFinset G b1 b3).2 h31, hb3B⟩
    have hle := Finset.card_le_card hsub1
    rw [hb1_d] at hle; simp [hb23] at hle
  have hnb2_other : ∃ p ∈ ({b1, b4} : Finset V), G.Adj b2 p := by
    have hcard1 : ((G.neighborFinset b2 ∩ B).erase b3).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_inter.2 ⟨(SimpleGraph.mem_neighborFinset G b2 b3).2 hb2b3, hb3B⟩), hb2_d]
    obtain ⟨p, hp⟩ := Finset.card_eq_one.1 hcard1
    have hpm : p ∈ (G.neighborFinset b2 ∩ B).erase b3 := by rw [hp]; simp
    have hp3 : p ≠ b3 := (Finset.mem_erase.1 hpm).1
    have hp2 : G.Adj b2 p := (SimpleGraph.mem_neighborFinset G b2 p).1 (Finset.mem_inter.1 (Finset.mem_erase.1 hpm).2).1
    have hpB : p ∈ B := (Finset.mem_inter.1 (Finset.mem_erase.1 hpm).2).2
    rw [hBeq4] at hpB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpB
    rcases hpB with h | h | h | h
    · exact ⟨p, by simp [h], hp2⟩
    · exact (G.ne_of_adj hp2 h.symm).elim
    · exact (hp3 h).elim
    · exact ⟨p, by simp [h], hp2⟩
  obtain ⟨p1, hp1_mem, hb2p1⟩ := hnb2_other
  let p4 : V := if p1 = b1 then b4 else b1
  have hp1_cases : (p1 = b1 ∧ p4 = b4) ∨ (p1 = b4 ∧ p4 = b1) := by
    rcases Finset.mem_insert.1 hp1_mem with h1 | h4
    · exact Or.inl ⟨h1, by simp [p4, h1]⟩
    · have h4' : p1 = b4 := Finset.mem_singleton.1 h4
      exact Or.inr ⟨h4', by simp [p4, h4', hb14.symm]⟩
  have hp14 : p1 ≠ p4 := by
    rcases hp1_cases with ⟨h1, h4⟩ | ⟨h1, h4⟩ <;> rw [h1, h4]
    · exact hb14
    · exact hb14.symm
  have hp1D1 : p1 ∈ D1 := by
    rcases hp1_cases with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> assumption
  have hp4D1 : p4 ∈ D1 := by
    rcases hp1_cases with ⟨_, h4⟩ | ⟨_, h4⟩ <;> rw [h4] <;> assumption
  have hp1B : p1 ∈ B := (Finset.mem_filter.1 hp1D1).1
  have hp4B : p4 ∈ B := (Finset.mem_filter.1 hp4D1).1
  have hne_p1_2 : p1 ≠ b2 := fun h => Finset.disjoint_left.1 hD_disj (h ▸ hb2D2) hp1D1
  have hne_p1_3 : p1 ≠ b3 := fun h => Finset.disjoint_left.1 hD_disj (h ▸ hb3D2) hp1D1
  have hne_p4_2 : p4 ≠ b2 := fun h => Finset.disjoint_left.1 hD_disj (h ▸ hb2D2) hp4D1
  have hne_p4_3 : p4 ≠ b3 := fun h => Finset.disjoint_left.1 hD_disj (h ▸ hb3D2) hp4D1
  have hBeq_p : B = {p1, b2, b3, p4} := by
    rw [hBeq4]
    rcases hp1_cases with ⟨h1, h4⟩ | ⟨h1, h4⟩
    · rw [h1, h4]
    · rw [h1, h4]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
  have hnb3p1 : ¬ G.Adj b3 p1 := fun h => htri ⟨b2, b3, p1, hb2b3, h, hb2p1.symm⟩
  have hb3p4 : G.Adj b3 p4 := by
    have hcard1 : ((G.neighborFinset b3 ∩ B).erase b2).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_inter.2 ⟨(SimpleGraph.mem_neighborFinset G b3 b2).2 hb2b3.symm, hb2B⟩), hb3_d]
    obtain ⟨q, hq⟩ := Finset.card_eq_one.1 hcard1
    have hqm : q ∈ (G.neighborFinset b3 ∩ B).erase b2 := by rw [hq]; simp
    have hq2 : q ≠ b2 := (Finset.mem_erase.1 hqm).1
    have hq3 : G.Adj b3 q := (SimpleGraph.mem_neighborFinset G b3 q).1 (Finset.mem_inter.1 (Finset.mem_erase.1 hqm).2).1
    have hqB : q ∈ B := (Finset.mem_inter.1 (Finset.mem_erase.1 hqm).2).2
    rw [hBeq_p] at hqB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqB
    rcases hqB with h | h | h | h
    · exact (hnb3p1 (h ▸ hq3)).elim
    · exact (hq2 h).elim
    · exact (G.ne_of_adj hq3 h.symm).elim
    · exact h ▸ hq3
  have hb2A_card : (G.neighborFinset b2 ∩ A).card = 1 := by have := hdegB_split b2 hb2B; omega
  have hb3A_card : (G.neighborFinset b3 ∩ A).card = 1 := by have := hdegB_split b3 hb3B; omega
  obtain ⟨m1, hm1eq⟩ := Finset.card_eq_one.1 hb2A_card
  obtain ⟨m2, hm2eq⟩ := Finset.card_eq_one.1 hb3A_card
  have hm1_mem : m1 ∈ G.neighborFinset b2 ∩ A := by rw [hm1eq]; simp
  have hm2_mem : m2 ∈ G.neighborFinset b3 ∩ A := by rw [hm2eq]; simp
  have hm1A : m1 ∈ A := (Finset.mem_inter.1 hm1_mem).2
  have hm2A : m2 ∈ A := (Finset.mem_inter.1 hm2_mem).2
  have hb2m1 : G.Adj b2 m1 := (SimpleGraph.mem_neighborFinset G b2 m1).1 (Finset.mem_inter.1 hm1_mem).1
  have hb3m2 : G.Adj b3 m2 := (SimpleGraph.mem_neighborFinset G b3 m2).1 (Finset.mem_inter.1 hm2_mem).1
  have hm12 : m1 ≠ m2 := fun h => htri ⟨b2, b3, m1, hb2b3, h ▸ hb3m2, hb2m1.symm⟩
  have hA_er_card : ((A.erase m1).erase m2).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hm12.symm, hm2A⟩),
        Finset.card_erase_of_mem hm1A, hAcard]
  obtain ⟨m3, hm3eq⟩ := Finset.card_eq_one.1 hA_er_card
  have hm3_mem : m3 ∈ (A.erase m1).erase m2 := by rw [hm3eq]; simp
  have hm32 : m3 ≠ m2 := (Finset.mem_erase.1 hm3_mem).1
  have hm31 : m3 ≠ m1 := (Finset.mem_erase.1 (Finset.mem_erase.1 hm3_mem).2).1
  have hm3A : m3 ∈ A := (Finset.mem_erase.1 (Finset.mem_erase.1 hm3_mem).2).2
  have hAeq_m : A = {m1, m2, m3} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    · simp [hAcard, hm12, hm31.symm, hm32.symm]
  have hp1A_card : (G.neighborFinset p1 ∩ A).card = 2 := by
    have := hdegB_split p1 hp1B; have := (Finset.mem_filter.1 hp1D1).2; omega
  have hnp1m1 : ¬ G.Adj p1 m1 := fun h => htri ⟨p1, b2, m1, hb2p1.symm, hb2m1, h.symm⟩
  have hp1A_sub : G.neighborFinset p1 ∩ A ⊆ {m2, m3} := by
    intro t ht
    have hpt : G.Adj p1 t := (SimpleGraph.mem_neighborFinset G p1 t).1 (Finset.mem_inter.1 ht).1
    have htA : t ∈ A := (Finset.mem_inter.1 ht).2
    rw [hAeq_m] at htA
    simp only [Finset.mem_insert, Finset.mem_singleton] at htA ⊢
    rcases htA with rfl | rfl | rfl
    · exact (hnp1m1 hpt).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hp1A_eq : G.neighborFinset p1 ∩ A = {m2, m3} :=
    Finset.eq_of_subset_of_card_le hp1A_sub (by rw [hp1A_card]; simp [hm32.symm])
  have hp1m2 : G.Adj p1 m2 := (SimpleGraph.mem_neighborFinset G p1 m2).1 (Finset.mem_inter.1 (by rw [hp1A_eq]; simp)).1
  have hp1m3 : G.Adj p1 m3 := (SimpleGraph.mem_neighborFinset G p1 m3).1 (Finset.mem_inter.1 (by rw [hp1A_eq]; simp)).1
  have hp4A_card : (G.neighborFinset p4 ∩ A).card = 2 := by
    have := hdegB_split p4 hp4B; have := (Finset.mem_filter.1 hp4D1).2; omega
  have hnp4m2 : ¬ G.Adj p4 m2 := fun h => htri ⟨p4, b3, m2, hb3p4.symm, hb3m2, h.symm⟩
  have hp4A_sub : G.neighborFinset p4 ∩ A ⊆ {m1, m3} := by
    intro t ht
    have hpt : G.Adj p4 t := (SimpleGraph.mem_neighborFinset G p4 t).1 (Finset.mem_inter.1 ht).1
    have htA : t ∈ A := (Finset.mem_inter.1 ht).2
    rw [hAeq_m] at htA
    simp only [Finset.mem_insert, Finset.mem_singleton] at htA ⊢
    rcases htA with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact (hnp4m2 hpt).elim
    · exact Or.inr rfl
  have hp4A_eq : G.neighborFinset p4 ∩ A = {m1, m3} :=
    Finset.eq_of_subset_of_card_le hp4A_sub (by rw [hp4A_card]; simp [hm31.symm])
  have hp4m1 : G.Adj p4 m1 := (SimpleGraph.mem_neighborFinset G p4 m1).1 (Finset.mem_inter.1 (by rw [hp4A_eq]; simp)).1
  have hp4m3 : G.Adj p4 m3 := (SimpleGraph.mem_neighborFinset G p4 m3).1 (Finset.mem_inter.1 (by rw [hp4A_eq]; simp)).1
  have hv0m1 : G.Adj v0 m1 := hv0a m1 hm1A
  have hv0m2 : G.Adj v0 m2 := hv0a m2 hm2A
  have hv0m3 : G.Adj v0 m3 := hv0a m3 hm3A
  have hne_v0m : v0 ≠ m1 ∧ v0 ≠ m2 ∧ v0 ≠ m3 := ⟨G.ne_of_adj hv0m1, G.ne_of_adj hv0m2, G.ne_of_adj hv0m3⟩
  have hm1S : m1 ∈ S := hAS m1 hm1A
  have hm2S : m2 ∈ S := hAS m2 hm2A
  have hm3S : m3 ∈ S := hAS m3 hm3A
  let fn : Fin 8 → V := ![v0, m1, m2, m3, p1, b2, b3, p4]
  refine hasEdgeColor3_of_finModel G hcub hcard wagnerAdj wagnerCol wagner_deg wagner_col_sym wagner_col_prop fn ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [fn] at hij ⊢ <;>
      first | exact hne_v0m.1 hij | exact hne_v0m.1 hij.symm
            | exact hne_v0m.2.1 hij | exact hne_v0m.2.1 hij.symm
            | exact hne_v0m.2.2 hij | exact hne_v0m.2.2 hij.symm
            | exact hm12 hij | exact hm12 hij.symm | exact hm31 hij | exact hm31 hij.symm
            | exact hm32 hij | exact hm32 hij.symm
            | exact hp14 hij | exact hp14 hij.symm | exact hb23 hij | exact hb23 hij.symm
            | exact hne_p1_2 hij | exact hne_p1_2 hij.symm | exact hne_p1_3 hij | exact hne_p1_3 hij.symm
            | exact hne_p4_2 hij | exact hne_p4_2 hij.symm | exact hne_p4_3 hij | exact hne_p4_3 hij.symm
            | exact hne_SB _ hv0S _ hp1B hij | exact (hne_SB _ hv0S _ hp1B).symm hij
            | exact hne_SB _ hv0S _ hb2B hij | exact (hne_SB _ hv0S _ hb2B).symm hij
            | exact hne_SB _ hv0S _ hb3B hij | exact (hne_SB _ hv0S _ hb3B).symm hij
            | exact hne_SB _ hv0S _ hp4B hij | exact (hne_SB _ hv0S _ hp4B).symm hij
            | exact hne_SB _ hm1S _ hp1B hij | exact (hne_SB _ hm1S _ hp1B).symm hij
            | exact hne_SB _ hm1S _ hb2B hij | exact (hne_SB _ hm1S _ hb2B).symm hij
            | exact hne_SB _ hm1S _ hb3B hij | exact (hne_SB _ hm1S _ hb3B).symm hij
            | exact hne_SB _ hm1S _ hp4B hij | exact (hne_SB _ hm1S _ hp4B).symm hij
            | exact hne_SB _ hm2S _ hp1B hij | exact (hne_SB _ hm2S _ hp1B).symm hij
            | exact hne_SB _ hm2S _ hb2B hij | exact (hne_SB _ hm2S _ hb2B).symm hij
            | exact hne_SB _ hm2S _ hb3B hij | exact (hne_SB _ hm2S _ hb3B).symm hij
            | exact hne_SB _ hm2S _ hp4B hij | exact (hne_SB _ hm2S _ hp4B).symm hij
            | exact hne_SB _ hm3S _ hp1B hij | exact (hne_SB _ hm3S _ hp1B).symm hij
            | exact hne_SB _ hm3S _ hb2B hij | exact (hne_SB _ hm3S _ hb2B).symm hij
            | exact hne_SB _ hm3S _ hb3B hij | exact (hne_SB _ hm3S _ hb3B).symm hij
            | exact hne_SB _ hm3S _ hp4B hij | exact (hne_SB _ hm3S _ hp4B).symm hij
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact (Bool.false_ne_true hij).elim
      | (simp [fn];
         first | exact hv0m1 | exact hv0m1.symm | exact hv0m2 | exact hv0m2.symm
               | exact hv0m3 | exact hv0m3.symm | exact hb2m1 | exact hb2m1.symm
               | exact hp4m1 | exact hp4m1.symm | exact hb3m2 | exact hb3m2.symm
               | exact hp1m2 | exact hp1m2.symm | exact hp1m3 | exact hp1m3.symm
               | exact hp4m3 | exact hp4m3.symm | exact hb2p1 | exact hb2p1.symm
               | exact hb2b3 | exact hb2b3.symm | exact hb3p4 | exact hb3p4.symm)

private lemma hasEdgeColor3_of_card_eight_triangle_free {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcub : IsCubic G) (hcard : Fintype.card V = 8)
    (htri : ¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) :
    HasEdgeColor3 G := by
  -- Case 2: G is triangle-free on 8 vertices → uniquely Cube Q_3 or Wagner V_8
  have hneV : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨v0⟩ := hneV
  let A : Finset V := G.neighborFinset v0
  obtain ⟨a1, a2, a3, ha12, ha13, ha23, hAeq⟩ :=
    Finset.card_eq_three.1 (card_neighborFinset_eq_three G hcub v0)
  have hv0a : ∀ a ∈ A, G.Adj v0 a := fun a ha => (SimpleGraph.mem_neighborFinset G v0 a).1 ha
  have hv0a1 : G.Adj v0 a1 := hv0a a1 (by dsimp [A]; rw [hAeq]; simp)
  have hv0a2 : G.Adj v0 a2 := hv0a a2 (by dsimp [A]; rw [hAeq]; simp)
  have hv0a3 : G.Adj v0 a3 := hv0a a3 (by dsimp [A]; rw [hAeq]; simp)
  have hindA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := fun x hx y hy hxy =>
    htri ⟨v0, x, y, hv0a x hx, hxy, (hv0a y hy).symm⟩
  have hv0A : v0 ∉ A := fun h => G.ne_of_adj (hv0a v0 h) rfl
  let S : Finset V := insert v0 A
  let B : Finset V := Finset.univ \ S
  have hAcard : A.card = 3 := card_neighborFinset_eq_three G hcub v0
  have hScard : S.card = 4 := by rw [Finset.card_insert_of_notMem hv0A, hAcard]
  have hBcard : B.card = 4 := by
    have := Finset.card_sdiff_of_subset (Finset.subset_univ S)
    rw [Finset.card_univ, hcard, hScard] at this
    omega
  have hAB_disj : Disjoint A B := Finset.disjoint_left.2 (fun x hxA hxB =>
    (Finset.mem_sdiff.1 hxB).2 (Finset.mem_insert_of_mem hxA))
  have hN_B_sub : ∀ b ∈ B, G.neighborFinset b ⊆ A ∪ B := by
    intro b hb t ht
    have hbt : G.Adj b t := (SimpleGraph.mem_neighborFinset G b t).1 ht
    by_cases htS : t ∈ S
    · rcases Finset.mem_insert.1 htS with rfl | htA
      · exfalso
        exact (Finset.mem_sdiff.1 hb).2 (Finset.mem_insert_of_mem
          ((SimpleGraph.mem_neighborFinset G t b).2 hbt.symm))
      · exact Finset.mem_union_left B htA
    · exact Finset.mem_union_right A (Finset.mem_sdiff.2 ⟨Finset.mem_univ t, htS⟩)
  -- For each a ∈ A, (N(a) ∩ B).card = 2
  have hdegAB : ∀ a ∈ A, (G.neighborFinset a ∩ B).card = 2 := by
    intro a ha
    have heq : G.neighborFinset a ∩ B = (G.neighborFinset a).erase v0 := by
      ext t
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_erase]
      constructor
      · rintro ⟨hat, htB⟩
        exact ⟨fun h => (Finset.mem_sdiff.1 htB).2 (by rw [h]; simp [S]), hat⟩
      · rintro ⟨htv0, hat⟩
        refine ⟨hat, Finset.mem_sdiff.2 ⟨Finset.mem_univ t, ?_⟩⟩
        intro htS
        rcases Finset.mem_insert.1 htS with rfl | htA
        · exact htv0 rfl
        · exact hindA a ha t htA hat
    rw [heq, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G a v0).2 (hv0a a ha).symm),
        card_neighborFinset_eq_three G hcub a]
  -- For each b ∈ B, (N(b) ∩ A).card + (N(b) ∩ B).card = 3
  have hdegB_split : ∀ b ∈ B, (G.neighborFinset b ∩ A).card + (G.neighborFinset b ∩ B).card = 3 := by
    intro b hb
    have hunion : (G.neighborFinset b ∩ A) ∪ (G.neighborFinset b ∩ B) = G.neighborFinset b := by
      rw [← Finset.inter_union_distrib_left]
      exact Finset.inter_eq_left.2 (hN_B_sub b hb)
    have hdisj : Disjoint (G.neighborFinset b ∩ A) (G.neighborFinset b ∩ B) :=
      Finset.disjoint_left.2 (fun x hx1 hx2 =>
        Finset.disjoint_left.1 hAB_disj (Finset.mem_inter.1 hx1).2 (Finset.mem_inter.1 hx2).2)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_neighborFinset_eq_three G hcub b]
  -- Double count edges between A and B: ∑ b ∈ B, (N(b) ∩ A).card = 6
  have hsumBA : ∑ b ∈ B, (G.neighborFinset b ∩ A).card = 6 := by
    have h1 : ∑ b ∈ B, (G.neighborFinset b ∩ A).card =
        ∑ b ∈ B, ∑ a ∈ A, if G.Adj b a then 1 else 0 := by
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Finset.sum_boole]
      congr 1; ext a; simp [SimpleGraph.mem_neighborFinset, and_comm]
    have h2 : ∑ a ∈ A, (G.neighborFinset a ∩ B).card =
        ∑ a ∈ A, ∑ b ∈ B, if G.Adj a b then 1 else 0 := by
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_boole]
      congr 1; ext b; simp [SimpleGraph.mem_neighborFinset, and_comm]
    have hswap : ∑ b ∈ B, ∑ a ∈ A, (if G.Adj b a then (1 : ℕ) else 0) =
        ∑ a ∈ A, ∑ b ∈ B, if G.Adj a b then 1 else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      by_cases h : G.Adj b a
      · simp [h, h.symm]
      · have h' : ¬ G.Adj a b := fun h2 => h h2.symm
        simp [h, h']
    have hsumAB : ∑ a ∈ A, (G.neighborFinset a ∩ B).card = 6 := by
      rw [Finset.sum_congr rfl hdegAB, Finset.sum_const, hAcard]; rfl
    omega
  -- Therefore ∑ b ∈ B, (N(b) ∩ B).card = 6
  have hsumBB : ∑ b ∈ B, (G.neighborFinset b ∩ B).card = 6 := by
    have htot : ∑ b ∈ B, ((G.neighborFinset b ∩ A).card + (G.neighborFinset b ∩ B).card) = 12 := by
      rw [Finset.sum_congr rfl hdegB_split, Finset.sum_const, hBcard]; rfl
    rw [Finset.sum_add_distrib, hsumBA] at htot
    omega
  -- No vertex in B has degree 0 inside B (else the other 3 vertices of B form a triangle)
  have hdegBB_pos : ∀ b ∈ B, 1 ≤ (G.neighborFinset b ∩ B).card := by
    intro b hb
    by_contra h0
    have hbz : (G.neighborFinset b ∩ B).card = 0 := by omega
    have hsum3 : ∑ x ∈ B.erase b, (G.neighborFinset x ∩ B).card = 6 := by
      have := Finset.add_sum_erase B (fun x => (G.neighborFinset x ∩ B).card) hb
      omega
    have hle2 : ∀ x ∈ B.erase b, (G.neighborFinset x ∩ B).card ≤ 2 := by
      intro x hx
      have hsub : G.neighborFinset x ∩ B ⊆ (B.erase b).erase x := by
        intro t ht
        have hxt : G.Adj x t := (SimpleGraph.mem_neighborFinset G x t).1 (Finset.mem_inter.1 ht).1
        have htB : t ∈ B := (Finset.mem_inter.1 ht).2
        have htb : t ≠ b := fun h => by
          rw [h] at hxt
          have : x ∈ G.neighborFinset b ∩ B :=
            Finset.mem_inter.2 ⟨(SimpleGraph.mem_neighborFinset G b x).2 hxt.symm, (Finset.mem_erase.1 hx).2⟩
          rw [Finset.card_eq_zero.1 hbz] at this
          exact Finset.notMem_empty x this
        exact Finset.mem_erase.2 ⟨(G.ne_of_adj hxt).symm, Finset.mem_erase.2 ⟨htb, htB⟩⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hx, Finset.card_erase_of_mem hb, hBcard] at hle
      exact hle
    have heq2 : ∀ x ∈ B.erase b, (G.neighborFinset x ∩ B).card = 2 := by
      intro x hx
      have hrest : ∑ y ∈ (B.erase b).erase x, (G.neighborFinset y ∩ B).card ≤ 4 := by
        calc ∑ y ∈ (B.erase b).erase x, (G.neighborFinset y ∩ B).card
            ≤ ∑ _y ∈ (B.erase b).erase x, 2 := Finset.sum_le_sum (fun y hy => hle2 y (Finset.mem_erase.1 hy).2)
          _ = 4 := by rw [Finset.sum_const, Finset.card_erase_of_mem hx, Finset.card_erase_of_mem hb, hBcard]; rfl
      have hsp := Finset.add_sum_erase (B.erase b) (fun y => (G.neighborFinset y ∩ B).card) hx
      have := hle2 x hx
      omega
    obtain ⟨x1, x2, x3, hx12, hx13, hx23, hB3⟩ :=
      Finset.card_eq_three.1 (show (B.erase b).card = 3 by rw [Finset.card_erase_of_mem hb, hBcard])
    have hadj_all : ∀ x ∈ B.erase b, ∀ y ∈ B.erase b, x ≠ y → G.Adj x y := by
      intro x hx y hy hxy
      have hsub : G.neighborFinset x ∩ B ⊆ (B.erase b).erase x := by
        intro t ht
        have hxt : G.Adj x t := (SimpleGraph.mem_neighborFinset G x t).1 (Finset.mem_inter.1 ht).1
        have htB : t ∈ B := (Finset.mem_inter.1 ht).2
        have htb : t ≠ b := fun h => by
          rw [h] at hxt
          have : x ∈ G.neighborFinset b ∩ B :=
            Finset.mem_inter.2 ⟨(SimpleGraph.mem_neighborFinset G b x).2 hxt.symm, (Finset.mem_erase.1 hx).2⟩
          rw [Finset.card_eq_zero.1 hbz] at this
          exact Finset.notMem_empty x this
        exact Finset.mem_erase.2 ⟨(G.ne_of_adj hxt).symm, Finset.mem_erase.2 ⟨htb, htB⟩⟩
      have heq : G.neighborFinset x ∩ B = (B.erase b).erase x :=
        Finset.eq_of_subset_of_card_le hsub (by
          rw [heq2 x hx, Finset.card_erase_of_mem hx, Finset.card_erase_of_mem hb, hBcard])
      have hym : y ∈ G.neighborFinset x ∩ B := by rw [heq]; exact Finset.mem_erase.2 ⟨hxy.symm, hy⟩
      exact (SimpleGraph.mem_neighborFinset G x y).1 (Finset.mem_inter.1 hym).1
    exact htri ⟨x1, x2, x3,
      hadj_all x1 (by rw [hB3]; simp) x2 (by rw [hB3]; simp) hx12,
      hadj_all x2 (by rw [hB3]; simp) x3 (by rw [hB3]; simp) hx23,
      hadj_all x3 (by rw [hB3]; simp) x1 (by rw [hB3]; simp) hx13.symm⟩
  -- Split on whether some vertex in B has degree 3 inside B (Star → Q_3) or all have degree ≤ 2 (P_4 → V_8)
  have hv0S : v0 ∈ S := Finset.mem_insert_self v0 A
  have hAS : ∀ a ∈ A, a ∈ S := fun a ha => Finset.mem_insert_of_mem ha
  have hne_SB : ∀ x ∈ S, ∀ y ∈ B, x ≠ y := fun x hx y hy h => (Finset.mem_sdiff.1 hy).2 (h ▸ hx)
  by_cases hstar : ∃ b1 ∈ B, (G.neighborFinset b1 ∩ B).card = 3
  · exact hasEdgeColor3_of_card_eight_tf_star G hcub hcard v0 A S B hv0a hv0S hAS hne_SB
      hAcard hBcard hdegAB hdegB_split hsumBB hdegBB_pos hstar
  · exact hasEdgeColor3_of_card_eight_tf_path G hcub hcard htri v0 A S B hv0a hv0S hAS hne_SB
      hAcard hBcard hdegB_split hsumBB hdegBB_pos hstar

private lemma hasEdgeColor3_of_card_eight {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcub : IsCubic G) (hcard : Fintype.card V = 8) :
    HasEdgeColor3 G := by
  by_cases htri : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
  · exact hasEdgeColor3_of_card_eight_triangle G hcub hcard htri
  · exact hasEdgeColor3_of_card_eight_triangle_free G hcub hcard htri

end OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m G _ hm3 hm4 _ hcubic _ huncol _
  have hcases : Fintype.card (Fin (2 * m)) = 6 ∨ Fintype.card (Fin (2 * m)) = 8 := by
    rw [Fintype.card_fin]
    omega
  apply False.elim
  apply huncol
  apply OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H2_R1_H1.lineGraph_colorable_of_hasEdgeColor3 G
  rcases hcases with h | h
  · exact OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H2_R1_H1.hasEdgeColor3_of_card_six G hcubic h
  · exact OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H2_R1_H1.hasEdgeColor3_of_card_eight G hcubic h
