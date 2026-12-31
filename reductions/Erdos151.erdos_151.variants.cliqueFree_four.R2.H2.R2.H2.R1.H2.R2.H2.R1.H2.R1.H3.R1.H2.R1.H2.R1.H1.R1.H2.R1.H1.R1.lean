import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Erdős 151, Four-Clique-Free Variant: Lone-Edge `H(n) = 18` Tightened `n - 80 ≤ |C|` Cover Bound, `G[Cᶜ]` Local-Triangle Transfer, and `n = 133` Isolation

Strengthens `...R1.H2.R1.H1.R1.H2.R1.H1` (`99 ≤ n ≤ 133`, lone-edge `K_4`-free `Erdos151.H n = 18`) in two ways
and splits off the top boundary order `n = 133`:

1. **Tightened lone-edge vertex-cover bound `n - 80 ≤ C.card`**:
   Transferring the isolated-vertex zero-charge refinement `4 * m + T(v) ≤ (H + 1)^2 = 361` of `@Brian-Otten`'s
   `FirstCharge`/`SecondCharge` local-triangle method + KNS `(29, 21)` to `G[Cᶜ]` closes `m ≥ 81`
   (`4 * 81 + 38 = 362 > 361`), tightening `n - 81 ≤ C.card` to `n - 80 ≤ C.card` across all `99 ≤ n ≤ 133`.

2. **Permanent `G[Cᶜ]` local-triangle invariant**:
   Transfers `weighted_bound_tight` directly into both residual hypotheses, supplying
   `∀ v ∉ C, 4 * (n - C.card) + T_(G[Cᶜ])(v) ≤ 361` for every lone-edge vertex cover `C`
   (forcing every vertex of `G[Cᶜ]` to lie in at most `20` triangles when `n - C.card = 80`).

3. **Boundary isolation (`H1`: `99 ≤ n ≤ 132`, `H2`: `n = 133` with `53 ≤ C.card`)**:
   Separates the top surviving order `n = 133` (following the direct closure of `n = 134` via `R(3, 19) ≤ 134`)
   from the lower 34 orders `99 ≤ n ≤ 132`.

Mathematical credits:
- `LocalTriangle` (`FirstCharge`/`SecondCharge`) method adapted from `@Brian-Otten` (PR #378027).
- Upstream reduction framework and KNS/lone-edge invariants from `@Exten298`, `@volcase`, and `@hkalodner`.
-/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

section

namespace LocalTriangleUniv

open Finset SimpleGraph
open scoped Classical

variable {n : ℕ}

private def Free (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)

private def Fits (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (x : Fin n) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, G.Adj x a → G.Adj x b → ¬ G.Adj a b

private def Assign (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (x y : Fin n) : Prop :=
  Fits G (T.erase y) x

private def FirstCharge (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x y : Fin n) : Prop :=
  G.Adj x y ∧ Assign G S x y ∧
    ∀ a ∈ S.erase y, ∀ b ∈ S.erase y, G.Adj x a → G.Adj x b →
      ¬ G.Adj y a → ¬ G.Adj y b → a = b

private def SecondCharge (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x y : Fin n) : Prop :=
  FirstCharge G S x y ∧ ∀ z ∈ S.erase y, G.Adj x z → G.Adj y z

variable {G : SimpleGraph (Fin n)} {T S : Finset (Fin n)} {x y z : Fin n}

private lemma transpose_count {α β : Type} (A : Finset α) (B : Finset β) (R : α → β → Prop) :
    (∑ a ∈ A, (B.filter (R a)).card) = ∑ b ∈ B, (A.filter (fun a => R a b)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

private lemma transpose_edges (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
    (∑ x ∈ A, (B.filter (G.Adj x)).card) = ∑ y ∈ B, (A.filter (G.Adj y)).card := by
  refine (transpose_count A B G.Adj).trans ?_
  exact Finset.sum_congr rfl fun y _ =>
    congrArg Finset.card (Finset.filter_congr fun x _ => G.adj_comm x y)

private lemma free_insert (h : Free G T) (hf : Fits G T x) : Free G (insert x T) := by
  intro a ha0 b hb0 c hc0 ⟨hab, hac, hbc⟩
  rcases mem_insert.mp ha0 with rfl | ha
  · exact hf b ((mem_insert.mp hb0).resolve_left hab.ne.symm)
      c ((mem_insert.mp hc0).resolve_left hac.ne.symm) hab hac hbc
  rcases mem_insert.mp hb0 with rfl | hb
  · exact hf a ha c ((mem_insert.mp hc0).resolve_left hbc.ne.symm) hab.symm hbc hac
  rcases mem_insert.mp hc0 with rfl | hc
  · exact hf a ha b hb hac.symm hbc.symm hab
  exact h a ha b hb c hc ⟨hab, hac, hbc⟩

private lemma free_neighbors (h4 : G.CliqueFree 4) (v : Fin n) :
    Free G (univ.filter (G.Adj v)) := by
  intro a ha b hb c hc htri
  have ht : G.IsNClique 3 {a, b, c} := is3Clique_triple_iff.mpr htri
  have hall : ∀ z ∈ ({a, b, c} : Finset (Fin n)), G.Adj v z := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact (mem_filter.mp ha).2
    · exact (mem_filter.mp hb).2
    · exact (mem_filter.mp hc).2
  exact (ht.insert hall).not_cliqueFree h4

private lemma free_union {K A : Finset (Fin n)} (hk : Free G K) (ha : Free G A)
    (hka : ∀ x ∈ K, Fits G A x) (hak : ∀ x ∈ A, Fits G K x) :
    Free G (K ∪ A) := by
  intro a ha0 b hb0 c hc0 ⟨hab, hac, hbc⟩
  rcases mem_union.mp ha0 with ha0 | ha0 <;>
    rcases mem_union.mp hb0 with hb0 | hb0 <;>
    rcases mem_union.mp hc0 with hc0 | hc0
  · exact hk a ha0 b hb0 c hc0 ⟨hab, hac, hbc⟩
  · exact hak c hc0 a ha0 b hb0 hac.symm hbc.symm hab
  · exact hak b hb0 a ha0 c hc0 hab.symm hbc hac
  · exact hka a ha0 b hb0 c hc0 hab hac hbc
  · exact hak a ha0 b hb0 c hc0 hab hac hbc
  · exact hka b hb0 a ha0 c hc0 hab.symm hbc hac
  · exact hka c hc0 a ha0 b hb0 hac.symm hbc.symm hab
  · exact ha a ha0 b hb0 c hc0 ⟨hab, hac, hbc⟩

private lemma hit {T : Finset (Fin n)} (hf : Free G T)
    (hc : ∀ a b, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b) :
    cliqueTransversalNumber G ≤ n - T.card := by
  have ht : G.IsCliqueTransversal Tᶜ := by
    intro K hK
    obtain ⟨hm, hk⟩ := hK
    by_contra hn
    have sub : K ⊆ T := fun x hx => by
      by_contra he; exact hn ⟨x, hx, mem_compl.mpr he⟩
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hk
    have ab : G.Adj a b := hm.prop ha hb hab
    obtain ⟨z, hza, hzb⟩ := hc a b ab
    have hcl : G.IsClique (↑(insert z K) : Set (Fin n)) := by
      rw [coe_insert]
      apply IsClique.insert hm.prop
      intro x hx _
      by_cases hax : a = x
      · exact hax ▸ hza
      by_cases hbx : b = x
      · exact hbx ▸ hzb
      exact (hf a (sub ha) b (sub hb) x (sub hx)
        ⟨ab, hm.prop ha hx hax, hm.prop hb hx hbx⟩).elim
    have hz : z ∈ K := hm.le_of_ge hcl (subset_insert z K) (mem_insert_self z K)
    exact hf z (sub hz) a (sub ha) b (sub hb) ⟨hza, hzb, ab⟩
  refine Nat.sInf_le ⟨Tᶜ, ht, ?_⟩
  simp [card_compl]

-- Part A: Universal `4 * n ≤ h^2 + h + 2` (generalizing `@Brian-Otten`'s `induced_charge_bound`)
private lemma neighbor_edge (h : Free G T) (hm : ∀ S, Free G S → S.card ≤ T.card) (hx : x ∉ T) :
    ∃ a ∈ T, ∃ b ∈ T, G.Adj x a ∧ G.Adj x b ∧ G.Adj a b := by
  by_contra hn
  have hf : Fits G T x := fun a ha b hb hxa hxb hab => hn ⟨a, ha, b, hb, hxa, hxb, hab⟩
  have hc := hm _ (free_insert h hf)
  rw [card_insert_of_notMem hx] at hc
  exact Nat.not_succ_le_self _ hc

private lemma adj_of_assign (h : Free G T) (hm : ∀ S, Free G S → S.card ≤ T.card)
    (hx : x ∉ T) (hxy : Assign G T x y) : G.Adj x y := by
  obtain ⟨a, ha, b, hb, hxa, hxb, hab⟩ := neighbor_edge h hm hx
  by_contra hn
  exact hxy a (mem_erase.mpr ⟨fun e => hn (e ▸ hxa), ha⟩)
    b (mem_erase.mpr ⟨fun e => hn (e ▸ hxb), hb⟩) hxa hxb hab

private lemma assign_of_two (h2 : (T.filter (G.Adj x)).card ≤ 2) :
    T.filter (G.Adj x) ⊆ T.filter (Assign G T x) := by
  intro y hy
  refine mem_filter.mpr ⟨(mem_filter.mp hy).1, ?_⟩
  intro a ha b hb hxa hxb hab
  obtain ⟨hay, haT⟩ := mem_erase.mp ha
  obtain ⟨hby, hbT⟩ := mem_erase.mp hb
  exact (Nat.not_lt.mpr h2) (two_lt_card_iff.mpr
    ⟨y, a, b, hy, mem_filter.mpr ⟨haT, hxa⟩, mem_filter.mpr ⟨hbT, hxb⟩,
      hay.symm, hby.symm, hab.ne⟩)

private lemma assign_of_nonedge {p q : Fin n} (hpq : ¬ G.Adj p q)
    (hc : ∀ z ∈ T, G.Adj x z → z = y ∨ z = p ∨ z = q) : Assign G T x y := by
  intro a ha b hb hxa hxb hab
  obtain ⟨hay, haT⟩ := mem_erase.mp ha
  obtain ⟨hby, hbT⟩ := mem_erase.mp hb
  have ha' := (hc a haT hxa).resolve_left hay
  have hb' := (hc b hbT hxb).resolve_left hby
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
  · exact hab.ne rfl
  · exact hpq hab
  · exact hpq hab.symm
  · exact hab.ne rfl

private lemma assign_of_three (h : Free G T) (h3 : (T.filter (G.Adj x)).card = 3) :
    0 < (T.filter (Assign G T x)).card := by
  obtain ⟨a, b, c, _, _, _, he⟩ := card_eq_three.mp h3
  have hsub : ({a, b, c} : Finset (Fin n)) ⊆ T := he ▸ filter_subset (G.Adj x) T
  have ha := hsub (show a ∈ ({a, b, c} : Finset (Fin n)) by simp)
  have hb := hsub (show b ∈ ({a, b, c} : Finset (Fin n)) by simp)
  have hc := hsub (show c ∈ ({a, b, c} : Finset (Fin n)) by simp)
  have hs : ∀ z ∈ T, G.Adj x z → z = a ∨ z = b ∨ z = c := by
    intro z hz hxz
    have hmem : z ∈ T.filter (G.Adj x) := mem_filter.mpr ⟨hz, hxz⟩
    simpa only [he, mem_insert, mem_singleton] using hmem
  apply card_pos.mpr
  by_cases hbc : G.Adj b c
  · by_cases hac : G.Adj a c
    · have hab : ¬ G.Adj a b := fun e => h a ha b hb c hc ⟨e, hac, hbc⟩
      refine ⟨c, mem_filter.mpr ⟨hc, assign_of_nonedge hab ?_⟩⟩
      exact fun z hz hxz => or_comm.mp (or_assoc.mpr (hs z hz hxz))
    · refine ⟨b, mem_filter.mpr ⟨hb, assign_of_nonedge hac ?_⟩⟩
      exact fun z hz hxz => or_left_comm.mp (hs z hz hxz)
  · exact ⟨a, mem_filter.mpr ⟨ha, assign_of_nonedge hbc hs⟩⟩

private lemma four_le (h : Free G T) (hm : ∀ S, Free G S → S.card ≤ T.card) (hx : x ∉ T) :
    4 ≤ (T.filter (G.Adj x)).card + (T.filter (Assign G T x)).card := by
  obtain ⟨a, ha, b, hb, hxa, hxb, hab⟩ := neighbor_edge h hm hx
  have h2 : 1 < (T.filter (G.Adj x)).card :=
    one_lt_card.mpr ⟨a, mem_filter.mpr ⟨ha, hxa⟩, b, mem_filter.mpr ⟨hb, hxb⟩, hab.ne⟩
  by_cases hsmall : (T.filter (G.Adj x)).card ≤ 2
  · have := card_le_card (assign_of_two hsmall); omega
  by_cases hthree : (T.filter (G.Adj x)).card = 3
  · have := assign_of_three h hthree; omega
  omega

private lemma adj_of_same_assign (h : Free G T) (hm : ∀ S, Free G S → S.card ≤ T.card)
    (hy : y ∈ T) (hx : x ∉ T) (hz : z ∉ T)
    (hxy : Assign G T x y) (hzy : Assign G T z y) (hxz : x ≠ z) :
    G.Adj x z := by
  by_contra hn
  have he : Free G (T.erase y) := fun a ha b hb c hc =>
    h a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) c (mem_of_mem_erase hc)
  have hfit : Fits G (insert z (T.erase y)) x := by
    intro a ha b hb hxa hxb
    have hne {u : Fin n} (hu : G.Adj x u) : u ≠ z := fun e => hn (e ▸ hu)
    exact hxy a ((mem_insert.mp ha).resolve_left (hne hxa))
      b ((mem_insert.mp hb).resolve_left (hne hxb)) hxa hxb
  have hle := hm _ (free_insert (free_insert (x := z) he hzy) hfit)
  have hz' : z ∉ T.erase y := fun hz' => hz (mem_of_mem_erase hz')
  have hx' : x ∉ insert z (T.erase y) := fun hx' =>
    hx (mem_of_mem_erase ((mem_insert.mp hx').resolve_left hxz))
  rw [card_insert_of_notMem hx', card_insert_of_notMem hz', card_erase_of_mem hy] at hle
  omega

private lemma assigned_edge (h : Free G T) (hm : ∀ S, Free G S → S.card ≤ T.card)
    (hx : x ∉ T) (hxy : Assign G T x y) :
    ∃ z ∈ T.filter (G.Adj y), G.Adj x z := by
  by_contra hn
  have hf : Fits G T x := by
    intro a ha b hb hxa hxb hab
    by_cases hay : a = y
    · subst a; exact hn ⟨b, mem_filter.mpr ⟨hb, hab⟩, hxb⟩
    by_cases hby : b = y
    · subst b; exact hn ⟨a, mem_filter.mpr ⟨ha, hab.symm⟩, hxa⟩
    exact hxy a (mem_erase.mpr ⟨hay, ha⟩) b (mem_erase.mpr ⟨hby, hb⟩) hxa hxb hab
  have hle := hm _ (free_insert h hf)
  rw [card_insert_of_notMem hx] at hle
  omega

private lemma assigned_card_le_deg (h4 : G.CliqueFree 4) (h : Free G T)
    (hm : ∀ S, Free G S → S.card ≤ T.card) (hy : y ∈ T) :
    ((univ \ T).filter (fun x => Assign G T x y)).card ≤ (T.filter (G.Adj y)).card := by
  let A := (univ \ T).filter (fun x => Assign G T x y)
  have outside {u : Fin n} (hu : u ∈ A) : u ∉ T := (mem_sdiff.mp (mem_filter.mp hu).1).2
  have assigned {u : Fin n} (hu : u ∈ A) : Assign G T u y := (mem_filter.mp hu).2
  have neighbor {u : Fin n} (hu : u ∈ A) : u ∈ univ.filter (G.Adj y) :=
    mem_filter.mpr ⟨mem_univ _, (adj_of_assign h hm (outside hu) (assigned hu)).symm⟩
  have hex : ∀ u ∈ A, ∃ z ∈ T.filter (G.Adj y), G.Adj u z :=
    fun _ hu => assigned_edge h hm (outside hu) (assigned hu)
  let _ : Nonempty (Fin n) := ⟨y⟩
  choose! f hf huf using hex
  change A.card ≤ (T.filter (G.Adj y)).card
  refine Finset.card_le_card_of_injOn f (fun u hu => hf u hu) ?_
  intro u hu v hv heq
  by_contra hne
  have huv := adj_of_same_assign h hm hy (outside hu) (outside hv)
    (assigned hu) (assigned hv) hne
  have hz : f u ∈ univ.filter (G.Adj y) :=
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (hf u hu)).2⟩
  have hvz : G.Adj v (f u) := by rw [heq]; exact huf v hv
  exact free_neighbors h4 y u (neighbor hu) v (neighbor hv) (f u) hz ⟨huv, huf u hu, hvz⟩

private lemma induced_charge_gen {T U : Finset (Fin n)} {dmax : ℕ}
    (h4 : G.CliqueFree 4) (h : Free G T) (hm : ∀ S, Free G S → S.card ≤ T.card)
    (hTU : T ⊆ U) (hd : ∀ y ∈ T, (U.filter (G.Adj y)).card ≤ dmax) :
    4 * U.card ≤ (dmax + 4) * T.card := by
  let A := U \ T
  have hsub : A ⊆ univ \ T := sdiff_subset_sdiff_left T (subset_univ U)
  have hrow : ∀ x ∈ A, 4 ≤ (T.filter (G.Adj x)).card + (T.filter (Assign G T x)).card :=
    fun _ hx => four_le h hm (mem_sdiff.mp hx).2
  have hcol : ∀ y ∈ T, (A.filter (G.Adj y)).card +
      (A.filter (fun x => Assign G T x y)).card ≤ dmax := by
    intro y hy
    have ha : (A.filter (fun x => Assign G T x y)).card ≤ (T.filter (G.Adj y)).card :=
      (card_le_card (filter_subset_filter _ hsub)).trans (assigned_card_le_deg h4 h hm hy)
    have hs : A.filter (G.Adj y) ⊆ (U.filter (G.Adj y)) \ (T.filter (G.Adj y)) := by
      intro z hz
      obtain ⟨hzA, hyz⟩ := mem_filter.mp hz
      obtain ⟨hzU, hzT⟩ := mem_sdiff.mp hzA
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hzU, hyz⟩, fun hzt => hzT (mem_filter.mp hzt).1⟩
    have hsum := Nat.add_le_add (card_le_card hs) ha
    rw [card_sdiff_add_card_eq_card (filter_subset_filter (G.Adj y) hTU)] at hsum
    exact hsum.trans (hd y hy)
  have hcount : 4 * A.card ≤ dmax * T.card := by
    calc 4 * A.card = ∑ _x ∈ A, 4 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ x ∈ A, ((T.filter (G.Adj x)).card + (T.filter (Assign G T x)).card) := sum_le_sum hrow
      _ = ∑ y ∈ T, ((A.filter (G.Adj y)).card + (A.filter (fun x => Assign G T x y)).card) := by
            rw [sum_add_distrib, sum_add_distrib, transpose_edges G A T, transpose_count A T (Assign G T)]
      _ ≤ ∑ _y ∈ T, dmax := sum_le_sum hcol
      _ = dmax * T.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
  have hsize : A.card + T.card = U.card := card_sdiff_add_card_eq_card hTU
  nlinarith

private lemma induced_charge_universal {h : ℕ} (hh : 2 ≤ h) (h4 : G.CliqueFree 4)
    (hd : ∀ v, (univ.filter (G.Adj v)).card < h)
    (hcap : ∀ U, Free G U → U.card ≤ h - 1) :
    4 * n ≤ h * h + h + 2 := by
  by_cases high : ∃ v, (univ.filter (G.Adj v)).card = h - 1
  · obtain ⟨v, hv⟩ := high
    let T := univ.filter (G.Adj v)
    change T.card = h - 1 at hv
    have hf : Free G T := free_neighbors h4 v
    have hm : ∀ S, Free G S → S.card ≤ T.card := fun S hs => (hcap S hs).trans hv.ge
    have hsub : T ⊆ univ.erase v := fun y hy =>
      mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm, mem_univ _⟩
    have hdeg : ∀ y ∈ T, ((univ.erase v).filter (G.Adj y)).card ≤ h - 2 := by
      intro y hy
      have hvy : v ∈ univ.filter (G.Adj y) :=
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2.symm⟩
      rw [filter_erase, card_erase_of_mem hvy]
      have := hd y; omega
    have hb := induced_charge_gen h4 hf hm hsub hdeg
    rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin, hv] at hb
    have hpos : 1 ≤ n := by
      have := Fintype.card_pos_iff.mpr ⟨v⟩; simp only [Fintype.card_fin] at this; omega
    zify [hh, hpos, show 1 ≤ h by omega] at hb ⊢
    nlinarith
  · let A := (univ : Finset (Fin n)).powerset.filter (Free G)
    have ha : A.Nonempty := ⟨∅, by simp [A, Free]⟩
    obtain ⟨T, hT, hmax⟩ := exists_max_image A Finset.card ha
    have hf : Free G T := (mem_filter.mp hT).2
    have hm : ∀ S, Free G S → S.card ≤ T.card := fun S hs =>
      hmax S (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ S), hs⟩)
    have hdeg : ∀ y ∈ T, (univ.filter (G.Adj y)).card ≤ h - 2 := by
      intro y _
      have hne : (univ.filter (G.Adj y)).card ≠ h - 1 := fun he => high ⟨y, he⟩
      have := hd y; omega
    have hb := induced_charge_gen h4 hf hm (subset_univ T) hdeg
    rw [card_univ, Fintype.card_fin] at hb
    have hTc := hcap T hf
    zify [hh, show 1 ≤ h by omega] at hb hTc ⊢
    nlinarith

-- Part B: Universal `∀ v, 4 * n + deg(v) + T(v) ≤ h^2 + 3 * h` (generalizing `@Brian-Otten`'s `weighted_bound`)
private lemma blocking_edge (h : Free G S) (hm : ∀ x ∉ S, ¬ Free G (insert x S))
    (hx : x ∉ S) : ∃ a ∈ S, ∃ b ∈ S, G.Adj x a ∧ G.Adj x b ∧ G.Adj a b := by
  by_contra hn
  apply hm x hx
  exact free_insert h fun a ha b hb hxa hxb hab => hn ⟨a, ha, b, hb, hxa, hxb, hab⟩

private lemma second_of_center (h4 : G.CliqueFree 4) (hxy : G.Adj x y)
    (hall : ∀ z ∈ S.erase y, G.Adj x z → G.Adj y z) : SecondCharge G S x y := by
  refine ⟨⟨hxy, ?_, ?_⟩, hall⟩
  · intro a ha b hb hxa hxb hab
    exact free_neighbors h4 y x (mem_filter.mpr ⟨mem_univ _, hxy.symm⟩)
      a (mem_filter.mpr ⟨mem_univ _, hall a ha hxa⟩)
      b (mem_filter.mpr ⟨mem_univ _, hall b hb hxb⟩) ⟨hxa, hxb, hab⟩
  · intro a ha _ _ hxa _ hya _
    exact (hya (hall a ha hxa)).elim

private lemma first_of_pair {p q : Fin n} (hxy : G.Adj x y) (hyp : G.Adj y p)
    (hpq : ¬ G.Adj p q)
    (hc : ∀ z ∈ S, G.Adj x z → z = y ∨ z = p ∨ z = q) :
    FirstCharge G S x y := by
  have pair : ∀ z ∈ S.erase y, G.Adj x z → z = p ∨ z = q := fun z hz hxz =>
    (hc z (mem_of_mem_erase hz) hxz).resolve_left (mem_erase.mp hz).1
  refine ⟨hxy, ?_, ?_⟩
  · intro a ha b hb hxa hxb hab
    rcases pair a ha hxa with rfl | rfl <;> rcases pair b hb hxb with rfl | rfl
    · exact hab.ne rfl
    · exact hpq hab
    · exact hpq hab.symm
    · exact hab.ne rfl
  · intro a ha b hb hxa hxb hya hyb
    have haq := (pair a ha hxa).resolve_left (fun e => hya (e.symm ▸ hyp))
    have hbq := (pair b hb hxb).resolve_left (fun e => hyb (e.symm ▸ hyp))
    exact haq.trans hbq.symm

private lemma row_bound (h4 : G.CliqueFree 4) (h : Free G S)
    (hm : ∀ x ∉ S, ¬ Free G (insert x S)) (hx : x ∉ S) :
    8 ≤ 2 * (S.filter (G.Adj x)).card + (S.filter (FirstCharge G S x)).card +
      (S.filter (SecondCharge G S x)).card := by
  let N := S.filter (G.Adj x)
  let A := S.filter (FirstCharge G S x)
  let B := S.filter (SecondCharge G S x)
  change 8 ≤ 2 * N.card + A.card + B.card
  by_cases hlarge : 4 ≤ N.card
  · omega
  obtain ⟨a, ha, b, hb, hxa, hxb, hab⟩ := blocking_edge h hm hx
  have han : a ∈ N := mem_filter.mpr ⟨ha, hxa⟩
  have hbn : b ∈ N := mem_filter.mpr ⟨hb, hxb⟩
  have htwo : 1 < N.card := one_lt_card.mpr ⟨a, han, b, hbn, hab.ne⟩
  have two_units {u : Fin n} (hu : u ∈ S) (hg : SecondCharge G S x u) :
      2 ≤ A.card + B.card := by
    have h1 : 0 < A.card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hg.1⟩⟩
    have h2 : 0 < B.card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hg⟩⟩
    omega
  by_cases hsmall : N.card ≤ 2
  · have he : N = {a, b} := by
      symm
      apply eq_of_subset_of_card_le
      · intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact han
        · exact (mem_singleton.mp hz).symm ▸ hbn
      · rwa [card_pair hab.ne]
    have hs : ∀ z ∈ S, G.Adj x z → z = a ∨ z = b := fun z hz hxz => by
      have hzn : z ∈ N := mem_filter.mpr ⟨hz, hxz⟩
      simpa only [he, mem_insert, mem_singleton] using hzn
    have hca : SecondCharge G S x a := second_of_center h4 hxa fun z hz hxz =>
      ((hs z (mem_of_mem_erase hz) hxz).resolve_left (mem_erase.mp hz).1).symm ▸ hab
    have hcb : SecondCharge G S x b := second_of_center h4 hxb fun z hz hxz =>
      ((hs z (mem_of_mem_erase hz) hxz).resolve_right (mem_erase.mp hz).1).symm ▸ hab.symm
    have h1 : 1 < A.card := one_lt_card.mpr
      ⟨a, mem_filter.mpr ⟨ha, hca.1⟩, b, mem_filter.mpr ⟨hb, hcb.1⟩, hab.ne⟩
    have h2 : 1 < B.card := one_lt_card.mpr
      ⟨a, mem_filter.mpr ⟨ha, hca⟩, b, mem_filter.mpr ⟨hb, hcb⟩, hab.ne⟩
    omega
  have hlt : ({a, b} : Finset (Fin n)).card < N.card := by rw [card_pair hab.ne]; omega
  obtain ⟨c, hcn, hne⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hac' : a ≠ c := fun e => hne (e ▸ mem_insert_self a {b})
  have hbc' : b ≠ c := fun e => hne (e ▸ mem_insert_of_mem (mem_singleton_self b))
  have he : N = {a, b, c} := by
    symm
    apply eq_of_subset_of_card_le
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    · rw [card_triple_eq_three_iff.mpr ⟨hab.ne, hac', hbc'⟩]; omega
  have hs : ∀ z ∈ S, G.Adj x z → z = a ∨ z = b ∨ z = c := fun z hz hxz => by
    have hzn : z ∈ N := mem_filter.mpr ⟨hz, hxz⟩
    simpa only [he, mem_insert, mem_singleton] using hzn
  by_cases hac : G.Adj a c
  · have hca : SecondCharge G S x a := second_of_center h4 hxa fun z hz hxz => by
      rcases (hs z (mem_of_mem_erase hz) hxz).resolve_left (mem_erase.mp hz).1 with rfl | rfl
      · exact hab
      · exact hac
    have := two_units ha hca; omega
  by_cases hbc : G.Adj b c
  · have hcb : SecondCharge G S x b := second_of_center h4 hxb fun z hz hxz => by
      have hzb := or_left_comm.mp (hs z (mem_of_mem_erase hz) hxz)
      rcases hzb.resolve_left (mem_erase.mp hz).1 with rfl | rfl
      · exact hab.symm
      · exact hbc
    have := two_units hb hcb; omega
  have hca : FirstCharge G S x a := first_of_pair hxa hab hbc hs
  have hcb : FirstCharge G S x b :=
    first_of_pair hxb hab.symm hac (fun z hz hxz => or_left_comm.mp (hs z hz hxz))
  have h1 : 1 < A.card := one_lt_card.mpr
    ⟨a, mem_filter.mpr ⟨ha, hca⟩, b, mem_filter.mpr ⟨hb, hcb⟩, hab.ne⟩
  omega

private lemma column_bound_gen {h : ℕ} (hh : 1 ≤ h) (h4 : G.CliqueFree 4)
    (hcap : ∀ U, Free G U → U.card ≤ h - 1) (hs : Free G S) (hy : y ∈ S) :
    ((univ \ S).filter (fun x => FirstCharge G S x y)).card +
      ((univ \ S).filter (fun x => SecondCharge G S x y)).card + 2 * S.card ≤ 2 * h := by
  let A := (univ \ S).filter (fun x => FirstCharge G S x y)
  let B := (univ \ S).filter (fun x => SecondCharge G S x y)
  let R := (S.erase y).filter (fun z => ¬ G.Adj y z ∧ 2 ≤ (A.filter (G.Adj z)).card)
  let K := S.erase y \ R
  change A.card + B.card + 2 * S.card ≤ 2 * h
  have hfirst {x : Fin n} (hx : x ∈ A) : FirstCharge G S x y := (mem_filter.mp hx).2
  have hsecond {x : Fin n} (hx : x ∈ B) : SecondCharge G S x y := (mem_filter.mp hx).2
  have hBA : B ⊆ A := fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (hsecond hx).1⟩
  have hR : R ⊆ S.erase y := filter_subset _ _
  have hK : K ⊆ S.erase y := sdiff_subset
  have hnon {z : Fin n} (hz : z ∈ R) : ¬ G.Adj y z := (mem_filter.mp hz).2.1
  have hN : A ⊆ univ.filter (G.Adj y) :=
    fun _ hx => mem_filter.mpr ⟨mem_univ _, (hfirst hx).1.symm⟩
  have hka : ∀ z ∈ K, Fits G A z := by
    intro z hz a ha b hb hza hzb hab
    by_cases hyz : G.Adj y z
    · exact free_neighbors h4 y z (mem_filter.mpr ⟨mem_univ _, hyz⟩)
        a (hN ha) b (hN hb) ⟨hza, hzb, hab⟩
    have htwo : 1 < (A.filter (G.Adj z)).card := one_lt_card.mpr
      ⟨a, mem_filter.mpr ⟨ha, hza⟩, b, mem_filter.mpr ⟨hb, hzb⟩, hab.ne⟩
    exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hK hz, hyz, htwo⟩)
  have hak : ∀ x ∈ A, Fits G K x :=
    fun _ hx a ha b hb => (hfirst hx).2.1 a (hK ha) b (hK hb)
  have hk : Free G K := fun a ha b hb c hc =>
    hs a (mem_of_mem_erase (hK ha)) b (mem_of_mem_erase (hK hb)) c (mem_of_mem_erase (hK hc))
  have ha : Free G A := fun a ha b hb c hc =>
    free_neighbors h4 y a (hN ha) b (hN hb) c (hN hc)
  have hdis : Disjoint K A := Finset.disjoint_left.mpr fun x hx hxA =>
    (mem_sdiff.mp (mem_filter.mp hxA).1).2 (mem_of_mem_erase (hK hx))
  have hsize := hcap _ (free_union hk ha hka hak)
  rw [card_union_of_disjoint hdis] at hsize
  have htwo : ∀ z ∈ R, 2 ≤ ((A \ B).filter (G.Adj z)).card := fun z hz => by
    have hsub : A.filter (G.Adj z) ⊆ (A \ B).filter (G.Adj z) := fun x hx => by
      obtain ⟨hxA, hzx⟩ := mem_filter.mp hx
      have hxB : x ∉ B := fun hxb => hnon hz ((hsecond hxb).2 z (hR hz) hzx.symm)
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxA, hxB⟩, hzx⟩
    exact (mem_filter.mp hz).2.2.trans (card_le_card hsub)
  have hone : ∀ x ∈ A \ B, (R.filter (G.Adj x)).card ≤ 1 := fun x hx =>
    card_le_one.mpr fun a ha b hb =>
      (hfirst (mem_sdiff.mp hx).1).2.2 a (hR (mem_filter.mp ha).1) b (hR (mem_filter.mp hb).1)
        (mem_filter.mp ha).2 (mem_filter.mp hb).2
        (hnon (mem_filter.mp ha).1) (hnon (mem_filter.mp hb).1)
  have hcharge : 2 * R.card ≤ (A \ B).card := by
    calc 2 * R.card = ∑ _ ∈ R, 2 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ z ∈ R, ((A \ B).filter (G.Adj z)).card := sum_le_sum htwo
      _ = ∑ x ∈ A \ B, (R.filter (G.Adj x)).card := transpose_edges G R (A \ B)
      _ ≤ ∑ _ ∈ A \ B, 1 := sum_le_sum hone
      _ = (A \ B).card := (card_eq_sum_ones _).symm
  have hpartition : K.card + R.card = (S.erase y).card := card_sdiff_add_card_eq_card hR
  have hcharges := card_sdiff_add_card_eq_card hBA
  have herase := card_erase_add_one hy
  omega

private lemma weighted_bound_universal {h : ℕ} (hh : 2 ≤ h) (h4 : G.CliqueFree 4)
    (hd : ∀ u, (univ.filter (G.Adj u)).card < h)
    (hcap : ∀ U, Free G U → U.card ≤ h - 1) (v : Fin n) :
    4 * n + (univ.filter (G.Adj v)).card +
      (∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card) ≤
      h * h + 3 * h := by
  let N := univ.filter (G.Adj v)
  by_cases hT0 : ∑ y ∈ N, (N.filter (G.Adj y)).card = 0
  · rw [show ∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card = 0 from hT0]
    have h4n := induced_charge_universal hh h4 hd hcap
    have hdv := hd v
    omega
  · let family := (univ : Finset (Finset (Fin n))).filter (fun S => N ⊆ S ∧ Free G S)
    have ex : family.Nonempty := ⟨N, mem_filter.mpr ⟨mem_univ _, Subset.rfl, free_neighbors h4 v⟩⟩
    obtain ⟨S, hS, hmax⟩ := exists_max_image family Finset.card ex
    obtain ⟨hvs, hs⟩ := (mem_filter.mp hS).2
    have hm : ∀ x ∉ S, ¬ Free G (insert x S) := fun x hx hi => by
      have hle := hmax (insert x S) (mem_filter.mpr ⟨mem_univ _, hvs.trans (subset_insert x S), hi⟩)
      rw [card_insert_of_notMem hx] at hle; omega
    have hv : v ∉ S := fun hvS => by
      have hzero : ∀ y ∈ N, (N.filter (G.Adj y)).card = 0 := fun y hy =>
        card_eq_zero.mpr (eq_empty_of_forall_notMem fun z hz => by
          obtain ⟨hzN, hyz⟩ := mem_filter.mp hz
          exact hs v hvS y (hvs hy) z (hvs hzN) ⟨(mem_filter.mp hy).2, (mem_filter.mp hzN).2, hyz⟩)
      exact hT0 (sum_eq_zero hzero)
    have hdg : (∑ x ∈ univ \ S, (S.filter (G.Adj x)).card) +
        (∑ y ∈ S, (S.filter (G.Adj y)).card) ≤ (h - 1) * S.card := by
      rw [transpose_edges, ← sum_add_distrib]
      have hcol : ∀ y ∈ S, ((univ \ S).filter (G.Adj y)).card + (S.filter (G.Adj y)).card ≤ h - 1 := by
        intro y _
        have hsub : (univ \ S).filter (G.Adj y) ⊆ (univ.filter (G.Adj y)) \ (S.filter (G.Adj y)) := by
          intro z hz
          obtain ⟨hzS, hyz⟩ := mem_filter.mp hz
          obtain ⟨hzu, hzs⟩ := mem_sdiff.mp hzS
          exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hzu, hyz⟩, fun hzt => hzs (mem_filter.mp hzt).1⟩
        have hsum := Nat.add_le_add_right (card_le_card hsub) (S.filter (G.Adj y)).card
        rw [card_sdiff_add_card_eq_card (filter_subset_filter (G.Adj y) (subset_univ S))] at hsum
        have := hd y; omega
      calc _ ≤ ∑ _y ∈ S, (h - 1) := sum_le_sum hcol
        _ = (h - 1) * S.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    have hcol : (∑ x ∈ univ \ S, (S.filter (FirstCharge G S x)).card) +
        (∑ x ∈ univ \ S, (S.filter (SecondCharge G S x)).card) +
        S.card * (2 * S.card) ≤ S.card * (2 * h) := by
      rw [transpose_count (univ \ S) S (FirstCharge G S),
          transpose_count (univ \ S) S (SecondCharge G S)]
      have hc := sum_le_sum (s := S) (fun y hy => column_bound_gen (by omega) h4 hcap hs hy)
      rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, sum_const, smul_eq_mul] at hc
      exact hc
    have hrow : 8 * (univ \ S).card + 2 * N.card ≤
        2 * (∑ x ∈ univ \ S, (S.filter (G.Adj x)).card) +
        (∑ x ∈ univ \ S, (S.filter (FirstCharge G S x)).card) +
        (∑ x ∈ univ \ S, (S.filter (SecondCharge G S x)).card) + 8 := by
      let A := univ \ S
      let f (x : Fin n) := 2 * (S.filter (G.Adj x)).card +
        (S.filter (FirstCharge G S x)).card + (S.filter (SecondCharge G S x)).card
      have hvA : v ∈ A := mem_sdiff.mpr ⟨mem_univ _, hv⟩
      have hrest : 8 * (A.erase v).card ≤ ∑ x ∈ A.erase v, f x := by
        calc 8 * (A.erase v).card = ∑ _ ∈ A.erase v, 8 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
          _ ≤ ∑ x ∈ A.erase v, f x := sum_le_sum fun x hx =>
                row_bound h4 hs hm (mem_sdiff.mp (mem_of_mem_erase hx)).2
      have hsub : N ⊆ S.filter (G.Adj v) := fun _ hy => mem_filter.mpr ⟨hvs hy, (mem_filter.mp hy).2⟩
      have hcenter : 2 * N.card ≤ f v := by have := card_le_card hsub; dsimp only [f]; omega
      have htotal := Nat.add_le_add hrest hcenter
      rw [sum_erase_add A f hvA] at htotal
      have hsize := card_erase_add_one hvA
      dsimp only [A, f] at htotal hsize
      rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum] at htotal
      omega
    have hlink : (∑ y ∈ N, (N.filter (G.Adj y)).card) ≤ ∑ y ∈ S, (S.filter (G.Adj y)).card := by
      calc _ ≤ ∑ y ∈ N, (S.filter (G.Adj y)).card :=
            sum_le_sum fun y _ => card_le_card (filter_subset_filter (G.Adj y) hvs)
        _ ≤ ∑ y ∈ S, (S.filter (G.Adj y)).card :=
            sum_le_sum_of_subset_of_nonneg hvs (fun _ _ _ => Nat.zero_le _)
    have hsize := card_sdiff_add_card_eq_card (subset_univ S)
    rw [card_univ, Fintype.card_fin] at hsize
    have hScap := hcap S hs
    have hquad : (4 * h + 6) * S.card + 8 ≤ S.card * (2 * S.card) + (2 * h * h + 6 * h) := by
      have h1 : S.card ≤ h - 1 := hScap
      zify [hh, show 1 ≤ h by omega] at h1 ⊢
      nlinarith
    zify [hh, show 1 ≤ h by omega] at hdg hcol hrow hlink hsize hquad ⊢
    nlinarith

private lemma isolated_no_firstCharge {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hs : Free G S) (hm : ∀ x ∉ S, ¬ Free G (insert x S))
    {x y : Fin n} (hx : x ∉ S) (hy0 : (S.filter (G.Adj y)).card = 0) :
    ¬ FirstCharge G S x y := by
  intro hfc
  obtain ⟨a, ha, b, hb, hxa, hxb, hab⟩ := blocking_edge hs hm hx
  by_cases hay : a = y
  · subst hay
    have hmem : b ∈ S.filter (G.Adj a) := mem_filter.mpr ⟨hb, hab⟩
    exact absurd (card_pos.mpr ⟨b, hmem⟩) (by omega)
  · by_cases hby : b = y
    · subst hby
      have hmem : a ∈ S.filter (G.Adj b) := mem_filter.mpr ⟨ha, hab.symm⟩
      exact absurd (card_pos.mpr ⟨a, hmem⟩) (by omega)
    · exact hfc.2.1 a (mem_erase.mpr ⟨hay, ha⟩) b (mem_erase.mpr ⟨hby, hb⟩) hxa hxb hab

/- Sharpened universal local-triangle bound: 4 * n + T(v) ≤ (h + 1)^2 -/
private lemma weighted_bound_tight {h : ℕ} {G : SimpleGraph (Fin n)} (hh : 2 ≤ h)
    (h4 : G.CliqueFree 4) (hd : ∀ u, (univ.filter (G.Adj u)).card < h)
    (hcap : ∀ U, Free G U → U.card ≤ h - 1) (v : Fin n) :
    4 * n + (∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card) ≤
      (h + 1) * (h + 1) := by
  let N := univ.filter (G.Adj v)
  let T := ∑ y ∈ N, (N.filter (G.Adj y)).card
  change 4 * n + T ≤ (h + 1) * (h + 1)
  by_cases hT0 : T = 0
  · have h4n := induced_charge_universal (by omega) h4 hd hcap
    nlinarith
  · let family := (univ : Finset (Finset (Fin n))).filter (fun S => N ⊆ S ∧ Free G S)
    have ex : family.Nonempty := ⟨N, mem_filter.mpr ⟨mem_univ _, Subset.rfl, free_neighbors h4 v⟩⟩
    obtain ⟨S, hS, hmax⟩ := exists_max_image family Finset.card ex
    obtain ⟨hvs, hs⟩ := (mem_filter.mp hS).2
    have hm : ∀ x ∉ S, ¬ Free G (insert x S) := fun x hx hi => by
      have hle := hmax (insert x S) (mem_filter.mpr ⟨mem_univ _, hvs.trans (subset_insert x S), hi⟩)
      rw [card_insert_of_notMem hx] at hle; omega
    have hv : v ∉ S := by
      intro hvS
      have hzero : ∀ y ∈ N, (N.filter (G.Adj y)).card = 0 := fun y hy => by
        rw [card_eq_zero]; ext z
        simp only [mem_filter, notMem_empty, iff_false, not_and]
        intro hz hyz
        exact hs v hvS y (hvs hy) z (hvs hz) ⟨(mem_filter.mp hy).2, (mem_filter.mp hz).2, hyz⟩
      have : T = 0 := sum_eq_zero hzero
      exact hT0 this
    have hScap := hcap S hs
    have hdeg_split : ∀ y ∈ S,
        ((univ \ S).filter (G.Adj y)).card + (S.filter (G.Adj y)).card ≤ h - 1 := fun y _ => by
      have hsub : (univ \ S).filter (G.Adj y) ⊆ (univ.filter (G.Adj y)) \ (S.filter (G.Adj y)) := by
        intro z hz
        obtain ⟨hzS, hyz⟩ := mem_filter.mp hz
        obtain ⟨hzu, hzs⟩ := mem_sdiff.mp hzS
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hzu, hyz⟩, fun hzt => hzs (mem_filter.mp hzt).1⟩
      have hsum := Nat.add_le_add_right (card_le_card hsub) (S.filter (G.Adj y)).card
      rw [card_sdiff_add_card_eq_card (filter_subset_filter (G.Adj y) (subset_univ S))] at hsum
      have := hd y; omega
    -- Per-column weight w(y) = 2 * d_out(y) + |A(y)| + |B(y)| + 2 * |S|
    let w : Fin n → ℕ := fun y =>
      2 * ((univ \ S).filter (G.Adj y)).card +
      ((univ \ S).filter (fun x => FirstCharge G S x y)).card +
      ((univ \ S).filter (fun x => SecondCharge G S x y)).card + 2 * S.card
    -- On S \ N: w(y) <= 4 * h - 4 (saving 2 per vertex via isolated_no_firstCharge!)
    have hw_out : ∀ y ∈ S \ N, w y ≤ 4 * h - 4 := fun y hy => by
      have hyS : y ∈ S := (mem_sdiff.mp hy).1
      have hds := hdeg_split y hyS
      by_cases hy0 : (S.filter (G.Adj y)).card = 0
      · have hA0 : ((univ \ S).filter (fun x => FirstCharge G S x y)).card = 0 := by
          rw [card_eq_zero]; ext x
          simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro hx
          exact isolated_no_firstCharge hs hm (mem_sdiff.mp hx).2 hy0
        have hB0 : ((univ \ S).filter (fun x => SecondCharge G S x y)).card = 0 := by
          rw [card_eq_zero]; ext x
          simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro hx hsc
          exact isolated_no_firstCharge hs hm (mem_sdiff.mp hx).2 hy0 hsc.1
        dsimp only [w]; omega
      · have hcol := column_bound_gen (by omega) h4 hcap hs hyS
        dsimp only [w]; omega
    -- On N: w(y) + 2 * d_N(y) <= 4 * h - 2
    have hw_in : ∀ y ∈ N, w y + 2 * (N.filter (G.Adj y)).card ≤ 4 * h - 2 := fun y hy => by
      have hyS : y ∈ S := hvs hy
      have hds := hdeg_split y hyS
      have hNS : (N.filter (G.Adj y)).card ≤ (S.filter (G.Adj y)).card :=
        card_le_card (filter_subset_filter (G.Adj y) hvs)
      have hcol := column_bound_gen (by omega) h4 hcap hs hyS
      dsimp only [w]; omega
    have hsum_out : ∑ y ∈ S \ N, w y ≤ (S \ N).card * (4 * h - 4) := by
      calc ∑ y ∈ S \ N, w y ≤ ∑ _y ∈ S \ N, (4 * h - 4) := sum_le_sum hw_out
        _ = (S \ N).card * (4 * h - 4) := by rw [sum_const, smul_eq_mul]
    have hsum_in : (∑ y ∈ N, w y) + 2 * T ≤ N.card * (4 * h - 2) := by
      have h1 := sum_le_sum hw_in
      rw [sum_add_distrib, ← Finset.mul_sum, sum_const, smul_eq_mul] at h1
      exact h1
    have hsum_S : (∑ y ∈ S, w y) + 2 * T ≤ S.card * (4 * h - 4) + 2 * N.card := by
      have hpart := sum_sdiff hvs (f := w)
      have hcard := card_sdiff_add_card_eq_card hvs
      have hadd := Nat.add_le_add hsum_out hsum_in
      rw [← add_assoc, hpart] at hadd
      have hrhs : (S \ N).card * (4 * h - 4) + N.card * (4 * h - 2) =
          S.card * (4 * h - 4) + 2 * N.card := by
        have h44 : 4 ≤ 4 * h := by omega
        have h42 : 2 ≤ 4 * h := by omega
        zify [h44, h42] at hcard ⊢; nlinarith
      omega
    have hsum_w_eq : ∑ y ∈ S, w y =
        2 * (∑ x ∈ univ \ S, (S.filter (G.Adj x)).card) +
        (∑ x ∈ univ \ S, (S.filter (FirstCharge G S x)).card) +
        (∑ x ∈ univ \ S, (S.filter (SecondCharge G S x)).card) +
        S.card * (2 * S.card) := by
      dsimp only [w]
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← Finset.mul_sum,
          sum_const, smul_eq_mul, transpose_edges G (univ \ S) S,
          transpose_count (univ \ S) S (FirstCharge G S),
          transpose_count (univ \ S) S (SecondCharge G S)]
    have hrow : 8 * (univ \ S).card + 2 * N.card ≤
        2 * (∑ x ∈ univ \ S, (S.filter (G.Adj x)).card) +
        (∑ x ∈ univ \ S, (S.filter (FirstCharge G S x)).card) +
        (∑ x ∈ univ \ S, (S.filter (SecondCharge G S x)).card) + 8 := by
      let A := univ \ S
      let f (x : Fin n) := 2 * (S.filter (G.Adj x)).card +
        (S.filter (FirstCharge G S x)).card + (S.filter (SecondCharge G S x)).card
      have hvA : v ∈ A := mem_sdiff.mpr ⟨mem_univ _, hv⟩
      have hrest : 8 * (A.erase v).card ≤ ∑ x ∈ A.erase v, f x := by
        calc 8 * (A.erase v).card = ∑ _ ∈ A.erase v, 8 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
          _ ≤ ∑ x ∈ A.erase v, f x := sum_le_sum fun x hx =>
                row_bound h4 hs hm (mem_sdiff.mp (mem_of_mem_erase hx)).2
      have hsub : N ⊆ S.filter (G.Adj v) := fun _ hy => mem_filter.mpr ⟨hvs hy, (mem_filter.mp hy).2⟩
      have hcenter : 2 * N.card ≤ f v := by have := card_le_card hsub; dsimp only [f]; omega
      have htotal := Nat.add_le_add hrest hcenter
      rw [sum_erase_add A f hvA] at htotal
      have hsize := card_erase_add_one hvA
      dsimp only [A, f] at htotal hsize
      rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum] at htotal
      omega
    have hsize := card_sdiff_add_card_eq_card (subset_univ S)
    rw [card_univ, Fintype.card_fin] at hsize
    rw [hsum_w_eq] at hsum_S
    have h44 : 4 ≤ 4 * h := by omega
    have h1h : 1 ≤ h := by omega
    zify [h44, h1h] at hScap hsum_S hrow hsize ⊢
    nlinarith


private lemma six_mul_choose_three (m : ℕ) : 6 * m.choose 3 = m * (m - 1) * (m - 2) := by
  calc 6 * m.choose 3 = 2 * (m.choose (2 + 1) * (2 + 1)) := by ring
    _ = m.choose (1 + 1) * (1 + 1) * (m - 2) := by rw [Nat.choose_succ_right_eq]; ring
    _ = _ := by rw [Nat.choose_succ_right_eq, Nat.choose_one_right]

private lemma exists_vertex_link_ge {G : SimpleGraph (Fin n)} (tri_lb : ℕ)
    (hcount : tri_lb * n < 3 * (G.cliqueFinset 3).card) :
    ∃ v : Fin n, 2 * (tri_lb + 1) ≤
      ∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card := by
  have hex : ∃ v : Fin n, tri_lb + 1 ≤ ((G.cliqueFinset 3).filter (fun K => v ∈ K)).card := by
    by_contra! h
    have hsum : 3 * (G.cliqueFinset 3).card ≤ tri_lb * n := by
      calc 3 * (G.cliqueFinset 3).card
          = ∑ K ∈ G.cliqueFinset 3, (univ.filter (fun v => v ∈ K)).card := by
            have pt (K) (hK : K ∈ G.cliqueFinset 3) : (univ.filter (fun v => v ∈ K)).card = 3 := by
              have he : univ.filter (fun v => v ∈ K) = K := by ext; simp
              rw [he]; exact (mem_cliqueFinset_iff.mp hK).card_eq
            rw [sum_congr rfl pt]; simp [Nat.mul_comm]
        _ = ∑ v : Fin n, ((G.cliqueFinset 3).filter (fun K => v ∈ K)).card := by
            simp only [Finset.card_eq_sum_ones, Finset.sum_filter]; exact Finset.sum_comm
        _ ≤ ∑ _v : Fin n, tri_lb := sum_le_sum fun v _ => Nat.le_of_lt_succ (h v)
        _ = tri_lb * n := by simp [Nat.mul_comm]
    omega
  obtain ⟨v, hv⟩ := hex
  refine ⟨v, ?_⟩
  let T := (G.cliqueFinset 3).filter (fun K => v ∈ K)
  let N := univ.filter (G.Adj v)
  have link (K) (hK : K ∈ T) : (N.filter (fun u => u ∈ K)).card = 2 := by
    obtain ⟨hc, hvK⟩ := mem_filter.mp hK
    have hk := mem_cliqueFinset_iff.mp hc
    have he : N.filter (fun u => u ∈ K) = K.erase v := by
      ext y; simp only [N, mem_filter, mem_univ, true_and, mem_erase]
      exact ⟨fun h => ⟨h.1.ne.symm, h.2⟩, fun h => ⟨hk.isClique hvK h.2 h.1.symm, h.2⟩⟩
    rw [he, card_erase_of_mem hvK, hk.card_eq]
  have upper (y) (hy : y ∈ N) : (T.filter (fun K => y ∈ K)).card ≤ (N.filter (G.Adj y)).card := by
    have hne := (mem_filter.mp hy).2.ne
    apply le_trans _ (card_image_le (s := N.filter (G.Adj y)) (f := fun z => ({v, y, z} : Finset (Fin n))))
    apply card_le_card
    intro K hK
    obtain ⟨ht, hyK⟩ := mem_filter.mp hK
    obtain ⟨hc, hvK⟩ := mem_filter.mp ht
    have hk := mem_cliqueFinset_iff.mp hc
    have hlt : ({v, y} : Finset (Fin n)).card < K.card := by rw [card_pair hne, hk.card_eq]; decide
    obtain ⟨z, hz, hz'⟩ := exists_mem_notMem_of_card_lt_card hlt
    simp only [mem_insert, mem_singleton, not_or] at hz'
    refine mem_image.mpr ⟨z, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      hk.isClique hvK hz (Ne.symm hz'.1)⟩, hk.isClique hyK hz (Ne.symm hz'.2)⟩, ?_⟩
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff, hvK, hyK, hz]
    · rw [hk.card_eq, card_insert_of_notMem, card_pair (Ne.symm hz'.2)]
      simp [hne, Ne.symm hz'.1]
  calc 2 * (tri_lb + 1) ≤ 2 * T.card := Nat.mul_le_mul_left 2 hv
    _ = ∑ K ∈ T, (N.filter (fun y => y ∈ K)).card := by rw [sum_congr rfl link]; simp [Nat.mul_comm]
    _ = ∑ y ∈ N, (T.filter (fun K => y ∈ K)).card := by
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter]; exact Finset.sum_comm
    _ ≤ _ := sum_le_sum upper


private lemma transversal_of_free_subset {n : ℕ} {G : SimpleGraph (Fin n)} {T : Finset (Fin n)}
    (hf : Free G T)
    (hlone : ∀ a ∈ T, ∀ b ∈ T, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b) :
    cliqueTransversalNumber G ≤ n - T.card := by
  have ht : G.IsCliqueTransversal Tᶜ := by
    intro K hK
    obtain ⟨hm, hk⟩ := hK
    by_contra hn
    have sub : K ⊆ T := fun x hx => by
      by_contra he; exact hn ⟨x, hx, mem_compl.mpr he⟩
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hk
    have ab : G.Adj a b := hm.prop ha hb hab
    obtain ⟨z, hza, hzb⟩ := hlone a (sub ha) b (sub hb) ab
    have hcl : G.IsClique (↑(insert z K) : Set (Fin n)) := by
      rw [coe_insert]
      apply IsClique.insert hm.prop
      intro x hx _
      by_cases hax : a = x
      · exact hax ▸ hza
      by_cases hbx : b = x
      · exact hbx ▸ hzb
      exact (hf a (sub ha) b (sub hb) x (sub hx)
        ⟨ab, hm.prop ha hx hax, hm.prop hb hx hbx⟩).elim
    have hz : z ∈ K := hm.le_of_ge hcl (subset_insert z K) (mem_insert_self z K)
    exact hf z (sub hz) a (sub ha) b (sub hb) ⟨hza, hzb, ab⟩
  refine Nat.sInf_le ⟨Tᶜ, ht, ?_⟩
  simp [card_compl]

/- Universal cover transfer -/
private lemma cover_transfer_universal {n h : ℕ} {G : SimpleGraph (Fin n)} (hh : 2 ≤ h)
    (h4 : G.CliqueFree 4) (hdeg : ∀ v, (univ.filter (G.Adj v)).card < h)
    (hfail : ¬ cliqueTransversalNumber G ≤ n - h)
    (C : Finset (Fin n))
    (hC : ∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) :
    4 * (n - C.card) ≤ h * h + h + 2 ∧
    ∀ v ∉ C, 4 * (n - C.card) +
      (∑ y ∈ Cᶜ.filter (G.Adj v), ((Cᶜ.filter (G.Adj v)).filter (G.Adj y)).card) ≤
      (h + 1) * (h + 1) := by
  let m := n - C.card
  have hcard_compl : Fintype.card {x : Fin n // x ∉ C} = m := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  let e : Fin m ≃ {x : Fin n // x ∉ C} := (Fintype.equivFinOfCardEq hcard_compl).symm
  let emb : Fin m ↪ Fin n := ⟨fun i => (e i).val, fun i j hij => e.injective (Subtype.ext hij)⟩
  let G' : SimpleGraph (Fin m) := G.comap emb
  have hG'_4 : G'.CliqueFree 4 := by
    intro s hs
    apply h4 (s.map emb)
    refine ⟨?_, by rw [card_map, hs.2]⟩
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    exact hs.1 ha hb (fun h => hxy (congrArg emb h))
  have hG'_deg : ∀ v : Fin m, (univ.filter (G'.Adj v)).card < h := by
    intro v
    have hmap : (univ.filter (G'.Adj v)).map emb ⊆ univ.filter (G.Adj (emb v)) := by
      intro y hy
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hy
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩
    have hle := card_le_card hmap
    rw [card_map] at hle
    exact lt_of_le_of_lt hle (hdeg (emb v))
  have hG'_cap : ∀ U : Finset (Fin m), Free G' U → U.card ≤ h - 1 := by
    intro U hU
    have hfree : Free G (U.map emb) := by
      intro a ha b hb c hc ⟨hab, hac, hbc⟩
      obtain ⟨a', ha', rfl⟩ := mem_map.mp ha
      obtain ⟨b', hb', rfl⟩ := mem_map.mp hb
      obtain ⟨c', hc', rfl⟩ := mem_map.mp hc
      exact hU a' ha' b' hb' c' hc' ⟨hab, hac, hbc⟩
    have hlone : ∀ a ∈ U.map emb, ∀ b ∈ U.map emb, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b := by
      intro a ha b hb hab
      obtain ⟨a', _, rfl⟩ := mem_map.mp ha
      obtain ⟨b', _, rfl⟩ := mem_map.mp hb
      by_contra hno
      rcases hC (emb a') (emb b') hab hno with haC | hbC
      · exact (e a').property haC
      · exact (e b').property hbC
    have htr := transversal_of_free_subset hfree hlone
    rw [card_map] at htr
    omega
  refine ⟨induced_charge_universal (by omega) hG'_4 hG'_deg hG'_cap, fun v hvC => ?_⟩
  let iv : Fin m := e.symm ⟨v, hvC⟩
  have hiv : emb iv = v := by change (e (e.symm ⟨v, hvC⟩)).val = v; simp
  have hwb := weighted_bound_tight hh hG'_4 hG'_deg hG'_cap iv
  have hmap_N : (univ.filter (G'.Adj iv)).map emb = Cᶜ.filter (G.Adj v) := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, mem_compl]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨(e i).property, ?_⟩
      simpa [G', hiv] using hi
    · rintro ⟨hxC, hvx⟩
      refine ⟨e.symm ⟨x, hxC⟩, ?_, ?_⟩
      · show G.Adj (emb iv) (emb (e.symm ⟨x, hxC⟩))
        have hx' : emb (e.symm ⟨x, hxC⟩) = x := by change (e (e.symm ⟨x, hxC⟩)).val = x; simp
        rwa [hiv, hx']
      · change (e (e.symm ⟨x, hxC⟩)).val = x; simp
  have hT_eq : ∑ y ∈ univ.filter (G'.Adj iv), ((univ.filter (G'.Adj iv)).filter (G'.Adj y)).card =
      ∑ y ∈ Cᶜ.filter (G.Adj v), ((Cᶜ.filter (G.Adj v)).filter (G.Adj y)).card := by
    rw [← hmap_N, Finset.sum_map]
    refine sum_congr rfl fun y _ => ?_
    have hsub_map : ((univ.filter (G'.Adj iv)).filter (G'.Adj y)).map emb =
        ((univ.filter (G'.Adj iv)).map emb).filter (G.Adj (emb y)) := by
      ext z
      simp only [mem_map, mem_filter]
      constructor
      · rintro ⟨u, ⟨hu, hyu⟩, rfl⟩
        exact ⟨⟨u, hu, rfl⟩, hyu⟩
      · rintro ⟨⟨u, hu, rfl⟩, hyu⟩
        exact ⟨u, ⟨hu, hyu⟩, rfl⟩
    rw [← card_map emb, hsub_map]
  have hwb' : 4 * m + ∑ y ∈ univ.filter (G'.Adj iv),
      ((univ.filter (G'.Adj iv)).filter (G'.Adj y)).card ≤ (h + 1) * (h + 1) := by
    convert hwb
  rw [hT_eq] at hwb'
  exact hwb'

private lemma cover_kns_close {n h m0 t0 tri_lb m_min : ℕ} {G : SimpleGraph (Fin n)}
    (hh : 2 ≤ h)
    (h4 : G.CliqueFree 4) (hdeg : ∀ v, (univ.filter (G.Adj v)).card < h)
    (hfail : ¬ cliqueTransversalNumber G ≤ n - h)
    (C : Finset (Fin n))
    (hC : ∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C)
    (hkns : ∀ m0' t0', 3 ≤ m0' → m0' ≤ n - C.card →
      (∀ t, 20 * m0' ≤ 27 * (h - 1) + 6 * t → t0' ≤ t) →
      t0' * (n - C.card).choose 3 ≤
        m0'.choose 3 * ((G.cliqueFinset 3).filter fun T => Disjoint T C).card)
    (hm0_3 : 3 ≤ m0) (hm0_le : m0 ≤ m_min)
    (ht0_ok : ∀ t, 20 * m0 ≤ 27 * (h - 1) + 6 * t → t0 ≤ t)
    (hnum : 2 * m0.choose 3 * tri_lb < t0 * (m_min - 1) * (m_min - 2))
    (hcontra : (h + 1) * (h + 1) < 4 * m_min + 2 * (tri_lb + 1)) :
    n - (m_min - 1) ≤ C.card := by
  by_contra! hlt
  let m := n - C.card
  have hm_ge : m_min ≤ m := by omega
  have hcard_compl : Fintype.card {x : Fin n // x ∉ C} = m := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  let e : Fin m ≃ {x : Fin n // x ∉ C} := (Fintype.equivFinOfCardEq hcard_compl).symm
  let emb : Fin m ↪ Fin n := ⟨fun i => (e i).val, fun i j hij => e.injective (Subtype.ext hij)⟩
  let G' : SimpleGraph (Fin m) := G.comap emb
  have hG'_4 : G'.CliqueFree 4 := by
    intro s hs
    apply h4 (s.map emb)
    refine ⟨?_, by rw [card_map, hs.2]⟩
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    exact hs.1 ha hb (fun h => hxy (congrArg emb h))
  have hG'_deg : ∀ v : Fin m, (univ.filter (G'.Adj v)).card < h := by
    intro v
    have hmap : (univ.filter (G'.Adj v)).map emb ⊆ univ.filter (G.Adj (emb v)) := by
      intro y hy
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hy
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩
    have hle := card_le_card hmap
    rw [card_map] at hle
    exact lt_of_le_of_lt hle (hdeg (emb v))
  have hG'_cap : ∀ U : Finset (Fin m), Free G' U → U.card ≤ h - 1 := by
    intro U hU
    have hfree : Free G (U.map emb) := by
      intro a ha b hb c hc ⟨hab, hac, hbc⟩
      obtain ⟨a', ha', rfl⟩ := mem_map.mp ha
      obtain ⟨b', hb', rfl⟩ := mem_map.mp hb
      obtain ⟨c', hc', rfl⟩ := mem_map.mp hc
      exact hU a' ha' b' hb' c' hc' ⟨hab, hac, hbc⟩
    have hlone : ∀ a ∈ U.map emb, ∀ b ∈ U.map emb, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b := by
      intro a ha b hb hab
      obtain ⟨a', _, rfl⟩ := mem_map.mp ha
      obtain ⟨b', _, rfl⟩ := mem_map.mp hb
      by_contra hno
      rcases hC (emb a') (emb b') hab hno with haC | hbC
      · exact (e a').property haC
      · exact (e b').property hbC
    have htr := transversal_of_free_subset hfree hlone
    rw [card_map] at htr
    omega
  have htri_eq : (G'.cliqueFinset 3).card = ((G.cliqueFinset 3).filter fun T => Disjoint T C).card := by
    apply Finset.card_bij (fun T _ => T.map emb)
    · intro T hT
      rw [mem_cliqueFinset_iff] at hT
      rw [mem_filter, mem_cliqueFinset_iff]
      refine ⟨⟨?_, by rw [card_map, hT.2]⟩, ?_⟩
      · intro x hx y hy hxy
        obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
        obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
        exact hT.1 ha hb (fun h => hxy (congrArg emb h))
      · rw [Finset.disjoint_left]
        intro x hx hxC
        obtain ⟨a, _, rfl⟩ := mem_map.mp hx
        exact (e a).property hxC
    · intro T1 _ T2 _ hEq
      ext a
      have := congrArg (fun S => emb a ∈ S) hEq
      simpa [mem_map] using this
    · intro T hT
      obtain ⟨hTcl, hTdisj⟩ := mem_filter.mp hT
      rw [mem_cliqueFinset_iff] at hTcl
      have hnotC : ∀ x ∈ T, x ∉ C := fun x hx hxC => (Finset.disjoint_left.mp hTdisj) hx hxC
      let T' : Finset (Fin m) := univ.filter (fun i => emb i ∈ T)
      have hmap_eq : T'.map emb = T := by
        ext x
        simp only [T', mem_map, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hx
          refine ⟨e.symm ⟨x, hnotC x hx⟩, ?_, ?_⟩
          · change (e (e.symm ⟨x, hnotC x hx⟩)).val ∈ T; simpa using hx
          · change (e (e.symm ⟨x, hnotC x hx⟩)).val = x; simp
      refine ⟨T', ?_, hmap_eq⟩
      rw [mem_cliqueFinset_iff]
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        exact hTcl.1 (mem_filter.mp ha).2 (mem_filter.mp hb).2 (fun h => hab (emb.injective h))
      · have := congrArg Finset.card hmap_eq
        rw [card_map, hTcl.2] at this
        exact this
  have hl := hkns m0 t0 hm0_3 (by omega) ht0_ok
  rw [← htri_eq] at hl
  have hsix := six_mul_choose_three m
  have hlow : m * (m_min - 1) * (m_min - 2) ≤ 6 * m.choose 3 := by
    rw [hsix]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left m (by omega)) (by omega)
  have htri : tri_lb * m < 3 * (G'.cliqueFinset 3).card := by
    have hm_pos : 0 < m := by omega
    have hmul : 2 * m0.choose 3 * (tri_lb * m) < 2 * m0.choose 3 * (3 * (G'.cliqueFinset 3).card) := by
      have h1 : t0 * (m * (m_min - 1) * (m_min - 2)) ≤ 6 * m0.choose 3 * (G'.cliqueFinset 3).card := by
        calc t0 * (m * (m_min - 1) * (m_min - 2))
            ≤ t0 * (6 * m.choose 3) := Nat.mul_le_mul_left t0 hlow
          _ = 6 * (t0 * m.choose 3) := by ring
          _ ≤ 6 * (m0.choose 3 * (G'.cliqueFinset 3).card) := Nat.mul_le_mul_left 6 hl
          _ = 6 * m0.choose 3 * (G'.cliqueFinset 3).card := by ring
      have h2 : 2 * m0.choose 3 * tri_lb * m < t0 * (m_min - 1) * (m_min - 2) * m :=
        Nat.mul_lt_mul_of_pos_right hnum hm_pos
      linarith
    exact Nat.lt_of_mul_lt_mul_left hmul
  obtain ⟨v, hv⟩ := exists_vertex_link_ge tri_lb htri
  have hwb := weighted_bound_tight hh hG'_4 hG'_deg hG'_cap v
  let T := ∑ y ∈ univ.filter (G'.Adj v), ((univ.filter (G'.Adj v)).filter (G'.Adj y)).card
  have hT_ge : 2 * (tri_lb + 1) ≤ T := by convert hv
  have hwb' : 4 * m + T ≤ (h + 1) * (h + 1) := by convert hwb
  omega

end LocalTriangleUniv

end

open Finset SimpleGraph
open scoped Classical

/-- Lower 34 orders `99 ≤ n ≤ 132` of lone-edge `K_4`-free `Erdos151.H n = 18`, carrying the
tightened cover bound `n - 80 ≤ C.card`, KNS, and the transferred `G[Cᶜ]` local-triangle bound `≤ 361`. -/
def H1 : Prop :=
  ∀ (n : ℕ), Erdos151.H n = 18 → 99 ≤ n → n ≤ 132 → ∀ (G : SimpleGraph (Fin n)),
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < 18) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∃ u v, G.Adj u v ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z v) →
    (∀ x y, G.Adj x y → ∀ S : Finset (Fin n),
      (∀ u ∈ S, (G.Adj x u ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w u) ∨
                (G.Adj y u ∧ ¬ ∃ w, G.Adj w y ∧ G.Adj w u)) →
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ w, G.Adj w a ∧ G.Adj w b) →
      S.card + (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card < 18) →
    (¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (Erdos151.H (n - 1) = 18 → ∀ v, ¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
        G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ C : Finset (Fin n),
      (∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) →
      n - 80 ≤ C.card ∧
      (∀ m0 t0, 3 ≤ m0 → m0 ≤ n - C.card →
        (∀ t, 20 * m0 ≤ 27 * 17 + 6 * t → t0 ≤ t) →
        t0 * (n - C.card).choose 3 ≤
          m0.choose 3 * ((G.cliqueFinset 3).filter fun T => Disjoint T C).card) ∧
      (∀ v ∉ C, 4 * (n - C.card) +
        (∑ y ∈ Cᶜ.filter (G.Adj v), ((Cᶜ.filter (G.Adj v)).filter (G.Adj y)).card) ≤ 361)) →
    cliqueTransversalNumber G ≤ n - 18

/-- Top surviving order `n = 133` of lone-edge `K_4`-free `Erdos151.H 133 = 18`, carrying `53 ≤ C.card`,
KNS, and the transferred `G[Cᶜ]` local-triangle bound `≤ 361`. -/
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 133)),
    Erdos151.H 133 = 18 →
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < 18) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∃ u v, G.Adj u v ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z v) →
    (∀ x y, G.Adj x y → ∀ S : Finset (Fin 133),
      (∀ u ∈ S, (G.Adj x u ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w u) ∨
                (G.Adj y u ∧ ¬ ∃ w, G.Adj w y ∧ G.Adj w u)) →
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ w, G.Adj w a ∧ G.Adj w b) →
      S.card + (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card < 18) →
    (¬ ∃ R : SimpleGraph (Fin 133), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (Erdos151.H 132 = 18 → ∀ v, ¬ ∃ R : SimpleGraph (Fin 133), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
        G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ C : Finset (Fin 133),
      (∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) →
      53 ≤ C.card ∧
      (∀ m0 t0, 3 ≤ m0 → m0 ≤ 133 - C.card →
        (∀ t, 20 * m0 ≤ 27 * 17 + 6 * t → t0 ≤ t) →
        t0 * (133 - C.card).choose 3 ≤
          m0.choose 3 * ((G.cliqueFinset 3).filter fun T => Disjoint T C).card) ∧
      (∀ v ∉ C, 4 * (133 - C.card) +
        (∑ y ∈ Cᶜ.filter (G.Adj v), ((Cᶜ.filter (G.Adj v)).filter (G.Adj y)).card) ≤ 361)) →
    cliqueTransversalNumber G ≤ 133 - 18

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro hlo h133 n hH h99 h133le G h4 hdeg hcod hHasLone hbip hfolk htau2 hcov
  by_contra hfail
  have hcov' : ∀ C : Finset (Fin n),
      (∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) →
      n - 80 ≤ C.card ∧
      (∀ m0 t0, 3 ≤ m0 → m0 ≤ n - C.card →
        (∀ t, 20 * m0 ≤ 27 * 17 + 6 * t → t0 ≤ t) →
        t0 * (n - C.card).choose 3 ≤
          m0.choose 3 * ((G.cliqueFinset 3).filter fun T => Disjoint T C).card) ∧
      (∀ v ∉ C, 4 * (n - C.card) +
        (∑ y ∈ Cᶜ.filter (G.Adj v), ((Cᶜ.filter (G.Adj v)).filter (G.Adj y)).card) ≤ 361) := fun C hC => by
    obtain ⟨_, hkns⟩ := hcov C hC
    have h80 := LocalTriangleUniv.cover_kns_close (h := 18) (m0 := 29) (t0 := 21) (tri_lb := 18) (m_min := 81)
      (by decide) h4 hdeg hfail C hC hkns (by decide) (by decide) (fun t ht => by omega) (by decide) (by decide)
    have htr := (LocalTriangleUniv.cover_transfer_universal (h := 18) (by decide) h4 hdeg hfail C hC).2
    exact ⟨h80, hkns, htr⟩
  by_cases hn133 : n = 133
  · subst hn133
    exact hfail (h133 G hH h4 hdeg hcod hHasLone hbip hfolk htau2 hcov')
  · exact hfail (hlo n hH h99 (by omega) G h4 hdeg hcod hHasLone hbip hfolk htau2 hcov')

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
