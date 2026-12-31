import OMAReductions.R_random_cluster_connectivity_positive_correlation_R2_H1_R1_H1_R1
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.NatCard

-- Reduction random-cluster-connectivity-positive-correlation.R2.H1.R1.H1.R1.H2.R1 of step random-cluster-connectivity-positive-correlation.R2.H1.R1.H1.R1.H2
-- Credit: @Magicalliuning.
-- Parent marked-cycle reduction by @iKzN (#403569), sparse layer by @Magicalliuning (#400676),
-- forest and connectivity lemmas by @0thomas (R2, #351913).

/-!
Eliminate all isolated vertices from the marked-cycle sparse layer-1 core
(`R2.H1.R1.H1.R1.H2`) by restricting to the unique active connected component
(forced by the absence of 1-separators). This simplifies:
- `CC H = 1` and `CC K = 1` on `K = insert s(a, b) (insert s(c, d) H)`,
- `H.card = 2 * n - 5`, `K.card = 2 * n - 3`, and `8 ≤ n`,
- minimum degree `≥ 2` on every vertex (including terminals) via bridgelessness,
- exact spanning-tree characterization of `T`: `A.card + 1 = n ∧ CC A = 1 ∧ (K \ A).card + CC (K \ A) = n`,
- guaranteed existence of an internal vertex of degree *exactly 3* (`v ∉ terminals`)
  from the handshaking identity `∑ deg = 2 |H| = 4n - 10`.

Then normalize terminal-overlap symmetries (`a = c`, `a = d`, `b = c`, `b = d`) and
split cleanly into:
- `H1`: connected 3-terminal marked-cycle core (`c = a`, adjacent marked non-edges `s(a, b)` and `s(a, d)`),
- `H2`: connected 4-terminal marked-cycle core (`a, b, c, d` pairwise distinct, disjoint marked non-edges).
-/

namespace OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1_H1_R1_H2_R1

open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open OMA.R_random_cluster_connectivity_positive_correlation_R2 hiding H1 H2 main

/-- Connected 3-terminal marked-cycle core (`c = a`, adjacent marked non-edges
`e = s(a, b)` and `f = s(a, d)`, `CC H = 1`, `H.card + 5 = 2 * n`, `8 ≤ n`,
minimum degree `≥ 2`, and a guaranteed internal degree-3 vertex). -/
def H1 : Prop :=
  ∀ (n : ℕ) (H : Finset (Sym2 (Fin n))) (a b d : Fin n),
      a ≠ b → a ≠ d → b ≠ d →
      s(a, b) ∉ H → s(a, d) ∉ H →
      CC H = 1 →
      H.card + 5 = 2 * n →
      8 ≤ n →
      (∀ u v, s(u, v) ∈ H → u ≠ v ∧ CE u v (H.erase s(u, v))) →
      (∀ v : Fin n, ∃ u w, u ≠ w ∧ s(v, u) ∈ H ∧ s(v, w) ∈ H) →
      (∀ v, v ≠ a → v ≠ b → v ≠ d →
        ∀ u w, u ≠ w → s(v, u) ∈ H → s(v, w) ∈ H →
        ∃ t, t ≠ u ∧ t ≠ w ∧ s(v, t) ∈ H) →
      (∃ v : Fin n, v ≠ a ∧ v ≠ b ∧ v ≠ d ∧
        (univ.filter fun u : Fin n => s(v, u) ∈ H).card = 3) →
      (∀ P ⊂ H, P.Nonempty → CC P + CC (H \ P) < n + 1) →
      (∀ P ⊂ H, 2 ≤ P.card → CE a b (H \ P) → CE a d (H \ P) →
        CC P + CC (H \ P) + 1 < n + 1) →
      (∃ f ∈ H, ∃ U ⊆ H, ¬ CE a b U ∧ ¬ CE a d U ∧
        CE a b (insert f U) ∧ CE a d (insert f U)) →
      (∀ P ⊆ H, 2 ≤ P.card → P.card + 2 + 2 * CC P ≤ 2 * n) →
      let e := s(a, b)
      let f := s(a, d)
      let K := insert e (insert f H)
      let F := fun A : Finset (Sym2 (Fin n)) => A.card + CC A = n
      let T := K.powerset.filter fun A => A.card + 1 = n ∧ CC A = 1 ∧ F (K \ A)
      let U := K.powerset.filter fun A =>
        e ∈ A ∧ f ∈ A ∧ ¬ F A ∧ F (A.erase e) ∧ F (A.erase f) ∧ F (K \ A)
      2 * (T.filter fun A => ¬ (e ∈ A ↔ f ∈ A)).card ≤ T.card + U.card

/-- Connected 4-terminal marked-cycle core (`a, b, c, d` pairwise distinct,
disjoint marked non-edges `e = s(a, b)` and `f = s(c, d)`, `CC H = 1`,
`H.card + 5 = 2 * n`, `8 ≤ n`, minimum degree `≥ 2`, and a guaranteed internal
degree-3 vertex). -/
def H2 : Prop :=
  ∀ (n : ℕ) (H : Finset (Sym2 (Fin n))) (a b c d : Fin n),
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      s(a, b) ∉ H → s(c, d) ∉ H →
      CC H = 1 →
      H.card + 5 = 2 * n →
      8 ≤ n →
      (∀ u v, s(u, v) ∈ H → u ≠ v ∧ CE u v (H.erase s(u, v))) →
      (∀ v : Fin n, ∃ u w, u ≠ w ∧ s(v, u) ∈ H ∧ s(v, w) ∈ H) →
      (∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
        ∀ u w, u ≠ w → s(v, u) ∈ H → s(v, w) ∈ H →
        ∃ t, t ≠ u ∧ t ≠ w ∧ s(v, t) ∈ H) →
      (∃ v : Fin n, v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ v ≠ d ∧
        (univ.filter fun u : Fin n => s(v, u) ∈ H).card = 3) →
      (∀ P ⊂ H, P.Nonempty → CC P + CC (H \ P) < n + 1) →
      (∀ P ⊂ H, 2 ≤ P.card → CE a b (H \ P) → CE c d (H \ P) →
        CC P + CC (H \ P) + 1 < n + 1) →
      (∃ f ∈ H, ∃ U ⊆ H, ¬ CE a b U ∧ ¬ CE c d U ∧
        CE a b (insert f U) ∧ CE c d (insert f U)) →
      (∀ P ⊆ H, 2 ≤ P.card → P.card + 2 + 2 * CC P ≤ 2 * n) →
      let e := s(a, b)
      let f := s(c, d)
      let K := insert e (insert f H)
      let F := fun A : Finset (Sym2 (Fin n)) => A.card + CC A = n
      let T := K.powerset.filter fun A => A.card + 1 = n ∧ CC A = 1 ∧ F (K \ A)
      let U := K.powerset.filter fun A =>
        e ∈ A ∧ f ∈ A ∧ ¬ F A ∧ F (A.erase e) ∧ F (A.erase f) ∧ F (K \ A)
      2 * (T.filter fun A => ¬ (e ∈ A ↔ f ∈ A)).card ≤ T.card + U.card

section Helpers
noncomputable section

private lemma one_of_conn {V : Type*} [Finite V] [Nonempty V] {F : Finset (Sym2 V)}
    (h : ∀ x y : V, CE x y F) : CC F = 1 := by
  let c₀ : (spanningGraph F).ConnectedComponent :=
    (spanningGraph F).connectedComponentMk (Classical.arbitrary V)
  have hsub : ∀ c : (spanningGraph F).ConnectedComponent, c = c₀ := fun c => by
    obtain ⟨x, rfl⟩ := components_onto F c
    exact SimpleGraph.ConnectedComponent.sound (h x (Classical.arbitrary V))
  let : Fintype (spanningGraph F).ConnectedComponent := Fintype.ofFinite _
  rw [componentCount, Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
  exact ⟨c₀, hsub⟩

private lemma cc_disjoint_support {V : Type*} [Finite V]
    {P Q : Finset (Sym2 V)} (S : V → Prop)
    (hP : ∀ x y, s(x, y) ∈ P → S x ∧ S y)
    (hQ : ∀ x y, s(x, y) ∈ Q → ¬ S x ∧ ¬ S y) :
    CC P + CC Q = Nat.card V + CC (P ∪ Q) := by
  have hS_inv : ∀ {x y}, CE x y (P ∪ Q) → (S x ↔ S y) := fun {x y} h =>
    iff_of_eq (walk_const S (fun u v huv => by
      rcases mem_union.mp huv with hp | hq
      · exact propext ⟨fun _ => (hP u v hp).2, fun _ => (hP u v hp).1⟩
      · exact propext ⟨fun hx => ((hQ u v hq).1 hx).elim, fun hy => ((hQ u v hq).2 hy).elim⟩) h)
  have hwalkP : ∀ {u w : V}, (spanningGraph (P ∪ Q)).Walk u w → S u → CE u w P := by
    intro u w p
    induction p with
    | nil => intro _; exact SimpleGraph.Reachable.rfl
    | @cons u v w huv p ih =>
      intro hu
      obtain ⟨hmem, hne⟩ := (SimpleGraph.fromEdgeSet_adj _).mp huv
      have hmemP : s(u, v) ∈ P := by
        rcases mem_union.mp hmem with hp | hq
        · exact hp
        · exact ((hQ u v hq).1 hu).elim
      have hv : S v := (hP u v hmemP).2
      exact (SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨hmemP, hne⟩)).trans (ih hv)
  have hwalkQ : ∀ {u w : V}, (spanningGraph (P ∪ Q)).Walk u w → ¬ S u → CE u w Q := by
    intro u w p
    induction p with
    | nil => intro _; exact SimpleGraph.Reachable.rfl
    | @cons u v w huv p ih =>
      intro hu
      obtain ⟨hmem, hne⟩ := (SimpleGraph.fromEdgeSet_adj _).mp huv
      have hmemQ : s(u, v) ∈ Q := by
        rcases mem_union.mp hmem with hp | hq
        · exact (hu (hP u v hp).1).elim
        · exact hq
      have hv : ¬ S v := (hQ u v hmemQ).2
      exact (SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨hmemQ, hne⟩)).trans (ih hv)
  have hP_ce (x y : V) : CE x y P ↔ (S x ∧ S y ∧ CE x y (P ∪ Q)) ∨ (¬ S x ∧ x = y) := by
    constructor
    · intro h
      by_cases hx : S x
      · have hy := (hS_inv (inc_conn subset_union_left h)).mp hx
        exact Or.inl ⟨hx, hy, inc_conn subset_union_left h⟩
      · refine Or.inr ⟨hx, ?_⟩
        have heq := walk_const (fun v => if S v then x else v) (fun u v huv => by
          simp [(hP u v huv).1, (hP u v huv).2]) h
        have hy : ¬ S y := fun hy => hx ((hS_inv (inc_conn subset_union_left h)).mpr hy)
        simpa [hx, hy] using heq
    · rintro (⟨hx, _, ⟨p⟩⟩ | ⟨_, rfl⟩)
      · exact hwalkP p hx
      · exact SimpleGraph.Reachable.rfl
  have hQ_ce (x y : V) : CE x y Q ↔ (¬ S x ∧ ¬ S y ∧ CE x y (P ∪ Q)) ∨ (S x ∧ x = y) := by
    constructor
    · intro h
      by_cases hx : ¬ S x
      · have hy : ¬ S y := fun hy => hx ((hS_inv (inc_conn subset_union_right h)).mpr hy)
        exact Or.inl ⟨hx, hy, inc_conn subset_union_right h⟩
      · push Not at hx
        refine Or.inr ⟨hx, ?_⟩
        have heq := walk_const (fun v => if ¬ S v then x else v) (fun u v huv => by
          simp [(hQ u v huv).1, (hQ u v huv).2]) h
        have hy : S y := (hS_inv (inc_conn subset_union_right h)).mp hx
        simpa [hx, hy] using heq
    · rintro (⟨hx, _, ⟨p⟩⟩ | ⟨_, rfl⟩)
      · exact hwalkQ p hx
      · exact SimpleGraph.Reachable.rfl
  let C := (spanningGraph (P ∪ Q)).ConnectedComponent
  let mk : V → C := (spanningGraph (P ∪ Q)).connectedComponentMk
  let : Finite C := Finite.of_surjective _ (components_onto (P ∪ Q))
  let : Fintype C := Fintype.ofFinite C
  let : Fintype V := Fintype.ofFinite V
  let CS := {c : C // ∃ v, mk v = c ∧ S v}
  let CN := {c : C // ∃ v, mk v = c ∧ ¬ S v}
  have hmkS (v : V) : (∃ u, mk u = mk v ∧ S u) ↔ S v :=
    ⟨fun ⟨u, hu, hsu⟩ => (hS_inv (SimpleGraph.ConnectedComponent.exact hu)).mp hsu,
     fun hv => ⟨v, rfl, hv⟩⟩
  have hmkN (v : V) : (∃ u, mk u = mk v ∧ ¬ S u) ↔ ¬ S v :=
    ⟨fun ⟨u, hu, hsu⟩ => fun hv => hsu ((hS_inv (SimpleGraph.ConnectedComponent.exact hu)).mpr hv),
     fun hv => ⟨v, rfl, hv⟩⟩
  let fP : V → CS ⊕ {v : V // ¬ S v} := fun v =>
    if hv : S v then Sum.inl ⟨mk v, v, rfl, hv⟩ else Sum.inr ⟨v, hv⟩
  have hcP : CC P = Nat.card CS + Nat.card {v : V // ¬ S v} := by
    rw [← Nat.card_sum]
    refine count_class P fP ?_ (fun x y => ?_)
    · rintro (⟨c, v, rfl, hv⟩ | ⟨v, hv⟩)
      · exact ⟨v, by simp [fP, hv]⟩
      · exact ⟨v, by simp [fP, hv]⟩
    · rw [hP_ce]
      by_cases hx : S x <;> by_cases hy : S y
      · simp [fP, hx, hy, CS, mk, connectivityEvent]
        exact ⟨SimpleGraph.ConnectedComponent.exact, SimpleGraph.ConnectedComponent.sound⟩
      · simp [fP, hx, hy]
      · simp [fP, hx, hy]; rintro rfl; exact hx hy
      · simp [fP, hx, hy]
  let fQ : V → {v : V // S v} ⊕ CN := fun v =>
    if hv : S v then Sum.inl ⟨v, hv⟩ else Sum.inr ⟨mk v, v, rfl, hv⟩
  have hcQ : CC Q = Nat.card {v : V // S v} + Nat.card CN := by
    rw [← Nat.card_sum]
    refine count_class Q fQ ?_ (fun x y => ?_)
    · rintro (⟨v, hv⟩ | ⟨c, v, rfl, hv⟩)
      · exact ⟨v, by simp [fQ, hv]⟩
      · exact ⟨v, by simp [fQ, hv]⟩
    · rw [hQ_ce]
      by_cases hx : S x <;> by_cases hy : S y
      · simp [fQ, hx, hy]
      · simp [fQ, hx, hy]; rintro rfl; exact hy hx
      · simp [fQ, hx, hy]
      · simp [fQ, hx, hy, CN, mk, connectivityEvent]
        exact ⟨SimpleGraph.ConnectedComponent.exact, SimpleGraph.ConnectedComponent.sound⟩
  have hsumV : Nat.card {v : V // S v} + Nat.card {v : V // ¬ S v} = Nat.card V := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl]
    exact Nat.add_sub_of_le (Fintype.card_subtype_le _)
  have hsumC : Nat.card CS + Nat.card CN = CC (P ∪ Q) := by
    have hdisj : ∀ c : C, (∃ v, mk v = c ∧ ¬ S v) ↔ ¬ (∃ v, mk v = c ∧ S v) := fun c => by
      obtain ⟨v, rfl⟩ := components_onto (P ∪ Q) c
      rw [hmkS, hmkN]
    have hCN : Nat.card CN = Nat.card {c : C // ¬ (∃ v, mk v = c ∧ S v)} :=
      Nat.card_congr (Equiv.subtypeEquivRight hdisj)
    rw [hCN, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl, componentCount, Nat.card_eq_fintype_card]
    exact Nat.add_sub_of_le (Fintype.card_subtype_le _)
  omega

private lemma support_subset_comp {V : Type*} [Finite V] {H : Finset (Sym2 V)} {a b : V}
    (hab : a ≠ b) (hu : CE a b H)
    (hs : ∀ P ⊂ H, P.Nonempty → CC P + CC (H \ P) < Nat.card V + CC H) :
    ∀ u v, s(u, v) ∈ H → CE a u H ∧ CE a v H := by
  intro u v huv
  by_contra hnot
  have hna : ¬ CE a u H := fun hau => hnot ⟨hau, hau.trans (mem_conn huv)⟩
  let P := H.filter (fun e => ∀ x ∈ e, CE a x H)
  have hP_sub : P ⊆ H := filter_subset _ _
  have hnotmem : s(u, v) ∉ P := fun h => hna ((mem_filter.mp h).2 u (Sym2.mem_mk_left u v))
  have hP_ssub : P ⊂ H := Finset.ssubset_iff_subset_ne.mpr ⟨hP_sub, fun heq => hnotmem (heq ▸ huv)⟩
  have hP_ne : P.Nonempty := by
    by_contra hE
    rw [not_nonempty_iff_eq_empty] at hE
    have hno : ∀ x, s(a, x) ∉ H := fun x hax => by
      have hm : s(a, x) ∈ P := mem_filter.mpr ⟨hax, fun w hw => by
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact SimpleGraph.Reachable.rfl
        · exact mem_conn hax⟩
      rw [hE] at hm; exact notMem_empty _ hm
    have heq := walk_const (fun t => t = a) (fun x y hxy => by
      by_cases hxa : x = a
      · subst hxa; exact (hno y hxy).elim
      · by_cases hya : y = a
        · subst hya; rw [Sym2.eq_swap] at hxy; exact (hno x hxy).elim
        · simp [hxa, hya]) hu
    exact hab (heq.mp rfl).symm
  have hP_supp : ∀ x y, s(x, y) ∈ P → CE a x H ∧ CE a y H := fun x y hxy =>
    ⟨(mem_filter.mp hxy).2 x (Sym2.mem_mk_left x y),
     (mem_filter.mp hxy).2 y (Sym2.mem_mk_right x y)⟩
  have hQ_supp : ∀ x y, s(x, y) ∈ H \ P → ¬ CE a x H ∧ ¬ CE a y H := fun x y hxy => by
    obtain ⟨hmH, hnmP⟩ := mem_sdiff.mp hxy
    have hnx : ¬ CE a x H := fun hax => hnmP (mem_filter.mpr ⟨hmH, fun w hw => by
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact hax
      · exact hax.trans (mem_conn hmH)⟩)
    exact ⟨hnx, fun hay => hnx (hay.trans (mem_conn hmH).symm)⟩
  have hcc := cc_disjoint_support (fun x => CE a x H) hP_supp hQ_supp
  rw [union_sdiff_of_subset hP_sub] at hcc
  have hlt := hs P hP_ssub hP_ne
  omega

private lemma exists_incident_of_ce {V : Type*} {F : Finset (Sym2 V)} {x y : V}
    (hxy : x ≠ y) (hce : CE x y F) : ∃ u, s(x, u) ∈ F := by
  by_contra hno
  push Not at hno
  have heq := walk_const (fun t => t = x) (fun u v huv => by
    by_cases hux : u = x
    · subst hux; exact (hno v huv).elim
    · by_cases hvx : v = x
      · subst hvx; rw [Sym2.eq_swap] at huv; exact (hno u huv).elim
      · simp [hux, hvx]) hce
  exact hxy (heq.mp rfl).symm

private lemma deg_ge_two_of_conn_bridgeless {n : ℕ} {H : Finset (Sym2 (Fin n))}
    (hn : 2 ≤ n) (hconn : ∀ x y : Fin n, CE x y H)
    (hb : ∀ u v, s(u, v) ∈ H → u ≠ v ∧ CE u v (H.erase s(u, v))) :
    ∀ v : Fin n, ∃ u w, u ≠ w ∧ s(v, u) ∈ H ∧ s(v, w) ∈ H := by
  intro v
  have hex_ne : ∃ y : Fin n, v ≠ y := by
    by_cases hv0 : v = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, fun h => by subst hv0; simp [Fin.ext_iff] at h⟩
    · exact ⟨⟨0, by omega⟩, hv0⟩
  obtain ⟨y, hvy⟩ := hex_ne
  obtain ⟨u, hvu⟩ := exists_incident_of_ce hvy (hconn v y)
  obtain ⟨hne_vu, hce_er⟩ := hb v u hvu
  obtain ⟨w, hvw_er⟩ := exists_incident_of_ce hne_vu hce_er
  obtain ⟨hne_edge, hvw⟩ := mem_erase.mp hvw_er
  have huw : u ≠ w := fun heq => hne_edge (by rw [heq])
  exact ⟨u, w, huw, hvu, hvw⟩

private lemma sum_deg_eq_two_mul_card {m : ℕ} (H : Finset (Sym2 (Fin m)))
    (hloop : ∀ x, s(x, x) ∉ H) :
    (∑ v : Fin m, (univ.filter fun u : Fin m => s(v, u) ∈ H).card) = 2 * H.card := by
  have hlhs : (∑ v : Fin m, (univ.filter fun u : Fin m => s(v, u) ∈ H).card) =
      ∑ v : Fin m, ∑ e ∈ H, if v ∈ e then 1 else 0 := by
    refine sum_congr rfl fun v _ => ?_
    rw [card_eq_sum_ones, ← sum_filter]
    refine sum_bij (fun u _ => s(v, u)) ?_ ?_ ?_ ?_
    · intro u hu; exact mem_filter.mpr ⟨(mem_filter.mp hu).2, Sym2.mem_mk_left v u⟩
    · intro u₁ hu₁ u₂ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h2⟩
      · exact h
      · exact absurd (h2 ▸ (mem_filter.mp hu₁).2) (hloop v)
    · intro e he
      obtain ⟨heH, hve⟩ := mem_filter.mp he
      obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hve
      exact ⟨u, mem_filter.mpr ⟨mem_univ u, heH⟩, rfl⟩
    · intro _ _; rfl
  rw [hlhs, sum_comm]
  have hrhs : ∀ e ∈ H, (∑ v : Fin m, if v ∈ e then (1 : ℕ) else 0) = 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hne : x ≠ y := fun h => hloop x (h ▸ he)
      rw [← sum_filter, ← card_eq_sum_ones]
      have hflt : (univ.filter fun v : Fin m => v ∈ s(x, y)) = ({x, y} : Finset (Fin m)) := by
        ext v; simp [Sym2.mem_iff]
      rw [hflt, card_pair hne]
  rw [sum_congr rfl hrhs, sum_const, smul_eq_mul, mul_comm]

private lemma exists_deg3_outside {m : ℕ} {H : Finset (Sym2 (Fin m))}
    (hloop : ∀ x, s(x, x) ∉ H) (hcard : H.card + 5 = 2 * m)
    (hdeg2 : ∀ v : Fin m, ∃ u w, u ≠ w ∧ s(v, u) ∈ H ∧ s(v, w) ∈ H)
    (S : Finset (Fin m)) (hS : S.card ≤ 4)
    (hdeg3 : ∀ v : Fin m, v ∉ S →
      ∀ u w, u ≠ w → s(v, u) ∈ H → s(v, w) ∈ H → ∃ t, t ≠ u ∧ t ≠ w ∧ s(v, t) ∈ H) :
    ∃ v : Fin m, v ∉ S ∧ (univ.filter fun u : Fin m => s(v, u) ∈ H).card = 3 := by
  by_contra hno
  push Not at hno
  have hge2 : ∀ v : Fin m, 2 ≤ (univ.filter fun u : Fin m => s(v, u) ∈ H).card := by
    intro v
    obtain ⟨u, w, huw, hvu, hvw⟩ := hdeg2 v
    have hsub : ({u, w} : Finset (Fin m)) ⊆ univ.filter (fun x => s(v, x) ∈ H) := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
    calc 2 = ({u, w} : Finset (Fin m)).card := (card_pair huw).symm
      _ ≤ _ := card_le_card hsub
  have hge4 : ∀ v ∈ univ \ S, 4 ≤ (univ.filter fun u : Fin m => s(v, u) ∈ H).card := by
    intro v hv
    have hvS : v ∉ S := (mem_sdiff.mp hv).2
    obtain ⟨u, w, huw, hvu, hvw⟩ := hdeg2 v
    obtain ⟨t, htu, htw, hvt⟩ := hdeg3 v hvS u w huw hvu hvw
    have hsub : ({u, w, t} : Finset (Fin m)) ⊆ univ.filter (fun x => s(v, x) ∈ H) := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
    have h3 : 3 ≤ (univ.filter fun x : Fin m => s(v, x) ∈ H).card := by
      calc 3 = ({u, w, t} : Finset (Fin m)).card := by
            rw [card_insert_of_notMem, card_pair htw.symm]
            simp [huw, htu.symm]
        _ ≤ _ := card_le_card hsub
    have hne3 := hno v hvS
    omega
  have hsum := sum_deg_eq_two_mul_card H hloop
  have hsplit : (∑ v : Fin m, (univ.filter fun u : Fin m => s(v, u) ∈ H).card) =
      (∑ v ∈ S, (univ.filter fun u : Fin m => s(v, u) ∈ H).card) +
      (∑ v ∈ univ \ S, (univ.filter fun u : Fin m => s(v, u) ∈ H).card) := by
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ S)]
  have h1 : 2 * S.card ≤ ∑ v ∈ S, (univ.filter fun u : Fin m => s(v, u) ∈ H).card := by
    calc 2 * S.card = ∑ _v ∈ S, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum fun v _ => hge2 v
  have h2 : 4 * (univ \ S).card ≤ ∑ v ∈ univ \ S, (univ.filter fun u : Fin m => s(v, u) ∈ H).card := by
    calc 4 * (univ \ S).card = ∑ _v ∈ univ \ S, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum hge4
  have hcard_split : S.card + (univ \ S).card = m := by
    rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_of_subset (subset_univ S),
      card_univ, Fintype.card_fin]
  omega

end
end Helpers

theorem main : H1 → H2 → OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 n H a b c d hab hcd habcd hnab hncd hce_ab hce_cd hb hdeg3 h1sep h2sep _hdense hpiv hr3 hlayer hsparse
  -- 1. Restrict to the unique active connected component C0 containing a, b, c, d
  have hsupp := support_subset_comp hab hce_ab (fun P hP hPne => by
    have h := h1sep P hP hPne
    rw [Nat.card_fin]
    convert h using 2
    exact congrArg CC (by ext e; simp only [mem_sdiff]))
  let C0 : Finset (Fin n) := univ.filter (fun v => CE a v H)
  have haC0 : a ∈ C0 := mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.rfl⟩
  have hbC0 : b ∈ C0 := mem_filter.mpr ⟨mem_univ _, hce_ab⟩
  have hcC0 : c ∈ C0 := by
    obtain ⟨u, hcu⟩ := exists_incident_of_ce hcd hce_cd
    exact mem_filter.mpr ⟨mem_univ _, (hsupp c u hcu).1⟩
  have hdC0 : d ∈ C0 := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcC0).2.trans hce_cd⟩
  let m := C0.card
  have hbij_ex : Nonempty (Fin m ≃ {v : Fin n // v ∈ C0}) := by
    apply Fintype.card_eq.mp
    rw [Fintype.card_fin, Fintype.card_coe]
  obtain ⟨σ⟩ := hbij_ex
  let emb : Fin m ↪ Fin n := ⟨fun i => (σ i).1, fun i j h => σ.injective (Subtype.ext h)⟩
  have hemb_symm (x : Fin n) (hx : x ∈ C0) : emb (σ.symm ⟨x, hx⟩) = x := by
    change (σ (σ.symm ⟨x, hx⟩)).1 = x; simp
  let φ : Sym2 (Fin m) ↪ Sym2 (Fin n) := emb.sym2Map
  let H' : Finset (Sym2 (Fin m)) := H.preimage φ (Set.injOn_of_injective φ.injective)
  have hH'_map : H'.map φ = H := by
    ext e
    simp only [H', mem_map, mem_preimage]
    constructor
    · rintro ⟨e', he', rfl⟩; exact he'
    · intro heH
      induction e using Sym2.ind with
      | _ u v =>
        have hu' : u ∈ C0 := mem_filter.mpr ⟨mem_univ _, (hsupp u v heH).1⟩
        have hv' : v ∈ C0 := mem_filter.mpr ⟨mem_univ _, (hsupp u v heH).2⟩
        refine ⟨s(σ.symm ⟨u, hu'⟩, σ.symm ⟨v, hv'⟩), ?_, ?_⟩
        · change s(emb (σ.symm ⟨u, hu'⟩), emb (σ.symm ⟨v, hv'⟩)) ∈ H
          rw [hemb_symm u hu', hemb_symm v hv']; exact heH
        · change s(emb (σ.symm ⟨u, hu'⟩), emb (σ.symm ⟨v, hv'⟩)) = s(u, v)
          rw [hemb_symm u hu', hemb_symm v hv']
  have hH'_card : H'.card = H.card := by rw [← card_map φ, hH'_map]
  have hmem_H' (u v : Fin m) : s(u, v) ∈ H' ↔ s(emb u, emb v) ∈ H := by
    rw [← hH'_map]
    constructor
    · intro h; exact mem_map.mpr ⟨s(u, v), h, rfl⟩
    · intro h
      obtain ⟨e', he', heq⟩ := mem_map.mp h
      have : φ e' = φ s(u, v) := heq
      rw [φ.injective this] at he'; exact he'
  -- Connectivity and component count transport for every subset R' : Finset (Sym2 (Fin m))
  have hce_sub (R' : Finset (Sym2 (Fin m))) (x y : Fin m) :
      CE x y R' ↔ CE (emb x) (emb y) (R'.map φ) := by
    constructor
    · intro h
      obtain ⟨p⟩ := h
      induction p with
      | nil => exact SimpleGraph.Reachable.rfl
      | @cons p q r hpq _ ih =>
        obtain ⟨hmem, hne⟩ := (SimpleGraph.fromEdgeSet_adj _).mp hpq
        exact (SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).mpr
          ⟨mem_map.mpr ⟨s(p, q), hmem, rfl⟩, emb.injective.ne hne⟩)).trans ih
    · intro h
      have hmem_emb : ∀ u v : Fin n, s(u, v) ∈ R'.map φ →
          ∃ u' v' : Fin m, u = emb u' ∧ v = emb v' ∧ s(u', v') ∈ R' := by
        intro u v huv
        obtain ⟨e', he', heq'⟩ := mem_map.mp huv
        induction e' using Sym2.ind with
        | _ p q =>
          rcases Sym2.eq_iff.mp heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨p, q, rfl, rfl, he'⟩
          · exact ⟨q, p, rfl, rfl, Sym2.eq_swap ▸ he'⟩
      have hlift : ∀ {u w : Fin n}, (spanningGraph (R'.map φ)).Walk u w →
          ∀ u' : Fin m, u = emb u' → ∃ w' : Fin m, w = emb w' ∧ CE u' w' R' := by
        intro u w p
        induction p with
        | nil => intro u' hu'; exact ⟨u', hu', SimpleGraph.Reachable.rfl⟩
        | @cons u v w huv p ih =>
          intro u' hu'
          obtain ⟨hmem, hne⟩ := (SimpleGraph.fromEdgeSet_adj _).mp huv
          obtain ⟨p', q', hp', hq', hpq'⟩ := hmem_emb u v hmem
          have hup : u' = p' := emb.injective (hu'.symm.trans hp')
          subst hup
          obtain ⟨w', hw', hce'⟩ := ih q' hq'
          exact ⟨w', hw', (SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).mpr
            ⟨hpq', fun heq => hne (by rw [hp', hq', heq])⟩)).trans hce'⟩
      obtain ⟨p⟩ := h
      obtain ⟨y', hy', hce'⟩ := hlift p x rfl
      rw [emb.injective hy']; exact hce'
  have hcc_sub (R' : Finset (Sym2 (Fin m))) :
      CC (R'.map φ) + m = CC R' + n := by
    have hsuppR : ∀ u v : Fin n, s(u, v) ∈ R'.map φ → u ∈ C0 ∧ v ∈ C0 := by
      intro u v huv
      obtain ⟨e', _, heq'⟩ := mem_map.mp huv
      induction e' using Sym2.ind with
      | _ p q =>
        rcases Sym2.eq_iff.mp heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨(σ p).2, (σ q).2⟩
        · exact ⟨(σ q).2, (σ p).2⟩
    let CR := (spanningGraph R').ConnectedComponent
    let mkR := (spanningGraph R').connectedComponentMk
    let : Finite CR := Finite.of_surjective _ (components_onto R')
    let pR : Fin n → CR ⊕ {v : Fin n // v ∉ C0} := fun v =>
      if hv : v ∈ C0 then Sum.inl (mkR (σ.symm ⟨v, hv⟩)) else Sum.inr ⟨v, hv⟩
    have hcc : CC (R'.map φ) = Nat.card CR + Nat.card {v : Fin n // v ∉ C0} := by
      rw [← Nat.card_sum]
      refine count_class (R'.map φ) pR ?_ (fun x y => ?_)
      · rintro (c | ⟨v, hv⟩)
        · obtain ⟨i, rfl⟩ := components_onto R' c
          refine ⟨emb i, ?_⟩
          have hi : emb i ∈ C0 := (σ i).2
          have hsym : σ.symm ⟨emb i, hi⟩ = i := by
            apply σ.injective; apply Subtype.ext; exact hemb_symm (emb i) hi
          simp only [pR, dif_pos hi, hsym]; rfl
        · exact ⟨v, by simp [pR, hv]⟩
      · by_cases hx : x ∈ C0 <;> by_cases hy : y ∈ C0
        · simp only [pR, dif_pos hx, dif_pos hy, Sum.inl.injEq]
          have hx' : emb (σ.symm ⟨x, hx⟩) = x := hemb_symm x hx
          have hy' : emb (σ.symm ⟨y, hy⟩) = y := hemb_symm y hy
          have h1' : mkR (σ.symm ⟨x, hx⟩) = mkR (σ.symm ⟨y, hy⟩) ↔ CE (σ.symm ⟨x, hx⟩) (σ.symm ⟨y, hy⟩) R' :=
            ⟨SimpleGraph.ConnectedComponent.exact, SimpleGraph.ConnectedComponent.sound⟩
          exact h1'.trans ((hce_sub R' _ _).trans (by rw [hx', hy']))
        · simp only [pR, dif_pos hx, dif_neg hy, reduceCtorEq, false_iff]
          intro hxy
          have hinv := walk_const (fun v => v ∈ C0)
            (fun u v huv => propext ⟨fun _ => (hsuppR u v huv).2, fun _ => (hsuppR u v huv).1⟩) hxy
          exact hy (hinv.mp hx)
        · simp only [pR, dif_neg hx, dif_pos hy, reduceCtorEq, false_iff]
          intro hxy
          have hinv := walk_const (fun v => v ∈ C0)
            (fun u v huv => propext ⟨fun _ => (hsuppR u v huv).2, fun _ => (hsuppR u v huv).1⟩) hxy
          exact hx (hinv.mpr hy)
        · simp only [pR, dif_neg hx, dif_neg hy, Sum.inr.injEq, Subtype.mk.injEq]
          constructor
          · rintro rfl; exact SimpleGraph.Reachable.rfl
          · intro hxy
            have hconst := walk_const (fun v => if v ∈ C0 then x else v)
              (fun u v huv => by simp [(hsuppR u v huv).1, (hsuppR u v huv).2]) hxy
            simp only [hx, hy, ↓reduceIte] at hconst
            exact hconst
    have hcomp : Nat.card {v : Fin n // v ∉ C0} + m = n := by
      have hle : m ≤ n := by
        have := card_le_univ C0; simpa only [card_univ, Fintype.card_fin] using this
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin]
      have hcoe : Fintype.card {v : Fin n // v ∈ C0} = m := Fintype.card_coe C0
      rw [hcoe]
      exact Nat.sub_add_cancel hle
    have hcr : Nat.card CR = CC R' := rfl
    omega
  -- 2. Transport marks and all invariants to H' on Fin m
  let a' : Fin m := σ.symm ⟨a, haC0⟩
  let b' : Fin m := σ.symm ⟨b, hbC0⟩
  let c' : Fin m := σ.symm ⟨c, hcC0⟩
  let d' : Fin m := σ.symm ⟨d, hdC0⟩
  have ha'_emb : emb a' = a := hemb_symm a haC0
  have hb'_emb : emb b' = b := hemb_symm b hbC0
  have hc'_emb : emb c' = c := hemb_symm c hcC0
  have hd'_emb : emb d' = d := hemb_symm d hdC0
  have hconn_all : ∀ x y : Fin m, CE x y H' := fun x y => by
    rw [hce_sub H' x y, hH'_map]
    exact ((mem_filter.mp (σ x).2).2).symm.trans (mem_filter.mp (σ y).2).2
  have hH'_conn : CC H' = 1 := by
    have : Nonempty (Fin m) := ⟨a'⟩
    exact one_of_conn hconn_all
  have hcc_H_val : CC H + m = 1 + n := by
    have := hcc_sub H'
    rwa [hH'_map, hH'_conn] at this
  have hlayer' : H'.card + 5 = 2 * m := by omega
  have hm8 : 8 ≤ m := by omega
  have hab' : a' ≠ b' := fun h => hab (by rw [← ha'_emb, ← hb'_emb, h])
  have hcd' : c' ≠ d' := fun h => hcd (by rw [← hc'_emb, ← hd'_emb, h])
  have habcd' : s(a', b') ≠ s(c', d') := fun h => habcd (by
    have := congrArg φ h; simpa [φ, ha'_emb, hb'_emb, hc'_emb, hd'_emb] using this)
  have hnab' : s(a', b') ∉ H' := fun h => hnab (by simpa [ha'_emb, hb'_emb] using (hmem_H' a' b').mp h)
  have hncd' : s(c', d') ∉ H' := fun h => hncd (by simpa [hc'_emb, hd'_emb] using (hmem_H' c' d').mp h)
  have hb' : ∀ u v, s(u, v) ∈ H' → u ≠ v ∧ CE u v (H'.erase s(u, v)) := by
    intro u v huv
    obtain ⟨hne, hce⟩ := hb (emb u) (emb v) ((hmem_H' u v).mp huv)
    refine ⟨fun h => hne (congrArg emb h), ?_⟩
    rw [hce_sub (H'.erase s(u, v)) u v]
    have her : (H'.erase s(u, v)).map φ = H.erase s(emb u, emb v) := by
      rw [← hH'_map, map_erase]; rfl
    rw [her]; exact hce
  have hloop' : ∀ x : Fin m, s(x, x) ∉ H' := fun x hx => (hb' x x hx).1 rfl
  have hdeg2' : ∀ v : Fin m, ∃ u w, u ≠ w ∧ s(v, u) ∈ H' ∧ s(v, w) ∈ H' :=
    deg_ge_two_of_conn_bridgeless (by omega) hconn_all hb'
  have hdeg3' : ∀ v, v ≠ a' → v ≠ b' → v ≠ c' → v ≠ d' →
      ∀ u w, u ≠ w → s(v, u) ∈ H' → s(v, w) ∈ H' → ∃ t, t ≠ u ∧ t ≠ w ∧ s(v, t) ∈ H' := by
    intro v hva hvb hvc hvd u w huw hvu hvw
    obtain ⟨t, htu, htw, hvt⟩ := hdeg3 (emb v)
      (fun h => hva (emb.injective (h.trans ha'_emb.symm)))
      (fun h => hvb (emb.injective (h.trans hb'_emb.symm)))
      (fun h => hvc (emb.injective (h.trans hc'_emb.symm)))
      (fun h => hvd (emb.injective (h.trans hd'_emb.symm)))
      (emb u) (emb w) (emb.injective.ne huw) ((hmem_H' v u).mp hvu) ((hmem_H' v w).mp hvw)
    have htC0 : t ∈ C0 := mem_filter.mpr ⟨mem_univ _, (hsupp (emb v) t hvt).2⟩
    let t' : Fin m := σ.symm ⟨t, htC0⟩
    have ht'_emb : emb t' = t := hemb_symm t htC0
    refine ⟨t', fun h => htu (ht'_emb ▸ congrArg emb h),
      fun h => htw (ht'_emb ▸ congrArg emb h), (hmem_H' v t').mpr (ht'_emb.symm ▸ hvt)⟩
  have h1sep' : ∀ P ⊂ H', P.Nonempty → CC P + CC (H' \ P) < m + 1 := by
    intro P hP hPne
    have hPmap : P.map φ ⊂ H := hH'_map ▸ map_ssubset_map.mpr hP
    have hlt := h1sep (P.map φ) hPmap hPne.map
    have hms : H \ P.map φ = (H' \ P).map φ := by rw [← hH'_map, map_sdiff]
    rw [hms] at hlt
    have h1 := hcc_sub P
    have h2 := hcc_sub (H' \ P)
    omega
  have h2sep' : ∀ P ⊂ H', 2 ≤ P.card → CE a' b' (H' \ P) → CE c' d' (H' \ P) →
      CC P + CC (H' \ P) + 1 < m + 1 := by
    intro P hP hP2 habP hcdP
    have hPmap : P.map φ ⊂ H := hH'_map ▸ map_ssubset_map.mpr hP
    have hms : H \ P.map φ = (H' \ P).map φ := by rw [← hH'_map, map_sdiff]
    have habP' : CE a b (H \ P.map φ) := by
      rw [hms, ← ha'_emb, ← hb'_emb]; exact (hce_sub (H' \ P) a' b').mp habP
    have hcdP' : CE c d (H \ P.map φ) := by
      rw [hms, ← hc'_emb, ← hd'_emb]; exact (hce_sub (H' \ P) c' d').mp hcdP
    have hlt := h2sep (P.map φ) hPmap (by rw [card_map]; exact hP2) habP' hcdP'
    rw [hms] at hlt
    have h1 := hcc_sub P
    have h2 := hcc_sub (H' \ P)
    omega
  have hpiv' : ∃ f ∈ H', ∃ U ⊆ H', ¬ CE a' b' U ∧ ¬ CE c' d' U ∧
      CE a' b' (insert f U) ∧ CE c' d' (insert f U) := by
    obtain ⟨f, hfH, U, hUH, hnabU, hncdU, habU, hcdU⟩ := hpiv
    obtain ⟨f', hf', rfl⟩ := mem_map.mp (hH'_map.symm ▸ hfH)
    obtain ⟨U', hU', rfl⟩ := subset_map_iff.mp (hH'_map.symm ▸ hUH)
    refine ⟨f', hf', U', hU',
      fun h => hnabU (by rw [← ha'_emb, ← hb'_emb]; exact (hce_sub U' a' b').mp h),
      fun h => hncdU (by rw [← hc'_emb, ← hd'_emb]; exact (hce_sub U' c' d').mp h),
      ?_, ?_⟩
    · rw [hce_sub (insert f' U') a' b', map_insert, ha'_emb, hb'_emb]; exact habU
    · rw [hce_sub (insert f' U') c' d', map_insert, hc'_emb, hd'_emb]; exact hcdU
  have hsparse' : ∀ P ⊆ H', 2 ≤ P.card → P.card + 2 + 2 * CC P ≤ 2 * m := by
    intro P hP hP2
    have hPmap : P.map φ ⊆ H := hH'_map ▸ map_subset_map.mpr hP
    have hsp := hsparse (P.map φ) hPmap (by rw [card_map]; exact hP2)
    rw [card_map] at hsp
    have h1 := hcc_sub P
    omega
  -- 3. Transport K, T, T_sep, U between H on Fin n and H' on Fin m
  let e' : Sym2 (Fin m) := s(a', b')
  let f' : Sym2 (Fin m) := s(c', d')
  let K' : Finset (Sym2 (Fin m)) := insert e' (insert f' H')
  let K : Finset (Sym2 (Fin n)) := insert s(a, b) (insert s(c, d) H)
  have hphi_e : φ e' = s(a, b) := by
    change s(emb a', emb b') = s(a, b); rw [ha'_emb, hb'_emb]
  have hphi_f : φ f' = s(c, d) := by
    change s(emb c', emb d') = s(c, d); rw [hc'_emb, hd'_emb]
  have hK'_map : K'.map φ = K := by
    simp only [K', K, map_insert, hphi_e, hphi_f, hH'_map]
  have hK'_conn : CC K' = 1 := by
    have : Nonempty (Fin m) := ⟨a'⟩
    exact one_of_conn fun x y => inc_conn
      (subset_trans (subset_insert f' H') (subset_insert e' _)) (hconn_all x y)
  have hcc_K_val : CC K + m = 1 + n := by
    have := hcc_sub K'
    rwa [hK'_map, hK'_conn] at this
  let F' : Finset (Sym2 (Fin m)) → Prop := fun A => A.card + CC A = m
  let F : Finset (Sym2 (Fin n)) → Prop := fun A => A.card + CC A = n
  have hF_iff (A' : Finset (Sym2 (Fin m))) : F (A'.map φ) ↔ F' A' := by
    dsimp only [F, F']
    rw [card_map]
    have := hcc_sub A'
    omega
  have hCC_iff (A' : Finset (Sym2 (Fin m))) : CC (A'.map φ) = CC K ↔ CC A' = 1 := by
    have := hcc_sub A'
    omega
  let T' := K'.powerset.filter fun A => A.card + 1 = m ∧ CC A = 1 ∧ F' (K' \ A)
  let U' := K'.powerset.filter fun A =>
    e' ∈ A ∧ f' ∈ A ∧ ¬ F' A ∧ F' (A.erase e') ∧ F' (A.erase f') ∧ F' (K' \ A)
  let T := K.powerset.filter fun A => F A ∧ F (K \ A) ∧ CC A = CC K
  let U := K.powerset.filter fun A =>
    s(a, b) ∈ A ∧ s(c, d) ∈ A ∧ ¬ F A ∧ F (A.erase s(a, b)) ∧ F (A.erase s(c, d)) ∧ F (K \ A)
  have hT_card : T.card = T'.card := by
    refine (card_bij (fun A' _ => A'.map φ) ?_ ?_ ?_).symm
    · intro A' hA'
      simp only [T', mem_filter, mem_powerset] at hA'
      obtain ⟨hsub, hcard1, hcc1, hFcomp⟩ := hA'
      refine mem_filter.mpr ⟨mem_powerset.mpr (hK'_map ▸ map_subset_map.mpr hsub), ?_, ?_, ?_⟩
      · exact (hF_iff A').mpr (by dsimp only [F']; omega)
      · rw [← hK'_map, ← map_sdiff]; exact (hF_iff (K' \ A')).mpr hFcomp
      · exact (hCC_iff A').mpr hcc1
    · intro A₁ _ A₂ _ heq; exact map_inj.mp heq
    · intro A hA
      simp only [T, mem_filter, mem_powerset] at hA
      obtain ⟨hsub, hFA, hFcomp, hccA⟩ := hA
      obtain ⟨A', hsub', rfl⟩ := subset_map_iff.mp (hK'_map ▸ hsub)
      refine ⟨A', mem_filter.mpr ⟨mem_powerset.mpr hsub', ?_, ?_, ?_⟩, rfl⟩
      · have hFA' := (hF_iff A').mp hFA
        have hcc1 := (hCC_iff A').mp hccA
        dsimp only [F'] at hFA'; omega
      · exact (hCC_iff A').mp hccA
      · rw [← hK'_map, ← map_sdiff] at hFcomp; exact (hF_iff (K' \ A')).mp hFcomp
  have hTsep_card :
      (T.filter fun A => ¬ (s(a, b) ∈ A ↔ s(c, d) ∈ A)).card =
      (T'.filter fun A => ¬ (e' ∈ A ↔ f' ∈ A)).card := by
    refine (card_bij (fun A' _ => A'.map φ) ?_ ?_ ?_).symm
    · intro A' hA'
      obtain ⟨hA'T, hsep⟩ := mem_filter.mp hA'
      simp only [T', mem_filter, mem_powerset] at hA'T
      obtain ⟨hsub, hcard1, hcc1, hFcomp⟩ := hA'T
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (hK'_map ▸ map_subset_map.mpr hsub),
        (hF_iff A').mpr (by dsimp only [F']; omega),
        by rw [← hK'_map, ← map_sdiff]; exact (hF_iff (K' \ A')).mpr hFcomp,
        (hCC_iff A').mpr hcc1⟩, ?_⟩
      rwa [← hphi_e, ← hphi_f, mem_map', mem_map']
    · intro A₁ _ A₂ _ heq; exact map_inj.mp heq
    · intro A hA
      obtain ⟨hAT, hsep⟩ := mem_filter.mp hA
      simp only [T, mem_filter, mem_powerset] at hAT
      obtain ⟨hsub, hFA, hFcomp, hccA⟩ := hAT
      obtain ⟨A', hsub', rfl⟩ := subset_map_iff.mp (hK'_map ▸ hsub)
      refine ⟨A', mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr hsub', ?_, ?_, ?_⟩, ?_⟩, rfl⟩
      · have hFA' := (hF_iff A').mp hFA
        have hcc1 := (hCC_iff A').mp hccA
        dsimp only [F'] at hFA'; omega
      · exact (hCC_iff A').mp hccA
      · rw [← hK'_map, ← map_sdiff] at hFcomp; exact (hF_iff (K' \ A')).mp hFcomp
      · rwa [← hphi_e, ← hphi_f, mem_map', mem_map'] at hsep
  have hU_card : U.card = U'.card := by
    refine (card_bij (fun A' _ => A'.map φ) ?_ ?_ ?_).symm
    · intro A' hA'
      simp only [U', mem_filter, mem_powerset] at hA'
      obtain ⟨hsub, heA, hfA, hnF, hFe, hFf, hFcomp⟩ := hA'
      refine mem_filter.mpr ⟨mem_powerset.mpr (hK'_map ▸ map_subset_map.mpr hsub),
        hphi_e ▸ mem_map_of_mem φ heA, hphi_f ▸ mem_map_of_mem φ hfA,
        mt (hF_iff A').mp hnF,
        by rw [← hphi_e, ← map_erase]; exact (hF_iff (A'.erase e')).mpr hFe,
        by rw [← hphi_f, ← map_erase]; exact (hF_iff (A'.erase f')).mpr hFf,
        by rw [← hK'_map, ← map_sdiff]; exact (hF_iff (K' \ A')).mpr hFcomp⟩
    · intro A₁ _ A₂ _ heq; exact map_inj.mp heq
    · intro A hA
      simp only [U, mem_filter, mem_powerset] at hA
      obtain ⟨hsub, heA, hfA, hnF, hFe, hFf, hFcomp⟩ := hA
      obtain ⟨A', hsub', rfl⟩ := subset_map_iff.mp (hK'_map ▸ hsub)
      refine ⟨A', mem_filter.mpr ⟨mem_powerset.mpr hsub',
        (mem_map' φ).mp (hphi_e.symm ▸ heA), (mem_map' φ).mp (hphi_f.symm ▸ hfA),
        mt (hF_iff A').mpr hnF,
        by rw [← hphi_e, ← map_erase] at hFe; exact (hF_iff (A'.erase e')).mp hFe,
        by rw [← hphi_f, ← map_erase] at hFf; exact (hF_iff (A'.erase f')).mp hFf,
        by rw [← hK'_map, ← map_sdiff] at hFcomp; exact (hF_iff (K' \ A')).mp hFcomp⟩, rfl⟩
  suffices hgoal' : 2 * (T'.filter fun A => ¬ (e' ∈ A ↔ f' ∈ A)).card ≤ T'.card + U'.card by
    change 2 * (T.filter fun A => ¬ (s(a, b) ∈ A ↔ s(c, d) ∈ A)).card ≤ T.card + U.card
    rw [hT_card, hTsep_card, hU_card]
    exact hgoal'
  -- 4. Split by terminal overlap (3-terminal normalized to c' = a' vs 4-terminal pairwise distinct),
  --    deriving an internal degree-3 vertex by handshaking in every branch
  have hdeg3_ex : ∀ (S : Finset (Fin m)), S.card ≤ 4 →
      (∀ v : Fin m, v ∉ S → ∀ u w, u ≠ w → s(v, u) ∈ H' → s(v, w) ∈ H' →
        ∃ t, t ≠ u ∧ t ≠ w ∧ s(v, t) ∈ H') →
      ∃ v : Fin m, v ∉ S ∧ (univ.filter fun u : Fin m => s(v, u) ∈ H').card = 3 :=
    fun S hS hd => exists_deg3_outside hloop' hlayer' hdeg2' S hS hd
  by_cases hac' : a' = c'
  · have hbd' : b' ≠ d' := fun h => habcd' (by rw [hac', h])
    have hex3 : ∃ v : Fin m, v ≠ a' ∧ v ≠ b' ∧ v ≠ d' ∧
        (univ.filter fun u : Fin m => s(v, u) ∈ H').card = 3 := by
      have hS : ({a', b', d'} : Finset (Fin m)).card ≤ 4 :=
        le_trans (card_insert_le _ _) (Nat.succ_le_succ (le_trans (card_insert_le _ _) (by simp)))
      obtain ⟨v, hvS, hv3⟩ := hdeg3_ex {a', b', d'} hS (fun v hvS => by
        simp only [mem_insert, mem_singleton, not_or] at hvS
        exact hdeg3' v hvS.1 hvS.2.1 (hac' ▸ hvS.1) hvS.2.2)
      simp only [mem_insert, mem_singleton, not_or] at hvS
      exact ⟨v, hvS.1, hvS.2.1, hvS.2.2, hv3⟩
    have hres := h1 m H' a' b' d' hab' (hac' ▸ hcd') hbd' hnab' (hac' ▸ hncd') hH'_conn hlayer' hm8
      hb' hdeg2' (fun v hva hvb hvd => hdeg3' v hva hvb (hac' ▸ hva) hvd) hex3 h1sep'
      (fun P hP hP2 h1' h2' => h2sep' P hP hP2 h1' (hac' ▸ h2'))
      (let ⟨f, hf, U, hU, h1', h2', h3', h4'⟩ := hpiv'
       ⟨f, hf, U, hU, h1', hac' ▸ h2', h3', hac' ▸ h4'⟩) hsparse'
    simpa only [T', U', K', e', f', F', hac'] using hres
  by_cases had' : a' = d'
  · have hbc' : b' ≠ c' := fun h => habcd' (by rw [had', h, Sym2.eq_swap])
    have hex3 : ∃ v : Fin m, v ≠ a' ∧ v ≠ b' ∧ v ≠ c' ∧
        (univ.filter fun u : Fin m => s(v, u) ∈ H').card = 3 := by
      have hS : ({a', b', c'} : Finset (Fin m)).card ≤ 4 :=
        le_trans (card_insert_le _ _) (Nat.succ_le_succ (le_trans (card_insert_le _ _) (by simp)))
      obtain ⟨v, hvS, hv3⟩ := hdeg3_ex {a', b', c'} hS (fun v hvS => by
        simp only [mem_insert, mem_singleton, not_or] at hvS
        exact hdeg3' v hvS.1 hvS.2.1 hvS.2.2 (had' ▸ hvS.1))
      simp only [mem_insert, mem_singleton, not_or] at hvS
      exact ⟨v, hvS.1, hvS.2.1, hvS.2.2, hv3⟩
    have hres := h1 m H' a' b' c' hab' (had' ▸ hcd'.symm) hbc' hnab' (had' ▸ Sym2.eq_swap ▸ hncd')
      hH'_conn hlayer' hm8 hb' hdeg2' (fun v hva hvb hvc => hdeg3' v hva hvb hvc (had' ▸ hva)) hex3 h1sep'
      (fun P hP hP2 h1' h2' => h2sep' P hP hP2 h1' (had' ▸ h2'.symm))
      (let ⟨f, hf, U, hU, h1', h2', h3', h4'⟩ := hpiv'
       ⟨f, hf, U, hU, h1', fun h => h2' (had' ▸ h.symm), h3', had' ▸ h4'.symm⟩) hsparse'
    have hfeq : s(a', c') = f' := by dsimp only [f']; rw [had', Sym2.eq_swap]
    simpa only [T', U', K', e', F', hfeq] using hres
  by_cases hbc' : b' = c'
  · have hex3 : ∃ v : Fin m, v ≠ b' ∧ v ≠ a' ∧ v ≠ d' ∧
        (univ.filter fun u : Fin m => s(v, u) ∈ H').card = 3 := by
      have hS : ({b', a', d'} : Finset (Fin m)).card ≤ 4 :=
        le_trans (card_insert_le _ _) (Nat.succ_le_succ (le_trans (card_insert_le _ _) (by simp)))
      obtain ⟨v, hvS, hv3⟩ := hdeg3_ex {b', a', d'} hS (fun v hvS => by
        simp only [mem_insert, mem_singleton, not_or] at hvS
        exact hdeg3' v hvS.2.1 hvS.1 (hbc' ▸ hvS.1) hvS.2.2)
      simp only [mem_insert, mem_singleton, not_or] at hvS
      exact ⟨v, hvS.1, hvS.2.1, hvS.2.2, hv3⟩
    have hres := h1 m H' b' a' d' hab'.symm (hbc' ▸ hcd') had' (Sym2.eq_swap ▸ hnab') (hbc' ▸ hncd')
      hH'_conn hlayer' hm8 hb' hdeg2' (fun v hvb hva hvd => hdeg3' v hva hvb (hbc' ▸ hvb) hvd) hex3 h1sep'
      (fun P hP hP2 h1' h2' => h2sep' P hP hP2 h1'.symm (hbc' ▸ h2'))
      (let ⟨f, hf, U, hU, h1', h2', h3', h4'⟩ := hpiv'
       ⟨f, hf, U, hU, fun h => h1' h.symm, hbc' ▸ h2', h3'.symm, hbc' ▸ h4'⟩) hsparse'
    have heeq : s(b', a') = e' := Sym2.eq_swap
    have hfeq : s(b', d') = f' := by dsimp only [f']; rw [hbc']
    simpa only [T', U', K', F', heeq, hfeq] using hres
  by_cases hbd' : b' = d'
  · have hex3 : ∃ v : Fin m, v ≠ b' ∧ v ≠ a' ∧ v ≠ c' ∧
        (univ.filter fun u : Fin m => s(v, u) ∈ H').card = 3 := by
      have hS : ({b', a', c'} : Finset (Fin m)).card ≤ 4 :=
        le_trans (card_insert_le _ _) (Nat.succ_le_succ (le_trans (card_insert_le _ _) (by simp)))
      obtain ⟨v, hvS, hv3⟩ := hdeg3_ex {b', a', c'} hS (fun v hvS => by
        simp only [mem_insert, mem_singleton, not_or] at hvS
        exact hdeg3' v hvS.2.1 hvS.1 hvS.2.2 (hbd' ▸ hvS.1))
      simp only [mem_insert, mem_singleton, not_or] at hvS
      exact ⟨v, hvS.1, hvS.2.1, hvS.2.2, hv3⟩
    have hres := h1 m H' b' a' c' hab'.symm (hbd' ▸ hcd'.symm) hac' (Sym2.eq_swap ▸ hnab')
      (hbd' ▸ Sym2.eq_swap ▸ hncd') hH'_conn hlayer' hm8 hb' hdeg2'
      (fun v hvb hva hvc => hdeg3' v hva hvb hvc (hbd' ▸ hvb)) hex3 h1sep'
      (fun P hP hP2 h1' h2' => h2sep' P hP hP2 h1'.symm (hbd' ▸ h2'.symm))
      (let ⟨f, hf, U, hU, h1', h2', h3', h4'⟩ := hpiv'
       ⟨f, hf, U, hU, fun h => h1' h.symm, fun h => h2' (hbd' ▸ h.symm), h3'.symm, hbd' ▸ h4'.symm⟩)
      hsparse'
    have heeq : s(b', a') = e' := Sym2.eq_swap
    have hfeq : s(b', c') = f' := by dsimp only [f']; rw [hbd', Sym2.eq_swap]
    simpa only [T', U', K', F', heeq, hfeq] using hres
  have hex3 : ∃ v : Fin m, v ≠ a' ∧ v ≠ b' ∧ v ≠ c' ∧ v ≠ d' ∧
      (univ.filter fun u : Fin m => s(v, u) ∈ H').card = 3 := by
    have hS : ({a', b', c', d'} : Finset (Fin m)).card ≤ 4 :=
      le_trans (card_insert_le _ _) (Nat.succ_le_succ
        (le_trans (card_insert_le _ _) (Nat.succ_le_succ
          (le_trans (card_insert_le _ _) (by simp)))))
    obtain ⟨v, hvS, hv3⟩ := hdeg3_ex {a', b', c', d'} hS (fun v hvS => by
      simp only [mem_insert, mem_singleton, not_or] at hvS
      exact hdeg3' v hvS.1 hvS.2.1 hvS.2.2.1 hvS.2.2.2)
    simp only [mem_insert, mem_singleton, not_or] at hvS
    exact ⟨v, hvS.1, hvS.2.1, hvS.2.2.1, hvS.2.2.2, hv3⟩
  exact h2 m H' a' b' c' d' hab' hac' had' hbc' hbd' hcd' hnab' hncd' hH'_conn hlayer' hm8
    hb' hdeg2' hdeg3' hex3 h1sep' h2sep' hpiv' hsparse'

end OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1_H1_R1_H2_R1
