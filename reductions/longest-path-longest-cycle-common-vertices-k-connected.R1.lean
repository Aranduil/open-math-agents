import OMAStatements.S_longest_path_longest_cycle_common_vertices_k_connected
import Mathlib

-- Reduction longest-path-longest-cycle-common-vertices-k-connected.R1 of Do a longest path and a longest cycle in a k-connected graph share at least k vertices?
-- Credit: @para1lel
-- Proves unconditionally: connectivity monotonicity, minimum degree >= k, Dirac bounds
-- (k+1 <= c.length <= p.length+1), dense/Hamiltonian pigeonhole discharge, and Zhan's
-- Theorem 1 for k=2 and k=3; splits the remaining sparse k>=4 core into H1 (4<=k<=7) and H2 (8<=k).
namespace OMA.R_longest_path_longest_cycle_common_vertices_k_connected_R1

open Classical
open OMA.S_longest_path_longest_cycle_common_vertices_k_connected

/-! ## Part 1: Connectivity monotonicity and minimum degree -/

private lemma isKConnected_mono {n k k' : ℕ} {G : SimpleGraph (Fin n)} (hle : k' ≤ k)
    (hconn : OMA.S_longest_path_longest_cycle_common_vertices_k_connected.IsKConnected G k) :
    OMA.S_longest_path_longest_cycle_common_vertices_k_connected.IsKConnected G k' :=
  ⟨lt_of_le_of_lt hle hconn.1, fun S hS => hconn.2 S (lt_of_lt_of_le hS hle)⟩

-- Adapted from reductions/smith-longest-cycles-conjecture.R1.lean
private lemma degree_ge_of_isKConnected {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : OMA.S_longest_path_longest_cycle_common_vertices_k_connected.IsKConnected G k) :
    ∀ v : Fin n, k ≤ G.degree v := by
  intro v
  by_contra hlt
  let S : Finset (Fin n) := G.neighborFinset v
  have hScard : S.card < k := lt_of_not_ge hlt
  have hind : (G.induce ((S : Set (Fin n))ᶜ)).Connected := hconn.2 S hScard
  have hvS : v ∉ (S : Set (Fin n)) := by
    change v ∉ G.neighborFinset v
    rw [G.mem_neighborFinset]
    exact fun h => G.ne_of_adj h rfl
  have hex_w : ∃ w : Fin n, w ∉ insert v S := by
    by_contra hall
    have huniv : (Finset.univ : Finset (Fin n)) ⊆ insert v S :=
      fun w _ => by_contra (fun hnw => hall ⟨w, hnw⟩)
    have hc1 := Finset.card_le_card huniv
    rw [Finset.card_univ, Fintype.card_fin] at hc1
    have hc2 := Finset.card_insert_le v S
    have hkn := hconn.1
    omega
  obtain ⟨w, hw_not⟩ := hex_w
  rw [Finset.mem_insert, not_or] at hw_not
  rcases hw_not with ⟨hw_ne, hwS⟩
  obtain ⟨p⟩ := hind ⟨v, hvS⟩ ⟨w, hwS⟩
  cases p with
  | nil => exact hw_ne rfl
  | @cons _ z _ hadj _ =>
    have hadjG : G.Adj v z.1 := hadj
    have hzS : z.1 ∈ S := (G.mem_neighborFinset v z.1).mpr hadjG
    exact z.2 hzS

/-! ## Part 2: Support cardinalities, Dirac bounds, and pigeonhole discharge -/

private lemma walk_support_cons_tail {V : Type} {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    p.support = a :: p.support.tail := by
  cases p <;> rfl

private lemma end_mem_tail_support_of_pos {V : Type} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : 1 ≤ p.length) : b ∈ p.support.tail := by
  induction p with
  | nil => simp at hp
  | @cons u v w _ q ih =>
    cases q with
    | nil => simp
    | @cons _ z _ hvz r =>
      have hm := ih (Nat.succ_pos _)
      simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hm ⊢
      exact List.mem_cons_of_mem _ hm

private lemma cycle_support_toFinset_eq_tail {n : ℕ} {G : SimpleGraph (Fin n)} {u : Fin n}
    {c : G.Walk u u} (hc : c.IsCycle) :
    c.support.toFinset = c.support.tail.toFinset := by
  have h3 : 3 ≤ c.length := hc.three_le_length
  have hu_mem : u ∈ c.support.tail := end_mem_tail_support_of_pos c (by omega)
  conv_lhs => rw [walk_support_cons_tail c]
  rw [List.toFinset_cons, Finset.insert_eq_of_mem (List.mem_toFinset.mpr hu_mem)]

private lemma cycle_card_support {n : ℕ} {G : SimpleGraph (Fin n)} {u : Fin n}
    {c : G.Walk u u} (hc : c.IsCycle) :
    c.support.toFinset.card = c.length := by
  rw [cycle_support_toFinset_eq_tail hc, List.toFinset_card_of_nodup hc.support_nodup]
  have hlen := c.length_support
  rw [walk_support_cons_tail c, List.length_cons] at hlen
  omega

private lemma path_card_support {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    {p : G.Walk a b} (hp : p.IsPath) :
    p.support.toFinset.card = p.length + 1 := by
  rw [List.toFinset_card_of_nodup hp.support_nodup, p.length_support]

private lemma walk_pos_of_ne {V : Type} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hab : a ≠ b) : 1 ≤ p.length := by
  cases p with
  | nil => exact False.elim (hab rfl)
  | cons _ _ => exact Nat.succ_pos _

private lemma walk_unsnoc_of_pos {V : Type} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : 1 ≤ p.length) :
    ∃ (y : V) (p' : G.Walk a y) (h : G.Adj y b), p = p'.concat h := by
  induction p with
  | nil => simp at hp
  | @cons u v w huv q ih =>
    cases q with
    | nil => exact ⟨u, SimpleGraph.Walk.nil, huv, rfl⟩
    | @cons _ z _ hvz r =>
      obtain ⟨y, q', hy, hq⟩ := ih (Nat.succ_pos _)
      exact ⟨y, SimpleGraph.Walk.cons huv q', hy, by rw [hq]; rfl⟩

private lemma isPath_concat_of_notMem {V : Type} {G : SimpleGraph V} {a b c : V}
    {p : G.Walk a b} (hp : p.IsPath) (hadj : G.Adj b c) (hc : c ∉ p.support) :
    (p.concat hadj).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_concat]
  refine List.nodup_append.mpr ⟨hp.support_nodup, List.nodup_singleton c, ?_⟩
  intro w hwp w' hw' heq
  rw [List.mem_singleton] at hw'
  subst hw'
  subst heq
  exact hc hwp

private lemma longest_path_neighbor_mem_support {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    {p : G.Walk a b}
    (hp : OMA.S_longest_path_longest_cycle_common_vertices_k_connected.IsLongestPath G p)
    {w : Fin n} (hadj : G.Adj a w) : w ∈ p.support := by
  by_contra hnot
  have hq : (SimpleGraph.Walk.cons hadj.symm p).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons]
    exact ⟨hnot, hp.1.support_nodup⟩
  have hle := hp.2 w b (SimpleGraph.Walk.cons hadj.symm p) hq
  simp only [SimpleGraph.Walk.length_cons] at hle
  omega

private lemma cycle_of_path_concat_adj {V : Type} {G : SimpleGraph V} {a v : V}
    {q : G.Walk a v} (hq : q.IsPath) (hlen : 2 ≤ q.length) (hadj : G.Adj v a) :
    (q.concat hadj).IsCycle := by
  rw [SimpleGraph.Walk.isCycle_def]
  have hne_nil : q.concat hadj ≠ SimpleGraph.Walk.nil := by
    intro h
    have hl := congr_arg SimpleGraph.Walk.length h
    simp only [SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_nil] at hl
    omega
  have hnd_q : (a :: q.support.tail).Nodup := by
    rw [← walk_support_cons_tail q]
    exact hq.support_nodup
  rcases List.nodup_cons.mp hnd_q with ⟨ha_not_tail, hq_tail_nd⟩
  have htail_eq : (q.concat hadj).support.tail = q.support.tail ++ [a] := by
    rw [SimpleGraph.Walk.support_concat, walk_support_cons_tail q, List.cons_append, List.tail_cons]
    rfl
  have hsupp_nd : (q.concat hadj).support.tail.Nodup := by
    rw [htail_eq]
    refine List.nodup_append.mpr ⟨hq_tail_nd, List.nodup_singleton a, ?_⟩
    intro w hw w' hw' heq
    rw [List.mem_singleton] at hw'
    subst hw'
    subst heq
    exact ha_not_tail hw
  have htrail : (q.concat hadj).IsTrail := by
    rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_concat, List.concat_eq_append]
    refine List.nodup_append.mpr ⟨SimpleGraph.Walk.isTrail_def _ |>.mp hq.isTrail,
      List.nodup_singleton _, ?_⟩
    intro e he e' he' heq
    rw [List.mem_singleton] at he'
    subst he'
    subst heq
    cases q with
    | nil => simp at hlen
    | @cons _ x _ hax r =>
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
      rcases he with hsame | hr
      · have hxv : x = v := by
          have := Sym2.eq_iff.mp hsame
          rcases this with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact False.elim (G.ne_of_adj hadj h1)
          · exact h1.symm
        subst hxv
        cases r with
        | nil => simp at hlen
        | @cons _ y _ hxy r' =>
          have hnd := hq.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          have hx_in : x ∈ (SimpleGraph.Walk.cons hxy r').support.tail :=
            end_mem_tail_support_of_pos (SimpleGraph.Walk.cons hxy r') (Nat.succ_pos _)
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hx_in
          exact hnd.2.1 hx_in
      · have ha_r : a ∈ r.support := r.snd_mem_support_of_mem_edges hr
        have hnd := hq.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 ha_r
  exact ⟨htrail, hne_nil, hsupp_nd⟩

private lemma dirac_longest_cycle_ge {n k : ℕ} {G : SimpleGraph (Fin n)} {a b u : Fin n}
    {p : G.Walk a b} {c : G.Walk u u}
    (hk : 2 ≤ k)
    (hdeg : ∀ w : Fin n, k ≤ G.degree w)
    (hp : OMA.S_longest_path_longest_cycle_common_vertices_k_connected.IsLongestPath G p)
    (hc : OMA.S_longest_path_longest_cycle_common_vertices_k_connected.IsLongestCycle G c) :
    k + 1 ≤ c.length := by
  let N : Finset (Fin n) := G.neighborFinset a
  have hNcard : k ≤ N.card := hdeg a
  have hNne : N.Nonempty := Finset.card_pos.mp (by omega)
  let f : Fin n → ℕ := fun w =>
    if hw : w ∈ p.support then (p.takeUntil w hw).length else 0
  obtain ⟨v, hvN, hvmax⟩ := Finset.exists_max_image N f hNne
  have hadj_av : G.Adj a v := (G.mem_neighborFinset a v).mp hvN
  have hv_mem : v ∈ p.support := longest_path_neighbor_mem_support hp hadj_av
  let q : G.Walk a v := p.takeUntil v hv_mem
  have hNsub : N ⊆ q.support.toFinset := by
    intro w hwN
    have hadj_aw : G.Adj a w := (G.mem_neighborFinset a w).mp hwN
    have hw_mem : w ∈ p.support := longest_path_neighbor_mem_support hp hadj_aw
    rw [List.mem_toFinset]
    by_contra hw_not_q
    have hsplit : p.support = q.support ++ (p.dropUntil v hv_mem).support.tail := by
      have hsp := congr_arg SimpleGraph.Walk.support (p.take_spec hv_mem)
      rw [SimpleGraph.Walk.support_append] at hsp
      exact hsp.symm
    have hw_drop_tail : w ∈ (p.dropUntil v hv_mem).support.tail := by
      rw [hsplit, List.mem_append] at hw_mem
      exact hw_mem.resolve_left hw_not_q
    have hw_drop : w ∈ (p.dropUntil v hv_mem).support := by
      rw [walk_support_cons_tail (p.dropUntil v hv_mem)]
      exact List.mem_cons_of_mem v hw_drop_tail
    have hne_vw : v ≠ w := by
      rintro rfl
      exact hw_not_q q.end_mem_support
    let r1 : G.Walk a w := q.append ((p.dropUntil v hv_mem).takeUntil w hw_drop)
    have hspec1 : r1.append ((p.dropUntil v hv_mem).dropUntil w hw_drop) = p := by
      dsimp [r1]
      rw [← SimpleGraph.Walk.append_assoc, (p.dropUntil v hv_mem).take_spec hw_drop,
        p.take_spec hv_mem]
    have hr1_path : r1.IsPath := by
      have hnd := hp.1.support_nodup
      rw [← hspec1, SimpleGraph.Walk.support_append] at hnd
      exact SimpleGraph.Walk.isPath_def _ |>.mpr (List.nodup_append.mp hnd).1
    have hlen_r1 : q.length + 1 ≤ r1.length := by
      dsimp [r1]
      rw [SimpleGraph.Walk.length_append]
      have hpos := walk_pos_of_ne ((p.dropUntil v hv_mem).takeUntil w hw_drop) hne_vw
      omega
    have h1 : (p.takeUntil w hw_mem).support ++ (p.dropUntil w hw_mem).support.tail = p.support := by
      rw [← SimpleGraph.Walk.support_append, p.take_spec hw_mem]
    have h2 : r1.support ++ ((p.dropUntil v hv_mem).dropUntil w hw_drop).support.tail = p.support := by
      rw [← SimpleGraph.Walk.support_append, hspec1]
    have hlastA : (p.takeUntil w hw_mem).support.getLast? = some w := by
      rw [List.getLast?_eq_some_getLast (SimpleGraph.Walk.support_ne_nil _),
        SimpleGraph.Walk.getLast_support]
    have hlastB : r1.support.getLast? = some w := by
      rw [List.getLast?_eq_some_getLast (SimpleGraph.Walk.support_ne_nil _),
        SimpleGraph.Walk.getLast_support]
    have hlen_eq : (p.takeUntil w hw_mem).support.length = r1.support.length := by
      by_contra hne_len
      rcases lt_or_gt_of_ne hne_len with hlt | hgt
      · have hndB := hr1_path.support_nodup
        have hcomb : (p.takeUntil w hw_mem).support ++ (p.dropUntil w hw_mem).support.tail =
            r1.support ++ ((p.dropUntil v hv_mem).dropUntil w hw_drop).support.tail := h1.trans h2.symm
        have hpre : (p.takeUntil w hw_mem).support <+: r1.support := by
          rcases List.append_eq_append_iff.mp hcomb with ⟨m, hm1, _⟩ | ⟨m, hm1, _⟩
          · exact ⟨m, hm1.symm⟩
          · have := congr_arg List.length hm1; rw [List.length_append] at this; omega
        rcases hpre with ⟨m, hm⟩
        have hm_ne : m ≠ [] := by
          intro hnil; rw [hnil, List.append_nil] at hm; exact hne_len (congr_arg List.length hm)
        rw [← hm] at hndB hlastB
        rw [List.getLast?_append_of_ne_nil _ hm_ne] at hlastB
        have hw_m : w ∈ m := List.mem_of_getLast? hlastB
        exact List.nodup_append.mp hndB |>.2.2 w (p.takeUntil w hw_mem).end_mem_support w hw_m rfl
      · have hndA := (hp.1.takeUntil hw_mem).support_nodup
        have hcomb : r1.support ++ ((p.dropUntil v hv_mem).dropUntil w hw_drop).support.tail =
            (p.takeUntil w hw_mem).support ++ (p.dropUntil w hw_mem).support.tail := h2.trans h1.symm
        have hpre : r1.support <+: (p.takeUntil w hw_mem).support := by
          rcases List.append_eq_append_iff.mp hcomb with ⟨m, hm1, _⟩ | ⟨m, hm1, _⟩
          · exact ⟨m, hm1.symm⟩
          · have := congr_arg List.length hm1; rw [List.length_append] at this; omega
        rcases hpre with ⟨m, hm⟩
        have hm_ne : m ≠ [] := by
          intro hnil; rw [hnil, List.append_nil] at hm; exact hne_len (congr_arg List.length hm).symm
        rw [← hm] at hndA hlastA
        rw [List.getLast?_append_of_ne_nil _ hm_ne] at hlastA
        have hw_m : w ∈ m := List.mem_of_getLast? hlastA
        exact List.nodup_append.mp hndA |>.2.2 w r1.end_mem_support w hw_m rfl
    have hsup1 := (p.takeUntil w hw_mem).length_support
    have hsup2 := r1.length_support
    have hfw : f w ≤ f v := hvmax w hwN
    dsimp [f] at hfw
    rw [dif_pos hw_mem, dif_pos hv_mem] at hfw
    have hq_def : q.length = (p.takeUntil v hv_mem).length := rfl
    omega
  have ha_not_N : a ∉ N := by
    dsimp [N]
    rw [G.mem_neighborFinset]
    exact fun h => G.ne_of_adj h rfl
  have hsub2 : insert a N ⊆ q.support.toFinset := by
    intro w hw
    rw [Finset.mem_insert] at hw
    rcases hw with rfl | hwN
    · exact List.mem_toFinset.mpr q.start_mem_support
    · exact hNsub hwN
  have hqcard : k + 1 ≤ q.support.toFinset.card := by
    have h1 := Finset.card_le_card hsub2
    rw [Finset.card_insert_of_notMem ha_not_N] at h1
    omega
  have hqlen : k ≤ q.length := by
    have h2 : q.support.toFinset.card = q.length + 1 := path_card_support (hp.1.takeUntil hv_mem)
    omega
  have hcyc : (q.concat hadj_av.symm).IsCycle :=
    cycle_of_path_concat_adj (q := q) (hp.1.takeUntil hv_mem) (by omega) hadj_av.symm
  have hle := hc.2 a (q.concat hadj_av.symm) hcyc
  rw [SimpleGraph.Walk.length_concat] at hle
  omega

private lemma longest_cycle_le_longest_path_succ {n : ℕ} {G : SimpleGraph (Fin n)} {a b u : Fin n}
    {p : G.Walk a b} {c : G.Walk u u}
    (hp : OMA.S_longest_path_longest_cycle_common_vertices_k_connected.IsLongestPath G p)
    (hc : OMA.S_longest_path_longest_cycle_common_vertices_k_connected.IsLongestCycle G c) :
    c.length ≤ p.length + 1 := by
  cases c with
  | nil =>
    have h3 := hc.1.three_le_length
    simp at h3
  | @cons _ v _ huv q =>
    have hq_path : q.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      have hnd := hc.1.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hnd
      exact hnd
    have hle := hp.2 v u q hq_path
    simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma pigeonhole_of_large_sum {n k : ℕ} {G : SimpleGraph (Fin n)} {a b u : Fin n}
    {p : G.Walk a b} {c : G.Walk u u}
    (hp : OMA.S_longest_path_longest_cycle_common_vertices_k_connected.IsLongestPath G p)
    (hc : OMA.S_longest_path_longest_cycle_common_vertices_k_connected.IsLongestCycle G c)
    (hlarge : n + k ≤ p.length + 1 + c.length) :
    k ≤ (p.support.toFinset ∩ c.support.toFinset).card := by
  have hcardP : p.support.toFinset.card = p.length + 1 := path_card_support hp.1
  have hcardC : c.support.toFinset.card = c.length := cycle_card_support hc.1
  have hunion : (p.support.toFinset ∪ c.support.toFinset).card ≤ n := by
    have h1 := Finset.card_le_univ (p.support.toFinset ∪ c.support.toFinset)
    rwa [Fintype.card_fin] at h1
  have hiu := Finset.card_union_add_card_inter p.support.toFinset c.support.toFinset
  omega

/-! ## Part 3: Walk splitting, cycle splitting, and cycle/path splicing -/

private lemma mem_support_and_ne_start_of_mem_tail {V : Type} {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) {w : V} (hw : w ∈ p.support.tail) :
    w ∈ p.support ∧ w ≠ a ∧ p.support.tail.Nodup := by
  have hnd : (a :: p.support.tail).Nodup := by
    rw [← walk_support_cons_tail p]
    exact hp.support_nodup
  rcases List.nodup_cons.mp hnd with ⟨ha_not, htail_nd⟩
  refine ⟨?_, ?_, htail_nd⟩
  · rw [walk_support_cons_tail p]
    exact List.mem_cons_of_mem a hw
  · rintro rfl
    exact ha_not hw

private lemma isPath_append_of_inter_eq {V : Type} {G : SimpleGraph V} {a b c : V}
    {p : G.Walk a b} {q : G.Walk b c} (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ w, w ∈ p.support → w ∈ q.support → w = b) :
    (p.append q).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
  have hq_nodup : (b :: q.support.tail).Nodup := by
    rw [← walk_support_cons_tail q]
    exact hq.support_nodup
  rcases List.nodup_cons.mp hq_nodup with ⟨hb_not_tail, hq_tail_nodup⟩
  refine List.nodup_append.mpr ⟨hp.support_nodup, hq_tail_nodup, ?_⟩
  intro w hwp w' hw'q heq
  subst heq
  have hwq : w ∈ q.support := by
    rw [walk_support_cons_tail q]
    exact List.mem_cons_of_mem b hw'q
  have hwb : w = b := hinter w hwp hwq
  subst hwb
  exact hb_not_tail hw'q

private lemma disjoint_edges_of_inter_le_one {V : Type} {G : SimpleGraph V} {a b c d : V}
    (p : G.Walk a b) (q : G.Walk c d)
    (hinter : ∀ x y, x ∈ p.support → x ∈ q.support → y ∈ p.support → y ∈ q.support → x = y) :
    ∀ e₁ ∈ p.edges, ∀ e₂ ∈ q.edges, e₁ ≠ e₂ := by
  intro e₁ he₁ e₂ he₂ heq
  subst heq
  induction e₁ using Sym2.ind with
  | _ x y =>
  have hadj : G.Adj x y := p.adj_of_mem_edges he₁
  have hne : x ≠ y := G.ne_of_adj hadj
  exact hne (hinter x y
    (p.fst_mem_support_of_mem_edges he₁) (q.fst_mem_support_of_mem_edges he₂)
    (p.snd_mem_support_of_mem_edges he₁) (q.snd_mem_support_of_mem_edges he₂))

-- Adapted from reductions/smith-longest-cycles-conjecture.R1.lean
private lemma splice_three_paths_isCycle {V : Type} {G : SimpleGraph V} {v₁ v₂ v₃ : V}
    {p₁ : G.Walk v₁ v₂} {p₂ : G.Walk v₂ v₃} {p₃ : G.Walk v₃ v₁}
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath) (hp₃ : p₃.IsPath)
    (h12_ne : v₁ ≠ v₂)
    (h12 : ∀ w, w ∈ p₁.support → w ∈ p₂.support → w = v₂)
    (h23 : ∀ w, w ∈ p₂.support → w ∈ p₃.support → w = v₃)
    (h13 : ∀ w, w ∈ p₁.support → w ∈ p₃.support → w = v₁) :
    ((p₁.append p₂).append p₃).IsCycle := by
  rw [SimpleGraph.Walk.isCycle_def]
  have hlen_pos : 1 ≤ ((p₁.append p₂).append p₃).length := by
    have hp₁_pos := walk_pos_of_ne p₁ h12_ne
    simp only [SimpleGraph.Walk.length_append]
    omega
  have hne_nil : (p₁.append p₂).append p₃ ≠ SimpleGraph.Walk.nil := by
    intro hnil
    rw [hnil] at hlen_pos
    simp at hlen_pos
  have htrail : ((p₁.append p₂).append p₃).IsTrail := by
    rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_append,
      SimpleGraph.Walk.edges_append]
    have he12 : (p₁.edges ++ p₂.edges).Nodup :=
      List.nodup_append.mpr ⟨SimpleGraph.Walk.isTrail_def _ |>.mp hp₁.isTrail,
        SimpleGraph.Walk.isTrail_def _ |>.mp hp₂.isTrail,
        disjoint_edges_of_inter_le_one p₁ p₂
          (fun x y hx1 hx2 hy1 hy2 => (h12 x hx1 hx2).trans (h12 y hy1 hy2).symm)⟩
    refine List.nodup_append.mpr ⟨he12, SimpleGraph.Walk.isTrail_def _ |>.mp hp₃.isTrail, ?_⟩
    intro e₁ he₁₂ e₂ he₃
    rcases List.mem_append.mp he₁₂ with he₁ | he₂
    · exact disjoint_edges_of_inter_le_one p₁ p₃
        (fun x y hx1 hx3 hy1 hy3 => (h13 x hx1 hx3).trans (h13 y hy1 hy3).symm) e₁ he₁ e₂ he₃
    · exact disjoint_edges_of_inter_le_one p₂ p₃
        (fun x y hx2 hx3 hy2 hy3 => (h23 x hx2 hx3).trans (h23 y hy2 hy3).symm) e₁ he₂ e₂ he₃
  have htail_eq : ((p₁.append p₂).append p₃).support.tail =
      (p₁.support.tail ++ p₂.support.tail) ++ p₃.support.tail := by
    rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_append,
      walk_support_cons_tail p₁, List.cons_append, List.cons_append, List.tail_cons]
    rfl
  have hnd1 : p₁.support.tail.Nodup := by
    have h := hp₁.support_nodup; rw [walk_support_cons_tail p₁] at h; exact (List.nodup_cons.mp h).2
  have hnd2 : p₂.support.tail.Nodup := by
    have h := hp₂.support_nodup; rw [walk_support_cons_tail p₂] at h; exact (List.nodup_cons.mp h).2
  have hnd3 : p₃.support.tail.Nodup := by
    have h := hp₃.support_nodup; rw [walk_support_cons_tail p₃] at h; exact (List.nodup_cons.mp h).2
  have hnd12 : (p₁.support.tail ++ p₂.support.tail).Nodup := by
    refine List.nodup_append.mpr ⟨hnd1, hnd2, ?_⟩
    intro w hw1 w' hw2 heq
    subst heq
    rcases mem_support_and_ne_start_of_mem_tail hp₁ hw1 with ⟨hw1', _, _⟩
    rcases mem_support_and_ne_start_of_mem_tail hp₂ hw2 with ⟨hw2', hne2, _⟩
    exact hne2 (h12 w hw1' hw2')
  have hnd123 : ((p₁.support.tail ++ p₂.support.tail) ++ p₃.support.tail).Nodup := by
    refine List.nodup_append.mpr ⟨hnd12, hnd3, ?_⟩
    intro w hw12 w' hw3 heq
    subst heq
    rcases mem_support_and_ne_start_of_mem_tail hp₃ hw3 with ⟨hw3', hne3, _⟩
    rcases List.mem_append.mp hw12 with hw1 | hw2
    · rcases mem_support_and_ne_start_of_mem_tail hp₁ hw1 with ⟨hw1', hne1, _⟩
      exact hne1 (h13 w hw1' hw3')
    · rcases mem_support_and_ne_start_of_mem_tail hp₂ hw2 with ⟨hw2', _, _⟩
      exact hne3 (h23 w hw2' hw3')
  rw [← htail_eq] at hnd123
  exact ⟨htrail, hne_nil, hnd123⟩

private lemma splice_four_paths_isCycle {V : Type} {G : SimpleGraph V} {v₁ v₂ v₃ v₄ : V}
    {p₁ : G.Walk v₁ v₂} {p₂ : G.Walk v₂ v₃} {p₃ : G.Walk v₃ v₄} {p₄ : G.Walk v₄ v₁}
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath) (hp₃ : p₃.IsPath) (hp₄ : p₄.IsPath)
    (h12 : ∀ w, w ∈ p₁.support → w ∈ p₂.support → w = v₂)
    (h23 : ∀ w, w ∈ p₂.support → w ∈ p₃.support → w = v₃)
    (h34 : ∀ w, w ∈ p₃.support → w ∈ p₄.support → w = v₄)
    (h41 : ∀ w, w ∈ p₄.support → w ∈ p₁.support → w = v₁)
    (h13 : ∀ w, w ∈ p₁.support → w ∉ p₃.support)
    (h24 : ∀ w, w ∈ p₂.support → w ∉ p₄.support) :
    (((p₁.append p₂).append p₃).append p₄).IsCycle := by
  have hp12 : (p₁.append p₂).IsPath := isPath_append_of_inter_eq hp₁ hp₂ h12
  have h12_3 : ∀ w, w ∈ (p₁.append p₂).support → w ∈ p₃.support → w = v₃ := by
    intro w hw12 hw3
    rw [SimpleGraph.Walk.support_append] at hw12
    rcases List.mem_append.mp hw12 with hw1 | hw2
    · exact False.elim (h13 w hw1 hw3)
    · exact h23 w (mem_support_and_ne_start_of_mem_tail hp₂ hw2).1 hw3
  have h12_4 : ∀ w, w ∈ (p₁.append p₂).support → w ∈ p₄.support → w = v₁ := by
    intro w hw12 hw4
    rw [SimpleGraph.Walk.support_append] at hw12
    rcases List.mem_append.mp hw12 with hw1 | hw2
    · exact h41 w hw4 hw1
    · exact False.elim (h24 w (mem_support_and_ne_start_of_mem_tail hp₂ hw2).1 hw4)
  have h13_ne : v₁ ≠ v₃ := fun heq =>
    h13 v₁ p₁.start_mem_support (heq ▸ p₃.start_mem_support)
  exact splice_three_paths_isCycle hp12 hp₃ hp₄ h13_ne h12_3 h34 h12_4

private lemma splice_two_paths_isCycle {V : Type} {G : SimpleGraph V} {x y : V}
    {p : G.Walk x y} {q : G.Walk y x}
    (hp : p.IsPath) (hq : q.IsPath) (hp2 : 2 ≤ p.length) (hxy : x ≠ y)
    (hinter : ∀ w, w ∈ p.support → w ∈ q.support → w = x ∨ w = y) :
    (p.append q).IsCycle := by
  cases p with
  | nil => simp at hp2
  | @cons _ z _ hxz p' =>
    have hxz_ne : x ≠ z := G.ne_of_adj hxz
    have hzy_ne : z ≠ y := by
      rintro rfl
      cases p' with
      | nil => simp at hp2
      | @cons _ w _ hzw r =>
        have hnd := hp.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        have hz_in : z ∈ (SimpleGraph.Walk.cons hzw r).support.tail :=
          end_mem_tail_support_of_pos (SimpleGraph.Walk.cons hzw r) (Nat.succ_pos _)
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hz_in
        exact hnd.2.1 hz_in
    let e : G.Walk x z := SimpleGraph.Walk.cons hxz SimpleGraph.Walk.nil
    have he_path : e.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      simp [e, hxz_ne]
    have hp'_path : p'.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      have hnd := hp.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.2
    have hnd_cons := hp.support_nodup
    simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd_cons
    have heq_walk : (e.append p').append q = (SimpleGraph.Walk.cons hxz p').append q := rfl
    rw [← heq_walk]
    refine splice_three_paths_isCycle he_path hp'_path hq hxz_ne ?_ ?_ ?_
    · intro w hwe hwp'
      simp only [e, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hwe
      rcases hwe with rfl | rfl
      · exact False.elim (hnd_cons.1 hwp')
      · rfl
    · intro w hwp' hwq
      have hwp : w ∈ (SimpleGraph.Walk.cons hxz p').support :=
        List.mem_cons_of_mem x hwp'
      rcases hinter w hwp hwq with rfl | rfl
      · exact False.elim (hnd_cons.1 hwp')
      · rfl
    · intro w hwe hwq
      simp only [e, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hwe
      rcases hwe with hwx | hwz
      · exact hwx
      · have hwp : z ∈ (SimpleGraph.Walk.cons hxz p').support :=
          List.mem_cons_of_mem x p'.start_mem_support
        rcases hinter z hwp (hwz ▸ hwq) with hzx | hzy
        · exact False.elim (hxz_ne hzx.symm)
        · exact False.elim (hzy_ne hzy)

private lemma cycle_split_two_arcs {n : ℕ} {G : SimpleGraph (Fin n)} {u x y : Fin n}
    {c : G.Walk u u} (hc : c.IsCycle) (hx : x ∈ c.support) (hy : y ∈ c.support) (hxy : x ≠ y) :
    ∃ (c₁ : G.Walk x y) (c₂ : G.Walk y x),
      c₁.IsPath ∧ c₂.IsPath ∧
      1 ≤ c₁.length ∧ 1 ≤ c₂.length ∧
      c₁.length + c₂.length = c.length ∧
      (∀ w, w ∈ c.support ↔ w ∈ c₁.support ∨ w ∈ c₂.support) ∧
      (∀ w, w ∈ c₁.support → w ∈ c₂.support → w = x ∨ w = y) := by
  let c' : G.Walk x x := c.rotate x hx
  have hc' : c'.IsCycle := hc.rotate hx
  have hlen' : c'.length = c.length := SimpleGraph.Walk.length_rotate c x hx
  have hfin_eq : c'.support.toFinset = c.support.toFinset := by
    rw [cycle_support_toFinset_eq_tail hc', cycle_support_toFinset_eq_tail hc]
    ext w
    simp only [List.mem_toFinset]
    exact (SimpleGraph.Walk.support_rotate c x hx).mem_iff
  have hmem_iff : ∀ w, w ∈ c'.support ↔ w ∈ c.support := by
    intro w
    rw [← List.mem_toFinset, ← List.mem_toFinset, hfin_eq]
  have hy' : y ∈ c'.support := (hmem_iff y).mpr hy
  let p₁ : G.Walk x y := c'.takeUntil y hy'
  let q₂ : G.Walk y x := c'.dropUntil y hy'
  have hspec : p₁.append q₂ = c' := c'.take_spec hy'
  have hlen_sum : p₁.length + q₂.length = c.length := by
    rw [← SimpleGraph.Walk.length_append, hspec, hlen']
  have hp₁_pos : 1 ≤ p₁.length := walk_pos_of_ne p₁ hxy
  have hq₂_pos : 1 ≤ q₂.length := walk_pos_of_ne q₂ hxy.symm
  have htail_eq : c'.support.tail = p₁.support.tail ++ q₂.support.tail := by
    have hsup := congr_arg SimpleGraph.Walk.support hspec
    rw [SimpleGraph.Walk.support_append, walk_support_cons_tail p₁, List.cons_append,
      walk_support_cons_tail c'] at hsup
    exact List.cons.inj hsup |>.2.symm
  have htail_nodup : (p₁.support.tail ++ q₂.support.tail).Nodup := by
    rw [← htail_eq]
    exact hc'.support_nodup
  rcases List.nodup_append.mp htail_nodup with ⟨hp₁_tail_nd, hq₂_tail_nd, hdisj_tails⟩
  have hx_in_q₂ : x ∈ q₂.support.tail := end_mem_tail_support_of_pos q₂ hq₂_pos
  have hy_in_p₁ : y ∈ p₁.support.tail := end_mem_tail_support_of_pos p₁ hp₁_pos
  have hp₁_path : p₁.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, walk_support_cons_tail p₁, List.nodup_cons]
    exact ⟨fun hx_p₁ => hdisj_tails x hx_p₁ x hx_in_q₂ rfl, hp₁_tail_nd⟩
  have hq₂_path : q₂.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, walk_support_cons_tail q₂, List.nodup_cons]
    exact ⟨fun hy_q₂ => hdisj_tails y hy_in_p₁ y hy_q₂ rfl, hq₂_tail_nd⟩
  refine ⟨p₁, q₂, hp₁_path, hq₂_path, hp₁_pos, hq₂_pos, hlen_sum, ?_, ?_⟩
  · intro w
    rw [← hmem_iff w, ← hspec, SimpleGraph.Walk.support_append, List.mem_append]
    constructor
    · rintro (hw1 | hw2)
      · exact Or.inl hw1
      · exact Or.inr (by rw [walk_support_cons_tail q₂]; exact List.mem_cons_of_mem y hw2)
    · rintro (hw1 | hw2)
      · exact Or.inl hw1
      · rw [walk_support_cons_tail q₂, List.mem_cons] at hw2
        rcases hw2 with rfl | hw2'
        · exact Or.inl p₁.end_mem_support
        · exact Or.inr hw2'
  · intro w hw1 hw2
    rw [walk_support_cons_tail p₁, List.mem_cons] at hw1
    rw [walk_support_cons_tail q₂, List.mem_cons] at hw2
    rcases hw1 with rfl | hw1'
    · exact Or.inl rfl
    · rcases hw2 with rfl | hw2'
      · exact Or.inr rfl
      · exact False.elim (hdisj_tails w hw1' w hw2' rfl)

private lemma path_split_at {V : Type} {G : SimpleGraph V} {a b x : V}
    {p : G.Walk a b} (hp : p.IsPath) (hx : x ∈ p.support) :
    ∃ (p₁ : G.Walk a x) (p₂ : G.Walk x b),
      p₁.IsPath ∧ p₂.IsPath ∧
      p₁.length + p₂.length = p.length ∧
      (∀ w, w ∈ p.support ↔ w ∈ p₁.support ∨ w ∈ p₂.support) ∧
      (∀ w, w ∈ p₁.support → w ∈ p₂.support → w = x) := by
  let p₁ : G.Walk a x := p.takeUntil x hx
  let p₂ : G.Walk x b := p.dropUntil x hx
  have hspec : p₁.append p₂ = p := p.take_spec hx
  have hlen : p₁.length + p₂.length = p.length := by
    rw [← SimpleGraph.Walk.length_append, hspec]
  have hnd : (p₁.support ++ p₂.support.tail).Nodup := by
    rw [← SimpleGraph.Walk.support_append, hspec]
    exact hp.support_nodup
  rcases List.nodup_append.mp hnd with ⟨_, _, hdisj⟩
  refine ⟨p₁, p₂, hp.takeUntil hx, hp.dropUntil hx, hlen, ?_, ?_⟩
  · intro w
    rw [← hspec, SimpleGraph.Walk.support_append, List.mem_append]
    constructor
    · rintro (h1 | h2)
      · exact Or.inl h1
      · exact Or.inr (by rw [walk_support_cons_tail p₂]; exact List.mem_cons_of_mem x h2)
    · rintro (h1 | h2)
      · exact Or.inl h1
      · rw [walk_support_cons_tail p₂, List.mem_cons] at h2
        rcases h2 with rfl | h2'
        · exact Or.inl p₁.end_mem_support
        · exact Or.inr h2'
  · intro w hw1 hw2
    rw [walk_support_cons_tail p₂, List.mem_cons] at hw2
    rcases hw2 with rfl | hw2'
    · rfl
    · exact False.elim (hdisj w hw1 w hw2' rfl)

private lemma path_split_two_ordered {V : Type} {G : SimpleGraph V} {a b x y : V}
    {p : G.Walk a b} (hp : p.IsPath) (hx : x ∈ p.support) (hy : y ∈ p.support) (hxy : x ≠ y) :
    (∃ (A : G.Walk a x) (B : G.Walk x y) (D : G.Walk y b),
      A.IsPath ∧ B.IsPath ∧ D.IsPath ∧ 1 ≤ B.length ∧
      A.length + B.length + D.length = p.length ∧
      (∀ w, w ∈ p.support ↔ w ∈ A.support ∨ w ∈ B.support ∨ w ∈ D.support) ∧
      (∀ w, w ∈ A.support → w ∈ B.support → w = x) ∧
      (∀ w, w ∈ B.support → w ∈ D.support → w = y) ∧
      (∀ w, w ∈ A.support → w ∉ D.support)) ∨
    (∃ (A : G.Walk a y) (B : G.Walk y x) (D : G.Walk x b),
      A.IsPath ∧ B.IsPath ∧ D.IsPath ∧ 1 ≤ B.length ∧
      A.length + B.length + D.length = p.length ∧
      (∀ w, w ∈ p.support ↔ w ∈ A.support ∨ w ∈ B.support ∨ w ∈ D.support) ∧
      (∀ w, w ∈ A.support → w ∈ B.support → w = y) ∧
      (∀ w, w ∈ B.support → w ∈ D.support → w = x) ∧
      (∀ w, w ∈ A.support → w ∉ D.support)) := by
  obtain ⟨p₁, p₂, hp₁, hp₂, hlen12, hmem12, hinter12⟩ := path_split_at hp hx
  rcases (hmem12 y).mp hy with hy1 | hy2
  · -- y is in p₁ (before x)
    obtain ⟨A, B, hA, hB, hlenAB, hmemAB, hinterAB⟩ := path_split_at hp₁ hy1
    refine Or.inr ⟨A, B, p₂, hA, hB, hp₂, walk_pos_of_ne B hxy.symm, by omega, ?_, hinterAB, ?_, ?_⟩
    · intro w; rw [hmem12 w, hmemAB w, or_assoc]
    · intro w hwB hwD
      exact hinter12 w ((hmemAB w).mpr (Or.inr hwB)) hwD
    · intro w hwA hwD
      have hwx : w = x := hinter12 w ((hmemAB w).mpr (Or.inl hwA)) hwD
      have hxy' : x = y := hinterAB x (hwx ▸ hwA) B.end_mem_support
      exact hxy hxy'
  · -- y is in p₂ (after x)
    obtain ⟨B, D, hB, hD, hlenBD, hmemBD, hinterBD⟩ := path_split_at hp₂ hy2
    refine Or.inl ⟨p₁, B, D, hp₁, hB, hD, walk_pos_of_ne B hxy, by omega, ?_, ?_, hinterBD, ?_⟩
    · intro w; rw [hmem12 w, hmemBD w]
    · intro w hwA hwB
      exact hinter12 w hwA ((hmemBD w).mpr (Or.inl hwB))
    · intro w hwA hwD
      have hwx : w = x := hinter12 w hwA ((hmemBD w).mpr (Or.inr hwD))
      have hxy' : x = y := hinterBD x B.start_mem_support (hwx ▸ hwD)
      exact hxy hxy'

/-! ## Part 4: Shortest avoiding bridges and 2-connected Menger augmentation -/

-- Adapted from reductions/smith-longest-cycles-conjecture.R1.lean
private lemma exists_walk_avoiding_finset {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : OMA.S_longest_path_longest_cycle_common_vertices_k_connected.IsKConnected G k)
    {S U T : Finset (Fin n)} (hScard : S.card < k)
    (hUne : U.Nonempty) (hTne : T.Nonempty)
    (hUS : Disjoint U S) (hTS : Disjoint T S) :
    ∃ m : ℕ, ∃ u ∈ U, ∃ t ∈ T, ∃ r : G.Walk u t,
      r.IsPath ∧ r.length = m ∧ ∀ w ∈ r.support, w ∉ S := by
  obtain ⟨u₀, hu₀⟩ := hUne
  obtain ⟨t₀, ht₀⟩ := hTne
  have hu₀S : u₀ ∉ (S : Set (Fin n)) := Finset.disjoint_left.mp hUS hu₀
  have ht₀S : t₀ ∉ (S : Set (Fin n)) := Finset.disjoint_left.mp hTS ht₀
  obtain ⟨p_ind⟩ := hconn.2 S hScard ⟨u₀, hu₀S⟩ ⟨t₀, ht₀S⟩
  have hlift : ∀ {a b : ↑((S : Set (Fin n))ᶜ)}
      (_ : (G.induce ((S : Set (Fin n))ᶜ)).Walk a b),
      ∃ q : G.Walk a.1 b.1, ∀ w ∈ q.support, w ∉ S := by
    intro a b q
    induction q with
    | @nil x =>
      refine ⟨SimpleGraph.Walk.nil, ?_⟩
      intro w hw
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
      rw [hw]
      exact x.2
    | @cons x y _ hxy _ ih =>
      obtain ⟨q', hq'⟩ := ih
      have hxy' : G.Adj x.1 y.1 := hxy
      refine ⟨SimpleGraph.Walk.cons hxy' q', ?_⟩
      intro w hw
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
      rcases hw with hwx | hw'
      · rw [hwx]; exact x.2
      · exact hq' w hw'
  obtain ⟨p₀, hp₀_avoid⟩ := hlift p_ind
  let r₀ : G.Walk u₀ t₀ := (p₀.toPath : G.Walk u₀ t₀)
  refine ⟨r₀.length, u₀, hu₀, t₀, ht₀, r₀, p₀.toPath.2, rfl, ?_⟩
  intro w hw
  exact hp₀_avoid w (SimpleGraph.Walk.support_toPath_subset_support p₀ hw)

private lemma shortest_walk_avoiding_finset {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : OMA.S_longest_path_longest_cycle_common_vertices_k_connected.IsKConnected G k)
    {S U T : Finset (Fin n)} (hScard : S.card < k)
    (hUne : U.Nonempty) (hTne : T.Nonempty) (hUT : Disjoint U T)
    (hUS : Disjoint U S) (hTS : Disjoint T S) :
    ∃ u ∈ U, ∃ t ∈ T, ∃ r : G.Walk u t,
      r.IsPath ∧ 1 ≤ r.length ∧ (∀ w ∈ r.support, w ∉ S) ∧
      (∀ w ∈ r.support, w ∈ U → w = u) ∧
      (∀ w ∈ r.support, w ∈ T → w = t) := by
  have hex := exists_walk_avoiding_finset hconn hScard hUne hTne hUS hTS
  let m₀ : ℕ := Nat.find hex
  obtain ⟨u, huU, t, htT, r, hrPath, hrLen, hrAvoid⟩ := Nat.find_spec hex
  have hut_ne : u ≠ t := fun h => Finset.disjoint_left.mp hUT huU (h ▸ htT)
  refine ⟨u, huU, t, htT, r, hrPath, walk_pos_of_ne r hut_ne, hrAvoid, ?_, ?_⟩
  · intro w hw hwu
    by_contra hne
    let r' : G.Walk w t := r.dropUntil w hw
    have hr'_lt : r'.length < m₀ := by
      have hsp := congr_arg SimpleGraph.Walk.length (r.take_spec hw)
      rw [SimpleGraph.Walk.length_append, hrLen] at hsp
      have hpos : 1 ≤ (r.takeUntil w hw).length :=
        walk_pos_of_ne (r.takeUntil w hw) (Ne.symm hne)
      dsimp [r', m₀] at hsp ⊢
      omega
    exact Nat.find_min hex hr'_lt ⟨w, hwu, t, htT, r', hrPath.dropUntil hw, rfl,
      fun z hz => hrAvoid z (SimpleGraph.Walk.support_dropUntil_subset_support r hw hz)⟩
  · intro w hw hwt
    by_contra hne
    let r' : G.Walk u w := r.takeUntil w hw
    have hr'_lt : r'.length < m₀ := by
      have hsp := congr_arg SimpleGraph.Walk.length (r.take_spec hw)
      rw [SimpleGraph.Walk.length_append, hrLen] at hsp
      have hpos : 1 ≤ (r.dropUntil w hw).length :=
        walk_pos_of_ne (r.dropUntil w hw) hne
      dsimp [r', m₀] at hsp ⊢
      omega
    exact Nat.find_min hex hr'_lt ⟨u, huU, w, hwt, r', hrPath.takeUntil hw, rfl,
      fun z hz => hrAvoid z (SimpleGraph.Walk.support_takeUntil_subset_support r hw hz)⟩

private lemma menger_two_step {n : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : OMA.S_longest_path_longest_cycle_common_vertices_k_connected.IsKConnected G 2)
    {C D : Finset (Fin n)} (hCD : Disjoint C D) (hD2 : 2 ≤ D.card) :
    ∀ (m : ℕ) {x d₀ c₁ c₂ y : Fin n} (sfx : G.Walk x d₀)
      (q₁ : G.Walk c₁ y) (q₂ : G.Walk c₂ x),
      sfx.length = m →
      sfx.IsPath → d₀ ∈ D →
      (∀ w ∈ sfx.support, w ∉ C) →
      (∀ w ∈ sfx.support, w ∈ D → w = d₀) →
      c₁ ∈ C → c₂ ∈ C → G.Adj y x →
      q₁.IsPath → q₂.IsPath →
      (∀ w, w ∈ q₁.support → w ∉ q₂.support) →
      (∀ w ∈ q₁.support, w ∈ C → w = c₁) →
      (∀ w ∈ q₁.support, w ∉ D) →
      (∀ w ∈ q₁.support, w ∉ sfx.support) →
      (∀ w ∈ q₂.support, w ∈ C → w = c₂) →
      (∀ w ∈ q₂.support, w ∈ D → w = x) →
      (∀ w ∈ q₂.support, w ∈ sfx.support → w = x) →
      ∃ (ca da cb db : Fin n) (P : G.Walk ca da) (Q : G.Walk cb db),
        ca ∈ C ∧ da ∈ D ∧ cb ∈ C ∧ db ∈ D ∧
        P.IsPath ∧ Q.IsPath ∧
        (∀ w, w ∈ P.support → w ∉ Q.support) ∧
        (∀ w ∈ P.support, w ∈ C → w = ca) ∧
        (∀ w ∈ P.support, w ∈ D → w = da) ∧
        (∀ w ∈ Q.support, w ∈ C → w = cb) ∧
        (∀ w ∈ Q.support, w ∈ D → w = db) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
  intro x d₀ c₁ c₂ y sfx q₁ q₂ hm hsfx_path hd₀ hsfx_notC hsfx_D
    hc₁ hc₂ hadj_yx hq₁_path hq₂_path hq_disj
    hq₁_C hq₁_notD hq₁_notSfx hq₂_C hq₂_D hq₂_Sfx
  let U : Finset (Fin n) := (q₁.support.toFinset ∪ q₂.support.toFinset ∪ C).erase x
  let T : Finset (Fin n) := (D ∪ sfx.support.toFinset).erase x
  have hy_ne_x : y ≠ x := G.ne_of_adj hadj_yx
  have hUne : U.Nonempty := by
    refine ⟨y, Finset.mem_erase.mpr ⟨hy_ne_x, ?_⟩⟩
    simp only [Finset.mem_union, List.mem_toFinset]
    exact Or.inl (Or.inl q₁.end_mem_support)
  have hTne : T.Nonempty := by
    have hcard_er : 1 ≤ (D.erase x).card := by
      by_cases hxD : x ∈ D
      · rw [Finset.card_erase_of_mem hxD]; omega
      · rw [Finset.erase_eq_of_notMem hxD]; omega
    obtain ⟨d', hd'⟩ := Finset.card_pos.mp hcard_er
    rw [Finset.mem_erase] at hd'
    exact ⟨d', Finset.mem_erase.mpr ⟨hd'.1, Finset.mem_union_left _ hd'.2⟩⟩
  have hUT : Disjoint U T := by
    rw [Finset.disjoint_left]
    intro w hwU hwT
    rcases Finset.mem_erase.mp hwU with ⟨hw_ne_x, hwU'⟩
    rcases Finset.mem_erase.mp hwT with ⟨_, hwT'⟩
    simp only [Finset.mem_union, List.mem_toFinset] at hwU' hwT'
    rcases hwU' with (hw_q₁ | hw_q₂) | hw_C
    · rcases hwT' with hw_D | hw_sfx
      · exact hq₁_notD w hw_q₁ hw_D
      · exact hq₁_notSfx w hw_q₁ hw_sfx
    · rcases hwT' with hw_D | hw_sfx
      · exact hw_ne_x (hq₂_D w hw_q₂ hw_D)
      · exact hw_ne_x (hq₂_Sfx w hw_q₂ hw_sfx)
    · rcases hwT' with hw_D | hw_sfx
      · exact Finset.disjoint_left.mp hCD hw_C hw_D
      · exact hsfx_notC w hw_sfx hw_C
  have hUS : Disjoint U {x} := Finset.disjoint_singleton_right.mpr (Finset.notMem_erase x _)
  have hTS : Disjoint T {x} := Finset.disjoint_singleton_right.mpr (Finset.notMem_erase x _)
  have hScard : ({x} : Finset (Fin n)).card < 2 := by simp
  obtain ⟨u, huU, t, htT, r, hrPath, _, hrAvoid, hrOnlyU, hrOnlyT⟩ :=
    shortest_walk_avoiding_finset hconn hScard hUne hTne hUT hUS hTS
  have hr_not_x : ∀ w ∈ r.support, w ≠ x := fun w hw hwx =>
    hrAvoid w hw (Finset.mem_singleton.mpr hwx)
  have ht_ne_x : t ≠ x := (Finset.mem_erase.mp htT).1
  have hAB : ∃ (ca cb : Fin n) (A : G.Walk ca x) (B : G.Walk cb t),
      ca ∈ C ∧ cb ∈ C ∧ A.IsPath ∧ B.IsPath ∧
      (∀ w, w ∈ A.support → w ∉ B.support) ∧
      (∀ w ∈ A.support, w ∈ C → w = ca) ∧
      (∀ w ∈ A.support, w ∈ D → w = x) ∧
      (∀ w ∈ A.support, w ∈ sfx.support → w = x) ∧
      (∀ w ∈ B.support, w ∈ C → w = cb) ∧
      (∀ w ∈ B.support, w ∈ D → w = t) ∧
      (∀ w ∈ B.support, w ∈ sfx.support → w = t) := by
    by_cases hu1 : u ∈ q₁.support
    · let pre : G.Walk c₁ u := q₁.takeUntil u hu1
      have hpre_sub : ∀ w ∈ pre.support, w ∈ q₁.support :=
        SimpleGraph.Walk.support_takeUntil_subset_support q₁ hu1
      let B : G.Walk c₁ t := pre.append r
      have hB_path : B.IsPath := by
        refine isPath_append_of_inter_eq (hq₁_path.takeUntil hu1) hrPath ?_
        intro w hwp hwr
        have hwU : w ∈ U := Finset.mem_erase.mpr ⟨hr_not_x w hwr,
          Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr (hpre_sub w hwp)))⟩
        exact hrOnlyU w hwr hwU
      refine ⟨c₂, c₁, q₂, B, hc₂, hc₁, hq₂_path, hB_path, ?_, hq₂_C, hq₂_D, hq₂_Sfx, ?_, ?_, ?_⟩
      · intro w hwA hwB
        rw [SimpleGraph.Walk.support_append] at hwB
        rcases List.mem_append.mp hwB with hwp | hwr_tail
        · exact hq_disj w (hpre_sub w hwp) hwA
        · rcases mem_support_and_ne_start_of_mem_tail hrPath hwr_tail with ⟨hwr, hwu, _⟩
          have hwU : w ∈ U := Finset.mem_erase.mpr ⟨hr_not_x w hwr,
            Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr hwA))⟩
          exact hwu (hrOnlyU w hwr hwU)
      · intro w hwB hwC
        rw [SimpleGraph.Walk.support_append] at hwB
        rcases List.mem_append.mp hwB with hwp | hwr_tail
        · exact hq₁_C w (hpre_sub w hwp) hwC
        · rcases mem_support_and_ne_start_of_mem_tail hrPath hwr_tail with ⟨hwr, hwu, _⟩
          have hwU : w ∈ U := Finset.mem_erase.mpr ⟨hr_not_x w hwr, Finset.mem_union_right _ hwC⟩
          exact False.elim (hwu (hrOnlyU w hwr hwU))
      · intro w hwB hwD
        rw [SimpleGraph.Walk.support_append] at hwB
        rcases List.mem_append.mp hwB with hwp | hwr_tail
        · exact False.elim (hq₁_notD w (hpre_sub w hwp) hwD)
        · rcases mem_support_and_ne_start_of_mem_tail hrPath hwr_tail with ⟨hwr, _, _⟩
          have hwT : w ∈ T := Finset.mem_erase.mpr ⟨hr_not_x w hwr, Finset.mem_union_left _ hwD⟩
          exact hrOnlyT w hwr hwT
      · intro w hwB hws
        rw [SimpleGraph.Walk.support_append] at hwB
        rcases List.mem_append.mp hwB with hwp | hwr_tail
        · exact False.elim (hq₁_notSfx w (hpre_sub w hwp) hws)
        · rcases mem_support_and_ne_start_of_mem_tail hrPath hwr_tail with ⟨hwr, _, _⟩
          have hwT : w ∈ T := Finset.mem_erase.mpr ⟨hr_not_x w hwr,
            Finset.mem_union_right _ (List.mem_toFinset.mpr hws)⟩
          exact hrOnlyT w hwr hwT
    · by_cases hu2 : u ∈ q₂.support
      · let A : G.Walk c₁ x := q₁.concat hadj_yx
        have hA_path : A.IsPath :=
          isPath_concat_of_notMem hq₁_path hadj_yx (fun hx1 => hq_disj x hx1 q₂.end_mem_support)
        let pre : G.Walk c₂ u := q₂.takeUntil u hu2
        have hpre_sub : ∀ w ∈ pre.support, w ∈ q₂.support :=
          SimpleGraph.Walk.support_takeUntil_subset_support q₂ hu2
        have hx_not_pre : x ∉ pre.support := by
          intro hx_pre
          have hux : u ≠ x := (Finset.mem_erase.mp huU).1
          have hspec := q₂.take_spec hu2
          have hnd := hq₂_path.support_nodup
          rw [← hspec, SimpleGraph.Walk.support_append] at hnd
          have hx_drop : x ∈ (q₂.dropUntil u hu2).support.tail :=
            end_mem_tail_support_of_pos (q₂.dropUntil u hu2) (walk_pos_of_ne _ hux)
          exact List.nodup_append.mp hnd |>.2.2 x hx_pre x hx_drop rfl
        let B : G.Walk c₂ t := pre.append r
        have hB_path : B.IsPath := by
          refine isPath_append_of_inter_eq (hq₂_path.takeUntil hu2) hrPath ?_
          intro w hwp hwr
          have hwU : w ∈ U := Finset.mem_erase.mpr ⟨hr_not_x w hwr,
            Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr (hpre_sub w hwp)))⟩
          exact hrOnlyU w hwr hwU
        refine ⟨c₁, c₂, A, B, hc₁, hc₂, hA_path, hB_path, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro w hwA hwB
          rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hwA
          rw [SimpleGraph.Walk.support_append] at hwB
          rcases hwA with hw1 | hwx
          · rcases List.mem_append.mp hwB with hwp | hwr_tail
            · exact hq_disj w hw1 (hpre_sub w hwp)
            · rcases mem_support_and_ne_start_of_mem_tail hrPath hwr_tail with ⟨hwr, hwu, _⟩
              have hwU : w ∈ U := Finset.mem_erase.mpr ⟨hr_not_x w hwr,
                Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr hw1))⟩
              exact hwu (hrOnlyU w hwr hwU)
          · rcases List.mem_append.mp hwB with hwp | hwr_tail
            · exact hx_not_pre (hwx ▸ hwp)
            · rcases mem_support_and_ne_start_of_mem_tail hrPath hwr_tail with ⟨hwr, _, _⟩
              exact hr_not_x w hwr hwx
        · intro w hwA hwC
          rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hwA
          rcases hwA with hw1 | hwx
          · exact hq₁_C w hw1 hwC
          · exact False.elim (hsfx_notC x sfx.start_mem_support (hwx ▸ hwC))
        · intro w hwA hwD
          rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hwA
          rcases hwA with hw1 | rfl
          · exact False.elim (hq₁_notD w hw1 hwD)
          · rfl
        · intro w hwA hws
          rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hwA
          rcases hwA with hw1 | rfl
          · exact False.elim (hq₁_notSfx w hw1 hws)
          · rfl
        · intro w hwB hwC
          rw [SimpleGraph.Walk.support_append] at hwB
          rcases List.mem_append.mp hwB with hwp | hwr_tail
          · exact hq₂_C w (hpre_sub w hwp) hwC
          · rcases mem_support_and_ne_start_of_mem_tail hrPath hwr_tail with ⟨hwr, hwu, _⟩
            have hwU : w ∈ U := Finset.mem_erase.mpr ⟨hr_not_x w hwr, Finset.mem_union_right _ hwC⟩
            exact False.elim (hwu (hrOnlyU w hwr hwU))
        · intro w hwB hwD
          rw [SimpleGraph.Walk.support_append] at hwB
          rcases List.mem_append.mp hwB with hwp | hwr_tail
          · exact False.elim (hx_not_pre (hq₂_D w (hpre_sub w hwp) hwD ▸ hwp))
          · rcases mem_support_and_ne_start_of_mem_tail hrPath hwr_tail with ⟨hwr, _, _⟩
            have hwT : w ∈ T := Finset.mem_erase.mpr ⟨hr_not_x w hwr, Finset.mem_union_left _ hwD⟩
            exact hrOnlyT w hwr hwT
        · intro w hwB hws
          rw [SimpleGraph.Walk.support_append] at hwB
          rcases List.mem_append.mp hwB with hwp | hwr_tail
          · exact False.elim (hx_not_pre (hq₂_Sfx w (hpre_sub w hwp) hws ▸ hwp))
          · rcases mem_support_and_ne_start_of_mem_tail hrPath hwr_tail with ⟨hwr, _, _⟩
            have hwT : w ∈ T := Finset.mem_erase.mpr ⟨hr_not_x w hwr,
              Finset.mem_union_right _ (List.mem_toFinset.mpr hws)⟩
            exact hrOnlyT w hwr hwT
      · have huC : u ∈ C := by
          have huU' := (Finset.mem_erase.mp huU).2
          simp only [Finset.mem_union, List.mem_toFinset] at huU'
          rcases huU' with (h1 | h2) | h3
          · exact False.elim (hu1 h1)
          · exact False.elim (hu2 h2)
          · exact h3
        refine ⟨c₂, u, q₂, r, hc₂, huC, hq₂_path, hrPath, ?_, hq₂_C, hq₂_D, hq₂_Sfx, ?_, ?_, ?_⟩
        · intro w hwA hwr
          have hwU : w ∈ U := Finset.mem_erase.mpr ⟨hr_not_x w hwr,
            Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr hwA))⟩
          have hwu := hrOnlyU w hwr hwU
          exact hu2 (hwu ▸ hwA)
        · intro w hwr hwC
          have hwU : w ∈ U := Finset.mem_erase.mpr ⟨hr_not_x w hwr, Finset.mem_union_right _ hwC⟩
          exact hrOnlyU w hwr hwU
        · intro w hwr hwD
          have hwT : w ∈ T := Finset.mem_erase.mpr ⟨hr_not_x w hwr, Finset.mem_union_left _ hwD⟩
          exact hrOnlyT w hwr hwT
        · intro w hwr hws
          have hwT : w ∈ T := Finset.mem_erase.mpr ⟨hr_not_x w hwr,
            Finset.mem_union_right _ (List.mem_toFinset.mpr hws)⟩
          exact hrOnlyT w hwr hwT
  obtain ⟨ca, cb, A, B, hca, hcb, hA_path, hB_path, hAB_disj,
    hA_C, hA_D, hA_sfx, hB_C, hB_D, hB_sfx⟩ := hAB
  by_cases ht_sfx : t ∈ sfx.support
  · let seg : G.Walk x t := sfx.takeUntil t ht_sfx
    let sfx' : G.Walk t d₀ := sfx.dropUntil t ht_sfx
    have hspec : seg.append sfx' = sfx := sfx.take_spec ht_sfx
    have hseg_pos : 1 ≤ seg.length := walk_pos_of_ne seg ht_ne_x.symm
    have hsfx'_lt : sfx'.length < m := by
      have hlen := congr_arg SimpleGraph.Walk.length hspec
      rw [SimpleGraph.Walk.length_append, hm] at hlen
      omega
    obtain ⟨y', seg', hadj_y't, hseg_eq⟩ := walk_unsnoc_of_pos seg hseg_pos
    have hsup_split : sfx.support = seg'.support ++ sfx'.support := by
      have hsup := congr_arg SimpleGraph.Walk.support hspec
      rw [hseg_eq, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_concat,
        List.append_assoc, List.singleton_append, ← walk_support_cons_tail sfx'] at hsup
      exact hsup.symm
    have hnd_split : (seg'.support ++ sfx'.support).Nodup := by
      rw [← hsup_split]
      exact hsfx_path.support_nodup
    rcases List.nodup_append.mp hnd_split with ⟨hseg'_nd, _, hseg'_sfx'_disj⟩
    have hseg'_sub : ∀ w ∈ seg'.support, w ∈ sfx.support := fun w hw => by
      rw [hsup_split]; exact List.mem_append_left _ hw
    have hsfx'_sub : ∀ w ∈ sfx'.support, w ∈ sfx.support :=
      SimpleGraph.Walk.support_dropUntil_subset_support sfx ht_sfx
    have hseg'_path : seg'.IsPath := SimpleGraph.Walk.isPath_def _ |>.mpr hseg'_nd
    let q₁' : G.Walk ca y' := A.append seg'
    have hq₁'_path : q₁'.IsPath :=
      isPath_append_of_inter_eq hA_path hseg'_path (fun w hwA hws => hA_sfx w hwA (hseg'_sub w hws))
    exact ih sfx'.length hsfx'_lt sfx' q₁' B rfl
      (hsfx_path.dropUntil ht_sfx) hd₀
      (fun w hws => hsfx_notC w (hsfx'_sub w hws))
      (fun w hws => hsfx_D w (hsfx'_sub w hws))
      hca hcb hadj_y't hq₁'_path hB_path
      (by
        intro w hw1 hwB
        rw [SimpleGraph.Walk.support_append] at hw1
        rcases List.mem_append.mp hw1 with hwA | hws_tail
        · exact hAB_disj w hwA hwB
        · have hws : w ∈ seg'.support := (mem_support_and_ne_start_of_mem_tail hseg'_path hws_tail).1
          have hwt : w = t := hB_sfx w hwB (hseg'_sub w hws)
          exact hseg'_sfx'_disj w hws t sfx'.start_mem_support hwt)
      (by
        intro w hw1 hwC
        rw [SimpleGraph.Walk.support_append] at hw1
        rcases List.mem_append.mp hw1 with hwA | hws_tail
        · exact hA_C w hwA hwC
        · have hws : w ∈ seg'.support := (mem_support_and_ne_start_of_mem_tail hseg'_path hws_tail).1
          exact False.elim (hsfx_notC w (hseg'_sub w hws) hwC))
      (by
        intro w hw1 hwD
        rw [SimpleGraph.Walk.support_append] at hw1
        rcases List.mem_append.mp hw1 with hwA | hws_tail
        · have hwx : w = x := hA_D w hwA hwD
          have hwd₀ : w = d₀ := hsfx_D w (hwx ▸ sfx.start_mem_support) hwD
          exact hseg'_sfx'_disj x seg'.start_mem_support d₀ sfx'.end_mem_support (hwx.symm.trans hwd₀)
        · have hws : w ∈ seg'.support := (mem_support_and_ne_start_of_mem_tail hseg'_path hws_tail).1
          have hwd₀ : w = d₀ := hsfx_D w (hseg'_sub w hws) hwD
          exact hseg'_sfx'_disj w hws d₀ sfx'.end_mem_support hwd₀)
      (by
        intro w hw1 hws'
        rw [SimpleGraph.Walk.support_append] at hw1
        rcases List.mem_append.mp hw1 with hwA | hws_tail
        · have hwx : w = x := hA_sfx w hwA (hsfx'_sub w hws')
          exact hseg'_sfx'_disj x seg'.start_mem_support w hws' hwx.symm
        · have hws : w ∈ seg'.support := (mem_support_and_ne_start_of_mem_tail hseg'_path hws_tail).1
          exact hseg'_sfx'_disj w hws w hws' rfl)
      hB_C hB_D (fun w hwB hws' => hB_sfx w hwB (hsfx'_sub w hws'))
  · have htD : t ∈ D := by
      have htT' := (Finset.mem_erase.mp htT).2
      simp only [Finset.mem_union, List.mem_toFinset] at htT'
      rcases htT' with hD | hS
      · exact hD
      · exact False.elim (ht_sfx hS)
    let P : G.Walk ca d₀ := A.append sfx
    have hP_path : P.IsPath := isPath_append_of_inter_eq hA_path hsfx_path hA_sfx
    refine ⟨ca, d₀, cb, t, P, B, hca, hd₀, hcb, htD, hP_path, hB_path, ?_, ?_, ?_, hB_C, hB_D⟩
    · intro w hwP hwB
      rw [SimpleGraph.Walk.support_append] at hwP
      rcases List.mem_append.mp hwP with hwA | hws_tail
      · exact hAB_disj w hwA hwB
      · have hws : w ∈ sfx.support := (mem_support_and_ne_start_of_mem_tail hsfx_path hws_tail).1
        have hwt : w = t := hB_sfx w hwB hws
        exact ht_sfx (hwt ▸ hws)
    · intro w hwP hwC
      rw [SimpleGraph.Walk.support_append] at hwP
      rcases List.mem_append.mp hwP with hwA | hws_tail
      · exact hA_C w hwA hwC
      · have hws : w ∈ sfx.support := (mem_support_and_ne_start_of_mem_tail hsfx_path hws_tail).1
        exact False.elim (hsfx_notC w hws hwC)
    · intro w hwP hwD
      rw [SimpleGraph.Walk.support_append] at hwP
      rcases List.mem_append.mp hwP with hwA | hws_tail
      · have hwx : w = x := hA_D w hwA hwD
        exact hsfx_D w (hwx ▸ sfx.start_mem_support) hwD
      · have hws : w ∈ sfx.support := (mem_support_and_ne_start_of_mem_tail hsfx_path hws_tail).1
        exact hsfx_D w hws hwD

private lemma two_disjoint_bridges {n : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : OMA.S_longest_path_longest_cycle_common_vertices_k_connected.IsKConnected G 2)
    {C D : Finset (Fin n)} (hCD : Disjoint C D) (hC2 : 2 ≤ C.card) (hD2 : 2 ≤ D.card) :
    ∃ (ca da cb db : Fin n) (P : G.Walk ca da) (Q : G.Walk cb db),
      ca ∈ C ∧ da ∈ D ∧ cb ∈ C ∧ db ∈ D ∧
      P.IsPath ∧ Q.IsPath ∧
      (∀ w, w ∈ P.support → w ∉ Q.support) ∧
      (∀ w ∈ P.support, w ∈ C → w = ca) ∧
      (∀ w ∈ P.support, w ∈ D → w = da) ∧
      (∀ w ∈ Q.support, w ∈ C → w = cb) ∧
      (∀ w ∈ Q.support, w ∈ D → w = db) := by
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  have hDne : D.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨c₀, hc₀, d₀, hd₀, P₀, hP₀_path, _, _, hP₀_C, hP₀_D⟩ :=
    shortest_walk_avoiding_finset hconn (S := ∅) (by simp) hCne hDne hCD
      (Finset.disjoint_empty_right C) (Finset.disjoint_empty_right D)
  let U₀ : Finset (Fin n) := C.erase c₀
  let T₀ : Finset (Fin n) := (D ∪ P₀.support.toFinset).erase c₀
  have hU₀ne : U₀.Nonempty := by
    have hc : 1 ≤ U₀.card := by
      dsimp [U₀]
      rw [Finset.card_erase_of_mem hc₀]
      omega
    exact Finset.card_pos.mp hc
  have hT₀ne : T₀.Nonempty := by
    have hd₀_ne_c₀ : d₀ ≠ c₀ := fun h => Finset.disjoint_left.mp hCD hc₀ (h ▸ hd₀)
    exact ⟨d₀, Finset.mem_erase.mpr ⟨hd₀_ne_c₀, Finset.mem_union_left _ hd₀⟩⟩
  have hU₀T₀ : Disjoint U₀ T₀ := by
    rw [Finset.disjoint_left]
    intro w hwU hwT
    rcases Finset.mem_erase.mp hwU with ⟨hw_ne, hwC⟩
    rcases Finset.mem_erase.mp hwT with ⟨_, hwT'⟩
    simp only [Finset.mem_union, List.mem_toFinset] at hwT'
    rcases hwT' with hwD | hwP
    · exact Finset.disjoint_left.mp hCD hwC hwD
    · exact hw_ne (hP₀_C w hwP hwC)
  obtain ⟨u, huU, t, htT, r, hrPath, _, hrAvoid, hrOnlyU, hrOnlyT⟩ :=
    shortest_walk_avoiding_finset hconn (S := {c₀}) (by simp) hU₀ne hT₀ne hU₀T₀
      (Finset.disjoint_singleton_right.mpr (Finset.notMem_erase c₀ _))
      (Finset.disjoint_singleton_right.mpr (Finset.notMem_erase c₀ _))
  have huC : u ∈ C := (Finset.mem_erase.mp huU).2
  have hr_not_c₀ : ∀ w ∈ r.support, w ≠ c₀ := fun w hw hwc =>
    hrAvoid w hw (Finset.mem_singleton.mpr hwc)
  have hr_C : ∀ w ∈ r.support, w ∈ C → w = u := fun w hwr hwC =>
    hrOnlyU w hwr (Finset.mem_erase.mpr ⟨hr_not_c₀ w hwr, hwC⟩)
  have hr_D : ∀ w ∈ r.support, w ∈ D → w = t := fun w hwr hwD =>
    hrOnlyT w hwr (Finset.mem_erase.mpr ⟨hr_not_c₀ w hwr, Finset.mem_union_left _ hwD⟩)
  have hr_P₀ : ∀ w ∈ r.support, w ∈ P₀.support → w = t := fun w hwr hwP =>
    hrOnlyT w hwr (Finset.mem_erase.mpr ⟨hr_not_c₀ w hwr,
      Finset.mem_union_right _ (List.mem_toFinset.mpr hwP)⟩)
  by_cases htP : t ∈ P₀.support
  · have ht_ne_c₀ : t ≠ c₀ := (Finset.mem_erase.mp htT).1
    let seg : G.Walk c₀ t := P₀.takeUntil t htP
    let sfx : G.Walk t d₀ := P₀.dropUntil t htP
    have hspec : seg.append sfx = P₀ := P₀.take_spec htP
    have hseg_pos : 1 ≤ seg.length := walk_pos_of_ne seg ht_ne_c₀.symm
    obtain ⟨y, q₁, hadj_yt, hseg_eq⟩ := walk_unsnoc_of_pos seg hseg_pos
    have hsup_split : P₀.support = q₁.support ++ sfx.support := by
      have hsup := congr_arg SimpleGraph.Walk.support hspec
      rw [hseg_eq, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_concat,
        List.append_assoc, List.singleton_append, ← walk_support_cons_tail sfx] at hsup
      exact hsup.symm
    have hnd_split : (q₁.support ++ sfx.support).Nodup := by
      rw [← hsup_split]
      exact hP₀_path.support_nodup
    rcases List.nodup_append.mp hnd_split with ⟨hq₁_nd, _, hq₁_sfx_disj⟩
    have hq₁_sub : ∀ w ∈ q₁.support, w ∈ P₀.support := fun w hw => by
      rw [hsup_split]; exact List.mem_append_left _ hw
    have hsfx_sub : ∀ w ∈ sfx.support, w ∈ P₀.support :=
      SimpleGraph.Walk.support_dropUntil_subset_support P₀ htP
    have hq₁_path : q₁.IsPath := SimpleGraph.Walk.isPath_def _ |>.mpr hq₁_nd
    exact menger_two_step hconn hCD hD2 sfx.length sfx q₁ r rfl
      (hP₀_path.dropUntil htP) hd₀
      (by
        intro w hws hwC
        have hwc₀ : w = c₀ := hP₀_C w (hsfx_sub w hws) hwC
        exact hq₁_sfx_disj c₀ q₁.start_mem_support w hws hwc₀.symm)
      (fun w hws hwD => hP₀_D w (hsfx_sub w hws) hwD)
      hc₀ huC hadj_yt hq₁_path hrPath
      (by
        intro w hw1 hwr
        have hwt : w = t := hr_P₀ w hwr (hq₁_sub w hw1)
        exact hq₁_sfx_disj w hw1 t sfx.start_mem_support hwt)
      (fun w hw1 hwC => hP₀_C w (hq₁_sub w hw1) hwC)
      (by
        intro w hw1 hwD
        have hwd₀ : w = d₀ := hP₀_D w (hq₁_sub w hw1) hwD
        exact hq₁_sfx_disj w hw1 d₀ sfx.end_mem_support hwd₀)
      (fun w hw1 hws => hq₁_sfx_disj w hw1 w hws rfl)
      hr_C hr_D (fun w hwr hws => hr_P₀ w hwr (hsfx_sub w hws))
  · have htD : t ∈ D := by
      have htT' := (Finset.mem_erase.mp htT).2
      simp only [Finset.mem_union, List.mem_toFinset] at htT'
      rcases htT' with hD | hP
      · exact hD
      · exact False.elim (htP hP)
    refine ⟨c₀, d₀, u, t, P₀, r, hc₀, hd₀, huC, htD, hP₀_path, hrPath, ?_,
      hP₀_C, hP₀_D, hr_C, hr_D⟩
    intro w hwP hwr
    have hwt : w = t := hr_P₀ w hwr hwP
    exact htP (hwt ▸ hwP)

/-! ## Part 5: Complete unconditional proof of Zhan's Theorem 1 for k = 2 -/

private lemma inter_ne_zero_of_two_connected {n : ℕ} {G : SimpleGraph (Fin n)} {a b u : Fin n}
    {p : G.Walk a b} {c : G.Walk u u}
    (hconn : OMA.S_longest_path_longest_cycle_common_vertices_k_connected.IsKConnected G 2)
    (hp : OMA.S_longest_path_longest_cycle_common_vertices_k_connected.IsLongestPath G p)
    (hc : OMA.S_longest_path_longest_cycle_common_vertices_k_connected.IsLongestCycle G c)
    (hdisj : Disjoint p.support.toFinset c.support.toFinset) : False := by
  have hC3 : 3 ≤ c.length := hc.1.three_le_length
  have hCcard : 2 ≤ c.support.toFinset.card := by rw [cycle_card_support hc.1]; omega
  have hPcard : 2 ≤ p.support.toFinset.card := by
    have hle := longest_cycle_le_longest_path_succ hp hc
    rw [path_card_support hp.1]; omega
  obtain ⟨x₁, y₁, x₂, y₂, Q₁, Q₂, hx₁, hy₁, hx₂, hy₂, hQ₁, hQ₂, hQdisj,
    hQ₁P, hQ₁C, hQ₂P, hQ₂C⟩ :=
    two_disjoint_bridges hconn hdisj hPcard hCcard
  have hx₁' : x₁ ∈ p.support := List.mem_toFinset.mp hx₁
  have hx₂' : x₂ ∈ p.support := List.mem_toFinset.mp hx₂
  have hy₁' : y₁ ∈ c.support := List.mem_toFinset.mp hy₁
  have hy₂' : y₂ ∈ c.support := List.mem_toFinset.mp hy₂
  have hxne : x₁ ≠ x₂ := fun h => hQdisj x₁ Q₁.start_mem_support (h ▸ Q₂.start_mem_support)
  have hyne : y₁ ≠ y₂ := fun h => hQdisj y₁ Q₁.end_mem_support (h ▸ Q₂.end_mem_support)
  have hcore : ∀ {x₁' x₂' y₁' y₂' : Fin n}
      (Q₁' : G.Walk x₁' y₁') (Q₂' : G.Walk x₂' y₂')
      (A : G.Walk a x₁') (B : G.Walk x₁' x₂') (D : G.Walk x₂' b),
      Q₁'.IsPath → Q₂'.IsPath → A.IsPath → B.IsPath → D.IsPath →
      1 ≤ B.length → A.length + B.length + D.length = p.length →
      x₁' ∈ p.support → x₂' ∈ p.support → y₁' ∈ c.support → y₂' ∈ c.support →
      y₁' ≠ y₂' →
      (∀ w, w ∈ p.support ↔ w ∈ A.support ∨ w ∈ B.support ∨ w ∈ D.support) →
      (∀ w, w ∈ A.support → w ∈ B.support → w = x₁') →
      (∀ w, w ∈ B.support → w ∈ D.support → w = x₂') →
      (∀ w, w ∈ A.support → w ∉ D.support) →
      (∀ w, w ∈ Q₁'.support → w ∉ Q₂'.support) →
      (∀ w ∈ Q₁'.support, w ∈ p.support → w = x₁') →
      (∀ w ∈ Q₁'.support, w ∈ c.support → w = y₁') →
      (∀ w ∈ Q₂'.support, w ∈ p.support → w = x₂') →
      (∀ w ∈ Q₂'.support, w ∈ c.support → w = y₂') → False := by
    intro x₁' x₂' y₁' y₂' Q₁' Q₂' A B D hQ₁' hQ₂' hA hB hD hBpos hABD
      hx₁m hx₂m hy₁m hy₂m hy'ne hPmem hAB hBD hAD hQd hQ1P hQ1C hQ2P hQ2C
    have hPC_disj : ∀ w, w ∈ p.support → w ∉ c.support := fun w hwp hwc =>
      Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hwp) (List.mem_toFinset.mpr hwc)
    have hQ1pos : 1 ≤ Q₁'.length := walk_pos_of_ne Q₁' (fun h => hPC_disj x₁' hx₁m (h ▸ hy₁m))
    have hQ2pos : 1 ≤ Q₂'.length := walk_pos_of_ne Q₂' (fun h => hPC_disj x₂' hx₂m (h ▸ hy₂m))
    obtain ⟨c₁₀, c₂₀, hc₁₀, hc₂₀, _, _, hclen0, hcmem0, _⟩ :=
      cycle_split_two_arcs hc.1 hy₁m hy₂m hy'ne
    have hCpick : ∃ (c₁ : G.Walk y₁' y₂'), c₁.IsPath ∧ c.length ≤ 2 * c₁.length ∧
        ∀ w ∈ c₁.support, w ∈ c.support := by
      by_cases hhalf : c.length ≤ 2 * c₁₀.length
      · exact ⟨c₁₀, hc₁₀, hhalf, fun w hw => (hcmem0 w).mpr (Or.inl hw)⟩
      · refine ⟨c₂₀.reverse, hc₂₀.reverse, ?_, ?_⟩
        · rw [SimpleGraph.Walk.length_reverse]; omega
        · intro w hw
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw
          exact (hcmem0 w).mpr (Or.inr hw)
    obtain ⟨c₁, hc₁, hc₁half, hc₁sub⟩ := hCpick
    -- Cycle C* = B + Q₂' + c₁.reverse + Q₁'.reverse
    have hCstar : (((B.append Q₂').append c₁.reverse).append Q₁'.reverse).IsCycle := by
      refine splice_four_paths_isCycle hB hQ₂' hc₁.reverse hQ₁'.reverse ?_ ?_ ?_ ?_ ?_ ?_
      · intro w hwB hwQ2; exact hQ2P w hwQ2 ((hPmem w).mpr (Or.inr (Or.inl hwB)))
      · intro w hwQ2 hwc1
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwc1
        exact hQ2C w hwQ2 (hc₁sub w hwc1)
      · intro w hwc1 hwQ1
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwc1 hwQ1
        exact hQ1C w hwQ1 (hc₁sub w hwc1)
      · intro w hwQ1 hwB
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwQ1
        exact hQ1P w hwQ1 ((hPmem w).mpr (Or.inr (Or.inl hwB)))
      · intro w hwB hwc1
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwc1
        exact hPC_disj w ((hPmem w).mpr (Or.inr (Or.inl hwB))) (hc₁sub w hwc1)
      · intro w hwQ2 hwQ1
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwQ1
        exact hQd w hwQ1 hwQ2
    have hCstar_le := hc.2 x₁' _ hCstar
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at hCstar_le
    -- Path P* = A + Q₁' + c₁ + Q₂'.reverse + D
    have hAQ1 : (A.append Q₁').IsPath :=
      isPath_append_of_inter_eq hA hQ₁' (fun w hwA hwQ1 => hQ1P w hwQ1 ((hPmem w).mpr (Or.inl hwA)))
    have hAQ1c : ((A.append Q₁').append c₁).IsPath := by
      refine isPath_append_of_inter_eq hAQ1 hc₁ ?_
      intro w hwAQ1 hwc1
      rw [SimpleGraph.Walk.support_append] at hwAQ1
      rcases List.mem_append.mp hwAQ1 with hwA | hwQ1t
      · exact False.elim (hPC_disj w ((hPmem w).mpr (Or.inl hwA)) (hc₁sub w hwc1))
      · exact hQ1C w (mem_support_and_ne_start_of_mem_tail hQ₁' hwQ1t).1 (hc₁sub w hwc1)
    have hAQ1cQ2 : (((A.append Q₁').append c₁).append Q₂'.reverse).IsPath := by
      refine isPath_append_of_inter_eq hAQ1c hQ₂'.reverse ?_
      intro w hw hwQ2
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwQ2
      rw [SimpleGraph.Walk.support_append] at hw
      rcases List.mem_append.mp hw with hwAQ1 | hwc1t
      · rw [SimpleGraph.Walk.support_append] at hwAQ1
        rcases List.mem_append.mp hwAQ1 with hwA | hwQ1t
        · have hwx2 : w = x₂' := hQ2P w hwQ2 ((hPmem w).mpr (Or.inl hwA))
          exact False.elim (hAD w hwA (hwx2 ▸ D.start_mem_support))
        · exact False.elim (hQd w (mem_support_and_ne_start_of_mem_tail hQ₁' hwQ1t).1 hwQ2)
      · exact hQ2C w hwQ2 (hc₁sub w (mem_support_and_ne_start_of_mem_tail hc₁ hwc1t).1)
    have hPstar : ((((A.append Q₁').append c₁).append Q₂'.reverse).append D).IsPath := by
      refine isPath_append_of_inter_eq hAQ1cQ2 hD ?_
      intro w hw hwD
      rw [SimpleGraph.Walk.support_append] at hw
      rcases List.mem_append.mp hw with hw1 | hwQ2t
      · rw [SimpleGraph.Walk.support_append] at hw1
        rcases List.mem_append.mp hw1 with hwAQ1 | hwc1t
        · rw [SimpleGraph.Walk.support_append] at hwAQ1
          rcases List.mem_append.mp hwAQ1 with hwA | hwQ1t
          · exact False.elim (hAD w hwA hwD)
          · have hwx1 : w = x₁' :=
              hQ1P w (mem_support_and_ne_start_of_mem_tail hQ₁' hwQ1t).1
                ((hPmem w).mpr (Or.inr (Or.inr hwD)))
            exact False.elim ((mem_support_and_ne_start_of_mem_tail hQ₁' hwQ1t).2.1 hwx1)
        · exact False.elim (hPC_disj w ((hPmem w).mpr (Or.inr (Or.inr hwD)))
            (hc₁sub w (mem_support_and_ne_start_of_mem_tail hc₁ hwc1t).1))
      · have hwQ2 : w ∈ Q₂'.support := by
          have := (mem_support_and_ne_start_of_mem_tail hQ₂'.reverse hwQ2t).1
          rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
        exact hQ2P w hwQ2 ((hPmem w).mpr (Or.inr (Or.inr hwD)))
    have hPstar_le := hp.2 a b _ hPstar
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at hPstar_le
    omega
  rcases path_split_two_ordered hp.1 hx₁' hx₂' hxne with
    ⟨A, B, D, hA, hB, hD, hBpos, hABD, hPmem, hAB, hBD, hAD⟩ |
    ⟨A, B, D, hA, hB, hD, hBpos, hABD, hPmem, hAB, hBD, hAD⟩
  · exact hcore Q₁ Q₂ A B D hQ₁ hQ₂ hA hB hD hBpos hABD hx₁' hx₂' hy₁' hy₂' hyne
      hPmem hAB hBD hAD hQdisj
      (fun w hw hwp => hQ₁P w hw (List.mem_toFinset.mpr hwp))
      (fun w hw hwc => hQ₁C w hw (List.mem_toFinset.mpr hwc))
      (fun w hw hwp => hQ₂P w hw (List.mem_toFinset.mpr hwp))
      (fun w hw hwc => hQ₂C w hw (List.mem_toFinset.mpr hwc))
  · exact hcore Q₂ Q₁ A B D hQ₂ hQ₁ hA hB hD hBpos hABD hx₂' hx₁' hy₂' hy₁' hyne.symm
      hPmem hAB hBD hAD (fun w h2 h1 => hQdisj w h1 h2)
      (fun w hw hwp => hQ₂P w hw (List.mem_toFinset.mpr hwp))
      (fun w hw hwc => hQ₂C w hw (List.mem_toFinset.mpr hwc))
      (fun w hw hwp => hQ₁P w hw (List.mem_toFinset.mpr hwp))
      (fun w hw hwc => hQ₁C w hw (List.mem_toFinset.mpr hwc))

private lemma inter_ne_one_of_two_connected {n : ℕ} {G : SimpleGraph (Fin n)} {a b u : Fin n}
    {p : G.Walk a b} {c : G.Walk u u}
    (hconn : OMA.S_longest_path_longest_cycle_common_vertices_k_connected.IsKConnected G 2)
    (hp : OMA.S_longest_path_longest_cycle_common_vertices_k_connected.IsLongestPath G p)
    (hc : OMA.S_longest_path_longest_cycle_common_vertices_k_connected.IsLongestCycle G c)
    {x : Fin n} (hinter : p.support.toFinset ∩ c.support.toFinset = {x}) : False := by
  have hx_in : x ∈ p.support.toFinset ∩ c.support.toFinset := by
    rw [hinter]; exact Finset.mem_singleton_self x
  have hxP : x ∈ p.support := List.mem_toFinset.mp (Finset.mem_inter.mp hx_in).1
  have hxC : x ∈ c.support := List.mem_toFinset.mp (Finset.mem_inter.mp hx_in).2
  have hPC_eq_x : ∀ w, w ∈ p.support → w ∈ c.support → w = x := by
    intro w hwp hwc
    have hw : w ∈ p.support.toFinset ∩ c.support.toFinset :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hwp, List.mem_toFinset.mpr hwc⟩
    rw [hinter, Finset.mem_singleton] at hw
    exact hw
  let U : Finset (Fin n) := p.support.toFinset.erase x
  let T : Finset (Fin n) := c.support.toFinset.erase x
  have hC3 : 3 ≤ c.length := hc.1.three_le_length
  have hUne : U.Nonempty := by
    have hle := longest_cycle_le_longest_path_succ hp hc
    have hcP : p.support.toFinset.card = p.length + 1 := path_card_support hp.1
    have h1 : 1 ≤ U.card := by
      dsimp [U]; rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hxP)]; omega
    exact Finset.card_pos.mp h1
  have hTne : T.Nonempty := by
    have hcC : c.support.toFinset.card = c.length := cycle_card_support hc.1
    have h1 : 1 ≤ T.card := by
      dsimp [T]; rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hxC)]; omega
    exact Finset.card_pos.mp h1
  have hUT : Disjoint U T := by
    rw [Finset.disjoint_left]
    intro w hwU hwT
    rcases Finset.mem_erase.mp hwU with ⟨hne, hwp⟩
    rcases Finset.mem_erase.mp hwT with ⟨_, hwc⟩
    exact hne (hPC_eq_x w (List.mem_toFinset.mp hwp) (List.mem_toFinset.mp hwc))
  obtain ⟨x', hx'U, y, hyT, Q, hQpath, hQpos, hQavoid, hQonlyU, hQonlyT⟩ :=
    shortest_walk_avoiding_finset hconn (S := {x}) (by simp) hUne hTne hUT
      (Finset.disjoint_singleton_right.mpr (Finset.notMem_erase x _))
      (Finset.disjoint_singleton_right.mpr (Finset.notMem_erase x _))
  have hx'ne : x' ≠ x := (Finset.mem_erase.mp hx'U).1
  have hx'P : x' ∈ p.support := List.mem_toFinset.mp (Finset.mem_erase.mp hx'U).2
  have hyne : y ≠ x := (Finset.mem_erase.mp hyT).1
  have hyC : y ∈ c.support := List.mem_toFinset.mp (Finset.mem_erase.mp hyT).2
  have hQnotx : ∀ w ∈ Q.support, w ≠ x := fun w hw hwx =>
    hQavoid w hw (Finset.mem_singleton.mpr hwx)
  have hQP : ∀ w ∈ Q.support, w ∈ p.support → w = x' := fun w hw hwp =>
    hQonlyU w hw (Finset.mem_erase.mpr ⟨hQnotx w hw, List.mem_toFinset.mpr hwp⟩)
  have hQC : ∀ w ∈ Q.support, w ∈ c.support → w = y := fun w hw hwc =>
    hQonlyT w hw (Finset.mem_erase.mpr ⟨hQnotx w hw, List.mem_toFinset.mpr hwc⟩)
  obtain ⟨c₁₀, c₂₀, hc₁₀, hc₂₀, _, _, hclen0, hcmem0, _⟩ :=
    cycle_split_two_arcs hc.1 hxC hyC hyne.symm
  have hCpick : ∃ (c₁ : G.Walk x y), c₁.IsPath ∧ c.length ≤ 2 * c₁.length ∧
      ∀ w ∈ c₁.support, w ∈ c.support := by
    by_cases hhalf : c.length ≤ 2 * c₁₀.length
    · exact ⟨c₁₀, hc₁₀, hhalf, fun w hw => (hcmem0 w).mpr (Or.inl hw)⟩
    · refine ⟨c₂₀.reverse, hc₂₀.reverse, ?_, ?_⟩
      · rw [SimpleGraph.Walk.length_reverse]; omega
      · intro w hw
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw
        exact (hcmem0 w).mpr (Or.inr hw)
  obtain ⟨c₁, hc₁, hc₁half, hc₁sub⟩ := hCpick
  have hside : ∀ {a' b' : Fin n} (A : G.Walk a' x') (B : G.Walk x' x) (D : G.Walk x b'),
      A.IsPath → B.IsPath → D.IsPath →
      A.length + B.length + D.length = p.length →
      (∀ w, w ∈ p.support ↔ w ∈ A.support ∨ w ∈ B.support ∨ w ∈ D.support) →
      (∀ w, w ∈ A.support → w ∈ B.support → w = x') →
      (∀ w, w ∈ B.support → w ∈ D.support → w = x) →
      (∀ w, w ∈ A.support → w ∉ D.support) → False := by
    intro a' b' A B D hA hB hD hABD hPmem hAB hBD hAD
    -- Cycle C* = c₁ + Q.reverse + B
    have hCstar : ((c₁.append Q.reverse).append B).IsCycle := by
      refine splice_three_paths_isCycle hc₁ hQpath.reverse hB hyne.symm ?_ ?_ ?_
      · intro w hwc1 hwQ
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwQ
        exact hQC w hwQ (hc₁sub w hwc1)
      · intro w hwQ hwB
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwQ
        exact hQP w hwQ ((hPmem w).mpr (Or.inr (Or.inl hwB)))
      · intro w hwc1 hwB
        exact hPC_eq_x w ((hPmem w).mpr (Or.inr (Or.inl hwB))) (hc₁sub w hwc1)
    have hCstar_le := hc.2 x _ hCstar
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at hCstar_le
    -- Path P* = A + Q + c₁.reverse + D
    have hAQ : (A.append Q).IsPath :=
      isPath_append_of_inter_eq hA hQpath (fun w hwA hwQ => hQP w hwQ ((hPmem w).mpr (Or.inl hwA)))
    have hAQc : ((A.append Q).append c₁.reverse).IsPath := by
      refine isPath_append_of_inter_eq hAQ hc₁.reverse ?_
      intro w hwAQ hwc1
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwc1
      rw [SimpleGraph.Walk.support_append] at hwAQ
      rcases List.mem_append.mp hwAQ with hwA | hwQt
      · have hwx : w = x := hPC_eq_x w ((hPmem w).mpr (Or.inl hwA)) (hc₁sub w hwc1)
        exact False.elim (hAD w hwA (hwx ▸ D.start_mem_support))
      · exact hQC w (mem_support_and_ne_start_of_mem_tail hQpath hwQt).1 (hc₁sub w hwc1)
    have hPstar : (((A.append Q).append c₁.reverse).append D).IsPath := by
      refine isPath_append_of_inter_eq hAQc hD ?_
      intro w hw hwD
      rw [SimpleGraph.Walk.support_append] at hw
      rcases List.mem_append.mp hw with hwAQ | hwc1t
      · rw [SimpleGraph.Walk.support_append] at hwAQ
        rcases List.mem_append.mp hwAQ with hwA | hwQt
        · exact False.elim (hAD w hwA hwD)
        · have hwQ := (mem_support_and_ne_start_of_mem_tail hQpath hwQt).1
          have hwx' := hQP w hwQ ((hPmem w).mpr (Or.inr (Or.inr hwD)))
          exact False.elim ((mem_support_and_ne_start_of_mem_tail hQpath hwQt).2.1 hwx')
      · have hwc1 : w ∈ c₁.support := by
          have := (mem_support_and_ne_start_of_mem_tail hc₁.reverse hwc1t).1
          rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
        exact hPC_eq_x w ((hPmem w).mpr (Or.inr (Or.inr hwD))) (hc₁sub w hwc1)
    have hPstar_le := hp.2 a' b' _ hPstar
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at hPstar_le
    omega
  rcases path_split_two_ordered hp.1 hx'P hxP hx'ne with
    ⟨A, B, D, hA, hB, hD, _, hABD, hPmem, hAB, hBD, hAD⟩ |
    ⟨A, B, D, hA, hB, hD, _, hABD, hPmem, hAB, hBD, hAD⟩
  · exact hside A B D hA hB hD hABD hPmem hAB hBD hAD
  · refine hside D.reverse B.reverse A.reverse hD.reverse hB.reverse hA.reverse ?_ ?_ ?_ ?_ ?_
    · simp only [SimpleGraph.Walk.length_reverse]; omega
    · intro w
      simp only [SimpleGraph.Walk.support_reverse, List.mem_reverse]
      rw [hPmem w]; tauto
    · intro w hwD hwB
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwD hwB
      exact hBD w hwB hwD
    · intro w hwB hwA
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwB hwA
      exact hAB w hwA hwB
    · intro w hwD hwA
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwD hwA
      exact hAD w hwA hwD

private lemma zhan_two_connected {n : ℕ} {G : SimpleGraph (Fin n)} {a b u : Fin n}
    {p : G.Walk a b} {c : G.Walk u u}
    (hconn : OMA.S_longest_path_longest_cycle_common_vertices_k_connected.IsKConnected G 2)
    (hp : OMA.S_longest_path_longest_cycle_common_vertices_k_connected.IsLongestPath G p)
    (hc : OMA.S_longest_path_longest_cycle_common_vertices_k_connected.IsLongestCycle G c) :
    2 ≤ (p.support.toFinset ∩ c.support.toFinset).card := by
  by_contra hlt
  have hle1 : (p.support.toFinset ∩ c.support.toFinset).card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · have hdisj : Disjoint p.support.toFinset c.support.toFinset :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
    exact inter_ne_zero_of_two_connected hconn hp hc hdisj
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
    exact inter_ne_one_of_two_connected hconn hp hc hx

/-! ## Part 6: Complete unconditional proof of Zhan's Theorem 1 for k = 3 -/

private lemma inter_ne_two_of_three_connected {n : ℕ} {G : SimpleGraph (Fin n)} {a b u : Fin n}
    {p : G.Walk a b} {c : G.Walk u u}
    (hconn : OMA.S_longest_path_longest_cycle_common_vertices_k_connected.IsKConnected G 3)
    (hp : OMA.S_longest_path_longest_cycle_common_vertices_k_connected.IsLongestPath G p)
    (hc : OMA.S_longest_path_longest_cycle_common_vertices_k_connected.IsLongestCycle G c)
    {x₀ y₀ : Fin n} (hxy₀ : x₀ ≠ y₀)
    (hinter : p.support.toFinset ∩ c.support.toFinset = {x₀, y₀}) : False := by
  have hdeg : ∀ w : Fin n, 3 ≤ G.degree w := degree_ge_of_isKConnected hconn
  have hC4 : 4 ≤ c.length := dirac_longest_cycle_ge (k := 3) (by omega) hdeg hp hc
  have hP4 : 4 ≤ p.support.toFinset.card := by
    have hle := longest_cycle_le_longest_path_succ hp hc
    rw [path_card_support hp.1]; omega
  have hx₀_in : x₀ ∈ p.support.toFinset ∩ c.support.toFinset := by
    rw [hinter]; simp
  have hy₀_in : y₀ ∈ p.support.toFinset ∩ c.support.toFinset := by
    rw [hinter]; simp
  have hx₀P : x₀ ∈ p.support := List.mem_toFinset.mp (Finset.mem_inter.mp hx₀_in).1
  have hy₀P : y₀ ∈ p.support := List.mem_toFinset.mp (Finset.mem_inter.mp hy₀_in).1
  -- Main core assuming x appears before y along p
  have hcore : ∀ {x y : Fin n} (hxy : x ≠ y)
      (hinter' : p.support.toFinset ∩ c.support.toFinset = {x, y})
      (A : G.Walk a x) (B : G.Walk x y) (D : G.Walk y b),
      A.IsPath → B.IsPath → D.IsPath →
      A.length + B.length + D.length = p.length →
      (∀ w, w ∈ p.support ↔ w ∈ A.support ∨ w ∈ B.support ∨ w ∈ D.support) →
      (∀ w, w ∈ A.support → w ∈ B.support → w = x) →
      (∀ w, w ∈ B.support → w ∈ D.support → w = y) →
      (∀ w, w ∈ A.support → w ∉ D.support) → False := by
    intro x y hxy hinter' A B D hA hB hD hABD hPmem hAB hBD hAD
    have hPC_xy : ∀ w, w ∈ p.support → w ∈ c.support → w = x ∨ w = y := by
      intro w hwp hwc
      have hw : w ∈ p.support.toFinset ∩ c.support.toFinset :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hwp, List.mem_toFinset.mpr hwc⟩
      rw [hinter', Finset.mem_insert, Finset.mem_singleton] at hw
      exact hw
    have hxC : x ∈ c.support := by
      have h : x ∈ p.support.toFinset ∩ c.support.toFinset := by rw [hinter']; simp
      exact List.mem_toFinset.mp (Finset.mem_inter.mp h).2
    have hyC : y ∈ c.support := by
      have h : y ∈ p.support.toFinset ∩ c.support.toFinset := by rw [hinter']; simp
      exact List.mem_toFinset.mp (Finset.mem_inter.mp h).2
    obtain ⟨c₁₀, c₂₀, hc₁₀, hc₂₀, hc₁₀pos, hc₂₀pos, hclen0, hcmem0, hcint0⟩ :=
      cycle_split_two_arcs hc.1 hxC hyC hxy
    -- Step 1: Rigidity B.length = c₁₀.length = c₂₀.length (>= 2)
    have hpath_arc : ∀ (arc : G.Walk x y), arc.IsPath → (∀ w ∈ arc.support, w ∈ c.support) →
        arc.length ≤ B.length := by
      intro arc harc harcC
      have hAarc : (A.append arc).IsPath := by
        refine isPath_append_of_inter_eq hA harc ?_
        intro w hwA hwa
        rcases hPC_xy w ((hPmem w).mpr (Or.inl hwA)) (harcC w hwa) with hwx | hwy
        · exact hwx
        · exact False.elim (hAD y (hwy ▸ hwA) D.start_mem_support)
      have hAarcD : ((A.append arc).append D).IsPath := by
        refine isPath_append_of_inter_eq hAarc hD ?_
        intro w hw hwD
        rw [SimpleGraph.Walk.support_append] at hw
        rcases List.mem_append.mp hw with hwA | hwat
        · exact False.elim (hAD w hwA hwD)
        · rcases mem_support_and_ne_start_of_mem_tail harc hwat with ⟨hwa, hne_x, _⟩
          rcases hPC_xy w ((hPmem w).mpr (Or.inr (Or.inr hwD))) (harcC w hwa) with rfl | rfl
          · exact False.elim (hne_x rfl)
          · rfl
      have hle := hp.2 a b _ hAarcD
      simp only [SimpleGraph.Walk.length_append] at hle
      omega
    have hc1_le_B : c₁₀.length ≤ B.length :=
      hpath_arc c₁₀ hc₁₀ (fun w hw => (hcmem0 w).mpr (Or.inl hw))
    have hc2_le_B : c₂₀.length ≤ B.length := by
      have h := hpath_arc c₂₀.reverse hc₂₀.reverse (fun w hw => by
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw
        exact (hcmem0 w).mpr (Or.inr hw))
      rwa [SimpleGraph.Walk.length_reverse] at h
    have hB_ge2 : 2 ≤ B.length := by omega
    have hB_le_c2 : B.length ≤ c₂₀.length := by
      have hcyc : (B.append c₁₀.reverse).IsCycle := by
        refine splice_two_paths_isCycle hB hc₁₀.reverse hB_ge2 hxy ?_
        intro w hwB hwc
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwc
        exact hPC_xy w ((hPmem w).mpr (Or.inr (Or.inl hwB))) ((hcmem0 w).mpr (Or.inl hwc))
      have hle := hc.2 x _ hcyc
      simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at hle
      omega
    have hB_le_c1 : B.length ≤ c₁₀.length := by
      have hcyc : (B.append c₂₀).IsCycle := by
        refine splice_two_paths_isCycle hB hc₂₀ hB_ge2 hxy ?_
        intro w hwB hwc
        exact hPC_xy w ((hPmem w).mpr (Or.inr (Or.inl hwB))) ((hcmem0 w).mpr (Or.inr hwc))
      have hle := hc.2 x _ hcyc
      simp only [SimpleGraph.Walk.length_append] at hle
      omega
    have hrigid : B.length = c₁₀.length ∧ c₁₀.length = c₂₀.length := by omega
    -- Step 2: Shortest bridge Q in G - {x, y} between V(P) \ {x, y} and V(C) \ {x, y}
    let S : Finset (Fin n) := {x, y}
    have hScard : S.card < 3 := by
      have h1 : S.card ≤ 2 := Finset.card_le_two
      omega
    let U : Finset (Fin n) := p.support.toFinset \ S
    let T : Finset (Fin n) := c.support.toFinset \ S
    have hUne : U.Nonempty := by
      have h1 : p.support.toFinset.card - S.card ≤ U.card := Finset.le_card_sdiff S p.support.toFinset
      have h2 : S.card ≤ 2 := Finset.card_le_two
      exact Finset.card_pos.mp (by omega)
    have hTne : T.Nonempty := by
      have hcC : c.support.toFinset.card = c.length := cycle_card_support hc.1
      have h1 : c.support.toFinset.card - S.card ≤ T.card := Finset.le_card_sdiff S c.support.toFinset
      have h2 : S.card ≤ 2 := Finset.card_le_two
      exact Finset.card_pos.mp (by omega)
    have hUT : Disjoint U T := by
      rw [Finset.disjoint_left]
      intro w hwU hwT
      rcases Finset.mem_sdiff.mp hwU with ⟨hwp, hnotS⟩
      rcases Finset.mem_sdiff.mp hwT with ⟨hwc, _⟩
      rcases hPC_xy w (List.mem_toFinset.mp hwp) (List.mem_toFinset.mp hwc) with rfl | rfl
      · exact hnotS (by simp [S])
      · exact hnotS (by simp [S])
    obtain ⟨x', hx'U, y', hy'T, Q, hQpath, hQpos, hQavoid, hQonlyU, hQonlyT⟩ :=
      shortest_walk_avoiding_finset hconn hScard hUne hTne hUT
        Finset.sdiff_disjoint Finset.sdiff_disjoint
    have hx'P : x' ∈ p.support := List.mem_toFinset.mp (Finset.mem_sdiff.mp hx'U).1
    have hx'notS : x' ∉ S := (Finset.mem_sdiff.mp hx'U).2
    have hx'ne_x : x' ≠ x := fun h => hx'notS (by simp [S, h])
    have hx'ne_y : x' ≠ y := fun h => hx'notS (by simp [S, h])
    have hy'C : y' ∈ c.support := List.mem_toFinset.mp (Finset.mem_sdiff.mp hy'T).1
    have hy'notS : y' ∉ S := (Finset.mem_sdiff.mp hy'T).2
    have hy'ne_x : y' ≠ x := fun h => hy'notS (by simp [S, h])
    have hy'ne_y : y' ≠ y := fun h => hy'notS (by simp [S, h])
    have hQP : ∀ w ∈ Q.support, w ∈ p.support → w = x' := fun w hw hwp =>
      hQonlyU w hw (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hwp, hQavoid w hw⟩)
    have hQC : ∀ w ∈ Q.support, w ∈ c.support → w = y' := fun w hw hwc =>
      hQonlyT w hw (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hwc, hQavoid w hw⟩)
    have hQnotx : ∀ w ∈ Q.support, w ≠ x := fun w hw hwx => hQavoid w hw (by simp [S, hwx])
    have hQnoty : ∀ w ∈ Q.support, w ≠ y := fun w hw hwy => hQavoid w hw (by simp [S, hwy])
    -- Pick (c₁, c₂) with y' ∈ c₁.support and c₁.length = c₂.length = B.length
    have hCpick : ∃ (c₁ : G.Walk x y) (c₂ : G.Walk y x),
        c₁.IsPath ∧ c₂.IsPath ∧ y' ∈ c₁.support ∧
        c₁.length = B.length ∧ c₂.length = B.length ∧
        (∀ w ∈ c₁.support, w ∈ c.support) ∧
        (∀ w ∈ c₂.support, w ∈ c.support) ∧
        (∀ w, w ∈ c₁.support → w ∈ c₂.support → w = x ∨ w = y) := by
      rcases (hcmem0 y').mp hy'C with hy1 | hy2
      · exact ⟨c₁₀, c₂₀, hc₁₀, hc₂₀, hy1, hrigid.1.symm, (hrigid.1.trans hrigid.2).symm,
          fun w hw => (hcmem0 w).mpr (Or.inl hw), fun w hw => (hcmem0 w).mpr (Or.inr hw), hcint0⟩
      · refine ⟨c₂₀.reverse, c₁₀.reverse, hc₂₀.reverse, hc₁₀.reverse, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]; exact hy2
        · rw [SimpleGraph.Walk.length_reverse]; omega
        · rw [SimpleGraph.Walk.length_reverse]; omega
        · intro w hw; rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw
          exact (hcmem0 w).mpr (Or.inr hw)
        · intro w hw; rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw
          exact (hcmem0 w).mpr (Or.inl hw)
        · intro w hw1 hw2
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw1 hw2
          exact hcint0 w hw2 hw1
    obtain ⟨c₁, c₂, hc₁, hc₂, hy'c1, hc1len, hc2len, hc1sub, hc2sub, hc12int⟩ := hCpick
    obtain ⟨c₁a, c₁b, hc₁a, hc₁b, hc1ab_len, hc1ab_mem, hc1ab_int⟩ := path_split_at hc₁ hy'c1
    have hc1a_sub : ∀ w ∈ c₁a.support, w ∈ c.support := fun w hw =>
      hc1sub w ((hc1ab_mem w).mpr (Or.inl hw))
    have hc1b_sub : ∀ w ∈ c₁b.support, w ∈ c.support := fun w hw =>
      hc1sub w ((hc1ab_mem w).mpr (Or.inr hw))
    have hy_not_c1a : y ∉ c₁a.support := fun hy_a =>
      hy'ne_y (hc1ab_int y hy_a c₁b.end_mem_support).symm
    have hx_not_c1b : x ∉ c₁b.support := fun hx_b =>
      hy'ne_x (hc1ab_int x c₁a.start_mem_support hx_b).symm
    have hy'_not_c2 : y' ∉ c₂.support := fun hy'2 => by
      rcases hc12int y' hy'c1 hy'2 with h1 | h2
      · exact hy'ne_x h1
      · exact hy'ne_y h2
    have hQ_disj_c2 : ∀ w, w ∈ Q.support → w ∉ c₂.support := fun w hwQ hwc2 => by
      have hwy' : w = y' := hQC w hwQ (hc2sub w hwc2)
      exact hy'_not_c2 (hwy' ▸ hwc2)
    -- Step 3: Case split on whether x' lies in A, B, or D
    rcases (hPmem x').mp hx'P with hx'A | hx'B | hx'D
    · -- Subcase 3a: x' ∈ A
      obtain ⟨A₁, A₂, hA₁, hA₂, hA12len, hA12mem, hA12int⟩ := path_split_at hA hx'A
      have hA1_sub : ∀ w ∈ A₁.support, w ∈ p.support := fun w hw =>
        (hPmem w).mpr (Or.inl ((hA12mem w).mpr (Or.inl hw)))
      have hA2_sub : ∀ w ∈ A₂.support, w ∈ p.support := fun w hw =>
        (hPmem w).mpr (Or.inl ((hA12mem w).mpr (Or.inr hw)))
      have hx_not_A1 : x ∉ A₁.support := fun hx1 =>
        hx'ne_x (hA12int x hx1 A₂.end_mem_support).symm
      have hy_not_A : y ∉ A.support := fun hyA => hAD y hyA D.start_mem_support
      -- Cycle C* = A₂.reverse + Q + c₁b + c₂
      have hCstar : (((A₂.reverse.append Q).append c₁b).append c₂).IsCycle := by
        refine splice_four_paths_isCycle hA₂.reverse hQpath hc₁b hc₂ ?_ ?_ ?_ ?_ ?_ ?_
        · intro w hwA2 hwQ
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwA2
          exact hQP w hwQ (hA2_sub w hwA2)
        · intro w hwQ hwc
          exact hQC w hwQ (hc1b_sub w hwc)
        · intro w hwc1b hwc2
          rcases hc12int w ((hc1ab_mem w).mpr (Or.inr hwc1b)) hwc2 with rfl | rfl
          · exact False.elim (hx_not_c1b hwc1b)
          · rfl
        · intro w hwc2 hwA2
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwA2
          rcases hPC_xy w (hA2_sub w hwA2) (hc2sub w hwc2) with hwx | hwy
          · exact hwx
          · exact False.elim (hy_not_A ((hA12mem y).mpr (Or.inr (hwy ▸ hwA2))))
        · intro w hwA2 hwc1b
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwA2
          rcases hPC_xy w (hA2_sub w hwA2) (hc1b_sub w hwc1b) with hwx | hwy
          · exact hx_not_c1b (hwx ▸ hwc1b)
          · exact hy_not_A ((hA12mem y).mpr (Or.inr (hwy ▸ hwA2)))
        · exact hQ_disj_c2
      have hCstar_le := hc.2 x _ hCstar
      simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at hCstar_le
      -- Path P* = A₁ + Q + c₁a.reverse + c₂.reverse + D
      have hA1Q : (A₁.append Q).IsPath :=
        isPath_append_of_inter_eq hA₁ hQpath (fun w hw1 hwQ => hQP w hwQ (hA1_sub w hw1))
      have hA1Qc1a : ((A₁.append Q).append c₁a.reverse).IsPath := by
        refine isPath_append_of_inter_eq hA1Q hc₁a.reverse ?_
        intro w hw hwc
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwc
        rw [SimpleGraph.Walk.support_append] at hw
        rcases List.mem_append.mp hw with hw1 | hwQt
        · rcases hPC_xy w (hA1_sub w hw1) (hc1a_sub w hwc) with hwx | hwy
          · exact False.elim (hx_not_A1 (hwx ▸ hw1))
          · exact False.elim (hy_not_c1a (hwy ▸ hwc))
        · exact hQC w (mem_support_and_ne_start_of_mem_tail hQpath hwQt).1 (hc1a_sub w hwc)
      have hA1Qc1ac2 : (((A₁.append Q).append c₁a.reverse).append c₂.reverse).IsPath := by
        refine isPath_append_of_inter_eq hA1Qc1a hc₂.reverse ?_
        intro w hw hwc2
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwc2
        rw [SimpleGraph.Walk.support_append] at hw
        rcases List.mem_append.mp hw with hw1 | hwc1at
        · rw [SimpleGraph.Walk.support_append] at hw1
          rcases List.mem_append.mp hw1 with hwA1 | hwQt
          · rcases hPC_xy w (hA1_sub w hwA1) (hc2sub w hwc2) with hwx | hwy
            · exact False.elim (hx_not_A1 (hwx ▸ hwA1))
            · exact False.elim (hy_not_A ((hA12mem y).mpr (Or.inl (hwy ▸ hwA1))))
          · exact False.elim (hQ_disj_c2 w (mem_support_and_ne_start_of_mem_tail hQpath hwQt).1 hwc2)
        · have hwc1a : w ∈ c₁a.support := by
            have := (mem_support_and_ne_start_of_mem_tail hc₁a.reverse hwc1at).1
            rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
          rcases hc12int w ((hc1ab_mem w).mpr (Or.inl hwc1a)) hwc2 with hwx | hwy
          · exact hwx
          · exact False.elim (hy_not_c1a (hwy ▸ hwc1a))
      have hPstar : ((((A₁.append Q).append c₁a.reverse).append c₂.reverse).append D).IsPath := by
        refine isPath_append_of_inter_eq hA1Qc1ac2 hD ?_
        intro w hw hwD
        have hwP : w ∈ p.support := (hPmem w).mpr (Or.inr (Or.inr hwD))
        rw [SimpleGraph.Walk.support_append] at hw
        rcases List.mem_append.mp hw with hw1 | hwc2t
        · rw [SimpleGraph.Walk.support_append] at hw1
          rcases List.mem_append.mp hw1 with hw2 | hwc1at
          · rw [SimpleGraph.Walk.support_append] at hw2
            rcases List.mem_append.mp hw2 with hwA1 | hwQt
            · exact False.elim (hAD w ((hA12mem w).mpr (Or.inl hwA1)) hwD)
            · have hwx' := hQP w (mem_support_and_ne_start_of_mem_tail hQpath hwQt).1 hwP
              exact False.elim ((mem_support_and_ne_start_of_mem_tail hQpath hwQt).2.1 hwx')
          · have hwc1a : w ∈ c₁a.support := by
              have := (mem_support_and_ne_start_of_mem_tail hc₁a.reverse hwc1at).1
              rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
            rcases hPC_xy w hwP (hc1a_sub w hwc1a) with hwx | hwy
            · exact False.elim (hAD x A.end_mem_support (hwx ▸ hwD))
            · exact False.elim (hy_not_c1a (hwy ▸ hwc1a))
        · have hwc2 : w ∈ c₂.support := by
            have := (mem_support_and_ne_start_of_mem_tail hc₂.reverse hwc2t).1
            rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
          rcases hPC_xy w hwP (hc2sub w hwc2) with hwx | hwy
          · exact False.elim (hAD x A.end_mem_support (hwx ▸ hwD))
          · exact hwy
      have hPstar_le := hp.2 a b _ hPstar
      simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at hPstar_le
      omega
    · -- Subcase 3b: x' ∈ B
      obtain ⟨B₁, B₂, hB₁, hB₂, hB12len, hB12mem, hB12int⟩ := path_split_at hB hx'B
      have hB1_sub : ∀ w ∈ B₁.support, w ∈ p.support := fun w hw =>
        (hPmem w).mpr (Or.inr (Or.inl ((hB12mem w).mpr (Or.inl hw))))
      have hB2_sub : ∀ w ∈ B₂.support, w ∈ p.support := fun w hw =>
        (hPmem w).mpr (Or.inr (Or.inl ((hB12mem w).mpr (Or.inr hw))))
      have hy_not_B1 : y ∉ B₁.support := fun hy1 =>
        hx'ne_y (hB12int y hy1 B₂.end_mem_support).symm
      have hx_not_B2 : x ∉ B₂.support := fun hx2 =>
        hx'ne_x (hB12int x B₁.start_mem_support hx2).symm
      -- Cycle 1: B₁ + Q + c₁b + c₂
      have hC1 : (((B₁.append Q).append c₁b).append c₂).IsCycle := by
        refine splice_four_paths_isCycle hB₁ hQpath hc₁b hc₂ ?_ ?_ ?_ ?_ ?_ ?_
        · intro w hw1 hwQ; exact hQP w hwQ (hB1_sub w hw1)
        · intro w hwQ hwc; exact hQC w hwQ (hc1b_sub w hwc)
        · intro w hwc1b hwc2
          rcases hc12int w ((hc1ab_mem w).mpr (Or.inr hwc1b)) hwc2 with rfl | rfl
          · exact False.elim (hx_not_c1b hwc1b)
          · rfl
        · intro w hwc2 hw1
          rcases hPC_xy w (hB1_sub w hw1) (hc2sub w hwc2) with rfl | rfl
          · rfl
          · exact False.elim (hy_not_B1 hw1)
        · intro w hw1 hwc1b
          rcases hPC_xy w (hB1_sub w hw1) (hc1b_sub w hwc1b) with rfl | rfl
          · exact hx_not_c1b hwc1b
          · exact hy_not_B1 hw1
        · exact hQ_disj_c2
      have hC1_le := hc.2 x _ hC1
      simp only [SimpleGraph.Walk.length_append] at hC1_le
      -- Cycle 2: B₂.reverse + Q + c₁a.reverse + c₂.reverse
      have hC2 : (((B₂.reverse.append Q).append c₁a.reverse).append c₂.reverse).IsCycle := by
        refine splice_four_paths_isCycle hB₂.reverse hQpath hc₁a.reverse hc₂.reverse ?_ ?_ ?_ ?_ ?_ ?_
        · intro w hw2 hwQ
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw2
          exact hQP w hwQ (hB2_sub w hw2)
        · intro w hwQ hwc
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwc
          exact hQC w hwQ (hc1a_sub w hwc)
        · intro w hwc1a hwc2
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwc1a hwc2
          rcases hc12int w ((hc1ab_mem w).mpr (Or.inl hwc1a)) hwc2 with rfl | rfl
          · rfl
          · exact False.elim (hy_not_c1a hwc1a)
        · intro w hwc2 hw2
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwc2 hw2
          rcases hPC_xy w (hB2_sub w hw2) (hc2sub w hwc2) with rfl | rfl
          · exact False.elim (hx_not_B2 hw2)
          · rfl
        · intro w hw2 hwc1a
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw2 hwc1a
          rcases hPC_xy w (hB2_sub w hw2) (hc1a_sub w hwc1a) with rfl | rfl
          · exact hx_not_B2 hw2
          · exact hy_not_c1a hwc1a
        · intro w hwQ hwc2
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwc2
          exact hQ_disj_c2 w hwQ hwc2
      have hC2_le := hc.2 y _ hC2
      simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at hC2_le
      omega
    · -- Subcase 3c: x' ∈ D (symmetric to 3a)
      obtain ⟨D₁, D₂, hD₁, hD₂, hD12len, hD12mem, hD12int⟩ := path_split_at hD hx'D
      have hD1_sub : ∀ w ∈ D₁.support, w ∈ p.support := fun w hw =>
        (hPmem w).mpr (Or.inr (Or.inr ((hD12mem w).mpr (Or.inl hw))))
      have hD2_sub : ∀ w ∈ D₂.support, w ∈ p.support := fun w hw =>
        (hPmem w).mpr (Or.inr (Or.inr ((hD12mem w).mpr (Or.inr hw))))
      have hy_not_D2 : y ∉ D₂.support := fun hy2 =>
        hx'ne_y (hD12int y D₁.start_mem_support hy2).symm
      have hx_not_D : x ∉ D.support := fun hxD => hAD x A.end_mem_support hxD
      -- Cycle C* = D₁ + Q + c₁a.reverse + c₂.reverse
      have hCstar : (((D₁.append Q).append c₁a.reverse).append c₂.reverse).IsCycle := by
        refine splice_four_paths_isCycle hD₁ hQpath hc₁a.reverse hc₂.reverse ?_ ?_ ?_ ?_ ?_ ?_
        · intro w hw1 hwQ; exact hQP w hwQ (hD1_sub w hw1)
        · intro w hwQ hwc
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwc
          exact hQC w hwQ (hc1a_sub w hwc)
        · intro w hwc1a hwc2
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwc1a hwc2
          rcases hc12int w ((hc1ab_mem w).mpr (Or.inl hwc1a)) hwc2 with rfl | rfl
          · rfl
          · exact False.elim (hy_not_c1a hwc1a)
        · intro w hwc2 hw1
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwc2
          rcases hPC_xy w (hD1_sub w hw1) (hc2sub w hwc2) with hwx | hwy
          · exact False.elim (hx_not_D ((hD12mem x).mpr (Or.inl (hwx ▸ hw1))))
          · exact hwy
        · intro w hw1 hwc1a
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwc1a
          rcases hPC_xy w (hD1_sub w hw1) (hc1a_sub w hwc1a) with hwx | hwy
          · exact hx_not_D ((hD12mem x).mpr (Or.inl (hwx ▸ hw1)))
          · exact hy_not_c1a (hwy ▸ hwc1a)
        · intro w hwQ hwc2
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwc2
          exact hQ_disj_c2 w hwQ hwc2
      have hCstar_le := hc.2 y _ hCstar
      simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at hCstar_le
      -- Path P* = A + c₂.reverse + c₁b.reverse + Q.reverse + D₂
      have hAc2 : (A.append c₂.reverse).IsPath := by
        refine isPath_append_of_inter_eq hA hc₂.reverse ?_
        intro w hwA hwc2
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwc2
        rcases hPC_xy w ((hPmem w).mpr (Or.inl hwA)) (hc2sub w hwc2) with hwx | hwy
        · exact hwx
        · exact False.elim (hAD y (hwy ▸ hwA) D.start_mem_support)
      have hAc2c1b : ((A.append c₂.reverse).append c₁b.reverse).IsPath := by
        refine isPath_append_of_inter_eq hAc2 hc₁b.reverse ?_
        intro w hw hwc1b
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwc1b
        rw [SimpleGraph.Walk.support_append] at hw
        rcases List.mem_append.mp hw with hwA | hwc2t
        · rcases hPC_xy w ((hPmem w).mpr (Or.inl hwA)) (hc1b_sub w hwc1b) with hwx | hwy
          · exact False.elim (hx_not_c1b (hwx ▸ hwc1b))
          · exact False.elim (hAD y (hwy ▸ hwA) D.start_mem_support)
        · have hwc2 : w ∈ c₂.support := by
            have := (mem_support_and_ne_start_of_mem_tail hc₂.reverse hwc2t).1
            rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
          rcases hc12int w ((hc1ab_mem w).mpr (Or.inr hwc1b)) hwc2 with hwx | hwy
          · exact False.elim (hx_not_c1b (hwx ▸ hwc1b))
          · exact hwy
      have hAc2c1bQ : (((A.append c₂.reverse).append c₁b.reverse).append Q.reverse).IsPath := by
        refine isPath_append_of_inter_eq hAc2c1b hQpath.reverse ?_
        intro w hw hwQ
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwQ
        rw [SimpleGraph.Walk.support_append] at hw
        rcases List.mem_append.mp hw with hw1 | hwc1bt
        · rw [SimpleGraph.Walk.support_append] at hw1
          rcases List.mem_append.mp hw1 with hwA | hwc2t
          · have hwx' : w = x' := hQP w hwQ ((hPmem w).mpr (Or.inl hwA))
            exact False.elim (hAD w hwA (hwx' ▸ hx'D))
          · have hwc2 : w ∈ c₂.support := by
              have := (mem_support_and_ne_start_of_mem_tail hc₂.reverse hwc2t).1
              rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
            exact False.elim (hQ_disj_c2 w hwQ hwc2)
        · have hwc1b : w ∈ c₁b.support := by
            have := (mem_support_and_ne_start_of_mem_tail hc₁b.reverse hwc1bt).1
            rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
          exact hQC w hwQ (hc1b_sub w hwc1b)
      have hPstar : ((((A.append c₂.reverse).append c₁b.reverse).append Q.reverse).append D₂).IsPath := by
        refine isPath_append_of_inter_eq hAc2c1bQ hD₂ ?_
        intro w hw hw2
        have hwD : w ∈ D.support := (hD12mem w).mpr (Or.inr hw2)
        have hwP : w ∈ p.support := (hPmem w).mpr (Or.inr (Or.inr hwD))
        rw [SimpleGraph.Walk.support_append] at hw
        rcases List.mem_append.mp hw with hw1 | hwQt
        · rw [SimpleGraph.Walk.support_append] at hw1
          rcases List.mem_append.mp hw1 with hw2' | hwc1bt
          · rw [SimpleGraph.Walk.support_append] at hw2'
            rcases List.mem_append.mp hw2' with hwA | hwc2t
            · exact False.elim (hAD w hwA hwD)
            · have hwc2 : w ∈ c₂.support := by
                have := (mem_support_and_ne_start_of_mem_tail hc₂.reverse hwc2t).1
                rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
              rcases hPC_xy w hwP (hc2sub w hwc2) with rfl | rfl
              · exact False.elim (hx_not_D hwD)
              · exact False.elim (hy_not_D2 hw2)
          · have hwc1b : w ∈ c₁b.support := by
              have := (mem_support_and_ne_start_of_mem_tail hc₁b.reverse hwc1bt).1
              rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
            rcases hPC_xy w hwP (hc1b_sub w hwc1b) with rfl | rfl
            · exact False.elim (hx_not_c1b hwc1b)
            · exact False.elim (hy_not_D2 hw2)
        · have hwQ : w ∈ Q.support := by
            have := (mem_support_and_ne_start_of_mem_tail hQpath.reverse hwQt).1
            rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
          exact hQP w hwQ hwP
      have hPstar_le := hp.2 a b _ hPstar
      simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at hPstar_le
      omega
  rcases path_split_two_ordered hp.1 hx₀P hy₀P hxy₀ with
    ⟨A, B, D, hA, hB, hD, _, hABD, hPmem, hAB, hBD, hAD⟩ |
    ⟨A, B, D, hA, hB, hD, _, hABD, hPmem, hAB, hBD, hAD⟩
  · exact hcore hxy₀ hinter A B D hA hB hD hABD hPmem hAB hBD hAD
  · have hinter_swap : p.support.toFinset ∩ c.support.toFinset = {y₀, x₀} := by
      rw [hinter, Finset.pair_comm]
    exact hcore hxy₀.symm hinter_swap A B D hA hB hD hABD hPmem hAB hBD hAD

private lemma zhan_three_connected {n : ℕ} {G : SimpleGraph (Fin n)} {a b u : Fin n}
    {p : G.Walk a b} {c : G.Walk u u}
    (hconn : OMA.S_longest_path_longest_cycle_common_vertices_k_connected.IsKConnected G 3)
    (hp : OMA.S_longest_path_longest_cycle_common_vertices_k_connected.IsLongestPath G p)
    (hc : OMA.S_longest_path_longest_cycle_common_vertices_k_connected.IsLongestCycle G c) :
    3 ≤ (p.support.toFinset ∩ c.support.toFinset).card := by
  have h2 : 2 ≤ (p.support.toFinset ∩ c.support.toFinset).card :=
    zhan_two_connected (isKConnected_mono (by omega) hconn) hp hc
  by_contra hlt
  have heq2 : (p.support.toFinset ∩ c.support.toFinset).card = 2 := by omega
  obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.mp heq2
  exact inter_ne_two_of_three_connected hconn hp hc hxy hpair

/-! ## Part 7: Hypotheses and Main Reduction Theorem -/

def H1 : Prop :=
  ∀ (n k : ℕ), 4 ≤ k → k ≤ 7 → ∀ (G : SimpleGraph (Fin n)),
    IsKConnected G k → (∀ w : Fin n, k ≤ G.degree w) →
    ∀ (a b u : Fin n) (p : G.Walk a b) (c : G.Walk u u),
      IsLongestPath G p → IsLongestCycle G c →
      k + 1 ≤ c.length → c.length ≤ p.length + 1 → p.length + 1 + c.length < n + k →
      3 ≤ (p.support.toFinset ∩ c.support.toFinset).card →
      k ≤ (p.support.toFinset ∩ c.support.toFinset).card

def H2 : Prop :=
  ∀ (n k : ℕ), 8 ≤ k → ∀ (G : SimpleGraph (Fin n)),
    IsKConnected G k → (∀ w : Fin n, k ≤ G.degree w) →
    ∀ (a b u : Fin n) (p : G.Walk a b) (c : G.Walk u u),
      IsLongestPath G p → IsLongestCycle G c →
      k + 1 ≤ c.length → c.length ≤ p.length + 1 → p.length + 1 + c.length < n + k →
      3 ≤ (p.support.toFinset ∩ c.support.toFinset).card →
      k ≤ (p.support.toFinset ∩ c.support.toFinset).card

theorem main : H1 → H2 → type_of% @OMA.S_longest_path_longest_cycle_common_vertices_k_connected.main := by
  intro hH1 hH2 n k hk G hconn a b u p c hp hc
  by_cases hk2 : k = 2
  · subst hk2
    exact zhan_two_connected hconn hp hc
  · by_cases hk3 : k = 3
    · subst hk3
      exact zhan_three_connected hconn hp hc
    · have hk4 : 4 ≤ k := by omega
      have hdeg : ∀ w : Fin n, k ≤ G.degree w := degree_ge_of_isKConnected hconn
      have hClb : k + 1 ≤ c.length := dirac_longest_cycle_ge hk hdeg hp hc
      have hCleP : c.length ≤ p.length + 1 := longest_cycle_le_longest_path_succ hp hc
      have h3 : 3 ≤ (p.support.toFinset ∩ c.support.toFinset).card :=
        zhan_three_connected (isKConnected_mono (by omega) hconn) hp hc
      by_cases hlarge : n + k ≤ p.length + 1 + c.length
      · exact pigeonhole_of_large_sum hp hc hlarge
      · have hsparse : p.length + 1 + c.length < n + k := by omega
        by_cases hk7 : k ≤ 7
        · exact hH1 n k hk4 hk7 G hconn hdeg a b u p c hp hc hClb hCleP hsparse h3
        · exact hH2 n k (by omega) G hconn hdeg a b u p c hp hc hClb hCleP hsparse h3

end OMA.R_longest_path_longest_cycle_common_vertices_k_connected_R1
