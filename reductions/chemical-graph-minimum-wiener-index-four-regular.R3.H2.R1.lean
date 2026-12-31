import OMAReductions.R_chemical_graph_minimum_wiener_index_four_regular_R3

/-!
# A weighted geodesic cut bound for one vertex of degree two

A dart goes from layer i to layer i+1 along a shortest s-t path.
Even an indispensable dart cannot cost anything outside a specific
interval of layers. Within the interval all split losses are charged
to singleton cuts. Both orientations of the shortcut must be credited.
The shifts at the two neighbours give additional strictly positive costs.

Background: Knor, Škrekovski, Tepeh, arXiv:2303.11405, Conjecture 2.
The split is the one discussed by @brownjasonlee and formalized in R2.
The inherited strict tests are converted by @Alex-Bouchet's shift_budget.
-/

namespace OMA.R_chemical_graph_minimum_wiener_index_four_regular_R3_H2_R1

open SimpleGraph Classical Finset
open OMA.S_chemical_graph_minimum_wiener_index_four_regular

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {u v x y : Fin n}

-- Adapted from the merged R1.H2.R2 by @drdedge (degree, connectivity,
-- detour and parity lemmas), https://github.com/lefttosolve2/open-math-agents/blob/30cccede94219b1917fac57367fbf63a754f3aaa/reductions/chemical-graph-minimum-wiener-index-four-regular.R1.H2.R2.lean
/-- The two endpoints lose a bond and can gain at most one.
Only the vertex through which the edge is rerouted needs spare capacity. -/
private lemma reroute_degree (hc : Chemical G) (hxy : G.Adj x y) (hu : G.degree u ≤ 2)
    (hH : H = G \ edge x y ⊔ edge u x ⊔ edge u y) (w : Fin n) : H.degree w ≤ 4 := by
  have hnew (a b : Fin n) (hab : H.Adj a b) :
      (G.Adj a b ∧ ¬ (edge x y).Adj a b) ∨
        (a = u ∧ (b = x ∨ b = y)) ∨ (b = u ∧ (a = x ∨ a = y)) := by
    rw [hH] at hab
    rcases hab with ((h | h) | h)
    · exact .inl h
    · rcases ((edge_adj u x a b).mp h).1 with h | h
      · exact .inr (.inl ⟨h.1, .inl h.2⟩)
      · exact .inr (.inr ⟨h.2, .inl h.1⟩)
    · rcases ((edge_adj u y a b).mp h).1 with h | h
      · exact .inr (.inl ⟨h.1, .inr h.2⟩)
      · exact .inr (.inr ⟨h.2, .inr h.1⟩)
  rw [← card_neighborFinset_eq_degree]
  by_cases hw : w = u
  · subst w
    have hsub : H.neighborFinset u ⊆ insert x (insert y (G.neighborFinset u)) := by
      intro z hz
      have hadj := (H.mem_neighborFinset _ _).mp hz
      rcases hnew u z hadj with h | h | h
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr h.1))
      · exact Finset.mem_insert.mpr (h.2.imp_right fun hz => Finset.mem_insert.mpr (.inl hz))
      · exact (hadj.ne h.1.symm).elim
    have h1 := Finset.card_insert_le x (insert y (G.neighborFinset u))
    have h2 := Finset.card_insert_le y (G.neighborFinset u)
    rw [card_neighborFinset_eq_degree] at h2
    exact (Finset.card_le_card hsub).trans (by omega)
  by_cases h : w = x ∨ w = y
  · obtain ⟨z, hz, he⟩ : ∃ z, G.Adj w z ∧ (edge x y).Adj w z := by
      rcases h with rfl | rfl
      · exact ⟨y, hxy, (edge_adj ..).mpr ⟨.inl ⟨rfl, rfl⟩, hxy.ne⟩⟩
      · exact ⟨x, hxy.symm, (edge_adj ..).mpr ⟨.inr ⟨rfl, rfl⟩, hxy.ne.symm⟩⟩
    have hsub : H.neighborFinset w ⊆ insert u ((G.neighborFinset w).erase z) := by
      intro a ha
      rcases hnew w a ((H.mem_neighborFinset _ _).mp ha) with h | h | h
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨fun h' => h.2 (h'.symm ▸ he), (G.mem_neighborFinset _ _).mpr h.1⟩)
      · exact (hw h.1).elim
      · exact Finset.mem_insert.mpr (.inl h.1)
    have hz' := (G.mem_neighborFinset _ _).mpr hz
    have hpos := Finset.card_pos.mpr ⟨z, hz'⟩
    have h1 := Finset.card_insert_le u ((G.neighborFinset w).erase z)
    rw [Finset.card_erase_of_mem hz'] at h1
    refine (Finset.card_le_card hsub).trans (h1.trans ?_)
    rw [Nat.sub_add_cancel hpos, card_neighborFinset_eq_degree]
    exact hc.2 w
  · have hsub : H.neighborFinset w ⊆ G.neighborFinset w := by
      intro a ha
      rcases hnew w a ((H.mem_neighborFinset _ _).mp ha) with h' | h' | h'
      · exact (G.mem_neighborFinset _ _).mpr h'.1
      · exact (hw h'.1).elim
      · exact (h h'.2).elim
    exact (Finset.card_le_card hsub).trans ((card_neighborFinset_eq_degree ..).le.trans (hc.2 w))

private lemma reroute_connected (hc : G.Connected)
    (hr : ∀ a b, G.Adj a b → H.Adj a b ∨ (H.Adj u a ∧ H.Adj u b)) : H.Connected := by
  have transfer {a b : Fin n} (p : G.Walk a b) : H.Reachable a b := by
    induction p with
    | nil => exact .refl _
    | cons he _ ih =>
      rcases hr _ _ he with h | h
      · exact h.reachable.trans ih
      · exact h.1.symm.reachable.trans (h.2.reachable.trans ih)
  have := hc.nonempty
  exact ⟨fun a b => (hc a b).elim transfer⟩

private lemma to_hub (h : H.Connected)
    (hr : ∀ a b, G.Adj a b → H.Adj a b ∨ (H.Adj u a ∧ H.Adj u b))
    {a b : Fin n} (p : G.Walk a b) : H.dist u b ≤ H.dist u a + p.length := by
  induction p with
  | nil => exact le_rfl
  | @cons a c b he p ih =>
    have hac : H.dist u c ≤ H.dist u a + 1 := by
      rcases hr _ _ he with h' | h'
      · exact (h.dist_triangle (v := a)).trans (by rw [dist_eq_one_iff_adj.mpr h'])
      · rw [dist_eq_one_iff_adj.mpr h'.2]
        exact Nat.le_add_left _ _
    rw [Walk.length_cons]
    omega

private lemma through_hub (h : H.Connected)
    (hr : ∀ a b, G.Adj a b → H.Adj a b ∨ (H.Adj u a ∧ H.Adj u b))
    {a b : Fin n} (p : G.Walk a b) : H.dist a b ≤ p.length + 1 := by
  induction p with
  | nil => simp
  | @cons a c b he p ih =>
    rw [Walk.length_cons]
    rcases hr _ _ he with h' | h'
    · have ht := h.dist_triangle (u := a) (v := c) (w := b)
      rw [dist_eq_one_iff_adj.mpr h'] at ht
      omega
    · have ht := h.dist_triangle (u := a) (v := u) (w := b)
      have hu := to_hub h hr p
      rw [dist_eq_one_iff_adj.mpr h'.2] at hu
      rw [dist_eq_one_iff_adj.mpr h'.1.symm] at ht
      omega

private lemma hub_bound (hc : G.Connected) (h : H.Connected)
    (hr : ∀ a b, G.Adj a b → H.Adj a b ∨ (H.Adj u a ∧ H.Adj u b))
    (hx : H.Adj u x) (hy : H.Adj u y) (t : Fin n) :
    H.dist u t ≤ min (G.dist u t) (1 + min (G.dist x t) (G.dist y t)) := by
  have bound (s : Fin n) : H.dist u t ≤ H.dist u s + G.dist s t := by
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist s t
    exact hp ▸ to_hub h hr p
  refine le_min ?_ ?_
  · simpa using bound u
  · rw [min_def]
    split
    · simpa only [dist_eq_one_iff_adj.mpr hx] using bound x
    · simpa only [dist_eq_one_iff_adj.mpr hy] using bound y

/-- The distance sum is even. Working with this exact identity keeps the edge
test sharp after summation over all darts. -/
private lemma twice_wiener (G : SimpleGraph (Fin n)) :
    2 * wiener G = ∑ s, ∑ t, G.dist s t := by
  let f (s t : Fin n) := if s < t then G.dist s t else 0
  have hp (s t) : G.dist s t = f s t + f t s := by
    rcases lt_trichotomy s t with h | h | h
    · simp [f, h, h.not_gt]
    · simp [f, h]
    · simp [f, h, h.not_gt, SimpleGraph.dist_comm (G := G) (u := s) (v := t)]
  have hs : (∑ s, ∑ t, G.dist s t) = 2 * ∑ s, ∑ t, f s t := by
    simp_rw [hp, sum_add_distrib]
    rw [sum_comm (f := fun s t => f t s), two_mul]
  unfold wiener
  rw [hs, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

/-- The complete directed interface between levels i and i+1. -/
private noncomputable def front (G : SimpleGraph (Fin n)) (s t : Fin n) (i : ℕ) :
    Finset G.Dart :=
  univ.filter fun e => G.dist e.fst s = i ∧ i + 1 + G.dist e.snd t = G.dist s t

private noncomputable def band (G : SimpleGraph (Fin n)) (v s t : Fin n) :=
  Ico (G.dist s t - G.dist v t) (min (G.dist s t) (G.dist v s))

private noncomputable def credit (v : Fin n) (e : G.Dart) (s t : Fin n) :=
  G.dist s t - (G.dist v s + 1 + min (G.dist e.fst t) (G.dist e.snd t))

private noncomputable def debit (v : Fin n) (e : G.Dart) (s t : Fin n) :=
  ∑ i ∈ band G v s t, if front G s t i = {e} then 1 else 0

private noncomputable def premium (v : Fin n) (e : G.Dart) : ℕ :=
  if v ≠ e.fst ∧ v ≠ e.snd ∧ (G.Adj e.fst v ∨ G.Adj e.snd v) then 1 else 0

/-- Detect a necessary crossing using only the old distances. -/
private lemma crossing (hc : G.Connected)
    (keep : ∀ a b, G.Adj a b → H.Adj a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (s t : Fin n) :
    H.dist s t ≤ G.dist s t ∨
    G.dist x s + 1 + G.dist y t ≤ G.dist s t ∨
    G.dist y s + 1 + G.dist x t ≤ G.dist s t := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist s t
  suffices (∃ q : H.Walk s t, q.length = p.length) ∨
      G.dist x s + 1 + G.dist y t ≤ p.length ∨
      G.dist y s + 1 + G.dist x t ≤ p.length by
    rw [← hp]
    exact this.imp_left fun ⟨q, hq⟩ => (dist_le q).trans_eq hq
  clear hp
  induction p with
  | nil => exact .inl ⟨.nil, rfl⟩
  | @cons a b c hab p ih =>
    rw [Walk.length_cons]
    rcases keep a b hab with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have step (z : Fin n) : G.dist z a ≤ G.dist z b + 1 :=
        (hc.dist_triangle (v := b)).trans (by rw [dist_eq_one_iff_adj.mpr hab.symm])
      rcases ih with ⟨q, hq⟩ | left | right
      · exact .inl ⟨.cons h q, by rw [Walk.length_cons, hq]⟩
      · right; left; have := step x; omega
      · right; right; have := step y; omega
    · right; left; rw [dist_self]; have := dist_le p; omega
    · right; right; rw [dist_self]; have := dist_le p; omega

private lemma across (hc : G.Connected) (h : G.Adj x y) (s t : Fin n) :
    G.dist s t ≤ G.dist x s + 1 + G.dist y t := by
  have a : G.dist s t ≤ G.dist s x + G.dist x t := hc.dist_triangle
  have b : G.dist x t ≤ G.dist x y + G.dist y t := hc.dist_triangle
  rw [SimpleGraph.dist_comm (G := G) (u := s) (v := x)] at a
  rw [dist_eq_one_iff_adj.mpr h] at b
  omega

/-- A competing dart at the same level would have a prefix and suffix
too short to touch the removed edge. Thus this level must be a singleton. -/
private lemma unique_front (hc : G.Connected) (hh : H.Connected) (e : G.Dart)
    (keep : ∀ a b, G.Adj a b → H.Adj a b ∨
      (a = e.fst ∧ b = e.snd) ∨ (a = e.snd ∧ b = e.fst))
    (s t : Fin n) (inc : G.dist s t < H.dist s t)
    (hit : G.dist e.fst s + 1 + G.dist e.snd t ≤ G.dist s t) :
    front G s t (G.dist e.fst s) = {e} := by
  have he := le_antisymm hit (across hc e.adj s t)
  have h₁ : G.dist e.fst s + 1 ≤ G.dist e.snd s := by
    have h : G.dist s t ≤ G.dist s e.snd + G.dist e.snd t := hc.dist_triangle
    rw [SimpleGraph.dist_comm (G := G) (u := s) (v := e.snd)] at h
    omega
  have h₂ : G.dist e.snd t + 1 ≤ G.dist e.fst t := by
    have h : G.dist s t ≤ G.dist s e.fst + G.dist e.fst t := hc.dist_triangle
    rw [SimpleGraph.dist_comm (G := G) (u := s) (v := e.fst)] at h
    omega
  ext d
  simp only [front, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨hd, hl⟩
    rcases keep _ _ d.adj with hk | h | h
    · have a : H.dist s d.fst ≤ G.dist s d.fst := by
        have ht := crossing hc keep s d.fst
        rw [SimpleGraph.dist_comm (G := G) (u := d.fst) (v := s)] at hd
        omega
      have b : H.dist d.snd t ≤ G.dist d.snd t := by
        have ht := crossing hc keep d.snd t
        omega
      have : H.dist s t ≤ H.dist d.fst s + 1 + H.dist d.snd t := across hh hk s t
      rw [SimpleGraph.dist_comm (G := H) (u := d.fst) (v := s)] at this
      rw [SimpleGraph.dist_comm (G := G) (u := d.fst) (v := s)] at hd
      omega
    · exact Dart.ext _ _ (Prod.ext h.1 h.2)
    · rw [h.1] at hd
      omega
  · rintro rfl
    exact ⟨rfl, he⟩

/-- The new route through v also clips both ends of the layer interval. -/
private lemma charge (hc : G.Connected) (hh : H.Connected) (e : G.Dart)
    (keep : ∀ a b, G.Adj a b → H.Adj a b ∨
      (a = e.fst ∧ b = e.snd) ∨ (a = e.snd ∧ b = e.fst))
    (via : ∀ s t, H.dist s t ≤ G.dist v s + 1 + min (G.dist e.fst t) (G.dist e.snd t))
    (s t : Fin n) (inc : G.dist s t < H.dist s t)
    (hit : G.dist e.fst s + 1 + G.dist e.snd t ≤ G.dist s t) :
    1 ≤ debit v e s t := by
  have a := via s t
  have b := via t s
  rw [SimpleGraph.dist_comm (G := H) (u := t) (v := s)] at b
  have mem : G.dist e.fst s ∈ band G v s t := by
    rw [band, mem_Ico]
    have := across hc e.adj s t
    omega
  unfold debit
  refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) mem)
  rw [if_pos (unique_front hc hh e keep s t inc hit)]

/-- A shortcut via v can pay in at most one direction. -/
private lemma pair_bound (hc : G.Connected) (hh : H.Connected) (e : G.Dart)
    (keep : ∀ a b, G.Adj a b → H.Adj a b ∨
      (a = e.fst ∧ b = e.snd) ∨ (a = e.snd ∧ b = e.fst))
    (via : ∀ s t, H.dist s t ≤ G.dist v s + 1 + min (G.dist e.fst t) (G.dist e.snd t))
    (cap : ∀ s t, H.dist s t ≤ G.dist s t + 1) (s t : Fin n) :
    H.dist s t + (credit v e s t + credit v e t s) ≤
      G.dist s t + (debit v e s t + debit v e t s) := by
  have sym := SimpleGraph.dist_comm (G := G) (u := t) (v := s)
  have rev := SimpleGraph.dist_comm (G := H) (u := t) (v := s)
  have a := via s t
  have b := via t s
  unfold credit
  by_cases inc : G.dist s t < H.dist s t
  · have upper := cap s t
    rcases (crossing hc keep s t).resolve_left inc.not_ge with hit | hit
    · have := charge hc hh e keep via s t inc hit
      omega
    · have := charge hc hh e keep via t s (by omega) (by omega)
      omega
  have tri (z : Fin n) : G.dist s t ≤ G.dist z s + G.dist z t := by
    rw [SimpleGraph.dist_comm (G := G) (u := z) (v := s)]
    exact hc.dist_triangle
  have tv := tri v
  have tx := tri e.fst
  have ty := tri e.snd
  have t₁ := across hc e.adj s t
  have t₂ := across hc e.adj.symm s t
  omega

private lemma shift_eq (h : G.Adj y v) (hxy : G.Adj x y) (hxv : x ≠ v) :
    G \ edge x y ⊔ edge v x ⊔ edge v y = G \ edge x y ⊔ edge x v := by
  have inc : edge v y ≤ G \ edge x y := by
    intro a b hab
    rcases ((edge_adj ..).mp hab).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨h.symm, by simp [edge_adj, hxv.symm, hxy.ne.symm]⟩
    · exact ⟨h, by simp [edge_adj, hxv.symm, hxy.ne.symm]⟩
  rw [sup_eq_left.mpr (inc.trans (le_sup_left : G \ edge x y ≤ G \ edge x y ⊔ edge v x)),
    edge_comm v x]

/-- Every shift is a split. Strict stability at the hub gives an
extra unit for each dart representing such a move. -/
private lemma split_minimum (hc : Chemical G) (hv : G.degree v = 2)
    (hm : ∀ K : SimpleGraph (Fin n), Chemical K → wiener G ≤ wiener K)
    (strict : ∀ x y, G.Adj x y → G.Adj y v → x ≠ v →
      wiener G < wiener (G \ edge x y ⊔ edge x v))
    (e : G.Dart) :
    (∑ s, ∑ t, credit v e s t) + premium v e ≤ ∑ s, ∑ t, debit v e s t := by
  by_cases hi : v = e.fst ∨ v = e.snd
  · have z (s t : Fin n) : credit v e s t = 0 := by
      have tri : G.dist s t ≤ G.dist v s + G.dist v t := by
        rw [SimpleGraph.dist_comm (G := G) (u := v) (v := s)]
        exact hc.1.dist_triangle
      have h₁ : G.dist e.fst t ≤ G.dist e.fst e.snd + G.dist e.snd t := hc.1.dist_triangle
      have h₂ : G.dist e.snd t ≤ G.dist e.snd e.fst + G.dist e.fst t := hc.1.dist_triangle
      rw [dist_eq_one_iff_adj.mpr e.adj] at h₁
      rw [dist_eq_one_iff_adj.mpr e.adj.symm] at h₂
      unfold credit
      rcases hi with h | h <;> rw [h] at tri ⊢ <;> omega
    have hz : premium v e = 0 := by unfold premium; split <;> grind
    simp only [z, hz, sum_const_zero, add_zero, Nat.zero_le]
  obtain ⟨hx,hy⟩ : v ≠ e.fst ∧ v ≠ e.snd := not_or.mp hi
  let K := G \ edge e.fst e.snd ⊔ edge v e.fst ⊔ edge v e.snd
  have ex : K.Adj v e.fst := .inl (.inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,hx⟩))
  have ey : K.Adj v e.snd := .inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,hy⟩)
  have keep (a b : Fin n) (h : G.Adj a b) : K.Adj a b ∨
      (a = e.fst ∧ b = e.snd) ∨ (a = e.snd ∧ b = e.fst) := by
    by_cases cut : (edge e.fst e.snd).Adj a b
    · exact .inr ((edge_adj ..).mp cut).1
    · exact .inl (.inl (.inl ⟨h,cut⟩))
  have hr (a b : Fin n) (h : G.Adj a b) : K.Adj a b ∨ (K.Adj v a ∧ K.Adj v b) := by
    rcases keep a b h with hh | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl hh
    · exact .inr ⟨ex,ey⟩
    · exact .inr ⟨ey,ex⟩
  have hh := reroute_connected hc.1 hr
  have lower : wiener G + premium v e ≤ wiener K := by
    unfold premium
    split
    · next h =>
      rcases h.2.2 with ha | ha
      · have eq : K = G \ edge e.snd e.fst ⊔ edge e.snd v := by
          dsimp only [K]
          rw [edge_comm e.fst e.snd, sup_right_comm]
          exact shift_eq ha e.adj.symm hy.symm
        rw [eq]
        exact strict _ _ e.adj.symm ha hy.symm
      · have eq : K = G \ edge e.fst e.snd ⊔ edge e.fst v := shift_eq ha e.adj hx.symm
        rw [eq]
        exact strict _ _ e.adj ha hx.symm
    · exact hm K ⟨hh, reroute_degree hc e.adj hv.le rfl⟩
  have via (s t : Fin n) : K.dist s t ≤ G.dist v s + 1 + min (G.dist e.fst t) (G.dist e.snd t) := by
    have a := hub_bound hc.1 hh hr ex ey s
    have b := hub_bound hc.1 hh hr ex ey t
    have h : K.dist s t ≤ K.dist s v + K.dist v t := hh.dist_triangle
    rw [SimpleGraph.dist_comm (G := K) (u := s) (v := v)] at h
    omega
  have cap (s t : Fin n) : K.dist s t ≤ G.dist s t + 1 := by
    obtain ⟨p,hp⟩ := hc.1.exists_walk_length_eq_dist s t
    rw [← hp]
    exact through_hub hh hr p
  have eq := sum_le_sum (s := univ) fun s _ =>
    sum_le_sum (s := univ) fun t _ => pair_bound hc.1 hh e keep via cap s t
  simp only [sum_add_distrib, ← twice_wiener] at eq
  rw [sum_comm (f := fun s t => credit v e t s), sum_comm (f := fun s t => debit v e t s)] at eq
  omega

/-- Change the order of summation from darts to shortest-path layers.
A section of size other than one contributes zero even when it carries
a lot of weight. -/
private lemma layer_bill (w : G.Dart → ℕ) (v s t : Fin n) :
    (∑ e : G.Dart, w e * debit v e s t) =
      ∑ i ∈ band G v s t, if (front G s t i).card = 1 then
        ∑ e ∈ front G s t i, w e else 0 := by
  simp only [debit, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : (front G s t i).card = 1
  · obtain ⟨d,hd⟩ := card_eq_one.mp h
    simp [hd]
  · rw [if_neg h]
    apply sum_eq_zero
    intro d _
    have ne : front G s t i ≠ {d} := fun eq => h (eq ▸ card_singleton _)
    simp [ne]

private lemma weighted
    (tests : ∀ e : G.Dart, (∑ s, ∑ t, credit v e s t) + premium v e ≤
      ∑ s, ∑ t, debit v e s t)
    (w : G.Dart → ℕ) :
    (∑ e : G.Dart, w e * ((∑ s, ∑ t, credit v e s t) + premium v e)) ≤
      ∑ s, ∑ t, ∑ i ∈ band G v s t,
        if (front G s t i).card = 1 then ∑ e ∈ front G s t i, w e else 0 := by
  refine (sum_le_sum (s := univ) fun e _ => Nat.mul_le_mul_left (w e) (tests e)).trans_eq ?_
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [sum_comm]
  exact sum_congr rfl fun t _ => layer_bill w v s t

/-- The excluded prefix and suffix are disjoint, and their total size
over ordered pairs is twice a single truncated distance sum. -/
private lemma clip_count (hc : G.Connected) (v s t : Fin n) :
    (band G v s t).card + (G.dist s t - G.dist v s) +
      (G.dist t s - G.dist v t) = G.dist s t := by
  have h : G.dist s t ≤ G.dist s v + G.dist v t := hc.dist_triangle
  rw [SimpleGraph.dist_comm (G := G) (u := s) (v := v)] at h
  rw [band, Nat.card_Ico, SimpleGraph.dist_comm (G := G) (u := t) (v := s)]
  omega

private lemma count_all (hc : G.Connected) (v : Fin n) :
    (∑ s, ∑ t, ∑ d : G.Dart, debit v d s t) +
      (∑ s, ∑ t, ∑ i ∈ band G v s t, if (front G s t i).card = 1 then 0 else 1) +
      2 * (∑ s, ∑ t, (G.dist s t - G.dist v s)) = 2 * wiener G := by
  have pair (s t : Fin n) :
      (∑ d : G.Dart, debit v d s t) +
        (∑ i ∈ band G v s t, if (front G s t i).card = 1 then 0 else 1) +
        (G.dist s t - G.dist v s) + (G.dist t s - G.dist v t) = G.dist s t := by
    have one := layer_bill (G := G) (fun _ => 1) v s t
    simp only [one_mul, sum_const, smul_eq_mul, mul_one] at one
    refine Eq.trans ?_ (clip_count hc v s t)
    rw [one, ← sum_add_distrib]
    congr 2
    rw [card_eq_sum_ones]
    refine sum_congr rfl fun i _ => ?_
    split <;> omega
  have total := sum_congr (s₁ := univ) rfl fun s _ =>
    sum_congr (s₁ := univ) rfl fun t _ => pair s t
  simp only [sum_add_distrib, ← twice_wiener] at total
  rw [sum_comm (f := fun s t => G.dist t s - G.dist v t)] at total
  omega

/-- Count the darts directed out of each of the two neighbours, omitting v. -/
private lemma six (hv : G.degree v = 2) (full : ∀ a, a ≠ v → G.degree a = 4) :
    (∑ d : G.Dart, if G.Adj d.fst v ∧ v ≠ d.snd then 1 else 0) = 6 := by
  let f := fun d : G.Dart => if G.Adj d.fst v ∧ v ≠ d.snd then 1 else 0
  have row (z : Fin n) :
      (∑ d : G.Dart with d.fst = z, f d) = if z ∈ G.neighborFinset v then 3 else 0 := by
    simp only [mem_neighborFinset]
    split
    · next h =>
      let e : G.Dart := ⟨(z,v),h.symm⟩
      let A := univ.filter fun d : G.Dart => d.fst = z
      have he : e ∈ A := mem_filter.mpr ⟨mem_univ _,rfl⟩
      have ha : A.card = 4 := (G.dart_fst_fiber_card_eq_degree z).trans (full z h.ne.symm)
      have aux (d : G.Dart) (hd : d ∈ A) : f d + (if d = e then 1 else 0) = 1 := by
        have eq : d.fst = z := (mem_filter.mp hd).2
        by_cases hy : v = d.snd
        · have de : d = e := Dart.ext _ _ (Prod.ext eq hy.symm)
          simp [f, de, e]
        · have ne : d ≠ e := fun k => hy (k ▸ rfl)
          simp [f, eq, hy, ne, h.symm]
      have tot := sum_congr (s₁ := A) rfl aux
      rw [sum_add_distrib, sum_ite_eq', if_pos he, sum_const, ha, smul_eq_mul] at tot
      change (∑ d ∈ A, f d) = 3
      omega
    · next h =>
      apply sum_eq_zero
      intro d hd
      exact if_neg fun p => h (by rw [← (mem_filter.mp hd).2]; exact p.1.symm)
  rw [← sum_fiberwise (univ : Finset G.Dart) (fun d => d.fst) f]
  simp_rw [row]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, card_neighborFinset_eq_degree, hv]
  rfl

/-- Both orientations count. There is an overlap of at most two darts,
and precisely zero overlap when the neighbours are not adjacent. -/
private lemma count_premium (hv : G.degree v = 2) (full : ∀ a, a ≠ v → G.degree a = 4)
    {a b : Fin n} (neigh : G.neighborFinset v = {a,b}) :
    (if G.Adj a b then 10 else 12) ≤ ∑ d : G.Dart, premium v d := by
  let f := fun d : G.Dart => if G.Adj d.fst v ∧ v ≠ d.snd then 1 else 0
  let both := fun d : G.Dart => if G.Adj d.fst v ∧ G.Adj d.snd v then 1 else 0
  have each (d : G.Dart) : f d + f d.symm ≤ premium v d + both d := by
    have h₁ := fun h : G.Adj d.fst v => h.ne.symm
    have h₂ := fun h : G.Adj d.snd v => h.ne.symm
    simp only [f, show d.symm.fst = d.snd from rfl, show d.symm.snd = d.fst from rfl, premium, both]
    split_ifs <;> grind
  have lim : (∑ d, both d) ≤ if G.Adj a b then 2 else 0 := by
    let A := univ.filter fun d : G.Dart => G.Adj d.fst v ∧ G.Adj d.snd v
    have ends (d : G.Dart) (hd : d ∈ A) :
        (d.fst = a ∧ d.snd = b) ∨ (d.fst = b ∧ d.snd = a) := by
      have hf := (G.mem_neighborFinset v _).mpr (mem_filter.mp hd).2.1.symm
      have hs := (G.mem_neighborFinset v _).mpr (mem_filter.mp hd).2.2.symm
      simp only [neigh, mem_insert, mem_singleton] at hf hs
      have := d.fst_ne_snd
      grind
    unfold both
    rw [← sum_filter, ← card_eq_sum_ones]
    change A.card ≤ _
    split
    · next h =>
      let e : G.Dart := ⟨(a,b),h⟩
      have sub : A ⊆ {e,e.symm} := by
        intro d hd
        rcases ends d hd with p | p
        · exact mem_insert.mpr (.inl (Dart.ext _ _ (Prod.ext p.1 p.2)))
        · exact mem_insert.mpr (.inr (mem_singleton.mpr (Dart.ext _ _ (Prod.ext p.1 p.2))))
      exact (card_le_card sub).trans (by simp [Ne.symm e.symm_ne])
    · next h =>
      suffices A = ∅ by simp [this]
      apply eq_empty_of_forall_notMem
      intro d hd
      apply h
      rcases ends d hd with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · rw [← ha, ← hb]; exact d.adj
      · rw [← hb, ← ha]; exact d.adj.symm
  have rev : (∑ d : G.Dart, f d.symm) = ∑ d, f d :=
    Equiv.sum_comp (Dart.symm_involutive.toPerm : G.Dart ≃ G.Dart) f
  have hf : (∑ d, f d) = 6 := six hv full
  have hs := sum_le_sum (s := univ) fun d _ => each d
  rw [sum_add_distrib, sum_add_distrib, rev, hf] at hs
  split_ifs at * <;> omega

private lemma first_step (hc : G.Connected) {s t : Fin n} (h : s ≠ t) :
    ∃ z, G.Adj s z ∧ G.dist s t = G.dist z t + 1 := by
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist s t
  cases p with
  | nil => exact (h rfl).elim
  | @cons _ z _ e q =>
    have up : G.dist s t ≤ G.dist s z + G.dist z t := hc.dist_triangle
    rw [dist_eq_one_iff_adj.mpr e] at up
    rw [Walk.length_cons] at hp
    have := dist_le q
    exact ⟨z,e,by omega⟩

private lemma spent {e : G.Dart} {s t : Fin n} (h : debit v e s t ≠ 0) :
    G.dist e.fst s + 1 + G.dist e.snd t = G.dist s t ∧
    G.dist e.snd t < G.dist v t ∧
    front G s t (G.dist e.fst s) = {e} ∧ debit v e s t ≤ 1 := by
  have one (i : ℕ) (eq : front G s t i = {e}) :
      G.dist e.fst s = i ∧ i + 1 + G.dist e.snd t = G.dist s t :=
    (mem_filter.mp (show e ∈ front G s t i by rw [eq]; simp)).2
  obtain ⟨i,hi,he⟩ : ∃ i ∈ band G v s t, front G s t i = {e} := by
    by_contra! bad
    exact h (sum_eq_zero fun i hi => if_neg (bad i hi))
  obtain ⟨hi',hit⟩ := one i he
  have := (mem_Ico.mp hi).1
  refine ⟨by omega, by omega, by rw [hi']; exact he, ?_⟩
  unfold debit
  rw [sum_eq_single_of_mem i hi, if_pos he]
  · intro j _ hji
    exact if_neg fun hj => hji ((one j hj).1.symm.trans hi')

/-- In a triangle, charges ending right at the shifted neighbour are
already paid for by the v-row. The last dart from the other neighbour
would otherwise be a competing geodesic at the very same level. -/
private lemma terminal (hc : G.Connected) (e : G.Dart) (b : Fin n)
    (neigh : G.neighborFinset v = {e.snd,b}) (link : G.Adj b e.snd)
    (diff : e.fst ≠ b) (hxv : e.fst ≠ v) (s : Fin n) :
    debit v e s e.snd ≤ credit v e v s := by
  by_cases hd : debit v e s e.snd = 0
  · exact hd.trans_le (Nat.zero_le _)
  obtain ⟨hit,_,single,small⟩ := spent hd
  rw [dist_self, add_zero, SimpleGraph.dist_comm (G := G) (u := s) (v := e.snd)] at hit
  have neq : v ≠ s := by
    rintro rfl
    have h := (G.mem_neighborFinset _ _).mp (show e.snd ∈ G.neighborFinset v by simp [neigh])
    have h₁ := dist_eq_one_iff_adj.mpr h.symm
    exact hxv (hc.dist_eq_zero_iff.mp (show G.dist e.fst v = 0 by omega))
  obtain ⟨z,hvz,hz⟩ := first_step hc neq
  have hz' := (G.mem_neighborFinset _ _).mpr hvz
  rw [neigh, mem_insert, mem_singleton] at hz'
  have hb : G.dist e.snd s ≤ G.dist b s := by
    have up : G.dist e.snd s ≤ G.dist e.snd b + G.dist b s := hc.dist_triangle
    rw [dist_eq_one_iff_adj.mpr link.symm] at up
    by_contra! hlt
    let d : G.Dart := ⟨(b,e.snd),link⟩
    have hm : d ∈ front G s e.snd (G.dist e.fst s) := by
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      change G.dist b s = _ ∧ _ + 1 + G.dist e.snd e.snd = _
      rw [dist_self, SimpleGraph.dist_comm (G := G) (u := s) (v := e.snd)]
      omega
    rw [single, mem_singleton] at hm
    exact diff (congrArg (fun k : G.Dart => k.fst) hm.symm)
  unfold credit
  rw [SimpleGraph.dist_self]
  rcases hz' with hz' | hz' <;> rw [hz'] at hz <;> omega

/-- A nonterminal charge forces a unique two-step path through the
shifted neighbour. The other endpoint is outside the closed hub ball. -/
private lemma arm (hc : G.Connected) {e : G.Dart} {s t : Fin n}
    (hd : debit v e s t ≠ 0) (ht : t ≠ e.snd) :
    ∃ z, G.Adj e.snd z ∧ 1 < G.dist v z ∧ G.dist e.fst z = 2 ∧
      ∀ w, G.Adj e.fst w → G.Adj w z → w = e.snd := by
  obtain ⟨hit,lt,single,_⟩ := spent hd
  obtain ⟨z,hz,eq⟩ := first_step hc ht.symm
  have a : G.dist v t ≤ G.dist v z + G.dist z t := hc.dist_triangle
  refine ⟨z,hz,by omega,?_,?_⟩
  · have b : G.dist s t ≤ G.dist s e.fst + G.dist e.fst t := hc.dist_triangle
    rw [SimpleGraph.dist_comm (G := G) (u := s) (v := e.fst)] at b
    have c : G.dist e.fst t ≤ G.dist e.fst z + G.dist z t := hc.dist_triangle
    have d : G.dist e.fst z ≤ G.dist e.fst e.snd + G.dist e.snd z := hc.dist_triangle
    rw [dist_eq_one_iff_adj.mpr e.adj, dist_eq_one_iff_adj.mpr hz] at d
    omega
  · intro w hw hwz
    have b : G.dist w t ≤ G.dist w z + G.dist z t := hc.dist_triangle
    rw [dist_eq_one_iff_adj.mpr hwz] at b
    have c := across hc hw s t
    let d : G.Dart := ⟨(e.fst,w),hw⟩
    have hm : d ∈ front G s t (G.dist e.fst s) :=
      mem_filter.mpr ⟨mem_univ _,rfl,show G.dist e.fst s + 1 + G.dist w t = G.dist s t by omega⟩
    rw [single, mem_singleton] at hm
    exact congrArg (fun k : G.Dart => k.snd) hm

private lemma triangle_arms (hc : G.Connected)
    (tests : ∀ e : G.Dart, (∑ s, ∑ t, credit v e s t) + premium v e ≤
      ∑ s, ∑ t, debit v e s t)
    {a b : Fin n} (neigh : G.neighborFinset v = {a,b}) (link : G.Adj a b)
    (x : Fin n) (hxa : G.Adj x a) (hxv : x ≠ v) (hxb : x ≠ b) :
    ∃ z, G.Adj a z ∧ 1 < G.dist v z ∧ G.dist x z = 2 ∧
      ∀ w, G.Adj x w → G.Adj w z → w = a := by
  let e : G.Dart := ⟨(x,a),hxa⟩
  have ha := (G.mem_neighborFinset _ _).mp (show a ∈ G.neighborFinset v by simp [neigh])
  have hfee : premium v e = 1 := if_pos ⟨hxv.symm,ha.ne,.inr ha.symm⟩
  by_cases h : ∃ s t, debit v e s t ≠ 0 ∧ t ≠ a
  · obtain ⟨s,t,hd,ht⟩ := h
    exact arm hc hd ht
  push Not at h
  have row (s : Fin n) : (∑ t, debit v e s t) ≤ credit v e v s := by
    rw [sum_eq_single_of_mem a (mem_univ a)]
    · exact terminal hc e b neigh link.symm hxb hxv s
    · intro t _ ht
      by_contra ht'
      exact ht (h s t ht')
  have hall := (sum_le_sum (s := univ) fun s _ => row s).trans
    (single_le_sum (f := fun z => ∑ t, credit v e z t) (fun _ _ => Nat.zero_le _) (mem_univ v))
  have test := tests e
  omega

/- Reallocate all external contacts of the three centres at once.
Each centre has two free slots once the triangle is complete. A label
may occur at several centres but its multiplicity cannot increase. -/
private noncomputable def triangle (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (F : Fin n → Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj z w := if z ∈ C then (if w ∈ C then z ≠ w else w ∈ F z)
             else (if w ∈ C then z ∈ F w else G.Adj z w)
  symm := ⟨by
    intro z w h
    by_cases hz : z ∈ C <;> by_cases hw : w ∈ C <;> simp [hz, hw] at h ⊢
    · exact Ne.symm h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by intro z; by_cases h : z ∈ C <;> simp [h]⟩

private lemma triangle_degree (hc : Chemical G) {C : Finset (Fin n)} (size : C.card = 3)
    {F : Fin n → Finset (Fin n)} (slots : ∀ c ∈ C, (F c).card ≤ 2)
    (bound : ∀ z ∉ C, (C.filter fun c => z ∈ F c).card ≤ (C.filter fun c => G.Adj z c).card)
    (H : SimpleGraph (Fin n)) (eq : H = triangle G C F) (z : Fin n) : H.degree z ≤ 4 := by
  rw [← card_neighborFinset_eq_degree]
  by_cases hz : z ∈ C
  · have sub : H.neighborFinset z ⊆ C.erase z ∪ F z := by
      intro w hw
      have h := (H.mem_neighborFinset _ _).mp hw
      rw [eq] at h
      by_cases hw' : w ∈ C
      · exact mem_union.mpr (.inl (mem_erase.mpr ⟨h.ne.symm, hw'⟩))
      · exact mem_union.mpr (.inr (by simpa [triangle, hz, hw'] using h))
    have h := (card_le_card sub).trans (card_union_le _ _)
    rw [card_erase_of_mem hz, size] at h
    have := slots z hz
    omega
  · have sub : H.neighborFinset z ⊆ (G.neighborFinset z \ C) ∪ (C.filter fun c => z ∈ F c) := by
      intro w hw
      have h := (H.mem_neighborFinset _ _).mp hw
      rw [eq] at h
      by_cases hw' : w ∈ C
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hw',by simpa [triangle,hz,hw'] using h⟩))
      · exact mem_union.mpr (.inl (mem_sdiff.mpr
          ⟨(G.mem_neighborFinset _ _).mpr (by simpa [triangle,hz,hw'] using h),hw'⟩))
    have old : (C.filter fun c => G.Adj z c) = G.neighborFinset z ∩ C := by
      ext w
      simp [and_comm]
    have h := bound z hz
    rw [old] at h
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    refine (Nat.add_le_add_left h _).trans ?_
    rw [card_sdiff_add_card_inter, card_neighborFinset_eq_degree]
    exact hc.2 z

private lemma transport {C : Finset (Fin n)} {K L : SimpleGraph (Fin n)}
    (keep : ∀ z ∉ C, ∀ w ∉ C, K.Adj z w → L.Adj z w)
    {s t : Fin n} (p : K.Walk s t) (out : ∀ z ∈ p.support, z ∉ C) :
    ∃ q : L.Walk s t, q.length = p.length ∧ q.support = p.support := by
  induction p with
  | nil => exact ⟨.nil,rfl,rfl⟩
  | @cons a b c he p ih =>
    obtain ⟨q,hq,hsup⟩ := ih fun z hz => out z (by simp [hz])
    have ha := out a (by simp)
    have hb := out b (by simp [p.start_mem_support])
    exact ⟨.cons (keep a ha b hb he) q, by rw [Walk.length_cons, Walk.length_cons, hq], by simp [hsup]⟩

private lemma outside {C : Finset (Fin n)} {m : Fin n → ℕ}
    (low : ∀ c ∈ C, ∀ s, m s ≤ G.dist c s)
    {s t : Fin n} (p : G.Walk s t) (lt : p.length < m s + m t) :
    ∀ z ∈ p.support, z ∉ C := by
  intro z hz hC
  obtain ⟨q,r,eq⟩ := Walk.mem_support_iff_exists_append.mp hz
  rw [eq, Walk.length_append] at lt
  have a := low z hC s
  rw [SimpleGraph.dist_comm (G := G) (u := z) (v := s)] at a
  exact lt.not_ge (Nat.add_le_add (a.trans (dist_le q)) ((low z hC t).trans (dist_le r)))

private def access (G : SimpleGraph (Fin n)) (F : Fin n → Finset (Fin n)) (m : Fin n → ℕ)
    (s c : Fin n) : Prop := s = c ∨ ∃ z ∈ F c, G.dist z s + 1 = m s

private lemma closest (hc : G.Connected) {C : Finset (Fin n)}
    {F : Fin n → Finset (Fin n)} {m : Fin n → ℕ}
    (low : ∀ c ∈ C, ∀ s, m s ≤ G.dist c s)
    (attain : ∀ s, ∃ c ∈ C, G.dist c s = m s)
    (cover : ∀ z ∉ C, ∀ c ∈ C, G.Adj z c → ∃ b ∈ C, z ∈ F b)
    (s : Fin n) : ∃ c ∈ C, access G F m s c := by
  obtain ⟨c,hc',eq⟩ := attain s
  by_cases e : c = s
  · exact ⟨c,hc',.inl e.symm⟩
  obtain ⟨z,hz,he⟩ := first_step hc e
  have out : z ∉ C := fun h => by have := low z h s; omega
  obtain ⟨b,hb,h⟩ := cover z out c hc' hz.symm
  exact ⟨b,hb,.inr ⟨z,h,by omega⟩⟩

private lemma access_walk (hc : G.Connected) {C : Finset (Fin n)}
    {F : Fin n → Finset (Fin n)} {m : Fin n → ℕ}
    (low : ∀ c ∈ C, ∀ s, m s ≤ G.dist c s)
    {s c : Fin n} (hC : c ∈ C) (h : access G F m s c) :
    ∃ p : (triangle G C F).Walk c s, p.length ≤ m s := by
  rcases h with rfl | ⟨z,hz,eq⟩
  · exact ⟨.nil,Nat.zero_le _⟩
  have hno : z ∉ C := fun h => by have := low z h s; omega
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist z s
  have lift (a : Fin n) (ha : a ∉ C) (b : Fin n) (hb : b ∉ C) (e : G.Adj a b) :
      (triangle G C F).Adj a b := by simpa [triangle, ha, hb] using e
  obtain ⟨q,hq,_⟩ := transport lift p (outside low p (by omega))
  have step : (triangle G C F).Adj c z := by simp [triangle, hC, hno, hz]
  exact ⟨.cons step q, by rw [Walk.length_cons]; omega⟩

private lemma via_clique (hc : G.Connected) {C : Finset (Fin n)}
    {F : Fin n → Finset (Fin n)} {m : Fin n → ℕ}
    (low : ∀ c ∈ C, ∀ s, m s ≤ G.dist c s)
    {s t a b : Fin n} (ha : a ∈ C) (hb : b ∈ C)
    (hs : access G F m s a) (ht : access G F m t b) :
    ∃ p : (triangle G C F).Walk s t, p.length ≤ m s + m t + if a = b then 0 else 1 := by
  obtain ⟨p,hp⟩ := access_walk hc low ha hs
  obtain ⟨q,hq⟩ := access_walk hc low hb ht
  by_cases h : a = b
  · subst b
    exact ⟨p.reverse.append q, by rw [Walk.length_append, Walk.length_reverse]; omega⟩
  · have edge' : (triangle G C F).Adj a b := by simp [triangle,ha,hb,h]
    refine ⟨p.reverse.append (.cons edge' q), ?_⟩
    rw [Walk.length_append, Walk.length_reverse, Walk.length_cons, if_neg h]
    omega

private lemma depth (hc : G.Connected) {C : Finset (Fin n)}
    {F : Fin n → Finset (Fin n)} {m : Fin n → ℕ}
    (low : ∀ c ∈ C, ∀ s, m s ≤ G.dist c s)
    (attain : ∀ s, ∃ c ∈ C, G.dist c s = m s)
    (bound : ∀ z ∉ C, (C.filter fun c => z ∈ F c).card ≤ (C.filter fun c => G.Adj z c).card)
    (hk : (triangle G C F).Connected) :
    ∀ c ∈ C, ∀ s, m s ≤ (triangle G C F).dist c s := by
  let K := triangle G C F
  have zero (c : Fin n) (h : c ∈ C) : m c = 0 := by simpa using low c h c
  have step (a b : Fin n) (h : K.Adj a b) : m b ≤ m a + 1 := by
    by_cases hb : b ∈ C
    · rw [zero b hb]; omega
    by_cases ha : a ∈ C
    · have hnew : b ∈ F a := by simpa [K, triangle, ha, hb] using h
      have pos : 0 < (C.filter fun c => b ∈ F c).card :=
        card_pos.mpr ⟨a, mem_filter.mpr ⟨ha,hnew⟩⟩
      obtain ⟨c,hc'⟩ := card_pos.mp (pos.trans_le (bound b hb))
      obtain ⟨hC,he⟩ := mem_filter.mp hc'
      have := low c hC b
      rw [dist_eq_one_iff_adj.mpr he.symm] at this
      omega
    · have old : G.Adj a b := by simpa [K,triangle,ha,hb] using h
      obtain ⟨c,hc',eq⟩ := attain a
      have up : G.dist c b ≤ G.dist c a + G.dist a b := hc.dist_triangle
      rw [dist_eq_one_iff_adj.mpr old] at up
      have := low c hc' b
      omega
  have walk {a b : Fin n} (p : K.Walk a b) : m b ≤ m a + p.length := by
    induction p with
    | nil => exact le_rfl
    | cons h _ ih =>
      have := step _ _ h
      rw [Walk.length_cons]
      omega
  intro c h s
  obtain ⟨p,hp⟩ := hk.exists_walk_length_eq_dist c s
  simpa only [hp,zero c h,zero_add] using walk p

private lemma entry {C : Finset (Fin n)} {F : Fin n → Finset (Fin n)} {m : Fin n → ℕ}
    (pre : ∀ c ∈ C, ∀ s, m s ≤ G.dist c s)
    (low : ∀ c ∈ C, ∀ s, m s ≤ (triangle G C F).dist c s)
    {c s : Fin n} (h : c ∈ C) (p : (triangle G C F).Walk c s) (eq : p.length = m s) :
    access G F m s c := by
  cases p with
  | nil => exact .inl rfl
  | @cons _ z _ he q =>
    rw [Walk.length_cons] at eq
    have out := outside low q (by omega)
    have hz := out _ q.start_mem_support
    have mem : z ∈ F c := by simpa [triangle,h,hz] using he
    have lift (a : Fin n) (ha : a ∉ C) (b : Fin n) (hb : b ∉ C)
        (h' : (triangle G C F).Adj a b) : G.Adj a b := by simpa [triangle,ha,hb] using h'
    obtain ⟨r,hr,_⟩ := transport lift q out
    have d := (dist_le r).trans_eq hr

    have ll := low c h s
    obtain ⟨p,hp⟩ := r.reachable.exists_walk_length_eq_dist
    have lift' (a : Fin n) (ha : a ∉ C) (b : Fin n) (hb : b ∉ C)
        (h' : G.Adj a b) : (triangle G C F).Adj a b := by simpa [triangle,ha,hb] using h'
    obtain ⟨u,hu,_⟩ := transport lift' p (outside pre p (by omega))
    have := dist_le (Walk.cons he u)
    rw [Walk.length_cons] at this
    exact .inr ⟨z,mem,by omega⟩

private noncomputable def gap (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (F : Fin n → Finset (Fin n)) (m : Fin n → ℕ) (s t : Fin n) : ℕ :=
  if (∃ p : G.Walk s t, p.length ≤ m s + m t ∧ ∀ z ∈ p.support, z ∉ C) ∨
      (∃ c ∈ C, access G F m s c ∧ access G F m t c) then 0 else 1

/-- A redistribution test using the old graph only. Every exterior
route survives. Among routes that enter the new triangle, a unit
beyond the two depths is needed exactly for disjoint entrance sets. -/
private lemma triangle_pair (hc : G.Connected) {C : Finset (Fin n)}
    {F : Fin n → Finset (Fin n)} {m : Fin n → ℕ}
    (low : ∀ c ∈ C, ∀ s, m s ≤ G.dist c s)
    (near : ∀ s, ∃ c ∈ C, access G F m s c)
    (hk : (triangle G C F).Connected)
    (lower : ∀ c ∈ C, ∀ s, m s ≤ (triangle G C F).dist c s) (s t : Fin n) :
    (triangle G C F).dist s t + (G.dist s t - (m s + m t)) =
      G.dist s t + gap G C F m s t := by
  let K := triangle G C F
  have lift (a : Fin n) (ha : a ∉ C) (b : Fin n) (hb : b ∉ C) (e : G.Adj a b) :
      K.Adj a b := by simpa [K, triangle, ha, hb] using e
  have back (a : Fin n) (ha : a ∉ C) (b : Fin n) (hb : b ∉ C) (e : K.Adj a b) :
      G.Adj a b := by simpa [K, triangle, ha, hb] using e
  have old : G.dist s t < m s + m t → K.dist s t ≤ G.dist s t ∧ gap G C F m s t = 0 := by
    intro lt
    obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist s t
    have out := outside low p (hp.trans_lt lt)
    obtain ⟨q,hq,_⟩ := transport lift p out
    exact ⟨(dist_le q).trans_eq (hq.trans hp),if_pos (.inl ⟨p,hp.trans_le lt.le,out⟩)⟩
  have new : K.dist s t < m s + m t → G.dist s t ≤ K.dist s t := by
    intro lt
    obtain ⟨p,hp⟩ := hk.exists_walk_length_eq_dist s t
    obtain ⟨q,hq,_⟩ := transport back p (outside lower p (hp.trans_lt lt))
    exact (dist_le q).trans_eq (hq.trans hp)
  change K.dist s t + _ = _
  by_cases lt : G.dist s t < m s + m t
  · obtain ⟨le,zero⟩ := old lt
    have := new (le.trans_lt lt)
    omega
  have floor : m s + m t ≤ K.dist s t := by
    by_contra! h
    exact lt ((new h).trans_lt h)
  unfold gap
  split
  · next h =>
    suffices K.dist s t ≤ m s + m t by omega
    rcases h with ⟨p,hp,out⟩ | ⟨c,hc',hs,ht⟩
    · obtain ⟨q,hq,_⟩ := transport lift p out
      exact (dist_le q).trans (hq.trans_le hp)
    · obtain ⟨p,hp⟩ := via_clique hc low hc' hc' hs ht
      simpa using (dist_le p).trans hp
  · next no =>
    obtain ⟨a,ha,hs⟩ := near s
    obtain ⟨b,hb,ht⟩ := near t
    obtain ⟨q,hq⟩ := via_clique hc low ha hb hs ht
    have top : K.dist s t ≤ m s + m t + 1 := by
      apply (dist_le q).trans
      split at hq <;> omega
    suffices K.dist s t ≠ m s + m t by omega
    intro eq
    apply no
    obtain ⟨p,hp⟩ := hk.exists_walk_length_eq_dist s t
    by_cases out : ∀ z ∈ p.support, z ∉ C
    · obtain ⟨r,hr,hsup⟩ := transport back p out
      have hout : ∀ z ∈ r.support, z ∉ C := by
        rw [hsup]
        exact out
      exact .inl ⟨r,(hr.trans (hp.trans eq)).le,hout⟩
    · push Not at out
      obtain ⟨c,hc',hC⟩ := out
      obtain ⟨r,u,hu⟩ := Walk.mem_support_iff_exists_append.mp hc'
      rw [hu, Walk.length_append] at hp
      have h₁ := (lower c hC s).trans (dist_le r.reverse)
      rw [Walk.length_reverse] at h₁
      have h₂ := (lower c hC t).trans (dist_le u)
      have len : r.length + u.length = m s + m t := hp.trans eq
      exact .inr ⟨c,hC,entry low lower hC r.reverse (by rw [Walk.length_reverse]; omega),
        entry low lower hC u (by omega)⟩

private lemma allocations (hc : Chemical G)
    (hm : ∀ K : SimpleGraph (Fin n), Chemical K → wiener G ≤ wiener K)
    {a b : Fin n} (ha : v ≠ a) (hb : v ≠ b) (hab : a ≠ b) :
    (let C : Finset (Fin n) := {v,a,b}
     let m := fun t => min (G.dist v t) (min (G.dist a t) (G.dist b t))
     ∀ F : Fin n → Finset (Fin n), (∀ c ∈ C, (F c).card ≤ 2) →
       (∀ z ∉ C, #(C.filter fun c => z ∈ F c) ≤ #(C.filter fun c => G.Adj z c)) →
       (∀ z ∉ C, ∀ c ∈ C, G.Adj z c → ∃ k ∈ C, z ∈ F k) →
       let hit := fun t c => t = c ∨ ∃ z ∈ F c, G.dist z t + 1 = m t
       (∑ s, ∑ t, (G.dist s t - (m s + m t))) ≤ ∑ s, ∑ t, if
         (∃ p : G.Walk s t, p.length ≤ m s + m t ∧ ∀ z ∈ p.support, z ∉ C) ∨
         (∃ c ∈ C, hit s c ∧ hit t c) then 0 else 1) := by
  intro C m F slots bound cover hit
  have size : C.card = 3 := by simp [C,ha,hb,hab]
  have low (c : Fin n) (h : c ∈ C) (s : Fin n) : m s ≤ G.dist c s := by
    simp only [C,mem_insert,mem_singleton] at h
    unfold m
    rcases h with rfl | rfl | rfl <;> omega
  have attain (s : Fin n) : ∃ c ∈ C, G.dist c s = m s := by
    unfold m
    by_cases h : G.dist v s ≤ min (G.dist a s) (G.dist b s)
    · exact ⟨v, by simp [C], by omega⟩
    rcases le_total (G.dist a s) (G.dist b s) with h'|h'
    · exact ⟨a,by simp [C],by omega⟩
    · exact ⟨b,by simp [C],by omega⟩
  let K := triangle G C F
  have near := closest hc.1 low attain cover
  have hk : K.Connected := by
    have := hc.1.nonempty
    refine ⟨fun s t => ?_⟩
    obtain ⟨c,hc',hs⟩ := near s
    obtain ⟨d,hd,ht⟩ := near t
    obtain ⟨p,_⟩ := via_clique hc.1 low hc' hd hs ht
    exact p.reachable
  have lower := depth hc.1 low attain bound hk
  have pair := triangle_pair hc.1 low near hk lower
  have total := sum_congr (s₁ := univ) rfl fun s _ =>
    sum_congr (s₁ := univ) rfl fun t _ => pair s t
  simp only [sum_add_distrib, ← twice_wiener] at total
  have le := hm _ ⟨hk,triangle_degree hc size slots bound K rfl⟩
  change wiener G ≤ wiener (triangle G C F) at le
  have out : (∑ s, ∑ t, (G.dist s t - (m s + m t))) ≤ ∑ s, ∑ t, gap G C F m s t := by omega
  refine out.trans_eq (sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_)
  have same (q : Prop) (d d' : Decidable q) :
      @ite ℕ q d 0 1 = @ite ℕ q d' 0 1 := by rw [Subsingleton.elim d d']
  unfold gap
  exact same _ _ _

private lemma obstruction (hc : G.Connected) (hv : G.degree v = 2)
    (full : ∀ a, a ≠ v → G.degree a = 4)
    {a b : Fin n} (neigh : G.neighborFinset v = {a,b})
    (tests : ∀ e : G.Dart, (∑ s, ∑ t, credit v e s t) + premium v e ≤
      ∑ s, ∑ t, debit v e s t) :
    (let T := fun s t i => univ.filter fun e : G.Dart =>
       G.dist e.fst s = i ∧ i + 1 + G.dist e.snd t = G.dist s t
     let I := fun s t => Ico (G.dist s t - G.dist v t) (min (G.dist s t) (G.dist v s))
     let g := fun e : G.Dart =>
       ∑ s, ∑ t, (G.dist s t - (G.dist v s + 1 + min (G.dist e.fst t) (G.dist e.snd t)))
     let p := fun e : G.Dart =>
       if v ≠ e.fst ∧ v ≠ e.snd ∧ (G.Adj e.fst v ∨ G.Adj e.snd v) then 1 else 0
     (∀ w : G.Dart → ℕ, (∑ e, w e * (g e + p e)) ≤ ∑ s, ∑ t, ∑ i ∈ I s t,
       if (T s t i).card = 1 then ∑ e ∈ T s t i, w e else 0) ∧
     (∑ e, g e) + (if G.Adj a b then 10 else 12) +
       (∑ s, ∑ t, ∑ i ∈ I s t, if (T s t i).card = 1 then 0 else 1) +
       2 * (∑ s, ∑ t, (G.dist s t - G.dist v s)) ≤ 2 * wiener G) := by
  intro T I g p
  refine ⟨weighted tests, ?_⟩
  have eq := count_all hc v
  have bound := count_premium hv full neigh
  have reorder : (∑ d : G.Dart, ∑ s, ∑ t, debit v d s t) =
      ∑ s, ∑ t, ∑ d : G.Dart, debit v d s t := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have aux := sum_le_sum (s := univ) fun d _ => tests d
  rw [sum_add_distrib,reorder] at aux
  change (∑ e : G.Dart, ∑ s, ∑ t, credit v e s t) + (if G.Adj a b then 10 else 12) +
       (∑ s, ∑ t, ∑ i ∈ band G v s t, if (front G s t i).card = 1 then 0 else 1) +
       2 * (∑ s, ∑ t, (G.dist s t - G.dist v s)) ≤ 2 * wiener G
  omega

/-- Adjacent neighbours. The two other arms of either neighbour
must form a unique shortest path of length two. -/
def H1 : Prop := ∀ n : ℕ, 5 ≤ n → ∀ G : SimpleGraph (Fin n), Chemical G →
    ∀ v a b, G.degree v = 2 → (∀ u, u ≠ v → G.degree u = 4) →
    a ≠ b → G.neighborFinset v = {a,b} → G.Adj a b →
    (∀ u ∈ G.neighborFinset v, ∀ x, G.Adj x u → 1 < G.dist v x →
      ∃ z, G.Adj u z ∧ 1 < G.dist v z ∧ G.dist x z = 2 ∧
        ∀ w, G.Adj x w → G.Adj w z → w = u) →
    (let T := fun s t i => univ.filter fun e : G.Dart =>
       G.dist e.fst s = i ∧ i + 1 + G.dist e.snd t = G.dist s t
     let I := fun s t => Ico (G.dist s t - G.dist v t) (min (G.dist s t) (G.dist v s))
     let g := fun e : G.Dart =>
       ∑ s, ∑ t, (G.dist s t - (G.dist v s + 1 + min (G.dist e.fst t) (G.dist e.snd t)))
     let p := fun e : G.Dart =>
       if v ≠ e.fst ∧ v ≠ e.snd ∧ (G.Adj e.fst v ∨ G.Adj e.snd v) then 1 else 0
     (∀ w : G.Dart → ℕ, (∑ e, w e * (g e + p e)) ≤ ∑ s, ∑ t, ∑ i ∈ I s t,
       if (T s t i).card = 1 then ∑ e ∈ T s t i, w e else 0) ∧
     (∑ e, g e) + (if G.Adj a b then 10 else 12) +
       (∑ s, ∑ t, ∑ i ∈ I s t, if (T s t i).card = 1 then 0 else 1) +
       2 * (∑ s, ∑ t, (G.dist s t - G.dist v s)) ≤ 2 * wiener G) →
    (let C : Finset (Fin n) := {v,a,b}
     let m := fun t => min (G.dist v t) (min (G.dist a t) (G.dist b t))
     ∀ F : Fin n → Finset (Fin n), (∀ c ∈ C, (F c).card ≤ 2) →
       (∀ z ∉ C, #(C.filter fun c => z ∈ F c) ≤ #(C.filter fun c => G.Adj z c)) →
       (∀ z ∉ C, ∀ c ∈ C, G.Adj z c → ∃ k ∈ C, z ∈ F k) →
       let hit := fun t c => t = c ∨ ∃ z ∈ F c, G.dist z t + 1 = m t
       (∑ s, ∑ t, (G.dist s t - (m s + m t))) ≤ ∑ s, ∑ t, if
         (∃ p : G.Walk s t, p.length ≤ m s + m t ∧ ∀ z ∈ p.support, z ∉ C) ∨
         (∃ c ∈ C, hit s c ∧ hit t c) then 0 else 1) →
    ∃ K : SimpleGraph (Fin n), Chemical K ∧ wiener K < wiener G

/-- Nonadjacent neighbours. Test the full set of six exterior contacts
against all allocations to the completed triangle. -/
def H2 : Prop := ∀ n : ℕ, 5 ≤ n → ∀ G : SimpleGraph (Fin n), Chemical G →
    ∀ v a b, G.degree v = 2 → (∀ u, u ≠ v → G.degree u = 4) →
    a ≠ b → G.neighborFinset v = {a,b} → ¬ G.Adj a b →
    (let T := fun s t i => univ.filter fun e : G.Dart =>
       G.dist e.fst s = i ∧ i + 1 + G.dist e.snd t = G.dist s t
     let I := fun s t => Ico (G.dist s t - G.dist v t) (min (G.dist s t) (G.dist v s))
     let g := fun e : G.Dart =>
       ∑ s, ∑ t, (G.dist s t - (G.dist v s + 1 + min (G.dist e.fst t) (G.dist e.snd t)))
     let p := fun e : G.Dart =>
       if v ≠ e.fst ∧ v ≠ e.snd ∧ (G.Adj e.fst v ∨ G.Adj e.snd v) then 1 else 0
     (∀ w : G.Dart → ℕ, (∑ e, w e * (g e + p e)) ≤ ∑ s, ∑ t, ∑ i ∈ I s t,
       if (T s t i).card = 1 then ∑ e ∈ T s t i, w e else 0) ∧
     (∑ e, g e) + (if G.Adj a b then 10 else 12) +
       (∑ s, ∑ t, ∑ i ∈ I s t, if (T s t i).card = 1 then 0 else 1) +
       2 * (∑ s, ∑ t, (G.dist s t - G.dist v s)) ≤ 2 * wiener G) →
    (let C : Finset (Fin n) := {v,a,b}
     let m := fun t => min (G.dist v t) (min (G.dist a t) (G.dist b t))
     ∀ F : Fin n → Finset (Fin n), (∀ c ∈ C, (F c).card ≤ 2) →
       (∀ z ∉ C, #(C.filter fun c => z ∈ F c) ≤ #(C.filter fun c => G.Adj z c)) →
       (∀ z ∉ C, ∀ c ∈ C, G.Adj z c → ∃ k ∈ C, z ∈ F k) →
       let hit := fun t c => t = c ∨ ∃ z ∈ F c, G.dist z t + 1 = m t
       (∑ s, ∑ t, (G.dist s t - (m s + m t))) ≤ ∑ s, ∑ t, if
         (∃ p : G.Walk s t, p.length ≤ m s + m t ∧ ∀ z ∈ p.support, z ∉ C) ∨
         (∃ c ∈ C, hit s c ∧ hit t c) then 0 else 1) →
    ∃ K : SimpleGraph (Fin n), Chemical K ∧ wiener K < wiener G

theorem main : H1 → H2 → OMA.R_chemical_graph_minimum_wiener_index_four_regular_R3.H2 := by
  intro h₁ h₂ n hn G hc v hv full stable
  by_contra! hm
  have strict (x y : Fin n) (hxy : G.Adj x y) (hyv : G.Adj y v) (hxv : x ≠ v) :
      wiener G < wiener (G \ edge x y ⊔ edge x v) := by
    let K := G \ edge x y ⊔ edge x v
    have ee : K.Adj v x := .inr ((edge_adj ..).mpr ⟨.inr ⟨rfl,rfl⟩,hxv.symm⟩)
    have ey : K.Adj v y := .inl ⟨hyv.symm, by simp [edge_adj,hxv.symm,hyv.ne.symm]⟩
    have hr (a b : Fin n) (e : G.Adj a b) : K.Adj a b ∨ (K.Adj v a ∧ K.Adj v b) := by
      by_cases h : (edge x y).Adj a b
      · rcases ((edge_adj ..).mp h).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact .inr ⟨ee,ey⟩
        · exact .inr ⟨ey,ee⟩
      · exact .inl (.inl ⟨e,h⟩)
    have hh := reroute_connected hc.1 hr
    have eq := OMA.R_chemical_graph_minimum_wiener_index_four_regular_R3.shift_budget hc.1 hh hxy hyv hxv rfl
    have lt := (stable x y hxy hyv hxv).1
    dsimp only at eq lt
    change wiener G < wiener K
    omega
  have tests := split_minimum hc hv hm strict
  obtain ⟨a,b,hab,neigh⟩ := card_eq_two.mp ((card_neighborFinset_eq_degree G v).trans hv)
  have ha := (G.mem_neighborFinset _ _).mp (show a ∈ G.neighborFinset v by simp [neigh])
  have hb := (G.mem_neighborFinset _ _).mp (show b ∈ G.neighborFinset v by simp [neigh])
  have obs := obstruction hc.1 hv full neigh tests
  have alloc := allocations hc hm ha.ne hb.ne hab
  suffices ∃ K : SimpleGraph (Fin n), Chemical K ∧ wiener K < wiener G by
    obtain ⟨K,hK,better⟩ := this
    exact better.not_ge (hm K hK)
  by_cases link : G.Adj a b
  · refine h₁ n hn G hc v a b hv full hab neigh link ?_ obs alloc
    intro u hu x hx hdist
    have hxv : x ≠ v := by rintro rfl; simp at hdist
    have hxA : x ≠ a := fun h => by rw [h, dist_eq_one_iff_adj.mpr ha] at hdist; omega
    have hxB : x ≠ b := fun h => by rw [h, dist_eq_one_iff_adj.mpr hb] at hdist; omega
    rw [neigh,mem_insert,mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact triangle_arms hc.1 tests neigh link x hx hxv hxB
    · exact triangle_arms hc.1 tests (by rw [neigh, pair_comm]) link.symm x hx hxv hxA
  · exact h₂ n hn G hc v a b hv full hab neigh link obs alloc

end OMA.R_chemical_graph_minimum_wiener_index_four_regular_R3_H2_R1
