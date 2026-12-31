import OMAStatements.S_erdos_simonovits_girth_conjecture

-- Reduction erdos-simonovits-girth-conjecture.R1 of Erdős–Simonovits girth conjecture
-- Credit: @para1lel
-- Proves unconditionally all three known cases k = 2, k = 3, and k = 5 (Wenger graphs W_2(p), W_3(p)
-- and the 4-equation biaffine split Cayley generalized hexagon Γ(p) of girth >= 12 for all primes p >= 2),
-- together with Bertrand-postulate padding to all n >= N_k, reducing cleanly to H1 (k = 4) and H2 (6 <= k).

namespace OMA.R_erdos_simonovits_girth_conjecture_R1

/-! ## Section 1: Generic Bipartite Graph, Cycle Extraction, Embedding, and Bertrand Padding -/

/-- Adjacency of the bipartite graph on `α ⊕ β` induced by a relation `R : α → β → Prop`. -/
private def bipAdj {α β : Type*} (R : α → β → Prop) : (α ⊕ β) → (α ⊕ β) → Prop
  | Sum.inl a, Sum.inr b => R a b
  | Sum.inr b, Sum.inl a => R a b
  | _, _ => False

/-- Bipartite `SimpleGraph` on `α ⊕ β` induced by `R : α → β → Prop`. -/
private def bipGraph {α β : Type*} (R : α → β → Prop) : SimpleGraph (α ⊕ β) where
  Adj := bipAdj R
  symm := ⟨by rintro (a | b) (a' | b') h <;> exact h⟩
  loopless := ⟨by rintro (a | b) h <;> exact h⟩

/-- Side indicator of a vertex in `α ⊕ β`. -/
private def isLeft {α β : Type*} : α ⊕ β → Bool
  | Sum.inl _ => true
  | Sum.inr _ => false

private lemma bipAdj_isLeft {α β : Type*} {R : α → β → Prop} {u v : α ⊕ β}
    (h : (bipGraph R).Adj u v) : isLeft u ≠ isLeft v := by
  cases u <;> cases v <;> simp [bipGraph, bipAdj, isLeft] at h ⊢

private lemma bipWalk_even_iff {α β : Type*} {R : α → β → Prop} {u v : α ⊕ β}
    (w : (bipGraph R).Walk u v) : Even w.length ↔ isLeft u = isLeft v := by
  induction w with
  | nil => simp
  | cons h p ih =>
    rename_i x y z
    have hne : isLeft x ≠ isLeft y := bipAdj_isLeft h
    simp only [SimpleGraph.Walk.length_cons, Nat.even_add_one]
    rw [ih]
    cases hx : isLeft x <;> cases hy : isLeft y <;> cases hz : isLeft z <;> simp_all

private lemma bipCycle_even {α β : Type*} {R : α → β → Prop} {v : α ⊕ β}
    (p : (bipGraph R).Walk v v) : Even p.length :=
  (bipWalk_even_iff p).2 rfl

private lemma getVert_inj_of_isCycle {V : Type*} {G : SimpleGraph V} {v : V}
    {p : G.Walk v v} (hp : p.IsCycle) {i j : ℕ} (hi : i < p.length) (hj : j < p.length)
    (heq : p.getVert i = p.getVert j) : i = j := by
  have hnodup : p.support.tail.Nodup := hp.support_nodup
  have hlen : p.support.tail.length = p.length := by
    simp [SimpleGraph.Walk.length_support]
  have hget : ∀ k, (hk : k < p.length) → p.support.tail[k]'(by omega) = p.getVert (k + 1) := by
    intro k hk
    rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)]
  by_cases hi0 : i = 0
  · subst hi0
    by_cases hj0 : j = 0
    · exact hj0.symm
    · exfalso
      have h1 : p.getVert 0 = p.getVert p.length := by simp
      have hj1 : j - 1 < p.length := by omega
      have hlast : p.length - 1 < p.length := by have := hp.three_le_length; omega
      have heq' : p.support.tail[j - 1]'(by omega) = p.support.tail[p.length - 1]'(by omega) := by
        rw [hget (j - 1) hj1, hget (p.length - 1) hlast]
        have hj_eq : j - 1 + 1 = j := by omega
        have hl_eq : p.length - 1 + 1 = p.length := by have := hp.three_le_length; omega
        rw [hj_eq, hl_eq, ← h1, heq]
      have := (List.Nodup.getElem_inj_iff hnodup).1 heq'
      omega
  · by_cases hj0 : j = 0
    · subst hj0
      exfalso
      have h1 : p.getVert 0 = p.getVert p.length := by simp
      have hi1 : i - 1 < p.length := by omega
      have hlast : p.length - 1 < p.length := by have := hp.three_le_length; omega
      have heq' : p.support.tail[i - 1]'(by omega) = p.support.tail[p.length - 1]'(by omega) := by
        rw [hget (i - 1) hi1, hget (p.length - 1) hlast]
        have hi_eq : i - 1 + 1 = i := by omega
        have hl_eq : p.length - 1 + 1 = p.length := by have := hp.three_le_length; omega
        rw [hi_eq, hl_eq, ← h1, ← heq]
      have := (List.Nodup.getElem_inj_iff hnodup).1 heq'
      omega
    · have hi1 : i - 1 < p.length := by omega
      have hj1 : j - 1 < p.length := by omega
      have heq' : p.support.tail[i - 1]'(by omega) = p.support.tail[j - 1]'(by omega) := by
        rw [hget (i - 1) hi1, hget (j - 1) hj1]
        have hi_eq : i - 1 + 1 = i := by omega
        have hj_eq : j - 1 + 1 = j := by omega
        rw [hi_eq, hj_eq, heq]
      have := (List.Nodup.getElem_inj_iff hnodup).1 heq'
      omega

private lemma bipWalk_getVert_side {α β : Type*} {R : α → β → Prop} {u v : α ⊕ β}
    (p : (bipGraph R).Walk u v) (k : ℕ) (hk : k ≤ p.length) :
    Even k ↔ isLeft (p.getVert k) = isLeft u := by
  induction p generalizing k with
  | nil =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simp
  | cons hadj q ih =>
    rename_i x y z
    cases k with
    | zero => simp
    | succ k' =>
      simp only [SimpleGraph.Walk.length_cons] at hk
      simp only [SimpleGraph.Walk.getVert_cons_succ, Nat.even_add_one]
      have hih := ih k' (by omega)
      rw [hih]
      have hne : isLeft x ≠ isLeft y := bipAdj_isLeft hadj
      cases hx : isLeft x <;> cases hy : isLeft y <;> cases hgk : isLeft (q.getVert k') <;> simp_all

/-- Extract an explicit alternating sequence `P : Fin m → α`, `L : Fin m → β` from any cycle
    of length `2 * m` in `bipGraph R`. -/
private lemma extract_bip_cycle {α β : Type*} {R : α → β → Prop} {v : α ⊕ β}
    {p : (bipGraph R).Walk v v} (hp : p.IsCycle) {m : ℕ} (hm : 2 ≤ m) (hlen : p.length = 2 * m) :
    ∃ (P : Fin m → α) (L : Fin m → β),
      Function.Injective P ∧ Function.Injective L ∧
      (∀ i : Fin m, R (P i) (L i)) ∧
      (∀ i : Fin m, R (P ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) (L i)) := by
  cases v with
  | inl a0 =>
    have hstep : ∀ k < 2 * m, (bipGraph R).Adj (p.getVert k) (p.getVert (k + 1)) :=
      fun k hk => p.adj_getVert_succ (by omega)
    have hev : ∀ i : Fin m, ∃ a : α, p.getVert (2 * i.val) = Sum.inl a := by
      intro i
      have hside := (bipWalk_getVert_side p (2 * i.val) (by omega)).1 ⟨i.val, by ring⟩
      cases h : p.getVert (2 * i.val) with
      | inl a => exact ⟨a, rfl⟩
      | inr b => simp [h, isLeft] at hside
    have hodd : ∀ i : Fin m, ∃ b : β, p.getVert (2 * i.val + 1) = Sum.inr b := by
      intro i
      have hside : ¬ (isLeft (p.getVert (2 * i.val + 1)) = isLeft (Sum.inl a0 : α ⊕ β)) := by
        rw [← bipWalk_getVert_side p (2 * i.val + 1) (by omega)]
        exact Nat.not_even_iff_odd.2 ⟨i.val, rfl⟩
      cases h : p.getVert (2 * i.val + 1) with
      | inl a => simp [h, isLeft] at hside
      | inr b => exact ⟨b, rfl⟩
    choose P hP using hev
    choose L hL using hodd
    refine ⟨P, L, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      have heq : p.getVert (2 * i.val) = p.getVert (2 * j.val) := by rw [hP i, hP j, hij]
      have := getVert_inj_of_isCycle hp (by omega) (by omega) heq
      ext; omega
    · intro i j hij
      have heq : p.getVert (2 * i.val + 1) = p.getVert (2 * j.val + 1) := by rw [hL i, hL j, hij]
      have := getVert_inj_of_isCycle hp (by omega) (by omega) heq
      ext; omega
    · intro i
      have hadj := hstep (2 * i.val) (by omega)
      rw [hP i, hL i] at hadj
      exact hadj
    · intro i
      have hadj := hstep (2 * i.val + 1) (by omega)
      rw [hL i] at hadj
      by_cases hi : i.val + 1 < m
      · have hmod : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt hi
        have hidx : 2 * i.val + 1 + 1 = 2 * ((i.val + 1) % m) := by omega
        rw [hidx, hP ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩] at hadj
        exact hadj
      · have him : i.val + 1 = m := by omega
        have hmod : (i.val + 1) % m = 0 := by rw [him, Nat.mod_self]
        have hlast : 2 * i.val + 1 + 1 = p.length := by omega
        rw [hlast, SimpleGraph.Walk.getVert_length] at hadj
        have h0 := hP ⟨0, by omega⟩
        simp only [mul_zero, SimpleGraph.Walk.getVert_zero] at h0
        have ha0 : P ⟨0, by omega⟩ = a0 := Sum.inl.inj h0.symm
        have hfin : (⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, by omega⟩ := by
          ext; exact hmod
        rw [hfin, ha0]
        exact hadj
  | inr b0 =>
    have hstep : ∀ k < 2 * m, (bipGraph R).Adj (p.getVert k) (p.getVert (k + 1)) :=
      fun k hk => p.adj_getVert_succ (by omega)
    have hodd : ∀ i : Fin m, ∃ a : α, p.getVert (2 * i.val + 1) = Sum.inl a := by
      intro i
      have hside : ¬ (isLeft (p.getVert (2 * i.val + 1)) = isLeft (Sum.inr b0 : α ⊕ β)) := by
        rw [← bipWalk_getVert_side p (2 * i.val + 1) (by omega)]
        exact Nat.not_even_iff_odd.2 ⟨i.val, rfl⟩
      cases h : p.getVert (2 * i.val + 1) with
      | inl a => exact ⟨a, rfl⟩
      | inr b => simp [h, isLeft] at hside
    have hev : ∀ i : Fin m, ∃ b : β, p.getVert (2 * ((i.val + 1) % m)) = Sum.inr b := by
      intro i
      have hside := (bipWalk_getVert_side p (2 * ((i.val + 1) % m))
        (by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m); omega)).1
        ⟨(i.val + 1) % m, by ring⟩
      cases h : p.getVert (2 * ((i.val + 1) % m)) with
      | inl a => simp [h, isLeft] at hside
      | inr b => exact ⟨b, rfl⟩
    choose P hP using hodd
    choose L hL using hev
    refine ⟨P, L, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      have heq : p.getVert (2 * i.val + 1) = p.getVert (2 * j.val + 1) := by rw [hP i, hP j, hij]
      have := getVert_inj_of_isCycle hp (by omega) (by omega) heq
      ext; omega
    · intro i j hij
      have heq : p.getVert (2 * ((i.val + 1) % m)) = p.getVert (2 * ((j.val + 1) % m)) := by
        rw [hL i, hL j, hij]
      have h1 : 2 * ((i.val + 1) % m) < p.length := by
        have := Nat.mod_lt (i.val + 1) (by omega : 0 < m); omega
      have h2 : 2 * ((j.val + 1) % m) < p.length := by
        have := Nat.mod_lt (j.val + 1) (by omega : 0 < m); omega
      have hmeq := getVert_inj_of_isCycle hp h1 h2 heq
      have hmod_eq : (i.val + 1) % m = (j.val + 1) % m := by omega
      ext
      by_cases hi : i.val + 1 < m <;> by_cases hj : j.val + 1 < m
      · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod_eq; omega
      · rw [Nat.mod_eq_of_lt hi, show j.val + 1 = m by omega, Nat.mod_self] at hmod_eq; omega
      · rw [show i.val + 1 = m by omega, Nat.mod_self, Nat.mod_eq_of_lt hj] at hmod_eq; omega
      · omega
    · intro i
      have hadj := hstep (2 * i.val + 1) (by omega)
      rw [hP i] at hadj
      by_cases hi : i.val + 1 < m
      · have hmod : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt hi
        have hidx : 2 * i.val + 1 + 1 = 2 * ((i.val + 1) % m) := by omega
        rw [hidx, hL i] at hadj
        exact hadj
      · have him : i.val + 1 = m := by omega
        have hmod : (i.val + 1) % m = 0 := by rw [him, Nat.mod_self]
        have hlast : 2 * i.val + 1 + 1 = p.length := by omega
        rw [hlast, SimpleGraph.Walk.getVert_length] at hadj
        have hLi := hL i
        rw [hmod, mul_zero, SimpleGraph.Walk.getVert_zero] at hLi
        have hb0 : L i = b0 := Sum.inr.inj hLi.symm
        rw [hb0]
        exact hadj
    · intro i
      have hadj := hstep (2 * ((i.val + 1) % m))
        (by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m); omega)
      rw [hL i, hP ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩] at hadj
      exact hadj

/-- Lower bound on `edgeSet.ncard` of `bipGraph R` from an injective family of right-neighbors. -/
private lemma bipGraph_edgeSet_ncard_ge {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {R : α → β → Prop} (fwd : α → γ → β)
    (hR : ∀ a x, R a (fwd a x))
    (hinj : ∀ a, Function.Injective (fwd a)) :
    Fintype.card α * Fintype.card γ ≤ (bipGraph R).edgeSet.ncard := by
  let f : α × γ → Sym2 (α ⊕ β) := fun p => s(Sum.inl p.1, Sum.inr (fwd p.1 p.2))
  have hf_inj : Function.Injective f := by
    rintro ⟨a1, x1⟩ ⟨a2, x2⟩ h
    simp only [f, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false] at h
    rcases h with ⟨rfl, hb⟩
    exact Prod.ext rfl (hinj a1 hb)
  have hf_sub : Set.range f ⊆ (bipGraph R).edgeSet := by
    rintro _ ⟨⟨a, x⟩, rfl⟩
    exact hR a x
  have hcard_range : (Set.range f).ncard = Fintype.card (α × γ) := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hf_inj, Set.ncard_univ, Nat.card_eq_fintype_card]
  have hle : (Set.range f).ncard ≤ (bipGraph R).edgeSet.ncard :=
    Set.ncard_le_ncard hf_sub (Set.toFinite _)
  rw [hcard_range, Fintype.card_prod] at hle
  exact hle

/-- Embed a graph `G` on `V` into `Fin n` via an embedding `emb : V ↪ Fin n`, padding with isolated vertices. -/
private def embedGraph {V : Type*} {n : ℕ} (G : SimpleGraph V) (emb : V ↪ Fin n) :
    SimpleGraph (Fin n) where
  Adj u v := ∃ a b : V, emb a = u ∧ emb b = v ∧ G.Adj a b
  symm := ⟨by rintro u v ⟨a, b, rfl, rfl, hab⟩; exact ⟨b, a, rfl, rfl, (G.adj_comm a b).1 hab⟩⟩
  loopless := ⟨by
    rintro u ⟨a, b, ha, hb, hab⟩
    have : a = b := emb.injective (ha.trans hb.symm)
    subst this
    exact G.loopless.irrefl a hab⟩

private lemma embedGraph_edgeSet_ncard_ge {V : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) (emb : V ↪ Fin n) :
    G.edgeSet.ncard ≤ (embedGraph G emb).edgeSet.ncard := by
  have hsub : Sym2.map emb '' G.edgeSet ⊆ (embedGraph G emb).edgeSet := by
    rintro e ⟨e', he', rfl⟩
    induction e' using Sym2.ind with
    | _ a b => exact ⟨a, b, rfl, rfl, he'⟩
  have hinj : Function.Injective (Sym2.map emb) := Sym2.map.injective emb.injective
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  rwa [Set.ncard_image_of_injective _ hinj] at h1

private lemma embedGraph_walk_lift {V : Type*} {n : ℕ} {G : SimpleGraph V} {emb : V ↪ Fin n}
    {a b : V} (w : (embedGraph G emb).Walk (emb a) (emb b)) :
    ∃ w' : G.Walk a b, w'.length = w.length ∧ w'.support.map emb = w.support ∧
      w'.edges.map (Sym2.map emb) = w.edges := by
  generalize hu : emb a = u at w
  generalize hv : emb b = v at w
  induction w generalizing a b with
  | nil =>
    have hab : a = b := emb.injective (hu.trans hv.symm)
    subst hab
    exact ⟨SimpleGraph.Walk.nil, rfl, by simp [hu], by simp⟩
  | cons hadj rest ih =>
    rename_i x y z
    have hadj' := hadj
    rcases hadj' with ⟨a1, b1, ha1, hb1, hab1⟩
    have ha_eq : a = a1 := emb.injective (hu.trans ha1.symm)
    subst ha_eq
    obtain ⟨w', hlen, hsupp, hedges⟩ := ih hb1 hv
    refine ⟨SimpleGraph.Walk.cons hab1 w', ?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons, hlen]
    · rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, List.map_cons, hu, hsupp]
    · rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_cons, List.map_cons, Sym2.map_mk,
        hu, hb1, hedges]

private lemma embedGraph_girth {V : Type*} {n : ℕ} {G : SimpleGraph V} {emb : V ↪ Fin n}
    {g : ℕ} (hg : ∀ (a : V) (p : G.Walk a a), p.IsCycle → g < p.length) :
    ∀ (v : Fin n) (p : (embedGraph G emb).Walk v v), p.IsCycle → g < p.length := by
  intro v p hp
  cases p with
  | nil => exact absurd rfl hp.ne_nil
  | cons hadj rest =>
    rename_i u
    have hadj' := hadj
    rcases hadj' with ⟨a, b, ha, hb, hab⟩
    subst ha
    subst hb
    obtain ⟨q', hqlen, hqsupp, hqedges⟩ := embedGraph_walk_lift (a := b) (b := a) rest
    let p' : G.Walk a a := SimpleGraph.Walk.cons hab q'
    have hp'_len : p'.length = (SimpleGraph.Walk.cons hadj rest).length := by
      simp only [p', SimpleGraph.Walk.length_cons, hqlen]
    have hp'_supp : p'.support.map emb = (SimpleGraph.Walk.cons hadj rest).support := by
      simp only [p', SimpleGraph.Walk.support_cons, List.map_cons, hqsupp]
    have hp'_edges : p'.edges.map (Sym2.map emb) =
        (SimpleGraph.Walk.cons hadj rest).edges := by
      simp only [p', SimpleGraph.Walk.edges_cons, List.map_cons, Sym2.map_mk, hqedges]
    have hp'_cyc : p'.IsCycle := by
      rw [SimpleGraph.Walk.isCycle_def]
      refine ⟨⟨List.Nodup.of_map (Sym2.map emb) (hp'_edges.symm ▸ hp.edges_nodup)⟩, ?_, ?_⟩
      · simp [p']
      · apply List.Nodup.of_map emb
        rw [List.map_tail, hp'_supp]
        exact hp.support_nodup
    have hlt := hg a p' hp'_cyc
    omega

/-! ## Section 2: Bertrand Prime Padding Theorem -/

/-- If for every prime `p ≥ 2` there exists a simple graph on `2 * p ^ k` vertices with at least
    `p ^ (k + 1)` edges and no cycle of length `≤ 2 * k`, then the Erdős–Simonovits girth bound
    holds for `k` and all `n ≥ 2 * 4 ^ k`. -/
private lemma girth_conjecture_of_prime_family {k : ℕ} (hk : 2 ≤ k)
    (hprime : ∀ p : ℕ, Nat.Prime p →
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
        Fintype.card V = 2 * p ^ k ∧
        p ^ (k + 1) ≤ G.edgeSet.ncard ∧
        ∀ (v : V) (w : G.Walk v v), w.IsCycle → 2 * k < w.length) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∃ G : SimpleGraph (Fin n),
        c * (n : ℝ) ^ (1 + 1 / (k : ℝ)) ≤ (G.edgeSet.ncard : ℝ) ∧
          ∀ (v : Fin n) (w : G.Walk v v), w.IsCycle → 2 * k < w.length := by
  let B : ℕ := 2 * 4 ^ k
  have hB_pos : 0 < B := by positivity
  let c : ℝ := ((B : ℝ) ^ (1 + 1 / (k : ℝ)))⁻¹
  have hc_pos : 0 < c := by
    apply inv_pos.2
    exact Real.rpow_pos_of_pos (Nat.cast_pos.2 hB_pos) _
  refine ⟨c, hc_pos, B, hB_pos, fun n hn => ?_⟩
  have hex_big : ∃ t : ℕ, n < 2 * (2 * t) ^ k := by
    refine ⟨n + 1, ?_⟩
    have h1 : n + 1 ≤ (2 * (n + 1)) ^ k :=
      le_trans (by omega : n + 1 ≤ 2 * (n + 1))
        (Nat.le_self_pow (by omega : k ≠ 0) (2 * (n + 1)))
    omega
  classical
  let t := Nat.find hex_big
  have ht_lt : n < 2 * (2 * t) ^ k := Nat.find_spec hex_big
  have ht_gt2 : 2 < t := by
    by_contra hle
    have hpow : 2 * (2 * t) ^ k ≤ B := by
      change 2 * (2 * t) ^ k ≤ 2 * 4 ^ k
      apply Nat.mul_le_mul_left
      exact Nat.pow_le_pow_left (by omega) k
    omega
  let m := t - 1
  have hm_le : 2 * (2 * m) ^ k ≤ n := by
    have hnot := Nat.find_min hex_big (by omega : m < t)
    omega
  have hm_gt : n < 2 * (2 * (m + 1)) ^ k := by
    have : m + 1 = t := by omega
    rwa [this]
  obtain ⟨p, hp_prime, hm_lt_p, hp_le_2m⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  obtain ⟨V, hFinV, G0, hcardV, hedges, hgirth⟩ := hprime p hp_prime
  have hv_le_n : Fintype.card V ≤ n := by
    rw [hcardV]
    exact le_trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hp_le_2m k)) hm_le
  let emb : V ↪ Fin n :=
    (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb hv_le_n)
  refine ⟨embedGraph G0 emb, ?_, embedGraph_girth hgirth⟩
  have hn_le_Bpk : (n : ℝ) ≤ (B : ℝ) * (p : ℝ) ^ k := by
    have hnat : n ≤ B * p ^ k := by
      have h2 : 2 * (m + 1) ≤ 2 * p := by omega
      have h3 : (2 * (m + 1)) ^ k ≤ (2 * p) ^ k := Nat.pow_le_pow_left h2 k
      have h4 : (2 * p) ^ k = 2 ^ k * p ^ k := mul_pow 2 p k
      have h5 : 2 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by decide) k
      have h6 : 2 * (2 * (m + 1)) ^ k ≤ (2 * 4 ^ k) * p ^ k := by
        calc 2 * (2 * (m + 1)) ^ k ≤ 2 * (2 * p) ^ k := Nat.mul_le_mul_left 2 h3
          _ = (2 * 2 ^ k) * p ^ k := by rw [h4]; ring
          _ ≤ (2 * 4 ^ k) * p ^ k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h5)
      exact le_trans (le_of_lt hm_gt) h6
    exact_mod_cast hnat
  have hexp_pos : (0 : ℝ) ≤ 1 + 1 / (k : ℝ) := by positivity
  have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hB_nonneg : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hrpow : (n : ℝ) ^ (1 + 1 / (k : ℝ)) ≤
      (B : ℝ) ^ (1 + 1 / (k : ℝ)) * (p : ℝ) ^ (k + 1) := by
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le_Bpk hexp_pos
    rw [Real.mul_rpow hB_nonneg (pow_nonneg hp_nonneg k)] at h1
    have hpk : ((p : ℝ) ^ k) ^ (1 + 1 / (k : ℝ)) = (p : ℝ) ^ (k + 1) := by
      rw [← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul hp_nonneg]
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have hexp : (k : ℝ) * (1 + 1 / (k : ℝ)) = ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp
      rw [hexp, Real.rpow_natCast]
    rwa [hpk] at h1
  have hc_bound : c * (n : ℝ) ^ (1 + 1 / (k : ℝ)) ≤ ((p ^ (k + 1) : ℕ) : ℝ) := by
    have hB_rpow_pos : 0 < (B : ℝ) ^ (1 + 1 / (k : ℝ)) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.2 hB_pos) _
    have h2 : c * (n : ℝ) ^ (1 + 1 / (k : ℝ)) ≤ (p : ℝ) ^ (k + 1) := by
      dsimp only [c]
      rw [inv_mul_le_iff₀ hB_rpow_pos]
      exact hrpow
    simpa [Nat.cast_pow] using h2
  have hedge_le : ((p ^ (k + 1) : ℕ) : ℝ) ≤ ((embedGraph G0 emb).edgeSet.ncard : ℝ) := by
    exact_mod_cast le_trans hedges (embedGraph_edgeSet_ncard_ge G0 emb)
  exact le_trans hc_bound hedge_le

/-! ## Section 3: Unconditional Proof of Case `k = 2` (Wenger Graph `W_2(p)`, Girth ≥ 6) -/

private def R2 (p : ℕ) (P L : Fin 2 → ZMod p) : Prop :=
  P 1 + L 1 = P 0 * L 0

private lemma wenger2_prime (p : ℕ) (hp : Nat.Prime p) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      Fintype.card V = 2 * p ^ 2 ∧
      p ^ 3 ≤ G.edgeSet.ncard ∧
      ∀ (v : V) (w : G.Walk v v), w.IsCycle → 4 < w.length := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨(Fin 2 → ZMod p) ⊕ (Fin 2 → ZMod p), inferInstance, bipGraph (R2 p), ?_, ?_, ?_⟩
  · simp [Fintype.card_sum, ZMod.card, two_mul]
  · let fwd : (Fin 2 → ZMod p) → ZMod p → (Fin 2 → ZMod p) :=
      fun P x i => if i = 0 then x else P 0 * x - P 1
    have hR : ∀ P x, R2 p P (fwd P x) := by
      intro P x; unfold R2; simp [fwd]
    have hinj : ∀ P, Function.Injective (fwd P) := by
      intro P x y h
      have := congrFun h 0
      simpa [fwd] using this
    have hge := bipGraph_edgeSet_ncard_ge (R := R2 p) fwd hR hinj
    simpa [Fintype.card_fun, ZMod.card, pow_succ] using hge
  · intro v w hw
    by_contra hle
    have h3 := hw.three_le_length
    have hev := bipCycle_even w
    have hlen : w.length = 4 := by
      rcases hev with ⟨m, hm⟩; omega
    obtain ⟨P, L, hPinj, hLinj, hRL, hRL'⟩ := extract_bip_cycle hw (m := 2) (by decide) hlen
    have e00 : P 0 1 + L 0 1 = P 0 0 * L 0 0 := hRL 0
    have e10 : P 1 1 + L 0 1 = P 1 0 * L 0 0 := hRL' 0
    have e11 : P 1 1 + L 1 1 = P 1 0 * L 1 0 := hRL 1
    have e01 : P 0 1 + L 1 1 = P 0 0 * L 1 0 := hRL' 1
    have hP0_ne : P 0 0 ≠ P 1 0 := by
      intro heq
      have hP1 : P 0 1 = P 1 1 := by linear_combination e00 - e10 + heq * L 0 0
      have hPeq : P 0 = P 1 := by
        ext i; fin_cases i
        · exact heq
        · exact hP1
      exact absurd (hPinj hPeq) (by decide)
    have hL0_ne : L 0 0 ≠ L 1 0 := by
      intro heq
      have hL1 : L 0 1 = L 1 1 := by linear_combination e00 - e01 + P 0 0 * heq
      have hLeq : L 0 = L 1 := by
        ext i; fin_cases i
        · exact heq
        · exact hL1
      exact absurd (hLinj hLeq) (by decide)
    have hprod : (P 0 0 - P 1 0) * (L 0 0 - L 1 0) = 0 := by
      linear_combination -(e00 - e10 + e11 - e01)
    rcases mul_eq_zero.1 hprod with h1 | h2
    · exact hP0_ne (sub_eq_zero.1 h1)
    · exact hL0_ne (sub_eq_zero.1 h2)

theorem case_k_eq_two :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∃ G : SimpleGraph (Fin n),
        c * (n : ℝ) ^ (1 + 1 / (2 : ℝ)) ≤ (G.edgeSet.ncard : ℝ) ∧
          ∀ (v : Fin n) (p : G.Walk v v), p.IsCycle → 4 < p.length :=
  girth_conjecture_of_prime_family (k := 2) (by decide) wenger2_prime

/-! ## Section 4: Unconditional Proof of Case `k = 3` (Wenger Graph `W_3(p)`, Girth ≥ 8) -/

private def R3 (p : ℕ) (P L : Fin 3 → ZMod p) : Prop :=
  P 1 + L 1 = P 0 * L 0 ∧ P 2 + L 2 = P 0 * L 1

private lemma wenger3_prime (p : ℕ) (hp : Nat.Prime p) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      Fintype.card V = 2 * p ^ 3 ∧
      p ^ 4 ≤ G.edgeSet.ncard ∧
      ∀ (v : V) (w : G.Walk v v), w.IsCycle → 6 < w.length := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨(Fin 3 → ZMod p) ⊕ (Fin 3 → ZMod p), inferInstance, bipGraph (R3 p), ?_, ?_, ?_⟩
  · simp [Fintype.card_sum, ZMod.card, two_mul]
  · let fwd : (Fin 3 → ZMod p) → ZMod p → (Fin 3 → ZMod p) :=
      fun P x i =>
        if i = 0 then x
        else if i = 1 then P 0 * x - P 1
        else P 0 * (P 0 * x - P 1) - P 2
    have hR : ∀ P x, R3 p P (fwd P x) := by
      intro P x; unfold R3; simp [fwd]
    have hinj : ∀ P, Function.Injective (fwd P) := by
      intro P x y h
      have := congrFun h 0
      simpa [fwd] using this
    have hge := bipGraph_edgeSet_ncard_ge (R := R3 p) fwd hR hinj
    simpa [Fintype.card_fun, ZMod.card, pow_succ] using hge
  · intro v w hw
    by_contra hle
    have h3 := hw.three_le_length
    have hev := bipCycle_even w
    have hlen : w.length = 4 ∨ w.length = 6 := by
      rcases hev with ⟨m, hm⟩; omega
    have hP_adj_ne : ∀ {P1 P2 L : Fin 3 → ZMod p}, R3 p P1 L → R3 p P2 L → P1 ≠ P2 → P1 0 ≠ P2 0 := by
      intro P1 P2 L h1 h2 hne heq
      have hP1 : P1 1 = P2 1 := by linear_combination h1.1 - h2.1 + heq * L 0
      have hP2 : P1 2 = P2 2 := by linear_combination h1.2 - h2.2 + heq * L 1
      apply hne; ext i; fin_cases i
      · exact heq
      · exact hP1
      · exact hP2
    have hL_adj_ne : ∀ {P L1 L2 : Fin 3 → ZMod p}, R3 p P L1 → R3 p P L2 → L1 ≠ L2 → L1 0 ≠ L2 0 := by
      intro P L1 L2 h1 h2 hne heq
      have hL1 : L1 1 = L2 1 := by linear_combination h1.1 - h2.1 + P 0 * heq
      have hL2 : L1 2 = L2 2 := by linear_combination h1.2 - h2.2 + P 0 * hL1
      apply hne; ext i; fin_cases i
      · exact heq
      · exact hL1
      · exact hL2
    rcases hlen with h4 | h6
    · obtain ⟨P, L, hPinj, hLinj, hRL, hRL'⟩ := extract_bip_cycle hw (m := 2) (by decide) h4
      have e00 : R3 p (P 0) (L 0) := hRL 0
      have e10 : R3 p (P 1) (L 0) := hRL' 0
      have e11 : R3 p (P 1) (L 1) := hRL 1
      have e01 : R3 p (P 0) (L 1) := hRL' 1
      have hP01 : P 0 0 ≠ P 1 0 := hP_adj_ne e00 e10 (fun h => absurd (hPinj h) (by decide))
      have hL01 : L 0 0 ≠ L 1 0 := hL_adj_ne e00 e01 (fun h => absurd (hLinj h) (by decide))
      have hprod : (P 0 0 - P 1 0) * (L 0 0 - L 1 0) = 0 := by
        linear_combination -(e00.1 - e10.1 + e11.1 - e01.1)
      rcases mul_eq_zero.1 hprod with h1 | h2
      · exact hP01 (sub_eq_zero.1 h1)
      · exact hL01 (sub_eq_zero.1 h2)
    · obtain ⟨P, L, hPinj, hLinj, hRL, hRL'⟩ := extract_bip_cycle hw (m := 3) (by decide) h6
      have e00 : R3 p (P 0) (L 0) := hRL 0
      have e10 : R3 p (P 1) (L 0) := hRL' 0
      have e11 : R3 p (P 1) (L 1) := hRL 1
      have e21 : R3 p (P 2) (L 1) := hRL' 1
      have e22 : R3 p (P 2) (L 2) := hRL 2
      have e02 : R3 p (P 0) (L 2) := hRL' 2
      have hx01 : P 0 0 ≠ P 1 0 := hP_adj_ne e00 e10 (fun h => absurd (hPinj h) (by decide))
      have hx20 : P 2 0 ≠ P 0 0 := hP_adj_ne e22 e02 (fun h => absurd (hPinj h) (by decide))
      have hb0 : L 0 0 - L 2 0 ≠ 0 :=
        sub_ne_zero.2 (hL_adj_ne e00 e02 (fun h => absurd (hLinj h) (by decide)))
      let x0 := P 0 0; let x1 := P 1 0; let x2 := P 2 0
      let b0 := L 0 0 - L 2 0; let b1 := L 1 0 - L 0 0; let b2 := L 2 0 - L 1 0
      have hs0 : b0 + b1 + b2 = 0 := by ring
      have hd1_0 : L 0 1 - L 2 1 = x0 * b0 := by dsimp [x0, b0]; linear_combination e00.1 - e02.1
      have hd1_1 : L 1 1 - L 0 1 = x1 * b1 := by dsimp [x1, b1]; linear_combination e11.1 - e10.1
      have hd1_2 : L 2 1 - L 1 1 = x2 * b2 := by dsimp [x2, b2]; linear_combination e22.1 - e21.1
      have hs1 : x0 * b0 + x1 * b1 + x2 * b2 = 0 := by
        linear_combination -hd1_0 - hd1_1 - hd1_2
      have hd2_0 : L 0 2 - L 2 2 = x0 ^ 2 * b0 := by
        dsimp [x0, b0]; linear_combination e00.2 - e02.2 + x0 * hd1_0
      have hd2_1 : L 1 2 - L 0 2 = x1 ^ 2 * b1 := by
        dsimp [x1, b1]; linear_combination e11.2 - e10.2 + x1 * hd1_1
      have hd2_2 : L 2 2 - L 1 2 = x2 ^ 2 * b2 := by
        dsimp [x2, b2]; linear_combination e22.2 - e21.2 + x2 * hd1_2
      have hs2 : x0 ^ 2 * b0 + x1 ^ 2 * b1 + x2 ^ 2 * b2 = 0 := by
        linear_combination -hd2_0 - hd2_1 - hd2_2
      have hkill : (x0 - x1) * (x0 - x2) * b0 = 0 := by
        linear_combination hs2 - (x1 + x2) * hs1 + (x1 * x2) * hs0
      rcases mul_eq_zero.1 hkill with h1 | h2
      · rcases mul_eq_zero.1 h1 with h11 | h12
        · exact hx01 (sub_eq_zero.1 h11)
        · exact hx20 (sub_eq_zero.1 h12).symm
      · exact hb0 h2

theorem case_k_eq_three :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∃ G : SimpleGraph (Fin n),
        c * (n : ℝ) ^ (1 + 1 / (3 : ℝ)) ≤ (G.edgeSet.ncard : ℝ) ∧
          ∀ (v : Fin n) (p : G.Walk v v), p.IsCycle → 6 < p.length :=
  girth_conjecture_of_prime_family (k := 3) (by decide) wenger3_prime

/-! ## Section 5: Unconditional Proof of Case `k = 5` (Biaffine Split Cayley Hexagon `Γ(p)`, Girth ≥ 12) -/

/-- The 4-equation biaffine split Cayley generalized hexagon relation on `(Fin 5 → ZMod p)`. -/
private def R5 (p : ℕ) (P L : Fin 5 → ZMod p) : Prop :=
  P 1 + L 1 = P 0 * L 0 ∧
  P 2 + L 2 = P 0 * L 1 ∧
  P 3 + L 3 = P 0 * L 2 ∧
  P 4 + L 4 = P 1 * L 2 - P 2 * L 1

/-- Core algebraic 4-row Vandermonde elimination identity on 5 points over any commutative ring. -/
private lemma vandermonde4_poly {F : Type*} [CommRing F]
    (x b : Fin 5 → F)
    (h0 : ∑ r : Fin 5, b r = 0)
    (h1 : ∑ r : Fin 5, x r * b r = 0)
    (h2 : ∑ r : Fin 5, x r ^ 2 * b r = 0)
    (h3 : ∑ r : Fin 5, x r ^ 3 * b r = 0)
    (s0 s1 s2 : F) :
    ∑ r : Fin 5, (x r - s0) * (x r - s1) * (x r - s2) * b r = 0 := by
  have heq : ∀ r : Fin 5,
      (x r - s0) * (x r - s1) * (x r - s2) * b r =
        x r ^ 3 * b r - (s0 + s1 + s2) * (x r ^ 2 * b r) +
          (s0 * s1 + s0 * s2 + s1 * s2) * (x r * b r) - (s0 * s1 * s2) * b r := by
    intro r; ring
  simp_rw [heq]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, h0, h1, h2, h3]
  ring

private lemma hex_prime (p : ℕ) (hp : Nat.Prime p) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      Fintype.card V = 2 * p ^ 5 ∧
      p ^ 6 ≤ G.edgeSet.ncard ∧
      ∀ (v : V) (w : G.Walk v v), w.IsCycle → 10 < w.length := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨(Fin 5 → ZMod p) ⊕ (Fin 5 → ZMod p), inferInstance, bipGraph (R5 p), ?_, ?_, ?_⟩
  · simp [Fintype.card_sum, ZMod.card, two_mul]
  · let fwd : (Fin 5 → ZMod p) → ZMod p → (Fin 5 → ZMod p) :=
      fun P x i =>
        let l1 := P 0 * x - P 1
        let l2 := P 0 * l1 - P 2
        let l3 := P 0 * l2 - P 3
        let l4 := P 1 * l2 - P 2 * l1 - P 4
        if i = 0 then x
        else if i = 1 then l1
        else if i = 2 then l2
        else if i = 3 then l3
        else l4
    have hR : ∀ P x, R5 p P (fwd P x) := by
      intro P x; unfold R5; simp [fwd]
    have hinj : ∀ P, Function.Injective (fwd P) := by
      intro P x y h
      have := congrFun h 0
      simpa [fwd] using this
    have hge := bipGraph_edgeSet_ncard_ge (R := R5 p) fwd hR hinj
    simpa [Fintype.card_fun, ZMod.card, pow_succ] using hge
  · intro v w hw
    by_contra hle
    have h3 := hw.three_le_length
    have hev := bipCycle_even w
    have hlen : w.length = 4 ∨ w.length = 6 ∨ w.length = 8 ∨ w.length = 10 := by
      rcases hev with ⟨m, hm⟩; omega
    have hP_adj_ne : ∀ {P1 P2 L : Fin 5 → ZMod p}, R5 p P1 L → R5 p P2 L → P1 ≠ P2 → P1 0 ≠ P2 0 := by
      intro P1 P2 L h1 h2 hne heq
      have hP1 : P1 1 = P2 1 := by linear_combination h1.1 - h2.1 + heq * L 0
      have hP2 : P1 2 = P2 2 := by linear_combination h1.2.1 - h2.2.1 + heq * L 1
      have hP3 : P1 3 = P2 3 := by linear_combination h1.2.2.1 - h2.2.2.1 + heq * L 2
      have hP4 : P1 4 = P2 4 := by linear_combination h1.2.2.2 - h2.2.2.2 + hP1 * L 2 - hP2 * L 1
      apply hne; ext i; fin_cases i
      · exact heq
      · exact hP1
      · exact hP2
      · exact hP3
      · exact hP4
    have hL_adj_ne : ∀ {P L1 L2 : Fin 5 → ZMod p}, R5 p P L1 → R5 p P L2 → L1 ≠ L2 → L1 0 ≠ L2 0 := by
      intro P L1 L2 h1 h2 hne heq
      have hL1 : L1 1 = L2 1 := by linear_combination h1.1 - h2.1 + P 0 * heq
      have hL2 : L1 2 = L2 2 := by linear_combination h1.2.1 - h2.2.1 + P 0 * hL1
      have hL3 : L1 3 = L2 3 := by linear_combination h1.2.2.1 - h2.2.2.1 + P 0 * hL2
      have hL4 : L1 4 = L2 4 := by linear_combination h1.2.2.2 - h2.2.2.2 + P 1 * hL2 - P 2 * hL1
      apply hne; ext i; fin_cases i
      · exact heq
      · exact hL1
      · exact hL2
      · exact hL3
      · exact hL4
    have hP4_diff : ∀ {P1 P2 L : Fin 5 → ZMod p}, R5 p P1 L → R5 p P2 L →
        P1 4 - P2 4 = (P1 0 - P2 0) * (L 0 * L 2 - L 1 ^ 2) := by
      intro P1 P2 L h1 h2
      have d1 : P1 1 - P2 1 = (P1 0 - P2 0) * L 0 := by linear_combination h1.1 - h2.1
      have d2 : P1 2 - P2 2 = (P1 0 - P2 0) * L 1 := by linear_combination h1.2.1 - h2.2.1
      linear_combination h1.2.2.2 - h2.2.2.2 + d1 * L 2 - d2 * L 1
    rcases hlen with h4 | h6 | h8 | h10
    · -- No 4-cycle
      obtain ⟨P, L, hPinj, hLinj, hRL, hRL'⟩ := extract_bip_cycle hw (m := 2) (by decide) h4
      have e00 : R5 p (P 0) (L 0) := hRL 0
      have e10 : R5 p (P 1) (L 0) := hRL' 0
      have e11 : R5 p (P 1) (L 1) := hRL 1
      have e01 : R5 p (P 0) (L 1) := hRL' 1
      have hP01 : P 0 0 ≠ P 1 0 := hP_adj_ne e00 e10 (fun h => absurd (hPinj h) (by decide))
      have hL01 : L 0 0 ≠ L 1 0 := hL_adj_ne e00 e01 (fun h => absurd (hLinj h) (by decide))
      have hprod : (P 0 0 - P 1 0) * (L 0 0 - L 1 0) = 0 := by
        linear_combination -(e00.1 - e10.1 + e11.1 - e01.1)
      rcases mul_eq_zero.1 hprod with h1 | h2
      · exact hP01 (sub_eq_zero.1 h1)
      · exact hL01 (sub_eq_zero.1 h2)
    · -- No 6-cycle
      obtain ⟨P, L, hPinj, hLinj, hRL, hRL'⟩ := extract_bip_cycle hw (m := 3) (by decide) h6
      have e00 : R5 p (P 0) (L 0) := hRL 0
      have e10 : R5 p (P 1) (L 0) := hRL' 0
      have e11 : R5 p (P 1) (L 1) := hRL 1
      have e21 : R5 p (P 2) (L 1) := hRL' 1
      have e22 : R5 p (P 2) (L 2) := hRL 2
      have e02 : R5 p (P 0) (L 2) := hRL' 2
      have hx01 : P 0 0 ≠ P 1 0 := hP_adj_ne e00 e10 (fun h => absurd (hPinj h) (by decide))
      have hx20 : P 2 0 ≠ P 0 0 := hP_adj_ne e22 e02 (fun h => absurd (hPinj h) (by decide))
      have hb0 : L 0 0 - L 2 0 ≠ 0 :=
        sub_ne_zero.2 (hL_adj_ne e00 e02 (fun h => absurd (hLinj h) (by decide)))
      let x0 := P 0 0; let x1 := P 1 0; let x2 := P 2 0
      let b0 := L 0 0 - L 2 0; let b1 := L 1 0 - L 0 0; let b2 := L 2 0 - L 1 0
      have hs0 : b0 + b1 + b2 = 0 := by ring
      have hd1_0 : L 0 1 - L 2 1 = x0 * b0 := by dsimp [x0, b0]; linear_combination e00.1 - e02.1
      have hd1_1 : L 1 1 - L 0 1 = x1 * b1 := by dsimp [x1, b1]; linear_combination e11.1 - e10.1
      have hd1_2 : L 2 1 - L 1 1 = x2 * b2 := by dsimp [x2, b2]; linear_combination e22.1 - e21.1
      have hs1 : x0 * b0 + x1 * b1 + x2 * b2 = 0 := by linear_combination -hd1_0 - hd1_1 - hd1_2
      have hd2_0 : L 0 2 - L 2 2 = x0 ^ 2 * b0 := by linear_combination e00.2.1 - e02.2.1 + x0 * hd1_0
      have hd2_1 : L 1 2 - L 0 2 = x1 ^ 2 * b1 := by linear_combination e11.2.1 - e10.2.1 + x1 * hd1_1
      have hd2_2 : L 2 2 - L 1 2 = x2 ^ 2 * b2 := by linear_combination e22.2.1 - e21.2.1 + x2 * hd1_2
      have hs2 : x0 ^ 2 * b0 + x1 ^ 2 * b1 + x2 ^ 2 * b2 = 0 := by linear_combination -hd2_0 - hd2_1 - hd2_2
      have hkill : (x0 - x1) * (x0 - x2) * b0 = 0 := by
        linear_combination hs2 - (x1 + x2) * hs1 + (x1 * x2) * hs0
      rcases mul_eq_zero.1 hkill with h1 | h2
      · rcases mul_eq_zero.1 h1 with h11 | h12
        · exact hx01 (sub_eq_zero.1 h11)
        · exact hx20 (sub_eq_zero.1 h12).symm
      · exact hb0 h2
    · -- No 8-cycle
      obtain ⟨P, L, hPinj, hLinj, hRL, hRL'⟩ := extract_bip_cycle hw (m := 4) (by decide) h8
      have e00 : R5 p (P 0) (L 0) := hRL 0
      have e10 : R5 p (P 1) (L 0) := hRL' 0
      have e11 : R5 p (P 1) (L 1) := hRL 1
      have e21 : R5 p (P 2) (L 1) := hRL' 1
      have e22 : R5 p (P 2) (L 2) := hRL 2
      have e32 : R5 p (P 3) (L 2) := hRL' 2
      have e33 : R5 p (P 3) (L 3) := hRL 3
      have e03 : R5 p (P 0) (L 3) := hRL' 3
      let x0 := P 0 0; let x1 := P 1 0; let x2 := P 2 0; let x3 := P 3 0
      let b0 := L 0 0 - L 3 0; let b1 := L 1 0 - L 0 0; let b2 := L 2 0 - L 1 0; let b3 := L 3 0 - L 2 0
      have hx01 : x0 ≠ x1 := hP_adj_ne e00 e10 (fun h => absurd (hPinj h) (by decide))
      have hx30 : x3 ≠ x0 := hP_adj_ne e33 e03 (fun h => absurd (hPinj h) (by decide))
      have hb0 : b0 ≠ 0 := sub_ne_zero.2 (hL_adj_ne e00 e03 (fun h => absurd (hLinj h) (by decide)))
      have hb1 : b1 ≠ 0 := sub_ne_zero.2 (hL_adj_ne e11 e10 (fun h => absurd (hLinj h) (by decide)))
      have hs0 : b0 + b1 + b2 + b3 = 0 := by ring
      have hd1_0 : L 0 1 - L 3 1 = x0 * b0 := by dsimp [x0, b0]; linear_combination e00.1 - e03.1
      have hd1_1 : L 1 1 - L 0 1 = x1 * b1 := by dsimp [x1, b1]; linear_combination e11.1 - e10.1
      have hd1_2 : L 2 1 - L 1 1 = x2 * b2 := by dsimp [x2, b2]; linear_combination e22.1 - e21.1
      have hd1_3 : L 3 1 - L 2 1 = x3 * b3 := by dsimp [x3, b3]; linear_combination e33.1 - e32.1
      have hs1 : x0 * b0 + x1 * b1 + x2 * b2 + x3 * b3 = 0 := by
        linear_combination -hd1_0 - hd1_1 - hd1_2 - hd1_3
      have hd2_0 : L 0 2 - L 3 2 = x0 ^ 2 * b0 := by linear_combination e00.2.1 - e03.2.1 + x0 * hd1_0
      have hd2_1 : L 1 2 - L 0 2 = x1 ^ 2 * b1 := by linear_combination e11.2.1 - e10.2.1 + x1 * hd1_1
      have hd2_2 : L 2 2 - L 1 2 = x2 ^ 2 * b2 := by linear_combination e22.2.1 - e21.2.1 + x2 * hd1_2
      have hd2_3 : L 3 2 - L 2 2 = x3 ^ 2 * b3 := by linear_combination e33.2.1 - e32.2.1 + x3 * hd1_3
      have hs2 : x0 ^ 2 * b0 + x1 ^ 2 * b1 + x2 ^ 2 * b2 + x3 ^ 2 * b3 = 0 := by
        linear_combination -hd2_0 - hd2_1 - hd2_2 - hd2_3
      have hd3_0 : L 0 3 - L 3 3 = x0 ^ 3 * b0 := by linear_combination e00.2.2.1 - e03.2.2.1 + x0 * hd2_0
      have hd3_1 : L 1 3 - L 0 3 = x1 ^ 3 * b1 := by linear_combination e11.2.2.1 - e10.2.2.1 + x1 * hd2_1
      have hd3_2 : L 2 3 - L 1 3 = x2 ^ 3 * b2 := by linear_combination e22.2.2.1 - e21.2.2.1 + x2 * hd2_2
      have hd3_3 : L 3 3 - L 2 3 = x3 ^ 3 * b3 := by linear_combination e33.2.2.1 - e32.2.2.1 + x3 * hd2_3
      have hs3 : x0 ^ 3 * b0 + x1 ^ 3 * b1 + x2 ^ 3 * b2 + x3 ^ 3 * b3 = 0 := by
        linear_combination -hd3_0 - hd3_1 - hd3_2 - hd3_3
      by_cases hx02 : x0 = x2
      · by_cases hx13 : x1 = x3
        · have hb02 : b0 + b2 = 0 := by
            have hlin : (x0 - x1) * (b0 + b2) = 0 := by
              rw [← hx02, ← hx13] at hs1
              linear_combination hs1 - x1 * hs0
            rcases mul_eq_zero.1 hlin with h | h
            · exact absurd (sub_eq_zero.1 h) hx01
            · exact h
          have hsum4 :
              (x0 - x1) * (L 0 0 * L 0 2 - L 0 1 ^ 2) +
              (x1 - x2) * (L 1 0 * L 1 2 - L 1 1 ^ 2) +
              (x2 - x3) * (L 2 0 * L 2 2 - L 2 1 ^ 2) +
              (x3 - x0) * (L 3 0 * L 3 2 - L 3 1 ^ 2) = 0 := by
            have q0 := hP4_diff e00 e10
            have q1 := hP4_diff e11 e21
            have q2 := hP4_diff e22 e32
            have q3 := hP4_diff e33 e03
            linear_combination -q0 - q1 - q2 - q3
          have hkill : (x0 - x1) ^ 3 * b0 * b1 = 0 := by
            have hL10 : L 1 0 = L 0 0 + b1 := by dsimp [b1]; ring
            have hL30 : L 3 0 = L 0 0 - b0 := by dsimp [b0]; ring
            have hL20 : L 2 0 = L 0 0 + b1 - b0 := by
              have : b2 = -b0 := eq_neg_of_add_eq_zero_right hb02
              dsimp [b2] at this; rw [hL10] at this; linear_combination this
            have hL11 : L 1 1 = L 0 1 + x1 * b1 := by linear_combination hd1_1
            have hL31 : L 3 1 = L 0 1 - x0 * b0 := by linear_combination -hd1_0
            have hL21 : L 2 1 = L 0 1 + x1 * b1 - x0 * b0 := by
              rw [← hx02] at hd1_2
              linear_combination hd1_2 + hL11 + x0 * hb02
            have hL12 : L 1 2 = L 0 2 + x1 ^ 2 * b1 := by linear_combination hd2_1
            have hL32 : L 3 2 = L 0 2 - x0 ^ 2 * b0 := by linear_combination -hd2_0
            have hL22 : L 2 2 = L 0 2 + x1 ^ 2 * b1 - x0 ^ 2 * b0 := by
              rw [← hx02] at hd2_2
              linear_combination hd2_2 + hL12 + x0 ^ 2 * hb02
            rw [← hx02, ← hx13, hL10, hL20, hL30, hL11, hL21, hL31, hL12, hL22, hL32] at hsum4
            linear_combination -hsum4
          have hne : (x0 - x1) ^ 3 * b0 * b1 ≠ 0 :=
            mul_ne_zero (mul_ne_zero (pow_ne_zero 3 (sub_ne_zero.2 hx01)) hb0) hb1
          exact hne hkill
        · have hkill : (x1 - x0) * (x1 - x3) * b1 = 0 := by
            rw [← hx02] at hs1 hs2
            linear_combination hs2 - (x0 + x3) * hs1 + x0 * x3 * hs0
          have hne : (x1 - x0) * (x1 - x3) * b1 ≠ 0 :=
            mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hx01.symm) (sub_ne_zero.2 hx13)) hb1
          exact hne hkill
      · have hkill : (x0 - x1) * (x0 - x2) * (x0 - x3) * b0 = 0 := by
          linear_combination hs3 - (x1 + x2 + x3) * hs2 + (x1 * x2 + x1 * x3 + x2 * x3) * hs1 -
            x1 * x2 * x3 * hs0
        have hne : (x0 - x1) * (x0 - x2) * (x0 - x3) * b0 ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hx01) (sub_ne_zero.2 hx02))
            (sub_ne_zero.2 hx30.symm)) hb0
        exact hne hkill
    · -- No 10-cycle!
      obtain ⟨P, L, hPinj, hLinj, hRL, hRL'⟩ := extract_bip_cycle hw (m := 5) (by decide) h10
      let x : Fin 5 → ZMod p := fun i => P i 0
      let prev : Fin 5 → Fin 5 := fun i => ⟨(i.val + 4) % 5, Nat.mod_lt _ (by decide)⟩
      let next : Fin 5 → Fin 5 := fun i => ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩
      let b : Fin 5 → ZMod p := fun i => L i 0 - L (prev i) 0
      have hp0 : prev 0 = 4 := rfl
      have hp1 : prev 1 = 0 := rfl
      have hp2 : prev 2 = 1 := rfl
      have hp3 : prev 3 = 2 := rfl
      have hp4 : prev 4 = 3 := rfl
      have hRL_prev : ∀ i : Fin 5, R5 p (P i) (L (prev i)) := by
        intro i
        have h := hRL' (prev i)
        have hnext : (⟨((prev i).val + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = i := by
          fin_cases i <;> decide
        rwa [hnext] at h
      have hx_adj : ∀ i : Fin 5, x i ≠ x (next i) := by
        intro i
        have hne : P i ≠ P (next i) := fun h => by
          have := hPinj h; fin_cases i <;> simp [next] at this
        exact hP_adj_ne (hRL i) (hRL' i) hne
      have hb_ne : ∀ i : Fin 5, b i ≠ 0 := by
        intro i
        have hne : L i ≠ L (prev i) := fun h => by
          have := hLinj h; fin_cases i <;> simp [prev] at this
        exact sub_ne_zero.2 (hL_adj_ne (hRL i) (hRL_prev i) hne)
      have hd1 : ∀ i : Fin 5, L i 1 - L (prev i) 1 = x i * b i := by
        intro i; dsimp [x, b]; linear_combination (hRL i).1 - (hRL_prev i).1
      have hd2 : ∀ i : Fin 5, L i 2 - L (prev i) 2 = x i ^ 2 * b i := by
        intro i; linear_combination (hRL i).2.1 - (hRL_prev i).2.1 + x i * hd1 i
      have hd3 : ∀ i : Fin 5, L i 3 - L (prev i) 3 = x i ^ 3 * b i := by
        intro i; linear_combination (hRL i).2.2.1 - (hRL_prev i).2.2.1 + x i * hd2 i
      have hsum0 : ∑ i : Fin 5, b i = 0 := by
        rw [Fin.sum_univ_five]; dsimp [b]; rw [hp0, hp1, hp2, hp3, hp4]; ring
      have hsum1 : ∑ i : Fin 5, x i * b i = 0 := by
        have e0 := hd1 0; have e1 := hd1 1; have e2 := hd1 2; have e3 := hd1 3; have e4 := hd1 4
        rw [hp0] at e0; rw [hp1] at e1; rw [hp2] at e2; rw [hp3] at e3; rw [hp4] at e4
        rw [Fin.sum_univ_five]; linear_combination -e0 - e1 - e2 - e3 - e4
      have hsum2 : ∑ i : Fin 5, x i ^ 2 * b i = 0 := by
        have e0 := hd2 0; have e1 := hd2 1; have e2 := hd2 2; have e3 := hd2 3; have e4 := hd2 4
        rw [hp0] at e0; rw [hp1] at e1; rw [hp2] at e2; rw [hp3] at e3; rw [hp4] at e4
        rw [Fin.sum_univ_five]; linear_combination -e0 - e1 - e2 - e3 - e4
      have hsum3 : ∑ i : Fin 5, x i ^ 3 * b i = 0 := by
        have e0 := hd3 0; have e1 := hd3 1; have e2 := hd3 2; have e3 := hd3 3; have e4 := hd3 4
        rw [hp0] at e0; rw [hp1] at e1; rw [hp2] at e2; rw [hp3] at e3; rw [hp4] at e4
        rw [Fin.sum_univ_five]; linear_combination -e0 - e1 - e2 - e3 - e4
      -- Step A: All 5 x_i are pairwise distinct!
      have hpoly := vandermonde4_poly x b hsum0 hsum1 hsum2 hsum3
      have hkill_one : ∀ (u : Fin 5) (s0 s1 s2 : ZMod p),
          (∀ r : Fin 5, r ≠ u → x r = s0 ∨ x r = s1 ∨ x r = s2) →
          x u ≠ s0 → x u ≠ s1 → x u ≠ s2 → False := by
        intro u s0 s1 s2 hcov h0 h1 h2
        have hsum := hpoly s0 s1 s2
        rw [Fin.sum_univ_five] at hsum
        have hz : ∀ r : Fin 5, r ≠ u → (x r - s0) * (x r - s1) * (x r - s2) * b r = 0 := by
          intro r hr
          rcases hcov r hr with hr0 | hr1 | hr2
          · rw [hr0]; ring
          · rw [hr1]; ring
          · rw [hr2]; ring
        have hne : (x u - s0) * (x u - s1) * (x u - s2) * b u ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 h0) (sub_ne_zero.2 h1))
            (sub_ne_zero.2 h2)) (hb_ne u)
        fin_cases u
        · rw [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 4 (by decide)] at hsum
          exact hne (by change (x 0 - s0) * (x 0 - s1) * (x 0 - s2) * b 0 = 0; linear_combination hsum)
        · rw [hz 0 (by decide), hz 2 (by decide), hz 3 (by decide), hz 4 (by decide)] at hsum
          exact hne (by change (x 1 - s0) * (x 1 - s1) * (x 1 - s2) * b 1 = 0; linear_combination hsum)
        · rw [hz 0 (by decide), hz 1 (by decide), hz 3 (by decide), hz 4 (by decide)] at hsum
          exact hne (by change (x 2 - s0) * (x 2 - s1) * (x 2 - s2) * b 2 = 0; linear_combination hsum)
        · rw [hz 0 (by decide), hz 1 (by decide), hz 2 (by decide), hz 4 (by decide)] at hsum
          exact hne (by change (x 3 - s0) * (x 3 - s1) * (x 3 - s2) * b 3 = 0; linear_combination hsum)
        · rw [hz 0 (by decide), hz 1 (by decide), hz 2 (by decide), hz 3 (by decide)] at hsum
          exact hne (by change (x 4 - s0) * (x 4 - s1) * (x 4 - s2) * b 4 = 0; linear_combination hsum)
      have ha01 : x 0 ≠ x 1 := hx_adj 0
      have ha12 : x 1 ≠ x 2 := hx_adj 1
      have ha23 : x 2 ≠ x 3 := hx_adj 2
      have ha34 : x 3 ≠ x 4 := hx_adj 3
      have ha40 : x 4 ≠ x 0 := hx_adj 4
      have hnonadj : ∀ a0 a1 a2 a3 a4 : Fin 5,
          (∀ r : Fin 5, r = a0 ∨ r = a1 ∨ r = a2 ∨ r = a3 ∨ r = a4) →
          x a0 ≠ x a1 → x a1 ≠ x a2 → x a2 ≠ x a3 → x a3 ≠ x a4 → x a4 ≠ x a0 →
          x a0 ≠ x a2 := by
        intro a0 a1 a2 a3 a4 hmem n01 n12 n23 n34 n40 heq02
        by_cases h13 : x a1 = x a3
        · exact hkill_one a4 (x a0) (x a1) (x a1) (fun r hr => by
            rcases hmem r with rfl | rfl | rfl | rfl | rfl
            · left; rfl
            · right; left; rfl
            · left; exact heq02.symm
            · right; left; exact h13.symm
            · exact absurd rfl hr) n40 (by rw [h13]; exact n34.symm) (by rw [h13]; exact n34.symm)
        · by_cases h14 : x a1 = x a4
          · exact hkill_one a3 (x a0) (x a1) (x a1) (fun r hr => by
              rcases hmem r with rfl | rfl | rfl | rfl | rfl
              · left; rfl
              · right; left; rfl
              · left; exact heq02.symm
              · exact absurd rfl hr
              · right; left; exact h14.symm) (by rw [heq02]; exact n23.symm)
                (by rw [h14]; exact n34) (by rw [h14]; exact n34)
          · exact hkill_one a1 (x a0) (x a3) (x a4) (fun r hr => by
              rcases hmem r with rfl | rfl | rfl | rfl | rfl
              · left; rfl
              · exact absurd rfl hr
              · left; exact heq02.symm
              · right; left; rfl
              · right; right; rfl) n01.symm h13 h14
      have h02 : x 0 ≠ x 2 := hnonadj 0 1 2 3 4 (fun r => by fin_cases r <;> decide) ha01 ha12 ha23 ha34 ha40
      have h13 : x 1 ≠ x 3 := hnonadj 1 2 3 4 0 (fun r => by fin_cases r <;> decide) ha12 ha23 ha34 ha40 ha01
      have h24 : x 2 ≠ x 4 := hnonadj 2 3 4 0 1 (fun r => by fin_cases r <;> decide) ha23 ha34 ha40 ha01 ha12
      have h30 : x 3 ≠ x 0 := hnonadj 3 4 0 1 2 (fun r => by fin_cases r <;> decide) ha34 ha40 ha01 ha12 ha23
      have h41 : x 4 ≠ x 1 := hnonadj 4 0 1 2 3 (fun r => by fin_cases r <;> decide) ha40 ha01 ha12 ha23 ha34
      have hx_ne : ∀ i j : Fin 5, i ≠ j → x i ≠ x j := by
        intro i j hij
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact ha01
        · exact h02
        · exact h30.symm
        · exact ha40.symm
        · exact ha01.symm
        · exact absurd rfl hij
        · exact ha12
        · exact h13
        · exact h41.symm
        · exact h02.symm
        · exact ha12.symm
        · exact absurd rfl hij
        · exact ha23
        · exact h24
        · exact h30
        · exact h13.symm
        · exact ha23.symm
        · exact absurd rfl hij
        · exact ha34
        · exact ha40
        · exact h41
        · exact h24.symm
        · exact ha34.symm
        · exact absurd rfl hij
      -- Step B: Lagrange ratios b_i * prod_{r ≠ i} (x i - x r) = lam!
      let lam : ZMod p :=
        b 0 * ((x 0 - x 1) * (x 0 - x 2) * (x 0 - x 3) * (x 0 - x 4))
      have hlam_ne : lam ≠ 0 := by
        refine mul_ne_zero (hb_ne 0) ?_
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_ <;>
          exact sub_ne_zero.2 (hx_ne _ _ (by decide))
      have hlag1 : b 1 * ((x 1 - x 0) * (x 1 - x 2) * (x 1 - x 3) * (x 1 - x 4)) = lam := by
        have h := hpoly (x 2) (x 3) (x 4)
        rw [Fin.sum_univ_five] at h
        have h' : (x 0 - x 2) * (x 0 - x 3) * (x 0 - x 4) * b 0 +
            (x 1 - x 2) * (x 1 - x 3) * (x 1 - x 4) * b 1 = 0 := by linear_combination h
        dsimp [lam]; linear_combination -(x 0 - x 1) * h'
      have hlag2 : b 2 * ((x 2 - x 0) * (x 2 - x 1) * (x 2 - x 3) * (x 2 - x 4)) = lam := by
        have h := hpoly (x 1) (x 3) (x 4)
        rw [Fin.sum_univ_five] at h
        have h' : (x 0 - x 1) * (x 0 - x 3) * (x 0 - x 4) * b 0 +
            (x 2 - x 1) * (x 2 - x 3) * (x 2 - x 4) * b 2 = 0 := by linear_combination h
        dsimp [lam]; linear_combination -(x 0 - x 2) * h'
      have hlag4 : b 4 * ((x 4 - x 0) * (x 4 - x 1) * (x 4 - x 2) * (x 4 - x 3)) = lam := by
        have h := hpoly (x 1) (x 2) (x 3)
        rw [Fin.sum_univ_five] at h
        have h' : (x 0 - x 1) * (x 0 - x 2) * (x 0 - x 3) * b 0 +
            (x 4 - x 1) * (x 4 - x 2) * (x 4 - x 3) * b 4 = 0 := by linear_combination h
        dsimp [lam]; linear_combination -(x 0 - x 4) * h'
      -- Step C: Equation (4) telescopes to the 2-term identity!
      have hsum4 : ∑ i : Fin 5, (x i - x (next i)) * (L i 0 * L i 2 - L i 1 ^ 2) = 0 := by
        have q0 : P 0 4 - P 1 4 = (x 0 - x 1) * (L 0 0 * L 0 2 - L 0 1 ^ 2) := hP4_diff (hRL 0) (hRL' 0)
        have q1 : P 1 4 - P 2 4 = (x 1 - x 2) * (L 1 0 * L 1 2 - L 1 1 ^ 2) := hP4_diff (hRL 1) (hRL' 1)
        have q2 : P 2 4 - P 3 4 = (x 2 - x 3) * (L 2 0 * L 2 2 - L 2 1 ^ 2) := hP4_diff (hRL 2) (hRL' 2)
        have q3 : P 3 4 - P 4 4 = (x 3 - x 4) * (L 3 0 * L 3 2 - L 3 1 ^ 2) := hP4_diff (hRL 3) (hRL' 3)
        have q4 : P 4 4 - P 0 4 = (x 4 - x 0) * (L 4 0 * L 4 2 - L 4 1 ^ 2) := hP4_diff (hRL 4) (hRL' 4)
        rw [Fin.sum_univ_five]
        have hn0 : next 0 = 1 := rfl
        have hn1 : next 1 = 2 := rfl
        have hn2 : next 2 = 3 := rfl
        have hn3 : next 3 = 4 := rfl
        have hn4 : next 4 = 0 := rfl
        rw [hn0, hn1, hn2, hn3, hn4]
        linear_combination -q0 - q1 - q2 - q3 - q4
      have hL10 : L 1 0 = L 0 0 + b 1 := by dsimp [b]; rw [hp1]; ring
      have hL20 : L 2 0 = L 0 0 + b 1 + b 2 := by dsimp [b]; rw [hp1, hp2]; ring
      have hL40 : L 4 0 = L 0 0 - b 0 := by dsimp [b]; rw [hp0]; ring
      have hL30 : L 3 0 = L 0 0 - b 0 - b 4 := by dsimp [b]; rw [hp0, hp4]; ring
      have hL11 : L 1 1 = L 0 1 + x 1 * b 1 := by have e := hd1 1; rw [hp1] at e; linear_combination e
      have hL21 : L 2 1 = L 0 1 + x 1 * b 1 + x 2 * b 2 := by
        have e1 := hd1 1; have e2 := hd1 2; rw [hp1] at e1; rw [hp2] at e2; linear_combination e1 + e2
      have hL41 : L 4 1 = L 0 1 - x 0 * b 0 := by have e := hd1 0; rw [hp0] at e; linear_combination -e
      have hL31 : L 3 1 = L 0 1 - x 0 * b 0 - x 4 * b 4 := by
        have e0 := hd1 0; have e4 := hd1 4; rw [hp0] at e0; rw [hp4] at e4; linear_combination -e0 - e4
      have hL12 : L 1 2 = L 0 2 + x 1 ^ 2 * b 1 := by have e := hd2 1; rw [hp1] at e; linear_combination e
      have hL22 : L 2 2 = L 0 2 + x 1 ^ 2 * b 1 + x 2 ^ 2 * b 2 := by
        have e1 := hd2 1; have e2 := hd2 2; rw [hp1] at e1; rw [hp2] at e2; linear_combination e1 + e2
      have hL42 : L 4 2 = L 0 2 - x 0 ^ 2 * b 0 := by have e := hd2 0; rw [hp0] at e; linear_combination -e
      have hL32 : L 3 2 = L 0 2 - x 0 ^ 2 * b 0 - x 4 ^ 2 * b 4 := by
        have e0 := hd2 0; have e4 := hd2 4; rw [hp0] at e0; rw [hp4] at e4; linear_combination -e0 - e4
      have h2term :
          (x 2 - x 3) * b 1 * b 2 * (x 1 - x 2) ^ 2 +
            (x 3 - x 4) * b 0 * b 4 * (x 0 - x 4) ^ 2 = 0 := by
        rw [Fin.sum_univ_five] at hsum4
        dsimp [next] at hsum4
        rw [hL10, hL20, hL30, hL40, hL11, hL21, hL31, hL41, hL12, hL22, hL32, hL42] at hsum4
        rw [Fin.sum_univ_five] at hsum0 hsum1 hsum2 hsum3
        linear_combination hsum4
          - L 0 0 * (hsum3 - x 3 * hsum2)
          - L 0 2 * (hsum1 - x 3 * hsum0)
          + 2 * L 0 1 * (hsum2 - x 3 * hsum1)
      have hb0_eq : b 0 = lam / ((x 0 - x 1) * (x 0 - x 2) * (x 0 - x 3) * (x 0 - x 4)) := by
        have hne : (x 0 - x 1) * (x 0 - x 2) * (x 0 - x 3) * (x 0 - x 4) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 (hx_ne 0 1 (by decide)))
            (sub_ne_zero.2 (hx_ne 0 2 (by decide)))) (sub_ne_zero.2 (hx_ne 0 3 (by decide))))
            (sub_ne_zero.2 (hx_ne 0 4 (by decide)))
        exact (eq_div_iff hne).2 rfl
      have hb1_eq : b 1 = lam / ((x 1 - x 0) * (x 1 - x 2) * (x 1 - x 3) * (x 1 - x 4)) := by
        have hne : (x 1 - x 0) * (x 1 - x 2) * (x 1 - x 3) * (x 1 - x 4) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 (hx_ne 1 0 (by decide)))
            (sub_ne_zero.2 (hx_ne 1 2 (by decide)))) (sub_ne_zero.2 (hx_ne 1 3 (by decide))))
            (sub_ne_zero.2 (hx_ne 1 4 (by decide)))
        exact (eq_div_iff hne).2 hlag1
      have hb2_eq : b 2 = lam / ((x 2 - x 0) * (x 2 - x 1) * (x 2 - x 3) * (x 2 - x 4)) := by
        have hne : (x 2 - x 0) * (x 2 - x 1) * (x 2 - x 3) * (x 2 - x 4) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 (hx_ne 2 0 (by decide)))
            (sub_ne_zero.2 (hx_ne 2 1 (by decide)))) (sub_ne_zero.2 (hx_ne 2 3 (by decide))))
            (sub_ne_zero.2 (hx_ne 2 4 (by decide)))
        exact (eq_div_iff hne).2 hlag2
      have hb4_eq : b 4 = lam / ((x 4 - x 0) * (x 4 - x 1) * (x 4 - x 2) * (x 4 - x 3)) := by
        have hne : (x 4 - x 0) * (x 4 - x 1) * (x 4 - x 2) * (x 4 - x 3) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 (hx_ne 4 0 (by decide)))
            (sub_ne_zero.2 (hx_ne 4 1 (by decide)))) (sub_ne_zero.2 (hx_ne 4 2 (by decide))))
            (sub_ne_zero.2 (hx_ne 4 3 (by decide)))
        exact (eq_div_iff hne).2 hlag4
      have hfinal :
          lam ^ 2 / ((x 2 - x 0) * (x 1 - x 4) * (x 2 - x 4) * (x 0 - x 3) * (x 1 - x 3)) = 0 := by
        have d01 : x 0 - x 1 ≠ 0 := sub_ne_zero.2 (hx_ne 0 1 (by decide))
        have d02 : x 0 - x 2 ≠ 0 := sub_ne_zero.2 (hx_ne 0 2 (by decide))
        have d03 : x 0 - x 3 ≠ 0 := sub_ne_zero.2 (hx_ne 0 3 (by decide))
        have d04 : x 0 - x 4 ≠ 0 := sub_ne_zero.2 (hx_ne 0 4 (by decide))
        have d10 : x 1 - x 0 ≠ 0 := sub_ne_zero.2 (hx_ne 1 0 (by decide))
        have d12 : x 1 - x 2 ≠ 0 := sub_ne_zero.2 (hx_ne 1 2 (by decide))
        have d13 : x 1 - x 3 ≠ 0 := sub_ne_zero.2 (hx_ne 1 3 (by decide))
        have d14 : x 1 - x 4 ≠ 0 := sub_ne_zero.2 (hx_ne 1 4 (by decide))
        have d20 : x 2 - x 0 ≠ 0 := sub_ne_zero.2 (hx_ne 2 0 (by decide))
        have d21 : x 2 - x 1 ≠ 0 := sub_ne_zero.2 (hx_ne 2 1 (by decide))
        have d23 : x 2 - x 3 ≠ 0 := sub_ne_zero.2 (hx_ne 2 3 (by decide))
        have d24 : x 2 - x 4 ≠ 0 := sub_ne_zero.2 (hx_ne 2 4 (by decide))
        have d40 : x 4 - x 0 ≠ 0 := sub_ne_zero.2 (hx_ne 4 0 (by decide))
        have d41 : x 4 - x 1 ≠ 0 := sub_ne_zero.2 (hx_ne 4 1 (by decide))
        have d42 : x 4 - x 2 ≠ 0 := sub_ne_zero.2 (hx_ne 4 2 (by decide))
        have d43 : x 4 - x 3 ≠ 0 := sub_ne_zero.2 (hx_ne 4 3 (by decide))
        have hterm1 : (x 2 - x 3) * b 1 * b 2 * (x 1 - x 2) ^ 2 =
            -(lam ^ 2) / ((x 1 - x 0) * (x 1 - x 3) * (x 1 - x 4) * (x 2 - x 0) * (x 2 - x 4)) := by
          rw [hb1_eq, hb2_eq]
          field_simp
          ring
        have hterm2 : (x 3 - x 4) * b 0 * b 4 * (x 0 - x 4) ^ 2 =
            lam ^ 2 / ((x 0 - x 1) * (x 0 - x 2) * (x 0 - x 3) * (x 4 - x 1) * (x 4 - x 2)) := by
          rw [hb0_eq, hb4_eq]
          field_simp
          ring
        rw [hterm1, hterm2] at h2term
        rw [← h2term]
        field_simp
        ring
      have hden_ne : (x 2 - x 0) * (x 1 - x 4) * (x 2 - x 4) * (x 0 - x 3) * (x 1 - x 3) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_ <;>
          exact sub_ne_zero.2 (hx_ne _ _ (by decide))
      exact (div_ne_zero (pow_ne_zero 2 hlam_ne) hden_ne) hfinal

theorem case_k_eq_five :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∃ G : SimpleGraph (Fin n),
        c * (n : ℝ) ^ (1 + 1 / (5 : ℝ)) ≤ (G.edgeSet.ncard : ℝ) ∧
          ∀ (v : Fin n) (p : G.Walk v v), p.IsCycle → 10 < p.length :=
  girth_conjecture_of_prime_family (k := 5) (by decide) hex_prime

/-! ## Section 6: Reduction Hypotheses and Main Theorem -/

/-- Hypothesis 1 (Smallest Open Case `k = 4`):
    Existence of dense graphs with girth `> 8` and `Ω(n^(5/4))` edges for all sufficiently large `n`. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
    ∃ G : SimpleGraph (Fin n),
      c * (n : ℝ) ^ (1 + 1 / (4 : ℝ)) ≤ (G.edgeSet.ncard : ℝ) ∧
        ∀ (v : Fin n) (p : G.Walk v v), p.IsCycle → 8 < p.length

/-- Hypothesis 2 (Higher-Girth Open Core `k ≥ 6`):
    Existence of dense graphs with girth `> 2k` and `Ω(n^(1 + 1/k))` edges for every `k ≥ 6`. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k →
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∃ G : SimpleGraph (Fin n),
        c * (n : ℝ) ^ (1 + 1 / (k : ℝ)) ≤ (G.edgeSet.ncard : ℝ) ∧
          ∀ (v : Fin n) (p : G.Walk v v), p.IsCycle → 2 * k < p.length

theorem main : H1 → H2 → type_of% @OMA.S_erdos_simonovits_girth_conjecture.main := by
  intro hH1 hH2 k hk
  have hcases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ 6 ≤ k := by omega
  rcases hcases with rfl | rfl | rfl | rfl | h6
  · exact case_k_eq_two
  · exact case_k_eq_three
  · exact hH1
  · exact case_k_eq_five
  · exact hH2 k h6

end OMA.R_erdos_simonovits_girth_conjecture_R1
