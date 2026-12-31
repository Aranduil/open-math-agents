import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1
import Mathlib

-- Reduction LinearArboricityConjecture.linear_arboricity_conjecture.R1.H2.R2
-- Credit: @TheBeems
-- Adapt the induced-layer restriction in LDArb.restrict_decomp
-- (proof of R1.H2.R1.H1, credit LD, building on Ian Qvist).
-- Fill all deficits in one lift of order 8|V| by selecting the first
-- deficit many perfect matchings of the eight binary labels.

namespace OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1_H2_R2
open LinearArboricityConjecture SimpleGraph

private theorem countLabels (r : ℕ) (hr : r ≤ 6) (i : Fin 8) :
    (Finset.univ.filter (fun j : Fin 8 => i ≠ j ∧ (i.val ^^^ j.val) ≤ r)).card = r := by
  have table : ∀ n : Fin 7, ∀ a : Fin 8,
      (Finset.univ.filter (fun b : Fin 8 => a ≠ b ∧ (a.val ^^^ b.val) ≤ n.val)).card =
        n.val := by decide
  exact table ⟨r, by omega⟩ i

private theorem liftBound (d k : ℕ) (hd : d ≤ 6)
    (reg : ∀ {W : Type} [Fintype W] (H : SimpleGraph W),
      (∀ w, (H.neighborSet w).ncard = d) → HasLinearForestDecomposition H k)
    {V : Type} [Fintype V] (G : SimpleGraph V)
    (bound : ∀ v, (G.neighborSet v).ncard ≤ d) :
    HasLinearForestDecomposition G k := by
  classical
  let r := fun v => d - (G.neighborSet v).ncard
  let H : SimpleGraph (V × Fin 8) :=
    { Adj := fun p q => (p.2 = q.2 ∧ G.Adj p.1 q.1) ∨
        (p.1 = q.1 ∧ p.2 ≠ q.2 ∧ (p.2.val ^^^ q.2.val) ≤ r p.1)
      symm := ⟨fun p q h => by
        rcases h with ⟨e, a⟩ | ⟨e, ne, b⟩
        · exact Or.inl ⟨e.symm, a.symm⟩
        · refine Or.inr ⟨e.symm, ne.symm, ?_⟩
          rw [Nat.xor_comm, ← e]
          exact b⟩
      loopless := ⟨fun p h => by
        rcases h with ⟨_, a⟩ | ⟨_, ne, _⟩
        · exact G.loopless.irrefl _ a
        · exact ne rfl⟩ }
  have regular : ∀ p, (H.neighborSet p).ncard = d := by
    rintro ⟨v, i⟩
    let J := Finset.univ.filter (fun j : Fin 8 => i ≠ j ∧ (i.val ^^^ j.val) ≤ r v)
    let base := fun x : V => (x, i)
    let col := fun j : Fin 8 => (v, j)
    have splitN : H.neighborSet (v, i) =
        base '' G.neighborSet v ∪ col '' (J : Set (Fin 8)) := by
      ext ⟨u, j⟩
      change H.Adj (v, i) (u, j) ↔ _
      constructor
      · rintro (⟨e, a⟩ | ⟨e, ne, b⟩)
        · exact Or.inl ⟨u, a, Prod.ext rfl e⟩
        · exact Or.inr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne, b⟩, Prod.ext e rfl⟩
      · rintro (⟨x, hx, he⟩ | ⟨l, hl, he⟩)
        · change (x, i) = (u, j) at he
          cases he
          exact Or.inl ⟨rfl, hx⟩
        · change (v, l) = (u, j) at he
          cases he
          exact Or.inr ⟨rfl, (Finset.mem_filter.mp hl).2⟩
    have dis : Disjoint (base '' G.neighborSet v) (col '' (J : Set (Fin 8))) := by
      rw [Set.disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ ⟨j, hj, eq⟩
      have vu : v = u := congrArg Prod.fst eq
      subst u
      exact G.loopless.irrefl v hu
    have ib : Function.Injective base := fun _ _ h => congrArg Prod.fst h
    have ic : Function.Injective col := fun _ _ h => congrArg Prod.snd h
    rw [splitN, Set.ncard_union_eq dis (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ ib, Set.ncard_image_of_injective _ ic,
      Set.ncard_coe_finset]
    have hj : J.card = r v := countLabels _ ((Nat.sub_le _ _).trans hd) _
    rw [hj]
    exact Nat.add_sub_of_le (bound v)
  obtain ⟨D, hD, part⟩ := reg H regular
  let f := fun v : V => (v, (0 : Fin 8))
  have inj : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  have layer (u v : V) : H.Adj (f u) (f v) ↔ G.Adj u v := by simp [H, f]
  refine ⟨fun i => (D i).comap f, ?_, ?_⟩
  · intro i
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact SimpleGraph.IsAcyclic.comap
        (⟨f, fun h => h⟩ : (D i).comap f →g D i) inj (hD i).1.1
    · intro v
      have sub : f '' ((D i).comap f).neighborSet v ⊆ (D i).neighborSet (f v) := by
        rintro _ ⟨x, hx, rfl⟩
        exact hx
      rw [← Set.ncard_image_of_injective _ inj]
      exact (Set.ncard_le_ncard sub (Set.toFinite _)).trans ((hD i).1.2 _)
    · intro u v uv
      exact (layer u v).mp ((hD i).2 uv)
  · intro u v
    rw [← layer u v, part (f u) (f v)] <;> rfl

def H1 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    (∀ v, (G.neighborSet v).ncard = 3) → HasLinearForestDecomposition G 2

def H2 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    (∀ v, (G.neighborSet v).ncard = 5) → HasLinearForestDecomposition G 3

def H3 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    (∀ v, (G.neighborSet v).ncard = 6) → HasLinearForestDecomposition G 4

theorem main : H1 → H2 → H3 →
    OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1.H2 := by
  intro cubic five six V _ G _ lo hi
  have deg (v : V) : (G.neighborSet v).ncard ≤ G.maxDegree := by
    rw [Set.ncard_eq_toFinset_card', ← G.neighborFinset_def, G.card_neighborFinset_eq_degree]
    exact G.degree_le_maxDegree v
  have bound (k : ℕ) (h : HasLinearForestDecomposition G k) :
      linearArboricity G ≤ k := Nat.sInf_le h
  by_cases a : G.maxDegree ≤ 3
  · exact (bound 2 (liftBound 3 2 (by decide) @cubic G
      (fun v => (deg v).trans a))).trans (by omega)
  by_cases b : G.maxDegree ≤ 5
  · exact (bound 3 (liftBound 5 3 (by decide) @five G
      (fun v => (deg v).trans b))).trans (by omega)
  exact (bound 4 (liftBound 6 4 le_rfl @six G
    (fun v => (deg v).trans hi))).trans (by omega)

end OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1_H2_R2

section

/-!
Every finite cubic graph decomposes into two linear forests.

The theorem is due to Akiyama, Exoo and Harary (Covering and packing in graphs III and IV,
1980 and 1981).  This is an independent proof.

Induct on the number of edges and put one missing edge `vu` back into a decomposition `A`, `B`.
If neither colour can take the edge, then either both colours join `v` to `u` by a path, and
moving one edge at `u` to the other colour makes room, or `u` has two `A`-edges and `v` has two
`B`-edges.  In the second case colour `vu` with `A` and uncolour an `A`-edge `ua`: either `ua` can
now take colour `B`, or `ua` is the new missing edge.  The missing edge never comes back to a
vertex that it has visited, so the process stops.
-/

namespace OMA.CubicLinearForests
open LinearArboricityConjecture SimpleGraph

variable {V : Type} [Fintype V]

/-- The number of neighbours. -/
noncomputable def d (F : SimpleGraph V) (x : V) : ℕ := (F.neighborSet x).ncard

/-- `G` is the edge-disjoint union of the linear forests `A` and `B`. -/
def Dec (G A B : SimpleGraph V) : Prop :=
  IsLinearForest A ∧ IsLinearForest B ∧ (∀ x y, A.Adj x y → ¬ B.Adj x y) ∧
    ∀ x y, G.Adj x y ↔ A.Adj x y ∨ B.Adj x y

theorem Dec.symm {G A B : SimpleGraph V} (h : Dec G A B) : Dec G B A :=
  ⟨h.2.1, h.1, fun x y b a => h.2.2.1 x y a b, fun x y => (h.2.2.2 x y).trans or_comm⟩

theorem d_mono {F K : SimpleGraph V} (h : F ≤ K) (x : V) : d F x ≤ d K x :=
  Set.ncard_le_ncard (fun _ hy => h hy) (Set.toFinite _)

theorem d_congr {F K : SimpleGraph V} {x : V} (h : ∀ y, F.Adj x y ↔ K.Adj x y) : d F x = d K x :=
  congrArg Set.ncard (Set.ext h)

theorem d_pos {F : SimpleGraph V} {x y : V} (h : F.Adj x y) : 1 ≤ d F x :=
  (Set.ncard_pos (Set.toFinite _)).2 ⟨y, h⟩

theorem exists_adj {F : SimpleGraph V} {x : V} (h : 1 ≤ d F x) : ∃ y, F.Adj x y :=
  (Set.ncard_pos (Set.toFinite _)).1 h

theorem eq_of_d_le_one {F : SimpleGraph V} {x a b : V} (h : d F x ≤ 1) (ha : F.Adj x a)
    (hb : F.Adj x b) : a = b :=
  (Set.ncard_le_one (Set.toFinite _)).1 h a ha b hb

theorem eq_of_d_le_two {F : SimpleGraph V} {x s a b : V} (h : d F x ≤ 2) (hs : F.Adj x s)
    (ha : F.Adj x a) (hb : F.Adj x b) (sa : a ≠ s) (sb : b ≠ s) : a = b := by
  classical
  by_contra ab
  have : ({s, a, b} : Set V).ncard ≤ d F x :=
    Set.ncard_le_ncard (by rintro _ (rfl | rfl | rfl) <;> assumption) (Set.toFinite _)
  rw [Set.ncard_eq_three.2 ⟨s, a, b, sa.symm, sb.symm, ab, rfl⟩] at this
  omega

theorem edge_iff {a b x y : V} (ab : a ≠ b) :
    (edge a b).Adj x y ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  rw [edge_adj]
  constructor
  · rintro ⟨h, -⟩; exact h
  · rintro h
    refine ⟨h, ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ab
    · exact ab.symm

theorem d_sup_le (F : SimpleGraph V) {a b : V} (ab : a ≠ b) (x : V) :
    d (F ⊔ edge a b) x ≤ d F x + 1 := by
  by_cases xa : x = a
  · subst xa
    refine (Set.ncard_le_ncard (t := insert b (F.neighborSet x)) ?_ (Set.toFinite _)).trans
      (Set.ncard_insert_le _ _)
    intro y hy
    rcases hy with h | h
    · exact Or.inr h
    · rcases (edge_iff ab).1 h with h | h
      · exact Or.inl h.2
      · exact absurd h.1 ab
  · refine (Set.ncard_le_ncard (t := insert a (F.neighborSet x)) ?_ (Set.toFinite _)).trans
      (Set.ncard_insert_le _ _)
    intro y hy
    rcases hy with h | h
    · exact Or.inr h
    · rcases (edge_iff ab).1 h with h | h
      · exact absurd h.1 xa
      · exact Or.inl h.2

theorem d_sup_of_ne (F : SimpleGraph V) {a b x : V} (ab : a ≠ b) (xa : x ≠ a) (xb : x ≠ b) :
    d (F ⊔ edge a b) x = d F x := by
  refine d_congr fun y => ?_
  rw [sup_adj, edge_iff ab]
  tauto

theorem d_sdiff_of_ne (F : SimpleGraph V) {a b x : V} (ab : a ≠ b) (xa : x ≠ a) (xb : x ≠ b) :
    d (F \ edge a b) x = d F x := by
  refine d_congr fun y => ?_
  rw [sdiff_adj, edge_iff ab]
  tauto

theorem d_sdiff_left {F : SimpleGraph V} {a b : V} (h : F.Adj a b) :
    d (F \ edge a b) a + 1 = d F a := by
  have e : (F \ edge a b).neighborSet a = F.neighborSet a \ {b} := by
    ext y
    change (F \ edge a b).Adj a y ↔ F.Adj a y ∧ ¬ y = b
    rw [sdiff_adj, edge_iff h.ne]
    have := h.ne
    tauto
  unfold d
  rw [e]
  exact Set.ncard_diff_singleton_add_one h (Set.toFinite _)

theorem edge_swap (a b : V) : edge a b = edge b a := by
  ext x y
  rw [edge_adj, edge_adj]
  tauto

theorem d_sdiff_right {F : SimpleGraph V} {a b : V} (h : F.Adj a b) :
    d (F \ edge a b) b + 1 = d F b := by
  rw [edge_swap]
  exact d_sdiff_left h.symm

theorem Dec.d_add {G A B : SimpleGraph V} (h : Dec G A B) (x : V) : d A x + d B x = d G x := by
  have e : G.neighborSet x = A.neighborSet x ∪ B.neighborSet x := Set.ext (h.2.2.2 x)
  unfold d
  rw [e, Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
  exact Set.disjoint_left.2 (h.2.2.1 x)

theorem lf_anti {F K : SimpleGraph V} (h : F ≤ K) (hK : IsLinearForest K) : IsLinearForest F :=
  ⟨hK.1.anti h, fun v => (d_mono h v).trans (hK.2 v)⟩

theorem lf_sup {F : SimpleGraph V} {a b : V} (ab : a ≠ b) (hF : IsLinearForest F)
    (ha : d F a ≤ 1) (hb : d F b ≤ 1) (hr : ¬ F.Reachable a b) :
    IsLinearForest (F ⊔ edge a b) := by
  refine ⟨hF.1.sup_edge_of_not_reachable hr, fun x => ?_⟩
  change d (F ⊔ edge a b) x ≤ 2
  by_cases xa : x = a
  · subst xa
    have := d_sup_le F ab x
    omega
  by_cases xb : x = b
  · subst xb
    have := d_sup_le F ab x
    omega
  rw [d_sup_of_ne F ab xa xb]
  exact hF.2 x

theorem reach_pos {F : SimpleGraph V} {a b : V} (ab : a ≠ b) (h : F.Reachable a b) :
    1 ≤ d F a := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => exact absurd rfl ab
  | cons h _ => exact d_pos h

/-- Put the missing edge into the first forest. -/
theorem Dec.put {G A B : SimpleGraph V} {a b : V} (h : Dec (G \ edge a b) A B) (ab : G.Adj a b)
    (hA : IsLinearForest (A ⊔ edge a b)) : Dec G (A ⊔ edge a b) B := by
  refine ⟨hA, h.2.1, ?_, ?_⟩
  · intro x y hx hy
    rcases hx with hx | hx
    · exact h.2.2.1 x y hx hy
    · exact ((h.2.2.2 x y).2 (Or.inr hy)).2 hx
  · intro x y
    have := h.2.2.2 x y
    rw [sdiff_adj] at this
    rw [sup_adj]
    have g : (edge a b).Adj x y → G.Adj x y := by
      rw [edge_iff ab.ne]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ab
      · exact ab.symm
    tauto

/-- Take an edge out of the first forest. -/
theorem Dec.take {G A B : SimpleGraph V} {a b : V} (h : Dec G A B) (ab : A.Adj a b) :
    Dec (G \ edge a b) (A \ edge a b) B := by
  refine ⟨lf_anti sdiff_le h.1, h.2.1, fun x y hx => h.2.2.1 x y hx.1, fun x y => ?_⟩
  have := h.2.2.2 x y
  rw [sdiff_adj, sdiff_adj]
  have g : (edge a b).Adj x y → ¬ B.Adj x y := by
    rw [edge_iff ab.ne]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact h.2.2.1 _ _ ab
    · exact h.2.2.1 _ _ ab.symm
  tauto

/-- Two paths that leave `w` without using its neighbour `s` and stop at vertices with one
neighbour stop at the same vertex. -/
theorem ends_aux {F : SimpleGraph V} (two : ∀ x, d F x ≤ 2) {w v : V} (p : F.Walk w v) :
    ∀ {x s : V} (q : F.Walk w x), p.IsPath → q.IsPath → F.Adj w s → s ∉ p.support →
      s ∉ q.support → d F v ≤ 1 → d F x ≤ 1 → v = x := by
  induction p with
  | nil =>
    intro x s q _ _ ws _ sq hv _
    cases q with
    | nil => rfl
    | cons h q =>
      refine absurd ?_ sq
      rw [eq_of_d_le_one hv ws h]
      simp
  | cons h p ih =>
    intro x s q hp hq ws sp sq hv hx
    cases q with
    | nil =>
      refine absurd ?_ sp
      rw [eq_of_d_le_one hx ws h]
      simp
    | cons h' q =>
      rw [Walk.cons_isPath_iff] at hp hq
      rw [Walk.support_cons, List.mem_cons, not_or] at sp sq
      have e := eq_of_d_le_two (two _) ws h h'
        (fun e => sp.2 (e ▸ p.start_mem_support)) (fun e => sq.2 (e ▸ q.start_mem_support))
      subst e
      exact ih q hp.1 hq.1 h.symm hp.2 hq.2 hv hx

/-- A component of a linear forest does not have three ends. -/
theorem ends {F : SimpleGraph V} (two : ∀ x, d F x ≤ 2) {u v x : V} (hu : d F u ≤ 1)
    (hv : d F v ≤ 1) (hx : d F x ≤ 1) (uv : u ≠ v) (ux : u ≠ x) (rv : F.Reachable u v)
    (rx : F.Reachable u x) : v = x := by
  obtain ⟨p, hp⟩ := rv.exists_isPath
  obtain ⟨q, hq⟩ := rx.exists_isPath
  cases p with
  | nil => exact absurd rfl uv
  | cons h p =>
    cases q with
    | nil => exact absurd rfl ux
    | cons h' q =>
      have e := eq_of_d_le_one hu h h'
      subst e
      rw [Walk.cons_isPath_iff] at hp hq
      exact ends_aux two p q hp.1 hq.1 h.symm hp.2 hq.2 hv hx

/-- Put the missing edge `vu` back.  `S` is the set of vertices already visited. -/
theorem fill (G : SimpleGraph V) (three : ∀ x, d G x ≤ 3) (n : ℕ) :
    ∀ (S : Set V) (v u : V) (A B : SimpleGraph V), Sᶜ.ncard = n → G.Adj v u → v ∈ S → u ∉ S →
      Dec (G \ edge v u) A B →
      (∀ x ∈ S, x ≠ v → ∀ y ∉ S, (A.Adj x y → 2 ≤ d A x) ∧ (B.Adj x y → 2 ≤ d B x)) →
      ∃ A' B', Dec G A' B' := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S v u A B hn vu vS uS D inv
  have ne := vu.ne
  -- the main case, stated for both orders of the two colours
  have key : ∀ A B : SimpleGraph V, Dec (G \ edge v u) A B →
      (∀ x ∈ S, x ≠ v → ∀ y ∉ S, (A.Adj x y → 2 ≤ d A x) ∧ (B.Adj x y → 2 ≤ d B x)) →
      2 ≤ d A u → 2 ≤ d B v → ∃ A' B', Dec G A' B' := by
    intro A B D inv hu hv
    have su := D.d_add u
    have sv := D.d_add v
    have gu := d_sdiff_right vu
    have gv := d_sdiff_left vu
    have tu := three u
    have tv := three v
    obtain ⟨a, ua⟩ := exists_adj (show 1 ≤ d A u by omega)
    have uane := ua.ne
    have Gua : (G \ edge v u).Adj u a := (D.2.2.2 u a).2 (Or.inl ua)
    have av : a ≠ v := by
      rintro rfl
      exact Gua.2 ((edge_iff ne).2 (Or.inr ⟨rfl, rfl⟩))
    have T := D.take ua
    rw [sdiff_right_comm] at T
    have ru := d_sdiff_left ua
    have rv := d_mono (sdiff_le : A \ edge u a ≤ A) v
    have hA : IsLinearForest (A \ edge u a ⊔ edge v u) := by
      refine lf_sup ne T.1 (by omega) (by omega) fun r => ?_
      have := reach_pos ne r
      omega
    have vu' : (G \ edge u a).Adj v u := by
      refine ⟨vu, fun h => ?_⟩
      rcases (edge_iff uane).1 h with h | h
      · exact ne h.1
      · exact av h.1.symm
    have P := T.put vu' hA
    by_cases ha : d B a ≤ 1
    · have hB : IsLinearForest (B ⊔ edge u a) := by
        refine lf_sup uane D.2.1 (by omega) ha fun r => ?_
        have := reach_pos uane r
        omega
      exact ⟨_, _, P.symm.put Gua.1 hB⟩
    · have sa := D.d_add a
      have ga := d_mono (sdiff_le : G \ edge v u ≤ G) a
      have ta := three a
      have aS : a ∉ S := fun h => by
        have := (inv a h av u uS).1 ua.symm
        omega
      refine ih _ ?_ (insert u S) u a _ B rfl Gua.1 (Set.mem_insert _ _) ?_ P ?_
      · rw [← hn]
        refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
        refine ⟨Set.compl_subset_compl.2 (Set.subset_insert _ _), fun h => ?_⟩
        exact h uS (Set.mem_insert _ _)
      · rintro (h | h)
        · exact uane h.symm
        · exact aS h
      · intro x hx xu y hy
        have yu : y ≠ u := fun h => hy (Or.inl h)
        have yS : y ∉ S := fun h => hy (Or.inr h)
        have xS : x ∈ S := hx.resolve_left xu
        by_cases xv : x = v
        · subst xv
          refine ⟨fun h => ?_, fun _ => hv⟩
          exfalso
          rcases h with h | h
          · have := d_pos h.1
            omega
          · rcases (edge_iff ne).1 h with h | h
            · exact yu h.2
            · exact xu h.1
        · refine ⟨fun h => ?_, (inv x xS xv y yS).2⟩
          have xa : x ≠ a := fun h => aS (h ▸ xS)
          rw [d_sup_of_ne _ ne xv xu, d_sdiff_of_ne _ uane xu xa]
          rcases h with h | h
          · exact (inv x xS xv y yS).1 h.1
          · rcases (edge_iff ne).1 h with h | h
            · exact absurd h.1 xv
            · exact absurd h.1 xu
  have su := D.d_add u
  have sv := D.d_add v
  have gu := d_sdiff_right vu
  have gv := d_sdiff_left vu
  have tu := three u
  have tv := three v
  by_cases c1 : 2 ≤ d A u ∧ 2 ≤ d B v
  · exact key A B D inv c1.1 c1.2
  by_cases c2 : 2 ≤ d B u ∧ 2 ≤ d A v
  · exact key B A D.symm (fun x hx xv y hy => (inv x hx xv y hy).symm) c2.1 c2.2
  by_cases rA : d A v ≤ 1 ∧ d A u ≤ 1 ∧ ¬ A.Reachable v u
  · exact ⟨_, _, D.put vu (lf_sup ne D.1 rA.1 rA.2.1 rA.2.2)⟩
  by_cases rB : d B v ≤ 1 ∧ d B u ≤ 1 ∧ ¬ B.Reachable v u
  · exact ⟨_, _, D.symm.put vu (lf_sup ne D.2.1 rB.1 rB.2.1 rB.2.2)⟩
  -- both colours join `v` to `u`
  have pA : A.Reachable v u → 1 ≤ d A v ∧ 1 ≤ d A u :=
    fun r => ⟨reach_pos ne r, reach_pos ne.symm r.symm⟩
  have pB : B.Reachable v u → 1 ≤ d B v ∧ 1 ≤ d B u :=
    fun r => ⟨reach_pos ne r, reach_pos ne.symm r.symm⟩
  have all : A.Reachable v u ∧ B.Reachable v u ∧ d A v = 1 ∧ d A u = 1 ∧ d B v = 1 ∧
      d B u = 1 := by
    by_cases a : A.Reachable v u <;> by_cases b : B.Reachable v u
    · have := pA a
      have := pB b
      exact ⟨a, b, by omega, by omega, by omega, by omega⟩
    · have := pA a
      exfalso
      simp only [b, not_false_eq_true, and_true] at rB
      omega
    · have := pB b
      exfalso
      simp only [a, not_false_eq_true, and_true] at rA
      omega
    · exfalso
      simp only [a, b, not_false_eq_true, and_true] at rA rB
      omega
  obtain ⟨jA, jB, Av, Au, Bv, Bu⟩ := all
  obtain ⟨x, ux⟩ := exists_adj (show 1 ≤ d A u by omega)
  have uxne := ux.ne
  have Gux : (G \ edge v u).Adj u x := (D.2.2.2 u x).2 (Or.inl ux)
  have xv : x ≠ v := by
    rintro rfl
    exact Gux.2 ((edge_iff ne).2 (Or.inr ⟨rfl, rfl⟩))
  have T := D.take ux
  rw [sdiff_right_comm] at T
  have ru := d_sdiff_left ux
  have rv := d_mono (sdiff_le : A \ edge u x ≤ A) v
  have hA : IsLinearForest (A \ edge u x ⊔ edge v u) := by
    refine lf_sup ne T.1 (by omega) (by omega) fun r => ?_
    have := reach_pos ne.symm r.symm
    omega
  have vu' : (G \ edge u x).Adj v u := by
    refine ⟨vu, fun h => ?_⟩
    rcases (edge_iff uxne).1 h with h | h
    · exact ne h.1
    · exact xv h.1.symm
  have P := T.put vu' hA
  have Ax : ¬ d A x ≤ 1 := fun h =>
    xv (ends D.1.2 (by omega) (by omega) h ne.symm uxne jA.symm ux.reachable).symm
  have sx := D.d_add x
  have gx := d_mono (sdiff_le : G \ edge v u ≤ G) x
  have tx := three x
  have hB : IsLinearForest (B ⊔ edge u x) :=
    lf_sup uxne D.2.1 (by omega) (by omega) fun r =>
      xv (ends D.2.1.2 (by omega) (by omega) (by omega) ne.symm uxne jB.symm r).symm
  exact ⟨_, _, P.symm.put Gux.1 hB⟩

theorem decompose (n : ℕ) : ∀ G : SimpleGraph V, G.edgeSet.ncard = n → (∀ x, d G x ≤ 3) →
    ∃ A B, Dec G A B := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G hn three
  by_cases h : ∃ v u, G.Adj v u
  · obtain ⟨v, u, vu⟩ := h
    have le : G \ edge v u ≤ G := sdiff_le
    have lt : G \ edge v u < G := lt_of_le_of_ne le fun e => by
      have : (G \ edge v u).Adj v u := e.symm ▸ vu
      exact this.2 ((edge_iff vu.ne).2 (Or.inl ⟨rfl, rfl⟩))
    obtain ⟨A, B, D⟩ := ih _ (hn ▸ Set.ncard_lt_ncard (edgeSet_strict_mono lt) (Set.toFinite _))
      (G \ edge v u) rfl fun x => (d_mono le x).trans (three x)
    refine fill G three _ {v} v u A B rfl vu rfl vu.ne.symm D ?_
    intro x hx xv
    exact absurd hx xv
  · have hb : IsLinearForest (⊥ : SimpleGraph V) := isLinearForest_bot
    refine ⟨⊥, ⊥, hb, hb, fun _ _ h => h.elim, fun x y => ?_⟩
    simp only [bot_adj, or_self, iff_false]
    exact fun a => h ⟨x, y, a⟩

end OMA.CubicLinearForests

open OMA.CubicLinearForests in
theorem omaChildProof0 :
    OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1_H2_R2.H1 := by
  intro V _ G cubic
  obtain ⟨A, B, hA, hB, dis, un⟩ := decompose _ G rfl fun x => (cubic x).le
  refine ⟨![A, B], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨hA, fun x y h => (un x y).2 (Or.inl h)⟩
    · exact ⟨hB, fun x y h => (un x y).2 (Or.inr h)⟩
  · intro x y
    rw [un x y]
    constructor
    · rintro (h | h)
      · refine ⟨0, h, fun i hi => ?_⟩
        fin_cases i
        · rfl
        · exact absurd hi (dis x y h)
      · refine ⟨1, h, fun i hi => ?_⟩
        fin_cases i
        · exact absurd h (dis x y hi)
        · rfl
    · rintro ⟨i, hi, -⟩
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi

end

section

/-!
Every finite 5-regular graph decomposes into three linear forests.

This is a known theorem: the case of degree five of the linear arboricity conjecture, due to
Enomoto and Peroche (The linear arboricity of some regular graphs, 1984).  The result is not new.
The proof below was written by AI models (GPT-6.3 Astra and Claude Opus 5.6).  No claim is made
that its method is new.

1. `independent_two`: let every degree be 3 or 4, and let some vertices of degree four be centres
   of disjoint stars with three leaves of degree three, such that any two adjacent vertices of
   degree four include one of these centres.  Then the graph is the union of two disjoint linear
   forests.  Remove the edges of a maximal family of stars that contains the given ones.  Split a
   vertex of degree four that is not a centre and has exactly two neighbours of degree three
   outside the stars into two copies.  Colour the edges alternately along trails.  Among the
   colourings with the properties listed in `Col`, one with the most joined pairs has no cycle in
   either colour.  Exchange the two colours in some components of the split graph, and put the
   stars back.
2. Cover the vertices by as few paths as possible, then with as few bad paths as possible.  A path
   is bad if it is a single vertex, or if it has at least three vertices and adjacent ends.  A bad
   path of such a cover fills a component of a 5-regular graph.
3. The paths are the first linear forest.  What is left has degrees 3 and 4, and (1), with one star
   for each bad path, gives the other two.
-/

namespace OMA.IndependentQ
open LinearArboricityConjecture SimpleGraph

variable {V : Type} [Fintype V]

/-- The number of neighbours. -/
noncomputable def d (F : SimpleGraph V) (x : V) : ℕ := (F.neighborSet x).ncard

/-- `G` is the edge-disjoint union of the linear forests `A` and `B`. -/
def Dec (G A B : SimpleGraph V) : Prop :=
  IsLinearForest A ∧ IsLinearForest B ∧ (∀ x y, A.Adj x y → ¬ B.Adj x y) ∧
    ∀ x y, G.Adj x y ↔ A.Adj x y ∨ B.Adj x y

theorem Dec.symm {G A B : SimpleGraph V} (h : Dec G A B) : Dec G B A :=
  ⟨h.2.1, h.1, fun x y b a => h.2.2.1 x y a b, fun x y => (h.2.2.2 x y).trans or_comm⟩

theorem d_mono {F K : SimpleGraph V} (h : F ≤ K) (x : V) : d F x ≤ d K x :=
  Set.ncard_le_ncard (fun _ hy => h hy) (Set.toFinite _)

theorem d_congr {F K : SimpleGraph V} {x : V} (h : ∀ y, F.Adj x y ↔ K.Adj x y) : d F x = d K x :=
  congrArg Set.ncard (Set.ext h)

theorem d_pos {F : SimpleGraph V} {x y : V} (h : F.Adj x y) : 1 ≤ d F x :=
  (Set.ncard_pos (Set.toFinite _)).2 ⟨y, h⟩

theorem exists_adj {F : SimpleGraph V} {x : V} (h : 1 ≤ d F x) : ∃ y, F.Adj x y :=
  (Set.ncard_pos (Set.toFinite _)).1 h

theorem eq_of_d_le_one {F : SimpleGraph V} {x a b : V} (h : d F x ≤ 1) (ha : F.Adj x a)
    (hb : F.Adj x b) : a = b :=
  (Set.ncard_le_one (Set.toFinite _)).1 h a ha b hb

theorem eq_of_d_le_two {F : SimpleGraph V} {x s a b : V} (h : d F x ≤ 2) (hs : F.Adj x s)
    (ha : F.Adj x a) (hb : F.Adj x b) (sa : a ≠ s) (sb : b ≠ s) : a = b := by
  classical
  by_contra ab
  have : ({s, a, b} : Set V).ncard ≤ d F x :=
    Set.ncard_le_ncard (by rintro _ (rfl | rfl | rfl) <;> assumption) (Set.toFinite _)
  rw [Set.ncard_eq_three.2 ⟨s, a, b, sa.symm, sb.symm, ab, rfl⟩] at this
  omega

theorem edge_iff {a b x y : V} (ab : a ≠ b) :
    (edge a b).Adj x y ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  rw [edge_adj]
  constructor
  · rintro ⟨h, -⟩; exact h
  · rintro h
    refine ⟨h, ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ab
    · exact ab.symm

theorem d_sup_le (F : SimpleGraph V) {a b : V} (ab : a ≠ b) (x : V) :
    d (F ⊔ edge a b) x ≤ d F x + 1 := by
  by_cases xa : x = a
  · subst xa
    refine (Set.ncard_le_ncard (t := insert b (F.neighborSet x)) ?_ (Set.toFinite _)).trans
      (Set.ncard_insert_le _ _)
    intro y hy
    rcases hy with h | h
    · exact Or.inr h
    · rcases (edge_iff ab).1 h with h | h
      · exact Or.inl h.2
      · exact absurd h.1 ab
  · refine (Set.ncard_le_ncard (t := insert a (F.neighborSet x)) ?_ (Set.toFinite _)).trans
      (Set.ncard_insert_le _ _)
    intro y hy
    rcases hy with h | h
    · exact Or.inr h
    · rcases (edge_iff ab).1 h with h | h
      · exact absurd h.1 xa
      · exact Or.inl h.2

theorem d_sup_of_ne (F : SimpleGraph V) {a b x : V} (ab : a ≠ b) (xa : x ≠ a) (xb : x ≠ b) :
    d (F ⊔ edge a b) x = d F x := by
  refine d_congr fun y => ?_
  rw [sup_adj, edge_iff ab]
  tauto

theorem d_sdiff_of_ne (F : SimpleGraph V) {a b x : V} (ab : a ≠ b) (xa : x ≠ a) (xb : x ≠ b) :
    d (F \ edge a b) x = d F x := by
  refine d_congr fun y => ?_
  rw [sdiff_adj, edge_iff ab]
  tauto

theorem d_sdiff_left {F : SimpleGraph V} {a b : V} (h : F.Adj a b) :
    d (F \ edge a b) a + 1 = d F a := by
  have e : (F \ edge a b).neighborSet a = F.neighborSet a \ {b} := by
    ext y
    change (F \ edge a b).Adj a y ↔ F.Adj a y ∧ ¬ y = b
    rw [sdiff_adj, edge_iff h.ne]
    have := h.ne
    tauto
  unfold d
  rw [e]
  exact Set.ncard_sdiff_singleton_add_one h (Set.toFinite _)

theorem edge_swap (a b : V) : edge a b = edge b a := by
  ext x y
  rw [edge_adj, edge_adj]
  tauto

theorem d_sdiff_right {F : SimpleGraph V} {a b : V} (h : F.Adj a b) :
    d (F \ edge a b) b + 1 = d F b := by
  rw [edge_swap]
  exact d_sdiff_left h.symm

theorem Dec.d_add {G A B : SimpleGraph V} (h : Dec G A B) (x : V) : d A x + d B x = d G x := by
  have e : G.neighborSet x = A.neighborSet x ∪ B.neighborSet x := Set.ext (h.2.2.2 x)
  unfold d
  rw [e, Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
  exact Set.disjoint_left.2 (h.2.2.1 x)

theorem lf_anti {F K : SimpleGraph V} (h : F ≤ K) (hK : IsLinearForest K) : IsLinearForest F :=
  ⟨hK.1.anti h, fun v => (d_mono h v).trans (hK.2 v)⟩

theorem lf_sup {F : SimpleGraph V} {a b : V} (ab : a ≠ b) (hF : IsLinearForest F)
    (ha : d F a ≤ 1) (hb : d F b ≤ 1) (hr : ¬ F.Reachable a b) :
    IsLinearForest (F ⊔ edge a b) := by
  refine ⟨hF.1.sup_edge_of_not_reachable hr, fun x => ?_⟩
  change d (F ⊔ edge a b) x ≤ 2
  by_cases xa : x = a
  · subst xa
    have := d_sup_le F ab x
    omega
  by_cases xb : x = b
  · subst xb
    have := d_sup_le F ab x
    omega
  rw [d_sup_of_ne F ab xa xb]
  exact hF.2 x

theorem reach_pos {F : SimpleGraph V} {a b : V} (ab : a ≠ b) (h : F.Reachable a b) :
    1 ≤ d F a := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => exact absurd rfl ab
  | cons h _ => exact d_pos h

/-- Put the missing edge into the first forest. -/
theorem Dec.put {G A B : SimpleGraph V} {a b : V} (h : Dec (G \ edge a b) A B) (ab : G.Adj a b)
    (hA : IsLinearForest (A ⊔ edge a b)) : Dec G (A ⊔ edge a b) B := by
  refine ⟨hA, h.2.1, ?_, ?_⟩
  · intro x y hx hy
    rcases hx with hx | hx
    · exact h.2.2.1 x y hx hy
    · exact ((h.2.2.2 x y).2 (Or.inr hy)).2 hx
  · intro x y
    have := h.2.2.2 x y
    rw [sdiff_adj] at this
    rw [sup_adj]
    have g : (edge a b).Adj x y → G.Adj x y := by
      rw [edge_iff ab.ne]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ab
      · exact ab.symm
    tauto

/-- Take an edge out of the first forest. -/
theorem Dec.take {G A B : SimpleGraph V} {a b : V} (h : Dec G A B) (ab : A.Adj a b) :
    Dec (G \ edge a b) (A \ edge a b) B := by
  refine ⟨lf_anti sdiff_le h.1, h.2.1, fun x y hx => h.2.2.1 x y hx.1, fun x y => ?_⟩
  have := h.2.2.2 x y
  rw [sdiff_adj, sdiff_adj]
  have g : (edge a b).Adj x y → ¬ B.Adj x y := by
    rw [edge_iff ab.ne]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact h.2.2.1 _ _ ab
    · exact h.2.2.1 _ _ ab.symm
  tauto

/-- Two paths that leave `w` without using its neighbour `s` and stop at vertices with at
most one neighbour stop at the same vertex. -/
theorem ends_aux {F : SimpleGraph V} (two : ∀ x, d F x ≤ 2) {w v : V} (p : F.Walk w v) :
    ∀ {x s : V} (q : F.Walk w x), p.IsPath → q.IsPath → F.Adj w s → s ∉ p.support →
      s ∉ q.support → d F v ≤ 1 → d F x ≤ 1 → v = x := by
  induction p with
  | nil =>
    intro x s q _ _ ws _ sq hv _
    cases q with
    | nil => rfl
    | cons h q =>
      refine absurd ?_ sq
      rw [eq_of_d_le_one hv ws h]
      simp
  | cons h p ih =>
    intro x s q hp hq ws sp sq hv hx
    cases q with
    | nil =>
      refine absurd ?_ sp
      rw [eq_of_d_le_one hx ws h]
      simp
    | cons h' q =>
      rw [Walk.cons_isPath_iff] at hp hq
      rw [Walk.support_cons, List.mem_cons, not_or] at sp sq
      have e := eq_of_d_le_two (two _) ws h h'
        (fun e => sp.2 (e ▸ p.start_mem_support)) (fun e => sq.2 (e ▸ q.start_mem_support))
      subst e
      exact ih q hp.1 hq.1 h.symm hp.2 hq.2 hv hx

/-- A component of a linear forest does not have three ends. -/
theorem ends {F : SimpleGraph V} (two : ∀ x, d F x ≤ 2) {u v x : V} (hu : d F u ≤ 1)
    (hv : d F v ≤ 1) (hx : d F x ≤ 1) (uv : u ≠ v) (ux : u ≠ x) (rv : F.Reachable u v)
    (rx : F.Reachable u x) : v = x := by
  obtain ⟨p, hp⟩ := rv.exists_isPath
  obtain ⟨q, hq⟩ := rx.exists_isPath
  cases p with
  | nil => exact absurd rfl uv
  | cons h p =>
    cases q with
    | nil => exact absurd rfl ux
    | cons h' q =>
      have e := eq_of_d_le_one hu h h'
      subst e
      rw [Walk.cons_isPath_iff] at hp hq
      exact ends_aux two p q hp.1 hq.1 h.symm hp.2 hq.2 hv hx

/-! ### Splitting a graph with even degrees -/

/-- Colour the edges of a walk alternately. -/
noncomputable def alt {G : SimpleGraph V} : ∀ {u v : V}, G.Walk u v → SimpleGraph V × SimpleGraph V
  | _, _, .nil => (⊥, ⊥)
  | _, _, .cons (u := u) (v := w) _ p => (edge u w ⊔ (alt p).2, (alt p).1)

theorem alt_adj {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (x y : V) :
    ((alt p).1.Adj x y ∨ (alt p).2.Adj x y) ↔ s(x, y) ∈ p.edges := by
  induction p with
  | nil => simp [alt]
  | cons h p ih =>
    rw [Walk.edges_cons, List.mem_cons, ← ih, Sym2.eq_iff, ← edge_iff h.ne]
    simp only [alt, sup_adj]
    tauto

theorem alt_disj {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (hp : p.IsTrail) :
    ∀ x y, (alt p).1.Adj x y → ¬ (alt p).2.Adj x y := by
  induction p with
  | nil => intro x y h; exact h.elim
  | cons h p ih =>
    rw [Walk.isTrail_cons] at hp
    intro x y h1 h2
    simp only [alt, sup_adj] at h1 h2
    rcases h1 with h1 | h1
    · refine hp.2 ?_
      have k := (alt_adj p x y).1 (Or.inl h2)
      rwa [Sym2.eq_iff.2 ((edge_iff h.ne).1 h1)] at k
    · exact ih hp.1 x y h2 h1

open Classical in
theorem d_new (K : SimpleGraph V) {a b : V} (ab : a ≠ b) (h : ¬ K.Adj a b) (x : V) :
    (d (edge a b ⊔ K) x : ℤ) = d K x + (if x = a then 1 else 0) + (if x = b then 1 else 0) := by
  have q : (edge a b ⊔ K) \ edge a b = K := by
    ext s t
    rw [sdiff_adj, sup_adj]
    have : K.Adj s t → ¬ (edge a b).Adj s t := by
      rw [edge_iff ab]
      rintro k (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact h k
      · exact h k.symm
    tauto
  have m : (edge a b ⊔ K).Adj a b := Or.inl ((edge_iff ab).2 (Or.inl ⟨rfl, rfl⟩))
  have l := d_sdiff_left m
  have r := d_sdiff_right m
  rw [q] at l r
  by_cases xa : x = a
  · subst xa
    rw [if_pos rfl, if_neg ab]
    omega
  by_cases xb : x = b
  · subst xb
    rw [if_neg xa, if_pos rfl]
    omega
  have o := d_sdiff_of_ne (edge a b ⊔ K) ab xa xb
  rw [q] at o
  rw [if_neg xa, if_neg xb]
  omega

open Classical in
theorem alt_count {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (hp : p.IsTrail) (x : V) :
    (d (alt p).1 x : ℤ) - d (alt p).2 x =
      (if x = u then 1 else 0) - (if x = v then 1 else 0) * (-1) ^ p.length := by
  induction p with
  | nil => simp [alt]
  | cons h p ih =>
    rw [Walk.isTrail_cons] at hp
    have i := ih hp.1
    have n := d_new (alt p).2 h.ne (fun k => hp.2 ((alt_adj p _ _).1 (Or.inr k))) x
    simp only [alt, Walk.length_cons, pow_succ]
    rw [n]
    linarith

/-- `G` is the edge-disjoint union of `A` and `B`. -/
def Par (G A B : SimpleGraph V) : Prop :=
  (∀ x y, A.Adj x y → ¬ B.Adj x y) ∧ ∀ x y, G.Adj x y ↔ A.Adj x y ∨ B.Adj x y

theorem Par.d_add {G A B : SimpleGraph V} (h : Par G A B) (x : V) : d A x + d B x = d G x := by
  have e : G.neighborSet x = A.neighborSet x ∪ B.neighborSet x := Set.ext (h.2 x)
  unfold d
  rw [e, Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
  exact Set.disjoint_left.2 (h.1 x)

/-- A graph with even degrees and at least one edge has a closed trail, not empty, that uses every
edge at each of its vertices. -/
theorem long_trail (G : SimpleGraph V) (ev : ∀ x, Even (d G x)) (ne : ∃ v u, G.Adj v u) :
    ∃ (u : V) (p : G.Walk u u), p.IsTrail ∧ p.edges ≠ [] ∧
      ∀ x ∈ p.support, ∀ y, G.Adj x y → s(x, y) ∈ p.edges := by
  classical
  let N : Set ℕ := {n | ∃ (u v : V) (p : G.Walk u v), p.IsTrail ∧ p.length = n}
  have bd : BddAbove N := by
    refine ⟨G.edgeFinset.card, ?_⟩
    rintro _ ⟨u, v, p, hp, rfl⟩
    exact hp.length_le_card_edgeFinset
  obtain ⟨a, b, ab⟩ := ne
  have one : 1 ∈ N := ⟨a, b, .cons ab .nil, by simp [Walk.isTrail_cons], rfl⟩
  obtain ⟨u, v, p, hp, hl⟩ := Nat.sSup_mem ⟨1, one⟩ bd
  have pos : 1 ≤ p.length := hl ▸ le_csSup bd one
  have mx : ∀ {s t : V} (q : G.Walk s t), q.IsTrail → q.length ≤ p.length :=
    fun q hq => hl ▸ le_csSup bd ⟨_, _, q, hq, rfl⟩
  -- a trail of this length uses every edge at its first vertex
  have full : ∀ {s t : V} (q : G.Walk s t), q.IsTrail → q.length = p.length →
      ∀ y, G.Adj s y → s(s, y) ∈ q.edges := by
    intro s t q hq hql y sy
    by_contra h
    have := mx (.cons sy.symm q) ((Walk.isTrail_cons _ _).2 ⟨hq, by rwa [Sym2.eq_swap]⟩)
    rw [Walk.length_cons] at this
    omega
  have uv : u = v := by
    by_contra uv
    have c := alt_count p hp u
    rw [if_pos rfl, if_neg uv] at c
    have s : d (alt p).1 u + d (alt p).2 u = d G u := by
      have e : G.neighborSet u = (alt p).1.neighborSet u ∪ (alt p).2.neighborSet u := by
        ext y
        refine Iff.trans ⟨fun h => full p hp rfl y h, fun h => p.adj_of_mem_edges h⟩
          (alt_adj p u y).symm
      unfold d
      rw [e, Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
      exact Set.disjoint_left.2 (alt_disj p hp u)
    obtain ⟨k, hk⟩ := ev u
    omega
  subst uv
  refine ⟨u, p, hp, ?_, ?_⟩
  · intro h
    have := p.length_edges
    rw [h] at this
    simp at this
    omega
  · intro x hx y xy
    have := full (p.rotate x hx) (hp.rotate hx) (p.length_rotate x hx) y xy
    exact (p.rotate_edges x hx).mem_iff.1 this

theorem reach_stay {G K : SimpleGraph V} (S : Set V) (cl : ∀ x y, G.Adj x y → (x ∈ S ↔ y ∈ S))
    (gk : ∀ x y, x ∉ S → G.Adj x y → K.Adj x y) {x y : V} (p : G.Walk x y) :
    (x ∈ S ↔ y ∈ S) ∧ (x ∉ S → K.Reachable x y) := by
  induction p with
  | nil => exact ⟨Iff.rfl, fun _ => Reachable.refl _⟩
  | cons h p ih =>
    have c := cl _ _ h
    exact ⟨c.trans ih.1, fun hx => (gk _ _ hx h).reachable.trans (ih.2 fun k => hx (c.2 k))⟩

/-- If all degrees are even and `T` meets the component of every closed walk of odd length, then the
edges can be coloured with two colours such that the unbalanced vertices lie in `T`, at most one in
each component. -/
theorem splitT (n : ℕ) : ∀ G : SimpleGraph V, G.edgeSet.ncard = n → (∀ x, Even (d G x)) →
    ∀ T : Set V, (∀ (u : V) (p : G.Walk u u), Odd p.length → ∃ w ∈ T, G.Reachable u w) →
    ∃ A B, Par G A B ∧ (∀ x, d A x ≠ d B x → x ∈ T) ∧
      (∀ x y, G.Reachable x y → d A x ≠ d B x → d A y ≠ d B y → x = y) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G hn ev T hT
  by_cases ne : ∃ v u, G.Adj v u
  swap
  · refine ⟨⊥, ⊥, ⟨fun _ _ h => h.elim, fun x y => ?_⟩, fun x h => absurd rfl h,
      fun x y _ h => absurd rfl h⟩
    simp only [bot_adj, or_self, iff_false]
    exact fun a => ne ⟨x, y, a⟩
  obtain ⟨u₀, p₀, hp₀, pne, all⟩ := long_trail G ev ne
  let S : Set V := {x | x ∈ p₀.support}
  have cl' : ∀ x y, G.Adj x y → x ∈ S → y ∈ S :=
    fun x y h hx => p₀.snd_mem_support_of_mem_edges (all x hx y h)
  have cl : ∀ x y, G.Adj x y → (x ∈ S ↔ y ∈ S) := fun x y h => ⟨cl' x y h, cl' y x h.symm⟩
  -- start the trail at a vertex of `T` if its length is odd
  obtain ⟨u, p, hp, pe, pT⟩ : ∃ (u : V) (p : G.Walk u u), p.IsTrail ∧
      (∀ e, e ∈ p.edges ↔ e ∈ p₀.edges) ∧ (Odd p.length → u ∈ T) := by
    classical
    by_cases o : Odd p₀.length
    · obtain ⟨w, wT, r⟩ := hT u₀ p₀ o
      obtain ⟨q⟩ := r
      have hw : w ∈ p₀.support :=
        (reach_stay (K := G) S cl (fun _ _ _ h => h) q).1.1 p₀.start_mem_support
      exact ⟨w, p₀.rotate w hw, hp₀.rotate hw, fun e => (p₀.rotate_edges w hw).mem_iff,
        fun _ => wT⟩
    · exact ⟨u₀, p₀, hp₀, fun _ => Iff.rfl, fun h => absurd h o⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (alt p).1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (alt p).2 := ⟨_, rfl⟩
  have PQ : ∀ x y, (P.Adj x y ∨ Q.Adj x y) ↔ s(x, y) ∈ p₀.edges := by
    intro x y
    rw [← pe]
    subst hP hQ
    exact alt_adj p x y
  have dis : ∀ x y, P.Adj x y → ¬ Q.Adj x y := by
    subst hP hQ; exact alt_disj p hp
  have im : ∀ x, d P x ≠ d Q x → x = u ∧ x ∈ T := by
    intro x hx
    have c := alt_count p hp x
    rw [← hP, ← hQ] at c
    by_cases xu : x = u
    · refine ⟨xu, ?_⟩
      rw [xu]
      apply pT
      by_contra o
      rw [Nat.not_odd_iff_even] at o
      rw [if_pos xu, o.neg_one_pow] at c
      omega
    · rw [if_neg xu] at c
      omega
  have sup : ∀ x y, (P.Adj x y ∨ Q.Adj x y) → x ∈ S :=
    fun x y h => p₀.fst_mem_support_of_mem_edges ((PQ x y).1 h)
  have leG : ∀ x y, (P.Adj x y ∨ Q.Adj x y) → G.Adj x y :=
    fun x y h => p₀.adj_of_mem_edges ((PQ x y).1 h)
  let K := G \ (P ⊔ Q)
  have KS : ∀ x y, K.Adj x y → x ∉ S := fun x y h hx => h.2 ((PQ x y).2 (all x hx y h.1))
  have gk : ∀ x y, x ∉ S → G.Adj x y → K.Adj x y := fun x y hx h => ⟨h, fun k => hx (sup x y k)⟩
  have lt : K < G := by
    refine lt_of_le_of_ne sdiff_le fun e => ?_
    obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ pne
    induction f using Sym2.ind with
    | _ x y =>
      have k : K.Adj x y := e.symm ▸ p₀.adj_of_mem_edges hf
      exact k.2 ((PQ x y).2 hf)
  have evK : ∀ x, Even (d K x) := by
    intro x
    by_cases hx : x ∈ S
    · have : d K x = 0 := by
        by_contra h
        obtain ⟨y, hy⟩ := exists_adj (Nat.one_le_iff_ne_zero.2 h)
        exact KS x y hy hx
      rw [this]
      exact Even.zero
    · have e : d K x = d G x := d_congr fun y => ⟨fun h => h.1, gk x y hx⟩
      rw [e]
      exact ev x
  have hTK : ∀ (v : V) (q : K.Walk v v), Odd q.length → ∃ w ∈ T, K.Reachable v w := by
    intro v q hq
    obtain ⟨w, wT, ⟨r⟩⟩ := hT v (q.mapLe lt.le) (by rwa [Walk.length_mapLe])
    refine ⟨w, wT, (reach_stay S cl gk r).2 ?_⟩
    cases q with
    | nil => exact absurd hq (by simp)
    | cons h _ => exact KS _ _ h
  obtain ⟨A, B, par, iT, iu⟩ :=
    ih _ (hn ▸ Set.ncard_lt_ncard (edgeSet_strict_mono lt) (Set.toFinite _)) K rfl evK T hTK
  have AS : ∀ x y, A.Adj x y → x ∉ S := fun x y h => KS x y ((par.2 x y).2 (Or.inl h))
  have BS : ∀ x y, B.Adj x y → x ∉ S := fun x y h => KS x y ((par.2 x y).2 (Or.inr h))
  have dAi : ∀ x ∈ S, d (P ⊔ A) x = d P x := fun x hx => d_congr fun y =>
    ⟨fun h => h.resolve_right fun k => AS x y k hx, Or.inl⟩
  have dBi : ∀ x ∈ S, d (Q ⊔ B) x = d Q x := fun x hx => d_congr fun y =>
    ⟨fun h => h.resolve_right fun k => BS x y k hx, Or.inl⟩
  have dAo : ∀ x ∉ S, d (P ⊔ A) x = d A x := fun x hx => d_congr fun y =>
    ⟨fun h => h.resolve_left fun k => hx (sup x y (Or.inl k)), Or.inr⟩
  have dBo : ∀ x ∉ S, d (Q ⊔ B) x = d B x := fun x hx => d_congr fun y =>
    ⟨fun h => h.resolve_left fun k => hx (sup x y (Or.inr k)), Or.inr⟩
  refine ⟨P ⊔ A, Q ⊔ B, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro x y (h | h) (k | k)
    · exact dis x y h k
    · exact BS x y k (sup x y (Or.inl h))
    · exact AS x y h (sup x y (Or.inr k))
    · exact par.1 x y h k
  · intro x y
    have k1 := par.2 x y
    have k2 := leG x y
    have k3 : K.Adj x y ↔ G.Adj x y ∧ ¬ (P.Adj x y ∨ Q.Adj x y) := Iff.rfl
    rw [sup_adj, sup_adj]
    tauto
  · intro x h
    by_cases hx : x ∈ S
    · rw [dAi x hx, dBi x hx] at h
      exact (im x h).2
    · rw [dAo x hx, dBo x hx] at h
      exact iT x h
  · rintro x y ⟨q⟩ h1 h2
    have r := reach_stay S cl gk q
    by_cases hx : x ∈ S
    · have hy := r.1.1 hx
      rw [dAi x hx, dBi x hx] at h1
      rw [dAi y hy, dBi y hy] at h2
      exact (im x h1).1.trans (im y h2).1.symm
    · have hy : y ∉ S := fun k => hx (r.1.2 k)
      rw [dAo x hx, dBo x hx] at h1
      rw [dAo y hy, dBo y hy] at h2
      exact iu x y (r.2 hx) h1 h2

omit [Fintype V] in
/-- A walk whose every step changes `c` has even length exactly when its ends agree. -/
theorem walk_parity {G : SimpleGraph V} (c : V → Prop) {u v : V} (p : G.Walk u v) :
    (∀ x y, G.Reachable u x → G.Adj x y → (c x ↔ ¬ c y)) → (Even p.length ↔ (c u ↔ c v)) := by
  induction p with
  | nil => intro _; simp
  | cons h p ih =>
    intro hc
    have i := ih fun x y r a => hc x y (h.reachable.trans r) a
    have j := hc _ _ (Reachable.refl _) h
    rw [Walk.length_cons, Nat.even_add_one, i]
    tauto

theorem two_le_d {F : SimpleGraph V} {v x y : V} (xy : x ≠ y) (hx : F.Adj v x)
    (hy : F.Adj v y) : 2 ≤ d F v := by
  by_contra h
  exact xy (eq_of_d_le_one (by omega) hx hy)

omit [Fintype V] in
theorem Par.symm {G A B : SimpleGraph V} (h : Par G A B) : Par G B A :=
  ⟨fun x y b a => h.1 x y a b, fun x y => (h.2 x y).trans or_comm⟩

omit [Fintype V] in
theorem Par.left {G A B : SimpleGraph V} (h : Par G A B) : A ≤ G :=
  fun x y a => (h.2 x y).2 (Or.inl a)

omit [Fintype V] in
theorem Par.right {G A B : SimpleGraph V} (h : Par G A B) : B ≤ G :=
  fun x y a => (h.2 x y).2 (Or.inr a)

/-- Every vertex of a cycle has two neighbours along the cycle. -/
theorem cycle_two {F : SimpleGraph V} {u : V} {c : F.Walk u u} (hc : c.IsCycle) {x : V}
    (hx : x ∈ c.support) : ∃ y z, y ≠ z ∧ s(x, y) ∈ c.edges ∧ s(x, z) ∈ c.edges := by
  have h := hc.ncard_neighborSet_toSubgraph_eq_two hx
  obtain ⟨y, z, yz, e⟩ := Set.ncard_eq_two.1 h
  have hy : y ∈ c.toSubgraph.neighborSet x := by rw [e]; simp
  have hz : z ∈ c.toSubgraph.neighborSet x := by rw [e]; simp
  exact ⟨y, z, yz, Walk.adj_toSubgraph_iff_mem_edges.1 hy, Walk.adj_toSubgraph_iff_mem_edges.1 hz⟩

/-- The number of ordered pairs of vertices that are joined by a walk. -/
noncomputable def rho (F : SimpleGraph V) : ℕ := {q : V × V | F.Reachable q.1 q.2}.ncard

theorem rho_lt {F : SimpleGraph V} {a b : V} (ab : a ≠ b) (h : ¬ F.Reachable a b) :
    rho F < rho (F ⊔ edge a b) := by
  refine Set.ncard_lt_ncard ⟨fun q (hq : F.Reachable _ _) => hq.mono le_sup_left, fun k => h ?_⟩
    (Set.toFinite _)
  have : (F ⊔ edge a b).Adj a b := Or.inr ((edge_iff ab).2 (Or.inl ⟨rfl, rfl⟩))
  exact k (show (a, b) ∈ {q : V × V | (F ⊔ edge a b).Reachable q.1 q.2} from this.reachable)

theorem rho_del {F : SimpleGraph V} {u a b : V} {c : F.Walk u u} (hc : c.IsCycle)
    (h : s(a, b) ∈ c.edges) : rho F ≤ rho (F \ edge a b) := by
  have ab := c.adj_of_mem_edges h
  have r : (F \ edge a b).Reachable a b := by
    by_contra k
    have br : F.IsBridge s(a, b) := by
      rw [isBridge_iff]
      intro r
      refine k (r.mono ?_)
      intro x y hxy
      rw [deleteEdges_adj] at hxy
      refine ⟨hxy.1, fun e => hxy.2 ?_⟩
      rw [Set.mem_singleton_iff, Sym2.eq_iff]
      exact (edge_iff ab.ne).1 e
    exact (isBridge_iff_forall_cycle_notMem ab).1 br c hc h
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro ⟨x, y⟩ ⟨p⟩
  change (F \ edge a b).Reachable x y
  change F.Walk x y at p
  induction p with
  | nil => exact Reachable.refl _
  | @cons x z y hxz _ ih =>
    refine Reachable.trans ?_ ih
    by_cases e : (edge a b).Adj x z
    · rcases (edge_iff ab.ne).1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact r
      · exact r.symm
    · exact Adj.reachable ⟨hxz, e⟩

/-! ### Stars and the two copies of a vertex -/

section Star
variable (G : SimpleGraph V) (f : V → Option V)

/-- The graph `G` without the edges of the stars. -/
def J : SimpleGraph V where
  Adj u v := G.Adj u v ∧ f u ≠ some v ∧ f v ≠ some u
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩

/-- `f x = some s` means that `x` is a leaf of the star with centre `s`: every leaf has degree
three, every centre has degree four and exactly three leaves, and leaves are adjacent to their
centre. -/
def Fam : Prop :=
  (∀ x s, f x = some s → d G x = 3 ∧ d G s = 4 ∧ G.Adj x s) ∧
    ∀ x s, f x = some s → {y | f y = some s}.ncard = 3

/-- A vertex of degree three that is not a leaf of a star. -/
def Big (x : V) : Prop := d G x = 3 ∧ f x = none

/-- A vertex of degree four that is not a centre and has exactly two `Big` neighbours. -/
def Two (s : V) : Prop :=
  d G s = 4 ∧ (∀ x, f x ≠ some s) ∧ {x | G.Adj s x ∧ Big G f x}.ncard = 2

open Classical in
/-- The copy of `u` that meets the edge `uv`. -/
noncomputable def side (u v : V) : Bool := decide (Two G f u ∧ ¬ Big G f v)

/-- The graph after splitting: a vertex with `Two` has its edges to `Big` vertices at one copy and
the others at the second copy; any other vertex has all its edges at one copy. -/
def Node : SimpleGraph (V × Bool) where
  Adj p q := (J G f).Adj p.1 q.1 ∧ p.2 = side G f p.1 q.1 ∧ q.2 = side G f q.1 p.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun p h => (J G f).loopless.irrefl p.1 h.1⟩

/-- The number of edges of `F` at a copy of `v`. -/
noncomputable def hd (F : SimpleGraph V) (v : V) (i : Bool) : ℕ :=
  {y | F.Adj v y ∧ side G f v y = i}.ncard

structure Cfg : Prop where
  deg : ∀ v, d G v = 3 ∨ d G v = 4
  ind : ∀ u v, G.Adj u v → d G u = 4 → d G v = 4 → (∃ x, f x = some u) ∨ ∃ x, f x = some v
  fam : Fam G f
  mx : ∀ s, d G s = 4 → (∀ x, f x ≠ some s) → {x | G.Adj s x ∧ Big G f x}.ncard ≤ 2

variable {G f}

theorem hd_congr {F K : SimpleGraph V} {v : V} (i : Bool) (h : ∀ y, F.Adj v y ↔ K.Adj v y) :
    hd G f F v i = hd G f K v i :=
  congrArg Set.ncard (Set.ext fun y => and_congr_left fun _ => h y)

theorem hd_add (F : SimpleGraph V) (v : V) :
    hd G f F v false + hd G f F v true = d F v := by
  have e : F.neighborSet v = {y | F.Adj v y ∧ side G f v y = false} ∪
      {y | F.Adj v y ∧ side G f v y = true} := by
    ext y
    change F.Adj v y ↔ (F.Adj v y ∧ _) ∨ (F.Adj v y ∧ _)
    cases side G f v y <;> simp
  unfold d hd
  rw [e, Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
  refine Set.disjoint_left.2 fun y h1 h2 => ?_
  have := h1.2.symm.trans h2.2
  simp at this

theorem hd_par {A B : SimpleGraph V} (h : Par (J G f) A B) (v : V) (i : Bool) :
    hd G f A v i + hd G f B v i = hd G f (J G f) v i := by
  have e : {y | (J G f).Adj v y ∧ side G f v y = i} = {y | A.Adj v y ∧ side G f v y = i} ∪
      {y | B.Adj v y ∧ side G f v y = i} := by
    ext y
    have := h.2 v y
    simp only [Set.mem_setOf_eq, Set.mem_union]
    tauto
  unfold hd
  rw [e, Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
  exact Set.disjoint_left.2 fun y h1 h2 => h.1 v y h1.1 h2.1

theorem side_not {u : V} (h : ¬ Two G f u) (v : V) : side G f u v = false := by
  simp [side, h]

theorem side_two {u : V} (h : Two G f u) (v : V) : side G f u v = false ↔ Big G f v := by
  simp [side, h]

theorem hd_not {v : V} (h : ¬ Two G f v) (F : SimpleGraph V) :
    hd G f F v false = d F v ∧ hd G f F v true = 0 := by
  have t : hd G f F v true = 0 := by
    unfold hd
    rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
    intro y hy
    have := (side_not h y).symm.trans hy.2
    simp at this
  have := hd_add (G := G) (f := f) F v
  omega

theorem not_two_of_three {v : V} (h : d G v = 3) : ¬ Two G f v := fun t => by
  have := t.1
  omega

variable (c : Cfg G f)
include c

theorem Cfg.leaf_not {x s : V} (h : f x = some s) (y : V) : f y ≠ some x := fun k => by
  have h1 := (c.fam.1 x s h).1
  have h2 := (c.fam.1 y x k).2.1
  omega

theorem Cfg.dJ_leaf {x s : V} (h : f x = some s) : d (J G f) x = 2 := by
  have l := c.fam.1 x s h
  have e : (J G f).neighborSet x = G.neighborSet x \ {s} := by
    ext y
    change G.Adj x y ∧ f x ≠ some y ∧ f y ≠ some x ↔ G.Adj x y ∧ ¬ y = s
    have := c.leaf_not h y
    rw [h, ne_eq, Option.some_inj]
    tauto
  have := Set.ncard_sdiff_singleton_add_one (show s ∈ G.neighborSet x from l.2.2) (Set.toFinite _)
  have l1 := l.1
  unfold d at l1 ⊢
  rw [e]
  omega

theorem Cfg.dJ_big {x : V} (h : Big G f x) : d (J G f) x = 3 := by
  rw [← h.1]
  refine d_congr fun y => ⟨fun k => k.1, fun k => ⟨k, ?_, fun e => ?_⟩⟩
  · rw [h.2]; simp
  · have := (c.fam.1 y x e).2.1
    have := h.1
    omega

theorem Cfg.centre_none {s : V} (h : d G s = 4) : f s = none := by
  cases k : f s with
  | none => rfl
  | some t =>
    have := (c.fam.1 s t k).1
    omega

theorem Cfg.dJ_cen {x s : V} (h : f x = some s) : d (J G f) s = 1 := by
  have l := c.fam.1 x s h
  have e : (J G f).neighborSet s = G.neighborSet s \ {y | f y = some s} := by
    ext y
    change G.Adj s y ∧ f s ≠ some y ∧ f y ≠ some s ↔ G.Adj s y ∧ ¬ f y = some s
    rw [c.centre_none l.2.1]
    simp
  have sub : {y | f y = some s} ⊆ G.neighborSet s := fun y hy => (c.fam.1 y s hy).2.2.symm
  have := Set.ncard_sdiff_add_ncard_of_subset sub (Set.toFinite _)
  have h3 := c.fam.2 x s h
  have l1 := l.2.1
  unfold d at l1 ⊢
  rw [e]
  omega

theorem Cfg.J_free {s : V} (h : d G s = 4) (hf : ∀ x, f x ≠ some s) (y : V) :
    (J G f).Adj s y ↔ G.Adj s y := by
  change G.Adj s y ∧ _ ∧ _ ↔ _
  rw [c.centre_none h]
  have := hf y
  simp [this]

theorem Cfg.dJ_free {s : V} (h : d G s = 4) (hf : ∀ x, f x ≠ some s) : d (J G f) s = 4 := by
  rw [← h]
  exact d_congr (c.J_free h hf)

theorem Cfg.hd_two {s : V} (h : Two G f s) :
    hd G f (J G f) s false = 2 ∧ hd G f (J G f) s true = 2 := by
  have a : hd G f (J G f) s false = 2 := by
    rw [← h.2.2]
    refine congrArg Set.ncard (Set.ext fun y => ?_)
    simp only [Set.mem_setOf_eq]
    rw [side_two h, c.J_free h.1 h.2.1]
  have b := hd_add (G := G) (f := f) (J G f) s
  rw [c.dJ_free h.1 h.2.1] at b
  omega

theorem Cfg.cases (v : V) : (∃ s, f v = some s) ∨ Big G f v ∨ (∃ x, f x = some v) ∨
    (d G v = 4 ∧ ∀ x, f x ≠ some v) := by
  by_cases h1 : ∃ s, f v = some s
  · exact Or.inl h1
  by_cases h2 : ∃ x, f x = some v
  · exact Or.inr (Or.inr (Or.inl h2))
  have n : f v = none := by
    cases k : f v with
    | none => rfl
    | some t => exact absurd ⟨t, k⟩ h1
  rcases c.deg v with h | h
  · exact Or.inr (Or.inl ⟨h, n⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨h, fun x hx => h2 ⟨x, hx⟩⟩))

omit c
end Star

/-! ### Admissible colourings -/

section Colour
variable (G : SimpleGraph V) (f : V → Option V)

/-- A copy of even degree at which the numbers of `A`-edges and `B`-edges differ. -/
def Exc (A B : SimpleGraph V) (p : V × Bool) : Prop :=
  Even (hd G f (J G f) p.1 p.2) ∧ hd G f A p.1 p.2 ≠ hd G f B p.1 p.2

structure Col (A B : SimpleGraph V) : Prop where
  par : Par (J G f) A B
  odd : ∀ v i, Odd (hd G f (J G f) v i) →
    hd G f A v i ≤ hd G f B v i + 1 ∧ hd G f B v i ≤ hd G f A v i + 1
  lf : ∀ p, Exc G f A B p → (∃ s, f p.1 = some s) ∧ ∃ y t, f y = some t ∧ (J G f).Adj p.1 y
  uniq : ∀ p q, (Node G f).Reachable p q → Exc G f A B p → Exc G f A B q → p = q
  far : ∀ p q, (Node G f).Reachable p q → Exc G f A B p → Even (hd G f (J G f) q.1 q.2)

variable {G f}

theorem Exc.symm {A B : SimpleGraph V} {p : V × Bool} (h : Exc G f A B p) : Exc G f B A p :=
  ⟨h.1, h.2.symm⟩

theorem Col.symm {A B : SimpleGraph V} (h : Col G f A B) : Col G f B A :=
  ⟨h.par.symm, fun v i o => (h.odd v i o).symm, fun p e => h.lf p e.symm,
    fun p q r e k => h.uniq p q r e.symm k.symm, fun p q r e => h.far p q r e.symm⟩

variable (c : Cfg G f)
include c

theorem Col.free {A B : SimpleGraph V} (h : Col G f A B) {s : V} (hs : d G s = 4) (i : Bool) :
    ¬ Exc G f A B (s, i) := fun e => by
  obtain ⟨t, ht⟩ := (h.lf _ e).1
  have := c.centre_none hs
  rw [this] at ht
  simp at ht

theorem Col.le_two {A B : SimpleGraph V} (h : Col G f A B) (v : V) : d A v ≤ 2 := by
  have a := h.par.d_add v
  rcases c.cases v with ⟨s, hs⟩ | hb | ⟨x, hx⟩ | ⟨h4, hf⟩
  · have := c.dJ_leaf hs
    omega
  · have j := c.dJ_big hb
    have n := not_two_of_three (f := f) hb.1
    have o := h.odd v false (by rw [(hd_not n _).1, j]; decide)
    rw [(hd_not n _).1, (hd_not n _).1] at o
    omega
  · have := c.dJ_cen hx
    omega
  · have ev : ∀ i, Even (hd G f (J G f) v i) → hd G f A v i = hd G f B v i := fun i e => by
      by_contra k
      exact h.free c h4 i ⟨e, k⟩
    have sA := hd_add (G := G) (f := f) A v
    by_cases t : Two G f v
    · have k := c.hd_two t
      have p1 := hd_par h.par v false
      have p2 := hd_par h.par v true
      have e1 := ev false (by rw [k.1]; decide)
      have e2 := ev true (by rw [k.2]; decide)
      omega
    · have j := c.dJ_free h4 hf
      have e1 := ev false (by rw [(hd_not t _).1, j]; decide)
      rw [(hd_not t _).1, (hd_not t _).1] at e1
      omega

/-- A set in which every vertex has two `A`-neighbours inside the set consists of `Big` vertices. -/
theorem Col.block {A B : SimpleGraph V} (h : Col G f A B) (U : Set V)
    (hU : ∀ v ∈ U, ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ A.Adj v x ∧ A.Adj v y) : ∀ v ∈ U, Big G f v := by
  have leafExc : ∀ v ∈ U, ∀ s, f v = some s → Exc G f A B (v, false) := by
    intro v hv s hs
    obtain ⟨x, _, y, _, xy, vx, vy⟩ := hU v hv
    have t := two_le_d xy vx vy
    have j := c.dJ_leaf hs
    have a := h.par.d_add v
    have n := not_two_of_three (f := f) (c.fam.1 v s hs).1
    refine ⟨?_, ?_⟩
    · change Even (hd G f (J G f) v false)
      rw [(hd_not n _).1, j]; decide
    · change hd G f A v false ≠ hd G f B v false
      rw [(hd_not n _).1, (hd_not n _).1]
      omega
  have noLeaf : ∀ v ∈ U, ∀ s, f v ≠ some s := by
    intro v hv s hs
    have e := leafExc v hv s hs
    obtain ⟨-, z, t, hz, vz⟩ := h.lf _ e
    change (J G f).Adj v z at vz
    have zU : z ∈ U := by
      obtain ⟨x, hx, y, hy, xy, vx, vy⟩ := hU v hv
      by_contra k
      exact xy (eq_of_d_le_two (c.dJ_leaf hs).le vz (h.par.left vx) (h.par.left vy)
        (fun e => k (e ▸ hx)) (fun e => k (e ▸ hy)))
    have e' := leafExc z zU t hz
    have n1 := not_two_of_three (f := f) (c.fam.1 v s hs).1
    have n2 := not_two_of_three (f := f) (c.fam.1 z t hz).1
    have a : (Node G f).Adj (v, false) (z, false) := ⟨vz, (side_not n1 _).symm, (side_not n2 _).symm⟩
    have := h.uniq _ _ a.reachable e e'
    exact vz.ne (congrArg Prod.fst this)
  intro v hv
  rcases c.cases v with ⟨s, hs⟩ | hb | ⟨x, hx⟩ | ⟨h4, hf⟩
  · exact absurd hs (noLeaf v hv s)
  · exact hb
  · exfalso
    obtain ⟨x', _, y, _, xy, vx, vy⟩ := hU v hv
    have := two_le_d xy vx vy
    have := h.par.d_add v
    have := c.dJ_cen hx
    omega
  · exfalso
    obtain ⟨x, hx, y, hy, xy, vx, vy⟩ := hU v hv
    have big : ∀ z ∈ U, A.Adj v z → Big G f z := by
      intro z hz vz
      have g : G.Adj v z := (h.par.left vz).1
      rcases c.deg z with k | k
      · refine ⟨k, ?_⟩
        cases e : f z with
        | none => rfl
        | some t => exact absurd e (noLeaf z hz t)
      · exfalso
        rcases c.ind v z g h4 k with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact hf t ht
        · obtain ⟨p, _, q, _, pq, zp, zq⟩ := hU z hz
          have := two_le_d pq zp zq
          have := h.par.d_add z
          have := c.dJ_cen ht
          omega
    have bx := big x hx vx
    have by' := big y hy vy
    have two : 2 ≤ {x | G.Adj v x ∧ Big G f x}.ncard := by
      rw [← Set.ncard_pair xy]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro z (rfl | rfl)
      · exact ⟨(h.par.left vx).1, bx⟩
      · exact ⟨(h.par.left vy).1, by'⟩
    have t : Two G f v := ⟨h4, hf, le_antisymm (c.mx v h4 hf) two⟩
    have k := c.hd_two t
    have p1 := hd_par h.par v false
    have e1 : hd G f A v false = hd G f B v false := by
      by_contra e
      exact h.free c h4 false ⟨by change Even (hd G f (J G f) v false); rw [k.1]; decide, e⟩
    have : 2 ≤ hd G f A v false := by
      rw [← Set.ncard_pair xy]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro z (rfl | rfl)
      · exact ⟨vx, (side_two t _).2 bx⟩
      · exact ⟨vy, (side_two t _).2 by'⟩
    omega

theorem Col.cycle_big {A B : SimpleGraph V} (h : Col G f A B) {u : V} {w : A.Walk u u}
    (hw : w.IsCycle) : ∀ x ∈ w.support, Big G f x := by
  refine h.block c {x | x ∈ w.support} fun v hv => ?_
  obtain ⟨y, z, yz, hy, hz⟩ := cycle_two hw hv
  exact ⟨y, w.snd_mem_support_of_mem_edges hy, z, w.snd_mem_support_of_mem_edges hz, yz,
    w.adj_of_mem_edges hy, w.adj_of_mem_edges hz⟩

/-- An edge of `A` between two `Big` vertices of `A`-degree at least two can move to `B`. -/
theorem Col.move {A B : SimpleGraph V} (h : Col G f A B) {v x : V} (bv : Big G f v)
    (bx : Big G f x) (vx : A.Adj v x) (dv : 2 ≤ d A v) (dx : 2 ≤ d A x) :
    Col G f (A \ edge v x) (B ⊔ edge v x) := by
  have ne := vx.ne
  have par : Par (J G f) (A \ edge v x) (B ⊔ edge v x) := by
    refine ⟨fun s t h1 h2 => ?_, fun s t => ?_⟩
    · rcases h2 with h2 | h2
      · exact h.par.1 s t h1.1 h2
      · exact h1.2 h2
    · have := h.par.2 s t
      have k : (edge v x).Adj s t → A.Adj s t := by
        rw [edge_iff ne]
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact vx
        · exact vx.symm
      rw [sdiff_adj, sup_adj]
      tauto
  have oA : ∀ w i, w ≠ v → w ≠ x → hd G f (A \ edge v x) w i = hd G f A w i := by
    intro w i wv wx
    refine hd_congr i fun y => ?_
    rw [sdiff_adj, edge_iff ne]
    tauto
  have oB : ∀ w i, w ≠ v → w ≠ x → hd G f (B ⊔ edge v x) w i = hd G f B w i := by
    intro w i wv wx
    refine hd_congr i fun y => ?_
    rw [sup_adj, edge_iff ne]
    tauto
  have e1 := d_sdiff_left vx
  have e2 := d_sdiff_right vx
  -- the two ends stay balanced
  have at' : ∀ w, Big G f w → 2 ≤ d A w → d (A \ edge v x) w + 1 = d A w →
      hd G f (A \ edge v x) w false = 1 ∧ hd G f (B ⊔ edge v x) w false = 2 ∧
      hd G f (A \ edge v x) w true = 0 ∧ hd G f (B ⊔ edge v x) w true = 0 := by
    intro w bw dw e
    have n := not_two_of_three (f := f) bw.1
    have := h.le_two c w
    have p := par.d_add w
    have := c.dJ_big bw
    rw [(hd_not n _).1, (hd_not n _).1, (hd_not n _).2, (hd_not n _).2]
    omega
  have av := at' v bv dv e1
  have ax := at' x bx dx e2
  have ex : ∀ p, Exc G f (A \ edge v x) (B ⊔ edge v x) p → Exc G f A B p := by
    rintro ⟨w, i⟩ ⟨h1, h2⟩
    change Even (hd G f (J G f) w i) at h1
    change hd G f (A \ edge v x) w i ≠ hd G f (B ⊔ edge v x) w i at h2
    have bad : ∀ w, Big G f w → (hd G f (A \ edge v x) w false = 1 ∧
        hd G f (B ⊔ edge v x) w false = 2 ∧ hd G f (A \ edge v x) w true = 0 ∧
        hd G f (B ⊔ edge v x) w true = 0) → Even (hd G f (J G f) w i) →
        hd G f (A \ edge v x) w i ≠ hd G f (B ⊔ edge v x) w i → False := by
      intro w bw aw h1 h2
      cases i with
      | false =>
        rw [(hd_not (not_two_of_three (f := f) bw.1) _).1, c.dJ_big bw] at h1
        exact absurd h1 (by decide)
      | true => exact h2 (aw.2.2.1.trans aw.2.2.2.symm)
    by_cases wv : w = v
    · subst wv
      exact (bad w bv av h1 h2).elim
    by_cases wx : w = x
    · subst wx
      exact (bad w bx ax h1 h2).elim
    rw [oA w i wv wx, oB w i wv wx] at h2
    exact ⟨h1, h2⟩
  refine ⟨par, ?_, fun p e => h.lf p (ex p e), fun p q r e k => h.uniq p q r (ex p e) (ex q k),
    fun p q r e => h.far p q r (ex p e)⟩
  intro w i o
  by_cases wv : w = v
  · subst wv
    cases i <;> omega
  by_cases wx : w = x
  · subst wx
    cases i <;> omega
  rw [oA w i wv wx, oB w i wv wx]
  exact h.odd w i o

/-- If no admissible colouring has more joined pairs, then `A` has no cycle. -/
theorem Col.acyclic {A B : SimpleGraph V} (h : Col G f A B)
    (mx : ∀ A' B', Col G f A' B' → rho A' + rho B' ≤ rho A + rho B) : A.IsAcyclic := by
  intro u w hw
  have big := h.cycle_big c hw
  have deg : ∀ x ∈ w.support, 2 ≤ d A x := by
    intro x hx
    obtain ⟨y, z, yz, hy, hz⟩ := cycle_two hw hx
    exact two_le_d yz (w.adj_of_mem_edges hy) (w.adj_of_mem_edges hz)
  have dB : ∀ x ∈ w.support, d B x ≤ 1 := by
    intro x hx
    have := deg x hx
    have := h.par.d_add x
    have := c.dJ_big (big x hx)
    omega
  have hu := w.start_mem_support
  obtain ⟨y, z, yz, hy, hz⟩ := cycle_two hw hu
  have joined : ∀ y, s(u, y) ∈ w.edges → B.Reachable u y := by
    intro y hy
    have sy := w.snd_mem_support_of_mem_edges hy
    have a := w.adj_of_mem_edges hy
    by_contra k
    have m := mx _ _ (h.move c (big u hu) (big y sy) a (deg u hu) (deg y sy))
    have r1 := rho_del hw hy
    have r2 := rho_lt a.ne k
    omega
  have sy := w.snd_mem_support_of_mem_edges hy
  have sz := w.snd_mem_support_of_mem_edges hz
  exact yz (ends (h.symm.le_two c) (dB u hu) (dB y sy) (dB z sz) (w.adj_of_mem_edges hy).ne
    (w.adj_of_mem_edges hz).ne (joined y hy) (joined z hz))

theorem Col.exists_acyclic (ex : ∃ A B, Col G f A B) :
    ∃ A B, Col G f A B ∧ A.IsAcyclic ∧ B.IsAcyclic := by
  classical
  obtain ⟨A₀, B₀, h₀⟩ := ex
  obtain ⟨⟨A, B⟩, h, mx⟩ := Set.exists_max_image
    {q : SimpleGraph V × SimpleGraph V | Col G f q.1 q.2} (fun q => rho q.1 + rho q.2)
    (Set.toFinite _) ⟨(A₀, B₀), h₀⟩
  refine ⟨A, B, h, h.acyclic c fun A' B' h' => mx (A', B') h', h.symm.acyclic c fun A' B' h' => ?_⟩
  have := mx (B', A') h'.symm
  change rho B' + rho A' ≤ rho A + rho B at this
  change rho A' + rho B' ≤ rho B + rho A
  omega

omit c

/-- Exchange the colours on a closed set of copies. -/
def swap (Z : Set (V × Bool)) (A B : SimpleGraph V) (hA : A ≤ J G f) (hB : B ≤ J G f)
    (cl : ∀ p q, (Node G f).Adj p q → p ∈ Z → q ∈ Z) : SimpleGraph V where
  Adj u v := (A.Adj u v ∧ (u, side G f u v) ∉ Z) ∨ (B.Adj u v ∧ (u, side G f u v) ∈ Z)
  symm := ⟨fun u v h => by
    rcases h with ⟨h, k⟩ | ⟨h, k⟩
    · exact Or.inl ⟨h.symm, fun m => k (cl (v, side G f v u) (u, side G f u v)
        ⟨hA h.symm, rfl, rfl⟩ m)⟩
    · exact Or.inr ⟨h.symm, cl (u, side G f u v) (v, side G f v u) ⟨hB h, rfl, rfl⟩ k⟩⟩
  loopless := ⟨fun v h => by
    rcases h with ⟨h, _⟩ | ⟨h, _⟩
    · exact A.loopless.irrefl v h
    · exact B.loopless.irrefl v h⟩

open Classical in
theorem hd_swap {Z : Set (V × Bool)} {A B : SimpleGraph V} {hA : A ≤ J G f} {hB : B ≤ J G f}
    {cl : ∀ p q, (Node G f).Adj p q → p ∈ Z → q ∈ Z} (v : V) (i : Bool) :
    hd G f (swap Z A B hA hB cl) v i = if (v, i) ∈ Z then hd G f B v i else hd G f A v i := by
  by_cases h : (v, i) ∈ Z
  · rw [if_pos h]
    refine congrArg Set.ncard (Set.ext fun y => ?_)
    change ((_ ∧ _) ∨ (_ ∧ _)) ∧ _ ↔ _ ∧ _
    constructor
    · rintro ⟨h1 | h1, rfl⟩
      · exact absurd h h1.2
      · exact ⟨h1.1, rfl⟩
    · rintro ⟨h1, rfl⟩
      exact ⟨Or.inr ⟨h1, h⟩, rfl⟩
  · rw [if_neg h]
    refine congrArg Set.ncard (Set.ext fun y => ?_)
    change ((_ ∧ _) ∨ (_ ∧ _)) ∧ _ ↔ _ ∧ _
    constructor
    · rintro ⟨h1 | h1, rfl⟩
      · exact ⟨h1.1, rfl⟩
      · exact absurd h1.2 h
    · rintro ⟨h1, rfl⟩
      exact ⟨Or.inl ⟨h1, h⟩, rfl⟩

theorem Col.swap {Z : Set (V × Bool)} {A B : SimpleGraph V} (h : Col G f A B)
    (cl : ∀ p q, (Node G f).Adj p q → p ∈ Z → q ∈ Z) :
    Col G f (IndependentQ.swap Z A B h.par.left h.par.right cl)
      (IndependentQ.swap Z B A h.par.right h.par.left cl) := by
  have ex : ∀ p, Exc G f (IndependentQ.swap Z A B h.par.left h.par.right cl)
      (IndependentQ.swap Z B A h.par.right h.par.left cl) p → Exc G f A B p := by
    rintro ⟨v, i⟩ ⟨h1, h2⟩
    refine ⟨h1, fun k => h2 ?_⟩
    change hd G f A v i = hd G f B v i at k
    change hd G f _ v i = hd G f _ v i
    rw [hd_swap, hd_swap, k]
  refine ⟨⟨?_, ?_⟩, ?_, fun p e => h.lf p (ex p e), fun p q r e k => h.uniq p q r (ex p e) (ex q k),
    fun p q r e => h.far p q r (ex p e)⟩
  · rintro x y (⟨h1, h2⟩ | ⟨h1, h2⟩) (⟨k1, k2⟩ | ⟨k1, k2⟩)
    · exact h.par.1 x y h1 k1
    · exact h2 k2
    · exact k2 h2
    · exact h.par.1 x y k1 h1
  · intro x y
    have := h.par.2 x y
    change _ ↔ ((_ ∧ _) ∨ (_ ∧ _)) ∨ ((_ ∧ _) ∨ (_ ∧ _))
    tauto
  · intro v i o
    have := h.odd v i o
    rw [hd_swap, hd_swap]
    split_ifs <;> omega

include c in
theorem Col.swap_acyclic {Z : Set (V × Bool)} {A B : SimpleGraph V} (h : Col G f A B)
    (cl : ∀ p q, (Node G f).Adj p q → p ∈ Z → q ∈ Z)
    (ev : ∀ p ∈ Z, Even (hd G f (J G f) p.1 p.2)) (hA : A.IsAcyclic) :
    (IndependentQ.swap Z A B h.par.left h.par.right cl).IsAcyclic := by
  intro u w hw
  have big := (h.swap cl).cycle_big c hw
  have t : ∀ e ∈ w.edges, e ∈ A.edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have bx := big x (w.fst_mem_support_of_mem_edges he)
      have n := not_two_of_three (f := f) bx.1
      rcases w.adj_of_mem_edges he with k | k
      · exact k.1
      · have := ev _ k.2
        change Even (hd G f (J G f) x (side G f x y)) at this
        rw [side_not n, (hd_not n _).1, c.dJ_big bx] at this
        exact absurd this (by decide)
  exact hA (w.transfer A t) (hw.transfer t)

end Colour

/-! ### Existence of an admissible colouring -/

section Exist
variable (G : SimpleGraph V) (f : V → Option V)

/-- The split graph with one more vertex, joined to the copies of odd degree. -/
def Ext : SimpleGraph (Option (V × Bool)) where
  Adj a b := match a, b with
    | none, none => False
    | none, some p => Odd (hd G f (J G f) p.1 p.2)
    | some p, none => Odd (hd G f (J G f) p.1 p.2)
    | some p, some q => (Node G f).Adj p q
  symm := ⟨fun a b h => by
    cases a <;> cases b
    · exact h
    · exact h
    · exact h
    · exact Adj.symm (G := Node G f) h⟩
  loopless := ⟨fun a h => by
    cases a
    · exact h
    · exact (Node G f).loopless.irrefl _ h⟩

/-- The graph on `V` read off from a subgraph of the extended graph. -/
def down (F : SimpleGraph (Option (V × Bool))) : SimpleGraph V where
  Adj u v := u ≠ v ∧ F.Adj (some (u, side G f u v)) (some (v, side G f v u))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {G f}

open Classical in
theorem d_ext {F : SimpleGraph (Option (V × Bool))} (hF : F ≤ Ext G f) (p : V × Bool) :
    d F (some p) = hd G f (down G f F) p.1 p.2 + if F.Adj (some p) none then 1 else 0 := by
  let g : V → Option (V × Bool) := fun y => some (y, side G f y p.1)
  have ig : Function.Injective g := fun x y h => by
    have := Option.some_inj.1 h
    exact congrArg Prod.fst this
  have e1 : g '' {y | (down G f F).Adj p.1 y ∧ side G f p.1 y = p.2} =
      {q | F.Adj (some p) q ∧ q ≠ none} := by
    ext q
    constructor
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
      refine ⟨?_, by simp [g]⟩
      have := h1.2
      rw [h2] at this
      exact this
    · rintro ⟨h1, h2⟩
      cases q with
      | none => exact absurd rfl h2
      | some q =>
        obtain ⟨a1, a2, a3⟩ : (Node G f).Adj p q := hF h1
        have k : g q.1 = some q := by
          change some (q.1, side G f q.1 p.1) = some q
          rw [← a3]
        refine ⟨q.1, ⟨⟨a1.ne, ?_⟩, a2.symm⟩, k⟩
        rw [← a2, ← a3]
        exact h1
  have e2 : F.neighborSet (some p) = {q | F.Adj (some p) q ∧ q ≠ none} ∪
      {q | F.Adj (some p) none ∧ q = none} := by
    ext q
    change F.Adj (some p) q ↔ (F.Adj (some p) q ∧ q ≠ none) ∨ (F.Adj (some p) none ∧ q = none)
    by_cases h : q = none
    · subst h; simp
    · simp [h]
  have dis : Disjoint {q | F.Adj (some p) q ∧ q ≠ none} {q | F.Adj (some p) none ∧ q = none} :=
    Set.disjoint_left.2 fun q h1 h2 => h1.2 h2.2
  unfold d hd
  rw [e2, Set.ncard_union_eq dis (Set.toFinite _) (Set.toFinite _), ← e1,
    Set.ncard_image_of_injective _ ig]
  congr 1
  by_cases h : F.Adj (some p) none
  · simp [h]
  · simp [h]

theorem down_ext : ∀ u v, (down G f (Ext G f)).Adj u v ↔ (J G f).Adj u v := fun u v =>
  ⟨fun h => h.2.1, fun h => ⟨h.ne, h, rfl, rfl⟩⟩

theorem even_some (p : V × Bool) : Even (d (Ext G f) (some p)) := by
  classical
  rw [d_ext le_rfl, hd_congr p.2 (down_ext p.1)]
  by_cases h : Odd (hd G f (J G f) p.1 p.2)
  · rw [if_pos (show (Ext G f).Adj (some p) none from h)]
    exact h.add_odd odd_one
  · rw [if_neg (show ¬ (Ext G f).Adj (some p) none from h), add_zero]
    exact Nat.not_odd_iff_even.1 h

theorem d_node (p : V × Bool) : d (Node G f) p = hd G f (J G f) p.1 p.2 := by
  have ig : Function.Injective fun y : V => (y, side G f y p.1) :=
    fun x y h => congrArg Prod.fst h
  unfold d hd
  rw [← Set.ncard_image_of_injective _ ig]
  refine congrArg Set.ncard (Set.ext fun q => ?_)
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨q.1, ⟨h1, h2.symm⟩, Prod.ext rfl h3.symm⟩
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, h2.symm, rfl⟩

theorem even_none : Even (d (Ext G f) none) := by
  classical
  have h := (Node G f).even_card_odd_degree_vertices
  have e : (Ext G f).neighborSet none =
      some '' ((Finset.univ.filter fun p => Odd ((Node G f).degree p) : Finset (V × Bool)) :
        Set (V × Bool)) := by
    ext q
    cases q with
    | none =>
      constructor
      · intro h; exact h.elim
      · rintro ⟨p, _, h⟩; simp at h
    | some p =>
      have k : (Node G f).degree p = hd G f (J G f) p.1 p.2 := by
        rw [← d_node]
        unfold d
        rw [Set.ncard_eq_toFinset_card', ← (Node G f).neighborFinset_def,
          (Node G f).card_neighborFinset_eq_degree]
      constructor
      · intro h
        refine ⟨p, ?_, rfl⟩
        rw [Finset.mem_coe, Finset.mem_filter, k]
        exact ⟨Finset.mem_univ _, h⟩
      · rintro ⟨q, hq, h⟩
        obtain rfl := Option.some_inj.1 h
        rw [Finset.mem_coe, Finset.mem_filter, k] at hq
        exact hq.2
  unfold d
  rw [e, Set.ncard_image_of_injective _ (Option.some_injective _), Set.ncard_coe_finset]
  exact h

theorem Cfg.exists_col (c : Cfg G f) : ∃ A B, Col G f A B := by
  classical
  let T : Set (Option (V × Bool)) := {o | o = none ∨ (¬ (Ext G f).Reachable o none ∧
    ∃ p, o = some p ∧ (∃ s, f p.1 = some s) ∧ ∃ y t, f y = some t ∧ (J G f).Adj p.1 y)}
  have hT : ∀ (u : Option (V × Bool)) (p : (Ext G f).Walk u u), Odd p.length →
      ∃ w ∈ T, (Ext G f).Reachable u w := by
    intro u w ho
    by_contra no
    have nn : ¬ (Ext G f).Reachable u none := fun r => no ⟨none, Or.inl rfl, r⟩
    let cl : Option (V × Bool) → Prop := fun o => ∃ p s, o = some p ∧ f p.1 = some s
    have key := (walk_parity cl w ?_).2 Iff.rfl
    · exact (Nat.not_even_iff_odd.2 ho) key
    intro x y rx xy
    have ry : (Ext G f).Reachable u y := rx.trans xy.reachable
    cases x with
    | none => exact absurd rx nn
    | some p =>
    cases y with
    | none => exact absurd ry nn
    | some q =>
    have pq : (Node G f).Adj p q := xy
    have ev : ∀ p, (Ext G f).Reachable u (some p) → ¬ Odd (hd G f (J G f) p.1 p.2) := by
      intro p r o
      have a : (Ext G f).Adj (some p) none := o
      exact nn (r.trans a.reachable)
    have four : ∀ p q, (Ext G f).Reachable u (some p) → (Node G f).Adj p q → ¬ cl (some p) →
        d G p.1 = 4 := by
      intro p q r a nc
      rcases c.deg p.1 with h3 | h4
      · exfalso
        have n := not_two_of_three (f := f) h3
        have b : Big G f p.1 := by
          refine ⟨h3, ?_⟩
          cases e : f p.1 with
          | none => rfl
          | some s => exact absurd ⟨p, s, rfl, e⟩ nc
        have o := ev p r
        rw [a.2.1, side_not n, (hd_not n _).1, c.dJ_big b] at o
        exact o (by decide)
      · exact h4
    constructor
    · rintro ⟨p', s, e, hs⟩ ⟨q', t, e', ht⟩
      obtain rfl := Option.some_inj.1 e
      obtain rfl := Option.some_inj.1 e'
      exact no ⟨some p, Or.inr ⟨fun r => nn (rx.trans r), p, rfl, ⟨s, hs⟩, q.1, t, ht, pq.1⟩, rx⟩
    · intro nq
      by_contra np
      have cen : ∀ p q, (Ext G f).Reachable u (some p) → (Node G f).Adj p q →
          ¬ ∃ x, f x = some p.1 := by
        rintro p q r a ⟨x, hx⟩
        have n : ¬ Two G f p.1 := fun t => t.2.1 x hx
        have o := ev p r
        rw [a.2.1, side_not n, (hd_not n _).1, c.dJ_cen hx] at o
        exact o (by decide)
      rcases c.ind p.1 q.1 pq.1.1 (four p q rx pq np) (four q p ry pq.symm nq) with k | k
      · exact cen p q rx pq k
      · exact cen q p ry pq.symm k
  have evE : ∀ x, Even (d (Ext G f) x) := fun x => by
    cases x with
    | none => exact even_none
    | some p => exact even_some p
  obtain ⟨P, Q, par, inT, un⟩ := splitT _ (Ext G f) rfl evE T hT
  have hP := par.left
  have hQ := par.right
  have parJ : Par (J G f) (down G f P) (down G f Q) := by
    refine ⟨fun x y h1 h2 => par.1 _ _ h1.2 h2.2, fun x y => ?_⟩
    rw [← down_ext]
    have := par.2 (some (x, side G f x y)) (some (y, side G f y x))
    change (x ≠ y ∧ _) ↔ (x ≠ y ∧ _) ∨ (x ≠ y ∧ _)
    tauto
  have dP := d_ext hP
  have dQ := d_ext hQ
  -- an even copy that is unbalanced comes from `T`
  have ex : ∀ p, Exc G f (down G f P) (down G f Q) p → d P (some p) ≠ d Q (some p) := by
    intro p h
    have o : ¬ (Ext G f).Adj (some p) none := fun k => (Nat.not_odd_iff_even.2 h.1) k
    rw [dP, dQ, if_neg fun k => o (hP k), if_neg fun k => o (hQ k)]
    exact h.2
  have lift : ∀ {p q}, (Node G f).Reachable p q → (Ext G f).Reachable (some p) (some q) := by
    rintro p q ⟨w⟩
    exact ⟨w.map (⟨some, fun h => h⟩ : Node G f →g Ext G f)⟩
  have exT : ∀ p, Exc G f (down G f P) (down G f Q) p → ¬ (Ext G f).Reachable (some p) none ∧
      (∃ s, f p.1 = some s) ∧ ∃ y t, f y = some t ∧ (J G f).Adj p.1 y := by
    intro p h
    rcases inT _ (ex p h) with k | ⟨k1, q, k2, k3⟩
    · simp at k
    · obtain rfl := Option.some_inj.1 k2
      exact ⟨k1, k3⟩
  refine ⟨down G f P, down G f Q, parJ, ?_, fun p h => (exT p h).2, ?_, ?_⟩
  · intro v i o
    have a : (Ext G f).Adj (some (v, i)) none := o
    have b : d P (some (v, i)) = d Q (some (v, i)) := by
      by_contra k
      rcases inT _ k with k | ⟨k1, _⟩
      · simp at k
      · exact k1 a.reachable
    rw [dP, dQ] at b
    change hd G f _ v i + _ = hd G f _ v i + _ at b
    split_ifs at b <;> omega
  · intro p q r h1 h2
    exact Option.some_inj.1 (un _ _ (lift r) (ex p h1) (ex q h2))
  · intro p q r h
    by_contra o
    rw [Nat.not_even_iff_odd] at o
    have a : (Ext G f).Adj (some q) none := o
    exact (exT p h).1 ((lift r).trans a.reachable)

end Exist

/-! ### Choosing the stars, and putting them back -/

theorem exists_cfg (G : SimpleGraph V) (deg : ∀ v, d G v = 3 ∨ d G v = 4)
    (f₀ : V → Option V) (hf₀ : Fam G f₀)
    (ind : ∀ u v, G.Adj u v → d G u = 4 → d G v = 4 →
      (∃ x, f₀ x = some u) ∨ ∃ x, f₀ x = some v) : ∃ f, Cfg G f := by
  classical
  obtain ⟨f, hf, mx⟩ := Set.exists_max_image {f : V → Option V | Fam G f ∧ ∀ x s, f₀ x = some s → f x = some s}
    (fun f => {x | f x ≠ none}.ncard) (Set.toFinite _)
    ⟨f₀, hf₀, fun _ _ h => h⟩
  obtain ⟨hf, ext⟩ := hf
  refine ⟨f, deg, fun u v a hu hv => (ind u v a hu hv).imp (fun ⟨x, hx⟩ => ⟨x, ext x u hx⟩)
    fun ⟨x, hx⟩ => ⟨x, ext x v hx⟩, hf, fun s hs free => ?_⟩
  by_contra big
  obtain ⟨t, ht, t3⟩ := Set.exists_subset_card_eq
    (show 3 ≤ {x | G.Adj s x ∧ Big G f x}.ncard by omega)
  let g : V → Option V := fun x => if x ∈ t then some s else f x
  have gt : ∀ x ∈ t, g x = some s := fun x hx => if_pos hx
  have gn : ∀ x ∉ t, g x = f x := fun x hx => if_neg hx
  have gs : ∀ x, g x = some s → x ∈ t := fun x hx => by
    by_contra k
    rw [gn x k] at hx
    exact free x hx
  have go : ∀ r, r ≠ s → ∀ x, g x = some r ↔ f x = some r := by
    intro r hr x
    by_cases k : x ∈ t
    · rw [gt x k, (ht k).2.2]
      simp [hr.symm]
    · rw [gn x k]
  have hg : Fam G g := by
    constructor
    · intro x r h
      by_cases k : r = s
      · subst k
        have m := ht (gs x h)
        exact ⟨m.2.1, hs, m.1.symm⟩
      · exact hf.1 x r ((go r k x).1 h)
    · intro x r h
      by_cases k : r = s
      · subst k
        rw [← t3]
        exact congrArg Set.ncard (Set.ext fun y => ⟨gs y, gt y⟩)
      · have := hf.2 x r ((go r k x).1 h)
        rw [← this]
        exact congrArg Set.ncard (Set.ext fun y => go r k y)
  have lt : {x | f x ≠ none}.ncard < {x | g x ≠ none}.ncard := by
    refine Set.ncard_lt_ncard ⟨fun x hx => ?_, fun k => ?_⟩ (Set.toFinite _)
    · by_cases m : x ∈ t
      · change g x ≠ none
        rw [gt x m]; simp
      · change g x ≠ none
        rw [gn x m]; exact hx
    · obtain ⟨x, hx⟩ : t.Nonempty := by
        rw [← Set.ncard_pos (Set.toFinite _)]
        omega
      have : f x ≠ none := k (show g x ≠ none by rw [gt x hx]; simp)
      exact this (ht hx).2.2
  refine absurd (mx g ⟨hg, fun x r h => ?_⟩) (not_le.2 lt)
  have k := ext x r h
  exact (go r (fun e => free x (e ▸ k)) x).2 k

/-- Conditions on the degrees of the three leaves `a`, `b`, `c` of a star.  They are used when the
centre has one `A`-edge and no `B`-edge; see `serve_star`. -/
def Side (A B : SimpleGraph V) (a b c : V) : Prop :=
  (d A a = 1 ∧ d B a = 1 ∧ d A b = 1 ∧ d B b = 1 ∧ d A c = 1 ∧ d B c = 1) ∨
  (d B a = 0 ∧ d A b = 1 ∧ d B b = 1 ∧ d A c = 1 ∧ d B c = 1) ∨
  (d B a = 0 ∧ d A b = 0 ∧ d B c ≤ 1)

def Ready (f : V → Option V) (A B : SimpleGraph V) (s : V) : Prop :=
  ∃ a b c, (∀ x, f x = some s ↔ x = a ∨ x = b ∨ x = c) ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ((d A s = 1 ∧ d B s = 0 ∧ Side A B a b c) ∨ (d B s = 1 ∧ d A s = 0 ∧ Side B A a b c))

theorem Dec.add {K A B : SimpleGraph V} {a b : V} (h : Dec K A B) (ab : a ≠ b)
    (n : ¬ K.Adj a b) (hA : IsLinearForest (A ⊔ edge a b)) :
    Dec (K ⊔ edge a b) (A ⊔ edge a b) B := by
  have o : ∀ x y, (edge a b).Adj x y → ¬ K.Adj x y := by
    intro x y
    rw [edge_iff ab]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact n
    · exact fun k => n k.symm
  refine ⟨hA, h.2.1, fun x y h1 h2 => ?_, fun x y => ?_⟩
  · rcases h1 with h1 | h1
    · exact h.2.2.1 x y h1 h2
    · exact o x y h1 ((h.2.2.2 x y).2 (Or.inr h2))
  · have := h.2.2.2 x y
    rw [sup_adj, sup_adj]
    tauto

omit [Fintype V] in
theorem reach_closed {F : SimpleGraph V} (S : V → Prop) (cl : ∀ x y, F.Adj x y → S x → S y)
    {x y : V} (r : F.Reachable x y) (hx : S x) : S y := by
  obtain ⟨p⟩ := r
  induction p with
  | nil => exact hx
  | cons h _ ih => exact ih (cl _ _ h hx)

/-- Put back three edges at `s`: `y` in the first forest, `z₁` and `z₂` in the second. -/
theorem serve {K A B : SimpleGraph V} {s y z₁ z₂ : V} (h : Dec K A B) (sy : s ≠ y)
    (s1 : s ≠ z₁) (s2 : s ≠ z₂) (y1 : y ≠ z₁) (y2 : y ≠ z₂) (z12 : z₁ ≠ z₂)
    (ny : ¬ K.Adj s y) (n1 : ¬ K.Adj s z₁) (n2 : ¬ K.Adj s z₂)
    (As : d A s = 1) (Bs : d B s = 0) (Ay : d A y ≤ 1) (B1 : d B z₁ ≤ 1) (B2 : d B z₂ ≤ 1)
    (ry : ¬ A.Reachable s y) (rz : ¬ B.Reachable z₁ z₂) :
    ∃ A' B', Dec (K ⊔ edge s y ⊔ edge s z₁ ⊔ edge s z₂) A' B' ∧
      ∀ v, v ≠ s → v ≠ y → v ≠ z₁ → v ≠ z₂ → d A' v = d A v ∧ d B' v = d B v := by
  have e1 := h.add sy ny (lf_sup sy h.1 (by omega) Ay ry)
  have m1 : ¬ (K ⊔ edge s y).Adj s z₁ := by
    rintro (k | k)
    · exact n1 k
    · rcases (edge_iff sy).1 k with k | k
      · exact y1 k.2.symm
      · exact sy k.1
  have l1 : IsLinearForest (B ⊔ edge s z₁) := lf_sup s1 h.2.1 (by omega) B1 fun r => by
    have := reach_pos s1 r
    omega
  have e2 := (e1.symm.add s1 m1 l1)
  have m2 : ¬ (K ⊔ edge s y ⊔ edge s z₁).Adj s z₂ := by
    rintro ((k | k) | k)
    · exact n2 k
    · rcases (edge_iff sy).1 k with k | k
      · exact y2 k.2.symm
      · exact sy k.1
    · rcases (edge_iff s1).1 k with k | k
      · exact z12 k.2.symm
      · exact s1 k.1
  have noB : ∀ x, ¬ B.Adj s x := fun x k => by
    have := d_pos k
    omega
  have l2 : IsLinearForest (B ⊔ edge s z₁ ⊔ edge s z₂) := by
    refine lf_sup s2 l1 ?_ ?_ fun r => ?_
    · have := d_sup_le B s1 s
      omega
    · rw [d_sup_of_ne B s1 s2.symm z12.symm]
      exact B2
    · have := reach_closed (fun v => v = s ∨ B.Reachable z₁ v) ?_ r (Or.inl rfl)
      · rcases this with k | k
        · exact s2 k.symm
        · exact rz k
      · rintro x v (k | k) hx
        · rcases hx with rfl | hx
          · exact absurd k (noB v)
          · exact Or.inr (hx.trans k.reachable)
        · rcases (edge_iff s1).1 k with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · exact Or.inr (Reachable.refl _)
          · exact Or.inl rfl
  have e3 := (e2.add s2 m2 l2).symm
  refine ⟨_, _, e3, fun v vs vy v1 v2 => ⟨?_, ?_⟩⟩
  · exact d_sup_of_ne A sy vs vy
  · rw [d_sup_of_ne _ s2 vs v2, d_sup_of_ne _ s1 vs v1]

/-- Put back a star whose leaves satisfy `Side`. -/
theorem serve_star {K A B : SimpleGraph V} {s a b c : V} (h : Dec K A B) (sa : s ≠ a)
    (sb : s ≠ b) (sc : s ≠ c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (na : ¬ K.Adj s a) (nb : ¬ K.Adj s b) (nc : ¬ K.Adj s c)
    (As : d A s = 1) (Bs : d B s = 0) (sd : Side A B a b c) :
    ∃ A' B', Dec (K ⊔ edge s a ⊔ edge s b ⊔ edge s c) A' B' ∧
      ∀ v, v ≠ s → v ≠ a → v ≠ b → v ≠ c → d A' v = d A v ∧ d B' v = d B v := by
  have perm : ∀ y z₁ z₂, K ⊔ edge s y ⊔ edge s z₁ ⊔ edge s z₂ = K ⊔ edge s a ⊔ edge s b ⊔ edge s c →
      (∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ y ∧ v ≠ z₁ ∧ v ≠ z₂) →
      s ≠ y → s ≠ z₁ → s ≠ z₂ → y ≠ z₁ → y ≠ z₂ → z₁ ≠ z₂ →
      ¬ K.Adj s y → ¬ K.Adj s z₁ → ¬ K.Adj s z₂ →
      d A y ≤ 1 → d B z₁ ≤ 1 → d B z₂ ≤ 1 → ¬ A.Reachable s y → ¬ B.Reachable z₁ z₂ →
      ∃ A' B', Dec (K ⊔ edge s a ⊔ edge s b ⊔ edge s c) A' B' ∧
        ∀ v, v ≠ s → v ≠ a → v ≠ b → v ≠ c → d A' v = d A v ∧ d B' v = d B v := by
    intro y z₁ z₂ e ne sy s1 s2 y1 y2 z12 ny n1 n2 Ay B1 B2 ry rz
    obtain ⟨A', B', h1, h2⟩ := serve h sy s1 s2 y1 y2 z12 ny n1 n2 As Bs Ay B1 B2 ry rz
    refine ⟨A', B', e ▸ h1, fun v vs va vb vc => ?_⟩
    obtain ⟨k1, k2, k3⟩ := ne v va vb vc
    exact h2 v vs k1 k2 k3
  have pa := perm a b c rfl (fun v h1 h2 h3 => ⟨h1, h2, h3⟩) sa sb sc ab ac bc na nb nc
  have pb := perm b a c (by ac_rfl) (fun v h1 h2 h3 => ⟨h2, h1, h3⟩) sb sa sc ab.symm bc ac nb na nc
  have pc := perm c a b (by ac_rfl) (fun v h1 h2 h3 => ⟨h3, h1, h2⟩) sc sa sb ac.symm bc.symm ab
    nc na nb
  -- `rA`: of two vertices of `A`-degree at most one, other than `s`, at most one is reachable
  -- from `s` in `A`.  `rB`: of three vertices of `B`-degree at most one, no one reaches both others.
  have rA : ∀ x y, s ≠ x → s ≠ y → x ≠ y → d A x ≤ 1 → d A y ≤ 1 → A.Reachable s x →
      ¬ A.Reachable s y := fun x y sx sy xy hx hy r1 r2 =>
    xy (ends h.1.2 As.le hx hy sx sy r1 r2)
  have rB : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → d B x ≤ 1 → d B y ≤ 1 → d B z ≤ 1 →
      B.Reachable x y → ¬ B.Reachable x z := fun x y z xy xz yz hx hy hz r1 r2 =>
    yz (ends h.2.1.2 hx hy hz xy xz r1 r2)
  have iso : ∀ x y, x ≠ y → d B x = 0 → ¬ B.Reachable x y := fun x y xy hx r => by
    have := reach_pos xy r
    omega
  rcases sd with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h2, h3, h4, h5, h6⟩ | ⟨h2, h3, h6⟩
  · by_cases ra : A.Reachable s a
    · have rb := rA a b sa sb ab h1.le h3.le ra
      have rc := rA a c sa sc ac h1.le h5.le ra
      by_cases k : B.Reachable a c
      · exact pc h5.le h2.le h4.le rc
          (rB a c b ac ab bc.symm h2.le h6.le h4.le k)
      · exact pb h3.le h2.le h6.le rb k
    · by_cases k : B.Reachable b c
      · have k1 := rB b c a bc ab.symm ac.symm h4.le h6.le h2.le k
        have k2 := rB c b a bc.symm ac.symm ab.symm h6.le h4.le h2.le k.symm
        by_cases rb : A.Reachable s b
        · exact pc h5.le h2.le h4.le (rA b c sb sc bc h3.le h5.le rb) fun r => k1 r.symm
        · exact pb h3.le h2.le h6.le rb fun r => k2 r.symm
      · exact pa h1.le h4.le h6.le ra k
  · by_cases rb : A.Reachable s b
    · exact pc h5.le (by omega) h4.le (rA b c sb sc bc h3.le h5.le rb) (iso a b ab h2)
    · exact pb h3.le (by omega) h6.le rb (iso a c ac h2)
  · refine pb (by omega) (by omega) h6 (fun r => ?_) (iso a c ac h2)
    have := reach_pos sb.symm r.symm
    omega

theorem J_add {G : SimpleGraph V} {f g : V → Option V} {s a b c : V} (ga : G.Adj a s)
    (gb : G.Adj b s) (gc : G.Adj c s) (fib : ∀ x, f x = some s ↔ x = a ∨ x = b ∨ x = c)
    (ns : f s = none) (gf : ∀ x r, g x = some r ↔ f x = some r ∧ r ≠ s) :
    J G f ⊔ edge s a ⊔ edge s b ⊔ edge s c = J G g := by
  ext u v
  rw [sup_adj, sup_adj, sup_adj, edge_iff ga.ne.symm, edge_iff gb.ne.symm,
    edge_iff gc.ne.symm]
  change ((( G.Adj u v ∧ f u ≠ some v ∧ f v ≠ some u) ∨ _) ∨ _) ∨ _ ↔
    G.Adj u v ∧ g u ≠ some v ∧ g v ≠ some u
  rw [ne_eq (g u), ne_eq (g v), gf, gf]
  have k1 := fib u
  have k2 := fib v
  constructor
  · rintro (((⟨h1, h2, h3⟩ | h) | h) | h)
    · exact ⟨h1, fun k => h2 k.1, fun k => h3 k.1⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨ga.symm, fun k => by simp [ns] at k, fun k => k.2 rfl⟩
      · exact ⟨ga, fun k => k.2 rfl, fun k => by simp [ns] at k⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨gb.symm, fun k => by simp [ns] at k, fun k => k.2 rfl⟩
      · exact ⟨gb, fun k => k.2 rfl, fun k => by simp [ns] at k⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨gc.symm, fun k => by simp [ns] at k, fun k => k.2 rfl⟩
      · exact ⟨gc, fun k => k.2 rfl, fun k => by simp [ns] at k⟩
  · rintro ⟨h1, h2, h3⟩
    by_cases p : f u = some v
    · have e : v = s := by
        by_contra e
        exact h2 ⟨p, e⟩
      subst e
      rcases k1.1 p with rfl | rfl | rfl
      · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      · exact Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    by_cases q : f v = some u
    · have e : u = s := by
        by_contra e
        exact h3 ⟨q, e⟩
      subst e
      rcases k2.1 q with rfl | rfl | rfl
      · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    exact Or.inl (Or.inl (Or.inl ⟨h1, p, q⟩))

/-- Put back all stars, if each of them is `Ready`. -/
theorem serve_all (G : SimpleGraph V) (n : ℕ) : ∀ f : V → Option V, {x | f x ≠ none}.ncard = n →
    (∀ x s, f x = some s → d G x = 3 ∧ d G s = 4 ∧ G.Adj x s) →
    ∀ A B, Dec (J G f) A B → (∀ x s, f x = some s → Ready f A B s) → ∃ A' B', Dec G A' B' := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f hn fam A B D rd
  by_cases em : ∀ x, f x = none
  · refine ⟨A, B, ?_⟩
    have : J G f = G := by
      ext u v
      change G.Adj u v ∧ _ ∧ _ ↔ _
      simp [em]
    exact this ▸ D
  push_neg at em
  obtain ⟨x₀, hx₀⟩ := em
  obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 hx₀
  obtain ⟨a, b, c, fib, ab, ac, bc, sd⟩ := rd x₀ s hs
  have fa := (fib a).2 (Or.inl rfl)
  have fb := (fib b).2 (Or.inr (Or.inl rfl))
  have fc := (fib c).2 (Or.inr (Or.inr rfl))
  have ns : f s = none := by
    cases k : f s with
    | none => rfl
    | some t =>
      have := (fam s t k).1
      have := (fam a s fa).2.1
      omega
  let g : V → Option V := fun x => if f x = some s then none else f x
  have g1 : ∀ x, f x = some s → g x = none := fun x h => if_pos h
  have g2 : ∀ x, f x ≠ some s → g x = f x := fun x h => if_neg h
  have gf : ∀ x r, g x = some r ↔ f x = some r ∧ r ≠ s := by
    intro x r
    by_cases h : f x = some s
    · rw [g1 x h, h]
      constructor
      · intro k; simp at k
      · rintro ⟨k1, k2⟩
        exact absurd (Option.some_inj.1 k1).symm k2
    · rw [g2 x h]
      refine ⟨fun k => ⟨k, fun e => h (e ▸ k)⟩, fun k => k.1⟩
  have ga := fam a s fa
  have gb := fam b s fb
  have gc := fam c s fc
  have eJ := J_add ga.2.2 gb.2.2 gc.2.2 fib ns gf
  have no : ∀ x, f x = some s → ¬ (J G f).Adj s x := fun x h k => k.2.2 h
  obtain ⟨A', B', D', same⟩ : ∃ A' B', Dec (J G g) A' B' ∧
      ∀ v, v ≠ s → v ≠ a → v ≠ b → v ≠ c → d A' v = d A v ∧ d B' v = d B v := by
    rw [← eJ]
    rcases sd with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact serve_star D ga.2.2.ne.symm gb.2.2.ne.symm gc.2.2.ne.symm ab ac bc (no a fa) (no b fb)
        (no c fc) h1 h2 h3
    · obtain ⟨B', A', k1, k2⟩ := serve_star D.symm ga.2.2.ne.symm gb.2.2.ne.symm gc.2.2.ne.symm
        ab ac bc (no a fa) (no b fb) (no c fc) h1 h2 h3
      exact ⟨A', B', k1.symm, fun v h1 h2 h3 h4 => (k2 v h1 h2 h3 h4).symm⟩
  have lt : {x | g x ≠ none}.ncard < n := by
    rw [← hn]
    refine Set.ncard_lt_ncard ⟨fun x hx => ?_, fun k => ?_⟩ (Set.toFinite _)
    · by_cases h : f x = some s
      · exact absurd (g1 x h) hx
      · change f x ≠ none
        rw [← g2 x h]; exact hx
    · exact k (show f a ≠ none by rw [fa]; simp) (g1 a fa)
  refine ih _ lt g rfl (fun x r h => fam x r ((gf x r).1 h).1) A' B' D' fun x r h => ?_
  obtain ⟨fr, rs⟩ := (gf x r).1 h
  obtain ⟨a', b', c', fib', n1, n2, n3, sd'⟩ := rd x r fr
  have keep : ∀ v, f v = some r → d A' v = d A v ∧ d B' v = d B v := by
    intro v hv
    have ne : ∀ w, f w = some s → v ≠ w := by
      rintro w hw rfl
      exact rs (Option.some_inj.1 (hv.symm.trans hw))
    refine same v ?_ (ne a fa) (ne b fb) (ne c fc)
    rintro rfl
    rw [ns] at hv
    simp at hv
  have keepr : d A' r = d A r ∧ d B' r = d B r := by
    have nr : ∀ w, f w = some s → r ≠ w := by
      rintro w hw rfl
      have := (fam r s hw).1
      have := (fam x r fr).2.1
      omega
    exact same r rs (nr a fa) (nr b fb) (nr c fc)
  refine ⟨a', b', c', fun y => ?_, n1, n2, n3, ?_⟩
  · rw [gf, ← fib' y]
    exact ⟨fun k => k.1, fun k => ⟨k, rs⟩⟩
  · have ka := keep a' ((fib' a').2 (Or.inl rfl))
    have kb := keep b' ((fib' b').2 (Or.inr (Or.inl rfl)))
    have kc := keep c' ((fib' c').2 (Or.inr (Or.inr rfl)))
    unfold Side at sd' ⊢
    rw [ka.1, ka.2, kb.1, kb.2, kc.1, kc.2, keepr.1, keepr.2]
    exact sd'

/-- Which colour the unbalanced leaves of a star should have twice. -/
theorem demand (E : V → Prop) {a b c : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ g : V → Prop, ∀ A B : SimpleGraph V,
      (∀ x, x = a ∨ x = b ∨ x = c → (E x → (g x → d B x = 0) ∧ (¬ g x → d A x = 0)) ∧
        (¬ E x → d A x = 1 ∧ d B x = 1) ∧ d A x + d B x = 2) →
      Side A B a b c ∨ Side A B b a c ∨ Side A B c a b ∨ Side A B a c b ∨ Side A B b c a := by
  classical
  by_cases ha : E a
  · by_cases hb : E b
    · refine ⟨fun x => x ≠ b, fun A B h => Or.inl (Or.inr (Or.inr ?_))⟩
      have h1 := (h a (Or.inl rfl)).1 ha
      have h2 := (h b (Or.inr (Or.inl rfl))).1 hb
      have h3 := h c (Or.inr (Or.inr rfl))
      refine ⟨h1.1 ab, h2.2 (fun k => k rfl), ?_⟩
      by_cases hc : E c
      · have := (h3.1 hc).1 bc.symm
        omega
      · have := h3.2.1 hc
        omega
    · by_cases hc : E c
      · refine ⟨fun x => x ≠ c, fun A B h => Or.inr (Or.inr (Or.inr (Or.inl
          (Or.inr (Or.inr ?_)))))⟩
        have h1 := (h a (Or.inl rfl)).1 ha
        have h2 := (h b (Or.inr (Or.inl rfl))).2.1 hb
        have h3 := (h c (Or.inr (Or.inr rfl))).1 hc
        exact ⟨h1.1 ac, h3.2 (fun k => k rfl), by omega⟩
      · refine ⟨fun _ => True, fun A B h => Or.inl (Or.inr (Or.inl ?_))⟩
        have h1 := (h a (Or.inl rfl)).1 ha
        have h2 := (h b (Or.inr (Or.inl rfl))).2.1 hb
        have h3 := (h c (Or.inr (Or.inr rfl))).2.1 hc
        exact ⟨h1.1 trivial, h2.1, h2.2, h3.1, h3.2⟩
  · by_cases hb : E b
    · by_cases hc : E c
      · refine ⟨fun x => x ≠ c, fun A B h => Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr ?_)))))⟩
        have h1 := (h a (Or.inl rfl)).2.1 ha
        have h2 := (h b (Or.inr (Or.inl rfl))).1 hb
        have h3 := (h c (Or.inr (Or.inr rfl))).1 hc
        exact ⟨h2.1 bc, h3.2 (fun k => k rfl), by omega⟩
      · refine ⟨fun _ => True, fun A B h => Or.inr (Or.inl (Or.inr (Or.inl ?_)))⟩
        have h1 := (h a (Or.inl rfl)).2.1 ha
        have h2 := (h b (Or.inr (Or.inl rfl))).1 hb
        have h3 := (h c (Or.inr (Or.inr rfl))).2.1 hc
        exact ⟨h2.1 trivial, h1.1, h1.2, h3.1, h3.2⟩
    · by_cases hc : E c
      · refine ⟨fun _ => True, fun A B h => Or.inr (Or.inr (Or.inl (Or.inr (Or.inl ?_))))⟩
        have h1 := (h a (Or.inl rfl)).2.1 ha
        have h2 := (h b (Or.inr (Or.inl rfl))).2.1 hb
        have h3 := (h c (Or.inr (Or.inr rfl))).1 hc
        exact ⟨h3.1 trivial, h1.1, h1.2, h2.1, h2.2⟩
      · refine ⟨fun _ => True, fun A B h => Or.inl (Or.inl ?_)⟩
        have h1 := (h a (Or.inl rfl)).2.1 ha
        have h2 := (h b (Or.inr (Or.inl rfl))).2.1 hb
        have h3 := (h c (Or.inr (Or.inr rfl))).2.1 hc
        exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩

/-- A graph with all degrees three or four, in which one of any two adjacent vertices of degree
four is the centre of a prescribed star, is the union of two disjoint linear forests. -/
theorem independent_two (G : SimpleGraph V) (deg : ∀ v, d G v = 3 ∨ d G v = 4)
    (f₀ : V → Option V) (hf₀ : Fam G f₀)
    (ind : ∀ u v, G.Adj u v → d G u = 4 → d G v = 4 →
      (∃ x, f₀ x = some u) ∨ ∃ x, f₀ x = some v) : ∃ A B, Dec G A B := by
  classical
  obtain ⟨f, c⟩ := exists_cfg G deg f₀ hf₀ ind
  obtain ⟨A, B, h, acA, acB⟩ := Col.exists_acyclic c c.exists_col
  let E : V → Prop := fun x => d A x ≠ d B x
  -- for each star, the colour that its unbalanced leaves should have twice
  have wish : ∀ s, ∃ g : V → Prop, ∀ y, f y = some s → ∀ A' B' : SimpleGraph V,
      d A' s = d A s → d B' s = d B s →
      (∀ x, f x = some s → (E x → (g x → d A' x = 2 ∧ d B' x = 0) ∧
        (¬ g x → d A' x = 0 ∧ d B' x = 2)) ∧ (¬ E x → d A' x = 1 ∧ d B' x = 1)) →
      Ready f A' B' s := by
    intro s
    by_cases ex : ∃ x, f x = some s
    swap
    · exact ⟨fun _ => True, fun y k => absurd ⟨y, k⟩ ex⟩
    obtain ⟨x₀, hx₀⟩ := ex
    obtain ⟨a, b, e, ab, ae, be, he⟩ := Set.ncard_eq_three.1 (c.fam.2 x₀ s hx₀)
    have fib : ∀ x, f x = some s ↔ x = a ∨ x = b ∨ x = e := fun x => by
      have : x ∈ {y | f y = some s} ↔ x ∈ ({a, b, e} : Set V) := by rw [he]
      simpa using this
    have one := h.par.d_add s
    rw [c.dJ_cen hx₀] at one
    obtain ⟨g, hg⟩ := demand E ab ae be
    have fin : ∀ A' B' : SimpleGraph V, (Side A' B' a b e ∨ Side A' B' b a e ∨ Side A' B' e a b ∨
        Side A' B' a e b ∨ Side A' B' b e a) → ∃ a b e, (∀ x, f x = some s ↔ x = a ∨ x = b ∨ x = e) ∧
          a ≠ b ∧ a ≠ e ∧ b ≠ e ∧ Side A' B' a b e := by
      rintro A' B' (k | k | k | k | k)
      · exact ⟨a, b, e, fib, ab, ae, be, k⟩
      · exact ⟨b, a, e, fun x => by rw [fib]; tauto, ab.symm, be, ae, k⟩
      · exact ⟨e, a, b, fun x => by rw [fib]; tauto, ae.symm, be.symm, ab, k⟩
      · exact ⟨a, e, b, fun x => by rw [fib]; tauto, ae, ab, be.symm, k⟩
      · exact ⟨b, e, a, fun x => by rw [fib]; tauto, be, ab.symm, ae.symm, k⟩
    by_cases sA : d A s = 1
    · refine ⟨g, fun _ _ A' B' k1 k2 k3 => ?_⟩
      obtain ⟨a, b, e, w1, w2, w3, w4, w5⟩ := fin A' B' (hg A' B' fun x hx => by
        have k := k3 x ((fib x).2 hx)
        refine ⟨fun hE => ⟨fun t => ((k.1 hE).1 t).2, fun t => ((k.1 hE).2 t).1⟩, k.2, ?_⟩
        by_cases hE : E x
        · by_cases t : g x
          · have := (k.1 hE).1 t; omega
          · have := (k.1 hE).2 t; omega
        · have := k.2 hE; omega)
      exact ⟨a, b, e, w1, w2, w3, w4, Or.inl ⟨by omega, by omega, w5⟩⟩
    · refine ⟨fun x => ¬ g x, fun _ _ A' B' k1 k2 k3 => ?_⟩
      obtain ⟨a, b, e, w1, w2, w3, w4, w5⟩ := fin B' A' (hg B' A' fun x hx => by
        have k := k3 x ((fib x).2 hx)
        refine ⟨fun hE => ⟨fun t => ((k.1 hE).2 (fun n => n t)).1, fun t => ((k.1 hE).1 t).2⟩,
          fun hE => (k.2 hE).symm, ?_⟩
        by_cases hE : E x
        · by_cases t : g x
          · have := (k.1 hE).2 (fun n => n t); omega
          · have := (k.1 hE).1 t; omega
        · have := k.2 hE; omega)
      exact ⟨a, b, e, w1, w2, w3, w4, Or.inr ⟨by omega, by omega, w5⟩⟩
  choose g hg using wish
  -- exchange the colours where a wish is not met
  let W : V → Prop := fun x => ∃ s, f x = some s ∧ E x ∧ ¬ (g s x ↔ d A x = 2)
  let Z : Set (V × Bool) := {q | ∃ x, W x ∧ (Node G f).Reachable (x, false) q}
  have cl : ∀ p q, (Node G f).Adj p q → p ∈ Z → q ∈ Z := by
    rintro p q a ⟨x, h1, h2⟩
    exact ⟨x, h1, h2.trans a.reachable⟩
  have n2 : ∀ x s, f x = some s → ¬ Two G f x := fun x s hx =>
    not_two_of_three (c.fam.1 x s hx).1
  have exc : ∀ x s, f x = some s → E x → Exc G f A B (x, false) := by
    intro x s hx hE
    refine ⟨?_, ?_⟩
    · change Even (hd G f (J G f) x false)
      rw [(hd_not (n2 x s hx) _).1, c.dJ_leaf hx]; decide
    · change hd G f A x false ≠ hd G f B x false
      rw [(hd_not (n2 x s hx) _).1, (hd_not (n2 x s hx) _).1]
      exact hE
  have ev : ∀ p ∈ Z, Even (hd G f (J G f) p.1 p.2) := by
    rintro p ⟨x, ⟨s, hx, hE, _⟩, r⟩
    exact h.far _ _ r (exc x s hx hE)
  have h' := h.swap cl
  have h'' := h.symm.swap cl
  have a1 := h.swap_acyclic c cl ev acA
  have a2 := h.symm.swap_acyclic c cl ev acB
  refine serve_all G _ f rfl c.fam.1 _ _ ⟨⟨a1, h'.le_two c⟩, ⟨a2, h'.symm.le_two c⟩, h'.par.1,
    h'.par.2⟩ fun x s hx => ?_
  have dnot : ∀ v, ¬ Two G f v → (v, false) ∉ Z →
      d (swap Z A B h.par.left h.par.right cl) v = d A v ∧
      d (swap Z B A h.par.right h.par.left cl) v = d B v := by
    intro v n k
    constructor <;> rw [← (hd_not n _).1, hd_swap, if_neg k, (hd_not n _).1]
  have dyes : ∀ v, ¬ Two G f v → (v, false) ∈ Z →
      d (swap Z A B h.par.left h.par.right cl) v = d B v ∧
      d (swap Z B A h.par.right h.par.left cl) v = d A v := by
    intro v n k
    constructor <;> rw [← (hd_not n _).1, hd_swap, if_pos k, (hd_not n _).1]
  have ns : ¬ Two G f s := fun t => t.2.1 x hx
  have sZ : (s, false) ∉ Z := fun k => by
    have := ev _ k
    change Even (hd G f (J G f) s false) at this
    rw [(hd_not ns _).1, c.dJ_cen hx] at this
    exact absurd this (by decide)
  have ds := dnot s ns sZ
  refine hg s x hx _ _ ds.1 ds.2 fun y hy => ?_
  have ny := n2 y s hy
  have sum := h.par.d_add y
  rw [c.dJ_leaf hy] at sum
  constructor
  · intro hE
    have mem : (y, false) ∈ Z ↔ W y := by
      constructor
      · rintro ⟨z, ⟨t, hz, hEz, w⟩, r⟩
        have := h.uniq _ _ r (exc z t hz hEz) (exc y s hy hE)
        obtain rfl : z = y := congrArg Prod.fst this
        exact ⟨t, hz, hEz, w⟩
      · intro w
        exact ⟨y, w, Reachable.refl _⟩
    have Wy : W y ↔ ¬ (g s y ↔ d A y = 2) := by
      constructor
      · rintro ⟨t, ht, _, w⟩
        obtain rfl := Option.some_inj.1 (ht.symm.trans hy)
        exact w
      · intro w
        exact ⟨s, hy, hE, w⟩
    have hE' : d A y ≠ d B y := hE
    by_cases k : (y, false) ∈ Z
    · have w := Wy.1 (mem.1 k)
      rw [(dyes y ny k).1, (dyes y ny k).2]
      constructor
      · intro t
        have : ¬ d A y = 2 := fun e => w ⟨fun _ => e, fun _ => t⟩
        omega
      · intro t
        have : d A y = 2 := by
          by_contra e
          exact w ⟨fun k => absurd k t, fun k => absurd k e⟩
        omega
    · have w : g s y ↔ d A y = 2 := by
        by_contra w
        exact k (mem.2 (Wy.2 w))
      rw [(dnot y ny k).1, (dnot y ny k).2]
      constructor
      · intro t
        have := w.1 t
        omega
      · intro t
        have : ¬ d A y = 2 := fun e => t (w.2 e)
        omega
  · intro hE
    have hE' : d A y = d B y := not_not.1 hE
    by_cases k : (y, false) ∈ Z
    · rw [(dyes y ny k).1, (dyes y ny k).2]
      omega
    · rw [(dnot y ny k).1, (dnot y ny k).2]
      omega

/-! ### Path covers -/

section Cover
omit [Fintype V]
variable {G : SimpleGraph V}

/-- A nonempty list in which consecutive vertices are adjacent.  In a cover, `Cov`, the vertices of
the lists are also distinct. -/
def Pth (G : SimpleGraph V) (l : List V) : Prop := l ≠ [] ∧ l.IsChain G.Adj

/-- A single vertex, or at least three vertices with adjacent ends. -/
def Bad (G : SimpleGraph V) (l : List V) : Prop :=
  l.length = 1 ∨ (3 ≤ l.length ∧ ∀ x ∈ l.head?, ∀ y ∈ l.getLast?, G.Adj x y)

theorem Pth.rev {l : List V} (h : Pth G l) : Pth G l.reverse := by
  refine ⟨by simpa using h.1, ?_⟩
  rw [List.isChain_reverse]
  exact h.2.imp fun _ _ k => k.symm

theorem Bad.rev {l : List V} (h : Bad G l) : Bad G l.reverse := by
  unfold Bad at h ⊢
  rw [List.length_reverse, List.head?_reverse, List.getLast?_reverse]
  exact h.imp id fun k => ⟨k.1, fun x hx y hy => (k.2 y hy x hx).symm⟩

theorem glue {y : V} {L R : List V} :
    (L.reverse ++ y :: R).IsChain G.Adj ↔ (y :: L).IsChain G.Adj ∧ (y :: R).IsChain G.Adj := by
  rw [List.isChain_split]
  refine and_congr_left fun _ => ?_
  rw [← List.reverse_cons, List.isChain_reverse]
  exact ⟨fun h => h.imp fun _ _ k => k.symm, fun h => h.imp fun _ _ k => k.symm⟩

theorem mem_head {l : List V} {x : V} (h : x ∈ l.head?) : x ∈ l := by
  cases l with
  | nil => simp at h
  | cons a l => simp at h; simp [h]

theorem mem_last {l : List V} {x : V} (h : x ∈ l.getLast?) : x ∈ l := by
  have : x ∈ l.reverse.head? := by rwa [List.head?_reverse]
  simpa using mem_head this

theorem exists_last {l : List V} (h : l ≠ []) : ∃ x, x ∈ l.getLast? :=
  ⟨_, List.getLast?_eq_some_getLast h⟩

theorem last_append {l r : List V} (h : r ≠ []) : (l ++ r).getLast? = r.getLast? := by
  rw [List.getLast?_append, List.getLast?_eq_some_getLast h]
  rfl

theorem last_cons {y : V} {r : List V} (h : r ≠ []) : (y :: r).getLast? = r.getLast? :=
  last_append (l := [y]) h

theorem head_rev_append {L r : List V} (h : L ≠ []) : (L.reverse ++ r).head? = L.getLast? := by
  rw [List.head?_append, List.head?_reverse, List.getLast?_eq_some_getLast h]
  rfl

open Classical in
noncomputable def bd (G : SimpleGraph V) (l : List V) : ℕ := if Bad G l then 1 else 0

theorem bd_bad {l : List V} (h : Bad G l) : bd G l = 1 := if_pos h
theorem bd_good {l : List V} (h : ¬ Bad G l) : bd G l = 0 := if_neg h
theorem bad_of_bd {l : List V} (h : 1 ≤ bd G l) : Bad G l := by
  by_contra k
  rw [bd_good k] at h
  omega

variable [Fintype V]

/-- The vertices of a family of lists. -/
def vs (M : Multiset (List V)) : Multiset V := (M.map fun l : List V => (l : Multiset V)).sum

omit [Fintype V] in
theorem vs_cons (a : List V) (M : Multiset (List V)) : vs (a ::ₘ M) = (a : Multiset V) + vs M := by
  simp [vs]

def Cov (G : SimpleGraph V) (M : Multiset (List V)) : Prop :=
  (∀ l ∈ M, Pth G l) ∧ vs M = Finset.univ.val

noncomputable def sc (G : SimpleGraph V) (M : Multiset (List V)) : ℕ := (M.map (bd G)).sum

omit [Fintype V] in
theorem sc_cons (a : List V) (M : Multiset (List V)) : sc G (a ::ₘ M) = bd G a + sc G M := by
  simp [sc]

/-- A cover with the fewest paths and, among those, the fewest bad ones. -/
def Opt (G : SimpleGraph V) (M : Multiset (List V)) : Prop :=
  Cov G M ∧ ∀ M', Cov G M' → M.card < M'.card ∨ (M.card = M'.card ∧ sc G M ≤ sc G M')

theorem exists_opt (G : SimpleGraph V) : ∃ M, Opt G M := by
  classical
  have h0 : Cov G (Finset.univ.val.map fun v => [v]) := by
    constructor
    · intro l hl
      obtain ⟨v, _, rfl⟩ := Multiset.mem_map.1 hl
      exact ⟨by simp, by simp⟩
    · unfold vs
      rw [Multiset.map_map]
      exact Multiset.sum_map_singleton _
  have h1 : ∃ n, ∃ M, Cov G M ∧ M.card = n := ⟨_, _, h0, rfl⟩
  have h2 : ∃ k, ∃ M, Cov G M ∧ M.card = Nat.find h1 ∧ sc G M = k := by
    obtain ⟨M, a, b⟩ := Nat.find_spec h1
    exact ⟨_, M, a, b, rfl⟩
  obtain ⟨M, a, b, e⟩ := Nat.find_spec h2
  refine ⟨M, a, fun M' h' => ?_⟩
  have k1 : Nat.find h1 ≤ M'.card := Nat.find_min' h1 ⟨M', h', rfl⟩
  rcases lt_or_eq_of_le k1 with k | k
  · exact Or.inl (b ▸ k)
  · refine Or.inr ⟨b.trans k, ?_⟩
    rw [e]
    exact Nat.find_min' h2 ⟨M', h', k.symm, rfl⟩

variable {M : Multiset (List V)} {a b a' b' : List V}

theorem Cov.two (h : Cov G (a ::ₘ b ::ₘ M)) (ha : Pth G a') (hb : Pth G b')
    (e : (a' : Multiset V) + (b' : Multiset V) = (a : Multiset V) + (b : Multiset V)) :
    Cov G (a' ::ₘ b' ::ₘ M) := by
  refine ⟨fun l hl => ?_, ?_⟩
  · rcases Multiset.mem_cons.1 hl with rfl | hl
    · exact ha
    rcases Multiset.mem_cons.1 hl with rfl | hl
    · exact hb
    exact h.1 l (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hl))
  · rw [← h.2, vs_cons, vs_cons, vs_cons, vs_cons, ← add_assoc, ← add_assoc, e]

theorem Opt.two (h : Opt G (a ::ₘ b ::ₘ M)) (ha : Pth G a') (hb : Pth G b')
    (e : (a' : Multiset V) + (b' : Multiset V) = (a : Multiset V) + (b : Multiset V)) :
    bd G a + bd G b ≤ bd G a' + bd G b' ∧
      (bd G a' + bd G b' ≤ bd G a + bd G b → Opt G (a' ::ₘ b' ::ₘ M)) := by
  have k := h.1.two ha hb e
  have s1 := sc_cons (G := G) a (b ::ₘ M)
  have s2 := sc_cons (G := G) b M
  have s3 := sc_cons (G := G) a' (b' ::ₘ M)
  have s4 := sc_cons (G := G) b' M
  have c1 : (a ::ₘ b ::ₘ M).card = (a' ::ₘ b' ::ₘ M).card := by simp
  constructor
  · rcases h.2 _ k with m | m <;> omega
  · intro le
    refine ⟨k, fun M' h' => ?_⟩
    rcases h.2 M' h' with m | m
    · exact Or.inl (c1 ▸ m)
    · exact Or.inr ⟨c1 ▸ m.1, by omega⟩

theorem Opt.one (h : Opt G (a ::ₘ M)) (ha : Pth G a')
    (e : (a' : Multiset V) = (a : Multiset V)) :
    bd G a ≤ bd G a' ∧ (bd G a' ≤ bd G a → Opt G (a' ::ₘ M)) := by
  have k : Cov G (a' ::ₘ M) := by
    refine ⟨fun l hl => ?_, ?_⟩
    · rcases Multiset.mem_cons.1 hl with rfl | hl
      · exact ha
      exact h.1.1 l (Multiset.mem_cons_of_mem hl)
    · rw [← h.1.2, vs_cons, vs_cons, e]
  have s1 := sc_cons (G := G) a M
  have s2 := sc_cons (G := G) a' M
  have c1 : (a ::ₘ M).card = (a' ::ₘ M).card := by simp
  constructor
  · rcases h.2 _ k with m | m <;> omega
  · intro le
    refine ⟨k, fun M' h' => ?_⟩
    rcases h.2 M' h' with m | m
    · exact Or.inl (c1 ▸ m)
    · exact Or.inr ⟨c1 ▸ m.1, by omega⟩

theorem Opt.no_merge (h : Opt G (a ::ₘ b ::ₘ M)) (ha : Pth G a')
    (e : (a' : Multiset V) = (a : Multiset V) + (b : Multiset V)) : False := by
  have k : Cov G (a' ::ₘ M) := by
    refine ⟨fun l hl => ?_, ?_⟩
    · rcases Multiset.mem_cons.1 hl with rfl | hl
      · exact ha
      exact h.1.1 l (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hl))
    · rw [← h.1.2, vs_cons, vs_cons, vs_cons, e, add_assoc]
  have := h.2 _ k
  simp at this

theorem Cov.nodup (h : Cov G (a ::ₘ M)) : a.Nodup ∧ ∀ l ∈ M, ∀ v ∈ a, v ∉ l := by
  have n : (vs (a ::ₘ M)).Nodup := h.2 ▸ Finset.univ.nodup
  rw [vs_cons, Multiset.nodup_add] at n
  refine ⟨Multiset.coe_nodup.1 n.1, fun l hl v hv k => ?_⟩
  refine Multiset.disjoint_left.1 n.2.2 (Multiset.mem_coe.2 hv) ?_
  obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem hl
  rw [vs_cons]
  exact Multiset.mem_add.2 (Or.inl (Multiset.mem_coe.2 k))

theorem Cov.mem (h : Cov G M) (v : V) : ∃ l ∈ M, v ∈ l := by
  have k : v ∈ vs M := by rw [h.2]; exact Finset.mem_univ v
  clear h
  induction M using Multiset.induction_on with
  | empty => simp [vs] at k
  | cons a M ih =>
    rw [vs_cons, Multiset.mem_add] at k
    rcases k with k | k
    · exact ⟨a, Multiset.mem_cons_self _ _, Multiset.mem_coe.1 k⟩
    · obtain ⟨l, hl, hv⟩ := ih k
      exact ⟨l, Multiset.mem_cons_of_mem hl, hv⟩

/-- A bad path of an optimal cover can be rotated to begin at any of its vertices; it stays bad and
the cover stays optimal. -/
theorem Opt.rotate {s t : List V} {x : V} (h : Opt G ((s ++ x :: t) ::ₘ M))
    (hb : Bad G (s ++ x :: t)) :
    Bad G (x :: t ++ s) ∧ Opt G ((x :: t ++ s) ::ₘ M) := by
  have hp := h.1.1 _ (Multiset.mem_cons_self _ _)
  by_cases hs : s = []
  · subst hs
    simpa using ⟨hb, h⟩
  have cl : ∀ u ∈ (s ++ x :: t).head?, ∀ v ∈ (s ++ x :: t).getLast?, G.Adj u v := by
    rcases hb with k | k
    · exfalso
      have := List.length_pos_iff.2 hs
      simp at k
      omega
    · exact k.2
  have c := List.isChain_append.1 hp.2
  have p : Pth G (x :: t ++ s) := by
    refine ⟨by simp, List.isChain_append.2 ⟨c.2.1, c.1, fun u hu v hv => (cl v ?_ u ?_).symm⟩⟩
    · rw [List.head?_append, Option.mem_def.1 hv]; rfl
    · rwa [last_append (by simp)]
  have e : ((x :: t ++ s : List V) : Multiset V) = ((s ++ x :: t : List V) : Multiset V) :=
    Multiset.coe_eq_coe.2 List.perm_append_comm
  have k := h.one p e
  have b : Bad G (x :: t ++ s) := bad_of_bd (by rw [← bd_bad hb]; exact k.1)
  exact ⟨b, k.2 (by rw [bd_bad b, bd_bad hb])⟩

theorem Opt.start (h : Opt G (a ::ₘ M)) (hb : Bad G a) {x : V} (hx : x ∈ a) :
    ∃ t, Bad G (x :: t) ∧ Opt G ((x :: t) ::ₘ M) ∧ ((x :: t : List V) : Multiset V) = a := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
  have := h.rotate hb
  exact ⟨t ++ s, this.1, this.2, Multiset.coe_eq_coe.2 (List.perm_append_comm (l₁ := x :: t))⟩

/-- In an optimal cover no vertex of a bad path is adjacent to an end of another path. -/
theorem Opt.no_end (h : Opt G (a ::ₘ b ::ₘ M)) (hb : Bad G a) {x z : V} (hx : x ∈ a)
    (hz : z ∈ b.head? ∨ z ∈ b.getLast?) : ¬ G.Adj x z := by
  intro xz
  obtain ⟨t, _, o, e⟩ := h.start hb hx
  have pa := o.1.1 _ (Multiset.mem_cons_self _ _)
  have pb := o.1.1 b (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  rcases hz with hz | hz
  · refine o.no_merge (a' := (x :: t).reverse ++ b) ⟨by simp, List.isChain_append.2
      ⟨pa.rev.2, pb.2, fun u hu v hv => ?_⟩⟩ ?_
    · rw [List.getLast?_reverse] at hu
      simp only [List.head?_cons, Option.mem_def, Option.some_inj] at hu
      rw [Option.mem_def] at hv hz
      obtain rfl := Option.some_inj.1 (hz.symm.trans hv)
      exact hu ▸ xz
    · rw [← Multiset.coe_add, Multiset.coe_reverse]
  · refine o.no_merge (a' := b ++ x :: t) ⟨by simp, List.isChain_append.2
      ⟨pb.2, pa.2, fun u hu v hv => ?_⟩⟩ ?_
    · simp only [List.head?_cons, Option.mem_def, Option.some_inj] at hv
      rw [Option.mem_def] at hu hz
      obtain rfl := Option.some_inj.1 (hz.symm.trans hu)
      exact hv ▸ xz.symm
    · rw [← Multiset.coe_add, add_comm]

/-- No vertex of `U` is adjacent to the last vertex of `W`. -/
def NC (G : SimpleGraph V) (U W : List V) : Prop := ∀ u ∈ U, ∀ e ∈ W.getLast?, ¬ G.Adj u e

theorem ms_glue (L R : List V) (y : V) : ((L.reverse ++ y :: R : List V) : Multiset V) =
    (L : Multiset V) + (y ::ₘ (R : Multiset V)) := by
  rw [← Multiset.coe_add, Multiset.coe_reverse, Multiset.cons_coe]

theorem Opt.exch {U W Z : List V} {x y : V} (h : Opt G ((x :: U) ::ₘ (W.reverse ++ y :: Z) ::ₘ M))
    (hb : Bad G (x :: U)) (xy : G.Adj x y) (hW : W ≠ []) (hZ : Z ≠ []) :
    Bad G W ∧ Opt G (W ::ₘ ((x :: U).reverse ++ y :: Z) ::ₘ M) ∧ NC G (x :: U) W ∧
      NC G (x :: U) Z := by
  have pa := h.1.1 _ (Multiset.mem_cons_self _ _)
  have pb := h.1.1 _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  have c := glue.1 pb.2
  have n1 : NC G (x :: U) W := fun u hu e he => h.no_end hb hu (Or.inl (by
    rwa [head_rev_append hW]))
  have n2 : NC G (x :: U) Z := fun u hu e he => h.no_end hb hu (Or.inr (by
    rwa [last_append (by simp), last_cons hZ]))
  have pW : Pth G W := ⟨hW, c.1.tail⟩
  have pN : Pth G ((x :: U).reverse ++ y :: Z) :=
    ⟨by simp, glue.2 ⟨List.isChain_cons_cons.2 ⟨xy.symm, pa.2⟩, c.2⟩⟩
  have good : ¬ Bad G ((x :: U).reverse ++ y :: Z) := by
    rintro (k | ⟨_, k⟩)
    · have := List.length_pos_iff.2 hZ
      simp at k
      omega
    · obtain ⟨u, hu⟩ := exists_last (l := x :: U) (by simp)
      obtain ⟨e, he⟩ := exists_last hZ
      refine n2 u (mem_last hu) e he (k u ?_ e ?_)
      · rwa [head_rev_append (by simp)]
      · rwa [last_append (by simp), last_cons hZ]
  have e : (W : Multiset V) + (((x :: U).reverse ++ y :: Z : List V) : Multiset V) =
      ((x :: U : List V) : Multiset V) + ((W.reverse ++ y :: Z : List V) : Multiset V) := by
    rw [ms_glue, ms_glue]
    abel
  have k := h.two pW pN e
  rw [bd_bad hb, bd_good good] at k
  have bW : Bad G W := bad_of_bd (by omega)
  refine ⟨bW, k.2 ?_, n1, n2⟩
  rw [bd_bad bW]
  omega

theorem Opt.rev_second (h : Opt G (a ::ₘ b ::ₘ M)) : Opt G (a ::ₘ b.reverse ::ₘ M) := by
  have pa := h.1.1 _ (Multiset.mem_cons_self _ _)
  have pb := h.1.1 _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  refine (h.two pa pb.rev (by rw [Multiset.coe_reverse])).2 ?_
  have : bd G b.reverse ≤ bd G b := by
    by_cases k : Bad G b.reverse
    · have := k.rev
      rw [List.reverse_reverse] at this
      rw [bd_bad k, bd_bad this]
    · rw [bd_good k]
      omega
  omega

theorem rev_glue (L R : List V) (y : V) :
    (L.reverse ++ y :: R).reverse = R.reverse ++ y :: L := by simp

/-- If a bad path of an optimal cover is adjacent to a vertex `y` of another path, then `y` is not
an end of that path, its two parts `L` and `R` beside `y` are bad, and each of them can change
places with the bad path. -/
theorem Opt.arms {L R : List V} {x y : V} (h : Opt G (a ::ₘ (L.reverse ++ y :: R) ::ₘ M))
    (hb : Bad G a) (hx : x ∈ a) (xy : G.Adj x y) :
    ∃ A : List V, (A : Multiset V) = a ∧ L ≠ [] ∧ R ≠ [] ∧ Bad G L ∧ Bad G R ∧
      Opt G (L ::ₘ (A.reverse ++ y :: R) ::ₘ M) ∧ Opt G (R ::ₘ (A.reverse ++ y :: L) ::ₘ M) ∧
      NC G A L ∧ NC G A R ∧ NC G L A ∧ NC G L R ∧ NC G R A ∧ NC G R L := by
  have hL : L ≠ [] := by
    rintro rfl
    exact h.no_end hb hx (Or.inl (by simp)) xy
  have hR : R ≠ [] := by
    rintro rfl
    exact h.no_end hb hx (Or.inr (by simp)) xy
  obtain ⟨U, bU, oU, eU⟩ := h.start hb hx
  obtain ⟨b1, o1, n1, n2⟩ := oU.exch bU xy hL hR
  have oU' := oU.rev_second
  rw [rev_glue] at oU'
  obtain ⟨b2, o2, -, -⟩ := oU'.exch bU xy hR hL
  have hA : x :: U ≠ [] := by simp
  refine ⟨x :: U, eU, hL, hR, b1, b2, o1, o2, n1, n2, ?_, ?_, ?_, ?_⟩
  · exact fun u hu e he => o1.no_end b1 hu (Or.inl (by rwa [head_rev_append hA]))
  · exact fun u hu e he => o1.no_end b1 hu (Or.inr (by rwa [last_append (by simp), last_cons hR]))
  · exact fun u hu e he => o2.no_end b2 hu (Or.inl (by rwa [head_rev_append hA]))
  · exact fun u hu e he => o2.no_end b2 hu (Or.inr (by rwa [last_append (by simp), last_cons hL]))

/-- If a bad path is adjacent to `y` and to a vertex `z` of `L`, then `z` is adjacent to `y` and `L`
has at least two vertices. -/
theorem Opt.touch {L R : List V} {x y z : V} (h : Opt G (a ::ₘ (L.reverse ++ y :: R) ::ₘ M))
    (hb : Bad G a) (hx : x ∈ a) (hz : z ∈ L) (xz : G.Adj x z) (hR : R ≠ []) (nc : NC G L R) :
    G.Adj z y ∧ 2 ≤ L.length := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hz
  have e : (s ++ z :: t).reverse ++ y :: R = t.reverse ++ z :: (s.reverse ++ y :: R) := by simp
  have c := glue.1 (h.1.1 _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))).2
  rw [e] at h
  obtain ⟨A, -, ht, -, -, b2, -⟩ := h.arms hb hx xz
  have hs : s = [] := by
    by_contra hs
    obtain ⟨w, hw⟩ := exists_last hs
    obtain ⟨r, hr⟩ := exists_last hR
    rcases b2 with k | ⟨_, k⟩
    · have := List.length_pos_iff.2 hR
      simp at k
      omega
    · refine nc w (List.mem_append_left _ (mem_last hw)) r hr (k w ?_ r ?_)
      · rwa [head_rev_append hs]
      · rwa [last_append (by simp), last_cons hR]
  subst hs
  refine ⟨((List.isChain_cons_cons.1 c.1).1).symm, ?_⟩
  have := List.length_pos_iff.2 ht
  simp
  omega

end Cover

/-! ### Bad paths in an optimal cover fill their component -/

section Pieces
open Classical in
/-- `P` has its centre in `C`, one arm on `D` and one arm on a piece. -/
def Arm (G : SimpleGraph V) (C : Finset V) (Bs : Finset (Finset V)) (D : Finset V)
    (P : List V) : Prop :=
  ∃ y ∈ C, ∃ L R : List V, L ≠ [] ∧ R ≠ [] ∧ D = L.toFinset ∧ R.toFinset ∈ Bs ∧ NC G L R ∧
    NC G R L ∧ (P = L.reverse ++ y :: R ∨ P = R.reverse ++ y :: L)

open Classical in
structure St (G : SimpleGraph V) (C : Finset V) (Bs : Finset (Finset V))
    (T : Multiset (List V)) : Prop where
  wit : ∀ B ∈ Bs, ∃ (A : List V) (J : Multiset (List V)), A.toFinset = B ∧ Bad G A ∧
    Opt G (A ::ₘ (J + T)) ∧ (∀ P ∈ J, ∃ D ∈ Bs, Arm G C Bs D P) ∧
    ∀ D ∈ Bs, D ≠ B → ∃ P ∈ J, Arm G C Bs D P
  out : ∀ B ∈ Bs, ∃ x ∈ B, ∃ y ∉ B, G.Adj x y
  cnt : 2 * C.card + 1 ≤ Bs.card

variable {G : SimpleGraph V} {C : Finset V} {Bs : Finset (Finset V)} {T : Multiset (List V)}

theorem Arm.mono {C' : Finset V} {Bs' : Finset (Finset V)} (hC : C ⊆ C') (hB : Bs ⊆ Bs')
    {D : Finset V} {P : List V} (h : Arm G C Bs D P) : Arm G C' Bs' D P := by
  obtain ⟨y, hy, L, R, h1, h2, h3, h4, h5⟩ := h
  exact ⟨y, hC hy, L, R, h1, h2, h3, hB h4, h5⟩

theorem Arm.sub {D : Finset V} {P : List V} (h : Arm G C Bs D P) : ∀ v ∈ D, v ∈ P := by
  classical
  obtain ⟨y, hy, L, R, h1, h2, h3, h4, h5, h6, h7⟩ := h
  intro v hv
  rw [h3, List.mem_toFinset] at hv
  rcases h7 with rfl | rfl <;> simp [hv]

theorem mem_of_coe {a b : List V} (h : (a : Multiset V) = b) (v : V) : v ∈ a ↔ v ∈ b := by
  rw [← Multiset.mem_coe, h, Multiset.mem_coe]

/-- One step: if a piece is adjacent to a path of the rest, that path can be taken out of the
rest. -/
theorem St.step {P : List V} (h : St G C Bs (P ::ₘ T)) {B : Finset V} (hB : B ∈ Bs) {x y : V}
    (hx : x ∈ B) (hy : y ∈ P) (xy : G.Adj x y) : ∃ C' Bs', St G C' Bs' T := by
  classical
  obtain ⟨A₀, J, eA, bA, oA, aJ, aD⟩ := h.wit B hB
  have sw : ∀ (A : List V) (J : Multiset (List V)), A ::ₘ (J + P ::ₘ T) = A ::ₘ P ::ₘ (J + T) :=
    fun A J => by rw [Multiset.add_cons]
  have sw' : ∀ (A : List V) (J : Multiset (List V)), A ::ₘ (J + P ::ₘ T) = A ::ₘ ((P ::ₘ J) + T) :=
    fun A J => by rw [Multiset.add_cons, Multiset.cons_add]
  rw [sw] at oA
  have nd := oA.1.nodup
  have ndP : P.Nodup := by
    rw [Multiset.cons_swap] at oA
    exact oA.1.nodup.1
  obtain ⟨s, R, rfl⟩ := List.append_of_mem hy
  obtain ⟨L, rfl⟩ : ∃ L : List V, s = L.reverse := ⟨s.reverse, by simp⟩
  have hx' : x ∈ A₀ := by rw [← List.mem_toFinset, eA]; exact hx
  obtain ⟨A, eAA, nL, nR, bL, bR, oL, oR, n1, n2, n3, n4, n5, n6⟩ := oA.arms bA hx' xy
  have tA : A.toFinset = B := by
    rw [← eA]
    ext v
    rw [List.mem_toFinset, List.mem_toFinset, mem_of_coe eAA]
  have nA : A ≠ [] := by
    rintro rfl
    rw [← tA] at hx
    simp at hx
  -- the two new pieces are new and distinct
  have inP : ∀ D ∈ Bs, ∀ v ∈ D, v ∉ L.reverse ++ y :: R := by
    intro D hD v hv k
    by_cases e : D = B
    · subst e
      rw [← eA, List.mem_toFinset] at hv
      exact nd.2 _ (Multiset.mem_cons_self _ _) v hv k
    · obtain ⟨P', hP', arm⟩ := aD D hD e
      have o := oA
      rw [Multiset.cons_swap] at o
      exact o.1.nodup.2 P' (Multiset.mem_cons_of_mem (Multiset.mem_add.2 (Or.inl hP'))) v k
        (arm.sub v hv)
  have newL : L.toFinset ∉ Bs := fun k => by
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ nL
    exact inP _ k v (List.mem_toFinset.2 hv) (by simp [hv])
  have newR : R.toFinset ∉ Bs := fun k => by
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ nR
    exact inP _ k v (List.mem_toFinset.2 hv) (by simp [hv])
  rw [List.nodup_append] at ndP
  have LR : L.toFinset ≠ R.toFinset := fun k => by
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ nL
    have : v ∈ R := by rw [← List.mem_toFinset, ← k]; exact List.mem_toFinset.2 hv
    exact ndP.2.2 v (List.mem_reverse.2 hv) v (List.mem_cons_of_mem _ this) rfl
  have yL : y ∉ L := fun k => ndP.2.2 y (List.mem_reverse.2 k) y List.mem_cons_self rfl
  have yR : y ∉ R := (List.nodup_cons.1 ndP.2.1).1
  have cP := glue.1 (oA.1.1 _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))).2
  have outArm : ∀ L : List V, L ≠ [] → (y :: L).IsChain G.Adj → y ∉ L →
      ∃ x ∈ L.toFinset, ∃ y ∉ L.toFinset, G.Adj x y := by
    intro L nL c yL
    cases L with
    | nil => exact absurd rfl nL
    | cons z t =>
      exact ⟨z, by simp, y, fun k => yL (List.mem_toFinset.1 k), (List.isChain_cons_cons.1 c).1.symm⟩
  let C' := insert y C
  let Bs' := insert L.toFinset (insert R.toFinset Bs)
  have sC : C ⊆ C' := Finset.subset_insert _ _
  have sB : Bs ⊆ Bs' := (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  have yC : y ∈ C' := Finset.mem_insert_self _ _
  have mL : L.toFinset ∈ Bs' := Finset.mem_insert_self _ _
  have mR : R.toFinset ∈ Bs' := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have mB : B ∈ Bs' := sB hB
  have cases' : ∀ D ∈ Bs', D = L.toFinset ∨ D = R.toFinset ∨ D ∈ Bs := fun D hD => by
    simpa [Bs'] using hD
  -- the witness for a new piece
  have new : ∀ L R : List V, L ≠ [] → R ≠ [] → Bad G L → R.toFinset ∈ Bs' →
      (∀ D ∈ Bs', D = L.toFinset ∨ D = R.toFinset ∨ D ∈ Bs) → NC G A R → NC G R A →
      Opt G (L ::ₘ (A.reverse ++ y :: R) ::ₘ (J + T)) →
      ∃ (A : List V) (J : Multiset (List V)), A.toFinset = L.toFinset ∧ Bad G A ∧
        Opt G (A ::ₘ (J + T)) ∧ (∀ P ∈ J, ∃ D ∈ Bs', Arm G C' Bs' D P) ∧
        ∀ D ∈ Bs', D ≠ L.toFinset → ∃ P ∈ J, Arm G C' Bs' D P := by
    intro L R nL nR bL mR cs k1 k2 o
    have a1 : Arm G C' Bs' B (A.reverse ++ y :: R) :=
      ⟨y, yC, A, R, nA, nR, tA.symm, mR, k1, k2, Or.inl rfl⟩
    have a2 : Arm G C' Bs' R.toFinset (A.reverse ++ y :: R) :=
      ⟨y, yC, R, A, nR, nA, rfl, tA ▸ mB, k2, k1, Or.inr rfl⟩
    refine ⟨L, (A.reverse ++ y :: R) ::ₘ J, rfl, bL, by rwa [Multiset.cons_add], ?_, ?_⟩
    · intro P hP
      rcases Multiset.mem_cons.1 hP with rfl | hP
      · exact ⟨B, mB, a1⟩
      · obtain ⟨D, hD, a⟩ := aJ P hP
        exact ⟨D, sB hD, a.mono sC sB⟩
    · intro D hD ne
      rcases cs D hD with e | rfl | hD
      · exact absurd e ne
      · exact ⟨_, Multiset.mem_cons_self _ _, a2⟩
      · by_cases e : D = B
        · subst e
          exact ⟨_, Multiset.mem_cons_self _ _, a1⟩
        · obtain ⟨P', hP', a⟩ := aD D hD e
          exact ⟨P', Multiset.mem_cons_of_mem hP', a.mono sC sB⟩
  refine ⟨C', Bs', ?_, ?_, ?_⟩
  · intro D hD
    rcases cases' D hD with rfl | rfl | hD
    · exact new L R nL nR bL mR cases' n2 n5 oL
    · exact new R L nR nL bR mL (fun D hD => by have := cases' D hD; tauto) n1 n3 oR
    · obtain ⟨A₁, J₁, e₁, b₁, o₁, a₁, d₁⟩ := h.wit D hD
      rw [sw'] at o₁
      have aL : Arm G C' Bs' L.toFinset (L.reverse ++ y :: R) :=
        ⟨y, yC, L, R, nL, nR, rfl, mR, n4, n6, Or.inl rfl⟩
      have aR : Arm G C' Bs' R.toFinset (L.reverse ++ y :: R) :=
        ⟨y, yC, R, L, nR, nL, rfl, mL, n6, n4, Or.inr rfl⟩
      refine ⟨A₁, _, e₁, b₁, o₁, ?_, ?_⟩
      · intro P hP
        rcases Multiset.mem_cons.1 hP with rfl | hP
        · exact ⟨_, mL, aL⟩
        · obtain ⟨D', hD', a⟩ := a₁ P hP
          exact ⟨D', sB hD', a.mono sC sB⟩
      · intro D' hD' ne
        rcases cases' D' hD' with rfl | rfl | hD'
        · exact ⟨_, Multiset.mem_cons_self _ _, aL⟩
        · exact ⟨_, Multiset.mem_cons_self _ _, aR⟩
        · obtain ⟨P', hP', a⟩ := d₁ D' hD' ne
          exact ⟨P', Multiset.mem_cons_of_mem hP', a.mono sC sB⟩
  · intro D hD
    rcases cases' D hD with rfl | rfl | hD
    · exact outArm L nL cP.1 yL
    · exact outArm R nR cP.2 yR
    · exact h.out D hD
  · have c1 : C'.card ≤ C.card + 1 := Finset.card_insert_le _ _
    have c2 : Bs'.card = Bs.card + 2 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem newR]
      rw [Finset.mem_insert, not_or]
      exact ⟨LR, newL⟩
    have := h.cnt
    omega

/-- If no piece is adjacent to a path of the rest and `xy` is an edge that leaves a piece at `x`,
then `x` is adjacent to a vertex `c` of `C`, and `c = y` or the piece has at least two vertices.
-/
theorem St.to_centre (h : St G C Bs T) (no : ∀ B ∈ Bs, ∀ x ∈ B, ∀ P ∈ T, ∀ y ∈ P, ¬ G.Adj x y)
    {B : Finset V} (hB : B ∈ Bs) {x y : V} (hx : x ∈ B) (hy : y ∉ B) (xy : G.Adj x y) :
    ∃ c ∈ C, G.Adj x c ∧ (c = y ∨ 2 ≤ B.card) := by
  classical
  obtain ⟨A, J, eA, bA, oA, aJ, -⟩ := h.wit B hB
  obtain ⟨P, hP, yP⟩ := oA.1.mem y
  rcases Multiset.mem_cons.1 hP with rfl | hP
  · exact absurd (by rw [← eA]; exact List.mem_toFinset.2 yP) hy
  rcases Multiset.mem_add.1 hP with hP | hP
  swap
  · exact absurd xy (no B hB x hx P hP y yP)
  obtain ⟨D, hD, c, hc, L, R, nL, nR, eD, mR, n1, n2, eP⟩ := aJ P hP
  have pos : y = c ∨ y ∈ L ∨ y ∈ R := by
    rcases eP with rfl | rfl <;> simp at yP <;> tauto
  rcases pos with rfl | pos
  · exact ⟨y, hc, xy, Or.inl rfl⟩
  -- otherwise `y` lies in another piece `E`; use its witness
  obtain ⟨E, hE, yE⟩ : ∃ E ∈ Bs, y ∈ E := by
    rcases pos with k | k
    · exact ⟨D, hD, by rw [eD]; exact List.mem_toFinset.2 k⟩
    · exact ⟨_, mR, List.mem_toFinset.2 k⟩
  have BE : B ≠ E := fun e => hy (e ▸ yE)
  obtain ⟨A', J', eA', bA', oA', -, aD'⟩ := h.wit E hE
  obtain ⟨P', hP', c', hc', L', R', nL', nR', eB, mR', n1', n2', eP'⟩ := aD' B hB BE
  obtain ⟨J'', rfl⟩ := Multiset.exists_cons_of_mem hP'
  rw [Multiset.cons_add] at oA'
  have o : Opt G (A' ::ₘ (L'.reverse ++ c' :: R') ::ₘ (J'' + T)) := by
    rcases eP' with rfl | rfl
    · exact oA'
    · have := oA'.rev_second
      rwa [rev_glue] at this
  have xL : x ∈ L' := by rw [eB] at hx; exact List.mem_toFinset.1 hx
  have yA : y ∈ A' := by rw [← eA'] at yE; exact List.mem_toFinset.1 yE
  have k := o.touch bA' yA xL xy.symm nR' n1'
  refine ⟨c', hc', k.1, Or.inr ?_⟩
  have nd : L'.Nodup := by
    have o' := o
    rw [Multiset.cons_swap] at o'
    have := (List.nodup_append.1 o'.1.nodup.1).1
    exact List.nodup_reverse.1 this
  rw [eB, List.toFinset_card_of_nodup nd]
  exact k.2

omit [Fintype V] in
theorem next_unique {w : V} {r r' : List V} : ∀ s s' : List V, (s ++ w :: r).Nodup →
    s ++ w :: r = s' ++ w :: r' → r = r' := by
  intro s
  induction s with
  | nil =>
    intro s' n e
    cases s' with
    | nil => exact (List.cons.inj e).2
    | cons b s' =>
      have h := (List.cons.inj e).2
      refine absurd ?_ (List.nodup_cons.1 n).1
      rw [h]; simp
  | cons a s ih =>
    intro s' n e
    cases s' with
    | nil =>
      have h1 := (List.cons.inj e).1
      refine absurd ?_ (List.nodup_cons.1 n).1
      rw [h1]; simp
    | cons b s' => exact ih s' (List.nodup_cons.1 n).2 (List.cons.inj e).2

/-- If all neighbours of the first vertex of a bad path lie on it, and the last vertex has the same
degree, then all neighbours of the last vertex lie on it. -/
theorem Opt.full_last {M : Multiset (List V)} {A : List V} {x y : V} (h : Opt G (A ::ₘ M))
    (hb : Bad G A) (hx : x ∈ A.head?) (hy : y ∈ A.getLast?) (deg : d G x = d G y)
    (full : ∀ v, G.Adj x v → v ∈ A) : ∀ v, G.Adj y v → v ∈ A := by
  classical
  have nd := h.1.nodup.1
  have pA := h.1.1 _ (Multiset.mem_cons_self _ _)
  have key : (G.neighborFinset x).card ≤ ((G.neighborFinset y).filter (· ∈ A)).card := by
    refine Finset.card_le_card_of_forall_subsingleton
      (fun z w => ∃ s t, A = s ++ w :: z :: t) ?_ ?_
    · intro z hz
      rw [G.mem_neighborFinset] at hz
      have zA := full z hz
      obtain ⟨s, t, rfl⟩ := List.append_of_mem zA
      have hs : s ≠ [] := by
        rintro rfl
        simp at hx
        exact hz.ne hx.symm
      obtain ⟨w, hw⟩ := exists_last hs
      obtain ⟨s', rfl⟩ : ∃ s', s = s' ++ [w] :=
        ⟨s.dropLast, (List.dropLast_append_getLast? w hw).symm⟩
      refine ⟨w, ?_, s', t, by simp⟩
      rw [Finset.mem_filter, G.mem_neighborFinset]
      refine ⟨?_, by simp⟩
      have c := List.isChain_append.1 pA.2
      -- reverse the part before `z`
      have p : Pth G ((s' ++ [w]).reverse ++ z :: t) := by
        refine ⟨by simp, List.isChain_append.2 ⟨(Pth.rev ⟨hs, c.1⟩).2, c.2.1, fun u hu v hv => ?_⟩⟩
        rw [List.getLast?_reverse] at hu
        rw [List.head?_append, Option.mem_def.1 hu] at hx
        simp at hx hv
        subst hx hv
        exact hz
      have k := h.one p (by rw [← Multiset.coe_add, ← Multiset.coe_add, Multiset.coe_reverse])
      rcases bad_of_bd (l := (s' ++ [w]).reverse ++ z :: t) (by rw [← bd_bad hb]; exact k.1) with b | ⟨_, b⟩
      · simp at b
      · refine (b w ?_ y ?_).symm
        · rwa [head_rev_append hs]
        · rwa [last_append (by simp), ← last_append (l := s' ++ [w]) (by simp)]
    · rintro w - z ⟨-, s, t, e⟩ z' ⟨-, s', t', e'⟩
      have n := nd
      rw [e] at n
      have := next_unique _ _ n (e.symm.trans e')
      exact (List.cons.inj this).1
  have cN : ∀ v, (G.neighborFinset v).card = d G v := fun v => by
    unfold d
    rw [Set.ncard_eq_toFinset_card', ← G.neighborFinset_def]
  rw [cN, deg, ← cN] at key
  have e := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) key
  intro v hv
  have : v ∈ (G.neighborFinset y).filter (· ∈ A) := by
    rw [e]; exact (G.mem_neighborFinset y v).2 hv
  exact (Finset.mem_filter.1 this).2

/-- In a regular graph and an optimal cover, either every vertex of a bad path has a neighbour
outside it, or none has. -/
theorem Opt.full {k : ℕ} (reg : ∀ v, d G v = k) {M : Multiset (List V)} {A : List V}
    (h : Opt G (A ::ₘ M)) (hb : Bad G A) {x : V} (hx : x ∈ A) (full : ∀ v, G.Adj x v → v ∈ A) :
    ∀ y ∈ A, ∀ v, G.Adj y v → v ∈ A := by
  have deg : ∀ u v, d G u = d G v := fun u v => (reg u).trans (reg v).symm
  -- from a vertex to all earlier ones
  have back : ∀ (s t : List V) (z : V), A = s ++ z :: t → (∀ v, G.Adj z v → v ∈ A) →
      ∀ y ∈ s, ∀ v, G.Adj y v → v ∈ A := by
    intro s
    induction s using List.reverseRecOn with
    | nil => intro t z _ _ y hy; simp at hy
    | append_singleton s w ih =>
      intro t z e fz
      have fw : ∀ v, G.Adj w v → v ∈ A := by
        have h' := h
        have hb' := hb
        rw [e] at h' hb'
        obtain ⟨b, o⟩ := h'.rotate hb'
        have same : ∀ v, v ∈ z :: t ++ (s ++ [w]) ↔ v ∈ A := fun v => by
          rw [e]; simp only [List.mem_append, List.mem_cons]; tauto
        have := o.full_last b (x := z) (y := w) (by simp) (by
          rw [last_append (by simp), last_append (by simp)]; simp) (deg _ _)
          fun v hv => (same v).2 (fz v hv)
        exact fun v hv => (same v).1 (this v hv)
      intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · exact ih (z :: t) w (by rw [e]; simp) fw y hy
      · simp at hy
        exact hy ▸ fw
  obtain ⟨s, t, e⟩ := List.append_of_mem hx
  -- the first vertex, then the last, then all
  obtain ⟨a, A', rfl⟩ := List.exists_cons_of_ne_nil (h.1.1 _ (Multiset.mem_cons_self _ _)).1
  have fa : ∀ v, G.Adj a v → v ∈ a :: A' := by
    cases s with
    | nil =>
      obtain ⟨rfl, -⟩ := List.cons.inj e
      exact full
    | cons b s =>
      obtain ⟨rfl, -⟩ := List.cons.inj e
      exact back _ t x e full a (by simp)
  obtain ⟨l, hl⟩ := exists_last (l := a :: A') (by simp)
  have fl := h.full_last hb (x := a) (by simp) hl (deg _ _) fa
  have el : a :: A' = (a :: A').dropLast ++ [l] := (List.dropLast_append_getLast? l hl).symm
  intro y hy
  rw [el] at hy
  rcases List.mem_append.1 hy with hy | hy
  · exact back _ [] l el fl y hy
  · simp at hy
    exact hy ▸ fl

/-- The counting contradiction. -/
theorem St.false (five : ∀ v, d G v = 5) (h : St G C Bs T)
    (no : ∀ B ∈ Bs, ∀ x ∈ B, ∀ P ∈ T, ∀ y ∈ P, ¬ G.Adj x y) : False := by
  classical
  have cN : ∀ v, (G.neighborFinset v).card = 5 := fun v => by
    rw [← five v]
    unfold d
    rw [Set.ncard_eq_toFinset_card', ← G.neighborFinset_def]
  -- at least three edges from every piece to `C`
  have three : ∀ B ∈ Bs, 3 ≤ ∑ x ∈ B, (C.bipartiteAbove G.Adj x).card := by
    intro B hB
    obtain ⟨A, J, eA, bA, oA, -, -⟩ := h.wit B hB
    have nd := oA.1.nodup.1
    obtain ⟨x₀, hx₀, y₀, hy₀, a₀⟩ := h.out B hB
    have out : ∀ x ∈ B, ∃ y ∉ B, G.Adj x y := by
      intro x hx
      by_contra k
      push_neg at k
      have mA : ∀ v, v ∈ A ↔ v ∈ B := fun v => by rw [← eA, List.mem_toFinset]
      exact hy₀ ((mA y₀).1 (oA.full five bA ((mA x).2 hx)
        (fun v hv => (mA v).2 (by_contra fun n => k v n hv)) x₀ ((mA x₀).2 hx₀) y₀ a₀))
    rcases bA with one | ⟨len, -⟩
    · have c1 : B.card = 1 := by rw [← eA, List.toFinset_card_of_nodup nd, one]
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 c1
      rw [Finset.sum_singleton]
      have : G.neighborFinset x ⊆ C.bipartiteAbove G.Adj x := by
        intro y hy
        rw [G.mem_neighborFinset] at hy
        obtain ⟨c, hc, -, k⟩ := h.to_centre no hB (Finset.mem_singleton_self x)
          (fun k => hy.ne (Finset.mem_singleton.1 k).symm) hy
        rcases k with rfl | k
        · exact (Finset.mem_bipartiteAbove _).2 ⟨hc, hy⟩
        · rw [c1] at k
          omega
      have := Finset.card_le_card this
      rw [cN] at this
      omega
    · have c3 : 3 ≤ B.card := by rw [← eA, List.toFinset_card_of_nodup nd]; exact len
      calc 3 ≤ B.card := c3
        _ = ∑ _x ∈ B, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun x hx => by
          obtain ⟨y, hy, a⟩ := out x hx
          obtain ⟨c, hc, k, -⟩ := h.to_centre no hB hx hy a
          exact Finset.card_pos.2 ⟨c, (Finset.mem_bipartiteAbove _).2 ⟨hc, k⟩⟩
  have dis : (Bs : Set (Finset V)).PairwiseDisjoint id := by
    intro B hB D hD ne
    refine Finset.disjoint_left.2 fun v (hv : v ∈ B) (hv' : v ∈ D) => ?_
    obtain ⟨A, J, eA, -, oA, -, aD⟩ := h.wit B hB
    obtain ⟨P, hP, a⟩ := aD D hD ne.symm
    rw [← eA, List.mem_toFinset] at hv
    exact oA.1.nodup.2 P (Multiset.mem_add.2 (Or.inl hP)) v hv (a.sub v hv')
  have lower : 3 * Bs.card ≤ ∑ x ∈ Bs.biUnion id, (C.bipartiteAbove G.Adj x).card := by
    rw [Finset.sum_biUnion dis, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum three
  have upper : ∑ x ∈ Bs.biUnion id, (C.bipartiteAbove G.Adj x).card ≤ 5 * C.card := by
    rw [Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow, mul_comm, ← smul_eq_mul,
      ← Finset.sum_const]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [← cN c]
    refine Finset.card_le_card fun x hx => ?_
    rw [G.mem_neighborFinset]
    exact ((Finset.mem_bipartiteBelow _).1 hx).2.symm
  have := h.cnt
  omega

theorem St.no (five : ∀ v, d G v = 5) (n : ℕ) : ∀ (C : Finset V) (Bs : Finset (Finset V))
    (T : Multiset (List V)), T.card = n → St G C Bs T → False := by
  induction n with
  | zero =>
    intro C Bs T hT h
    obtain rfl := Multiset.card_eq_zero.1 hT
    exact h.false five fun _ _ _ _ P hP => absurd hP (Multiset.notMem_zero P)
  | succ n ih =>
    intro C Bs T hT h
    refine h.false five fun B hB x hx P hP y hy xy => ?_
    obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem hP
    obtain ⟨C', Bs', h'⟩ := h.step hB hx hy xy
    exact ih C' Bs' T' (by simpa using hT) h'

/-- In an optimal cover of a 5-regular graph a bad path fills its component. -/
theorem Opt.closed (five : ∀ v, d G v = 5) {M : Multiset (List V)} {A : List V}
    (h : Opt G (A ::ₘ M)) (hb : Bad G A) : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A := by
  classical
  intro x hx y xy
  by_contra k
  refine St.no five _ ∅ {A.toFinset} M rfl ⟨?_, ?_, by simp⟩
  · intro B hB
    obtain rfl := Finset.mem_singleton.1 hB
    exact ⟨A, 0, rfl, hb, by simpa using h, fun P hP => absurd hP (Multiset.notMem_zero P),
      fun D hD ne => absurd (Finset.mem_singleton.1 hD) ne⟩
  · intro B hB
    obtain rfl := Finset.mem_singleton.1 hB
    exact ⟨x, List.mem_toFinset.2 hx, y, fun m => k (List.mem_toFinset.1 m), xy⟩

end Pieces

/-! ### From lists to a graph -/

section Lists

/-- The graph whose edges join consecutive members of a list. -/
def pg : List V → SimpleGraph V
  | [] => ⊥
  | [_] => ⊥
  | a :: b :: l => pg (b :: l) ⊔ edge a b

variable {G : SimpleGraph V}

theorem pg_le : ∀ l : List V, l.IsChain G.Adj → pg l ≤ G
  | [], _ => bot_le
  | [_], _ => bot_le
  | a :: b :: l, h => by
    have k := List.isChain_cons_cons.1 h
    refine sup_le (pg_le (b :: l) k.2) fun x y e => ?_
    rcases (edge_iff k.1.ne).1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact k.1
    · exact k.1.symm

theorem pg_adj : ∀ (s : List V) {t : List V} {u w : V}, (s ++ u :: w :: t).Nodup →
    (pg (s ++ u :: w :: t)).Adj u w
  | [], t, u, w, h => by
    have : u ≠ w := by
      rintro rfl
      simp at h
    exact Or.inr ((edge_iff this).2 (Or.inl ⟨rfl, rfl⟩))
  | [a], t, u, w, h => Or.inl (pg_adj [] (List.nodup_cons.1 h).2)
  | a :: b :: s, t, u, w, h => Or.inl (pg_adj (b :: s) (List.nodup_cons.1 h).2)

theorem add_path {F : SimpleGraph V} (hF : IsLinearForest F) : ∀ l : List V, l.Nodup →
    (∀ v ∈ l, d F v = 0) → IsLinearForest (F ⊔ pg l) ∧ (∀ v ∉ l, d (F ⊔ pg l) v = d F v) ∧
      (∀ x ∈ l.head?, d (F ⊔ pg l) x ≤ 1) ∧ ∀ x ∈ l.getLast?, d (F ⊔ pg l) x ≤ 1
  | [], _, _ => by
    simp only [pg, sup_bot_eq]
    exact ⟨hF, by simp, by simp, by simp⟩
  | [a], _, h0 => by
    have := h0 a (by simp)
    simp only [pg, sup_bot_eq]
    exact ⟨hF, by simp, by simp [this], by simp [this]⟩
  | a :: b :: l, nd, h0 => by
    have nd' := List.nodup_cons.1 nd
    obtain ⟨h1, h2, h3, h4⟩ := add_path hF (b :: l) nd'.2 fun v hv =>
      h0 v (List.mem_cons_of_mem _ hv)
    have ab : a ≠ b := by
      rintro rfl
      exact nd'.1 (by simp)
    have ea : d (F ⊔ pg (b :: l)) a = 0 := (h2 a nd'.1).trans (h0 a (by simp))
    have hb := h3 b (by simp)
    have e : F ⊔ pg (a :: b :: l) = F ⊔ pg (b :: l) ⊔ edge a b := (sup_assoc _ _ _).symm
    rw [e]
    refine ⟨lf_sup ab h1 (by omega) hb fun r => ?_, fun v hv => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · have := reach_pos ab r
      omega
    · rw [List.mem_cons, not_or] at hv
      have vb : v ≠ b := by
        rintro rfl
        exact hv.2 (by simp)
      rw [d_sup_of_ne _ ab hv.1 vb, h2 v hv.2]
    · simp at hx
      subst hx
      have := d_sup_le (F ⊔ pg (b :: l)) ab a
      omega
    · rw [List.getLast?_cons_cons] at hx
      by_cases xb : x = b
      · subst xb
        cases l with
        | nil =>
          have k : d (F ⊔ pg [x]) x = 0 := by
            simp only [pg, sup_bot_eq]
            exact h0 x (by simp)
          have := d_sup_le (F ⊔ pg [x]) ab x
          omega
        | cons c l =>
          exfalso
          rw [List.getLast?_cons_cons] at hx
          exact (List.nodup_cons.1 nd'.2).1 (mem_last hx)
      · have xa : x ≠ a := by
          rintro rfl
          exact nd'.1 (mem_last hx)
        rw [d_sup_of_ne _ ab xa xb]
        exact h4 x hx

theorem to_graph (M : Multiset (List V)) : (∀ l ∈ M, Pth G l) → (vs M).Nodup →
    ∃ F ≤ G, IsLinearForest F ∧ (∀ v ∉ vs M, d F v = 0) ∧ ∀ l ∈ M,
      (∀ x ∈ l.head?, d F x ≤ 1) ∧ (∀ x ∈ l.getLast?, d F x ≤ 1) ∧
      ∀ s t u w, l = s ++ u :: w :: t → F.Adj u w := by
  induction M using Multiset.induction_on with
  | empty =>
    intro _ _
    have hb : IsLinearForest (⊥ : SimpleGraph V) := isLinearForest_bot
    refine ⟨⊥, bot_le, hb, fun v _ => ?_, fun l hl => absurd hl (Multiset.notMem_zero l)⟩
    by_contra k
    obtain ⟨y, hy⟩ := exists_adj (Nat.one_le_iff_ne_zero.2 k)
    exact hy
  | cons a M ih =>
    intro hp nd
    rw [vs_cons, Multiset.nodup_add] at nd
    obtain ⟨F, h1, h2, h3, h4⟩ := ih (fun l hl => hp l (Multiset.mem_cons_of_mem hl)) nd.2.1
    have na : a.Nodup := Multiset.coe_nodup.1 nd.1
    have pa := hp a (Multiset.mem_cons_self _ _)
    obtain ⟨k1, k2, k3, k4⟩ := add_path h2 a na fun v hv =>
      h3 v fun m => Multiset.disjoint_left.1 nd.2.2 (Multiset.mem_coe.2 hv) m
    refine ⟨F ⊔ pg a, sup_le h1 (pg_le a pa.2), k1, fun v hv => ?_, fun l hl => ?_⟩
    · rw [vs_cons, Multiset.mem_add, not_or] at hv
      rw [k2 v fun m => hv.1 (Multiset.mem_coe.2 m)]
      exact h3 v hv.2
    · rcases Multiset.mem_cons.1 hl with rfl | hl
      · refine ⟨k3, k4, fun s t u w e => Or.inr ?_⟩
        subst e
        exact pg_adj s na
      · obtain ⟨m1, m2, m3⟩ := h4 l hl
        have off : ∀ x ∈ l, x ∉ a := by
          intro x hx k
          refine Multiset.disjoint_left.1 nd.2.2 (Multiset.mem_coe.2 k) ?_
          obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem hl
          rw [vs_cons]
          exact Multiset.mem_add.2 (Or.inl (Multiset.mem_coe.2 hx))
        refine ⟨fun x hx => ?_, fun x hx => ?_, fun s t u w e => Or.inl (m3 s t u w e)⟩
        · rw [k2 x (off x (mem_head hx))]; exact m1 x hx
        · rw [k2 x (off x (mem_last hx))]; exact m2 x hx

/-- Ends of different paths of an optimal cover are not adjacent. -/
theorem Opt.ends_apart {M : Multiset (List V)} {a b : List V} (h : Opt G (a ::ₘ b ::ₘ M))
    {u v : V} (hu : u ∈ a.head? ∨ u ∈ a.getLast?) (hv : v ∈ b.head? ∨ v ∈ b.getLast?) :
    ¬ G.Adj u v := by
  intro uv
  have pa := h.1.1 _ (Multiset.mem_cons_self _ _)
  have pb := h.1.1 b (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  obtain ⟨a', pa', ea, ua⟩ : ∃ a', Pth G a' ∧ (a' : Multiset V) = a ∧ u ∈ a'.getLast? := by
    rcases hu with hu | hu
    · exact ⟨a.reverse, pa.rev, Multiset.coe_reverse a, by rwa [List.getLast?_reverse]⟩
    · exact ⟨a, pa, rfl, hu⟩
  obtain ⟨b', pb', eb, vb⟩ : ∃ b', Pth G b' ∧ (b' : Multiset V) = b ∧ v ∈ b'.head? := by
    rcases hv with hv | hv
    · exact ⟨b, pb, rfl, hv⟩
    · exact ⟨b.reverse, pb.rev, Multiset.coe_reverse b, by rwa [List.head?_reverse]⟩
  refine h.no_merge (a' := a' ++ b') ⟨by simp [pa'.1], List.isChain_append.2
    ⟨pa'.2, pb'.2, fun x hx y hy => ?_⟩⟩ (by rw [← Multiset.coe_add, ea, eb])
  rw [Option.mem_def] at hx hy ua vb
  obtain rfl := Option.some_inj.1 (ua.symm.trans hx)
  obtain rfl := Option.some_inj.1 (vb.symm.trans hy)
  exact uv

end Lists

/-! ### Five-regular graphs -/

theorem five_regular (G : SimpleGraph V) (five : ∀ v, d G v = 5) :
    HasLinearForestDecomposition G 3 := by
  classical
  obtain ⟨M, hM⟩ := exists_opt G
  have ndM : (vs M).Nodup := hM.1.2 ▸ Finset.univ.nodup
  obtain ⟨F, FG, lF, -, hF⟩ := to_graph M hM.1.1 ndM
  -- paths through a vertex
  have same : ∀ l ∈ M, ∀ l' ∈ M, ∀ v, v ∈ l → v ∈ l' → l = l' := by
    intro l hl l' hl' v h1 h2
    by_contra ne
    obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem hl
    rcases Multiset.mem_cons.1 hl' with e | hl'
    · exact ne e.symm
    · exact hM.1.nodup.2 l' hl' v h1 h2
  have closed : ∀ l ∈ M, Bad G l → ∀ x ∈ l, ∀ y, G.Adj x y → y ∈ l := by
    intro l hl hb
    obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem hl
    exact hM.closed five hb
  have nod : ∀ l ∈ M, l.Nodup := by
    intro l hl
    obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem hl
    exact hM.1.nodup.1
  have long : ∀ l ∈ M, 2 ≤ l.length := by
    intro l hl
    have := List.length_pos_iff.2 (hM.1.1 l hl).1
    by_contra k
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 (show l.length = 1 by omega)
    obtain ⟨y, hy⟩ := exists_adj (show 1 ≤ d G v by rw [five]; omega)
    have := closed _ hl (Or.inl rfl) v (by simp) y hy
    simp at this
    exact hy.ne this.symm
  -- neighbours along the path
  have nbr : ∀ l ∈ M, ∀ s r v, l = s ++ v :: r →
      (r ≠ [] → ∃ w ∈ r, F.Adj v w) ∧ (s ≠ [] → ∃ w ∈ s, F.Adj v w) := by
    intro l hl s r v e
    have adj := (hF l hl).2.2
    constructor
    · intro hr
      obtain ⟨w, t, rfl⟩ := List.exists_cons_of_ne_nil hr
      exact ⟨w, by simp, adj s t v w e⟩
    · intro hs
      obtain ⟨w, hw⟩ := exists_last hs
      have e' : s = s.dropLast ++ [w] := (List.dropLast_append_getLast? w hw).symm
      refine ⟨w, mem_last hw, (adj s.dropLast r w v ?_).symm⟩
      have k : s.dropLast ++ w :: v :: r = (s.dropLast ++ [w]) ++ v :: r := by simp
      rw [k, ← e', e]
  have pos : ∀ v, 1 ≤ d F v := by
    intro v
    obtain ⟨l, hl, hv⟩ := hM.1.mem v
    obtain ⟨s, r, e⟩ := List.append_of_mem hv
    have k := nbr l hl s r v e
    by_cases hr : r = []
    · by_cases hs : s = []
      · have := long l hl
        rw [e, hr, hs] at this
        simp at this
      · obtain ⟨w, -, a⟩ := k.2 hs
        exact d_pos a
    · obtain ⟨w, -, a⟩ := k.1 hr
      exact d_pos a
  have isEnd : ∀ l ∈ M, ∀ v ∈ l, d F v = 1 → v ∈ l.head? ∨ v ∈ l.getLast? := by
    intro l hl v hv h1
    obtain ⟨s, r, e⟩ := List.append_of_mem hv
    have k := nbr l hl s r v e
    by_cases hr : r = []
    · right
      rw [e, hr]; simp
    by_cases hs : s = []
    · left
      rw [e, hs]; simp
    exfalso
    obtain ⟨w, hw, a⟩ := k.1 hr
    obtain ⟨w', hw', a'⟩ := k.2 hs
    have nd := nod l hl
    rw [e, List.nodup_append] at nd
    have : w ≠ w' := fun q => nd.2.2 w' hw' w (List.mem_cons_of_mem _ hw) q.symm
    have := two_le_d this a a'
    omega
  have two : ∀ v, d F v ≤ 2 := lF.2
  let H := G \ F
  have par : Par G F H := ⟨fun x y a b => b.2 a, fun x y => by
    have := @FG x y
    change G.Adj x y ↔ F.Adj x y ∨ (G.Adj x y ∧ ¬ F.Adj x y)
    tauto⟩
  have deg : ∀ v, d F v + d H v = 5 := fun v => (par.d_add v).trans (five v)
  -- adjacent vertices of degree four are the two ends of a bad path
  have pair : ∀ u v, H.Adj u v → d H u = 4 → d H v = 4 → ∃ l ∈ M, Bad G l ∧ 3 ≤ l.length ∧
      ((u ∈ l.head? ∧ v ∈ l.getLast?) ∨ (v ∈ l.head? ∧ u ∈ l.getLast?)) := by
    intro u v uv hu hv
    have du := deg u
    have dv := deg v
    obtain ⟨l, hl, ul⟩ := hM.1.mem u
    obtain ⟨l', hl', vl⟩ := hM.1.mem v
    have eu := isEnd l hl u ul (by omega)
    have ev := isEnd l' hl' v vl (by omega)
    have e : l = l' := by
      by_contra ne
      obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem hl
      rcases Multiset.mem_cons.1 hl' with e | hl''
      · exact ne e.symm
      obtain ⟨M'', rfl⟩ := Multiset.exists_cons_of_mem hl''
      exact hM.ends_apart eu ev uv.1
    subst e
    have ends : (u ∈ l.head? ∧ v ∈ l.getLast?) ∨ (v ∈ l.head? ∧ u ∈ l.getLast?) := by
      rcases eu with eu | eu <;> rcases ev with ev | ev
      · rw [Option.mem_def] at eu ev
        exact absurd (Option.some_inj.1 (eu.symm.trans ev)) uv.1.ne
      · exact Or.inl ⟨eu, ev⟩
      · exact Or.inr ⟨ev, eu⟩
      · rw [Option.mem_def] at eu ev
        exact absurd (Option.some_inj.1 (eu.symm.trans ev)) uv.1.ne
    have three : 3 ≤ l.length := by
      by_contra k
      have := long l hl
      obtain ⟨a, b, e⟩ := List.length_eq_two.1 (show l.length = 2 by omega)
      have ab := (hF l hl).2.2 [] [] a b (by rw [e]; rfl)
      rw [e] at ends
      simp at ends
      rcases ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact uv.2 ab
      · exact uv.2 ab.symm
    refine ⟨l, hl, Or.inr ⟨three, fun x hx y hy => ?_⟩, three, ends⟩
    rw [Option.mem_def] at hx hy
    rcases ends with ⟨p, q⟩ | ⟨p, q⟩
    · obtain rfl := Option.some_inj.1 (hx.symm.trans p)
      obtain rfl := Option.some_inj.1 (hy.symm.trans q)
      exact uv.1
    · obtain rfl := Option.some_inj.1 (hx.symm.trans p)
      obtain rfl := Option.some_inj.1 (hy.symm.trans q)
      exact uv.1.symm
  -- one star at the first vertex of each bad path
  let S : V → Prop := fun s => ∃ l ∈ M, Bad G l ∧ s ∈ l.head?
  let W : V → V → Prop := fun x s => S s ∧ H.Adj x s ∧ d H x = 3
  have uni : ∀ x s s', W x s → W x s' → s = s' := by
    rintro x s s' ⟨⟨l, hl, bl, h1⟩, a, -⟩ ⟨⟨l', hl', bl', h1'⟩, a', -⟩
    have x1 := closed l hl bl s (mem_head h1) x a.1.symm
    have x2 := closed l' hl' bl' s' (mem_head h1') x a'.1.symm
    obtain rfl := same l hl l' hl' x x1 x2
    rw [Option.mem_def] at h1 h1'
    exact Option.some_inj.1 (h1.symm.trans h1')
  let f : V → Option V := fun x => if h : ∃ s, W x s then some h.choose else none
  have hf : ∀ x s, f x = some s ↔ W x s := by
    intro x s
    by_cases h : ∃ s, W x s
    · have e : f x = some h.choose := dif_pos h
      rw [e, Option.some_inj]
      exact ⟨fun k => k ▸ h.choose_spec, fun k => uni x _ _ h.choose_spec k⟩
    · have e : f x = none := dif_neg h
      rw [e]
      exact ⟨fun k => by simp at k, fun k => absurd ⟨s, k⟩ h⟩
  have dS : ∀ s, S s → d H s = 4 := by
    rintro s ⟨l, hl, -, h1⟩
    have := (hF l hl).1 s h1
    have := pos s
    have := deg s
    omega
  have fibre : ∀ s, S s → {x | f x = some s}.ncard = 3 := by
    intro s hs
    have h4 := dS s hs
    obtain ⟨l, hl, bl, h1⟩ := hs
    have h3 : 3 ≤ l.length := by
      rcases bl with k | k
      · have := long l hl
        omega
      · exact k.1
    have cl : ∀ x ∈ l.head?, ∀ y ∈ l.getLast?, G.Adj x y := by
      rcases bl with k | k
      · omega
      · exact k.2
    obtain ⟨t, ht⟩ := exists_last (hM.1.1 l hl).1
    have st : H.Adj s t := by
      refine ⟨cl s h1 t ht, fun k => ?_⟩
      -- the only neighbour of `s` in `F` is the second vertex
      obtain ⟨a, b, r, e⟩ : ∃ a b r, l = a :: b :: r := by
        match l, h3 with
        | a :: b :: r, _ => exact ⟨a, b, r, rfl⟩
      have hr : r ≠ [] := by
        rintro rfl
        rw [e] at h3
        simp at h3
      have ab := (hF l hl).2.2 [] r a b (by rw [e]; rfl)
      rw [e] at h1 ht
      simp at h1
      subst h1
      have d1 := (hF l hl).1 a (by rw [e]; simp)
      obtain rfl := eq_of_d_le_one d1 ab k
      rw [List.getLast?_cons_cons, last_cons hr] at ht
      have nd := nod l hl
      rw [e] at nd
      exact (List.nodup_cons.1 (List.nodup_cons.1 nd).2).1 (mem_last ht)
    have dt : d H t = 4 := by
      have := (hF l hl).2.1 t ht
      have := pos t
      have := deg t
      omega
    have e : {x | f x = some s} = H.neighborSet s \ {t} := by
      ext x
      change f x = some s ↔ H.Adj s x ∧ ¬ x = t
      rw [hf]
      constructor
      · rintro ⟨-, a, h⟩
        refine ⟨a.symm, ?_⟩
        rintro rfl
        omega
      · rintro ⟨a, ne⟩
        refine ⟨⟨l, hl, bl, h1⟩, a.symm, ?_⟩
        by_contra k
        have : d H x = 4 := by
          have := two x
          have := pos x
          have := deg x
          omega
        obtain ⟨l', hl', -, -, h5⟩ := pair s x a h4 this
        have sl' : s ∈ l' := by
          rcases h5 with h5 | h5
          · exact mem_head h5.1
          · exact mem_last h5.2
        obtain rfl := same l hl l' hl' s (mem_head h1) sl'
        rw [Option.mem_def] at h1 ht
        rcases h5 with ⟨-, h5⟩ | ⟨h5, -⟩
        · exact ne (Option.some_inj.1 ((Option.mem_def.1 h5).symm.trans ht))
        · exact a.ne (Option.some_inj.1 (h1.symm.trans (Option.mem_def.1 h5)))
    have := Set.ncard_sdiff_singleton_add_one (show t ∈ H.neighborSet s from st) (Set.toFinite _)
    rw [← e] at this
    unfold d at h4
    omega
  obtain ⟨A, B, D⟩ := independent_two H (fun v => by
    have := two v
    have := pos v
    have := deg v
    omega) f ⟨fun x s h => by
      have k := (hf x s).1 h
      exact ⟨k.2.2, dS s k.1, k.2.1⟩, fun x s h => fibre s ((hf x s).1 h).1⟩ (by
    intro u v uv hu hv
    obtain ⟨l, hl, bl, -, h⟩ := pair u v uv hu hv
    have ne : ∀ s, S s → ∃ x, f x = some s := by
      intro s hs
      have := fibre s hs
      obtain ⟨x, hx⟩ := (Set.ncard_pos (Set.toFinite _)).1 (show 0 < {x | f x = some s}.ncard by omega)
      exact ⟨x, hx⟩
    rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl (ne u ⟨l, hl, bl, h⟩)
    · exact Or.inr (ne v ⟨l, hl, bl, h⟩))
  refine ⟨![F, A, B], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨lF, FG⟩
    · exact ⟨D.1, fun x y h => ((D.2.2.2 x y).2 (Or.inl h)).1⟩
    · exact ⟨D.2.1, fun x y h => ((D.2.2.2 x y).2 (Or.inr h)).1⟩
  · intro x y
    have p1 := par.1 x y
    have p2 := D.2.2.1 x y
    have p3 := D.2.2.2 x y
    rw [par.2 x y, p3]
    rw [p3] at p1
    constructor
    · rintro (h | h | h)
      · have n1 : ¬ A.Adj x y := by tauto
        have n2 : ¬ B.Adj x y := by tauto
        refine ⟨0, h, fun i hi => ?_⟩
        fin_cases i
        · rfl
        · exact absurd hi n1
        · exact absurd hi n2
      · have n1 : ¬ F.Adj x y := by tauto
        have n2 : ¬ B.Adj x y := by tauto
        refine ⟨1, h, fun i hi => ?_⟩
        fin_cases i
        · exact absurd hi n1
        · rfl
        · exact absurd hi n2
      · have n1 : ¬ F.Adj x y := by tauto
        have n2 : ¬ A.Adj x y := by tauto
        refine ⟨2, h, fun i hi => ?_⟩
        fin_cases i
        · exact absurd hi n1
        · exact absurd hi n2
        · rfl
    · rintro ⟨i, hi, -⟩
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr hi)


end OMA.IndependentQ

theorem omaChildProof1 :
    OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1_H2_R2.H2 := by
  intro V _ G five
  exact OMA.IndependentQ.five_regular G five

end

section

/-!
Every finite 6-regular graph decomposes into four linear forests.

This is the case of degree six of a theorem of Enomoto and Peroche (The linear arboricity of some
regular graphs, 1984).  Independent proof.

1. Colour the edges of a longest trail alternately, remove them and repeat.  A longest trail in a
   graph with even degrees is closed and uses every edge of its component.  So the graph splits
   into two graphs whose degrees agree up to 2, and in each component at most one vertex has the
   larger degree in a given colour.
2. From degree six this gives two graphs of maximum degree three, apart from at most one vertex of
   degree four in each component.  Each of them decomposes into two linear forests, by induction
   on the number of edges: one missing edge is put back and may move, never returning to a vertex
   that it has visited.
-/

namespace OMA.SixRegularLinearForests
open LinearArboricityConjecture SimpleGraph

variable {V : Type} [Fintype V]

/-- The number of neighbours. -/
noncomputable def d (F : SimpleGraph V) (x : V) : ℕ := (F.neighborSet x).ncard

/-- `G` is the edge-disjoint union of the linear forests `A` and `B`. -/
def Dec (G A B : SimpleGraph V) : Prop :=
  IsLinearForest A ∧ IsLinearForest B ∧ (∀ x y, A.Adj x y → ¬ B.Adj x y) ∧
    ∀ x y, G.Adj x y ↔ A.Adj x y ∨ B.Adj x y

theorem Dec.symm {G A B : SimpleGraph V} (h : Dec G A B) : Dec G B A :=
  ⟨h.2.1, h.1, fun x y b a => h.2.2.1 x y a b, fun x y => (h.2.2.2 x y).trans or_comm⟩

theorem d_mono {F K : SimpleGraph V} (h : F ≤ K) (x : V) : d F x ≤ d K x :=
  Set.ncard_le_ncard (fun _ hy => h hy) (Set.toFinite _)

theorem d_congr {F K : SimpleGraph V} {x : V} (h : ∀ y, F.Adj x y ↔ K.Adj x y) : d F x = d K x :=
  congrArg Set.ncard (Set.ext h)

theorem d_pos {F : SimpleGraph V} {x y : V} (h : F.Adj x y) : 1 ≤ d F x :=
  (Set.ncard_pos (Set.toFinite _)).2 ⟨y, h⟩

theorem exists_adj {F : SimpleGraph V} {x : V} (h : 1 ≤ d F x) : ∃ y, F.Adj x y :=
  (Set.ncard_pos (Set.toFinite _)).1 h

theorem eq_of_d_le_one {F : SimpleGraph V} {x a b : V} (h : d F x ≤ 1) (ha : F.Adj x a)
    (hb : F.Adj x b) : a = b :=
  (Set.ncard_le_one (Set.toFinite _)).1 h a ha b hb

theorem eq_of_d_le_two {F : SimpleGraph V} {x s a b : V} (h : d F x ≤ 2) (hs : F.Adj x s)
    (ha : F.Adj x a) (hb : F.Adj x b) (sa : a ≠ s) (sb : b ≠ s) : a = b := by
  classical
  by_contra ab
  have : ({s, a, b} : Set V).ncard ≤ d F x :=
    Set.ncard_le_ncard (by rintro _ (rfl | rfl | rfl) <;> assumption) (Set.toFinite _)
  rw [Set.ncard_eq_three.2 ⟨s, a, b, sa.symm, sb.symm, ab, rfl⟩] at this
  omega

theorem edge_iff {a b x y : V} (ab : a ≠ b) :
    (edge a b).Adj x y ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  rw [edge_adj]
  constructor
  · rintro ⟨h, -⟩; exact h
  · rintro h
    refine ⟨h, ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ab
    · exact ab.symm

theorem d_sup_le (F : SimpleGraph V) {a b : V} (ab : a ≠ b) (x : V) :
    d (F ⊔ edge a b) x ≤ d F x + 1 := by
  by_cases xa : x = a
  · subst xa
    refine (Set.ncard_le_ncard (t := insert b (F.neighborSet x)) ?_ (Set.toFinite _)).trans
      (Set.ncard_insert_le _ _)
    intro y hy
    rcases hy with h | h
    · exact Or.inr h
    · rcases (edge_iff ab).1 h with h | h
      · exact Or.inl h.2
      · exact absurd h.1 ab
  · refine (Set.ncard_le_ncard (t := insert a (F.neighborSet x)) ?_ (Set.toFinite _)).trans
      (Set.ncard_insert_le _ _)
    intro y hy
    rcases hy with h | h
    · exact Or.inr h
    · rcases (edge_iff ab).1 h with h | h
      · exact absurd h.1 xa
      · exact Or.inl h.2

theorem d_sup_of_ne (F : SimpleGraph V) {a b x : V} (ab : a ≠ b) (xa : x ≠ a) (xb : x ≠ b) :
    d (F ⊔ edge a b) x = d F x := by
  refine d_congr fun y => ?_
  rw [sup_adj, edge_iff ab]
  tauto

theorem d_sdiff_of_ne (F : SimpleGraph V) {a b x : V} (ab : a ≠ b) (xa : x ≠ a) (xb : x ≠ b) :
    d (F \ edge a b) x = d F x := by
  refine d_congr fun y => ?_
  rw [sdiff_adj, edge_iff ab]
  tauto

theorem d_sdiff_left {F : SimpleGraph V} {a b : V} (h : F.Adj a b) :
    d (F \ edge a b) a + 1 = d F a := by
  have e : (F \ edge a b).neighborSet a = F.neighborSet a \ {b} := by
    ext y
    change (F \ edge a b).Adj a y ↔ F.Adj a y ∧ ¬ y = b
    rw [sdiff_adj, edge_iff h.ne]
    have := h.ne
    tauto
  unfold d
  rw [e]
  exact Set.ncard_sdiff_singleton_add_one h (Set.toFinite _)

theorem edge_swap (a b : V) : edge a b = edge b a := by
  ext x y
  rw [edge_adj, edge_adj]
  tauto

theorem d_sdiff_right {F : SimpleGraph V} {a b : V} (h : F.Adj a b) :
    d (F \ edge a b) b + 1 = d F b := by
  rw [edge_swap]
  exact d_sdiff_left h.symm

theorem Dec.d_add {G A B : SimpleGraph V} (h : Dec G A B) (x : V) : d A x + d B x = d G x := by
  have e : G.neighborSet x = A.neighborSet x ∪ B.neighborSet x := Set.ext (h.2.2.2 x)
  unfold d
  rw [e, Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
  exact Set.disjoint_left.2 (h.2.2.1 x)

theorem lf_anti {F K : SimpleGraph V} (h : F ≤ K) (hK : IsLinearForest K) : IsLinearForest F :=
  ⟨hK.1.anti h, fun v => (d_mono h v).trans (hK.2 v)⟩

theorem lf_sup {F : SimpleGraph V} {a b : V} (ab : a ≠ b) (hF : IsLinearForest F)
    (ha : d F a ≤ 1) (hb : d F b ≤ 1) (hr : ¬ F.Reachable a b) :
    IsLinearForest (F ⊔ edge a b) := by
  refine ⟨hF.1.sup_edge_of_not_reachable hr, fun x => ?_⟩
  change d (F ⊔ edge a b) x ≤ 2
  by_cases xa : x = a
  · subst xa
    have := d_sup_le F ab x
    omega
  by_cases xb : x = b
  · subst xb
    have := d_sup_le F ab x
    omega
  rw [d_sup_of_ne F ab xa xb]
  exact hF.2 x

theorem reach_pos {F : SimpleGraph V} {a b : V} (ab : a ≠ b) (h : F.Reachable a b) :
    1 ≤ d F a := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => exact absurd rfl ab
  | cons h _ => exact d_pos h

/-- Put the missing edge into the first forest. -/
theorem Dec.put {G A B : SimpleGraph V} {a b : V} (h : Dec (G \ edge a b) A B) (ab : G.Adj a b)
    (hA : IsLinearForest (A ⊔ edge a b)) : Dec G (A ⊔ edge a b) B := by
  refine ⟨hA, h.2.1, ?_, ?_⟩
  · intro x y hx hy
    rcases hx with hx | hx
    · exact h.2.2.1 x y hx hy
    · exact ((h.2.2.2 x y).2 (Or.inr hy)).2 hx
  · intro x y
    have := h.2.2.2 x y
    rw [sdiff_adj] at this
    rw [sup_adj]
    have g : (edge a b).Adj x y → G.Adj x y := by
      rw [edge_iff ab.ne]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ab
      · exact ab.symm
    tauto

/-- Take an edge out of the first forest. -/
theorem Dec.take {G A B : SimpleGraph V} {a b : V} (h : Dec G A B) (ab : A.Adj a b) :
    Dec (G \ edge a b) (A \ edge a b) B := by
  refine ⟨lf_anti sdiff_le h.1, h.2.1, fun x y hx => h.2.2.1 x y hx.1, fun x y => ?_⟩
  have := h.2.2.2 x y
  rw [sdiff_adj, sdiff_adj]
  have g : (edge a b).Adj x y → ¬ B.Adj x y := by
    rw [edge_iff ab.ne]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact h.2.2.1 _ _ ab
    · exact h.2.2.1 _ _ ab.symm
  tauto

/-- Two paths that leave `w` without using its neighbour `s` and stop at vertices with one
neighbour stop at the same vertex. -/
theorem ends_aux {F : SimpleGraph V} (two : ∀ x, d F x ≤ 2) {w v : V} (p : F.Walk w v) :
    ∀ {x s : V} (q : F.Walk w x), p.IsPath → q.IsPath → F.Adj w s → s ∉ p.support →
      s ∉ q.support → d F v ≤ 1 → d F x ≤ 1 → v = x := by
  induction p with
  | nil =>
    intro x s q _ _ ws _ sq hv _
    cases q with
    | nil => rfl
    | cons h q =>
      refine absurd ?_ sq
      rw [eq_of_d_le_one hv ws h]
      simp
  | cons h p ih =>
    intro x s q hp hq ws sp sq hv hx
    cases q with
    | nil =>
      refine absurd ?_ sp
      rw [eq_of_d_le_one hx ws h]
      simp
    | cons h' q =>
      rw [Walk.cons_isPath_iff] at hp hq
      rw [Walk.support_cons, List.mem_cons, not_or] at sp sq
      have e := eq_of_d_le_two (two _) ws h h'
        (fun e => sp.2 (e ▸ p.start_mem_support)) (fun e => sq.2 (e ▸ q.start_mem_support))
      subst e
      exact ih q hp.1 hq.1 h.symm hp.2 hq.2 hv hx

/-- A component of a linear forest does not have three ends. -/
theorem ends {F : SimpleGraph V} (two : ∀ x, d F x ≤ 2) {u v x : V} (hu : d F u ≤ 1)
    (hv : d F v ≤ 1) (hx : d F x ≤ 1) (uv : u ≠ v) (ux : u ≠ x) (rv : F.Reachable u v)
    (rx : F.Reachable u x) : v = x := by
  obtain ⟨p, hp⟩ := rv.exists_isPath
  obtain ⟨q, hq⟩ := rx.exists_isPath
  cases p with
  | nil => exact absurd rfl uv
  | cons h p =>
    cases q with
    | nil => exact absurd rfl ux
    | cons h' q =>
      have e := eq_of_d_le_one hu h h'
      subst e
      rw [Walk.cons_isPath_iff] at hp hq
      exact ends_aux two p q hp.1 hq.1 h.symm hp.2 hq.2 hv hx

theorem exists_adj_ne {F : SimpleGraph V} {x : V} (h : 2 ≤ d F x) (z : V) :
    ∃ y, F.Adj x y ∧ y ≠ z :=
  Set.exists_ne_of_one_lt_ncard h z

/-- Both forests join `v` to `u`: move an edge at `u` to make room. -/
theorem joined (G : SimpleGraph V) {A B : SimpleGraph V} {v u x : V} (vu : G.Adj v u)
    (D : Dec (G \ edge v u) A B) (jA : A.Reachable v u) (jB : B.Reachable v u)
    (Av : d A v = 1) (Au : d A u = 1) (Bv : d B v = 1) (Bu : d B u = 1) (ux : A.Adj u x)
    (tx : d G x ≤ 3) : ∃ A' B', Dec G A' B' := by
  have ne := vu.ne
  have uxne := ux.ne
  have Gux : (G \ edge v u).Adj u x := (D.2.2.2 u x).2 (Or.inl ux)
  have xv : x ≠ v := by
    rintro rfl
    exact Gux.2 ((edge_iff ne).2 (Or.inr ⟨rfl, rfl⟩))
  have T := D.take ux
  rw [sdiff_right_comm] at T
  have ru := d_sdiff_left ux
  have rv := d_mono (sdiff_le : A \ edge u x ≤ A) v
  have hA : IsLinearForest (A \ edge u x ⊔ edge v u) := by
    refine lf_sup ne T.1 (by omega) (by omega) fun r => ?_
    have := reach_pos ne.symm r.symm
    omega
  have vu' : (G \ edge u x).Adj v u := by
    refine ⟨vu, fun h => ?_⟩
    rcases (edge_iff uxne).1 h with h | h
    · exact ne h.1
    · exact xv h.1.symm
  have P := T.put vu' hA
  have Ax : ¬ d A x ≤ 1 := fun h =>
    xv (ends D.1.2 (by omega) (by omega) h ne.symm uxne jA.symm ux.reachable).symm
  have sx := D.d_add x
  have gx := d_mono (sdiff_le : G \ edge v u ≤ G) x
  have hB : IsLinearForest (B ⊔ edge u x) :=
    lf_sup uxne D.2.1 (by omega) (by omega) fun r =>
      xv (ends D.2.1.2 (by omega) (by omega) (by omega) ne.symm uxne jB.symm r).symm
  exact ⟨_, _, P.symm.put Gux.1 hB⟩

/-- Put the missing edge `vu` back.  `S` is the set of vertices already visited.  One vertex `z`
may have degree four if it has been visited already and is not an end of the missing edge. -/
theorem fill (G : SimpleGraph V) (z : V) (R : V → Prop) (cl : ∀ x y, R x → G.Adj x y → R y)
    (three' : ∀ x, R x → x ≠ z → d G x ≤ 3) (n : ℕ) :
    ∀ (S : Set V) (v u : V) (A B : SimpleGraph V), Sᶜ.ncard = n → R v →
      (d G z ≤ 3 ∨ (z ∈ S ∧ v ≠ z)) → G.Adj v u → v ∈ S → u ∉ S →
      Dec (G \ edge v u) A B →
      (∀ x ∈ S, x ≠ v → ∀ y ∉ S, (A.Adj x y → 2 ≤ d A x) ∧ (B.Adj x y → 2 ≤ d B x)) →
      ∃ A' B', Dec G A' B' := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S v u A B hn Rv hz vu vS uS D inv
  have ne := vu.ne
  have Ru := cl v u Rv vu
  have tv : d G v ≤ 3 := by
    by_cases h : v = z
    · rcases hz with hz | hz
      · exact h ▸ hz
      · exact absurd h hz.2
    · exact three' v Rv h
  have tu : d G u ≤ 3 := by
    by_cases h : u = z
    · rcases hz with hz | hz
      · exact h ▸ hz
      · exact absurd (h ▸ hz.1) uS
    · exact three' u Ru h
  -- the main case, stated for both orders of the two colours
  have key : ∀ A B : SimpleGraph V, Dec (G \ edge v u) A B →
      (∀ x ∈ S, x ≠ v → ∀ y ∉ S, (A.Adj x y → 2 ≤ d A x) ∧ (B.Adj x y → 2 ≤ d B x)) →
      2 ≤ d A u → 2 ≤ d B v → ∃ A' B', Dec G A' B' := by
    intro A B D inv hu hv
    have su := D.d_add u
    have sv := D.d_add v
    have gu := d_sdiff_right vu
    have gv := d_sdiff_left vu
    obtain ⟨a, ua, az⟩ := exists_adj_ne hu z
    have uane := ua.ne
    have Gua : (G \ edge v u).Adj u a := (D.2.2.2 u a).2 (Or.inl ua)
    have av : a ≠ v := by
      rintro rfl
      exact Gua.2 ((edge_iff ne).2 (Or.inr ⟨rfl, rfl⟩))
    have T := D.take ua
    rw [sdiff_right_comm] at T
    have ru := d_sdiff_left ua
    have rv := d_mono (sdiff_le : A \ edge u a ≤ A) v
    have hA : IsLinearForest (A \ edge u a ⊔ edge v u) := by
      refine lf_sup ne T.1 (by omega) (by omega) fun r => ?_
      have := reach_pos ne r
      omega
    have vu' : (G \ edge u a).Adj v u := by
      refine ⟨vu, fun h => ?_⟩
      rcases (edge_iff uane).1 h with h | h
      · exact ne h.1
      · exact av h.1.symm
    have P := T.put vu' hA
    by_cases ha : d B a ≤ 1
    · have hB : IsLinearForest (B ⊔ edge u a) := by
        refine lf_sup uane D.2.1 (by omega) ha fun r => ?_
        have := reach_pos uane r
        omega
      exact ⟨_, _, P.symm.put Gua.1 hB⟩
    · have sa := D.d_add a
      have ga := d_mono (sdiff_le : G \ edge v u ≤ G) a
      have ta := three' a (cl u a Ru Gua.1) az
      have aS : a ∉ S := fun h => by
        have := (inv a h av u uS).1 ua.symm
        omega
      refine ih _ ?_ (insert u S) u a _ B rfl Ru ?_ Gua.1 (Set.mem_insert _ _) ?_ P ?_
      · rw [← hn]
        refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
        refine ⟨Set.compl_subset_compl.2 (Set.subset_insert _ _), fun h => ?_⟩
        exact h uS (Set.mem_insert _ _)
      · rcases hz with hz | hz
        · exact Or.inl hz
        · exact Or.inr ⟨Or.inr hz.1, fun h => uS (h ▸ hz.1)⟩
      · rintro (h | h)
        · exact uane h.symm
        · exact aS h
      · intro x hx xu y hy
        have yu : y ≠ u := fun h => hy (Or.inl h)
        have yS : y ∉ S := fun h => hy (Or.inr h)
        have xS : x ∈ S := hx.resolve_left xu
        by_cases xv : x = v
        · subst xv
          refine ⟨fun h => ?_, fun _ => hv⟩
          exfalso
          rcases h with h | h
          · have := d_pos h.1
            omega
          · rcases (edge_iff ne).1 h with h | h
            · exact yu h.2
            · exact xu h.1
        · refine ⟨fun h => ?_, (inv x xS xv y yS).2⟩
          have xa : x ≠ a := fun h => aS (h ▸ xS)
          rw [d_sup_of_ne _ ne xv xu, d_sdiff_of_ne _ uane xu xa]
          rcases h with h | h
          · exact (inv x xS xv y yS).1 h.1
          · rcases (edge_iff ne).1 h with h | h
            · exact absurd h.1 xv
            · exact absurd h.1 xu
  have su := D.d_add u
  have sv := D.d_add v
  have gu := d_sdiff_right vu
  have gv := d_sdiff_left vu
  by_cases c1 : 2 ≤ d A u ∧ 2 ≤ d B v
  · exact key A B D inv c1.1 c1.2
  by_cases c2 : 2 ≤ d B u ∧ 2 ≤ d A v
  · exact key B A D.symm (fun x hx xv y hy => (inv x hx xv y hy).symm) c2.1 c2.2
  by_cases rA : d A v ≤ 1 ∧ d A u ≤ 1 ∧ ¬ A.Reachable v u
  · exact ⟨_, _, D.put vu (lf_sup ne D.1 rA.1 rA.2.1 rA.2.2)⟩
  by_cases rB : d B v ≤ 1 ∧ d B u ≤ 1 ∧ ¬ B.Reachable v u
  · exact ⟨_, _, D.symm.put vu (lf_sup ne D.2.1 rB.1 rB.2.1 rB.2.2)⟩
  -- both colours join `v` to `u`
  have pA : A.Reachable v u → 1 ≤ d A v ∧ 1 ≤ d A u :=
    fun r => ⟨reach_pos ne r, reach_pos ne.symm r.symm⟩
  have pB : B.Reachable v u → 1 ≤ d B v ∧ 1 ≤ d B u :=
    fun r => ⟨reach_pos ne r, reach_pos ne.symm r.symm⟩
  have all : A.Reachable v u ∧ B.Reachable v u ∧ d A v = 1 ∧ d A u = 1 ∧ d B v = 1 ∧
      d B u = 1 := by
    by_cases a : A.Reachable v u <;> by_cases b : B.Reachable v u
    · have := pA a
      have := pB b
      exact ⟨a, b, by omega, by omega, by omega, by omega⟩
    · have := pA a
      exfalso
      simp only [b, not_false_eq_true, and_true] at rB
      omega
    · have := pB b
      exfalso
      simp only [a, not_false_eq_true, and_true] at rA
      omega
    · exfalso
      simp only [a, b, not_false_eq_true, and_true] at rA rB
      omega
  obtain ⟨jA, jB, Av, Au, Bv, Bu⟩ := all
  obtain ⟨x, ux⟩ := exists_adj (show 1 ≤ d A u by omega)
  by_cases xz : x = z
  · obtain ⟨y, uy⟩ := exists_adj (show 1 ≤ d B u by omega)
    have yz : y ≠ z := by
      rintro rfl
      subst xz
      exact D.2.2.1 _ _ ux uy
    have Guy := ((D.2.2.2 u y).2 (Or.inr uy)).1
    exact joined G vu D.symm jB jA Bv Bu Av Au uy (three' y (cl u y Ru Guy) yz)
  · have Gux := ((D.2.2.2 u x).2 (Or.inl ux)).1
    exact joined G vu D jA jB Av Au Bv Bu ux (three' x (cl u x Ru Gux) xz)

/-- Maximum degree three, but for at most one vertex of degree four in each component. -/
def Near (F : SimpleGraph V) : Prop :=
  (∀ x, d F x ≤ 4) ∧ ∀ x y, F.Reachable x y → d F x = 4 → d F y = 4 → x = y

theorem reach_avoid {B : SimpleGraph V} {w a b z : V} (wa : w ≠ a) (p : B.Walk b z) :
    w ∉ p.support → (B \ edge w a).Reachable b z := by
  induction p with
  | nil => intro _; exact Reachable.refl _
  | @cons b c z h q ih =>
    intro hw
    rw [Walk.support_cons, List.mem_cons, not_or] at hw
    have cw : w ≠ c := fun e => hw.2 (e ▸ q.start_mem_support)
    have k : (B \ edge w a).Adj b c := by
      refine ⟨h, fun e => ?_⟩
      rcases (edge_iff wa).1 e with e | e
      · exact hw.1 e.1.symm
      · exact cw e.2.symm
    exact k.reachable.trans (ih hw.2)

/-- If `w` is joined to `z` in a forest, then removing one edge at `w` separates them. -/
theorem separate {B : SimpleGraph V} (hB : B.IsAcyclic) {w z : V} (wz : w ≠ z)
    (r : B.Reachable w z) : ∃ a, B.Adj w a ∧ ¬ (B \ edge w a).Reachable z w := by
  obtain ⟨p, hp⟩ := r.exists_isPath
  cases p with
  | nil => exact absurd rfl wz
  | @cons _ a _ h q =>
    rw [Walk.cons_isPath_iff] at hp
    refine ⟨a, h, fun c => ?_⟩
    have r2 := reach_avoid h.ne q hp.2
    have e : B \ edge w a ⊔ edge w a = B := by
      ext x y
      rw [sup_adj, sdiff_adj]
      have : (edge w a).Adj x y → B.Adj x y := by
        rw [edge_iff h.ne]
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact h
        · exact h.symm
      tauto
    have t := (isAcyclic_sup_fromEdgeSet_iff (G := B \ edge w a) (u := w) (v := a)).1
      (e.symm ▸ hB)
    rcases t.2 (r2.trans c).symm with k | k
    · exact h.ne k
    · exact k.2 ((edge_iff h.ne).2 (Or.inl ⟨rfl, rfl⟩))

/-- Put back an edge at a vertex `z` of degree four. -/
theorem start (G : SimpleGraph V) {z w : V} (three : ∀ x, G.Reachable z x → x ≠ z → d G x ≤ 3)
    (zw : G.Adj z w) {A B : SimpleGraph V} (D : Dec (G \ edge z w) A B) (Az : 2 ≤ d A z)
    (Bz : d B z = 1) : ∃ A' B', Dec G A' B' := by
  have ne := zw.ne
  have sw := D.d_add w
  have gw := d_sdiff_right zw
  have tw := three w zw.reachable ne.symm
  by_cases c : d B w ≤ 1 ∧ ¬ B.Reachable z w
  · exact ⟨_, _, D.symm.put zw (lf_sup ne D.2.1 (by omega) c.1 c.2)⟩
  have ex : ∃ a, B.Adj w a ∧ ¬ (B \ edge w a).Reachable z w := by
    by_cases r : B.Reachable z w
    · exact separate D.2.1.1 ne.symm r.symm
    · have : 1 ≤ d B w := by
        by_contra h
        exact c ⟨by omega, r⟩
      obtain ⟨a, ha⟩ := exists_adj this
      exact ⟨a, ha, fun h => r (h.mono sdiff_le)⟩
  obtain ⟨a, wa, sep⟩ := ex
  have Gwa : (G \ edge z w).Adj w a := (D.2.2.2 w a).2 (Or.inr wa)
  have az : a ≠ z := by
    rintro rfl
    exact Gwa.2 ((edge_iff ne).2 (Or.inr ⟨rfl, rfl⟩))
  have wane := wa.ne
  have T := D.symm.take wa
  rw [sdiff_right_comm] at T
  have rw' := d_sdiff_left wa
  have rz : d (B \ edge w a) z = d B z := d_sdiff_of_ne B wane ne az.symm
  have b2 := D.2.1.2 w
  change d B w ≤ 2 at b2
  have hB : IsLinearForest (B \ edge w a ⊔ edge z w) :=
    lf_sup ne T.1 (by omega) (by omega) sep
  have zw' : (G \ edge w a).Adj z w := by
    refine ⟨zw, fun h => ?_⟩
    rcases (edge_iff wane).1 h with h | h
    · exact ne h.1
    · exact az h.1.symm
  have P := T.put zw' hB
  refine fill G z (G.Reachable z) (fun x y hx h => hx.trans h.reachable) three _ {z, w} w a _ A
    rfl zw.reachable (Or.inr ⟨Or.inl rfl, ne.symm⟩) Gwa.1 (Or.inr rfl) ?_ P ?_
  · rintro (h | h)
    · exact az h
    · exact wane h.symm
  · rintro x (hx | hx) xw y hy
    · subst hx
      refine ⟨fun _ => ?_, fun _ => Az⟩
      have q : ((B \ edge w a ⊔ edge x w) \ edge x w) = B \ edge w a := by
        ext s t
        rw [sdiff_adj, sup_adj]
        have : (B \ edge w a).Adj s t → ¬ (edge x w).Adj s t := by
          intro h k
          exact ((D.2.2.2 s t).2 (Or.inr h.1)).2 k
        tauto
      have m : (B \ edge w a ⊔ edge x w).Adj x w := Or.inr ((edge_iff ne).2 (Or.inl ⟨rfl, rfl⟩))
      have := d_sdiff_left m
      rw [q] at this
      omega
    · exact absurd hx xw

theorem near_two (n : ℕ) : ∀ G : SimpleGraph V, G.edgeSet.ncard = n → Near G →
    ∃ A B, Dec G A B := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G hn near
  -- removing any edge
  have step : ∀ v u, G.Adj v u → ∃ A B, Dec (G \ edge v u) A B := by
    intro v u vu
    have le : G \ edge v u ≤ G := sdiff_le
    have lt : G \ edge v u < G := lt_of_le_of_ne le fun e => by
      have : (G \ edge v u).Adj v u := e.symm ▸ vu
      exact this.2 ((edge_iff vu.ne).2 (Or.inl ⟨rfl, rfl⟩))
    refine ih _ (hn ▸ Set.ncard_lt_ncard (edgeSet_strict_mono lt) (Set.toFinite _))
      (G \ edge v u) rfl ⟨fun x => (d_mono le x).trans (near.1 x), fun x y r hx hy => ?_⟩
    have := d_mono le x
    have := d_mono le y
    have := near.1 x
    have := near.1 y
    exact near.2 x y (r.mono le) (by omega) (by omega)
  by_cases h4 : ∃ z, d G z = 4
  · obtain ⟨z, hz⟩ := h4
    obtain ⟨w, zw⟩ := exists_adj (show 1 ≤ d G z by omega)
    obtain ⟨A, B, D⟩ := step z w zw
    have three : ∀ x, G.Reachable z x → x ≠ z → d G x ≤ 3 := by
      intro x r xz
      have := near.1 x
      by_contra h
      exact xz (near.2 z x r hz (by omega)).symm
    have s := D.d_add z
    have g := d_sdiff_left zw
    have a2 := D.1.2 z
    have b2 := D.2.1.2 z
    change d A z ≤ 2 at a2
    change d B z ≤ 2 at b2
    by_cases c : 2 ≤ d A z
    · exact start G three zw D c (by omega)
    · exact start G three zw D.symm (by omega) (by omega)
  · have three : ∀ x, d G x ≤ 3 := by
      intro x
      have := near.1 x
      by_contra h
      exact h4 ⟨x, by omega⟩
    by_cases h : ∃ v u, G.Adj v u
    · obtain ⟨v, u, vu⟩ := h
      obtain ⟨A, B, D⟩ := step v u vu
      refine fill G v (fun _ => True) (fun _ _ _ _ => trivial) (fun x _ _ => three x) _ {v} v u
        A B rfl trivial (Or.inl (three v)) vu rfl vu.ne.symm D ?_
      intro x hx xv
      exact absurd hx xv
    · have hb : IsLinearForest (⊥ : SimpleGraph V) := isLinearForest_bot
      refine ⟨⊥, ⊥, hb, hb, fun _ _ h => h.elim, fun x y => ?_⟩
      simp only [bot_adj, or_self, iff_false]
      exact fun a => h ⟨x, y, a⟩

/-! ### Splitting a graph with even degrees -/

/-- Colour the edges of a walk alternately. -/
noncomputable def alt {G : SimpleGraph V} : ∀ {u v : V}, G.Walk u v → SimpleGraph V × SimpleGraph V
  | _, _, .nil => (⊥, ⊥)
  | _, _, .cons (u := u) (v := w) _ p => (edge u w ⊔ (alt p).2, (alt p).1)

theorem alt_adj {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (x y : V) :
    ((alt p).1.Adj x y ∨ (alt p).2.Adj x y) ↔ s(x, y) ∈ p.edges := by
  induction p with
  | nil => simp [alt]
  | cons h p ih =>
    rw [Walk.edges_cons, List.mem_cons, ← ih, Sym2.eq_iff, ← edge_iff h.ne]
    simp only [alt, sup_adj]
    tauto

theorem alt_disj {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (hp : p.IsTrail) :
    ∀ x y, (alt p).1.Adj x y → ¬ (alt p).2.Adj x y := by
  induction p with
  | nil => intro x y h; exact h.elim
  | cons h p ih =>
    rw [Walk.isTrail_cons] at hp
    intro x y h1 h2
    simp only [alt, sup_adj] at h1 h2
    rcases h1 with h1 | h1
    · refine hp.2 ?_
      have k := (alt_adj p x y).1 (Or.inl h2)
      rwa [Sym2.eq_iff.2 ((edge_iff h.ne).1 h1)] at k
    · exact ih hp.1 x y h2 h1

open Classical in
theorem d_new (K : SimpleGraph V) {a b : V} (ab : a ≠ b) (h : ¬ K.Adj a b) (x : V) :
    (d (edge a b ⊔ K) x : ℤ) = d K x + (if x = a then 1 else 0) + (if x = b then 1 else 0) := by
  have q : (edge a b ⊔ K) \ edge a b = K := by
    ext s t
    rw [sdiff_adj, sup_adj]
    have : K.Adj s t → ¬ (edge a b).Adj s t := by
      rw [edge_iff ab]
      rintro k (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact h k
      · exact h k.symm
    tauto
  have m : (edge a b ⊔ K).Adj a b := Or.inl ((edge_iff ab).2 (Or.inl ⟨rfl, rfl⟩))
  have l := d_sdiff_left m
  have r := d_sdiff_right m
  rw [q] at l r
  by_cases xa : x = a
  · subst xa
    rw [if_pos rfl, if_neg ab]
    omega
  by_cases xb : x = b
  · subst xb
    rw [if_neg xa, if_pos rfl]
    omega
  have o := d_sdiff_of_ne (edge a b ⊔ K) ab xa xb
  rw [q] at o
  rw [if_neg xa, if_neg xb]
  omega

open Classical in
theorem alt_count {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (hp : p.IsTrail) (x : V) :
    (d (alt p).1 x : ℤ) - d (alt p).2 x =
      (if x = u then 1 else 0) - (if x = v then 1 else 0) * (-1) ^ p.length := by
  induction p with
  | nil => simp [alt]
  | cons h p ih =>
    rw [Walk.isTrail_cons] at hp
    have i := ih hp.1
    have n := d_new (alt p).2 h.ne (fun k => hp.2 ((alt_adj p _ _).1 (Or.inr k))) x
    simp only [alt, Walk.length_cons, pow_succ]
    rw [n]
    linarith

/-- An edge-disjoint union, nothing more. -/
def Par (G A B : SimpleGraph V) : Prop :=
  (∀ x y, A.Adj x y → ¬ B.Adj x y) ∧ ∀ x y, G.Adj x y ↔ A.Adj x y ∨ B.Adj x y

theorem Par.d_add {G A B : SimpleGraph V} (h : Par G A B) (x : V) : d A x + d B x = d G x := by
  have e : G.neighborSet x = A.neighborSet x ∪ B.neighborSet x := Set.ext (h.2 x)
  unfold d
  rw [e, Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
  exact Set.disjoint_left.2 (h.1 x)

/-- A longest trail in a graph with even degrees is closed and uses every edge that it meets. -/
theorem long_trail (G : SimpleGraph V) (ev : ∀ x, Even (d G x)) (ne : ∃ v u, G.Adj v u) :
    ∃ (u : V) (p : G.Walk u u), p.IsTrail ∧ p.edges ≠ [] ∧
      ∀ x ∈ p.support, ∀ y, G.Adj x y → s(x, y) ∈ p.edges := by
  classical
  let N : Set ℕ := {n | ∃ (u v : V) (p : G.Walk u v), p.IsTrail ∧ p.length = n}
  have bd : BddAbove N := by
    refine ⟨G.edgeFinset.card, ?_⟩
    rintro _ ⟨u, v, p, hp, rfl⟩
    exact hp.length_le_card_edgeFinset
  obtain ⟨a, b, ab⟩ := ne
  have one : 1 ∈ N := ⟨a, b, .cons ab .nil, by simp [Walk.isTrail_cons], rfl⟩
  obtain ⟨u, v, p, hp, hl⟩ := Nat.sSup_mem ⟨1, one⟩ bd
  have pos : 1 ≤ p.length := hl ▸ le_csSup bd one
  have mx : ∀ {s t : V} (q : G.Walk s t), q.IsTrail → q.length ≤ p.length :=
    fun q hq => hl ▸ le_csSup bd ⟨_, _, q, hq, rfl⟩
  -- a trail of this length uses every edge at its first vertex
  have full : ∀ {s t : V} (q : G.Walk s t), q.IsTrail → q.length = p.length →
      ∀ y, G.Adj s y → s(s, y) ∈ q.edges := by
    intro s t q hq hql y sy
    by_contra h
    have := mx (.cons sy.symm q) ((Walk.isTrail_cons _ _).2 ⟨hq, by rwa [Sym2.eq_swap]⟩)
    rw [Walk.length_cons] at this
    omega
  have uv : u = v := by
    by_contra uv
    have c := alt_count p hp u
    rw [if_pos rfl, if_neg uv] at c
    have s : d (alt p).1 u + d (alt p).2 u = d G u := by
      have e : G.neighborSet u = (alt p).1.neighborSet u ∪ (alt p).2.neighborSet u := by
        ext y
        refine Iff.trans ⟨fun h => full p hp rfl y h, fun h => p.adj_of_mem_edges h⟩
          (alt_adj p u y).symm
      unfold d
      rw [e, Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
      exact Set.disjoint_left.2 (alt_disj p hp u)
    obtain ⟨k, hk⟩ := ev u
    omega
  subst uv
  refine ⟨u, p, hp, ?_, ?_⟩
  · intro h
    have := p.length_edges
    rw [h] at this
    simp at this
    omega
  · intro x hx y xy
    have := full (p.rotate x hx) (hp.rotate hx) (p.length_rotate x hx) y xy
    exact (p.rotate_edges x hx).mem_iff.1 this

theorem reach_stay {G K : SimpleGraph V} (S : Set V) (cl : ∀ x y, G.Adj x y → (x ∈ S ↔ y ∈ S))
    (gk : ∀ x y, x ∉ S → G.Adj x y → K.Adj x y) {x y : V} (p : G.Walk x y) :
    (x ∈ S ↔ y ∈ S) ∧ (x ∉ S → K.Reachable x y) := by
  induction p with
  | nil => exact ⟨Iff.rfl, fun _ => Reachable.refl _⟩
  | cons h p ih =>
    have c := cl _ _ h
    exact ⟨c.trans ih.1, fun hx => (gk _ _ hx h).reachable.trans (ih.2 fun k => hx (c.2 k))⟩

theorem split (n : ℕ) : ∀ G : SimpleGraph V, G.edgeSet.ncard = n → (∀ x, Even (d G x)) →
    ∃ A B, Par G A B ∧ (∀ x, d A x ≤ d B x + 2 ∧ d B x ≤ d A x + 2) ∧
      (∀ x y, G.Reachable x y → d B x < d A x → d B y < d A y → x = y) ∧
      (∀ x y, G.Reachable x y → d A x < d B x → d A y < d B y → x = y) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G hn ev
  by_cases ne : ∃ v u, G.Adj v u
  swap
  · refine ⟨⊥, ⊥, ⟨fun _ _ h => h.elim, fun x y => ?_⟩, fun x => ⟨by omega, by omega⟩,
      fun x y _ h => absurd h (lt_irrefl _), fun x y _ h => absurd h (lt_irrefl _)⟩
    simp only [bot_adj, or_self, iff_false]
    exact fun a => ne ⟨x, y, a⟩
  obtain ⟨u, p, hp, pne, all⟩ := long_trail G ev ne
  obtain ⟨P, hP⟩ : ∃ P, P = (alt p).1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (alt p).2 := ⟨_, rfl⟩
  have PQ : ∀ x y, (P.Adj x y ∨ Q.Adj x y) ↔ s(x, y) ∈ p.edges := by
    subst hP hQ; exact alt_adj p
  have dis : ∀ x y, P.Adj x y → ¬ Q.Adj x y := by
    subst hP hQ; exact alt_disj p hp
  have cu : d Q u ≤ d P u ∧ d P u ≤ d Q u + 2 := by
    have c := alt_count p hp u
    rw [← hP, ← hQ, if_pos rfl] at c
    rcases neg_one_pow_eq_or ℤ p.length with e | e <;> rw [e] at c <;> omega
  have co : ∀ x, x ≠ u → d P x = d Q x := by
    intro x xu
    have c := alt_count p hp x
    rw [← hP, ← hQ, if_neg xu] at c
    omega
  let S : Set V := {x | x ∈ p.support}
  have cl' : ∀ x y, G.Adj x y → x ∈ S → y ∈ S :=
    fun x y h hx => p.snd_mem_support_of_mem_edges (all x hx y h)
  have cl : ∀ x y, G.Adj x y → (x ∈ S ↔ y ∈ S) := fun x y h => ⟨cl' x y h, cl' y x h.symm⟩
  have sup : ∀ x y, (P.Adj x y ∨ Q.Adj x y) → x ∈ S :=
    fun x y h => p.fst_mem_support_of_mem_edges ((PQ x y).1 h)
  have leG : ∀ x y, (P.Adj x y ∨ Q.Adj x y) → G.Adj x y :=
    fun x y h => p.adj_of_mem_edges ((PQ x y).1 h)
  let K := G \ (P ⊔ Q)
  have KS : ∀ x y, K.Adj x y → x ∉ S := fun x y h hx => h.2 ((PQ x y).2 (all x hx y h.1))
  have gk : ∀ x y, x ∉ S → G.Adj x y → K.Adj x y := fun x y hx h => ⟨h, fun k => hx (sup x y k)⟩
  have lt : K < G := by
    refine lt_of_le_of_ne sdiff_le fun e => ?_
    obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ pne
    induction f using Sym2.ind with
    | _ x y =>
      have k : K.Adj x y := e.symm ▸ p.adj_of_mem_edges hf
      exact k.2 ((PQ x y).2 hf)
  have evK : ∀ x, Even (d K x) := by
    intro x
    by_cases hx : x ∈ S
    · have : d K x = 0 := by
        by_contra h
        obtain ⟨y, hy⟩ := exists_adj (Nat.one_le_iff_ne_zero.2 h)
        exact KS x y hy hx
      rw [this]
      exact Even.zero
    · have e : d K x = d G x := d_congr fun y => ⟨fun h => h.1, gk x y hx⟩
      rw [e]
      exact ev x
  obtain ⟨A, B, par, bal, iA, iB⟩ :=
    ih _ (hn ▸ Set.ncard_lt_ncard (edgeSet_strict_mono lt) (Set.toFinite _)) K rfl evK
  have AS : ∀ x y, A.Adj x y → x ∉ S := fun x y h => KS x y ((par.2 x y).2 (Or.inl h))
  have BS : ∀ x y, B.Adj x y → x ∉ S := fun x y h => KS x y ((par.2 x y).2 (Or.inr h))
  have dAi : ∀ x ∈ S, d (P ⊔ A) x = d P x := fun x hx => d_congr fun y =>
    ⟨fun h => h.resolve_right fun k => AS x y k hx, Or.inl⟩
  have dBi : ∀ x ∈ S, d (Q ⊔ B) x = d Q x := fun x hx => d_congr fun y =>
    ⟨fun h => h.resolve_right fun k => BS x y k hx, Or.inl⟩
  have dAo : ∀ x ∉ S, d (P ⊔ A) x = d A x := fun x hx => d_congr fun y =>
    ⟨fun h => h.resolve_left fun k => hx (sup x y (Or.inl k)), Or.inr⟩
  have dBo : ∀ x ∉ S, d (Q ⊔ B) x = d B x := fun x hx => d_congr fun y =>
    ⟨fun h => h.resolve_left fun k => hx (sup x y (Or.inr k)), Or.inr⟩
  refine ⟨P ⊔ A, Q ⊔ B, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro x y (h | h) (k | k)
    · exact dis x y h k
    · exact BS x y k (sup x y (Or.inl h))
    · exact AS x y h (sup x y (Or.inr k))
    · exact par.1 x y h k
  · intro x y
    have k1 := par.2 x y
    have k2 := leG x y
    have k3 : K.Adj x y ↔ G.Adj x y ∧ ¬ (P.Adj x y ∨ Q.Adj x y) := Iff.rfl
    rw [sup_adj, sup_adj]
    tauto
  · intro x
    by_cases hx : x ∈ S
    · rw [dAi x hx, dBi x hx]
      by_cases xu : x = u
      · subst xu
        omega
      · have := co x xu
        omega
    · rw [dAo x hx, dBo x hx]
      exact bal x
  · rintro x y ⟨q⟩ h1 h2
    have r := reach_stay S cl gk q
    by_cases hx : x ∈ S
    · have hy := r.1.1 hx
      rw [dAi x hx, dBi x hx] at h1
      rw [dAi y hy, dBi y hy] at h2
      have xu : x = u := by
        by_contra e
        have := co x e
        omega
      have yu : y = u := by
        by_contra e
        have := co y e
        omega
      exact xu.trans yu.symm
    · have hy : y ∉ S := fun k => hx (r.1.2 k)
      rw [dAo x hx, dBo x hx] at h1
      rw [dAo y hy, dBo y hy] at h2
      exact iA x y (r.2 hx) h1 h2
  · rintro x y ⟨q⟩ h1 h2
    have r := reach_stay S cl gk q
    by_cases hx : x ∈ S
    · exfalso
      rw [dAi x hx, dBi x hx] at h1
      by_cases xu : x = u
      · subst xu
        omega
      · have := co x xu
        omega
    · have hy : y ∉ S := fun k => hx (r.1.2 k)
      rw [dAo x hx, dBo x hx] at h1
      rw [dAo y hy, dBo y hy] at h2
      exact iB x y (r.2 hx) h1 h2

end OMA.SixRegularLinearForests

open OMA.SixRegularLinearForests in
theorem omaChildProof2 :
    OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1_H2_R2.H3 := by
  intro V _ G six
  have six' : ∀ x, d G x = 6 := six
  obtain ⟨A, B, par, bal, iA, iB⟩ := split _ G rfl fun x => by
    rw [six' x]
    decide
  have leA : A ≤ G := fun x y h => (par.2 x y).2 (Or.inl h)
  have leB : B ≤ G := fun x y h => (par.2 x y).2 (Or.inr h)
  have deg : ∀ x, d A x + d B x = 6 := fun x => (par.d_add x).trans (six' x)
  have nA : Near A := by
    refine ⟨fun x => ?_, fun x y r hx hy => iA x y (r.mono leA) ?_ ?_⟩
    · have := bal x
      have := deg x
      omega
    · have := deg x
      omega
    · have := deg y
      omega
  have nB : Near B := by
    refine ⟨fun x => ?_, fun x y r hx hy => iB x y (r.mono leB) ?_ ?_⟩
    · have := bal x
      have := deg x
      omega
    · have := deg x
      omega
    · have := deg y
      omega
  obtain ⟨A₁, A₂, a1, a2, ad, au⟩ := near_two _ A rfl nA
  obtain ⟨B₁, B₂, b1, b2, bd, bu⟩ := near_two _ B rfl nB
  refine ⟨![A₁, A₂, B₁, B₂], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨a1, fun x y h => leA ((au x y).2 (Or.inl h))⟩
    · exact ⟨a2, fun x y h => leA ((au x y).2 (Or.inr h))⟩
    · exact ⟨b1, fun x y h => leB ((bu x y).2 (Or.inl h))⟩
    · exact ⟨b2, fun x y h => leB ((bu x y).2 (Or.inr h))⟩
  · intro x y
    have pd := par.1 x y
    have ad' := ad x y
    have bd' := bd x y
    have au' := au x y
    have bu' := bu x y
    rw [par.2 x y, au', bu']
    rw [au', bu'] at pd
    constructor
    · rintro ((h | h) | (h | h))
      · have n1 : ¬ A₂.Adj x y := by tauto
        have n2 : ¬ B₁.Adj x y := by tauto
        have n3 : ¬ B₂.Adj x y := by tauto
        refine ⟨0, h, fun i hi => ?_⟩
        fin_cases i
        · rfl
        · exact absurd hi n1
        · exact absurd hi n2
        · exact absurd hi n3
      · have n1 : ¬ A₁.Adj x y := by tauto
        have n2 : ¬ B₁.Adj x y := by tauto
        have n3 : ¬ B₂.Adj x y := by tauto
        refine ⟨1, h, fun i hi => ?_⟩
        fin_cases i
        · exact absurd hi n1
        · rfl
        · exact absurd hi n2
        · exact absurd hi n3
      · have n1 : ¬ A₁.Adj x y := by tauto
        have n2 : ¬ A₂.Adj x y := by tauto
        have n3 : ¬ B₂.Adj x y := by tauto
        refine ⟨2, h, fun i hi => ?_⟩
        fin_cases i
        · exact absurd hi n1
        · exact absurd hi n2
        · rfl
        · exact absurd hi n3
      · have n1 : ¬ A₁.Adj x y := by tauto
        have n2 : ¬ A₂.Adj x y := by tauto
        have n3 : ¬ B₁.Adj x y := by tauto
        refine ⟨3, h, fun i hi => ?_⟩
        fin_cases i
        · exact absurd hi n1
        · exact absurd hi n2
        · exact absurd hi n3
        · rfl
    · rintro ⟨i, hi, -⟩
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr hi)

end

theorem OMA.solution : OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1.H2 :=
  OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1_H2_R2.main _root_.omaChildProof0 _root_.omaChildProof1 _root_.omaChildProof2
