import OMAStatements.S_opg_approximation_ratio_for_k_outerplanar_graphs
import Mathlib
section

open OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs
namespace Sweep
abbrev Path := List ℕ
abbrev Pack := List Path
abbrev Zone := Finset ℕ
abbrev Node := Zone × Zone

def Inside (U : Zone) (p : Path) : Prop := ∀ x ∈ p, x ∈ U
instance (U : Zone) (p : Path) : Decidable (Inside U p) := by unfold Inside; infer_instance
lemma Inside.sub {U V : Zone} {p : Path} (h : Inside U p) (hs : U ⊆ V) : Inside V p :=
  fun x hx => hs (h x hx)

def Sol (I : RoutingInput) (U : Zone) (ps : Pack) :=
  Feasible I ps ∧ ∀ p ∈ ps, Inside U p

variable {I : RoutingInput} {U V W : Zone} {ps qs : Pack}

lemma Sol.empty (I : RoutingInput) (U : Zone) : Sol I U [] := by simp [Sol,Feasible]
lemma Sol.sub (h : Sol I U ps) (hs : U ⊆ V) : Sol I V ps :=
  ⟨h.1,fun p hp => (h.2 p hp).sub hs⟩
lemma Sol.part (h : Sol I U ps) (f : Path → Bool) : Sol I U (ps.filter f) :=
  ⟨⟨fun p hp => h.1.1 p (List.mem_filter.mp hp).1, h.1.2.filter f⟩,
    fun p hp => h.2 p (List.mem_filter.mp hp).1⟩

def Sep (ps qs : Pack) :=
  ∀ p ∈ ps, ∀ q ∈ qs, Disjoint (pathEdges p) (pathEdges q)

lemma Sol.plus (h : Sol I U ps) (g : Sol I U qs) (hsep : Sep ps qs) :
    Sol I U (ps ++ qs) := by
  unfold Sep at hsep
  exact ⟨⟨fun p hp => (List.mem_append.mp hp).elim (h.1.1 p) (g.1.1 p),
    List.pairwise_append.mpr ⟨h.1.2,g.1.2,hsep⟩⟩,
    fun p hp => (List.mem_append.mp hp).elim (h.2 p) (g.2 p)⟩

lemma Inside.fst {e : ℕ × ℕ} {p : Path} (h : Inside U p) (he : e ∈ pathEdges p) :
    e.1 ∈ U := by
  rcases he with he | he
  · exact h _ (List.of_mem_zip he).1
  · exact h _ (List.mem_of_mem_tail (List.of_mem_zip he).2)

lemma Sol.combine (h : Sol I W ps) (g : Sol I (U \ W) qs) (hw : W ⊆ U) :
    Sol I U (ps ++ qs) := by
  apply (h.sub hw).plus (g.sub Finset.sdiff_subset)
  intro p hp q hq
  exact Set.disjoint_left.mpr fun e he he' =>
    (Finset.mem_sdiff.mp ((g.2 _ hq).fst he')).2 ((h.2 _ hp).fst he)

def level (U : Zone) (t : Node) := (t.2 ∩ U).card
lemma level_le {t : Node} (h : W ⊆ U) : level W t ≤ level U t :=
  Finset.card_le_card fun _ hx => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,h (Finset.mem_inter.mp hx).2⟩

structure Plan where
  nodes : List Node
  fan : Zone → Node → Pack
  cut : Zone → Node → Zone

def Low (D : Plan) (k : ℕ) (U : Zone) (p : Path) :=
  ∀ t ∈ D.nodes, Inside t.1 p → level U t ≤ k

def Test (D : Plan) (I : RoutingInput) (k : ℕ) (U : Zone) (ps : Pack) :=
  Sol I U ps ∧ ∀ p ∈ ps, Low D k U p

variable {D : Plan} {k : ℕ} {t : Node}

lemma Test.part (h : Test D I k U ps) (f : Path → Bool) :
    Test D I k U (ps.filter f) :=
  ⟨h.1.part f,fun p hp => h.2 p (List.mem_filter.mp hp).1⟩

lemma Test.shrink (h : Test D I k U ps) (hw : W ⊆ U)
    (hp : ∀ p ∈ ps, Inside W p) : Test D I k W ps :=
  ⟨⟨h.1.1,hp⟩,fun p hm t ht hi => (level_le hw).trans (h.2 p hm t ht hi)⟩

def select (D : Plan) (k : ℕ) (W : Zone) : List Node :=
  D.nodes.filter fun t => decide (level W t = k ∧ (t.1 ∩ W).Nonempty)

def top (D : Plan) (k : ℕ) (W : Zone) : List Node :=
  let L := select D k W
  L.filter fun t => !(L.any fun u => decide (t.1 ⊂ u.1))

lemma mem_select : t ∈ select D k W ↔
    t ∈ D.nodes ∧ level W t = k ∧ (t.1 ∩ W).Nonempty := by simp [select]

lemma mem_top : t ∈ top D k W ↔
    t ∈ select D k W ∧ ∀ u ∈ select D k W, ¬ t.1 ⊂ u.1 := by simp [top]

lemma top_covers (ht : t ∈ select D k W) : ∃ u ∈ top D k W, t.1 ⊆ u.1 := by
  let A := (select D k W).toFinset.filter fun u => t.1 ⊆ u.1
  have h : t ∈ A := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht, Finset.Subset.refl _⟩
  obtain ⟨u,hu,hm⟩ := Finset.exists_max_image A (fun u => u.1.card) ⟨_,h⟩
  obtain ⟨hu,hs⟩ := Finset.mem_filter.mp hu
  refine ⟨u,mem_top.mpr ⟨List.mem_toFinset.mp hu,?_⟩,hs⟩
  intro v hv hlt
  have hh : v ∈ A := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv,hs.trans hlt.1⟩
  exact Nat.not_lt_of_le (hm v hh) (Finset.card_lt_card hlt)

def Dead (t : Node) (U W : Zone) (p : Path) :=
  ¬ Inside W p ∧ (Inside t.1 p ∨ ¬ Inside (U \ W) p)

structure Laws (D : Plan) (I : RoutingInput) (b : ℕ) : Prop where
  distinct : D.nodes.Nodup
  unique : ∀ t ∈ D.nodes, ∀ u ∈ D.nodes, t.1 = u.1 → t = u
  base : ∀ U ps, Test D I 0 U ps → ps.length = 0
  closed : ∀ U t, t ∈ D.nodes → D.cut U t ⊆ U
  smaller : ∀ U k t, t ∈ select D (k+1) U → ∀ u ∈ select D (k+1) (D.cut U t),
    level U u = k+1 → u.1 ⊂ t.1
  valid : ∀ U W k t, W ⊆ U → t ∈ select D (k+1) W → level U t = k+1 →
    (W = U ∨ ∃ z ∈ select D (k+1) U, W = D.cut U z) → Sol I W (D.fan U t)
  apart : ∀ U t u, t ∈ D.nodes → u ∈ D.nodes → ¬ t.1 ⊆ u.1 → ¬ u.1 ⊆ t.1 →
    Sep (D.fan U t) (D.fan U u)
  loss : ∀ U t, t ∈ D.nodes → ∀ ps, Sol I U ps → (∀ p ∈ ps, Dead t U (D.cut U t) p) →
    ps.length ≤ b * (D.fan U t).length

variable {b : ℕ}

def group (D : Plan) (k : ℕ) (U W : Zone) : List Node :=
  (top D (k+1) W).filter fun t => decide (level U t = k+1)

lemma mem_group : t ∈ group D k U W ↔ t ∈ top D (k+1) W ∧ level U t = k+1 := by
  simp [group]

lemma group_info (ht : t ∈ group D k U W) :
    t ∈ D.nodes ∧ t ∈ select D (k+1) W ∧ level U t = k+1 := by
  obtain ⟨ha,hb⟩ := mem_group.mp ht
  have hm := (mem_top.mp ha).1
  exact ⟨(mem_select.mp hm).1, hm, hb⟩

def Shape (D : Plan) (k : ℕ) (U W : Zone) :=
  W = U ∨ ∃ z ∈ select D (k+1) U, W = D.cut U z

lemma group_sol (h : Laws D I b) (hw : W ⊆ U) (hs : Shape D k U W) :
    Sol I W ((group D k U W).flatMap (D.fan U)) := by
  have hd : (group D k U W).Nodup := ((h.distinct.filter _).filter _).filter _
  suffices ∀ L : List Node, L.Nodup → L ⊆ group D k U W → Sol I W (L.flatMap (D.fan U)) from
    this _ hd (List.Subset.refl _)
  intro L
  induction L with
  | nil => exact fun _ _ => Sol.empty _ _
  | cons t L ih =>
    intro hn hl
    obtain ⟨ht,hn⟩ := List.nodup_cons.mp hn
    have ht' := hl (List.mem_cons_self ..)
    obtain ⟨htD,htS,htK⟩ := group_info ht'
    have hL : L ⊆ group D k U W := fun _ hu => hl (List.mem_cons_of_mem _ hu)
    rw [List.flatMap_cons]
    apply (h.valid _ _ _ _ hw htS htK hs).plus (ih hn hL)
    intro p hp q hq
    obtain ⟨u,hu,hqu⟩ := List.mem_flatMap.mp hq
    obtain ⟨huD,huS,_⟩ := group_info (hL hu)
    have htmax := (mem_top.mp (mem_group.mp ht').1).2 u huS
    have humax := (mem_top.mp (mem_group.mp (hL hu)).1).2 t htS
    have hne : t.1 ≠ u.1 := fun he => ht ((h.unique t htD u huD he).symm ▸ hu)
    exact h.apart U t u htD huD (fun hs => htmax ⟨hs, fun hs2 => hne (Finset.Subset.antisymm hs hs2)⟩)
      (fun hs => humax ⟨hs, fun hs2 => hne (Finset.Subset.antisymm hs2 hs)⟩) p hp q hqu

def better (p q : Pack) := if p.length < q.length then q else p
lemma better_l (p q : Pack) : p.length ≤ (better p q).length := by unfold better; split <;> omega
lemma better_r (p q : Pack) : q.length ≤ (better p q).length := by unfold better; split <;> omega

def batch (D : Plan) (k : ℕ) (prev : Zone → Pack) (U W : Zone) : Pack :=
  better (prev W) ((group D k U W).flatMap (D.fan U))

def Approx (D : Plan) (I : RoutingInput) (k a : ℕ) (f : Zone → Pack) :=
  ∀ U, Sol I U (f U) ∧ ∀ ps, Test D I k U ps → ps.length ≤ a * (f U).length

variable {prev : Zone → Pack} {a : ℕ}
lemma batch_sol (h : Laws D I b) (ha : Approx D I k a prev) (hw : W ⊆ U)
    (hs : Shape D k U W) : Sol I W (batch D k prev U W) := by
  unfold batch better
  split
  · exact group_sol h hw hs
  · exact (ha W).1

def Mark (D : Plan) (I : RoutingInput) (k m : ℕ) (U : Zone) (t : Node) :=
  ∀ ps, Test D I (k+1) U ps → (∀ p ∈ ps, Inside t.1 p) →
    ps.length ≤ m * (D.fan U t).length

lemma split_count (ps : Pack) (f : Path → Bool) :
    ps.length = (ps.filter f).length + (ps.filter (fun p => !(f p))).length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    cases he : f p <;> simp [he] <;> omega

lemma path_ne {p : Path} (h : RoutesDemand I p) : ∃ x ∈ p, True := by
  cases p with
  | nil => simp [RoutesDemand] at h
  | cons x p => exact ⟨x,by simp,trivial⟩

lemma batch_bound {m : ℕ} (ha : Approx D I k a prev) (hw : W ⊆ U)
    (hm : ∀ t ∈ group D k U W, Mark D I k m U t)
    (hp : Test D I (k+1) U ps) (hin : ∀ p ∈ ps, Inside W p) :
    ps.length ≤ (a+m) * (batch D k prev U W).length := by
  have key (L : List Node) (hl : L ⊆ group D k U W)
      (hc : ∀ p ∈ ps, ¬ Low D k W p → ∃ t ∈ L, Inside t.1 p) :
      ps.length ≤ a * (prev W).length + m * (L.flatMap (D.fan U)).length := by
    induction L generalizing ps with
    | nil =>
      have ht : Test D I k W ps := by
        refine ⟨(hp.shrink hw hin).1, ?_⟩
        intro p h
        by_contra h'
        simpa using hc p h h'
      simpa using (ha W).2 ps ht
    | cons t L ih =>
      let f (p : Path) := decide (Inside t.1 p)
      let g (p : Path) := !(f p)
      have hm' := hm t (hl (List.mem_cons_self ..)) _ (hp.part f)
        (fun p h => of_decide_eq_true (List.mem_filter.mp h).2)
      have hh : (ps.filter g).length ≤ a * (prev W).length + m * (L.flatMap (D.fan U)).length := by
        apply ih (hp.part g) (fun p h => hin p (List.mem_filter.mp h).1)
          (fun _ h => hl (List.mem_cons_of_mem _ h))
        intro p h hn
        obtain ⟨h,hg⟩ := List.mem_filter.mp h
        obtain ⟨u,hu,hu'⟩ := hc p h hn
        rcases List.mem_cons.mp hu with rfl | hu
        · simp [g,f,hu'] at hg
        · exact ⟨u,hu,hu'⟩
      have he : ps.length = (ps.filter f).length + (ps.filter g).length := split_count ps f
      rw [List.flatMap_cons, List.length_append, Nat.mul_add]
      omega
  have hc : ∀ p ∈ ps, ¬ Low D k W p → ∃ t ∈ group D k U W, Inside t.1 p := by
    intro p h hn
    unfold Low at hn
    push Not at hn
    obtain ⟨t,ht,hit,hlt⟩ := hn
    have hle := (level_le hw (t := t)).trans (hp.2 p h t ht hit)
    obtain ⟨x,hx,_⟩ := path_ne (hp.1.1.1 p h)
    obtain ⟨u,hu,hs⟩ := top_covers (D := D) (t := t) (W := W) (k := k+1)
      (mem_select.mpr ⟨ht,by omega,x,Finset.mem_inter.mpr ⟨hit x hx,hin p h x hx⟩⟩)
    have hh := hit.sub hs
    obtain ⟨huD,huk,_⟩ := mem_select.mp (mem_top.mp hu).1
    exact ⟨u,mem_group.mpr ⟨hu,le_antisymm (hp.2 _ h u huD hh) (huk.ge.trans (level_le hw (t := u)))⟩,hh⟩
  rw [Nat.add_mul]
  exact (key _ (List.Subset.refl _) hc).trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ (better_l _ _)) (Nat.mul_le_mul_left _ (better_r _ _)))

def worth (D : Plan) (k : ℕ) (prev : Zone → Pack) (U : Zone) (t : Node) : Bool :=
  decide ((D.fan U t).length < 2 * (batch D k prev U (D.cut U t)).length)

def ListMin (D : Plan) (k : ℕ) (prev : Zone → Pack) (U : Zone) : Option Node :=
  ((select D (k+1) U).filter (worth D k prev U)).argmin (fun t => t.1.card)

lemma mark_of_small (h : Laws D I b) (ha : Approx D I k a prev)
    (ht : t ∈ select D (k+1) U) (hn : worth D k prev U t = false)
    (hm : ∀ u ∈ group D k U (D.cut U t), Mark D I k (a+2*b) U u) :
    Mark D I k (a+2*b) U t := by
  intro ps hp hin
  have htD := (mem_select.mp ht).1
  let f (p : Path) := decide (Inside (D.cut U t) p)
  let g (p : Path) := !(f p)
  have hc := batch_bound ha (h.closed _ _ htD) hm (hp.part f)
    (fun p hh => of_decide_eq_true (List.mem_filter.mp hh).2)
  have hl := h.loss U t htD _ (hp.1.part g) (by
    intro p hh
    obtain ⟨h1,h2⟩ := List.mem_filter.mp hh
    exact ⟨by simpa [g,f] using h2,.inl (hin p h1)⟩)
  have he : ps.length = (ps.filter f).length + (ps.filter g).length := split_count ps f
  have hn' : 2 * (batch D k prev U (D.cut U t)).length ≤ (D.fan U t).length := by
    simpa [worth] using hn
  have hb := Nat.mul_le_mul_left (a+b) hn'
  rw [show a+(a+2*b) = (a+b)*2 by omega, mul_assoc] at hc
  rw [Nat.add_mul, Nat.mul_assoc]
  have hb2 := hc.trans hb
  rw [Nat.add_mul] at hb2
  omega

lemma marked (h : Laws D I b) (ha : Approx D I k a prev) (N : ℕ)
    (hn : ∀ u ∈ select D (k+1) U, u.1.card < N → worth D k prev U u = false)
    (ht : t ∈ select D (k+1) U) (hs : t.1.card < N) :
    Mark D I k (a+2*b) U t := by
  induction N generalizing t with
  | zero => omega
  | succ N ih =>
    refine mark_of_small h ha ht (hn _ ht hs) ?_
    intro u hu
    obtain ⟨huD,huS,huK⟩ := group_info hu
    have hlt := Finset.card_lt_card (h.smaller U k t ht u huS huK)
    have huU : u ∈ select D (k+1) U := by
      obtain ⟨x,hx⟩ := (mem_select.mp huS).2.2
      obtain ⟨hx,hw⟩ := Finset.mem_inter.mp hx
      exact mem_select.mpr ⟨huD,huK,x,Finset.mem_inter.mpr
        ⟨hx,h.closed _ _ (mem_select.mp ht).1 hw⟩⟩
    exact ih (fun v hv hl => hn v hv (by omega)) huU (by omega)

def sweep (D : Plan) (k : ℕ) (prev : Zone → Pack) : ℕ → Zone → Pack
  | 0, _ => []
  | n+1, U =>
    match ListMin D k prev U with
    | none => batch D k prev U U
    | some t => batch D k prev U (D.cut U t) ++ sweep D k prev n (U \ D.cut U t)

lemma sweep_spec (h : Laws D I b) (ha : Approx D I k a prev) (n : ℕ) (hv : U.card ≤ n) :
    Sol I U (sweep D k prev n U) ∧ ∀ ps, Test D I (k+1) U ps →
      ps.length ≤ (a+(a+2*b)+2*b) * (sweep D k prev n U).length := by
  induction n generalizing U with
  | zero =>
    refine ⟨Sol.empty _ _, ?_⟩
    intro ps hp
    match ps with
    | [] => simp
    | p::ps =>
      have hm : p ∈ p::ps := by simp
      obtain ⟨x,hx,_⟩ := path_ne (hp.1.1.1 p hm)
      have he := Finset.card_pos.mpr (show U.Nonempty from ⟨x,hp.1.2 p hm x hx⟩)
      omega
  | succ n ih =>
    rw [sweep]
    cases he : ListMin D k prev U with
    | none =>
      have hall (u : Node) (hu : u ∈ select D (k+1) U) : worth D k prev U u = false := by
        by_contra! hs
        have hh : u ∈ (select D (k+1) U).filter (worth D k prev U) := List.mem_filter.mpr ⟨hu, by simpa using hs⟩
        rw [ListMin,List.argmin_eq_none] at he
        simp [he] at hh
      refine ⟨batch_sol h ha (Finset.Subset.refl _) (.inl rfl), ?_⟩
      intro ps hp
      have hm (u : Node) (hu : u ∈ group D k U U) :=
        marked h ha (u.1.card+1) (fun v hv _ => hall v hv) (group_info hu).2.1 (by omega)
      exact (batch_bound ha (Finset.Subset.refl _) hm hp hp.1.2).trans
        (Nat.mul_le_mul_right _ (by omega))
    | some t =>
      unfold ListMin at he
      obtain ⟨ht,hy⟩ := List.mem_filter.mp (List.argmin_mem he)
      have hw := h.closed U t (mem_select.mp ht).1
      have hsol := batch_sol h ha hw (show Shape D k U (D.cut U t) from .inr ⟨t,ht,rfl⟩)
      have hlt : (D.fan U t).length < 2 * (batch D k prev U (D.cut U t)).length :=
        of_decide_eq_true hy
      have he' : (D.cut U t).Nonempty := by
        have hn : batch D k prev U (D.cut U t) ≠ [] := fun h0 => by simp [h0] at hlt
        obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ hn
        obtain ⟨x,hx,_⟩ := path_ne (hsol.1.1 p hp)
        exact ⟨x,hsol.2 p hp x hx⟩
      have hcard : (U \ D.cut U t).card ≤ n := by
        rw [Finset.card_sdiff_of_subset hw]
        have := Finset.card_pos.mpr he'
        omega
      obtain ⟨hr,happrox⟩ := ih hcard
      refine ⟨hsol.combine hr hw,?_⟩
      intro ps hp
      have hm (u : Node) (hu : u ∈ group D k U (D.cut U t)) :
          Mark D I k (a+2*b) U u := by
        obtain ⟨huD,huS,huK⟩ := group_info hu
        have hsm := Finset.card_lt_card (h.smaller _ _ _ ht _ huS huK)
        refine marked h ha t.1.card ?_ ?_ hsm
        · intro v hv hsmall
          by_contra! hgood
          have hf : v ∈ (select D (k+1) U).filter (worth D k prev U) := List.mem_filter.mpr ⟨hv,by simpa using hgood⟩
          have hf2 := List.le_of_mem_argmin (f := fun w : Node => w.1.card) hf he
          exact Nat.not_le.mpr hsmall hf2
        · obtain ⟨x,hx⟩ := (mem_select.mp huS).2.2
          obtain ⟨hx,hx'⟩ := Finset.mem_inter.mp hx
          exact mem_select.mpr ⟨huD,huK,x,Finset.mem_inter.mpr ⟨hx,hw hx'⟩⟩
      let f (p : Path) := decide (Inside (D.cut U t) p)
      let g (p : Path) := !(f p)
      let s (p : Path) := decide (Inside (U \ D.cut U t) p)
      let z (p : Path) := !(s p)
      have h₁ := batch_bound ha hw hm (hp.part f)
        (fun p h => of_decide_eq_true (List.mem_filter.mp h).2)
      have h₂ := happrox _ (((hp.part g).part s).shrink Finset.sdiff_subset
        (fun p h => of_decide_eq_true (List.mem_filter.mp h).2))
      have h₃ := h.loss U t (mem_select.mp ht).1 _ (((hp.part g).part z).1) (by
        intro p h
        obtain ⟨h,hz⟩ := List.mem_filter.mp h
        have hg := (List.mem_filter.mp h).2
        exact ⟨by simpa [g,f] using hg,.inr (by simpa [z,s] using hz)⟩)
      have h₄ := Nat.mul_le_mul_left b hlt.le
      have e₁ : ps.length = (ps.filter f).length + (ps.filter g).length := split_count ps f
      have e₂ : (ps.filter g).length = ((ps.filter g).filter s).length +
        ((ps.filter g).filter z).length := split_count _ s
      simp only [List.length_append,Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at h₁ h₂ ⊢
      rw [← Nat.mul_assoc, mul_comm b 2, Nat.mul_assoc] at h₄
      omega

def solve (D : Plan) : ℕ → Zone → Pack
  | 0, _ => []
  | k+1, U => sweep D k (solve D k) U.card U

def factor (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => factor b k + (factor b k + 2*b) + 2*b

theorem solve_spec (h : Laws D I b) (k : ℕ) : Approx D I k (factor b k) (solve D k) := by
  induction k with
  | zero =>
    intro U
    exact ⟨Sol.empty _ _,fun ps hp => by rw [h.base U ps hp]; exact Nat.zero_le _⟩
  | succ k ih =>
    intro U
    exact sweep_spec h ih _ le_rfl


abbrev Edge := ℕ × ℕ
def adj (I : RoutingInput) (x y : ℕ) : Prop :=
  ∃ a b : Fin I.order, a.val = x ∧ b.val = y ∧ I.graph.Adj a b

lemma link {p : Path} (hr : RoutesDemand I p) (X : Zone)
    (h : ∃ x ∈ p, x ∈ X) (hn : ¬ Inside X p) :
    ∃ x ∈ p, ∃ y ∈ p, x ∈ X ∧ y ∉ X ∧ adj I x y ∧ (x,y) ∈ pathEdges p := by
  have hs := hr.2.1
  clear hr
  induction p with
  | nil => simp at h
  | cons x p ih =>
    cases p with
    | nil => simp [Inside] at *
             contradiction
    | cons y p =>
      have had := hs x y (by simp)
      by_cases hx : x ∈ X
      · by_cases hy : y ∈ X
        · obtain ⟨a,ha,b,hb,h₁,h₂,h₃,h₄⟩ := ih ⟨y,by simp,hy⟩
            (fun hall => hn (by simpa [Inside,hx] using hall))
            (fun a b hh => hs a b (List.mem_cons_of_mem _ hh))
          refine ⟨a,by simp [ha],b,by simp [hb],h₁,h₂,h₃,?_⟩
          exact Or.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _) h₄
        · exact ⟨x,by simp,y,by simp,hx,hy,had,.inl (by simp)⟩
      · by_cases hy : y ∈ X
        · obtain ⟨u,v,rfl,rfl,he⟩ := had
          exact ⟨_,by simp,_,by simp,hy,hx,⟨v,u,rfl,rfl,he.symm⟩,.inr (by simp)⟩
        · obtain ⟨a,ha,b,hb,h₁,h₂,h₃,h₄⟩ := ih
            (by simpa [hx] using h) (fun hall => hy (hall y (by simp)))
            (fun a b hh => hs a b (List.mem_cons_of_mem _ hh))
          refine ⟨a,by simp [ha],b,by simp [hb],h₁,h₂,h₃,?_⟩
          exact Or.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _) h₄

lemma hit_bound {E : Finset Edge} (hp : Feasible I ps)
    (hh : ∀ p ∈ ps, ∃ e ∈ E, e ∈ pathEdges p) : ps.length ≤ E.card := by
  have hd := hp.2
  clear hp
  induction ps generalizing E with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨e,he,hm⟩ := hh p (by simp)
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp hd
    have h := ih (E := E.erase e) (by
      intro q hq
      obtain ⟨a,ha,ha'⟩ := hh q (by simp [hq])
      exact ⟨a,Finset.mem_erase.mpr ⟨fun h => Set.disjoint_left.mp (h1 q hq) hm (h ▸ ha'),ha⟩,ha'⟩) h2
    rw [Finset.card_erase_of_mem he] at h
    have := Finset.card_pos.mpr (show E.Nonempty from ⟨e,he⟩)
    simp; omega

structure Domain (I : RoutingInput) (L : List Node) (r : ℕ) : Prop where
  nodup : L.Nodup
  inj : ∀ t ∈ L, ∀ u ∈ L, t.1 = u.1 → t = u
  lam : ∀ t ∈ L, ∀ u ∈ L, (t.1 ∩ u.1).Nonempty → t.1 ⊆ u.1 ∨ u.1 ⊆ t.1
  away : ∀ t ∈ L, ∀ u ∈ L, ¬ t.1 ⊆ u.1 → Disjoint t.2 u.1
  wall : ∀ t ∈ L, ∀ x ∈ t.1, ∀ y, adj I x y → y ∉ t.1 → y ∈ t.2
  width : ∀ t ∈ L, t.2.card ≤ r
  cover : ∀ p, RoutesDemand I p → ∃ t ∈ L, Inside t.1 p ∧ ∃ x ∈ p, x ∈ t.2

structure Root where
  paths : Zone → ℕ → Pack
  zone : Zone → ℕ → Zone
  edges : Zone → ℕ → Finset Edge

structure Cert (I : RoutingInput) (R : Root) (c : ℕ) : Prop where
  sol : ∀ A z, z ∈ A → Sol I A (R.paths A z)
  sub : ∀ A z, z ∈ A → R.zone A z ⊆ A
  mem : ∀ A z, z ∈ A → z ∈ R.zone A z
  conn : ∀ A z, z ∈ A → ∀ Y : Zone, z ∉ Y → (Y ∩ R.zone A z).Nonempty →
    ∃ x ∈ Y, ∃ y ∈ R.zone A z, adj I x y ∧ y ∉ Y
  none : ∀ A z, z ∈ A → ∀ p, RoutesDemand I p → ¬ Inside (R.zone A z) p
  border : ∀ A z, z ∈ A → ∀ x ∈ R.zone A z, ∀ y ∈ A, y ∉ R.zone A z →
    adj I x y → (x,y) ∈ R.edges A z
  bound : ∀ A z, z ∈ A → (R.edges A z).card ≤ c * (R.paths A z).length

def area (U : Zone) (t : Node) (z : ℕ) := insert z (t.1 ∩ U)
def portals (U : Zone) (t : Node) := t.2 ∩ U

def wallset (R : Root) (U : Zone) (t : Node) :=
  (portals U t).biUnion fun z => R.zone (area U t z) z

def pay (R : Root) (U : Zone) (t : Node) :=
  (portals U t).biUnion fun z => R.edges (area U t z) z

def maxPack (xs : List Pack) : Pack := xs.foldr better []
lemma max_good {xs : List Pack} (h : ∀ p ∈ xs, Sol I U p) : Sol I U (maxPack xs) := by
  induction xs with
  | nil => exact Sol.empty _ _
  | cons x xs ih =>
    change Sol I U (better x (maxPack xs))
    unfold better; split
    · exact ih (fun p hp => h p (by simp [hp]))
    · exact h x (by simp)
lemma max_ge {xs : List Pack} (h : ps ∈ xs) : ps.length ≤ (maxPack xs).length := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact better_l _ _
    · exact (ih h).trans (better_r _ _)

def plan (L : List Node) (R : Root) : Plan where
  nodes := L
  fan U t := maxPack (((portals U t).sort (· ≤ ·)).map fun z => R.paths (area U t z) z)
  cut U t := (t.1 ∩ U) \ wallset R U t

variable {L : List Node} {R : Root} {r c : ℕ}

lemma pay_le (hd : Domain I L r) (hc : Cert I R c) (ht : t ∈ L) (U : Zone) :
    (pay R U t).card ≤ (r*c) * ((plan L R).fan U t).length := by
  let m := ((plan L R).fan U t).length
  have h (z : ℕ) (hz : z ∈ portals U t) : (R.edges (area U t z) z).card ≤ c * m := by
    apply (hc.bound _ _ (by simp [area])).trans
    apply Nat.mul_le_mul_left
    apply max_ge
    exact List.mem_map.mpr ⟨z,by simpa using hz,rfl⟩
  have hn : (portals U t).card ≤ r :=
    (Finset.card_le_card Finset.inter_subset_left).trans (hd.width t ht)
  unfold pay
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _ ∈ portals U t, c * m := Finset.sum_le_sum h
    _ = (portals U t).card * (c*m) := by simp
    _ ≤ r * (c*m) := Nat.mul_le_mul_right _ hn
    _ = _ := by rw [← Nat.mul_assoc]

lemma adj.symm {x y : ℕ} (h : adj I x y) : adj I y x := by
  obtain ⟨a,b,rfl,rfl,he⟩ := h
  exact ⟨b,a,rfl,rfl,he.symm⟩

lemma at_wall (hc : Cert I R c) {z : ℕ} (hz : z ∈ portals U t) :
    z ∈ wallset R U t :=
  Finset.mem_biUnion.mpr ⟨z,hz,hc.mem _ _ (by simp [area])⟩

lemma loss_hit (hd : Domain I L r) (hc : Cert I R c) (ht : t ∈ L)
    {p : Path} (hr : RoutesDemand I p) (hi : Inside U p)
    (hp : Dead t U ((plan L R).cut U t) p) :
    ∃ e ∈ pay R U t, e ∈ pathEdges p := by
  obtain ⟨hne, hin | hout⟩ := hp
  · have hh : ∃ x ∈ p, x ∈ wallset R U t := by
      by_contra! h
      exact hne (fun x hx => Finset.mem_sdiff.mpr
        ⟨Finset.mem_inter.mpr ⟨hin x hx,hi x hx⟩, h x hx⟩)
    obtain ⟨x,hx,hw⟩ := hh
    obtain ⟨z,hz,hx'⟩ := Finset.mem_biUnion.mp hw
    have hm : z ∈ area U t z := by simp [area]
    obtain ⟨a,_,b,hb,ha',hb',had,he⟩ := link hr _ ⟨x,hx,hx'⟩ (hc.none _ _ hm p hr)
    have ha : b ∈ area U t z :=
      Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hin b hb,hi b hb⟩)
    exact ⟨(a,b), Finset.mem_biUnion.mpr ⟨z,hz,hc.border _ _ hm _ ha' _ ha hb' had⟩,he⟩
  · have hh : ∃ x ∈ p, x ∈ (plan L R).cut U t := by
      by_contra! h
      exact hout (fun x hx => Finset.mem_sdiff.mpr ⟨hi x hx,h x hx⟩)
    obtain ⟨x,_,y,hy,hx',hy',had,he⟩ := link hr _ hh hne
    obtain ⟨hx',hxw⟩ := Finset.mem_sdiff.mp hx'
    have hyw : y ∈ wallset R U t := by
      by_cases hym : y ∈ t.1
      · by_contra h
        exact hy' (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hym,hi y hy⟩,h⟩)
      · exact at_wall hc (Finset.mem_inter.mpr ⟨hd.wall t ht _ (Finset.mem_inter.mp hx').1 _ had hym,hi y hy⟩)
    obtain ⟨z,hz,hz'⟩ := Finset.mem_biUnion.mp hyw
    have hm : z ∈ area U t z := by simp [area]
    have hnot : x ∉ R.zone (area U t z) z := fun h => hxw (Finset.mem_biUnion.mpr ⟨z,hz,h⟩)
    refine ⟨(y,x),Finset.mem_biUnion.mpr ⟨z,hz,hc.border _ _ hm _ hz' _
      (Finset.mem_insert_of_mem hx') hnot had.symm⟩,?_⟩
    exact he.symm

lemma descend (hd : Domain I L r) (hc : Cert I R c)
    {u : Node} (ht : t ∈ L) (hu : u ∈ L)
    (hn : (u.1 ∩ (plan L R).cut U t).Nonempty)
    (hk : 0 < level ((plan L R).cut U t) u) : u.1 ⊂ t.1 := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨hxu,hxt⟩ := Finset.mem_inter.mp hx
  have ht' := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hxt).1).1
  obtain ⟨z,hz⟩ := Finset.card_pos.mp hk
  obtain ⟨hzu,hzt⟩ := Finset.mem_inter.mp hz
  obtain ⟨hz',hzout⟩ := Finset.mem_sdiff.mp hzt
  obtain ⟨hzt,hzU⟩ := Finset.mem_inter.mp hz'
  have hnu : ¬ t.1 ⊆ u.1 := by
    intro hs
    have hsu : u.1 ⊆ t.1 := by
      by_contra h
      exact Finset.disjoint_left.mp (hd.away u hu t ht h) hzu hzt
    have he := hd.inj u hu t ht (Finset.Subset.antisymm hsu hs)
    subst u
    exact hzout (at_wall hc (Finset.mem_inter.mpr ⟨hzu,hzU⟩))
  exact ⟨(hd.lam t ht u hu ⟨x, Finset.mem_inter.mpr ⟨ht',hxu⟩⟩).resolve_left hnu,hnu⟩

lemma contained (hd : Domain I L r) (hc : Cert I R c)
    {u : Node} (ht : t ∈ L) (hu : u ∈ L) (hsm : u.1 ⊂ t.1)
    (he : portals U u ⊆ (plan L R).cut U t) :
    u.1 ∩ U ⊆ (plan L R).cut U t := by
  intro x hx
  obtain ⟨hx,hU⟩ := Finset.mem_inter.mp hx
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hsm.1 hx,hU⟩,?_⟩
  intro h
  obtain ⟨z,hz,hx'⟩ := Finset.mem_biUnion.mp h
  have hn : z ∉ u.1 := Finset.disjoint_left.mp (hd.away t ht u hu hsm.2) (Finset.mem_inter.mp hz).1
  have hm : z ∈ area U t z := by simp [area]
  obtain ⟨a,ha,y,hy,had,hyn⟩ := hc.conn _ _ hm u.1 hn ⟨x,Finset.mem_inter.mpr ⟨hx,hx'⟩⟩
  have hyU : y ∈ U := by
    rcases Finset.mem_insert.mp (hc.sub _ _ hm hy) with rfl | h
    · exact (Finset.mem_inter.mp hz).2
    · exact (Finset.mem_inter.mp h).2
  have hpay := he (Finset.mem_inter.mpr ⟨hd.wall u hu a ha y had hyn,hyU⟩)
  exact (Finset.mem_sdiff.mp hpay).2 (Finset.mem_biUnion.mpr ⟨z,hz,hy⟩)

lemma fanArea (hc : Cert I R c) (L : List Node) (U : Zone) (t : Node) :
    Sol I ((t.1 ∩ U) ∪ portals U t) ((plan L R).fan U t) := by
  apply max_good
  intro p hp
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
  have hz' : z ∈ portals U t := by simpa using hz
  apply (hc.sol (area U t z) z (by simp [area])).sub
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | h
  · exact Finset.mem_union_right _ hz'
  · exact Finset.mem_union_left _ h

lemma fanPure (hc : Cert I R c) (L : List Node) (U : Zone) (t : Node) {p : Path}
    (hp : p ∈ (plan L R).fan U t) : ∃ z ∈ portals U t, Inside (area U t z) p := by
  let f := fun z => R.paths (area U t z) z
  have step (xs : List ℕ) (he : p ∈ maxPack (xs.map f)) : ∃ z ∈ xs, Inside (area U t z) p := by
    induction xs with
    | nil => simp [maxPack] at he
    | cons z xs ih =>
      change p ∈ better (f z) (maxPack (xs.map f)) at he
      unfold better at he
      split at he
      · obtain ⟨v,hv,h⟩ := ih he
        exact ⟨v,by simp [hv],h⟩
      · exact ⟨z,by simp,(hc.sol (area U t z) z (by simp [area])).2 p he⟩
  simpa using step ((portals U t).sort (· ≤ ·)) hp

lemma edge_inv {e : Edge} {p : Path} (he : e ∈ pathEdges p) : e.swap ∈ pathEdges p := he.symm

lemma hits_area {p : Path} {e : Edge} {z : ℕ} (hp : p.Nodup)
    (hin : Inside (area U t z) p) (he : e ∈ pathEdges p) :
    e.1 ∈ t.1 ∨ e.2 ∈ t.1 := by
  have hd {p : Path} (hn : p.Nodup) {v : Edge} (hv : v ∈ p.zip p.tail) : v.1 ≠ v.2 := by
    induction p with
    | nil => simp at hv
    | cons x p ih =>
      cases p with
      | nil => simp at hv
      | cons y p =>
        rcases List.mem_cons.mp hv with rfl | hh
        · simpa using (show x ≠ y from fun he => (List.nodup_cons.mp hn).1 (by simp [he]))
        · exact ih (List.nodup_cons.mp hn).2 hh
  have hne : e.1 ≠ e.2 := he.elim (hd hp) (fun h => Ne.symm (hd hp h))
  rcases Finset.mem_insert.mp (hin.fst he) with h1 | h1
  · rcases Finset.mem_insert.mp (hin.fst (edge_inv he)) with h2 | h2
    · exact (hne (h1.trans h2.symm)).elim
    · exact Or.inr (Finset.mem_inter.mp h2).1
  · exact Or.inl (Finset.mem_inter.mp h1).1

theorem makeLaws (hd : Domain I L r) (hc : Cert I R c) : Laws (plan L R) I (r*c) where
  distinct := hd.nodup
  unique := hd.inj
  base := by
    intro U ps hp
    cases ps with
    | nil => rfl
    | cons p ps =>
      have hm : p ∈ p::ps := by simp
      obtain ⟨t,ht,hi,x,hx,hx'⟩ := hd.cover p (hp.1.1.1 _ hm)
      have hh := hp.2 p hm t ht hi
      have hn : 0 < level U t := Finset.card_pos.mpr
        ⟨x,Finset.mem_inter.mpr ⟨hx',hp.1.2 _ hm _ hx⟩⟩
      omega
  closed := by
    intro U t _ x hx
    exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1).2
  smaller := by
    intro U k t ht u hu _
    obtain ⟨hu,hk,hn⟩ := mem_select.mp hu
    exact descend hd hc (mem_select.mp ht).1 hu hn (by omega)
  valid := by
    intro U W k u hW hu hk hs
    obtain ⟨huL,hk',hn⟩ := mem_select.mp hu
    have he : portals U u ⊆ W := by
      have hsub : portals W u ⊆ portals U u := fun _ hx => Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp hx).1,hW (Finset.mem_inter.mp hx).2⟩
      have hEq := Finset.eq_of_subset_of_card_le hsub
        (show (portals U u).card ≤ (portals W u).card from hk.le.trans hk'.ge)
      rw [← hEq]
      exact Finset.inter_subset_right
    apply (fanArea hc L U u).sub
    apply Finset.union_subset _ he
    rcases hs with rfl | ⟨t,ht,rfl⟩
    · exact Finset.inter_subset_right
    · have ht' := (mem_select.mp ht).1
      exact contained hd hc ht' huL (descend hd hc ht' huL hn (by omega)) he
  apart := by
    intro U t u ht hu htu hut p hp q hq
    obtain ⟨z,hz,hi⟩ := fanPure hc L U t hp
    obtain ⟨w,hw,hj⟩ := fanPure hc L U u hq
    have ha (x : ℕ) (h : x ∈ t.1) (h' : x ∈ area U u w) : False := by
      rcases Finset.mem_insert.mp h' with rfl | h'
      · exact Finset.disjoint_left.mp (hd.away u hu t ht hut) (Finset.mem_inter.mp hw).1 h
      · exact (hd.lam t ht u hu ⟨x,Finset.mem_inter.mpr ⟨h,(Finset.mem_inter.mp h').1⟩⟩).elim htu hut
    apply Set.disjoint_left.mpr
    intro e h1 h2
    rcases hits_area ((fanArea hc L U t).1.1 p hp).1 hi h1 with hx | hy
    · exact ha e.1 hx (hj.fst h2)
    · exact ha e.2 hy (hj.fst (edge_inv h2))
  loss := by
    intro U t ht ps hp he
    apply le_trans _ (pay_le hd hc ht U)
    exact hit_bound hp.1 fun p h => loss_hit hd hc ht (hp.1.1 _ h) (hp.2 _ h) (he _ h)

def route (I : RoutingInput) (r : ℕ) (L : List Node) (R : Root) :=
  solve (plan L R) r (Finset.range I.order)

lemma range_ok {p : Path} (h : RoutesDemand I p) : Inside (Finset.range I.order) p := by
  intro x hx
  apply Finset.mem_range.mpr
  have he : ∀ (p : Path) (x : ℕ), p.head? = some x → x < I.order →
      (∀ a b, (a,b) ∈ p.zip p.tail → adj I a b) → ∀ v ∈ p, v < I.order := by
    intro q
    induction q with
    | nil => simp
    | cons a q ih =>
      intro z hz h hs v hv
      simp at hz
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hz.symm ▸ h
      cases q with
      | nil => simp at hv
      | cons b q =>
        obtain ⟨_,w,_,hw,_⟩ := hs a b (by simp)
        exact ih b rfl (hw ▸ w.isLt) (fun a b h => hs a b (List.mem_cons_of_mem _ h)) v hv
  obtain ⟨_,hs,d,_,h1,_⟩ := h
  exact he p _ h1 d.1.isLt hs x hx

theorem route_spec (hd : Domain I L r) (hc : Cert I R c) :
    Feasible I (route I r L R) ∧ ∀ ps, Feasible I ps →
      ps.length ≤ factor (r*c) r * (route I r L R).length := by
  obtain ⟨hf,ha⟩ := solve_spec (makeLaws hd hc) r (Finset.range I.order)
  refine ⟨hf.1,fun ps hp => ha ps ⟨⟨hp,fun p h => range_ok (hp.1 _ h)⟩,?_⟩⟩
  intro p _ t ht _
  exact (Finset.card_le_card Finset.inter_subset_left).trans (hd.width t ht)

end Sweep
open OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs
open SimpleGraph
namespace BagSplit

variable {m : ℕ} {T : SimpleGraph (Fin m)}

def side (T : SimpleGraph (Fin m)) (x y z : Fin m) :=
  (T.deleteEdges {s(x,y)}).Reachable y z

theorem opposites (ht : T.IsTree) {x y z : Fin m} (h : T.Adj x y)
    (h₁ : side T x y z) (h₂ : side T y x z) : False := by
  unfold side at *
  rw [Sym2.eq_swap] at h₂
  exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic h)
    (h₂.trans h₁.symm)

lemma centroid (ht : T.IsTree) (B : Finset ℕ) (f : ℕ → Fin m) :
    ∃ t, ∀ u, T.Adj t u → ∀ S ⊆ B, (∀ x ∈ S, side T t u (f x)) → 2 * S.card ≤ B.card := by
  classical
  by_contra! h
  choose u hu S hs ha hc using h
  let g (t : Fin m) : Sym2 (Fin m) := s(t,u t)
  have hg : Function.Injective g := by
    intro a b e
    rcases Sym2.eq_iff.mp e with e | ⟨e₁,e₂⟩
    · exact e.1
    have dis : Disjoint (S a) (S b) := by
      apply Finset.disjoint_left.mpr
      intro z h₁ h₂
      have hba := ha b z h₂
      rw [← e₁] at hba
      rw [← e₂] at hba
      exact opposites ht (hu a) (ha a z h₁) hba
    have hsum := Finset.card_le_card (Finset.union_subset (hs a) (hs b))
    rw [Finset.card_union_of_disjoint dis] at hsum
    have := hc a
    have := hc b
    omega
  have hsub : Finset.univ.image g ⊆ T.edgeFinset := by
    intro e he
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
    exact mem_edgeFinset.mpr (hu a)
  have hsmall := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hg, Finset.card_univ] at hsmall
  have hh := ht.card_edgeFinset
  omega

lemma avoid {x u v t : Fin m} (p : T.Walk u v) (h : t ∉ p.support) :
    (T.deleteEdges {s(t,x)}).Reachable u v := by
  induction p with
  | nil => exact .rfl
  | @cons a b c e p ih =>
    rw [Walk.support_cons, List.mem_cons, not_or] at h
    have hb : b ≠ t := fun he => h.2 (he ▸ p.start_mem_support)
    have ha := Ne.symm h.1
    have he : (T.deleteEdges {s(t,x)}).Adj a b := deleteEdges_adj.mpr
      ⟨e,by simp [ha,hb]⟩
    exact he.reachable.trans (ih h.2)

lemma first_side (ht : T.IsTree) {t z : Fin m} (hz : z ≠ t) :
    ∃ u, T.Adj t u ∧ side T t u z := by
  obtain ⟨p,hp,_⟩ := ht.existsUnique_path t z
  cases p with
  | nil => exact (hz rfl).elim
  | cons h q =>
    have hn := hp.support_nodup
    rw [Walk.support_cons,List.nodup_cons] at hn
    exact ⟨_,h,avoid q hn.1⟩

lemma side_transfer {t u a b : Fin m} {s : Set (Fin m)} (h : (T.induce s).Connected)
    (hn : t ∉ s) (ha : a ∈ s) (hb : b ∈ s) (hs : side T t u a) : side T t u b := by
  obtain ⟨p⟩ := h ⟨a,ha⟩ ⟨b,hb⟩
  suffices ∀ i j : s, (T.induce s).Walk i j →
      (T.deleteEdges {s(t,u)}).Reachable i.val j.val from
    SimpleGraph.Reachable.trans hs (this _ _ p)
  intro i j q
  induction q with
  | nil => exact .rfl
  | @cons a b c e p ih =>
    have hne (z : s) : z.val ≠ t := fun he => hn (he ▸ z.property)
    have he : (T.deleteEdges {s(t,u)}).Adj a.val b.val :=
      deleteEdges_adj.mpr ⟨e,by simp [hne]⟩
    exact he.reachable.trans ih

def arc (I : RoutingInput) (x y : ℕ) : Prop :=
  ∃ a b : Fin I.order, a.val = x ∧ b.val = y ∧ I.graph.Adj a b

def Cohesive (I : RoutingInput) (S : Finset ℕ) : Prop :=
  ∀ P : ℕ → Prop, (∃ x ∈ S, P x) →
    (∀ x ∈ S, ∀ y ∈ S, arc I x y → P x → P y) → ∀ y ∈ S, P y

lemma balanced {I : RoutingInput} {r : ℕ} (htw : HasTreewidthAtMost I r)
    (B : Finset ℕ) :
    ∃ X : Finset ℕ, X.card ≤ r+1 ∧
      ∀ S : Finset ℕ, Cohesive I S → Disjoint S X →
        S ⊆ Finset.range I.order → 2*(S ∩ B).card ≤ B.card := by
  classical
  obtain ⟨m,T,bag,ht,hsize,hbag,hedge,hconn⟩ := htw
  choose g hg using hbag
  let root : Fin m := Classical.choice ht.connected.nonempty
  let f (x : ℕ) := if h : x < I.order then g ⟨x,h⟩ else root
  have fval (x : Fin I.order) : f x.val = g x := by simp [f]
  obtain ⟨t,hm⟩ := centroid ht B f
  let X := (bag t).image Fin.val
  refine ⟨X, Finset.card_image_le.trans (hsize t), ?_⟩
  intro S hco hd hb
  by_cases he : S.Nonempty
  · obtain ⟨x,hx⟩ := he
    have ht' (v : Fin I.order) (hv : v.val ∈ S) : v ∉ bag t :=
      fun h => Finset.disjoint_left.mp hd hv (Finset.mem_image_of_mem Fin.val h)
    have hxt : f x ≠ t := by
      let w : Fin I.order := ⟨x, Finset.mem_range.mp (hb hx)⟩
      change f w.val ≠ t
      rw [fval]
      exact fun h => ht' w hx (h ▸ hg w)
    obtain ⟨u,hu,hux⟩ := first_side ht hxt
    apply hm u hu (S ∩ B) Finset.inter_subset_right
    suffices ∀ y ∈ S, side T t u (f y) from fun y hy => this y (Finset.mem_inter.mp hy).1
    apply hco (fun y => side T t u (f y)) ⟨x,hx,hux⟩
    intro a ha b hb had hs
    obtain ⟨i,j,rfl,rfl,he⟩ := had
    obtain ⟨z,hi,hj⟩ := hedge _ _ he
    rw [fval] at hs ⊢
    exact side_transfer (hconn j) (ht' j hb) hj (hg j)
      (side_transfer (hconn i) (ht' i ha) (hg i) hi hs)
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

end BagSplit

namespace BagSplit
variable {I : RoutingInput} {C D S X B : Finset ℕ}

instance (I : RoutingInput) (x y : ℕ) : Decidable (arc I x y) := by
  change Decidable (∃ a b : Fin I.order, a.val = x ∧ b.val = y ∧ I.adjacency a b = true)
  infer_instance

lemma arc.symm {x y : ℕ} (h : arc I x y) : arc I y x := by
  obtain ⟨a,b,rfl,rfl,he⟩ := h
  exact ⟨b,a,rfl,rfl,he.symm⟩

def front (I : RoutingInput) (C : Finset ℕ) :=
  ((Finset.range I.order) \ C).filter fun y => ∃ x ∈ C, arc I x y

theorem mem_front {y : ℕ} :
    y ∈ front I C ↔ y ∉ C ∧ ∃ x ∈ C, arc I x y := by
  simp only [front,Finset.mem_filter,Finset.mem_sdiff]
  refine ⟨fun h => ⟨h.1.2,h.2⟩,?_⟩
  rintro ⟨hn,h⟩
  refine ⟨⟨?_,hn⟩,h⟩
  obtain ⟨x,_,a,b,rfl,rfl,_⟩ := h
  exact Finset.mem_range.mpr b.isLt

def ClosedIn (I : RoutingInput) (D S : Finset ℕ) :=
  D ⊆ S ∧ ∀ x ∈ D, ∀ y ∈ S, arc I x y → y ∈ D

def Component (I : RoutingInput) (D S : Finset ℕ) :=
  D.Nonempty ∧ ClosedIn I D S ∧ Cohesive I D

theorem extend (h : Cohesive I D) (Y : Finset ℕ)
    (hy : Y ⊆ front I D) : Cohesive I (D ∪ Y) := by
  intro P hp hstep
  obtain ⟨a,ha,hpa⟩ := hp
  have h' : ∃ a ∈ D, P a := by
    rcases Finset.mem_union.mp ha with h | h
    · exact ⟨a,h,hpa⟩
    obtain ⟨x,hx,hxa⟩ := (mem_front.mp (hy h)).2
    exact ⟨x,hx,hstep a ha x (Finset.mem_union_left _ hx) hxa.symm hpa⟩
  have hD := h P h' (fun x hx y hy => hstep x (Finset.mem_union_left _ hx) y
    (Finset.mem_union_left _ hy))
  intro z hz
  rcases Finset.mem_union.mp hz with h | h
  · exact hD _ h
  obtain ⟨x,hx,hxz⟩ := (mem_front.mp (hy h)).2
  exact hstep x (Finset.mem_union_left _ hx) z hz hxz (hD x hx)

theorem wall_child (h : ClosedIn I D (C \ X)) : front I D ⊆ front I C ∪ X := by
  intro y hy
  obtain ⟨hn,x,hx,hxy⟩ := mem_front.mp hy
  by_cases hy : y ∈ C
  · exact Finset.mem_union_right _ (by
      by_contra hz
      exact hn (h.2 _ hx _ (Finset.mem_sdiff.mpr ⟨hy,hz⟩) hxy))
  exact Finset.mem_union_left _ (mem_front.mpr
    ⟨hy,x,(Finset.mem_sdiff.mp (h.1 hx)).1,hxy⟩)

theorem exists_split {r : ℕ} (htw : HasTreewidthAtMost I r)
    (hC : C ⊆ Finset.range I.order) (hne : C.Nonempty)
    (hsmall : (front I C).card ≤ 2*(r+2)) :
    ∃ X : Finset ℕ, X ⊆ C ∧ X.Nonempty ∧ X.card ≤ r+2 ∧
      ∀ D, Component I D (C \ X) → (front I D).card ≤ 2*(r+2) := by
  obtain ⟨z,hz⟩ := hne
  obtain ⟨T,hs,hbal⟩ := balanced htw (front I C)
  let X := insert z T
  have hX : X.card ≤ r+2 := by
    have h := Finset.card_insert_le z T
    unfold X; omega
  refine ⟨C ∩ X, Finset.inter_subset_left, ⟨z,Finset.mem_inter.mpr
    ⟨hz,Finset.mem_insert_self ..⟩⟩, (Finset.card_le_card Finset.inter_subset_right).trans hX, ?_⟩
  intro D hd
  rw [show C \ (C ∩ X) = C \ X by ext; simp] at hd
  let Y := front I D \ X
  have hy : Y ⊆ front I C := by
    intro y hy
    obtain ⟨h,hx⟩ := Finset.mem_sdiff.mp hy
    exact (Finset.mem_union.mp (wall_child hd.2.1 h)).resolve_right hx
  have hco := extend hd.2.2 Y Finset.sdiff_subset
  have hdis : Disjoint (D ∪ Y) T := by
    refine Finset.disjoint_left.mpr fun y h ht => ?_
    have hx : y ∈ X := Finset.mem_insert_of_mem ht
    rcases Finset.mem_union.mp h with h|h
    · exact (Finset.mem_sdiff.mp (hd.2.1.1 h)).2 hx
    · exact (Finset.mem_sdiff.mp h).2 hx
  have hb := hbal _ hco hdis (by
    intro y h
    rcases Finset.mem_union.mp h with h | h
    · exact hC (Finset.mem_sdiff.mp (hd.2.1.1 h)).1
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hy h)).1).1)
  have hc : Y.card ≤ ((D ∪ Y) ∩ front I C).card := Finset.card_le_card fun y h =>
    Finset.mem_inter.mpr ⟨Finset.mem_union_right _ h,hy h⟩
  have hle : (front I D).card ≤ Y.card + X.card := by
    apply le_trans _ (Finset.card_union_le _ _)
    apply Finset.card_le_card
    intro y h
    by_cases hm : y ∈ X
    · exact Finset.mem_union_right _ hm
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h,hm⟩)
  omega

end BagSplit

namespace BagSplit
abbrev Cell := Finset ℕ
variable {I : RoutingInput} {A X Y C D : Cell} {x y : ℕ}

def expand (I : RoutingInput) (A S : Cell) : Cell :=
  A.filter fun y => y ∈ S ∨ ∃ x ∈ S, arc I x y

def grow (I : RoutingInput) (A : Cell) (x : ℕ) (n : ℕ) : Cell :=
  (expand I A)^[n] {x}

theorem expand_mono (I : RoutingInput) (hs : X ⊆ A) : X ⊆ expand I A X :=
  fun _ h => Finset.mem_filter.mpr ⟨hs h,Or.inl h⟩

theorem grow_in (I : RoutingInput) (hx : x ∈ A) (n : ℕ) :
    x ∈ grow I A x n ∧ grow I A x n ⊆ A ∧ Cohesive I (grow I A x n) := by
  induction n with
  | zero =>
    refine ⟨Finset.mem_singleton_self _,Finset.singleton_subset_iff.mpr hx,?_⟩
    simp [grow,Cohesive]
  | succ n ih =>
    let S := grow I A x n
    rw [grow,Function.iterate_succ_apply']
    have hs : S ⊆ expand I A S := expand_mono I ih.2.1
    refine ⟨hs ih.1,Finset.filter_subset _ _,?_⟩
    intro P hp hclosed
    obtain ⟨z,hz,hpz⟩ := hp
    have h' : ∃ w ∈ S, P w := by
      rcases (Finset.mem_filter.mp hz).2 with h | ⟨w,hw,he⟩
      · exact ⟨z,h,hpz⟩
      · exact ⟨w,hw,hclosed z hz w (hs hw) he.symm hpz⟩
    have hall := ih.2.2 P h' (fun a ha b hb => hclosed _ (hs ha) _ (hs hb))
    intro y hy
    rcases (Finset.mem_filter.mp hy).2 with h | ⟨w,hw,he⟩
    · exact hall _ h
    · exact hclosed w (hs hw) y hy he (hall w hw)

theorem grow_closed (I : RoutingInput) (hx : x ∈ A) (n : ℕ) :
    ClosedIn I (grow I A x n) A ∨ n < (grow I A x n).card := by
  induction n with
  | zero => simp [grow]
  | succ n ih =>
    have hs := (grow_in I hx n).2.1
    have he : grow I A x (n+1) = expand I A (grow I A x n) := Function.iterate_succ_apply' .. 
    by_cases hc : ClosedIn I (grow I A x n) A
    · left
      have h' : expand I A (grow I A x n) ⊆ grow I A x n := by
        intro y hy
        obtain ⟨hy,h | ⟨w,hw,h⟩⟩ := Finset.mem_filter.mp hy
        · exact h
        · exact hc.2 w hw y hy h
      rwa [he,Finset.Subset.antisymm h' (expand_mono I hs)]
    have hlt := ih.resolve_left hc
    have hne : ¬ expand I A (grow I A x n) ⊆ grow I A x n := by
      exact fun h => hc ⟨hs,fun w hw y hy had => h (Finset.mem_filter.mpr ⟨hy,.inr ⟨w,hw,had⟩⟩)⟩
    have hh := Finset.card_lt_card (show grow I A x n ⊂ expand I A (grow I A x n)
      from ⟨expand_mono I hs,hne⟩)
    right
    rw [he]
    omega

def comp (I : RoutingInput) (A : Cell) (x : ℕ) := grow I A x A.card

theorem comp_spec (I : RoutingInput) (hx : x ∈ A) :
    x ∈ comp I A x ∧ Component I (comp I A x) A := by
  obtain ⟨hm,hs,hc⟩ := grow_in I hx A.card
  exact ⟨hm,⟨x,hm⟩,(grow_closed I hx _).resolve_right
    (Nat.not_lt.mpr (Finset.card_le_card hs)),hc⟩

theorem comp_mono (h : Component I C A) (h' : Component I D A)
    (he : (C ∩ D).Nonempty) : C ⊆ D := by
  obtain ⟨x,hx⟩ := he
  obtain ⟨hc,hd⟩ := Finset.mem_inter.mp hx
  exact fun y hy => h.2.2 (· ∈ D) ⟨x,hc,hd⟩
    (fun u _ v hv he hu => h'.2.1.2 u hu v (h.2.1.1 hv) he) y hy

def regions (I : RoutingInput) (A : Cell) :=
  ((A.sort (· ≤ ·)).map (comp I A)).dedup

lemma mem_regions : D ∈ regions I A ↔ Component I D A := by
  rw [regions,List.mem_dedup,List.mem_map]
  constructor
  · rintro ⟨x,h,rfl⟩
    exact (comp_spec I (by simpa using h : x ∈ A)).2
  · intro h
    obtain ⟨x,hx⟩ := h.1
    have ha := h.2.1.1 hx
    obtain ⟨hm,hc⟩ := comp_spec I ha
    exact ⟨x,by simpa using ha,Finset.Subset.antisymm
      (comp_mono hc h ⟨x,Finset.mem_inter.mpr ⟨hm,hx⟩⟩)
      (comp_mono h hc ⟨x,Finset.mem_inter.mpr ⟨hx,hm⟩⟩)⟩

def choices (A : Cell) : ℕ → List Cell
  | 0 => [∅]
  | k+1 => let last := choices A k
           last ++ (A.sort (· ≤ ·)).flatMap fun x => last.map (insert x)

theorem choices_mem (h : X ⊆ A) (n : ℕ) (hc : X.card ≤ n) : X ∈ choices A n := by
  induction n generalizing X with
  | zero =>
    have : X = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [choices,this]
  | succ n ih =>
    rw [choices]
    by_cases hne : X.Nonempty
    · obtain ⟨x,hx⟩ := hne
      have hm := ih ((Finset.erase_subset x X).trans h) (by rw [Finset.card_erase_of_mem hx]; omega)
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,by simpa using h hx,
        List.mem_map.mpr ⟨_,hm,Finset.insert_erase hx⟩⟩)
    · exact List.mem_append_left _ (ih h (by simp [Finset.not_nonempty_iff_eq_empty.mp hne]))

def Fits (I : RoutingInput) (r : ℕ) (C X : Cell) :=
  X ⊆ C ∧ X.Nonempty ∧ X.card ≤ r+2 ∧
    ∀ D ∈ regions I (C \ X), (front I D).card ≤ 2*(r+2)

instance (I : RoutingInput) (r : ℕ) (C X : Cell) : Decidable (Fits I r C X) := by
  unfold Fits
  infer_instance

def separator (I : RoutingInput) (r : ℕ) (C : Cell) :=
  ((choices C (r+2)).find? (fun X => decide (Fits I r C X))).getD C

theorem fits_separator {r : ℕ} (htw : HasTreewidthAtMost I r)
    (hC : C ⊆ Finset.range I.order) (hne : C.Nonempty)
    (hsmall : (front I C).card ≤ 2*(r+2)) : Fits I r C (separator I r C) := by
  obtain ⟨X,hx,hn,hcard,h⟩ := exists_split htw hC hne hsmall
  have hf : Fits I r C X := ⟨hx,hn,hcard,fun D hd => h D (mem_regions.mp hd)⟩
  unfold separator
  cases he : (choices C (r+2)).find? (fun X => decide (Fits I r C X)) with
  | none =>
    have := List.find?_eq_none.mp he X (choices_mem hx _ hcard)
    simp [hf] at this
  | some z => have hz := List.find?_some he; exact of_decide_eq_true hz

end BagSplit

namespace BagSplit
open Sweep
variable {I : RoutingInput} {r : ℕ} {A B C D : Cell}

def decomp (I : RoutingInput) (r : ℕ) : ℕ → Cell → List Cell
  | 0, _ => []
  | n+1, C =>
    C :: ((regions I (C \ separator I r C)).flatMap (decomp I r n))

def bag (I : RoutingInput) (r : ℕ) (C : Cell) := front I C ∪ separator I r C

def Pair (I : RoutingInput) (r : ℕ) (C D : Cell) :=
  ((C ∩ D).Nonempty → C ⊆ D ∨ D ⊆ C) ∧ (¬ C ⊆ D → Disjoint (bag I r C) D)

def Built (I : RoutingInput) (r : ℕ) (C : Cell) (cs : List Cell) :=
  (∀ A ∈ cs, A ⊆ C ∧ (bag I r A).card ≤ 3*(r+2)) ∧
  (∀ A ∈ cs, ∀ B ∈ cs, Pair I r A B) ∧
  ∀ p, RoutesDemand I p → Inside C p → ∃ A ∈ cs, Inside A p ∧ ∃ x ∈ p, x ∈ bag I r A

lemma distinct_comps (hA : Component I A C) (hB : Component I B C) (hne : A ≠ B) :
    Disjoint A B ∧ ∀ x ∈ A, ∀ y ∈ B, ¬ arc I x y := by
  have hd : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun x h1 h2 => hne (Finset.Subset.antisymm ?_ ?_)
    · exact comp_mono hA hB ⟨x,Finset.mem_inter.mpr ⟨h1,h2⟩⟩
    · exact comp_mono hB hA ⟨x,Finset.mem_inter.mpr ⟨h2,h1⟩⟩
  exact ⟨hd,fun x hx y hy he =>
    Finset.disjoint_left.mp hd (hA.2.1.2 x hx y (hB.2.1.1 hy) he) hy⟩

lemma separated {E : Cell} (hA : Component I A E) (hB : Component I B E) (hne : A ≠ B)
    (hs : C ⊆ A) (ht : D ⊆ B) (hr : separator I r C ⊆ C) : Pair I r C D := by
  obtain ⟨hd,ha⟩ := distinct_comps hA hB hne
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨hx,hy⟩ := Finset.mem_inter.mp hx
    exact (Finset.disjoint_left.mp hd (hs hx) (ht hy)).elim
  · intro _
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    rcases Finset.mem_union.mp hx with h|h
    · obtain ⟨y,hy',he⟩ := (mem_front.mp h).2
      exact ha y (hs hy') x (ht hy) he
    · exact Finset.disjoint_left.mp hd (hs (hr h)) (ht hy)

lemma path_one_component {p : Sweep.Path} (h : RoutesDemand I p) (hi : Inside C p) :
    ∃ A ∈ regions I C, Inside A p := by
  obtain ⟨x,hx,_⟩ := Sweep.path_ne h
  obtain ⟨hm,hc⟩ := comp_spec I (hi x hx)
  refine ⟨_,mem_regions.mpr hc,?_⟩
  by_contra hn
  obtain ⟨u,_,v,hv,hu,hv',he,_⟩ := Sweep.link h _ ⟨x,hx,hm⟩ hn
  exact hv' (hc.2.1.2 u hu v (hi v hv) he)

def Correct (I : RoutingInput) (r : ℕ) (C : Cell) (cs : List Cell) :=
  Built I r C cs ∧ ∀ A ∈ cs, separator I r A ⊆ A

lemma build_ok (htw : HasTreewidthAtMost I r) (n : ℕ) (hn : C.card ≤ n)
    (hC : C ⊆ Finset.range I.order) (hb : (front I C).card ≤ 2*(r+2)) :
    Correct I r C (decomp I r n C) := by
  induction n generalizing C with
  | zero =>
    refine ⟨⟨by simp [decomp],by simp [decomp],?_⟩,by simp [decomp]⟩
    intro p hp hi
    obtain ⟨x,hx,_⟩ := Sweep.path_ne hp
    have := Finset.card_pos.mpr (show C.Nonempty from ⟨x,hi x hx⟩)
    omega
  | succ n ih =>
    by_cases hne : C.Nonempty
    · obtain ⟨hsub,he,hsize,hfront⟩ := fits_separator htw hC hne hb
      let E := C \ separator I r C
      let F := decomp I r n
      have hh (A : Cell) (ha : A ∈ regions I E) : Correct I r A (F A) := by
        have hs := (mem_regions.mp ha).2.1.1
        have hle := Finset.card_le_card hs
        have hE : E.card = C.card - (separator I r C).card :=
          Finset.card_sdiff_of_subset hsub
        have := Finset.card_pos.mpr he
        exact ih (by omega) (hs.trans (Finset.sdiff_subset.trans hC)) (hfront A ha)
      have small (A : Cell) (ha : A ∈ regions I E) (B : Cell) (hB : B ∈ F A) : B ⊆ E :=
        ((hh A ha).1.1 B hB).1.trans (mem_regions.mp ha).2.1.1
      change Correct I r C (C :: (regions I E).flatMap F)
      refine ⟨⟨?_,?_,?_⟩,?_⟩
      · intro A hA
        rcases List.mem_cons.mp hA with rfl|hA
        · refine ⟨Finset.Subset.refl _,?_⟩
          exact (Finset.card_union_le _ _).trans (by omega)
        · obtain ⟨D,hD,hA⟩ := List.mem_flatMap.mp hA
          exact ⟨(small D hD A hA).trans Finset.sdiff_subset,((hh D hD).1.1 A hA).2⟩
      · intro A hA B hB
        rcases List.mem_cons.mp hA with hA | hA
        · subst A
          rcases List.mem_cons.mp hB with hB | hB
          · subst B
            exact ⟨fun _ => .inl (Finset.Subset.refl _),fun h => (h (Finset.Subset.refl _)).elim⟩
          · obtain ⟨D,hD,hB⟩ := List.mem_flatMap.mp hB
            have hs := small D hD B hB
            refine ⟨fun _ => .inr (hs.trans Finset.sdiff_subset),fun _ =>
              Finset.disjoint_left.mpr fun x hx hx' => ?_⟩
            obtain ⟨hy,hz⟩ := Finset.mem_sdiff.mp (hs hx')
            exact (Finset.mem_union.mp hx).elim (fun h => (mem_front.mp h).1 hy) hz
        obtain ⟨D,hD,hA⟩ := List.mem_flatMap.mp hA
        rcases List.mem_cons.mp hB with hB | hB
        · subst B
          have hs := (small D hD A hA).trans Finset.sdiff_subset
          exact ⟨fun _ => .inl hs,fun h => (h hs).elim⟩
        obtain ⟨D',hD',hB⟩ := List.mem_flatMap.mp hB
        by_cases heq : D = D'
        · subst D'
          exact (hh D hD).1.2.1 A hA B hB
        · exact separated (mem_regions.mp hD) (mem_regions.mp hD') heq
            ((hh D hD).1.1 A hA).1 ((hh D' hD').1.1 B hB).1 ((hh D hD).2 A hA)
      · intro p hp hi
        by_cases hh' : ∃ x ∈ p, x ∈ bag I r C
        · exact ⟨C,List.mem_cons_self ..,hi,hh'⟩
        have hi' : Inside E p := fun x hx => Finset.mem_sdiff.mpr
          ⟨hi x hx, fun h => hh' ⟨x,hx,Finset.mem_union_right _ h⟩⟩
        obtain ⟨D,hD,hpD⟩ := path_one_component hp hi'
        obtain ⟨A,hA,hpA⟩ := (hh D hD).1.2.2 p hp hpD
        exact ⟨A,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨D,hD,hA⟩),hpA⟩
      · intro A hA
        rcases List.mem_cons.mp hA with rfl|hA
        · exact hsub
        · obtain ⟨D,hD,hA⟩ := List.mem_flatMap.mp hA
          exact (hh D hD).2 A hA
    · have he : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst C
      have hv : regions I (∅ : Cell) = [] := by simp [regions]
      have hs : separator I r ∅ = ∅ := by
        unfold separator
        cases h : (choices ∅ (r+2)).find? (fun X => decide (Fits I r ∅ X)) with
        | none => rfl
        | some x =>
          have hh := List.find?_some h
          have hx : Fits I r ∅ x := of_decide_eq_true hh
          exact Finset.Subset.antisymm hx.1 (Finset.empty_subset _)
      have hf : front I ∅ = ∅ := by ext; simp [mem_front]
      rw [decomp,Finset.empty_sdiff,hv,List.flatMap_nil]
      refine ⟨⟨by simp [bag,hs,hf],?_,?_⟩,by simp [hs]⟩
      · simp [Pair]
      · intro p hp hi
        obtain ⟨x,hx,_⟩ := Sweep.path_ne hp
        exact (Finset.notMem_empty x (hi _ hx)).elim

def makeNodes (r : ℕ) (I : RoutingInput) : List Sweep.Node :=
  (decomp I r I.order (Finset.range I.order)).dedup.map (fun C => (C,bag I r C))

theorem domain_spec (htw : HasTreewidthAtMost I r) :
    Domain I (makeNodes r I) (3*(r+2)) := by
  let cs := decomp I r I.order (Finset.range I.order)
  have hb : front I (Finset.range I.order) = ∅ := by simp [front]
  have hh : Built I r (Finset.range I.order) cs :=
    (build_ok htw I.order (by simp) (Finset.Subset.refl _) (by simp [hb])).1
  have hm (t : Sweep.Node) : t ∈ makeNodes r I ↔ t.1 ∈ cs ∧ t.2 = bag I r t.1 := by
    rcases t with ⟨A,B⟩
    simp [makeNodes,cs,eq_comm]
  constructor
  · exact (List.nodup_dedup _).map (fun _ _ h => congrArg Prod.fst h)
  · intro t ht u hu he
    exact Prod.ext he (by rw [(hm t).mp ht |>.2,(hm u).mp hu |>.2,he])
  · intro t ht u hu
    exact (hh.2.1 _ ((hm t).mp ht).1 _ ((hm u).mp hu).1).1
  · intro t ht u hu h
    rw [((hm t).mp ht).2]
    exact (hh.2.1 _ ((hm t).mp ht).1 _ ((hm u).mp hu).1).2 h
  · intro t ht x hx y had hy
    rw [((hm t).mp ht).2]
    exact Finset.mem_union_left _ (mem_front.mpr ⟨hy,x,hx,had⟩)
  · intro t ht
    rw [((hm t).mp ht).2]
    exact (hh.1 _ ((hm t).mp ht).1).2
  · intro p hp
    obtain ⟨C,hC,hpC⟩ := hh.2.2 _ hp (range_ok hp)
    exact ⟨(C,bag I r C),(hm _).mpr ⟨hC,rfl⟩,hpC⟩

end BagSplit

namespace Hub
open Sweep
abbrev Pair := ℕ × ℕ
abbrev Rel := ℕ → ℕ → Bool

variable {A U : Zone} {x y z : ℕ} {p q : Sweep.Path} {R : Rel} {ps : Pack}

def Trail (A : Zone) (R : Rel) (z : ℕ) (p : Sweep.Path) :=
  Inside A p ∧ p.Nodup ∧ p.getLast? = some z ∧ ∀ e ∈ p.zip p.tail, R e.1 e.2

def start (p : Sweep.Path) := p.headD 0
def seen (ps : Pack) := (ps.map start).toFinset
def step (A : Zone) (R : Rel) (ps : Pack) :=
  ps ++ ((A \ seen ps).sort (· ≤ ·)).filterMap (fun x =>
    (ps.find? fun p => R x (start p)).map (x :: ·))

def wave (A : Zone) (R : Rel) (z : ℕ) (n : ℕ) := (step A R)^[n] [[z]]
def tab (A : Zone) (R : Rel) (z : ℕ) := wave A R z A.card
def findPath (A : Zone) (R : Rel) (z x : ℕ) :=
  (tab A R z).find? (fun p => decide (start p = x))

lemma seen_iff : x ∈ seen ps ↔ ∃ p ∈ ps, start p = x := by simp [seen]
lemma trail_start (h : Trail A R z p) : p.head? = some (start p) := by
  cases p with
  | nil => simp [Trail] at h
  | cons => rfl

lemma seen_step (A : Zone) (R : Rel) (ps : Pack) : seen ps ⊆ seen (step A R ps) := by
  intro x hx
  obtain ⟨p,hp,he⟩ := seen_iff.mp hx
  exact seen_iff.mpr ⟨p,List.mem_append_left _ hp,he⟩

lemma wave_valid (R : Rel) (hz : z ∈ A) (n : ℕ) (p : Sweep.Path) (hp : p ∈ wave A R z n) :
    Trail A R z p ∧ Inside (seen (wave A R z n)) p := by
  induction n generalizing p with
  | zero =>
    simp [wave] at hp
    subst p
    simp [Trail,Inside,wave,seen,start,hz]
  | succ n ih =>
    let ps := wave A R z n
    have he : wave A R z (n+1) = step A R ps := Function.iterate_succ_apply' ..
    rw [he] at hp ⊢
    rcases List.mem_append.mp hp with hp|hp
    · exact ⟨(ih _ hp).1,(ih _ hp).2.sub (seen_step _ _ _)⟩
    obtain ⟨x,hx,hf⟩ := List.mem_filterMap.mp hp
    have hx' : x ∈ A \ seen ps := by simpa using hx
    obtain ⟨hxA,hxout⟩ := Finset.mem_sdiff.mp hx'
    obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp hf
    obtain ⟨ht,hi⟩ := ih q (List.mem_of_find?_eq_some hq)
    have hr := List.find?_some hq
    have hxmem : x ∈ seen (step A R ps) :=
      seen_iff.mpr ⟨x::q,List.mem_append_right _ (List.mem_filterMap.mpr ⟨x,hx,hf⟩),rfl⟩
    refine ⟨⟨?_,List.nodup_cons.mpr ⟨fun h => hxout (hi _ h),ht.2.1⟩,?_,?_⟩,?_⟩
    · intro v hv
      exact (List.mem_cons.mp hv).elim (fun h => h.symm ▸ hxA) (ht.1 v)
    · have hn : q ≠ [] := by intro h; simp [Trail,h] at ht
      rw [List.getLast?_cons_of_ne_nil hn]
      exact ht.2.2.1
    · cases q with
      | nil => simp
      | cons y q =>
        intro e h
        rcases List.mem_cons.mp h with rfl | h
        · exact hr
        · exact ht.2.2.2 _ h
    · intro v hv
      exact (List.mem_cons.mp hv).elim (fun h => h.symm ▸ hxmem)
        ((hi.sub (seen_step _ _ _)) v)

def Stable (A : Zone) (R : Rel) (S : Zone) :=
  ∀ x ∈ A, ∀ y ∈ S, R x y → x ∈ S

lemma one_step (hx : x ∈ A) (hy : y ∈ seen ps) (hr : R x y) : x ∈ seen (step A R ps) := by
  by_cases hs : x ∈ seen ps
  · exact seen_step _ _ _ hs
  obtain ⟨q,hq,rfl⟩ := seen_iff.mp hy
  cases h : ps.find? (fun p => R x (start p)) with
  | none => exact (List.find?_eq_none.mp h q hq hr).elim
  | some p =>
    exact seen_iff.mpr ⟨x::p,List.mem_append_right _ (List.mem_filterMap.mpr
      ⟨x,by simp [hx,hs],by simp [h]⟩),rfl⟩

lemma wave_full (R : Rel) (hz : z ∈ A) :
    z ∈ seen (tab A R z) ∧ seen (tab A R z) ⊆ A ∧ Stable A R (seen (tab A R z)) := by
  have base (n : ℕ) : z ∈ seen (wave A R z n) ∧ seen (wave A R z n) ⊆ A := by
    constructor
    · induction n with
      | zero => simp [wave,seen,start]
      | succ n ih =>
        rw [wave,Function.iterate_succ_apply']
        exact seen_step _ _ _ ih
    · intro y hy
      obtain ⟨q,hq,rfl⟩ := seen_iff.mp hy
      have ht := (wave_valid R hz n q hq).1
      exact ht.1 _ (List.mem_of_mem_head? (trail_start ht))
  have hk (n : ℕ) : Stable A R (seen (wave A R z n)) ∨ n < (seen (wave A R z n)).card := by
    induction n with
    | zero => exact .inr (Finset.card_pos.mpr ⟨_,(base _).1⟩)
    | succ n ih =>
      let ps := wave A R z n
      rw [wave,Function.iterate_succ_apply']
      by_cases h : Stable A R (seen ps)
      · left
        have hsub : seen (step A R ps) ⊆ seen ps := by
          intro x hx
          obtain ⟨p,hp,rfl⟩ := seen_iff.mp hx
          rcases List.mem_append.mp hp with hp|hp
          · exact seen_iff.mpr ⟨_,hp,rfl⟩
          obtain ⟨v,hv,hv'⟩ := List.mem_filterMap.mp hp
          obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp hv'
          have ha : v ∈ A \ seen ps := by simpa using hv
          have hr := List.find?_some hq
          exact h _ (Finset.mem_sdiff.mp ha).1 _ (seen_iff.mpr ⟨_,List.mem_of_find?_eq_some hq,rfl⟩)
            hr
        exact fun _ hx _ hy hxy => seen_step _ _ _ (h _ hx _ (hsub hy) hxy)
      · right
        have hlt := ih.resolve_left h
        have hne : ¬ seen (step A R ps) ⊆ seen ps :=
          fun hh => h fun _ hx _ hy hxy => hh (one_step hx hy hxy)
        exact lt_of_le_of_lt (Nat.succ_le_of_lt hlt)
          (Finset.card_lt_card (show seen ps ⊂ seen (step A R ps) from ⟨seen_step _ _ _, hne⟩))
  exact ⟨(base _).1,(base _).2,(hk _).resolve_right
    (Nat.not_lt.mpr (Finset.card_le_card (base _).2))⟩

lemma find_sound (hz : z ∈ A) (h : findPath A R z x = some p) :
    Trail A R z p ∧ p.head? = some x := by
  have hp := (wave_valid R hz A.card p (List.mem_of_find?_eq_some h)).1
  have hm := List.find?_some h
  have he : start p = x := of_decide_eq_true hm
  exact ⟨hp, (trail_start hp).trans (congrArg some he)⟩

lemma find_none (h : findPath A R z x = none) : x ∉ seen (tab A R z) := by
  intro hx
  obtain ⟨p,hp,rfl⟩ := seen_iff.mp hx
  exact List.find?_eq_none.mp h p hp (by simp)

end Hub

namespace Hub
open Sweep
abbrev Flow := Pair → ℤ

instance (I : RoutingInput) (x y : ℕ) : Decidable (Sweep.adj I x y) :=
  inferInstanceAs (Decidable (BagSplit.arc I x y))

def edges (I : RoutingInput) (A : Zone) : Finset Pair :=
  (A ×ˢ A).filter fun e => Sweep.adj I e.1 e.2
def cut (I : RoutingInput) (A S : Zone) :=
  (edges I A).filter fun e => e.1 ∈ S ∧ e.2 ∉ S
def cap (I : RoutingInput) (A S : Zone) : ℤ := (cut I A S).card
def bit (S : Zone) (x : ℕ) : ℤ := if x ∈ S then 1 else 0
def excess (I : RoutingInput) (A : Zone) (f : Flow) (S : Zone) : ℤ :=
  ∑ e ∈ cut I A S, f e
def quota (d : List ℕ) (S : Zone) := (d.map (bit S)).sum

structure Legal (I : RoutingInput) (A : Zone) (z : ℕ) (d : List ℕ) (f : Flow) : Prop where
  skew : ∀ e, f e.swap = - f e
  unit : ∀ e, f e ≤ 1
  balance : ∀ S : Zone, z ∉ S → excess I A f S = quota d S

def nbr (I : RoutingInput) : Rel := fun x y => decide (Sweep.adj I x y)
def residual (I : RoutingInput) (f : Flow) : Rel :=
  fun x y => decide (Sweep.adj I x y ∧ f (x,y) < 1)
def live (I : RoutingInput) (f : Flow) : Rel :=
  fun x y => decide (Sweep.adj I x y ∧ 0 < f (x,y))

def sign (p : Sweep.Path) (e : Pair) : ℤ :=
  (if e ∈ p.zip p.tail then 1 else 0) - (if e.swap ∈ p.zip p.tail then 1 else 0)

variable {I : RoutingInput} {A S : Zone} {x y z : ℕ} {p : Sweep.Path}
  {f : Flow} {d : List ℕ} {R : Rel} {e : Pair}

theorem Legal.le (h : Legal I A z d f) (hs : z ∉ S) : quota d S ≤ cap I A S := by
  rw [← h.balance S hs]
  exact (Finset.sum_le_sum (s := cut I A S) (fun e _ => h.unit e)).trans (by simp [cap])

theorem Legal.zero (I : RoutingInput) (A : Zone) (z : ℕ) : Legal I A z [] (fun _ => 0) :=
  ⟨by simp,by simp,by simp [excess,quota]⟩

theorem Trail.weaken (ht : Trail A R z p) {R' : Rel}
    (h : ∀ a b, R a b → R' a b) : Trail A R' z p :=
  ⟨ht.1,ht.2.1,ht.2.2.1,fun _ he => h _ _ (ht.2.2.2 _ he)⟩

theorem Trail.rest (ht : Trail A R z (x::y::p)) : Trail A R z (y::p) :=
  ⟨fun a ha => ht.1 a (List.mem_cons_of_mem _ ha), (List.nodup_cons.mp ht.2.1).2,
    by simpa using ht.2.2.1, fun _ he => ht.2.2.2 _ (List.mem_cons_of_mem _ he)⟩

theorem rev_absent (hn : p.Nodup) (he : e ∈ p.zip p.tail) : e.swap ∉ p.zip p.tail := by
  induction p generalizing e with
  | nil => simp at he
  | cons x p ih =>
    cases p with
    | nil => simp at he
    | cons y p =>
      obtain ⟨hx,ht⟩ := List.nodup_cons.mp hn
      intro h
      rcases List.mem_cons.mp he with rfl|h1
      · rcases List.mem_cons.mp h with h|h
        · have he : y = x := congrArg Prod.fst h
          exact hx (by simp [he])
        · exact hx (List.mem_of_mem_tail (List.of_mem_zip h).2)
      · rcases List.mem_cons.mp h with h|h
        · have he : e.2 = x := congrArg Prod.fst h
          exact hx (he ▸ List.mem_of_mem_tail (List.of_mem_zip h1).2)
        · exact ih ht h1 h

theorem sign_step (hn : (x::y::p).Nodup) (e : Pair) :
    sign (x::y::p) e = (if (x,y) = e then 1 else 0) -
      (if (y,x) = e then 1 else 0) + sign (y::p) e := by
  have hx := (List.nodup_cons.mp hn).1
  have h₁ : (x,y) ∉ (y::p).zip p := fun h => hx (List.of_mem_zip h).1
  have h₂ : (y,x) ∉ (y::p).zip p := fun h => hx (List.mem_of_mem_tail (List.of_mem_zip h).2)
  have hswap : e.swap = (x,y) ↔ e = (y,x) := by cases e; simp [and_comm]
  simp only [sign,List.tail_cons,List.zip_cons_cons,List.mem_cons,hswap]
  by_cases he : e = (x,y)
  · subst e
    have hxy : x ≠ y := fun h => hx (by simp [h])
    simp [h₁,h₂,hxy,hxy.symm]
  by_cases he' : e = (y,x)
  · subst e
    have hxy : x ≠ y := fun h => hx (by simp [h])
    simp [h₁,h₂,hxy,hxy.symm]
  simp [he,he',Ne.symm he,Ne.symm he']; rfl

theorem sign_excess (ht : Trail A (nbr I) z p) (hh : p.head? = some x) (S : Zone) :
    excess I A (sign p) S = bit S x - bit S z := by
  induction p generalizing x with
  | nil => simp at hh
  | cons a p ih =>
    simp at hh; subst x
    cases p with
    | nil =>
      have ha : a = z := by simpa using ht.2.2.1
      simp [excess,sign,ha]
    | cons b p =>
      have had : adj I a b := of_decide_eq_true (ht.2.2.2 (a,b) (by simp))
      have ha := ht.1 a (by simp)
      have hb := ht.1 b (by simp)
      have hstep : excess I A (sign (a::b::p)) S =
          (∑ e ∈ cut I A S, (if (a,b) = e then (1:ℤ) else 0)) -
          (∑ e ∈ cut I A S, (if (b,a) = e then (1:ℤ) else 0)) +
          excess I A (sign (b::p)) S := by
        unfold excess
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun e _ => sign_step ht.2.1 e)
      rw [hstep,ih ht.rest (x := b) rfl]
      have hab := had.symm
      rw [Finset.sum_ite_eq,Finset.sum_ite_eq]
      by_cases hx : a ∈ S <;> by_cases hy : b ∈ S <;> simp [cut,edges,ha,hb,had,hab,bit,hx,hy] <;> ring

theorem Legal.push (h : Legal I A z d f) (ht : Trail A (residual I f) z p)
    (hh : p.head? = some x) : Legal I A z (x::d) (fun e => f e + sign p e) := by
  constructor
  · intro e
    rw [h.skew]
    simp only [sign,Prod.swap_swap]
    ring
  · intro e
    have hb := h.unit e
    unfold sign
    by_cases he : e ∈ p.zip p.tail
    · have h' : adj I e.1 e.2 ∧ f (e.1,e.2) < 1 := of_decide_eq_true (ht.2.2.2 _ he)
      simp only [Prod.mk.eta] at h'
      rw [if_pos he,if_neg (rev_absent ht.2.1 he)]
      omega
    · rw [if_neg he]; split <;> omega
  · intro S hs
    have ht' : Trail A (nbr I) z p := ht.weaken fun a b h =>
      decide_eq_true (of_decide_eq_true (show decide (adj I a b ∧ f (a,b) < 1) = true from h)).1
    have hh' := sign_excess ht' hh S
    have he := h.balance S hs
    unfold excess at *
    rw [Finset.sum_add_distrib,hh',he]
    simp [quota,bit,hs,add_comm]

theorem Legal.cut_of_failure (h : Legal I A z d f) (hz : z ∈ A) (hx : x ∈ A)
    (hn : findPath A (residual I f) z x = none) :
    let S := A \ seen (tab A (residual I f) z)
    x ∈ S ∧ z ∉ S ∧ cap I A S = quota d S := by
  let T := seen (tab A (residual I f) z)
  let S := A \ T
  obtain ⟨hz',_,hclosed⟩ := wave_full (residual I f) hz
  have hs : z ∉ S := fun hz => (Finset.mem_sdiff.mp hz).2 hz'
  refine ⟨Finset.mem_sdiff.mpr ⟨hx,find_none hn⟩,hs,?_⟩
  change cap I A S = quota d S
  rw [← h.balance S hs]
  have ht (e : Pair) (he : e ∈ cut I A S) : f e = 1 := by
    obtain ⟨ha,hh,hh'⟩ := Finset.mem_filter.mp he
    obtain ⟨ha,had⟩ := Finset.mem_filter.mp ha
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp ha
    have ht : e.2 ∈ T := by by_contra hn; exact hh' (Finset.mem_sdiff.mpr ⟨hy,hn⟩)
    refine le_antisymm (h.unit e) (le_of_not_gt fun hlt => ?_)
    exact (Finset.mem_sdiff.mp hh).2 (hclosed _ hx _ ht (decide_eq_true ⟨had,hlt⟩))
  unfold excess
  rw [Finset.sum_congr rfl ht]
  simp [cap]

end Hub

namespace Hub
open Sweep
variable {I : RoutingInput} {A S : Zone} {x y z : ℕ} {p : Sweep.Path}
  {f : Flow} {d : List ℕ} {R : Rel} {e : Pair}

theorem Legal.pop (h : Legal I A z (x::d) f) (ht : Trail A (live I f) z p)
    (hh : p.head? = some x) : Legal I A z d (fun e => f e - sign p e) ∧
      (∀ e, f e - sign p e ≠ 0 → f e ≠ 0 ∧ e ∉ pathEdges p) := by
  have hs (e : Pair) (he : e ∈ p.zip p.tail) : f e = sign p e := by
    have hb : adj I e.1 e.2 ∧ 0 < f (e.1,e.2) := of_decide_eq_true (ht.2.2.2 _ he)
    have hu := h.unit e
    simp only [Prod.mk.eta] at hb
    unfold sign; rw [if_pos he, if_neg (rev_absent ht.2.1 he)]
    omega
  have ht' (e : Pair) (he : e ∈ pathEdges p) : f e - sign p e = 0 := by
    rcases he with he|he
    · exact sub_eq_zero.mpr (hs e he)
    · have := hs e.swap he
      rw [h.skew] at this
      simp only [sign,Prod.swap_swap] at *
      omega
  have hnone (e : Pair) (he : e ∉ pathEdges p) : sign p e = 0 := by
    unfold sign
    rw [if_neg (fun h => he (.inl h)),if_neg (fun h => he (.inr h)),sub_self]
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro e
    rw [h.skew]
    simp only [sign,Prod.swap_swap]
    ring
  · intro e
    by_cases he : e ∈ pathEdges p
    · rw [ht' _ he]; decide
    · rw [hnone _ he, sub_zero]; exact h.unit e
  · intro S hs
    have ht'' : Trail A (nbr I) z p := ht.weaken fun a b h =>
      decide_eq_true (of_decide_eq_true (show decide (adj I a b ∧ 0 < f (a,b)) = true from h)).1
    have hh' := sign_excess ht'' hh S
    have he := h.balance S hs
    unfold excess at *
    rw [Finset.sum_sub_distrib,hh',he]
    simp [quota,bit,hs]
  · intro e he
    have hn := mt (ht' e) he
    exact ⟨by simpa [hnone e hn] using he,hn⟩

lemma take_arm (h : Legal I A z (x::d) f) (hx : x ∈ A) (hz : z ∈ A) :
    ∃ p, findPath A (live I f) z x = some p := by
  cases hf : findPath A (live I f) z x with
  | some p => exact ⟨p,rfl⟩
  | none =>
    let T := seen (tab A (live I f) z)
    let B := A \ T
    have hm : x ∈ B := Finset.mem_sdiff.mpr ⟨hx,find_none hf⟩
    obtain ⟨hzt,_,hstable⟩ := wave_full (live I f) hz
    have he := h.balance B (fun h => (Finset.mem_sdiff.mp h).2 hzt)
    have hn : excess I A f B ≤ 0 := by
      unfold excess
      apply Finset.sum_nonpos
      intro e he
      obtain ⟨ha,hh,hh'⟩ := Finset.mem_filter.mp he
      obtain ⟨ha,had⟩ := Finset.mem_filter.mp ha
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp ha
      have ht : e.2 ∈ T := by by_contra hn; exact hh' (Finset.mem_sdiff.mpr ⟨hy,hn⟩)
      exact le_of_not_gt fun hp => (Finset.mem_sdiff.mp hh).2
        (hstable _ hx _ ht (decide_eq_true ⟨had,hp⟩))
    have hq : 0 ≤ quota d B := by
      apply List.sum_nonneg
      intro v hv
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hv
      unfold bit; split <;> simp
    have he' : quota (x::d) B = 1 + quota d B := by simp [quota,bit,hm]
    omega

lemma trail_up (ht : Trail A R z p) (hs : Stable A R S) (hz : z ∈ S) :
    Inside S p := by
  induction p with
  | nil => simp [Inside]
  | cons x p ih =>
    cases p with
    | nil =>
      have h : x = z := by simpa using ht.2.2.1
      simp [Inside,h,hz]
    | cons y p =>
      have hi := ih ht.rest
      intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · exact hs v (ht.1 _ (by simp)) y (hi y (by simp)) (ht.2.2.2 (v,y) (by simp))
      · exact hi v hv

instance (e : Pair) (p : Sweep.Path) : Decidable (e ∈ pathEdges p) :=
  inferInstanceAs (Decidable (e ∈ p.zip p.tail ∨ e.swap ∈ p.zip p.tail))

def splice (I : RoutingInput) (p q : Sweep.Path) : Rel :=
  fun a b => decide (adj I a b ∧ ((a,b) ∈ pathEdges p ∨ (a,b) ∈ pathEdges q))

lemma splice_ok {q : Sweep.Path} {g : Flow} (_hz : z ∈ A) (hp : Trail A (live I f) z p)
    (hq : Trail A (live I g) z q) (hpx : p.head? = some x) (hqy : q.head? = some y)
    (hd : ∃ d ∈ I.demands, x = d.1.val ∧ y = d.2.val) :
    ∃ w, findPath A (splice I p q) y x = some w ∧ RoutesDemand I w ∧ Inside A w ∧
      ∀ e ∈ pathEdges w, e ∈ pathEdges p ∨ e ∈ pathEdges q := by
  let R := splice I p q
  let T := seen (tab A R y)
  have hy := hq.1 y (List.mem_of_mem_head? hqy)
  obtain ⟨hyt,_,hstable⟩ := wave_full R hy
  have hzt : z ∈ T := by
    by_contra hn
    have hr : ∃ x ∈ q, x ∈ T := ⟨y,List.mem_of_mem_head? hqy,hyt⟩
    suffices Inside T q from hn (this z (List.mem_of_mem_getLast? hq.2.2.1))
    have he : ∀ a b, (a,b) ∈ q.zip q.tail → R b a = true := by
      intro a b h
      have hh : adj I a b ∧ 0 < g (a,b) := of_decide_eq_true (hq.2.2.2 (a,b) h)
      exact decide_eq_true (show adj I b a ∧ ((b,a) ∈ pathEdges p ∨ (b,a) ∈ pathEdges q) from ⟨hh.1.symm,Or.inr (Or.inr h)⟩)
    have h' : q.head? = some y := hqy
    clear hr hqy
    suffices ∀ (l : Sweep.Path) (v : ℕ), l.head? = some v → v ∈ T → Inside A l →
        (∀ a b, (a,b) ∈ l.zip l.tail → R b a = true) → Inside T l from
      this q _ h' hyt hq.1 he
    intro l
    induction l with
    | nil => simp [Inside]
    | cons a l ih =>
      intro v hv h ht he u hu
      have ha : a ∈ T := by
        have ha' : a = v := by simpa using hv
        exact ha'.symm ▸ h
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ha
      cases l with
      | nil => simp at hu
      | cons b l =>
        have hb := hstable b (ht _ (by simp)) a ha (he a b (by simp))
        exact ih b rfl hb (fun _ hm => ht _ (List.mem_cons_of_mem _ hm))
          (fun a b h => he a b (List.mem_cons_of_mem _ h)) u hu
  have ht : Trail A R z p := by
    refine ⟨hp.1,hp.2.1,hp.2.2.1,?_⟩
    rintro ⟨a,b⟩ h
    have hh : adj I a b ∧ 0 < f (a,b) := of_decide_eq_true (hp.2.2.2 (a,b) h)
    exact decide_eq_true (show adj I a b ∧ ((a,b) ∈ pathEdges p ∨ (a,b) ∈ pathEdges q) from ⟨hh.1,Or.inl (Or.inl h)⟩)
  have hx := trail_up ht hstable hzt x (List.mem_of_mem_head? hpx)
  cases h : findPath A (splice I p q) y x with
  | none => exact (find_none h hx).elim
  | some w =>
    obtain ⟨hw,hh⟩ := find_sound hy h
    have he (e : Pair) (hm : e ∈ w.zip w.tail) :
        adj I e.1 e.2 ∧ (e ∈ pathEdges p ∨ e ∈ pathEdges q) := of_decide_eq_true (hw.2.2.2 _ hm)
    obtain ⟨d,hd,rfl,rfl⟩ := hd
    refine ⟨w,rfl,⟨hw.2.1,fun a b h => (he (a,b) h).1,d,hd,hh,hw.2.2.1⟩,hw.1,?_⟩
    intro e hm
    rcases hm with h|h
    · exact (he _ h).2
    · exact (he _ h).2.imp (fun h => h.symm) (fun h => h.symm)

abbrev Pairs := List Pair

def ends (ds : Pairs) := ds.flatMap fun e => [e.1,e.2]

def Allowed (I : RoutingInput) (A : Zone) (e : Pair) :=
  e.1 ∈ A ∧ e.2 ∈ A ∧ ∃ d ∈ I.demands, e.1 = d.1.val ∧ e.2 = d.2.val

def extract (I : RoutingInput) (A : Zone) (z : ℕ) : Pairs → Flow → Pack
  | [], _ => []
  | (x,y)::ds, f =>
    let p := (findPath A (live I f) z x).getD []
    let g := fun e => f e - sign p e
    let q := (findPath A (live I g) z y).getD []
    let v := (findPath A (splice I p q) y x).getD []
    v :: extract I A z ds (fun e => g e - sign q e)

lemma live_used (h : Legal I A z d f) (ht : Trail A (live I f) z p)
    (he : e ∈ pathEdges p) : f e ≠ 0 := by
  have aux (a : Pair) (ha : a ∈ p.zip p.tail) : 0 < f a :=
    (of_decide_eq_true (show decide (adj I a.1 a.2 ∧ 0 < f a) = true from ht.2.2.2 _ ha)).2
  rcases he with he|he
  · exact ne_of_gt (aux _ he)
  · have := aux _ he
    rw [h.skew] at this
    omega

lemma extract_ok {ds : Pairs} (hz : z ∈ A) (h : Legal I A z (ends ds) f)
    (hd : ∀ e ∈ ds, Allowed I A e) :
    let ps := extract I A z ds f
    Sol I A ps ∧ ps.length = ds.length ∧ ∀ p ∈ ps, ∀ e ∈ pathEdges p, f e ≠ 0 := by
  induction ds generalizing f with
  | nil => simp [extract,Sol,Feasible]
  | cons a ds ih =>
    obtain ⟨x,y⟩ := a
    obtain ⟨hx,hy,hd'⟩ := hd (x,y) (by simp)
    change Legal I A z (x::y::ends ds) f at h
    obtain ⟨p,hp⟩ := take_arm h hx hz
    obtain ⟨hpt,hpx⟩ := find_sound hz hp
    let g := fun e => f e - sign p e
    obtain ⟨hg,hg'⟩ := h.pop hpt hpx
    obtain ⟨q,hq⟩ := take_arm hg hy hz
    obtain ⟨hqt,hqy⟩ := find_sound hz hq
    obtain ⟨hu,hu'⟩ := hg.pop hqt hqy
    obtain ⟨v,hv,hvr,hvi,hve⟩ := splice_ok hz hpt hqt hpx hqy hd'
    obtain ⟨hs,hl,hh⟩ := ih hu (fun e he => hd e (by simp [he]))
    let ps := extract I A z ds (fun e => g e - sign q e)
    simp only [extract,hp,hq,hv,Option.getD_some]
    change Sol I A (v::ps) ∧ (v::ps).length = _ ∧ ∀ w ∈ v::ps, ∀ e ∈ pathEdges w, f e ≠ 0
    have hs' : Sol I A [v] := by
      simp [Sol,Feasible,hvr,hvi]
    refine ⟨hs'.plus hs ?_,congrArg Nat.succ hl,?_⟩
    · intro v' hv' w hw
      obtain rfl := List.mem_singleton.mp hv'
      apply Set.disjoint_left.mpr
      intro e hev hew
      obtain ⟨hne,hnq⟩ := hu' e (hh w hw e hew)
      exact (hve _ hev).elim (hg' _ hne).2 hnq
    · intro w hw e he
      rcases List.mem_cons.mp hw with rfl|hw
      · exact (hve _ he).elim (fun h' => live_used h hpt h')
          (fun h' => (hg' _ (live_used hg hqt h')).1)
      · exact (hg' _ (hu' e (hh w hw e he)).1).1

def tryOne (I : RoutingInput) (A : Zone) (z : ℕ) (f : Flow) (x : ℕ) : Option Flow :=
  (findPath A (residual I f) z x).map fun p e => f e + sign p e
def tryPair (I : RoutingInput) (A : Zone) (z : ℕ) (f : Flow) (a : Pair) : Option Flow :=
  (tryOne I A z f a.1).bind fun g => tryOne I A z g a.2

def options (I : RoutingInput) (A : Zone) : Pairs :=
  (I.demands.map fun d => (d.1.val,d.2.val)).filter fun e => decide (e.1 ∈ A ∧ e.2 ∈ A)
lemma allowed_iff {a : Pair} : a ∈ options I A ↔ Allowed I A a := by
  cases a
  simp only [options,Allowed,List.mem_filter,List.mem_map,Prod.mk.injEq,decide_eq_true_eq]
  grind

lemma one_ok (hz : z ∈ A) (h : Legal I A z d f) {g : Flow} (hg : tryOne I A z f x = some g) :
    Legal I A z (x::d) g := by
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp hg
  obtain ⟨hp,hh⟩ := find_sound hz hp
  exact h.push hp hh

def nonreach (I : RoutingInput) (A : Zone) (z : ℕ) (f : Flow) :=
  A \ seen (tab A (residual I f) z)

lemma tight_zone (h : Legal I A z d f) (hz : z ∈ A) :
    let T := nonreach I A z f
    T ⊆ A ∧ z ∉ T ∧ cap I A T = quota d T := by
  let T := nonreach I A z f
  have hn : z ∉ T := fun h => (Finset.mem_sdiff.mp h).2 (wave_full (residual I f) hz).1
  refine ⟨Finset.sdiff_subset,hn,?_⟩
  by_cases hh : T.Nonempty
  · obtain ⟨x,hx⟩ := hh
    obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
    have hnone : findPath A (residual I f) z x = none := by
      cases he : findPath A (residual I f) z x with
      | none => rfl
      | some p =>
        have hh := List.find?_some he
        exact (hn (seen_iff.mpr ⟨p,List.mem_of_find?_eq_some he,
          of_decide_eq_true hh⟩)).elim
    exact (h.cut_of_failure hz hx hnone).2.2
  · change cap I A T = quota d T
    rw [Finset.not_nonempty_iff_eq_empty.mp hh]
    have hh : bit ∅ = (fun _ => 0) := by funext; simp [bit]
    simp [cap,cut,quota,hh]

lemma tight_sub (h : Legal I A z d f) (hz : z ∈ A) (hs : S ⊆ A)
    (hzs : z ∉ S) (he : cap I A S = quota d S) : S ⊆ nonreach I A z f := by
  intro x hx
  refine Finset.mem_sdiff.mpr ⟨hs hx,?_⟩
  intro hm
  obtain ⟨p,hp,rfl⟩ := seen_iff.mp hm
  have ht := (wave_valid (residual I f) hz A.card p hp).1
  have hq := (h.push ht (trail_start ht)).le hzs
  have he' : quota (start p::d) S = 1 + quota d S := by simp [quota,bit,hx]
  omega

structure Full (I : RoutingInput) (A : Zone) (z : ℕ) (ds : Pairs) (f : Flow) : Prop where
  allowed : ∀ e ∈ ds, Allowed I A e
  legal : Legal I A z (ends ds) f
  stop : ∀ e ∈ options I A, tryPair I A z f e = none

def saturate (I : RoutingInput) (A : Zone) (z : ℕ) : ℕ → Pairs → Flow → (Pairs × Flow)
  | 0, ds, f => (ds,f)
  | t+1, ds, f =>
    match (options I A).find? (fun a => (tryPair I A z f a).isSome) with
    | none => (ds,f)
    | some a => saturate I A z t (a::ds) ((tryPair I A z f a).getD f)

lemma quota_swap (d : List ℕ) (x y : ℕ) (S : Zone) :
    quota (x::y::d) S = quota (y::x::d) S := by simp [quota,add_left_comm]

lemma pair_ok {ds : Pairs} (h : Legal I A z (ends ds) f) (hz : z ∈ A) {a : Pair} {g : Flow}
    (he : tryPair I A z f a = some g) : Legal I A z (ends (a::ds)) g := by
  obtain ⟨u,hu,hg⟩ := Option.bind_eq_some_iff.mp he
  have h' := one_ok hz (one_ok hz h hu) hg
  exact ⟨h'.skew,h'.unit,fun S hs => (h'.balance S hs).trans (quota_swap _ _ _ _)⟩

lemma sol_bound (hs : Sol I A ps) : ps.length ≤ (edges I A).card := by
  apply hit_bound hs.1
  intro p hp
  obtain ⟨_,had,d,hd,hx,hy⟩ := hs.1.1 p hp
  match p with
  | [] => simp at hx
  | [x] =>
    simp at hx hy
    exact (I.distinctTerminals d hd (Fin.ext (hx.symm.trans hy))).elim
  | a::b::l =>
    have h := hs.2 _ hp
    exact ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h _ (by simp),h _ (by simp)⟩,
      had _ _ (by simp)⟩,Or.inl (by simp)⟩

lemma saturate_ok (hz : z ∈ A) {ds : Pairs} (n : ℕ)
    (hd : ∀ e ∈ ds, Allowed I A e) (h : Legal I A z (ends ds) f)
    (hn : (edges I A).card < ds.length + n) :
    let ans := saturate I A z n ds f
    Full I A z ans.1 ans.2 := by
  induction n generalizing ds f with
  | zero =>
    obtain ⟨hs,hl,_⟩ := extract_ok hz h hd
    have := sol_bound hs
    omega
  | succ n ih =>
    rw [saturate]
    cases he : (options I A).find? (fun a => (tryPair I A z f a).isSome) with
    | none =>
      refine ⟨hd,h,fun e hm => ?_⟩
      have := List.find?_eq_none.mp he e hm
      simpa using this
    | some a =>
      have hh := List.find?_some he
      obtain ⟨g,hg⟩ := Option.isSome_iff_exists.mp hh
      simp only [hg,Option.getD_some]
      apply ih _ (pair_ok h hz hg)
      · simp; omega
      · intro e hm
        rcases List.mem_cons.mp hm with rfl|hm
        · exact allowed_iff.mp (List.mem_of_find?_eq_some he)
        · exact hd _ hm

lemma Full.blocked {ds : Pairs} (h : Full I A z ds f) (hz : z ∈ A)
    {a : Pair} (ha : Allowed I A a) (hx : a.1 ∉ nonreach I A z f)
    (hy : a.2 ∉ nonreach I A z f) :
    ∃ g, tryOne I A z f a.1 = some g ∧
      a.1 ∈ nonreach I A z g ∧ a.2 ∈ nonreach I A z g ∧
      cap I A (nonreach I A z g) = quota (ends ds) (nonreach I A z g) + 1 := by
  have he := h.stop a (allowed_iff.mpr ha)
  unfold tryPair at he
  cases h₁ : tryOne I A z f a.1 with
  | none =>
    have hn : findPath A (residual I f) z a.1 = none := by simpa [tryOne] using h₁
    exact (hx (Finset.mem_sdiff.mpr ⟨ha.1,find_none hn⟩)).elim
  | some g =>
    rw [h₁,Option.bind_some] at he
    have hn : findPath A (residual I g) z a.2 = none := by simpa [tryOne] using he
    have hg := one_ok hz h.legal h₁
    let B := nonreach I A z g
    have h₂ : a.2 ∈ B := Finset.mem_sdiff.mpr ⟨ha.2.1, find_none hn⟩
    obtain ⟨hB,hzB,hc⟩ := tight_zone hg hz
    have heq : cap I A B = bit B a.1 + quota (ends ds) B := hc
    have h₃ : a.1 ∈ B := by
      by_contra h₄
      have hh : cap I A B = quota (ends ds) B := by simpa [bit,h₄] using heq
      exact hy (tight_sub h.legal hz hB hzB hh h₂)
    exact ⟨g,rfl,h₃,h₂,by change cap I A B = quota (ends ds) B + 1; simpa [bit,h₃,add_comm] using heq⟩

variable {T U V : Zone} {a : Pair}

lemma quota_mod (d : List ℕ) (U V : Zone) :
    quota d (U ∪ V) + quota d (U ∩ V) = quota d U + quota d V := by
  induction d with
  | nil => simp [quota]
  | cons x d ih =>
    simp only [quota,List.map_cons,List.sum_cons] at *
    by_cases hx : x ∈ U <;> by_cases hy : x ∈ V <;> simp [bit,hx,hy] at * <;> omega

lemma quota_mono (d : List ℕ) (h : U ⊆ V) : quota d U ≤ quota d V := by
  induction d with
  | nil => simp [quota]
  | cons x d ih =>
    simp only [quota,List.map_cons,List.sum_cons] at *
    apply add_le_add _ ih
    unfold bit
    split_ifs <;> first | omega | grind

lemma quota_size (d : List ℕ) (U : Zone) : 0 ≤ quota d U ∧ quota d U ≤ d.length := by
  induction d with
  | nil => simp [quota]
  | cons x d ih =>
    simp only [quota,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at *
    unfold bit at *; split <;> omega

lemma cap_submod (I : RoutingInput) (A U V : Zone) :
    cap I A (U ∪ V) + cap I A (U ∩ V) ≤ cap I A U + cap I A V := by
  have h1 : cut I A (U ∪ V) ∪ cut I A (U ∩ V) ⊆ cut I A U ∪ cut I A V := by
    intro e
    simp only [cut,Finset.mem_union,Finset.mem_filter,Finset.mem_inter]
    tauto
  have h2 : cut I A (U ∪ V) ∩ cut I A (U ∩ V) ⊆ cut I A U ∩ cut I A V := by
    intro e
    simp only [cut,Finset.mem_union,Finset.mem_filter,Finset.mem_inter]
    tauto
  have h := Nat.add_le_add (Finset.card_le_card h1) (Finset.card_le_card h2)
  rw [Finset.card_union_add_card_inter,Finset.card_union_add_card_inter] at h
  unfold cap
  exact_mod_cast h

def deposit (I : RoutingInput) (A T U : Zone) := (cut I A T).filter fun e => e.2 ∈ U
def credit (I : RoutingInput) (A T : Zone) (d : List ℕ) (U : Zone) : ℤ :=
  2 * quota d U + (deposit I A T U).card - cap I A U

def Both (p : Sweep.Path) (a : Pair) := p.head? = some a.1 ∧ p.getLast? = some a.2

lemma inside_pair {p : Sweep.Path} (hp : Trail A (nbr I) y p) (hh : p.head? = some x)
    (hb : Allowed I A (x,y)) : RoutesDemand I p := by
  obtain ⟨v,hv,hx,hy⟩ := hb.2.2
  exact ⟨hp.2.1,fun a b h => show adj I a b from of_decide_eq_true (hp.2.2.2 (a,b) h),v,hv,
    hh.trans (congrArg some hx),hp.2.2.1.trans (congrArg some hy)⟩

lemma exit_edge {q : Sweep.Path} (hq : RoutesDemand I q) (hi : Inside (A \ U) q)
    (hV : V ⊆ S \ U) (hn : ∃ x ∈ q, x ∈ V) (hout : ¬ Inside V q)
    (hclosed : ∀ x ∈ V, ∀ y ∈ S \ U, adj I x y → y ∈ V) :
    ∃ e ∈ cut I A S, e.1 ∈ V := by
  obtain ⟨x,hx,y,hy,hx',hy',had,_⟩ := link hq _ hn hout
  obtain ⟨hA,_⟩ := Finset.mem_sdiff.mp (hi x hx)
  obtain ⟨hB,hu⟩ := Finset.mem_sdiff.mp (hi y hy)
  exact ⟨(x,y),Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hA,hB⟩,had⟩,
    (Finset.mem_sdiff.mp (hV hx')).1,fun h => hy' (hclosed x hx' y (Finset.mem_sdiff.mpr ⟨h,hu⟩) had)⟩,hx'⟩

lemma two_exits {q : Sweep.Path} (hq : RoutesDemand I q) (hi : Inside (A \ U) q)
    (hb : Both q a) (hx : a.1 ∈ S \ U) (hy : a.2 ∈ S \ U)
    (hf : findPath (S \ U) (nbr I) a.2 a.1 = none) :
    ∃ e ∈ cut I A S, ∃ v ∈ cut I A S, e.1 ∉ U ∧ v.1 ∉ U ∧ e ≠ v := by
  let B := S \ U
  let W := seen (tab B (nbr I) a.2)
  obtain ⟨h₁,h₂,h₃⟩ := wave_full (nbr I) hy
  have h₄ : a.1 ∉ W := find_none hf
  have hmx := List.mem_of_mem_head? hb.1
  have hmy := List.mem_of_mem_getLast? hb.2
  obtain ⟨e,he,hwe⟩ := exit_edge hq hi h₂ ⟨a.2,hmy,h₁⟩
    (fun h => h₄ (h _ hmx)) (fun x hx y hy h => h₃ y hy x hx (decide_eq_true h.symm))
  have hs : B \ W ⊆ S \ U := Finset.sdiff_subset
  obtain ⟨v,hv,hwv⟩ := exit_edge hq hi hs ⟨a.1,hmx,Finset.mem_sdiff.mpr ⟨hx,h₄⟩⟩
    (fun h => (Finset.mem_sdiff.mp (h _ hmy)).2 h₁) (by
      intro x hx y hy he
      exact Finset.mem_sdiff.mpr ⟨hy,fun h => (Finset.mem_sdiff.mp hx).2
        (h₃ x (Finset.mem_sdiff.mp hx).1 y h (decide_eq_true he))⟩)
  exact ⟨e,he,v,hv,(Finset.mem_sdiff.mp (h₂ hwe)).2,(Finset.mem_sdiff.mp (hs hwv)).2,
    fun h => (Finset.mem_sdiff.mp hwv).2 (h ▸ hwe)⟩

lemma credit_step (h : Legal I A z d f) (hz : z ∈ A) (hU : U ⊆ A) (hzU : z ∉ U)
    (hT : nonreach I A z f ⊆ U) (_hS : S ⊆ A) (_hzS : z ∉ S)
    (hc : cap I A S = quota d S + 1) (l : ℕ)
    (he : l = 0 → ∃ e ∈ cut I A S, ∃ v ∈ cut I A S, e.1 ∉ U ∧ v.1 ∉ U ∧ e ≠ v) :
    credit I A (nonreach I A z f) d U ≤
      credit I A (nonreach I A z f) d (U ∪ S) + l := by
  let T := nonreach I A z f
  have hq := quota_mod d U S
  have hm := quota_mono d (show U ⊆ U ∪ S from Finset.subset_union_left)
  have hcap := cap_submod I A U S
  have hinter := h.le (S := U ∩ S) (fun hx => hzU (Finset.mem_inter.mp hx).1)
  have hsub : deposit I A T U ⊆ deposit I A T (U ∪ S) := by
    intro e he
    obtain ⟨he,hy⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨he,Finset.mem_union_left _ hy⟩
  have hle := Finset.card_le_card hsub
  change 2 * quota d U + (deposit I A T U).card - cap I A U ≤
    2 * quota d (U ∪ S) + (deposit I A T (U ∪ S)).card - cap I A (U ∪ S) + l
  by_contra bad
  have htight : cap I A (U ∩ S) = quota d (U ∩ S) := by omega
  have hts : U ∩ S ⊆ T := tight_sub h hz (Finset.inter_subset_left.trans hU)
    (fun hx => hzU (Finset.mem_inter.mp hx).1) htight
  have hEq := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hcross : cut I A (U ∩ S) ⊆ cut I A S := by
    intro w hw
    obtain ⟨hw,hx,hy⟩ := Finset.mem_filter.mp hw
    refine Finset.mem_filter.mpr ⟨hw,(Finset.mem_inter.mp hx).2,?_⟩
    intro hyS
    have hny : w.2 ∉ U := fun h => hy (Finset.mem_inter.mpr ⟨h,hyS⟩)
    have htw : w ∈ cut I A T := Finset.mem_filter.mpr ⟨hw,hts hx,fun h => hny (hT h)⟩
    have hp : w ∈ deposit I A T (U ∪ S) := Finset.mem_filter.mpr ⟨htw,Finset.mem_union_right _ hyS⟩
    rw [← hEq] at hp
    exact hny (Finset.mem_filter.mp hp).2
  obtain ⟨e,he,v,hv,hx,hy,hne⟩ := he (by omega)
  have hh : insert e (insert v (cut I A (U ∩ S))) ⊆ cut I A S :=
    Finset.insert_subset he (Finset.insert_subset hv hcross)
  have h₁ : v ∉ cut I A (U ∩ S) := fun h => hy (Finset.mem_inter.mp (Finset.mem_filter.mp h).2.1).1
  have h₂ : e ∉ insert v (cut I A (U ∩ S)) := fun h =>
    (Finset.mem_insert.mp h).elim hne (fun h => hx (Finset.mem_inter.mp (Finset.mem_filter.mp h).2.1).1)
  have hh' := Finset.card_le_card hh
  rw [Finset.card_insert_of_notMem h₂, Finset.card_insert_of_notMem h₁] at hh'
  unfold cap at *
  omega

def freePath (I : RoutingInput) (A : Zone) (a : Pair) :=
  findPath A (nbr I) a.2 a.1

def connectedPair (I : RoutingInput) (A : Zone) : Option Pair :=
  (options I A).find? fun a => (freePath I A a).isSome

def piece (I : RoutingInput) (A : Zone) (z : ℕ) (f : Flow) (a : Pair) :=
  nonreach I A z ((tryOne I A z f a.1).getD f)

def peel (I : RoutingInput) (A : Zone) (z : ℕ) (f : Flow) : ℕ → Zone → Zone × Pack
  | 0, U => (U,[])
  | n+1, U =>
    match connectedPair I (A \ U) with
    | none => (U,[])
    | some a =>
      let B := piece I A z f a
      let tail := peel I A z f n (U ∪ B)
      (tail.1,(freePath I (B \ U) a).toList ++ tail.2)

lemma free_sound (ha : Allowed I A a) {p : Sweep.Path} (he : freePath I A a = some p) :
    RoutesDemand I p ∧ Inside A p ∧ Both p a := by
  obtain ⟨ht,hh⟩ := find_sound ha.2.1 he
  exact ⟨inside_pair ht hh ha,ht.1,hh,ht.2.2.1⟩

lemma no_free (hn : connectedPair I A = none) :
    ∀ p, RoutesDemand I p → ¬ Inside A p := by
  intro p hp hi
  obtain ⟨hnd,he,d,hd,hx,hy⟩ := hp
  have h₁ := hi _ (List.mem_of_mem_head? hx)
  have h₂ := hi _ (List.mem_of_mem_getLast? hy)
  have ht : Trail A (nbr I) d.2.val p := by
    refine ⟨hi,hnd,hy,?_⟩
    rintro ⟨x,y⟩ hh
    exact decide_eq_true (show adj I x y from he x y hh)
  let a : Pair := (d.1.val,d.2.val)
  have ha : Allowed I A a := ⟨h₁,h₂,d,hd,rfl,rfl⟩
  have hw := List.find?_eq_none.mp hn a (allowed_iff.mpr ha)
  have hf : findPath A (nbr I) d.2.val d.1.val = none := by
    simpa [freePath,a] using hw
  obtain ⟨hz,_,hc⟩ := wave_full (nbr I) h₂
  exact find_none hf (trail_up ht hc hz _ (List.mem_of_mem_head? hx))

lemma peel_ok {ds : Pairs} (h : Full I A z ds f) (hz : z ∈ A) (n : ℕ)
    (hT : nonreach I A z f ⊆ U) (hu : U ⊆ A) (hzu : z ∉ U)
    (hn : (A \ U).card < n) :
    let ans := peel I A z f n U
    Sol I (A \ U) ans.2 ∧ ans.1 ⊆ A ∧ z ∉ ans.1 ∧
      (∀ p, RoutesDemand I p → ¬ Inside (A \ ans.1) p) ∧
      credit I A (nonreach I A z f) (ends ds) U ≤
        credit I A (nonreach I A z f) (ends ds) ans.1 + ans.2.length := by
  induction n generalizing U with
  | zero => omega
  | succ n ih =>
    rw [peel]
    cases he : connectedPair I (A \ U) with
    | none => exact ⟨Sol.empty _ _,hu,hzu,no_free he,by simp⟩
    | some a =>
      have ha := allowed_iff.mp (List.mem_of_find?_eq_some he)
      have hh := List.find?_some he
      obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp hh
      obtain ⟨hr,hi,hb⟩ := free_sound ha hq
      obtain ⟨h₁,hx⟩ := Finset.mem_sdiff.mp ha.1
      obtain ⟨h₂,hy⟩ := Finset.mem_sdiff.mp ha.2.1
      obtain ⟨g,hg,hxa,hya,hc⟩ := h.blocked hz (a := a) ⟨h₁,h₂,ha.2.2⟩
        (fun h => hx (hT h)) (fun h => hy (hT h))
      let B := nonreach I A z g
      have hB : piece I A z f a = B := by simp [piece,hg,B]
      have hs : B ⊆ A := Finset.sdiff_subset
      have hzb : z ∉ B := fun h => (Finset.mem_sdiff.mp h).2 (wave_full (residual I g) hz).1
      have hX : a.1 ∈ B \ U := Finset.mem_sdiff.mpr ⟨hxa,hx⟩
      have hY : a.2 ∈ B \ U := Finset.mem_sdiff.mpr ⟨hya,hy⟩
      have hc' : (A \ (U ∪ B)) ⊂ (A \ U) := by
        refine ⟨fun x hx => ?_,fun h => ?_⟩
        · simpa using (show x ∈ A ∧ x ∉ U from by simp at hx; tauto)
        · exact (Finset.mem_sdiff.mp (h ha.1)).2 (Finset.mem_union_right _ hxa)
      obtain ⟨ht,htA,htz,htn,htb⟩ := ih (U := U ∪ B) (hT.trans Finset.subset_union_left)
        (Finset.union_subset hu hs) (by simp [hzu,hzb]) (by have := Finset.card_lt_card hc'; omega)
      let ps := (freePath I (B \ U) a).toList
      have hw : Sol I (B \ U) ps := by
        unfold ps
        cases hw : freePath I (B \ U) a with
        | none => exact Sol.empty _ _
        | some w =>
          obtain ⟨hr,hi,_⟩ := free_sound (a := a) ⟨hX,hY,ha.2.2⟩ hw
          simp [Sol,Feasible,hr,hi]
      have hc₂ := credit_step h.legal hz hu hzu hT hs hzb hc ps.length (by
        intro hn'
        have hf : freePath I (B \ U) a = none := by
          unfold ps at hn'
          cases h : freePath I (B \ U) a <;> simp_all only [Option.toList_some,List.length_singleton,
            Nat.one_ne_zero]
        exact two_exits hr hi hb hX hY hf)
      simp only [hB]
      refine ⟨?_,htA,htz,htn,?_⟩
      · have heq : (A \ (U ∪ B)) = ((A \ U) \ (B \ U)) := by ext; simp; tauto
        rw [heq] at ht
        exact hw.combine ht (fun x hx => Finset.mem_sdiff.mpr
          ⟨hs (Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hx).2⟩)
      · simp only [List.length_append,Nat.cast_add]
        unfold ps at hc₂
        omega

def maximal (I : RoutingInput) (A : Zone) (z : ℕ) :=
  saturate I A z ((edges I A).card + 1) [] (fun _ => 0)

def pieces (I : RoutingInput) (A : Zone) (z : ℕ) :=
  let f := (maximal I A z).2
  peel I A z f (A.card + 1) (nonreach I A z f)

def output (I : RoutingInput) (A : Zone) (z : ℕ) :=
  let m := maximal I A z
  better (extract I A z m.1 m.2) (pieces I A z).2

theorem ends_length (ds : Pairs) : (ends ds).length = 2 * ds.length := by
  induction ds with
  | nil => rfl
  | cons a ds ih =>
    change (a.1::a.2::ends ds).length = _
    simp [ih, Nat.mul_add]

theorem bound (I : RoutingInput) (hz : z ∈ A) :
    let P := pieces I A z
    let F := output I A z
    Sol I A F ∧ z ∉ P.1 ∧ (∀ p, RoutesDemand I p → ¬ Inside (A \ P.1) p) ∧
      (cut I A P.1).card ≤ 7 * F.length := by
  let m := maximal I A z
  let T := nonreach I A z m.2
  let P := pieces I A z
  let E := extract I A z m.1 m.2
  have hm : Full I A z m.1 m.2 := saturate_ok hz _ (by simp) (Legal.zero I A z) (by simp)
  obtain ⟨hs,hl,_⟩ := extract_ok hz hm.legal hm.allowed
  obtain ⟨ht,hzt,hc⟩ := tight_zone hm.legal hz
  obtain ⟨hp,_,hz',hn,hb⟩ := peel_ok hm hz (A.card+1) (Finset.Subset.refl _) ht hzt
    (Nat.lt_succ_of_le (Finset.card_le_card Finset.sdiff_subset))
  refine ⟨?_,hz',hn,?_⟩
  · change Sol I A (better E P.2)
    unfold better; split
    · exact hp.sub Finset.sdiff_subset
    · exact hs
  · change credit I A T (ends m.1) T ≤ credit I A T (ends m.1) P.1 + P.2.length at hb
    have hq := quota_size (ends m.1) P.1
    have he := quota_size (ends m.1) T
    have hd : (deposit I A T P.1).card ≤ (cut I A T).card := Finset.card_le_card (Finset.filter_subset _ _)
    have ht1 : m.1.length ≤ (output I A z).length := hl ▸ better_l E P.2
    have ht2 : P.2.length ≤ (output I A z).length := better_r E P.2
    have heq := ends_length m.1
    change (cut I A P.1).card ≤ 7 * (output I A z).length
    change cap I A T = quota (ends m.1) T at hc
    unfold credit cap at *
    omega

end Hub

namespace Hub
open Sweep
def center (I : RoutingInput) : Root where
  paths := output I
  zone A z := seen (tab (A \ (pieces I A z).1) (nbr I) z)
  edges A z := (cut I A (pieces I A z).1).image Prod.swap

lemma center_ok (I : RoutingInput) : Cert I (center I) 7 := by
  have basic (A : Zone) (z : ℕ) (hz : z ∈ A) :
      z ∈ (center I).zone A z ∧ (center I).zone A z ⊆ A \ (pieces I A z).1 ∧
        Stable (A \ (pieces I A z).1) (nbr I) ((center I).zone A z) :=
    wave_full (nbr I) (Finset.mem_sdiff.mpr ⟨hz,(bound I hz).2.1⟩)
  constructor
  · exact fun _ _ h => (bound I h).1
  · exact fun _ _ h => (basic _ _ h).2.1.trans Finset.sdiff_subset
  · exact fun _ _ h => (basic _ _ h).1
  · intro A z hz Y hn hint
    obtain ⟨x,hx⟩ := hint
    obtain ⟨hxy,hx⟩ := Finset.mem_inter.mp hx
    obtain ⟨p,hp,rfl⟩ := seen_iff.mp hx
    let B := A \ (pieces I A z).1
    have hzb : z ∈ B := Finset.mem_sdiff.mpr ⟨hz,(bound I hz).2.1⟩
    obtain ⟨ht,hi⟩ := wave_valid (nbr I) hzb B.card p hp
    let X := (center I).zone A z
    by_contra! he
    have hs : Stable X (nbr I) (X \ Y) := by
      intro a ha b hb hr
      obtain ⟨hb,hbn⟩ := Finset.mem_sdiff.mp hb
      exact Finset.mem_sdiff.mpr ⟨ha,fun h => hbn (he a h b hb (of_decide_eq_true hr))⟩
    have ht' : Trail X (nbr I) z p := ⟨hi,ht.2⟩
    have hh := trail_up ht' hs (Finset.mem_sdiff.mpr ⟨(basic _ _ hz).1,hn⟩)
    exact (Finset.mem_sdiff.mp (hh _ (List.mem_of_mem_head? (trail_start ht)))).2 hxy
  · intro A z hz p hp hi
    exact (bound I hz).2.2.1 p hp (hi.sub (basic _ _ hz).2.1)
  · intro A z hz x hx y hy hny had
    obtain ⟨_,hsub,hclose⟩ := basic _ _ hz
    have hy' : y ∈ (pieces I A z).1 := by
      by_contra hn
      exact hny (hclose _ (Finset.mem_sdiff.mpr ⟨hy,hn⟩) _ hx (decide_eq_true had.symm))
    obtain ⟨hxa,hxn⟩ := Finset.mem_sdiff.mp (hsub hx)
    exact Finset.mem_image.mpr ⟨(y,x),Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy,hxa⟩,had.symm⟩,hy',hxn⟩,rfl⟩
  · intro A z hz
    exact Finset.card_image_le.trans (bound I hz).2.2.2

def routing (r : ℕ) (I : RoutingInput) :=
  route I (3*(r+2)) (BagSplit.makeNodes r I) (center I)

theorem routing_ok (r : ℕ) (I : RoutingInput) (hw : HasTreewidthAtMost I r) :
    Feasible I (routing r I) ∧ ∀ ps, Feasible I ps →
      ps.length ≤ factor (3*(r+2)*7) (3*(r+2)) * (routing r I).length :=
  route_spec (BagSplit.domain_spec hw) (center_ok I)

theorem suffices_time
    (ht : ∀ r, Nonempty (Turing.TM2ComputableInPolyTime encodeInput encodePaths (routing r))) :
    type_of% @OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.main := by
  intro r
  refine ⟨factor (3*(r+2)*7) (3*(r+2)),routing r,?_,ht r,routing_ok r⟩
  suffices ∀ k b, 0 < factor b k from this _ _
  intro k b
  induction k with
  | zero => simp [factor]
  | succ k ih => rw [factor]; omega
end Hub
end

/- Adapted from Sándor Kisfaludi-Bak, RectangleIndependentSet (5efe457),
Lax-610153, formalized by GPT-6.3 Astra and GPT-6.2 Sol, Apache-2.0.
Pruned to the algebra of polynomial programs and the stack compiler.
-/

-- Lax610153.BitTree
namespace Lax610153.BitTree
inductive T where
  | z
  | p (a b : T)
  deriving DecidableEq, Repr
def bits : T → List Bool
  | .z => [false]
  | .p a b => true :: (bits a ++ bits b)
def size : T → ℕ
  | .z => 1
  | .p a b => 1 + size a + size b
def flag (b : Bool) : T := if b then .p .z .z else .z
inductive Prog where
  | skip
  | zero
  | fst
  | snd
  | comp (f g : Prog)
  | pair (f g : Prog)
  | test (c y n : Prog)
  | loop (body : Prog)
  deriving Repr
inductive Eval : Prog → T → T → ℕ → Prop where
  | skip (x) : Eval .skip x x (size x + 1)
  | zero (x) : Eval .zero x .z (size x + 1)
  | fst (a b) : Eval .fst (.p a b) a (size a + size b + 2)
  | snd (a b) : Eval .snd (.p a b) b (size a + size b + 2)
  | comp {f g x y out i j} : Eval f x y i → Eval g y out j → Eval (.comp f g) x out (i+j+1)
  | pair {f g x a b i j} : Eval f x a i → Eval g x b j →
      Eval (.pair f g) x (.p a b) (i+j+size x+size a+size b+1)
  | yes {c y n x a b out i j} : Eval c x (.p a b) i → Eval y x out j →
      Eval (.test c y n) x out (i+j+size x+size (.p a b)+1)
  | no {c y n x out i j} : Eval c x .z i → Eval n x out j →
      Eval (.test c y n) x out (i+j+size x+size .z+1)
  | stop {f x out i} : Eval f x (.p .z out) i → Eval (.loop f) x out (i+1)
  | more {f x y out i j} : Eval f x (.p (.p .z .z) y) i → Eval (.loop f) y out j →
      Eval (.loop f) x out (i+j+1)
  | weaken {f x y i j} : Eval f x y i → i ≤ j → Eval f x y j
end Lax610153.BitTree

-- Lax610153.BitStacks
namespace Lax610153.BitStacks
open Lax610153.BitTree
inductive Stack where
  | main
  | left
  | right
  | count
  deriving DecidableEq, Repr
abbrev Config := Stack → List Bool
def mkStackConfig (main left right count : List Bool) : Config
  | .main => main
  | .left => left
  | .right => right
  | .count => count
def initial (x : List Bool) : Config := mkStackConfig x [] [] []
def Config.set (s : Config) (r : Stack) (x : List Bool) : Config :=
  fun q => if q = r then x else s q
inductive Test where
  | nonempty
  | topTrue
  deriving DecidableEq, Repr
def Test.check (test : Test) : List Bool → Bool
  | [] => false
  | b :: _ => match test with
    | .nonempty => true
    | .topTrue => b
inductive Code where
  | skip
  | push (r : Stack) (b : Bool)
  | pop (r : Stack)
  | seq (first next : Code)
  | branch (r : Stack) (test : Test) (yes no : Code)
  | iterate (body : Code) (r : Stack) (test : Test) (next : Code)
  deriving Repr
inductive Runs : Code → Config → Config → ℕ → Prop where
  | skip (s : Config) : Runs .skip s s 0
  | push (s : Config) (r : Stack) (b : Bool) :
      Runs (.push r b) s (s.set r (b :: s r)) 1
  | pop {s : Config} {r : Stack} {b : Bool} {rest : List Bool} (h : s r = b :: rest) :
      Runs (.pop r) s (s.set r rest) 1
  | seq {first next : Code} {s mid out : Config} {i j : ℕ} :
      Runs first s mid i → Runs next mid out j → Runs (.seq first next) s out (i+j)
  | yes {r : Stack} {test : Test} {yes no : Code} {s out : Config} {i : ℕ} :
      test.check (s r) = true → Runs yes s out i → Runs (.branch r test yes no) s out (i+1)
  | no {r : Stack} {test : Test} {yes no : Code} {s out : Config} {i : ℕ} :
      test.check (s r) = false → Runs no s out i → Runs (.branch r test yes no) s out (i+1)
  | stop {body next : Code} {r : Stack} {test : Test} {s out : Config} {i : ℕ} :
      Runs body s out i → test.check (out r) = false → Runs (.iterate body r test next) s out (i+1)
  | more {body next : Code} {r : Stack} {test : Test} {s mid step out : Config} {i j k : ℕ} :
      Runs body s mid i → test.check (mid r) = true → Runs next mid step j →
      Runs (.iterate body r test next) step out k → Runs (.iterate body r test next) s out (i+j+k+1)
def moveBit (src dest : Stack) (b : Bool) : Code :=
  .seq (.pop src) (.push dest b)
def flipStack (src dest : Stack) : Code :=
  .iterate .skip src .nonempty (.branch src .topTrue (moveBit src dest true) (moveBit src dest false))
def clear (r : Stack) : Code :=
  .iterate .skip r .nonempty (.pop r)
def scanStep (dest : Stack) : Code :=
  .seq (.pop .count) (.branch .main .topTrue
    (.seq (moveBit .main dest true) (.seq (.push .count true) (.push .count true)))
    (moveBit .main dest false))
def scan (dest : Stack) : Code :=
  .seq (.push .count true) (.iterate .skip .count .nonempty (scanStep dest))
def dropTree : Code := .seq (scan .left) (clear .left)
def swapTrees : Code :=
  .seq (scan .left) (.seq (scan .right) (.seq (flipStack .left .main) (flipStack .right .main)))
def dupBit (b : Bool) : Code :=
  .seq (.pop .left) (.seq (.push .main b) (.push .right b))
def dupReverse : Code :=
  .iterate .skip .left .nonempty (.branch .left .topTrue (dupBit true) (dupBit false))
def copyTree : Code :=
  .seq (scan .left) (.seq dupReverse (.seq (flipStack .right .left) (flipStack .left .main)))
def loopBody (body : Code) : Code := .seq body (.pop .main)
def trueFlag : Code := .seq (.pop .main) (.seq (.pop .main) (.pop .main))
def loopScan (body : Code) : Code := .iterate (loopBody body) .main .topTrue trueFlag
def compile : Prog → Code
  | .skip => .skip
  | .zero => .seq dropTree (.push .main false)
  | .fst => .seq (.pop .main) (.seq swapTrees dropTree)
  | .snd => .seq (.pop .main) dropTree
  | .comp f g => .seq (compile f) (compile g)
  | .pair f g =>
    .seq copyTree (.seq (compile f) (.seq swapTrees (.seq (compile g) (.seq swapTrees (.push .main true)))))
  | .test c y n =>
    .seq copyTree (.seq (compile c)
      (.branch .main .topTrue (.seq dropTree (compile y)) (.seq dropTree (compile n))))
  | .loop body => .seq (loopScan (compile body)) (.pop .main)
end Lax610153.BitStacks
-- Lax610153.Computing
namespace Lax610153.Computing
open Lax610153.BitTree
def Bdd {I : Type} (b m : I → ℕ) : Prop := ∃ k : ℕ, ∀ i, m i ≤ (b i)^k
structure Ctx (I : Type) where
  base : I → ℕ
  tape : I → T
  two : ∀ i, 2 ≤ base i
  fits : Bdd base (fun i => size (tape i))
class Data (A : Type) where
  Rep : A → T → Prop
export Data (Rep)
instance : Data T := ⟨Eq⟩
instance : Data Bool := ⟨fun b t => flag b = t⟩
def unary : ℕ → T
  | 0 => .z
  | n+1 => .p .z (unary n)
instance : Data ℕ := ⟨fun n t => unary n = t⟩
instance (n : ℕ) : Data (Fin n) := ⟨fun i t => unary i.val = t⟩
structure Bin where
  val : ℕ
  deriving DecidableEq, Repr
def binary (n : ℕ) : T :=
  if h : n = 0 then .z
  else .p (flag (decide (n%2=1))) (binary (n/2))
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
instance : Data Bin := ⟨fun n t => binary n.val = t⟩
instance {A B : Type} [Data A] [Data B] : Data (A × B) :=
  ⟨fun u t => ∃ a b, Rep u.1 a ∧ Rep u.2 b ∧ t = .p a b⟩
def seqCode {A : Type} [Data A] : List A → T → Prop
  | [], t => t = .z
  | a::l, t => ∃ x y, Rep a x ∧ seqCode l y ∧ t = .p x y
instance {A : Type} [Data A] : Data (List A) := ⟨seqCode⟩
instance {A : Type} [Data A] : Data (Finset A) :=
  ⟨fun S t => ∃ l : List A, l.Nodup ∧ (∀ a, a ∈ l ↔ a ∈ S) ∧ seqCode l t⟩
variable {I J : Type} {A : I → Type} [∀ i, Data (A i)]
def Poly (c : Ctx I) (v : ∀ i, A i) : Prop :=
  ∃ (p : Prog) (k : ℕ), ∀ i, ∃ y, Rep (v i) y ∧ Eval p (c.tape i) y (c.base i ^ k)
def Small (c : Ctx I) (v : ∀ i, A i) : Prop :=
  ∃ k : ℕ, ∀ i y, Rep (v i) y → size y ≤ c.base i ^ k
structure Ext (c : Ctx I) (d : Ctx J) (r : J → I) : Prop where
  same : ∀ j, d.base j = c.base (r j)
  prev : Poly d (fun j => c.tape (r j))
end Lax610153.Computing
namespace Lax610153.Computing
open Lax610153.BitTree
def Scaled {I : Type} {A : I → Type} [∀ i, Data (A i)]
    (c : Ctx I) (factor : I → ℕ) (v : ∀ i, A i) : Prop :=
  ∃ (p : Prog) (k : ℕ), ∀ i, ∃ y, Rep (v i) y ∧ Eval p (c.tape i) y (factor i * c.base i ^ k)
end Lax610153.Computing
namespace Lax610153.Computing
def TestsEq {I : Type} (c : Ctx I) (A : I → Type)
    [∀ i, Data (A i)] [∀ i, DecidableEq (A i)] : Prop :=
  ∀ {J : Type} {d : Ctx J} {r : J → I} {x y : ∀ j, A (r j)},
    Ext c d r → Poly d x → Poly d y → Poly d (fun j => decide (x j = y j))
def Access {I : Type} (c : Ctx I) {A B : I → Type} [∀ i, Data (A i)]
    [∀ i, Data (B i)] (f : ∀ i, A i → B i) : Prop :=
  ∀ {J : Type} {d : Ctx J} {r : J → I} {x : ∀ j, A (r j)},
    Ext c d r → Poly d x → Poly d (fun j => f (r j) (x j))
end Lax610153.Computing

-- Lax610153.CodeLength
namespace Lax610153.CodeLength
open Lax610153.BitTree Lax610153.Computing
class Width (A : Type) where
  len : A → ℕ
export Width (len)
class Sized (A : Type) [Data A] [Width A] : Prop where
  exact_size : ∀ (a : A) (t : T), Rep a t → size t = len a
instance : Width T := ⟨size⟩
instance : Width Bool := ⟨fun b => size (flag b)⟩
instance : Width ℕ := ⟨fun n => 2*n+1⟩
instance (n : ℕ) : Width (Fin n) := ⟨fun i => 2*i.val+1⟩
instance : Width Bin := ⟨fun b => size (binary b.val)⟩
instance {A B : Type} [Width A] [Width B] : Width (A × B) :=
  ⟨fun u => 1 + len u.1 + len u.2⟩
instance {A : Type} [Width A] : Width (List A) :=
  ⟨fun l => 1 + (l.map fun a => 1 + len a).sum⟩
instance {A : Type} [Width A] : Width (Finset A) :=
  ⟨fun S => 1 + ∑ a ∈ S, (1 + len a)⟩
end Lax610153.CodeLength
-- Lax610153Proofs.StackScan
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.BitStacks
private def direction (right : Bool) : Stack :=
  if right then .right else .left
private def shelf (right : Bool) (main output other count : List Bool) : Config :=
  if right then mkStackConfig main other output count else mkStackConfig main output other count
@[local simp] private theorem shelf_main (right : Bool) (m o a c : List Bool) :
    shelf right m o a c .main = m := by
  cases right <;> rfl
@[local simp] private theorem shelf_dest (right : Bool) (m o a c : List Bool) :
    shelf right m o a c (direction right) = o := by
  cases right <;> rfl
@[local simp] private theorem shelf_count (right : Bool) (m o a c : List Bool) :
    shelf right m o a c .count = c := by
  cases right <;> rfl
@[local simp] private theorem shelf_set_main (right : Bool) (m o a c v : List Bool) :
    (shelf right m o a c).set .main v = shelf right v o a c := by
  funext q
  cases right <;> cases q <;> rfl
@[local simp] private theorem shelf_set_dest (right : Bool) (m o a c v : List Bool) :
    (shelf right m o a c).set (direction right) v = shelf right m v a c := by
  funext q
  cases right <;> cases q <;> rfl
@[local simp] private theorem shelf_set_count (right : Bool) (m o a c v : List Bool) :
    (shelf right m o a c).set .count v = shelf right m o a v := by
  funext q
  cases right <;> cases q <;> rfl

private theorem push_count (right : Bool) (m o a c : List Bool) :
    Runs (.push .count true) (shelf right m o a c) (shelf right m o a (true :: c)) 1 := by
  simpa using Runs.push (shelf right m o a c) .count true
private theorem move_main (right b : Bool) (m o a c : List Bool) :
    Runs (moveBit .main (direction right) b) (shelf right (b :: m) o a c)
      (shelf right m (b :: o) a c) 2 := by
  have pop : Runs (.pop .main) (shelf right (b :: m) o a c) (shelf right m o a c) 1 := by
    simpa using (Runs.pop (s := shelf right (b :: m) o a c) (r := .main)
      (b := b) (rest := m) (shelf_main ..))
  have push : Runs (.push (direction right) b) (shelf right m o a c)
      (shelf right m (b :: o) a c) 1 := by
    simpa using Runs.push (shelf right m o a c) (direction right) b
  exact Runs.seq pop push
private theorem scan_step (right b : Bool) (m o a c : List Bool) :
    Runs (scanStep (direction right)) (shelf right (b :: m) o a (true :: c))
      (shelf right m (b :: o) a (if b then true :: true :: c else c))
      (if b then 6 else 4) := by
  have pop : Runs (.pop .count) (shelf right (b :: m) o a (true :: c))
      (shelf right (b :: m) o a c) 1 := by
    simpa using (Runs.pop (s := shelf right (b :: m) o a (true :: c)) (r := .count)
      (b := true) (rest := c) (shelf_count ..))
  have test : Test.check .topTrue (shelf right (b :: m) o a c .main) = b := by
    simp [Test.check]
  have move := move_main right b m o a c
  cases b with
  | false => exact Runs.seq pop (Runs.no test move)
  | true =>
    exact Runs.seq pop (Runs.yes test
      (Runs.seq move (Runs.seq (push_count right m (true :: o) a c)
        (push_count right m (true :: o) a (true :: c)))))
private def pendingSize : List T → ℕ
  | [] => 0
  | x :: xs => size x + pendingSize xs
private theorem scan_pending (right : Bool) (pending : List T) (m o a : List Bool) :
    ∃ t ≤ 7 * pendingSize pending + 1,
      Runs (.iterate .skip .count .nonempty (scanStep (direction right)))
        (shelf right (pending.flatMap bits ++ m) o a (List.replicate pending.length true))
        (shelf right m ((pending.flatMap bits).reverse ++ o) a []) t := by
  cases pending with
  | nil =>
    refine ⟨1, by simp [pendingSize], Runs.stop (Runs.skip _) ?_⟩
    simp [Test.check]
  | cons x xs =>
    have test : Test.check .nonempty
        (shelf right ((x :: xs).flatMap bits ++ m) o a
          (List.replicate (x :: xs).length true) .count) = true := by
      simp [List.replicate_succ, Test.check]
    cases x with
    | z =>
      obtain ⟨t, bound, run⟩ := scan_pending right xs m (false :: o) a
      have step := scan_step right false (xs.flatMap bits ++ m) o a
        (List.replicate xs.length true)
      refine ⟨4 + t + 1, ?_, ?_⟩
      · simp only [pendingSize, size]
        omega
      simpa [bits, List.replicate_succ, List.reverse_cons, List.append_assoc]
        using Runs.more (Runs.skip _) test step run
    | p x y =>
      obtain ⟨t, bound, run⟩ := scan_pending right (x :: y :: xs) m (true :: o) a
      have step := scan_step right true ((x :: y :: xs).flatMap bits ++ m) o a
        (List.replicate xs.length true)
      refine ⟨6 + t + 1, ?_, ?_⟩
      · simp only [pendingSize, size] at bound ⊢
        omega
      simpa [bits, List.replicate_succ, List.reverse_cons, List.reverse_append, List.append_assoc]
        using Runs.more (Runs.skip _) test
          (by simpa [bits, List.replicate_succ, List.append_assoc] using step) run
termination_by pendingSize pending
decreasing_by all_goals (simp only [pendingSize, size]; omega)
private theorem scan_one (right : Bool) (x : T) (tail output other : List Bool) :
    ∃ t ≤ 7 * size x + 2,
      Runs (scan (direction right)) (shelf right (bits x ++ tail) output other [])
        (shelf right tail ((bits x).reverse ++ output) other []) t := by
  obtain ⟨t, bound, run⟩ := scan_pending right [x] tail output other
  refine ⟨1+t, ?_, ?_⟩
  · simp [pendingSize] at bound
    omega
  exact Runs.seq (push_count right (bits x ++ tail) output other []) (by simpa using run)
theorem stack_scan_left (x : T) (tail l r : List Bool) :
    ∃ t ≤ 7 * size x + 2,
      Runs (scan .left) (mkStackConfig (bits x ++ tail) l r [])
        (mkStackConfig tail ((bits x).reverse ++ l) r []) t :=
  scan_one false x tail l r
theorem stack_scan_right (x : T) (tail l r : List Bool) :
    ∃ t ≤ 7 * size x + 2,
      Runs (scan .right) (mkStackConfig (bits x ++ tail) l r [])
        (mkStackConfig tail l ((bits x).reverse ++ r) []) t :=
  scan_one true x tail r l
end Lax610153Proofs

-- Lax610153Proofs.StackAccess
namespace Lax610153Proofs
open Lax610153.BitStacks
@[simp] theorem stack_set_same (s : Config) (r : Stack) (x : List Bool) : s.set r x r = x := by
  simp [Config.set]
@[simp] theorem stack_set_other (s : Config) (r q : Stack) (x : List Bool) (ne : q ≠ r) :
    s.set r x q = s q := by
  simp [Config.set, ne]
end Lax610153Proofs

-- Lax610153Proofs.StackTransfers
namespace Lax610153Proofs
open Lax610153.BitStacks
private theorem stack_set_empty (s : Config) {r : Stack} (empty : s r = []) :
    s.set r [] = s := by
  funext q
  by_cases eq : q = r
  · subst q
    simpa using empty.symm
  · simp [eq]
private theorem stack_set_twice (s : Config) (r : Stack) (x y : List Bool) :
    (s.set r x).set r y = s.set r y := by
  funext q
  by_cases eq : q = r <;> simp [Config.set, eq]
@[simp] theorem stack_set_main (m l r c x : List Bool) :
    (mkStackConfig m l r c).set .main x = mkStackConfig x l r c := by
  funext q
  cases q <;> rfl
@[simp] theorem stack_set_left (m l r c x : List Bool) :
    (mkStackConfig m l r c).set .left x = mkStackConfig m x r c := by
  funext q
  cases q <;> rfl
@[simp] theorem stack_set_right (m l r c x : List Bool) :
    (mkStackConfig m l r c).set .right x = mkStackConfig m l x c := by
  funext q
  cases q <;> rfl
@[simp] theorem stack_set_count (m l r c x : List Bool) :
    (mkStackConfig m l r c).set .count x = mkStackConfig m l r x := by
  funext q
  cases q <;> rfl
theorem stack_clear (r : Stack) (a : List Bool) (s : Config) (value : s r = a) :
    Runs (clear r) s (s.set r []) (2*a.length+1) := by
  induction a generalizing s with
  | nil =>
    rw [stack_set_empty s value]
    exact .stop (.skip s) (by simp [Test.check, value])
  | cons b rest ih =>
    have next := ih (s.set r rest) (stack_set_same _ _ _)
    rw [stack_set_twice] at next
    have run := Runs.more (.skip s) (test := .nonempty)
      (by simp [Test.check, value]) (.pop value) next
    have time : 2*(b :: rest).length+1 = 0+1+(2*rest.length+1)+1 := by simp; omega
    simpa only [clear, time] using run
private theorem stack_move (src dest : Stack) (s : Config) (rest : List Bool)
    (b : Bool) (value : s src = b :: rest) :
    Runs (moveBit src dest b) s ((s.set src rest).set dest (b :: (s.set src rest) dest)) 2 :=
  .seq (.pop value) (.push _ _ _)
theorem stack_flip (src dest : Stack) (ne : src ≠ dest) (a : List Bool)
    (s : Config) (value : s src = a) :
    Runs (flipStack src dest) s ((s.set src []).set dest (a.reverse ++ s dest)) (4*a.length+1) := by
  induction a generalizing s with
  | nil =>
    simp only [List.reverse_nil, List.nil_append, stack_set_empty s value, List.length_nil,
      Nat.mul_zero, Nat.zero_add]
    have same : s.set dest (s dest) = s := by
      funext q
      by_cases eq : q = dest
      · subst q
        simp
      · simp [eq]
    rw [same]
    exact .stop (.skip s) (by simp [Test.check, value])
  | cons b rest ih =>
    let step := (s.set src rest).set dest (b :: s dest)
    have move : Runs (moveBit src dest b) s step 2 := by
      simpa only [step, stack_set_other _ _ _ _ ne.symm] using stack_move src dest s rest b value
    have decision : Runs (.branch src .topTrue (moveBit src dest true) (moveBit src dest false))
        s step 3 := by
      cases b
      · exact .no (by simp [Test.check, value]) move
      · exact .yes (by simp [Test.check, value]) move
    have next := ih step (by simp [step, ne])
    have end_state : (step.set src []).set dest (rest.reverse ++ step dest) =
        (s.set src []).set dest ((b :: rest).reverse ++ s dest) := by
      funext q
      by_cases hsrc : q = src
      · subst q
        simp [ne]
      · by_cases hdest : q = dest
        · subst q
          simp [step, List.reverse_cons, List.append_assoc]
        · simp [Config.set, hsrc, hdest, step]
    rw [end_state] at next
    have run := Runs.more (.skip s) (test := .nonempty)
      (by simp [Test.check, value]) decision next
    have time : 4*(b :: rest).length+1 = 0+3+(4*rest.length+1)+1 := by simp; omega
    simpa only [flipStack, time] using run
private theorem stack_dup_bit (b : Bool) (m l r c : List Bool) :
    Runs (dupBit b) (mkStackConfig m (b :: l) r c) (mkStackConfig (b :: m) l (b :: r) c) 3 := by
  have pop : Runs (.pop .left) (mkStackConfig m (b :: l) r c) (mkStackConfig m l r c) 1 := by
    simpa using (Runs.pop (r := .left) (s := mkStackConfig m (b :: l) r c) (b := b) (rest := l) rfl)
  have pushMain : Runs (.push .main b) (mkStackConfig m l r c) (mkStackConfig (b :: m) l r c) 1 := by
    simpa [mkStackConfig] using (Runs.push (mkStackConfig m l r c) .main b)
  have pushRight : Runs (.push .right b) (mkStackConfig (b :: m) l r c)
      (mkStackConfig (b :: m) l (b :: r) c) 1 := by
    simpa [mkStackConfig] using (Runs.push (mkStackConfig (b :: m) l r c) .right b)
  exact .seq pop (.seq pushMain pushRight)
theorem stack_dup_reverse (a m r c : List Bool) :
    Runs dupReverse (mkStackConfig m a r c) (mkStackConfig (a.reverse ++ m) [] (a.reverse ++ r) c)
      (5*a.length+1) := by
  induction a generalizing m r with
  | nil => exact .stop (.skip _) rfl
  | cons b a ih =>
    have decision : Runs (.branch .left .topTrue (dupBit true) (dupBit false))
        (mkStackConfig m (b :: a) r c) (mkStackConfig (b :: m) a (b :: r) c) 4 := by
      cases b
      · exact .no rfl (stack_dup_bit false m a r c)
      · exact .yes rfl (stack_dup_bit true m a r c)
    have run := Runs.more (.skip _) (test := .nonempty) rfl decision (ih (b :: m) (b :: r))
    simpa only [dupReverse, List.reverse_cons, List.append_assoc, List.singleton_append,
      show 5*(b :: a).length+1 = 0+4+(5*a.length+1)+1 by simp; omega] using run
end Lax610153Proofs

-- Lax610153Proofs.StackTrees
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.BitStacks
theorem stack_bits_length (x : T) : (bits x).length = size x := by
  induction x with
  | z => rfl
  | p a b ihA ihB =>
    simp only [bits, size, List.length_cons, List.length_append, ihA, ihB]
    omega
theorem stack_drop (x : T) (tail : List Bool) :
    ∃ u ≤ 9*size x+3, Runs dropTree (initial (bits x ++ tail)) (initial tail) u := by
  obtain ⟨cost, bound, run⟩ := stack_scan_left x tail [] []
  simp only [List.append_nil] at run
  have finish : Runs (clear .left) (mkStackConfig tail (bits x).reverse [] []) (initial tail)
      (2*size x+1) := by
    simpa [initial, stack_bits_length] using
      (stack_clear .left (bits x).reverse (mkStackConfig tail (bits x).reverse [] []) rfl)
  exact ⟨_, by omega, .seq run finish⟩
theorem stack_swap (x y : T) (tail : List Bool) :
    ∃ u ≤ 11*(size x+size y)+6,
      Runs swapTrees (initial (bits x ++ (bits y ++ tail))) (initial (bits y ++ (bits x ++ tail))) u := by
  obtain ⟨costX, boundX, runX⟩ := stack_scan_left x (bits y ++ tail) [] []
  obtain ⟨costY, boundY, runY⟩ := stack_scan_right y tail (bits x).reverse []
  simp only [List.append_nil] at runX runY
  have backX : Runs (flipStack .left .main) (mkStackConfig tail (bits x).reverse (bits y).reverse [])
      (mkStackConfig (bits x ++ tail) [] (bits y).reverse []) (4*size x+1) := by
    simpa [mkStackConfig, stack_bits_length] using
      (stack_flip .left .main (by decide) (bits x).reverse
        (mkStackConfig tail (bits x).reverse (bits y).reverse []) rfl)
  have backY : Runs (flipStack .right .main) (mkStackConfig (bits x ++ tail) [] (bits y).reverse [])
      (initial (bits y ++ (bits x ++ tail))) (4*size y+1) := by
    simpa [mkStackConfig, initial, stack_bits_length] using
      (stack_flip .right .main (by decide) (bits y).reverse
        (mkStackConfig (bits x ++ tail) [] (bits y).reverse []) rfl)
  exact ⟨_, by omega, .seq runX (.seq runY (.seq backX backY))⟩
theorem stack_copy (x : T) (tail : List Bool) :
    ∃ u ≤ 20*size x+5,
      Runs copyTree (initial (bits x ++ tail)) (initial (bits x ++ (bits x ++ tail))) u := by
  obtain ⟨cost, bound, run⟩ := stack_scan_left x tail [] []
  simp only [List.append_nil] at run
  have dup : Runs dupReverse (mkStackConfig tail (bits x).reverse [] [])
      (mkStackConfig (bits x ++ tail) [] (bits x) []) (5*size x+1) := by
    simpa [stack_bits_length] using stack_dup_reverse (bits x).reverse tail [] []
  have reverseCopy : Runs (flipStack .right .left) (mkStackConfig (bits x ++ tail) [] (bits x) [])
      (mkStackConfig (bits x ++ tail) (bits x).reverse [] []) (4*size x+1) := by
    simpa [mkStackConfig, stack_bits_length] using
      (stack_flip .right .left (by decide) (bits x) (mkStackConfig (bits x ++ tail) [] (bits x) []) rfl)
  have addCopy : Runs (flipStack .left .main) (mkStackConfig (bits x ++ tail) (bits x).reverse [] [])
      (initial (bits x ++ (bits x ++ tail))) (4*size x+1) := by
    simpa [mkStackConfig, initial, stack_bits_length] using
      (stack_flip .left .main (by decide) (bits x).reverse
        (mkStackConfig (bits x ++ tail) (bits x).reverse [] []) rfl)
  exact ⟨_, by omega, .seq run (.seq dup (.seq reverseCopy addCopy))⟩
end Lax610153Proofs
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength
theorem data_size {A : Type} [Data A] [Width A] [Sized A] {a : A} {t : T}
    (h : Rep a t) : size t = len a :=
  Sized.exact_size a t h
private theorem exact_unary_size (n : ℕ) : size (unary n) = 2*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 1+1+size (unary n) = 2*(n+1)+1
    rw [ih]
    omega
instance : Sized T where
  exact_size a t h := congrArg size (show a = t from h).symm
instance : Sized Bool where
  exact_size b t h := congrArg size (show flag b = t from h).symm
instance : Sized ℕ where
  exact_size n t h := (congrArg size (show unary n = t from h).symm).trans (exact_unary_size n)
instance (n : ℕ) : Sized (Fin n) where
  exact_size i t h := (congrArg size (show unary i.val = t from h).symm).trans (exact_unary_size i.val)
instance : Sized Bin where
  exact_size b t h := congrArg size (show binary b.val = t from h).symm
instance {A B : Type} [Data A] [Data B] [Width A] [Width B] [Sized A] [Sized B] :
    Sized (A × B) where
  exact_size u t h := by
    obtain ⟨a,b,ha,hb,rfl⟩ := h
    change 1+size a+size b = 1+len u.1+len u.2
    rw [data_size ha, data_size hb]
private theorem seqCode_size {A : Type} [Data A] [Width A] [Sized A]
    {l : List A} {t : T} (h : seqCode l t) :
    size t = 1 + (l.map fun a => 1 + len a).sum := by
  induction l generalizing t with
  | nil =>
    change t = .z at h
    subst t
    rfl
  | cons a l ih =>
    obtain ⟨x,y,hx,hy,rfl⟩ := h
    rw [size, data_size hx, ih hy, List.map_cons, List.sum_cons]
    omega
instance {A : Type} [Data A] [Width A] [Sized A] : Sized (List A) where
  exact_size _ _ h := seqCode_size h
instance {A : Type} [Data A] [Width A] [Sized A] : Sized (Finset A) where
  exact_size S t h := by
    classical
    obtain ⟨l,nodup,items,rep⟩ := h
    have eq : l.toFinset = S := by
      ext a
      exact List.mem_toFinset.trans (items a)
    change size t = 1 + ∑ a ∈ S, (1 + len a)
    rw [seqCode_size rep, ← eq, List.sum_toFinset _ nodup]
end Lax610153Proofs
-- Lax610153Proofs.Bounds
namespace Lax610153Proofs
open Lax610153.Computing Lax610153.BitTree
theorem eval_size {p : Prog} {x y : T} {t : ℕ} (h : Eval p x y t) : size y ≤ t := by
  induction h <;> first | (simp only [size] at *; omega) | omega
theorem unary_size (n : ℕ) : size (unary n) = 2*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [unary,size,ih]
    omega
theorem flag_size (b : Bool) : size (flag b) ≤ 3 := by
  cases b <;> decide
theorem binary_size (n : ℕ) : size (binary n) ≤ 4*(Nat.log 2 n+1)+1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases zero : n = 0
    · subst n
      rw [binary]
      simp [size]
    · have unfolds : size (binary n) =
          1 + size (flag (decide (n%2=1))) + size (binary (n/2)) := by
          conv => lhs; rw [binary]
          simp [zero,size]
      rw [unfolds]
      have bitBound := flag_size (decide (n%2=1))
      by_cases more : 2 ≤ n
      · have tailBound := ih (n/2) (Nat.div_lt_self (Nat.pos_of_ne_zero zero) (by decide))
        rw [Nat.log_of_one_lt_of_le (by decide : 1 < (2 : ℕ)) more]
        omega
      · have one : n = 1 := by omega
        subst n
        have leafSize : size (binary 0) = 1 := by rw [binary]; rfl
        change 1 + size (flag (decide ((1 : ℕ)%2=1))) + size (binary 0) ≤
          4*(Nat.log 2 1+1)+1
        rw [leafSize]
        omega
variable {I : Type} {c : Ctx I} {m n : I → ℕ}
theorem bd_const (c : Ctx I) (a : ℕ) : Bdd c.base (fun _ => a) := by
  refine ⟨Nat.clog 2 a, fun i => ?_⟩
  exact (Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) a).trans
    (Nat.pow_le_pow_left (c.two i) _)
theorem bd_add (h : Bdd c.base m) (k : Bdd c.base n) :
    Bdd c.base (fun i => m i+n i) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := k
  refine ⟨max e f+1, fun i => ?_⟩
  have basePos : 0 < c.base i := (by decide : 0 < (2 : ℕ)).trans_le (c.two i)
  have left := (he i).trans (Nat.pow_le_pow_right basePos (le_max_left e f))
  have right := (hf i).trans (Nat.pow_le_pow_right basePos (le_max_right e f))
  calc
    m i+n i ≤ (c.base i)^(max e f)+(c.base i)^(max e f) := Nat.add_le_add left right
    _ = (c.base i)^(max e f)*2 := (Nat.mul_two _).symm
    _ ≤ (c.base i)^(max e f)*c.base i := Nat.mul_le_mul_left _ (c.two i)
    _ = (c.base i)^(max e f+1) := (Nat.pow_succ _ _).symm
theorem bd_mul (h : Bdd c.base m) (k : Bdd c.base n) :
    Bdd c.base (fun i => m i*n i) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := k
  refine ⟨e+f, fun i => ?_⟩
  rw [Nat.pow_add]
  exact Nat.mul_le_mul (he i) (hf i)
theorem bd_pow (c : Ctx I) (k : ℕ) : Bdd c.base (fun i => c.base i ^ k) :=
  ⟨k,fun _ => le_rfl⟩
theorem bd_mono {b : I → ℕ} (h : Bdd b m) (small : ∀ i, n i ≤ m i) : Bdd b n := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun i => (small i).trans (hk i)⟩
end Lax610153Proofs

-- Lax610153Proofs.PolyCore
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing
variable {I J K : Type} {A B : I → Type} [∀ i, Data (A i)] [∀ i, Data (B i)]
  {c : Ctx I} {d : Ctx J} {e : Ctx K} {x : ∀ i, A i} {y : ∀ i, B i}
theorem poly_make (p : Prog) {t : I → ℕ} (cost : Bdd c.base t)
    (ok : ∀ i, ∃ a, Rep (x i) a ∧ Eval p (c.tape i) a (t i)) : Poly c x := by
  obtain ⟨k,h⟩ := cost
  refine ⟨p,k,fun i => ?_⟩
  obtain ⟨a,r,v⟩ := ok i
  exact ⟨a,r,v.weaken (h i)⟩
theorem poly_change (h : Poly c x) (g : ∀ i a, Rep (x i) a → Rep (y i) a) :
    Poly c y := by
  obtain ⟨p,k,h⟩ := h
  refine ⟨p,k,fun i => ?_⟩
  obtain ⟨a,r,v⟩ := h i
  exact ⟨a,g i _ r,v⟩
theorem poly_tape (c : Ctx I) : Poly c c.tape :=
  poly_make .skip (bd_add c.fits (bd_const c 1)) fun _ => ⟨_,rfl,.skip _⟩
theorem poly_z (c : Ctx I) : Poly c (fun _ => T.z) :=
  poly_make .zero (bd_add c.fits (bd_const c 1)) fun _ => ⟨_,rfl,.zero _⟩
theorem poly_pull {r : J → I} (h : Poly c x) (u : Ext c d r) :
    Poly d (fun j => x (r j)) := by
  obtain ⟨f,a,h⟩ := h
  obtain ⟨g,b,k⟩ := u.prev
  refine poly_make (.comp g f) (bd_add (bd_add (bd_pow d b) (bd_pow d a)) (bd_const d 1))
    (fun j => ?_)
  obtain ⟨s,rs,es⟩ := k j
  change c.tape (r j) = s at rs
  subst s
  obtain ⟨t,rt,et⟩ := h (r j)
  rw [← u.same j] at et
  exact ⟨t,rt,es.comp et⟩
theorem ext_refl (c : Ctx I) : Ext c c id := ⟨fun _ => rfl,poly_tape c⟩
theorem ext_trans {r : J → I} {s : K → J} (h : Ext c d r) (g : Ext d e s) :
    Ext c e (fun k => r (s k)) :=
  ⟨fun k => (g.same k).trans (h.same _),poly_pull h.prev g⟩
theorem bd_pull {m : I → ℕ} {r : J → I} (h : Bdd c.base m) (u : Ext c d r) :
    Bdd d.base (fun j => m (r j)) := by
  obtain ⟨k,h⟩ := h
  exact ⟨k,fun i => (u.same i).symm ▸ h (r i)⟩
theorem poly_pair (h : Poly c x) (g : Poly c y) : Poly c (fun i => (x i,y i)) := by
  obtain ⟨f,a,h⟩ := h
  obtain ⟨k,b,g⟩ := g
  have fcost := bd_pow c a
  have gcost := bd_pow c b
  refine poly_make (.pair f k)
    (bd_add (bd_add (bd_add (bd_add (bd_add fcost gcost) c.fits) fcost) gcost) (bd_const c 1))
    (fun i => ?_)
  obtain ⟨s,rs,es⟩ := h i
  obtain ⟨t,rt,et⟩ := g i
  exact ⟨.p s t, ⟨s,t,rs,rt,rfl⟩, (es.pair et).weaken (by
    have := eval_size es
    have := eval_size et
    omega)⟩
theorem poly_fst {z : ∀ i, A i × B i} (h : Poly c z) : Poly c (fun i => (z i).1) := by
  obtain ⟨f,k,h⟩ := h
  refine poly_make (.comp f .fst)
    (bd_add (bd_add (bd_pow c k) (bd_pow c k)) (bd_const c 2)) (fun i => ?_)
  obtain ⟨_,⟨a,b,ha,hb,rfl⟩,e⟩ := h i
  have := eval_size e
  simp only [size] at this
  exact ⟨a,ha,(e.comp (.fst a b)).weaken (by omega)⟩
theorem poly_snd {z : ∀ i, A i × B i} (h : Poly c z) : Poly c (fun i => (z i).2) := by
  obtain ⟨f,k,h⟩ := h
  refine poly_make (.comp f .snd)
    (bd_add (bd_add (bd_pow c k) (bd_pow c k)) (bd_const c 2)) (fun i => ?_)
  obtain ⟨_,⟨a,b,ha,hb,rfl⟩,e⟩ := h i
  have := eval_size e
  simp only [size] at this
  exact ⟨b,hb,(e.comp (.snd a b)).weaken (by omega)⟩
end Lax610153Proofs

-- Lax610153Proofs.PolyBool
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing
variable {I : Type} {c : Ctx I}
variable {A : I → Type} [∀ i, Data (A i)] {x y : ∀ i, A i}
private def restricted (c : Ctx I) (p : I → Prop) : Ctx {i // p i} where
  base i := c.base i
  tape i := c.tape i
  two i := c.two i
  fits := by
    obtain ⟨k,h⟩ := c.fits
    exact ⟨k,fun i => h i⟩
private theorem restrict_ext (c : Ctx I) (p : I → Prop) :
    Ext c (restricted c p) Subtype.val :=
  ⟨fun _ => rfl,poly_tape _⟩
private theorem poly_test {v : I → T} (g : Poly c v)
    (yes : ∀ {J : Type} {d : Ctx J} {r : J → I},
      Ext c d r → (∀ j, v (r j) ≠ T.z) → Poly d (fun j => x (r j)))
    (no : ∀ {J : Type} {d : Ctx J} {r : J → I},
      Ext c d r → (∀ j, v (r j) = T.z) → Poly d (fun j => x (r j))) : Poly c x := by
  obtain ⟨p,k,hp⟩ := g
  obtain ⟨q,l,hq⟩ := yes (restrict_ext c (fun i => v i ≠ T.z)) fun j => j.property
  obtain ⟨r,m,hr⟩ := no (restrict_ext c (fun i => v i = T.z)) fun j => j.property
  have gt := bd_pow c k
  refine poly_make (.test p q r)
    (bd_add (bd_add (bd_add (bd_add (bd_add gt (bd_pow c l)) (bd_pow c m))
      c.fits) gt) (bd_const c 1)) (fun i => ?_)
  obtain ⟨tag,code,guardEval⟩ := hp i
  change v i = tag at code
  have sizeTag := eval_size guardEval
  cases tag with
  | z =>
    obtain ⟨out,rep,branch⟩ := hr ⟨i,code⟩
    change Eval r (c.tape i) out (c.base i ^ m) at branch
    exact ⟨out,rep,(guardEval.no branch).weaken (by omega)⟩
  | p a b =>
    have nz : v i ≠ T.z := by simp [code]
    obtain ⟨out,rep,branch⟩ := hq ⟨i,nz⟩
    change Eval q (c.tape i) out (c.base i ^ l) at branch
    exact ⟨out,rep,(guardEval.yes branch).weaken (by omega)⟩
variable {p q : I → Prop} [∀ i, Decidable (p i)] [∀ i, Decidable (q i)]
theorem poly_cases (g : Poly c (fun i => decide (p i)))
    (yes : ∀ {J : Type} {d : Ctx J} {r : J → I},
      Ext c d r → (∀ j, p (r j)) → Poly d (fun j => x (r j)))
    (no : ∀ {J : Type} {d : Ctx J} {r : J → I},
      Ext c d r → (∀ j, ¬ p (r j)) → Poly d (fun j => x (r j))) : Poly c x := by
  have test : Poly c (fun i => flag (decide (p i))) := poly_change g (fun _ _ rep => rep)
  refine poly_test test (fun e ready => yes e ?_) (fun e ready => no e ?_)
  · intro j
    by_contra notP
    exact ready j (by simp [flag,notP])
  · intro j isP
    simpa [flag,isP] using ready j
theorem poly_if (g : Poly c (fun i => decide (p i))) (h : Poly c x) (k : Poly c y) :
    Poly c (fun i => if p i then x i else y i) := by
  refine poly_cases g (fun e all => poly_change (poly_pull h e) ?_)
    (fun e all => poly_change (poly_pull k e) ?_)
  · intro j a rep
    simpa only [if_pos (all j)] using rep
  · intro j a rep
    simpa only [if_neg (all j)] using rep
theorem poly_bool (c : Ctx I) (b : Bool) : Poly c (fun _ => b) := by
  cases b
  · exact poly_change (poly_z c) (fun _ _ rep => rep)
  · refine poly_make (.pair .zero .zero)
      (bd_add (bd_add (bd_add c.fits c.fits) c.fits) (bd_const c 5)) (fun i => ?_)
    exact ⟨.p .z .z,rfl,((Eval.zero (c.tape i)).pair (.zero _)).weaken (by simp [size]; omega)⟩
theorem poly_not (g : Poly c (fun i => decide (p i))) : Poly c (fun i => decide (¬p i)) := by
  refine poly_change (poly_if g (poly_bool c false) (poly_bool c true)) (fun i a rep => ?_)
  by_cases ready : p i <;> simpa [ready] using rep
theorem poly_and (g : Poly c (fun i => decide (p i))) (h : Poly c (fun i => decide (q i))) :
    Poly c (fun i => decide (p i ∧ q i)) := by
  refine poly_change (poly_if g h (poly_bool c false)) (fun i a rep => ?_)
  by_cases ready : p i <;> simpa [ready] using rep
theorem poly_or (g : Poly c (fun i => decide (p i))) (h : Poly c (fun i => decide (q i))) :
    Poly c (fun i => decide (p i ∨ q i)) := by
  refine poly_change (poly_if g (poly_bool c true) h) (fun i a rep => ?_)
  by_cases ready : p i <;> simpa [ready] using rep
theorem poly_iff (g : Poly c (fun i => decide (p i))) (h : Poly c (fun i => decide (q i))) :
    Poly c (fun i => decide (p i ↔ q i)) := by
  refine poly_change (poly_if g h (poly_not h)) (fun i a rep => ?_)
  by_cases ready : p i <;> simpa [ready] using rep
theorem poly_tag {x : I → T} (h : Poly c x) : Poly c (fun i => decide (x i ≠ T.z)) := by
  refine poly_test h (fun {J d r} _ all => poly_change (poly_bool d true) ?_)
    (fun {J d r} _ all => poly_change (poly_bool d false) ?_)
  · intro j a rep
    simpa [all j] using rep
  · intro j a rep
    simpa [all j] using rep
end Lax610153Proofs

-- Lax610153Proofs.PolySize
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing
open Lax610153.CodeLength
variable {I : Type} {c : Ctx I} {A : I → Type} [∀ i, Data (A i)]
    [∀ i, Width (A i)] [∀ i, Sized (A i)] {x : ∀ i, A i}
theorem poly_len (h : Poly c x) : Bdd c.base (fun i => len (x i)) := by
  obtain ⟨p,k,h⟩ := h
  refine ⟨k,fun i => ?_⟩
  obtain ⟨y,r,t⟩ := h i
  exact (data_size r).symm.le.trans (eval_size t)
theorem poly_nat_bound {n : I → ℕ} (h : Poly c n) : Bdd c.base n :=
  bd_mono (poly_len h) (fun i => by change n i ≤ 2*n i+1; omega)
theorem poly_const (c : Ctx I) (n : ℕ) : Poly c (fun _ => n) := by
  induction n with
  | zero => exact poly_change (poly_z c) (fun _ _ r => r)
  | succ n ih =>
    apply poly_change (poly_pair (poly_z c) ih)
    rintro i _ ⟨a,b,ha,hb,rfl⟩
    change unary (n+1) = _
    rw [unary]
    exact congrArg₂ T.p ha hb
theorem poly_next {n : I → ℕ} (h : Poly c n) : Poly c (fun i => n i+1) := by
  apply poly_change (poly_pair (poly_z c) h)
  rintro i _ ⟨a,b,ha,hb,rfl⟩
  change unary (n i+1) = _
  rw [unary]
  exact congrArg₂ T.p ha hb
theorem poly_fin_val {n : I → ℕ} {x : ∀ i, Fin (n i)} (h : Poly c x) :
    Poly c (fun i => (x i).val) := poly_change h (fun _ _ r => r)
theorem poly_fin {n : I → ℕ} {x : ∀ i, Fin (n i)}
    (h : Poly c (fun i => (x i).val)) : Poly c x := poly_change h (fun _ _ r => r)
theorem len_pair {U V : Type} [Width U] [Width V] (u : U) (v : V) :
    len (u,v) = 1 + len u + len v := rfl
theorem len_nat (n : ℕ) : len n = 2*n+1 := rfl
theorem len_bin (n : ℕ) : len (Bin.mk n) = size (binary n) := rfl
theorem len_fin {n : ℕ} (i : Fin n) : len i = 2*i.val+1 := rfl
theorem len_bool (b : Bool) : len b ≤ 3 := flag_size b
omit [∀ i, Width (A i)] [∀ i, Sized (A i)] in
theorem poly_congr {x y : ∀ i, A i} (h : Poly c x) (he : ∀ i, x i = y i) : Poly c y :=
  funext he ▸ h
end Lax610153Proofs

-- Lax610153Proofs.ListMachineParts
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength
variable {I : Type} {c : Ctx I} {A : I → Type} [∀ i, Data (A i)]
theorem poly_nil (c : Ctx I) : Poly c (fun i => ([] : List (A i))) :=
  poly_change (poly_z c) (fun _ _ rep => (show T.z = _ from rep).symm)
theorem poly_cons {a : ∀ i, A i} {l : ∀ i, List (A i)} (ha : Poly c a) (hl : Poly c l) :
    Poly c (fun i => a i :: l i) :=
  poly_change (poly_pair ha hl) (fun _ _ rep => rep)
theorem poly_uncons {a : ∀ i, A i} {l : ∀ i, List (A i)}
    (h : Poly c (fun i => a i :: l i)) : Poly c (fun i => (a i,l i)) :=
  poly_change h (fun _ _ rep => rep)
theorem poly_list_nonempty {l : ∀ i, List (A i)} (h : Poly c l) :
    Poly c (fun i => !(l i).isEmpty) := by
  classical
  obtain ⟨p, k, eval⟩ := h
  let tree (i : I) := (eval i).choose
  have compute : Poly c tree :=
    ⟨p,k,fun i => ⟨tree i,rfl,(eval i).choose_spec.2⟩⟩
  refine poly_congr (poly_tag compute) fun i => ?_
  have rep : seqCode (l i) (tree i) := (eval i).choose_spec.1
  cases eq : l i with
  | nil =>
    rw [eq] at rep
    change tree i = .z at rep
    simp [rep]
  | cons a rest =>
    rw [eq] at rep
    obtain ⟨x,y,_,_,fork⟩ := rep
    simp [fork]
theorem len_list_cons {A : Type} [Width A] (a : A) (l : List A) :
    len (a::l) = 1 + len a + len l := by
  change 1 + ((a::l).map fun x => 1 + len x).sum =
    1 + len a + (1 + (l.map fun x => 1 + len x).sum)
  simp only [List.map_cons, List.sum_cons]
  omega
theorem list_length_le_len {A : Type} [Width A] (l : List A) : l.length ≤ len l := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    rw [len_list_cons, List.length_cons]
    omega
theorem len_list_sublist {A : Type} [Width A] {l r : List A} (sub : List.Sublist l r) : len l ≤ len r := by
  induction sub with
  | slnil => exact le_rfl
  | cons a _ ih => rw [len_list_cons]; omega
  | cons_cons a _ ih => rw [len_list_cons, len_list_cons]; omega
end Lax610153Proofs

-- Lax610153Proofs.PolyLoop
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength
private structure LoopInput {I : Type} {A : I → Type} [∀ i, Data (A i)]
    (s : ∀ i, ℕ → A i) (n : I → ℕ) where
  index : I
  progress : ℕ
  within : progress ≤ n index
  tree : T
  represents : Rep (s index progress) tree
private theorem run_to_end {I : Type} {A : I → Type} [∀ i, Data (A i)]
    (s : ∀ i, ℕ → A i) (n fuel : I → ℕ) (tape : I → T) (body : Prog)
    (exec : ∀ i j, j ≤ n i → ∀ a : T, Rep (s i j) a →
      ∃ b, Rep (s i (min (j+1) (n i))) b ∧
        Eval body (.p (tape i) a) (.p (flag (decide (j < n i))) (.p (tape i) b)) (fuel i))
    (i : I) (j : ℕ) (within : j ≤ n i) (a : T) (valid : Rep (s i j) a) :
    ∃ b, Rep (s i (n i)) b ∧
      Eval (.loop body) (.p (tape i) a) (.p (tape i) b) ((n i-j+1)*(fuel i+1)) := by
  obtain ⟨next, rep, first⟩ := exec i j within a valid
  by_cases more : j < n i
  · have within' : j + 1 ≤ n i := more
    rw [min_eq_left within'] at rep
    have again : Eval body (.p (tape i) a) (.p (.p .z .z) (.p (tape i) next)) (fuel i) := by
      simpa [flag, more] using first
    obtain ⟨b, rb, rest⟩ := run_to_end s n fuel tape body exec i (j+1) within' next rep
    refine ⟨b, rb, (again.more rest).weaken (le_of_eq ?_)⟩
    calc
      fuel i + (n i-(j+1)+1)*(fuel i+1) + 1 =
          ((n i-(j+1)+1)+1)*(fuel i+1) := by
        conv => rhs; rw [Nat.add_mul, Nat.one_mul]
        omega
      _ = (n i-j+1)*(fuel i+1) := by congr 1; omega
  · have done : j = n i := by omega
    rw [min_eq_right (by omega : n i ≤ j+1)] at rep
    have last : Eval body (.p (tape i) a) (.p .z (.p (tape i) next)) (fuel i) := by
      simpa [flag, more] using first
    exact ⟨next, rep, last.stop |>.weaken (by rw [done]; simp)⟩
termination_by n i-j
decreasing_by omega
private theorem prepare_loop {I : Type} {c : Ctx I} {A : I → Type}
    [∀ i, Data (A i)] [∀ i, Width (A i)] [∀ i, Sized (A i)]
    (s : ∀ i, ℕ → A i) (n : I → ℕ) (init : Poly c (fun i => s i 0))
    (fits : ∃ k : ℕ, ∀ i j, j ≤ n i → len (s i j) ≤ c.base i ^ k)
    (step : ∀ {J : Type} {d : Ctx J} {r : J → I} {u : J → ℕ},
      Ext c d r → (∀ j, u j ≤ n (r j)) → Poly d (fun j => s (r j) (u j)) →
      Poly d (fun j => (decide (u j < n (r j)), s (r j) (min (u j + 1) (n (r j)))))) :
    ∃ (p : Prog) (startPower bodyPower : ℕ), ∀ i, ∃ y,
      Rep (s i (n i)) y ∧ Eval p (c.tape i) (.p (c.tape i) y)
        (c.base i ^ startPower + (n i+1)*(c.base i ^ bodyPower+1) + 1) := by
  obtain ⟨statePower, stateBound⟩ := fits
  let d : Ctx (LoopInput s n) := {
    base := fun q => c.base q.index
    tape := fun q => .p (c.tape q.index) q.tree
    two := fun q => c.two q.index
    fits := by
      obtain ⟨k, bound⟩ := bd_add (bd_add (bd_const c 1) c.fits) (bd_pow c statePower)
      refine ⟨k, fun q => ?_⟩
      have h := stateBound q.index q.progress q.within
      rw [← data_size q.represents] at h
      exact (Nat.add_le_add_left h (1 + size (c.tape q.index))).trans (bound q.index) }
  have read : Poly d (fun q => (c.tape q.index, s q.index q.progress)) := by
    refine poly_change (poly_tape d) (fun q t h => ?_)
    change d.tape q = t at h
    subst t
    exact ⟨_, _, rfl, q.represents, rfl⟩
  have previous := poly_fst read
  have extend : Ext c d LoopInput.index := ⟨fun _ => rfl, previous⟩
  have advance := step (u := LoopInput.progress) extend LoopInput.within (poly_snd read)
  have arrange := poly_pair (poly_fst advance) (poly_pair previous (poly_snd advance))
  obtain ⟨body, bodyPower, execute⟩ := arrange
  let fuel := fun i => c.base i ^ bodyPower
  have advanceEval : ∀ i j, j ≤ n i → ∀ a : T, Rep (s i j) a →
      ∃ b, Rep (s i (min (j+1) (n i))) b ∧
        Eval body (.p (c.tape i) a) (.p (flag (decide (j < n i))) (.p (c.tape i) b)) (fuel i) := by
    intro i j h a ha
    obtain ⟨_, ⟨f, _, hf, ⟨t, b, ht, hb, rfl⟩, rfl⟩, exec⟩ :=
      execute (⟨i, j, h, a, ha⟩ : LoopInput s n)
    change flag (decide (j < n i)) = f at hf
    change c.tape i = t at ht
    subst f t
    exact ⟨b, hb, exec⟩
  obtain ⟨start, startPower, startEval⟩ := poly_pair (poly_tape c) init
  refine ⟨.comp start (.loop body), startPower, bodyPower, fun i => ?_⟩
  obtain ⟨_, ⟨t, a, ht, ra, rfl⟩, fromStart⟩ := startEval i
  change c.tape i = t at ht
  subst t
  obtain ⟨b, rb, toEnd⟩ :=
    run_to_end s n fuel c.tape body advanceEval i 0 (Nat.zero_le _) a ra
  exact ⟨b, rb, fromStart.comp toEnd⟩
theorem poly_loop {I : Type} {c : Ctx I} {A : I → Type}
    [∀ i, Data (A i)] [∀ i, Width (A i)] [∀ i, Sized (A i)]
    (s : ∀ i, ℕ → A i) (n : I → ℕ) (init : Poly c (fun i => s i 0))
    (times : Bdd c.base n)
    (fits : ∃ k : ℕ, ∀ i j, j ≤ n i → len (s i j) ≤ c.base i ^ k)
    (step : ∀ {J : Type} {d : Ctx J} {r : J → I} {u : J → ℕ},
      Ext c d r → (∀ j, u j ≤ n (r j)) → Poly d (fun j => s (r j) (u j)) →
      Poly d (fun j => (decide (u j < n (r j)), s (r j) (min (u j + 1) (n (r j)))))) :
    Poly c (fun i => s i (n i)) := by
  obtain ⟨p, startPower, bodyPower, exec⟩ := prepare_loop s n init fits step
  have loopCost := bd_mul (bd_add times (bd_const c 1))
    (bd_add (bd_pow c bodyPower) (bd_const c 1))
  have result : Poly c (fun i => (c.tape i, s i (n i))) := by
    refine poly_make p
      (bd_add (bd_add (bd_pow c startPower) loopCost) (bd_const c 1)) (fun i => ?_)
    obtain ⟨y, ry, ey⟩ := exec i
    exact ⟨_, ⟨_, _, rfl, ry, rfl⟩, ey⟩
  exact poly_snd result
theorem scaled_snd {I : Type} {c : Ctx I} {A B : I → Type}
    [∀ i, Data (A i)] [∀ i, Data (B i)] {factor : I → ℕ} {z : ∀ i, A i × B i}
    (h : Scaled c factor z) (pos : ∀ i, 0 < factor i) :
    Scaled c factor (fun i => (z i).2) := by
  obtain ⟨p,k,exec⟩ := h
  obtain ⟨l,bound⟩ := bd_add (bd_mul (bd_const c 2) (bd_pow c k)) (bd_const c 2)
  refine ⟨.comp p .snd,l,fun i => ?_⟩
  obtain ⟨_, ⟨x,y,_,ry,rfl⟩,ev⟩ := exec i
  have output := eval_size ev
  simp only [size] at output
  refine ⟨y,ry,(ev.comp (.snd x y)).weaken ?_⟩
  calc
    factor i * c.base i ^ k + (size x + size y + 2) + 1 ≤
        factor i * (2 * c.base i ^ k) + 2 := by
      rw [Nat.mul_comm 2 (c.base i ^ k), ← Nat.mul_assoc, Nat.mul_two]
      omega
    _ ≤ factor i * (2 * c.base i ^ k) + factor i * 2 :=
      Nat.add_le_add_left (by have := pos i; omega) _
    _ = factor i * (2 * c.base i ^ k + 2) := (Nat.mul_add ..).symm
    _ ≤ factor i * c.base i ^ l := Nat.mul_le_mul_left _ (bound i)
theorem scaled_loop {I : Type} {c : Ctx I} {A : I → Type}
    [∀ i, Data (A i)] [∀ i, Width (A i)] [∀ i, Sized (A i)]
    (s : ∀ i, ℕ → A i) (n : I → ℕ) (init : Poly c (fun i => s i 0))
    (pos : ∀ i, 0 < n i)
    (fits : ∃ k : ℕ, ∀ i j, j ≤ n i → len (s i j) ≤ c.base i ^ k)
    (step : ∀ {J : Type} {d : Ctx J} {r : J → I} {u : J → ℕ},
      Ext c d r → (∀ j, u j ≤ n (r j)) → Poly d (fun j => s (r j) (u j)) →
      Poly d (fun j => (decide (u j < n (r j)), s (r j) (min (u j + 1) (n (r j)))))) :
    Scaled c n (fun i => s i (n i)) := by
  obtain ⟨p, startPower, bodyPower, exec⟩ := prepare_loop s n init fits step
  have loopCost := bd_mul (bd_const c 2) (bd_add (bd_pow c bodyPower) (bd_const c 1))
  obtain ⟨k, bound⟩ := bd_add (bd_add (bd_pow c startPower) loopCost) (bd_const c 1)
  have result : Scaled c n (fun i => (c.tape i, s i (n i))) := by
    refine ⟨p,k,fun i => ?_⟩
    obtain ⟨y,ry,ev⟩ := exec i
    refine ⟨_,⟨_,_,rfl,ry,rfl⟩,ev.weaken ?_⟩
    have positive := pos i
    calc
      c.base i ^ startPower + (n i+1)*(c.base i ^ bodyPower+1) + 1 ≤
          n i * c.base i ^ startPower + (n i*2)*(c.base i ^ bodyPower+1) + n i * 1 := by
        apply Nat.add_le_add
        · apply Nat.add_le_add
          · simpa using Nat.mul_le_mul_right (c.base i ^ startPower) (Nat.one_le_of_lt positive)
          · exact Nat.mul_le_mul_right _ (by omega)
        · simpa using Nat.one_le_of_lt positive
      _ = n i * (c.base i ^ startPower + 2*(c.base i ^ bodyPower+1) + 1) := by
        simp only [Nat.mul_add, Nat.mul_assoc]
      _ ≤ n i * c.base i ^ k := Nat.mul_le_mul_left _ (bound i)
  exact scaled_snd result pos
end Lax610153Proofs

-- Lax610153Proofs.ListMachine
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength
theorem poly_fold {I : Type} {c : Ctx I} {A B : I → Type}
    [∀ i, Data (A i)] [∀ i, Width (A i)] [∀ i, Sized (A i)]
    [∀ i, Data (B i)] [∀ i, Width (B i)] [∀ i, Sized (B i)]
    {l : ∀ i, List (A i)} {z : ∀ i, B i}
    (f : ∀ i, B i → A i → B i) (ls : Poly c l) (init : Poly c z)
    (fits : ∃ k : ℕ, ∀ i ys, List.IsPrefix ys (l i) →
      len (ys.foldl (f i) (z i)) ≤ c.base i ^ k)
    (step : ∀ {J : Type} {d : Ctx J} {r : J → I}
      {b : ∀ j, B (r j)} {a : ∀ j, A (r j)},
      Ext c d r → (∀ j, a j ∈ l (r j)) → Poly d b → Poly d a →
      Poly d (fun j => f (r j) (b j) (a j))) :
    Poly c (fun i => (l i).foldl (f i) (z i)) := by
  let n (i : I) := (l i).length
  let state (i : I) (u : ℕ) :=
    ((l i).drop u, ((l i).take u).foldl (f i) (z i))
  have lengthBound : Bdd c.base (fun i => len (l i)) := poly_len ls
  have times : Bdd c.base n := bd_mono lengthBound (fun i => list_length_le_len (l i))
  have initial : Poly c (fun i => state i 0) := by
    simpa [state] using poly_pair ls init
  have stateBound : ∃ k : ℕ, ∀ i u, u ≤ n i → len (state i u) ≤ c.base i ^ k := by
    obtain ⟨k,hk⟩ := fits
    obtain ⟨K,hK⟩ := bd_add (bd_add (bd_const c 1) lengthBound) (bd_pow c k)
    refine ⟨K,fun i u _ => ?_⟩
    change len ((l i).drop u, ((l i).take u).foldl (f i) (z i)) ≤ c.base i ^ K
    rw [len_pair]
    exact (Nat.add_le_add (Nat.add_le_add_left (len_list_sublist (List.drop_sublist u (l i))) 1)
      (hk i _ (List.take_prefix u (l i)))).trans (hK i)
  have run := poly_loop state n initial times stateBound ?_
  · exact poly_congr (poly_snd run) (fun i => by simp [state,n])
  · intro J d r u ext within current
    have suffix := poly_fst current
    have acc := poly_snd current
    have guard : Poly d (fun j => decide (u j < n (r j))) := by
      apply poly_congr (poly_list_nonempty suffix)
      intro j
      change (!((l (r j)).drop (u j)).isEmpty) = decide (u j < n (r j))
      by_cases active : u j < n (r j)
      · have nonempty : ((l (r j)).drop (u j)).isEmpty = false := by
          rw [List.drop_eq_getElem_cons active]
          rfl
        rw [nonempty, decide_eq_true active]
        rfl
      · have empty : (l (r j)).drop (u j) = [] :=
          List.drop_eq_nil_iff.mpr (Nat.le_of_not_gt active)
        simp [empty,active]
    refine poly_cases guard ?_ ?_
    · intro K e t ext' active
      let a (k : K) := (l (r (t k)))[u (t k)]'(active k)
      let tail (k : K) := (l (r (t k))).drop (u (t k)+1)
      have cons : Poly e (fun k => a k :: tail k) :=
        poly_congr (poly_pull suffix ext') (fun k => List.drop_eq_getElem_cons (active k))
      have split := poly_uncons cons
      have previous : Poly e (fun k => (state (r (t k)) (u (t k))).2) :=
        poly_pull (r := t) acc ext'
      have update := step (r := fun k => r (t k)) (a := a) (ext_trans ext ext')
        (fun k => List.getElem_mem (active k)) previous (poly_fst split)
      refine poly_congr (poly_pair (poly_bool e true) (poly_pair (poly_snd split) update)) ?_
      intro k
      have bound : u (t k)+1 ≤ n (r (t k)) := active k
      simp only [active k, decide_true, min_eq_left bound, state, tail]
      rw [List.take_succ_eq_append_getElem (active k), List.foldl_append]
      rfl
    · intro K e t ext' stop
      refine poly_congr (poly_pair (poly_bool e false) (poly_pull current ext')) ?_
      intro k
      have done : u (t k) = n (r (t k)) :=
        le_antisymm (within (t k)) (Nat.le_of_not_gt (stop k))
      have final : min (u (t k)+1) (n (r (t k))) = u (t k) := by omega
      simp only [stop k, decide_false, final]
end Lax610153Proofs

-- Lax610153Proofs.SetFold
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength
theorem poly_empty {I : Type} (c : Ctx I) (A : I → Type) [∀ i, Data (A i)] :
    Poly c (fun i => (∅ : Finset (A i))) := by
  refine poly_change (poly_nil (A := A) c) fun i t h => ?_
  exact ⟨[],List.nodup_nil,fun _ => by simp,h⟩
theorem poly_insert_new {I : Type} {c : Ctx I} {A : I → Type} [∀ i, Data (A i)]
    [∀ i, DecidableEq (A i)] {a : ∀ i, A i} {s : ∀ i, Finset (A i)}
    (x : Poly c a) (y : Poly c s) (ne : ∀ i, a i ∉ s i) :
    Poly c (fun i => insert (a i) (s i)) := by
  refine poly_change (poly_pair x y) ?_
  rintro i _ ⟨u,v,ha,⟨l,unique,members,code⟩,rfl⟩
  refine ⟨a i :: l,List.nodup_cons.mpr ⟨fun h => ne i ((members _).mp h),unique⟩,?_,
    ⟨u,v,ha,code,rfl⟩⟩
  intro b
  rw [List.mem_cons,Finset.mem_insert,members]
theorem poly_set_list {I : Type} {c : Ctx I} {A : I → Type} [∀ i, Data (A i)]
    {s : ∀ i, Finset (A i)} (h : Poly c s) :
    ∃ l : ∀ i, List (A i), Poly c l ∧ (∀ i, (l i).Nodup) ∧
      (∀ i a, a ∈ l i ↔ a ∈ s i) := by
  classical
  obtain ⟨p,k,run⟩ := h
  have read (i : I) : ∃ (l : List (A i)) (t : T), l.Nodup ∧
      (∀ a, a ∈ l ↔ a ∈ s i) ∧ seqCode l t ∧ Eval p (c.tape i) t (c.base i ^ k) := by
    obtain ⟨t,⟨l,nodup,items,code⟩,eval⟩ := run i
    exact ⟨l,t,nodup,items,code,eval⟩
  choose l t nodup items code eval using read
  exact ⟨l,⟨p,k,fun i => ⟨t i,code i,eval i⟩⟩,nodup,items⟩
theorem poly_fold_set {I : Type} {c : Ctx I} {A B : I → Type}
    [∀ i, Data (A i)] [∀ i, DecidableEq (A i)] [∀ i, Width (A i)] [∀ i, Sized (A i)]
    [∀ i, Data (B i)] [∀ i, Width (B i)] [∀ i, Sized (B i)]
    {s : ∀ i, Finset (A i)}
    (g : ∀ i, Finset (A i) → B i) (f : ∀ i, B i → A i → B i)
    (ls : Poly c s) (init : Poly c (fun i => g i ∅))
    (fits : ∃ k : ℕ, ∀ i u, u ⊆ s i → len (g i u) ≤ c.base i ^ k)
    (ins : ∀ i u a, u ⊆ s i → a ∈ s i → a ∉ u → g i (insert a u) = f i (g i u) a)
    (step : ∀ {J : Type} {d : Ctx J} {r : J → I}
      {b : ∀ j, B (r j)} {a : ∀ j, A (r j)},
      Ext c d r → (∀ j, a j ∈ s (r j)) → Poly d b → Poly d a →
      Poly d (fun j => f (r j) (b j) (a j))) :
    Poly c (fun i => g i (s i)) := by
  obtain ⟨l,poly,nodup,items⟩ := poly_set_list ls
  have invariant (i : I) (ys : List (A i)) (unique : ys.Nodup) (within : ∀ y ∈ ys, y ∈ s i) :
      ys.foldl (f i) (g i ∅) = g i ys.toFinset := by
    induction ys using List.reverseRecOn with
    | nil => rfl
    | append_singleton rest a ih =>
      have members : ∀ y ∈ rest, y ∈ s i :=
        fun y hy => within y (List.mem_append_left _ hy)
      have sub : rest.toFinset ⊆ s i := fun _ hy => members _ (List.mem_toFinset.mp hy)
      have ha : a ∈ s i := within a (List.mem_append_right _ (by simp))
      have ne : a ∉ rest.toFinset := by
        intro old
        exact (List.nodup_append'.mp unique).2.2 (List.mem_toFinset.mp old) (by simp)
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (List.nodup_append'.mp unique).1 members, List.toFinset_append,
        show ([a] : List (A i)).toFinset = {a} by simp, Finset.union_singleton, ins i _ _ sub ha ne]
  have length_fit : ∃ k : ℕ, ∀ i ys, List.IsPrefix ys (l i) →
      len (ys.foldl (f i) (g i ∅)) ≤ c.base i ^ k := by
    obtain ⟨k, bound⟩ := fits
    refine ⟨k,fun i ys pref => ?_⟩
    have fromSet : ∀ y ∈ ys, y ∈ s i := fun y hy => (items i y).mp (pref.sublist.subset hy)
    rw [invariant i ys (pref.sublist.nodup (nodup i)) fromSet]
    exact bound i _ (fun _ hy => fromSet _ (List.mem_toFinset.mp hy))
  have folded := poly_fold f poly init length_fit
    (fun ext h => step ext (fun j => (items _ _).mp (h j)))
  refine poly_congr folded fun i => ?_
  rw [invariant i (l i) (nodup i) (fun y => (items i y).mp)]
  congr 1
  ext a
  exact List.mem_toFinset.trans (items i a)
end Lax610153Proofs

-- Lax610153Proofs.PolyCounter
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing
open Lax610153.CodeLength
variable {I : Type} {c : Ctx I} {n : I → ℕ}
theorem poly_ne_zero (h : Poly c n) : Poly c (fun i => decide (n i ≠ 0)) := by
  have p : Poly c (fun i => unary (n i)) := poly_change h (fun _ _ r => r)
  refine poly_congr (poly_tag p) (fun i => ?_)
  cases n i <;> simp [unary]
theorem poly_pred (h : Poly c n) : Poly c (fun i => n i - 1) := by
  refine poly_cases (poly_ne_zero h) ?_ ?_
  · intro J d r e ne
    have p : Poly d (fun j => (T.z,n (r j)-1)) := by
      refine poly_change (poly_pull h e) (fun j t code => ?_)
      change unary (n (r j)) = t at code
      have hj := ne j
      cases e0 : n (r j) with
      | zero => exact (hj e0).elim
      | succ m =>
        exact ⟨.z,unary m,rfl,rfl,by rw [← code,e0,unary]⟩
    exact poly_snd p
  · intro J d r _ he
    exact poly_congr (poly_const d 0) (fun j => by have := he j; omega)
end Lax610153Proofs

-- Lax610153Proofs.PolyIter
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing
open Lax610153.CodeLength
variable {I : Type} {c : Ctx I} {A : I → Type} [∀ i, Data (A i)]
    [∀ i, Width (A i)] [∀ i, Sized (A i)]
theorem poly_iter (s : ∀ i, ℕ → A i) {n : I → ℕ}
    (pn : Poly c n) (init : Poly c (fun i => s i 0))
    (fits : ∃ k : ℕ, ∀ i j, j ≤ n i → len (s i j) ≤ c.base i ^ k)
    (step : ∀ {J : Type} {d : Ctx J} {r : J → I} {u : J → ℕ},
      Ext c d r → (∀ j, u j < n (r j)) → Poly d u →
      Poly d (fun j => s (r j) (u j)) →
      Poly d (fun j => s (r j) (u j + 1))) :
    Poly c (fun i => s i (n i)) := by
  let w := fun i j => (n i-j,j,s i j)
  have start : Poly c (fun i => w i 0) := poly_pair pn (poly_pair (poly_const c 0) init)
  have times := poly_nat_bound pn
  have small : ∃ k : ℕ, ∀ i j, j ≤ n i → len (w i j) ≤ c.base i ^ k := by
    obtain ⟨l,h⟩ := fits
    obtain ⟨k,hk⟩ := bd_add (bd_add (bd_mul (bd_const c 2) times) (bd_pow c l)) (bd_const c 4)
    refine ⟨k, fun i j hj => le_trans ?_ (hk i)⟩
    dsimp only [w]
    rw [len_pair,len_pair,len_nat,len_nat]
    have := h i j hj
    omega
  suffices last : Poly c (fun i => w i (n i)) from poly_snd (poly_snd last)
  refine poly_loop w n start times small ?_
  intro J d r u e range data
  have left := poly_fst data
  have idx : Poly d u := poly_fst (poly_snd data)
  have val := poly_snd (poly_snd data)
  refine poly_cases (poly_ne_zero left) ?_ ?_
  · intro K z a f guard
    have lt (v : K) : u (a v) < n (r (a v)) := by
      have q : n (r (a v))-u (a v) ≠ 0 := guard v
      omega
    have index := poly_pull idx f
    have update := step (u := fun v => u (a v)) (ext_trans e f) lt index (poly_pull val f)
    refine poly_congr (poly_pair (poly_bool z true) (poly_pair (poly_pred (poly_pull left f))
      (poly_pair (poly_next index) update))) (fun v => ?_)
    simp only [w,lt v,decide_true,min_eq_left (Nat.succ_le_of_lt (lt v)),Nat.sub_sub]
  · intro K z a f guard
    refine poly_congr (poly_pair (poly_bool z false) (poly_pull data f)) (fun v => ?_)
    have q : ¬n (r (a v))-u (a v) ≠ 0 := guard v
    have eq : u (a v) = n (r (a v)) := by have := range (a v); omega
    simp [eq]
end Lax610153Proofs

-- Lax610153Proofs.PolyNat
namespace Lax610153Proofs
open Lax610153.Computing Lax610153.CodeLength
variable {I : Type} {c : Ctx I} {m n : I → ℕ}
private theorem nat_iter (s : I → ℕ → ℕ) (count : Poly c n)
    (init : Poly c (fun i => s i 0)) {b : I → ℕ} (bound : Bdd c.base b)
    (bounded : ∀ i j, j ≤ n i → s i j ≤ b i)
    (step : ∀ {J : Type} {d : Ctx J} {r : J → I} {u : J → ℕ},
      Ext c d r → Poly d (fun j => s (r j) (u j)) → Poly d (fun j => s (r j) (u j + 1))) :
    Poly c (fun i => s i (n i)) := by
  refine poly_iter s count init ?_ (fun e _ _ old => step e old)
  obtain ⟨k,hk⟩ := bd_add (bd_mul (bd_const c 2) bound) (bd_const c 1)
  refine ⟨k,fun i j range => ?_⟩
  rw [len_nat]
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (bounded i j range)) 1).trans (hk i)
theorem poly_add (h : Poly c m) (k : Poly c n) : Poly c (fun i => m i + n i) := by
  refine nat_iter (fun i j => m i+j) k h (bd_add (poly_nat_bound h) (poly_nat_bound k))
    (fun i j hj => Nat.add_le_add_left hj (m i)) ?_
  intro J d r u ext curr
  exact poly_next curr
theorem poly_sub (h : Poly c m) (k : Poly c n) : Poly c (fun i => m i - n i) := by
  refine nat_iter (fun i j => m i-j) k (poly_congr h (fun i => (Nat.sub_zero (m i)).symm))
    (poly_nat_bound h) (fun i j _ => Nat.sub_le (m i) j) ?_
  intro J d r u ext curr
  exact poly_congr (poly_pred curr) (fun j => Nat.sub_sub (m (r j)) (u j) 1)
theorem poly_mul (h : Poly c m) (k : Poly c n) : Poly c (fun i => m i * n i) := by
  refine nat_iter (fun i j => m i*j) k (poly_congr (poly_const c 0) (fun i => (Nat.mul_zero (m i)).symm))
    (bd_mul (poly_nat_bound h) (poly_nat_bound k)) (fun i j hj => Nat.mul_le_mul_left (m i) hj) ?_
  intro J d r u ext curr
  exact poly_congr (poly_add curr (poly_pull h ext)) (fun j => (Nat.mul_succ (m (r j)) (u j)).symm)
theorem poly_lt (h : Poly c m) (k : Poly c n) : Poly c (fun i => decide (m i < n i)) := by
  refine poly_congr (poly_ne_zero (poly_sub k h)) (fun i => ?_)
  by_cases lt : m i < n i
  · have nz : n i - m i ≠ 0 := by omega
    simp [lt,nz]
  · have zero : n i - m i = 0 := by omega
    simp [lt,zero]
theorem poly_le (h : Poly c m) (k : Poly c n) : Poly c (fun i => decide (m i ≤ n i)) := by
  refine poly_congr (poly_not (poly_lt k h)) (fun i => ?_)
  simp only [Nat.not_lt]
theorem poly_eq (h : Poly c m) (k : Poly c n) : Poly c (fun i => decide (m i = n i)) := by
  refine poly_congr (poly_and (poly_le h k) (poly_le k h)) (fun i => ?_)
  have same : (m i ≤ n i ∧ n i ≤ m i) ↔ m i = n i :=
    ⟨fun ⟨a,b⟩ => Nat.le_antisymm a b, fun eq => ⟨eq.le,eq.ge⟩⟩
  simp only [same]
theorem poly_min (h : Poly c m) (k : Poly c n) : Poly c (fun i => min (m i) (n i)) := by
  apply poly_congr (poly_if (poly_le h k) h k)
  intro i
  by_cases le : m i ≤ n i
  · rw [if_pos le,min_eq_left le]
  · rw [if_neg le,min_eq_right (Nat.le_of_not_ge le)]
end Lax610153Proofs

-- Lax610153Proofs.TestCore
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing
variable {I : Type} {c : Ctx I} {A B : I → Type}
  [∀ i, Data (A i)] [∀ i, Data (B i)] {J : Type} {d : Ctx J} {r : J → I}
theorem access_pull {f : ∀ i, A i → B i} (h : Access c f) (e : Ext c d r) :
    Access d (fun j => f (r j)) :=
  fun u a => h (ext_trans e u) a
theorem poly_decide {p q : I → Prop} [∀ i, Decidable (p i)] [∀ i, Decidable (q i)]
    (h : Poly c (fun i => decide (p i))) (g : ∀ i, p i ↔ q i) :
    Poly c (fun i => decide (q i)) := by
  refine poly_congr h fun i => ?_
  exact decide_eq_decide.mpr (g i)
variable [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)]
theorem tests_pull (h : TestsEq c A) (e : Ext c d r) :
    TestsEq d (fun j => A (r j)) :=
  fun u a b => h (ext_trans e u) a b
theorem tests_pair (a : TestsEq c A) (b : TestsEq c B) :
    TestsEq c (fun i => A i × B i) := by
  intro K z s x y u l h
  exact poly_decide (poly_and (a u (poly_fst l) (poly_fst h))
    (b u (poly_snd l) (poly_snd h))) (fun _ => Prod.ext_iff.symm)
theorem tests_nat (c : Ctx I) : TestsEq c (fun _ => ℕ) :=
  fun _ => poly_eq
theorem tests_fin (c : Ctx I) (n : I → ℕ) : TestsEq c (fun i => Fin (n i)) := by
  intro K z s x y u l h
  exact poly_decide (poly_eq (poly_fin_val l) (poly_fin_val h)) (fun _ => Fin.ext_iff.symm)
end Lax610153Proofs

-- Lax610153Proofs.SetQueryPred
namespace Lax610153Proofs
open Lax610153.Computing Lax610153.CodeLength
variable {I : Type} {c : Ctx I} {A : I → Type} [∀ i, Data (A i)]
  {s : ∀ i, Finset (A i)}
theorem poly_nonempty (ls : Poly c s) : Poly c (fun i => decide ((s i).Nonempty)) := by
  obtain ⟨l,read,_,items⟩ := poly_set_list ls
  refine poly_congr (poly_list_nonempty read) fun i => ?_
  cases eq : l i with
  | nil =>
    have none : ¬ (s i).Nonempty := by
      rintro ⟨a,ha⟩
      simpa [eq] using (items i a).mpr ha
    simp [none]
  | cons a rest =>
    have found : (s i).Nonempty := ⟨a,(items i a).mp (by rw [eq]; exact List.mem_cons_self)⟩
    simp [found]
variable [∀ i, DecidableEq (A i)] [∀ i, Width (A i)] [∀ i, Sized (A i)]
theorem poly_all (p : ∀ i, A i → Prop) [∀ i, DecidablePred (p i)] (ls : Poly c s)
    (op : ∀ {J : Type} {d : Ctx J} {r : J → I} {a : ∀ j, A (r j)},
      Ext c d r → (∀ j, a j ∈ s (r j)) → Poly d a →
      Poly d (fun j => decide (p (r j) (a j)))) :
    Poly c (fun i => decide (∀ a ∈ s i, p i a)) := by
  refine poly_fold_set (B := fun _ => Bool) (fun i u => decide (∀ a ∈ u, p i a))
    (fun i b a => b && decide (p i a)) ls ?_ ?_ ?_ ?_
  · exact poly_congr (poly_bool c true) (fun _ => by simp)
  · refine ⟨2, fun i u _ => (len_bool _).trans ?_⟩
    exact (by decide : 3 ≤ (2:ℕ)^2).trans (Nat.pow_le_pow_left (c.two i) _)
  · intro i u a _ _ _
    by_cases yes : p i a <;> simp [yes]
  · intro J d r b a ext mem hb ha
    have guard : Poly d (fun j => decide (b j = true)) :=
      poly_congr hb (fun j => by cases b j <;> decide)
    refine poly_congr (poly_and guard (op ext mem ha)) (fun j => ?_)
    cases b j <;> simp
theorem poly_exists (p : ∀ i, A i → Prop) [∀ i, DecidablePred (p i)] (ls : Poly c s)
    (op : ∀ {J : Type} {d : Ctx J} {r : J → I} {a : ∀ j, A (r j)},
      Ext c d r → (∀ j, a j ∈ s (r j)) → Poly d a →
      Poly d (fun j => decide (p (r j) (a j)))) :
    Poly c (fun i => decide (∃ a ∈ s i, p i a)) := by
  have all := poly_all (fun i a => ¬ p i a) ls (fun e mem ha => poly_not (op e mem ha))
  exact poly_decide (poly_not all) (fun _ => by simp [not_forall])
end Lax610153Proofs

-- Lax610153Proofs.MemberBound
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength
theorem len_set_member {A : Type} [Width A] {a : A} {s : Finset A} (h : a ∈ s) :
    len a ≤ len s := by
  change len a ≤ 1 + ∑ x ∈ s, (1 + len x)
  have term := Finset.single_le_sum (f := fun x => 1 + len x) (fun _ _ => Nat.zero_le _) h
  omega
theorem len_set_mono {A : Type} [Width A] {s t : Finset A} (h : s ⊆ t) :
    len s ≤ len t := by
  change 1 + (∑ x ∈ s, (1 + len x)) ≤ 1 + ∑ x ∈ t, (1 + len x)
  exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)) 1
theorem card_le_len {A : Type} [Width A] (s : Finset A) : s.card ≤ len s := by
  change s.card ≤ 1 + ∑ x ∈ s, (1 + len x)
  have h : (∑ _ ∈ s, (1 : ℕ)) ≤ ∑ x ∈ s, (1 + len x) :=
    Finset.sum_le_sum (fun _ _ => Nat.le_add_right _ _)
  rw [Finset.sum_const_nat (fun _ _ => rfl), Nat.mul_one] at h
  omega
theorem len_set_bound {A : Type} [Width A] {s : Finset A} {m : ℕ}
    (h : ∀ a ∈ s, len a ≤ m) : len s ≤ 1+s.card*(1+m) := by
  change 1 + (∑ x ∈ s, (1 + len x)) ≤ 1 + s.card * (1+m)
  have small : (∑ x ∈ s, (1 + len x)) ≤ ∑ _ ∈ s, (1 + m) :=
    Finset.sum_le_sum (fun x hx => Nat.add_le_add_left (h x hx) 1)
  rw [Finset.sum_const_nat (fun _ _ => rfl)] at small
  exact Nat.add_le_add_left small 1
theorem seq_member {A : Type} [Data A] {a : A} {l : List A} {t : T}
    (enc : seqCode l t) (mem : a ∈ l) : ∃ x, Rep a x := by
  induction l generalizing t with
  | nil => simp at mem
  | cons y ys ih =>
    obtain ⟨u,v,hu,hv,_⟩ := enc
    rcases List.mem_cons.mp mem with rfl | h
    · exact ⟨u,hu⟩
    · exact ih hv h
variable {I : Type} {c : Ctx I} {A B : I → Type}
  [∀ i, Data (A i)] [∀ i, Width (A i)] [∀ i, Sized (A i)]
  [∀ i, Data (B i)] [∀ i, Width (B i)] [∀ i, Sized (B i)]
  {s : ∀ i, Finset (A i)}
theorem poly_card_bound (ls : Poly c s) : Bdd c.base (fun i => (s i).card) :=
  bd_mono (poly_len ls) (fun i => card_le_len (s i))
theorem poly_member_bound (f : ∀ i, A i → B i) (ls : Poly c s)
    (op : ∀ {J : Type} {d : Ctx J} {r : J → I} {a : ∀ j, A (r j)},
      Ext c d r → (∀ j, a j ∈ s (r j)) → Poly d a → Poly d (fun j => f (r j) (a j))) :
    ∃ k : ℕ, ∀ i a, a ∈ s i → len (f i a) ≤ c.base i ^ k := by
  have repr : ∀ i a, a ∈ s i → ∃ x, Rep a x := by
    obtain ⟨_,_,runs⟩ := ls
    intro i a ha
    obtain ⟨_,⟨_,_,mem,enc⟩,_⟩ := runs i
    exact seq_member enc ((mem a).mpr ha)
  let J := Σ i, {a : A i // a ∈ s i}
  let enc (j : J) := Classical.choose (repr j.1 j.2.val j.2.property)
  have rc (j : J) : Rep j.2.val (enc j) := Classical.choose_spec (repr j.1 j.2.val j.2.property)
  let d : Ctx J := {
    base := fun j => c.base j.1
    tape := fun j => .p (c.tape j.1) (enc j)
    two := fun j => c.two j.1
    fits := by
      obtain ⟨k,bound⟩ := bd_add (bd_add (bd_const c 1) c.fits) (poly_len ls)
      refine ⟨k, fun j => ?_⟩
      have h := (data_size (rc j)).le.trans (len_set_member j.2.property)
      exact (Nat.add_le_add_left h (1 + size (c.tape j.1))).trans (bound j.1) }
  have read : Poly d (fun j => (c.tape j.1, j.2.val)) := by
    refine poly_change (poly_tape d) (fun j t h => ?_)
    change d.tape j = t at h
    subst t
    exact ⟨_,_,rfl,rc j,rfl⟩
  have extend : Ext c d (fun j => j.1) := ⟨fun _ => rfl,poly_fst read⟩
  obtain ⟨k,bound⟩ := poly_len (op extend (fun j => j.2.property) (poly_snd read))
  exact ⟨k, fun i a ha => bound ⟨i,⟨a,ha⟩⟩⟩
end Lax610153Proofs

-- Lax610153Proofs.SetQuery
namespace Lax610153Proofs
open Lax610153.Computing Lax610153.CodeLength
variable {I : Type} {c : Ctx I} {A : I → Type}
  [∀ i, Data (A i)] [∀ i, DecidableEq (A i)] [∀ i, Width (A i)] [∀ i, Sized (A i)]
  {a : ∀ i, A i} {s t : ∀ i, Finset (A i)}
theorem poly_mem (eq : TestsEq c A) (x : Poly c a) (ls : Poly c s) :
    Poly c (fun i => decide (a i ∈ s i)) := by
  refine poly_decide (poly_exists (fun i b => a i = b) ls
    (fun ext _ hy => eq ext (poly_pull x ext) hy)) ?_
  intro i
  exact ⟨fun ⟨_,hb,rfl⟩ => hb, fun ha => ⟨_,ha,rfl⟩⟩
theorem poly_subset (eq : TestsEq c A) (ls : Poly c s) (lt : Poly c t) :
    Poly c (fun i => decide (s i ⊆ t i)) := by
  exact poly_decide (poly_all (fun i a => a ∈ t i) ls
    (fun ext _ ha => poly_mem (tests_pull eq ext) ha (poly_pull lt ext))) (fun _ => Iff.rfl)
theorem poly_ssubset (eq : TestsEq c A) (ls : Poly c s) (lt : Poly c t) :
    Poly c (fun i => decide (s i ⊂ t i)) :=
  poly_decide (poly_and (poly_subset eq ls lt) (poly_not (poly_subset eq lt ls)))
    (fun _ => lt_iff_le_not_ge.symm)
theorem poly_disjoint (eq : TestsEq c A) (ls : Poly c s) (lt : Poly c t) :
    Poly c (fun i => decide (Disjoint (s i) (t i))) := by
  exact poly_decide (poly_all (fun i a => a ∉ t i) ls
    (fun ext _ ha => poly_not (poly_mem (tests_pull eq ext) ha (poly_pull lt ext))))
    (fun _ => Finset.disjoint_left.symm)
theorem tests_set (eq : TestsEq c A) : TestsEq c (fun i => Finset (A i)) := by
  intro J d r x y ext hx hy
  have tests : TestsEq d (fun j => A (r j)) := tests_pull eq ext
  exact poly_decide (poly_and (poly_subset tests hx hy) (poly_subset tests hy hx))
    (fun _ => le_antisymm_iff.symm)
theorem poly_insert (eq : TestsEq c A) (x : Poly c a) (ls : Poly c s) :
    Poly c (fun i => insert (a i) (s i)) := by
  refine poly_cases (poly_mem eq x ls) ?_ ?_
  · intro J d r ext present
    exact poly_congr (poly_pull ls ext) (fun j => (Finset.insert_eq_of_mem (present j)).symm)
  · intro J d r ext absent
    exact poly_insert_new (poly_pull x ext) (poly_pull ls ext) absent
end Lax610153Proofs

-- Lax610153Proofs.SetRange
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength
variable {I : Type} {c : Ctx I} {n : I → ℕ}
theorem poly_range (h : Poly c n) : Poly c (fun i => Finset.range (n i)) := by
  have count := poly_nat_bound h
  have bound := bd_add (bd_const c 1)
    (bd_mul count (bd_add (bd_mul (bd_const c 2) count) (bd_const c 2)))
  refine poly_iter (fun _ j => Finset.range j) h (poly_empty c (fun _ => ℕ)) ?_ ?_
  · obtain ⟨k,hk⟩ := bound
    refine ⟨k, fun i j hj => ?_⟩
    have fits : ∀ a ∈ Finset.range j, len a ≤ 2*n i+1 := by
      intro a ha
      rw [Finset.mem_range] at ha
      rw [len_nat]
      omega
    apply (len_set_bound fits).trans
    rw [Finset.card_range]
    exact (Nat.add_le_add_left (Nat.mul_le_mul hj (by omega)) 1).trans (hk i)
  · intro J d r u _ _ index old
    have fresh (j : J) : u j ∉ Finset.range (u j) := by simp
    refine poly_congr (poly_insert_new index old fresh) (fun j => ?_)
    ext a
    simp only [Finset.mem_insert, Finset.mem_range]
    omega
private theorem map_code {U V : Type} [Data U] [Data V] {l : List U} {t : T} {f : U → V}
    (enc : seqCode l t) (encode : ∀ x ∈ l, ∀ a, Rep x a → Rep (f x) a) :
    seqCode (l.map f) t := by
  induction l generalizing t with
  | nil => exact enc
  | cons x xs ih =>
    obtain ⟨a,b,ra,rb,rfl⟩ := enc
    exact ⟨a,b,encode x (by simp) a ra,ih rb (fun y hy => encode y (by simp [hy])),rfl⟩
theorem poly_univ (h : Poly c n) :
    Poly c (fun i => (Finset.univ : Finset (Fin (n i)))) := by
  refine poly_change (poly_range h) ?_
  rintro i t ⟨l,nodup,items,enc⟩
  by_cases empty : n i = 0
  · have nil : l = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      have lt := Finset.mem_range.mp ((items a).mp ha)
      omega
    subst l
    refine ⟨[], List.nodup_nil, ?_, enc⟩
    intro a
    have ha := a.isLt
    omega
  · let cast (a : ℕ) : Fin (n i) :=
      if ha : a < n i then ⟨a,ha⟩ else ⟨0,Nat.pos_of_ne_zero empty⟩
    have lt (a : ℕ) (ha : a ∈ l) := Finset.mem_range.mp ((items a).mp ha)
    have value (a : ℕ) (ha : a ∈ l) : (cast a).val = a := by simp [cast,lt a ha]
    refine ⟨l.map cast, List.Nodup.map_on ?_ nodup, ?_, map_code enc ?_⟩
    · intro x hx y hy eq
      simpa only [value x hx,value y hy] using congrArg Fin.val eq
    · intro a
      simp only [Finset.mem_univ, iff_true]
      have ha : a.val ∈ l := (items a.val).mpr (Finset.mem_range.mpr a.isLt)
      exact List.mem_map.mpr ⟨a.val,ha,Fin.ext (value a.val ha)⟩
    · intro a ha x hx
      change unary (cast a).val = x
      rw [value a ha]
      exact hx
variable {A : I → Type} [∀ i, Data (A i)] [∀ i, Width (A i)] [∀ i, Sized (A i)]
  {s : ∀ i, Finset (A i)}
theorem poly_card (h : Poly c s) : Poly c (fun i => (s i).card) := by
  classical
  refine poly_fold_set (fun _ u => u.card) (fun _ b _ => b+1) h
    (poly_const c 0) ?_ ?_ (fun _ _ b _ => poly_next b)
  · obtain ⟨k,hk⟩ := bd_add (bd_mul (bd_const c 2) (poly_card_bound h)) (bd_const c 1)
    refine ⟨k, fun i u sub => ?_⟩
    rw [len_nat]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Finset.card_le_card sub)) 1).trans (hk i)
  · intro i u a _ _ fresh
    exact Finset.card_insert_of_notMem fresh
theorem poly_sum (f : ∀ i, A i → ℕ) (ls : Poly c s)
    (op : ∀ {J : Type} {d : Ctx J} {r : J → I} {a : ∀ j, A (r j)},
      Ext c d r → (∀ j, a j ∈ s (r j)) → Poly d a → Poly d (fun j => f (r j) (a j))) :
    Poly c (fun i => ∑ a ∈ s i, f i a) := by
  classical
  obtain ⟨m,hm⟩ := poly_member_bound f ls op
  have sumBound := bd_mul (poly_card_bound ls) (bd_pow c m)
  refine poly_fold_set (fun i u => ∑ a ∈ u, f i a) (fun i b a => b+f i a) ls
    (poly_congr (poly_const c 0) (fun _ => Finset.sum_empty.symm)) ?_ ?_
    (fun ext mem b a => poly_add b (op ext mem a))
  · obtain ⟨k,hk⟩ := bd_add (bd_mul (bd_const c 2) sumBound) (bd_const c 1)
    refine ⟨k, fun i u sub => ?_⟩
    have total : (∑ a ∈ u, f i a) ≤ (s i).card * c.base i ^ m := calc
      _ ≤ ∑ _ ∈ u, c.base i ^ m := Finset.sum_le_sum (fun a ha => by
        have small := hm i a (sub ha)
        rw [len_nat] at small
        omega)
      _ = u.card * c.base i ^ m := Finset.sum_const_nat (fun _ _ => rfl)
      _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_card sub)
    rw [len_nat]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 total) 1).trans (hk i)
  · intro i u a _ _ fresh
    rw [Finset.sum_insert fresh,Nat.add_comm]
private def minCode (s : Finset ℕ) : ℕ :=
  if h : s.Nonempty then s.min' h + 1 else 0
theorem poly_minimum {s : I → Finset ℕ} (ls : Poly c s) (h : ∀ i, (s i).Nonempty) :
    Poly c (fun i => (s i).min' (h i)) := by
  have fold : Poly c (fun i => minCode (s i)) := by
    refine poly_fold_set (fun _ u => minCode u)
      (fun _ old a => if old ≠ 0 then min old (a+1) else a+1) ls
      (poly_congr (poly_const c 0) (fun _ => by simp [minCode])) ?_ ?_ ?_
    · obtain ⟨k, hk⟩ := bd_add (poly_len ls) (bd_const c 2)
      refine ⟨k, fun i u sub => ?_⟩
      by_cases nonempty : u.Nonempty
      · have mem := len_set_member (sub (Finset.min'_mem u nonempty))
        simp only [minCode,dif_pos nonempty,len_nat] at *
        have bound := hk i
        omega
      · simp only [minCode,dif_neg nonempty,len_nat]
        exact (by omega : 2 * 0 + 1 ≤ len (s i) + 2).trans (hk i)
    · intro i u a _ _ _
      have nonempty : (insert a u).Nonempty := ⟨a,Finset.mem_insert_self a u⟩
      by_cases nu : u.Nonempty
      · simp only [minCode,dif_pos nonempty,dif_pos nu,Finset.min'_insert a u nu,
          Nat.add_one_ne_zero,ne_eq,not_false_eq_true,if_true]
        rw [Nat.succ_min_succ,min_comm]
      · have empty := Finset.not_nonempty_iff_eq_empty.mp nu
        subst u
        simp [minCode,Finset.min'_singleton]
    · intro J d r b a _ _ old curr
      have next := poly_next curr
      exact poly_if (poly_ne_zero old) (poly_min old next) next
  refine poly_congr (poly_pred fold) (fun i => ?_)
  simp [minCode,h i]
end Lax610153Proofs

-- Lax610153Proofs.SetOps
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing
open Lax610153.CodeLength
variable {I : Type} {c : Ctx I} {A B : I → Type}
  [∀ i, Data (A i)] [∀ i, Width (A i)] [∀ i, Sized (A i)]
  [∀ i, Data (B i)] [∀ i, Width (B i)] [∀ i, Sized (B i)]
open Finset
variable [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)]
  {s t : ∀ i, Finset (A i)}
omit [∀ i, Width (A i)] [∀ i, Sized (A i)] in
theorem poly_singleton {a : ∀ i, A i} (x : Poly c a) :
    Poly c (fun i => ({a i} : Finset (A i))) :=
  poly_change (poly_insert_new x (poly_empty c A) (by simp)) (by simp)
theorem len_union {U : Type} [Width U] [DecidableEq U] (s t : Finset U) :
    len (s ∪ t) ≤ len s + len t := by
  let w := fun a : U => 1 + len a
  change 1 + (∑ a ∈ s ∪ t, w a) ≤ 1 + (∑ a ∈ s, w a) + (1 + (∑ a ∈ t, w a))
  have := Finset.sum_union_inter (s₁:=s) (s₂:=t) (f:=w)
  omega
theorem poly_union (eq : TestsEq c A) (ls : Poly c s) (lt : Poly c t) :
    Poly c (fun i => s i ∪ t i) := by
  refine poly_fold_set (fun i u => u ∪ t i) (fun _ b a => insert a b) ls
    (by simpa using lt) ?_ (by intros; simp) ?_
  · obtain ⟨k,hk⟩ := bd_add (poly_len ls) (poly_len lt)
    exact ⟨k,fun i u h => (len_union u (t i)).trans
      ((Nat.add_le_add_right (len_set_mono h) _).trans (hk i))⟩
  · intro J d r b a e _ pb pa
    exact poly_insert (tests_pull eq e) pa pb
theorem poly_image (eq : TestsEq c B) (f : ∀ i, A i → B i) (ls : Poly c s)
    (op : ∀ {J : Type} {d : Ctx J} {r : J → I} {a : ∀ j, A (r j)},
      Ext c d r → (∀ j, a j ∈ s (r j)) → Poly d a → Poly d (fun j => f (r j) (a j))) :
    Poly c (fun i => (s i).image (f i)) := by
  refine poly_fold_set (fun i u => u.image (f i)) (fun i b a => insert (f i a) b)
    ls (by simpa using poly_empty c B) ?_ (by intros; simp) ?_
  · obtain ⟨k,hk⟩ := poly_member_bound f ls op
    obtain ⟨l,hl⟩ := bd_add (bd_const c 1)
      (bd_mul (poly_card_bound ls) (bd_add (bd_const c 1) (bd_pow c k)))
    refine ⟨l,fun i u h => le_trans ?_ (hl i)⟩
    refine (len_set_bound (m := c.base i ^ k) ?_).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _
        (card_image_le.trans (card_le_card h))) _)
    intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    exact hk i a (h ha)
  · intro J d r b a e ha pb pa
    exact poly_insert (tests_pull eq e) (op e ha pa) pb
theorem len_biUnion {U V : Type} [Width V] [DecidableEq V]
    (s : Finset U) (f : U → Finset V) {m : ℕ} (h : ∀ a ∈ s, len (f a) ≤ m) :
    len (s.biUnion f) ≤ 1+s.card*m := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [biUnion_empty,card_empty]
    change 1 + (∑ x ∈ (∅ : Finset V), (1 + len x)) ≤ _
    simp
  | @insert a s ha ih =>
    rw [biUnion_insert,card_insert_of_notMem ha, Nat.add_mul, one_mul]
    have p := ih (fun b hb => h b (mem_insert_of_mem hb))
    exact (len_union _ _).trans (by have := h a (mem_insert_self _ _); omega)
theorem poly_biUnion (eq : TestsEq c B) (f : ∀ i, A i → Finset (B i)) (ls : Poly c s)
    (op : ∀ {J : Type} {d : Ctx J} {r : J → I} {a : ∀ j, A (r j)},
      Ext c d r → (∀ j, a j ∈ s (r j)) → Poly d a → Poly d (fun j => f (r j) (a j))) :
    Poly c (fun i => (s i).biUnion (f i)) := by
  refine poly_fold_set (fun i u => u.biUnion (f i)) (fun i b a => f i a ∪ b)
    ls (by simpa using poly_empty c B) ?_ (by intros; simp) ?_
  · obtain ⟨k,hk⟩ := poly_member_bound f ls op
    obtain ⟨l,hl⟩ := bd_add (bd_const c 1) (bd_mul (poly_card_bound ls) (bd_pow c k))
    refine ⟨l,fun i u h => le_trans ?_ (hl i)⟩
    exact (len_biUnion u (f i) (fun a ha => hk i a (h ha))).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_card h)) _)
  · intro J d r b a e ha pb pa
    exact poly_union (tests_pull eq e) (op e ha pa) pb
theorem poly_filter (eq : TestsEq c A) (p : ∀ i, A i → Prop)
    [∀ i, DecidablePred (p i)] (ls : Poly c s)
    (op : ∀ {J : Type} {d : Ctx J} {r : J → I} {a : ∀ j, A (r j)},
      Ext c d r → (∀ j, a j ∈ s (r j)) → Poly d a →
        Poly d (fun j => decide (p (r j) (a j)))) :
    Poly c (fun i => (s i).filter (p i)) := by
  refine poly_fold_set (fun i u => u.filter (p i))
    (fun i b a => if p i a then insert a b else b)
    ls (by simpa using poly_empty c A) ?_ (by intros; simp [filter_insert]) ?_
  · obtain ⟨k,hk⟩ := poly_len ls
    exact ⟨k,fun i u h => (len_set_mono (Subset.trans (filter_subset (p i) u) h)).trans (hk i)⟩
  · intro J d r b a e ha pb pa
    exact poly_if (op e ha pa) (poly_insert (tests_pull eq e) pa pb) pb
theorem poly_product {v : ∀ i, Finset (B i)} (a : TestsEq c A) (b : TestsEq c B)
    (ls : Poly c s) (lt : Poly c v) :
    Poly c (fun i => (s i).product (v i)) := by
  have eq : TestsEq c (fun i => A i × B i) := tests_pair a b
  refine poly_congr (poly_biUnion eq (fun i x => (v i).image (fun y => (x,y))) ls
    ?_) (fun i => ?_)
  · intro J d r x e _ px
    refine poly_image (B:=fun j => A (r j) × B (r j)) (fun v l h => eq (ext_trans e v) l h) (fun j y => (x j,y)) (poly_pull lt e) ?_
    intro K z q y u _ py
    exact poly_pair (poly_pull px u) py
  · ext ⟨x,y⟩
    simp
end Lax610153Proofs
-- Lax610153Proofs.StackCompile
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.BitStacks
private theorem stack_push_main (b : Bool) (tail : List Bool) :
    Runs (.push .main b) (initial tail) (initial (b :: tail)) 1 := by
  simpa [initial, mkStackConfig] using Runs.push (initial tail) .main b
private theorem stack_pop_main (b : Bool) (tail : List Bool) :
    Runs (.pop .main) (initial (b :: tail)) (initial tail) 1 := by
  simpa [initial] using
    (Runs.pop (r := .main) (s := initial (b :: tail)) (b := b) (rest := tail) rfl)
private theorem stack_fork_bits (a b : T) (tail : List Bool) :
    bits (.p a b) ++ tail = true :: (bits a ++ (bits b ++ tail)) := by
  simp [bits, List.append_assoc]
private def StackSimulation (p : Prog) (x y : T) (t : ℕ) : Prop :=
  ∀ tail : List Bool, match p with
  | .loop f => ∃ u, u+1 ≤ 64*t ∧ Runs (loopScan (compile f))
      (initial (bits x ++ tail)) (initial (false :: (bits y ++ tail))) u
  | _ => ∃ u ≤ 64*t, Runs (compile p) (initial (bits x ++ tail)) (initial (bits y ++ tail)) u
private theorem stack_simulation_run {p : Prog} {x y : T} {t : ℕ}
    (sim : StackSimulation p x y t) (tail : List Bool) :
    ∃ u ≤ 64*t, Runs (compile p) (initial (bits x ++ tail)) (initial (bits y ++ tail)) u := by
  cases p with
  | loop f =>
    obtain ⟨u, bound, run⟩ := sim tail
    exact ⟨u+1, bound, .seq run (stack_pop_main false _)⟩
  | _ => exact sim tail
private theorem stack_simulation {p : Prog} {x y : T} {t : ℕ} (eval : Eval p x y t) :
    StackSimulation p x y t := by
  induction eval with
  | skip x =>
    intro tail
    exact ⟨0, Nat.zero_le _, .skip _⟩
  | zero x =>
    intro tail
    obtain ⟨u, bound, drop⟩ := stack_drop x tail
    exact ⟨u+1, by omega, .seq drop (stack_push_main false tail)⟩
  | fst a b =>
    intro tail
    obtain ⟨u, hu, swap⟩ := stack_swap a b tail
    obtain ⟨v, hv, drop⟩ := stack_drop b (bits a ++ tail)
    have pop := stack_pop_main true (bits a ++ (bits b ++ tail))
    have run := Runs.seq pop (Runs.seq swap drop)
    simp only [stack_fork_bits, compile]
    exact ⟨1+(u+v), by omega, run⟩
  | snd a b =>
    intro tail
    obtain ⟨u, hu, drop⟩ := stack_drop a (bits b ++ tail)
    have pop := stack_pop_main true (bits a ++ (bits b ++ tail))
    simp only [stack_fork_bits, compile]
    exact ⟨1+u, by omega, .seq pop drop⟩
  | @comp f g x y out i j evalF evalG simF simG =>
    intro tail
    obtain ⟨u, hu, runF⟩ := stack_simulation_run simF tail
    obtain ⟨v, hv, runG⟩ := stack_simulation_run simG tail
    exact ⟨u+v, by omega, .seq runF runG⟩
  | @pair f g x a b i j evalF evalG simF simG =>
    intro tail
    obtain ⟨u, hu, copy⟩ := stack_copy x tail
    obtain ⟨v, hv, runF⟩ := stack_simulation_run simF (bits x ++ tail)
    obtain ⟨w, hw, swapAX⟩ := stack_swap a x tail
    obtain ⟨z, hz, runG⟩ := stack_simulation_run simG (bits a ++ tail)
    obtain ⟨q, hq, swapBA⟩ := stack_swap b a tail
    have finish := stack_push_main true (bits a ++ (bits b ++ tail))
    simp only [stack_fork_bits, compile]
    exact ⟨u+(v+(w+(z+(q+1)))), by omega,
      .seq copy (.seq runF (.seq swapAX (.seq runG (.seq swapBA finish))))⟩
  | @yes c y n x a b out i j evalC evalY simC simY =>
    intro tail
    obtain ⟨u, hu, copy⟩ := stack_copy x tail
    obtain ⟨v, hv, runC⟩ := stack_simulation_run simC (bits x ++ tail)
    obtain ⟨w, hw, drop⟩ := stack_drop (.p a b) (bits x ++ tail)
    obtain ⟨z, hz, runY⟩ := stack_simulation_run simY tail
    have check : Test.topTrue.check (initial (bits (.p a b) ++ (bits x ++ tail)) .main) = true := rfl
    exact ⟨u+(v+(w+z+1)), by omega,
      .seq copy (.seq runC (.yes check (.seq drop runY)))⟩
  | @no c y n x out i j evalC evalN simC simN =>
    intro tail
    obtain ⟨u, hu, copy⟩ := stack_copy x tail
    obtain ⟨v, hv, runC⟩ := stack_simulation_run simC (bits x ++ tail)
    obtain ⟨w, hw, drop⟩ := stack_drop .z (bits x ++ tail)
    obtain ⟨z, hz, runN⟩ := stack_simulation_run simN tail
    have check : Test.topTrue.check (initial (bits .z ++ (bits x ++ tail)) .main) = false := rfl
    exact ⟨u+(v+(w+z+1)), by omega,
      .seq copy (.seq runC (.no check (.seq drop runN)))⟩
  | @stop f x out i evalF simF =>
    intro tail
    obtain ⟨u, hu, runF⟩ := stack_simulation_run simF tail
    have body : Runs (loopBody (compile f)) (initial (bits x ++ tail))
        (initial (false :: (bits out ++ tail))) (u+1) :=
      .seq runF (stack_pop_main true (false :: (bits out ++ tail)))
    exact ⟨u+1+1, by omega, .stop body rfl⟩
  | @more f x y out i j evalF evalLoop simF simLoop =>
    intro tail
    obtain ⟨u, hu, runF⟩ := stack_simulation_run simF tail
    obtain ⟨v, hv, runLoop⟩ := simLoop tail
    have body : Runs (loopBody (compile f)) (initial (bits x ++ tail))
        (initial (true :: false :: false :: (bits y ++ tail))) (u+1) :=
      .seq runF (stack_pop_main true (true :: false :: false :: (bits y ++ tail)))
    have stripFlag : Runs trueFlag (initial (true :: false :: false :: (bits y ++ tail)))
        (initial (bits y ++ tail)) 3 :=
      .seq (stack_pop_main true _) (.seq (stack_pop_main false _) (stack_pop_main false _))
    exact ⟨(u+1)+3+v+1, by omega, .more body rfl stripFlag runLoop⟩
  | @weaken p x y i j eval le ih =>
    intro tail
    cases p with
    | loop f =>
      obtain ⟨u, hu, run⟩ := ih tail
      exact ⟨u, by omega, run⟩
    | _ =>
      obtain ⟨u, hu, run⟩ := stack_simulation_run ih tail
      exact ⟨u, by omega, run⟩
theorem stack_compile_prefix {p : Prog} {x y : T} {t : ℕ} (eval : Eval p x y t)
    (tail : List Bool) :
    ∃ u ≤ 64*t, Runs (compile p) (initial (bits x ++ tail)) (initial (bits y ++ tail)) u :=
  stack_simulation_run (stack_simulation eval) tail
theorem stack_compile {p : Prog} {x y : T} {t : ℕ} (eval : Eval p x y t) :
    ∃ u ≤ 64*t, Runs (compile p) (initial (bits x)) (initial (bits y)) u := by
  simpa only [List.append_nil] using stack_compile_prefix eval []
end Lax610153Proofs
namespace RectMachine
open Lax610153.BitStacks
abbrev Word := List Bool
inductive Op (L : Type) where
 | push (r : Stack) (b : Bool) (n : L)
 | pop (r : Stack) (n : L)
 | test (r : Stack) (t : Test) (y n : L)

variable {L U : Type}
def Op.map (e : L → U) : Op L → Op U
 | .push r b n => .push r b (e n)
 | .pop r n => .pop r (e n)
 | .test r t y n => .test r t (e y) (e n)

def Op.act (s : Config) : Op L → L × Config
 | .push r b n => (n, s.set r (b :: s r))
 | .pop r n => (n, s.set r (s r).tail)
 | .test r t y n => (if t.check (s r) then y else n, s)

inductive Flow (f : L → Op L) : Code → L → L → Prop
 | skip (j) : Flow f .skip j j
 | push {j r b k} : f j = .push r b k → Flow f (.push r b) j k
 | pop {j r k} : f j = .pop r k → Flow f (.pop r) j k
 | seq {j k l p q} : Flow f p j k → Flow f q k l → Flow f (.seq p q) j l
 | branch {j k l o r t p q} : f j = .test r t k l → Flow f p k o → Flow f q l o →
      Flow f (.branch r t p q) j o
 | loop {j k l o r t p q} : f k = .test r t l o → Flow f p j k → Flow f q l j →
      Flow f (.iterate p r t q) j o

structure Block (p : Code) where
  A : Type
  [fin : Fintype A]
  start : Option A
  body : A → Op (Option A)
  ok : ∀ {L : Type} (f : L → Op L) (e : A → L) (z : L),
    (∀ i, f (e i) = (body i).map (fun j => (j.map e).getD z)) →
    Flow f p ((start.map e).getD z) z

def link (e : L → U) (z : U) (i : Option L) := (i.map e).getD z

theorem map_link {V : Type} (x : Op (Option L)) (e : L → U) (z : Option U)
    (g : U → V) (v : V) :
    (x.map (link (some ∘ e) z)).map (link g v) =
      x.map (link (g ∘ e) (link g v z)) := by
  have h (i) : link g v (link (some ∘ e) z i) = link (g ∘ e) (link g v z) i := by
    cases i <;> rfl
  cases x <;> simp only [Op.map,h]

theorem link_link {V : Type} (i : Option L) (e : L → U) (z : Option U)
    (g : U → V) (v : V) :
    link g v (link (some ∘ e) z i) = link (g ∘ e) (link g v z) i := by
  cases i <;> rfl

def block : (p : Code) → Block p
 | .skip => ⟨Empty, none, Empty.elim, fun _ _ z _ => .skip z⟩
 | .push r b => ⟨Unit, some (), fun _ => .push r b none,
     fun _ _ _ h => .push (h ())⟩
 | .pop r => ⟨Unit,some (),fun _ => .pop r none,fun _ _ _ h => .pop (h ())⟩
 | .seq p q =>
   let a := block p
   let b := block q
   letI := a.fin
   letI := b.fin
   let k : Option (a.A ⊕ b.A) := b.start.map Sum.inr
   ⟨a.A ⊕ b.A, link (some ∘ Sum.inl) k a.start,
     Sum.elim (fun i => (a.body i).map (link (some ∘ Sum.inl) k))
              (fun i => (b.body i).map (link (some ∘ Sum.inr) none)), by
       intro D f e z h
       change Flow _ _ (link e z _) _
       rw [link_link]
       apply Flow.seq (k := link e z k)
       · apply a.ok
         intro i
         exact (h (.inl i)).trans (map_link _ Sum.inl k e z)
       · have eq : link e z k = link (e ∘ Sum.inr) z b.start := by
           unfold k
           cases b.start <;> rfl
         rw [eq]
         apply b.ok
         intro i
         exact (h (.inr i)).trans (map_link _ Sum.inr none e z)⟩
 | .branch r t p q =>
   let a := block p
   let b := block q
   letI := a.fin
   letI := b.fin
   let u : a.A → Unit ⊕ a.A ⊕ b.A := Sum.inr ∘ Sum.inl
   let v : b.A → Unit ⊕ a.A ⊕ b.A := Sum.inr ∘ Sum.inr
   ⟨Unit ⊕ a.A ⊕ b.A, some (.inl ()),
     Sum.elim (fun _ => .test r t (link (some ∘ u) none a.start) (link (some ∘ v) none b.start))
       (Sum.elim (fun i => (a.body i).map (link (some ∘ u) none))
                 (fun i => (b.body i).map (link (some ∘ v) none))), by
       intro D f e z h
       have hz := h (.inl ())
       change f _ = Op.test _ _ (link e z (link (some ∘ u) none a.start))
         (link e z (link (some ∘ v) none b.start)) at hz
       rw [link_link,link_link] at hz
       exact .branch hz (a.ok f (e ∘ u) z fun i => (h (u i)).trans (map_link _ u none e z))
         (b.ok f (e ∘ v) z fun i => (h (v i)).trans (map_link _ v none e z))⟩
 | .iterate p r t q =>
   let a := block p
   let b := block q
   letI := a.fin
   letI := b.fin
   let u : a.A → Unit ⊕ a.A ⊕ b.A := Sum.inr ∘ Sum.inl
   let v : b.A → Unit ⊕ a.A ⊕ b.A := Sum.inr ∘ Sum.inr
   let k : Option (Unit ⊕ a.A ⊕ b.A) := some (.inl ())
   let l := link (some ∘ u) k a.start
   ⟨Unit ⊕ a.A ⊕ b.A, l,
     Sum.elim (fun _ => .test r t (link (some ∘ v) l b.start) none)
       (Sum.elim (fun i => (a.body i).map (link (some ∘ u) k))
                 (fun i => (b.body i).map (link (some ∘ v) l))), by
       intro D f e z h
       have hz := h (.inl ())
       change f _ = Op.test _ _ (link e z (link (some ∘ v) l b.start)) z at hz
       rw [link_link] at hz
       have hp : Flow f p (link e z l) (e (.inl ())) := by
         unfold l
         rw [link_link]
         exact a.ok f (e ∘ u) (link e z k) fun i => (h (u i)).trans (map_link _ u k e z)
       exact .loop hz hp (b.ok f (e ∘ v) (link e z l) fun i => (h (v i)).trans (map_link _ v l e z))⟩

def advance (f : L → Op L) (s : L × Config) := (f s.1).act s.2

theorem path {p : Code} {s v : Config} {n : ℕ} (h : Runs p s v n)
    (f : L → Op L) {a b : L} (g : Flow f p a b) :
    (advance f)^[n] (a,s) = (b,v) := by
  induction h generalizing a b with
  | skip => cases g; rfl
  | push => cases g with | push e => simp [advance,e,Op.act]
  | pop h => cases g with | pop e => simp [advance,e,Op.act,h]
  | seq _ _ i j =>
    cases g with | seq hp hq => rw [add_comm,Function.iterate_add_apply,i hp,j hq]
  | yes t _ i =>
    cases g with | branch e hp _ =>
      rw [Function.iterate_succ_apply]
      simpa [advance,e,Op.act,t] using i hp
  | no t _ i =>
    cases g with | branch e _ hq =>
      rw [Function.iterate_succ_apply]
      simpa [advance,e,Op.act,t] using i hq
  | stop _ t i =>
    cases g with | loop e hp _ =>
      rw [Function.iterate_succ_apply',i hp]
      simp [advance,e,Op.act,t]
  | @more p q r t s mid step out i j k _ test _ _ x y z =>
    have gg := g
    cases g with | loop e hp hq =>
      rw [show i+j+k+1=k+(j+1)+i by omega,Function.iterate_add_apply,x hp,
        Function.iterate_add_apply,Function.iterate_succ_apply]
      rename_i i₁ i₂
      have m : advance f (i₁,mid) = (i₂,mid) := by
        simp [advance,e,Op.act,test]
      rw [m,y hq,z gg]
end RectMachine
namespace RectMachine
open Lax610153.BitStacks Turing

def actN {A : Type} (f : A → Op (Option A)) : Option A → Op (Option A)
 | none => .test .main .nonempty none none
 | some a => f a

variable {A B : Type}

theorem done (f : A → Op (Option A)) (s : Config) :
 advance (actN f) (none,s) = (none,s) := by simp [advance,actN,Op.act]

theorem traceBlock {p : Code} (b : Block p) {s u : Config} {t : ℕ} (h : Runs p s u t) :
 (advance (actN b.body))^[t] (b.start,s) = (none,u) := by
 have he : (fun i : Option b.A => (i.map some).getD none) = id := by funext i;cases i <;> rfl
 have hf := b.ok (actN b.body) some none (by
   intro i
   rw [he]
   simp only [actN]
   cases b.body i <;> rfl)
 rw [show (b.start.map some).getD none = b.start from congrFun he b.start] at hf
 exact path h _ hf
end RectMachine
open OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs
open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength Lax610153Proofs
namespace Bridge
open RectMachine Lax610153.BitStacks Turing

instance {A : Type} [Data A] : Data (Option A) := ⟨fun a => Rep a.toList⟩
instance {A : Type} [Width A] : Width (Option A) := ⟨fun a => len a.toList⟩
instance {A : Type} [Data A] [Width A] [Sized A] : Sized (Option A) :=
  ⟨fun a _ h => data_size (a:=a.toList) h⟩

abbrev Token := Option Bool
abbrev Raw := List Alphabet
def pack : Alphabet → Token
 | .bit b => some b
 | _ => none
def unpack : Token → Alphabet
 | some b => .bit b
 | none => .comma
def cell : Token → T
 | none => .z
 | some b => .p (flag b) .z
def stream : List Token → T
 | [] => .z
 | x::l => .p (cell x) (stream l)
theorem enc (l : List Token) : Rep l (stream l) := by
 induction l with
 | nil => rfl
 | cons a l ih =>
   refine ⟨_,_,?_,ih,rfl⟩
   cases a with
   | none => rfl
   | some b => exact ⟨_,_,rfl,rfl,rfl⟩
theorem unique {l : List Token} {t : T} (h : Rep l t) : t = stream l := by
 induction l generalizing t with
 | nil => exact h
 | cons a l ih =>
   obtain ⟨u,v,hu,hv,rfl⟩ := h
   rw [ih hv,stream]
   cases a with
   | none => rw [show u = .z from hu];rfl
   | some b =>
     obtain ⟨x,y,hx,hy,rfl⟩ := hu
     rw [show y = .z from hy,← show flag b = x from hx];rfl

abbrev K := Option Stack
abbrev G : K → Type
 | none => Alphabet
 | some _ => Bool
abbrev Tape := ∀ k, List (G k)
def tape (x : Raw) (s : Config) : Tape
 | none => x
 | some r => s r
@[simp] theorem wr (x : Raw) (s : Config) (r : Stack) (w : Word) :
 Function.update (tape x s) (some r) w = tape x (s.set r w) := by
 funext k
 rcases k with _|(_|_|_|_) <;> cases r <;> rfl
@[simp] theorem wr0 (x : Raw) (s : Config) (y : Raw) :
 Function.update (tape x s) none y = tape y s := by
 funext k;cases k <;> rfl
@[simp] theorem mainSet (x y : Word) : (initial x).set .main y = initial y := by
 funext r;cases r <;> rfl
@[simp] theorem rd (x : Raw) (s : Config) (r : Stack) : tape x s (some r) = s r := rfl
@[simp] theorem rd0 (x : Raw) (s : Config) : tape x s none = x := rfl
@[simp] theorem ri (v : Word) : initial v .main = v := rfl

abbrev Ctrl (A : Type) := Option (Option A ⊕ Bool)
abbrev St (A : Type) := TM2.Stmt G (Ctrl A) (Option Alphabet)
abbrev Cfg (A : Type) := TM2.Cfg G (Ctrl A) (Option Alphabet)
variable {A : Type}

def readL : Ctrl A := some (.inr false)
def emitL : Ctrl A := some (.inr true)
def execL (l : Option A) : Ctrl A := some (.inl l)
def jump (l : Ctrl A) : St A := .load (fun _ => none) (.goto fun _ => l)
def put (b : Bool) (s : St A) : St A := .push (some .main) (fun _ => b) s
def getB (s : St A) : St A := .pop (some .main) (fun _ b => b.map Computability.Γ'.bit) s
def dropB (s : St A) : St A := .pop (some .main) (fun v _ => v) s
def getT : Option Alphabet → Bool
 | some (.bit true) => true
 | _ => false
def instr : Op (Option A) → St A
 | .push r b n => .push (some r) (fun _ => b) (jump (execL n))
 | .pop r n => .pop (some r) (fun _ _ => none) (jump (execL n))
 | .test r t y n => .peek (some r) (fun _ x => x.map Computability.Γ'.bit)
    (.branch (fun x => t.check ((x.bind pack).toList)) (jump (execL y)) (jump (execL n)))
structure Device (A : Type) where
 entry : Option A
 body : A → Op (Option A)
def run (d : Device A) : Ctrl A → St A
 | none => put false (jump readL)
 | some (.inl none) => jump emitL
 | some (.inl (some a)) => instr (d.body a)
 | some (.inr false) =>
   .pop none (fun _ x => x) (.branch Option.isSome
     (.branch (fun x => (x.bind pack).isSome)
       (.branch getT (put false (put false (put false (put true (put true (put true (jump readL)))))))
                     (put false (put false (put true (put true (jump readL))))))
       (put false (put true (jump readL))))
     (jump (execL d.entry)))
 | some (.inr true) =>
   getB (.branch getT
     (getB (.branch getT
      (getB (.branch getT
        (dropB (dropB (dropB (.push none (fun _ => .bit true) (jump emitL)))))
        (dropB (.push none (fun _ => .bit false) (jump emitL)))))
      (.push none (fun _ => .comma) (jump emitL))))
     (.load (fun _ => none) .halt))
def tick (d : Device A) (x : Option (Cfg A)) := x.bind (TM2.step (run d))
def st (l : Ctrl A) (x : Raw) (s : Config) : Option (Cfg A) :=
 some ⟨some l,none,tape x s⟩
def stop (x : Raw) : Option (Cfg A) := some ⟨none,none,tape x (initial [])⟩

theorem shift (d : Device A) (x : Raw) (l : List Token) :
 (tick d)^[x.length + 1] (st readL x (initial (bits (stream l)))) =
 st (execL d.entry) [] (initial (bits (stream ((x.map pack).reverse ++ l)))) := by
 induction x generalizing l with
 | nil =>
   simp [tick,st,TM2.step,run,TM2.stepAux,readL,jump]
 | cons a x ih =>
   rw [List.length_cons,Function.iterate_succ_apply,List.map_cons,List.reverse_cons,
     List.append_assoc,List.singleton_append]
   suffices e : tick d (st readL (a::x) (initial (bits (stream l)))) =
       st readL x (initial (bits (stream (pack a::l)))) by rw [e,ih]
   rcases a with _|(_|_)|_|_|_
   all_goals simp [tick,st,TM2.step,run,put,getT,jump,readL,TM2.stepAux,pack,stream,cell,bits,flag]


theorem emit (d : Device A) (x : Raw) (l : List Token) :
 (tick d)^[l.length+1] (st emitL x (initial (bits (stream l)))) =
 stop (l.reverse.map unpack ++ x) := by
 induction l generalizing x with
 | nil =>
   simp [tick,st,TM2.step,run,getB,getT,emitL,TM2.stepAux,stream,bits,stop]
 | cons a l ih =>
   rw [List.length_cons,Function.iterate_succ_apply,List.reverse_cons,List.map_append,
     List.append_assoc,List.map_singleton,List.singleton_append]
   suffices e : tick d (st emitL x (initial (bits (stream (a::l))))) =
       st emitL (unpack a :: x) (initial (bits (stream l))) by rw [e,ih]
   rcases a with _|(_|_)
   all_goals simp [tick,st,TM2.step,run,dropB,getB,getT,jump,emitL,TM2.stepAux,
      unpack,stream,cell,bits,flag]

theorem ins (s : Config) (o : Op (Option A)) :
 some (TM2.stepAux (instr o) none (tape [] s)) =
    st (execL (o.act s).1) [] (o.act s).2 := by
 cases o with
 | push => simp [st,instr,jump,Op.act,TM2.stepAux]
 | pop => simp [st,instr,jump,Op.act,TM2.stepAux]
 | test r t y n =>
   simp only [st,instr,jump,rd,TM2.stepAux,Op.act]
   cases h : s r with
   | nil => rfl
   | cons b bs => cases t <;> cases b <;> rfl

theorem sim (d : Device A) (v : Option A × Config) (n : ℕ) (l : Option A) (s : Config)
 (h : (advance (actN d.body))^[n] v = (l,s)) :
 ∃ j ≤ n, (tick d)^[j] (st (execL v.1) [] v.2) = st (execL l) [] s := by
 induction n generalizing v with
 | zero => change v = _ at h;subst v;exact ⟨0,le_rfl,rfl⟩
 | succ n ih =>
   rw [Function.iterate_succ_apply] at h
   rcases v with ⟨_|a,u⟩
   · rw [done] at h
     obtain ⟨j,hj,eq⟩ := ih _ h
     exact ⟨j,by omega,eq⟩
   · obtain ⟨j,hj,eq⟩ := ih _ h
     refine ⟨j+1,by omega,?_⟩
     rw [Function.iterate_succ_apply]
     change (tick d)^[j] (some (TM2.stepAux (instr (d.body a)) none (tape [] u))) = _
     rw [ins];exact eq

instance : Fintype Stack := ⟨{.main,.left,.right,.count},by intro r;cases r <;> simp⟩

def machine [Fintype A] (d : Device A) : FinTM2 where
 K := K
 k₀ := none
 k₁ := none
 Γ := G
 Λ := Ctrl A
 main := none
 σ := Option Alphabet
 initialState := none
 Γk₀Fin := inferInstanceAs (Fintype Alphabet)
 m := run d

def input (x : Raw) := stream (x.map pack).reverse
theorem stream_bound (l : List Token) : size (stream l) ≤ 6*l.length+1 := by
 induction l with
 | nil => exact Nat.le_refl 1
 | cons a l ih =>
   have e : size (cell a) ≤ 5 := by rcases a with _ | (_|_) <;> decide
   rw [stream,size,List.length_cons];omega
def context {I : Type} (x : I → Raw) : Ctx I where
 base i := (x i).length + 2
 tape i := input (x i)
 two _ := by omega
 fits := by
   refine ⟨4,fun i => (stream_bound _).trans ?_⟩
   simp only [List.length_reverse,List.length_map]
   nlinarith [Nat.zero_le ((x i).length^3),Nat.zero_le ((x i).length^4)]

theorem run_ok {p : Prog} (b : Block (compile p)) (x : Raw) (l : List Token)
 (n : ℕ) (h : Eval p (input x) (stream l) n) :
 let d : Device b.A := ⟨b.start,b.body⟩
 ∃ k ≤ 65*n+x.length+4, (tick d)^[k] (st none x (initial [])) = stop (l.reverse.map unpack) := by
 intro d
 obtain ⟨u,hu,r⟩ := stack_compile h
 obtain ⟨j,hj,simu⟩ := sim d _ _ _ _ (traceBlock b r)
 have le := (list_length_le_len l).trans ((data_size (enc l)).symm.le.trans (eval_size h))
 refine ⟨(l.length+1)+1+j+(x.length+1)+1,by omega,?_⟩
 rw [Function.iterate_succ_apply,Function.iterate_add_apply]
 have init : tick d (st none x (initial [])) = st readL x (initial (bits (stream []))) := by
   simp [tick,st,TM2.step,run,put,jump,TM2.stepAux,readL,stream,bits]
 rw [init,shift,List.append_nil,Function.iterate_add_apply]
 change (tick d)^[l.length+1+1] ((tick d)^[j] (st (execL b.start) [] (initial (bits (input x))))) = _
 rw [show (tick d)^[j] (st (execL b.start) [] (initial (bits (input x)))) =
      st (execL none) [] (initial (bits (stream l))) from simu,Function.iterate_succ_apply]
 have out : tick d (st (execL none) [] (initial (bits (stream l)))) =
    st emitL [] (initial (bits (stream l))) := rfl
 rw [out,emit,List.append_nil]

open Polynomial in
theorem implement {I B : Type} {x : I → Raw} {y : B → Raw} {f : I → B}
 (l : I → List Token) (correct : ∀ i, (l i).reverse.map unpack = y (f i))
 (h : Poly (context x) l) : Nonempty (TM2ComputableInPolyTime x y f) := by
 obtain ⟨p,k,h⟩ := h
 let b := block (compile p)
 let _ := b.fin
 let d : Device b.A := ⟨b.start,b.body⟩
 let P : Polynomial ℕ := C 65*(X+C 2)^k+X+C 4
 have hx (i : I) : ∃ j ≤ P.eval (x i).length,
     (tick d)^[j] (st none (x i) (initial [])) = stop (y (f i)) := by
   obtain ⟨t,ht,ev⟩ := h i
   rw [unique ht] at ev
   rw [← correct i]
   simp only [P,eval_add,eval_mul,eval_C,eval_pow,eval_X]
   exact run_ok b _ _ _ ev
 refine ⟨{ tm := machine d
           inputAlphabet := Equiv.refl Alphabet
           outputAlphabet := Equiv.refl Alphabet
           time := P
           outputsFun := fun i => ?_ }⟩
 let j := (hx i).choose
 have hh := (hx i).choose_spec
 refine ⟨⟨j,?_⟩,hh.1⟩
 change (tick d)^[j] (some (initList (machine d) (List.map id (x i)))) =
       some (haltList (machine d) (List.map id (y (f i))))
 erw [List.map_id,List.map_id]
 have ein : some (initList (machine d) (x i)) = st none (x i) (initial []) := by
   apply congrArg some
   apply congrArg (TM2.Cfg.mk _ _)
   funext k;rcases k with _|k;rfl;cases k <;> rfl
 have eout : some (haltList (machine d) (y (f i))) = (stop (y (f i)) : Option (Cfg b.A)) := by
   apply congrArg some
   apply congrArg (TM2.Cfg.mk _ _)
   funext k;rcases k with _|k;rfl;cases k <;> rfl
 erw [ein,eout]
 exact hh.2
end Bridge
open OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs
open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength Lax610153Proofs
open Bridge
namespace Fast
abbrev P {I A : Type} [Data A] (c : Ctx I) (x : I → A) := Poly c x
variable {I J : Type} {c : Ctx I} {d : Ctx J} {r : J → I}
variable {A B : Type} [Data A] [Data B]
variable {l : I → List A} {a : I → A} {o : I → Option A}

lemma eqP {v w : I → A} (h : P c v) (e : ∀ i, v i = w i) : P c w := poly_congr h e
lemma pull {v : I → A} (h : P c v) (e : Ext c d r) : P d (fun j => v (r j)) := poly_pull h e
lemma nilP (c : Ctx I) (A : Type) [Data A] : P c (fun _ => ([] : List A)) := poly_nil c
lemma consP (x : P c a) (xs : P c l) : P c (fun i => a i :: l i) := poly_cons x xs
lemma singletonP (x : P c a) : P c (fun i => [a i]) := consP x (nilP _ _)
lemma toListP (h : P c o) : P c (fun i => (o i).toList) := poly_change h (fun _ _ q => q)
lemma noneP (c : Ctx I) (A : Type) [Data A] : P c (fun _ => (none : Option A)) :=
 poly_change (nilP c A) (fun _ _ q => q)
lemma someP (h : P c a) : P c (fun i => some (a i)) :=
 poly_change (singletonP h) (fun _ _ q => q)
lemma isSomeP (h : P c o) : P c (fun i => (o i).isSome) :=
 eqP (poly_list_nonempty (toListP h)) (fun i => by cases o i <;> rfl)

lemma boolP {x : I → Bool} (h : P c x) : P c (fun i => decide (x i = true)) :=
 eqP h (fun i => by cases x i <;> rfl)
lemma notP {x : I → Bool} (h : P c x) : P c (fun i => !x i) :=
 eqP (poly_not (boolP h)) (fun i => by cases x i <;> rfl)
lemma branchP {x : I → Bool} {v w : I → A} (h : P c x) (g : P c v) (k : P c w) :
 P c (fun i => if x i then v i else w i) := poly_if (boolP h) g k

lemma optCases {v : I → B} (h : P c o)
 (no : ∀ {J : Type} {d : Ctx J} {r : J → I}, Ext c d r → (∀ j, o (r j) = none) →
   P d (fun j => v (r j)))
 (yes : ∀ {J : Type} {d : Ctx J} {r : J → I} {x : J → A}, Ext c d r →
   (∀ j, o (r j) = some (x j)) → P d x → P d (fun j => v (r j))) : P c v := by
 refine poly_cases (boolP (isSomeP h)) ?_ ?_
 · intro J d r e g
   let x (j : J) := (o (r j)).get (g j)
   have eq (j : J) : o (r j) = some (x j) := (Option.some_get _).symm
   have k : P d (fun j => [x j]) := eqP (pull (toListP h) e) (fun j => by rw [eq];rfl)
   exact yes e eq (poly_fst (poly_uncons (l:=fun _ => []) k))
 · intro J d r e g
   exact no e (fun j => by simpa using g j)

lemma mapOpt (f : I → A → B) (h : P c o)
 (op : ∀ {J : Type} {d : Ctx J} {r : J → I} {x : J → A}, Ext c d r →
    P d x → P d (fun j => f (r j) (x j))) :
 P c (fun i => (o i).map (f i)) := by
 refine optCases h ?_ ?_
 · intro J d r e g;exact eqP (noneP d B) (fun j => by rw [g];rfl)
 · intro J d r x e g a;exact eqP (someP (op e a)) (fun j => by rw [g];rfl)
lemma defaultP (h : P c o) (z : P c a) : P c (fun i => (o i).getD (a i)) := by
 refine optCases h ?_ ?_
 · intro J d r e g;exact eqP (pull z e) (fun j => by rw [g];rfl)
 · intro J d r x e g a;exact eqP a (fun j => by rw [g];rfl)
variable [Width A] [Width B]
omit [Data A] in
lemma len_append (x y : List A) : len (x ++ y) + 1 = len x + len y := by
 induction x with
 | nil => simp only [List.nil_append,show len ([] : List A) = 1 from rfl];omega
 | cons a x ih => rw [List.cons_append,len_list_cons,len_list_cons];omega
omit [Data A] in
lemma len_rev (x : List A) : len x.reverse = len x := by
 induction x with
 | nil => rfl
 | cons a x ih =>
   rw [List.reverse_cons,len_list_cons]
   have := len_append x.reverse [a]
   rw [len_list_cons,show len ([] : List A) = 1 from rfl] at this
   omega
omit [Data A] in
lemma itemLen {x : A} {xs : List A} (h : x ∈ xs) : len x ≤ len xs := by
 have := len_list_sublist (List.singleton_sublist.mpr h)
 rw [len_list_cons] at this;omega
variable [Sized A] [Sized B]
lemma revP (h : P c l) : P c (fun i => (l i).reverse) := by
 have e (x : List A) : x.foldl (fun r a => a::r) [] = x.reverse := by
   suffices ∀ y : List A, x.foldl (fun r a => a::r) y = x.reverse ++ y by simp [this []]
   induction x with
   | nil => simp
   | cons a x ih => intro y;simp [ih]
 refine eqP (poly_fold (B:=fun _ => List A) (fun _ r a => a::r) h (nilP c A) ?_ ?_) (fun i => e _)
 · obtain ⟨k,hk⟩ := poly_len h
   refine ⟨k,fun i x hx => ?_⟩
   rw [e,len_rev]
   exact (len_list_sublist hx.sublist).trans (hk i)
 · intro J d r b a e ha hb x;exact consP x hb

lemma foldP (f : I → A → B → B) {z : I → B} (h : P c l) (u : P c z)
 (fit : ∃ k : ℕ, ∀ i xs, List.Sublist xs (l i) → len (xs.foldr (f i) (z i)) ≤ c.base i ^ k)
 (op : ∀ {J : Type} {d : Ctx J} {r : J → I} {a : J → A} {b : J → B},
   Ext c d r → (∀ j, a j ∈ l (r j)) → P d a → P d b →
    P d (fun j => f (r j) (a j) (b j))) :
 P c (fun i => (l i).foldr (f i) (z i)) := by
 refine eqP (poly_fold (B:=fun _ => B) (fun i b a => f i a b) (revP h) u ?_ ?_) ?_
 · obtain ⟨k,hk⟩ := fit
   refine ⟨k,fun i x hx => ?_⟩
   have hh := hx.sublist.reverse
   rw [List.reverse_reverse] at hh
   simpa [List.foldr_reverse,flip] using hk i x.reverse hh
 · intro J d r b a e ha hb x;exact op e (fun j => List.mem_reverse.mp (ha j)) x hb
 · intro i;simp [List.foldl_reverse]

lemma appendP {t : I → List A} (h : P c l) (g : P c t) : P c (fun i => l i ++ t i) := by
 refine eqP (foldP (fun _ a b => a::b) h g ?_ (fun _ _ x y => consP x y)) (fun _ => by simp)
 obtain ⟨k,hk⟩ := bd_add (poly_len h) (poly_len g)
 refine ⟨k,fun i x hx => le_trans ?_ (hk i)⟩
 simp
 have := len_append x (t i)
 have := len_list_sublist hx
 omega


def App (c : Ctx I) (f : I → A → B) :=
 ∀ {J : Type} {d : Ctx J} {r : J → I} {x : J → A}, Ext c d r →
    P d x → P d (fun j => f (r j) (x j))
lemma appBound {f : I → A → B} (op : App c f) {m : I → ℕ} (hm : Bdd c.base m) :
 ∃ k : ℕ, ∀ i a, (∃ t, Rep a t) → len a ≤ m i → len (f i a) ≤ c.base i ^ k := by
 let J := Σ i, {v : A × T // Rep v.1 v.2 ∧ len v.1 ≤ m i}
 let d : Ctx J := {
    base := fun j => c.base j.1
    tape := fun j => .p (c.tape j.1) j.2.val.2
    two := fun j => c.two j.1
    fits := by
      obtain ⟨k,bound⟩ := bd_add (bd_add (bd_const c 1) c.fits) hm
      refine ⟨k, fun j => ?_⟩
      have h := (data_size j.2.property.1).le.trans j.2.property.2
      exact (Nat.add_le_add_left h (1 + size (c.tape j.1))).trans (bound j.1) }
 have read : P d (fun j => (c.tape j.1, j.2.val.1)) := by
    refine poly_change (poly_tape d) (fun j t h => ?_)
    change d.tape j = t at h
    subst t
    exact ⟨_,_,rfl,j.2.property.1,rfl⟩
 have extend : Ext c d (fun j => j.1) := ⟨fun _ => rfl,poly_fst read⟩
 obtain ⟨k,bound⟩ := poly_len (op extend (poly_snd read))
 refine ⟨k,?_⟩
 rintro i a ⟨t,ht⟩ ha
 exact bound ⟨i,⟨(a,t),ht,ha⟩⟩

omit [Data A] [Width A] [Sized A] [Data B] [Sized B] in
lemma len_flat (f : A → List B) (x : List A) (n : ℕ)
 (h : ∀ a ∈ x, len (f a) ≤ n) : len (x.flatMap f) ≤ x.length*n+1 := by
 induction x with
 | nil => simp;exact Nat.le_refl _
 | cons a x ih =>
   rw [List.flatMap_cons,List.length_cons,Nat.add_mul,one_mul]
   have := len_append (f a) (x.flatMap f)
   have := h a List.mem_cons_self
   have := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
   omega
omit [Data A] [Sized A] in
lemma len_list (x : List A) (n : ℕ) (h : ∀ a ∈ x, len a ≤ n) :
 len x ≤ x.length*(1+n)+1 := by
 induction x with
 | nil => simp;exact Nat.le_refl _
 | cons a x ih =>
   rw [len_list_cons,List.length_cons,Nat.add_mul,one_mul]
   have := h a List.mem_cons_self
   have := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
   omega
lemma lsBound (h : P c l) {f : I → A → B} (op : App c f) :
 ∃ k : ℕ, ∀ i a, a ∈ l i → len (f i a) ≤ c.base i ^ k := by
 obtain ⟨k,hk⟩ := appBound op (poly_len h)
 obtain ⟨p,b,r⟩ := h
 refine ⟨k,fun i a ha => ?_⟩
 obtain ⟨t,ht,_⟩ := r i
 exact hk i a (seq_member (l:=l i) ht ha) (itemLen ha)
lemma flatP (f : I → A → List B) (h : P c l) (op : App c f) :
 P c (fun i => (l i).flatMap (f i)) := by
 have e (i : I) (x : List A) : x.foldr (fun a b => f i a ++ b) [] = x.flatMap (f i) := by
   induction x <;> simp_all only [List.foldr_nil,List.flatMap_nil,List.foldr_cons,List.flatMap_cons]
 refine eqP (foldP (fun i a b => f i a ++ b) h (nilP c B) ?_ ?_) (fun i => e i _)
 · obtain ⟨k,hk⟩ := lsBound h op
   obtain ⟨u,hu⟩ := bd_add (bd_mul (poly_len h) (bd_pow c k)) (bd_const c 1)
   refine ⟨u,fun i x hx => ?_⟩
   rw [e]
   exact (len_flat _ _ _ (fun a ha => hk i a (hx.subset ha))).trans
     ((Nat.add_le_add_right (Nat.mul_le_mul_right _ (hx.length_le.trans (list_length_le_len _))) 1).trans (hu i))
 · intro J d r a b s _ x y;exact appendP (op s x) y
lemma mapP (f : I → A → B) (h : P c l) (op : App c f) :
 P c (fun i => (l i).map (f i)) := by
 refine eqP (flatP (fun i a => [f i a]) h (fun e x => singletonP (op e x))) ?_
 intro i;induction l i <;> simp_all only [List.flatMap_nil,List.map_nil,List.flatMap_cons,
   List.map_cons,List.singleton_append]
lemma filterP (f : I → A → Bool) (h : P c l) (op : App c f) :
 P c (fun i => (l i).filter (f i)) := by
 refine eqP (flatP (fun i a => if f i a then [a] else []) h
    (fun e x => branchP (op e x) (singletonP x) (nilP _ _))) ?_
 intro i;induction l i with
 | nil => rfl
 | cons a x ih => cases e : f i a <;> simp [ih,e]
lemma filterMapP (f : I → A → Option B) (h : P c l) (op : App c f) :
 P c (fun i => (l i).filterMap (f i)) := by
 refine eqP (flatP (fun i a => (f i a).toList) h (fun e x => toListP (op e x))) ?_
 intro i;induction l i with
 | nil => rfl
 | cons a x ih => cases e : f i a <;> simp [ih,e]

omit [Width A] [Sized A] [Width B] [Sized B] in
lemma listCases {v : I → B} (h : P c l)
 (no : ∀ {J : Type} {d : Ctx J} {r : J → I}, Ext c d r → (∀ j, l (r j) = []) →
   P d (fun j => v (r j)))
 (yes : ∀ {J : Type} {d : Ctx J} {r : J → I} {x : J → A} {y : J → List A}, Ext c d r →
   (∀ j, l (r j) = x j :: y j) → P d x → P d y → P d (fun j => v (r j))) : P c v := by
 refine poly_cases (boolP (poly_list_nonempty h)) ?_ ?_
 · intro J d r e g
   have hh (j : J) : ∃ x y, l (r j) = x::y := by
     have := g j
     cases he : l (r j) <;> simp_all
   choose x y eq using hh
   have k := poly_uncons (a:=x) (l:=y) (eqP (pull h e) eq)
   exact yes e eq (poly_fst k) (poly_snd k)
 · intro J d r e g
   exact no e (fun j => by simpa using g j)

omit [Width A] [Sized A] in
lemma headP (h : P c l) : P c (fun i => (l i).head?) := by
 refine listCases h ?_ ?_
 · intro J d r e g;exact eqP (noneP d A) (fun j => by rw [g];rfl)
 · intro J d r x y e g a b;exact eqP (someP a) (fun j => by rw [g];rfl)
omit [Width A] [Sized A] in
lemma tailP (h : P c l) : P c (fun i => (l i).tail) := by
 refine listCases h ?_ ?_
 · intro J d r e g;exact eqP (nilP d A) (fun j => by rw [g];rfl)
 · intro J d r x y e g a b;exact eqP b (fun j => by rw [g];rfl)

lemma findP (f : I → A → Bool) (h : P c l) (op : App c f) :
 P c (fun i => (l i).find? (f i)) := by
 refine eqP (headP (filterP f h op)) ?_
 intro i;induction l i with
 | nil => rfl
 | cons a x ih => cases e : f i a <;> simp [List.find?,ih,e]

lemma anyP (f : I → A → Bool) (h : P c l) (op : App c f) :
 P c (fun i => (l i).any (f i)) := by
 refine eqP (isSomeP (findP f h op)) ?_
 intro i;induction l i with
 | nil => rfl
 | cons a x ih => cases e : f i a <;> simp [List.find?,ih,e]

lemma lengthP (h : P c l) : P c (fun i => (l i).length) := by
 have e (x : List A) : x.foldr (fun _ n : _ => n+1) (0:ℕ) = x.length := by
   induction x <;> simp_all only [List.foldr_nil,List.length_nil,List.foldr_cons,List.length_cons]
 refine eqP (foldP (fun _ _ n => n+1) h (poly_const c 0) ?_ (fun _ _ _ b => poly_next b)) (fun _ => e _)
 obtain ⟨k,hk⟩ := bd_add (bd_mul (bd_const c 2) (poly_len h)) (bd_const c 1)
 refine ⟨k,fun i x hx => le_trans ?_ (hk i)⟩
 rw [e,len_nat]
 change _ ≤ 2*len (l i)+1
 have := hx.length_le.trans (list_length_le_len _)
 omega


lemma memP [DecidableEq A] (eq : TestsEq c (fun _ => A)) (x : P c a) (h : P c l) :
 P c (fun i => decide (a i ∈ l i)) := by
 refine eqP (anyP (fun i b => decide (a i = b)) h (fun e y => eq e (pull x e) y)) ?_
 intro i;apply Bool.eq_iff_iff.mpr;simp

lemma dedupP [DecidableEq A] (eq : TestsEq c (fun _ => A)) (h : P c l) :
 P c (fun i => (l i).dedup) := by
 let f := fun a (b : List A) => if a ∈ b then b else a::b
 have he (x : List A) : x.foldr f [] = x.dedup := by
   induction x with
   | nil => rfl
   | cons a x ih => rw [List.foldr_cons,ih];simp [f,List.dedup_cons]
 refine eqP (foldP (fun _ => f) h (nilP c A) ?_ ?_) (fun _ => he _)
 · obtain ⟨k,hk⟩ := poly_len h
   refine ⟨k,fun i x hx => ?_⟩
   rw [he]
   exact (len_list_sublist ((List.dedup_sublist _).trans hx)).trans (hk i)
 · intro J d r a b e _ x y
   exact poly_if (memP (fun k u v => eq (ext_trans e k) u v) x y) y (consP x y)

lemma setP [DecidableEq A] (eq : TestsEq c (fun _ => A)) (h : P c l) :
 P c (fun i => (l i).toFinset) := by
 refine poly_change (dedupP eq h) (fun i t q => ?_)
 exact ⟨_,List.nodup_dedup _,fun _ => by simp,q⟩

lemma rangeP {n : I → ℕ} (h : P c n) : P c (fun i => List.range (n i)) := by
 refine poly_iter (A:=fun _ => List ℕ) (fun _ j => List.range j) h (nilP c ℕ) ?_ ?_
 · have bh := poly_nat_bound h
   obtain ⟨k,hk⟩ := bd_add (bd_mul bh (bd_add (bd_const c 1) (poly_len h))) (bd_const c 1)
   refine ⟨k,fun i j hj => le_trans ?_ (hk i)⟩
   refine (len_list _ (len (n i)) (fun x hx => ?_)).trans ?_
   · have := List.mem_range.mp hx;rw [len_nat,len_nat];omega
   · rw [List.length_range];exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hj) 1
 · intro J d r j e _ v u
   exact eqP (appendP u (singletonP v)) (fun _ => (List.range_succ).symm)

lemma sortP {s : I → Finset ℕ} (h : P c s) : P c (fun i => (s i).sort (· ≤ ·)) := by
 have sum : P c (fun i => ∑ a ∈ s i, (a+1)) := poly_sum (fun _ a => a+1) h (fun _ _ a => poly_next a)
 refine eqP (filterP (fun i a => decide (a ∈ s i)) (rangeP sum)
   (fun e x => poly_mem (tests_nat _) x (pull h e))) ?_
 intro i
 let m := ∑ a ∈ s i, (a+1)
 let l := (List.range m).filter (fun a => decide (a ∈ s i))
 have e : l.toFinset = s i := by
   ext a;simp only [l,List.mem_toFinset,List.mem_filter,List.mem_range,decide_eq_true_eq]
   exact ⟨And.right,fun ha => ⟨Finset.single_le_sum (f:=fun a : ℕ => a+1)
      (fun _ _ => Nat.zero_le _) ha,ha⟩⟩
 have p : l.Pairwise (· ≤ ·) :=
   (List.pairwise_lt_range.imp Nat.le_of_lt).filter _
 have hh := (List.toFinset_sort (· ≤ ·) (List.nodup_range.filter _)).mpr p
 change l = (s i).sort (· ≤ ·)
 rw [← e];exact hh.symm

lemma diffP {s t : I → Finset ℕ} (x : P c s) (y : P c t) :
 P c (fun i => s i \ t i) := by
 refine eqP (poly_filter (tests_nat c) (fun i a => a ∉ t i) x
   (fun e _ z => poly_not (poly_mem (tests_nat _) z (pull y e)))) ?_
 intro i;ext a;simp
lemma interP {s t : I → Finset ℕ} (x : P c s) (y : P c t) :
 P c (fun i => s i ∩ t i) := by
 refine eqP (poly_filter (tests_nat c) (fun i a => a ∈ t i) x
   (fun e _ z => poly_mem (tests_nat _) z (pull y e))) ?_
 intro i;ext a;simp

lemma dropP {n : I → ℕ} (h : P c l) (u : P c n) :
 P c (fun i => (l i).drop (n i)) := by
 refine poly_iter (A:=fun _ => List A) (fun i k => (l i).drop k) u
   (eqP h (fun _ => by simp)) ?_ ?_
 · obtain ⟨k,hk⟩ := poly_len h
   exact ⟨k,fun i j _ => (len_list_sublist (List.drop_sublist _ _)).trans (hk i)⟩
 · intro J d r j e _ _ x
   exact eqP (tailP x) (fun _ => by rw [← List.drop_one,List.drop_drop])

lemma argP (f : A → ℕ) (h : P c l) (op : App c (fun _ => f)) :
 P c (fun i => (l i).argmin f) := by
 refine poly_fold (B:=fun _ => Option A) (fun _ => List.argAux (fun b a => f b < f a))
    h (noneP c A) ?_ ?_
 · obtain ⟨k,hk⟩ := bd_add (poly_len h) (bd_const c 2)
   refine ⟨k,fun i x hx => le_trans ?_ (hk i)⟩
   change len (x.argmin f).toList ≤ len (l i)+2
   cases e : x.argmin f with
   | none => change 1 ≤ _;omega
   | some a =>
     have := itemLen (hx.subset (List.argmin_mem e))
     change len [a] ≤ _
     rw [len_list_cons,show len ([] : List A) = 1 from rfl];omega
 · intro J d r b a e _ y x
   refine optCases y ?_ ?_
   · intro K w q g z;exact eqP (someP (pull x g)) (fun i => by rw [z];rfl)
   · intro K w q v g z u
     exact eqP (poly_if (poly_lt (op (ext_trans e g) (pull x g)) (op (ext_trans e g) u))
       (someP (pull x g)) (someP u)) (fun i => by rw [z];rfl)
end Fast
open Bridge
namespace Fast
variable {I : Type} {c : Ctx I}
abbrev dig := Computability.encodeNat
private lemma encodeNat_bits_zero : Computability.encodeNat 0 = [] := rfl

private lemma encodeNat_bits_ne_nil {n : ℕ} (hn : 0 < n) : Computability.encodeNat n ≠ [] := by
  intro h
  have : n = 0 := Computability.encodingNatBool.encode_injective h
  omega

private lemma encodeNat_bits_bit0 {n : ℕ} (hn : 0 < n) :
    Computability.encodeNat (2 * n) = false :: Computability.encodeNat n := by
  have hcast : ((2 * n : ℕ) : Num) = Num.bit0 (n : Num) := by
    rw [Nat.two_mul, Nat.cast_add, Num.bit0_of_bit0]
  change Computability.encodeNum ((2 * n : ℕ) : Num) = false :: Computability.encodeNum (n : Num)
  rw [hcast]
  cases h : (n : Num) with
  | zero =>
    exfalso
    have : Computability.encodeNat n = [] := by change Computability.encodeNum (n : Num) = []; rw [h]; rfl
    exact encodeNat_bits_ne_nil hn this
  | pos _ => rfl

private lemma encodeNat_bits_bit1 (n : ℕ) :
    Computability.encodeNat (2 * n + 1) = true :: Computability.encodeNat n := by
  have hcast : ((2 * n + 1 : ℕ) : Num) = Num.bit1 (n : Num) := by
    rw [Nat.cast_add, Nat.two_mul, Nat.cast_add, Num.bit0_of_bit0, Nat.cast_one]
    cases (n : Num) <;> rfl
  change Computability.encodeNum ((2 * n + 1 : ℕ) : Num) = true :: Computability.encodeNum (n : Num)
  rw [hcast]
  cases (n : Num) <;> rfl


lemma dig_cases (n : ℕ) :
 (n = 0) ∨ (∃ m, 0 < m ∧ n = 2*m) ∨ ∃ m, n = 2*m+1 := by
 by_cases e : n = 0
 · exact .inl e
 rcases Nat.even_or_odd n with ⟨m,h⟩|⟨m,h⟩
 · exact .inr (.inl ⟨m,by omega,by omega⟩)
 · exact .inr (.inr ⟨m,by omega⟩)
def incStep (a : Bool) (b : List Bool × List Bool) :=
 (a::b.1,if a then false::b.2 else true::b.1)
def inc (x : List Bool) := x.foldr incStep ([],[true])
lemma inc_fst (x : List Bool) : (inc x).1 = x := by
 induction x with
 | nil => rfl
 | cons a x ih => exact congrArg (a::·) ih
lemma inc_len (x : List Bool) : (inc x).2.length ≤ x.length+1 := by
 induction x with
 | nil => decide
 | cons a x ih =>
   change (if a then false::(inc x).2 else true::(inc x).1).length ≤ _
   rw [inc_fst];cases a <;> simp;omega
lemma inc_dig (n : ℕ) : (inc (dig n)).2 = dig (n+1) := by
 induction n using Nat.strong_induction_on with
 | h n ih =>
   rcases dig_cases n with rfl|⟨m,hm,rfl⟩|⟨m,rfl⟩
   · rfl
   · unfold dig;rw [encodeNat_bits_bit0 hm,encodeNat_bits_bit1]
     exact congrArg (true::·) (inc_fst _)
   · have e := ih m (by omega)
     unfold dig;rw [encodeNat_bits_bit1,show 2*m+1+1 = 2*(m+1) by omega,encodeNat_bits_bit0 (by omega)]
     exact congrArg (false::·) e
lemma dig_len (n : ℕ) : (dig n).length ≤ n := by
 induction n with
 | zero => decide
 | succ n ih => rw [← inc_dig];exact (inc_len _).trans (by omega)
lemma blen (x : List Bool) : len x ≤ 4*x.length+1 := by
 simpa [Nat.mul_comm] using len_list x 3 (fun a _ => len_bool a)

lemma incP {x : I → List Bool} (h : P c x) : P c (fun i => inc (x i)) := by
 refine foldP (fun _ => incStep) h (poly_pair (nilP c Bool) (singletonP (poly_bool c true))) ?_ ?_
 · obtain ⟨k,hk⟩ := bd_add (bd_mul (bd_const c 8) (poly_len h)) (bd_const c 7)
   refine ⟨k,fun i y hy => le_trans ?_ (hk i)⟩
   change len (inc y) ≤ 8*len (x i)+7
   rw [len_pair,inc_fst]
   have := blen (inc y).2
   have := inc_len y
   have := len_list_sublist hy
   have := list_length_le_len y
   omega
 · intro J d r a b e _ u v
   exact poly_pair (consP u (poly_fst v)) (branchP u (consP (poly_bool d false) (poly_snd v))
     (consP (poly_bool d true) (poly_fst v)))

lemma digP {n : I → ℕ} (h : P c n) : P c (fun i => dig (n i)) := by
 refine poly_iter (A:=fun _ => List Bool) (fun _ j => dig j) h (nilP c Bool) ?_ ?_
 · obtain ⟨k,hk⟩ := bd_add (bd_mul (bd_const c 4) (poly_nat_bound h)) (bd_const c 1)
   refine ⟨k,fun i j hj => le_trans ?_ (hk i)⟩
   change _ ≤ 4*n i+1
   have := dig_len j
   have := blen (dig j);omega
 · intro J d r j _ _ _ x
   exact eqP (poly_snd (incP x)) (fun i => inc_dig _)
abbrev TapeW := List Token
def field (n : ℕ) : TapeW := (dig n).map some ++ [none]
lemma fieldP {n : I → ℕ} (h : P c n) : P c (fun i => field (n i)) :=
 appendP (mapP (fun _ => some) (digP h) (fun _ b => someP b)) (singletonP (noneP c Bool))

def readStep (m : ℕ) (a : Token) (v : ℕ) :=
 if a.isSome then min m (2*v+if a.getD false then 1 else 0) else 0
def readField (m : ℕ) (x : TapeW) := x.foldr (readStep m) 0
lemma read_le (m : ℕ) (x : TapeW) : readField m x ≤ m := by
 cases x with
 | nil => exact Nat.zero_le _
 | cons a t => unfold readField;rw [List.foldr_cons];unfold readStep;split <;> omega
lemma read_ok (m n : ℕ) (h : n ≤ m) (l : TapeW) : readField m (field n ++ l) = n := by
 induction n using Nat.strong_induction_on with
 | h n ih =>
   rcases dig_cases n with rfl|⟨k,hk,rfl⟩|⟨k,rfl⟩
   · rfl
   · have e : field (2*k) = some false :: field k := by
       unfold field dig;rw [encodeNat_bits_bit0 hk];rfl
     rw [e,List.cons_append]
     change min m (2*readField m (field k ++ l)+0) = _
     rw [ih k (by omega) (by omega)];omega
   · have e : field (2*k+1) = some true :: field k := by
       unfold field dig;rw [encodeNat_bits_bit1];rfl
     rw [e,List.cons_append]
     change min m (2*readField m (field k ++ l)+1) = _
     rw [ih k (by omega) (by omega)];omega

lemma readP {m : I → ℕ} {x : I → TapeW} (u : P c m) (h : P c x) :
 P c (fun i => readField (m i) (x i)) := by
 refine foldP (fun i => readStep (m i)) h (poly_const c 0) ?_ ?_
 · obtain ⟨k,hk⟩ := poly_len u
   refine ⟨k,fun i y _ => le_trans ?_ (hk i)⟩
   change len (readField (m i) y) ≤ len (m i)
   rw [len_nat,len_nat];have := read_le (m i) y;omega
 · intro J d r a b e _ g s
   exact branchP (isSomeP g) (poly_min (pull u e)
     (poly_add (poly_mul (poly_const d 2) s)
       (branchP (defaultP g (poly_bool d false)) (poly_const d 1) (poly_const d 0)))) (poly_const d 0)
lemma splitP {m n : I → ℕ} {t : I → TapeW} (h : P c (fun i => field (n i) ++ t i))
 (u : P c m) (v : ∀ i, n i ≤ m i) : P c n ∧ P c t := by
 have g := eqP (readP u h) (fun i => read_ok _ _ (v i) _)
 exact ⟨g,eqP (dropP h (lengthP (fieldP g))) (fun _ => by simp)⟩

def outputTape (x : List (List ℕ)) :=
 field x.length ++ x.flatMap (fun p => field p.length ++ p.flatMap field)
lemma outputP {x : I → List (List ℕ)} (h : P c x) :
 P c (fun i => outputTape (x i)) := by
 refine appendP (fieldP (lengthP h)) (flatP _ h ?_)
 intro J d r p _ g
 exact appendP (fieldP (lengthP g)) (flatP (fun _ => field) g (fun _ a => fieldP a))
lemma out_code (x : List (List ℕ)) : (outputTape x).map unpack = encodePaths x := by
 have e (n : ℕ) : (field n).map unpack = encodeNat n := by
   simp [field,encodeNat,List.map_map,Function.comp_def,unpack,dig]
 simp only [outputTape,encodePaths,List.map_append,List.map_flatMap,e]

end Fast
open Bridge
namespace Fast
open Sweep
variable {I : Type} {c : Ctx I} {g : I → RoutingInput}
def requests (G : RoutingInput) := G.demands.map fun d => (d.1.val,d.2.val)
def pairs (x : List (ℕ × ℕ)) := x.flatMap fun p => field p.1 ++ field p.2
def mat (G : RoutingInput) : TapeW :=
 List.ofFn (fun i : Fin (G.order*G.order) =>
   let p := (finProdFinEquiv (m:=G.order) (n:=G.order)).symm i
   some (G.adjacency p.1 p.2))
lemma mat_eq (G : RoutingInput) :
 mat G = (List.ofFn fun u : Fin G.order =>
   List.ofFn fun v : Fin G.order => some (G.adjacency u v)).flatten := by
 unfold mat
 rw [List.ofFn_mul]
 congr 1
 apply congrArg List.ofFn
 funext u
 apply congrArg List.ofFn
 funext v
 have e (h : u.val*G.order+v.val < G.order*G.order) :
     (⟨u.val*G.order+v.val,h⟩ : Fin (G.order*G.order)) = finProdFinEquiv (u,v) :=
    Fin.ext (by change _ = v.val+G.order*u.val;ac_rfl)
 simp only [e,Equiv.symm_apply_apply]
lemma mat_length (G : RoutingInput) : (mat G).length = G.order * G.order := List.length_ofFn
def body (G : RoutingInput) := mat G ++ (field (requests G).length ++ pairs (requests G))
lemma code (G : RoutingInput) :
 (encodeInput G).map pack = field G.order ++ body G := by
 have e (n : ℕ) : (encodeNat n).map pack = field n := by
   simp [encodeNat,field,List.map_map,Function.comp_def,pack,dig]
 simp only [encodeInput,List.map_append,e,List.map_flatten,List.map_ofFn,List.map_flatMap,
    Function.comp_def,pack,body,requests,List.length_map,pairs,List.flatMap_map,mat_eq,List.append_assoc]
lemma body_len (G : RoutingInput) : G.order ≤ (field G.order ++ body G).length := by
 simp only [body,List.length_append,mat_length]
 have : G.order ≤ G.order*G.order := Nat.le_mul_self _
 omega
lemma pairs_len (x : List (ℕ × ℕ)) : x.length ≤ (pairs x).length := by
 induction x with
 | nil => exact le_rfl
 | cons a x ih =>
   change _ ≤ ((field a.1 ++ field a.2) ++ pairs x).length
   have he : 1 ≤ (field a.1).length := by simp [field]
   rw [List.length_cons,List.length_append,List.length_append];omega
lemma pairsP {x : I → List (ℕ × ℕ)} {m : I → ℕ}
 (h : P c (fun i => pairs (x i))) (u : P c m) (n : P c (fun i => (x i).length))
 (v : ∀ i a, a ∈ x i → a.1 ≤ m i ∧ a.2 ≤ m i) : P c x := by
 let s (i : I) (j : ℕ) := (pairs ((x i).drop j),(x i).take j)
 have it : P c (fun i => s i (x i).length) := by
   refine poly_iter (A:=fun _ => TapeW × List (ℕ × ℕ)) s n ?_ ?_ ?_
   · exact eqP (poly_pair h (nilP c (ℕ × ℕ))) (fun i => by simp [s])
   · obtain ⟨k,hk⟩ := bd_add (bd_add (bd_const c 2) (poly_len h))
       (bd_mul (poly_nat_bound n) (bd_add (bd_const c 2) (bd_mul (bd_const c 2) (poly_len u))))
     refine ⟨k,fun i j hj => le_trans ?_ (hk i)⟩
     have h1 : len (pairs ((x i).drop j)) ≤ len (pairs (x i)) := by
       have eq : pairs (x i) = pairs ((x i).take j) ++ pairs ((x i).drop j) := by
         simp [pairs,← List.flatMap_append]
       exact len_list_sublist (show List.Sublist _ (pairs (x i)) from
         (show List.IsSuffix _ (pairs (x i)) from ⟨_,eq.symm⟩).sublist)
     have h2 := len_list ((x i).take j) (1+2*len (m i)) (by
       intro a ha
       have e := v i a (List.mem_of_mem_take ha)
       rw [len_pair,len_nat,len_nat,len_nat];omega)
     rw [List.length_take,min_eq_left hj] at h2
     have h3 := Nat.mul_le_mul_right (2+2*len (m i)) hj
     dsimp only [s];rw [len_pair];rw [show 1+(1+2*len (m i))=2+2*len (m i) by omega] at h2;omega
   · intro J d r j e hj _ z
     let a (b : J) := (x (r b))[j b]'(hj b)
     have he (b : J) : (x (r b)).drop (j b) = a b :: (x (r b)).drop (j b+1) :=
       List.drop_eq_getElem_cons (hj b)
     have g : P d (fun b => field (a b).1 ++ (field (a b).2 ++ pairs ((x (r b)).drop (j b+1)))) :=
       eqP (poly_fst z) (fun b => by dsimp only [s];rw [he];simp [pairs])
     have hv (b : J) := v (r b) (a b) (List.getElem_mem _)
     obtain ⟨h1,t⟩ := splitP g (pull u e) (fun b => (hv b).1)
     obtain ⟨h2,t⟩ := splitP t (pull u e) (fun b => (hv b).2)
     exact eqP (poly_pair t (appendP (poly_snd z) (singletonP (poly_pair h1 h2)))) (fun b => by
       simp only [s,List.take_succ_eq_append_getElem (hj b),a])
 exact eqP (poly_snd it) (fun _ => by simp [s])


structure GraphP (c : Ctx I) (g : I → RoutingInput) : Prop where
 order : P c (fun i => (g i).order)
 req : P c (fun i => requests (g i))
 matrix : P c (fun i => body (g i))

lemma GraphP.up {J : Type} {d : Ctx J} {r : J → I} (h : GraphP c g) (e : Ext c d r) :
 GraphP d (fun j => g (r j)) := ⟨pull (r:=r) h.order e,pull (r:=r) h.req e,pull (r:=r) h.matrix e⟩

lemma GraphP.adjP {x y : I → ℕ} (h : GraphP c g) (u : P c x) (v : P c y) :
 P c (fun i => decide (adj (g i) (x i) (y i))) := by
 have bit := defaultP (defaultP (headP (dropP h.matrix (poly_add v (poly_mul h.order u))))
    (noneP c Bool)) (poly_bool c false)
 refine eqP (branchP (poly_and (poly_lt u h.order) (poly_lt v h.order)) bit (poly_bool c false)) ?_
 intro i
 let G := g i
 by_cases e : x i < G.order ∧ y i < G.order
 · let a : Fin G.order := ⟨x i,e.1⟩
   let b : Fin G.order := ⟨y i,e.2⟩
   let j := finProdFinEquiv (a,b)
   have hj : j.val = y i + G.order*x i := rfl
   have eq : adj G (x i) (y i) ↔ G.adjacency a b = true := by
     constructor
     · rintro ⟨u,v,hu,hv,ha⟩
       rw [← show u=a from Fin.ext hu,← show v=b from Fin.ext hv];exact ha
     · exact fun ha => ⟨a,b,rfl,rfl,ha⟩
   have lt : j.val < (mat G).length := by rw [mat_length];exact j.isLt
   have q : (body G)[j.val]? = some (some (G.adjacency a b)) := by
     rw [body,List.getElem?_append_left lt,List.getElem?_eq_getElem lt]
     simp only [mat,List.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply,j]
   rw [hj] at q
   change (if decide (x i < G.order ∧ y i < G.order) then
     (((body G).drop (y i+G.order*x i)).head?.getD none).getD false else false) =
     decide (adj G (x i) (y i))
   simp [e,List.head?_drop,q,eq]
 · have hn : ¬ adj (g i) (x i) (y i) := by
     rintro ⟨a,b,ha,hb,_⟩
     exact e ⟨ha ▸ a.isLt,hb ▸ b.isLt⟩
   unfold G at e;simp [e,hn]

lemma inputP : GraphP (context encodeInput) id := by
 let c := context encodeInput
 have buf : P c (fun i => ((encodeInput i).map pack).reverse) :=
   poly_change (poly_tape c) (fun i t ht => by
     change c.tape i = t at ht
     subst t;exact enc _)
 have raw := eqP (revP buf) (fun i => (List.reverse_reverse _).trans (code i))
 obtain ⟨u,t⟩ := splitP raw (lengthP raw) body_len
 have g := eqP (dropP t (poly_mul u u)) (w:=fun i => field (requests i).length ++ pairs (requests i))
    (fun i => by rw [body,← mat_length];simp)
 obtain ⟨m,k⟩ := splitP g (lengthP g) (fun i => by
   rw [List.length_append];have := pairs_len (requests i);omega)
 refine ⟨u,pairsP k u m ?_,t⟩
 intro i a ha
 obtain ⟨d,_,rfl⟩ := List.mem_map.mp ha
 exact ⟨d.1.isLt.le,d.2.isLt.le⟩
end Fast
namespace Fast
open Sweep BagSplit
variable {I : Type} {c : Ctx I} {g : I → RoutingInput} {s t : I → Zone}

lemma compP {x : I → ℕ} (h : GraphP c g) (u : P c s) (v : P c x) :
 P c (fun i => comp (g i) (s i) (x i)) := by
 refine poly_iter (A:=fun _ => Zone) (fun i n => grow (g i) (s i) (x i) n)
   (poly_card u) (poly_singleton v) ?_ ?_
 · obtain ⟨k,hk⟩ := bd_add (poly_len u) (poly_len (poly_singleton v))
   refine ⟨k,fun i j _ => le_trans ?_ (hk i)⟩
   cases j with
   | zero => exact Nat.le_add_left _ _
   | succ j =>
     unfold grow;rw [Function.iterate_succ_apply']
     exact (len_set_mono (Finset.filter_subset _ _)).trans (Nat.le_add_right _ _)
 · intro J d r n e _ _ w
   simp only [grow,Function.iterate_succ_apply']
   refine poly_filter (tests_nat d) _ (pull u e) ?_
   intro K b f a z _ y
   refine poly_or (poly_mem (tests_nat b) y (pull w z))
     (poly_exists _ (pull w z) ?_)
   intro L m l x k _ q
   exact (h.up (ext_trans (ext_trans e z) k)).adjP q (pull y k)

lemma frontP (h : GraphP c g) (u : P c s) : P c (fun i => front (g i) (s i)) := by
 refine poly_filter (tests_nat c) _ (diffP (poly_range h.order) u) ?_
 intro J d r y e _ v
 refine poly_exists _ (pull u e) ?_
 intro K b f x z _ w
 exact (h.up (ext_trans e z)).adjP w (pull v z)

lemma zoneEq (c : Ctx I) : TestsEq c (fun _ => Zone) := by
 intro J d r x y e u v
 exact poly_decide (poly_and (poly_subset (tests_nat _) u v) (poly_subset (tests_nat _) v u))
   (fun _ => le_antisymm_iff.symm)

lemma regionsP (h : GraphP c g) (u : P c s) : P c (fun i => regions (g i) (s i)) :=
 dedupP (zoneEq c) (mapP (fun i => comp (g i) (s i)) (sortP u)
    (fun e x => compP (h.up e) (pull u e) x))

lemma choicesP (k : ℕ) (u : P c s) : P c (fun i => choices (s i) k) := by
 induction k with
 | zero => exact singletonP (poly_empty c (fun _ => ℕ))
 | succ k ih =>
   simp only [choices]
   refine appendP ih (flatP _ (sortP u) ?_)
   intro J d r x e v
   refine mapP _ (pull ih e) ?_
   intro K b f y z w
   exact poly_insert (tests_nat _) (pull v z) w

lemma fitsP (k : ℕ) (h : GraphP c g) (u : P c s) (v : P c t) :
 P c (fun i => decide (Fits (g i) k (s i) (t i))) := by
 have a := regionsP h (diffP u v)
 have b : P c (fun i => decide (∀ D ∈ regions (g i) (s i \ t i),
     (front (g i) D).card ≤ 2*(k+2))) := by
   refine eqP (notP (anyP (fun i D => decide (¬ (front (g i) D).card ≤ 2*(k+2))) a ?_)) ?_
   · intro J d r D e x
     exact poly_not (poly_le (poly_card (frontP (h.up e) x)) (poly_const d _))
   · intro i;apply Bool.eq_iff_iff.mpr;simp
 exact poly_and (poly_subset (tests_nat c) v u) (poly_and (poly_nonempty v)
   (poly_and (poly_le (poly_card v) (poly_const c _)) b))

lemma sepP (k : ℕ) (h : GraphP c g) (u : P c s) :
 P c (fun i => separator (g i) k (s i)) :=
 defaultP (findP (fun i X => decide (Fits (g i) k (s i) X)) (choicesP (k+2) u)
   (fun e x => fitsP k (h.up e) (pull u e) x)) u

abbrev TaskZ := Bool × Zone
def kids (G : RoutingInput) (k : ℕ) (S : Zone) := regions G (S \ separator G k S)
def frame (G : RoutingInput) (k : ℕ) : ℕ → Zone → List TaskZ
 | 0, S => [(false,S)]
 | n+1,S => (true,S) :: (kids G k S).flatMap (frame G k n)
def advanceZ (G : RoutingInput) (k : ℕ) (z : TaskZ) :=
 if z.1 then [z] else (true,z.2) :: (kids G k z.2).map (fun S => (false,S))
def finished (z : TaskZ) := if z.1 then some z.2 else none

lemma frame_succ (G : RoutingInput) (k n : ℕ) (S : Zone) :
 frame G k (n+1) S = (frame G k n S).flatMap (advanceZ G k) := by
 induction n generalizing S with
 | zero =>
   simp only [frame,List.flatMap_cons,List.flatMap_nil,List.append_nil,advanceZ,if_false,
     Bool.false_eq_true]
   congr 1
   induction kids G k S <;> simp_all only [List.flatMap_nil,List.map_nil,List.flatMap_cons,
     List.map_cons,List.singleton_append]
 | succ n ih =>
   change (true,S) :: (kids G k S).flatMap (frame G k (n+1)) =
     ((true,S) :: (kids G k S).flatMap (frame G k n)).flatMap (advanceZ G k)
   rw [List.flatMap_cons,List.flatMap_assoc]
   change _ = (true,S) :: _
   exact congrArg ((true,S) :: ·) (congrArg (fun f => (kids G k S).flatMap f)
     (show frame G k (n+1) = fun C => (frame G k n C).flatMap (advanceZ G k) from funext ih))

lemma frame_ok (G : RoutingInput) (k n : ℕ) (S : Zone) :
 (frame G k n S).filterMap finished = decomp G k n S := by
 induction n generalizing S with
 | zero => rfl
 | succ n ih =>
   rw [frame,decomp,List.filterMap_cons]
   change S :: _ = S :: _
   unfold kids
   congr 1
   induction regions G (S \ separator G k S) with
   | nil => rfl
   | cons a l recu => rw [List.flatMap_cons,List.filterMap_append,ih,recu,List.flatMap_cons]

lemma frame_sub {G : RoutingInput} {k n : ℕ} {S : Zone} {a : TaskZ}
 (h : a ∈ frame G k n S) : a.2 ⊆ S := by
 induction n generalizing S with
 | zero => rw [frame,List.mem_singleton] at h;subst a;exact Finset.Subset.refl _
 | succ n ih =>
   rw [frame] at h
   rcases List.mem_cons.mp h with rfl|h
   · exact Finset.Subset.refl _
   · obtain ⟨D,hd,h⟩ := List.mem_flatMap.mp h
     exact (ih h).trans ((mem_regions.mp hd).2.1.1.trans Finset.sdiff_subset)

lemma region_bound (G : RoutingInput) (S : Zone) :
 ((regions G S).map Finset.card).sum ≤ S.card := by
 let F := (regions G S).toFinset
 have h (a : Zone) (ha : a ∈ F) := mem_regions.mp (List.mem_toFinset.mp ha)
 have dis : (↑F : Set Zone).PairwiseDisjoint id :=
    fun a ha b hb hn => (distinct_comps (h _ ha) (h _ hb) hn).1
 have sub : F.biUnion id ⊆ S := by
   intro x hx
   obtain ⟨a,ha,hm⟩ := Finset.mem_biUnion.mp hx
   exact (h a ha).2.1.1 hm
 have card := Finset.card_le_card sub
 rw [Finset.card_biUnion dis] at card
 rw [← List.sum_toFinset _ (show (regions G S).Nodup from List.nodup_dedup _)]
 exact card

lemma frame_size (G : RoutingInput) (k n : ℕ) (S : Zone) :
 (frame G k n S).length ≤ n*S.card+1 := by
 induction n generalizing S with
 | zero => simp [frame]
 | succ n ih =>
   have aux (l : List Zone) :
      (l.flatMap (frame G k n)).length ≤ n*(l.map Finset.card).sum+l.length := by
     induction l with
     | nil => simp
     | cons a l hl =>
       rw [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add]
       have := ih a;omega
   let D := S \ separator G k S
   have h1 := (region_bound G D).trans (Finset.card_le_card (show D ⊆ S from Finset.sdiff_subset))
   have h2 : (regions G D).length ≤ S.card := by
     unfold regions
     refine (List.dedup_sublist _).length_le.trans ?_
     rw [List.length_map,Finset.length_sort]
     exact Finset.card_le_card Finset.sdiff_subset
   rw [frame,List.length_cons,Nat.add_mul,one_mul]
   exact Nat.add_le_add_right ((aux _).trans (Nat.add_le_add (Nat.mul_le_mul_left _ h1) h2)) _

lemma nodeP (k : ℕ) (h : GraphP c g) : P c (fun i => makeNodes k (g i)) := by
 let S (i : I) := Finset.range (g i).order
 have u : P c S := poly_range h.order
 have t : P c (fun i => frame (g i) k (g i).order (S i)) := by
   refine poly_iter (A:=fun _ => List TaskZ) (fun i j => frame (g i) k j (S i))
     h.order (singletonP (poly_pair (poly_bool c false) u)) ?_ ?_
   · obtain ⟨b,hb⟩ := bd_add (bd_mul
       (bd_add (bd_mul (poly_nat_bound h.order) (poly_card_bound u)) (bd_const c 1))
       (bd_add (bd_const c 5) (poly_len u))) (bd_const c 1)
     refine ⟨b,fun i j hj => le_trans ?_ (hb i)⟩
     refine (len_list _ (4+len (S i)) ?_).trans ?_
     · intro a ha;rw [len_pair];have := len_bool a.1
       have := len_set_mono (frame_sub ha);omega
     · rw [show 1+(4+len (S i))=5+len (S i) by omega]
       exact Nat.add_le_add_right (Nat.mul_le_mul_right _ ((frame_size _ _ _ _).trans
         (Nat.add_le_add_right (Nat.mul_le_mul_right _ hj) 1))) 1
   · intro J d r j e hj _ a
     refine eqP (flatP (fun b => advanceZ (g (r b)) k) a ?_) (fun _ => (frame_succ ..).symm)
     intro K w f z v y
     have m := h.up (ext_trans e v)
     have l := poly_snd y
     exact branchP (poly_fst y) (singletonP y) (consP (poly_pair (poly_bool w true) l)
       (mapP _ (regionsP m (diffP l (sepP k m l))) (fun _ s => poly_pair (poly_bool _ false) s)))
 have b := eqP (filterMapP (fun _ => finished) t (fun e x =>
     branchP (poly_fst x) (someP (poly_snd x)) (noneP _ Zone))) (fun i => frame_ok ..)
 refine mapP _ (dedupP (zoneEq c) b) ?_
 intro J d r C e x
 exact poly_pair x (poly_union (tests_nat _) (frontP (h.up e) x) (sepP k (h.up e) x))
end Fast
namespace Fast
open Sweep Hub
variable {I : Type} {c : Ctx I} {g : I → RoutingInput}
 {s : I → Zone} {x y z : I → ℕ} {q : I → Sweep.Path} {l : I → Pack}
 {R : I → Hub.Rel}

def RelationP (c : Ctx I) (R : I → Hub.Rel) :=
 ∀ {J : Type} {d : Ctx J} {r : J → I} {x y : J → ℕ}, Ext c d r →
   P d x → P d y → P d (fun j => R (r j) (x j) (y j))
lemma startP (h : P c q) : P c (fun i => start (q i)) :=
 eqP (defaultP (headP h) (poly_const c 0)) (fun i => by cases q i <;> rfl)
lemma seenP (h : P c l) : P c (fun i => seen (l i)) :=
 setP (tests_nat _) (mapP (fun _ => start) h (fun _ q => startP q))
lemma stepP (u : P c s) (op : RelationP c R) (h : P c l) :
 P c (fun i => step (s i) (R i) (l i)) := by
 unfold step
 refine appendP h (filterMapP _ (sortP (diffP u (seenP h))) ?_)
 intro J d r x e v
 refine mapOpt _ (findP _ (pull h e) ?_) (fun w a => consP (pull v w) a)
 intro K b f y z w
 exact op (ext_trans e z) (pull v z) (startP w)

def pSize (A : Zone) (z : ℕ) := len [z] + A.card * (1+len A)
lemma wbound (A : Zone) (z : ℕ) (R : Hub.Rel) (n : ℕ) :
 (wave A R z n).length ≤ 1+n*A.card ∧
 ∀ p ∈ wave A R z n, len p ≤ len [z] + n*(1+len A) := by
 induction n with
 | zero => simp [wave]
 | succ n ih =>
   rw [wave,Function.iterate_succ_apply']
   change (step A R (wave A R z n)).length ≤ _ ∧ ∀ p ∈ step A R (wave A R z n), _
   constructor
   · rw [step,List.length_append,Nat.succ_mul]
     refine (Nat.add_le_add ih.1 (List.length_filterMap_le ..)).trans ?_
     rw [Finset.length_sort]
     have := Finset.card_le_card (show A \ seen (wave A R z n) ⊆ A from Finset.sdiff_subset)
     omega
   · intro p hp
     rw [Nat.succ_mul]
     rcases List.mem_append.mp hp with hp|hp
     · have := ih.2 _ hp;omega
     obtain ⟨x,hx,hf⟩ := List.mem_filterMap.mp hp
     obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hf
     have := ih.2 _ (List.mem_of_find?_eq_some ha)
     have := len_set_member (Finset.mem_sdiff.mp (Finset.mem_sort _ |>.mp hx)).1
     rw [len_list_cons];omega

lemma path_bound {A : Zone} {z x : ℕ} {R : Hub.Rel} {p : Sweep.Path}
 (h : findPath A R z x = some p) : len p ≤ pSize A z :=
 (wbound A z R A.card).2 _ (List.mem_of_find?_eq_some h)
lemma path_default_bound (A : Zone) (R : Hub.Rel) (z x : ℕ) :
 len ((findPath A R z x).getD []) ≤ pSize A z := by
 cases e : findPath A R z x with
 | none => change 1 ≤ _;unfold pSize;rw [len_list_cons];omega
 | some a => exact path_bound e
lemma pSize_bd (u : P c s) (v : P c z) : Bdd c.base (fun i => pSize (s i) (z i)) :=
 bd_add (poly_len (singletonP v)) (bd_mul (poly_card_bound u)
   (bd_add (bd_const c 1) (poly_len u)))

lemma tabP (u : P c s) (op : RelationP c R) (v : P c z) :
 P c (fun i => tab (s i) (R i) (z i)) := by
 refine poly_iter (A:=fun _ => Pack) (fun i j => wave (s i) (R i) (z i) j)
    (poly_card u) (singletonP (singletonP v)) ?_ ?_
 · obtain ⟨k,hk⟩ := bd_add (bd_mul
      (bd_add (bd_const c 1) (bd_mul (poly_card_bound u) (poly_card_bound u)))
      (bd_add (bd_const c 1) (pSize_bd u v))) (bd_const c 1)
   refine ⟨k,fun i j hj => le_trans ?_ (hk i)⟩
   have w := wbound (s i) (z i) (R i) j
   refine (len_list _ (pSize (s i) (z i)) (fun a ha => (w.2 a ha).trans
     (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _))).trans ?_
   exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (w.1.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _))) _
 · intro J d r j e _ _ a
   exact eqP (stepP (R:=fun b => R (r b)) (pull u e)
     (fun k x y => op (ext_trans e k) x y) a) (fun _ => (Function.iterate_succ_apply' ..).symm)

lemma pathP (u : P c s) (op : RelationP c R) (v : P c z) (b : P c x) :
 P c (fun i => findPath (s i) (R i) (z i) (x i)) :=
 findP _ (tabP u op v) (fun e a => poly_eq (startP a) (pull b e))

def look (x y : ℕ) (a : ℕ) (b : Sweep.Path × Bool) :=
 (a::b.1,if b.1.isEmpty then false else
   if a=x ∧ start b.1 = y then true else b.2)
lemma look_eq (x y : ℕ) (p : Sweep.Path) :
 p.foldr (look x y) ([],false) = (p,decide ((x,y) ∈ p.zip p.tail)) := by
 induction p with
 | nil => rfl
 | cons a p ih =>
   rw [List.foldr_cons,ih]
   cases p with
   | nil => simp [look]
   | cons b p =>
     by_cases e : a=x ∧ b=y
     · obtain ⟨rfl,rfl⟩ := e;simp [look,start]
     · simp [look,start,e,show ¬(x=a ∧ y=b) from by grind];rfl

lemma lookP (a : P c x) (b : P c y) (h : P c q) :
 P c (fun i => decide ((x i,y i) ∈ (q i).zip (q i).tail)) := by
 have g : P c (fun i => (q i).foldr (look (x i) (y i)) ([],false)) := by
   refine foldP (fun i => look (x i) (y i)) h (poly_pair (nilP c ℕ) (poly_bool c false)) ?_ ?_
   · obtain ⟨k,hk⟩ := bd_add (poly_len h) (bd_const c 4)
     refine ⟨k,fun i p hp => le_trans ?_ (hk i)⟩
     change _ ≤ len (q i)+4
     rw [look_eq,len_pair]
     have := len_bool (decide ((x i,y i) ∈ p.zip p.tail))
     have := len_list_sublist hp;omega
   · intro J d r z v e _ u w
     have l := poly_fst w
     have m := eqP (notP (poly_list_nonempty l)) (w:=fun j => (v j).1.isEmpty)
       (fun _ => by simp)
     exact poly_pair (consP u l) (branchP m (poly_bool d false)
       (poly_if (poly_and (poly_eq u (pull a e)) (poly_eq (startP l) (pull b e)))
         (poly_bool d true) (poly_snd w)))
 exact eqP (poly_snd g) (fun i => by rw [look_eq])

lemma edgeP (a : P c x) (b : P c y) (h : P c q) :
 P c (fun i => decide ((x i,y i) ∈ pathEdges (q i))) := by
 exact poly_decide (poly_or (lookP a b h) (lookP b a h)) (fun _ => Iff.rfl)

abbrev Hist := Pack × Pack
def count (ps : Pack) (e : Hub.Pair) :=
 (ps.filter fun p => decide (e ∈ p.zip p.tail)).length
def value (v : Hist) (e : Hub.Pair) : ℤ :=
 ((count v.1 e + count v.2 e.swap : ℕ) : ℤ) - ((count v.1 e.swap + count v.2 e : ℕ) : ℤ)
def addH (v : Hist) (p : Sweep.Path) : Hist := (p::v.1,v.2)
def subH (v : Hist) (p : Sweep.Path) : Hist := (v.1,p::v.2)
lemma count_cons (ps : Pack) (e : Hub.Pair) (p : Sweep.Path) :
 count (p::ps) e = count ps e + if e ∈ p.zip p.tail then 1 else 0 := by
 by_cases he : e ∈ p.zip p.tail <;> simp [count,he]
lemma addH_val (v : Hist) (p : Sweep.Path) :
 value (addH v p) = fun e => value v e + sign p e := by
 funext e;simp only [value,addH,count_cons,sign];split_ifs <;> omega
lemma subH_val (v : Hist) (p : Sweep.Path) :
 value (subH v p) = fun e => value v e - sign p e := by
 funext e;simp only [value,subH,count_cons,sign];split_ifs <;> omega

variable {w : I → Hist}
lemma countP (h : P c l) (a : P c x) (b : P c y) :
 P c (fun i => count (l i) (x i,y i)) :=
 lengthP (filterP _ h (fun e q => lookP (pull a e) (pull b e) q))

lemma flowP (h : GraphP c g) (u : P c w) :
 RelationP c (fun i => residual (g i) (value (w i))) ∧
 RelationP c (fun i => live (g i) (value (w i))) := by
 constructor <;> intro J d r x y e a b
 all_goals
   have s := poly_fst (pull u e)
   have t := poly_snd (pull u e)
   have p := poly_add (countP s a b) (countP t b a)
   have n := poly_add (countP s b a) (countP t a b)
   have ad := (h.up e).adjP a b
 · exact poly_and ad (poly_decide (poly_le p n) (fun _ => by simp only [value,Prod.swap_prod_mk];omega))
 · exact poly_and ad (poly_decide (poly_lt n p) (fun _ => by simp only [value,Prod.swap_prod_mk];omega))

lemma optionsP (h : GraphP c g) (u : P c s) : P c (fun i => options (g i) (s i)) :=
 filterP _ h.req (fun e a => poly_and (poly_mem (tests_nat _) (poly_fst a) (pull u e))
    (poly_mem (tests_nat _) (poly_snd a) (pull u e)))
lemma pairTest (c : Ctx I) : TestsEq c (fun _ => ℕ × ℕ) := by
 intro J d r x y e u v
 exact poly_decide (poly_and (poly_eq (poly_fst u) (poly_fst v))
    (poly_eq (poly_snd u) (poly_snd v))) (fun _ => Prod.ext_iff.symm)
lemma edgesP (h : GraphP c g) (u : P c s) : P c (fun i => edges (g i) (s i)) := by
 have pr : P c (fun i => (s i).product (s i)) :=
   poly_product (A:=fun _ => ℕ) (B:=fun _ => ℕ) (tests_nat c) (tests_nat c) u u
 refine poly_filter (c:=c) (A:=fun _ => ℕ × ℕ) (pairTest c)
   (fun i e => adj (g i) e.1 e.2) pr ?_
 intro J d r a e _ x
 exact (h.up e).adjP (poly_fst x) (poly_snd x)
end Fast
namespace Fast
open Sweep Hub
variable {I A B : Type} [Data A] [Data B]
 {c : Ctx I} {g : I → RoutingInput} {s : I → Zone} {x z : I → ℕ} {w : I → Hist}

lemma matchP {v : I → Option A} (h : P c v) {y : I → B} (u : P c y)
 (f : I → A → B) (op : App c f) :
 P c (fun i => (v i).elim (y i) (f i)) := by
 refine optCases h ?_ ?_
 · intro J d r e he;exact eqP (pull u e) (fun j => by rw [he];rfl)
 · intro J d r a e he b;exact eqP (op e b) (fun j => by rw [he];rfl)

variable [Width A] [Sized A]
lemma iterP {a : I → A} {n m : I → ℕ} (f : I → A → A) (h : P c a) (b : P c n)
 (op : App c f) (bd : Bdd c.base m) (le : ∀ i x, len (f i x) ≤ len x + m i) :
 P c (fun i => (f i)^[n i] (a i)) := by
 refine poly_iter (A:=fun _ => A) (fun i j => (f i)^[j] (a i)) b h ?_ ?_
 · obtain ⟨k,hk⟩ := bd_add (poly_len h) (bd_mul (poly_nat_bound b) bd)
   refine ⟨k,fun i j hj => le_trans ?_ (hk i)⟩
   have hh : len ((f i)^[j] (a i)) ≤ len (a i) + j*m i := by
     clear hj
     induction j with
     | zero => simp
     | succ j ih =>
       rw [Function.iterate_succ_apply',Nat.succ_mul]
       have := le i ((f i)^[j] (a i));omega
   exact hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _)
 · intro J d r j e _ _ u
   exact eqP (op e u) (fun _ => (Function.iterate_succ_apply' ..).symm)

def push1 (G : RoutingInput) (S : Zone) (z : ℕ) (v : Hist) (x : ℕ) : Option Hist :=
 (findPath S (residual G (value v)) z x).map (addH v)
def push2 (G : RoutingInput) (S : Zone) (z : ℕ) (v : Hist) (a : Hub.Pair) : Option Hist :=
 (push1 G S z v a.1).elim none (fun q => push1 G S z q a.2)
lemma push1_ok (G : RoutingInput) (S : Zone) (z : ℕ) (v : Hist) (x : ℕ) :
 tryOne G S z (value v) x = (push1 G S z v x).map value := by
 simp [push1,tryOne,Function.comp_def,addH_val]
lemma push2_ok (G : RoutingInput) (S : Zone) (z : ℕ) (v : Hist) (a : Hub.Pair) :
 tryPair G S z (value v) a = (push2 G S z v a).map value := by
 rw [tryPair,push1_ok,push2]
 cases push1 G S z v a.1 with
 | none => rfl
 | some u => exact push1_ok G S z u a.2
abbrev StateH := Pairs × Hist
def augment (G : RoutingInput) (S : Zone) (z : ℕ) (u : StateH) :=
 ((options G S).find? fun a => (push2 G S z u.2 a).isSome).elim u
    (fun a => (a::u.1,(push2 G S z u.2 a).getD u.2))
def eraseH (u : StateH) := (u.1,value u.2)
lemma aug_ok (G : RoutingInput) (S : Zone) (z n : ℕ) (u : StateH) :
 eraseH ((augment G S z)^[n] u) = saturate G S z n u.1 (value u.2) := by
 induction n generalizing u with
 | zero => rfl
 | succ n ih =>
   rw [Function.iterate_succ_apply,saturate]
   simp only [push2_ok,Option.isSome_map]
   cases h : (options G S).find? (fun a => (push2 G S z u.2 a).isSome) with
   | none =>
     have e : augment G S z u = u := by rw [augment,h];rfl
     rw [e,Function.iterate_fixed e]
     rfl
   | some a =>
     rw [ih,augment,h]
     simp only [Option.elim]
     cases e : push2 G S z u.2 a <;> rfl

lemma push1P (h : GraphP c g) (u : P c s) (v : P c z) (b : P c w) (a : P c x) :
 P c (fun i => push1 (g i) (s i) (z i) (w i) (x i)) := by
 refine mapOpt _ (pathP u (flowP h b).1 v a) ?_
 intro J d r p e y
 exact poly_pair (consP y (poly_fst (pull b e))) (poly_snd (pull b e))
lemma push2P {y : I → Hub.Pair} (h : GraphP c g) (u : P c s) (v : P c z)
 (b : P c w) (a : P c y) : P c (fun i => push2 (g i) (s i) (z i) (w i) (y i)) := by
 refine matchP (push1P h u v b (poly_fst a)) (noneP _ Hist) _ ?_
 intro J d r p e t
 exact push1P (h.up e) (pull u e) (pull v e) t (poly_snd (pull a e))

lemma augP (h : GraphP c g) (u : P c s) (v : P c z) :
 App c (fun i => augment (g i) (s i) (z i)) := by
 intro J d r a e t
 have op := optionsP (h.up e) (pull u e)
 have p := poly_snd t
 unfold augment
 refine matchP (findP _ op ?_) t _ ?_
 · intro K b f y k q
   exact isSomeP (push2P (h.up (ext_trans e k)) (pull u (ext_trans e k)) (pull v (ext_trans e k))
     (pull (r:=f) p k) q)
 · intro K b f y k q
   exact poly_pair (consP q (poly_fst (pull t k))) (defaultP
     (push2P (h.up (ext_trans e k)) (pull u (ext_trans e k)) (pull v (ext_trans e k))
       (pull (r:=f) p k) q) (pull (r:=f) p k))

lemma aug_len (G : RoutingInput) (S : Zone) (z : ℕ) (u : StateH) :
 len (augment G S z u) ≤ len u + (len (options G S)+2*pSize S z+3) := by
 have aux (w w' : Hist) (x : ℕ) (e : push1 G S z w x = some w') :
     len w' ≤ len w + (pSize S z+1) := by
   obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp e
   have := path_bound hp
   rw [addH,len_pair,len_list_cons,len_pair];omega
 unfold augment
 cases e : (options G S).find? (fun a => (push2 G S z u.2 a).isSome) with
 | none => exact Nat.le_add_right _ _
 | some a =>
   have ha := itemLen (List.mem_of_find?_eq_some e)
   have ht : len ((push2 G S z u.2 a).getD u.2) ≤ len u.2 + 2*pSize S z+2 := by
     unfold push2
     cases e1 : push1 G S z u.2 a.1 with
     | none => change len u.2 ≤ _;omega
     | some w =>
       change len ((push1 G S z w a.2).getD u.2) ≤ _
       cases e2 : push1 G S z w a.2 with
       | none => change len u.2 ≤ _;omega
       | some w' =>
         change len w' ≤ _
         have := aux _ _ _ e1;have := aux _ _ _ e2;omega
   change len (a::u.1,(push2 G S z u.2 a).getD u.2) ≤ _
   have l : len u = 1+len u.1+len u.2 := rfl
   rw [len_pair,len_list_cons];omega

def resultH (G : RoutingInput) (S : Zone) (z : ℕ) :=
 (augment G S z)^[(edges G S).card+1] ([],[],[])
lemma result_ok (G : RoutingInput) (S : Zone) (z : ℕ) :
 maximal G S z = eraseH (resultH G S z) := by
 rw [resultH,aug_ok]
 have e : value ([],[]) = fun _ => 0 := by funext p;simp [value,count]
 change saturate G S z _ [] (fun _ => 0) = saturate G S z _ [] (value ([],[]))
 rw [e]

lemma resultP (h : GraphP c g) (u : P c s) (v : P c z) :
 P c (fun i => resultH (g i) (s i) (z i)) :=
 iterP _ (poly_pair (nilP c Hub.Pair) (poly_pair (nilP c Sweep.Path) (nilP c Sweep.Path)))
   (poly_next (poly_card (edgesP h u))) (augP h u v)
   (bd_add (bd_add (poly_len (optionsP h u)) (bd_mul (bd_const c 2) (pSize_bd u v))) (bd_const c 3))
   (fun _ => aug_len _ _ _)
end Fast
namespace Fast
open Hub Sweep
variable {A I : Type} [Data A] [Width A] [Sized A] {c : Ctx I} {g : I → RoutingInput}
 {s : I → Zone} {z : I → ℕ} {w : I → Hist}

def scan (f : A → A × Pack) : ℕ → A → A × Pack
 | 0,a => (a,[])
 | n+1,a => let y := scan f n (f a).1
            (y.1,(f a).2 ++ y.2)
def advance (f : A → A × Pack) (p : A × Pack) : A × Pack :=
 ((f p.1).1,p.2 ++ (f p.1).2)
omit [Data A] [Width A] [Sized A] in
lemma scan_aux (f : A → A × Pack) (n : ℕ) (a : A) (b : Pack) :
 (advance f)^[n] (a,b) = ((scan f n a).1,b ++ (scan f n a).2) := by
 induction n generalizing a b with
 | zero => simp [scan]
 | succ n ih =>
   rw [Function.iterate_succ_apply,advance,ih]
   simp [scan,List.append_assoc]

omit [Width A] [Sized A] in
lemma advanceP {f : I → A → A × Pack} (op : App c f) :
 App c (fun i => advance (f i)) := by
 intro J d r x e h
 have v := op e (poly_fst h)
 exact poly_pair (poly_fst v) (appendP (poly_snd h) (poly_snd v))

lemma scanP {f : I → A → A × Pack} {a : I → A} {n m : I → ℕ} (op : App c f)
 (u : P c a) (b : P c n) (bd : Bdd c.base m)
 (hl : ∀ i x, len (f i x) ≤ len x + m i) :
 P c (fun i => scan (f i) (n i) (a i)) := by
 refine eqP (iterP (fun i => advance (f i)) (poly_pair u (nilP _ Sweep.Path)) b (advanceP op) bd ?_) ?_
 · intro i x
   have h := hl i x.1
   rw [len_pair] at h
   rw [advance,len_pair,len_pair]
   have := len_append x.2 (f i x.1).2;omega
 · intro i;rw [scan_aux];simp

def recover (G : RoutingInput) (S : Zone) (z : ℕ) (v : Hist) (a : Hub.Pair) : Hist × Pack :=
 let p := (findPath S (live G (value v)) z a.1).getD []
 let g := subH v p
 let q := (findPath S (live G (value g)) z a.2).getD []
 (subH g q,[(findPath S (splice G p q) a.2 a.1).getD []])
def recoverStep (G : RoutingInput) (S : Zone) (z : ℕ) (u : StateH) : StateH × Pack :=
 (u.1.head?).elim (u,[]) fun a =>
   let w := recover G S z u.2 a
   ((u.1.tail,w.1),w.2)
lemma recover_ok (G : RoutingInput) (S : Zone) (z : ℕ) (ds : Pairs) (v : Hist) :
 (scan (recoverStep G S z) ds.length (ds,v)).2 = extract G S z ds (value v) := by
 induction ds generalizing v with
 | nil => rfl
 | cons a ds ih =>
   obtain ⟨x,y⟩ := a
   rw [List.length_cons,scan,extract]
   change (recover G S z v (x,y)).2 ++
     (scan (recoverStep G S z) ds.length (ds,(recover G S z v (x,y)).1)).2 = _
   rw [ih];simp only [recover,subH_val,List.singleton_append]

lemma subHP {p : I → Sweep.Path} (h : P c w) (u : P c p) :
 P c (fun i => subH (w i) (p i)) :=
 poly_pair (poly_fst h) (consP u (poly_snd h))

lemma spliceP {p q : I → Sweep.Path} (h : GraphP c g) (a : P c p) (b : P c q) :
 RelationP c (fun i => splice (g i) (p i) (q i)) := by
 intro J d r x y e u v
 exact poly_and ((h.up e).adjP u v)
   (poly_or (edgeP u v (pull a e)) (edgeP u v (pull b e)))

lemma recoverP {a : I → Hub.Pair} (h : GraphP c g) (u : P c s) (v : P c z)
 (b : P c w) (t : P c a) : P c (fun i => recover (g i) (s i) (z i) (w i) (a i)) := by
 have p := defaultP (pathP (R:=fun i => live (g i) (value (w i))) u (flowP h b).2 v (poly_fst t)) (nilP c ℕ)
 have r := subHP b p
 have q := defaultP (pathP (R:=fun i => live (g i) (value (subH (w i) ((findPath (s i) (live (g i) (value (w i))) (z i) (a i).1).getD [])))) u (flowP h r).2 v (poly_snd t)) (nilP c ℕ)
 exact poly_pair (subHP r q)
   (singletonP (defaultP (pathP u (spliceP h p q) (poly_snd t) (poly_fst t)) (nilP c ℕ)))

lemma recoverStepP (h : GraphP c g) (u : P c s) (v : P c z) :
 App c (fun i => recoverStep (g i) (s i) (z i)) := by
 intro J d r a e b
 refine matchP (headP (poly_fst b)) (poly_pair b (nilP d Sweep.Path)) _ ?_
 intro K m f x q y
 have p := recoverP (h.up (ext_trans e q)) (pull u (ext_trans e q)) (pull v (ext_trans e q))
   (poly_snd (pull b q)) y
 exact poly_pair (poly_pair (tailP (poly_fst (pull b q))) (poly_fst p)) (poly_snd p)

lemma recover_bound (G : RoutingInput) (S : Zone) (z : ℕ) (u : StateH) :
 len (recoverStep G S z u) ≤ len u + (3*pSize S z+8) := by
 rcases u with ⟨(_|⟨⟨x,y⟩,ds⟩),w⟩
 · change len ((([] : Pairs),w),([] : Pack)) ≤ len (([] : Pairs),w) + _
   rw [len_pair,show len ([] : Pack)=1 from rfl];omega
 · let p := (findPath S (live G (value w)) z x).getD []
   let q := (findPath S (live G (value (subH w p))) z y).getD []
   let t := (findPath S (splice G p q) y x).getD []
   have hp : len p ≤ pSize S z := path_default_bound .. 
   have hq : len q ≤ pSize S z := path_default_bound ..
   have ht : len t ≤ pSize S y := path_default_bound ..
   have le : pSize S y ≤ pSize S z + len y := by unfold pSize;rw [len_list_cons,len_list_cons];omega
   have hw : len w = 1 + len w.1 + len w.2 := rfl
   change len ((ds,subH (subH w p) q),[t]) ≤ _
   simp only [subH,len_pair,len_list_cons,show len ([] : Pack) = 1 from rfl]
   omega

lemma extractP {a : I → Pairs} (h : GraphP c g) (u : P c s) (v : P c z)
 (b : P c w) (t : P c a) :
 P c (fun i => extract (g i) (s i) (z i) (a i) (value (w i))) :=
 eqP (poly_snd (scanP (f:=fun i => recoverStep (g i) (s i) (z i)) (recoverStepP h u v) (poly_pair t b) (lengthP t)
   (bd_add (bd_mul (bd_const c 3) (pSize_bd u v)) (bd_const c 8)) (fun i => recover_bound (g i) (s i) (z i))))
    (fun _ => recover_ok ..)
end Fast
namespace Fast
open Hub Sweep
variable {A I : Type} [Data A] [Width A] [Sized A] {c : Ctx I} {g : I → RoutingInput}
 {s : I → Zone} {z : I → ℕ} {w : I → Hist}

lemma reprZone (x : Zone) : ∃ t, Rep x t := by
 have h (l : List ℕ) : ∃ t, seqCode l t := by
   induction l with
   | nil => exact ⟨.z,rfl⟩
   | cons a l ih =>
     obtain ⟨t,h⟩ := ih
     exact ⟨.p (unary a) t,_,_,rfl,h,rfl⟩
 obtain ⟨t,ht⟩ := h x.toList
 exact ⟨t,x.toList,Finset.nodup_toList _,fun a => Finset.mem_toList,ht⟩

lemma scanInv {f : I → A → A × Pack} {a : I → A} {n m : I → ℕ} (op : App c f)
 (u : P c a) (b : P c n) (inv : I → A → Prop) (bd : Bdd c.base m)
 (init : ∀ i, inv i (a i)) (pres : ∀ i x, inv i x → inv i (f i x).1)
 (small : ∀ i x, inv i x → len x ≤ m i) (enc : ∀ x : A, ∃ t, Rep x t) :
 P c (fun i => scan (f i) (n i) (a i)) := by
 obtain ⟨k,hk⟩ := appBound op bd
 have size (i : I) (j : ℕ) (x : A) (hx : inv i x) :
     len (scan (f i) j x) ≤ m i + 2 + j*c.base i^k := by
   induction j generalizing x with
   | zero =>
     rw [scan,len_pair,show len ([] : Pack)=1 from rfl];have := small _ _ hx;omega
   | succ j ih =>
     have e := ih _ (pres _ _ hx)
     have l := hk i _ (enc x) (small _ _ hx)
     have := len_append (f i x).2 (scan (f i) j (f i x).1).2
     rw [len_pair] at l e
     rw [scan,Nat.succ_mul]
     rw [len_pair];omega
 have t : P c (fun i => (advance (f i))^[n i] (a i,([] : Pack))) := by
   refine poly_iter (A:=fun _ => A × Pack)
     (fun i j => (advance (f i))^[j] (a i,([] : Pack))) b (poly_pair u (nilP _ _)) ?_ ?_
   · obtain ⟨l,hl⟩ := bd_add (bd_add bd (bd_const c 2)) (bd_mul (poly_nat_bound b) (bd_pow c k))
     refine ⟨l,fun i j hj => le_trans ?_ (hl i)⟩
     rw [scan_aux,List.nil_append,Prod.mk.eta]
     exact (size i j _ (init i)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _)
   · intro J d r j e _ _ v
     exact eqP (advanceP op e v) (fun _ => (Function.iterate_succ_apply' ..).symm)
 exact eqP t (fun _ => by rw [scan_aux];simp)

lemma nbrP (h : GraphP c g) : RelationP c (fun i => nbr (g i)) := fun e x y => (h.up e).adjP x y
lemma nonreachP (h : GraphP c g) (u : P c s) (v : P c z) (b : P c w) :
 P c (fun i => nonreach (g i) (s i) (z i) (value (w i))) :=
 diffP u (seenP (tabP u (flowP h b).1 v))
lemma freeP {a : I → Hub.Pair} (h : GraphP c g) (u : P c s) (b : P c a) :
 P c (fun i => freePath (g i) (s i) (a i)) :=
 pathP u (nbrP h) (poly_snd b) (poly_fst b)
lemma connP (h : GraphP c g) (u : P c s) :
 P c (fun i => connectedPair (g i) (s i)) :=
 findP _ (optionsP h u) (fun e a => isSomeP (freeP (h.up e) (pull u e) a))
lemma pieceP {a : I → Hub.Pair} (h : GraphP c g) (u : P c s) (v : P c z) (b : P c w)
 (t : P c a) : P c (fun i => piece (g i) (s i) (z i) (value (w i)) (a i)) := by
 refine eqP (nonreachP h u v (defaultP (push1P h u v b (poly_fst t)) b)) ?_
 intro i
 rw [piece,push1_ok];cases push1 (g i) (s i) (z i) (w i) (a i).1 <;> rfl

def takeStep (G : RoutingInput) (S : Zone) (z : ℕ) (f : Hub.Flow) (U : Zone) :=
 (connectedPair G (S \ U)).elim (U,([] : Pack)) fun a =>
   let B := piece G S z f a
   (U ∪ B,(freePath G (B \ U) a).toList)

lemma take_ok (G : RoutingInput) (S : Zone) (z : ℕ) (f : Hub.Flow) (n : ℕ) (U : Zone) :
 scan (takeStep G S z f) n U = peel G S z f n U := by
 induction n generalizing U with
 | zero => rfl
 | succ n ih =>
   rw [scan,ih,peel]
   cases e : connectedPair G (S \ U) with
   | none =>
     have l (j : ℕ) : peel G S z f j U = (U,[]) := by
       cases j with
       | zero => rfl
       | succ j => rw [peel,e]
     simp [takeStep,e,l,Option.elim]
   | some a => simp [takeStep,e,Option.elim]

lemma takeP (h : GraphP c g) (u : P c s) (v : P c z) (b : P c w) :
 App c (fun i => takeStep (g i) (s i) (z i) (value (w i))) := by
 intro J d r x e y
 refine matchP (connP (h.up e) (diffP (pull u e) y)) (poly_pair y (nilP d Sweep.Path)) _ ?_
 intro K a f t q m
 have l := ext_trans e q
 have p := pieceP (h.up l) (pull u l) (pull v l) (pull b l) m
 exact poly_pair (poly_union (tests_nat _) (pull y q) p)
    (toListP (freeP (h.up l) (diffP p (pull y q)) m))

lemma piecesP (h : GraphP c g) (u : P c s) (v : P c z) :
 P c (fun i => pieces (g i) (s i) (z i)) := by
 have r := poly_snd (resultP h u v)
 refine eqP (scanInv (f:=fun i => takeStep (g i) (s i) (z i) (value (resultH (g i) (s i) (z i)).2)) (takeP h u v r) (nonreachP h u v r) (poly_next (poly_card u))
   (fun i x => x ⊆ s i) (poly_len u) (fun _ => Finset.sdiff_subset) ?_
   (fun _ _ hx => len_set_mono hx) reprZone) ?_
 · intro i a ha
   unfold takeStep
   all_goals
     cases connectedPair (g i) (s i \ a) with
     | none => exact ha
     | some b => exact Finset.union_subset ha Finset.sdiff_subset
 · intro i;rw [take_ok,pieces,result_ok];rfl

lemma betterP {a b : I → Pack} (x : P c a) (y : P c b) : P c (fun i => better (a i) (b i)) :=
 poly_if (poly_lt (lengthP x) (lengthP y)) y x
lemma outputPoly (h : GraphP c g) (u : P c s) (v : P c z) :
 P c (fun i => output (g i) (s i) (z i)) := by
 have r := resultP h u v
 exact eqP (betterP (extractP h u v (poly_snd r) (poly_fst r)) (poly_snd (piecesP h u v)))
   (fun i => by rw [output,result_ok];rfl)

lemma zoneP (h : GraphP c g) (u : P c s) (v : P c z) :
 P c (fun i => (center (g i)).zone (s i) (z i)) :=
 seenP (tabP (diffP u (poly_fst (piecesP h u v))) (nbrP h) v)
end Fast
namespace Fast
open Sweep Hub
variable {I : Type} {c : Ctx I} {g : I → RoutingInput}
 {s t : I → Zone} {a : I → Node} {D : I → Plan} {prev : I → Zone → Pack}

lemma maxLen (p : List Pack) : len (maxPack p) ≤ len p := by
 induction p with
 | nil => exact le_rfl
 | cons a p ih =>
   rw [len_list_cons]
   change len (better a (maxPack p)) ≤ _
   unfold better;split <;> omega
lemma maxP {p : I → List Pack} (h : P c p) : P c (fun i => maxPack (p i)) := by
 refine foldP (fun _ => better) h (nilP _ _) ?_ (fun _ _ x y => betterP x y)
 obtain ⟨k,hk⟩ := poly_len h
 exact ⟨k,fun i x hx => (maxLen x).trans ((len_list_sublist hx).trans (hk i))⟩

structure PlanP (c : Ctx I) (D : I → Plan) : Prop where
 nodes : P c (fun i => (D i).nodes)
 fan : ∀ {J : Type} {d : Ctx J} {r : J → I} {s : J → Zone} {a : J → Node}, Ext c d r →
   P d s → P d a → P d (fun j => (D (r j)).fan (s j) (a j))
 cut : ∀ {J : Type} {d : Ctx J} {r : J → I} {s : J → Zone} {a : J → Node}, Ext c d r →
   P d s → P d a → P d (fun j => (D (r j)).cut (s j) (a j))
lemma PlanP.up {J : Type} {d : Ctx J} {r : J → I} (h : PlanP c D) (e : Ext c d r) :
 PlanP d (fun j => D (r j)) :=
 ⟨pull (r:=r) h.nodes e,fun f => h.fan (ext_trans e f),fun f => h.cut (ext_trans e f)⟩
lemma App.up {J A B : Type} [Data A] [Data B] {d : Ctx J} {r : J → I} {f : I → A → B}
 (h : App c f) (e : Ext c d r) : App d (fun j => f (r j)) := fun k => h (ext_trans e k)

lemma planP (k : ℕ) (h : GraphP c g) :
 PlanP c (fun i => plan (BagSplit.makeNodes k (g i)) (center (g i))) := by
 refine ⟨nodeP k h,?_,?_⟩
 · intro J d r s a e u v
   refine maxP (mapP (fun j z => output (g (r j)) (area (s j) (a j) z) z)
     (sortP (interP (poly_snd v) u)) ?_)
   intro K w t z b x
   exact outputPoly (h.up (ext_trans e b))
      (poly_insert (tests_nat _) x (pull (interP (poly_fst v) u) b)) x
 · intro J d r s a e u v
   refine diffP (interP (poly_fst v) u) (poly_biUnion (tests_nat d)
     (fun j z => (center (g (r j))).zone (area (s j) (a j) z) z)
     (interP (poly_snd v) u) ?_)
   intro K w t z b _ x
   exact zoneP (h.up (ext_trans e b))
      (poly_insert (tests_nat _) x (pull (interP (poly_fst v) u) b)) x

lemma selectP (k : ℕ) (h : PlanP c D) (u : P c s) :
 P c (fun i => select (D i) k (s i)) := by
 refine filterP _ h.nodes ?_
 intro J d r a e x
 exact poly_and (poly_eq (poly_card (interP (poly_snd x) (pull u e))) (poly_const d k))
     (poly_nonempty (interP (poly_fst x) (pull u e)))
lemma topP (k : ℕ) (h : PlanP c D) (u : P c s) :
 P c (fun i => Sweep.top (D i) k (s i)) := by
 have p := selectP k h u
 refine filterP _ p ?_
 intro J d r a e x
 refine notP (anyP _ (pull p e) ?_)
 intro K w f b z y
 exact poly_ssubset (tests_nat _) (pull (r:=f) (poly_fst x) z) (poly_fst y)

lemma batchP (k : ℕ) (h : PlanP c D) (p : App c prev) (u : P c s) (v : P c t) :
 P c (fun i => batch (D i) k (prev i) (s i) (t i)) := by
 have q : P c (fun i => group (D i) k (s i) (t i)) := by
   refine filterP _ (topP (k+1) h v) ?_
   intro J d r a e x
   exact poly_eq (poly_card (interP (poly_snd x) (pull u e))) (poly_const _ _)
 exact betterP (p (ext_refl c) v) (flatP (fun i => (D i).fan (s i)) q
   (fun e x => h.fan e (pull u e) x))

lemma minP (k : ℕ) (h : PlanP c D) (p : App c prev) (u : P c s) :
 P c (fun i => ListMin (D i) k (prev i) (s i)) := by
 refine argP (fun a : Node => a.1.card)
   (filterP _ (selectP (k+1) h u) ?_) (fun _ x => poly_card (poly_fst x))
 intro J d r a e x
 have v := pull u e
 exact poly_lt (lengthP (h.fan e v x)) (poly_mul (poly_const d 2)
   (lengthP (batchP k (h.up e) (p.up e) v (h.cut e v x))))

def roundStep (M : Plan) (k : ℕ) (p : Zone → Pack) (x : Option Zone) : Option Zone × Pack :=
 x.elim (none,[]) fun U =>
  (ListMin M k p U).elim (none,batch M k p U U) fun a =>
    (some (U \ M.cut U a),batch M k p U (M.cut U a))

lemma round_ok (M : Plan) (k : ℕ) (p : Zone → Pack) (n : ℕ) (U : Zone) :
 (scan (roundStep M k p) n (some U)).2 = sweep M k p n U := by
 have emp (j : ℕ) : scan (roundStep M k p) j none = (none,[]) := by
   induction j with
   | zero => rfl
   | succ j ih => rw [scan];simp [roundStep,Option.elim,ih]
 induction n generalizing U with
 | zero => rfl
 | succ n ih =>
   rw [scan,sweep]
   cases e : ListMin M k p U <;> simp [roundStep,Option.elim,e,emp,ih]

lemma roundP (k : ℕ) (h : PlanP c D) (p : App c prev) :
 App c (fun i => roundStep (D i) k (prev i)) := by
 intro J d r x e u
 refine matchP u (poly_pair (noneP d Zone) (nilP d Sweep.Path)) _ ?_
 intro K w f y b v
 have t := ext_trans e b
 have m := h.up t
 have q : App w (fun i => prev (r (f i))) := p.up t
 refine matchP (minP k m q v) (poly_pair (noneP w Zone) (batchP k m q v v)) _ ?_
 intro L d' l a z g
 have s := pull v z
 have c' := m.cut z s g
 exact poly_pair (someP (diffP s c')) (batchP k (m.up z) (q.up z) s c')

lemma sweepP (k : ℕ) (h : PlanP c D) (p : App c prev) (u : P c s) :
 P c (fun i => sweep (D i) k (prev i) (s i).card (s i)) := by
   have a : P c (fun i => scan (roundStep (D i) k (prev i)) (s i).card (some (s i))) := by
     refine scanInv (A:=Option Zone) (f:=fun i => roundStep (D i) k (prev i))
       (roundP k h p) (someP u) (poly_card u)
       (fun i x => ∀ y, x = some y → y ⊆ s i) (poly_len (someP u)) ?_ ?_ ?_ ?_
     · intro i y he;cases he;exact Finset.Subset.refl _
     · intro i x hx y hy
       cases x with
       | none => simp [roundStep,Option.elim] at hy
       | some t =>
         have l := hx t rfl
         cases q : ListMin (D i) k (prev i) t with
         | none => simp [roundStep,Option.elim,q] at hy
         | some a =>
           simp [roundStep,Option.elim,q] at hy
           subst y;exact Finset.sdiff_subset.trans l
     · intro i x hx
       change len x.toList ≤ len [s i]
       cases x with
       | none => change 1 ≤ _;rw [len_list_cons];omega
       | some y =>
         change len [y] ≤ _
         rw [len_list_cons,len_list_cons];have := len_set_mono (hx y rfl);omega
     · intro x;cases x with
       | none => exact ⟨.z,rfl⟩
       | some y =>
         obtain ⟨t,ht⟩ := reprZone y
         exact ⟨.p t .z,_,_,ht,rfl,rfl⟩
  
   exact eqP (poly_snd a) (fun _ => round_ok ..)

lemma solverP (k : ℕ) (h : PlanP c D) : App c (fun i => solve (D i) k) := by
 induction k with
 | zero => intro J d r x e u;exact nilP d Sweep.Path
 | succ k ih =>
   intro J d r s e u
   exact sweepP (prev:=fun i => solve (D (r i)) k) k (h.up e) (ih.up e) u

lemma resultTime (r : ℕ) (h : GraphP c g) : P c (fun i => routing r (g i)) := by
 have pp : App c (fun i => solve (plan (BagSplit.makeNodes r (g i)) (center (g i))) (3*(r+2))) :=
   solverP (3*(r+2)) (planP r h)
 have w := pp (ext_refl c) (poly_range h.order)
 exact w

theorem time (r : ℕ) :
 Nonempty (Turing.TM2ComputableInPolyTime encodeInput encodePaths (routing r)) := by
 have p : P (Bridge.context encodeInput) (routing r) :=
   resultTime r inputP
 exact Bridge.implement (fun i => (outputTape (routing r i)).reverse)
   (fun i => by rw [List.reverse_reverse,out_code]) (revP (outputP p))
end Fast

theorem OMA.solution : type_of% @OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.main :=
 Hub.suffices_time Fast.time
