import OMAReductions.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Caterpillar theorem of He, Mani, Nie, Tung and Wei, arXiv:2512.11222.
-- We give a direct finite counting argument with a degree-weighted second moment.

namespace OMA.P_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2_H2_R1_H2_R1_H1

open scoped Classical
open Finset
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

private def arc {U : Type} (G : Digraph U) (b : Bool) (x y : U) : Prop :=
  if b then G.Adj x y else G.Adj y x

private noncomputable def nbr (G : Digraph W) (b : Bool) (x : W) :=
  univ.filter (arc G b x)

private noncomputable def deg (G : Digraph W) (b : Bool) (x : W) :=
  (nbr G b x).card

private lemma arc_rev (G : Digraph W) (b : Bool) (x y : W) :
    arc G (!b) x y ↔ arc G b y x := by cases b <;> rfl

private lemma amgm (G : Digraph W) (hg : G.IsTournament) (b : Bool) (x : W) :
    4 * deg G b x * deg G (!b) x ≤ Fintype.card W ^ 2 ∧
      deg G b x + deg G (!b) x ≤ Fintype.card W := by
  have as (x y) (h : G.Adj x y) : ¬ G.Adj y x := (hg.2 x y fun e => hg.1 y (e ▸ h)).mp h
  have hd : Disjoint (nbr G b x) (nbr G (!b) x) :=
    disjoint_filter.mpr fun y _ h h' => by cases b <;> exact as _ _ h h'
  have le : deg G b x + deg G (!b) x ≤ Fintype.card W :=
    (card_union_of_disjoint hd).symm.trans_le (card_le_univ _)
  exact ⟨(four_mul_le_sq_add _ _).trans (Nat.pow_le_pow_left le 2), le⟩

private lemma reindex (G : Digraph W) (b : Bool) (f : W → ℕ) :
    (∑ x, ∑ y ∈ nbr G (!b) x, f y) = ∑ y, deg G b y * f y := by
  simp only [nbr, sum_filter, arc_rev, deg, card_filter, sum_mul, ite_mul, one_mul, zero_mul]
  exact sum_comm

private lemma total (G : Digraph W) (hg : G.IsTournament) (b : Bool) :
    2 * (∑ x, deg G b x) ≤ Fintype.card W ^ 2 := by
  have := sum_le_sum (s := univ) fun x _ => (amgm G hg b x).2
  have he := reindex G b fun _ => 1
  simp [deg, sum_add_distrib, sq] at this he ⊢
  omega

private noncomputable def moment (G : Digraph W) (b : Bool) (f : W → ℕ) :=
  ∑ x, deg G b x * f x ^ 2

private lemma pt (a d g s : W → ℕ) {c : ℕ} (h : ∀ x, g x ^ 2 ≤ d x * s x)
    (h' : ∀ x, 4 * a x * d x ≤ c) : 4 * ∑ x, a x * g x ^ 2 ≤ c * ∑ x, s x := by
  simp only [mul_sum]
  exact sum_le_sum fun x _ => by
    nlinarith [Nat.mul_le_mul_left (4 * a x) (h x), Nat.mul_le_mul_right (s x) (h' x)]

private lemma advance (G : Digraph W) (hg : G.IsTournament) (b : Bool) (f g : W → ℕ)
    (h : ∀ x, g x ≤ ∑ y ∈ nbr G (!b) x, f y) :
    4 * moment G b g ≤ Fintype.card W ^ 2 * moment G b f := by
  unfold moment
  rw [← reindex G b (fun x => f x ^ 2)]
  exact pt _ (deg G (!b)) _ _
    (fun x => (Nat.pow_le_pow_left (h x) 2).trans sq_sum_le_card_mul_sum_sq)
    fun x => (amgm G hg b x).1

private lemma stay (G : Digraph W) (hg : G.IsTournament) (b : Bool) (f g : W → ℕ)
    (h : ∀ x, g x ≤ deg G b x * f x) :
    4 * moment G (!b) g ≤ Fintype.card W ^ 2 * moment G b f :=
  pt _ (deg G b) _ _ (fun x => (Nat.pow_le_pow_left (h x) 2).trans_eq (by ring))
    fun x => (mul_right_comm ..).trans_le (amgm G hg b x).1

private lemma finish_bound (G : Digraph W) (hg : G.IsTournament) (b : Bool) (f : W → ℕ) :
    2 * (∑ y, deg G b y * f y)^2 ≤ Fintype.card W ^ 2 * moment G b f := by
  have h : (∑ y, deg G b y * f y)^2 ≤ (∑ y, deg G b y) * moment G b f :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul univ (by simp) (by simp) fun _ _ => le_of_eq (by ring)
  linarith [Nat.mul_le_mul_right (moment G b f) (total G hg b)]

private noncomputable def loadAt (D : Digraph V) (G : Digraph W) (r : V) (x : W) :=
  (univ.filter fun f : D →g G => f r = x).card

private abbrev Rest {U : Type} (a : U) := ({a}ᶜ : Set U)

private lemma extend (T : SimpleGraph V) (a c : V) (ha : T.Adj a c)
    (B : Digraph (Rest a)) (hb : B.IsOrientation (T.induce (Rest a))) (b : Bool) :
    ∃ D : Digraph V, D.IsOrientation T ∧ arc D b c a ∧
      ∀ i j, B.Adj i j → D.Adj i.val j.val := by
  refine ⟨⟨fun x y => if h : x ≠ a ∧ y ≠ a then B.Adj ⟨x, h.1⟩ ⟨y, h.2⟩
    else T.Adj x y ∧ if b then y = a else x = a⟩, ⟨fun x y h => ?_, fun x y hxy => ?_⟩,
    by cases b <;> simp [arc, ha, ha.symm], fun i j h => by
      simp [show i.1 ≠ a from i.2, show j.1 ≠ a from j.2, h]⟩
  · dsimp at h
    split at h
    exacts [hb.1 _ _ h, h.1]
  by_cases h : x ≠ a ∧ y ≠ a
  · simpa [h, h.symm] using hb.2 ⟨x, h.1⟩ ⟨y, h.2⟩ hxy
  have := hxy.ne
  have := hxy.symm
  dsimp
  rw [dif_neg h, dif_neg (mt And.symm h)]
  cases b <;> grind

private lemma leaf_counts {a : V} (c : Rest a) (D : Digraph V) (B : Digraph (Rest a))
    (G : Digraph W) (b : Bool) (ha : arc D b c.val a) (hs : ∀ i j, B.Adj i j → D.Adj i.val j.val) :
    (∀ x, loadAt D G a x ≤ ∑ y ∈ nbr G (!b) x, loadAt B G c y) ∧
    (∀ y, loadAt D G c.val y ≤ deg G b y * loadAt B G c y) := by
  let res (f : D →g G) : B →g G := ⟨fun i => f i.val, fun h => f.map_adj' (hs _ _ h)⟩
  have ar (f : D →g G) : arc G b (f c.val) (f a) := by
    cases b <;> exact f.map_adj' ha
  have uniq {f g : D →g G} (h : res f = res g) (e : f a = g a) : f = g := by
    have ef : f.toFun = g.toFun := funext fun i =>
      if hi : i = a then hi ▸ e else congrArg (fun k : B →g G => k ⟨i,hi⟩) h
    cases f; cases g; congr
  unfold loadAt deg
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [sum_card_fiberwise_eq_card_filter]
    refine card_le_card_of_injOn res (fun f hf => ?_) fun f hf g hg h => ?_
    · simp [nbr, arc_rev] at hf ⊢
      exact hf ▸ ar f
    · simp at hf hg
      exact uniq h (hf.trans hg.symm)
  · rw [← card_product]
    refine card_le_card_of_injOn (fun f => (f a, res f)) (fun f hf => ?_) fun f _ g _ h => ?_
    · simp [nbr] at hf ⊢
      exact ⟨hf ▸ ar f, hf⟩
    · simp at h
      exact uniq h.2 h.1

private def Live {U : Type} (T : SimpleGraph U) (v : U) : Prop :=
  ∃ x y, T.Adj v x ∧ T.Adj v y ∧ x ≠ y

private def Thin {U : Type} (T : SimpleGraph U) (r : U) : Prop :=
  (∀ x y, T.Adj r x → T.Adj r y → Live T x → Live T y → x = y) ∧
  (∀ z a b c, T.Adj z a → T.Adj z b → T.Adj z c →
    (Live T a ∨ a = r) → (Live T b ∨ b = r) → (Live T c ∨ c = r) →
      a = b ∨ a = c ∨ b = c)

private lemma live_up {U : Type} {T : SimpleGraph U} {l : U} {v : Rest l}
    (h : Live (T.induce (Rest l)) v) : Live T v.val :=
  let ⟨x,y,hx,hy,ne⟩ := h
  ⟨x,y,hx,hy,fun e => ne (Subtype.ext e)⟩

private lemma thin_stay {U : Type} {T : SimpleGraph U} {l r : U} (h : Thin T r)
    (hr : r ≠ l) : Thin (T.induce (Rest l)) ⟨r,hr⟩ := by
  refine ⟨fun x y hx hy lx ly => Subtype.ext (h.1 _ _ hx hy (live_up lx) (live_up ly)),
    fun z a b c ha hb hc la lb lc => ?_⟩
  have lift (x : Rest l) (e : Live (T.induce (Rest l)) x ∨ x = ⟨r,hr⟩) :
      Live T x.val ∨ x.val = r := e.imp live_up (congrArg Subtype.val)
  simp only [Subtype.ext_iff]
  exact h.2 _ _ _ _ ha hb hc (lift _ la) (lift _ lb) (lift _ lc)

private lemma thin_move {U : Type} {T : SimpleGraph U} {r : U} (h : Thin T r)
    (u : Rest r) (hu : T.Adj r u.val) : Thin (T.induce (Rest r)) u := by
  refine ⟨fun x y hx hy lx ly => ?_, fun z a b c ha hb hc la lb lc => ?_⟩
  · rcases h.2 u.val x.val y.val r hx hy hu.symm (.inl (live_up lx))
        (.inl (live_up ly)) (.inr rfl) with e|e|e
    exacts [Subtype.ext e, (x.property e).elim, (y.property e).elim]
  have lift (x : Rest r) (hx : T.Adj z.val x.val)
      (e : Live (T.induce (Rest r)) x ∨ x = u) : Live T x.val ∨ x.val = r :=
    .inl <| e.elim live_up fun e => ⟨z.val,r,hx.symm,e ▸ hu.symm,z.property⟩
  simp only [Subtype.ext_iff]
  exact h.2 _ _ _ _ ha hb hc (lift _ ha la) (lift _ hb lb) (lift _ hc lc)

private lemma delete_leaf {T : SimpleGraph V} (ht : T.IsTree)
    {a c : V} (ha : T.Adj a c) (hl : ¬ Live T a) :
    (T.induce (Rest a)).IsTree ∧ Fintype.card (Rest a) + 1 = Fintype.card V := by
  refine ⟨⟨ht.connected.induce_compl_singleton_of_degree_eq_one
    (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
      ⟨c, ha, fun x hx => not_not.mp fun h => hl ⟨x,c,hx,ha,h⟩⟩), ht.isAcyclic.induce _⟩, ?_⟩
  have := Fintype.card_pos_iff.mpr ⟨a⟩
  rw [Fintype.card_compl_set, Set.card_singleton]
  omega

private lemma choose_leaf (T : SimpleGraph V) (ht : T.IsTree)
    [Nontrivial V] (h : ∀ z a b c, T.Adj z a → T.Adj z b → T.Adj z c →
      Live T a → Live T b → Live T c → a = b ∨ a = c ∨ b = c) :
    ∃ l r : V, T.Adj l r ∧ ¬ Live T l ∧ Thin T r := by
  let S : Set V := {x | Live T x}
  by_cases hn : Nonempty S
  · have hh : (T.induce S).IsTree :=
      ⟨⟨ht.connected.preconnected.induce_of_degree_eq_one fun v hv x hx y hy =>
        not_not.mp fun ne => hv ⟨x,y,hx,hy,ne⟩⟩, ht.isAcyclic.induce _⟩
    obtain ⟨r,hr⟩ : ∃ r : S, ∀ x y : S, (T.induce S).Adj r x →
        (T.induce S).Adj r y → x = y := by
      cases subsingleton_or_nontrivial S
      · exact ⟨hn.some,fun x y _ _ => Subsingleton.elim _ _⟩
      obtain ⟨r,hr⟩ := hh.exists_vert_degree_one_of_nontrivial
      obtain ⟨u,_,hu⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hr
      exact ⟨r,fun x y hx hy => (hu x hx).trans (hu y hy).symm⟩
    have lr : Live T r.val := r.property
    have lift (x) (e : Live T x ∨ x = r.val) : Live T x := e.elim id (· ▸ lr)
    have th : Thin T r.val := ⟨fun x y hx hy lx ly =>
      congrArg Subtype.val (hr ⟨x,lx⟩ ⟨y,ly⟩ hx hy), fun z a b c ha hb hc la lb lc =>
      h z a b c ha hb hc (lift _ la) (lift _ lb) (lift _ lc)⟩
    obtain ⟨x,y,hx,hy,ne⟩ := lr
    by_cases lx : Live T x
    · exact ⟨y,r,hy.symm,fun ly => ne (th.1 x y hx hy lx ly),th⟩
    · exact ⟨x,r,hx.symm,lx,th⟩
  · have dead (v : V) : ¬ Live T v := fun e => hn ⟨⟨v,e⟩⟩
    obtain ⟨v⟩ := ht.connected.nonempty
    obtain ⟨u,hu⟩ := ht.connected.preconnected.exists_adj_of_nontrivial v
    exact ⟨u,v,hu.symm,dead u,fun x _ _ _ e => (dead x e).elim,
      fun _ a b _ _ _ _ ea eb _ => Or.inl ((ea.resolve_left (dead a)).trans
        (eb.resolve_left (dead b)).symm)⟩

-- The same sign is used for the new edge and for the old degree weight.
-- Moving the root keeps the sign. Adding a side leaf switches it.
private def Rooted {U : Type} [Fintype U] [DecidableEq U] (T : SimpleGraph U)
    (r : U) (n : ℕ) : Prop :=
  ∃ (B : Digraph U) (b : Bool), B.IsOrientation T ∧
    ∀ {W : Type} [Fintype W] [DecidableEq W] (G : Digraph W),
      G.IsTournament → 2 * (2^n)^2 * moment G b (loadAt B G r) ≤ (Fintype.card W ^ (n+1))^2

private lemma step_arith {n m x y : ℕ} (h : 2 * (2^n)^2 * x ≤ (m ^ (n+1))^2)
    (h' : y ≤ m^2*x) : 2 * (2^n)^2 * y ≤ (m ^ (n+1+1))^2 :=
  (Nat.mul_le_mul_left _ h').trans <| by
    rw [mul_left_comm, pow_succ' m (n+1), mul_pow]
    exact Nat.mul_le_mul_left _ h

private lemma rooted_step (T : SimpleGraph V) {a : V} (c : Rest a) (ha : T.Adj a c.val)
    {n : ℕ} (h : Rooted (T.induce (Rest a)) c n) :
    Rooted T a (n+1) ∧ Rooted T c.val (n+1) := by
  obtain ⟨B,b,hB,hgood⟩ := h
  obtain ⟨D,hd,harc,hs⟩ := extend T a c.val ha B hB b
  refine ⟨⟨D,b,hd,fun G hg => ?_⟩, ⟨D,!b,hd,fun G hg => ?_⟩⟩
  · exact Eq.trans_le (by ring)
      (step_arith (hgood G hg) (advance G hg b _ _ (leaf_counts c D B G b harc hs).1))
  · exact Eq.trans_le (by ring)
      (step_arith (hgood G hg) (stay G hg b _ _ (leaf_counts c D B G b harc hs).2))

private lemma rooted (n : ℕ) : ∀ {U : Type} [Fintype U] [DecidableEq U]
    (T : SimpleGraph U) (r : U), Fintype.card U = n+1 →
    T.IsTree → Thin T r → Rooted T r n := by
  induction n with
  | zero =>
    intro U _ _ T r hc _ _
    have sub : Subsingleton U := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    refine ⟨⟨fun _ _ => False⟩,true,
      ⟨fun _ _ h => h.elim, fun x y h => (h.ne (Subsingleton.elim x y)).elim⟩, fun G hg => ?_⟩
    have hle (x) : loadAt ⟨fun _ _ => False⟩ G r x ≤ 1 := card_le_one.mpr fun f hf g hg => by
      simp at hf hg
      have e : f.toFun = g.toFun := funext fun y => by
        rw [Subsingleton.elim y r]
        exact hf.trans hg.symm
      cases f; cases g; congr
    simp only [pow_zero, one_pow, mul_one, zero_add, pow_one]
    exact (Nat.mul_le_mul_left 2 (sum_le_sum fun i _ =>
      mul_le_of_le_one_right' (pow_le_one' (hle i) 2))).trans (total G hg true)
  | succ n ih =>
    intro U _ _ T r hc ht h
    have nt : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    by_cases e : ∃ l, T.Adj r l ∧ ¬ Live T l
    · obtain ⟨l,hl,dead⟩ := e
      obtain ⟨ht',hc'⟩ := delete_leaf ht hl.symm dead
      exact (rooted_step T ⟨r,hl.ne⟩ hl.symm (ih _ _ (by omega) ht' (thin_stay h hl.ne))).2
    · have live (x : U) (hx : T.Adj r x) : Live T x := not_not.mp fun hn => e ⟨x,hx,hn⟩
      obtain ⟨u,hu⟩ := ht.connected.preconnected.exists_adj_of_nontrivial r
      obtain ⟨ht',hc'⟩ := delete_leaf ht hu fun ⟨x,y,hx,hy,ne⟩ =>
        ne (h.1 x y hx hy (live x hx) (live y hy))
      exact (rooted_step T ⟨u,hu.ne.symm⟩ hu
        (ih _ _ (by omega) ht' (thin_move h ⟨u,hu.ne.symm⟩ hu))).1

end OMA.P_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2_H2_R1_H2_R1_H1

open OMA.P_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2_H2_R1_H2_R1_H1 Finset in
theorem OMA.solution : OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2_H2_R1_H2_R1.H1 := by
  classical
  intro V _ _ T _ ht hsize h
  have nt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hsize
  obtain ⟨l,r,hl,dead,th⟩ := choose_leaf T ht h
  obtain ⟨ht',hc⟩ := delete_leaf ht hl dead
  obtain ⟨n,hn⟩ : ∃ n, Fintype.card (Rest l) = n + 1 := ⟨Fintype.card V - 2, by omega⟩
  obtain ⟨B,b,hB,hgood⟩ := rooted n _ _ hn ht' (thin_stay th hl.ne.symm)
  obtain ⟨D,hd,harc,hs⟩ := extend T l r hl B hB b
  refine ⟨D,hd,?_⟩
  intro W _ _ _ G _ hg
  have := ht.card_edgeFinset
  rw [show T.edgeFinset.card = n+1 by omega, show Fintype.card V = n+1+1 by omega]
  have le : D.homCount G ≤ ∑ y, deg G b y * loadAt B G ⟨r,hl.ne.symm⟩ y :=
    (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).trans_le
      (sum_le_sum fun y _ => (leaf_counts ⟨r,hl.ne.symm⟩ D B G b harc hs).2 y)
  exact (Nat.pow_le_pow_iff_left two_ne_zero).mp <| Eq.trans_le (by ring) <|
    step_arith (hgood G hg) ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left le 2)).trans
      (finish_bound G hg b _))
