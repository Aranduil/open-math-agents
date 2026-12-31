import OMAReductions.R_max_minimal_dominating_sets_R2
import Mathlib

/-!
Minimal dominating sets in graphs close to chordal graphs

Let G be a simple graph on n vertices. If deleting at most ⌊n/183⌋ vertices
can leave a chordal graph, then the sixth power of the number of inclusion-minimal
dominating sets of G is at most 15^n. Chordality here means that every nonempty
induced subgraph has a vertex whose neighbors form a clique.

Scope
This proves H1 of reduction R2. It settles neither H2 nor the full conjecture.

Credit
For chordal graphs, stronger bounds are known. Abu-Khzam and Heggernes proved
the bound 1.5214^n in Enumerating minimal dominating sets in chordal graphs
(2016). The proof below adapts their branching arguments around simplicial
vertices. They credit the exclusion of a simplicial vertex and its neighbor
from joint membership in a minimal dominating set to Couturier, Heggernes,
van ’t Hof and Kratsch, Minimal dominating sets in graph classes: Combinatorial
bounds and enumeration (2013). Golovach, Kratsch, Liedloff and Sayadi improved
the chordal bound to 1.5048^n in Enumeration and maximum number of minimal
dominating sets for chordal graphs (2019). No priority is claimed.

Outline
On a chordal graph, fix any subset of vertices as targets for domination.
Branching at successive layers of simplicial vertices bounds the number of
minimal sets dominating those targets by (7607/5000) raised to the graph order.
For a deletion set X of size k, set aside each selected vertex in X and each
selected vertex with a private witness in X. At most k vertices are set aside.
The rest minimally dominate the targets left uncovered outside X.
A weighted sum gives 125^k (7647/5000)^n, whose sixth power is at most 15^n
when 183k ≤ n.
-/

namespace ChordalDom

open Finset OMA.S_max_minimal_dominating_sets
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {U T D : Finset (Fin n)}
  {F : Finset (Finset (Fin n))} {s v w x y z : Fin n}

def Hit (G : SimpleGraph (Fin n)) (x y : Fin n) : Prop := x = y ∨ G.Adj x y

theorem selfHit (x : Fin n) : Hit G x x := Or.inl rfl

theorem Hit.rev (h : Hit G x y) : Hit G y x :=
  h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)

def SimpAt (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (s : Fin n) : Prop :=
  ∀ x ∈ U, Hit G x s → ∀ y ∈ U, Hit G y s → Hit G x y

def ChordalOn (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) : Prop :=
  ∀ V ⊆ U, V.Nonempty → ∃ s ∈ V, SimpAt G V s

def Valid (G : SimpleGraph (Fin n)) (U T D : Finset (Fin n)) : Prop :=
  D ⊆ U ∧ (∀ t ∈ T, ∃ d ∈ D, Hit G d t) ∧
    ∀ d ∈ D, ∃ t ∈ T, Hit G d t ∧ ∀ e ∈ D, Hit G e t → e = d

noncomputable def residual (G : SimpleGraph (Fin n)) (T P : Finset (Fin n)) : Finset (Fin n) :=
  T.filter fun t => ∀ p ∈ P, ¬ Hit G p t

theorem cut_sub {R : Finset (Fin n)} (h : T ⊆ U) : T \ R ⊆ U \ R :=
  fun _ he => mem_sdiff.mpr ⟨h (mem_sdiff.mp he).1,(mem_sdiff.mp he).2⟩

theorem Valid.trim {R P : Finset (Fin n)} (h : Valid G U T D) (hp : D ∩ R = P)
    (hr : ∀ t ∈ T, t ∈ R → (∃ p ∈ P, Hit G p t) ∨
       ∃ u ∈ T, u ∉ R ∧ ∀ e ∈ U, e ∉ R → Hit G e u → Hit G e t)
    (hpr : ∀ t ∈ T, t ∈ R → (∀ p ∈ P, ¬ Hit G p t) → P = ∅) :
    Valid G (U \ R) (residual G (T \ R) P) (D \ R) := by
  subst P
  refine ⟨cut_sub h.1, ?_, ?_⟩
  · intro t ht
    obtain ⟨ht, hn⟩ := mem_filter.mp ht
    obtain ⟨d, hd, hdt⟩ := h.2.1 t (mem_sdiff.mp ht).1
    exact ⟨d, mem_sdiff.mpr ⟨hd, fun hr' => hn d (mem_inter.mpr ⟨hd, hr'⟩) hdt⟩, hdt⟩
  intro d hd
  obtain ⟨hd, hdR⟩ := mem_sdiff.mp hd
  obtain ⟨t, ht, hdt, hu⟩ := h.2.2 d hd
  have hn : ∀ p ∈ D ∩ R, ¬ Hit G p t := by
    intro p hp hpt
    obtain ⟨hp, hpR⟩ := mem_inter.mp hp
    exact hdR (hu p hp hpt ▸ hpR)
  by_cases htR : t ∈ R
  · rcases hr t ht htR with ⟨p, hp, hpt⟩ | ⟨u, hut, hur, he⟩
    · exact (hn p hp hpt).elim
    have h0 := hpr t ht htR hn
    have out : ∀ e ∈ D, e ∉ R := fun e he' herr =>
      (notMem_empty e) (h0 ▸ mem_inter.mpr ⟨he', herr⟩)
    obtain ⟨f, hf, hfu⟩ := h.2.1 u hut
    have eq := hu f hf (he f (h.1 hf) (out f hf) hfu)
    refine ⟨u, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hut, hur⟩, by simp [h0]⟩, eq ▸ hfu, ?_⟩
    intro e he' heu
    obtain ⟨he', her⟩ := mem_sdiff.mp he'
    exact hu e he' (he e (h.1 he') her heu)
  · exact ⟨t, mem_filter.mpr ⟨mem_sdiff.mpr ⟨ht, htR⟩, hn⟩, hdt,
      fun e he => hu e (mem_sdiff.mp he).1⟩

def rate : ℚ := 7607 / 5000
def cost (m k : ℕ) : ℚ := rate ^ m / rate ^ k

theorem rate_one : 1 ≤ rate := by norm_num [rate]

theorem cost_eq {m k : ℕ} (h : k ≤ m) : cost m k = rate ^ (m - k) := by
  have hr : 0 < rate := by norm_num [rate]
  unfold cost
  apply (div_eq_iff (by positivity : rate ^ k ≠ 0)).mpr
  rw [← pow_add, Nat.sub_add_cancel h]

structure Bad (G : SimpleGraph (Fin n)) (U T : Finset (Fin n))
    (F : Finset (Finset (Fin n))) : Prop where
  sub : T ⊆ U
  ok : ∀ D ∈ F, Valid G U T D
  big : rate ^ U.card < (F.card : ℚ)
  ih : ∀ V ⊆ U, V.card < U.card → ∀ W ⊆ V, ∀ A : Finset (Finset (Fin n)),
    (∀ D ∈ A, Valid G V W D) → (A.card : ℚ) ≤ rate ^ V.card

theorem Bad.bound (b : Bad G U T F) {R P : Finset (Fin n)}
    (hR : R ⊆ U) (hpos : R.Nonempty)
    (p : Finset (Fin n) → Prop) [DecidablePred p]
    (hP : ∀ D ∈ F, p D → D ∩ R = P)
    (hr : ∀ t ∈ T, t ∈ R → (∃ a ∈ P, Hit G a t) ∨
       ∃ u ∈ T, u ∉ R ∧ ∀ e ∈ U, e ∉ R → Hit G e u → Hit G e t)
    (hpr : ∀ t ∈ T, t ∈ R → (∀ a ∈ P, ¬ Hit G a t) → P = ∅) :
    ((F.filter p).card : ℚ) ≤ cost U.card R.card := by
  let f := fun D : Finset (Fin n) => D \ R
  have lt : (U \ R).card < U.card := by
    rw [card_sdiff_of_subset hR]
    have hpo := card_pos.mpr hpos
    have hle := card_le_card hR
    omega
  have sub : residual G (T \ R) P ⊆ U \ R :=
    (filter_subset _ _).trans (cut_sub b.sub)
  have hh := b.ih _ sdiff_subset lt _ sub ((F.filter p).image f) (by
    intro E hE
    obtain ⟨D, hd, rfl⟩ := mem_image.mp hE
    obtain ⟨hd, hpd⟩ := mem_filter.mp hd
    exact (b.ok D hd).trim (hP D hd hpd) hr hpr)
  have inj : Set.InjOn f ↑(F.filter p) := by
    intro A hA B hB heq
    obtain ⟨ha, hpa⟩ := mem_filter.mp hA
    obtain ⟨hb, hpb⟩ := mem_filter.mp hB
    change A \ R = B \ R at heq
    calc
      A = A \ R ∪ A ∩ R := (sdiff_union_inter A R).symm
      _ = B \ R ∪ B ∩ R := by rw [heq, hP A ha hpa, hP B hb hpb]
      _ = B := sdiff_union_inter B R
  rw [card_image_of_injOn inj, card_sdiff_of_subset hR] at hh
  rwa [cost_eq (card_le_card hR)]

def Blocks (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (x y : Fin n) : Prop :=
  (y ∈ T → Hit G x y) ∧ ((∀ t ∈ T, Hit G y t → Hit G x t) ∨
    (∀ t ∈ T, Hit G x t → Hit G y t))

theorem Valid.unique (h : Valid G U T D) (hx : x ∈ D) (hy : y ∈ D)
    (hb : Blocks G T x y) : y = x := by
  rcases hb.2 with h1|h2
  · obtain ⟨t, ht, hy', hu⟩ := h.2.2 y hy
    exact (hu x hx (h1 t ht hy')).symm
  · obtain ⟨t, ht, hx', hu⟩ := h.2.2 x hx
    exact hu y hy (h2 t ht hx')

theorem Bad.take (b : Bad G U T F) {R : Finset (Fin n)}
    (hR : R ⊆ U) (hx : x ∈ R) (hb : ∀ y ∈ R, y ≠ x → Blocks G T x y) :
    ((F.filter fun D => x ∈ D).card : ℚ) ≤ cost U.card R.card := by
  have cov : ∀ t ∈ T, t ∈ R → Hit G x t := by
    intro t ht htr
    by_cases h : t = x
    · exact Or.inl h.symm
    exact (hb t htr h).1 ht
  apply b.bound (P := {x}) hR ⟨x,hx⟩ (fun D => x ∈ D)
  · intro D hd hxd
    ext y
    rw [mem_inter, mem_singleton]
    constructor
    · rintro ⟨hy, hyr⟩
      by_contra h
      exact h ((b.ok D hd).unique hxd hy (hb y hyr h))
    · rintro rfl
      exact ⟨hxd, hx⟩
  · exact fun t ht htr => .inl ⟨x, mem_singleton_self _, cov t ht htr⟩
  · exact fun t ht htr hn => (hn x (mem_singleton_self _) (cov t ht htr)).elim

def Free (G : SimpleGraph (Fin n)) (U T : Finset (Fin n)) (x : Fin n) : Prop :=
  x ∈ T → ∃ v ∈ T, v ≠ x ∧ ∀ e ∈ U, Hit G e v → Hit G e x

theorem Bad.skip (b : Bad G U T F) (hx : x ∈ U) (h : Free G U T x) :
    ((F.filter fun D => x ∉ D).card : ℚ) ≤ cost U.card 1 := by
  rw [← card_singleton x]
  apply b.bound (P := ∅) (singleton_subset_iff.mpr hx) (singleton_nonempty _) (fun D => x ∉ D)
  · intro D _ hd
    ext y
    simp only [mem_inter,mem_singleton,notMem_empty,iff_false]
    rintro ⟨hy,rfl⟩
    exact hd hy
  · intro t ht htr
    obtain rfl := mem_singleton.mp htr
    obtain ⟨v,hv,hn,he⟩ := h ht
    exact .inr ⟨v,hv,by simpa using hn,fun e he' _ => he e he'⟩
  · exact fun _ _ _ _ => rfl

theorem cover2 {p q : Finset (Fin n) → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ D ∈ F, p D ∨ q D) :
    (F.card : ℚ) ≤ ((F.filter p).card : ℚ) + ((F.filter q).card : ℚ) := by
  have hs : F ⊆ F.filter p ∪ F.filter q := by
    intro d hd
    simp only [mem_union, mem_filter, hd, true_and]
    exact h d hd
  exact_mod_cast (card_le_card hs).trans (card_union_le _ _)

theorem cover3 {p q r : Finset (Fin n) → Prop} [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (h : ∀ D ∈ F, p D ∨ q D ∨ r D) :
    (F.card : ℚ) ≤ ((F.filter p).card : ℚ) + ((F.filter q).card : ℚ) +
        ((F.filter r).card : ℚ) := by
  have hs : F ⊆ F.filter p ∪ F.filter q ∪ F.filter r := by
    intro d hd
    simp only [mem_union, mem_filter, hd, true_and, or_assoc]
    exact h d hd
  exact_mod_cast (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

theorem costs (m : ℕ) :
    cost m 1 + cost m 3 ≤ rate ^ m ∧ cost m 2 + cost m 2 ≤ rate ^ m ∧
    cost m 2 + cost m 3 + cost m 3 ≤ rate ^ m ∧
    cost m 2 + cost m 5 + cost m 2 ≤ rate ^ m := by
  have h : 0 ≤ rate ^ m := pow_nonneg (by norm_num [rate]) _
  unfold cost
  simp only [div_eq_mul_inv, ← mul_add]
  refine ⟨?_,?_,?_,?_⟩ <;> apply mul_le_of_le_one_right h <;> norm_num [rate]

theorem Bad.triple (b : Bad G U T F) (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hf : Free G U T x)
    (hby : Blocks G T x y) (hbz : Blocks G T x z) : False := by
  have h := b.take (R := {x,y,z}) (by simp [insert_subset_iff,hx,hy,hz]) (mem_insert_self x _) (by
    intro t ht hne
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · contradiction
    · exact hby
    · exact hbz)
  rw [show ({x,y,z} : Finset _).card = 3 by simp [hxy,hxz,hyz]] at h
  have le := cover2 (F := F) (p := fun D => x ∉ D) (q := fun D => x ∈ D)
    (fun D _ => or_iff_not_imp_left.mpr fun hn => not_not.mp hn)
  exact (not_lt_of_ge ((le.trans (add_le_add (b.skip hx hf) h)).trans (costs _).1)) b.big


theorem SimpAt.block (h : SimpAt G U s) (ht : T ⊆ U) (hx : x ∈ U)
    (hxs : Hit G x s) : Blocks G T x s :=
  ⟨fun _ => hxs, .inl fun t hT he => h x hx hxs t (ht hT) he.rev⟩

theorem SimpAt.back (h : SimpAt G U s) (ht : T ⊆ U) (hx : x ∈ U)
    (hxs : Hit G x s) : Blocks G T s x :=
  ⟨fun _ => hxs.rev, .inr fun t hT he => h x hx hxs t (ht hT) he.rev⟩

theorem SimpAt.free (h : SimpAt G U s) (hs : s ∈ T) (hx : x ∈ U)
    (hxs : Hit G x s) (hne : s ≠ x) : Free G U T x :=
  fun _ => ⟨s,hs,hne,fun e he hes => h e he hes x hx hxs⟩

theorem keep_all {p : Finset (Fin n) → Prop} [DecidablePred p]
    (h : ∀ D ∈ F, p D) : F.filter p = F :=
  Finset.ext fun d => mem_filter.trans ⟨And.left,fun hd => ⟨hd,h d hd⟩⟩

theorem Bad.nontrivial (b : Bad G U T F) (hs : s ∈ U) :
    ∃ x ∈ U, x ≠ s ∧ Hit G x s := by
  by_contra h
  push Not at h
  have small : cost U.card 1 ≤ rate ^ U.card := by
    have hr := rate_one
    rw [cost, pow_one]
    exact div_le_self (pow_nonneg (by norm_num [rate]) _) hr
  by_cases hst : s ∈ T
  · have hb := b.take (R := {s}) (singleton_subset_iff.mpr hs)
      (mem_singleton_self s) (by simp)
    have he : (F.filter fun D => s ∈ D) = F := by
      apply keep_all
      intro D hd
      obtain ⟨e,he,het⟩ := (b.ok D hd).2.1 s hst
      by_cases hh : e = s
      · exact hh ▸ he
      · exact (h e ((b.ok D hd).1 he) hh het).elim
    rw [he, card_singleton] at hb
    exact (not_lt_of_ge (hb.trans small)) b.big
  · have hb := b.skip hs (fun hh => (hst hh).elim)
    have he : (F.filter fun D => s ∉ D) = F := by
      apply keep_all
      intro D hd hsd
      obtain ⟨t, ht, hh, _⟩ := (b.ok D hd).2.2 s hsd
      exact h t (b.sub ht) (fun e => hst (e ▸ ht)) hh.rev
    rw [he] at hb
    exact (not_lt_of_ge (hb.trans small)) b.big

theorem Bad.other (b : Bad G U T F) (h : SimpAt G U s) (hs : s ∈ T)
    (hx : x ∈ U) (hne : s ≠ x) (hh : Hit G x s) :
    ∃ y ∈ U, y ≠ s ∧ y ≠ x ∧ Hit G y s := by
  by_contra hn
  push Not at hn
  have h1 := b.take (R := {s,x}) (by simp [insert_subset_iff,hx, b.sub hs]) (mem_insert_self s _) (by
    intro y hy hy'
    have eq : y = x := (mem_singleton.mp ((mem_insert.mp hy).resolve_left hy'))
    exact eq.symm ▸ h.back b.sub hx hh)
  have h2 := b.take (R := {x,s}) (by simp [insert_subset_iff,hx, b.sub hs]) (mem_insert_self x _) (by
    intro y hy hy'
    have eq : y = s := mem_singleton.mp ((mem_insert.mp hy).resolve_left hy')
    subst y
    exact h.block b.sub hx hh)
  rw [show ({s,x} : Finset _).card = 2 by simp [hne]] at h1
  rw [show ({x,s} : Finset _).card = 2 by simp [Ne.symm hne]] at h2
  have le := cover2 (F := F) (p := fun D => s ∈ D) (q := fun D => x ∈ D) (by
    intro D hd
    obtain ⟨e,he,het⟩ := (b.ok D hd).2.1 s hs
    by_cases he1 : e = s
    · exact .inl (he1 ▸ he)
    by_cases he2 : e = x
    · exact .inr (he2 ▸ he)
    exact (hn e ((b.ok D hd).1 he) he1 he2 het).elim)
  exact (not_lt_of_ge ((le.trans (add_le_add h1 h2)).trans (costs _).2.1)) b.big

theorem Bad.leaf (b : Bad G U T F) (h : SimpAt G U s) (hs : s ∈ U) (hst : s ∉ T)
    (hx : x ∈ U) (hne : s ≠ x) (hh : Hit G x s) :
    ∀ y ∈ U, Hit G y s → y ≠ s → y = x := by
  intro y hy hyh hys
  by_contra hyx
  exact b.triple hs hx hy hne hys.symm (fun e => hyx e.symm) (fun e => (hst e).elim)
    (h.back b.sub hx hh) (h.back b.sub hy hyh)

theorem Bad.one (b : Bad G U T F) (hx : x ∈ U) (hs : s ∈ U) (hy : y ∈ U)
    (h : SimpAt G U s) (h' : SimpAt G U y) (hxs : x ≠ s) (hxy : x ≠ y)
    (h1 : Hit G x s) (h2 : Hit G x y) : s = y := by
  by_contra hne
  have nf : ¬ Free G U T x := fun hf =>
    b.triple hx hs hy hxs hxy hne hf (h.block b.sub hx h1) (h'.block b.sub hx h2)
  have ns : s ∉ T := fun e => nf (h.free e hx h1 hxs.symm)
  have ny : y ∉ T := fun e => nf (h'.free e hx h2 hxy.symm)
  apply b.triple hs hx hy hxs.symm hne hxy (fun e => (ns e).elim) (h.back b.sub hx h1)
  refine ⟨fun e => (ny e).elim, .inl ?_⟩
  intro t ht hyt
  have eq := b.leaf h' hy ny hx hxy.symm h2 t (b.sub ht) hyt.rev (fun e => ny (e ▸ ht))
  exact eq.symm ▸ h1.rev

noncomputable def inner (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) :=
  U.filter fun s => ¬ SimpAt G U s

theorem inside : inner G U ⊆ U := filter_subset _ _

theorem outer (hv : v ∈ inner G U) (h : SimpAt G (inner G U) v) :
    ∃ s ∈ U, SimpAt G U s ∧ s ≠ v ∧ Hit G v s := by
  by_contra hn
  push Not at hn
  have sub : ∀ x ∈ U, Hit G x v → x ∈ inner G U := by
    intro x hx hxv
    refine mem_filter.mpr ⟨hx,fun h => ?_⟩
    by_cases he : x = v
    · exact (mem_filter.mp hv).2 (he ▸ h)
    exact hn x hx h he hxv.rev
  exact (mem_filter.mp hv).2 (fun x hx hxv y hy hyv =>
    h x (sub x hx hxv) hxv y (sub y hy hyv) hyv)

theorem Bad.targets (b : Bad G U T F) (hs : s ∈ U) :
    ∃ t ∈ T, Hit G s t := by
  by_contra hn
  push Not at hn
  have hb := b.skip hs (fun hh => (hn s hh (selfHit _)).elim)
  have he : (F.filter fun D => s ∉ D) = F := by
    apply keep_all
    intro D hd hsd
    obtain ⟨t,ht,hh,_⟩ := (b.ok D hd).2.2 s hsd
    exact hn t ht hh
  rw [he,cost,pow_one] at hb
  have hr := rate_one
  exact (not_lt_of_ge (hb.trans (div_le_self (pow_nonneg (by norm_num [rate]) _) hr))) b.big

theorem Bad.toInner (b : Bad G U T F) (h : SimpAt G U s) (ht : s ∈ T)
    (hv : v ∈ U) (hne : s ≠ v) (hvs : Hit G v s) : v ∈ inner G U := by
  obtain ⟨y,hy,hys,hyv,hh⟩ := b.other h ht hv hne hvs
  exact mem_filter.mpr ⟨hv, fun h' => hne
    (b.one hy (b.sub ht) hv h h' hys hyv hh (h y hy hh v hv hvs))⟩

structure Stem (G : SimpleGraph (Fin n)) (U T : Finset (Fin n)) (v s : Fin n) : Prop where
  hv : v ∈ inner G U
  hs : s ∈ U
  hst : s ∉ T
  hvt : v ∈ T
  ne : s ≠ v
  hit : Hit G v s
  sim : SimpAt G U s
  mid : SimpAt G (inner G U) v
  link : ∀ e ∈ U, e ≠ s → Hit G e v → e ∈ inner G U

theorem Bad.stem (b : Bad G U T F) (hv : v ∈ inner G U) (h : SimpAt G (inner G U) v) :
    ∃ s, Stem G U T v s := by
  obtain ⟨s,hs,hh,ne,hit⟩ := outer hv h
  have link : ∀ e ∈ U, e ≠ s → Hit G e v → e ∈ inner G U := by
    intro e he hes hev
    refine mem_filter.mpr ⟨he,fun simpE => ?_⟩
    by_cases heq : v = e
    · exact (mem_filter.mp hv).2 (heq.symm ▸ simpE)
    exact hes (b.one (inside hv) he hs simpE hh heq ne.symm hev.rev hit)
  have ns : s ∉ T := by
    intro ht
    obtain ⟨x,hx,hxs,hxv,hxs'⟩ := b.other hh ht (inside hv) ne hit
    have hxv' := hh x hx hxs' v (inside hv) hit
    apply b.triple hx hs (inside hv) hxs hxv ne (hh.free ht hx hxs' hxs.symm)
      (hh.block b.sub hx hxs')
    refine ⟨fun _ => hxv',.inl ?_⟩
    intro t ht' hvt
    by_cases e : t = s
    · exact e.symm ▸ hxs'
    exact h x (link x hx hxs hxv') hxv' t (link t (b.sub ht') e hvt.rev) hvt.rev
  obtain ⟨t,ht,hst⟩ := b.targets hs
  have eq := b.leaf hh hs ns (inside hv) ne hit t (b.sub ht) hst.rev (fun e => ns (e ▸ ht))
  exact ⟨s,hv,hs,ns,eq ▸ ht,ne,hit,hh,h,link⟩

theorem Stem.out (a : Stem G U T v s) : s ∉ inner G U :=
  fun h => (mem_filter.mp h).2 a.sim

theorem Stem.diff (a : Stem G U T v s) (hw : w ∈ inner G U) : s ≠ w :=
  fun e => a.out (e.symm ▸ hw)

theorem Stem.block (a : Stem G U T v s) (sub : T ⊆ U)
    (hw : w ∈ inner G U) (hh : Hit G w v) :
    Blocks G T w s ∧ Blocks G T w v := by
  constructor
  · refine ⟨fun e => (a.hst e).elim, .inl ?_⟩
    intro t ht hst
    exact a.mid w hw hh t (a.link t (sub ht) (fun e => a.hst (e ▸ ht))
      (a.sim t (sub ht) hst.rev v (inside a.hv) a.hit))
      (a.sim t (sub ht) hst.rev v (inside a.hv) a.hit)
  · refine ⟨fun _ => hh, .inl ?_⟩
    intro t ht hvt
    exact a.mid w hw hh t (a.link t (sub ht) (fun e => a.hst (e ▸ ht)) hvt.rev) hvt.rev

theorem Bad.notFree (b : Bad G U T F) (a : Stem G U T v s)
    (hw : w ∈ inner G U) (hne : w ≠ v) (hh : Hit G w v) : ¬ Free G U T w :=
  fun hf => b.triple (inside hw) a.hs (inside a.hv) (a.diff hw).symm hne a.ne hf
    (a.block b.sub hw hh).1 (a.block b.sub hw hh).2

theorem Bad.branch (b : Bad G U T F) (a : Stem G U T v s)
    {i j : ℕ}
    (h1 : ((F.filter fun D => w ∈ D).card : ℚ) ≤ cost U.card i)
    (h2 : ((F.filter fun D => s ∉ D ∧ w ∉ D).card : ℚ) ≤ cost U.card j)
    (hc : cost U.card 2 + cost U.card i + cost U.card j ≤ rate ^ U.card) : False := by
  have h0 := b.take (R := {s,v}) (by simp [insert_subset_iff,a.hs,inside a.hv])
    (mem_insert_self s _) (by
      intro y hy hys
      have eq : y = v := mem_singleton.mp ((mem_insert.mp hy).resolve_left hys)
      subst y
      exact a.sim.back b.sub (inside a.hv) a.hit)
  rw [show ({s,v} : Finset _).card = 2 by simp [a.ne]] at h0
  have le := cover3 (F := F) (p := fun D => s ∈ D) (q := fun D => w ∈ D)
    (r := fun D => s ∉ D ∧ w ∉ D) (by
      intro D _
      by_cases h : s ∈ D
      · exact .inl h
      by_cases k : w ∈ D
      · exact .inr (.inl k)
      exact .inr (.inr ⟨h,k⟩))
  exact (not_lt_of_ge ((le.trans (add_le_add (add_le_add h0 h1) h2)).trans hc)) b.big

theorem Bad.second (b : Bad G U T F) (a : Stem G U T v s)
    (hw : w ∈ inner G U) (hne : w ≠ v) (hh : Hit G w v) :
    ∃ x ∈ inner G U, x ≠ v ∧ x ≠ w ∧ Hit G x v := by
  by_contra hn
  push Not at hn
  have hwU := inside hw
  have hvU := inside a.hv
  have hR : ({w,s,v} : Finset _) ⊆ U := by simp [insert_subset_iff,hwU,a.hs,hvU]
  have h3 : ({w,s,v} : Finset _).card = 3 := by simp [(a.diff hw).symm,hne,a.ne]
  have h1 := b.take hR (mem_insert_self w _) (by
    intro y hy hyw
    simp only [mem_insert, mem_singleton] at hy
    rcases hy.resolve_left hyw with rfl|rfl
    · exact (a.block b.sub hw hh).1
    · exact (a.block b.sub hw hh).2)
  have cov : ∀ t ∈ T, t ∈ ({w,s,v} : Finset _) → Hit G v t := by
    intro t _ ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact hh.rev
    · exact a.hit
    · exact selfHit _
  have h2 := b.bound (P := {v}) hR ⟨w,mem_insert_self _ _⟩ (fun D => s ∉ D ∧ w ∉ D)
    (by
      intro D hd h
      obtain ⟨e,he,het⟩ := (b.ok D hd).2.1 v a.hvt
      have ev : e = v := by
        by_contra nev
        exact hn e (a.link e ((b.ok D hd).1 he) (fun eq => h.1 (eq ▸ he)) het)
          nev (fun eq => h.2 (eq ▸ he)) het
      have hv : v ∈ D := ev ▸ he
      ext y
      simp only [mem_inter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨hy,rfl|rfl|rfl⟩
        · exact (h.2 hy).elim
        · exact (h.1 hy).elim
        · rfl
      · rintro rfl
        exact ⟨hv,.inr (.inr rfl)⟩)
    (fun t ht htr => .inl ⟨v,mem_singleton_self _,cov t ht htr⟩)
    (fun t ht htr hp => (hp v (mem_singleton_self _) (cov t ht htr)).elim)
  rw [h3] at h1 h2
  exact b.branch a (w := w) h1 h2 (costs _).2.2.1

theorem Bad.five (b : Bad G U T F) (a : Stem G U T v s)
    (hw : w ∈ inner G U) (hne : w ≠ v) (hh : Hit G w v)
    (hx : x ∈ inner G U) (hxv : x ≠ v) (hxw : x ≠ w)
    (hy : y ∈ U) (hyo : y ∉ inner G U) (hys : y ≠ s)
    (bx : Blocks G T w x) (by' : Blocks G T w y) : False := by
  have hvU := inside a.hv
  have hyx : y ≠ x := fun e => hyo (e.symm ▸ hx)
  have hyv : y ≠ v := fun e => hyo (e.symm ▸ a.hv)
  have hyw : y ≠ w := fun e => hyo (e.symm ▸ hw)
  have hR : ({w,s,v,x,y} : Finset _) ⊆ U := by simp [insert_subset_iff,inside hw,a.hs,hvU,inside hx,hy]
  have h5 : ({w,s,v,x,y} : Finset _).card = 5 := by
    simp [(a.diff hw).symm,hne,hxw.symm,hyw.symm,a.ne,a.diff hx,hys.symm,
      hxv.symm,hyv.symm,hyx.symm]
  have h1 := b.take hR (mem_insert_self w _) (by
    intro z hz hzw
    simp only [mem_insert, mem_singleton] at hz
    rcases hz.resolve_left hzw with rfl|rfl|rfl|rfl
    · exact (a.block b.sub hw hh).1
    · exact (a.block b.sub hw hh).2
    · exact bx
    · exact by')
  have h2 := b.bound (P := ∅) (R := {s,w}) (by simp [insert_subset_iff,a.hs,inside hw])
    ⟨s,mem_insert_self _ _⟩ (fun D => s ∉ D ∧ w ∉ D)
    (by
      intro D _ h
      ext z
      simp only [mem_inter,mem_insert,mem_singleton,notMem_empty,iff_false]
      rintro ⟨hz,rfl|rfl⟩
      · exact h.1 hz
      · exact h.2 hz)
    (by
      intro t ht htr
      simp only [mem_insert,mem_singleton] at htr
      have et : t = w := htr.resolve_left (fun eq => a.hst (eq ▸ ht))
      subst t
      refine .inr ⟨v,a.hvt,by simp [a.ne.symm,hne.symm],?_⟩
      intro e he her hev
      exact a.mid e (a.link e he (fun eq => her (mem_insert.mpr (.inl eq))) hev) hev w hw hh)
    (fun _ _ _ _ => rfl)
  rw [h5] at h1
  rw [show ({s,w} : Finset _).card = 2 by simp [a.diff hw]] at h2
  exact b.branch a (w := w) h1 h2 (costs _).2.2.2

theorem Bad.midOne (b : Bad G U T F) (a : Stem G U T v s)
    (hw : w ∈ inner G U) (hne : w ≠ v) (hh : Hit G w v)
    (hx : x ∈ inner G U) (hxw : x ≠ w) (hxv : x ≠ v) (hwx : Hit G w x) :
    x ∈ inner G (inner G U) := by
  refine mem_filter.mpr ⟨hx,fun h => ?_⟩
  obtain ⟨y,d⟩ := b.stem hx h
  have hys : y ≠ s := by
    intro eq
    subst y
    exact hxv (b.leaf a.sim a.hs a.hst (inside a.hv) a.ne a.hit x (inside hx) d.hit d.ne.symm)
  exact b.five a hw hne hh hx hxv hxw d.hs d.out hys
    (d.block b.sub hw hwx).2 (d.block b.sub hw hwx).1

theorem Bad.deep (b : Bad G U T F) (a : Stem G U T v s)
    (hw : w ∈ inner G U) (hne : w ≠ v) (hh : Hit G w v) :
    w ∈ inner G (inner G U) := by
  obtain ⟨x,hx,hxv,hxw,hxv'⟩ := b.second a hw hne hh
  exact b.midOne a hx hxv hxv' hw hxw.symm hne (a.mid x hx hxv' w hw hh)

theorem Bad.last (b : Bad G U T F) (hw : w ∈ inner G (inner G U))
    (h : SimpAt G (inner G (inner G U)) w) : False := by
  obtain ⟨v,hv,hv',hvw,hwv⟩ := outer hw h
  obtain ⟨s,a⟩ := b.stem hv hv'
  have hwB := inside hw
  have hwU := inside hwB
  obtain ⟨x,hx,hxv,hxw,hxv'⟩ := b.second a hwB hvw.symm hwv
  have hxc := b.deep a hx hxv hxv'
  have hxw' := hv' x hx hxv' w hwB hwv
  have inclu : ∀ t ∈ inner G U, Hit G t w → Hit G t x := by
    intro t ht htw
    by_cases he : t = w
    · exact he.symm ▸ hxw'.rev
    by_cases he' : t = v
    · exact he'.symm ▸ hxv'.rev
    exact h t (b.midOne a hwB hvw.symm hwv ht he he' htw.rev) htw x hxc hxw'
  have nf := b.notFree a hwB hvw.symm hwv
  have wt : w ∈ T := by
    by_contra hn
    exact nf (fun e => (hn e).elim)
  have nt : ∀ t ∈ T, Hit G t w → t ∈ inner G U := by
    intro t ht htw
    by_cases eq : t = w
    · exact eq.symm ▸ hwB
    exact mem_filter.mpr ⟨b.sub ht,fun hh => nf (hh.free ht hwU htw.rev eq)⟩
  have bw : Blocks G T x w :=
    ⟨fun _ => hxw',.inl fun t ht hwt => (inclu t (nt t ht hwt.rev) hwt.rev).rev⟩
  apply b.notFree a hx hxv hxv'
  intro _
  refine ⟨w,wt,hxw.symm,?_⟩
  intro y hy hyw
  by_cases yy : y ∈ inner G U
  · exact inclu y yy hyw
  have ny : y ∉ T := fun e => yy (nt y e hyw)
  have sy : SimpAt G U y := by
    by_contra e
    exact yy (mem_filter.mpr ⟨hy,e⟩)
  have yw : y ≠ w := fun e => yy (e.symm ▸ hwB)
  have ys : y ≠ s := by
    intro eq
    subst y
    exact hvw.symm (b.leaf a.sim a.hs a.hst (inside hv) a.ne a.hit w hwU hyw.rev (a.diff hwB).symm)
  refine (b.five a hx hxv hxv' hwB hvw.symm hxw.symm hy yy ys bw ?_).elim
  refine ⟨fun e => (ny e).elim, .inl ?_⟩
  intro t ht hyt
  have eq := b.leaf sy hy ny hwU yw hyw.rev t (b.sub ht) hyt.rev (fun e => ny (e ▸ ht))
  exact eq.symm ▸ hxw'

theorem Bad.impossible (b : Bad G U T F) (hc : ChordalOn G U) : False := by
  have hU : U.Nonempty := by
    by_contra hh
    have h0 := not_nonempty_iff_eq_empty.mp hh
    have hs : F ⊆ {∅} := by
      intro D hD
      have sub := (b.ok D hD).1
      rw [h0] at sub
      exact mem_singleton.mpr (subset_empty.mp sub)
    have hle : (F.card : ℚ) ≤ 1 := by
      have hle := card_le_card hs
      rw [card_singleton] at hle
      exact_mod_cast hle
    exact (not_lt_of_ge (hle.trans (one_le_pow₀ rate_one))) b.big
  obtain ⟨u,hu⟩ := hU
  obtain ⟨t,ht,_⟩ := b.targets hu
  have hB : (inner G U).Nonempty := by
    by_cases hh : SimpAt G U t
    · obtain ⟨x,hx,hxt,hxt'⟩ := b.nontrivial (b.sub ht)
      exact ⟨x,b.toInner hh ht hx hxt.symm hxt'⟩
    exact ⟨t,mem_filter.mpr ⟨b.sub ht,hh⟩⟩
  obtain ⟨v,hv,h⟩ := hc _ inside hB
  obtain ⟨s,a⟩ := b.stem hv h
  have hC : (inner G (inner G U)).Nonempty := by
    by_contra hn
    have only : ∀ y ∈ U, Hit G y v → y = s ∨ y = v := by
      intro y hy hyv
      by_cases e : y = s
      · exact .inl e
      exact .inr (Classical.byContradiction fun ne => hn ⟨y,b.deep a (a.link y hy e hyv) ne hyv⟩)
    apply (mem_filter.mp hv).2
    intro x hx hxv y hy hyv
    rcases only x hx hxv with rfl|rfl
    · rcases only y hy hyv with rfl|rfl
      · exact selfHit _
      · exact a.hit.rev
    · exact hyv.rev
  obtain ⟨w,hw,hw'⟩ := hc _ (inside.trans inside) hC
  exact b.last hw hw'

theorem partial_bound (hc : ChordalOn G U) (ht : T ⊆ U) (hf : ∀ D ∈ F, Valid G U T D) :
    (F.card : ℚ) ≤ rate ^ U.card := by
  induction U using Finset.strongInductionOn generalizing F T with
  | _ U ih =>
    by_contra h
    push Not at h
    refine Bad.impossible (F := F) (T := T) ⟨ht,hf,h,?_⟩ hc
    intro V hV hlt W hW A hA
    exact ih V ⟨hV, by
      intro h'
      exact (not_le_of_gt hlt) (card_le_card h')⟩ (fun Z hZ => hc Z (hZ.trans hV)) hW hA

theorem dominates_hit :
    Dominates G D ↔ ∀ t, ∃ d ∈ D, Hit G d t := by
  constructor
  · intro h t
    rcases h t with ht | ⟨d,hd,ha⟩
    · exact ⟨t,ht,selfHit t⟩
    · exact ⟨d,hd,.inr ha⟩
  · intro h t
    obtain ⟨d,hd,hdt⟩ := h t
    rcases hdt with rfl|ha
    · exact .inl hd
    · exact .inr ⟨d,hd,ha⟩

theorem witnesses (h : OMA.S_max_minimal_dominating_sets.Minimal G D) (d : Fin n) (hd : d ∈ D) :
    ∃ t, Hit G d t ∧ ∀ e ∈ D, Hit G e t → e = d := by
  have hn := h.2 d hd
  rw [dominates_hit] at hn
  push Not at hn
  obtain ⟨t,ht⟩ := hn
  have only : ∀ e ∈ D, Hit G e t → e = d := by
    intro e he het
    by_contra ne
    exact ht e (mem_erase.mpr ⟨ne,he⟩) het
  obtain ⟨e,he,het⟩ := dominates_hit.mp h.1 t
  exact ⟨t,only e he het ▸ het,only⟩

theorem exceptions (h : OMA.S_max_minimal_dominating_sets.Minimal G D) (X : Finset (Fin n)) :
    ∃ Y : Finset (Fin n), Y.card ≤ X.card ∧
      ∃ E, Valid G (Xᶜ \ Y) (residual G Xᶜ Y) E ∧ Y ∪ E = D := by
  let Y := D.filter fun d => d ∈ X ∨ ∃ t ∈ X, Hit G d t ∧ ∀ e ∈ D, Hit G e t → e = d
  have sub : Y ⊆ D := filter_subset _ _
  have assign : ∀ d ∈ Y, ∃ t ∈ X, t = d ∨ (Hit G d t ∧ ∀ e ∈ D, Hit G e t → e = d) := by
    intro d hd
    rcases (mem_filter.mp hd).2 with hx|⟨t,ht,hh⟩
    · exact ⟨d,hx,.inl rfl⟩
    · exact ⟨t,ht,.inr hh⟩
  let f (d : Fin n) := if hd : d ∈ Y then (assign d hd).choose else d
  have spec : ∀ d ∈ Y, f d ∈ X ∧ (f d = d ∨
      (Hit G d (f d) ∧ ∀ e ∈ D, Hit G e (f d) → e = d)) := by
    intro d hd
    simp only [f,dif_pos hd]
    exact (assign d hd).choose_spec
  have size : Y.card ≤ X.card := by
    apply card_le_card_of_injOn f
    · exact fun d hd => (spec d hd).1
    intro d hd e he eq
    have h1 := (spec d hd).2
    have h2 := (spec e he).2
    rw [eq] at h1
    rcases h1 with heq|⟨hd',hu⟩ <;> rcases h2 with heq'|⟨he',hv⟩
    · exact heq.symm.trans heq'
    · exact hv d (sub hd) (.inl heq.symm)
    · exact (hu e (sub he) (.inl heq'.symm)).symm
    · exact hv d (sub hd) hd'
  refine ⟨Y,size,D \ Y,⟨?_,?_,?_⟩,?_⟩
  · intro d hd
    obtain ⟨hd,hn⟩ := mem_sdiff.mp hd
    exact mem_sdiff.mpr ⟨mem_compl.mpr fun e => hn (mem_filter.mpr ⟨hd,.inl e⟩),hn⟩
  · intro t ht
    obtain ⟨d,hd,hdt⟩ := dominates_hit.mp h.1 t
    exact ⟨d,mem_sdiff.mpr ⟨hd,fun hy => (mem_filter.mp ht).2 d hy hdt⟩,hdt⟩
  · intro d hd
    obtain ⟨hd,hn⟩ := mem_sdiff.mp hd
    obtain ⟨t,hdt,hu⟩ := witnesses h d hd
    have nx : t ∉ X := fun e => hn (mem_filter.mpr ⟨hd,.inr ⟨t,e,hdt,hu⟩⟩)
    have ny : ∀ y ∈ Y, ¬ Hit G y t := fun y hy hyt => hn (hu y (sub hy) hyt ▸ hy)
    exact ⟨t,mem_filter.mpr ⟨mem_compl.mpr nx,ny⟩,hdt,fun e he => hu e (mem_sdiff.mp he).1⟩
  · ext d
    simp only [mem_union,mem_sdiff]
    exact ⟨fun hh => hh.elim (fun e => sub e) And.left,
      fun hd => or_iff_not_imp_left.mpr fun hn => ⟨hd,hn⟩⟩

noncomputable def choices (G : SimpleGraph (Fin n)) (X Y : Finset (Fin n)) :=
  univ.filter fun E => Y.card ≤ X.card ∧ Valid G (Xᶜ \ Y) (residual G Xᶜ Y) E

theorem choices_bound {X : Finset (Fin n)} (hc : ChordalOn G Xᶜ) (Y : Finset (Fin n)) :
    ((choices G X Y).card : ℚ) ≤
      125 ^ X.card * ((1 / 125) ^ Y.card * rate ^ (univ \ Y).card) := by
  have hr := rate_one
  have pos : 0 < rate := by norm_num [rate]
  by_cases h : Y.card ≤ X.card
  · have hV : ChordalOn G (Xᶜ \ Y) := fun A hA => hc A (hA.trans sdiff_subset)
    have ht : residual G Xᶜ Y ⊆ Xᶜ \ Y := by
      intro t ht
      obtain ⟨h1,h2⟩ := mem_filter.mp ht
      exact mem_sdiff.mpr ⟨h1,fun hy => h2 t hy (selfHit _)⟩
    have h1 := partial_bound (F := choices G X Y) hV ht
      (fun E he => (mem_filter.mp he).2.2)
    have h2 : (Xᶜ \ Y).card ≤ (univ \ Y).card :=
      card_le_card (cut_sub (subset_univ _))
    have h3 : (1 : ℚ) ≤ 125 ^ X.card * (1 / 125) ^ Y.card := by
      rw [one_div, inv_pow, ← div_eq_mul_inv]
      exact (one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) h)
    rw [← mul_assoc]
    exact (h1.trans (pow_le_pow_right₀ hr h2)).trans (le_mul_of_one_le_left (by positivity) h3)
  · have he : choices G X Y = ∅ := by simp [choices,h]
    rw [he,card_empty,Nat.cast_zero]
    positivity

theorem deletion_bound {X : Finset (Fin n)} (hc : ChordalOn G Xᶜ) :
    (OMA.S_max_minimal_dominating_sets.count G : ℚ) ≤
      125 ^ X.card * (7647 / 5000) ^ n := by
  let f := fun Y : Finset (Fin n) => (choices G X Y).image (fun E => Y ∪ E)
  let A : Finset (Fin n) := univ
  have sub : univ.filter (OMA.S_max_minimal_dominating_sets.Minimal G) ⊆ A.powerset.biUnion f := by
    intro D hd
    obtain ⟨Y,hY,E,hE,he⟩ := exceptions (mem_filter.mp hd).2 X
    exact mem_biUnion.mpr ⟨Y,mem_powerset.mpr (subset_univ _),
      mem_image.mpr ⟨E,mem_filter.mpr ⟨mem_univ _,hY,hE⟩,he⟩⟩
  calc
    (OMA.S_max_minimal_dominating_sets.count G : ℚ)
        ≤ ↑(∑ Y ∈ A.powerset, (f Y).card) := by
          exact_mod_cast (card_le_card sub).trans (card_biUnion_le)
    _ = ∑ Y ∈ A.powerset, ((f Y).card : ℚ) := by rw [Nat.cast_sum]
    _ ≤ ∑ Y ∈ A.powerset, (125 : ℚ) ^ X.card *
          ((1 / 125) ^ Y.card * rate ^ (A \ Y).card) := by
      apply sum_le_sum
      intro Y _
      exact le_trans (Nat.cast_le.mpr card_image_le) (choices_bound hc Y)
    _ = 125 ^ X.card * (7647 / 5000 : ℚ) ^ n := by
      rw [← mul_sum]
      have he := prod_add (fun _ : Fin n => (1 / 125 : ℚ)) (fun _ => rate) A
      simp only [prod_const] at he
      rw [← he,show A.card = n by simp [A],show (1 / 125 : ℚ) + rate = 7647 / 5000 by norm_num [rate]]

theorem arithmetic {k m : ℕ} (h : 183 * k ≤ m) :
    ((125 : ℚ) ^ k * (7647 / 5000) ^ m) ^ 6 ≤ 15 ^ m := by
  have one : ((7647 / 5000 : ℚ) ^ 6) ≤ 15 := by norm_num
  have block : (125 : ℚ) ^ 6 * ((7647 / 5000) ^ 6) ^ 183 ≤ 15 ^ 183 := by norm_num
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [mul_pow, ← pow_mul, mul_comm k 6, pow_mul, ← pow_mul (7647 / 5000 : ℚ), mul_comm (183*k+r) 6, pow_mul,
    pow_add, pow_add, pow_mul, pow_mul, ← mul_assoc, ← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) block k)
    (pow_le_pow_left₀ (by positivity) one r) (by positivity) (by positivity)

theorem proved : OMA.R_max_minimal_dominating_sets_R2.H1 := by
  rintro n G ⟨X, hX, h⟩
  have hc : ChordalOn G Xᶜ := by
    intro V hV hne
    obtain ⟨s, hs, clique⟩ := h V hV hne
    refine ⟨s, hs, ?_⟩
    intro x hx hxs y hy hys
    rcases hxs with rfl | hxs
    · exact hys.rev
    rcases hys with rfl | hys
    · exact Or.inr hxs
    exact or_iff_not_imp_left.mpr (clique x hx hxs.symm y hy hys.symm)
  have hk : 183 * X.card ≤ n := by omega
  have he := (pow_le_pow_left₀ (by positivity) (deletion_bound hc) 6).trans (arithmetic hk)
  exact_mod_cast he

end ChordalDom

theorem OMA.solution : OMA.R_max_minimal_dominating_sets_R2.H1 := ChordalDom.proved
