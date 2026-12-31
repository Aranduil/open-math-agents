import OMAReductions.R_random_cluster_connectivity_positive_correlation_R3_H3_R1
import Mathlib

-- Credit: @Magicalliuning. AI-assisted with OpenAI Codex (GPT-6).
-- Uniform mirror calculation from
-- https://github.com/Magicalliuning/random-cluster-series-parallel-positivity/tree/71b7665a26799fce9036c2ba6928780f0026753e/increments/rc/mirror
-- Component lemmas below adapted from @0thomas R2, #351913.
-- Composition method related to LTS note #2245902.

/- Component lemmas adapted from @0thomas's reduction R2 (#351913).
   lefttosolve2/open-math-agents, reductions/random-cluster-connectivity-positive-correlation.R2.lean
   Git blob 1c5de3e722083e64ee2c92fb4b964fe62477c7d6. Namespaced separately and built against definitions only. -/
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Rank
section
variable {V W : Type*}
lemma walk_const {A : Finset (Sym2 V)} (f : V → W)
    (hf : ∀ a b, s(a,b) ∈ A → f a = f b)
    {a b : V} (h : connectivityEvent a b A) : f a = f b := by
  unfold connectivityEvent at h
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ adj ih => exact ih.trans (hf _ _ ((SimpleGraph.fromEdgeSet_adj _).mp adj).1)

lemma mem_conn {A : Finset (Sym2 V)} {a b : V} (h : s(a,b) ∈ A) :
    connectivityEvent a b A := by
  by_cases hab : a = b
  · subst b
    exact SimpleGraph.Reachable.rfl
  · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨h,hab⟩)

lemma inc_conn {A B : Finset (Sym2 V)} {a b : V}
    (h : A ⊆ B) (ha : connectivityEvent a b A) : connectivityEvent a b B :=
  SimpleGraph.Reachable.mono (SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.mpr h)) ha

lemma components_onto (A : Finset (Sym2 V)) :
    Function.Surjective (spanningGraph A).connectedComponentMk :=
  fun c => SimpleGraph.ConnectedComponent.ind (fun x => ⟨x,rfl⟩) c

end

section
universe u
variable {V : Type u} {W : Type*} [Finite V] [DecidableEq V]

omit [DecidableEq V] in
lemma count_class (A : Finset (Sym2 V)) (p : V → W) (hp : Function.Surjective p)
    (h : ∀ a b, p a = p b ↔ connectivityEvent a b A) :
    componentCount A = Nat.card W := by
  let f : (spanningGraph A).ConnectedComponent → W :=
    SimpleGraph.ConnectedComponent.lift p (fun x y w _ => (h x y).mpr w.reachable)
  apply Nat.card_congr (Equiv.ofBijective f ?_)
  constructor
  · intro c d
    refine SimpleGraph.ConnectedComponent.ind₂ ?_ c d
    intro x y he
    exact SimpleGraph.ConnectedComponent.sound ((h x y).mp he)
  · intro c
    obtain ⟨x,rfl⟩ := hp c
    exact ⟨(spanningGraph A).connectedComponentMk x, rfl⟩

lemma count_insert (A : Finset (Sym2 V)) (a b : V) :
    componentCount (insert s(a,b) A) + (if connectivityEvent a b A then 0 else 1) =
      componentCount A := by
  let C := (spanningGraph A).ConnectedComponent
  let p : V → C := (spanningGraph A).connectedComponentMk
  have hp : Function.Surjective p := components_onto A
  have he (x y : V) : p x = p y ↔ connectivityEvent x y A :=
    SimpleGraph.ConnectedComponent.eq
  let B := insert s(a,b) A
  have hi : A ⊆ B := subset_insert _ _
  have ext_conn {x y : V} (h : p x = p y) : connectivityEvent x y B :=
    inc_conn hi ((he _ _).mp h)
  have extend {T : Type u} (f : C → T) (hf : f (p a) = f (p b)) {x y : V}
      (h : connectivityEvent x y B) : f (p x) = f (p y) := by
    refine walk_const (fun v => f (p v)) ?_ h
    intro v w hmem
    rcases mem_insert.mp hmem with heq | hm
    · rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hf
      · exact hf.symm
    · exact congrArg f ((he _ _).mpr (mem_conn hm))
  by_cases hab : connectivityEvent a b A
  · rw [if_pos hab, add_zero]
    refine count_class B p hp ?_
    exact fun _ _ => ⟨ext_conn,extend id ((he _ _).mpr hab)⟩
  · rw [if_neg hab]
    have hn : p a ≠ p b := fun h => hab ((he _ _).mp h)
    let T := {z : C // z ≠ p b}
    let f : C → T := fun z => if h : z = p b then ⟨p a, hn⟩ else ⟨z,h⟩
    have hfab : f (p a) = f (p b) := by simp [f,hn]
    have fs : Function.Surjective f := by
      intro z
      refine ⟨z.1, ?_⟩
      simp only [f,dif_neg z.2]
      rfl
    have hpath (x v : V) (hx : (f (p x)).1 = p v) : connectivityEvent x v B := by
      by_cases h : p x = p b
      · simp only [f,dif_pos h] at hx
        have hba : connectivityEvent a b B := mem_conn (mem_insert_self _ _)
        exact SimpleGraph.Reachable.trans (ext_conn h)
          (SimpleGraph.Reachable.trans (SimpleGraph.Reachable.symm hba) (ext_conn hx))
      · simp only [f,dif_neg h] at hx
        exact ext_conn hx
    have hc : componentCount B = Nat.card T := by
      apply count_class B (f ∘ p) (fs.comp hp)
      intro x y
      refine ⟨fun h => ?_,extend f hfab⟩
      obtain ⟨v,hv⟩ := hp (f (p y)).1
      change f (p x) = f (p y) at h
      exact SimpleGraph.Reachable.trans (hpath x v (by rw [h,hv]))
        (SimpleGraph.Reachable.symm (hpath y v hv.symm))
    rw [hc]
    let : Finite C := Finite.of_surjective _ hp
    let : Fintype C := Fintype.ofFinite C
    let : Nonempty C := ⟨p a⟩
    have hs : Fintype.card {z : C // z = p b} = 1 := by simp
    have ht : Nat.card T = Nat.card C - 1 := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_subtype_compl (fun z : C => z = p b), hs]
    exact ht ▸ Nat.sub_add_cancel (Nat.card_pos (α := C))

end

section
variable {V : Type*} [Finite V] [DecidableEq V]

lemma count_anti {A B : Finset (Sym2 V)} (hab : A ⊆ B) :
    componentCount B ≤ componentCount A := by
  suffices h : ∀ R : Finset (Sym2 V), componentCount (R ∪ A) ≤ componentCount A by
    simpa only [sdiff_union_of_subset hab] using h (B \ A)
  intro R
  induction R using Finset.induction_on with
  | empty => simp
  | @insert e R _ ih =>
    rw [insert_union]
    induction e using Sym2.ind with
    | _ a b => exact le_trans (Nat.le.intro (count_insert (R ∪ A) a b)) ih

lemma eq_count_conn {A H : Finset (Sym2 V)} (ha : A ⊆ H)
    (hk : componentCount A = componentCount H) (a b : V) :
    connectivityEvent a b A ↔ connectivityEvent a b H := by
  refine ⟨inc_conn ha,fun hh => ?_⟩
  have h := count_anti (insert_subset_insert s(a,b) ha)
  have h₁ := count_insert A a b
  have h₂ := count_insert H a b
  rw [if_pos hh] at h₂
  by_contra hn
  rw [if_neg hn] at h₁
  omega

lemma redundant_insert {A B : Finset (Sym2 V)} (e : Sym2 V) (hab : A ⊆ B)
    (h : componentCount (insert e A) = componentCount A) :
    componentCount (insert e B) = componentCount B := by
  induction e using Sym2.ind with
  | _ u v =>
    have hu := mem_conn (show s(u,v) ∈ insert s(u,v) A from mem_insert_self _ _)
    have ht := (eq_count_conn (subset_insert _ _) h.symm u v).mpr hu
    simpa only [if_pos (inc_conn hab ht), Nat.add_zero] using count_insert B u v

/-- An edge pivotal for a query in A is redundant in every extension of A
that already connects the query. -/
lemma pivot_exchange {A B : Finset (Sym2 V)} (e : Sym2 V) (hab : A ⊆ B)
    {a b : V} (ha : ¬ connectivityEvent a b A)
    (he : connectivityEvent a b (insert e A)) (hb : connectivityEvent a b B) :
    componentCount (insert e B) = componentCount B := by
  have ha' := count_insert A a b
  have he' := count_insert (insert e A) a b
  have hb' := count_insert B a b
  rw [if_neg ha] at ha'
  rw [if_pos he, Nat.add_zero, insert_comm] at he'
  rw [if_pos hb, Nat.add_zero] at hb'
  have lo : componentCount A ≤ componentCount (insert e A) + 1 := by
    induction e using Sym2.ind with
    | _ u v =>
      have h := count_insert A u v
      split at h <;> omega
  have hi := count_anti (subset_insert e (insert s(a,b) A))
  have hr := redundant_insert e (insert_subset_insert s(a,b) hab) (by omega)
  have hc := count_anti (subset_insert e B)
  have hd := count_anti (insert_subset_insert e (subset_insert s(a,b) B))
  omega

lemma extend_closed {A B : Finset (Sym2 V)}
    (h : ∀ e ∈ A, componentCount (insert e B) = componentCount B) {a b : V}
    (ha : connectivityEvent a b A) : connectivityEvent a b B := by
  apply SimpleGraph.ConnectedComponent.exact
  refine walk_const (spanningGraph B).connectedComponentMk ?_ ha
  intro u v huv
  apply SimpleGraph.ConnectedComponent.sound
  exact (eq_count_conn (subset_insert _ _) (h _ huv).symm u v).mpr
    (mem_conn (mem_insert_self _ _))
end
end RC.Rank

/-! Two disjoint copies and the exact cost of one or two links between them. -/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation

namespace RC.Mirror
open Rank
abbrev Conf (V : Type*) := Finset (Sym2 V)
universe u
variable {V : Type u}

def left : Sym2 V ↪ Sym2 (V ⊕ V) := Function.Embedding.inl.sym2Map
def right : Sym2 V ↪ Sym2 (V ⊕ V) := Function.Embedding.inr.sym2Map
def link (x : V) : Sym2 (V ⊕ V) := s(Sum.inl x,Sum.inr x)
def halves (A B : Conf V) := A.map left ∪ B.map right
def full (A B : Conf V) (c d : V) := insert (link d) (insert (link c) (halves A B))

@[simp] lemma left_mk (x y : V) : left s(x,y) = s(Sum.inl x,Sum.inl y) := rfl
@[simp] lemma right_mk (x y : V) : right s(x,y) = s(Sum.inr x,Sum.inr y) := rfl
@[simp] lemma link_inj {c d : V} : link c = link d ↔ c = d := by simp [link]

lemma no_links (A B : Conf V) (x : V) : link x ∉ halves A B := by
  intro h
  rcases mem_union.mp h with h|h <;> obtain ⟨e,_,he⟩ := mem_map.mp h <;>
    induction e using Sym2.ind <;> simp [link] at he

lemma disjoint_maps (A B : Conf V) : Disjoint (A.map left) (B.map right) := by
  rw [disjoint_left]
  intro e he hf
  obtain ⟨i,_,rfl⟩ := mem_map.mp he
  obtain ⟨j,_,h⟩ := mem_map.mp hf
  induction i using Sym2.ind
  induction j using Sym2.ind
  simp at h

lemma map_conn {A : Conf V} {x y : V} (h : connectivityEvent x y A)
    {W : Type*} (e : V ↪ W) {B : Conf W} (hs : A.map e.sym2Map ⊆ B) :
    connectivityEvent (e x) (e y) B := by
  apply SimpleGraph.ConnectedComponent.exact
  refine walk_const (fun u => (spanningGraph B).connectedComponentMk (e u)) ?_ h
  intro u v hu
  exact SimpleGraph.ConnectedComponent.sound (mem_conn (hs (mem_map.mpr ⟨s(u,v),hu,rfl⟩)))

lemma on_halves {A B : Conf V} {T : Type*} (f : V ⊕ V → T)
    (hl : ∀ x y, connectivityEvent x y A → f (.inl x) = f (.inl y))
    (hr : ∀ x y, connectivityEvent x y B → f (.inr x) = f (.inr y)) :
    ∀ u v, s(u,v) ∈ halves A B → f u = f v := by
  intro u v h
  rcases mem_union.mp h with h|h
  · obtain ⟨e,he,heq⟩ := mem_map.mp h
    induction e using Sym2.ind with
    | _ i j =>
      rcases Sym2.eq_iff.mp (show s(Sum.inl i, Sum.inl j) = s(u,v) from heq) with
        ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hl i j (mem_conn he)
      · exact (hl i j (mem_conn he)).symm
  · obtain ⟨e,he,heq⟩ := mem_map.mp h
    induction e using Sym2.ind with
    | _ i j =>
      rcases Sym2.eq_iff.mp (show s(Sum.inr i, Sum.inr j) = s(u,v) from heq) with
        ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hr i j (mem_conn he)
      · exact (hr i j (mem_conn he)).symm

lemma halves_conn (A B : Conf V) (u v : V ⊕ V) :
    let f := Sum.map (spanningGraph A).connectedComponentMk (spanningGraph B).connectedComponentMk
    f u = f v ↔ connectivityEvent u v (halves A B) := by
  intro f
  have hh : ∀ x y, s(x,y) ∈ halves A B → f x = f y :=
    on_halves f (fun _ _ h => congrArg Sum.inl (SimpleGraph.ConnectedComponent.sound h))
      (fun _ _ h => congrArg Sum.inr (SimpleGraph.ConnectedComponent.sound h))
  refine ⟨?_,walk_const f hh⟩
  cases u <;> cases v <;> simp only [f, Sum.map_inl,Sum.map_inr,Sum.inl.injEq,Sum.inr.injEq,
    reduceCtorEq, false_implies]
  · intro h
    exact map_conn (SimpleGraph.ConnectedComponent.exact h) Function.Embedding.inl subset_union_left
  · intro h
    exact map_conn (SimpleGraph.ConnectedComponent.exact h) Function.Embedding.inr subset_union_right

lemma across (A B : Conf V) (c d : V) :
    connectivityEvent (Sum.inl d) (Sum.inr d) (insert (link c) (halves A B)) ↔
      connectivityEvent c d A ∧ connectivityEvent c d B := by
  constructor
  · intro h
    let f : V ⊕ V → (spanningGraph A).ConnectedComponent :=
      Sum.elim (spanningGraph A).connectedComponentMk (fun _ => (spanningGraph A).connectedComponentMk c)
    let g : V ⊕ V → (spanningGraph B).ConnectedComponent :=
      Sum.elim (fun _ => (spanningGraph B).connectedComponentMk c) (spanningGraph B).connectedComponentMk
    have hfg {T : Type u} (t : V ⊕ V → T) (ht : t (.inl c) = t (.inr c))
        (hl : ∀ x y, connectivityEvent x y A → t (.inl x) = t (.inl y))
        (hr : ∀ x y, connectivityEvent x y B → t (.inr x) = t (.inr y)) :
        t (.inl d) = t (.inr d) := by
      apply walk_const t _ h
      intro u v he
      rcases mem_insert.mp he with he | he
      · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact ht
        · exact ht.symm
      exact on_halves t hl hr _ _ he
    exact ⟨SimpleGraph.ConnectedComponent.exact
      (hfg f rfl (fun _ _ h => SimpleGraph.ConnectedComponent.sound h) (fun _ _ _ => rfl)).symm,
      SimpleGraph.ConnectedComponent.exact
      (hfg g rfl (fun _ _ _ => rfl) (fun _ _ h => SimpleGraph.ConnectedComponent.sound h))⟩
  · rintro ⟨ha,hb⟩
    have hl := map_conn ha Function.Embedding.inl
      (B := insert (link c) (halves A B)) (subset_union_left.trans (subset_insert _ _))
    have hr := map_conn hb Function.Embedding.inr
      (B := insert (link c) (halves A B)) (subset_union_right.trans (subset_insert _ _))
    have hc : connectivityEvent (Sum.inl c) (Sum.inr c) (insert (link c) (halves A B)) :=
      mem_conn (mem_insert_self _ _)
    exact hl.symm.trans (hc.trans hr)

variable [Fintype V]
lemma k_split (A B : Conf V) :
    componentCount (halves A B) = componentCount A + componentCount B := by
  let : Finite (spanningGraph A).ConnectedComponent := Finite.of_surjective _ (components_onto A)
  let : Finite (spanningGraph B).ConnectedComponent := Finite.of_surjective _ (components_onto B)
  refine (count_class (halves A B) (Sum.map (spanningGraph A).connectedComponentMk
    (spanningGraph B).connectedComponentMk) ?_ (halves_conn A B)).trans Nat.card_sum
  rintro (i | i)
  · obtain ⟨x,rfl⟩ := components_onto A i
    exact ⟨.inl x,rfl⟩
  · obtain ⟨x,rfl⟩ := components_onto B i
    exact ⟨.inr x,rfl⟩

lemma k_one (A B : Conf V) (c : V) :
    componentCount (insert (link c) (halves A B)) + 1 = componentCount A + componentCount B := by
  have hne : ¬ connectivityEvent (.inl c) (.inr c) (halves A B) := by
    intro h; have hm := (halves_conn A B _ _).mpr h; simp at hm
  have h := count_insert (halves A B) (.inl c) (.inr c)
  rw [if_neg hne,k_split] at h
  exact h

lemma k_full (A B : Conf V) (c d : V) :
    componentCount (full A B c d) + 2 = componentCount A + componentCount B +
      if connectivityEvent c d A ∧ connectivityEvent c d B then 1 else 0 := by
  have h := count_insert (insert (link c) (halves A B)) (.inl d) (.inr d)
  rw [across] at h
  change componentCount (full A B c d) + _ = _ at h
  have h₁ := k_one A B c
  split at h <;> rename_i htest <;> simp [htest] <;> omega

end RC.Mirror
end

noncomputable section
open Finset Real
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Mirror
open Rank
variable {V : Type*}
def put (a b : V) (A : Conf V) := insert s(a,b) A
def hit (a b : V) (A : Conf V) : ℝ := if connectivityEvent a b A then 1 else 0
def jump (a b c d : V) (A : Conf V) : ℝ := hit c d (put a b A) - hit c d A

lemma hit_nn (a b : V) (A : Conf V) : 0 ≤ hit a b A := by
  unfold hit; split <;> norm_num

lemma jump_nn (a b c d : V) (A : Conf V) : 0 ≤ jump a b c d A := by
  by_cases h : connectivityEvent c d A
  · simp [jump,put,hit,h,inc_conn (subset_insert s(a,b) A) h]
  · simp [jump,hit,h]; split <;> norm_num

lemma jump_kill (a b c d : V) (A : Conf V) :
    hit c d A * jump a b c d A = 0 := by
  by_cases h : connectivityEvent c d A
  · simp [jump,put,hit,h,inc_conn (subset_insert s(a,b) A) h]
  · simp [hit,h]

lemma hit_sq (a b : V) (A : Conf V) : hit a b A ^ 2 = hit a b A := by
  unfold hit; split <;> norm_num

inductive Mode where | zero | fst | snd | both

def slots (m : Mode) : ℕ := match m with | .zero => 0 | .both => 2 | _ => 1
def active (m : Mode) : ℝ := match m with | .both => 1 | _ => 0
def join (m : Mode) (A B : Conf V) (c d : V) : Conf (V ⊕ V) :=
  match m with
  | .zero => halves A B
  | .fst => insert (link c) (halves A B)
  | .snd => insert (link d) (halves A B)
  | .both => full A B c d

lemma pin_l (m : Mode) (A B : Conf V) (a b c d : V) :
    put (.inl a) (.inl b) (join m A B c d) = join m (put a b A) B c d := by
  cases m <;> simp only [put, join, full, halves, map_insert, left_mk, insert_union] <;>
    ext i <;> simp only [mem_insert,mem_union] <;> tauto

lemma pin_r (m : Mode) (A B : Conf V) (a b c d : V) :
    put (.inr a) (.inr b) (join m A B c d) = join m A (put a b B) c d := by
  cases m <;> simp only [put, join, full, halves, map_insert, right_mk, union_insert] <;>
    ext i <;> simp only [mem_insert,mem_union] <;> tauto

variable [Fintype V]

lemma k_pin (a b : V) (A : Conf V) :
    (componentCount (put a b A) : ℝ) = componentCount A - 1 + hit a b A := by
  unfold put
  have h := count_insert A a b
  unfold hit
  split <;> rename_i ha
  · rw [if_pos ha, Nat.add_zero] at h; rw [h]; ring
  · rw [if_neg ha] at h
    have hh := congrArg Nat.cast (α := ℕ) (β := ℝ) h
    push_cast at hh
    linarith

lemma k_join (m : Mode) (A B : Conf V) (c d : V) :
    (componentCount (join m A B c d) : ℝ) + slots m =
      componentCount A + (componentCount B : ℝ) + active m * hit c d A * hit c d B := by
  cases m with
  | zero => simp [join, slots, active, k_split]
  | fst => simp only [join, slots, active, zero_mul, add_zero]; exact_mod_cast k_one A B c
  | snd => simp only [join, slots, active, zero_mul, add_zero]; exact_mod_cast k_one A B d
  | both =>
    have h := k_full A B c d
    by_cases ha : connectivityEvent c d A <;> by_cases hb : connectivityEvent c d B <;>
      simp [ha,hb,join,slots,active,hit] at h ⊢ <;> norm_cast
    omega

lemma hit_l (m : Mode) (A B : Conf V) (a b c d : V) :
    hit (.inl a) (.inl b) (join m A B c d) =
      hit a b A + active m * jump a b c d A * hit c d B := by
  have hw := k_pin (.inl a) (.inl b) (join m A B c d)
  rw [pin_l] at hw
  have hp := k_join m (put a b A) B c d
  rw [k_pin] at hp
  unfold jump
  linarith only [hw,hp,k_join m A B c d]

lemma hit_r (m : Mode) (A B : Conf V) (a b c d : V) :
    hit (.inr a) (.inr b) (join m A B c d) =
      hit a b B + active m * jump a b c d B * hit c d A := by
  have hw := k_pin (.inr a) (.inr b) (join m A B c d)
  rw [pin_r] at hw
  have hp := k_join m A (put a b B) c d
  rw [k_pin] at hp
  unfold jump
  linarith only [hw,hp,k_join m A B c d]

lemma jump_join (m : Mode) (A B : Conf V) (a b c d : V) :
    jump (.inl a) (.inl b) (.inr a) (.inr b) (join m A B c d) =
      active m * jump a b c d A * jump a b c d B := by
  rw [jump,pin_l,hit_r,hit_r]
  unfold jump
  ring

lemma q_join (m : Mode) (A B : Conf V) (c d : V) (q : ℝ) :
    q ^ componentCount (join m A B c d) * q ^ slots m =
      q ^ componentCount A * q ^ componentCount B *
        (1 - (1-q) * active m * hit c d A * hit c d B) := by
  rw [← pow_add, ← pow_add]
  cases m with
  | zero => simp [join, slots, active,k_split]
  | fst => simp [join, slots, active,k_one]
  | snd => simp [join, slots, active,k_one]
  | both =>
    rw [show componentCount (join .both A B c d) + slots .both = _ from k_full A B c d]
    by_cases ha : connectivityEvent c d A <;> by_cases hb : connectivityEvent c d B <;>
      simp [ha,hb,hit,active,pow_succ]

end RC.Mirror
end

noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Mirror

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (z : Sym2 V → ℝ) (q t : ℝ) (c d : V)

def twin : SimpleGraph (V ⊕ V) := spanningGraph (full G.edgeFinset G.edgeFinset c d)

def activities (e : Sym2 (V ⊕ V)) : ℝ :=
  if e ∈ halves G.edgeFinset G.edgeFinset then z (e.map (Sum.elim id id)) else q*t

lemma edge_twin : (twin G c d).edgeFinset = full G.edgeFinset G.edgeFinset c d := by
  ext e
  rw [SimpleGraph.mem_edgeFinset,twin,spanningGraph,SimpleGraph.edgeSet_fromEdgeSet,
      Set.mem_sdiff,mem_coe,Sym2.mem_diagSet]
  refine and_iff_left_of_imp ?_
  intro he
  rcases mem_insert.mp he with rfl|he
  · simp [link]
  rcases mem_insert.mp he with rfl|he
  · simp [link]
  rcases mem_union.mp he with h|h <;> obtain ⟨i,hi,rfl⟩ := mem_map.mp h
  · exact fun hd => G.not_isDiag_of_mem_edgeFinset hi ((Sym2.isDiag_map Function.Embedding.inl.injective).mp hd)
  · exact fun hd => G.not_isDiag_of_mem_edgeFinset hi ((Sym2.isDiag_map Function.Embedding.inr.injective).mp hd)

lemma z_left (e : Sym2 V) (he : e ∈ G.edgeFinset) : activities G z q t (left e) = z e := by
  have hl : left e ∈ halves G.edgeFinset G.edgeFinset := mem_union_left _ (mem_map.mpr ⟨e,he,rfl⟩)
  rw [activities, if_pos hl]
  induction e using Sym2.ind; rfl

lemma z_right (e : Sym2 V) (he : e ∈ G.edgeFinset) : activities G z q t (right e) = z e := by
  have hl : right e ∈ halves G.edgeFinset G.edgeFinset := mem_union_right _ (mem_map.mpr ⟨e,he,rfl⟩)
  rw [activities, if_pos hl]
  induction e using Sym2.ind; rfl

lemma z_link (x : V) : activities G z q t (link x) = q*t := by
  rw [activities, if_neg (no_links _ _ _)]

lemma z_pos (hz : ∀ e ∈ G.edgeSet, 0 < z e) (hq : 0 < q) (ht : 0 < t) :
    ∀ e ∈ (twin G c d).edgeSet, 0 < activities G z q t e := by
  intro e _
  by_cases h : e ∈ halves G.edgeFinset G.edgeFinset
  · rcases mem_union.mp h with he|he <;> obtain ⟨i,hi,rfl⟩ := mem_map.mp he
    · rw [z_left _ _ _ _ _ hi]; exact hz i (SimpleGraph.mem_edgeFinset.mp hi)
    · rw [z_right _ _ _ _ _ hi]; exact hz i (SimpleGraph.mem_edgeFinset.mp hi)
  · rw [activities, if_neg h]; exact mul_pos hq ht

lemma prod_halves {A B : Conf V} (ha : A ⊆ G.edgeFinset) (hb : B ⊆ G.edgeFinset) :
    ∏ e ∈ halves A B, activities G z q t e = (∏ e ∈ A, z e) * ∏ e ∈ B, z e := by
  rw [halves,prod_union (disjoint_maps A B),prod_map,prod_map]
  exact congrArg₂ (· * ·) (prod_congr rfl (fun e h => z_left _ _ _ _ e (ha h)))
    (prod_congr rfl (fun e h => z_right _ _ _ _ e (hb h)))

lemma prod_join (m : Mode) (hcd : c ≠ d) {A B : Conf V}
    (ha : A ⊆ G.edgeFinset) (hb : B ⊆ G.edgeFinset) :
    (∏ e ∈ join m A B c d, activities G z q t e) =
      (q*t)^slots m * ((∏ e ∈ A, z e) * ∏ e ∈ B, z e) := by
  have hdc : link d ∉ insert (link c) (halves A B) := by simp [no_links,hcd.symm]
  cases m <;> simp only [join,full,slots,prod_insert hdc,prod_insert (no_links _ _ _),
    prod_halves _ _ _ _ ha hb,z_link,pow_zero,pow_one,one_mul]
  ring

lemma wt_join (m : Mode) (hcd : c ≠ d) {A B : Conf V}
    (ha : A ⊆ G.edgeFinset) (hb : B ⊆ G.edgeFinset) :
    weight q (activities G z q t) (join m A B c d) =
      weight q z A * weight q z B * t^slots m *
      (1 - (1-q)*active m * hit c d A * hit c d B) := by
  unfold weight
  rw [prod_join _ _ _ _ _ _ m hcd ha hb,mul_pow]
  calc
    _ = (q^componentCount (join m A B c d) * q^slots m) * t^slots m *
        ((∏ e ∈ A, z e) * ∏ e ∈ B, z e) := by ring
    _ = _ := by rw [q_join]; ring

section
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
lemma sum_union_ps (P Q : Finset α) (hd : Disjoint P Q) (F : Finset α → ℝ) :
    (∑ T ∈ (P ∪ Q).powerset, F T) = ∑ R ∈ P.powerset, ∑ S ∈ Q.powerset, F (R ∪ S) := by
  induction P using Finset.induction_on generalizing F with
  | empty => simp
  | @insert e P he ih =>
    have heQ := (disjoint_insert_left.mp hd).1
    have hPQ := (disjoint_insert_left.mp hd).2
    rw [insert_union,sum_powerset_insert (by simp [he,heQ] : e ∉ P ∪ Q),
      sum_powerset_insert he,ih hPQ F]
    have h : (∑ T ∈ (P ∪ Q).powerset, F (insert e T)) =
        ∑ R ∈ P.powerset, ∑ S ∈ Q.powerset, F (insert e (R ∪ S)) := by
      exact ih hPQ (F := fun T => F (insert e T))
    rw [h]
    simp only [insert_union]

omit [DecidableEq α] [DecidableEq β] in
lemma sum_map_ps (P : Finset α) (f : α ↪ β) (F : Finset β → ℝ) :
    (∑ T ∈ (P.map f).powerset, F T) = ∑ A ∈ P.powerset, F (A.map f) := by
  symm
  refine sum_bij (fun A _ => A.map f) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro A ha
    exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp ha))
  · intro A _ B _ heq; exact map_inj.mp heq
  · intro T hT
    obtain ⟨A,ha,rfl⟩ := subset_map_iff.mp (mem_powerset.mp hT)
    exact ⟨A,mem_powerset.mpr ha,rfl⟩
end

lemma sum_halves (F : Conf (V ⊕ V) → ℝ) :
    (∑ T ∈ (halves G.edgeFinset G.edgeFinset).powerset, F T) =
      ∑ A ∈ G.edgeFinset.powerset, ∑ B ∈ G.edgeFinset.powerset, F (halves A B) := by
  rw [halves,sum_union_ps _ _ (disjoint_maps _ _),sum_map_ps]
  exact sum_congr rfl (fun _ _ => sum_map_ps _ _ _)

lemma sum_join (hcd : c ≠ d) (F : Conf (V ⊕ V) → ℝ) :
    (∑ T ∈ (twin G c d).edgeFinset.powerset, F T) =
      ∑ A ∈ G.edgeFinset.powerset, ∑ B ∈ G.edgeFinset.powerset,
        (F (join .zero A B c d) + F (join .fst A B c d) +
         (F (join .snd A B c d) + F (join .both A B c d))) := by
  have hdc : link d ∉ insert (link c) (halves G.edgeFinset G.edgeFinset) := by
    simp [no_links,hcd.symm]
  rw [edge_twin,full,sum_powerset_insert hdc,sum_powerset_insert (no_links _ _ _),
    sum_powerset_insert (no_links _ _ _)]
  simp only [sum_halves, sum_add_distrib,join,full]
end RC.Mirror
end

noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Mirror

structure Law where
  Z : ℝ
  P : ℝ
  S : ℝ
  L : ℝ
  J : ℝ

def Law.cov (u : Law) : ℝ := u.L * u.Z - u.P * u.S
def Law.transfer (u : Law) (q : ℝ) : ℝ := u.J * u.Z - (1-q)*u.cov

def Law.double (u : Law) (q t : ℝ) : Law where
  Z := (1+t)^2*(u.Z*u.Z) - t^2*(1-q)*(u.S*u.S)
  P := (1+t)^2*(u.P*u.Z) + t^2*(u.J*u.S) - t^2*(1-q)*(u.L*u.S)
  S := (1+t)^2*(u.Z*u.P) + t^2*(u.S*u.J) - t^2*(1-q)*(u.S*u.L)
  L := (1+t)^2*(u.P*u.P) + t^2*(u.J*u.L) + t^2*(u.L*u.J) - t^2*(1-q)*(u.L*u.L)
  J := t^2*(u.J*u.J)

lemma transfer_double (u : Law) (q t : ℝ) :
    (u.double q t).transfer q = (1+t)^2 * t^2 * (u.transfer q)^2 := by
  unfold Law.transfer Law.cov Law.double
  dsimp only
  ring

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (z : Sym2 V → ℝ) (q : ℝ)
  (a b c d : V)

def law : Law where
  Z := ∑ A ∈ G.edgeFinset.powerset, weight q z A
  P := ∑ A ∈ G.edgeFinset.powerset, weight q z A * hit a b A
  S := ∑ A ∈ G.edgeFinset.powerset, weight q z A * hit c d A
  L := ∑ A ∈ G.edgeFinset.powerset, weight q z A * (hit a b A * hit c d A)
  J := ∑ A ∈ G.edgeFinset.powerset, weight q z A * jump a b c d A

lemma cov_iff : CorrelationInequality G q z a b c d ↔ 0 ≤ (law G z q a b c d).cov := by
  have marg (u v : V) :
      partitionSum G q z (connectivityEvent u v) =
        ∑ A ∈ G.edgeFinset.powerset, weight q z A * hit u v A := by
    unfold partitionSum
    rw [sum_filter]
    apply sum_congr rfl
    intro A _
    by_cases h : connectivityEvent u v A <;> simp [hit,h]
  have joint :
      partitionSum G q z (fun A => connectivityEvent a b A ∧ connectivityEvent c d A) =
        ∑ A ∈ G.edgeFinset.powerset, weight q z A * (hit a b A * hit c d A) := by
    unfold partitionSum
    rw [sum_filter]
    apply sum_congr rfl
    intro A _
    by_cases h : connectivityEvent a b A <;> by_cases k : connectivityEvent c d A <;> simp [hit,h,k]
  rw [CorrelationInequality,marg,marg,joint,Law.cov,sub_nonneg]
  simp [law,partitionSum]

lemma law_nonneg (hz : ∀ e ∈ G.edgeSet, 0 < z e) (hq : 0 < q) :
    0 ≤ (law G z q a b c d).Z ∧ 0 ≤ (law G z q a b c d).J := by
  have hw (A : Conf V) (h : A ∈ G.edgeFinset.powerset) : 0 ≤ weight q z A :=
    mul_nonneg (pow_nonneg hq.le _) (prod_nonneg (fun e he =>
      (hz e (SimpleGraph.mem_edgeFinset.mp (mem_powerset.mp h he))).le))
  exact ⟨sum_nonneg hw,sum_nonneg fun A h => mul_nonneg (hw A h) (jump_nn _ _ _ _ _)⟩

omit [Fintype V] in
lemma either_side (a b c d : V) (A : Conf V) :
    hit c d A = 0 ∨ jump a b c d A = 0 := mul_eq_zero.mp (jump_kill _ _ _ _ _)

variable (t : ℝ)
set_option maxHeartbeats 900000 in
theorem mirror_law (hcd : c ≠ d) :
    law (twin G c d) (activities G z q t) q (.inl a) (.inl b) (.inr a) (.inr b) =
      (law G z q a b c d).double q t := by
  have ext {u v : Law} (e₁ : u.Z = v.Z) (e₂ : u.P = v.P) (e₃ : u.S = v.S)
      (e₄ : u.L = v.L) (e₅ : u.J = v.J) : u = v := by
    cases u; cases v; congr
  apply ext
  all_goals
    simp only [law, Law.double]
    rw [sum_join _ _ _ hcd]
    simp only [sum_mul_sum]
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun A hA => sum_congr rfl fun B hB => ?_
    have hw := fun m => wt_join G z q t c d m hcd (mem_powerset.mp hA) (mem_powerset.mp hB)
    simp only [hw,hit_l,hit_r,jump_join,slots,active]
    rcases either_side a b c d A with ha|ha <;> rcases either_side a b c d B with hb|hb <;>
      simp only [ha,hb,mul_zero,zero_mul,zero_add,add_zero,sub_zero] <;> ring
end RC.Mirror
end

noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Mirror

def observe (q t : ℝ) := fun (W : Type) (_ : Fintype W) (F : SimpleGraph W) (i j k l : W) =>
    let M := partitionSum F q (fun _ => q * t)
    let X := connectivityEvent i j
    let Y := connectivityEvent k l
    let Z := M (fun _ => True)
    let P := M X
    let S := M Y
    let L := M (fun u => X u ∧ Y u)
    let A := M (fun u => ¬Y u ∧ Y (insert s(i,j) u)) * Z
    (A, A + (1-q) * (P*S - L*Z), P, S)

def Law.summary (u : Law) (q : ℝ) :=
  (u.J * u.Z, u.transfer q, u.P, u.S)

lemma summary_double (u : Law) {q : ℝ} (t : ℝ) (hq : q < 1) :
    let x := u.summary q
    let y := (u.double q t).summary q
    let h := (1+t)^2 * t^2
    y.1 ≤ h*x.1^2 ∧ y.2.1 = h*x.2.1^2 ∧ y.2.2.1 = y.2.2.2 := by
  refine ⟨?_,transfer_double u q t,?_⟩
  · simp only [Law.summary,Law.double]
    have hp : 0 ≤ t^4 * u.J^2 * (1-q) * u.S^2 :=
      mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hq.le)) (sq_nonneg _)
    linarith only [hp]
  · simp only [Law.summary,Law.double]
    ring

section
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (c d : V)
lemma twin_inside_l (x y : V) :
    (twin G c d).Adj (.inl x) (.inl y) ↔ G.Adj x y := by
  rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset,edge_twin]
  have hn : s(Sum.inl x,Sum.inl y) ∉ G.edgeFinset.map right := by
    intro h
    obtain ⟨e,_,he⟩ := mem_map.mp h
    induction e using Sym2.ind; simp at he
  have hm : s(Sum.inl x,Sum.inl y) ∈ G.edgeFinset.map left ↔ G.Adj x y := by
    rw [← left_mk,Finset.mem_map',SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet]
  simp [full,link,halves,hn,hm]

lemma twin_inside_r (x y : V) :
    (twin G c d).Adj (.inr x) (.inr y) ↔ G.Adj x y := by
  rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset,edge_twin]
  have hn : s(Sum.inr x,Sum.inr y) ∉ G.edgeFinset.map left := by
    intro h
    obtain ⟨e,_,he⟩ := mem_map.mp h
    induction e using Sym2.ind; simp at he
  have hm : s(Sum.inr x,Sum.inr y) ∈ G.edgeFinset.map right ↔ G.Adj x y := by
    rw [← right_mk,Finset.mem_map',SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet]
  simp [full,link,halves,hn,hm]

lemma twin_between (x y : V) :
    (twin G c d).Adj (.inl x) (.inr y) ↔ x = y ∧ (x = c ∨ x = d) := by
  rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset,edge_twin]
  have hn : s(Sum.inl x,Sum.inr y) ∉ halves G.edgeFinset G.edgeFinset := by
    intro h
    rcases mem_union.mp h with h|h <;> obtain ⟨e,_,he⟩ := mem_map.mp h <;>
      induction e using Sym2.ind <;> simp at he
  simp [full,link,hn]
  grind
end

lemma observe_eq (q t : ℝ) (V : Type) (fv : Fintype V) (G : SimpleGraph V) (a b c d : V) :
    observe q t V fv G a b c d = (law G (fun _ => q*t) q a b c d).summary q := by
  let z := fun _ : Sym2 V => q*t
  have marg (u v : V) :
      partitionSum G q z (connectivityEvent u v) =
        ∑ A ∈ G.edgeFinset.powerset, weight q z A * hit u v A := by
    unfold partitionSum
    rw [sum_filter]
    apply sum_congr rfl
    intro A _
    by_cases h : connectivityEvent u v A <;> simp [hit,h]
  have joint : partitionSum G q z (fun A => connectivityEvent a b A ∧ connectivityEvent c d A) =
      ∑ A ∈ G.edgeFinset.powerset, weight q z A * (hit a b A * hit c d A) := by
    unfold partitionSum
    rw [sum_filter]
    apply sum_congr rfl
    intro A _
    by_cases h : connectivityEvent a b A <;> by_cases k : connectivityEvent c d A <;> simp [hit,h,k]
  have pivotal : partitionSum G q z (fun A => ¬ connectivityEvent c d A ∧
      connectivityEvent c d (insert s(a,b) A)) =
      ∑ A ∈ G.edgeFinset.powerset, weight q z A * jump a b c d A := by
    unfold partitionSum
    rw [sum_filter]
    apply sum_congr rfl
    intro A _
    by_cases h : connectivityEvent c d A
    · simp [jump,put,hit,h,Rank.inc_conn (subset_insert s(a,b) A) h]
    · by_cases k : connectivityEvent c d (insert s(a,b) A) <;> simp [jump,hit,put,h,k]
  have total : partitionSum G q z (fun _ => True) = ∑ A ∈ G.edgeFinset.powerset, weight q z A :=
    by simp [partitionSum]
  dsimp only [observe,Law.summary,Law.transfer,Law.cov,law]
  unfold z at marg joint pivotal total
  rw [pivotal,total,joint,marg,marg]
  congr 2
  ring

theorem uniform_mirror : OMA.R_random_cluster_connectivity_positive_correlation_R3_H3_R1.H1 := by
  intro q t _ hq _ read V fv G a b c d _ _ _ _ _ hcd
  refine ⟨twin G c d,twin_inside_l G c d,twin_inside_r G c d,twin_between G c d,?_⟩
  let z := fun _ : Sym2 V => q*t
  have he : activities G z q t = fun _ => q*t := by
    funext e; simp [activities,z]
  have hw := mirror_law G z q a b c d t hcd
  rw [he] at hw
  let x := observe q t V fv G a b c d
  let y := observe q t (V ⊕ V) inferInstance (twin G c d) (.inl a) (.inl b) (.inr a) (.inr b)
  change y.1 ≤ (1+t)^2*t^2*x.1^2 ∧ y.2.1 = (1+t)^2*t^2*x.2.1^2 ∧ y.2.2.1 = y.2.2.2
  unfold x y
  rw [observe_eq,observe_eq,hw]
  exact summary_double _ _ hq

end RC.Mirror
end

theorem OMA.solution : OMA.R_random_cluster_connectivity_positive_correlation_R3_H3_R1.H1 := RC.Mirror.uniform_mirror
