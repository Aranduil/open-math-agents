import OMAStatements.S_restricted_chase_termination_guarded_multihead

-- Reduction restricted-chase-termination-guarded-multihead.R1 of Is all-instances restricted chase termination decidable for guarded (multi-head) existential rules?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_restricted_chase_termination_guarded_multihead_R1

open OMA.S_restricted_chase_termination_guarded_multihead

-- A bounded treewidth seed suffices. Its size need not be bounded.
-- The parent condition says that a bag meets the union of all earlier
-- bags only in elements of its parent. The bound counts rule syntax.
def H1 : Prop :=
  ∀ rs : RuleSet, IsGuarded rs →
    (∃ D, HasInfiniteFairDerivation rs D) →
    ∃ D, HasInfiniteFairDerivation rs D ∧
    ∃ (N : ℕ) (B : ℕ → Finset ℕ) (p : ℕ → ℕ),
      (∀ i < N, (B i).card ≤ (rs.rules.map fun r => 1 +
        (r.body.map fun a => 1 + rs.arity a.rel).sum +
        (r.head.map fun a => 1 + rs.arity a.rel).sum).sum) ∧
      (∀ i j, i < j → j < N → p j < j ∧ B i ∩ B j ⊆ B (p j)) ∧
      ∀ a ∈ D, ∃ t < N, ∀ x ∈ atomVars a, x ∈ B t

-- Sparsify chronology on a given decomposition. Even numbers denote values,
-- odd numbers events. The lower instance L supplies the body. The upper
-- instance U must still lack a head witness and all newly introduced values.
-- A candidate bound counts pinned subqueries of rule bodies and heads and
-- single-atom occurrence tests on both sides of each cut. At degree three
-- there are at most six oriented cuts incident to a bag.
def H2 : Prop :=
  ∀ rs : RuleSet, IsGuarded rs →
    ∀ n : ℕ, (rs.rules.map fun r => 1 +
      (r.body.map fun a => 1 + rs.arity a.rel).sum +
      (r.head.map fun a => 1 + rs.arity a.rel).sum).sum ≤ n →
    ∀ (D : Finset (Atom rs.numRels rs.arity)) (F : ℕ → Set (Atom rs.numRels rs.arity)),
    let bags := fun (E : ℕ → ℕ → Prop) (k : ℕ) =>
      ∃ (B : ℕ → Finset ℕ) (p : ℕ → ℕ),
        (∀ i, (B i).card ≤ k) ∧
        (∀ i j, i < j → p j < j ∧ B i ∩ B j ⊆ B (p j)) ∧
        (∀ a ∈ D, ∃ t, ∀ x ∈ atomVars a, 2*x ∈ B t) ∧
        (∀ i, ∃ t, 2*i+1 ∈ B t ∧ ∀ a ∈ F i, ∀ x ∈ atomVars a, 2*x ∈ B t) ∧
        ∀ i j, E i j → ∃ t, 2*i+1 ∈ B t ∧ 2*j+1 ∈ B t
    let fires := fun (i : ℕ) (L U : Set (Atom rs.numRels rs.arity)) =>
      ∃ r ∈ rs.rules, ∃ h,
        (∀ a ∈ r.body, applyAtom h a ∈ L) ∧ ¬ TriggerSatisfied U r h ∧
        F i = applyAtom h '' {b | b ∈ r.head} ∧
        Set.InjOn h {x | x ∉ bodyVars r} ∧
        ∀ b ∈ r.head, ∀ x ∈ atomVars b, x ∉ bodyVars r → ∀ a ∈ U, h x ∉ atomVars a
    let A := fun (P : ℕ → Prop) => (D : Set _) ∪ {a | ∃ j, P j ∧ a ∈ F j}
    bags (fun _ _ => False) (2*n+1) →
    (∀ i, fires i (A (· < i)) (A (· < i))) →
    ∃ E, (∀ i j, E i j → i < j) ∧ bags E (2*n + 1 + 18*(n+1)*(4*(n+1))^n) ∧
      ∀ i, fires i (A (fun j => Relation.TransGen E j i))
        (A (fun j => ¬ Relation.ReflTransGen E i j))

-- Static bounded treewidth satisfiability. The only order data are edges E.
-- Reachability specifies the two instances at each event. There is no
-- distinguished enumeration of the events or numerical fresh supply.
-- A possible route is monadic second-order interpretation in labelled trees.
def H3 : Prop :=
  ∀ W : List Bool → ℕ, Computable W →
  ∃ f : List Bool → Bool, Computable f ∧ ∀ rs : RuleSet, IsGuarded rs →
    (f (encRuleSet rs) = true ↔
    ∃ (D : Finset (Atom rs.numRels rs.arity)) (F : ℕ → Set (Atom rs.numRels rs.arity))
      (E : ℕ → ℕ → Prop),
    let bags := fun (E : ℕ → ℕ → Prop) (k : ℕ) =>
      ∃ (B : ℕ → Finset ℕ) (p : ℕ → ℕ),
        (∀ i, (B i).card ≤ k) ∧
        (∀ i j, i < j → p j < j ∧ B i ∩ B j ⊆ B (p j)) ∧
        (∀ a ∈ D, ∃ t, ∀ x ∈ atomVars a, 2*x ∈ B t) ∧
        (∀ i, ∃ t, 2*i+1 ∈ B t ∧ ∀ a ∈ F i, ∀ x ∈ atomVars a, 2*x ∈ B t) ∧
        ∀ i j, E i j → ∃ t, 2*i+1 ∈ B t ∧ 2*j+1 ∈ B t
    let fires := fun (i : ℕ) (L U : Set (Atom rs.numRels rs.arity)) =>
      ∃ r ∈ rs.rules, ∃ h,
        (∀ a ∈ r.body, applyAtom h a ∈ L) ∧ ¬ TriggerSatisfied U r h ∧
        F i = applyAtom h '' {b | b ∈ r.head} ∧
        Set.InjOn h {x | x ∉ bodyVars r} ∧
        ∀ b ∈ r.head, ∀ x ∈ atomVars b, x ∉ bodyVars r → ∀ a ∈ U, h x ∉ atomVars a
    let A := fun (P : ℕ → Prop) => (D : Set _) ∪ {a | ∃ j, P j ∧ a ∈ F j}
    bags E (W (encRuleSet rs)) ∧
    (∀ i, ¬ Relation.TransGen E i i) ∧
    (∀ i, Set.Finite {j | Relation.TransGen E j i}) ∧
    (∀ i, fires i (A (fun j => Relation.TransGen E j i))
        (A (fun j => ¬ Relation.ReflTransGen E i j))) ∧
    ∀ r ∈ rs.rules, ∀ h, (∀ a ∈ r.body, applyAtom h a ∈ A (fun _ => True)) →
      TriggerSatisfied (A (fun _ => True)) r h)

variable {rs : RuleSet}
  {I : ℕ → Set (Atom rs.numRels rs.arity)} {c : ℕ → ℕ}

lemma step_increases {A B : Set (Atom rs.numRels rs.arity)} {u v : ℕ}
    (s : ChaseStep rs A u B v) : A ⊂ B := by
  obtain ⟨r, _, h, act, rfl, _⟩ := s
  refine ⟨Set.subset_union_left, fun back => act.2 ?_⟩
  refine ⟨freshExt r h u, fun x hx => ?_, fun b hb => ?_⟩
  · simp [freshExt, hx]
  · exact back (Or.inr ⟨b, hb, rfl⟩)

lemma increasing (s : ∀ k, ChaseStep rs (I k) (c k) (I (k+1)) (c (k+1))) :
    Monotone I := by
  exact monotone_nat_of_le_succ fun k => (step_increases (s k)).1

lemma stage_of_list {α : Type} {J : ℕ → Set α} (mono : Monotone J)
    (l : List α) (h : ∀ a ∈ l, a ∈ ⋃ i, J i) :
    ∃ n, ∀ a ∈ l, a ∈ J n := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (h a (by simp))
    obtain ⟨m, hm⟩ := ih fun b hb => h b (by simp [hb])
    refine ⟨max n m, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hl
    · exact mono (le_max_left _ _) hn
    · exact mono (le_max_right _ _) (hm b hl)

-- A finite body or head in the union already occurs at some finite stage.
lemma fair_iff_model (mono : Monotone I) :
    (∀ k, ∀ r ∈ rs.rules, ∀ h, TriggerActive (I k) r h →
      ∃ m, k ≤ m ∧ ¬ TriggerActive (I m) r h) ↔
    ∀ r ∈ rs.rules, ∀ h, (∀ a ∈ r.body, applyAtom h a ∈ ⋃ k, I k) →
      TriggerSatisfied (⋃ k, I k) r h := by
  constructor
  · intro fair r hr h body
    obtain ⟨k,hk⟩ := stage_of_list mono (r.body.map (applyAtom h))
      (by simpa using body)
    have bk : ∀ a ∈ r.body, applyAtom h a ∈ I k := by simpa using hk
    by_contra bad
    have none : ∀ m, ¬ TriggerSatisfied (I m) r h := by
      rintro m ⟨g,e,w⟩
      exact bad ⟨g,e,fun b hb => Set.mem_iUnion.mpr ⟨m,w b hb⟩⟩
    obtain ⟨m, le, off⟩ := fair k r hr h ⟨bk, none k⟩
    exact off ⟨fun a ha => mono le (bk a ha), none m⟩
  · intro model k r hr h active
    obtain ⟨g,e,w⟩ := model r hr h fun a ha => Set.mem_iUnion.mpr ⟨k,active.1 a ha⟩
    obtain ⟨n,hn⟩ := stage_of_list mono (r.head.map (applyAtom g)) (by simpa using w)
    have bn : ∀ b ∈ r.head, applyAtom g b ∈ I n := by simpa using hn
    exact ⟨max k n,le_max_left _ _,fun act => act.2
      ⟨g,e,fun b hb => mono (le_max_right _ _) (bn b hb)⟩⟩

lemma sat_mono {A B : Set (Atom rs.numRels rs.arity)}
    {r : TGD rs.numRels rs.arity} {h : ℕ → ℕ} (sub : A ⊆ B)
    (s : TriggerSatisfied A r h) : TriggerSatisfied B r h := by
  obtain ⟨g,e,w⟩ := s
  exact ⟨g,e,fun b hb => sub (w b hb)⟩

-- Sort by a key that grows strictly along edges, with the event index as
-- a tie breaker. Enumerating the range skips gaps without starving any event.
lemma event_order {E : ℕ → ℕ → Prop}
    (dag : ∀ i, ¬ Relation.TransGen E i i)
    (fin : ∀ i, Set.Finite {j | Relation.TransGen E j i}) :
    ∃ t : ℕ → ℕ, Function.Bijective t ∧
      ∀ i j, Relation.TransGen E i j → t i < t j := by
  classical
  let B := fun i => insert i (fin i).toFinset
  have mem : ∀ i j, j ∈ B i ↔ j = i ∨ Relation.TransGen E j i := by
    intro i j
    simp [B]
  have ss : ∀ i j, Relation.TransGen E i j → B i ⊂ B j := by
    intro i j h
    refine ⟨fun k hk => (mem j k).mpr (Or.inr ?_), fun back => ?_⟩
    · rcases (mem i k).mp hk with rfl|g
      · exact h
      · exact g.trans h
    · rcases (mem i j).mp (back ((mem j j).mpr (Or.inl rfl))) with rfl|g
      · exact dag _ h
      · exact dag _ (g.trans h)
  let b := fun i => (B i).sup id + (B i).card
  have lo : ∀ i, i ≤ b i := by
    intro i
    exact le_trans (Finset.le_sup (f := id) ((mem i i).mpr (Or.inl rfl)))
      (Nat.le_add_right _ _)
  have lt : ∀ i j, Relation.TransGen E i j → b i < b j := by
    intro i j h
    exact Nat.add_lt_add_of_le_of_lt (Finset.sup_mono (ss i j h).1)
      (Finset.card_lt_card (ss i j h))
  let key := fun i => b i * b i + i
  have kl : ∀ i j, b i < b j → key i < key j := by
    intro i j h
    dsimp [key]
    nlinarith [lo i, Nat.mul_self_le_mul_self (show b i + 1 ≤ b j from h)]
  have inj : Function.Injective key := by
    intro i j e
    rcases lt_trichotomy (b i) (b j) with l|m|g
    · exact (ne_of_lt (kl i j l) e).elim
    · dsimp [key] at e
      rw [m] at e
      exact Nat.add_left_cancel e
    · exact (ne_of_lt (kl j i g) e.symm).elim
  let P := fun n => n ∈ Set.range key
  have inf : (Set.ofPred P).Infinite := Set.infinite_range_of_injective inj
  have eq := Nat.range_nth_of_infinite inf
  have st := Nat.nth_strictMono inf
  have ex : ∀ i, ∃ n, Nat.nth P n = key i := by
    intro i
    change key i ∈ Set.range (Nat.nth P)
    rw [eq]
    exact ⟨i,rfl⟩
  choose t ht using ex
  refine ⟨t,⟨fun i j e => inj ?_,fun n => ?_⟩,fun i j h => st.lt_iff_lt.mp ?_⟩
  · rw [← ht, ← ht, e]
  · have m : Nat.nth P n ∈ Set.ofPred P := eq ▸ Set.mem_range_self n
    obtain ⟨i,hi⟩ := m
    exact ⟨i,st.injective ((ht i).trans hi)⟩
  · rw [ht,ht]
    exact kl i j (lt i j h)

-- Relabel a disjoint family of fresh values, keeping seed values fixed.
lemma map_names (S : Set ℕ) (X : ℕ → Set ℕ) (g f : ℕ → ℕ → ℕ)
    (out : ∀ k, ∀ x ∈ X k, g k x ∉ S)
    (one : ∀ k, Set.InjOn (g k) (X k))
    (two : ∀ k l, k < l → ∀ x ∈ X k, ∀ y ∈ X l, g k x ≠ g l y) :
    ∃ u : ℕ → ℕ, (∀ x ∈ S, u x = x) ∧ ∀ k, ∀ x ∈ X k, u (g k x) = f k x := by
  classical
  let T : Set (ℕ × ℕ) := {a | a.2 ∈ X a.1}
  let G := fun a : ℕ × ℕ => g a.1 a.2
  have inj : Set.InjOn G T := by
    rintro ⟨i,x⟩ (hx : x ∈ X i) ⟨j,y⟩ (hy : y ∈ X j) (eq : g i x = g j y)
    rcases lt_trichotomy i j with h | rfl | h
    · exact (two i j h x hx y hy eq).elim
    · exact congrArg (fun z => (i,z)) (one i hx hy eq)
    · exact (two j i h y hy x hx eq.symm).elim
  let v := Function.invFunOn G T
  refine ⟨fun x => if x ∈ S then x else f (v x).1 (v x).2,
    fun x hx => if_pos hx, ?_⟩
  intro k x hx
  have eq : v (g k x) = (k,x) := inj.leftInvOn_invFunOn (x := (k,x)) hx
  simp only [if_neg (out k x hx),eq]

lemma atom_agree {a : Atom rs.numRels rs.arity} {h f : ℕ → ℕ}
    (eq : ∀ x ∈ atomVars a, h x = f x) :
    applyAtom h a = applyAtom f a := by
  unfold applyAtom
  congr 1
  exact funext fun i => eq _ ⟨i,rfl⟩

lemma atom_fix {a : Atom rs.numRels rs.arity} {f : ℕ → ℕ}
    (e : ∀ x ∈ atomVars a, f x = x) : applyAtom f a = a := by
  exact atom_agree (rs := rs) (f := id) e

lemma atom_preimage {a : Atom rs.numRels rs.arity} {h : ℕ → ℕ}
    {y : ℕ} (mem : y ∈ atomVars (applyAtom h a)) :
    ∃ x ∈ atomVars a, h x = y := by
  obtain ⟨i,rfl⟩ := mem
  exact ⟨a.args i,⟨i,rfl⟩,rfl⟩

lemma initial_bound {D : Finset (Atom rs.numRels rs.arity)}
    {a : Atom rs.numRels rs.arity} (ha : a ∈ D) {x : ℕ} (hx : x ∈ atomVars a) :
    x < freshBound D := by
  obtain ⟨i,rfl⟩ := hx
  exact lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := a.args)
    (Finset.mem_univ i))) (Finset.le_sup (s := D)
      (f := fun b => Finset.univ.sup b.args + 1) ha)

lemma head_bound {r : TGD rs.numRels rs.arity} {a : Atom rs.numRels rs.arity}
    (ha : a ∈ r.head) {x : ℕ} (hx : x ∈ atomVars a) :
    x ≤ headMaxVar r := by
  have aux : ∀ l : List ℕ, ∀ n ∈ l, n ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      intro n hn
      rcases List.mem_cons.mp hn with rfl|h
      · exact le_max_left _ _
      · exact le_trans (ih n h) (le_max_right _ _)
  obtain ⟨i,rfl⟩ := hx
  exact le_trans (Finset.le_sup (f := a.args) (Finset.mem_univ i))
    (aux _ _ (List.mem_map.mpr ⟨a,ha,rfl⟩))

lemma old_arg {A : Set (Atom rs.numRels rs.arity)}
    {r : TGD rs.numRels rs.arity} {h : ℕ → ℕ}
    (b : ∀ a ∈ r.body, applyAtom h a ∈ A) {x : ℕ} (hx : x ∈ bodyVars r) :
    ∃ a ∈ A, h x ∈ atomVars a := by
  obtain ⟨a,ha,i,rfl⟩ := hx
  exact ⟨_,b a ha,i,rfl⟩

lemma transport {A B : Set (Atom rs.numRels rs.arity)} {r : TGD rs.numRels rs.arity}
    {h f : ℕ → ℕ} (g : ℕ → ℕ) (map : ∀ a ∈ A, applyAtom g a ∈ B)
    (agree : ∀ x ∈ bodyVars r, g (h x) = f x)
    (sat : TriggerSatisfied A r h) : TriggerSatisfied B r f := by
  obtain ⟨u,e,w⟩ := sat
  refine ⟨g ∘ u, fun x hx => ?_,fun a ha => map _ (w a ha)⟩
  exact (congrArg g (e x hx)).trans (agree x hx)

lemma pull {A : Set (Atom rs.numRels rs.arity)} {u v : ℕ → ℕ}
    (undo : ∀ a ∈ A, ∀ x ∈ atomVars a, v (u x) = x) :
    ∀ a ∈ applyAtom u '' A, applyAtom v a ∈ A := by
  rintro _ ⟨a,ha,rfl⟩
  have e : applyAtom (v ∘ u) a = a := atom_fix (rs := rs) (undo a ha)
  exact e.symm ▸ ha

lemma push_model {A : Set (Atom rs.numRels rs.arity)} {u v : ℕ → ℕ}
    (undo : ∀ a ∈ A, ∀ x ∈ atomVars a, v (u x) = x)
    (model : ∀ r ∈ rs.rules, ∀ h, (∀ b ∈ r.body, applyAtom h b ∈ A) →
      TriggerSatisfied A r h) :
    ∀ r ∈ rs.rules, ∀ h, (∀ b ∈ r.body, applyAtom h b ∈ applyAtom u '' A) →
      TriggerSatisfied (applyAtom u '' A) r h := by
  intro r hr h b
  have sat := model r hr (v ∘ h) fun a ha => pull (rs := rs) undo _ (b a ha)
  refine transport (rs := rs) u (fun a ha => ⟨a,ha,rfl⟩) ?_ sat
  intro x hx
  obtain ⟨_,⟨a,ha,rfl⟩,mem⟩ := old_arg (rs := rs) b hx
  obtain ⟨y,hy,e⟩ := atom_preimage (rs := rs) mem
  change u (v (h x)) = h x
  rw [← e,undo a ha y hy]

lemma push_active {A : Set (Atom rs.numRels rs.arity)} {u v : ℕ → ℕ}
    (undo : ∀ a ∈ A, ∀ x ∈ atomVars a, v (u x) = x)
    {r : TGD rs.numRels rs.arity} {h : ℕ → ℕ}
    (act : TriggerActive A r h) : TriggerActive (applyAtom u '' A) r (u ∘ h) := by
  refine ⟨fun a ha => ⟨_,act.1 a ha,rfl⟩, fun sat => act.2 ?_⟩
  refine transport (rs := rs) v (pull (rs := rs) undo) ?_ sat
  intro x hx
  obtain ⟨a,ha,hy⟩ := old_arg (rs := rs) act.1 hx
  exact undo a ha _ hy

-- Align the names chosen in the event description with the prescribed
-- counters. The reverse map rules out spurious witnesses after renaming.
lemma canonical_run {D : Finset (Atom rs.numRels rs.arity)}
    (init : I 0 = (D : Set _))
    (steps : ∀ k, ∃ r ∈ rs.rules, ∃ h, TriggerActive (I k) r h ∧
      I (k+1) = I k ∪ applyAtom h '' {b | b ∈ r.head} ∧
      Set.InjOn h {x | x ∉ bodyVars r} ∧
      ∀ b ∈ r.head, ∀ x ∈ atomVars b, x ∉ bodyVars r → ∀ a ∈ I k, h x ∉ atomVars a)
    (model : ∀ r ∈ rs.rules, ∀ h, (∀ a ∈ r.body, applyAtom h a ∈ ⋃ k, I k) →
      TriggerSatisfied (⋃ k, I k) r h) :
    HasInfiniteFairDerivation rs D := by
  classical
  choose R hr h act add inj new using steps
  have mono : Monotone I := monotone_nat_of_le_succ fun k => by
    rw [add k]
    exact Set.subset_union_left
  let c : ℕ → ℕ := Nat.rec (freshBound D) (fun k n => n + headMaxVar (R k) + 1)
  have cm : Monotone c := monotone_nat_of_le_succ fun k => by
    change c k ≤ c k + headMaxVar (R k) + 1
    omega
  let S := {x | ∃ a ∈ D, x ∈ atomVars a}
  let X := fun k => {x | (∃ b ∈ (R k).head, x ∈ atomVars b) ∧ x ∉ bodyVars (R k)}
  let g := fun k x => c k + x
  have old : ∀ k, ∀ x ∈ X k, ∃ a ∈ I (k+1), h k x ∈ atomVars a := by
    rintro k x ⟨⟨b,hb,i,rfl⟩,_⟩
    rw [add k]
    exact ⟨_,Or.inr ⟨b,hb,rfl⟩,i,rfl⟩
  have apart : ∀ k, ∀ x ∈ X k, ∀ a ∈ I k, h k x ∉ atomVars a := by
    rintro k x ⟨⟨b,hb,hx⟩,out⟩
    exact new k b hb x hx out
  have ren : ∃ u : ℕ → ℕ, (∀ x ∈ S, u x = x) ∧
      ∀ k, ∀ x ∈ X k, u (h k x) = g k x := by
    refine map_names S X h g ?_ (fun k x hx y hy => inj k hx.2 hy.2) ?_
    · rintro k x hx ⟨a,ha,mem⟩
      exact apart k x hx a (mono (Nat.zero_le k) (by rw [init]; exact ha)) mem
    · intro k l lt x hx y hy eq
      obtain ⟨a,ha,mem⟩ := old k x hx
      exact apart l y hy a (mono lt ha) (eq ▸ mem)
  have rev : ∃ v : ℕ → ℕ, (∀ x ∈ S, v x = x) ∧
      ∀ k, ∀ x ∈ X k, v (g k x) = h k x := by
    refine map_names S X g h ?_ (fun _ _ _ _ _ e => Nat.add_left_cancel e) ?_
    · rintro k x _ ⟨a,ha,mem⟩
      have lt : g k x < c 0 := initial_bound (rs := rs) ha mem
      exact (not_lt_of_ge (le_trans (cm (Nat.zero_le k)) (Nat.le_add_right _ _))) lt
    · rintro k l lt x ⟨⟨a,ha,hx⟩,_⟩ y _ eq
      have bx := head_bound (rs := rs) ha hx
      have cl : c k + headMaxVar (R k) + 1 ≤ c l := cm lt
      dsimp [g] at eq
      omega
  obtain ⟨u,u0,hu⟩ := ren
  obtain ⟨v,v0,hv⟩ := rev
  have undo : ∀ k, ∀ a ∈ I k, ∀ x ∈ atomVars a, v (u x) = x := by
    intro k
    induction k with
    | zero =>
      rw [init]
      intro a ha x hx
      have xs : x ∈ S := ⟨a,ha,hx⟩
      rw [u0 x xs,v0 x xs]
    | succ k ih =>
      rw [add k]
      rintro a (ha | ⟨b,hb,rfl⟩) x hx
      · exact ih a ha x hx
      obtain ⟨y,hy,rfl⟩ := atom_preimage (rs := rs) hx
      by_cases byv : y ∈ bodyVars (R k)
      · obtain ⟨d,hd,mem⟩ := old_arg (rs := rs) (act k).1 byv
        exact ih d hd _ mem
      · have xy : y ∈ X k := ⟨⟨b,hb,hy⟩,byv⟩
        rw [hu k y xy,hv k y xy]
  let J := fun k => applyAtom u '' I k
  have ji : J 0 = (D : Set _) := by
    dsimp [J]
    rw [init]
    have fix : ∀ a ∈ D, applyAtom u a = a :=
      fun a ha => atom_fix (rs := rs) fun x hx => u0 _ ⟨a,ha,hx⟩
    ext a
    constructor
    · rintro ⟨b,hb,rfl⟩
      rw [fix b hb]
      exact hb
    · exact fun ha => ⟨a,ha,fix a ha⟩
  have js : ∀ k, ChaseStep rs (J k) (c k) (J (k+1)) (c (k+1)) := by
    intro k
    refine ⟨R k,hr k,u ∘ h k,push_active (rs := rs) (undo k) (act k),?_,rfl⟩
    dsimp [J]
    rw [add k,Set.image_union,Set.image_image]
    congr 1
    change _ = applyAtom (freshExt (R k) (u ∘ h k) (c k)) '' {b | b ∈ (R k).head}
    apply Set.image_congr
    intro b hb
    change applyAtom (u ∘ h k) b = _
    apply atom_agree (rs := rs)
    intro x hx
    by_cases mem : x ∈ bodyVars (R k)
    · simp [freshExt,mem]
    · simpa [freshExt,mem,g] using hu k x ⟨⟨b,hb,hx⟩,mem⟩
  refine ⟨J,c,ji,rfl,js,(fair_iff_model (rs := rs) (increasing js)).mpr ?_⟩
  have all : (⋃ k, J k) = applyAtom u '' (⋃ k, I k) := by
    simp only [J,Set.image_iUnion]
  rw [all]
  apply push_model (rs := rs) (v := v) _ model
  intro a ha
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp ha
  exact undo k a hk

-- In a topological enumeration each actual prefix lies between L and U.
lemma replay (D : Finset (Atom rs.numRels rs.arity))
    (F : ℕ → Set (Atom rs.numRels rs.arity)) (E : ℕ → ℕ → Prop)
    (dag : ∀ i, ¬ Relation.TransGen E i i)
    (fin : ∀ i, Set.Finite {j | Relation.TransGen E j i}) :
    let fires := fun (i : ℕ) (L U : Set (Atom rs.numRels rs.arity)) =>
      ∃ r ∈ rs.rules, ∃ h,
        (∀ a ∈ r.body, applyAtom h a ∈ L) ∧ ¬ TriggerSatisfied U r h ∧
        F i = applyAtom h '' {b | b ∈ r.head} ∧
        Set.InjOn h {x | x ∉ bodyVars r} ∧
        ∀ b ∈ r.head, ∀ x ∈ atomVars b, x ∉ bodyVars r → ∀ a ∈ U, h x ∉ atomVars a
    let A := fun (P : ℕ → Prop) => (D : Set _) ∪ {a | ∃ j, P j ∧ a ∈ F j}
    (∀ i, fires i (A (fun j => Relation.TransGen E j i))
        (A (fun j => ¬ Relation.ReflTransGen E i j))) →
    (∀ r ∈ rs.rules, ∀ h, (∀ a ∈ r.body, applyAtom h a ∈ A (fun _ => True)) →
      TriggerSatisfied (A (fun _ => True)) r h) →
    HasInfiniteFairDerivation rs D := by
  intro fires A events model
  obtain ⟨t,bt,ord⟩ := event_order dag fin
  let J := fun k => A (fun i => t i < k)
  have le : ∀ i j, Relation.ReflTransGen E i j → t i ≤ t j := by
    intro i j h
    induction h with
    | refl => exact le_rfl
    | tail _ e ih => exact le_trans ih (ord _ _ (.single e)).le
  have total : (⋃ k, J k) = A (fun _ => True) := by
    ext a
    constructor
    · intro h
      obtain ⟨k,ha⟩ := Set.mem_iUnion.mp h
      rcases ha with ha|⟨i,_,hi⟩
      · exact Or.inl ha
      · exact Or.inr ⟨i,trivial,hi⟩
    · rintro (ha|⟨i,_,hi⟩)
      · exact Set.mem_iUnion.mpr ⟨0,Or.inl ha⟩
      · exact Set.mem_iUnion.mpr ⟨t i+1,Or.inr ⟨i,Nat.lt_succ_self _,hi⟩⟩
  refine canonical_run (rs := rs) (I := J) (by simp [J,A]) ?_ (by rw [total]; exact model)
  intro k
  obtain ⟨i,rfl⟩ := bt.2 k
  have low : A (fun j => Relation.TransGen E j i) ⊆ J (t i) := by
    rintro a (ha|⟨j,hj,h⟩)
    · exact Or.inl ha
    · exact Or.inr ⟨j,ord _ _ hj,h⟩
  have up : J (t i) ⊆ A (fun j => ¬ Relation.ReflTransGen E i j) := by
    rintro a (ha|⟨j,hj,h⟩)
    · exact Or.inl ha
    · exact Or.inr ⟨j,fun e => (not_lt_of_ge (le _ _ e)) hj,h⟩
  obtain ⟨r,hr,h,b,ns,eq,inj,fresh⟩ := events i
  refine ⟨r,hr,h,⟨fun a ha => low (b a ha), fun s => ns (sat_mono (rs := rs) up s)⟩,
    ?_,inj,fun a ha x hx out d hd => fresh a ha x hx out d (up hd)⟩
  rw [← eq]
  ext a
  constructor
  · rintro (ha|⟨j,hj,hf⟩)
    · exact Or.inl (Or.inl ha)
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with lt|same
      · exact Or.inl (Or.inr ⟨j,lt,hf⟩)
      · exact Or.inr (bt.1 same ▸ hf)
  · rintro ((ha|⟨j,hj,hf⟩)|hf)
    · exact Or.inl ha
    · exact Or.inr ⟨j,Nat.lt_succ_of_lt hj,hf⟩
    · exact Or.inr ⟨i,Nat.lt_succ_self _,hf⟩

lemma run_bound {D : Finset (Atom rs.numRels rs.arity)}
    (init : I 0 = (D : Set _)) (first : c 0 = freshBound D)
    (s : ∀ k, ChaseStep rs (I k) (c k) (I (k+1)) (c (k+1))) :
    ∀ k, ∀ a ∈ I k, ∀ x ∈ atomVars a, x < c k := by
  intro k
  induction k with
  | zero =>
    rw [init,first]
    exact fun _ ha _ hx => initial_bound (rs := rs) ha hx
  | succ k ih =>
    obtain ⟨r,hr,h,act,e,l⟩ := s k
    rw [e,l]
    rintro a (ha|⟨b,hb,rfl⟩) x hx
    · have := ih a ha x hx
      omega
    obtain ⟨y,hy,rfl⟩ := atom_preimage (rs := rs) hx
    by_cases mem : y ∈ bodyVars r
    · obtain ⟨d,hd,hx⟩ := old_arg (rs := rs) act.1 mem
      have := ih d hd _ hx
      simp only [freshExt,if_pos mem]
      omega
    · have := head_bound (rs := rs) hb hy
      simp only [freshExt,if_neg mem]
      omega

lemma support_list (r : TGD rs.numRels rs.arity) (h : ℕ → ℕ) :
    ∃ S : Finset ℕ, S.card ≤ (r.head.map fun a => rs.arity a.rel).sum ∧
      ∀ x, x ∈ S ↔ ∃ a ∈ applyAtom h '' {b | b ∈ r.head}, x ∈ atomVars a := by
  let vals := fun a : Atom rs.numRels rs.arity => List.ofFn (fun i => h (a.args i))
  refine ⟨(r.head.flatMap vals).toFinset,?_,?_⟩
  · refine le_trans (List.toFinset_card_le _) ?_
    simp [vals,List.length_flatMap]
  · intro x
    rw [List.mem_toFinset,List.mem_flatMap]
    constructor
    · rintro ⟨b,hb,mem⟩
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp mem
      exact ⟨_,⟨b,hb,rfl⟩,i,hi⟩
    · rintro ⟨_,⟨b,hb,rfl⟩,i,hi⟩
      exact ⟨b,hb,List.mem_ofFn.mpr ⟨i,hi⟩⟩

-- Every old value used by one firing belongs to the same earlier atom.
lemma guard_parent (guard : IsGuarded rs) {A : Set (Atom rs.numRels rs.arity)}
    {r : TGD rs.numRels rs.arity} (hr : r ∈ rs.rules) {h : ℕ → ℕ}
    (body : ∀ a ∈ r.body, applyAtom h a ∈ A)
    (fresh : ∀ b ∈ r.head, ∀ x ∈ atomVars b, x ∉ bodyVars r →
      ∀ a ∈ A, h x ∉ atomVars a) :
    ∃ d ∈ A, ∀ a ∈ applyAtom h '' {b | b ∈ r.head}, ∀ x ∈ atomVars a,
      (∃ b ∈ A, x ∈ atomVars b) → x ∈ atomVars d := by
  obtain ⟨g,hg,cov⟩ := guard r hr
  refine ⟨_,body g hg,?_⟩
  rintro _ ⟨b,hb,rfl⟩ x hx ⟨a,ha,old⟩
  obtain ⟨y,hy,rfl⟩ := atom_preimage (rs := rs) hx
  have byv : y ∈ bodyVars r := by
    by_contra out
    exact fresh b hb y hy out a ha old
  obtain ⟨i,rfl⟩ := cov y byv
  exact ⟨i,rfl⟩

-- Keep only used values in seed bags. Attach each head and its event to
-- an earlier bag containing the instantiated guard. No time edges yet.
lemma extend_bags {D : Finset (Atom rs.numRels rs.arity)}
    {F : ℕ → Set (Atom rs.numRels rs.arity)}
    (guard : IsGuarded rs) (init : I 0 = (D : Set _))
    (add : ∀ i, I (i+1) = I i ∪ F i)
    (events : ∀ i, ∃ r ∈ rs.rules, ∃ h,
        (∀ a ∈ r.body, applyAtom h a ∈ I i) ∧ ¬ TriggerSatisfied (I i) r h ∧
        F i = applyAtom h '' {b | b ∈ r.head} ∧
        Set.InjOn h {x | x ∉ bodyVars r} ∧
        ∀ b ∈ r.head, ∀ x ∈ atomVars b, x ∉ bodyVars r → ∀ a ∈ I i, h x ∉ atomVars a)
    {K N : ℕ} {C : ℕ → Finset ℕ} {q : ℕ → ℕ}
    (size : ∀ i < N, (C i).card ≤ K)
    (par : ∀ i j, i < j → j < N → q j < j ∧ C i ∩ C j ⊆ C (q j))
    (covers : ∀ a ∈ D, ∃ t < N, ∀ x ∈ atomVars a, x ∈ C t) :
    let bags := fun (E : ℕ → ℕ → Prop) (k : ℕ) =>
      ∃ (B : ℕ → Finset ℕ) (p : ℕ → ℕ),
        (∀ i, (B i).card ≤ k) ∧
        (∀ i j, i < j → p j < j ∧ B i ∩ B j ⊆ B (p j)) ∧
        (∀ a ∈ D, ∃ t, ∀ x ∈ atomVars a, 2*x ∈ B t) ∧
        (∀ i, ∃ t, 2*i+1 ∈ B t ∧ ∀ a ∈ F i, ∀ x ∈ atomVars a, 2*x ∈ B t) ∧
        ∀ i j, E i j → ∃ t, 2*i+1 ∈ B t ∧ 2*j+1 ∈ B t
    bags (fun _ _ => False) (K + 1 + (rs.rules.map fun r => (r.head.map fun a => rs.arity a.rel).sum).sum) := by
  classical
  intro bags
  let M := (rs.rules.map fun r => (r.head.map fun a => rs.arity a.rel).sum).sum
  have fin : ∀ i, ∃ S : Finset ℕ, S.card ≤ M ∧
      ∀ x, x ∈ S ↔ ∃ a ∈ F i, x ∈ atomVars a := by
    intro i
    obtain ⟨r,hr,h,_,_,eq,_⟩ := events i
    obtain ⟨S,b,s⟩ := support_list (rs := rs) r h
    rw [eq]
    exact ⟨S,le_trans b (List.single_le_sum (fun x _ => Nat.zero_le x)
      _ (List.mem_map.mpr ⟨r,hr,rfl⟩)),s⟩
  choose S sc sm using fin
  let Dval := fun x => ∃ a ∈ D, x ∈ atomVars a
  let B := fun j => if j < N then
      ((C j).filter Dval).image (fun x => 2*x)
    else insert (2*(j-N)+1) ((S (j-N)).image (fun x => 2*x))
  have seed : ∀ i < N, ∀ z, z ∈ B i ↔ ∃ x, (x ∈ C i ∧ Dval x) ∧ 2*x = z := by
    intro i hi z
    simp only [B,if_pos hi,Finset.mem_image,Finset.mem_filter]
  have later : ∀ k z, z ∈ B (N+k) ↔ z = 2*k+1 ∨ ∃ x ∈ S k, 2*x = z := by
    intro k z
    simp [B,Finset.mem_image]
  have initial : ∀ a ∈ D, ∃ t < N, ∀ x ∈ atomVars a, 2*x ∈ B t := by
    intro a ha
    obtain ⟨t,ht,w⟩ := covers a ha
    exact ⟨t,ht,fun x hx => (seed t ht _).mpr ⟨x,⟨w x hx,a,ha,hx⟩,rfl⟩⟩
  have support : ∀ i, ∀ a ∈ F i, ∀ x ∈ atomVars a, 2*x ∈ B (N+i) :=
    fun i a ha x hx => (later i _).mpr (Or.inr ⟨x,(sm i x).mpr ⟨a,ha,hx⟩,rfl⟩)
  have prior : ∀ i, ∀ a ∈ I i, ∃ t < N+i, ∀ x ∈ atomVars a, 2*x ∈ B t := by
    intro i
    induction i with
    | zero => rw [init,Nat.add_zero]; exact initial
    | succ i ih =>
      rw [add i]
      rintro a (ha|ha)
      · obtain ⟨t,ht,w⟩ := ih a ha
        exact ⟨t,by omega,w⟩
      · exact ⟨N+i,by omega,support i a ha⟩
  have mono : Monotone I := monotone_nat_of_le_succ fun k => by
    rw [add k]
    exact Set.subset_union_left
  have prev : ∀ k i, i < N+k → ∀ z ∈ B i,
      (∃ j < k, z = 2*j+1) ∨ (∃ x, 2*x = z ∧ ∃ a ∈ I k, x ∈ atomVars a) := by
    intro k i hi z hz
    by_cases s : i < N
    · obtain ⟨x,⟨_,a,ha,hx⟩,e⟩ := (seed i s z).mp hz
      exact Or.inr ⟨x,e,a,mono (Nat.zero_le k) (by rw [init]; exact ha),hx⟩
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt s)
      rcases (later j z).mp hz with e|⟨x,hx,e⟩
      · exact Or.inl ⟨j,by omega,e⟩
      obtain ⟨a,ha,xa⟩ := (sm j x).mp hx
      exact Or.inr ⟨x,e,a,mono (show j+1 ≤ k by omega) (by rw [add]; exact Or.inr ha),xa⟩
  have parent : ∀ j, ∃ t, ∀ i, i < j → t < j ∧ B i ∩ B j ⊆ B t := by
    intro j
    by_cases sj : j < N
    · refine ⟨q j,fun i hij => ?_⟩
      obtain ⟨lt,sub⟩ := par i j hij sj
      refine ⟨lt,fun z hz => ?_⟩
      obtain ⟨hi,hj⟩ := Finset.mem_inter.mp hz
      obtain ⟨x,⟨hx,hv⟩,ex⟩ := (seed i (by omega) z).mp hi
      obtain ⟨y,⟨hy,_⟩,ey⟩ := (seed j sj z).mp hj
      have : y = x := by omega
      subst y
      exact (seed (q j) (by omega) z).mpr
        ⟨x,⟨sub (Finset.mem_inter.mpr ⟨hx,hy⟩),hv⟩,ex⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt sj)
    obtain ⟨r,hr,h,body,_,eq,_,fresh⟩ := events k
    obtain ⟨d,hd,cover⟩ := guard_parent guard hr body fresh
    obtain ⟨t,ht,w⟩ := prior k d hd
    refine ⟨t,fun i hi => ⟨ht,fun z hz => ?_⟩⟩
    obtain ⟨u,v⟩ := Finset.mem_inter.mp hz
    rcases prev k i hi z u with ⟨l,hl,el⟩|⟨x,ex,old⟩
    · rcases (later k z).mp v with e|⟨y,_,e⟩ <;> omega
    rcases (later k z).mp v with e|⟨y,hy,ey⟩
    · omega
    have : y = x := by omega
    subst y
    obtain ⟨a,ha,hx⟩ := (sm k x).mp hy
    rw [eq] at ha
    rw [← ex]
    exact w x (cover a ha x hx old)
  choose p hp using parent
  refine ⟨B,p,?_,fun i j h => hp j i h,?_,?_,fun _ _ h => h.elim⟩
  · intro j
    change (B j).card ≤ K + 1 + M
    dsimp [B]
    split
    next h =>
      have := le_trans (Finset.card_image_le (f := fun x : ℕ => 2*x))
        (le_trans (Finset.card_filter_le (C j) Dval) (size j h))
      omega
    next h =>
      refine le_trans (Finset.card_insert_le _ _) ?_
      have := le_trans (Finset.card_image_le (f := fun x : ℕ => 2*x)) (sc (j-N))
      omega
  · intro a ha
    obtain ⟨t,_,w⟩ := initial a ha
    exact ⟨t,w⟩
  · exact fun k => ⟨N+k,(later k _).mpr (Or.inl rfl),support k⟩

lemma record_run {D : Finset (Atom rs.numRels rs.arity)}
    (init : I 0 = (D : Set _)) (first : c 0 = freshBound D)
    (s : ∀ k, ChaseStep rs (I k) (c k) (I (k+1)) (c (k+1))) :
    ∃ F : ℕ → Set (Atom rs.numRels rs.arity),
    (∀ i, I (i+1) = I i ∪ F i) ∧
    ∀ i, ∃ r ∈ rs.rules, ∃ h,
      (∀ a ∈ r.body, applyAtom h a ∈ I i) ∧ ¬ TriggerSatisfied (I i) r h ∧
      F i = applyAtom h '' {b | b ∈ r.head} ∧
      Set.InjOn h {x | x ∉ bodyVars r} ∧
      ∀ b ∈ r.head, ∀ x ∈ atomVars b, x ∉ bodyVars r → ∀ a ∈ I i, h x ∉ atomVars a := by
  have bound := run_bound init first s
  choose R hr h act add _ using s
  let u := fun i => freshExt (R i) (h i) (c i)
  refine ⟨fun i => applyAtom (u i) '' {b | b ∈ (R i).head},add,?_⟩
  intro i
  have agree : ∀ x ∈ bodyVars (R i), u i x = h i x :=
    fun x hx => by simp [u,freshExt,hx]
  refine ⟨R i,hr i,u i,?_,?_,rfl,?_,?_⟩
  · intro a ha
    rw [atom_agree (rs := rs) (a := a) (h := u i) (f := h i)
      (fun x hx => agree x ⟨a,ha,hx⟩)]
    exact (act i).1 a ha
  · rintro ⟨g,hg,w⟩
    exact (act i).2 ⟨g,fun x hx => (hg x hx).trans (agree x hx),w⟩
  · intro x hx y hy e
    change x ∉ bodyVars (R i) at hx
    change y ∉ bodyVars (R i) at hy
    simpa [u,freshExt,hx,hy] using e
  · intro b hb x hx out a ha mem
    have t := bound i a ha _ mem
    simp only [u,freshExt,if_neg out] at t
    omega

lemma prefix_union {D : Finset (Atom rs.numRels rs.arity)}
    {F : ℕ → Set (Atom rs.numRels rs.arity)}
    (init : I 0 = (D : Set _)) (add : ∀ i, I (i+1) = I i ∪ F i) :
    let A := fun (P : ℕ → Prop) => (D : Set _) ∪ {a | ∃ j, P j ∧ a ∈ F j}
    (∀ i, A (· < i) = I i) ∧ A (fun _ => True) = ⋃ k, I k := by
  intro A
  have pre : ∀ i, A (· < i) = I i := by
    intro i
    induction i with
    | zero => simp [A,init]
    | succ k ih =>
      rw [add k,← ih]
      ext a
      constructor
      · rintro (h|⟨j,hj,h⟩)
        · exact Or.inl (Or.inl h)
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with lt|rfl
        · exact Or.inl (Or.inr ⟨j,lt,h⟩)
        · exact Or.inr h
      · rintro ((h|⟨j,hj,h⟩)|h)
        · exact Or.inl h
        · exact Or.inr ⟨j,Nat.lt_succ_of_lt hj,h⟩
        · exact Or.inr ⟨k,Nat.lt_succ_self _,h⟩
  refine ⟨pre,?_⟩
  ext a
  constructor
  · rintro (h|⟨j,_,h⟩)
    · exact Set.mem_iUnion.mpr ⟨0,by rw [init]; exact h⟩
    · exact Set.mem_iUnion.mpr ⟨j+1,by rw [add]; exact Or.inr h⟩
  · intro h
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp h
    rw [← pre k] at hk
    rcases hk with h|⟨j,_,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨j,trivial,h⟩

lemma finite_past {E : ℕ → ℕ → Prop} (ord : ∀ i j, E i j → i < j) :
    (∀ i, ¬ Relation.TransGen E i i) ∧ ∀ i, Set.Finite {j | Relation.TransGen E j i} := by
  have lt : ∀ i j, Relation.TransGen E i j → i < j := by
    intro i j e
    induction e with
    | single h => exact ord _ _ h
    | tail _ h ih => exact lt_trans ih (ord _ _ h)
  exact ⟨fun i h => (lt_irrefl i) (lt _ _ h),fun i =>
    (Set.finite_Iio i).subset fun _ h => lt _ _ h⟩

-- Compute the enlarged bag bound directly from the code length.
lemma width_computable : Computable (fun l : List Bool =>
    let n := l.length
    2*n + 1 + 18*(n+1)*(4*(n+1))^n) := by
  have power : Primrec₂ (fun a n : ℕ => a ^ n) := by
    have iter : Primrec₂ (fun a : ℕ => fun p : ℕ × ℕ => p.2 * a) :=
      Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst
    have recu := Primrec.nat_rec (Primrec.const 1) iter
    have eq : (fun a n : ℕ => a ^ n) =
        fun a n : ℕ => Nat.rec 1 (fun _ v => v * a) n := by
      funext a n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ,ih]
    rw [eq]
    exact recu
  have len : Primrec (fun l : List Bool => l.length) := Primrec.list_length
  have plus := Primrec.nat_add.comp len (Primrec.const 1)
  apply Primrec.to_comp
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) len) (Primrec.const 1))
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 18) plus)
      (power.comp (Primrec.nat_mul.comp (Primrec.const 4) plus) len))

lemma cost_flat {α β : Type} (l : List α) (f : α → List β) (c : α → ℕ)
    (h : ∀ x, c x ≤ (f x).length) :
    (l.map c).sum ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append]
    exact Nat.add_le_add (h a) ih

lemma cost_atoms (l : List (Atom rs.numRels rs.arity)) :
    (l.map fun a => 1 + rs.arity a.rel).sum ≤ (encAtomList l).length := by
  unfold encAtomList
  rw [List.length_append]
  refine le_trans (cost_flat l _ _ ?_) (Nat.le_add_right _ _)
  intro a
  simp only [List.length_cons,encAtom,List.length_append]
  have lb : ∀ z : List (List Bool), (∀ u ∈ z, 1 ≤ u.length) →
      z.length ≤ z.flatten.length := by
    intro z
    induction z with
    | nil => simp
    | cons b bs ih =>
      intro h
      have one := h b (by simp)
      have more := ih fun u hu => h u (by simp [hu])
      simp only [List.length_cons,List.flatten_cons,List.length_append]
      omega
  have w := lb (List.ofFn fun i => encNat (a.args i)) (by
    intro u hu
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
    simp [encNat])
  rw [List.length_ofFn] at w
  omega

-- Each argument contributes at least one bit, as do atom and rule tags.
lemma encoded_cost (rs : RuleSet) :
    (rs.rules.map fun r => 1 +
      (r.body.map fun a => 1 + rs.arity a.rel).sum +
      (r.head.map fun a => 1 + rs.arity a.rel).sum).sum ≤ (encRuleSet rs).length := by
  let c := fun r : TGD rs.numRels rs.arity => 1 +
      (r.body.map fun a => 1 + rs.arity a.rel).sum +
      (r.head.map fun a => 1 + rs.arity a.rel).sum
  have h := cost_flat rs.rules
    (fun r => true :: encAtomList r.body ++ encAtomList r.head) c (by
      intro r
      have b := cost_atoms (rs := rs) r.body
      have t := cost_atoms (rs := rs) r.head
      simp only [c,List.length_cons,List.length_append]
      omega)
  change (rs.rules.map c).sum ≤ _
  unfold encRuleSet
  simp only [List.length_append]
  omega

lemma sum_map_le {α : Type} (l : List α) (f g : α → ℕ) (sub : ∀ a, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (sub a) ih

lemma bag_cost (rs : RuleSet) :
    (rs.rules.map fun r => 1 +
      (r.body.map fun a => 1 + rs.arity a.rel).sum +
      (r.head.map fun a => 1 + rs.arity a.rel).sum).sum + 1 +
    (rs.rules.map fun r => (r.head.map fun a => rs.arity a.rel).sum).sum ≤
      2*(encRuleSet rs).length+1 := by
  have bound : (rs.rules.map fun r => (r.head.map fun a => rs.arity a.rel).sum).sum ≤ (encRuleSet rs).length := by
    refine le_trans (sum_map_le rs.rules _ _ ?_) (encoded_cost rs)
    intro r
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact sum_map_le r.head _ _ fun a => Nat.le_add_left _ _
  have s := encoded_cost rs
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_restricted_chase_termination_guarded_multihead.main := by
  intro seed order h3
  obtain ⟨f,cf,test⟩ := h3 _ width_computable
  refine ⟨fun x => bif f x then false else true,
    cf.cond (Computable.const false) (Computable.const true),?_⟩
  intro rs guard
  have flip : ((bif f (encRuleSet rs) then false else true) = true) ↔
      ¬ f (encRuleSet rs) = true := by
    cases f (encRuleSet rs) <;> simp
  rw [flip,test rs guard]
  constructor
  · intro none D bad
    obtain ⟨D',⟨I,c,init,first,s,fair⟩,N,C,q,sz,par,cov⟩ := seed rs guard ⟨D,bad⟩
    obtain ⟨F,add,events⟩ := record_run init first s
    have bags := extend_bags guard init add events sz par cov
    obtain ⟨pref,tot⟩ := prefix_union (rs := rs) init add
    obtain ⟨B,p,bsize,rest⟩ := bags
    have sched := order rs guard _ (encoded_cost rs) D' F
      ⟨B,p,fun i => le_trans (bsize i) (bag_cost rs),rest⟩
    obtain ⟨E,lt,bags',ev⟩ := sched (fun i => by rw [pref i]; exact events i)
    obtain ⟨dag,fin⟩ := finite_past lt
    apply none
    refine ⟨D',F,E,bags',dag,fin,ev,?_⟩
    rw [tot]
    exact (fair_iff_model (rs := rs) (increasing s)).mp fair
  · rintro term ⟨D,F,E,_,dag,fin,ev,model⟩
    exact term D (replay (rs := rs) D F E dag fin ev model)

end OMA.R_restricted_chase_termination_guarded_multihead_R1
