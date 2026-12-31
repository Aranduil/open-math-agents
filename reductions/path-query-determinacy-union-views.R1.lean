import OMAStatements.S_path_query_determinacy_union_views

-- Reduction path-query-determinacy-union-views.R1
-- Credit: @HenryHe520
-- Source: Francis, ICDT 2015, sections 4 and 5.
-- Desk notes by @SirMacke suggested Post's theorem and removing
-- views with lengths above the target by padding.
--
-- H1 asks for a primitive recursive divisor, a polynomial cutoff,
-- a linear bound on negative witnesses above it, and a normal
-- form for the remaining possible failures of finite transfer.
-- H2 is a question about separating sets on a countable graph.
-- It involves neither computability nor finite determinacy.
-- The conclusion only requires tests for views inside the two
-- boundaries of thickness p. It suffices to test paths with
-- a non-common step and an internal vertex whose rank does
-- not exceed either endpoint rank. The graph can be replaced.
--
-- The reduction proves that the two steps suffice. In particular:
-- restricted_transfer combines a finite diagram search with a
-- compactness argument. The lemma valley_finite constructs a
-- finite counterexample from the tests in H2. Its proof moves
-- both endpoints through finite boundaries, adds common paths
-- controlled by two sets of lengths, and uses a quotient whose
-- refinement depth increases with the rank. For paths with no
-- such internal vertex, one of the two orientations permits
-- lifting all the way to the specified representatives.
-- The independent lemma chain_tests gives a possible way to
-- construct the tests by excluding infinite triangular arrays.

open OMA.S_path_query_determinacy_union_views
namespace OMA.R_path_query_determinacy_union_views_R1

lemma pre_iter {X : Type} (R : SetRel X X) (n : ℕ) (a : Set X) (x : X) :
    x ∈ R.preimage^[n] a ↔ ∃ y ∈ a, x ∈ R.preimage^[n] {y} := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply', SetRel.mem_preimage]
    constructor
    · rintro ⟨z, hz, he⟩
      obtain ⟨y, hy, h⟩ := (ih z).1 hz
      exact ⟨y, hy, z, h, he⟩
    · rintro ⟨y, hy, z, h, he⟩
      exact ⟨z, (ih z).2 ⟨y, hy, h⟩, he⟩


section

variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]

lemma prAll {f : X → List Y} {p : X → Y → Prop} (hf : Primrec f)
    (hp : PrimrecPred fun z : Y × X => p z.2 z.1) :
    PrimrecPred fun x => ∀ y ∈ f x, p x y := by
  have h : PrimrecRel fun (y : Y) (x : X) => p x y := hp
  exact h.forall_mem_list.comp hf Primrec.id

lemma prEx {f : X → List Y} {p : X → Y → Prop} (hf : Primrec f)
    (hp : PrimrecPred fun z : Y × X => p z.2 z.1) :
    PrimrecPred fun x => ∃ y ∈ f x, p x y := by
  have h : PrimrecRel fun (y : Y) (x : X) => p x y := hp
  exact h.exists_mem_list.comp hf Primrec.id

lemma prMem {a : X → Y} {l : X → List Y} (ha : Primrec a) (hl : Primrec l) :
    PrimrecPred fun x => a x ∈ l x := by
  exact (prEx (p := fun x y => y = a x) hl
    (Primrec.eq.comp Primrec.fst (ha.comp Primrec.snd))).of_eq fun x => by simp

lemma prImp {p q : X → Prop} (hp : PrimrecPred p) (hq : PrimrecPred q) :
    PrimrecPred fun x => p x → q x :=
  (hp.not.or hq).of_eq fun _ => by tauto

lemma prIff {p q : X → Prop} (hp : PrimrecPred p) (hq : PrimrecPred q) :
    PrimrecPred fun x => p x ↔ q x :=
  ((prImp hp hq).and (prImp hq hp)).of_eq fun _ => by tauto

lemma prProd {f : X → List Y} {g : X → List Z} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun x => f x ×ˢ g x := by
  have h : Primrec fun x => (f x).flatMap fun y => (g x).map fun z => (y, z) :=
    Primrec.list_flatMap hf (Primrec.list_map (hg.comp Primrec.fst)
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
  refine h.of_eq fun x => ?_
  induction f x with
  | nil => rfl
  | cons y l ih => rw [List.flatMap_cons, List.product_cons, ih]

lemma prSublists : Primrec (@List.sublists X) := by
  have step : Primrec₂ fun (_ : List X) (p : X × List (List X)) =>
      p.2.flatMap fun l => [l, p.1 :: l] := by
    refine Primrec.list_flatMap (Primrec.snd.comp Primrec.snd) ?_
    exact Primrec.list_cons.comp Primrec.snd
      (Primrec.list_cons.comp
        (Primrec.list_cons.comp
          (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
        (Primrec.const []))
  refine (Primrec.list_foldr Primrec.id (Primrec.const [[]]) step).of_eq fun l => ?_
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [id_eq, List.foldr_cons, List.sublists_cons] at ih ⊢
    rw [ih]
    rfl

lemma reExNat {p : X → ℕ → Prop} (hp : PrimrecPred (fun q : X × ℕ => p q.1 q.2)) :
    REPred fun x => ∃ n, p x n := by
  classical
  have h : Partrec fun x => Nat.rfind fun n => Part.some (decide (p x n)) :=
    Partrec.rfind hp.computablePred.decide.partrec
  refine h.dom_re.of_eq fun x => Nat.rfind_dom.trans ?_
  simp [Part.mem_some_iff]

end


lemma prFits :
    let fits := fun (Ss : List (List ℕ)) (k n : ℕ) =>
    2 ≤ n ∧ k < n ∧ ∀ S ∈ Ss, ∀ l ∈ S, l < n
    PrimrecPred (fun x : (List (List ℕ) × ℕ) × ℕ => fits x.1.1 x.1.2 x.2) := by
  intro fits
  unfold fits
  refine (Primrec.nat_le.comp (Primrec.const _) Primrec.snd).and ?_
  refine (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).and ?_
  apply prAll (Primrec.fst.comp Primrec.fst)
  apply prAll Primrec.fst
  exact Primrec.nat_lt.comp Primrec.fst (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))

lemma prValid :
    let valid := fun (Ss : List (List ℕ)) (k : ℕ) =>
    1 ≤ k ∧ ∀ S ∈ Ss, ∀ l ∈ S, 1 ≤ l
    PrimrecPred (fun x : List (List ℕ) × ℕ => valid x.1 x.2) := by
  intro valid
  unfold valid
  refine (Primrec.nat_le.comp (Primrec.const _) Primrec.snd).and ?_
  apply prAll Primrec.fst
  apply prAll Primrec.fst
  exact Primrec.nat_le.comp (Primrec.const _) Primrec.fst

lemma prTable :
    let table := fun n : ℕ =>
    ([true, false] ×ˢ (List.range n ×ˢ (List.range n ×ˢ List.range n))).sublists
    Primrec table := by
  intro table
  exact prSublists.comp (prProd (Primrec.const [true,false])
    (prProd Primrec.list_range (prProd Primrec.list_range Primrec.list_range)))

lemma prIdx {X : Type} [Primcodable X] {c : X → Bool} {i j a : X → ℕ}
    (hc : Primrec c) (hi : Primrec i) (hj : Primrec j) (ha : Primrec a) :
    let idx := fun (d : Bool) (x y a : ℕ) => Nat.pair x (Nat.pair y (Nat.pair a (if d then 1 else 0))) + 2
    Primrec fun x => idx (c x) (i x) (j x) (a x) := by
  intro idx
  exact Primrec.nat_add.comp (Primrec₂.natPair.comp hi
    (Primrec₂.natPair.comp hj (Primrec₂.natPair.comp ha
      (Primrec.ite (Primrec.eq.comp hc (Primrec.const true)) (Primrec.const 1)
        (Primrec.const 0))))) (Primrec.const 2)

lemma prEntry {X : Type} [Primcodable X] {p : X → List (Bool × ℕ × ℕ × ℕ)}
    {d : X → Bool} {l i j : X → ℕ}
    (hp : Primrec p) (hd : Primrec d) (hl : Primrec l) (hi : Primrec i) (hj : Primrec j) :
    PrimrecPred fun x => (d x, l x, i x, j x) ∈ p x :=
  prMem (hd.pair (hl.pair (hi.pair hj))) hp


set_option maxHeartbeats 900000 in
lemma prTest (big : Bool) :
    let idx := fun (d : Bool) (x y a : ℕ) => Nat.pair x (Nat.pair y (Nat.pair a (if d then 1 else 0))) + 2
    let trial := fun (big : Bool) (Ss : List (List ℕ)) (k n : ℕ)
      (P : Bool → ℕ → ℕ → ℕ → Prop) =>
    P true k 0 1 ∧ ¬ P false k 0 1 ∧
    (∀ i ∈ List.range n, ∀ j ∈ List.range n, ∀ S ∈ Ss,
      (∃ l ∈ S, P true l i j) ↔ ∃ l ∈ S, P false l i j) ∧
    (∀ d ∈ [true, false], ∀ i ∈ List.range n, ∀ j ∈ List.range n,
      ∀ a ∈ List.range n, a+2 < n →
      (∀ z ∈ List.range n, P d 1 i z → P d (a+1) z j → P d (a+2) i j) ∧
      (P d (a+2) i j →
        (big = true → idx d i j a < n →
          P d 1 i (idx d i j a) ∧ P d (a+1) (idx d i j a) j) ∧
        (big = false → ∃ z ∈ List.range n, P d 1 i z ∧ P d (a+1) z j)))
    let table := fun n : ℕ =>
    ([true, false] ×ˢ (List.range n ×ˢ (List.range n ×ˢ List.range n))).sublists
    PrimrecPred (fun x : (List (List ℕ) × ℕ) × ℕ =>
      ∃ p ∈ table x.2, trial big x.1.1 x.1.2 x.2 (fun d l i j => (d,l,i,j) ∈ p)) := by
  intro idx trial table
  apply prEx (prTable.comp Primrec.snd)
  dsimp only [trial]
  have hk : Primrec fun q : List (Bool × ℕ × ℕ × ℕ) × (List (List ℕ) × ℕ) × ℕ =>
      q.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  refine (prEntry Primrec.fst (Primrec.const true) hk (Primrec.const 0) (Primrec.const 1)).and ?_
  refine (prEntry Primrec.fst (Primrec.const false) hk (Primrec.const 0) (Primrec.const 1)).not.and ?_
  have hn := Primrec.list_range.comp
    (Primrec.snd.comp (@Primrec.snd (List (Bool × ℕ × ℕ × ℕ)) ((List (List ℕ) × ℕ) × ℕ) _ _))
  apply PrimrecPred.and
  · apply prAll hn
    apply prAll (hn.comp Primrec.snd)
    apply prAll (Primrec.fst.comp (Primrec.fst.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    apply prIff
    all_goals
      apply prEx Primrec.fst
      exact prEntry (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
        (Primrec.snd.comp Primrec.snd)))) (Primrec.const _) Primrec.fst
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  · apply prAll (Primrec.const [true,false])
    apply prAll (hn.comp Primrec.snd)
    apply prAll (hn.comp (Primrec.snd.comp Primrec.snd))
    apply prAll (hn.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    have hq : Primrec fun q : ℕ × ℕ × ℕ × Bool × List (Bool × ℕ × ℕ × ℕ) ×
        (List (List ℕ) × ℕ) × ℕ => q.2.2.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have hp := Primrec.fst.comp hq
    have hn' := Primrec.snd.comp (Primrec.snd.comp hq)
    have ha : Primrec fun q : ℕ × ℕ × ℕ × Bool × List (Bool × ℕ × ℕ × ℕ) ×
        (List (List ℕ) × ℕ) × ℕ => q.1 := Primrec.fst
    have hj : Primrec fun q : ℕ × ℕ × ℕ × Bool × List (Bool × ℕ × ℕ × ℕ) ×
        (List (List ℕ) × ℕ) × ℕ => q.2.1 := Primrec.fst.comp Primrec.snd
    have hi : Primrec fun q : ℕ × ℕ × ℕ × Bool × List (Bool × ℕ × ℕ × ℕ) ×
        (List (List ℕ) × ℕ) × ℕ => q.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hd : Primrec fun q : ℕ × ℕ × ℕ × Bool × List (Bool × ℕ × ℕ × ℕ) ×
        (List (List ℕ) × ℕ) × ℕ => q.2.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have hs := prIdx hd hi hj ha
    have ha1 := Primrec.nat_add.comp ha (Primrec.const 1)
    have ha2 := Primrec.nat_add.comp ha (Primrec.const 2)
    have hL := prEntry hp hd ha2 hi hj
    refine prImp (Primrec.nat_lt.comp ha2 hn') (PrimrecPred.and ?_ (prImp hL ?_))
    · apply prAll (Primrec.list_range.comp hn')
      exact prImp (prEntry (hp.comp Primrec.snd) (hd.comp Primrec.snd) (Primrec.const 1)
        (hi.comp Primrec.snd) Primrec.fst)
        (prImp (prEntry (hp.comp Primrec.snd) (hd.comp Primrec.snd) (ha1.comp Primrec.snd)
          Primrec.fst (hj.comp Primrec.snd)) (hL.comp Primrec.snd))
    · refine PrimrecPred.and ?_ ?_
      · exact prImp (Primrec.eq.comp (Primrec.const big) (Primrec.const true))
          (prImp (Primrec.nat_lt.comp hs hn')
            ((prEntry hp hd (Primrec.const 1) hi hs).and (prEntry hp hd ha1 hs hj)))
      · refine prImp (Primrec.eq.comp (Primrec.const big) (Primrec.const false)) ?_
        apply prEx (Primrec.list_range.comp hn')
        exact (prEntry (hp.comp Primrec.snd) (hd.comp Primrec.snd) (Primrec.const 1)
          (hi.comp Primrec.snd) Primrec.fst).and
          (prEntry (hp.comp Primrec.snd) (hd.comp Primrec.snd) (ha1.comp Primrec.snd)
            Primrec.fst (hj.comp Primrec.snd))


/- Two distinguished vertices and a fresh choice of intermediate vertex
for each pair of endpoints, colour and positive tail length. -/
lemma label_choices {X : Type} (s t : X) (pick : Bool → X → X → ℕ → X) :
    let idx := fun (d : Bool) (x y a : ℕ) => Nat.pair x (Nat.pair y (Nat.pair a (if d then 1 else 0))) + 2
    ∃ f : ℕ → X, f 0 = s ∧ f 1 = t ∧
      ∀ d i j a, f (idx d i j a) = pick d (f i) (f j) a := by
  intro idx
  let h : (n : ℕ) → ((m : ℕ) → m < n → X) → X
    | 0, _ => s
    | 1, _ => t
    | n + 2, g =>
      let i := n.unpair.1
      let j := n.unpair.2.unpair.1
      let a := n.unpair.2.unpair.2.unpair.1
      let d := n.unpair.2.unpair.2.unpair.2 == 1
      pick d (g i (by
          have hi := Nat.left_le_pair n.unpair.1 n.unpair.2
          rw [Nat.pair_unpair] at hi
          dsimp [i]; omega))
        (g j (by
          have h₁ := Nat.right_le_pair n.unpair.1 n.unpair.2
          have h₂ := Nat.left_le_pair n.unpair.2.unpair.1 n.unpair.2.unpair.2
          rw [Nat.pair_unpair] at h₁ h₂
          dsimp [j]; omega)) a
  refine ⟨fun n => Nat.strongRecOn (motive := fun _ => X) n h, ?_, ?_, ?_⟩
  · dsimp only; rw [Nat.strongRecOn_eq]
  · dsimp only; rw [Nat.strongRecOn_eq]
  · intro d i j a
    dsimp only
    rw [Nat.strongRecOn_eq h (idx d i j a)]
    cases d <;> simp [idx, h]

lemma lift_choices {m : ℕ} (E : Bool → Fin m → Fin m → Prop) (s t : Fin m) :
    let idx := fun (d : Bool) (x y a : ℕ) => Nat.pair x (Nat.pair y (Nat.pair a (if d then 1 else 0))) + 2
    ∃ f : ℕ → Fin m, f 0 = s ∧ f 1 = t ∧
      ∀ d i j a, Walk (E d) (a+2) (f i) (f j) →
        E d (f i) (f (idx d i j a)) ∧ Walk (E d) (a+1) (f (idx d i j a)) (f j) := by
  intro idx
  have aux : ∀ d u v a, ∃ z, Walk (E d) (a+2) u v →
      E d u z ∧ Walk (E d) (a+1) z v := by
    intro d u v a
    by_cases hh : Walk (E d) (a+2) u v
    · obtain ⟨z, hz⟩ := hh
      exact ⟨z, fun _ => hz⟩
    · exact ⟨s, fun h => (hh h).elim⟩
  choose pick hp using aux
  obtain ⟨f, hs, ht, hf⟩ := label_choices s t pick
  refine ⟨f, hs, ht, fun d i j a h => ?_⟩
  rw [show f (idx d i j a) = _ from hf d i j a]
  exact hp _ _ _ _ h

lemma cover_choices {m n : ℕ} (s t : Fin m) (h : m + 2 ≤ n) :
    ∃ f : ℕ → Fin m, f 0 = s ∧ f 1 = t ∧ ∀ v : Fin m, ∃ i < n, f i = v := by
  let f : ℕ → Fin m
    | 0 => s
    | 1 => t
    | i + 2 => if hi : i < m then ⟨i, hi⟩ else s
  refine ⟨f, rfl, rfl, fun v => ⟨v.val+2, by omega, ?_⟩⟩
  simp [f, v.isLt]


lemma cut_table (P : Bool → ℕ → ℕ → ℕ → Prop) (n : ℕ) :
    let table := fun n : ℕ =>
    ([true, false] ×ˢ (List.range n ×ˢ (List.range n ×ˢ List.range n))).sublists
    ∃ p ∈ table n, ∀ (d : Bool) (l i j : ℕ), l < n → i < n → j < n →
      ((d,l,i,j) ∈ p ↔ P d l i j) := by
  classical
  intro table
  let fill := fun z : Bool × ℕ × ℕ × ℕ => decide (P z.1 z.2.1 z.2.2.1 z.2.2.2)
  let coords := [true, false] ×ˢ (List.range n ×ˢ (List.range n ×ˢ List.range n))
  refine ⟨coords.filter fill, List.mem_sublists.2 List.filter_sublist, ?_⟩
  intro d l i j hl hi hj
  cases d <;> simp [coords, fill, hl, hi, hj]

lemma one_edge {m : ℕ} (E : Fin m → Fin m → Prop) (x y : Fin m) :
    Walk E 1 x y ↔ E x y := by
  simp [Walk]

lemma finite_failure {Ss : List (List ℕ)} {k : ℕ} (h : ¬ Determines Ss k) :
    ∃ m, ∃ E : Bool → Fin m → Fin m → Prop, ∃ s t,
      (∀ S ∈ Ss, ∀ x y, query (E true) S x y ↔ query (E false) S x y) ∧
      Walk (E true) k s t ∧ ¬ Walk (E false) k s t := by
  simp only [Determines, not_forall] at h
  obtain ⟨m, E, F, hv, s, t, hw⟩ := h
  by_cases he : Walk E k s t
  · exact ⟨m, fun d => if d then E else F, s, t, hv, he,
      fun hf => hw ⟨fun _ => hf, fun _ => he⟩⟩
  · refine ⟨m, fun d => if d then F else E, s, t, fun S hS x y => (hv S hS x y).symm, ?_, he⟩
    by_contra hf
    exact hw ⟨fun h => (he h).elim, fun h => (hf h).elim⟩

lemma produce_table {Ss : List (List ℕ)} {k n m : ℕ}
    (E : Bool → Fin m → Fin m → Prop) (s t : Fin m)
    (h : ∀ S ∈ Ss, ∀ x y, query (E true) S x y ↔ query (E false) S x y)
    (ht : Walk (E true) k s t) (hf : ¬ Walk (E false) k s t) (big : Bool) :
    let idx := fun (d : Bool) (x y a : ℕ) => Nat.pair x (Nat.pair y (Nat.pair a (if d then 1 else 0))) + 2
    let trial := fun (big : Bool) (Ss : List (List ℕ)) (k n : ℕ)
      (P : Bool → ℕ → ℕ → ℕ → Prop) =>
    P true k 0 1 ∧ ¬ P false k 0 1 ∧
    (∀ i ∈ List.range n, ∀ j ∈ List.range n, ∀ S ∈ Ss,
      (∃ l ∈ S, P true l i j) ↔ ∃ l ∈ S, P false l i j) ∧
    (∀ d ∈ [true, false], ∀ i ∈ List.range n, ∀ j ∈ List.range n,
      ∀ a ∈ List.range n, a+2 < n →
      (∀ z ∈ List.range n, P d 1 i z → P d (a+1) z j → P d (a+2) i j) ∧
      (P d (a+2) i j →
        (big = true → idx d i j a < n →
          P d 1 i (idx d i j a) ∧ P d (a+1) (idx d i j a) j) ∧
        (big = false → ∃ z ∈ List.range n, P d 1 i z ∧ P d (a+1) z j)))
    let table := fun n : ℕ =>
    ([true, false] ×ˢ (List.range n ×ˢ (List.range n ×ˢ List.range n))).sublists
    let test := fun (big : Bool) (Ss : List (List ℕ)) (k n : ℕ) =>
    ∃ p ∈ table n, trial big Ss k n (fun d l i j => (d,l,i,j) ∈ p)
    let fits := fun (Ss : List (List ℕ)) (k n : ℕ) =>
    2 ≤ n ∧ k < n ∧ ∀ S ∈ Ss, ∀ l ∈ S, l < n
    fits Ss k n → (big = false → m + 2 ≤ n) → test big Ss k n := by
  intro idx trial table test fits hn hm
  obtain ⟨hn, hk, hs⟩ := hn
  have labels : ∃ f : ℕ → Fin m, f 0 = s ∧ f 1 = t ∧
      (big = true → ∀ d i j a, Walk (E d) (a+2) (f i) (f j) →
        E d (f i) (f (idx d i j a)) ∧ Walk (E d) (a+1) (f (idx d i j a)) (f j)) ∧
      (big = false → ∀ v : Fin m, ∃ i < n, f i = v) := by
    cases big with
    | true =>
      obtain ⟨f, h0, h1, hstep⟩ := lift_choices E s t
      exact ⟨f, h0, h1, fun _ => hstep, by simp⟩
    | false =>
      obtain ⟨f, h0, h1, hstep⟩ := cover_choices s t (hm rfl)
      exact ⟨f, h0, h1, by simp, fun _ => hstep⟩
  obtain ⟨f, h0, h1, hstep, hsur⟩ := labels
  obtain ⟨p, hp, hem⟩ := cut_table (fun d l i j => Walk (E d) l (f i) (f j)) n
  have mem (d : Bool) (l i j : ℕ) (hl : l < n) (hi : i < n) (hj : j < n) :
      (d,l,i,j) ∈ p ↔ Walk (E d) l (f i) (f j) := hem d l i j hl hi hj
  have edge (d : Bool) (i j : ℕ) (hi : i < n) (hj : j < n) :
      (d,1,i,j) ∈ p ↔ E d (f i) (f j) := (mem d 1 i j hn hi hj).trans (one_edge _ _ _)
  refine ⟨p, hp, (mem true k 0 1 hk (by omega) hn).2 ?_,
    mt (mem false k 0 1 hk (by omega) hn).1 ?_, ?_, ?_⟩
  · rwa [h0, h1]
  · rwa [h0, h1]
  · intro i hi j hj S hS
    have he (d : Bool) : (∃ l ∈ S, (d,l,i,j) ∈ p) ↔ query (E d) S (f i) (f j) :=
      exists_congr fun l => and_congr_right fun hl =>
        mem d l i j (hs S hS l hl) (List.mem_range.1 hi) (List.mem_range.1 hj)
    exact (he true).trans ((h S hS _ _).trans (he false).symm)
  · intro d _ i hi j hj a _ ha
    replace hi := List.mem_range.1 hi
    replace hj := List.mem_range.1 hj
    constructor
    · intro z hz hed hw
      replace hz := List.mem_range.1 hz
      exact (mem d _ _ _ ha hi hj).2 ⟨f z, (edge d i z hi hz).1 hed,
        (mem d (a+1) z j (by omega) hz hj).1 hw⟩
    · intro hh
      have w := (mem d _ _ _ ha hi hj).1 hh
      constructor
      · intro hb hz
        obtain ⟨he, hg⟩ := hstep hb d i j a w
        exact ⟨(edge d _ _ hi hz).2 he, (mem d (a+1) _ _ (by omega) hz hj).2 hg⟩
      · intro hb
        obtain ⟨v, he, hg⟩ := w
        obtain ⟨z, hz, rfl⟩ := hsur hb v
        exact ⟨z, List.mem_range.2 hz, (edge d _ _ hi hz).2 he,
          (mem d (a+1) _ _ (by omega) hz hj).2 hg⟩

lemma realize_finite {Ss : List (List ℕ)} {k n : ℕ}
    (hp : ∀ S ∈ Ss, ∀ l ∈ S, 1 ≤ l) (hk : 1 ≤ k) :
    let idx := fun (d : Bool) (x y a : ℕ) => Nat.pair x (Nat.pair y (Nat.pair a (if d then 1 else 0))) + 2
    let trial := fun (big : Bool) (Ss : List (List ℕ)) (k n : ℕ)
      (P : Bool → ℕ → ℕ → ℕ → Prop) =>
    P true k 0 1 ∧ ¬ P false k 0 1 ∧
    (∀ i ∈ List.range n, ∀ j ∈ List.range n, ∀ S ∈ Ss,
      (∃ l ∈ S, P true l i j) ↔ ∃ l ∈ S, P false l i j) ∧
    (∀ d ∈ [true, false], ∀ i ∈ List.range n, ∀ j ∈ List.range n,
      ∀ a ∈ List.range n, a+2 < n →
      (∀ z ∈ List.range n, P d 1 i z → P d (a+1) z j → P d (a+2) i j) ∧
      (P d (a+2) i j →
        (big = true → idx d i j a < n →
          P d 1 i (idx d i j a) ∧ P d (a+1) (idx d i j a) j) ∧
        (big = false → ∃ z ∈ List.range n, P d 1 i z ∧ P d (a+1) z j)))
    let table := fun n : ℕ =>
    ([true, false] ×ˢ (List.range n ×ˢ (List.range n ×ˢ List.range n))).sublists
    let test := fun (big : Bool) (Ss : List (List ℕ)) (k n : ℕ) =>
    ∃ p ∈ table n, trial big Ss k n (fun d l i j => (d,l,i,j) ∈ p)
    let fits := fun (Ss : List (List ℕ)) (k n : ℕ) =>
    2 ≤ n ∧ k < n ∧ ∀ S ∈ Ss, ∀ l ∈ S, l < n
    fits Ss k n → test false Ss k n → ¬ Determines Ss k := by
  intro idx trial table test fits hh ht
  obtain ⟨hn, hkn, hs⟩ := hh
  obtain ⟨p, _, hyes, hno, hv, hr⟩ := ht
  let E := fun (d : Bool) (i j : Fin n) => (d, 1, i.val, j.val) ∈ p
  have hwalk (d : Bool) (a : ℕ) (ha : a+1 < n) (i j : Fin n) :
      Walk (E d) (a+1) i j ↔ (d, a+1, i.val, j.val) ∈ p := by
    induction a generalizing i with
    | zero => exact one_edge _ _ _
    | succ a ih =>
      have step := hr d (by cases d <;> simp) i.val (List.mem_range.2 i.isLt) j.val
        (List.mem_range.2 j.isLt) a (List.mem_range.2 (by omega)) ha
      rw [Walk]
      constructor
      · rintro ⟨z, he, hw⟩
        exact step.1 z.val (List.mem_range.2 z.isLt) he ((ih (by omega) z).1 hw)
      · intro hw
        obtain ⟨z, hz, he, hw'⟩ := (step.2 hw).2 rfl
        let w : Fin n := ⟨z, List.mem_range.1 hz⟩
        exact ⟨w, he, (ih (by omega) w).2 hw'⟩
  have he (d : Bool) (l : ℕ) (hl : 1 ≤ l) (hl' : l < n) (i j : Fin n) :
      Walk (E d) l i j ↔ (d, l, i.val, j.val) ∈ p := by
    cases l with
    | zero => omega
    | succ a => exact hwalk d a hl' i j
  have views : ∀ S ∈ Ss, ∀ i j, query (E true) S i j ↔ query (E false) S i j := by
    intro S hS i j
    have hq (d : Bool) : query (E d) S i j ↔ ∃ l ∈ S, (d,l,i.val,j.val) ∈ p :=
      exists_congr fun l => and_congr_right fun hl => he d l (hp S hS _ hl) (hs S hS _ hl) i j
    rw [hq, hq]
    exact hv i.val (List.mem_range.2 i.isLt) j.val (List.mem_range.2 j.isLt) S hS
  intro h
  have transfer := h _ _ _ views ⟨0, by omega⟩ ⟨1, hn⟩
  rw [he true k hk hkn, he false k hk hkn] at transfer
  exact hno (transfer.1 hyes)


open Filter

lemma fits_above (Ss : List (List ℕ)) (k : ℕ) :
    let fits := fun (Ss : List (List ℕ)) (k n : ℕ) =>
    2 ≤ n ∧ k < n ∧ ∀ S ∈ Ss, ∀ l ∈ S, l < n
    ∃ b : ℕ, ∀ n ≥ b, fits Ss k n := by
  intro fits
  obtain ⟨m, hm⟩ := Ss.flatten.finite_toSet.bddAbove
  refine ⟨m+k+2, fun n hn => ⟨by omega, by omega, ?_⟩⟩
  intro S hS l hl
  have h : l ≤ m := hm (show l ∈ Ss.flatten from List.mem_flatten.2 ⟨S,hS,hl⟩)
  omega

/- A compactness step using the product of countably many copies of Bool.
The same finite table must agree at all the requested coordinates at once. -/
lemma table_limit {I : Type} [Countable I] (L : ℕ → List I) :
    ∃ P : I → Prop, ∀ (l : List I) (N : ℕ), ∃ n ≥ N, ∀ i ∈ l, i ∈ L n ↔ P i := by
  classical
  let f : ℕ → I → Bool := fun n i => decide (i ∈ L n)
  obtain ⟨u, φ, hφ, h⟩ := CompactSpace.tendsto_subseq f
  refine ⟨fun i => u i = true, fun l N => ?_⟩
  have match_all : ∀ᶠ n in atTop, ∀ i ∈ l, f (φ n) i = u i := by
    apply (Filter.eventually_all_finite l.finite_toSet).2
    intro i _
    have ht := (tendsto_pi_nhds.1 h i).eventually
      (p := fun b => b ∈ ({u i} : Set Bool))
      ((isOpen_discrete _).mem_nhds (Set.mem_singleton _))
    exact ht
  obtain ⟨n, hn, hm⟩ := ((eventually_ge_atTop N).and match_all).exists
  refine ⟨φ n, hn.trans (hφ.id_le n), ?_⟩
  intro i hi
  simp only [← hm i hi, f, decide_eq_true_eq]

lemma power_table (P : Bool → ℕ → ℕ → ℕ → Prop)
    (h : ∀ d i j a, P d (a+2) i j ↔ ∃ z, P d 1 i z ∧ P d (a+1) z j) :
    ∃ R : Bool → SetRel ℕ ℕ, ∀ d l, 1 ≤ l → ∀ i j,
      i ∈ (R d).preimage^[l] {j} ↔ P d l i j := by
  let R := fun d => ({p : ℕ × ℕ | P d 1 p.1 p.2} : SetRel ℕ ℕ)
  refine ⟨R, fun d l hl i j => ?_⟩
  cases l with
  | zero => omega
  | succ a =>
    clear hl
    induction a generalizing i with
    | zero => simp [R]
    | succ a ih =>
      rw [Function.iterate_succ_apply', SetRel.mem_preimage, h d i j a]
      exact exists_congr fun z => ((and_congr (ih z) Iff.rfl).trans and_comm)


/- The large mode of the finite table test uses a fixed witness index.
Once the index is present, the witness cannot escape to infinity. -/
lemma realize_countable {Ss : List (List ℕ)} {k : ℕ}
    (hp : ∀ S ∈ Ss, ∀ l ∈ S, 1 ≤ l) (hk : 1 ≤ k) :
    let idx := fun (d : Bool) (x y a : ℕ) => Nat.pair x (Nat.pair y (Nat.pair a (if d then 1 else 0))) + 2
    let trial := fun (big : Bool) (Ss : List (List ℕ)) (k n : ℕ)
      (P : Bool → ℕ → ℕ → ℕ → Prop) =>
    P true k 0 1 ∧ ¬ P false k 0 1 ∧
    (∀ i ∈ List.range n, ∀ j ∈ List.range n, ∀ S ∈ Ss,
      (∃ l ∈ S, P true l i j) ↔ ∃ l ∈ S, P false l i j) ∧
    (∀ d ∈ [true, false], ∀ i ∈ List.range n, ∀ j ∈ List.range n,
      ∀ a ∈ List.range n, a+2 < n →
      (∀ z ∈ List.range n, P d 1 i z → P d (a+1) z j → P d (a+2) i j) ∧
      (P d (a+2) i j →
        (big = true → idx d i j a < n →
          P d 1 i (idx d i j a) ∧ P d (a+1) (idx d i j a) j) ∧
        (big = false → ∃ z ∈ List.range n, P d 1 i z ∧ P d (a+1) z j)))
    let table := fun n : ℕ =>
    ([true, false] ×ˢ (List.range n ×ˢ (List.range n ×ˢ List.range n))).sublists
    let test := fun (big : Bool) (Ss : List (List ℕ)) (k n : ℕ) =>
    ∃ p ∈ table n, trial big Ss k n (fun d l i j => (d,l,i,j) ∈ p)
    let fits := fun (Ss : List (List ℕ)) (k n : ℕ) =>
    2 ≤ n ∧ k < n ∧ ∀ S ∈ Ss, ∀ l ∈ S, l < n
    let separates := fun R : Bool → SetRel ℕ ℕ =>
      (∀ S ∈ Ss, ∀ x y, (∃ n ∈ S, x ∈ (R true).preimage^[n] {y}) ↔
        (∃ n ∈ S, x ∈ (R false).preimage^[n] {y})) ∧
      0 ∈ (R true).preimage^[k] {1} ∧ 0 ∉ (R false).preimage^[k] {1}
    (∀ n, fits Ss k n → test true Ss k n) → ∃ R, separates R := by
  classical
  intro idx trial table test fits separates h
  obtain ⟨b, hb⟩ := fits_above Ss k
  have ht (n : ℕ) : ∃ p : List (Bool × ℕ × ℕ × ℕ), b ≤ n →
      trial true Ss k n (fun d l i j => (d,l,i,j) ∈ p) := by
    by_cases hn : b ≤ n
    · obtain ⟨p, _, hh⟩ := h n (hb n hn)
      exact ⟨p, fun _ => hh⟩
    · exact ⟨[], fun hh => (hn hh).elim⟩
  choose L hL using ht
  obtain ⟨f, hf⟩ := table_limit L
  let P := fun (d : Bool) (l i j : ℕ) => f (d,l,i,j)
  have step : ∀ d i j a, P d (a+2) i j ↔ ∃ z, P d 1 i z ∧ P d (a+1) z j := by
    intro d i j a
    have local_step (z : ℕ) : (P d (a+2) i j → z = idx d i j a → P d 1 i z ∧ P d (a+1) z j) ∧
        (P d 1 i z → P d (a+1) z j → P d (a+2) i j) := by
      obtain ⟨n, hn, hem⟩ := hf [(d,a+2,i,j), (d,1,i,z), (d,a+1,z,j)] (b+i+j+a+z+3)
      have hs := (hL n (by omega)).2.2.2 d (by cases d <;> simp)
        i (List.mem_range.2 (by omega)) j (List.mem_range.2 (by omega))
        a (List.mem_range.2 (by omega)) (by omega)
      have h1 : (d,a+2,i,j) ∈ L n ↔ P d (a+2) i j := hem _ (by simp)
      have h2 : (d,1,i,z) ∈ L n ↔ P d 1 i z := hem _ (by simp)
      have h3 : (d,a+1,z,j) ∈ L n ↔ P d (a+1) z j := hem _ (by simp)
      rw [← h1, ← h2, ← h3]
      constructor
      · rintro h rfl
        exact (hs.2 h).1 rfl (by omega)
      · exact hs.1 z (List.mem_range.2 (by omega))
    constructor
    · intro ha
      exact ⟨idx d i j a, (local_step _).1 ha rfl⟩
    · rintro ⟨z, he, hw⟩
      exact (local_step z).2 he hw
  obtain ⟨R, hR⟩ := power_table P step
  refine ⟨R, ?_, ?_⟩
  · intro S hS i j
    obtain ⟨n, hn, hem⟩ := hf (S.flatMap fun l => [(true,l,i,j), (false,l,i,j)]) (b+i+j+1)
    have hq (d : Bool) :
        (∃ l ∈ S, i ∈ (R d).preimage^[l] {j}) ↔ ∃ l ∈ S, (d,l,i,j) ∈ L n := by
      refine exists_congr fun l => and_congr_right fun hl => ?_
      exact (hR d l (hp S hS _ hl) i j).trans (hem _ (List.mem_flatMap.2
        ⟨l, hl, by cases d <;> simp⟩)).symm
    rw [hq, hq]
    exact (hL n (by omega)).2.2.1 i (List.mem_range.2 (by omega))
      j (List.mem_range.2 (by omega)) S hS
  · obtain ⟨n, hn, hem⟩ := hf [(true,k,0,1), (false,k,0,1)] b
    have hh := hL n hn
    exact ⟨(hR true k hk 0 1).2 ((hem _ (by simp)).1 hh.1),
      fun hno => hh.2.1 ((hem _ (by simp)).2 ((hR false k hk 0 1).1 hno))⟩


/- Finite controllability suffices. Run two searches: one enumerates finite
graphs, the other looks for a finite obstruction to a countable diagram. -/
set_option maxHeartbeats 900000 in
lemma restricted_transfer (good : List (List ℕ) × ℕ → Prop) (pr : PrimrecPred good)
    (transfer : ∀ (Ss : List (List ℕ)) (k : ℕ), (∀ S ∈ Ss, ∀ l ∈ S, 1 ≤ l) → 1 ≤ k → good (Ss,k) →
      let separates := fun R : Bool → SetRel ℕ ℕ =>
        (∀ S ∈ Ss, ∀ x y, (∃ n ∈ S, x ∈ (R true).preimage^[n] {y}) ↔
          (∃ n ∈ S, x ∈ (R false).preimage^[n] {y})) ∧
        0 ∈ (R true).preimage^[k] {1} ∧ 0 ∉ (R false).preimage^[k] {1}
      (∃ R, separates R) → ¬ Determines Ss k) :
    ∃ d : List (List ℕ) × ℕ → Bool, Computable d ∧
      ∀ (Ss : List (List ℕ)) (k : ℕ), (∀ S ∈ Ss, ∀ l ∈ S, 1 ≤ l) → 1 ≤ k → good (Ss,k) →
        (d (Ss,k) = true ↔ Determines Ss k) := by
  let idx := fun (d : Bool) (x y a : ℕ) => Nat.pair x (Nat.pair y (Nat.pair a (if d then 1 else 0))) + 2
  let trial := fun (big : Bool) (Ss : List (List ℕ)) (k n : ℕ)
      (P : Bool → ℕ → ℕ → ℕ → Prop) =>
    P true k 0 1 ∧ ¬ P false k 0 1 ∧
    (∀ i ∈ List.range n, ∀ j ∈ List.range n, ∀ S ∈ Ss,
      (∃ l ∈ S, P true l i j) ↔ ∃ l ∈ S, P false l i j) ∧
    (∀ d ∈ [true, false], ∀ i ∈ List.range n, ∀ j ∈ List.range n,
      ∀ a ∈ List.range n, a+2 < n →
      (∀ z ∈ List.range n, P d 1 i z → P d (a+1) z j → P d (a+2) i j) ∧
      (P d (a+2) i j →
        (big = true → idx d i j a < n →
          P d 1 i (idx d i j a) ∧ P d (a+1) (idx d i j a) j) ∧
        (big = false → ∃ z ∈ List.range n, P d 1 i z ∧ P d (a+1) z j)))
  let table := fun n : ℕ =>
    ([true, false] ×ˢ (List.range n ×ˢ (List.range n ×ˢ List.range n))).sublists
  let test := fun (big : Bool) (Ss : List (List ℕ)) (k n : ℕ) =>
    ∃ p ∈ table n, trial big Ss k n (fun d l i j => (d,l,i,j) ∈ p)
  let fits := fun (Ss : List (List ℕ)) (k n : ℕ) =>
    2 ≤ n ∧ k < n ∧ ∀ S ∈ Ss, ∀ l ∈ S, l < n
  let valid := fun (Ss : List (List ℕ)) (k : ℕ) =>
    1 ≤ k ∧ (∀ S ∈ Ss, ∀ l ∈ S, 1 ≤ l) ∧ good (Ss,k)
  let yes := fun x : List (List ℕ) × ℕ => valid x.1 x.2 ∧ Determines x.1 x.2
  have hv : PrimrecPred fun p : (List (List ℕ) × ℕ) × ℕ =>
      valid p.1.1 p.1.2 := by
    refine (prValid.and pr).comp Primrec.fst |>.of_eq ?_
    exact fun _ => and_assoc
  have hfit : PrimrecPred fun p : (List (List ℕ) × ℕ) × ℕ =>
      fits p.1.1 p.1.2 p.2 := prFits
  have ht (big : Bool) : PrimrecPred fun p : (List (List ℕ) × ℕ) × ℕ =>
      test big p.1.1 p.1.2 p.2 := prTest big
  have hy : REPred yes := by
    have h := reExNat (p := fun x : List (List ℕ) × ℕ => fun n =>
        valid x.1 x.2 ∧ fits x.1 x.2 n ∧ ¬ test true x.1 x.2 n)
      (hv.and (hfit.and (ht true).not))
    refine h.of_eq ?_
    rintro ⟨Ss,k⟩
    change (∃ n, valid Ss k ∧ fits Ss k n ∧ ¬ test true Ss k n) ↔
      valid Ss k ∧ Determines Ss k
    constructor
    · rintro ⟨n, hx, hn, hno⟩
      refine ⟨hx, ?_⟩
      by_contra hf
      obtain ⟨m, E, s, t, hq, he, hf⟩ := finite_failure hf
      exact hno (produce_table E s t hq he hf true hn (by simp))
    · rintro ⟨hx, hd⟩
      by_contra hn
      have counter := realize_countable hx.2.1 hx.1 (fun n h => by
        by_contra hno
        exact hn ⟨n,hx,h,hno⟩)
      exact transfer Ss k hx.2.1 hx.1 hx.2.2 counter hd
  have hno : REPred (fun x => ¬ yes x) := by
    have h := reExNat (p := fun x : List (List ℕ) × ℕ => fun n =>
        ¬ valid x.1 x.2 ∨ (fits x.1 x.2 n ∧ test false x.1 x.2 n))
      (hv.not.or (hfit.and (ht false)))
    refine h.of_eq ?_
    rintro ⟨Ss,k⟩
    change (∃ n, ¬ valid Ss k ∨ (fits Ss k n ∧ test false Ss k n)) ↔
      ¬ (valid Ss k ∧ Determines Ss k)
    constructor
    · rintro ⟨n, hbad | ⟨hn, hw⟩⟩ ⟨hx, hd⟩
      · exact hbad hx
      · exact realize_finite hx.2.1 hx.1 hn hw hd
    · intro hneg
      by_cases hx : valid Ss k
      · obtain ⟨m, E, s, t, hq, he, hf⟩ := finite_failure (Ss := Ss) (k := k)
          (fun hd => hneg ⟨hx, hd⟩)
        obtain ⟨b, hb⟩ := fits_above Ss k
        have hn := hb (b+m+2) (by omega)
        exact ⟨_, Or.inr ⟨hn, produce_table E s t hq he hf false hn (by intro; omega)⟩⟩
      · exact ⟨0, Or.inl hx⟩
  obtain ⟨d, hd, he⟩ := ComputablePred.computable_iff.1
    (ComputablePred.computable_iff_re_compl_re'.2 ⟨hy, hno⟩)
  refine ⟨d, hd, fun Ss k hp hk hg => ?_⟩
  exact (iff_of_eq (congrFun he (Ss,k))).symm.trans (and_iff_right ⟨hk,hp,hg⟩)


lemma whole_transfer
    (transfer : ∀ (Ss : List (List ℕ)) (k : ℕ), (∀ S ∈ Ss, ∀ l ∈ S, 1 ≤ l) → 1 ≤ k →
      let separates := fun R : Bool → SetRel ℕ ℕ =>
        (∀ S ∈ Ss, ∀ x y, (∃ n ∈ S, x ∈ (R true).preimage^[n] {y}) ↔
          (∃ n ∈ S, x ∈ (R false).preimage^[n] {y})) ∧
        0 ∈ (R true).preimage^[k] {1} ∧ 0 ∉ (R false).preimage^[k] {1}
      (∃ R, separates R) → ¬ Determines Ss k) :
    ∃ d : List (List ℕ) × ℕ → Bool, Computable d ∧
      ∀ (Ss : List (List ℕ)) (k : ℕ), (∀ S ∈ Ss, ∀ l ∈ S, 1 ≤ l) → 1 ≤ k →
        (d (Ss,k) = true ↔ Determines Ss k) := by
  obtain ⟨d,h,p⟩ := restricted_transfer (fun _ => True)
    ((Primrec.eq.comp (Primrec.const (0:ℕ)) (Primrec.const 0)).of_eq fun _ => by simp)
    (fun Ss k hp hk _ => transfer Ss k hp hk)
  exact ⟨d,h,fun Ss k hp hk => p Ss k hp hk trivial⟩


lemma unroll_one {X : Type} (R : SetRel X X) (n : ℕ) (x y : X) :
    x ∈ R.preimage^[n+1] {y} ↔ ∃ z, (x,z) ∈ R ∧ z ∈ R.preimage^[n] {y} := by
  rw [Function.iterate_succ_apply', SetRel.mem_preimage]
  exact exists_congr fun _ => and_comm

lemma neg_on_finite {X : Type} [Finite X] {Ss : List (List ℕ)} {k : ℕ}
    (A B : SetRel X X) (x y : X)
    (hv : ∀ S ∈ Ss, ∀ i j, (∃ n ∈ S, i ∈ A.preimage^[n] {j}) ↔
      (∃ n ∈ S, i ∈ B.preimage^[n] {j}))
    (ht : x ∈ A.preimage^[k] {y}) (hf : x ∉ B.preimage^[k] {y}) :
    ¬ Determines Ss k := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin X
  let G := fun (R : SetRel X X) (i j : Fin m) => (e.symm i,e.symm j) ∈ R
  have w (R : SetRel X X) (n : ℕ) (u v : X) :
      Walk (G R) n (e u) (e v) ↔ u ∈ R.preimage^[n] {v} := by
    induction n generalizing u with
    | zero => simp [Walk]
    | succ n ih =>
      rw [Walk, unroll_one, ← e.exists_congr_right]
      simp [G, ih]
  intro hd
  apply hf
  rw [← w]
  apply (hd m (G A) (G B) ?_ _ _).1 ((w A k x y).2 ht)
  intro S hS i j
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  simp only [query, w]
  exact hv S hS i j


/- P records prefix lengths. B records lengths that may additionally
be used after passing through a common edge. An ordinary edge shifts
both P and B, and a common edge may shift all of P into B. -/
set_option maxHeartbeats 800000 in
lemma jump_paths {X : Type} (R : SetRel X X) (P B : X → Set ℕ) (k : ℕ)
    (sub : ∀ x, B x ⊆ P x)
    (forward : ∀ x y, (x,y) ∈ R → ∀ i, i < k →
      (i ∈ P x → i+1 ∈ P y) ∧ (i ∈ B x → i+1 ∈ B y))
    (mid : ∀ x, ∃ z, (∀ i, i < k → i ∈ P x → i+1 ∈ B z) ∧
      ∀ j ∈ P z, ∃ i ∈ P x, j = i+1) :
    let jump := fun n x y => ∀ i ∈ P x, i+n ≤ k → i+n ∈ B y
    let G : SetRel X X := {e | e ∈ R ∨ jump 1 e.1 e.2}
    ∀ n, 1 ≤ n → ∀ x y, x ∈ G.preimage^[n] {y} ↔ x ∈ R.preimage^[n] {y} ∨ jump n x y := by
  intro jump G
  have fb (n) (x y : X) (h : x ∈ R.preimage^[n] {y}) (i : ℕ)
      (hi : i ∈ B x) (hle : i+n ≤ k) : i+n ∈ B y := by
    induction n generalizing x i with
    | zero =>
      obtain rfl : x = y := h
      exact hi
    | succ n ih =>
      obtain ⟨z,he,hw⟩ := (unroll_one _ _ _ _).1 h
      rw [show i+(n+1) = i+1+n by omega]
      exact ih z hw (i+1) ((forward x z he i (by omega)).2 hi) (by omega)
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    clear hn
    induction n with
    | zero =>
      intro x y
      rw [unroll_one, unroll_one]
      simp only [Function.iterate_zero_apply, Set.mem_singleton_iff, exists_eq_right]
      rfl
    | succ n ih =>
      intro x y
      rw [unroll_one, unroll_one]
      constructor
      · rintro ⟨z,he,hw⟩
        change (x,z) ∈ R ∨ jump 1 x z at he
        rcases he with he | he
        · rcases (ih z y).1 hw with hw | hw
          · exact Or.inl ⟨z,he,hw⟩
          · refine Or.inr ?_
            intro i hi hl
            rw [show i+(n+1+1) = i+1+(n+1) by omega]
            exact hw _ ((forward _ _ he i (by omega)).1 hi) (by omega)
        · refine Or.inr ?_
          intro i hi hl
          rw [show i+(n+1+1) = i+1+(n+1) by omega]
          have hh := he i hi (by omega)
          rcases (ih z y).1 hw with hw | hw
          · exact fb _ z y hw _ hh (by omega)
          · exact hw _ (sub _ hh) (by omega)
      · rintro (⟨z,he,hw⟩ | h)
        · exact ⟨z,Or.inl he,(ih _ _).2 (Or.inl hw)⟩
        · obtain ⟨z,hz,hz'⟩ := mid x
          refine ⟨z,Or.inr (show jump 1 x z from fun i hi hl => hz i (by omega) hi),
            (ih _ _).2 (Or.inr ?_)⟩
          intro j hj hl
          obtain ⟨i,hi,rfl⟩ := hz' j hj
          rw [show i+1+(n+1) = i+(n+1+1) by omega]
          exact h _ hi (by omega)


lemma include_paths {X Z : Type} (R : SetRel X X) :
    let G : SetRel (X ⊕ Z) (X ⊕ Z) :=
      {e | ∃ x y, e.1 = Sum.inl x ∧ e.2 = Sum.inl y ∧ (x,y) ∈ R}
    ∀ n, 1 ≤ n → ∀ i j, i ∈ G.preimage^[n] {j} ↔
      ∃ x y, i = Sum.inl x ∧ j = Sum.inl y ∧ x ∈ R.preimage^[n] {y} := by
  intro G n hn
  cases n with
  | zero => omega
  | succ n =>
    clear hn
    induction n with
    | zero =>
      intro i j
      simp only [unroll_one, Function.iterate_zero_apply, Set.mem_singleton_iff, exists_eq_right]
      rfl
    | succ n ih =>
      intro i j
      rw [unroll_one]
      constructor
      · rintro ⟨z,⟨x,y,rfl,rfl,he⟩,hw⟩
        obtain ⟨u,v,hu,rfl,hv⟩ := (ih _ _).1 hw
        obtain rfl := Sum.inl.inj hu
        exact ⟨x,v,rfl,rfl,(unroll_one _ _ _ _).2 ⟨y,he,hv⟩⟩
      · rintro ⟨x,y,rfl,rfl,h⟩
        obtain ⟨z,he,hw⟩ := (unroll_one _ _ _ _).1 h
        exact ⟨Sum.inl z,⟨x,z,rfl,rfl,he⟩,(ih _ _).2 ⟨z,y,rfl,rfl,hw⟩⟩

set_option maxHeartbeats 900000 in
lemma jump_core {X : Type} {Ss : List (List ℕ)} {k : ℕ}
    (hp : ∀ S ∈ Ss, ∀ l ∈ S, 1 ≤ l) (hk : 1 ≤ k)
    (R : Bool → SetRel X X) (s t : X)
    (P B : X → Set ℕ) (sub : ∀ x, B x ⊆ P x) (hs : 0 ∈ P s) (ht : k ∉ B t)
    (forward : ∀ d x y, (x,y) ∈ R d → ∀ i, i < k →
      (i ∈ P x → i+1 ∈ P y) ∧ (i ∈ B x → i+1 ∈ B y))
    (yes : s ∈ (R true).preimage^[k] {t}) (no : s ∉ (R false).preimage^[k] {t})
    (view : ∀ S ∈ Ss, ∀ d x y, (∃ n ∈ S, x ∈ (R d).preimage^[n] {y}) →
      (∃ n ∈ S, x ∈ (R (!d)).preimage^[n] {y}) ∨
      ∃ n ∈ S, ∀ i ∈ P x, i+n ≤ k → i+n ∈ B y) :
    let Y := X ⊕ ↥(𝒫 (Set.Iic k))
    ∃ G : Bool → SetRel Y Y,
      (∀ S ∈ Ss, ∀ i j, (∃ n ∈ S, i ∈ (G true).preimage^[n] {j}) ↔
        (∃ n ∈ S, i ∈ (G false).preimage^[n] {j})) ∧
      Sum.inl s ∈ (G true).preimage^[k] {Sum.inl t} ∧
      Sum.inl s ∉ (G false).preimage^[k] {Sum.inl t} ∧
      (∀ w : List Bool, k < w.length → ∀ x y, x ∈ w.foldr (fun d a => (G d).preimage a) {y}) ∧
      ∀ d n, 1 ≤ n → (∀ i ∈ P s, i+n ≤ k → i+n ∈ B t) →
        Sum.inl s ∈ (G d).preimage^[n] {Sum.inl t} := by
  let Z := 𝒫 (Set.Iic k)
  intro Y
  let U : Y → Set ℕ := Sum.elim P Subtype.val
  let V : Y → Set ℕ := Sum.elim B Subtype.val
  let A : Bool → SetRel Y Y := fun d =>
    {e | ∃ x y, e.1 = Sum.inl x ∧ e.2 = Sum.inl y ∧ (x,y) ∈ R d}
  let jump := fun (n : ℕ) (x y : Y) => ∀ i ∈ U x, i+n ≤ k → i+n ∈ V y
  let G : Bool → SetRel Y Y := fun d => {e | e ∈ A d ∨ jump 1 e.1 e.2}
  have iv : ∀ x, V x ⊆ U x := by
    rintro (x|x)
    · exact sub x
    · exact Set.Subset.rfl
  have mid (x : Y) : ∃ z : Y, (∀ i, i < k → i ∈ U x → i+1 ∈ V z) ∧
      ∀ j ∈ U z, ∃ i ∈ U x, j = i+1 := by
    let u := {j | j ≤ k ∧ ∃ i ∈ U x, j = i+1}
    exact ⟨Sum.inr ⟨u,fun _ h => h.1⟩,
      fun i hi ha => ⟨hi,i,ha,rfl⟩,fun _ h => h.2⟩
  have eq (d : Bool) (n : ℕ) (hn : 1 ≤ n) (x y : Y) :
      x ∈ (G d).preimage^[n] {y} ↔
      (∃ u v, x = Sum.inl u ∧ y = Sum.inl v ∧ u ∈ (R d).preimage^[n] {v}) ∨ jump n x y := by
    have fw : ∀ x y, (x,y) ∈ A d → ∀ i, i < k →
        (i ∈ U x → i+1 ∈ U y) ∧ (i ∈ V x → i+1 ∈ V y) := by
      rintro _ _ ⟨u,v,rfl,rfl,he⟩
      exact forward d u v he
    exact (jump_paths (A d) U V k iv fw mid n hn x y).trans
      (or_congr (include_paths (Z := ↥Z) (R d) n hn x y) Iff.rfl)
  have transfer (S) (hS : S ∈ Ss) (d : Bool) (x y : Y) :
      (∃ n ∈ S, x ∈ (G d).preimage^[n] {y}) →
      ∃ n ∈ S, x ∈ (G (!d)).preimage^[n] {y} := by
    rintro ⟨n,hn,hw⟩
    rcases (eq d n (hp S hS n hn) _ _).1 hw with ⟨u,v,rfl,rfl,h⟩ | h
    · rcases view S hS d u v ⟨n,hn,h⟩ with ⟨l,hl,hl'⟩ | ⟨l,hl,hl'⟩
      · exact ⟨l,hl,(eq _ _ (hp S hS l hl) _ _).2 (Or.inl ⟨u,v,rfl,rfl,hl'⟩)⟩
      · exact ⟨l,hl,(eq _ _ (hp S hS l hl) _ _).2 (Or.inr hl')⟩
    · exact ⟨n,hn,(eq _ _ (hp S hS n hn) _ _).2 (Or.inr h)⟩
  have through (w : List Bool) (hw : 0 < w.length) (x y : Y) (hj : jump w.length x y) :
      x ∈ w.foldr (fun d a => (G d).preimage a) {y} := by
    induction w generalizing x with
    | nil => simp at hw
    | cons d w ih =>
      rw [List.foldr_cons,SetRel.mem_preimage]
      by_cases h : w = []
      · subst w
        exact ⟨y,rfl,Or.inr hj⟩
      obtain ⟨z,hz,hz'⟩ := mid x
      refine ⟨z,ih (List.length_pos_iff.mpr h) z ?_,Or.inr
        (show jump 1 x z from fun i hi hl => hz i (by omega) hi)⟩
      intro u hu hl
      obtain ⟨i,hi,rfl⟩ := hz' u hu
      rw [show i+1+w.length = i+(d::w).length by simp; omega]
      exact hj i hi (by simp; omega)
  refine ⟨G,(fun S hS x y => ⟨transfer S hS true x y,transfer S hS false x y⟩),
    (eq _ _ hk _ _).2 (Or.inl ⟨s,t,rfl,rfl,yes⟩),?_,
    (fun w hw x y => through w (by omega) x y (fun i _ hi => by omega)),
    (fun d n hn h => (eq _ _ hn _ _).2 (Or.inr h))⟩
  intro h
  rcases (eq _ _ hk _ _).1 h with ⟨u,v,hu,hv,h'⟩ | h'
  · obtain rfl := Sum.inl.inj hu
    obtain rfl := Sum.inl.inj hv
    exact no h'
  · have hit := h' 0 hs (by omega)
    rw [Nat.zero_add] at hit
    exact ht hit

lemma add_jumps {X : Type} [Finite X] {Ss : List (List ℕ)} {k : ℕ}
    (hp : ∀ S ∈ Ss, ∀ l ∈ S, 1 ≤ l) (hk : 1 ≤ k)
    (R : Bool → SetRel X X) (s t : X)
    (P B : X → Set ℕ) (sub : ∀ x, B x ⊆ P x) (hs : 0 ∈ P s) (ht : k ∉ B t)
    (forward : ∀ d x y, (x,y) ∈ R d → ∀ i, i < k →
      (i ∈ P x → i+1 ∈ P y) ∧ (i ∈ B x → i+1 ∈ B y))
    (yes : s ∈ (R true).preimage^[k] {t}) (no : s ∉ (R false).preimage^[k] {t})
    (view : ∀ S ∈ Ss, ∀ d x y, (∃ n ∈ S, x ∈ (R d).preimage^[n] {y}) →
      (∃ n ∈ S, x ∈ (R (!d)).preimage^[n] {y}) ∨
      ∃ n ∈ S, ∀ i ∈ P x, i+n ≤ k → i+n ∈ B y) :
    ¬ Determines Ss k := by
  let : Finite ↥(𝒫 (Set.Iic k)) := (Set.finite_Iic k).powerset.to_subtype
  obtain ⟨G,hv,yes',no',_⟩ := jump_core hp hk R s t P B sub hs ht forward yes no view
  exact neg_on_finite (G true) (G false) (Sum.inl s) (Sum.inl t) hv yes' no'


/- Two truncated clocks record the distance from the source and to
the sink. Powers reaching the threshold place no further conditions
on the clocks other than their values on arrival and departure. -/
lemma twin_clock {X : Type} (A : SetRel X X) (p : ℕ) :
    let Y := X × Fin (p+1) × Fin (p+1)
    let R : SetRel Y Y := {e | (e.1.1,e.2.1) ∈ A ∧
        e.2.2.1.val = min p (e.1.2.1.val+1) ∧ e.1.2.2.val = min p (e.2.2.2.val+1)}
    ∀ n (x y : Y), x ∈ R.preimage^[n] {y} ↔
      x.1 ∈ A.preimage^[n] {y.1} ∧ y.2.1.val = min p (x.2.1.val+n) ∧
        x.2.2.val = min p (y.2.2.val+n) := by
  intro Y R n x y
  induction n generalizing x with
  | zero =>
    change x = y ↔ x.1 = y.1 ∧ _ ∧ _
    constructor
    · rintro rfl
      exact ⟨rfl,by omega,by omega⟩
    · rintro ⟨h,ha,hb⟩
      exact Prod.ext h (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  | succ n ih =>
    rw [unroll_one,unroll_one]
    constructor
    · rintro ⟨z,⟨hx,h₁,h₂⟩,hw⟩
      obtain ⟨hz,h₃,h₄⟩ := (ih z).1 hw
      change z.2.1.val = min p (x.2.1.val+1) at h₁
      change x.2.2.val = min p (z.2.2.val+1) at h₂
      exact ⟨⟨z.1,hx,hz⟩,by omega,by omega⟩
    · rintro ⟨⟨z,hx,hz⟩,ha,hb⟩
      let v : Y := (z,⟨min p (x.2.1.val+1),by omega⟩,⟨min p (y.2.2.val+n),by omega⟩)
      have h₁ : v.2.1.val = min p (x.2.1.val+1) := rfl
      have h₂ : v.2.2.val = min p (y.2.2.val+n) := rfl
      refine ⟨v,⟨hx,h₁,?_⟩,(ih v).2 ⟨hz,by omega,h₂⟩⟩
      change x.2.2.val = min p (v.2.2.val+1)
      omega

/- Viewed at an initial clock i and terminal clock j, either the
duration m overshoots, or both clocks are strictly below p. In the
second case a shorter duration fills the same pair. -/
lemma clock_shift {k p i j u v a m b : ℕ}
    (h : 2*p ≤ k+1) (hi : i ≤ p) (hj : j ≤ p) (hu : u ≤ p) (hv : v ≤ p)
    (hm : k < m+p) (ha : a ≤ m)
    (he : u = min p (i+a)) (hf : j = min p (v+a))
    (hb : b = a ∧ a < m ∨ p ≤ b ∧ b < m ∧ a = m) :
    ∃ r, (r = m ∨ r = b) ∧ ∀ n, (min p n = i ∨ k < n+j) → n+r ≤ k →
      k < n+r+v ∨ (min p (n+r) = u ∧ v < p ∧ n+r+v < k) := by
  by_cases long : k < i+m+v
  · exact ⟨m,Or.inl rfl,by intros; left; omega⟩
  · refine ⟨b,Or.inr rfl,?_⟩
    intro n hn _
    rcases hb with ⟨rfl,_⟩ | ⟨_,_,rfl⟩ <;> rcases hn with hn | hn <;> omega

set_option maxHeartbeats 1100000 in
lemma twin_core {X : Type} {Ss base : List (List ℕ)} {k p : ℕ}
    (hp : ∀ S ∈ Ss, ∀ l ∈ S, 1 ≤ l) (hk : 1 ≤ k) (cap : 2*p ≤ k+1)
    (cases : ∀ S ∈ Ss, ∀ a ∈ S,
      (S ∈ base ∧ ∀ b ∈ S, b = a ∨ (p ≤ a ∧ p ≤ b)) ∨
      (∃ m ∈ S, k < m) ∨
      ∃ m ∈ S, k < m+p ∧ a ≤ m ∧
        ∃ b ∈ S, (b = a ∧ a < m) ∨ (p ≤ b ∧ b < m ∧ a = m))
    (A : Bool → SetRel X X) (s t : X)
    (hv : ∀ S ∈ base, ∀ x y, (∃ n ∈ S, x ∈ (A true).preimage^[n] {y}) ↔
      (∃ n ∈ S, x ∈ (A false).preimage^[n] {y}))
    (yes : s ∈ (A true).preimage^[k] {t}) (no : s ∉ (A false).preimage^[k] {t}) :
    let Z := (X × Fin (p+1) × Fin (p+1)) ⊕ ↥(𝒫 (Set.Iic k))
    ∃ (G : Bool → SetRel Z Z) (u v : Z),
      (∀ S ∈ Ss, ∀ i j, (∃ n ∈ S, i ∈ (G true).preimage^[n] {j}) ↔
        (∃ n ∈ S, i ∈ (G false).preimage^[n] {j})) ∧
      u ∈ (G true).preimage^[k] {v} ∧ u ∉ (G false).preimage^[k] {v} ∧
      (∀ w : List Bool, k < w.length → ∀ x y, x ∈ w.foldr (fun d a => (G d).preimage a) {y}) ∧
      ∀ d n, 1 ≤ p → p ≤ n → n < k → u ∈ (G d).preimage^[n] {v} := by
  intro Z
  let Y := X × Fin (p+1) × Fin (p+1)
  let R : Bool → SetRel Y Y := fun d => {e | (e.1.1,e.2.1) ∈ A d ∧
        e.2.2.1.val = min p (e.1.2.1.val+1) ∧ e.1.2.2.val = min p (e.2.2.2.val+1)}
  let P := fun x : Y => {n | min p n = x.2.1.val ∨ k < n+x.2.2.val}
  let B := fun x : Y =>
    {n | k < n+x.2.2.val ∨ (min p n = x.2.1.val ∧ x.2.2.val < p ∧ n+x.2.2.val < k)}
  let top : Fin (p+1) := ⟨p,by omega⟩
  let x : Y := (s,0,top)
  let y : Y := (t,top,0)
  have w (d : Bool) (n) (a b : Y) : a ∈ (R d).preimage^[n] {b} ↔
      a.1 ∈ (A d).preimage^[n] {b.1} ∧ b.2.1.val = min p (a.2.1.val+n) ∧
        a.2.2.val = min p (b.2.2.val+n) := twin_clock _ p _ _ _
  have sub (x) : B x ⊆ P x := by
    rintro _ (h|⟨h,_,_⟩)
    · exact Or.inr h
    · exact Or.inl h
  have forward : ∀ d u v, (u,v) ∈ R d → ∀ n, n < k →
      (n ∈ P u → n+1 ∈ P v) ∧ (n ∈ B u → n+1 ∈ B v) := by
    rintro d u v ⟨_,h₁,h₂⟩ n hn
    change v.2.1.val = min p (u.2.1.val+1) at h₁
    change u.2.2.val = min p (v.2.2.val+1) at h₂
    simp only [B,P,Set.mem_ofPred_eq]
    omega
  have view : ∀ S ∈ Ss, ∀ d u v, (∃ n ∈ S, u ∈ (R d).preimage^[n] {v}) →
      (∃ n ∈ S, u ∈ (R (!d)).preimage^[n] {v}) ∨
      ∃ n ∈ S, ∀ i ∈ P u, i+n ≤ k → i+n ∈ B v := by
    rintro S hS d u v ⟨a,ha,h⟩
    obtain ⟨hw,h₁,h₂⟩ := (w _ _ _ _).1 h
    rcases cases S hS a ha with ⟨hb,all⟩ | ⟨m,hm,hm'⟩ | ⟨m,hm,hm',hle,b,hb,hb'⟩
    · have h' : ∃ r ∈ S, u.1 ∈ (A (!d)).preimage^[r] {v.1} := by
        cases d
        · exact (hv _ hb _ _).2 ⟨a,ha,hw⟩
        · exact (hv _ hb _ _).1 ⟨a,ha,hw⟩
      obtain ⟨b,hb,hw⟩ := h'
      refine Or.inl ⟨b,hb,(w _ _ _ _).2 ⟨hw,?_⟩⟩
      rcases all b hb with rfl | ⟨_,_⟩ <;> omega
    · exact Or.inr ⟨m,hm,fun n _ hn => by omega⟩
    · obtain ⟨r,hr,hg⟩ := clock_shift cap (Nat.le_of_lt_succ u.2.1.isLt)
        (Nat.le_of_lt_succ u.2.2.isLt) (Nat.le_of_lt_succ v.2.1.isLt)
        (Nat.le_of_lt_succ v.2.2.isLt) hm' hle h₁ h₂ hb'
      refine Or.inr ⟨r,?_,hg⟩
      rcases hr with rfl | rfl <;> assumption
  obtain ⟨G,hw,hy',hn',full,short⟩ :=
    jump_core hp hk R x y P B sub (Or.inl (by simp [x])) (by simp [B,y]) forward
      ((w _ _ _ _).2 ⟨yes,by simp [x,y,top,show p ≤ k by omega],
        by simp [x,y,top,show p ≤ k by omega]⟩)
      (fun h => no ((w _ _ _ _).1 h).1) view
  refine ⟨G,Sum.inl x,Sum.inl y,hw,hy',hn',full,?_⟩
  intro d n h1 hn hn'
  apply short d n (by omega)
  simp only [P,B,x,y,top,Fin.val_zero,Set.mem_ofPred_eq]
  intros
  omega

lemma twin_lift {X : Type} [Finite X] {Ss base : List (List ℕ)} {k p : ℕ}
    (hp : ∀ S ∈ Ss, ∀ l ∈ S, 1 ≤ l) (hk : 1 ≤ k) (cap : 2*p ≤ k+1)
    (cases : ∀ S ∈ Ss, ∀ a ∈ S,
      (S ∈ base ∧ ∀ b ∈ S, b = a ∨ (p ≤ a ∧ p ≤ b)) ∨
      (∃ m ∈ S, k < m) ∨
      ∃ m ∈ S, k < m+p ∧ a ≤ m ∧
        ∃ b ∈ S, (b = a ∧ a < m) ∨ (p ≤ b ∧ b < m ∧ a = m))
    (A : Bool → SetRel X X) (s t : X)
    (hv : ∀ S ∈ base, ∀ x y, (∃ n ∈ S, x ∈ (A true).preimage^[n] {y}) ↔
      (∃ n ∈ S, x ∈ (A false).preimage^[n] {y}))
    (yes : s ∈ (A true).preimage^[k] {t}) (no : s ∉ (A false).preimage^[k] {t}) :
    ¬ Determines Ss k := by
  let : Finite ↥(𝒫 (Set.Iic k)) := (Set.finite_Iic k).powerset.to_subtype
  obtain ⟨G,u,v,hw,hy',hn',_⟩ := twin_core hp hk cap cases A s t hv yes no
  exact neg_on_finite (G true) (G false) u v hw hy' hn'


lemma clock_trim {Ss core : List (List ℕ)} {k p : ℕ}
    (hp : ∀ S ∈ Ss, ∀ l ∈ S, 1 ≤ l) (hk : 1 ≤ k) (cap : 2*p ≤ k+1)
    (hc : ∀ S ∈ Ss, ∀ a ∈ S,
      (S ∈ core ∧ ∀ b ∈ S, b = a ∨ (p ≤ a ∧ p ≤ b)) ∨
      (∃ m ∈ S, k < m) ∨
      ∃ m ∈ S, k < m+p ∧ a ≤ m ∧
        ∃ b ∈ S, (b = a ∧ a < m) ∨ (p ≤ b ∧ b < m ∧ a = m))
    (hd : Determines Ss k) : Determines core k := by
  by_contra hn
  obtain ⟨m,E,s,t,hv,ht,hf⟩ := finite_failure hn
  let R : Bool → SetRel (Fin m) (Fin m) := fun d => {z | E d z.1 z.2}
  have w (d : Bool) (n : ℕ) (x y : Fin m) :
      x ∈ (R d).preimage^[n] {y} ↔ Walk (E d) n x y := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [unroll_one, Walk]
      exact exists_congr fun z => and_congr_right fun _ => ih z
  have hv' (S : List ℕ) (hS : S ∈ core) (x y : Fin m) :
      (∃ n ∈ S, x ∈ (R true).preimage^[n] {y}) ↔
      (∃ n ∈ S, x ∈ (R false).preimage^[n] {y}) := by
    simp only [w]
    exact hv S hS x y
  exact twin_lift hp hk cap hc R s t hv'
    ((w _ _ _ _).2 ht) (fun h => hf ((w _ _ _ _).1 h)) hd

/- Remove a view if it contains a length m that cannot be paired
within the time budget even with the shortest length in any
nonconstant view (including the view under consideration). -/
lemma trim_one {Ss : List (List ℕ)} {k : ℕ}
    (hp : ∀ S ∈ Ss, ∀ l ∈ S, 1 ≤ l) (hk : 1 ≤ k)
    (ns : ∀ S ∈ Ss, k ∈ S → ∃ l ∈ S, l ≠ k)
    (hd : Determines Ss k) (S : List ℕ) (hS : S ∈ Ss) (m : ℕ) (hm : m ∈ S)
    (h : ¬ (m < k ∧
      ((∀ r ∈ S, r = m) ∨ ∃ T ∈ Ss, ∃ b ∈ T, ∃ c ∈ T, b ≠ c ∧ m+b ≤ k))) :
    Determines (Ss.erase S) k := by
  let p := k-m+1
  have bound (T) (hT : T ∈ Ss) (b c : ℕ) (hb : b ∈ T) (hc : c ∈ T) (ne : b ≠ c) :
      p ≤ b := by
    have := hp T hT b hb
    unfold p
    by_contra hn
    exact h ⟨by omega,Or.inr ⟨T,hT,b,hb,c,hc,ne,by omega⟩⟩
  have other (hle : m ≤ k) : ∃ b ∈ S, b ≠ m := by
    rcases hle.eq_or_lt with rfl | hlt
    · exact ns _ hS hm
    · by_contra! hn
      exact h ⟨hlt,Or.inl hn⟩
  have cap : 2*p ≤ k+1 := by
    by_cases hle : m ≤ k
    · obtain ⟨b,hb,ne⟩ := other hle
      have := bound _ hS m b hm hb ne.symm
      unfold p at *
      omega
    · unfold p; omega
  apply clock_trim hp hk cap _ hd
  intro T hT a ha
  by_cases hh : T = S
  · subst T
    right
    by_cases hle : m ≤ k
    · right
      have hbig : k < m+p := by unfold p; omega
      obtain ⟨b,hb,ne⟩ := other hle
      rcases lt_trichotomy a m with lt | rfl | gt
      · exact ⟨m,hm,hbig,by omega,a,ha,Or.inl ⟨rfl,lt⟩⟩
      · rcases lt_or_gt_of_ne ne with lt | gt
        · exact ⟨a,ha,hbig,le_rfl,b,hb,
            Or.inr ⟨bound _ hS b a hb ha ne,lt,rfl⟩⟩
        · exact ⟨b,hb,by omega,by omega,a,ha,Or.inl ⟨rfl,gt⟩⟩
      · exact ⟨a,ha,by omega,le_rfl,m,hm,
          Or.inr ⟨bound _ hS m a hm ha (by omega),gt,rfl⟩⟩
    · exact Or.inl ⟨m,hm,by omega⟩
  · refine Or.inl ⟨(List.mem_erase_of_ne hh).2 hT,?_⟩
    intro b hb
    by_cases h : b = a
    · exact Or.inl h
    · exact Or.inr ⟨bound _ hT a b ha hb (Ne.symm h),bound _ hT b a hb ha h⟩

lemma minimal_family {all : List (List ℕ)} {k : ℕ}
    (hp : ∀ S ∈ all, ∀ l ∈ S, 1 ≤ l) (hk : 1 ≤ k)
    (ns : ∀ S ∈ all, k ∈ S → ∃ l ∈ S, l ≠ k)
    (hd : Determines all k) :
    ∃ Ss ⊆ all, Determines Ss k ∧ (∀ S ∈ Ss, ∀ a ∈ S, a < k ∧
      ((∀ r ∈ S, r = a) ∨ ∃ T ∈ Ss, ∃ b ∈ T, ∃ c ∈ T, b ≠ c ∧ a+b ≤ k)) := by
  classical
  have h : ∃ n, ∃ Ss ⊆ all, Determines Ss k ∧ Ss.length = n :=
    ⟨_,all,fun _ a => a,hd,rfl⟩
  obtain ⟨Ss,sub,det,hn⟩ := Nat.find_spec h
  refine ⟨Ss,sub,det,?_⟩
  intro S hS a ha
  by_contra no
  have small := trim_one (Ss := Ss) (fun T hT => hp T (sub hT)) hk
    (fun T hT => ns T (sub hT)) det S hS a ha no
  have low := Nat.find_min' h ⟨Ss.erase S,(fun _ hu => sub (List.mem_of_mem_erase hu)),small,rfl⟩
  have hpos : 0 < Ss.length := List.length_pos_of_mem hS
  rw [List.length_erase_of_mem hS] at low
  omega

lemma repeat_pre {X : Type} (R : Bool → SetRel X X) (n : ℕ) (d : Bool) (a : Set X) :
    (List.replicate n d).foldr (fun e s => (R e).preimage s) a = (R d).preimage^[n] a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.foldr_cons, ih, Function.iterate_succ_apply']

lemma pull_word {X : Type} (R : Bool → SetRel X X)
    (f : ℕ → X) (hs : Function.Surjective f) :
    let T : Bool → SetRel ℕ ℕ := fun d => {z | (f z.1,f z.2) ∈ R d}
    ∀ (w : List Bool) (i j : ℕ), 0 < w.length →
      (i ∈ w.foldr (fun d a => (T d).preimage a) {j} ↔
        f i ∈ w.foldr (fun d a => (R d).preimage a) {f j}) := by
  intro T w
  induction w with
  | nil => simp
  | cons d w ih =>
    intro i j _
    by_cases h : w = []
    · subst w
      simp [T, SetRel.mem_preimage]
    simp only [List.foldr_cons, SetRel.mem_preimage]
    constructor
    · rintro ⟨l,hl,he⟩
      exact ⟨f l, (ih _ _ (List.length_pos_iff.mpr h)).1 hl, he⟩
    · rintro ⟨x,hx,he⟩
      obtain ⟨l, rfl⟩ := hs x
      exact ⟨l, (ih _ _ (List.length_pos_iff.mpr h)).2 hx, he⟩

lemma marked_surjection {X : Type} [Countable X] (x y : X) :
    ∃ f : ℕ → X, f 0 = x ∧ f 1 = y ∧ Function.Surjective f := by
  let : Nonempty X := ⟨x⟩
  obtain ⟨g,hg⟩ := exists_surjective_nat X
  let f : ℕ → X
    | 0 => x
    | 1 => y
    | n+2 => g n
  refine ⟨f,rfl,rfl,?_⟩
  intro z
  obtain ⟨n, rfl⟩ := hg z
  exact ⟨n+2, rfl⟩

lemma dense_witness {Ss : List (List ℕ)} {k : ℕ}
    (hp : ∀ S ∈ Ss, ∀ l ∈ S, 1 ≤ l) (hk : 1 ≤ k)
    :
    let separates := fun R : Bool → SetRel ℕ ℕ =>
      (∀ S ∈ Ss, ∀ x y, (∃ n ∈ S, x ∈ (R true).preimage^[n] {y}) ↔
        (∃ n ∈ S, x ∈ (R false).preimage^[n] {y})) ∧
      0 ∈ (R true).preimage^[k] {1} ∧ 0 ∉ (R false).preimage^[k] {1}
    let full := fun R : Bool → SetRel ℕ ℕ =>
      ∀ (w : List Bool), k < w.length → ∀ x y : ℕ,
        x ∈ w.foldr (fun d a => (R d).preimage a) {y}
    (∃ R, separates R) → ∃ R, separates R ∧ full R ∧ (∀ d n, 1 ≤ n → n < k → 0 ∈ (R d).preimage^[n] {1}) := by
  intro separates full h
  obtain ⟨R,hv,ht,hf⟩ := h
  have cases : ∀ S ∈ Ss, ∀ a ∈ S,
      (S ∈ Ss ∧ ∀ b ∈ S, b = a ∨ (1 ≤ a ∧ 1 ≤ b)) ∨
      (∃ m ∈ S, k < m) ∨
      ∃ m ∈ S, k < m+1 ∧ a ≤ m ∧
        ∃ b ∈ S, (b = a ∧ a < m) ∨ (1 ≤ b ∧ b < m ∧ a = m) := by
    intro S hS a ha
    exact Or.inl ⟨hS,fun b hb => Or.inr ⟨hp _ hS _ ha,hp _ hS _ hb⟩⟩
  obtain ⟨pad,s,t,hv',hit,hmiss,hw',hp'⟩ :=
    twin_core hp hk (p := 1) (by omega) cases R 0 1 hv ht hf
  let : Finite ↥(𝒫 (Set.Iic k)) := (Set.finite_Iic k).powerset.to_subtype
  obtain ⟨f,h0,h1,hs⟩ := marked_surjection s t
  let T : Bool → SetRel ℕ ℕ := fun d => {z | (f z.1,f z.2) ∈ pad d}
  have pw (w : List Bool) (i j : ℕ) (hw : 0 < w.length) :
      i ∈ w.foldr (fun d a => (T d).preimage a) {j} ↔
      f i ∈ w.foldr (fun d a => (pad d).preimage a) {f j} :=
    pull_word pad f hs w i j hw
  have pn (d : Bool) (n i j : ℕ) (hn : 1 ≤ n) :
      i ∈ (T d).preimage^[n] {j} ↔ f i ∈ (pad d).preimage^[n] {f j} := by
    simpa only [repeat_pre] using pw (List.replicate n d) i j (by rw [List.length_replicate]; omega)
  refine ⟨T, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro S hS i j
    have hq (d : Bool) : (∃ n ∈ S, i ∈ (T d).preimage^[n] {j}) ↔
        ∃ n ∈ S, f i ∈ (pad d).preimage^[n] {f j} :=
      exists_congr fun n => and_congr_right fun hn => pn _ _ _ _ (hp _ hS _ hn)
    exact (hq true).trans ((hv' S hS (f i) (f j)).trans (hq false).symm)
  · apply (pn _ _ _ _ hk).2
    rw [h0,h1]
    exact hit
  · intro hn
    have hh := (pn false k 0 1 hk).1 hn
    rw [h0,h1] at hh
    exact hmiss hh
  · intro w hw i j
    exact (pw _ _ _ (by omega)).2 (hw' w hw _ _)
  · intro d n hn hn'
    rw [pn _ _ _ _ hn, h0, h1]
    exact hp' d n le_rfl hn hn'


/- A quotient can preserve implications with arbitrarily specified finitely
many terminal tests. Its edges remember actual witnesses on both ends. -/
lemma filter_paths {X : Type} (R : Bool → SetRel X X) (k : ℕ)
    (U : Set (Set X)) (hU : U.Finite) :
    ∃ (Y : Type) (_ : Finite Y) (f : X → Y) (G : Bool → SetRel Y Y),
      Function.Surjective f ∧
      (∀ d i j, (i,j) ∈ G d ↔ ∃ x y, i = f x ∧ j = f y ∧ (x,y) ∈ R d) ∧
      (∀ d n x y, x ∈ (R d).preimage^[n] {y} → f x ∈ (G d).preimage^[n] {f y}) ∧
      (∀ d n, n ≤ k → ∀ x y, f x ∈ (G d).preimage^[n] {f y} →
        ∀ a ∈ U, y ∈ a → x ∈ (R d).preimage^[n] a) := by
  let : Finite U := hU.to_subtype
  let p := fun x => {v : U × Bool × Fin (k+1) |
    x ∈ (R v.2.1).preimage^[v.2.2.val] v.1.val}
  let Y := Set.range p
  let f : X → Y := Set.rangeFactorization p
  let G : Bool → SetRel Y Y := fun d => {z | ∃ x y, z.1 = f x ∧ z.2 = f y ∧ (x,y) ∈ R d}
  have eq (x y : X) (e : f x = f y) (d : Bool) (n : ℕ) (hn : n ≤ k) (a : Set X) (ha : a ∈ U) :
      x ∈ (R d).preimage^[n] a ↔ y ∈ (R d).preimage^[n] a := by
    have he : p x = p y := congrArg Subtype.val e
    exact Set.ext_iff.1 he (⟨a,ha⟩,d,⟨n,by omega⟩)
  refine ⟨Y, inferInstance, f, G, Set.rangeFactorization_surjective, fun _ _ _ => Iff.rfl, ?_, ?_⟩
  · intro d n x y
    induction n generalizing x with
    | zero =>
      intro h
      exact congrArg f (show x = y from h)
    | succ n ih =>
      rw [unroll_one,unroll_one]
      rintro ⟨z,hz,hw⟩
      exact ⟨f z,⟨x,z,rfl,rfl,hz⟩,ih z hw⟩
  · intro d n hn x y h a ha hy
    induction n generalizing x with
    | zero => exact (eq x y h d 0 hn a ha).2 hy
    | succ n ih =>
      obtain ⟨z,⟨u,v,hu,rfl,he⟩,hw⟩ := (unroll_one _ _ _ _).1 h
      apply (eq x u hu d _ hn a ha).2
      rw [Function.iterate_succ_apply']
      exact ⟨v,ih (by omega) v hw,he⟩

lemma mapped_edge {X Y : Type} (A : SetRel X X) (B : SetRel Y Y) (f : X → Y)
    (he : ∀ i j, (i,j) ∈ B ↔ ∃ x y, i = f x ∧ j = f y ∧ (x,y) ∈ A)
    {i j : Y} (h : i ∈ B.preimage^[1] {j}) :
    ∃ x y, i = f x ∧ j = f y ∧ x ∈ A.preimage^[1] {y} := by
  simpa only [Function.iterate_one, SetRel.mem_preimage, Set.mem_singleton_iff, exists_eq_left]
    using (he i j).1 (by
      simpa only [Function.iterate_one, SetRel.mem_preimage, Set.mem_singleton_iff, exists_eq_left]
        using h)


lemma pre_plus {X : Type} (R : SetRel X X) (a b : ℕ) (x z : X) :
    x ∈ R.preimage^[a+b] {z} ↔ ∃ y, x ∈ R.preimage^[a] {y} ∧ y ∈ R.preimage^[b] {z} := by
  rw [Function.iterate_add_apply, pre_iter]
  exact exists_congr fun _ => and_comm

/- If a path of the first colour consists of an odd prefix followed by
an even tail, we may take the latter in the second colour. Each marked
odd block in the tail must switch to its alternative length. -/
set_option maxHeartbeats 900000 in
lemma change_blocks {X : Type} {A B : SetRel X X}
    (he : ∀ n : ℕ, n % 2 = 0 → ∀ x y, x ∈ A.preimage^[n] {y} ↔ x ∈ B.preimage^[n] {y})
    (L : List (ℕ × ℕ))
    (alt : ∀ p ∈ L, p.1 % 2 = 1 ∧ p.2 % 2 = 0 ∧
      ∀ x y, x ∈ B.preimage^[p.1] {y} →
        x ∈ A.preimage^[p.1] {y} ∨ x ∈ A.preimage^[p.2] {y})
    (a b : ℕ) (ha : a % 2 = 1)
    (hb : 2*(L.map (fun p => p.1/2+1)).sum ≤ b)
    (x y z : X) (hx : x ∈ A.preimage^[a] {y}) (hy : y ∈ B.preimage^[b] {z})
    (hz : x ∉ B.preimage^[a+b] {z}) :
    ∃ m, y ∈ B.preimage^[m] {z} ∧
      m + (L.map Prod.fst).sum = b + (L.map Prod.snd).sum := by
  induction L generalizing a b y with
  | nil => exact ⟨b,hy,rfl⟩
  | cons p L ih =>
    obtain ⟨ho,ht,hv⟩ := alt p (by simp)
    simp only [List.map_cons,List.sum_cons] at hb ⊢
    have heq : b = p.1 + 1 + (b-(p.1+1)) := by omega
    obtain ⟨v,h₁,h₂⟩ := (pre_plus B (p.1+1) (b-(p.1+1)) y z).1 (by rwa [← heq])
    obtain ⟨u,h₃,h₄⟩ := (pre_plus B p.1 1 y v).1 h₁
    have hn : y ∉ A.preimage^[p.1] {u} := by
      intro h
      have hu := (he (a+p.1) (by omega) x u).1 ((pre_plus A _ _ _ _).2 ⟨y,hx,h⟩)
      have hw := (pre_plus B _ _ _ _).2 ⟨v,h₄,h₂⟩
      apply hz
      rw [show a+b = a+p.1+(1+(b-(p.1+1))) by omega]
      exact (pre_plus B _ _ _ _).2 ⟨u,hu,hw⟩
    have ht' := (he _ ht y u).1 ((hv _ _ h₃).resolve_left hn)
    have h₅ := (he (p.1+1) (by omega) y v).2 h₁
    have haa := (pre_plus A _ _ _ _).2 ⟨y,hx,h₅⟩
    obtain ⟨m,hm,hs⟩ := ih (fun q hq => alt q (List.mem_cons_of_mem _ hq))
      (a+(p.1+1)) (b-(p.1+1)) (by omega) (by omega) v haa h₂
      (by rw [show a+(p.1+1)+(b-(p.1+1)) = a+b by omega]; exact hz)
    exact ⟨p.2+(1+m), (pre_plus B _ _ _ _).2
      ⟨u,ht',(pre_plus B _ _ _ _).2 ⟨v,h₄,hm⟩⟩, by omega⟩

lemma balanced_forces {X : Type} {Ss : List (List ℕ)} {k : ℕ} (hk : k % 2 = 1)
    (A D : SetRel X X)
    (hv : ∀ S ∈ Ss, ∀ x y, (∃ n ∈ S, x ∈ A.preimage^[n] {y}) ↔
      (∃ n ∈ S, x ∈ D.preimage^[n] {y}))
    (h2 : ∃ S ∈ Ss, 2 ∈ S ∧ ∀ l ∈ S, l = 2) :
    let B := fun s t : ℕ => s % 2 = 1 ∧ t % 2 = 0 ∧
      ∃ S ∈ Ss, s ∈ S ∧ t ∈ S ∧ ∀ l ∈ S, l = s ∨ l = t
    let balance := fun L : List (ℕ × ℕ) =>
      L ≠ [] ∧ (∀ a ∈ L, B a.1 a.2) ∧
      (L.map Prod.fst).sum = (L.map Prod.snd).sum ∧
      (L.map (fun a => a.1 / 2 + 1)).sum ≤ (k+1)/2
    (∃ L, balance L) → ∀ x z, x ∈ A.preimage^[k] {z} → x ∈ D.preimage^[k] {z} := by
  intro B balance h x z ha
  have he2 (i j : X) : i ∈ A.preimage^[2] {j} ↔ i ∈ D.preimage^[2] {j} := by
    obtain ⟨S,hS,h₂,hall⟩ := h2
    constructor
    · intro h
      obtain ⟨l,hl,hw⟩ := (hv _ hS i j).1 ⟨2,h₂,h⟩
      rwa [hall l hl] at hw
    · intro h
      obtain ⟨l,hl,hw⟩ := (hv _ hS i j).2 ⟨2,h₂,h⟩
      rwa [hall l hl] at hw
  have he (n : ℕ) (hn : n % 2 = 0) (i j : X) :
      i ∈ A.preimage^[n] {j} ↔ i ∈ D.preimage^[n] {j} := by
    obtain ⟨m,rfl⟩ : ∃ m, n = 2*m := ⟨n/2,by omega⟩
    clear hn
    induction m generalizing j with
    | zero => rfl
    | succ m ih =>
      rw [Nat.mul_succ, pre_plus, pre_plus]
      exact exists_congr fun y => and_congr (ih y) (he2 _ _)
  by_contra bad
  obtain ⟨L,hn,hb,hs,hh⟩ := h
  cases L with
  | nil => exact hn rfl
  | cons p L =>
    obtain ⟨ho,ht,S,hS,hp,_,hall⟩ := hb p (by simp)
    simp only [List.map_cons,List.sum_cons] at hh hs
    have eq : p.1+(k-p.1) = k := by omega
    obtain ⟨y,hx,hy⟩ := (pre_plus A _ _ x z).1 (by rwa [eq])
    have hd := (he (k-p.1) (by omega) y z).1 hy
    obtain ⟨r,hr,hw⟩ := (hv S hS x y).1 ⟨p.1,hp,hx⟩
    have hw' : x ∈ D.preimage^[p.2] {y} := by
      rcases hall r hr with h | h
      · rw [h] at hw
        exact (bad (by rw [← eq]; exact (pre_plus D _ _ _ _).2 ⟨y,hw,hd⟩)).elim
      · rwa [h] at hw
    have alt : ∀ q ∈ L, q.1 % 2 = 1 ∧ q.2 % 2 = 0 ∧
        ∀ u v, u ∈ D.preimage^[q.1] {v} →
          u ∈ A.preimage^[q.1] {v} ∨ u ∈ A.preimage^[q.2] {v} := by
      intro q hq
      obtain ⟨o,t,T,hT,hq',_,hall'⟩ := hb q (List.mem_cons_of_mem _ hq)
      refine ⟨o,t,?_⟩
      intro u v hu
      obtain ⟨l,hl,he'⟩ := (hv T hT u v).2 ⟨q.1,hq',hu⟩
      rcases hall' l hl with e | e
      · exact Or.inl (by rwa [e] at he')
      · exact Or.inr (by rwa [e] at he')
    obtain ⟨m,hm,hs'⟩ := change_blocks he L alt p.1 (k-p.1) ho (by omega) x y z hx hd
      (by rwa [eq])
    apply bad
    rw [show k = p.2+m by omega]
    exact (pre_plus D _ _ _ _).2 ⟨y,hw',hm⟩


/- Replace a marked endpoint by a finite number of levels. At each
level the labels are all the subsets obtained by taking a mixed
preimage of the given length. Equal subsets at one level coincide. -/
lemma port_labels {X : Type} {p : ℕ} (hp : 1 ≤ p) (R : Bool → SetRel X X) (t : X) :
    ∃ (A : Type) (_ : Finite A) (m : A → ℕ) (L : A → Set X) (a : A),
      m a = 0 ∧ L a = {t} ∧ (∀ b, m b < p) ∧
      (∀ b c, m b = m c → L b = L c → b = c) ∧
      ∀ d b, m b + 1 < p → ∃ c, m c = m b + 1 ∧ L c = (R d).preimage (L b) := by
  let U : ℕ → Set (Set X) := Nat.rec {{t}} (fun _ a =>
    (R true).preimage '' a ∪ (R false).preimage '' a)
  have fin (i : ℕ) : (U i).Finite := by
    induction i with
    | zero => exact Set.finite_singleton _
    | succ i ih => exact (ih.image _).union (ih.image _)
  let B := {q : ℕ × Set X | q.1 < p ∧ q.2 ∈ U q.1}
  have hf : B.Finite := by
    have H := (Set.finite_Iio p).biUnion (fun i _ => fin i)
    exact ((Set.finite_Iio p).prod H).subset fun q h =>
      ⟨h.1,Set.mem_iUnion₂.mpr ⟨q.1,h.1,h.2⟩⟩
  refine ⟨B,hf.to_subtype,fun q => q.val.1,fun q => q.val.2,
    ⟨(0,{t}),hp,Set.mem_singleton _⟩,rfl,rfl,fun b => b.property.1,
    fun _ _ h e => Subtype.ext (Prod.ext h e),?_⟩
  intro d b h
  refine ⟨⟨(b.val.1+1,(R d).preimage b.val.2),h,?_⟩,rfl,rfl⟩
  cases d
  · exact Or.inr ⟨_,b.property.2,rfl⟩
  · exact Or.inl ⟨_,b.property.2,rfl⟩

lemma port_back {X : Type} (R : SetRel X X) (n : ℕ) (x y : X) :
    x ∈ (show SetRel X X from {q | (q.2,q.1) ∈ R}).preimage^[n] {y} ↔
      y ∈ R.preimage^[n] {x} := by
  induction n generalizing x y with
  | zero => exact eq_comm
  | succ n ih =>
    rw [unroll_one,pre_plus]
    exact exists_congr fun z => by
      rw [ih]
      change ((z,x) ∈ R ∧ _) ↔ _
      simp [and_comm]


lemma port_formula {X A : Type} {p : ℕ} (m : A → ℕ) (L : A → Set X)
    (lt : ∀ b, m b < p) (ext : ∀ b c, m b = m c → L b = L c → b = c)
    (R : Bool → SetRel X X) (G : Bool → SetRel (A ⊕ X) (A ⊕ X))
    (inc : ∀ d b, m b + 1 < p → ∃ c, m c = m b + 1 ∧ L c = (R d).preimage (L b))
    (ll : ∀ d a b, (Sum.inl a,Sum.inl b) ∈ G d ↔
      m a = m b + 1 ∧ L a = (R d).preimage (L b))
    (lr : ∀ d a y, (Sum.inl a,Sum.inr y) ∉ G d)
    (rl : ∀ d x b, (Sum.inr x,Sum.inl b) ∈ G d ↔
      m b+1 = p ∧ x ∈ (R d).preimage (L b))
    (rr : ∀ d x y, (Sum.inr x,Sum.inr y) ∈ G d ↔ (x,y) ∈ R d) :
    let F := fun (w : List Bool) (a : Set X) => w.foldr (fun d s => (R d).preimage s) a
    let H := fun (w : List Bool) (a : Set (A ⊕ X)) => w.foldr (fun d s => (G d).preimage s) a
    (∀ w u, H w (Sum.inr '' u) = Sum.inr '' F w u) ∧
    (∀ w b a, Sum.inl a ∈ H w {Sum.inl b} ↔ m a = m b+w.length ∧ L a = F w (L b)) ∧
    (∀ w b x, Sum.inr x ∈ H w {Sum.inl b} ↔ p ≤ m b+w.length ∧ x ∈ F w (L b)) := by
  intro F H
  have base (d : Bool) (u : Set X) :
      (G d).preimage (Sum.inr '' u) = Sum.inr '' (R d).preimage u := by
    ext y
    cases y with
    | inl a =>
      simp [SetRel.mem_preimage,lr]
    | inr x =>
      simp [SetRel.mem_preimage,rr]
  have core (w : List Bool) (u : Set X) : H w (Sum.inr '' u) = Sum.inr '' F w u := by
    induction w with
    | nil => rfl
    | cons d w ih =>
      change (G d).preimage (H w (Sum.inr '' u)) = Sum.inr '' (R d).preimage (F w u)
      rw [ih,base]
  have front (d : Bool) (b : A) (h : m b+1 = p) :
      (G d).preimage {Sum.inl b} = Sum.inr '' (R d).preimage (L b) := by
    ext y
    cases y with
    | inl a =>
      have ne : m a ≠ m b+1 := by have := lt a; omega
      simp [SetRel.mem_preimage,ll,ne]
    | inr x => simp [SetRel.mem_preimage,rl,h]
  have inner (d : Bool) (b : A) (h : m b+1 < p) :
      ∃ c, m c = m b+1 ∧ L c = (R d).preimage (L b) ∧
        (G d).preimage {Sum.inl b} = {Sum.inl c} := by
    obtain ⟨c,hc,he⟩ := inc d b h
    refine ⟨c,hc,he,?_⟩
    ext y
    cases y with
    | inl a =>
      simp only [SetRel.mem_preimage,Set.mem_singleton_iff,exists_eq_left,
        ll,Sum.inl.injEq]
      exact ⟨fun ⟨v,w⟩ => ext _ _ (v.trans hc.symm) (w.trans he.symm),
        fun g => g.symm ▸ (show m c = m b+1 ∧ L c = (R d).preimage (L b) from ⟨hc,he⟩)⟩
    | inr x => simp [SetRel.mem_preimage,rl,h.ne]
  refine ⟨core,?_,?_⟩
  · intro w
    induction w using List.reverseRecOn with
    | nil =>
      intro b a
      change Sum.inl (β := X) a ∈ ({Sum.inl b} : Set (A ⊕ X)) ↔ m a = m b ∧ L a = L b
      rw [Set.mem_singleton_iff,Sum.inl.injEq]
      exact ⟨fun e => by subst a; exact ⟨rfl,rfl⟩,fun h => ext _ _ h.1 h.2⟩
    | append_singleton w d ih =>
      intro b a
      have he : H (w ++ [d]) {Sum.inl b} = H w ((G d).preimage {Sum.inl b}) := by
        simp [H]
      have hf : F (w ++ [d]) (L b) = F w ((R d).preimage (L b)) := by simp [F]
      rw [he,hf,List.length_append,List.length_singleton]
      by_cases h : m b+1 < p
      · obtain ⟨c,hc,hL,h'⟩ := inner d b h
        rw [h',ih,hc,hL,show m b+1+w.length = m b+(w.length+1) by omega]
      · rw [front d b (by have := lt b; omega),core]
        have hn : m a ≠ m b+(w.length+1) := by have := lt a; omega
        simp [hn]
  · intro w
    induction w using List.reverseRecOn with
    | nil =>
      intro b x
      change Sum.inr x ∈ ({Sum.inl b} : Set (A ⊕ X)) ↔ p ≤ m b ∧ x ∈ L b
      simp [not_le.mpr (lt b)]
    | append_singleton w d ih =>
      intro b x
      have he : H (w ++ [d]) {Sum.inl b} = H w ((G d).preimage {Sum.inl b}) := by
        simp [H]
      have hf : F (w ++ [d]) (L b) = F w ((R d).preimage (L b)) := by simp [F]
      rw [he,hf,List.length_append,List.length_singleton]
      by_cases h : m b+1 < p
      · obtain ⟨c,hc,hL,h'⟩ := inner d b h
        rw [h',ih,hc,hL,show m b+1+w.length = m b+(w.length+1) by omega]
      · rw [front d b (by have := lt b; omega),core]
        simp [show p ≤ m b+(w.length+1) by omega]


lemma mix_word {X : Type} (G : Bool → SetRel X X) (n : ℕ) (x y : X) :
    x ∈ (G true ∪ G false).preimage^[n] {y} ↔
      ∃ w : List Bool, w.length = n ∧ x ∈ w.foldr (fun d s => (G d).preimage s) {y} := by
  induction n generalizing x with
  | zero =>
    constructor
    · exact fun h => ⟨[],rfl,h⟩
    · rintro ⟨w,e,h⟩
      rwa [List.length_eq_zero_iff.mp e] at h
  | succ n ih =>
    rw [unroll_one]
    constructor
    · rintro ⟨z,e,h⟩
      obtain ⟨w,hw,f⟩ := (ih z).mp h
      rcases e with e | e
      · exact ⟨true :: w, by simp [hw],z,f,e⟩
      · exact ⟨false :: w, by simp [hw],z,f,e⟩
    · rintro ⟨_ | ⟨d,w⟩,hw,f⟩
      · simp at hw
      obtain ⟨z,h,e⟩ := SetRel.mem_preimage.mp f
      refine ⟨z,?_,(ih z).mpr ⟨w, Nat.succ.inj hw,h⟩⟩
      cases d
      · exact Or.inr e
      · exact Or.inl e

/- The old vertices have finite complement, retain their powers, and
reach the new endpoint at exactly the old lengths at least p. -/
set_option maxHeartbeats 1250000 in
lemma port_end {X : Type} {p : ℕ} {Ss : List (List ℕ)} (hp : 1 ≤ p)
    (lo : ∀ S ∈ Ss, ∀ n ∈ S, n < p → ∀ i ∈ S, i = n)
    (R : Bool → SetRel X X) (t : X) (hv : ∀ S ∈ Ss, ∀ x y,
      (∃ n ∈ S, x ∈ (R true).preimage^[n] {y}) ↔
      (∃ n ∈ S, x ∈ (R false).preimage^[n] {y})) :
    ∃ (Y : Type) (G : Bool → SetRel Y Y) (f : X → Y) (t' : Y),
      ((Set.range f)ᶜ).Finite ∧
      (∀ S ∈ Ss, ∀ x y, (∃ n ∈ S, x ∈ (G true).preimage^[n] {y}) ↔
        (∃ n ∈ S, x ∈ (G false).preimage^[n] {y})) ∧
      (∀ d n x y, f x ∈ (G d).preimage^[n] {f y} ↔ x ∈ (R d).preimage^[n] {y}) ∧
      (∀ n x y, f x ∈ (G true ∪ G false).preimage^[n] {f y} →
        x ∈ (R true ∪ R false).preimage^[n] {y}) ∧
      (∀ d n x, f x ∈ (G d).preimage^[n] {t'} ↔ p ≤ n ∧ x ∈ (R d).preimage^[n] {t}) ∧
      (∀ n x, f x ∈ (G true ∪ G false).preimage^[n] {t'} →
        p ≤ n ∧ x ∈ (R true ∪ R false).preimage^[n] {t}) := by
  obtain ⟨A,fin,m,L,a,ma,la,lt,ext,inc⟩ := port_labels hp R t
  let f : X → A ⊕ X := Sum.inr
  let G : Bool → SetRel (A ⊕ X) (A ⊕ X) := fun d =>
    {z | match z.1,z.2 with
      | .inl c,.inl b => m c = m b+1 ∧ L c = (R d).preimage (L b)
      | .inl _,.inr _ => False
      | .inr x,.inl b => m b+1 = p ∧ x ∈ (R d).preimage (L b)
      | .inr x,.inr y => (x,y) ∈ R d}
  obtain ⟨core,intra,into⟩ := port_formula m L lt ext R G inc
    (fun _ _ _ => Iff.rfl) (fun _ _ _ => id) (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
  have old (n : ℕ) (d : Bool) (y : X) :
      (G d).preimage^[n] {f y} = f '' ((R d).preimage^[n] {y}) := by
    simpa only [Set.image_singleton,repeat_pre] using core (List.replicate n d) {y}
  have through (d : Bool) (n) (x : X) (b : A) : f x ∈ (G d).preimage^[n] {Sum.inl b} ↔
      p ≤ m b+n ∧ x ∈ (R d).preimage^[n] (L b) := by
    simpa only [List.length_replicate,repeat_pre] using into (List.replicate n d) b x
  have on_core (d : Bool) (n) (x y : X) :
      f x ∈ (G d).preimage^[n] {f y} ↔ x ∈ (R d).preimage^[n] {y} := by
    rw [old]
    simp [f]
  have transfer (S) (hS : S ∈ Ss) (d : Bool) (n) (hn : n ∈ S) (x : X) (u : Set X)
      (hx : x ∈ (R d).preimage^[n] u) : ∃ l ∈ S, x ∈ (R (!d)).preimage^[l] u := by
    obtain ⟨z,hz,h⟩ := (pre_iter _ _ _ _).mp hx
    have H : ∃ l ∈ S, x ∈ (R (!d)).preimage^[l] {z} := by
      cases d
      · exact (hv S hS x z).mpr ⟨n,hn,h⟩
      · exact (hv S hS x z).mp ⟨n,hn,h⟩
    obtain ⟨l,hl,w⟩ := H
    exact ⟨l,hl,(pre_iter _ _ _ _).mpr ⟨z,hz,w⟩⟩
  have lift (S) (hS : S ∈ Ss) (d : Bool) (x y : A ⊕ X) :
      (∃ n ∈ S, x ∈ (G d).preimage^[n] {y}) → ∃ n ∈ S, x ∈ (G (!d)).preimage^[n] {y} := by
    rintro ⟨n,hn,h⟩
    cases y with
    | inr y =>
      rw [show Sum.inr y = f y from rfl,old] at h
      obtain ⟨z,hz,rfl⟩ := h
      obtain ⟨l,hl,w⟩ := transfer _ hS _ _ hn z _ hz
      exact ⟨l,hl,(on_core _ _ _ _).mpr w⟩
    | inl b =>
      cases x with
      | inr x =>
        obtain ⟨ge,hy⟩ := (through d n x b).mp h
        obtain ⟨l,hl,w⟩ := transfer _ hS d _ hn x _ hy
        refine ⟨l,hl,(through _ _ _ _).mpr ⟨?_,w⟩⟩
        by_cases he : l < p
        · rwa [lo S hS l hl he n hn] at ge
        · omega
      | inl c =>
        have step (r : Bool) : Sum.inl c ∈ (G r).preimage^[n] {Sum.inl b} ↔
            m c = m b+n ∧ L c = (R r).preimage^[n] (L b) := by
          simpa only [List.length_replicate,repeat_pre] using intra (List.replicate n r) b c
        obtain ⟨eq,la'⟩ := (step d).mp h
        have one := lo S hS n hn (by have := lt c; omega)
        refine ⟨n,hn,(step _).mpr ⟨eq,?_⟩⟩
        rw [la']
        ext x
        constructor
        · intro t
          obtain ⟨l,hl,w⟩ := transfer _ hS d _ hn x _ t
          rwa [one l hl] at w
        · intro t
          obtain ⟨l,hl,w⟩ := transfer _ hS (!d) _ hn x _ t
          rwa [one l hl,Bool.not_not] at w
  refine ⟨A ⊕ X,G,f,Sum.inl a,?_,fun S hS x y =>
    ⟨lift S hS true x y,lift S hS false x y⟩,on_core,?_,?_,?_⟩
  · refine (Set.finite_range (Sum.inl (β := X) : A → A ⊕ X)).subset ?_
    rintro (b|x) h
    · exact ⟨b,rfl⟩
    · exact (h ⟨x,rfl⟩).elim
  · intro n x y h
    obtain ⟨w,hw,v⟩ := (mix_word _ _ _ _).mp h
    apply (mix_word _ _ _ _).mpr
    have e := core w {y}
    simp only [Set.image_singleton] at e
    refine ⟨w,hw,?_⟩
    rw [show f y = Sum.inr y from rfl,e] at v
    simpa only [f,Set.mem_image,Sum.inr.injEq,exists_eq_right] using v
  · intro d n x
    rw [through,ma,la,Nat.zero_add]
  · intro n x h
    obtain ⟨w,rfl,v⟩ := (mix_word _ _ _ _).mp h
    obtain ⟨ge,w'⟩ := (into w a x).mp v
    rw [ma,Nat.zero_add] at ge
    rw [la] at w'
    exact ⟨ge,(mix_word _ _ _ _).mpr ⟨w,rfl,w'⟩⟩


lemma port_both {X : Type} {p : ℕ} {Ss : List (List ℕ)} (hp : 1 ≤ p)
    (lo : ∀ S ∈ Ss, ∀ n ∈ S, n < p → ∀ i ∈ S, i = n)
    (R : Bool → SetRel X X) (s t : X) (hv : ∀ S ∈ Ss, ∀ x y,
      (∃ n ∈ S, x ∈ (R true).preimage^[n] {y}) ↔
      (∃ n ∈ S, x ∈ (R false).preimage^[n] {y})) :
    ∃ (Y : Type) (G : Bool → SetRel Y Y) (f : X → Y) (s' t' : Y),
      ((Set.range f)ᶜ).Finite ∧
      (∀ S ∈ Ss, ∀ x y, (∃ n ∈ S, x ∈ (G true).preimage^[n] {y}) ↔
        (∃ n ∈ S, x ∈ (G false).preimage^[n] {y})) ∧
      (∀ d n x y, f x ∈ (G d).preimage^[n] {f y} ↔ x ∈ (R d).preimage^[n] {y}) ∧
      (∀ d n, p ≤ n → (s' ∈ (G d).preimage^[n] {t'} ↔ s ∈ (R d).preimage^[n] {t})) ∧
      (∀ n x, s' ∈ (G true ∪ G false).preimage^[n] {f x} →
        p ≤ n ∧ s ∈ (R true ∪ R false).preimage^[n] {x}) ∧
      (∀ n y, f y ∈ (G true ∪ G false).preimage^[n] {t'} →
        p ≤ n ∧ y ∈ (R true ∪ R false).preimage^[n] {t}) := by
  let B : Bool → SetRel X X := fun d => {q | (q.2,q.1) ∈ R d}
  have hb (S) (hS : S ∈ Ss) (x y : X) :
      (∃ n ∈ S, x ∈ (B true).preimage^[n] {y}) ↔
        ∃ n ∈ S, x ∈ (B false).preimage^[n] {y} := by
    simp only [B,port_back]
    exact hv S hS y x
  obtain ⟨Z,K,a,u,ha,hk,ka,mka,ku,mku⟩ := port_end hp lo B s hb
  let F : Bool → SetRel Z Z := fun d => {q | (q.2,q.1) ∈ K d}
  have hf (S) (hS : S ∈ Ss) (x y : Z) :
      (∃ n ∈ S, x ∈ (F true).preimage^[n] {y}) ↔
        ∃ n ∈ S, x ∈ (F false).preimage^[n] {y} := by
    simp only [F,port_back]
    exact hk S hS y x
  obtain ⟨Y,G,b,v,hb',hg,gb,mgb,gv,mgv⟩ := port_end hp lo F (a t) hf
  refine ⟨Y,G,b ∘ a,b u,v,?_,hg,?_,?_,?_,?_⟩
  · refine (hb'.union (ha.image b)).subset ?_
    intro y hy
    by_cases h : y ∈ Set.range b
    · obtain ⟨z,rfl⟩ := h
      right
      exact ⟨z,fun ⟨x,hx⟩ => hy ⟨x,congrArg b hx⟩,rfl⟩
    · exact Or.inl h
  · intro d n x y
    rw [Function.comp_apply, Function.comp_apply, gb]
    rw [show F d = {q | (q.2,q.1) ∈ K d} from rfl,port_back,ka]
    exact port_back _ _ _ _
  · intro d n hn
    rw [gv,and_iff_right hn,show F d = {q | (q.2,q.1) ∈ K d} from rfl,
      port_back,ku,and_iff_right hn]
    exact port_back _ _ _ _
  · intro n x h
    have h' := mgb n u (a x) h
    have h'' := mku n x ((port_back (K true ∪ K false) n u (a x)).mp h')
    exact ⟨h''.1,(port_back (R true ∪ R false) n x s).mp h''.2⟩
  · intro n y h
    obtain ⟨low,h'⟩ := mgv n (a y) h
    have h'' := mka n t y ((port_back (K true ∪ K false) n (a y) (a t)).mp h')
    exact ⟨low,(port_back (R true ∪ R false) n t y).mp h''⟩


/- It suffices to rule out an infinite triangular array of misses.
Only the diagonal of the array must belong to the smaller relation.
The entries below it are tested against the larger relation. -/
lemma chain_tests {X Y : Type} (A C : X → Y → Prop)
    (col : (Set.range fun y => {x | C x y}).IsPWO)
    (meet : ∀ (x : ℕ → X) (y : ℕ → Y), (∀ i, A (x i) (y i)) → ∃ i j, i < j ∧ C (x j) (y i)) :
    ∃ U : Set (Set Y), U.Finite ∧ ∀ x y, ¬ C x y →
      ∃ a ∈ U, y ∈ a ∧ ∀ z ∈ a, ¬ A x z := by
  classical
  let c := fun y => {x | C x y}
  have cover : ∃ B : Set Y, B.Finite ∧
      ∀ x y, A x y → ∃ b ∈ B, C x b ∧ c b ⊆ c y := by
    by_contra! bad
    let D := {B : Set Y // B.Finite}
    have miss (B : D) : ∃ x y, A x y ∧ ∀ b ∈ B.val, C x b → ¬ c b ⊆ c y :=
      bad B.val B.property
    choose x y hA hn using miss
    let F : ℕ → D := Nat.rec ⟨∅,Set.finite_empty⟩ (fun _ a =>
        ⟨insert (y a) a.val,a.property.insert _⟩)
    have mem (i j) (h : i < j) : y (F i) ∈ (F j).val := by
      induction j with
      | zero => omega
      | succ j ih =>
        change y (F i) ∈ insert (y (F j)) (F j).val
        have h := Nat.lt_succ_iff.mp h
        rcases h.eq_or_lt with rfl | e
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (ih e)
    obtain ⟨g,hg⟩ := col.exists_monotone_subseq (f := fun i => c (y (F i)))
      (fun _ => ⟨_,rfl⟩)
    obtain ⟨i,j,hij,cross⟩ := meet (fun i => x (F (g i))) (fun i => y (F (g i)))
      (fun i => hA _)
    exact hn _ _ (mem _ _ (g.strictMono hij)) cross (hg hij.le)
  obtain ⟨B,hB,sub⟩ := cover
  let : Finite B := hB.to_subtype
  let tests := fun (I : Set ↥B) => {z | ∀ b ∈ I, ¬ c b.val ⊆ c z}
  refine ⟨Set.range tests,Set.finite_range _,?_⟩
  intro x y hn
  let I := {b : ↥B | C x b.val}
  refine ⟨tests I,⟨I,rfl⟩,fun b hb h => hn (h hb),?_⟩
  intro z hz hx
  obtain ⟨b,hb,hc,h⟩ := sub x z hx
  exact hz ⟨b,hb⟩ hc h


/- The values of finitely many tests can be refined to match a step
in any one of finitely many relations. Iterating gives a filtration.
The depth recorded by the final quotient may depend on the vertex. -/
lemma depth_tests {X L : Type} [Finite L] (A : L → SetRel X X)
    (U : Set (Set X)) (fin : U.Finite) :
    ∃ W : ℕ → Set (Set X), W 0 = U ∧ (∀ n, (W n).Finite) ∧ Monotone W ∧
      ∀ i x y, (∀ a ∈ W (i+1), x ∈ a ↔ y ∈ a) →
        ∀ l z, (x,z) ∈ A l → ∃ w, (y,w) ∈ A l ∧ ∀ a ∈ W i, z ∈ a ↔ w ∈ a := by
  let cell := fun (V : Set (Set X)) (x : X) => {a ∈ V | x ∈ a}
  let test := fun (V : Set (Set X)) (v : L × Set (Set X)) =>
    {u | ∃ z, (u,z) ∈ A v.1 ∧ cell V z = v.2}
  let step := fun (V : Set (Set X)) =>
    V ∪ test V '' (Set.univ ×ˢ 𝒫 V)
  let W : ℕ → Set (Set X) := Nat.rec U (fun _ V => step V)
  refine ⟨W,rfl,?_,monotone_nat_of_le_succ (fun _ => Set.subset_union_left),?_⟩
  · intro n
    induction n with
    | zero => exact fin
    | succ n ih => exact ih.union ((Set.finite_univ.prod ih.powerset).image _)
  · intro i x y eq l z az
    have ht : test (W i) (l,cell (W i) z) ∈ W (i+1) :=
      Or.inr ⟨(l,cell (W i) z),⟨Set.mem_univ _,fun _ h => h.1⟩,rfl⟩
    obtain ⟨w,e,h⟩ := (eq _ ht).mp ⟨z,az,rfl⟩
    refine ⟨w,e,fun a ha => ?_⟩
    have same : a ∈ cell (W i) z ↔ a ∈ cell (W i) w := Set.ext_iff.mp h.symm a
    exact ⟨fun hz => (same.mp ⟨ha,hz⟩).2,fun hw => (same.mpr ⟨ha,hw⟩).2⟩

lemma depth_quotient {X L : Type} [Finite L] (A : L → SetRel X X)
    (U : Set (Set X)) (fin : U.Finite) (h : X → ℕ) {N : ℕ} (cap : ∀ x, h x ≤ N) :
    ∃ (Y : Type) (_ : Finite Y) (f : X → Y) (e : ℕ → X → X → Prop),
      Function.Surjective f ∧ (∀ i, Equivalence (e i)) ∧
      (∀ i j, i ≤ j → ∀ x y, e j x y → e i x y) ∧
      (∀ x y, e 0 x y → ∀ a ∈ U, x ∈ a ↔ y ∈ a) ∧
      (∀ i x y, e (i+1) x y → ∀ l z, (x,z) ∈ A l → ∃ w, (y,w) ∈ A l ∧ e i z w) ∧
      (∀ x y, f x = f y ↔ h x = h y ∧ e (h x) x y) := by
  obtain ⟨W,z,hw,m,step⟩ := depth_tests A U fin
  let e := fun i x y => ∀ a ∈ W i, x ∈ a ↔ y ∈ a
  let F : X → ℕ × Set (Set X) := fun x => (h x,{a ∈ W (h x) | x ∈ a})
  have hf : (Set.range F).Finite :=
    ((Set.finite_Iic N).prod (hw N).powerset).subset (by
      rintro _ ⟨x,rfl⟩
      exact ⟨cap x,fun a ha => m (cap x) ha.1⟩)
  let f := Set.rangeFactorization F
  refine ⟨↥(Set.range F),hf.to_subtype,f,e,Set.rangeFactorization_surjective,?_,
    fun _ _ le _ _ same a ha => same a (m le ha),?_,step,?_⟩
  · intro i
    exact ⟨fun _ _ _ => Iff.rfl,fun xy a ha => (xy a ha).symm,
      fun xy yz a ha => (xy a ha).trans (yz a ha)⟩
  · intro x y he a ha
    exact he a (z.symm ▸ ha)
  · intro x y
    rw [show f x = f y ↔ F x = F y from Subtype.ext_iff]
    change (h x,{a ∈ W (h x) | x ∈ a}) = (h y,{a ∈ W (h y) | y ∈ a}) ↔ _
    rw [Prod.mk.injEq]
    apply and_congr_right
    intro he
    rw [← he]
    constructor
    · intro eq a ha
      have h' := Set.ext_iff.mp eq a
      exact ⟨fun h => (h'.mp ⟨ha,h⟩).2,fun h => (h'.mpr ⟨ha,h⟩).2⟩
    · intro hn
      exact Set.ext fun a => and_congr_right fun ha => hn a ha


lemma chain_realize {X : Type} (R : SetRel X X) (n : ℕ) (x y : X) :
    x ∈ R.preimage^[n] {y} ↔
      ∃ v : ℕ → X, v 0 = x ∧ v n = y ∧ ∀ i, i < n → (v i,v (i+1)) ∈ R := by
  induction n generalizing x with
  | zero =>
    constructor
    · intro h
      exact ⟨fun _ => x,rfl,h,fun i hi => by omega⟩
    · rintro ⟨v,rfl,rfl,_⟩
      rfl
  | succ n ih =>
    rw [unroll_one]
    constructor
    · rintro ⟨z,h,w⟩
      obtain ⟨v,rfl,rfl,hv⟩ := (ih z).mp w
      refine ⟨(fun i => Nat.casesOn i x v),rfl,rfl,?_⟩
      rintro (_|i) hi
      · exact h
      exact hv i (by omega)
    · rintro ⟨v,rfl,rfl,hv⟩
      exact ⟨v 1,hv 0 (by omega),(ih _).mpr
        ⟨fun i => v (i+1),rfl,rfl,fun i hi => hv _ (by omega)⟩⟩

lemma chain_cut {X : Type} {R : SetRel X X} {v : ℕ → X} {n : ℕ}
    (he : ∀ i, i < n → (v i,v (i+1)) ∈ R)
    (a b : ℕ) (le : a+b ≤ n) : v a ∈ R.preimage^[b] {v (a+b)} :=
  (chain_realize _ _ _ _).mpr ⟨fun i => v (a+i),rfl,rfl,fun i hi => he _ (by omega)⟩

/- A sequence of quotient edges has a lift at a prescribed depth m,
provided there are enough refinement levels at each intervening vertex.
A step can be required to be absent from a second relation. -/
set_option maxHeartbeats 800000 in
lemma chain_match {X Y : Type} (A B : SetRel X X)
    (f : X → Y) (h : X → ℕ) (e : ℕ → X → X → Prop)
    (eq : ∀ i, Equivalence (e i))
    (down : ∀ i j, i ≤ j → ∀ x y, e j x y → e i x y)
    (step : ∀ i x y, e (i+1) x y → ∀ z, (x,z) ∈ A →
      ∃ w, (y,w) ∈ A ∧ ((y,w) ∈ B → (x,z) ∈ B) ∧ e i z w)
    (same : ∀ x y, f x = f y → e (h x) x y)
    (n m : ℕ) (v : ℕ → X) (P : ℕ → Prop)
    (edges : ∀ i, i < n → ∃ a b, f a = f (v i) ∧ f b = f (v (i+1)) ∧
        (a,b) ∈ A ∧ ((a,b) ∈ B → P i))
    (hi : ∀ i, i < n → n+m ≤ h (v i)) (last : m ≤ h (v n))
    (x : X) (start : e (n+m) (v 0) x) :
    ∃ w : ℕ → X, w 0 = x ∧ (∀ i, i ≤ n → e m (v i) (w i)) ∧
      ∀ i, i < n → (w i,w (i+1)) ∈ A ∧ ((w i,w (i+1)) ∈ B → P i) := by
  induction n generalizing v P x with
  | zero =>
    rw [zero_add] at start
    exact ⟨fun _ => x,rfl,fun i hi => (Nat.eq_zero_of_le_zero hi).symm ▸ start,
      fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨a,b,ha,hb,ab,mark⟩ := edges 0 (by omega)
    have e₁ := down _ _ (hi 0 (by omega)) _ _ (same _ _ ha.symm)
    have e₂ := (eq _).trans ((eq _).symm e₁) start
    rw [show n.succ+m=n+m+1 by omega] at e₂
    obtain ⟨z,hz,hz',ez⟩ := step _ _ _ e₂ b ab
    have room : n+m ≤ h (v 1) := by
      by_cases c : n = 0
      · simpa [c] using last
      have := hi 1 (by omega)
      omega
    have mid := (eq _).trans (down _ _ room _ _ (same _ _ hb.symm)) ez
    obtain ⟨w,hw,hw',walk⟩ := ih (fun i => v (i+1)) (fun i => P (i+1))
      (fun i h => edges (i+1) (by omega))
      (fun i h => le_trans (by omega) (hi (i+1) (by omega))) last z mid
    subst z
    refine ⟨fun i => Nat.casesOn i x w,rfl,?_,?_⟩
    · rintro (_|i) hi
      · exact down _ _ (by omega) _ _ start
      exact hw' i (by omega)
    · rintro (_|i) hi
      · exact ⟨hz,fun h => mark (hz' h)⟩
      exact walk i (by omega)


/- If all internal levels exceed the last level by at least the
length of the word, the projected endpoints have representatives
joined in the original relation. The first edge is chosen freely. -/
lemma chain_high {X Y : Type} (A B : SetRel X X)
    (f : X → Y) (h : X → ℕ) (e : ℕ → X → X → Prop)
    (eq : ∀ i, Equivalence (e i))
    (down : ∀ i j, i ≤ j → ∀ x y, e j x y → e i x y)
    (step : ∀ i x y, e (i+1) x y → ∀ z, (x,z) ∈ A →
      ∃ w, (y,w) ∈ A ∧ ((y,w) ∈ B → (x,z) ∈ B) ∧ e i z w)
    (same : ∀ x y, f x = f y ↔ h x = h y ∧ e (h x) x y)
    (depth : ∀ x y, e 0 x y → h x = h y)
    (n : ℕ) (v : ℕ → X)
    (edges : ∀ i, i < n → ∃ a b, f a = f (v i) ∧ f b = f (v (i+1)) ∧ (a,b) ∈ A)
    (hi : ∀ i, 0 < i → i < n → n+h (v n) ≤ h (v i)) :
    ∃ a b, f a = f (v 0) ∧ f b = f (v n) ∧ a ∈ A.preimage^[n] {b} := by
  cases n with
  | zero => exact ⟨v 0,v 0,rfl,rfl,rfl⟩
  | succ n =>
    obtain ⟨a,b,ha,hb,ab⟩ := edges 0 (by omega)
    let m := h (v (n+1))
    have room : n+m ≤ h (v 1) := by
      by_cases c : n = 0
      · simp [m,c]
      have := hi 1 (by omega) (by omega)
      unfold m
      omega
    have st := down _ _ room _ _ ((same _ _).mp hb.symm).2
    obtain ⟨w,hw,hv,hp⟩ := chain_match A B f h e eq down step
      (fun x y he => ((same _ _).mp he).2) n m (fun i => v (i+1)) (fun _ => True)
      (fun i le => by
        obtain ⟨p,q,hp,hq,hpq⟩ := edges (i+1) (by omega)
        exact ⟨p,q,hp,hq,hpq,fun _ => trivial⟩)
      (fun i le => le_trans (by unfold m; omega) (hi (i+1) (by omega) (by omega))) le_rfl b st
    have last := hv n le_rfl
    refine ⟨a,w n,ha,((same _ _).mpr ⟨depth _ _ (down 0 m (by omega) _ _ last),last⟩).symm,
      (unroll_one _ _ _ _).mpr ⟨b,ab,(chain_realize _ _ _ _).mpr
        ⟨w,hw,rfl,fun i hi => (hp i hi).1⟩⟩⟩


lemma chain_valley {X Y : Type} (R : Bool → SetRel X X) (d : Bool)
    (f : X → Y) (h : X → ℕ) (e : ℕ → X → X → Prop)
    (eq : ∀ i, Equivalence (e i))
    (down : ∀ i j, i ≤ j → ∀ x y, e j x y → e i x y)
    (step : ∀ (A B : SetRel X X),
      ((A = R d ∧ B = R (!d)) ∨
       (A = {p | (p.2,p.1) ∈ R d} ∧ B = {p | (p.2,p.1) ∈ R (!d)})) →
      ∀ i x y, e (i+1) x y → ∀ z, (x,z) ∈ A →
        ∃ w, (y,w) ∈ A ∧ ((y,w) ∈ B → (x,z) ∈ B) ∧ e i z w)
    (same : ∀ x y, f x = f y ↔ h x = h y ∧ e (h x) x y)
    (depth : ∀ x y, e 0 x y → h x = h y)
    (r : X → ℕ) (n : ℕ) (wide : ∀ x y, r y < r x → n+h y ≤ h x)
    (v : ℕ → X)
    (edges : ∀ i, i < n → ∃ a b, f a = f (v i) ∧ f b = f (v (i+1)) ∧ (a,b) ∈ R d)
    (miss : ¬ ∃ a b, f a = f (v 0) ∧ f b = f (v n) ∧ a ∈ (R d).preimage^[n] {b}) :
    ∃ i, 0 < i ∧ i < n ∧ r (v i) ≤ r (v 0) ∧ r (v i) ≤ r (v n) := by
  by_contra! bad
  by_cases order : r (v n) ≤ r (v 0)
  · refine miss (chain_high _ _ f h e eq down (step _ _ (Or.inl ⟨rfl,rfl⟩))
      same depth n v edges ?_)
    intro i hi lt
    have := bad i hi lt
    exact wide _ _ (by omega)
  let w := fun i => v (n-i)
  let back := fun d => {p : X × X | (p.2,p.1) ∈ R d}
  have edge : ∀ i, i < n → ∃ a b, f a = f (w i) ∧ f b = f (w (i+1)) ∧ (a,b) ∈ back d := by
    intro i hi
    obtain ⟨a,b,ha,hb,hab⟩ := edges (n-(i+1)) (by omega)
    rw [show n-(i+1)+1=n-i by omega] at hb
    exact ⟨b,a,hb,ha,hab⟩
  have hi (i) (lo : 0 < i) (lt : i < n) : n+h (w n) ≤ h (w i) := by
    have := bad (n-i) (by omega) (by omega)
    apply wide
    simp only [w, Nat.sub_self]
    omega
  obtain ⟨a,b,ha,hb,hw⟩ := chain_high (back d) (back (!d)) f h e eq down
    (step _ _ (Or.inr ⟨rfl,rfl⟩)) same depth n w edge hi
  simp only [w,Nat.sub_zero,Nat.sub_self] at ha hb
  exact miss ⟨b,a,hb,ha,(port_back (R d) n a b).mp hw⟩


/- The same finite quotient works for both colours and every path
of length at most k. The actual lift preserves all vertex tests
along the path, not just at the two ends. -/
set_option maxHeartbeats 1600000 in
lemma colour_lift {X : Type} (R : Bool → SetRel X X) (k : ℕ)
    (r : X → ℕ) {L : ℕ} (bound : ∀ x, r x ≤ L)
    (U : Set (Set X)) (fin : U.Finite) :
    ∃ (Y : Type) (_ : Finite Y) (f : X → Y) (G : Bool → SetRel Y Y),
      Function.Surjective f ∧
      (∀ d i j, (i,j) ∈ G d ↔ ∃ x y, i = f x ∧ j = f y ∧ (x,y) ∈ R d) ∧
      (∀ d n x y, x ∈ (R d).preimage^[n] {y} → f x ∈ (G d).preimage^[n] {f y}) ∧
      ∀ d n, n ≤ k → ∀ v : ℕ → Y, (∀ i, i < n → (v i,v (i+1)) ∈ G d) →
      ∀ x, f x = v 0 → ∃ w : ℕ → X, w 0 = x ∧
        (∀ i, i ≤ n → ∀ z, f z = v i → ∀ a ∈ U, z ∈ a ↔ w i ∈ a) ∧
        (∀ i, i < n → (w i,w (i+1)) ∈ R d ∧
          ((w i,w (i+1)) ∈ R (!d) → (v i,v (i+1)) ∈ G (!d))) ∧
        ((¬ ∃ a b, f a = v 0 ∧ f b = v n ∧ a ∈ (R d).preimage^[n] {b}) →
          ∃ i, 0 < i ∧ i < n ∧ r (w i) ≤ r (w 0) ∧ r (w i) ≤ r (w n)) := by
  classical
  let h := fun x => k * (r x + 1)
  have cap (x) : h x ≤ k * (L+1) := Nat.mul_le_mul_left k (Nat.succ_le_succ (bound x))
  have base (x) : k ≤ h x := by simp [h,Nat.mul_add]
  let V := U ∪ (fun i => {x | r x = i}) '' Set.Iic L
  have fv : V.Finite := fin.union ((Set.finite_Iic L).image _)
  let rel := fun (d rev : Bool) =>
    if rev then {p : X × X | (p.2,p.1) ∈ R d} else R d
  let A := fun c : Bool × Bool × Bool => {p : X × X | p ∈ rel c.1 c.2.1 ∧
    (p ∈ rel (!c.1) c.2.1 → c.2.2 = true)}
  obtain ⟨Y,hY,f,e,sur,eq,down,obs,step,same⟩ := depth_quotient A V fv h cap
  have levels (x y) (he : e 0 x y) : r x = r y :=
    (obs x y he {z | r z = r y} (Or.inr ⟨r y,bound y,rfl⟩)).mpr rfl
  have dep (x y) (he : e 0 x y) : h x = h y := by simp [h,levels x y he]
  have move (d b : Bool) (i x y) (he : e (i+1) x y) (z) (hz : (x,z) ∈ rel d b) :
      ∃ w, (y,w) ∈ rel d b ∧ ((y,w) ∈ rel (!d) b → (x,z) ∈ rel (!d) b) ∧ e i z w := by
    let a : Bool × Bool × Bool := (d,b,decide ((x,z) ∈ rel (!d) b))
    obtain ⟨w,⟨hy,hy'⟩,ew⟩ := step i x y he a z ⟨hz,fun t => decide_eq_true t⟩
    exact ⟨w,hy,fun t => of_decide_eq_true (hy' t),ew⟩
  let G : Bool → SetRel Y Y := fun d => {p | ∃ x y, p.1 = f x ∧ p.2 = f y ∧ (x,y) ∈ R d}
  refine ⟨Y,hY,f,G,sur,fun _ _ _ => Iff.rfl,?_,?_⟩
  · intro d n x y ha
    obtain ⟨v,vx,vy,hv⟩ := (chain_realize _ _ _ _).mp ha
    exact (chain_realize _ _ _ _).mpr ⟨f ∘ v,congrArg f vx,congrArg f vy,
      fun i hi => ⟨v i,v (i+1),rfl,rfl,hv i hi⟩⟩
  intro d n hn v edge x hx
  let u := fun i => Function.surjInv sur (v i)
  have fu (i) : f (u i) = v i := Function.surjInv_eq sur _
  let P := fun i => (v i,v (i+1)) ∈ G (!d)
  have edges (i) (hi : i < n) : ∃ a b, f a = f (u i) ∧ f b = f (u (i+1)) ∧
      (a,b) ∈ R d ∧ ((a,b) ∈ R (!d) → P i) := by
    obtain ⟨a,b,ha,hb,ab⟩ := edge _ hi
    exact ⟨a,b,ha.symm.trans (fu i).symm,hb.symm.trans (fu _).symm,
      ab,fun t => ⟨a,b,ha,hb,t⟩⟩
  have start := ((same (u 0) x).mp ((fu 0).trans hx.symm)).2
  obtain ⟨w,hw,ew,walk⟩ := chain_match (R d) (R (!d)) f h e eq down (move d false)
    (fun _ _ ha => ((same _ _).mp ha).2) n 0 u P edges
    (fun i _ => hn.trans (base _)) (Nat.zero_le _)
    x (down _ _ (hn.trans (base _)) _ _ start)
  refine ⟨w,hw,?_,walk,?_⟩
  · intro i hi z hz a ha
    have zu := ((same z (u i)).mp (hz.trans (fu i).symm)).2
    exact obs _ _ ((eq 0).trans (down _ _ (Nat.zero_le _) _ _ zu) (ew i hi)) a (Or.inl ha)
  intro miss
  have wide (x y) (hl : r y < r x) : n+h y ≤ h x := by
    have lt := Nat.mul_le_mul_left k (show r y + 1 ≤ r x from hl)
    simp only [h,Nat.mul_add,Nat.mul_one] at lt ⊢
    omega
  have bad : ¬ ∃ a b, f a = f (u 0) ∧ f b = f (u n) ∧ a ∈ (R d).preimage^[n] {b} := by
    rwa [fu,fu]
  obtain ⟨i,hi,lt,l,r'⟩ := chain_valley R d f h e eq down (by
    rintro _ _ (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact move d false
    · exact move d true) same dep r n wide u (fun i hi => by
      obtain ⟨a,b,ha,hb,h,_⟩ := edges i hi
      exact ⟨a,b,ha,hb,h⟩) bad
  rw [levels _ _ (ew i lt.le),levels _ _ (ew 0 (by omega))] at l
  rw [levels _ _ (ew i lt.le),levels _ _ (ew n le_rfl)] at r'
  exact ⟨i,hi,lt,l,r'⟩


set_option maxHeartbeats 1000000 in
lemma valley_filter {X : Type} (R : Bool → SetRel X X) (k : ℕ)
    (r : X → ℕ) {L : ℕ} (cap : ∀ x, r x ≤ L) (D : Set X) (hd : D.Finite) (U : Set (Set X)) (hu : U.Finite) :
    let tag := fun (d : Bool) (n : ℕ) (x : X) (A : Set X) =>
      ∃ w : ℕ → X, w 0 = x ∧ w n ∈ A ∧
        (∀ i, i < n → (w i,w (i+1)) ∈ R d) ∧
        (∀ i, i ≤ n → w i ∉ D) ∧
        (∃ i, i < n ∧ (w i,w (i+1)) ∉ R (!d)) ∧
        ∃ i, 0 < i ∧ i < n ∧ r (w i) ≤ r x ∧ r (w i) ≤ r (w n)
    ∃ (Y : Type) (_ : Finite Y) (f : X → Y) (G : Bool → SetRel Y Y),
      Function.Surjective f ∧
      (∀ d i j, (i,j) ∈ G d ↔ ∃ x y, i = f x ∧ j = f y ∧ (x,y) ∈ R d) ∧
      (∀ d n x y, x ∈ (R d).preimage^[n] {y} → f x ∈ (G d).preimage^[n] {f y}) ∧
      (∀ d n, n ≤ k → ∀ x y, f x ∈ (G d).preimage^[n] {f y} →
        ∀ a ∈ U, y ∈ a → x ∈ (R d).preimage^[n] a) ∧
      (∀ d n, n ≤ k → ∀ x y, f x ∈ (G d).preimage^[n] {f y} →
        f x ∉ (G (!d)).preimage^[n] {f y} → (¬ ∃ a b, f a = f x ∧ f b = f y ∧ a ∈ (R d).preimage^[n] {b}) →
        ∀ a ∈ U, y ∈ a → tag d n x a) := by
  intro tag
  let tail := fun (q : D × Bool × Fin (k+1)) =>
    {z | q.1.val ∉ (R q.2.1).preimage^[q.2.2.val] {z}}
  let : Finite D := hd.to_subtype
  let W := (U ∪ (fun x => ({x} : Set X)) '' D) ∪ Set.range tail
  have hw : W.Finite := (hu.union (hd.image _)).union (Set.finite_range _)
  obtain ⟨Y,hy,f,G,sur,edge,map,follow⟩ := colour_lift R k r cap W hw
  have sub : U ⊆ W := fun _ h => Or.inl (Or.inl h)
  have lift (d n) (hn : n ≤ k) (x y) (p : f x ∈ (G d).preimage^[n] {f y})
      (a) (ha : a ∈ W) (ya : y ∈ a) : x ∈ (R d).preimage^[n] a := by
    obtain ⟨v,vx,vy,hv⟩ := (chain_realize _ _ _ _).mp p
    obtain ⟨w,wx,lab,walk,_⟩ := follow d n hn v hv x vx.symm
    exact (pre_iter _ _ _ _).mpr ⟨w n,(lab n le_rfl y vy.symm a ha).mp ya,
      (chain_realize _ _ _ _).mpr ⟨w,wx,rfl,fun i hi => (walk i hi).1⟩⟩
  refine ⟨Y,hy,f,G,sur,edge,map,fun d n hn x y p a ha => lift d n hn x y p a (sub ha),?_⟩
  intro d n hn x y p opp miss a ha ya
  obtain ⟨v,vx,vy,hv⟩ := (chain_realize _ _ _ _).mp p
  obtain ⟨w,wx,lab,walk,low⟩ := follow d n hn v hv x vx.symm
  refine ⟨w,wx,(lab n le_rfl y vy.symm a (sub ha)).mp ya,fun i hi => (walk _ hi).1,?_,?_,?_⟩
  · intro i hi hd'
    obtain ⟨z,hz⟩ := sur (v i)
    have e : z = w i := (lab i hi z hz {w i} (Or.inl (Or.inr ⟨w i,hd',rfl⟩))).mpr rfl
    subst z
    have left := (chain_realize (G d) i (f x) (f (w i))).mpr
      (show ∃ u : ℕ → Y, u 0 = f x ∧ u i = f (w i) ∧ ∀ j, j < i → (u j,u (j+1)) ∈ G d
        from ⟨v,vx,hz.symm,fun j hj => hv _ (by omega)⟩)
    have right : f (w i) ∈ (G d).preimage^[n-i] {f y} := by
      rw [hz,← vy]
      simpa only [Nat.add_sub_of_le hi] using chain_cut hv i (n-i) (by omega)
    have l' := lift _ _ (by omega) x _ left {w i} (Or.inl (Or.inr ⟨w i,hd',rfl⟩)) rfl
    have r' : w i ∈ (R d).preimage^[n-i] {y} := by
      by_contra he
      let b : D × Bool × Fin (k+1) := (⟨w i,hd'⟩,d,⟨n-i,by omega⟩)
      have hp := lift _ _ (by omega) _ y right (tail b) (Or.inr ⟨b,rfl⟩) he
      obtain ⟨v,hv,hv'⟩ := (pre_iter _ _ _ _).mp hp
      exact hv hv'
    refine miss ⟨x,y,rfl,rfl,?_⟩
    have full := (pre_plus (R d) i (n-i) x y).mpr ⟨w i,l',r'⟩
    rwa [Nat.add_sub_of_le hi] at full
  · by_contra! h
    exact opp ((chain_realize _ _ _ _).mpr ⟨v,vx,vy,fun i hi => (walk i hi).2 (h i hi)⟩)
  · rw [vx,vy] at low
    rw [wx] at low
    exact low miss


/- The negative tests for a long monochromatic path are needed only on
those pairs which cannot be filled by any common path in the view. -/
set_option maxHeartbeats 1200000 in
lemma valley_fuse {X : Type} {Ss : List (List ℕ)} {k : ℕ}
    (bounds : ∀ S ∈ Ss, ∀ n ∈ S, 1 ≤ n ∧ n ≤ k) (hk : 1 ≤ k)
    (R : Bool → SetRel X X) (s t : X)
    (same : ∀ S ∈ Ss, ∀ d x y, (∃ n ∈ S, x ∈ (R d).preimage^[n] {y}) →
      ∃ n ∈ S, x ∈ (R (!d)).preimage^[n] {y})
    (yes : s ∈ (R true).preimage^[k] {t}) (no : s ∉ (R false).preimage^[k] {t})
    (P B : X → Set ℕ) (sub : ∀ x, B x ⊆ P x) (hs : 0 ∈ P s) (ht : k ∉ B t)
    (forward : ∀ d x y, (x,y) ∈ R d → ∀ i, i < k →
      (i ∈ P x → i+1 ∈ P y) ∧ (i ∈ B x → i+1 ∈ B y))
    (r : X → ℕ) {L : ℕ} (cap : ∀ x, r x ≤ L) (D : Set X) (hd : D.Finite)
    (U : Set (Set X)) (hu : U.Finite)
    (block : ∀ S ∈ Ss, ∀ d n, n ∈ S → 2 ≤ n → ∀ x y,
      (¬ ∃ l ∈ S, x ∈ (R d).preimage^[l] {y}) →
      (¬ ∃ l ∈ S, ∀ i ∈ P x, i+l ≤ k → i+l ∈ B y) →
      ∃ a ∈ U, y ∈ a ∧ ¬ ∃ w : ℕ → X, w 0 = x ∧ w n ∈ a ∧
        (∀ i, i < n → (w i,w (i+1)) ∈ R d) ∧
        (∀ i, i ≤ n → w i ∉ D) ∧
        (∃ i, i < n ∧ (w i,w (i+1)) ∉ R (!d)) ∧
        ∃ i, 0 < i ∧ i < n ∧ r (w i) ≤ r x ∧ r (w i) ≤ r (w n)) :
    ¬ Determines Ss k := by
  classical
  let loc := fun (A : X → Set ℕ) (i : ℕ) => {x | i ∈ A x}
  let W := insert ({t} : Set X)
    (U ∪ (loc P '' Set.Iic k) ∪ (loc B '' Set.Iic k))
  have hw : W.Finite := ((hu.union ((Set.finite_Iic k).image (loc P))).union
    ((Set.finite_Iic k).image (loc B))).insert _
  obtain ⟨Y,hY,f,G,sur,edge,map,lift,more⟩ := valley_filter R k r cap D hd W hw
  let g := Function.surjInv sur
  have fg (z : Y) : f (g z) = z := Function.surjInv_eq sur z
  have test (a : Set X) (ha : a ∈ W) (x : X) : g (f x) ∈ a ↔ x ∈ a := by
    have incl (u v : X) (h : f u = f v) : v ∈ a → u ∈ a :=
      lift true 0 (by omega) u v h a ha
    exact ⟨incl _ _ (fg _).symm,incl _ _ (fg _)⟩
  have ep (x i) (hi : i ≤ k) : i ∈ P (g (f x)) ↔ i ∈ P x :=
    test (loc P i) (Set.mem_insert_of_mem _
      (Or.inl (Or.inr ⟨i,hi,rfl⟩))) x
  have eb (x i) (hi : i ≤ k) : i ∈ B (g (f x)) ↔ i ∈ B x :=
    test (loc B i) (Set.mem_insert_of_mem _ (Or.inr ⟨i,hi,rfl⟩)) x
  refine add_jumps (Ss := Ss) (fun S hS n hn => (bounds S hS n hn).1) hk G (f s) (f t)
    (P ∘ g) (B ∘ g) (fun _ => sub _) ((ep _ _ (by omega)).2 hs)
    (fun h => ht ((eb _ _ le_rfl).1 h)) ?_ (map _ _ _ _ yes) ?_ ?_
  · intro d i j he n hn
    obtain ⟨x,y,rfl,rfl,h⟩ := (edge d i j).1 he
    obtain ⟨hp,hb⟩ := forward d x y h n hn
    exact ⟨fun hx => (ep y _ hn).2 (hp ((ep x _ (by omega)).1 hx)),
      fun hx => (eb y _ hn).2 (hb ((eb x _ (by omega)).1 hx))⟩
  · intro h
    exact no (lift _ _ le_rfl s t h {t} (Set.mem_insert _ _) rfl)
  · rintro S hS d i j ⟨n,hn,hw⟩
    have switch (x y : X) (h : ∃ l ∈ S, x ∈ (R d).preimage^[l] {y}) :
        ∃ l ∈ S, f x ∈ (G (!d)).preimage^[l] {f y} := by
      obtain ⟨l,hl,h'⟩ := same S hS d x y h
      exact ⟨l,hl,map _ _ _ _ h'⟩
    obtain ⟨h1,hk'⟩ := bounds S hS n hn
    by_cases he : n = 1
    · subst n
      obtain ⟨x,y,rfl,rfl,h⟩ := mapped_edge _ _ _ (edge d) hw
      exact Or.inl (switch x y ⟨1,hn,h⟩)
    obtain ⟨x,rfl⟩ := sur i
    obtain ⟨y,rfl⟩ := sur j
    by_cases hv : ∃ l ∈ S, x ∈ (R d).preimage^[l] {y}
    · exact Or.inl (switch _ _ hv)
    by_cases opp : f x ∈ (G (!d)).preimage^[n] {f y}
    · exact Or.inl ⟨n,hn,opp⟩
    by_cases pm : ∃ a b, f a = f x ∧ f b = f y ∧ a ∈ (R d).preimage^[n] {b}
    · obtain ⟨a,b,ha,hb,hw'⟩ := pm
      rw [← ha,← hb]
      exact Or.inl (switch a b ⟨n,hn,hw'⟩)
    right
    by_cases hj : ∃ l ∈ S, ∀ u ∈ P x, u+l ≤ k → u+l ∈ B y
    · obtain ⟨l,hl,hj⟩ := hj
      exact ⟨l,hl,fun u hu hle => (eb y _ hle).2
        (hj u ((ep x _ (by omega)).1 hu) hle)⟩
    obtain ⟨a,ha,hy,hx⟩ := block S hS d n hn (by omega) x y hv hj
    exact (hx (more d n hk' x y hw opp pm
      a (Set.mem_insert_of_mem _ (Or.inl (Or.inl ha))) hy)).elim


/- Only pairs of old vertices, and only views whose longest length
fits between the two boundaries, can require additional tests. -/
set_option maxHeartbeats 1500000 in
lemma valley_middle {X : Type} {Ss : List (List ℕ)} {k p : ℕ}
    (bounds : ∀ S ∈ Ss, ∀ n ∈ S, 1 ≤ n ∧ n ≤ k) (hk : 1 ≤ k) (hp : 2*p ≤ k+1)
    (R : Bool → SetRel X X) (s t : X)
    (r : X → ℕ) {L : ℕ} (cap : ∀ x, r x ≤ L)
    (same : ∀ S ∈ Ss, ∀ x y, (∃ n ∈ S, x ∈ (R true).preimage^[n] {y}) ↔
      (∃ n ∈ S, x ∈ (R false).preimage^[n] {y}))
    (yes : s ∈ (R true).preimage^[k] {t}) (no : s ∉ (R false).preimage^[k] {t}) :
    let M : SetRel X X := R true ∪ R false
    ∀ B : Set X, B.Finite →
    (∀ n x, x ∉ B → s ∈ M.preimage^[n] {x} → p ≤ n) →
    (∀ n y, y ∉ B → y ∈ M.preimage^[n] {t} → p ≤ n) →
    ∀ U : Set (Set X), U.Finite →
    (∀ S ∈ Ss, (∀ l ∈ S, 2*p+l ≤ k) → ∀ d n, n ∈ S → 2 ≤ n → ∀ x y, x ∉ B → y ∉ B →
      (¬ ∃ l ∈ S, x ∈ (R true).preimage^[l] {y}) →
      ∀ i j, p ≤ i → p ≤ j → i+n+j = k →
      s ∈ M.preimage^[i] {x} → y ∈ M.preimage^[j] {t} →
      ∃ a ∈ U, y ∈ a ∧ ¬ ∃ w : ℕ → X, w 0 = x ∧ w n ∈ a ∧
        (∀ i, i < n → (w i,w (i+1)) ∈ R d) ∧
        (∀ i, i ≤ n → w i ∉ B) ∧
        (∃ i, i < n ∧ (w i,w (i+1)) ∉ R (!d)) ∧
        ∃ i, 0 < i ∧ i < n ∧ r (w i) ≤ r x ∧ r (w i) ≤ r (w n)) →
    ¬ Determines Ss k := by
  intro M B hB left right U hu hu'
  let P := fun x => {i | k < i+p ∨ s ∈ M.preimage^[i] {x}}
  let T := fun x => {i | i ∈ P x ∧ x ∉ M.preimage^[k-i] {t}}
  have sp : ∀ x y, (x,y) ∈ M → ∀ i, i ∈ P x → i+1 ∈ P y := by
    rintro x y h i (hi | hi)
    · exact Or.inl (by omega)
    exact Or.inr ((pre_plus M i 1 s y).2 ⟨x,hi,(unroll_one _ 0 _ _).2 ⟨y,h,rfl⟩⟩)
  let miss := fun (a : X × List ℕ) => {z | ¬ ∃ l ∈ a.2, a.1 ∈ (R true).preimage^[l] {z}}
  let late := fun j => {z | j ∉ P z}
  let W := ((U ∪ late '' Set.Iic k) ∪ miss '' (B ×ˢ {S | S ∈ Ss})) ∪ (fun b => {b}) '' B
  have hw : W.Finite := (((hu.union ((Set.finite_Iic k).image late)).union
    ((hB.prod Ss.finite_toSet).image miss))).union (hB.image _)
  have all (S) (hS : S ∈ Ss) (d : Bool) (x y : X) :
      (∃ l ∈ S, x ∈ (R d).preimage^[l] {y}) ↔
      (∃ l ∈ S, x ∈ (R true).preimage^[l] {y}) := by
    cases d
    · exact (same _ hS _ _).symm
    · exact Iff.rfl
  refine valley_fuse bounds hk R s t (fun S hS d x y =>
    ((all S hS d x y).trans (all S hS (!d) x y).symm).mp)
    yes no P T (fun _ _ h => h.1) (Or.inr rfl) ?_ ?_ r cap B hB W hw ?_
  · exact fun h => h.2 (by simp)
  · intro d x y he i hi
    have h : (x,y) ∈ M := by
      cases d
      · exact Or.inr he
      · exact Or.inl he
    refine ⟨sp x y h i,fun hb => ⟨sp x y h i hb.1,?_⟩⟩
    intro hy
    apply hb.2
    rw [show k-i = k-(i+1)+1 by omega]
    exact (unroll_one _ _ _ _).2 ⟨y,h,hy⟩
  · intro S hS d n hn h2 x y hx hj
    have nv := mt (all _ hS d x y).mpr hx
    have hnm : ∀ a, y ∈ a → (∀ z ∈ a, x ∉ (R d).preimage^[n] {z}) →
        a ∈ W → ∃ a ∈ W, y ∈ a ∧ ¬ ∃ w : ℕ → X, w 0 = x ∧ w n ∈ a ∧
        (∀ i, i < n → (w i,w (i+1)) ∈ R d) ∧
        (∀ i, i ≤ n → w i ∉ B) ∧
        (∃ i, i < n ∧ (w i,w (i+1)) ∉ R (!d)) ∧
        ∃ i, 0 < i ∧ i < n ∧ r (w i) ≤ r x ∧ r (w i) ≤ r (w n) := by
      intro a ha hneg hm
      refine ⟨a,hm,ha,?_⟩
      rintro ⟨w,wx,wy,walk,_⟩
      exact hneg _ wy ((chain_realize _ _ _ _).mpr ⟨w,wx,rfl,walk⟩)
    by_cases bx : x ∈ B
    · exact hnm (miss (x,S)) nv (fun z hz h =>
        hz ((all _ hS d _ z).mp ⟨n,hn,h⟩)) (Or.inl (Or.inr ⟨(x,S),⟨bx,hS⟩,rfl⟩))
    by_cases by' : y ∈ B
    · exact hnm {y} rfl (by
        intro z hz path
        rw [show z = y from hz] at path
        exact hx ⟨n,hn,path⟩) (Or.inr ⟨y,by',rfl⟩)
    have small (l) (hl : l ∈ S) : 2*p+l ≤ k := by
      by_contra h
      refine hj ⟨l,hl,?_⟩
      intro i hi hik
      have low : p ≤ i := by
        rcases hi with hi | hi
        · omega
        exact left _ _ bx hi
      exact ⟨Or.inl (by omega),fun h' => by have := right _ _ by' h'; omega⟩
    have bad : ¬ ∀ i ∈ P x, i+n ≤ k → i+n ∈ T y := fun h => hj ⟨n,hn,h⟩
    push Not at bad
    obtain ⟨i,hi,hle,hb⟩ := bad
    by_cases hy : i+n ∈ P y
    · have hh : y ∈ M.preimage^[k-(i+n)] {t} := by
        by_contra h
        exact hb ⟨hy,h⟩
      have high := right _ _ by' hh
      have hi' : s ∈ M.preimage^[i] {x} :=
        Or.resolve_left hi (by omega)
      obtain ⟨a,ha,hy',hx'⟩ := hu' _ hS small d n hn h2 x y bx by' nv i (k-(i+n))
        (left _ _ bx hi') high (by omega) hi' hh
      exact ⟨a,Or.inl (Or.inl (Or.inl ha)),hy',hx'⟩
    · refine hnm {z | i+n ∉ P z} hy ?_ (Or.inl (Or.inl (Or.inr ⟨i+n,hle,rfl⟩)))
      have move (x : X) (m : ℕ) (u v) (a : x ∈ (R d).preimage^[m] {v}) (hu : u ∈ P x) :
          u+m ∈ P v := by
        induction m generalizing x u with
        | zero => exact (show x = v from a) ▸ hu
        | succ m ih =>
          obtain ⟨z,hx,h⟩ := (unroll_one _ _ _ _).1 a
          have h' : (x,z) ∈ M := by
            cases d
            · exact Or.inr hx
            · exact Or.inl hx
          rw [show u+m.succ = u+1+m by omega]
          exact ih _ _ h (sp x z h' _ hu)
      exact fun z hz h => hz (move x n i z h hi)


lemma valley_finite {X : Type} {Ss : List (List ℕ)} {k p : ℕ}
    (bounds : ∀ S ∈ Ss, ∀ n ∈ S, 1 ≤ n ∧ n ≤ k)
    (hp : 1 ≤ p) (hk : 2*p ≤ k+1)
    (lo : ∀ S ∈ Ss, ∀ n ∈ S, n < p → ∀ i ∈ S, i = n)
    (R : Bool → SetRel X X) (s t : X)
    (r : X → ℕ) {L : ℕ} (cap : ∀ x, r x ≤ L) (same : ∀ S ∈ Ss, ∀ x y,
      (∃ n ∈ S, x ∈ (R true).preimage^[n] {y}) ↔
      (∃ n ∈ S, x ∈ (R false).preimage^[n] {y}))
    (yes : s ∈ (R true).preimage^[k] {t}) (no : s ∉ (R false).preimage^[k] {t}) :
    let M : SetRel X X := R true ∪ R false
    let part := fun (S : List ℕ) (x y : X) =>
      ∃ d n i j, ∃ w : ℕ → X, n ∈ S ∧ 2 ≤ n ∧ p ≤ i ∧ p ≤ j ∧ i+n+j = k ∧
          s ∈ M.preimage^[i] {x} ∧ y ∈ M.preimage^[j] {t} ∧ w 0 = x ∧ w n = y ∧
          (∀ l, l < n → (w l,w (l+1)) ∈ R d) ∧
          (∃ l, l < n ∧ (w l,w (l+1)) ∉ R (!d)) ∧
          ∃ l, 0 < l ∧ l < n ∧ r (w l) ≤ r x ∧ r (w l) ≤ r y
    let view := fun (S : List ℕ) (x y : X) => ∃ n ∈ S, x ∈ (R true).preimage^[n] {y}
    (∀ S ∈ Ss, (∀ l ∈ S, 2*p+l ≤ k) →
      ∃ U : Set (Set X), U.Finite ∧ ∀ x y, ¬ view S x y →
        ∃ a ∈ U, y ∈ a ∧ ∀ z ∈ a, ¬ part S x z) → ¬ Determines Ss k := by
  intro M part view ht
  choose! U hu hw using ht
  obtain ⟨Y,G,f,u,v,hf,hg,ff,core,left,right⟩ := port_both hp lo R s t same
  let D := fun S =>
    (fun q : Set X × ℕ => f '' (q.1 ∩ {z | z ∈ M.preimage^[q.2] {t}})) '' (U S ×ˢ Set.Iic k)
  let C := {S | S ∈ Ss ∧ ∀ l ∈ S, 2*p+l ≤ k}
  have hc : C.Finite := Ss.finite_toSet.subset fun _ h => h.1
  have hd (S) (hS : S ∈ C) : (D S).Finite :=
    (((hu S hS.1 hS.2).prod (Set.finite_Iic k))).image _
  have inj : Function.Injective f := fun x y e => (ff true 0 x y).mp e
  let : Nonempty X := ⟨s⟩
  let g := Function.invFun f
  have gf (x) : g (f x) = x := Function.leftInverse_invFun inj x
  refine valley_middle bounds (by omega) hk G u v (r ∘ g) (fun _ => cap _) hg ((core _ k (by omega)).mpr yes)
    (fun h => no ((core _ _ (by omega)).mp h)) (Set.range f)ᶜ hf ?_ ?_
    (⋃ S ∈ C, D S) (hc.biUnion hd) ?_
  · intro n x hx h
    obtain ⟨a,rfl⟩ := not_not.mp (show ¬ ¬ x ∈ Set.range f from hx)
    exact (left n a h).1
  · intro n y hy h
    obtain ⟨b,rfl⟩ := not_not.mp (show ¬ ¬ y ∈ Set.range f from hy)
    exact (right n b h).1
  · intro S hS act d n hn h2 x y hx hy h i j hi hj he sx yt
    obtain ⟨a,rfl⟩ := not_not.mp (show ¬ ¬ x ∈ Set.range f from hx)
    obtain ⟨b,rfl⟩ := not_not.mp (show ¬ ¬ y ∈ Set.range f from hy)
    have neg : ¬ view S a b := by
      rintro ⟨m,hm,path⟩
      exact h ⟨m,hm,(ff _ _ _ _).mpr path⟩
    obtain ⟨w,hw',hb,miss⟩ := hw S hS act a b neg
    let T := w ∩ {z | z ∈ M.preimage^[j] {t}}
    refine ⟨f '' T,?_,⟨b,⟨hb,(right _ _ yt).2⟩,rfl⟩,?_⟩
    · exact Set.mem_iUnion₂.mpr ⟨S,⟨hS,act⟩,⟨(w,j),⟨hw',by change j ≤ k; omega⟩,rfl⟩⟩
    · rintro ⟨q,qa,⟨z,hz,qz⟩,walk,old,⟨m,hm,bad⟩,l,hl,lt,l₁,l₂⟩
      have idq (u) (hu : u ≤ n) : f (g (q u)) = q u := by
        obtain ⟨a,ha⟩ := not_not.mp (show ¬ ¬ q u ∈ Set.range f from old u hu)
        rw [← ha,gf]
      have link (u) (hu : u < n) (c) :
          (g (q u),g (q (u+1))) ∈ R c ↔ (q u,q (u+1)) ∈ G c := by
        have := (ff c 1 (g (q u)) (g (q (u+1)))).symm
        rw [idq u hu.le,idq (u+1) hu] at this
        simpa only [Function.iterate_one,SetRel.mem_preimage,Set.mem_singleton_iff,exists_eq_left] using this
      refine miss z hz.1 ⟨d,n,i,j,g ∘ q,hn,h2,hi,hj,he,(left _ _ sx).2,hz.2,
        ?_,?_,fun u hu => (link u hu d).mpr (walk u hu),
        ⟨m,hm,fun h => bad ((link m hm (!d)).mp h)⟩,l,hl,lt,?_,?_⟩
      · simp only [Function.comp_apply,qa,gf]
      · simp only [Function.comp_apply,← qz,gf]
      · simpa only [Function.comp_apply,gf] using l₁
      · simpa only [Function.comp_apply,← qz,gf] using l₂


/- Eventual divisibility and normalization of all exceptions to
finite transfer. The integer D is computed from the views alone. -/
def H1 : Prop :=
  let sep := fun (F : List (List ℕ)) (k :ℕ) (R : Bool→ SetRel ℕ ℕ) =>
    (∀ S∈F, ∀ x y, (∃ n∈S, x∈(R true).preimage^[n] {y}) ↔
      (∃ n∈S, x∈(R false).preimage^[n] {y})) ∧
    0∈(R true).preimage^[k] {1} ∧ 0 ∉ (R false).preimage^[k] {1}
  let one := fun (F : List (List ℕ)) c => ∃ S∈F, c∈S ∧ ∀ n∈S, n=c
  ∃ D : List (List ℕ)→ ℕ, Primrec D ∧
  ∀ F, (∀ S∈F, ∀ n∈S, 1≤n) →
    (D F = 0 ↔ ¬ ∃ c, one F c) ∧
    ∀ k, 1≤k →
    (Determines F k→ D F ∣ k) ∧
    (∀ c m :ℕ, one F c→ (∀ S∈F, ∀ n∈S, n ≤ m) →
      8*m*((2*c+1)*(32*c*m+2))+2*c ≤ k →
      (D F ∣ k ↔ Determines F k) ∧
      (D F ∣ k→ ¬ ∃ R, sep F k R) ∧
      (¬ D F ∣ k→ ∃ N≤2*(k+1), ∃ E G : Fin N→ Fin N→ Prop, ∃ x y,
        (∀ S∈F, ∀ u v, query E S u v ↔ query G S u v) ∧
        Walk E k x y ∧ ¬ Walk G k x y)) ∧
    (Determines F k→ (∃ R, sep F k R) →
      ∃ T : List (List ℕ), T ⊆ F ∧ Determines T k ∧ ∃ p :ℕ,
    1≤p ∧
    6≤k ∧
    (∀ S∈T,∀ a∈S, 1≤a ∧ a<k ∧ ((∀ b∈S, b=a) ∨ (p≤a ∧ a+p≤k))) ∧
    (∃ S∈T, p∈S ∧ ∃ a∈S, a≠p) ∧
    (∃ S∈T, (∀ a∈S, 2*p+a≤k) ∧ ∃ a∈S, 2≤a) ∧
    (∃ c, one T c) ∧
    (∃ g :ℕ→ Bool, g 0 ≠ g k ∧ ∀ c, one T c→ ∀ i, i+c≤k→ g i=g (i+c)) ∧
    (¬ ∀ a, 1≤a→ a≤2→ ∃ S∈T, a∈S ∧ a+1∈S ∧ ∀ n∈S, n=a ∨ n=a+1) ∧
    (one T 2 →
      let B := fun i j => ∃ U∈T, ∃ a∈U, ∃ b∈U, (∀ n∈U, n=a ∨ n=b) ∧
        ∃ l, l%2=0 ∧ i=a+l ∧ j=b+l
      let I := fun i :ℕ => i%2=1 ∧ i+2≤k
      k%2=1 ∧
      (¬ ∀ S∈T,∀ l∈S, l%2=1→ 2*l+1≤k→ ∃ r∈S, r%2=0 ∧ B l r) ∧
      ¬ ∀ P :ℕ→ Prop, (∃ i, I i ∧ P i) →
        (∀ i j, I i→ I j→ B i j ∧ B (k-1-i) (k-1-j)→ P i→ P j) →
        ∀ i, I i→ P i) ∧
    (∀ h, one T h→ (∃ S∈T, 1∈S ∧ ∀ n∈S, n=1 ∨ n=1+h) →
      ∃ S∈T, ∃ n∈S, (∀ m∈S, m%(2*h)≠(n+h)%(2*h)) ∧
        ∃ m∈S, k+3<4*h+m ∨ n%h≠m%h) ∧
    (∀ h d :ℕ, 0<h→ d∣h →
      (∀ S∈T,∀ n∈S, (∀ m∈S, m%(2*h)≠(n+h)%(2*h))→ d∣n)→ d∣k) ∧
    (∃ R, sep T k R ∧
      (∀ w : List Bool, k<w.length→ ∀ x y, x∈w.foldr (fun d a => (R d).preimage a) {y}) ∧
      ∀ d n, 1≤n→ n<k→ 0∈(R d).preimage^[n] {1}))

/- In the residual range, find finitely many tests separating
only the indicated internal paths from missing view entries.
The new pair of graphs and the bounded rank may both be chosen. -/
def H2 : Prop :=
  let sep := fun (F : List (List ℕ)) (k :ℕ) (R : Bool→ SetRel ℕ ℕ) =>
    (∀ S∈F, ∀ x y, (∃ n∈S, x∈(R true).preimage^[n] {y}) ↔
      (∃ n∈S, x∈(R false).preimage^[n] {y})) ∧
    0∈(R true).preimage^[k] {1} ∧ 0 ∉ (R false).preimage^[k] {1}
  let one := fun (F : List (List ℕ)) c => ∃ S∈F, c∈S ∧ ∀ n∈S, n=c
  ∀ (T : List (List ℕ)) (k p :ℕ),
    1≤p →
    6≤k →
    (∀ S∈T,∀ a∈S, 1≤a∧a<k∧((∀ b∈S, b=a) ∨ (p≤a∧a+p≤k))) →
    (∃ S∈T, p∈S∧∃ a∈S, a≠p) →
    (∃ S∈T, (∀ a∈S, 2*p+a≤k)∧∃ a∈S, 2≤a) →
    (∃ c, one T c) →
    (∃ g :ℕ→ Bool, g 0 ≠ g k∧∀ c, one T c→ ∀ i, i+c≤k→ g i=g (i+c)) →
    (¬ ∀ a, 1≤a→ a≤2→ ∃ S∈T, a∈S∧a+1∈S∧∀ n∈S, n=a ∨ n=a+1) →
    (one T 2 →
      let B := fun i j => ∃ U∈T,∃ a∈U,∃ b∈U, (∀ n∈U, n=a ∨ n=b) ∧
        ∃ l, l%2=0∧i=a+l∧j=b+l
      let I := fun i :ℕ => i%2=1∧i+2≤k
      k%2=1 ∧
      (¬ ∀ S∈T,∀ l∈S, l%2=1→ 2*l+1≤k→ ∃ r∈S, r%2=0∧B l r) ∧
      ¬ ∀ P :ℕ→ Prop, (∃ i, I i∧P i) →
        (∀ i j, I i→ I j→ B i j∧B (k-1-i) (k-1-j)→ P i→ P j) →
        ∀ i, I i→ P i) →
    (∀ h, one T h→ (∃ S∈T, 1∈S∧∀ n∈S, n=1 ∨ n=1+h) →
      ∃ S∈T,∃ n∈S, (∀ m∈S, m%(2*h)≠(n+h)%(2*h)) ∧
        ∃ m∈S, k+3<4*h+m ∨ n%h≠m%h) →
    (∀ h d :ℕ, 0<h→ d∣h →
      (∀ S∈T,∀ n∈S, (∀ m∈S, m%(2*h)≠(n+h)%(2*h))→ d∣n)→ d∣k) →
    (∀ c m :ℕ, one T c→ (∀ S∈T,∀ n∈S, n ≤ m) →
      k<8*m*((2*c+1)*(32*c*m+2))+2*c) →
    (∃ R, sep T k R ∧
      (∀ w : List Bool, k<w.length→ ∀ x y, x∈w.foldr (fun d a => (R d).preimage a) {y}) ∧
      ∀ d n, 1≤n→ n<k→ 0∈(R d).preimage^[n] {1}) →
    ∃ R, ∃ r :ℕ→ ℕ, ∃ L :ℕ, sep T k R ∧ (∀ x :ℕ, r x ≤ L) ∧
    let M := R true ∪ R false
    ∀ S∈T, (∀ n∈S, 2*p+n≤k) →
      ∃ U : Set (Set ℕ), U.Finite ∧ ∀ x y,
      (¬ ∃ a∈S, x∈(R true).preimage^[a] {y}) →
      ∃ A∈U, y∈A ∧ ∀ z∈A, ¬ ∃ d n i j, ∃ w :ℕ→ ℕ,
        n∈S ∧ 2≤n ∧ p ≤ i ∧ p ≤ j ∧ i+n+j=k ∧
        0∈M.preimage^[i] {x} ∧ z∈M.preimage^[j] {1} ∧ w 0=x ∧ w n=z ∧
        (∀ l, l<n→ (w l,w (l+1))∈R d) ∧
        (∃ l, l<n ∧ (w l,w (l+1)) ∉ R (!d)) ∧
        ∃ l, 0<l ∧ l<n ∧ r (w l) ≤ r x ∧ r (w l) ≤ r z

theorem main : H1 → H2 → type_of% @OMA.S_path_query_determinacy_union_views.main := by
  rintro ⟨D,_,norm⟩ h₂
  apply whole_transfer
  intro F k pos hk sep witness det
  obtain ⟨T,sub,hd,p,hp,six,size,least,active,one,cut,adj,square,pair,shift,dense⟩ :=
    ((norm F pos).2 k hk).2.2 det witness
  have bd (S) (hS : S ∈ T) (n) (hn : n∈S) : 1 ≤ n ∧ n ≤ k :=
    ⟨pos _ (sub hS) _ hn,(size _ hS _ hn).2.1.le⟩
  have cap : 2*p ≤ k+1 := by
    obtain ⟨S,hS,h,n,hn,_⟩ := active
    have := h n hn
    omega
  have lo (S) (hS : S ∈ T) (n) (hn : n∈S) (lt : n < p) : ∀ b∈S, b=n :=
    (size _ hS _ hn).2.2.resolve_right fun e => lt.not_ge e.1
  obtain ⟨div,long,_⟩ := (norm T (fun S hS => pos _ (sub hS))).2 k hk
  have bound (c m) (hc : ∃ S∈T, c∈S ∧ ∀ n∈S, n=c)
      (hm : ∀ S∈T, ∀ n∈S, n ≤ m) : k < 8*m*((2*c+1)*(32*c*m+2))+2*c := by
    by_contra! big
    obtain ⟨R,hs,_⟩ := dense
    exact (long c m hc hm big).2.1 (div hd) ⟨R,hs⟩
  obtain ⟨R,r,L,⟨hv,ht,hf⟩,capR,tests⟩ :=
    h₂ T k p hp six size least active one cut adj square pair shift bound dense
  exact valley_finite bd hp cap lo R 0 1 r capR hv ht hf tests hd

end OMA.R_path_query_determinacy_union_views_R1
