import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H2_R1

-- Step Erdos64.erdos_64.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos64.erdos_64.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H2.R1
-- Credit: @huurou

-- Source: https://www.erdosproblems.com/64
-- Credit: @PythonProgrammer77
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b851ce096a904f6508d2352aac9416fde525d448/proofs/Erdos64.erdos_64.R1.H1.R1.H1.R2.H2.R1.H1.R1.H1.R1.H2.R1.H1.lean
open SimpleGraph Finset
namespace CubicCycles

private abbrev Edges := List (ℕ × ℕ)
private def link (e : Edges) (i j : ℕ) : Bool :=
  decide ((i,j) ∈ e ∨ (j,i) ∈ e)

private def near (n : ℕ) (e : Edges) (i : ℕ) : Finset ℕ :=
  (range n).filter (fun j => link e i j)

-- A leaf exhibits a small forbidden cycle. An internal node chooses a
-- vertex of degree below three in the edges recorded so far.
private inductive Cert where
  | loop (xs : List ℕ)
  | grow (i : ℕ) (child : ℕ → Cert)

private def cycleCheck (n : ℕ) (e : Edges) (xs : List ℕ) : Bool :=
  decide (xs.Nodup ∧ (∀ x ∈ xs, x < n) ∧
    ((xs.length = 4 ∧ 0 ∉ xs) ∨
      ((xs.length = 3 ∨ xs.length = 6 ∨ xs.length = 7) ∧ 0 ∈ xs)) ∧
    ∀ a b : Fin xs.length, ((a-b).val = 1 ∨ (b-a).val = 1) →
      link e (xs.get a) (xs.get b) = true)

private def check : Cert → ℕ → Edges → Bool
  | .loop xs, n, e => cycleCheck n e xs
  | .grow i child, n, e =>
    decide (i < n ∧ (near n e i).card < 3) &&
    (List.range (n+1)).all (fun j =>
      if j < 10 ∧ j ≠ i ∧ link e i j = false ∧ (near n e j).card < 3
      then check (child j) (max n (j+1)) ((i,j)::e)
      else true)

variable {V : Type} {G : SimpleGraph V} {r : V} {n : ℕ} {e : Edges} {f : ℕ → V}

-- Vertices 0,...,n-1 are named injectively. Unrecorded edges are unrestricted.
private structure Fits (G : SimpleGraph V) (r : V) (f : ℕ → V) (n : ℕ) (e : Edges) : Prop where
  root : f 0 = r
  pos : 0 < n
  inj : ∀ i < n, ∀ j < n, f i = f j → i = j
  edge : ∀ i j, (i,j) ∈ e → i < n ∧ j < n ∧ G.Adj (f i) (f j)

private theorem Fits.adj (h : Fits G r f n e) {i j : ℕ} (a : link e i j = true) :
    i < n ∧ j < n ∧ G.Adj (f i) (f j) := by
  rcases of_decide_eq_true a with m|m
  · exact h.edge i j m
  obtain ⟨u,v,w⟩ := h.edge j i m
  exact ⟨v,u,w.symm⟩

private theorem from_cycle (h : Fits G r f n e)
    (h36 : ∀ m, m = 3 ∨ m = 6 → ∀ c : (cycleGraph m).Copy G, r ∉ Set.range c)
    (h4 : ∀ c : (cycleGraph 4).Copy G, r ∈ Set.range c)
    {xs : List ℕ} (ok : cycleCheck n e xs = true) :
    ∃ c : (cycleGraph 7).Copy G, r ∈ Set.range c := by
  unfold cycleCheck at ok
  obtain ⟨nd, bound, pat, edges⟩ := of_decide_eq_true ok
  have b (a : Fin xs.length) := bound (xs.get a) (List.get_mem xs a)
  let c : (cycleGraph xs.length).Copy G :=
    ⟨⟨fun i => f (xs.get i), fun {i j} a =>
        (h.adj (edges i j (cycleGraph_adj'.mp a))).2.2⟩,
      fun {i j} a => nd.get_inj_iff.mp (h.inj _ (b i) _ (b j) a)⟩
  have hr : r ∈ Set.range c ↔ 0 ∈ xs := by
    rw [List.mem_iff_get]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨i,h.inj _ (b i) 0 h.pos (hi.trans h.root.symm)⟩
    · rintro ⟨i,hi⟩
      exact ⟨i, (congrArg f hi).trans h.root⟩
  rcases pat with ⟨hlen,hz⟩ | ⟨hlen,hz⟩
  · have t : ∀ c : (cycleGraph xs.length).Copy G, r ∈ Set.range c := by rw [hlen]; exact h4
    exact (hz (hr.mp (t c))).elim
  · have t : ∃ c : (cycleGraph xs.length).Copy G, r ∈ Set.range c := ⟨c,hr.mpr hz⟩
    rcases hlen with h3|h6|h7
    · exact (h36 _ (.inl h3) c (hr.mpr hz)).elim
    · exact (h36 _ (.inr h6) c (hr.mpr hz)).elim
    · rwa [h7] at t

variable [Fintype V] [DecidableRel G.Adj]

-- An actual edge not yet recorded means that its endpoint has at most
-- two recorded neighbours. This accounts for every pruned choice.
private theorem spare (h : Fits G r f n e) (deg : ∀ v, G.degree v = 3)
    (i : ℕ) (x : V) (ax : G.Adj (f i) x)
    (miss : ∀ j ∈ near n e i, f j ≠ x) : (near n e i).card < 3 := by
  classical
  have sub : (near n e i).image f ⊆ G.neighborFinset (f i) := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact (G.mem_neighborFinset _ _).mpr (h.adj (mem_filter.mp hj).2).2.2
  have out : x ∉ (near n e i).image f := by
    rintro hx
    obtain ⟨j,hj,hx⟩ := mem_image.mp hx
    exact miss j hj hx
  have t := Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).mpr
    ⟨x,(G.mem_neighborFinset _ _).mpr ax,out⟩)
  have inj : Set.InjOn f (near n e i) := fun a ha b hb =>
    h.inj _ (mem_range.mp (mem_filter.mp ha).1) _ (mem_range.mp (mem_filter.mp hb).1)
  rwa [card_image_of_injOn inj, G.card_neighborFinset_eq_degree, deg] at t

private theorem grow_step (h : Fits G r f n e) (size : Fintype.card V ≤ 10)
    (deg : ∀ v, G.degree v = 3) (i : ℕ) (hi : i < n) (small : (near n e i).card < 3) :
    ∃ j ∈ List.range (n+1), (j < 10 ∧ j ≠ i ∧ link e i j = false ∧
      (near n e j).card < 3) ∧ ∃ f' : ℕ → V, Fits G r f' (max n (j+1)) ((i,j)::e) := by
  classical
  have lt : ((near n e i).image f).card < (G.neighborFinset (f i)).card := by
    rw [G.card_neighborFinset_eq_degree, deg]
    exact lt_of_le_of_lt card_image_le small
  obtain ⟨x,hx,miss⟩ := exists_mem_notMem_of_card_lt_card lt
  have ax := (G.mem_neighborFinset _ _).mp hx
  have hn : n ≤ 10 := by
    have t := Fintype.card_le_of_injective (fun a : Fin n => f a)
      (fun a b h' => Fin.ext (h.inj _ a.isLt _ b.isLt h'))
    rw [Fintype.card_fin] at t
    omega
  by_cases old : ∃ j < n, f j = x
  · obtain ⟨j,hj,rfl⟩ := old
    have absent : link e i j = false := by
      by_contra! a
      exact miss (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,by simpa using a⟩,rfl⟩)
    have room : (near n e j).card < 3 := by
      apply spare h deg j (f i) ax.symm
      intro u hu he
      have ue := h.inj _ (mem_range.mp (mem_filter.mp hu).1) i hi he
      subst u
      have z := (mem_filter.mp hu).2
      simp [link, or_comm] at absent z
      tauto
    refine ⟨j, List.mem_range.mpr (by omega), ⟨by omega, ?_, absent, room⟩, f, ?_⟩
    · exact fun e => ax.ne (congrArg f e.symm)
    rw [max_eq_left hj]
    refine ⟨h.root, h.pos, h.inj, ?_⟩
    intro a b hab
    rcases List.mem_cons.mp hab with e|e
    · cases e
      exact ⟨hi,hj,ax⟩
    · exact h.edge a b e
  · push Not at old
    let g : ℕ → V := fun u => if u = n then x else f u
    have prev (a : ℕ) (ha : a < n) : g a = f a := if_neg (by omega)
    have fresh : g n = x := if_pos rfl
    have inj : ∀ a < n+1, ∀ b < n+1, g a = g b → a = b := by
      intro a ha b hb eq
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ha) with rfl|ha'
      · by_cases e : b = a
        · exact e.symm
        rw [fresh, prev b (by omega)] at eq
        exact (old b (by omega) eq.symm).elim
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hb) with rfl|hb'
      · rw [fresh, prev a ha'] at eq
        exact (old a ha' eq).elim
      rw [prev a ha',prev b hb'] at eq
      exact h.inj a ha' b hb' eq
    have hn' : n < 10 := by
      have t := Fintype.card_le_of_injective (fun a : Fin (n+1) => g a)
        (fun a b h' => Fin.ext (inj _ a.isLt _ b.isLt h'))
      rw [Fintype.card_fin] at t
      omega
    have absent : link e i n = false := by
      cases a : link e i n with
      | false => rfl
      | true => exact (Nat.lt_irrefl n (h.adj a).2.1).elim
    have emp : near n e n = ∅ := by
      apply eq_empty_of_forall_notMem
      intro a ha
      exact Nat.lt_irrefl n (h.adj (mem_filter.mp ha).2).1
    refine ⟨n, List.mem_range.mpr (by omega),
      ⟨hn', by omega, absent, by rw [emp]; decide⟩, g, ?_⟩
    rw [max_eq_right (by omega : n ≤ n+1)]
    refine ⟨(prev _ h.pos).trans h.root, by omega, inj, ?_⟩
    intro a b hab
    rcases List.mem_cons.mp hab with e|e
    · cases e
      exact ⟨by omega, by omega, by rwa [prev i hi, fresh]⟩
    · obtain ⟨ha,hb,ab⟩ := h.edge a b e
      exact ⟨by omega, by omega, by rwa [prev a ha,prev b hb]⟩

private theorem sound (size : Fintype.card V ≤ 10) (deg : ∀ v, G.degree v = 3)
    (h36 : ∀ m, m = 3 ∨ m = 6 → ∀ c : (cycleGraph m).Copy G, r ∉ Set.range c)
    (h4 : ∀ c : (cycleGraph 4).Copy G, r ∈ Set.range c)
    (tree : Cert) (ok : check tree n e = true) (h : Fits G r f n e) :
    ∃ c : (cycleGraph 7).Copy G, r ∈ Set.range c := by
  induction tree generalizing n e f with
  | loop xs => exact from_cycle h h36 h4 ok
  | grow i child ih =>
    rw [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
    obtain ⟨j,hj,go,g,hg⟩ := grow_step h size deg i ok.1.1 ok.1.2
    have z := ok.2 j hj
    rw [if_pos go] at z
    exact ih j z hg

-- Certificate for the search from one named vertex. The generated tree
-- fills the first vertex with fewer than three recorded neighbours.
-- Each leaf records the vertices of its cycle in cyclic order.
-- Identical subtrees share a definition, starting from the leaves.
private def tree1 : Cert := .grow 6 (fun j =>
  if j = 7 then .loop [0, 1, 4, 2, 6, 7, 3] else
  if j = 8 then .loop [0, 1, 5, 8, 6, 2] else
  .loop [0, 1, 5, 9, 6, 2])
private def tree2 : Cert := .grow 5 (fun j =>
  if j = 6 then .loop [0, 1, 5, 6, 2, 4, 3] else
  if j = 7 then .loop [0, 1, 5, 7, 3, 4, 2] else
  tree1)
private def tree3 : Cert := .grow 5 (fun j =>
  if j = 6 then .loop [0, 1, 5, 6, 2, 4, 3] else
  if j = 7 then .loop [0, 1, 5, 7, 3, 4, 2] else
  tree2)
private def tree4 : Cert := .grow 3 (fun j =>
  if j = 5 then .loop [0, 1, 5, 3, 4, 2] else
  if j = 6 then .loop [0, 1, 4, 2, 6, 3] else
  tree3)
private def tree5 : Cert := .grow 6 (fun j =>
  if j = 7 then .loop [0, 1, 4, 2, 6, 7, 3] else
  if j = 8 then .loop [0, 1, 4, 2, 6, 8, 3] else
  .loop [0, 1, 4, 5, 9, 6, 2])
private def tree6 : Cert := .grow 5 (fun j =>
  if j = 6 then .loop [0, 1, 4, 5, 6, 2] else
  if j = 7 then .loop [0, 1, 4, 5, 7, 3] else
  if j = 8 then .loop [0, 1, 4, 5, 8, 3] else
  tree5)
private def tree7 : Cert := .grow 5 (fun j =>
  if j = 6 then .loop [0, 1, 5, 6, 4, 2] else
  if j = 7 then .loop [0, 2, 4, 1, 5, 7, 3] else
  .loop [0, 2, 4, 1, 5, 8, 3])
private def tree8 : Cert := .grow 5 (fun j =>
  if j = 6 then .loop [0, 1, 5, 6, 4, 2] else
  if j = 7 then .loop [0, 2, 4, 1, 5, 7, 3] else
  if j = 8 then .loop [0, 2, 4, 1, 5, 8, 3] else
  tree7)
private def tree9 : Cert := .grow 6 (fun j =>
  if j = 7 then .loop [0, 1, 4, 2, 6, 7, 3] else
  if j = 8 then .loop [0, 1, 4, 2, 6, 8, 3] else
  .loop [0, 1, 5, 9, 6, 2])
private def tree10 : Cert := .grow 5 (fun j =>
  if j = 7 then .loop [0, 1, 4, 7, 5, 6, 2] else
  if j = 8 then .loop [0, 2, 4, 1, 5, 8, 3] else
  tree9)
private def tree11 : Cert := .grow 5 (fun j =>
  if j = 6 then tree9 else
  if j = 7 then .loop [0, 1, 5, 7, 4, 2] else
  .loop [0, 2, 4, 1, 5, 8, 3])
private def tree12 : Cert := .grow 5 (fun j =>
  if j = 6 then tree10 else
  if j = 7 then .loop [0, 1, 5, 7, 4, 2] else
  if j = 8 then .loop [0, 2, 4, 1, 5, 8, 3] else
  tree11)
private def tree13 : Cert := .grow 5 (fun j =>
  if j = 7 then .loop [0, 2, 4, 1, 5, 7, 3] else
  if j = 8 then .loop [0, 1, 4, 8, 5, 6, 2] else
  tree9)
private def tree14 : Cert := .grow 5 (fun j =>
  if j = 6 then tree9 else
  if j = 7 then .loop [0, 2, 4, 1, 5, 7, 3] else
  .loop [0, 1, 5, 8, 4, 2])
private def tree15 : Cert := .grow 5 (fun j =>
  if j = 6 then tree13 else
  if j = 7 then .loop [0, 2, 4, 1, 5, 7, 3] else
  if j = 8 then .loop [0, 1, 5, 8, 4, 2] else
  tree14)
private def tree16 : Cert := .grow 5 (fun j =>
  if j = 7 then .loop [0, 2, 4, 1, 5, 7, 3] else
  if j = 8 then .loop [0, 2, 4, 1, 5, 8, 3] else
  .loop [0, 1, 4, 9, 5, 6, 2])
private def tree17 : Cert := .grow 5 (fun j =>
  if j = 6 then tree16 else
  if j = 7 then .loop [0, 2, 4, 1, 5, 7, 3] else
  if j = 8 then .loop [0, 2, 4, 1, 5, 8, 3] else
  .loop [0, 1, 5, 9, 4, 2])
private def tree18 : Cert := .grow 4 (fun j =>
  if j = 5 then tree6 else
  if j = 6 then tree8 else
  if j = 7 then tree12 else
  if j = 8 then tree15 else
  tree17)
private def tree19 : Cert := .grow 3 (fun j =>
  if j = 4 then tree3 else
  if j = 5 then .loop [0, 2, 4, 1, 5, 3] else
  if j = 6 then .loop [0, 1, 4, 2, 6, 3] else
  tree18)
private def tree20 : Cert := .grow 3 (fun j =>
  if j = 4 then tree4 else
  if j = 5 then .loop [0, 2, 4, 1, 5, 3] else
  if j = 6 then .loop [0, 1, 4, 2, 6, 3] else
  tree19)
private def tree21 : Cert := .grow 2 (fun j =>
  if j = 3 then .loop [0, 2, 3] else
  if j = 5 then .loop [1, 4, 2, 5] else
  tree20)
private def tree22 : Cert := .grow 6 (fun j =>
  if j = 7 then .loop [0, 1, 5, 2, 6, 7, 3] else
  if j = 8 then .loop [0, 1, 4, 8, 6, 2] else
  .loop [0, 1, 4, 9, 6, 2])
private def tree23 : Cert := .grow 4 (fun j =>
  if j = 6 then .loop [0, 1, 4, 6, 2, 5, 3] else
  if j = 7 then .loop [0, 1, 4, 7, 3, 5, 2] else
  tree22)
private def tree24 : Cert := .grow 4 (fun j =>
  if j = 6 then .loop [0, 1, 4, 6, 2, 5, 3] else
  if j = 7 then .loop [0, 1, 4, 7, 3, 5, 2] else
  tree23)
private def tree25 : Cert := .grow 3 (fun j =>
  if j = 4 then .loop [0, 1, 4, 3, 5, 2] else
  if j = 6 then .loop [0, 1, 5, 2, 6, 3] else
  tree24)
private def tree26 : Cert := .grow 6 (fun j =>
  if j = 7 then .loop [0, 1, 5, 2, 6, 7, 3] else
  if j = 8 then .loop [0, 1, 5, 2, 6, 8, 3] else
  .loop [0, 1, 4, 9, 6, 2])
private def tree27 : Cert := .grow 4 (fun j =>
  if j = 6 then .loop [0, 1, 5, 4, 6, 2] else
  if j = 7 then .loop [0, 1, 5, 4, 7, 3] else
  if j = 8 then .loop [0, 1, 5, 4, 8, 3] else
  tree26)
private def tree28 : Cert := .grow 6 (fun j =>
  if j = 7 then .loop [0, 1, 4, 6, 7, 3] else
  if j = 8 then .loop [0, 1, 4, 6, 8, 3] else
  .loop [0, 1, 4, 9, 6, 2])
private def tree29 : Cert := .grow 5 (fun j =>
  if j = 6 then .loop [0, 1, 4, 6, 5, 2] else
  if j = 7 then tree28 else
  if j = 8 then tree28 else
  .loop [0, 1, 4, 9, 5, 2])
private def tree30 : Cert := .grow 4 (fun j =>
  if j = 5 then .loop [0, 1, 5, 4, 6, 2] else
  if j = 7 then .loop [0, 2, 5, 1, 4, 7, 3] else
  if j = 8 then .loop [0, 2, 5, 1, 4, 8, 3] else
  tree29)
private def tree31 : Cert := .grow 4 (fun j =>
  if j = 5 then tree26 else
  if j = 6 then tree29 else
  if j = 7 then .loop [0, 2, 5, 1, 4, 7, 3] else
  .loop [0, 2, 5, 1, 4, 8, 3])
private def tree32 : Cert := .grow 4 (fun j =>
  if j = 5 then tree27 else
  if j = 6 then tree30 else
  if j = 7 then .loop [0, 2, 5, 1, 4, 7, 3] else
  if j = 8 then .loop [0, 2, 5, 1, 4, 8, 3] else
  tree31)
private def tree33 : Cert := .grow 3 (fun j =>
  if j = 4 then .loop [0, 2, 5, 1, 4, 3] else
  if j = 5 then tree24 else
  if j = 6 then .loop [0, 1, 5, 2, 6, 3] else
  tree32)
private def tree34 : Cert := .grow 3 (fun j =>
  if j = 4 then .loop [0, 2, 5, 1, 4, 3] else
  if j = 5 then tree25 else
  if j = 6 then .loop [0, 1, 5, 2, 6, 3] else
  tree33)
private def tree35 : Cert := .grow 2 (fun j =>
  if j = 3 then .loop [0, 2, 3] else
  if j = 4 then .loop [1, 4, 2, 5] else
  tree34)
private def tree36 : Cert := .grow 6 (fun j =>
  if j = 8 then .loop [0, 1, 4, 3, 8, 6, 2] else
  .loop [0, 1, 4, 5, 9, 6, 2])
private def tree37 : Cert := .grow 6 (fun j =>
  if j = 7 then tree36 else
  if j = 8 then .loop [0, 1, 4, 3, 8, 6, 2] else
  .loop [0, 1, 4, 5, 9, 6, 2])
private def tree38 : Cert := .grow 5 (fun j =>
  if j = 6 then .loop [0, 1, 4, 5, 6, 2] else
  if j = 7 then .loop [0, 1, 4, 5, 7, 2] else
  if j = 8 then .loop [0, 1, 4, 5, 8, 3] else
  tree37)
private def tree39 : Cert := .grow 6 (fun j =>
  if j = 7 then .loop [0, 1, 4, 6, 7, 2] else
  if j = 8 then .loop [0, 1, 4, 3, 8, 6, 2] else
  .loop [0, 1, 5, 9, 6, 2])
private def tree40 : Cert := .grow 5 (fun j =>
  if j = 6 then .loop [0, 1, 4, 6, 5, 8, 3] else
  if j = 7 then .loop [0, 2, 7, 5, 1, 4, 3] else
  tree39)
private def tree41 : Cert := .grow 5 (fun j =>
  if j = 6 then .loop [0, 1, 5, 6, 4, 3] else
  if j = 7 then .loop [0, 2, 7, 5, 1, 4, 3] else
  tree39)
private def tree42 : Cert := .grow 5 (fun j =>
  if j = 6 then .loop [0, 1, 5, 6, 4, 3] else
  if j = 7 then .loop [0, 2, 7, 5, 1, 4, 3] else
  if j = 8 then tree40 else
  tree41)
private def tree43 : Cert := .grow 6 (fun j =>
  if j = 7 then .loop [0, 1, 4, 7, 6, 2] else
  if j = 8 then .loop [0, 1, 4, 3, 8, 6, 2] else
  .loop [0, 1, 5, 9, 6, 2])
private def tree44 : Cert := .grow 5 (fun j =>
  if j = 6 then .loop [0, 2, 6, 5, 1, 4, 3] else
  if j = 7 then .loop [0, 1, 4, 7, 5, 8, 3] else
  tree43)
private def tree45 : Cert := .grow 5 (fun j =>
  if j = 6 then .loop [0, 2, 6, 5, 1, 4, 3] else
  if j = 7 then .loop [0, 1, 5, 7, 4, 3] else
  tree43)
private def tree46 : Cert := .grow 5 (fun j =>
  if j = 6 then .loop [0, 2, 6, 5, 1, 4, 3] else
  if j = 7 then .loop [0, 1, 5, 7, 4, 3] else
  if j = 8 then tree44 else
  tree45)
private def tree47 : Cert := .grow 5 (fun j =>
  if j = 6 then .loop [0, 2, 6, 5, 1, 4, 3] else
  if j = 7 then .loop [0, 2, 7, 5, 1, 4, 3] else
  .loop [0, 1, 5, 8, 4, 3])
private def tree48 : Cert := .grow 5 (fun j =>
  if j = 6 then .loop [0, 2, 6, 5, 1, 4, 3] else
  if j = 7 then .loop [0, 2, 7, 5, 1, 4, 3] else
  if j = 8 then .loop [0, 1, 5, 8, 4, 3] else
  tree47)
private def tree49 : Cert := .grow 5 (fun j =>
  if j = 6 then .loop [0, 2, 6, 5, 1, 4, 3] else
  if j = 7 then .loop [0, 2, 7, 5, 1, 4, 3] else
  .loop [0, 1, 4, 9, 5, 8, 3])
private def tree50 : Cert := .grow 5 (fun j =>
  if j = 6 then .loop [0, 2, 6, 5, 1, 4, 3] else
  if j = 7 then .loop [0, 2, 7, 5, 1, 4, 3] else
  if j = 8 then tree49 else
  .loop [0, 1, 5, 9, 4, 3])
private def tree51 : Cert := .grow 4 (fun j =>
  if j = 5 then tree38 else
  if j = 6 then tree42 else
  if j = 7 then tree46 else
  if j = 8 then tree48 else
  tree50)
private def tree52 : Cert := .grow 3 (fun j =>
  if j = 5 then .loop [1, 4, 3, 5] else
  if j = 6 then .loop [0, 1, 4, 3, 6, 2] else
  if j = 7 then .loop [0, 1, 4, 3, 7, 2] else
  tree51)
private def tree53 : Cert := .grow 6 (fun j =>
  if j = 8 then .loop [0, 1, 5, 3, 8, 6, 2] else
  .loop [0, 1, 4, 9, 6, 2])
private def tree54 : Cert := .grow 6 (fun j =>
  if j = 7 then tree53 else
  if j = 8 then .loop [0, 1, 5, 3, 8, 6, 2] else
  .loop [0, 1, 4, 9, 6, 2])
private def tree55 : Cert := .grow 4 (fun j =>
  if j = 6 then .loop [0, 1, 5, 4, 6, 2] else
  if j = 7 then .loop [0, 1, 5, 4, 7, 2] else
  if j = 8 then .loop [0, 1, 5, 4, 8, 3] else
  tree54)
private def tree56 : Cert := .grow 6 (fun j =>
  if j = 7 then .loop [0, 1, 5, 6, 7, 2] else
  if j = 8 then .loop [0, 1, 4, 8, 6, 2] else
  .loop [0, 1, 4, 9, 6, 2])
private def tree57 : Cert := .grow 6 (fun j =>
  if j = 7 then .loop [0, 1, 5, 7, 6, 2] else
  if j = 8 then .loop [0, 1, 4, 8, 6, 2] else
  .loop [0, 1, 4, 9, 6, 2])
private def tree58 : Cert := .grow 5 (fun j =>
  if j = 6 then tree56 else
  if j = 7 then tree57 else
  if j = 8 then .loop [0, 1, 4, 8, 5, 3] else
  .loop [0, 1, 4, 9, 5, 3])
private def tree59 : Cert := .grow 4 (fun j =>
  if j = 5 then .loop [0, 1, 5, 4, 8, 3] else
  if j = 6 then .loop [0, 2, 6, 4, 1, 5, 3] else
  if j = 7 then .loop [0, 2, 7, 4, 1, 5, 3] else
  tree58)
private def tree60 : Cert := .grow 4 (fun j =>
  if j = 5 then tree54 else
  if j = 6 then .loop [0, 2, 6, 4, 1, 5, 3] else
  if j = 7 then .loop [0, 2, 7, 4, 1, 5, 3] else
  tree58)
private def tree61 : Cert := .grow 4 (fun j =>
  if j = 5 then tree55 else
  if j = 6 then .loop [0, 2, 6, 4, 1, 5, 3] else
  if j = 7 then .loop [0, 2, 7, 4, 1, 5, 3] else
  if j = 8 then tree59 else
  tree60)
private def tree62 : Cert := .grow 3 (fun j =>
  if j = 4 then .loop [1, 4, 3, 5] else
  if j = 6 then .loop [0, 1, 5, 3, 6, 2] else
  if j = 7 then .loop [0, 1, 5, 3, 7, 2] else
  tree61)
private def tree63 : Cert := .grow 5 (fun j =>
  if j = 6 then .loop [0, 1, 4, 5, 6, 2] else
  if j = 7 then .loop [0, 1, 4, 5, 7, 2] else
  if j = 8 then .loop [0, 1, 4, 5, 8, 3] else
  .loop [1, 4, 9, 5])
private def tree64 : Cert := .grow 4 (fun j =>
  if j = 6 then .loop [0, 1, 5, 4, 6, 2] else
  if j = 7 then .loop [0, 1, 4, 7, 2, 6, 3] else
  if j = 8 then .loop [0, 1, 4, 8, 3, 6, 2] else
  tree63)
private def tree65 : Cert := .grow 5 (fun j =>
  if j = 7 then .loop [0, 1, 5, 7, 2, 6, 3] else
  if j = 8 then .loop [0, 1, 5, 8, 3, 6, 2] else
  .loop [0, 1, 5, 9, 4, 6, 2])
private def tree66 : Cert := .grow 4 (fun j =>
  if j = 5 then .loop [0, 1, 5, 4, 6, 2] else
  if j = 7 then .loop [0, 1, 4, 7, 2, 6, 3] else
  if j = 8 then .loop [0, 1, 4, 8, 3, 6, 2] else
  tree65)
private def tree67 : Cert := .grow 4 (fun j =>
  if j = 5 then tree63 else
  if j = 6 then tree65 else
  if j = 7 then .loop [0, 1, 4, 7, 2, 6, 3] else
  .loop [0, 1, 4, 8, 3, 6, 2])
private def tree68 : Cert := .grow 4 (fun j =>
  if j = 5 then tree64 else
  if j = 6 then tree66 else
  if j = 7 then .loop [0, 1, 4, 7, 2, 6, 3] else
  if j = 8 then .loop [0, 1, 4, 8, 3, 6, 2] else
  tree67)
private def tree69 : Cert := .grow 3 (fun j =>
  if j = 4 then .loop [0, 1, 4, 3, 6, 2] else
  if j = 5 then .loop [0, 1, 5, 3, 6, 2] else
  if j = 7 then .loop [2, 6, 3, 7] else
  tree68)
private def tree70 : Cert := .grow 4 (fun j =>
  if j = 6 then .loop [0, 1, 4, 6, 2, 7, 3] else
  if j = 7 then .loop [0, 1, 5, 4, 7, 2] else
  if j = 8 then .loop [0, 1, 4, 8, 3, 7, 2] else
  tree63)
private def tree71 : Cert := .grow 5 (fun j =>
  if j = 6 then .loop [0, 1, 5, 6, 2, 7, 3] else
  if j = 8 then .loop [0, 1, 5, 8, 3, 7, 2] else
  .loop [0, 1, 5, 9, 4, 7, 2])
private def tree72 : Cert := .grow 4 (fun j =>
  if j = 5 then .loop [0, 1, 5, 4, 7, 2] else
  if j = 6 then .loop [0, 1, 4, 6, 2, 7, 3] else
  if j = 8 then .loop [0, 1, 4, 8, 3, 7, 2] else
  tree71)
private def tree73 : Cert := .grow 4 (fun j =>
  if j = 5 then tree63 else
  if j = 6 then .loop [0, 1, 4, 6, 2, 7, 3] else
  if j = 7 then tree71 else
  .loop [0, 1, 4, 8, 3, 7, 2])
private def tree74 : Cert := .grow 4 (fun j =>
  if j = 5 then tree70 else
  if j = 6 then .loop [0, 1, 4, 6, 2, 7, 3] else
  if j = 7 then tree72 else
  if j = 8 then .loop [0, 1, 4, 8, 3, 7, 2] else
  tree73)
private def tree75 : Cert := .grow 3 (fun j =>
  if j = 4 then .loop [0, 1, 4, 3, 7, 2] else
  if j = 5 then .loop [0, 1, 5, 3, 7, 2] else
  if j = 6 then .loop [2, 6, 3, 7] else
  tree74)
private def tree76 : Cert := .grow 4 (fun j =>
  if j = 6 then .loop [0, 1, 5, 4, 6, 2] else
  if j = 7 then .loop [0, 1, 5, 4, 7, 2] else
  if j = 8 then .loop [0, 1, 5, 4, 8, 3] else
  .loop [0, 1, 5, 4, 9, 3])
private def tree77 : Cert := .grow 4 (fun j =>
  if j = 5 then .loop [0, 1, 5, 4, 6, 2] else
  if j = 7 then .loop [2, 6, 4, 7] else
  if j = 8 then .loop [0, 2, 6, 4, 8, 3] else
  .loop [0, 2, 6, 4, 9, 3])
private def tree78 : Cert := .grow 4 (fun j =>
  if j = 5 then .loop [0, 1, 5, 4, 7, 2] else
  if j = 6 then .loop [2, 6, 4, 7] else
  if j = 8 then .loop [0, 2, 7, 4, 8, 3] else
  .loop [0, 2, 7, 4, 9, 3])
private def tree79 : Cert := .grow 4 (fun j =>
  if j = 5 then .loop [0, 1, 5, 4, 8, 3] else
  if j = 6 then .loop [0, 2, 6, 4, 8, 3] else
  if j = 7 then .loop [0, 2, 7, 4, 8, 3] else
  .loop [3, 8, 4, 9])
private def tree80 : Cert := .grow 4 (fun j =>
  if j = 5 then .loop [0, 1, 5, 4, 9, 3] else
  if j = 6 then .loop [0, 2, 6, 4, 9, 3] else
  if j = 7 then .loop [0, 2, 7, 4, 9, 3] else
  .loop [3, 8, 4, 9])
private def tree81 : Cert := .grow 4 (fun j =>
  if j = 5 then tree76 else
  if j = 6 then tree77 else
  if j = 7 then tree78 else
  if j = 8 then tree79 else
  tree80)
private def tree82 : Cert := .grow 3 (fun j =>
  if j = 4 then tree51 else
  if j = 5 then tree61 else
  if j = 6 then tree68 else
  if j = 7 then tree74 else
  tree81)
private def tree83 : Cert := .grow 3 (fun j =>
  if j = 4 then tree52 else
  if j = 5 then tree62 else
  if j = 6 then tree69 else
  if j = 7 then tree75 else
  tree82)
private def tree84 : Cert := .grow 2 (fun j =>
  if j = 3 then .loop [0, 2, 3] else
  if j = 4 then tree20 else
  if j = 5 then tree34 else
  tree83)
private def tree85 : Cert := .grow 2 (fun j =>
  if j = 3 then .loop [0, 2, 3] else
  if j = 4 then tree21 else
  if j = 5 then tree35 else
  tree84)
private def tree86 : Cert := .grow 1 (fun j =>
  if j = 2 then .loop [0, 1, 2] else
  if j = 3 then .loop [0, 1, 3] else
  tree85)
private def tree87 : Cert := .grow 1 (fun j =>
  if j = 2 then .loop [0, 1, 2] else
  if j = 3 then .loop [0, 1, 3] else
  tree86)
private def tree88 : Cert := .grow 0 (fun _ => tree87)
private def tree89 : Cert := .grow 0 (fun _ => tree88)
private def tree90 : Cert := .grow 0 (fun _ => tree89)

set_option maxRecDepth 8192 in
private theorem verified : check tree90 1 [] = true := by decide +kernel

theorem rooted_seven (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    (size : Fintype.card V ≤ 10) (deg : ∀ v, G.degree v = 3)
    (h36 : ∀ m, m = 3 ∨ m = 6 → ∀ c : (cycleGraph m).Copy G, r ∉ Set.range c)
    (h4 : ∀ c : (cycleGraph 4).Copy G, r ∈ Set.range c) :
    ∃ c : (cycleGraph 7).Copy G, r ∈ Set.range c := by
  apply sound size deg h36 h4 tree90 verified (f := fun _ => r)
  exact ⟨rfl, by decide, by intros; omega, by simp⟩

end CubicCycles

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H2_R1.H1 := by
  intro V G _ _ r size _ degree _ noRootedShortCycle allPowersRooted
  intros
  have rootedFour : ∀ c : (cycleGraph 4).Copy G, r ∈ Set.range c :=
    allPowersRooted 2 le_rfl
  obtain ⟨c, hc⟩ := CubicCycles.rooted_seven G r size degree noRootedShortCycle rootedFour
  exact ⟨7, 3, c, by decide, by decide, hc, Or.inl rfl⟩
