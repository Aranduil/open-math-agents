import OMAStatements.S_oeis_a365970

-- Reduction oeis-a365970.R2 of oeis-a365970
-- Credit: @minimumnz

/-!
# Sharp support and finite differences for the tetrahedral–octahedral honeycomb

Write k for octahedra and j for tetrahedra. In any connected figure,
k ≤ 3j+1 and j ≤ 6k+2. The second slope is six because two octahedra
sharing a neighbouring tetrahedron always share a second one. Grow the
projection onto either part of the bipartite adjacency graph and count
the cost of overlaps, including neighbours outside the figure.

Both bounds are sharp simultaneously in the following sense. For k > 0,
every integral pair in the strip occurs. A diagonal chain of alternating
cells has the largest possible supply of neighbours on both sides. Add
an arbitrary subset on the deficient side. With no octahedra, only the
empty set and a single tetrahedron occur. See support and anti_support.

The orbit count never takes the value infinity. For n cells, a box of at
most 3 n³ candidate cells contains representatives of all free forms.
Every coordinate level between a minimum and a maximum is met on a walk.
Translate by the three minima. The orbit under the full symmetry group is
unchanged. See box and T_finite.

Only two families of local integer comparisons remain. For each column
and each antidiagonal these tests are finite. They exclude a descent
followed by a rise within the exact positive interval. No mode, strict
unimodality or log-concavity is assumed.

Source: https://oeis.org/A365970 and its linked coordinate generator.
The statement is by @retiredrats. @Lelbry's independent PR 381575
separates columns and antidiagonals in the original formulation.
-/

namespace OMA.R_oeis_a365970_R2

open OMA.S_oeis_a365970 Finset Relation

/-- An alternating walk can visit only one vertex if it has no vertices of one kind. -/
lemma one_kind {V : Type} (P A : Finset V) (R : V → V → Prop)
    (conn : ∀ x ∈ P, ∀ y ∈ P, ReflTransGen R x y)
    (alt : ∀ x y, R x y → x ∈ A ∨ y ∈ A) (empty : A.card = 0) :
    P.card ≤ 1 := by
  rw [card_eq_zero] at empty
  apply card_le_one.mpr
  intro x hx y hy
  obtain rfl | ⟨u,_,e⟩ := (conn x hx y hy).cases_tail
  · rfl
  · simpa [empty] using alt _ _ e

/-- A bound for a connected bipartite graph. Each vertex in A
has at most d+r neighbours. A shared neighbour costs an overlap of
at least r, possibly counting neighbours outside the chosen graph. -/
lemma shadow_bound {V : Type} [DecidableEq V] (P A : Finset V)
    (N : V → Finset V) (d r : ℕ) (hr : 1 ≤ r)
    (sub : A ⊆ P) (R : V → V → Prop)
    (conn : ∀ x ∈ P, ∀ y ∈ P, ReflTransGen R x y)
    (alt : ∀ x y, R x y →
      (x ∈ A ∧ y ∉ A ∧ y ∈ N x) ∨ (y ∈ A ∧ x ∉ A ∧ x ∈ N y))
    (size : ∀ x ∈ A, (N x).card ≤ d+r)
    (overlap : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ N x, z ∈ N y → r ≤ (N x ∩ N y).card) :
    P.card ≤ A.card + (d * A.card + r) := by
  classical
  by_cases empty : A.card = 0
  · have h := one_kind P A R conn
      (fun x y e => (alt x y e).imp And.left And.left) empty
    omega
  obtain ⟨b,hb⟩ := card_pos.mp (Nat.pos_of_ne_zero empty)
  let family := P.powerset.filter fun S => S ⊆ A ∧ (S.biUnion N).card ≤ d * S.card + r
  have init : ({b} : Finset V) ∈ family := by
    exact mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr (sub hb)),
      singleton_subset_iff.mpr hb,by simpa only [singleton_biUnion,card_singleton,mul_one] using size b hb⟩
  obtain ⟨S,hS,maxS⟩ := exists_max_image family Finset.card ⟨_,init⟩
  obtain ⟨sa,sc⟩ := (mem_filter.mp hS).2
  have closed : ∀ x ∈ A, ∀ z ∈ S.biUnion N, z ∈ N x → x ∈ S := by
    intro x hx z hz hz'
    by_contra h
    obtain ⟨y,hy,hzy⟩ := mem_biUnion.mp hz
    have common : r ≤ (N x ∩ S.biUnion N).card := by
      refine (overlap x hx y (sa hy) z hz' hzy).trans (card_le_card ?_)
      intro t ht
      exact mem_inter.mpr ⟨(mem_inter.mp ht).1,mem_biUnion.mpr ⟨y,hy,(mem_inter.mp ht).2⟩⟩
    have st : insert x S ⊆ A := insert_subset hx sa
    have hi : insert x S ∈ family := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (st.trans sub),st,?_⟩
      rw [biUnion_insert,card_insert_of_notMem h,Nat.mul_succ]
      have := size x hx
      have := card_union_add_card_inter (N x) (S.biUnion N)
      omega
    have hm := maxS _ hi
    rw [card_insert_of_notMem h] at hm
    omega
  obtain ⟨a,ha⟩ := card_pos.mp (lt_of_lt_of_le (card_pos.mpr (singleton_nonempty b)) (maxS _ init))
  have cover : P ⊆ A ∪ S.biUnion N := by
    intro y hy
    have reach : ∀ w, ReflTransGen R a w →
        (w ∈ A → w ∈ S) ∧ (w ∉ A → w ∈ S.biUnion N) := by
      intro w p
      induction p with
      | refl => exact ⟨fun _ => ha, fun h => (h (sa ha)).elim⟩
      | tail _ e ih =>
        rcases alt _ _ e with ⟨hx,hy',hz⟩ | ⟨hy',hx,hz⟩
        · exact ⟨fun f => (hy' f).elim,fun _ => mem_biUnion.mpr ⟨_,ih.1 hx,hz⟩⟩
        · exact ⟨fun _ => closed _ hy' _ (ih.2 hx) hz, fun f => (f hy').elim⟩
    exact mem_union.mpr (or_iff_not_imp_left.mpr (reach y (conn a (sub (sa ha)) y hy)).2)
  refine (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  exact sc.trans (Nat.add_le_add_right (Nat.mul_le_mul_left d (card_le_card sa)) r)

lemma opposite {x y : Cell} (a : adjacent x y) : adjacent y x := by
  cases x <;> cases y <;> exact a

lemma signs {z : ℤ} (h : |z| = 1) : z = 1 ∨ z = -1 :=
  (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp h

/-- Any two octahedra with a common neighbour share at least two.
Their displacements to one tetrahedron have equal sign product, so
some coordinate agrees. Reflect in that coordinate. -/
lemma doubled {x y z : Point} {b : Bool}
    (p : sharesOctFace x z b) (q : sharesOctFace y z b) :
    ∃ t, sharesOctFace x t (!b) ∧ sharesOctFace y t (!b) := by
  obtain ⟨i,hi⟩ : ∃ i, x i = y i := by
    by_contra hn
    have alt : ∀ j, z j - x j = -(z j - y j) := by
      intro j
      have := signs (p.1 j)
      have := signs (q.1 j)
      have ne : x j ≠ y j := fun e => hn ⟨j,e⟩
      omega
    have a := p.2
    have d := q.2
    rw [Fin.prod_univ_three,alt,alt,alt,neg_mul_neg,mul_neg] at a
    rw [Fin.prod_univ_three] at d
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at a d <;> omega
  let s : Fin 3 → ℤ := fun j => if j = i then -1 else 1
  have prod : (∏ j, s j) = -1 := by
    rw [Fin.prod_univ_three]
    fin_cases i <;> decide
  let t : Point := fun j => if j = i then 2*x j - z j else z j
  have showT : ∀ a : Point, a i = x i → sharesOctFace a z b → sharesOctFace a t (!b) := by
    intro a ha h
    have diff : ∀ j, t j - a j = s j * (z j - a j) := by
      intro j
      by_cases e : j = i
      · subst j
        simp [s,t,ha]
        omega
      · simp [s,t,e]
    constructor
    · intro j
      rw [diff]
      by_cases e : j = i <;> simp [s,e,h.1]
      rw [abs_sub_comm,h.1]
    · simp_rw [diff]
      rw [prod_mul_distrib,prod,h.2]
      cases b <;> decide
  exact ⟨t,showT x rfl p,showT y hi.symm q⟩

/-- Finite face neighbourhoods of both kinds of cells. -/
lemma neighbours : ∃ N : Cell → Finset Cell,
    (∀ x y, y ∈ N x ↔ adjacent x y) ∧
    (∀ x : Point, (N (.oct x)).card ≤ 8) ∧
    (∀ (x : Point) b, (N (.tet x b)).card ≤ 4) := by
  classical
  suffices ∀ x : Cell, ∃ U : Finset Cell,
      (∀ y, y ∈ U ↔ adjacent x y) ∧ U.card ≤ if isOct x then 8 else 4 by
    choose N h s using this
    exact ⟨N,h,fun x => s (.oct x),fun x b => s (.tet x b)⟩
  intro x
  suffices ∃ S : Finset Cell, (∀ y, adjacent x y → y ∈ S) ∧
      S.card ≤ if isOct x then 8 else 4 by
    obtain ⟨S,h,s⟩ := this
    exact ⟨S.filter (adjacent x), fun y => mem_filter.trans ⟨And.right,fun a => ⟨h y a,a⟩⟩,
      (card_filter_le _ _).trans s⟩
  let u (b : Bool) : ℤ := if b then 1 else -1
  have enc : ∀ d : ℤ, |d| = 1 → u (decide (d = 1)) = d := by
    intro d h
    rcases signs h with rfl|rfl <;> decide
  cases x with
  | oct x =>
    let pt (f : Fin 3 → Bool) : Point := fun i => x i + u (f i)
    let cell (f : Fin 3 → Bool) := Cell.tet (pt f) (decide ((∏ i : Fin 3, u (f i)) = 1))
    refine ⟨univ.image cell,?_,card_image_le.trans (by change (univ : Finset (Fin 3 → Bool)).card ≤ 8; decide)⟩
    intro c h
    cases c with
    | oct => contradiction
    | tet y b =>
      change sharesOctFace x y b at h
      let f (i : Fin 3) := decide (y i - x i = 1)
      have a : ∀ i, u (f i) = y i - x i := fun i => enc _ (h.1 i)
      refine mem_image.mpr ⟨f,mem_univ _,?_⟩
      have t : pt f = y := by funext i;unfold pt;rw [a];omega
      unfold cell
      simp_rw [t,a]
      rw [h.2]
      cases b <;> rfl
  | tet y b =>
    let cell (w : Bool × Bool) := Cell.oct
      ![y 0 - u w.1, y 1 - u w.2, y 2 - (u w.1 * u w.2) * u b]
    refine ⟨univ.image cell,?_,card_image_le.trans (by change (univ : Finset (Bool × Bool)).card ≤ 4; decide)⟩
    intro c h
    cases c with
    | tet => contradiction
    | oct x =>
      change sharesOctFace x y b at h
      let w := (decide (y 0 - x 0 = 1),decide (y 1 - x 1 = 1))
      have a : u w.1 = y 0 - x 0 := enc _ (h.1 0)
      have e : u w.2 = y 1 - x 1 := enc _ (h.1 1)
      have m := h.2
      rw [Fin.prod_univ_three,← a,← e] at m
      change u w.1 * u w.2 * (y 2 - x 2) = u b at m
      have inv : u w.1 * u w.2 * (u w.1 * u w.2) = 1 := by
        have test : ∀ p q, u p * u q * (u p * u q) = 1 := by decide
        exact test _ _
      have l : u w.1 * u w.2 * u b = y 2 - x 2 := by
        rw [← m,← mul_assoc,inv,one_mul]
      refine mem_image.mpr ⟨w,mem_univ _,congrArg Cell.oct ?_⟩
      funext i
      rw [l,a,e]
      fin_cases i <;> simp

theorem support_upper {P : Finset Cell} (hp : connected P) (k j : ℕ)
    (h : (P.filter fun c => isOct c).card = k) (size : P.card = k+j) :
    k ≤ 3*j+1 ∧ j ≤ 6*k+2 ∧ (k = 0 → j ≤ 1) := by
  classical
  obtain ⟨N,nr,oct,tet⟩ := neighbours
  let A := P.filter fun v => isOct v
  let B := P.filter fun v => ¬ isOct v
  let R := fun a b => a ∈ P ∧ b ∈ P ∧ adjacent a b
  have conn : ∀ x ∈ P, ∀ y ∈ P, ReflTransGen R x y := hp
  have nxt (x y) (e : R x y) :
      (x ∈ A ∧ y ∉ A ∧ y ∈ N x) ∨ (y ∈ A ∧ x ∉ A ∧ x ∈ N y) := by
    obtain ⟨u,v,r⟩ := e
    cases x <;> cases y
    · contradiction
    · exact .inl ⟨mem_filter.mpr ⟨u,rfl⟩,fun t => Bool.false_ne_true (mem_filter.mp t).2,(nr ..).mpr r⟩
    · exact .inr ⟨mem_filter.mpr ⟨v,rfl⟩,fun t => Bool.false_ne_true (mem_filter.mp t).2,(nr ..).mpr (opposite r)⟩
    · contradiction
  have prv (x y) (e : R x y) :
      (x ∈ B ∧ y ∉ B ∧ y ∈ N x) ∨ (y ∈ B ∧ x ∉ B ∧ x ∈ N y) := by
    obtain ⟨u,v,r⟩ := e
    cases x <;> cases y
    · contradiction
    · exact .inr ⟨mem_filter.mpr ⟨v,Bool.false_ne_true⟩,fun t => (mem_filter.mp t).2 rfl,(nr ..).mpr (opposite r)⟩
    · exact .inl ⟨mem_filter.mpr ⟨u,Bool.false_ne_true⟩,fun t => (mem_filter.mp t).2 rfl,(nr ..).mpr r⟩
    · contradiction
  have ah : A.card = k := h
  have bh : B.card = j := by
    have hb : A.card + B.card = P.card := card_filter_add_card_filter_not (fun v => isOct v)
    omega
  refine ⟨?_,?_,?_⟩
  · have t := shadow_bound P B N 3 1 le_rfl (filter_subset _ _) R conn prv
        (fun x hx => by
          have f : ¬isOct x := (mem_filter.mp hx).2
          cases x with
          | oct => exact (f rfl).elim
          | tet y b => exact tet y b)
        (fun x _ y _ z zx zy => card_pos.mpr ⟨z,mem_inter.mpr ⟨zx,zy⟩⟩)
    omega
  · have t := shadow_bound P A N 6 2 (by decide) (filter_subset _ _) R conn nxt
        (fun x hx => by
          have f : isOct x := (mem_filter.mp hx).2
          cases x with
          | oct z => exact oct z
          | tet => contradiction)
        (fun x hx y hy z zx zy => by
          have fx : isOct x := (mem_filter.mp hx).2
          have fy : isOct y := (mem_filter.mp hy).2
          have ax := (nr ..).mp zx
          have ay := (nr ..).mp zy
          cases x with
          | tet => contradiction
          | oct x =>
            cases y with
            | tet => contradiction
            | oct y =>
              cases z with
              | oct => contradiction
              | tet z b =>
                obtain ⟨u,ux,uy⟩ := doubled (x:=x) (y:=y) (z:=z) (b:=b) ax ay
                exact one_lt_card.mpr ⟨_,mem_inter.mpr ⟨zx,zy⟩,Cell.tet u (!b),
                  mem_inter.mpr ⟨(nr ..).mpr ux,(nr ..).mpr uy⟩,
                  fun eq => (by cases b <;> simp at eq : False)⟩)
    omega
  · intro k0
    have t := one_kind P A R conn (fun x y e => (nxt x y e).imp And.left And.left)
      (ah.trans k0)
    omega

/-- Adding any family of neighbours to a connected figure preserves connectivity. -/
lemma attach {P S : Finset Cell} (hp : connected P)
    (h : ∀ x ∈ S, ∃ y ∈ P, adjacent y x) : connected (P ∪ S) := by
  let R := fun a b => a ∈ P ∪ S ∧ b ∈ P ∪ S ∧ adjacent a b
  have anchor (x) (hx : x ∈ P ∪ S) : ∃ y ∈ P, ReflTransGen R y x ∧ ReflTransGen R x y := by
    rcases mem_union.mp hx with a|a
    · exact ⟨x,a,.refl,.refl⟩
    · obtain ⟨y,hy,e⟩ := h x a
      exact ⟨y,hy,.single ⟨mem_union_left _ hy,hx,e⟩,.single ⟨hx,mem_union_left _ hy,opposite e⟩⟩
  intro x hx z hz
  obtain ⟨a,ha,_,xa⟩ := anchor x hx
  obtain ⟨b,hb,bz,_⟩ := anchor z hz
  have r : ReflTransGen R a b := ReflTransGen.mono (r := fun i j => i ∈ P ∧ j ∈ P ∧ adjacent i j)
    (fun _ _ e => ⟨mem_union_left _ e.1,mem_union_left _ e.2.1,e.2.2⟩) _ _ (hp a ha b hb)
  exact (xa.trans r).trans bz

lemma singleton_conn (x : Cell) : connected {x} := by
  intro a ha b hb
  rw [mem_singleton.mp ha,mem_singleton.mp hb]

lemma spine {o t : ℕ → Cell} (l : ∀ i, adjacent (o i) (t i))
    (r : ∀ i, adjacent (o (i+1)) (t i)) (m : ℕ) :
    connected ((range (m+1)).image o ∪ (range m).image t) := by
  induction m with
  | zero =>
    rw [range_one,image_singleton,range_zero,image_empty,union_empty]
    exact singleton_conn _
  | succ i ih =>
    have q := attach (S := {t i}) ih (by
      intro v hv
      rw [mem_singleton.mp hv]
      exact ⟨o i,mem_union_left _ (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_self i))),l i⟩)
    have p := attach (S := {o (i+1)}) q (by
      intro v hv
      rw [mem_singleton.mp hv]
      exact ⟨t i,mem_union_right _ (mem_singleton_self _),opposite (r i)⟩)
    rw [range_add_one (n:=i+1),image_insert]
    rw [show (range (i+1)).image t = insert (t i) ((range i).image t) by
      rw [range_add_one,image_insert]]
    have e : insert (o (i+1)) ((range (i+1)).image o) ∪ insert (t i) ((range i).image t) =
        ((range (i+1)).image o ∪ (range i).image t) ∪ {t i} ∪ {o (i+1)} := by
      ext x
      simp only [mem_union,mem_insert,mem_singleton]
      tauto
    rw [e]
    exact p

lemma expand_side {P Q : Finset Cell} (N : Cell → Finset Cell)
    (nr : ∀ x y, y ∈ N x ↔ adjacent x y) (conn : connected (P ∪ Q))
    (c : ℕ) (old : Q.card ≤ c) (lim : c ≤ (P.biUnion N).card) :
    ∃ Q' : Finset Cell, Q'.card = c ∧ connected (P ∪ Q') ∧
      ∀ x ∈ Q', x ∈ Q ∨ ∃ y ∈ P, adjacent y x := by
  have le : c - Q.card ≤ ((P.biUnion N) \ Q).card := by
    have q := card_le_card_sdiff_add_card (s := P.biUnion N) (t := Q)
    omega
  obtain ⟨B,b,h⟩ := exists_subset_card_eq le
  have dis : Disjoint Q B := disjoint_left.mpr fun _ a t => (mem_sdiff.mp (b t)).2 a
  have near (x) (hx : x ∈ B) : ∃ y ∈ P, adjacent y x := by
    obtain ⟨y,hy,e⟩ := mem_biUnion.mp (mem_sdiff.mp (b hx)).1
    exact ⟨y,hy,(nr ..).mp e⟩
  refine ⟨Q ∪ B,?_,?_,fun x hx => (mem_union.mp hx).imp_right (near x)⟩
  · rw [card_union_of_disjoint dis,h,Nat.add_sub_of_le old]
  · rw [← union_assoc]
    apply attach conn
    intro x hx
    obtain ⟨y,hy,e⟩ := near x hx
    exact ⟨y,mem_union_left _ hy,e⟩

/-- Lower bound dual to shadow_bound. The first fibre is used in full
and each new fibre contributes at least d further cells. -/
lemma fan_count {V : Type} [DecidableEq V] (A : ℕ → Finset V) (b d : ℕ)
    (size : ∀ i, d+b ≤ (A i).card)
    (cost : ∀ i, (A i ∩ (range i).biUnion A).card ≤ b)
    {m : ℕ} (pos : 1 ≤ m) : d*m+b ≤ ((range m).biUnion A).card := by
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases e : n = 0
    · subst n
      rw [zero_add,range_one,singleton_biUnion,mul_one]
      exact size 0
    · rw [range_add_one,biUnion_insert,Nat.mul_succ]
      have := ih (by omega)
      have := card_union_add_card_inter (A n) ((range n).biUnion A)
      have := cost n
      have := size n
      omega

lemma face_supply {N : Cell → Finset Cell} (nr : ∀ x y, y ∈ N x ↔ adjacent x y) :
    (∀ x, 8 ≤ (N (.oct x)).card) ∧ (∀ y, 4 ≤ (N (.tet y true)).card) := by
  let u (b : Bool) : ℤ := if b then 1 else -1
  have ui : Function.Injective u := by
    intro a b h
    cases a <;> cases b <;> first | rfl | contradiction
  constructor
  · intro x
    let pt (f : Fin 3 → Bool) : Point := fun i => x i + u (f i)
    let v (f : Fin 3 → Bool) := Cell.tet (pt f) (decide ((∏ i : Fin 3, u (f i)) = 1))
    rw [show 8 = (univ : Finset (Fin 3 → Bool)).card by decide]
    apply card_le_card_of_injOn v
    · intro f _
      change v f ∈ N (.oct x)
      rw [nr]
      change sharesOctFace x (pt f) (decide ((∏ i : Fin 3, u (f i)) = 1))
      have a : ∀ i, pt f i - x i = u (f i) := by intro i;unfold pt;omega
      constructor
      · intro i
        rw [a]
        cases f i <;> decide
      · simp_rw [a]
        have t : ∀ g : Fin 3 → Bool,
            (∏ i, u (g i)) = if decide ((∏ i, u (g i)) = 1) then (1 : ℤ) else -1 := by decide
        exact t f
    · intro f _ g _ e
      have h : pt f = pt g := (Cell.tet.inj e).1
      funext i
      exact ui (add_left_cancel (congrFun h i : x i + u (f i) = x i + u (g i)))
  · intro y
    let pt (w : Bool × Bool) : Point :=
      ![y 0 - u w.1, y 1 - u w.2, y 2 - u w.1 * u w.2]
    rw [show 4 = (univ : Finset (Bool × Bool)).card by decide]
    apply card_le_card_of_injOn (fun w => Cell.oct (pt w))
    · intro w _
      change Cell.oct (pt w) ∈ N (.tet y true)
      rw [nr]
      change sharesOctFace (pt w) y true
      have h : ∀ i, y i - pt w i = ![u w.1,u w.2,u w.1 * u w.2] i := by
        intro i
        fin_cases i <;> simp [pt]
      have a : ∀ (b c : Bool) (i : Fin 3), |![u b,u c,u b * u c] i| = 1 := by decide
      have m : ∀ b c : Bool, u b * u c * (u b * u c) = 1 := by decide
      constructor
      · intro i
        rw [h];exact a _ _ _
      · rw [Fin.prod_univ_three,h,h,h]
        exact m _ _
    · intro w _ v _ e
      have h : pt w = pt v := Cell.oct.inj e
      apply Prod.ext
      · exact ui (sub_right_inj.mp (congrFun h 0 : y 0 - u w.1 = y 0 - u v.1))
      · exact ui (sub_right_inj.mp (congrFun h 1 : y 1 - u w.2 = y 1 - u v.2))

/-- A straight chain with maximal neighbour unions in both parts. -/
lemma chain_supply {N : Cell → Finset Cell} (nr : ∀ x y, y ∈ N x ↔ adjacent x y) :
    ∃ o t : ℕ → Cell, Function.Injective o ∧ Function.Injective t ∧
      (∀ i, isOct (o i)) ∧ (∀ i, ¬ isOct (t i)) ∧
      (∀ i, adjacent (o i) (t i)) ∧ (∀ i, adjacent (o (i+1)) (t i)) ∧
      (∀ m : ℕ, 1 ≤ m → 6*m+2 ≤ (((range m).image o).biUnion N).card) ∧
      (∀ m : ℕ, 1 ≤ m → 3*m+1 ≤ (((range m).image t).biUnion N).card) := by
  obtain ⟨large,small⟩ := face_supply nr
  let X : ℕ → Point := fun i => ![2*(i:ℤ),2*(i:ℤ),0]
  let Y : ℕ → Point := fun i => ![2*(i:ℤ)+1,2*(i:ℤ)+1,1]
  let o (i : ℕ) := Cell.oct (X i)
  let t (i : ℕ) := Cell.tet (Y i) true
  refine ⟨o,t,?_,?_,fun _ => rfl,fun _ => Bool.false_ne_true,?_,?_,?_,?_⟩
  · intro i j h
    have e : X i = X j := Cell.oct.inj h
    have := congrFun e 0
    simp only [X,Matrix.cons_val_zero] at this
    omega
  · intro i j h
    have e : Y i = Y j := (Cell.tet.inj h).1
    have := congrFun e 0
    simp [Y] at this
    omega
  · intro i
    change sharesOctFace (X i) (Y i) true
    have d : ∀ j, Y i j - X i j = 1 := by
      intro j;fin_cases j <;> simp [X,Y]
    exact ⟨fun j => by rw [d];decide,by simp_rw [d];simp⟩
  · intro i
    change sharesOctFace (X (i+1)) (Y i) true
    have d : ∀ j, Y i j - X (i+1) j = ![-1,-1,1] j := by
      intro j;fin_cases j <;> simp [X,Y] <;> omega
    constructor
    · intro j
      rw [d]
      exact (by decide : ∀ r : Fin 3, |(![-1,-1,1] : Point) r| = 1) _
    · simp_rw [d]
      rw [Fin.prod_univ_three]
      decide
  · intro m pos
    rw [image_biUnion]
    refine fan_count _ 2 6 (fun i => large _) ?_ pos
    intro i
    let a := 2*(i:ℤ) - 1
    refine le_trans (card_le_card (t :=
      {Cell.tet ![a,a,1] true,Cell.tet ![a,a,-1] false}) ?_) card_le_two
    intro c hc
    obtain ⟨ci,hc'⟩ := mem_inter.mp hc
    obtain ⟨j,hj,cj⟩ := mem_biUnion.mp hc'
    have ji := mem_range.mp hj
    have p := (nr ..).mp ci
    have q := (nr ..).mp cj
    cases c with
    | oct => contradiction
    | tet z b =>
      change sharesOctFace (X i) z b at p
      change sharesOctFace (X j) z b at q
      have u := signs (p.1 0)
      have v := signs (p.1 1)
      have u' := signs (q.1 0)
      have v' := signs (q.1 1)
      have w := p.2
      rw [Fin.prod_univ_three] at w
      simp [X] at u v u' v' w
      have e₀ : z 0 = a := by unfold a;omega
      have e₁ : z 1 = a := by unfold a;omega
      have k : z 0 - 2*(i:ℤ) = -1 := by omega
      have l : z 1 - 2*(i:ℤ) = -1 := by omega
      have s : z 2 = if b then 1 else -1 := by simpa [k,l] using w
      have eq : z = ![a,a,if b then 1 else -1] := by
        funext j;fin_cases j <;> simp [e₀,e₁,s]
      rw [eq]
      cases b <;> simp
  · intro m pos
    rw [image_biUnion]
    refine fan_count _ 1 3 (fun i => small _) ?_ pos
    intro i
    refine le_trans (card_le_card (t := {o i}) ?_) (card_singleton _).le
    intro c hc
    obtain ⟨ci,hc'⟩ := mem_inter.mp hc
    obtain ⟨j,hj,cj⟩ := mem_biUnion.mp hc'
    have ji := mem_range.mp hj
    have p := (nr ..).mp ci
    have q := (nr ..).mp cj
    cases c with
    | tet => contradiction
    | oct z =>
      change sharesOctFace z (Y i) true at p
      change sharesOctFace z (Y j) true at q
      have u := signs (p.1 0)
      have v := signs (p.1 1)
      have u' := signs (q.1 0)
      have v' := signs (q.1 1)
      have w := p.2
      rw [Fin.prod_univ_three] at w
      simp [Y] at u v u' v' w
      have e₀ : z 0 = 2*(i:ℤ) := by omega
      have e₁ : z 1 = 2*(i:ℤ) := by omega
      rw [e₀,e₁] at w
      simp at w
      have e₂ : z 2 = 0 := by omega
      exact mem_singleton.mpr (congrArg Cell.oct (show z = X i by
        funext j;fin_cases j <;> simp [X,e₀,e₁,e₂]))

lemma part_pair {x y : Cell} (h : adjacent x y) : isOct y = !isOct x := by
  cases x <;> cases y <;> first | contradiction | rfl

lemma positive_count {O D : Finset Cell} {k j : ℕ}
    (hc : connected (O ∪ D)) (o : ∀ x ∈ O, isOct x) (d : ∀ x ∈ D, ¬isOct x)
    (ok : O.card = k) (dj : D.card = j) : 0 < T (k+j) k := by
  have dis : Disjoint O D := disjoint_left.mpr fun x ho hd => d x hd (o x ho)
  unfold T
  rw [Set.encard_pos]
  refine ⟨orbit (O ∪ D),O ∪ D,⟨?_,?_,hc⟩,rfl⟩
  · rw [card_union_of_disjoint dis,ok,dj]
  · rw [filter_union,filter_eq_self.mpr o,filter_eq_empty_iff.mpr (fun {x} => d x),
      union_empty,ok]

/-- Complete support, including the empty figure and both singleton figures.
The two slope bounds are attained for all positive lengths of a spine. -/
theorem support (k j : ℕ) :
    0 < T (k+j) k ↔ k ≤ 3*j+1 ∧ j ≤ 6*k+2 ∧ (k = 0 → j ≤ 1) := by
  constructor
  · intro p
    unfold T at p
    obtain ⟨_,P,⟨s,h,c⟩,_⟩ := Set.encard_pos.mp p
    exact support_upper c k j h s
  rintro ⟨lo,hi,edge⟩
  by_cases zero : k = 0
  · have z := edge zero
    subst k
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact positive_count (O := ∅) (D := ∅) (by simp [connected]) (by simp)
        (by simp) rfl rfl
    · refine positive_count (O := ∅) (D := {Cell.tet (fun _ => 0) true})
        (by rw [empty_union];exact singleton_conn _) (by simp) ?_ rfl (card_singleton _)
      intro x hx
      rw [mem_singleton.mp hx]; exact Bool.false_ne_true
  obtain ⟨N,nr,_,_⟩ := neighbours
  obtain ⟨o,t,oi,ti,oo,tt,le,ri,on',tn⟩ := chain_supply nr
  let O (m) := (range m).image o
  let D (m) := (range m).image t
  have os (m) : (O m).card = m := (card_image_of_injective _ oi).trans (card_range _)
  have ds (m) : (D m).card = m := (card_image_of_injective _ ti).trans (card_range _)
  have ok (m) : ∀ x ∈ O m, isOct x := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact oo a
  have dk (m) : ∀ x ∈ D m, ¬ isOct x := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact tt a
  by_cases more : k ≤ j+1
  · have c : connected (O k ∪ D (k-1)) := by
      have a := spine le ri (k-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at a
      exact a
    obtain ⟨D',dj,conn,types⟩ := expand_side N nr c j
      (by rw [ds];omega) (hi.trans (on' k (by omega)))
    refine positive_count conn (ok k) ?_ (os k) dj
    intro x hx
    rcases types x hx with h | ⟨y,hy,e⟩
    · exact dk _ _ h
    · rw [part_pair e,ok k y hy]
      exact Bool.false_ne_true
  · have c : connected (D j ∪ O (j+1)) := by
      rw [union_comm];exact spine le ri j
    obtain ⟨O',ok',conn,types⟩ := expand_side N nr c k
      (by rw [os];omega) (lo.trans (tn j (by omega)))
    rw [union_comm] at conn
    refine positive_count conn ?_ (dk j) ok' (ds j)
    intro x hx
    rcases types x hx with h | ⟨y,hy,e⟩
    · exact ok _ _ h
    · rw [part_pair e]
      have h := dk j y hy
      cases a : isOct y
      · rfl
      · exact (h a).elim

/-- A unit-step walk takes every intermediate integral value. This
avoids any need to construct a shortest or simple path. -/
lemma unit_range {V : Type} [DecidableEq V] (P : Finset V) (R : V → V → Prop)
    (conn : ∀ x ∈ P, ∀ y ∈ P, ReflTransGen R x y) (f : V → ℤ)
    (step : ∀ x y, R x y → x ∈ P ∧ y ∈ P ∧ f y ≤ f x + 1) :
    ∃ a : ℤ, ∀ x ∈ P, a ≤ f x ∧ f x < a + P.card := by
  by_cases h : P.Nonempty
  · obtain ⟨w,hw,small⟩ := exists_min_image P f h
    refine ⟨f w,fun x hx => ⟨small x hx,?_⟩⟩
    have incl : Icc (f w) (f x) ⊆ P.image f := by
      intro n hn
      obtain ⟨low,high⟩ := mem_Icc.mp hn
      have hit : ∀ v, ReflTransGen R w v → n ≤ f v → n ∈ P.image f := by
        intro v p
        induction p with
        | refl => intro e;exact mem_image.mpr ⟨w,hw,le_antisymm low e⟩
        | @tail u v _ e ih =>
          intro hv
          by_cases hu : n ≤ f u
          · exact ih hu
          obtain ⟨_,a,b⟩ := step _ _ e
          exact mem_image.mpr ⟨v,a,by omega⟩
      exact hit _ (conn w hw x hx) high
    have c : (Icc (f w) (f x)).card ≤ P.card :=
      (card_le_card incl).trans card_image_le
    rw [Int.card_Icc] at c
    omega
  · exact ⟨0,fun v hv => (h ⟨v,hv⟩).elim⟩

lemma shift_sym (u : Point) (P : Finset Cell) :
    ∃ w : Cell → Cell, Function.Injective w ∧
      (∀ x, isOct (w x) = isOct x) ∧
      (∀ x y, adjacent x y → adjacent (w x) (w y)) ∧
      (∀ x, w (.oct x) = .oct (fun i => u i + x i)) ∧
      (∀ x b, w (.tet x b) = .tet (fun i => u i + x i) b) ∧
      orbit (P.image w) = orbit P := by
  let tr (x : Point) : Point := fun i => u i + x i
  let w : Cell → Cell
    | .oct x => .oct (tr x)
    | .tet x b => .tet (tr x) b
  have ti : Function.Injective tr := by
    intro x y h
    funext i
    exact add_left_cancel (congrFun h i : u i + x i = u i + y i)
  have adj : ∀ x y b, sharesOctFace x y b → sharesOctFace (tr x) (tr y) b := by
    intro x y b h
    have d (i) : tr y i - tr x i = y i - x i := by unfold tr;omega
    unfold sharesOctFace
    simp_rw [d]
    exact h
  let add (p : Equiv.Perm (Fin 3)) (f : Fin 3 → Bool) : Point :=
    fun i => if f i then -u (p i) else u (p i)
  have m (a : Point) (p : Equiv.Perm (Fin 3)) (f : Fin 3 → Bool) :
      move a p f ∘ w = move (a + add p f) p f := by
    have e (x : Point) :
        (fun i => a i + if f i then -(tr x (p i)) else tr x (p i)) =
        (fun i => (a + add p f) i + if f i then -(x (p i)) else x (p i)) := by
      funext i
      cases h : f i <;> simp [tr,add,h] <;> omega
    funext c
    cases c <;> simp only [Function.comp_apply,w,move,e]
  refine ⟨w,?_,?_,?_,fun _ => rfl,fun _ _ => rfl,?_⟩
  · intro x y h
    cases x <;> cases y <;> simp [w,ti.eq_iff] at h ⊢ <;> exact h
  · intro x;cases x <;> rfl
  · intro x y h
    cases x <;> cases y <;> first | contradiction | exact adj _ _ _ h
  · ext Q
    constructor
    · rintro ⟨a,p,f,rfl⟩
      exact ⟨a + add p f,p,f,by rw [image_image,m]⟩
    · rintro ⟨a,p,f,rfl⟩
      exact ⟨a - add p f,p,f,by rw [image_image,m,sub_add_cancel]⟩

lemma cell_box (n : ℕ) : ∃ B : Finset Cell, B.card ≤ 3 * n^3 ∧
    ∀ x : Point, (∀ i, 0 ≤ x i ∧ x i < n) →
      Cell.oct x ∈ B ∧ ∀ b, Cell.tet x b ∈ B := by
  let f (d : Fin 3 → Fin n) : Point := fun i => ((d i).val : ℤ)
  let Q := univ.image f
  let O := Q.image Cell.oct
  let L := Q.image (fun x => Cell.tet x false)
  let D := Q.image (fun x => Cell.tet x true)
  have q : Q.card ≤ n^3 := by
    exact card_image_le.trans (by simp)
  refine ⟨O ∪ L ∪ D,?_,?_⟩
  · have a : O.card ≤ Q.card := card_image_le
    have b : L.card ≤ Q.card := card_image_le
    have c : D.card ≤ Q.card := card_image_le
    have := card_union_le O L
    have := card_union_le (O ∪ L) D
    omega
  · intro x hx
    let g (i : Fin 3) : Fin n := ⟨(x i).toNat,by have := hx i;omega⟩
    have xq : x ∈ Q := by
      refine mem_image.mpr ⟨g,mem_univ _,?_⟩
      funext i
      exact Int.toNat_of_nonneg (hx i).1
    refine ⟨mem_union_left _ (mem_union_left _ (mem_image_of_mem _ xq)),?_⟩
    intro b
    cases b
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem (fun y => Cell.tet y false) xq))
    · exact mem_union_right _ (mem_image_of_mem (fun y => Cell.tet y true) xq)

/-- One box works simultaneously for every composition of n cells.
Passing to this finite model keeps the original full symmetry orbits. -/
theorem box (n : ℕ) : ∃ B : Finset Cell, B.card ≤ 3*n^3 ∧ ∀ k : ℕ,
    orbit '' {P : Finset Cell | P.card = n ∧ (P.filter fun c => isOct c).card = k ∧ connected P} =
    orbit '' {P : Finset Cell | P ∈ B.powersetCard n ∧ (P.filter fun c => isOct c).card = k ∧
      connected P} := by
  obtain ⟨B,le,inner⟩ := cell_box n
  refine ⟨B,le,fun k => Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨P,⟨cnt,hk,hp⟩,rfl⟩
    let p : Cell → Point
      | .oct a => a
      | .tet a _ => a
    have bound (i : Fin 3) :
        ∃ a : ℤ, ∀ x ∈ P, a ≤ p x i ∧ p x i < a + P.card := by
      apply unit_range P (fun x y => x ∈ P ∧ y ∈ P ∧ adjacent x y) hp (fun x => p x i)
      rintro x y ⟨xP,yP,h⟩
      refine ⟨xP,yP,?_⟩
      cases x with
      | oct x =>
        cases y with
        | oct => contradiction
        | tet y b =>
          change sharesOctFace x y b at h
          have := signs (h.1 i)
          change y i ≤ x i + 1
          omega
      | tet x b =>
        cases y with
        | tet => contradiction
        | oct y =>
          change sharesOctFace y x b at h
          have := signs (h.1 i)
          change y i ≤ x i + 1
          omega
    choose a lo using bound
    obtain ⟨w,inj,t,col,sw,tw,orb⟩ := shift_sym (-a) P
    refine ⟨P.image w,⟨mem_powersetCard.mpr ⟨?_,(card_image_of_injective _ inj).trans cnt⟩,
      ?_,?_⟩,orb⟩
    · intro q hq
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
      have h : ∀ i, 0 ≤ (-a) i + p x i ∧ (-a) i + p x i < n := by
        intro i
        have := lo i x hx
        rw [Pi.neg_apply]
        omega
      cases x with
      | oct x => rw [sw];exact (inner _ h).1
      | tet x b => rw [tw];exact (inner _ h).2 b
    · rw [filter_image,card_image_of_injective _ inj]
      have eq : (P.filter fun x => isOct (w x)) = (P.filter fun x => isOct x) := by
        ext x; simp only [mem_filter,t]
      rw [eq,hk]
    · intro x hx y hy
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hy
      have m (u v : Cell)
          (r : ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ adjacent x y) u v) :
          ReflTransGen (fun x y => x ∈ P.image w ∧ y ∈ P.image w ∧ adjacent x y) (w u) (w v) := by
        induction r with
        | refl => exact .refl
        | tail _ e ih =>
          exact ih.tail ⟨mem_image_of_mem _ e.1,mem_image_of_mem _ e.2.1,col _ _ e.2.2⟩
      exact m b d (hp _ hb _ hd)
  · rintro _ ⟨P,⟨cnt,t,h⟩,rfl⟩
    exact ⟨P,⟨(mem_powersetCard.mp cnt).2,t,h⟩,rfl⟩

theorem T_finite (n k : ℕ) : T n k ≠ ⊤ := by
  classical
  obtain ⟨B,_,h⟩ := box n
  unfold T
  rw [h k,Set.encard_ne_top_iff]
  exact ((B.powersetCard n).finite_toSet.subset (fun _ e => e.1)).image _

/-- The unbounded right tail is zero. To find a peak it suffices to
exclude a strict fall followed by a strict rise. -/
lemma peak_of_no_valley (f : ℕ → ℕ∞) (u : ℕ)
    (last : ∀ i, 0 < f i → i ≤ u)
    (nv : ∀ i j, i < j → 0 < f i → 0 < f (j+1) →
      f i ≤ f (i+1) ∨ f (j+1) ≤ f j) :
    ∃ p ≤ u, MonotoneOn f (Set.Iic p) ∧ AntitoneOn f (Set.Ici p) := by
  classical
  have ex : ∃ i, i = u ∨ f (i+1) < f i := ⟨u,Or.inl rfl⟩
  let p := Nat.find ex
  have pu : p ≤ u := Nat.find_min' ex (Or.inl rfl)
  have up (i : ℕ) (lt : i < p) : f i ≤ f (i+1) :=
    le_of_not_gt fun h => Nat.find_min ex lt (Or.inr h)
  have down (j : ℕ) (le : p ≤ j) : f (j+1) ≤ f j := by
    by_contra! gt
    have pos : 0 < f (j+1) := lt_of_le_of_lt bot_le gt
    rcases (Nat.find_spec ex : p = u ∨ f (p+1) < f p) with e | drop
    · have := last _ pos
      omega
    rcases le.eq_or_lt with eq|lt
    · subst j;exact lt_asymm drop gt
    exact (nv p j lt (lt_of_le_of_lt bot_le drop) pos).elim
      (not_le.mpr drop) (not_le.mpr gt)
  refine ⟨p,pu,?_,?_⟩
  · intro i _ j hj h
    change j ≤ p at hj
    induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (up j (by omega))
  · intro i hi j hj h
    clear hj
    change p ≤ i at hi
    induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j ij ih => exact (down j (hi.trans ij)).trans ih

lemma anti_support (s k : ℕ) :
    0 < T (s-k) k ↔ 7*k ≤ 3*s+1 ∧ s ≤ 8*k+2 ∧ (k = 0 → s ≤ 1) := by
  by_cases fit : 2*k ≤ s
  · have h := support k (s-2*k)
    rw [show k + (s-2*k) = s-k by omega] at h
    rw [h]
    omega
  · have absent : ¬ 0 < T (s-k) k := by
      unfold T
      rw [Set.encard_pos]
      rintro ⟨_,P,⟨sz,hk,_⟩,_⟩
      have e : k ≤ s-k := by rw [← sz,← hk];exact card_filter_le _ _
      omega
    constructor
    · exact fun h => (absent h).elim
    · rintro ⟨h,_,_⟩;omega

lemma coe_T {n k : ℕ} : ((T n k).toNat : ℕ∞) = T n k := ENat.natCast_toNat (T_finite n k)

lemma from_counts {n k m l : ℕ} (h : (T n k).toNat ≤ (T m l).toNat) : T n k ≤ T m l := by
  simpa only [coe_T] using ENat.natCast_le_natCast.mpr h

/-- Compare two differences only in the nonzero part of a column.
The left index i counts tetrahedra. -/
def H1 : Prop :=
  ∀ k i j : ℕ, 1 ≤ k → k ≤ 3*i+1 → i < j → j+1 ≤ 6*k+2 →
    (T (k+i) k).toNat ≤ (T (k+(i+1)) k).toNat ∨
    (T (k+(j+1)) k).toNat ≤ (T (k+j) k).toNat

/-- The corresponding test on an antidiagonal of weight s, with i
counting octahedra and s - 2*i counting tetrahedra. -/
def H2 : Prop :=
  ∀ s i j : ℕ, 7 ≤ s → 1 ≤ i → s ≤ 8*i+2 → i < j → 7*(j+1) ≤ 3*s+1 →
    (T (s-i) i).toNat ≤ (T (s-(i+1)) (i+1)).toNat ∨
    (T (s-(j+1)) (j+1)).toNat ≤ (T (s-j) j).toNat

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a365970.main := by
  intro h1 h2
  constructor
  · intro k
    have p := peak_of_no_valley (fun i => T (k+i) k) (6*k+2)
      (fun i a => ((support k i).mp a).2.1)
      (fun i j lt a b => by
        obtain ⟨lo,_,_⟩ := (support k i).mp a
        obtain ⟨_,hi,e⟩ := (support k (j+1)).mp b
        exact (h1 k i j (by omega) lo lt hi).imp (fun h => from_counts h) (fun h => from_counts h))
    obtain ⟨m,_,e⟩ := p
    exact ⟨m,e⟩
  · intro s
    have p := peak_of_no_valley (fun i => T (s-i) i) (s/2)
      (fun i a => by
        have := ((anti_support s i).mp a).1
        omega)
      (fun i j lt a b => by
        obtain ⟨_,lo,e⟩ := (anti_support s i).mp a
        obtain ⟨hi,_,_⟩ := (anti_support s (j+1)).mp b
        exact (h2 s i j (by omega) (by omega) lo lt hi).imp
          (fun h => from_counts h) (fun h => from_counts h))
    obtain ⟨m,le,up,down⟩ := p
    refine ⟨⟨m,Nat.lt_succ_of_le le⟩,?_,?_⟩
    · intro a ha b hb ab
      exact up (a := a.val) (b := b.val) ha hb ab
    · intro a ha b hb ab
      exact down (a := a.val) (b := b.val) ha hb ab

end OMA.R_oeis_a365970_R2

