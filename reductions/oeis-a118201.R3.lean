import OMAStatements.S_oeis_a118201

-- Reduction oeis-a118201.R3 of OEIS A118201
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A118201

namespace OMA.R_oeis_a118201_R3
open OMA.S_oeis_a118201 Finset
open scoped Pointwise

lemma data {a : ℕ → ℕ} (ha : IsA118201 a) (n : ℕ) :
    let d := Nat.dist (a (n+1)) (a n)
    IsLeast {t : ℕ | Admissible a n t} d ∧
      ((DownOK a n d ∧ a (n+1) = a n - d) ∨ (¬ DownOK a n d ∧ a (n+1) = a n + d)) := by
  obtain ⟨d,h,alt⟩ := ha.2 n
  have eq : Nat.dist (a (n+1)) (a n) = d := by
    rcases alt with ⟨down,e⟩|⟨_,e⟩
    · have := down.1
      rw [Nat.dist_eq_sub_of_le (by omega)]
      omega
    · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le (by omega)]
      omega
  dsimp only
  rw [eq]; exact ⟨h,alt⟩

lemma verts {a : ℕ → ℕ} (ha : IsA118201 a) : Function.Injective a := by
  have aux (i j : ℕ) (lt : i < j) : a i ≠ a j := by
    obtain _|j := j
    · omega
    obtain ⟨h,alt⟩ := data ha j
    rcases alt with ⟨down,e⟩|⟨nodown,e⟩
    · rw [e];exact down.2 i (by omega)
    · rw [e];exact h.1.2.2.resolve_left nodown i (by omega)
  exact fun i j eq => le_antisymm (le_of_not_gt fun e => aux _ _ e eq.symm)
    (le_of_not_gt fun e => aux _ _ e eq)

lemma edges {a : ℕ → ℕ} (ha : IsA118201 a) :
    Function.Injective (fun i => Nat.dist (a (i+1)) (a i)) := by
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  · exact ((data ha j).1.1.2.1 ⟨i,h,e.symm⟩).elim
  · exact h
  · exact ((data ha i).1.1.2.1 ⟨j,h,e⟩).elim

/-- A smaller unused jump to a fresh positive vertex would have blocked
the chosen one. In particular a later jump's starting vertex plus such
a distance was visited earlier, and its outgoing jump was smaller still. -/
lemma blocked {a : ℕ → ℕ} (ha : IsA118201 a) {i n e : ℕ}
    (lt : i < n) (pos : 0 < e) (miss : ¬ UsedDiff a n e)
    (big : e < Nat.dist (a (i+1)) (a i)) :
    ∃ j < i, a j = a i+e ∧ Nat.dist (a (j+1)) (a j) < e := by
  have ok (m : ℕ) (hm : m < n) : ¬UsedDiff a m e := by
    rintro ⟨t,h,e⟩
    exact miss ⟨t,h.trans hm,e⟩
  have seen : ¬ Fresh a i (a i+e) := by
    intro u
    exact big.not_ge ((data ha i).1.2 (show Admissible a i e from ⟨pos,ok _ lt,Or.inr u⟩))
  unfold Fresh at seen
  push Not at seen
  obtain ⟨j,le,eq⟩ := seen
  have ji : j < i := lt_of_le_of_ne le (by intro x; subst j; omega)
  have ai : 0 < a i := Nat.pos_of_ne_zero (fun z => by have := verts ha (z.trans ha.1.symm); omega)
  have down : DownOK a j e := by
    refine ⟨by omega,?_⟩
    rw [eq,Nat.add_sub_cancel]
    exact fun l hl eq => (by have := verts ha eq; omega)
  have h := (data ha j).1.2 (show Admissible a j e from
    ⟨pos,ok _ (ji.trans lt),Or.inl down⟩)
  exact ⟨j,ji,eq,lt_of_le_of_ne h (fun u => miss ⟨j,ji.trans lt,u.symm⟩)⟩

/-- For a cut L, the starts of all jumps above L plus the set of
unspent lengths up to L lie among starts of jumps below L. -/
lemma pack {a : ℕ → ℕ} (ha : IsA118201 a) {N L : ℕ} {U : Finset ℕ}
    (hU : ∀ e ∈ U, 0 < e ∧ e ≤ L ∧ ¬ UsedDiff a N e) :
    let d := fun i => Nat.dist (a (i+1)) (a i)
    let B := (range N).filter fun i => L < d i
    let S := (range N).filter fun i => ¬ L < d i
    (B.image a) + U ⊆ S.image a := by
  intro d B S z hz
  obtain ⟨x,hx,e,he,rfl⟩ := mem_add.mp hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨hi,large⟩ := mem_filter.mp hi
  have lt := mem_range.mp hi
  obtain ⟨pos,le,notused⟩ := hU e he
  obtain ⟨j,ji,eq,small⟩ := blocked ha lt pos notused (lt_of_le_of_lt le large)
  exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (ji.trans lt),
    (small.le.trans le).not_gt⟩,eq⟩

lemma split_counts {a : ℕ → ℕ} (ha : IsA118201 a) (N L : ℕ) :
    let d := fun i => Nat.dist (a (i+1)) (a i)
    let U := Icc 1 L \ (range N).image d
    let S := (range N).filter (fun i => ¬ L < d i)
    S.card + U.card = L := by
  intro d U S
  have exc : U = Icc 1 L \ S.image d := by
    ext e
    simp only [U,S,mem_sdiff,mem_image,mem_filter]
    constructor
    · exact fun ⟨h,k⟩ => ⟨h,fun ⟨i,hi,g⟩ => k ⟨i,hi.1,g⟩⟩
    · rintro ⟨h,k⟩
      refine ⟨h,?_⟩
      rintro ⟨i,hi,rfl⟩
      exact k ⟨i,⟨hi,(mem_Icc.mp h).2.not_gt⟩,rfl⟩
  have sub : S.image d ⊆ Icc 1 L := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact mem_Icc.mpr ⟨(data ha i).1.1.1,le_of_not_gt (mem_filter.mp hi).2⟩
  have eq : (S.image d).card = S.card := card_image_of_injOn (edges ha).injOn
  have c := card_sdiff_add_card_eq_card sub
  rw [← exc,eq,Nat.card_Icc] at c
  omega

/-- Three times the unspent count is at most 2L+1-N whenever there
are both unspent small lengths and spent large ones. -/
lemma third {a : ℕ → ℕ} (ha : IsA118201 a) {N L : ℕ}
    (h : ((Icc 1 L) \ (range N).image (fun i => Nat.dist (a (i+1)) (a i))).Nonempty)
    (b : ∃ i < N, L < Nat.dist (a (i+1)) (a i)) :
    N + 3*((Icc 1 L) \ (range N).image (fun i => Nat.dist (a (i+1)) (a i))).card ≤
      2*L+1 := by
  let d := fun i => Nat.dist (a (i+1)) (a i)
  let U := Icc 1 L \ (range N).image d
  let B := (range N).filter (fun i => L < d i)
  let S := (range N).filter (fun i => ¬ L < d i)
  have hU (e : ℕ) (he : e ∈ U) : 0 < e ∧ e ≤ L ∧ ¬ UsedDiff a N e := by
    obtain ⟨he,k⟩ := mem_sdiff.mp he
    obtain ⟨lo,hi⟩ := mem_Icc.mp he
    refine ⟨lo,hi,?_⟩
    rintro ⟨i,lt,g⟩
    exact k (mem_image.mpr ⟨i,mem_range.mpr lt,g.symm⟩)
  obtain ⟨i,lt,large⟩ := b
  have non : (B.image a).Nonempty :=
    ⟨_,mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr lt,large⟩,rfl⟩⟩
  have bound : (B.image a).card + U.card - 1 ≤ S.card :=
    (cauchy_davenport_add_of_linearOrder_isCancelAdd non h).trans
      ((card_le_card (pack ha hU)).trans card_image_le)
  rw [card_image_of_injOn (verts ha).injOn] at bound
  have s : S.card + U.card = L := split_counts ha N L
  have t : B.card + S.card = N := by
    unfold B S; rw [card_filter_add_card_filter_not,card_range]
  change N + 3*U.card ≤ 2*L+1
  omega

/-- Every jump is used by transition 2d−2. In particular, the
length at time i is at least (i+2)/2. This also follows from the
single-shift argument in the public notes by @Ciphore. -/
lemma delay {a : ℕ → ℕ} (ha : IsA118201 a) {N e : ℕ}
    (pos : 0 < e) (miss : ¬ UsedDiff a N e) : N+2 ≤ 2*e := by
  by_cases h : ∃ i < N, e < Nat.dist (a (i+1)) (a i)
  · let d := fun i => Nat.dist (a (i+1)) (a i)
    have mem : e ∈ (Icc 1 e) \ (range N).image d := by
      refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨pos,le_rfl⟩,?_⟩
      rintro v
      obtain ⟨i,hi,g⟩ := mem_image.mp v
      exact miss ⟨i,mem_range.mp hi,g.symm⟩
    have non : ((Icc 1 e) \ (range N).image d).Nonempty := ⟨e,mem⟩
    have p := card_pos.mpr non
    have b := third ha non h
    change N + 3*((Icc 1 e) \ (range N).image d).card ≤ 2*e+1 at b
    omega
  · let d := fun i => Nat.dist (a (i+1)) (a i)
    have sub : (range N).image d ⊆ Ico 1 e := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      have lt := mem_range.mp hi
      exact mem_Ico.mpr ⟨(data ha i).1.1.1,
        lt_of_le_of_ne (le_of_not_gt fun g => h ⟨i,lt,g⟩) (fun g => miss ⟨i,lt,g.symm⟩)⟩
    have p := card_le_card sub
    rw [card_image_of_injOn (edges ha).injOn,card_range,Nat.card_Ico] at p
    omega

lemma backlog {a : ℕ → ℕ} (ha : IsA118201 a) (N : ℕ) :
    let d := fun i => Nat.dist (a (i+1)) (a i)
    3*((Icc 1 N) \ (range N).image d).card ≤ N+1 := by
  intro d
  let U := (Icc 1 N) \ (range N).image d
  change 3*U.card ≤ N+1
  by_cases ne : U.Nonempty
  · have b : ∃ i < N, N < d i := by
      by_contra! miss
      have h : (range N).filter (fun i => ¬ N < d i) = range N :=
        filter_true_of_mem (fun i hi => (miss i (mem_range.mp hi)).not_gt)
      have e : ((range N).filter (fun i => ¬ N < d i)).card + U.card = N :=
        split_counts ha N N
      rw [h,card_range] at e
      have := card_pos.mpr ne
      omega
    have h : N + 3*U.card ≤ 2*N+1 := third ha ne b
    omega
  · rw [not_nonempty_iff_eq_empty.mp ne, card_empty]; omega

/-- At a step crossing below k, it suffices that the length a(i)−k
has not been spent. Only earlier jumps at least this large can matter. -/
lemma cover {a : ℕ → ℕ} (ha : IsA118201 a) {k i : ℕ}
    (hk : 0 < k) (lt : k < a i) (le : a i ≤ k+Nat.dist (a (i+1)) (a i))
    (unused : ¬ UsedDiff a i (a i-k)) : k ∈ Set.range a := by
  by_contra h
  have low : DownOK a i (a i-k) := by
    refine ⟨by omega,?_⟩
    rw [show a i-(a i-k)=k by omega]
    exact fun j _ e => h ⟨j,e⟩
  have lim := (data ha i).1.2 (show Admissible a i (a i-k) from
    ⟨by omega,unused,Or.inl low⟩)
  have eq : Nat.dist (a (i+1)) (a i) = a i-k := by omega
  have alt := (data ha i).2
  rw [eq] at alt
  exact h ⟨i+1, by have := (alt.resolve_right (fun e => e.1 low)).2; omega⟩

lemma eventual_jump {a : ℕ → ℕ} (ha : IsA118201 a) (i : ℕ) :
    i+2 ≤ 2*Nat.dist (a (i+1)) (a i) :=
  delay ha (data ha i).1.1.1 (data ha i).1.1.2.1

/-- Extra savings from low starting points. A translate by an unspent
length always lands above (N+1)/2, so these low points do not overlap
the sumset in the proof of the one-third estimate. -/
lemma refined {a : ℕ → ℕ} (ha : IsA118201 a) (N : ℕ) :
    let d := fun i => Nat.dist (a (i+1)) (a i)
    let U := Icc 1 N \ (range N).image d
    let low := (range N).filter (fun i => d i ≤ N ∧ 2*a i ≤ N+1)
    3*U.card + low.card ≤ N+1 := by
  intro d U low
  let B := (range N).filter (fun i => N < d i)
  let S := (range N).filter (fun i => ¬ N < d i)
  have hU (e : ℕ) (he : e ∈ U) : 0 < e ∧ e ≤ N ∧ ¬ UsedDiff a N e := by
    obtain ⟨he,k⟩ := mem_sdiff.mp he
    obtain ⟨lo,hi⟩ := mem_Icc.mp he
    refine ⟨lo,hi,?_⟩
    rintro ⟨i,lt,g⟩
    exact k (mem_image.mpr ⟨i,mem_range.mpr lt,g.symm⟩)
  have u : S.card + U.card = N := split_counts ha N N
  have s : B.card + S.card = N := by
    unfold B S; rw [card_filter_add_card_filter_not,card_range]
  have lb : low ⊆ S := by
    intro i hi
    obtain ⟨h,le,_⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨h,le.not_gt⟩
  have le := card_le_card lb
  by_cases ns : U.Nonempty
  · have nb : B.Nonempty := card_pos.mp (by have := card_pos.mpr ns; omega)
    have dif : Disjoint (B.image a + U) (low.image a) := by
      apply disjoint_left.mpr
      intro z hz gl
      obtain ⟨x,_,e,he,rfl⟩ := mem_add.mp hz
      obtain ⟨i,hi,c⟩ := mem_image.mp gl
      have al := (mem_filter.mp hi).2.2
      have b := delay ha (hU _ he).1 (hU _ he).2.2
      omega
    have sub : (B.image a + U) ∪ low.image a ⊆ S.image a :=
      union_subset (pack ha hU) (image_subset_image lb)
    have w := (card_le_card sub).trans card_image_le
    have cd := cauchy_davenport_add_of_linearOrder_isCancelAdd (nb.image a) ns
    rw [card_union_of_disjoint dif,card_image_of_injOn (verts ha).injOn] at w
    rw [card_image_of_injOn (verts ha).injOn] at cd
    omega
  rw [not_nonempty_iff_eq_empty.mp ns,card_empty]; omega

/-- The largest skip at step i is bounded by i forbidden distances
and at most i upward endpoints among earlier vertices. -/
lemma jump_bound {a : ℕ → ℕ} (ha : IsA118201 a) (i : ℕ) :
    Nat.dist (a (i+1)) (a i) ≤ 2*i+1 := by
  let d := fun j => Nat.dist (a (j+1)) (a j)
  have sub : Ico 1 (d i) ⊆ ((range i).image d) ∪
      ((range i).image (fun j => a j - a i)) := by
    intro e he
    obtain ⟨pos,lt⟩ := mem_Ico.mp he
    by_cases spent : UsedDiff a i e
    · obtain ⟨j,ji,h⟩ := spent
      exact mem_union.mpr (Or.inl (mem_image.mpr ⟨j,mem_range.mpr ji,h.symm⟩))
    have nf : ¬ Fresh a i (a i+e) :=
      fun fresh => lt.not_ge ((data ha i).1.2 (show Admissible a i e from ⟨pos,spent,Or.inr fresh⟩))
    unfold Fresh at nf
    push Not at nf
    obtain ⟨j,hj,h⟩ := nf
    have ji : j < i := lt_of_le_of_ne hj (fun g => by subst j; omega)
    exact mem_union.mpr (Or.inr (mem_image.mpr ⟨j,mem_range.mpr ji,by omega⟩))
  have b := ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add card_image_le card_image_le)
  rw [Nat.card_Ico,card_range] at b
  change d i ≤ 2*i+1
  omega

lemma square_bound {a : ℕ → ℕ} (ha : IsA118201 a) (i : ℕ) : a i ≤ i^2 := by
  induction i with
  | zero => rw [ha.1]; omega
  | succ i ih =>
    have h := jump_bound ha i
    rcases le_total (a (i+1)) (a i) with lo|hi
    · nlinarith
    rw [Nat.dist_comm,Nat.dist_eq_sub_of_le hi] at h
    have := Nat.sub_add_cancel hi
    nlinarith

lemma saved {a : ℕ → ℕ} (ha : IsA118201 a) {N u : ℕ} (size : 2*u^2 ≤ N) :
    3*((Icc 1 N) \ (range N).image (fun i => Nat.dist (a (i+1)) (a i))).card + u ≤ N+1 := by
  let d := fun i => Nat.dist (a (i+1)) (a i)
  have sub : range u ⊆ (range N).filter (fun i => d i ≤ N ∧ 2*a i ≤ N+1) := by
    intro i hi
    have lt := mem_range.mp hi
    have a1 : d i ≤ 2*i+1 := jump_bound ha i
    have a2 := square_bound ha i
    exact mem_filter.mpr ⟨mem_range.mpr (by nlinarith),by nlinarith, by nlinarith⟩
  have h := card_le_card sub
  rw [card_range] at h
  exact (Nat.add_le_add_left h _).trans (refined ha N)

/-- At a late visit to k+1, the next jump goes up. If k is still
missing two jumps later, there must be one of two explicit inversions.
Each inversion also locates a strictly earlier blocked upper vertex. -/
lemma inversion {a : ℕ → ℕ} (ha : IsA118201 a) {k t : ℕ}
    (hk : 0 < k) (late : 2*(k+1) ≤ t) (atop : a t = k+1)
    (miss : k ∉ Set.range a) :
    let d := fun i => Nat.dist (a (i+1)) (a i)
    a (t+1) = k+1+d t ∧
    ((∃ j < t, d j = d t+1 ∧ ∃ h < j, a h = a j+d t ∧ d h < d t) ∨
     (d (t+1) < d t ∧ ∃ h < t, a h = k+1+d (t+1) ∧ d h < d (t+1))) := by
  intro d
  have h : t+2 ≤ 2*d t := eventual_jump ha t
  have low : ¬DownOK a t (d t) := fun down => by have := down.1; omega
  have up : a (t+1) = k+1+d t := by
    have a1 : a (t+1) = a t + d t := ((data ha t).2.resolve_left (fun z => low z.1)).2
    omega
  refine ⟨up,?_⟩
  by_cases first : UsedDiff a t (d t+1)
  · obtain ⟨j,hj,e⟩ := first
    have b := blocked ha hj (data ha t).1.1.1 (data ha t).1.1.2.1
      (by change d t < d j; change d t+1 = d j at e; omega)
    exact Or.inl ⟨j,hj,e.symm,b⟩
  have unused : ¬UsedDiff a (t+1) (a (t+1)-k) := by
    rw [show a (t+1)-k = d t+1 by omega]
    rintro ⟨j,hj,g⟩
    rcases (show j ≤ t by omega).eq_or_lt with eq|lt
    · subst j; change d t+1 = d t at g; omega
    · exact first ⟨j,lt,g⟩
  have small : d (t+1) < d t+1 := by
    by_contra! g
    apply miss
    exact cover ha hk (by omega : k < a (t+1)) (by change a (t+1) ≤ k+d (t+1); omega) unused
  have ne : d (t+1) ≠ d t := fun g => Nat.succ_ne_self _ (edges ha g)
  have less : d (t+1) < d t := by omega
  obtain ⟨j,lt,e,b⟩ := blocked ha (by omega : t < t+1)
    (data ha (t+1)).1.1.1 (data ha (t+1)).1.1.2.1 less
  exact Or.inr ⟨less,j,lt,by rw [atop] at e;exact e,b⟩

/- A candidate for k is an unspent distance from the current vertex
to k, no larger than the next jump. Only vertices with an already
visited neighbour k+1 need to be tested. Late visits to that neighbour
need testing only at inversions. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA118201 a → ∀ k t : ℕ, 0 < k → a t = k+1 →
    t < 2*(k+1) → Fresh a (2*(k+1)) k →
    ∃ n : ℕ, 2*(k+1) ≤ n ∧ k < a n ∧ n+2 ≤ 2*(a n-k) ∧
      a n ≤ k + Nat.dist (a (n+1)) (a n) ∧ ¬ UsedDiff a n (a n-k)

def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA118201 a → ∀ k t : ℕ, 0 < k → a t = k+1 →
    2*(k+1) ≤ t → Fresh a (2*(k+1)) k →
    let d := fun i => Nat.dist (a (i+1)) (a i)
    a (t+1) = k+1+d t →
    ((∃ j < t, d j = d t+1 ∧ ∃ h < j, a h = a j+d t ∧ d h < d t) ∨
     (d (t+1) < d t ∧ ∃ h < t, a h = k+1+d (t+1) ∧ d h < d (t+1))) →
    ∃ n : ℕ, 2*(k+1) ≤ n ∧ k < a n ∧ n+2 ≤ 2*(a n-k) ∧
      a n ≤ k + d n ∧ ¬ UsedDiff a n (a n-k)

/-- After the initial window, every visit to k has to be a downward
step. Thus these candidate tests do not strengthen the conjecture. -/
lemma late_hit {a : ℕ → ℕ} (ha : IsA118201 a) {k : ℕ}
    (notYet : Fresh a (2*(k+1)) k) (hit : k ∈ Set.range a) :
    ∃ n : ℕ, 2*(k+1) ≤ n ∧ k < a n ∧ n+2 ≤ 2*(a n-k) ∧
      a n ≤ k + Nat.dist (a (n+1)) (a n) ∧ ¬ UsedDiff a n (a n-k) := by
  obtain ⟨m,hm⟩ := hit
  have after : 2*(k+1) < m := lt_of_not_ge (fun le => notYet _ le hm)
  obtain _|n := m
  · omega
  have large := eventual_jump ha n
  obtain ⟨h,alt⟩ := data ha n
  have eq : a n = k+Nat.dist (a (n+1)) (a n) := by
    rcases alt with ⟨ok,e⟩|⟨_,e⟩
    · have := ok.1; omega
    · omega
  refine ⟨n,by omega,by omega,by omega,by omega,?_⟩
  rw [show a n-k = Nat.dist (a (n+1)) (a n) by omega]
  exact h.1.2.1

lemma necessary (surj : ∀ a : ℕ → ℕ, IsA118201 a → ∀ k, k ∈ Set.range a) : H1 ∧ H2 := by
  constructor
  · intro a ha k t _ _ _ fr
    exact late_hit ha fr (surj a ha k)
  · intro a ha k t _ _ _ fr _ _ _
    exact late_hit ha fr (surj a ha k)

lemma descent (early : H1) (late : H2) {a : ℕ → ℕ} (ha : IsA118201 a) {k : ℕ}
    (up : k+1 ∈ Set.range a) : k ∈ Set.range a := by
  obtain ⟨t,atop⟩ := up
  by_contra miss
  have hk : 0 < k := Nat.pos_of_ne_zero (fun eq => miss ⟨0,ha.1.trans eq.symm⟩)
  have fr : Fresh a (2*(k+1)) k := fun i _ e => miss ⟨i,e⟩
  by_cases lt : t < 2*(k+1)
  · obtain ⟨n,_,lo,_,hi,un⟩ := early a ha k t hk atop lt fr
    exact miss (cover ha hk lo hi un)
  obtain ⟨higher,inv⟩ := inversion ha hk (by omega : 2*(k+1) ≤ t) atop miss
  obtain ⟨n,_,lo,_,hi,un⟩ := late a ha k t hk atop (by omega) fr higher inv
  exact miss (cover ha hk lo hi un)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a118201.main := by
  intro h1 h2 a ha k
  have big : ∃ i, k ≤ a i := by
    by_contra! h
    have sub : (range (k+1)).image a ⊆ range k := by
      intro y hy
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact mem_range.mpr (h j)
    have b := card_le_card sub
    rw [card_image_of_injOn (verts ha).injOn,card_range,card_range] at b
    omega
  obtain ⟨i,le⟩ := big
  obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le le
  have back (s : ℕ) (hs : k+s ∈ Set.range a) : k ∈ Set.range a := by
    induction s with
    | zero => exact hs
    | succ s ih => exact ih (descent h1 h2 ha hs)
  exact back j ⟨i,eq⟩

end OMA.R_oeis_a118201_R3
