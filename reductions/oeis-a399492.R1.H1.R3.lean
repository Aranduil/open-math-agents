import OMAReductions.R_oeis_a399492_R1

/-!
# Short returns of a small gap in A399492

Source: Paul Agyemang, https://oeis.org/A399492
Credit: @winsid96

Write g(i) = a(i+1) − a(i). Among the first L² gaps, mark each i with
g(i) = D. Keep i if both neighboring gaps exceed L and the next mark j
is within L steps. The increase g(j+1) − g(i+1) is one plus the number
of pairs at distance D with both indices in [i+1,j].

H1 counts the kept marks with increase one. H2 counts those for which
the shortest such pair spans at least three gaps. For the missing case
of two gaps, the first summand identifies the mark. Indeed, a repeated
first summand would give a repeated ordered pair of consecutive gaps.

The unconditional remainder bound is 3L + D + 4. The two linear estimates
are open and together are equivalent to the small-gap hypothesis of R1.
-/

namespace OMA.R_oeis_a399492_R1_H1_R3

open Finset
open scoped Classical

section

/-- Count a distance D before and after a return to a gap of that size.
Only the returning edge itself and intervals strictly between the two
edges can be new. -/
lemma inside (b : ℕ → ℕ) (hb : StrictMono b) {i j D : ℕ} (lt : i < j)
    (h : b (i+1)-b i = D) (e : b (j+1)-b j = D) :
    let P := fun n : ℕ => ((range (n+1)) ×ˢ (range (n+1))).filter
      (fun z : ℕ × ℕ => z.1 < z.2 ∧ b z.2 - b z.1 = D)
    let I := Icc (i+1) j
    (P (j+1)).card = (P (i+1)).card+1+
      ((I ×ˢ I).filter (fun z : ℕ × ℕ => z.1 < z.2 ∧ b z.2 - b z.1 = D)).card := by
  intro P I
  let U := (I ×ˢ I).filter (fun z : ℕ × ℕ => z.1 < z.2 ∧ b z.2 - b z.1 = D)
  have join : P (j+1) = insert (j,j+1) (P (i+1) ∪ U) := by
    ext ⟨x,y⟩
    simp only [P,U,I,mem_insert,mem_union,mem_filter,mem_product,mem_range,mem_Icc,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx,hy⟩,a,c⟩
      by_cases old : y ≤ i+1
      · exact Or.inr (Or.inl ⟨⟨by omega,by omega⟩,a,c⟩)
      by_cases top : y = j+1
      · have u := hb a
        have v := hb (Nat.lt_succ_self j)
        exact Or.inl ⟨hb.injective (by rw [top] at u c;omega),top⟩
      have start : i < x := by
        by_contra! fail
        have u := hb.monotone fail
        have v := hb (show i+1 < y by omega)
        have w := hb (show i < i+1 by omega)
        omega
      exact Or.inr (Or.inr ⟨⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩,a,c⟩)
    · rintro (⟨rfl,rfl⟩|⟨⟨_,hy⟩,a,c⟩|⟨⟨_,_,hy⟩,a,c⟩)
      · exact ⟨⟨by omega,by omega⟩,by omega,e⟩
      · exact ⟨⟨by omega,by omega⟩,a,c⟩
      · exact ⟨⟨by omega,by omega⟩,a,c⟩
  have dis : Disjoint (P (i+1)) U := by
    rw [disjoint_left]
    intro z hz hu
    simp only [P,U,I,mem_filter,mem_product,mem_range,mem_Icc] at hz hu
    omega
  have fresh : (j,j+1) ∉ P (i+1) ∪ U := by
    simp only [P,U,I,mem_union,mem_filter,mem_product,mem_range,mem_Icc]
    omega
  rw [join,card_insert_of_notMem fresh,card_union_of_disjoint dis]
  exact Nat.add_right_comm _ _ _

end

section

/-- At most one isolated start in each block of L indices. -/
lemma sparse (S : Finset ℕ) {L : ℕ} (pos : 0 < L)
    (bd : ∀ i ∈ S, i < L^2)
    (sep : ∀ i ∈ S, ∀ k ∈ S, i < k → i+L < k) :
    S.card ≤ L := by
  have inc : ∀ i ∈ S, ∀ k ∈ S, i < k → i/L < k/L := by
    intro i hi k hk lt
    have := sep i hi k hk lt
    have := Nat.mod_lt k pos
    have := Nat.div_add_mod k L
    have := Nat.div_add_mod i L
    by_contra! ge
    have := Nat.mul_le_mul_left L ge
    omega
  rw [← card_range L]
  apply card_le_card_of_injOn (fun i => i/L)
  · intro i hi
    change i/L ∈ range L
    rw [mem_range,Nat.div_lt_iff_lt_mul pos,← sq]
    exact bd i hi
  · intro i hi k hk heq
    rcases lt_trichotomy i k with h|h|h
    · exact False.elim ((inc i hi k hk h).ne heq)
    · exact h
    · exact False.elim ((inc k hk i hi h).ne heq.symm)

/-- Disjoint interiors containing a sum of two successive gaps can be
charged to the first summand. Equal first summands force equal successors,
which is impossible at two different indices. -/
lemma two_charge (g : ℕ → ℕ)
    (row : ∀ i k, i < k → g i = g k → g (i+1) < g (k+1))
    (S : Finset ℕ) {D : ℕ}
    (wit : ∀ i ∈ S, ∃ x, i < x ∧ g x + g (x+1) = D ∧ ∀ k ∈ S, i < k → x < k) :
    S.card ≤ D+1 := by
  choose! x hx using wit
  have diff : ∀ i ∈ S, ∀ k ∈ S, i < k → g (x i) ≠ g (x k) := by
    intro i hi k hk lt eq
    obtain ⟨_,si,ei⟩ := hx i hi
    obtain ⟨sk,ek,_⟩ := hx k hk
    have := row _ _ ((ei k hk lt).trans sk) eq
    omega
  rw [← card_range (D+1)]
  apply card_le_card_of_injOn (fun i => g (x i))
  · intro i hi
    have := (hx i hi).2.1
    change g (x i) ∈ range (D+1)
    exact mem_range.mpr (by omega)
  · intro i hi k hk eq
    rcases lt_trichotomy i k with h|h|h
    · exact False.elim (diff i hi k hk h eq)
    · exact h
    · exact False.elim (diff k hk i hi h eq.symm)

end

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f0497009ad166e5ded737eb116be52646655415a/proofs/oeis-a399492.R1.H1.R1.H1.lean#L16-L75 (via LTS Wiki)
-- Credit: @Falcury
-- Source: https://oeis.org/A399492 (Paul Agyemang)
-- Credit: @masmt555 for the recurrence and strict-increase argument in R1.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/124713
-- Credit: @inho6019-star for the named lemmas through step, adapted from R1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/proofs/oeis-a399492.R2.H1.R1.H1.R1.H1.lean#L19-L84 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/proofs/oeis-a399492.R2.H1.R1.H1.R1.H1.lean#L85-L97 (via LTS Wiki)
open OMA.S_oeis_a399492

lemma size_prefix (n : ℕ) : (termsThrough n).size=n+1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|_|n
    · rfl
    · rfl
    · simpa only [termsThrough,Array.size_push] using congrArg (·+1) (ih (n+1) (by omega))

lemma old_value (n i : ℕ) (hi : i≤n) :
    (termsThrough (n+1))[i]! = (termsThrough n)[i]! := by
  cases n with
  | zero => have : i=0 := by omega
            subst i; rfl
  | succ n =>
    have in0 : i<(termsThrough (n+1)).size := by rw [size_prefix]; omega
    have in1 : i<(termsThrough (n+2)).size := by rw [size_prefix]; omega
    rw [getElem!_pos (termsThrough (n+2)) i in1,getElem!_pos (termsThrough (n+1)) i in0]
    simp only [termsThrough,Array.getElem_push_lt in0]

lemma prefix_eq (n i : ℕ) (hi : i≤n) : (termsThrough n)[i]! = a i := by
  induction n with
  | zero =>
    obtain rfl : i=0 := by omega
    rfl
  | succ n ih =>
    by_cases lt : i≤n
    · exact (old_value n i lt).trans (ih lt)
    · obtain rfl : i=n+1 := by omega
      rfl

lemma next_eq (n : ℕ) :
    let gap := fun i : ℕ => a (i+1)-a i
    let pairs := fun n D : ℕ => ((range (n+1)) ×ˢ (range (n+1))).filter
      fun z : ℕ × ℕ => z.1 < z.2 ∧ a z.2 - a z.1 = D
    a (n+1+1) = a (n+1)+1+(pairs (n+1) (gap n)).card := by
  intro gap pairs
  let A := termsThrough (n+1)
  let x := A[n+1]!
  let D := x-A[n]!
  let source := ((range (n+2)) ×ˢ (range (n+2))).filter fun z : ℕ×ℕ => z.1<z.2 ∧ A[z.2]!-A[z.1]! = D
  have heq : source=pairs (n+1) (gap n) := by
    ext z
    simp only [source,pairs,mem_filter,mem_product,mem_range]
    apply and_congr_right
    rintro ⟨h1,h2⟩
    simp only [A,x,D,gap,prefix_eq (n+1) _ (by omega : z.1≤n+1),
      prefix_eq (n+1) _ (by omega : z.2≤n+1),
      prefix_eq (n+1) _ le_rfl,prefix_eq (n+1) n (by omega)]
  have hs : A.size=n+2 := size_prefix _
  change (A.push (x+1+source.card))[n+2]! = _
  have hn : n+2<(A.push (x+1+source.card)).size := by simp [hs]
  rw [getElem!_pos (A.push (x+1+source.card)) (n+2) hn]
  simp only [Array.getElem_push,hs,lt_self_iff_false,heq]
  rfl

lemma increasing : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  rintro (_|n)
  · change 0 < 1
    decide
  · have h := next_eq n
    dsimp only at h
    omega

/-- Successors increase strictly. Every increase larger than one
forces a representation wholly inside the return interval. -/
lemma rises (i j : ℕ) (lt : i < j) (eq : a (i+1)-a i = a (j+1)-a j) :
    let g := fun n : ℕ => a (n+1)-a n
    g (i+1) < g (j+1) ∧
      (g (j+1) = g (i+1)+1 ∨
        ∃ x y, i+1 ≤ x ∧ x < y ∧ y ≤ j ∧ a y - a x = g i) := by
  intro g
  have hi := next_eq i
  have hj := next_eq j
  have inc := inside a increasing lt (D := g i) rfl eq.symm
  dsimp only [g] at hi hj inc ⊢
  rw [← eq] at hj
  constructor
  · omega
  by_cases unit : a (j+1+1)-a (j+1) = a (i+1+1)-a (i+1)+1
  · exact Or.inl unit
  right
  let I := Icc (i+1) j
  let U := (I ×ˢ I).filter (fun z : ℕ × ℕ => z.1 < z.2 ∧ a z.2 - a z.1 = a (i+1)-a i)
  have pos : 0 < U.card := by
    unfold U I
    omega
  obtain ⟨⟨x,y⟩,h⟩ := card_pos.mp pos
  simp only [U,I,mem_filter,mem_product,mem_Icc] at h
  exact ⟨x,y,h.1.1.1,h.2.1,h.1.2.2,h.2.2⟩

end

section

/-- Except for at most 2L+3 visits the two gaps neighboring D
are both larger than L. At the left boundary count index zero separately. -/
lemma low_neighbors (g : ℕ → ℕ)
    (row : ∀ i k, i < k → g i = g k → g (i+1) < g (k+1))
    {D L : ℕ} (S : Finset ℕ) (same : ∀ i ∈ S, g i = D) :
    (S.filter fun i => ¬(0 < i ∧ L < g (i-1) ∧ L < g (i+1))).card ≤ 2*L+3 := by
  have uniq : ∀ x y, g x = g y → g (x+1) = g (y+1) → x = y := by
    intro x y e f
    rcases lt_trichotomy x y with h|h|h
    · exact False.elim ((row x y h e).ne f)
    · exact h
    · exact False.elim ((row y x h e.symm).ne f.symm)
  let P := S.filter (fun i => 0 < i ∧ g (i-1) ≤ L)
  let Q := S.filter (fun i => g (i+1) ≤ L)
  have lp : P.card ≤ (range (L+1)).card := by
    apply card_le_card_of_injOn (fun i => g (i-1))
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2.2)
    · intro i hi k hk eq
      obtain ⟨is,ip,_⟩ := mem_filter.mp hi
      obtain ⟨ks,kp,_⟩ := mem_filter.mp hk
      have h := uniq (i-1) (k-1) eq (by
        rw [Nat.sub_add_cancel ip,Nat.sub_add_cancel kp,same i is,same k ks])
      omega
  have lq : Q.card ≤ (range (L+1)).card := by
    apply card_le_card_of_injOn (fun i => g (i+1))
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)
    · intro i hi k hk eq
      exact uniq i k ((same i (mem_filter.mp hi).1).trans (same k (mem_filter.mp hk).1).symm) eq
  have cover : (S.filter fun i => ¬(0 < i ∧ L < g (i-1) ∧ L < g (i+1))) ⊆
      {0} ∪ P ∪ Q := by
    intro i hi
    simp only [P,Q,mem_union,mem_filter,mem_singleton] at hi ⊢
    exact or_iff_not_imp_left.mpr fun h => ⟨hi.1,by
      have hp : i ≠ 0 := fun he => h (Or.inl he)
      have hg : L < g (i-1) := by
        by_contra! hl
        exact h (Or.inr ⟨hi.1,by omega,hl⟩)
      exact le_of_not_gt fun ht => hi.2 ⟨by omega,hg,ht⟩⟩
  have := card_le_card cover
  have hpq := card_union_le ({0} : Finset ℕ) P
  have := card_union_le ({0} ∪ P) Q
  rw [card_range] at lp lq
  rw [card_singleton] at hpq
  omega

end

section

open OMA.S_oeis_a399492

/-- For consecutive D edges a new interior pair cannot itself
be a D edge. Take a length-two witness first if there is one. -/
lemma split_return {L D i j : ℕ} :
    let g := fun n : ℕ => a (n+1)-a n
    let V := (range (L^2)).filter (fun r => g r = D)
    i ∈ V → j ∈ V → i < j → (∀ k ∈ V, i < k → j ≤ k) →
      g (j+1) = g (i+1)+1 ∨
      (∃ x, i < x ∧ g x + g (x+1) = D ∧ ∀ k ∈ V, i < k → x < k) ∨
      ((∀ x, i < x → x+2 ≤ j → g x + g (x+1) ≠ D) ∧
       ∃ x y, i < x ∧ x+3 ≤ y ∧ y ≤ j ∧ a y-a x = D) := by
  intro g V hi hj lt first
  have di : g i = D := (mem_filter.mp hi).2
  obtain ⟨rj,dj⟩ := mem_filter.mp hj
  rcases (rises i j lt (di.trans dj.symm)).2 with unit|⟨x,y,sx,xy,yj,h⟩
  · exact Or.inl unit
  right
  by_cases pair : ∃ z, i < z ∧ z+2 ≤ j ∧ g z + g (z+1) = D
  · obtain ⟨z,iz,zj,sum⟩ := pair
    exact Or.inl ⟨z,iz,sum,fun k hk ik => by have := first k hk ik; omega⟩
  right
  refine ⟨fun z iz zj sum => pair ⟨z,iz,zj,sum⟩,x,y,sx,?_,yj,h.trans di⟩
  have single : y ≠ x+1 := by
    intro eq
    subst y
    have hx : x ∈ V := mem_filter.mpr ⟨mem_range.mpr (lt_trans (by omega) (mem_range.mp rj)),h.trans di⟩
    have := first x hx sx
    omega
  have double : y ≠ x+2 := by
    intro eq
    subst y
    apply pair
    refine ⟨x,sx,yj,?_⟩
    have len := h.trans di
    have ax := increasing (show x < x+1 by omega)
    have ay := increasing (show x+1 < x+2 by omega)
    change (a (x+1)-a x)+(a (x+2)-a (x+1)) = D
    omega
  omega

end

section

open OMA.S_oeis_a399492

/-- The two specified counts leave at most 3L + D + 4 visits unaccounted for. -/
lemma remainder {L D : ℕ} (pos : 0 < L) :
    let g := fun n : ℕ => a (n+1)-a n
    let V := (range (L^2)).filter (fun r => g r = D)
    let high := fun i : ℕ => 0 < i ∧ L < g (i-1) ∧ L < g (i+1)
    let near := fun i j : ℕ =>
      j ∈ V ∧ i < j ∧ j ≤ i+L ∧ ∀ k ∈ V, i < k → j ≤ k
    let U := (V.filter fun i => high i ∧ ∃ j, near i j ∧ g (j+1) = g (i+1)+1)
    let W := (V.filter fun i => high i ∧ ∃ j, near i j ∧
      (∀ x, i < x → x+2 ≤ j → g x + g (x+1) ≠ D) ∧
      ∃ x y, i < x ∧ x+3 ≤ y ∧ y ≤ j ∧ a y-a x = D)
    V.card ≤ U.card + W.card + (3*L+D+4) := by
  intro g V high near U W
  let A := V.filter fun i => ∀ j ∈ V, i < j → i+L < j
  let B := V.filter fun i => ¬high i
  let Q := V.filter fun i => ∃ x, i < x ∧ g x + g (x+1) = D ∧ ∀ k ∈ V, i < k → x < k
  have row : ∀ i k, i < k → g i = g k → g (i+1) < g (k+1) :=
    fun i k lt eq => (rises i k lt eq).1
  have na : A.card ≤ L := by
    apply sparse A pos
    · exact fun i hi => mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1
    · exact fun i hi k hk => (mem_filter.mp hi).2 k (mem_filter.mp hk).1
  have nb : B.card ≤ 2*L+3 :=
    low_neighbors g row (D := D) V (fun i hi => (mem_filter.mp hi).2)
  have nq : Q.card ≤ D+1 := by
    apply two_charge g row Q
    intro i hi
    obtain ⟨x,ix,sum,before⟩ := (mem_filter.mp hi).2
    exact ⟨x,ix,sum,fun k hk => before k (mem_filter.mp hk).1⟩
  have cover : V ⊆ (U ∪ W) ∪ ((A ∪ B) ∪ Q) := by
    intro i hi
    simp only [mem_union]
    by_cases slow : ∀ j ∈ V, i < j → i+L < j
    · exact Or.inr (Or.inl (Or.inl (mem_filter.mpr ⟨hi,slow⟩)))
    by_cases large : high i
    case neg => exact Or.inr (Or.inl (Or.inr (mem_filter.mpr ⟨hi,large⟩)))
    push Not at slow
    obtain ⟨r,hr,ir,small⟩ := slow
    let T := V.filter (fun k => i < k)
    have nt : T.Nonempty := ⟨r,mem_filter.mpr ⟨hr,ir⟩⟩
    let j := T.min' nt
    obtain ⟨hj,ij⟩ := mem_filter.mp (T.min'_mem nt)
    have first : ∀ k ∈ V, i < k → j ≤ k :=
      fun k hk ik => min'_le T k (mem_filter.mpr ⟨hk,ik⟩)
    have next : near i j := ⟨hj,ij,(first r hr ir).trans small,first⟩
    rcases split_return (L := L) (D := D) hi hj ij first with unit|pair|long
    · exact Or.inl (Or.inl (mem_filter.mpr ⟨hi,large,j,next,unit⟩))
    · exact Or.inr (Or.inr (mem_filter.mpr ⟨hi,pair⟩))
    · exact Or.inl (Or.inr (mem_filter.mpr ⟨hi,large,j,next,long⟩))
  have := card_le_card cover
  have := card_union_le U W
  have := card_union_le A B
  have := card_union_le (A ∪ B) Q
  have := card_union_le (U ∪ W) ((A ∪ B) ∪ Q)
  omega

end

open OMA.S_oeis_a399492

/-- Count short consecutive returns with two large neighbors at the
start and the smallest possible increase of the successor. -/
def H1 : Prop :=
  let g := fun n : ℕ => a (n+1)-a n
  ∃ C : ℕ, ∀ L : ℕ, 0 < L → ∀ D ≤ L,
    let V := (range (L^2)).filter (fun r => g r = D)
    let high := fun i : ℕ => 0 < i ∧ L < g (i-1) ∧ L < g (i+1)
    let near := fun i j : ℕ =>
      j ∈ V ∧ i < j ∧ j ≤ i+L ∧ ∀ k ∈ V, i < k → j ≤ k
    (V.filter fun i => high i ∧ ∃ j, near i j ∧ g (j+1) = g (i+1)+1).card ≤ C*L

/-- Count short consecutive returns with the same neighbor condition
where the shortest interior representation of D uses at least three gaps.
An interior representation is required to exist. -/
def H2 : Prop :=
  let g := fun n : ℕ => a (n+1)-a n
  ∃ C : ℕ, ∀ L : ℕ, 0 < L → ∀ D ≤ L,
    let V := (range (L^2)).filter (fun r => g r = D)
    let high := fun i : ℕ => 0 < i ∧ L < g (i-1) ∧ L < g (i+1)
    let near := fun i j : ℕ =>
      j ∈ V ∧ i < j ∧ j ≤ i+L ∧ ∀ k ∈ V, i < k → j ≤ k
    (V.filter fun i => high i ∧ ∃ j, near i j ∧
      (∀ x, i < x → x+2 ≤ j → g x + g (x+1) ≠ D) ∧
      ∃ x y, i < x ∧ x+3 ≤ y ∧ y ≤ j ∧ a y-a x = D).card ≤ C*L

theorem necessary : OMA.R_oeis_a399492_R1.H1 → H1 ∧ H2 := by
  rintro ⟨C,h⟩
  constructor
  · exact ⟨C,fun L p D d => (card_filter_le _ _).trans (h L p D d)⟩
  · exact ⟨C,fun L p D d => (card_filter_le _ _).trans (h L p D d)⟩

theorem main : H1 → H2 → OMA.R_oeis_a399492_R1.H1 := by
  rintro ⟨C,h⟩ ⟨B,b⟩
  refine ⟨C+B+8,fun L p D d => ?_⟩
  have u := h L p D d
  have w := b L p D d
  have all := remainder (D := D) p
  dsimp only at u w all
  rw [Nat.add_mul,Nat.add_mul]
  omega

end OMA.R_oeis_a399492_R1_H1_R3
