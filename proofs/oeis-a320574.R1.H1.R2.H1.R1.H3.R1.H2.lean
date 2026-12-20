import OMAReductions.R_oeis_a320574_R1_H1_R2_H1_R1_H3_R1

/-
# A four-distance gain for every fixed-point-free involution of size at least 1096

For n at least 20001, order the rows by their quadratic weight. The
nineteenth weight gives six anchors in one corner, up to turning the
board by 180 degrees. At most nine transposition orbits have smaller
weight. These orbits control the number of relevant old distances.

For small anchor depths test two boundary arms, then use uniqueness
of the unordered pair of short deficits. For larger depths bound the
second moment on a triangle. At the largest scale we narrow the slope
interval. Primitive directions of even height have even step size, so
half their index pairs can be removed.

For 1096 through 20000 use a boundary row and 85 intervals. The scale
is one, two or three. Old representations of a rescaled label have both
legs divisible by the scale. Band certificates are shared by intervals.
The kernel checks all 1560 counts in 117 distance bands.

The corner argument develops our proof in #326438. The original
geometric framework is by mathceo (H3 at ae64b809011b9fbc8f57f377d4f4c5124d81e137),
also used in scsa007316's #257541. Some definitions and geometric lemmas
are adapted from those sources under Apache 2.0. The second part credits
the source of its boundary-row method below. ChatGPT 6.3 Astra Pro
suggested the six-anchor moment argument and independently examined
the finite range. Codex and its subagents derived the thresholds, built
the certificates, formalized the proof and independently recounted them.
-/

noncomputable section
namespace H2UniformCorners

private theorem square_mod_two (z : ℤ) : z^2 % 2 = z % 2 := by
  rw [pow_two, Int.mul_emod]
  have h : z % 2 = 0 ∨ z % 2 = 1 := by omega
  rcases h with h | h <;> simp [h]

theorem deficit_sum_parity (N a b : ℤ) :
    ((N-a)^2+(N-b)^2) % 2 = (a+b) % 2 := by
  rw [Int.add_emod, square_mod_two, square_mod_two]
  omega

/-- The sum of deficits and the color determine the unordered coordinates. -/
theorem ordered_coordinates (N a b c d : ℤ) (sums : a+b = c+d)
    (colors : (N-a)^2+(N-b)^2 = (N-c)^2+(N-d)^2) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rw [show b = c+d-a by omega] at colors
  have prod : (a-c)*(a-d) = 0 := by nlinarith only [colors]
  rcases mul_eq_zero.mp prod with h | h
  · left; omega
  · right; omega

/-- A fixed color in a deficit-sum interval of width h occupies at most
h+2 lattice points. The coding assigns the two possible orders of each sum
to adjacent integer slots. Consecutive eligible sums differ by at least two. -/
theorem circle_points (S : Finset (ℕ × ℕ)) (N lo hi : ℕ) (color : ℤ)
    (bounds : ∀ p ∈ S, lo ≤ p.1+p.2 ∧ p.1+p.2 ≤ hi)
    (norm : ∀ p ∈ S, ((N:ℤ)-p.1)^2+((N:ℤ)-p.2)^2 = color) :
    S.card ≤ hi-lo+2 := by
  let code (p : ℕ × ℕ) := p.1+p.2-lo + if p.1 ≤ p.2 then 0 else 1
  suffices S.card ≤ (Finset.range (hi-lo+2)).card by simpa using this
  apply Finset.card_le_card_of_injOn code
  · intro p hp
    apply Finset.mem_range.mpr
    obtain ⟨hl, hh⟩ := bounds p hp
    dsimp [code]
    split <;> omega
  · intro p hp q hq heq
    have bp := bounds p hp
    have bq := bounds q hq
    have eqNorm := (norm p hp).trans (norm q hq).symm
    have eqParity : ((p.1:ℤ)+p.2)%2 = ((q.1:ℤ)+q.2)%2 := by
      rw [← deficit_sum_parity N p.1 p.2, ← deficit_sum_parity N q.1 q.2, eqNorm]
    dsimp [code] at heq
    split at heq <;> split at heq
    all_goals
      have sums : (p.1:ℤ)+p.2 = (q.1:ℤ)+q.2 := by omega
      rcases ordered_coordinates N p.1 p.2 q.1 q.2 sums eqNorm with h | h <;>
        apply Prod.ext <;> omega

end H2UniformCorners
end

noncomputable section
namespace H2Counting

open Finset

variable {X A C : Type*} [LinearOrder A] [DecidableEq C]

def pairs (a : Finset A) := (a ×ˢ a).filter (fun p => p.1 < p.2)

def ties (a : Finset A) (f : A → C) :=
  (pairs a).filter (fun p => f p.1 = f p.2)

theorem distinct_plus_ties (a : Finset A) (f : A → C) :
    a.card ≤ (a.image f).card + (ties a f).card := by
  induction a using Finset.induction_on with
  | empty => simp
  | @insert x a hx ih =>
    have mono : ties a f ⊆ ties (insert x a) f := by
      intro p h
      simp only [ties, pairs, mem_filter, mem_product, mem_insert] at *
      exact ⟨⟨⟨Or.inr h.1.1.1, Or.inr h.1.1.2⟩, h.1.2⟩, h.2⟩
    rw [card_insert_of_notMem hx, image_insert]
    by_cases ex : f x ∈ a.image f
    · rw [insert_eq_of_mem ex]
      obtain ⟨y, hy, eq⟩ := mem_image.mp ex
      have hxy : x ≠ y := fun e => hx (e.symm ▸ hy)
      have strict : ties a f ⊂ ties (insert x a) f := by
        refine ⟨mono, ?_⟩
        intro sub
        rcases lt_or_gt_of_ne hxy with lt | gt
        · have h := sub (show (x,y) ∈ ties (insert x a) f by simp [ties, pairs, lt, hy, eq])
          exact hx (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).1
        · have h := sub (show (y,x) ∈ ties (insert x a) f by simp [ties, pairs, gt, hy, eq])
          exact hx (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).2
      have := card_lt_card strict
      omega
    · rw [card_insert_of_notMem ex]
      have := card_le_card mono
      omega

private theorem count_by_columns {Y : Type*} (s : Finset X) (t : Finset Y)
    (p : X → Y → Prop) [DecidableRel' : ∀ x y, Decidable (p x y)]
    (b : ℕ) (cap : ∀ y ∈ t, (s.filter (fun x => p x y)).card ≤ b) :
    ∑ x ∈ s, (t.filter (p x)).card ≤ t.card * b := by
  calc
    _ = ∑ x ∈ s, ∑ y ∈ t, if p x y then 1 else 0 := by simp
    _ = ∑ y ∈ t, (s.filter (fun x => p x y)).card := by rw [sum_comm]; simp
    _ ≤ ∑ _y ∈ t, b := sum_le_sum cap
    _ = _ := by simp

/-- At a candidate cell x, f x gives the color of each anchor.
    A fixed anchor has at most B old hits. A fixed pair
    of anchors ties at most L times. The budget forces four fresh colors. -/
theorem exists_four (s : Finset X) (a : Finset A) (old : Finset C)
    (f : X → A → C) (B L : ℕ)
    (circle : ∀ i ∈ a, (s.filter (fun x => f x i ∈ old)).card ≤ B)
    (line : ∀ p ∈ pairs a, (s.filter (fun x => f x p.1 = f x p.2)).card ≤ L)
    (budget : 3 * s.card + a.card * B + a.card.choose 2 * L < a.card * s.card) :
    ∃ x ∈ s, 4 ≤ (a.image (f x) \ old).card := by
  have totalOld := count_by_columns s a (fun x i => f x i ∈ old) B circle
  have totalTies : ∑ x ∈ s, (ties a (f x)).card ≤ a.card.choose 2 * L := by
    have h := count_by_columns s (pairs a) (fun x p => f x p.1 = f x p.2) L line
    rw [show (pairs a).card = a.card.choose 2 from card_product_filter_lt] at h
    exact h
  by_contra! bad
  have one (x : X) (hx : x ∈ s) :
      a.card ≤ 3 + (a.filter (fun i => f x i ∈ old)).card + (ties a (f x)).card := by
    have hsub : a.image (f x) ∩ old ⊆ (a.filter (fun i => f x i ∈ old)).image (f x) := by
      intro c hc
      obtain ⟨hmem, hold⟩ := mem_inter.mp hc
      obtain ⟨i, hi, eq⟩ := mem_image.mp hmem
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, eq.symm ▸ hold⟩, eq⟩
    have hm := (card_le_card hsub).trans card_image_le
    have he := card_sdiff_add_card_inter (a.image (f x)) old
    have hd := distinct_plus_ties a (f x)
    have hb := bad x hx
    omega
  have tot := sum_le_sum one
  rw [sum_const, smul_eq_mul, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul,
    Nat.mul_comm s.card a.card, Nat.mul_comm s.card 3] at tot
  omega

end H2Counting
end

noncomputable section
namespace H2Bridge

open Finset H2Counting

def colors {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset ℤ :=
  (univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
    (fun p => ((p.1 : ℤ) - p.2)^2 + ((σ p.1 : ℤ) - σ p.2)^2)

def view {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) (i : Fin n) : ℤ :=
  ((p.1 : ℤ) - i)^2 + ((σ p.2 : ℤ) - σ i)^2

/-- Two different anchors can tie at most once in each candidate row. -/
theorem bisector_unique {n : ℕ} (σ : Equiv.Perm (Fin n)) {x y z i j : Fin n}
    (hne : i ≠ j) (h : view σ (x,y) i = view σ (x,y) j)
    (h' : view σ (x,z) i = view σ (x,z) j) : y = z := by
  dsimp only [view] at h h'
  have eq : ((σ y : ℤ) - σ z) * ((σ i : ℤ) - σ j) = 0 := by
    nlinarith only [h, h']
  rcases mul_eq_zero.mp eq with e | e
  · apply σ.injective
    apply Fin.ext
    exact_mod_cast (sub_eq_zero.mp e)
  · apply False.elim
    apply hne
    apply σ.injective
    apply Fin.ext
    exact_mod_cast (sub_eq_zero.mp e)

theorem bisector_bound {n : ℕ} (σ : Equiv.Perm (Fin n))
    (s : Finset (Fin n × Fin n)) {i j : Fin n} (hne : i ≠ j) :
    (s.filter (fun p => view σ p i = view σ p j)).card ≤ (s.image Prod.fst).card := by
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    exact mem_image_of_mem _ (mem_filter.mp hp).1
  · rintro ⟨x,y⟩ hp ⟨x',z⟩ hq he
    change x = x' at he
    subst x'
    exact Prod.ext rfl (bisector_unique σ hne (mem_filter.mp hp).2 (mem_filter.mp hq).2)

/-- The hypotheses still to be instantiated by the geometry. A cell (x,σ y)
    is encoded by (x,y). Only old colors seen from the candidate cells matter. -/
def certificate {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ (s : Finset (Fin n × Fin n)) (a : Finset (Fin n)) (old : Finset ℤ) (B L : ℕ),
    (∀ p ∈ s, p.1 ≠ p.2 ∧
      (∀ i : Fin n, (i = p.1 ∨ i = p.2) → ¬ (σ i = p.1 ∨ σ i = p.2))) ∧
    (∀ p ∈ s, ∀ i ∈ a, i ≠ p.1 ∧ i ≠ p.2) ∧
    (∀ p ∈ s, ∀ i ∈ a, view σ p i ∈ colors σ → view σ p i ∈ old) ∧
    (∀ i ∈ a, (s.filter (fun p => view σ p i ∈ old)).card ≤ B) ∧
    (∀ q ∈ pairs a, (s.filter (fun p => view σ p q.1 = view σ p q.2)).card ≤ L) ∧
    3 * s.card + a.card * B + a.card.choose 2 * L < a.card * s.card

theorem visible {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y i : Fin n)
    (hx : i ≠ x) (hy : i ≠ y) :
    view σ (x,y) i ∈ colors (σ * Equiv.swap x y) := by
  have e : (σ * Equiv.swap x y) i = σ i := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx hy]
  have ex : (σ * Equiv.swap x y) x = σ y := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  apply mem_image.mpr
  rcases lt_or_gt_of_ne hx with h | h
  · refine ⟨(i,x), by simp [h], ?_⟩
    dsimp only [view]
    rw [e, ex]
    ring
  · refine ⟨(x,i), by simp [h], ?_⟩
    dsimp only [view]
    rw [ex, e]

theorem certified_swap {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : certificate σ) :
    ∃ x y : Fin n, x ≠ y ∧
      (∀ i : Fin n, (i = x ∨ i = y) → ¬ (σ i = x ∨ σ i = y)) ∧
      4 ≤ (colors (σ * Equiv.swap x y) \ colors σ).card := by
  obtain ⟨s, a, old, B, L, good, fixed, cover, circle, line, budget⟩ := h
  have tiesCap (ij : Fin n × Fin n) (hij : ij ∈ pairs a) :
      (s.filter (fun p => view σ p ij.1 = view σ p ij.2)).card ≤ L :=
    line ij hij
  obtain ⟨⟨x,y⟩, hv, gain⟩ := exists_four s a old (view σ) B L circle tiesCap budget
  refine ⟨x, y, (good _ hv).1, (good _ hv).2, gain.trans (card_le_card ?_)⟩
  intro c hc
  obtain ⟨hm, hn⟩ := mem_sdiff.mp hc
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
  obtain ⟨hx, hy⟩ := fixed _ hv i hi
  exact mem_sdiff.mpr ⟨visible σ x y i hx hy, fun hold => hn (cover _ hv i hi hold)⟩

end H2Bridge
end

def FixedFreePairing20 {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  (∀ i, p (p i) = i) ∧ ∀ i, p i ≠ i


namespace H2CornerAnchors
open Finset

variable {N : ℕ}

def weight (σ : Equiv.Perm (Fin (N+1))) (i : Fin (N+1)) : ℤ :=
  (i:ℤ)*(N-i)+(σ i:ℤ)*(N-σ i)

def edge (σ : Equiv.Perm (Fin (N+1))) (i j : Fin (N+1)) : ℤ :=
  ((i:ℤ)-j)^2+((σ i:ℤ)-σ j)^2

def highColors (σ : Equiv.Perm (Fin (N+1))) (t : ℤ) : Finset ℤ :=
  ((univ : Finset (Fin (N+1) × Fin (N+1))).filter (fun p =>
    p.1 < p.2 ∧ 2*(N:ℤ)^2-4*t < edge σ p.1 p.2)).image (fun p => edge σ p.1 p.2)

namespace RankSix

private theorem rev_coord (i : Fin (N+1)) : (i.rev:ℤ) = N-i := by
  have h : i.rev.val+i.val=N := by rw [Fin.val_rev]; have := i.isLt; omega
  omega

private theorem rev_inj : Function.Injective (Fin.rev : Fin (N+1) → Fin (N+1)) := by
  intro i j e
  simpa only [Fin.rev_rev] using congrArg Fin.rev e

/-- Each orbit of an involution on a stable subset has one smaller member. -/
theorem pairs (p : Equiv.Perm (Fin (N+1)))
    (inv : ∀ i, p (p i) = i) (free : ∀ i, p i ≠ i)
    (s : Finset (Fin (N+1))) (closed : ∀ i ∈ s, p i ∈ s) :
    s.card = 2 * (s.filter (fun i => i < p i)).card := by
  let R := s.filter (fun i => i < p i)
  have partition : s = R ∪ R.image p := by
    ext i
    constructor
    · intro hi
      rcases lt_or_gt_of_ne (free i) with lo|hi'
      · exact mem_union_right _ (mem_image.mpr ⟨p i,mem_filter.mpr
          ⟨closed i hi,by rwa [inv]⟩,inv i⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,hi'⟩)
    · intro hi
      rcases mem_union.mp hi with h|h
      · exact (mem_filter.mp h).1
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        exact closed j (mem_filter.mp hj).1
  have dis : Disjoint R (R.image p) := by
    refine disjoint_left.mpr ?_
    intro i hi h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have e := (mem_filter.mp hi).2
    rw [inv] at e
    exact (mem_filter.mp hj).2.not_ge e.le
  calc
    s.card = (R ∪ R.image p).card := congrArg Finset.card partition
    _ = 2 * R.card := by rw [card_union_of_disjoint dis, card_image_of_injective _ p.injective,
      two_mul]

private theorem transpose_weight (p : Equiv.Perm (Fin (N+1)))
    (inv : ∀ i, p (p i) = i) (i : Fin (N+1)) : weight p (p i) = weight p i := by
  unfold weight
  rw [inv,add_comm]

def light (p : Equiv.Perm (Fin (N+1))) (t : ℤ) :=
  univ.filter (fun i => weight p i ≤ t)

def strict (p : Equiv.Perm (Fin (N+1))) (t : ℤ) :=
  univ.filter (fun i => weight p i < t)

def top (p : Equiv.Perm (Fin (N+1))) (t : ℤ) :=
  (light p t).filter (fun i => i < i.rev)

private theorem cap_row (p : Equiv.Perm (Fin (N+1))) (i : Fin (N+1))
    (early : i.val ≤ 10 ∨ i.rev.val ≤ 10) :
    4*weight p i ≤ (N:ℤ)^2+40*N := by
  have term : (i:ℤ)*(N-i) ≤ 10*N := by
    rcases early with e|e
    · have hi : (i:ℤ) ≤ 10 := by exact_mod_cast e
      nlinarith only [mul_nonneg (Int.natCast_nonneg N) (sub_nonneg.mpr hi),sq_nonneg (i:ℤ)]
    · have hi : (i.rev:ℤ) ≤ 10 := by exact_mod_cast e
      rw [rev_coord] at hi
      nlinarith only [mul_nonneg (Int.natCast_nonneg N) (sub_nonneg.mpr hi),
        sq_nonneg ((N:ℤ)-i)]
  unfold weight
  nlinarith only [term,sq_nonneg ((N:ℤ)-2*p i)]

/-- Take the nineteenth order statistic, keeping all ties. The two strips of
ten rows at the ends suffice to put a uniform cap on this statistic. -/
theorem threshold (big : 20000 ≤ N) (p : Equiv.Perm (Fin (N+1))) :
    ∃ t : ℤ, 19 ≤ (light p t).card ∧ (strict p t).card ≤ 18 ∧
      4*t ≤ (N:ℤ)^2+40*N := by
  let emb (r : Fin 10) : Fin (N+1) := ⟨r.val,by have := r.isLt; omega⟩
  let S := univ.image emb
  have sz : S.card = 10 := by
    have inj : Function.Injective emb := by
      intro i j h
      exact Fin.ext (congrArg (fun z : Fin (N+1) => z.val) h)
    rw [show S = univ.image emb from rfl,card_image_of_injective _ inj,
      card_univ,Fintype.card_fin]
  have early (i : Fin (N+1)) (hi : i ∈ S) : i.val < 10 := by
    obtain ⟨r,_,rfl⟩ := mem_image.mp hi
    exact r.isLt
  let U := S ∪ S.image Fin.rev
  have cardU : U.card = 20 := by
    have dis : Disjoint S (S.image Fin.rev) := by
      refine disjoint_left.mpr ?_
      intro i hi h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      have h₁ := early _ hi
      have h₂ := early _ hj
      rw [Fin.val_rev] at h₁
      omega
    change (S ∪ S.image Fin.rev).card = _
    rw [card_union_of_disjoint dis,card_image_of_injective _ rev_inj,sz]
  have border (i : Fin (N+1)) (hi : i ∈ U) : i.val ≤ 10 ∨ i.rev.val ≤ 10 := by
    rcases mem_union.mp hi with h|h
    · exact .inl (early i h).le
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact .inr (by rw [Fin.rev_rev]; exact (early j hj).le)
  let T := univ.filter (fun i => 19 ≤ (light p (weight p i)).card)
  obtain ⟨j,jU,largest⟩ := U.exists_max_image (weight p) (card_pos.mp (by omega))
  have jT : j ∈ T := by
    have sub : U ⊆ light p (weight p j) :=
      fun i hi => mem_filter.mpr ⟨mem_univ _,largest i hi⟩
    exact mem_filter.mpr ⟨mem_univ _,le_trans (by omega) (card_le_card sub)⟩
  obtain ⟨r,rT,least⟩ := T.exists_min_image (weight p) ⟨j,jT⟩
  let t := weight p r
  refine ⟨t,(mem_filter.mp rT).2,?_,?_⟩
  · by_contra! bad
    obtain ⟨v,hv,maxV⟩ := (strict p t).exists_max_image (weight p) (card_pos.mp (by omega))
    have sub : strict p t ⊆ light p (weight p v) :=
      fun i hi => mem_filter.mpr ⟨mem_univ _,maxV i hi⟩
    have vT : v ∈ T :=
      mem_filter.mpr ⟨mem_univ _,le_trans (by omega) (card_le_card sub)⟩
    exact ((mem_filter.mp hv).2).not_ge (least v vT)
  · change 4*weight p r ≤ _
    linarith only [least j jT,cap_row p j (border j jU)]


/-- Choose the orientation in which at least ten of the light points
are above the centre. Conjugation preserves weights and orbit sizes. -/
theorem orient (p : Equiv.Perm (Fin (N+1))) (inv : ∀ i, p (p i) = i)
    (free : ∀ i, p i ≠ i) (t : ℤ)
    (many : 19 ≤ (light p t).card) (few : (strict p t).card ≤ 18) :
    ∃ q : Equiv.Perm (Fin (N+1)),
      (q = p ∨ q = Fin.revPerm * p * Fin.revPerm) ∧
      (∀ i, q (q i) = i) ∧ (∀ i, q i ≠ i) ∧
      10 ≤ (top q t).card ∧ (strict q t).card ≤ 18 := by
  by_cases h : 10 ≤ (top p t).card
  · exact ⟨p,.inl rfl,inv,free,h,few⟩
  have parity := pairs p inv free univ (fun i _ => mem_univ _)
  rw [card_univ,Fintype.card_fin] at parity
  have noMiddle (i : Fin (N+1)) : i ≠ i.rev := by
    intro he
    have e := congrArg Fin.val he
    rw [Fin.val_rev] at e
    have := i.isLt
    omega
  let q := Fin.revPerm * p * Fin.revPerm
  have rotation (i : Fin (N+1)) : q i = (p i.rev).rev := rfl
  have rotated (i : Fin (N+1)) : weight q i.rev = weight p i := by
    unfold weight
    rw [rotation,Fin.rev_rev,rev_coord,rev_coord]
    ring
  have conj (i : Fin (N+1)) : q (q i) = i := by
    rw [rotation,rotation,Fin.rev_rev,inv,Fin.rev_rev]
  have fixed (i : Fin (N+1)) : q i ≠ i := by
    intro e
    rw [rotation] at e
    apply free i.rev
    simpa only [Fin.rev_rev] using congrArg Fin.rev e
  refine ⟨q,.inr rfl,conj,fixed,?_,?_⟩
  · have sz := card_sdiff_add_card_eq_card (show top p t ⊆ light p t from filter_subset _ _)
    have lo : 10 ≤ (light p t \ top p t).card := by omega
    refine le_trans lo (card_le_card_of_injOn Fin.rev ?_ rev_inj.injOn)
    intro i hi
    obtain ⟨mem,out⟩ := mem_sdiff.mp hi
    have ne : ¬ i < i.rev := fun hl => out (mem_filter.mpr ⟨mem,hl⟩)
    have gt : i.rev < i := lt_of_le_of_ne (le_of_not_gt ne) (noMiddle i).symm
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      by rw [rotated]; exact (mem_filter.mp mem).2⟩,by rwa [Fin.rev_rev]⟩
  · refine le_trans (card_le_card_of_injOn Fin.rev ?_ rev_inj.injOn) few
    intro i hi
    have aux := rotated i.rev
    rw [Fin.rev_rev] at aux
    exact mem_filter.mpr ⟨mem_univ _,by rw [←aux]; exact (mem_filter.mp hi).2⟩

theorem six (p : Equiv.Perm (Fin (N+1))) (inv : ∀ i, p (p i) = i)
    (free : ∀ i, p i ≠ i) (t : ℤ) (many : 10 ≤ (top p t).card) :
    ∃ A : Finset (Fin (N+1)), A.card = 6 ∧
      (∀ i ∈ A, i < i.rev ∧ weight p i ≤ t) ∧
      ((∀ i ∈ A, p i < (p i).rev) ∨ (∀ i ∈ A, (p i).rev < p i)) := by
  let L := (top p t).filter (fun i => p i < (p i).rev)
  have sub : L ⊆ top p t := filter_subset _ _
  have mem {A : Finset (Fin (N+1))} (s : A ⊆ top p t) (i : Fin (N+1)) (hi : i ∈ A) :
      i < i.rev ∧ weight p i ≤ t := by
    obtain ⟨lightI,upperI⟩ := mem_filter.mp (s hi)
    exact ⟨upperI,(mem_filter.mp lightI).2⟩
  by_cases h : 6 ≤ L.card
  · obtain ⟨A,inL,sz⟩ := exists_subset_card_eq h
    exact ⟨A,sz,mem (inL.trans sub),.inl (fun _ hi => (mem_filter.mp (inL hi)).2)⟩
  have closed (i : Fin (N+1)) (hi : i ∈ L) : p i ∈ L := by
    obtain ⟨up,le⟩ := mem sub i hi
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_univ _,by rwa [transpose_weight p inv]⟩,(mem_filter.mp hi).2⟩,by rwa [inv]⟩
  have evenL := pairs p inv free L closed
  have sz := card_sdiff_add_card_eq_card sub
  have room : 6 ≤ (top p t \ L).card := by omega
  obtain ⟨A,inside,num⟩ := exists_subset_card_eq room
  refine ⟨A,num,mem (fun _ hi => (mem_sdiff.mp (inside hi)).1),.inr ?_⟩
  intro i hi
  obtain ⟨itop,out⟩ := mem_sdiff.mp (inside hi)
  have ne : ¬ p i < (p i).rev := fun hl => out (mem_filter.mpr ⟨itop,hl⟩)
  have parity := pairs p inv free univ (fun i _ => mem_univ _)
  rw [card_univ,Fintype.card_fin] at parity
  apply lt_of_le_of_ne (le_of_not_gt ne)
  intro eq
  have e := congrArg Fin.val eq
  rw [Fin.val_rev] at e
  have := (p i).isLt
  omega


def reps (p : Equiv.Perm (Fin (N+1))) (t : ℤ) :=
  (strict p t).filter (fun i => i < p i)

def partners (p : Equiv.Perm (Fin (N+1))) (r : Fin (N+1)) (t : ℤ) :=
  univ.filter (fun j => 2*(N:ℤ)^2-4*t < edge p r j)

private theorem from_rep (p : Equiv.Perm (Fin (N+1))) (inv : ∀ i, p (p i) = i)
    (free : ∀ i, p i ≠ i) (t : ℤ) (i j : Fin (N+1)) (small : weight p i < t) :
    ∃ r ∈ reps p t, ∃ w, edge p r w = edge p i j := by
  rcases lt_or_gt_of_ne (free i) with lo|hi
  · refine ⟨p i,mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_univ _,by rwa [transpose_weight p inv]⟩,by rwa [inv]⟩,p j,?_⟩
    unfold edge
    rw [inv,inv,add_comm]
  · exact ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,small⟩,hi⟩,j,rfl⟩

/-- A long edge has a strictly light endpoint. Transposing both endpoints
keeps the squared distance and gives the chosen orbit representative. -/
private theorem edge_from_rep (p : Equiv.Perm (Fin (N+1))) (inv : ∀ i, p (p i) = i)
    (free : ∀ i, p i ≠ i) (t : ℤ) (i j : Fin (N+1))
    (far : 2*(N:ℤ)^2-4*t < edge p i j) :
    ∃ r ∈ reps p t, ∃ w, edge p r w = edge p i j := by
  have low : weight p i < t ∨ weight p j < t := by
    by_contra! bad
    unfold weight at bad
    unfold edge at far
    nlinarith only [bad.1,bad.2,far,sq_nonneg ((N:ℤ)-i-j),sq_nonneg ((N:ℤ)-p i-p j)]
  rcases low with hi|hj
  · exact from_rep p inv free t i j hi
  · have comm : edge p j i = edge p i j := by unfold edge; ring
    rw [←comm]
    exact from_rep p inv free t j i hj

private theorem count (p : Equiv.Perm (Fin (N+1))) (inv : ∀ i, p (p i) = i)
    (free : ∀ i, p i ≠ i) (t : ℤ) (few : (strict p t).card ≤ 18)
    (b : ℝ) (pos : 0 ≤ b) (row : ∀ r, ((partners p r t).card:ℝ) ≤ b) :
    ((highColors p t).card:ℝ) ≤ 9*b := by
  have sz : (reps p t).card ≤ 9 := by
    have e := pairs p inv free (strict p t) (fun i hi =>
      mem_filter.mpr ⟨mem_univ _,by rw [transpose_weight p inv]; exact (mem_filter.mp hi).2⟩)
    unfold reps
    omega
  let C := fun r : Fin (N+1) => (partners p r t).image (edge p r)
  have sub : highColors p t ⊆ (reps p t).biUnion C := by
    intro c hc
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hc
    have far := (mem_filter.mp hij).2.2
    obtain ⟨r,hr,w,eq⟩ := edge_from_rep p inv free t i j far
    exact mem_biUnion.mpr ⟨r,hr,mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,by rwa [eq]⟩,eq⟩⟩
  have upper : (highColors p t).card ≤ ∑ r ∈ reps p t, (partners p r t).card :=
    (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le)))
  calc
    ((highColors p t).card:ℝ) ≤ ∑ r ∈ reps p t, ((partners p r t).card:ℝ) := by
      exact_mod_cast upper
    _ ≤ ∑ _ ∈ reps p t, b := sum_le_sum (fun r _ => row r)
    _ = ((reps p t).card:ℝ)*b := by simp
    _ ≤ 9*b := mul_le_mul_of_nonneg_right (by exact_mod_cast sz) pos


private theorem at_most (S : Finset (Fin (N+1))) (f : Fin (N+1) → ℕ)
    (inj : Function.Injective f) (v : ℝ) (pos : 0 ≤ v)
    (bound : ∀ i ∈ S, (f i:ℝ) < v) : (S.card:ℝ) ≤ v+1 := by
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.cast_zero]
    linarith
  obtain ⟨j,hj,topj⟩ := S.exists_max_image f h
  have n : S.card ≤ f j+1 := by
    rw [←card_range (f j+1)]
    exact card_le_card_of_injOn f (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (topj i hi)))
      inj.injOn
  have le : (S.card:ℝ) ≤ (f j:ℝ)+1 := by exact_mod_cast n
  linarith [bound j hj]

private theorem inside (i : Fin (N+1)) : (i:ℝ) ≤ N := by
  exact_mod_cast (show i.val ≤ N from Nat.le_of_lt_succ i.isLt)

noncomputable def strip (r : Fin (N+1)) (d : ℝ) : Finset (Fin (N+1)) :=
  univ.filter (fun j => d < (r:ℝ)-j ∨ d < (j:ℝ)-r)

/-- A displacement greater than half the sidelength is possible toward
only one end of the interval. -/
private theorem strip_card (r : Fin (N+1)) (d : ℝ)
    (large : (N:ℝ) ≤ 2*d) (small : d ≤ N) :
    ((strip r d).card:ℝ) ≤ (N:ℝ)-d+1 := by
  by_cases h : (r:ℝ) ≤ d
  · apply at_most _ (fun j => j.rev.val) (by
      intro i j eq
      exact rev_inj (Fin.ext eq)) _ (sub_nonneg.mpr small)
    intro j hj
    have revJ : (j.rev:ℝ) = N-j := by exact_mod_cast rev_coord j
    change (j.rev:ℝ) < _
    rcases (mem_filter.mp hj).2 with low|high
    · linarith [Nat.cast_nonneg (α := ℝ) j.val]
    · linarith [Nat.cast_nonneg (α := ℝ) r.val]
  · apply at_most _ Fin.val (fun _ _ e => Fin.ext e) _ (sub_nonneg.mpr small)
    intro j hj
    rcases (mem_filter.mp hj).2 with low|high
    · linarith [inside r]
    · linarith [inside j]

private theorem small_square {x y d : ℝ} (miss : ¬ (d < x-y ∨ d < y-x)) :
    (x-y)^2 ≤ d^2 := by
  push Not at miss
  nlinarith only [mul_nonneg (sub_nonneg.mpr miss.1) (sub_nonneg.mpr miss.2)]

private theorem outside {r j : Fin (N+1)} {d : ℝ} (miss : j ∉ strip r d) :
    ((r:ℝ)-j)^2 ≤ d^2 :=
  small_square (fun h => miss (mem_filter.mpr ⟨mem_univ _,h⟩))

private theorem real_edge (p : Equiv.Perm (Fin (N+1))) (r j : Fin (N+1))
    (t : ℤ) (h : j ∈ partners p r t) :
    2*(N:ℝ)^2-4*(t:ℝ) < ((r:ℝ)-j)^2+((p r:ℝ)-p j)^2 := by
  have far := (mem_filter.mp h).2
  unfold edge at far
  exact_mod_cast far


private theorem far_global (big : 20000 ≤ N) (p : Equiv.Perm (Fin (N+1)))
    (t : ℤ) (cap : 4*t ≤ (N:ℤ)^2+40*N) (r : Fin (N+1)) :
    ((partners p r t).card:ℝ) ≤ 3*(N:ℝ)/5+2 := by
  let d := 7*(N:ℝ)/10
  let cols := univ.filter (fun j => p j ∈ strip (p r) d)
  have hN : 20000 ≤ (N:ℝ) := by exact_mod_cast big
  have sub : partners p r t ⊆ strip r d ∪ cols := by
    intro j hj
    apply mem_union.mpr
    by_cases row : j ∈ strip r d
    · exact .inl row
    right
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra miss
    have c : 4*(t:ℝ) ≤ (N:ℝ)^2+40*N := by exact_mod_cast cap
    have margin := mul_nonneg (Nat.cast_nonneg (α := ℝ) N)
      (show 0 ≤ (N:ℝ)-2000 by linarith)
    have h₁ := outside row
    have h₂ := outside miss
    dsimp only [d] at h₁ h₂
    nlinarith only [real_edge p r j t hj,c,margin,h₁,h₂]
  have wc : cols.card ≤ (strip (p r) d).card :=
    card_le_card_of_injOn p (fun _ h => (mem_filter.mp h).2) p.injective.injOn
  have bound := (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left wc _))
  have realBound : ((partners p r t).card:ℝ) ≤
      ((strip r d).card:ℝ) + ((strip (p r) d).card:ℝ) := by exact_mod_cast bound
  have large : (N:ℝ) ≤ 2*d := by unfold d; linarith
  have small : d ≤ N := by unfold d; linarith
  have one := strip_card r d large small
  have two := strip_card (p r) d large small
  dsimp only [d] at realBound one two
  linarith only [realBound,one,two]


private theorem far_local (p : Equiv.Perm (Fin (N+1)))
    (t : ℤ) (u : ℝ) (pos : 0 ≤ u) (hi : 4*u ≤ N)
    (threshold : (t:ℝ) = u*(N-u)) (r : Fin (N+1)) :
    ((partners p r t).card:ℝ) ≤ 2*u+1 := by
  let d := (N:ℝ)-2*u
  have sub : partners p r t ⊆ strip r d := by
    intro j hj
    by_contra miss
    have row := outside miss
    have col : ((p r:ℝ)-p j)^2 ≤ (N:ℝ)^2 := by
      apply small_square
      push Not
      constructor
      · linarith [inside (p r),Nat.cast_nonneg (α := ℝ) (p j).val]
      · linarith [inside (p j),Nat.cast_nonneg (α := ℝ) (p r).val]
    unfold d at row
    nlinarith only [real_edge p r j t hj,threshold,row,col]
  have le : ((partners p r t).card:ℝ) ≤ ((strip r d).card:ℝ) := by
    exact_mod_cast card_le_card sub
  have large : (N:ℝ) ≤ 2*d := by unfold d; linarith
  have small : d ≤ N := by unfold d; linarith
  have one := strip_card r d large small
  dsimp only [d] at le one
  linarith only [le,one]

theorem bounds (big : 20000 ≤ N) (p : Equiv.Perm (Fin (N+1)))
    (inv : ∀ i, p (p i) = i) (free : ∀ i, p i ≠ i)
    (t : ℤ) (few : (strict p t).card ≤ 18) (cap : 4*t ≤ (N:ℤ)^2+40*N) :
    5*(highColors p t).card ≤ 27*N+90 ∧
      ∀ u : ℝ, 0 ≤ u → 4*u ≤ N → (t:ℝ) = u*(N-u) →
        ((highColors p t).card:ℝ) ≤ 18*u+9 := by
  constructor
  · have bound := count p inv free t few (3*(N:ℝ)/5+2) (by positivity) (far_global big p t cap)
    have h : 5*((highColors p t).card:ℝ) ≤ 27*N+90 := by linarith only [bound]
    exact_mod_cast h
  · intro u pos hi eq
    have bound := count p inv free t few (2*u+1) (by positivity) (far_local p t u pos hi eq)
    linarith only [bound]

end RankSix

/-- Six light anchors for a fixed-point-free involution. Reflection of both
axes is allowed. The involution pairs light endpoints, so only nine rows
are needed to count colors above the distance threshold. -/
theorem ranked {N : ℕ} (big : 20000 ≤ N) (p : Equiv.Perm (Fin (N+1)))
    (hp : p⁻¹ = p) (free : ∀ i, p i ≠ i) :
    ∃ (σ : Equiv.Perm (Fin (N+1))) (t : ℤ) (A : Finset (Fin (N+1))),
      (σ = p ∨ σ = Fin.revPerm * p * Fin.revPerm) ∧ A.card = 6 ∧
      4*t ≤ (N:ℤ)^2+40*N ∧
      (∀ i ∈ A, i < i.rev ∧ weight σ i ≤ t) ∧
      ((∀ i ∈ A, σ i < (σ i).rev) ∨ (∀ i ∈ A, (σ i).rev < σ i)) ∧
      5*(highColors σ t).card ≤ 27*N+90 ∧
      (∀ u : ℝ, 0 ≤ u → 4*u ≤ N → (t:ℝ) = u*(N-u) →
        ((highColors σ t).card:ℝ) ≤ 18*u+9) := by
  have inv (i : Fin (N+1)) : p (p i) = i := by
    have e := p.symm_apply_apply i
    rwa [show p.symm = p from hp] at e
  obtain ⟨t,many,few,cap⟩ := RankSix.threshold big p
  obtain ⟨σ,form,back,nofixed,up,small⟩ := RankSix.orient p inv free t many few
  obtain ⟨A,sz,near,side⟩ := RankSix.six σ back nofixed t up
  exact ⟨σ,t,A,form,sz,cap,near,side,RankSix.bounds big σ back nofixed t small cap⟩

end H2CornerAnchors


noncomputable section
/- A corner cell specifies an ordered pair of rows. The first row carries
the rook whose distances are tested. Reversing the order may describe the same
transposition, while specifying a different cell. -/
namespace H2CornerCells
open Finset

variable {N : ℕ}

/-- For upper-left anchors the candidate column is measured from the right. -/
def flip (left : Bool) (j : Fin (N+1)) : Fin (N+1) := if left then j.rev else j

def anchorSide (left : Bool) (j : Fin (N+1)) : Prop :=
  if left then j < j.rev else j.rev < j

theorem common_side (σ : Equiv.Perm (Fin (N+1))) (A : Finset (Fin (N+1)))
    (side : (∀ i ∈ A, σ i < (σ i).rev) ∨ (∀ i ∈ A, (σ i).rev < σ i)) :
    ∃ left, ∀ i ∈ A, anchorSide left (σ i) := by
  rcases side with h | h
  · exact ⟨true,h⟩
  · exact ⟨false,h⟩

def offsets (N h : ℕ) : Finset (Fin (N+1) × Fin (N+1)) :=
  univ.filter (fun d => d.1.val+d.2.val < h)

/-- Place the new rook at physical row d₁.rev and physical column flip left d₂. -/
def toRows (σ : Equiv.Perm (Fin (N+1))) (left : Bool)
    (d : Fin (N+1) × Fin (N+1)) : Fin (N+1) × Fin (N+1) :=
  (d.1.rev, σ.symm (flip left d.2))

theorem toRows_injective (σ : Equiv.Perm (Fin (N+1))) (left : Bool) :
    Function.Injective (toRows σ left) := by
  intro p q h
  have h₁ := congrArg (fun z : Fin (N+1) × Fin (N+1) => z.1.rev) h
  have h₂ := congrArg (fun z : Fin (N+1) × Fin (N+1) => flip left (σ z.2)) h
  apply Prod.ext
  · simpa [toRows] using h₁
  · cases left <;> simpa [toRows,flip] using h₂

def triangle (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (h : ℕ) :=
  (offsets N h).image (toRows σ left)

def cells (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (h : ℕ) :=
  (triangle σ left h).filter (fun p => p.1 ≠ p.2 ∧ σ p.1 ≠ p.2)

/-- The exact integer triangle size; h can be the ceiling of a real cutoff. -/
theorem triangle_card (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (h : ℕ)
    (fits : h ≤ N+1) : (triangle σ left h).card = (h+1).choose 2 := by
  let code (d : Fin (N+1) × Fin (N+1)) := (d.1.val,h-d.2.val)
  have img : (offsets N h).image code = H2Counting.pairs (range (h+1)) := by
    ext p
    constructor
    · intro hp
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
      have z := (mem_filter.mp hd).2
      change (d.1.val,h-d.2.val) ∈ H2Counting.pairs (range (h+1))
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,?_⟩
      change d.1.val < h-d.2.val
      omega
    · intro hp
      obtain ⟨both,lt⟩ := mem_filter.mp hp
      obtain ⟨hu,hv⟩ := mem_product.mp both
      have u := mem_range.mp hu
      have v := mem_range.mp hv
      let a : Fin (N+1) := ⟨p.1,by omega⟩
      let b : Fin (N+1) := ⟨h-p.2,by omega⟩
      refine mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · change p.1+(h-p.2) < h
        omega
      · exact Prod.ext rfl (show h-(h-p.2) = p.2 by omega)
  have inj : Set.InjOn code ↑(offsets N h) := by
    intro p hp q hq eq
    have bp := (mem_filter.mp hp).2
    have bq := (mem_filter.mp hq).2
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj (show (p.1.val,h-p.2.val)=(q.1.val,h-q.2.val) from eq)
    exact Prod.ext (Fin.ext e₁) (Fin.ext (by omega))
  have c := congrArg Finset.card img
  rw [card_image_of_injOn inj,
    show (H2Counting.pairs (range (h+1))).card = (range (h+1)).card.choose 2 from
      card_product_filter_lt, card_range] at c
  exact (card_image_of_injective _ (toRows_injective σ left)).trans c

/-- A row in the projected triangle is recovered from a single offset below h. -/
theorem triangle_rows (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (h : ℕ) :
    ((triangle σ left h).image Prod.fst).card ≤ h := by
  suffices ((triangle σ left h).image Prod.fst).card ≤ (range h).card by simpa using this
  apply card_le_card_of_injOn (fun i : Fin (N+1) => i.rev.val)
  · intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
    have z := (mem_filter.mp hd).2
    apply mem_range.mpr
    simp only [toRows,Fin.rev_rev]
    omega
  · intro i _ j _ eq
    have e : i.rev = j.rev := Fin.ext eq
    simpa only [Fin.rev_rev] using congrArg Fin.rev e

theorem rows (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (h : ℕ) :
    ((cells σ left h).image Prod.fst).card ≤ h :=
  (card_le_card (image_subset_image (filter_subset _ _))).trans (triangle_rows σ left h)

/-- Excluded cells are covered by the unchanged and opposite mate choices
in each projected row. -/
theorem excluded_card (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (h : ℕ) :
    (triangle σ left h \ cells σ left h).card ≤ 2*h := by
  let R := (triangle σ left h).image Prod.fst
  let D := R.image (fun i => (i,i))
  let E := R.image (fun i => (i,σ i))
  have cover : triangle σ left h \ cells σ left h ⊆ D ∪ E := by
    intro p hp
    obtain ⟨pt,pc⟩ := mem_sdiff.mp hp
    have rmem : p.1 ∈ R := mem_image_of_mem _ pt
    apply mem_union.mpr
    by_cases eq : p.1 = p.2
    · exact Or.inl (mem_image.mpr ⟨p.1,rmem,Prod.ext rfl eq⟩)
    · have opposite : σ p.1 = p.2 := by
        by_contra hne
        exact pc (mem_filter.mpr ⟨pt,eq,hne⟩)
      exact Or.inr (mem_image.mpr ⟨p.1,rmem,Prod.ext rfl opposite⟩)
  have hc := (card_le_card cover).trans (card_union_le D E)
  have d : D.card ≤ R.card := card_image_le
  have e : E.card ≤ R.card := card_image_le
  have r : R.card ≤ h := triangle_rows σ left h
  omega

theorem cell_count (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (h : ℕ) (fits : h ≤ N+1) :
    (h+1).choose 2 ≤ (cells σ left h).card + 2*h := by
  have count := card_sdiff_add_card_eq_card
    (show cells σ left h ⊆ triangle σ left h from filter_subset _ _)
  rw [triangle_card σ left h fits] at count
  have bound := excluded_card σ left h
  omega

private theorem near_half {h : ℕ} (fits : 2*h ≤ N+1) (i : Fin (N+1))
    (small : i.val < h := by omega) : i < i.rev := by
  change i.val < i.rev.val
  rw [Fin.val_rev]
  omega

private theorem position (σ : Equiv.Perm (Fin (N+1))) (left : Bool) {h : ℕ}
    (fits : 2*h ≤ N+1) {p} (hp : p ∈ triangle σ left h) :
    p.1.rev < p.1 ∧ σ p.2 ≠ (σ p.2).rev ∧ ¬anchorSide left (σ p.2) := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
  have z := (mem_filter.mp hd).2
  have a := near_half fits d.1
  have b := near_half fits d.2
  cases left <;> simp only [toRows,flip,anchorSide,Bool.false_eq_true,if_false,if_true,
    Equiv.apply_symm_apply,Fin.rev_rev] <;> omega

theorem admissible (σ : Equiv.Perm (Fin (N+1)))
    (hs : FixedFreePairing20 σ) (left : Bool) {h : ℕ} (_fits : 2*h ≤ N+1)
    {p} (hp : p ∈ cells σ left h) : p.1 ≠ p.2 ∧
    ∀ i, (i = p.1 ∨ i = p.2) → ¬ (σ i = p.1 ∨ σ i = p.2) := by
  obtain ⟨_,ne,mate⟩ := mem_filter.mp hp
  have other : σ p.2 ≠ p.1 := by
    intro eq
    exact mate (by rw [← eq,hs.1])
  refine ⟨ne,?_⟩
  rintro i (rfl | rfl)
  · exact fun bad => bad.elim (hs.2 _) mate
  · exact fun bad => bad.elim other (hs.2 _)

theorem anchor_stays (σ : Equiv.Perm (Fin (N+1))) (left : Bool) {h : ℕ}
    (fits : 2*h ≤ N+1) {p} (hp : p ∈ cells σ left h) {i : Fin (N+1)}
    (upper : i < i.rev) (side : anchorSide left (σ i)) : i ≠ p.1 ∧ i ≠ p.2 := by
  obtain ⟨row,_,col⟩ := position σ left fits (mem_filter.mp hp).1
  constructor
  · intro eq
    exact row.not_gt (eq ▸ upper)
  · intro eq
    exact col (eq ▸ side)

private theorem rev_number (i : Fin (N+1)) : (i.rev:ℤ) = N-i := by
  have eq : i.rev.val+i.val=N := by rw [Fin.val_rev]; have := i.isLt; omega
  omega

def columnDepth (left : Bool) (j : Fin (N+1)) : ℕ := if left then j.val else j.rev.val

/-- Twice N times the anchor's normalized corner deficit F. -/
def cornerCost (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1)) : ℤ :=
  2*(N:ℤ)*(i+columnDepth left (σ i))-(i:ℤ)^2-(columnDepth left (σ i):ℤ)^2

theorem cornerCost_weight (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1)) :
    cornerCost σ left i = (N:ℤ)*(i+columnDepth left (σ i))+H2CornerAnchors.weight σ i := by
  cases left <;> simp only [cornerCost,columnDepth,H2CornerAnchors.weight,Bool.false_eq_true,
    if_false,if_true,rev_number] <;> ring

theorem view_offsets (σ : Equiv.Perm (Fin (N+1))) (left : Bool)
    (d : Fin (N+1) × Fin (N+1)) (i : Fin (N+1)) :
    H2Bridge.view σ (toRows σ left d) i =
      ((N:ℤ)-i-d.1)^2+((N:ℤ)-columnDepth left (σ i)-d.2)^2 := by
  cases left <;> simp only [H2Bridge.view,toRows,flip,columnDepth,Bool.false_eq_true,if_false,
    if_true,Equiv.apply_symm_apply,rev_number] <;> ring

/-- An integer cutoff valid for real s too: every occupied depth sum is
at most ceil(s)-1. This gives the needed strict bound on the old color. -/
theorem view_high (σ : Equiv.Perm (Fin (N+1))) (left : Bool) {h : ℕ} {t : ℤ}
    {p} (hp : p ∈ triangle σ left h) (i : Fin (N+1))
    (height : cornerCost σ left i + 2*(N:ℤ)*(h-1:ℕ) < 4*t) :
    2*(N:ℤ)^2-4*t < H2Bridge.view σ p i := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
  have z := (mem_filter.mp hd).2
  have bound : (d.1:ℤ)+d.2 ≤ (h-1:ℕ) := by omega
  have sumBound := mul_le_mul_of_nonneg_left bound (Int.natCast_nonneg N)
  unfold cornerCost at height
  rw [view_offsets]
  nlinarith only [height, sumBound, sq_nonneg (d.1:ℤ), sq_nonneg (d.2:ℤ),
    mul_nonneg (Int.natCast_nonneg i.val) (Int.natCast_nonneg d.1.val),
    mul_nonneg (Int.natCast_nonneg (columnDepth left (σ i))) (Int.natCast_nonneg d.2.val)]

theorem old_high {σ : Equiv.Perm (Fin (N+1))} {t c : ℤ}
    (present : c ∈ H2Bridge.colors σ) (large : 2*(N:ℤ)^2-4*t < c) :
    c ∈ H2CornerAnchors.highColors σ t := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp present
  exact mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2,large⟩,rfl⟩

/-- The three remaining certificate conditions refer to actual cell/anchor
labels, their multiplicity, and the scalar incidence budget. -/
theorem certificate (σ : Equiv.Perm (Fin (N+1)))
    (hs : FixedFreePairing20 σ) (left : Bool) (h : ℕ) (fits : 2*h ≤ N+1)
    (A : Finset (Fin (N+1))) (anchors : ∀ i ∈ A, i < i.rev ∧ anchorSide left (σ i))
    (old : Finset ℤ) (B : ℕ)
    (cover : ∀ p ∈ cells σ left h, ∀ i ∈ A,
      H2Bridge.view σ p i ∈ H2Bridge.colors σ → H2Bridge.view σ p i ∈ old)
    (circle : ∀ i ∈ A, ((cells σ left h).filter (fun p => H2Bridge.view σ p i ∈ old)).card ≤ B)
    (three : 3 ≤ A.card)
    (budget : A.card*B + A.card.choose 2*h + (A.card-3)*(2*h) <
      (A.card-3)*(h+1).choose 2) : H2Bridge.certificate σ := by
  refine ⟨cells σ left h,A,old,B,h,fun _ hp => admissible σ hs left fits hp,
    fun _ hp i hi => anchor_stays σ left fits hp (anchors i hi).1 (anchors i hi).2,
    cover,circle,fun q hq => (H2Bridge.bisector_bound σ _ (mem_filter.mp hq).2.ne).trans (rows σ left h),?_⟩
  have many := Nat.mul_le_mul_left (A.card-3) (cell_count σ left h (by omega))
  rw [Nat.mul_add] at many
  have eq := congrArg (fun v => v*(cells σ left h).card) (Nat.sub_add_cancel three)
  simp only [Nat.add_mul] at eq
  omega

/-- Specialize the bridge to the actual long old colors of the ranked frame.
Only the anchor height, circle bound and scalar budget are geometric inputs. -/
theorem high_certificate (σ : Equiv.Perm (Fin (N+1)))
    (hs : FixedFreePairing20 σ) (left : Bool) (h : ℕ) (fits : 2*h ≤ N+1)
    (A : Finset (Fin (N+1))) (anchors : ∀ i ∈ A, i < i.rev ∧ anchorSide left (σ i))
    (t : ℤ) (B : ℕ)
    (height : ∀ i ∈ A, cornerCost σ left i + 2*(N:ℤ)*(h-1:ℕ) < 4*t)
    (circle : ∀ i ∈ A, ((cells σ left h).filter (fun p => H2Bridge.view σ p i ∈ H2CornerAnchors.highColors σ t)).card ≤ B)
    (three : 3 ≤ A.card)
    (budget : A.card*B +
      A.card.choose 2*h + (A.card-3)*(2*h) < (A.card-3)*(h+1).choose 2) :
    H2Bridge.certificate σ :=
  certificate σ hs left h fits A anchors _ B
    (fun _ hp i hi present =>
      old_high present (view_high σ left (mem_filter.mp hp).1 i (height i hi)))
    circle three budget

private theorem twice_triangle (h : ℕ) : 2*(h+1).choose 2 = h*(h+1) := by
  induction h with
  | zero => decide
  | succ h ih =>
    change 2*(h+1+1).choose (1+1) = _
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    nlinarith only [ih]

end H2CornerCells
end

noncomputable section
namespace H2CornerInequalities
theorem one_sum396 (N d e : ℝ) (hn : 20000 ≤ N) (hd : 0 ≤ d)
    (hd' : d ≤ 396) (he : e ≤ N)
    (h : 2*N*(e-d) ≤ e^2 - d^2/2) : e-d < 2 := by
  by_contra! hge
  have h₁ := mul_nonneg (show 0 ≤ e-d-2 by linarith) (show 0 ≤ 2*N-e-d-2 by linarith)
  have h₂ := mul_nonneg (show 0 ≤ 396-d by linarith) (show 0 ≤ 396+d by linarith)
  nlinarith

end H2CornerInequalities
end


noncomputable section
namespace H2CornerArc
section Board
open H2CornerCells
variable {N : ℕ}

private theorem flip_flip (left : Bool) (j : Fin (N+1)) : flip left (flip left j)=j := by
  cases left <;> simp [H2CornerCells.flip]

def rowLeg (i r : Fin (N+1)) : ℤ := (N:ℤ)-i-r.rev
def colLeg (left : Bool) (j c : Fin (N+1)) : ℤ := (N:ℤ)-columnDepth left j-flip left c

theorem both_legs (σ : Equiv.Perm (Fin (N+1))) (left : Bool)
    (d : Fin (N+1) × Fin (N+1)) (i : Fin (N+1)) :
    rowLeg i (toRows σ left d).1 = (N:ℤ)-i-d.1 ∧
    colLeg left (σ i) (σ (toRows σ left d).2) = (N:ℤ)-columnDepth left (σ i)-d.2 := by
  simp only [rowLeg,colLeg,toRows,Equiv.apply_symm_apply,Fin.rev_rev,flip_flip,and_self]

theorem legs_inj (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1))
    {p q : Fin (N+1) × Fin (N+1)} (x : rowLeg i p.1 = rowLeg i q.1)
    (y : colLeg left (σ i) (σ p.2) = colLeg left (σ i) (σ q.2)) : p=q := by
  unfold rowLeg at x
  unfold colLeg at y
  have a : p.1.rev = q.1.rev := Fin.ext (by omega)
  have b : flip left (σ p.2) = flip left (σ q.2) := Fin.ext (by omega)
  have r := congrArg Fin.rev a
  have c := congrArg (flip left) b
  rw [flip_flip,flip_flip] at c
  exact Prod.ext (by simpa only [Fin.rev_rev] using r) (σ.injective c)

end Board
end H2CornerArc
end

noncomputable section
namespace H2RankedCorners

open Finset H2CornerCells H2CornerAnchors

variable {N : ℕ}

theorem floor_between {x : ℝ} (positive : 0 ≤ x) {K : ℕ} (bound : x < (K:ℝ) := by linarith) :
    ∃ k : ℕ, (k:ℝ) ≤ x ∧ x < (k:ℝ)+1 := by
  classical
  have existsN : ∃ n : ℕ, x < (n:ℝ) := ⟨K,bound⟩
  have above := Nat.find_spec existsN
  cases e : Nat.find existsN with
  | zero => rw [e] at above; simp at above; linarith
  | succ k =>
    refine ⟨k,?_,?_⟩
    · by_contra! h
      have m := Nat.find_min' existsN h
      omega
    · simpa [e] using above

theorem ceil_between {x : ℝ} (positive : 0 < x) {K : ℕ} (bound : x ≤ (K:ℝ)) :
    ∃ h : ℕ, x ≤ (h:ℝ) ∧ ((h-1:ℕ):ℝ) < x ∧ (h:ℝ) ≤ x+1 := by
  classical
  have existsN : ∃ n : ℕ, x ≤ (n:ℝ) := ⟨K,bound⟩
  have above := Nat.find_spec existsN
  cases e : Nat.find existsN with
  | zero => rw [e] at above; simp at above; linarith
  | succ k =>
    have lower : (k:ℝ) < x := by
      by_contra! h
      have m := Nat.find_min' existsN h
      omega
    exact ⟨k+1,by simpa [e] using above,by simpa using lower,by push_cast; linarith⟩

private theorem rev_coe (i : Fin (N+1)) : (i.rev:ℤ) = N-i := by
  have h : i.rev.val+i.val=N := by rw [Fin.val_rev]; have := i.isLt; omega
  omega

theorem coordinate_bounds (left : Bool) (i j : Fin (N+1))
    (upper : i < i.rev) (side : anchorSide left j) :
    2*(i:ℝ) ≤ N ∧ 2*(columnDepth left j:ℝ) ≤ N := by
  have h : i.val < i.rev.val := upper
  have r := rev_coe i
  have c := rev_coe j
  constructor
  · exact_mod_cast (show 2*(i:ℤ) ≤ N by omega)
  · cases left
    · change j.rev.val < j.val at side
      change 2*(j.rev.val:ℝ) ≤ N
      exact_mod_cast (show 2*(j.rev:ℤ) ≤ N by omega)
    · change j.val < j.rev.val at side
      change 2*(j.val:ℝ) ≤ N
      exact_mod_cast (show 2*(j:ℤ) ≤ N by omega)

private theorem weight_eq (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1)) :
    (weight σ i:ℝ) = (i:ℝ)*(N-i) + (columnDepth left (σ i):ℝ)*(N-columnDepth left (σ i)) := by
  have e : weight σ i = (i:ℤ)*(N-i) +
      (columnDepth left (σ i):ℤ)*(N-columnDepth left (σ i)) := by
    cases left <;> simp only [columnDepth,weight,Bool.false_eq_true,if_false,if_true,rev_coe]
    ring
  exact_mod_cast e

/-- The rank bound on an actual corner anchor bounds its sum of depths. -/
theorem depth_of_rank (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1))
    (upper : i < i.rev) (side : anchorSide left (σ i)) {u : ℝ}
    (hn : 0 < (N:ℝ)) (rank : (weight σ i:ℝ) ≤ u*(N-u)) :
    (i:ℝ)+columnDepth left (σ i) ≤ u := by
  obtain ⟨a,b⟩ := coordinate_bounds left i (σ i) upper side
  let x : ℝ := i
  let y : ℝ := columnDepth left (σ i)
  have xp : 0 ≤ x := Nat.cast_nonneg _
  have yp : 0 ≤ y := Nat.cast_nonneg _
  change 2*x ≤ N at a
  change 2*y ≤ N at b
  rw [weight_eq σ left i] at rank
  change x*(N-x)+y*(N-y) ≤ u*(N-u) at rank
  change x+y ≤ u
  have mid : 2*(x+y) ≤ N := by
    by_contra! h
    nlinarith only [mul_pos hn (sub_pos.mpr h),mul_nonneg xp (sub_nonneg.mpr a),
      mul_nonneg yp (sub_nonneg.mpr b),rank,sq_nonneg ((N:ℝ)-2*u)]
  by_contra! fail
  have sep : 0 < (N:ℝ)-(x+y)-u := by linarith
  nlinarith only [mul_pos (sub_pos.mpr fail) sep, mul_nonneg xp yp,rank]

/-- For h=ceil(s), every depth actually occurring in the triangular set is
strictly below s. This strictness survives the integer rank cutoff. -/
theorem height_of_rank (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1))
    {u s : ℝ} {t : ℤ} {h : ℕ} (hn : 0 < (N:ℝ))
    (rank : weight σ i ≤ t) (threshold : (t:ℝ) = u*(N-u))
    (depth : (i:ℝ)+columnDepth left (σ i) ≤ u)
    (scale : (N:ℝ)*s ≤ N*u-3*u^2/2) (rounding : ((h-1:ℕ):ℝ) < s) :
    cornerCost σ left i + 2*(N:ℤ)*(h-1:ℕ) < 4*t := by
  rw [cornerCost_weight]
  have rank' : (weight σ i:ℝ) ≤ t := by exact_mod_cast rank
  have z := mul_le_mul_of_nonneg_left depth hn.le
  have r := mul_lt_mul_of_pos_left rounding hn
  have e : (N:ℝ)*(i+columnDepth left (σ i))+(weight σ i:ℝ)+2*N*(h-1:ℕ) < 4*(t:ℝ) := by
    nlinarith only [z,r,scale,rank',threshold]
  exact_mod_cast e

end H2RankedCorners
end

noncomputable section
namespace H2SparseCorners
open Finset H2CornerCells H2CornerAnchors

variable {N : ℕ}

theorem other_sum_le396 {N a b x y : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (short : a+b ≤ 396)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (xn : x ≤ N) (yn : y ≤ N)
    (eq : (N-a)^2+(N-b)^2 = (N-x)^2+(N-y)^2) (hn : 20000 ≤ N := by exact_mod_cast hn) : x+y ≤ a+b := by
  have eN : x+y ≤ N := by
    by_contra! bad
    have c := mul_nonneg (show 0 ≤ N-x by omega) (show 0 ≤ N-y by omega)
    have d := mul_nonneg (show 0 ≤ x+y-N by omega) (show 0 ≤ 3*N-x-y by omega)
    have p := mul_pos (show 0 < N by omega) (show 0 < N-2*(a+b) by omega)
    nlinarith only [c,d,p,eq,sq_nonneg a,sq_nonneg b]
  have band : 4*N*((x+y)-(a+b)) ≤ 2*(x+y)^2-(a+b)^2 := by
    nlinarith only [eq,mul_nonneg hx hy,sq_nonneg (a-b)]
  have bandR : 4*(N:ℝ)*(((x+y:ℤ):ℝ)-((a+b:ℤ):ℝ)) ≤
      2*((x+y:ℤ):ℝ)^2-((a+b:ℤ):ℝ)^2 := by exact_mod_cast band
  have sep := H2CornerInequalities.one_sum396 (N:ℝ) ((a+b:ℤ):ℝ) ((x+y:ℤ):ℝ)
    (by exact_mod_cast hn) (by exact_mod_cast (show 0 ≤ a+b by omega))
    (by exact_mod_cast short) (by exact_mod_cast eN) (by linarith only [bandR])
  have lt : x+y-(a+b) < 2 := by exact_mod_cast sep
  have parity := congrArg (fun z : ℤ => z%2) eq
  change ((N-a)^2+(N-b)^2)%2 = ((N-x)^2+(N-y)^2)%2 at parity
  rw [H2UniformCorners.deficit_sum_parity,H2UniformCorners.deficit_sum_parity] at parity
  omega

private def deficits (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1))
    (p : Fin (N+1) × Fin (N+1)) : ℕ × ℕ :=
  (i.val+p.1.rev.val, columnDepth left (σ i)+(flip left (σ p.2)).val)

private theorem cell_data (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1))
    {h : ℕ} {p : Fin (N+1) × Fin (N+1)} (hp : p ∈ cells σ left h) :
    let z := deficits σ left i p
    ((N:ℤ)-z.1)^2+((N:ℤ)-z.2)^2 = H2Bridge.view σ p i ∧
      z.1+z.2 ≤ i.val+columnDepth left (σ i)+(h-1) := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp (mem_filter.mp hp).1
  have small := (mem_filter.mp hd).2
  have inv (j : Fin (N+1)) : flip left (flip left j) = j := by
    cases left <;> simp [H2CornerCells.flip]
  simp only [deficits,toRows,Fin.rev_rev,Equiv.apply_symm_apply,inv,Nat.cast_add]
  rw [show H2Bridge.view σ (d.1.rev,σ.symm (flip left d.2)) i =
    H2Bridge.view σ (toRows σ left d) i from rfl, view_offsets]
  exact ⟨by ring,by omega⟩

theorem circle_two396 (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1))
    (h : ℕ) (c : ℤ) (hn : 20000 ≤ N)
    (depth : i.val+columnDepth left (σ i)+(h-1) ≤ 396) :
    ((cells σ left h).filter (fun p => H2Bridge.view σ p i=c)).card ≤ 2 := by
  let T := (cells σ left h).filter (fun p => H2Bridge.view σ p i=c)
  let S := T.image (deficits σ left i)
  have count : S.card=T.card := by
    apply card_image_of_injective
    intro p q eq
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    apply H2CornerArc.legs_inj σ left i
    · unfold H2CornerArc.rowLeg
      omega
    · unfold H2CornerArc.colLeg
      omega
  have data (z : ℕ × ℕ) (hz : z ∈ S) :
      ((N:ℤ)-z.1)^2+((N:ℤ)-z.2)^2=c ∧ z.1+z.2 ≤ 396 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨pc,col⟩ := mem_filter.mp hp
    have e := cell_data σ left i pc
    exact ⟨e.1.trans col,e.2.trans depth⟩
  have compare {p q : ℕ × ℕ} (hp : p ∈ S) (hq : q ∈ S) : q.1+q.2 ≤ p.1+p.2 := by
    have a := data p hp
    have b := data q hq
    have upper : (q.1:ℤ) ≤ N ∧ (q.2:ℤ) ≤ N := by omega
    have e := other_sum_le396 (Int.natCast_nonneg p.1)
      (Int.natCast_nonneg p.2) (by exact_mod_cast a.2) (Int.natCast_nonneg q.1)
      (Int.natCast_nonneg q.2) upper.1 upper.2 (a.1.trans b.1.symm)
    exact_mod_cast e
  change T.card ≤ 2
  rw [← count]
  rcases S.eq_empty_or_nonempty with empty | ⟨p,hp⟩
  · simp [empty]
  · have e := H2UniformCorners.circle_points S N (p.1+p.2) (p.1+p.2) c
        (fun q hq => ⟨compare hq hp,compare hp hq⟩) (fun q hq => (data q hq).1)
    simpa using e

private theorem rev_number (i : Fin (N+1)) : (i.rev:ℤ) = N-i := by
  have e : i.rev.val+i.val=N := by rw [Fin.val_rev]; have := i.isLt; omega
  omega

private def rowDef (i j : Fin (N+1)) : ℤ := (N:ℤ)-|(i:ℤ)-j|

private theorem rowDef_range (i j : Fin (N+1)) :
    0 ≤ rowDef i j ∧ rowDef i j ≤ N := by
  have a := i.isLt
  have b := j.isLt
  unfold rowDef
  constructor
  · apply sub_nonneg.mpr
    rw [abs_le]
    omega
  · linarith only [abs_nonneg ((i:ℤ)-j)]

private theorem edge_norm (σ : Equiv.Perm (Fin (N+1))) (i j : Fin (N+1)) :
    ((N:ℤ)-rowDef i j)^2+((N:ℤ)-rowDef (σ i) (σ j))^2 = edge σ i j := by
  simp only [rowDef,sub_sub_cancel,sq_abs,edge]

private theorem edge_comm (σ : Equiv.Perm (Fin (N+1))) (i j : Fin (N+1)) :
    edge σ i j = edge σ j i := by unfold edge; ring

private def linePairs (N k : ℕ) : Finset (Fin (N+1) × Fin (N+1)) :=
  univ.filter fun p => p.1.val+p.2.val = k

private def lineColors (σ : Equiv.Perm (Fin (N+1))) (k : ℕ) : Finset ℤ :=
  (linePairs N k).image fun p => edge σ p.1 p.2.rev

private theorem lineColors_card (σ : Equiv.Perm (Fin (N+1))) {k : ℕ} :
    (lineColors σ k).card ≤ (k+1) := by
  refine card_image_le.trans ?_
  suffices (linePairs N k).card ≤ (range (k+1)).card by simpa using this
  apply card_le_card_of_injOn (fun p : Fin (N+1) × Fin (N+1) => p.1.val)
  · intro p hp
    obtain eq := (mem_filter.mp hp).2
    exact mem_range.mpr (show p.1.val < (k+1) by omega)
  · intro p hp q hq eq
    change p.1.val = q.1.val at eq
    have a := (mem_filter.mp hp).2
    have b := (mem_filter.mp hq).2
    exact Prod.ext (Fin.ext eq) (Fin.ext (by omega))

private theorem line_mem_le (σ : Equiv.Perm (Fin (N+1)))
    {k : ℕ}
    {r w : Fin (N+1)} (ord : r ≤ w) (gap : rowDef r w = k) :
    edge σ r w ∈ lineColors σ k := by
  have h : (r:ℤ) ≤ w := by exact_mod_cast (show r.val ≤ w.val from ord)
  rw [rowDef,abs_of_nonpos (sub_nonpos.mpr h)] at gap
  have rev := rev_number w
  have sum : r.val+w.rev.val = k := by omega
  exact mem_image.mpr ⟨(r,w.rev),mem_filter.mpr ⟨mem_univ _,sum⟩,by simp⟩

private theorem line_mem (σ : Equiv.Perm (Fin (N+1)))
    {k : ℕ}
    {r w : Fin (N+1)} (gap : rowDef r w = k) : edge σ r w ∈ lineColors σ k := by
  rcases le_total r w with h|h
  · exact line_mem_le σ h gap
  · rw [edge_comm σ r w]
    apply line_mem_le σ h
    simpa only [rowDef,abs_sub_comm (w:ℤ) (r:ℤ)] using gap

private theorem line_sum {M a b x y : ℤ} (hn : 20000 ≤ M)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (short : a+b ≤ 396)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (xn : x ≤ M) (yn : y ≤ M)
    (eq : (M-a)^2+(M-b)^2 = (M-x)^2+(M-y)^2) : a+b = x+y := by
  have down := other_sum_le396 ha hb short hx hy xn yn eq hn
  have up := other_sum_le396 hx hy (down.trans short) ha hb
    (by omega) (by omega) eq.symm hn
  exact le_antisymm up down


private def axial (σ : Equiv.Perm (Fin (N+1))) (left hor : Bool)
    (p : Fin (N+1) × Fin (N+1)) : Prop :=
  if hor then p.1.rev = 0 else flip left (σ p.2) = 0

private def reach (σ : Equiv.Perm (Fin (N+1))) (left hor : Bool)
    (i : Fin (N+1)) := if hor then i.val else columnDepth left (σ i)

private theorem line_cover (σ : Equiv.Perm (Fin (N+1)))
    (hs : FixedFreePairing20 σ) (hn : 20000 ≤ N)
    (left hor : Bool) (i : Fin (N+1)) (near : i.val + columnDepth left (σ i) ≤ 179)
    {p : Fin (N+1) × Fin (N+1)} (hp : p ∈ cells σ left 211) (axis : axial σ left hor p)
    (old : H2Bridge.view σ p i ∈ H2Bridge.colors σ) :
    H2Bridge.view σ p i ∈ lineColors σ (reach σ left hor i) := by
  obtain ⟨⟨r,w⟩,_,eq⟩ := mem_image.mp old
  change edge σ r w = H2Bridge.view σ p i at eq
  let z := deficits σ left i p
  have h := cell_data σ left i hp
  have small : z.1+z.2 ≤ 396 := h.2.trans (by omega)
  have same : z.1 = reach σ left hor i ∨ z.2 = reach σ left hor i := by
    cases hor
    · change flip left (σ p.2) = 0 at axis
      exact Or.inr (by simp [z,deficits,reach,axis])
    · change p.1.rev = 0 at axis
      exact Or.inl (by simp [z,deficits,reach,axis])
  have a := rowDef_range r w
  have b := rowDef_range (σ r) (σ w)
  have cmp : ((N:ℤ)-z.1)^2+((N:ℤ)-z.2)^2 =
      ((N:ℤ)-rowDef r w)^2+((N:ℤ)-rowDef (σ r) (σ w))^2 :=
    (h.1.trans eq.symm).trans (edge_norm σ r w).symm
  have sums := line_sum (by exact_mod_cast hn) (Int.natCast_nonneg z.1)
    (Int.natCast_nonneg z.2) (by exact_mod_cast small) a.1 b.1 a.2 b.2 cmp
  have coord := H2UniformCorners.ordered_coordinates _ _ _ _ _ sums cmp
  have hit : rowDef r w = reach σ left hor i ∨ rowDef (σ r) (σ w) = reach σ left hor i := by
    omega
  rw [←eq]
  rcases hit with x|y
  · exact line_mem σ x
  · have transpose : edge σ (σ r) (σ w) = edge σ r w := by
      simp only [edge,hs.1,add_comm]
    rw [← transpose]
    exact line_mem σ y


private theorem line_hits (σ : Equiv.Perm (Fin (N+1)))
    (hs : FixedFreePairing20 σ) (hn : 20000 ≤ N)
    (left hor : Bool) (i : Fin (N+1)) (near : i.val+columnDepth left (σ i) ≤ 179)
    (s : Finset (Fin (N+1) × Fin (N+1))) (sub : s ⊆ cells σ left 211)
    (row : ∀ p ∈ s, axial σ left hor p) :
    (s.filter (fun p => H2Bridge.view σ p i ∈ H2Bridge.colors σ)).card ≤ reach σ left hor i + 1 := by
  refine le_trans ?_ (lineColors_card σ (k:=reach σ left hor i))
  apply card_le_card_of_injOn (fun p => H2Bridge.view σ p i)
  · intro p hp
    obtain ⟨mem,old⟩ := mem_filter.mp hp
    exact line_cover σ hs hn left hor i near (sub mem) (row p mem) old
  · intro p hp q hq eq
    have ps := (mem_filter.mp hp).1
    have qs := (mem_filter.mp hq).1
    have u := cell_data σ left i (sub ps)
    have v := cell_data σ left i (sub qs)
    let a := deficits σ left i p
    let b := deficits σ left i q
    have sa : a.1+a.2 ≤ 396 := u.2.trans (by omega)
    have sb : b.1+b.2 ≤ 396 := v.2.trans (by omega)
    have same : a.1 = b.1 ∨ a.2 = b.2 := by
      have xp := row p ps
      have xq := row q qs
      cases hor
      · change flip left (σ p.2) = 0 at xp
        change flip left (σ q.2) = 0 at xq
        exact Or.inr (by simp [a,b,deficits,xp,xq])
      · change p.1.rev = 0 at xp
        change q.1.rev = 0 at xq
        exact Or.inl (by simp [a,b,deficits,xp,xq])
    have sums := line_sum (M := (N:ℤ)) (by exact_mod_cast hn)
      (Int.natCast_nonneg a.1) (Int.natCast_nonneg a.2) (by exact_mod_cast sa)
      (Int.natCast_nonneg b.1) (Int.natCast_nonneg b.2) (by omega) (by omega)
      ((u.1.trans eq).trans v.1.symm)
    have first : a.1 = b.1 := by omega
    have second : a.2 = b.2 := by omega
    simp only [a,b,deficits] at first second
    apply H2CornerArc.legs_inj σ left i
    · unfold H2CornerArc.rowLeg
      omega
    · unfold H2CornerArc.colLeg
      omega

private theorem tie_bound (σ : Equiv.Perm (Fin (N+1))) (left hor : Bool)
    (s : Finset (Fin (N+1) × Fin (N+1))) (row : ∀ p ∈ s, axial σ left hor p)
    {i j : Fin (N+1)} (hne : i ≠ j) :
    (s.filter (fun p => H2Bridge.view σ p i = H2Bridge.view σ p j)).card ≤ 1 := by
  apply card_le_one.mpr
  rintro ⟨x,y⟩ hp ⟨z,w⟩ hq
  obtain ⟨p,e⟩ := mem_filter.mp hp
  obtain ⟨q,f⟩ := mem_filter.mp hq
  have h := row _ p
  have g := row _ q
  cases hor
  · change flip left (σ y) = 0 at h
    change flip left (σ w) = 0 at g
    have eq : y = w := by
      apply σ.injective
      have r := h.trans g.symm
      cases left
      · exact r
      · simpa only [H2CornerCells.flip,if_true,Fin.rev_rev] using congrArg Fin.rev r
    subst w
    dsimp only [H2Bridge.view] at e f
    have mul : ((x:ℤ)-z)*((i:ℤ)-j)=0 := by nlinarith only [e,f]
    rcases mul_eq_zero.mp mul with r|r
    · exact Prod.ext (show x=z from Fin.ext (by omega)) rfl
    · exact False.elim (hne (Fin.ext (by omega)))
  · change x.rev = 0 at h
    change z.rev = 0 at g
    have eq : x=z := by simpa only [Fin.rev_rev] using congrArg Fin.rev (h.trans g.symm)
    subst z
    exact Prod.ext rfl (H2Bridge.bisector_unique σ hne e f)


private theorem arm (σ : Equiv.Perm (Fin (N+1))) (hs : FixedFreePairing20 σ) (hn : 20000 ≤ N)
    (left hor : Bool) :
    ∃ s ⊆ cells σ left 211, 208 ≤ s.card ∧ (∀ p ∈ s, axial σ left hor p) ∧
      (∀ p ∈ s, ¬axial σ left (!hor) p) := by
  let z (i : Fin 210) : Fin (N+1) := ⟨i.val+1,by have := i.isLt; omega⟩
  let off (j : Fin 210) : Fin (N+1) × Fin (N+1) :=
    if hor then (0,z j) else (z j,0)
  let f (j : Fin 210) := toRows σ left (off j)
  let X := univ.image f
  let s := X.filter fun p => p.1 ≠ p.2 ∧ σ p.1 ≠ p.2
  have all : X.card = 210 := by
    have inj : Function.Injective f := by
      intro j k eq
      have h : off j = off k := toRows_injective σ left eq
      have a := congrArg (fun t => t.1.val+t.2.val) h
      cases hor <;> simp [off,z] at a <;> exact Fin.ext a
    rw [show X = univ.image f from rfl,card_image_of_injective _ inj,
      card_univ,Fintype.card_fin]
  have sub : s ⊆ cells σ left 211 := by
    intro p hp
    obtain ⟨mem,ok⟩ := mem_filter.mp hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp mem
    refine mem_filter.mpr ⟨mem_image.mpr ⟨off j,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩,ok⟩
    cases hor <;> simp [off,z] <;> omega
  have sX : s ⊆ X := filter_subset _ _
  let u := if hor then (0 : Fin (N+1)).rev else σ.symm (flip left 0)
  have fixed (p) (hp : p ∈ X) : if hor then p.1 = u else p.2 = u := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    cases hor <;> rfl
  let alt := if hor then (u,σ u) else (σ u,u)
  have deleted : X \ s ⊆ {(u,u),alt} := by
    intro p hp
    obtain ⟨mem,out⟩ := mem_sdiff.mp hp
    have eq := fixed p mem
    by_cases h : p.1 = p.2
    · apply mem_insert.mpr
      left
      cases hor <;> simp only [Bool.false_eq_true,if_false,if_true] at eq <;>
        exact Prod.ext (by grind) (by grind)
    have mate : σ p.1 = p.2 := Classical.byContradiction fun ne =>
      out (mem_filter.mpr ⟨mem,h,ne⟩)
    have back : σ p.2 = p.1 := by rw [←mate,hs.1]
    apply mem_insert.mpr
    right
    apply mem_singleton.mpr
    cases hor
    · change p.2 = u at eq
      exact Prod.ext (back.symm.trans (congrArg σ eq)) eq
    · change p.1 = u at eq
      exact Prod.ext eq (mate.symm.trans (congrArg σ eq))
  have few : (X \ s).card ≤ 2 := (card_le_card deleted).trans card_le_two
  have total := card_sdiff_add_card_eq_card sX
  have inv (j : Fin (N+1)) : flip left (flip left j) = j := by
    cases left <;> simp [H2CornerCells.flip]
  refine ⟨s,sub,by omega,?_,?_⟩
  · intro p hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp (sX hp)
    cases hor <;> simp [axial,f,toRows,off,inv]
  · intro p hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp (sX hp)
    have nz : z j ≠ 0 := Fin.ne_of_val_ne (by simp [z])
    cases hor <;> simp [axial,f,toRows,off,inv,nz]


theorem short_line (σ : Equiv.Perm (Fin (N+1)))
    (hs : FixedFreePairing20 σ) (hn : 20000 ≤ N)
    (left : Bool) (A : Finset (Fin (N+1))) (six : A.card=6)
    (anchors : ∀ i ∈ A, i < i.rev ∧ anchorSide left (σ i))
    (near : ∀ i ∈ A, i.val+columnDepth left (σ i) ≤ 179) :
    H2Bridge.certificate σ := by
  obtain ⟨s,ss,cs,rs,ns⟩ := arm σ hs hn left true
  obtain ⟨t,st,ct,rt,_⟩ := arm σ hs hn left false
  have dis : Disjoint s t := disjoint_left.mpr (fun p h k => ns p h (rt p k))
  have sub := union_subset ss st
  have fits : 2*211 ≤ N+1 := by omega
  refine ⟨s ∪ t,A,H2Bridge.colors σ,181,2,
    fun _ hp => admissible σ hs left fits (sub hp),
    fun _ hp i hi => anchor_stays σ left fits (sub hp) (anchors i hi).1 (anchors i hi).2,
    fun _ _ _ _ h => h,?_,?_,?_⟩
  · intro i hi
    rw [filter_union]
    refine (card_union_le _ _).trans ?_
    have a := line_hits σ hs hn left true i (near i hi) s ss rs
    have b := line_hits σ hs hn left false i (near i hi) t st rt
    simp only [reach,if_true,Bool.false_eq_true,if_false] at a b
    have := near i hi
    omega
  · intro q hq
    have ne := (mem_filter.mp hq).2.ne
    rw [filter_union]
    exact (card_union_le _ _).trans (Nat.add_le_add
      (tie_bound σ left true s rs ne) (tie_bound σ left false t rt ne))
  · rw [six,show Nat.choose 6 2 = 15 by decide,card_union_of_disjoint dis]
    omega

end H2SparseCorners
end

noncomputable section

/-
# Counting nontrivial ordered pairs on circles in a triangular corner

Use the primitive direction of the displacement, a bin of width the larger
component, and two distinct indices recording the orientation and scale.
The components are unequal, so the slope count has no diagonal term.
-/

namespace NewCircle20
open Finset

abbrev Point := ℕ × ℕ

def pts (_N _a _b C : ℕ) : Finset Point :=
  ((range (C+1)) ×ˢ (range (C+1))).filter fun p => p.1 + p.2 ≤ C

def norm (N a b : ℕ) (p : Point) : ℤ :=
  ((N : ℤ) - a - p.1)^2 + ((N : ℤ) - b - p.2)^2

def pairs (N a b C : ℕ) : Finset (Point × Point) :=
  ((pts N a b C) ×ˢ (pts N a b C)).filter fun z =>
    z.1 ≠ z.2 ∧ norm N a b z.1 = norm N a b z.2 ∧
    ¬ ((N : ℤ) - a - z.1.1 = (N : ℤ) - b - z.2.2 ∧
       (N : ℤ) - b - z.1.2 = (N : ℤ) - a - z.2.1)

def J (N a b C : ℕ) : ℕ := (pairs N a b C).card

private def Line (N a b s t d u v : ℕ) : Prop :=
  2*s*(a+u) + d*s*s + 2*t*N = 2*t*(b+v) + d*t*t + 2*s*N

private structure Ray (N a b C s t d u v : ℕ) : Prop where
  hs : 0 < s
  ht : 0 < t
  hd : 0 < d
  cop : Nat.Coprime s t
  ne : s ≠ t
  room : u+v+d*max s t ≤ C
  line : Line N a b s t d u v

private def pose (rev : Bool) (s t d u v : ℕ) : Point × Point :=
  let p := (u,v+d*t)
  let q := (u+d*s,v)
  if rev then (q,p) else (p,q)

private theorem line_of_eq {N a b s t d u v : ℕ} (hd : 0 < d)
    (eq : norm N a b (u,v+d*t) = norm N a b (u+d*s,v)) :
    Line N a b s t d u v := by
  change ((N : ℤ) - a - u)^2 + ((N : ℤ) - b - (v+d*t : ℕ))^2 =
    ((N : ℤ) - a - (u+d*s : ℕ))^2 + ((N : ℤ) - b - v)^2 at eq
  push_cast at eq
  have hz : (d : ℤ) ≠ 0 := by omega
  unfold Line
  zify
  apply mul_left_cancel₀ hz
  linear_combination -eq

private theorem no_equal_steps {N a b s t d u v : ℕ} (hs : 0 < s)
    (line : Line N a b s t d u v)
    (ne : ¬ ((N : ℤ) - a - u = (N : ℤ) - b - v ∧
       (N : ℤ) - b - (v+d*t : ℕ) = (N : ℤ) - a - (u+d*s : ℕ))) :
    s ≠ t := by
  intro e
  subst t
  unfold Line at line
  have hh : a+u = b+v := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2*s by omega)
    omega
  apply ne
  constructor <;> omega

private theorem decompose {N a b C : ℕ} {p q : Point}
    (hp : p.1 + p.2 ≤ C) (hq : q.1 + q.2 ≤ C)
    (hx : p.1 < q.1) (hy : q.2 < p.2)
    (eq : norm N a b p = norm N a b q)
    (ne : ¬ ((N : ℤ) - a - p.1 = (N : ℤ) - b - q.2 ∧
      (N : ℤ) - b - p.2 = (N : ℤ) - a - q.1)) :
    ∃ s t d u v, Ray N a b C s t d u v ∧ p = (u,v+d*t) ∧ q = (u+d*s,v) := by
  let dx := q.1 - p.1
  let dy := p.2 - q.2
  let d := Nat.gcd dx dy
  let s := dx / d
  let t := dy / d
  have x : 0 < dx := Nat.sub_pos_of_lt hx
  have y : 0 < dy := Nat.sub_pos_of_lt hy
  have hd : 0 < d := Nat.gcd_pos_of_pos_left dy x
  have hs : 0 < s := Nat.div_gcd_pos_of_pos_left dy x
  have ht : 0 < t := Nat.div_gcd_pos_of_pos_right dx y
  have es : d*s = dx := Nat.mul_div_cancel' (Nat.gcd_dvd_left dx dy)
  have et : d*t = dy := Nat.mul_div_cancel' (Nat.gcd_dvd_right dx dy)
  have ex : p.1+d*s = q.1 := by rw [es]; exact Nat.add_sub_of_le hx.le
  have ey : q.2+d*t = p.2 := by rw [et]; exact Nat.add_sub_of_le hy.le
  have ep : p = (p.1,q.2+d*t) := by rw [ey]
  have eq' : q = (p.1+d*s,q.2) := by rw [ex]
  have line : Line N a b s t d p.1 q.2 := line_of_eq hd (by rw [ey, ex]; exact eq)
  have sep : s ≠ t := no_equal_steps hs line (by rw [ey, ex]; exact ne)
  have room : p.1 + q.2 + d*max s t ≤ C := by
    rcases le_total s t with h | h
    · rw [max_eq_right h]
      omega
    · rw [max_eq_left h]
      omega
  exact ⟨s,t,d,p.1,q.2,
    ⟨hs,ht,hd,Nat.coprime_div_gcd_div_gcd hd,sep,room,line⟩,ep,eq'⟩

private theorem opp {N a b C : ℕ} {p q : Point}
    (ha : a ≤ N/2) (hb : b ≤ N/2) (hn : 8*C < N)
    (hp : p.1 + p.2 ≤ C) (hq : q.1 + q.2 ≤ C)
    (hne : p ≠ q) (eq : norm N a b p = norm N a b q) :
    (p.1 < q.1 ∧ q.2 < p.2) ∨ (q.1 < p.1 ∧ p.2 < q.2) := by
  have both : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
    by_contra! h
    exact hne (Prod.ext h.1 h.2)
  have px : 0 < (N : ℤ) - a - p.1 := by omega
  have py : 0 < (N : ℤ) - b - p.2 := by omega
  have qx : 0 < (N : ℤ) - a - q.1 := by omega
  have qy : 0 < (N : ℤ) - b - q.2 := by omega
  have cmp (x y z t : ℤ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
      (ht : 0 < t) (he : x^2 + y^2 = z^2 + t^2) (lt : x < z) : t < y := by
    by_contra! bad
    linarith only [he, mul_pos (sub_pos.mpr lt) (add_pos hz hx),
      mul_nonneg (sub_nonneg.mpr bad) (add_pos ht hy).le]
  unfold norm at eq
  have x₁ := cmp _ _ _ _ px py qx qy eq
  have x₂ := cmp _ _ _ _ qx qy px py eq.symm
  rw [add_comm, add_comm (((N : ℤ)-a-q.1)^2)] at eq
  have y₁ := cmp _ _ _ _ py px qy qx eq
  have y₂ := cmp _ _ _ _ qy qx py px eq.symm
  omega

private theorem represent {N a b C : ℕ}
    (ha : a ≤ N/2) (hb : b ≤ N/2) (hn : 8*C < N) :
    ∀ e ∈ pairs N a b C, ∃ (rev : Bool) (s t d u v : ℕ),
      Ray N a b C s t d u v ∧ e = pose rev s t d u v := by
  rintro ⟨p,q⟩ h
  obtain ⟨pq,hne,eq,ne⟩ := mem_filter.mp h
  obtain ⟨hp,hq⟩ := mem_product.mp pq
  have hp' : p.1 + p.2 ≤ C := (mem_filter.mp hp).2
  have hq' : q.1 + q.2 ≤ C := (mem_filter.mp hq).2
  rcases opp ha hb hn hp' hq' hne eq with hxy | hxy
  · obtain ⟨s,t,d,u,v,hr,ep,eq'⟩ :=
      decompose hp' hq' hxy.1 hxy.2 eq ne
    exact ⟨false,s,t,d,u,v,hr,Prod.ext ep eq'⟩
  · obtain ⟨s,t,d,u,v,hr,eq',ep⟩ :=
      decompose hq' hp' hxy.1 hxy.2 eq.symm (fun h => ne ⟨h.2.symm,h.1.symm⟩)
    exact ⟨true,s,t,d,u,v,hr,Prod.ext ep eq'⟩

private def slope (N a C s t : ℕ) : ℕ :=
  if t < s then s-t else (a+C) * max s t / N + (t-s)

private def order (rev : Bool) (m d : ℕ) : Point :=
  if rev then (m+d,m) else (m,m+d)

private def pack (N a C : ℕ) (rev : Bool) (s t d u v : ℕ) : ℕ × ℕ × Point :=
  (max s t, slope N a C s t, order rev ((u+v)/max s t) d)

private theorem slope_limits {N a b C s t d u v : ℕ}
    (hn : 0 < N) (r : Ray N a b C s t d u v) :
    s-t ≤ (a+C) * max s t / N ∧ t-s ≤ (b+C) * max s t / N := by
  have room := r.room
  have h1 := Nat.mul_le_mul_left d (le_max_left s t)
  have h2 := Nat.mul_le_mul_left d (le_max_right s t)
  have us : 2*u + d*s ≤ 2*C := by omega
  have vt : 2*v + d*t ≤ 2*C := by omega
  have line := r.line
  unfold Line at line
  constructor
  · rcases le_total s t with st | st
    · rw [Nat.sub_eq_zero_of_le st]
      exact Nat.zero_le _
    · rw [max_eq_left st, Nat.le_div_iff_mul_le hn, Nat.sub_mul]
      have bnd : s*N ≤ t*N + (a+C)*s := by
        linarith only [line, Nat.mul_le_mul_left s us, Nat.zero_le (2*t*(b+v)),
          Nat.zero_le (d*t*t)]
      omega
  · rcases le_total t s with st | st
    · rw [Nat.sub_eq_zero_of_le st]
      exact Nat.zero_le _
    · rw [max_eq_right st, Nat.le_div_iff_mul_le hn, Nat.sub_mul]
      have bnd : t*N ≤ s*N + (b+C)*t := by
        linarith only [line, Nat.mul_le_mul_left t vt, Nat.zero_le (2*s*(a+u)),
          Nat.zero_le (d*s*s)]
      omega

private theorem slope_unique {N a b C s t d u v s' t' d' u' v' : ℕ}
    (hn : 0 < N) (r : Ray N a b C s t d u v)
    (r' : Ray N a b C s' t' d' u' v')
    (eh : max s t = max s' t') (es : slope N a C s t = slope N a C s' t') :
    s = s' ∧ t = t' := by
  have h := (slope_limits hn r).1
  have h' := (slope_limits hn r').1
  have ne := r.ne
  have ne' := r'.ne
  unfold slope at es
  rw [← eh] at es h'
  split_ifs at es <;> omega

private theorem gap {s t u v w z : ℕ} (hs : 0 < s)
    (cp : Nat.Coprime s t) (eq : s*u + t*z = s*w + t*v)
    (lt : u < w) : u+v + max s t ≤ w+z := by
  have su : s*u < s*w := Nat.mul_lt_mul_of_pos_left lt hs
  have vz : v < z := by
    by_contra! bad
    have := Nat.mul_le_mul_left t bad
    omega
  have de : s*(w-u) = t*(z-v) := by
    rw [Nat.mul_sub, Nat.mul_sub]
    omega
  have tx : t ∣ w-u :=
    cp.symm.dvd_of_dvd_mul_left (by rw [de]; exact dvd_mul_right t _)
  have sy : s ∣ z-v :=
    cp.dvd_of_dvd_mul_left (by rw [← de]; exact dvd_mul_right s _)
  have tx' := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) tx
  have sy' := Nat.le_of_dvd (Nat.sub_pos_of_lt vz) sy
  omega

private theorem bin_lt {x y h : ℕ} (hh : 0 < h) (xy : x+h ≤ y) : x/h < y/h := by
  change x/h + 1 ≤ y/h
  rw [Nat.le_div_iff_mul_le hh, Nat.add_mul, Nat.one_mul]
  exact (Nat.add_le_add_right (Nat.div_mul_le_self x h) h).trans xy

private theorem bin_unique {N a b s t d u v w z : ℕ}
    (hs : 0 < s) (ht : 0 < t) (cp : Nat.Coprime s t)
    (l1 : Line N a b s t d u v) (l2 : Line N a b s t d w z)
    (same : (u+v)/max s t = (w+z)/max s t) : u = w ∧ v = z := by
  unfold Line at l1 l2
  have eq : s*u + t*z = s*w + t*v := by linarith only [l1,l2]
  have hh : 0 < max s t := lt_of_lt_of_le hs (le_max_left _ _)
  rcases lt_trichotomy u w with h | h | h
  · exact False.elim ((bin_lt hh (gap hs cp eq h)).ne same)
  · subst w
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left ht (by omega)⟩
  · exact False.elim ((bin_lt hh (gap hs cp eq.symm h)).ne same.symm)

private theorem order_unique {rev rev' : Bool} {m m' d d' : ℕ}
    (hd : 0 < d) (hd' : 0 < d') (eq : order rev m d = order rev' m' d') :
    rev = rev' ∧ m = m' ∧ d = d' := by
  cases rev <;> cases rev' <;> simp [order] at eq ⊢ <;> omega

private theorem pack_unique {N a b C s t d u v s' t' d' u' v' : ℕ} {rev rev' : Bool}
    (hn : 0 < N) (r : Ray N a b C s t d u v)
    (r' : Ray N a b C s' t' d' u' v')
    (eq : pack N a C rev s t d u v = pack N a C rev' s' t' d' u' v') :
    pose rev s t d u v = pose rev' s' t' d' u' v' := by
  unfold pack at eq
  obtain ⟨eh,ee⟩ := Prod.mk.inj eq
  obtain ⟨es,eo⟩ := Prod.mk.inj ee
  obtain ⟨rfl,rfl⟩ := slope_unique hn r r' eh es
  obtain ⟨rfl,bins,rfl⟩ := order_unique r.hd r'.hd eo
  obtain ⟨rfl,rfl⟩ := bin_unique r.hs r.ht r.cop r.line r'.line bins
  rfl

private def width (N a b C h : ℕ) := (a+C)*h/N + (b+C)*h/N

private def bins (N a b C h : ℕ) : Finset (ℕ × ℕ × Point) :=
  ({h} : Finset ℕ) ×ˢ (Icc 1 (width N a b C h) ×ˢ (range (C/h+1)).offDiag)

private theorem order_mem {m d M : ℕ} (rev : Bool) (hd : 0 < d) (le : m+d ≤ M) :
    order rev m d ∈ (range (M+1)).offDiag := by
  cases rev <;> simp [order, mem_offDiag] <;> omega

private theorem pack_mem {N a b C s t d u v : ℕ} (rev : Bool)
    (hn : 0 < N) (r : Ray N a b C s t d u v) :
    pack N a C rev s t d u v ∈ (Icc 2 C).biUnion (bins N a b C) := by
  have hs := r.hs
  have ht := r.ht
  have hd := r.hd
  have ne := r.ne
  have room := r.room
  have hh : 2 ≤ max s t := by omega
  have h0 : 0 < max s t := by omega
  have hC : max s t ≤ C := by
    have := Nat.mul_le_mul_right (max s t) (show 1 ≤ d by omega)
    rw [Nat.one_mul] at this
    omega
  have bound : (u+v)/max s t + d ≤ C/max s t := by
    rw [Nat.le_div_iff_mul_le h0, Nat.add_mul]
    exact (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _).trans room
  have inside : slope N a C s t ∈ Icc 1 (width N a b C (max s t)) := by
    obtain ⟨lo,hi⟩ := slope_limits hn r
    rw [mem_Icc]
    unfold slope width
    split <;> omega
  apply mem_biUnion.mpr
  refine ⟨max s t, mem_Icc.mpr ⟨hh,hC⟩, ?_⟩
  exact mem_product.mpr ⟨mem_singleton_self _, mem_product.mpr
    ⟨inside,order_mem rev hd bound⟩⟩

private theorem bins_card (N a b C h : ℕ) :
    (bins N a b C h).card = width N a b C h * (C/h * (C/h + 1)) := by
  simp only [bins, card_product, card_singleton, one_mul, Nat.card_Icc,
    Nat.add_sub_cancel, offDiag_card, card_range]
  rw [show (C/h+1)*(C/h+1) - (C/h+1) = C/h*(C/h+1) by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]]

private theorem circle_discrete {N a b C : ℕ}
    (ha : a ≤ N/2) (hb : b ≤ N/2) (hn : 8*C < N) :
    J N a b C ≤ ∑ h ∈ Icc 2 C, width N a b C h * (C/h * (C/h+1)) := by
  classical
  have pos : 0 < N := by omega
  choose! rev s t d u v cert using represent ha hb hn
  let code := fun z => pack N a C (rev z) (s z) (t z) (d z) (u z) (v z)
  calc
    _ ≤ ((Icc 2 C).biUnion (bins N a b C)).card := by
      apply card_le_card_of_injOn code
      · intro z hz
        exact pack_mem (rev z) pos (cert z hz).1
      · intro z hz z' hz' eq
        exact (cert z hz).2.trans
          ((pack_unique pos (cert z hz).1 (cert z' hz').1 eq).trans (cert z' hz').2.symm)
    _ ≤ ∑ h ∈ Icc 2 C, (bins N a b C h).card := card_biUnion_le
    _ = _ := sum_congr rfl (fun h _ => bins_card N a b C h)

private theorem bound_height {N a b C h : ℕ} (hn : 0 < N) (hh : 0 < h) :
    ((width N a b C h * (C/h * (C/h+1)) : ℕ) : ℝ) ≤
      (((a : ℝ) + b + 2*C) / N) * (C : ℝ)^2 * (1/(h : ℝ)) +
      (((a : ℝ) + b + 2*C) / N) * C := by
  have Npos : 0 < (N : ℝ) := by exact_mod_cast hn
  have hpos : 0 < (h : ℝ) := by exact_mod_cast hh
  let D := ((a : ℝ) + b + 2*C) / N
  let m := ((C/h : ℕ) : ℝ)
  have D0 : 0 ≤ D := by unfold D; positivity
  have m0 : 0 ≤ m := by unfold m; positivity
  have w : (width N a b C h : ℝ) ≤ D*h := by
    have hw : width N a b C h * N ≤ (a+b+2*C)*h := by
      unfold width
      rw [Nat.add_mul]
      linarith only [Nat.div_mul_le_self ((a+C)*h) N, Nat.div_mul_le_self ((b+C)*h) N]
    unfold D
    rw [div_mul_eq_mul_div, le_div_iff₀ Npos]
    exact_mod_cast hw
  have hm : m*h ≤ (C : ℝ) := by
    unfold m
    exact_mod_cast Nat.div_mul_le_self C h
  have low : m+1 ≤ (C : ℝ)/h+1 := by
    linarith only [(le_div_iff₀ hpos).mpr hm]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ (D*h)*(m*(m+1)) := mul_le_mul_of_nonneg_right w (by positivity)
    _ = D*(m*h)*(m+1) := by ring
    _ ≤ D*C*((C : ℝ)/h+1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hm D0) low (by positivity) (by positivity)
    _ = D*(C : ℝ)^2*(1/(h : ℝ)) + D*C := by ring

private theorem sum_heights (D : ℝ) (D0 : 0 ≤ D) {C : ℕ} (hc : 1 ≤ C) :
    (∑ h ∈ Icc 2 C, (D*(C : ℝ)^2*(1/(h : ℝ)) + D*C)) ≤
      D*(C : ℝ)^2 * ∑ h ∈ Icc 1 C, 1/(h : ℝ) := by
  have index : Icc 1 C = insert 1 (Icc 2 C) := by
    ext n
    simp only [mem_Icc, mem_insert]
    omega
  have one : 1 ∉ Icc 2 C := by simp
  have count : ((Icc 2 C).card : ℝ) ≤ C := by
    exact_mod_cast (show (Icc 2 C).card ≤ C by rw [Nat.card_Icc]; omega)
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, index, sum_insert one,
    Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_right count (show 0 ≤ D*C by positivity)]

/-- The ordered, non-swapped collisions on the triangular set of offsets. -/
theorem circle_bound {N a b C : ℕ}
    (ha : a ≤ N/2) (hb : b ≤ N/2) (hc : 1 ≤ C) (hn : 8*C < N) :
    (J N a b C : ℝ) ≤ ((a : ℝ) + b + 2*C) / N * (C : ℝ)^2 *
      ∑ h ∈ Icc 1 C, 1/(h : ℝ) := by
  have pos : 0 < N := by omega
  have disc : (J N a b C : ℝ) ≤
      ((∑ h ∈ Icc 2 C, width N a b C h * (C/h * (C/h+1)) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (circle_discrete ha hb hn)
  rw [Nat.cast_sum] at disc
  refine disc.trans (le_trans ?_ (sum_heights _ (by positivity) hc))
  apply sum_le_sum
  intro h hh
  exact bound_height pos (lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp hh).1)

end NewCircle20

namespace NewCircle20.Sharp
open Finset

/- The signed primitive slope numerator j = s-t lies in a narrow interval
   at each height. Its denominator is N-b on the positive side, N-a on
   the negative side. On the side in use this denominator is at least
   2N/3, giving width at most 3h/8. -/
private theorem posRay {N a b C s t d u v : ℕ} (big : 20000 ≤ N)
    (hb : b ≤ N/2) (hd : 2*(a+b) ≤ N+40) (hn : 8*C<N)
    (r : Ray N a b C s t d u v) (st : t < s) :
    2*(N:ℤ) ≤ 3*((N:ℤ)-b) ∧
    ((a:ℤ)-b-C)*s ≤ ((N:ℤ)-b)*((s:ℤ)-t) ∧
    ((N:ℤ)-b)*((s:ℤ)-t) ≤ ((a:ℤ)-b+C)*s := by
  have room := r.room
  rw [max_eq_left st.le] at room
  have line := r.line
  unfold Line at line
  have vt : (t:ℤ)*v ≤ (s:ℤ)*C :=
    mul_le_mul (by omega) (by omega) (by positivity) (by positivity)
  have ss : (d:ℤ)*t*t ≤ (d:ℤ)*s*s :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by omega) (by positivity)) (by omega)
      (by positivity) (by positivity)
  have us : (2:ℤ)*u + (d:ℤ)*s ≤ 2*(C:ℤ) := by omega
  zify at line
  have lo : ((a:ℤ)-b-C)*s ≤ ((N:ℤ)-b)*((s:ℤ)-t) := by
    linarith only [line, vt, ss, show 0 ≤ (s:ℤ)*u by positivity]
  have hi : ((N:ℤ)-b)*((s:ℤ)-t) ≤ ((a:ℤ)-b+C)*s := by
    linarith only [line, mul_le_mul_of_nonneg_left us (show 0 ≤ (s:ℤ) by positivity),
      show 0 ≤ (d:ℤ)*t*t by positivity, show 0 ≤ (t:ℤ)*v by positivity]
  have pos : 0 < (a:ℤ)-b+C := by
    by_contra! bad
    have := mul_nonpos_of_nonpos_of_nonneg bad (show 0 ≤ (s:ℤ) by positivity)
    exact (mul_pos (show 0 < (N:ℤ)-b by omega) (show 0 < (s:ℤ)-t by omega)).not_ge
      (hi.trans this)
  exact ⟨by omega, lo, hi⟩

private def direction (N a b C h : ℕ) (j : ℤ) : Prop :=
  (0 ≤ j ∧ 2*(N:ℤ) ≤ 3*((N:ℤ)-b) ∧
   ((a:ℤ)-b-C)*h ≤ ((N:ℤ)-b)*j ∧ ((N:ℤ)-b)*j ≤ ((a:ℤ)-b+C)*h) ∨
  (j ≤ 0 ∧ 2*(N:ℤ) ≤ 3*((N:ℤ)-a) ∧
   ((a:ℤ)-b-C)*h ≤ ((N:ℤ)-a)*j ∧ ((N:ℤ)-a)*j ≤ ((a:ℤ)-b+C)*h)

private theorem turn {N a b C s t d u v : ℕ} (r : Ray N a b C s t d u v) :
    Ray N b a C t s d v u := by
  refine ⟨r.ht,r.hs,r.hd,r.cop.symm,Ne.symm r.ne,?_,?_⟩
  · rw [add_comm v, max_comm]; exact r.room
  · exact Eq.symm r.line

private theorem ray_dir {N a b C s t d u v : ℕ} (big : 20000 ≤ N)
    (ha : a ≤ N/2) (hb : b ≤ N/2) (hd : 2*(a+b) ≤ N+40) (hn : 8*C<N)
    (r : Ray N a b C s t d u v) :
    direction N a b C (max s t) ((s:ℤ)-t) := by
  rcases lt_or_gt_of_ne r.ne with h|h
  · rw [max_eq_right h.le]
    obtain ⟨den,lo,hi⟩ := posRay big ha (by omega) hn (turn r) h
    exact Or.inr ⟨by omega,den,by linarith only [hi],by linarith only [lo]⟩
  · rw [max_eq_left h.le]
    exact Or.inl ⟨by omega,posRay big hb hd hn r h⟩

private theorem dir_span {N a b C h : ℕ} {x y : ℤ} (hn : 8*C<N)
    (hx : direction N a b C h x) (hy : direction N a b C h y) (xy : x ≤ y) :
    8*(y-x) ≤ 3*(h:ℤ) := by
  have inter : 2*(N:ℤ)*(y-x) ≤ 6*(C:ℤ)*h := by
    have step := sub_nonneg.mpr xy
    rcases hx with ⟨px,dx,lx,ux⟩|⟨px,dx,lx,ux⟩ <;>
      rcases hy with ⟨py,dy,ly,uy⟩|⟨py,dy,ly,uy⟩
    · linarith only [lx,uy,mul_le_mul_of_nonneg_right dx step]
    · have : y = x := by omega
      rw [this, sub_self, mul_zero]; positivity
    · linarith only [lx,uy,mul_le_mul_of_nonneg_right dy py,
        mul_le_mul_of_nonpos_right dx px]
    · linarith only [lx,uy,mul_le_mul_of_nonneg_right dx step]
  have pos : 0 < (N:ℤ) := by omega
  apply (mul_le_mul_iff_right₀ pos).mp
  linarith only [inter,mul_le_mul_of_nonneg_right
    (show 8*(C:ℤ) ≤ N by omega) (show 0 ≤ (h:ℤ) by positivity)]

private noncomputable def dirs (N a b C h : ℕ) : Finset ℤ := by
  classical
  exact (Icc (-(h:ℤ)) (h:ℤ)).filter (direction N a b C h)

private theorem num_dir (N a b C h : ℕ) (hn : 8*C<N) :
    ((dirs N a b C h).card:ℝ) ≤ 3/8*(h:ℝ)+1 := by
  classical
  let S := dirs N a b C h
  rcases S.eq_empty_or_nonempty with e | e
  · change (S.card:ℝ) ≤ _
    rw [e,card_empty,Nat.cast_zero]; positivity
  let x := S.min' e
  let y := S.max' e
  have xS : x ∈ S := min'_mem _ _
  have yS : y ∈ S := max'_mem _ _
  have d (z : ℤ) (hz : z ∈ S) : direction N a b C h z := by
    unfold S dirs at hz
    exact (mem_filter.mp hz).2
  have xy : x ≤ y := min'_le _ _ yS
  have m := dir_span hn (d _ xS) (d _ yS) xy
  have sub : S ⊆ Icc x y := fun z hz => mem_Icc.mpr ⟨min'_le _ _ hz,le_max' _ _ hz⟩
  have card := card_le_card sub
  rw [Int.card_Icc] at card
  have bd : 8*S.card ≤ 3*h+8 := by omega
  have bd' : 8*(S.card:ℝ) ≤ 3*(h:ℝ)+8 := by exact_mod_cast bd
  change (S.card:ℝ) ≤ _
  linarith only [bd']

private theorem parity {N a b C s t d u v : ℕ} (r : Ray N a b C s t d u v)
    (he : max s t % 2 = 0) : d%2 = 0 := by
  have cop : ¬(s%2 = 0 ∧ t%2 = 0) := by
    rintro ⟨e,f⟩
    have h := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero e) (Nat.dvd_of_mod_eq_zero f)
    rw [r.cop.gcd_eq_one] at h
    omega
  have line := r.line
  unfold Line at line
  have eq : (d*s*s)%2 = (d*t*t)%2 := by
    rw [mul_assoc 2 s, mul_assoc 2 t, mul_assoc 2 t, mul_assoc 2 s] at line
    omega
  rw [Nat.mul_mod, Nat.mul_mod (d*t), Nat.mul_mod d s, Nat.mul_mod d t] at eq
  by_contra neq
  have odd : d%2 = 1 := by omega
  rcases (show (s%2=0 ∧ t%2=1) ∨ (s%2=1 ∧ t%2=0) by omega) with h|h <;>
    rw [odd, h.1, h.2] at eq <;> norm_num at eq

private def panel (M h : ℕ) : Finset Point :=
  (range (M+1)).offDiag.filter fun p => h%2 = 0 → p.1%2 = p.2%2

private def move (p : Point) : Point :=
  if p.1 < p.2 then (p.1,p.2-1) else (p.1-1,p.2)

private theorem half_panel (M h : ℕ) (he : h%2 = 0) :
    2*(panel M h).card ≤ M*(M+1) := by
  let S := panel M h
  have spec (p : Point) : p ∈ S ↔
      (p.1 < M+1 ∧ p.2 < M+1 ∧ p.1 ≠ p.2) ∧ p.1%2 = p.2%2 := by
    simp [S,panel,mem_offDiag,he]
  have inj : Set.InjOn move (↑S : Set Point) := by
    intro p hp q hq eq
    have hp' := (spec p).mp hp
    have hq' := (spec q).mp hq
    apply Prod.ext
    · unfold move at eq
      split_ifs at eq <;> simp only [Prod.mk.injEq] at eq <;> omega
    · unfold move at eq
      split_ifs at eq <;> simp only [Prod.mk.injEq] at eq <;> omega
  have ds : Disjoint S (S.image move) := by
    apply disjoint_left.mpr
    intro p hp h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    have hp' := (spec _).mp hp
    have hq' := (spec q).mp hq
    unfold move at hp'
    split_ifs at hp' <;> simp only at hp' <;> omega
  have sub : S ∪ S.image move ⊆ (range (M+1)).offDiag := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · exact (mem_filter.mp h).1
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    have hq' := (spec q).mp hq
    simp only [mem_offDiag,mem_range,move]
    split <;> simp only <;> omega
  have bound := card_le_card sub
  rw [card_union_of_disjoint ds,card_image_of_injOn inj,offDiag_card,card_range,
    Nat.add_mul M 1, Nat.one_mul, Nat.add_sub_cancel] at bound
  rw [two_mul]
  exact bound

private noncomputable def table (N a b C h : ℕ) : Finset (ℕ × ℤ × Point) :=
  ({h} : Finset ℕ) ×ˢ (dirs N a b C h ×ˢ panel (C/h) h)

private def encode (rev : Bool) (s t d u v : ℕ) : ℕ × ℤ × Point :=
  (max s t, (s:ℤ)-t, order rev ((u+v)/max s t) d)

private theorem unambiguous {N a b C s t d u v s' t' d' u' v' : ℕ} {rev rev' : Bool}
    (r : Ray N a b C s t d u v) (r' : Ray N a b C s' t' d' u' v')
    (eq : encode rev s t d u v = encode rev' s' t' d' u' v') :
    pose rev s t d u v = pose rev' s' t' d' u' v' := by
  unfold encode at eq
  obtain ⟨eh,ee⟩ := Prod.mk.inj eq
  obtain ⟨es,eo⟩ := Prod.mk.inj ee
  obtain ⟨rfl,rfl⟩ : s = s' ∧ t = t' := by omega
  obtain ⟨rfl,bins,rfl⟩ := order_unique r.hd r'.hd eo
  obtain ⟨rfl,rfl⟩ := bin_unique r.hs r.ht r.cop r.line r'.line bins
  rfl

private theorem in_table {N a b C s t d u v : ℕ} (rev : Bool)
    (big : 20000 ≤ N) (ha : a ≤ N/2) (hb : b ≤ N/2)
    (hd : 2*(a+b) ≤ N+40) (hn : 8*C<N) (r : Ray N a b C s t d u v) :
    encode rev s t d u v ∈ (Icc 2 C).biUnion (table N a b C) := by
  classical
  have hs := r.hs
  have ht := r.ht
  have dp := r.hd
  have ne := r.ne
  have room := r.room
  have hh : 2 ≤ max s t := by omega
  have h0 : 0 < max s t := by omega
  have hC : max s t ≤ C := by
    have := Nat.mul_le_mul_right (max s t) (show 1 ≤ d by omega)
    rw [Nat.one_mul] at this
    omega
  have bound : (u+v)/max s t + d ≤ C/max s t := by
    rw [Nat.le_div_iff_mul_le h0, Nat.add_mul]
    exact (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _).trans room
  have inside : (s:ℤ)-t ∈ dirs N a b C (max s t) := by
    unfold dirs
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ray_dir big ha hb hd hn r⟩
  apply mem_biUnion.mpr
  refine ⟨max s t, mem_Icc.mpr ⟨hh,hC⟩, ?_⟩
  refine mem_product.mpr ⟨mem_singleton_self _, mem_product.mpr
    ⟨inside, mem_filter.mpr ⟨order_mem rev dp bound, ?_⟩⟩⟩
  intro he
  have := parity r he
  cases rev <;> simp [encode,order] <;> omega

private theorem discrete {N a b C : ℕ} (big : 20000 ≤ N)
    (ha : a ≤ N/2) (hb : b ≤ N/2) (hd : 2*(a+b) ≤ N+40) (hn : 8*C<N) :
    J N a b C ≤ ∑ h ∈ Icc 2 C, (dirs N a b C h).card * (panel (C/h) h).card := by
  classical
  choose! rev s t d u v cert using represent ha hb hn
  let code := fun z => encode (rev z) (s z) (t z) (d z) (u z) (v z)
  calc
    _ ≤ ((Icc 2 C).biUnion (table N a b C)).card := by
      apply card_le_card_of_injOn code
      · intro z hz
        exact in_table (rev z) big ha hb hd hn (cert z hz).1
      · intro z hz z' hz' eq
        exact (cert z hz).2.trans
          ((unambiguous (cert z hz).1 (cert z' hz').1 eq).trans (cert z' hz').2.symm)
    _ ≤ ∑ h ∈ Icc 2 C, (table N a b C h).card := card_biUnion_le
    _ = _ := by simp only [table,card_product,card_singleton,one_mul]

private noncomputable def rate (h : ℕ) : ℝ := if h%2=0 then 1/2 else 1

private theorem panel_size (M h : ℕ) :
    ((panel M h).card:ℝ) ≤ rate h * ((M:ℝ)*(M+1)) := by
  unfold rate
  split
  next e =>
    have bd : 2*((panel M h).card:ℝ) ≤ (M:ℝ)*(M+1) := by
      exact_mod_cast half_panel M h e
    linarith only [bd]
  next =>
    have sub : panel M h ⊆ (range (M+1)).offDiag := filter_subset _ _
    have q := card_le_card sub
    rw [offDiag_card,card_range,Nat.add_mul M 1,Nat.one_mul,Nat.add_sub_cancel] at q
    rw [one_mul]
    exact_mod_cast q

private noncomputable def cost (C h : ℕ) : ℝ :=
  3/8*(C:ℝ)^2*(1/(h:ℝ)) + 3/8*C +
    ((C:ℝ)^2*(1/(h:ℝ))^2 + C*(1/(h:ℝ)))

private theorem cost_one (N a b C h : ℕ) (hn : 8*C<N) (hh : 0 < h) :
    (((dirs N a b C h).card * (panel (C/h) h).card:ℕ):ℝ) ≤
      rate h * cost C h := by
  have hs : 0 < (h:ℝ) := by exact_mod_cast hh
  have rp : 0 ≤ rate h := by unfold rate; split <;> norm_num
  have cm : ((C/h:ℕ):ℝ) ≤ (C:ℝ)/h := by
    rw [le_div_iff₀ hs]
    exact_mod_cast Nat.div_mul_le_self C h
  rw [Nat.cast_mul]
  calc
    _ ≤ (3/8*(h:ℝ)+1)*(rate h * (((C/h:ℕ):ℝ)*(((C/h:ℕ):ℝ)+1))) :=
      mul_le_mul (num_dir _ _ _ _ _ hn) (panel_size _ _) (by positivity) (by positivity)
    _ ≤ (3/8*(h:ℝ)+1)*(rate h * (((C:ℝ)/h)*((C:ℝ)/h+1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul cm (by linarith only [cm]) (by positivity) (by positivity)) rp)
          (by positivity)
    _ = rate h * cost C h := by
      unfold cost
      field_simp

/- The rate for even heights is half the rate for odd heights. Pair each
   even height with the next odd one, carrying forward any unpaired saving. -/
private theorem weighted {K : ℕ} (hk : 1 ≤ K) (g : ℕ → ℝ)
    (nonneg : ∀ h, 0 ≤ g h) (decr : ∀ h, 1 ≤ h → g (h+1) ≤ g h) :
    (∑ h ∈ Icc 2 K, rate h * g h) ≤ 3/4 * ∑ h ∈ Icc 2 K, g h := by
  have aux : (∑ h ∈ Icc 2 K, rate h * g h) +
        (if K%2 = 0 then g K / 4 else 0) ≤ 3/4 * ∑ h ∈ Icc 2 K, g h := by
    induction K, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have step : 2 ≤ k+1 := by omega
      rw [sum_Icc_succ_top step,sum_Icc_succ_top step]
      by_cases e : k%2 = 0
      · have h : (k+1)%2 ≠ 0 := by omega
        rw [if_pos e] at ih
        rw [if_neg h,rate,if_neg h]
        linarith only [ih,decr k hk]
      · have h : (k+1)%2 = 0 := by omega
        rw [if_neg e] at ih
        rw [if_pos h,rate,if_pos h]
        linarith only [ih]
  refine le_trans (le_add_of_nonneg_right ?_) aux
  split
  · exact div_nonneg (nonneg _) (by norm_num)
  · exact le_rfl

private theorem dec_cost (C h : ℕ) (hh : 1 ≤ h) : cost C (h+1) ≤ cost C h := by
  have hp : 0 < (h:ℝ) := by exact_mod_cast hh
  have mono : 1/((h+1:ℕ):ℝ) ≤ 1/(h:ℝ) := by
    exact one_div_le_one_div_of_le hp (by push_cast; linarith)
  unfold cost
  gcongr

private theorem squares {C : ℕ} (hc : 2 ≤ C) :
    (∑ h ∈ Icc 2 C, (1/(h:ℝ))^2) ≤ 2/3 := by
  let f (h : ℕ) := -2 / (2*(h:ℝ)-1)
  calc
    _ ≤ ∑ h ∈ Icc 2 C, (f (h+1) - f h) := by
      apply sum_le_sum
      intro h hh
      have hp : 2 ≤ (h:ℝ) := by exact_mod_cast (mem_Icc.mp hh).1
      have hp' : 0 < 2*(h:ℝ)-1 := by linarith
      have hp'' : 0 < (h:ℝ) := by linarith
      unfold f
      push_cast
      rw [show 2*((h:ℝ)+1)-1 = 2*(h:ℝ)+1 by ring]
      have hp''' : 0 < 2*(h:ℝ)+1 := by linarith
      rw [div_sub_div _ _ (ne_of_gt hp''') (ne_of_gt hp'), div_pow,
        div_le_div_iff₀ (by positivity) (mul_pos hp''' hp')]
      nlinarith
    _ ≤ 2/3 := by
      rw [sum_Icc_sub hc]
      have hp : 2 ≤ (C:ℝ) := by exact_mod_cast hc
      have aux : f (C+1) ≤ 0 := by
        unfold f; push_cast
        exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)
      have q : f 2 = -(2/3) := by norm_num [f]
      linarith only [aux,q]

private theorem cost_sum {C : ℕ} (hc : 2 ≤ C) :
    (∑ h ∈ Icc 2 C, cost C h) ≤
      3/8*(C:ℝ)^2*(∑ h ∈ Icc 1 C, 1/(h:ℝ)) +
      ((C:ℝ)^2*(2/3) + C*(∑ h ∈ Icc 1 C, 1/(h:ℝ))) := by
  have inc : Icc 2 C ⊆ Icc 1 C := by
    intro h hh
    obtain ⟨l,r⟩ := mem_Icc.mp hh
    exact mem_Icc.mpr ⟨by omega,r⟩
  have sub : (∑ h ∈ Icc 2 C, 1/(h:ℝ)) ≤ (∑ h ∈ Icc 1 C, 1/(h:ℝ)) :=
    sum_le_sum_of_subset_of_nonneg inc fun _ _ _ => by positivity
  unfold cost
  rw [sum_add_distrib]
  refine add_le_add (sum_heights (3/8) (by norm_num) (by omega)) ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (squares hc) (by positivity))
    (mul_le_mul_of_nonneg_left sub (by positivity))

/-- A sharper collision estimate on the largest triangle. -/
theorem sharpTop {N a b C : ℕ} (big : 20000 ≤ N)
    (ha : a ≤ N/2) (hb : b ≤ N/2) (hd : 2*(a+b) ≤ N+40)
    (hn : 8*C<N) (full : N ≤ 8*C+8)
    (harm : (∑ h ∈ Icc 1 C, 1/(h:ℝ)) ≤ 43/5*(N:ℝ)/20000) :
    (J N a b C : ℝ) ≤ 3*(N:ℝ)/20000 * (C:ℝ)^2 := by
  have hc : 2 ≤ C := by omega
  have disc : (J N a b C : ℝ) ≤
      ((∑ h ∈ Icc 2 C, (dirs N a b C h).card * (panel (C/h) h).card : ℕ) : ℝ) :=
    Nat.cast_le.mpr (discrete big ha hb hd hn)
  rw [Nat.cast_sum] at disc
  have paid : (J N a b C : ℝ) ≤ ∑ h ∈ Icc 2 C, rate h * cost C h := by
    refine disc.trans (sum_le_sum fun h hh => cost_one N a b C h hn ?_)
    exact (show 0 < 2 by decide).trans_le (mem_Icc.mp hh).1
  have bound := paid.trans ((weighted (by omega : 1 ≤ C) (cost C)
    (fun h => by unfold cost; positivity) (dec_cost C)).trans
    (mul_le_mul_of_nonneg_left (cost_sum hc) (show (0:ℝ) ≤ 3/4 by norm_num)))
  have hr : 20000 ≤ (N:ℝ) := by exact_mod_cast big
  have cr : 100 ≤ (C:ℝ) := by exact_mod_cast (show 100 ≤ C by omega)
  have p := mul_le_mul_of_nonneg_right hr (sq_nonneg (C:ℝ))
  have q := mul_le_mul_of_nonneg_right harm (sq_nonneg (C:ℝ))
  have s := mul_le_mul_of_nonneg_right harm (show 0 ≤ (C:ℝ) by positivity)
  have r := mul_le_mul_of_nonneg_right cr (show 0 ≤ (C:ℝ)*N by positivity)
  linarith only [bound,p,q,s,r,show 0 ≤ (C:ℝ)^2*N by positivity]

end NewCircle20.Sharp

namespace NewCircle20
open Finset

noncomputable section

private def partialH (n : ℕ) : ℝ := ∑ h ∈ Icc 1 n, 1 / (h : ℝ)

private theorem partialH_step (n : ℕ) :
    partialH (n+1) = partialH n + 1 / ((n : ℝ)+1) := by
  unfold partialH
  rw [sum_Icc_succ_top (by omega),Nat.cast_add,Nat.cast_one]

private theorem chord_step (a b x : ℝ) (pos : 0 < x) (lo : a ≤ x) (hi : x ≤ b) :
    a*b*(1/x) ≤ a+b-x := by
  rw [← mul_div_assoc,mul_one,div_le_iff₀ pos]
  nlinarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]

-- Sum the chord of the reciprocal function, retaining the endpoint correction.
private theorem chord_sum (a b : ℕ) (ab : a ≤ b) :
    2*(a : ℝ)*b*(partialH b-partialH a) ≤
      ((b : ℝ)-a)*((a : ℝ)+b-1) := by
  have steps (n : ℕ) (an : a ≤ n) : n ≤ b →
      2*(a : ℝ)*b*(partialH n-partialH a) ≤
        ((n : ℝ)-a)*((a : ℝ)+2*b-n-1) := by
    induction n, an using Nat.le_induction with
    | base =>
      intro _
      simp
    | succ n an ih =>
      intro nb
      have prev := ih (by omega)
      have lo : (a : ℝ) ≤ (n : ℝ)+1 := by exact_mod_cast (show a ≤ n+1 by omega)
      have hi : (n : ℝ)+1 ≤ (b : ℝ) := by exact_mod_cast nb
      have pos : (0 : ℝ) < (n : ℝ)+1 := by exact_mod_cast (Nat.succ_pos n)
      have term := chord_step _ _ _ pos lo hi
      rw [partialH_step,Nat.cast_add,Nat.cast_one]
      calc
        _ = 2*(a : ℝ)*b*(partialH n-partialH a) +
              2*((a : ℝ)*b*(1/((n : ℝ)+1))) := by ring
        _ ≤ ((n : ℝ)-a)*((a : ℝ)+2*b-n-1) +
              2*((a : ℝ)+b-((n : ℝ)+1)) :=
          add_le_add prev (mul_le_mul_of_nonneg_left term (by norm_num))
        _ = _ := by ring
  have h := steps b ab le_rfl
  rw [show (a : ℝ)+2*b-b-1 = (a : ℝ)+b-1 by ring] at h
  exact h

private def corrected (n : ℕ) : ℝ := partialH n - 1 / (2*(n : ℝ))

private theorem trapezoid (a b : ℕ) (ha : 0 < a) (ab : a ≤ b) :
    corrected b - corrected a ≤
      ((b : ℝ)-a)*(1/(a : ℝ)+1/(b : ℝ))/2 := by
  have pa : (0 : ℝ) < a := by exact_mod_cast ha
  have pb : (0 : ℝ) < b := by exact_mod_cast (lt_of_lt_of_le ha ab)
  have pos : (0 : ℝ) < 2*a*b := mul_pos (mul_pos (by norm_num) pa) pb
  have h : partialH b - partialH a ≤ ((b : ℝ)-a)*((a : ℝ)+b-1)/(2*a*b) := by
    rw [le_div_iff₀ pos,mul_comm]
    exact chord_sum a b ab
  unfold corrected
  calc
    _ = (partialH b-partialH a) + (1/(2*(a : ℝ))-1/(2*(b : ℝ))) := by ring
    _ ≤ ((b : ℝ)-a)*((a : ℝ)+b-1)/(2*a*b) + (1/(2*(a : ℝ))-1/(2*(b : ℝ))) :=
      add_le_add h le_rfl
    _ = _ := by
      field_simp
      ring

private theorem segment (j t : ℕ) (hj : 0 < j) (ht : 0 < t) :
    corrected ((j+1)*t) - corrected (j*t) ≤
      (1/(j : ℝ) + 1/((j : ℝ)+1))/2 := by
  have pj : (0 : ℝ) < j := by exact_mod_cast hj
  have pt : (0 : ℝ) < t := by exact_mod_cast ht
  have pj' : (0 : ℝ) < (j : ℝ)+1 := by exact_mod_cast (Nat.succ_pos j)
  apply (trapezoid (j*t) ((j+1)*t) (Nat.mul_pos hj ht)
    (Nat.mul_le_mul_right t (Nat.le_succ j))).trans_eq
  push_cast
  field_simp
  ring

-- Eight equal pieces on each doubling interval.
private theorem octave (t : ℕ) (ht : 0 < t) :
    corrected (16*t) - corrected (8*t) ≤ 200107 / 288288 := by
  have h0 := segment 8 t (by decide) ht
  have h1 := segment 9 t (by decide) ht
  have h2 := segment 10 t (by decide) ht
  have h3 := segment 11 t (by decide) ht
  have h4 := segment 12 t (by decide) ht
  have h5 := segment 13 t (by decide) ht
  have h6 := segment 14 t (by decide) ht
  have h7 := segment 15 t (by decide) ht
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7
  linarith only [h0,h1,h2,h3,h4,h5,h6,h7]

private theorem initial : corrected 8 = 1487 / 560 := by
  have start : partialH 0 = 0 := by simp [partialH]
  have h0 := partialH_step 0
  have h1 := partialH_step 1
  have h2 := partialH_step 2
  have h3 := partialH_step 3
  have h4 := partialH_step 4
  have h5 := partialH_step 5
  have h6 := partialH_step 6
  have h7 := partialH_step 7
  unfold corrected
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  linarith only [start,h0,h1,h2,h3,h4,h5,h6,h7]

private theorem dyadic (k : ℕ) :
    corrected (8 * 2^k) ≤ 1487 / 560 + (k : ℝ) * (200107 / 288288) := by
  induction k with
  | zero => simp [initial]
  | succ k ih =>
    have step := octave (2^k) (Nat.two_pow_pos k)
    rw [pow_succ,show 8 * (2^k * 2) = 16 * 2^k by ring,Nat.cast_succ]
    linarith only [step,ih]

-- The increments decrease, so the line of slope 1/k supports H on
-- both sides of its value at k.
private theorem tangent (n k : ℕ) (hk : 0 < k) :
    partialH n - (n : ℝ)*(1/(k : ℝ)) ≤
      partialH k - (k : ℝ)*(1/(k : ℝ)) := by
  rcases le_total n k with small | large
  · have climb (m : ℕ) (nm : n ≤ m) : m ≤ k →
        partialH n - (n : ℝ)*(1/(k : ℝ)) ≤ partialH m - (m : ℝ)*(1/(k : ℝ)) := by
      induction m, nm using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ m nm ih =>
        intro top
        have prev := ih (by omega)
        have lo : (0 : ℝ) < (m : ℝ)+1 := by exact_mod_cast (Nat.succ_pos m)
        have hi : (m : ℝ)+1 ≤ (k : ℝ) := by exact_mod_cast top
        have step := one_div_le_one_div_of_le lo hi
        rw [partialH_step,Nat.cast_succ]
        linarith only [prev,step]
    exact climb k small le_rfl
  · induction n, large using Nat.le_induction with
    | base => exact le_rfl
    | succ n large ih =>
      have low : (k : ℝ) ≤ (n : ℝ)+1 := by
        exact_mod_cast (show k ≤ n+1 by omega)
      have pos : (0 : ℝ) < k := by exact_mod_cast hk
      have step := one_div_le_one_div_of_le pos low
      rw [partialH_step,Nat.cast_succ]
      linarith only [ih,step]

theorem harmonic_cap {N C : ℕ} (big : 20000 ≤ N) (clip : 8*C < N) :
    (∑ h ∈ Icc 1 C, 1/(h:ℝ)) ≤ 43/5*(N:ℝ)/20000 := by
  change partialH C ≤ _
  have large : (20000 : ℝ) ≤ N := by exact_mod_cast big
  have lt : 8 * (C : ℝ) < N := by exact_mod_cast clip
  have endpoint := dyadic 8
  have line := tangent C 2048 (by decide)
  unfold corrected at endpoint
  norm_num at endpoint line
  linarith only [large,lt,line,endpoint]

-- Only the harmonic tail from 32 to 300 is relevant to the middle range.
-- Three doublings and the supporting line at 256 bound it directly.
private theorem tail_sum {C : ℕ} (lo : 32 ≤ C) (hi : C ≤ 300) :
    (∑ h ∈ Icc 32 C, 1/(h:ℝ)) ≤ 5/2 := by
  have index : Icc 1 C = Icc 1 31 ∪ Icc 32 C := by
    ext i
    simp only [mem_Icc,mem_union]
    omega
  have dis : Disjoint (Icc 1 31 : Finset ℕ) (Icc 32 C) := by
    refine disjoint_left.mpr ?_
    intro i h₁ h₂
    rw [mem_Icc] at h₁ h₂
    omega
  have splitH : partialH C = partialH 31 + ∑ h ∈ Icc 32 C, 1/(h:ℝ) := by
    unfold partialH
    rw [index,sum_union dis]
  have step := partialH_step 31
  have d₁ := octave 4 (by decide)
  have d₂ := octave 8 (by decide)
  have d₃ := octave 16 (by decide)
  have line := tangent C 256 (by decide)
  have cap : (C:ℝ) ≤ 300 := by exact_mod_cast hi
  unfold corrected at d₁ d₂ d₃
  norm_num at step d₁ d₂ d₃ line
  linarith only [splitH,step,d₁,d₂,d₃,line,cap]


private theorem tail_heights (D : ℝ) (D0 : 0 ≤ D) {C : ℕ} (lo : 32 ≤ C) (hi : C ≤ 300) :
    (∑ h ∈ Icc 32 C, (D*(C : ℝ)^2*(1/(h : ℝ)) + D*C)) ≤
      D*(C : ℝ)^2 * (7/2) := by
  have count : ((Icc 32 C).card : ℝ) ≤ C := by
    exact_mod_cast (show (Icc 32 C).card ≤ C by rw [Nat.card_Icc]; omega)
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
  have tail := mul_le_mul_of_nonneg_left (tail_sum lo hi) (show 0 ≤ D*(C:ℝ)^2 by positivity)
  have linear := mul_le_mul_of_nonneg_right count (show 0 ≤ D*C by positivity)
  linarith only [tail,linear]

/-- At small height both possible contributions to the slope width vanish.
The remaining heights cost at most 5/2 in the harmonic sum, plus one
for rounding the number of bins. -/
theorem midJ {N a b C : ℕ} (big : 20000 ≤ N) (ha : a ≤ N/2) (hb : b ≤ N/2)
    (lo : 32 ≤ C) (hi : C ≤ 300) (depth : a+b ≤ 300) :
    (J N a b C : ℝ) ≤ ((a:ℝ)+b+2*C)/N * (C:ℝ)^2 * (7/2) := by
  have pos : 0 < N := by omega
  have disc : J N a b C ≤ ∑ h ∈ Icc 32 C, width N a b C h * (C/h * (C/h+1)) := by
    apply (circle_discrete ha hb (show 8*C < N by omega)).trans_eq
    symm
    apply sum_subset
    · intro h hh
      rw [mem_Icc] at hh ⊢
      omega
    · intro h hh out
      rw [mem_Icc] at hh out
      have small : h ≤ 31 := by omega
      have h₁ : (a+C)*h < N :=
        lt_of_le_of_lt (Nat.mul_le_mul (show a+C ≤ 600 by omega) small) (by omega)
      have h₂ : (b+C)*h < N :=
        lt_of_le_of_lt (Nat.mul_le_mul (show b+C ≤ 600 by omega) small) (by omega)
      rw [width,Nat.div_eq_of_lt h₁,Nat.div_eq_of_lt h₂,zero_add,zero_mul]
  have realDisc : (J N a b C : ℝ) ≤
      ((∑ h ∈ Icc 32 C, width N a b C h * (C/h * (C/h+1)) : ℕ) : ℝ) :=
    Nat.cast_le.mpr disc
  rw [Nat.cast_sum] at realDisc
  refine realDisc.trans (le_trans ?_ (tail_heights _ (by positivity) lo hi))
  apply sum_le_sum
  intro h hh
  exact bound_height pos (lt_of_lt_of_le (by decide : 0 < 32) (mem_Icc.mp hh).1)

end
end NewCircle20
namespace NewCircle20
open Finset

/-- In a single fibre, the diagonal and coordinate exchange together
account for at most two ordered pairs per point. -/
private theorem one_fiber (N a b C : ℕ) (c : ℤ) :
    let F := (pts N a b C).filter (fun p => norm N a b p = c)
    F.card^2 ≤ 2*F.card + ((pairs N a b C).filter (fun z => norm N a b z.1 = c)).card := by
  let F := (pts N a b C).filter (fun p => norm N a b p = c)
  let D := F.image (fun p => (p,p))
  let S := (F ×ˢ F).filter (fun z =>
    (N : ℤ) - a - z.1.1 = (N : ℤ) - b - z.2.2 ∧
    (N : ℤ) - b - z.1.2 = (N : ℤ) - a - z.2.1)
  let T := (pairs N a b C).filter (fun z => norm N a b z.1 = c)
  have diag : D.card ≤ F.card := card_image_le
  have swap : S.card ≤ F.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      exact (mem_product.mp (mem_filter.mp hp).1).1
    · rintro ⟨p,q⟩ hp ⟨u,v⟩ hu eq
      change p = u at eq
      subst u
      have h1 := (mem_filter.mp hp).2
      have h2 := (mem_filter.mp hu).2
      simp only at h1 h2
      have : q = v := Prod.ext (by omega) (by omega)
      rw [this]
  have sub : F ×ˢ F ⊆ D ∪ S ∪ T := by
    rintro ⟨p,q⟩ h
    obtain ⟨hp,hq⟩ := mem_product.mp h
    by_cases e : p = q
    · subst q
      exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hp))
    by_cases t : (N : ℤ)-a-p.1 = (N : ℤ)-b-q.2 ∧ (N : ℤ)-b-p.2 = (N : ℤ)-a-q.1
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,t⟩))
    obtain ⟨ip,ep⟩ := mem_filter.mp hp
    obtain ⟨iq,eq⟩ := mem_filter.mp hq
    exact mem_union_right _ (mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ip,iq⟩,e,ep.trans eq.symm,t⟩,ep⟩)
  have cards := (card_le_card sub).trans (card_union_le _ _)
  rw [card_product] at cards
  change F.card^2 ≤ 2*F.card + T.card
  rw [pow_two]
  have ud := card_union_le D S
  omega

/-- Count hits to old colours. Completing the square bounds their number
by a weighted combination of the colour count and collisions. -/
theorem occurrences (N a b C : ℕ) (old : Finset ℤ) (L : ℝ) :
    2*L*(((pts N a b C).filter (fun p => norm N a b p ∈ old)).card : ℝ)
      ≤ (L+1)^2*(old.card:ℝ) + (J N a b C:ℝ) := by
  let m (c : ℤ) := ((pts N a b C).filter (fun p => norm N a b p = c)).card
  let j (c : ℤ) := ((pairs N a b C).filter (fun z => norm N a b z.1 = c)).card
  have each (c : ℤ) (_ : c ∈ old) :
      2*L*(m c:ℝ) ≤ (L+1)^2+(j c:ℝ) := by
    have e : m c ^ 2 ≤ 2*m c+j c := one_fiber N a b C c
    have z : (m c:ℝ)^2 ≤ 2*(m c:ℝ)+(j c:ℝ) := by exact_mod_cast e
    nlinarith only [z,sq_nonneg ((m c:ℝ)-L-1)]
  have one : ∑ c ∈ old, m c =
      ((pts N a b C).filter (fun p => norm N a b p ∈ old)).card :=
    sum_card_fiberwise_eq_card_filter _ _ (norm N a b)
  have two : ∑ c ∈ old, j c ≤ J N a b C := by
    dsimp only [j,J]
    rw [sum_card_fiberwise_eq_card_filter (pairs N a b C) old (fun z => norm N a b z.1)]
    exact card_filter_le _ _
  have msum : (∑ c ∈ old, (m c:ℝ)) =
      (((pts N a b C).filter (fun p => norm N a b p ∈ old)).card:ℝ) := by exact_mod_cast one
  have jsum : (∑ c ∈ old, (j c:ℝ)) ≤ (J N a b C : ℝ) := by exact_mod_cast two
  have out := sum_le_sum each
  rw [← mul_sum,msum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm (old.card:ℝ)] at out
  exact out.trans (by linarith only [jsum])

end NewCircle20

namespace NewCircle20
theorem near_num {u : ℝ} (hu : 180 ≤ u) :
    4 * ((18*u+9) * 2) + 13 * (19 * u / 20 + 1) < (19 * u / 20)^2 := by
  nlinarith only [hu, sq_nonneg (u - 180)]

theorem mid_num {u : ℝ} (hu : 200 ≤ u) :
    4 * ((u/135+1)^2*(18*u+9)+(21*u/2)*(977*u/1000)^2/20000) +
      2*(u/135)*13*(977*u/1000+1) < 2*(u/135)*(977*u/1000)^2 := by
  nlinarith only [hu, sq_nonneg (u - 200),
    mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (u - 200))]

theorem higher_num {u : ℝ} (hu : 300 ≤ u) :
    4 * ((u/110+1)^2*(18*u+9)+(129*u/5)*(97*u/100)^2/20000) +
      2*(u/110)*13*(97*u/100+1) < 2*(u/110)*(97*u/100)^2 := by
  nlinarith only [hu, sq_nonneg (u - 300),
    mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (u - 300))]

theorem further_num {u : ℝ} (hu : 400 ≤ u) :
    4 * ((u/110+1)^2*(18*u+9)+(129*u/5)*(37*u/40)^2/20000) +
      2*(u/110)*13*(37*u/40+1) < 2*(u/110)*(37*u/40)^2 := by
  nlinarith only [hu, sq_nonneg (u - 400),
    mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (u - 400))]

theorem far_num {u : ℝ} (hu : 1000 ≤ u) :
    4 * ((u/150+1)^2*(18*u+9)+(129*u/5)*(3*u/4)^2/20000) +
      2*(u/150)*13*(3*u/4+1) < 2*(u/150)*(3*u/4)^2 := by
  nlinarith only [hu, sq_nonneg (u - 1000),
    mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (u - 1000))]

theorem top_num {u : ℝ} (hu : 20000 ≤ u) :
    4 * ((u/1500+1)^2*(27*u/5+18)+(3*u)*(u/8)^2/20000) +
      2*(u/1500)*13*(u/8+1) < 2*(u/1500)*(u/8)^2 := by
  nlinarith only [hu, sq_nonneg (u - 20000),
    mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (u - 20000))]

end NewCircle20
noncomputable section
namespace NewCircle20
open Finset H2CornerCells H2CornerAnchors H2RankedCorners

variable {N : ℕ}

/-- Every allowed cell has its original triangular offset as a unique
preimage, independently of which symmetric side the anchors are on. -/
private theorem inject_cells (σ : Equiv.Perm (Fin (N+1))) (left : Bool)
    (h : ℕ) (i : Fin (N+1)) (old : Finset ℤ) :
    ((cells σ left h).filter (fun p => H2Bridge.view σ p i ∈ old)).card ≤
      ((pts N i.val (columnDepth left (σ i)) (h-1)).filter
        (fun p => norm N i.val (columnDepth left (σ i)) p ∈ old)).card := by
  let off : Fin (N+1) × Fin (N+1) → Point :=
    fun p => (p.1.rev.val, (H2CornerCells.flip left (σ p.2)).val)
  have inv (j : Fin (N+1)) : H2CornerCells.flip left (H2CornerCells.flip left j) = j := by
    cases left <;> simp [H2CornerCells.flip]
  apply card_le_card_of_injOn off
  · intro p hp
    obtain ⟨hc,mem⟩ := mem_filter.mp hp
    obtain ⟨d,hd,rfl⟩ := mem_image.mp (mem_filter.mp hc).1
    have dd : off (toRows σ left d) = (d.1.val,d.2.val) := by
      simp only [off,toRows,Fin.rev_rev,Equiv.apply_symm_apply,inv]
    rw [dd]
    apply mem_filter.mpr
    refine ⟨?_,?_⟩
    · have z : d.1.val + d.2.val < h := (mem_filter.mp hd).2
      simp only [pts,mem_filter,mem_product,mem_range]
      omega
    · rw [view_offsets] at mem
      exact mem
  · intro p _ q _ eq
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    have x : p.1.rev = q.1.rev := Fin.ext a
    have y : H2CornerCells.flip left (σ p.2) = H2CornerCells.flip left (σ q.2) := Fin.ext b
    have z := congrArg (H2CornerCells.flip left) y
    rw [inv,inv] at z
    exact Prod.ext (by simpa only [Fin.rev_rev] using congrArg Fin.rev x) (σ.injective z)

private theorem count_bound {a b C : ℕ} (big : 20000 ≤ N)
    (ha : a ≤ N/2) (hb : b ≤ N/2) (pos : 1 ≤ C) (clip : 8*C<N)
    {s K : ℝ} (sc : (C:ℝ) < s) (width : (43/5)*((a:ℝ)+b+2*s) ≤ K) :
    (J N a b C:ℝ) ≤ K*s^2/20000 := by
  have np : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have cp := Nat.cast_nonneg (α := ℝ) C
  have ge : 0 ≤ K := by
    linarith [Nat.cast_nonneg (α := ℝ) a,Nat.cast_nonneg (α := ℝ) b]
  calc
    _ ≤ ((a:ℝ)+b+2*C)/N * (C:ℝ)^2 * ((43/5)*(N:ℝ)/20000) :=
      (circle_bound ha hb pos clip).trans
        (mul_le_mul_of_nonneg_left (harmonic_cap big clip) (by positivity))
    _ = ((43/5)*((a:ℝ)+b+2*C))*(C:ℝ)^2/20000 := by field_simp
    _ ≤ K*s^2/20000 := by
      have e : (43/5)*((a:ℝ)+b+2*C) ≤ K := by linarith
      gcongr


private theorem six_from_hits (σ : Equiv.Perm (Fin (N+1)))
    (hs : FixedFreePairing20 σ) (left : Bool)
    (A : Finset (Fin (N+1))) (six : A.card = 6)
    (anchors : ∀ i ∈ A, i < i.rev ∧ anchorSide left (σ i))
    (t : ℤ) {h : ℕ} {s : ℝ} (fits : 2*h ≤ N+1)
    (pos : 0 ≤ s) (lo : s ≤ (h:ℝ)) (hi : (h:ℝ) ≤ s+1)
    (height : ∀ i ∈ A, cornerCost σ left i + 2*(N:ℤ)*(h-1:ℕ) < 4*t)
    (budget : ∀ i ∈ A,
      4*(((cells σ left h).filter (fun p => H2Bridge.view σ p i ∈ highColors σ t)).card:ℝ)
        + 13*(s+1) < s^2) : H2Bridge.certificate σ := by
  let hits (i : Fin (N+1)) :=
    ((cells σ left h).filter (fun p => H2Bridge.view σ p i ∈ highColors σ t)).card
  obtain ⟨i,hiA,cap⟩ := exists_max_image A hits
    (card_pos.mp (show 0 < A.card by omega))
  apply high_certificate σ hs left h fits A anchors t (hits i) height cap (by omega)
  rw [six]

  change 6*hits i + 15*h + 3*(2*h) < 3*(h+1).choose 2
  have sale : 4*(hits i:ℝ) + 13*(s+1) < s^2 := budget i hiA
  have sq : s^2 ≤ (h:ℝ)^2 := by gcongr
  have z : 4*(hits i:ℝ) + 13*h < (h:ℝ)^2 := by linarith only [sale,hi,sq]
  have q : 4*hits i + 13*h < h^2 := by exact_mod_cast z
  have eq := H2CornerCells.twice_triangle h
  nlinarith only [q,eq]

private theorem mass_certificate (σ : Equiv.Perm (Fin (N+1)))
    (hs : FixedFreePairing20 σ)
    (left : Bool) (A : Finset (Fin (N+1))) (six : A.card = 6)
    (anchors : ∀ i ∈ A, i < i.rev ∧ anchorSide left (σ i)) (t : ℤ)
    (s K M L : ℝ) (sp : 1 < s) (ss : 8*s ≤ N) (lp : 0 < L)
    (height : ∀ i ∈ A, ∀ h : ℕ, ((h-1:ℕ):ℝ) < s →
      cornerCost σ left i + 2*(N:ℤ)*(h-1:ℕ) < 4*t)
    (count : ∀ i ∈ A, ∀ C : ℕ, 1 ≤ C → (C:ℝ) < s → s ≤ (C:ℝ)+1 →
      (J N i.val (columnDepth left (σ i)) C:ℝ) ≤ K*s^2/20000)
    (old : ((highColors σ t).card:ℝ) ≤ M)
    (budget : 4*((L+1)^2*M+K*s^2/20000)+2*L*13*(s+1)<2*L*s^2) :
    H2Bridge.certificate σ := by
  obtain ⟨h,lo,strict,hi⟩ := ceil_between (show 0<s by linarith) (K:=N) (by linarith)
  have clip : 8*(h-1) < N := by exact_mod_cast (show 8*((h-1:ℕ):ℝ)<N by linarith)
  have two : 1 < h := by exact_mod_cast (show 1 < (h:ℝ) by linarith)
  refine six_from_hits σ hs left A six anchors t (by omega) (by linarith) lo hi
    (fun i hi => height i hi h strict) ?_
  intro i hiA
  let b := (columnDepth left (σ i))
  let prev := highColors σ t
  have cnext : s ≤ ((h-1:ℕ):ℝ)+1 := by
    have v : (h:ℝ) ≤ ((h-1:ℕ):ℝ)+1 := by exact_mod_cast (show h ≤ h-1+1 by omega)
    exact lo.trans v
  have cm := count i hiA (h-1) (by omega) strict cnext
  have bill := occurrences N i.val b (h-1) prev L
  have inc : (((cells σ left h).filter (fun p => H2Bridge.view σ p i ∈ prev)).card:ℝ) ≤
      (((pts N i.val b (h-1)).filter (fun p => norm N i.val b p ∈ prev)).card:ℝ) :=
    Nat.cast_le.mpr (inject_cells σ left h i prev)
  have taxed := (mul_le_mul_of_nonneg_left inc (show 0 ≤ 2*L by linarith)).trans bill
  have adj : (L+1)^2*(prev.card:ℝ) ≤ (L+1)^2*M :=
    mul_le_mul_of_nonneg_left old (sq_nonneg _)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*L by linarith)
  nlinarith only [taxed,adj,cm,budget]


private theorem short_radius (σ : Equiv.Perm (Fin (N+1)))
    (hs : FixedFreePairing20 σ) (big : 20000 ≤ N)
    (left : Bool) (A : Finset (Fin (N+1))) (six : A.card = 6)
    (anchors : ∀ i ∈ A, i < i.rev ∧ anchorSide left (σ i))
    (t : ℤ) {u : ℝ} (hu : 180 ≤ u) (uu : u ≤ 200)
    (eq : (t:ℝ) = u*(N-u)) (old : ((highColors σ t).card:ℝ) ≤ 18*u+9)
    (members : ∀ i ∈ A, i < i.rev ∧ weight σ i ≤ t)
    (depth : ∀ i ∈ A, (i:ℝ)+columnDepth left (σ i) ≤ u) :
    H2Bridge.certificate σ := by
  have bn : (20000:ℝ) ≤ N := by exact_mod_cast big
  let s := 19*u/20
  have sp : 0 < s := by dsimp [s]; linarith
  have sh : s ≤ 190 := by dsimp [s]; linarith
  obtain ⟨h,lo,strict,hi⟩ := ceil_between sp (K:=N) (by linarith)
  have fits : 2*h ≤ N+1 := by exact_mod_cast (show 2*(h:ℝ) ≤ (N:ℝ)+1 by linarith)
  have scale : (N:ℝ)*s ≤ N*u-3*u^2/2 := by
    dsimp only [s]
    nlinarith only [mul_nonneg (show 0≤u by linarith) (show 0≤(N:ℝ)-30*u by linarith)]
  apply six_from_hits σ hs left A six anchors t fits sp.le lo hi
    (fun i hi => height_of_rank σ left i (by linarith) (members i hi).2 eq (depth i hi) scale strict)
  intro i hiA
  have dl : i.val + columnDepth left (σ i)+(h-1) ≤ 396 := by
    exact_mod_cast (show (i:ℝ) + columnDepth left (σ i)+((h-1:ℕ):ℝ) ≤ 396
      by linarith [depth i hiA])
  have per := H2SparseCorners.circle_two396 σ left i h
  have cap :
      ((cells σ left h).filter (fun p => H2Bridge.view σ p i ∈ highColors σ t)).card ≤
      (highColors σ t).card * 2 := by
    rw [← sum_card_fiberwise_eq_card_filter (cells σ left h) (highColors σ t)
      (fun p => H2Bridge.view σ p i)]
    exact (sum_le_sum (fun c _ => per c big dl)).trans (by simp)
  have cr : (((cells σ left h).filter (fun p => H2Bridge.view σ p i ∈ highColors σ t)).card:ℝ)
      ≤ ((highColors σ t).card:ℝ)*2 := by exact_mod_cast cap
  dsimp only [s]
  linarith only [cr,old,near_num hu]

private theorem high_depth (σ : Equiv.Perm (Fin (N+1))) (left : Bool)
    (i : Fin (N+1)) (up : i < i.rev) (side : anchorSide left (σ i)) :
    cornerCost σ left i ≤ 3*weight σ i := by
  obtain ⟨bx,by'⟩ := coordinate_bounds left i (σ i) up side
  have bx' : 2*(i:ℤ) ≤ N := by exact_mod_cast bx
  have by'' : 2*(columnDepth left (σ i):ℤ) ≤ N := by exact_mod_cast by'
  have nonx := mul_nonneg (Int.natCast_nonneg i.val) (sub_nonneg.mpr bx')
  have nony := mul_nonneg (Int.natCast_nonneg (columnDepth left (σ i))) (sub_nonneg.mpr by'')
  have eq := cornerCost_weight σ left i
  have height := eq
  unfold cornerCost at eq
  nlinarith only [eq,height,nonx,nony]

private theorem top (σ : Equiv.Perm (Fin (N+1)))
    (hs : FixedFreePairing20 σ) (big : 20000 ≤ N)
    (left : Bool) (A : Finset (Fin (N+1))) (six : A.card = 6)
    (anchors : ∀ i ∈ A, i < i.rev ∧ anchorSide left (σ i))
    (t : ℤ) (members : ∀ i ∈ A, i < i.rev ∧ weight σ i ≤ t)
    (rare : 5*(highColors σ t).card ≤ 27*N+90) (cap : 4*t ≤ (N:ℤ)^2+40*N)
    (height : ∀ i ∈ A, ∀ h : ℕ, ((h-1:ℕ):ℝ) < (N:ℝ)/8 →
      cornerCost σ left i + 2*(N:ℤ)*(h-1:ℕ) < 4*t) :
    H2Bridge.certificate σ := by
  have bn : (20000:ℝ) ≤ N := by exact_mod_cast big
  have old : ((highColors σ t).card:ℝ) ≤ 27*N/5+18 := by
    have r : 5*((highColors σ t).card:ℝ) ≤ 27*N+90 := by exact_mod_cast rare
    linarith only [r]
  refine mass_certificate σ hs left A six anchors t
    ((N:ℝ)/8) (3*N) (27*N/5+18) (N/1500)
    (by linarith) (by linarith) (by linarith) height ?_ old (top_num bn)
  intro i hi C _pos sc cs
  let b := columnDepth left (σ i)
  obtain ⟨ai,bi⟩ := coordinate_bounds left i (σ i) (anchors i hi).1 (anchors i hi).2
  have ai' : 2*i.val ≤ N := by exact_mod_cast ai
  have bi' : 2*b ≤ N := by exact_mod_cast bi
  have e := high_depth σ left i (anchors i hi).1 (anchors i hi).2
  rw [cornerCost_weight] at e
  have bound : 2*(N:ℤ)*(i+columnDepth left (σ i)) ≤ (N:ℤ)^2+40*N := by
    nlinarith only [e,cap,(members i hi).2]
  have hd : 2*(i.val+b) ≤ N+40 := by
    have q : 2*((i:ℤ)+b) ≤ N+40 := by
      apply le_of_mul_le_mul_left _ (show 0<(N:ℤ) by omega)
      change 2*(N:ℤ)*(i+b) ≤ _ at bound
      nlinarith only [bound]
    exact_mod_cast q
  have clip : 8*C < N := by exact_mod_cast (show 8*(C:ℝ) < N by linarith)
  have full : N ≤ 8*C+8 := by exact_mod_cast (show (N:ℝ) ≤ 8*C+8 by linarith)
  have cr := Sharp.sharpTop big (a:=i.val) (b:=b) (by omega) (by omega) hd clip full
    (harmonic_cap big clip)
  refine cr.trans ?_
  rw [div_mul_eq_mul_div]
  gcongr

private theorem first_moment {a b C : ℕ} (big : 20000 ≤ N)
    (lo : 32 ≤ C) (hi : C ≤ 300) {u s : ℝ} (um : u ≤ 300)
    (cap : (a:ℝ)+b ≤ u) (sc : (C:ℝ) < s) (su : s ≤ u) :
    (J N a b C:ℝ) ≤ (21*u/2)*s^2/20000 := by
  have depth : a+b ≤ 300 := by exact_mod_cast cap.trans um
  have np : (20000:ℝ) ≤ N := by exact_mod_cast big
  have sp := (Nat.cast_nonneg (α:=ℝ) C).trans sc.le
  have up := sp.trans su
  have cmp : ((a:ℝ)+b+2*C)*(7/2) ≤ 21*u/2 := by linarith only [cap,sc,su]
  calc
    _ ≤ ((a:ℝ)+b+2*C)/N*(C:ℝ)^2*(7/2) :=
      midJ big (by omega) (by omega) lo hi depth
    _ = (((a:ℝ)+b+2*C)*(7/2))*(C:ℝ)^2/N := by ring
    _ ≤ _ := by gcongr

private theorem radius {N t : ℝ} (np : 0 ≤ N) (tn : 0 ≤ t) (low : 4*t ≤ N^2) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ N/2 ∧ t=u*(N-u) := by
  let r := Real.sqrt (N^2-4*t)
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have eq : r^2=N^2-4*t := Real.sq_sqrt (by linarith)
  have upper : r≤ N := by
    by_contra! bad
    nlinarith only [mul_nonneg (sub_nonneg.mpr bad.le) (show 0 ≤ r+N by linarith),
       mul_pos (sub_pos.mpr bad) (show 0 < r+N by linarith),eq,tn]
  exact ⟨(N-r)/2,by linarith,by linarith,by nlinarith only [eq]⟩

theorem for_ranked (σ : Equiv.Perm (Fin (N+1))) (hs : FixedFreePairing20 σ) (big : 20000 ≤ N)
    (t : ℤ) (A : Finset (Fin (N+1)))
    (six : A.card = 6) (cap : 4*t ≤ (N:ℤ)^2 + 40*N)
    (members : ∀ i ∈ A, i < i.rev ∧ weight σ i ≤ t)
    (side : (∀ i ∈ A, σ i < (σ i).rev) ∨ (∀ i ∈ A, (σ i).rev < σ i))
    (rare : 5*(highColors σ t).card ≤ 27*N+90)
    (localBound : ∀ u : ℝ, 0 ≤ u → 4*u ≤ N → (t:ℝ) = u*(N-u) →
      ((highColors σ t).card:ℝ) ≤ 18*u+9) :
    H2Bridge.certificate σ := by
  have bn : (20000:ℝ) ≤ N := by exact_mod_cast big
  have np : 0 < (N:ℝ) := by linarith
  obtain ⟨left,sides⟩ := common_side σ A side
  have anchors : ∀ i ∈ A, i < i.rev ∧ anchorSide left (σ i) :=
    fun i hi => ⟨(members i hi).1,sides i hi⟩
  by_cases high : (N:ℤ)^2 ≤ 4*t
  · apply top σ hs big left A six anchors t members rare cap
    intro i hi h strict
    have d := high_depth σ left i (anchors i hi).1 (sides i hi)
    have less : 8*((h-1:ℕ):ℤ) < N := by exact_mod_cast (show 8*((h-1:ℕ):ℝ) < N by linarith)
    have prod := mul_lt_mul_of_pos_left less (show 0<(N:ℤ) by omega)
    nlinarith only [d,(members i hi).2,high,prod]
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
  have w0 : 0 ≤ weight σ i := by
    unfold weight
    have x := i.isLt
    have y := (σ i).isLt
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (by omega))
      (mul_nonneg (Int.natCast_nonneg _) (by omega))
  have tr : 0 ≤ (t:ℝ) := by exact_mod_cast w0.trans (members i hi).2
  have low : 4*(t:ℝ) ≤ (N:ℝ)^2 := by exact_mod_cast (le_of_not_ge high)
  obtain ⟨u,u0,umax,eq⟩ := radius (Nat.cast_nonneg N) tr low
  have depth (j) (hj : j ∈ A) : (j:ℝ)+columnDepth left (σ j) ≤ u := by
    apply depth_of_rank σ left j (members j hj).1 (sides j hj) np
    rw [← eq]
    exact_mod_cast (members j hj).2
  by_cases tiny : u < 180
  · apply H2SparseCorners.short_line σ hs big left A six anchors
    intro j hj
    have p : j.val+columnDepth left (σ j) < 180 := by
      exact_mod_cast ((depth j hj).trans_lt tiny)
    omega
  by_cases near : u ≤ 200
  · exact short_radius σ hs big left A six anchors t (by linarith) near eq (localBound u u0 (by linarith) eq) members depth
  by_cases wide : (N:ℝ)/6 ≤ u
  · apply top σ hs big left A six anchors t members rare cap
    intro j hj h strict
    apply height_of_rank σ left j np (members j hj).2 eq (depth j hj) _ strict
    nlinarith only [mul_nonneg (sub_nonneg.mpr wide) (sub_nonneg.mpr umax)]

  have localCap := localBound u u0 (by linarith) eq
  by_cases firstBand : u ≤ 300
  · refine mass_certificate σ hs left A six anchors t
      (977*u/1000) (21*u/2) (18*u+9) (u/135) (by linarith) (by linarith)
      (by linarith) ?_ ?_ localCap (mid_num (by linarith))
    · intro j hj h strict
      refine height_of_rank σ left j np (members j hj).2 eq (depth j hj) ?_ strict
      nlinarith only [mul_nonneg u0 (show 0 ≤ (N:ℝ)-66*u by linarith)]
    · intro j hj C clo cs sc
      exact first_moment big
        (by exact_mod_cast (show (32:ℝ) ≤ C by linarith))
        (by exact_mod_cast (show (C:ℝ) ≤ 300 by linarith))
        firstBand (depth j hj) cs (by linarith)
  by_cases secondBand : u ≤ 400
  · refine mass_certificate σ hs left A six anchors t
      (97*u/100) (129*u/5) (18*u+9) (u/110) (by linarith) (by linarith)
      (by linarith) ?_ ?_ localCap (higher_num (by linarith))
    · intro j hj h strict
      refine height_of_rank σ left j np (members j hj).2 eq (depth j hj) ?_ strict
      nlinarith only [mul_nonneg u0 (show 0 ≤ (N:ℝ)-50*u by linarith)]
    · intro j hj C clo cs sc
      obtain ⟨a,b⟩ := coordinate_bounds left j (σ j) (anchors j hj).1 (sides j hj)
      have ai : 2*j.val ≤ N := by exact_mod_cast a
      have bi : 2*columnDepth left (σ j) ≤ N := by exact_mod_cast b
      have clip : 8*C < N := by exact_mod_cast (show 8*(C:ℝ)<N by linarith)
      exact count_bound big (by omega) (by omega) clo clip cs (by linarith only [depth j hj,u0])
  by_cases thirdBand : u ≤ (N:ℝ)/20
  · refine mass_certificate σ hs left A six anchors t
      (37*u/40) (129*u/5) (18*u+9) (u/110) (by linarith) (by linarith)
      (by linarith) ?_ ?_ localCap (further_num (by linarith))
    · intro j hj h strict
      refine height_of_rank σ left j np (members j hj).2 eq (depth j hj) ?_ strict
      nlinarith only [mul_nonneg u0 (show 0 ≤ (N:ℝ)-20*u by linarith)]
    · intro j hj C clo cs sc
      obtain ⟨a,b⟩ := coordinate_bounds left j (σ j) (anchors j hj).1 (sides j hj)
      have ai : 2*j.val ≤ N := by exact_mod_cast a
      have bi : 2*columnDepth left (σ j) ≤ N := by exact_mod_cast b
      have clip : 8*C < N := by exact_mod_cast (show 8*(C:ℝ)<N by linarith)
      exact count_bound big (by omega) (by omega) clo clip cs (by linarith only [depth j hj,u0])
  · refine mass_certificate σ hs left A six anchors t
      (3*u/4) (129*u/5) (18*u+9) (u/150) (by linarith) (by linarith)
      (by linarith) ?_ ?_ localCap (far_num (by linarith))
    · intro j hj h strict
      refine height_of_rank σ left j np (members j hj).2 eq (depth j hj) ?_ strict
      nlinarith only [mul_nonneg u0 (show 0 ≤ (N:ℝ)-6*u by linarith)]
    · intro j hj C clo cs sc
      obtain ⟨a,b⟩ := coordinate_bounds left j (σ j) (anchors j hj).1 (sides j hj)
      have ai : 2*j.val ≤ N := by exact_mod_cast a
      have bi : 2*columnDepth left (σ j) ≤ N := by exact_mod_cast b
      have clip : 8*C < N := by exact_mod_cast (show 8*(C:ℝ)<N by linarith)
      exact count_bound big (by omega) (by omega) clo clip cs (by linarith only [depth j hj,u0])
end NewCircle20
end
end
namespace Mirror20

open Finset H2Bridge

variable {n : ℕ}

def turn (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) := Fin.revPerm * p * Fin.revPerm

def bound (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ a b : Fin n, (∀ i, i = a ∨ i = b → p i ≠ a ∧ p i ≠ b) →
    (colors (p * Equiv.swap a b) \ colors p).card ≤ 3

private theorem evalTurn (p : Equiv.Perm (Fin n)) (i : Fin n) :
    turn p i = (p i.rev).rev := rfl

private theorem turnTwice (p : Equiv.Perm (Fin n)) : turn (turn p) = p := by
  apply Equiv.ext
  intro i
  simp only [evalTurn, Fin.rev_rev]

private theorem perfectTurn {p : Equiv.Perm (Fin n)} (hp : FixedFreePairing20 p) : FixedFreePairing20 (turn p) := by
  constructor
  · intro i
    simp only [evalTurn, Fin.rev_rev,hp.1]
  · intro i h
    apply hp.2 i.rev
    simpa only [evalTurn,Fin.rev_rev] using congrArg Fin.rev h

private theorem diffRev (i j : Fin n) :
    (i.rev:ℤ) - j.rev = (j:ℤ)-i := by
  have eq : i.rev.val = n-(i.val+1) := Fin.val_rev i
  have eq' : j.rev.val = n-(j.val+1) := Fin.val_rev j
  omega

private theorem included (p : Equiv.Perm (Fin n)) : colors p ⊆ colors (turn p) := by
  intro v hv
  obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp hv
  have less : i.val < j.val := (mem_filter.mp h).2
  refine mem_image.mpr ⟨(j.rev,i.rev),mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · change j.rev.val < i.rev.val
    rw [Fin.val_rev,Fin.val_rev]
    omega
  simp only [evalTurn,Fin.rev_rev,diffRev]

private theorem same (p : Equiv.Perm (Fin n)) : colors (turn p) = colors p :=
  Subset.antisymm (by simpa only [turnTwice] using included (turn p)) (included p)

private theorem flip_iff (i j : Fin n) : i.rev = j.rev ↔ i = j :=
  ⟨fun h => by simpa only [Fin.rev_rev] using congrArg Fin.rev h,congrArg Fin.rev⟩

private theorem exchange (p : Equiv.Perm (Fin n)) (a b : Fin n) :
    turn p * Equiv.swap a b = turn (p * Equiv.swap a.rev b.rev) := by
  apply Equiv.ext
  intro i
  change turn p (Equiv.swap a b i) = (p (Equiv.swap a.rev b.rev i.rev)).rev
  rw [evalTurn]
  by_cases u : i = a
  · rw [u,Equiv.swap_apply_left,Equiv.swap_apply_left]
  by_cases v : i = b
  · rw [v,Equiv.swap_apply_right,Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne u v,
    Equiv.swap_apply_of_ne_of_ne (mt (flip_iff i a).mp u) (mt (flip_iff i b).mp v)]

private theorem limitedTurn {p : Equiv.Perm (Fin n)} (hl : bound p) : bound (turn p) := by
  intro a b h
  rw [exchange,same,same]
  apply hl
  intro i hi
  have c := h i.rev (by rcases hi with rfl|rfl <;> simp)
  rw [evalTurn,Fin.rev_rev] at c
  exact ⟨fun x => c.1 (by rw [x,Fin.rev_rev]),fun x => c.2 (by rw [x,Fin.rev_rev])⟩

private theorem noCert {p : Equiv.Perm (Fin n)} (hb : bound p) (cert : certificate p) : False := by
  obtain ⟨x,y,_,ok,four⟩ := certified_swap p cert
  have three := hb x y (fun i h => not_or.mp (ok i h))
  exact (show ¬ (4:ℕ) ≤ 3 by decide) (four.trans three)

theorem noLarge (hn : 20001 ≤ n) (p : Equiv.Perm (Fin n))
    (hp : p⁻¹ = p) (hl : bound p) (free : ∀ i, p i ≠ i) : False := by
  have good : FixedFreePairing20 p := by
    refine ⟨?_,free⟩
    intro i
    have eq := p.symm_apply_apply i
    rwa [show p.symm = p from hp] at eq
  cases n with
  | zero => omega
  | succ N =>
    have big : 20000 ≤ N := by omega
    obtain ⟨σ,t,A,form,six,cap,members,side,rare,localBound⟩ :=
      H2CornerAnchors.ranked big p hp free
    have data : FixedFreePairing20 σ ∧ bound σ := by
      rcases form with rfl|rfl
      · exact ⟨good,hl⟩
      · exact ⟨perfectTurn good,limitedTurn hl⟩
    exact noCert data.2 (NewCircle20.for_ranked σ data.1 big t A six cap members side rare localBound)

end Mirror20

/- The three-label swap budget is due to @1-13rm0d (#268502).
   Adapted from @para1lel (#294069), including the lane count from #293974
   and the short-gap accounting originating with @mathceo. Here all points
   move, so we can anchor at zero, rescale both gaps, and share annular
   distance bands across overlapping size intervals. -/
namespace ViaBitmap20
open Finset

variable {n : ℕ}

private def distSq (p : Equiv.Perm (Fin n)) (x y : Fin n) : ℤ :=
  ((x : ℤ) - y) ^ 2 + ((p x : ℤ) - p y) ^ 2

private def board (p : Equiv.Perm (Fin n)) : Finset ℤ :=
  (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2)).image
    (fun e => distSq p e.1 e.2)

private lemma flip (p : Equiv.Perm (Fin n)) (x y : Fin n) :
    distSq p x y = distSq p y x := by unfold distSq; ring

private lemma realized (p : Equiv.Perm (Fin n)) {x y : Fin n} (h : x ≠ y) :
    distSq p x y ∈ board p := by
  rcases lt_or_gt_of_ne h with hl | hg
  · exact Finset.mem_image.mpr ⟨(x,y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩, rfl⟩
  · exact Finset.mem_image.mpr ⟨(y,x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, flip p y x⟩

private lemma twice {p : Equiv.Perm (Fin n)} (hp : p⁻¹ = p) (i : Fin n) : p (p i) = i := by
  have h : (p⁻¹) (p i) = i := p.symm_apply_apply i
  rwa [hp] at h

private lemma transpose_eq {p : Equiv.Perm (Fin n)} (hp : p⁻¹ = p) (x y : Fin n) :
    distSq p (p x) (p y) = distSq p x y := by
  unfold distSq
  rw [twice hp x, twice hp y, add_comm]

private def limited (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ a b : Fin n, (∀ i, i = a ∨ i = b → p i ≠ a ∧ p i ≠ b) →
    (board (p * Equiv.swap a b) \ board p).card ≤ 3

private def distAt (p : Equiv.Perm (Fin n)) (i j : ℕ) : ℤ :=
  if hi : i < n then if hj : j < n then distSq p ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

private def delta (x y : Fin n) := x.val-y.val+(y.val-x.val)

private lemma delta_sq (x y : Fin n) : (delta x y : ℤ)^2 = ((x : ℤ)-y)^2 := by
  unfold delta
  rcases le_total x.val y.val with e|e
  · rw [Nat.sub_eq_zero_of_le e,zero_add,Nat.cast_sub e]; ring
  rw [Nat.sub_eq_zero_of_le e,add_zero,Nat.cast_sub e]

private def gains (p : Equiv.Perm (Fin n)) (x : Fin n) : Finset ℤ :=
  (univ.filter fun k => ∀ i, i = x ∨ i = k → p i ≠ x ∧ p i ≠ k).biUnion fun k =>
    board (p * Equiv.swap x k) \ board p

private lemma gain_cap {p : Equiv.Perm (Fin n)} (hl : limited p) (x : Fin n) :
    (gains p x).card ≤ n*3 := by
  unfold gains
  refine (card_biUnion_le_card_mul _ _ 3 (fun k hk => hl x k (mem_filter.mp hk).2)).trans ?_
  exact Nat.mul_le_mul_right _ ((card_le_univ _).trans (Fintype.card_fin n).le)

private def view (p : Equiv.Perm (Fin n)) (x j y : Fin n) : ℤ :=
  ((x : ℤ)-j)^2 + ((y : ℤ)-p j)^2

private lemma separate {p : Equiv.Perm (Fin n)} (hp : p⁻¹ = p) {x y : Fin n}
    (hx : p x ≠ x) (hy : p y ≠ y) (ne : x ≠ y) :
    ∀ i, i = x ∨ i = p y → p i ≠ x ∧ p i ≠ p y := by
  rintro i (rfl | rfl)
  · exact ⟨hx,p.injective.ne ne⟩
  rw [twice hp]; exact ⟨ne.symm,hy.symm⟩

private lemma cell {p : Equiv.Perm (Fin n)} (hp : p⁻¹ = p) {x j y : Fin n}
    (hj : x ≠ j) (hjy : j ≠ p y) : view p x j y ∈ board (p * Equiv.swap x (p y)) := by
  have h := realized (p * Equiv.swap x (p y)) hj
  unfold distSq at h
  rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hj.symm hjy,twice hp] at h
  exact h

private lemma pick_gap (x : Fin n) (a : ℕ) (h : x.val+a < n ∨ a ≤ x.val) :
    ∃ j : Fin n, delta x j = a := by
  rcases h with h|h
  · exact ⟨⟨x.val+a,h⟩,by unfold delta; dsimp; omega⟩
  exact ⟨⟨x.val-a,by omega⟩,by unfold delta; dsimp; omega⟩

private def Short (h d : ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ a ≤ h ∧ 0 < b ∧ b ≤ h ∧ a^2 + b^2 = d

private def Useful (h w d : ℕ) : Prop :=
  ¬ Short h d ∧ ∃ a b : ℕ, h < a ∧ a ≤ w ∧ 0 < b ∧ 2*b ≤ a ∧ a^2 + b^2 = d

private lemma forced {x y d m : ℕ} (small : m = 1 ∨ m = 2 ∨ m = 3)
    (eq : x^2 + y^2 = m^2 * d) : m ∣ x := by
  rcases small with rfl|rfl|rfl
  · exact one_dvd _
  · have table : ∀ i j : Fin 4, (i.val^2 + j.val^2) % 4 = 0 → i.val % 2 = 0 := by decide
    have e : ((x % 4)^2 + (y % 4)^2) % 4 = 0 := by
      rw [Nat.add_mod,← Nat.pow_mod,← Nat.pow_mod,← Nat.add_mod,eq]
      exact Nat.mod_eq_zero_of_dvd ⟨d,rfl⟩
    have h : x % 4 % 2 = 0 := table ⟨x%4,by omega⟩ ⟨y%4,by omega⟩ e
    exact Nat.dvd_of_mod_eq_zero (by omega)
  · have table : ∀ i j : Fin 3, (i.val^2 + j.val^2) % 3 = 0 → i.val = 0 := by decide
    have e : ((x % 3)^2 + (y % 3)^2) % 3 = 0 := by
      rw [Nat.add_mod,← Nat.pow_mod,← Nat.pow_mod,← Nat.add_mod,eq]
      exact Nat.mod_eq_zero_of_dvd ⟨3*d,by ring⟩
    exact Nat.dvd_of_mod_eq_zero (table ⟨x%3,by omega⟩ ⟨y%3,by omega⟩ e)

-- A row gap of size m*(R-k) has at most m*k positions when n ≤ m*R.
private def costly (p : Equiv.Perm (Fin n)) (m h R : ℕ) :=
  (range (R-h)).biUnion fun k =>
    (range (m*k)).image fun i => distAt p i (i + m*(R-k))

private lemma cost_bound (p : Equiv.Perm (Fin n)) (m h R : ℕ) :
    (costly p m h R).card ≤ m*((R-h)*(R-h-1)/2) := by
  unfold costly
  refine card_biUnion_le.trans ?_
  rw [← sum_range_id,Finset.mul_sum]
  exact sum_le_sum fun k _ => card_image_le.trans (card_range (m*k)).le

private lemma expensive (p : Equiv.Perm (Fin n)) {m h R a : ℕ} (cap : n ≤ m*R)
    (x y : Fin n) (he : delta x y = m*a) (large : h < a) :
    distSq p x y ∈ costly p m h R := by
  have one (i j : Fin n) (e : i.val + m*a = j.val) : distSq p i j ∈ costly p m h R := by
    have bound : a ≤ R := by
      by_contra! no
      have := Nat.mul_le_mul_left m no.le
      omega
    have lift : m * (R - (R-a)) = m*a := by rw [Nat.sub_sub_self bound]
    have pos : i.val < m*(R-a) := by rw [Nat.mul_sub]; omega
    refine mem_biUnion.mpr ⟨R-a,mem_range.mpr (by omega),mem_image.mpr
      ⟨i.val,mem_range.mpr pos,?_⟩⟩
    rw [lift,e]
    simp [distAt]
  unfold delta at he
  rcases le_total x.val y.val with e|e
  · exact one _ _ (by omega)
  rw [flip]
  exact one _ _ (by omega)

private lemma charge_old {p : Equiv.Perm (Fin n)} (hp : p⁻¹ = p) {m h R d : ℕ}
    (small : m = 1 ∨ m = 2 ∨ m = 3) (cap : n ≤ m*R)
    (old : ((m^2*d : ℕ) : ℤ) ∈ board p) (hs : ¬Short h d) :
    ((m^2*d : ℕ) : ℤ) ∈ costly p m h R := by
  obtain ⟨⟨x,y⟩,he,eq⟩ := mem_image.mp old
  have hxy : x < y := (mem_filter.mp he).2
  change distSq p x y = _ at eq
  have sum : (delta x y)^2 + (delta (p x) (p y))^2 = m^2*d := by
    have z : (delta x y : ℤ)^2 + (delta (p x) (p y) : ℤ)^2 = ((m^2*d : ℕ) : ℤ) := by
      rw [delta_sq,delta_sq]
      exact eq
    exact_mod_cast z
  obtain ⟨a,ha⟩ := forced small sum
  obtain ⟨b,hb⟩ := forced small ((add_comm _ _).trans sum)
  rw [←eq]
  by_cases la : h < a
  · exact expensive _ cap x y ha la
  by_cases lb : h < b
  · rw [←transpose_eq hp]
    exact expensive _ cap _ _ hb lb
  have ne := p.injective.ne hxy.ne
  have ab : a^2+b^2 = d := by
    rw [ha,hb,mul_pow,mul_pow,← Nat.left_distrib] at sum
    exact Nat.mul_left_cancel (Nat.pow_pos (by omega : 0 < m)) sum
  refine (hs ⟨a,b,?_,by omega,?_,by omega,ab⟩).elim
  · by_contra! no
    rw [show a = 0 by omega,mul_zero] at ha
    unfold delta at ha
    omega
  · by_contra! no
    rw [show b = 0 by omega,mul_zero] at hb
    unfold delta at hb
    omega

private theorem mandatory {p : Equiv.Perm (Fin n)} (hp : p⁻¹ = p) (hl : limited p)
    (free : ∀ i, p i ≠ i) {m h w R : ℕ} (small : m = 1 ∨ m = 2 ∨ m = 3)
    (hw : m*w < n) (cap : n ≤ m*R) {s : Finset ℕ}
    (valid : ∀ d ∈ s, Useful h w d) :
    s.card ≤ m*((R-h)*(R-h-1)/2) + n*3 + (w-h) := by
  have pos : 0 < m := by omega
  let x : Fin n := ⟨0,by omega⟩
  have pick (a : ℕ) : ∃ j, a ≤ w → delta x j = m*a := by
    by_cases ha : a ≤ w
    · exact ⟨⟨m*a,(Nat.mul_le_mul_left _ ha).trans_lt hw⟩,fun _ => by simp [delta,x]⟩
    exact ⟨x,fun h => (ha h).elim⟩
  choose anchor ha using pick
  let B := (Icc (h+1) w).image fun a => view p x (anchor a) x
  have bcap : B.card ≤ w-h := by
    refine card_image_le.trans ?_
    rw [Nat.card_Icc,Nat.add_sub_add_right]
  let f (d : ℕ) := ((m^2*d : ℕ) : ℤ)
  have sub : s.image f ⊆ (costly p m h R ∪ gains p x) ∪ B := by
    intro z hz
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
    obtain ⟨hs,a,b,la,wa,pb,tb,eq⟩ := valid d hd
    by_cases old : f d ∈ board p
    · exact mem_union_left _ (mem_union_left _ (charge_old hp small cap old hs))
    let j := anchor a
    have e : delta x j = m*a := ha a wa
    have ap := Nat.mul_pos pos (show 0 < a by omega)
    have bp := Nat.mul_pos pos pb
    have hxj : x ≠ j := by intro ne; rw [ne] at e; simp [delta] at e; omega
    have room : 2*(m*b) < n := by
      rw [← Nat.mul_assoc,Nat.mul_comm 2 m,Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (tb.trans wa)).trans_lt hw
    obtain ⟨y,ey⟩ := pick_gap (p j) (m*b) (by omega)
    have hyj : y ≠ p j := by rintro rfl; simp [delta] at ey; omega
    have cellEq : view p x j y = f d := by
      have sum : (delta x j)^2 + (delta (p j) y)^2 = m^2*d := by
        rw [e,ey,mul_pow,mul_pow,←Nat.left_distrib,eq]
      unfold f view
      rw [←sum,Nat.cast_add,Nat.cast_pow,Nat.cast_pow,delta_sq,delta_sq]
      ring
    by_cases bad : y = x
    · subst y
      exact mem_union_right _ (mem_image.mpr ⟨a,mem_Icc.mpr ⟨la,wa⟩,cellEq⟩)
    have off := separate hp (free x) (free y) (Ne.symm bad)
    have hjy : j ≠ p y := fun hh => hyj (by rw [hh,twice hp])
    refine mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
      ⟨p y,mem_filter.mpr ⟨mem_univ _,off⟩,mem_sdiff.mpr ⟨?_,old⟩⟩))
    rw [←cellEq]
    exact cell hp hxj hjy
  have inj : Function.Injective f := by
    intro a b eq
    exact Nat.mul_left_cancel (Nat.pow_pos pos) (Int.ofNat_inj.mp eq)
  have b := card_le_card sub
  rw [card_image_of_injective _ inj] at b
  exact b.trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add (cost_bound p m h R) (gain_cap hl x))) bcap))

private def Enough (h w L U v : ℕ) : Prop :=
  L ≤ U ∧ ∃ s : Finset ℕ, v ≤ s.card ∧ ∀ d ∈ s, L ≤ d ∧ d < U ∧ Useful h w d

private lemma merge {h w L M U a b : ℕ} (e : Enough h w L M a) (f : Enough h w M U b) : Enough h w L U (a+b) := by
  obtain ⟨left,s,cs,hs⟩ := e
  obtain ⟨right,t,ct,ht⟩ := f
  have dis : Disjoint s t := disjoint_left.mpr fun d hd he =>
    (hs d hd).2.1.not_ge (ht d he).1
  refine ⟨left.trans right,s ∪ t,by rw [card_union_of_disjoint dis]; exact Nat.add_le_add cs ct,?_⟩
  intro d hd
  rcases mem_union.mp hd with hd|hd
  · obtain ⟨l,u,g⟩ := hs d hd
    exact ⟨l,u.trans_le right,g⟩
  obtain ⟨l,u,g⟩ := ht d hd
  exact ⟨left.trans l,u,g⟩

private def Required (a b : ℕ) := ∀ n : ℕ, a ≤ n → n ≤ b →
  ∀ p : Equiv.Perm (Fin n), p⁻¹ = p → limited p → (∀ i, p i ≠ i) → False

private theorem span {a b h w L U v : ℕ} (m R : ℕ) (e : Enough h w L U v)
    (small : m = 1 ∨ m = 2 ∨ m = 3) (wide : m*w < a) (cap : b ≤ m*R)
    (extra : m*((R-h)*(R-h-1)/2) + b*3 + (w-h) < v) : Required a b := by
  intro n lo hi p hp hl free
  obtain ⟨_,s,cs,good⟩ := e
  have cost := mandatory hp hl free small (wide.trans_le lo) (hi.trans cap)
    (h := h) (s := s) (fun d hd => (good d hd).2.2)
  exact extra.not_ge (cs.trans (cost.trans (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_right 3 hi) _) _)))

private lemma together {a b c : ℕ} (h : Required a b) (g : Required (b+1) c) : Required a c := by
  intro n hn hm
  by_cases e : n ≤ b
  · exact h n hn e
  exact g n (by omega) hm

/-- Each of the t words has just its bottom bit set. -/
private def ones (t : ℕ) := ((1 <<< (16*t)) - 1) / 65535

private lemma ones_spec (t : ℕ) : 65535 * ones t + 1 = 2^(16*t) := by
  induction t with
  | zero => decide
  | succ t ih =>
    have step : 2^(16*(t+1)) = 65535 * (1 + 2^16 * ones t) + 1 := by
      rw [Nat.mul_succ,pow_add,← ih]; ring
    have e : ones (t+1) = 1 + 2^16 * ones t := by
      unfold ones at *
      rw [Nat.one_shiftLeft, step, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide)]
    rw [e,step]

private lemma split_lane (v t : ℕ) : (v &&& ones (t+1)) =
    (v.testBit 0).toNat + 2^16 * ((v >>> 16) &&& ones t) := by
  have e : ones (t+1) = 1 + 2^16 * ones t := by
    have h := ones_spec (t+1)
    rw [Nat.mul_succ,pow_add,← ones_spec t] at h
    omega
  have low : (v &&& ones (t+1)) % 2^16 = (v.testBit 0).toNat := by
    rw [Nat.and_mod_two_pow,e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by decide : 1 < 2^16),
      Nat.and_one_is_mod,Nat.mod_mod_of_dvd v (by decide : 2 ∣ 2^16)]
    rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [Nat.testBit_zero,h]
  have high : (v &&& ones (t+1)) / 2^16 = ((v >>> 16) &&& ones t) := by
    have hh : ones (t+1) >>> 16 = ones t := by
      rw [Nat.shiftRight_eq_div_pow,e,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (by decide : 1 < 2^16),zero_add]
    rw [← Nat.shiftRight_eq_div_pow,← hh]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_shiftRight,Nat.testBit_and]
  exact (Nat.mod_add_div _ (2^16)).symm.trans (by rw [low,high])

private lemma lane_mod (v t : ℕ) : (v &&& ones t) ≡
    ∑ i ∈ range t, (v.testBit (16*i)).toNat [MOD 65535] := by
  induction t generalizing v with
  | zero => simp [show ones 0 = 0 by decide,Nat.ModEq]
  | succ t ih =>
    rw [split_lane,Nat.add_comm t 1,sum_range_add,sum_range_one]
    simp only [mul_zero,mul_add,mul_one]
    apply Nat.ModEq.add (Nat.ModEq.refl _)
    have h : 2^16 ≡ 1 [MOD 65535] := by decide
    refine (h.mul_right _).trans ?_
    rw [one_mul]
    simpa only [Nat.testBit_shiftRight] using ih (v >>> 16)

/-- Reducing one lane modulo 2^16-1 adds its bits. Even if the sum
    wrapped around, the residue would still be a certified lower bound. -/
private def lanes (v t : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => lanes v t j + ((v >>> j) &&& ones t) % 65535

private lemma lane_sum (v t j : ℕ) : lanes v t j ≤
    ∑ i ∈ range t, ∑ a ∈ range j, (v.testBit (a+16*i)).toNat := by
  induction j with
  | zero => simp [lanes]
  | succ j ih =>
    simp only [lanes,sum_range_succ,sum_add_distrib]
    refine Nat.add_le_add ih ?_
    have h := lane_mod (v >>> j) t
    simp only [Nat.ModEq,Nat.testBit_shiftRight] at h
    rw [h]; exact Nat.mod_le _ _

private lemma blocks (f : ℕ → ℕ) (w t : ℕ) :
    (∑ i ∈ range t, ∑ a ∈ range w, f (a+w*i)) = ∑ d ∈ range (w*t), f d := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,ih,Nat.mul_succ,sum_range_add f]
    exact congrArg (_ + ·) (sum_congr rfl fun a _ => congrArg f (add_comm a _))

-- A balanced tree keeps intermediate bitmaps short. The origin of each
-- subtree is the square immediately before its first possible square.
private def full (u a : ℕ) : ℕ → ℕ
  | 0 => if a < u then 1 <<< (2*a+1) else 0
  | k+1 =>
    let b := a + (1 <<< k)
    if b ≥ u then full u a k
    else full u a k ||| (full u b k <<< (b^2 - a^2))

private lemma full_iff (u a k d : ℕ) : (full u a k).testBit d ↔
    ∃ b : ℕ, a < b ∧ b ≤ u ∧ b ≤ a+2^k ∧ b^2 = a^2+d := by
  induction k generalizing a d with
  | zero =>
    by_cases ha : a < u
    · have s : (a+1)^2 = a^2+(2*a+1) := by ring
      simp only [full,if_pos ha,Nat.one_shiftLeft,Nat.testBit_two_pow,
        decide_eq_true_eq,pow_zero]
      constructor
      · rintro rfl
        exact ⟨a+1,by omega,ha,le_rfl,s⟩
      rintro ⟨b,hb,_,bc,bd⟩
      rw [show b = a+1 by omega,s] at bd
      omega
    simp only [full,if_neg ha,Nat.zero_testBit,Bool.false_eq_true,false_iff]
    rintro ⟨b,hb,bu,_⟩
    omega
  | succ k ih =>
    let x := a+2^k
    have xa : a ≤ x := Nat.le_add_right _ _
    have le := Nat.pow_le_pow_left xa 2
    have xx : a+2^(k+1) = x+2^k := by rw [pow_succ]; unfold x; omega
    rw [full,Nat.one_shiftLeft,xx]
    change (if x ≥ u then full u a k else full u a k |||
      (full u x k <<< (x^2-a^2))).testBit d = true ↔ _
    by_cases hx : x ≥ u
    · rw [if_pos hx,ih]
      unfold x at *
      constructor <;> rintro ⟨b,ab,bu,bc,bd⟩ <;> exact ⟨b,ab,bu,by omega,bd⟩
    rw [if_neg hx,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq,ih,ih]
    constructor
    · rintro (⟨b,ab,bu,bx,bd⟩ | ⟨ld,b,xb,bu,bk,bd⟩)
      · exact ⟨b,ab,bu,by unfold x; omega,bd⟩
      exact ⟨b,by omega,bu,bk,by omega⟩
    rintro ⟨b,ab,bu,bk,bd⟩
    rcases le_or_gt b x with h|h
    · exact Or.inl ⟨b,ab,bu,h,bd⟩
    have := Nat.pow_le_pow_left h.le 2
    exact Or.inr ⟨by omega,b,h,bu,bk,by omega⟩

-- Adjacent pairs of windows are cached. Every shift below requests
-- fewer than D bits, starting at an arbitrary offset in the first window.
private def cache (u D : ℕ) : ℕ → ℕ
  | 0 => full u 0 13 &&& ((1 <<< (D+D))-1)
  | j+1 => (full u 0 13 >>> ((j+1)*D)) &&& ((1 <<< (D+D))-1)

private lemma cache_iff {u D i d : ℕ} (hu : u ≤ 8192) (lt : d < D+D) :
    (cache u D i).testBit d ↔
    ∃ b : ℕ, 0 < b ∧ b ≤ u ∧ b^2 = i*D+d := by
  have e : cache u D i = (full u 0 13 >>> (i*D)) &&& ((1 <<< (D+D))-1) := by
    cases i <;> simp [cache]
  rw [e,Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod,Nat.testBit_mod_two_pow,
    decide_eq_true lt,Bool.true_and,Nat.testBit_shiftRight,full_iff]
  simp only [zero_add,zero_pow (by decide : 2 ≠ 0)]
  exact ⟨fun ⟨b,hb,bu,_,eq⟩ => ⟨b,hb,bu,eq⟩,
    fun ⟨b,hb,bu,eq⟩ => ⟨b,hb,bu,bu.trans hu,eq⟩⟩

private def sectionBit (u D L z : ℕ) : ℕ :=
  if z ≤ L then cache u D ((L-z)/D) >>> ((L-z)%D)
  else if z < L+D then cache u D 0 <<< (z-L) else 0

private lemma sectionBit_iff {u D L z d : ℕ} (hu : u ≤ 8192) (lt : d < D) :
    (sectionBit u D L z).testBit d ↔
    ∃ b : ℕ, 0 < b ∧ b ≤ u ∧ z+b^2 = L+d := by
  rw [sectionBit]
  by_cases lo : z ≤ L
  · have e := Nat.mod_add_div (L-z) D
    rw [Nat.mul_comm D] at e
    have r := Nat.mod_lt (L-z) (show 0 < D by omega)
    rw [if_pos lo,Nat.testBit_shiftRight,cache_iff hu (by omega)]
    constructor <;> rintro ⟨b,hb,bu,eq⟩ <;> exact ⟨b,hb,bu,by omega⟩
  rw [if_neg lo]
  by_cases hi : z < L+D
  · rw [if_pos hi,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,cache_iff hu (by omega)]
    simp only [zero_mul]
    constructor
    · rintro ⟨h,b,hb,bu,eq⟩
      exact ⟨b,hb,bu,by omega⟩
    rintro ⟨b,hb,bu,eq⟩
    exact ⟨by omega,b,hb,bu,by omega⟩
  rw [if_neg hi,Nat.zero_testBit,Bool.false_eq_true,false_iff]
  rintro ⟨b,_,_,eq⟩
  omega

private def stripeLow (u D L h : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => stripeLow u D L h k ||| sectionBit u D L ((h+(k+1))^2)

private lemma stripeLow_iff {u D L h k d : ℕ} (hu : u ≤ 8192) (lt : d < D) :
    (stripeLow u D L h k).testBit d ↔
    ∃ a b : ℕ, h < a ∧ a ≤ h+k ∧ 0 < b ∧ b ≤ u ∧ a^2+b^2 = L+d := by
  induction k with
  | zero => simp [stripeLow]; omega
  | succ k ih =>
    rw [stripeLow,Nat.testBit_or,Bool.or_eq_true,ih,sectionBit_iff hu lt]
    constructor
    · rintro (⟨a,b,ha,ha',hb,hb',e⟩ | ⟨b,hb,hb',e⟩)
      · exact ⟨a,b,ha,by omega,hb,hb',e⟩
      exact ⟨h+(k+1),b,by omega,le_rfl,hb,hb',e⟩
    rintro ⟨a,b,ha,ha',hb,hb',e⟩
    rcases Nat.eq_or_lt_of_le ha' with rfl|lt
    · exact Or.inr ⟨b,hb,hb',e⟩
    exact Or.inl ⟨a,b,ha,by omega,hb,hb',e⟩

-- In the window [L,L+D), every short representation has a larger
-- coordinate above s and a smaller coordinate at most u. On the
-- production side, 5*t^2 ≤ L automatically gives twice b at most a.
private def mark (s r u t h w D L : ℕ) : ℕ :=
  let a := stripeLow t D L r (w-r)
  let g := stripeLow u D L s (h-s)
  a ^^^ (a &&& g)

private lemma mark_iff {s r u t h w D L d : ℕ}
    (us : u ≤ 8192) (ts : t ≤ 8192) (low : 2*s^2 < L)
    (high : L+D ≤ 2*(u+1)^2) (thin : 5*t^2 ≤ L) (th : t ≤ h)
    (lt : d < D) (hd : (mark s r u t h w D L).testBit d) : Useful h w (L+d) := by
  simp only [mark,Nat.testBit_xor,Nat.testBit_and] at hd
  have pos : (stripeLow t D L r (w-r)).testBit d := by
    cases e : (stripeLow t D L r (w-r)).testBit d
    · simp [e] at hd
    rfl
  have neg : ¬(stripeLow u D L s (h-s)).testBit d := by
    intro eq
    simp [pos,eq] at hd
  have ordered (a b : ℕ) (ba : b ≤ a) (ah : a ≤ h) (pb : 0 < b)
      (e : a^2+b^2 = L+d) : False := by
    have sa : s < a := by
      by_contra! bad
      have := Nat.pow_le_pow_left bad 2
      have := Nat.pow_le_pow_left ba 2
      omega
    have bu : b ≤ u := by
      by_contra! bad
      have := Nat.pow_le_pow_left (show u+1 ≤ b by omega) 2
      have := Nat.pow_le_pow_left ba 2
      omega
    exact neg ((stripeLow_iff us lt).mpr ⟨a,b,sa,by omega,pb,bu,e⟩)
  have no : ¬Short h (L+d) := by
    rintro ⟨a,b,pa,ah,pb,bh,e⟩
    rcases le_total a b with ab|ba
    · exact ordered b a ab bh pa ((add_comm _ _).trans e)
    exact ordered a b ba ah pb e
  obtain ⟨a,b,ar,aw,pb,bt,e⟩ := (stripeLow_iff ts lt).mp pos
  have ha : h < a := by
    by_contra! bad
    exact no ⟨a,b,by omega,bad,pb,bt.trans th,e⟩
  have tb : 2*b ≤ a := by
    by_contra! bad
    have less := Nat.pow_lt_pow_left bad (by decide : 2 ≠ 0)
    rw [mul_pow] at less
    have := Nat.pow_le_pow_left bt 2
    omega
  exact ⟨no,a,b,ha,by omega,pb,tb,e⟩

private lemma pop_card (v c : ℕ) : lanes v c 16 ≤
    ((range (16*c)).filter fun d => v.testBit d).card := by
  refine (lane_sum v c 16).trans ?_
  rw [blocks (fun d => (v.testBit d).toNat),card_filter]
  apply le_of_eq
  exact sum_congr rfl fun d _ => by cases e : v.testBit d <;> simp

private def paid (s r u t L c h w v : ℕ) : Bool :=
  decide (u ≤ 8192 ∧ t ≤ 8192 ∧ 2*s^2 < L ∧ L+16*c ≤ 2*(u+1)^2 ∧
    5*t^2 ≤ L ∧ t ≤ h ∧ v ≤ lanes (mark s r u t h w (16*c) L) c 16)

private theorem piece {s r u t L c h w v : ℕ} (ok : paid s r u t L c h w v = true) :
    Enough h w L (L+16*c) v := by
  unfold paid at ok
  obtain ⟨us,ts,low,high,thin,th,cost⟩ := of_decide_eq_true ok
  let V := mark s r u t h w (16*c) L
  let S := (range (16*c)).filter fun d => V.testBit d
  refine ⟨Nat.le_add_right _ _,S.image (fun d => L+d),?_,?_⟩
  · rw [card_image_of_injective _ (fun _ _ e => Nat.add_left_cancel e)]
    exact cost.trans (pop_card V c)
  intro z hz
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
  obtain ⟨hr,hit⟩ := mem_filter.mp hd
  have lt := mem_range.mp hr
  exact ⟨by omega,by omega,mark_iff us ts low high thin th lt hit⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann0 :
    (paid 670 848 762 424 900000 16384 965 1095 10862 = true ∧
    paid 670 848 762 424 900000 16384 985 1162 7949 = true) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann1 :
    ((paid 762 964 843 482 1162144 16384 965 1095 11524 = true ∧
    paid 762 964 843 482 1162144 16384 985 1162 19997 = true) ∧
    (paid 762 964 843 482 1162144 16384 1085 1234 10493 = true ∧
    paid 762 964 843 482 1162144 16384 1155 1313 1917 = true)) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann2 :
    ((paid 843 1067 918 533 1424288 16384 965 1095 578 = true ∧
    (paid 843 1067 918 533 1424288 16384 985 1162 6923 = true ∧
    paid 843 1067 918 533 1424288 16384 1085 1234 15718 = true)) ∧
    (paid 843 1067 918 533 1424288 16384 1155 1313 15084 = true ∧
    (paid 843 1067 918 533 1424288 16384 1230 1398 4996 = true ∧
    paid 843 1067 918 533 1424288 16384 1285 1484 377 = true))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann3 :
    ((paid 918 1161 987 580 1686432 16384 985 1162 1 = true ∧
    paid 918 1161 987 580 1686432 16384 1085 1234 3769 = true) ∧
    (paid 918 1161 987 580 1686432 16384 1155 1313 13899 = true ∧
    (paid 918 1161 987 580 1686432 16384 1230 1398 16929 = true ∧
    paid 918 1161 987 580 1686432 16384 1285 1484 10898 = true))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann4 :
    ((paid 987 1248 1111 624 1948576 32768 1155 1313 3008 = true ∧
    paid 987 1248 1111 624 1948576 32768 1230 1398 14891 = true) ∧
    (paid 987 1248 1111 624 1948576 32768 1285 1484 31382 = true ∧
    (paid 987 1248 1111 624 1948576 32768 1410 1576 21691 = true ∧
    paid 987 1248 1111 624 1948576 32768 1490 1674 7123 = true))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann5 :
    ((paid 1111 1406 1224 703 2472864 32768 1285 1484 4491 = true ∧
    paid 1111 1406 1224 703 2472864 32768 1410 1576 17820 = true) ∧
    (paid 1111 1406 1224 703 2472864 32768 1490 1674 30136 = true ∧
    (paid 1111 1406 1224 703 2472864 32768 1580 1780 19877 = true ∧
    paid 1111 1406 1224 703 2472864 32768 1690 1896 2367 = true))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann6 :
    ((paid 1224 1548 1326 774 2997152 32768 1410 1576 561 = true ∧
    paid 1224 1548 1326 774 2997152 32768 1490 1674 10358 = true) ∧
    (paid 1224 1548 1326 774 2997152 32768 1580 1780 28752 = true ∧
    (paid 1224 1548 1326 774 2997152 32768 1690 1896 26317 = true ∧
    paid 1224 1548 1326 774 2997152 32768 1825 2015 3475 = true))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann7 :
    ((paid 1326 1678 1467 839 3521440 49152 1580 1780 7050 = true ∧
    paid 1326 1678 1467 839 3521440 49152 1690 1896 29273 = true) ∧
    (paid 1326 1678 1467 839 3521440 49152 1825 2015 38561 = true ∧
    (paid 1326 1678 1467 839 3521440 49152 1915 2143 22856 = true ∧
    paid 1326 1678 1467 839 3521440 49152 2055 2282 853 = true))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann8 :
    ((paid 1467 1856 1595 928 4307872 49152 1690 1896 1109 = true ∧
    paid 1467 1856 1595 928 4307872 49152 1825 2015 15156 = true) ∧
    (paid 1467 1856 1595 928 4307872 49152 1915 2143 41168 = true ∧
    (paid 1467 1856 1595 928 4307872 49152 2055 2282 33338 = true ∧
    paid 1467 1856 1595 928 4307872 49152 2185 2432 6329 = true))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann9 :
    ((paid 1595 2018 1714 1009 5094304 49152 1915 2143 10219 = true ∧
    paid 1595 2018 1714 1009 5094304 49152 2055 2282 36066 = true) ∧
    (paid 1595 2018 1714 1009 5094304 49152 2185 2432 40009 = true ∧
    paid 1595 2018 1714 1009 5094304 49152 2335 2593 9204 = true)) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann10 :
    ((paid 1714 2169 1825 1084 5880736 49152 2055 2282 8327 = true ∧
    paid 1714 2169 1825 1084 5880736 49152 2185 2432 35172 = true) ∧
    (paid 1714 2169 1825 1084 5880736 49152 2335 2593 40200 = true ∧
    paid 1714 2169 1825 1084 5880736 49152 2495 2766 8924 = true)) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann11 :
    ((paid 1825 2309 1930 1154 6667168 49152 2185 2432 9802 = true ∧
    paid 1825 2309 1930 1154 6667168 49152 2335 2593 37052 = true) ∧
    (paid 1825 2309 1930 1154 6667168 49152 2495 2766 37030 = true ∧
    paid 1825 2309 1930 1154 6667168 49152 2685 2952 3194 = true)) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann12 :
    (paid 1930 2442 2029 1220 7453600 49152 2335 2593 14408 = true ∧
    (paid 1930 2442 2029 1220 7453600 49152 2495 2766 41437 = true ∧
    paid 1930 2442 2029 1220 7453600 49152 2685 2952 28092 = true)) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann13 :
    ((paid 2029 2567 2124 1283 8240032 49152 2335 2593 449 = true ∧
    paid 2029 2567 2124 1283 8240032 49152 2495 2766 22140 = true) ∧
    (paid 2029 2567 2124 1283 8240032 49152 2685 2952 43002 = true ∧
    paid 2029 2567 2124 1283 8240032 49152 2870 3153 18681 = true)) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann14 :
    ((paid 2124 2687 2215 1343 9026464 49152 2495 2766 4082 = true ∧
    paid 2124 2687 2215 1343 9026464 49152 2685 2952 29701 = true) ∧
    (paid 2124 2687 2215 1343 9026464 49152 2870 3153 38291 = true ∧
    paid 2124 2687 2215 1343 9026464 49152 3065 3369 6275 = true)) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann15 :
    (paid 2215 2802 2287 1400 9812896 40960 2685 2952 13048 = true ∧
    (paid 2215 2802 2287 1400 9812896 40960 2870 3153 34071 = true ∧
    paid 2215 2802 2287 1400 9812896 40960 3065 3369 21748 = true)) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann16 :
    ((paid 2287 2894 2358 1446 10468256 40960 2685 2952 2177 = true ∧
    paid 2287 2894 2358 1446 10468256 40960 2870 3153 24282 = true) ∧
    (paid 2287 2894 2358 1446 10468256 40960 3065 3369 32545 = true ∧
    paid 2287 2894 2358 1446 10468256 40960 3275 3601 5368 = true)) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann17 :
    ((paid 2358 2983 2426 1491 11123616 40960 2870 3153 15015 = true ∧
    paid 2358 2983 2426 1491 11123616 40960 3065 3369 35824 = true) ∧
    (paid 2358 2983 2426 1491 11123616 40960 3275 3601 19606 = true ∧
    (paid 2358 2983 2426 1491 11123616 40960 3335 3514 11557 = true ∧
    paid 2358 2983 2426 1491 11123616 40960 3425 3603 174 = true))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann18 :
    ((paid 2426 3070 2493 1534 11778976 40960 2870 3153 4393 = true ∧
    (paid 2426 3070 2493 1534 11778976 40960 3065 3369 26954 = true ∧
    paid 2426 3070 2493 1534 11778976 40960 3275 3601 29438 = true)) ∧
    ((paid 2426 3070 2493 1534 11778976 40960 3495 3850 1954 = true ∧
    paid 2426 3070 2493 1534 11778976 40960 3335 3514 22639 = true) ∧
    (paid 2426 3070 2493 1534 11778976 40960 3425 3603 12255 = true ∧
    paid 2426 3070 2493 1534 11778976 40960 3515 3695 385 = true))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann19 :
    ((paid 2493 3154 2558 1576 12434336 40960 3065 3369 19142 = true ∧
    (paid 2493 3154 2558 1576 12434336 40960 3275 3601 37136 = true ∧
    paid 2493 3154 2558 1576 12434336 40960 3495 3850 15126 = true)) ∧
    ((paid 2493 3154 2558 1576 12434336 40960 3335 3514 19380 = true ∧
    paid 2493 3154 2558 1576 12434336 40960 3425 3603 22300 = true) ∧
    (paid 2493 3154 2558 1576 12434336 40960 3515 3695 12457 = true ∧
    paid 2493 3154 2558 1576 12434336 40960 3610 3789 223 = true))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann20 :
    (((paid 2558 3236 2621 1618 13089696 40960 3065 3369 10348 = true ∧
    paid 2558 3236 2621 1618 13089696 40960 3275 3601 31462 = true) ∧
    (paid 2558 3236 2621 1618 13089696 40960 3495 3850 24504 = true ∧
    paid 2558 3236 2621 1618 13089696 40960 3335 3514 17405 = true)) ∧
    ((paid 2558 3236 2621 1618 13089696 40960 3425 3603 18814 = true ∧
    paid 2558 3236 2621 1618 13089696 40960 3515 3695 22005 = true) ∧
    (paid 2558 3236 2621 1618 13089696 40960 3610 3789 11645 = true ∧
    paid 2558 3236 2621 1618 13089696 40960 3695 3887 460 = true))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann21 :
    (((paid 2621 3316 2683 1658 13745056 40960 3065 3369 1839 = true ∧
    paid 2621 3316 2683 1658 13745056 40960 3275 3601 24462 = true) ∧
    (paid 2621 3316 2683 1658 13745056 40960 3495 3850 32611 = true ∧
    paid 2621 3316 2683 1658 13745056 40960 3755 4116 2917 = true)) ∧
    ((paid 2621 3316 2683 1658 13745056 40960 3335 3514 13907 = true ∧
    paid 2621 3316 2683 1658 13745056 40960 3425 3603 16815 = true) ∧
    (paid 2621 3316 2683 1658 13745056 40960 3515 3695 18752 = true ∧
    (paid 2621 3316 2683 1658 13745056 40960 3610 3789 21369 = true ∧
    paid 2621 3316 2683 1658 13745056 40960 3695 3887 11957 = true)))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann22 :
    (((paid 2683 3394 2743 1697 14400416 40960 3275 3601 17729 = true ∧
    paid 2683 3394 2743 1697 14400416 40960 3495 3850 37817 = true) ∧
    (paid 2683 3394 2743 1697 14400416 40960 3755 4116 15045 = true ∧
    paid 2683 3394 2743 1697 14400416 40960 3335 3514 7562 = true)) ∧
    ((paid 2683 3394 2743 1697 14400416 40960 3425 3603 14242 = true ∧
    paid 2683 3394 2743 1697 14400416 40960 3515 3695 16678 = true) ∧
    (paid 2683 3394 2743 1697 14400416 40960 3610 3789 18569 = true ∧
    (paid 2683 3394 2743 1697 14400416 40960 3695 3887 21275 = true ∧
    paid 2683 3394 2743 1697 14400416 40960 3795 3989 9704 = true)))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann23 :
    (((paid 2743 3470 2802 1735 15055776 40960 3275 3601 9750 = true ∧
    paid 2743 3470 2802 1735 15055776 40960 3495 3850 31195 = true) ∧
    (paid 2743 3470 2802 1735 15055776 40960 3755 4116 23227 = true ∧
    (paid 2743 3470 2802 1735 15055776 40960 3335 3514 1106 = true ∧
    paid 2743 3470 2802 1735 15055776 40960 3425 3603 8522 = true))) ∧
    ((paid 2743 3470 2802 1735 15055776 40960 3515 3695 14852 = true ∧
    paid 2743 3470 2802 1735 15055776 40960 3610 3789 16304 = true) ∧
    (paid 2743 3470 2802 1735 15055776 40960 3695 3887 20398 = true ∧
    (paid 2743 3470 2802 1735 15055776 40960 3795 3989 19395 = true ∧
    paid 2743 3470 2802 1735 15055776 40960 3905 4094 5435 = true)))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann24 :
    (((paid 2802 3545 2860 1772 15711136 40960 3275 3601 1963 = true ∧
    paid 2802 3545 2860 1772 15711136 40960 3495 3850 25007 = true) ∧
    (paid 2802 3545 2860 1772 15711136 40960 3755 4116 30257 = true ∧
    (paid 2802 3545 2860 1772 15711136 40960 4015 4401 1957 = true ∧
    paid 2802 3545 2860 1772 15711136 40960 3425 3603 1883 = true))) ∧
    ((paid 2802 3545 2860 1772 15711136 40960 3515 3695 9808 = true ∧
    (paid 2802 3545 2860 1772 15711136 40960 3610 3789 15181 = true ∧
    paid 2802 3545 2860 1772 15711136 40960 3695 3887 17286 = true)) ∧
    (paid 2802 3545 2860 1772 15711136 40960 3795 3989 21462 = true ∧
    (paid 2802 3545 2860 1772 15711136 40960 3905 4094 16356 = true ∧
    paid 2802 3545 2860 1772 15711136 40960 4010 4203 2475 = true)))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann25 :
    (((paid 2860 3618 2917 1809 16366496 40960 3495 3850 19215 = true ∧
    paid 2860 3618 2917 1809 16366496 40960 3755 4116 36388 = true) ∧
    (paid 2860 3618 2917 1809 16366496 40960 4015 4401 13047 = true ∧
    (paid 2860 3618 2917 1809 16366496 40960 3515 3695 3308 = true ∧
    paid 2860 3618 2917 1809 16366496 40960 3610 3789 11092 = true))) ∧
    ((paid 2860 3618 2917 1809 16366496 40960 3695 3887 16306 = true ∧
    paid 2860 3618 2917 1809 16366496 40960 3795 3989 17489 = true) ∧
    (paid 2860 3618 2917 1809 16366496 40960 3905 4094 21626 = true ∧
    (paid 2860 3618 2917 1809 16366496 40960 4010 4203 13596 = true ∧
    paid 2860 3618 2917 1809 16366496 40960 4110 4316 692 = true)))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann26 :
    (((paid 2917 3690 2972 1845 17021856 40960 3495 3850 12536 = true ∧
    paid 2917 3690 2972 1845 17021856 40960 3755 4116 32076 = true) ∧
    (paid 2917 3690 2972 1845 17021856 40960 4015 4401 20757 = true ∧
    (paid 2917 3690 2972 1845 17021856 40960 3515 3695 17 = true ∧
    paid 2917 3690 2972 1845 17021856 40960 3610 3789 5359 = true))) ∧
    ((paid 2917 3690 2972 1845 17021856 40960 3695 3887 12951 = true ∧
    paid 2917 3690 2972 1845 17021856 40960 3795 3989 16281 = true) ∧
    (paid 2917 3690 2972 1845 17021856 40960 3905 4094 17202 = true ∧
    (paid 2917 3690 2972 1845 17021856 40960 4010 4203 21207 = true ∧
    paid 2917 3690 2972 1845 17021856 40960 4110 4316 11112 = true)))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann27 :
    (((paid 2972 3760 3027 1880 17677216 40960 3495 3850 5092 = true ∧
    paid 2972 3760 3027 1880 17677216 40960 3755 4116 27006 = true) ∧
    (paid 2972 3760 3027 1880 17677216 40960 4015 4401 27026 = true ∧
    (paid 2972 3760 3027 1880 17677216 40960 3610 3789 469 = true ∧
    paid 2972 3760 3027 1880 17677216 40960 3695 3887 7774 = true))) ∧
    ((paid 2972 3760 3027 1880 17677216 40960 3795 3989 14516 = true ∧
    paid 2972 3760 3027 1880 17677216 40960 3905 4094 15778 = true) ∧
    (paid 2972 3760 3027 1880 17677216 40960 4010 4203 18583 = true ∧
    (paid 2972 3760 3027 1880 17677216 40960 4110 4316 18931 = true ∧
    paid 2972 3760 3027 1880 17677216 40960 4220 4433 6036 = true)))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann28 :
    (((paid 3027 3830 3081 1914 18332576 40960 3495 3850 281 = true ∧
    paid 3027 3830 3081 1914 18332576 40960 3755 4116 21987 = true) ∧
    (paid 3027 3830 3081 1914 18332576 40960 4015 4401 32928 = true ∧
    (paid 3027 3830 3081 1914 18332576 40960 4310 4706 4079 = true ∧
    paid 3027 3830 3081 1914 18332576 40960 3695 3887 1886 = true))) ∧
    ((paid 3027 3830 3081 1914 18332576 40960 3795 3989 10078 = true ∧
    (paid 3027 3830 3081 1914 18332576 40960 3905 4094 15055 = true ∧
    paid 3027 3830 3081 1914 18332576 40960 4010 4203 16148 = true)) ∧
    (paid 3027 3830 3081 1914 18332576 40960 4110 4316 21801 = true ∧
    (paid 3027 3830 3081 1914 18332576 40960 4220 4433 15529 = true ∧
    paid 3027 3830 3081 1914 18332576 40960 4340 4553 865 = true)))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann29 :
    (((paid 3081 3897 3123 1948 18987936 32768 3755 4116 14093 = true ∧
    paid 3081 3897 3123 1948 18987936 32768 4015 4401 29421 = true) ∧
    (paid 3081 3897 3123 1948 18987936 32768 4310 4706 10527 = true ∧
    (paid 3081 3897 3123 1948 18987936 32768 3795 3989 4328 = true ∧
    paid 3081 3897 3123 1948 18987936 32768 3905 4094 10229 = true))) ∧
    ((paid 3081 3897 3123 1948 18987936 32768 4010 4203 12285 = true ∧
    paid 3081 3897 3123 1948 18987936 32768 4110 4316 14196 = true) ∧
    (paid 3081 3897 3123 1948 18987936 32768 4220 4433 17091 = true ∧
    (paid 3081 3897 3123 1948 18987936 32768 4340 4553 7821 = true ∧
    paid 3081 3897 3123 1948 18987936 32768 4400 4576 835 = true)))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann30 :
    (((paid 3123 3951 3165 1975 19512224 32768 3755 4116 10475 = true ∧
    (paid 3123 3951 3165 1975 19512224 32768 4015 4401 25756 = true ∧
    paid 3123 3951 3165 1975 19512224 32768 4310 4706 14883 = true)) ∧
    (paid 3123 3951 3165 1975 19512224 32768 3795 3989 832 = true ∧
    (paid 3123 3951 3165 1975 19512224 32768 3905 4094 7422 = true ∧
    paid 3123 3951 3165 1975 19512224 32768 4010 4203 11856 = true))) ∧
    ((paid 3123 3951 3165 1975 19512224 32768 4110 4316 13249 = true ∧
    (paid 3123 3951 3165 1975 19512224 32768 4220 4433 17243 = true ∧
    paid 3123 3951 3165 1975 19512224 32768 4340 4553 12711 = true)) ∧
    (paid 3123 3951 3165 1975 19512224 32768 4460 4677 758 = true ∧
    (paid 3123 3951 3165 1975 19512224 32768 4400 4576 7736 = true ∧
    paid 3123 3951 3165 1975 19512224 32768 4450 4625 1611 = true)))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann31 :
    (((paid 3165 4004 3206 2001 20036512 32768 3755 4116 6393 = true ∧
    (paid 3165 4004 3206 2001 20036512 32768 4015 4401 23218 = true ∧
    paid 3165 4004 3206 2001 20036512 32768 4310 4706 18492 = true)) ∧
    (paid 3165 4004 3206 2001 20036512 32768 3905 4094 4128 = true ∧
    (paid 3165 4004 3206 2001 20036512 32768 4010 4203 10194 = true ∧
    paid 3165 4004 3206 2001 20036512 32768 4110 4316 12798 = true))) ∧
    ((paid 3165 4004 3206 2001 20036512 32768 4220 4433 14280 = true ∧
    (paid 3165 4004 3206 2001 20036512 32768 4340 4553 16590 = true ∧
    paid 3165 4004 3206 2001 20036512 32768 4460 4677 7475 = true)) ∧
    (paid 3165 4004 3206 2001 20036512 32768 4400 4576 12448 = true ∧
    (paid 3165 4004 3206 2001 20036512 32768 4450 4625 8415 = true ∧
    paid 3165 4004 3206 2001 20036512 32768 4495 4675 3090 = true)))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann32 :
    (((paid 3206 4056 3246 2027 20560800 32768 3755 4116 2309 = true ∧
    (paid 3206 4056 3246 2027 20560800 32768 4015 4401 20364 = true ∧
    paid 3206 4056 3246 2027 20560800 32768 4310 4706 22025 = true)) ∧
    ((paid 3206 4056 3246 2027 20560800 32768 3905 4094 840 = true ∧
    paid 3206 4056 3246 2027 20560800 32768 4010 4203 7539 = true) ∧
    (paid 3206 4056 3246 2027 20560800 32768 4110 4316 12319 = true ∧
    paid 3206 4056 3246 2027 20560800 32768 4220 4433 13310 = true))) ∧
    ((paid 3206 4056 3246 2027 20560800 32768 4340 4553 17104 = true ∧
    (paid 3206 4056 3246 2027 20560800 32768 4460 4677 12241 = true ∧
    paid 3206 4056 3246 2027 20560800 32768 4585 4806 195 = true)) ∧
    ((paid 3206 4056 3246 2027 20560800 32768 4400 4576 15623 = true ∧
    paid 3206 4056 3246 2027 20560800 32768 4450 4625 12974 = true) ∧
    (paid 3206 4056 3246 2027 20560800 32768 4495 4675 9542 = true ∧
    paid 3206 4056 3246 2027 20560800 32768 4550 4727 3411 = true)))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann33 :
    (((paid 3246 4107 3287 2053 21085088 32768 3755 4116 56 = true ∧
    (paid 3246 4107 3287 2053 21085088 32768 4015 4401 17633 = true ∧
    paid 3246 4107 3287 2053 21085088 32768 4310 4706 25233 = true)) ∧
    ((paid 3246 4107 3287 2053 21085088 32768 4595 5032 4984 = true ∧
    paid 3246 4107 3287 2053 21085088 32768 4010 4203 4500 = true) ∧
    (paid 3246 4107 3287 2053 21085088 32768 4110 4316 10570 = true ∧
    paid 3246 4107 3287 2053 21085088 32768 4220 4433 12824 = true))) ∧
    (((paid 3246 4107 3287 2053 21085088 32768 4340 4553 14046 = true ∧
    paid 3246 4107 3287 2053 21085088 32768 4460 4677 15992 = true) ∧
    (paid 3246 4107 3287 2053 21085088 32768 4585 4806 6303 = true ∧
    paid 3246 4107 3287 2053 21085088 32768 4400 4576 12428 = true)) ∧
    ((paid 3246 4107 3287 2053 21085088 32768 4450 4625 15243 = true ∧
    paid 3246 4107 3287 2053 21085088 32768 4495 4675 13648 = true) ∧
    (paid 3246 4107 3287 2053 21085088 32768 4550 4727 9569 = true ∧
    paid 3246 4107 3287 2053 21085088 32768 4595 4779 4984 = true)))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann34 :
    (((paid 3287 4158 3326 2078 21609376 32768 4015 4401 14809 = true ∧
    (paid 3287 4158 3326 2078 21609376 32768 4310 4706 28281 = true ∧
    paid 3287 4158 3326 2078 21609376 32768 4595 5032 10493 = true)) ∧
    ((paid 3287 4158 3326 2078 21609376 32768 4010 4203 1145 = true ∧
    paid 3287 4158 3326 2078 21609376 32768 4110 4316 8011 = true) ∧
    (paid 3287 4158 3326 2078 21609376 32768 4220 4433 12458 = true ∧
    paid 3287 4158 3326 2078 21609376 32768 4340 4553 13053 = true))) ∧
    (((paid 3287 4158 3326 2078 21609376 32768 4460 4677 17545 = true ∧
    paid 3287 4158 3326 2078 21609376 32768 4585 4806 11216 = true) ∧
    (paid 3287 4158 3326 2078 21609376 32768 4400 4576 11092 = true ∧
    paid 3287 4158 3326 2078 21609376 32768 4450 4625 11965 = true)) ∧
    ((paid 3287 4158 3326 2078 21609376 32768 4495 4675 15235 = true ∧
    paid 3287 4158 3326 2078 21609376 32768 4550 4727 13662 = true) ∧
    (paid 3287 4158 3326 2078 21609376 32768 4595 4779 10493 = true ∧
    paid 3287 4158 3326 2078 21609376 32768 4650 4833 5152 = true)))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann35 :
    ((((paid 3326 4208 3365 2103 22133664 32768 4015 4401 11835 = true ∧
    paid 3326 4208 3365 2103 22133664 32768 4310 4706 26087 = true) ∧
    (paid 3326 4208 3365 2103 22133664 32768 4595 5032 14226 = true ∧
    paid 3326 4208 3365 2103 22133664 32768 4110 4316 5224 = true)) ∧
    ((paid 3326 4208 3365 2103 22133664 32768 4220 4433 11154 = true ∧
    paid 3326 4208 3365 2103 22133664 32768 4340 4553 12587 = true) ∧
    (paid 3326 4208 3365 2103 22133664 32768 4460 4677 14258 = true ∧
    paid 3326 4208 3365 2103 22133664 32768 4585 4806 14874 = true))) ∧
    (((paid 3326 4208 3365 2103 22133664 32768 4715 4939 3854 = true ∧
    paid 3326 4208 3365 2103 22133664 32768 4400 4576 10586 = true) ∧
    (paid 3326 4208 3365 2103 22133664 32768 4450 4625 10915 = true ∧
    paid 3326 4208 3365 2103 22133664 32768 4495 4675 12020 = true)) ∧
    ((paid 3326 4208 3365 2103 22133664 32768 4550 4727 14704 = true ∧
    paid 3326 4208 3365 2103 22133664 32768 4595 4779 14226 = true) ∧
    (paid 3326 4208 3365 2103 22133664 32768 4650 4833 10327 = true ∧
    paid 3326 4208 3365 2103 22133664 32768 4705 4888 5261 = true)))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann36 :
    ((((paid 3365 4257 3404 2128 22657952 32768 4015 4401 8371 = true ∧
    paid 3365 4257 3404 2128 22657952 32768 4310 4706 23576 = true) ∧
    (paid 3365 4257 3404 2128 22657952 32768 4595 5032 17577 = true ∧
    paid 3365 4257 3404 2128 22657952 32768 4110 4316 1894 = true)) ∧
    ((paid 3365 4257 3404 2128 22657952 32768 4220 4433 8727 = true ∧
    paid 3365 4257 3404 2128 22657952 32768 4340 4553 12219 = true) ∧
    (paid 3365 4257 3404 2128 22657952 32768 4460 4677 13127 = true ∧
    paid 3365 4257 3404 2128 22657952 32768 4585 4806 17889 = true))) ∧
    (((paid 3365 4257 3404 2128 22657952 32768 4715 4939 9625 = true ∧
    paid 3365 4257 3404 2128 22657952 32768 4400 4576 10217 = true) ∧
    (paid 3365 4257 3404 2128 22657952 32768 4450 4625 10321 = true ∧
    paid 3365 4257 3404 2128 22657952 32768 4495 4675 10940 = true)) ∧
    ((paid 3365 4257 3404 2128 22657952 32768 4550 4727 11564 = true ∧
    paid 3365 4257 3404 2128 22657952 32768 4595 4779 14841 = true) ∧
    (paid 3365 4257 3404 2128 22657952 32768 4650 4833 14167 = true ∧
    (paid 3365 4257 3404 2128 22657952 32768 4705 4888 10414 = true ∧
    paid 3365 4257 3404 2128 22657952 32768 4765 4944 4511 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann37 :
    ((((paid 3404 4306 3442 2153 23182240 32768 4015 4401 4834 = true ∧
    paid 3404 4306 3442 2153 23182240 32768 4310 4706 21628 = true) ∧
    (paid 3404 4306 3442 2153 23182240 32768 4595 5032 20526 = true ∧
    paid 3404 4306 3442 2153 23182240 32768 4110 4316 55 = true)) ∧
    ((paid 3404 4306 3442 2153 23182240 32768 4220 4433 6265 = true ∧
    paid 3404 4306 3442 2153 23182240 32768 4340 4553 11578 = true) ∧
    (paid 3404 4306 3442 2153 23182240 32768 4460 4677 12598 = true ∧
    (paid 3404 4306 3442 2153 23182240 32768 4585 4806 14898 = true ∧
    paid 3404 4306 3442 2153 23182240 32768 4715 4939 13305 = true)))) ∧
    (((paid 3404 4306 3442 2153 23182240 32768 4850 5077 982 = true ∧
    paid 3404 4306 3442 2153 23182240 32768 4400 4576 10014 = true) ∧
    (paid 3404 4306 3442 2153 23182240 32768 4450 4625 10089 = true ∧
    (paid 3404 4306 3442 2153 23182240 32768 4495 4675 10516 = true ∧
    paid 3404 4306 3442 2153 23182240 32768 4550 4727 10671 = true))) ∧
    ((paid 3404 4306 3442 2153 23182240 32768 4595 4779 11811 = true ∧
    paid 3404 4306 3442 2153 23182240 32768 4650 4833 14629 = true) ∧
    (paid 3404 4306 3442 2153 23182240 32768 4705 4888 13945 = true ∧
    (paid 3404 4306 3442 2153 23182240 32768 4765 4944 9815 = true ∧
    paid 3404 4306 3442 2153 23182240 32768 4815 5002 5091 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann38 :
    ((((paid 3442 4355 3480 2177 23706528 32768 4015 4401 1337 = true ∧
    paid 3442 4355 3480 2177 23706528 32768 4310 4706 19276 = true) ∧
    (paid 3442 4355 3480 2177 23706528 32768 4595 5032 23456 = true ∧
    (paid 3442 4355 3480 2177 23706528 32768 4915 5381 226 = true ∧
    paid 3442 4355 3480 2177 23706528 32768 4220 4433 3204 = true))) ∧
    ((paid 3442 4355 3480 2177 23706528 32768 4340 4553 9645 = true ∧
    paid 3442 4355 3480 2177 23706528 32768 4460 4677 12233 = true) ∧
    (paid 3442 4355 3480 2177 23706528 32768 4585 4806 13372 = true ∧
    (paid 3442 4355 3480 2177 23706528 32768 4715 4939 16505 = true ∧
    paid 3442 4355 3480 2177 23706528 32768 4850 5077 7140 = true)))) ∧
    (((paid 3442 4355 3480 2177 23706528 32768 4400 4576 9583 = true ∧
    paid 3442 4355 3480 2177 23706528 32768 4450 4625 9805 = true) ∧
    (paid 3442 4355 3480 2177 23706528 32768 4495 4675 10181 = true ∧
    (paid 3442 4355 3480 2177 23706528 32768 4550 4727 10194 = true ∧
    paid 3442 4355 3480 2177 23706528 32768 4595 4779 10947 = true))) ∧
    ((paid 3442 4355 3480 2177 23706528 32768 4650 4833 11629 = true ∧
    paid 3442 4355 3480 2177 23706528 32768 4705 4888 14542 = true) ∧
    (paid 3442 4355 3480 2177 23706528 32768 4765 4944 13406 = true ∧
    (paid 3442 4355 3480 2177 23706528 32768 4815 5002 10002 = true ∧
    paid 3442 4355 3480 2177 23706528 32768 4880 5061 3528 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann39 :
    ((((paid 3480 4403 3518 2201 24230816 32768 4310 4706 16869 = true ∧
    paid 3480 4403 3518 2201 24230816 32768 4595 5032 26373 = true) ∧
    (paid 3480 4403 3518 2201 24230816 32768 4915 5381 5969 = true ∧
    (paid 3480 4403 3518 2201 24230816 32768 4220 4433 518 = true ∧
    paid 3480 4403 3518 2201 24230816 32768 4340 4553 7278 = true))) ∧
    ((paid 3480 4403 3518 2201 24230816 32768 4460 4677 11908 = true ∧
    paid 3480 4403 3518 2201 24230816 32768 4585 4806 12687 = true) ∧
    (paid 3480 4403 3518 2201 24230816 32768 4715 4939 16696 = true ∧
    (paid 3480 4403 3518 2201 24230816 32768 4850 5077 11339 = true ∧
    paid 3480 4403 3518 2201 24230816 32768 4400 4576 7961 = true)))) ∧
    (((paid 3480 4403 3518 2201 24230816 32768 4450 4625 9420 = true ∧
    paid 3480 4403 3518 2201 24230816 32768 4495 4675 9969 = true) ∧
    (paid 3480 4403 3518 2201 24230816 32768 4550 4727 9948 = true ∧
    (paid 3480 4403 3518 2201 24230816 32768 4595 4779 10462 = true ∧
    paid 3480 4403 3518 2201 24230816 32768 4650 4833 10806 = true))) ∧
    ((paid 3480 4403 3518 2201 24230816 32768 4705 4888 11609 = true ∧
    paid 3480 4403 3518 2201 24230816 32768 4765 4944 14457 = true) ∧
    (paid 3480 4403 3518 2201 24230816 32768 4815 5002 13681 = true ∧
    (paid 3480 4403 3518 2201 24230816 32768 4880 5061 9147 = true ∧
    paid 3480 4403 3518 2201 24230816 32768 4935 5121 3316 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann40 :
    ((((paid 3518 4450 3555 2225 24755104 32768 4310 4706 14500 = true ∧
    paid 3518 4450 3555 2225 24755104 32768 4595 5032 28829 = true) ∧
    (paid 3518 4450 3555 2225 24755104 32768 4915 5381 10304 = true ∧
    (paid 3518 4450 3555 2225 24755104 32768 4340 4553 4753 = true ∧
    paid 3518 4450 3555 2225 24755104 32768 4460 4677 10722 = true))) ∧
    ((paid 3518 4450 3555 2225 24755104 32768 4585 4806 12221 = true ∧
    paid 3518 4450 3555 2225 24755104 32768 4715 4939 13727 = true) ∧
    (paid 3518 4450 3555 2225 24755104 32768 4850 5077 14529 = true ∧
    (paid 3518 4450 3555 2225 24755104 32768 4985 5219 3614 = true ∧
    paid 3518 4450 3555 2225 24755104 32768 4400 4576 5800 = true)))) ∧
    (((paid 3518 4450 3555 2225 24755104 32768 4450 4625 8002 = true ∧
    paid 3518 4450 3555 2225 24755104 32768 4495 4675 9589 = true) ∧
    (paid 3518 4450 3555 2225 24755104 32768 4550 4727 9673 = true ∧
    (paid 3518 4450 3555 2225 24755104 32768 4595 4779 10161 = true ∧
    paid 3518 4450 3555 2225 24755104 32768 4650 4833 10301 = true))) ∧
    ((paid 3518 4450 3555 2225 24755104 32768 4705 4888 10630 = true ∧
    (paid 3518 4450 3555 2225 24755104 32768 4765 4944 11356 = true ∧
    paid 3518 4450 3555 2225 24755104 32768 4815 5002 14992 = true)) ∧
    (paid 3518 4450 3555 2225 24755104 32768 4880 5061 12688 = true ∧
    (paid 3518 4450 3555 2225 24755104 32768 4935 5121 8819 = true ∧
    paid 3518 4450 3555 2225 24755104 32768 4990 5183 2975 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann41 :
    ((((paid 3555 4497 3591 2248 25279392 32768 4310 4706 12077 = true ∧
    paid 3555 4497 3591 2248 25279392 32768 4595 5032 27195 = true) ∧
    (paid 3555 4497 3591 2248 25279392 32768 4915 5381 13690 = true ∧
    (paid 3555 4497 3591 2248 25279392 32768 4340 4553 1757 = true ∧
    paid 3555 4497 3591 2248 25279392 32768 4460 4677 8560 = true))) ∧
    ((paid 3555 4497 3591 2248 25279392 32768 4585 4806 12024 = true ∧
    (paid 3555 4497 3591 2248 25279392 32768 4715 4939 12910 = true ∧
    paid 3555 4497 3591 2248 25279392 32768 4850 5077 17461 = true)) ∧
    (paid 3555 4497 3591 2248 25279392 32768 4985 5219 8961 = true ∧
    (paid 3555 4497 3591 2248 25279392 32768 4400 4576 3161 = true ∧
    paid 3555 4497 3591 2248 25279392 32768 4450 4625 5791 = true)))) ∧
    (((paid 3555 4497 3591 2248 25279392 32768 4495 4675 8078 = true ∧
    paid 3555 4497 3591 2248 25279392 32768 4550 4727 9422 = true) ∧
    (paid 3555 4497 3591 2248 25279392 32768 4595 4779 9993 = true ∧
    (paid 3555 4497 3591 2248 25279392 32768 4650 4833 10106 = true ∧
    paid 3555 4497 3591 2248 25279392 32768 4705 4888 10283 = true))) ∧
    ((paid 3555 4497 3591 2248 25279392 32768 4765 4944 10446 = true ∧
    (paid 3555 4497 3591 2248 25279392 32768 4815 5002 11848 = true ∧
    paid 3555 4497 3591 2248 25279392 32768 4880 5061 14815 = true)) ∧
    (paid 3555 4497 3591 2248 25279392 32768 4935 5121 12401 = true ∧
    (paid 3555 4497 3591 2248 25279392 32768 4990 5183 8595 = true ∧
    paid 3555 4497 3591 2248 25279392 32768 5055 5246 1526 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann42 :
    ((((paid 3591 4543 3628 2271 25803680 32768 4310 4706 9104 = true ∧
    (paid 3591 4543 3628 2271 25803680 32768 4595 5032 24598 = true ∧
    paid 3591 4543 3628 2271 25803680 32768 4915 5381 16566 = true)) ∧
    (paid 3591 4543 3628 2271 25803680 32768 4340 4553 56 = true ∧
    (paid 3591 4543 3628 2271 25803680 32768 4460 4677 6369 = true ∧
    paid 3591 4543 3628 2271 25803680 32768 4585 4806 11583 = true))) ∧
    ((paid 3591 4543 3628 2271 25803680 32768 4715 4939 12285 = true ∧
    (paid 3591 4543 3628 2271 25803680 32768 4850 5077 14963 = true ∧
    paid 3591 4543 3628 2271 25803680 32768 4985 5219 12327 = true)) ∧
    (paid 3591 4543 3628 2271 25803680 32768 5125 5366 160 = true ∧
    (paid 3591 4543 3628 2271 25803680 32768 4400 4576 581 = true ∧
    paid 3591 4543 3628 2271 25803680 32768 4450 4625 3275 = true)))) ∧
    (((paid 3591 4543 3628 2271 25803680 32768 4495 4675 5960 = true ∧
    (paid 3591 4543 3628 2271 25803680 32768 4550 4727 8185 = true ∧
    paid 3591 4543 3628 2271 25803680 32768 4595 4779 9696 = true)) ∧
    (paid 3591 4543 3628 2271 25803680 32768 4650 4833 9817 = true ∧
    (paid 3591 4543 3628 2271 25803680 32768 4705 4888 9923 = true ∧
    paid 3591 4543 3628 2271 25803680 32768 4765 4944 9920 = true))) ∧
    ((paid 3591 4543 3628 2271 25803680 32768 4815 5002 10821 = true ∧
    (paid 3591 4543 3628 2271 25803680 32768 4880 5061 11714 = true ∧
    paid 3591 4543 3628 2271 25803680 32768 4935 5121 15034 = true)) ∧
    (paid 3591 4543 3628 2271 25803680 32768 4990 5183 12011 = true ∧
    (paid 3591 4543 3628 2271 25803680 32768 5055 5246 7336 = true ∧
    paid 3591 4543 3628 2271 25803680 32768 5120 5310 434 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann43 :
    ((((paid 3628 4589 3664 2294 26327968 32768 4310 4706 6085 = true ∧
    paid 3628 4589 3664 2294 26327968 32768 4595 5032 22703 = true) ∧
    (paid 3628 4589 3664 2294 26327968 32768 4915 5381 19329 = true ∧
    (paid 3628 4589 3664 2294 26327968 32768 4460 4677 3711 = true ∧
    paid 3628 4589 3664 2294 26327968 32768 4585 4806 9968 = true))) ∧
    ((paid 3628 4589 3664 2294 26327968 32768 4715 4939 11949 = true ∧
    (paid 3628 4589 3664 2294 26327968 32768 4850 5077 13243 = true ∧
    paid 3628 4589 3664 2294 26327968 32768 4985 5219 15445 = true)) ∧
    (paid 3628 4589 3664 2294 26327968 32768 5125 5366 5592 = true ∧
    (paid 3628 4589 3664 2294 26327968 32768 4450 4625 706 = true ∧
    paid 3628 4589 3664 2294 26327968 32768 4495 4675 3533 = true)))) ∧
    (((paid 3628 4589 3664 2294 26327968 32768 4550 4727 6148 = true ∧
    paid 3628 4589 3664 2294 26327968 32768 4595 4779 8417 = true) ∧
    (paid 3628 4589 3664 2294 26327968 32768 4650 4833 9510 = true ∧
    (paid 3628 4589 3664 2294 26327968 32768 4705 4888 9739 = true ∧
    paid 3628 4589 3664 2294 26327968 32768 4765 4944 9648 = true))) ∧
    ((paid 3628 4589 3664 2294 26327968 32768 4815 5002 10338 = true ∧
    (paid 3628 4589 3664 2294 26327968 32768 4880 5061 10491 = true ∧
    paid 3628 4589 3664 2294 26327968 32768 4935 5121 12232 = true)) ∧
    (paid 3628 4589 3664 2294 26327968 32768 4990 5183 15146 = true ∧
    (paid 3628 4589 3664 2294 26327968 32768 5055 5246 11138 = true ∧
    paid 3628 4589 3664 2294 26327968 32768 5120 5310 6123 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann44 :
    ((((paid 3664 4635 3699 2317 26852256 32768 4310 4706 3004 = true ∧
    paid 3664 4635 3699 2317 26852256 32768 4595 5032 20516 = true) ∧
    (paid 3664 4635 3699 2317 26852256 32768 4915 5381 21860 = true ∧
    (paid 3664 4635 3699 2317 26852256 32768 4460 4677 1003 = true ∧
    paid 3664 4635 3699 2317 26852256 32768 4585 4806 7946 = true))) ∧
    ((paid 3664 4635 3699 2317 26852256 32768 4715 4939 11674 = true ∧
    (paid 3664 4635 3699 2317 26852256 32768 4850 5077 12477 = true ∧
    paid 3664 4635 3699 2317 26852256 32768 4985 5219 17499 = true)) ∧
    (paid 3664 4635 3699 2317 26852256 32768 5125 5366 9667 = true ∧
    (paid 3664 4635 3699 2317 26852256 32768 4495 4675 891 = true ∧
    paid 3664 4635 3699 2317 26852256 32768 4550 4727 3847 = true)))) ∧
    (((paid 3664 4635 3699 2317 26852256 32768 4595 4779 6392 = true ∧
    paid 3664 4635 3699 2317 26852256 32768 4650 4833 8601 = true) ∧
    (paid 3664 4635 3699 2317 26852256 32768 4705 4888 9429 = true ∧
    (paid 3664 4635 3699 2317 26852256 32768 4765 4944 9448 = true ∧
    paid 3664 4635 3699 2317 26852256 32768 4815 5002 9967 = true))) ∧
    ((paid 3664 4635 3699 2317 26852256 32768 4880 5061 9916 = true ∧
    (paid 3664 4635 3699 2317 26852256 32768 4935 5121 10814 = true ∧
    paid 3664 4635 3699 2317 26852256 32768 4990 5183 13260 = true)) ∧
    (paid 3664 4635 3699 2317 26852256 32768 5055 5246 14169 = true ∧
    (paid 3664 4635 3699 2317 26852256 32768 5120 5310 10008 = true ∧
    paid 3664 4635 3699 2317 26852256 32768 5185 5376 4245 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann45 :
    ((((paid 3699 4680 3735 2339 27376544 32768 4310 4706 423 = true ∧
    paid 3699 4680 3735 2339 27376544 32768 4595 5032 18429 = true) ∧
    (paid 3699 4680 3735 2339 27376544 32768 4915 5381 24404 = true ∧
    (paid 3699 4680 3735 2339 27376544 32768 5270 5754 500 = true ∧
    paid 3699 4680 3735 2339 27376544 32768 4585 4806 5822 = true))) ∧
    ((paid 3699 4680 3735 2339 27376544 32768 4715 4939 11243 = true ∧
    (paid 3699 4680 3735 2339 27376544 32768 4850 5077 12061 = true ∧
    paid 3699 4680 3735 2339 27376544 32768 4985 5219 14469 = true)) ∧
    (paid 3699 4680 3735 2339 27376544 32768 5125 5366 12908 = true ∧
    (paid 3699 4680 3735 2339 27376544 32768 5275 5518 204 = true ∧
    paid 3699 4680 3735 2339 27376544 32768 4550 4727 1193 = true)))) ∧
    (((paid 3699 4680 3735 2339 27376544 32768 4595 4779 4236 = true ∧
    (paid 3699 4680 3735 2339 27376544 32768 4650 4833 6731 = true ∧
    paid 3699 4680 3735 2339 27376544 32768 4705 4888 8842 = true)) ∧
    (paid 3699 4680 3735 2339 27376544 32768 4765 4944 9193 = true ∧
    (paid 3699 4680 3735 2339 27376544 32768 4815 5002 9817 = true ∧
    paid 3699 4680 3735 2339 27376544 32768 4880 5061 9645 = true))) ∧
    ((paid 3699 4680 3735 2339 27376544 32768 4935 5121 10202 = true ∧
    (paid 3699 4680 3735 2339 27376544 32768 4990 5183 11291 = true ∧
    paid 3699 4680 3735 2339 27376544 32768 5055 5246 14112 = true)) ∧
    (paid 3699 4680 3735 2339 27376544 32768 5120 5310 13202 = true ∧
    (paid 3699 4680 3735 2339 27376544 32768 5185 5376 8919 = true ∧
    paid 3699 4680 3735 2339 27376544 32768 5245 5443 2922 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann46 :
    ((((paid 3735 4724 3769 2362 27900832 32768 4595 5032 16524 = true ∧
    paid 3735 4724 3769 2362 27900832 32768 4915 5381 26755 = true) ∧
    (paid 3735 4724 3769 2362 27900832 32768 5270 5754 5987 = true ∧
    (paid 3735 4724 3769 2362 27900832 32768 4585 4806 3286 = true ∧
    paid 3735 4724 3769 2362 27900832 32768 4715 4939 9733 = true))) ∧
    ((paid 3735 4724 3769 2362 27900832 32768 4850 5077 11802 = true ∧
    (paid 3735 4724 3769 2362 27900832 32768 4985 5219 13116 = true ∧
    paid 3735 4724 3769 2362 27900832 32768 5125 5366 15644 = true)) ∧
    (paid 3735 4724 3769 2362 27900832 32768 5275 5518 5488 = true ∧
    (paid 3735 4724 3769 2362 27900832 32768 4550 4727 3 = true ∧
    paid 3735 4724 3769 2362 27900832 32768 4595 4779 1628 = true)))) ∧
    (((paid 3735 4724 3769 2362 27900832 32768 4650 4833 4724 = true ∧
    (paid 3735 4724 3769 2362 27900832 32768 4705 4888 7144 = true ∧
    paid 3735 4724 3769 2362 27900832 32768 4765 4944 8927 = true)) ∧
    (paid 3735 4724 3769 2362 27900832 32768 4815 5002 9590 = true ∧
    (paid 3735 4724 3769 2362 27900832 32768 4880 5061 9452 = true ∧
    paid 3735 4724 3769 2362 27900832 32768 4935 5121 9827 = true))) ∧
    ((paid 3735 4724 3769 2362 27900832 32768 4990 5183 10537 = true ∧
    (paid 3735 4724 3769 2362 27900832 32768 5055 5246 11339 = true ∧
    paid 3735 4724 3769 2362 27900832 32768 5120 5310 14700 = true)) ∧
    (paid 3735 4724 3769 2362 27900832 32768 5185 5376 12160 = true ∧
    (paid 3735 4724 3769 2362 27900832 32768 5245 5443 8136 = true ∧
    paid 3735 4724 3769 2362 27900832 32768 5315 5511 826 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann47 :
    ((((paid 3769 4768 3795 2384 28425120 24576 4595 5032 10979 = true ∧
    paid 3769 4768 3795 2384 28425120 24576 4915 5381 21545 = true) ∧
    (paid 3769 4768 3795 2384 28425120 24576 5270 5754 7088 = true ∧
    (paid 3769 4768 3795 2384 28425120 24576 4585 4806 803 = true ∧
    paid 3769 4768 3795 2384 28425120 24576 4715 4939 6057 = true))) ∧
    ((paid 3769 4768 3795 2384 28425120 24576 4850 5077 8634 = true ∧
    (paid 3769 4768 3795 2384 28425120 24576 4985 5219 9399 = true ∧
    paid 3769 4768 3795 2384 28425120 24576 5125 5366 13425 = true)) ∧
    (paid 3769 4768 3795 2384 28425120 24576 5275 5518 6824 = true ∧
    (paid 3769 4768 3795 2384 28425120 24576 4595 4779 61 = true ∧
    paid 3769 4768 3795 2384 28425120 24576 4650 4833 1975 = true)))) ∧
    (((paid 3769 4768 3795 2384 28425120 24576 4705 4888 4178 = true ∧
    paid 3769 4768 3795 2384 28425120 24576 4765 4944 5848 = true) ∧
    (paid 3769 4768 3795 2384 28425120 24576 4815 5002 6960 = true ∧
    (paid 3769 4768 3795 2384 28425120 24576 4880 5061 6912 = true ∧
    paid 3769 4768 3795 2384 28425120 24576 4935 5121 7207 = true))) ∧
    ((paid 3769 4768 3795 2384 28425120 24576 4990 5183 7611 = true ∧
    (paid 3769 4768 3795 2384 28425120 24576 5055 5246 7897 = true ∧
    paid 3769 4768 3795 2384 28425120 24576 5120 5310 8926 = true)) ∧
    (paid 3769 4768 3795 2384 28425120 24576 5185 5376 11005 = true ∧
    (paid 3769 4768 3795 2384 28425120 24576 5245 5443 8305 = true ∧
    paid 3769 4768 3795 2384 28425120 24576 5315 5511 4375 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann48 :
    ((((paid 3795 4801 3821 2400 28818336 24576 4595 5032 9774 = true ∧
    paid 3795 4801 3821 2400 28818336 24576 4915 5381 21275 = true) ∧
    (paid 3795 4801 3821 2400 28818336 24576 5270 5754 8742 = true ∧
    (paid 3795 4801 3821 2400 28818336 24576 4585 4806 14 = true ∧
    paid 3795 4801 3821 2400 28818336 24576 4715 4939 4958 = true))) ∧
    ((paid 3795 4801 3821 2400 28818336 24576 4850 5077 8491 = true ∧
    (paid 3795 4801 3821 2400 28818336 24576 4985 5219 9160 = true ∧
    paid 3795 4801 3821 2400 28818336 24576 5125 5366 11587 = true)) ∧
    (paid 3795 4801 3821 2400 28818336 24576 5275 5518 8518 = true ∧
    (paid 3795 4801 3821 2400 28818336 24576 4650 4833 539 = true ∧
    paid 3795 4801 3821 2400 28818336 24576 4705 4888 2873 = true)))) ∧
    (((paid 3795 4801 3821 2400 28818336 24576 4765 4944 4801 = true ∧
    paid 3795 4801 3821 2400 28818336 24576 4815 5002 6587 = true) ∧
    (paid 3795 4801 3821 2400 28818336 24576 4880 5061 6796 = true ∧
    (paid 3795 4801 3821 2400 28818336 24576 4935 5121 7123 = true ∧
    paid 3795 4801 3821 2400 28818336 24576 4990 5183 7497 = true))) ∧
    ((paid 3795 4801 3821 2400 28818336 24576 5055 5246 7641 = true ∧
    (paid 3795 4801 3821 2400 28818336 24576 5120 5310 8099 = true ∧
    paid 3795 4801 3821 2400 28818336 24576 5185 5376 10422 = true)) ∧
    (paid 3795 4801 3821 2400 28818336 24576 5245 5443 9875 = true ∧
    (paid 3795 4801 3821 2400 28818336 24576 5315 5511 6542 = true ∧
    paid 3795 4801 3821 2400 28818336 24576 5385 5581 1109 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann49 :
    ((((paid 3821 4834 3847 2417 29211552 24576 4595 5032 8501 = true ∧
    paid 3821 4834 3847 2417 29211552 24576 4915 5381 19104 = true) ∧
    (paid 3821 4834 3847 2417 29211552 24576 5270 5754 10441 = true ∧
    (paid 3821 4834 3847 2417 29211552 24576 4715 4939 3736 = true ∧
    paid 3821 4834 3847 2417 29211552 24576 4850 5077 8092 = true))) ∧
    ((paid 3821 4834 3847 2417 29211552 24576 4985 5219 8912 = true ∧
    paid 3821 4834 3847 2417 29211552 24576 5125 5366 10300 = true) ∧
    (paid 3821 4834 3847 2417 29211552 24576 5275 5518 10233 = true ∧
    (paid 3821 4834 3847 2417 29211552 24576 5420 5675 1234 = true ∧
    paid 3821 4834 3847 2417 29211552 24576 4705 4888 1489 = true)))) ∧
    (((paid 3821 4834 3847 2417 29211552 24576 4765 4944 3747 = true ∧
    paid 3821 4834 3847 2417 29211552 24576 4815 5002 5590 = true) ∧
    (paid 3821 4834 3847 2417 29211552 24576 4880 5061 6650 = true ∧
    (paid 3821 4834 3847 2417 29211552 24576 4935 5121 6996 = true ∧
    paid 3821 4834 3847 2417 29211552 24576 4990 5183 7341 = true))) ∧
    ((paid 3821 4834 3847 2417 29211552 24576 5055 5246 7369 = true ∧
    (paid 3821 4834 3847 2417 29211552 24576 5120 5310 7645 = true ∧
    paid 3821 4834 3847 2417 29211552 24576 5185 5376 8607 = true)) ∧
    (paid 3821 4834 3847 2417 29211552 24576 5245 5443 11483 = true ∧
    (paid 3821 4834 3847 2417 29211552 24576 5315 5511 8415 = true ∧
    paid 3821 4834 3847 2417 29211552 24576 5385 5581 4613 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann50 :
    ((((paid 3847 4866 3872 2433 29604768 24576 4595 5032 6949 = true ∧
    paid 3847 4866 3872 2433 29604768 24576 4915 5381 18232 = true) ∧
    (paid 3847 4866 3872 2433 29604768 24576 5270 5754 11854 = true ∧
    (paid 3847 4866 3872 2433 29604768 24576 4715 4939 2325 = true ∧
    paid 3847 4866 3872 2433 29604768 24576 4850 5077 7187 = true))) ∧
    ((paid 3847 4866 3872 2433 29604768 24576 4985 5219 8755 = true ∧
    (paid 3847 4866 3872 2433 29604768 24576 5125 5366 9767 = true ∧
    paid 3847 4866 3872 2433 29604768 24576 5275 5518 11646 = true)) ∧
    (paid 3847 4866 3872 2433 29604768 24576 5420 5675 4677 = true ∧
    (paid 3847 4866 3872 2433 29604768 24576 4705 4888 258 = true ∧
    paid 3847 4866 3872 2433 29604768 24576 4765 4944 2507 = true)))) ∧
    (((paid 3847 4866 3872 2433 29604768 24576 4815 5002 4602 = true ∧
    paid 3847 4866 3872 2433 29604768 24576 4880 5061 6286 = true) ∧
    (paid 3847 4866 3872 2433 29604768 24576 4935 5121 6840 = true ∧
    (paid 3847 4866 3872 2433 29604768 24576 4990 5183 7229 = true ∧
    paid 3847 4866 3872 2433 29604768 24576 5055 5246 7239 = true))) ∧
    ((paid 3847 4866 3872 2433 29604768 24576 5120 5310 7443 = true ∧
    (paid 3847 4866 3872 2433 29604768 24576 5185 5376 7963 = true ∧
    paid 3847 4866 3872 2433 29604768 24576 5245 5443 10126 = true)) ∧
    (paid 3847 4866 3872 2433 29604768 24576 5315 5511 9972 = true ∧
    (paid 3847 4866 3872 2433 29604768 24576 5385 5581 6704 = true ∧
    paid 3847 4866 3872 2433 29604768 24576 5450 5652 1887 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann51 :
    ((((paid 3872 4899 3898 2449 29997984 24576 4595 5032 5477 = true ∧
    paid 3872 4899 3898 2449 29997984 24576 4915 5381 17573 = true) ∧
    (paid 3872 4899 3898 2449 29997984 24576 5270 5754 13083 = true ∧
    (paid 3872 4899 3898 2449 29997984 24576 4715 4939 898 = true ∧
    paid 3872 4899 3898 2449 29997984 24576 4850 5077 6165 = true))) ∧
    ((paid 3872 4899 3898 2449 29997984 24576 4985 5219 8737 = true ∧
    paid 3872 4899 3898 2449 29997984 24576 5125 5366 9441 = true) ∧
    (paid 3872 4899 3898 2449 29997984 24576 5275 5518 12885 = true ∧
    (paid 3872 4899 3898 2449 29997984 24576 5420 5675 6602 = true ∧
    paid 3872 4899 3898 2449 29997984 24576 4765 4944 1079 = true)))) ∧
    (((paid 3872 4899 3898 2449 29997984 24576 4815 5002 3527 = true ∧
    paid 3872 4899 3898 2449 29997984 24576 4880 5061 5355 = true) ∧
    (paid 3872 4899 3898 2449 29997984 24576 4935 5121 6762 = true ∧
    (paid 3872 4899 3898 2449 29997984 24576 4990 5183 7191 = true ∧
    paid 3872 4899 3898 2449 29997984 24576 5055 5246 7203 = true))) ∧
    ((paid 3872 4899 3898 2449 29997984 24576 5120 5310 7272 = true ∧
    (paid 3872 4899 3898 2449 29997984 24576 5185 5376 7595 = true ∧
    paid 3872 4899 3898 2449 29997984 24576 5245 5443 8715 = true)) ∧
    (paid 3872 4899 3898 2449 29997984 24576 5315 5511 11278 = true ∧
    (paid 3872 4899 3898 2449 29997984 24576 5385 5581 8280 = true ∧
    paid 3872 4899 3898 2449 29997984 24576 5450 5652 4867 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann52 :
    ((((paid 3898 4931 3923 2465 30391200 24576 4595 5032 3963 = true ∧
    paid 3898 4931 3923 2465 30391200 24576 4915 5381 16540 = true) ∧
    (paid 3898 4931 3923 2465 30391200 24576 5270 5754 14437 = true ∧
    (paid 3898 4931 3923 2465 30391200 24576 4715 4939 40 = true ∧
    paid 3898 4931 3923 2465 30391200 24576 4850 5077 5130 = true))) ∧
    ((paid 3898 4931 3923 2465 30391200 24576 4985 5219 8542 = true ∧
    (paid 3898 4931 3923 2465 30391200 24576 5125 5366 9228 = true ∧
    paid 3898 4931 3923 2465 30391200 24576 5275 5518 12090 = true)) ∧
    (paid 3898 4931 3923 2465 30391200 24576 5420 5675 8358 = true ∧
    (paid 3898 4931 3923 2465 30391200 24576 4765 4944 103 = true ∧
    paid 3898 4931 3923 2465 30391200 24576 4815 5002 2200 = true)))) ∧
    (((paid 3898 4931 3923 2465 30391200 24576 4880 5061 4337 = true ∧
    paid 3898 4931 3923 2465 30391200 24576 4935 5121 6141 = true) ∧
    (paid 3898 4931 3923 2465 30391200 24576 4990 5183 6981 = true ∧
    (paid 3898 4931 3923 2465 30391200 24576 5055 5246 7086 = true ∧
    paid 3898 4931 3923 2465 30391200 24576 5120 5310 7159 = true))) ∧
    ((paid 3898 4931 3923 2465 30391200 24576 5185 5376 7403 = true ∧
    (paid 3898 4931 3923 2465 30391200 24576 5245 5443 8091 = true ∧
    paid 3898 4931 3923 2465 30391200 24576 5315 5511 9753 = true)) ∧
    (paid 3898 4931 3923 2465 30391200 24576 5385 5581 9901 = true ∧
    (paid 3898 4931 3923 2465 30391200 24576 5450 5652 6950 = true ∧
    paid 3898 4931 3923 2465 30391200 24576 5520 5725 1938 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann53 :
    ((((paid 3923 4962 3948 2481 30784416 24576 4595 5032 2452 = true ∧
    paid 3923 4962 3948 2481 30784416 24576 4915 5381 15470 = true) ∧
    (paid 3923 4962 3948 2481 30784416 24576 5270 5754 15609 = true ∧
    (paid 3923 4962 3948 2481 30784416 24576 4850 5077 4058 = true ∧
    paid 3923 4962 3948 2481 30784416 24576 4985 5219 8280 = true))) ∧
    ((paid 3923 4962 3948 2481 30784416 24576 5125 5366 9017 = true ∧
    paid 3923 4962 3948 2481 30784416 24576 5275 5518 10309 = true) ∧
    (paid 3923 4962 3948 2481 30784416 24576 5420 5675 9805 = true ∧
    (paid 3923 4962 3948 2481 30784416 24576 4815 5002 857 = true ∧
    paid 3923 4962 3948 2481 30784416 24576 4880 5061 3291 = true)))) ∧
    (((paid 3923 4962 3948 2481 30784416 24576 4935 5121 5176 = true ∧
    paid 3923 4962 3948 2481 30784416 24576 4990 5183 6811 = true) ∧
    (paid 3923 4962 3948 2481 30784416 24576 5055 5246 6968 = true ∧
    (paid 3923 4962 3948 2481 30784416 24576 5120 5310 7094 = true ∧
    paid 3923 4962 3948 2481 30784416 24576 5185 5376 7200 = true))) ∧
    ((paid 3923 4962 3948 2481 30784416 24576 5245 5443 7746 = true ∧
    paid 3923 4962 3948 2481 30784416 24576 5315 5511 8428 = true) ∧
    (paid 3923 4962 3948 2481 30784416 24576 5385 5581 11204 = true ∧
    (paid 3923 4962 3948 2481 30784416 24576 5450 5652 8482 = true ∧
    paid 3923 4962 3948 2481 30784416 24576 5520 5725 4964 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann54 :
    ((((paid 3948 4994 3973 2497 31177632 24576 4595 5032 912 = true ∧
    paid 3948 4994 3973 2497 31177632 24576 4915 5381 14410 = true) ∧
    (paid 3948 4994 3973 2497 31177632 24576 5270 5754 16958 = true ∧
    (paid 3948 4994 3973 2497 31177632 24576 4850 5077 2709 = true ∧
    paid 3948 4994 3973 2497 31177632 24576 4985 5219 7448 = true))) ∧
    ((paid 3948 4994 3973 2497 31177632 24576 5125 5366 8770 = true ∧
    (paid 3948 4994 3973 2497 31177632 24576 5275 5518 9779 = true ∧
    paid 3948 4994 3973 2497 31177632 24576 5420 5675 11321 = true)) ∧
    (paid 3948 4994 3973 2497 31177632 24576 5585 5837 2609 = true ∧
    (paid 3948 4994 3973 2497 31177632 24576 4815 5002 41 = true ∧
    paid 3948 4994 3973 2497 31177632 24576 4880 5061 1997 = true)))) ∧
    (((paid 3948 4994 3973 2497 31177632 24576 4935 5121 4244 = true ∧
    paid 3948 4994 3973 2497 31177632 24576 4990 5183 6084 = true) ∧
    (paid 3948 4994 3973 2497 31177632 24576 5055 5246 6781 = true ∧
    (paid 3948 4994 3973 2497 31177632 24576 5120 5310 6904 = true ∧
    paid 3948 4994 3973 2497 31177632 24576 5185 5376 7041 = true))) ∧
    ((paid 3948 4994 3973 2497 31177632 24576 5245 5443 7531 = true ∧
    (paid 3948 4994 3973 2497 31177632 24576 5315 5511 7931 = true ∧
    paid 3948 4994 3973 2497 31177632 24576 5385 5581 9641 = true)) ∧
    (paid 3948 4994 3973 2497 31177632 24576 5450 5652 10093 = true ∧
    (paid 3948 4994 3973 2497 31177632 24576 5520 5725 6886 = true ∧
    paid 3948 4994 3973 2497 31177632 24576 5595 5799 1499 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann55 :
    ((((paid 3973 5026 3997 2512 31570848 24576 4595 5032 30 = true ∧
    paid 3973 5026 3997 2512 31570848 24576 4915 5381 13469 = true) ∧
    (paid 3973 5026 3997 2512 31570848 24576 5270 5754 18081 = true ∧
    (paid 3973 5026 3997 2512 31570848 24576 5650 6152 65 = true ∧
    paid 3973 5026 3997 2512 31570848 24576 4850 5077 1360 = true))) ∧
    ((paid 3973 5026 3997 2512 31570848 24576 4985 5219 6486 = true ∧
    (paid 3973 5026 3997 2512 31570848 24576 5125 5366 8776 = true ∧
    paid 3973 5026 3997 2512 31570848 24576 5275 5518 9368 = true)) ∧
    (paid 3973 5026 3997 2512 31570848 24576 5420 5675 12471 = true ∧
    (paid 3973 5026 3997 2512 31570848 24576 5585 5837 5244 = true ∧
    paid 3973 5026 3997 2512 31570848 24576 4880 5061 685 = true)))) ∧
    (((paid 3973 5026 3997 2512 31570848 24576 4935 5121 3155 = true ∧
    paid 3973 5026 3997 2512 31570848 24576 4990 5183 5116 = true) ∧
    (paid 3973 5026 3997 2512 31570848 24576 5055 5246 6695 = true ∧
    (paid 3973 5026 3997 2512 31570848 24576 5120 5310 6823 = true ∧
    paid 3973 5026 3997 2512 31570848 24576 5185 5376 7054 = true))) ∧
    ((paid 3973 5026 3997 2512 31570848 24576 5245 5443 7362 = true ∧
    (paid 3973 5026 3997 2512 31570848 24576 5315 5511 7567 = true ∧
    paid 3973 5026 3997 2512 31570848 24576 5385 5581 8314 = true)) ∧
    (paid 3973 5026 3997 2512 31570848 24576 5450 5652 11345 = true ∧
    (paid 3973 5026 3997 2512 31570848 24576 5520 5725 8440 = true ∧
    paid 3973 5026 3997 2512 31570848 24576 5595 5799 4645 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann56 :
    ((((paid 3997 5057 4022 2528 31964064 24576 4915 5381 12450 = true ∧
    paid 3997 5057 4022 2528 31964064 24576 5270 5754 19293 = true) ∧
    (paid 3997 5057 4022 2528 31964064 24576 5650 6152 3134 = true ∧
    (paid 3997 5057 4022 2528 31964064 24576 4850 5077 240 = true ∧
    paid 3997 5057 4022 2528 31964064 24576 4985 5219 5527 = true))) ∧
    ((paid 3997 5057 4022 2528 31964064 24576 5125 5366 8598 = true ∧
    (paid 3997 5057 4022 2528 31964064 24576 5275 5518 9042 = true ∧
    paid 3997 5057 4022 2528 31964064 24576 5420 5675 13222 = true)) ∧
    (paid 3997 5057 4022 2528 31964064 24576 5585 5837 7101 = true ∧
    (paid 3997 5057 4022 2528 31964064 24576 4880 5061 14 = true ∧
    paid 3997 5057 4022 2528 31964064 24576 4935 5121 1861 = true)))) ∧
    (((paid 3997 5057 4022 2528 31964064 24576 4990 5183 4192 = true ∧
    paid 3997 5057 4022 2528 31964064 24576 5055 5246 6012 = true) ∧
    (paid 3997 5057 4022 2528 31964064 24576 5120 5310 6692 = true ∧
    (paid 3997 5057 4022 2528 31964064 24576 5185 5376 6898 = true ∧
    paid 3997 5057 4022 2528 31964064 24576 5245 5443 7217 = true))) ∧
    ((paid 3997 5057 4022 2528 31964064 24576 5315 5511 7350 = true ∧
    (paid 3997 5057 4022 2528 31964064 24576 5385 5581 7773 = true ∧
    paid 3997 5057 4022 2528 31964064 24576 5450 5652 9760 = true)) ∧
    (paid 3997 5057 4022 2528 31964064 24576 5520 5725 9978 = true ∧
    (paid 3997 5057 4022 2528 31964064 24576 5595 5799 6606 = true ∧
    paid 3997 5057 4022 2528 31964064 24576 5675 5875 606 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann57 :
    ((((paid 4022 5088 4046 2543 32357280 24576 4915 5381 11379 = true ∧
    paid 4022 5088 4046 2543 32357280 24576 5270 5754 20427 = true) ∧
    (paid 4022 5088 4046 2543 32357280 24576 5650 6152 5442 = true ∧
    (paid 4022 5088 4046 2543 32357280 24576 4985 5219 4511 = true ∧
    paid 4022 5088 4046 2543 32357280 24576 5125 5366 8426 = true))) ∧
    ((paid 4022 5088 4046 2543 32357280 24576 5275 5518 8914 = true ∧
    paid 4022 5088 4046 2543 32357280 24576 5420 5675 11103 = true) ∧
    (paid 4022 5088 4046 2543 32357280 24576 5585 5837 8620 = true ∧
    (paid 4022 5088 4046 2543 32357280 24576 4935 5121 592 = true ∧
    paid 4022 5088 4046 2543 32357280 24576 4990 5183 3083 = true)))) ∧
    (((paid 4022 5088 4046 2543 32357280 24576 5055 5246 5065 = true ∧
    paid 4022 5088 4046 2543 32357280 24576 5120 5310 6555 = true) ∧
    (paid 4022 5088 4046 2543 32357280 24576 5185 5376 6775 = true ∧
    (paid 4022 5088 4046 2543 32357280 24576 5245 5443 7131 = true ∧
    paid 4022 5088 4046 2543 32357280 24576 5315 5511 7228 = true))) ∧
    ((paid 4022 5088 4046 2543 32357280 24576 5385 5581 7490 = true ∧
    paid 4022 5088 4046 2543 32357280 24576 5450 5652 8583 = true) ∧
    (paid 4022 5088 4046 2543 32357280 24576 5520 5725 11247 = true ∧
    (paid 4022 5088 4046 2543 32357280 24576 5595 5799 8170 = true ∧
    paid 4022 5088 4046 2543 32357280 24576 5675 5875 3880 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann58 :
    ((((paid 4046 5118 4070 2559 32750496 24576 4915 5381 10378 = true ∧
    paid 4046 5118 4070 2559 32750496 24576 5270 5754 21498 = true) ∧
    (paid 4046 5118 4070 2559 32750496 24576 5650 6152 7228 = true ∧
    (paid 4046 5118 4070 2559 32750496 24576 4985 5219 3373 = true ∧
    paid 4046 5118 4070 2559 32750496 24576 5125 5366 7944 = true))) ∧
    ((paid 4046 5118 4070 2559 32750496 24576 5275 5518 8724 = true ∧
    (paid 4046 5118 4070 2559 32750496 24576 5420 5675 10185 = true ∧
    paid 4046 5118 4070 2559 32750496 24576 5585 5837 10031 = true)) ∧
    (paid 4046 5118 4070 2559 32750496 24576 5745 6005 523 = true ∧
    (paid 4046 5118 4070 2559 32750496 24576 4935 5121 2 = true ∧
    paid 4046 5118 4070 2559 32750496 24576 4990 5183 1859 = true)))) ∧
    (((paid 4046 5118 4070 2559 32750496 24576 5055 5246 4176 = true ∧
    paid 4046 5118 4070 2559 32750496 24576 5120 5310 6005 = true) ∧
    (paid 4046 5118 4070 2559 32750496 24576 5185 5376 6679 = true ∧
    (paid 4046 5118 4070 2559 32750496 24576 5245 5443 7120 = true ∧
    paid 4046 5118 4070 2559 32750496 24576 5315 5511 7094 = true))) ∧
    ((paid 4046 5118 4070 2559 32750496 24576 5385 5581 7298 = true ∧
    (paid 4046 5118 4070 2559 32750496 24576 5450 5652 7912 = true ∧
    paid 4046 5118 4070 2559 32750496 24576 5520 5725 10168 = true)) ∧
    (paid 4046 5118 4070 2559 32750496 24576 5595 5799 9612 = true ∧
    (paid 4046 5118 4070 2559 32750496 24576 5675 5875 5999 = true ∧
    paid 4046 5118 4070 2559 32750496 24576 5745 5953 523 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann59 :
    ((((paid 4070 5149 4094 2574 33143712 24576 4915 5381 9335 = true ∧
    paid 4070 5149 4094 2574 33143712 24576 5270 5754 19467 = true) ∧
    (paid 4070 5149 4094 2574 33143712 24576 5650 6152 8725 = true ∧
    (paid 4070 5149 4094 2574 33143712 24576 4985 5219 2111 = true ∧
    paid 4070 5149 4094 2574 33143712 24576 5125 5366 7009 = true))) ∧
    ((paid 4070 5149 4094 2574 33143712 24576 5275 5518 8520 = true ∧
    paid 4070 5149 4094 2574 33143712 24576 5420 5675 9732 = true) ∧
    (paid 4070 5149 4094 2574 33143712 24576 5585 5837 11356 = true ∧
    (paid 4070 5149 4094 2574 33143712 24576 5745 6005 3781 = true ∧
    paid 4070 5149 4094 2574 33143712 24576 4990 5183 638 = true)))) ∧
    (((paid 4070 5149 4094 2574 33143712 24576 5055 5246 3157 = true ∧
    paid 4070 5149 4094 2574 33143712 24576 5120 5310 5089 = true) ∧
    (paid 4070 5149 4094 2574 33143712 24576 5185 5376 6500 = true ∧
    (paid 4070 5149 4094 2574 33143712 24576 5245 5443 6831 = true ∧
    paid 4070 5149 4094 2574 33143712 24576 5315 5511 6932 = true))) ∧
    ((paid 4070 5149 4094 2574 33143712 24576 5385 5581 7085 = true ∧
    (paid 4070 5149 4094 2574 33143712 24576 5450 5652 7649 = true ∧
    paid 4070 5149 4094 2574 33143712 24576 5520 5725 8668 = true)) ∧
    (paid 4070 5149 4094 2574 33143712 24576 5595 5799 10964 = true ∧
    (paid 4070 5149 4094 2574 33143712 24576 5675 5875 7648 = true ∧
    paid 4070 5149 4094 2574 33143712 24576 5745 5953 3781 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann60 :
    ((((paid 4094 5180 4118 2589 33536928 24576 4915 5381 8058 = true ∧
    paid 4094 5180 4118 2589 33536928 24576 5270 5754 18332 = true) ∧
    (paid 4094 5180 4118 2589 33536928 24576 5650 6152 10104 = true ∧
    (paid 4094 5180 4118 2589 33536928 24576 4985 5219 838 = true ∧
    paid 4094 5180 4118 2589 33536928 24576 5125 5366 6108 = true))) ∧
    ((paid 4094 5180 4118 2589 33536928 24576 5275 5518 8584 = true ∧
    paid 4094 5180 4118 2589 33536928 24576 5420 5675 9390 = true) ∧
    (paid 4094 5180 4118 2589 33536928 24576 5585 5837 12576 = true ∧
    (paid 4094 5180 4118 2589 33536928 24576 5745 6005 5839 = true ∧
    paid 4094 5180 4118 2589 33536928 24576 4990 5183 5 = true)))) ∧
    (((paid 4094 5180 4118 2589 33536928 24576 5055 5246 1897 = true ∧
    paid 4094 5180 4118 2589 33536928 24576 5120 5310 4152 = true) ∧
    (paid 4094 5180 4118 2589 33536928 24576 5185 5376 6045 = true ∧
    (paid 4094 5180 4118 2589 33536928 24576 5245 5443 6866 = true ∧
    paid 4094 5180 4118 2589 33536928 24576 5315 5511 6961 = true))) ∧
    ((paid 4094 5180 4118 2589 33536928 24576 5385 5581 7002 = true ∧
    (paid 4094 5180 4118 2589 33536928 24576 5450 5652 7358 = true ∧
    paid 4094 5180 4118 2589 33536928 24576 5520 5725 7998 = true)) ∧
    (paid 4094 5180 4118 2589 33536928 24576 5595 5799 10436 = true ∧
    (paid 4094 5180 4118 2589 33536928 24576 5675 5875 9089 = true ∧
    paid 4094 5180 4118 2589 33536928 24576 5745 5953 5839 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann61 :
    ((((paid 4118 5210 4142 2605 33930144 24576 4915 5381 6791 = true ∧
    paid 4118 5210 4142 2605 33930144 24576 5270 5754 17651 = true) ∧
    (paid 4118 5210 4142 2605 33930144 24576 5650 6152 11231 = true ∧
    (paid 4118 5210 4142 2605 33930144 24576 4985 5219 50 = true ∧
    paid 4118 5210 4142 2605 33930144 24576 5125 5366 5264 = true))) ∧
    ((paid 4118 5210 4142 2605 33930144 24576 5275 5518 8343 = true ∧
    paid 4118 5210 4142 2605 33930144 24576 5420 5675 9214 = true) ∧
    (paid 4118 5210 4142 2605 33930144 24576 5585 5837 12399 = true ∧
    (paid 4118 5210 4142 2605 33930144 24576 5745 6005 7322 = true ∧
    paid 4118 5210 4142 2605 33930144 24576 5055 5246 714 = true)))) ∧
    (((paid 4118 5210 4142 2605 33930144 24576 5120 5310 3229 = true ∧
    paid 4118 5210 4142 2605 33930144 24576 5185 5376 5203 = true) ∧
    (paid 4118 5210 4142 2605 33930144 24576 5245 5443 6716 = true ∧
    (paid 4118 5210 4142 2605 33930144 24576 5315 5511 6762 = true ∧
    paid 4118 5210 4142 2605 33930144 24576 5385 5581 6901 = true))) ∧
    ((paid 4118 5210 4142 2605 33930144 24576 5450 5652 7282 = true ∧
    (paid 4118 5210 4142 2605 33930144 24576 5520 5725 7774 = true ∧
    paid 4118 5210 4142 2605 33930144 24576 5595 5799 8744 = true)) ∧
    (paid 4118 5210 4142 2605 33930144 24576 5675 5875 10277 = true ∧
    (paid 4118 5210 4142 2605 33930144 24576 5745 5953 7322 = true ∧
    paid 4118 5210 4142 2605 33930144 24576 5825 6032 2520 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann62 :
    ((((paid 4142 5240 4166 2620 34323360 24576 4915 5381 5502 = true ∧
    paid 4142 5240 4166 2620 34323360 24576 5270 5754 17110 = true) ∧
    (paid 4142 5240 4166 2620 34323360 24576 5650 6152 12530 = true ∧
    (paid 4142 5240 4166 2620 34323360 24576 5125 5366 4317 = true ∧
    paid 4142 5240 4166 2620 34323360 24576 5275 5518 8228 = true))) ∧
    ((paid 4142 5240 4166 2620 34323360 24576 5420 5675 8997 = true ∧
    paid 4142 5240 4166 2620 34323360 24576 5585 5837 10481 = true) ∧
    (paid 4142 5240 4166 2620 34323360 24576 5745 6005 8874 = true ∧
    (paid 4142 5240 4166 2620 34323360 24576 5055 5246 20 = true ∧
    paid 4142 5240 4166 2620 34323360 24576 5120 5310 2060 = true)))) ∧
    (((paid 4142 5240 4166 2620 34323360 24576 5185 5376 4345 = true ∧
    paid 4142 5240 4166 2620 34323360 24576 5245 5443 6228 = true) ∧
    (paid 4142 5240 4166 2620 34323360 24576 5315 5511 6680 = true ∧
    (paid 4142 5240 4166 2620 34323360 24576 5385 5581 6854 = true ∧
    paid 4142 5240 4166 2620 34323360 24576 5450 5652 7130 = true))) ∧
    ((paid 4142 5240 4166 2620 34323360 24576 5520 5725 7468 = true ∧
    paid 4142 5240 4166 2620 34323360 24576 5595 5799 8008 = true) ∧
    (paid 4142 5240 4166 2620 34323360 24576 5675 5875 10713 = true ∧
    (paid 4142 5240 4166 2620 34323360 24576 5745 5953 8874 = true ∧
    paid 4142 5240 4166 2620 34323360 24576 5825 6032 5064 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann63 :
    ((((paid 4166 5270 4189 2635 34716576 24576 4915 5381 4207 = true ∧
    paid 4166 5270 4189 2635 34716576 24576 5270 5754 16344 = true) ∧
    (paid 4166 5270 4189 2635 34716576 24576 5650 6152 13763 = true ∧
    (paid 4166 5270 4189 2635 34716576 24576 5125 5366 3118 = true ∧
    paid 4166 5270 4189 2635 34716576 24576 5275 5518 7711 = true))) ∧
    ((paid 4166 5270 4189 2635 34716576 24576 5420 5675 8779 = true ∧
    paid 4166 5270 4189 2635 34716576 24576 5585 5837 9719 = true) ∧
    (paid 4166 5270 4189 2635 34716576 24576 5745 6005 10225 = true ∧
    (paid 4166 5270 4189 2635 34716576 24576 5915 6178 409 = true ∧
    paid 4166 5270 4189 2635 34716576 24576 5120 5310 868 = true)))) ∧
    (((paid 4166 5270 4189 2635 34716576 24576 5185 5376 3404 = true ∧
    paid 4166 5270 4189 2635 34716576 24576 5245 5443 5335 = true) ∧
    (paid 4166 5270 4189 2635 34716576 24576 5315 5511 6536 = true ∧
    (paid 4166 5270 4189 2635 34716576 24576 5385 5581 6700 = true ∧
    paid 4166 5270 4189 2635 34716576 24576 5450 5652 6958 = true))) ∧
    ((paid 4166 5270 4189 2635 34716576 24576 5520 5725 7288 = true ∧
    (paid 4166 5270 4189 2635 34716576 24576 5595 5799 7585 = true ∧
    paid 4166 5270 4189 2635 34716576 24576 5675 5875 8825 = true)) ∧
    (paid 4166 5270 4189 2635 34716576 24576 5745 5953 10225 = true ∧
    (paid 4166 5270 4189 2635 34716576 24576 5825 6032 6827 = true ∧
    paid 4166 5270 4189 2635 34716576 24576 5900 6113 1661 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann64 :
    ((((paid 4189 5300 4213 2649 35109792 24576 4915 5381 2818 = true ∧
    paid 4189 5300 4213 2649 35109792 24576 5270 5754 15494 = true) ∧
    (paid 4189 5300 4213 2649 35109792 24576 5650 6152 14667 = true ∧
    (paid 4189 5300 4213 2649 35109792 24576 5125 5366 1913 = true ∧
    paid 4189 5300 4213 2649 35109792 24576 5275 5518 6903 = true))) ∧
    ((paid 4189 5300 4213 2649 35109792 24576 5420 5675 8818 = true ∧
    paid 4189 5300 4213 2649 35109792 24576 5585 5837 9399 = true) ∧
    (paid 4189 5300 4213 2649 35109792 24576 5745 6005 11290 = true ∧
    (paid 4189 5300 4213 2649 35109792 24576 5915 6178 3473 = true ∧
    paid 4189 5300 4213 2649 35109792 24576 5120 5310 65 = true)))) ∧
    (((paid 4189 5300 4213 2649 35109792 24576 5185 5376 2260 = true ∧
    paid 4189 5300 4213 2649 35109792 24576 5245 5443 4480 = true) ∧
    (paid 4189 5300 4213 2649 35109792 24576 5315 5511 6306 = true ∧
    (paid 4189 5300 4213 2649 35109792 24576 5385 5581 6628 = true ∧
    paid 4189 5300 4213 2649 35109792 24576 5450 5652 6994 = true))) ∧
    ((paid 4189 5300 4213 2649 35109792 24576 5520 5725 7178 = true ∧
    (paid 4189 5300 4213 2649 35109792 24576 5595 5799 7411 = true ∧
    paid 4189 5300 4213 2649 35109792 24576 5675 5875 7960 = true)) ∧
    (paid 4189 5300 4213 2649 35109792 24576 5745 5953 11139 = true ∧
    (paid 4189 5300 4213 2649 35109792 24576 5825 6032 8158 = true ∧
    paid 4189 5300 4213 2649 35109792 24576 5900 6113 4469 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann65 :
    ((((paid 4213 5329 4236 2664 35503008 24576 4915 5381 1514 = true ∧
    paid 4213 5329 4236 2664 35503008 24576 5270 5754 14560 = true) ∧
    (paid 4213 5329 4236 2664 35503008 24576 5650 6152 15841 = true ∧
    (paid 4213 5329 4236 2664 35503008 24576 5125 5366 739 = true ∧
    paid 4213 5329 4236 2664 35503008 24576 5275 5518 6019 = true))) ∧
    ((paid 4213 5329 4236 2664 35503008 24576 5420 5675 8623 = true ∧
    paid 4213 5329 4236 2664 35503008 24576 5585 5837 9031 = true) ∧
    (paid 4213 5329 4236 2664 35503008 24576 5745 6005 12554 = true ∧
    (paid 4213 5329 4236 2664 35503008 24576 5915 6178 5592 = true ∧
    paid 4213 5329 4236 2664 35503008 24576 5185 5376 1110 = true)))) ∧
    (((paid 4213 5329 4236 2664 35503008 24576 5245 5443 3651 = true ∧
    paid 4213 5329 4236 2664 35503008 24576 5315 5511 5482 = true) ∧
    (paid 4213 5329 4236 2664 35503008 24576 5385 5581 6467 = true ∧
    (paid 4213 5329 4236 2664 35503008 24576 5450 5652 6839 = true ∧
    paid 4213 5329 4236 2664 35503008 24576 5520 5725 7056 = true))) ∧
    ((paid 4213 5329 4236 2664 35503008 24576 5595 5799 7181 = true ∧
    (paid 4213 5329 4236 2664 35503008 24576 5675 5875 7447 = true ∧
    paid 4213 5329 4236 2664 35503008 24576 5745 5953 9425 = true)) ∧
    (paid 4213 5329 4236 2664 35503008 24576 5825 6032 9558 = true ∧
    (paid 4213 5329 4236 2664 35503008 24576 5900 6113 6346 = true ∧
    paid 4213 5329 4236 2664 35503008 24576 5980 6196 497 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann66 :
    ((((paid 4236 5359 4259 2679 35896224 24576 4915 5381 313 = true ∧
    paid 4236 5359 4259 2679 35896224 24576 5270 5754 13721 = true) ∧
    (paid 4236 5359 4259 2679 35896224 24576 5650 6152 16871 = true ∧
    (paid 4236 5359 4259 2679 35896224 24576 5125 5366 26 = true ∧
    paid 4236 5359 4259 2679 35896224 24576 5275 5518 5168 = true))) ∧
    ((paid 4236 5359 4259 2679 35896224 24576 5420 5675 8534 = true ∧
    paid 4236 5359 4259 2679 35896224 24576 5585 5837 8839 = true) ∧
    (paid 4236 5359 4259 2679 35896224 24576 5745 6005 12509 = true ∧
    (paid 4236 5359 4259 2679 35896224 24576 5915 6178 7069 = true ∧
    paid 4236 5359 4259 2679 35896224 24576 5185 5376 169 = true)))) ∧
    (((paid 4236 5359 4259 2679 35896224 24576 5245 5443 2557 = true ∧
    paid 4236 5359 4259 2679 35896224 24576 5315 5511 4684 = true) ∧
    (paid 4236 5359 4259 2679 35896224 24576 5385 5581 6370 = true ∧
    (paid 4236 5359 4259 2679 35896224 24576 5450 5652 6748 = true ∧
    paid 4236 5359 4259 2679 35896224 24576 5520 5725 7015 = true))) ∧
    ((paid 4236 5359 4259 2679 35896224 24576 5595 5799 7096 = true ∧
    (paid 4236 5359 4259 2679 35896224 24576 5675 5875 7224 = true ∧
    paid 4236 5359 4259 2679 35896224 24576 5745 5953 8322 = true)) ∧
    (paid 4236 5359 4259 2679 35896224 24576 5825 6032 10713 = true ∧
    (paid 4236 5359 4259 2679 35896224 24576 5900 6113 7719 = true ∧
    paid 4236 5359 4259 2679 35896224 24576 5980 6196 3533 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann67 :
    ((((paid 4259 5388 4282 2694 36289440 24576 5270 5754 12884 = true ∧
    paid 4259 5388 4282 2694 36289440 24576 5650 6152 18013 = true) ∧
    (paid 4259 5388 4282 2694 36289440 24576 6025 6577 2427 = true ∧
    paid 4259 5388 4282 2694 36289440 24576 5275 5518 4335 = true)) ∧
    ((paid 4259 5388 4282 2694 36289440 24576 5420 5675 8364 = true ∧
    paid 4259 5388 4282 2694 36289440 24576 5585 5837 8656 = true) ∧
    (paid 4259 5388 4282 2694 36289440 24576 5745 6005 10620 = true ∧
    (paid 4259 5388 4282 2694 36289440 24576 5915 6178 8486 = true ∧
    paid 4259 5388 4282 2694 36289440 24576 5245 5443 1431 = true)))) ∧
    (((paid 4259 5388 4282 2694 36289440 24576 5315 5511 3899 = true ∧
    paid 4259 5388 4282 2694 36289440 24576 5385 5581 5772 = true) ∧
    (paid 4259 5388 4282 2694 36289440 24576 5450 5652 6617 = true ∧
    (paid 4259 5388 4282 2694 36289440 24576 5520 5725 6884 = true ∧
    paid 4259 5388 4282 2694 36289440 24576 5595 5799 6942 = true))) ∧
    ((paid 4259 5388 4282 2694 36289440 24576 5675 5875 7054 = true ∧
    paid 4259 5388 4282 2694 36289440 24576 5745 5953 7846 = true) ∧
    (paid 4259 5388 4282 2694 36289440 24576 5825 6032 10317 = true ∧
    (paid 4259 5388 4282 2694 36289440 24576 5900 6113 9110 = true ∧
    paid 4259 5388 4282 2694 36289440 24576 5980 6196 5532 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann68 :
    ((((paid 4282 5417 4305 2708 36682656 24576 5270 5754 12008 = true ∧
    paid 4282 5417 4305 2708 36682656 24576 5650 6152 18891 = true) ∧
    (paid 4282 5417 4305 2708 36682656 24576 6025 6577 4822 = true ∧
    (paid 4282 5417 4305 2708 36682656 24576 5275 5518 3216 = true ∧
    paid 4282 5417 4305 2708 36682656 24576 5420 5675 7845 = true))) ∧
    ((paid 4282 5417 4305 2708 36682656 24576 5585 5837 8469 = true ∧
    paid 4282 5417 4305 2708 36682656 24576 5745 6005 9793 = true) ∧
    (paid 4282 5417 4305 2708 36682656 24576 5915 6178 9704 = true ∧
    (paid 4282 5417 4305 2708 36682656 24576 6080 6357 313 = true ∧
    paid 4282 5417 4305 2708 36682656 24576 5245 5443 370 = true)))) ∧
    (((paid 4282 5417 4305 2708 36682656 24576 5315 5511 2901 = true ∧
    paid 4282 5417 4305 2708 36682656 24576 5385 5581 4957 = true) ∧
    (paid 4282 5417 4305 2708 36682656 24576 5450 5652 6520 = true ∧
    (paid 4282 5417 4305 2708 36682656 24576 5520 5725 6745 = true ∧
    paid 4282 5417 4305 2708 36682656 24576 5595 5799 6840 = true))) ∧
    ((paid 4282 5417 4305 2708 36682656 24576 5675 5875 6866 = true ∧
    (paid 4282 5417 4305 2708 36682656 24576 5745 5953 7510 = true ∧
    paid 4282 5417 4305 2708 36682656 24576 5825 6032 8563 = true)) ∧
    (paid 4282 5417 4305 2708 36682656 24576 5900 6113 10276 = true ∧
    (paid 4282 5417 4305 2708 36682656 24576 5980 6196 7030 = true ∧
    paid 4282 5417 4305 2708 36682656 24576 6065 6281 1585 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann69 :
    ((((paid 4305 5446 4328 2723 37075872 24576 5270 5754 11191 = true ∧
    paid 4305 5446 4328 2723 37075872 24576 5650 6152 20013 = true) ∧
    (paid 4305 5446 4328 2723 37075872 24576 6025 6577 6516 = true ∧
    (paid 4305 5446 4328 2723 37075872 24576 5275 5518 2151 = true ∧
    paid 4305 5446 4328 2723 37075872 24576 5420 5675 7161 = true))) ∧
    ((paid 4305 5446 4328 2723 37075872 24576 5585 5837 8477 = true ∧
    paid 4305 5446 4328 2723 37075872 24576 5745 6005 9435 = true) ∧
    (paid 4305 5446 4328 2723 37075872 24576 5915 6178 10919 = true ∧
    (paid 4305 5446 4328 2723 37075872 24576 6080 6357 3374 = true ∧
    paid 4305 5446 4328 2723 37075872 24576 5315 5511 1845 = true)))) ∧
    (((paid 4305 5446 4328 2723 37075872 24576 5385 5581 4203 = true ∧
    paid 4305 5446 4328 2723 37075872 24576 5450 5652 6155 = true) ∧
    (paid 4305 5446 4328 2723 37075872 24576 5520 5725 6728 = true ∧
    (paid 4305 5446 4328 2723 37075872 24576 5595 5799 6886 = true ∧
    paid 4305 5446 4328 2723 37075872 24576 5675 5875 6787 = true))) ∧
    ((paid 4305 5446 4328 2723 37075872 24576 5745 5953 7325 = true ∧
    paid 4305 5446 4328 2723 37075872 24576 5825 6032 7904 = true) ∧
    (paid 4305 5446 4328 2723 37075872 24576 5900 6113 11167 = true ∧
    (paid 4305 5446 4328 2723 37075872 24576 5980 6196 8438 = true ∧
    paid 4305 5446 4328 2723 37075872 24576 6065 6281 4406 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann70 :
    ((((paid 4328 5475 4350 2737 37469088 24576 5270 5754 10156 = true ∧
    paid 4328 5475 4350 2737 37469088 24576 5650 6152 20925 = true) ∧
    (paid 4328 5475 4350 2737 37469088 24576 6025 6577 7877 = true ∧
    (paid 4328 5475 4350 2737 37469088 24576 5275 5518 984 = true ∧
    paid 4328 5475 4350 2737 37469088 24576 5420 5675 6173 = true))) ∧
    ((paid 4328 5475 4350 2737 37469088 24576 5585 5837 8304 = true ∧
    paid 4328 5475 4350 2737 37469088 24576 5745 6005 9122 = true) ∧
    (paid 4328 5475 4350 2737 37469088 24576 5915 6178 12060 = true ∧
    (paid 4328 5475 4350 2737 37469088 24576 6080 6357 5336 = true ∧
    paid 4328 5475 4350 2737 37469088 24576 5315 5511 702 = true)))) ∧
    (((paid 4328 5475 4350 2737 37469088 24576 5385 5581 3283 = true ∧
    paid 4328 5475 4350 2737 37469088 24576 5450 5652 5247 = true) ∧
    (paid 4328 5475 4350 2737 37469088 24576 5520 5725 6565 = true ∧
    (paid 4328 5475 4350 2737 37469088 24576 5595 5799 6713 = true ∧
    paid 4328 5475 4350 2737 37469088 24576 5675 5875 6740 = true))) ∧
    ((paid 4328 5475 4350 2737 37469088 24576 5745 5953 7105 = true ∧
    paid 4328 5475 4350 2737 37469088 24576 5825 6032 7497 = true) ∧
    (paid 4328 5475 4350 2737 37469088 24576 5900 6113 9352 = true ∧
    (paid 4328 5475 4350 2737 37469088 24576 5980 6196 9662 = true ∧
    paid 4328 5475 4350 2737 37469088 24576 6065 6281 6098 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann71 :
    ((((paid 4350 5504 4373 2751 37862304 24576 5270 5754 9306 = true ∧
    paid 4350 5504 4373 2751 37862304 24576 5650 6152 19171 = true) ∧
    (paid 4350 5504 4373 2751 37862304 24576 6025 6577 9073 = true ∧
    (paid 4350 5504 4373 2751 37862304 24576 5275 5518 118 = true ∧
    paid 4350 5504 4373 2751 37862304 24576 5420 5675 5461 = true))) ∧
    ((paid 4350 5504 4373 2751 37862304 24576 5585 5837 8202 = true ∧
    paid 4350 5504 4373 2751 37862304 24576 5745 6005 8886 = true) ∧
    (paid 4350 5504 4373 2751 37862304 24576 5915 6178 12811 = true ∧
    (paid 4350 5504 4373 2751 37862304 24576 6080 6357 6804 = true ∧
    paid 4350 5504 4373 2751 37862304 24576 5315 5511 28 = true)))) ∧
    (((paid 4350 5504 4373 2751 37862304 24576 5385 5581 2247 = true ∧
    paid 4350 5504 4373 2751 37862304 24576 5450 5652 4500 = true) ∧
    (paid 4350 5504 4373 2751 37862304 24576 5520 5725 6365 = true ∧
    (paid 4350 5504 4373 2751 37862304 24576 5595 5799 6581 = true ∧
    paid 4350 5504 4373 2751 37862304 24576 5675 5875 6606 = true))) ∧
    ((paid 4350 5504 4373 2751 37862304 24576 5745 5953 7013 = true ∧
    (paid 4350 5504 4373 2751 37862304 24576 5825 6032 7254 = true ∧
    paid 4350 5504 4373 2751 37862304 24576 5900 6113 8312 = true)) ∧
    (paid 4350 5504 4373 2751 37862304 24576 5980 6196 10765 = true ∧
    (paid 4350 5504 4373 2751 37862304 24576 6065 6281 7444 = true ∧
    paid 4350 5504 4373 2751 37862304 24576 6155 6367 2262 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann72 :
    ((((paid 4373 5532 4395 2766 38255520 24576 5270 5754 8389 = true ∧
    paid 4373 5532 4395 2766 38255520 24576 5650 6152 17967 = true) ∧
    (paid 4373 5532 4395 2766 38255520 24576 6025 6577 10262 = true ∧
    paid 4373 5532 4395 2766 38255520 24576 5420 5675 4673 = true)) ∧
    ((paid 4373 5532 4395 2766 38255520 24576 5585 5837 8112 = true ∧
    paid 4373 5532 4395 2766 38255520 24576 5745 6005 8730 = true) ∧
    (paid 4373 5532 4395 2766 38255520 24576 5915 6178 10954 = true ∧
    (paid 4373 5532 4395 2766 38255520 24576 6080 6357 8109 = true ∧
    paid 4373 5532 4395 2766 38255520 24576 5385 5581 1188 = true)))) ∧
    (((paid 4373 5532 4395 2766 38255520 24576 5450 5652 3718 = true ∧
    paid 4373 5532 4395 2766 38255520 24576 5520 5725 5702 = true) ∧
    (paid 4373 5532 4395 2766 38255520 24576 5595 5799 6533 = true ∧
    (paid 4373 5532 4395 2766 38255520 24576 5675 5875 6593 = true ∧
    paid 4373 5532 4395 2766 38255520 24576 5745 5953 6902 = true))) ∧
    ((paid 4373 5532 4395 2766 38255520 24576 5825 6032 7073 = true ∧
    paid 4373 5532 4395 2766 38255520 24576 5900 6113 7842 = true) ∧
    (paid 4373 5532 4395 2766 38255520 24576 5980 6196 10603 = true ∧
    (paid 4373 5532 4395 2766 38255520 24576 6065 6281 8702 = true ∧
    paid 4373 5532 4395 2766 38255520 24576 6155 6367 4629 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann73 :
    ((((paid 4395 5560 4418 2780 38648736 24576 5270 5754 7209 = true ∧
    paid 4395 5560 4418 2780 38648736 24576 5650 6152 17287 = true) ∧
    (paid 4395 5560 4418 2780 38648736 24576 6025 6577 11301 = true ∧
    (paid 4395 5560 4418 2780 38648736 24576 5420 5675 3646 = true ∧
    paid 4395 5560 4418 2780 38648736 24576 5585 5837 7932 = true))) ∧
    ((paid 4395 5560 4418 2780 38648736 24576 5745 6005 8656 = true ∧
    paid 4395 5560 4418 2780 38648736 24576 5915 6178 9946 = true) ∧
    (paid 4395 5560 4418 2780 38648736 24576 6080 6357 9299 = true ∧
    (paid 4395 5560 4418 2780 38648736 24576 5385 5581 223 = true ∧
    paid 4395 5560 4418 2780 38648736 24576 5450 5652 2765 = true)))) ∧
    (((paid 4395 5560 4418 2780 38648736 24576 5520 5725 4884 = true ∧
    paid 4395 5560 4418 2780 38648736 24576 5595 5799 6413 = true) ∧
    (paid 4395 5560 4418 2780 38648736 24576 5675 5875 6483 = true ∧
    (paid 4395 5560 4418 2780 38648736 24576 5745 5953 6909 = true ∧
    paid 4395 5560 4418 2780 38648736 24576 5825 6032 7010 = true))) ∧
    ((paid 4395 5560 4418 2780 38648736 24576 5900 6113 7520 = true ∧
    paid 4395 5560 4418 2780 38648736 24576 5980 6196 8864 = true) ∧
    (paid 4395 5560 4418 2780 38648736 24576 6065 6281 9869 = true ∧
    (paid 4395 5560 4418 2780 38648736 24576 6155 6367 6203 = true ∧
    paid 4395 5560 4418 2780 38648736 24576 6235 6455 614 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann74 :
    ((((paid 4418 5588 4440 2794 39041952 24576 5270 5754 6132 = true ∧
    paid 4418 5588 4440 2794 39041952 24576 5650 6152 16780 = true) ∧
    (paid 4418 5588 4440 2794 39041952 24576 6025 6577 12428 = true ∧
    (paid 4418 5588 4440 2794 39041952 24576 5420 5675 2625 = true ∧
    paid 4418 5588 4440 2794 39041952 24576 5585 5837 7361 = true))) ∧
    ((paid 4418 5588 4440 2794 39041952 24576 5745 6005 8438 = true ∧
    paid 4418 5588 4440 2794 39041952 24576 5915 6178 9405 = true) ∧
    (paid 4418 5588 4440 2794 39041952 24576 6080 6357 10495 = true ∧
    (paid 4418 5588 4440 2794 39041952 24576 6260 6541 1168 = true ∧
    paid 4418 5588 4440 2794 39041952 24576 5450 5652 1716 = true)))) ∧
    (((paid 4418 5588 4440 2794 39041952 24576 5520 5725 4151 = true ∧
    paid 4418 5588 4440 2794 39041952 24576 5595 5799 6050 = true) ∧
    (paid 4418 5588 4440 2794 39041952 24576 5675 5875 6353 = true ∧
    (paid 4418 5588 4440 2794 39041952 24576 5745 5953 6777 = true ∧
    paid 4418 5588 4440 2794 39041952 24576 5825 6032 6836 = true))) ∧
    ((paid 4418 5588 4440 2794 39041952 24576 5900 6113 7249 = true ∧
    paid 4418 5588 4440 2794 39041952 24576 5980 6196 8116 = true) ∧
    (paid 4418 5588 4440 2794 39041952 24576 6065 6281 11036 = true ∧
    (paid 4418 5588 4440 2794 39041952 24576 6155 6367 7597 = true ∧
    paid 4418 5588 4440 2794 39041952 24576 6235 6455 3578 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann75 :
    ((((paid 4440 5616 4462 2808 39435168 24576 5270 5754 4999 = true ∧
    paid 4440 5616 4462 2808 39435168 24576 5650 6152 16443 = true) ∧
    (paid 4440 5616 4462 2808 39435168 24576 6025 6577 13371 = true ∧
    (paid 4440 5616 4462 2808 39435168 24576 5420 5675 1547 = true ∧
    paid 4440 5616 4462 2808 39435168 24576 5585 5837 6590 = true))) ∧
    ((paid 4440 5616 4462 2808 39435168 24576 5745 6005 8386 = true ∧
    paid 4440 5616 4462 2808 39435168 24576 5915 6178 9107 = true) ∧
    (paid 4440 5616 4462 2808 39435168 24576 6080 6357 11518 = true ∧
    (paid 4440 5616 4462 2808 39435168 24576 6260 6541 3978 = true ∧
    paid 4440 5616 4462 2808 39435168 24576 5450 5652 678 = true)))) ∧
    (((paid 4440 5616 4462 2808 39435168 24576 5520 5725 3306 = true ∧
    paid 4440 5616 4462 2808 39435168 24576 5595 5799 5308 = true) ∧
    (paid 4440 5616 4462 2808 39435168 24576 5675 5875 6296 = true ∧
    (paid 4440 5616 4462 2808 39435168 24576 5745 5953 6712 = true ∧
    paid 4440 5616 4462 2808 39435168 24576 5825 6032 6755 = true))) ∧
    ((paid 4440 5616 4462 2808 39435168 24576 5900 6113 7120 = true ∧
    paid 4440 5616 4462 2808 39435168 24576 5980 6196 7643 = true) ∧
    (paid 4440 5616 4462 2808 39435168 24576 6065 6281 9765 = true ∧
    (paid 4440 5616 4462 2808 39435168 24576 6155 6367 8772 = true ∧
    paid 4440 5616 4462 2808 39435168 24576 6235 6455 5373 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann76 :
    ((((paid 4462 5644 4484 2822 39828384 24576 5270 5754 3865 = true ∧
    paid 4462 5644 4484 2822 39828384 24576 5650 6152 15914 = true) ∧
    (paid 4462 5644 4484 2822 39828384 24576 6025 6577 14355 = true ∧
    (paid 4462 5644 4484 2822 39828384 24576 5420 5675 524 = true ∧
    paid 4462 5644 4484 2822 39828384 24576 5585 5837 5862 = true))) ∧
    ((paid 4462 5644 4484 2822 39828384 24576 5745 6005 8292 = true ∧
    paid 4462 5644 4484 2822 39828384 24576 5915 6178 8858 = true) ∧
    (paid 4462 5644 4484 2822 39828384 24576 6080 6357 12548 = true ∧
    (paid 4462 5644 4484 2822 39828384 24576 6260 6541 5657 = true ∧
    paid 4462 5644 4484 2822 39828384 24576 5450 5652 32 = true)))) ∧
    (((paid 4462 5644 4484 2822 39828384 24576 5520 5725 2332 = true ∧
    paid 4462 5644 4484 2822 39828384 24576 5595 5799 4552 = true) ∧
    (paid 4462 5644 4484 2822 39828384 24576 5675 5875 6192 = true ∧
    (paid 4462 5644 4484 2822 39828384 24576 5745 5953 6556 = true ∧
    paid 4462 5644 4484 2822 39828384 24576 5825 6032 6653 = true))) ∧
    ((paid 4462 5644 4484 2822 39828384 24576 5900 6113 7014 = true ∧
    (paid 4462 5644 4484 2822 39828384 24576 5980 6196 7457 = true ∧
    paid 4462 5644 4484 2822 39828384 24576 6065 6281 8488 = true)) ∧
    (paid 4462 5644 4484 2822 39828384 24576 6155 6367 9925 = true ∧
    (paid 4462 5644 4484 2822 39828384 24576 6235 6455 6798 = true ∧
    paid 4462 5644 4484 2822 39828384 24576 6325 6545 944 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann77 :
    ((((paid 4484 5672 4506 2836 40221600 24576 5270 5754 2725 = true ∧
    paid 4484 5672 4506 2836 40221600 24576 5650 6152 15151 = true) ∧
    (paid 4484 5672 4506 2836 40221600 24576 6025 6577 15308 = true ∧
    (paid 4484 5672 4506 2836 40221600 24576 5420 5675 6 = true ∧
    paid 4484 5672 4506 2836 40221600 24576 5585 5837 5109 = true))) ∧
    ((paid 4484 5672 4506 2836 40221600 24576 5745 6005 8225 = true ∧
    paid 4484 5672 4506 2836 40221600 24576 5915 6178 8694 = true) ∧
    (paid 4484 5672 4506 2836 40221600 24576 6080 6357 12690 = true ∧
    (paid 4484 5672 4506 2836 40221600 24576 6260 6541 7091 = true ∧
    paid 4484 5672 4506 2836 40221600 24576 5520 5725 1312 = true)))) ∧
    (((paid 4484 5672 4506 2836 40221600 24576 5595 5799 3843 = true ∧
    paid 4484 5672 4506 2836 40221600 24576 5675 5875 5773 = true) ∧
    (paid 4484 5672 4506 2836 40221600 24576 5745 5953 6506 = true ∧
    (paid 4484 5672 4506 2836 40221600 24576 5825 6032 6671 = true ∧
    paid 4484 5672 4506 2836 40221600 24576 5900 6113 6873 = true))) ∧
    ((paid 4484 5672 4506 2836 40221600 24576 5980 6196 7244 = true ∧
    (paid 4484 5672 4506 2836 40221600 24576 6065 6281 7896 = true ∧
    paid 4484 5672 4506 2836 40221600 24576 6155 6367 10864 = true)) ∧
    (paid 4484 5672 4506 2836 40221600 24576 6235 6455 8099 = true ∧
    (paid 4484 5672 4506 2836 40221600 24576 6325 6545 3761 = true ∧
    paid 4484 5672 4506 2836 40221600 24576 6350 6637 1520 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann78 :
    ((((paid 4506 5700 4528 2850 40614816 24576 5270 5754 1557 = true ∧
    paid 4506 5700 4528 2850 40614816 24576 5650 6152 14294 = true) ∧
    (paid 4506 5700 4528 2850 40614816 24576 6025 6577 16222 = true ∧
    (paid 4506 5700 4528 2850 40614816 24576 5585 5837 4326 = true ∧
    paid 4506 5700 4528 2850 40614816 24576 5745 6005 7967 = true))) ∧
    ((paid 4506 5700 4528 2850 40614816 24576 5915 6178 8451 = true ∧
    paid 4506 5700 4528 2850 40614816 24576 6080 6357 10812 = true) ∧
    (paid 4506 5700 4528 2850 40614816 24576 6260 6541 8229 = true ∧
    (paid 4506 5700 4528 2850 40614816 24576 6390 6670 662 = true ∧
    paid 4506 5700 4528 2850 40614816 24576 5520 5725 343 = true)))) ∧
    (((paid 4506 5700 4528 2850 40614816 24576 5595 5799 2973 = true ∧
    paid 4506 5700 4528 2850 40614816 24576 5675 5875 5000 = true) ∧
    (paid 4506 5700 4528 2850 40614816 24576 5745 5953 6318 = true ∧
    (paid 4506 5700 4528 2850 40614816 24576 5825 6032 6459 = true ∧
    paid 4506 5700 4528 2850 40614816 24576 5900 6113 6756 = true))) ∧
    ((paid 4506 5700 4528 2850 40614816 24576 5980 6196 7076 = true ∧
    (paid 4506 5700 4528 2850 40614816 24576 6065 6281 7525 = true ∧
    paid 4506 5700 4528 2850 40614816 24576 6155 6367 9117 = true)) ∧
    (paid 4506 5700 4528 2850 40614816 24576 6235 6455 9198 = true ∧
    (paid 4506 5700 4528 2850 40614816 24576 6325 6545 5409 = true ∧
    paid 4506 5700 4528 2850 40614816 24576 6350 6637 4067 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann79 :
    ((((paid 4528 5728 4549 2863 41008032 24576 5270 5754 423 = true ∧
    paid 4528 5728 4549 2863 41008032 24576 5650 6152 13607 = true) ∧
    (paid 4528 5728 4549 2863 41008032 24576 6025 6577 17150 = true ∧
    (paid 4528 5728 4549 2863 41008032 24576 5585 5837 3346 = true ∧
    paid 4528 5728 4549 2863 41008032 24576 5745 6005 7898 = true))) ∧
    ((paid 4528 5728 4549 2863 41008032 24576 5915 6178 8436 = true ∧
    paid 4528 5728 4549 2863 41008032 24576 6080 6357 9959 = true) ∧
    (paid 4528 5728 4549 2863 41008032 24576 6260 6541 9376 = true ∧
    (paid 4528 5728 4549 2863 41008032 24576 6390 6670 3511 = true ∧
    paid 4528 5728 4549 2863 41008032 24576 5595 5799 1941 = true)))) ∧
    (((paid 4528 5728 4549 2863 41008032 24576 5675 5875 4260 = true ∧
    paid 4528 5728 4549 2863 41008032 24576 5745 5953 6214 = true) ∧
    (paid 4528 5728 4549 2863 41008032 24576 5825 6032 6455 = true ∧
    (paid 4528 5728 4549 2863 41008032 24576 5900 6113 6785 = true ∧
    paid 4528 5728 4549 2863 41008032 24576 5980 6196 6983 = true))) ∧
    ((paid 4528 5728 4549 2863 41008032 24576 6065 6281 7243 = true ∧
    paid 4528 5728 4549 2863 41008032 24576 6155 6367 8044 = true) ∧
    (paid 4528 5728 4549 2863 41008032 24576 6235 6455 10245 = true ∧
    (paid 4528 5728 4549 2863 41008032 24576 6325 6545 6864 = true ∧
    paid 4528 5728 4549 2863 41008032 24576 6350 6637 5745 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann80 :
    ((((paid 4549 5755 4571 2877 41401248 24576 5650 6152 12880 = true ∧
    paid 4549 5755 4571 2877 41401248 24576 6025 6577 18092 = true) ∧
    (paid 4549 5755 4571 2877 41401248 24576 5585 5837 2389 = true ∧
    paid 4549 5755 4571 2877 41401248 24576 5745 6005 7244 = true)) ∧
    ((paid 4549 5755 4571 2877 41401248 24576 5915 6178 8230 = true ∧
    paid 4549 5755 4571 2877 41401248 24576 6080 6357 9561 = true) ∧
    (paid 4549 5755 4571 2877 41401248 24576 6260 6541 10511 = true ∧
    (paid 4549 5755 4571 2877 41401248 24576 6390 6670 5295 = true ∧
    paid 4549 5755 4571 2877 41401248 24576 5595 5799 993 = true)))) ∧
    (((paid 4549 5755 4571 2877 41401248 24576 5675 5875 3601 = true ∧
    paid 4549 5755 4571 2877 41401248 24576 5745 5953 5613 = true) ∧
    (paid 4549 5755 4571 2877 41401248 24576 5825 6032 6352 = true ∧
    (paid 4549 5755 4571 2877 41401248 24576 5900 6113 6673 = true ∧
    paid 4549 5755 4571 2877 41401248 24576 5980 6196 6814 = true))) ∧
    ((paid 4549 5755 4571 2877 41401248 24576 6065 6281 7056 = true ∧
    paid 4549 5755 4571 2877 41401248 24576 6155 6367 7622 = true) ∧
    (paid 4549 5755 4571 2877 41401248 24576 6235 6455 10976 = true ∧
    (paid 4549 5755 4571 2877 41401248 24576 6325 6545 8086 = true ∧
    paid 4549 5755 4571 2877 41401248 24576 6350 6637 7066 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann81 :
    ((((paid 4571 5782 4592 2891 41794464 24576 5650 6152 12299 = true ∧
    paid 4571 5782 4592 2891 41794464 24576 6025 6577 18914 = true) ∧
    (paid 4571 5782 4592 2891 41794464 24576 5585 5837 1404 = true ∧
    paid 4571 5782 4592 2891 41794464 24576 5745 6005 6562 = true)) ∧
    ((paid 4571 5782 4592 2891 41794464 24576 5915 6178 8335 = true ∧
    paid 4571 5782 4592 2891 41794464 24576 6080 6357 9301 = true) ∧
    (paid 4571 5782 4592 2891 41794464 24576 6260 6541 11353 = true ∧
    (paid 4571 5782 4592 2891 41794464 24576 6390 6670 6584 = true ∧
    paid 4571 5782 4592 2891 41794464 24576 5595 5799 154 = true)))) ∧
    (((paid 4571 5782 4592 2891 41794464 24576 5675 5875 2691 = true ∧
    paid 4571 5782 4592 2891 41794464 24576 5745 5953 4896 = true) ∧
    (paid 4571 5782 4592 2891 41794464 24576 5825 6032 6326 = true ∧
    (paid 4571 5782 4592 2891 41794464 24576 5900 6113 6664 = true ∧
    paid 4571 5782 4592 2891 41794464 24576 5980 6196 6926 = true))) ∧
    ((paid 4571 5782 4592 2891 41794464 24576 6065 6281 7058 = true ∧
    paid 4571 5782 4592 2891 41794464 24576 6155 6367 7217 = true) ∧
    (paid 4571 5782 4592 2891 41794464 24576 6235 6455 9042 = true ∧
    (paid 4571 5782 4592 2891 41794464 24576 6325 6545 9077 = true ∧
    paid 4571 5782 4592 2891 41794464 24576 6350 6637 8160 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann82 :
    ((((paid 4592 5809 4614 2904 42187680 24576 5650 6152 11417 = true ∧
    paid 4592 5809 4614 2904 42187680 24576 6025 6577 19825 = true) ∧
    (paid 4592 5809 4614 2904 42187680 24576 5585 5837 412 = true ∧
    paid 4592 5809 4614 2904 42187680 24576 5745 6005 5807 = true)) ∧
    ((paid 4592 5809 4614 2904 42187680 24576 5915 6178 8148 = true ∧
    paid 4592 5809 4614 2904 42187680 24576 6080 6357 9041 = true) ∧
    (paid 4592 5809 4614 2904 42187680 24576 6260 6541 12400 = true ∧
    (paid 4592 5809 4614 2904 42187680 24576 6390 6670 7793 = true ∧
    paid 4592 5809 4614 2904 42187680 24576 5675 5875 1760 = true)))) ∧
    (((paid 4592 5809 4614 2904 42187680 24576 5745 5953 4180 = true ∧
    paid 4592 5809 4614 2904 42187680 24576 5825 6032 6061 = true) ∧
    (paid 4592 5809 4614 2904 42187680 24576 5900 6113 6507 = true ∧
    paid 4592 5809 4614 2904 42187680 24576 5980 6196 6753 = true)) ∧
    ((paid 4592 5809 4614 2904 42187680 24576 6065 6281 6880 = true ∧
    paid 4592 5809 4614 2904 42187680 24576 6155 6367 7014 = true) ∧
    (paid 4592 5809 4614 2904 42187680 24576 6235 6455 8197 = true ∧
    (paid 4592 5809 4614 2904 42187680 24576 6325 6545 10204 = true ∧
    paid 4592 5809 4614 2904 42187680 24576 6350 6637 9339 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann83 :
    ((((paid 4614 5836 4635 2918 42580896 24576 5650 6152 10550 = true ∧
    paid 4614 5836 4635 2918 42580896 24576 6025 6577 20705 = true) ∧
    (paid 4614 5836 4635 2918 42580896 24576 5745 6005 5095 = true ∧
    paid 4614 5836 4635 2918 42580896 24576 5915 6178 7986 = true)) ∧
    ((paid 4614 5836 4635 2918 42580896 24576 6080 6357 8860 = true ∧
    paid 4614 5836 4635 2918 42580896 24576 6260 6541 12699 = true) ∧
    (paid 4614 5836 4635 2918 42580896 24576 6390 6670 8984 = true ∧
    paid 4614 5836 4635 2918 42580896 24576 5675 5875 767 = true))) ∧
    (((paid 4614 5836 4635 2918 42580896 24576 5745 5953 3466 = true ∧
    paid 4614 5836 4635 2918 42580896 24576 5825 6032 5467 = true) ∧
    (paid 4614 5836 4635 2918 42580896 24576 5900 6113 6391 = true ∧
    paid 4614 5836 4635 2918 42580896 24576 5980 6196 6666 = true)) ∧
    ((paid 4614 5836 4635 2918 42580896 24576 6065 6281 6745 = true ∧
    paid 4614 5836 4635 2918 42580896 24576 6155 6367 6927 = true) ∧
    (paid 4614 5836 4635 2918 42580896 24576 6235 6455 7799 = true ∧
    (paid 4614 5836 4635 2918 42580896 24576 6325 6545 10862 = true ∧
    paid 4614 5836 4635 2918 42580896 24576 6350 6637 10407 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann84 :
    ((((paid 4635 5863 4656 2931 42974112 24576 5650 6152 9862 = true ∧
    paid 4635 5863 4656 2931 42974112 24576 6025 6577 21127 = true) ∧
    (paid 4635 5863 4656 2931 42974112 24576 5745 6005 4362 = true ∧
    paid 4635 5863 4656 2931 42974112 24576 5915 6178 7951 = true)) ∧
    ((paid 4635 5863 4656 2931 42974112 24576 6080 6357 8732 = true ∧
    paid 4635 5863 4656 2931 42974112 24576 6260 6541 10679 = true) ∧
    (paid 4635 5863 4656 2931 42974112 24576 6390 6670 9969 = true ∧
    paid 4635 5863 4656 2931 42974112 24576 5675 5875 70 = true))) ∧
    (((paid 4635 5863 4656 2931 42974112 24576 5745 5953 2541 = true ∧
    paid 4635 5863 4656 2931 42974112 24576 5825 6032 4759 = true) ∧
    (paid 4635 5863 4656 2931 42974112 24576 5900 6113 6339 = true ∧
    paid 4635 5863 4656 2931 42974112 24576 5980 6196 6605 = true)) ∧
    ((paid 4635 5863 4656 2931 42974112 24576 6065 6281 6729 = true ∧
    paid 4635 5863 4656 2931 42974112 24576 6155 6367 6740 = true) ∧
    (paid 4635 5863 4656 2931 42974112 24576 6235 6455 7400 = true ∧
    (paid 4635 5863 4656 2931 42974112 24576 6325 6545 8943 = true ∧
    paid 4635 5863 4656 2931 42974112 24576 6350 6637 11331 = true))))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann85 :
    ((((paid 4656 5890 4677 2945 43367328 24576 5650 6152 9071 = true ∧
    paid 4656 5890 4677 2945 43367328 24576 6025 6577 19278 = true) ∧
    (paid 4656 5890 4677 2945 43367328 24576 5745 6005 3459 = true ∧
    paid 4656 5890 4677 2945 43367328 24576 5915 6178 7765 = true)) ∧
    ((paid 4656 5890 4677 2945 43367328 24576 6080 6357 8579 = true ∧
    paid 4656 5890 4677 2945 43367328 24576 6260 6541 9944 = true) ∧
    (paid 4656 5890 4677 2945 43367328 24576 6390 6670 10997 = true ∧
    paid 4656 5890 4677 2945 43367328 24576 5745 5953 1631 = true))) ∧
    (((paid 4656 5890 4677 2945 43367328 24576 5825 6032 4056 = true ∧
    paid 4656 5890 4677 2945 43367328 24576 5900 6113 6058 = true) ∧
    (paid 4656 5890 4677 2945 43367328 24576 5980 6196 6491 = true ∧
    paid 4656 5890 4677 2945 43367328 24576 6065 6281 6677 = true)) ∧
    ((paid 4656 5890 4677 2945 43367328 24576 6155 6367 6646 = true ∧
    paid 4656 5890 4677 2945 43367328 24576 6235 6455 7195 = true) ∧
    (paid 4656 5890 4677 2945 43367328 24576 6325 6545 8154 = true ∧
    paid 4656 5890 4677 2945 43367328 24576 6350 6637 12347 = true)))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann86 :
    ((((paid 4677 5916 4698 2958 43760544 24576 5650 6152 8286 = true ∧
    paid 4677 5916 4698 2958 43760544 24576 6025 6577 18215 = true) ∧
    (paid 4677 5916 4698 2958 43760544 24576 5745 6005 2566 = true ∧
    paid 4677 5916 4698 2958 43760544 24576 5915 6178 7350 = true)) ∧
    ((paid 4677 5916 4698 2958 43760544 24576 6080 6357 8477 = true ∧
    paid 4677 5916 4698 2958 43760544 24576 6260 6541 9419 = true) ∧
    (paid 4677 5916 4698 2958 43760544 24576 6390 6670 11906 = true ∧
    paid 4677 5916 4698 2958 43760544 24576 5745 5953 736 = true))) ∧
    (((paid 4677 5916 4698 2958 43760544 24576 5825 6032 3404 = true ∧
    paid 4677 5916 4698 2958 43760544 24576 5900 6113 5480 = true) ∧
    (paid 4677 5916 4698 2958 43760544 24576 5980 6196 6444 = true ∧
    paid 4677 5916 4698 2958 43760544 24576 6065 6281 6587 = true)) ∧
    ((paid 4677 5916 4698 2958 43760544 24576 6155 6367 6552 = true ∧
    paid 4677 5916 4698 2958 43760544 24576 6235 6455 7005 = true) ∧
    (paid 4677 5916 4698 2958 43760544 24576 6325 6545 7592 = true ∧
    paid 4677 5916 4698 2958 43760544 24576 6350 6637 12879 = true)))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann87 :
    ((((paid 4698 5943 4719 2971 44153760 24576 5650 6152 7332 = true ∧
    paid 4698 5943 4719 2971 44153760 24576 6025 6577 17699 = true) ∧
    (paid 4698 5943 4719 2971 44153760 24576 5745 6005 1631 = true ∧
    paid 4698 5943 4719 2971 44153760 24576 5915 6178 6660 = true)) ∧
    ((paid 4698 5943 4719 2971 44153760 24576 6080 6357 8402 = true ∧
    paid 4698 5943 4719 2971 44153760 24576 6260 6541 9228 = true) ∧
    (paid 4698 5943 4719 2971 44153760 24576 6390 6670 12736 = true ∧
    paid 4698 5943 4719 2971 44153760 24576 5745 5953 49 = true))) ∧
    (((paid 4698 5943 4719 2971 44153760 24576 5825 6032 2521 = true ∧
    paid 4698 5943 4719 2971 44153760 24576 5900 6113 4753 = true) ∧
    (paid 4698 5943 4719 2971 44153760 24576 5980 6196 6332 = true ∧
    paid 4698 5943 4719 2971 44153760 24576 6065 6281 6482 = true)) ∧
    ((paid 4698 5943 4719 2971 44153760 24576 6155 6367 6481 = true ∧
    paid 4698 5943 4719 2971 44153760 24576 6235 6455 6935 = true) ∧
    (paid 4698 5943 4719 2971 44153760 24576 6325 6545 7295 = true ∧
    paid 4698 5943 4719 2971 44153760 24576 6350 6637 11087 = true)))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann88 :
    (((paid 4719 5970 4740 2984 44546976 24576 5650 6152 6283 = true ∧
    (paid 4719 5970 4740 2984 44546976 24576 6025 6577 17218 = true ∧
    paid 4719 5970 4740 2984 44546976 24576 5745 6005 677 = true)) ∧
    ((paid 4719 5970 4740 2984 44546976 24576 5915 6178 5961 = true ∧
    paid 4719 5970 4740 2984 44546976 24576 6080 6357 8393 = true) ∧
    (paid 4719 5970 4740 2984 44546976 24576 6260 6541 8931 = true ∧
    paid 4719 5970 4740 2984 44546976 24576 6390 6670 10977 = true))) ∧
    (((paid 4719 5970 4740 2984 44546976 24576 5825 6032 1590 = true ∧
    paid 4719 5970 4740 2984 44546976 24576 5900 6113 4076 = true) ∧
    (paid 4719 5970 4740 2984 44546976 24576 5980 6196 6076 = true ∧
    paid 4719 5970 4740 2984 44546976 24576 6065 6281 6440 = true)) ∧
    ((paid 4719 5970 4740 2984 44546976 24576 6155 6367 6500 = true ∧
    paid 4719 5970 4740 2984 44546976 24576 6235 6455 6798 = true) ∧
    (paid 4719 5970 4740 2984 44546976 24576 6325 6545 7062 = true ∧
    paid 4719 5970 4740 2984 44546976 24576 6350 6637 10040 = true)))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann89 :
    (((paid 4740 5996 4760 2998 44940192 24576 5650 6152 5360 = true ∧
    (paid 4740 5996 4760 2998 44940192 24576 6025 6577 16838 = true ∧
    paid 4740 5996 4760 2998 44940192 24576 5745 6005 50 = true)) ∧
    ((paid 4740 5996 4760 2998 44940192 24576 5915 6178 5336 = true ∧
    paid 4740 5996 4760 2998 44940192 24576 6080 6357 8190 = true) ∧
    (paid 4740 5996 4760 2998 44940192 24576 6260 6541 8774 = true ∧
    paid 4740 5996 4760 2998 44940192 24576 6390 6670 10052 = true))) ∧
    (((paid 4740 5996 4760 2998 44940192 24576 5825 6032 703 = true ∧
    paid 4740 5996 4760 2998 44940192 24576 5900 6113 3426 = true) ∧
    (paid 4740 5996 4760 2998 44940192 24576 5980 6196 5470 = true ∧
    paid 4740 5996 4760 2998 44940192 24576 6065 6281 6274 = true)) ∧
    ((paid 4740 5996 4760 2998 44940192 24576 6155 6367 6338 = true ∧
    paid 4740 5996 4760 2998 44940192 24576 6235 6455 6637 = true) ∧
    (paid 4740 5996 4760 2998 44940192 24576 6325 6545 6943 = true ∧
    paid 4740 5996 4760 2998 44940192 24576 6350 6637 9660 = true)))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann90 :
    (((paid 4760 6022 4781 3011 45333408 24576 5650 6152 4407 = true ∧
    (paid 4760 6022 4781 3011 45333408 24576 6025 6577 16411 = true ∧
    paid 4760 6022 4781 3011 45333408 24576 5915 6178 4642 = true)) ∧
    ((paid 4760 6022 4781 3011 45333408 24576 6080 6357 8186 = true ∧
    paid 4760 6022 4781 3011 45333408 24576 6260 6541 8659 = true) ∧
    (paid 4760 6022 4781 3011 45333408 24576 6390 6670 9406 = true ∧
    paid 4760 6022 4781 3011 45333408 24576 5825 6032 64 = true))) ∧
    ((paid 4760 6022 4781 3011 45333408 24576 5900 6113 2542 = true ∧
    (paid 4760 6022 4781 3011 45333408 24576 5980 6196 4845 = true ∧
    paid 4760 6022 4781 3011 45333408 24576 6065 6281 6315 = true)) ∧
    ((paid 4760 6022 4781 3011 45333408 24576 6155 6367 6335 = true ∧
    paid 4760 6022 4781 3011 45333408 24576 6235 6455 6660 = true) ∧
    (paid 4760 6022 4781 3011 45333408 24576 6325 6545 6820 = true ∧
    paid 4760 6022 4781 3011 45333408 24576 6350 6637 9337 = true)))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann91 :
    (((paid 4781 6048 4802 3024 45726624 24576 5650 6152 3382 = true ∧
    (paid 4781 6048 4802 3024 45726624 24576 6025 6577 15660 = true ∧
    paid 4781 6048 4802 3024 45726624 24576 5915 6178 3903 = true)) ∧
    (paid 4781 6048 4802 3024 45726624 24576 6080 6357 8035 = true ∧
    (paid 4781 6048 4802 3024 45726624 24576 6260 6541 8448 = true ∧
    paid 4781 6048 4802 3024 45726624 24576 6390 6670 9059 = true))) ∧
    ((paid 4781 6048 4802 3024 45726624 24576 5900 6113 1676 = true ∧
    (paid 4781 6048 4802 3024 45726624 24576 5980 6196 4178 = true ∧
    paid 4781 6048 4802 3024 45726624 24576 6065 6281 6095 = true)) ∧
    ((paid 4781 6048 4802 3024 45726624 24576 6155 6367 6238 = true ∧
    paid 4781 6048 4802 3024 45726624 24576 6235 6455 6616 = true) ∧
    (paid 4781 6048 4802 3024 45726624 24576 6325 6545 6685 = true ∧
    paid 4781 6048 4802 3024 45726624 24576 6350 6637 9041 = true)))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann92 :
    (((paid 4802 6074 4822 3037 46119840 24576 5650 6152 2430 = true ∧
    (paid 4802 6074 4822 3037 46119840 24576 6025 6577 15060 = true ∧
    paid 4802 6074 4822 3037 46119840 24576 5915 6178 3031 = true)) ∧
    (paid 4802 6074 4822 3037 46119840 24576 6080 6357 7713 = true ∧
    (paid 4802 6074 4822 3037 46119840 24576 6260 6541 8440 = true ∧
    paid 4802 6074 4822 3037 46119840 24576 6390 6670 8908 = true))) ∧
    ((paid 4802 6074 4822 3037 46119840 24576 5900 6113 792 = true ∧
    (paid 4802 6074 4822 3037 46119840 24576 5980 6196 3501 = true ∧
    paid 4802 6074 4822 3037 46119840 24576 6065 6281 5553 = true)) ∧
    ((paid 4802 6074 4822 3037 46119840 24576 6155 6367 6136 = true ∧
    paid 4802 6074 4822 3037 46119840 24576 6235 6455 6597 = true) ∧
    (paid 4802 6074 4822 3037 46119840 24576 6325 6545 6676 = true ∧
    paid 4802 6074 4822 3037 46119840 24576 6350 6637 8918 = true)))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann93 :
    (((paid 4822 6100 4842 3050 46513056 24576 5650 6152 1422 = true ∧
    (paid 4822 6100 4842 3050 46513056 24576 6025 6577 14379 = true ∧
    paid 4822 6100 4842 3050 46513056 24576 5915 6178 2162 = true)) ∧
    (paid 4822 6100 4842 3050 46513056 24576 6080 6357 7066 = true ∧
    (paid 4822 6100 4842 3050 46513056 24576 6260 6541 8295 = true ∧
    paid 4822 6100 4842 3050 46513056 24576 6390 6670 8663 = true))) ∧
    ((paid 4822 6100 4842 3050 46513056 24576 5900 6113 99 = true ∧
    (paid 4822 6100 4842 3050 46513056 24576 5980 6196 2730 = true ∧
    paid 4822 6100 4842 3050 46513056 24576 6065 6281 4950 = true)) ∧
    ((paid 4822 6100 4842 3050 46513056 24576 6155 6367 6061 = true ∧
    paid 4822 6100 4842 3050 46513056 24576 6235 6455 6400 = true) ∧
    (paid 4822 6100 4842 3050 46513056 24576 6325 6545 6555 = true ∧
    paid 4822 6100 4842 3050 46513056 24576 6350 6637 8736 = true)))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann94 :
    (((paid 4842 6126 4863 3062 46906272 24576 5650 6152 424 = true ∧
    (paid 4842 6126 4863 3062 46906272 24576 6025 6577 13681 = true ∧
    paid 4842 6126 4863 3062 46906272 24576 5915 6178 1264 = true)) ∧
    (paid 4842 6126 4863 3062 46906272 24576 6080 6357 6449 = true ∧
    (paid 4842 6126 4863 3062 46906272 24576 6260 6541 8220 = true ∧
    paid 4842 6126 4863 3062 46906272 24576 6390 6670 8508 = true))) ∧
    ((paid 4842 6126 4863 3062 46906272 24576 5980 6196 1843 = true ∧
    (paid 4842 6126 4863 3062 46906272 24576 6065 6281 4302 = true ∧
    paid 4842 6126 4863 3062 46906272 24576 6155 6367 6000 = true)) ∧
    (paid 4842 6126 4863 3062 46906272 24576 6235 6455 6359 = true ∧
    (paid 4842 6126 4863 3062 46906272 24576 6325 6545 6484 = true ∧
    paid 4842 6126 4863 3062 46906272 24576 6350 6637 8576 = true)))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann95 :
    (((paid 4863 6151 4883 3075 47299488 24576 5650 6152 1 = true ∧
    (paid 4863 6151 4883 3075 47299488 24576 6025 6577 13042 = true ∧
    paid 4863 6151 4883 3075 47299488 24576 5915 6178 398 = true)) ∧
    (paid 4863 6151 4883 3075 47299488 24576 6080 6357 5788 = true ∧
    (paid 4863 6151 4883 3075 47299488 24576 6260 6541 8194 = true ∧
    paid 4863 6151 4883 3075 47299488 24576 6390 6670 8358 = true))) ∧
    ((paid 4863 6151 4883 3075 47299488 24576 5980 6196 971 = true ∧
    (paid 4863 6151 4883 3075 47299488 24576 6065 6281 3629 = true ∧
    paid 4863 6151 4883 3075 47299488 24576 6155 6367 5664 = true)) ∧
    (paid 4863 6151 4883 3075 47299488 24576 6235 6455 6268 = true ∧
    (paid 4863 6151 4883 3075 47299488 24576 6325 6545 6476 = true ∧
    paid 4863 6151 4883 3075 47299488 24576 6350 6637 8471 = true)))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann96 :
    (((paid 4883 6177 4903 3088 47692704 24576 6025 6577 12470 = true ∧
    paid 4883 6177 4903 3088 47692704 24576 6080 6357 5193 = true) ∧
    (paid 4883 6177 4903 3088 47692704 24576 6260 6541 8094 = true ∧
    (paid 4883 6177 4903 3088 47692704 24576 6390 6670 8247 = true ∧
    paid 4883 6177 4903 3088 47692704 24576 5980 6196 202 = true))) ∧
    ((paid 4883 6177 4903 3088 47692704 24576 6065 6281 2951 = true ∧
    paid 4883 6177 4903 3088 47692704 24576 6155 6367 5057 = true) ∧
    (paid 4883 6177 4903 3088 47692704 24576 6235 6455 6236 = true ∧
    (paid 4883 6177 4903 3088 47692704 24576 6325 6545 6407 = true ∧
    paid 4883 6177 4903 3088 47692704 24576 6350 6637 8375 = true)))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann97 :
    (((paid 4903 6202 4923 3101 48085920 24576 6025 6577 11789 = true ∧
    paid 4903 6202 4923 3101 48085920 24576 6080 6357 4552 = true) ∧
    (paid 4903 6202 4923 3101 48085920 24576 6260 6541 8028 = true ∧
    paid 4903 6202 4923 3101 48085920 24576 6390 6670 8163 = true)) ∧
    ((paid 4903 6202 4923 3101 48085920 24576 6065 6281 2096 = true ∧
    paid 4903 6202 4923 3101 48085920 24576 6155 6367 4468 = true) ∧
    (paid 4903 6202 4923 3101 48085920 24576 6235 6455 6183 = true ∧
    (paid 4903 6202 4923 3101 48085920 24576 6325 6545 6318 = true ∧
    paid 4903 6202 4923 3101 48085920 24576 6350 6637 8335 = true)))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann98 :
    (((paid 4923 6228 4943 3113 48479136 24576 6025 6577 11025 = true ∧
    paid 4923 6228 4943 3113 48479136 24576 6080 6357 3777 = true) ∧
    (paid 4923 6228 4943 3113 48479136 24576 6260 6541 7897 = true ∧
    paid 4923 6228 4943 3113 48479136 24576 6390 6670 8119 = true)) ∧
    ((paid 4923 6228 4943 3113 48479136 24576 6065 6281 1232 = true ∧
    paid 4923 6228 4943 3113 48479136 24576 6155 6367 3813 = true) ∧
    (paid 4923 6228 4943 3113 48479136 24576 6235 6455 5866 = true ∧
    (paid 4923 6228 4943 3113 48479136 24576 6325 6545 6238 = true ∧
    paid 4923 6228 4943 3113 48479136 24576 6350 6637 8270 = true)))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann99 :
    (((paid 4943 6253 4963 3126 48872352 24576 6025 6577 10427 = true ∧
    paid 4943 6253 4963 3126 48872352 24576 6080 6357 2963 = true) ∧
    (paid 4943 6253 4963 3126 48872352 24576 6260 6541 7599 = true ∧
    paid 4943 6253 4963 3126 48872352 24576 6390 6670 8071 = true)) ∧
    ((paid 4943 6253 4963 3126 48872352 24576 6065 6281 442 = true ∧
    paid 4943 6253 4963 3126 48872352 24576 6155 6367 3190 = true) ∧
    (paid 4943 6253 4963 3126 48872352 24576 6235 6455 5289 = true ∧
    (paid 4943 6253 4963 3126 48872352 24576 6325 6545 6166 = true ∧
    paid 4943 6253 4963 3126 48872352 24576 6350 6637 8250 = true)))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann100 :
    (((paid 4963 6278 4982 3138 49265568 24576 6025 6577 9624 = true ∧
    paid 4963 6278 4982 3138 49265568 24576 6080 6357 2153 = true) ∧
    (paid 4963 6278 4982 3138 49265568 24576 6260 6541 7029 = true ∧
    paid 4963 6278 4982 3138 49265568 24576 6390 6670 7968 = true)) ∧
    ((paid 4963 6278 4982 3138 49265568 24576 6065 6281 6 = true ∧
    paid 4963 6278 4982 3138 49265568 24576 6155 6367 2419 = true) ∧
    (paid 4963 6278 4982 3138 49265568 24576 6235 6455 4742 = true ∧
    (paid 4963 6278 4982 3138 49265568 24576 6325 6545 6080 = true ∧
    paid 4963 6278 4982 3138 49265568 24576 6350 6637 8065 = true)))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann101 :
    (((paid 4982 6303 5002 3151 49658784 24576 6025 6577 9107 = true ∧
    paid 4982 6303 5002 3151 49658784 24576 6080 6357 1292 = true) ∧
    (paid 4982 6303 5002 3151 49658784 24576 6260 6541 6442 = true ∧
    paid 4982 6303 5002 3151 49658784 24576 6390 6670 7899 = true)) ∧
    ((paid 4982 6303 5002 3151 49658784 24576 6155 6367 1580 = true ∧
    paid 4982 6303 5002 3151 49658784 24576 6235 6455 4107 = true) ∧
    (paid 4982 6303 5002 3151 49658784 24576 6325 6545 6022 = true ∧
    paid 4982 6303 5002 3151 49658784 24576 6350 6637 7983 = true))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann102 :
    (((paid 5002 6328 5022 3163 50052000 24576 6025 6577 8268 = true ∧
    paid 5002 6328 5022 3163 50052000 24576 6080 6357 469 = true) ∧
    (paid 5002 6328 5022 3163 50052000 24576 6260 6541 5820 = true ∧
    paid 5002 6328 5022 3163 50052000 24576 6390 6670 7793 = true)) ∧
    ((paid 5002 6328 5022 3163 50052000 24576 6155 6367 764 = true ∧
    paid 5002 6328 5022 3163 50052000 24576 6235 6455 3513 = true) ∧
    (paid 5002 6328 5022 3163 50052000 24576 6325 6545 5557 = true ∧
    paid 5002 6328 5022 3163 50052000 24576 6350 6637 7855 = true))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann103 :
    (((paid 5022 6352 5041 3176 50445216 24576 6025 6577 7427 = true ∧
    paid 5022 6352 5041 3176 50445216 24576 6080 6357 15 = true) ∧
    (paid 5022 6352 5041 3176 50445216 24576 6260 6541 5229 = true ∧
    paid 5022 6352 5041 3176 50445216 24576 6390 6670 7703 = true)) ∧
    ((paid 5022 6352 5041 3176 50445216 24576 6155 6367 109 = true ∧
    paid 5022 6352 5041 3176 50445216 24576 6235 6455 2790 = true) ∧
    (paid 5022 6352 5041 3176 50445216 24576 6325 6545 5002 = true ∧
    paid 5022 6352 5041 3176 50445216 24576 6350 6637 7454 = true))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann104 :
    ((paid 5041 6377 5061 3188 50838432 24576 6025 6577 6615 = true ∧
    (paid 5041 6377 5061 3188 50838432 24576 6260 6541 4640 = true ∧
    paid 5041 6377 5061 3188 50838432 24576 6390 6670 7522 = true)) ∧
    (paid 5041 6377 5061 3188 50838432 24576 6235 6455 2012 = true ∧
    (paid 5041 6377 5061 3188 50838432 24576 6325 6545 4423 = true ∧
    paid 5041 6377 5061 3188 50838432 24576 6350 6637 6897 = true))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann105 :
    ((paid 5061 6402 5080 3200 51231648 24576 6025 6577 5756 = true ∧
    (paid 5061 6402 5080 3200 51231648 24576 6260 6541 4008 = true ∧
    paid 5061 6402 5080 3200 51231648 24576 6390 6670 7011 = true)) ∧
    (paid 5061 6402 5080 3200 51231648 24576 6235 6455 1210 = true ∧
    (paid 5061 6402 5080 3200 51231648 24576 6325 6545 3862 = true ∧
    paid 5061 6402 5080 3200 51231648 24576 6350 6637 6315 = true))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann106 :
    ((paid 5080 6426 5099 3213 51624864 24576 6025 6577 4865 = true ∧
    (paid 5080 6426 5099 3213 51624864 24576 6260 6541 3218 = true ∧
    paid 5080 6426 5099 3213 51624864 24576 6390 6670 6435 = true)) ∧
    (paid 5080 6426 5099 3213 51624864 24576 6235 6455 455 = true ∧
    (paid 5080 6426 5099 3213 51624864 24576 6325 6545 3255 = true ∧
    paid 5080 6426 5099 3213 51624864 24576 6350 6637 5715 = true))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann107 :
    ((paid 5099 6451 5119 3225 52018080 24576 6025 6577 4046 = true ∧
    (paid 5099 6451 5119 3225 52018080 24576 6260 6541 2438 = true ∧
    paid 5099 6451 5119 3225 52018080 24576 6390 6670 5881 = true)) ∧
    (paid 5099 6451 5119 3225 52018080 24576 6235 6455 9 = true ∧
    (paid 5099 6451 5119 3225 52018080 24576 6325 6545 2514 = true ∧
    paid 5099 6451 5119 3225 52018080 24576 6350 6637 5163 = true))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann108 :
    ((paid 5119 6475 5138 3237 52411296 24576 6025 6577 3150 = true ∧
    paid 5119 6475 5138 3237 52411296 24576 6260 6541 1646 = true) ∧
    (paid 5119 6475 5138 3237 52411296 24576 6390 6670 5306 = true ∧
    (paid 5119 6475 5138 3237 52411296 24576 6325 6545 1741 = true ∧
    paid 5119 6475 5138 3237 52411296 24576 6350 6637 4593 = true))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann109 :
    ((paid 5138 6499 5157 3249 52804512 24576 6025 6577 2290 = true ∧
    paid 5138 6499 5157 3249 52804512 24576 6260 6541 875 = true) ∧
    (paid 5138 6499 5157 3249 52804512 24576 6390 6670 4697 = true ∧
    (paid 5138 6499 5157 3249 52804512 24576 6325 6545 971 = true ∧
    paid 5138 6499 5157 3249 52804512 24576 6350 6637 3865 = true))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann110 :
    ((paid 5157 6524 5176 3261 53197728 24576 6025 6577 1408 = true ∧
    paid 5157 6524 5176 3261 53197728 24576 6260 6541 160 = true) ∧
    (paid 5157 6524 5176 3261 53197728 24576 6390 6670 4147 = true ∧
    (paid 5157 6524 5176 3261 53197728 24576 6325 6545 244 = true ∧
    paid 5157 6524 5176 3261 53197728 24576 6350 6637 3140 = true))) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann111 :
    (paid 5176 6548 5195 3273 53590944 24576 6025 6577 516 = true ∧
    (paid 5176 6548 5195 3273 53590944 24576 6390 6670 3373 = true ∧
    paid 5176 6548 5195 3273 53590944 24576 6350 6637 2371 = true)) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann112 :
    (paid 5195 6572 5214 3285 53984160 24576 6025 6577 17 = true ∧
    (paid 5195 6572 5214 3285 53984160 24576 6390 6670 2645 = true ∧
    paid 5195 6572 5214 3285 53984160 24576 6350 6637 1613 = true)) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann113 :
    (paid 5214 6595 5233 3297 54377376 24576 6390 6670 1917 = true ∧
    paid 5214 6595 5233 3297 54377376 24576 6350 6637 854 = true) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann114 :
    (paid 5233 6619 5251 3309 54770592 24576 6390 6670 1136 = true ∧
    paid 5233 6619 5251 3309 54770592 24576 6350 6637 169 = true) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann115 :
    paid 5251 6643 5270 3321 55163808 24576 6390 6670 400 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ann116 :
    paid 5270 6666 5289 3333 55557024 24576 6390 6670 8 = true := by decide +kernel

private theorem bin0 : Required 1096 1162 :=
  span 1 1162 (merge (piece ann0.1)
      (merge (piece ann1.1.1) (piece ann2.1.1)))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin1 : Required 1163 1234 :=
  span 1 1234 (merge
      (merge (piece ann0.2) (piece ann1.1.2))
      (merge (piece ann2.1.2.1) (piece ann3.1.1)))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin2 : Required 1235 1313 :=
  span 1 1313 (merge (piece ann1.2.1)
      (merge (piece ann2.1.2.2) (piece ann3.1.2)))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin3 : Required 1314 1398 :=
  span 1 1398 (merge
      (merge (piece ann1.2.2) (piece ann2.2.1))
      (merge (piece ann3.2.1) (piece ann4.1.1)))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin4 : Required 1399 1484 :=
  span 1 1484 (merge (piece ann2.2.2.1)
      (merge (piece ann3.2.2.1) (piece ann4.1.2)))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin5 : Required 1485 1576 :=
  span 1 1576 (merge
      (merge (piece ann2.2.2.2) (piece ann3.2.2.2))
      (merge (piece ann4.2.1) (piece ann5.1.1)))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin6 : Required 1577 1674 :=
  span 1 1674 (merge (piece ann4.2.2.1)
      (merge (piece ann5.1.2) (piece ann6.1.1)))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin7 : Required 1675 1780 :=
  span 1 1780 (merge (piece ann4.2.2.2)
      (merge (piece ann5.2.1) (piece ann6.1.2)))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin8 : Required 1781 1896 :=
  span 1 1896 (merge (piece ann5.2.2.1)
      (merge (piece ann6.2.1) (piece ann7.1.1)))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin9 : Required 1897 2015 :=
  span 1 2015 (merge
      (merge (piece ann5.2.2.2) (piece ann6.2.2.1))
      (merge (piece ann7.1.2) (piece ann8.1.1)))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin10 : Required 2016 2143 :=
  span 1 2143 (merge (piece ann6.2.2.2)
      (merge (piece ann7.2.1) (piece ann8.1.2)))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin11 : Required 2144 2282 :=
  span 1 2282 (merge (piece ann7.2.2.1)
      (merge (piece ann8.2.1) (piece ann9.1.1)))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin12 : Required 2283 2432 :=
  span 1 2432 (merge
      (merge (piece ann7.2.2.2) (piece ann8.2.2.1))
      (merge (piece ann9.1.2) (piece ann10.1.1)))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin13 : Required 2433 2593 :=
  span 1 2593 (merge
      (merge (piece ann8.2.2.2) (piece ann9.2.1))
      (merge (piece ann10.1.2) (piece ann11.1.1)))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin14 : Required 2594 2766 :=
  span 1 2766 (merge
      (merge (piece ann9.2.2) (piece ann10.2.1))
      (merge (piece ann11.1.2)
      (merge (piece ann12.1) (piece ann13.1.1))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin15 : Required 2767 2952 :=
  span 1 2952 (merge
      (merge (piece ann10.2.2) (piece ann11.2.1))
      (merge (piece ann12.2.1)
      (merge (piece ann13.1.2) (piece ann14.1.1))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin16 : Required 2953 3153 :=
  span 1 3153 (merge
      (merge (piece ann11.2.2)
      (merge (piece ann12.2.2) (piece ann13.2.1)))
      (merge (piece ann14.1.2)
      (merge (piece ann15.1) (piece ann16.1.1))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin17 : Required 3154 3369 :=
  span 1 3369 (merge
      (merge (piece ann13.2.2)
      (merge (piece ann14.2.1) (piece ann15.2.1)))
      (merge (piece ann16.1.2)
      (merge (piece ann17.1.1) (piece ann18.1.1))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin18 : Required 3370 3601 :=
  span 1 3601 (merge
      (merge
      (merge (piece ann14.2.2) (piece ann15.2.2))
      (merge (piece ann16.2.1) (piece ann17.1.2)))
      (merge
      (merge (piece ann18.1.2.1) (piece ann19.1.1))
      (merge (piece ann20.1.1.1) (piece ann21.1.1.1))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin19 : Required 3602 3850 :=
  span 1 3850 (merge
      (merge
      (merge (piece ann16.2.2) (piece ann17.2.1))
      (merge (piece ann18.1.2.2) (piece ann19.1.2.1)))
      (merge
      (merge (piece ann20.1.1.2) (piece ann21.1.1.2))
      (merge (piece ann22.1.1.1)
      (merge (piece ann23.1.1.1) (piece ann24.1.1.1)))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin20 : Required 3851 4116 :=
  span 1 4116 (merge
      (merge
      (merge (piece ann18.2.1.1) (piece ann19.1.2.2))
      (merge (piece ann20.1.2.1)
      (merge (piece ann21.1.2.1) (piece ann22.1.1.2))))
      (merge
      (merge (piece ann23.1.1.2)
      (merge (piece ann24.1.1.2) (piece ann25.1.1.1)))
      (merge (piece ann26.1.1.1)
      (merge (piece ann27.1.1.1) (piece ann28.1.1.1)))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin21 : Required 4117 4401 :=
  span 1 4401 (merge
      (merge
      (merge (piece ann21.1.2.2)
      (merge (piece ann22.1.2.1) (piece ann23.1.2.1)))
      (merge (piece ann24.1.2.1)
      (merge (piece ann25.1.1.2) (piece ann26.1.1.2))))
      (merge
      (merge (piece ann27.1.1.2)
      (merge (piece ann28.1.1.2) (piece ann29.1.1.1)))
      (merge
      (merge (piece ann30.1.1.1) (piece ann31.1.1.1))
      (merge (piece ann32.1.1.1) (piece ann33.1.1.1)))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin22 : Required 4402 4706 :=
  span 1 4706 (merge
      (merge
      (merge (piece ann24.1.2.2.1)
      (merge (piece ann25.1.2.1) (piece ann26.1.2.1)))
      (merge
      (merge (piece ann27.1.2.1) (piece ann28.1.2.1))
      (merge (piece ann29.1.1.2) (piece ann30.1.1.2.1))))
      (merge
      (merge
      (merge (piece ann31.1.1.2.1) (piece ann32.1.1.2.1))
      (merge (piece ann33.1.1.2.1) (piece ann34.1.1.1)))
      (merge
      (merge (piece ann35.1.1.1.1) (piece ann36.1.1.1.1))
      (merge (piece ann37.1.1.1.1) (piece ann38.1.1.1.1)))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin23 : Required 4707 5032 :=
  span 1 5032 (merge
      (merge
      (merge
      (merge (piece ann28.1.2.2.1) (piece ann29.1.2.1))
      (merge (piece ann30.1.1.2.2) (piece ann31.1.1.2.2)))
      (merge
      (merge (piece ann32.1.1.2.2) (piece ann33.1.1.2.2))
      (merge (piece ann34.1.1.2.1)
      (merge (piece ann35.1.1.1.2) (piece ann36.1.1.1.2)))))
      (merge
      (merge
      (merge (piece ann37.1.1.1.2) (piece ann38.1.1.1.2))
      (merge (piece ann39.1.1.1.1) (piece ann40.1.1.1.1)))
      (merge
      (merge (piece ann41.1.1.1.1) (piece ann42.1.1.1.1))
      (merge (piece ann43.1.1.1.1)
      (merge (piece ann44.1.1.1.1) (piece ann45.1.1.1.1))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin24 : Required 5033 5381 :=
  span 1 5381 (merge
      (merge
      (merge
      (merge (piece ann33.1.2.1.1) (piece ann34.1.1.2.2))
      (merge (piece ann35.1.1.2.1)
      (merge (piece ann36.1.1.2.1) (piece ann37.1.1.2.1))))
      (merge
      (merge (piece ann38.1.1.2.1)
      (merge (piece ann39.1.1.1.2) (piece ann40.1.1.1.2)))
      (merge (piece ann41.1.1.1.2)
      (merge (piece ann42.1.1.1.2.1) (piece ann43.1.1.1.2)))))
      (merge
      (merge
      (merge (piece ann44.1.1.1.2)
      (merge (piece ann45.1.1.1.2) (piece ann46.1.1.1.1)))
      (merge (piece ann47.1.1.1.1)
      (merge (piece ann48.1.1.1.1) (piece ann49.1.1.1.1))))
      (merge
      (merge (piece ann50.1.1.1.1)
      (merge (piece ann51.1.1.1.1) (piece ann52.1.1.1.1)))
      (merge (piece ann53.1.1.1.1)
      (merge (piece ann54.1.1.1.1) (piece ann55.1.1.1.1))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin25 : Required 5382 5754 :=
  span 1 5754 (merge
      (merge
      (merge
      (merge (piece ann38.1.1.2.2.1)
      (merge (piece ann39.1.1.2.1) (piece ann40.1.1.2.1)))
      (merge
      (merge (piece ann41.1.1.2.1) (piece ann42.1.1.1.2.2))
      (merge (piece ann43.1.1.2.1) (piece ann44.1.1.2.1))))
      (merge
      (merge (piece ann45.1.1.2.1)
      (merge (piece ann46.1.1.1.2) (piece ann47.1.1.1.2)))
      (merge
      (merge (piece ann48.1.1.1.2) (piece ann49.1.1.1.2))
      (merge (piece ann50.1.1.1.2) (piece ann51.1.1.1.2)))))
      (merge
      (merge
      (merge (piece ann52.1.1.1.2)
      (merge (piece ann53.1.1.1.2) (piece ann54.1.1.1.2)))
      (merge
      (merge (piece ann55.1.1.1.2) (piece ann56.1.1.1.1))
      (merge (piece ann57.1.1.1.1) (piece ann58.1.1.1.1))))
      (merge
      (merge
      (merge (piece ann59.1.1.1.1) (piece ann60.1.1.1.1))
      (merge (piece ann61.1.1.1.1) (piece ann62.1.1.1.1)))
      (merge
      (merge (piece ann63.1.1.1.1) (piece ann64.1.1.1.1))
      (merge (piece ann65.1.1.1.1) (piece ann66.1.1.1.1))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin26 : Required 5755 6152 :=
  span 1 6152 (merge
      (merge
      (merge
      (merge
      (merge (piece ann45.1.1.2.2.1) (piece ann46.1.1.2.1))
      (merge (piece ann47.1.1.2.1) (piece ann48.1.1.2.1)))
      (merge
      (merge (piece ann49.1.1.2.1) (piece ann50.1.1.2.1))
      (merge (piece ann51.1.1.2.1) (piece ann52.1.1.2.1))))
      (merge
      (merge
      (merge (piece ann53.1.1.2.1) (piece ann54.1.1.2.1))
      (merge (piece ann55.1.1.2.1) (piece ann56.1.1.1.2)))
      (merge
      (merge (piece ann57.1.1.1.2) (piece ann58.1.1.1.2))
      (merge (piece ann59.1.1.1.2)
      (merge (piece ann60.1.1.1.2) (piece ann61.1.1.1.2))))))
      (merge
      (merge
      (merge
      (merge (piece ann62.1.1.1.2) (piece ann63.1.1.1.2))
      (merge (piece ann64.1.1.1.2) (piece ann65.1.1.1.2)))
      (merge
      (merge (piece ann66.1.1.1.2) (piece ann67.1.1.1.1))
      (merge (piece ann68.1.1.1.1)
      (merge (piece ann69.1.1.1.1) (piece ann70.1.1.1.1)))))
      (merge
      (merge
      (merge (piece ann71.1.1.1.1) (piece ann72.1.1.1.1))
      (merge (piece ann73.1.1.1.1) (piece ann74.1.1.1.1)))
      (merge
      (merge (piece ann75.1.1.1.1) (piece ann76.1.1.1.1))
      (merge (piece ann77.1.1.1.1)
      (merge (piece ann78.1.1.1.1) (piece ann79.1.1.1.1)))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin27 : Required 6153 6577 :=
  span 1 6577 (merge
      (merge
      (merge
      (merge
      (merge (piece ann55.1.1.2.2.1) (piece ann56.1.1.2.1))
      (merge (piece ann57.1.1.2.1)
      (merge (piece ann58.1.1.2.1) (piece ann59.1.1.2.1))))
      (merge
      (merge (piece ann60.1.1.2.1) (piece ann61.1.1.2.1))
      (merge (piece ann62.1.1.2.1)
      (merge (piece ann63.1.1.2.1) (piece ann64.1.1.2.1)))))
      (merge
      (merge
      (merge (piece ann65.1.1.2.1) (piece ann66.1.1.2.1))
      (merge (piece ann67.1.1.1.2)
      (merge (piece ann68.1.1.1.2) (piece ann69.1.1.1.2))))
      (merge
      (merge (piece ann70.1.1.1.2) (piece ann71.1.1.1.2))
      (merge (piece ann72.1.1.1.2)
      (merge (piece ann73.1.1.1.2) (piece ann74.1.1.1.2))))))
      (merge
      (merge
      (merge
      (merge (piece ann75.1.1.1.2) (piece ann76.1.1.1.2))
      (merge (piece ann77.1.1.1.2)
      (merge (piece ann78.1.1.1.2) (piece ann79.1.1.1.2))))
      (merge
      (merge (piece ann80.1.1.1.1) (piece ann81.1.1.1.1))
      (merge (piece ann82.1.1.1.1)
      (merge (piece ann83.1.1.1.1) (piece ann84.1.1.1.1)))))
      (merge
      (merge
      (merge (piece ann85.1.1.1.1) (piece ann86.1.1.1.1))
      (merge (piece ann87.1.1.1.1)
      (merge (piece ann88.1.1.1) (piece ann89.1.1.1))))
      (merge
      (merge (piece ann90.1.1.1)
      (merge (piece ann91.1.1.1) (piece ann92.1.1.1)))
      (merge (piece ann93.1.1.1)
      (merge (piece ann94.1.1.1) (piece ann95.1.1.1)))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin28 : Required 6578 7029 :=
  span 1 7029 (merge
      (merge
      (merge
      (merge
      (merge (piece ann67.1.1.2.1) (piece ann68.1.1.2.1))
      (merge (piece ann69.1.1.2.1)
      (merge (piece ann70.1.1.2.1) (piece ann71.1.1.2.1))))
      (merge
      (merge (piece ann72.1.1.2.1)
      (merge (piece ann73.1.1.2.1) (piece ann74.1.1.2.1)))
      (merge (piece ann75.1.1.2.1)
      (merge (piece ann76.1.1.2.1) (piece ann77.1.1.2.1)))))
      (merge
      (merge
      (merge (piece ann78.1.1.2.1)
      (merge (piece ann79.1.1.2.1) (piece ann80.1.1.1.2)))
      (merge (piece ann81.1.1.1.2)
      (merge (piece ann82.1.1.1.2) (piece ann83.1.1.1.2))))
      (merge
      (merge (piece ann84.1.1.1.2)
      (merge (piece ann85.1.1.1.2) (piece ann86.1.1.1.2)))
      (merge (piece ann87.1.1.1.2)
      (merge (piece ann88.1.1.2.1) (piece ann89.1.1.2.1))))))
      (merge
      (merge
      (merge
      (merge (piece ann90.1.1.2.1) (piece ann91.1.1.2.1))
      (merge (piece ann92.1.1.2.1)
      (merge (piece ann93.1.1.2.1) (piece ann94.1.1.2.1))))
      (merge
      (merge (piece ann95.1.1.2.1)
      (merge (piece ann96.1.1.1) (piece ann97.1.1.1)))
      (merge (piece ann98.1.1.1)
      (merge (piece ann99.1.1.1) (piece ann100.1.1.1)))))
      (merge
      (merge
      (merge (piece ann101.1.1.1)
      (merge (piece ann102.1.1.1) (piece ann103.1.1.1)))
      (merge (piece ann104.1.1)
      (merge (piece ann105.1.1) (piece ann106.1.1))))
      (merge
      (merge (piece ann107.1.1)
      (merge (piece ann108.1.1) (piece ann109.1.1)))
      (merge (piece ann110.1.1)
      (merge (piece ann111.1) (piece ann112.1)))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin29 : Required 7030 7206 :=
  span 2 3603 (merge
      (merge (piece ann17.2.2.1)
      (merge (piece ann18.2.1.2) (piece ann19.2.1.1)))
      (merge
      (merge (piece ann20.1.2.2) (piece ann21.2.1.1))
      (merge (piece ann22.1.2.2) (piece ann23.1.2.2.1))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin30 : Required 7207 7390 :=
  span 2 3695 (merge
      (merge
      (merge (piece ann17.2.2.2) (piece ann18.2.2.1))
      (merge (piece ann19.2.1.2) (piece ann20.2.1.1)))
      (merge
      (merge (piece ann21.2.1.2) (piece ann22.2.1.1))
      (merge (piece ann23.1.2.2.2) (piece ann24.1.2.2.2))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin31 : Required 7391 7578 :=
  span 2 3789 (merge
      (merge
      (merge (piece ann18.2.2.2) (piece ann19.2.2.1))
      (merge (piece ann20.2.1.2) (piece ann21.2.2.1)))
      (merge
      (merge (piece ann22.2.1.2) (piece ann23.2.1.1))
      (merge (piece ann24.2.1.1)
      (merge (piece ann25.1.2.2.1) (piece ann26.1.2.2.1)))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin32 : Required 7579 7774 :=
  span 2 3887 (merge
      (merge
      (merge (piece ann19.2.2.2) (piece ann20.2.2.1))
      (merge (piece ann21.2.2.2.1) (piece ann22.2.2.1)))
      (merge
      (merge (piece ann23.2.1.2) (piece ann24.2.1.2.1))
      (merge (piece ann25.1.2.2.2)
      (merge (piece ann26.1.2.2.2) (piece ann27.1.2.2.1)))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin33 : Required 7775 7978 :=
  span 2 3989 (merge
      (merge
      (merge (piece ann20.2.2.2) (piece ann21.2.2.2.2))
      (merge (piece ann22.2.2.2.1) (piece ann23.2.2.1)))
      (merge
      (merge (piece ann24.2.1.2.2) (piece ann25.2.1.1))
      (merge (piece ann26.2.1.1)
      (merge (piece ann27.1.2.2.2) (piece ann28.1.2.2.2)))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin34 : Required 7979 8188 :=
  span 2 4094 (merge
      (merge
      (merge (piece ann22.2.2.2.2) (piece ann23.2.2.2.1))
      (merge (piece ann24.2.2.1) (piece ann25.2.1.2)))
      (merge
      (merge (piece ann26.2.1.2) (piece ann27.2.1.1))
      (merge (piece ann28.2.1.1)
      (merge (piece ann29.1.2.2.1) (piece ann30.1.2.1)))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin35 : Required 8189 8406 :=
  span 2 4203 (merge
      (merge
      (merge (piece ann23.2.2.2.2) (piece ann24.2.2.2.1))
      (merge (piece ann25.2.2.1)
      (merge (piece ann26.2.2.1) (piece ann27.2.1.2))))
      (merge
      (merge (piece ann28.2.1.2.1) (piece ann29.1.2.2.2))
      (merge (piece ann30.1.2.2.1)
      (merge (piece ann31.1.2.1) (piece ann32.1.2.1.1)))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin36 : Required 8407 8632 :=
  span 2 4316 (merge
      (merge
      (merge (piece ann24.2.2.2.2) (piece ann25.2.2.2.1))
      (merge (piece ann26.2.2.2.1)
      (merge (piece ann27.2.2.1) (piece ann28.2.1.2.2))))
      (merge
      (merge (piece ann29.2.1.1)
      (merge (piece ann30.1.2.2.2) (piece ann31.1.2.2.1)))
      (merge (piece ann32.1.2.1.2)
      (merge (piece ann33.1.2.1.2) (piece ann34.1.2.1.1)))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin37 : Required 8633 8866 :=
  span 2 4433 (merge
      (merge
      (merge (piece ann25.2.2.2.2)
      (merge (piece ann26.2.2.2.2) (piece ann27.2.2.2.1)))
      (merge (piece ann28.2.2.1)
      (merge (piece ann29.2.1.2) (piece ann30.2.1.1))))
      (merge
      (merge (piece ann31.1.2.2.2)
      (merge (piece ann32.1.2.2.1) (piece ann33.1.2.2.1)))
      (merge
      (merge (piece ann34.1.2.1.2) (piece ann35.1.1.2.2))
      (merge (piece ann36.1.1.2.2) (piece ann37.1.1.2.2)))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin38 : Required 8867 9106 :=
  span 2 4553 (merge
      (merge
      (merge (piece ann27.2.2.2.2)
      (merge (piece ann28.2.2.2.1) (piece ann29.2.2.1)))
      (merge (piece ann30.2.1.2.1)
      (merge (piece ann31.2.1.1) (piece ann32.1.2.2.2))))
      (merge
      (merge (piece ann33.1.2.2.2)
      (merge (piece ann34.1.2.2.1) (piece ann35.1.2.1.1)))
      (merge
      (merge (piece ann36.1.2.1.1) (piece ann37.1.2.1.1))
      (merge (piece ann38.1.1.2.2.2) (piece ann39.1.1.2.2.1)))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin39 : Required 9107 9354 :=
  span 2 4677 (merge
      (merge
      (merge (piece ann28.2.2.2.2)
      (merge (piece ann29.2.2.2.1) (piece ann30.2.1.2.2)))
      (merge
      (merge (piece ann31.2.1.2.1) (piece ann32.2.1.1))
      (merge (piece ann33.2.1.1.1) (piece ann34.1.2.2.2))))
      (merge
      (merge
      (merge (piece ann35.1.2.1.2) (piece ann36.1.2.1.2))
      (merge (piece ann37.1.2.1.2) (piece ann38.1.2.1.1)))
      (merge
      (merge (piece ann39.1.1.2.2.2) (piece ann40.1.1.2.2.1))
      (merge (piece ann41.1.1.2.2.1) (piece ann42.1.1.2.1)))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin40 : Required 9355 9612 :=
  span 2 4806 (merge
      (merge
      (merge (piece ann30.2.2.1)
      (merge (piece ann31.2.1.2.2) (piece ann32.2.1.2.1)))
      (merge
      (merge (piece ann33.2.1.1.2) (piece ann34.2.1.1.1))
      (merge (piece ann35.1.2.2.1) (piece ann36.1.2.2.1))))
      (merge
      (merge
      (merge (piece ann37.1.2.2.1) (piece ann38.1.2.1.2))
      (merge (piece ann39.1.2.1.1) (piece ann40.1.1.2.2.2)))
      (merge
      (merge (piece ann41.1.1.2.2.2) (piece ann42.1.1.2.2.1))
      (merge (piece ann43.1.1.2.2.1) (piece ann44.1.1.2.2.1)))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin41 : Required 9613 9878 :=
  span 2 4939 (merge
      (merge
      (merge
      (merge (piece ann32.2.1.2.2) (piece ann33.2.1.2.1))
      (merge (piece ann34.2.1.1.2) (piece ann35.1.2.2.2)))
      (merge
      (merge (piece ann36.1.2.2.2) (piece ann37.1.2.2.2.1))
      (merge (piece ann38.1.2.2.1) (piece ann39.1.2.1.2))))
      (merge
      (merge
      (merge (piece ann40.1.2.1.1) (piece ann41.1.2.1.1))
      (merge (piece ann42.1.1.2.2.2) (piece ann43.1.1.2.2.2)))
      (merge
      (merge (piece ann44.1.1.2.2.2) (piece ann45.1.1.2.2.2))
      (merge (piece ann46.1.1.2.2.1)
      (merge (piece ann47.1.1.2.2.1) (piece ann48.1.1.2.2.1))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin42 : Required 9879 10154 :=
  span 2 5077 (merge
      (merge
      (merge
      (merge (piece ann35.2.1.1.1) (piece ann36.2.1.1.1))
      (merge (piece ann37.1.2.2.2.2) (piece ann38.1.2.2.2.1)))
      (merge
      (merge (piece ann39.1.2.2.1) (piece ann40.1.2.1.2))
      (merge (piece ann41.1.2.1.2.1)
      (merge (piece ann42.1.2.1.1) (piece ann43.1.2.1.1)))))
      (merge
      (merge
      (merge (piece ann44.1.2.1.1) (piece ann45.1.2.1.1))
      (merge (piece ann46.1.1.2.2.2) (piece ann47.1.1.2.2.2)))
      (merge
      (merge (piece ann48.1.1.2.2.2) (piece ann49.1.1.2.2.1))
      (merge (piece ann50.1.1.2.2.1)
      (merge (piece ann51.1.1.2.2.1) (piece ann52.1.1.2.2.1))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin43 : Required 10155 10438 :=
  span 2 5219 (merge
      (merge
      (merge
      (merge (piece ann37.2.1.1.1) (piece ann38.1.2.2.2.2))
      (merge (piece ann39.1.2.2.2.1)
      (merge (piece ann40.1.2.2.1) (piece ann41.1.2.1.2.2))))
      (merge
      (merge (piece ann42.1.2.1.2.1) (piece ann43.1.2.1.2.1))
      (merge (piece ann44.1.2.1.2.1)
      (merge (piece ann45.1.2.1.2.1) (piece ann46.1.2.1.1)))))
      (merge
      (merge
      (merge (piece ann47.1.2.1.1) (piece ann48.1.2.1.1))
      (merge (piece ann49.1.1.2.2.2)
      (merge (piece ann50.1.1.2.2.2) (piece ann51.1.1.2.2.2))))
      (merge
      (merge (piece ann52.1.1.2.2.2) (piece ann53.1.1.2.2.1))
      (merge (piece ann54.1.1.2.2.1)
      (merge (piece ann55.1.1.2.2.2) (piece ann56.1.1.2.2.1))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin44 : Required 10439 10732 :=
  span 2 5366 (merge
      (merge
      (merge
      (merge (piece ann40.1.2.2.2.1) (piece ann41.1.2.2.1))
      (merge (piece ann42.1.2.1.2.2)
      (merge (piece ann43.1.2.1.2.2) (piece ann44.1.2.1.2.2))))
      (merge
      (merge (piece ann45.1.2.1.2.2)
      (merge (piece ann46.1.2.1.2.1) (piece ann47.1.2.1.2.1)))
      (merge (piece ann48.1.2.1.2.1)
      (merge (piece ann49.1.2.1.1) (piece ann50.1.2.1.1)))))
      (merge
      (merge
      (merge (piece ann51.1.2.1.1) (piece ann52.1.2.1.1))
      (merge (piece ann53.1.1.2.2.2)
      (merge (piece ann54.1.1.2.2.2) (piece ann55.1.2.1.1))))
      (merge
      (merge (piece ann56.1.1.2.2.2)
      (merge (piece ann57.1.1.2.2.1) (piece ann58.1.1.2.2.1)))
      (merge (piece ann59.1.1.2.2.1)
      (merge (piece ann60.1.1.2.2.1) (piece ann61.1.1.2.2.1))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin45 : Required 10733 11036 :=
  span 2 5518 (merge
      (merge
      (merge
      (merge (piece ann42.1.2.2.1)
      (merge (piece ann43.1.2.2.1) (piece ann44.1.2.2.1)))
      (merge (piece ann45.1.2.2.1)
      (merge (piece ann46.1.2.1.2.2) (piece ann47.1.2.1.2.2))))
      (merge
      (merge (piece ann48.1.2.1.2.2)
      (merge (piece ann49.1.2.1.2) (piece ann50.1.2.1.2.1)))
      (merge (piece ann51.1.2.1.2)
      (merge (piece ann52.1.2.1.2.1) (piece ann53.1.2.1.1)))))
      (merge
      (merge
      (merge (piece ann54.1.2.1.1)
      (merge (piece ann55.1.2.1.2.1) (piece ann56.1.2.1.1)))
      (merge (piece ann57.1.1.2.2.2)
      (merge (piece ann58.1.1.2.2.2) (piece ann59.1.1.2.2.2))))
      (merge
      (merge (piece ann60.1.1.2.2.2)
      (merge (piece ann61.1.1.2.2.2) (piece ann62.1.1.2.2.1)))
      (merge
      (merge (piece ann63.1.1.2.2.1) (piece ann64.1.1.2.2.1))
      (merge (piece ann65.1.1.2.2.1) (piece ann66.1.1.2.2.1))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin46 : Required 11037 11350 :=
  span 2 5675 (merge
      (merge
      (merge
      (merge (piece ann45.1.2.2.2.1)
      (merge (piece ann46.1.2.2.1) (piece ann47.1.2.2.1)))
      (merge (piece ann48.1.2.2.1)
      (merge (piece ann49.1.2.2.1) (piece ann50.1.2.1.2.2))))
      (merge
      (merge (piece ann51.1.2.2.1)
      (merge (piece ann52.1.2.1.2.2) (piece ann53.1.2.1.2)))
      (merge
      (merge (piece ann54.1.2.1.2.1) (piece ann55.1.2.1.2.2))
      (merge (piece ann56.1.2.1.2.1) (piece ann57.1.2.1.1)))))
      (merge
      (merge
      (merge (piece ann58.1.2.1.1)
      (merge (piece ann59.1.2.1.1) (piece ann60.1.2.1.1)))
      (merge
      (merge (piece ann61.1.2.1.1) (piece ann62.1.1.2.2.2))
      (merge (piece ann63.1.1.2.2.2) (piece ann64.1.1.2.2.2))))
      (merge
      (merge (piece ann65.1.1.2.2.2)
      (merge (piece ann66.1.1.2.2.2) (piece ann67.1.1.2.2)))
      (merge
      (merge (piece ann68.1.1.2.2.1) (piece ann69.1.1.2.2.1))
      (merge (piece ann70.1.1.2.2.1) (piece ann71.1.1.2.2.1))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin47 : Required 11351 11674 :=
  span 2 5837 (merge
      (merge
      (merge
      (merge (piece ann49.1.2.2.2.1)
      (merge (piece ann50.1.2.2.1) (piece ann51.1.2.2.2.1)))
      (merge
      (merge (piece ann52.1.2.2.1) (piece ann53.1.2.2.1))
      (merge (piece ann54.1.2.1.2.2) (piece ann55.1.2.2.1))))
      (merge
      (merge (piece ann56.1.2.1.2.2)
      (merge (piece ann57.1.2.1.2) (piece ann58.1.2.1.2.1)))
      (merge
      (merge (piece ann59.1.2.1.2) (piece ann60.1.2.1.2))
      (merge (piece ann61.1.2.1.2) (piece ann62.1.2.1.1)))))
      (merge
      (merge
      (merge (piece ann63.1.2.1.1)
      (merge (piece ann64.1.2.1.1) (piece ann65.1.2.1.1)))
      (merge
      (merge (piece ann66.1.2.1.1) (piece ann67.1.2.1.1))
      (merge (piece ann68.1.1.2.2.2) (piece ann69.1.1.2.2.2))))
      (merge
      (merge
      (merge (piece ann70.1.1.2.2.2) (piece ann71.1.1.2.2.2))
      (merge (piece ann72.1.1.2.2) (piece ann73.1.1.2.2.1)))
      (merge
      (merge (piece ann74.1.1.2.2.1) (piece ann75.1.1.2.2.1))
      (merge (piece ann76.1.1.2.2.1) (piece ann77.1.1.2.2.1))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin48 : Required 11675 12010 :=
  span 2 6005 (merge
      (merge
      (merge
      (merge (piece ann54.1.2.2.1)
      (merge (piece ann55.1.2.2.2.1) (piece ann56.1.2.2.1)))
      (merge
      (merge (piece ann57.1.2.2.1) (piece ann58.1.2.1.2.2))
      (merge (piece ann59.1.2.2.1) (piece ann60.1.2.2.1))))
      (merge
      (merge (piece ann61.1.2.2.1)
      (merge (piece ann62.1.2.1.2) (piece ann63.1.2.1.2)))
      (merge
      (merge (piece ann64.1.2.1.2) (piece ann65.1.2.1.2))
      (merge (piece ann66.1.2.1.2) (piece ann67.1.2.1.2)))))
      (merge
      (merge
      (merge (piece ann68.1.2.1.1)
      (merge (piece ann69.1.2.1.1) (piece ann70.1.2.1.1)))
      (merge
      (merge (piece ann71.1.2.1.1) (piece ann72.1.2.1.1))
      (merge (piece ann73.1.1.2.2.2) (piece ann74.1.1.2.2.2))))
      (merge
      (merge
      (merge (piece ann75.1.1.2.2.2) (piece ann76.1.1.2.2.2))
      (merge (piece ann77.1.1.2.2.2) (piece ann78.1.1.2.2.1)))
      (merge
      (merge (piece ann79.1.1.2.2.1) (piece ann80.1.1.2.1))
      (merge (piece ann81.1.1.2.1) (piece ann82.1.1.2.1))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin49 : Required 12011 12356 :=
  span 2 6178 (merge
      (merge
      (merge
      (merge
      (merge (piece ann58.1.2.2.1) (piece ann59.1.2.2.2.1))
      (merge (piece ann60.1.2.2.2.1) (piece ann61.1.2.2.2.1)))
      (merge
      (merge (piece ann62.1.2.2.1) (piece ann63.1.2.2.1))
      (merge (piece ann64.1.2.2.1) (piece ann65.1.2.2.1))))
      (merge
      (merge
      (merge (piece ann66.1.2.2.1) (piece ann67.1.2.2.1))
      (merge (piece ann68.1.2.1.2) (piece ann69.1.2.1.2)))
      (merge
      (merge (piece ann70.1.2.1.2) (piece ann71.1.2.1.2))
      (merge (piece ann72.1.2.1.2) (piece ann73.1.2.1.1)))))
      (merge
      (merge
      (merge
      (merge (piece ann74.1.2.1.1) (piece ann75.1.2.1.1))
      (merge (piece ann76.1.2.1.1) (piece ann77.1.2.1.1)))
      (merge
      (merge (piece ann78.1.1.2.2.2) (piece ann79.1.1.2.2.2))
      (merge (piece ann80.1.1.2.2) (piece ann81.1.1.2.2))))
      (merge
      (merge
      (merge (piece ann82.1.1.2.2) (piece ann83.1.1.2.1))
      (merge (piece ann84.1.1.2.1) (piece ann85.1.1.2.1)))
      (merge
      (merge (piece ann86.1.1.2.1) (piece ann87.1.1.2.1))
      (merge (piece ann88.1.1.2.2) (piece ann89.1.1.2.2))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin50 : Required 12357 12714 :=
  span 2 6357 (merge
      (merge
      (merge
      (merge
      (merge (piece ann63.1.2.2.2.1) (piece ann64.1.2.2.2.1))
      (merge (piece ann65.1.2.2.2.1) (piece ann66.1.2.2.2.1)))
      (merge
      (merge (piece ann67.1.2.2.2.1) (piece ann68.1.2.2.1))
      (merge (piece ann69.1.2.2.1) (piece ann70.1.2.2.1))))
      (merge
      (merge
      (merge (piece ann71.1.2.2.1) (piece ann72.1.2.2.1))
      (merge (piece ann73.1.2.1.2) (piece ann74.1.2.1.2)))
      (merge
      (merge (piece ann75.1.2.1.2) (piece ann76.1.2.1.2))
      (merge (piece ann77.1.2.1.2) (piece ann78.1.2.1.1)))))
      (merge
      (merge
      (merge
      (merge (piece ann79.1.2.1.1) (piece ann80.1.2.1.1))
      (merge (piece ann81.1.2.1.1) (piece ann82.1.2.1.1)))
      (merge
      (merge (piece ann83.1.1.2.2) (piece ann84.1.1.2.2))
      (merge (piece ann85.1.1.2.2) (piece ann86.1.1.2.2))))
      (merge
      (merge
      (merge (piece ann87.1.1.2.2) (piece ann88.1.2.1.1))
      (merge (piece ann89.1.2.1.1) (piece ann90.1.1.2.2)))
      (merge
      (merge (piece ann91.1.1.2.2) (piece ann92.1.1.2.2))
      (merge (piece ann93.1.1.2.2)
      (merge (piece ann94.1.1.2.2) (piece ann95.1.1.2.2)))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin51 : Required 12715 13082 :=
  span 2 6541 (merge
      (merge
      (merge
      (merge
      (merge (piece ann68.1.2.2.2.1) (piece ann69.1.2.2.2.1))
      (merge (piece ann70.1.2.2.2.1) (piece ann71.1.2.2.2.1)))
      (merge
      (merge (piece ann72.1.2.2.2.1) (piece ann73.1.2.2.1))
      (merge (piece ann74.1.2.2.1)
      (merge (piece ann75.1.2.2.1) (piece ann76.1.2.2.1)))))
      (merge
      (merge
      (merge (piece ann77.1.2.2.1) (piece ann78.1.2.1.2))
      (merge (piece ann79.1.2.1.2) (piece ann80.1.2.1.2)))
      (merge
      (merge (piece ann81.1.2.1.2) (piece ann82.1.2.1.2))
      (merge (piece ann83.1.2.1.1)
      (merge (piece ann84.1.2.1.1) (piece ann85.1.2.1.1))))))
      (merge
      (merge
      (merge
      (merge (piece ann86.1.2.1.1) (piece ann87.1.2.1.1))
      (merge (piece ann88.1.2.1.2) (piece ann89.1.2.1.2)))
      (merge
      (merge (piece ann90.1.2.1.1) (piece ann91.1.2.1))
      (merge (piece ann92.1.2.1)
      (merge (piece ann93.1.2.1) (piece ann94.1.2.1)))))
      (merge
      (merge
      (merge (piece ann95.1.2.1) (piece ann96.1.1.2))
      (merge (piece ann97.1.1.2) (piece ann98.1.1.2)))
      (merge
      (merge (piece ann99.1.1.2) (piece ann100.1.1.2))
      (merge (piece ann101.1.1.2)
      (merge (piece ann102.1.1.2) (piece ann103.1.1.2)))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin52 : Required 13083 13462 :=
  span 2 6731 (merge
      (merge
      (merge
      (merge
      (merge (piece ann74.1.2.2.2.1) (piece ann75.1.2.2.2.1))
      (merge (piece ann76.1.2.2.2.1) (piece ann77.1.2.2.2.1)))
      (merge
      (merge (piece ann78.1.2.2.1) (piece ann79.1.2.2.1))
      (merge (piece ann80.1.2.2.1)
      (merge (piece ann81.1.2.2.1) (piece ann82.1.2.2.1)))))
      (merge
      (merge
      (merge (piece ann83.1.2.1.2) (piece ann84.1.2.1.2))
      (merge (piece ann85.1.2.1.2) (piece ann86.1.2.1.2)))
      (merge
      (merge (piece ann87.1.2.1.2) (piece ann88.1.2.2.1))
      (merge (piece ann89.1.2.2.1)
      (merge (piece ann90.1.2.1.2) (piece ann91.1.2.2.1))))))
      (merge
      (merge
      (merge
      (merge (piece ann92.1.2.2.1) (piece ann93.1.2.2.1))
      (merge (piece ann94.1.2.2.1) (piece ann95.1.2.2.1)))
      (merge
      (merge (piece ann96.1.2.1) (piece ann97.1.2.1))
      (merge (piece ann98.1.2.1)
      (merge (piece ann99.1.2.1) (piece ann100.1.2.1)))))
      (merge
      (merge
      (merge (piece ann101.1.2.1) (piece ann102.1.2.1))
      (merge (piece ann103.1.2.1)
      (merge (piece ann104.1.2.1) (piece ann105.1.2.1))))
      (merge
      (merge (piece ann106.1.2.1) (piece ann107.1.2.1))
      (merge (piece ann108.1.2)
      (merge (piece ann109.1.2) (piece ann110.1.2)))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin53 : Required 13463 13730 :=
  span 2 6865 (merge
      (merge
      (merge
      (merge
      (merge (piece ann78.1.2.2.2.1) (piece ann79.1.2.2.2.1))
      (merge (piece ann80.1.2.2.2.1) (piece ann81.1.2.2.2.1)))
      (merge
      (merge (piece ann82.1.2.2.2.1) (piece ann83.1.2.2.1))
      (merge (piece ann84.1.2.2.1)
      (merge (piece ann85.1.2.2.1) (piece ann86.1.2.2.1)))))
      (merge
      (merge
      (merge (piece ann87.1.2.2.1) (piece ann88.1.2.2.2))
      (merge (piece ann89.1.2.2.2)
      (merge (piece ann90.1.2.2.1) (piece ann91.1.2.2.2))))
      (merge
      (merge (piece ann92.1.2.2.2) (piece ann93.1.2.2.2))
      (merge (piece ann94.1.2.2.2)
      (merge (piece ann95.1.2.2.2) (piece ann96.1.2.2.1))))))
      (merge
      (merge
      (merge
      (merge (piece ann97.1.2.2) (piece ann98.1.2.2))
      (merge (piece ann99.1.2.2)
      (merge (piece ann100.1.2.2) (piece ann101.1.2.2))))
      (merge
      (merge (piece ann102.1.2.2) (piece ann103.1.2.2))
      (merge (piece ann104.1.2.2)
      (merge (piece ann105.1.2.2) (piece ann106.1.2.2)))))
      (merge
      (merge
      (merge (piece ann107.1.2.2) (piece ann108.2.1))
      (merge (piece ann109.2.1)
      (merge (piece ann110.2.1) (piece ann111.2.1))))
      (merge
      (merge (piece ann112.2.1) (piece ann113.1))
      (merge (piece ann114.1)
      (merge (piece ann115) (piece ann116)))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin54 : Required 13731 13875 :=
  span 3 4625 (merge
      (merge
      (merge (piece ann29.2.2.2.2)
      (merge (piece ann30.2.2.2.1) (piece ann31.2.2.1)))
      (merge
      (merge (piece ann32.2.2.1.1) (piece ann33.2.1.2.2))
      (merge (piece ann34.2.1.2.1) (piece ann35.2.1.1.2))))
      (merge
      (merge (piece ann36.2.1.1.2)
      (merge (piece ann37.2.1.1.2) (piece ann38.2.1.1.1)))
      (merge
      (merge (piece ann39.1.2.2.2.2) (piece ann40.1.2.2.2.2))
      (merge (piece ann41.1.2.2.2.1) (piece ann42.1.2.2.2.1)))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin55 : Required 13876 14027 :=
  span 3 4676 (merge
      (merge
      (merge (piece ann30.2.2.2.2)
      (merge (piece ann31.2.2.2.1) (piece ann32.2.2.1.2)))
      (merge
      (merge (piece ann33.2.2.1.1) (piece ann34.2.1.2.2))
      (merge (piece ann35.2.1.2.1) (piece ann36.2.1.2.1))))
      (merge
      (merge (piece ann37.2.1.2.1)
      (merge (piece ann38.2.1.1.2) (piece ann39.2.1.1.1)))
      (merge
      (merge (piece ann40.2.1.1.1) (piece ann41.1.2.2.2.2))
      (merge (piece ann42.1.2.2.2.2) (piece ann43.1.2.2.2.1)))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin56 : Required 14028 14181 :=
  span 3 4727 (merge
      (merge
      (merge (piece ann31.2.2.2.2)
      (merge (piece ann32.2.2.2.1) (piece ann33.2.2.1.2)))
      (merge
      (merge (piece ann34.2.2.1.1) (piece ann35.2.1.2.2))
      (merge (piece ann36.2.1.2.2) (piece ann37.2.1.2.2.1))))
      (merge
      (merge (piece ann38.2.1.2.1)
      (merge (piece ann39.2.1.1.2) (piece ann40.2.1.1.2)))
      (merge
      (merge (piece ann41.2.1.1.1) (piece ann42.2.1.1.1))
      (merge (piece ann43.1.2.2.2.2) (piece ann44.1.2.2.2.1)))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin57 : Required 14182 14337 :=
  span 3 4779 (merge
      (merge
      (merge (piece ann32.2.2.2.2)
      (merge (piece ann33.2.2.2.1) (piece ann34.2.2.1.2)))
      (merge
      (merge (piece ann35.2.2.1.1) (piece ann36.2.2.1.1))
      (merge (piece ann37.2.1.2.2.2) (piece ann38.2.1.2.2.1))))
      (merge
      (merge
      (merge (piece ann39.2.1.2.1) (piece ann40.2.1.2.1))
      (merge (piece ann41.2.1.1.2) (piece ann42.2.1.1.2.1)))
      (merge
      (merge (piece ann43.2.1.1.1) (piece ann44.1.2.2.2.2))
      (merge (piece ann45.1.2.2.2.2) (piece ann46.1.2.2.2.1)))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin58 : Required 14338 14499 :=
  span 3 4833 (merge
      (merge
      (merge (piece ann33.2.2.2.2)
      (merge (piece ann34.2.2.2.1) (piece ann35.2.2.1.2)))
      (merge
      (merge (piece ann36.2.2.1.2) (piece ann37.2.2.1.1))
      (merge (piece ann38.2.1.2.2.2) (piece ann39.2.1.2.2.1))))
      (merge
      (merge
      (merge (piece ann40.2.1.2.2.1) (piece ann41.2.1.2.1))
      (merge (piece ann42.2.1.1.2.2) (piece ann43.2.1.1.2)))
      (merge
      (merge (piece ann44.2.1.1.1) (piece ann45.2.1.1.1))
      (merge (piece ann46.1.2.2.2.2) (piece ann47.1.2.2.2.1)))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin59 : Required 14500 14664 :=
  span 3 4888 (merge
      (merge
      (merge (piece ann34.2.2.2.2)
      (merge (piece ann35.2.2.2.1) (piece ann36.2.2.2.1)))
      (merge
      (merge (piece ann37.2.2.1.2) (piece ann38.2.2.1.1))
      (merge (piece ann39.2.1.2.2.2) (piece ann40.2.1.2.2.2))))
      (merge
      (merge
      (merge (piece ann41.2.1.2.2.1) (piece ann42.2.1.2.1))
      (merge (piece ann43.2.1.2.1) (piece ann44.2.1.1.2)))
      (merge
      (merge (piece ann45.2.1.1.2.1) (piece ann46.2.1.1.1))
      (merge (piece ann47.1.2.2.2.2) (piece ann48.1.2.2.2.1)))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin60 : Required 14665 14832 :=
  span 3 4944 (merge
      (merge
      (merge
      (merge (piece ann35.2.2.2.2) (piece ann36.2.2.2.2.1))
      (merge (piece ann37.2.2.2.1) (piece ann38.2.2.1.2)))
      (merge
      (merge (piece ann39.2.2.1.1) (piece ann40.2.2.1.1))
      (merge (piece ann41.2.1.2.2.2) (piece ann42.2.1.2.2.1))))
      (merge
      (merge
      (merge (piece ann43.2.1.2.2.1) (piece ann44.2.1.2.1))
      (merge (piece ann45.2.1.1.2.2) (piece ann46.2.1.1.2.1)))
      (merge
      (merge (piece ann47.2.1.1.1) (piece ann48.1.2.2.2.2))
      (merge (piece ann49.1.2.2.2.2) (piece ann50.1.2.2.2.1)))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin61 : Required 14833 15006 :=
  span 3 5002 (merge
      (merge
      (merge
      (merge (piece ann36.2.2.2.2.2) (piece ann37.2.2.2.2.1))
      (merge (piece ann38.2.2.2.1) (piece ann39.2.2.1.2)))
      (merge
      (merge (piece ann40.2.2.1.2.1) (piece ann41.2.2.1.1))
      (merge (piece ann42.2.1.2.2.2) (piece ann43.2.1.2.2.2))))
      (merge
      (merge
      (merge (piece ann44.2.1.2.2.1) (piece ann45.2.1.2.1))
      (merge (piece ann46.2.1.1.2.2) (piece ann47.2.1.1.2)))
      (merge
      (merge (piece ann48.2.1.1.1) (piece ann49.2.1.1.1))
      (merge (piece ann50.1.2.2.2.2)
      (merge (piece ann51.1.2.2.2.2) (piece ann52.1.2.2.2.1))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin62 : Required 15007 15183 :=
  span 3 5061 (merge
      (merge
      (merge
      (merge (piece ann37.2.2.2.2.2) (piece ann38.2.2.2.2.1))
      (merge (piece ann39.2.2.2.1) (piece ann40.2.2.1.2.2)))
      (merge
      (merge (piece ann41.2.2.1.2.1) (piece ann42.2.2.1.1))
      (merge (piece ann43.2.2.1.1)
      (merge (piece ann44.2.1.2.2.2) (piece ann45.2.1.2.2.1)))))
      (merge
      (merge
      (merge (piece ann46.2.1.2.1) (piece ann47.2.1.2.1))
      (merge (piece ann48.2.1.1.2) (piece ann49.2.1.1.2)))
      (merge
      (merge (piece ann50.2.1.1.1) (piece ann51.2.1.1.1))
      (merge (piece ann52.1.2.2.2.2)
      (merge (piece ann53.1.2.2.2.1) (piece ann54.1.2.2.2.1))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin63 : Required 15184 15363 :=
  span 3 5121 (merge
      (merge
      (merge
      (merge (piece ann38.2.2.2.2.2) (piece ann39.2.2.2.2.1))
      (merge (piece ann40.2.2.2.1) (piece ann41.2.2.1.2.2)))
      (merge
      (merge (piece ann42.2.2.1.2.1) (piece ann43.2.2.1.2.1))
      (merge (piece ann44.2.2.1.1)
      (merge (piece ann45.2.1.2.2.2) (piece ann46.2.1.2.2.1)))))
      (merge
      (merge
      (merge (piece ann47.2.1.2.2.1) (piece ann48.2.1.2.1))
      (merge (piece ann49.2.1.2.1)
      (merge (piece ann50.2.1.1.2) (piece ann51.2.1.1.2))))
      (merge
      (merge (piece ann52.2.1.1.1) (piece ann53.1.2.2.2.2))
      (merge (piece ann54.1.2.2.2.2)
      (merge (piece ann55.1.2.2.2.2) (piece ann56.1.2.2.2.1))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin64 : Required 15364 15549 :=
  span 3 5183 (merge
      (merge
      (merge
      (merge (piece ann39.2.2.2.2.2) (piece ann40.2.2.2.2.1))
      (merge (piece ann41.2.2.2.1)
      (merge (piece ann42.2.2.1.2.2) (piece ann43.2.2.1.2.2))))
      (merge
      (merge (piece ann44.2.2.1.2.1) (piece ann45.2.2.1.1))
      (merge (piece ann46.2.1.2.2.2)
      (merge (piece ann47.2.1.2.2.2) (piece ann48.2.1.2.2.1)))))
      (merge
      (merge
      (merge (piece ann49.2.1.2.2.1) (piece ann50.2.1.2.1))
      (merge (piece ann51.2.1.2.1)
      (merge (piece ann52.2.1.1.2) (piece ann53.2.1.1.1))))
      (merge
      (merge (piece ann54.2.1.1.1) (piece ann55.2.1.1.1))
      (merge (piece ann56.1.2.2.2.2)
      (merge (piece ann57.1.2.2.2.1) (piece ann58.1.2.2.2.1))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin65 : Required 15550 15738 :=
  span 3 5246 (merge
      (merge
      (merge
      (merge (piece ann40.2.2.2.2.2) (piece ann41.2.2.2.2.1))
      (merge (piece ann42.2.2.2.1)
      (merge (piece ann43.2.2.2.1) (piece ann44.2.2.1.2.2))))
      (merge
      (merge (piece ann45.2.2.1.2.1) (piece ann46.2.2.1.1))
      (merge (piece ann47.2.2.1.1)
      (merge (piece ann48.2.1.2.2.2) (piece ann49.2.1.2.2.2)))))
      (merge
      (merge
      (merge (piece ann50.2.1.2.2.1) (piece ann51.2.1.2.2.1))
      (merge (piece ann52.2.1.2.1)
      (merge (piece ann53.2.1.1.2) (piece ann54.2.1.1.2))))
      (merge
      (merge (piece ann55.2.1.1.2)
      (merge (piece ann56.2.1.1.1) (piece ann57.1.2.2.2.2)))
      (merge (piece ann58.1.2.2.2.2)
      (merge (piece ann59.1.2.2.2.2) (piece ann60.1.2.2.2.2))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin66 : Required 15739 15930 :=
  span 3 5310 (merge
      (merge
      (merge
      (merge (piece ann41.2.2.2.2.2) (piece ann42.2.2.2.2.1))
      (merge (piece ann43.2.2.2.2.1)
      (merge (piece ann44.2.2.2.1) (piece ann45.2.2.1.2.2))))
      (merge
      (merge (piece ann46.2.2.1.2.1)
      (merge (piece ann47.2.2.1.2.1) (piece ann48.2.2.1.1)))
      (merge (piece ann49.2.2.1.1)
      (merge (piece ann50.2.1.2.2.2) (piece ann51.2.1.2.2.2)))))
      (merge
      (merge
      (merge (piece ann52.2.1.2.2.1) (piece ann53.2.1.2.1))
      (merge (piece ann54.2.1.2.1)
      (merge (piece ann55.2.1.2.1) (piece ann56.2.1.1.2))))
      (merge
      (merge (piece ann57.2.1.1.1)
      (merge (piece ann58.2.1.1.1) (piece ann59.2.1.1.1)))
      (merge (piece ann60.2.1.1.1)
      (merge (piece ann61.1.2.2.2.2) (piece ann62.1.2.2.2.1))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin67 : Required 15931 16128 :=
  span 3 5376 (merge
      (merge
      (merge
      (merge (piece ann42.2.2.2.2.2) (piece ann43.2.2.2.2.2))
      (merge (piece ann44.2.2.2.2.1)
      (merge (piece ann45.2.2.2.1) (piece ann46.2.2.1.2.2))))
      (merge
      (merge (piece ann47.2.2.1.2.2)
      (merge (piece ann48.2.2.1.2.1) (piece ann49.2.2.1.2.1)))
      (merge (piece ann50.2.2.1.1)
      (merge (piece ann51.2.2.1.1) (piece ann52.2.1.2.2.2)))))
      (merge
      (merge
      (merge (piece ann53.2.1.2.2.1)
      (merge (piece ann54.2.1.2.2.1) (piece ann55.2.1.2.2.1)))
      (merge (piece ann56.2.1.2.1)
      (merge (piece ann57.2.1.1.2) (piece ann58.2.1.1.2))))
      (merge
      (merge (piece ann59.2.1.1.2)
      (merge (piece ann60.2.1.1.2) (piece ann61.2.1.1.1)))
      (merge (piece ann62.1.2.2.2.2)
      (merge (piece ann63.1.2.2.2.2) (piece ann64.1.2.2.2.2))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin68 : Required 16129 16329 :=
  span 3 5443 (merge
      (merge
      (merge
      (merge (piece ann44.2.2.2.2.2) (piece ann45.2.2.2.2.1))
      (merge (piece ann46.2.2.2.1)
      (merge (piece ann47.2.2.2.1) (piece ann48.2.2.1.2.2))))
      (merge
      (merge (piece ann49.2.2.1.2.2)
      (merge (piece ann50.2.2.1.2.1) (piece ann51.2.2.1.2.1)))
      (merge (piece ann52.2.2.1.1)
      (merge (piece ann53.2.1.2.2.2) (piece ann54.2.1.2.2.2)))))
      (merge
      (merge
      (merge (piece ann55.2.1.2.2.2)
      (merge (piece ann56.2.1.2.2.1) (piece ann57.2.1.2.1)))
      (merge (piece ann58.2.1.2.1)
      (merge (piece ann59.2.1.2.1) (piece ann60.2.1.2.1))))
      (merge
      (merge (piece ann61.2.1.1.2)
      (merge (piece ann62.2.1.1.1) (piece ann63.2.1.1.1)))
      (merge (piece ann64.2.1.1.1)
      (merge (piece ann65.1.2.2.2.2) (piece ann66.1.2.2.2.2))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin69 : Required 16330 16533 :=
  span 3 5511 (merge
      (merge
      (merge
      (merge (piece ann45.2.2.2.2.2)
      (merge (piece ann46.2.2.2.2.1) (piece ann47.2.2.2.2.1)))
      (merge (piece ann48.2.2.2.1)
      (merge (piece ann49.2.2.2.1) (piece ann50.2.2.1.2.2))))
      (merge
      (merge (piece ann51.2.2.1.2.2)
      (merge (piece ann52.2.2.1.2.1) (piece ann53.2.2.1.1)))
      (merge (piece ann54.2.2.1.1)
      (merge (piece ann55.2.2.1.1) (piece ann56.2.1.2.2.2)))))
      (merge
      (merge
      (merge (piece ann57.2.1.2.2.1)
      (merge (piece ann58.2.1.2.2.1) (piece ann59.2.1.2.2.1)))
      (merge (piece ann60.2.1.2.2.1)
      (merge (piece ann61.2.1.2.1) (piece ann62.2.1.1.2))))
      (merge
      (merge (piece ann63.2.1.1.2)
      (merge (piece ann64.2.1.1.2) (piece ann65.2.1.1.1)))
      (merge (piece ann66.2.1.1.1)
      (merge (piece ann67.1.2.2.2.2) (piece ann68.1.2.2.2.2))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin70 : Required 16534 16743 :=
  span 3 5581 (merge
      (merge
      (merge
      (merge (piece ann46.2.2.2.2.2)
      (merge (piece ann47.2.2.2.2.2) (piece ann48.2.2.2.2.1)))
      (merge (piece ann49.2.2.2.2.1)
      (merge (piece ann50.2.2.2.1) (piece ann51.2.2.2.1))))
      (merge
      (merge (piece ann52.2.2.1.2.2)
      (merge (piece ann53.2.2.1.2) (piece ann54.2.2.1.2.1)))
      (merge
      (merge (piece ann55.2.2.1.2.1) (piece ann56.2.2.1.1))
      (merge (piece ann57.2.1.2.2.2) (piece ann58.2.1.2.2.2)))))
      (merge
      (merge
      (merge (piece ann59.2.1.2.2.2)
      (merge (piece ann60.2.1.2.2.2) (piece ann61.2.1.2.2.1)))
      (merge (piece ann62.2.1.2.1)
      (merge (piece ann63.2.1.2.1) (piece ann64.2.1.2.1))))
      (merge
      (merge (piece ann65.2.1.1.2)
      (merge (piece ann66.2.1.1.2) (piece ann67.2.1.1.1)))
      (merge
      (merge (piece ann68.2.1.1.1) (piece ann69.1.2.2.2.2))
      (merge (piece ann70.1.2.2.2.2) (piece ann71.1.2.2.2.2))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin71 : Required 16744 16956 :=
  span 3 5652 (merge
      (merge
      (merge
      (merge (piece ann48.2.2.2.2.2)
      (merge (piece ann49.2.2.2.2.2) (piece ann50.2.2.2.2.1)))
      (merge (piece ann51.2.2.2.2.1)
      (merge (piece ann52.2.2.2.1) (piece ann53.2.2.2.1))))
      (merge
      (merge (piece ann54.2.2.1.2.2)
      (merge (piece ann55.2.2.1.2.2) (piece ann56.2.2.1.2.1)))
      (merge
      (merge (piece ann57.2.2.1.1) (piece ann58.2.2.1.1))
      (merge (piece ann59.2.2.1.1) (piece ann60.2.2.1.1)))))
      (merge
      (merge
      (merge (piece ann61.2.1.2.2.2)
      (merge (piece ann62.2.1.2.2.1) (piece ann63.2.1.2.2.1)))
      (merge (piece ann64.2.1.2.2.1)
      (merge (piece ann65.2.1.2.1) (piece ann66.2.1.2.1))))
      (merge
      (merge (piece ann67.2.1.1.2)
      (merge (piece ann68.2.1.1.2) (piece ann69.2.1.1.1)))
      (merge
      (merge (piece ann70.2.1.1.1) (piece ann71.2.1.1.1))
      (merge (piece ann72.1.2.2.2.2) (piece ann73.1.2.2.2.1))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin72 : Required 16957 17175 :=
  span 3 5725 (merge
      (merge
      (merge
      (merge (piece ann50.2.2.2.2.2)
      (merge (piece ann51.2.2.2.2.2) (piece ann52.2.2.2.2.1)))
      (merge (piece ann53.2.2.2.2.1)
      (merge (piece ann54.2.2.2.1) (piece ann55.2.2.2.1))))
      (merge
      (merge (piece ann56.2.2.1.2.2)
      (merge (piece ann57.2.2.1.2) (piece ann58.2.2.1.2.1)))
      (merge
      (merge (piece ann59.2.2.1.2.1) (piece ann60.2.2.1.2.1))
      (merge (piece ann61.2.2.1.1) (piece ann62.2.1.2.2.2)))))
      (merge
      (merge
      (merge (piece ann63.2.1.2.2.2)
      (merge (piece ann64.2.1.2.2.2) (piece ann65.2.1.2.2.1)))
      (merge
      (merge (piece ann66.2.1.2.2.1) (piece ann67.2.1.2.1))
      (merge (piece ann68.2.1.2.1) (piece ann69.2.1.1.2))))
      (merge
      (merge (piece ann70.2.1.1.2)
      (merge (piece ann71.2.1.1.2) (piece ann72.2.1.1.1)))
      (merge
      (merge (piece ann73.1.2.2.2.2) (piece ann74.1.2.2.2.2))
      (merge (piece ann75.1.2.2.2.2) (piece ann76.1.2.2.2.2))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin73 : Required 17176 17397 :=
  span 3 5799 (merge
      (merge
      (merge
      (merge (piece ann52.2.2.2.2.2)
      (merge (piece ann53.2.2.2.2.2) (piece ann54.2.2.2.2.1)))
      (merge (piece ann55.2.2.2.2.1)
      (merge (piece ann56.2.2.2.1) (piece ann57.2.2.2.1))))
      (merge
      (merge (piece ann58.2.2.1.2.2)
      (merge (piece ann59.2.2.1.2.2) (piece ann60.2.2.1.2.2)))
      (merge
      (merge (piece ann61.2.2.1.2.1) (piece ann62.2.2.1.1))
      (merge (piece ann63.2.2.1.1) (piece ann64.2.2.1.1)))))
      (merge
      (merge
      (merge (piece ann65.2.1.2.2.2)
      (merge (piece ann66.2.1.2.2.2) (piece ann67.2.1.2.2.1)))
      (merge
      (merge (piece ann68.2.1.2.2.1) (piece ann69.2.1.2.1))
      (merge (piece ann70.2.1.2.1) (piece ann71.2.1.2.1))))
      (merge
      (merge (piece ann72.2.1.1.2)
      (merge (piece ann73.2.1.1.1) (piece ann74.2.1.1.1)))
      (merge
      (merge (piece ann75.2.1.1.1) (piece ann76.2.1.1.1))
      (merge (piece ann77.1.2.2.2.2) (piece ann78.1.2.2.2.2))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin74 : Required 17398 17625 :=
  span 3 5875 (merge
      (merge
      (merge
      (merge (piece ann54.2.2.2.2.2)
      (merge (piece ann55.2.2.2.2.2) (piece ann56.2.2.2.2.1)))
      (merge
      (merge (piece ann57.2.2.2.2.1) (piece ann58.2.2.2.1))
      (merge (piece ann59.2.2.2.1) (piece ann60.2.2.2.1))))
      (merge
      (merge (piece ann61.2.2.1.2.2)
      (merge (piece ann62.2.2.1.2) (piece ann63.2.2.1.2.1)))
      (merge
      (merge (piece ann64.2.2.1.2.1) (piece ann65.2.2.1.1))
      (merge (piece ann66.2.2.1.1) (piece ann67.2.1.2.2.2)))))
      (merge
      (merge
      (merge (piece ann68.2.1.2.2.2)
      (merge (piece ann69.2.1.2.2.1) (piece ann70.2.1.2.2.1)))
      (merge
      (merge (piece ann71.2.1.2.2.1) (piece ann72.2.1.2.1))
      (merge (piece ann73.2.1.1.2) (piece ann74.2.1.1.2))))
      (merge
      (merge (piece ann75.2.1.1.2)
      (merge (piece ann76.2.1.1.2) (piece ann77.2.1.1.1)))
      (merge
      (merge (piece ann78.2.1.1.1) (piece ann79.1.2.2.2.2))
      (merge (piece ann80.1.2.2.2.2) (piece ann81.1.2.2.2.2))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin75 : Required 17626 17859 :=
  span 3 5953 (merge
      (merge
      (merge
      (merge (piece ann56.2.2.2.2.2)
      (merge (piece ann57.2.2.2.2.2) (piece ann58.2.2.2.2.1)))
      (merge
      (merge (piece ann59.2.2.2.2.1) (piece ann60.2.2.2.2.1))
      (merge (piece ann61.2.2.2.1) (piece ann62.2.2.2.1))))
      (merge
      (merge (piece ann63.2.2.1.2.2)
      (merge (piece ann64.2.2.1.2.2) (piece ann65.2.2.1.2.1)))
      (merge
      (merge (piece ann66.2.2.1.2.1) (piece ann67.2.2.1.1))
      (merge (piece ann68.2.2.1.1) (piece ann69.2.1.2.2.2)))))
      (merge
      (merge
      (merge (piece ann70.2.1.2.2.2)
      (merge (piece ann71.2.1.2.2.2) (piece ann72.2.1.2.2.1)))
      (merge
      (merge (piece ann73.2.1.2.1) (piece ann74.2.1.2.1))
      (merge (piece ann75.2.1.2.1) (piece ann76.2.1.2.1))))
      (merge
      (merge
      (merge (piece ann77.2.1.1.2) (piece ann78.2.1.1.2))
      (merge (piece ann79.2.1.1.1) (piece ann80.2.1.1.1)))
      (merge
      (merge (piece ann81.2.1.1.1) (piece ann82.1.2.2.2.2))
      (merge (piece ann83.1.2.2.2) (piece ann84.1.2.2.2))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin76 : Required 17860 18096 :=
  span 3 6032 (merge
      (merge
      (merge
      (merge (piece ann58.2.2.2.2.2)
      (merge (piece ann59.2.2.2.2.2) (piece ann60.2.2.2.2.2)))
      (merge
      (merge (piece ann61.2.2.2.2.1) (piece ann62.2.2.2.2.1))
      (merge (piece ann63.2.2.2.1) (piece ann64.2.2.2.1))))
      (merge
      (merge
      (merge (piece ann65.2.2.1.2.2) (piece ann66.2.2.1.2.2))
      (merge (piece ann67.2.2.1.2) (piece ann68.2.2.1.2.1)))
      (merge
      (merge (piece ann69.2.2.1.1) (piece ann70.2.2.1.1))
      (merge (piece ann71.2.2.1.1) (piece ann72.2.1.2.2.2)))))
      (merge
      (merge
      (merge (piece ann73.2.1.2.2.1)
      (merge (piece ann74.2.1.2.2.1) (piece ann75.2.1.2.2.1)))
      (merge
      (merge (piece ann76.2.1.2.2.1) (piece ann77.2.1.2.1))
      (merge (piece ann78.2.1.2.1) (piece ann79.2.1.1.2))))
      (merge
      (merge
      (merge (piece ann80.2.1.1.2) (piece ann81.2.1.1.2))
      (merge (piece ann82.2.1.1.1) (piece ann83.2.1.1.1)))
      (merge
      (merge (piece ann84.2.1.1.1) (piece ann85.1.2.2.2))
      (merge (piece ann86.1.2.2.2) (piece ann87.1.2.2.2))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin77 : Required 18097 18339 :=
  span 3 6113 (merge
      (merge
      (merge
      (merge (piece ann61.2.2.2.2.2)
      (merge (piece ann62.2.2.2.2.2) (piece ann63.2.2.2.2.1)))
      (merge
      (merge (piece ann64.2.2.2.2.1) (piece ann65.2.2.2.1))
      (merge (piece ann66.2.2.2.1) (piece ann67.2.2.2.1))))
      (merge
      (merge
      (merge (piece ann68.2.2.1.2.2) (piece ann69.2.2.1.2))
      (merge (piece ann70.2.2.1.2) (piece ann71.2.2.1.2.1)))
      (merge
      (merge (piece ann72.2.2.1.1) (piece ann73.2.1.2.2.2))
      (merge (piece ann74.2.1.2.2.2) (piece ann75.2.1.2.2.2)))))
      (merge
      (merge
      (merge (piece ann76.2.1.2.2.2)
      (merge (piece ann77.2.1.2.2.1) (piece ann78.2.1.2.2.1)))
      (merge
      (merge (piece ann79.2.1.2.1) (piece ann80.2.1.2.1))
      (merge (piece ann81.2.1.2.1) (piece ann82.2.1.1.2))))
      (merge
      (merge
      (merge (piece ann83.2.1.1.2) (piece ann84.2.1.1.2))
      (merge (piece ann85.2.1.1.1) (piece ann86.2.1.1.1)))
      (merge
      (merge (piece ann87.2.1.1.1) (piece ann88.2.1.1.1))
      (merge (piece ann89.2.1.1.1) (piece ann90.1.2.2.2))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin78 : Required 18340 18588 :=
  span 3 6196 (merge
      (merge
      (merge
      (merge (piece ann63.2.2.2.2.2)
      (merge (piece ann64.2.2.2.2.2) (piece ann65.2.2.2.2.1)))
      (merge
      (merge (piece ann66.2.2.2.2.1) (piece ann67.2.2.2.2.1))
      (merge (piece ann68.2.2.2.1) (piece ann69.2.2.2.1))))
      (merge
      (merge
      (merge (piece ann70.2.2.2.1) (piece ann71.2.2.1.2.2))
      (merge (piece ann72.2.2.1.2) (piece ann73.2.2.1.1)))
      (merge
      (merge (piece ann74.2.2.1.1) (piece ann75.2.2.1.1))
      (merge (piece ann76.2.2.1.1) (piece ann77.2.1.2.2.2)))))
      (merge
      (merge
      (merge
      (merge (piece ann78.2.1.2.2.2) (piece ann79.2.1.2.2.1))
      (merge (piece ann80.2.1.2.2.1) (piece ann81.2.1.2.2.1)))
      (merge
      (merge (piece ann82.2.1.2.1) (piece ann83.2.1.2.1))
      (merge (piece ann84.2.1.2.1) (piece ann85.2.1.1.2))))
      (merge
      (merge
      (merge (piece ann86.2.1.1.2) (piece ann87.2.1.1.2))
      (merge (piece ann88.2.1.1.2) (piece ann89.2.1.1.2)))
      (merge
      (merge (piece ann90.2.1.1) (piece ann91.2.1.1))
      (merge (piece ann92.2.1.1) (piece ann93.2.1.1))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin79 : Required 18589 18843 :=
  span 3 6281 (merge
      (merge
      (merge
      (merge
      (merge (piece ann65.2.2.2.2.2) (piece ann66.2.2.2.2.2))
      (merge (piece ann67.2.2.2.2.2) (piece ann68.2.2.2.2.1)))
      (merge
      (merge (piece ann69.2.2.2.2.1) (piece ann70.2.2.2.2.1))
      (merge (piece ann71.2.2.2.1) (piece ann72.2.2.2.1))))
      (merge
      (merge
      (merge (piece ann73.2.2.1.2) (piece ann74.2.2.1.2))
      (merge (piece ann75.2.2.1.2) (piece ann76.2.2.1.2.1)))
      (merge
      (merge (piece ann77.2.2.1.1) (piece ann78.2.2.1.1))
      (merge (piece ann79.2.1.2.2.2) (piece ann80.2.1.2.2.2)))))
      (merge
      (merge
      (merge
      (merge (piece ann81.2.1.2.2.2) (piece ann82.2.1.2.2))
      (merge (piece ann83.2.1.2.2) (piece ann84.2.1.2.2)))
      (merge
      (merge (piece ann85.2.1.2.1) (piece ann86.2.1.2.1))
      (merge (piece ann87.2.1.2.1) (piece ann88.2.1.2.1))))
      (merge
      (merge
      (merge (piece ann89.2.1.2.1) (piece ann90.2.1.2.1))
      (merge (piece ann91.2.1.2.1) (piece ann92.2.1.2.1)))
      (merge
      (merge (piece ann93.2.1.2.1) (piece ann94.2.1.1))
      (merge (piece ann95.2.1.1) (piece ann96.1.2.2.2))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin80 : Required 18844 19101 :=
  span 3 6367 (merge
      (merge
      (merge
      (merge
      (merge (piece ann68.2.2.2.2.2) (piece ann69.2.2.2.2.2))
      (merge (piece ann70.2.2.2.2.2) (piece ann71.2.2.2.2.1)))
      (merge
      (merge (piece ann72.2.2.2.2.1) (piece ann73.2.2.2.1))
      (merge (piece ann74.2.2.2.1) (piece ann75.2.2.2.1))))
      (merge
      (merge
      (merge (piece ann76.2.2.1.2.2) (piece ann77.2.2.1.2.1))
      (merge (piece ann78.2.2.1.2.1) (piece ann79.2.2.1.1)))
      (merge
      (merge (piece ann80.2.2.1.1) (piece ann81.2.2.1.1))
      (merge (piece ann82.2.2.1.1) (piece ann83.2.2.1.1)))))
      (merge
      (merge
      (merge
      (merge (piece ann84.2.2.1.1) (piece ann85.2.1.2.2))
      (merge (piece ann86.2.1.2.2) (piece ann87.2.1.2.2)))
      (merge
      (merge (piece ann88.2.1.2.2) (piece ann89.2.1.2.2))
      (merge (piece ann90.2.1.2.2) (piece ann91.2.1.2.2))))
      (merge
      (merge
      (merge (piece ann92.2.1.2.2) (piece ann93.2.1.2.2))
      (merge (piece ann94.2.1.2.1) (piece ann95.2.1.2.1)))
      (merge
      (merge (piece ann96.2.1.1) (piece ann97.2.1.1))
      (merge (piece ann98.2.1.1)
      (merge (piece ann99.2.1.1) (piece ann100.2.1.1)))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin81 : Required 19102 19365 :=
  span 3 6455 (merge
      (merge
      (merge
      (merge
      (merge (piece ann71.2.2.2.2.2) (piece ann72.2.2.2.2.2))
      (merge (piece ann73.2.2.2.2.1) (piece ann74.2.2.2.2.1)))
      (merge
      (merge (piece ann75.2.2.2.2.1) (piece ann76.2.2.2.1))
      (merge (piece ann77.2.2.1.2.2) (piece ann78.2.2.1.2.2))))
      (merge
      (merge
      (merge (piece ann79.2.2.1.2) (piece ann80.2.2.1.2))
      (merge (piece ann81.2.2.1.2) (piece ann82.2.2.1.2)))
      (merge
      (merge (piece ann83.2.2.1.2) (piece ann84.2.2.1.2))
      (merge (piece ann85.2.2.1.1) (piece ann86.2.2.1.1)))))
      (merge
      (merge
      (merge
      (merge (piece ann87.2.2.1.1) (piece ann88.2.2.1.1))
      (merge (piece ann89.2.2.1.1) (piece ann90.2.2.1.1)))
      (merge
      (merge (piece ann91.2.2.1.1) (piece ann92.2.2.1.1))
      (merge (piece ann93.2.2.1.1) (piece ann94.2.1.2.2))))
      (merge
      (merge
      (merge (piece ann95.2.1.2.2) (piece ann96.2.1.2))
      (merge (piece ann97.2.1.2) (piece ann98.2.1.2)))
      (merge
      (merge (piece ann99.2.1.2) (piece ann100.2.1.2))
      (merge (piece ann101.2.1.1)
      (merge (piece ann102.2.1.1) (piece ann103.2.1.1)))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin82 : Required 19366 19635 :=
  span 3 6545 (merge
      (merge
      (merge
      (merge
      (merge (piece ann73.2.2.2.2.2) (piece ann74.2.2.2.2.2))
      (merge (piece ann75.2.2.2.2.2) (piece ann76.2.2.2.2.1)))
      (merge
      (merge (piece ann77.2.2.2.1) (piece ann78.2.2.2.1))
      (merge (piece ann79.2.2.2.1) (piece ann80.2.2.2.1))))
      (merge
      (merge
      (merge (piece ann81.2.2.2.1) (piece ann82.2.2.2.1))
      (merge (piece ann83.2.2.2.1) (piece ann84.2.2.2.1)))
      (merge
      (merge (piece ann85.2.2.1.2) (piece ann86.2.2.1.2))
      (merge (piece ann87.2.2.1.2)
      (merge (piece ann88.2.2.1.2) (piece ann89.2.2.1.2))))))
      (merge
      (merge
      (merge
      (merge (piece ann90.2.2.1.2) (piece ann91.2.2.1.2))
      (merge (piece ann92.2.2.1.2) (piece ann93.2.2.1.2)))
      (merge
      (merge (piece ann94.2.2.1) (piece ann95.2.2.1))
      (merge (piece ann96.2.2.1)
      (merge (piece ann97.2.2.1) (piece ann98.2.2.1)))))
      (merge
      (merge
      (merge (piece ann99.2.2.1) (piece ann100.2.2.1))
      (merge (piece ann101.2.1.2) (piece ann102.2.1.2)))
      (merge
      (merge (piece ann103.2.1.2) (piece ann104.2.1))
      (merge (piece ann105.2.1)
      (merge (piece ann106.2.1) (piece ann107.2.1)))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin83 : Required 19636 19911 :=
  span 3 6637 (merge
      (merge
      (merge
      (merge
      (merge (piece ann76.2.2.2.2.2) (piece ann77.2.2.2.2.1))
      (merge (piece ann78.2.2.2.2.1) (piece ann79.2.2.2.2.1)))
      (merge
      (merge (piece ann80.2.2.2.2.1) (piece ann81.2.2.2.2.1))
      (merge (piece ann82.2.2.2.2.1) (piece ann83.2.2.2.2.1))))
      (merge
      (merge
      (merge (piece ann84.2.2.2.2.1) (piece ann85.2.2.2.1))
      (merge (piece ann86.2.2.2.1) (piece ann87.2.2.2.1)))
      (merge
      (merge (piece ann88.2.2.2.1) (piece ann89.2.2.2.1))
      (merge (piece ann90.2.2.2.1)
      (merge (piece ann91.2.2.2.1) (piece ann92.2.2.2.1))))))
      (merge
      (merge
      (merge
      (merge (piece ann93.2.2.2.1) (piece ann94.2.2.2.1))
      (merge (piece ann95.2.2.2.1) (piece ann96.2.2.2.1)))
      (merge
      (merge (piece ann97.2.2.2.1) (piece ann98.2.2.2.1))
      (merge (piece ann99.2.2.2.1)
      (merge (piece ann100.2.2.2.1) (piece ann101.2.2.1)))))
      (merge
      (merge
      (merge (piece ann102.2.2.1) (piece ann103.2.2.1))
      (merge (piece ann104.2.2.1) (piece ann105.2.2.1)))
      (merge
      (merge (piece ann106.2.2.1) (piece ann107.2.2.1))
      (merge (piece ann108.2.2.1)
      (merge (piece ann109.2.2.1) (piece ann110.2.2.1)))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem bin84 : Required 19912 20000 :=
  span 3 6667 (merge
      (merge
      (merge
      (merge
      (merge (piece ann77.2.2.2.2.2) (piece ann78.2.2.2.2.2))
      (merge (piece ann79.2.2.2.2.2) (piece ann80.2.2.2.2.2)))
      (merge
      (merge (piece ann81.2.2.2.2.2) (piece ann82.2.2.2.2.2))
      (merge (piece ann83.2.2.2.2.2)
      (merge (piece ann84.2.2.2.2.2) (piece ann85.2.2.2.2)))))
      (merge
      (merge
      (merge (piece ann86.2.2.2.2) (piece ann87.2.2.2.2))
      (merge (piece ann88.2.2.2.2)
      (merge (piece ann89.2.2.2.2) (piece ann90.2.2.2.2))))
      (merge
      (merge (piece ann91.2.2.2.2) (piece ann92.2.2.2.2))
      (merge (piece ann93.2.2.2.2)
      (merge (piece ann94.2.2.2.2) (piece ann95.2.2.2.2))))))
      (merge
      (merge
      (merge
      (merge (piece ann96.2.2.2.2) (piece ann97.2.2.2.2))
      (merge (piece ann98.2.2.2.2) (piece ann99.2.2.2.2)))
      (merge
      (merge (piece ann100.2.2.2.2) (piece ann101.2.2.2))
      (merge (piece ann102.2.2.2)
      (merge (piece ann103.2.2.2) (piece ann104.2.2.2)))))
      (merge
      (merge
      (merge (piece ann105.2.2.2) (piece ann106.2.2.2))
      (merge (piece ann107.2.2.2)
      (merge (piece ann108.2.2.2) (piece ann109.2.2.2))))
      (merge
      (merge (piece ann110.2.2.2) (piece ann111.2.2))
      (merge (piece ann112.2.2)
      (merge (piece ann113.2) (piece ann114.2)))))))
    (by decide) (by decide) (by decide) (by decide)

private theorem allBins : Required 1096 20000 :=
  (together
    (together
    (together
    (together
    (together
    (together bin0 bin1)
    (together bin2
    (together bin3 bin4)))
    (together
    (together bin5 bin6)
    (together bin7
    (together bin8 bin9))))
    (together
    (together
    (together bin10 bin11)
    (together bin12
    (together bin13 bin14)))
    (together
    (together bin15
    (together bin16 bin17))
    (together bin18
    (together bin19 bin20)))))
    (together
    (together
    (together
    (together bin21 bin22)
    (together bin23
    (together bin24 bin25)))
    (together
    (together bin26 bin27)
    (together bin28
    (together bin29 bin30))))
    (together
    (together
    (together bin31 bin32)
    (together bin33
    (together bin34 bin35)))
    (together
    (together bin36
    (together bin37 bin38))
    (together bin39
    (together bin40 bin41))))))
    (together
    (together
    (together
    (together
    (together bin42 bin43)
    (together bin44
    (together bin45 bin46)))
    (together
    (together bin47 bin48)
    (together bin49
    (together bin50 bin51))))
    (together
    (together
    (together bin52 bin53)
    (together bin54
    (together bin55 bin56)))
    (together
    (together bin57
    (together bin58 bin59))
    (together bin60
    (together bin61 bin62)))))
    (together
    (together
    (together
    (together bin63 bin64)
    (together bin65
    (together bin66 bin67)))
    (together
    (together bin68
    (together bin69 bin70))
    (together bin71
    (together bin72 bin73))))
    (together
    (together
    (together bin74 bin75)
    (together bin76
    (together bin77 bin78)))
    (together
    (together bin79
    (together bin80 bin81))
    (together bin82
    (together bin83 bin84)))))))

theorem noSmall {n : ℕ} (hn : 1096 ≤ n) (hu : n ≤ 20000)
    (p : Equiv.Perm (Fin n)) (hp : p⁻¹ = p) (hl : limited p)
    (free : ∀ i, p i ≠ i) : False :=
  allBins n hn hu p hp hl free

end ViaBitmap20

theorem OMA.solution : OMA.R_oeis_a320574_R1_H1_R2_H1_R1_H3_R1.H2 := by
  intro n lo _hi p hp hl free
  apply False.elim
  by_cases small : n ≤ 20000
  · exact ViaBitmap20.noSmall (by omega) small p hp hl free
  · exact Mirror20.noLarge (by omega) p hp hl free
