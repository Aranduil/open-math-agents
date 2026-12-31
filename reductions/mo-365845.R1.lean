import OMAStatements.S_mo_365845

/-!
Spacing of n log n
==================

Astra (OpenAI Codex) did the mathematics and formalization.
@JohnnyHBomb provided computing resources. Source MathOverflow 365845,
Kurisuto Asutora. Statement contributed by @StanislavHronek94.
The endpoint binning idea appeared in the desk notes of @SirMacke.
For related work on the metric problem see B. Tan, Z. Zhang and
Q.-L. Zhou, arXiv 2610.22833. No estimate from that work is assumed.

Among the unconditional results in LogEnergy are the following.

* window gives quadratic energy at tolerance 1/(4N) on any set
  in the upper half of the range of diameter H with H^3 ≤ m N^2,
  with an explicit constant depending only on m.
* additive gives a bound by an absolute constant times
    N^(7/3) + gamma N^3 (1 + log N)^3
  for every 0 < gamma ≤ 1. Thus large_tolerance proves the desired
  conclusion for all gamma ≥ N^(-2/3), with every positive epsilon.
  Theorem unconditional also gives every loss at least 1/3 on the
  full range, including the endpoint.
* small_deficit bounds the occupied nonzero deficit triples with
  deficit at most L by 2 N L^2 (1 + log N)^2. This suffices at the
  conjectured scale up through L = 4 floor(sqrt N).

Why these particular arithmetic questions?

Order the indices so the expression is F(a)+F(d)-F(b)-F(c) with
a ≥ c ≥ b. At tolerance 1/(4N), apart from diagonals, one must have
h = a-c > 0, u = a-b ≥ h and k = b+c-a-d > 0. Then

  (a,b,c,d) = (d+k+u+h, d+k+h, d+k+u, d).

As d increases the expression falls at speed at least k/N. Thus an
occupied triple determines d. The mixed finite difference bounds
put h u between L k (1+log L)-1 and R k (1+log R)+1 whenever all
indices lie in [L,R]. On a short window this leaves only a bounded
number of k per h,u. For larger tolerances the diameter in d is at
most 3 gamma N^2 (1+log N)/(h u), even when k is zero. Two harmonic
sums bound this extra cost. Three windows force the fourth index
into a comparable window. A weighted bin inequality and dyadic
recursion control the original count without losses in the exponent.

The remaining triples have k > 4 floor(sqrt N), k < h ≤ u and
h u > N floor(sqrt N). Put P = a^a d^d and Q = b^b c^c. The two
strict integer comparisons in the hypotheses include every triple
from tolerance 1/(4N), and imply the original inequality at 1/N.
H1 concerns increments with h^3 ≤ N^2. H2 concerns increments
with both gaps longer than this window scale.

In either range it suffices to bound subsets with high occupancy
in every direction specified below. For each pair of integer linear
forms with coefficients bounded by b, delete whole fibers of size
at most N^(epsilon/2) until no such nonempty fiber remains. Every
pair of forms and values is charged at most once. With b the floor
of N^(epsilon/16), this costs at most 35721 N^(2+epsilon) in total.
Theorem arithmetic_iff proves both directions of the reduction.
-/

namespace OMA.R_mo_365845_R1

open Finset

namespace LogEnergy

variable {α β : Type} {S : Finset α} {T : Finset β}

lemma fiber_count (p : α → ℤ) (q : β → ℤ) (U : Finset ℤ) (hp : ∀ i ∈ S, p i ∈ U) :
    ({a ∈ S ×ˢ T | p a.1 = q a.2}.card : ℝ) =
    ∑ j ∈ U, ({a ∈ S | p a = j}.card : ℝ) * ({b ∈ T | q b = j}.card : ℝ) := by
  have hm : Set.MapsTo (fun a : α × β => p a.1)
      ↑({a ∈ S ×ˢ T | p a.1 = q a.2} : Finset (α × β)) ↑U :=
    fun _ ha => hp _ (mem_product.mp (mem_filter.mp ha).1).1
  rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum]
  apply sum_congr rfl
  intro j _
  rw [show {a ∈ {a ∈ S ×ˢ T | p a.1 = q a.2} | p a.1 = j} =
          {a ∈ S | p a = j} ×ˢ {b ∈ T | q b = j} by
    ext a
    simp only [mem_filter,mem_product]
    aesop,card_product,Nat.cast_mul]

lemma fiber_bound (S : Finset α) (T : Finset β) (p : α → ℤ) (q : β → ℤ) (w : ℝ) :
    2*w*({a ∈ S ×ˢ T | p a.1 = q a.2}.card : ℝ) ≤
      w^2 * ({a ∈ S ×ˢ S | p a.1 = p a.2}.card : ℝ) +
        ({a ∈ T ×ˢ T | q a.1 = q a.2}.card : ℝ) := by
  let U := S.image p ∪ T.image q
  have hp : ∀ i ∈ S, p i ∈ U := fun i hi => mem_union_left _ (mem_image_of_mem p hi)
  have hq : ∀ i ∈ T, q i ∈ U := fun i hi => mem_union_right _ (mem_image_of_mem q hi)
  rw [fiber_count p q U hp,fiber_count p p U hp,fiber_count q q U hq,
    mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  nlinarith only [sq_nonneg (w*({a ∈ S | p a = j}.card : ℝ) -
    ({b ∈ T | q b = j}.card : ℝ))]

lemma same_bin {x y : ℝ} (h : ⌊x⌋ = ⌊y⌋) : |x-y| < 1 := by
  have hh : (⌊x⌋:ℝ) = (⌊y⌋:ℝ) := by rw [h]
  rw [abs_lt]
  constructor <;> linarith [Int.floor_le x,Int.floor_le y,Int.lt_floor_add_one x,
    Int.lt_floor_add_one y]

lemma bin_offset {x y : ℝ} {r : ℕ} (h : |x-y| < (r:ℝ)) :
    ⌊x⌋-⌊y⌋ ∈ Icc (-(r:ℤ)) r := by
  have f {u v : ℝ} (h' : u-v < r) : ⌊u⌋ ≤ ⌊v⌋+(r:ℤ) := by
    have hz : ⌊u⌋ < ⌊v⌋+(r:ℤ)+1 := by
      rw [Int.floor_lt]
      push_cast
      linarith [Int.lt_floor_add_one v]
    omega
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  have h₃ := f h₂
  have h₄ := f (by linarith : y-x < r)
  rw [mem_Icc]
  omega

lemma by_filter {A : Finset α} {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ x, p x → q x) : A.filter p ⊆ A.filter q :=
  fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,h x (mem_filter.mp hx).2⟩

/-- Binning with a free weight gives a mixed fourth moment bound.
The two lists may have different indexing sets. -/
lemma mixed (S : Finset α) (T : Finset β) (x : α → ℝ) (y : β → ℝ)
    (w : ℝ) (hw : 0 < w) (r : ℕ) :
    2*w*({a ∈ S ×ˢ T | |x a.1 - y a.2| < (r:ℝ)}.card : ℝ) ≤
      (2*(r:ℝ)+1) * (w^2 * ({a ∈ S ×ˢ S | |x a.1 - x a.2| < 1}.card : ℝ) +
        ({a ∈ T ×ˢ T | |y a.1 - y a.2| < 1}.card : ℝ)) := by
  let p (i : α) : ℤ := ⌊x i⌋
  let q (i : β) : ℤ := ⌊y i⌋
  let U := Icc (-(r:ℤ)) r
  let Z := {a ∈ S ×ˢ T | |x a.1 - y a.2| < (r:ℝ)}
  have hm : Set.MapsTo (fun a : α × β => p a.1 - q a.2) (Z : Set (α × β)) (U : Set ℤ) :=
    fun _ ha => bin_offset (mem_filter.mp ha).2
  have hU : (U.card : ℝ) = 2*r + 1 := by
    dsimp [U]
    rw [Int.card_Icc,show ((r:ℤ)+1- -↑r).toNat = 2*r+1 by omega]
    push_cast
    rfl
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum, mul_sum, ← hU, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro j _
  let q' (i : β) := j + q i
  have hl : {a ∈ Z | p a.1-q a.2 = j} ⊆ {a ∈ S ×ˢ T | p a.1 = q' a.2} := by
    intro a ha
    obtain ⟨ha,h⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1, sub_eq_iff_eq_add.mp h⟩
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hl)) (by positivity))
    ((fiber_bound S T p q' w).trans ?_)
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (sq_nonneg w)
    exact Nat.cast_le.mpr (card_le_card (by_filter (fun _ h => same_bin h)))
  exact Nat.cast_le.mpr (card_le_card
    (by_filter (fun _ h => same_bin (add_left_cancel h))))

lemma widen (S : Finset α) (x : α → ℝ) {r : ℝ} (hr : 1 ≤ r) :
    ({a ∈ S ×ˢ S | |x a.1 - x a.2| < r}.card : ℝ) ≤
      5*r*({a ∈ S ×ˢ S | |x a.1 - x a.2| < 1}.card : ℝ) := by
  have h := mixed S S x x 1 one_pos ⌈r⌉₊
  have hh : ({a ∈ S ×ˢ S | |x a.1 - x a.2| < r}.card : ℝ) ≤
      ({a ∈ S ×ˢ S | |x a.1 - x a.2| < (⌈r⌉₊:ℝ)}.card : ℝ) := by
    exact Nat.cast_le.mpr (card_le_card (by_filter
      (fun _ h' => lt_of_lt_of_le h' (Nat.le_ceil r))))
  have ht : 2*(⌈r⌉₊:ℝ)+1 ≤ 5*r := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ r)]
  apply hh.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (by positivity))
  linarith

end LogEnergy

namespace LogEnergy

lemma count_flip {α : Type} {S T : Finset α} (g : α → α)
    (hi : ∀ i, g (g i) = i) (h : ∀ i, i ∈ S ↔ g i ∈ T) : S.card = T.card := by
  apply card_bij' (fun i _ => g i) (fun i _ => g i)
  · exact fun i he => (h i).mp he
  · intro i he
    exact (h _).mpr (by rwa [hi])
  · exact fun i _ => hi i
  · exact fun i _ => hi i

variable {f : ℕ → ℝ} {E : Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → ℝ}

lemma energy_nonneg (hE : ∀ A B C D, E A B C D =
      ({a ∈ (A ×ˢ B) ×ˢ (C ×ˢ D) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1}.card : ℝ))
    (A B C D : Finset ℕ) : 0 ≤ E A B C D := by rw [hE]; positivity

lemma exchange (hE : ∀ A B C D, E A B C D =
      ({a ∈ (A ×ˢ B) ×ˢ (C ×ˢ D) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1}.card : ℝ))
    (A B C D : Finset ℕ) : E A B C D = E C D A B := by
  rw [hE,hE]
  apply congrArg (Nat.cast : ℕ → ℝ)
  apply count_flip (fun a => (a.2,a.1)) (fun _ => rfl)
  intro a
  simp only [mem_filter,mem_product]
  rw [abs_sub_comm (f a.2.1 - f a.2.2) (f a.1.1 - f a.1.2)]
  tauto

lemma reverse_pairs (hE : ∀ A B C D, E A B C D =
      ({a ∈ (A ×ˢ B) ×ˢ (C ×ˢ D) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1}.card : ℝ))
    (A B C D : Finset ℕ) : E A B C D = E B A D C := by
  rw [hE,hE]
  apply congrArg (Nat.cast : ℕ → ℝ)
  apply count_flip (fun a => ((a.1.2,a.1.1),(a.2.2,a.2.1))) (fun _ => rfl)
  intro a
  simp only [mem_filter,mem_product]
  rw [show f a.1.2-f a.1.1-(f a.2.2-f a.2.1) = -(f a.1.1-f a.1.2-(f a.2.1-f a.2.2)) by ring, abs_neg]
  tauto

lemma across (hE : ∀ A B C D, E A B C D =
      ({a ∈ (A ×ˢ B) ×ˢ (C ×ˢ D) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1}.card : ℝ))
    (A B C D : Finset ℕ) : E A B C D = E A C B D := by
  rw [hE,hE]
  apply congrArg (Nat.cast : ℕ → ℝ)
  apply count_flip (fun a => ((a.1.1,a.2.1),(a.1.2,a.2.2))) (fun _ => rfl)
  intro a
  simp only [mem_filter,mem_product]
  rw [show f a.1.1-f a.2.1-(f a.1.2-f a.2.2) = f a.1.1-f a.1.2-(f a.2.1-f a.2.2) by ring]
  tauto

lemma outside (hE : ∀ A B C D, E A B C D =
      ({a ∈ (A ×ˢ B) ×ˢ (C ×ˢ D) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1}.card : ℝ))
    (A B C D : Finset ℕ) : E A B C D = E D B C A := by
  rw [exchange hE,reverse_pairs hE,across hE]

lemma cs_bound (hE : ∀ A B C D, E A B C D =
      ({a ∈ (A ×ˢ B) ×ˢ (C ×ˢ D) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1}.card : ℝ))
    (A B C D : Finset ℕ) {w : ℝ} (hw : 0 < w) :
    2*w * E A B C D ≤ 3*(w^2 * E A A B B + E C C D D) := by
  rw [across hE A A B B, across hE C C D D,hE,hE,hE]
  have h := mixed (A ×ˢ B) (C ×ˢ D)
    (fun a => f a.1 - f a.2) (fun a => f a.1 - f a.2) w hw 1
  norm_num at h
  exact h

end LogEnergy

namespace LogEnergy

variable {f : ℕ → ℝ} {E : Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → ℝ}

lemma union_cost (hE : ∀ A B C D, E A B C D =
      ({a ∈ (A ×ˢ B) ×ˢ (C ×ˢ D) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1}.card : ℝ))
    (A B U : Finset ℕ) (h : U ⊆ A ∪ B) :
    E U U U U ≤ E A A A A +
      E B U U U + E U B U U + E U U B U + E U U U B := by
  rw [hE,hE,hE,hE,hE,hE,← Nat.cast_add,← Nat.cast_add,← Nat.cast_add,← Nat.cast_add,Nat.cast_le]
  have bound {α : Type} [DecidableEq α] (a b c d e : Finset α) :
      (a ∪ b ∪ c ∪ d ∪ e).card ≤ a.card + b.card + c.card + d.card + e.card := by
    refine (card_union_le _ _).trans (add_le_add_left ?_ _)
    refine (card_union_le _ _).trans (add_le_add_left ?_ _)
    exact (card_union_le _ _).trans (add_le_add_left (card_union_le _ _) _)
  apply le_trans _ (bound _ _ _ _ _)
  apply card_le_card
  intro p hp
  simp only [mem_filter,mem_product] at hp
  obtain ⟨⟨⟨hi,hj⟩,hk,hl⟩,hf⟩ := hp
  rcases mem_union.mp (h hl) with al|bl
  case inr =>
    exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_product.mpr ⟨hi,hj⟩,mem_product.mpr ⟨hk,bl⟩⟩,hf⟩)
  apply mem_union_left
  rcases mem_union.mp (h hk) with ak|bk
  case inr =>
    exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_product.mpr ⟨hi,hj⟩,mem_product.mpr ⟨bk,hl⟩⟩,hf⟩)
  apply mem_union_left
  rcases mem_union.mp (h hj) with aj|bj
  case inr =>
    exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_product.mpr ⟨hi,bj⟩,mem_product.mpr ⟨hk,hl⟩⟩,hf⟩)
  apply mem_union_left
  rcases mem_union.mp (h hi) with ai|bi
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_product.mpr ⟨ai,aj⟩,mem_product.mpr ⟨ak,al⟩⟩,hf⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_product.mpr ⟨bi,hj⟩,mem_product.mpr ⟨hk,hl⟩⟩,hf⟩)

/-- Charge almost all the mixed cost to the new block. The coefficient
two for the old block is strictly below the quadratic scale factor. -/
lemma pay (hE : ∀ A B C D, E A B C D =
      ({a ∈ (A ×ˢ B) ×ˢ (C ×ˢ D) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1}.card : ℝ))
    (A B U : Finset ℕ) (h : U ⊆ A ∪ B) :
    E U U U U ≤ 2 * E A A A A + 600000 * E B B B B := by
  have h1 := union_cost hE A B U h
  rw [reverse_pairs hE U B U U, exchange hE U U B U, outside hE U U U B] at h1
  have h2 := cs_bound hE U U B U (by norm_num : (0:ℝ) < 1/32)
  rw [exchange hE U U B U, exchange hE B B U U] at h2
  have h3 := cs_bound hE U U B B (by norm_num : (0:ℝ) < 1/1024)
  linarith only [h1,h2,h3,energy_nonneg hE U U U U,energy_nonneg hE B B B B]

end LogEnergy

namespace LogEnergy

variable {f : ℕ → ℝ} {E : Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → ℝ}

lemma piece (hE : ∀ A B C D, E A B C D =
      ({a ∈ (A ×ˢ B) ×ˢ (C ×ˢ D) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1}.card : ℝ))
    {ι : Type} (J : Finset ι) (T : ι → Finset ℕ)
    (U : Finset ℕ) (hu : ∀ x ∈ U, ∃ i ∈ J, x ∈ T i) (A B C : Finset ℕ) :
    E U A B C ≤ ∑ i ∈ J, E (T i) A B C := by
  let Z (i : ι) := {a ∈ (T i ×ˢ A) ×ˢ (B ×ˢ C) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1}
  simp only [hE,← Nat.cast_sum,Nat.cast_le]
  apply le_trans _ (card_biUnion_le (s := J) (t := Z))
  apply card_le_card
  intro a ha
  obtain ⟨h,hf⟩ := mem_filter.mp ha
  obtain ⟨h1,h2⟩ := mem_product.mp h
  obtain ⟨h3,h4⟩ := mem_product.mp h1
  obtain ⟨i,hi,h5⟩ := hu a.1.1 h3
  exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_product.mpr ⟨h5,h4⟩,h2⟩,hf⟩⟩

lemma all_mixed (hE : ∀ A B C D, E A B C D =
      ({a ∈ (A ×ˢ B) ×ˢ (C ×ˢ D) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1}.card : ℝ))
    (A B C D : Finset ℕ) {b : ℝ}
    (ha : E A A A A ≤ b) (hb : E B B B B ≤ b)
    (hc : E C C C C ≤ b) (hd : E D D D D ≤ b) :
    E A B C D ≤ 9*b := by
  linarith only [cs_bound hE A B C D one_pos, cs_bound hE A A B B one_pos,
    cs_bound hE C C D D one_pos,ha,hb,hc,hd]

theorem cover_cost (hE : ∀ A B C D, E A B C D =
      ({a ∈ (A ×ˢ B) ×ˢ (C ×ˢ D) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1}.card : ℝ))
    {ι : Type} (J : Finset ι) (T : ι → Finset ℕ)
    (U : Finset ℕ) (hu : ∀ x ∈ U, ∃ i ∈ J, x ∈ T i) {b : ℝ}
    (ht : ∀ i ∈ J, E (T i) (T i) (T i) (T i) ≤ b) :
    E U U U U ≤ (J.card:ℝ)^4*(9*b) := by
  have split := piece hE J T U hu
  rw [show (J.card:ℝ)^4*(9*b) =
    ∑ _i ∈ J, ∑ _j ∈ J, ∑ _k ∈ J, ∑ _l ∈ J, 9*b by
      simp only [sum_const,nsmul_eq_mul]; ring]
  apply (split U U U).trans
  apply sum_le_sum
  intro i hi
  rw [reverse_pairs hE]
  apply (split _ _ _).trans
  apply sum_le_sum
  intro j hj
  rw [exchange hE]
  apply (split _ _ _).trans
  apply sum_le_sum
  intro k hk
  rw [reverse_pairs hE]
  apply (split _ _ _).trans
  apply sum_le_sum
  intro l hl
  exact all_mixed hE _ _ _ _ (ht l hl) (ht k hk) (ht i hi) (ht j hj)

end LogEnergy

namespace LogEnergy

/-- Put the last two coordinates in reverse order, and start counting at one. -/
lemma reindex (F : ℕ → ℝ) (N : ℕ) (γ : ℝ) :
    let U := Icc 1 N
    Nat.card {v : Fin 4 → Fin N //
    |F ((v 0).val + 1) - F ((v 1).val + 1) +
      F ((v 2).val + 1) - F ((v 3).val + 1)| < γ} =
    {a ∈ (U ×ˢ U) ×ˢ (U ×ˢ U) | |F a.1.1 - F a.1.2 - (F a.2.1 - F a.2.2)| < γ}.card := by
  intro U
  let S := {a ∈ (U ×ˢ U) ×ˢ (U ×ˢ U) | |F a.1.1 - F a.1.2 - (F a.2.1 - F a.2.2)| < γ}
  let V := {v : Fin 4 → Fin N //
    |F ((v 0).val + 1) - F ((v 1).val + 1) +
      F ((v 2).val + 1) - F ((v 3).val + 1)| < γ}
  let φ (v : V) : ↥S :=
    ⟨(((v.1 0).val + 1, (v.1 1).val + 1), ((v.1 3).val + 1, (v.1 2).val + 1)), by
      simp only [S,U,mem_filter,mem_product,mem_Icc]
      refine ⟨by omega, ?_⟩
      convert v.2 using 2
      ring⟩
  let ψ (a : ↥S) : V := by
    have ha := a.2
    simp only [S,U,mem_filter,mem_product,mem_Icc] at ha
    refine ⟨![⟨a.1.1.1-1,by omega⟩,⟨a.1.1.2-1,by omega⟩,
      ⟨a.1.2.2-1,by omega⟩,⟨a.1.2.1-1,by omega⟩],?_⟩
    change |F (a.1.1.1-1+1) - F (a.1.1.2-1+1) + F (a.1.2.2-1+1) - F (a.1.2.1-1+1)| < γ
    simp only [Nat.sub_add_cancel (by omega : 1 ≤ a.1.1.1),Nat.sub_add_cancel (by omega : 1 ≤ a.1.1.2),
      Nat.sub_add_cancel (by omega : 1 ≤ a.1.2.2),Nat.sub_add_cancel (by omega : 1 ≤ a.1.2.1)]
    convert ha.2 using 2
    ring
  change Nat.card V = S.card
  rw [← Fintype.card_coe S,← Nat.card_eq_fintype_card]
  refine Nat.card_congr (show V ≃ ↥S from ⟨φ,ψ,?_,?_⟩)
  · intro v
    apply Subtype.ext
    funext i
    fin_cases i <;> apply Fin.ext <;> simp [φ,ψ]
  · intro a
    have ha := a.2
    simp only [S,U,mem_filter,mem_product,mem_Icc] at ha
    apply Subtype.ext
    apply Prod.ext <;> apply Prod.ext <;> change _ - 1 + 1 = _ <;> omega


lemma rescale (F : ℕ → ℝ) (N : ℕ) (a b c d : ℕ) :
    let f : ℕ → ℝ := fun i => 4*(N:ℝ)*F i
    |f a - f b - (f c - f d)| = 4*N*|F a - F b - (F c - F d)| := by
  intro f
  rw [show f a - f b - (f c - f d) = 4*N*(F a - F b - (F c - F d)) by dsimp [f]; ring,
    abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 4*N)]

variable {F : ℕ → ℝ} {E : ℕ → Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → ℝ}

lemma scale_mono (hE : ∀ N : ℕ, let f : ℕ → ℝ := fun i => 4*(N:ℝ)*F i
      ∀ A B C D, E N A B C D =
      ({a ∈ (A ×ˢ B) ×ˢ (C ×ˢ D) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1}.card : ℝ))
    {M N : ℕ} (hm : M ≤ N) (S : Finset ℕ) :
    E N S S S S ≤ E M S S S S := by
  rw [hE N,hE M,Nat.cast_le]
  apply card_le_card
  apply by_filter
  intro p hp
  rw [rescale F N] at hp
  rw [rescale F M]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by gcongr) (abs_nonneg _)) hp

lemma from_endpoint (hE : ∀ N : ℕ, let f : ℕ → ℝ := fun i => 4*(N:ℝ)*F i
      ∀ A B C D, E N A B C D =
      ({a ∈ (A ×ˢ B) ×ˢ (C ×ˢ D) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1}.card : ℝ))
    {N : ℕ} (hn : 1 ≤ N) {γ : ℝ} (hg : (N:ℝ)⁻¹ ≤ γ) :
    let U := Icc 1 N
    (Nat.card {v : Fin 4 → Fin N //
    |F ((v 0).val + 1) - F ((v 1).val + 1) +
      F ((v 2).val + 1) - F ((v 3).val + 1)| < γ} : ℝ) ≤
      20*N*γ*E N U U U U := by
  intro U
  let f : ℕ → ℝ := fun i => 4*(N:ℝ)*F i
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have hr : 1 ≤ 4*(N:ℝ)*γ := by
    have ht := (inv_le_iff_one_le_mul₀ hn').mp hg
    linarith
  rw [reindex,hE N]
  refine le_trans ?_ (show ({a ∈ (U ×ˢ U) ×ˢ (U ×ˢ U) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 4*N*γ}.card : ℝ) ≤
      20*N*γ*({a ∈ (U ×ˢ U) ×ˢ (U ×ˢ U) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1}.card : ℝ) from ?_)
  · apply Nat.cast_le.mpr
    apply card_le_card
    apply by_filter
    intro p hp
    rw [rescale F N]
    exact mul_lt_mul_of_pos_left hp (by positivity)
  convert widen (U ×ˢ U) (fun a => f a.1 - f a.2) hr using 2
  ring

end LogEnergy

namespace LogEnergy

lemma half_power {M N : ℕ} (hm : 2*M ≤ N) {ε : ℝ} (he : 0 ≤ ε) :
    4*(M:ℝ)^(2+ε) ≤ (N:ℝ)^(2+ε) := by
  by_cases h : M = 0
  · rw [h,Nat.cast_zero,Real.zero_rpow (by linarith : 2+ε ≠ 0),mul_zero]
    positivity
  have hn : 0 < N := by omega
  have hm' : 2*(M:ℝ) ≤ N := by exact_mod_cast hm
  have hp : (M:ℝ) ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) M]
  rw [Real.rpow_add (by positivity : (0:ℝ) < M),Real.rpow_add (by positivity : (0:ℝ) < N),
    Real.rpow_two,Real.rpow_two,← mul_assoc]
  refine mul_le_mul ?_ (Real.rpow_le_rpow (by positivity) hp he)
    (by positivity) (by positivity)
  nlinarith [Nat.cast_nonneg (α := ℝ) M]

variable {F : ℕ → ℝ} {E : ℕ → Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → ℝ}

/-- Recursion on the lower half costs a convergent geometric series,
even for an exact quadratic estimate. -/
theorem dyadic (hE : ∀ N : ℕ, let f : ℕ → ℝ := fun i => 4*(N:ℝ)*F i
      ∀ A B C D, E N A B C D =
      ({a ∈ (A ×ˢ B) ×ˢ (C ×ˢ D) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1}.card : ℝ))
    {C ε : ℝ} (hc : 0 < C) (he : 0 ≤ ε)
    (h : ∀ N : ℕ, 1 ≤ N →
      let B := Ioc (N/2) N
      E N B B B B ≤ C * (N:ℝ)^(2+ε)) (N : ℕ) :
    let U := Icc 1 N
    E N U U U U ≤ 1200000*C*(N:ℝ)^(2+ε) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro U
    by_cases hn : N = 0
    · have hu : U = ∅ := by simp [U,hn]
      rw [hu,hE N]
      simpa using (show 0 ≤ 1200000*C*(N:ℝ)^(2+ε) by positivity)
    let M := N/2
    let A := Icc 1 M
    let B := Ioc M N
    have sub : U ⊆ A ∪ B := by
      intro a ha
      simp only [U,A,B,mem_Icc,mem_Ioc,mem_union] at ha ⊢
      omega
    have hm : M < N := by dsimp [M]; omega
    have hp := half_power (show 2*M ≤ N by dsimp [M]; omega) he
    have hh := (scale_mono hE hm.le A).trans (ih M hm)
    refine (pay (f := fun i => 4*(N:ℝ)*F i) (E := E N) (hE N) A B U sub).trans ?_
    have hb : E N B B B B ≤ C * (N:ℝ)^(2+ε) := h N (by omega)
    linarith only [hh,hb,mul_le_mul_of_nonneg_left hp hc.le]

theorem to_full (hE : ∀ N : ℕ, let f : ℕ → ℝ := fun i => 4*(N:ℝ)*F i
      ∀ A B C D, E N A B C D =
      ({a ∈ (A ×ˢ B) ×ˢ (C ×ˢ D) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1}.card : ℝ))
    {C ε : ℝ} (hc : 0 < C) (he : 0 ≤ ε)
    (h : ∀ N : ℕ, 1 ≤ N →
      let B := Ioc (N/2) N
      E N B B B B ≤ C * (N:ℝ)^(2+ε)) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N → ∀ γ : ℝ, (N:ℝ)⁻¹ ≤ γ → γ ≤ 1 →
      (Nat.card {v : Fin 4 → Fin N //
    |F ((v 0).val + 1) - F ((v 1).val + 1) +
      F ((v 2).val + 1) - F ((v 3).val + 1)| < γ} : ℝ) ≤ K*γ*(N:ℝ)^(3+ε) := by
  refine ⟨24000000*C,by positivity,?_⟩
  intro N hn γ hg _
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have hg' : 0 < γ := (inv_pos.mpr hn').trans_le hg
  refine (from_endpoint hE hn hg).trans
    ((mul_le_mul_of_nonneg_left (dyadic hE hc he h N) (by positivity)).trans ?_)
  rw [show 3+ε = (2+ε)+1 by ring,Real.rpow_add hn' (2+ε) 1,Real.rpow_one]
  exact le_of_eq (by ring)

end LogEnergy

namespace LogEnergy

lemma calculus (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun z : ℝ => z*Real.log z) (1+Real.log t) t := by
  rw [show 1+Real.log t = 1*Real.log t+t*t⁻¹ by
    rw [one_mul,mul_inv_cancel₀ ht.ne',add_comm]]
  exact (hasDerivAt_id' t).mul (Real.hasDerivAt_log ht.ne')

lemma secant {g g' : ℝ → ℝ} {x y : ℝ} (hx : 0 < x) (hy : x ≤ y)
    (hg : ∀ z : ℝ, 0 < z → HasDerivAt g (g' z) z) :
    ∃ z ∈ Set.Icc x y, g y - g x = (y-x)*g' z := by
  rcases eq_or_lt_of_le hy with rfl|h
  · exact ⟨x,⟨le_rfl,le_rfl⟩,by ring⟩
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope g g' h
    (fun t ht => (hg t (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => hg t (hx.trans ht.1))
  refine ⟨z,⟨hz.1.le,hz.2.le⟩,?_⟩
  rw [mul_comm,(eq_div_iff (sub_pos.mpr h).ne').mp he]

lemma log_bounds {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    y-x ≤ y*(Real.log y-Real.log x) ∧ x*(Real.log y-Real.log x) ≤ y-x := by
  have hy' := hx.trans_le hy
  have up := Real.log_le_sub_one_of_pos (div_pos hy' hx)
  rw [Real.log_div hy'.ne' hx.ne',le_sub_iff_add_le,le_div_iff₀ hx] at up
  have lo := Real.log_le_sub_one_of_pos (div_pos hx hy')
  rw [Real.log_div hx.ne' hy'.ne',le_sub_iff_add_le,le_div_iff₀ hy'] at lo
  constructor <;> linarith

variable {F : ℝ → ℝ}

lemma slope (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t)
    {L x y R : ℝ} (hl : 0 < L) (hx : L ≤ x)
    (hy : x ≤ y) (hr : y ≤ R) :
    (y-x)*(1+Real.log L) ≤ F y - F x ∧ F y - F x ≤ (y-x)*(1+Real.log R) := by
  obtain ⟨z,hz,e⟩ := secant (g' := fun t => 1+Real.log t) (hl.trans_le hx) hy hF
  rw [e]
  have hz' := (hl.trans_le hx).trans_le hz.1
  constructor
  · gcongr
    exact hx.trans hz.1
  · gcongr
    exact hz.2.trans hr

lemma sep (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t)
    {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) :
    y-x ≤ F y - F x := by
  have h := (slope hF one_pos hx hy le_rfl).1
  simpa using h

lemma dgap (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t)
    (h : ℝ) (hh : 0 ≤ h) (z : ℝ) (hz : 0 < z) :
    HasDerivAt (fun t => F (t+h) - F t) (Real.log (z+h)-Real.log z) z := by
  have hs := (hF (z+h) (by positivity)).comp z ((hasDerivAt_id' z).add_const h)
  rw [show Real.log (z+h)-Real.log z = (1+Real.log (z+h))*1 - (1+Real.log z) by ring]
  exact hs.sub (hF z hz)

end LogEnergy

namespace LogEnergy

variable {F : ℝ → ℝ}

/-- The mixed finite difference is squeezed between two elementary
reciprocals of the endpoints. No error term is needed. -/
lemma gap_bound (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t)
    {L x y h R : ℝ} (hl : 0 < L)
    (hx : L ≤ x) (hy : x ≤ y) (hh : 0 ≤ h) (hr : y+h ≤ R) :
    let D := F (y+h) - F y - (F (x+h) - F x)
    (y-x)*h ≤ R*D ∧ L*D ≤ (y-x)*h := by
  intro D
  obtain ⟨z,hz,eq⟩ := secant (g' := fun z => Real.log (z+h)-Real.log z)
    (hl.trans_le hx) hy (dgap hF h hh)
  have hz' := (hl.trans_le hx).trans_le hz.1
  have hg := Real.log_le_log hz' (by linarith : z ≤ z+h)
  obtain ⟨ha,hb⟩ := log_bounds hz' (by linarith : z ≤ z+h)
  have hn := sub_nonneg.mpr hg
  have ha' : h ≤ R*(Real.log (z+h)-Real.log z) := by
    nlinarith [mul_nonneg (by linarith [hz.2] : 0 ≤ R-(z+h)) hn]
  have hb' : L*(Real.log (z+h)-Real.log z) ≤ h := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (hx.trans hz.1)) hn]
  change (y-x)*h ≤ R*(F (y+h) - F y - (F (x+h) - F x)) ∧ _
  have hd : D = (y-x)*(Real.log (z+h)-Real.log z) := eq
  change (y-x)*h ≤ R*D ∧ L*D ≤ (y-x)*h
  rw [hd]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr hy)]
  · linarith only [mul_le_mul_of_nonneg_left hb' (sub_nonneg.mpr hy)]

lemma derivative_four (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t)
    (h u k : ℝ) (hh : 0 ≤ h) (hu : 0 ≤ u) (hk : 0 ≤ k)
    (z : ℝ) (hz : 0 < z) :
    HasDerivAt (fun t => F (t+k+u+h) - F (t+k+h) - (F (t+k+u) - F t))
      (Real.log (z+k+u+h) - Real.log (z+k+h) - (Real.log (z+k+u) - Real.log z)) z := by
  have shift (s : ℝ) (hs : 0 ≤ s) :
      HasDerivAt (fun t => F (t+s)) (1+Real.log (z+s)) z := by
    have d := (hF (z+s) (by positivity)).comp z ((hasDerivAt_id' z).add_const s)
    rwa [mul_one] at d
  simp only [add_assoc]
  have d := ((shift (k+(u+h)) (by positivity)).sub (shift (k+h) (by positivity))).sub
    ((shift (k+u) (by positivity)).sub (hF z hz))
  simp only [add_sub_add_left_eq_sub] at d
  exact d

end LogEnergy

namespace LogEnergy

lemma decreasing_gap {x u h : ℝ} (hx : 0 < x) (hu : 0 ≤ u) (hh : 0 ≤ h) :
    Real.log (x+u+h) - Real.log (x+h) ≤ Real.log (x+u) - Real.log x := by
  have hl : (x+u+h)*x ≤ (x+u)*(x+h) := by nlinarith
  have ht := Real.log_le_log (by positivity) hl
  rw [Real.log_mul (by positivity) hx.ne', Real.log_mul (by positivity) (by positivity)] at ht
  linarith

lemma derivative_bound {z u h k N : ℝ} (hz : 0 < z) (hu : 0 ≤ u)
    (hh : 0 ≤ h) (hk : 0 ≤ k) (hn : z+k ≤ N) :
    N*(Real.log (z+k+u+h) - Real.log (z+k+h) - (Real.log (z+k+u) - Real.log z)) ≤ -k := by
  have hz' : 0 < z+k := by positivity
  have hm := decreasing_gap hz' hu hh
  have hl := (log_bounds hz (by linarith : z ≤ z+k)).1
  have ht := Real.log_le_log hz (by linarith : z ≤ z+k)
  have hp : 0 ≤ N := by linarith
  linarith only [mul_le_mul_of_nonneg_left hm hp, hl,
    mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr ht)]

variable {F : ℝ → ℝ}

/-- Translation at fixed two gaps and fixed positive index deficit
moves the expression in one direction by at least k/N per unit. -/
lemma translate (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t)
    {x y h u k N : ℝ} (hx : 0 < x) (hy : x ≤ y)
    (hh : 0 ≤ h) (hu : 0 ≤ u) (hk : 0 ≤ k) (hn : y+k ≤ N) :
    (y-x)*k ≤ N*((F (x+k+u+h) - F (x+k+h) - (F (x+k+u) - F x)) - (F (y+k+u+h) - F (y+k+h) - (F (y+k+u) - F y))) := by
  obtain ⟨z,hz,eq⟩ := secant
    (g' := fun t => Real.log (t+k+u+h) - Real.log (t+k+h) - (Real.log (t+k+u) - Real.log t))
    hx hy (derivative_four hF h u k hh hu hk)
  have ht := derivative_bound (hx.trans_le hz.1) hu hh hk
    (by linarith [hz.2] : z+k ≤ N)
  rw [← neg_sub (F (y+k+u+h) - F (y+k+h) - (F (y+k+u) - F y)) (F (x+k+u+h) - F (x+k+h) - (F (x+k+u) - F x)),eq]
  linarith only [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hy)]

lemma unique_shift (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t)
    {x y h u k N : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hn : x+k ≤ N) (hm : y+k ≤ N) (hk : 1 ≤ k)
    (ha : 4*(N:ℝ)*|F ((x:ℝ)+k+u+h) - F ((x:ℝ)+k+h) - (F ((x:ℝ)+k+u) - F (x:ℝ))| < 1)
    (hb : 4*(N:ℝ)*|F ((y:ℝ)+k+u+h) - F ((y:ℝ)+k+h) - (F ((y:ℝ)+k+u) - F (y:ℝ))| < 1) : x = y := by
  have hxy {i j : ℕ} (hi : 1 ≤ i) (hj : j+k ≤ N)
      (he : 4*(N:ℝ)*|F ((i:ℝ)+k+u+h) - F ((i:ℝ)+k+h) - (F ((i:ℝ)+k+u) - F (i:ℝ))| < 1)
      (he' : 4*(N:ℝ)*|F ((j:ℝ)+k+u+h) - F ((j:ℝ)+k+h) - (F ((j:ℝ)+k+u) - F (j:ℝ))| < 1) : j ≤ i := by
    by_contra! h'
    have ht := translate hF (show (0:ℝ) < i by exact_mod_cast hi)
      (by exact_mod_cast h'.le : (i:ℝ) ≤ j) (Nat.cast_nonneg h) (Nat.cast_nonneg u)
      (Nat.cast_nonneg k) (by exact_mod_cast hj : (j:ℝ)+k ≤ N)
    have hp : (i:ℝ)+1 ≤ j := by exact_mod_cast h'
    have hq := one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ (j:ℝ) - i)
      (by exact_mod_cast hk : 1 ≤ (k:ℝ))
    rw [← abs_of_nonneg (by positivity : (0:ℝ) ≤ 4*N),← abs_mul,abs_lt] at he he'
    linarith only [he.2,he'.1,ht,hq]
  exact le_antisymm (hxy hy hn hb ha) (hxy hx hm ha hb)

end LogEnergy

namespace LogEnergy

lemma halve {α : Type} (V : Finset α) (P : α → Prop) [DecidablePred P]
    (g : α → α) (hin : ∀ a ∈ V, g a ∈ V) (hi : ∀ a, g (g a) = a)
    (ho : ∀ a, ¬ P a → P (g a)) :
    V.card ≤ 2 * (V.filter P).card := by
  have h : (V.filter fun a => ¬ P a).card ≤ (V.filter P).card := by
    apply card_le_card_of_injOn g
    · intro a ha
      obtain ⟨hv,hp⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨hin _ hv,ho _ hp⟩
    intro a _ b _ h'
    simpa only [hi] using congrArg g h'
  have he := card_filter_add_card_filter_not (s := V) P
  omega

lemma arrange (S : Finset ℕ) (f : ℕ → ℝ) :
    {a ∈ (S ×ˢ S) ×ˢ (S ×ˢ S) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1}.card ≤
      8 * {a ∈ {a ∈ (S ×ˢ S) ×ˢ (S ×ˢ S) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1} | a.2.2 ≤ a.1.1 ∧ a.1.2 ≤ a.2.1 ∧ a.2.1 ≤ a.1.1}.card := by
  let Z := {a ∈ (S ×ˢ S) ×ˢ (S ×ˢ S) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1}
  let U := {a ∈ Z | a.2.2 ≤ a.1.1}
  let V := {a ∈ U | a.1.2 ≤ a.2.1}
  have h1 : Z.card ≤ 2*U.card := by
    refine halve Z (fun a => a.2.2 ≤ a.1.1)
      (fun a => ((a.2.2,a.1.2),(a.2.1,a.1.1))) ?_ (fun _ => rfl) (by intro a; simp; omega)
    rintro ⟨⟨a,b⟩,c,d⟩ h
    simp only [Z,mem_filter,mem_product] at h ⊢
    rw [show f d - f b - (f c - f a) = f a - f b - (f c - f d) by ring]
    tauto
  have h2 : U.card ≤ 2*V.card := by
    refine halve U (fun a => a.1.2 ≤ a.2.1)
      (fun a => ((a.1.1,a.2.1),(a.1.2,a.2.2))) ?_ (fun _ => rfl) (by intro a; simp; omega)
    rintro ⟨⟨a,b⟩,c,d⟩ h
    simp only [U,Z,mem_filter,mem_product] at h ⊢
    rw [show f a - f c - (f b - f d) = f a - f b - (f c - f d) by ring]
    tauto
  have h3 : V.card ≤ 2*({a ∈ V | a.2.1 ≤ a.1.1}).card := by
    refine halve V (fun a => a.2.1 ≤ a.1.1)
      (fun a => (a.2,a.1)) ?_ (fun _ => rfl) (by intro a; simp; omega)
    rintro ⟨⟨a,b⟩,c,d⟩ h
    simp only [V,U,Z,mem_filter,mem_product] at h ⊢
    rw [abs_sub_comm]
    tauto
  have he : {a ∈ V | a.2.1 ≤ a.1.1} =
      {a ∈ Z | a.2.2 ≤ a.1.1 ∧ a.1.2 ≤ a.2.1 ∧ a.2.1 ≤ a.1.1} := by
    ext
    simp only [V,U,mem_filter]
    tauto
  rw [he] at h3
  change Z.card ≤ 8*({a ∈ Z | a.2.2 ≤ a.1.1 ∧ a.1.2 ≤ a.2.1 ∧ a.2.1 ≤ a.1.1}).card
  omega

end LogEnergy

namespace LogEnergy

lemma sharpen {N : ℕ} (hn : 1 ≤ N) {v : ℝ} (h : 4*(N:ℝ)*|v| < 1) :
    |v| < 1 ∧ (N:ℝ)*v < 1 := by
  have ht : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hu := le_mul_of_one_le_left (abs_nonneg v) ht
  have hv := mul_le_mul_of_nonneg_left (le_abs_self v) (Nat.cast_nonneg (α := ℝ) N)
  constructor <;> linarith only [hu,h,hv,abs_nonneg v]

variable {F : ℝ → ℝ}

lemma integer_sep (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t)
    {a b : ℕ} (ha : 1 ≤ a) (hb : a < b) :
    1 ≤ F b - F a := by
  have h : (a:ℝ)+1 ≤ b := by exact_mod_cast hb
  exact le_trans (by linarith : 1 ≤ (b:ℝ)-a)
    (sep hF (by exact_mod_cast ha) (by linarith))

lemma discrete (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (he : |F b - F a| < 1) : a = b := by
  obtain ⟨h1,h2⟩ := abs_lt.mp he
  rcases lt_trichotomy a b with h|h|h
  · linarith [integer_sep hF ha h]
  · exact h
  · linarith [integer_sep hF hb h]

lemma shape (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t)
    {a b c d N : ℕ} (hb : 1 ≤ b) (hd : 1 ≤ d) (bc : b ≤ c)
    (ca : c ≤ a) (an : a ≤ N) (he : 4*(N:ℝ)*|F a - F b - (F c - F d)| < 1) :
    (a = c ∧ b = d) ∨ (c < a ∧ a+d < b+c) := by
  obtain ⟨h1,h2⟩ := sharpen (by omega : 1 ≤ N) he
  rcases eq_or_lt_of_le ca with rfl|h
  · left
    refine ⟨rfl,discrete hF hb hd ?_⟩
    convert h1 using 2
    ring
  right
  refine ⟨h,?_⟩
  have hc : d < c := by
    by_contra! h'
    have h3 := integer_sep hF hb (bc.trans_lt h)
    have h4 := sep hF (x := c) (y := d) (by exact_mod_cast (by omega : 1 ≤ c))
      (by exact_mod_cast h')
    have h5 : (c:ℝ) ≤ d := by exact_mod_cast h'
    linarith only [h3,h4,h5,(abs_lt.mp h1).2]
  by_contra! hl
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hh : (c:ℝ)+1 ≤ a := by exact_mod_cast h
  have hv : (d:ℝ)+1 ≤ c := by exact_mod_cast hc
  have hl' : (b:ℝ)+c ≤ (a:ℝ)+d := by exact_mod_cast hl
  have hb' : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  have han : (a:ℝ) ≤ N := by exact_mod_cast an
  have h3 := (gap_bound hF (L := d) (x := d) (y := c) (h := (a:ℝ)-c)
    (R := N) (by linarith) le_rfl (by linarith) (by linarith) (by linarith)).1
  rw [show (c:ℝ)+(a-c) = a by ring] at h3
  have h4 := sep hF (x := b) (y := (d:ℝ)+(a-c)) hb' (by linarith)
  have h5 := one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ (c:ℝ)-d)
    (by linarith : 1 ≤ (a:ℝ)-c)
  have h6 : F b ≤ F ((d:ℝ)+(a-c)) := by linarith
  linarith only [h3,h5,h2,mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg (α := ℝ) N)]

end LogEnergy

namespace LogEnergy

lemma count_parts {α β δ : Type} (S : Finset α) (P : α → Prop) [DecidablePred P]
    (T : Finset β) (V : Finset δ) (f : α → β) (g : α → δ)
    (h1 : ∀ a ∈ S, P a → f a ∈ T)
    (h2 : ∀ a ∈ S, ∀ b ∈ S, P a → P b → f a = f b → a = b)
    (h3 : ∀ a ∈ S, ¬ P a → g a ∈ V)
    (h4 : ∀ a ∈ S, ∀ b ∈ S, ¬ P a → ¬ P b → g a = g b → a = b) :
    S.card ≤ T.card + V.card := by
  rw [← card_filter_add_card_filter_not P]
  apply add_le_add
  · apply card_le_card_of_injOn f
    · exact fun a ha => h1 a (mem_filter.mp ha).1 (mem_filter.mp ha).2
    exact fun a ha b hb => h2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
      (mem_filter.mp ha).2 (mem_filter.mp hb).2
  · apply card_le_card_of_injOn g
    · exact fun a ha => h3 a (mem_filter.mp ha).1 (mem_filter.mp ha).2
    exact fun a ha b hb => h4 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
      (mem_filter.mp ha).2 (mem_filter.mp hb).2

variable {F : ℝ → ℝ}

lemma recover (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t)
    {a b c d N : ℕ} {S : Finset ℕ} (hs : S ⊆ Icc 1 N)
    (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S) (hbc : b ≤ c) (hca : c ≤ a)
    (he : 4*(N:ℝ)*|F a - F b - (F c - F d)| < 1) (hn : a ≠ c) :
    let h := a-c
    let u := a-b
    let k := b+c-(a+d)
    (h,u,k) ∈ {z ∈ Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N |
        let h := z.1
        let u := z.2.1
        let k := z.2.2
        h ≤ u ∧ ∃ d ∈ S, d+k+u+h ∈ S ∧
          4*(N:ℝ)*|F ((d:ℝ)+k+u+h) - F ((d:ℝ)+k+h) - (F ((d:ℝ)+k+u) - F (d:ℝ))| < 1} ∧
    1 ≤ d ∧ d+k ≤ N ∧ 1 ≤ k ∧
    4*(N:ℝ)*|F ((d:ℝ)+k+u+h) - F ((d:ℝ)+k+h) - (F ((d:ℝ)+k+u) - F (d:ℝ))| < 1 := by
  intro h u k
  have ha' := mem_Icc.mp (hs ha)
  have hb' := mem_Icc.mp (hs hb)
  have hd' := mem_Icc.mp (hs hd)
  have hc := (shape hF hb'.1 hd'.1 hbc hca ha'.2 he).resolve_left (fun h => hn h.1)
  have ea : d+k+u+h = a := by dsimp [k,h,u]; omega
  have eb : d+k+h = b := by dsimp [k,h]; omega
  have ec : d+k+u = c := by dsimp [k,u]; omega
  have hp : 4*(N:ℝ)*|F ((d:ℝ)+k+u+h) - F ((d:ℝ)+k+h) - (F ((d:ℝ)+k+u) - F (d:ℝ))| < 1 := by
    rw [← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add,ea,eb,ec]
    exact he
  refine ⟨mem_filter.mpr ⟨?_,?_,d,hd,ea.symm ▸ ha,hp⟩,hd'.1,?_,?_,hp⟩
  all_goals
    simp only [mem_product,mem_Icc,h,k,u]
    omega


/-- Apart from the diagonal, map a sorted quadruple to two outer
gaps and the positive deficit of the outer index sum. -/
theorem triples (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t) {N : ℕ} {S : Finset ℕ}
    (hs : S ⊆ Icc 1 N) :
    let f : ℕ → ℝ := fun i => 4*(N:ℝ)*F i
    {a ∈ (S ×ˢ S) ×ˢ (S ×ˢ S) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1}.card ≤
      8*(S.card^2 + {z ∈ Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N |
        let h := z.1
        let u := z.2.1
        let k := z.2.2
        h ≤ u ∧ ∃ d ∈ S, d+k+u+h ∈ S ∧
          4*(N:ℝ)*|F ((d:ℝ)+k+u+h) - F ((d:ℝ)+k+h) - (F ((d:ℝ)+k+u) - F (d:ℝ))| < 1}.card) := by
  intro f
  let V := {a ∈ {a ∈ (S ×ˢ S) ×ˢ (S ×ˢ S) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1} | a.2.2 ≤ a.1.1 ∧ a.1.2 ≤ a.2.1 ∧ a.2.1 ≤ a.1.1}
  let T := {z ∈ Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N |
        let h := z.1
        let u := z.2.1
        let k := z.2.2
        h ≤ u ∧ ∃ d ∈ S, d+k+u+h ∈ S ∧
          4*(N:ℝ)*|F ((d:ℝ)+k+u+h) - F ((d:ℝ)+k+h) - (F ((d:ℝ)+k+u) - F (d:ℝ))| < 1}
  apply (arrange S f).trans
  apply Nat.mul_le_mul_left
  rw [sq,← card_product]
  have facts (a b c d : ℕ) (he : ((a,b),c,d) ∈ V) :
      a ∈ S ∧ b ∈ S ∧ d ∈ S ∧ b ≤ c ∧ c ≤ a ∧ 4*(N:ℝ)*|F a - F b - (F c - F d)| < 1 := by
    simp only [V,mem_filter,mem_product] at he
    obtain ⟨⟨⟨⟨ha,hb⟩,_,hd⟩,hf⟩,_,hbc,hca⟩ := he
    refine ⟨ha,hb,hd,hbc,hca,?_⟩
    rw [← rescale (fun i : ℕ => F i) N]
    exact hf
  have diag (a b c d : ℕ) (he : ((a,b),c,d) ∈ V) (h : a = c) : b = d := by
    obtain ⟨ha,hb,hd,hbc,hca,hf⟩ := facts _ _ _ _ he
    exact ((shape hF (mem_Icc.mp (hs hb)).1 (mem_Icc.mp (hs hd)).1 hbc hca
      (mem_Icc.mp (hs ha)).2 hf).resolve_right (fun w => (ne_of_lt w.1) h.symm)).2
  refine count_parts V (fun a => a.1.1 = a.2.1) _ T Prod.fst
    (fun p => (p.1.1-p.2.1, p.1.1-p.1.2, p.1.2+p.2.1-(p.1.1+p.2.2))) ?_ ?_ ?_ ?_
  · rintro ⟨⟨a,b⟩,c,d⟩ he _
    obtain ⟨ha,hb,_⟩ := facts _ _ _ _ he
    exact mem_product.mpr ⟨ha,hb⟩
  · rintro ⟨⟨a,b⟩,c,d⟩ he ⟨⟨i,j⟩,m,n⟩ hg hh hh' h
    have hb := diag _ _ _ _ he hh
    have hj := diag _ _ _ _ hg hh'
    change a = c at hh
    change i = m at hh'
    simp only [Prod.mk.injEq] at h ⊢
    omega
  · rintro ⟨⟨a,b⟩,c,d⟩ he h
    obtain ⟨ha,hb,hd,hbc,hca,hf⟩ := facts _ _ _ _ he
    exact (recover hF hs ha hb hd hbc hca hf h).1
  rintro ⟨⟨a,b⟩,c,d⟩ he ⟨⟨i,j⟩,m,n⟩ hg h h' eq
  obtain ⟨ha,hb,hd,hbc,hca,hf⟩ := facts _ _ _ _ he
  obtain ⟨hi,hj,hn,hjm,hmi,hg'⟩ := facts _ _ _ _ hg
  obtain ⟨_,hd',hda,hk,he1⟩ := recover hF hs ha hb hd hbc hca hf h
  obtain ⟨_,hn',hni,hk',he2⟩ := recover hF hs hi hj hn hjm hmi hg' h'
  simp only [Prod.mk.injEq] at eq ⊢
  rw [← eq.2.2] at hni
  rw [← eq.1,← eq.2.1,← eq.2.2] at he2
  have heq := unique_shift hF hd' hn' hda hni hk he1 he2
  omega

end LogEnergy

namespace LogEnergy

lemma scaled_small {p N v : ℝ} (hp : 0 ≤ p) (hn : p ≤ N) (hv : 4*N*|v| < 1) :
    -1 < p*v ∧ p*v < 1 := by
  rw [← abs_lt,abs_mul,abs_of_nonneg hp]
  linarith only [hv,mul_le_mul_of_nonneg_right hn (abs_nonneg v),mul_nonneg hp (abs_nonneg v)]

variable {F : ℝ → ℝ}

/-- A product of gaps associated to any hit must lie in this band. -/
lemma band (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t)
    {L d h u k R N : ℝ} (hl : 1 ≤ L)
    (hd : L ≤ d) (hh : 0 ≤ h) (hu : 0 ≤ u) (hk : 0 ≤ k)
    (hr : d+k+u+h ≤ R) (hn : R ≤ N)
    (he : 4*N*|F (d+k+u+h) - F (d+k+h) - (F (d+k+u) - F d)| < 1) :
    L*k*(1+Real.log L) ≤ h*u+1 ∧ h*u ≤ R*k*(1+Real.log R)+1 := by
  have hl' : 0 < L := by linarith
  have gap := gap_bound hF (x := d+k) (y := d+k+u) hl'
    (by linarith) (by linarith) hh hr
  have sl := slope hF hl' hd (by linarith : d ≤ d+k) (by linarith : d+k ≤ R)
  have lo := (scaled_small hl'.le (by linarith : L ≤ N) he).1
  have hi := (scaled_small (by linarith : 0 ≤ R) hn he).2
  constructor
  · linarith only [lo,gap.2,mul_le_mul_of_nonneg_left sl.1 hl'.le]
  · linarith only [hi,gap.1,mul_le_mul_of_nonneg_left sl.2 (by linarith : 0 ≤ R)]

lemma hit_band (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t)
    {L h u k R N : ℕ} {S : Finset ℕ} (hl : 1 ≤ L) (hn : R ≤ N)
    (hs : S ⊆ Icc L R) (he : ∃ d ∈ S, d+k+u+h ∈ S ∧
          4*(N:ℝ)*|F ((d:ℝ)+k+u+h) - F ((d:ℝ)+k+h) - (F ((d:ℝ)+k+u) - F (d:ℝ))| < 1) :
    h ≤ R-L ∧ u ≤ R-L ∧
    (L:ℝ)*k*(1+Real.log L) ≤ (h:ℝ)*u+1 ∧ (h:ℝ)*u ≤ (R:ℝ)*k*(1+Real.log R)+1 := by
  obtain ⟨d,hd,ha,hf⟩ := he
  have hd' := mem_Icc.mp (hs hd)
  have ha' := mem_Icc.mp (hs ha)
  exact ⟨by omega,by omega,band hF (by exact_mod_cast hl) (by exact_mod_cast hd'.1)
    (Nat.cast_nonneg h) (Nat.cast_nonneg u) (Nat.cast_nonneg k)
    (by exact_mod_cast ha'.2) (by exact_mod_cast hn) hf⟩

end LogEnergy

namespace LogEnergy

lemma slope_change {L R : ℝ} (hl : 1 ≤ L) (hr : L ≤ R) (hd : R ≤ 2*L) :
    R*(1+Real.log R)-L*(1+Real.log L) ≤ 3*(R-L)*(1+Real.log L) := by
  have hl' : 0 < L := by linarith
  have ht := Real.log_le_log hl' hr
  linarith only [(log_bounds hl' hr).2,
    mul_nonneg (sub_nonneg.mpr hr) (Real.log_nonneg hl),
    mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr ht)]

lemma thin {L R m k k' p : ℝ} (hl : 1 ≤ L) (hr : L ≤ R) (hd : R ≤ 2*L)
    (hk : 0 ≤ k) (hm : 0 ≤ m) (hw : (R-L)^3 ≤ 4*m*L^2) (hp : p ≤ (R-L)^2)
    (ha : L*k*(1+Real.log L) ≤ p+1)
    (hb : p ≤ R*k*(1+Real.log R)+1)
    (hc : L*k'*(1+Real.log L) ≤ p+1) :
    k' < k+(12*m+6) := by
  have hl' : 0 < L := by linarith
  have hd' : R-L ≤ L := by linarith
  have h1 : (R-L)*k*(1+Real.log L) ≤ (4*m+1)*L := by
    apply le_of_mul_le_mul_left _ hl'
    linarith only [hd',mul_le_mul_of_nonneg_left hl hl'.le,hw,mul_le_mul_of_nonneg_left
      (ha.trans (add_le_add_left hp 1)) (sub_nonneg.mpr hr)]
  have h2 := mul_le_mul_of_nonneg_right (slope_change hl hr hd) hk
  by_contra! hj
  have h3 : 12*m+6 ≤ (k'-k)*(1+Real.log L) := by
    have h4 := Real.log_nonneg hl
    nlinarith only [hj,mul_nonneg (by linarith : 0 ≤ k'-k) h4]
  linarith only [hl,h1,h2,hb,hc,mul_le_mul_of_nonneg_left h3 hl'.le]

variable {F : ℝ → ℝ}

lemma thin_hits (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t)
    {L R N m h u k k' : ℕ} {S : Finset ℕ} (hl : 1 ≤ L)
    (hr : L ≤ R) (hn : R ≤ N) (hd : N ≤ 2*L) (hm : (R-L)^3 ≤ m*N^2)
    (hs : S ⊆ Icc L R)
    (he : ∃ d ∈ S, d+k+u+h ∈ S ∧
          4*(N:ℝ)*|F ((d:ℝ)+k+u+h) - F ((d:ℝ)+k+h) - (F ((d:ℝ)+k+u) - F (d:ℝ))| < 1)
    (he' : ∃ d ∈ S, d+k'+u+h ∈ S ∧
          4*(N:ℝ)*|F ((d:ℝ)+k'+u+h) - F ((d:ℝ)+k'+h) - (F ((d:ℝ)+k'+u) - F (d:ℝ))| < 1) :
    k' < k+(12*m+6) := by
  obtain ⟨hh,hu,ha,hb⟩ := hit_band hF hl hn hs he
  have hc := (hit_band hF hl hn hs he').2.2.1
  have hr' : (L:ℝ) ≤ R := by exact_mod_cast hr
  have hd' : (N:ℝ) ≤ 2*L := by exact_mod_cast hd
  have hw : ((R:ℝ)-L)^3 ≤ 4*m*(L:ℝ)^2 := by
    rw [← Nat.cast_sub hr,show 4*m*(L:ℝ)^2 = (m:ℝ)*(2*L)^2 by ring]
    exact (by exact_mod_cast hm : ((↑(R-L):ℝ))^3 ≤ (m:ℝ)*(N:ℝ)^2).trans (by gcongr)
  have hp : (h:ℝ)*u ≤ ((R:ℝ)-L)^2 := by
    rw [← Nat.cast_sub hr,sq]
    exact_mod_cast Nat.mul_le_mul hh hu
  exact_mod_cast thin (by exact_mod_cast hl) hr'
    ((by exact_mod_cast hn : (R:ℝ) ≤ N).trans hd') (Nat.cast_nonneg k)
    (Nat.cast_nonneg m) hw hp ha hb hc

end LogEnergy

namespace LogEnergy

variable {F : ℝ → ℝ}

lemma short_triples (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t)
    {L R N m : ℕ} {S : Finset ℕ} (hl : 1 ≤ L)
    (hr : L ≤ R) (hn : R ≤ N) (hd : N ≤ 2*L) (hm : (R-L)^3 ≤ m*N^2)
    (hs : S ⊆ Icc L R) :
    {z ∈ Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N |
        let h := z.1
        let u := z.2.1
        let k := z.2.2
        h ≤ u ∧ ∃ d ∈ S, d+k+u+h ∈ S ∧
          4*(N:ℝ)*|F ((d:ℝ)+k+u+h) - F ((d:ℝ)+k+h) - (F ((d:ℝ)+k+u) - F (d:ℝ))| < 1}.card ≤
      (R-L)^2 * (12*m+6) := by
  let T := {z ∈ Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N |
        let h := z.1
        let u := z.2.1
        let k := z.2.2
        h ≤ u ∧ ∃ d ∈ S, d+k+u+h ∈ S ∧
          4*(N:ℝ)*|F ((d:ℝ)+k+u+h) - F ((d:ℝ)+k+h) - (F ((d:ℝ)+k+u) - F (d:ℝ))| < 1}
  have hh : T.card ≤ (Icc 1 (R-L) ×ˢ Icc 1 (R-L) ×ˢ range (12*m+6)).card := by
    apply card_le_card_of_injOn (fun z => (z.1,z.2.1,z.2.2%(12*m+6)))
    · rintro ⟨h,u,k⟩ hz
      obtain ⟨hp,_,he⟩ := mem_filter.mp hz
      have hg := hit_band hF hl hn hs he
      simp only [mem_product,mem_Icc] at hp
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨hp.1.1,hg.1⟩,mem_product.mpr
        ⟨mem_Icc.mpr ⟨hp.2.1.1,hg.2.1⟩,mem_range.mpr (Nat.mod_lt _ (by omega))⟩⟩
    rintro ⟨h,u,k⟩ hz ⟨i,v,j⟩ hy eq
    simp only [Prod.mk.injEq] at eq ⊢
    obtain ⟨rfl,rfl,he⟩ := eq
    refine ⟨rfl,rfl,Nat.ModEq.eq_of_abs_lt he ?_⟩
    have ha := (mem_filter.mp hz).2.2
    have hb := (mem_filter.mp hy).2.2
    have ha' := thin_hits hF hl hr hn hd hm hs ha hb
    have hb' := thin_hits hF hl hr hn hd hm hs hb ha
    simp only at ha' hb'
    rw [abs_lt]
    omega
  simpa only [T,card_product,Nat.card_Icc,Nat.add_sub_cancel,card_range,
    sq,mul_assoc] using hh

/-- The sharp quadratic scale on every window of width up to a
constant times N to the two thirds, including noninterval subsets. -/
theorem window (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t)
    {N H m : ℕ} {S : Finset ℕ} (hs : S ⊆ Ioc (N/2) N)
    (hw : ∀ x ∈ S, ∀ y ∈ S, x ≤ y+H) (hm : H^3 ≤ m*N^2) :
    let f : ℕ → ℝ := fun i => 4*(N:ℝ)*F i
    {a ∈ (S ×ˢ S) ×ˢ (S ×ˢ S) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1}.card ≤
      8*((H+1)^2 + H^2*(12*m+6)) := by
  intro f
  rcases eq_empty_or_nonempty S with rfl|he
  · simp
  let L := S.min' he
  let R := S.max' he
  have hL : L ∈ S := min'_mem S he
  have hR : R ∈ S := max'_mem S he
  have ll := mem_Ioc.mp (hs hL)
  have rr := mem_Ioc.mp (hs hR)
  have hs' : S ⊆ Icc L R :=
    fun x hx => mem_Icc.mpr ⟨min'_le _ x hx,le_max' _ x hx⟩
  have hr := (mem_Icc.mp (hs' hR)).1
  have hd : R-L ≤ H := by have := hw R hR L hL; omega
  have hS : S.card ≤ H+1 := by
    apply (card_le_card hs').trans
    rw [Nat.card_Icc]
    omega
  have hs'' : S ⊆ Icc 1 N := by
    intro x hx
    have := mem_Ioc.mp (hs hx)
    rw [mem_Icc]
    omega
  apply (triples hF hs'').trans
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add (Nat.pow_le_pow_left hS 2)
  exact (short_triples hF (by omega) hr rr.2 (by omega)
    ((Nat.pow_le_pow_left hd 3).trans hm) hs').trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd 2))

end LogEnergy

namespace LogEnergy

variable {F : ℝ → ℝ}

lemma upper_lip (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t)
    {x y N H : ℕ} (hx : x ∈ Ioc (N/2) N)
    (hy : y ∈ Ioc (N/2) N) (hw : x ≤ y+H) :
    F x - F y ≤ (H:ℝ)*(1+Real.log N) := by
  obtain ⟨hx,hx'⟩ := mem_Ioc.mp hx
  obtain ⟨hy,hy'⟩ := mem_Ioc.mp hy
  have hn := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N) : (1:ℝ) ≤ N)
  rcases le_total y x with h|h
  · have hi : (x:ℝ) ≤ (y:ℝ) + H := by exact_mod_cast hw
    apply (slope hF (x := y) (y := x) (R := N) one_pos (by exact_mod_cast (by omega : 1 ≤ y))
      (by exact_mod_cast h) (by exact_mod_cast hx')).2.trans
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hi : (x:ℝ) ≤ y := by exact_mod_cast h
  have hl := sep hF (by exact_mod_cast (by omega : 1 ≤ x)) hi
  apply le_trans _ (by positivity : (0:ℝ) ≤ H*(1+Real.log N))
  linarith

lemma lower_lip (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t)
    {x y N : ℕ} (hx : x ∈ Ioc (N/2) N)
    (hy : y ∈ Ioc (N/2) N) (hw : y ≤ x) :
    ((x:ℝ)-y)*(1+Real.log N) ≤ 2*(F x - F y) := by
  obtain ⟨hx,hx'⟩ := mem_Ioc.mp hx
  obtain ⟨hy,hy'⟩ := mem_Ioc.mp hy
  have hy1 : 1 ≤ (y:ℝ) := by exact_mod_cast (by omega : 1 ≤ y)
  have hy0 : 0 < (y:ℝ) := by linarith
  have ht := (log_bounds hy0 (by exact_mod_cast hy' : (y:ℝ) ≤ N)).2
  have hu : (N:ℝ) ≤ 2*y := by exact_mod_cast (by omega : N ≤ 2*y)
  have hr : Real.log N - Real.log y ≤ 1 := by
    apply le_of_mul_le_mul_left _ hy0
    linarith
  have h : (y:ℝ) ≤ x := by exact_mod_cast hw
  have hs := (slope hF hy0 le_rfl h le_rfl).1
  have hp : 1+Real.log N ≤ 2*(1+Real.log y) := by linarith [Real.log_nonneg hy1]
  linarith only [hs,mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr h)]

lemma forced_window (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t)
    {a b c d i j l t N H : ℕ} (hh : 1 ≤ H)
    (ha : a ∈ Ioc (N/2) N) (hb : b ∈ Ioc (N/2) N)
    (hc : c ∈ Ioc (N/2) N) (hd : d ∈ Ioc (N/2) N)
    (hi : i ∈ Ioc (N/2) N) (hj : j ∈ Ioc (N/2) N)
    (hl : l ∈ Ioc (N/2) N) (ht : t ∈ Ioc (N/2) N)
    (hw : b ≤ j+H) (hv : c ≤ l+H) (hu : t ≤ d+H)
    (he : |F a - F b - (F c - F d)| < 1) (hf : |F i - F j - (F l - F t)| < 1) :
    a ≤ i + 10*H := by
  have hn : 1 ≤ N := by have h := mem_Ioc.mp ha; omega
  by_contra! h
  have h1 := lower_lip hF ha hi (by omega)
  have h2 := upper_lip hF hb hj hw
  have h3 := upper_lip hF hc hl hv
  have h4 := upper_lip hF ht hd hu
  have h5 := (abs_lt.mp he).2
  have h6 := (abs_lt.mp hf).1
  have hn' := Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ N)
  have hh' : 1 ≤ (H:ℝ) := by exact_mod_cast hh
  have h7 := mul_lt_mul_of_pos_right (by exact_mod_cast h : (i:ℝ)+10*H < a)
    (by positivity : 0 < 1+Real.log N)
  linarith only [h1,h2,h3,h4,h5,h6,h7,hh',mul_nonneg (Nat.cast_nonneg (α := ℝ) H) hn']

end LogEnergy

namespace LogEnergy

variable {f : ℕ → ℝ} {E : Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → ℝ}

lemma restrict_first (hE : ∀ A B C D, E A B C D =
      ({a ∈ (A ×ˢ B) ×ˢ (C ×ˢ D) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1}.card : ℝ))
    (U A B C : Finset ℕ) :
    E U A B C = E {x ∈ U | ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, |f x-f a-(f b-f c)| < 1} A B C := by
  rw [hE,hE]
  apply congrArg (fun s : Finset ((ℕ × ℕ) × ℕ × ℕ) => (s.card:ℝ))
  ext p
  simp only [mem_filter,mem_product]
  refine ⟨fun h => ?_,fun h => ?_⟩
  · obtain ⟨⟨⟨hx,ha⟩,hb,hc⟩,hp⟩ := h
    exact ⟨⟨⟨⟨hx,_,ha,_,hb,_,hc,hp⟩,ha⟩,hb,hc⟩,hp⟩
  · obtain ⟨⟨⟨⟨hx,_⟩,ha⟩,hb,hc⟩,hp⟩ := h
    exact ⟨⟨⟨hx,ha⟩,hb,hc⟩,hp⟩

theorem cover_three (hE : ∀ A B C D, E A B C D =
      ({a ∈ (A ×ˢ B) ×ˢ (C ×ˢ D) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1}.card : ℝ))
    {ι : Type} (J : Finset ι) (T : ι → Finset ℕ)
    (U : Finset ℕ) (hu : ∀ x ∈ U, ∃ i ∈ J, x ∈ T i) {b : ℝ}
    (ht : ∀ i ∈ J, ∀ j ∈ J, ∀ k ∈ J, E U (T i) (T j) (T k) ≤ b) :
    E U U U U ≤ (J.card:ℝ)^3*b := by
  have split := piece hE J T U hu
  rw [show (J.card:ℝ)^3*b = ∑ _i ∈ J, ∑ _j ∈ J, ∑ _k ∈ J, b by
    simp only [sum_const,nsmul_eq_mul]; ring]
  apply (split U U U).trans
  apply sum_le_sum
  intro i hi
  rw [reverse_pairs hE]
  apply (split _ _ _).trans
  apply sum_le_sum
  intro j hj
  rw [exchange hE]
  apply (split _ _ _).trans
  apply sum_le_sum
  intro k hk
  rw [reverse_pairs hE]
  exact ht k hk i hi j hj

lemma restricted_block (hE : ∀ A B C D, E A B C D =
      ({a ∈ (A ×ˢ B) ×ˢ (C ×ˢ D) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1}.card : ℝ))
    {F : ℝ → ℝ} (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t)
    {N H : ℕ} (hf : ∀ a b c d : ℕ, |f a - f b - (f c - f d)| < 1 → |F a - F b - (F c - F d)| < 1)
    (hh : 1 ≤ H) {U A B C : Finset ℕ} (hu : U ⊆ Ioc (N/2) N)
    (ha : A ⊆ U) (hb : B ⊆ U) (hc : C ⊆ U)
    (wa : ∀ x ∈ A, ∀ y ∈ A, x ≤ y+H) (wb : ∀ x ∈ B, ∀ y ∈ B, x ≤ y+H)
    (wc : ∀ x ∈ C, ∀ y ∈ C, x ≤ y+H) {b : ℝ}
    (ht : ∀ S ⊆ U, (∀ x ∈ S, ∀ y ∈ S, x ≤ y+10*H) → E S S S S ≤ b) :
    E U A B C ≤ 9*b := by
  let V := {x ∈ U | ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, |f x-f a-(f b-f c)| < 1}
  have hv : V ⊆ U := filter_subset _ _
  have wv : ∀ x ∈ V, ∀ y ∈ V, x ≤ y+10*H := by
    intro x hx y hy
    obtain ⟨hx,a,ha',i,hi,c,hc',hp⟩ := mem_filter.mp hx
    obtain ⟨hy,d,hd,j,hj,t,ht',hq⟩ := mem_filter.mp hy
    exact forced_window hF hh (hu hx) (hu (ha ha')) (hu (hb hi)) (hu (hc hc'))
      (hu hy) (hu (ha hd)) (hu (hb hj)) (hu (hc ht'))
      (wa _ ha' _ hd) (wb _ hi _ hj) (wc _ ht' _ hc') (hf _ _ _ _ hp) (hf _ _ _ _ hq)
  have big {S : Finset ℕ} (w : ∀ x ∈ S, ∀ y ∈ S, x ≤ y+H) :
      ∀ x ∈ S, ∀ y ∈ S, x ≤ y+10*H := by
    intro x hx y hy
    have := w x hx y hy
    omega
  rw [restrict_first hE]
  exact all_mixed hE V A B C (ht V hv wv) (ht A ha (big wa)) (ht B hb (big wb))
    (ht C hc (big wc))

end LogEnergy

namespace LogEnergy

lemma choose_size (N : ℕ) (hn : 1 ≤ N) :
    ∃ K : ℕ, 1 ≤ K ∧ N ≤ K^3 ∧ K^3 ≤ 8*N ∧ (↑K:ℝ) ≤ 2*(N:ℝ)^(1/3:ℝ) := by
  let r := (N:ℝ)^(1/3:ℝ)
  have hr : 1 ≤ r := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have he : r^3 = (N:ℝ) := by
    dsimp [r]
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  let K := ⌈r⌉₊
  have hk : r ≤ K := Nat.le_ceil _
  have hl : (K:ℝ) ≤ 2*r := by
    have he' : (K:ℝ) < r+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hp : (N:ℝ) ≤ (K:ℝ)^3 := he ▸ (by gcongr : r^3 ≤ (K:ℝ)^3)
  have hu : (K:ℝ)^3 ≤ 8*(N:ℝ) := calc
    _ ≤ (2*r)^3 := by gcongr
    _ = 8*(N:ℝ) := by rw [mul_pow,he]; norm_num
  exact ⟨K,by exact_mod_cast hr.trans hk,by exact_mod_cast hp,by exact_mod_cast hu,hl⟩

lemma cover_le {N K H : ℕ} (hn : N ≤ H*K) (hh : 1 ≤ H) :
    let U := Ioc (N/2) N
    let T := fun i => U ∩ Ico (i*H) (i*H+H)
    ∀ x ∈ U, ∃ i ∈ range (K+1), x ∈ T i := by
  intro U T x hx
  have he : x/H ≤ K := Nat.div_le_of_le_mul ((mem_Ioc.mp hx).2.trans hn)
  exact ⟨x/H,mem_range.mpr (by omega),mem_inter.mpr ⟨hx,mem_Ico.mpr
    ⟨Nat.div_mul_le_self _ _,Nat.lt_div_mul_add hh⟩⟩⟩

lemma cube_arith {N K : ℕ} (hk : 1 ≤ K) (hl : K^3 ≤ 8*N)
    (hp : (K:ℝ) ≤ 2*(N:ℝ)^(1/3:ℝ)) :
    ((K:ℝ)+1)^3*(9*(620000000*((K:ℝ)^2)^2)) ≤
      6000000000000*(N:ℝ)^(2+1/3:ℝ) := by
  have hk' : 1 ≤ (K:ℝ) := by exact_mod_cast hk
  have hn : (0:ℝ) < N := by
    have := Nat.pow_le_pow_left hk 3
    exact_mod_cast (by norm_num at this; omega : 0 < N)
  have hl' : (K:ℝ)^3 ≤ 8*N := by exact_mod_cast hl
  calc
    _ ≤ (2*(K:ℝ))^3*(9*(620000000*((K:ℝ)^2)^2)) := by gcongr; linarith
    _ = 44640000000*((K:ℝ)^3)^2*(K:ℝ) := by ring
    _ ≤ 44640000000*(8*(N:ℝ))^2*(2*(N:ℝ)^(1/3:ℝ)) := by gcongr
    _ = 5713920000000*(N:ℝ)^(2+1/3:ℝ) := by rw [Real.rpow_add hn,Real.rpow_two]; ring
    _ ≤ _ := by gcongr; norm_num

lemma cube_width {N K : ℕ} (hl : K^3 ≤ 8*N) : (10*K^2)^3 ≤ 64000*N^2 := calc
  _ = 1000*(K^3)^2 := by ring
  _ ≤ 1000*(8*N)^2 := by gcongr
  _ = _ := by ring

lemma charge {H : ℕ} (hh : 1 ≤ H) :
    8*((10*H+1)^2 + (10*H)^2*(12*64000+6)) ≤ 620000000*H^2 := calc
  _ ≤ 8*((11*H)^2 + (10*H)^2*(12*64000+6)) := by gcongr; omega
  _ = 614405768*H^2 := by ring
  _ ≤ _ := by gcongr; norm_num

end LogEnergy

namespace LogEnergy

variable {f : ℕ → ℝ} {E : Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → ℝ}

/-- Unconditional three-block estimate on the upper half. -/
theorem cube (hE : ∀ A B C D, E A B C D =
      ({a ∈ (A ×ˢ B) ×ˢ (C ×ˢ D) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1}.card : ℝ))
    {F : ℝ → ℝ} (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t)
    {N : ℕ} (hf : f = fun i : ℕ => 4*(N:ℝ)*F i) (hn : 1 ≤ N) :
    let U := Ioc (N/2) N
    E U U U U ≤ 6000000000000*(N:ℝ)^(2+1/3:ℝ) := by
  intro U
  obtain ⟨K,hk,hk1,hk2,hk3⟩ := choose_size N hn
  let H := K^2
  have hh : 1 ≤ H := one_le_pow₀ hk
  have hk' : N ≤ H*K := by simpa only [H,← pow_succ] using hk1
  let T := fun i => U ∩ Ico (i*H) (i*H+H)
  have ht (i : ℕ) : T i ⊆ U := inter_subset_left
  have wt (i : ℕ) : ∀ x ∈ (T i), ∀ y ∈ (T i), x ≤ y+H := by
    intro x hx y hy
    have hx' := mem_Ico.mp (mem_inter.mp hx).2
    have hy' := mem_Ico.mp (mem_inter.mp hy).2
    omega
  have he (S : Finset ℕ) (hs : S ⊆ U) (hw : ∀ x ∈ S, ∀ y ∈ S, x ≤ y+10*H) :
      E S S S S ≤ 620000000*(H:ℝ)^2 := by
    rw [hE,hf]
    exact_mod_cast (window hF hs hw (cube_width hk2)).trans (charge hh)
  refine (cover_three hE (range (K+1)) T U (cover_le hk' hh)
    (b := 9*(620000000*(H:ℝ)^2)) ?_).trans ?_
  · intro i _ j _ k _
    have ht' : ∀ a b c d : ℕ, |f a - f b - (f c - f d)| < 1 → |F a - F b - (F c - F d)| < 1 := by
      intro a b c d h
      rw [hf,rescale (fun i : ℕ => F i) N] at h
      exact (sharpen hn h).1
    exact restricted_block hE hF ht' hh (Subset.refl _) (ht i) (ht j) (ht k)
      (wt i) (wt j) (wt k) he
  · simpa only [H,card_range,Nat.cast_add,Nat.cast_one,Nat.cast_pow] using
      cube_arith hk hk2 hk3

variable {F : ℝ → ℝ}

/-- In particular the requested bound holds for every exponent loss at
least one third, uniformly over all admissible tolerances. -/
theorem unconditional (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t)
    {ε : ℝ} (he : 1/3 ≤ ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N → ∀ γ : ℝ, (N:ℝ)⁻¹ ≤ γ → γ ≤ 1 →
      (Nat.card {v : Fin 4 → Fin N //
    |F ((v 0).val + 1 : ℕ) - F ((v 1).val + 1 : ℕ) +
      F ((v 2).val + 1 : ℕ) - F ((v 3).val + 1 : ℕ)| < γ} : ℝ) ≤ K*γ*(N:ℝ)^(3+ε) := by
  let E (N : ℕ) (A B C D : Finset ℕ) : ℝ :=
    let f : ℕ → ℝ := fun i => 4*(N:ℝ)*F i
    {a ∈ (A ×ˢ B) ×ˢ (C ×ˢ D) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1}.card
  have hE : ∀ N : ℕ, let f : ℕ → ℝ := fun i => 4*(N:ℝ)*F i
      ∀ A B C D, E N A B C D =
      ({a ∈ (A ×ˢ B) ×ˢ (C ×ˢ D) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1}.card : ℝ) := fun _ _ _ _ _ => rfl
  apply to_full (F := fun i : ℕ => F i) (E := E) hE
    (by norm_num : (0:ℝ) < 6000000000000) (by linarith : 0 ≤ ε)
  intro N hn U
  refine (cube (f := fun i : ℕ => 4*(N:ℝ)*F i) (E := E N) (hE N) hF rfl hn).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hn : (1:ℝ) ≤ N) (by linarith)) (by norm_num)

end LogEnergy

namespace LogEnergy

lemma reciprocal_sum (N : ℕ) :
    (∑ i ∈ Icc 1 N, (i:ℝ)⁻¹) ≤ 1+Real.log N := by
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    using harmonic_le_one_add_log N

lemma count_span {α : Type} (S : Finset α) (F : α → ℕ) (D : ℝ)
    (hd : 0 ≤ D) (h : ∀ a ∈ S, ∀ b ∈ S, (F a:ℝ) ≤ F b+D)
    (hi : Set.InjOn F ↑S) :
    (S.card:ℝ) ≤ 1+D := by
  let T := S.image F
  rw [← card_image_of_injOn hi]
  rcases T.eq_empty_or_nonempty with he|he
  · rw [show S.image F = ∅ from he,card_empty,Nat.cast_zero]
    linarith
  let l := T.min' he
  let r := T.max' he
  have hl : l ∈ T := min'_mem _ _
  have hr : r ∈ T := max'_mem _ _
  have hre : l ≤ r := min'_le _ _ hr
  have sub : T ⊆ Icc l r := fun x hx =>
    mem_Icc.mpr ⟨min'_le _ x hx,le_max' _ x hx⟩
  obtain ⟨a,ha,ea⟩ := mem_image.mp hr
  obtain ⟨b,hb,eb⟩ := mem_image.mp hl
  have hh := h a ha b hb
  rw [ea,eb] at hh
  refine (Nat.cast_le.mpr (card_le_card sub)).trans ?_
  rw [Nat.card_Icc,Nat.cast_sub (by omega)]
  push_cast
  linarith

lemma count_spans {α β : Type} [DecidableEq β] (S : Finset α) (B : Finset β)
    (f : α → β) (g : α → ℕ) (D : β → ℝ)
    (hm : ∀ a ∈ S, f a ∈ B) (hd : ∀ i ∈ B, 0 ≤ D i)
    (he : ∀ a ∈ S, ∀ b ∈ S, f a = f b →
      (g a:ℝ) ≤ g b + D (f a) ∧ (g a = g b → a = b)) :
    (S.card:ℝ) ≤ ∑ i ∈ B, (1+D i) := by
  have hm' : Set.MapsTo f ↑S ↑B := hm
  rw [card_eq_sum_card_fiberwise hm',Nat.cast_sum]
  apply sum_le_sum
  intro i hi
  apply count_span _ g _ (hd i hi)
  · intro a ha b hb
    obtain ⟨ha,ea⟩ := mem_filter.mp ha
    obtain ⟨hb,eb⟩ := mem_filter.mp hb
    rw [← ea]
    exact (he a ha b hb (ea.trans eb.symm)).1
  intro a ha b hb
  obtain ⟨ha,ea⟩ := mem_filter.mp ha
  obtain ⟨hb,eb⟩ := mem_filter.mp hb
  exact (he a ha b hb (ea.trans eb.symm)).2

lemma cost_sum {H M N : ℕ} (hn : 1 ≤ N) (hh : H ≤ N) (D : ℝ) (hd : 0 ≤ D) :
    (∑ i ∈ Icc 1 H ×ˢ Icc 1 H ×ˢ range M, (1+D*(i.1:ℝ)⁻¹*(i.2.1:ℝ)⁻¹)) ≤
      M*((H:ℝ)^2+D*(1+Real.log N)^2) := by
  let s := ∑ i ∈ Icc 1 H, (i:ℝ)⁻¹
  have hs : s ≤ 1+Real.log N := by
    refine le_trans ?_ (reciprocal_sum N)
    exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hh)
      (fun i _ _ => by positivity)
  have hs' : 0 ≤ s := by dsimp [s]; positivity
  have hn' := Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ N)
  refine le_trans (le_of_eq ?_) (show M*((H:ℝ)^2+D*s^2) ≤
    (M:ℝ)*((H:ℝ)^2+D*(1+Real.log N)^2) by gcongr)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_product,Nat.card_Icc,
    Nat.add_sub_cancel,card_range,Nat.cast_mul]
  simp only [sum_product,sum_const,card_range,nsmul_eq_mul,← mul_sum,
    ← sum_mul]
  dsimp [s]
  ring

end LogEnergy

namespace LogEnergy

lemma normalize {F : ℝ → ℝ} {γ : ℝ} (hg : 0 < γ) :
    let f : ℕ → ℝ := fun i => F i/γ
    ∀ a b c d : ℕ, |f a - f b - (f c - f d)| < 1 ↔ |F a - F b - (F c - F d)| < γ := by
  intro f a b c d
  dsimp [f]
  rw [← sub_div,← sub_div,← sub_div,abs_div,abs_of_pos hg,div_lt_iff₀ hg,one_mul]

variable {F : ℝ → ℝ}

lemma wide_shape (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t)
    {a b c d : ℕ} (hb : 1 ≤ b) (hd : 1 ≤ d)
    (bc : b ≤ c) (ca : c ≤ a) (he : |F a - F b - (F c - F d)| < 1) :
    (a = c ∧ b = d) ∨ (c < a ∧ a+d ≤ b+c) := by
  rcases eq_or_lt_of_le ca with rfl|h
  · left
    refine ⟨rfl,discrete hF hb hd ?_⟩
    convert he using 2
    ring
  right
  refine ⟨h,?_⟩
  have hc : d < c := by
    by_contra! h'
    have hi : (c:ℝ) ≤ d := by exact_mod_cast h'
    have hp := sep hF (by exact_mod_cast hb.trans bc) hi
    linarith only [hi,hp,(abs_lt.mp he).2,integer_sep hF hb (bc.trans_lt h)]
  by_contra! hl
  let v := a-c
  have hv : c+v = a := by dsimp [v]; omega
  have hdv := integer_sep hF hb (show b < d+v by omega)
  have hgap := (gap_bound hF (L := 1) (x := d) (y := c) (h := v) (R := a)
    one_pos (by exact_mod_cast hd) (by exact_mod_cast hc.le) (by positivity)
    (by exact_mod_cast hv.le)).1
  rw [← Nat.cast_add,hv,← Nat.cast_add] at hgap
  have hgc : (d:ℝ) ≤ c := by exact_mod_cast hc.le
  have ha : 0 < (a:ℝ) := by exact_mod_cast (by omega : 0 < a)
  have g := nonneg_of_mul_nonneg_right
    ((mul_nonneg (sub_nonneg.mpr hgc) (Nat.cast_nonneg v)).trans hgap) ha
  linarith only [hdv,g,(abs_lt.mp he).2]

lemma wide_band (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t)
    {L d h u k R γ : ℝ} (hl : 1 ≤ L)
    (hd : L ≤ d) (hh : 0 ≤ h) (hu : 0 ≤ u) (hk : 0 ≤ k)
    (hr : d+k+u+h ≤ R)
    (he : |F (d+k+u+h) - F (d+k+h) - (F (d+k+u) - F d)| < γ) :
    L*k*(1+Real.log L) ≤ h*u+L*γ ∧ h*u ≤ R*k*(1+Real.log R)+R*γ := by
  have hl' : 0 < L := by linarith
  have gap := gap_bound hF (x := d+k) (y := d+k+u) hl'
    (by linarith) (by linarith) hh hr
  have sl := slope hF hl' hd (by linarith : d ≤ d+k) (by linarith : d+k ≤ R)
  have hr' : 0 ≤ R := by linarith
  obtain ⟨lo,hi⟩ := abs_lt.mp he
  constructor
  · linarith only [mul_le_mul_of_nonneg_left lo.le hl'.le,gap.2,
      mul_le_mul_of_nonneg_left sl.1 hl'.le]
  · linarith only [mul_le_mul_of_nonneg_left hi.le hr',gap.1,
      mul_le_mul_of_nonneg_left sl.2 hr']

end LogEnergy

namespace LogEnergy

lemma wide_thin {L R m k k' p : ℝ} (hl : 1 ≤ L) (hr : L ≤ R) (hd : R ≤ 2*L)
    (hk : 0 ≤ k) (hm : 0 ≤ m) (hw : (R-L)^3 ≤ 4*m*L^2) (hp : p ≤ (R-L)^2)
    (ha : L*k*(1+Real.log L) ≤ p+L)
    (hb : p ≤ R*k*(1+Real.log R)+R)
    (hc : L*k'*(1+Real.log L) ≤ p+L) :
    k' < k+(12*m+7) := by
  have hl' : 0 < L := by linarith
  have hd' : R-L ≤ L := by linarith
  have h1 : (R-L)*k*(1+Real.log L) ≤ (4*m+1)*L := by
    apply le_of_mul_le_mul_left _ hl'
    linarith only [mul_le_mul_of_nonneg_left hd' hl'.le,hw,mul_le_mul_of_nonneg_left
      (ha.trans (add_le_add_left hp L)) (sub_nonneg.mpr hr)]
  have h2 := mul_le_mul_of_nonneg_right (slope_change hl hr hd) hk
  by_contra! hj
  have h3 : 12*m+7 ≤ (k'-k)*(1+Real.log L) := by
    have h4 := Real.log_nonneg hl
    nlinarith only [hj,mul_nonneg (by linarith : 0 ≤ k'-k) h4]
  linarith only [hl,hd,h1,h2,hb,hc,mul_le_mul_of_nonneg_left h3 hl'.le]

lemma shift_arith {N h u k D γ : ℝ} (hn : 1 ≤ N) (hg : 0 ≤ γ)
    (hh : 0 < h) (hu : 0 < u) (hd : 0 ≤ D) (he : D ≤ N)
    (ha : h*u ≤ N*k*(1+Real.log N)+N*γ) (hb : D*k ≤ 2*N*γ) :
    D ≤ 3*N^2*γ*(1+Real.log N)*h⁻¹*u⁻¹ := by
  have hl := Real.log_nonneg hn
  have hp : 0 < N := by linarith
  rw [← div_eq_mul_inv,le_div_iff₀ hu,← div_eq_mul_inv,le_div_iff₀ hh]
  linarith only [mul_le_mul_of_nonneg_left ha hd,
    mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ N*(1+Real.log N)),
    mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ N*γ),
    show 0 ≤ N^2*γ*Real.log N by positivity]

variable {F : ℝ → ℝ}

lemma translation_span (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t)
    {x y h u k N : ℕ} {γ : ℝ} (hg : 0 < γ)
    (hx : 1 ≤ x) (hn : x+k+u+h ≤ N) (_hy : 1 ≤ y) (hm : y+k+u+h ≤ N)
    (hh : 1 ≤ h) (hu : 1 ≤ u)
    (ha : |F ((x:ℝ)+k+u+h) - F ((x:ℝ)+k+h) - (F ((x:ℝ)+k+u) - F (x:ℝ))| < γ) (hb : |F ((y:ℝ)+k+u+h) - F ((y:ℝ)+k+h) - (F ((y:ℝ)+k+u) - F (y:ℝ))| < γ) :
    (y:ℝ) ≤ x + 3*(N:ℝ)^2*γ*(1+Real.log N)*(h:ℝ)⁻¹*(u:ℝ)⁻¹ := by
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hl := Real.log_nonneg hn'
  have hg' : 0 ≤ 3*(N:ℝ)^2*γ*(1+Real.log N)*(h:ℝ)⁻¹*(u:ℝ)⁻¹ := by positivity
  rcases le_total y x with hxy|hxy
  · exact (by exact_mod_cast hxy : (y:ℝ) ≤ x).trans (le_add_of_nonneg_right hg')
  have hxy' : (x:ℝ) ≤ y := by exact_mod_cast hxy
  have hp := (wide_band hF (L := 1) (R := N) le_rfl (by exact_mod_cast hx)
    (Nat.cast_nonneg h) (Nat.cast_nonneg u) (Nat.cast_nonneg k)
    (by exact_mod_cast hn) ha).2
  have ht := translate hF (by exact_mod_cast hx : (0:ℝ) < x) hxy'
    (Nat.cast_nonneg h) (Nat.cast_nonneg u) (Nat.cast_nonneg k)
    (by exact_mod_cast (by omega : y+k ≤ N) : (y:ℝ)+k ≤ N)
  have hv : ((y:ℝ)-x)*k ≤ 2*N*γ := by
    linarith only [ht,mul_le_mul_of_nonneg_left (abs_lt.mp ha).2.le (Nat.cast_nonneg (α := ℝ) N),
      mul_le_mul_of_nonneg_left (abs_lt.mp hb).1.le (Nat.cast_nonneg (α := ℝ) N)]
  have hs := shift_arith hn' hg.le (by exact_mod_cast hh : (0:ℝ) < h)
    (by exact_mod_cast hu : (0:ℝ) < u) (sub_nonneg.mpr hxy')
    (by have : (y:ℝ) ≤ N := by exact_mod_cast (by omega : y ≤ N)
        linarith [Nat.cast_nonneg (α := ℝ) x]) hp hv
  linarith only [hs]

end LogEnergy

namespace LogEnergy

variable {F : ℝ → ℝ}

lemma wide_size (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t)
    {L R d h u k : ℕ} {γ : ℝ} (hg : γ ≤ 1) (hl : 1 ≤ L)
    (hd : L ≤ d) (hr : d+k+u+h ≤ R) (he : |F ((d:ℝ)+k+u+h) - F ((d:ℝ)+k+h) - (F ((d:ℝ)+k+u) - F (d:ℝ))| < γ) :
    (L:ℝ)*k*(1+Real.log L) ≤ (h:ℝ)*u+L ∧ (h:ℝ)*u ≤ (R:ℝ)*k*(1+Real.log R)+R := by
  obtain ⟨ha,hb⟩ := wide_band hF (L := L) (R := R) (by exact_mod_cast hl)
    (by exact_mod_cast hd) (Nat.cast_nonneg h) (Nat.cast_nonneg u)
    (Nat.cast_nonneg k) (by exact_mod_cast hr) he
  constructor
  · linarith only [ha,mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) L)]
  · linarith only [hb,mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) R)]

lemma mod_unique (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t)
    {L R N m h u k j a b : ℕ} {γ : ℝ} (hg : γ ≤ 1)
    (hl : 1 ≤ L) (hn : R ≤ N) (hd : N ≤ 2*L) (hm : (R-L)^3 ≤ m*N^2)
    (ha : L ≤ a) (har : a+k+u+h ≤ R) (he : |F ((a:ℝ)+k+u+h) - F ((a:ℝ)+k+h) - (F ((a:ℝ)+k+u) - F (a:ℝ))| < γ)
    (hb : L ≤ b) (hbr : b+j+u+h ≤ R) (hf : |F ((b:ℝ)+j+u+h) - F ((b:ℝ)+j+h) - (F ((b:ℝ)+j+u) - F (b:ℝ))| < γ)
    (heq : k%(12*m+7) = j%(12*m+7)) : k = j := by
  have hr : L ≤ R := by omega
  have hl' : 1 ≤ (L:ℝ) := by exact_mod_cast hl
  have hr' : (L:ℝ) ≤ R := by exact_mod_cast hr
  have hd' : (N:ℝ) ≤ 2*L := by exact_mod_cast hd
  have hd'' : (R:ℝ) ≤ 2*L := (by exact_mod_cast hn : (R:ℝ) ≤ N).trans hd'
  have hw : ((R:ℝ)-L)^3 ≤ 4*m*(L:ℝ)^2 := by
    rw [← Nat.cast_sub hr,show 4*m*(L:ℝ)^2 = (m:ℝ)*(2*L)^2 by ring]
    exact (by exact_mod_cast hm : ((↑(R-L):ℝ))^3 ≤ (m:ℝ)*(N:ℝ)^2).trans (by gcongr)
  have hp : (h:ℝ)*u ≤ ((R:ℝ)-L)^2 := by
    rw [← Nat.cast_sub hr,sq]
    exact_mod_cast Nat.mul_le_mul (by omega : h ≤ R-L) (by omega : u ≤ R-L)
  obtain ⟨ka,kb⟩ := wide_size hF hg hl ha har he
  obtain ⟨ja,jb⟩ := wide_size hF hg hl hb hbr hf
  have h1 : j < k+(12*m+7) := by
    exact_mod_cast wide_thin hl' hr' hd'' (Nat.cast_nonneg k) (Nat.cast_nonneg m) hw hp ka kb ja
  have h2 : k < j+(12*m+7) := by
    exact_mod_cast wide_thin hl' hr' hd'' (Nat.cast_nonneg j) (Nat.cast_nonneg m) hw hp ja jb ka
  apply Nat.ModEq.eq_of_abs_lt heq
  rw [abs_lt]
  omega

lemma to_params (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t)
    {L R : ℕ} {S : Finset ℕ} {f : ℕ → ℝ} {γ : ℝ}
    (hg : γ ≤ 1) (hf : ∀ a b c d : ℕ, |f a - f b - (f c - f d)| < 1 ↔ |F a - F b - (F c - F d)| < γ)
    (hl : 1 ≤ L) (hs : S ⊆ Icc L R) {p : (ℕ × ℕ) × ℕ × ℕ}
    (hp : p ∈ {a ∈ {a ∈ (S ×ˢ S) ×ˢ (S ×ˢ S) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1} | a.2.2 ≤ a.1.1 ∧ a.1.2 ≤ a.2.1 ∧ a.2.1 ≤ a.1.1}) (hx : p.1.1 ≠ p.2.1) :
    let h := p.1.1-p.2.1
      let u := p.1.1-p.1.2
      let k := p.1.2+p.2.1-(p.1.1+p.2.2)
      
      p.1.1+p.2.2 ≤ p.1.2+p.2.1 ∧
      1 ≤ h ∧ 1 ≤ u ∧ L ≤ p.2.2 ∧ p.2.2+k+u+h ≤ R ∧
      |F ((p.2.2:ℝ)+k+u+h) - F ((p.2.2:ℝ)+k+h) - (F ((p.2.2:ℝ)+k+u) - F (p.2.2:ℝ))| < γ := by
  rcases p with ⟨⟨a,b⟩,c,d⟩
  simp only [mem_filter,mem_product] at hp
  obtain ⟨⟨⟨⟨ha,hb⟩,_,hd⟩,he⟩,_,hbc,hca⟩ := hp
  have ha' := mem_Icc.mp (hs ha)
  have hb' := mem_Icc.mp (hs hb)
  have hd' := mem_Icc.mp (hs hd)
  have ht := (hf a b c d).mp he
  have hc := (wide_shape hF (hl.trans hb'.1) (hl.trans hd'.1) hbc hca
    (lt_of_lt_of_le ht hg)).resolve_left (fun q => hx q.1)
  intro h u k
  have ea : d+k+u+h = a := by dsimp [k,h,u]; omega
  have eb : d+k+h = b := by dsimp [k,h]; omega
  have ec : d+k+u = c := by dsimp [k,u]; omega
  refine ⟨hc.2,by dsimp [h]; omega,by dsimp [u]; omega,hd'.1,?_,?_⟩
  · change d+k+u+h ≤ R
    omega
  · change |F ((d:ℝ)+k+u+h) - F ((d:ℝ)+k+h) - (F ((d:ℝ)+k+u) - F (d:ℝ))| < γ
    rw [← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add,ea,eb,ec]
    exact ht

end LogEnergy

namespace LogEnergy

variable {F : ℝ → ℝ}

lemma rectangular_cost (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t)
    {N L R m : ℕ} {S : Finset ℕ} {f : ℕ → ℝ} {γ : ℝ}
    (hg : 0 < γ) (hg' : γ ≤ 1) (hf : ∀ a b c d : ℕ, |f a - f b - (f c - f d)| < 1 ↔ |F a - F b - (F c - F d)| < γ)
    (hl : 1 ≤ L) (hr : L ≤ R) (hn : R ≤ N) (hd : N ≤ 2*L)
    (hm : (R-L)^3 ≤ m*N^2) (hs : S ⊆ Icc L R) :
    ({p ∈ {a ∈ {a ∈ (S ×ˢ S) ×ˢ (S ×ˢ S) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1} | a.2.2 ≤ a.1.1 ∧ a.1.2 ≤ a.2.1 ∧ a.2.1 ≤ a.1.1} | p.1.1 ≠ p.2.1}.card:ℝ) ≤
      ((12*(m:ℝ)+7)*((↑(R-L):ℝ)^2 + 3*(N:ℝ)^2*γ*(1+Real.log N)^3)) := by
  let T := {p ∈ {a ∈ {a ∈ (S ×ˢ S) ×ˢ (S ×ˢ S) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1} | a.2.2 ≤ a.1.1 ∧ a.1.2 ≤ a.2.1 ∧ a.2.1 ≤ a.1.1} | p.1.1 ≠ p.2.1}
  let B := Icc 1 (R-L) ×ˢ Icc 1 (R-L) ×ˢ range (12*m+7)
  let code (p : (ℕ × ℕ) × ℕ × ℕ) := (p.1.1-p.2.1,p.1.1-p.1.2,(p.1.2+p.2.1-(p.1.1+p.2.2))%(12*m+7))
  let D := 3*(N:ℝ)^2*γ*(1+Real.log N)
  have hn' : 1 ≤ N := by omega
  have logp := Real.log_nonneg (by exact_mod_cast hn' : (1:ℝ) ≤ N)
  have hd' : 0 ≤ D := by dsimp [D]; positivity
  have reach (p : (ℕ × ℕ) × ℕ × ℕ) (hp : p ∈ T) : code p ∈ B := by
    obtain ⟨_,hh,hu,hb,ha,_⟩ := to_params hF hg' hf hl hs
      (mem_filter.mp hp).1 (mem_filter.mp hp).2
    simp only [code,B,mem_product,mem_Icc,mem_range]
    exact ⟨⟨hh,by omega⟩,⟨hu,by omega⟩,Nat.mod_lt _ (by omega)⟩
  refine (count_spans T B code (fun p => p.2.2)
    (fun i => D*(i.1:ℝ)⁻¹*(i.2.1:ℝ)⁻¹) reach (fun _ _ => by positivity) ?_).trans ?_
  · intro p hp q hq heq
    obtain ⟨ap,hh,hu,hp1,hp2,hp3⟩ := to_params hF hg' hf hl hs
      (mem_filter.mp hp).1 (mem_filter.mp hp).2
    obtain ⟨aq,_,_,hq1,hq2,hq3⟩ := to_params hF hg' hf hl hs
      (mem_filter.mp hq).1 (mem_filter.mp hq).2
    simp only [code,Prod.mk.injEq] at heq
    rw [← heq.1,← heq.2.1] at hq2 hq3
    have hk := mod_unique hF hg' hl hn hd hm hp1 hp2 hp3 hq1 hq2 hq3 heq.2.2
    rw [← hk] at hq2 hq3
    refine ⟨translation_span hF hg (hl.trans hq1) (hq2.trans hn)
      (hl.trans hp1) (hp2.trans hn) hh hu hq3 hp3,?_⟩
    intro h
    apply Prod.ext <;> apply Prod.ext <;> omega
  · have hc := cost_sum (H := R-L) (M := 12*m+7) hn' (by omega) D hd'
    apply hc.trans
    push_cast
    dsimp [D]
    exact le_of_eq (by ring)

end LogEnergy

namespace LogEnergy

variable {F : ℝ → ℝ}

lemma sorting_cost (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t)
    {N : ℕ} {S : Finset ℕ} {f : ℕ → ℝ} {γ : ℝ}
    (hg' : γ ≤ 1) (hf : ∀ a b c d : ℕ, |f a - f b - (f c - f d)| < 1 ↔ |F a - F b - (F c - F d)| < γ) (hs : S ⊆ Ioc (N/2) N) :
    ({a ∈ (S ×ˢ S) ×ˢ (S ×ˢ S) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1}.card : ℝ) ≤
      8*((S.card:ℝ)^2+({p ∈ {a ∈ {a ∈ (S ×ˢ S) ×ˢ (S ×ˢ S) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1} | a.2.2 ≤ a.1.1 ∧ a.1.2 ≤ a.2.1 ∧ a.2.1 ≤ a.1.1} | p.1.1 ≠ p.2.1}.card:ℝ)) := by
  let T := {a ∈ {a ∈ (S ×ˢ S) ×ˢ (S ×ˢ S) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1} | a.2.2 ≤ a.1.1 ∧ a.1.2 ≤ a.2.1 ∧ a.2.1 ≤ a.1.1}
  have diag (p : (ℕ × ℕ) × ℕ × ℕ) (hp : p ∈ T) (he : p.1.1 = p.2.1) :
      p.1 ∈ S ×ˢ S ∧ p.1.2 = p.2.2 := by
    simp only [T,mem_filter,mem_product] at hp
    obtain ⟨⟨⟨⟨ha,hb⟩,_,hd⟩,hp⟩,_,hbc,hca⟩ := hp
    have hb' := mem_Ioc.mp (hs hb)
    have hd' := mem_Ioc.mp (hs hd)
    have h := wide_shape hF (by omega : 1 ≤ p.1.2) (by omega : 1 ≤ p.2.2)
      hbc hca (lt_of_lt_of_le ((hf _ _ _ _).mp hp) hg')
    exact ⟨mem_product.mpr ⟨ha,hb⟩,(h.resolve_right (fun w => (ne_of_lt w.1) he.symm)).2⟩
  have hc : {p ∈ T | p.1.1 = p.2.1}.card ≤ (S ×ˢ S).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      exact (diag p (mem_filter.mp hp).1 (mem_filter.mp hp).2).1
    intro p hp q hq eq
    obtain ⟨hp,ep⟩ := mem_filter.mp hp
    obtain ⟨hq,eq'⟩ := mem_filter.mp hq
    have h1 := (diag p hp ep).2
    have h2 := (diag q hq eq').2
    exact Prod.ext eq (Prod.ext (ep.symm.trans ((congrArg Prod.fst eq).trans eq'))
      (h1.symm.trans ((congrArg Prod.snd eq).trans h2)))
  have hh : T.card ≤ S.card^2 + {p ∈ T | p.1.1 ≠ p.2.1}.card := by
    rw [← card_filter_add_card_filter_not (fun p => p.1.1 = p.2.1),sq,← card_product]
    exact Nat.add_le_add_right hc _
  exact_mod_cast (arrange S f).trans (Nat.mul_le_mul_left 8 hh)

theorem wide_window (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t)
    {N H m : ℕ} {S : Finset ℕ} {f : ℕ → ℝ} {γ : ℝ}
    (hg : 0 < γ) (hg' : γ ≤ 1) (hf : ∀ a b c d : ℕ, |f a - f b - (f c - f d)| < 1 ↔ |F a - F b - (F c - F d)| < γ)
    (hn : 1 ≤ N) (hs : S ⊆ Ioc (N/2) N)
    (hw : ∀ x ∈ S, ∀ y ∈ S, x ≤ y+H) (hm : H^3 ≤ m*N^2) :
    ({a ∈ (S ×ˢ S) ×ˢ (S ×ˢ S) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1}.card : ℝ) ≤
      8*(((H:ℝ)+1)^2 + ((12*(m:ℝ)+7)*((H:ℝ)^2 + 3*(N:ℝ)^2*γ*(1+Real.log N)^3))) := by
  have logp := Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ N)
  rcases eq_empty_or_nonempty S with rfl|he
  · simp only [empty_product,filter_empty,card_empty,Nat.cast_zero]
    positivity
  let L := S.min' he
  let R := S.max' he
  have hL : L ∈ S := min'_mem S he
  have hR : R ∈ S := max'_mem S he
  have ll := mem_Ioc.mp (hs hL)
  have rr := mem_Ioc.mp (hs hR)
  have hs' : S ⊆ Icc L R :=
    fun x hx => mem_Icc.mpr ⟨min'_le _ x hx,le_max' _ x hx⟩
  have hr := (mem_Icc.mp (hs' hR)).1
  have hd : R-L ≤ H := by have := hw R hR L hL; omega
  have hS : (S.card:ℝ) ≤ (H:ℝ)+1 := by
    have hh : S.card ≤ H+1 := by
      apply (card_le_card hs').trans
      rw [Nat.card_Icc]
      omega
    exact_mod_cast hh
  have hb := rectangular_cost hF hg hg' hf (by omega : 1 ≤ L) hr rr.2
    (by omega) ((Nat.pow_le_pow_left hd 3).trans hm) hs'
  refine (sorting_cost hF hg' hf hs).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact add_le_add (by gcongr) (hb.trans (by gcongr))

end LogEnergy

namespace LogEnergy

lemma bound_window {N H : ℕ} {γ : ℝ} (hn : 1 ≤ N) (hh : 1 ≤ H) (hg : 0 < γ) :
    8*(((↑(10*H:ℕ):ℝ)+1)^2 + ((12*(64000:ℝ)+7)*((↑(10*H:ℕ):ℝ)^2 + 3*(N:ℝ)^2*γ*(1+Real.log N)^3))) ≤
      620000000*((H:ℝ)^2 + (N:ℝ)^2*(γ*(1+Real.log N)^3)) := by
  have hh' : 1 ≤ (H:ℝ) := by exact_mod_cast hh
  have hn' := Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ N)
  have hp : (10*(H:ℝ)+1)^2 ≤ (11*(H:ℝ))^2 := by gcongr; linarith
  have hq : 0 ≤ (N:ℝ)^2*(γ*(1+Real.log N)^3) := by positivity
  push_cast
  linarith only [hp,hq,sq_nonneg (H:ℝ)]

lemma wider_arith {N K : ℕ} {G : ℝ} (hk : 1 ≤ K) (hl : K^3 ≤ 8*N)
    (hp : (K:ℝ) ≤ 2*(N:ℝ)^(1/3:ℝ)) (hg : 0 ≤ G) :
    ((K:ℝ)+1)^3*(9*(620000000*(((K:ℝ)^2)^2 + (N:ℝ)^2*G))) ≤
      6000000000000*((N:ℝ)^(2+1/3:ℝ) + (N:ℝ)^3*G) := by
  have hk' : 1 ≤ (K:ℝ) := by exact_mod_cast hk
  have ht : ((K:ℝ)+1)^3 ≤ 64*N := calc
    _ ≤ (2*(K:ℝ))^3 := by gcongr; linarith
    _ = 8*(K:ℝ)^3 := by ring
    _ ≤ 8*(8*(N:ℝ)) := by gcongr; exact_mod_cast hl
    _ = _ := by ring
  have hf := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (N:ℝ)^2*G)
  linarith only [cube_arith hk hl hp,hf,show 0 ≤ (N:ℝ)^3*G by positivity]

end LogEnergy

namespace LogEnergy

lemma geometric {M N : ℕ} {γ : ℝ} (hm : 1 ≤ M) (hn : 2*M ≤ N) (hg : 0 < γ) :
    4*((M:ℝ)^(2+1/3:ℝ) + (M:ℝ)^3*(γ*(1+Real.log M)^3)) ≤ ((N:ℝ)^(2+1/3:ℝ) + (N:ℝ)^3*(γ*(1+Real.log N)^3)) := by
  have hi : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hj : (M:ℝ) ≤ N := by exact_mod_cast (by omega : M ≤ N)
  have h2 : 2*(M:ℝ) ≤ N := by exact_mod_cast hn
  have hp : (0:ℝ) < M := by linarith
  have hl := Real.log_nonneg hi
  have hl' := Real.log_le_log hp hj
  have hh : 4*(M:ℝ)^3 ≤ (N:ℝ)^3 := calc
    _ ≤ (2*(M:ℝ))^3 := by linarith [show (0:ℝ) ≤ (M:ℝ)^3 by positivity]
    _ ≤ _ := by gcongr
  rw [mul_add,← mul_assoc 4 ((M:ℝ)^3)]
  apply add_le_add (half_power hn (by norm_num : (0:ℝ) ≤ 1/3))
  exact mul_le_mul hh (by gcongr) (by positivity) (by positivity)

variable {f : ℕ → ℝ} {E : Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → ℝ}

theorem wide_cube (hE : ∀ A B C D, E A B C D =
      ({a ∈ (A ×ˢ B) ×ˢ (C ×ˢ D) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1}.card : ℝ))
    {F : ℝ → ℝ} (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t)
    {N : ℕ} {γ : ℝ} (hf : ∀ a b c d : ℕ, |f a - f b - (f c - f d)| < 1 ↔ |F a - F b - (F c - F d)| < γ)
    (hg : 0 < γ) (hg' : γ ≤ 1) (hn : 1 ≤ N) :
    let U := Ioc (N/2) N
    E U U U U ≤ 6000000000000*((N:ℝ)^(2+1/3:ℝ) + (N:ℝ)^3*(γ*(1+Real.log N)^3)) := by
  intro U
  obtain ⟨K,hk,hk1,hk2,hk3⟩ := choose_size N hn
  let H := K^2
  have hh : 1 ≤ H := one_le_pow₀ hk
  have hk' : N ≤ H*K := by simpa only [H,← pow_succ] using hk1
  let T := fun i => U ∩ Ico (i*H) (i*H+H)
  have ht (i : ℕ) : T i ⊆ U := inter_subset_left
  have wt (i : ℕ) : ∀ x ∈ (T i), ∀ y ∈ (T i), x ≤ y+H := by
    intro x hx y hy
    have hx' := mem_Ico.mp (mem_inter.mp hx).2
    have hy' := mem_Ico.mp (mem_inter.mp hy).2
    omega
  let G := γ*(1+Real.log N)^3
  have he (S : Finset ℕ) (hs : S ⊆ U) (hw : ∀ x ∈ S, ∀ y ∈ S, x ≤ y+10*H) :
      E S S S S ≤ 620000000*((H:ℝ)^2+(N:ℝ)^2*G) := by
    rw [hE]
    exact (wide_window hF hg hg' hf hn hs hw (cube_width hk2)).trans (bound_window hn hh hg)
  refine (cover_three hE (range (K+1)) T U (cover_le hk' hh)
    (b := 9*(620000000*((H:ℝ)^2+(N:ℝ)^2*G))) ?_).trans ?_
  · intro i _ j _ k _
    have hg1 : ∀ a b c d : ℕ, |f a - f b - (f c - f d)| < 1 → |F a - F b - (F c - F d)| < 1 :=
      fun _ _ _ _ hp => lt_of_lt_of_le ((hf _ _ _ _).mp hp) hg'
    exact restricted_block hE hF hg1 hh (Subset.refl _) (ht i) (ht j) (ht k)
      (wt i) (wt j) (wt k) he
  · have logp := Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ N)
    have hG : 0 ≤ G := by dsimp [G]; positivity
    simpa only [G,H,card_range,Nat.cast_add,Nat.cast_one,Nat.cast_pow] using
      wider_arith hk hk2 hk3 hG

theorem wide_dyad (hE : ∀ A B C D, E A B C D =
      ({a ∈ (A ×ˢ B) ×ˢ (C ×ˢ D) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1}.card : ℝ))
    {F : ℝ → ℝ} (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t)
    {γ : ℝ} (hf : ∀ a b c d : ℕ, |f a - f b - (f c - f d)| < 1 ↔ |F a - F b - (F c - F d)| < γ)
    (hg : 0 < γ) (hg' : γ ≤ 1) (N : ℕ) (hn : 1 ≤ N) :
    let U := Icc 1 N
    E U U U U ≤ 7200000000000000000*((N:ℝ)^(2+1/3:ℝ) + (N:ℝ)^3*(γ*(1+Real.log N)^3)) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro U
    let M := N/2
    let A := Icc 1 M
    let B := Ioc M N
    have sub : U ⊆ A ∪ B := by
      intro a ha
      simp only [U,A,B,mem_Icc,mem_Ioc,mem_union] at ha ⊢
      omega
    have hb := wide_cube hE hF hf hg hg' hn
    have ha : 4*E A A A A ≤ 7200000000000000000*((N:ℝ)^(2+1/3:ℝ) + (N:ℝ)^3*(γ*(1+Real.log N)^3)) := by
      by_cases h0 : M = 0
      · have he : A = ∅ := by simp [A,h0]
        have logp := Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ N)
        rw [he,hE]
        simp only [empty_product,filter_empty,card_empty,Nat.cast_zero,mul_zero]
        positivity
      have h1 := ih M (by dsimp [M]; omega) (by omega)
      have h2 := geometric (by omega : 1 ≤ M) (by dsimp [M]; omega : 2*M ≤ N) hg
      linarith only [h1,h2]
    refine (pay hE A B U sub).trans ?_
    linarith only [ha,hb]

end LogEnergy

namespace LogEnergy

lemma absorb {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (1+Real.log N)^3 ≤ C*(N:ℝ)^ε := by
  let δ := ε/3
  have hd : 0 < δ := by dsimp [δ]; positivity
  refine ⟨(1+δ⁻¹)^3,by positivity,?_⟩
  intro N hn
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have logp := Real.log_nonneg hn'
  have ht : 1+Real.log N ≤ (1+δ⁻¹)*(N:ℝ)^δ := by
    have hl := Real.log_le_rpow_div (x := (N:ℝ)) (by positivity) hd
    rw [div_eq_mul_inv] at hl
    linarith only [hl,Real.one_le_rpow hn' hd.le]
  refine (pow_le_pow_left₀ (by positivity) ht 3).trans ?_
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity),show δ*(↑(3:ℕ):ℝ) = ε by
    dsimp [δ]; norm_num]

lemma compare_terms {N : ℕ} {γ : ℝ} (hn : 1 ≤ N)
    (hg : 1 ≤ γ*(N:ℝ)^(2/3:ℝ)) :
    (N:ℝ)^(2+1/3:ℝ) ≤ γ*(N:ℝ)^3 := by
  have ht : (0:ℝ) < N := by exact_mod_cast hn
  calc
    _ ≤ (γ*(N:ℝ)^(2/3:ℝ))*(N:ℝ)^(2+1/3:ℝ) :=
      le_mul_of_one_le_left (by positivity) hg
    _ = γ*(N:ℝ)^3 := by
      rw [mul_assoc,← Real.rpow_add ht,show (2/3+(2+1/3):ℝ) = ↑(3:ℕ) by norm_num,
        Real.rpow_natCast]

variable {F : ℝ → ℝ}

/-- An additive error independent of the tolerance. -/
theorem additive (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t)
    {N : ℕ} {γ : ℝ} (hn : 1 ≤ N) (hg : 0 < γ) (hg' : γ ≤ 1) :
    (Nat.card {v : Fin 4 → Fin N //
    |F ((v 0).val + 1 : ℕ) - F ((v 1).val + 1 : ℕ) +
      F ((v 2).val + 1 : ℕ) - F ((v 3).val + 1 : ℕ)| < γ} : ℝ) ≤
      7200000000000000000*((N:ℝ)^(2+1/3:ℝ) + (N:ℝ)^3*(γ*(1+Real.log N)^3)) := by
  let f : ℕ → ℝ := fun i => F i/γ
  let E (A B C D : Finset ℕ) : ℝ :=
    {a ∈ (A ×ˢ B) ×ˢ (C ×ˢ D) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1}.card
  have hE : ∀ A B C D, E A B C D =
      ({a ∈ (A ×ˢ B) ×ˢ (C ×ˢ D) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1}.card : ℝ) := fun _ _ _ _ => rfl
  refine le_trans ?_ (wide_dyad hE hF (normalize hg) hg hg' N hn)
  rw [reindex (fun i : ℕ => F i) N γ,hE]
  exact Nat.cast_le.mpr (card_le_card (by_filter (fun a h => ((normalize hg) _ _ _ _).mpr h)))

/-- At and above N to the minus two thirds the requested bound
holds for every positive epsilon. -/
theorem large_tolerance (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t)
    {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N → ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
      1 ≤ γ*(N:ℝ)^(2/3:ℝ) →
      (Nat.card {v : Fin 4 → Fin N //
    |F ((v 0).val + 1 : ℕ) - F ((v 1).val + 1 : ℕ) +
      F ((v 2).val + 1 : ℕ) - F ((v 3).val + 1 : ℕ)| < γ} : ℝ) ≤ K*γ*(N:ℝ)^(3+ε) := by
  obtain ⟨C,hc,hs⟩ := absorb he
  refine ⟨7200000000000000000*(1+C),by positivity,?_⟩
  intro N hn γ hg hg' h
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hp := Real.one_le_rpow hn' he.le
  refine (additive hF hn hg hg').trans ?_
  have h1 := (compare_terms hn h).trans
    (le_mul_of_one_le_right (by positivity : 0 ≤ γ*(N:ℝ)^3) hp)
  have h2 := mul_le_mul_of_nonneg_left (hs N hn) (by positivity : 0 ≤ γ*(N:ℝ)^3)
  rw [Real.rpow_add (by linarith : (0:ℝ) < N) 3 ε,
    show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
  linarith only [h1,h2]

end LogEnergy

namespace LogEnergy

lemma box_cost {N L : ℕ} {D : ℝ} (hd : 0 ≤ D) (T : Finset (ℕ × ℕ × ℕ))
    (ht : ∀ z ∈ T, z.1 ∈ Icc 1 N ∧ 1 ≤ z.2.1 ∧ z.2.2 ∈ Icc 1 L ∧
      (z.1:ℝ)*z.2.1 ≤ D) :
    (T.card:ℝ) ≤ D*L*(1+Real.log N) := by
  have hm : Set.MapsTo Prod.fst ↑T ↑(Icc 1 N) := fun z hz => (ht z hz).1
  rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (reciprocal_sum N) (by positivity : 0 ≤ D*L))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have hi' : 0 < (i:ℝ) := by exact_mod_cast (mem_Icc.mp hi).1
  have hc : {z ∈ T | z.1 = i}.card ≤ (Icc 1 ⌊D/i⌋₊ ×ˢ Icc 1 L).card := by
    apply card_le_card_of_injOn Prod.snd
    · intro z hz
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      obtain ⟨_,ha,hb,hp⟩ := ht z hz
      rw [he,mul_comm] at hp
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨ha,Nat.le_floor ((le_div_iff₀ hi').mpr hp)⟩,hb⟩
    intro a ha b hb eq
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) eq
  rw [card_product,Nat.card_Icc,Nat.card_Icc,Nat.add_sub_cancel,Nat.add_sub_cancel] at hc
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ D/i))
    (Nat.cast_nonneg (α := ℝ) L)).trans
  exact le_of_eq (by rw [div_eq_mul_inv]; ring)

variable {F : ℝ → ℝ}

theorem small_deficit (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t)
    {N L : ℕ} (hn : 1 ≤ N) {S : Finset ℕ} (hs : S ⊆ Icc 1 N) :
    let T := {z ∈ Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N |
        let h := z.1
        let u := z.2.1
        let k := z.2.2
        h ≤ u ∧ ∃ d ∈ S, d+k+u+h ∈ S ∧
          4*(N:ℝ)*|F ((d:ℝ)+k+u+h) - F ((d:ℝ)+k+h) - (F ((d:ℝ)+k+u) - F (d:ℝ))| < 1}
    ({z ∈ T | z.2.2 ≤ L}.card:ℝ) ≤ 2*N*(L:ℝ)^2*(1+Real.log N)^2 := by
  intro T
  have hl := Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ N)
  let D := 2*(N:ℝ)*L*(1+Real.log N)
  have hd : 0 ≤ D := by dsimp [D]; positivity
  refine (box_cost (N := N) (L := L) hd _ ?_).trans ?_
  · intro z hz
    obtain ⟨ht,hk⟩ := mem_filter.mp hz
    obtain ⟨hp,_,he⟩ := mem_filter.mp ht
    simp only [mem_product,mem_Icc] at hp
    have hu := (hit_band hF (L := 1) (R := N) le_rfl le_rfl hs he).2.2.2
    have hk1 : 1 ≤ (N:ℝ)*z.2.2*(1+Real.log N) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) (by exact_mod_cast hp.2.2.1))
        (by linarith)
    refine ⟨mem_Icc.mpr hp.1,hp.2.1.1,mem_Icc.mpr ⟨hp.2.2.1,hk⟩,?_⟩
    calc
      _ ≤ 2*(N:ℝ)*z.2.2*(1+Real.log N) := by linarith only [hu,hk1]
      _ ≤ D := by dsimp [D]; gcongr
  · dsimp [D]
    exact le_of_eq (by ring)

end LogEnergy

namespace LogEnergy

/-- Keep deleting an entire small fiber of any projection. A tagged
fiber can be charged only once, even if the next deletion uses a
completely different direction. -/
lemma prune {α ι β : Type} [DecidableEq β] (T : Finset α)
    (I : Finset ι) (J : Finset β) (P : ι → α → β) (q : ℝ) (hq : 0 ≤ q)
    (hp : ∀ i ∈ I, ∀ z ∈ T, P i z ∈ J) :
    ∃ U ⊆ T, (∀ z ∈ U, ∀ i ∈ I, q < ({w ∈ U | P i w = P i z}.card:ℝ)) ∧
      (T.card:ℝ) ≤ U.card + q*I.card*J.card := by
  classical
  let cells (W : Finset α) := {x ∈ I ×ˢ J | ∃ z ∈ W, P x.1 z = x.2}
  have step (W : Finset α) (hw : W ⊆ T) :
      ∃ U ⊆ W, (∀ z ∈ U, ∀ i ∈ I, q < ({w ∈ U | P i w = P i z}.card:ℝ)) ∧
        (W.card:ℝ) ≤ U.card + q*(cells W).card := by
    induction W using Finset.strongInductionOn with
    | _ W ih =>
      by_cases h : ∀ z ∈ W, ∀ i ∈ I, q < ({w ∈ W | P i w = P i z}.card:ℝ)
      · exact ⟨W,Subset.refl _,h,le_add_of_nonneg_right (by positivity)⟩
      push Not at h
      obtain ⟨z,hz,i,hi,hq'⟩ := h
      let V := {w ∈ W | P i w ≠ P i z}
      have hv : V ⊂ W := filter_ssubset.mpr ⟨z,hz,by simp⟩
      have hc : cells V ⊂ cells W := by
        refine (ssubset_iff_of_subset ?_).mpr ⟨(i,P i z),?_,?_⟩
        · intro x hx
          obtain ⟨hx,y,hy,he⟩ := mem_filter.mp hx
          exact mem_filter.mpr ⟨hx,y,hv.1 hy,he⟩
        · exact mem_filter.mpr ⟨mem_product.mpr ⟨hi,hp i hi z (hw hz)⟩,z,hz,rfl⟩
        · intro hx
          obtain ⟨_,y,hy,he⟩ := mem_filter.mp hx
          exact (mem_filter.mp hy).2 he
      obtain ⟨U,hu,he,hu'⟩ := ih V hv (hv.1.trans hw)
      refine ⟨U,hu.trans hv.1,he,?_⟩
      have heq : ({w ∈ W | P i w = P i z}.card:ℝ) + V.card = W.card := by
        exact_mod_cast card_filter_add_card_filter_not (s := W) (fun w => P i w = P i z)
      have h1 : ((cells V).card:ℝ)+1 ≤ (cells W).card := by
        exact_mod_cast card_lt_card hc
      linarith only [heq,hq',hu',mul_le_mul_of_nonneg_left h1 hq]
  obtain ⟨U,hu,he,hu'⟩ := step T (Subset.refl _)
  refine ⟨U,hu,he,hu'.trans (add_le_add_right ?_ _)⟩
  rw [mul_assoc,← Nat.cast_mul,← card_product]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) hq

lemma centered_size (b : ℕ) : (Icc (-(b:ℤ)) b).card = 2*b+1 := by
  rw [Int.card_Icc]
  omega

lemma project {N b : ℕ} (r : ℤ × ℤ × ℤ) (z : ℕ × ℕ × ℕ)
    (hr : r ∈ Icc (-(b:ℤ)) b ×ˢ Icc (-(b:ℤ)) b ×ˢ Icc (-(b:ℤ)) b) (hz : z ∈ Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N) :
    (r.1*z.1 + r.2.1*z.2.1 + r.2.2*z.2.2) ∈ Icc (-(↑(3*b*N:ℕ):ℤ)) (↑(3*b*N:ℕ):ℤ) := by
  have h {i : ℤ} {j : ℕ} (hi : i ∈ Icc (-(b:ℤ)) b) (hj : j ∈ Icc 1 N) :
      -((b:ℤ)*N) ≤ i*j ∧ i*j ≤ (b:ℤ)*N := by
    have ht : (j:ℤ) ≤ N := by exact_mod_cast (mem_Icc.mp hj).2
    have hh : (b:ℤ)*j ≤ (b:ℤ)*N := by gcongr
    obtain ⟨lo,up⟩ := mem_Icc.mp hi
    constructor <;> linarith [mul_le_mul_of_nonneg_right lo (Int.natCast_nonneg j),
      mul_le_mul_of_nonneg_right up (Int.natCast_nonneg j)]
  simp only [mem_product] at hr hz
  rw [mem_Icc]
  push_cast
  constructor <;> linarith [h hr.1 hz.1,h hr.2.1 hz.2.1,h hr.2.2 hz.2.2]

end LogEnergy

namespace LogEnergy

lemma fees {N : ℕ} {ε : ℝ} (hn : 1 ≤ N) (he : 0 < ε) :
    let b := ⌊(N:ℝ)^(ε/16)⌋₊
    (N:ℝ)^(ε/2)*(2*(b:ℝ)+1)^6*(2*(3*(b:ℝ)*N)+1)^2 ≤
      35721*(N:ℝ)^(2+ε) := by
  intro b
  let t := (N:ℝ)^(ε/16)
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hn0 : (0:ℝ) < N := by linarith
  have ht : 1 ≤ t := Real.one_le_rpow hn' (by positivity)
  have hb : (b:ℝ) ≤ t := Nat.floor_le (by linarith)
  have hb' : 2*(b:ℝ)+1 ≤ 3*t := by linarith
  have hc : 2*(3*(b:ℝ)*N)+1 ≤ 7*t*N := by
    linarith only [mul_le_mul_of_nonneg_right hb hn0.le,
      one_le_mul_of_one_le_of_one_le ht hn']
  have hd : (N:ℝ)^(ε/2)*t^8 = (N:ℝ)^ε := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast hn0.le,← Real.rpow_add hn0]
    congr 1
    push_cast
    ring
  calc
    _ ≤ (N:ℝ)^(ε/2)*(3*t)^6*(7*t*N)^2 := by gcongr
    _ = 35721*((N:ℝ)^2)*((N:ℝ)^(ε/2)*t^8) := by ring
    _ = _ := by rw [hd,Real.rpow_add hn0 2 ε,Real.rpow_two,mul_assoc]

theorem dense_subsets {N : ℕ} {C ε : ℝ} (hn : 1 ≤ N) (he : 0 < ε)
    (T : Finset (ℕ × ℕ × ℕ)) (ht : T ⊆ Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N)
    (h : let b := ⌊(N:ℝ)^(ε/16)⌋₊
    let A := Icc (-(b:ℤ)) b ×ˢ Icc (-(b:ℤ)) b ×ˢ Icc (-(b:ℤ)) b
    let v : ℤ × ℤ × ℤ → ℕ × ℕ × ℕ → ℤ :=
      fun r z => r.1*z.1 + r.2.1*z.2.1 + r.2.2*z.2.2
    ∀ U ⊆ T, (∀ z ∈ U, ∀ r ∈ A, ∀ s ∈ A,
      (N:ℝ)^(ε/2) < ({w ∈ U | v r w = v r z ∧ v s w = v s z}.card:ℝ)) →
      (U.card:ℝ) ≤ C*(N:ℝ)^(2+ε)) :
    (T.card:ℝ) ≤ (C+35721)*(N:ℝ)^(2+ε) := by
  let b := ⌊(N:ℝ)^(ε/16)⌋₊
  let A := Icc (-(b:ℤ)) b ×ˢ Icc (-(b:ℤ)) b ×ˢ Icc (-(b:ℤ)) b
  let v : ℤ × ℤ × ℤ → ℕ × ℕ × ℕ → ℤ :=
    fun r z => r.1*z.1 + r.2.1*z.2.1 + r.2.2*z.2.2
  let J := Icc (-(↑(3*b*N:ℕ):ℤ)) (↑(3*b*N:ℕ):ℤ)
  let P := fun (rs : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) z =>
    (v rs.1 z, v rs.2 z)
  have hp : ∀ i ∈ A ×ˢ A, ∀ z ∈ T, P i z ∈ J ×ˢ J :=
    fun i hi z hz => mem_product.mpr ⟨project i.1 z (mem_product.mp hi).1 (ht hz),
      project i.2 z (mem_product.mp hi).2 (ht hz)⟩
  obtain ⟨U,hu,hp',hc⟩ := prune T (A ×ˢ A) (J ×ˢ J) P ((N:ℝ)^(ε/2)) (by positivity) hp
  have hc' : (U.card:ℝ) ≤ C*(N:ℝ)^(2+ε) := by
    apply h U hu
    intro z hz r hr s hs
    simpa only [P,Prod.mk.injEq] using hp' z hz (r,s) (mem_product.mpr ⟨hr,hs⟩)
  rw [add_mul]
  refine hc.trans (add_le_add hc' (le_trans ?_ (fees hn he)))
  simp only [A,J,card_product,centered_size]
  push_cast
  dsimp [b]
  exact le_of_eq (by ring)

end LogEnergy

namespace LogEnergy

lemma one_side {N x y : ℝ} (hn : 1 ≤ N) (hx : 0 < x) (hy : 0 < y) :
    (4*N*(Real.log x-Real.log y) < 1 → 3*N*x < (3*N+1)*y) ∧
    (3*N*x < (3*N+1)*y → N*(Real.log x-Real.log y) < 1) := by
  have hn' : 0 < N := by linarith
  have ht : 0 < 3*N := by positivity
  have hl : 0 < 3*N+1 := by positivity
  obtain ⟨ha,hb⟩ := log_bounds ht (by linarith : 3*N ≤ 3*N+1)
  constructor
  · intro h
    by_contra! he
    have h1 := Real.log_le_log (mul_pos hl hy) he
    rw [Real.log_mul hl.ne' hy.ne',Real.log_mul ht.ne' hx.ne'] at h1
    have h2 : 0 ≤ Real.log x-Real.log y := by
      linarith [Real.log_le_log ht (by linarith : 3*N ≤ 3*N+1)]
    linarith only [ha,h,mul_nonneg (sub_nonneg.mpr hn) h2,
      mul_le_mul_of_nonneg_left h1 hl.le]
  intro h
  have h1 := Real.log_lt_log (mul_pos ht hx) h
  rw [Real.log_mul hl.ne' hy.ne',Real.log_mul ht.ne' hx.ne'] at h1
  linarith only [hb,mul_lt_mul_of_pos_left h1 ht]

lemma test {N P Q : ℕ} (hn : 1 ≤ N) (hp : 1 ≤ P) (hq : 1 ≤ Q) :
    (4*(N:ℝ)*|Real.log P-Real.log Q| < 1 →
      3*N*P < (3*N+1)*Q ∧ 3*N*Q < (3*N+1)*P) ∧
    ((3*N*P < (3*N+1)*Q ∧ 3*N*Q < (3*N+1)*P) →
      |Real.log P-Real.log Q| < (N:ℝ)⁻¹) := by
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have h₁ := one_side hn' (by exact_mod_cast hp : (0:ℝ) < P) (by exact_mod_cast hq : (0:ℝ) < Q)
  have h₂ := one_side hn' (by exact_mod_cast hq : (0:ℝ) < Q) (by exact_mod_cast hp : (0:ℝ) < P)
  constructor
  · intro h
    rw [← abs_of_nonneg (by positivity : (0:ℝ) ≤ 4*N),← abs_mul,abs_lt] at h
    exact ⟨by exact_mod_cast h₁.1 h.2,by exact_mod_cast h₂.1 (by linarith only [h.1])⟩
  rintro ⟨ha,hb⟩
  rw [← one_div,lt_div_iff₀ (by linarith : (0:ℝ) < N),mul_comm,← abs_of_nonneg
    (Nat.cast_nonneg (α := ℝ) N),← abs_mul,abs_lt]
  exact ⟨by linarith only [h₂.2 (by exact_mod_cast hb)],h₁.2 (by exact_mod_cast ha)⟩

lemma product_logs {F : ℝ → ℝ} (hf : F = (fun x : ℝ => x*Real.log x))
    {d : ℕ} (hd : 1 ≤ d) (h u k : ℕ) :
    let P := (d+k+u+h)^(d+k+u+h) * d^d
    let Q := (d+k+h)^(d+k+h) * (d+k+u)^(d+k+u)
    1 ≤ P ∧ 1 ≤ Q ∧
      Real.log P - Real.log Q = F ((d:ℝ)+k+u+h) - F ((d:ℝ)+k+h) - (F ((d:ℝ)+k+u) - F (d:ℝ)) := by
  intro P Q
  have hd' : 0 < d := hd
  refine ⟨show 0 < P by dsimp [P]; positivity,show 0 < Q by dsimp [Q]; positivity,?_⟩
  rw [hf]
  dsimp [P,Q]
  rw [Nat.cast_mul,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  simp only [Nat.cast_pow,Real.log_pow,Nat.cast_add]
  ring

end LogEnergy

namespace LogEnergy

lemma far_hit {F : ℝ → ℝ} (hf : F = (fun x : ℝ => x*Real.log x))
    {h u k d N : ℕ} (hn : 1 ≤ N) (hh : 1 ≤ h)
    (hd : d ∈ Ioc (N/2) N) (ha : d+k+u+h ≤ N)
    (hk : 4*Nat.sqrt N < k) (he : 4*(N:ℝ)*|F ((d:ℝ)+k+u+h) - F ((d:ℝ)+k+h) - (F ((d:ℝ)+k+u) - F (d:ℝ))| < 1) :
    k < h ∧ N*Nat.sqrt N < h*u ∧
      let P := (d+k+u+h)^(d+k+u+h) * d^d
            let Q := (d+k+h)^(d+k+h) * (d+k+u)^(d+k+u)
            3*N*P < (3*N+1)*Q ∧ 3*N*Q < (3*N+1)*P := by
  have hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t := by rw [hf]; exact calculus
  have hd' := mem_Ioc.mp hd
  have h1 : 1 ≤ d := by omega
  have h2 : 0 < Nat.sqrt N := Nat.sqrt_pos.mpr hn
  have hb := (band hF (L := d) (R := N) (by exact_mod_cast h1) le_rfl
    (Nat.cast_nonneg h) (Nat.cast_nonneg u) (Nat.cast_nonneg k)
    (by exact_mod_cast ha) le_rfl he).1
  have hl := Real.log_nonneg (by exact_mod_cast h1 : (1:ℝ) ≤ d)
  have hm : d*k ≤ h*u+1 := by
    have hp : (d:ℝ)*k ≤ (h:ℝ)*u+1 := by
      linarith only [hb,show (0:ℝ) ≤ (d:ℝ)*k*Real.log d by positivity]
    exact_mod_cast hp
  have hu : u+2 ≤ d := by omega
  have h3 : k < h := by
    by_contra! hl'
    nlinarith [Nat.mul_le_mul_left d hl',Nat.mul_le_mul_right h hu]
  have h4 : N*Nat.sqrt N < h*u := by
    have ht := Nat.mul_lt_mul_of_pos_right (by omega : N < 2*d) h2
    have hv := Nat.mul_le_mul_left d (show 4*Nat.sqrt N+1 ≤ k from hk)
    nlinarith only [ht,hv,hm,h1,Nat.zero_le (d*Nat.sqrt N)]
  refine ⟨h3,h4,?_⟩
  obtain ⟨hp,hq,hlog⟩ := product_logs hf h1 h u k
  exact (test hn hp hq).1 (by rw [hlog]; exact he)

lemma split_far {F : ℝ → ℝ} (hf : F = (fun x : ℝ => x*Real.log x)) {N : ℕ} (hn : 1 ≤ N) :
    let B := Ioc (N/2) N
    let T := {z ∈ Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N |
        let h := z.1
        let u := z.2.1
        let k := z.2.2
        h ≤ u ∧ ∃ d ∈ B, d+k+u+h ∈ B ∧
          4*(N:ℝ)*|F ((d:ℝ)+k+u+h) - F ((d:ℝ)+k+h) - (F ((d:ℝ)+k+u) - F (d:ℝ))| < 1}
    {z ∈ T | ¬ z.2.2 ≤ 4*Nat.sqrt N} ⊆
      {z ∈ Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N |
        let h := z.1
        let u := z.2.1
        let k := z.2.2
        4*Nat.sqrt N < k ∧ k < h ∧ h ≤ u ∧ N*Nat.sqrt N < h*u ∧
          h^3 ≤ N^2 ∧ ∃ d ∈ Ioc (N/2) N, d+k+u+h ≤ N ∧
            let P := (d+k+u+h)^(d+k+u+h) * d^d
            let Q := (d+k+h)^(d+k+h) * (d+k+u)^(d+k+u)
            3*N*P < (3*N+1)*Q ∧ 3*N*Q < (3*N+1)*P} ∪
      {z ∈ Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N |
        let h := z.1
        let u := z.2.1
        let k := z.2.2
        4*Nat.sqrt N < k ∧ k < h ∧ h ≤ u ∧ N*Nat.sqrt N < h*u ∧
          N^2 < h^3 ∧ ∃ d ∈ Ioc (N/2) N, d+k+u+h ≤ N ∧
            let P := (d+k+u+h)^(d+k+u+h) * d^d
            let Q := (d+k+h)^(d+k+h) * (d+k+u)^(d+k+u)
            3*N*P < (3*N+1)*Q ∧ 3*N*Q < (3*N+1)*P} := by
  intro B T z hz
  rcases z with ⟨h,u,k⟩
  obtain ⟨hz,hk⟩ := mem_filter.mp hz
  obtain ⟨hz,hhu,d,hd,ha,he⟩ := mem_filter.mp hz
  have hh : 1 ≤ h := (mem_Icc.mp (mem_product.mp hz).1).1
  have ha' : d+k+u+h ≤ N := (mem_Ioc.mp ha).2
  have hk' : 4*Nat.sqrt N < k := lt_of_not_ge hk
  obtain ⟨h1,h2,h3⟩ := far_hit hf hn hh hd ha' hk' he
  rcases le_or_gt (h^3) (N^2) with hl|hl
  · exact mem_union_left _ (mem_filter.mpr ⟨hz,hk',h1,hhu,h2,hl,d,hd,ha',h3⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨hz,hk',h1,hhu,h2,hl,d,hd,ha',h3⟩)

end LogEnergy

namespace LogEnergy

lemma lift_integer_test {F : ℝ → ℝ} (hf : F = (fun x : ℝ => x*Real.log x))
    (J : ℕ → ℕ → Prop) [DecidableRel J] {N : ℕ} (hn : 1 ≤ N) :
    let T := {z ∈ Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N |
        let h := z.1
        let u := z.2.1
        let k := z.2.2
        4*Nat.sqrt N < k ∧ k < h ∧ h ≤ u ∧ N*Nat.sqrt N < h*u ∧
          J h N ∧ ∃ d ∈ Ioc (N/2) N, d+k+u+h ≤ N ∧
            let P := (d+k+u+h)^(d+k+u+h) * d^d
            let Q := (d+k+h)^(d+k+h) * (d+k+u)^(d+k+u)
            3*N*P < (3*N+1)*Q ∧ 3*N*Q < (3*N+1)*P}
    T.card ≤ Nat.card {v : Fin 4 → Fin N //
    |F ((v 0).val + 1 : ℕ) - F ((v 1).val + 1 : ℕ) +
      F ((v 2).val + 1 : ℕ) - F ((v 3).val + 1 : ℕ)| < (N:ℝ)⁻¹} := by
  intro T
  rw [reindex (fun i : ℕ => F i)]
  apply card_le_card_of_surjOn (fun p => (p.1.1-p.2.1, p.1.1-p.1.2, p.1.2+p.2.1-(p.1.1+p.2.2)))
  rintro ⟨h,u,k⟩ hz
  obtain ⟨_,_,_,_,_,_,d,hd,ha,hp⟩ := mem_filter.mp hz
  have hd' := mem_Ioc.mp hd
  change d+k+u+h ≤ N at ha
  have h1 : 1 ≤ d := by omega
  obtain ⟨hp',hq',hlog⟩ := product_logs hf h1 h u k
  have he := (test hn hp' hq').2 hp
  rw [hlog] at he
  refine ⟨((d+k+u+h,d+k+h),d+k+u,d),mem_filter.mpr ⟨?_,?_⟩,?_⟩
  · simp only [mem_product,mem_Icc]
    omega
  · push_cast
    exact he
  · simp only [Prod.mk.injEq]
    omega

/-- Necessity of either arithmetic estimate. The integer test is
sandwiched between tolerances used in the two directions. -/
theorem necessary {F : ℝ → ℝ} (hf : F = (fun x : ℝ => x*Real.log x))
    (J : ℕ → ℕ → Prop) [DecidableRel J] (hs : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, 1 ≤ N → ∀ γ : ℝ, (N:ℝ)⁻¹ ≤ γ → γ ≤ 1 →
      (Nat.card {v : Fin 4 → Fin N //
    |F ((v 0).val + 1 : ℕ) - F ((v 1).val + 1 : ℕ) +
      F ((v 2).val + 1 : ℕ) - F ((v 3).val + 1 : ℕ)| < γ} : ℝ) ≤ C*γ*(N:ℝ)^(3+ε)) :
    ∀ ε : ℝ, 0 < ε → ε < 1/3 → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    let T := {z ∈ Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N |
        let h := z.1
        let u := z.2.1
        let k := z.2.2
        4*Nat.sqrt N < k ∧ k < h ∧ h ≤ u ∧ N*Nat.sqrt N < h*u ∧
          J h N ∧ ∃ d ∈ Ioc (N/2) N, d+k+u+h ≤ N ∧
            let P := (d+k+u+h)^(d+k+u+h) * d^d
            let Q := (d+k+h)^(d+k+h) * (d+k+u)^(d+k+u)
            3*N*P < (3*N+1)*Q ∧ 3*N*Q < (3*N+1)*P}
    let b := ⌊(N:ℝ)^(ε/16)⌋₊
    let A := Icc (-(b:ℤ)) b ×ˢ Icc (-(b:ℤ)) b ×ˢ Icc (-(b:ℤ)) b
    let v : ℤ × ℤ × ℤ → ℕ × ℕ × ℕ → ℤ :=
      fun r z => r.1*z.1 + r.2.1*z.2.1 + r.2.2*z.2.2
    ∀ U ⊆ T, (∀ z ∈ U, ∀ r ∈ A, ∀ s ∈ A,
      (N:ℝ)^(ε/2) < ({w ∈ U | v r w = v r z ∧ v s w = v s z}.card:ℝ)) →
      (U.card:ℝ) ≤ C*(N:ℝ)^(2+ε) := by
  intro ε he _
  obtain ⟨C,hc,hb⟩ := hs ε he
  refine ⟨C,hc,?_⟩
  intro N hn T b A v U hu _
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hn0 : (0:ℝ) < N := by linarith
  have hi : (N:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn'
  refine (Nat.cast_le.mpr ((card_le_card hu).trans (lift_integer_test hf J hn))).trans
    ((hb N hn _ le_rfl hi).trans ?_)
  rw [show 3+ε = (2+ε)+1 by ring,Real.rpow_add hn0 (2+ε) 1,Real.rpow_one]
  exact le_of_eq (by field_simp)

end LogEnergy

namespace LogEnergy

lemma remove_sparse (J : ℕ → ℕ → Prop) [DecidableRel J]
    (h : ∀ ε : ℝ, 0 < ε → ε < 1/3 → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    let T := {z ∈ Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N |
        let h := z.1
        let u := z.2.1
        let k := z.2.2
        4*Nat.sqrt N < k ∧ k < h ∧ h ≤ u ∧ N*Nat.sqrt N < h*u ∧
          J h N ∧ ∃ d ∈ Ioc (N/2) N, d+k+u+h ≤ N ∧
            let P := (d+k+u+h)^(d+k+u+h) * d^d
            let Q := (d+k+h)^(d+k+h) * (d+k+u)^(d+k+u)
            3*N*P < (3*N+1)*Q ∧ 3*N*Q < (3*N+1)*P}
    let b := ⌊(N:ℝ)^(ε/16)⌋₊
    let A := Icc (-(b:ℤ)) b ×ˢ Icc (-(b:ℤ)) b ×ˢ Icc (-(b:ℤ)) b
    let v : ℤ × ℤ × ℤ → ℕ × ℕ × ℕ → ℤ :=
      fun r z => r.1*z.1 + r.2.1*z.2.1 + r.2.2*z.2.2
    ∀ U ⊆ T, (∀ z ∈ U, ∀ r ∈ A, ∀ s ∈ A,
      (N:ℝ)^(ε/2) < ({w ∈ U | v r w = v r z ∧ v s w = v s z}.card:ℝ)) →
      (U.card:ℝ) ≤ C*(N:ℝ)^(2+ε))
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1/3) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ({z ∈ Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N |
        let h := z.1
        let u := z.2.1
        let k := z.2.2
        4*Nat.sqrt N < k ∧ k < h ∧ h ≤ u ∧ N*Nat.sqrt N < h*u ∧
          J h N ∧ ∃ d ∈ Ioc (N/2) N, d+k+u+h ≤ N ∧
            let P := (d+k+u+h)^(d+k+u+h) * d^d
            let Q := (d+k+h)^(d+k+h) * (d+k+u)^(d+k+u)
            3*N*P < (3*N+1)*Q ∧ 3*N*Q < (3*N+1)*P}.card:ℝ) ≤ C*(N:ℝ)^(2+ε) := by
  obtain ⟨C,hc,h⟩ := h ε he he'
  refine ⟨C+35721,by positivity,?_⟩
  intro N hn
  exact dense_subsets hn he _ (filter_subset _ _) (h N hn)

lemma small_pay {F : ℝ → ℝ} (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t)
    {ε C : ℝ} {N : ℕ} (hn : 1 ≤ N) (ha : (1+Real.log N)^3 ≤ C*(N:ℝ)^ε) :
    let B := Ioc (N/2) N
    let T := {z ∈ Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N |
        let h := z.1
        let u := z.2.1
        let k := z.2.2
        h ≤ u ∧ ∃ d ∈ B, d+k+u+h ∈ B ∧
          4*(N:ℝ)*|F ((d:ℝ)+k+u+h) - F ((d:ℝ)+k+h) - (F ((d:ℝ)+k+u) - F (d:ℝ))| < 1}
    ({z ∈ T | z.2.2 ≤ 4*Nat.sqrt N}.card:ℝ) ≤
      32*C*(N:ℝ)^(2+ε) := by
  intro B T
  have hs : B ⊆ Icc 1 N := by
    intro x hx
    obtain ⟨hx,hy⟩ := mem_Ioc.mp hx
    exact mem_Icc.mpr ⟨by omega,hy⟩
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have hl := Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ N)
  have hr : (Nat.sqrt N:ℝ)^2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
  refine (small_deficit (L := 4*Nat.sqrt N) hF hn hs).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_pow,Real.rpow_add hp,Real.rpow_two]
  calc
    _ ≤ 2*(N:ℝ)*(4^2*(N:ℝ))*(1+Real.log N)^3 := by gcongr <;> linarith
    _ ≤ 2*(N:ℝ)*(4^2*(N:ℝ))*(C*(N:ℝ)^ε) := by gcongr
    _ = _ := by ring

lemma triples_pay {F : ℝ → ℝ} (hf : F = (fun x : ℝ => x*Real.log x))
    {ε C K M : ℝ} (h1 : ∀ N : ℕ, 1 ≤ N →
      ({z ∈ Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N |
        let h := z.1
        let u := z.2.1
        let k := z.2.2
        4*Nat.sqrt N < k ∧ k < h ∧ h ≤ u ∧ N*Nat.sqrt N < h*u ∧
          h^3 ≤ N^2 ∧ ∃ d ∈ Ioc (N/2) N, d+k+u+h ≤ N ∧
            let P := (d+k+u+h)^(d+k+u+h) * d^d
            let Q := (d+k+h)^(d+k+h) * (d+k+u)^(d+k+u)
            3*N*P < (3*N+1)*Q ∧ 3*N*Q < (3*N+1)*P}.card:ℝ) ≤ K*(N:ℝ)^(2+ε))
    (h2 : ∀ N : ℕ, 1 ≤ N →
      ({z ∈ Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N |
        let h := z.1
        let u := z.2.1
        let k := z.2.2
        4*Nat.sqrt N < k ∧ k < h ∧ h ≤ u ∧ N*Nat.sqrt N < h*u ∧
          N^2 < h^3 ∧ ∃ d ∈ Ioc (N/2) N, d+k+u+h ≤ N ∧
            let P := (d+k+u+h)^(d+k+u+h) * d^d
            let Q := (d+k+h)^(d+k+h) * (d+k+u)^(d+k+u)
            3*N*P < (3*N+1)*Q ∧ 3*N*Q < (3*N+1)*P}.card:ℝ) ≤ M*(N:ℝ)^(2+ε)) {N : ℕ} (hn : 1 ≤ N)
    (ha : (1+Real.log N)^3 ≤ C*(N:ℝ)^ε) :
    let B := Ioc (N/2) N
    let T := {z ∈ Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N |
        let h := z.1
        let u := z.2.1
        let k := z.2.2
        h ≤ u ∧ ∃ d ∈ B, d+k+u+h ∈ B ∧
          4*(N:ℝ)*|F ((d:ℝ)+k+u+h) - F ((d:ℝ)+k+h) - (F ((d:ℝ)+k+u) - F (d:ℝ))| < 1}
    (T.card:ℝ) ≤ (32*C+K+M)*(N:ℝ)^(2+ε) := by
  intro B T
  have hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t := by rw [hf]; exact calculus
  have hs := (card_le_card (split_far hf hn)).trans (card_union_le _ _)
  have hh := (Nat.cast_le (α := ℝ)).mpr hs
  rw [Nat.cast_add] at hh
  rw [← card_filter_add_card_filter_not (fun z => z.2.2 ≤ 4*Nat.sqrt N),Nat.cast_add]
  have hsmall := small_pay hF hn ha
  have hu := hh.trans (add_le_add (h1 N hn) (h2 N hn))
  rw [show (32*C+K+M)*(N:ℝ)^(2+ε) =
    32*C*(N:ℝ)^(2+ε)+(K*(N:ℝ)^(2+ε)+M*(N:ℝ)^(2+ε)) by ring]
  exact add_le_add hsmall hu

lemma endpoint {F : ℝ → ℝ} (hf : F = (fun x : ℝ => x*Real.log x))
    {ε C K M : ℝ} (he : 0 < ε)
    (h1 : ∀ N : ℕ, 1 ≤ N →
      ({z ∈ Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N |
        let h := z.1
        let u := z.2.1
        let k := z.2.2
        4*Nat.sqrt N < k ∧ k < h ∧ h ≤ u ∧ N*Nat.sqrt N < h*u ∧
          h^3 ≤ N^2 ∧ ∃ d ∈ Ioc (N/2) N, d+k+u+h ≤ N ∧
            let P := (d+k+u+h)^(d+k+u+h) * d^d
            let Q := (d+k+h)^(d+k+h) * (d+k+u)^(d+k+u)
            3*N*P < (3*N+1)*Q ∧ 3*N*Q < (3*N+1)*P}.card:ℝ) ≤ K*(N:ℝ)^(2+ε))
    (h2 : ∀ N : ℕ, 1 ≤ N →
      ({z ∈ Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N |
        let h := z.1
        let u := z.2.1
        let k := z.2.2
        4*Nat.sqrt N < k ∧ k < h ∧ h ≤ u ∧ N*Nat.sqrt N < h*u ∧
          N^2 < h^3 ∧ ∃ d ∈ Ioc (N/2) N, d+k+u+h ≤ N ∧
            let P := (d+k+u+h)^(d+k+u+h) * d^d
            let Q := (d+k+h)^(d+k+h) * (d+k+u)^(d+k+u)
            3*N*P < (3*N+1)*Q ∧ 3*N*Q < (3*N+1)*P}.card:ℝ) ≤ M*(N:ℝ)^(2+ε)) {N : ℕ} (hn : 1 ≤ N)
    (ha : (1+Real.log N)^3 ≤ C*(N:ℝ)^ε) :
    let B := Ioc (N/2) N
    let f : ℕ → ℝ := fun i => 4*(N:ℝ)*F i
    ({a ∈ (B ×ˢ B) ×ˢ (B ×ˢ B) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1}.card : ℝ) ≤
      8*(1+(32*C+K+M))*(N:ℝ)^(2+ε) := by
  intro B f
  have hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t := by rw [hf]; exact calculus
  have hs : B ⊆ Icc 1 N := by
    intro x hx
    obtain ⟨hx,hy⟩ := mem_Ioc.mp hx
    exact mem_Icc.mpr ⟨by omega,hy⟩
  have hb : B.card ≤ N := by dsimp [B]; rw [Nat.card_Ioc]; omega
  have hb' : (B.card:ℝ)^2 ≤ (N:ℝ)^(2+ε) := by
    refine le_trans (by gcongr : (B.card:ℝ)^2 ≤ (N:ℝ)^2) ?_
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  refine (Nat.cast_le.mpr (triples hF hs)).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_pow,
    show 8*(1+(32*C+K+M))*(N:ℝ)^(2+ε) =
      8*((N:ℝ)^(2+ε)+(32*C+K+M)*(N:ℝ)^(2+ε)) by ring]
  exact mul_le_mul_of_nonneg_left (add_le_add hb' (triples_pay hf h1 h2 hn ha)) (by norm_num)

end LogEnergy

open LogEnergy

/-- Short outer gap. Bound subsets of the finite arithmetic set in
which every point has many companions in every specified fiber. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1/3 → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    let T := {z ∈ Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N |
        let h := z.1
        let u := z.2.1
        let k := z.2.2
        4*Nat.sqrt N < k ∧ k < h ∧ h ≤ u ∧ N*Nat.sqrt N < h*u ∧
          h^3 ≤ N^2 ∧ ∃ d ∈ Ioc (N/2) N, d+k+u+h ≤ N ∧
            let P := (d+k+u+h)^(d+k+u+h) * d^d
            let Q := (d+k+h)^(d+k+h) * (d+k+u)^(d+k+u)
            3*N*P < (3*N+1)*Q ∧ 3*N*Q < (3*N+1)*P}
    let b := ⌊(N:ℝ)^(ε/16)⌋₊
    let A := Icc (-(b:ℤ)) b ×ˢ Icc (-(b:ℤ)) b ×ˢ Icc (-(b:ℤ)) b
    let v : ℤ × ℤ × ℤ → ℕ × ℕ × ℕ → ℤ :=
      fun r z => r.1*z.1 + r.2.1*z.2.1 + r.2.2*z.2.2
    ∀ U ⊆ T, (∀ z ∈ U, ∀ r ∈ A, ∀ s ∈ A,
      (N:ℝ)^(ε/2) < ({w ∈ U | v r w = v r z ∧ v s w = v s z}.card:ℝ)) →
      (U.card:ℝ) ≤ C*(N:ℝ)^(2+ε)

/-- Both outer gaps exceed the critical window width. The same
incidence condition now concerns two long increments. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1/3 → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    let T := {z ∈ Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N |
        let h := z.1
        let u := z.2.1
        let k := z.2.2
        4*Nat.sqrt N < k ∧ k < h ∧ h ≤ u ∧ N*Nat.sqrt N < h*u ∧
          N^2 < h^3 ∧ ∃ d ∈ Ioc (N/2) N, d+k+u+h ≤ N ∧
            let P := (d+k+u+h)^(d+k+u+h) * d^d
            let Q := (d+k+h)^(d+k+h) * (d+k+u)^(d+k+u)
            3*N*P < (3*N+1)*Q ∧ 3*N*Q < (3*N+1)*P}
    let b := ⌊(N:ℝ)^(ε/16)⌋₊
    let A := Icc (-(b:ℤ)) b ×ˢ Icc (-(b:ℤ)) b ×ˢ Icc (-(b:ℤ)) b
    let v : ℤ × ℤ × ℤ → ℕ × ℕ × ℕ → ℤ :=
      fun r z => r.1*z.1 + r.2.1*z.2.1 + r.2.2*z.2.2
    ∀ U ⊆ T, (∀ z ∈ U, ∀ r ∈ A, ∀ s ∈ A,
      (N:ℝ)^(ε/2) < ({w ∈ U | v r w = v r z ∧ v s w = v s z}.card:ℝ)) →
      (U.card:ℝ) ≤ C*(N:ℝ)^(2+ε)

theorem arithmetic_iff : (type_of% @OMA.S_mo_365845.main) ↔ H1 ∧ H2 := by
  let F := (fun x : ℝ => x*Real.log x)
  have hf : F = (fun x : ℝ => x*Real.log x) := rfl
  have hF : ∀ t : ℝ, 0 < t → HasDerivAt F (1+Real.log t) t := calculus
  change (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, 1 ≤ N → ∀ γ : ℝ, (N:ℝ)⁻¹ ≤ γ → γ ≤ 1 →
      (Nat.card {v : Fin 4 → Fin N //
    |F ((v 0).val + 1 : ℕ) - F ((v 1).val + 1 : ℕ) +
      F ((v 2).val + 1 : ℕ) - F ((v 3).val + 1 : ℕ)| < γ} : ℝ) ≤ C*γ*(N:ℝ)^(3+ε)) ↔ H1 ∧ H2
  constructor
  · intro h
    exact ⟨necessary hf (fun a b => a^3 ≤ b^2) h,
      necessary hf (fun a b => b^2 < a^3) h⟩
  rintro ⟨h1,h2⟩ ε he
  by_cases he' : 1/3 ≤ ε
  · exact unconditional hF he'
  obtain ⟨K,hk,hk'⟩ := remove_sparse (fun a b => a^3 ≤ b^2) h1 he (lt_of_not_ge he')
  obtain ⟨M,hm,hm'⟩ := remove_sparse (fun a b => b^2 < a^3) h2 he (lt_of_not_ge he')
  obtain ⟨C,hc,hc'⟩ := absorb he
  let E (N : ℕ) (A B C D : Finset ℕ) : ℝ :=
    let f : ℕ → ℝ := fun i => 4*(N:ℝ)*F i
    {a ∈ (A ×ˢ B) ×ˢ (C ×ˢ D) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1}.card
  have hE : ∀ N : ℕ, let f : ℕ → ℝ := fun i => 4*(N:ℝ)*F i
      ∀ A B C D, E N A B C D =
      ({a ∈ (A ×ˢ B) ×ˢ (C ×ˢ D) | |f a.1.1 - f a.1.2 - (f a.2.1 - f a.2.2)| < 1}.card : ℝ) := fun _ _ _ _ _ => rfl
  apply to_full (F := fun i : ℕ => F i) (E := E) hE
    (by positivity : 0 < 8*(1+(32*C+K+M))) he.le
  intro N hn
  exact endpoint hf he hk' hm' hn (hc' N hn)

theorem main : H1 → H2 → type_of% @OMA.S_mo_365845.main := by
  intro h1 h2
  exact arithmetic_iff.mpr ⟨h1,h2⟩

end OMA.R_mo_365845_R1
