import OMAStatements.S_binary_skew_symmetric_broadcast_channel_capacity

-- Reduction binary-skew-symmetric-broadcast-channel-capacity.R1 of Capacity region of the binary skew-symmetric broadcast channel
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_binary_skew_symmetric_broadcast_channel_capacity_R1

open scoped BigOperators Classical
open Finset Filter Topology Real
open OMA.S_binary_skew_symmetric_broadcast_channel_capacity
  (bssc IsBCAchievable bcCapacityRegion martonInnerBound)

/-!
We pass through finite rectangular arrays of binary words. Pick the row and
column uniformly and independently. For an entry x and a uniform word r the
outputs are x ⊓ r and x ⊔ r. P and Q below are the row and column conditional
output laws. The entropy difference I is in nats throughout the finite
calculations. The factor log 2 converts operational rates from bits.

The two directions use the same variational identity (finite_law). A score
has mean exponential at most one over labels for each fixed observation.
Its expected value can approach the information arbitrarily closely,
even for laws with zeros. Independent repetition and selection of codebooks
turn strict score margins into reliable codes of every sufficiently large
length. Conversely, smoothing hard decisions produces scores. In this
direction one extra coordinate suffices to make all entries distinct.
-/

/-- A finite extremal inequality. At each length the number of entries is
at most 2^n. The two sides of the scalar sandwich are tested on [0,1]. -/
def H1 : Prop :=
  ∀ u v a b c d C : ℝ, 0 ≤ u → 0 ≤ v → u + v = 1 →
    0 ≤ a → a ≤ u → 0 ≤ b → b ≤ v → a + b = max u v →
    (let J := fun t : ℝ => Real.binEntropy (t / 2) - t * log 2
      ∀ t ∈ Set.Icc (0:ℝ) 1,
        max (u * J t) (v * J (1 - t)) ≤ a * J t + b * J (1 - t) + c + d * t ∧
        a * J t + b * J (1 - t) + c + d * t ≤ C) →
    ∀ n m l : ℕ, 0 < n → 0 < m → 0 < l →
    ∀ x : Fin m → Fin l → Fin n → Fin 2, Function.Injective (Function.uncurry x) →
      let P := fun (i : Fin m) y =>
        𝔼 j, 𝔼 r : (Fin n → Fin 2), if x i j ⊓ r = y then (1:ℝ) else 0
      let Q := fun (j : Fin l) z =>
        𝔼 i, 𝔼 r : (Fin n → Fin 2), if x i j ⊔ r = z then (1:ℝ) else 0
      let I := fun {k : ℕ} (p : Fin k → (Fin n → Fin 2) → ℝ) =>
        ∑ y, (negMulLog (𝔼 i, p i y) - 𝔼 i, negMulLog (p i y))
      u * I P + v * I Q ≤ n * C

/-- One-letter separation. J(t) is the first marginal information at input
bias t. The weights a and b split the common term. A route to separation
is to take the convex set of moments of randomized time division, then
majorize the residual private reward by an affine function of the bias.
For the underlying binary-input construction see Gohari, Nair and
Anantharam, Improved cardinality bounds on the auxiliary random variables
in Marton's inner bound (ISIT 2013). -/
def H2 : Prop :=
  ∀ p : ℝ × ℝ, 0 ≤ p.1 → 0 ≤ p.2 → p ∉ martonInnerBound bssc →
    ∃ u v a b c d C : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v = 1 ∧
    0 ≤ a ∧ a ≤ u ∧ 0 ≤ b ∧ b ≤ v ∧ a + b = max u v ∧
    C < (u * p.1 + v * p.2) * log 2 ∧
    (let J := fun t : ℝ => Real.binEntropy (t / 2) - t * log 2
      ∀ t ∈ Set.Icc (0:ℝ) 1,
        max (u * J t) (v * J (1 - t)) ≤ a * J t + b * J (1 - t) + c + d * t ∧
        a * J t + b * J (1 - t) + c + d * t ≤ C)

/-- A finite witness for each requested precision. Rows and columns may
repeat. Strict positivity on the axes can be obtained by appending a
separate private use for each receiver to sufficiently many copies. -/
def H3 : Prop :=
  ∀ p ∈ martonInnerBound bssc, ∀ δ : ℝ, 0 < δ →
    ∃ n m l : ℕ, 0 < n ∧ 0 < m ∧ 0 < l ∧
    ∃ x : Fin m → Fin l → Fin n → Fin 2,
      let P := fun (i : Fin m) y =>
        𝔼 j, 𝔼 r : (Fin n → Fin 2), if x i j ⊓ r = y then (1:ℝ) else 0
      let Q := fun (j : Fin l) z =>
        𝔼 i, 𝔼 r : (Fin n → Fin 2), if x i j ⊔ r = z then (1:ℝ) else 0
      let I := fun {k : ℕ} (p : Fin k → (Fin n → Fin 2) → ℝ) =>
        ∑ y, (negMulLog (𝔼 i, p i y) - 𝔼 i, negMulLog (p i y))
      n * max 0 (p.1 - δ) * log 2 < I P ∧ n * max 0 (p.2 - δ) * log 2 < I Q

-- The unused uniform bit can be recovered from the pair of outputs.
lemma mask_bit (x : Fin 2) (y : Fin 2 × Fin 2) :
    bssc x y = if (min x (if x = 0 then y.2 else y.1),
                    max x (if x = 0 then y.2 else y.1)) = y then (1:ℝ) / 2 else 0 := by
  rcases y with ⟨a,b⟩
  fin_cases x <;> fin_cases a <;> fin_cases b <;> norm_num [bssc, min_def, max_def, Fin.reduceFinMk]

lemma mask_inv (x r : Fin 2) :
    (if x = 0 then max x r else min x r) = r := by
  fin_cases x <;> fin_cases r <;> decide

lemma mask_sum {n : ℕ} (x : Fin n → Fin 2)
    (E : (Fin n → Fin 2 × Fin 2) → Prop) [DecidablePred E] :
    (∑ y, if E y then ∏ i, bssc (x i) (y i) else 0) =
    (∑ r : Fin n → Fin 2,
      if E (fun i => (min (x i) (r i), max (x i) (r i))) then (1:ℝ) else 0) / 2 ^ n := by
  let f : (Fin n → Fin 2) → Fin n → Fin 2 × Fin 2 :=
    fun r i => (min (x i) (r i), max (x i) (r i))
  let g : (Fin n → Fin 2 × Fin 2) → Fin n → Fin 2 :=
    fun y i => if x i = 0 then (y i).2 else (y i).1
  have hinv : Function.LeftInverse g f := fun r => funext fun i => mask_inv (x i) (r i)
  rw [Finset.sum_div]
  symm
  apply Fintype.sum_of_injective f hinv.injective
  · intro y hy
    have h : ∃ i, f (g y) i ≠ y i := by
      by_contra! h
      exact hy ⟨g y, funext h⟩
    obtain ⟨i,hi⟩ := h
    have hz : bssc (x i) (y i) = 0 := (mask_bit _ _).trans (if_neg hi)
    rw [Finset.prod_eq_zero (mem_univ i) hz, ite_self]
  · intro r
    have hp : ∀ i, bssc (x i) (f r i) = 1/2 := fun i =>
      (mask_bit _ _).trans (if_pos (show f (g (f r)) i = f r i by rw [hinv r]))
    change (if E (f r) then (1:ℝ) else 0) / 2 ^ n = _
    simp only [hp, prod_const, card_univ, Fintype.card_fin, div_pow, one_pow]
    split <;> simp

-- A uniform function supplies independent labels at distinct arguments.
lemma avg_prod {A B : Type} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    (𝔼 p, f p) = 𝔼 a, 𝔼 b, f (a,b) := by
  simp only [expect_eq_sum_div_card, card_univ, Fintype.card_prod, Nat.cast_mul,
    Fintype.sum_prod_type, ← Finset.sum_div]
  rw [div_div, mul_comm]

lemma avg_coord {I A : Type} [Fintype I] [Fintype A] [Nonempty A] [DecidableEq I]
    (i : I) (h : A → ℝ) :
    (𝔼 f : I → A, h (f i)) = 𝔼 a, h a := by
  let e := Equiv.piSplitAt i (fun _ => A)
  rw [Fintype.expect_equiv e (fun f => h (f i)) (fun p => h p.1) (fun _ => rfl), avg_prod]
  simp only [Fintype.expect_const]

lemma avg_pair {I A : Type} [Fintype I] [Fintype A] [Nonempty A] [DecidableEq I]
    (i j : I) (hne : j ≠ i) (h : A → A → ℝ) :
    (𝔼 f : I → A, h (f i) (f j)) = 𝔼 a, 𝔼 b, h a b := by
  let e := Equiv.piSplitAt i (fun _ => A)
  rw [Fintype.expect_equiv e (fun f => h (f i) (f j)) (fun p => h p.1 (p.2 ⟨j,hne⟩)) (fun _ => rfl), avg_prod]
  exact expect_congr rfl fun a _ => avg_coord _ (h a)

lemma avg_min {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ) :
    ∃ i, f i ≤ 𝔼 j, f j := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image univ f univ_nonempty
  refine ⟨i, ?_⟩
  exact (Fintype.expect_const (ι := I) (f i)).symm.le.trans (expect_le_expect hi)

/-- Maximum-score decoding. Charge errors below threshold to an exponential
moment and errors above threshold to the sum over competing labels. -/
lemma pack_one {I A Y : Type} [Fintype I] [Fintype A] [Nonempty I] [Nonempty A]
    [DecidableEq I] (L : A → Y → ℝ) (hL : ∀ y, (𝔼 a, exp (L a y)) ≤ 1)
    (T s : ℝ) (hs : 0 ≤ s) :
    ∃ d : (I → A) → Y → I, ∀ (i : I) (W : A → Y),
      (𝔼 f : I → A, if d f (W (f i)) ≠ i then (1:ℝ) else 0) ≤
      (𝔼 a, exp (s * (T - L a (W a)))) + Fintype.card I * exp (-T) := by
  have hmax (f : I → A) (y : Y) : ∃ k, ∀ j, L (f j) y ≤ L (f k) y := by
    obtain ⟨k,_,h⟩ := exists_max_image univ (fun j => L (f j) y) univ_nonempty
    exact ⟨k,fun j => h j (mem_univ _)⟩
  choose d hd using hmax
  refine ⟨d, fun i W => ?_⟩
  let C (f : I → A) (j : I) := if j = i then (0 : ℝ) else exp (L (f j) (W (f i))) * exp (-T)
  have hc (f : I → A) (j : I) : 0 ≤ C f j := by unfold C; split <;> positivity
  have bound (f : I → A) :
      (if d f (W (f i)) ≠ i then (1:ℝ) else 0) ≤
      exp (s * (T - L (f i) (W (f i)))) + ∑ j, C f j := by
    have hn := sum_nonneg (s := univ) (fun j _ => hc f j)
    split
    next h =>
      rcases le_total (L (f i) (W (f i))) T with hl | hl
      · exact le_add_of_le_of_nonneg (Real.one_le_exp (mul_nonneg hs (sub_nonneg.mpr hl))) hn
      · apply le_add_of_nonneg_of_le (exp_pos _).le
        refine le_trans ?_ (single_le_sum (fun j _ => hc f j) (mem_univ (d f (W (f i)))))
        simp only [C, if_neg h, ← Real.exp_add]
        exact Real.one_le_exp (by linarith [hd f (W (f i)) i])
    exact add_nonneg (exp_pos _).le hn
  refine (expect_le_expect (s := univ) (fun f _ => bound f)).trans ?_
  rw [expect_add_distrib, expect_sum_comm, avg_coord i (fun a => exp (s * (T - L a (W a))))]
  apply add_le_add le_rfl
  have hC : ∀ j ∈ (univ : Finset I), (𝔼 f, C f j) ≤ exp (-T) := by
    intro j _
    by_cases hj : j = i
    · simp only [C, if_pos hj, Fintype.expect_const]
      exact (exp_pos _).le
    simp only [C, if_neg hj, ← expect_mul]
    rw [avg_pair i j hj (fun a b => exp (L b (W a)))]
    exact mul_le_of_le_one_left (exp_pos _).le (expect_le univ_nonempty (fun a _ => hL (W a)))
  simpa using sum_le_card_nsmul univ (fun j => 𝔼 f, C f j) (exp (-T)) hC

-- Average over the other receiver's codebook and over the channel noise.
lemma avg_roll {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (f : A → B → C → ℝ) :
    (𝔼 a, 𝔼 b, 𝔼 c, f a b c) = 𝔼 b, 𝔼 c, 𝔼 a, f a b c := by
  rw [expect_comm]
  exact expect_congr rfl fun _ _ => expect_comm _ _ _

lemma pack_side {I J A B R Y : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype B]
    [Fintype R] [Nonempty I] [Nonempty A] [Nonempty B] [Nonempty R]
    [DecidableEq I] [DecidableEq J]
    (L : A → Y → ℝ) (hL : ∀ y, (𝔼 a, exp (L a y)) ≤ 1)
    (T s : ℝ) (hs : 0 ≤ s) (W : A → B → R → Y) :
    ∃ d : (I → A) → Y → I, ∀ (i : I) (j : J),
      (𝔼 f : I → A, 𝔼 g : J → B, 𝔼 r : R,
        if d f (W (f i) (g j) r) ≠ i then (1:ℝ) else 0) ≤
      (𝔼 a, 𝔼 b, 𝔼 r, exp (s * (T - L a (W a b r)))) + Fintype.card I * exp (-T) := by
  obtain ⟨d,hd⟩ := pack_one (I := I) L hL T s hs
  refine ⟨d,fun i j => ?_⟩
  rw [avg_roll, avg_coord j (fun b => 𝔼 r, 𝔼 f, if d f (W (f i) b r) ≠ i then (1:ℝ) else 0),
    avg_roll (fun a b r => exp (s * (T - L a (W a b r))))]
  refine le_trans (expect_le_expect (fun b _ => expect_le_expect
    (fun r _ => hd i (fun a => W a b r)))) ?_
  simp only [expect_add_distrib, Fintype.expect_const, le_refl]

lemma avg_four {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (h : A → B → C → D → ℝ) :
    (𝔼 a, 𝔼 b, 𝔼 c, 𝔼 d, h a b c d) =
      𝔼 c, 𝔼 d, 𝔼 a, 𝔼 b, h a b c d := by
  have e : (𝔼 a, 𝔼 b, 𝔼 c, 𝔼 d, h a b c d) = 𝔼 a, 𝔼 c, 𝔼 d, 𝔼 b, h a b c d :=
    expect_congr rfl fun a _ => avg_roll (h a)
  rw [e, avg_roll]

/-- A single pair of deterministic codebooks suffices for the joint error
criterion, by averaging the union bound before selecting either book. -/
lemma pack_both {I J A B R Y Z : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype B]
    [Fintype R] [Nonempty I] [Nonempty J] [Nonempty A] [Nonempty B] [Nonempty R]
    [DecidableEq I] [DecidableEq J]
    (L : A → Y → ℝ) (K : B → Z → ℝ)
    (hL : ∀ y, (𝔼 a, exp (L a y)) ≤ 1) (hK : ∀ z, (𝔼 b, exp (K b z)) ≤ 1)
    (T U s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (W : A → B → R → Y) (V : A → B → R → Z) :
    ∃ (f : I → A) (g : J → B) (d : Y → I) (e : Z → J),
    (𝔼 i, 𝔼 j, 𝔼 r, if d (W (f i) (g j) r) ≠ i ∨ e (V (f i) (g j) r) ≠ j then (1:ℝ) else 0) ≤
      ((𝔼 a, 𝔼 b, 𝔼 r, exp (s * (T - L a (W a b r)))) + Fintype.card I * exp (-T)) +
      ((𝔼 a, 𝔼 b, 𝔼 r, exp (t * (U - K b (V a b r)))) + Fintype.card J * exp (-U)) := by
  obtain ⟨d,hd⟩ := pack_side (I := I) (J := J) L hL T s hs W
  obtain ⟨e,he⟩ := pack_side (I := J) (J := I) K hK U t ht (fun b a => V a b)
  let E (f : I → A) (g : J → B) (i : I) (j : J) (r : R) :=
    if d f (W (f i) (g j) r) ≠ i ∨ e g (V (f i) (g j) r) ≠ j then (1:ℝ) else 0
  obtain ⟨f,hf⟩ := avg_min (fun f => 𝔼 g, 𝔼 i, 𝔼 j, 𝔼 r, E f g i j r)
  obtain ⟨g,hg⟩ := avg_min (fun g => 𝔼 i, 𝔼 j, 𝔼 r, E f g i j r)
  refine ⟨f,g,d f,e g, (hg.trans hf).trans ?_⟩
  rw [avg_four]
  refine expect_le univ_nonempty fun i _ => expect_le univ_nonempty fun j _ => ?_
  have h (u : I → A) (v : J → B) (r : R) :
      E u v i j r ≤
      (if d u (W (u i) (v j) r) ≠ i then (1:ℝ) else 0) +
      (if e v (V (u i) (v j) r) ≠ j then (1:ℝ) else 0) := by
    unfold E
    split_ifs <;> norm_num
    tauto
  refine le_trans (expect_le_expect (fun u _ => expect_le_expect
    (fun v _ => expect_le_expect (fun r _ => h u v r)))) ?_
  simp only [expect_add_distrib]
  apply add_le_add (hd i j)
  rw [expect_comm, expect_comm (univ : Finset A) (univ : Finset B)]
  exact he j i

-- Both the normalization and the exponential moment factor across blocks.
lemma avg_prod_pi {A : Type} [Fintype A] {k : ℕ} (h : Fin k → A → ℝ) :
    (𝔼 a : Fin k → A, ∏ i, h i (a i)) = ∏ i, 𝔼 x, h i x := by
  simp only [expect_eq_sum_div_card, card_univ, Fintype.card_fun, Fintype.card_fin,
    Finset.prod_div_distrib, prod_const, Fintype.prod_sum, Nat.cast_pow]

lemma avg_power {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (h : A → B → C → ℝ) (k : ℕ) :
    (𝔼 a : Fin k → A, 𝔼 b : Fin k → B, 𝔼 c : Fin k → C, ∏ i, h (a i) (b i) (c i)) =
    (𝔼 x, 𝔼 y, 𝔼 z, h x y z) ^ k := by
  have inner (a : Fin k → A) (b : Fin k → B) :=
    avg_prod_pi (fun i z => h (a i) (b i) z)
  have mid (a : Fin k → A) := avg_prod_pi (fun i y => 𝔼 z, h (a i) y z)
  simp_rw [inner, mid, avg_prod_pi (k := k) (fun _ x => 𝔼 y, 𝔼 z, h x y z)]
  simp

lemma avg_normal {A Y : Type} [Fintype A] (L : A → Y → ℝ)
    (hL : ∀ y, (𝔼 a, exp (L a y)) ≤ 1) {k : ℕ} (y : Fin k → Y) :
    (𝔼 a : Fin k → A, exp (∑ i, L (a i) (y i))) ≤ 1 := by
  simp only [Real.exp_sum]
  rw [avg_prod_pi (fun i x => exp (L x (y i)))]
  exact prod_le_one (fun _ _ => expect_nonneg fun _ _ => (exp_pos _).le) (fun i _ => hL (y i))

lemma avg_moment {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (h : A → B → C → ℝ) (k : ℕ) (s T : ℝ) :
    (𝔼 a : Fin k → A, 𝔼 b : Fin k → B, 𝔼 c : Fin k → C,
      exp (s * (k * T - ∑ i, h (a i) (b i) (c i)))) =
    (𝔼 x, 𝔼 y, 𝔼 z, exp (s * (T - h x y z))) ^ k := by
  rw [← avg_power (fun x y z => exp (s * (T - h x y z)))]
  simp only [← Real.exp_sum, ← Finset.mul_sum, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]

-- A negative derivative at zero gives a positive exponent with moment below one.
lemma avg_deriv {A : Type} [Fintype A] (f : A → ℝ → ℝ) (d : A → ℝ)
    (h : ∀ a, HasDerivAt (f a) (d a) 0) :
    HasDerivAt (fun s => 𝔼 a, f a s) (𝔼 a, d a) 0 := by
  simp only [expect_eq_sum_div_card]
  exact (HasDerivAt.fun_sum (fun a _ => h a)).div_const _

lemma small_moment {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [Nonempty A] [Nonempty B] [Nonempty C] (h : A → B → C → ℝ) (T : ℝ)
    (ht : T < 𝔼 a, 𝔼 b, 𝔼 c, h a b c) :
    ∃ s > 0, (𝔼 a, 𝔼 b, 𝔼 c, exp (s * (T - h a b c))) < 1 := by
  let F := fun s : ℝ => 𝔼 a, 𝔼 b, 𝔼 c, exp (s * (T - h a b c))
  have hd : HasDerivAt F (𝔼 a, 𝔼 b, 𝔼 c, (T - h a b c)) 0 := by
    unfold F
    apply avg_deriv
    intro a
    apply avg_deriv
    intro b
    apply avg_deriv
    intro c
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (T - h a b c)).exp
  simp only [expect_sub_distrib, Fintype.expect_const] at hd
  have hl := hd.tendsto_slope_zero_right.eventually (gt_mem_nhds (sub_neg.mpr ht))
  obtain ⟨s,hs,hlt⟩ := ((show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin).and hl).exists
  have h0 : F 0 = 1 := by simp [F]
  refine ⟨s,hs,?_⟩
  change s⁻¹ • (F (0+s) - F 0) < (0:ℝ) at hlt
  rw [zero_add, h0, smul_eq_mul] at hlt
  exact sub_neg.mp (neg_of_mul_neg_right hlt (by positivity))

-- Each rounding costs at most one bit, even at rate zero.
lemma message_bounds {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    let m := Nat.max 1 ⌊(2:ℝ) ^ ((n:ℝ) * R)⌋₊
    (m:ℝ) ≤ exp (n * R * log 2) ∧ n * R * log 2 - log 2 ≤ log m := by
  let x := (2:ℝ) ^ ((n:ℝ) * R)
  let m := max 1 ⌊x⌋₊
  have h1 : 1 ≤ m := le_max_left _ _
  have h2 : (1:ℝ) ≤ m := by exact_mod_cast h1
  have he : x = exp (n * R * log 2) := by
    rw [← mul_comm (log 2), ← Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  have hx : 1 ≤ x := he.symm ▸ Real.one_le_exp (by positivity)
  have hup : (m:ℝ) ≤ x := by
    unfold m
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le hx (Nat.floor_le (by linarith))
  have hlo : x ≤ 2 * m := by
    have hf : (⌊x⌋₊ : ℝ) ≤ m := by exact_mod_cast (show ⌊x⌋₊ ≤ m from le_max_right _ _)
    linarith [Nat.lt_floor_add_one x]
  have hm : 0 < (m:ℝ) := by linarith
  refine ⟨hup.trans he.le, ?_⟩
  have hlog := Real.log_le_log (by linarith : 0 < x) hlo
  rw [he, Real.log_exp, Real.log_mul (by norm_num) hm.ne'] at hlog
  change _ ≤ log (m:ℝ)
  linarith

lemma decay_bound {k : ℕ} (hk : 0 < k) {R T D ε : ℝ} (hR : 0 ≤ R)
    (hT : (k:ℝ) * R * log 2 < T) (hD : 0 ≤ D) (hd : D < 1) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, D ^ (n / k) +
      ((Nat.max 1 ⌊(2:ℝ) ^ ((n:ℝ) * R)⌋₊:ℕ):ℝ) * exp (-(((n / k : ℕ):ℝ) * T)) ≤ ε := by
  let P := (k:ℝ) * R * log 2
  have hp : exp (P - T) < 1 := Real.exp_lt_one_iff.mpr (sub_neg.mpr hT)
  have hl : Tendsto (fun i : ℕ => D ^ i + exp P * exp (P - T) ^ i) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hD hd).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le hp).const_mul (exp P))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds hε))
  refine ⟨N * k,fun n hn => le_trans ?_ (hN (n/k) ((Nat.le_div_iff_mul_le hk).mpr hn)).le⟩
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right (message_bounds hR n).1 (exp_pos _).le).trans ?_)
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hn' : (n:ℝ) ≤ k * (((n / k : ℕ):ℝ) + 1) := by exact_mod_cast (Nat.lt_mul_div_succ n hk).le
  have hr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn' hR)
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  unfold P
  linarith only [hr]

-- Keep a threshold strictly between the required rate and the expected score.
lemma repeated_bound {k : ℕ} (hk : 0 < k) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε)
    {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [Nonempty A] [Nonempty B] [Nonempty C] (h : A → B → C → ℝ)
    (hh : k * R * log 2 < 𝔼 a, 𝔼 b, 𝔼 c, h a b c) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ T s : ℝ, 0 ≤ s ∧
      (𝔼 a : Fin (n / k) → A, 𝔼 b : Fin (n / k) → B, 𝔼 c : Fin (n / k) → C,
        exp (s * (T - ∑ i, h (a i) (b i) (c i)))) +
      ((Nat.max 1 ⌊(2:ℝ) ^ ((n:ℝ) * R)⌋₊:ℕ):ℝ) * exp (-T) ≤ ε := by
  obtain ⟨T,hT,ht⟩ := exists_between hh
  obtain ⟨s,hs,hd⟩ := small_moment h T ht
  obtain ⟨N,hN⟩ := decay_bound hk hR hT (expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
    expect_nonneg fun _ _ => (exp_pos _).le) hd hε
  refine ⟨N,fun n hn => ⟨((n / k : ℕ):ℝ) * T,s,hs.le,?_⟩⟩
  rw [avg_moment h]
  exact hN n hn

-- Identify the exact operational error and allow incomplete final blocks.
lemma mask_error {n m l : ℕ}
    (x : Fin m → Fin l → Fin n → Fin 2)
    (d : (Fin n → Fin 2) → Fin m) (e : (Fin n → Fin 2) → Fin l) :
    ((1:ℝ) / ((m * l : ℕ):ℝ)) *
      (∑ i, ∑ j, ∑ y : Fin n → Fin 2 × Fin 2,
        if d (fun u => (y u).1) ≠ i ∨ e (fun u => (y u).2) ≠ j
        then ∏ u, bssc (x i j u) (y u) else 0) =
    𝔼 i, 𝔼 j, 𝔼 r : Fin n → Fin 2,
      if d (x i j ⊓ r) ≠ i ∨ e (x i j ⊔ r) ≠ j then (1:ℝ) else 0 := by
  have cell (i : Fin m) (j : Fin l) := mask_sum (x i j)
    (fun y => d (fun u => (y u).1) ≠ i ∨ e (fun u => (y u).2) ≠ j)
  simp_rw [cell]
  simp only [expect_eq_sum_div_card, card_univ, Fintype.card_fin, Fintype.card_fun,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, ← Finset.sum_div]
  rw [div_div, div_div]
  have hi (a b : Fin n → Fin 2) : a ⊓ b = fun u => min (a u) (b u) := rfl
  have hu (a b : Fin n → Fin 2) : a ⊔ b = fun u => max (a u) (b u) := rfl
  simp only [hi, hu]
  ring

lemma blocks (n k : ℕ) :
    ∃ e : (Fin n → Fin 2) ≃ ((Fin (n / k) → Fin k → Fin 2) × (Fin (n % k) → Fin 2)),
      ∀ x r, (e (x ⊓ r)).1 = (e x).1 ⊓ (e r).1 ∧ (e (x ⊔ r)).1 = (e x).1 ⊔ (e r).1 := by
  let a : Fin n ≃ (Fin (n / k) × Fin k ⊕ Fin (n % k)) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
                              rw [Nat.mul_comm, Nat.div_add_mod])
  let b := (a.arrowCongr (Equiv.refl (Fin 2))).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)
  exact ⟨b.trans (Equiv.prodCongr (Equiv.curry _ _ _) (Equiv.refl _)),fun x r => ⟨rfl,rfl⟩⟩

lemma pad_code {n k m l : ℕ}
    (x : Fin m → Fin l → Fin (n/k) → Fin k → Fin 2)
    (d : (Fin (n/k) → Fin k → Fin 2) → Fin m)
    (e : (Fin (n/k) → Fin k → Fin 2) → Fin l) :
    ∃ (x' : Fin m → Fin l → Fin n → Fin 2)
      (d' : (Fin n → Fin 2) → Fin m) (e' : (Fin n → Fin 2) → Fin l),
    (𝔼 i, 𝔼 j, 𝔼 r : Fin n → Fin 2,
      if d' (x' i j ⊓ r) ≠ i ∨ e' (x' i j ⊔ r) ≠ j then (1:ℝ) else 0) =
    𝔼 i, 𝔼 j, 𝔼 r : Fin (n/k) → Fin k → Fin 2,
      if d (x i j ⊓ r) ≠ i ∨ e (x i j ⊔ r) ≠ j then (1:ℝ) else 0 := by
  obtain ⟨b,hb⟩ := blocks n k
  let x' i j := b.symm (x i j,fun _ => 0)
  refine ⟨x', fun y => d (b y).1, fun z => e (b z).1, ?_⟩
  refine expect_congr rfl (fun i _ => expect_congr rfl (fun j _ => ?_))
  let F (r : Fin (n/k) → Fin k → Fin 2) : ℝ :=
    if d (x i j ⊓ r) ≠ i ∨ e (x i j ⊔ r) ≠ j then 1 else 0
  refine Eq.trans (Fintype.expect_equiv b _ (fun p => F p.1) ?_) ?_
  · intro r
    simp only [F, (hb (x' i j) r).1, (hb (x' i j) r).2]
    simp only [x', Equiv.apply_symm_apply]
  rw [avg_prod]
  simp only [Fintype.expect_const, F]

/-- Achievability from two strict inequalities on one finite matrix. -/
lemma score_code {k : ℕ} (hk : 0 < k) {R S : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (x : A → B → Fin k → Fin 2)
    (L : A → (Fin k → Fin 2) → ℝ) (K : B → (Fin k → Fin 2) → ℝ)
    (hL : ∀ y, (𝔼 a, exp (L a y)) ≤ 1) (hK : ∀ z, (𝔼 b, exp (K b z)) ≤ 1)
    (hl : k * R * log 2 < 𝔼 a, 𝔼 b, 𝔼 r, L a (x a b ⊓ r))
    (hm : k * S * log 2 < 𝔼 a, 𝔼 b, 𝔼 r, K b (x a b ⊔ r)) :
    IsBCAchievable bssc R S := by
  refine ⟨hR,hS,fun ε hε => ?_⟩
  obtain ⟨N,hN⟩ := repeated_bound hk hR (half_pos hε) (fun a b r => L a (x a b ⊓ r)) hl
  obtain ⟨M,hM⟩ := repeated_bound hk hS (half_pos hε) (fun a b r => K b (x a b ⊔ r)) hm
  refine ⟨max N M,fun n hn => ?_⟩
  obtain ⟨T,s,hs,h₁⟩ := hN n ((le_max_left _ _).trans hn)
  obtain ⟨U,t,ht,h₂⟩ := hM n ((le_max_right _ _).trans hn)
  let m := Nat.max 1 ⌊(2:ℝ) ^ ((n:ℝ) * R)⌋₊
  let l := Nat.max 1 ⌊(2:ℝ) ^ ((n:ℝ) * S)⌋₊
  have : Nonempty (Fin m) := ⟨⟨0,show 1 ≤ m from le_max_left _ _⟩⟩
  have : Nonempty (Fin l) := ⟨⟨0,show 1 ≤ l from le_max_left _ _⟩⟩
  let X (a : Fin (n/k) → A) (b : Fin (n/k) → B) := fun i => x (a i) (b i)
  obtain ⟨f,g,d,e,hfg⟩ := pack_both (I := Fin m) (J := Fin l)
    (A := Fin (n/k) → A) (B := Fin (n/k) → B) (R := Fin (n/k) → Fin k → Fin 2)
    (Y := Fin (n/k) → Fin k → Fin 2) (Z := Fin (n/k) → Fin k → Fin 2)
    (fun a y => ∑ i : Fin (n/k), L (a i) (y i))
    (fun b z => ∑ i : Fin (n/k), K (b i) (z i))
    (avg_normal L hL) (avg_normal K hK) T U s t hs ht
    (fun a b r => X a b ⊓ r) (fun a b r => X a b ⊔ r)
  obtain ⟨enc,d',e',heq⟩ := pad_code (n := n) (k := k) (fun i j => X (f i) (g j)) d e
  refine ⟨enc,d',e',?_⟩
  rw [mask_error]
  refine heq.le.trans ?_
  simp only [Fintype.card_fin] at hfg
  refine hfg.trans ?_
  refine le_trans (b := ε/2 + ε/2) (add_le_add ?_ ?_) (add_halves ε).le
  · exact h₁
  · exact h₂

-- Give half the mass to the decision and use the rest to bound the log loss.
lemma smooth_decoder {n m : ℕ} {R : ℝ} (hm : 0 < m)
    (hsize : n * R * log 2 - log 2 ≤ log (m:ℝ)) {Y : Type} (d : Y → Fin m) :
    ∃ L : Fin m → Y → ℝ, (∀ y, (𝔼 i, exp (L i y)) ≤ 1) ∧
      ∀ i y (E : Prop) [Decidable E], (d y ≠ i → E) →
        n * R * log 2 - 2 * log 2 -
          (n * R * log 2) * (if E then 1 else 0) ≤ L i y := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from hm)
  refine ⟨fun i y => (if d y = i then log (m:ℝ) else 0) - log 2, ?_, ?_⟩
  · intro y
    rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin,div_le_iff₀ hm']
    calc
      _ ≤ ∑ i, ((if d y = i then (m:ℝ) else 0) + 1) / 2 := by
        refine sum_le_sum fun i _ => ?_
        rw [Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ) < 2)]
        split <;> simp [Real.exp_log hm']
        linarith
      _ = _ := by
        rw [← Finset.sum_div, sum_add_distrib]
        simp
  · intro i y E _ he
    dsimp only
    have hl := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    have hm0 := Real.log_nonneg h1
    by_cases e : E
    · rw [if_pos e]
      split <;> linarith
    · rw [if_neg e, if_pos (of_not_not (mt he e))]
      linarith

-- A tag separates the exceptional labels from the labels that already have distinct words.
lemma repair_labels {A W : Type} [Fintype A] [Nonempty A] (x : A → W)
    (P : A → Prop) [DecidablePred P]
    (hp : (𝔼 i, if P i then (1:ℝ) else 0) ≤ 1/2)
    (hi : ∀ i j, ¬P i → ¬P j → x i = x j → i = j) :
    ∃ f : A → Fin 2 × W, Function.Injective f ∧ ∀ i, ¬P i → (f i).2 = x i := by
  have hcard : Fintype.card {i // P i} ≤ Fintype.card {i // ¬P i} := by
    rw [expect_eq_sum_div_card, sum_boole, card_univ, div_le_iff₀ (by positivity)] at hp
    have hh : 2 * #{i | P i} ≤ Fintype.card A := by
      exact_mod_cast (show 2 * (#{i | P i} : ℝ) ≤ Fintype.card A by linarith)
    rw [Fintype.card_subtype_compl,Fintype.card_subtype]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let f : A → Fin 2 × W := fun i => if h : P i then (1,x (e ⟨i,h⟩)) else (0,x i)
  refine ⟨f,?_,fun i h => by simp [f,h]⟩
  intro i j hij
  by_cases si : P i <;> by_cases sj : P j <;> simp [f,si,sj] at hij
  · have he : e ⟨i,si⟩ = e ⟨j,sj⟩ :=
      Subtype.ext (hi _ _ (e ⟨i,si⟩).property (e ⟨j,sj⟩).property hij)
    exact congrArg Subtype.val (e.injective he)
  exact hi _ _ si sj hij

/-- Optimize each entry, then fix one mask of at most average error. The
correctly decoded entries for this mask are distinct. Reassign the remaining
entries with one extra bit and charge their whole mass to the error. -/
lemma distinct_code {n m l : ℕ} [Nonempty (Fin m)] [Nonempty (Fin l)]
    (x : Fin m → Fin l → Fin n → Fin 2)
    (d : (Fin n → Fin 2) → Fin m) (e : (Fin n → Fin 2) → Fin l)
    {ε : ℝ} (he : ε ≤ 1/2)
    (hx : (𝔼 i, 𝔼 j, 𝔼 r : Fin n → Fin 2,
      if d (x i j ⊓ r) ≠ i ∨ e (x i j ⊔ r) ≠ j then (1:ℝ) else 0) ≤ ε) :
    ∃ (z : Fin m → Fin l → Fin (n+1) → Fin 2)
      (d' : (Fin (n+1) → Fin 2) → Fin m) (e' : (Fin (n+1) → Fin 2) → Fin l),
      Function.Injective (Function.uncurry z) ∧
      (𝔼 i, 𝔼 j, 𝔼 r : Fin (n+1) → Fin 2,
        if d' (z i j ⊓ r) ≠ i ∨ e' (z i j ⊔ r) ≠ j then (1:ℝ) else 0) ≤ 2 * ε := by
  let F (p : Fin m × Fin l) (w r : Fin n → Fin 2) :=
    if d (w ⊓ r) ≠ p.1 ∨ e (w ⊔ r) ≠ p.2 then (1:ℝ) else 0
  have opt (p : Fin m × Fin l) : ∃ w, (𝔼 r, F p w r) ≤ 𝔼 r, F p (x p.1 p.2) r := by
    obtain ⟨w,_,hw⟩ := exists_min_image univ (fun w => 𝔼 r, F p w r) univ_nonempty
    exact ⟨w, hw _ (mem_univ _)⟩
  choose y hy using opt
  have hy' : (𝔼 p, 𝔼 r, F p (y p) r) ≤ ε := by
    refine (expect_le_expect fun p _ => hy p).trans ?_
    rw [avg_prod]
    exact hx
  obtain ⟨r₀,hr⟩ := avg_min (fun r => 𝔼 p, F p (y p) r)
  rw [expect_comm (univ : Finset (Fin n → Fin 2))] at hr
  let P (p : Fin m × Fin l) := d (y p ⊓ r₀) ≠ p.1 ∨ e (y p ⊔ r₀) ≠ p.2
  have hi (i j : Fin m × Fin l) (si : ¬P i) (sj : ¬P j) (hh : y i = y j) : i = j := by
    simp only [P, not_or, not_not, hh] at si sj
    exact Prod.ext (si.1.symm.trans sj.1) (si.2.symm.trans sj.2)
  obtain ⟨f,hf,hfix⟩ := repair_labels y P ((hr.trans hy').trans he) hi
  let b := Fin.consEquiv (n := n) (fun _ => Fin 2)
  let z i j := b (f (i,j))
  let tail := fun w : Fin (n+1) → Fin 2 => fun i : Fin n => w i.succ
  refine ⟨z,d ∘ tail,e ∘ tail, b.injective.comp hf,?_⟩
  let G (p : Fin m × Fin l) (r : Fin (n+1) → Fin 2) :=
    if d (tail (b (f p) ⊓ r)) ≠ p.1 ∨ e (tail (b (f p) ⊔ r)) ≠ p.2 then (1:ℝ) else 0
  have hG (p : Fin m × Fin l) : (𝔼 r, G p r) ≤ (𝔼 r, F p (y p) r) + F p (y p) r₀ := by
    have eq : (𝔼 r, G p r) = 𝔼 r, F p (f p).2 r := by
      refine Eq.trans (Fintype.expect_equiv b.symm _ (fun r => F p (f p).2 r.2) ?_) ?_
      · intro r
        have hb : tail (b (f p)) = (f p).2 := funext fun i =>
          Fin.cons_succ (α := fun _ => Fin 2) (f p).1 (f p).2 i
        change (if d (tail (b (f p)) ⊓ tail r) ≠ p.1 ∨ e (tail (b (f p)) ⊔ tail r) ≠ p.2
          then (1:ℝ) else 0) = F p (f p).2 (tail r)
        rw [hb]
      rw [avg_prod]
      simp only [Fintype.expect_const]
    rw [eq]
    by_cases hp : P p
    · have h1 : F p (y p) r₀ = 1 := if_pos hp
      rw [h1]
      refine (expect_le univ_nonempty (a := (1:ℝ)) (fun r _ => ?_)).trans
        (le_add_of_nonneg_left (expect_nonneg fun r _ => ?_))
      · unfold F; split <;> norm_num
      · unfold F; split <;> norm_num
    have h0 : F p (y p) r₀ = 0 := if_neg hp
    rw [hfix p hp,h0,add_zero]
  have hmean := expect_le_expect (s := univ) fun p _ => hG p
  rw [expect_add_distrib] at hmean
  have hm := hmean.trans (add_le_add hy' (hr.trans hy'))
  rw [avg_prod, ← two_mul] at hm
  exact hm

/-- Transfer any linear information bound on injective arrays to all achievable rates.
The extra bit for distinctness costs at most a constant in the support bound. -/
lemma score_upper {R S u v C : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (hcap : IsBCAchievable bssc R S)
    (hd : ∀ n m l : ℕ, 0 < n → 0 < m → 0 < l →
      ∀ (x : Fin m → Fin l → Fin n → Fin 2), Function.Injective (Function.uncurry x) →
      ∀ (L : Fin m → (Fin n → Fin 2) → ℝ) (K : Fin l → (Fin n → Fin 2) → ℝ),
      (∀ y, (𝔼 i, exp (L i y)) ≤ 1) → (∀ z, (𝔼 j, exp (K j z)) ≤ 1) →
      (𝔼 i, 𝔼 j, 𝔼 r : (Fin n → Fin 2), (u * L i (x i j ⊓ r) + v * K j (x i j ⊔ r))) ≤ n * C) :
    (u * R + v * S) * log 2 ≤ C := by
  obtain ⟨hR,hS,h⟩ := hcap
  let W := (u * R + v * S) * log 2
  have hw : 0 ≤ W := by unfold W; positivity
  by_contra! hlt
  change C < W at hlt
  let ε := (W - C) / (2 * (W + 1))
  have he : 0 < ε := by unfold ε; exact div_pos (by linarith) (by positivity)
  have gap : 0 < W - C - W * ε := by
    have hh : ε * (2 * (W+1)) = W-C := div_mul_cancel₀ _ (by positivity)
    nlinarith
  let η := min (ε / 2) (1 / 2)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨N,hN⟩ := h η hη
  obtain ⟨M,hM⟩ := exists_nat_gt ((2 * log 2 + C) / (W - C - W * ε))
  let n := max N (M + 1)
  have hn' : 2 * log 2 + C < (n:ℝ) * (W - C - W * ε) := by
    apply (div_lt_iff₀ gap).mp
    exact hM.trans_le (by exact_mod_cast (show M ≤ n by unfold n; omega))
  obtain ⟨x₀,d₀,e₀,hx₀⟩ := hN n (le_max_left _ _)
  rw [mask_error] at hx₀
  let m := Nat.max 1 ⌊(2:ℝ) ^ ((n:ℝ) * R)⌋₊
  let l := Nat.max 1 ⌊(2:ℝ) ^ ((n:ℝ) * S)⌋₊
  have hm : 0 < m := show 1 ≤ m from le_max_left _ _
  have hl : 0 < l := show 1 ≤ l from le_max_left _ _
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have : Nonempty (Fin l) := ⟨⟨0,hl⟩⟩
  obtain ⟨x,d,e,hxi,hx⟩ := distinct_code x₀ d₀ e₀ (show η ≤ 1/2 from min_le_right _ _) hx₀
  obtain ⟨L,hL,h₁⟩ := smooth_decoder hm (message_bounds hR n).2 d
  obtain ⟨K,hK,h₂⟩ := smooth_decoder hl (message_bounds hS n).2 e
  let E (i : Fin m) (j : Fin l) (r : Fin (n+1) → Fin 2) : Prop :=
    d (x i j ⊓ r) ≠ i ∨ e (x i j ⊔ r) ≠ j
  have cell (i : Fin m) (j : Fin l) (r : Fin (n+1) → Fin 2) :
      n * W - 2 * log 2 - n * W * (if E i j r then 1 else 0) ≤
      u * L i (x i j ⊓ r) + v * K j (x i j ⊔ r) := by
    have h1 := mul_le_mul_of_nonneg_left (h₁ i (x i j ⊓ r) (E i j r) (fun h => Or.inl h)) hu
    have h2 := mul_le_mul_of_nonneg_left (h₂ j (x i j ⊔ r) (E i j r) (fun h => Or.inr h)) hv
    unfold W
    linarith only [h1,h2,congrArg (fun t => t * log 2) huv]
  have hbound := (expect_le_expect (s := univ) (fun i _ => expect_le_expect (s := univ)
    (fun j _ => expect_le_expect (s := univ) (fun r _ => cell i j r)))).trans
    (hd (n+1) m l (Nat.succ_pos n) hm hl x hxi L K hL hK)
  simp only [Nat.cast_add, Nat.cast_one, expect_sub_distrib, Fintype.expect_const, ← Finset.mul_expect] at hbound
  have he' : (𝔼 i, 𝔼 j, 𝔼 r, if E i j r then (1:ℝ) else 0) ≤ ε :=
    hx.trans (by linarith [show η ≤ ε/2 from min_le_left _ _])
  linarith only [hn', hbound, mul_le_mul_of_nonneg_left he' (show 0 ≤ n * W by positivity)]

-- Variational inequality for the conditional laws of the finite matrix.
lemma weight_pos {A : Type} [Fintype A] (p : A → ℝ)
    (hp : ∀ i, 0 ≤ p i) (i : A) (hi : 0 < p i) : 0 < 𝔼 j, p j := by
  have : Nonempty A := ⟨i⟩
  rw [expect_eq_sum_div_card,card_univ]
  exact div_pos (hi.trans_le (single_le_sum (fun j _ => hp j) (mem_univ i))) (by positivity)

lemma score_log {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hh : 0 < p → 0 < q)
    (t : ℝ) :
    p * t ≤ p * log p - p * log q + q * exp t - p := by
  rcases hp.eq_or_lt with h | h
  · rw [← h]
    simpa using (mul_nonneg hq (exp_pos t).le)
  have hq' := hh h
  have hl := Real.log_le_sub_one_of_pos (show 0 < q * exp t / p by positivity)
  rw [Real.log_div (by positivity) h.ne', Real.log_mul hq'.ne' (exp_pos t).ne',
    Real.log_exp] at hl
  have hm := mul_le_mul_of_nonneg_right hl hp
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ h.ne'] at hm
  linarith

lemma score_row {A : Type} [Fintype A] (p t : A → ℝ)
    (hp : ∀ i, 0 ≤ p i) (ht : (𝔼 i, exp (t i)) ≤ 1) :
    (𝔼 i, p i * t i) ≤ negMulLog (𝔼 i, p i) - 𝔼 i, negMulLog (p i) := by
  have hq : 0 ≤ 𝔼 i, p i := expect_nonneg fun i _ => hp i
  have h := expect_le_expect (s := univ) (fun i _ => score_log (hp i) hq
    (weight_pos p hp i) (t i))
  simp only [expect_sub_distrib, expect_add_distrib, ← mul_expect, ← expect_mul] at h
  simp only [negMulLog_eq_neg, expect_neg_distrib]
  linarith only [h, mul_le_of_le_one_right hq ht]

-- Floor the likelihood ratios on null events and pay arbitrarily small slack elsewhere.
lemma log_score_lower {A Y : Type} [Fintype A] [Fintype Y] [Nonempty A]
    (p : A → Y → ℝ) (hp : ∀ i y, 0 ≤ p i y) (h1 : ∀ i, ∑ y, p i y = 1)
    {T : ℝ} (ht : T < ∑ y, (negMulLog (𝔼 i, p i y) - 𝔼 i, negMulLog (p i y))) :
    ∃ L : A → Y → ℝ, (∀ y, (𝔼 i, exp (L i y)) ≤ 1) ∧
      T < ∑ y, 𝔼 i, p i y * L i y := by
  let q := fun y => 𝔼 i, p i y
  let D := ∑ y, (negMulLog (q y) - 𝔼 i, negMulLog (p i y))
  let δ := (D - T) / 2
  have hd : 0 < δ := half_pos (sub_pos.mpr ht)
  have hsmall : 0 < 1 - exp (-δ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  let L := fun i y => if p i y = 0 then log (1 - exp (-δ)) else log (p i y) - log (q y) - δ
  have hq (y : Y) : 0 ≤ q y := expect_nonneg fun i _ => hp i y
  have eq (i : A) (y : Y) :
      exp (L i y) ≤ (1 - exp (-δ)) + p i y / q y * exp (-δ) := by
    unfold L
    split
    next hz => simp [Real.exp_log hsmall, hz]
    next hz =>
      have hpy := (hp i y).lt_of_ne (Ne.symm hz)
      have hy : 0 < q y := weight_pos _ (fun j => hp j y) i hpy
      rw [sub_eq_add_neg _ δ,Real.exp_add,Real.exp_sub,Real.exp_log hpy,Real.exp_log hy]
      exact le_add_of_nonneg_left hsmall.le
  refine ⟨L,fun y => ?_,?_⟩
  · refine (expect_le_expect (s := univ) (fun i _ => eq i y)).trans ?_
    rw [expect_add_distrib,Fintype.expect_const,← expect_mul,← expect_div]
    change 1 - exp (-δ) + q y / q y * exp (-δ) ≤ 1
    by_cases hz : q y = 0
    · rw [hz,zero_div,zero_mul]
      linarith [exp_pos (-δ)]
    rw [div_self hz,one_mul,sub_add_cancel]
  have cell (i : A) (y : Y) :
      p i y * L i y = -negMulLog (p i y) - p i y * log (q y) - p i y * δ := by
    simp only [L,negMulLog_eq_neg]
    split
    next hz => simp [hz]
    ring
  have col (y : Y) : (𝔼 i, p i y * L i y) =
      negMulLog (q y) - (𝔼 i, negMulLog (p i y)) - q y * δ := by
    simp only [cell,expect_sub_distrib,expect_neg_distrib,← expect_mul]
    unfold q
    rw [Real.negMulLog_eq_neg]
    ring
  have total : ∑ y, q y = 1 := by
    simp only [q, ← expect_sum_comm, h1, Fintype.expect_const]
  simp_rw [col]
  rw [sum_sub_distrib,← sum_mul,total,one_mul]
  change T < D - δ
  change T < D at ht
  unfold δ
  linarith

/-- For finite uniform labels the supremum of normalized expected scores equals
the entropy of the output minus its mean conditional entropy. -/
lemma finite_law {A B R Y : Type} [Fintype A] [Fintype B] [Fintype R] [Fintype Y]
    [Nonempty A] [Nonempty B] [Nonempty R] [DecidableEq Y]
    (f : A → B → R → Y) :
    let p := fun a y => 𝔼 b, 𝔼 r, if f a b r = y then (1:ℝ) else 0
    let D := ∑ y, (negMulLog (𝔼 i, p i y) - 𝔼 i, negMulLog (p i y))
    (∀ L : A → Y → ℝ, (∀ y, (𝔼 i, exp (L i y)) ≤ 1) →
      (𝔼 a, 𝔼 b, 𝔼 r, L a (f a b r)) ≤ D) ∧
    (∀ T < D, ∃ L : A → Y → ℝ, (∀ y, (𝔼 i, exp (L i y)) ≤ 1) ∧
      T < 𝔼 a, 𝔼 b, 𝔼 r, L a (f a b r)) := by
  intro p D
  have hp (a : A) (y : Y) : 0 ≤ p a y := by
    refine expect_nonneg fun _ _ => expect_nonneg fun _ _ => ?_
    split <;> norm_num
  have h1 (a : A) : ∑ y, p a y = 1 := by
    simp only [p, ← expect_sum_comm, Fintype.sum_ite_eq, Fintype.expect_const]
  have identity (L : A → Y → ℝ) :
      (𝔼 a, 𝔼 b, 𝔼 r, L a (f a b r)) = ∑ y, 𝔼 a, p a y * L a y := by
    simp only [p, expect_mul, ← expect_sum_comm, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]
  constructor
  · intro L hL
    rw [identity]
    exact sum_le_sum fun y _ => score_row (fun a => p a y) (fun a => L a y)
      (fun a => hp a y) (hL y)
  · intro T ht
    obtain ⟨L,hL,hl⟩ := log_score_lower p hp h1 ht
    exact ⟨L,hL,(identity L).symm ▸ hl⟩

-- Apply the finite assertions and pass to the two closures.
lemma table_upper (h₁ : H1) (h₂ : H2) {p : ℝ × ℝ}
    (hp : IsBCAchievable bssc p.1 p.2) : p ∈ martonInnerBound bssc := by
  by_contra h
  obtain ⟨u,v,a,b,c,d,C,hu,hv,huv,ha,ha',hb,hb',hab,hgap,hfn⟩ :=
    h₂ p hp.1 hp.2.1 h
  refine hgap.not_ge (score_upper hu hv huv hp ?_)
  intro n m l hn hm hl x hxi L K hL hK
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have : Nonempty (Fin l) := ⟨⟨0,hl⟩⟩
  simp only [expect_add_distrib, ← mul_expect]
  refine le_trans ?_ (h₁ u v a b c d C hu hv huv ha ha' hb hb' hab hfn n m l hn hm hl x hxi)
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left
      ((finite_law (fun i j (r : Fin n → Fin 2) => x i j ⊓ r)).1 L hL) hu
  · rw [expect_comm]
    exact mul_le_mul_of_nonneg_left
      ((finite_law (fun j i (r : Fin n → Fin 2) => x i j ⊔ r)).1 K hK) hv

lemma table_lower (h₃ : H3) {p : ℝ × ℝ} (hp : p ∈ martonInnerBound bssc)
    {δ : ℝ} (hδ : 0 < δ) :
    IsBCAchievable bssc (max 0 (p.1 - δ)) (max 0 (p.2 - δ)) := by
  obtain ⟨n,m,l,hn,hm,hl,x,hL,hK⟩ := h₃ p hp δ hδ
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have : Nonempty (Fin l) := ⟨⟨0,hl⟩⟩
  obtain ⟨L,hL',hl'⟩ := (finite_law (fun i j (r : Fin n → Fin 2) => x i j ⊓ r)).2 _ hL
  obtain ⟨K,hK',hk'⟩ := (finite_law (fun j i (r : Fin n → Fin 2) => x i j ⊔ r)).2 _ hK
  rw [expect_comm] at hk'
  exact score_code hn (le_max_left _ _) (le_max_left _ _) x L K hL' hK' hl' hk'

lemma trimmed {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) :
    dist r (max 0 (r - ε/2)) < ε := by
  rw [Real.dist_eq,abs_lt]
  rcases le_total 0 (r - ε/2) with h | h
  · rw [max_eq_right h]
    constructor <;> linarith
  rw [max_eq_left h]
  constructor <;> linarith

theorem main : H1 → H2 → H3 → type_of% @OMA.S_binary_skew_symmetric_broadcast_channel_capacity.main := by
  intro h₁ h₂ h₃
  apply Set.Subset.antisymm
  · exact closure_minimal (fun _ hp => table_upper h₁ h₂ hp) isClosed_closure
  intro p hp
  have hpos : 0 ≤ p.1 ∧ 0 ≤ p.2 := by
    have hc : IsClosed {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} :=
      (isClosed_le continuous_const continuous_fst).inter (isClosed_le continuous_const continuous_snd)
    refine closure_minimal ?_ hc hp
    intro q hq
    exact ⟨hq.1,hq.2.1⟩
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  refine ⟨(max 0 (p.1 - ε/2), max 0 (p.2 - ε/2)),table_lower h₃ hp (half_pos hε),?_⟩
  rw [Prod.dist_eq]
  exact max_lt (trimmed hpos.1 hε) (trimmed hpos.2 hε)

end OMA.R_binary_skew_symmetric_broadcast_channel_capacity_R1
