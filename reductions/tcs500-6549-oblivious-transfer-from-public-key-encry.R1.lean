import OMAStatements.S_tcs500_6549_oblivious_transfer_from_public_key_encry

-- Reduction tcs500-6549-oblivious-transfer-from-public-key-encry.R1 of Oblivious transfer from public-key encryption
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_tcs500_6549_oblivious_transfer_from_public_key_encry_R1

open OMA.S_tcs500_6549_oblivious_transfer_from_public_key_encry

-- Seek a single input bit and one switch. With the switch off the bit is
-- private. With it on, only a gap between two frequencies is required.
-- Both frequencies may lie on the same side of one half. The second input
-- bit is unused. V records the full sender (false) or receiver (true) view.
def H1 : Prop :=
  let V := fun (p : Protocol) (side x y z : Bool) (n : ℕ) (f : Bits → ℝ) =>
    averageRun p n [x,y] [z] fun a b r =>
      f (if side then pack [ones n, [z], b, r.transcript, r.bob]
         else pack [ones n, [x,y], a, r.transcript, r.alice])
  let A := fun (p : Protocol) (x z : Bool) (n : ℕ) =>
    averageRun p n [x,false] [z] (fun _ _ r => if r.bob = [true] then 1 else 0)
  (∃ s dec, privateEncryption s dec) →
  ∃ p : Protocol, efficientProtocol p ∧ wellFormed p ∧
    (∀ x, indistinguishable (V p false x false true) (V p false x false false)) ∧
    indistinguishable (V p true true false false) (V p true false false false) ∧
    ∃ k N : ℕ, ∀ n ≥ N,
      1 / ((n : ℝ) + 1) ^ k ≤ A p true true n - A p false true n

-- Run two independent blocks of a given protocol. Return whether the first
-- block has more true outputs. For any test, L tracks its expectation as
-- one run at a time changes inputs, first in one block and then the other.
-- A single difference must be realizable by testing one component view.
-- The index j may depend on n through advice. No privacy premise is used.
def H2 : Prop :=
  let V := fun (p : Protocol) (side x y z : Bool) (n : ℕ) (f : Bits → ℝ) =>
    averageRun p n [x,y] [z] fun a b r =>
      f (if side then pack [ones n, [z], b, r.transcript, r.bob]
         else pack [ones n, [x,y], a, r.transcript, r.alice])
  let A := fun (p : Protocol) (x z : Bool) (n : ℕ) =>
    averageRun p n [x,false] [z] (fun _ _ r => if r.bob = [true] then 1 else 0)
  let T := {d : Draw Bits Bool // feasible d id (fun b => [b])} ×
    {a : ℕ → Bits // allowedAdvice a}
  let E := fun (P : Law) (t : T) (n : ℕ) =>
    P n (fun w => expected t.1.val id (pack [ones n, t.2.val n, w]) (fun b => if b then 1 else 0))
  ∀ (p : Protocol), efficientProtocol p → wellFormed p → ∀ d : Budget,
  ∃ q : Protocol, efficientProtocol q ∧ wellFormed q ∧
    (∀ (x y z : Bool) (n : ℕ) (f : Bits → ℝ),
      let m := n * d.atSize n
      let B := fun (u : Bool) (i : ℕ) =>
        (A p u z n)^i * (1 - A p u z n)^(m-i) * (m.choose i : ℝ)
      averageRun q n [x,y] [z] (fun _ _ r => f r.bob) =
        ∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (m+1),
          B x i * B y j * f [decide (j < i)]) ∧
    ∀ (b x y z x' y' z' : Bool), (if b then z = z' else x = x' ∧ y = y') →
    ∀ t : T, ∃ L : Bool → ℕ → ℕ → ℝ,
      (∀ n, let m := n * d.atSize n
            L false n 0 = E (V q b x y z) t n ∧ L false n m = L true n 0 ∧
            L true n m = E (V q b x' y' z') t n) ∧
      ∀ (i : Bool) (j : ℕ → ℕ), ∃ u : T, ∀ n, j n < n * d.atSize n →
        L i n (j n) - L i n (j n + 1) =
          E (V p b (if i then y else x) false z) u n -
          E (V p b (if i then y' else x') false z') u n

-- Wire two independent copies by local Boolean functions. Return the output
-- of the copy indexed by the receiver input. Require the same single-copy
-- test identity for each of these two slots.
def H3 : Prop :=
  let V := fun (p : Protocol) (side x y z : Bool) (n : ℕ) (f : Bits → ℝ) =>
    averageRun p n [x,y] [z] fun a b r =>
      f (if side then pack [ones n, [z], b, r.transcript, r.bob]
         else pack [ones n, [x,y], a, r.transcript, r.alice])
  let T := {d : Draw Bits Bool // feasible d id (fun b => [b])} ×
    {a : ℕ → Bits // allowedAdvice a}
  let E := fun (P : Law) (t : T) (n : ℕ) =>
    P n (fun w => expected t.1.val id (pack [ones n, t.2.val n, w]) (fun b => if b then 1 else 0))
  ∀ p : Protocol, efficientProtocol p → wellFormed p →
    ∀ (X Y : Bool → Bool → Bool → Bool) (Z : Bool → Bool → Bool),
  ∃ q : Protocol, efficientProtocol q ∧ wellFormed q ∧
    (∀ (x y z : Bool) (n : ℕ) (f : Bits → ℝ),
      averageRun q n [x,y] [z] (fun _ _ r => f r.bob) =
      averageRun p n [X x y z, Y x y z] [Z z z] (fun _ _ r => f r.bob)) ∧
    ∀ (b x y z x' y' z' : Bool), (if b then z = z' else x = x' ∧ y = y') →
    ∀ t : T, ∃ L : Bool → ℕ → ℕ → ℝ,
      (∀ n, L false n 0 = E (V q b x y z) t n ∧ L false n 1 = L true n 0 ∧
            L true n 1 = E (V q b x' y' z') t n) ∧
      ∀ (i : Bool), ∃ u : T, ∀ n,
        L i n 0 - L i n 1 =
          E (V p b (X x y i) (Y x y i) (Z z i)) u n -
          E (V p b (X x' y' i) (Y x' y' i) (Z z' i)) u n

-- Sample a view by simulating an ordinary honest run on canonical inputs.
-- This is a uniform machine implementation claim for every efficient
-- well-formed protocol, with no correctness or secrecy premise.
def H4 : Prop :=
  let V := fun (p : Protocol) (side x y z : Bool) (n : ℕ) (f : Bits → ℝ) =>
    averageRun p n [x,y] [z] fun a b r =>
      f (if side then pack [ones n, [z], b, r.transcript, r.bob]
         else pack [ones n, [x,y], a, r.transcript, r.alice])
  ∀ p : Protocol, efficientProtocol p → wellFormed p →
    ∃ S R : Draw Bits Bits, feasible S id id ∧ feasible R id id ∧
      (∀ (x y : Bool) (n : ℕ) f,
        expected S id (pack [ones n, [x,y]]) f = V p false x y false n f) ∧
      (∀ (z m : Bool) (n : ℕ) f,
        expected R id (pack [ones n, [z], [m]]) f =
          V p true (if z then false else m) (if z then m else false) z n f)

-- A common cutoff for fixed input bits also works for arbitrary sequences.
lemma byBit {g : Bool → ℕ → ℝ} (h : ∀ i, negligible (g i)) (b : ℕ → Bool) :
    negligible (fun n => g (b n) n) := by
  intro k hk
  obtain ⟨u, hu⟩ := h false k hk
  obtain ⟨v, hv⟩ := h true k hk
  refine ⟨max u v, fun n hn => ?_⟩
  change g (b n) n ≤ _
  cases b n
  · exact hu n (le_trans (le_max_left _ _) hn)
  · exact hv n (le_trans (le_max_right _ _) hn)

lemma byTriple {g : Bool → Bool → Bool → ℕ → ℝ}
    (h : ∀ i j k, negligible (g i j k)) (x y z : ℕ → Bool) :
    negligible (fun n => g (x n) (y n) (z n) n) := by
  refine byBit (g := fun i n => g i (y n) (z n) n) ?_ x
  intro i
  refine byBit (g := fun j n => g i j (z n) n) ?_ y
  intro j
  exact byBit (h i j) z

lemma byViews {P Q : Bool → Bool → Bool → Law}
    (h : ∀ i j k, indistinguishable (P i j k) (Q i j k)) (x y z : ℕ → Bool) :
    indistinguishable (fun n => P (x n) (y n) (z n) n)
      (fun n => Q (x n) (y n) (z n) n) := by
  intro test ht a ha
  let score := fun n w => expected test id (pack [ones n, a n, w])
    (fun yes => if yes then (1 : ℝ) else 0)
  exact byTriple (g := fun i j k n => |P i j k n (score n) - Q i j k n (score n)|)
    (fun i j k => h i j k test ht a ha) x y z

-- Use the canonical simulations under the eight adjacent view comparisons.
lemma sameView (P : Law) : indistinguishable P P := by
  intro t _ a _ k _
  refine ⟨1, fun n _ => ?_⟩
  simp only [sub_self, abs_zero]
  positivity

lemma reverseView {P Q : Law} (h : indistinguishable P Q) : indistinguishable Q P := by
  intro t ht a ha k hk
  obtain ⟨M,hM⟩ := h t ht a ha k hk
  refine ⟨M, fun n hn => ?_⟩
  dsimp only
  rw [abs_sub_comm]
  exact hM n hn

lemma canonical (p : Protocol) (S R : Draw Bits Bits) :
    let V := fun (p : Protocol) (side x y z : Bool) (n : ℕ) (f : Bits → ℝ) =>
      averageRun p n [x,y] [z] fun a b r =>
        f (if side then pack [ones n, [z], b, r.transcript, r.bob]
           else pack [ones n, [x,y], a, r.transcript, r.alice])
    (∀ x y z : Bool, negligible (fun n => averageRun p n [x,y] [z]
      (fun _ _ r => if r.bob = [if z then y else x] then 0 else 1))) →
    (∀ x y, indistinguishable (V p false x y true) (V p false x y false)) →
    (∀ x, indistinguishable (V p true x true false) (V p true x false false)) →
    (∀ y, indistinguishable (V p true true y true) (V p true false y true)) →
    (∀ (x y : Bool) (n : ℕ) f, expected S id (pack [ones n, [x,y]]) f = V p false x y false n f) →
    (∀ (z m : Bool) (n : ℕ) f, expected R id (pack [ones n, [z], [m]]) f =
      V p true (if z then false else m) (if z then m else false) z n f) →
    transfer p S R := by
  intro V he ha hb₀ hb₁ hs hr
  let A := fun (x y : Bool) (n : ℕ) => expected S id (pack [ones n, [x,y]])
  let B := fun (z m : Bool) (n : ℕ) => expected R id (pack [ones n, [z], [m]])
  have sa (u v c : Bool) : indistinguishable (V p false u v c) (A u v) := by
    have H : A u v = V p false u v false := funext fun n => funext (hs u v n)
    rw [H]
    cases c
    · exact sameView _
    · exact ha u v
  have sb (u v c : Bool) : indistinguishable (V p true u v c) (B c (if c then v else u)) := by
    have H (z m : Bool) : B z m = V p true (if z then false else m) (if z then m else false) z :=
      funext fun n => funext (hr z m n)
    rw [H]
    cases c
    · cases v
      · exact sameView _
      · exact hb₀ u
    · cases u
      · exact sameView _
      · exact hb₁ v
  intro x y z
  exact ⟨byTriple (g := fun u v c n => averageRun p n [u,v] [c]
      (fun _ _ r => if r.bob = [if c then v else u] then 0 else 1)) he x y z,
    byViews (P := V p false) (Q := fun u v _ => A u v) sa x y z,
    byViews (P := V p true) (Q := fun u v c => B c (if c then v else u)) sb x y z⟩

-- Bound the whole change of an expectation by its largest single change.
lemma chainSpan (f : ℕ → ℝ) (m : ℕ) (e : ℝ) (h : ∀ i < m, |f i - f (i+1)| ≤ e) :
    |f 0 - f m| ≤ (m : ℝ) * e := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h₁ := ih (fun i hi => h i (by omega))
    have h₂ := h m (by omega)
    apply (abs_sub_le (f 0) (f m) (f (m+1))).trans
    push_cast
    linarith

lemma largestStep (m : ℕ → ℕ) (L : ℕ → ℕ → ℝ) :
    ∃ j : ℕ → ℕ, ∀ n, 0 < m n → j n < m n ∧
      |L n 0 - L n (m n)| ≤ (m n : ℝ) * |L n (j n) - L n (j n + 1)| := by
  have index (n : ℕ) : ∃ j : ℕ, 0 < m n → j < m n ∧
      |L n 0 - L n (m n)| ≤ (m n : ℝ) * |L n j - L n (j+1)| := by
    by_cases hn : 0 < m n
    · obtain ⟨j,hj,h⟩ := Finset.exists_max_image (Finset.range (m n))
        (fun i => |L n i - L n (i+1)|) ⟨0, Finset.mem_range.mpr hn⟩
      exact ⟨j, fun _ => ⟨Finset.mem_range.mp hj,
        chainSpan (L n) (m n) _ (fun i hi => h i (Finset.mem_range.mpr hi))⟩⟩
    · exact ⟨0, fun h => (hn h).elim⟩
  choose j hj using index
  exact ⟨j, hj⟩

lemma twoBlocks (a b c : ℝ) (n k D m : ℕ) (hn : 8 ≤ n) (hm : m ≤ n ^ D)
    (hl : |a-b| ≤ (m:ℝ) * (1 / (n:ℝ)^(k+D+1)))
    (hr : |b-c| ≤ (m:ℝ) * (1 / (n:ℝ)^(k+D+1))) :
    |a-c| ≤ 1 / (n:ℝ)^k := by
  have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hm' : (m:ℝ) ≤ (n:ℝ)^D := by exact_mod_cast hm
  have hb : (m:ℝ) * (1 / (n:ℝ)^(k+D+1)) ≤ 1 / (n:ℝ)^k / 2 := by
    apply (mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ 1 / (n:ℝ)^(k+D+1))).trans
    rw [pow_succ, pow_add]
    field_simp
    linarith
  exact (abs_sub_le a b c).trans (by linarith)

-- Choose a worst position for each size separately. The component tests
-- are fixed before using negligibility. The extra exponent absorbs both
-- the number of positions and the sum of the two blocks.
lemma hybrid (m : ℕ → ℕ) (D : ℕ) (hm : ∀ n ≥ 8, 0 < m n ∧ m n ≤ n^D)
    (P Q : Law) (U W : Bool → Law) (h : ∀ i, indistinguishable (U i) (W i)) :
  let T := {d : Draw Bits Bool // feasible d id (fun b => [b])} ×
    {a : ℕ → Bits // allowedAdvice a}
  let E := fun (P : Law) (t : T) (n : ℕ) =>
    P n (fun w => expected t.1.val id (pack [ones n, t.2.val n, w]) (fun b => if b then 1 else 0))
  (∀ t : T, ∃ L : Bool → ℕ → ℕ → ℝ,
    (∀ n, L false n 0 = E P t n ∧ L false n (m n) = L true n 0 ∧
          L true n (m n) = E Q t n) ∧
    ∀ (i : Bool) (j : ℕ → ℕ), ∃ u : T, ∀ n, j n < m n →
      L i n (j n) - L i n (j n + 1) = E (U i) u n - E (W i) u n) →
    indistinguishable P Q := by
  intro T E data test ht a ha k hk
  let t : T := (⟨test,ht⟩,⟨a,ha⟩)
  obtain ⟨L, ends, step⟩ := data t
  have block (i : Bool) : ∃ N, ∀ n ≥ N, 8 ≤ n →
      |L i n 0 - L i n (m n)| ≤ (m n:ℝ) * (1 / (n:ℝ)^(k+D+1)) := by
    obtain ⟨j,hj⟩ := largestStep m (L i)
    obtain ⟨u,hu⟩ := step i j
    obtain ⟨M,hM⟩ := h i u.1.val u.1.property u.2.val u.2.property (k+D+1) (by omega)
    refine ⟨M, fun n hmn hn => ?_⟩
    obtain ⟨hj₀,hj₁⟩ := hj n (hm n hn).1
    rw [hu n hj₀] at hj₁
    exact hj₁.trans (mul_le_mul_of_nonneg_left (hM n hmn) (Nat.cast_nonneg _))
  obtain ⟨B,hB⟩ := block false
  obtain ⟨C,hC⟩ := block true
  refine ⟨max 8 (max B C), fun n hn => ?_⟩
  obtain ⟨hn8,hn'⟩ := max_le_iff.mp hn
  obtain ⟨hnB,hnC⟩ := max_le_iff.mp hn'
  obtain ⟨left,mid,right⟩ := ends n
  change |E P t n - E Q t n| ≤ _
  rw [← left, ← right]
  apply twoBlocks _ (L true n 0) _ n k D (m n) hn8 (hm n hn8).2
  · rw [← mid]
    exact hB n hnB hn8
  · exact hC n hnC hn8

-- Weight outcomes i and j by inverse factors. On i <= j the weight
-- dominates one, including the tie. Summing gives two binomial powers.
lemma tiltedSum (m : ℕ) (a t : ℝ) :
    (∑ i ∈ Finset.range (m + 1),
      (a ^ i * (1 - a) ^ (m - i) * (m.choose i : ℝ)) * t ^ i) =
      (a * t + (1 - a)) ^ m := by
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_pow]
  ring

lemma compareCount (m : ℕ) (a b t : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) (ht : 1 ≤ t)
    (loss : ℕ → ℕ → ℝ)
    (hl : ∀ i j, loss i j ≤ if i ≤ j then 1 else 0) :
    (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
      (a ^ i * (1 - a) ^ (m - i) * (m.choose i : ℝ)) *
      (b ^ j * (1 - b) ^ (m - j) * (m.choose j : ℝ)) * loss i j) ≤
      ((a * t⁻¹ + (1 - a)) * (b * t + (1 - b))) ^ m := by
  rw [mul_pow, ← tiltedSum, ← tiltedSum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have ht0 : 0 < t := by linarith
  have hc : loss i j ≤ (t⁻¹) ^ i * t ^ j := by
    refine (hl i j).trans ?_
    split
    next h =>
      rw [inv_pow, ← div_eq_inv_mul]
      exact (one_le_div (by positivity : 0 < t ^ i)).mpr (pow_le_pow_right₀ ht h)
    next => positivity
  have h1 := sub_nonneg.mpr ha'
  have h2 := sub_nonneg.mpr hb'
  refine (mul_le_mul_of_nonneg_left hc (by positivity :
    0 ≤ (a ^ i * (1 - a) ^ (m - i) * (m.choose i : ℝ)) *
      (b ^ j * (1 - b) ^ (m - j) * (m.choose j : ℝ)))).trans ?_
  exact le_of_eq (by ring)

lemma gain (a b d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hd : 0 < d) (hd' : d ≤ 1) (gap : d ≤ a - b) :
    (a * (1+d/2)⁻¹ + (1-a)) * (b * (1+d/2) + (1-b)) ≤ 1 - d^2/8 := by
  have ht : 0 < 1+d/2 := by positivity
  have hba : b * (1-a) ≤ 1 := by nlinarith [mul_nonneg ha hb]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right gap hd.le,
    mul_le_mul_of_nonneg_right hba (sq_nonneg d),
    mul_le_mul_of_nonneg_right hd' (sq_nonneg d)]

-- The gap d permits the tilt 1 + d/2. Taking 8n/d^2 trials per block
-- bounds the error by exp (-n), with no division by n at size zero.
lemma amplifyGain (n k : ℕ) (a b : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (gap : 1 / ((n : ℝ) + 1) ^ k ≤ a - b)
    (m : ℕ) (hm : m = 8 * n * ((n+1) ^ k) ^ 2)
    (loss : ℕ → ℕ → ℝ)
    (hl : ∀ i j, loss i j ≤ if i ≤ j then 1 else 0) :
    (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
      (a ^ i * (1 - a) ^ (m - i) * (m.choose i : ℝ)) *
      (b ^ j * (1 - b) ^ (m - j) * (m.choose j : ℝ)) * loss i j) ≤
      Real.exp (-(n : ℝ)) := by
  let d := 1 / ((n : ℝ) + 1) ^ k
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 := by
    exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (one_le_pow₀ (by simp : (1:ℝ) ≤ (n:ℝ)+1)) |>.trans (by norm_num)
  refine (compareCount m a b (1+d/2) ha ha' hb hb' (by linarith) loss hl).trans ?_
  have hle : (a * (1+d/2)⁻¹ + (1-a)) * (b * (1+d/2) + (1-b)) ≤
      Real.exp (-(d^2/8)) := by
    apply (gain a b d ha hb hb' hd hd' gap).trans
    linarith [Real.add_one_le_exp (-(d^2/8))]
  have h1 := sub_nonneg.mpr ha'
  have h2 := sub_nonneg.mpr hb'
  refine (pow_le_pow_left₀ (by positivity) hle m).trans ?_
  rw [← Real.exp_nat_mul]
  apply le_of_eq
  congr 1
  rw [hm]
  unfold d
  push_cast
  field_simp

lemma expTail {f : ℕ → ℝ} {N : ℕ}
    (h : ∀ n ≥ N, f n ≤ Real.exp (-(n : ℝ))) : negligible f := by
  intro k _
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨max (max N M) 1, fun n hn => ?_⟩
  obtain ⟨hNM,hn1⟩ := max_le_iff.mp hn
  obtain ⟨hnN,hnM⟩ := max_le_iff.mp hNM
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn1
  apply (h n hnN).trans
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (hM n hnM).le

lemma meanUnit {m : ℕ} {f : Bits → ℝ}
    (hf : ∀ s, 0 ≤ f s ∧ f s ≤ 1) : 0 ≤ uniformMean m f ∧ uniformMean m f ≤ 1 := by
  unfold uniformMean
  constructor
  · exact div_nonneg (Finset.sum_nonneg (fun _ _ => (hf _).1)) (by positivity)
  · rw [div_le_iff₀ (by positivity), one_mul]
    calc
      _ ≤ ∑ _ : Fin m → Bool, (1:ℝ) := Finset.sum_le_sum fun _ _ => (hf _).2
      _ = _ := by simp

lemma hitUnit (p : Protocol) (n : ℕ) (x y : Bits) :
    let a := averageRun p n x y (fun _ _ r => if r.bob = [true] then 1 else 0)
    0 ≤ a ∧ a ≤ 1 := by
  apply meanUnit
  intro a
  apply meanUnit
  intro b
  dsimp only
  split <;> norm_num

-- Swapping the two blocks reverses the intended output. Charge ties to
-- the error bound in either orientation.
lemma countError (n k : ℕ) (a : Bool → ℝ)
    (h : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (gap : 1 / ((n : ℝ) + 1) ^ k ≤ a true - a false)
    (m : ℕ) (hm : m = 8 * n * ((n + 1) ^ k) ^ 2) (x : Bool) :
    let B := fun (u : Bool) (i : ℕ) => (a u)^i * (1 - a u)^(m-i) * (m.choose i : ℝ)
    (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
      B x i * B (!x) j * (if [decide (j < i)] = [x] then 0 else 1)) ≤
      Real.exp (-(n : ℝ)) := by
  have htail := amplifyGain n k (a true) (a false) (h true).1 (h true).2
    (h false).1 (h false).2 gap m hm
  dsimp only
  cases x
  · rw [Finset.sum_comm]
    refine le_trans ?_ (htail (fun i j => if [decide (i < j)] = [false] then 0 else 1) ?_)
    · apply le_of_eq
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_comm (_ * _ * _) (_ * _ * _)]
      rfl
    · intro i j
      by_cases hij : i < j
      · simp [hij,hij.le]
      · simp [hij]
        split <;> norm_num
  · refine htail (fun i j => if [decide (j < i)] = [true] then 0 else 1) ?_
    intro i j
    by_cases hij : j < i
    · simp [hij, not_le.mpr hij]
    · simp [hij, le_of_not_gt hij]

-- Compare the bit with its complement. Use that comparison independently
-- for each input slot, with the switch on exactly in the selected slot.
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_tcs500_6549_oblivious_transfer_from_public_key_encry.main := by
  intro weak compare pair simulate h
  let V := fun (p : Protocol) (side x y z : Bool) (n : ℕ) (f : Bits → ℝ) =>
    averageRun p n [x,y] [z] fun a b r =>
      f (if side then pack [ones n, [z], b, r.transcript, r.bob]
         else pack [ones n, [x,y], a, r.transcript, r.alice])
  let A := fun (p : Protocol) (x z : Bool) (n : ℕ) =>
    averageRun p n [x,false] [z] (fun _ _ r => if r.bob = [true] then 1 else 0)
  obtain ⟨p, pe, pw, hpA, hpB, k, N, gap⟩ := weak h
  let d : Budget := ⟨8, k * 2⟩
  obtain ⟨q, qe, qw, hist, hq⟩ := compare p pe pw d
  let X := fun (x y i : Bool) => if i then y else x
  let Y := fun (x y i : Bool) => !(X x y i)
  let Z := fun (z i : Bool) => decide (i = z)
  obtain ⟨r, re, rwf, readout, hv⟩ := pair q qe qw X Y Z
  obtain ⟨S, R, fs, fr, hs, hr⟩ := simulate r re rwf
  have size (n : ℕ) (hn : 8 ≤ n) : 0 < n * d.atSize n ∧ n * d.atSize n ≤ n^(2+2*(k*2)) := by
    simp only [d, Budget.atSize]
    constructor
    · have : 0 < n := by omega
      positivity
    · rw [← mul_assoc, pow_add, pow_mul n 2 (k*2)]
      have hn2 : n * 8 ≤ n^2 := by simpa [pow_two] using Nat.mul_le_mul_left n hn
      have hn1 : n + 1 ≤ n^2 := by omega
      exact Nat.mul_le_mul hn2 (Nat.pow_le_pow_left hn1 _)
  have qcomp (b x y z x' y' z' : Bool) (same : if b then z = z' else x = x' ∧ y = y')
      (h₀ : indistinguishable (V p b x false z) (V p b x' false z'))
      (h₁ : indistinguishable (V p b y false z) (V p b y' false z')) :
      indistinguishable (V q b x y z) (V q b x' y' z') := by
    refine hybrid (fun n => n * d.atSize n) (2+2*(k*2)) size _ _
      (fun i => V p b (if i then y else x) false z)
      (fun i => V p b (if i then y' else x') false z') ?_ (hq b x y z x' y' z' same)
    intro i
    cases i
    · exact h₀
    · exact h₁
  have rcomp (b x y z x' y' z' : Bool) (same : if b then z = z' else x = x' ∧ y = y')
      (h' : ∀ i, indistinguishable (V q b (X x y i) (Y x y i) (Z z i))
        (V q b (X x' y' i) (Y x' y' i) (Z z' i))) :
      indistinguishable (V r b x y z) (V r b x' y' z') := by
    refine hybrid (fun _ => 1) 0 (by simp) _ _
      (fun i => V q b (X x y i) (Y x y i) (Z z i))
      (fun i => V q b (X x' y' i) (Y x' y' i) (Z z' i)) h' ?_
    intro t
    obtain ⟨L, ends, step⟩ := hv b x y z x' y' z' same t
    refine ⟨L, ends, fun i j => ?_⟩
    obtain ⟨u,hu⟩ := step i
    refine ⟨u, fun n hn => ?_⟩
    have hj : j n = 0 := by omega
    rw [hj]
    exact hu n
  have aq (x : Bool) : indistinguishable (V q false x (!x) true) (V q false x (!x) false) :=
    qcomp false x (!x) true x (!x) false (by simp) (hpA x) (hpA (!x))
  have bq : indistinguishable (V q true true false false) (V q true false true false) :=
    qcomp true true false false false true false (by simp) hpB (reverseView hpB)
  refine ⟨r, S, R, re, fs, fr, rwf, canonical r S R ?_ ?_ ?_ ?_ hs hr⟩
  · intro x y z
    apply expTail (N := N)
    intro n hn
    let m := n * d.atSize n
    have hm : m = 8 * n * ((n + 1) ^ k) ^ 2 := by
      simp only [m, d, Budget.atSize, pow_mul]
      ring
    let u := X x y z
    let F := fun w : Bits => if w = [u] then (0:ℝ) else 1
    change averageRun r n [x,y] [z] (fun _ _ t => F t.bob) ≤ _
    rw [readout x y z n F, show Z z z = true by simp [Z], hist]
    exact countError n k (fun i => A p i true n)
      (fun i => hitUnit p n [i,false] [true]) (gap n hn) m hm u
  · intro x y
    refine rcomp false x y true x y false (by simp) ?_
    intro i
    cases i
    · exact reverseView (aq x)
    · exact aq y
  · intro x
    refine rcomp true x true false x false false (by simp) ?_
    intro i
    cases i
    · exact sameView _
    · exact bq
  · intro y
    refine rcomp true true y true false y true (by simp) ?_
    intro i
    cases i
    · exact bq
    · exact sameView _

end OMA.R_tcs500_6549_oblivious_transfer_from_public_key_encry_R1
