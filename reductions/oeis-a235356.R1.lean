import OMAStatements.S_oeis_a235356

-- Reduction oeis-a235356.R1 of A235356: Primes of the form q(m) + 1 with m - 1 and m + 1 both prime, where q(.) is the strict partition function (A000009).
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a235356_R1

open OMA.S_oeis_a235356
open scoped Classical

/- On the block [4^k, 4^(k+1)), the weight 4 k^2 / 2^k normalizes a
count on the scale 2^k / k^2. This is the scale suggested by two prime
densities of order 1/k and one of order 1/2^k. No density heuristic
is used as a theorem.

The lower bound allows all three entries to be composite. Each upper
bound counts only products of two primes in one specified coordinate,
with a weaker test on the other two. The estimates concern cumulative
weights, so individual blocks can be empty or have unusually many
products. The slopes 9 and 3 + 3 + 3 cancel. Unbounded excess then
forces prime triples outside any fixed initial interval. -/

/-- A lower estimate for sifted triples. The cutoff on each coordinate n
is n^(4/9). It allows two prime factors, even a repeated one. -/
def H1 : Prop :=
  let sift (n : ℕ) := n ^ 4 < n.minFac ^ 9
  ∀ D : ℚ, ∃ K : ℕ, 9 * (K : ℚ) + D <
    ∑ k ∈ Finset.range K, (4 * (k : ℚ) ^ 2 / 2 ^ k) *
      ((Finset.Ico (4 ^ k) (4 ^ (k + 1))).filter fun m : ℕ =>
        6 ∣ m ∧ sift (m - 1) ∧ sift (m + 1) ∧ sift (q m + 1)).card

/-- Upper estimate for products of two primes at the lower neighbor.
The two other coordinates only need to pass the cutoff n^(2/5). -/
def H2 : Prop :=
  let loose (n : ℕ) := n ^ 2 < n.minFac ^ 5
  let pair (n : ℕ) := ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ r ∧ r ^ 4 < p ^ 5 ∧ n = p * r
  ∃ A : ℚ, ∀ K : ℕ,
    (∑ k ∈ Finset.range K, (4 * (k : ℚ) ^ 2 / 2 ^ k) *
      ((Finset.Ico (4 ^ k) (4 ^ (k + 1))).filter fun m : ℕ =>
        6 ∣ m ∧ pair (m - 1) ∧ loose (m + 1) ∧ loose (q m + 1)).card) ≤ 3 * (K : ℚ) + A

/-- Upper estimate for products of two primes at the upper neighbor. -/
def H3 : Prop :=
  let loose (n : ℕ) := n ^ 2 < n.minFac ^ 5
  let pair (n : ℕ) := ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ r ∧ r ^ 4 < p ^ 5 ∧ n = p * r
  ∃ A : ℚ, ∀ K : ℕ,
    (∑ k ∈ Finset.range K, (4 * (k : ℚ) ^ 2 / 2 ^ k) *
      ((Finset.Ico (4 ^ k) (4 ^ (k + 1))).filter fun m : ℕ =>
        6 ∣ m ∧ loose (m - 1) ∧ pair (m + 1) ∧ loose (q m + 1)).card) ≤ 3 * (K : ℚ) + A

/-- Upper estimate for products of two primes at the shifted partition value. -/
def H4 : Prop :=
  let loose (n : ℕ) := n ^ 2 < n.minFac ^ 5
  let pair (n : ℕ) := ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ r ∧ r ^ 4 < p ^ 5 ∧ n = p * r
  ∃ A : ℚ, ∀ K : ℕ,
    (∑ k ∈ Finset.range K, (4 * (k : ℚ) ^ 2 / 2 ^ k) *
      ((Finset.Ico (4 ^ k) (4 ^ (k + 1))).filter fun m : ℕ =>
        6 ∣ m ∧ loose (m - 1) ∧ loose (m + 1) ∧ pair (q m + 1)).card) ≤ 3 * (K : ℚ) + A

/-- Count partitions into two different parts by their smaller part. -/
lemma q_lower (k m : ℕ) (hm : 2 * k < m) : k ≤ q m := by
  let f : Fin k → Nat.Partition m := fun i =>
    { parts := {i.val + 1, m - (i.val + 1)}
      parts_pos := by
        intro a ha
        simp at ha
        omega
      parts_sum := by simp; omega }
  have good : ∀ i, f i ∈ Nat.Partition.distincts m := by
    intro i
    simp [Nat.Partition.distincts, f]
    omega
  let g : Fin k → ↥(Nat.Partition.distincts m) := fun i => ⟨f i, good i⟩
  have hinj : Function.Injective g := by
    intro i j he
    have h : f i = f j := congrArg Subtype.val he
    have hx : i.val + 1 ∈ (f i).parts := by simp [f]
    rw [h] at hx
    simp [f] at hx
    apply Fin.ext
    omega
  simpa [q] using Fintype.card_le_of_injective g hinj

/-- Unbounded indices give unbounded output even without strict monotonicity. -/
lemma from_indices (h : ∀ k : ℕ, ∃ m > k,
    (m - 1).Prime ∧ (m + 1).Prime ∧ (q m + 1).Prime) : Set.Infinite {p : ℕ | T p} := by
  apply Set.infinite_iff_exists_gt.mpr
  intro k
  obtain ⟨m, hm, hl, hr, hq⟩ := h (2 * k)
  exact ⟨q m + 1, ⟨hq, m, hl, hr, rfl⟩, Nat.lt_succ_of_le (q_lower k m hm)⟩

/-- A third prime factor would violate the least-factor bound. -/
lemma rough_split (n : ℕ) (hn : 2 ≤ n) (h : n < n.minFac ^ 3)
    (hc : ¬ n.Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ r ∧ n = p * r ∧ p = n.minFac := by
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  obtain ⟨r, hr⟩ := Nat.minFac_dvd n
  have hr2 : 2 ≤ r := by
    have := (Nat.not_prime_iff_minFac_lt hn).mp hc
    by_contra! hl
    interval_cases r <;> simp only [Nat.mul_zero, Nat.mul_one] at hr <;> omega
  have hl : n.minFac ≤ r := Nat.minFac_le_of_dvd hr2 ⟨n.minFac, hr.trans (Nat.mul_comm ..)⟩
  refine ⟨_, r, hp, ?_, hl, hr, rfl⟩
  by_contra hrc
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < r) hrc
  have hd : r ∣ n := ⟨n.minFac, hr.trans (Nat.mul_comm ..)⟩
  have hpr := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : r ≠ 1)).two_le
    ((Nat.minFac_dvd r).trans hd)
  have hp2 : n.minFac ^ 2 ≤ r := le_trans (Nat.pow_le_pow_left hpr 2) hsq
  have hk := Nat.mul_le_mul_left n.minFac hp2
  rw [← hr, ← pow_succ'] at hk
  exact (Nat.not_le_of_lt h) hk

/-- Loosen the cutoff on the two coordinates not being factored. -/
lemma relax {n : ℕ} (h : n ^ 4 < n.minFac ^ 9) :
    n ^ 2 < n.minFac ^ 5 ∧ n < n.minFac ^ 3 := by
  have hp : 0 < n.minFac := Nat.minFac_pos n
  have aux : n ^ 2 < n.minFac ^ 5 := by
    by_contra! hh
    have hs := Nat.pow_le_pow_left hh 2
    rw [← pow_mul, ← pow_mul] at hs
    exact (Nat.not_le_of_lt h) ((Nat.pow_le_pow_right hp (by decide : 9 ≤ 5 * 2)).trans hs)
  refine ⟨aux, ?_⟩
  by_contra! hh
  have hs := Nat.pow_le_pow_left hh 2
  rw [← pow_mul] at hs
  exact (Nat.not_le_of_lt aux) ((Nat.pow_le_pow_right hp (by decide : 5 ≤ 3 * 2)).trans hs)

/-- Includes squares. A composite passing the stronger cutoff is
a product of two primes in a restricted range. -/
lemma balanced {n : ℕ} (hn : 2 ≤ n) (h : n ^ 4 < n.minFac ^ 9)
    (hc : ¬ n.Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ r ∧ r ^ 4 < p ^ 5 ∧ n = p * r := by
  obtain ⟨p, r, hp, hr, hle, he, hf⟩ := rough_split n hn (relax h).2 hc
  refine ⟨p, r, hp, hr, hle, ?_, he⟩
  have hs : (p * r) ^ 4 < p ^ 9 := by rw [← he, hf]; exact h
  rw [mul_pow, show p ^ 9 = p ^ 4 * p ^ 5 from pow_add p 4 5] at hs
  by_contra! hh
  exact (Nat.not_le_of_lt hs) (Nat.mul_le_mul_left _ hh)

/-- Unbounded excess in the lower count survives all three losses and
the deletion of any finite number of initial blocks. -/
lemma escape (s a b c : ℕ → Finset ℕ) (w : ℕ → ℚ) (hw : ∀ k, 0 ≤ w k)
    (hs : ∀ D : ℚ, ∃ K : ℕ, 9 * (K : ℚ) + D <
      ∑ k ∈ Finset.range K, w k * (s k).card)
    (ha : ∃ A : ℚ, ∀ K : ℕ, (∑ k ∈ Finset.range K, w k * (a k).card) ≤ 3 * (K : ℚ) + A)
    (hb : ∃ A : ℚ, ∀ K : ℕ, (∑ k ∈ Finset.range K, w k * (b k).card) ≤ 3 * (K : ℚ) + A)
    (hc : ∃ A : ℚ, ∀ K : ℕ, (∑ k ∈ Finset.range K, w k * (c k).card) ≤ 3 * (K : ℚ) + A)
    (N : ℕ) :
    ∃ k ≥ N, ∃ m ∈ s k, m ∉ a k ∧ m ∉ b k ∧ m ∉ c k := by
  obtain ⟨A, ha⟩ := ha
  obtain ⟨B, hb⟩ := hb
  obtain ⟨C, hc⟩ := hc
  obtain ⟨K, hK⟩ := hs (A + B + C + ∑ k ∈ Finset.range N, w k * (s k).card)
  by_contra! h
  have hpt (k : ℕ) :
      w k * (s k).card ≤ (if k < N then w k * (s k).card else 0) +
        w k * (a k).card + w k * (b k).card + w k * (c k).card := by
    have hwk := hw k
    split
    · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
        (le_add_of_nonneg_right (by positivity)) (by positivity)) (by positivity)
    · rename_i hk
      have sub : s k ⊆ a k ∪ b k ∪ c k := by
        intro m hm
        simp only [Finset.mem_union]
        by_cases h₁ : m ∈ a k
        · exact .inl (.inl h₁)
        by_cases h₂ : m ∈ b k
        · exact .inl (.inr h₂)
        exact .inr (h k (by omega) m hm h₁ h₂)
      have hcard : (s k).card ≤ (a k).card + (b k).card + (c k).card :=
        (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      rw [zero_add, ← mul_add, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ hwk
      exact_mod_cast hcard
  have early : (∑ k ∈ Finset.range K, if k < N then w k * (s k).card else 0)
      ≤ ∑ k ∈ Finset.range N, w k * (s k).card := by
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
    · intro k _ _
      exact mul_nonneg (hw k) (by positivity)
  have hsum := Finset.sum_le_sum (s := Finset.range K) (fun k _ => hpt k)
  simp only [Finset.sum_add_distrib] at hsum
  linarith only [hK, early, hsum, ha K, hb K, hc K]

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a235356.main := by
  intro hs ha hb hc
  apply from_indices
  intro N
  let sift (n : ℕ) := n ^ 4 < n.minFac ^ 9
  let loose (n : ℕ) := n ^ 2 < n.minFac ^ 5
  let pair (n : ℕ) := ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ r ∧ r ^ 4 < p ^ 5 ∧ n = p * r
  let block (k : ℕ) := Finset.Ico (4 ^ k : ℕ) (4 ^ (k + 1))
  let s (k : ℕ) := (block k).filter fun m =>
    6 ∣ m ∧ sift (m - 1) ∧ sift (m + 1) ∧ sift (q m + 1)
  let a (k : ℕ) := (block k).filter fun m =>
    6 ∣ m ∧ pair (m - 1) ∧ loose (m + 1) ∧ loose (q m + 1)
  let b (k : ℕ) := (block k).filter fun m =>
    6 ∣ m ∧ loose (m - 1) ∧ pair (m + 1) ∧ loose (q m + 1)
  let c (k : ℕ) := (block k).filter fun m =>
    6 ∣ m ∧ loose (m - 1) ∧ loose (m + 1) ∧ pair (q m + 1)
  obtain ⟨k, hk, m, hm, h₁, h₂, h₃⟩ :=
    escape s a b c (fun k => 4 * (k : ℚ) ^ 2 / 2 ^ k) (by intro k; positivity) hs ha hb hc N
  obtain ⟨hblock, hd, hl, hr, hq⟩ := Finset.mem_filter.mp hm
  have hmk : k < m := (Nat.lt_pow_self (by decide : 1 < 4)).trans_le
    (Finset.mem_Ico.mp hblock).1
  have hm6 := Nat.le_of_dvd (by omega : 0 < m) hd
  have hq1 := q_lower 1 m (by omega)
  have l := (relax hl).1
  have r := (relax hr).1
  have u := (relax hq).1
  refine ⟨m, hk.trans_lt hmk, ?_, ?_, ?_⟩
  · by_contra hn
    exact h₁ (Finset.mem_filter.mpr ⟨hblock, hd, balanced (by omega) hl hn, r, u⟩)
  · by_contra hn
    exact h₂ (Finset.mem_filter.mpr ⟨hblock, hd, l, balanced (by omega) hr hn, u⟩)
  · by_contra hn
    exact h₃ (Finset.mem_filter.mpr ⟨hblock, hd, l, r, balanced (by omega) hq hn⟩)

end OMA.R_oeis_a235356_R1
