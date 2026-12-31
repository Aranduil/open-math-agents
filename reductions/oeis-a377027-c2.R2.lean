import OMAStatements.S_oeis_a377027_c2

/-!
# A377027: prime divisors that have yet to appear as values

Source: https://oeis.org/A377027
Credit: @retiredrats

For a prefix let S be its set of values and P the union of their prime
divisors. Weight a prime p by 1/√p. H1 forces large total weight from a
doubling argument and the squarefree kernel of each value. H2 propagates
unbounded prime values through the first-occurrence rule.

The open condition H3 concerns only P minus S. It permits missing primes
and needs the bound only along a subsequence. It requires neither a
positive density of ones nor an asymptotic formula for any frequency.
-/

namespace OMA.R_oeis_a377027_c2_R2

open OMA.S_oeis_a377027_c2 Finset

def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA377027 a → ∀ k : ℕ,
    let S := (Icc 1 (2^(16*(k+1)))).image a
    2*(k:ℝ) ≤ ∑ p ∈ S.biUnion Nat.primeFactors, (Real.sqrt p)⁻¹

def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA377027 a →
    (∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ j : ℕ, 1 ≤ j ∧ a j = p) →
    ∀ m : ℕ, 1 ≤ m → {i : ℕ | 1 ≤ i ∧ a i = m}.Infinite

def H3 : Prop :=
  ∀ a : ℕ → ℕ, IsA377027 a → ∀ B : ℕ, ∃ k : ℕ, B < k ∧
    let S := (Icc 1 (2^(16*(k+1)))).image a
    ∑ p ∈ S.biUnion Nat.primeFactors \ S, (Real.sqrt p)⁻¹ ≤ (k:ℝ)

theorem count_pos {a : ℕ → ℕ} {i : ℕ} (hi : 1 ≤ i) : 1 ≤ count a i (a i) :=
  Finset.card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_Icc.mpr ⟨hi,le_rfl⟩, rfl⟩⟩

theorem count_le (a : ℕ → ℕ) (n x : ℕ) : count a n x ≤ n := by
  unfold count
  exact card_filter_le _ _ |>.trans (by simp)

theorem step {a : ℕ → ℕ} (ha : IsA377027 a) (i : ℕ) (hi : 1 ≤ i) :
    (count a i (a i) = 1 → a (i+1) = a (a i)) ∧
    (2 ≤ count a i (a i) → count a i (a i) * a i ≤ i →
      a (i+1) = count a i (a i) * a i) ∧
    (2 ≤ count a i (a i) → i < count a i (a i) * a i → a (i+1) = 1) := by
  simpa only [Nat.add_sub_cancel, Nat.lt_succ_iff, Nat.succ_le_iff] using ha.2 (i+1) (by omega)

theorem basic {a : ℕ → ℕ} (ha : IsA377027 a) (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ a n ∧ a n ≤ n ∧ (2 ≤ n → a n < n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n = 1
    · subst n; rw [ha.1]; omega
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hi : 1 ≤ i := by omega
    obtain ⟨h₁,h₂,_⟩ := ih i (by omega) hi
    have r := step ha i hi
    have hp := count_pos (a:=a) hi
    by_cases hc : count a i (a i) = 1
    · rw [r.1 hc]
      have := ih (a i) (by omega) h₁
      omega
    have ht : 2 ≤ count a i (a i) := by omega
    by_cases hm : count a i (a i) * a i ≤ i
    · rw [r.2.1 ht hm]
      have := Nat.mul_le_mul ht h₁
      omega
    · rw [r.2.2 ht (by omega)]
      omega

theorem count_next (a : ℕ → ℕ) (i x : ℕ) :
    count a (i+1) x = count a i x + if a (i+1) = x then 1 else 0 := by
  unfold count
  rw [show Icc 1 (i+1) = insert (i+1) (Icc 1 i) by
    ext j; simp only [mem_Icc,mem_insert]; omega, filter_insert]
  split <;> simp_all

theorem rank_ones {a : ℕ → ℕ} (ha : IsA377027 a) (i : ℕ)
    (hi : 1 ≤ i) (h : a i = 1) : a (i+1) = count a i 1 := by
  have hp := count_pos (a:=a) hi
  have r := step ha i hi
  rw [h] at hp r
  by_cases e : count a i 1 = 1
  · rw [r.1 e,ha.1,e]
  · rw [r.2.1 (by omega) (by simpa using count_le a i 1),mul_one]

theorem seen {a : ℕ → ℕ} (ha : IsA377027 a) (n m : ℕ) (hm : 1 ≤ m)
    (h : m ≤ count a n 1) : ∃ j : ℕ, 1 ≤ j ∧ j ≤ n+1 ∧ a j = m := by
  induction n with
  | zero => simp [count] at h; omega
  | succ n ih =>
    by_cases e : m ≤ count a n 1
    · obtain ⟨j,hj,b,r⟩ := ih e
      exact ⟨j,hj,by omega,r⟩
    have hh := count_next a n 1
    have hx : a (n+1) = 1 := by split at hh <;> omega
    rw [if_pos hx] at hh
    exact ⟨n+1+1, by omega, le_rfl, by rw [rank_ones ha _ (by omega) hx]; omega⟩

private theorem extract (a : ℕ → ℕ) (B n : ℕ)
    (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p)
    (S P : Finset ℕ) (hv : S = (Icc 1 n).image a) (hp : P = S.biUnion Nat.primeFactors)
    (gap : (∑ p ∈ P \ S, f p) + (∑ p ∈ range (B+1), f p) < ∑ p ∈ P, f p) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ j : ℕ, 1 ≤ j ∧ a j = p := by
  by_contra! no
  have sub : P ∩ S ⊆ range (B+1) := by
    intro p hpin
    obtain ⟨e,g⟩ := mem_inter.mp hpin
    rw [hp] at e
    rw [hv] at g
    obtain ⟨v,_,hv''⟩ := mem_biUnion.mp e
    obtain ⟨j,hj,hv'⟩ := mem_image.mp g
    by_contra hh
    have hbp : B < p := by simp at hh; omega
    exact no p hbp (Nat.mem_primeFactors.mp hv'').1 j (mem_Icc.mp hj).1 hv'
  have hsum := sum_le_sum_of_subset_of_nonneg (f:=f) sub
    (fun p _ _ => hf p)
  have e : (∑ p ∈ P \ S, f p) + ∑ p ∈ P ∩ S, f p = ∑ p ∈ P, f p := by
    rw [← sum_union (by exact disjoint_left.mpr fun x hx hx' =>
      (mem_sdiff.mp hx).2 (mem_inter.mp hx').2 : Disjoint (P \ S) (P ∩ S))]
    have eqn : (P \ S) ∪ (P ∩ S) = P := by ext i; simp; tauto
    rw [eqn]
  linarith only [hsum,gap,e]

private theorem finish (a : ℕ → ℕ) (n B k b : ℕ) (hk : b < k)
    (hb : (∑ p ∈ range (B+1), (Real.sqrt p)⁻¹) < (b:ℝ)) :
    let S := (Icc 1 n).image a
    let P := S.biUnion Nat.primeFactors
    2*(k:ℝ) ≤ (∑ p ∈ P, (Real.sqrt p)⁻¹) →
    (∑ p ∈ P \ S, (Real.sqrt p)⁻¹) ≤ (k:ℝ) →
    ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ j : ℕ, 1 ≤ j ∧ a j = p := by
  intro S P allP miss
  refine extract a B n (fun p => (Real.sqrt p)⁻¹) (fun p => by positivity) S P rfl rfl ?_
  have hbk : (b:ℝ) < k := by exact_mod_cast hk
  linarith only [allP,miss,hb,hbk]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a377027_c2.main := by
  intro h₁ h₂ h₃ a ha
  apply h₂ a ha
  intro B
  let f := fun p : ℕ => (Real.sqrt p)⁻¹
  obtain ⟨b,hb⟩ := exists_nat_gt (∑ p ∈ range (B+1), f p)
  obtain ⟨k,hk,h⟩ := h₃ a ha b
  exact finish a (2^(16*(k+1))) B k b hk hb (h₁ a ha k) h

end OMA.R_oeis_a377027_c2_R2
