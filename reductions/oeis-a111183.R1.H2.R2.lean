import OMAReductions.R_oeis_a111183_R1
import Mathlib

-- Credit: @xiao212o
-- Count arbitrary prime pairs. No input hypothesis asks for consecutive primes.
-- The two losses are prime ranks and the presence of an interior prime.
namespace OMA.R_oeis_a111183_R1_H2_R2

/-- A pair lower bound along an unbounded sequence of cutoffs.
The constant may depend on the shift. -/
def H1 : Prop :=
  ∀ k : ℕ, 22 ≤ k → ∃ C : ℕ, ∀ B : ℕ, ∃ N ≥ B,
    N < C * (Nat.log 2 N)^2 *
      ((Finset.Icc 3 N).filter (fun p => p.Prime ∧ (p + 2*k).Prime)).card

/-- Pairs whose lower endpoint has a prime successor rank are sparse
on the pair scale. Use the rank of the immediate successor even when
that successor is not the upper endpoint. -/
def H2 : Prop :=
  ∀ k : ℕ, 22 ≤ k → ∀ C : ℕ, ∃ B : ℕ, ∀ N ≥ B,
    C * (Nat.log 2 N)^2 *
      ((Finset.Icc 3 N).filter (fun p => p.Prime ∧ (p + 2*k).Prime ∧
        (Nat.count Nat.Prime p + 2).Prime)).card ≤ N

/-- A separate upper-bound sieve problem for each fixed triple.
No uniformity in the interior shift or either gap is needed. -/
def H3 : Prop :=
  ∀ k : ℕ, 22 ≤ k → ∀ h : ℕ, 0 < h → h < 2*k →
    ∀ C : ℕ, ∃ B : ℕ, ∀ N ≥ B,
      C * (Nat.log 2 N)^2 *
        ((Finset.Icc 3 N).filter (fun p => p.Prime ∧ (p + 2*k).Prime ∧ (p + h).Prime)).card ≤ N

lemma uniform_cutoff (S : Finset ℕ) (P : ℕ → ℕ → Prop)
    (h : ∀ i ∈ S, ∃ B : ℕ, ∀ N ≥ B, P i N) :
    ∃ B : ℕ, ∀ N ≥ B, ∀ i ∈ S, P i N := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨b,hb⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨c,hc⟩ := ih (fun i hi => h i (Finset.mem_insert.mpr (Or.inr hi)))
    refine ⟨b+c, ?_⟩
    intro N hN i hi
    rcases Finset.mem_insert.mp hi with e|e
    · subst i
      exact hb N (by omega)
    · exact hc N (by omega) i e

lemma extract_pair (s T : Finset ℕ) (bad : ℕ → Finset ℕ) (W N : ℕ)
    (ht : 0 < T.card) (big : N < W * s.card)
    (small : ∀ i ∈ T, T.card * W * (bad i).card ≤ N) :
    ∃ p ∈ s, ∀ i ∈ T, p ∉ bad i := by
  by_contra! no
  have sub : s ⊆ T.biUnion bad := by
    intro p hp
    obtain ⟨i,hi,hb⟩ := no p hp
    exact Finset.mem_biUnion.mpr ⟨i,hi,hb⟩
  have le : s.card ≤ ∑ i ∈ T, (bad i).card :=
    (Finset.card_le_card sub).trans (by apply Finset.card_biUnion_le)
  have bound : T.card * W * s.card ≤ T.card * N := by
    calc
      _ ≤ T.card * W * ∑ i ∈ T, (bad i).card := Nat.mul_le_mul_left _ le
      _ = ∑ i ∈ T, T.card * W * (bad i).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _i ∈ T, N := Finset.sum_le_sum small
      _ = _ := by simp
  rw [Nat.mul_assoc] at bound
  exact (Nat.mul_lt_mul_of_pos_left big ht).not_ge bound

lemma consecutive (p d : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hd : 0 < d)
    (hq : (p+d).Prime) (rank : ¬ (Nat.count Nat.Prime p + 2).Prime)
    (interior : ∀ h : ℕ, 0 < h → h < d → ¬ (p+h).Prime) :
    ∃ x : ℕ, 2 ≤ x ∧ ¬ (x + 1).Prime ∧
      (Nat.nth Nat.Prime x : ℤ) - (Nat.nth Nat.Prime (x - 1) : ℤ) = (d : ℤ) := by
  have left := Nat.nth_count hp
  have pos : 0 < Nat.count Nat.Prime p := by
    by_contra! e
    rw [show Nat.count Nat.Prime p = 0 by omega, Nat.nth_prime_zero_eq_two] at left
    omega
  have counts (j : ℕ) (hj : j < d) :
      Nat.count Nat.Prime (p+j+1) = Nat.count Nat.Prime p + 1 := by
    induction j with
    | zero => simp [Nat.count_succ, hp]
    | succ j ih =>
      have no := interior (j+1) (by omega) hj
      rw [Nat.count_succ, if_neg no, Nat.add_zero]
      exact ih (by omega)
  have eq := counts (d-1) (by omega)
  rw [show p+(d-1)+1 = p+d by omega] at eq
  have right := Nat.nth_count hq
  rw [eq] at right
  refine ⟨Nat.count Nat.Prime p + 1, by omega, rank, ?_⟩
  rw [Nat.add_sub_cancel, left, right]
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a111183_R1.H2 := by
  intro lower ranks triples k hk
  obtain ⟨C,hC⟩ := lower k hk
  let T := Finset.range (2*k)
  let s := fun N : ℕ => (Finset.Icc 3 N).filter (fun p => p.Prime ∧ (p+2*k).Prime)
  let bad := fun i N : ℕ => (Finset.Icc 3 N).filter (fun p => p.Prime ∧
    (p+2*k).Prime ∧ (if i = 0 then Nat.count Nat.Prime p + 2 else p+i).Prime)
  have bounds (i : ℕ) (hi : i ∈ T) : ∃ B : ℕ, ∀ N ≥ B,
      T.card * C * (Nat.log 2 N)^2 * (bad i N).card ≤ N := by
    by_cases ez : i = 0
    · subst i
      simpa [bad] using ranks k hk (T.card * C)
    · have lt : i < 2*k := Finset.mem_range.mp hi
      simpa only [bad, if_neg ez] using triples k hk i (by omega) lt (T.card * C)
  obtain ⟨B,hB⟩ := uniform_cutoff T
    (fun i N => T.card * C * (Nat.log 2 N)^2 * (bad i N).card ≤ N) bounds
  obtain ⟨N,hN,big⟩ := hC B
  have ht : 0 < T.card := by simp only [T, Finset.card_range]; omega
  obtain ⟨p,hp,good⟩ := extract_pair (s N) T (fun i => bad i N)
    (C * (Nat.log 2 N)^2) N ht big (by
      intro i hi
      rw [← Nat.mul_assoc]
      exact hB N hN i hi)
  obtain ⟨mem,lo,up⟩ := Finset.mem_filter.mp hp
  have avoid (i : ℕ) (hi : i < 2*k) :
      ¬ (if i = 0 then Nat.count Nat.Prime p + 2 else p+i).Prime := by
    intro h
    exact good i (Finset.mem_range.mpr hi) (Finset.mem_filter.mpr ⟨mem,lo,up,h⟩)
  have rank : ¬ (Nat.count Nat.Prime p + 2).Prime := by
    simpa using avoid 0 (by omega)
  have inside (i : ℕ) (hi : 0 < i) (lt : i < 2*k) : ¬ (p+i).Prime := by
    simpa only [if_neg hi.ne'] using avoid i lt
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    consecutive p (2*k) lo (Finset.mem_Icc.mp mem).1 (by omega) up rank inside

end OMA.R_oeis_a111183_R1_H2_R2
