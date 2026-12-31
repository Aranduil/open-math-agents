import OMAStatements.S_oeis_a229019

-- Reduction oeis-a229019.R2 of A229019 (Shevelev and Moses, Conjecture 1α)
-- Credit: @thatoneguy006
-- https://oeis.org/A229019 and https://arxiv.org/abs/1610.03385
-- The greedy specification, ordering and the final translation back
-- to the OEIS index use @Zihanbubu's PR 341334. The statement is by
-- @max-otc. See @alinamuliak's notes on nonmonotone separation.

namespace OMA.R_oeis_a229019_R2
open Finset OMA.S_oeis_a229019

-- Separate signed changes in the gap according to the primality
-- of the next position. Both sums use the gap BEFORE the change.
-- At a zero gap the summand is zero by the division convention.
def H1 : Prop :=
  ∀ s : ℕ, s.Prime → 3 ≤ s →
    let d := fun i => g s i - g 3 i
    ∃ C : ℝ, ∀ N : ℕ, (∑ i ∈ range N, if (i+3).Prime then
      ((d (i+1) : ℝ) - (d i : ℝ)) / Real.sqrt (d i : ℝ) else 0) ≤ C

def H2 : Prop :=
  ∀ s : ℕ, s.Prime → 3 ≤ s →
    let d := fun i => g s i - g 3 i
    ∃ C : ℝ, ∀ N : ℕ, (∑ i ∈ range N, if (i+3).Prime then 0 else
      ((d (i+1) : ℝ) - (d i : ℝ)) / Real.sqrt (d i : ℝ)) ≤ C

-- A change of an integral square costs a definite amount on a bounded interval.
lemma change_cost (u v B : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hub : u ≤ B) (hvb : v ≤ B) (gap : 1 ≤ (v^2 - u^2)^2) :
    1 / (4 * B^3) ≤ (v - u)^2 / u := by
  have hB : 0 < B := hu.trans_le hub
  have hsum : (v + u)^2 ≤ (2 * B)^2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).mpr (by linarith)
  have hprod : 1 ≤ (v - u)^2 * (2 * B)^2 := calc
    1 ≤ (v^2 - u^2)^2 := gap
    _ = (v - u)^2 * (v + u)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
  rw [div_le_div_iff₀ (by positivity) hu]
  calc
    1 * u ≤ 1 * B := by linarith
    _ ≤ ((v - u)^2 * (2 * B)^2) * B := mul_le_mul_of_nonneg_right hprod hB.le
    _ = _ := by ring

lemma stable (d : ℕ → ℕ) (hd : ∀ i, 0 < d i) (C : ℝ)
    (bound : ∀ N : ℕ, (∑ i ∈ Finset.range N,
      ((d (i+1) : ℝ) - (d i : ℝ)) / Real.sqrt (d i : ℝ)) ≤ C) :
    ∃ K : ℕ, ∀ i ≥ K, d i = d K := by
  let u (i : ℕ) := Real.sqrt (d i : ℝ)
  have pos (i : ℕ) : 0 < u i := Real.sqrt_pos.mpr (by exact_mod_cast hd i)
  have usq (i : ℕ) : u i ^ 2 = (d i : ℝ) := Real.sq_sqrt (by positivity)
  let S (N : ℕ) := ∑ i ∈ Finset.range N, ((d (i+1) : ℝ) - (d i : ℝ)) / u i
  have lim (N : ℕ) : S N ≤ C := bound N
  let F (N : ℕ) := S N - 2 * (u N - u 0)
  have inc (i : ℕ) : F (i+1) - F i = (u (i+1) - u i)^2 / u i := by
    have h : ((d (i+1) : ℝ) - (d i : ℝ)) / u i =
        2 * (u (i+1) - u i) + (u (i+1) - u i)^2 / u i := by
      rw [← usq (i+1), ← usq i]
      have hp := pos i
      field_simp <;> ring
    dsimp only [F, S]
    rw [Finset.sum_range_succ, h]
    ring
  have mono : Monotone F := by
    apply monotone_nat_of_le_succ
    intro i
    apply sub_nonneg.mp
    rw [inc]
    exact div_nonneg (sq_nonneg _) (pos i).le
  let B := u 0 + C / 2
  have ub (i : ℕ) : u i ≤ B := by
    have h := mono (Nat.zero_le i)
    have h0 : F 0 = 0 := by simp [F, S]
    rw [h0] at h
    dsimp only [F] at h
    dsimp only [B]
    linarith [lim i]
  have hB := (pos 0).trans_le (ub 0)
  have bdd : BddAbove (Set.range F) := by
    refine ⟨C + 2 * u 0, ?_⟩
    rintro _ ⟨i, rfl⟩
    dsimp only [F]
    linarith [lim i, pos i]
  have tiny : 0 < 1 / (4 * B^3) := by positivity
  obtain ⟨_, ⟨K, rfl⟩, close⟩ := exists_lt_of_lt_csSup (Set.range_nonempty F)
    (sub_lt_self (sSup (Set.range F)) tiny)
  have fixed (i : ℕ) (hi : K ≤ i) : d (i+1) = d i := by
    by_contra ne
    have gap : 1 ≤ (u (i+1)^2 - u i^2)^2 := by
      rw [usq, usq]
      rcases lt_or_gt_of_ne ne with h | h
      · have : (d (i+1) : ℝ) + 1 ≤ (d i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
        nlinarith [sq_nonneg ((d (i+1) : ℝ) - (d i : ℝ) + 1)]
      · have : (d i : ℝ) + 1 ≤ (d (i+1) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
        nlinarith [sq_nonneg ((d (i+1) : ℝ) - (d i : ℝ) - 1)]
    have cost := change_cost _ _ B (pos i) (pos (i+1)) (ub i) (ub (i+1)) gap
    rw [← inc i] at cost
    have top : F (i+1) ≤ sSup (Set.range F) := le_csSup bdd ⟨i+1, rfl⟩
    linarith [mono hi]
  refine ⟨K, ?_⟩
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ i hi ih => exact (fixed i hi).trans ih

theorem spec (s i : ℕ) : IsLeast {m : ℕ | g s i < m ∧ (m.Prime ↔ (i+3).Prime)}
    (g s (i+1)) := by
  let S := {m : ℕ | g s i < m ∧ (m.Prime ↔ (i+3).Prime)}
  have ne : S.Nonempty := by
    by_cases p : (i+3).Prime
    · obtain ⟨q,hq,pr⟩ := Nat.exists_infinite_primes (g s i+1)
      exact ⟨q,hq,iff_of_true pr p⟩
    · exact ⟨2*(g s i+2),by omega,iff_of_false
        (Nat.not_prime_mul (by omega) (by omega)) p⟩
  rw [g]
  exact ⟨Nat.sInf_mem ne,fun m h => Nat.sInf_le h⟩

theorem ordered (s : ℕ) (hs : 3 ≤ s) (i : ℕ) : g 3 i ≤ g s i := by
  induction i with
  | zero => simpa [g] using hs
  | succ j ih =>
    exact (spec 3 j).2 ⟨lt_of_le_of_lt ih (spec s j).1.1,(spec s j).1.2⟩

-- If the distance between the walks settles at D, the translation
-- x ↦ x+D preserves primality even on the integers skipped by the
-- baseline. The interval covering x is found by induction.
lemma no_translation (s K D : ℕ) (hd : 0 < D)
    (offset : ∀ i ≥ K, g s i = g 3 i + D) : False := by
  have cover (n x : ℕ) (hn : K ≤ n) (hx : g 3 K < x) (stop : x ≤ g 3 n) :
      ∃ i ≥ K, g 3 i < x ∧ x ≤ g 3 (i+1) := by
    induction n with
    | zero => simp only [Nat.le_zero.mp hn] at hx; omega
    | succ n ih =>
      by_cases h : n < K
      · rw [show n + 1 = K by omega] at stop
        omega
      by_cases late : g 3 n < x
      · exact ⟨n, by omega, late, stop⟩
      exact ih (by omega) (by omega)
  have large (i : ℕ) : i ≤ g 3 i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (spec 3 i).1.1)
  have shift (x : ℕ) (hx : g 3 K < x) (hp : x.Prime) : (x + D).Prime := by
    obtain ⟨i, hi, before, after⟩ := cover x x ((large K).trans hx.le) hx (large x)
    have t := offset i hi
    have t' := offset (i+1) (by omega)
    by_cases p : (i+3).Prime
    · have back : g 3 (i+1) ≤ x := (spec 3 i).2 ⟨before, iff_of_true hp p⟩
      rw [le_antisymm after back, ← t']
      exact (spec s i).1.2.mpr p
    by_contra nq
    have le : g s (i+1) ≤ x+D := (spec s i).2 ⟨by omega, iff_of_false nq p⟩
    have e : g 3 (i+1) = x := by omega
    exact p ((spec 3 i).1.2.mp (e.symm ▸ hp))
  obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes (g 3 K + 1)
  have all (j : ℕ) : (p + j * D).Prime := by
    induction j with
    | zero => simpa using prime
    | succ j ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact shift _ (by omega) ih
  have bad := all p
  rw [show p + p * D = p * (1 + D) by ring] at bad
  exact Nat.not_prime_mul prime.ne_one (by omega) bad

lemma meet (p : H1) (c : H2) (s : ℕ) (prime : s.Prime) (hs : 3 ≤ s) :
    ∃ i, g s i = g 3 i := by
  by_contra! miss
  let d := fun i => g s i - g 3 i
  have pos (i : ℕ) : 0 < d i := Nat.sub_pos_of_lt ((ordered s hs i).lt_of_ne (miss i).symm)
  obtain ⟨A, ha⟩ := p s prime hs
  obtain ⟨B, hb⟩ := c s prime hs
  obtain ⟨K, fixed⟩ := stable d pos (A+B) (by
    intro N
    have h := add_le_add (ha N) (hb N)
    rw [← sum_add_distrib] at h
    refine le_trans (le_of_eq (sum_congr rfl ?_)) h
    intro i _
    by_cases hp : (i+3).Prime <;> simp only [d, hp, if_true, if_false, zero_add, add_zero])
  apply no_translation s K (d K) (pos K)
  intro i hi
  rw [← fixed i hi]
  exact (Nat.add_sub_of_le (ordered s hs i)).symm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a229019.main := by
  intro primes composites n hn
  let p := Nat.nth Nat.Prime (n-1)
  have high : 3 ≤ p := by
    have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
      (show 1 ≤ n-1 by omega)
    rw [Nat.nth_prime_one_eq_three] at h
    exact h
  obtain ⟨j,eq⟩ := meet primes composites p (Nat.prime_nth_prime _) high
  let S := {k : ℕ | 2 ≤ k ∧ g p (k-2) = g 3 (k-2)}
  have ne : S.Nonempty := ⟨j+2,by omega,by simpa using eq⟩
  exact lt_of_lt_of_le (by decide : 0 < 2) (Nat.sInf_mem ne).1

end OMA.R_oeis_a229019_R2
