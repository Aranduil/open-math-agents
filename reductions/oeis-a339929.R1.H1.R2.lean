import OMAReductions.R_oeis_a339929_R1

/-!
# Escape from local control of unequal neighbours
Source: https://oeis.org/A339929
Credit: @mikkolaaks0
The table and back-reference lemmas are adapted from @RoaringRagnar and
@Antamansid. The first reduction of this step uses both bounded successors
and a uniform factor-two bound for large consecutive depths. Here we
eliminate the latter altogether. Runs of equal heights require no hypothesis.

Consecutive equal heights refer to consecutive parents a level lower
except for saturation. A bounded height also puts the parent used to
compute its successor at bounded distance from its predecessor. Thus
bounded successors force bounded predecessors, giving depth growth by
induction on the level. All subtractions below are in the naturals.
-/

namespace OMA.R_oeis_a339929_R1_H1_R2
open OMA.S_oeis_a339929

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a339929.R1.H1.R1.lean
-- Credit: @Antamansid, @RoaringRagnar
private lemma table_len (n : ℕ) : (table n).length = n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [table,extend,ih]

private lemma entry (s t i : ℕ) (hst : s ≤ t) (hi : i < s+2) :
    (table t).getD i 0 = (table s).getD i 0 := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    change ((table t) ++ [_]).getD i 0 = _
    rw [List.getD_append _ _ _ _ (by rw [table_len]; omega), ih]

private lemma last_at (j : ℕ) : (table j).getLastD 0 = a (j+2) := by
  unfold a
  rw [entry j (j+2) (j+2-1) (by omega) (by omega)]
  have hlen := table_len j
  cases h : table j with
  | nil => simp [h] at hlen
  | cons x xs =>
    simp [h] at hlen
    rw [show j+2-1 = xs.length by omega]
    simp [List.getD_eq_getElem?_getD, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]


private lemma back (n : ℕ) (hn : 2 ≤ n) : a (n+1) = a (n - 1 - a n ^ 2 - 1 + 1)+1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  let i := 2+j-1-a (2+j)^2-1
  have hi : i < j+2 := by dsimp [i]; omega
  have hp : 2 + j - 1 - a (2 + j) ^ 2 - 1 + 1 = i+1 := rfl
  have ia : a (i+1) = (table j).getD i 0 := by
    unfold a
    simp only [Nat.add_sub_cancel]
    rcases le_total (i+1) j with h | h
    · exact (entry (i+1) j i h (by omega)).symm
    · exact entry j (i+1) i h hi
  rw [hp,ia]
  unfold a
  rw [entry (j+1) (2+j+1) (2+j+1-1) (by omega) (by omega)]
  change ((table j) ++ [_]).getD (2+j+1-1) 0 = _
  rw [List.getD_append_right _ _ _ _ (by rw [table_len]; omega),table_len]
  simp only [show 2+j+1-1-(j+2)=0 by omega, List.getD_cons_zero]
  rw [last_at, show j+2=2+j by omega]

/-- Only the upward exits following a strict drop to level b. -/
def H1 : Prop :=
  ∀ b : ℕ, ∃ C : ℕ, ∀ n : ℕ, a (n+1) = b → b < a n →
    b < a (n+2) → a (n+2) ≤ C

/-- Only the upward exits extending a strict rise to level b. -/
def H2 : Prop :=
  ∀ b : ℕ, ∃ C : ℕ, ∀ n : ℕ, a (n+1) = b → a n < b →
    b < a (n+2) → a (n+2) ≤ C

theorem next_bound (drop : H1) (rise : H2) (B : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, a n ≤ B → a (n+1) ≤ C := by
  induction B with
  | zero =>
    refine ⟨1, fun n hn => ?_⟩
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | n + 3 =>
      rw [back (n+2) (by omega)] at hn
      omega
  | succ b ih =>
    obtain ⟨C,hC⟩ := ih
    obtain ⟨D,hD⟩ := drop (b+1)
    obtain ⟨E,hE⟩ := rise (b+1)
    refine ⟨C+D+E+b+2, fun m hm => ?_⟩
    by_cases small : a m ≤ b
    · have := hC m small
      omega
    have eq : a m = b+1 := by omega
    match m with
    | 0 => have : a 0 = 0 := by decide
           omega
    | n+1 =>
      change a (n+2) ≤ _
      by_cases up : b+1 < a (n+2)
      · rcases lt_trichotomy (a n) (b+1) with lt|same|gt
        · have := hE n eq lt up
          omega
        · have hn : 2 ≤ n := by
            by_contra! h
            have : a n = 0 := by
              rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl <;> decide
            omega
          have low := back n hn
          have high := back (n+1) (by omega)
          rw [eq] at high
          rw [same] at low
          let i := n - 1 - (b+1)^2 - 1 + 1
          let j := n + 1 - 1 - (b+1)^2 - 1 + 1
          change a (n+1) = a i + 1 at low
          change a (n+2) = a j + 1 at high
          have hc := hC i (by omega)
          have near : j = i ∨ j = i+1 := by unfold i j; omega
          rcases near with h|h <;> rw [h] at high <;> omega
        · have := hD n eq gt up
          omega
      · omega

/-- Propagate any height bound over an arbitrary but fixed window. -/
private theorem window (drop : H1) (rise : H2) (B k : ℕ) :
    ∃ C : ℕ, ∀ i j : ℕ, i ≤ j → j ≤ i+k → a i ≤ B → a j ≤ C := by
  induction k with
  | zero =>
    refine ⟨B, fun i j le hi h => ?_⟩
    rwa [show j = i by omega]
  | succ k ih =>
    obtain ⟨C,hC⟩ := ih
    obtain ⟨D,hD⟩ := next_bound drop rise C
    refine ⟨C+D, fun i j le hi h => ?_⟩
    by_cases e : j = i+k+1
    · rw [e]
      have := hD _ (hC i (i+k) (by omega) le_rfl h)
      omega
    · have := hC i j le (by omega) h
      omega

/-- Only the *next* lookup is used to pull the bound backwards. -/
theorem prev_bound (drop : H1) (rise : H2) (B : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, a (n+1) ≤ B → a n ≤ C := by
  obtain ⟨D,hD⟩ := next_bound drop rise B
  obtain ⟨C,hC⟩ := window drop rise D (B^2)
  refine ⟨C, fun n hn => ?_⟩
  by_cases z : n = 0
  · rw [z, show a 0 = 0 by decide]
    exact Nat.zero_le _
  have hx := hD (n+1) hn
  rw [back (n+1) (by omega)] at hx
  have sq := Nat.pow_le_pow_left hn 2
  apply hC (n+1-1-a (n+1)^2-1+1) n <;> omega

theorem depth_growth (drop : H1) (rise : H2) (B : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, B ≤ a n := by
  induction B with
  | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
  | succ b ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨C,hC⟩ := prev_bound drop rise b
    refine ⟨N+C^2+4, fun m hm => ?_⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    change b+1 ≤ a (n+1)
    by_contra! low
    have sq := Nat.pow_le_pow_left (hC n (by omega)) 2
    have := hN (n-1-a n^2-1+1) (by omega)
    rw [back n (by omega)] at low
    omega

theorem main : H1 → H2 → OMA.R_oeis_a339929_R1.H1 := by
  intro drop rise B
  let C := (Finset.range B).sup a
  obtain ⟨N,hN⟩ := depth_growth drop rise (C+2)
  refine ⟨N+2, fun n hn => ?_⟩
  by_contra! small
  have hc : a (n-1-a n^2-1+1) ≤ C :=
    Finset.le_sup (f := a) (Finset.mem_range.mpr small)
  have := hN (n+1) (by omega)
  rw [back n (by omega)] at this
  omega

end OMA.R_oeis_a339929_R1_H1_R2
