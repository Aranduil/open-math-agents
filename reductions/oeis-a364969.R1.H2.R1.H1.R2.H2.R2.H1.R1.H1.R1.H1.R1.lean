import OMAReductions.R_oeis_a364969_R1_H2_R1_H1_R2_H2_R2_H1_R1_H1_R1

/-!
# First crossings of counts in A364969

Credit: @mikkolaaks0
Source: https://oeis.org/A364969
This is the local-return question of @PythonProgrammer77 under the
terminal bound of @qtyan0721. We use the prefix results of @ordinarybob.

The first time ANY value has been seen t times, the position could
be odd. In fact the tenth visit to 2 is at 31, and 12 occurs before
10. Handle this exception directly. At an even crossing we get the
return by two more steps. An odd crossing would have to be preceded
by a second visit or a rank whose frequency challenges that of 2.

Neither remaining test mentions the later address t+2 or the required
return. Both refer to a single even cut.
-/

namespace OMA.R_oeis_a364969_R1_H2_R1_H1_R2_H2_R2_H1_R1_H1_R1_H1_R1
open OMA.S_oeis_a364969
open OMA.R_oeis_a364969_R1_H2_R1
  (bounds read_even rank_monotone rank_step odd_rank prefix_member)

/-- After the initial segment no even visit is the second in its row. -/
def H1 : Prop :=
  ∀ n : ℕ, 32 ≤ n → n % 2 = 0 → (pre n).count (a n) ≠ 2

/-- At an even visit of rank r ≥ 3 compare just two counts at this cut.
Only odd counts at least eleven matter. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n % 2 = 0 →
    let r := (pre n).count (a n)
    3 ≤ r → 11 ≤ (pre n).count r → (pre n).count r % 2 = 1 →
    (pre n).count r < (pre n).count 2

-- An even visit cannot be the first, since it is a lookup.
lemma copied (n : ℕ) (hn : 2 ≤ n) (he : n % 2 = 0) :
    2 ≤ (pre n).count (a n) := by
  obtain ⟨j,rfl⟩ : ∃ j, n = j+1 := ⟨n-1, by omega⟩
  have b := bounds j (by omega)
  have m : a (j+1) ∈ pre j := by
    rw [read_even (by omega) he]
    exact prefix_member b.1 (by omega)
  have p := List.count_pos_iff.mpr m
  rw [rank_step, if_pos rfl]
  omega

-- At the first passage through any count, an odd location gives
-- the exact previous count of the rank that caused the crossing.
lemma even_crossing (small : H1) (compare : H2) (t n : ℕ) (ht : 12 ≤ t)
    (te : t % 2 = 0) (old : ∀ y, (pre n).count y < t)
    (new : ∃ y, t ≤ (pre (n+1)).count y) :
    (n+1) % 2 = 0 ∧ (pre (n+1)).count (a (n+1)) = t := by
  obtain ⟨y,hit⟩ := new
  have h := old y
  rw [rank_step] at hit
  by_cases eq : a (n+1) = y
  · rw [if_pos eq] at hit
    have e : (pre n).count y = t-1 := by omega
    refine ⟨?_,by rw [eq,rank_step,if_pos eq]; omega⟩
    by_contra odd
    have ne : n % 2 = 0 := by omega
    have nn : 2 ≤ n := by
      by_contra! hle
      have nz : n = 0 := by omega
      subst n
      change 0 = t-1 at e
      omega
    have r : (pre n).count (a n) = y :=
      (odd_rank (index := n) (by omega) (by omega)).symm.trans eq
    have two := copied n nn ne
    by_cases yy : y = 2
    · rw [yy] at e r
      have lo : 32 ≤ n := by
        by_contra! hn
        have u : (pre n).count 2 ≤ (pre 31).count 2 :=
          rank_monotone _ (by omega : n ≤ 31)
        have v : (pre 31).count 2 = 10 := by decide +kernel
        omega
      exact small n lo ne r
    have c := compare n nn ne
    dsimp only at c
    rw [r] at c
    have := c (by omega) (by omega) (by omega)
    have := old 2
    omega
  · rw [if_neg eq] at hit
    omega

-- Any occurrence of a value at least three has an earlier or equal
-- odd occurrence. Thus it was already a count before that occurrence.
lemma count_before (i z : ℕ) (hi : 1 ≤ i) (hz : 3 ≤ z) (eq : a i = z) :
    ∃ y, z ≤ (pre (i-1)).count y := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have b := bounds i hi
    have e : i - 1 + 1 = i := by omega
    by_cases parity : i % 2 = 0
    · have h := read_even (index := i-1) (by omega) (by omega)
      rw [e] at h
      have u := bounds (i-1) (by omega)
      obtain ⟨y,hy⟩ := ih (a (i-1)) (by omega) u.1 (h.symm.trans eq)
      exact ⟨y,hy.trans (rank_monotone _ (by omega : a (i-1)-1 ≤ i-1))⟩
    · have h := odd_rank (index := i-1) (by omega) (by omega)
      rw [e] at h
      exact ⟨a (i-1), le_of_eq (eq.symm.trans h)⟩

-- The two units of slack leave room first for the rank output and
-- then for the lookup. No assumption on the initial order of values.
theorem return_large (small : H1) (compare : H2) (t i : ℕ)
    (ht : 12 ≤ t) (te : t % 2 = 0) (hi : 1 ≤ i) (eq : a i = t+2) :
    ∃ j, t < j ∧ j < i ∧ a j = a t := by
  classical
  obtain ⟨y,hit⟩ := count_before i (t+2) hi (by omega) eq
  have bi := bounds i hi
  have seen : ∃ n : ℕ, ∃ z, t ≤ (pre n).count z := ⟨i-1,y,by omega⟩
  have upper : Nat.find seen ≤ i-3 := by
    apply Nat.find_min' seen
    refine ⟨y,?_⟩
    rw [show i-1 = i-3+1+1 by omega, rank_step, rank_step] at hit
    split at hit <;> split at hit <;> omega
  have cur := Nat.find_spec seen
  have pos : Nat.find seen ≠ 0 := by
    intro e
    obtain ⟨z,hz⟩ := cur
    rw [e] at hz
    change t ≤ 0 at hz
    omega
  obtain ⟨n,en⟩ : ∃ n, Nat.find seen = n+1 := ⟨Nat.find seen-1,by omega⟩
  have old (z : ℕ) : (pre n).count z < t := by
    by_contra! h
    exact Nat.find_min seen (show n < Nat.find seen by omega) ⟨z,h⟩
  rw [en] at cur
  obtain ⟨ev,cnt⟩ := even_crossing small compare t n ht te old cur
  have len := List.count_le_length (l := pre (n+1)) (a := a (n+1))
  rw [OMA.R_oeis_a364969_R1_H2_R1.prefix_size] at len
  have rank := odd_rank (index := n+1) (by omega) (by omega)
  rw [cnt] at rank
  have lookup := read_even (index := n+1+1) (by omega) (by omega)
  rw [rank] at lookup
  exact ⟨n+1+1+1,by omega,by omega,lookup⟩

theorem main : H1 → H2 → OMA.R_oeis_a364969_R1_H2_R1_H1_R2_H2_R2_H1_R1_H1_R1.H1 := by
  intro small compare t i ht te odd big hi eq
  obtain ⟨j,hj,ji,hit⟩ : ∃ j, t < j ∧ j < i ∧ a j = a t := by
    by_cases large : 12 ≤ t
    · exact return_large small compare t i large te hi eq
    have key : t = 10 := by
      rcases (show t = 2 ∨ t = 4 ∨ t = 6 ∨ t = 8 ∨ t = 10 by omega) with
        rfl | rfl | rfl | rfl | rfl
      · exact absurd odd (by decide)
      · exact absurd big (by decide)
      · exact absurd odd (by decide)
      · exact absurd odd (by decide)
      · rfl
    subst t
    have u : 14 < i := by
      by_contra! hs
      have m := prefix_member hi hs
      rw [eq] at m
      exact absurd m (by decide +kernel)
    exact ⟨14,by decide,u,by decide +kernel⟩
  have lo : (pre t).count (a t) ≤ (pre (j-1)).count (a t) :=
    rank_monotone _ (by omega : t ≤ j-1)
  have up : (pre (j-1+1)).count (a t) ≤ (pre (i-1)).count (a t) :=
    rank_monotone _ (by omega : j-1+1 ≤ i-1)
  rw [rank_step, show j-1+1=j by omega, if_pos hit] at up
  omega

end OMA.R_oeis_a364969_R1_H2_R1_H1_R2_H2_R2_H1_R1_H1_R1_H1_R1
