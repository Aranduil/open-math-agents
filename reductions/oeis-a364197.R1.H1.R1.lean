import OMAReductions.R_oeis_a364197_R1

-- Reduction oeis-a364197.R1.H1.R1 of step oeis-a364197.R1.H1
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A364197
-- The table identities past and safe_lookup are from @Qwert-ly's R1.

/-!
# A criterion using drops at square translates

Only test equalities a(j + x²) = x. Such an equality makes the next term
a(j)+1 whenever the lookup is valid. The two tests below refer to earlier
values and to x, without looking at that next term. The first tests a
fixed list of 102 offsets. The second tests large drops only, at offsets
bounded in terms of the value at the offset.

Simultaneously maintain a(n)² < n from index 44 and the reverse bound
4n ≤ max 1564 (a(n)⁴ + 6a(n)² + 4). A first failure of the former
forces a failure of the latter one index earlier. A first failure of the
latter forces one of the two forbidden equalities. This also gives a
conditional end to reflections and a fourth-root lower bound.
-/

namespace OMA.R_oeis_a364197_R1_H1_R1

open OMA.S_oeis_a364197
open OMA.R_oeis_a364197_R1 (past safe_lookup)

/-- Small returns can be checked on a finite set of parabolas. -/
def H1 : Prop :=
  ∀ j x : ℕ, j ≤ 222 → a j ≤ 5 → 392 ≤ j + x^2 → a (j + x^2) ≠ x

/-- The other test uses only offsets in a quartic window and x² > a(j)³. -/
def H2 : Prop :=
  ∀ j x : ℕ, 6 ≤ a j → 4*j ≤ (a j)^4 + 6*(a j)^2 + 52 →
    (a j)^3 < x^2 → 392 ≤ j + x^2 → a (j + x^2) ≠ x

lemma next_upper (i u j v : ℕ) (hi : 391 < i) (he : j + u^2 = i)
    (hu : 4*i ≤ max 1564 (u^4 + 6*u^2 + 4)) (hv : v^2 < j) :
    (v+1)^2 < i+1 := by
  by_contra! h
  have lo : u^2 + 1 ≤ 2*v := by nlinarith
  have hh := Nat.pow_le_pow_left lo 2
  have ht : u^4 + 6*u^2 + 4 < 4*i := by nlinarith
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma initial : ∀ j ∈ Finset.range 393,
    let z := (table 392).getD j 0
    z^2 ≤ 2*j ∧ (44 ≤ j → z^2 < j) ∧ z ≤ 15 ∧ (z ≤ 5 → j ≤ 222) ∧ (j = 392 → z = 13) := by
  decide +kernel

lemma initial_bounds {j : ℕ} (hj : j ≤ 392) :
    (a j)^2 ≤ 2*j ∧ (44 ≤ j → (a j)^2 < j) ∧ a j ≤ 15 ∧ (a j ≤ 5 → j ≤ 222) ∧ (j = 392 → a j = 13) := by
  have h := initial j (Finset.mem_range.mpr (by omega))
  rw [past hj] at h
  exact h

lemma next_lower (small : H1) (large : H2) (j x : ℕ)
    (hi : 392 ≤ j+x^2) (he : a (j+x^2) = x)
    (hj : 4*j ≤ max 1564 ((a j)^4 + 6*(a j)^2 + 4)) :
    4*(j+x^2+1) ≤ (a j+1)^4 + 6*(a j+1)^2 + 4 := by
  have hz : 6 ≤ a j := by
    by_contra! hl
    have hv := Nat.pow_le_pow_left (show a j ≤ 5 by omega) 2
    have hw := Nat.pow_le_pow_left (show a j ≤ 5 by omega) 4
    have hj' : j ≤ 392 := by omega
    exact small j x ((initial_bounds hj').2.2.2.1 (by omega)) (by omega) hi he
  have hz2 := Nat.pow_le_pow_left hz 2
  have hz4 := Nat.pow_le_pow_left hz 4
  have hb : 4*j ≤ (a j)^4 + 6*(a j)^2 + 52 := by omega
  have hx : x^2 ≤ (a j)^3 := le_of_not_gt fun h => large j x hz hb h hi he
  nlinarith


theorem barriers (small : H1) (large : H2) (n : ℕ) :
    (a n)^2 ≤ 2*n ∧ (44 ≤ n → (a n)^2 < n) ∧
    4*n ≤ max 1564 ((a n)^4 + 6*(a n)^2 + 4) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 392
    · obtain ⟨hv,hr,_,_,he⟩ := initial_bounds hn
      refine ⟨hv,hr,?_⟩
      by_cases heq : n = 392
      · rw [he heq, heq]
        decide
      omega
    obtain _ | i := n
    · omega
    have hi : 391 < i := by omega
    obtain ⟨hv,hr,hu⟩ := ih i (by omega)
    have hs := hr (by omega)
    let j := i - (a i)^2
    have hj : j + (a i)^2 = i := Nat.sub_add_cancel hs.le
    have hre : a (i+1) = a j + 1 := by
      rw [safe_lookup hv, Nat.dist_eq_sub_of_le_right hs.le]
    obtain ⟨_,hp,hl⟩ := ih j (by omega)
    have hupper : (a (i+1))^2 < i+1 := by
      rw [hre]
      by_cases h : 44 ≤ j
      · exact next_upper i (a i) j (a j) hi hj hu (hp h)
      · have hh := Nat.pow_le_pow_left (Nat.succ_le_succ (initial_bounds (j := j) (by omega)).2.2.1) 2
        change (a j + 1)^2 ≤ 256 at hh
        omega
    have hlow := next_lower small large j (a i) (by omega) (by rw [hj]) hl
    rw [hj, ← hre] at hlow
    exact ⟨by omega, fun _ => hupper, hlow.trans (le_max_right _ _)⟩

theorem main : H1 → H2 → OMA.R_oeis_a364197_R1.H1 := by
  intro small large n
  exact (barriers small large n).1

end OMA.R_oeis_a364197_R1_H1_R1
