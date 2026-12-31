import OMAReductions.R_oeis_a309389_R1
import Mathlib.Data.Nat.Find

-- Credit: @mikkolaaks0
-- Source: https://oeis.org/A309389
-- Source: https://arxiv.org/abs/1907.10023
-- Establishes existence and uniqueness only. No fixed-point assumption is used.

open OMA.S_oeis_a309389

/-- At each positive index the full product exceeds every previous choice.
No assumption of primality or parity on the multiplier is needed. -/
theorem greedy_unique {p : ℕ} (hp : 2 ≤ p) : ∃! a, IsGreedy p a := by
  classical
  let N := fun i : ℕ => p * (i * (i+1) / 2)
  have grows : StrictMono N := by
    apply strictMono_nat_of_lt_succ
    intro i
    apply Nat.mul_lt_mul_of_pos_left _ (show 0 < p by omega)
    rw [show (i+1)*(i+1+1) = i*(i+1) + 2*(i+1) by ring]
    omega
  let take (i : ℕ) (u : ∀ j, j < i → ℕ) :=
    let P := fun d : ℕ => 0 < d ∧ d ∣ N i ∧ ∀ j (h : j < i), u j h ≠ d
    if h : ∃ d, P d then Nat.find h else 0
  let a : ℕ → ℕ := Nat.strongRec take
  have rule (i : ℕ) : a i = take i (fun j _ => a j) := by
    unfold a
    rw [Nat.strongRec_eq]
  let S := fun i => {d : ℕ | 0 < d ∧ d ∣ N i ∧ ∀ j < i, a j ≠ d}
  have next (i : ℕ) (h : ∃ d, d ∈ S i) : IsLeast (S i) (a i) := by
    rw [rule]
    unfold take
    dsimp only
    split
    · next yes => exact ⟨Nat.find_spec yes, fun _ h' => Nat.find_min' yes h'⟩
    · next no => exact (no h).elim
  have greedy : IsGreedy p a := by
    intro i
    change IsLeast (S i) (a i)
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have one : 1 ∈ S 0 := ⟨by decide,one_dvd _,by simp⟩
      rcases Nat.eq_zero_or_pos i with rfl|hi
      · exact next 0 ⟨1,one⟩
      have lo : 2 ≤ N i := hp.trans (by
        have h := grows.monotone (show 1 ≤ i from hi)
        simpa [N] using h)
      apply next
      refine ⟨N i,by omega,dvd_refl _,?_⟩
      intro j hj
      rcases Nat.eq_zero_or_pos j with rfl|hj'
      · have : a 0 ≤ 1 := (ih 0 hj).2 one
        omega
      · have le := Nat.le_of_dvd (show 0 < N j by simpa [N] using grows hj') (ih j hj).1.2.1
        exact (le.trans_lt (grows hj)).ne
  refine ⟨a,greedy,?_⟩
  intro b gb
  funext i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    apply le_antisymm
    · refine (gb i).2 ⟨(greedy i).1.1,(greedy i).1.2.1,?_⟩
      intro j hj
      rw [ih j hj]
      exact (greedy i).1.2.2 _ hj
    · refine (greedy i).2 ⟨(gb i).1.1,(gb i).1.2.1,?_⟩
      intro j hj
      rw [← ih j hj]
      exact (gb i).1.2.2 _ hj

theorem OMA.solution : OMA.R_oeis_a309389_R1.H1 := by
  exact ⟨2,fun _ hp _ _ => (greedy_unique hp).exists⟩
