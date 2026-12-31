import OMAReductions.R_oeis_a392329_R2_H1_R1_H2_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A392329
namespace OMA.GreatestFactorOrbit
open OMA.S_oeis_a392329

-- A successful test gives a hit by the deadline and a bound on the prefix.
def test : ℕ → ℕ → Bool
  | 0, x => decide (x = 13 ∨ x = 47)
  | b+1, x => if x = 13 ∨ x = 47 then true else
    decide (x ≤ 896107) && test b (g x)

theorem sound (b x : ℕ) (h : test b x = true) :
    ∃ j ≤ b, (g^[j] x = 13 ∨ g^[j] x = 47) ∧ ∀ k < j, g^[k] x ≤ 896107 := by
  induction b generalizing x with
  | zero =>
    rw [test, decide_eq_true_eq] at h
    exact ⟨0, le_rfl, h, by simp⟩
  | succ b ih =>
    by_cases hx : x = 13 ∨ x = 47
    · exact ⟨0, Nat.zero_le _, hx, by simp⟩
    rw [test, if_neg hx, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨j, hj, hit, bound⟩ := ih _ h.2
    refine ⟨j+1, by omega, ?_, ?_⟩
    · rwa [Function.iterate_succ_apply]
    · intro k hk
      cases k with
      | zero => exact h.1
      | succ k =>
        rw [Function.iterate_succ_apply]
        exact bound k (by omega)

def cycles : List ℕ :=
  [13,79,19,23,139,167,59,71,61,367,2203,13219,547,67,31,17,103,619,743,
   47,283,1699,2039,2447,14683,8009,1373,107,643,227]

theorem afterHit {x : ℕ} (hx : x = 13 ∨ x = 47) (k : ℕ) : g^[k] x ≤ 14683 := by
  have t : cycles.all (fun a => decide (a ≤ 14683 ∧ g a ∈ cycles)) = true := by
    decide +kernel
  have step a (h : a ∈ cycles) := of_decide_eq_true (List.all_eq_true.mp t a h)
  have h : g^[k] x ∈ cycles := by
    induction k with
    | zero => rcases hx with rfl | rfl <;> decide +kernel
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (step _ ih).2
  exact (step _ h).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem classify (n : ℕ) (lo : 300 < n) (hi : n ≤ 600) :
    (∃ j ≤ 33, g^[j] n = 13 ∨ g^[j] n = 47) ∧ ∀ k, g^[k] n ≤ 896107 := by
  have tab : ∀ i : Fin 300, test 33 (i.val+301) = true := by
    decide +kernel
  have h := tab ⟨n-301, by omega⟩
  change test 33 (n-301+301) = true at h
  rw [Nat.sub_add_cancel lo] at h
  obtain ⟨j, hj, hit, pre⟩ := sound 33 n h
  refine ⟨⟨j,hj,hit⟩, ?_⟩
  intro k
  by_cases hlt : k < j
  · exact pre _ hlt
  have hk := afterHit hit (k-j)
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)] at hk
  omega

theorem sharp : g^[5] 576 = 896107 ∧ g^[33] 597 = 13 ∧
    ∀ i : Fin 33, g^[i.val] 597 ≠ 13 ∧ g^[i.val] 597 ≠ 47 := by
  decide +kernel

end OMA.GreatestFactorOrbit

theorem OMA.solution : OMA.R_oeis_a392329_R2_H1_R1_H2_R1.H1 := by
  intro n lo hi
  exact ⟨896107, (OMA.GreatestFactorOrbit.classify n lo hi).2⟩
