import OMAReductions.R_oeis_a213537_R2_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/401499
-- Credit: @dchaplinsky for the base-64 potential and finite reduction.
namespace BenstockBound

def V (x m : ℕ) : ℕ :=
  (1309852846382726366503952407831595727208776481272290943781395585208068777070358606597895830389589939930357681811570695516265376472019449522341091082293810408244000 /
    64 ^ (x % 6 + 6 * (m % 15))) % 64

def checkAll : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, f => f n && checkAll n f

lemma checked {n : ℕ} {f : ℕ → Bool} (h : checkAll n f = true) (i : ℕ)
    (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [checkAll, Bool.and_eq_true] at h
    by_cases e : i = n
    · exact e.symm ▸ h.1
    · exact ih h.2 (by omega)

lemma bound (x m : ℕ) : V x m ≤ 43 := by
  have h : checkAll 6 (fun a => checkAll 15 (fun b => decide (V a b ≤ 43))) = true := by
    decide +kernel
  have t := checked (checked h (x%6) (by omega)) (m%15) (by omega)
  simpa [V] using t

def test (x m i s : ℕ) : Bool :=
  let d := 2*i+1
  let w := 2*d-s
  decide (3 ≤ d → 0 < w →
      (m%3=0 → w ≤ (8-x%6)%6 + 1) →
      (m%3=2 → w ≤ (9-x%6)%6 + 1) →
      (m%5=0 ∨ m%5=1 → w ≤ 10) →
      (d%5=0 → if (x+w)%2=1 then m%5=0 else m%5=1) →
      5*w + V x m ≤ 11*(d-1) + V (x+w) (m+(d-1)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma cert : checkAll 6 (fun x => checkAll 15 (fun m =>
    checkAll 27 (fun i => checkAll 11 (test x m i)))) = true := by
  decide +kernel

end BenstockBound

open BenstockBound

theorem OMA.solution : OMA.R_oeis_a213537_R2_H2_R1.H1 := by
  refine ⟨V, bound, ?_⟩
  intro x m w d hd ho hw hu ha hb hc he
  by_cases h : 5*w + V x m ≤ 11*(d-1)
  · exact h.trans (Nat.le_add_right _ _)
  -- Only odd jumps below 54 and elapsed times within 10 of 2*d remain.
  have b := bound x m
  have hi : d/2 < 27 := by omega
  have hs : 2*d-w < 11 := by omega
  have t := checked (checked (checked (checked cert (x%6) (by omega))
    (m%15) (by omega)) (d/2) hi) (2*d-w) hs
  unfold test at t
  dsimp only at t
  rw [show 2*(d/2)+1 = d by omega, show 2*d-(2*d-w) = w by omega] at t
  have r := of_decide_eq_true t hd hw
  rw [Nat.mod_mod, show m%15%3 = m%3 by omega, show m%15%5 = m%5 by omega,
    show (x%6+w)%2 = (x+w)%2 by omega] at r
  simpa only [V, Nat.mod_mod, Nat.mod_add_mod] using r ha hb hc he
