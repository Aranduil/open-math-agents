import OMAReductions.R_OeisA261307_conjecture_R2_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @charlesbreeze
-- Credit: @walterreade (parent reduction)
-- Source: https://lefttosolve.com/r/168357#reductions/OeisA261307.conjecture.R2.H2.R1.H1.R1.H1.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7d709b97729f3f5bf60cfbd928182950da53a48d/reductions/OeisA261307.conjecture.R2.H2.R1.H1.R1.H1.R1.lean
-- Source: https://oeis.org/A261307
-- Credit: The Formal Conjectures Authors (statement and sequence)

open OeisA261307

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem intervalZeros :
    (List.range' 113 38).all (fun m => decide (a m = 0 → m = 113)) = true := by
  decide +kernel

-- At q = 797 the largest z with nontrivial gcd with 6383 is 793.
-- Its gcd is 13, and the updated b is already prime.
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_OeisA261307_conjecture_R2_H2_R1_H1_R1_H1_R1.H1 := by
  intro m q S k hm hi hz hq _ _ u b d hu hb step _ _ _ done _ _
  have h := List.all_eq_true.mp intervalZeros m (List.mem_range'_1.mpr (by omega))
  have h113 : m = 113 := (of_decide_eq_true h) hz
  have h797 : q = 797 := by omega
  have hb0 : b 0 = 6383 := by omega
  have hk : 0 < k := by
    by_contra! hk
    have h0 : k = 0 := by omega
    subst k
    have bad := done 793 (by decide) (by omega)
    rw [hb0] at bad
    exact absurd bad (by decide)
  obtain ⟨hd, hle, hdec, hg, hmax⟩ := step 0 hk
  norm_num only [Nat.zero_add] at hle hdec hmax
  change d 0 = Nat.gcd (u 1 + d 0) (b 0) at hg
  rw [hb0] at hg hmax
  have he : u 1 + d 0 = 793 := by
    have hlo : 793 ≤ u 1 + d 0 := by
      by_contra! hsmall
      exact absurd (hmax 793 hsmall (by omega)) (by decide)
    have hhi : u 1 + d 0 ≤ 797 := by omega
    have hgt : 1 < Nat.gcd (u 1 + d 0) 6383 := hg ▸ hd
    generalize u 1 + d 0 = z at hlo hhi hgt ⊢
    interval_cases z <;> first | rfl | exact absurd hgt (by decide)
  rw [he] at hg
  have hd0 : d 0 = 13 := hg.trans (by decide)
  have hu1 : u 1 = 780 := by omega
  have hb1 : b 1 = 6299 := by omega
  have hp : (6299 : ℕ).Prime := by norm_num
  by_cases hk1 : k = 1
  · rwa [hk1, hb1]
  obtain ⟨hbig, hle1, _, hg1, _⟩ := step 1 (by omega)
  have hh : d 1 ∣ 6299 := by
    rw [hg1, ← hb1]
    exact Nat.gcd_dvd_right _ _
  rcases (Nat.dvd_prime hp).mp hh with h1 | h2 <;> omega
