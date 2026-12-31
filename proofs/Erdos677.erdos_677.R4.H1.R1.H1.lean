import OMAReductions.R_Erdos677_erdos_677_R4_H1_R1
import Mathlib

-- Credit: @jmillertasirio

/-
A uniform stopping rule for all the lengths at a fixed right start m.
Stop as soon as the right block has a divisor not present even in lcm(1,…,m).
No longer right block can then equal a disjoint left one. Before the stopping
point we compare only the admissible left blocks. This also works for k = 8.
-/
namespace DisjointBlocks

private def block (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => Nat.lcm (m+d+1) (block m d)

private theorem bridge (m k : ℕ) : Finset.lcmInterval m k = block m k := by
  induction k with
  | zero => simp [Finset.lcmInterval, block]
  | succ k ih =>
    have hs : Finset.Ioc m (m+(k+1)) = insert (m+k+1) (Finset.Ioc m (m+k)) := by
      ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    unfold Finset.lcmInterval at *
    rw [hs, Finset.lcm_insert, ih, block]
    exact OMA.R_Erdos677_erdos_677_R4.gcd_lcm_eq_nat_lcm _ _

private def run (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | t+1, d =>
    if block 0 m % block m d = 0 then
      ((List.range (m+1-d)).all fun n => block n d != block m d) && run m t (d+1)
    else true

private theorem sound {t m n k d : ℕ} (ok : run m t d = true)
    (sep : n+k ≤ m) (lo : d ≤ k) : Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  induction t generalizing d with
  | zero => simp [run] at ok
  | succ t ih =>
    rw [run] at ok
    split at ok
    · obtain ⟨row, next⟩ := Bool.and_eq_true_iff.mp ok
      rcases lo.eq_or_lt with rfl | lt
      · have h := List.all_eq_true.mp row n (List.mem_range.mpr (by omega))
        rw [bridge, bridge]
        exact (bne_iff_ne.mp h).symm
      · exact ih next lt
    · rename_i miss
      intro he
      apply miss
      apply Nat.mod_eq_zero_of_dvd
      rw [← bridge, ← bridge]
      have right : Finset.lcmInterval m d ∣ Finset.lcmInterval m k := by
        apply Finset.lcm_mono
        intro i hi
        simp only [Finset.mem_Ioc] at *; omega
      rw [he] at right
      apply right.trans
      apply Finset.lcm_mono
      intro i hi
      simp only [Finset.mem_Ioc] at *; omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem table : ((List.range 385).all fun m => run m 20 1) = true := by
  decide +kernel

private theorem bounded (m n k : ℕ) (hm : m ≤ 384) (hk : 0 < k) (hs : n+k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  sound (List.all_eq_true.mp table m (List.mem_range.mpr (by omega))) hs hk

end DisjointBlocks

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R4_H1_R1.H1 := by
  intro m n k hm hk _ hs
  exact DisjointBlocks.bounded m n k (by omega) hk hs
