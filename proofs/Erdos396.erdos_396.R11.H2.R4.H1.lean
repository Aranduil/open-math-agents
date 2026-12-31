import OMAReductions.R_Erdos396_erdos_396_R11_H2_R4
import Mathlib

open Finset

namespace OMAR11SqAux

/-- One congruence can hit at most once in each full block of length q. -/
theorem congruence_count (M T q i : ℕ) (hq : q.Coprime M) :
    ((range T).filter (fun t => M*(t+1) ≡ i [MOD q])).card ≤ T/q + 1 := by
  classical
  rw [← card_range (T/q + 1)]
  apply card_le_card_of_injOn (fun t => t/q)
  · exact fun t ht => mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.1 (mem_filter.1 ht).1).le))
  · exact fun t ht u hu heq => Nat.ext_div_modEq heq (Nat.ModEq.add_right_cancel' 1
      (((mem_filter.1 ht).2.trans (mem_filter.1 hu).2.symm).cancel_left_of_coprime hq))

theorem telescoping_count (T B L : ℕ) (hB : 0 < B) :
    (∑ j ∈ range L, (T / (B+j+1)^2 + 1)) + T/(B+L) ≤ T/B + L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ]
    have := Nat.div_mul_le_self T (B+L+1)
    have h : T/(B+L+1)^2*(B+L+1) ≤ T/(B+L+1) := by
      rw [sq, ← Nat.div_div_eq_div_mul]; exact Nat.div_mul_le_self _ _
    have := (Nat.le_div_iff_mul_le (by omega : 0 < B+L)).2
      (by linarith [Nat.zero_le (T/(B+L+1)^2)] : (T/(B+L+1)^2 + T/(B+L+1))*(B+L) ≤ T)
    change _ + (T/(B+L+1)^2 + 1) + T/(B+L+1) ≤ _
    omega

/-- Finite union bound over the large prime square divisors of the window. -/
theorem square_sieve {M T B k : ℕ} (hk : k < B) (hM : k + 1 < M) :
    ∃ bad : Finset ℕ, bad.card ≤ (k+1)*(T/B + Nat.sqrt (M*T) + 1) ∧
      ∀ t < T, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
        p^2 ∣ M*(t+1)-1-i → t ∈ bad := by
  classical
  let L := Nat.sqrt (M*T) + 1
  let hit (i j : ℕ) : Finset ℕ :=
    if (B+j+1).Prime ∧ ¬ (B+j+1) ∣ M then
      (range T).filter (fun t => M*(t+1) ≡ i+1 [MOD (B+j+1)^2])
    else ∅
  let bad := (range (k+1)).biUnion (fun i => (range L).biUnion (hit i))
  refine ⟨bad, ?_, ?_⟩
  · have bound (i j : ℕ) : (hit i j).card ≤ T/(B+j+1)^2 + 1 := by
      dsimp [hit]; split
      · rename_i hp
        apply congruence_count
        apply Nat.Coprime.pow_left
        exact (Nat.Prime.coprime_iff_not_dvd hp.1).mpr hp.2
      · simp
    have bnd (i : ℕ) : ((range L).biUnion (hit i)).card ≤ T/B + L := by
      apply card_biUnion_le.trans
      apply (sum_le_sum (fun j _ => bound i j)).trans
      exact (Nat.le_add_right _ _).trans (telescoping_count T B L (by omega))
    apply card_biUnion_le.trans
    exact (sum_le_sum (fun i _ => bnd i)).trans (by simp [L, Nat.add_assoc])
  · intro t ht i hi p hp hpB hsq
    have hm : M ≤ M*(t+1) := Nat.le_mul_of_pos_right M (by omega)
    have htM : M*(t+1) ≤ M*T := Nat.mul_le_mul_left M ht
    have hterm : 0 < M*(t+1)-1-i := by omega
    have hcut : p ≤ Nat.sqrt (M*T) := Nat.le_sqrt'.mpr ((Nat.le_of_dvd hterm hsq).trans (by omega))
    let j := p-(B+1)
    have hj : B+j+1 = p := by dsimp [j]; omega
    have hjL : j < L := by dsimp [j,L]; omega
    apply mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), ?_⟩
    apply mem_biUnion.mpr ⟨j, mem_range.mpr hjL, ?_⟩
    have hpM : ¬ p ∣ M := by
      intro hd
      have h1 : p ∣ M*(t+1) := dvd_mul_of_dvd_left hd _
      have h2 : p ∣ M*(t+1)-1-i := (dvd_pow_self p (by norm_num)).trans hsq
      have h3 := Nat.dvd_sub h1 h2
      rw [show M*(t+1) - (M*(t+1)-1-i) = i+1 by omega] at h3
      have := Nat.le_of_dvd (by omega) h3
      omega
    dsimp [hit]; rw [hj, if_pos ⟨hp, hpM⟩]
    apply mem_filter.mpr ⟨mem_range.mpr ht, ?_⟩
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (by omega)).mpr
    convert hsq using 1; omega

end OMAR11SqAux

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R11_H2_R4.H1 := by
  intro k B M T hkB hM
  exact OMAR11SqAux.square_sieve (T := T) (by omega) hM
