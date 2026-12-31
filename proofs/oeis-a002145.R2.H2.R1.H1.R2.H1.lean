import OMAReductions.R_oeis_a002145_R2_H2_R1_H1_R2
import Mathlib

-- Credit: @Falcury
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/221f49f3299965ac9763a55254922755969d6a37/proofs/oeis-a002145.R4.H1.lean#L14-L61 (via LTS Wiki)
-- Credit: @TheBeems
-- Source: https://oeis.org/A002145
private def witnesses : List ℕ := [5, 61, 13, 5, 73, 13, 17, 109, 5, 29, 13, 17, 5, 109, 13, 5, 37, 5, 17, 13, 17, 5, 61, 5, 17, 13, 5, 5, 13, 13, 17, 37, 29, 5, 37, 13, 5, 61, 5, 17, 13, 5, 5, 13, 13, 17, 37, 29, 5, 37, 5, 17, 13, 17, 29, 61, 5, 41, 13, 17, 53, 97, 5, 5, 13, 5, 5, 13, 13, 17, 37, 29, 5, 37, 13, 5, 61, 13, 5, 61, 5, 17, 13, 17, 29, 97, 5, 5, 13, 13, 17, 109, 5, 5, 13, 13, 17, 73, 29, 29, 37, 37, 41, 73, 53, 5, 61, 5, 5, 13, 13, 5, 109, 13, 17, 37, 37, 5, 109, 13, 17, 61, 5, 29, 13, 5, 5, 13, 5, 17, 13, 5, 29, 13, 17, 5, 37, 13, 5, 37, 5, 17, 13, 17, 29, 61, 5, 5, 13, 13, 5, 97, 5, 17, 13, 5, 29, 13, 17, 41, 37, 5, 53, 13, 17, 113, 61, 29, 5, 37, 13, 5, 73, 5, 17, 13, 5, 5, 13, 13, 5, 37, 5, 17, 13, 5, 29, 13, 17, 41, 37, 29, 5, 37, 13, 5, 61, 5, 5, 13, 13, 17, 73, 5, 29, 13, 17, 41, 97, 29, 53, 37, 41, 5, 73, 13, 5, 61, 5, 17, 13, 17, 29, 109]

private def trial (n : ℕ) : Prop := ∀ k ∈ Finset.Icc 2 40, k < n → ¬ k ∣ n
private instance (n : ℕ) : Decidable (trial n) := inferInstanceAs (Decidable (∀ k ∈ Finset.Icc 2 40, k < n → ¬ k ∣ n))
private theorem prime_of_trial {n : ℕ} (hn : 2 ≤ n) (hb : n ≤ 1600)
    (ht : trial n) : n.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hn, ?_⟩
  intro k hk hks
  have hs : n.sqrt < 41 := Nat.sqrt_lt.mpr (by omega)
  exact ht k (Finset.mem_Icc.mpr ⟨hk, by omega⟩) (lt_of_le_of_lt hks (Nat.sqrt_lt_self (by omega)))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem certificate : ∀ i : Fin 224,
    let e := 4*i.val+514
    let r := witnesses.getD i.val 0
    r < e+1 ∧ 2 ≤ r ∧ r%4=1 ∧ trial r ∧ 2 ≤ e-r ∧ e-r ≤ 1600 ∧ trial (e-r) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a002145_R2_H2_R1_H1_R2.H1 := by
  intro e hlo hhi hmod
  have h : (e-514)/4 < 224 := by omega
  let i : Fin 224 := ⟨(e-514)/4,h⟩
  have he : 4*i.val+514 = e := by dsimp [i]; omega
  obtain ⟨hr,hr2,hm,hrt,hq2,hqb,hqt⟩ := certificate i
  have hp := prime_of_trial hr2 (by omega : witnesses.getD i.val 0 ≤ 1600) hrt
  have hq := prime_of_trial hq2 hqb hqt
  rw [he] at hr hq
  exact ⟨_, Finset.mem_range.mpr hr, hp, hm, hq⟩

