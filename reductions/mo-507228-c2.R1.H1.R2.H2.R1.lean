import OMAReductions.R_mo_507228_c2_R1_H1_R2

open Finset
open scoped BigOperators

-- Scott Patterson (@scottypotty62-sketch) with OpenAI Codex.
-- Adapted from the Sun consecutive-product LCM proof at commit 5cb1ddc.
-- The choice of a common window and stride eliminates the need to certify
-- any period or pairwise shift in the four component proofs.
namespace OMA.R_mo_507228_c2_R1_H1_R2_H2_R1

def H1 : Prop := ∀ n : ℕ, (11 : ℕ).factorial ≤ n →
    ∃ r : ℕ, 0 < r ∧ ∃ a : Fin 11 → ℕ,
      (∀ i, 0 < a i) ∧ (∑ i, a i) ≤ (11-1:ℕ).factorial ∧
      (∑ i, a i*(r+i.val)) = n ∧
      univ.lcm (fun i => a i*(r+i.val)) = ∏ i : Fin 11, (r+i.val)

def H2 : Prop := ∀ k n : ℕ, 12 ≤ k → k ≤ 16 → k.factorial ≤ n →
    ∃ r : ℕ, 0 < r ∧ ∃ a : Fin k → ℕ,
      (∀ i, 0 < a i) ∧ (∑ i, a i) ≤ (k-1).factorial ∧
      (∑ i, a i*(r+i.val)) = n ∧
      univ.lcm (fun i => a i*(r+i.val)) = ∏ i : Fin k, (r+i.val)

def H3 : Prop := ∀ k n : ℕ, 17 ≤ k → k ≤ 300 → k.factorial ≤ n →
    ∃ r : ℕ, 0 < r ∧ ∃ a : Fin k → ℕ,
      (∀ i, 0 < a i) ∧ (∑ i, a i) ≤ (k-1).factorial ∧
      (∑ i, a i*(r+i.val)) = n ∧
      univ.lcm (fun i => a i*(r+i.val)) = ∏ i : Fin k, (r+i.val)

def H4 : Prop := ∀ k n : ℕ, 301 ≤ k → k < 4096 → k.factorial ≤ n →
    ∃ r : ℕ, 0 < r ∧ ∃ a : Fin k → ℕ,
      (∀ i, 0 < a i) ∧ (∑ i, a i) ≤ (k-1).factorial ∧
      (∑ i, a i*(r+i.val)) = n ∧
      univ.lcm (fun i => a i*(r+i.val)) = ∏ i : Fin k, (r+i.val)

theorem bridge (rows : ∀ k n : ℕ, 11 ≤ k → k < 4096 → k.factorial ≤ n →
    ∃ r : ℕ, 0 < r ∧ ∃ a : Fin k → ℕ,
      (∀ i, 0 < a i) ∧ (∑ i, a i) ≤ (k-1).factorial ∧
      (∑ i, a i*(r+i.val)) = n ∧
      univ.lcm (fun i => a i*(r+i.val)) = ∏ i : Fin k, (r+i.val)) :
    OMA.R_mo_507228_c2_R1_H1_R2.H2 := by
  intro k hk hi
  let L := (Icc 1 (k-1).factorial).lcm id
  let D := (Icc 1 (k-1)).lcm id
  have pos (b : ℕ) : 0 < (Icc 1 b).lcm id := by
    apply Nat.pos_of_ne_zero
    exact lcm_ne_zero_iff.mpr fun i h => Nat.ne_of_gt (mem_Icc.mp h).1
  refine ⟨L * (L * D), Nat.mul_pos (pos _) (Nat.mul_pos (pos _) (pos _)),
    dvd_refl _, ?_⟩
  intro m hm _
  obtain ⟨r, hr, a, ha, bound, total, hl⟩ := rows k m hk hi hm
  have le (i : Fin k) : a i ≤ ∑ j, a j :=
    single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have dvdL (x : ℕ) (hx : 0 < x) (hb : x ≤ ∑ j, a j) : x ∣ L :=
    Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hx, hb.trans bound⟩)
  have hs := (ha ⟨0, by omega⟩).trans_le (le _)
  refine ⟨r, L * D, hr, a, ha, mul_dvd_mul (dvdL _ hs le_rfl) (dvd_refl _),
    ?_, total, hl⟩
  intro i j hij
  have hd : j.val-i.val ∣ D :=
    Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨by omega, by omega⟩)
  exact ⟨1, a i, a j, (one_mul _).symm, (one_mul _).symm,
    mul_dvd_mul (dvdL _ (ha i) (le i)) hd, mul_dvd_mul (dvdL _ (ha j) (le j)) hd⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_507228_c2_R1_H1_R2.H2 := by
  intro a b c d
  apply bridge
  intro k n hk hi hn
  by_cases e : k = 11
  · subst k
    exact a n hn
  by_cases e' : k ≤ 16
  · exact b k n (by omega) e' hn
  by_cases e'' : k ≤ 300
  · exact c k n (by omega) e'' hn
  exact d k n (by omega) hi hn

end OMA.R_mo_507228_c2_R1_H1_R2_H2_R1
