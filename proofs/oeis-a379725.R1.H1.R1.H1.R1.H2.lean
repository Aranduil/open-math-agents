import OMAReductions.R_oeis_a379725_R1_H1_R1_H1_R1

namespace OMA.A379725Band

def ds (P : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => ds P k + if P % (k + 1) = 0 then k + 1 else 0

theorem ds_eq (P : ℕ) : ∀ K : ℕ,
    ds P K = ∑ d ∈ (Finset.Ico 1 (K + 1)).filter (fun d => d ∣ P), d := by
  intro K
  induction K with
  | zero => simp [ds]
  | succ K ih =>
    have hs : Finset.Ico 1 (K + 1 + 1) = insert (K + 1) (Finset.Ico 1 (K + 1)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [ds, hs, Finset.filter_insert, ih]
    by_cases h : P % (K + 1) = 0
    · have hd : K + 1 ∣ P := Nat.dvd_of_mod_eq_zero h
      rw [if_pos h, if_pos hd, Finset.sum_insert]
      · omega
      · simp
    · have hd : ¬ K + 1 ∣ P := fun hd => h (Nat.mod_eq_zero_of_dvd hd)
      rw [if_neg h, if_neg hd]
      omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem tab : (List.range 150).all (fun i =>
    (151 + i) % 2 == 0 || ds (151 + i) (151 + i) != 2 * (151 + i)) = true := by
  decide +kernel

end OMA.A379725Band

open OMA.A379725Band in
theorem OMA.solution : OMA.R_oeis_a379725_R1_H1_R1_H1_R1.H2 := by
  delta OMA.R_oeis_a379725_R1_H1_R1_H1_R1.H2
  intro P hlo hhi ho hs
  exfalso
  have ht := List.all_eq_true.mp tab (P - 151) (List.mem_range.mpr (by omega))
  rw [show 151 + (P - 151) = P by omega] at ht
  have ho' : P % 2 = 1 := Nat.odd_iff.mp ho
  have he : ds P P = ∑ d ∈ P.divisors, d := ds_eq P P
  simp [ho', he, hs] at ht
