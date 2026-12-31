import OMAReductions.R_Erdos287_erdos_287_variants_prime_conjecture_R3_H1_R1_H2_R1

open Filter Finset
open scoped BigOperators Classical

theorem OMA.solution :
    OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R3_H1_R1_H2_R1.H1 := by
  intro θ hθ _ A hA
  refine ⟨1, zero_lt_one, fun x hx => ?_⟩
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 1 ≤ x)
  have hxpow : (x : ℝ) ^ θ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 hθ
  have hfl : ⌊(x : ℝ) ^ θ⌋₊ ≤ 1 :=
    Nat.lt_succ_iff.mp ((Nat.floor_lt (by positivity)).mpr (by push_cast; linarith))
  have hsum : ∑ d ∈ Icc 1 ⌊(x : ℝ) ^ θ⌋₊,
      (⨆ u : (ZMod d)ˣ, |(((range (x + 1)).filter (fun p : ℕ =>
          p.Prime ∧ (p : ZMod d) = (u : ZMod d))).card : ℝ) -
          (x.primeCounting : ℝ) / (d.totient : ℝ)|) = 0 := by
    refine Finset.sum_eq_zero fun d hd => ?_
    have hd1 : d = 1 := by
      simp only [Finset.mem_Icc] at hd
      omega
    subst hd1
    have hconst : ∀ u : (ZMod 1)ˣ,
        |(((range (x + 1)).filter (fun p : ℕ =>
            p.Prime ∧ (p : ZMod 1) = (u : ZMod 1))).card : ℝ) -
            (x.primeCounting : ℝ) / ((1 : ℕ).totient : ℝ)| = 0 := by
      intro u
      have hfilt : (range (x + 1)).filter (fun p : ℕ =>
            p.Prime ∧ (p : ZMod 1) = (u : ZMod 1)) =
          (range (x + 1)).filter Nat.Prime := by
        ext p
        simp [Subsingleton.elim (p : ZMod 1) (u : ZMod 1)]
      rw [hfilt]
      have hpc : ((range (x + 1)).filter Nat.Prime).card = x.primeCounting := by
        unfold Nat.primeCounting Nat.primeCounting'
        rw [Nat.count_eq_card_filter_range]
      rw [hpc, Nat.totient_one, Nat.cast_one, div_one, sub_self, abs_zero]
    simp_rw [hconst]
    exact ciSup_const
  rw [hsum]
  have hlog : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  positivity
