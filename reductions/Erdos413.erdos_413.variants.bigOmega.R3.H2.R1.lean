import OMAReductions.R_Erdos413_erdos_413_variants_bigOmega_R3

-- Reduction Erdos413.erdos_413.variants.bigOmega.R3.H2.R1
-- of step Erdos413.erdos_413.variants.bigOmega.R3.H2
-- Credit: @granaria

/-
Reduction R1 of Erdos413.erdos_413.variants.bigOmega.R3.H2 (first-moment defect bound on
middle lags `4 L < j ≤ (k+1)/2 + log₂(k+1)` for wheel candidates `S`).

1. Disjoint band split at `8 L`: partitions `(4 L, m]` into the lower middle band
   `(4 L, min (8 L) m]` and the upper middle band `(8 L, m]`.
2. Unconditional rough-factor elimination (`rough_le`): with `B = 2^((k+1)/(L+1)+1)`,
   we have `2^(k+1) < B^(L+1)`, so any cofactor `w ≤ 2^(k+1)` has at most `L` prime factors
   `> B` (with multiplicity), yielding `Ω w ≤ L + #{prime factors ≤ B}`.
3. First-moment combination (`combine`): quarter-density bounds `4 * Σ ≤ S.card` on the two
   bands add to `2 * Σ ≤ S.card`, holding vacuously when `S = ∅`.
-/

namespace OMA.R_Erdos413_erdos_413_variants_bigOmega_R3_H2_R1

open ArithmeticFunction
open scoped Omega

def H1 : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    let L := Nat.log 2 k + 1
    let m := (k + 1) / 2 + Nat.log 2 (k + 1)
    let B : ℕ := 2 ^ ((k + 1) / (L + 1) + 1)
    let S := (Finset.Icc (2 ^ k) (2 ^ (k + 1))).filter fun n : ℕ =>
      2 ^ (Nat.log 2 (k + 1) + 1) * 3 ^ (Nat.log 3 (k + 1) + 1) ∣ n ∧
        ((Finset.Icc 1 (4 * L)).filter fun j : ℕ => j < Ω (n - j)) = ∅
    4 * (∑ n ∈ S, ((Finset.Icc (4 * L + 1) (min (8 * L) m)).filter fun j =>
      j < j.factorization 2 + j.factorization 3 + L +
        (((n - j) / (2 ^ j.factorization 2 * 3 ^ j.factorization 3)).primeFactorsList.filter
          fun p => decide (p ≤ B)).length).card) ≤ S.card

def H2 : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    let L := Nat.log 2 k + 1
    let m := (k + 1) / 2 + Nat.log 2 (k + 1)
    let S := (Finset.Icc (2 ^ k) (2 ^ (k + 1))).filter fun n : ℕ =>
      2 ^ (Nat.log 2 (k + 1) + 1) * 3 ^ (Nat.log 3 (k + 1) + 1) ∣ n ∧
        ((Finset.Icc 1 (4 * L)).filter fun j : ℕ => j < Ω (n - j)) = ∅
    4 * (∑ n ∈ S, ((Finset.Icc (8 * L + 1) m).filter fun j =>
      j < j.factorization 2 + j.factorization 3 +
        Ω ((n - j) / (2 ^ j.factorization 2 * 3 ^ j.factorization 3))).card) ≤ S.card

section

private theorem filter_length_add (l : List ℕ) (B : ℕ) :
    l.length = (l.filter fun p => decide (B < p)).length +
      (l.filter fun p => decide (p ≤ B)).length := by
  simpa [← decide_not] using l.length_eq_length_filter_add (fun p => decide (B < p))

private theorem filter_prod_le (w B : ℕ) (hw : w ≠ 0) :
    B ^ (w.primeFactorsList.filter fun p => decide (B < p)).length ≤ w := by
  refine (List.pow_card_le_prod _ B ?_).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hw) ?_)
  · intro p hp
    exact (of_decide_eq_true (List.mem_filter.mp hp).2).le
  · exact dvd_trans List.filter_sublist.prod_dvd_prod (dvd_of_eq (Nat.prod_primeFactorsList hw))

private theorem rough_le (k L w : ℕ) (hw : w ≤ 2 ^ (k + 1)) :
    Ω w ≤ L + (w.primeFactorsList.filter fun p =>
      decide (p ≤ 2 ^ ((k + 1) / (L + 1) + 1))).length := by
  by_cases hz : w = 0
  · simp [hz]
  let B := 2 ^ ((k + 1) / (L + 1) + 1)
  have hB : 2 ^ (k + 1) < B ^ (L + 1) := by
    unfold B
    rw [← pow_mul, Nat.mul_comm]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_mul_div_succ _ (Nat.succ_pos _))
  rw [cardFactors_apply, filter_length_add _ B]
  apply Nat.add_le_add_right
  by_contra! h
  have ht := (filter_prod_le w B hz).trans hw
  exact (not_le_of_gt hB) ((Nat.pow_le_pow_right (by unfold B; positivity) h).trans ht)

private theorem defect_split (k L m : ℕ) (a w : ℕ → ℕ)
    (hw : ∀ j, w j ≤ 2 ^ (k + 1)) :
    ((Finset.Icc (4 * L + 1) m).filter fun j => j < a j + Ω (w j)).card ≤
    ((Finset.Icc (4 * L + 1) (min (8 * L) m)).filter fun j =>
      j < a j + L + ((w j).primeFactorsList.filter fun p =>
        decide (p ≤ 2 ^ ((k + 1) / (L + 1) + 1))).length).card +
    ((Finset.Icc (8 * L + 1) m).filter fun j => j < a j + Ω (w j)).card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro j hj
  obtain ⟨hI, hd⟩ := Finset.mem_filter.mp hj
  obtain ⟨hl, hm⟩ := Finset.mem_Icc.mp hI
  apply Finset.mem_union.mpr
  by_cases h : j ≤ 8 * L
  · left
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl, le_min h hm⟩, ?_⟩
    have := rough_le k L (w j) (hw j)
    omega
  · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hm⟩, hd⟩)

private theorem combine (S : Finset ℕ) (d f g : ℕ → ℕ)
    (hf : 4 * (∑ n ∈ S, f n) ≤ S.card) (hg : 4 * (∑ n ∈ S, g n) ≤ S.card)
    (hd : ∀ n ∈ S, d n ≤ f n + g n) :
    2 * (∑ n ∈ S, d n) ≤ S.card := by
  have h := Finset.sum_le_sum hd
  rw [Finset.sum_add_distrib] at h
  omega

end

theorem main : H1 → H2 → OMA.R_Erdos413_erdos_413_variants_bigOmega_R3.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro k hk
  obtain ⟨ha, hb⟩ := max_le_iff.mp hk
  refine combine _ _ _ _ (hA k ha) (hB k hb) ?_
  intro n hn
  have hn' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
  exact defect_split k (Nat.log 2 k + 1) ((k + 1) / 2 + Nat.log 2 (k + 1))
    (fun j => j.factorization 2 + j.factorization 3)
    (fun j => (n - j) / (2 ^ j.factorization 2 * 3 ^ j.factorization 3))
    (fun j => (Nat.div_le_self _ _).trans ((Nat.sub_le n j).trans hn'))

end OMA.R_Erdos413_erdos_413_variants_bigOmega_R3_H2_R1
