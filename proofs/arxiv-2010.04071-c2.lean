import OMAStatements.S_arxiv_2010_04071_c2
import Mathlib

/-!
Proof of arxiv-2010.04071-c2.

Method (T. Newton, arXiv 2611.10200, with sequences in place of generating functions).
Brown's criterion is proved in both directions (`brown_suff`, `brown_nec`); a PLRS with
`c 1 ≥ 1` is non-decreasing and positive, so it is complete exactly when all of Brown's gaps
are nonnegative. For every PLRS the gaps satisfy `B (p+1) = ∑ c_i B (p+1-i) + (L + 1 - ∑ c_i)`
for `p ≥ L`, with a variant inside the first block (`gap_rec_hi`, `gap_rec_lo`). For the
family `[1^g, 0^k, N]` the gaps vanish up to index `g + 1`, and the shifted gaps
`f t = B (t + g + 2)` (`Fz`, zero for `t < 0`) satisfy
`f t = f (t-1) + ⋯ + f (t-g) + N f (t-L) + r t` with `r t = t + 1` for `t < k` and `k + 2 - N`
after (`Fz_rec`). The coefficients `a_m` of `1 / ((1-z)^2 (1-z-⋯-z^g))` are the sequence
`aN` with `a_m = a_(m-1) + ⋯ + a_(m-g) + m + 1` (`coeff_inv_eq`), and `a_r = 2^(r+1) - 1` for
`r ≤ g`. In the first block `f t = a_t - (N-1) a_(t-k) + (N-2) a_(t-k-1)` (`Fz_eq_Gz`), so
`f (k+r) = a_(k+r) + 1 - N 2^r` (`FB`); the gap at index `2g + k + 2 ≤ 2L - 1` gives the
necessity, and under the threshold the block is nonnegative (`block_nonneg`). After the block,
nonnegativity is carried by induction (`tail_ge2` for `g ≥ 2`, with the bound `N - k - 2` from
index `L + 1` on; `tail_g1` for `g = 1`, with positivity from index `L` on). Monotonicity in `g`
compares `a^(g+1) - a^(g)`, which satisfies the `g`-step recurrence with forcing term
`a^(g+1)_(t-g-1)` (`U_rec`, `M_mono_int`). The counterexample to the 2L − 1 Conjecture is
evaluated term by term (`ex13`).
-/

namespace OMA.P_arxiv_2010_04071_c2

open OMA.S_arxiv_2010_04071_c2

open Finset

/-- Brown's criterion, sufficiency. -/
theorem brown_suff (H : ℕ → ℕ) (hpos : ∀ i, 1 ≤ i → 1 ≤ H i)
    (hB : ∀ n, 1 ≤ n → 0 ≤ brownGap H n) : IsComplete H := by
  have key : ∀ n m, m ≤ ∑ i ∈ Ico 1 n, H i →
      ∃ S : Finset ℕ, S ⊆ Ico 1 n ∧ ∑ i ∈ S, H i = m := by
    intro n
    induction n with
    | zero => intro m hm; exact ⟨∅, by simp, by simp only [sum_empty]; simp at hm; omega⟩
    | succ n ih =>
      intro m hm
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨∅, by simp, by simp only [sum_empty]; simp at hm; omega⟩
      have hsplit : ∑ i ∈ Ico 1 (n + 1), H i = ∑ i ∈ Ico 1 n, H i + H n :=
        Finset.sum_Ico_succ_top hn _
      by_cases hle : m ≤ ∑ i ∈ Ico 1 n, H i
      · obtain ⟨S, hS, hs⟩ := ih m hle
        exact ⟨S, hS.trans (Ico_subset_Ico_right (by omega)), hs⟩
      · have hb := hB n hn
        unfold brownGap at hb
        have hb' : H n ≤ 1 + ∑ i ∈ Ico 1 n, H i := by
          have : ((H n : ℕ) : ℤ) ≤ 1 + ((∑ i ∈ Ico 1 n, H i : ℕ) : ℤ) := by
            push_cast; linarith
          exact_mod_cast this
        obtain ⟨S, hS, hs⟩ := ih (m - H n) (by omega)
        have hnS : n ∉ S := fun h => by simpa using (mem_Ico.1 (hS h)).2
        refine ⟨insert n S, ?_, ?_⟩
        · intro x hx
          rcases mem_insert.1 hx with rfl | hx
          · simp; omega
          · exact Ico_subset_Ico_right (by omega) (hS hx)
        · rw [sum_insert hnS, hs]; omega
  intro m hm
  have hbig : m ≤ ∑ i ∈ Ico 1 (m + 1), H i := by
    calc m = ∑ _i ∈ Ico 1 (m + 1), 1 := by simp
      _ ≤ _ := sum_le_sum fun i hi => hpos i (mem_Ico.1 hi).1
  obtain ⟨S, hS, hs⟩ := key (m + 1) m hbig
  exact ⟨S, fun i hi => (mem_Ico.1 (hS hi)).1, hs⟩

/-- Brown's criterion, necessity, for a sequence that is non-decreasing from index `1`. -/
theorem brown_nec (H : ℕ → ℕ) (hmono : ∀ i j, 1 ≤ i → i ≤ j → H i ≤ H j)
    (hc : IsComplete H) : ∀ n, 1 ≤ n → 0 ≤ brownGap H n := by
  intro n hn
  by_contra hneg
  push Not at hneg
  unfold brownGap at hneg
  set P := ∑ i ∈ Ico 1 n, H i with hP
  have hPz : (∑ i ∈ Ico 1 n, (H i : ℤ)) = (P : ℤ) := by rw [hP]; push_cast; rfl
  rw [hPz] at hneg
  have hgt : P + 1 < H n := by omega
  obtain ⟨S, hS1, hs⟩ := hc (P + 1) (by omega)
  have hsub : S ⊆ Ico 1 n := by
    intro i hi
    by_contra hni
    have hi1 := hS1 i hi
    have hin : n ≤ i := by simp at hni; omega
    have : H i ≤ ∑ j ∈ S, H j := single_le_sum (fun _ _ => Nat.zero_le _) hi
    have := hmono n i hn hin
    omega
  have : ∑ j ∈ S, H j ≤ P := sum_le_sum_of_subset hsub
  omega

theorem plrs_mono {L : ℕ} {c H : ℕ → ℕ} (h : IsPLRS L c H) :
    (∀ n, 1 ≤ n → H n ≤ H (n + 1)) ∧ ∀ i, 1 ≤ i → 1 ≤ H i := by
  obtain ⟨hL, hc1, -, h1, hlo, hhi⟩ := h
  have step : ∀ n, 1 ≤ n → H n ≤ H (n + 1) := by
    intro n hn
    have hmem : 1 ∈ Icc 1 (if n < L then n else L) := by
      split_ifs <;> simp <;> omega
    have hle : c 1 * H (n + 1 - 1) ≤ ∑ i ∈ Icc 1 (if n < L then n else L), c i * H (n + 1 - i) :=
      single_le_sum (f := fun i => c i * H (n + 1 - i)) (fun _ _ => Nat.zero_le _) hmem
    simp only [Nat.add_sub_cancel] at hle
    have : H n ≤ c 1 * H n := Nat.le_mul_of_pos_left _ hc1
    by_cases hnL : n < L
    · rw [if_pos hnL] at hle; rw [hlo n hn hnL]; omega
    · rw [if_neg hnL] at hle; rw [hhi n (by omega)]; omega
  refine ⟨step, ?_⟩
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => omega
  | succ n hn ih => exact le_trans ih (step n hn)

theorem plrs_mono' {L : ℕ} {c H : ℕ → ℕ} (h : IsPLRS L c H) :
    ∀ i j, 1 ≤ i → i ≤ j → H i ≤ H j := by
  intro i j hi hij
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact le_trans ih ((plrs_mono h).1 n (by omega))

/-- Brown's criterion for a PLRS. -/
theorem plrs_complete_iff {L : ℕ} {c H : ℕ → ℕ} (h : IsPLRS L c H) :
    IsComplete H ↔ ∀ n, 1 ≤ n → 0 ≤ brownGap H n :=
  ⟨brown_nec H (plrs_mono' h), brown_suff H (plrs_mono h).2⟩

end OMA.P_arxiv_2010_04071_c2

namespace OMA.P_arxiv_2010_04071_c2

open OMA.S_arxiv_2010_04071_c2

open Finset

/-- Partial sums `S p = H 1 + ⋯ + H p`. -/
def PS (H : ℕ → ℕ) (p : ℕ) : ℤ := ∑ i ∈ Icc 1 p, (H i : ℤ)

theorem PS_zero (H : ℕ → ℕ) : PS H 0 = 0 := by simp [PS]

theorem PS_succ (H : ℕ → ℕ) (p : ℕ) : PS H (p + 1) = PS H p + H (p + 1) := by
  unfold PS; rw [sum_Icc_succ_top (by omega)]

theorem gap_eq (H : ℕ → ℕ) (p : ℕ) : brownGap H (p + 1) = 1 + PS H p - H (p + 1) := by
  unfold brownGap PS
  rw [show Ico 1 (p + 1) = Icc 1 p by ext; simp only [mem_Ico, mem_Icc]; omega]

theorem PS_sub_succ (H : ℕ → ℕ) (p i : ℕ) :
    PS H (p + 1 - i) - PS H (p - i) = if i ≤ p then (H (p + 1 - i) : ℤ) else 0 := by
  split_ifs with h
  · rw [show p + 1 - i = (p - i) + 1 by omega, PS_succ]; ring
  · rw [show p + 1 - i = 0 by omega, show p - i = 0 by omega]; ring

theorem T_eq {L : ℕ} {c H : ℕ → ℕ} (h : IsPLRS L c H) (p : ℕ) :
    PS H p - ∑ i ∈ Icc 1 L, (c i : ℤ) * PS H (p - i) = min p L := by
  obtain ⟨hL, -, -, h1, hlo, hhi⟩ := h
  induction p with
  | zero => simp [PS_zero]
  | succ p ih =>
    have hd : ∀ i ∈ Icc 1 L, (c i : ℤ) * PS H (p + 1 - i) =
        (c i : ℤ) * PS H (p - i) + (if i ≤ p then (c i : ℤ) * H (p + 1 - i) else 0) := by
      intro i _
      have := PS_sub_succ H p i
      split_ifs at this ⊢ <;> linear_combination (c i : ℤ) * this
    rw [sum_congr rfl hd, sum_add_distrib, PS_succ]
    rw [← sum_filter]
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · have : (Icc 1 L).filter (fun i => i ≤ 0) = ∅ := by
        ext i; simp; omega
      rw [this, sum_empty, h1]; simp [PS_zero]; omega
    by_cases hpL : p < L
    · have hf : (Icc 1 L).filter (fun i => i ≤ p) = Icc 1 p := by
        ext i; simp; omega
      rw [hf]
      have := hlo p hp hpL
      have hz : ((H (p + 1) : ℕ) : ℤ) = ∑ i ∈ Icc 1 p, (c i : ℤ) * H (p + 1 - i) + 1 := by
        rw [this]; push_cast; rfl
      rw [hz]
      have : min (p + 1) L = min p L + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_one]; linarith
    · have hf : (Icc 1 L).filter (fun i => i ≤ p) = Icc 1 L := by
        ext i; simp; omega
      rw [hf]
      have := hhi p (by omega)
      have hz : ((H (p + 1) : ℕ) : ℤ) = ∑ i ∈ Icc 1 L, (c i : ℤ) * H (p + 1 - i) := by
        rw [this]; push_cast; rfl
      rw [hz]
      have : min (p + 1) L = min p L := by omega
      rw [this]; linarith

/-- The gap recurrence after the first block. -/
theorem gap_rec_hi {L : ℕ} {c H : ℕ → ℕ} (h : IsPLRS L c H) (p : ℕ) (hp : L ≤ p) :
    brownGap H (p + 1) = ∑ i ∈ Icc 1 L, (c i : ℤ) * brownGap H (p + 1 - i)
      + (L + 1 - ∑ i ∈ Icc 1 L, (c i : ℤ)) := by
  have hT := T_eq h p
  obtain ⟨-, -, -, -, -, hhi⟩ := h
  have hH := hhi p hp
  have hb : ∀ i ∈ Icc 1 L, (c i : ℤ) * brownGap H (p + 1 - i) =
      (c i : ℤ) + (c i : ℤ) * PS H (p - i) - (c i : ℤ) * H (p + 1 - i) := by
    intro i hi
    rw [show p + 1 - i = (p - i) + 1 by simp at hi; omega, gap_eq]; ring
  rw [sum_congr rfl hb, sum_sub_distrib, sum_add_distrib, gap_eq]
  have hz : ((H (p + 1) : ℕ) : ℤ) = ∑ i ∈ Icc 1 L, (c i : ℤ) * H (p + 1 - i) := by
    rw [hH]; push_cast; rfl
  rw [min_eq_right hp] at hT
  rw [hz]; linarith

/-- The gap recurrence inside the first block. -/
theorem gap_rec_lo {L : ℕ} {c H : ℕ → ℕ} (h : IsPLRS L c H) (p : ℕ) (hp : 1 ≤ p) (hpL : p < L) :
    brownGap H (p + 1) = ∑ i ∈ Icc 1 p, (c i : ℤ) * brownGap H (p + 1 - i)
      + (p - ∑ i ∈ Icc 1 p, (c i : ℤ)) := by
  have hT := T_eq h p
  obtain ⟨-, -, -, -, hlo, -⟩ := h
  have hH := hlo p hp hpL
  have hsplit : ∑ i ∈ Icc 1 L, (c i : ℤ) * PS H (p - i) = ∑ i ∈ Icc 1 p, (c i : ℤ) * PS H (p - i) := by
    symm
    apply sum_subset (Icc_subset_Icc_right hpL.le)
    intro i hi hni
    simp at hi hni
    rw [show p - i = 0 by omega, PS_zero, mul_zero]
  rw [hsplit, min_eq_left hpL.le] at hT
  have hb : ∀ i ∈ Icc 1 p, (c i : ℤ) * brownGap H (p + 1 - i) =
      (c i : ℤ) + (c i : ℤ) * PS H (p - i) - (c i : ℤ) * H (p + 1 - i) := by
    intro i hi
    rw [show p + 1 - i = (p - i) + 1 by simp at hi; omega, gap_eq]; ring
  rw [sum_congr rfl hb, sum_sub_distrib, sum_add_distrib, gap_eq]
  have hz : ((H (p + 1) : ℕ) : ℤ) = ∑ i ∈ Icc 1 p, (c i : ℤ) * H (p + 1 - i) + 1 := by
    rw [hH]; push_cast; rfl
  rw [hz]; linarith

theorem gap_one {L : ℕ} {c H : ℕ → ℕ} (h : IsPLRS L c H) : brownGap H 1 = 0 := by
  obtain ⟨-, -, -, h1, -, -⟩ := h
  rw [show (1 : ℕ) = 0 + 1 from rfl, gap_eq, PS_zero, h1]; norm_num

end OMA.P_arxiv_2010_04071_c2

namespace OMA.P_arxiv_2010_04071_c2

open OMA.S_arxiv_2010_04071_c2

open Finset PowerSeries

/-- `a g m = [z^m] 1 / ((1 - z)^2 (1 - z - ⋯ - z^g))`, by its recurrence. -/
def aN (g : ℕ) : ℕ → ℤ
  | m => (∑ j ∈ (Icc 1 g).attach, if _h : j.1 ≤ m then aN g (m - j.1) else 0) + (m + 1)
decreasing_by
  have := (mem_Icc.1 j.2).1
  omega

theorem aN_eq (g m : ℕ) :
    aN g m = (∑ j ∈ Icc 1 g, if j ≤ m then aN g (m - j) else 0) + (m + 1) := by
  rw [aN]
  congr 1
  rw [← sum_attach (Icc 1 g) (fun j => if j ≤ m then aN g (m - j) else 0)]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> rfl

theorem mk_succ_mul : PowerSeries.mk (fun n => ((n : ℚ) + 1)) * (1 - X) ^ 2 = 1 := by
  have h1 : PowerSeries.mk (fun n => ((n : ℚ) + 1)) * (1 - X) = PowerSeries.mk (fun _ => (1 : ℚ)) := by
    ext n
    rw [mul_sub, mul_one, map_sub, coeff_mk, coeff_mk]
    rcases n with _ | n
    · simp
    · rw [coeff_succ_mul_X, coeff_mk]; push_cast; ring
  have h2 : PowerSeries.mk (fun _ => (1 : ℚ)) * (1 - X) = 1 := by
    ext n
    rw [mul_sub, mul_one, map_sub, coeff_mk]
    rcases n with _ | n
    · simp
    · rw [coeff_succ_mul_X, coeff_mk, coeff_one]; simp
  rw [pow_two, ← mul_assoc, h1, h2]

theorem mk_aN_mul (g : ℕ) :
    PowerSeries.mk (fun n => (aN g n : ℚ)) * (1 - ∑ j ∈ Icc 1 g, (X : ℚ⟦X⟧) ^ j) =
      PowerSeries.mk (fun n => ((n : ℚ) + 1)) := by
  ext n
  rw [mul_sub, mul_one, map_sub, mul_sum, map_sum, coeff_mk, coeff_mk]
  simp only [coeff_mul_X_pow', coeff_mk]
  rw [aN_eq]
  push_cast
  have : ∀ j ∈ Icc 1 g, ((if j ≤ n then (aN g (n - j) : ℚ) else 0)) =
      ((if j ≤ n then aN g (n - j) else 0 : ℤ) : ℚ) := by
    intro j _; split_ifs <;> simp
  rw [sum_congr rfl this]
  ring

theorem coeff_inv_eq (g n : ℕ) :
    coeff n (((1 - X) ^ 2 * (1 - ∑ j ∈ Icc 1 g, (X : ℚ⟦X⟧) ^ j))⁻¹) = (aN g n : ℚ) := by
  have hc : constantCoeff ((1 - X) ^ 2 * (1 - ∑ j ∈ Icc 1 g, (X : ℚ⟦X⟧) ^ j)) ≠ 0 := by
    have : ∀ j ∈ Icc 1 g, constantCoeff ((X : ℚ⟦X⟧) ^ j) = 0 := by
      intro j hj; simp at hj; simp; omega
    rw [map_mul, map_sub, map_sum, sum_congr rfl this]
    simp
  have : PowerSeries.mk (fun n => (aN g n : ℚ)) = ((1 - X) ^ 2 * (1 - ∑ j ∈ Icc 1 g, (X : ℚ⟦X⟧) ^ j))⁻¹ := by
    rw [PowerSeries.eq_inv_iff_mul_eq_one hc, mul_comm ((1 - X) ^ 2), ← mul_assoc, mk_aN_mul,
      mk_succ_mul]
  rw [← this, coeff_mk]

end OMA.P_arxiv_2010_04071_c2

namespace OMA.P_arxiv_2010_04071_c2

open OMA.S_arxiv_2010_04071_c2

open Finset

/-- `a` on all integers, zero at negative indices. -/
def Az (g : ℕ) (t : ℤ) : ℤ := if t < 0 then 0 else aN g t.toNat

/-- `∑_{j=1}^g F (t - j)`. -/
def gs (g : ℕ) (F : ℤ → ℤ) (t : ℤ) : ℤ := ∑ j ∈ Icc 1 g, F (t - j)

theorem Az_neg (g : ℕ) {t : ℤ} (ht : t < 0) : Az g t = 0 := by simp [Az, ht]

theorem Az_nat (g m : ℕ) : Az g m = aN g m := by simp [Az]

theorem Az_rec (g : ℕ) (t : ℤ) : Az g t = gs g (Az g) t + max (t + 1) 0 := by
  rcases lt_or_ge t 0 with ht | ht
  · rw [Az_neg g ht, gs, sum_eq_zero fun j hj => Az_neg g (by simp at hj; omega)]
    rw [max_eq_right (by omega)]; ring
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le ht
    rw [Az_nat, aN_eq, gs, max_eq_left (by omega)]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [show (m : ℤ) - j = ((m - j : ℕ) : ℤ) by omega, Az_nat]
    · rw [Az_neg g (by omega)]

theorem tele (F : ℤ → ℤ) (t : ℤ) (g : ℕ) :
    ∑ j ∈ Icc 1 g, F (t - j) - ∑ j ∈ Icc 1 g, F (t - 1 - j) = F (t - 1) - F (t - 1 - g) := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega)]
    have e1 : t - ((g + 1 : ℕ) : ℤ) = t - 1 - g := by push_cast; ring
    have e2 : t - 1 - ((g + 1 : ℕ) : ℤ) = t - 1 - ((g + 1 : ℕ) : ℤ) := rfl
    rw [e1]; linarith

theorem Az_two (g : ℕ) (t : ℤ) (ht : 0 ≤ t) :
    Az g t = 2 * Az g (t - 1) - Az g (t - 1 - g) + 1 := by
  have h1 := Az_rec g t
  have h2 := Az_rec g (t - 1)
  have h3 := tele (Az g) t g
  unfold gs at h1 h2
  rw [max_eq_left (by omega)] at h1
  rcases eq_or_lt_of_le ht with h | h
  · subst h
    rw [Az_neg g (t := 0 - 1) (by omega), Az_neg g (t := 0 - 1 - g) (by omega)]
    rw [h1, sum_eq_zero fun (j : ℕ) (hj : j ∈ Icc 1 g) => Az_neg g (t := 0 - (j : ℤ))
      (by simp only [mem_Icc] at hj; omega)]
    ring
  · rw [max_eq_left (by omega)] at h2
    linarith

theorem Az_nonneg (g : ℕ) (t : ℤ) : 0 ≤ Az g t := by
  unfold Az; split_ifs with h
  · exact le_rfl
  · generalize t.toNat = m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rw [aN_eq]
      have : 0 ≤ ∑ j ∈ Icc 1 g, (if j ≤ m then aN g (m - j) else 0) :=
        sum_nonneg fun j hj => by
          split_ifs with h; · exact ih _ (by simp at hj; omega)
          · exact le_rfl
      linarith

theorem Az_step (g : ℕ) (hg : 1 ≤ g) (t : ℤ) (ht : 0 ≤ t) : Az g (t - 1) + 1 ≤ Az g t := by
  rw [Az_rec g t, gs, max_eq_left (by omega)]
  have hmem : (1 : ℕ) ∈ Icc 1 g := by simp; omega
  have := single_le_sum (f := fun j : ℕ => Az g (t - j)) (fun j _ => Az_nonneg g _) hmem
  simp at this
  linarith

theorem Az_pos (g : ℕ) (hg : 1 ≤ g) (t : ℤ) (ht : 0 ≤ t) : 1 ≤ Az g t := by
  have := Az_step g hg t ht; have := Az_nonneg g (t - 1); linarith

theorem Az_small (g : ℕ) (r : ℕ) (hr : r ≤ g) : Az g r = 2 ^ (r + 1) - 1 := by
  induction r with
  | zero =>
    rw [Nat.cast_zero, Az_two g 0 le_rfl, Az_neg g (t := 0 - 1) (by norm_num),
      Az_neg g (t := 0 - 1 - g) (by omega)]; norm_num
  | succ r ih =>
    rw [Az_two g _ (by omega), Az_neg g (t := ((r + 1 : ℕ) : ℤ) - 1 - g) (by push_cast; omega)]
    rw [show ((r + 1 : ℕ) : ℤ) - 1 = r by push_cast; ring, ih (by omega)]; ring

theorem Az_small' (g : ℕ) (r : ℕ) (hr : r ≤ g) : Az g ((r : ℤ) - 1) = 2 ^ r - 1 := by
  rcases r with _ | r
  · rw [Az_neg g (by norm_num)]; norm_num
  · rw [show ((r + 1 : ℕ) : ℤ) - 1 = r by push_cast; ring, Az_small g r (by omega)]

theorem Az_g1 (g : ℕ) : Az g ((g : ℤ) + 1) = 2 ^ (g + 2) - 2 := by
  rw [Az_two g _ (by omega), show (g : ℤ) + 1 - 1 = g by ring, show (g : ℤ) - g = ((0 : ℕ) : ℤ) by simp,
    Az_small g g le_rfl, Az_small g 0 (by omega)]
  ring

end OMA.P_arxiv_2010_04071_c2

namespace OMA.P_arxiv_2010_04071_c2

open OMA.S_arxiv_2010_04071_c2

open Finset

theorem fam_sum_le (g k N p : ℕ) (hp : p ≤ g) (X : ℕ → ℤ) :
    ∑ i ∈ Icc 1 p, (fam g k N i : ℤ) * X i = ∑ i ∈ Icc 1 p, X i := by
  refine sum_congr rfl fun i hi => ?_
  simp only [mem_Icc] at hi
  simp [fam, show 1 ≤ i ∧ i ≤ g by omega]

theorem fam_sum_ge (g k N p : ℕ) (hgp : g ≤ p) (hpL : p < g + k + 1) (X : ℕ → ℤ) :
    ∑ i ∈ Icc 1 p, (fam g k N i : ℤ) * X i = ∑ j ∈ Icc 1 g, X j := by
  rw [← fam_sum_le g k N g le_rfl X]
  symm
  apply sum_subset (Icc_subset_Icc_right hgp)
  intro i hi hni
  simp only [mem_Icc, not_and, not_le] at hi hni
  have : fam g k N i = 0 := by
    unfold fam; rw [if_neg (by omega), if_neg (by omega)]
  simp [this]

theorem fam_sum_L (g k N : ℕ) (X : ℕ → ℤ) :
    ∑ i ∈ Icc 1 (g + k + 1), (fam g k N i : ℤ) * X i = ∑ j ∈ Icc 1 g, X j + N * X (g + k + 1) := by
  rw [sum_Icc_succ_top (by omega), fam_sum_ge g k N (g + k) (by omega) (by omega)]
  have : fam g k N (g + k + 1) = N := by
    unfold fam; rw [if_neg (by omega), if_pos rfl]
  rw [this]

section
variable {g k N : ℕ} {H : ℕ → ℕ}

theorem B_zero (hP : IsPLRS (g + k + 1) (fam g k N) H) :
    ∀ t, 1 ≤ t → t ≤ g + 1 → brownGap H t = 0 := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro h1 h2
    rcases Nat.lt_or_ge t 2 with ht | ht
    · rw [show t = 1 by omega]; exact gap_one hP
    obtain ⟨p, rfl⟩ : ∃ p, t = p + 1 := ⟨t - 1, by omega⟩
    rw [gap_rec_lo hP p (by omega) (by omega), fam_sum_le g k N p (by omega),
      show ∑ i ∈ Icc 1 p, (fam g k N i : ℤ) = ∑ i ∈ Icc 1 p, (fam g k N i : ℤ) * 1 by simp,
      fam_sum_le g k N p (by omega)]
    rw [sum_eq_zero fun i hi => ih (p + 1 - i) (by simp at hi; omega) (by simp at hi; omega)
      (by simp at hi; omega)]
    simp

/-- Brown's gaps shifted: `Fz t = B (t + g + 2)`, zero for `t < 0`. -/
def Fz (g : ℕ) (H : ℕ → ℕ) (t : ℤ) : ℤ := if t < 0 then 0 else brownGap H (t.toNat + g + 2)

theorem Fz_neg {t : ℤ} (ht : t < 0) : Fz g H t = 0 := by simp [Fz, ht]

theorem Fz_nat (t : ℕ) : Fz g H t = brownGap H (t + g + 2) := by simp [Fz]

theorem Fz_eq (hP : IsPLRS (g + k + 1) (fam g k N) H) (n : ℕ) (hn : 1 ≤ n) :
    brownGap H n = Fz g H ((n : ℤ) - g - 2) := by
  rcases Nat.lt_or_ge n (g + 2) with h | h
  · rw [B_zero hP n hn (by omega), Fz_neg (by omega)]
  · rw [show (n : ℤ) - g - 2 = ((n - g - 2 : ℕ) : ℤ) by omega, Fz_nat,
      show n - g - 2 + g + 2 = n by omega]

/-- The shifted gap recurrence, for every `t ≥ 0`. -/
theorem Fz_rec (hP : IsPLRS (g + k + 1) (fam g k N) H) (t : ℕ) :
    Fz g H t = gs g (Fz g H) t + N * Fz g H ((t : ℤ) - (g + k + 1))
      + (if t < k then (t : ℤ) + 1 else (k : ℤ) + 2 - N) := by
  rw [Fz_nat, show t + g + 2 = (t + g + 1) + 1 by ring]
  have hconv : ∀ j ∈ Icc 1 g, brownGap H (t + g + 1 + 1 - j) = Fz g H ((t : ℤ) - j) := by
    intro j hj
    simp only [mem_Icc] at hj
    rw [Fz_eq hP _ (by omega)]
    congr 1; push_cast [show j ≤ t + g + 1 + 1 by omega]; ring
  split_ifs with htk
  · rw [gap_rec_lo hP (t + g + 1) (by omega) (by omega),
      fam_sum_ge g k N _ (by omega) (by omega),
      show ∑ i ∈ Icc 1 (t + g + 1), (fam g k N i : ℤ) =
        ∑ i ∈ Icc 1 (t + g + 1), (fam g k N i : ℤ) * 1 by simp,
      fam_sum_ge g k N _ (by omega) (by omega), sum_congr rfl hconv, gs,
      Fz_neg (t := (t : ℤ) - (g + k + 1)) (by omega)]
    simp; ring
  · rw [gap_rec_hi hP (t + g + 1) (by omega), fam_sum_L,
      show ∑ i ∈ Icc 1 (g + k + 1), (fam g k N i : ℤ) =
        ∑ i ∈ Icc 1 (g + k + 1), (fam g k N i : ℤ) * 1 by simp,
      fam_sum_L, sum_congr rfl hconv, gs, Fz_eq hP (t + g + 1 + 1 - (g + k + 1)) (by omega)]
    have : ((t + g + 1 + 1 - (g + k + 1) : ℕ) : ℤ) - g - 2 = (t : ℤ) - (g + k + 1) := by
      omega
    rw [this]; simp; push_cast; ring

end

end OMA.P_arxiv_2010_04071_c2

namespace OMA.P_arxiv_2010_04071_c2

open OMA.S_arxiv_2010_04071_c2

open Finset

section
variable {g k N : ℕ} {H : ℕ → ℕ}

/-- The first block in closed form: `a_t - (N-1) a_(t-k) + (N-2) a_(t-k-1)`. -/
def Gz (g k N : ℕ) (t : ℤ) : ℤ :=
  Az g t - ((N : ℤ) - 1) * Az g (t - k) + ((N : ℤ) - 2) * Az g (t - k - 1)

theorem Gz_neg {t : ℤ} (ht : t < 0) : Gz g k N t = 0 := by
  simp [Gz, Az_neg g ht, Az_neg g (t := t - k) (by omega), Az_neg g (t := t - k - 1) (by omega)]

theorem Gz_rec (t : ℤ) : Gz g k N t = gs g (Gz g k N) t +
    (max (t + 1) 0 - ((N : ℤ) - 1) * max (t - k + 1) 0 + ((N : ℤ) - 2) * max (t - k) 0) := by
  have h1 := Az_rec g t
  have h2 := Az_rec g (t - k)
  have h3 := Az_rec g (t - k - 1)
  have hs : gs g (Gz g k N) t = gs g (Az g) t - ((N : ℤ) - 1) * gs g (Az g) (t - k)
      + ((N : ℤ) - 2) * gs g (Az g) (t - k - 1) := by
    unfold gs Gz
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring_nf
  rw [hs]; unfold Gz
  rw [show t - k - 1 + 1 = t - k by ring] at h3
  linear_combination h1 - ((N : ℤ) - 1) * h2 + ((N : ℤ) - 2) * h3

theorem rr_eq (t : ℕ) :
    (if t < k then (t : ℤ) + 1 else (k : ℤ) + 2 - N) =
      max ((t : ℤ) + 1) 0 - ((N : ℤ) - 1) * max ((t : ℤ) - k + 1) 0
        + ((N : ℤ) - 2) * max ((t : ℤ) - k) 0 := by
  split_ifs with h
  · rw [max_eq_left (by omega), max_eq_right (by omega), max_eq_right (by omega)]; ring
  · rw [max_eq_left (by omega), max_eq_left (by omega), max_eq_left (by omega)]; ring

theorem gs_congr (F G : ℤ → ℤ) (t : ℤ) (h : ∀ j ∈ Icc 1 g, F (t - j) = G (t - j)) :
    gs g F t = gs g G t := sum_congr rfl h

theorem Fz_eq_Gz (hP : IsPLRS (g + k + 1) (fam g k N) H) :
    ∀ n : ℕ, ∀ s : ℤ, s ≤ n → s < g + k + 1 → Fz g H s = Gz g k N s := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hs hsL
    rcases lt_or_ge s 0 with h0 | h0
    · rw [Fz_neg h0, Gz_neg h0]
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    rw [Fz_rec hP m, Gz_rec, Fz_neg (t := (m : ℤ) - (g + k + 1)) (by omega), rr_eq]
    rw [gs_congr _ _ _ fun j hj => ?_]
    · ring
    · simp only [mem_Icc] at hj
      rcases lt_or_ge ((m : ℤ) - j) 0 with h1 | h1
      · rw [Fz_neg h1, Gz_neg h1]
      · exact ih (m - j) (by omega) _ (by omega) (by omega)

theorem FA (hP : IsPLRS (g + k + 1) (fam g k N) H) (t : ℕ) (ht : t < k) :
    Fz g H t = Az g t := by
  rw [Fz_eq_Gz hP t t le_rfl (by omega), Gz, Az_neg g (t := (t : ℤ) - k) (by omega),
    Az_neg g (t := (t : ℤ) - k - 1) (by omega)]
  ring

theorem FB (hP : IsPLRS (g + k + 1) (fam g k N) H) (r : ℕ) (hr : r ≤ g) :
    Fz g H ((k + r : ℕ) : ℤ) = Az g ((k + r : ℕ) : ℤ) + 1 - N * 2 ^ r := by
  rw [Fz_eq_Gz hP (k + r) _ le_rfl (by omega), Gz,
    show ((k + r : ℕ) : ℤ) - k = ((r : ℕ) : ℤ) by push_cast; ring,
    Az_small g r hr, Az_small' g r hr]
  ring

/-- Nonnegativity of the first block under the threshold. -/
theorem block_nonneg (hP : IsPLRS (g + k + 1) (fam g k N) H)
    (hN : (N : ℤ) * 2 ^ g ≤ Az g ((g + k : ℕ) : ℤ) + 1) :
    ∀ t : ℕ, t < g + k + 1 → 0 ≤ Fz g H t := by
  have down : ∀ s, s ≤ g → (N : ℤ) * 2 ^ (g - s) ≤ Az g ((k + (g - s) : ℕ) : ℤ) + 1 := by
    intro s
    induction s with
    | zero => intro _; simpa [add_comm] using hN
    | succ s ih =>
      intro hs
      have ih := ih (by omega)
      set u := k + (g - (s + 1)) with hu
      have hu1 : k + (g - s) = u + 1 := by omega
      rw [hu1] at ih
      have h2 := Az_two g ((u + 1 : ℕ) : ℤ) (by omega)
      rw [show ((u + 1 : ℕ) : ℤ) - 1 = (u : ℤ) by push_cast; ring] at h2
      have hnn := Az_nonneg g ((u : ℤ) - g)
      have e : (2 : ℤ) ^ (g - s) = 2 ^ (g - (s + 1)) * 2 := by
        rw [← pow_succ]; congr 1; omega
      rw [e] at ih
      nlinarith
  intro t ht
  rcases Nat.lt_or_ge t k with h | h
  · rw [FA hP t h]; exact Az_nonneg g _
  · obtain ⟨r, rfl⟩ : ∃ r, t = k + r := ⟨t - k, by omega⟩
    have hd := down (g - r) (by omega)
    rw [show g - (g - r) = r by omega] at hd
    rw [FB hP r (by omega)]; linarith

/-- The critical gap: completeness forces the threshold. -/
theorem crit (hP : IsPLRS (g + k + 1) (fam g k N) H) :
    brownGap H (2 * g + k + 2) = Az g ((g + k : ℕ) : ℤ) + 1 - N * 2 ^ g := by
  rw [Fz_eq hP _ (by omega), show ((2 * g + k + 2 : ℕ) : ℤ) - g - 2 = ((k + g : ℕ) : ℤ) by
    push_cast; ring, FB hP g le_rfl, add_comm g k]

end

end OMA.P_arxiv_2010_04071_c2

namespace OMA.P_arxiv_2010_04071_c2

open OMA.S_arxiv_2010_04071_c2

open Finset

theorem gs_nonneg (g : ℕ) (F : ℤ → ℤ) (t : ℤ) (h : ∀ j ∈ Icc 1 g, 0 ≤ F (t - j)) :
    0 ≤ gs g F t := sum_nonneg h

theorem gs_ge1 (g : ℕ) (hg : 1 ≤ g) (F : ℤ → ℤ) (t : ℤ) (h : ∀ j ∈ Icc 1 g, 0 ≤ F (t - j)) :
    F (t - 1) ≤ gs g F t := by
  have hmem : (1 : ℕ) ∈ Icc 1 g := by simp; omega
  have := single_le_sum (f := fun j : ℕ => F (t - j)) h hmem
  simpa [gs] using this

theorem gs_ge2 (g : ℕ) (hg : 2 ≤ g) (F : ℤ → ℤ) (t : ℤ) (h : ∀ j ∈ Icc 1 g, 0 ≤ F (t - j)) :
    F (t - 1) + F (t - 2) ≤ gs g F t := by
  have hsub : ({1, 2} : Finset ℕ) ⊆ Icc 1 g := by
    intro x hx; simp at hx; simp; omega
  have := sum_le_sum_of_subset_of_nonneg (f := fun j : ℕ => F (t - j)) hsub
    (fun i hi _ => h i hi)
  simpa [gs] using this

theorem gs_one (F : ℤ → ℤ) (t : ℤ) : gs 1 F t = F (t - 1) := by simp [gs]

section
variable {g k N : ℕ} {H : ℕ → ℕ}

theorem Fz_nonneg_of (hP : IsPLRS (g + k + 1) (fam g k N) H) (t : ℕ)
    (h : ∀ s : ℕ, s < t → 0 ≤ Fz g H s) : ∀ j ∈ Icc 1 g, 0 ≤ Fz g H ((t : ℤ) - j) := by
  intro j hj
  simp only [mem_Icc] at hj
  rcases lt_or_ge ((t : ℤ) - j) 0 with h0 | h0
  · rw [Fz_neg h0]
  · rw [show (t : ℤ) - j = ((t - j : ℕ) : ℤ) by omega]; exact h _ (by omega)

theorem Fz_L_nonneg (hP : IsPLRS (g + k + 1) (fam g k N) H) (t : ℕ)
    (h : ∀ s : ℕ, s < t → 0 ≤ Fz g H s) : 0 ≤ Fz g H ((t : ℤ) - (g + k + 1)) := by
  rcases lt_or_ge ((t : ℤ) - (g + k + 1)) 0 with h0 | h0
  · rw [Fz_neg h0]
  · rw [show (t : ℤ) - (g + k + 1) = ((t - (g + k + 1) : ℕ) : ℤ) by omega]; exact h _ (by omega)

/-- All gaps are nonnegative under the threshold, for `g ≥ 2`. -/
theorem tail_ge2 (hP : IsPLRS (g + k + 1) (fam g k N) H) (hg : 2 ≤ g) (hk : 1 ≤ k)
    (hN : (N : ℤ) * 2 ^ g ≤ Az g ((g + k : ℕ) : ℤ) + 1) : ∀ t : ℕ, 0 ≤ Fz g H t := by
  have hb := block_nonneg hP hN
  have hF0 : Fz g H ((0 : ℕ) : ℤ) = 1 := by
    rw [FA hP 0 hk, Az_small g 0 (by omega)]; norm_num
  -- if k = 1 then N ≤ 3
  have hk1 : k = 1 → N ≤ 3 := by
    intro h1; subst h1
    have := hb (1 + g) (by omega)
    rw [show 1 + g = 1 + g from rfl, FB hP g le_rfl,
      show ((1 + g : ℕ) : ℤ) = (g : ℤ) + 1 by push_cast; ring, Az_g1] at this
    have hp : (0 : ℤ) < 2 ^ g := by positivity
    rw [pow_add] at this
    by_contra hc
    have : (4 : ℤ) ≤ N := by exact_mod_cast (show 4 ≤ N by omega)
    nlinarith
  rcases le_or_gt N (k + 2) with hc | hc
  · intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      rcases Nat.lt_or_ge t (g + k + 1) with ht | ht
      · exact hb t ht
      rw [Fz_rec hP t, if_neg (by omega)]
      have := gs_nonneg g _ _ (Fz_nonneg_of hP t ih)
      have := Fz_L_nonneg hP t ih
      have : (N : ℤ) ≤ k + 2 := by exact_mod_cast hc
      positivity
  · have hk2 : 2 ≤ k := by
      by_contra h; have := hk1 (by omega); omega
    have hF1 : Fz g H ((1 : ℕ) : ℤ) = 3 := by
      rw [FA hP 1 (by omega), Az_small g 1 (by omega)]; norm_num
    have key : ∀ t : ℕ, 0 ≤ Fz g H t ∧ (g + k + 2 ≤ t → (N : ℤ) - k - 2 ≤ Fz g H t) := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        have ih0 : ∀ s : ℕ, s < t → 0 ≤ Fz g H s := fun s hs => (ih s hs).1
        rcases Nat.lt_or_ge t (g + k + 1) with ht | ht
        · exact ⟨hb t ht, fun h => by omega⟩
        have hrec := Fz_rec hP t
        rw [if_neg (by omega)] at hrec
        have hgs := Fz_nonneg_of hP t ih0
        have hL := Fz_L_nonneg hP t ih0
        have hNc : (k : ℤ) + 2 < N := by exact_mod_cast hc
        rcases Nat.lt_or_ge t (g + k + 2) with ht2 | ht2
        · -- t = L
          have htL : t = g + k + 1 := by omega
          subst htL
          have := gs_nonneg g _ _ hgs
          rw [show ((g + k + 1 : ℕ) : ℤ) - (g + k + 1) = ((0 : ℕ) : ℤ) by push_cast; ring, hF0]
            at hrec
          exact ⟨by nlinarith, fun h => by omega⟩
        have g1 := gs_ge2 g hg _ _ hgs
        rcases Nat.lt_or_ge t (g + k + 3) with ht3 | ht3
        · -- t = L + 1
          have htL : t = g + k + 2 := by omega
          subst htL
          rw [show ((g + k + 2 : ℕ) : ℤ) - (g + k + 1) = ((1 : ℕ) : ℤ) by push_cast; ring, hF1]
            at hrec
          have a1 := (ih (g + k + 1) (by omega)).1
          have a2 := ih0 (g + k) (by omega)
          rw [show ((g + k + 2 : ℕ) : ℤ) - 1 = ((g + k + 1 : ℕ) : ℤ) by push_cast; ring,
            show ((g + k + 2 : ℕ) : ℤ) - 2 = ((g + k : ℕ) : ℤ) by push_cast; ring] at g1
          exact ⟨by nlinarith, fun _ => by nlinarith⟩
        rcases Nat.lt_or_ge t (g + k + 4) with ht4 | ht4
        · -- t = L + 2: recompute the value at L + 1
          have htL : t = g + k + 3 := by omega
          subst htL
          have r1 := Fz_rec hP (g + k + 2)
          rw [if_neg (by omega), show ((g + k + 2 : ℕ) : ℤ) - (g + k + 1) = ((1 : ℕ) : ℤ) by
            push_cast; ring, hF1] at r1
          have g2 := gs_ge2 g hg _ _ (Fz_nonneg_of hP (g + k + 2) fun s hs => ih0 s (by omega))
          have b1 := ih0 (g + k + 1) (by omega)
          have b2 := ih0 (g + k) (by omega)
          rw [show ((g + k + 2 : ℕ) : ℤ) - 1 = ((g + k + 1 : ℕ) : ℤ) by push_cast; ring,
            show ((g + k + 2 : ℕ) : ℤ) - 2 = ((g + k : ℕ) : ℤ) by push_cast; ring] at g2
          rw [show ((g + k + 3 : ℕ) : ℤ) - 1 = ((g + k + 2 : ℕ) : ℤ) by push_cast; ring,
            show ((g + k + 3 : ℕ) : ℤ) - 2 = ((g + k + 1 : ℕ) : ℤ) by push_cast; ring] at g1
          exact ⟨by nlinarith, fun _ => by nlinarith⟩
        · have a1 := (ih (t - 1) (by omega)).2 (by omega)
          have a2 := (ih (t - 2) (by omega)).2 (by omega)
          rw [show (t : ℤ) - 1 = ((t - 1 : ℕ) : ℤ) by omega,
            show (t : ℤ) - 2 = ((t - 2 : ℕ) : ℤ) by omega] at g1
          exact ⟨by nlinarith, fun _ => by nlinarith⟩
    exact fun t => (key t).1

theorem Az1_bound (t : ℕ) : Az 1 (t : ℤ) + 1 ≤ ((t : ℤ) + 2) ^ 2 := by
  induction t with
  | zero => rw [Az_small 1 0 (by omega)]; norm_num
  | succ t ih =>
    rw [Az_rec 1, gs_one, max_eq_left (by omega)]
    rw [show ((t + 1 : ℕ) : ℤ) - 1 = (t : ℤ) by push_cast; ring]
    push_cast; nlinarith

/-- All gaps are nonnegative under the threshold, for `g = 1`. -/
theorem tail_g1 (hP : IsPLRS (1 + k + 1) (fam 1 k N) H) (hk : 1 ≤ k)
    (hN : (N : ℤ) * 2 ^ 1 ≤ Az 1 ((1 + k : ℕ) : ℤ) + 1) : ∀ t : ℕ, 0 ≤ Fz 1 H t := by
  have hb := block_nonneg hP hN
  -- N ≤ a_k
  have hNk : (N : ℤ) ≤ Az 1 (k : ℤ) := by
    have h2 := Az_two 1 ((1 + k : ℕ) : ℤ) (by omega)
    rw [show ((1 + k : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring] at h2
    have := Az_pos 1 le_rfl ((k : ℤ) - 1) (by omega)
    push_cast at h2 this hN
    omega
  have hFk : 1 ≤ Fz 1 H ((k + 0 : ℕ) : ℤ) := by
    rw [FB hP 0 (by omega)]; simp; omega
  have hNL : (N : ℤ) + 1 ≤ ((k : ℤ) + 2) ^ 2 := by
    have := Az1_bound k; linarith
  have key : ∀ t : ℕ, 0 ≤ Fz 1 H t ∧ ((t ≤ k ∨ k + 2 ≤ t) → 1 ≤ Fz 1 H t) ∧
      (k + 2 ≤ t → t ≤ 2 * k + 2 → ((t : ℤ) - k - 1) * (k + 2) ≤ Fz 1 H t) := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      rcases Nat.lt_or_ge t k with h | h
      · rw [FA hP t h]
        have := Az_pos 1 le_rfl t (by omega)
        exact ⟨by omega, fun _ => this, fun h' => by omega⟩
      rcases Nat.lt_or_ge t (k + 1) with h1 | h1
      · have : t = k + 0 := by omega
        rw [this]; exact ⟨by omega, fun _ => hFk, fun h' => by omega⟩
      rcases Nat.lt_or_ge t (k + 2) with h2 | h2
      · exact ⟨hb t (by omega), fun h' => by omega, fun h' => by omega⟩
      have hrec := Fz_rec hP t
      rw [if_neg (by omega), gs_one, Nat.cast_one] at hrec
      have hprev := ih (t - 1) (by omega)
      rw [show (t : ℤ) - 1 = ((t - 1 : ℕ) : ℤ) by omega] at hrec
      have hNz : (0 : ℤ) ≤ N := by positivity
      have hp0 := hprev.1
      rcases Nat.lt_or_ge t (2 * k + 3) with h3 | h3
      · -- t - L ≤ k
        have hd := (ih (t - (1 + k + 1)) (by omega)).2.1 (Or.inl (by omega))
        rw [show (t : ℤ) - (1 + k + 1) = ((t - (1 + k + 1) : ℕ) : ℤ) by omega] at hrec
        have hNd := mul_le_mul_of_nonneg_left hd hNz
        have hlow : ((t : ℤ) - k - 1) * (k + 2) ≤ Fz 1 H t := by
          rcases Nat.lt_or_ge t (k + 3) with h4 | h4
          · rw [show (t : ℤ) - k - 1 = 1 by omega]; linarith
          · have := hprev.2.2 (by omega) (by omega)
            rw [show ((t - 1 : ℕ) : ℤ) - k - 1 = (t : ℤ) - k - 2 by omega] at this
            nlinarith
        have : (1 : ℤ) ≤ ((t : ℤ) - k - 1) * (k + 2) := by
          have : (1 : ℤ) ≤ (t : ℤ) - k - 1 := by omega
          nlinarith
        exact ⟨by linarith, fun _ => by linarith, fun _ _ => hlow⟩
      rcases Nat.lt_or_ge t (2 * k + 4) with h4 | h4
      · -- t = 2L - 1
        have hd := (ih (k + 1) (by omega)).1
        rw [show (t : ℤ) - (1 + k + 1) = ((k + 1 : ℕ) : ℤ) by omega] at hrec
        have hp := hprev.2.2 (by omega) (by omega)
        rw [show ((t - 1 : ℕ) : ℤ) - k - 1 = (k : ℤ) + 1 by omega] at hp
        have : (0 : ℤ) ≤ N * Fz 1 H ((k + 1 : ℕ) : ℤ) := mul_nonneg hNz hd
        have : (1 : ℤ) ≤ Fz 1 H t := by nlinarith
        exact ⟨by linarith, fun _ => this, fun _ h' => by omega⟩
      · have hd := (ih (t - (1 + k + 1)) (by omega)).2.1 (Or.inr (by omega))
        rw [show (t : ℤ) - (1 + k + 1) = ((t - (1 + k + 1) : ℕ) : ℤ) by omega] at hrec
        have hNd := mul_le_mul_of_nonneg_left hd hNz
        have : (1 : ℤ) ≤ Fz 1 H t := by linarith
        exact ⟨by linarith, fun _ => this, fun _ h' => by omega⟩
  exact fun t => (key t).1

end

end OMA.P_arxiv_2010_04071_c2

namespace OMA.P_arxiv_2010_04071_c2

open OMA.S_arxiv_2010_04071_c2

open Finset

section
variable {g k N : ℕ} {H : ℕ → ℕ}

theorem all_nonneg (hP : IsPLRS (g + k + 1) (fam g k N) H) (hg : 1 ≤ g) (hk : 1 ≤ k)
    (hN : (N : ℤ) * 2 ^ g ≤ Az g ((g + k : ℕ) : ℤ) + 1) : ∀ t : ℕ, 0 ≤ Fz g H t := by
  rcases Nat.lt_or_ge g 2 with h | h
  · obtain rfl : g = 1 := by omega
    exact tail_g1 hP hk hN
  · exact tail_ge2 hP h hk hN

theorem complete_iff_int (hP : IsPLRS (g + k + 1) (fam g k N) H) (hg : 1 ≤ g) (hk : 1 ≤ k) :
    IsComplete H ↔ (N : ℤ) * 2 ^ g ≤ Az g ((g + k : ℕ) : ℤ) + 1 := by
  rw [plrs_complete_iff hP]
  constructor
  · intro h
    have := h (2 * g + k + 2) (by omega)
    rw [crit hP] at this; linarith
  · intro hN n hn
    rw [Fz_eq hP n hn]
    rcases lt_or_ge ((n : ℤ) - g - 2) 0 with h0 | h0
    · rw [Fz_neg h0]
    · rw [show (n : ℤ) - g - 2 = ((n - g - 2 : ℕ) : ℤ) by omega]
      exact all_nonneg hP hg hk hN _

theorem two_L_family (hP : IsPLRS (g + k + 1) (fam g k N) H) (hg : 1 ≤ g) (hk : 1 ≤ k)
    (h : ∀ n, 1 ≤ n → n ≤ 2 * (g + k + 1) - 1 → 0 ≤ brownGap H n) : IsComplete H := by
  rw [complete_iff_int hP hg hk]
  have := h (2 * g + k + 2) (by omega) (by omega)
  rw [crit hP] at this; linarith

end

/-- `U = a^(g+1) - a^(g)` is nonnegative and dominates `a^(g+1)` shifted by `g + 1`. -/
theorem U_rec (g : ℕ) (t : ℤ) :
    Az (g + 1) t - Az g t = gs g (fun s => Az (g + 1) s - Az g s) t + Az (g + 1) (t - (g + 1)) := by
  have h1 := Az_rec (g + 1) t
  have h2 := Az_rec g t
  unfold gs at *
  rw [sum_Icc_succ_top (by omega)] at h1
  rw [sum_sub_distrib]
  push_cast at h1
  linarith

theorem U_nonneg (g : ℕ) : ∀ n : ℕ, ∀ t : ℤ, t ≤ n → 0 ≤ Az (g + 1) t - Az g t := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t ht
    rcases lt_or_ge t 0 with h0 | h0
    · rw [Az_neg _ h0, Az_neg _ h0]; simp
    rw [U_rec]
    have := Az_nonneg (g + 1) (t - (g + 1))
    have : 0 ≤ gs g (fun s => Az (g + 1) s - Az g s) t := by
      apply sum_nonneg
      intro j hj
      simp only [mem_Icc] at hj
      rcases lt_or_ge (t - j) 0 with h1 | h1
      · simp [Az_neg _ h1]
      · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h0
        exact ih (m - 1) (by omega) _ (by omega)
    linarith

theorem M_mono_int (g k : ℕ) (hg : 1 ≤ g) (hk : 1 ≤ k) :
    2 * (Az g ((g + k : ℕ) : ℤ) + 1) < Az (g + 1) ((g + 1 + k : ℕ) : ℤ) + 1 := by
  have h2 := Az_two (g + 1) ((g + 1 + k : ℕ) : ℤ) (by omega)
  rw [show ((g + 1 + k : ℕ) : ℤ) - 1 = ((g + k : ℕ) : ℤ) by push_cast; ring,
    show ((g + k : ℕ) : ℤ) - ((g + 1 : ℕ) : ℤ) = (k : ℤ) - 1 by push_cast; ring] at h2
  have hU := U_rec g ((g + k : ℕ) : ℤ)
  rw [show ((g + k : ℕ) : ℤ) - (g + 1) = (k : ℤ) - 1 by push_cast; ring] at hU
  have hgs : 0 ≤ gs g (fun s => Az (g + 1) s - Az g s) ((g + k : ℕ) : ℤ) := by
    apply sum_nonneg; intro j _; exact U_nonneg g (g + k) _ (by omega)
  have hpos := Az_pos (g + 1) (by omega) ((k : ℤ) - 1) (by omega)
  linarith

end OMA.P_arxiv_2010_04071_c2

namespace OMA.P_arxiv_2010_04071_c2

open OMA.S_arxiv_2010_04071_c2

open Finset

/-- A PLRS for any admissible coefficient list. -/
def plrsSeq (L : ℕ) (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | (n + 2) => (∑ i ∈ (Icc 1 (min (n + 1) L)).attach, c i.1 * plrsSeq L c (n + 2 - i.1)) +
      (if n + 1 < L then 1 else 0)
decreasing_by
  have := (mem_Icc.1 i.2).1
  omega

theorem plrsSeq_succ (L : ℕ) (c : ℕ → ℕ) (n : ℕ) (hn : 1 ≤ n) :
    plrsSeq L c (n + 1) = (∑ i ∈ Icc 1 (min n L), c i * plrsSeq L c (n + 1 - i)) +
      (if n < L then 1 else 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [plrsSeq]
  congr 1
  exact sum_attach (Icc 1 (min (m + 1) L)) (fun i => c i * plrsSeq L c (m + 1 + 1 - i))

theorem plrsSeq_isPLRS (L : ℕ) (c : ℕ → ℕ) (hL : 0 < L) (h1 : 0 < c 1) (hLc : 0 < c L) :
    IsPLRS L c (plrsSeq L c) := by
  refine ⟨hL, h1, hLc, by rw [plrsSeq], ?_, ?_⟩
  · intro n hn hnL
    rw [plrsSeq_succ L c n hn, min_eq_left hnL.le, if_pos hnL]
  · intro n hn
    rw [plrsSeq_succ L c n (by omega), min_eq_right hn, if_neg (by omega), add_zero]

/-- The coefficient list `[1, 0, 2, 2, 1, 4, 1, 4, 2, 2, 3, 1, 2]`. -/
def c13 : ℕ → ℕ := fun i => [0, 1, 0, 2, 2, 1, 4, 1, 4, 2, 2, 3, 1, 2].getD i 0

set_option maxHeartbeats 4000000 in
theorem ex13_vals (H : ℕ → ℕ) (h : IsPLRS 13 c13 H) :
    H 1 = 1 ∧ H 2 = 2 ∧ H 3 = 3 ∧ H 4 = 6 ∧ H 5 = 13 ∧ H 6 = 25 ∧ H 7 = 50 ∧ H 8 = 101 ∧ H 9 = 202 ∧ H 10 = 403 ∧ H 11 = 807 ∧ H 12 = 1614 ∧ H 13 = 3228 ∧ H 14 = 6455 ∧ H 15 = 12910 ∧ H 16 = 25820 ∧ H 17 = 51641 ∧ H 18 = 103281 ∧ H 19 = 206563 ∧ H 20 = 413126 ∧ H 21 = 826252 ∧ H 22 = 1652503 ∧ H 23 = 3305007 ∧ H 24 = 6610013 ∧ H 25 = 13220027 ∧ H 26 = 26440053 ∧ H 27 = 52880106 ∧ H 28 = 105760212 ∧ H 29 = 211520426 := by
  obtain ⟨-, -, -, e1, hlo, hhi⟩ := h
  have e2 : H 2 = 2 := by
    rw [hlo 1 (by norm_num) (by norm_num), show Icc 1 1 = {1} by decide]
    simp [c13, e1]
  have e3 : H 3 = 3 := by
    rw [hlo 2 (by norm_num) (by norm_num), show Icc 1 2 = {1,2} by decide]
    simp [c13, e1, e2]
  have e4 : H 4 = 6 := by
    rw [hlo 3 (by norm_num) (by norm_num), show Icc 1 3 = {1,2,3} by decide]
    simp [c13, e1, e2, e3]
  have e5 : H 5 = 13 := by
    rw [hlo 4 (by norm_num) (by norm_num), show Icc 1 4 = {1,2,3,4} by decide]
    simp [c13, e1, e2, e3, e4]
  have e6 : H 6 = 25 := by
    rw [hlo 5 (by norm_num) (by norm_num), show Icc 1 5 = {1,2,3,4,5} by decide]
    simp [c13, e1, e2, e3, e4, e5]
  have e7 : H 7 = 50 := by
    rw [hlo 6 (by norm_num) (by norm_num), show Icc 1 6 = {1,2,3,4,5,6} by decide]
    simp [c13, e1, e2, e3, e4, e5, e6]
  have e8 : H 8 = 101 := by
    rw [hlo 7 (by norm_num) (by norm_num), show Icc 1 7 = {1,2,3,4,5,6,7} by decide]
    simp [c13, e1, e2, e3, e4, e5, e6, e7]
  have e9 : H 9 = 202 := by
    rw [hlo 8 (by norm_num) (by norm_num), show Icc 1 8 = {1,2,3,4,5,6,7,8} by decide]
    simp [c13, e1, e2, e3, e4, e5, e6, e7, e8]
  have e10 : H 10 = 403 := by
    rw [hlo 9 (by norm_num) (by norm_num), show Icc 1 9 = {1,2,3,4,5,6,7,8,9} by decide]
    simp [c13, e1, e2, e3, e4, e5, e6, e7, e8, e9]
  have e11 : H 11 = 807 := by
    rw [hlo 10 (by norm_num) (by norm_num), show Icc 1 10 = {1,2,3,4,5,6,7,8,9,10} by decide]
    simp [c13, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
  have e12 : H 12 = 1614 := by
    rw [hlo 11 (by norm_num) (by norm_num), show Icc 1 11 = {1,2,3,4,5,6,7,8,9,10,11} by decide]
    simp [c13, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
  have e13 : H 13 = 3228 := by
    rw [hlo 12 (by norm_num) (by norm_num), show Icc 1 12 = {1,2,3,4,5,6,7,8,9,10,11,12} by decide]
    simp [c13, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]
  have e14 : H 14 = 6455 := by
    rw [hhi 13 (by norm_num), show Icc 1 13 = {1,2,3,4,5,6,7,8,9,10,11,12,13} by decide]
    simp [c13, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13]
  have e15 : H 15 = 12910 := by
    rw [hhi 14 (by norm_num), show Icc 1 13 = {1,2,3,4,5,6,7,8,9,10,11,12,13} by decide]
    simp [c13, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]
  have e16 : H 16 = 25820 := by
    rw [hhi 15 (by norm_num), show Icc 1 13 = {1,2,3,4,5,6,7,8,9,10,11,12,13} by decide]
    simp [c13, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15]
  have e17 : H 17 = 51641 := by
    rw [hhi 16 (by norm_num), show Icc 1 13 = {1,2,3,4,5,6,7,8,9,10,11,12,13} by decide]
    simp [c13, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16]
  have e18 : H 18 = 103281 := by
    rw [hhi 17 (by norm_num), show Icc 1 13 = {1,2,3,4,5,6,7,8,9,10,11,12,13} by decide]
    simp [c13, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17]
  have e19 : H 19 = 206563 := by
    rw [hhi 18 (by norm_num), show Icc 1 13 = {1,2,3,4,5,6,7,8,9,10,11,12,13} by decide]
    simp [c13, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18]
  have e20 : H 20 = 413126 := by
    rw [hhi 19 (by norm_num), show Icc 1 13 = {1,2,3,4,5,6,7,8,9,10,11,12,13} by decide]
    simp [c13, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19]
  have e21 : H 21 = 826252 := by
    rw [hhi 20 (by norm_num), show Icc 1 13 = {1,2,3,4,5,6,7,8,9,10,11,12,13} by decide]
    simp [c13, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20]
  have e22 : H 22 = 1652503 := by
    rw [hhi 21 (by norm_num), show Icc 1 13 = {1,2,3,4,5,6,7,8,9,10,11,12,13} by decide]
    simp [c13, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21]
  have e23 : H 23 = 3305007 := by
    rw [hhi 22 (by norm_num), show Icc 1 13 = {1,2,3,4,5,6,7,8,9,10,11,12,13} by decide]
    simp [c13, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22]
  have e24 : H 24 = 6610013 := by
    rw [hhi 23 (by norm_num), show Icc 1 13 = {1,2,3,4,5,6,7,8,9,10,11,12,13} by decide]
    simp [c13, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23]
  have e25 : H 25 = 13220027 := by
    rw [hhi 24 (by norm_num), show Icc 1 13 = {1,2,3,4,5,6,7,8,9,10,11,12,13} by decide]
    simp [c13, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24]
  have e26 : H 26 = 26440053 := by
    rw [hhi 25 (by norm_num), show Icc 1 13 = {1,2,3,4,5,6,7,8,9,10,11,12,13} by decide]
    simp [c13, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25]
  have e27 : H 27 = 52880106 := by
    rw [hhi 26 (by norm_num), show Icc 1 13 = {1,2,3,4,5,6,7,8,9,10,11,12,13} by decide]
    simp [c13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26]
  have e28 : H 28 = 105760212 := by
    rw [hhi 27 (by norm_num), show Icc 1 13 = {1,2,3,4,5,6,7,8,9,10,11,12,13} by decide]
    simp [c13, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27]
  have e29 : H 29 = 211520426 := by
    rw [hhi 28 (by norm_num), show Icc 1 13 = {1,2,3,4,5,6,7,8,9,10,11,12,13} by decide]
    simp [c13, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28]
  exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29⟩

set_option maxHeartbeats 4000000 in
theorem ex13 : ∃ (L : ℕ) (c H : ℕ → ℕ), 2 ≤ L ∧ IsPLRS L c H ∧
    (∀ n, 1 ≤ n → n ≤ 2 * L - 1 → 0 ≤ brownGap H n) ∧ ¬ IsComplete H := by
  have hP := plrsSeq_isPLRS 13 c13 (by norm_num) (by decide) (by decide)
  set H := plrsSeq 13 c13
  have v := ex13_vals H hP
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29⟩ := v
  refine ⟨13, c13, H, by norm_num, hP, ?_, ?_⟩
  · intro n hn1 hn2
    interval_cases n
    · rw [brownGap, show Ico 1 1 = (∅ : Finset ℕ) by decide]; simp [v1]
    · rw [brownGap, show Ico 1 2 = ({1} : Finset ℕ) by decide]; simp [v1, v2]
    · rw [brownGap, show Ico 1 3 = ({1,2} : Finset ℕ) by decide]; simp [v1, v2, v3]
    · rw [brownGap, show Ico 1 4 = ({1,2,3} : Finset ℕ) by decide]; simp [v1, v2, v3, v4]
    · rw [brownGap, show Ico 1 5 = ({1,2,3,4} : Finset ℕ) by decide]; simp [v1, v2, v3, v4, v5]
    · rw [brownGap, show Ico 1 6 = ({1,2,3,4,5} : Finset ℕ) by decide]; simp [v1, v2, v3, v4, v5, v6]
    · rw [brownGap, show Ico 1 7 = ({1,2,3,4,5,6} : Finset ℕ) by decide]; simp [v1, v2, v3, v4, v5, v6, v7]
    · rw [brownGap, show Ico 1 8 = ({1,2,3,4,5,6,7} : Finset ℕ) by decide]; simp [v1, v2, v3, v4, v5, v6, v7, v8]
    · rw [brownGap, show Ico 1 9 = ({1,2,3,4,5,6,7,8} : Finset ℕ) by decide]; simp [v1, v2, v3, v4, v5, v6, v7, v8, v9]
    · rw [brownGap, show Ico 1 10 = ({1,2,3,4,5,6,7,8,9} : Finset ℕ) by decide]; simp [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10]
    · rw [brownGap, show Ico 1 11 = ({1,2,3,4,5,6,7,8,9,10} : Finset ℕ) by decide]; simp [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]
    · rw [brownGap, show Ico 1 12 = ({1,2,3,4,5,6,7,8,9,10,11} : Finset ℕ) by decide]; simp [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
    · rw [brownGap, show Ico 1 13 = ({1,2,3,4,5,6,7,8,9,10,11,12} : Finset ℕ) by decide]; simp [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
    · rw [brownGap, show Ico 1 14 = ({1,2,3,4,5,6,7,8,9,10,11,12,13} : Finset ℕ) by decide]; simp [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14]
    · rw [brownGap, show Ico 1 15 = ({1,2,3,4,5,6,7,8,9,10,11,12,13,14} : Finset ℕ) by decide]; simp [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]
    · rw [brownGap, show Ico 1 16 = ({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15} : Finset ℕ) by decide]; simp [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]
    · rw [brownGap, show Ico 1 17 = ({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16} : Finset ℕ) by decide]; simp [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17]
    · rw [brownGap, show Ico 1 18 = ({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17} : Finset ℕ) by decide]; simp [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
    · rw [brownGap, show Ico 1 19 = ({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18} : Finset ℕ) by decide]; simp [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]
    · rw [brownGap, show Ico 1 20 = ({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19} : Finset ℕ) by decide]; simp [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20]
    · rw [brownGap, show Ico 1 21 = ({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20} : Finset ℕ) by decide]; simp [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21]
    · rw [brownGap, show Ico 1 22 = ({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21} : Finset ℕ) by decide]; simp [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22]
    · rw [brownGap, show Ico 1 23 = ({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22} : Finset ℕ) by decide]; simp [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23]
    · rw [brownGap, show Ico 1 24 = ({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23} : Finset ℕ) by decide]; simp [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24]
    · rw [brownGap, show Ico 1 25 = ({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24} : Finset ℕ) by decide]; simp [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25]
  · intro hc
    have := brown_nec H (plrs_mono' hP) hc 29 (by norm_num)
    rw [brownGap, show Ico 1 29 = ({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28} : Finset ℕ) by decide] at this
    simp [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29] at this

end OMA.P_arxiv_2010_04071_c2

namespace OMA.P_arxiv_2010_04071_c2

open OMA.S_arxiv_2010_04071_c2

open Finset

theorem M_eq' (g k : ℕ) :
    (PowerSeries.coeff (g + k) (((1 - PowerSeries.X) ^ 2 *
      (1 - ∑ j ∈ Icc 1 g, (PowerSeries.X : PowerSeries ℚ) ^ j))⁻¹) + 1) / 2 ^ g =
      ((Az g ((g + k : ℕ) : ℤ) : ℚ) + 1) / 2 ^ g := by
  rw [coeff_inv_eq, Az_nat]

theorem thr_iff (g k N : ℕ) :
    (N : ℚ) ≤ ((Az g ((g + k : ℕ) : ℤ) : ℚ) + 1) / 2 ^ g ↔
      (N : ℤ) * 2 ^ g ≤ Az g ((g + k : ℕ) : ℤ) + 1 := by
  rw [le_div_iff₀ (by positivity)]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

theorem Az_ge (g : ℕ) (hg : 1 ≤ g) (d : ℕ) : Az g (g : ℤ) + d ≤ Az g ((g + d : ℕ) : ℤ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have := Az_step g hg ((g + (d + 1) : ℕ) : ℤ) (by omega)
    rw [show ((g + (d + 1) : ℕ) : ℤ) - 1 = ((g + d : ℕ) : ℤ) by push_cast; ring] at this
    push_cast at *; linarith

end OMA.P_arxiv_2010_04071_c2

open OMA.P_arxiv_2010_04071_c2 OMA.S_arxiv_2010_04071_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2010_04071_c2.main := by
  have hM : ∀ g k : ℕ, M g k = ((Az g ((g + k : ℕ) : ℤ) : ℚ) + 1) / 2 ^ g := fun g k => M_eq' g k
  have part1 : ∀ g k N : ℕ, 1 ≤ g → 1 ≤ k → 1 ≤ N → ∀ H : ℕ → ℕ,
      IsPLRS (g + k + 1) (fam g k N) H → (IsComplete H ↔ (N : ℚ) ≤ M g k) := by
    intro g k N hg hk _ H hP
    rw [complete_iff_int hP hg hk, hM, thr_iff]
  have exists_H : ∀ g k N : ℕ, 1 ≤ g → 1 ≤ k → 1 ≤ N →
      ∃ H : ℕ → ℕ, IsPLRS (g + k + 1) (fam g k N) H := by
    intro g k N hg hk hN
    refine ⟨_, plrsSeq_isPLRS (g + k + 1) (fam g k N) (by omega) ?_ ?_⟩
    · unfold fam; rw [if_pos ⟨le_rfl, hg⟩]; norm_num
    · unfold fam; rw [if_neg (by omega), if_pos rfl]; omega
  have Mpos : ∀ g k : ℕ, 1 ≤ g → (1 : ℚ) ≤ M g k := by
    intro g k hg
    rw [hM]
    have h1 := Az_ge g hg k
    have h2 := Az_small g g le_rfl
    have : (2 : ℤ) ^ g ≤ 2 ^ (g + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 := (thr_iff g k 1).2 (by push_cast at h1 ⊢; linarith)
    simpa using h3
  refine ⟨part1, ?_, ?_, ?_, ?_, exists_H, ex13⟩
  · intro g k hg hk
    have hM0 : (0 : ℚ) ≤ M g k := le_trans zero_le_one (Mpos g k hg)
    refine ⟨⟨Nat.le_floor (by exact_mod_cast Mpos g k hg), fun H hP => ?_⟩, ?_⟩
    · exact (part1 g k _ hg hk (Nat.le_floor (by exact_mod_cast Mpos g k hg)) H hP).2
        (Nat.floor_le hM0)
    · rintro N ⟨hN, hall⟩
      obtain ⟨H, hP⟩ := exists_H g k N hg hk hN
      exact Nat.le_floor ((part1 g k N hg hk hN H hP).1 (hall H hP))
  · intro g k hg hk
    rw [hM, hM, div_lt_div_iff₀ (by positivity) (by positivity)]
    have := M_mono_int g k hg hk
    have h' : (2 : ℚ) * ((Az g ((g + k : ℕ) : ℤ) : ℚ) + 1) < (Az (g + 1) ((g + 1 + k : ℕ) : ℤ) : ℚ) + 1 := by
      exact_mod_cast this
    rw [pow_succ]
    have hp : (0 : ℚ) < 2 ^ g := by positivity
    nlinarith
  · intro g k N hg hk hN H H' hP hP' hc
    have h1 := (part1 g k N hg hk hN H hP).1 hc
    have hlt : M g k < M (g + 1) k := by
      rw [hM, hM, div_lt_div_iff₀ (by positivity) (by positivity)]
      have := M_mono_int g k hg hk
      have h' : (2 : ℚ) * ((Az g ((g + k : ℕ) : ℤ) : ℚ) + 1) < (Az (g + 1) ((g + 1 + k : ℕ) : ℤ) : ℚ) + 1 := by
        exact_mod_cast this
      rw [pow_succ]
      have hp : (0 : ℚ) < 2 ^ g := by positivity
      nlinarith
    exact (part1 (g + 1) k N (by omega) hk hN H' hP').2 (le_of_lt (lt_of_le_of_lt h1 hlt))
  · intro g k N hg hk _ H hP h
    exact two_L_family hP hg hk h
