import OMAReductions.R_oeis_a001083_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A001083 and https://oeis.org/A000002

/-!
# Singleton runs and the normalized length of a Kolakoski prefix

Two applications of the run law compress the discrepancy. First group the
letters of a prefix by runs, then group the resulting alternating sum by
runs again. In the second pass, every doubleton disappears. The remaining
terms, with signs determined by the starting positions of the singleton
runs, give an exact telescoping formula for the normalized length.

This separates cancellation in a signed series from locating the constant.
For the second task even sporadic visits on the dyadic subsequence suffice.
Both conditions are necessary. No absolute convergence is assumed.
-/

namespace OMA.R_oeis_a001083_R1_H2_R1

open OMA.S_oeis_a001083 Finset Filter Topology

theorem first_pass {K : ℕ → ℕ} (h : IsKolakoski K) (m : ℕ) :
    2 * (S K (S K m) : ℝ) - 3 * S K m =
      ∑ k ∈ range m, (-1:ℝ)^(k+1) * (K k : ℝ) := by
  induction m with
  | zero => simp [S]
  | succ m ih =>
    have h0 : K (S K m) = if m % 2 = 0 then 1 else 2 := by
      simpa [S] using h.2.2 m 0 (by have := h.1 m; omega)
    have sn (t : ℕ) : S K (t+1) = S K t + K t := by simp [S,sum_range_succ]
    rw [sn m, sum_range_succ, ← ih]
    have sign : (-1:ℝ)^m = if m % 2 = 0 then 1 else -1 := by
      split
      · exact (Nat.even_iff.mpr (by assumption)).neg_one_pow
      · exact (show Odd m from ⟨m/2,by omega⟩).neg_one_pow
    rcases h.1 m with one | two
    · rw [one,sn,h0,pow_succ,sign]
      split <;> push_cast <;> ring
    · have h1 : K (S K m+1) = if m % 2 = 0 then 1 else 2 :=
        h.2.2 m 1 (by omega)
      rw [two,show S K m + 2 = S K m + 1 + 1 by omega,sn (S K m+1),sn (S K m),
        h0,h1,pow_succ,sign]
      split <;> push_cast <;> ring

theorem singletons {K : ℕ → ℕ} (h : IsKolakoski K) (m : ℕ) :
    2 * (S K (S K (S K m)) : ℝ) - 3 * S K (S K m) =
      ∑ k ∈ range m, if K k = 1 then
        (-1:ℝ)^(S K k+1) * (if k % 2 = 0 then 1 else 2) else 0 := by
  rw [first_pass h]
  induction m with
  | zero => simp [S]
  | succ m ih =>
    have h0 : K (S K m) = if m % 2 = 0 then 1 else 2 := by
      simpa [S] using h.2.2 m 0 (by have := h.1 m; omega)
    have sn : S K (m+1) = S K m + K m := by simp [S,sum_range_succ]
    rw [sn, sum_range_succ (n:=m), ← ih]
    rcases h.1 m with one | two
    · rw [one,sum_range_succ,h0,if_pos rfl]
      split <;> norm_num
    · have h1 : K (S K m+1) = if m % 2 = 0 then 1 else 2 :=
        h.2.2 m 1 (by omega)
      rw [two,show S K m+2 = S K m+1+1 by omega,sum_range_succ,sum_range_succ,
        h0,h1,if_neg (by decide : (2:ℕ) ≠ 1),pow_succ _ (S K m+1)]
      ring

theorem start {K : ℕ → ℕ} (h : IsKolakoski K) : a K 5 = 5 ∧ ¬ Function.Injective K := by
  have h1 : K 1 = 2 := by simpa [h.2.1] using h.2.2 1 0 (by have := h.1 1; omega)
  have h2 : K 2 = 2 := by simpa [h.2.1] using h.2.2 1 1 (by omega)
  exact ⟨by norm_num [a,S,sum_range_succ,h.2.1,h1,h2],
    fun e => absurd (e (h1.trans h2.symm)) (by decide)⟩

theorem difference {K : ℕ → ℕ} (h : IsKolakoski K) (n : ℕ) :
    (a K (n+6) : ℝ) / (3/2:ℝ)^(n+6) - (a K (n+5) : ℝ) / (3/2:ℝ)^(n+5) =
      (∑ k ∈ range (a K (n+3)), if K k = 1 then
        (-1:ℝ)^(S K k+1) * (if k % 2 = 0 then 1 else 2) else 0) /
          (2 * (3/2:ℝ)^(n+6)) := by
  rw [← singletons h]
  have e : a K (n+5) = S K (S K (a K (n+3))) := by rw [a,a]
  have e' : a K (n+6) = S K (a K (n+5)) := by rw [a]
  rw [e',e,show (3/2:ℝ)^(n+6) = (3/2:ℝ)^(n+5) * (3/2) from pow_succ _ (n+5)]
  field_simp

theorem expansion {K : ℕ → ℕ} (h : IsKolakoski K) (N : ℕ) :
    (∑ n ∈ range N, (∑ k ∈ range (a K (n+3)), if K k = 1 then
       (-1:ℝ)^(S K k+1) * (if k % 2 = 0 then 1 else 2) else 0) /
       (2 * (3/2:ℝ)^(n+6))) =
    (a K (N+5) : ℝ) / (3/2:ℝ)^(N+5) - 160/243 := by
  simp_rw [← difference h]
  induction N with
  | zero => norm_num [(start h).1]
  | succ N ih =>
    rw [sum_range_succ,ih,show N.succ+5=N+6 by omega]
    ring

/-- Ordinary convergence of the partial sums of the signed singleton series. -/
def H1 : Prop :=
  ∀ K : ℕ → ℕ, IsKolakoski K →
    CauchySeq (fun N : ℕ => ∑ n ∈ range N, (∑ k ∈ range (a K (n+3)), if K k = 1 then
       (-1:ℝ)^(S K k+1) * (if k % 2 = 0 then 1 else 2) else 0) /
       (2 * (3/2:ℝ)^(n+6)))

/-- The normalized lengths visit every enlarged target interval along
arbitrarily large indices of the form 2^j + 5. -/
def H2 : Prop :=
  ∀ K : ℕ → ℕ, IsKolakoski K → ∀ ε : ℝ, 0 < ε → ∀ J : ℕ, ∃ j ≥ J,
    0.5819 - ε ≤ (a K (2^j+5) : ℝ) / (3/2:ℝ)^(2^j+5) ∧
    (a K (2^j+5) : ℝ) / (3/2:ℝ)^(2^j+5) ≤ 0.5820 + ε

theorem locate {u : ℕ → ℝ} {c : ℝ} (lim : Tendsto u atTop (𝓝 c))
    (visit : ∀ ε : ℝ, 0 < ε → ∀ J : ℕ, ∃ j ≥ J,
      0.5819 - ε ≤ u (2^j) ∧ u (2^j) ≤ 0.5820 + ε) :
    0.5819 ≤ c ∧ c ≤ 0.5820 := by
  have bounds (ε : ℝ) (hε : 0 < ε) : 0.5819 ≤ c + ε ∧ c ≤ 0.5820 + ε := by
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp lim (ε/2) (half_pos hε)
    obtain ⟨j,hj,l,r⟩ := visit (ε/2) (half_pos hε) N
    have d := hN (2^j) (hj.trans (Nat.lt_two_pow_self (n:=j)).le)
    rw [Real.dist_eq, abs_lt] at d
    constructor <;> linarith
  exact ⟨le_of_forall_pos_le_add fun e he => (bounds e he).1,
    le_of_forall_pos_le_add fun e he => (bounds e he).2⟩

theorem main : H1 → H2 → OMA.R_oeis_a001083_R1.H2 := by
  intro conv visit K _ h
  have hs := conv K h
  simp_rw [expansion h] at hs
  obtain ⟨s,hs⟩ := cauchySeq_tendsto_of_complete hs
  have full := hs.add_const (160/243)
  simp only [sub_add_cancel] at full
  obtain ⟨hl,hu⟩ := locate full (visit K h)
  refine ⟨s+160/243,hl,hu,?_⟩
  exact (tendsto_add_atTop_iff_nat 5).mp full

theorem converse (goal : OMA.R_oeis_a001083_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro K h
    obtain ⟨c,_,_,lim⟩ := goal K (start h).2 h
    simp_rw [expansion h]
    exact (((tendsto_add_atTop_iff_nat 5).mpr lim).sub_const (160/243)).cauchySeq
  · intro K h ε he J
    obtain ⟨c,l,r,lim⟩ := goal K (start h).2 h
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp lim ε he
    let j := max N J
    have hn : N ≤ j := le_max_left _ _
    have pow : j < 2^j := Nat.lt_two_pow_self
    have d := hN (2^j+5) (by omega)
    rw [Real.dist_eq,abs_lt] at d
    exact ⟨j,le_max_right _ _,by linarith,by linarith⟩

end OMA.R_oeis_a001083_R1_H2_R1
