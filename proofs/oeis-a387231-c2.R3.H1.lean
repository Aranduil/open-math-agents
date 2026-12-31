import OMAReductions.R_oeis_a387231_c2_R3
import Mathlib

/- Compare the prime part of the residue-class L-series with the zeta
series on successive intervals [N - N/5, N). A uniform shortage in all
late intervals would contradict the lower bound at the pole. -/

namespace ProgressionBoxes

open Finset Filter ArithmeticFunction vonMangoldt LSeries
open scoped Topology

noncomputable def weight (q n : ℕ) : ℝ :=
  if n.Prime then residueClass (-1 : ZMod q) n else 0

noncomputable def rest (q n : ℕ) : ℝ :=
  (if n.Prime then 0 else residueClass (-1 : ZMod q) n) / (n : ℝ)

theorem log_bound {n T : ℕ} (hn : 0 < n) (h : n ≤ 2*T) :
    Real.log n ≤ 2 * (↑(Nat.log 2 T) + 1 : ℝ) := by
  have hu : n ≤ 2 ^ (Nat.log 2 T + 2) := by
    rw [pow_succ, Nat.mul_comm]
    exact h.trans (Nat.mul_le_mul_left 2 (Nat.lt_pow_succ_log_self (by decide : 1 < 2) T).le)
  have hv : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 T + 2) := by exact_mod_cast hu
  refine (Real.log_le_log (by positivity) hv).trans ?_
  rw [Real.log_pow]
  push_cast
  have hc : (0 : ℝ) ≤ Nat.log 2 T := by positivity
  nlinarith [Real.log_two_lt_d9]

theorem window {q C T N : ℕ} {s : ℝ}
    (hs : s ∈ Set.Ioc (1 : ℝ) 2) (ht : 0 < T) 
    (hn : 4*N ≤ 5*T) (hw : T ≤ 8*(N-T))
    (few : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p ∧ q ∣ p+1 ∧ T ≤ p ∧ 4*p ≤ 5*T) →
      C * (Nat.log 2 T + 1) * S.card < T) :
    (C : ℝ) * (∑ n ∈ Ico T N, weight q n / (n : ℝ)^s) ≤
      64 * ∑ n ∈ Ico T N, 1 / (n : ℝ)^s := by
  let S := (Ico T N).filter (fun n => Nat.Prime n ∧ q ∣ n+1)
  have hc := few S (by
    intro p hp
    obtain ⟨hp, hpr, hd⟩ := mem_filter.mp hp
    obtain ⟨hl,hu⟩ := mem_Ico.mp hp
    exact ⟨hpr,hd,hl,by omega⟩)
  have hcr : (C : ℝ) * (↑(Nat.log 2 T) + 1) * S.card ≤ 8 * (↑(N-T) : ℝ) := by
    exact_mod_cast hc.le.trans hw
  have hs0 : 0 ≤ s := by linarith [hs.1]
  have hT : 0 < (T : ℝ)^s := by positivity
  have hsum : (∑ n ∈ Ico T N, weight q n / (n : ℝ)^s) ≤
      S.card * (2 * (↑(Nat.log 2 T) + 1) / (T : ℝ)^s) := by
    refine le_trans (b := ∑ n ∈ S, weight q n / (n : ℝ)^s) ?_ ?_
    · exact (sum_subset (filter_subset _ _) (by
        intro n hn' hnS
        have hoff : ¬ (Nat.Prime n ∧ q ∣ n+1) := fun h => hnS (mem_filter.mpr ⟨hn',h⟩)
        by_cases hp : n.Prime
        · have hne : (n : ZMod q) ≠ -1 := by
            intro he
            apply hoff
            refine ⟨hp,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
            rw [Nat.cast_add,Nat.cast_one,he,neg_add_cancel]
          simp [weight, hp, residueClass, hne]
        · simp [weight,hp])).symm.le
    · rw [← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro n hmem
      obtain ⟨hmem,hp,_⟩ := mem_filter.mp hmem
      obtain ⟨hl,hu⟩ := mem_Ico.mp hmem
      have hlog := (residueClass_le (-1 : ZMod q) n).trans
        (vonMangoldt_le_log.trans (log_bound hp.pos (T := T) (by omega)))
      rw [weight, if_pos hp]
      exact div_le_div₀ (by positivity) hlog hT (Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast hl) hs0)
  have hlow : (↑(N-T) : ℝ) * (1 / (4 * (T : ℝ)^s)) ≤
      ∑ n ∈ Ico T N, 1 / (n : ℝ)^s := by
    rw [← Nat.card_Ico, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro n hmem
    obtain ⟨hl,hu⟩ := mem_Ico.mp hmem
    have hpos : 0 < n := by omega
    apply one_div_le_one_div_of_le (by positivity)
    have hle : (n : ℝ) ≤ 2 * (T : ℝ) := by exact_mod_cast (show n ≤ 2*T by omega)
    refine (Real.rpow_le_rpow (by positivity) hle hs0).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    apply mul_le_mul_of_nonneg_right _ hT.le
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hs.2).trans
      (by norm_num)
  refine (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg C)).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left hlow (by norm_num : (0:ℝ) ≤ 64)))
  field_simp
  linarith

theorem prime_sum {q C B : ℕ} {s : ℝ} (hs : s ∈ Set.Ioc (1 : ℝ) 2)
    (few : ∀ T : ℕ, B < T → ∀ S : Finset ℕ,
      (∀ p ∈ S, Nat.Prime p ∧ q ∣ p+1 ∧ T ≤ p ∧ 4*p ≤ 5*T) →
      C * (Nat.log 2 T + 1) * S.card < T) (N : ℕ) :
    (C : ℝ) * (∑ n ∈ range N, weight q n / (n : ℝ)^s) ≤
      C * (∑ n ∈ range (2*B+10), weight q n) +
      64 * (∑ n ∈ range N, 1 / (n : ℝ)^s) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h : N ≤ 2*B+10
    · have hw (n : ℕ) : 0 ≤ weight q n := by
        unfold weight
        split
        · exact residueClass_nonneg _ _
        · exact le_rfl
      apply le_add_of_le_of_nonneg _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono h)
        (fun n _ _ => hw n))
      apply sum_le_sum
      intro n _
      rcases n.eq_zero_or_pos with rfl | hn
      · simp [weight]
      · exact div_le_self (hw _) (Real.one_le_rpow (by exact_mod_cast hn)
          (by linarith [hs.1]))
    · let T := N - N / 5
      have lt : T < N := by dsimp [T]; omega
      have hb : B < T := by dsimp [T]; omega
      have wh := window hs (by omega : 0 < T) (by dsimp [T]; omega : 4*N ≤ 5*T)
        (by dsimp [T]; omega) (few T hb)
      rw [← sum_range_add_sum_Ico _ lt.le, ← sum_range_add_sum_Ico
        (fun n : ℕ => 1 / (n : ℝ)^s) lt.le]
      linarith [ih T lt]

theorem comparison {q C B : ℕ} [NeZero q]
    (few : ∀ T : ℕ, B < T → ∀ S : Finset ℕ,
      (∀ p ∈ S, Nat.Prime p ∧ q ∣ p+1 ∧ T ≤ p ∧ 4*p ≤ 5*T) →
      C * (Nat.log 2 T + 1) * S.card < T) :
    ∃ A : ℝ, ∀ s ∈ Set.Ioc (1 : ℝ) 2,
      (C : ℝ) * (∑' n : ℕ, residueClass (-1 : ZMod q) n / (n : ℝ)^s) ≤
        A + 64 * (∑' n : ℕ, 1 / (n : ℝ)^s) := by
  have hr : Summable (rest q) := summable_residueClass_non_primes_div _
  have hnn (n : ℕ) : 0 ≤ rest q n := by
    unfold rest
    split <;> positivity [residueClass_nonneg (-1 : ZMod q) n]
  refine ⟨C * (∑ n ∈ range (2*B+10), weight q n) + C * (∑' n, rest q n), ?_⟩
  intro s hs
  have ha : Summable (fun n : ℕ => residueClass (-1 : ZMod q) n / (n : ℝ)^s) :=
    summable_real_of_abscissaOfAbsConv_lt <|
      (abscissaOfAbsConv_residueClass_le_one _).trans_lt <| mod_cast hs.1
  have hz := Real.summable_one_div_nat_rpow.mpr hs.1
  refine le_of_tendsto (ha.hasSum.tendsto_sum_nat.const_mul (C : ℝ)) ?_
  filter_upwards with N
  have hsplit : (∑ n ∈ range N, residueClass (-1 : ZMod q) n / (n : ℝ)^s) ≤
      (∑ n ∈ range N, weight q n / (n : ℝ)^s) + (∑ n ∈ range N, rest q n) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro n _
    by_cases hp : n.Prime
    · simp [weight,rest,hp]
    · simp only [weight,rest,hp,if_false,zero_div,zero_add]
      rcases n.eq_zero_or_pos with rfl | hn
      · simp
      refine div_le_div_of_nonneg_left (residueClass_nonneg _ _) (by positivity) ?_
      conv_lhs => rw [← Real.rpow_one n]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_cast) hs.1.le
  have h1 := mul_le_mul_of_nonneg_left hsplit (Nat.cast_nonneg C)
  have h2 := mul_le_mul_of_nonneg_left (hr.sum_le_tsum (range N) (fun n _ => hnn n)) (Nat.cast_nonneg C)
  have h3 := hz.sum_le_tsum (range N) (fun n _ => by positivity)
  linarith only [h1,h2,h3,prime_sum hs few N]

theorem bound {q C : ℕ} [NeZero q] (A : ℝ)
    (h : ∀ s ∈ Set.Ioc (1 : ℝ) 2,
      (C : ℝ) * (∑' n : ℕ, residueClass (-1 : ZMod q) n / (n : ℝ)^s) ≤
        A + 64 * (∑' n : ℕ, 1 / (n : ℝ)^s)) :
    C ≤ 64 * q.totient := by
  obtain ⟨D,hD⟩ := LSeries_residueClass_lower_bound (isUnit_one.neg : IsUnit (-1 : ZMod q))
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlim : Tendsto (fun s : ℝ => (s - 1) * (A + C * D) +
      64 * ((s - 1) * ∑' n : ℕ, 1 / (n : ℝ)^s)) (𝓝[>] 1) (𝓝 64) := by
    simpa using (((hid.sub_const 1).mul_const (A + C * D)).add
      (tendsto_sub_mul_tsum_nat_rpow.const_mul 64))
  have key : (C : ℝ) * (q.totient : ℝ)⁻¹ ≤ 64 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_mem_nhdsWithin, hid.eventually_lt_const one_lt_two] with s hs hs2
    have hs1 : 1 < s := hs
    have hmem : s ∈ Set.Ioc (1 : ℝ) 2 := ⟨hs1,hs2.le⟩
    have hlo := mul_le_mul_of_nonneg_left (hD hmem) (Nat.cast_nonneg C)
    have hdiv : (C : ℝ) * (q.totient : ℝ)⁻¹ / (s - 1) ≤
        A + C * D + 64 * (∑' n : ℕ, 1 / (n : ℝ)^s) := by
      rw [mul_div_assoc]
      linarith only [hlo,h s hmem]
    linarith only [(div_le_iff₀ (sub_pos.mpr hs1)).mp hdiv]
  rw [← div_eq_mul_inv,div_le_iff₀ (by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)) :
    (0 : ℝ) < q.totient)] at key
  exact_mod_cast key

end ProgressionBoxes

theorem OMA.solution : OMA.R_oeis_a387231_c2_R3.H1 := by
  intro m hm
  let q := 2*m
  have : NeZero q := ⟨by dsimp [q]; omega⟩
  let C := 64 * q.totient + 1
  refine ⟨C, ?_⟩
  intro B
  by_contra bad
  have few (T : ℕ) (ht : B < T) (S : Finset ℕ)
      (hS : ∀ p ∈ S, Nat.Prime p ∧ q ∣ p+1 ∧ T ≤ p ∧ 4*p ≤ 5*T) :
      C * (Nat.log 2 T + 1) * S.card < T :=
    lt_of_not_ge (fun h => bad ⟨T,S,ht,h,hS⟩)
  obtain ⟨A,h⟩ := ProgressionBoxes.comparison few
  have := ProgressionBoxes.bound A h
  dsimp [C] at this
  omega
