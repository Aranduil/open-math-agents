import OMAStatements.S_erdos_928

open Filter Topology
open OMA.S_erdos_928 (P S HasNatDensity)

namespace OMA.R_erdos_928_R1

/-- 对任意两个自然数值函数，控制严格阈值和端点变化造成的计数误差。 -/
def H1 : Prop :=
  ∀ (f g : ℕ → ℕ) (a b : ℝ), 0 < a → 0 < b → ∀ N : ℕ,
    let A := {n : ℕ | (f n : ℝ) < (n : ℝ) ^ a ∧ (g n : ℝ) < ((n + 1 : ℕ) : ℝ) ^ b}
    let B := {n : ℕ | (f n : ℝ) ≤ (n : ℝ) ^ a ∧ (g n : ℝ) ≤ (n : ℝ) ^ b}
    let u : ℝ := (A ∩ Set.Iio N).ncard
    let v : ℝ := (B ∩ Set.Icc 1 N).ncard
    v - ((N : ℝ) ^ a + 2) ≤ u ∧ u ≤ v + ((N : ℝ) ^ b + 2)

/-- 利用分箱特征和的相关估计推导联合分布。 -/
def H2 : Prop :=
  (∀ J : ℕ, 0 < J →
    let L := fun (z : Fin (J-1) → ℂ) (x : ℝ) (n : ℕ) =>
      if n = 0 then (0 : ℂ) else ∏ i, z i ^
        (∑ p ∈ (Finset.Ioc ⌊x ^ (((i.val+1 : ℕ) : ℝ) / J)⌋₊
            ⌊x ^ ((((i.val+1 : ℕ) : ℝ)+1) / J)⌋₊).filter Nat.Prime, n.factorization p)
    ∀ z w : Fin (J-1) → ℂ, (∀ i, ‖z i‖ = 1) → (∀ i, ‖w i‖ = 1) →
    ∀ μ : ℂ, ‖μ‖ ≤ 1 →
      (∀ A : ℝ, 0 < A → Tendsto (fun x : ℝ =>
        (∑ n ∈ Finset.Ioc 0 ⌊A*x⌋₊, (L w x n - μ))/(A*x : ℂ)) atTop (𝓝 0)) →
      Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N,
        star (L z N n) * (L w N (n+1) - μ))/(N : ℂ)) atTop (𝓝 0)) →
  ∃ F : ℝ → ℝ, Continuous F ∧ Monotone F ∧ F 0 = 0 ∧ F 1 = 1 ∧
    ∀ a b : ℝ, 0 < a → a < 1 → 0 < b → b < 1 →
      Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter
        (fun n : ℕ => ((n.primeFactors.sup id : ℕ) : ℝ) ≤ (n : ℝ) ^ a ∧
          (((n + 1).primeFactors.sup id : ℕ) : ℝ) ≤ (n : ℝ) ^ b)).card : ℝ) / N)
        atTop (𝓝 (F a * F b))

def H3 : Prop :=
  ∀ J : ℕ, 0 < J →
    let L := fun (z : Fin (J-1) → ℂ) (x : ℝ) (n : ℕ) =>
      if n = 0 then (0 : ℂ) else ∏ i, z i ^
        (∑ p ∈ (Finset.Ioc ⌊x ^ (((i.val+1 : ℕ) : ℝ) / J)⌋₊
            ⌊x ^ ((((i.val+1 : ℕ) : ℝ)+1) / J)⌋₊).filter Nat.Prime, n.factorization p)
    ∀ z w : Fin (J-1) → ℂ, (∀ i, ‖z i‖ = 1) → (∀ i, ‖w i‖ = 1) →
    ∀ μ : ℂ, ‖μ‖ ≤ 1 →
      (∀ A : ℝ, 0 < A → Tendsto (fun x : ℝ =>
        (∑ n ∈ Finset.Ioc 0 ⌊A*x⌋₊, (L w x n - μ))/(A*x : ℂ)) atTop (𝓝 0)) →
      Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N,
        star (L z N n) * (L w N (n+1) - μ))/(N : ℂ)) atTop (𝓝 0)

lemma error_limit (a c : ℝ) (ha : a < 1) :
    Tendsto (fun N : ℕ => ((N : ℝ) ^ a + c) / N) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hc : Tendsto (fun N : ℕ => c / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsum := h.add hc
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  simp only [Function.comp_apply, neg_sub, Real.rpow_sub (Nat.cast_pos.mpr hN),
    Real.rpow_one, add_div]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_erdos_928.main := by
  intro hc hj hcorr a ha b hb
  obtain ⟨F, _, _, _, _, h⟩ := hj hcorr
  refine ⟨F a * F b, ?_⟩
  have hd : Tendsto (fun N : ℕ =>
      (({n : ℕ | (P n : ℝ) ≤ (n : ℝ) ^ a ∧ (P (n + 1) : ℝ) ≤ (n : ℝ) ^ b} ∩
        Set.Icc 1 N).ncard : ℝ) / N) atTop (𝓝 (F a * F b)) := by
    apply (h a b ha.1 ha.2 hb.1 hb.2).congr
    intro N
    rw [← Set.ncard_coe_finset]
    congr 3
    ext n
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_Icc, P, and_comm]
  have hl := hd.sub (error_limit a 2 ha.2)
  have hu := hd.add (error_limit b 2 hb.2)
  rw [sub_zero] at hl
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
  · intro N
    dsimp only
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (hc P (fun n => P (n+1)) a b ha.1 hb.1 N).1
      (Nat.cast_nonneg _)
  · intro N
    dsimp only
    rw [← add_div]
    exact div_le_div_of_nonneg_right (hc P (fun n => P (n+1)) a b ha.1 hb.1 N).2
      (Nat.cast_nonneg _)

end OMA.R_erdos_928_R1
