import OMAReductions.R_erdos_371_R1

/-!
从乘法函数的中心化相关估计得到两个最大素因子的渐近独立性。
由联合分布在右端点的连续性恢复两条边缘分布，避免另设一维分布假设。
-/
namespace OMA.R_erdos_371_R1_H2_R2
open Filter Topology

def H1 : Prop :=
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

def H2 : Prop :=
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

open Finset

lemma recover_margin (P : ℕ → Prop) (Q : ℝ → ℕ → Prop)
    (R : ℝ → ℕ → Prop) [DecidablePred P] [∀ t, DecidablePred (Q t)]
    [∀ t, DecidablePred (R t)] (y : ℝ) (F : ℝ → ℝ)
    (hF : Continuous F) (h1 : F 1 = 1)
    (hq : ∀ t n, Q t n → P n) (hr : ∀ t n, P n → R t n → Q t n)
    (lq : ∀ t, 0 < t → t < 1 → Tendsto
      (fun N : ℕ => (((Icc 1 N).filter (Q t)).card : ℝ) / N) atTop (𝓝 (y * F t)))
    (lr : ∀ t, 0 < t → t < 1 → Tendsto
      (fun N : ℕ => (((Icc 1 N).filter (R t)).card : ℝ) / N) atTop (𝓝 (F t * F t))) :
    Tendsto (fun N : ℕ => (((Icc 1 N).filter P).card : ℝ) / N) atTop (𝓝 y) := by
  have hc : Tendsto F (𝓝[<] 1) (𝓝 1) := by
    have hh := (hF.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    rwa [h1] at hh
  have hl : Tendsto (fun t => y * F t) (𝓝[<] 1) (𝓝 y) := by
    simpa using hc.const_mul y
  have hu : Tendsto (fun t => y * F t + 1 - F t * F t) (𝓝[<] 1) (𝓝 y) := by
    simpa using (hl.add_const 1).sub (hc.mul hc)
  have hI : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < t ∧ t < 1 :=
    (eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds (by norm_num : (0:ℝ) < 1))).and
      self_mem_nhdsWithin
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    obtain ⟨t,⟨ht,ht'⟩,hl'⟩ := (hI.and ((tendsto_order.mp hl).1 _ ha)).exists
    filter_upwards [(tendsto_order.mp (lq t ht ht')).1 _ hl'] with N hN
    refine hN.trans_le (div_le_div_of_nonneg_right ?_ (by positivity))
    have hs : (Icc 1 N).filter (Q t) ⊆ (Icc 1 N).filter P := by
      intro n hn
      exact mem_filter.mpr ⟨(mem_filter.mp hn).1,hq t n (mem_filter.mp hn).2⟩
    exact_mod_cast card_le_card hs
  · intro a ha
    obtain ⟨t,⟨ht,ht'⟩,hu'⟩ := (hI.and ((tendsto_order.mp hu).2 _ ha)).exists
    have up := ((lq t ht ht').add_const 1).sub (lr t ht ht')
    filter_upwards [(tendsto_order.mp up).2 _ hu',eventually_ge_atTop 1] with N hN hn
    apply lt_of_le_of_lt _ hN
    have hcard : ((Icc 1 N).filter P).card + ((Icc 1 N).filter (R t)).card ≤
        ((Icc 1 N).filter (Q t)).card + N := by
      rw [← card_union_add_card_inter, add_comm]
      apply Nat.add_le_add
      · apply card_le_card
        intro n hn'
        obtain ⟨hp,hr'⟩ := mem_inter.mp hn'
        exact mem_filter.mpr ⟨(mem_filter.mp hp).1,
          hr t n (mem_filter.mp hp).2 (mem_filter.mp hr').2⟩
      · have hs : (Icc 1 N).filter P ∪ (Icc 1 N).filter (R t) ⊆ Icc 1 N :=
          union_subset (filter_subset _ _) (filter_subset _ _)
        simpa [Nat.card_Icc] using card_le_card hs
    have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    rw [le_sub_iff_add_le, ← add_div]
    conv_rhs => rhs; rw [← div_self hpos.ne']
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) hpos.le

theorem main : H1 → H2 → OMA.R_erdos_371_R1.H2 := by
  classical
  intro hj hc a b ha ha' hb hb'
  obtain ⟨F,hF,_,_,h1,h⟩ := hj hc
  let P := fun (s : ℝ) (n : ℕ) => ((n.primeFactors.sup id : ℕ) : ℝ) ≤ (n : ℝ)^s
  let Q := fun (s : ℝ) (n : ℕ) => (((n+1).primeFactors.sup id : ℕ) : ℝ) ≤ (n : ℝ)^s
  let R := fun t n => P t n ∧ Q t n
  have hl := recover_margin (P a) (fun t n => P a n ∧ Q t n) R (F a) F hF h1
    (fun _ _ h => h.1) (fun _ _ h h' => ⟨h,h'.2⟩)
    (fun t ht ht' => h a t ha ha' ht ht') (fun t ht ht' => h t t ht ht' ht ht')
  have hr := recover_margin (Q b) (fun t n => P t n ∧ Q b n) R (F b) F hF h1
    (fun _ _ h => h.2) (fun _ _ h h' => ⟨h'.1,h⟩)
    (fun t ht ht' => by rw [mul_comm]; exact h t b ht ht' hb hb')
    (fun t ht ht' => h t t ht ht' ht ht')
  simpa only [sub_self] using (h a b ha ha' hb hb').sub (hl.mul hr)

end OMA.R_erdos_371_R1_H2_R2
