import OMAStatements.S_oeis_a364663_c2

-- Credit: @vavo
-- Each step moves back by a product and drops the value by one.
-- Bounding this product by two squares gives upper and lower cubic
-- estimates on the index. The first estimate also rules out reflection.
namespace OMA.R_oeis_a364663_c2_R1
open OMA.S_oeis_a364663_c2

def H1 : Prop := ∀ n : ℕ, 256 ≤ n →
    (a (n+1) - 7)^2 ≤ a n * a (n-1)

def H2 : Prop := ∀ n : ℕ, 256 ≤ n →
    a n * a (n-1) ≤ (a (n+1) + 7)^2

lemma table_length (n : ℕ) : (table n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [table, extend, ih]

lemma read_table (i n : ℕ) (h : i ≤ n) : (table n).getD i 0 = a i := by
  induction n with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero h; rfl
  | succ n ih =>
    rcases h.eq_or_lt with rfl | hlt
    · rfl
    · rw [table, extend, List.getD_append _ _ _ _ (by simp [table_length]; omega)]
      exact ih (by omega)

lemma read_last (n : ℕ) : a (n+1) = (table n).getD (Nat.dist n (a n * a (n-1))) 0 + 1 := by
  change (extend (table n)).getD (n+1) 0 = _
  unfold extend
  rw [List.getD_append_right _ _ _ _ (by simp [table_length])]
  simp only [table_length, Nat.add_sub_cancel, Nat.sub_self, read_table n n le_rfl,
    read_table (n-1) n (Nat.sub_le n 1)]
  rfl

lemma step (n : ℕ) (h : Nat.dist n (a n * a (n-1)) ≤ n) : a (n+1) = a (Nat.dist n (a n * a (n-1))) + 1 := by
  rw [read_last, read_table _ _ h]

lemma range_iff (n : ℕ) : Nat.dist n (a n * a (n-1)) ≤ n ↔ a n * a (n-1) ≤ 2*n := by
  unfold Nat.dist
  omega

lemma square_le {u n : ℕ} (hn : 256 ≤ n) (hu : (u-7)^3 ≤ 3*n) : u*u ≤ n := by
  by_cases h : u ≤ 16
  · exact (Nat.mul_le_mul h h).trans hn
  obtain ⟨d, hd⟩ : ∃ d : ℕ, u = d + 17 := ⟨u-17, by omega⟩
  have e : u-7 = d+10 := by omega
  rw [e] at hu
  rw [hd]
  nlinarith [Nat.zero_le (d^3)]

lemma cubes_step {x y z q : ℕ}
    (m : (z-7)^2 ≤ x*y) (M : x*y ≤ (z+7)^2)
    (hu : (z-1-7)^3 ≤ 3*q) (hl : 3*q ≤ (z-1+8)^3) (hz : 1 ≤ z) :
    (z-7)^3 ≤ 3*(q+x*y+1) ∧ 3*(q+x*y+1) ≤ (z+8)^3 := by
  constructor
  · by_cases h : z ≤ 7
    · rw [Nat.sub_eq_zero_of_le h]
      simp
    have e : z-7 = z-1-7+1 := by omega
    rw [e] at m ⊢
    nlinarith [Nat.zero_le ((z-1-7)^2)]
  · rw [show z-1+8 = z+7 by omega] at hl
    nlinarith

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
lemma start_range : ∀ i ∈ List.range 257,
    Nat.dist i (a i * a (i-1)) ≤ i ∧ (a i - 7)^3 ≤ 3*i ∧ 3*i ≤ (a i + 8)^3 := by
  decide +kernel

lemma global_bounds (h1 : H1) (h2 : H2) (i : ℕ) :
    Nat.dist i (a i * a (i-1)) ≤ i ∧ (a i - 7)^3 ≤ 3*i ∧ 3*i ≤ (a i + 8)^3 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hsmall : i < 257
    · exact start_range i (List.mem_range.mpr hsmall)
    obtain ⟨n, rfl⟩ : ∃ n, i = n+1 := ⟨i-1, by omega⟩
    have hn : 256 ≤ n := by omega
    have hx := square_le hn (ih n (by omega)).2.1
    have hy := square_le (u := a (n-1)) hn
      (le_trans (ih (n-1) (by omega)).2.1 (by omega))
    have hxy : a n * a (n-1) ≤ n := by
      rcases le_total (a n) (a (n-1)) with hle|hle
      · exact le_trans (Nat.mul_le_mul_right _ hle) hy
      · exact le_trans (Nat.mul_le_mul_left _ hle) hx
    have hr : Nat.dist n (a n * a (n-1)) ≤ n := (range_iff n).mpr (by omega)
    have ha := step n hr
    have hb : Nat.dist n (a n * a (n-1)) + a n * a (n-1) = n := by
      rw [Nat.dist_eq_sub_of_le_right hxy, Nat.sub_add_cancel hxy]
    obtain ⟨_,hu,hl⟩ := ih (Nat.dist n (a n * a (n-1))) (by omega)
    rw [show a (Nat.dist n (a n * a (n-1))) = a (n+1)-1 by omega] at hu hl
    have hc := cubes_step (h1 n hn) (h2 n hn) hu hl (by omega)
    rw [hb] at hc
    refine ⟨(range_iff _).mpr ?_, hc⟩
    have hz := square_le (show 256 ≤ n+1 by omega) hc.1
    rw [Nat.add_sub_cancel]
    apply le_trans _ (show n+1 ≤ 2*(n+1) by omega)
    rcases le_total (a (n+1)) (a n) with hle|hle
    · exact le_trans (Nat.mul_le_mul_right _ hle) (by omega)
    · exact le_trans (Nat.mul_le_mul_left _ hle) hz

open Filter Topology

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a364663_c2.main := by
  intro h1 h2
  refine ⟨fun n => (global_bounds h1 h2 n).1, ?_⟩
  let t (n : ℕ) := (3 * (n : ℝ)) ^ ((1 : ℝ)/3)
  have ht : Tendsto t atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1 : ℝ)/3)).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 3))
  have he : Tendsto (fun n => 8 / t n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  apply Asymptotics.isEquivalent_of_tendsto_one
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun n => 1 - 8 / t n) atTop (𝓝 1) by
      simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub he)
    (show Tendsto (fun n => 1 + 8 / t n) atTop (𝓝 1) by
      simpa using (tendsto_const_nhds (x:=(1:ℝ))).add he) ?_ ?_
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    have hc : 3*(n:ℝ) ≤ ((a n:ℝ)+8)^3 := by exact_mod_cast (global_bounds h1 h2 n).2.2
    have hu := Real.rpow_le_rpow (by positivity) hc (by positivity : 0 ≤ (↑(3:ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by positivity) (by decide)] at hu
    norm_num at hu
    change 1 - 8 / t n ≤ (a n:ℝ) / t n
    rw [← sub_le_iff_le_add] at hu
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn, one_mul]
    unfold t
    rw [one_div]
    linarith
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    have hc : ((↑(a n - 7) : ℝ))^3 ≤ 3*(n:ℝ) := by exact_mod_cast (global_bounds h1 h2 n).2.1
    have hu := Real.rpow_le_rpow (by positivity) hc (by positivity : 0 ≤ (↑(3:ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by positivity) (by decide)] at hu
    norm_num at hu
    have hd : (a n : ℝ) ≤ (↑(a n-7) : ℝ) + 7 := by exact_mod_cast (show a n ≤ a n - 7 + 7 by omega)
    change (a n:ℝ) / t n ≤ 1 + 8 / t n
    rw [← sub_le_iff_le_add, ← sub_div, div_le_iff₀ hn, one_mul]
    unfold t
    rw [one_div]
    linarith

end OMA.R_oeis_a364663_c2_R1
