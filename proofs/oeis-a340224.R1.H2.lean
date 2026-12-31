import OMAReductions.R_oeis_a340224_R1

-- Credit: @para1lel


namespace TriDepth

open Filter
open scoped Topology Asymptotics

theorem tendsto_atTop_of_adjacent_ratio (x : ℕ → ℕ)
    (hpos : ∀ᶠ n in atTop, 0 < x n)
    (hunbounded : ∀ M N : ℕ, ∃ n ≥ N, M < x n)
    (hratio : Tendsto (fun n => (x (n + 1) : ℝ) / (x n : ℝ)) atTop (𝓝 1)) :
    Tendsto x atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun M => ?_
  have hM : (M : ℝ) / ((M : ℝ) + 1) < 1 := by
    rw [div_lt_iff₀ (by positivity), one_mul]
    linarith
  have hclose : ∀ᶠ n in atTop, (M : ℝ) / ((M : ℝ) + 1) <
      (x (n + 1) : ℝ) / (x n : ℝ) := hratio.eventually (lt_mem_nhds hM)
  have hstep : ∀ᶠ n in atTop, M < x n → M < x (n + 1) := by
    filter_upwards [hpos, hclose] with n hnpos hnclose hn
    by_contra! hnext
    have hnpos' : (0 : ℝ) < x n := by exact_mod_cast hnpos
    have hn' : (M : ℝ) + 1 ≤ x n := by exact_mod_cast (Nat.succ_le_of_lt hn)
    have hnext' : (x (n + 1) : ℝ) ≤ M := by exact_mod_cast hnext
    have hgap : (x (n + 1) : ℝ) / (x n : ℝ) ≤ (M : ℝ) / ((M : ℝ) + 1) := by
      apply (div_le_div_iff₀ hnpos' (by positivity)).2
      exact (mul_le_mul_of_nonneg_right hnext' (by positivity)).trans
        (mul_le_mul_of_nonneg_left hn' (by positivity))
    exact (not_lt_of_ge hgap) hnclose
  obtain ⟨N, hN⟩ := eventually_atTop.mp hstep
  obtain ⟨n, hn, hx⟩ := hunbounded M N
  refine ⟨n, fun m hm => le_of_lt ?_⟩
  exact Nat.le_induction (P := fun k _ => M < x k) hx
    (fun k hk hprev => hN k (hn.trans hk) hprev) m hm

theorem tendsto_adjacent_ratio_of_asymptotic (x : ℕ → ℕ)
    (hx : (fun n => (x n : ℝ)) ~[atTop]
      (fun n : ℕ => (6 * (n : ℝ)) ^ (1 / 3 : ℝ))) :
    Tendsto (fun n => (x (n + 1) : ℝ) / (x n : ℝ)) atTop (𝓝 1) := by
  let g (n : ℕ) : ℝ := (6 * (n : ℝ)) ^ (1 / 3 : ℝ)
  have hg (n : ℕ) (hn : 1 ≤ n) : g n ≠ 0 := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hn)
    dsimp [g]
    positivity
  have hrelative : Tendsto (fun n => (x n : ℝ) / g n) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one ((eventually_ge_atTop 1).mono hg)).mp hx
  have hrelativeNext : Tendsto (fun n => (x (n + 1) : ℝ) / g (n + 1)) atTop (𝓝 1) :=
    hrelative.comp (tendsto_add_atTop_nat 1)
  have hbase : Tendsto (fun n : ℕ => 1 + (1 : ℝ) / n) atTop (𝓝 1) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  have hscale : Tendsto (fun n => g (n + 1) / g n) atTop (𝓝 1) := by
    have hpower : Tendsto (fun n : ℕ => (1 + (1 : ℝ) / n) ^ (1 / 3 : ℝ)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.one_rpow] using
        (Real.continuousAt_rpow_const 1 (1 / 3) (Or.inl one_ne_zero)).tendsto.comp hbase
    refine hpower.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt hn))
    change (1 + (1 : ℝ) / n) ^ (1 / 3 : ℝ) =
      (6 * ((n + 1 : ℕ) : ℝ)) ^ (1 / 3 : ℝ) / (6 * (n : ℝ)) ^ (1 / 3 : ℝ)
    rw [← Real.div_rpow (by positivity) (by positivity), Nat.cast_add, Nat.cast_one]
    congr 1
    field_simp
  have hproduct : Tendsto
      (fun n => ((x (n + 1) : ℝ) / g (n + 1)) / ((x n : ℝ) / g n) *
        (g (n + 1) / g n)) atTop (𝓝 1) := by
    simpa only [Pi.div_apply, div_one, one_mul] using
      (hrelativeNext.div hrelative one_ne_zero).mul hscale
  refine hproduct.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [div_div_div_comm, div_mul_cancel₀ _ (div_ne_zero (hg (n + 1) (by omega)) (hg n hn))]

end TriDepth


namespace TriDepth

open Filter
open scoped Topology

/-- A limiting normalized increment along a decreasing parent map determines the
limiting normalized potential. -/
theorem tendsto_potential_div_of_tendsto_parent_slope
    (π : ℕ → ℕ) (E : ℕ → ℝ) (hπ : ∀ n > 0, π n < n) {L : ℝ}
    (h : Tendsto (fun n : ℕ => (E n - E (π n)) / ((n : ℝ) - (π n : ℝ))) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => E n / (n : ℝ)) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at h ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε / 2) (by positivity)
  let B := max N 1
  let C : ℝ := ∑ k ∈ Finset.range B, |E k - L * (k : ℝ)|
  have hbound : ∀ n : ℕ, |E n - L * (n : ℝ)| ≤ C + (ε / 2) * (n : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hnB : n < B
      · have hnC : |E n - L * (n : ℝ)| ≤ C :=
          Finset.single_le_sum (f := fun k : ℕ => |E k - L * (k : ℝ)|)
            (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hnB)
        exact hnC.trans (le_add_of_nonneg_right (by positivity))
      · have hBn : B ≤ n := le_of_not_gt hnB
        have hn : 0 < n := le_trans (le_max_right N 1) hBn
        have hp : π n < n := hπ n hn
        have hpR : (π n : ℝ) < (n : ℝ) := by exact_mod_cast hp
        have hd : 0 < (n : ℝ) - (π n : ℝ) := sub_pos.mpr hpR
        have hs := hN n (le_trans (le_max_left N 1) hBn)
        rw [Real.dist_eq] at hs
        have hstep : |E n - E (π n) - L * ((n : ℝ) - (π n : ℝ))| ≤
            (ε / 2) * ((n : ℝ) - (π n : ℝ)) := by
          calc
            _ = |((E n - E (π n)) / ((n : ℝ) - (π n : ℝ)) - L) *
                ((n : ℝ) - (π n : ℝ))| := by
              congr 1
              rw [sub_mul, div_mul_cancel₀ _ hd.ne']
            _ ≤ _ := by
              rw [abs_mul, abs_of_pos hd]
              exact mul_le_mul_of_nonneg_right hs.le hd.le
        calc
          _ = |(E n - E (π n) - L * ((n : ℝ) - (π n : ℝ))) +
              (E (π n) - L * (π n : ℝ))| := by
            congr 1
            ring
          _ ≤ _ := abs_add_le _ _
          _ ≤ (ε / 2) * ((n : ℝ) - (π n : ℝ)) + (C + (ε / 2) * (π n : ℝ)) :=
            add_le_add hstep (ih (π n) hp)
          _ = _ := by ring
  obtain ⟨K, hK⟩ := exists_nat_gt (C / (ε / 2))
  refine ⟨max K 1, fun n hn => ?_⟩
  have hnPos : 0 < n := le_trans (le_max_right K 1) hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hnPos
  have hKn : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (le_max_left K 1) hn)
  have hC' : C < (n : ℝ) * (ε / 2) :=
    (div_lt_iff₀ (by positivity)).mp (hK.trans_le hKn)
  rw [Real.dist_eq, div_sub' hnR.ne', mul_comm (n : ℝ) L, abs_div, abs_of_pos hnR]
  refine (div_lt_iff₀ hnR).mpr ((hbound n).trans_lt ?_)
  calc
    _ < (n : ℝ) * (ε / 2) + (ε / 2) * (n : ℝ) := add_lt_add_left hC' _
    _ = _ := by ring

theorem tendsto_potential_div_one
    (π : ℕ → ℕ) (E : ℕ → ℝ) (hπ : ∀ n > 0, π n < n)
    (h : Tendsto (fun n : ℕ => (E n - E (π n)) / ((n : ℝ) - (π n : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => E n / (n : ℝ)) atTop (𝓝 1) :=
  tendsto_potential_div_of_tendsto_parent_slope π E hπ h

end TriDepth


namespace TriDepth
open Filter
open scoped Topology

private theorem triangle_cast (v : ℕ) (hv : 1≤v) :
    ((v*(v-1)/2 : ℕ) : ℝ) = (v:ℝ)*((v:ℝ)-1)/2 := by
  have h := Nat.div_mul_cancel v.even_mul_pred_self.two_dvd
  have hr := congrArg (fun n : ℕ => (n:ℝ)) h
  push_cast [Nat.cast_sub hv] at hr
  linarith

/-- Adjacent relative regularity gives unit cubic-potential slope on the actual parent edges. -/
theorem local_slope (x P : ℕ → ℕ) (hx : x 0=0)
    (hp : ∀ i, P i = i - x i*(x i-1)/2)
    (hr : ∀ i, x (i+1)=x (P i)+1) (hesc : Tendsto x atTop atTop)
    (had : Tendsto (fun i => (x (i+1):ℝ)/(x i:ℝ)) atTop (𝓝 1)) :
    Tendsto (fun i => ((x (i+1):ℝ)^3/6-(x (P i):ℝ)^3/6) / ((i:ℝ)+1-(P i:ℝ))) atTop (𝓝 1) := by
  let t := fun i => (x (i+1):ℝ)/(x i:ℝ)
  let w := fun i => 1/(x i:ℝ)
  have ht : Tendsto t atTop (𝓝 1) := had
  have hw : Tendsto w atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hesc)
  have hm : Tendsto (fun i => (3*(t i)^2-3*t i*w i+(w i)^2)/(3*(2*(w i)^2+1-w i))) atTop (𝓝 1) := by
    have hn := (((ht.pow 2).const_mul 3).sub ((ht.const_mul 3).mul hw)).add (hw.pow 2)
    have hd := (((((hw.pow 2).const_mul 2).add_const 1).sub hw).const_mul 3)
    convert! hn.div hd (by norm_num) using 1 <;> first | rfl | norm_num
  apply hm.congr'
  filter_upwards [hesc.eventually (eventually_ge_atTop 1), (hesc.comp (tendsto_add_atTop_nat 1)).eventually (eventually_ge_atTop 2)] with i hi hi'
  change 2 ≤ x (i+1) at hi'
  have hy := hr i
  have hn : P i ≠0 := by intro h; rw [h,hx] at hy; omega
  have hd : x i*(x i-1)/2 ≤ i := by rw [hp] at hn; omega
  have he : (P i:ℝ) = (i:ℝ)-(x i:ℝ)*((x i:ℝ)-1)/2 := by rw [hp,Nat.cast_sub hd,triangle_cast _ hi]
  have hc : (x (P i):ℝ) = (x (i+1):ℝ)-1 := by rw [hy,Nat.cast_add,Nat.cast_one]; ring
  have hu : 0<(x i:ℝ) := by exact_mod_cast (show 0<x i by omega)
  dsimp only [t,w]; rw [he,hc]
  have hv : 1≤(x i:ℝ) := by exact_mod_cast hi
  have hden : 0 < 2+(x i:ℝ)*((x i:ℝ)-1) := by nlinarith [mul_nonneg hu.le (sub_nonneg.mpr hv)]
  field_simp <;> ring_nf <;> nlinarith

end TriDepth


namespace TriDepth
open Filter
open scoped Topology

theorem cubic_of_adjacent (x : ℕ → ℕ) (hx : x 0=0)
    (hr : ∀ i, x (i+1)=x (i-x i*(x i-1)/2)+1)
    (hun : ∀ M N : ℕ, ∃ n ≥ N, M < x n)
    (had : Tendsto (fun n => (x (n+1):ℝ)/(x n:ℝ)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (x n:ℝ)^3/6/(n:ℝ)) atTop (𝓝 1) := by
  let P := fun i => i-x i*(x i-1)/2
  let π := fun n => P (n-1)
  let E := fun n => (x n:ℝ)^3/6
  have hp : ∀ᶠ n in atTop, 0<x n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [hr]; omega
  have hesc := tendsto_atTop_of_adjacent_ratio x hp hun had
  apply tendsto_potential_div_one π E
  · intro n hn; obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    dsimp [π,P]; omega
  · apply (tendsto_add_atTop_iff_nat 1).1
    simpa [π,E,P] using local_slope x P hx (fun _ => rfl) hr hesc had

end TriDepth

theorem OMA.solution : OMA.R_oeis_a340224_R1.H2 := by
  exact TriDepth.cubic_of_adjacent
