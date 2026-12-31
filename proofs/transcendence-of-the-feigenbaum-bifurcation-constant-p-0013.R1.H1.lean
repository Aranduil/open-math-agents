import OMAReductions.R_transcendence_of_the_feigenbaum_bifurcation_constant_p_0013_R1

open OMA.S_transcendence_of_the_feigenbaum_bifurcation_constant_p_0013
open OMA.R_transcendence_of_the_feigenbaum_bifurcation_constant_p_0013_R1
open Filter Topology Set

namespace OMA.FeigenbaumH1

private lemma f_continuous (a : ℝ) : Continuous (f a) := by
  unfold f
  fun_prop

private lemma f_mapsTo_Icc {a x : ℝ} (ha0 : 0 ≤ a) (ha4 : a ≤ 4) (hx : x ∈ Icc (0 : ℝ) 1) :
    f a x ∈ Icc (0 : ℝ) 1 := by
  rcases hx with ⟨hx0, hx1⟩
  have hprod0 : 0 ≤ x * (1 - x) := mul_nonneg hx0 (sub_nonneg.mpr hx1)
  have hprod1 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  refine ⟨?_, ?_⟩
  · unfold f
    have : 0 ≤ a * (x * (1 - x)) := mul_nonneg ha0 hprod0
    linarith
  · unfold f
    have h1 : a * (x * (1 - x)) ≤ 4 * (x * (1 - x)) := mul_le_mul_of_nonneg_right ha4 hprod0
    linarith

private lemma f_iterate_mapsTo_Icc {a x : ℝ} (ha0 : 0 ≤ a) (ha4 : a ≤ 4)
    (hx : x ∈ Icc (0 : ℝ) 1) : ∀ k : ℕ, (f a)^[k] x ∈ Icc (0 : ℝ) 1
  | 0 => hx
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact f_mapsTo_Icc ha0 ha4 (f_iterate_mapsTo_Icc ha0 ha4 hx k)

private lemma f4_cos_step (φ : ℝ) :
    f 4 ((1 - Real.cos φ) / 2) = (1 - Real.cos (2 * φ)) / 2 := by
  unfold f
  rw [Real.cos_two_mul]
  ring

private lemma f4_iterate_cos (θ : ℝ) :
    ∀ k : ℕ, (f 4)^[k] ((1 - Real.cos θ) / 2) = (1 - Real.cos ((2 : ℝ) ^ k * θ)) / 2
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply', f4_iterate_cos θ k, f4_cos_step]
    congr 2
    rw [pow_succ]
    ring

private lemma hasPeriod_four {m : ℕ} (hm : 2 ≤ m) : HasPeriod 4 m := by
  set θ : ℝ := 2 * Real.pi / ((2 : ℝ) ^ m + 1)
  set x₀ : ℝ := (1 - Real.cos θ) / 2
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ m + 1 := by positivity
  have hθ_pos : 0 < θ := div_pos (by positivity) hden_pos
  have hx₀_mem : x₀ ∈ Icc (0 : ℝ) 1 := by
    have h1 := Real.neg_one_le_cos θ
    have h2 := Real.cos_le_one θ
    constructor <;> dsimp only [x₀] <;> linarith
  have hm_pos : 0 < m := by omega
  have hper : Function.IsPeriodicPt (f 4) m x₀ := by
    change (f 4)^[m] x₀ = x₀
    rw [f4_iterate_cos]
    have harg : (2 : ℝ) ^ m * θ = 2 * Real.pi - θ := by
      have hsum : ((2 : ℝ) ^ m + 1) * θ = 2 * Real.pi :=
        mul_div_cancel₀ (2 * Real.pi) hden_pos.ne'
      linarith
    rw [harg, Real.cos_two_pi_sub]
  have hne : ∀ k : ℕ, 0 < k → k < m → (f 4)^[k] x₀ ≠ x₀ := by
    intro k hk0 hkm
    rw [f4_iterate_cos]
    have hpow_gt : (1 : ℝ) < (2 : ℝ) ^ k := by
      have : 1 < 2 ^ k := Nat.one_lt_pow hk0.ne' (by norm_num)
      exact_mod_cast this
    have hlt1 : θ < (2 : ℝ) ^ k * θ := by nlinarith
    have hpow_le : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ m := by
      have : 2 ^ (k + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hkm
      exact_mod_cast this
    have hlt2 : (2 : ℝ) ^ k * θ < Real.pi := by
      have hrewrite : (2 : ℝ) ^ k * θ = (2 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ m + 1) * Real.pi := by
        dsimp only [θ]
        rw [pow_succ]
        ring
      rw [hrewrite]
      have hfrac : (2 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ m + 1) < 1 := by
        rw [div_lt_one hden_pos]
        linarith
      nlinarith [Real.pi_pos]
    have hcos_lt : Real.cos ((2 : ℝ) ^ k * θ) < Real.cos θ :=
      Real.strictAntiOn_cos ⟨le_of_lt hθ_pos, le_of_lt (lt_trans hlt1 hlt2)⟩
        ⟨le_of_lt (lt_trans hθ_pos hlt1), le_of_lt hlt2⟩ hlt1
    intro heq
    dsimp only [x₀] at heq
    linarith
  refine ⟨x₀, hx₀_mem, le_antisymm (hper.minimalPeriod_le hm_pos) ?_⟩
  by_contra hlt
  push Not at hlt
  exact hne _ (hper.minimalPeriod_pos hm_pos) hlt (Function.iterate_minimalPeriod)

private lemma exists_subinterval_map_pos {g : ℝ → ℝ} (hg : Continuous g)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) (ha : g a ≤ c) (hb : d ≤ g b) :
    ∃ a' b' : ℝ, a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧
      (∀ x ∈ Icc a' b', g x ∈ Icc c d) ∧ g a' = c ∧ g b' = d := by
  set S : Set ℝ := {x ∈ Icc a b | g x ≤ c}
  have hS_ne : S.Nonempty := ⟨a, ⟨le_rfl, le_of_lt hab⟩, ha⟩
  have hS_bdd : BddAbove S := ⟨b, fun x hx => hx.1.2⟩
  have hS_cl : IsClosed S := isClosed_Icc.inter (isClosed_le hg continuous_const)
  set a' : ℝ := sSup S
  have ha'_mem : a' ∈ S := hS_cl.csSup_mem hS_ne hS_bdd
  have ha'_ge : a ≤ a' := ha'_mem.1.1
  have ha'_le : a' ≤ b := ha'_mem.1.2
  have hga'_le : g a' ≤ c := ha'_mem.2
  have hga' : g a' = c := by
    have hmem : c ∈ Icc (g a') (g b) := ⟨hga'_le, le_trans (le_of_lt hcd) hb⟩
    rcases intermediate_value_Icc ha'_le hg.continuousOn hmem with ⟨x, hx, hgx⟩
    have hxS : x ∈ S := ⟨⟨le_trans ha'_ge hx.1, hx.2⟩, le_of_eq hgx⟩
    have hxa' : x = a' := le_antisymm (le_csSup hS_bdd hxS) hx.1
    rw [← hxa', hgx]
  set T : Set ℝ := {x ∈ Icc a' b | d ≤ g x}
  have hT_ne : T.Nonempty := ⟨b, ⟨ha'_le, le_rfl⟩, hb⟩
  have hT_bdd : BddBelow T := ⟨a', fun x hx => hx.1.1⟩
  have hT_cl : IsClosed T := isClosed_Icc.inter (isClosed_le continuous_const hg)
  set b' : ℝ := sInf T
  have hb'_mem : b' ∈ T := hT_cl.csInf_mem hT_ne hT_bdd
  have hb'_ge : a' ≤ b' := hb'_mem.1.1
  have hb'_le : b' ≤ b := hb'_mem.1.2
  have hgb'_ge : d ≤ g b' := hb'_mem.2
  have ha'_lt_b' : a' < b' := lt_of_le_of_ne hb'_ge (by
    intro heq
    rw [heq] at hga'
    linarith)
  have hgb' : g b' = d := by
    have hmem : d ∈ Icc (g a') (g b') := ⟨by linarith, hgb'_ge⟩
    rcases intermediate_value_Icc hb'_ge hg.continuousOn hmem with ⟨x, hx, hgx⟩
    have hxT : x ∈ T := ⟨⟨hx.1, le_trans hx.2 hb'_le⟩, le_of_eq hgx.symm⟩
    have hxb' : x = b' := le_antisymm hx.2 (csInf_le hT_bdd hxT)
    rw [← hxb', hgx]
  refine ⟨a', b', ha'_ge, ha'_lt_b', hb'_le, ?_, hga', hgb'⟩
  intro x hx
  refine ⟨?_, ?_⟩
  · by_cases hxa : x = a'
    · rw [hxa, hga']
    · by_contra hlt
      push Not at hlt
      have hxS : x ∈ S := ⟨⟨le_trans ha'_ge hx.1, le_trans hx.2 hb'_le⟩, le_of_lt hlt⟩
      exact hxa (le_antisymm (le_csSup hS_bdd hxS) hx.1)
  · by_cases hxb : x = b'
    · rw [hxb, hgb']
    · by_contra hgt
      push Not at hgt
      have hxT : x ∈ T := ⟨⟨hx.1, le_trans hx.2 hb'_le⟩, le_of_lt hgt⟩
      exact hxb (le_antisymm hx.2 (csInf_le hT_bdd hxT))

private lemma exists_subinterval_map {g : ℝ → ℝ} (hg : Continuous g)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hcov : (g a ≤ c ∧ d ≤ g b) ∨ (g b ≤ c ∧ d ≤ g a)) :
    ∃ a' b' : ℝ, a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧
      (∀ x ∈ Icc a' b', g x ∈ Icc c d) ∧
      ((g a' = c ∧ g b' = d) ∨ (g a' = d ∧ g b' = c)) := by
  rcases hcov with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · rcases exists_subinterval_map_pos hg hab hcd ha hb with
      ⟨a', b', h1, h2, h3, h4, h5, h6⟩
    exact ⟨a', b', h1, h2, h3, h4, Or.inl ⟨h5, h6⟩⟩
  · have hneg : Continuous (fun x => g (-x)) := hg.comp continuous_neg
    rcases exists_subinterval_map_pos hneg (neg_lt_neg hab) hcd (by simpa using hb)
        (by simpa using ha) with ⟨p, q, hp, hpq, hq, hmap, hgp, hgq⟩
    refine ⟨-q, -p, by linarith, by linarith, by linarith, ?_, Or.inr ⟨?_, ?_⟩⟩
    · intro x hx
      have hmx : -x ∈ Icc p q := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      simpa using hmap (-x) hmx
    · simpa using hgq
    · simpa using hgp

private lemma two_interval_period2 {g : ℝ → ℝ} (hg : Continuous g)
    {u v w t : ℝ} (huv : u < v) (hvw : v ≤ w) (hwt : w < t)
    (hIJ : (g u ≤ w ∧ t ≤ g v) ∨ (g v ≤ w ∧ t ≤ g u))
    (hJI : (g w ≤ u ∧ v ≤ g t) ∨ (g t ≤ u ∧ v ≤ g w))
    (hsep : v = w → g v ≠ v) :
    ∃ y ∈ Icc u v, g (g y) = y ∧ g y ≠ y := by
  rcases exists_subinterval_map hg huv hwt hIJ with
    ⟨u', v', hu', huv', hv', hmap, hEnd⟩
  set φ : ℝ → ℝ := fun x => g (g x) - x
  have hφ : Continuous φ := (hg.comp hg).sub continuous_id
  have hy_ex : ∃ y ∈ Icc u' v', φ y = 0 := by
    have hcases : (g (g u') ≤ u ∧ v ≤ g (g v')) ∨ (g (g v') ≤ u ∧ v ≤ g (g u')) := by
      rcases hEnd with ⟨huw, hvt⟩ | ⟨hut, hvw'⟩ <;>
      rcases hJI with ⟨hgu, hgv⟩ | ⟨hgu, hgv⟩
      · left; exact ⟨by rw [huw]; exact hgu, by rw [hvt]; exact hgv⟩
      · right; exact ⟨by rw [hvt]; exact hgu, by rw [huw]; exact hgv⟩
      · right; exact ⟨by rw [hvw']; exact hgu, by rw [hut]; exact hgv⟩
      · left; exact ⟨by rw [hut]; exact hgu, by rw [hvw']; exact hgv⟩
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h0 : (0 : ℝ) ∈ Icc (φ u') (φ v') := ⟨by dsimp [φ]; linarith, by dsimp [φ]; linarith⟩
      exact intermediate_value_Icc (le_of_lt huv') hφ.continuousOn h0
    · have h0 : (0 : ℝ) ∈ Icc (φ v') (φ u') := ⟨by dsimp [φ]; linarith, by dsimp [φ]; linarith⟩
      exact intermediate_value_Icc' (le_of_lt huv') hφ.continuousOn h0
  rcases hy_ex with ⟨y, hy, hφy⟩
  have hggy : g (g y) = y := sub_eq_zero.mp hφy
  have hyI : y ∈ Icc u v := ⟨le_trans hu' hy.1, le_trans hy.2 hv'⟩
  have hgyJ : g y ∈ Icc w t := hmap y hy
  refine ⟨y, hyI, hggy, ?_⟩
  intro hfix
  have hyw : w ≤ y := by rw [← hfix]; exact hgyJ.1
  have hveqw : v = w := le_antisymm hvw (le_trans hyw hyI.2)
  have hyv : y = v := le_antisymm hyI.2 (by linarith)
  exact hsep hveqw (by rw [← hyv, hfix])

private lemma period4_to_period2_of_min {g : ℝ → ℝ} (hg : Continuous g)
    {a₀ a₁ a₂ a₃ : ℝ}
    (ha₀ : a₀ ∈ Icc (0 : ℝ) 1) (ha₁ : a₁ ∈ Icc (0 : ℝ) 1)
    (ha₂ : a₂ ∈ Icc (0 : ℝ) 1) (ha₃ : a₃ ∈ Icc (0 : ℝ) 1)
    (hg0 : g a₀ = a₁) (hg1 : g a₁ = a₂) (hg2 : g a₂ = a₃) (hg3 : g a₃ = a₀)
    (h01 : a₀ < a₁) (h02 : a₀ < a₂) (h03 : a₀ < a₃)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) :
    ∃ y ∈ Icc (0 : ℝ) 1, g (g y) = y ∧ g y ≠ y := by
  have sub_Icc : ∀ {u v : ℝ}, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 →
      ∀ y ∈ Icc u v, y ∈ Icc (0 : ℝ) 1 :=
    fun hu hv y hy => ⟨le_trans hu.1 hy.1, le_trans hy.2 hv.2⟩
  rcases lt_or_gt_of_ne h12 with h12' | h21' <;>
  rcases lt_or_gt_of_ne h13 with h13' | h31' <;>
  rcases lt_or_gt_of_ne h23 with h23' | h32'
  · -- a₀ < a₁ < a₂ < a₃
    rcases two_interval_period2 hg h12' le_rfl h23'
        (Or.inl ⟨by rw [hg1], by rw [hg2]⟩)
        (Or.inr ⟨by rw [hg3]; linarith, by rw [hg2]; linarith⟩)
        (fun _ => by rw [hg2]; exact h23.symm) with ⟨y, hy, h1, h2⟩
    exact ⟨y, sub_Icc ha₁ ha₂ y hy, h1, h2⟩
  · -- a₀ < a₁ < a₃ < a₂
    rcases two_interval_period2 hg h01 (le_of_lt h13') h32'
        (Or.inl ⟨by rw [hg0]; linarith, by rw [hg1]⟩)
        (Or.inl ⟨by rw [hg3], by rw [hg2]; linarith⟩)
        (fun h => by linarith) with ⟨y, hy, h1, h2⟩
    exact ⟨y, sub_Icc ha₀ ha₁ y hy, h1, h2⟩
  · linarith
  · -- a₀ < a₃ < a₁ < a₂
    rcases two_interval_period2 hg h03 le_rfl h31'
        (Or.inr ⟨by rw [hg3]; linarith, by rw [hg0]⟩)
        (Or.inl ⟨by rw [hg3], by rw [hg1]; linarith⟩)
        (fun _ => by rw [hg3]; exact ne_of_lt h03) with ⟨y, hy, h1, h2⟩
    exact ⟨y, sub_Icc ha₀ ha₃ y hy, h1, h2⟩
  · -- a₀ < a₂ < a₁ < a₃
    rcases two_interval_period2 hg h02 (le_of_lt h21') h13'
        (Or.inl ⟨by rw [hg0], by rw [hg2]⟩)
        (Or.inr ⟨by rw [hg3], by rw [hg1]⟩)
        (fun h => by linarith) with ⟨y, hy, h1, h2⟩
    exact ⟨y, sub_Icc ha₀ ha₂ y hy, h1, h2⟩
  · linarith
  · -- a₀ < a₂ < a₃ < a₁
    rcases two_interval_period2 hg h02 (le_of_lt h23') h31'
        (Or.inr ⟨by rw [hg2], by rw [hg0]⟩)
        (Or.inl ⟨by rw [hg3], by rw [hg1]⟩)
        (fun h => by linarith) with ⟨y, hy, h1, h2⟩
    exact ⟨y, sub_Icc ha₀ ha₂ y hy, h1, h2⟩
  · -- a₀ < a₃ < a₂ < a₁
    rcases two_interval_period2 hg h03 le_rfl h32'
        (Or.inr ⟨by rw [hg3]; linarith, by rw [hg0]; linarith⟩)
        (Or.inl ⟨by rw [hg3], by rw [hg2]⟩)
        (fun _ => by rw [hg3]; exact ne_of_lt h03) with ⟨y, hy, h1, h2⟩
    exact ⟨y, sub_Icc ha₀ ha₃ y hy, h1, h2⟩

private lemma period4_to_period2 {g : ℝ → ℝ} (hg : Continuous g)
    {x₀ x₁ x₂ x₃ : ℝ}
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hx₁ : x₁ ∈ Icc (0 : ℝ) 1)
    (hx₂ : x₂ ∈ Icc (0 : ℝ) 1) (hx₃ : x₃ ∈ Icc (0 : ℝ) 1)
    (hg0 : g x₀ = x₁) (hg1 : g x₁ = x₂) (hg2 : g x₂ = x₃) (hg3 : g x₃ = x₀)
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h03 : x₀ ≠ x₃)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    ∃ y ∈ Icc (0 : ℝ) 1, g (g y) = y ∧ g y ≠ y := by
  have hmin : (x₀ ≤ x₁ ∧ x₀ ≤ x₂ ∧ x₀ ≤ x₃) ∨ (x₁ ≤ x₂ ∧ x₁ ≤ x₃ ∧ x₁ ≤ x₀) ∨
      (x₂ ≤ x₃ ∧ x₂ ≤ x₀ ∧ x₂ ≤ x₁) ∨ (x₃ ≤ x₀ ∧ x₃ ≤ x₁ ∧ x₃ ≤ x₂) := by
    by_cases h01 : x₀ ≤ x₁ <;> by_cases h23 : x₂ ≤ x₃
    · by_cases h02 : x₀ ≤ x₂
      · exact Or.inl ⟨h01, h02, le_trans h02 h23⟩
      · exact Or.inr (Or.inr (Or.inl ⟨h23, le_of_not_ge h02, le_trans (le_of_not_ge h02) h01⟩))
    · by_cases h03 : x₀ ≤ x₃
      · exact Or.inl ⟨h01, le_trans h03 (le_of_not_ge h23), h03⟩
      · exact Or.inr (Or.inr (Or.inr ⟨le_of_not_ge h03, le_trans (le_of_not_ge h03) h01, le_of_not_ge h23⟩))
    · by_cases h12 : x₁ ≤ x₂
      · exact Or.inr (Or.inl ⟨h12, le_trans h12 h23, le_of_not_ge h01⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h23, le_trans (le_of_not_ge h12) (le_of_not_ge h01), le_of_not_ge h12⟩))
    · by_cases h13 : x₁ ≤ x₃
      · exact Or.inr (Or.inl ⟨le_trans h13 (le_of_not_ge h23), h13, le_of_not_ge h01⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨le_trans (le_of_not_ge h13) (le_of_not_ge h01), le_of_not_ge h13, le_of_not_ge h23⟩))
  rcases hmin with h0 | h1 | h2 | h3
  · exact period4_to_period2_of_min hg hx₀ hx₁ hx₂ hx₃ hg0 hg1 hg2 hg3
      (lt_of_le_of_ne h0.1 h01) (lt_of_le_of_ne h0.2.1 h02) (lt_of_le_of_ne h0.2.2 h03)
      h12 h13 h23
  · exact period4_to_period2_of_min hg hx₁ hx₂ hx₃ hx₀ hg1 hg2 hg3 hg0
      (lt_of_le_of_ne h1.1 h12) (lt_of_le_of_ne h1.2.1 h13) (lt_of_le_of_ne h1.2.2 h01.symm)
      h23 h02.symm h03.symm
  · exact period4_to_period2_of_min hg hx₂ hx₃ hx₀ hx₁ hg2 hg3 hg0 hg1
      (lt_of_le_of_ne h2.1 h23) (lt_of_le_of_ne h2.2.1 h02.symm) (lt_of_le_of_ne h2.2.2 h12.symm)
      h03.symm h13.symm h01
  · exact period4_to_period2_of_min hg hx₃ hx₀ hx₁ hx₂ hg3 hg0 hg1 hg2
      (lt_of_le_of_ne h3.1 h03.symm) (lt_of_le_of_ne h3.2.1 h13.symm) (lt_of_le_of_ne h3.2.2 h23.symm)
      h01 h02 h12

private lemma hasPeriod_step {a : ℝ} (ha1 : 1 < a) (ha4 : a ≤ 4) (n : ℕ)
    (h : HasPeriod a (2 ^ (n + 1))) : HasPeriod a (2 ^ n) := by
  cases n with
  | zero =>
    refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
    have hfix : Function.IsPeriodicPt (f a) 1 0 := by
      simp [Function.IsPeriodicPt, Function.IsFixedPt, f]
    exact le_antisymm (hfix.minimalPeriod_le zero_lt_one) (hfix.minimalPeriod_pos zero_lt_one)
  | succ k =>
    rcases h with ⟨x, hx, hper⟩
    set g : ℝ → ℝ := (f a)^[2 ^ k]
    have hg_cont : Continuous g := (f_continuous a).iterate (2 ^ k)
    have ha0 : 0 ≤ a := by linarith
    have hg_iter : ∀ j : ℕ, g^[j] x = (f a)^[2 ^ k * j] x := by
      intro j
      change ((f a)^[2 ^ k])^[j] x = (f a)^[2 ^ k * j] x
      rw [← Function.iterate_mul]
    have hper4 : g^[4] x = x := by
      rw [hg_iter 4]
      have hpow : 2 ^ k * 4 = 2 ^ (k + 2) := by ring
      rw [hpow, ← hper]
      exact Function.iterate_minimalPeriod
    have hne_lt4 : ∀ j : ℕ, 0 < j → j < 4 → g^[j] x ≠ x := by
      intro j hj0 hj4 heq
      rw [hg_iter j] at heq
      have hpos : 0 < 2 ^ k * j := Nat.mul_pos (by positivity) hj0
      have hle : Function.minimalPeriod (f a) x ≤ 2 ^ k * j :=
        Function.IsPeriodicPt.minimalPeriod_le hpos heq
      rw [hper] at hle
      have hlt : 2 ^ k * j < 2 ^ (k + 2) := by
        have : 2 ^ (k + 2) = 2 ^ k * 4 := by ring
        rw [this]
        exact Nat.mul_lt_mul_of_pos_left hj4 (by positivity)
      exact Nat.not_lt_of_ge hle hlt
    have hdist : ∀ i j : ℕ, i < j → j < 4 → g^[i] x ≠ g^[j] x := by
      intro i j hij hj4 heq
      have hji0 : 0 < j - i := by omega
      have hji4 : j - i < 4 := by omega
      apply hne_lt4 (j - i) hji0 hji4
      have h1 : g^[4 - i] (g^[i] x) = x := by
        rw [← Function.iterate_add_apply]
        have : 4 - i + i = 4 := by omega
        rw [this, hper4]
      have h2 : g^[4 - i] (g^[j] x) = g^[j - i] x := by
        rw [← Function.iterate_add_apply]
        have : 4 - i + j = j - i + 4 := by omega
        rw [this, Function.iterate_add_apply, hper4]
      rw [← h2, ← heq, h1]
    have hx_mem : ∀ j : ℕ, g^[j] x ∈ Icc (0 : ℝ) 1 := by
      intro j
      rw [hg_iter j]
      exact f_iterate_mapsTo_Icc ha0 ha4 hx _
    rcases period4_to_period2 hg_cont (hx_mem 0) (hx_mem 1) (hx_mem 2) (hx_mem 3)
        rfl rfl rfl hper4
        (hdist 0 1 (by omega) (by omega))
        (hdist 0 2 (by omega) (by omega))
        (hdist 0 3 (by omega) (by omega))
        (hdist 1 2 (by omega) (by omega))
        (hdist 1 3 (by omega) (by omega))
        (hdist 2 3 (by omega) (by omega)) with ⟨y, hy, hggy, hgy⟩
    refine ⟨y, hy, ?_⟩
    have hper2 : Function.IsPeriodicPt (f a) (2 ^ (k + 1)) y := by
      change (f a)^[2 ^ (k + 1)] y = y
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      rw [hpow, Function.iterate_add_apply]
      exact hggy
    have hdvd : Function.minimalPeriod (f a) y ∣ 2 ^ (k + 1) := hper2.minimalPeriod_dvd
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd with ⟨j, hjle, hj⟩
    have hj_eq : j = k + 1 := by
      by_contra hne
      have hjk : j ≤ k := by omega
      have hdivk : 2 ^ j ∣ 2 ^ k := Nat.pow_dvd_pow 2 hjk
      rcases hdivk with ⟨q, hq⟩
      have hfixk : (f a)^[2 ^ k] y = y := by
        rw [hq, Function.iterate_mul, ← hj]
        exact Function.IsFixedPt.iterate Function.iterate_minimalPeriod q
      exact hgy hfixk
    rw [hj, hj_eq]

private lemma crit_le_succ (n : ℕ) : crit n ≤ crit (n + 1) := by
  unfold crit
  apply csInf_le_csInf
  · exact ⟨1, fun a ha => le_of_lt ha.1⟩
  · refine ⟨4, by norm_num, le_rfl, hasPeriod_four ?_⟩
    have : 2 ^ 1 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · intro a ha
    exact ⟨ha.1, ha.2.1, hasPeriod_step ha.1 ha.2.1 n ha.2.2⟩

end OMA.FeigenbaumH1

theorem OMA.solution :
    OMA.R_transcendence_of_the_feigenbaum_bifurcation_constant_p_0013_R1.H1 := by
  intro δ hδ htend
  exfalso
  have hnonneg : ∀ n : ℕ,
      0 ≤ (crit (n + 1) - crit n) / (crit (n + 2) - crit (n + 1)) := by
    intro n
    exact div_nonneg (sub_nonneg.mpr (OMA.FeigenbaumH1.crit_le_succ n))
      (sub_nonneg.mpr (OMA.FeigenbaumH1.crit_le_succ (n + 1)))
  have hδ0 : 0 ≤ δ := ge_of_tendsto' htend hnonneg
  linarith
