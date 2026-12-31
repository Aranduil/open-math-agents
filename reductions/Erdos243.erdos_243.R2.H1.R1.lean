import OMAReductions.R_Erdos243_erdos_243_R2

-- Credit: @Qwert-ly

/-!
# Record numerators and recurrent denominator divisors for Erdős 243

The transition describes the reduced rational tails. At a late record the preceding
window has no cancellation, so recurrent divisors exclude whole blocks of record values.
-/

namespace OMA.R_Erdos243_erdos_243_R2_H1_R1

open Filter Topology

/-- Unbounded record values meet every short window on arbitrarily long intervals. -/
def H1 : Prop :=
  ∀ a p q g : ℕ → ℕ,
    (∀ n, 2 ≤ a n ∧ 0 < p n ∧ 0 < q n ∧ 0 < g n ∧
      Nat.Coprime (p n) (q n) ∧
      q n + g n * p (n + 1) = a n * p n ∧
      g n * q (n + 1) = a n * q n) →
    Tendsto (fun n => ((g n : ℝ) * (p (n + 1) : ℝ)) / (p n : ℝ))
      atTop (𝓝 1) →
    BddAbove (Set.range p) ∨
      ∃ B : ℕ, 0 < B ∧ ∀ L : ℕ, ∃ h : ℕ, ∀ k : ℕ, k ≤ L →
        ∃ n : ℕ, (∀ i : ℕ, i < n → p i < p n) ∧
          h + k ≤ p n ∧ p n < h + k + B

/-- Some divisors away from any prescribed finite prime set recur with bounded delay. -/
def H2 : Prop :=
  ∀ a p q g : ℕ → ℕ,
    (∀ n, 2 ≤ a n ∧ 0 < p n ∧ 0 < q n ∧ 0 < g n ∧
      Nat.Coprime (p n) (q n) ∧
      q n + g n * p (n + 1) = a n * p n ∧
      g n * q (n + 1) = a n * q n) →
    Tendsto (fun n => ((g n : ℝ) * (p (n + 1) : ℝ)) / (p n : ℝ))
      atTop (𝓝 1) →
    ∀ K : ℕ, 0 < K → ∃ m L N : ℕ, 1 < m ∧ Nat.Coprime m K ∧
      ∀ s : ℕ, N ≤ s → ∃ i : ℕ, s ≤ i ∧ i ≤ s + L ∧ 1 < Nat.gcd m (q i)

section Helpers

private lemma window_limit {p g : ℕ → ℕ} (hp : ∀ n, 0 < p n)
    (hu : Tendsto (fun n => (g n : ℝ) * p (n + 1) / p n) atTop (𝓝 1)) (L : ℕ) :
    Tendsto (fun s => ((∏ j ∈ Finset.range L, g (s + j) : ℕ) : ℝ) *
      p (s + L) / p s) atTop (𝓝 1) := by
  induction L with
  | zero =>
    have h : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    refine h.congr' (Eventually.of_forall fun s => ?_)
    have hn : (p s : ℝ) ≠ 0 := by exact_mod_cast (hp s).ne'
    simp only [Finset.range_zero, Finset.prod_empty, Nat.cast_one, one_mul, add_zero,
      div_self hn]
  | succ L ih =>
    have h := ih.mul (hu.comp (tendsto_add_atTop_nat L))
    rw [one_mul] at h
    refine h.congr' (Eventually.of_forall fun s => ?_)
    change ((↑(∏ j ∈ Finset.range L, g (s + j)) : ℝ) * p (s + L) / p s) *
      ((g (s + L) : ℝ) * p (s + L + 1) / p (s + L)) =
      (↑(∏ j ∈ Finset.range (L + 1), g (s + j)) : ℝ) * p (s + L + 1) / p s
    rw [Finset.prod_range_succ, Nat.cast_mul]
    have h₀ : (p s : ℝ) ≠ 0 := by exact_mod_cast (hp s).ne'
    have h₁ : (p (s + L) : ℝ) ≠ 0 := by exact_mod_cast (hp (s + L)).ne'
    field

private lemma window_dvd {a q g : ℕ → ℕ}
    (hq : ∀ n, g n * q (n + 1) = a n * q n) (s L i : ℕ) (hi : s ≤ i)
    (he : i ≤ s + L) :
    q i ∣ (∏ j ∈ Finset.range L, g (s + j)) * q (s + L) := by
  induction L with
  | zero =>
    have : i = s := by omega
    simp [this]
  | succ L ih =>
    by_cases h : i = s + L.succ
    · rw [h]
      exact dvd_mul_left _ _
    change q i ∣ (∏ j ∈ Finset.range (L + 1), g (s + j)) * q (s + L + 1)
    rw [Finset.prod_range_succ, mul_assoc, hq, mul_left_comm]
    exact dvd_mul_of_dvd_right (ih (by omega)) _

private lemma record_window {a p q g : ℕ → ℕ} (hp : ∀ n, 0 < p n)
    (hg : ∀ n, 0 < g n) (hq : ∀ n, g n * q (n + 1) = a n * q n)
    (hu : Tendsto (fun n => (g n : ℝ) * p (n + 1) / p n) atTop (𝓝 1)) (L : ℕ) :
    ∀ᶠ s in atTop, (∀ i, i < s + L → p i < p (s + L)) →
      ∀ i, s ≤ i → i ≤ s + L → q i ∣ q (s + L) := by
  filter_upwards [(window_limit hp hu L).eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))]
    with s hs
  intro hr i hi he
  let G := ∏ j ∈ Finset.range L, g (s + j)
  have hs' : (G : ℝ) * p (s + L) / p s < 2 := hs
  have hpos : (0 : ℝ) < p s := by exact_mod_cast hp s
  have hlt : G * p (s + L) < 2 * p s := by
    exact_mod_cast (div_lt_iff₀ hpos).mp hs'
  have hle : p s ≤ p (s + L) := by
    rcases eq_or_lt_of_le (show s ≤ s + L by omega) with h | h
    · exact le_of_eq (congrArg p h)
    · exact (hr s h).le
  have hG : G = 1 := by
    have hposG : 0 < G := Finset.prod_pos fun j _ => hg (s + j)
    by_contra h
    exact hlt.not_ge (Nat.mul_le_mul (show 2 ≤ G by omega) hle)
  have hd : q i ∣ G * q (s + L) := window_dvd hq s L i hi he
  rwa [hG, one_mul] at hd

private lemma avoid_modulus {a p q g : ℕ → ℕ} (hp : ∀ n, 0 < p n)
    (hg : ∀ n, 0 < g n) (hc : ∀ n, Nat.Coprime (p n) (q n))
    (hq : ∀ n, g n * q (n + 1) = a n * q n)
    (hu : Tendsto (fun n => (g n : ℝ) * p (n + 1) / p n) atTop (𝓝 1))
    {m L N : ℕ} (hm : ∀ s, N ≤ s → ∃ i, s ≤ i ∧ i ≤ s + L ∧ 1 < Nat.gcd m (q i)) :
    ∃ D : ℕ, ∀ n, D ≤ n → (∀ i, i < n → p i < p n) → ¬ m ∣ p n := by
  obtain ⟨S, hS⟩ := eventually_atTop.1 (record_window hp hg hq hu L)
  refine ⟨S + N + L, ?_⟩
  intro n hn hr hd
  obtain ⟨i, hi, hi', hgt⟩ := hm (n - L) (by omega)
  have hw := hS (n - L) (by omega)
  rw [Nat.sub_add_cancel (show L ≤ n by omega)] at hw hi'
  have hdq := hw hr i hi hi'
  exact hgt.ne' (Nat.eq_one_of_dvd_coprimes (hc n)
    ((Nat.gcd_dvd_left m (q i)).trans hd) ((Nat.gcd_dvd_right m (q i)).trans hdq))

private lemma excluded_blocks {p : ℕ → ℕ}
    (hav : ∀ K : ℕ, 0 < K → ∃ m D : ℕ, 1 < m ∧ Nat.Coprime m K ∧
      ∀ n, D ≤ n → (∀ i, i < n → p i < p n) → ¬ m ∣ p n) (B : ℕ) :
    ∃ M x T : ℕ, 0 < M ∧ ∀ y, y ≡ x [MOD M] → ∀ n, T ≤ n →
      (∀ i, i < n → p i < p n) → y ≤ p n → y + B ≤ p n := by
  induction B with
  | zero =>
    exact ⟨1, 0, 0, one_pos, fun _ _ _ _ _ h => h⟩
  | succ B ih =>
    obtain ⟨K, x, T, hK, hx⟩ := ih
    obtain ⟨m, D, hm, hc, hd⟩ := hav K hK
    let r := m * B - B
    obtain ⟨z, hz, hz'⟩ := Nat.chineseRemainder hc r x
    refine ⟨m * K, z, D + T, Nat.mul_pos (by omega) hK, ?_⟩
    intro y hy n hn hr hle
    have hyK := (hy.of_dvd (dvd_mul_left K m)).trans hz'
    have hym := (hy.of_dvd (dvd_mul_right m K)).trans hz
    have h := hx y hyK n (by omega) hr hle
    have hne : y + B ≠ p n := by
      intro he
      apply hd n (by omega) hr
      rw [← he, ← Nat.modEq_zero_iff_dvd]
      refine (hym.add_right B).trans ?_
      have hB : B ≤ m * B := by
        simpa only [one_mul] using Nat.mul_le_mul_right B (show 1 ≤ m by omega)
      rw [show r + B = m * B from Nat.sub_add_cancel hB]
      exact (dvd_mul_right m B).modEq_zero_nat
    omega

private lemma nearby_class (M x w : ℕ) (hM : 0 < M) :
    ∃ t : ℕ, t < M ∧ w + t ≡ x [MOD M] := by
  have hw : w ≤ M * w := by
    simpa only [one_mul] using Nat.mul_le_mul_right w (show 1 ≤ M from hM)
  let v := M * w + x - w
  refine ⟨v % M, Nat.mod_lt _ hM, ((Nat.mod_modEq v M).add_left w).trans ?_⟩
  rw [show w + v = M * w + x from Nat.add_sub_of_le (by omega)]
  exact Nat.ModEq.modulus_mul_add

private lemma bounded_records (h₁ : H1) (h₂ : H2) (a p q g : ℕ → ℕ)
    (hs : ∀ n, 2 ≤ a n ∧ 0 < p n ∧ 0 < q n ∧ 0 < g n ∧ Nat.Coprime (p n) (q n) ∧
      q n + g n * p (n + 1) = a n * p n ∧ g n * q (n + 1) = a n * q n)
    (hu : Tendsto (fun n => (g n : ℝ) * p (n + 1) / p n) atTop (𝓝 1)) :
    BddAbove (Set.range p) := by
  rcases h₁ a p q g hs hu with hb | ⟨B, _, hgap⟩
  · exact hb
  have hav : ∀ K : ℕ, 0 < K → ∃ m D : ℕ, 1 < m ∧ Nat.Coprime m K ∧
      ∀ n, D ≤ n → (∀ i, i < n → p i < p n) → ¬ m ∣ p n := by
    intro K hK
    obtain ⟨m, L, N, hm, hc, hd⟩ := h₂ a p q g hs hu K hK
    obtain ⟨D, hD⟩ := avoid_modulus (p := p) (a := a) (g := g) (q := q)
      (fun n => (hs n).2.1) (fun n => (hs n).2.2.2.1)
      (fun n => (hs n).2.2.2.2.1) (fun n => (hs n).2.2.2.2.2.2) hu hd
    exact ⟨m, D, hm, hc, hD⟩
  obtain ⟨M, x, T, hM, hx⟩ := excluded_blocks hav B
  let H := (Finset.range T).sup p + 1
  obtain ⟨h, hh⟩ := hgap (H + M)
  obtain ⟨t, ht, hy⟩ := nearby_class M x (h + H) hM
  rw [add_assoc] at hy
  obtain ⟨n, hr, hl, hu'⟩ := hh (H + t) (by omega)
  have hn : T ≤ n := by
    by_contra! hn
    have hsmall : p n ≤ (Finset.range T).sup p := Finset.le_sup (Finset.mem_range.mpr hn)
    unfold H at hl
    omega
  exact (hu'.not_ge (hx _ hy n hn hr hl)).elim

private lemma integer_lock {p g : ℕ → ℕ} (hp : ∀ n, 0 < p n)
    (hu : Tendsto (fun n => (g n : ℝ) * p (n + 1) / p n) atTop (𝓝 1))
    (hb : BddAbove (Set.range p)) :
    ∀ᶠ n in atTop, g n * p (n + 1) = p n := by
  obtain ⟨C, hC⟩ := hb
  have hle (n : ℕ) : p n ≤ C := hC (Set.mem_range_self n)
  have hpos : (0 : ℝ) < C := by exact_mod_cast (hp 0).trans_le (hle 0)
  have he : (0 : ℝ) < 1 / C := by positivity
  filter_upwards [hu.eventually (lt_mem_nhds (sub_lt_self (1 : ℝ) he)),
    hu.eventually (gt_mem_nhds (lt_add_of_pos_right (1 : ℝ) he))] with n hl hr
  have hn : (0 : ℝ) < p n := by exact_mod_cast hp n
  have hsmall : (1 / (C : ℝ)) * p n ≤ 1 := by
    rw [one_div, inv_mul_le_iff₀ hpos, mul_one]
    exact_mod_cast hle n
  have hlo : (p n : ℝ) < (g n : ℝ) * p (n + 1) + 1 := by
    linarith only [hsmall, (lt_div_iff₀ hn).mp hl]
  have hhi : (g n : ℝ) * p (n + 1) < (p n : ℝ) + 1 := by
    linarith only [hsmall, (div_lt_iff₀ hn).mp hr]
  have hlo' : p n < g n * p (n + 1) + 1 := by exact_mod_cast hlo
  have hhi' : g n * p (n + 1) < p n + 1 := by exact_mod_cast hhi
  omega

private lemma recurrence (h₁ : H1) (h₂ : H2) (a p q g : ℕ → ℕ)
    (hs : ∀ n, 2 ≤ a n ∧ 0 < p n ∧ 0 < q n ∧ 0 < g n ∧ Nat.Coprime (p n) (q n) ∧
      q n + g n * p (n + 1) = a n * p n ∧ g n * q (n + 1) = a n * q n)
    (hu : Tendsto (fun n => (g n : ℝ) * p (n + 1) / p n) atTop (𝓝 1)) :
    ∀ᶠ n in atTop, a (n + 1) = a n ^ 2 - a n + 1 := by
  have hb := bounded_records h₁ h₂ a p q g hs hu
  have he := integer_lock (fun n => (hs n).2.1) hu hb
  have ht : ∀ᶠ n in atTop, p n = 1 ∧ q n + 1 = a n := by
    filter_upwards [he] with n hn
    obtain ⟨_, _, _, _, hc, h, _⟩ := hs n
    rw [hn] at h
    have hd : p n ∣ q n + p n := by
      rw [h]
      exact dvd_mul_left _ _
    have hp := Nat.eq_one_of_dvd_coprimes hc (dvd_refl _) (Nat.dvd_add_self_right.mp hd)
    rw [hp, mul_one] at h
    exact ⟨hp, h⟩
  filter_upwards [he, ht, (tendsto_add_atTop_nat 1).eventually ht] with n hn h h'
  change p (n + 1) = 1 ∧ q (n + 1) + 1 = a (n + 1) at h'
  rw [h.1, h'.1, mul_one] at hn
  have hq := (hs n).2.2.2.2.2.2
  rw [hn, one_mul] at hq
  have heq : a n ^ 2 = q (n + 1) + a n := by
    calc
      a n ^ 2 = a n * (q n + 1) := by rw [h.2, pow_two]
      _ = q (n + 1) + a n := by rw [mul_add, mul_one, hq]
  rw [heq, Nat.add_sub_cancel, h'.2]

private lemma rational_tails (a : ℕ → ℕ) (ha : ∀ n, 2 ≤ a n)
    (hd : ∀ n, 2 * a n ≤ a (n + 1))
    (hs : Summable (fun n => (1 : ℚ) / a n)) :
    ∃ T : ℕ → ℚ, ∀ n, 0 < T n ∧ T n ≤ 2 / (a n : ℚ) ∧
      T n = 1 / (a n : ℚ) + T (n + 1) := by
  have hpos (n : ℕ) : (0 : ℚ) < a n := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (ha n)
  let f : ℕ → ℚ := fun n => 1 / (a n : ℚ)
  let T : ℕ → ℚ := fun n => ∑' k, f (k + n)
  have hsum (n : ℕ) : Summable (fun k => f (k + n)) :=
    (summable_nat_add_iff n).2 (show Summable f from hs)
  have hstep (n : ℕ) : T n = f n + T (n + 1) := by
    unfold T
    rw [(hsum n).tsum_eq_zero_add, zero_add]
    have he (k : ℕ) : k + 1 + n = k + (n + 1) := by omega
    simp only [he]
  have hhalf (n : ℕ) : 2 / (a (n + 1) : ℚ) ≤ f n := by
    apply (div_le_div_iff₀ (hpos (n + 1)) (hpos n)).2
    rw [one_mul]
    exact_mod_cast hd n
  refine ⟨T, fun n => ⟨?_, ?_, hstep n⟩⟩
  · have hnon : 0 ≤ T (n + 1) := by
      unfold T
      apply tsum_nonneg
      intro k
      exact (div_pos zero_lt_one (hpos (k + (n + 1)))).le
    rw [hstep]
    exact add_pos_of_pos_of_nonneg (div_pos one_pos (hpos n)) hnon
  · apply le_of_tendsto' (hsum n).hasSum.tendsto_sum_nat
    intro k
    have hbound : (∑ i ∈ Finset.range k, f (i + n)) + 2 / (a (k + n) : ℚ) ≤
        2 / (a n : ℚ) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, show k.succ + n = k + n + 1 by omega]
        have he : f (k + n) + f (k + n) = 2 / (a (k + n) : ℚ) := by
          unfold f
          ring
        linarith only [ih, he, hhalf (k + n)]
    exact le_trans (le_add_of_nonneg_right (by positivity)) hbound

private lemma reduce_step {a p q r s : ℕ} (ha : 0 < a) (hq : 0 < q) (hs : 0 < s)
    (hc : Nat.Coprime r s) (ht : (p : ℚ) / q = 1 / (a : ℚ) + (r : ℚ) / s) :
    ∃ g : ℕ, 0 < g ∧ q + g * r = a * p ∧ g * s = a * q := by
  have hcross : q * s + (a * q) * r = (a * p) * s := by
    have he : (q : ℚ) * s + ((a : ℚ) * q) * r = ((a : ℚ) * p) * s := by
      field_simp at ht
      linarith only [ht]
    exact_mod_cast he
  have hd : s ∣ (a * q) * r := by
    apply (Nat.dvd_add_right (dvd_mul_left s q)).mp
    rw [hcross]
    exact dvd_mul_left _ _
  obtain ⟨g, hg⟩ := hc.symm.dvd_mul_right.mp hd
  have hg' : g * s = a * q := by rw [hg, mul_comm]
  refine ⟨g, ?_, ?_, hg'⟩
  · have hpos := Nat.mul_pos ha hq
    rw [hg] at hpos
    by_contra! h
    rw [show g = 0 by omega, mul_zero] at hpos
    exact lt_irrefl _ hpos
  · apply Nat.mul_right_cancel hs
    rw [← hg'] at hcross
    rw [← hcross]
    ring

private lemma reduced_tails (a : ℕ → ℕ) (T : ℕ → ℚ) (ha : ∀ n, 2 ≤ a n)
    (ht : ∀ n, 0 < T n ∧ T n ≤ 2 / (a n : ℚ) ∧ T n = 1 / (a n : ℚ) + T (n + 1)) :
    ∃ p q g : ℕ → ℕ, (∀ n, (T n : ℝ) = (p n : ℝ) / q n) ∧
      ∀ n, 2 ≤ a n ∧ 0 < p n ∧ 0 < q n ∧ 0 < g n ∧ Nat.Coprime (p n) (q n) ∧
        q n + g n * p (n + 1) = a n * p n ∧ g n * q (n + 1) = a n * q n := by
  let p := fun n => (T n).num.natAbs
  let q := fun n => (T n).den
  have hp (n : ℕ) : 0 < p n := by
    exact Int.natAbs_pos.mpr (Rat.num_pos.mpr (ht n).1).ne'
  have hq (n : ℕ) : 0 < q n := (T n).den_pos
  have hc (n : ℕ) : Nat.Coprime (p n) (q n) := (T n).reduced
  have he (n : ℕ) : (p n : ℚ) / q n = T n := by
    have hn : (p n : ℤ) = (T n).num := Int.natAbs_of_nonneg (Rat.num_pos.mpr (ht n).1).le
    rw [← Int.cast_natCast, hn]
    exact Rat.num_div_den _
  have hex (n : ℕ) : ∃ g : ℕ, 0 < g ∧ q n + g * p (n + 1) = a n * p n ∧
      g * q (n + 1) = a n * q n := by
    have h := ha n
    apply reduce_step (a := a n) (p := p n) (by omega) (hq n) (hq (n + 1)) (hc (n + 1))
    rw [he, he, (ht n).2.2]
  choose g hg using hex
  refine ⟨p, q, g, ?_, fun n => ⟨ha n, hp n, hq n, (hg n).1, hc n, (hg n).2⟩⟩
  intro n
  have h := congrArg (fun z : ℚ => (z : ℝ)) (he n).symm
  simpa only [Rat.cast_div, Rat.cast_natCast] using h

private lemma normalized_tails (a : ℕ → ℕ) (T : ℕ → ℚ) (ha : ∀ n, 2 ≤ a n)
    (hinf : Tendsto a atTop atTop)
    (hr : Tendsto (fun n => (a (n + 1) : ℝ) / (a n : ℝ) ^ 2) atTop (𝓝 1))
    (ht : ∀ n, 0 < T n ∧ T n ≤ 2 / (a n : ℚ) ∧ T n = 1 / (a n : ℚ) + T (n + 1)) :
    Tendsto (fun n => (a n : ℝ) * (T n : ℝ)) atTop (𝓝 1) := by
  have hpos (n : ℕ) : (0 : ℝ) < a n := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (ha n)
  have hi : Tendsto (fun n => 1 / (a n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hinf
  have hz : Tendsto (fun n => (a n : ℝ) / a (n + 1)) atTop (𝓝 0) := by
    have h := hi.div hr one_ne_zero
    rw [zero_div] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    change 1 / (a n : ℝ) / ((a (n + 1) : ℝ) / (a n : ℝ) ^ 2) = _
    have hn := hpos n
    have hn' := hpos (n + 1)
    field
  have hupper : Tendsto (fun n => 1 + 2 * ((a n : ℝ) / a (n + 1))) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := (2 : ℝ))).mul hz)
  have he (n : ℕ) : (a n : ℝ) * (T n : ℝ) = 1 + (a n : ℝ) * (T (n + 1) : ℝ) := by
    rw [(ht n).2.2, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, mul_add,
      one_div, mul_inv_cancel₀ (hpos n).ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper ?_ ?_
  · intro n
    change 1 ≤ (a n : ℝ) * (T n : ℝ)
    rw [he]
    exact le_add_of_nonneg_right (mul_nonneg (hpos n).le (Rat.cast_pos.mpr (ht (n + 1)).1).le)
  · intro n
    change (a n : ℝ) * (T n : ℝ) ≤ 1 + 2 * ((a n : ℝ) / a (n + 1))
    rw [he]
    have h : (T (n + 1) : ℝ) ≤ 2 / (a (n + 1) : ℝ) := by
      simpa only [Rat.cast_ofNat, Rat.cast_div, Rat.cast_natCast] using
        (Rat.cast_le (K := ℝ)).mpr (ht (n + 1)).2.1
    have h' := mul_le_mul_of_nonneg_left h (hpos n).le
    rw [← mul_div_assoc, mul_comm (a n : ℝ) 2, mul_div_assoc] at h'
    exact add_le_add le_rfl h'

private lemma change_scale {a b p q r s g : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 0 < p)
    (hq : 0 < q) (hs : 0 < s) (hg : g * s = a * q) :
    b * (r / s) / (a * (p / q)) / (b / a ^ 2) = g * r / p := by
  rw [(eq_div_iff hs.ne').mpr hg]
  field

private lemma tail_recurrence (h₁ : H1) (h₂ : H2) (a : ℕ → ℕ) (ha : ∀ n, 2 ≤ a n)
    (hd : ∀ n, 2 * a n ≤ a (n + 1)) (hinf : Tendsto a atTop atTop)
    (hr : Tendsto (fun n => (a (n + 1) : ℝ) / (a n : ℝ) ^ 2) atTop (𝓝 1))
    (hs : Summable (fun n => (1 : ℚ) / a n)) :
    ∀ᶠ n in atTop, a (n + 1) = a n ^ 2 - a n + 1 := by
  obtain ⟨T, ht⟩ := rational_tails a ha hd hs
  obtain ⟨p, q, g, he, hstep⟩ := reduced_tails a T ha ht
  have h := normalized_tails a T ha hinf hr ht
  have hlim := ((h.comp (tendsto_add_atTop_nat 1)).div h one_ne_zero).div hr one_ne_zero
  rw [div_one, div_one] at hlim
  apply recurrence h₁ h₂ a p q g hstep
  refine hlim.congr' (Eventually.of_forall fun n => ?_)
  change (a (n + 1) : ℝ) * (T (n + 1) : ℝ) / ((a n : ℝ) * (T n : ℝ)) /
    ((a (n + 1) : ℝ) / (a n : ℝ) ^ 2) = _
  rw [he, he]
  have hpos (i : ℕ) : 0 < a i := lt_of_lt_of_le (by decide : 0 < 2) (ha i)
  apply change_scale
  · exact_mod_cast hpos n
  · exact_mod_cast hpos (n + 1)
  · exact_mod_cast (hstep n).2.1
  · exact_mod_cast (hstep n).2.2.1
  · exact_mod_cast (hstep (n + 1)).2.2.1
  · exact_mod_cast (hstep n).2.2.2.2.2.2

private lemma eventual_doubling (a : ℕ → ℕ) (hinf : Tendsto a atTop atTop)
    (hr : Tendsto (fun n => (a (n + 1) : ℝ) / (a n : ℝ) ^ 2) atTop (𝓝 1)) :
    ∀ᶠ n in atTop, 2 ≤ a n ∧ 2 * a n ≤ a (n + 1) := by
  filter_upwards [hinf.eventually (eventually_ge_atTop 4),
    hr.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))] with n hn h
  refine ⟨by omega, ?_⟩
  have hn' : (4 : ℝ) ≤ a n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < a n := by linarith only [hn']
  have hp : 0 < (a n : ℝ) ^ 2 := pow_pos hpos _
  have hd : 2 * (a n : ℝ) ≤ a (n + 1) := by
    linarith only [(lt_div_iff₀ hp).mp h, mul_le_mul_of_nonneg_right hn' hpos.le]
  exact_mod_cast hd

theorem main : H1 → H2 → OMA.R_Erdos243_erdos_243_R2.H1 := by
  intro h₁ h₂ a _ hmono hlim hsum
  have hr : Tendsto (fun n => (a (n + 1) : ℝ) / (a n : ℝ) ^ 2) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Nat.add_sub_cancel] using
      hlim.comp (tendsto_add_atTop_nat 1)
  obtain ⟨d, hd⟩ := eventually_atTop.1 (eventual_doubling a hmono.tendsto_atTop hr)
  let b := fun n => a (n + d)
  have hb (n : ℕ) : 2 ≤ b n ∧ 2 * b n ≤ b (n + 1) := by
    unfold b
    rw [add_right_comm n 1 d]
    exact hd (n + d) (by omega)
  have hr' : Tendsto (fun n => (b (n + 1) : ℝ) / (b n : ℝ) ^ 2) atTop (𝓝 1) := by
    refine (hr.comp (tendsto_add_atTop_nat d)).congr' (Eventually.of_forall fun n => ?_)
    change (a (n + d + 1) : ℝ) / (a (n + d) : ℝ) ^ 2 = _
    unfold b
    rw [add_right_comm n d 1]
  have hs : Summable (fun n => (1 : ℚ) / b n) := (summable_nat_add_iff d).2 hsum
  have ht := tail_recurrence h₁ h₂ b (fun n => (hb n).1) (fun n => (hb n).2)
    (hmono.tendsto_atTop.comp (tendsto_add_atTop_nat d)) hr' hs
  obtain ⟨N, hN⟩ := eventually_atTop.1 ht
  filter_upwards [eventually_ge_atTop (N + d + 1)] with n hn
  have h := hN (n - d - 1) (by omega)
  unfold b at h
  rwa [show n - d - 1 + 1 + d = n by omega, show n - d - 1 + d = n - 1 by omega] at h

end Helpers

end OMA.R_Erdos243_erdos_243_R2_H1_R1
