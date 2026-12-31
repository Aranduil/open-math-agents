import OMAStatements.S_arxiv_2211_09209_c2
import Mathlib

namespace OMA.P_arxiv_2211_09209_c2
open OMA.S_arxiv_2211_09209_c2

def IsO (m : ℕ) (w : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, |h| < δ → |w h| ≤ ε * |h| ^ m

lemma IsO.congr {m : ℕ} {w w' : ℝ → ℝ} (h : IsO m w) (he : ∀ t, w t = w' t) : IsO m w' := by
  intro ε hε
  obtain ⟨δ, hδ, hw⟩ := h ε hε
  exact ⟨δ, hδ, fun t ht => by rw [← he]; exact hw t ht⟩

lemma IsO.add {m : ℕ} {w w' : ℝ → ℝ} (h : IsO m w) (h' : IsO m w') :
    IsO m (fun t => w t + w' t) := by
  intro ε hε
  obtain ⟨δ, hδ, hw⟩ := h (ε / 2) (by positivity)
  obtain ⟨δ', hδ', hw'⟩ := h' (ε / 2) (by positivity)
  refine ⟨min δ δ', lt_min hδ hδ', fun t ht => ?_⟩
  have h1 := hw t (lt_of_lt_of_le ht (min_le_left _ _))
  have h2 := hw' t (lt_of_lt_of_le ht (min_le_right _ _))
  calc |w t + w' t| ≤ |w t| + |w' t| := abs_add_le _ _
    _ ≤ ε / 2 * |t| ^ m + ε / 2 * |t| ^ m := add_le_add h1 h2
    _ = ε * |t| ^ m := by ring

lemma IsO.const_mul {m : ℕ} {w : ℝ → ℝ} (h : IsO m w) (c : ℝ) :
    IsO m (fun t => c * w t) := by
  intro ε hε
  obtain ⟨δ, hδ, hw⟩ := h (ε / (|c| + 1)) (by positivity)
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have h1 := hw t ht
  rw [abs_mul]
  calc |c| * |w t| ≤ (|c| + 1) * (ε / (|c| + 1) * |t| ^ m) :=
        mul_le_mul (by linarith) h1 (abs_nonneg _) (by positivity)
    _ = ε * |t| ^ m := by field_simp

lemma IsO.sub {m : ℕ} {w w' : ℝ → ℝ} (h : IsO m w) (h' : IsO m w') :
    IsO m (fun t => w t - w' t) :=
  (h.add (h'.const_mul (-1))).congr (fun t => by ring)

lemma IsO.comp_mul {m : ℕ} {w : ℝ → ℝ} (h : IsO m w) (a : ℝ) :
    IsO m (fun t => w (a * t)) := by
  intro ε hε
  obtain ⟨δ, hδ, hw⟩ := h (ε / (|a| ^ m + 1)) (by positivity)
  refine ⟨δ / (|a| + 1), by positivity, fun t ht => ?_⟩
  have hat : |a * t| < δ := by
    rw [abs_mul]
    have h1 : |t| * (|a| + 1) < δ := by
      rwa [lt_div_iff₀ (by positivity)] at ht
    nlinarith [abs_nonneg a, abs_nonneg t]
  have h1 := hw _ hat
  rw [abs_mul, mul_pow] at h1
  calc |w (a * t)| ≤ ε / (|a| ^ m + 1) * (|a| ^ m * |t| ^ m) := h1
    _ ≤ ε / (|a| ^ m + 1) * ((|a| ^ m + 1) * |t| ^ m) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [pow_nonneg (abs_nonneg t) m]
    _ = ε * |t| ^ m := by field_simp

lemma IsO.zero_at {m : ℕ} (hm : 1 ≤ m) {w : ℝ → ℝ} (h : IsO m w) : w 0 = 0 := by
  obtain ⟨δ, hδ, hw⟩ := h 1 one_pos
  have := hw 0 (by simpa using hδ)
  rw [abs_zero, zero_pow (by omega), mul_zero] at this
  exact abs_nonpos_iff.1 this

/-- The dilation lemma: if `w = o(h^m)` and `w(2h) - c w(h) = o(h^p)` with `|c| ≤ 2^m` and
`m < p`, then `w = o(h^p)`. -/
lemma dil (m p : ℕ) (hm : 1 ≤ m) (hmp : m < p) (c : ℝ) (hc : |c| ≤ 2 ^ m) (w : ℝ → ℝ)
    (hw : IsO m w) (he : IsO p (fun t => w (2 * t) - c * w t)) : IsO p w := by
  intro ε hε
  obtain ⟨δ, hδ, he'⟩ := he ε hε
  refine ⟨δ, hδ, fun h hh => ?_⟩
  by_cases h0 : h = 0
  · subst h0; rw [hw.zero_at hm]; simp [zero_pow (show p ≠ 0 by omega)]
  have hpos : 0 < |h| := abs_pos.2 h0
  -- the iterated estimate
  have key : ∀ k : ℕ, |w h| ≤ |c| ^ k * |w (h / 2 ^ k)| + ε * |h| ^ p * (1 - (1 / 2) ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      set s := h / 2 ^ (k + 1) with hs
      have hs2 : 2 * s = h / 2 ^ k := by rw [hs, pow_succ]; field_simp
      have hsabs : |s| = |h| / 2 ^ (k + 1) := by
        rw [hs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (k + 1))]
      have hslt : |s| < δ := by
        rw [hsabs]
        calc |h| / 2 ^ (k + 1) ≤ |h| / 1 :=
              div_le_div_of_nonneg_left (abs_nonneg _) one_pos (one_le_pow₀ (by norm_num))
          _ < δ := by rw [div_one]; exact hh
      have h1 := he' s hslt
      simp only at h1
      rw [hs2] at h1
      have h2 : |w (h / 2 ^ k)| ≤ |c| * |w s| + ε * |s| ^ p := by
        have := abs_sub_abs_le_abs_sub (w (h / 2 ^ k)) (c * w s)
        rw [abs_mul] at this
        linarith
      have h3 : |c| ^ k * (ε * |s| ^ p) ≤ ε * |h| ^ p * (1 / 2) ^ (k + 1) := by
        rw [hsabs, div_pow]
        have hck : |c| ^ k ≤ (2 ^ m) ^ k := pow_le_pow_left₀ (abs_nonneg _) hc k
        have hpow : ((2 : ℝ) ^ m) ^ k * (2 : ℝ) ^ (k + 1) ≤ ((2 : ℝ) ^ (k + 1)) ^ p := by
          rw [← pow_mul, ← pow_mul, ← pow_add]
          apply pow_le_pow_right₀ (by norm_num)
          nlinarith
        have hq : 0 < ((2 : ℝ) ^ (k + 1)) ^ p := by positivity
        calc |c| ^ k * (ε * (|h| ^ p / ((2 : ℝ) ^ (k + 1)) ^ p))
            ≤ (2 ^ m) ^ k * (ε * (|h| ^ p / ((2 : ℝ) ^ (k + 1)) ^ p)) :=
              mul_le_mul_of_nonneg_right hck (by positivity)
          _ = ε * |h| ^ p * (((2 : ℝ) ^ m) ^ k * (2 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ (k + 1)) ^ p)
              * (1 / 2) ^ (k + 1) := by
              field_simp; rw [← mul_pow]; norm_num
          _ ≤ ε * |h| ^ p * 1 * (1 / 2) ^ (k + 1) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [div_le_one hq]; exact hpow
          _ = _ := by ring
      calc |w h| ≤ |c| ^ k * |w (h / 2 ^ k)| + ε * |h| ^ p * (1 - (1 / 2) ^ k) := ih
        _ ≤ |c| ^ k * (|c| * |w s| + ε * |s| ^ p) + ε * |h| ^ p * (1 - (1 / 2) ^ k) := by
            gcongr
        _ = |c| ^ (k + 1) * |w s| + |c| ^ k * (ε * |s| ^ p) +
            ε * |h| ^ p * (1 - (1 / 2) ^ k) := by ring
        _ ≤ |c| ^ (k + 1) * |w s| + ε * |h| ^ p * (1 / 2) ^ (k + 1) +
            ε * |h| ^ p * (1 - (1 / 2) ^ k) := by linarith
        _ = _ := by ring
  -- the first term tends to 0
  have hsmall : ∀ η > 0, |w h| ≤ η * |h| ^ m + ε * |h| ^ p := by
    intro η hη
    obtain ⟨δ1, hδ1, hw1⟩ := hw η hη
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < δ1 / |h| by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    have hk' : |h / 2 ^ k| < δ1 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k)]
      rw [div_pow, one_pow, lt_div_iff₀ hpos] at hk
      rw [div_lt_iff₀ (by positivity)]
      calc |h| = 1 / 2 ^ k * |h| * 2 ^ k := by field_simp
        _ < δ1 * 2 ^ k := by
          apply mul_lt_mul_of_pos_right _ (by positivity)
          linarith
    have h1 := hw1 _ hk'
    have h2 := key k
    have h3 : |c| ^ k * |w (h / 2 ^ k)| ≤ η * |h| ^ m := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k), div_pow] at h1
      have hck : |c| ^ k ≤ (2 ^ m) ^ k := pow_le_pow_left₀ (abs_nonneg _) hc k
      calc |c| ^ k * |w (h / 2 ^ k)| ≤ (2 ^ m) ^ k * (η * (|h| ^ m / ((2 : ℝ) ^ k) ^ m)) :=
            mul_le_mul hck h1 (abs_nonneg _) (by positivity)
        _ = η * |h| ^ m := by
            rw [← pow_mul, ← pow_mul, mul_comm m k]; field_simp
    have h4 : ε * |h| ^ p * (1 - (1 / 2) ^ k) ≤ ε * |h| ^ p := by
      have h5 : 0 ≤ ε * |h| ^ p * (1 / 2) ^ k :=
        mul_nonneg (mul_nonneg hε.le (pow_nonneg (abs_nonneg h) p)) (by positivity)
      have h6 : ε * |h| ^ p * (1 - (1 / 2) ^ k) = ε * |h| ^ p - ε * |h| ^ p * (1 / 2) ^ k := by
        ring
      linarith
    linarith
  -- conclude
  by_contra hlt
  push Not at hlt
  have hpm : 0 < |h| ^ m := pow_pos hpos m
  have := hsmall ((|w h| - ε * |h| ^ p) / (2 * |h| ^ m)) (by
    apply div_pos (by linarith) (by positivity))
  have h5 : (|w h| - ε * |h| ^ p) / (2 * |h| ^ m) * |h| ^ m = (|w h| - ε * |h| ^ p) / 2 := by
    field_simp
  rw [h5] at this
  linarith


open Filter Topology

lemma tend_isO {n : ℕ} (hn : n ≠ 0) {F : ℝ → ℝ} {L : ℝ} (hF0 : F 0 = 0)
    (h : Tendsto (fun t => F t / t ^ n) (𝓝[≠] 0) (𝓝 L)) : IsO n (fun t => F t - L * t ^ n) := by
  rw [Metric.tendsto_nhdsWithin_nhds] at h
  intro ε hε
  obtain ⟨δ, hδ, hh⟩ := h ε hε
  refine ⟨δ, hδ, fun t ht => ?_⟩
  by_cases t0 : t = 0
  · subst t0; simp [hF0, zero_pow hn]
  have h1 := hh (show t ∈ ({0} : Set ℝ)ᶜ from t0) (by simpa [Real.dist_eq] using ht)
  rw [Real.dist_eq] at h1
  have htn : t ^ n ≠ 0 := pow_ne_zero _ t0
  have : F t - L * t ^ n = t ^ n * (F t / t ^ n - L) := by field_simp
  show |F t - L * t ^ n| ≤ ε * |t| ^ n
  rw [this, abs_mul, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right h1.le (by positivity)

lemma pw {m p : ℕ} (hmp : m < p) (a : ℝ) : IsO m (fun h => a * h ^ p) := by
  intro ε hε
  refine ⟨min 1 (ε / (|a| + 1)), by positivity, fun h hh => ?_⟩
  have h1 : |h| < 1 := lt_of_lt_of_le hh (min_le_left _ _)
  have h2 : |h| < ε / (|a| + 1) := lt_of_lt_of_le hh (min_le_right _ _)
  rw [abs_mul, abs_pow]
  have e : |h| ^ p = |h| ^ m * |h| ^ (p - m) := by rw [← pow_add]; congr 1; omega
  have h3 : |h| ^ (p - m) ≤ |h| := by
    calc |h| ^ (p - m) = |h| ^ (p - m - 1) * |h| := by rw [← pow_succ]; congr 1; omega
      _ ≤ 1 * |h| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        exact pow_le_one₀ (abs_nonneg _) h1.le
      _ = |h| := one_mul _
  rw [e]
  have h4 : |a| * |h| ≤ ε := by
    rw [lt_div_iff₀ (by positivity)] at h2
    nlinarith [abs_nonneg a, abs_nonneg h]
  calc |a| * (|h| ^ m * |h| ^ (p - m)) = |h| ^ m * (|a| * |h| ^ (p - m)) := by ring
    _ ≤ |h| ^ m * (|a| * |h|) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    _ ≤ |h| ^ m * ε := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = ε * |h| ^ m := mul_comm _ _

lemma IsO.mono {m p : ℕ} (hmp : m ≤ p) {w : ℝ → ℝ} (h : IsO p w) : IsO m w := by
  intro ε hε
  obtain ⟨δ, hδ, hw⟩ := h ε hε
  refine ⟨min δ 1, by positivity, fun t ht => ?_⟩
  have h1 := hw t (lt_of_lt_of_le ht (min_le_left _ _))
  have h2 : |t| < 1 := lt_of_lt_of_le ht (min_le_right _ _)
  have : |t| ^ p ≤ |t| ^ m := pow_le_pow_of_le_one (abs_nonneg _) h2.le hmp
  nlinarith

/-- The witness of part (i). -/
noncomputable def A1 : GRData 3 where
  weights := ![-1, 3, -3, 1]
  nodes := ![-1, 0, 1, 2]
  weights_ne_zero := by intro k; fin_cases k <;> norm_num
  nodes_inj := by intro a b h; fin_cases a <;> fin_cases b <;> norm_num at h <;> rfl
  vandermonde := by intro j; fin_cases j <;> simp [Fin.sum_univ_four] <;> norm_num

/-- The witness of part (ii). -/
noncomputable def A2 : GRData 5 where
  weights := ![-5/2016, 1/48, -4/63, 4/63, -1/48, 5/2016]
  nodes := ![-8, -4, -1, 1, 4, 8]
  weights_ne_zero := by intro k; fin_cases k <;> norm_num
  nodes_inj := by intro a b h; fin_cases a <;> fin_cases b <;> norm_num at h <;> rfl
  vandermonde := by intro j; fin_cases j <;> simp [Fin.sum_univ_six] <;> norm_num

lemma A1_range : Set.range A1.nodes = {-1, 0, 1, 2} := by
  ext y; simp [A1, Fin.exists_fin_succ]; tauto

lemma A2_range : Set.range A2.nodes = {-8, -4, -1, 1, 4, 8} := by
  ext y; simp [A2, Fin.exists_fin_succ]; tauto

lemma A2_sym : IsSymmetricGRD A2 := by
  intro f x h
  rw [Fin.sum_univ_six, Fin.sum_univ_six]
  simp [A2]
  ring_nf


lemma A1_sum (f : ℝ → ℝ) (x h : ℝ) :
    (∑ k : Fin (3 + 1), A1.weights k * f (x + A1.nodes k * h)) =
      -f (x - h) + 3 * f x - 3 * f (x + h) + f (x + 2 * h) := by
  rw [Fin.sum_univ_four]; simp [A1]; ring_nf

lemma A1_mz : HasMZ A1 := by
  intro f x hP hG
  obtain ⟨c, hc0, hc⟩ : PeanoDiff 2 f x := hP
  obtain ⟨L, hL⟩ := hG
  set v : ℝ → ℝ := fun h => f (x + h) - (c 0 + c 1 * h + c 2 * h ^ 2 / 2) - L / 6 * h ^ 3
    with hv
  have hg : IsO 2 (fun h => f (x + h) - (c 0 + c 1 * h + c 2 * h ^ 2 / 2)) := by
    intro ε hε
    obtain ⟨δ, hδ, hb⟩ := hc ε hε
    refine ⟨δ, hδ, fun h hh => ?_⟩
    have := hb h hh
    simp [Fin.sum_univ_three, Nat.factorial] at this
    rw [sq_abs]; convert this using 3
  have hv2 : IsO 2 v := (hg.sub (pw (by norm_num : 2 < 3) (L / 6))).congr (fun t => rfl)
  have hF0 : (∑ k : Fin (3 + 1), A1.weights k * f (x + A1.nodes k * 0)) = 0 := by
    rw [A1_sum]; simp
  have hT := tend_isO (by norm_num) hF0 hL
  have hT' : IsO 3 (fun h => v (2 * h) - 3 * v h - v (-h)) := by
    refine hT.congr (fun t => ?_)
    simp only [A1_sum, hv]
    rw [← hc0]
    ring_nf
  have hE : IsO 3 (fun t => (fun s => (v s + v (-s)) / 2) (2 * t) - 4 * (fun s => (v s + v (-s)) / 2) t) :=
    ((hT'.add (hT'.comp_mul (-1))).const_mul (1 / 2)).congr (fun t => by ring_nf)
  have hO : IsO 3 (fun t => (fun s => (v s - v (-s)) / 2) (2 * t) - 2 * (fun s => (v s - v (-s)) / 2) t) :=
    ((hT'.sub (hT'.comp_mul (-1))).const_mul (1 / 2)).congr (fun t => by ring_nf)
  have he2 : IsO 2 (fun s => (v s + v (-s)) / 2) :=
    ((hv2.add (hv2.comp_mul (-1))).const_mul (1 / 2)).congr (fun t => by ring_nf)
  have ho2 : IsO 2 (fun s => (v s - v (-s)) / 2) :=
    ((hv2.sub (hv2.comp_mul (-1))).const_mul (1 / 2)).congr (fun t => by ring_nf)
  have he3 := dil 2 3 (by norm_num) (by norm_num) 4 (by norm_num) _ he2 hE
  have ho3 := dil 2 3 (by norm_num) (by norm_num) 2 (by norm_num) _ ho2 hO
  have hv3 : IsO 3 v := (he3.add ho3).congr (fun t => by ring)
  refine ⟨![c 0, c 1, c 2, L], by simp [hc0], fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hb⟩ := hv3 ε hε
  refine ⟨δ, hδ, fun h hh => ?_⟩
  have := hb h hh
  rw [Fin.sum_univ_four]
  simp [Nat.factorial]
  convert this using 2
  simp only [hv]
  ring


lemma A2_sum (f : ℝ → ℝ) (x h : ℝ) :
    (∑ k : Fin (5 + 1), A2.weights k * f (x + A2.nodes k * h)) =
      -5 / 2016 * f (x - 8 * h) + 1 / 48 * f (x - 4 * h) - 4 / 63 * f (x - h) +
        4 / 63 * f (x + h) - 1 / 48 * f (x + 4 * h) + 5 / 2016 * f (x + 8 * h) := by
  rw [Fin.sum_univ_six]; simp [A2]; ring_nf

lemma A2_mz : HasSymMZ A2 := by
  intro f x hP hG
  obtain ⟨c, -, hc⟩ : SymPeanoDiff 3 f x := hP
  obtain ⟨L, hL⟩ := hG
  set r : ℝ → ℝ := fun h => (f (x + h) - f (x - h)) / 2 -
    (c 0 + c 1 * h + c 2 * h ^ 2 / 2 + c 3 * h ^ 3 / 6) with hr
  have hr3 : IsO 3 r := by
    intro ε hε
    obtain ⟨δ, hδ, hb⟩ := hc ε hε
    refine ⟨δ, hδ, fun h hh => ?_⟩
    have := hb h hh
    simp [Fin.sum_univ_four, Nat.factorial] at this
    convert this using 3
    ring
  have hpe : IsO 3 (fun h => c 0 + c 2 * h ^ 2 / 2) :=
    ((hr3.add (hr3.comp_mul (-1))).const_mul (-1 / 2)).congr (fun t => by
      simp only [hr]; ring_nf)
  set v : ℝ → ℝ := fun h => (f (x + h) - f (x - h)) / 2 - c 1 * h - c 3 * h ^ 3 / 6 -
    L / 120 * h ^ 5 with hv
  have hv3 : IsO 3 v :=
    ((hr3.add hpe).sub (pw (by norm_num : 3 < 5) (L / 120))).congr (fun t => by
      simp only [hr, hv]; ring)
  have hF0 : (∑ k : Fin (5 + 1), A2.weights k * f (x + A2.nodes k * 0)) = 0 := by
    rw [A2_sum]; simp; ring
  have hT := (tend_isO (by norm_num) hF0 hL).const_mul (1008 / 5)
  have hT' : IsO 5 (fun t => v (8 * t) - 42 / 5 * v (4 * t) + 128 / 5 * v t) := by
    refine hT.congr (fun t => ?_)
    simp only [A2_sum, hv]
    ring_nf
  set yp : ℝ → ℝ := fun t => v (2 * t) + 8 / 5 * v t with hyp
  set y : ℝ → ℝ := fun t => yp (2 * t) - 8 * yp t with hy
  have hyp3 : IsO 3 yp := ((hv3.comp_mul 2).add (hv3.const_mul (8 / 5))).congr (fun t => rfl)
  have hy3 : IsO 3 y := ((hyp3.comp_mul 2).sub (hyp3.const_mul 8)).congr (fun t => rfl)
  have hy5 : IsO 5 y := dil 3 5 (by norm_num) (by norm_num) 2 (by norm_num) y hy3
    (hT'.congr (fun t => by simp only [hy, hyp]; ring_nf))
  have hyp5 : IsO 5 yp := dil 3 5 (by norm_num) (by norm_num) 8 (by norm_num) yp hyp3
    (hy5.congr (fun t => rfl))
  have hv5 : IsO 5 v := dil 3 5 (by norm_num) (by norm_num) (-8 / 5)
    (by rw [abs_le]; constructor <;> norm_num) v hv3
    (hyp5.congr (fun t => by simp only [hyp]; ring))
  refine ⟨![0, c 1, 0, c 3, 0, L], fun h => absurd h (by decide), fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hb⟩ := hv5 ε hε
  refine ⟨δ, hδ, fun h hh => ?_⟩
  have := hb h hh
  rw [Fin.sum_univ_six]
  simp [Nat.factorial]
  convert this using 2
  simp only [hv]
  ring


lemma geo_key {r q a b c : ℝ} (hr : r ≠ 0) (ea : r * a = 1) (eb : r * b = q)
    (ec : r * c = q ^ 2) (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqm1 : q ≠ -1) :
    b ^ 2 = c * a ∧ b ≠ a ∧ b ≠ -a ∧ b ≠ 0 := by
  subst eb
  have h2 : r * b ^ 2 - c = 0 := by
    have : r * (r * b ^ 2 - c) = 0 := by linear_combination (-1 : ℝ) * ec
    exact (mul_eq_zero.1 this).resolve_left hr
  refine ⟨by linear_combination (-b ^ 2) * ea + a * h2, ?_, ?_, ?_⟩
  · rintro rfl; exact hq1 ea
  · rintro rfl; apply hqm1; linear_combination (-1 : ℝ) * ea
  · rintro rfl; exact hq0 (mul_zero r)

lemma A1_not_scale : ¬ IsScaleOfGaussian A1 := by
  rintro ⟨r, hr, q, hq0, hq1, hqm1, hS⟩
  rw [A1_range] at hS
  rcases hS with hS | hS
  · have h1 : (1 : ℝ) ∈ (fun a => r * a) '' ({-1, 0, 1, 2} : Set ℝ) := by
      rw [hS]; right; exact ⟨0, Set.mem_univ _, by simp⟩
    have h2 : q ∈ (fun a => r * a) '' ({-1, 0, 1, 2} : Set ℝ) := by
      rw [hS]; right; exact ⟨1, Set.mem_univ _, by simp⟩
    have h3 : q ^ 2 ∈ (fun a => r * a) '' ({-1, 0, 1, 2} : Set ℝ) := by
      rw [hS]; right; exact ⟨2, Set.mem_univ _, by simp⟩
    obtain ⟨a, ha, ea⟩ := h1
    obtain ⟨b, hb, eb⟩ := h2
    obtain ⟨c, hc, ec⟩ := h3
    obtain ⟨key, hba, hbm, hb0⟩ := geo_key hr ea eb ec hq0 hq1 hqm1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl | rfl <;>
      first | (norm_num at key; done) | (norm_num at hba; done) | (norm_num at hbm; done) | (norm_num at hb0; done)
  · have h0 : (0 : ℝ) ∈ (fun a => r * a) '' ({-1, 0, 1, 2} : Set ℝ) := ⟨0, by simp, by simp⟩
    rw [hS] at h0
    obtain ⟨k, -, hk⟩ := h0
    exact hq0 (pow_eq_zero_iff'.1 hk).1

lemma A2_not_scale : ¬ IsScaleOfSymGaussian A2 := by
  rintro ⟨r, hr, q, hq0, hq1, hqm1, hS⟩
  dsimp only at hS
  rw [A2_range] at hS
  have h1 : (1 : ℝ) ∈ (fun a => r * a) '' ({-8, -4, -1, 1, 4, 8} : Set ℝ) := by
    rw [hS]; exact Or.inl (Or.inr ⟨⟨0, by norm_num⟩, Set.mem_univ _, by simp⟩)
  have h2 : q ∈ (fun a => r * a) '' ({-8, -4, -1, 1, 4, 8} : Set ℝ) := by
    rw [hS]; exact Or.inl (Or.inr ⟨⟨1, by norm_num⟩, Set.mem_univ _, by simp⟩)
  have h3 : q ^ 2 ∈ (fun a => r * a) '' ({-8, -4, -1, 1, 4, 8} : Set ℝ) := by
    rw [hS]; exact Or.inl (Or.inr ⟨⟨2, by norm_num⟩, Set.mem_univ _, by simp⟩)
  obtain ⟨a, ha, ea⟩ := h1
  obtain ⟨b, hb, eb⟩ := h2
  obtain ⟨c, hc, ec⟩ := h3
  obtain ⟨key, hba, hbm, hb0⟩ := geo_key hr ea eb ec hq0 hq1 hqm1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | (norm_num at key; done) | (norm_num at hba; done) | (norm_num at hbm; done)


lemma diverge (Q : ℝ → ℝ)
    (H : ∀ M δ : ℝ, 0 < δ → ∃ h, h ≠ 0 ∧ |h| < δ ∧ M < |Q h|) :
    ¬ ∃ L, Tendsto Q (𝓝[≠] 0) (𝓝 L) := by
  rintro ⟨L, hL⟩
  rw [Metric.tendsto_nhdsWithin_nhds] at hL
  obtain ⟨δ, hδ, hh⟩ := hL 1 one_pos
  obtain ⟨h, h0, hlt, hM⟩ := H (|L| + 1) δ hδ
  have h1 := hh (show h ∈ ({0} : Set ℝ)ᶜ from h0) (by simpa [Real.dist_eq] using hlt)
  rw [Real.dist_eq] at h1
  have := abs_sub_abs_le_abs_sub (Q h) L
  linarith

lemma A1_div (f : ℝ → ℝ) (hf0 : f 0 = 0) (hfe : ∀ t, f (-t) = f t)
    (hg : ∀ δ > 0, ∃ h, 0 < h ∧ h < δ ∧ f h = h ∧ |f (2 * h)| ≤ 2 * h) :
    ¬ GenRiemannDiff A1 f 0 := by
  apply diverge
  intro M δ hδ
  obtain ⟨h, hpos, hlt, hfh, hf2⟩ := hg (min δ (min 1 (1 / (|M| + 1)))) (by positivity)
  have hd : h < δ := lt_of_lt_of_le hlt (min_le_left _ _)
  have h1 : h < 1 := lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (min_le_left _ _))
  have hM : h < 1 / (|M| + 1) :=
    lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (min_le_right _ _))
  refine ⟨h, hpos.ne', by rwa [abs_of_pos hpos], ?_⟩
  rw [A1_sum]
  simp only [zero_sub, zero_add, hfe, hf0, hfh]
  have hnum : 2 * h ≤ |-h + 3 * 0 - 3 * h + f (2 * h)| := by
    have := abs_sub_abs_le_abs_sub (4 * h) (-(-h + 3 * 0 - 3 * h + f (2 * h)))
    rw [abs_neg] at this
    have e : 4 * h - -(-h + 3 * 0 - 3 * h + f (2 * h)) = f (2 * h) := by ring
    rw [e, abs_of_pos (by linarith : (0 : ℝ) < 4 * h)] at this
    linarith
  have h3 : 0 < h ^ 3 := by positivity
  rw [abs_div, abs_of_pos h3, lt_div_iff₀ h3]
  have hMh : (|M| + 1) * h < 1 := by rwa [lt_div_iff₀ (by positivity), mul_comm] at hM
  have hh2 : h ^ 2 < 1 := by nlinarith
  have : M * h ^ 3 ≤ |M| * h ^ 3 := mul_le_mul_of_nonneg_right (le_abs_self M) h3.le
  have : |M| * h ^ 3 < 2 * h := by
    have e : |M| * h ^ 3 = (|M| * h) * h ^ 2 := by ring
    have h4 : |M| * h < 1 := by nlinarith
    have h5 : (|M| * h) * h ^ 2 ≤ 1 * h ^ 2 :=
      mul_le_mul_of_nonneg_right h4.le (by positivity)
    nlinarith
  linarith

lemma B3_zero (B : GRData 3) (q : ℝ)
    (hS : ∀ k, B.nodes k = 0 ∨ ∃ i : ℕ, B.nodes k = q ^ i) (f : ℝ → ℝ) (hf0 : f 0 = 0)
    (hfq : ∀ t, f (q * t) = q * f t) : GenRiemannDiff B f 0 := by
  have hpow : ∀ (i : ℕ) t, f (q ^ i * t) = q ^ i * f t := by
    intro i; induction i with
    | zero => simp
    | succ i ih => intro t; rw [pow_succ, mul_comm (q ^ i) q, mul_assoc, hfq, ih]; ring
  have hnode : ∀ k h, f (B.nodes k * h) = B.nodes k * f h := by
    intro k h
    rcases hS k with e | ⟨i, e⟩ <;> rw [e]
    · simp [hf0]
    · exact hpow i h
  have hv := B.vandermonde 1
  simp only [Fin.val_one] at hv
  refine ⟨0, ?_⟩
  have e : (fun h : ℝ => (∑ k : Fin (3 + 1), B.weights k * f (0 + B.nodes k * h)) / h ^ 3) =
      fun _ => 0 := by
    funext h
    simp only [zero_add, hnode]
    have : (∑ k : Fin (3 + 1), B.weights k * (B.nodes k * f h)) =
        (∑ k : Fin (3 + 1), B.weights k * B.nodes k ^ 1) * f h := by
      rw [Finset.sum_mul]; congr 1; funext k; ring
    rw [this, hv]; simp
  rw [e]; exact tendsto_const_nhds

lemma good_neg (q : ℝ) (hq0 : q ≠ 0) (hq1 : |q| ≠ 1) :
    ∀ δ > 0, ∃ h, 0 < h ∧ h < δ ∧
      (fun t => |t| * Real.cos (Real.pi * Real.log |t| / Real.log |q|)) h = h ∧
      |(fun t => |t| * Real.cos (Real.pi * Real.log |t| / Real.log |q|)) (2 * h)| ≤ 2 * h := by
  intro δ hδ
  have hqa : 0 < |q| := abs_pos.2 hq0
  have hl : Real.log |q| ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hqa hq1
  obtain ⟨s, hs0, hs1, e, he⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∃ e : ℤ,
      Real.log s = e * (2 * Real.log |q|) := by
    rcases lt_or_gt_of_ne hq1 with h | h
    · refine ⟨|q| ^ 2, by positivity, pow_lt_one₀ hqa.le h (by norm_num), 1, ?_⟩
      rw [Real.log_pow]; push_cast; ring
    · refine ⟨(|q| ^ 2)⁻¹, by positivity, inv_lt_one_of_one_lt₀ (one_lt_pow₀ h (by norm_num)),
        -1, ?_⟩
      rw [Real.log_inv, Real.log_pow]; push_cast; ring
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ hs1
  have hpos : 0 < s ^ k := pow_pos hs0 k
  refine ⟨s ^ k, hpos, hk, ?_, ?_⟩
  · simp only
    rw [abs_of_pos hpos, Real.log_pow, he]
    have : Real.pi * (k * (e * (2 * Real.log |q|))) / Real.log |q| = ((k * e : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; field_simp
    rw [this, Real.cos_int_mul_two_pi, mul_one]
  · simp only
    rw [abs_mul, abs_abs, abs_of_pos (by positivity : (0:ℝ) < 2 * s ^ k)]
    have := Real.abs_cos_le_one (Real.pi * Real.log |2 * s ^ k| / Real.log |q|)
    rw [abs_of_pos (by positivity : (0:ℝ) < 2 * s ^ k)] at this
    nlinarith

lemma A1_not_equiv : ¬ IsEquivToGaussian A1 := by
  rintro ⟨B, ⟨q, hq0, hq1, hqm1, hS⟩, hE⟩
  have hnodes : ∀ k, B.nodes k = 0 ∨ ∃ i : ℕ, B.nodes k = q ^ i := by
    intro k
    have hk := Set.mem_range_self (f := B.nodes) k
    rcases hS with hS | hS <;> rw [hS] at hk
    · rcases hk with hk | ⟨i, -, hi⟩
      · exact Or.inl hk
      · exact Or.inr ⟨i, hi.symm⟩
    · obtain ⟨i, -, hi⟩ := hk
      exact Or.inr ⟨i, hi.symm⟩
  have hqa : |q| ≠ 1 := by
    intro h; rcases abs_eq (zero_le_one) |>.1 h with h | h
    · exact hq1 h
    · exact hqm1 h
  rcases lt_or_gt_of_ne hq0 with hneg | hpos
  · set f : ℝ → ℝ := fun t => |t| * Real.cos (Real.pi * Real.log |t| / Real.log |q|) with hf
    have hf0 : f 0 = 0 := by simp [hf]
    have hfe : ∀ t, f (-t) = f t := by intro t; simp [hf]
    have hfq : ∀ t, f (q * t) = q * f t := by
      intro t
      by_cases ht : t = 0
      · subst ht; simp [hf]
      have hl : Real.log |q| ≠ 0 :=
        Real.log_ne_zero_of_pos_of_ne_one (abs_pos.2 hq0) hqa
      simp only [hf]
      rw [abs_mul, Real.log_mul (abs_ne_zero.2 hq0) (abs_ne_zero.2 ht), abs_of_neg hneg]
      have : Real.pi * (Real.log (-q) + Real.log |t|) / Real.log (-q) =
          Real.pi * Real.log |t| / Real.log (-q) + Real.pi := by
        rw [← abs_of_neg hneg]; field_simp; ring
      rw [this, Real.cos_add_pi]; ring
    exact A1_div f hf0 hfe (good_neg q hq0 hqa) ((hE f 0).2 (B3_zero B q hnodes f hf0 hfq))
  · have hg : ∀ δ : ℝ, δ > 0 → ∃ h : ℝ, 0 < h ∧ h < δ ∧ |h| = h ∧ |(|2 * h|)| ≤ 2 * h := by
      intro δ hδ
      refine ⟨δ / 2, by positivity, by linarith, abs_of_pos (by positivity), ?_⟩
      rw [abs_abs, abs_of_pos (by positivity)]
    refine A1_div (fun t => |t|) (by simp) (fun t => abs_neg t) hg ((hE _ 0).2
      (B3_zero B q hnodes _ (by simp) (fun t => ?_)))
    rw [abs_mul, abs_of_pos hpos]


open Classical in
/-- The test function of part (ii): `fr (σ 2^m) = σ (-8/5)^m`, zero off `± 2^ℤ`. -/
noncomputable def fr (t : ℝ) : ℝ :=
  if h : ∃ m : ℤ, |t| = 2 ^ m then t * (-4 / 5 : ℝ) ^ h.choose else 0

lemma fr_val {t : ℝ} {m : ℤ} (h : |t| = 2 ^ m) : fr t = t * (-4 / 5) ^ m := by
  have hex : ∃ m : ℤ, |t| = 2 ^ m := ⟨m, h⟩
  rw [fr, dif_pos hex]
  have e : hex.choose = m :=
    zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) (hex.choose_spec.symm.trans h)
  rw [e]

lemma fr_zero {t : ℝ} (h : ¬ ∃ m : ℤ, |t| = 2 ^ m) : fr t = 0 := by rw [fr, dif_neg h]

lemma fr_neg (t : ℝ) : fr (-t) = - fr t := by
  by_cases h : ∃ m : ℤ, |t| = 2 ^ m
  · obtain ⟨m, hm⟩ := h
    rw [fr_val hm, fr_val (by rwa [abs_neg] : |-t| = 2 ^ m)]; ring
  · rw [fr_zero h, fr_zero (by simp only [abs_neg]; exact h)]; simp

lemma fr_two (t : ℝ) : fr (2 * t) = (-8 / 5) * fr t := by
  by_cases h : ∃ m : ℤ, |t| = 2 ^ m
  · obtain ⟨m, hm⟩ := h
    have h2 : |2 * t| = 2 ^ (m + 1) := by
      rw [abs_mul, hm, zpow_add_one₀ (by norm_num)]; norm_num; ring
    rw [fr_val h2, fr_val hm, zpow_add_one₀ (by norm_num)]; ring
  · have h2 : ¬ ∃ m : ℤ, |2 * t| = 2 ^ m := by
      rintro ⟨m, hm⟩; apply h; refine ⟨m - 1, ?_⟩
      rw [zpow_sub_one₀ (by norm_num), ← hm, abs_mul]; norm_num; ring
    rw [fr_zero h, fr_zero h2, mul_zero]

lemma fr_one : fr 1 = 1 := by rw [fr_val (m := 0) (by simp)]; simp

lemma fr_half (k : ℕ) (t : ℝ) : fr t = (-8 / 5) ^ k * fr ((1 / 2) ^ k * t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, show (1 / 2 : ℝ) ^ k * t = 2 * ((1 / 2) ^ (k + 1) * t) by rw [pow_succ]; ring, fr_two]
    ring

lemma A2_fr : GenRiemannDiff A2 fr 0 := by
  refine ⟨0, ?_⟩
  have e : (fun h : ℝ => (∑ k : Fin (5 + 1), A2.weights k * fr (0 + A2.nodes k * h)) / h ^ 5) =
      fun _ => 0 := by
    funext h
    rw [A2_sum]
    have h4 : fr (4 * h) = (-8 / 5) ^ 2 * fr h := by
      rw [show 4 * h = 2 * (2 * h) by ring, fr_two, fr_two]; ring
    have h8 : fr (8 * h) = (-8 / 5) ^ 3 * fr h := by
      rw [show 8 * h = 2 * (4 * h) by ring, fr_two, h4]; ring
    simp only [zero_sub, zero_add, fr_neg, h4, h8]
    ring
  rw [e]; exact tendsto_const_nhds

lemma interp (B : GRData 5) (q Y : ℝ) (hY : Y = q ^ 2) (hq0 : q ≠ 0) (hY1 : Y ≠ 1)
    (hS : ∀ k, ∃ i : ℕ, i < 3 ∧ (B.nodes k = q ^ i ∨ B.nodes k = -q ^ i))
    (F : ℝ → ℝ) (hF : ∀ t, F (-t) = -F t) :
    (∑ k : Fin (5 + 1), B.weights k * F (B.nodes k)) * ((Y ^ 2 - 1) * (Y ^ 2 - Y)) =
      120 * (Y * F 1 - (Y + 1) * (F q / q) + F (q ^ 2) / q ^ 2) := by
  obtain ⟨g0, hg0⟩ : ∃ g, g = F 1 := ⟨_, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g, g = F q / q := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g, g = F (q ^ 2) / q ^ 2 := ⟨_, rfl⟩
  rw [← hg0, ← hg1, ← hg2]
  have hY0 : Y ≠ 0 := by rw [hY]; exact pow_ne_zero 2 hq0
  have hYm : Y - 1 ≠ 0 := sub_ne_zero.2 hY1
  have hYp : Y + 1 ≠ 0 := by have : 0 ≤ Y := by rw [hY]; exact sq_nonneg q
                             linarith
  have d1 : Y ^ 2 - 1 ≠ 0 := by
    have : Y ^ 2 - 1 = (Y - 1) * (Y + 1) := by ring
    rw [this]; exact mul_ne_zero hYm hYp
  have d2 : Y ^ 2 - Y ≠ 0 := by
    have : Y ^ 2 - Y = Y * (Y - 1) := by ring
    rw [this]; exact mul_ne_zero hY0 hYm
  obtain ⟨a5, ha5⟩ : ∃ a, a = (Y * g0 - (Y + 1) * g1 + g2) / ((Y ^ 2 - 1) * (Y ^ 2 - Y)) :=
    ⟨_, rfl⟩
  obtain ⟨a3, ha3⟩ : ∃ a, a = -(Y ^ 2 * g0 - (Y ^ 2 + 1) * g1 + g2) / (Y * (Y - 1) ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨a1, ha1⟩ : ∃ a, a = (Y ^ 3 * g0 - Y * (Y + 1) * g1 + g2) / ((Y - 1) * (Y ^ 2 - 1)) :=
    ⟨_, rfl⟩
  have e0 : a1 + a3 + a5 = g0 := by rw [ha1, ha3, ha5]; field_simp; ring
  have e1 : a1 + a3 * Y + a5 * Y ^ 2 = g1 := by rw [ha1, ha3, ha5]; field_simp; ring
  have e2 : a1 + a3 * Y ^ 2 + a5 * Y ^ 4 = g2 := by rw [ha1, ha3, ha5]; field_simp; ring
  have pos : ∀ i : ℕ, i < 3 → F (q ^ i) = a1 * q ^ i + a3 * (q ^ i) ^ 3 + a5 * (q ^ i) ^ 5 := by
    intro i hi
    interval_cases i
    · simp only [pow_zero]; rw [← hg0, ← e0]; ring
    · have : F q = q * g1 := by rw [hg1]; field_simp
      simp only [pow_one]; rw [this, ← e1, hY]; ring
    · have : F (q ^ 2) = q ^ 2 * g2 := by rw [hg2]; field_simp
      rw [this, ← e2, hY]; ring
  have hp : ∀ k, F (B.nodes k) =
      a1 * B.nodes k + a3 * B.nodes k ^ 3 + a5 * B.nodes k ^ 5 := by
    intro k
    obtain ⟨i, hi, hk | hk⟩ := hS k <;> rw [hk]
    · exact pos i hi
    · rw [hF, pos i hi]; ring
  have m1 : (∑ k : Fin (5 + 1), B.weights k * B.nodes k ^ (1 : ℕ)) = 0 := by
    simpa using B.vandermonde ⟨1, by norm_num⟩
  have m3 : (∑ k : Fin (5 + 1), B.weights k * B.nodes k ^ (3 : ℕ)) = 0 := by
    simpa using B.vandermonde ⟨3, by norm_num⟩
  have m5 : (∑ k : Fin (5 + 1), B.weights k * B.nodes k ^ (5 : ℕ)) = 120 := by
    simpa [Nat.factorial] using B.vandermonde ⟨5, by norm_num⟩
  have hsum : (∑ k : Fin (5 + 1), B.weights k * F (B.nodes k)) =
      a1 * (∑ k : Fin (5 + 1), B.weights k * B.nodes k ^ (1 : ℕ)) +
      a3 * (∑ k : Fin (5 + 1), B.weights k * B.nodes k ^ (3 : ℕ)) +
      a5 * (∑ k : Fin (5 + 1), B.weights k * B.nodes k ^ (5 : ℕ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => by rw [hp]; ring)
  rw [hsum, m1, m3, m5, ha5]
  field_simp
  ring


lemma zpow_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) {j : ℤ}
    (h : a ^ j = b ^ j) : j = 0 := by
  have hb0 : b ^ j ≠ 0 := (zpow_pos hb j).ne'
  have : (a / b) ^ j = 1 := by rw [div_zpow, h, div_self hb0]
  refine (zpow_eq_one_iff_right₀ (div_pos ha hb).le ?_).1 this
  intro e; apply hab; field_simp at e; linarith

lemma abs_mu (j : ℤ) : |(-4 / 5 : ℝ) ^ j| = (4 / 5) ^ j := by
  rw [abs_zpow]; norm_num

lemma A2_not_equiv : ¬ IsEquivToSymGaussian A2 := by
  rintro ⟨B, ⟨q, hq0, hq1, hqm1, hS⟩, hE⟩
  dsimp only at hS
  have hnodes : ∀ k, ∃ i : ℕ, i < 3 ∧ (B.nodes k = q ^ i ∨ B.nodes k = -q ^ i) := by
    intro k
    have hk := Set.mem_range_self (f := B.nodes) k
    rw [hS] at hk
    rcases hk with (hk | ⟨i, -, hi⟩) | ⟨i, -, hi⟩
    · rw [if_neg (by decide)] at hk; simp at hk
    · exact ⟨i, by have := i.isLt; omega, Or.inl hi.symm⟩
    · exact ⟨i, by have := i.isLt; omega, Or.inr hi.symm⟩
  have hY1 : q ^ 2 ≠ 1 := by
    intro h
    have : (q - 1) * (q + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h | h
    · exact hq1 (by linarith)
    · exact hqm1 (by linarith)
  have hC := interp B q (q ^ 2) rfl hq0 hY1 hnodes fr fr_neg
  have hN : q ^ 2 * fr 1 - (q ^ 2 + 1) * (fr q / q) + fr (q ^ 2) / q ^ 2 ≠ 0 := by
    rw [fr_one]
    by_cases ha : ∃ j : ℤ, |q| = 2 ^ j
    · obtain ⟨j, hj⟩ := ha
      have hq2 : |q ^ 2| = 2 ^ (2 * j) := by
        rw [abs_pow, hj, two_mul, zpow_add₀ (by norm_num)]; ring
      have hj0 : j ≠ 0 := by
        rintro rfl
        rw [zpow_zero] at hj
        rcases abs_eq zero_le_one |>.1 hj with h | h
        · exact hq1 h
        · exact hqm1 h
      rw [fr_val hj, fr_val hq2, two_mul, zpow_add₀ (by norm_num)]
      have hqq : q ^ 2 = 2 ^ j * 2 ^ j := by rw [← hj, ← sq_abs]; ring
      have e : q ^ 2 * 1 - (q ^ 2 + 1) * (q * (-4 / 5) ^ j / q) +
          q ^ 2 * ((-4 / 5) ^ j * (-4 / 5) ^ j) / q ^ 2 =
          (q ^ 2 - (-4 / 5) ^ j) * (1 - (-4 / 5) ^ j) := by
        field_simp; ring
      rw [e]
      apply mul_ne_zero
      · intro h
        have h1 : (2 : ℝ) ^ j * 2 ^ j = (-4 / 5) ^ j := by rw [← hqq]; linarith
        have h2 : (4 : ℝ) ^ j = (4 / 5) ^ j := by
          rw [← abs_mu, ← h1, ← mul_zpow]; norm_num
        exact hj0 (zpow_ratio (by norm_num) (by norm_num) (by norm_num) h2)
      · intro h
        have h1 : (4 / 5 : ℝ) ^ j = 1 ^ j := by
          rw [← abs_mu, ← (by linarith : (1 : ℝ) = (-4 / 5) ^ j)]; simp
        exact hj0 (zpow_ratio (by norm_num) (by norm_num) (by norm_num) h1)
    · rw [fr_zero ha]
      by_cases hb : ∃ m : ℤ, |q ^ 2| = 2 ^ m
      · obtain ⟨m, hm⟩ := hb
        rw [fr_val hm]
        have hq2 : q ^ 2 = 2 ^ m := by rwa [abs_of_nonneg (sq_nonneg q)] at hm
        have hm0 : m ≠ 0 := by rintro rfl; rw [zpow_zero] at hq2; exact hY1 hq2
        rw [hq2]
        have h2m : (2 : ℝ) ^ m ≠ 0 := (zpow_pos (by norm_num) m).ne'
        have e : (2 : ℝ) ^ m * 1 - (2 ^ m + 1) * (0 / q) + 2 ^ m * (-4 / 5) ^ m / 2 ^ m =
            2 ^ m + (-4 / 5) ^ m := by field_simp; ring
        rw [e]
        intro h
        have h1 : (2 : ℝ) ^ m = (4 / 5) ^ m := by
          rw [← abs_mu, (by linarith : (-4 / 5 : ℝ) ^ m = -2 ^ m), abs_neg,
            abs_of_pos (zpow_pos (by norm_num) m)]
        exact hm0 (zpow_ratio (by norm_num) (by norm_num) (by norm_num) h1)
      · rw [fr_zero hb]
        simp [hq0]
  have hCne : (∑ k : Fin (5 + 1), B.weights k * fr (B.nodes k)) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hC
    exact hN (by linarith)
  have hBdiv : ¬ GenRiemannDiff B fr 0 := by
    apply diverge
    intro M δ hδ
    obtain ⟨C, hCdef⟩ : ∃ C, C = ∑ k : Fin (5 + 1), B.weights k * fr (B.nodes k) := ⟨_, rfl⟩
    rw [← hCdef] at hCne
    have hCa : 0 < |C| := abs_pos.2 hCne
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
      (show 0 < min δ (|C| / (|M| + 1)) by positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨(1 / 2) ^ k, by positivity, ?_, ?_⟩
    · rw [abs_of_pos (by positivity)]; exact lt_of_lt_of_le hk (min_le_left _ _)
    have hsum : (∑ j : Fin (5 + 1), B.weights j * fr (0 + B.nodes j * (1 / 2) ^ k)) =
        C / (-8 / 5) ^ k := by
      rw [eq_div_iff (pow_ne_zero _ (by norm_num)), hCdef, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [fr_half k (B.nodes j), zero_add, mul_comm (B.nodes j)]; ring
    rw [hsum]
    have hone : (-8 / 5 : ℝ) ^ k * ((1 / 2) ^ k) ^ 5 * (-20) ^ k = 1 := by
      rw [← pow_mul, mul_comm k 5, pow_mul, ← mul_pow, ← mul_pow]; norm_num
    have hne : (-8 / 5 : ℝ) ^ k * ((1 / 2) ^ k) ^ 5 ≠ 0 := by
      apply mul_ne_zero <;> apply pow_ne_zero <;> norm_num
    have e : C / (-8 / 5) ^ k / ((1 / 2) ^ k) ^ 5 = C * (-20) ^ k := by
      rw [div_div, div_eq_iff hne]; linear_combination (-C) * hone
    rw [e, abs_mul, abs_pow]
    norm_num
    have hlt : (1 / 2 : ℝ) ^ k < |C| / (|M| + 1) := lt_of_lt_of_le hk (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at hlt
    have h2k : (1 / 2 : ℝ) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
    have h2p : (0 : ℝ) < 2 ^ k := by positivity
    have h3 : |M| + 1 < |C| * 2 ^ k := by
      have h6 := mul_lt_mul_of_pos_right hlt h2p
      have h7 : (1 / 2 : ℝ) ^ k * (|M| + 1) * 2 ^ k = |M| + 1 := by
        linear_combination (|M| + 1) * h2k
      linarith
    have h4 : (2 : ℝ) ^ k ≤ 20 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have h5 : |C| * 2 ^ k ≤ |C| * 20 ^ k := mul_le_mul_of_nonneg_left h4 hCa.le
    have := le_abs_self M
    linarith
  exact hBdiv ((hE fr 0).1 A2_fr)

lemma sol : type_of% @OMA.S_arxiv_2211_09209_c2.main :=
  ⟨⟨A1, A1_range, A1_mz, A1_not_scale, A1_not_equiv⟩,
    ⟨A2, A2_range, A2_sym, A2_mz, A2_not_scale, A2_not_equiv⟩⟩

end OMA.P_arxiv_2211_09209_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_09209_c2.main := OMA.P_arxiv_2211_09209_c2.sol
