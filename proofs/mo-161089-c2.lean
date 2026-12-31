import OMAStatements.S_mo_161089_c2
import Mathlib

namespace OMA.P_mo_161089_c2

open OMA.S_mo_161089_c2 Matrix Filter Topology

/-- The system written out; `p q r s t u` are the entries a21 a31 a12 a32 a13 a23. -/
def Sys (p q r s t u x y z : ℝ) : Prop :=
  x * (y + z) = y * p + z * q ∧ y * (x + z) = x * r + z * s ∧ z * (x + y) = x * t + y * u

/-! ### Uniqueness of positive solutions -/

/-- For one equation: with ratios `a, b, c` of two positive solutions, `a` lies strictly between
`b / c` and `c / b`, or `b = c` and `a = 1`. -/
lemma key {p q x y z a b c : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hb : 0 < b) (hc : 0 < c) (h1 : x * (y + z) = y * p + z * q)
    (h2 : a * x * (b * y + c * z) = b * y * p + c * z * q) :
    0 ≤ (b - a * c) * (a * b - c) ∧ ((b - a * c) * (a * b - c) = 0 → b = c ∧ a = 1) := by
  have hN : 0 < y * p + z * q := by rw [← h1]; positivity
  have hpq : 0 < p ∨ 0 < q := by
    rcases hp.lt_or_eq with h | h
    · exact Or.inl h
    · rcases hq.lt_or_eq with h' | h'
      · exact Or.inr h'
      · rw [← h, ← h'] at hN
        simp at hN
  -- a = N / D with these N and D
  set N := (b * y * p + c * z * q) * (y + z) with hNd
  set D := (b * y + c * z) * (y * p + z * q) with hDd
  have hD : 0 < D := by positivity
  have hND : a * D = N := by
    rw [hNd, hDd, ← h1, ← h2]
    ring
  have e1 : (b - a * c) * D =
      (b - c) * (p * b * y ^ 2 + q * y * z * (b + c) + q * c * z ^ 2) := by
    have : (b - a * c) * D = b * D - c * (a * D) := by ring
    rw [this, hND, hNd, hDd]
    ring
  have e2 : (a * b - c) * D =
      (b - c) * (p * b * y ^ 2 + p * y * z * (b + c) + q * c * z ^ 2) := by
    have : (a * b - c) * D = b * (a * D) - c * D := by ring
    rw [this, hND, hNd, hDd]
    ring
  have k1 : 0 < p * b * y ^ 2 + q * y * z * (b + c) + q * c * z ^ 2 := by
    rcases hpq with h | h
    · have : 0 < p * b * y ^ 2 := by positivity
      have h3 : 0 ≤ q * y * z * (b + c) := by positivity
      have h4 : 0 ≤ q * c * z ^ 2 := by positivity
      linarith
    · have : 0 ≤ p * b * y ^ 2 := by positivity
      have h3 : 0 ≤ q * y * z * (b + c) := by positivity
      have h4 : 0 < q * c * z ^ 2 := by positivity
      linarith
  have k2 : 0 < p * b * y ^ 2 + p * y * z * (b + c) + q * c * z ^ 2 := by
    rcases hpq with h | h
    · have : 0 < p * b * y ^ 2 := by positivity
      have h3 : 0 ≤ p * y * z * (b + c) := by positivity
      have h4 : 0 ≤ q * c * z ^ 2 := by positivity
      linarith
    · have : 0 ≤ p * b * y ^ 2 := by positivity
      have h3 : 0 ≤ p * y * z * (b + c) := by positivity
      have h4 : 0 < q * c * z ^ 2 := by positivity
      linarith
  set K1 := p * b * y ^ 2 + q * y * z * (b + c) + q * c * z ^ 2
  set K2 := p * b * y ^ 2 + p * y * z * (b + c) + q * c * z ^ 2
  have e3 : (b - a * c) * (a * b - c) * D ^ 2 = (b - c) ^ 2 * (K1 * K2) := by
    calc (b - a * c) * (a * b - c) * D ^ 2 = ((b - a * c) * D) * ((a * b - c) * D) := by ring
      _ = _ := by rw [e1, e2]; ring
  constructor
  · have h5 : 0 ≤ (b - a * c) * (a * b - c) * D ^ 2 := by rw [e3]; positivity
    exact nonneg_of_mul_nonneg_left h5 (by positivity)
  · intro h0
    rw [h0, zero_mul] at e3
    have h6 : (b - c) ^ 2 = 0 := by
      rcases mul_eq_zero.mp e3.symm with h | h
      · exact h
      · exact absurd h (by positivity)
    have hbc : b = c := by
      have := pow_eq_zero_iff (two_ne_zero) |>.mp h6
      linarith
    refine ⟨hbc, ?_⟩
    subst hbc
    have h7 : (b - a * b) * D = 0 := by rw [e1]; ring
    have h8 : b - a * b = 0 := (mul_eq_zero.mp h7).resolve_right hD.ne'
    have h9 : b * (1 - a) = 0 := by linarith
    have := (mul_eq_zero.mp h9).resolve_left hb.ne'
    linarith

lemma unique_pos {p q r s t u x y z x' y' z' : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hx' : 0 < x')
    (hy' : 0 < y') (hz' : 0 < z') (h : Sys p q r s t u x y z) (h' : Sys p q r s t u x' y' z') :
    x = x' ∧ y = y' ∧ z = z' := by
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 < a ∧ x' = a * x := ⟨x' / x, by positivity, by field_simp⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b, 0 < b ∧ y' = b * y := ⟨y' / y, by positivity, by field_simp⟩
  obtain ⟨c, hc, rfl⟩ : ∃ c, 0 < c ∧ z' = c * z := ⟨z' / z, by positivity, by field_simp⟩
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  obtain ⟨m1, n1⟩ := key hp hq hx hy hz hb hc h1 h1'
  obtain ⟨m2, n2⟩ := key hr hs hy hx hz ha hc h2 h2'
  obtain ⟨m3, n3⟩ := key ht hu hz hx hy ha hb h3 h3'
  -- with A = b - ac, B = ab - c, C = a - bc: AB, CB and - CA are all non-negative
  have hprod : ((b - a * c) * (a * b - c)) * ((a - b * c) * (b * a - c)) *
      ((a - c * b) * (c * a - b)) = -(((b - a * c) * (a * b - c)) * (a - b * c)) ^ 2 := by ring
  have h0 : ((b - a * c) * (a * b - c)) * ((a - b * c) * (b * a - c)) *
      ((a - c * b) * (c * a - b)) = 0 := by
    apply le_antisymm
    · rw [hprod]
      exact neg_nonpos.mpr (sq_nonneg _)
    · exact mul_nonneg (mul_nonneg m1 m2) m3
  have hall : a = 1 ∧ b = 1 ∧ c = 1 := by
    rcases mul_eq_zero.mp h0 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · obtain ⟨rfl, rfl⟩ := n1 h
        have : (1 - b * b) * (b * 1 - b) = 0 := by ring
        obtain ⟨h5, h6⟩ := n2 this
        exact ⟨rfl, h6, h6⟩
      · obtain ⟨rfl, rfl⟩ := n2 h
        have : (1 - a * a) * (a * 1 - a) = 0 := by ring
        obtain ⟨h5, h6⟩ := n1 this
        exact ⟨h6, rfl, h6⟩
    · obtain ⟨rfl, rfl⟩ := n3 h
      have : (a - a * 1) * (a * a - 1) = 0 := by ring
      obtain ⟨h5, h6⟩ := n1 this
      exact ⟨h6, h6, rfl⟩
  obtain ⟨rfl, rfl, rfl⟩ := hall
  simp

/-! ### Existence for positive entries -/

lemma exists_pos {p q r s t u : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) :
    ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧ Sys p q r s t u x y z := by
  -- `v` is the ratio y / z; the ratio x / z is the positive root of a quadratic equation
  let β : ℝ → ℝ := fun v => u * v * (v + 1) - (p * v + q)
  let δ : ℝ → ℝ := fun v => β v ^ 2 + 4 * (t * (v + 1)) * (v * (p * v + q))
  let W : ℝ → ℝ := fun v => (-β v + √(δ v)) / (2 * (t * (v + 1)))
  have hδ : ∀ v, 0 < v → β v ^ 2 < δ v := by
    intro v hv
    have : 0 < 4 * (t * (v + 1)) * (v * (p * v + q)) := by positivity
    simp only [δ]
    linarith
  have hW : ∀ v, 0 < v → 0 < W v := by
    intro v hv
    have h1 : |β v| < √(δ v) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (hδ v hv)
    have h2 := (abs_lt.mp h1).2
    have : 0 < 2 * (t * (v + 1)) := by positivity
    exact div_pos (by linarith) this
  have hroot : ∀ v, 0 < v →
      t * (v + 1) * W v ^ 2 + β v * W v - v * (p * v + q) = 0 := by
    intro v hv
    have h1 : √(δ v) ^ 2 = δ v := Real.sq_sqrt ((sq_nonneg _).trans (hδ v hv).le)
    have h2 : (2 * (t * (v + 1))) ≠ 0 := by positivity
    have h3 : 2 * (t * (v + 1)) * W v = -β v + √(δ v) := by
      simp only [W]
      field_simp
    have h4 : (2 * (t * (v + 1)) * W v + β v) ^ 2 = δ v := by
      rw [h3]
      linear_combination h1
    have h5 : 4 * (t * (v + 1)) *
        (t * (v + 1) * W v ^ 2 + β v * W v - v * (p * v + q)) = 0 := by
      have : δ v = β v ^ 2 + 4 * (t * (v + 1)) * (v * (p * v + q)) := rfl
      rw [this] at h4
      linarith
    exact (mul_eq_zero.mp h5).resolve_left (by positivity)
  let H : ℝ → ℝ := fun v => v * ((t * W v + u * v) / (W v + v)) - (r * W v + s) / (W v + 1)
  -- the sign of `H` near 0 and near infinity
  set lo := min r s / (2 * max t u) with hlo
  set hi := 2 * max r s / min t u with hhi
  have hmax : 0 < max t u := lt_max_of_lt_left ht
  have hmin : 0 < min t u := lt_min ht hu
  have hlo0 : 0 < lo := by have : 0 < min r s := lt_min hr hs; positivity
  have hhi0 : 0 < hi := by have : 0 < max r s := lt_max_of_lt_left hr; positivity
  have avg_le : ∀ a b x y : ℝ, 0 < x → 0 < y → (a * x + b * y) / (x + y) ≤ max a b := by
    intro a b x y hx hy
    rw [div_le_iff₀ (by positivity), mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hx.le)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hy.le)
  have le_avg : ∀ a b x y : ℝ, 0 < x → 0 < y → min a b ≤ (a * x + b * y) / (x + y) := by
    intro a b x y hx hy
    rw [le_div_iff₀ (by positivity), mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hx.le)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hy.le)
  have hHlo : H lo ≤ 0 := by
    have h1 := avg_le t u (W lo) lo (hW _ hlo0) hlo0
    have h2 := le_avg r s (W lo) 1 (hW _ hlo0) one_pos
    rw [mul_one] at h2
    have h3 : lo * ((t * W lo + u * lo) / (W lo + lo)) ≤ lo * max t u :=
      mul_le_mul_of_nonneg_left h1 hlo0.le
    have h4 : lo * max t u = min r s / 2 := by rw [hlo]; field_simp
    have h5 : 0 < min r s := lt_min hr hs
    simp only [H]
    linarith
  have hHhi : 0 ≤ H hi := by
    have h1 := le_avg t u (W hi) hi (hW _ hhi0) hhi0
    have h2 := avg_le r s (W hi) 1 (hW _ hhi0) one_pos
    rw [mul_one] at h2
    have h3 : hi * min t u ≤ hi * ((t * W hi + u * hi) / (W hi + hi)) :=
      mul_le_mul_of_nonneg_left h1 hhi0.le
    have h4 : hi * min t u = 2 * max r s := by rw [hhi]; field_simp
    have h5 : 0 < max r s := lt_max_of_lt_left hr
    simp only [H]
    linarith
  have hWc : ContinuousOn W (Set.Ioi 0) := by
    simp only [W, δ, β]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun v hv => ?_
    have : (0 : ℝ) < v := hv
    positivity
  have hHc : ContinuousOn H (Set.Ioi 0) := by
    simp only [H]
    refine ContinuousOn.sub (continuousOn_id.mul (ContinuousOn.div ?_ ?_ fun v hv => ?_))
      (ContinuousOn.div ?_ ?_ fun v hv => ?_)
    · exact (continuousOn_const.mul hWc).add (continuousOn_const.mul continuousOn_id)
    · exact hWc.add continuousOn_id
    · have h1 : (0 : ℝ) < v := hv
      have := hW v h1
      positivity
    · exact (continuousOn_const.mul hWc).add continuousOn_const
    · exact hWc.add continuousOn_const
    · have h1 : (0 : ℝ) < v := hv
      have := hW v h1
      positivity
  obtain ⟨v, hv, hv0⟩ : ∃ v, 0 < v ∧ H v = 0 := by
    have hsub : Set.uIcc lo hi ⊆ Set.Ioi 0 := by
      intro v hv
      exact lt_of_lt_of_le (lt_min hlo0 hhi0) hv.1
    have := intermediate_value_uIcc (hHc.mono hsub)
    obtain ⟨v, hv, h⟩ := this (show (0 : ℝ) ∈ Set.uIcc (H lo) (H hi) from
      Set.mem_uIcc.mpr (Or.inl ⟨hHlo, hHhi⟩))
    exact ⟨v, hsub hv, h⟩
  have hw := hW v hv
  have hr0 := hroot v hv
  simp only [H] at hv0
  simp only [β] at hr0
  set w := W v
  have hwv : 0 < w + v := by positivity
  set z := (t * w + u * v) / (w + v) with hz
  have hz0 : 0 < z := by positivity
  have hz1 : z * (w + v) = t * w + u * v := by rw [hz]; field_simp
  have hv1 : v * z * (w + 1) = r * w + s := by
    have : v * z = (r * w + s) / (w + 1) := by linarith
    rw [this]
    field_simp
  refine ⟨w * z, v * z, z, by positivity, by positivity, hz0, ?_, ?_, ?_⟩
  · -- the quadratic equation
    have h1 : (w * z * (v + 1) - (v * p + q)) * (w + v) = 0 := by
      have : (w * z * (v + 1) - (v * p + q)) * (w + v) =
          w * (v + 1) * (z * (w + v)) - (v * p + q) * (w + v) := by ring
      rw [this, hz1]
      linarith
    have h2 := (mul_eq_zero.mp h1).resolve_right hwv.ne'
    linear_combination z * h2
  · linear_combination z * hv1
  · linear_combination z * hz1

/-! ### Existence when no row is zero -/

/-- A lower bound for the sum of a solution. -/
lemma sum_lower {p q r s t u x y z m : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : Sys p q r s t u x y z) (h1 : m ≤ r + t) (h2 : m ≤ p + u) (h3 : m ≤ q + s)
    (hpos : 0 < x + y + z) : 3 * m ≤ 2 * (x + y + z) := by
  obtain ⟨e1, e2, e3⟩ := h
  have h4 : m * (x + y + z) ≤ 2 * (x * y + y * z + z * x) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hx, mul_le_mul_of_nonneg_left h2 hy,
      mul_le_mul_of_nonneg_left h3 hz]
  have h5 : 3 * (x * y + y * z + z * x) ≤ (x + y + z) ^ 2 := by
    nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
  by_contra hlt
  push Not at hlt
  nlinarith

lemma upper {p q x y z M : ℝ} (hy : 0 < y) (hz : 0 < z) (h : x * (y + z) = y * p + z * q)
    (hp : p ≤ M) (hq : q ≤ M) : x ≤ M := by
  have h1 : x * (y + z) ≤ M * (y + z) := by
    rw [h]
    nlinarith
  exact le_of_mul_le_mul_right h1 (by positivity)

lemma exists_sol {p q r s t u : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (h1 : 0 < r + t) (h2 : 0 < p + u) (h3 : 0 < q + s) :
    ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 < x + y + z ∧ Sys p q r s t u x y z := by
  set M := p + q + r + s + t + u + 1 with hM
  set m := min (r + t) (min (p + u) (q + s)) with hm
  have hm0 : 0 < m := lt_min h1 (lt_min h2 h3)
  have hm1 : m ≤ r + t := min_le_left _ _
  have hm2 : m ≤ p + u := (min_le_right _ _).trans (min_le_left _ _)
  have hm3 : m ≤ q + s := (min_le_right _ _).trans (min_le_right _ _)
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have he0 : ∀ n, 0 < e n := fun n => by simp only [e]; positivity
  have he1 : ∀ n, e n ≤ 1 := fun n => by
    simp only [e]
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hsol : ∀ n, ∃ v : ℝ × ℝ × ℝ, v ∈ Set.Icc (0 : ℝ) M ×ˢ Set.Icc (0 : ℝ) M ×ˢ Set.Icc (0 : ℝ) M ∧
      3 * m ≤ 2 * (v.1 + v.2.1 + v.2.2) ∧
      Sys (p + e n) (q + e n) (r + e n) (s + e n) (t + e n) (u + e n) v.1 v.2.1 v.2.2 := by
    intro n
    have h0 := he0 n
    have h10 := he1 n
    obtain ⟨x, y, z, hx, hy, hz, h⟩ := exists_pos (p := p + e n) (q := q + e n) (r := r + e n)
      (s := s + e n) (t := t + e n) (u := u + e n) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    have hb1 := upper (M := M) hy hz h.1 (by linarith) (by linarith)
    have hb2 := upper (M := M) hx hz h.2.1 (by linarith) (by linarith)
    have hb3 := upper (M := M) hx hy h.2.2 (by linarith) (by linarith)
    exact ⟨(x, y, z), ⟨⟨hx.le, hb1⟩, ⟨hy.le, hb2⟩, ⟨hz.le, hb3⟩⟩,
      sum_lower hx.le hy.le hz.le h (by linarith) (by linarith) (by linarith) (by positivity), h⟩
  choose v hv1 hv2 hv3 using hsol
  obtain ⟨w, hw, φ, hφ, hlim⟩ :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).tendsto_subseq hv1
  have he : Tendsto (fun n => e (φ n)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have hx : Tendsto (fun n => (v (φ n)).1) atTop (𝓝 w.1) := (continuous_fst.tendsto _).comp hlim
  have hy : Tendsto (fun n => (v (φ n)).2.1) atTop (𝓝 w.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have hz : Tendsto (fun n => (v (φ n)).2.2) atTop (𝓝 w.2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hlim
  have hc : ∀ c : ℝ, Tendsto (fun n => c + e (φ n)) atTop (𝓝 c) := fun c => by
    simpa using he.const_add c
  refine ⟨w.1, w.2.1, w.2.2, hw.1.1, hw.2.1.1, hw.2.2.1, ?_, ?_, ?_, ?_⟩
  · have h4 : 3 * m ≤ 2 * (w.1 + w.2.1 + w.2.2) :=
      ge_of_tendsto (((hx.add hy).add hz).const_mul 2) (Eventually.of_forall fun n => hv2 (φ n))
    linarith
  · exact tendsto_nhds_unique (hx.mul (hy.add hz))
      (((hy.mul (hc p)).add (hz.mul (hc q))).congr fun n => ((hv3 (φ n)).1).symm)
  · exact tendsto_nhds_unique (hy.mul (hx.add hz))
      (((hx.mul (hc r)).add (hz.mul (hc s))).congr fun n => ((hv3 (φ n)).2.1).symm)
  · exact tendsto_nhds_unique (hz.mul (hx.add hy))
      (((hx.mul (hc t)).add (hy.mul (hc u))).congr fun n => ((hv3 (φ n)).2.2).symm)

/-! ### Solutions with a zero entry -/

/-- If no row is zero and `x = 0` in a non-trivial solution, the first column is zero and the
solution is `(0, s, u)`. -/
lemma zero_first {p q r s t u y z : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hyz : 0 < y + z) (h2 : 0 < p + u) (h3 : 0 < q + s) (h : Sys p q r s t u 0 y z) :
    p = 0 ∧ q = 0 ∧ y = s ∧ z = u ∧ 0 < y ∧ 0 < z := by
  obtain ⟨e1, e2, e3⟩ := h
  simp only [zero_mul, zero_add] at e1 e2 e3
  have hyp : y * p = 0 := by nlinarith [mul_nonneg hy hp, mul_nonneg hz hq]
  have hzq : z * q = 0 := by nlinarith [mul_nonneg hy hp, mul_nonneg hz hq]
  have hy0 : 0 < y := by
    rcases hy.lt_or_eq with h | h
    · exact h
    · -- y = 0 gives z s = 0 and z q = 0 with z > 0
      rw [← h] at e2 hyz
      have hz0 : z ≠ 0 := by intro h'; simp [h'] at hyz
      have h4 : s = 0 := (mul_eq_zero.mp (by linarith : z * s = 0)).resolve_left hz0
      have h5 : q = 0 := (mul_eq_zero.mp hzq).resolve_left hz0
      linarith
  have hz0 : 0 < z := by
    rcases hz.lt_or_eq with h | h
    · exact h
    · rw [← h] at e3
      have h4 : u = 0 := (mul_eq_zero.mp (by linarith : y * u = 0)).resolve_left hy0.ne'
      have h5 : p = 0 := (mul_eq_zero.mp hyp).resolve_left hy0.ne'
      linarith
  refine ⟨(mul_eq_zero.mp hyp).resolve_left hy0.ne', (mul_eq_zero.mp hzq).resolve_left hz0.ne',
    ?_, ?_, hy0, hz0⟩
  · exact mul_left_cancel₀ hz0.ne' (by linarith)
  · exact mul_left_cancel₀ hy0.ne' (by linarith)

/-- Relabelling: exchange of the first two indices. -/
lemma Sys.swap12 {p q r s t u x y z : ℝ} (h : Sys p q r s t u x y z) :
    Sys r s p q u t y x z := ⟨h.2.1, h.1, by have := h.2.2; linarith⟩

/-- Relabelling: exchange of the first and the last index. -/
lemma Sys.swap13 {p q r s t u x y z : ℝ} (h : Sys p q r s t u x y z) :
    Sys u t s r q p z y x := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by linarith, by linarith, by linarith⟩

/-- A column can only be zero if the matching entry of the solution is zero. -/
lemma col_zero {p q x y z : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x * (y + z) = y * p + z * q) : 0 < p + q := by
  have h1 : 0 < y * p + z * q := by rw [← h]; positivity
  rcases hp.lt_or_eq with h2 | h2
  · linarith
  · rcases hq.lt_or_eq with h3 | h3
    · linarith
    · rw [← h2, ← h3] at h1
      simp at h1

/-- The shape of all non-trivial solutions if no row is zero. -/
lemma shape {p q r s t u x y z : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (h1 : 0 < r + t) (h2 : 0 < p + u) (h3 : 0 < q + s)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hpos : 0 < x + y + z) (h : Sys p q r s t u x y z) :
    (0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < p + q ∧ 0 < r + s ∧ 0 < t + u) ∨
    (p + q = 0 ∧ 0 < r + s ∧ 0 < t + u ∧ x = 0 ∧ y = s ∧ z = u) ∨
    (r + s = 0 ∧ 0 < p + q ∧ 0 < t + u ∧ y = 0 ∧ x = q ∧ z = t) ∨
    (t + u = 0 ∧ 0 < p + q ∧ 0 < r + s ∧ z = 0 ∧ y = r ∧ x = p) := by
  rcases hx.lt_or_eq with hx0 | hx0
  · rcases hy.lt_or_eq with hy0 | hy0
    · rcases hz.lt_or_eq with hz0 | hz0
      · exact Or.inl ⟨hx0, hy0, hz0, col_zero hp hq hx0 hy0 hz0 h.1,
          col_zero hr hs hy0 hx0 hz0 h.2.1, col_zero ht hu hz0 hx0 hy0 h.2.2⟩
      · subst hz0
        obtain ⟨a, b, c, d, e, f⟩ := zero_first hu ht hy hx (by linarith) (by linarith)
          (by linarith) h.swap13
        exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith, by linarith, rfl, c, d⟩))
    · subst hy0
      obtain ⟨a, b, c, d, e, f⟩ := zero_first hr hs hx hz (by linarith) (by linarith)
        (by linarith) h.swap12
      exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith, rfl, c, d⟩))
  · subst hx0
    obtain ⟨a, b, c, d, e, f⟩ := zero_first hp hq hy hz (by linarith) (by linarith)
      (by linarith) h
    exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith, rfl, c, d⟩)

/-! ### Translation to matrices -/

lemma sol_iff (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : ∀ i, A i i = 0) (π : Fin 3 → ℝ) :
    IsSolution A π ↔ (0 ≤ π 0 ∧ 0 ≤ π 1 ∧ 0 ≤ π 2) ∧ 0 < π 0 + π 1 + π 2 ∧
      Sys (A 1 0) (A 2 0) (A 0 1) (A 2 1) (A 0 2) (A 1 2) (π 0) (π 1) (π 2) := by
  have e : (∀ i, π i * (π ᵥ* B) i = (π ᵥ* A) i) ↔
      Sys (A 1 0) (A 2 0) (A 0 1) (A 2 1) (A 0 2) (A 1 2) (π 0) (π 1) (π 2) := by
    simp [Sys, Fin.forall_fin_succ, vecMul, dotProduct, Fin.sum_univ_three, B, hA, -mul_eq_zero]
  have hn : (∀ i, 0 ≤ π i) ↔ 0 ≤ π 0 ∧ 0 ≤ π 1 ∧ 0 ≤ π 2 := by
    simp [Fin.forall_fin_succ]
  unfold IsSolution
  rw [e, hn]
  refine and_congr_right fun h => and_congr_left fun _ => ?_
  obtain ⟨h0, h1, h2⟩ := h
  constructor
  · intro hne
    by_contra hle
    refine hne (funext fun i => ?_)
    fin_cases i <;> simp <;> linarith
  · rintro hpos rfl
    simp at hpos

end OMA.P_mo_161089_c2

open OMA.S_mo_161089_c2 OMA.P_mo_161089_c2 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_161089_c2.main := by
  intro A hA hnn
  have a10 := hnn 1 0
  have a20 := hnn 2 0
  have a01 := hnn 0 1
  have a21 := hnn 2 1
  have a02 := hnn 0 2
  have a12 := hnn 1 2
  have ne_iff : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ((a ≠ 0 ∨ b ≠ 0) ↔ 0 < a + b) := by
    intro a b ha hb
    constructor
    · rintro (h | h)
      · have := lt_of_le_of_ne ha (Ne.symm h)
        linarith
      · have := lt_of_le_of_ne hb (Ne.symm h)
        linarith
    · intro h
      by_contra hc
      push Not at hc
      linarith [hc.1, hc.2]
  have hrows : (∀ i, ∃ j, A i j ≠ 0) ↔
      0 < A 0 1 + A 0 2 ∧ 0 < A 1 0 + A 1 2 ∧ 0 < A 2 0 + A 2 1 := by
    rw [← ne_iff _ _ a01 a02, ← ne_iff _ _ a10 a12, ← ne_iff _ _ a20 a21]
    simp [Fin.forall_fin_succ, Fin.exists_fin_succ, hA]
  have hcols : (∀ j, ∃ i, A i j ≠ 0) ↔
      0 < A 1 0 + A 2 0 ∧ 0 < A 0 1 + A 2 1 ∧ 0 < A 0 2 + A 1 2 := by
    rw [← ne_iff _ _ a10 a20, ← ne_iff _ _ a01 a21, ← ne_iff _ _ a02 a12]
    simp [Fin.forall_fin_succ, Fin.exists_fin_succ, hA]
  have ext3 : ∀ π ρ : Fin 3 → ℝ, π 0 = ρ 0 → π 1 = ρ 1 → π 2 = ρ 2 → π = ρ := by
    intro π ρ h0 h1 h2
    funext i
    fin_cases i <;> assumption
  have huniq : ∀ π ρ : Fin 3 → ℝ, IsSolution A π → IsSolution A ρ → (∀ i, 0 < π i) →
      (∀ i, 0 < ρ i) → π = ρ := by
    intro π ρ hπ hρ h1 h2
    obtain ⟨e0, e1, e2⟩ := unique_pos a10 a20 a01 a21 a02 a12 (h1 0) (h1 1) (h1 2) (h2 0) (h2 1)
      (h2 2) ((sol_iff A hA π).mp hπ).2.2 ((sol_iff A hA ρ).mp hρ).2.2
    exact ext3 π ρ e0 e1 e2
  have hshape := fun (hr : 0 < A 0 1 + A 0 2 ∧ 0 < A 1 0 + A 1 2 ∧ 0 < A 2 0 + A 2 1)
      (π : Fin 3 → ℝ) (hπ : IsSolution A π) =>
    have h := (sol_iff A hA π).mp hπ
    shape a10 a20 a01 a21 a02 a12 hr.1 hr.2.1 hr.2.2 h.1.1 h.1.2.1 h.1.2.2 h.2.1 h.2.2
  refine ⟨?_, huniq, ?_⟩
  · constructor
    · -- a zero row gives a ray of solutions
      rintro ⟨π, hπ, hun⟩ i
      by_contra hrow
      push Not at hrow
      have hray : ∀ c : ℝ, 0 < c → IsSolution A (Pi.single i c) := by
        intro c hc
        refine ⟨fun j => ?_, fun h => ?_, fun j => ?_⟩
        · by_cases hj : j = i
          · subst hj; simp [hc.le]
          · simp [hj]
        · have := congrFun h i
          simp [hc.ne'] at this
        · rw [single_vecMul, single_vecMul]
          by_cases hj : j = i
          · subst hj
            have : B j j = 0 := by fin_cases j <;> simp [B]
            simp [this, hA]
          · simp [hj, hrow j]
      have h1 := hun _ (hray 1 one_pos)
      have h2 := hun _ (hray 2 two_pos)
      have h3 := congrFun (h1.trans h2.symm) i
      simp at h3
    · intro hr
      rw [hrows] at hr
      obtain ⟨x, y, z, hx, hy, hz, hpos, h⟩ :=
        exists_sol a10 a20 a01 a21 a02 a12 hr.1 hr.2.1 hr.2.2
      have hsol : IsSolution A ![x, y, z] :=
        (sol_iff A hA _).mpr ⟨⟨hx, hy, hz⟩, hpos, h⟩
      refine ⟨_, hsol, fun ρ hρ => ?_⟩
      have s1 := hshape hr _ hsol
      have s2 := hshape hr ρ hρ
      rcases s2 with ⟨p0, p1, p2, c0, c1, c2⟩ | ⟨c0, c1, c2, e0, e1, e2⟩ |
          ⟨c0, c1, c2, e0, e1, e2⟩ | ⟨c0, c1, c2, e0, e1, e2⟩ <;>
        rcases s1 with ⟨p0', p1', p2', d0, d1, d2⟩ | ⟨d0, d1, d2, f0, f1, f2⟩ |
          ⟨d0, d1, d2, f0, f1, f2⟩ | ⟨d0, d1, d2, f0, f1, f2⟩ <;>
        first
        | (exfalso; linarith)
        | (refine huniq _ _ hρ hsol ?_ ?_ <;> intro i <;> fin_cases i <;> assumption)
        | (refine ext3 _ _ ?_ ?_ ?_ <;> linarith)
  · intro hr π hπ
    rw [hrows] at hr
    rw [hcols]
    rcases hshape hr π hπ with ⟨p0, p1, p2, c0, c1, c2⟩ | ⟨c0, c1, c2, e0, e1, e2⟩ |
        ⟨c0, c1, c2, e0, e1, e2⟩ | ⟨c0, c1, c2, e0, e1, e2⟩
    · refine ⟨fun _ => ⟨c0, c1, c2⟩, fun _ i => ?_⟩
      fin_cases i <;> assumption
    · exact ⟨fun h => absurd (h 0) (by rw [e0]; exact lt_irrefl _), fun h => absurd h.1 (by linarith)⟩
    · exact ⟨fun h => absurd (h 1) (by rw [e0]; exact lt_irrefl _), fun h => absurd h.2.1 (by linarith)⟩
    · exact ⟨fun h => absurd (h 2) (by rw [e0]; exact lt_irrefl _), fun h => absurd h.2.2 (by linarith)⟩
