import OMAReductions.R_g_dmn_metric_regularity_R1_H2_R1_H2_R1

-- Source: https://github.com/EHRobinson/open-math-agents/blob/e5b2ccd87e2e67c5aa8fa388a895f62acc4641a7/proofs/g-dmn-metric-regularity.R1.H2.R1.H1.lean
-- Credit: @EHRobinson, PR #404222, for the shifted patch construction,
-- the isolated-zero argument and the interface with the parent definitions.
-- Adaptation by @iKzN with OpenAI Codex. The hypothesis on the original
-- zero fibre gives isolation after the shift, in arbitrary dimension.
-- The dimension-specific parts of the source are omitted.

noncomputable section
namespace DMN

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Obj (n : ℕ) := E n → WithTop ℝ
abbrev Rel (n : ℕ) := E n → E n → Prop

variable {n : ℕ}

def Heights (f : Obj n) (F : Rel n) (x : E n) : Prop :=
  ∃ ρ δ : ℝ, 0 < ρ ∧ 0 < δ ∧ ∀ (p q v : E n) (b c : ℝ),
    dist p x < ρ → dist q x < ρ → ‖v‖ < δ →
    f p = ↑b → f q = ↑c → F p v → F q v →
    b - inner ℝ v p = c - inner ℝ v q

def Supports (f : Obj n) (F : Rel n) (x : E n) : Prop :=
  ∃ d r : ℝ, 0 < d ∧ 0 < r ∧ ∀ (p q v : E n) (b c : ℝ),
    dist p x < d → dist q x < d → ‖v‖ < d →
    f p = ↑b → f q = ↑c → F p v →
    b + inner ℝ v (q - p) - r / 2 * dist q p ^ 2 ≤ c

def Moves (F : Rel n) (x : E n) : Prop :=
  ∃ μ k : ℝ, 0 < μ ∧ 0 < k ∧ ∀ (p w : E n),
    dist p x < μ → ‖w‖ < μ → ∀ t : ℝ, (∃ v, F p v ∧ dist w v < t) →
    ∃ q, F q w ∧ dist p q < k * t

structure Problem where
  Subgrad : ∀ {n : ℕ}, Obj n → Rel n
  ProxRegular : ∀ {n : ℕ}, Obj n → E n → ℝ → Prop
  SubdiffContinuous : ∀ {n : ℕ}, Obj n → E n → ℝ → Prop
  MetricRegular : ∀ {n : ℕ}, Rel n → E n → Prop
  finite : ∀ {n : ℕ} {f : Obj n} {p v}, Subgrad f p v → ∃ b : ℝ, f p = ↑b
  supports : ∀ {n : ℕ} {f : Obj n} {x a},
    ProxRegular f x a → SubdiffContinuous f x a → Supports f (Subgrad f) x
  moves : ∀ {n : ℕ} {F : Rel n} {x}, MetricRegular F x → Moves F x

structure Node (n : ℕ) where
  z : E n
  v : E n
  h : ℝ

def origin (x : E n) : Node n := ⟨x, 0, 0⟩

def score (y : E n) (P : Node n) := P.h + inner ℝ P.v (y - P.z)

def shift (t a : ℝ) (p v : E n) (b : ℝ) : Node n :=
  ⟨p + t • v, v, b - a + t / 2 * ‖v‖ ^ 2⟩

def box (f : Obj n) (F : Rel n) (x : E n) (a d t : ℝ) : Set (Node n) :=
  {P | ∃ (p v : E n) (b : ℝ), dist p x < d ∧ ‖v‖ < d ∧
    f p = ↑b ∧ F p v ∧ P = shift t a p v b}

structure Bounds (S : Set (Node n)) (L B m : ℝ) : Prop where
  growth : ∀ P ∈ S, m * ‖P.v‖ ^ 2 ≤ P.h
  lip : ∀ P ∈ S, ∀ Q ∈ S, dist P.v Q.v ≤ L * dist P.z Q.z
  test : ∀ P ∈ S, ∀ Q ∈ S, P.h ≤ score P.z Q + B * dist P.z Q.z ^ 2

def Lift (S : Set (Node n)) (x : E n) (R K : ℝ) : Prop :=
  ∀ P ∈ S, dist P.z x ≤ R → ∀ w : E n, dist w P.v ≤ R →
    ∃ Q ∈ S, Q.v = w ∧ dist Q.z P.z ≤ K * dist w P.v

structure Patch (n : ℕ) where
  S : Set (Node n)
  x : E n
  R : ℝ
  K : ℝ
  L : ℝ
  B : ℝ
  m : ℝ
  radius : 0 < R
  cost : 0 < K
  slope : 0 < L
  loss : 0 < B
  gain : 0 < m
  base : origin x ∈ S
  bounds : Bounds S L B m
  lift : Lift S x R K

def Isolated (C : Patch n) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ P ∈ C.S, dist P.z C.x ≤ r → P.v = 0 → P.z = C.x

structure Core (C : Patch n) where
  U : Set (Node n)
  r : ℝ
  s : ℝ
  hr : 0 < r
  hs : 0 < s
  region : ∀ P, P ∈ U ↔ P ∈ C.S ∧ dist P.z C.x ≤ r ∧ ‖P.v‖ ≤ s
  inv : ∀ P ∈ U, dist P.z C.x ≤ C.K * ‖P.v‖
  move : ∀ P ∈ U, ∀ w : E n, ‖w‖ ≤ s →
    ∃ Q ∈ U, Q.v = w ∧ dist Q.z P.z ≤ C.K * dist w P.v

def Wins (C : Patch n) : Prop :=
  ∃ e : ℝ, 0 < e ∧ ∀ P ∈ C.S, ∀ Q ∈ C.S,
    dist P.z C.x ≤ e → dist Q.z C.x ≤ e → score Q.z P ≤ Q.h

def rate (x : E n) (P : Node n) := score x P / ‖P.v‖ ^ 2

end DMN
end

noncomputable section
namespace DMN

variable {n : ℕ}

private theorem paDistSq (p q v w : E n) {t : ℝ} (ht : 0 < t) :
    dist (p + t • v) (q + t • w) ^ 2 =
      ‖p - q‖ ^ 2 + 2 * t * (inner ℝ v (p - q) - inner ℝ w (p - q)) +
        (t * ‖v - w‖) ^ 2 := by
  rw [dist_eq_norm, add_sub_add_comm, ← smul_sub, norm_add_sq_real,
    real_inner_smul_right, real_inner_comm (v - w) (p - q), inner_sub_left,
    norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_assoc]

private theorem paScoreGap (p q v w : E n) (a b c t : ℝ) :
    (shift t a p v b).h - score (p + t • v) (shift t a q w c) =
      b - c - inner ℝ w (p - q) + t / 2 * ‖v - w‖ ^ 2 := by
  simp only [score, shift]
  rw [add_sub_add_comm p (t • v) q (t • w), ← smul_sub, inner_add_right,
    real_inner_smul_right, inner_sub_right w v w, real_inner_self_eq_norm_sq,
    norm_sub_sq_real, real_inner_comm v w]
  ring

private theorem paPair (p q v w : E n) (a b c : ℝ) {r t : ℝ}
    (ht : 0 < t) (htr : t * (2 * r) = 1)
    (hp : b + inner ℝ v (q - p) - r / 2 * dist q p ^ 2 ≤ c)
    (hq : c + inner ℝ w (p - q) - r / 2 * dist p q ^ 2 ≤ b) :
    dist v w ≤ 1 / t * dist (p + t • v) (q + t • w) ∧
    (shift t a p v b).h ≤ score (p + t • v) (shift t a q w c) +
      1 / (2 * t) * dist (p + t • v) (q + t • w) ^ 2 := by
  rw [← neg_sub p q, inner_neg_right, dist_comm q p, dist_eq_norm] at hp
  rw [dist_eq_norm] at hq
  have hs := paDistSq p q v w ht
  have hr := congrArg (fun u : ℝ => u * ‖p - q‖ ^ 2) htr
  have hp' := mul_le_mul_of_nonneg_left hp ht.le
  constructor
  · rw [one_div_mul_eq_div, le_div_iff₀ ht, mul_comm, dist_eq_norm v w]
    apply le_of_sq_le_sq _ dist_nonneg
    linarith only [hs, hr, hp', mul_le_mul_of_nonneg_left hq ht.le]
  · rw [← sub_le_iff_le_add', paScoreGap, one_div_mul_eq_div,
      le_div_iff₀ (by positivity : 0 < 2 * t)]
    linarith only [hs, hr, hp', sq_nonneg ‖p - q‖]

theorem shiftedBounds {f : Obj n} {F : Rel n} {x : E n} {a : ℝ}
    (ha : f x = ↑a) (hx : IsLocalMin f x) (hs : Supports f F x) :
    ∃ d t L B m : ℝ, 0 < d ∧ 0 < t ∧ 0 < L ∧ 0 < B ∧ 0 < m ∧
      Bounds (box f F x a d t) L B m := by
  obtain ⟨d₀, r, hd₀, hr, supp⟩ := hs
  obtain ⟨d₁, hd₁, hmin⟩ :=
    (Metric.mem_nhds_iff (x := x) (s := {p | f x ≤ f p})).mp hx
  let d := min d₀ d₁
  let t := 1 / (2 * r)
  have ht : 0 < t := by dsimp [t]; positivity
  have htr : t * (2 * r) = 1 := one_div_mul_cancel (by positivity)
  have hd : d ≤ d₀ := min_le_left _ _
  have pair : ∀ P ∈ box f F x a d t, ∀ Q ∈ box f F x a d t,
      dist P.v Q.v ≤ 1 / t * dist P.z Q.z ∧
      P.h ≤ score P.z Q + 1 / (2 * t) * dist P.z Q.z ^ 2 := by
    rintro _ ⟨p, v, b, hp, hv, hb, hpv, rfl⟩ _ ⟨q, w, c, hq, hw, hc, hqw, rfl⟩
    exact paPair p q v w a b c ht htr
      (supp p q v b c (hp.trans_le hd) (hq.trans_le hd) (hv.trans_le hd) hb hc hpv)
      (supp q p w c b (hq.trans_le hd) (hp.trans_le hd) (hw.trans_le hd) hc hb hqw)
  refine ⟨d, t, 1 / t, 1 / (2 * t), t / 2, lt_min hd₀ hd₁, ht,
    by positivity, by positivity, by positivity, ?_, ?_, ?_⟩
  · rintro _ ⟨p, v, b, hp, _, hb, _, rfl⟩
    have hab : f x ≤ f p := hmin (Metric.mem_ball.mpr (hp.trans_le (min_le_right _ _)))
    rw [ha, hb, WithTop.coe_le_coe] at hab
    exact le_add_of_nonneg_left (sub_nonneg.mpr hab)
  · exact fun P hP Q hQ => (pair P hP Q hQ).1
  · exact fun P hP Q hQ => (pair P hP Q hQ).2

end DMN
end

noncomputable section
namespace DMN

variable {n : ℕ}

private theorem paOffset (p v : E n) {t : ℝ} (ht : 0 < t) :
    dist (p + t • v) p = t * ‖v‖ := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]

private theorem paRadius {d μ t L k : ℝ} (hd : 0 < d) (hμ : 0 < μ)
    (ht : 0 < t) (hL : 0 < L) (hk : 0 < k) :
    ∃ R : ℝ, 0 < R ∧ (1 + t * L + 2 * k) * R < min d μ ∧
      (1 + L) * R < min d μ := by
  let A := 2 + t * L + 2 * k + L
  have ha : 0 < A := by dsimp [A]; positivity
  let R := min d μ / A
  have hR : 0 < R := div_pos (lt_min hd hμ) ha
  have he : R * (2 + t * L + 2 * k + L) = min d μ := div_mul_cancel₀ _ ha.ne'
  refine ⟨R, hR, ?_, ?_⟩
  · linarith only [he, hR, mul_pos hL hR]
  · linarith only [he, hR, mul_pos (mul_pos ht hL) hR, mul_pos hk hR]

theorem shiftedLift {f : Obj n} {F : Rel n} {x : E n} {a d t L B m : ℝ}
    (fin : ∀ {p v}, F p v → ∃ b : ℝ, f p = ↑b) (hm : Moves F x)
    (hd : 0 < d) (ht : 0 < t) (hL : 0 < L) (h0 : origin x ∈ box f F x a d t)
    (h : Bounds (box f F x a d t) L B m) :
    ∃ R K : ℝ, 0 < R ∧ 0 < K ∧ Lift (box f F x a d t) x R K := by
  obtain ⟨μ, k, hμ, hk, move⟩ := hm
  obtain ⟨R, hR, hpos, hvec⟩ := paRadius hd hμ ht hL hk
  refine ⟨R, 2 * k + t, hR, by positivity, ?_⟩
  intro P hP hz w hw
  by_cases heq : w = P.v
  · exact ⟨P, hP, heq.symm, by simp [heq]⟩
  have hv := h.lip P hP (origin x) h0
  obtain ⟨p, v, b, _, _, _, hpv, rfl⟩ := hP
  change dist (p + t • v) x ≤ R at hz
  change dist v 0 ≤ L * dist (p + t • v) x at hv
  rw [dist_zero_right] at hv
  change dist w v ≤ R at hw
  have hΔ : 0 < dist w v := dist_pos.mpr heq
  have hvR := hv.trans (mul_le_mul_of_nonneg_left hz hL.le)
  have hw' : ‖w‖ < min d μ :=
    (norm_le_norm_add_const_of_dist_le hw).trans_lt (by linarith only [hvec, hvR])
  have hp : dist p x + 2 * k * R < min d μ := by
    have tri := dist_triangle_left p x (p + t • v)
    rw [paOffset p v ht] at tri
    linarith only [tri, hz, mul_le_mul_of_nonneg_left hvR ht.le, hpos]
  have hpm : dist p x < μ :=
    (lt_of_le_of_lt (le_add_of_nonneg_right (by positivity : 0 ≤ 2 * k * R)) hp).trans_le
      (min_le_right _ _)
  obtain ⟨q, hqw, hpq⟩ := move p w hpm (hw'.trans_le (min_le_right _ _))
    (2 * dist w v) ⟨v, hpv, by linarith only [hΔ]⟩
  have hq : dist q x < d := by
    apply lt_of_lt_of_le _ (min_le_left d μ)
    linarith only [hp, hpq, dist_triangle_left q x p, mul_le_mul_of_nonneg_left hw hk.le]
  obtain ⟨c, hc⟩ := fin hqw
  refine ⟨shift t a q w c, ⟨q, w, c, hq, hw'.trans_le (min_le_left _ _), hc, hqw, rfl⟩,
    rfl, ?_⟩
  change dist (q + t • w) (p + t • v) ≤ (2 * k + t) * dist w v
  rw [dist_eq_norm, add_sub_add_comm, ← smul_sub]
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, ← dist_eq_norm, ← dist_eq_norm,
    dist_comm q p]
  linarith only [hpq]

theorem unshift {f : Obj n} {F : Rel n} {x : E n} {a d t : ℝ}
    (hd : 0 < d) (ht : 0 < t) (C : Patch n)
    (hs : C.S = box f F x a d t) (hx : C.x = x) (hw : Wins C) :
    Heights f F x := by
  obtain ⟨e, he, win⟩ := hw
  rw [hs, hx] at win
  refine ⟨min d (e / 2), min d (e / (2 * t)), by positivity, by positivity, ?_⟩
  intro p q v b c hp hq hv hb hc hpv hqv
  obtain ⟨hpd, hpe⟩ := lt_min_iff.mp hp
  obtain ⟨hqd, hqe⟩ := lt_min_iff.mp hq
  obtain ⟨hvd, hve⟩ := lt_min_iff.mp hv
  have near : ∀ u : E n, dist u x < e / 2 → dist (u + t • v) x ≤ e := by
    intro u hu
    apply (dist_triangle _ u _).trans
    rw [paOffset u v ht]
    linarith only [hu, (lt_div_iff₀ (by positivity : 0 < 2 * t)).mp hve]
  have hP : shift t a p v b ∈ box f F x a d t := ⟨p, v, b, hpd, hvd, hb, hpv, rfl⟩
  have hQ : shift t a q v c ∈ box f F x a d t := ⟨q, v, c, hqd, hvd, hc, hqv, rfl⟩
  have left := win _ hP _ hQ (near p hpe) (near q hqe)
  have right := win _ hQ _ hP (near q hqe) (near p hpe)
  simp only [score, shift, add_sub_add_right_eq_sub, inner_sub_right] at left right
  linarith only [left, right]

end DMN
end

noncomputable section
namespace DMN

variable {n : ℕ}

-- Compare the proposed new rate with the lower estimate in units of the old squared norm.
private theorem pc_rate_estimate {m A t b : ℝ} (hm : 0 < m) (ht : 0 < t)
    (hu : 0 < 1 - t) (ha : t * A ≤ m / 4) (hb : -(m / 4) ≤ b) :
    (b + t * m / 2) * (1 - t) ^ 2 ≤ (1 - t) * b + t * m - A * t ^ 2 := by
  have hb' : -(m / 4) ≤ (1 - t) * b := by
    linarith only [mul_le_mul_of_nonneg_left hb hu.le, mul_pos ht hm]
  have hs : (1 - t) ^ 2 ≤ 1 := pow_le_one₀ hu.le (sub_le_self 1 ht.le)
  linarith only [mul_le_mul_of_nonneg_left hb' ht.le,
    mul_le_mul_of_nonneg_left ha ht.le, mul_le_mul_of_nonneg_left hs (mul_pos ht hm).le]

theorem inward {C : Patch n} (D : Core C)
    (lo : ∀ P Q : Node n, P ∈ C.S → Q ∈ C.S → ∀ y : E n,
      dist Q.z P.z ≤ C.K * dist Q.v P.v →
      score y P + inner ℝ (Q.v - P.v) (y - P.z) -
        C.B * (C.K * dist Q.v P.v) ^ 2 ≤ score y Q) :
    ∃ c : ℝ, 0 < c ∧ ∀ P ∈ D.U, P.v ≠ 0 → -(C.m / 4) ≤ rate C.x P →
      ∃ Q ∈ D.U, Q.v ≠ 0 ∧ rate C.x P + c ≤ rate C.x Q := by
  let A := C.B * C.K ^ 2
  have hA : 0 < A := mul_pos C.loss (pow_pos C.cost 2)
  let t := min (1 / 2 : ℝ) (C.m / 4 / A)
  have ht : 0 < t := lt_min (half_pos one_pos) (div_pos (div_pos C.gain (by norm_num)) hA)
  have hu : 0 < 1 - t := sub_pos.mpr ((min_le_left _ _).trans_lt (half_lt_self one_pos))
  have ha : t * A ≤ C.m / 4 := (le_div_iff₀ hA).mp (min_le_right _ _)
  refine ⟨t * C.m / 2, half_pos (mul_pos ht C.gain), ?_⟩
  intro P hp hv hb
  obtain ⟨hpS, _, hpv⟩ := (D.region P).mp hp
  have hnorm : ‖(1 - t) • P.v‖ = (1 - t) * ‖P.v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hu]
  have hw : ‖(1 - t) • P.v‖ ≤ D.s := by
    rw [hnorm]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 ht.le)).trans hpv
  obtain ⟨Q, hq, hqv, hd⟩ := D.move P hp _ hw
  have hnq : ‖Q.v‖ = (1 - t) * ‖P.v‖ := by rw [hqv, hnorm]
  have hnp := norm_pos_iff.mpr hv
  have hpos : 0 < ‖Q.v‖ := hnq.symm ▸ mul_pos hu hnp
  refine ⟨Q, hq, norm_pos_iff.mp hpos, (le_div_iff₀ (pow_pos hpos 2)).mpr ?_⟩
  have hdiff : Q.v - P.v = (-t) • P.v := by
    rw [hqv, sub_smul, one_smul, sub_right_comm, sub_self, zero_sub, neg_smul]
  have hdist : dist Q.v P.v = t * ‖P.v‖ := by
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht]
  rw [← hqv] at hd
  have hl := lo P Q hpS ((D.region Q).mp hq).1 C.x hd
  rw [hdist, hdiff, real_inner_smul_left] at hl
  have he : rate C.x P * ‖P.v‖ ^ 2 = score C.x P := div_mul_cancel₀ _ (pow_pos hnp 2).ne'
  have hr := pc_rate_estimate C.gain ht hu ha hb
  calc
    _ = (rate C.x P + t * C.m / 2) * (1 - t) ^ 2 * ‖P.v‖ ^ 2 := by
      rw [hnq, mul_pow, mul_assoc]
    _ ≤ ((1 - t) * rate C.x P + t * C.m - A * t ^ 2) * ‖P.v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hr (sq_nonneg _)
    _ = (1 - t) * score C.x P + t * (C.m * ‖P.v‖ ^ 2) -
        C.B * (C.K * (t * ‖P.v‖)) ^ 2 := by
      rw [sub_mul, add_mul, mul_assoc (1 - t), he]
      dsimp only [A]
      ring
    _ ≤ _ := by
      have hg := mul_le_mul_of_nonneg_left (C.bounds.growth P hpS) ht.le
      unfold score at hl ⊢
      linarith only [hl, hg]

end DMN
end

noncomputable section
namespace DMN

variable {n : ℕ}

theorem makeCore (C : Patch n) (hi : Isolated C) : Nonempty (Core C) := by
  obtain ⟨ρ, hρ, iso⟩ := hi
  let r := min C.R (ρ / 2)
  let s := min (C.R / 2) (r / (3 * C.K))
  have hr : 0 < r := lt_min C.radius (half_pos hρ)
  have hk : 0 < 3 * C.K := mul_pos (by norm_num) C.cost
  have hs : 0 < s := lt_min (half_pos C.radius) (div_pos hr hk)
  have hrR : r ≤ C.R := min_le_left _ _
  have hrρ : r ≤ ρ / 2 := min_le_right _ _
  have hsR : s ≤ C.R / 2 := min_le_left _ _
  have hks : s * (3 * C.K) ≤ r := (le_div_iff₀ hk).mp (min_le_right _ _)
  let U := {P : Node n | P ∈ C.S ∧ dist P.z C.x ≤ r ∧ ‖P.v‖ ≤ s}
  -- The lift to zero only has to stay inside the isolation radius.
  have inv : ∀ P ∈ U, dist P.z C.x ≤ C.K * ‖P.v‖ := by
    rintro P ⟨hp, hpz, hpv⟩
    have hzero : dist (0 : E n) P.v ≤ C.R := by
      rw [dist_zero_left]
      linarith only [hpv, hsR, hs]
    obtain ⟨Q, hq, hv, hd⟩ := C.lift P hp (hpz.trans hrR) 0 hzero
    rw [dist_zero_left] at hd
    have hqz : dist Q.z C.x ≤ ρ := by
      apply (dist_triangle Q.z P.z C.x).trans
      linarith only [hd, hpz, mul_le_mul_of_nonneg_left hpv C.cost.le, hks, hrρ, hr]
    rw [iso Q hq hqz hv, dist_comm] at hd
    exact hd
  refine ⟨⟨U, r, s, hr, hs, fun _ => Iff.rfl, inv, ?_⟩⟩
  intro P hP w hw
  have hz := inv P hP
  obtain ⟨hp, hpz, hpv⟩ := hP
  have hwv : dist w P.v ≤ s + s := by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add hw hpv)
  obtain ⟨Q, hq, hv, hd⟩ := C.lift P hp (hpz.trans hrR) w
    (by linarith only [hwv, hsR])
  refine ⟨Q, ⟨hq, ?_, hv.symm ▸ hw⟩, hv, hd⟩
  apply (dist_triangle Q.z P.z C.x).trans
  linarith only [hd, hz, mul_le_mul_of_nonneg_left hwv C.cost.le,
    mul_le_mul_of_nonneg_left hpv C.cost.le, hks]

theorem scoreUpper (C : Patch n) (P Q : Node n) (hp : P ∈ C.S) (hq : Q ∈ C.S) :
    score Q.z P ≤ Q.h + (C.B + C.L) * dist P.z Q.z ^ 2 := by
  have test := C.bounds.test P hp Q hq
  have cross : inner ℝ (Q.v - P.v) (P.z - Q.z) ≤ C.L * dist P.z Q.z * dist P.z Q.z := by
    apply (real_inner_le_norm _ _).trans
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm Q.v]
    exact mul_le_mul_of_nonneg_right (C.bounds.lip P hp Q hq) dist_nonneg
  simp only [score, inner_sub_left, inner_sub_right] at test cross ⊢
  linarith only [test, cross]

theorem scoreLower (C : Patch n) (P Q : Node n) (hp : P ∈ C.S) (hq : Q ∈ C.S)
    (y : E n) (hd : dist Q.z P.z ≤ C.K * dist Q.v P.v) :
    score y P + inner ℝ (Q.v - P.v) (y - P.z) -
      C.B * (C.K * dist Q.v P.v) ^ 2 ≤ score y Q := by
  have test := C.bounds.test P hp Q hq
  rw [dist_comm P.z] at test
  have cost := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hd 2) C.loss.le
  simp only [score, inner_sub_left, inner_sub_right] at test ⊢
  linarith only [test, cost]

end DMN
end
noncomputable section
namespace DMN

variable {n : ℕ}

private theorem peSmallSlope {C : Patch n} (D : Core C) {e : ℝ}
    (he : e ≤ C.m * D.s / 8) (y : E n) (hy : dist y C.x ≤ e) (P : Node n)
    (hneg : score C.x P ≤ -(C.m / 4) * ‖P.v‖ ^ 2)
    (hpos : 0 < score y P) : ‖P.v‖ ≤ D.s / 2 := by
  have changeScore : score y P = score C.x P + inner ℝ P.v (y - C.x) := by
    simp only [score, inner_sub_right]
    ring
  rw [dist_eq_norm] at hy
  have hlin := (real_inner_le_norm P.v (y - C.x)).trans
    (mul_le_mul_of_nonneg_left hy (norm_nonneg P.v))
  have hmul : 0 < (e - C.m / 4 * ‖P.v‖) * ‖P.v‖ := by
    linarith only [changeScore, hlin, hneg, hpos]
  have hsmall := pos_of_mul_pos_left hmul (norm_nonneg P.v)
  apply le_of_mul_le_mul_left _ C.gain
  linarith only [he, hsmall]

theorem improve {C : Patch n} (D : Core C)
    (neg : ∀ P ∈ D.U, score C.x P ≤ -(C.m / 4) * ‖P.v‖ ^ 2)
    (lo : ∀ P Q : Node n, P ∈ C.S → Q ∈ C.S → ∀ y : E n,
      dist Q.z P.z ≤ C.K * dist Q.v P.v →
      score y P + inner ℝ (Q.v - P.v) (y - P.z) -
        C.B * (C.K * dist Q.v P.v) ^ 2 ≤ score y Q) :
    ∃ e c : ℝ, 0 < e ∧ 0 < c ∧
      (∀ P ∈ C.S, dist P.z C.x ≤ e → P ∈ D.U) ∧
      ∀ y : E n, dist y C.x ≤ e → ∀ P ∈ D.U, 0 < score y P →
        ∃ Q ∈ D.U, score y P + c * dist P.z y ^ 2 ≤ score y Q := by
  let e := min D.r (min (D.s / C.L) (C.m * D.s / 8))
  have he : 0 < e := lt_min D.hr (lt_min (div_pos D.hs C.slope)
    (div_pos (mul_pos C.gain D.hs) (by norm_num)))
  have hB := mul_pos (mul_pos two_pos C.loss) (pow_pos C.cost 2)
  have hr := mul_pos two_pos (add_pos D.hr he)
  let t := min (1 / (2 * C.B * C.K ^ 2)) (D.s / (2 * (D.r + e)))
  have ht : 0 < t := lt_min (div_pos one_pos hB) (div_pos D.hs hr)
  refine ⟨e, t / 2, he, half_pos ht, ?_, ?_⟩
  · intro P hp hz
    apply (D.region P).mpr
    refine ⟨hp, hz.trans (min_le_left _ _), ?_⟩
    have lip := C.bounds.lip P hp (origin C.x) C.base
    change dist P.v 0 ≤ C.L * dist P.z C.x at lip
    rw [dist_zero_right] at lip
    exact lip.trans ((le_div_iff₀' C.slope).mp
      (hz.trans ((min_le_right _ _).trans (min_le_left _ _))))
  · intro y hy P hp hpos
    obtain ⟨hps, hpz, _⟩ := (D.region P).mp hp
    have hv := peSmallSlope D (e := e) ((min_le_right _ _).trans (min_le_right _ _))
      y hy P (neg P hp) hpos
    have hyz : ‖y - P.z‖ = dist P.z y := by rw [dist_comm, dist_eq_norm]
    have hnorm : ‖t • (y - P.z)‖ = t * dist P.z y := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, hyz]
    have hw : ‖P.v + t • (y - P.z)‖ ≤ D.s := by
      apply (norm_add_le _ _).trans
      rw [hnorm]
      have hdist := (dist_triangle_right P.z y C.x).trans (add_le_add hpz hy)
      have hstep : t * (2 * (D.r + e)) ≤ D.s :=
        (le_div_iff₀ hr).mp (min_le_right _ _)
      linarith only [hv, hstep, mul_le_mul_of_nonneg_left hdist ht.le]
    obtain ⟨Q, hq, hqv, hqz⟩ := D.move P hp _ hw
    refine ⟨Q, hq, ?_⟩
    rw [← hqv] at hqz
    have lower := lo P Q hps ((D.region Q).mp hq).1 y hqz
    rw [dist_eq_norm, hqv, add_sub_cancel_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hnorm, hyz] at lower
    have hcost : t * (2 * C.B * C.K ^ 2) ≤ 1 :=
      (le_div_iff₀ hB).mp (min_le_left _ _)
    have gain : t / 2 ≤ t - C.B * (C.K * t) ^ 2 := by
      linarith only [mul_le_mul_of_nonneg_right hcost ht.le]
    linarith only [lower, mul_le_mul_of_nonneg_right gain (sq_nonneg (dist P.z y))]

theorem winFromSteps {C : Patch n} (D : Core C) {e c : ℝ} (he : 0 < e) (hc : 0 < c)
    (cover : ∀ P ∈ C.S, dist P.z C.x ≤ e → P ∈ D.U)
    (upper : ∀ P Q : Node n, P ∈ C.S → Q ∈ C.S →
      score Q.z P ≤ Q.h + (C.B + C.L) * dist P.z Q.z ^ 2)
    (step : ∀ y : E n, dist y C.x ≤ e → ∀ P ∈ D.U, 0 < score y P →
        ∃ Q ∈ D.U, score y P + c * dist P.z y ^ 2 ≤ score y Q)
    (stop : ∀ (V : Set (Node n)) (g : Node n → ℝ) (M u : ℝ), 0 < u →
      (∀ P ∈ V, g P ≤ M) → (∀ P ∈ V, ∃ Q ∈ V, g P + u ≤ g Q) → ∀ P ∈ V, False) :
    Wins C := by
  refine ⟨e, he, ?_⟩
  intro P hp Q hq hpz hqz
  by_contra h
  have gap := lt_of_not_ge h
  have hBL := add_pos C.loss C.slope
  have hQ : 0 ≤ Q.h := (mul_nonneg C.gain.le (sq_nonneg _)).trans (C.bounds.growth Q hq)
  let V := {W : Node n | W ∈ D.U ∧ score Q.z P ≤ score Q.z W}
  let d := (score Q.z P - Q.h) / (C.B + C.L)
  have hd : 0 < d := div_pos (sub_pos.mpr gap) hBL
  refine stop V (score Q.z) (Q.h + (C.B + C.L) * (D.r + e) ^ 2) (c * d)
    (mul_pos hc hd) ?_ ?_ P ⟨cover P hp hpz, le_rfl⟩
  · rintro W ⟨hw, _⟩
    obtain ⟨hws, hwz, _⟩ := (D.region W).mp hw
    have hdist := (dist_triangle_right W.z Q.z C.x).trans (add_le_add hwz hqz)
    exact (upper W Q hws hq).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hdist 2) hBL.le) _)
  · rintro W ⟨hw, hwp⟩
    have hpos := (hQ.trans_lt gap).trans_le hwp
    obtain ⟨T, ht, hstep⟩ := step Q.z hqz W hw hpos
    have hdist : d ≤ dist W.z Q.z ^ 2 := by
      apply (div_le_iff₀' hBL).mpr
      linarith only [hwp, upper W Q ((D.region W).mp hw).1 hq]
    have inc : score Q.z W + c * d ≤ score Q.z T :=
      (add_le_add_right (mul_le_mul_of_nonneg_left hdist hc.le) _).trans hstep
    exact ⟨T, ⟨ht, hwp.trans ((le_add_of_nonneg_right (mul_pos hc hd).le).trans inc)⟩, inc⟩

end DMN
end
noncomputable section
namespace DMN

variable {n : ℕ}


theorem noClimb {α : Type} (V : Set α) (g : α → ℝ) (M c : ℝ) (hc : 0 < c)
    (bound : ∀ P ∈ V, g P ≤ M)
    (step : ∀ P ∈ V, ∃ Q ∈ V, g P + c ≤ g Q) : ∀ P ∈ V, False := by
  intro P hP
  obtain ⟨j, hj⟩ := exists_nat_gt ((M - g P) / c)
  have grow : ∀ i : ℕ, ∃ Q ∈ V, g P + (i : ℝ) * c ≤ g Q := by
    intro i
    induction i with
    | zero => exact ⟨P, hP, by simp⟩
    | succ i ih =>
      obtain ⟨Q, hQ, h⟩ := ih
      obtain ⟨T, hT, h'⟩ := step Q hQ
      exact ⟨T, hT, by rw [Nat.cast_succ]; linarith⟩
  obtain ⟨Q, hQ, h⟩ := grow j
  linarith [(div_lt_iff₀ hc).mp hj, bound Q hQ]

theorem radial {C : Patch n} (D : Core C) :
    ∀ P ∈ D.U, score C.x P ≤ -(C.m / 4) * ‖P.v‖ ^ 2 := by
  obtain ⟨c, hc, step⟩ := inward D (scoreLower C)
  let V := {P : Node n | P ∈ D.U ∧ P.v ≠ 0 ∧ -(C.m / 4) ≤ rate C.x P}
  have bound : ∀ P ∈ V, rate C.x P ≤ (C.B + C.L) * C.K ^ 2 := by
    rintro P ⟨hP, hv, _⟩
    have h := scoreUpper C P (origin C.x) ((D.region P).mp hP).1 C.base
    change score C.x P ≤ 0 + (C.B + C.L) * dist P.z C.x ^ 2 at h
    have hsq := pow_le_pow_left₀ dist_nonneg (D.inv P hP) 2
    have hh := mul_le_mul_of_nonneg_left hsq (add_pos C.loss C.slope).le
    apply (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hv) 2)).mpr
    linarith only [h, hh]
  have grow : ∀ P ∈ V, ∃ Q ∈ V, rate C.x P + c ≤ rate C.x Q := by
    rintro P ⟨hP, hv, ht⟩
    obtain ⟨Q, hQ, hne, h⟩ := step P hP hv ht
    exact ⟨Q, ⟨hQ, hne, by linarith⟩, h⟩
  intro P hP
  by_cases hv : P.v = 0
  · have h := scoreUpper C P (origin C.x) ((D.region P).mp hP).1 C.base
    have hz := D.inv P hP
    rw [hv, norm_zero, mul_zero] at hz
    have he := le_antisymm hz dist_nonneg
    simpa [origin, he, hv] using h
  · by_contra! h
    exact noClimb V (rate C.x) _ c hc bound grow P
      ⟨hP, hv, (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hv) 2)).mpr h.le⟩

theorem isolationSuffices (C : Patch n) (hi : Isolated C) : Wins C := by
  obtain ⟨D⟩ := makeCore C hi
  obtain ⟨_, _, he, hc, cover, step⟩ := improve D (radial D) (scoreLower C)
  exact winFromSteps D he hc cover (scoreUpper C) step noClimb

end DMN
end

open OMA.S_g_dmn_metric_regularity

namespace DMNParent

noncomputable def parentProblem : DMN.Problem where
  Subgrad := @Subgrad
  ProxRegular := @ProxRegular
  SubdiffContinuous := @SubdiffContinuous
  MetricRegular := @MetricRegular
  finite := by
    intro n f p v h
    obtain ⟨b, hb, _⟩ := h
    exact ⟨b, hb⟩
  supports := by
    intro n f x a hp hc
    obtain ⟨ε, r, he, hr, support⟩ := hp
    obtain ⟨σ, hs, cont⟩ := hc ε he
    refine ⟨min ε σ, r, lt_min he hs, hr, ?_⟩
    intro p q v b c hpx hqx hv hb hq hF
    obtain ⟨pe, ps⟩ := lt_min_iff.mp hpx
    have qe := (lt_min_iff.mp hqx).1
    obtain ⟨ve, vs⟩ := lt_min_iff.mp hv
    have h := support p v q b pe.le qe.le ve.le hb (cont p v b hF ps vs hb).le hF
    rw [hq, WithTop.coe_le_coe] at h
    linarith only [h]
  moves := by
    intro n F x hm
    obtain ⟨μ, k, hu, hk, move⟩ := hm
    exact ⟨μ, k, hu, hk, fun p w hp hw t ht => move p w hp hw t ht⟩

end DMNParent

open DMN

theorem OMA.solution : OMA.R_g_dmn_metric_regularity_R1_H2_R1_H2_R1.H1 := by
  intro n _ f x a _ ha hx h0 hp hc hm
  rintro ⟨ε, hε, isolated⟩
  have hs : Supports f (Subgrad f) x := DMNParent.parentProblem.supports hp hc
  obtain ⟨d, t, L, B, m, hd, ht, hL, hB, hM, bd⟩ := shiftedBounds ha hx hs
  have base : origin x ∈ box f (Subgrad f) x a d t := by
    exact ⟨x, 0, a, by simpa using hd, by simpa using hd, ha, h0, by simp [origin, shift]⟩
  have fin : ∀ {p v}, Subgrad f p v → ∃ b : ℝ, f p = ↑b := by
    rintro p v ⟨b, hb, _⟩
    exact ⟨b, hb⟩
  have mov : Moves (Subgrad f) x := DMNParent.parentProblem.moves hm
  obtain ⟨R, K, hR, hK, hl⟩ := shiftedLift (f := f) (F := Subgrad f) (x := x)
    (a := a) (fun h => fin h) mov hd ht hL base bd
  let C : Patch n := ⟨_, x, R, K, L, B, m, hR, hK, hL, hB, hM, base, bd, hl⟩
  apply unshift hd ht C rfl rfl
  apply isolationSuffices
  refine ⟨ε / 2, by positivity, ?_⟩
  rintro _ ⟨p, v, b, _, _, _, hsub, rfl⟩ hnear hv
  change v = 0 at hv
  subst v
  change dist (p + t • (0 : Space n)) x ≤ ε / 2 at hnear
  change p + t • (0 : Space n) = x
  rw [smul_zero, add_zero] at hnear ⊢
  exact isolated p (by linarith) hsub
