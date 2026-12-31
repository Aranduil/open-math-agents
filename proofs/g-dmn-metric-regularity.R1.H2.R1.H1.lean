import OMAReductions.R_g_dmn_metric_regularity_R1_H2_R1
import Mathlib
/-!
# Metric regularity at a local minimum in dimensions 0, 1 and 2

The statement proved is H1 of the imported split. Let f be a lower semicontinuous
function on Euclidean space of dimension at most 2 with values in the reals and
plus infinity, with a local minimum at x and 0 a subgradient there, prox-regular and
subdifferentially continuous at x for 0, and let its subdifferential be metrically
regular at x for 0. Then f(p) - <v, p> has the same value at all points p near x that
have the given small vector v as a subgradient. In the imported reductions this is the
part that gives a single-valued localization of the inverse.

Scope. This is the case of dimension at most 2. The case of dimension 3 and higher is
H2 of the split and stays open, and so does the problem. For definable functions the
question is settled in every dimension by W. Ouyang and A. Milzarek, arXiv 2611.17164.

Outline. Pass to the points p + t v, for which the slopes are Lipschitz and can be
prescribed near x. If x is an isolated point with slope zero, two arguments with a
bounded score that increases by a fixed amount at each step give the equality of
values. On the line, x is isolated because a continuous open map is injective there.
In the plane, zeros accumulating at x would give nine polygonal paths from three
points to three points which stay apart in the pairs that must not cross; counting
crossings of rays modulo 2 shows that this is impossible.
-/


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

def Case (A : Problem) (n : ℕ) : Prop :=
  ∀ (f : Obj n) (x : E n) (a : ℝ),
    LowerSemicontinuous f → f x = ↑a → IsLocalMin f x → A.Subgrad f x 0 →
    A.ProxRegular f x a → A.SubdiffContinuous f x a → A.MetricRegular (A.Subgrad f) x →
    Heights f (A.Subgrad f) x

def H2 (A : Problem) : Prop := ∀ n, Case A n
def HA (A : Problem) : Prop := ∀ n, n ≤ 2 → Case A n
def HB (A : Problem) : Prop := ∀ n, 3 ≤ n → Case A n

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

abbrev Plane := E 2
abbrev I3 := Fin 3
abbrev Bit := ZMod 2

def ray (j : I3) : Plane := WithLp.toLp 2 ![(1 : ℝ), (j.val : ℝ)]
def timeAt (s : ℝ) (N k : ℕ) : ℝ := k * (s / N)

def Starts (C : Patch 2) {b : ℕ} (d : ℝ) (A : Fin b → Node 2) : Prop :=
  (∀ i, A i ∈ C.S ∧ (A i).v = 0 ∧ dist (A i).z C.x ≤ C.R / 4) ∧
  ∀ i j, i ≠ j → d ≤ dist (A i).z (A j).z

def Trace (C : Patch 2) (s : ℝ) (N : ℕ) (a : Node 2) (j : I3)
    (p : ℕ → Node 2) : Prop :=
  p 0 = a ∧
  (∀ k ≤ N, p k ∈ C.S ∧ (p k).v = timeAt s N k • ray j ∧
    dist (p k).z a.z ≤ 3 * C.K * timeAt s N k) ∧
  ∀ k < N, dist (p k).z (p (k+1)).z ≤ 3 * C.K * (s / N)

structure Grid (C : Patch 2) where
  s : ℝ
  d : ℝ
  N : ℕ
  hs : 0 < s
  hd : 0 < d
  hN : 0 < N
  fine : 8 * (3 * C.K * (s / N)) * (1 + 18 * C.K * C.L) < d
  tiny : 3 * C.K * (s / N) ≤ s / (100 * C.L)
  A : I3 → Node 2
  p : I3 → I3 → ℕ → Node 2
  starts : Starts C d A
  trace : ∀ i j, Trace C s N (A i) j (p i j)
  close : ∀ i j, dist (p i j N).z (p 0 j N).z ≤ s / (100 * C.L)

def Short (a b c d : Plane) : Prop :=
  4 * (dist a b + dist c d) < dist a c

structure Drawing where
  N : ℕ
  a : I3 → Plane
  b : I3 → Plane
  p : I3 → I3 → ℕ → Plane
  first : ∀ i j, p i j 0 = a i
  last : ∀ i j, p i j N = b j
  sep : ∀ i j, i ≠ j → b i ≠ b j
  small : ∀ i j k l, i ≠ k → j ≠ l → ∀ u < N, ∀ v < N,
    Short (p i j u) (p i j (u+1)) (p k l v) (p k l (v+1))

def side (z : Plane) : Bit :=
  if z 1 < 0 ∨ (z 1 = 0 ∧ z 0 < 0) then 1 else 0

def cut (a b c : Plane) : Bit :=
  if c 0 < a 0 ∧ c 0 < b 0 then side (a-c) + side (b-c) else 0

def count (p : ℕ → Plane) (N : ℕ) (c : Plane) : Bit :=
  ∑ k ∈ Finset.range N, cut (p k) (p (k+1)) c

def flipSum (a b c d : Plane) : Bit :=
  side (c-a) + side (c-b) + side (d-a) + side (d-b)

def PairLaw (a b : I3 → Plane) (X Y : I3 → I3 → I3 → Bit) : Prop :=
  ∀ i j k l, i < k → j ≠ l →
    X i j k + Y i j l + X k l i + Y k l j = flipSum (a i) (b j) (a k) (b l)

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

private theorem peLineDist (x y : E 1) : dist x y = |x 0 - y 0| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg, Real.dist_eq]

private def peZero (C : Patch 1) (P : Node 1) : Prop :=
  P ∈ C.S ∧ P.v = 0 ∧ dist P.z C.x ≤ C.R

private theorem peThreeZeros (C : Patch 1) (h : ¬ Isolated C) :
    ∃ A B D : Node 1, peZero C A ∧ peZero C B ∧ peZero C D ∧
      A.z 0 < B.z 0 ∧ B.z 0 < D.z 0 := by
  have near : ∀ r : ℝ, 0 < r → ∃ P ∈ C.S, P.v = 0 ∧
      dist P.z C.x ≤ r ∧ P.z ≠ C.x := by
    intro r hr
    by_contra hn
    apply h
    refine ⟨r, hr, ?_⟩
    intro P hp hd hv
    by_contra ne
    exact hn ⟨P, hp, hv, hd, ne⟩
  obtain ⟨P, hp, hpv, hpr, hpx⟩ := near C.R C.radius
  have pd := dist_pos.mpr hpx
  obtain ⟨Q, hq, hqv, hqr, hqx⟩ := near _ (half_pos pd)
  have closer := hqr.trans_lt (half_lt_self pd)
  have zp : peZero C P := ⟨hp, hpv, hpr⟩
  have zq : peZero C Q := ⟨hq, hqv, closer.le.trans hpr⟩
  have zx : peZero C (origin C.x) :=
    ⟨C.base, rfl, by change dist C.x C.x ≤ C.R; rw [dist_self]; exact C.radius.le⟩
  have coord : ∀ x y : E 1, x ≠ y → x 0 ≠ y 0 := by
    intro x y ne eq
    have hd := dist_pos.mpr ne
    rw [peLineDist, eq, sub_self, abs_zero] at hd
    exact lt_irrefl _ hd
  have qp : Q.z 0 ≠ P.z 0 := coord _ _ (fun e => by rw [e] at closer; exact lt_irrefl _ closer)
  have qx := coord _ _ hqx
  have insertQ : ∀ A D : Node 1, peZero C A → peZero C D → A.z 0 < D.z 0 →
      Q.z 0 ≠ A.z 0 → Q.z 0 ≠ D.z 0 →
      ∃ A B D : Node 1, peZero C A ∧ peZero C B ∧ peZero C D ∧
        A.z 0 < B.z 0 ∧ B.z 0 < D.z 0 := by
    intro A D za zd ad qa qd
    rcases lt_or_gt_of_ne qa with hqa | haq
    · exact ⟨Q, A, D, zq, za, zd, hqa, ad⟩
    rcases lt_or_gt_of_ne qd with hqd | hdq
    · exact ⟨A, Q, D, za, zq, zd, haq, hqd⟩
    · exact ⟨A, D, Q, za, zd, zq, ad, hdq⟩
  rcases lt_or_gt_of_ne (coord _ _ hpx) with hlt | hgt
  · exact insertQ P (origin C.x) zp zx hlt qp qx
  · exact insertQ (origin C.x) P zx zp hgt qx qp

private theorem peLineLift (C : Patch 1) (P : Node 1) (hp : P ∈ C.S)
    (hr : dist P.z C.x ≤ C.R) (u : ℝ) (hu : 0 < u) (hur : u ≤ C.R) :
    ∃ Q ∈ C.S, Q.v 0 = P.v 0 + u ∧ |Q.z 0 - P.z 0| ≤ C.K * u := by
  let w : E 1 := WithLp.toLp 2 (fun _ : Fin 1 => P.v 0 + u)
  have hw : dist w P.v = u := by
    rw [peLineDist]
    change |P.v 0 + u - P.v 0| = u
    rw [add_sub_cancel_left, abs_of_pos hu]
  obtain ⟨Q, hq, hqv, hdist⟩ := C.lift P hp hr w (hw.le.trans hur)
  rw [peLineDist Q.z, hw] at hdist
  exact ⟨Q, hq, by rw [hqv], hdist⟩

private theorem peLineSlope (C : Patch 1) (P A : Node 1) (hp : P ∈ C.S)
    (ha : peZero C A) : P.v 0 ≤ C.L * |P.z 0 - A.z 0| := by
  have h := C.bounds.lip P hp A ha.1
  rw [peLineDist, peLineDist, ha.2.1] at h
  change |P.v 0 - 0| ≤ _ at h
  rw [sub_zero] at h
  exact (le_abs_self _).trans h

theorem line (C : Patch 1)
    (stop : ∀ (V : Set (Node 1)) (g : Node 1 → ℝ) (M u : ℝ), 0 < u →
      (∀ P ∈ V, g P ≤ M) → (∀ P ∈ V, ∃ Q ∈ V, g P + u ≤ g Q) → ∀ P ∈ V, False) :
    Isolated C := by
  by_contra h
  obtain ⟨A, B, D, ha, hb, hd, hab, hbd⟩ := peThreeZeros C h
  let δ := min C.R (min ((B.z 0 - A.z 0) / C.K) ((D.z 0 - B.z 0) / C.K))
  have hδ : 0 < δ := lt_min C.radius
    (lt_min (div_pos (sub_pos.mpr hab) C.cost) (div_pos (sub_pos.mpr hbd) C.cost))
  let V := {P : Node 1 | P ∈ C.S ∧ A.z 0 ≤ P.z 0 ∧ P.z 0 ≤ D.z 0 ∧ δ ≤ P.v 0}
  obtain ⟨T, ht, htv, htz⟩ := peLineLift C B hb.1 hb.2.2 δ hδ (min_le_left _ _)
  have start : T ∈ V := by
    have hleft : C.K * δ ≤ B.z 0 - A.z 0 :=
      (le_div_iff₀' C.cost).mp ((min_le_right _ _).trans (min_le_left _ _))
    have hright : C.K * δ ≤ D.z 0 - B.z 0 :=
      (le_div_iff₀' C.cost).mp ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨hl, hr⟩ := abs_le.mp htz
    refine ⟨ht, by linarith only [hl, hleft], by linarith only [hr, hright], ?_⟩
    rw [htv, hb.2.1]
    exact (zero_add δ).ge
  let ε := min C.R (δ / (C.L * C.K))
  have hε : 0 < ε := lt_min C.radius (div_pos hδ (mul_pos C.slope C.cost))
  have small : C.L * (C.K * ε) ≤ δ := by
    rw [← mul_assoc]
    exact (le_div_iff₀' (mul_pos C.slope C.cost)).mp (min_le_right _ _)
  refine stop V (fun P => P.v 0) (C.L * (D.z 0 - A.z 0)) ε hε ?_ ?_ T start
  · rintro P ⟨hp, hap, hpd, _⟩
    have hs := peLineSlope C P A hp ha
    rw [abs_of_nonneg (sub_nonneg.mpr hap)] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hpd _) C.slope.le)
  · rintro P ⟨hp, hap, hpd, hv⟩
    have hr : dist P.z C.x ≤ C.R := by
      have a := ha.2.2
      have d := hd.2.2
      rw [peLineDist, abs_le] at a d ⊢
      exact ⟨a.1.trans (sub_le_sub_right hap _), (sub_le_sub_right hpd _).trans d.2⟩
    have space : ∀ Z : Node 1, peZero C Z → C.K * ε ≤ |P.z 0 - Z.z 0| := by
      intro Z hz
      exact le_of_mul_le_mul_left (small.trans (hv.trans (peLineSlope C P Z hp hz))) C.slope
    have hl := space A ha
    have hr' := space D hd
    rw [abs_of_nonneg (sub_nonneg.mpr hap)] at hl
    rw [abs_of_nonpos (sub_nonpos.mpr hpd)] at hr'
    obtain ⟨Q, hq, hqv, hqz⟩ := peLineLift C P hp hr ε hε (min_le_left _ _)
    obtain ⟨h1, h2⟩ := abs_le.mp hqz
    refine ⟨Q, ⟨hq, by linarith only [hl, h1], by linarith only [hr', h2], ?_⟩, hqv.ge⟩
    exact hv.trans ((le_add_of_nonneg_right hε.le).trans hqv.ge)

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

theorem cluster (x : Plane) {R η : ℝ} (hr : 0 < R) (he : 0 < η) :
    ∃ b : ℕ, ∀ U : Fin b → I3 → Plane, (∀ i j, dist (U i j) x ≤ R) →
      ∃ I : I3 ↪ Fin b, ∀ i j, dist (U (I i) j) (U (I 0) j) ≤ η := by
  classical
  obtain ⟨T, _, hT, cover⟩ :=
    (isCompact_closedBall x R).finite_cover_balls (half_pos he)
  letI := hT.fintype
  let b := Fintype.card (I3 → T) * 2 + 1
  refine ⟨b, ?_⟩
  intro U hU
  have near : ∀ i j, ∃ c : T, dist (U i j) c.val < η / 2 := by
    intro i j
    obtain ⟨y, hy, h⟩ := Set.mem_iUnion₂.mp (cover (Metric.mem_closedBall.mpr (hU i j)))
    exact ⟨⟨y, hy⟩, Metric.mem_ball.mp h⟩
  choose color hcolor using near
  have hcard : Fintype.card (I3 → T) * 2 < Fintype.card (Fin b) := by
    rw [Fintype.card_fin]
    exact Nat.lt_succ_self _
  obtain ⟨c, hc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card color hcard
  let F := Finset.univ.filter (fun i => color i = c)
  have hF : Fintype.card (Fin 3) ≤ Fintype.card F := by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hF
  let I : I3 ↪ Fin b := e.trans (Function.Embedding.subtype (· ∈ F))
  have close : ∀ i j, dist (U (I i) j) (c j).val < η / 2 := by
    intro i j
    have hi : color (I i) = c := (Finset.mem_filter.mp (e i).property).2
    rw [← hi]
    exact hcolor (I i) j
  refine ⟨I, fun i j => ?_⟩
  exact (dist_triangle_right _ _ (c j).val).trans
    ((add_le_add (close i j).le (close 0 j).le).trans_eq (add_halves η))

theorem startsMany (C : Patch 2) (h : ¬ Isolated C) (b : ℕ) :
    ∃ d : ℝ, 0 < d ∧ ∃ A : Fin b → Node 2, Starts C d A := by
  have supply : ∀ r : ℝ, 0 < r →
      ∃ P ∈ C.S, dist P.z C.x ≤ r ∧ P.v = 0 ∧ P.z ≠ C.x := by
    intro r hr
    by_contra hn
    apply h
    refine ⟨r, hr, ?_⟩
    intro P hp hz hv
    by_contra hne
    exact hn ⟨P, hp, hz, hv, hne⟩
  -- Preserve a lower bound on distance from the center as well as pairwise separation.
  have many : ∀ n : ℕ, ∃ d : ℝ, 0 < d ∧ ∃ A : Fin n → Node 2,
      Starts C d A ∧ ∀ i, d ≤ dist (A i).z C.x := by
    intro n
    induction n with
    | zero =>
      exact ⟨1, one_pos, Fin.elim0, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
        fun i => Fin.elim0 i⟩
    | succ n ih =>
      obtain ⟨d, hd, A, ⟨ha, sep⟩, far⟩ := ih
      obtain ⟨P, hp, hz, hv, hne⟩ :=
        supply (min (C.R / 4) (d / 2)) (lt_min (by linarith only [C.radius]) (half_pos hd))
      obtain ⟨hr, hh⟩ := le_min_iff.mp hz
      have hsmall : dist P.z C.x ≤ d := by linarith only [hd, hh]
      have apart : ∀ i, dist P.z C.x ≤ dist (A i).z P.z := by
        intro i
        linarith only [far i, hh, dist_triangle (A i).z P.z C.x]
      refine ⟨dist P.z C.x, dist_pos.mpr hne,
        Fin.cons (α := fun _ : Fin (n+1) => Node 2) P A, ⟨?_, ?_⟩, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => simpa only [Fin.cons_zero] using And.intro hp (And.intro hv hr)
        | succ i => simpa only [Fin.cons_succ] using ha i
      · intro i j
        cases i using Fin.cases <;> cases j using Fin.cases
        · exact fun hij => (hij rfl).elim
        · intro _
          rw [Fin.cons_zero, Fin.cons_succ, dist_comm P.z (A _).z]
          exact apart _
        · intro _
          rw [Fin.cons_succ, Fin.cons_zero]
          exact apart _
        · intro hij
          rw [Fin.cons_succ, Fin.cons_succ]
          exact hsmall.trans (sep _ _ (fun e => hij (congrArg Fin.succ e)))
      · intro i
        cases i using Fin.cases with
        | zero => simp only [Fin.cons_zero, le_refl]
        | succ i => rw [Fin.cons_succ]; exact hsmall.trans (far i)
  obtain ⟨d, hd, A, hs, _⟩ := many b
  exact ⟨d, hd, A, hs⟩

end DMN
end

noncomputable section
namespace DMN

theorem rayEstimates :
    (∀ j : I3, ‖ray j‖ ≤ 3) ∧
    ∀ i j : I3, i ≠ j → ∀ t u : ℝ, 0 ≤ t → 0 ≤ u →
      t ≤ 3 * dist (t • ray i) (u • ray j) := by
  have two (j : I3) : (j.val : ℝ) ≤ 2 := by
    exact_mod_cast (show j.val ≤ 2 from Nat.le_of_lt_succ j.isLt)
  constructor
  · intro j
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (1 : ℝ) ^ 2 + (j.val : ℝ) ^ 2 ≤ 3 ^ 2
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg j.val) (two j) 2]
  intro i j hij t u ht _
  have gap : 1 ≤ |(i.val : ℝ) - (j.val : ℝ)| := by
    have ne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne ne with h | h
    · rw [abs_sub_comm]
      have h' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt h
      exact le_trans (by linarith only [h']) (le_abs_self _)
    · have h' : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt h
      exact le_trans (by linarith only [h']) (le_abs_self _)
  let W := t • ray i - u • ray j
  -- Eliminate u by subtracting j times the first coordinate from the second.
  have det : W 1 - W 0 * j.val = t * ((i.val : ℝ) - j.val) := by
    change t * (i.val : ℝ) - u * j.val - (t * 1 - u * 1) * j.val = _
    ring
  have coeff : ‖(j.val : ℝ)‖ ≤ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact two j
  rw [dist_eq_norm]
  calc
    t = t * 1 := (mul_one _).symm
    _ ≤ t * |(i.val : ℝ) - j.val| := mul_le_mul_of_nonneg_left gap ht
    _ = ‖W 1 - W 0 * j.val‖ := by rw [det, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht]
    _ ≤ ‖W 1‖ + ‖W 0 * j.val‖ := norm_sub_le _ _
    _ ≤ ‖W‖ + ‖W‖ * 2 := by
      rw [norm_mul]
      exact add_le_add (PiLp.norm_apply_le W 1)
        (mul_le_mul (PiLp.norm_apply_le W 0) coeff (norm_nonneg _) (norm_nonneg _))
    _ = 3 * ‖W‖ := by ring

theorem traceExists (C : Patch 2) (s : ℝ) (N : ℕ)
    (hs : 0 < s) (hn : 0 < N) (h1 : 3 * s ≤ C.R) (h2 : 3 * C.K * s ≤ C.R / 4)
    (a : Node 2) (ha : a ∈ C.S ∧ a.v = 0 ∧ dist a.z C.x ≤ C.R / 4)
    (j : I3) (hj : ‖ray j‖ ≤ 3) : ∃ p, Trace C s N a j p := by
  let δ := s / (N : ℝ)
  have hN : (0 : ℝ) < N := by exact_mod_cast hn
  have hd : 0 < δ := div_pos hs hN
  have hds : δ ≤ s := div_le_self hs.le (by exact_mod_cast (show 1 ≤ N from hn))
  have htime (k : ℕ) (hk : k ≤ N) : timeAt s N k ≤ s := by
    calc
      _ ≤ (N : ℝ) * δ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hd.le
      _ = s := mul_div_cancel₀ s hN.ne'
  have hadd (k : ℕ) : timeAt s N (k+1) = timeAt s N k + δ := by
    simp only [timeAt, Nat.cast_succ, add_mul, one_mul, δ]
  let Good (k : ℕ) (P : Node 2) := P ∈ C.S ∧ P.v = timeAt s N k • ray j ∧
    dist P.z a.z ≤ 3 * C.K * timeAt s N k
  have step : ∀ k < N, ∀ P, Good k P →
      ∃ Q, Good (k+1) Q ∧ dist P.z Q.z ≤ 3 * C.K * δ := by
    rintro k hk P ⟨hp, hv, hz⟩
    have center : dist P.z C.x ≤ C.R := by
      apply (dist_triangle P.z a.z C.x).trans
      have hbound := mul_le_mul_of_nonneg_left (htime k hk.le)
        (show 0 ≤ 3 * C.K by linarith only [C.cost])
      linarith only [hz, hbound, ha.2.2, h2, C.radius]
    let w := timeAt s N (k+1) • ray j
    have inc : dist w P.v ≤ 3 * δ := by
      unfold w
      rw [hv, dist_eq_norm, ← sub_smul, hadd, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos hd, mul_comm]
      exact mul_le_mul_of_nonneg_right hj hd.le
    obtain ⟨Q, hq, hw, hm⟩ := C.lift P hp center w (by linarith only [inc, hds, h1])
    have move : dist Q.z P.z ≤ 3 * C.K * δ := by
      exact (hm.trans (mul_le_mul_of_nonneg_left inc C.cost.le)).trans_eq (by ring)
    refine ⟨Q, ⟨hq, hw, ?_⟩, (dist_comm _ _).trans_le move⟩
    rw [hadd, mul_add]
    exact (dist_triangle Q.z P.z a.z).trans ((add_le_add move hz).trans_eq (add_comm _ _))
  have paths : ∀ k ≤ N, ∃ p : ℕ → Node 2, p 0 = a ∧
      (∀ i ≤ k, Good i (p i)) ∧ ∀ i < k, dist (p i).z (p (i+1)).z ≤ 3 * C.K * δ := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => a, rfl, ?_, fun i hi => (Nat.not_lt_zero i hi).elim⟩
      intro i hi
      have hi0 := Nat.eq_zero_of_le_zero hi
      subst i
      simp [Good, timeAt, ha.1, ha.2.1]
    | succ k ih =>
      intro hk
      obtain ⟨p, h0, good, small⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨Q, hq, hm⟩ := step k hk (p k) (good k le_rfl)
      refine ⟨Function.update p (k+1) Q, ?_, ?_, ?_⟩
      · rw [Function.update_of_ne (Nat.zero_ne_add_one k), h0]
      · intro i hi
        rcases lt_or_eq_of_le hi with hi | rfl
        · rw [Function.update_of_ne hi.ne]
          exact good i (Nat.le_of_lt_succ hi)
        · rw [Function.update_self]
          exact hq
      · intro i hi
        rw [Function.update_of_ne hi.ne]
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
        · rw [Function.update_of_ne (Nat.succ_lt_succ hi).ne]
          exact small i hi
        · rw [Function.update_self]
          exact hm
  exact paths N le_rfl

end DMN
end

noncomputable section
namespace DMN

private theorem piTimeEnd (s : ℝ) {N : ℕ} (hn : 0 < N) : timeAt s N N = s := by
  rw [timeAt, mul_comm, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

private theorem piCloseBound {s L r : ℝ} (hs : 0 < s) (hL : 0 < L)
    (h : s ≤ 3 * L * r) : 8 * (s / (100 * L)) < r := by
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < 100 * L)]
  linarith only [hs, h]

theorem drawGrid {C : Patch 2} (G : Grid C)
    (gaps : ∀ i j k l : I3, j ≠ l → ∀ u ≤ G.N, ∀ v ≤ G.N,
      let r := dist (G.p i j u).z (G.p k l v).z
      timeAt G.s G.N u ≤ 3 * C.L * r ∧ timeAt G.s G.N v ≤ 3 * C.L * r ∧
      (i ≠ k → G.d ≤ (1 + 18 * C.K * C.L) * r)) :
    Nonempty Drawing := by
  let b := fun j => (G.p 0 j G.N).z
  let p := fun (i j : I3) (u : ℕ) => if u ≤ G.N then (G.p i j u).z else b j
  have hp (i j : I3) (u : ℕ) (hu : u ≤ G.N) : p i j u = (G.p i j u).z :=
    if_pos hu
  have last (i j : I3) : p i j (G.N + 1) = b j :=
    if_neg (Nat.not_succ_le_self _)
  -- Each step uses only its own time bound and the common distance estimate.
  have step (i j : I3) (u : ℕ) (hu : u ≤ G.N) (r : ℝ)
      (ht : timeAt G.s G.N u ≤ 3 * C.L * r)
      (hd : G.d ≤ (1 + 18 * C.K * C.L) * r) :
      8 * dist (p i j u) (p i j (u+1)) < r := by
    rw [hp i j u hu]
    rcases hu.eq_or_lt with he | hlt
    · subst u
      rw [last]
      rw [piTimeEnd G.s G.hN] at ht
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (G.close i j) (by positivity))
        (piCloseBound G.hs C.slope ht)
    · rw [hp i j (u+1) hlt]
      have hK := C.cost
      have hL := C.slope
      rw [mul_comm _ r] at hd
      have h := lt_of_mul_lt_mul_right (G.fine.trans_le hd) (by positivity)
      exact lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left ((G.trace i j).2.2 u hlt) (by positivity)) h
  refine ⟨⟨G.N + 1, fun i => (G.A i).z, b, p, ?_, last, ?_, ?_⟩⟩
  · intro i j
    rw [hp i j 0 (Nat.zero_le _), (G.trace i j).1]
  · intro i j hij he
    have h := (gaps 0 i 0 j hij G.N le_rfl G.N le_rfl).1
    change timeAt G.s G.N G.N ≤ 3 * C.L * dist (b i) (b j) at h
    rw [piTimeEnd G.s G.hN, he, dist_self, mul_zero] at h
    exact G.hs.not_ge h
  · intro i j k l hik hjl u hu v hv
    have hu' := Nat.le_of_lt_succ hu
    have hv' := Nat.le_of_lt_succ hv
    obtain ⟨ht, ht', hd⟩ := gaps i j k l hjl u hu' v hv'
    have hr : dist (p i j u) (p k l v) = dist (G.p i j u).z (G.p k l v).z := by
      rw [hp i j u hu', hp k l v hv']
    unfold Short
    rw [hr]
    linarith only [step i j u hu' _ ht (hd hik), step k l v hv' _ ht' (hd hik)]

private theorem piMesh {K L s d η : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hs : 0 < s) (hd : 0 < d) (he : 0 < η) :
    ∃ N : ℕ, 0 < N ∧ 8 * (3 * K * (s / N)) * (1 + 18 * K * L) < d ∧
      3 * K * (s / N) ≤ η := by
  let ε := min (d / (8 * (3 * K) * (1 + 18 * K * L))) (η / (3 * K))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (s / ε)
  have hn : (0 : ℝ) < N := (div_pos hs hε).trans hN
  have hstep : s / N < ε := (div_lt_comm₀ hn hε).mpr hN
  obtain ⟨hf, ht⟩ := lt_min_iff.mp hstep
  refine ⟨N, Nat.cast_pos.mp hn, ?_, ?_⟩
  · have h := (lt_div_iff₀ (by positivity)).mp hf
    linarith only [h]
  · exact ((lt_div_iff₀' (by positivity)).mp ht).le

theorem gridExists (C : Patch 2)
    (many : ∀ b : ℕ, ∃ d : ℝ, 0 < d ∧ ∃ A : Fin b → Node 2, Starts C d A)
    (pack : ∀ η : ℝ, 0 < η → ∃ b : ℕ, ∀ U : Fin b → I3 → Plane,
      (∀ i j, dist (U i j) C.x ≤ C.R) →
      ∃ I : I3 ↪ Fin b, ∀ i j, dist (U (I i) j) (U (I 0) j) ≤ η)
    (path : ∀ (s : ℝ) (N : ℕ), 0 < s → 0 < N → 3 * s ≤ C.R → 3 * C.K * s ≤ C.R / 4 →
      ∀ a : Node 2, a ∈ C.S ∧ a.v = 0 ∧ dist a.z C.x ≤ C.R / 4 →
      ∀ j : I3, ∃ p, Trace C s N a j p) : Nonempty (Grid C) := by
  have hR := C.radius
  have hK := C.cost
  have hL := C.slope
  let s := min (C.R / 3) (C.R / (12 * C.K))
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have h1 : 3 * s ≤ C.R := (le_div_iff₀' (by positivity)).mp (min_le_left _ _)
  have h2 : 3 * C.K * s ≤ C.R / 4 := by
    have h : s ≤ C.R / (12 * C.K) := min_le_right _ _
    linarith only [(le_div_iff₀ (by positivity)).mp h]
  let η := s / (100 * C.L)
  have he : 0 < η := div_pos hs (by positivity)
  obtain ⟨b, hb⟩ := pack η he
  obtain ⟨d, hd, A, ha⟩ := many b
  obtain ⟨N, hn, hf, ht⟩ := piMesh hK hL hs hd he
  have paths (i : Fin b) (j : I3) := path s N hs hn h1 h2 (A i) (ha.1 i) j
  let p := fun i j => Classical.choose (paths i j)
  have tr (i : Fin b) (j : I3) : Trace C s N (A i) j (p i j) :=
    Classical.choose_spec (paths i j)
  have inside (i : Fin b) (j : I3) : dist (p i j N).z C.x ≤ C.R := by
    have h := ((tr i j).2.1 N le_rfl).2.2
    rw [piTimeEnd s hn] at h
    exact (dist_triangle _ (A i).z _).trans (by linarith only [h, h2, (ha.1 i).2.2, hR])
  obtain ⟨I, hi⟩ := hb (fun i j => (p i j N).z) inside
  refine ⟨⟨s, d, N, hs, hd, hn, hf, ht, fun i => A (I i), fun i => p (I i),
    ?_, fun i => tr (I i), hi⟩⟩
  exact ⟨fun i => ha.1 (I i), fun i k hik => ha.2 _ _ (I.injective.ne hik)⟩

theorem gridDistances {C : Patch 2} (G : Grid C)
    (sep : ∀ i j : I3, i ≠ j → ∀ t u : ℝ, 0 ≤ t → 0 ≤ u →
      t ≤ 3 * dist (t • ray i) (u • ray j)) :
    ∀ i j k l : I3, j ≠ l → ∀ u ≤ G.N, ∀ v ≤ G.N,
      let r := dist (G.p i j u).z (G.p k l v).z
      timeAt G.s G.N u ≤ 3 * C.L * r ∧ timeAt G.s G.N v ≤ 3 * C.L * r ∧
      (i ≠ k → G.d ≤ (1 + 18 * C.K * C.L) * r) := by
  intro i j k l hjl u hu v hv
  obtain ⟨hP, hpv, hpz⟩ := (G.trace i j).2.1 u hu
  obtain ⟨hQ, hqv, hqz⟩ := (G.trace k l).2.1 v hv
  have nonneg (a : ℕ) : 0 ≤ timeAt G.s G.N a :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg G.hs.le (Nat.cast_nonneg _))
  have lip := C.bounds.lip _ hP _ hQ
  rw [hpv, hqv] at lip
  have ht := sep j l hjl _ _ (nonneg u) (nonneg v)
  have ht' := sep l j hjl.symm _ _ (nonneg v) (nonneg u)
  rw [dist_comm] at ht'
  let r := dist (G.p i j u).z (G.p k l v).z
  have h1 : timeAt G.s G.N u ≤ 3 * C.L * r := by linarith only [ht, lip]
  have h2 : timeAt G.s G.N v ≤ 3 * C.L * r := by linarith only [ht', lip]
  refine ⟨h1, h2, ?_⟩
  intro hik
  have hk : 0 ≤ 3 * C.K := mul_nonneg (by positivity) C.cost.le
  have h3 := hpz.trans (mul_le_mul_of_nonneg_left h1 hk)
  have h4 := hqz.trans (mul_le_mul_of_nonneg_left h2 hk)
  rw [dist_comm] at h3
  have h5 := dist_triangle (G.A i).z (G.p i j u).z (G.A k).z
  have h6 := dist_triangle (G.p i j u).z (G.p k l v).z (G.A k).z
  linarith only [G.starts.2 i k hik, h3, h4, h5, h6]

end DMN
end

noncomputable section
namespace DMN

private theorem pjTwice (x : Bit) : x + x = 0 := by
  rw [← two_mul, show (2 : Bit) = 0 by decide, zero_mul]

-- Pair each ordered column choice with its reverse.
private def pjOff (f : I3 → I3 → Bit) : Bit :=
  (f 0 1 + f 1 0) + (f 1 2 + f 2 1) + (f 2 0 + f 0 2)

private theorem pjOffCongr {f g : I3 → I3 → Bit}
    (h : ∀ j l, j ≠ l → f j l = g j l) : pjOff f = pjOff g := by
  unfold pjOff
  rw [h 0 1 (by decide), h 1 0 (by decide), h 1 2 (by decide),
    h 2 1 (by decide), h 2 0 (by decide), h 0 2 (by decide)]

private theorem pjOffAdd (f g : I3 → I3 → Bit) :
    pjOff (fun j l => f j l + g j l) = pjOff f + pjOff g := by
  dsimp only [pjOff]
  ac_rfl

private theorem pjOffRev (f : I3 → I3 → Bit) :
    pjOff (fun j l => f l j) = pjOff f := by
  dsimp only [pjOff]
  ac_rfl

private theorem pjOffRow (f : I3 → Bit) : pjOff (fun j _ => f j) = 0 := by
  calc
    _ = (f 0 + f 0) + (f 1 + f 1) + (f 2 + f 2) := by unfold pjOff; ac_rfl
    _ = 0 := by simp only [pjTwice]

private theorem pjOffCol (f : I3 → Bit) : pjOff (fun _ l => f l) = 0 :=
  (pjOffRev (fun j _ => f j)).trans (pjOffRow f)

theorem parity (a b : I3 → Plane) (X Y : I3 → I3 → I3 → Bit)
    (swap : ∀ i j : I3, i ≠ j → side (b i - b j) + side (b j - b i) = 1)
    (pairs : PairLaw a b X Y) : False := by
  have odd : pjOff (fun j l => side (b l - b j)) = 1 := by
    unfold pjOff
    rw [swap 1 0 (by decide), swap 2 1 (by decide), swap 0 2 (by decide),
      pjTwice, zero_add]
  have link (i k : I3) (hik : i < k) : pjOff (Y i) + pjOff (Y k) = 1 := by
    have e := pjOffCongr (fun j l h => pairs i j k l hik h)
    simp only [flipSum, pjOffAdd, pjOffRow, pjOffCol, zero_add, add_zero] at e
    rw [pjOffRev (Y k), odd] at e
    exact e
  have same := add_left_cancel ((link 0 1 (by decide)).trans (link 0 2 (by decide)).symm)
  have bad := link 1 2 (by decide)
  rw [same, pjTwice] at bad
  exact zero_ne_one bad

private theorem pjTel (f : ℕ → Bit) (N : ℕ) :
    (∑ k ∈ Finset.range N, (f k + f (k+1))) = f 0 + f N := by
  induction N with
  | zero => rw [Finset.range_zero, Finset.sum_empty, pjTwice]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, ← add_assoc, add_assoc (f 0), pjTwice, add_zero]

private theorem pjRows (f : ℕ → ℕ → Bit) (N : ℕ) :
    (∑ u ∈ Finset.range N, ∑ v ∈ Finset.range N, (f u v + f u (v+1))) =
      (∑ u ∈ Finset.range N, f u 0) + ∑ u ∈ Finset.range N, f u N := by
  simp only [pjTel]
  exact Finset.sum_add_distrib

private theorem pjCols (f : ℕ → ℕ → Bit) (N : ℕ) :
    (∑ u ∈ Finset.range N, ∑ v ∈ Finset.range N, (f u v + f (u+1) v)) =
      (∑ v ∈ Finset.range N, f 0 v) + ∑ v ∈ Finset.range N, f N v := by
  rw [Finset.sum_comm]
  exact pjRows (fun v u => f u v) N

theorem rectangleLaw
    (cell : ∀ a b c d : Plane, Short a b c d →
      cut a b c + cut a b d + cut c d a + cut c d b = flipSum a b c d)
    (D : Drawing) :
    PairLaw D.a D.b (fun i j k => count (D.p i j) D.N (D.a k))
      (fun i j l => count (D.p i j) D.N (D.b l)) := by
  intro i j k l hik hjl
  let p := D.p i j
  let q := D.p k l
  let F := fun u v => cut (p u) (p (u+1)) (q v)
  let G := fun u v => cut (q v) (q (v+1)) (p u)
  let S := fun u v => side (q v - p u)
  let H := fun u v => S u v + S (u+1) v
  have total :
      (∑ u ∈ Finset.range D.N, ∑ v ∈ Finset.range D.N,
        ((F u v + F u (v+1)) + (G u v + G (u+1) v))) =
      ∑ u ∈ Finset.range D.N, ∑ v ∈ Finset.range D.N, (H u v + H u (v+1)) := by
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
    rw [← add_assoc]
    unfold H
    rw [← add_assoc (S u v + S (u+1) v)]
    exact cell _ _ _ _ (D.small i j k l hik.ne hjl u (Finset.mem_range.mp hu)
      v (Finset.mem_range.mp hv))
  have split (f g : ℕ → ℕ → Bit) :
      (∑ u ∈ Finset.range D.N, ∑ v ∈ Finset.range D.N, (f u v + g u v)) =
      (∑ u ∈ Finset.range D.N, ∑ v ∈ Finset.range D.N, f u v) +
      ∑ u ∈ Finset.range D.N, ∑ v ∈ Finset.range D.N, g u v := by
    simp only [Finset.sum_add_distrib]
  rw [split, pjRows F, pjCols G, pjRows H] at total
  unfold H at total
  rw [pjTel (fun u => S u 0), pjTel (fun u => S u D.N)] at total
  simpa only [F, G, S, p, q, D.first, D.last, count, flipSum, add_assoc] using total

end DMN
end

noncomputable section
namespace DMN

private theorem pjBelow {a b : Plane} (h : a 1 < b 1) : side (a-b) = 1 := by
  unfold side
  exact if_pos (Or.inl (by rw [PiLp.sub_apply]; exact sub_neg.mpr h))

private theorem pjAbove {a b : Plane} (h : a 1 < b 1) : side (b-a) = 0 := by
  unfold side
  have hp : 0 < (b-a) 1 := by rw [PiLp.sub_apply]; exact sub_pos.mpr h
  exact if_neg (fun e => e.elim hp.not_gt (fun he => hp.ne' he.1))

theorem sideSwap (a b : Plane) (h : a ≠ b) : side (a-b) + side (b-a) = 1 := by
  rcases lt_trichotomy (a 1) (b 1) with hy | hy | hy
  · rw [pjBelow hy, pjAbove hy, add_zero]
  · have hx : a 0 ≠ b 0 := by
      intro he
      apply h
      apply PiLp.ext
      intro i
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl
      · exact he
      · exact hy
    rcases hx.lt_or_gt with hx | hx <;>
      simp [side, PiLp.sub_apply, hy, sub_neg, hx, hx.not_gt]
  · rw [pjAbove hy, pjBelow hy, zero_add]

-- A strict gap between the two steps in one coordinate.
private def pjBefore (i : Fin 2) (a b c d : Plane) : Prop :=
  a i < c i ∧ a i < d i ∧ b i < c i ∧ b i < d i

private theorem pjGap {a b c d : Plane} {i : Fin 2}
    (h : dist a b + dist c d < c i - a i) : pjBefore i a b c d := by
  have hab := PiLp.dist_apply_le a b i
  have hcd := PiLp.dist_apply_le c d i
  rw [Real.dist_eq, abs_le] at hab hcd
  unfold pjBefore
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

private theorem pjSeparate {a b c d : Plane} (h : Short a b c d) :
    ∃ i : Fin 2, pjBefore i a b c d ∨ pjBefore i c d a b := by
  let H := dist a b + dist c d
  have large : ∃ i : Fin 2, H < dist (a i) (c i) := by
    by_contra! small
    have hH : 0 ≤ H := add_nonneg dist_nonneg dist_nonneg
    have lt : (4 * H) ^ 2 < dist a c ^ 2 :=
      (sq_lt_sq₀ (mul_nonneg (by norm_num) hH) dist_nonneg).mpr h
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two] at lt
    linarith only [lt, sq_nonneg H, pow_le_pow_left₀ dist_nonneg (small 0) 2,
      pow_le_pow_left₀ dist_nonneg (small 1) 2]
  obtain ⟨i, hi⟩ := large
  refine ⟨i, ?_⟩
  rw [Real.dist_eq, lt_abs, neg_sub] at hi
  rcases hi with hi | hi
  · right
    apply pjGap
    rw [add_comm]
    exact hi
  · exact Or.inl (pjGap hi)

private theorem pjOrdered {i : Fin 2} {a b c d : Plane} (h : pjBefore i a b c d) :
    cut a b c + cut a b d + cut c d a + cut c d b = flipSum a b c d := by
  obtain ⟨hac, had, hbc, hbd⟩ := h
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · have hc : ¬ (c 0 < a 0 ∧ c 0 < b 0) := fun h => hac.not_gt h.1
    have hd : ¬ (d 0 < a 0 ∧ d 0 < b 0) := fun h => had.not_gt h.1
    unfold cut flipSum
    rw [if_neg hc, if_neg hd, if_pos (And.intro hac had), if_pos (And.intro hbc hbd),
      zero_add, zero_add]
    ac_rfl
  · have two : (1 : Bit) + 1 = 0 := by decide
    simp only [cut, flipSum, pjBelow hac, pjBelow had, pjBelow hbc, pjBelow hbd,
      pjAbove hac, pjAbove had, pjAbove hbc, pjAbove hbd, two, zero_add, ite_self]

-- Reversing both sides adds two ones, which cancel.
private theorem pjComplement {x y u v : Bit} (h : x + u = 1) (k : y + v = 1) :
    x + y = u + v := by
  have cancel (t : Bit) : t + t = 0 := by
    rw [← two_mul, show (2 : Bit) = 0 by decide, zero_mul]
  calc
    _ = (x + y) + ((u + v) + (u + v)) := by rw [cancel (u + v), add_zero]
    _ = ((x + u) + (y + v)) + (u + v) := by ac_rfl
    _ = _ := by rw [h, k, cancel, zero_add]

theorem cellLaw (swap : ∀ a b : Plane, a ≠ b → side (a-b) + side (b-a) = 1)
    (a b c d : Plane) (h : Short a b c d) :
    cut a b c + cut a b d + cut c d a + cut c d b = flipSum a b c d := by
  obtain ⟨i, hi | hi⟩ := pjSeparate h
  · exact pjOrdered hi
  have rev := pjOrdered hi
  obtain ⟨hca, hcb, hda, hdb⟩ := hi
  have pair (x y : Plane) (hxy : x i < y i) :
      side (y-x) + side (x-y) = 1 :=
    swap y x (fun e => hxy.ne (congrArg (fun z : Plane => z i) e.symm))
  calc
    _ = cut c d a + cut c d b + cut a b c + cut a b d := by ac_rfl
    _ = flipSum c d a b := rev
    _ = (side (a-c) + side (b-c)) + (side (a-d) + side (b-d)) := by
      unfold flipSum
      ac_rfl
    _ = flipSum a b c d := by
      rw [pjComplement (pair c a hca) (pair c b hcb),
        pjComplement (pair d a hda) (pair d b hdb)]
      exact (add_assoc _ _ _).symm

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

theorem noDrawing (D : Drawing) : False := by
  exact parity D.a D.b _ _ (fun i j h => sideSwap _ _ (D.sep i j h))
    (rectangleLaw (cellLaw sideSwap) D)

theorem plane (C : Patch 2) : Isolated C := by
  by_contra h
  obtain ⟨G⟩ := gridExists C (startsMany C h) (fun _ he => cluster C.x C.radius he)
    (fun s N hs hn h1 h2 a ha j => traceExists C s N hs hn h1 h2 a ha j (rayEstimates.1 j))
  obtain ⟨D⟩ := drawGrid G (gridDistances G rayEstimates.2)
  exact noDrawing D

theorem smallIsolation (hn : n ≤ 2) (C : Patch n) : Isolated C := by
  have dims : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases dims with rfl | rfl | rfl
  · exact ⟨1, one_pos, fun _ _ _ _ => PiLp.ext fun i => Fin.elim0 i⟩
  · exact line C noClimb
  · exact plane C

theorem proveHA (A : Problem) : HA A := by
  intro n hn f x a _ ha hx h0 hp hc hm
  obtain ⟨d, t, L, B, m, hd, ht, hL, hB, hM, bd⟩ := shiftedBounds ha hx (A.supports hp hc)
  have base : origin x ∈ box f (A.Subgrad f) x a d t := by
    exact ⟨x, 0, a, by simpa using hd, by simpa using hd, ha, h0, by simp [origin, shift]⟩
  obtain ⟨R, K, hR, hK, hl⟩ := shiftedLift (fun h => A.finite h) (A.moves hm) hd ht hL base bd
  let C : Patch n := ⟨_, x, R, K, L, B, m, hR, hK, hL, hB, hM, base, bd, hl⟩
  exact unshift hd ht C rfl rfl (isolationSuffices C (smallIsolation hn C))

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

theorem OMA.solution : OMA.R_g_dmn_metric_regularity_R1_H2_R1.H1 :=
  DMN.proveHA DMNParent.parentProblem
