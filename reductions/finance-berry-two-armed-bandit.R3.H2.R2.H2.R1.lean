import OMAReductions.R_finance_berry_two_armed_bandit_R3_H2_R2

-- Credit: @iKzN, with OpenAI Codex.
-- Source: the run recursion of @Magicalliuning in #400524.
-- https://github.com/Magicalliuning/math-research-supplements/blob/main/increments/berry/runs.md

/-!
Two pulls reduce to a score comparison using only present and
one-success means. For every horizon, improving an arm raises
its run score and lowers that of its opponent. Hence only a strict
reversal of the clipped scores can matter. For this remaining case
we prove that it suffices to check a rational recursion: a strict
reversal and every strict parameter constraint persist along
approximating sequences. We take limits of the closed inequality.
-/

namespace OMA.R_finance_berry_two_armed_bandit_R3_H2_R2_H2_R1

open Filter Topology

/-- Two remaining pulls. It suffices to compare the current means and the
means after one success. The fresh opponents have equal means. -/
def H1 : Prop :=
  ∀ R : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ,
    (∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → R 0 a b c d = 1) →
    (∀ (N : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d →
      R (N+1) a b c d =
        a/(a+b)*R N (a+1) b c d + (1-a/(a+b))*max (R N a (b+1) c d - R N c d a (b+1)) 0) →
    ∀ a b c d x y u v : ℝ, 0 < a → 0 < b → 0 < c → 0 < d →
      0 < x → 0 < y → 0 < u → 0 < v →
      c/(c+d) = u/(u+v) → a/(a+b) ≤ x/(x+y) →
      (a+1)/(a+1+b) ≤ (x+1)/(x+1+y) → (u+1)/(u+1+v) ≤ (c+1)/(c+1+d) →
      R 2 a b c d - R 2 c d a b ≤ R 2 x y u v - R 2 u v x y

/-- Only rational arithmetic, at least three remaining pulls and a strict
reversal of the clipped scores. The weight denominators have been cleared. -/
def H2 : Prop :=
  ∀ F : ℕ → ℚ → ℚ → ℚ → ℚ → ℚ,
    (∀ a b c d : ℚ, F 0 a b c d = 1) →
    (∀ (N : ℕ) (a b c d : ℚ),
      F (N+1) a b c d =
        a/(a+b)*F N (a+1) b c d + (1-a/(a+b))*max (F N a (b+1) c d - F N c d a (b+1)) 0) →
    ∀ (h i : ℕ) (p s t : ℚ), 3 ≤ h → 0 < i → 0 < p → p < 1 → 0 < s → s < t →
      1 < ((i:ℚ)+1)*(1-p) →
      let a := p*t+i
      let b := (1-p)*t
      let c := p*s+i
      let d := (1-p)*s
      let M := max (F h a (b+1) (p*s) d - F h (p*s) d a (b+1)) 0
      let L := max (F h c (d+1) (p*t) b - F h (p*t) b c (d+1)) 0
      let W := F h (a+1) b (p*s) d
      L < M → s*(t+i)*(M-L) ≤ i*(t-s)*(W-M)

lemma unit_weight {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < a/(a+b) ∧ 0 < 1-a/(a+b) :=
  ⟨by positivity, sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))⟩

lemma mix {x y u v U V : ℝ} (hx : 0 ≤ x) (hx' : 0 ≤ 1-x) (hxy : x ≤ y)
    (hu : u ≤ U) (hv : v ≤ V) (h : V ≤ U) :
    x*u+(1-x)*v ≤ y*U+(1-y)*V := by
  linarith only [mul_le_mul_of_nonneg_left hu hx, mul_le_mul_of_nonneg_left hv hx',
    mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr h)]

lemma run_pos (R : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (z : ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → R 0 a b c d = 1)
    (step : ∀ (N : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d →
      R (N+1) a b c d =
        a/(a+b)*R N (a+1) b c d + (1-a/(a+b))*max (R N a (b+1) c d - R N c d a (b+1)) 0)
    (n : ℕ) (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    0 < R n a b c d := by
  induction n generalizing a with
  | zero => rw [z a b c d ha hb hc hd]; exact one_pos
  | succ n ih =>
    rw [step n a b c d ha hb hc hd]
    obtain ⟨hp,hq⟩ := unit_weight ha hb
    exact add_pos_of_pos_of_nonneg (mul_pos hp (ih _ (by positivity)))
      (mul_nonneg hq.le (le_max_right _ _))

/-- Improving one arm raises its score and lowers the rival's score. -/
lemma order_run (R : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (z : ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → R 0 a b c d = 1)
    (step : ∀ (N : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d →
      R (N+1) a b c d =
        a/(a+b)*R N (a+1) b c d + (1-a/(a+b))*max (R N a (b+1) c d - R N c d a (b+1)) 0)
    (n : ℕ) (a b x y c d : ℝ)
    (ha : 0 < a) (hy : 0 < y) (hc : 0 < c) (hd : 0 < d)
    (ax : a ≤ x) (yb : y ≤ b) :
    R n a b c d ≤ R n x y c d ∧ R n c d x y ≤ R n c d a b := by
  induction n generalizing a b x y c d with
  | zero =>
    have hx := ha.trans_le ax
    have hb := hy.trans_le yb
    rw [z a b c d ha hb hc hd, z x y c d hx hy hc hd,
        z c d x y hc hd hx hy, z c d a b hc hd ha hb]
    exact ⟨le_rfl, le_rfl⟩
  | succ n ih =>
    have hx := ha.trans_le ax
    have hb := hy.trans_le yb
    constructor
    · rw [step n a b c d ha hb hc hd, step n x y c d hx hy hc hd]
      obtain ⟨hp,hq⟩ := unit_weight ha hb
      apply mix hp.le hq.le
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [mul_le_mul ax yb hy.le hx.le]
      · exact (ih (a+1) b (x+1) y c d (by positivity) hy hc hd (by linarith) yb).1
      · have r := ih a (b+1) x (y+1) c d ha (by positivity) hc hd ax (by linarith)
        exact max_le_max (sub_le_sub r.1 r.2) le_rfl
      · have r := ih x (y+1) (x+1) y c d hx hy hc hd (by linarith) (by linarith)
        exact max_le ((sub_le_self _ (run_pos R z step n c d x (y+1) hc hd hx
          (by positivity)).le).trans r.1) (run_pos R z step n (x+1) y c d (by positivity) hy hc hd).le
    · rw [step n c d x y hc hd hx hy, step n c d a b hc hd ha hb]
      obtain ⟨hp,hq⟩ := unit_weight hc hd
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (ih a b x y (c+1) d ha hy (by positivity) hd ax yb).2 hp.le
      · have r := ih a b x y c (d+1) ha hy hc (by positivity) ax yb
        exact mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub r.2 r.1) le_rfl) hq.le

/-- The rational recursion is total. Only the limiting parameters
need to be positive, so no finite prefix has to be trimmed. -/
lemma run_limit (R : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (z : ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → R 0 a b c d = 1)
    (step : ∀ (N : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d →
      R (N+1) a b c d =
        a/(a+b)*R N (a+1) b c d + (1-a/(a+b))*max (R N a (b+1) c d - R N c d a (b+1)) 0)
    (F : ℕ → ℚ → ℚ → ℚ → ℚ → ℚ)
    (base : ∀ a b c d : ℚ, F 0 a b c d = 1)
    (recF : ∀ (N : ℕ) (a b c d : ℚ),
      F (N+1) a b c d =
        a/(a+b)*F N (a+1) b c d + (1-a/(a+b))*max (F N a (b+1) c d - F N c d a (b+1)) 0)
    (n : ℕ) {a b c d : ℝ} {A B C D : ℕ → ℚ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ta : Tendsto (fun j => (A j : ℝ)) atTop (𝓝 a))
    (tb : Tendsto (fun j => (B j : ℝ)) atTop (𝓝 b))
    (tc : Tendsto (fun j => (C j : ℝ)) atTop (𝓝 c))
    (td : Tendsto (fun j => (D j : ℝ)) atTop (𝓝 d)) :
    Tendsto (fun j => (F n (A j) (B j) (C j) (D j) : ℝ)) atTop (𝓝 (R n a b c d)) := by
  induction n generalizing a b c d A B C D with
  | zero =>
    simp only [base, Rat.cast_one, z a b c d ha hb hc hd]
    exact tendsto_const_nhds
  | succ n ih =>
    have ta' : Tendsto (fun j => ((A j + 1 : ℚ) : ℝ)) atTop (𝓝 (a+1)) := by
      simpa only [Rat.cast_add, Rat.cast_one] using ta.add (tendsto_const_nhds (x := (1:ℝ)))
    have tb' : Tendsto (fun j => ((B j + 1 : ℚ) : ℝ)) atTop (𝓝 (b+1)) := by
      simpa only [Rat.cast_add, Rat.cast_one] using tb.add (tendsto_const_nhds (x := (1:ℝ)))
    have h₁ := ih (a := a+1) (A := fun j => A j+1) (by positivity) hb hc hd ta' tb tc td
    have h₂ := ih (b := b+1) (B := fun j => B j+1) ha (by positivity) hc hd ta tb' tc td
    have h₃ := ih (d := b+1) (D := fun j => B j+1) hc hd ha (by positivity) tc td ta tb'
    have hq := ta.div (ta.add tb) (by positivity : a+b ≠ 0)
    rw [step n a b c d ha hb hc hd]
    simp only [recF, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_sub,
      Rat.cast_one, Rat.cast_max, Rat.cast_zero]
    exact (hq.mul h₁).add (((tendsto_const_nhds (x := (1:ℝ))).sub hq).mul
      ((h₂.sub h₃).max tendsto_const_nhds))

lemma rational_seq (x : ℝ) : ∃ f : ℕ → ℚ, Tendsto (fun j => (f j : ℝ)) atTop (𝓝 x) := by
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast x)
  choose f hf using hu
  exact ⟨f, by simpa only [hf] using ht⟩

set_option maxHeartbeats 1500000 in
lemma transfer (grid : H2) (R : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (z : ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → R 0 a b c d = 1)
    (step : ∀ (N : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d →
      R (N+1) a b c d =
        a/(a+b)*R N (a+1) b c d + (1-a/(a+b))*max (R N a (b+1) c d - R N c d a (b+1)) 0)
    (h i : ℕ) (p s t : ℝ) (hh : 3 ≤ h) (hi : 0 < i)
    (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s) (hst : s < t)
    (hpi : 1 < ((i:ℝ)+1)*(1-p)) :
    let a := p*t+i
    let b := (1-p)*t
    let c := p*s+i
    let d := (1-p)*s
    let M := max (R h a (b+1) (p*s) d - R h (p*s) d a (b+1)) 0
    let L := max (R h c (d+1) (p*t) b - R h (p*t) b c (d+1)) 0
    let W := R h (a+1) b (p*s) d
    L < M → s*(t+i)*(M-L) ≤ i*(t-s)*(W-M) := by
  intro a b c d M L W rev
  let F := Nat.rec (motive := fun _ => ℚ → ℚ → ℚ → ℚ → ℚ)
    (fun _ _ _ _ => 1)
    (fun _ f a b c d => a/(a+b)*f (a+1) b c d +
      (1-a/(a+b))*max (f a (b+1) c d - f c d a (b+1)) 0)
  have lim := @run_limit R z step F (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) h
  have cmp := grid F (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) h i
  obtain ⟨P,tP⟩ := rational_seq p
  obtain ⟨S,tS⟩ := rational_seq s
  obtain ⟨T,tT⟩ := rational_seq t
  let A := fun j => P j*T j+i
  let B := fun j => (1-P j)*T j
  let C := fun j => P j*S j+i
  let D := fun j => (1-P j)*S j
  let m := fun j => max (F h (A j) (B j+1) (P j*S j) (D j) -
    F h (P j*S j) (D j) (A j) (B j+1)) 0
  let l := fun j => max (F h (C j) (D j+1) (P j*T j) (B j) -
    F h (P j*T j) (B j) (C j) (D j+1)) 0
  let w := fun j => F h (A j+1) (B j) (P j*S j) (D j)
  have one : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have ti : Tendsto (fun _ : ℕ => (i:ℝ)) atTop (𝓝 i) := tendsto_const_nhds
  have tA : Tendsto (fun j => (A j : ℝ)) atTop (𝓝 a) := by
    simpa only [A, a, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast] using (tP.mul tT).add ti
  have tB : Tendsto (fun j => (B j : ℝ)) atTop (𝓝 b) := by
    simpa only [B, b, Rat.cast_mul, Rat.cast_sub, Rat.cast_one] using (one.sub tP).mul tT
  have tC : Tendsto (fun j => (C j : ℝ)) atTop (𝓝 c) := by
    simpa only [C, c, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast] using (tP.mul tS).add ti
  have tD : Tendsto (fun j => (D j : ℝ)) atTop (𝓝 d) := by
    simpa only [D, d, Rat.cast_mul, Rat.cast_sub, Rat.cast_one] using (one.sub tP).mul tS
  have tPS : Tendsto (fun j => ((P j*S j:ℚ):ℝ)) atTop (𝓝 (p*s)) := by
    simpa only [Rat.cast_mul] using tP.mul tS
  have tPT : Tendsto (fun j => ((P j*T j:ℚ):ℝ)) atTop (𝓝 (p*t)) := by
    simpa only [Rat.cast_mul] using tP.mul tT
  have tA' : Tendsto (fun j => ((A j+1:ℚ):ℝ)) atTop (𝓝 (a+1)) := by
    simpa only [Rat.cast_add, Rat.cast_one] using tA.add one
  have tB' : Tendsto (fun j => ((B j+1:ℚ):ℝ)) atTop (𝓝 (b+1)) := by
    simpa only [Rat.cast_add, Rat.cast_one] using tB.add one
  have tD' : Tendsto (fun j => ((D j+1:ℚ):ℝ)) atTop (𝓝 (d+1)) := by
    simpa only [Rat.cast_add, Rat.cast_one] using tD.add one
  have ht := hs.trans hst
  have hq := sub_pos.mpr hp1
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := mul_pos hq ht
  have hc : 0 < c := by unfold c; positivity
  have hd : 0 < d := mul_pos hq hs
  have tm : Tendsto (fun j => (m j : ℝ)) atTop (𝓝 M) := by
    simp only [m, Rat.cast_max, Rat.cast_sub, Rat.cast_zero]
    exact ((@lim a (b+1) (p*s) d A (fun j => B j+1) (fun j => P j*S j) D
      ha (by positivity) (by positivity) hd tA tB' tPS tD).sub
      (@lim (p*s) d a (b+1) (fun j => P j*S j) D A (fun j => B j+1)
        (by positivity) hd ha (by positivity) tPS tD tA tB')).max tendsto_const_nhds
  have tl : Tendsto (fun j => (l j : ℝ)) atTop (𝓝 L) := by
    simp only [l, Rat.cast_max, Rat.cast_sub, Rat.cast_zero]
    exact ((@lim c (d+1) (p*t) b C (fun j => D j+1) (fun j => P j*T j) B
      hc (by positivity) (by positivity) hb tC tD' tPT tB).sub
      (@lim (p*t) b c (d+1) (fun j => P j*T j) B C (fun j => D j+1)
        (by positivity) hb hc (by positivity) tPT tB tC tD')).max tendsto_const_nhds
  have tw :=
    @lim (a+1) b (p*s) d (fun j => A j+1) B (fun j => P j*S j) D
      (by positivity) hb (by positivity) hd tA' tB tPS tD
  apply le_of_tendsto_of_tendsto ((tS.mul (tT.add ti)).mul (tm.sub tl))
    ((ti.mul (tT.sub tS)).mul (tw.sub tm))
  filter_upwards [tP.eventually_const_lt hp, tP.eventually_lt_const hp1,
    tS.eventually_const_lt hs, tS.eventually_lt tT hst, tl.eventually_lt tm rev,
    ((ti.add one).mul (one.sub tP)).eventually_const_lt hpi] with j j₁ j₂ j₃ j₄ j₅ j₆
  have hj : S j*(T j+i)*(m j-l j) ≤ (i:ℚ)*(T j-S j)*(w j-m j) :=
    cmp (P j) (S j) (T j) hh hi (by exact_mod_cast j₁) (by exact_mod_cast j₂)
      (by exact_mod_cast j₃) (by exact_mod_cast j₄) (by exact_mod_cast j₆)
      (show l j < m j by exact_mod_cast j₅)
  exact_mod_cast hj

lemma tilt {s t p k r : ℝ} (hs : 0 < s) (hst : s < t)
    (hk : 0 ≤ k) (hr : 0 ≤ r) (h : 0 ≤ k-p*(k+r)) :
    (p*t+k)/(p*t+k+((1-p)*t+r)) ≤ (p*s+k)/(p*s+k+((1-p)*s+r)) := by
  have ht := hs.trans hst
  rw [show p*t+k+((1-p)*t+r) = t+k+r by ring,
      show p*s+k+((1-p)*s+r) = s+k+r by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr hst.le) h]

lemma clear_weights {p s t i M L W : ℝ} (hp : p < 1) (hs : 0 < s)
    (ht : 0 < t) (hi : 0 < i)
    (h : s*(t+i)*(M-L) ≤ i*(t-s)*(W-M)) :
    (1-(p*s+i)/(p*s+i+(1-p)*s))*(M-L) ≤
      ((p*s+i)/(p*s+i+(1-p)*s)-(p*t+i)/(p*t+i+(1-p)*t))*(W-M) := by
  rw [show p*s+i+(1-p)*s = s+i by ring, show p*t+i+(1-p)*t = t+i by ring]
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr h)]

lemma two_pulls (short : H1) (R : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (z : ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → R 0 a b c d = 1)
    (step : ∀ (N : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d →
      R (N+1) a b c d =
        a/(a+b)*R N (a+1) b c d + (1-a/(a+b))*max (R N a (b+1) c d - R N c d a (b+1)) 0)
    (i : ℕ) (p s t : ℝ) (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s)
    (hst : s < t) (hpi : 1 < ((i:ℝ)+1)*(1-p)) :
    let a := p*t+i
    let b := (1-p)*t
    let c := p*s+i
    let d := (1-p)*s
    max (R 2 a (b+1) (p*s) d - R 2 (p*s) d a (b+1)) 0 ≤
      max (R 2 c (d+1) (p*t) b - R 2 (p*t) b c (d+1)) 0 := by
  intro a b c d
  have ht := hs.trans hst
  have hq := sub_pos.mpr hp1
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := mul_pos hq ht
  have hc : 0 < c := by unfold c; positivity
  have hd : 0 < d := mul_pos hq hs
  refine max_le_max (short R z step a (b+1) (p*s) d c (d+1) (p*t) b
    ha (by positivity) (by positivity) hd hc (by positivity) (by positivity) hb ?_ ?_ ?_ ?_) le_rfl
  · rw [show p*s+d=s by unfold d; ring, show p*t+b=t by unfold b; ring,
        mul_div_cancel_right₀ _ hs.ne', mul_div_cancel_right₀ _ ht.ne']
  · exact tilt hs hst (Nat.cast_nonneg i) zero_le_one (by linarith)
  · unfold a c
    rw [add_assoc (p*t), add_assoc (p*s)]
    exact tilt hs hst (by positivity) zero_le_one (by linarith)
  · simpa only [add_zero] using
      (tilt (p := p) (k := 1) (r := 0) hs hst zero_le_one le_rfl (by linarith))

theorem main : H1 → H2 → OMA.R_finance_berry_two_armed_bandit_R3_H2_R2.H2 := by
  intro short grid R z step h i p s t hh hi hp hp1 hs hst hpi a b c d M L W _
  have ht := hs.trans hst
  have hq := sub_pos.mpr hp1
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := mul_pos hq ht
  have hd : 0 < d := mul_pos hq hs
  have hi' : 0 < (i:ℝ) := by exact_mod_cast hi
  apply clear_weights hp1 hs ht hi'
  rcases le_or_gt M L with ordered | rev
  · have win : M ≤ W := by
      have m := order_run R z step h a (b+1) (a+1) b (p*s) d
        ha hb (by positivity) hd (by linarith) (by linarith)
      exact max_le ((sub_le_self _ (run_pos R z step h (p*s) d a (b+1)
        (by positivity) hd ha (by positivity)).le).trans m.1)
        (run_pos R z step h (a+1) b (p*s) d (by positivity) hb (by positivity) hd).le
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr ordered)).trans
      (mul_nonneg (mul_nonneg hi'.le (sub_nonneg.mpr hst.le)) (sub_nonneg.mpr win))
  · rcases eq_or_lt_of_le hh with eq | big
    · subst h
      exact ((two_pulls short R z step i p s t hp hp1 hs hst hpi).not_gt rev).elim
    · exact transfer grid R z step h i p s t big hi hp hp1 hs hst hpi rev

end OMA.R_finance_berry_two_armed_bandit_R3_H2_R2_H2_R1
