import OMAReductions.R_finance_berry_two_armed_bandit_R3_H2_R1_H2_R3

-- Source: D. A. Berry (1972), Conjecture B, step H2 of Liuning Peng's #408779.
-- https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html
-- Credit: @JonRad2001 (Jonathan Radeck, project owner), proof developed with OpenAI Codex.
-- Adapted from our Lean proofs, first published earlier today under Apache 2.0:
-- https://github.com/JonRad2001/berry-conjecture-b/tree/b187728ee830a6e9922e654e549bfd788c672156/BerryB
-- The record comparison builds on @Magicalliuning (Liuning Peng)'s work on two
-- successes and concentration gaps, our #405248, and the one-failure approach of
-- @PythonProgrammer77. Exchange and order in R3 by @JasonZhu314 after @TommyMaHaoKun.
-- https://github.com/Magicalliuning/math-research-supplements/tree/main/increments/berry

/-!
For positive real beta shapes write s for total mass and p for the mean.
G n is the signed advantage with n further trials after the current pull.
The induction proves Berry's comparison up to n+s X-s Y ≤ 2 floor(1/p Y)+5.
The key invariant Reserve bounds the opponent's expected negative part by
the first success term plus a multiple of the loss after a failure.
When that loss vanishes, this pays for the isolated success in H2.
All smaller horizons used in the induction are supplied explicitly.
-/

namespace BerryUniform
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (exchange monotone_gap swap_gap avg_le equal_actions swap_value)
noncomputable section

/- A single failure in Berry's finite-horizon Bernoulli bandit.
   The exchange identity and coordinate comparison are imported from
   OMA reduction R3 by @JasonZhu314, following @TommyMaHaoKun. -/

structure Arm where
  a : ℝ
  b : ℝ
  ha : 0 < a
  hb : 0 < b

def s (A : Arm) : ℝ := A.a + A.b
def p (A : Arm) : ℝ := A.a / s A
def W (A : Arm) : Arm := ⟨A.a + 1, A.b, add_pos A.ha one_pos, A.hb⟩
def D (A : Arm) : Arm := ⟨A.a, A.b + 1, A.ha, add_pos A.hb one_pos⟩

lemma s_pos (A : Arm) : 0 < s A := add_pos A.ha A.hb
lemma p_pos (A : Arm) : 0 < p A := div_pos A.ha (s_pos A)
lemma p_lt (A : Arm) : p A < 1 := (div_lt_one (s_pos A)).mpr (lt_add_of_pos_right _ A.hb)
lemma p_nonneg (A : Arm) : 0 ≤ p A := (p_pos A).le
lemma q_pos (A : Arm) : 0 < 1-p A := sub_pos.mpr (p_lt A)
lemma q_nonneg (A : Arm) : 0 ≤ 1-p A := (q_pos A).le
lemma sW (A : Arm) : s (W A) = s A + 1 := by unfold s W; dsimp; ring
lemma sD (A : Arm) : s (D A) = s A + 1 := by unfold s D; dsimp; ring
lemma pW (A : Arm) : p (W A) = (A.a+1)/(s A+1) := by unfold p; rw [sW]; rfl
lemma pD (A : Arm) : p (D A) = A.a/(s A+1) := by unfold p; rw [sD]; rfl
lemma ps (A : Arm) : p A * s A = A.a := div_mul_cancel₀ _ (s_pos A).ne'
lemma qeq (A : Arm) : A.b / (A.a + A.b) = 1 - p A := by
  have ha := A.ha
  have hb := A.hb
  unfold p s
  field_simp
  ring

lemma pD_lt (A : Arm) : p (D A) < p A := by
  rw [pD]
  exact div_lt_div_of_pos_left A.ha (s_pos A) (lt_add_of_pos_right _ one_pos)

lemma p_ltW (A : Arm) : p A < p (W A) := by
  rw [pW]
  have hs := s_pos A
  unfold p
  rw [div_lt_div_iff₀ hs (by positivity)]
  have h : A.a < s A := lt_add_of_pos_right _ A.hb
  linarith only [h]

lemma p_avg (A : Arm) : p A*p (W A)+(1-p A)*p (D A) = p A := by
  rw [pW,pD]
  have hs := s_pos A
  unfold p
  field_simp
  ring

def G (n : ℕ) (A B : Arm) : ℝ :=
  pullFirst n A.a A.b B.a B.b - pullSecond n A.a A.b B.a B.b

def J (n : ℕ) (A B : Arm) : ℝ := max (G n A B) 0
def F (n : ℕ) (A B : Arm) : ℝ := max (-G n A B) 0

def posAvg (n : ℕ) (A B : Arm) : ℝ :=
  p A * J n (W A) B + (1-p A) * J n (D A) B
def negAvg (n : ℕ) (A B : Arm) : ℝ :=
  p B * F n A (W B) + (1-p B) * F n A (D B)

lemma G_zero (A B : Arm) : G 0 A B = p A - p B := by
  simp [G, pullFirst, pullSecond, value, p, s]

lemma G_succ (n : ℕ) (A B : Arm) :
    G (n+1) A B = posAvg n A B - negAvg n A B := by
  unfold G
  rw [exchange n _ _ _ _ (s_pos A) (s_pos B)]
  dsimp only
  rw [qeq A,qeq B]
  rfl

lemma G_swap (n : ℕ) (A B : Arm) : G n A B = -G n B A :=
  swap_gap n A.a A.b B.a B.b

lemma F_swap (n : ℕ) (A B : Arm) : F n A B = J n B A := by
  unfold F J
  rw [G_swap,neg_neg]

lemma G_mono (n : ℕ) {A C : Arm} (B : Arm) (ha : A.a ≤ C.a) (hb : C.b ≤ A.b) :
    G n A B ≤ G n C B :=
  monotone_gap n A.a A.b C.a C.b B.a B.b A.ha C.hb B.ha B.hb ha hb

lemma G_anti (n : ℕ) (A : Arm) {B C : Arm} (ha : B.a ≤ C.a) (hb : C.b ≤ B.b) :
    G n A C ≤ G n A B := by
  rw [G_swap n A C, G_swap n A B]
  exact neg_le_neg (G_mono n A ha hb)

lemma G_order (n : ℕ) (A B : Arm) : G n (D A) B ≤ G n (W A) B :=
  G_mono n B (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_right zero_le_one)

lemma J_nonneg (n : ℕ) (A B : Arm) : 0 ≤ J n A B := le_max_right _ _
lemma F_nonneg (n : ℕ) (A B : Arm) : 0 ≤ F n A B := le_max_right _ _
lemma J_order (n : ℕ) (A B : Arm) : J n (D A) B ≤ J n (W A) B :=
  max_le_max_right _ (G_order n A B)
lemma F_order (n : ℕ) (A B : Arm) : F n (W A) B ≤ F n (D A) B :=
  max_le_max_right _ (neg_le_neg (G_order n A B))
lemma J_eq (n : ℕ) {A B : Arm} (h : 0 ≤ G n A B) : J n A B = G n A B :=
  max_eq_left h
lemma F_eq (n : ℕ) {A B : Arm} (h : 0 ≤ G n A B) : F n A B = 0 :=
  max_eq_right (neg_nonpos.mpr h)

lemma F_J (n : ℕ) (A B : Arm) : F n A B = J n A B - G n A B := by
  unfold F J
  rcases le_total (G n A B) 0 with h|h
  · rw [max_eq_left (neg_nonneg.mpr h), max_eq_right h,zero_sub]
  · rw [max_eq_right (neg_nonpos.mpr h), max_eq_left h,sub_self]

lemma F_succ (n : ℕ) (A B : Arm) :
    F (n+1) A B = negAvg n A B - posAvg n A B + J (n+1) A B := by
  rw [F_J,G_succ]
  ring

lemma F_cost (n : ℕ) (A B : Arm) : p B * F n A (W B) ≤ negAvg n A B :=
  le_add_of_nonneg_right (mul_nonneg (q_nonneg B) (F_nonneg n _ _))
end
end BerryUniform

namespace BerryUniform
noncomputable section

lemma p_coord {A C : Arm} (ha : A.a ≤ C.a) (hb : C.b ≤ A.b) : p A ≤ p C := by
  unfold p
  apply (div_le_div_iff₀ (s_pos A) (s_pos C)).mpr
  unfold s
  nlinarith only [mul_le_mul_of_nonneg_left hb A.ha.le,
    mul_le_mul_of_nonneg_right ha A.hb.le]

def gain (m : ℕ) (A B : Arm) : Prop :=
  (1-p A) * J m (D A) B ≤ J (m+1) A B

lemma gain_weak {m : ℕ} {A B : Arm} (h : G m (D A) B ≤ 0) : gain m A B := by
  unfold gain
  rw [show J m (D A) B = 0 from max_eq_right h,mul_zero]
  exact J_nonneg _ _ _

lemma gain_cost {m : ℕ} {A B : Arm} (h : gain m A B) (hg : 0 < G m (D A) B) :
    negAvg m A B ≤ p A * J m (W A) B := by
  unfold gain at h
  have hp : 0 < J m (D A) B := hg.trans_le (le_max_left _ _)
  have hJ := lt_of_lt_of_le (mul_pos (q_pos A) hp) h
  have hG : 0 < G (m+1) A B := by
    by_contra! hG
    exact hJ.not_ge (max_le hG le_rfl)
  rw [J_eq (m+1) hG.le,G_succ] at h
  unfold posAvg at h
  linarith only [h]

lemma lower_arm {A B : Arm} (h : p B ≤ p A) :
    ∃ C : Arm, s C = s A ∧ p C = p B ∧ C.a ≤ A.a ∧ A.b ≤ C.b := by
  let C : Arm := ⟨p B*s A,(1-p B)*s A,
    mul_pos (p_pos B) (s_pos A),mul_pos (q_pos B) (s_pos A)⟩
  have hs : s C = s A := by
    change p B*s A+(1-p B)*s A = s A
    ring
  have he : p C = p B := by
    unfold p at ⊢
    rw [hs]
    exact mul_div_cancel_right₀ (p B) (s_pos A).ne'
  have ha : C.a ≤ A.a := (mul_le_mul_of_nonneg_right h (s_pos A).le).trans_eq (ps A)
  refine ⟨C,hs,he,ha,?_⟩
  unfold s at hs
  linarith only [hs,ha]

end
end BerryUniform

namespace BerryUniform.Minimum

open OMA.S_finance_berry_two_armed_bandit

noncomputable section

variable {A C X Y : Arm} {n : ℕ} {ε : ℝ}

lemma shape_le (h : p A ≤ p C) (hs : s A ≤ s C) : A.a ≤ C.a := by
  rw [← ps A, ← ps C]
  exact mul_le_mul h hs (s_pos A).le (p_nonneg C)

/-- Lesser of the two expectations in the exchange identity. -/
def shared (n : ℕ) (C Y : Arm) : ℝ := min (posAvg n C Y) (negAvg n C Y)

lemma shared_eq (n : ℕ) (C Y : Arm) :
    shared n C Y = negAvg n C Y - F (n+1) C Y := by
  rw [shared,F,G_succ]
  rcases le_total (posAvg n C Y) (negAvg n C Y) with h|h
  · rw [min_eq_left h,max_eq_left (neg_nonneg.mpr (sub_nonpos.mpr h))]
    ring
  · rw [min_eq_right h,max_eq_right (neg_nonpos.mpr (sub_nonneg.mpr h)),sub_zero]

lemma neg_swap (n : ℕ) (C Y : Arm) : negAvg n C Y = posAvg n Y C := by
  rw [negAvg,posAvg,F_swap,F_swap]

lemma shared_symm (n : ℕ) (C Y : Arm) : shared n C Y = shared n Y C := by
  rw [shared,shared,neg_swap,neg_swap,min_comm]

lemma same (he : p A = p C) (hs : s A = s C) : A = C := by
  have ha : A.a = C.a := by rw [← ps A,he,hs,ps]
  have hb : A.b = C.b := by unfold s at hs; linarith only [hs,ha]
  cases A
  cases C
  congr

end
end BerryUniform.Minimum

/-! Positive parts at adjacent counts with an affine denominator. -/

namespace BerryUniform.Contact
noncomputable section

variable {A B Z : Arm} {n N : ℕ} {r : ℝ}

lemma price_order (n : ℕ) (A B : Arm) :
    negAvg n (W A) B ≤ negAvg n (D A) B :=
  add_le_add (mul_le_mul_of_nonneg_left (F_order _ _ _) (p_nonneg B))
    (mul_le_mul_of_nonneg_left (F_order _ _ _) (q_nonneg B))

lemma cost_nonneg (n : ℕ) (A B : Arm) : 0 ≤ negAvg n A B :=
  add_nonneg (mul_nonneg (p_nonneg B) (F_nonneg _ _ _))
    (mul_nonneg (q_nonneg B) (F_nonneg _ _ _))

lemma clip_ratio {d x y : ℝ} (hd : 0 < d) (h : (d+1)*x ≤ d*y) :
    (d+1)*max x 0 ≤ d*max y 0 := by
  rcases le_total x 0 with ht|ht
  · rw [max_eq_right ht,mul_zero]
    exact mul_nonneg hd.le (le_max_right _ _)
  · rw [max_eq_left ht]
    exact h.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hd.le)

/-- Both pairs share a child. Compare the averages without division. -/
lemma ratio_algebra {x z d l u v w : ℝ} (hd : 0 < d) (hl : 0 < l)
    (hx : x ≤ 1) (hz : 0 ≤ z)
    (he : (d+1)*(l+x) = d*(l+1+z))
    (h₁ : (l+1)*u ≤ l*v) (h₂ : (l+2)*v ≤ (l+1)*w) :
    (d+1)*(x*v+(1-x)*u) ≤ d*(z*w+(1-z)*v) := by
  have hh : (l+1)*(x*v+(1-x)*u) ≤ (l+x)*v := by
    linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hx)]
  have hi : (l+1+z)*v ≤ (l+1)*(z*w+(1-z)*v) := by
    linarith only [mul_le_mul_of_nonneg_left h₂ hz]
  apply le_of_mul_le_mul_left _ (show 0 < l+1 by positivity)
  have he' := congrArg (· * v) he
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ d+1 by positivity),
    mul_le_mul_of_nonneg_left hi hd.le,he']

def level (r : ℝ) (U : Arm) : ℝ := U.a - r*(s U+1)

/-- If the lower member has zero positive part at the threshold,
the ratio is nondecreasing above the threshold. -/
lemma adjacent_time (hy : r ≤ p B)
    (hstop : ∀ i k : ℕ, i+k = n → ∀ U : Arm, A.a ≤ U.a → s U = s A + k →
      level r U ≤ r → J i (D U) B = 0)
    (hpos : 0 < level r A) :
    (level r A+1)*J n (D A) B ≤ level r A*J n (W A) B := by
  induction n generalizing A with
  | zero =>
    rw [J,J,G_zero,G_zero]
    apply clip_ratio hpos
    have hh : (level r A+1)*p (D A) - level r A*p (W A) = r := by
      have := s_pos A
      rw [pD,pW,level]
      field_simp
      ring
    linarith only [hh,hy]
  | succ n ih =>
    rcases le_or_gt (level r A) r with h|h
    · rw [hstop _ 0 rfl _ le_rfl (by simp) h,mul_zero]
      exact mul_nonneg hpos.le (J_nonneg _ _ _)
    have hd : level r (D A) = level r A - r := by
      rw [level,level,sD]
      change A.a - _ = _
      ring
    have hw : level r (W A) = level r A - r + 1 := by
      rw [level,level,sW]
      change A.a+1 - _ = _
      ring
    have ihd := ih (A:=D A) (fun i k hi U eu es =>
      hstop i (k+1) (by omega) U (le_trans (show A.a ≤ (D A).a from le_rfl) eu)
      (by rw [es,sD];push_cast;ring)) (by rw [hd]; exact sub_pos.mpr h)
    have ihw := ih (A:=W A) (fun i k hi U eu es =>
      hstop i (k+1) (by omega) U (le_trans (show A.a ≤ (W A).a from le_add_of_nonneg_right zero_le_one) eu)
      (by rw [es,sW];push_cast;ring)) (by rw [hw]; linarith only [h])
    rw [hd] at ihd
    rw [hw,show level r A-r+1+1 = level r A-r+2 by ring] at ihw
    have he : (level r A+1)*(level r A-r+p (D A)) =
        level r A*(level r A-r+1+p (W A)) := by
      have := s_pos A
      rw [pD,pW,level]
      field_simp
      ring
    have ha : (level r A+1)*posAvg n (D A) B ≤ level r A*posAvg n (W A) B :=
      ratio_algebra hpos (sub_pos.mpr h) (p_lt _).le (p_nonneg _) he ihd ihw
    rw [J,J,G_succ,G_succ]
    apply clip_ratio hpos
    linarith only [ha,cost_nonneg n (D A) B,
      mul_le_mul_of_nonneg_left (price_order n A B) hpos.le]

end
end BerryUniform.Contact

/-!
The one-arm potential after a failure, with no bound on the success
shape. This version is used only along histories that stay within
the current induction range.
-/

namespace BerryUniform.Shift
noncomputable section

open OMA.R_finance_berry_two_armed_bandit_R3 (avg_le)
variable {A B C : Arm} {m n : ℕ}

def Reserve (m : ℕ) (A B : Arm) : Prop :=
  negAvg m A B ≤ p A * G m (W A) B + (1+p A)*F m (D A) B

lemma Reserve.gain' (h : Reserve m A B) : gain m A B := by
  rcases le_or_gt (G m (D A) B) 0 with g|g
  · exact gain_weak g
  unfold Reserve at h
  rw [F_eq m g.le,mul_zero,add_zero] at h
  unfold gain
  refine le_trans ?_ (show G (m+1) A B ≤ J (m+1) A B from le_max_left _ _)
  rw [G_succ,posAvg]
  linarith only [h,mul_le_mul_of_nonneg_left
    (show G m (W A) B ≤ J m (W A) B from le_max_left _ _) (p_nonneg A)]

lemma Reserve.cost (h : Reserve m A B) :
    F (m+1) A B ≤ (1+p A)*F m (D A) B - p A * F m (W A) B := by
  unfold Reserve at h
  rw [F,F_J m (W A),G_succ,posAvg]
  refine max_le ?_ ?_
  · linarith only [h,mul_nonneg (q_nonneg A) (J_nonneg m (D A) B)]
  · rw [← F_J]
    linarith only [mul_le_mul_of_nonneg_left (F_order m A B) (p_nonneg A),
      F_nonneg m (D A) B]

/-- Every outcome satisfies the same bound at the bottom of the tree.
The mass and the success count need not be integers. -/
lemma floor_mean (ha : A.a ≤ B.a) (hq : p (D A) ≤ p B) :
    2*p (D A) - p A ≤ p (D B) := by
  have hs := s_pos A
  have ht := s_pos B
  rcases le_total (s B) (s A) with ht'|ht'
  · have h : p (D A) ≤ p (D B) := by
      rw [pD,pD]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact mul_le_mul ha (add_le_add_left ht' 1) (by positivity) B.ha.le
    linarith only [h,pD_lt A]
  have h : p (D A)*s A / (s A+1) ≤ p (D B) := by
    rw [pD B,div_le_div_iff₀ (by positivity) (by positivity),← ps B]
    linarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hq ht.le) (show 0 ≤ s A+1 by positivity),
      mul_le_mul_of_nonneg_left ht' (p_nonneg (D A))]
  have e : p (D A)*(s A+1) = p A*s A := by rw [← sD,ps,ps]; rfl
  refine le_trans ?_ h
  rw [le_div_iff₀ (by positivity)]
  linarith only [e,pD_lt A]

lemma initial (ha : A.a ≤ B.a) (hq : p (D A) ≤ p B) :
    Reserve 0 A B := by
  have hh (C : Arm) (hm : p (D B) ≤ p C) :
      F 0 A C ≤ p C + p A - 2*p (D A) := by
    rw [F,G_zero]
    exact max_le (by linarith only [pD_lt A]) (by linarith only [floor_mean ha hq,hm])
  have hg : negAvg 0 A B ≤ p B + p A - 2*p (D A) := by
    rw [negAvg]
    linarith only [p_avg B,
      mul_le_mul_of_nonneg_left (hh (W B) ((pD_lt B).le.trans (p_ltW B).le)) (p_nonneg B),
      mul_le_mul_of_nonneg_left (hh (D B) le_rfl) (q_nonneg B)]
  rw [Reserve,F,G_zero,G_zero,neg_sub,max_eq_left (sub_nonneg.mpr hq)]
  linarith only [hg,p_avg A]

lemma step (hd : Reserve m (D A) B) (hw : Reserve m A (W B))
    (hf : Reserve m A (D B))
    (hq : 2*J m (D (W A)) B ≤ J m (W (W A)) B) :
    Reserve (m+1) A B := by
  have hc : negAvg (m+1) A B ≤
      (1+p A)*negAvg m (D A) B - p A * negAvg m (W A) B := by
    unfold negAvg
    linarith only [mul_le_mul_of_nonneg_left hw.cost (p_nonneg B),
      mul_le_mul_of_nonneg_left hf.cost (q_nonneg B)]
  have he : ((1+p A)*p (D A) - p A*(1-p (W A)))*J m (D (W A)) B ≤
      p A * p (W A)*J m (W (W A)) B := by
    have hh := mul_le_mul_of_nonneg_left hq (mul_nonneg (p_nonneg A) (p_nonneg (W A)))
    linarith only [hh,congrArg (· * J m (D (W A)) B) (p_avg A),
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((pD_lt A).le.trans (p_ltW A).le) (p_nonneg A))
          (J_nonneg m (D (W A)) B)]
  have hi := hd.gain'
  unfold gain at hi
  rw [Reserve,F_succ,G_succ,posAvg,posAvg,show W (D A) = D (W A) by rfl]
  linarith only [hc,he,mul_le_mul_of_nonneg_left hi (add_nonneg zero_le_one (p_nonneg A))]

lemma price_mono (m : ℕ) (A : Arm) (ha : B.a ≤ C.a) (hb : C.b ≤ B.b) :
    negAvg m A B ≤ negAvg m A C := by
  apply avg_le (p_nonneg B) (p_lt B).le (p_coord ha hb)
  · exact max_le_max_right _ (neg_le_neg (G_anti m A (B:=W B) (C:=W C)
      (add_le_add_left ha 1) hb))
  · exact max_le_max_right _ (neg_le_neg (G_anti m A (B:=D B) (C:=D C)
      ha (add_le_add_left hb 1)))
  · exact max_le_max_right _ (neg_le_neg (G_anti m A (B:=D C) (C:=W C)
      (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_right zero_le_one)))

/-- Moving B up to the boundary only needs a nonnegative gap at the
boundary itself. No additional monotonicity of the reserve is needed. -/
lemma move (ha : B.a ≤ C.a) (hb : C.b ≤ B.b)
    (hh : 0 ≤ G m (D A) C) (h : Reserve m A C) : Reserve m A B := by
  rw [Reserve,F_eq m hh,mul_zero,add_zero] at h
  exact ((price_mono m A ha hb).trans (h.trans
    (mul_le_mul_of_nonneg_left (G_anti _ _ ha hb) (p_nonneg A)))).trans
      (le_add_of_nonneg_right (mul_nonneg (add_nonneg zero_le_one (p_nonneg A))
        (F_nonneg m (D A) B)))

lemma raise_arm (h : p B ≤ p A) :
    ∃ C : Arm, s C = s B ∧ p C = p A ∧ B.a ≤ C.a ∧ C.b ≤ B.b := by
  let C : Arm := ⟨p A*s B,(1-p A)*s B,
    mul_pos (p_pos A) (s_pos B),mul_pos (q_pos A) (s_pos B)⟩
  have hs : s C = s B := by
    change p A*s B+(1-p A)*s B = s B
    ring
  have he : p C = p A := by
    unfold p at ⊢
    rw [hs]
    exact mul_div_cancel_right₀ (p A) (s_pos B).ne'
  have ha : B.a ≤ C.a := by rw [← ps B]; exact mul_le_mul_of_nonneg_right h (s_pos B).le
  refine ⟨C,hs,he,ha,?_⟩
  unfold s at hs
  linarith only [hs,ha]

end
end BerryUniform.Shift

/-!
The budget is charged twice per record entry. It is convenient to use
the least integer above the reciprocal mean without any case split.
-/
namespace BerryUniform.Shift
noncomputable section

open OMA.R_finance_berry_two_armed_bandit_R3 (finite_range)
open BerryUniform.Contact (level adjacent_time)
variable {A B C : Arm} {m n h : ℕ} {r t : ℝ}

/-- The bound is t ≤ 2 floor(1/r) + 5. -/
def Budget (r t : ℝ) : Prop :=
  ∀ i : ℕ, 1 < r*i → t ≤ 2*(i:ℝ)+3

lemma Budget.mono {r' t' : ℝ} (b : Budget r t) (u : r' ≤ r) (v : t' ≤ t) : Budget r' t' :=
  fun i hi => v.trans (b i (hi.trans_le (mul_le_mul_of_nonneg_right u (Nat.cast_nonneg i))))

def Case (n : ℕ) : Prop :=
  ∀ A B : Arm, s A ≤ s B → p B ≤ p A →
    Budget (p B) (n+s A-s B) → 0 ≤ G n A B

def Earlier (n : ℕ) : Prop := ∀ j : ℕ, j < n → Case j

lemma finite (hm : s A ≤ s B) (hp : p B ≤ p A)
    (ht : n+s A-s B ≤ 4) : 0 ≤ G n A B := by
  exact sub_nonneg.mpr (finite_range n A.a A.b B.a B.b A.ha A.hb B.ha B.hb
    hm hp (by unfold s at ht; linarith only [ht]))

/-- The comparison alone uses two fewer units than a two-history crossing. -/
lemma double (hb : Budget (p A) (m+2+s B-s A)) (hy : p (D A) ≤ p B) :
    2*J m (D (W A)) B ≤ J m (W (W A)) B := by
  have hs := s_pos A
  let z := A.a/(s A+2)
  have he : level z (W A) = 1 := by
    rw [level,sW]
    change A.a+1 - z*(s A+1+1) = _
    unfold z
    field_simp
    ring
  have hz : z ≤ p (D A) := by
    rw [pD]
    exact div_le_div_of_nonneg_left A.ha.le (by positivity) (by linarith)
  have he' : z*(s A+2) = A.a := div_mul_cancel₀ _ (by positivity)
  have hu : p (D A)*(s A+1) = A.a := by rw [← sD,ps];rfl
  have cut : ∀ i k : ℕ, i+k = m → ∀ U : Arm, (W A).a ≤ U.a → s U = s (W A)+k →
      level z U ≤ z → J i (D U) B = 0 := by
    intro i k hi U eu es h
    change A.a + 1 ≤ U.a at eu
    rw [sW] at es
    rw [level,es] at h
    have near : 1 ≤ z*(k+1:ℝ) := by linarith only [he',h,eu]
    have hp : p (D U) ≤ p B := by
      refine le_trans ?_ hy
      rw [pD,div_le_iff₀ (by have := s_pos U;positivity),es]
      linarith only [h,he',hu,mul_le_mul_of_nonneg_right hz
        (show 0 ≤ (k:ℝ)+1 by positivity)]
    have ht : 1 < p A * ((k+1:ℕ):ℝ) := by
      push_cast
      exact near.trans_lt (mul_lt_mul_of_pos_right (hz.trans_lt (pD_lt A)) (by positivity))
    have hc := hb _ ht
    push_cast at hc
    have et : (i:ℝ)+k=m := by exact_mod_cast hi
    have bound : i+s B-s (D U) ≤ 1 := by rw [sD,es];linarith only [et,hc]
    rw [J,max_eq_right]
    rcases Nat.eq_zero_or_pos i with ei|ei
    · rw [ei,G_zero]
      exact sub_nonpos.mpr hp
    · have h₁ : 1 ≤ (i:ℝ) := by exact_mod_cast ei
      rw [G_swap]
      exact neg_nonpos.mpr (finite (by linarith only [bound,h₁]) hp (by linarith only [bound]))
  have h := adjacent_time (hz.trans hy) cut (by rw [he]; norm_num)
  rw [he] at h
  linarith only [h]

lemma reserve (ih : Earlier n) (hm : m < n)
    (ha : A.a ≤ B.a) (bud : Budget (p A) (m+1+s B-s A)) :
    Reserve m A B := by
  induction m generalizing A B with
  | zero =>
    rcases le_total (p (D A)) (p B) with h|h
    · exact initial ha h
    obtain ⟨C,_,he,h₁,h₂⟩ := raise_arm h
    exact move h₁ h₂ (by rw [G_zero,he,sub_self])
      (initial (ha.trans h₁) he.ge)
  | succ m ind =>
    push_cast at bud
    have go (C : Arm) (u : A.a ≤ C.a) (v : s C = s B) (w : p (D A) ≤ p C) :
        Reserve (m+1) A C := by
      have b : Budget (p A) (m+2+s C-s A) :=
        bud.mono le_rfl (by rw [v];linarith)
      exact step
        (ind (by omega) (A:=D A) u (b.mono (pD_lt A).le (by rw [sD];linarith)))
        (ind (by omega) (B:=W C) (u.trans (le_add_of_nonneg_right zero_le_one))
          (b.mono le_rfl (by rw [sW];linarith)))
        (ind (by omega) (B:=D C) u (b.mono le_rfl (by rw [sD];linarith)))
        (double b w)
    rcases le_or_gt (p (D A)) (p B) with h|h
    · exact go B ha rfl h
    obtain ⟨C,hv,he,h₁,h₂⟩ := raise_arm h.le
    have mass : s (D A) ≤ s B := by
      apply le_of_mul_le_mul_left _ (p_pos (D A))
      have he' : p (D A) * s (D A) = A.a := ps (D A)
      linarith only [he',ha,ps B,mul_le_mul_of_nonneg_right h.le (s_pos B).le]
    apply move h₁ h₂ _ (go C (ha.trans h₁) hv he.ge)
    apply ih _ hm _ _ (mass.trans_eq hv.symm) he.le
    exact bud.mono (he.le.trans (pD_lt A).le) (by rw [hv]; rw [sD] at mass ⊢;push_cast;linarith)

end
end BerryUniform.Shift

/-! Two short comparisons after the empirical success fraction
first falls below its reference value. -/
namespace BerryUniform.Shift
noncomputable section

open OMA.R_finance_berry_two_armed_bandit_R3 (avg_le)
variable {A B C : Arm} {m n h : ℕ}

def Apart (A B : Arm) : Prop := 1 ≤ B.a*s A - A.a*s B

lemma Apart.det (u : Apart A B) : 1 ≤ (p B-p A)*s A*s B := by
  rw [show (p B-p A)*s A*s B = p B*s B*s A - p A*s A*s B by ring,ps,ps]
  exact u

lemma Apart.mean (u : Apart A B) : p A < p B := by
  by_contra! h
  have he := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (s_pos A).le) (s_pos B).le
  exact one_pos.not_ge (u.det.trans he)

lemma win_product {x y S T : ℝ} (hx : 0 < x) (h1 : x < 1)
    (hy : x ≤ y) (hs : 0 < S) (ht : 0 < T)
    (u : 1 ≤ (y-x)*S*T) (small : T ≤ S+2) :
    x*((x*S+1)/(S+1)) ≤ y*((y*T+1)/(T+1)) := by
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have he := sub_nonneg.mpr hy
  have hp := hx.trans_le hy
  linarith only [mul_le_mul_of_nonneg_right u (show 0 ≤ x+y by positivity),hy,
    mul_le_mul_of_nonneg_right small (mul_nonneg hx.le (sub_nonneg.mpr h1.le)),
    mul_nonneg he (show 0 ≤ (x+y)*T+S+1 by positivity), sq_nonneg x]

lemma short_one (u : Apart A B) (small : s B ≤ s A+2) : G 1 A B ≤ 0 := by
  have hx := u.mean.le
  have ht : p A*p (W A) ≤ p B*p (W B) := by
    rw [pW,pW,← ps A,← ps B]
    exact win_product (p_pos A) (p_lt A) hx (s_pos A) (s_pos B) u.det small
  have hd : J 0 (D A) B = 0 := by
    rw [J,G_zero,max_eq_right (sub_nonpos.mpr ((pD_lt A).le.trans hx))]
  rw [G_succ,sub_nonpos,posAvg,hd,mul_zero,add_zero]
  refine le_trans ?_ (F_cost _ _ _)
  rw [J,F,G_zero,G_zero,neg_sub,max_eq_left (sub_nonneg.mpr (hx.trans (p_ltW B).le))]
  rcases le_total (p (W A)) (p B) with he|he
  · rw [max_eq_right (sub_nonpos.mpr he),mul_zero]
    exact mul_nonneg (p_nonneg B) (sub_nonneg.mpr (hx.trans (p_ltW B).le))
  rw [max_eq_left (sub_nonneg.mpr he)]
  linarith only [ht]

lemma pos_flip (m : ℕ) (A B : Arm) : negAvg m A B = posAvg m B A := by
  rw [posAvg,negAvg,F_swap,F_swap]

lemma short_two (u : Apart A B) (mass : s A ≤ s B) (small : s B ≤ s A+1) :
    G 2 A B ≤ 0 := by
  have hs := s_pos A
  have ht := s_pos B
  have hp := u.mean.le
  have ha : A.a ≤ B.a := Minimum.shape_le hp mass
  have det := u
  unfold Apart at det
  have hw : p (W A) ≤ p (W B) := by
    rw [pW,pW,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [det,ha,small]
  have hwf : p (D (W A)) ≤ p (D (W B)) := by
    rw [pD,pD,sW,sW,div_le_div_iff₀ (by positivity) (by positivity)]
    change (A.a+1)*_ ≤ (B.a+1)*_
    linarith only [det,ha,small]
  have hww : p (W (W A)) - p (W (W B)) ≤ p B - p A := by
    rw [pW,pW,sW,sW,div_sub_div _ _ (by positivity) (by positivity),
      div_le_iff₀ (by positivity)]
    change (A.a+1+1)*_ - _*(B.a+1+1) ≤ _
    have ed : (p B-p A)*s A*s B ≤ (p B-p A)*((s A+1+1)*(s B+1+1)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith) ht.le
        (by positivity)) (sub_nonneg.mpr hp)
    linarith only [ed,u.det,det,ha,small]
  have hi : posAvg 0 (W A) B ≤ posAvg 0 (W B) A := by
    refine avg_le (p_nonneg _) (p_lt _).le hw (max_le_max_right _ ?_) (max_le_max_right _ ?_)
      (J_order _ _ _)
    · rw [G_zero,G_zero]
      linarith only [hww]
    · rw [G_zero,G_zero]
      exact sub_le_sub hwf hp
  have hc : negAvg 0 (W B) A = 0 := by
    have e (Z : Arm) (h : p Z ≤ p (W B)) : F 0 (W B) Z = 0 :=
      F_eq _ (by rw [G_zero]; exact sub_nonneg.mpr h)
    rw [negAvg,e _ hw,e _ ((pD_lt A).le.trans (hp.trans (p_ltW B).le)),mul_zero,mul_zero,
      add_zero]
  have hw' : J 1 (W A) B ≤ J 1 (W B) A := by
    apply max_le_max_right
    rw [G_succ,G_succ,hc,sub_zero]
    exact (sub_le_self _ (Contact.cost_nonneg _ _ _)).trans hi
  have hd : J 1 (D A) B = 0 := by
    have hh : 0 ≤ G 1 B (D A) := finite (by rw [sD];exact small)
      ((pD_lt A).le.trans hp) (by rw [sD];norm_num;linarith)
    rw [J,G_swap,max_eq_right (neg_nonpos.mpr hh)]
  rw [G_succ,sub_nonpos,pos_flip]
  exact avg_le (p_nonneg _) (p_lt _).le hp hw' (hd.le.trans (J_nonneg _ _ _)) (J_order _ _ _)

/-- The gap vanishes on the disfavoured side with up to three
units of the shifted index, even with the opposite mass order. -/
lemma crossed (u : Apart A B) (small : h+s B-s A ≤ 3) : G h A B ≤ 0 := by
  rcases le_or_gt (s B) (s A) with mass|mass
  · rw [G_swap]
    exact neg_nonpos.mpr (finite mass u.mean.le (by linarith))
  have hs : (h:ℝ) < 3 := by linarith only [small,mass]
  have ht : h < 3 := by exact_mod_cast hs
  interval_cases h
  · rw [G_zero]; exact sub_nonpos.mpr u.mean.le
  · norm_num at small
    exact short_one u (by linarith)
  · norm_num at small
    exact short_two u mass.le (by linarith)

end
end BerryUniform.Shift

/-!
Two assignments of the same observations. The determinant calculation
is due to Liuning Peng, following the matched-history comparison in R3.
Only the failure branch immediately leaving the good region needs a test.
-/

namespace BerryUniform.Shift
noncomputable section

structure Pair (X Y A C : Arm) (i k : ℕ) : Prop where
  ms : s A = s X+i
  mt : s C = s Y+i
  left : A.a = X.a+k
  right : C.a = Y.a+k

structure Base (X Y : Arm) : Prop where
  order : s X ≤ s Y
  same : p X = p Y

variable {X Y A B C Z : Arm} {i j k l n h : ℕ}

lemma Pair.empty (X Y : Arm) : Pair X Y X Y 0 0 := by
  constructor <;> simp
lemma Pair.win (a : Pair X Y A C i k) : Pair X Y (W A) (W C) (i+1) (k+1) := by
  constructor
  · rw [sW,a.ms];push_cast;ring
  · rw [sW,a.mt];push_cast;ring
  · change A.a+1 = _
    rw [a.left];push_cast;ring
  · change C.a+1 = _
    rw [a.right];push_cast;ring
lemma Pair.fail (a : Pair X Y A C i k) : Pair X Y (D A) (D C) (i+1) k := by
  constructor
  · rw [sD,a.ms];push_cast;ring
  · rw [sD,a.mt];push_cast;ring
  · exact a.left
  · exact a.right
lemma Pair.first (X Y : Arm) : Pair X Y (W X) (W Y) 1 1 := (empty X Y).win

lemma Pair.lead (a : Pair X Y A C i k) (b : Base X Y) :
    (p A-p Y)*s A = k-p Y*i ∧ (p C-p Y)*s C = k-p Y*i := by
  have hh : p Y*s X=X.a := by rw [← b.same,ps]
  constructor
  · rw [sub_mul,ps,a.left,a.ms]
    linarith only [hh]
  · rw [sub_mul,ps,a.right,a.mt]
    linarith only [ps Y]

lemma Pair.above (a : Pair X Y A C i k) (b : Base X Y) (good : p Y*i ≤ k) :
    p Y ≤ p A := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (s_pos A)
  rw [(a.lead b).1]
  exact sub_nonneg.mpr good

lemma Pair.below (a : Pair X Y A C i k) (b : Base X Y) (bad : (k:ℝ) < p Y*i) :
    p C < p Y := by
  apply sub_neg.mp
  apply neg_of_mul_neg_left _ (s_pos C).le
  rw [(a.lead b).2]
  exact sub_neg.mpr bad

lemma Pair.order (a : Pair X Y A C i k) (b : Base X Y) (good : p Y*i ≤ k) : p C ≤ p A := by
  obtain ⟨hl,hr⟩ := a.lead b
  have h : s A ≤ s C := by rw [a.ms,a.mt]; exact add_le_add b.order le_rfl
  apply le_of_mul_le_mul_right _ (s_pos C)
  linarith only [hl,hr,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (a.above b good))]

lemma det_nat {r : ℝ} (bad : (k:ℝ) < r*i) (good : r*j ≤ l)
    (hj : 0 < j) : (1:ℝ) ≤ l*(i:ℝ)-k*(j:ℝ) := by
  have e : (k:ℝ)*j < (l:ℝ)*i := by
    linarith only [mul_lt_mul_of_pos_right bad (Nat.cast_pos.mpr hj),
      mul_le_mul_of_nonneg_right good (Nat.cast_nonneg i)]
  have et : k*j < l*i := by exact_mod_cast e
  have es : (k:ℝ)*j+1 ≤ (l:ℝ)*i := by exact_mod_cast et
  linarith only [es]

lemma Pair.apart (a : Pair X Y A C i k) (b : Pair X Y B Z j l) (o : Base X Y)
    (bad : (k:ℝ) < p Y*i) (good : p Y*j ≤ l) (hj : 0 < j) : Apart C B := by
  have left := (b.lead o).1
  have right := (a.lead o).2
  rw [sub_mul,ps] at left right
  have hh : B.a*s C-C.a*s B = ((l:ℝ)-p Y*j)*s C+(p Y*i-k)*s B := by
    linarith only [congrArg (· * s C) left,congrArg (· * s B) right]
  rw [Apart,hh,a.mt,b.ms]
  linarith only [det_nat bad good hj,
    mul_nonneg (sub_nonneg.mpr good) (s_pos Y).le,
    mul_nonneg (sub_nonneg.mpr bad.le) (s_pos X).le]

/-- Only the immediate crossing from a positive success count.
No comparison of negative parts is requested. -/
def Drop (n : ℕ) (X Y : Arm) : Prop :=
  ∀ {A C B Z : Arm} {i k j l h : ℕ}, Pair X Y A C i k → Pair X Y B Z j l →
    0 < k → k ≤ i → l ≤ j → p Y*i ≤ k → (k:ℝ) < p Y*(i+1) →
    p Y*j ≤ l → h+1+i+j ≤ n → J h (D C) B ≤ J h (D A) Z

lemma dropped (o : Base X Y) (bud : Budget (p Y) (n+s X-s Y)) : Drop n X Y := by
  intro A C B Z i k j l h a b hk _ _ _ bad good time
  have hh : (1:ℝ) ≤ k := by exact_mod_cast hk
  have bad' : (k:ℝ) < p Y * ((i+1:ℕ):ℝ) := by simpa using bad
  have hb := bud _ (hh.trans_lt bad')
  push_cast at hb
  have tm : (h:ℝ)+1+i+j ≤ n := by exact_mod_cast time
  have ht : h+s B-s (D C) ≤ 3 := by rw [sD,a.mt,b.ms];linarith only [hb,tm]
  suffices G h (D C) B ≤ 0 from max_le (this.trans (J_nonneg _ _ _)) (J_nonneg _ _ _)
  rcases Nat.eq_zero_or_pos j with hj|hj
  · have hm : s B ≤ s (D C) := by
      rw [sD,b.ms,a.mt,hj,Nat.cast_zero]
      linarith only [o.order,Nat.cast_nonneg (α:=ℝ) i]
    rw [G_swap]
    exact neg_nonpos.mpr (finite hm ((a.fail.below o bad').le.trans (b.above o good))
      (by linarith only [ht]))
  exact crossed (a.fail.apart b o bad' good hj) ht

end
end BerryUniform.Shift

/-!
One induction on positive parts compares both assignments of all
records. One record may be empty. Only its common expected amount is
charged, so a first failure on a fresh arm uses the one-arm reserve.
-/
namespace BerryUniform.Shift
noncomputable section

open OMA.R_finance_berry_two_armed_bandit_R3 (avg_le)
open BerryUniform.Minimum (shared shared_symm shared_eq)

variable {X Y A B C Z : Arm} {i j k l n h : ℕ}

lemma Pair.at_zero (a : Pair X Y A C 0 0) : A = X ∧ C = Y := by
  have eq (U V : Arm) (hu : U.a = V.a+ (0:ℕ)) (hs : s U = s V+(0:ℕ)) : U = V := by
    simp only [Nat.cast_zero,add_zero] at hu hs
    exact Minimum.same (by rw [p,p,hu,hs]) hs
  exact ⟨eq A X a.left a.ms,eq C Y a.right a.mt⟩

def Fresh (n : ℕ) (X Y : Arm) : Prop :=
  ∀ {A C : Arm} {i k h : ℕ}, Pair X Y A C i k → 0 < k → k ≤ i → p Y*i ≤ k →
    h+1+i ≤ n → shared h Y A ≤ p Y * J h (W Y) A

/-- All records on the first side have at least one success. On
the second side the empty record is allowed. -/
def Compare (n h : ℕ) (X Y : Arm) : Prop :=
  ∀ {A C B Z : Arm} {i k j l : ℕ}, Pair X Y A C i k → Pair X Y B Z j l →
    0 < k → k ≤ i → l ≤ j → p Y*i ≤ k → p Y*j ≤ l → h+i+j ≤ n →
    J h C B ≤ J h A Z

lemma average (o : Base X Y) (exit : Drop n X Y) (ih : Compare n h X Y)
    (a : Pair X Y A C i k) (b : Pair X Y B Z j l)
    (hk : 0 < k) (hi : k ≤ i) (hl : l ≤ j)
    (u : p Y*i ≤ k) (v : p Y*j ≤ l) (time : h+1+i+j ≤ n) :
    posAvg h C B ≤ posAvg h A Z := by
  refine avg_le (p_nonneg _) (p_lt _).le (a.order o u) ?_ ?_ (J_order _ _ _)
  · exact ih a.win b (by omega) (by omega) hl
      (by push_cast;linarith only [u,p_lt Y]) v (by omega)
  rcases le_or_gt (p Y*(i+1)) k with kept|gone
  · exact ih a.fail b hk (by omega) hl (by simpa using kept) v (by omega)
  exact exit a b hk hi hl u gone v time

lemma compare (o : Base X Y) (exit : Drop n X Y) (pay : Fresh n X Y)
    (h : ℕ) : Compare n h X Y := by
  induction h with
  | zero =>
    intro A C B Z i k j l a b _ _ _ u v _
    rw [J,J,G_zero,G_zero]
    exact max_le_max_right _ (sub_le_sub (a.order o u) (b.order o v))
  | succ h ih =>
    intro A C B Z i k j l a b hk hi hl u v time
    have left := average o exit ih a b hk hi hl u v time
    have right : shared h Z A ≤ posAvg h B C := by
      rcases Nat.eq_zero_or_pos l with h₀|h₀
      · have ej : j = 0 := by
          by_contra! h'
          have hp := mul_pos (p_pos Y) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h'))
          rw [h₀,Nat.cast_zero] at v
          exact hp.not_ge v
        subst l j
        obtain ⟨hb,hz⟩ := b.at_zero
        subst B Z
        have fresh := pay a hk hi u (by omega)
        have win := ih (Pair.first X Y) a (by omega) le_rfl hi
          (by simpa using (p_lt Y).le) u (by omega)
        rw [posAvg,o.same]
        exact fresh.trans ((mul_le_mul_of_nonneg_left win (p_nonneg Y)).trans
          (le_add_of_nonneg_right (mul_nonneg (q_nonneg Y) (J_nonneg _ _ _))))
      exact (min_le_left _ _).trans (average o exit ih b a h₀ hl hi v u (by omega))
    rw [shared_eq,pos_flip] at right
    rw [J,G_succ,pos_flip]
    refine max_le ?_ (J_nonneg _ _ _)
    rw [F_swap] at right
    -- Use the positive part of the target as the exact remaining allowance.
    linarith only [left,right]

lemma fresh (o : Base X Y) (ih : Earlier n)
    (bud : Budget (p Y) (n+s X-s Y)) : Fresh n X Y := by
  intro A C i k h a _ _ good time
  have t : (h:ℝ)+1+i ≤ n := by exact_mod_cast time
  have cmp := a.above o good
  rcases le_or_gt (G h (D Y) A) 0 with g|g
  · exact (min_le_left _ _).trans (by rw [posAvg,show J h (D Y) A = 0 from
      max_eq_right g,mul_zero,add_zero])
  have mass : s (D Y) < s A := by
    by_contra! hh
    have low : 0 ≤ G h A (D Y) := ih h (by omega) A (D Y) hh
      ((pD_lt Y).le.trans cmp) (bud.mono (pD_lt Y).le (by
        rw [sD,a.ms];linarith only [t]))
    rw [G_swap] at g
    exact g.not_ge (neg_nonpos.mpr low)
  have hy : Y.a ≤ A.a := Minimum.shape_le cmp (by rw [sD] at mass; linarith)
  have paid := reserve ih (m:=h) (by omega) hy (bud.mono le_rfl (by rw [a.ms];linarith only [t]))
  exact (min_le_right _ _).trans (gain_cost paid.gain' g)

lemma base_case (o : Base X Y) (exit : Drop n X Y) (pay : Fresh n X Y)
    (hz : ∀ h : ℕ, h+1 = n → 0 ≤ G h X (D Y)) : 0 ≤ G n X Y := by
  cases n with
  | zero => rw [G_zero,o.same,sub_self]
  | succ h =>
    have step := compare o exit pay h (Pair.first X Y) (Pair.empty X Y)
      (by omega) le_rfl le_rfl (by simpa using (p_lt Y).le) (by simp) (by omega)
    rw [G_succ,sub_nonneg,posAvg,negAvg,F_eq _ (hz h rfl),F_swap,o.same,mul_zero,add_zero]
    exact (mul_le_mul_of_nonneg_left step (p_nonneg Y)).trans
      (le_add_of_nonneg_right (mul_nonneg (q_nonneg Y) (J_nonneg _ _ _)))

theorem shifted (n : ℕ) : Case n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X Y ho hp hb
    obtain ⟨U,hu,hp',ha,hb'⟩ := lower_arm hp
    have o : Base U Y := ⟨hu.le.trans ho,hp'⟩
    have bud : Budget (p Y) (n+s U-s Y) := by rw [hu];exact hb
    refine le_trans (base_case o (dropped o bud) (fresh o ih bud) ?_) (G_mono n Y ha hb')
    intro h eh
    apply ih h (by omega) U (D Y) (by rw [sD]; linarith only [o.order])
      ((pD_lt Y).le.trans_eq hp'.symm)
    apply bud.mono (pD_lt Y).le
    rw [← eh,sD]
    push_cast
    linarith

end
end BerryUniform.Shift

namespace BerryUniform.Shift
noncomputable section

/-- No relation between the two means or between the two masses
is needed. The comparison at the failed child is allowed to be a tie. -/
theorem payment_bound (m : ℕ) (A B : Arm) (ha : A.a ≤ B.a)
    (bud : Budget (p A) (m+1+s B-s A)) (hd : 0 ≤ G m (D A) B) :
    p B * F m A (W B) ≤ p A * G m (W A) B := by
  have t := reserve (show Earlier (m+1) from fun k _ => shifted k)
    (Nat.lt_succ_self m) ha bud
  rw [Reserve,F_eq m hd,mul_zero,add_zero] at t
  exact (F_cost m A B).trans t

end
end BerryUniform.Shift

open BerryUniform BerryUniform.Shift

theorem OMA.solution : OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H2_R3.H2 := by
  intro m x y u v _ hx hy hu hv hxu _ _ hb _ hd _
  let A : Arm := ⟨x,y,by linarith only [hx],hy⟩
  let B : Arm := ⟨u,v,hu,hv⟩
  have bud : Budget (p A) (m+1+s B-s A) := by
    intro i hi
    apply le_of_mul_le_mul_left _ (p_pos A)
    change p A*((m:ℝ)+1+(s B-s A)) ≤ 2 at hb
    linarith only [hi,hb,p_pos A]
  have ok : 0 ≤ G m (D A) B := sub_nonneg.mpr hd.le
  have out := payment_bound m A B hxu.le bud ok
  have cost : -G m A (W B) ≤ F m A (W B) := le_max_left _ _
  have bound := (mul_le_mul_of_nonneg_left cost (p_nonneg B)).trans out
  rw [G,neg_sub] at bound
  exact bound
