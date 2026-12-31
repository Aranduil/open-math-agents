import OMAReductions.R_finance_berry_two_armed_bandit_R3_H2_R1

/-!
# The low-mean case of Berry's two-armed Bernoulli bandit

For arbitrary positive real prior masses in increasing order and means in
decreasing order, the first arm is optimal whenever n times the smaller
mean is at most 1, for n+1 pulls in total.

Source: D. A. Berry (1972), Conjecture B, and
https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html
Credit: @TommyMaHaoKun and @JasonZhu314 for the exchange and comparison
arguments in R3, @Magicalliuning (Liuning Peng) for the linear concentration
bound and reduction to one prior, and @PythonProgrammer77 for the
one-failure approach to rare successes.
https://github.com/Magicalliuning/math-research-supplements/tree/main/increments/berry
https://gist.github.com/PythonProgrammer77/6cece5a7d8e8d04f57fcdd5776b454e4

The proof here uses a three-term potential, with different coefficients on
the two sides of a = 1, and a finite posterior second moment estimate.
-/

namespace BerryLow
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

lemma G_fail (n : ℕ) (A B : Arm) : G n (D A) B ≤ G n A (D B) :=
  le_trans (G_mono n B (show (D A).a ≤ A.a from le_rfl) (le_add_of_nonneg_right zero_le_one))
    (G_anti n A le_rfl (le_add_of_nonneg_right zero_le_one))

lemma G_bad (n : ℕ) {A B : Arm} (ha : A.a ≤ B.a) (hb : B.b ≤ A.b) : G n A B ≤ 0 := by
  calc G n A B ≤ G n B B := G_mono n B ha hb
       _ = 0 := sub_eq_zero.mpr (equal_actions n B.a B.b)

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
end BerryLow

namespace BerryLow
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (exchange monotone_gap swap_gap avg_le equal_actions swap_value)
noncomputable section

/- Bellman information estimates. The floor argument follows Liuning Peng's
   linear concentration criterion. Here the floor drops by a fixed amount
   using just two inequalities local to each arm. -/
def V (n : ℕ) (A B : Arm) : ℝ := value n A.a A.b B.a B.b
def E (A : Arm) (x y : ℝ) : ℝ := p A*x + (1-p A)*y
def leftV (n : ℕ) (A B : Arm) : ℝ := p A + E A (V n (W A) B) (V n (D A) B)
def rightV (n : ℕ) (A B : Arm) : ℝ := p B + E B (V n A (W B)) (V n A (D B))

lemma E_le (A : Arm) {x y u v : ℝ} (h : x ≤ u) (k : y ≤ v) : E A x y ≤ E A u v :=
  add_le_add (mul_le_mul_of_nonneg_left h (p_nonneg A))
    (mul_le_mul_of_nonneg_left k (q_nonneg A))

lemma E_const (A : Arm) (x : ℝ) : E A x x = x := by unfold E; ring
lemma E_mean (A : Arm) : E A (p (W A)) (p (D A)) = p A := p_avg A

lemma leftV_eq (n : ℕ) (A B : Arm) :
    pullFirst n A.a A.b B.a B.b = leftV n A B := by
  unfold pullFirst leftV E V
  rw [qeq A]
  change p A * (1 + V n (W A) B) + (1-p A)*V n (D A) B =
    p A + (p A*V n (W A) B + (1-p A)*V n (D A) B)
  ring

lemma rightV_eq (n : ℕ) (A B : Arm) :
    pullSecond n A.a A.b B.a B.b = rightV n A B := by
  unfold pullSecond rightV E V
  rw [qeq B]
  change p B * (1 + V n A (W B)) + (1-p B)*V n A (D B) =
    p B + (p B*V n A (W B) + (1-p B)*V n A (D B))
  ring

lemma V_step (n : ℕ) (A B : Arm) :
    V (n+1) A B = max (leftV n A B) (rightV n A B) := by
  rw [← leftV_eq, ← rightV_eq]
  rfl

lemma G_value (n : ℕ) (A B : Arm) : G n A B = leftV n A B - rightV n A B := by
  unfold G
  rw [leftV_eq,rightV_eq]

lemma V_left (n : ℕ) (A B : Arm) : leftV n A B ≤ V (n+1) A B :=
  (le_max_left _ _).trans_eq (V_step n A B).symm
lemma V_right (n : ℕ) (A B : Arm) : rightV n A B ≤ V (n+1) A B :=
  (le_max_right _ _).trans_eq (V_step n A B).symm

lemma p_coord {A C : Arm} (ha : A.a ≤ C.a) (hb : C.b ≤ A.b) : p A ≤ p C := by
  unfold p
  apply (div_le_div_iff₀ (s_pos A) (s_pos C)).mpr
  unfold s
  nlinarith only [mul_le_mul_of_nonneg_left hb A.ha.le,
    mul_le_mul_of_nonneg_right ha A.hb.le]

lemma V_mono (n : ℕ) {A C : Arm} (B : Arm) (ha : A.a ≤ C.a) (hb : C.b ≤ A.b) :
    V n A B ≤ V n C B := by
  induction n generalizing A B C with
  | zero => exact le_rfl
  | succ n ih =>
    rw [V_step,V_step]
    apply max_le_max
    · have hp := p_coord ha hb
      refine add_le_add hp (avg_le (p_nonneg A) (p_lt A).le hp ?_ ?_ ?_)
      · exact ih B (add_le_add_left ha 1) hb
      · exact ih B ha (add_le_add_left hb 1)
      · exact ih B (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_right zero_le_one)
    · exact add_le_add le_rfl (E_le B (ih (W B) ha hb) (ih (D B) ha hb))

lemma V_floor (n : ℕ) (A B : Arm) : (n : ℝ)*p B ≤ V n A B := by
  induction n generalizing B with
  | zero => simp [V,value]
  | succ n ih =>
    rw [Nat.cast_succ]
    refine le_trans ?_ (V_right n A B)
    refine le_trans ?_ (add_le_add le_rfl (E_le B (ih (W B)) (ih (D B))))
    unfold E
    linear_combination -(n:ℝ) * p_avg B

lemma V_free (n : ℕ) (A B : Arm) : V n A B ≤ E B (V n A (W B)) (V n A (D B)) := by
  induction n generalizing A B with
  | zero =>
    change (0 : ℝ) ≤ E B 0 0
    rw [E_const]
  | succ n ih =>
    rw [V_step]
    apply max_le
    · refine le_trans (add_le_add le_rfl (E_le A (ih (W A) B) (ih (D A) B))) ?_
      refine le_trans ?_ (E_le B (V_left n A (W B)) (V_left n A (D B)))
      unfold leftV E
      exact le_of_eq (by ring)
    · refine le_trans (add_le_add le_rfl (E_le B (ih A (W B)) (ih A (D B)))) ?_
      refine le_trans ?_ (E_le B (V_right n A (W B)) (V_right n A (D B)))
      unfold rightV E
      linear_combination -p_avg B

lemma free_info (n : ℕ) (A B : Arm) :
    G n A B ≤ p A-p B+p A*(V n (W A) B - (n:ℝ)*p B) := by
  have hd : V n (D A) B ≤ V n A B :=
    V_mono n B le_rfl (le_add_of_nonneg_right zero_le_one)
  have hfree := V_free n A B
  have hp := p_nonneg A
  have hq := q_nonneg A
  rw [G_value]
  unfold leftV rightV
  unfold E at hfree ⊢
  linear_combination hfree + (1-p A) * hd + p A * V_floor n A B
end
end BerryLow

namespace BerryLow
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (exchange monotone_gap swap_gap avg_le equal_actions swap_value)
noncomputable section

structure Floor (A : Arm) (L e : ℝ) : Prop where
  low : L ≤ p A
  rate : L ≤ e * s A

lemma Floor.win {A : Arm} {L e : ℝ} (h : Floor A L e) (he : 0 ≤ e) :
    Floor (W A) (L-e) e := by
  constructor
  · exact (sub_le_self L he).trans (h.low.trans (p_ltW A).le)
  · rw [sW]
    linarith only [h.rate, he]

lemma Floor.fail {A : Arm} {L e : ℝ} (h : Floor A L e) (he : 0 ≤ e) :
    Floor (D A) (L-e) e := by
  constructor
  · rw [pD,le_div_iff₀ (add_pos (s_pos A) one_pos)]
    have hb := mul_le_mul_of_nonneg_right h.low (s_pos A).le
    rw [ps] at hb
    linarith only [hb,h.rate,he]
  · rw [sD]
    linarith only [h.rate,he]

def ceilingV (n : ℕ) (A B : Arm) (L e : ℝ) : ℝ :=
  (n:ℝ)*(p A+p B-L) + e*n*(n-1 : ℝ)/2

lemma ceiling_step (n : ℕ) (A B : Arm) (L e : ℝ) (hb : L ≤ p B) :
    p A + E A (ceilingV n (W A) B (L-e) e) (ceilingV n (D A) B (L-e) e)
      ≤ ceilingV (n+1) A B L e := by
  unfold ceilingV E
  rw [Nat.cast_succ]
  linear_combination (n:ℝ) * p_avg A + hb

lemma ceiling_swap (n : ℕ) (A B : Arm) (L e : ℝ) :
    ceilingV n A B L e = ceilingV n B A L e := by
  unfold ceilingV
  rw [add_comm (p A) (p B)]

lemma V_ceiling (n : ℕ) {A B : Arm} {L e : ℝ} (he : 0 ≤ e)
    (ha : Floor A L e) (hb : Floor B L e) : V n A B ≤ ceilingV n A B L e := by
  induction n generalizing A B L with
  | zero => simp [V,value,ceilingV]
  | succ n ih =>
    have ha' : Floor A (L-e) e :=
      ⟨(sub_le_self L he).trans ha.low, (sub_le_self L he).trans ha.rate⟩
    have hb' : Floor B (L-e) e :=
      ⟨(sub_le_self L he).trans hb.low, (sub_le_self L he).trans hb.rate⟩
    rw [V_step]
    apply max_le
    · exact le_trans (add_le_add le_rfl (E_le A (ih (ha.win he) hb') (ih (ha.fail he) hb')))
        (ceiling_step n A B L e hb.low)
    · refine le_trans (add_le_add le_rfl (E_le B (ih ha' (hb.win he)) (ih ha' (hb.fail he)))) ?_
      rw [ceiling_swap n A (W B),ceiling_swap n A (D B),ceiling_swap (n+1) A B]
      exact ceiling_step n B A L e ha.low

lemma win_mass (A : Arm) : s (W (D A)) = s A + 2 := by rw [sW,sD]; ring

lemma win_p (A : Arm) : p (W (D A)) = (A.a+1)/(s A+2) := by
  unfold p
  rw [win_mass]
  rfl

lemma floors {X B : Arm} (h : s X ≤ s B) (hc : X.a ≤ B.a) :
    Floor X (X.a / s B) (p X / s B) ∧ Floor B (X.a / s B) (p X / s B) := by
  have hv := s_pos B
  have hL : X.a / s B ≤ p X := div_le_div_of_nonneg_left X.ha.le (s_pos X) h
  have hr : X.a / s B = p X / s B * s X := by
    rw [div_mul_eq_mul_div,ps]
  constructor
  · exact ⟨hL,hr.le⟩
  · constructor
    · exact div_le_div_of_nonneg_right hc hv.le
    · rw [div_mul_cancel₀ _ hv.ne']
      exact hL

lemma ceiling_scaled (n : ℕ) {X B : Arm} (h : s X ≤ s B) (hc : X.a ≤ B.a) :
    s B * (V n X B - (n:ℝ)*p B) ≤
      (n:ℝ)*p X*(s B-s X+((n:ℝ)-1)/2) := by
  have hv := s_pos B
  obtain ⟨hx,hb⟩ := floors h hc
  have hV := V_ceiling n (div_nonneg (p_nonneg X) hv.le) hx hb
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub hV le_rfl) hv.le) ?_
  unfold ceilingV
  refine le_of_eq ?_
  field_simp
  linear_combination 2*(n:ℝ)*ps X

lemma floor_gap (n : ℕ) {A B : Arm} {j : ℝ} (hj : 2 ≤ j) (hv : s B = s A+j)
    (hc : A.a+1 ≤ B.a) :
    s B * G n (D A) B ≤ A.a + A.a/(s A+1) *
      (j-1+(n:ℝ)*((A.a+1)/(s A+2))*(j-2+((n:ℝ)-1)/2))-B.a := by
  have hm : s (W (D A)) ≤ s B := by rw [win_mass,hv]; linarith only [hj]
  have hi := ceiling_scaled n hm (show (W (D A)).a ≤ B.a from hc)
  rw [win_mass,win_p,show s B - (s A + 2) = j-2 by linarith only [hv]] at hi
  have hfree := mul_le_mul_of_nonneg_left (free_info n (D A) B) (s_pos B).le
  have hu := p_nonneg (D A)
  have he : s B*p (D A) = A.a+p (D A)*(j-1) := by
    have hu' := ps (D A)
    rw [sD] at hu'
    change p (D A) * (s A+1) = A.a at hu'
    rw [hv]
    linarith only [hu']
  rw [← pD A]
  linear_combination hfree + p (D A)*hi + he - ps B
end
end BerryLow

namespace BerryLow

noncomputable def tail : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, c, d, L => max (c / (c + d) - L) 0
  | k + 1, c, d, L =>
    c / (c + d) * tail k (c + 1) d L + (1 - c / (c + d)) * tail k c (d + 1) L

private lemma mix_sq (M B C p q r : ℝ) (hp : p * q + (1 - p) * r = p) :
    p * ((M * q + B) ^ 2 + M ^ 2 * q * C) +
      (1-p) * ((M * r + B) ^ 2 + M ^ 2 * r * C) =
      (M * p + B) ^ 2 + M ^ 2 * p * (C + (1-p) * (q-r)^2) := by
  calc
    _ = (M * (p*q+(1-p)*r) + B)^2 +
        M ^ 2 * ((p*q+(1-p)*r) * C + p*(1-p)*(q-r)^2) := by ring
    _ = _ := by rw [hp]; ring

private lemma variance_share {T k p : ℝ} (hT : 0 < T) (hk : 0 ≤ k) (hp : 0 ≤ p) :
    k / ((T+1)*(T+1+k)) + (1-p) * (1/(T+1))^2 ≤
      (k+1)/(T*(T+(k+1))) := by
  calc
    _ ≤ k / ((T+1)*(T+1+k)) + 1/(T*(T+1)) := by
      apply add_le_add le_rfl
      calc
        _ ≤ 1 * (1/(T+1))^2 := by gcongr; exact sub_le_self _ hp
        _ ≤ _ := by
          rw [one_mul, div_pow, one_pow, pow_two]
          gcongr
          linarith
    _ = _ := by
      have h : 0 < T+1+k := by positivity
      rw [show T+(k+1) = T+1+k by ring]
      field_simp
      ring

private lemma tail_quad (k : ℕ) {c d L M B R : ℝ} (hc : 0 < c) (hd : 0 < d)
    (h : ∀ t : ℝ, R * max (t-L) 0 ≤ (M*t+B)^2) :
    R * tail k c d L ≤ (M*(c/(c+d))+B)^2 +
      M^2 * (c/(c+d)) * ((k:ℝ)/((c+d)*(c+d+k))) := by
  induction k generalizing c d with
  | zero => simpa [tail] using h (c / (c+d))
  | succ k ih =>
    let T := c+d
    let p := c/T
    let q := (c+1)/(T+1)
    let r := c/(T+1)
    let C := (k:ℝ)/((T+1)*(T+1+k))
    have ht : 0 < T := by unfold T; positivity
    have hp : 0 ≤ p := by unfold p; positivity
    have hpp : 0 ≤ 1-p := sub_nonneg.mpr ((div_le_one ht).mpr (by unfold T; linarith))
    have hmean : p*q + (1-p)*r = p := by
      unfold p q r
      field_simp
      ring
    have hdiff : q-r = 1/(T+1) := by unfold q r; rw [← sub_div]; ring
    have hq : R * tail k (c+1) d L ≤ (M*q+B)^2 + M^2*q*C := by
      simpa only [q, C, T, show c+1+d = c+d+1 by ring] using
        ih (c := c+1) (d := d) (by positivity) hd
    have hr : R * tail k c (d+1) L ≤ (M*r+B)^2 + M^2*r*C := by
      simpa only [r, C, T, ← add_assoc] using ih (c := c) (d := d+1) hc (by positivity)
    rw [tail, Nat.cast_succ]
    calc
      _ = p * (R * tail k (c+1) d L) + (1-p) * (R * tail k c (d+1) L) := by
        unfold p T; ring
      _ ≤ p * ((M*q+B)^2 + M^2*q*C) + (1-p) * ((M*r+B)^2 + M^2*r*C) :=
        add_le_add (mul_le_mul_of_nonneg_left hq hp) (mul_le_mul_of_nonneg_left hr hpp)
      _ = (M*p+B)^2 + M^2*p*(C + (1-p)*(q-r)^2) := mix_sq M B C p q r hmean
      _ ≤ _ := by
        rw [hdiff]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (variance_share ht (Nat.cast_nonneg k) hp) (mul_nonneg (sq_nonneg _) hp))

private lemma posterior_bound (k : ℕ) {c d L a : ℝ} (hc : 0 < c) (hd : 0 < d) (ha : 0 < a)
    (hD : 0 ≤ (c+d)*L-c)
    (hvar : a^2 * c * ((k:ℝ)/(c+d+k)) ≤ 9/4 + 3*a*((c+d)*L-c)) :
    (c+d) * (a * tail k c d L) ≤ 3/4 := by
  let T := c+d
  let D := T*L-c
  let U := 3/2 + a*D
  have ht : 0 < T := by unfold T; positivity
  have hd0 : 0 ≤ D := hD
  have hu : 0 < U := by unfold U; positivity
  have hmaj : ∀ t : ℝ, (4*U*(a*T)) * max (t-L) 0 ≤ (a*T*t + (3/2-a*c))^2 := by
    intro t
    rcases le_total (t-L) 0 with h | h
    · rw [max_eq_right h, mul_zero]; exact sq_nonneg _
    · rw [max_eq_left h]
      have he : a*T*t + (3/2-a*c) = a*T*(t-L)+U := by unfold U D; ring
      rw [he]
      nlinarith only [sq_nonneg (a*T*(t-L)-U)]
  have he : a*T * (c/(c+d)) + (3/2-a*c) = 3/2 := by
    change a*T * (c/T) + (3/2-a*c) = _
    field_simp
    ring
  have he' : (a*T)^2*(c/(c+d))*((k:ℝ)/((c+d)*(c+d+k))) =
      a^2*c*((k:ℝ)/(c+d+k)) := by
    change (a*T)^2*(c/T)*((k:ℝ)/(T*(T+k))) = a^2*c*((k:ℝ)/(T+k))
    field_simp
  have hquad := tail_quad k hc hd hmaj
  rw [he, he'] at hquad
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4*U by positivity)
  change 4*U * (T * (a * tail k c d L)) ≤ 4*U * (3/4)
  change a^2*c*((k:ℝ)/(c+d+k)) ≤ 9/4+3*a*D at hvar
  calc
    _ = 4*U*(a*T) * tail k c d L := by ring
    _ ≤ _ := hquad
    _ ≤ 4*U*(3/4) := by unfold U; linarith only [hvar]

private noncomputable def excess (a r : ℝ) :=
  (1-r)*((a+1)*r-(a-1))/(2*a)

private lemma coarse_bound {a s j h : ℝ} (ha : 0 < a) (hs : 0 < s) (hj : 0 ≤ j)
    (hh : 0 ≤ h) (hr : a/s*(h+j) ≤ 1) :
    a + a/(s+1) * (j-1+h*((a+1)/(s+2))*(j-2+(h-1)/2)) ≤
      a+1+excess a (j*(a/(s+1))) := by
  let u := a/(s+1)
  let r := j*u
  let t := h*u
  have hu : 0 < u := by unfold u; positivity
  have h0 : 0 ≤ r := mul_nonneg hj hu.le
  have ht : 0 ≤ t := mul_nonneg hh hu.le
  have hw : (a+1)/(s+2) ≤ (1+1/a)*u := by
    calc
      _ ≤ (a+1)/(s+1) := by gcongr; linarith
      _ = _ := by unfold u; field_simp
  have hrt : t+r ≤ 1 := by
    calc
      _ = u*(h+j) := by unfold r t; ring
      _ ≤ a/s*(h+j) := by unfold u; gcongr; linarith
      _ ≤ _ := hr
  have ht' : t ≤ 1-r := by linarith
  calc
    _ ≤ a + u * (j + h*((a+1)/(s+2))*(j+h/2)) := by
      unfold u
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ hu.le
      exact add_le_add (by linarith) (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    _ ≤ a + u * (j + h*((1+1/a)*u)*(j+h/2)) := by gcongr
    _ = a + r + (1+1/a)*t*(r+t/2) := by unfold r t; ring
    _ ≤ a + r + (1+1/a)*(1-r)*(r+(1-r)/2) := by
      have : 0 ≤ 1-r := ht.trans ht'
      gcongr
    _ = _ := by
      change _ = a+1+excess a r
      unfold excess
      field_simp
      ring

private lemma excess_bounds {a r : ℝ} (ha : 1 < a) :
    excess a r ≤ r/a ∧ excess a r ≤ 1/4 := by
  have ha0 : 0 < a := by linarith
  have h : excess a r ≤ r*(1-r)/a := by
    unfold excess
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_lt ha)) (sq_nonneg (1-r))]
  constructor
  · exact h.trans (div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg r]) ha0.le)
  · apply h.trans
    rw [div_le_iff₀ ha0]
    nlinarith only [sq_nonneg (2*r-1), ha]

private lemma horizon_fraction {a s j h : ℝ} (ha : 0 < a) (hs : 0 < s) (hj : 0 ≤ j)
    (hh : 0 ≤ h) (hr : a/s*(h+j) ≤ 1) :
    h / (s+j+1+h) ≤ (1-j*(a/(s+1)))/(a+1) := by
  let u := a/(s+1)
  have hu : 0 < u := by unfold u; positivity
  have ht : h*u ≤ 1-j*u := by
    rw [le_sub_iff_add_le, ← add_mul, mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left ha.le hs (by linarith : s ≤ s+1)) (add_nonneg hh hj)) hr
  have hmul := mul_le_mul_of_nonneg_right ht (show 0 ≤ a + j*u by positivity)
  have he : (s+j+1+h)*u = a+j*u+h*u := by
    unfold u
    field_simp
    ring
  change _ ≤ (1-j*u)/(a+1)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_right _ hu
  rw [mul_assoc (1-j*u), he]
  linarith only [hmul]

private lemma var_product {a c r D z : ℝ} (ha : 1 < a)
    (hz : 0 ≤ z) (hu : c ≤ a+9/4) (hr : a-1 ≤ (a+1)*r)
    (hd : (a+1)*r ≤ a*D) (ht : z ≤ (1-r)/(a+1)) :
    a^2*c*z ≤ 9/4 + 3*a*D := by
  have ha0 : 0 < a := by linarith
  have h1 : 1-r ≤ 2/(a+1) := (le_div_iff₀ (by positivity)).mpr (by linarith only [hr])
  have hz' : z ≤ (2/(a+1))/(a+1) := ht.trans
    (div_le_div_of_nonneg_right h1 (by positivity))
  calc
    _ ≤ a^2 * (a+9/4) * ((2/(a+1))/(a+1)) := by gcongr
    _ ≤ 3*a-3/4 := by
      field_simp
      linarith only [ha, sq_nonneg a, show 0 ≤ a^3 by positivity]
    _ ≤ _ := by linarith only [hr, hd]

lemma charge (k : ℕ) {a s c d j F : ℝ} (ha : 1 < a) (hs : 0 < s) (hc : a+1 ≤ c)
    (hd : 0 < d) (hj : 2 ≤ j) (hv : c+d = s+j) (hr : a/s * ((k:ℝ)+2+j) ≤ 1)
    (hg : c ≤ a + a/(s+1) * (j-1+((k:ℝ)+1)*((a+1)/(s+2))*(j-2+(k:ℝ)/2)))
    (hf : c+1 - (a + a/(s+1) * (j+((k:ℝ))*((a+1)/(s+2))*(j-1+((k:ℝ)-1)/2))) ≤
      (c+d+1)*F) : a * tail k (c+1) d ((a+2)/(s+1)) ≤ F := by
  have ha0 : 0 < a := by linarith
  have hc0 : 0 < c := by linarith
  have hj0 : 0 ≤ j := by linarith
  have hsmall : a/s * ((k:ℝ)+1+j) ≤ 1 := by
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hr
  have hsmall' : a/s * ((k:ℝ)+(j+1)) ≤ 1 := by
    rw [show (k:ℝ)+(j+1) = (k:ℝ)+1+j by ring]; exact hsmall
  let r := j*(a/(s+1))
  have hr0 : 0 ≤ r := by unfold r; positivity
  have hr1 : r < 1 := by
    apply lt_of_lt_of_le _ hsmall
    calc
      _ = a/(s+1) * j := mul_comm _ _
      _ ≤ a/s * j := by gcongr; linarith
      _ < a/s * ((k:ℝ)+1+j) := by gcongr; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hcE : c ≤ a+1+excess a r := by
    have hh := coarse_bound ha0 hs hj0 (by positivity : 0 ≤ (k:ℝ)+1) hsmall
    rw [add_sub_cancel_right] at hh
    exact hg.trans hh
  have hEl := (excess_bounds (r := r) ha).1
  have hEu := (excess_bounds (r := r) ha).2
  have hcl : c+1 ≤ a+9/4 := by linarith only [hcE,hEu]
  have hr2 : a-1 ≤ (a+1)*r := by
    have he : 0 ≤ excess a r := by linarith only [hc, hcE]
    unfold excess at he
    have hm := (le_div_iff₀ (by positivity : 0 < 2*a)).mp he
    rw [zero_mul] at hm
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hm (by linarith : 0 < 1-r))
  have hlow : 3/4 ≤ (c+d+1)*F := by
    have he := coarse_bound ha0 hs (by linarith : 0 ≤ j+1) (Nat.cast_nonneg k) hsmall'
    rw [add_sub_cancel_right, show j+1-2 = j-1 by ring] at he
    have hb := (excess_bounds (r := (j+1)*(a/(s+1))) ha).2
    linarith only [hc,hf,he,hb]
  let D := (c+1+d)*((a+2)/(s+1))-(c+1)
  have heD : a*D = (a+2)*r - a*(c-(a+1)) := by
    unfold D r
    rw [show c+1+d = s+1+j by linarith only [hv]]
    field_simp
    ring
  have hdD : (a+1)*r ≤ a*D := by
    have hc' : c-(a+1) ≤ r/a := by linarith only [hcE,hEl]
    have hmul := (le_div_iff₀ ha0).mp hc'
    linarith only [hmul,heD]
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_right
    ((show 0 ≤ (a+1)*r by positivity).trans hdD) ha0
  have hz : (k:ℝ)/(c+1+d+k) ≤ (1-r)/(a+1) := by
    rw [show c+1+d = s+j+1 by linarith only [hv]]
    exact horizon_fraction ha0 hs hj0 (Nat.cast_nonneg k)
      (le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hr)
  have hvb := var_product ha (by positivity) hcl hr2 hdD hz
  have hp := posterior_bound k (by positivity : 0 < c+1) hd ha0
    (L := (a+2)/(s+1)) hD hvb
  rw [show c+1+d = c+d+1 by ring] at hp
  exact le_of_mul_le_mul_left (hp.trans hlow) (by positivity : 0 < c+d+1)

end BerryLow

namespace BerryLow
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (exchange monotone_gap swap_gap avg_le equal_actions swap_value)
noncomputable section

/- Here m counts the pulls left after one ordinary failure. -/
structure Domain (m : ℕ) (A B : Arm) : Prop where
  ord : s A ≤ s B
  success : A.a + 1 ≤ B.a
  budget : p A * ((m:ℝ)+1+(s B - s A)) ≤ 1

lemma Domain.win {m : ℕ} {A B : Arm} (h : Domain (m+1) A B) : Domain m A (W B) := by
  constructor
  · rw [sW]
    linarith only [h.ord]
  · exact h.success.trans (le_add_of_nonneg_right zero_le_one)
  · have hb := h.budget
    rw [Nat.cast_succ] at hb
    rw [sW]
    linarith only [hb]

lemma Domain.fail {m : ℕ} {A B : Arm} (h : Domain (m+1) A B) : Domain m A (D B) := by
  constructor
  · rw [sD]
    linarith only [h.ord]
  · exact h.success
  · have hb := h.budget
    rw [Nat.cast_succ] at hb
    rw [sD]
    linarith only [hb]

lemma Domain.left_fail {m : ℕ} {A B : Arm} (h : Domain (m+1) A B) (ho : s (D A) ≤ s B) :
    Domain m (D A) B := by
  refine ⟨ho,h.success,?_⟩
  have hb := h.budget
  rw [Nat.cast_succ] at hb
  have hn : 0 ≤ (m:ℝ)+1+(s B - s (D A)) := by
    exact add_nonneg (by positivity) (sub_nonneg.mpr ho)
  refine le_trans (mul_le_mul_of_nonneg_right (pD_lt A).le hn) ?_
  rw [sD]
  linarith only [hb,p_pos A]

lemma Domain.after {A B : Arm} (h : Domain 0 A B) : p A ≤ p (D B) := by
  have hb := h.budget
  rw [Nat.cast_zero] at hb
  rw [pD,le_div_iff₀ (add_pos (s_pos B) one_pos)]
  linarith only [hb,ps A,h.success]

lemma Domain.sep {m : ℕ} {A B : Arm} (h : Domain m A B) (hg : 0 < G m (D A) B) :
    2 ≤ s B - s A := by
  by_contra! hsmall
  have hs := h.success
  unfold s at hsmall
  have hb : B.b ≤ (D A).b := by change B.b ≤ A.b+1; linarith only [hs,hsmall]
  exact hg.not_ge (G_bad m (show (D A).a ≤ B.a by change A.a ≤ B.a; linarith only [hs]) hb)

def L (A : Arm) : ℝ := (A.a+2)/(s A+1)
def cost (m : ℕ) (A B : Arm) : ℝ := tail m B.a B.b (L A)

lemma cost_zero (A B : Arm) : cost 0 A B = max (p B - L A) 0 := by
  unfold cost
  rw [tail]
  rfl

lemma cost_succ (m : ℕ) (A B : Arm) :
    cost (m+1) A B = p B * cost m A (W B) + (1-p B) * cost m A (D B) := by
  unfold cost
  rw [tail]
  rfl

lemma cost_nonneg (m : ℕ) (A B : Arm) : 0 ≤ cost m A B := by
  induction m generalizing B with
  | zero => rw [cost_zero]; exact le_max_right _ _
  | succ m ih =>
    rw [cost_succ]
    exact add_nonneg (mul_nonneg (p_nonneg B) (ih _)) (mul_nonneg (q_nonneg B) (ih _))

lemma cost_bound {m : ℕ} {A B : Arm} (h : Domain (m+1) A B)
    (ha : 1 < A.a) (hg : 0 < G (m+1) (D A) B) :
    A.a * cost m A (W B) ≤ F m (D A) (W B) := by
  let j := s B - s A
  have hj : 2 ≤ j := h.sep hg
  have hv : s B = s A+j := by unfold j; ring
  refine charge m ha (s_pos A) h.success B.hb hj hv ?_ ?_ ?_
  · have hb := h.budget
    rw [Nat.cast_succ] at hb
    change p A * ((m:ℝ)+2+(s B - s A)) ≤ 1
    linarith only [hb]
  · have hᵥ := floor_gap (m+1) hj hv h.success
    rw [Nat.cast_succ,add_sub_cancel_right] at hᵥ
    linarith only [hᵥ, mul_pos (s_pos B) hg]
  · have hv' : s (W B) = s A+(j+1) := by rw [sW,hv,add_assoc]
    have hᵥ := floor_gap m (A:=A) (show 2 ≤ j+1 by linarith only [hj]) hv' h.win.success
    have hF := mul_le_mul_of_nonneg_left
      (show -G m (D A) (W B) ≤ F m (D A) (W B) from le_max_left _ _) (s_pos (W B)).le
    rw [sW] at hᵥ hF
    change (s B+1)*G m (D A) (W B) ≤ _ - (B.a+1) at hᵥ
    change _ ≤ (s B+1)*F m (D A) (W B)
    linarith only [hᵥ,hF]
end
end BerryLow

namespace BerryLow
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (exchange monotone_gap swap_gap avg_le equal_actions swap_value)
noncomputable section

/- The three-term potential. A local success parameter at most one allows
   a larger coefficient on the loss after failure, removing the terminal cost. -/
def wt (A : Arm) : ℝ := if A.a ≤ 1 then p A else 0

def K (m : ℕ) (A B : Arm) : ℝ :=
  F (m+1) A B - (1+wt A)*F m (D A) B + p A * F m (W A) B

def T (m : ℕ) (A B : Arm) : ℝ :=
  negAvg m A B - p A * J m (W A) B - (1+wt A)*F m (D A) B + p A * F m (W A) B

def cap (m : ℕ) (A B : Arm) : ℝ :=
  if A.a ≤ 1 then 0 else p A * cost m A B

def Kavg (m : ℕ) (A B : Arm) : ℝ :=
  p B * K m A (W B) + (1-p B) * K m A (D B)

def gain (m : ℕ) (A B : Arm) : Prop :=
  (1-p A) * J m (D A) B ≤ J (m+1) A B

def Good (m : ℕ) : Prop :=
  ∀ {A B : Arm}, Domain m A B → K m A B ≤ cap m A B ∧ gain m A B

lemma wt_pos (A : Arm) : 0 ≤ wt A := by
  unfold wt
  split
  · exact p_nonneg A
  · exact le_rfl

lemma cap_pos (m : ℕ) (A B : Arm) : 0 ≤ cap m A B := by
  unfold cap
  split
  · exact le_rfl
  · exact mul_nonneg (p_nonneg A) (cost_nonneg m A B)

lemma K_off (m : ℕ) {A B : Arm} (h : 0 ≤ G (m+1) A B) : K m A B ≤ 0 := by
  unfold K
  rw [F_eq (m+1) h]
  have h₁ := mul_le_mul_of_nonneg_left (F_order m A B) (p_nonneg A)
  have h₂ := mul_nonneg (q_nonneg A) (F_nonneg m (D A) B)
  have h₃ := mul_nonneg (wt_pos A) (F_nonneg m (D A) B)
  linarith only [h₁,h₂,h₃]

lemma K_cap {m : ℕ} {A B : Arm} (h : T m A B ≤ cap m A B) : K m A B ≤ cap m A B := by
  rcases le_or_gt 0 (G (m+1) A B) with hg|hg
  · exact (K_off m hg).trans (cap_pos m A B)
  have hf : F (m+1) A B = -G (m+1) A B := max_eq_left (neg_nonneg.mpr hg.le)
  unfold K
  rw [hf,G_succ]
  unfold posAvg
  unfold T at h
  linarith only [h,mul_nonneg (q_nonneg A) (J_nonneg m (D A) B)]

lemma gain_weak {m : ℕ} {A B : Arm} (h : G m (D A) B ≤ 0) : gain m A B := by
  unfold gain
  rw [show J m (D A) B = 0 from max_eq_right h,mul_zero]
  exact J_nonneg _ _ _

lemma gain_T {m : ℕ} {A B : Arm} (hg : 0 < G m (D A) B) (ht : T m A B ≤ 0) :
    gain m A B := by
  unfold T at ht
  rw [F_eq m hg.le] at ht
  refine le_trans ?_ (show G (m+1) A B ≤ J (m+1) A B from le_max_left _ _)
  rw [G_succ]
  unfold posAvg
  linarith only [ht,mul_nonneg (p_nonneg A) (F_nonneg m (W A) B)]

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

lemma T_zero_id (A : Arm) : p (D A) - p A - p A*p (W A) = -p A*L A := by
  rw [pD,pW]
  have hs := s_pos A
  unfold p L
  field_simp
  ring

lemma T_zero {A B : Arm} (h : Domain 0 A B) :
    T 0 A B = p A*(p B-L A)-wt A*(p B-p (D A)) := by
  have hh := h.after
  have hy := hh.trans (pD_lt B).le
  have hF {X Y : Arm} (hle : p X ≤ p Y) : F 0 X Y = p Y-p X := by
    unfold F
    rw [G_zero,neg_sub,max_eq_left (sub_nonneg.mpr hle)]
  unfold T negAvg
  rw [hF (hy.trans (p_ltW B).le),hF hh,hF ((pD_lt A).le.trans hy),F_J 0 (W A) B,G_zero]
  linear_combination p_avg B + T_zero_id A

lemma good_zero : Good 0 := by
  intro A B h
  have hy := h.after.trans (pD_lt B).le
  constructor
  · apply K_cap
    rw [T_zero h]
    unfold wt cap
    split
    · have hL : p (D A) ≤ L A := by
        rw [pD]
        exact div_le_div_of_nonneg_right (by linarith) (add_pos (s_pos A) one_pos).le
      linarith only [mul_le_mul_of_nonneg_left hL (p_nonneg A)]
    · rw [zero_mul,sub_zero,cost_zero]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (p_nonneg A)
  · apply gain_weak
    rw [G_zero]
    exact sub_nonpos.mpr ((pD_lt A).le.trans hy)
end
end BerryLow

namespace BerryLow
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (exchange monotone_gap swap_gap avg_le equal_actions swap_value)
noncomputable section

/- Exact telescoping identity. The two posterior arms W(D A) and D(W A)
   coincide, so the coefficient on their common gain simplifies. -/
lemma T_step (m : ℕ) (A B : Arm) :
    T (m+1) A B =
    Kavg m A B - (1+wt A)*(J (m+1) (D A) B - (1-p (D A))*J m (D (D A)) B)
    + ((1+wt A)*p (D A)-p A*(1-p (W A)))*J m (W (D A)) B
    - p A * p (W A)*J m (W (W A)) B := by
  unfold T Kavg K
  rw [F_succ m (D A) B,F_succ m (W A) B]
  unfold posAvg negAvg
  rw [show D (W A) = W (D A) by rfl]
  ring

lemma mixed_nonneg (A : Arm) :
    0 ≤ (1+wt A)*p (D A)-p A*(1-p (W A)) := by
  have he : p (D A)-p A*(1-p (W A)) = p A*p (D A) := by
    linarith only [p_avg A]
  linarith only [he,mul_nonneg (wt_pos A) (p_nonneg (D A)),mul_nonneg (p_nonneg A) (p_nonneg (D A))]

lemma prev_gain {m : ℕ} (ih : Good m) {A B : Arm} (h : Domain (m+1) A B) :
    gain m (D A) B := by
  rcases le_or_gt (s (D A)) (s B) with ho|ho
  · exact (ih (h.left_fail ho)).2
  · apply gain_weak
    have hc := h.success
    rw [sD] at ho
    unfold s at ho
    apply G_bad
    · change A.a ≤ B.a
      linarith only [hc]
    · change B.b ≤ A.b+1+1
      linarith only [hc,ho]

lemma T_le {m : ℕ} {A B : Arm} (h : gain m (D A) B) :
    T (m+1) A B ≤ Kavg m A B + ((1+wt A)*p (D A)-p A)*J m (W (W A)) B := by
  rw [T_step]
  unfold gain at h
  have hc := mul_nonneg (add_nonneg zero_le_one (wt_pos A)) (sub_nonneg.mpr h)
  have he : J m (W (D A)) B ≤ J m (W (W A)) B := J_order m (W A) B
  have hd := mul_le_mul_of_nonneg_left he (mixed_nonneg A)
  linarith only [hc,hd]

lemma coeff (A : Arm) :
    (1+wt A)*p (D A)-p A ≤ 0 := by
  have hs := s_pos A
  unfold wt
  split
  next h =>
    rw [pD]
    have hp := p_pos A
    have he : (1+p A)*(A.a/(s A+1))-p A = p A*(A.a-1)/(s A+1) := by
      unfold p
      field_simp
      ring
    rw [he]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr h)) (by positivity)
  next =>
    rw [add_zero,one_mul]
    exact sub_nonpos.mpr (pD_lt A).le

lemma T_higher {m : ℕ} {A B : Arm} (h : gain m (D A) B) (ha : 1 < A.a) :
    T (m+1) A B ≤ Kavg m A B - p A/(s A+1)*J m (W (W A)) B := by
  have hs := s_pos A
  have he : (1+wt A)*p (D A)-p A = -(p A/(s A+1)) := by
    rw [wt,if_neg ha.not_ge,pD]
    unfold p
    field_simp
    ring
  refine le_trans (T_le h) ?_
  rw [he,neg_mul,sub_eq_add_neg]

lemma Kavg_cap {m : ℕ} (ih : Good m) {A B : Arm} (h : Domain (m+1) A B) :
    Kavg m A B ≤ cap (m+1) A B := by
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (ih h.win).1 (p_nonneg B))
    (mul_le_mul_of_nonneg_left (ih h.fail).1 (q_nonneg B))) ?_
  unfold cap
  split
  · simp
  · rw [cost_succ]
    exact le_of_eq (by ring)

lemma Kavg_one {m : ℕ} (ih : Good m) {A B : Arm} (h : Domain (m+1) A B)
    (ha : 1 < A.a) (hg : 0 < G (m+1) (D A) B) :
    Kavg m A B ≤ p B * (p A * cost m A (W B)) := by
  have hw := (ih h.win).1
  rw [cap,if_neg ha.not_ge] at hw
  have hd := K_off m (hg.le.trans (G_fail (m+1) A B))
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left hw (p_nonneg B))
    (mul_le_mul_of_nonneg_left hd (q_nonneg B))) (by rw [mul_zero,add_zero])

lemma gain_cost_pos {m : ℕ} {A B : Arm} (h : gain m A B) (hg : 0 < G (m+1) A B) :
    negAvg m A B ≤ p A * J m (W A) B := by
  unfold gain at h
  rw [J_eq (m+1) hg.le,G_succ] at h
  unfold posAvg at h
  linarith only [h]

lemma terminal {m : ℕ} {A B : Arm} (h : Domain (m+1) A B)
    (ha : 1 < A.a) (hg : 0 < G (m+1) (D A) B) (hprev : gain m (D A) B) :
    p B * (p A * cost m A (W B)) ≤ p A/(s A+1)*J m (W (W A)) B := by
  have hb := mul_le_mul_of_nonneg_left (cost_bound h ha hg) (p_nonneg B)
  have he : J m (W (D A)) B ≤ J m (W (W A)) B := J_order m (W A) B
  have hc := hb.trans ((F_cost m (D A) B).trans ((gain_cost_pos hprev hg).trans
    (mul_le_mul_of_nonneg_left he (p_nonneg (D A)))))
  rw [pD,div_mul_eq_mul_div] at hc
  have hdiv : p B * cost m A (W B) ≤ J m (W (W A)) B / (s A+1) := by
    apply le_of_mul_le_mul_left _ A.ha
    rw [← mul_div_assoc]
    linarith only [hc]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hdiv (p_nonneg A)).trans ?_)
  · exact le_of_eq (by ring)
  · rw [← mul_div_assoc,div_mul_eq_mul_div]

theorem all_good (m : ℕ) : Good m := by
  induction m with
  | zero => exact good_zero
  | succ m ih =>
    intro A B h
    have hp := prev_gain ih h
    have ht : T (m+1) A B ≤ cap (m+1) A B := by
      refine le_trans (T_le hp) ?_
      exact (add_le_of_nonpos_right
        (mul_nonpos_of_nonpos_of_nonneg (coeff A) (J_nonneg m (W (W A)) B))).trans
        (Kavg_cap ih h)
    refine ⟨K_cap ht,?_⟩
    rcases le_or_gt (G (m+1) (D A) B) 0 with hg|hg
    · exact gain_weak hg
    apply gain_T hg
    rcases le_or_gt A.a 1 with ha|ha
    · rwa [cap,if_pos ha] at ht
    · exact (T_higher hp ha).trans
        (sub_nonpos.mpr ((Kavg_one ih h ha hg).trans (terminal h ha hg hp)))
end
end BerryLow

namespace BerryLow
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (exchange monotone_gap swap_gap avg_le equal_actions swap_value)
noncomputable section

/- Equal means. Once the first success has occurred, every remaining matched
   observation history keeps the less concentrated arm's mean at least as large. -/
structure Track (n : ℕ) (A C : Arm) (r : ℝ) : Prop where
  ord : s A ≤ s C
  same : C.a = A.a + r * (s C - s A)
  room : r * (s A + (n:ℝ)) ≤ A.a
  nonneg : 0 ≤ r

lemma Track.mean {n : ℕ} {A C : Arm} {r : ℝ} (h : Track n A C r) : p C ≤ p A := by
  have hn := mul_nonneg h.nonneg (Nat.cast_nonneg (α:=ℝ) n)
  have he : r*s A ≤ A.a := by linarith only [hn,h.room]
  have h₁ := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr h.ord)
  have h₂ := congrArg (fun z => z*s A) h.same
  apply (div_le_div_iff₀ (s_pos C) (s_pos A)).mpr
  linarith only [h₁,h₂]

lemma Track.win {n : ℕ} {A C : Arm} {r : ℝ} (h : Track (n+1) A C r) :
    Track n (W A) (W C) r := by
  refine ⟨?_,?_,?_,h.nonneg⟩
  · rw [sW,sW]
    linarith only [h.ord]
  · rw [sW,sW]
    change C.a+1 = A.a+1+_
    linarith only [h.same]
  · have hb := h.room
    rw [Nat.cast_succ] at hb
    rw [sW]
    change _ ≤ A.a+1
    linarith only [hb]

lemma Track.fail {n : ℕ} {A C : Arm} {r : ℝ} (h : Track (n+1) A C r) :
    Track n (D A) (D C) r := by
  refine ⟨?_,?_,?_,h.nonneg⟩
  · rw [sD,sD]
    linarith only [h.ord]
  · rw [sD,sD,add_sub_add_right_eq_sub]
    exact h.same
  · have hb := h.room
    rw [Nat.cast_succ] at hb
    rw [sD]
    change _ ≤ A.a
    linarith only [hb]

lemma Track.shorter {n : ℕ} {A C : Arm} {r : ℝ} (h : Track (n+1) A C r) :
    Track n A C r := by
  refine ⟨h.ord,h.same,?_,h.nonneg⟩
  have hb := h.room
  rw [Nat.cast_succ] at hb
  linarith only [hb,h.nonneg]

lemma Track.gap {n : ℕ} {A C : Arm} {r : ℝ} (h : Track n A C r) (B : Arm) :
    G n C B ≤ G n A B := by
  induction n generalizing A B C with
  | zero =>
    rw [G_zero,G_zero]
    exact sub_le_sub h.mean le_rfl
  | succ n ih =>
    rw [G_succ,G_succ]
    apply sub_le_sub
    · exact avg_le (p_nonneg C) (p_lt C).le h.mean
        (max_le_max_right _ (ih h.win B)) (max_le_max_right _ (ih h.fail B)) (J_order n A B)
    · exact add_le_add
        (mul_le_mul_of_nonneg_left (max_le_max_right _ (neg_le_neg (ih h.shorter (W B))))
          (p_nonneg B))
        (mul_le_mul_of_nonneg_left (max_le_max_right _ (neg_le_neg (ih h.shorter (D B))))
          (q_nonneg B))

lemma success_gain {n : ℕ} {A C : Arm} (B : Arm) (ho : s A ≤ s C) (he : p A = p C)
    (hb : p C * ((n:ℝ)+1) ≤ 1) :
    J n (W C) B ≤ J n (W A) B := by
  have hh : p C * s A = A.a := by rw [← he,ps]
  have ht : Track n (W A) (W C) (p C) := by
    refine ⟨?_,?_,?_,p_nonneg C⟩
    · rw [sW,sW]
      linarith only [ho]
    · rw [sW,sW]
      change C.a+1 = A.a+1+_
      linarith only [hh,ps C]
    · rw [sW]
      change _ ≤ A.a+1
      linarith only [hh,hb]
  exact max_le_max_right _ (ht.gap B)

lemma loss_mono (h : ℕ) {A C B : Arm} (ho : s A ≤ s C) (he : p A = p C)
    (hv : s C ≤ s B) (hc : C.a+1 ≤ B.a) (hb : p C * ((h:ℝ)+(s B-s C)) ≤ 1) :
    F h A B ≤ F h C B := by
  induction h generalizing B with
  | zero =>
    unfold F
    rw [G_zero,G_zero,he]
  | succ n ih =>
    rw [Nat.cast_succ] at hb
    have hh : Domain n C B := ⟨hv,hc,hb⟩
    have hw : F n A (W B) ≤ F n C (W B) := by
      refine ih ?_ (hc.trans (le_add_of_nonneg_right zero_le_one)) ?_
      · rw [sW]; linarith only [hv]
      · rw [sW]; linarith only [hb]
    have hd : F n A (D B) ≤ F n C (D B) := by
      refine ih ?_ hc ?_
      · rw [sD]; linarith only [hv]
      · rw [sD]; linarith only [hb]
    have h₁ : negAvg n A B ≤ negAvg n C B :=
      add_le_add (mul_le_mul_of_nonneg_left hw (p_nonneg B))
        (mul_le_mul_of_nonneg_left hd (q_nonneg B))
    have h₂ : p A * J n (W A) B ≥ p C * J n (W C) B := by
      rw [he]
      have h₀ : p C * ((n:ℝ)+1) ≤ 1 := by
        linarith only [hb,mul_nonneg (p_nonneg C) (sub_nonneg.mpr hv)]
      exact mul_le_mul_of_nonneg_left (success_gain B ho he h₀) (p_nonneg C)
    have h₃ : -G (n+1) A B ≤ negAvg n C B - p C * J n (W C) B := by
      rw [G_succ]
      unfold posAvg
      linarith only [h₁,h₂,mul_nonneg (q_nonneg A) (J_nonneg n (D A) B)]
    refine max_le (h₃.trans ?_) (F_nonneg _ _ _)
    rcases le_or_gt (G n (D C) B) 0 with hg|hg
    · refine le_trans ?_ (show -G (n+1) C B ≤ F (n+1) C B from le_max_left _ _)
      rw [G_succ]
      unfold posAvg
      rw [show J n (D C) B = 0 from max_eq_right hg]
      exact le_of_eq (by ring)
    · exact le_trans (sub_nonpos.mpr (gain_cost ((all_good n) hh).2 hg)) (F_nonneg _ _ _)
end
end BerryLow

namespace BerryLow
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (exchange monotone_gap swap_gap avg_le equal_actions swap_value)
noncomputable section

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

lemma diagonal {n : ℕ} {A B : Arm} (ho : s A ≤ s B) (he : p A = p B)
    (hb : p B*((n:ℝ)+1) ≤ 1) (hf : 0 ≤ G n A (D B)) :
    0 ≤ G (n+1) A B := by
  have h₁ := success_gain B ho he hb
  have hh : s B ≤ s (W B) := by rw [sW]; linarith
  have hr : p B * ((n:ℝ)+(s (W B)-s B)) ≤ 1 := by rw [sW]; linarith only [hb]
  have h₂ := loss_mono n ho he hh le_rfl hr
  rw [F_swap n B (W B)] at h₂
  rw [G_succ]
  unfold posAvg negAvg
  rw [F_eq n hf,he]
  linarith only [mul_le_mul_of_nonneg_left (h₂.trans h₁) (p_nonneg B),
    mul_nonneg (q_nonneg B) (J_nonneg n (D A) B)]

lemma low_gap (n : ℕ) {A B : Arm} (ho : s A ≤ s B) (he : p B ≤ p A)
    (hb : p B*(n:ℝ) ≤ 1) : 0 ≤ G n A B := by
  induction n generalizing A B with
  | zero => rw [G_zero]; exact sub_nonneg.mpr he
  | succ n ih =>
    rw [Nat.cast_succ] at hb
    obtain ⟨C,hs,hp,ha,hb'⟩ := lower_arm he
    refine le_trans ?_ (G_mono n.succ B ha hb')
    refine diagonal (hs.le.trans ho) hp hb ?_
    have h₁ : s C ≤ s (D B) := by rw [sD]; linarith only [hs,ho]
    have h₂ : p (D B) ≤ p C := (pD_lt B).le.trans_eq hp.symm
    apply ih h₁ h₂
    exact (mul_le_mul_of_nonneg_right (pD_lt B).le (Nat.cast_nonneg n)).trans
      (by linarith only [hb,p_pos B])

theorem uniform_low (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (ho : a+b ≤ c+d)
    (he : c/(c+d) ≤ a/(a+b)) (hr : (n:ℝ)*(c/(c+d)) ≤ 1) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  rw [mul_comm] at hr
  exact sub_nonneg.mp (low_gap n (A:=⟨a,b,ha,hb⟩) (B:=⟨c,d,hc,hd⟩) ho he hr)

theorem target_low : OMA.R_finance_berry_two_armed_bandit_R3_H2_R1.H1 := by
  intro k a b c d ha hb hc hd he ho _ _ hr _
  apply uniform_low (k+1) a b c d ha hb hc hd ho.le he.ge
  rwa [Nat.cast_succ]
end
end BerryLow

theorem OMA.solution : OMA.R_finance_berry_two_armed_bandit_R3_H2_R1.H1 := by
  exact BerryLow.target_low
