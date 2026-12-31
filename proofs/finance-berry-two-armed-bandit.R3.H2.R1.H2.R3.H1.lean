import OMAReductions.R_finance_berry_two_armed_bandit_R3_H2_R1_H2_R3
import Mathlib

-- Credit: @Magicalliuning (Liuning Peng), with OpenAI Codex.
-- Source: https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html
-- Adapted portions of the following proof have namespace and scope changes.
-- Credit: @JonRad2001 for the arm definitions, elementary exchange, K/T idea and gain lemmas.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6e465b48d2cfc7ffe9b22b0a9505328df9a7a2c2/proofs/finance-berry-two-armed-bandit.R3.H2.R1.H1.lean
-- Credit: @TommyMaHaoKun and @JasonZhu314 for exchange and the finite range.
-- Credit: @PythonProgrammer77 for the one-failure approach to rare successes.
-- Source: https://gist.github.com/PythonProgrammer77/6cece5a7d8e8d04f57fcdd5776b454e4
-- SPDX-License-Identifier: Apache-2.0

namespace BerryFirstContact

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
noncomputable section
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
end BerryLow

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- Uses BerryLow by @JonRad2001 (#405248), including the order and exchange
-- identities of @TommyMaHaoKun and @JasonZhu314. All indices count later pulls.
namespace BerryBuffer
open _root_.BerryFirstContact.BerryLow
open OMA.R_finance_berry_two_armed_bandit_R3 (avg_le)
noncomputable section

def lead (r : ℝ) (A : Arm) := A.a - r*s A

lemma win (r : ℝ) (A : Arm) : lead r (W A) = lead r A + (1-r) := by
  rw [lead,lead,sW]
  change A.a+1-r*(s A+1)=_
  ring
lemma lose (r : ℝ) (A : Arm) : lead r (D A) = lead r A - r := by
  rw [lead,lead,sD]
  change A.a-r*(s A+1)=_
  ring

/-- A condition on the two histories *before* changing the first mass.
Only the first replacement keeps its centered count. -/
structure Room (h : ℕ) (r : ℝ) (C B : Arm) : Prop where
  zero : 0 ≤ r
  one : r ≤ 1
  above : 0 ≤ lead r C
  mass : r*((h:ℝ) + s B - s C) ≤ 2*lead r C
  other : r*h ≤ lead r C + lead r B

variable {h : ℕ} {r : ℝ} {A B C : Arm}

lemma Room.up (e : Room (h+1) r C B) : Room h r (W C) B := by
  have m := e.mass
  have t := e.other
  rw [Nat.cast_succ] at m t
  refine ⟨e.zero,e.one,?_,?_,?_⟩
  · rw [win];linarith only [e.above,e.one]
  · rw [win,sW];linarith only [m]
  rw [win];linarith only [t]

lemma Room.left (e : Room (h+1) r C B) (hpos : r ≤ lead r C) :
    Room h r (D C) B := by
  have m := e.mass
  have t := e.other
  rw [Nat.cast_succ] at m t
  refine ⟨e.zero,e.one,?_,?_,?_⟩
  · rw [lose];exact sub_nonneg.mpr hpos
  · rw [lose,sD];linarith only [m]
  rw [lose];linarith only [t]

lemma Room.rival (e : Room (h+1) r C B) :
    Room h r C (W B) ∧ Room h r C (D B) := by
  have m := e.mass
  have t := e.other
  rw [Nat.cast_succ] at m t
  constructor
  · refine ⟨e.zero,e.one,e.above,?_,?_⟩
    · rw [sW];linarith only [m]
    rw [win];linarith only [t]
  refine ⟨e.zero,e.one,e.above,?_,?_⟩
  · rw [sD];linarith only [m]
  rw [lose];linarith only [t]

/-- Even when subsequent failures can invert the means, the first
crossing is on the side where the finite-range theorem makes the clip zero. -/
lemma Room.cross (e : Room (h+1) r C B) (drop : lead r C < r) :
    G h (D C) B ≤ 0 := by
  have m := e.mass
  have t := e.other
  rw [Nat.cast_succ] at m t
  have rp := lt_of_le_of_lt e.above drop
  have rr := mul_nonneg e.zero (Nat.cast_nonneg (α:=ℝ) h)
  have ord : s B ≤ s (D C) := by
    rw [sD]
    apply le_of_mul_le_mul_left _ rp
    linarith only [m,rr,drop]
  have lb : r ≤ p B := by
    rw [p,le_div_iff₀ (s_pos B)]
    unfold lead at t drop
    linarith only [t,rr,drop]
  have ub : p (D C) ≤ r := by
    rw [pD,div_le_iff₀ (add_pos (s_pos C) one_pos)]
    unfold lead at drop
    linarith only [drop]
  have span : s B+h ≤ s (D C)+4 := by
    rw [sD]
    apply le_of_mul_le_mul_left _ rp
    linarith only [m,drop,rp]
  rw [G_swap]
  exact neg_nonpos.mpr (sub_nonneg.mpr
    (OMA.R_finance_berry_two_armed_bandit_R3.finite_range h B.a B.b (D C).a (D C).b
      B.ha B.hb (D C).ha (D C).hb ord (ub.trans lb) span))

lemma mean_order (ho : s A ≤ s C) (he : lead r C = lead r A) (hc : 0 ≤ lead r C) :
    p C ≤ p A := by
  apply (div_le_div_iff₀ (s_pos C) (s_pos A)).mpr
  have z := mul_nonneg hc (sub_nonneg.mpr ho)
  unfold lead at he z
  linarith only [z,congrArg (fun x => x*s C) he]

theorem compare (e : Room h r C B) (ho : s A ≤ s C) (he : lead r C = lead r A) :
    G h C B ≤ G h A B := by
  induction h generalizing A C B with
  | zero =>
    rw [G_zero,G_zero]
    exact sub_le_sub (mean_order ho he e.above) le_rfl
  | succ h ih =>
    have up : J h (W C) B ≤ J h (W A) B :=
      max_le_max_right _ (ih e.up (by rw [sW,sW];linarith) (by rw [win,win,he]))
    have down : J h (D C) B ≤ J h (D A) B := by
      rcases le_or_gt r (lead r C) with high|low
      · exact max_le_max_right _ (ih (e.left high) (by rw [sD,sD];linarith) (by rw [lose,lose,he]))
      exact max_le ((e.cross low).trans (J_nonneg _ _ _)) (J_nonneg _ _ _)
    rw [G_succ,G_succ]
    apply sub_le_sub
    · exact avg_le (p_nonneg C) (p_lt C).le (mean_order ho he e.above) up down (J_order h A B)
    exact add_le_add
      (mul_le_mul_of_nonneg_left (max_le_max_right _ (neg_le_neg (ih e.rival.1 ho he))) (p_nonneg B))
      (mul_le_mul_of_nonneg_left (max_le_max_right _ (neg_le_neg (ih e.rival.2 ho he))) (q_nonneg B))

end
end BerryBuffer

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- K, T and their telescoping step are due to @JonRad2001 (#405248).
-- Here the bound on the number of future observations is removed when
-- the success parameter of the first arm is at most one.
namespace BerryBuffer
open _root_.BerryFirstContact.BerryLow
noncomputable section

lemma moveD (A : Arm) : p A-p (D A) = p A/(s A+1) := by
  rw [pD]
  have hs := s_pos A
  unfold p
  field_simp
  ring

lemma moveW (A : Arm) : p (W A)-p A = (1-p A)/(s A+1) := by
  rw [pW]
  have hs := s_pos A
  unfold p
  field_simp
  ring

lemma movePair (A : Arm) : p (W A)-p (D A) = 1/(s A+1) := by
  rw [pW,pD,← sub_div]
  simp

/-- A sharper terminal estimate at the kink p(A). -/
lemma neg_zero (A B : Arm) :
    negAvg 0 A B ≤ max (p B-p A) 0 + p A/(s B+1) := by
  have pos := s_pos B
  have h := p_avg B
  have o := p_nonneg B
  have q := q_nonneg B
  have y := p_nonneg A
  have e : negAvg 0 A B =
      p B * max (p (W B)-p A) 0 + (1-p B) * max (p (D B)-p A) 0 := by
    simp only [negAvg,F,G_zero,neg_sub]
  rw [e]
  rcases le_total (p B) (p A) with l|l
  · have low := (pD_lt B).le.trans l
    rw [max_eq_right (sub_nonpos.mpr low),mul_zero,add_zero,max_eq_right (sub_nonpos.mpr l),zero_add]
    have hi : max (p (W B)-p A) 0 ≤ 1/(s B+1) := by
      apply max_le _ (by positivity)
      rw [← movePair B]
      linarith only [low]
    exact (mul_le_mul_of_nonneg_left hi o).trans
      (by rw [← mul_div_assoc,mul_one]; gcongr)
  rw [max_eq_left (sub_nonneg.mpr l), max_eq_left (sub_nonneg.mpr (l.trans (p_ltW B).le))]
  rcases le_total (p A) (p (D B)) with d|d
  · rw [max_eq_left (sub_nonneg.mpr d)]
    linarith only [h,show 0 ≤ p A/(s B+1) by positivity]
  rw [max_eq_right (sub_nonpos.mpr d)]
  have r : p A-p (D B) ≤ p A/(s B+1) := by
    rw [pD,sub_le_iff_le_add,← add_div,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right l pos.le,ps B]
  have w := mul_le_of_le_one_left (sub_nonneg.mpr d)
    (show 1-p B ≤ 1 by linarith only [o])
  linarith only [h,r,w]

end
end BerryBuffer

-- Liuning Peng (@Magicalliuning) with OpenAI Codex.
-- Positive-part comparison along a single observed arm. The proof uses
-- the finite-range and potential identities of @JonRad2001 (#405248).
namespace BerryBuffer
open _root_.BerryFirstContact.BerryLow
open OMA.R_finance_berry_two_armed_bandit_R3 (avg_le)
open OMA.S_finance_berry_two_armed_bandit
noncomputable section

structure Assignment (X Y : Arm) (r : ℝ) : Prop where
  order : s X ≤ s Y
  small : p X = r
  large : p Y = r

/-- B and C are the posteriors of X and Y with the same observations.
The real parameter i counts observations. At least one success is recorded. -/
structure Axis (h : ℕ) (X Y B C : Arm) (i r : ℝ) : Prop where
  left : s B = s X+i
  right : s C = s Y+i
  count : 0 ≤ i
  same : lead r C = lead r B
  above : 0 ≤ lead r C
  good : 1 ≤ lead r C+r*i
  length : r*((h:ℝ)+i) ≤ 2

variable {h : ℕ} {X Y B C : Arm} {i r : ℝ}

lemma Assignment.pos (o : Assignment X Y r) : 0 < r := o.large ▸ p_pos Y
lemma Assignment.lt (o : Assignment X Y r) : r < 1 := o.large ▸ p_lt Y
lemma Assignment.left (o : Assignment X Y r) : lead r X=0 := by rw [lead,← o.small,ps,sub_self]
lemma Assignment.right (o : Assignment X Y r) : lead r Y=0 := by rw [lead,← o.large,ps,sub_self]

lemma Axis.order (e : Axis h X Y B C i r) (o : Assignment X Y r) : s B ≤ s C := by
  rw [e.left,e.right]
  exact add_le_add o.order le_rfl

lemma Axis.won (e : Axis (h+1) X Y B C i r) (o : Assignment X Y r) :
    Axis h X Y (W B) (W C) (i+1) r := by
  have b := e.length
  rw [Nat.cast_succ] at b
  refine ⟨?_,?_,by linarith only [e.count],?_,?_,?_,?_⟩
  · rw [sW,e.left];ring
  · rw [sW,e.right];ring
  · rw [win,win,e.same]
  · rw [win];linarith only [o.lt,e.above]
  · rw [win];linarith only [e.good]
  linarith only [b]

lemma Axis.lost (e : Axis (h+1) X Y B C i r) (stay : r ≤ lead r C) :
    Axis h X Y (D B) (D C) (i+1) r := by
  have b := e.length
  rw [Nat.cast_succ] at b
  refine ⟨?_,?_,by linarith only [e.count],?_,?_,?_,?_⟩
  · rw [sD,e.left];ring
  · rw [sD,e.right];ring
  · rw [lose,lose,e.same]
  · rw [lose];exact sub_nonneg.mpr stay
  · rw [lose];linarith only [e.good]
  linarith only [b]

lemma Axis.cross (e : Axis (h+1) X Y B C i r) (o : Assignment X Y r)
    (drop : lead r C < r) : G h (D C) X ≤ 0 := by
  have m : s X ≤ s (D C) := by rw [sD,e.right]; linarith only [e.count,o.order]
  have a : p (D C) ≤ r := by
    rw [pD,div_le_iff₀ (add_pos (s_pos C) one_pos)]
    unfold lead at drop
    linarith only [drop]
  have z := e.length
  rw [Nat.cast_succ] at z
  have b : s X+h ≤ s (D C)+4 := by
    rw [sD,e.right]
    apply le_of_mul_le_mul_left _ o.pos
    linarith only [e.good,z,drop,mul_le_mul_of_nonneg_left o.order o.pos.le,o.pos]
  rw [G_swap]
  exact neg_nonpos.mpr (sub_nonneg.mpr
    (OMA.R_finance_berry_two_armed_bandit_R3.finite_range h X.a X.b (D C).a (D C).b
      X.ha X.hb (D C).ha (D C).hb m (a.trans_eq o.small.symm) b))

lemma Axis.success (e : Axis h X Y B C i r) (o : Assignment X Y r) :
    X.a + 1 ≤ B.a := by
  have e1 := e.good
  rw [e.same,lead,e.left] at e1
  have ex : r*s X = X.a := by rw [← o.small,ps]
  linarith only [e1,ex]

/-- Once the opponent has a success, both mass changes can be compared
separately via the lower-mass pair (B,W X). -/
theorem both_observed (e : Axis (h+1) X Y B C i r) (o : Assignment X Y r) :
    F h B (W Y) ≤ F h C (W X) := by
  have u := e.length
  rw [Nat.cast_succ] at u
  have z := mul_le_mul_of_nonneg_left o.order o.pos.le
  have c : Room h r C (W X) := by
    refine ⟨o.pos.le,o.lt.le,e.above,?_,?_⟩
    · rw [sW,e.right]
      linarith only [u,z,e.good]
    rw [win,o.left]
    linarith only [u,e.good]
  have y : Room h r (W Y) B := by
    refine ⟨o.pos.le,o.lt.le,?_,?_,?_⟩
    · rw [win,o.right];linarith only [o.lt]
    · rw [win,o.right,sW,e.left]
      linarith only [u,z]
    rw [win,o.right,← e.same]
    linarith only [u,e.good]
  have lhs := compare (A:=B) c (e.order o) e.same
  have rhs := compare (A:=W X) y (by rw [sW,sW];exact add_le_add o.order le_rfl)
    (by rw [win,win,o.right,o.left])
  rw [G_swap h (W Y) B,G_swap h (W X) B] at rhs
  exact max_le_max_right _ (rhs.trans (neg_le_neg lhs))

def SafeGain (n : ℕ) (X Y : Arm) (r : ℝ) : Prop :=
  ∀ (k : ℕ) (B C : Arm) (i : ℝ), Axis (k+1) X Y B C i r → (k:ℝ)+1+i ≤ n →
    0 < G k (D Y) B → negAvg k Y B ≤ p Y * J k (W Y) B

lemma gain_exchange (k : ℕ) (B Y : Arm) : posAvg k B Y = negAvg k Y B := by
  rw [posAvg,negAvg,F_swap,F_swap]

theorem axis_compare {n : ℕ} (o : Assignment X Y r) (safe : SafeGain n X Y r)
    (e : Axis h X Y B C i r) (limit : (h:ℝ)+i ≤ n) :
    J h C X ≤ J h B Y := by
  induction h generalizing B C i with
  | zero =>
    unfold J
    rw [G_zero,G_zero,o.small,o.large]
    exact max_le_max_right _ (sub_le_sub (mean_order (e.order o) e.same e.above) le_rfl)
  | succ h ih =>
    rw [Nat.cast_succ] at limit
    have u := ih (e.won o) (by linarith only [limit])
    have d : J h (D C) X ≤ J h (D B) Y := by
      rcases le_or_gt r (lead r C) with stay|drop
      · exact ih (e.lost stay) (by linarith only [limit])
      exact max_le ((e.cross o drop).trans (J_nonneg _ _ _)) (J_nonneg _ _ _)
    have pos : posAvg h C X ≤ posAvg h B Y :=
      avg_le (p_nonneg C) (p_lt C).le (mean_order (e.order o) e.same e.above) u d (J_order h B Y)
    have neg : p Y * F h B (W Y) ≤ negAvg h C X := by
      rw [o.large,← o.small]
      exact (mul_le_mul_of_nonneg_left (both_observed e o) (p_nonneg X)).trans (F_cost h C X)
    rcases le_or_gt (G h (D Y) B) 0 with nonpos|strict
    · have f : F h B (D Y) = 0 := by rw [F_swap,J,max_eq_right nonpos]
      have cost : negAvg h B Y ≤ negAvg h C X := by
        rw [negAvg,f,mul_zero,add_zero]
        exact neg
      apply max_le_max_right
      rw [G_succ,G_succ]
      exact sub_le_sub pos cost
    have cost := safe h B C i e limit strict
    rw [← F_swap h B (W Y),← gain_exchange] at cost
    have gone : G (h+1) C X ≤ 0 := by rw [G_succ];exact sub_nonpos.mpr (pos.trans (cost.trans neg))
    exact max_le (gone.trans (J_nonneg _ _ _)) (J_nonneg _ _ _)

theorem equal_safe (n : ℕ) (o : Assignment X Y r) (safe : SafeGain n X Y r)
    (len : r*n ≤ 2) : 0 ≤ G n X Y := by
  suffices all : ∀ h : ℕ, h ≤ n → 0 ≤ G h X Y from all n le_rfl
  intro h
  induction h with
  | zero => intro _; rw [G_zero,o.small,o.large,sub_self]
  | succ h ih =>
    intro le
    have v : 0 ≤ G h X (D Y) := (ih (by omega)).trans
      (G_anti h X (B:=D Y) (C:=Y) le_rfl (le_add_of_nonneg_right zero_le_one))
    have lim : (h:ℝ)+1 ≤ n := by exact_mod_cast le
    have e : Axis h X Y (W X) (W Y) 1 r := by
      refine ⟨sW X,sW Y,zero_le_one,?_,?_,?_,?_⟩
      · rw [win,win,o.left,o.right]
      · rw [win,o.right];linarith only [o.lt]
      · rw [win,o.right];linarith
      exact (mul_le_mul_of_nonneg_left lim o.pos.le).trans len
    have a := axis_compare o safe e lim
    rw [G_succ,posAvg,negAvg,F_eq h v,mul_zero,add_zero,F_swap,o.small,o.large]
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left a o.pos.le).trans
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr o.lt.le) (J_nonneg _ _ _))))

end
end BerryBuffer

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- Optimize the coefficient of the negative part in JonRad2001's K,T.
namespace BerryBuffer
open _root_.BerryFirstContact.BerryLow
noncomputable section

def Lk (m : ℕ) (A B : Arm) :=
  F (m+1) A B - (1+1/s A)*F m (D A) B + p A*F m (W A) B

def Lt (m : ℕ) (A B : Arm) :=
  negAvg m A B - p A*J m (W A) B - (1+1/s A)*F m (D A) B + p A*F m (W A) B

lemma terminal_high {A B : Arm} (high : p A ≤ p B) :
    negAvg 0 A B ≤ p B-p A + (1-p B)*(p A/(s B+1)) := by
  have pos := s_pos B
  have e : negAvg 0 A B =
      p B * max (p (W B)-p A) 0 + (1-p B) * max (p (D B)-p A) 0 := by
    simp only [negAvg,F,G_zero,neg_sub]
  rw [e,max_eq_left (sub_nonneg.mpr (high.trans (p_ltW B).le))]
  rcases le_total (p A) (p (D B)) with d|d
  · rw [max_eq_left (sub_nonneg.mpr d)]
    linarith only [p_avg B,mul_nonneg (q_nonneg B)
      (div_nonneg (p_nonneg A) (add_pos pos one_pos).le)]
  rw [max_eq_right (sub_nonpos.mpr d)]
  have u : p A-p (D B) ≤ p A/(s B+1) := by
    rw [pD,sub_le_iff_le_add,← add_div,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right high pos.le,ps B]
  linarith only [p_avg B,mul_le_mul_of_nonneg_left u (q_nonneg B)]

lemma upper_term (A : Arm) (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (width : (A.a-1)*(A.b-1) ≤ 2) :
    y-p A+(1-y)*(p A/(s A+1))-p A*(p (W A)-y) -
      (1+1/s A)*(y-p (D A)) ≤ 0 := by
  have hs := s_pos A
  have k : s A*(A.a-1)-1 ≤ A.a^2 := by unfold s; linarith only [width]
  have sign : (s A*(A.a-1)-1)*y ≤ A.a^2 :=
    (mul_le_mul_of_nonneg_right k hy).trans (mul_le_of_le_one_right (sq_nonneg _) hy')
  rw [pW,pD]
  unfold p
  field_simp
  linarith only [sign]

lemma start_bound {A B : Arm} (ord : s A ≤ s B) (width : (A.a-1)*(A.b-1) ≤ 2) :
    Lt 0 A B ≤ 0 := by
  have C : p A/(s B+1) ≤ p A/(s A+1) :=
    div_le_div_of_nonneg_left (p_nonneg A) (add_pos (s_pos A) one_pos) (by linarith)
  have d : p B-p (D A) ≤ F 0 (D A) B := by
    rw [F,G_zero,neg_sub];exact le_max_left _ _
  have hs := s_pos A
  unfold Lt
  rw [F_J 0 (W A) B,G_zero]
  rcases le_total (p A) (p B) with o|o
  · linarith only [terminal_high o,upper_term A (p B) (p_nonneg B) (p_lt B).le width,
      mul_le_mul_of_nonneg_left C (q_nonneg B),
      mul_le_mul_of_nonneg_left d (show 0 ≤ 1+1/s A by positivity)]
  have t := neg_zero A B
  rw [max_eq_right (sub_nonpos.mpr o),zero_add] at t
  have w : p A*(p (W A)-p (D A)) = p A/(s A+1) := by
    rw [movePair,← mul_div_assoc,mul_one]
  linarith only [t,C,w,mul_le_mul_of_nonneg_left d (p_nonneg A),
    mul_nonneg (q_nonneg A) (F_nonneg 0 (D A) B),
    mul_nonneg (show 0 ≤ 1/s A by positivity) (F_nonneg 0 (D A) B)]

lemma split_potential (m : ℕ) (A B : Arm) :
    Lt (m+1) A B =
      p B * Lk m A (W B) + (1-p B) * Lk m A (D B) -
      (1+1/s A)*(J (m+1) (D A) B-(1-p (D A))*J m (D (D A)) B) -
      p A*p (W A)*(J m (W (W A)) B-J m (W (D A)) B) := by
  have id : (1+1/s A)*p (D A) = p A := by
    rw [pD];unfold p
    have := s_pos A
    field_simp
  unfold Lt Lk
  rw [F_succ m (D A) B,F_succ m (W A) B]
  unfold posAvg negAvg
  rw [show D (W A)=W (D A) from rfl]
  linear_combination (J m (W (D A)) B)*id

lemma combined {m : ℕ} {A B : Arm} (h : Lt m A B ≤ 0) :
    Lk m A B ≤ 0 ∧ gain m A B := by
  have hs := s_pos A
  constructor
  · rcases le_or_gt 0 (G (m+1) A B) with hg|hg
    · unfold Lk
      rw [F_eq _ hg]
      linarith only [mul_le_mul_of_nonneg_left (F_order m A B) (p_nonneg A),
        mul_nonneg (q_nonneg A) (F_nonneg m (D A) B),
        mul_nonneg (show 0 ≤ 1/s A by positivity) (F_nonneg m (D A) B)]
    unfold Lk
    rw [show F (m+1) A B = -G (m+1) A B from max_eq_left (neg_nonneg.mpr hg.le),G_succ]
    unfold posAvg
    unfold Lt at h
    linarith only [h,mul_nonneg (q_nonneg A) (J_nonneg m (D A) B)]
  rcases le_or_gt (G m (D A) B) 0 with nonpos|pos
  · exact gain_weak nonpos
  unfold Lt at h
  rw [F_eq _ pos.le] at h
  unfold gain
  refine le_trans ?_ (show G (m+1) A B ≤ J (m+1) A B from le_max_left _ _)
  rw [G_succ,posAvg]
  linarith only [h,mul_nonneg (p_nonneg A) (F_nonneg m (W A) B)]

theorem interval_gain (m : ℕ) {A B : Arm} (success : A.a ≤ B.a) (ord : s A ≤ s B) (width : 1 < A.a → (A.a-1)*(A.b+m-1) ≤ 2) :
    Lk m A B ≤ 0 ∧ gain m A B := by
  induction m generalizing A B with
  | zero =>
    rw [Nat.cast_zero,add_zero] at width
    apply combined
    apply start_bound ord
    rcases lt_or_ge 1 A.a with b|b
    · exact width b
    linarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr b) A.hb.le,A.ha]
  | succ m ih =>
    rw [Nat.cast_succ] at width
    have prev : gain m (D A) B := by
      rcases le_or_gt (s (D A)) (s B) with cmp|cmp
      · exact (ih (A:=D A) (B:=B) success cmp
          (fun g => show (A.a-1)*(A.b+1+(m:ℝ)-1) ≤ 2 by linarith only [width g])).2
      apply gain_weak
      apply G_bad m (show (D (D A)).a ≤ B.a from success)
      change B.b ≤ A.b+1+1
      rw [sD] at cmp
      unfold s at cmp
      linarith only [cmp,success]
    have lim : 1 < A.a → (A.a-1)*(A.b+m-1) ≤ 2 := by intro z; linarith only [width z,z]
    have u := (ih (A:=A) (B:=W B) (success.trans (le_add_of_nonneg_right zero_le_one))
      (by rw [sW];linarith only [ord]) lim).1
    have v := (ih (A:=A) (B:=D B) success (by rw [sD];linarith only [ord]) lim).1
    apply combined
    rw [split_potential]
    have hs := s_pos A
    have d := J_order m (W A) B
    rw [show D (W A)=W (D A) from rfl] at d
    unfold gain at prev
    exact sub_nonpos.mpr (le_trans (sub_nonpos.mpr (le_trans
      (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (p_nonneg B) u)
        (mul_nonpos_of_nonneg_of_nonpos (q_nonneg B) v))
      (mul_nonneg (by positivity) (sub_nonneg.mpr prev))))
      (mul_nonneg (mul_nonneg (p_nonneg A) (p_nonneg (W A))) (sub_nonneg.mpr d)))

end
end BerryBuffer

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- A bound on the two initial parameters of the second arm, not its mass alone.
namespace BerryBuffer
open _root_.BerryFirstContact.BerryLow
open OMA.S_finance_berry_two_armed_bandit
noncomputable section

lemma right_lead {X Y B C : Arm} {i r : ℝ} {h : ℕ}
    (e : Axis h X Y B C i r) (o : Assignment X Y r) : p Y ≤ p B := by
  rw [o.large,p,le_div_iff₀ (s_pos B)]
  exact sub_nonneg.mp (show 0 ≤ lead r B by rw [← e.same];exact e.above)

end
end BerryBuffer

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryBuffer
open _root_.BerryFirstContact.BerryLow
open OMA.S_finance_berry_two_armed_bandit
noncomputable section

def ExceptionAt (n : ℕ) : Prop :=
  ∃ (m : ℕ) (x y u v : ℝ), 0 < m ∧ m < n ∧ 1 < x ∧ 0 < y ∧ 0 < u ∧ 0 < v ∧
    x < u ∧ y+1 < v ∧ x/(x+y) ≤ u/(u+v) ∧
    x/(x+y)*((m:ℝ)+1+(u+v-(x+y))) ≤ 2 ∧
    2 < (x-1)*(y+m-1) ∧
    pullSecond m x (y+1) u v < pullFirst m x (y+1) u v ∧
    pullFirst m x y (u+1) v < pullSecond m x y (u+1) v ∧
    x/(x+y)*(pullFirst m (x+1) y u v - pullSecond m (x+1) y u v) <
      u/(u+v)*(pullSecond m x y (u+1) v - pullFirst m x y (u+1) v)

lemma extract {n k : ℕ} {Y B : Arm} (kn : k < n)
    (cmp : p Y ≤ p B) (mass : s (D Y) < s B)
    (lim : p Y*((k:ℝ)+1+(s B-s Y)) ≤ 2)
    (pos : 0 < G k (D Y) B) (bad : p Y*J k (W Y) B < negAvg k Y B) :
    ExceptionAt n := by
  have kpos : 0 < k := by
    by_contra! e
    have eq : k = 0 := by omega
    rw [eq,G_zero] at pos
    linarith only [pos,cmp,pD_lt Y]
  have ord : s Y < s B := by rw [sD] at mass;linarith
  have wins : Y.a < B.a := by
    rw [← ps,← ps]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left ord (p_pos Y))
      (mul_le_mul_of_nonneg_right cmp (s_pos B).le)
  have losses : Y.b+1 < B.b := by
    by_contra! low
    exact pos.not_ge (G_bad k (A:=D Y) (B:=B) wins.le low)
  have large : ¬ (1 < Y.a → (Y.a-1)*(Y.b+k-1) ≤ 2) := by
    intro w
    exact bad.not_ge (gain_cost (interval_gain k wins.le ord.le w).2 pos)
  push Not at large
  obtain ⟨big,width⟩ := large
  have f : F k Y (D B) = 0 := F_eq k (pos.le.trans (G_fail k Y B))
  rw [negAvg,f,mul_zero,add_zero] at bad
  have opp : G k Y (W B) < 0 := by
    by_contra! ge
    rw [F_eq k ge,mul_zero] at bad
    exact bad.not_ge (mul_nonneg (p_nonneg Y) (J_nonneg _ _ _))
  rw [J_eq _ (pos.le.trans (G_order k Y B)),F,max_eq_left (neg_nonneg.mpr opp.le)] at bad
  unfold G at bad
  rw [neg_sub] at bad
  exact ⟨k,Y.a,Y.b,B.a,B.b,kpos,kn,big,Y.hb,B.ha,B.hb,wins,losses,cmp,lim,width,
    sub_pos.mp pos,sub_neg.mp opp,bad⟩

theorem transfer (n : ℕ) (X Y : Arm) (ord : s X ≤ s Y) (mean : p Y ≤ p X)
    (len : p Y*n ≤ 2) (no : ¬ ExceptionAt n) :
    0 ≤ G n X Y := by
  induction n using Nat.strong_induction_on generalizing X Y with
  | h n ih =>
    obtain ⟨U,eq,me,ua,ub⟩ := lower_arm mean
    have o : Assignment U Y (p Y) := ⟨eq.le.trans ord,me,rfl⟩
    apply le_trans _ (G_mono n Y ua ub)
    apply equal_safe n o _ len
    intro k B C i e bound pos
    have kn : k < n := by
      have h : (k:ℝ) < n := by linarith only [bound,e.count]
      exact_mod_cast h
    have cmp := right_lead e o
    have mass : s (D Y) < s B := by
      by_contra! m
      have lim : p (D Y)*k ≤ 2 := by
        have kl : (k:ℝ) ≤ n := by exact_mod_cast kn.le
        exact (mul_le_mul (pD_lt Y).le kl (Nat.cast_nonneg _) (p_nonneg Y)).trans len
      have below := ih k kn B (D Y) m ((pD_lt Y).le.trans cmp) lim (by
        rintro ⟨j,x,y,u,v,hj,jk,tail⟩
        exact no ⟨j,x,y,u,v,hj,jk.trans kn,tail⟩)
      rw [G_swap] at below
      exact pos.not_ge (neg_nonneg.mp below)
    have lim : p Y*((k:ℝ)+1+(s B-s Y)) ≤ 2 := by
      rw [e.left]
      exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [bound,o.order]) (p_nonneg Y)) len
    by_contra! bad
    exact no (extract kn cmp mass lim pos bad)

theorem first_contact : OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H2_R3.H1 := by
  intro n a b c d ha hb hc hd hs he len neg
  change ExceptionAt n
  by_contra h
  exact neg.not_ge (sub_nonneg.mp (transfer n ⟨a,b,ha,hb⟩ ⟨c,d,hc,hd⟩ hs he
    (by rw [mul_comm];exact len) h))

end
end BerryBuffer

end BerryFirstContact

theorem OMA.solution : OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H2_R3.H1 := by
  exact BerryFirstContact.BerryBuffer.first_contact
