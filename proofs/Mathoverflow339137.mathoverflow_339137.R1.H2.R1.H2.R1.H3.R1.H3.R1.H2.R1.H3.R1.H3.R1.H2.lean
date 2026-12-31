import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
# Degree ten with a positive quadratic coefficient and no cubic term

The letters pi and qi denote the two sets of coefficients. Positivity of
p2 forces q3 to be positive, since p2 + q2 is less than one and p3 is zero.
The degree ten coefficient then gives p7 = p9 = q8 = q9 = q10 = 0.
The sixteen cases specify which of p4, p5, p6, p8 are positive.

Within a case, a positive convolution coefficient equals one and a
vanishing one forces each of its nonnegative summands to vanish.
Each resulting polynomial identity equates a strictly positive sum
to zero. The integer multipliers come from linear programming, with
each identity checked directly in Lean.
-/

namespace Supp

private def Binary (x : ℝ) : Prop := x = 0 ∨ x = 1

private lemma one {x : ℝ} (h : Binary x) (hx : 0 < x) : x = 1 :=
  h.resolve_left hx.ne'

set_option maxHeartbeats 40000000 in
private lemma pattern0 (p1 p2 q1 q2 q3 q4 q5 q6 q7 q11 q12 q13 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hq1 : 0 < q1) (hq2 : 0 ≤ q2) (hq3 : 0 < q3)
    (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq11 : 0 ≤ q11)
    (hq12 : 0 ≤ q12) (hq13 : 0 ≤ q13)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (q2 + p1*q1 + p2))
    (e3 : Binary (q3 + p1*q2 + p2*q1))
    (e4 : Binary (q4 + p1*q3 + p2*q2))
    (e5 : Binary (q5 + p1*q4 + p2*q3))
    (e6 : Binary (q6 + p1*q5 + p2*q4))
    (e7 : Binary (q7 + p1*q6 + p2*q5))
    (e8 : Binary (p1*q7 + p2*q6))
    (e9 : Binary (p2*q7))
    (e11 : Binary (q11 + q1))
    (e12 : Binary (q12 + p1*q11 + q2))
    (e13 : Binary (q13 + p1*q12 + p2*q11 + q3)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e5 := one e5 (by positivity)
  have e11 := one e11 (by positivity)
  have e13 := one e13 (by positivity)
  rcases e6 with hzero | e6
  · have zq4 : q4 = 0 := by
      by_contra h
      have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
      have bad : 0 < q6 + p1*q5 + p2*q4 := by positivity
      exact bad.ne' hzero
    have zq5 : q5 = 0 := by
      by_contra h
      have pos : 0 < q5 := lt_of_le_of_ne hq5 (Ne.symm h)
      have bad : 0 < q6 + p1*q5 + p2*q4 := by positivity
      exact bad.ne' hzero
    have zq6 : q6 = 0 := by
      by_contra h
      have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
      have bad : 0 < q6 + p1*q5 + p2*q4 := by positivity
      exact bad.ne' hzero
    simp only [zq4, zq5, zq6, add_zero, mul_zero, zero_add] at e4 e5 e7 e8
    rcases e7 with hzero | e7
    · have zq7 : q7 = 0 := by
        by_contra h
        have pos : 0 < q7 := lt_of_le_of_ne hq7 (Ne.symm h)
        have bad : 0 < q7 := by positivity
        exact bad.ne' hzero
      simp only [zq7, mul_zero] at e8 e9
      rcases e12 with hzero | e12
      · have zq2 : q2 = 0 := by
          by_contra h
          have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
          have bad : 0 < q12 + p1*q11 + q2 := by positivity
          exact bad.ne' hzero
        have zq11 : q11 = 0 := by
          by_contra h
          have pos : 0 < q11 := lt_of_le_of_ne hq11 (Ne.symm h)
          have bad : 0 < q12 + p1*q11 + q2 := by positivity
          exact bad.ne' hzero
        have zq12 : q12 = 0 := by
          by_contra h
          have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
          have bad : 0 < q12 + p1*q11 + q2 := by positivity
          exact bad.ne' hzero
        simp only [zq2, zq11, zq12, add_zero, mul_zero, zero_add] at e2 e3 e4 e11 e13
        have contradiction : 0 < q1*q3 + p2*q1 := by positivity
        apply contradiction.ne'
        linear_combination
          (q3) * e1 +
          (1) * e3 +
          (- 1) * e4
      · have contradiction : 0 < q2 + p1*q1 + p2*p1*q2 + p2^2*q1 := by positivity
        apply contradiction.ne'
        linear_combination
          (1) * e2 +
          (p2) * e3 +
          (- 1) * e5
    · rcases e8 with hzero | e8
      · have zq7 : q7 = 0 := by
          by_contra h
          have pos : 0 < q7 := lt_of_le_of_ne hq7 (Ne.symm h)
          have bad : 0 < p1*q7 := by positivity
          exact bad.ne' hzero
        simp only [zq7, mul_zero] at e7 e9
        norm_num at e7
      · rcases e9 with hzero | e9
        · have zq7 : q7 = 0 := by
            by_contra h
            have pos : 0 < q7 := lt_of_le_of_ne hq7 (Ne.symm h)
            have bad : 0 < p2*q7 := by positivity
            exact bad.ne' hzero
          simp only [zq7, mul_zero] at e7 e8
          norm_num at e7
        · rcases e12 with hzero | e12
          · have zq2 : q2 = 0 := by
              by_contra h
              have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
              have bad : 0 < q12 + p1*q11 + q2 := by positivity
              exact bad.ne' hzero
            have zq11 : q11 = 0 := by
              by_contra h
              have pos : 0 < q11 := lt_of_le_of_ne hq11 (Ne.symm h)
              have bad : 0 < q12 + p1*q11 + q2 := by positivity
              exact bad.ne' hzero
            have zq12 : q12 = 0 := by
              by_contra h
              have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
              have bad : 0 < q12 + p1*q11 + q2 := by positivity
              exact bad.ne' hzero
            simp only [zq2, zq11, zq12, add_zero, mul_zero, zero_add] at e2 e3 e4 e11 e13
            have contradiction : 0 < q1*q3 + p2*q1 := by positivity
            apply contradiction.ne'
            linear_combination
              (q3) * e1 +
              (1) * e3 +
              (- 1) * e4
          · have contradiction : 0 < q1^2 + p1*q1 := by positivity
            apply contradiction.ne'
            linear_combination
              (1 + q1) * e1 +
              (p1) * e7 +
              (- 1) * e8
  · rcases e7 with hzero | e7
    · have zq5 : q5 = 0 := by
        by_contra h
        have pos : 0 < q5 := lt_of_le_of_ne hq5 (Ne.symm h)
        have bad : 0 < q7 + p1*q6 + p2*q5 := by positivity
        exact bad.ne' hzero
      have zq6 : q6 = 0 := by
        by_contra h
        have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
        have bad : 0 < q7 + p1*q6 + p2*q5 := by positivity
        exact bad.ne' hzero
      have zq7 : q7 = 0 := by
        by_contra h
        have pos : 0 < q7 := lt_of_le_of_ne hq7 (Ne.symm h)
        have bad : 0 < q7 + p1*q6 + p2*q5 := by positivity
        exact bad.ne' hzero
      simp only [zq5, zq6, zq7, add_zero, mul_zero, zero_add] at e5 e6 e8 e9
      rcases e12 with hzero | e12
      · have zq2 : q2 = 0 := by
          by_contra h
          have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
          have bad : 0 < q12 + p1*q11 + q2 := by positivity
          exact bad.ne' hzero
        have zq11 : q11 = 0 := by
          by_contra h
          have pos : 0 < q11 := lt_of_le_of_ne hq11 (Ne.symm h)
          have bad : 0 < q12 + p1*q11 + q2 := by positivity
          exact bad.ne' hzero
        have zq12 : q12 = 0 := by
          by_contra h
          have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
          have bad : 0 < q12 + p1*q11 + q2 := by positivity
          exact bad.ne' hzero
        simp only [zq2, zq11, zq12, add_zero, mul_zero, zero_add] at e2 e3 e4 e11 e13
        have contradiction : 0 < p1*q1 + p2*p1*q3 := by positivity
        apply contradiction.ne'
        linear_combination
          (1) * e2 +
          (p2) * e4 +
          (- 1) * e6
      · have contradiction : 0 < q2 + p1*q1 + p2*p1*q3 + p2^2*q2 := by positivity
        apply contradiction.ne'
        linear_combination
          (1) * e2 +
          (p2) * e4 +
          (- 1) * e6
    · rcases e8 with hzero | e8
      · have zq6 : q6 = 0 := by
          by_contra h
          have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
          have bad : 0 < p1*q7 + p2*q6 := by positivity
          exact bad.ne' hzero
        have zq7 : q7 = 0 := by
          by_contra h
          have pos : 0 < q7 := lt_of_le_of_ne hq7 (Ne.symm h)
          have bad : 0 < p1*q7 + p2*q6 := by positivity
          exact bad.ne' hzero
        simp only [zq6, zq7, add_zero, mul_zero, zero_add] at e6 e7 e9
        rcases e12 with hzero | e12
        · have zq2 : q2 = 0 := by
            by_contra h
            have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
            have bad : 0 < q12 + p1*q11 + q2 := by positivity
            exact bad.ne' hzero
          have zq11 : q11 = 0 := by
            by_contra h
            have pos : 0 < q11 := lt_of_le_of_ne hq11 (Ne.symm h)
            have bad : 0 < q12 + p1*q11 + q2 := by positivity
            exact bad.ne' hzero
          have zq12 : q12 = 0 := by
            by_contra h
            have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
            have bad : 0 < q12 + p1*q11 + q2 := by positivity
            exact bad.ne' hzero
          simp only [zq2, zq11, zq12, add_zero, mul_zero, zero_add] at e2 e3 e4 e11 e13
          have contradiction : 0 < p1*q1 + p2*p1*q4 + p2^2*q3 := by positivity
          apply contradiction.ne'
          linear_combination
            (1) * e2 +
            (p2) * e5 +
            (- 1) * e7
        · have contradiction : 0 < q2 + p1*q1 + p2*p1*q4 + p2^2*q3 := by positivity
          apply contradiction.ne'
          linear_combination
            (1) * e2 +
            (p2) * e5 +
            (- 1) * e7
      · rcases e9 with hzero | e9
        · have zq7 : q7 = 0 := by
            by_contra h
            have pos : 0 < q7 := lt_of_le_of_ne hq7 (Ne.symm h)
            have bad : 0 < p2*q7 := by positivity
            exact bad.ne' hzero
          simp only [zq7, mul_zero, zero_add] at e7 e8
          rcases e12 with hzero | e12
          · have zq2 : q2 = 0 := by
              by_contra h
              have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
              have bad : 0 < q12 + p1*q11 + q2 := by positivity
              exact bad.ne' hzero
            have zq11 : q11 = 0 := by
              by_contra h
              have pos : 0 < q11 := lt_of_le_of_ne hq11 (Ne.symm h)
              have bad : 0 < q12 + p1*q11 + q2 := by positivity
              exact bad.ne' hzero
            have zq12 : q12 = 0 := by
              by_contra h
              have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
              have bad : 0 < q12 + p1*q11 + q2 := by positivity
              exact bad.ne' hzero
            simp only [zq2, zq11, zq12, add_zero, mul_zero, zero_add] at e2 e3 e4 e11 e13
            have contradiction : 0 < p1*q1 + p2*p1*q5 + p2^2*q4 := by positivity
            apply contradiction.ne'
            linear_combination
              (1) * e2 +
              (p2) * e6 +
              (- 1) * e8
          · have contradiction : 0 < q2 + p1*q1 + p2*p1*q5 + p2^2*q4 := by positivity
            apply contradiction.ne'
            linear_combination
              (1) * e2 +
              (p2) * e6 +
              (- 1) * e8
        · rcases e12 with hzero | e12
          · have zq2 : q2 = 0 := by
              by_contra h
              have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
              have bad : 0 < q12 + p1*q11 + q2 := by positivity
              exact bad.ne' hzero
            have zq11 : q11 = 0 := by
              by_contra h
              have pos : 0 < q11 := lt_of_le_of_ne hq11 (Ne.symm h)
              have bad : 0 < q12 + p1*q11 + q2 := by positivity
              exact bad.ne' hzero
            have zq12 : q12 = 0 := by
              by_contra h
              have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
              have bad : 0 < q12 + p1*q11 + q2 := by positivity
              exact bad.ne' hzero
            simp only [zq2, zq11, zq12, add_zero, mul_zero, zero_add] at e2 e3 e4 e11 e13
            have contradiction : 0 < p1*q1 + p2*p1*q6 + p2^2*q5 := by positivity
            apply contradiction.ne'
            linear_combination
              (1) * e2 +
              (p2) * e7 +
              (- 1) * e9
          · have contradiction : 0 < q2 + p1*q1 + p2*p1*q6 + p2^2*q5 := by positivity
            apply contradiction.ne'
            linear_combination
              (1) * e2 +
              (p2) * e7 +
              (- 1) * e9

set_option maxHeartbeats 40000000 in
private lemma pattern1 (p1 p2 p4 q1 q2 q3 q4 q5 q7 q11 q12 q13 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp4 : 0 < p4) (hq1 : 0 < q1) (hq2 : 0 ≤ q2)
    (hq3 : 0 < q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq7 : 0 ≤ q7) (hq11 : 0 ≤ q11)
    (hq12 : 0 ≤ q12) (hq13 : 0 ≤ q13)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (q2 + p1*q1 + p2))
    (e3 : Binary (q3 + p1*q2 + p2*q1))
    (e4 : Binary (q4 + p1*q3 + p2*q2 + p4))
    (e5 : Binary (q5 + p1*q4 + p2*q3 + p4*q1))
    (e6 : Binary (p1*q5 + p2*q4 + p4*q2))
    (e7 : Binary (q7 + p2*q5 + p4*q3))
    (e8 : Binary (p1*q7 + p4*q4))
    (e9 : Binary (p2*q7 + p4*q5))
    (e11 : Binary (q11 + p4*q7 + q1))
    (e12 : Binary (q12 + p1*q11 + q2))
    (e13 : Binary (q13 + p1*q12 + p2*q11 + q3)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e5 := one e5 (by positivity)
  have e7 := one e7 (by positivity)
  have e11 := one e11 (by positivity)
  have e13 := one e13 (by positivity)
  rcases e6 with hzero | e6
  · have zq2 : q2 = 0 := by
      by_contra h
      have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
      have bad : 0 < p1*q5 + p2*q4 + p4*q2 := by positivity
      exact bad.ne' hzero
    have zq4 : q4 = 0 := by
      by_contra h
      have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
      have bad : 0 < p1*q5 + p2*q4 + p4*q2 := by positivity
      exact bad.ne' hzero
    have zq5 : q5 = 0 := by
      by_contra h
      have pos : 0 < q5 := lt_of_le_of_ne hq5 (Ne.symm h)
      have bad : 0 < p1*q5 + p2*q4 + p4*q2 := by positivity
      exact bad.ne' hzero
    simp only [zq2, zq4, zq5, add_zero, mul_zero, zero_add] at e2 e3 e4 e5 e7 e8 e9 e12
    rcases e8 with hzero | e8
    · have zq7 : q7 = 0 := by
        by_contra h
        have pos : 0 < q7 := lt_of_le_of_ne hq7 (Ne.symm h)
        have bad : 0 < p1*q7 := by positivity
        exact bad.ne' hzero
      simp only [zq7, add_zero, mul_zero, zero_add] at e7 e9 e11
      rcases e12 with hzero | e12
      · have zq11 : q11 = 0 := by
          by_contra h
          have pos : 0 < q11 := lt_of_le_of_ne hq11 (Ne.symm h)
          have bad : 0 < q12 + p1*q11 := by positivity
          exact bad.ne' hzero
        have zq12 : q12 = 0 := by
          by_contra h
          have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
          have bad : 0 < q12 + p1*q11 := by positivity
          exact bad.ne' hzero
        simp only [zq11, zq12, add_zero, mul_zero, zero_add] at e11 e13
        have contradiction : 0 < p2*q1 + p1*q3^2 := by positivity
        apply contradiction.ne'
        linear_combination
          (1) * e3 +
          (q3) * e4 +
          (- 1) * e7
      · have contradiction : 0 < p2*q1 + p1*q3^2 := by positivity
        apply contradiction.ne'
        linear_combination
          (1) * e3 +
          (q3) * e4 +
          (- 1) * e7
    · rcases e9 with hzero | e9
      · have zq7 : q7 = 0 := by
          by_contra h
          have pos : 0 < q7 := lt_of_le_of_ne hq7 (Ne.symm h)
          have bad : 0 < p2*q7 := by positivity
          exact bad.ne' hzero
        simp only [zq7, add_zero, mul_zero, zero_add] at e7 e8 e11
        norm_num at e8
      · rcases e12 with hzero | e12
        · have zq11 : q11 = 0 := by
            by_contra h
            have pos : 0 < q11 := lt_of_le_of_ne hq11 (Ne.symm h)
            have bad : 0 < q12 + p1*q11 := by positivity
            exact bad.ne' hzero
          have zq12 : q12 = 0 := by
            by_contra h
            have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
            have bad : 0 < q12 + p1*q11 := by positivity
            exact bad.ne' hzero
          simp only [zq11, zq12, add_zero, mul_zero, zero_add] at e11 e13
          have contradiction : 0 < q1*q7 + p4*q3 := by positivity
          apply contradiction.ne'
          linear_combination
            (q7) * e1 +
            (1) * e7 +
            (- 1) * e8
        · have contradiction : 0 < q1*q7 + p4*q3 := by positivity
          apply contradiction.ne'
          linear_combination
            (q7) * e1 +
            (1) * e7 +
            (- 1) * e8
  · rcases e8 with hzero | e8
    · have zq4 : q4 = 0 := by
        by_contra h
        have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
        have bad : 0 < p1*q7 + p4*q4 := by positivity
        exact bad.ne' hzero
      have zq7 : q7 = 0 := by
        by_contra h
        have pos : 0 < q7 := lt_of_le_of_ne hq7 (Ne.symm h)
        have bad : 0 < p1*q7 + p4*q4 := by positivity
        exact bad.ne' hzero
      simp only [zq4, zq7, add_zero, mul_zero, zero_add] at e4 e5 e6 e7 e9 e11
      rcases e9 with hzero | e9
      · have zq5 : q5 = 0 := by
          by_contra h
          have pos : 0 < q5 := lt_of_le_of_ne hq5 (Ne.symm h)
          have bad : 0 < p4*q5 := by positivity
          exact bad.ne' hzero
        simp only [zq5, mul_zero, zero_add] at e5 e6 e7
        rcases e12 with hzero | e12
        · have zq2 : q2 = 0 := by
            by_contra h
            have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
            have bad : 0 < q12 + p1*q11 + q2 := by positivity
            exact bad.ne' hzero
          have zq11 : q11 = 0 := by
            by_contra h
            have pos : 0 < q11 := lt_of_le_of_ne hq11 (Ne.symm h)
            have bad : 0 < q12 + p1*q11 + q2 := by positivity
            exact bad.ne' hzero
          have zq12 : q12 = 0 := by
            by_contra h
            have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
            have bad : 0 < q12 + p1*q11 + q2 := by positivity
            exact bad.ne' hzero
          simp only [zq2, zq11, zq12, add_zero, mul_zero, zero_add] at e2 e3 e4 e6 e11 e13
          norm_num at e6
        · have contradiction : 0 < p1*q3 + p2*q2 + p4*p1*q1 + p4*p2 := by positivity
          apply contradiction.ne'
          linear_combination
            (p4) * e2 +
            (1) * e4 +
            (- 1) * e6
      · rcases e12 with hzero | e12
        · have zq2 : q2 = 0 := by
            by_contra h
            have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
            have bad : 0 < q12 + p1*q11 + q2 := by positivity
            exact bad.ne' hzero
          have zq11 : q11 = 0 := by
            by_contra h
            have pos : 0 < q11 := lt_of_le_of_ne hq11 (Ne.symm h)
            have bad : 0 < q12 + p1*q11 + q2 := by positivity
            exact bad.ne' hzero
          have zq12 : q12 = 0 := by
            by_contra h
            have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
            have bad : 0 < q12 + p1*q11 + q2 := by positivity
            exact bad.ne' hzero
          simp only [zq2, zq11, zq12, add_zero, mul_zero, zero_add] at e2 e3 e4 e6 e11 e13
          have contradiction : 0 < q1*q5 + p4*q1 + p2*q3 := by positivity
          apply contradiction.ne'
          linear_combination
            (q5) * e1 +
            (1) * e5 +
            (- 1) * e6
        · have contradiction : 0 < p1*q3 + p2*q2 + p4^2*q1 + p4*p2*q3 := by positivity
          apply contradiction.ne'
          linear_combination
            (1) * e4 +
            (p4) * e5 +
            (- 1) * e9
    · rcases e9 with hzero | e9
      · have zq5 : q5 = 0 := by
          by_contra h
          have pos : 0 < q5 := lt_of_le_of_ne hq5 (Ne.symm h)
          have bad : 0 < p2*q7 + p4*q5 := by positivity
          exact bad.ne' hzero
        have zq7 : q7 = 0 := by
          by_contra h
          have pos : 0 < q7 := lt_of_le_of_ne hq7 (Ne.symm h)
          have bad : 0 < p2*q7 + p4*q5 := by positivity
          exact bad.ne' hzero
        simp only [zq5, zq7, add_zero, mul_zero, zero_add] at e5 e6 e7 e8 e11
        rcases e12 with hzero | e12
        · have zq2 : q2 = 0 := by
            by_contra h
            have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
            have bad : 0 < q12 + p1*q11 + q2 := by positivity
            exact bad.ne' hzero
          have zq11 : q11 = 0 := by
            by_contra h
            have pos : 0 < q11 := lt_of_le_of_ne hq11 (Ne.symm h)
            have bad : 0 < q12 + p1*q11 + q2 := by positivity
            exact bad.ne' hzero
          have zq12 : q12 = 0 := by
            by_contra h
            have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
            have bad : 0 < q12 + p1*q11 + q2 := by positivity
            exact bad.ne' hzero
          simp only [zq2, zq11, zq12, add_zero, mul_zero, zero_add] at e2 e3 e4 e6 e11 e13
          have contradiction : 0 < p1*q1 + p2*p1*q3 + p4*p2 := by positivity
          apply contradiction.ne'
          linear_combination
            (1) * e2 +
            (p2) * e4 +
            (- 1) * e6
        · have contradiction : 0 < q4 + p1*q3 + p4*p1*q3 + p2*q2 + p4^2 + p4*p2*q2 := by positivity
          apply contradiction.ne'
          linear_combination
            (1 + p4) * e4 +
            (- 1) * e8
      · rcases e12 with hzero | e12
        · have zq2 : q2 = 0 := by
            by_contra h
            have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
            have bad : 0 < q12 + p1*q11 + q2 := by positivity
            exact bad.ne' hzero
          have zq11 : q11 = 0 := by
            by_contra h
            have pos : 0 < q11 := lt_of_le_of_ne hq11 (Ne.symm h)
            have bad : 0 < q12 + p1*q11 + q2 := by positivity
            exact bad.ne' hzero
          have zq12 : q12 = 0 := by
            by_contra h
            have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
            have bad : 0 < q12 + p1*q11 + q2 := by positivity
            exact bad.ne' hzero
          simp only [zq2, zq11, zq12, add_zero, mul_zero, zero_add] at e2 e3 e4 e6 e11 e13
          have contradiction : 0 < p2*p1*q5 + p1*q1*q4 + p1^2*q4 + p2*p1*q3 + 2*p4*p1*q3 + p1*q1^2 + p2*q1^2 +
              p4*p1*q1 + p4^2 := by positivity
          apply contradiction.ne'
          linear_combination
            (2 - q3) * e1 +
            (q4 + q1) * e2 +
            (- 1 + q1) * e3 +
            (1 + p4) * e4 +
            (p1) * e5 +
            (- 1) * e6 +
            (p1) * e7 +
            (- 1) * e8
        · have contradiction : 0 < q1*q4 + q1*q2 + p2*p1*q5 + q4^2 + p1*q3*q4 + p1*q1*q3 + p2*p1*q3 + 2*p4*p1*q3 + p1*q1*q2 + p2*q1*q2 + p1*q1^2 + p1^2*q1 + p2*q1^2 + 2*p4^2*q1 + p2^2*p1*q5 + p2^2*q5 + 3*p2*q2*q4 + p2*p1*q1*q4 + p2*p1*q2*q3 + p4*p1*q1*q3 + 2*p4*p2*p1*q3 + 2*p4*p2*q3 + p2^2*q2 + p4*p2*q1*q2 + p4^2*p2 + p2^2*q2^2 + p4*p2^2*q2 := by positivity
          apply contradiction.ne'
          linear_combination
            (3 - q3 - p4*q4) * e1 +
            (q1 + p1 + p2*q4) * e2 +
            (- 1 + q1) * e3 +
            (1 + q4 + q1 + p2 + p2*q2 + p4*q1 + p4*p2) * e4 +
            (p4) * e5 +
            (- p2) * e6 +
            (2*p1 + p2 + p2*p1) * e7 +
            (- 2 - p2) * e8 +
            (- 1) * e9

set_option maxHeartbeats 40000000 in
private lemma pattern2 (p1 p2 p5 q1 q2 q3 q4 q6 q7 q11 q12 q13 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp5 : 0 < p5) (hq1 : 0 < q1) (hq2 : 0 ≤ q2)
    (hq3 : 0 < q3) (hq4 : 0 ≤ q4) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq11 : 0 ≤ q11)
    (hq12 : 0 ≤ q12) (hq13 : 0 ≤ q13)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (q2 + p1*q1 + p2))
    (e3 : Binary (q3 + p1*q2 + p2*q1))
    (e4 : Binary (q4 + p1*q3 + p2*q2))
    (e5 : Binary (p1*q4 + p2*q3 + p5))
    (e6 : Binary (q6 + p2*q4 + p5*q1))
    (e7 : Binary (q7 + p1*q6 + p5*q2))
    (e8 : Binary (p1*q7 + p2*q6 + p5*q3))
    (e9 : Binary (p2*q7 + p5*q4))
    (e11 : Binary (q11 + p5*q6 + q1))
    (e12 : Binary (q12 + p1*q11 + p5*q7 + q2))
    (e13 : Binary (q13 + p1*q12 + p2*q11 + q3)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e5 := one e5 (by positivity)
  have e6 := one e6 (by positivity)
  have e8 := one e8 (by positivity)
  have e11 := one e11 (by positivity)
  have e13 := one e13 (by positivity)
  rcases e7 with hzero | e7
  · have zq2 : q2 = 0 := by
      by_contra h
      have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
      have bad : 0 < q7 + p1*q6 + p5*q2 := by positivity
      exact bad.ne' hzero
    have zq6 : q6 = 0 := by
      by_contra h
      have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
      have bad : 0 < q7 + p1*q6 + p5*q2 := by positivity
      exact bad.ne' hzero
    have zq7 : q7 = 0 := by
      by_contra h
      have pos : 0 < q7 := lt_of_le_of_ne hq7 (Ne.symm h)
      have bad : 0 < q7 + p1*q6 + p5*q2 := by positivity
      exact bad.ne' hzero
    simp only [zq2, zq6, zq7, add_zero, mul_zero, zero_add] at e2 e3 e4 e6 e8 e9 e11 e12
    rcases e9 with hzero | e9
    · have zq4 : q4 = 0 := by
        by_contra h
        have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
        have bad : 0 < p5*q4 := by positivity
        exact bad.ne' hzero
      simp only [zq4, mul_zero, zero_add] at e4 e5 e6
      rcases e12 with hzero | e12
      · have zq11 : q11 = 0 := by
          by_contra h
          have pos : 0 < q11 := lt_of_le_of_ne hq11 (Ne.symm h)
          have bad : 0 < q12 + p1*q11 := by positivity
          exact bad.ne' hzero
        have zq12 : q12 = 0 := by
          by_contra h
          have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
          have bad : 0 < q12 + p1*q11 := by positivity
          exact bad.ne' hzero
        simp only [zq11, zq12, add_zero, mul_zero, zero_add] at e11 e13
        have contradiction : 0 < q1*q3 + p2*q1 := by positivity
        apply contradiction.ne'
        linear_combination
          (q3) * e1 +
          (1) * e3 +
          (- 1) * e4
      · have contradiction : 0 < q1*q3 + p2*q1 := by positivity
        apply contradiction.ne'
        linear_combination
          (q3) * e1 +
          (1) * e3 +
          (- 1) * e4
    · rcases e12 with hzero | e12
      · have zq11 : q11 = 0 := by
          by_contra h
          have pos : 0 < q11 := lt_of_le_of_ne hq11 (Ne.symm h)
          have bad : 0 < q12 + p1*q11 := by positivity
          exact bad.ne' hzero
        have zq12 : q12 = 0 := by
          by_contra h
          have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
          have bad : 0 < q12 + p1*q11 := by positivity
          exact bad.ne' hzero
        simp only [zq11, zq12, add_zero, mul_zero, zero_add] at e11 e13
        have contradiction : 0 < p2*q1 + p1*q3*q4 + p2*q3^2 := by positivity
        apply contradiction.ne'
        linear_combination
          (1) * e3 +
          (q3) * e5 +
          (- 1) * e8
      · have contradiction : 0 < p2*q1 + p1*q3*q4 + p2*q3^2 := by positivity
        apply contradiction.ne'
        linear_combination
          (1) * e3 +
          (q3) * e5 +
          (- 1) * e8
  · rcases e9 with hzero | e9
    · have zq4 : q4 = 0 := by
        by_contra h
        have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
        have bad : 0 < p2*q7 + p5*q4 := by positivity
        exact bad.ne' hzero
      have zq7 : q7 = 0 := by
        by_contra h
        have pos : 0 < q7 := lt_of_le_of_ne hq7 (Ne.symm h)
        have bad : 0 < p2*q7 + p5*q4 := by positivity
        exact bad.ne' hzero
      simp only [zq4, zq7, add_zero, mul_zero, zero_add] at e4 e5 e6 e7 e8 e12
      rcases e12 with hzero | e12
      · have zq2 : q2 = 0 := by
          by_contra h
          have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
          have bad : 0 < q12 + p1*q11 + q2 := by positivity
          exact bad.ne' hzero
        have zq11 : q11 = 0 := by
          by_contra h
          have pos : 0 < q11 := lt_of_le_of_ne hq11 (Ne.symm h)
          have bad : 0 < q12 + p1*q11 + q2 := by positivity
          exact bad.ne' hzero
        have zq12 : q12 = 0 := by
          by_contra h
          have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
          have bad : 0 < q12 + p1*q11 + q2 := by positivity
          exact bad.ne' hzero
        simp only [zq2, zq11, zq12, add_zero, mul_zero, zero_add] at e2 e3 e4 e7 e11 e13
        have contradiction : 0 < q1*q3 + p2*q1 := by positivity
        apply contradiction.ne'
        linear_combination
          (q3) * e1 +
          (1) * e3 +
          (- 1) * e4
      · have contradiction : 0 < q2^2 + p1*q1^2 + p2*q1^2 + 2*p2*p1*q1 := by positivity
        apply contradiction.ne'
        linear_combination
          (1 - q2 - p1*q2 + p2*q1) * e1 +
          (q2 + q1) * e2 +
          (p1) * e3 +
          (- 1) * e4
    · rcases e12 with hzero | e12
      · have zq2 : q2 = 0 := by
          by_contra h
          have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
          have bad : 0 < q12 + p1*q11 + p5*q7 + q2 := by positivity
          exact bad.ne' hzero
        have zq7 : q7 = 0 := by
          by_contra h
          have pos : 0 < q7 := lt_of_le_of_ne hq7 (Ne.symm h)
          have bad : 0 < q12 + p1*q11 + p5*q7 + q2 := by positivity
          exact bad.ne' hzero
        have zq11 : q11 = 0 := by
          by_contra h
          have pos : 0 < q11 := lt_of_le_of_ne hq11 (Ne.symm h)
          have bad : 0 < q12 + p1*q11 + p5*q7 + q2 := by positivity
          exact bad.ne' hzero
        have zq12 : q12 = 0 := by
          by_contra h
          have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
          have bad : 0 < q12 + p1*q11 + p5*q7 + q2 := by positivity
          exact bad.ne' hzero
        simp only [zq2, zq7, zq11, zq12, add_zero, mul_zero, zero_add] at e2 e3 e4 e7 e8 e9 e11 e13
        have contradiction : 0 < q1*q6 + p5*q1 + p2*q4 := by positivity
        apply contradiction.ne'
        linear_combination
          (q6) * e1 +
          (1) * e6 +
          (- 1) * e7
      · have contradiction : 0 < 4*q1*q3*q6 + 28*q1*q2*q6 + 22*p1*q2^2 + 14*p1*q1*q2*q6 + 28*p1*q1^2*q6 + 20*p2*p1*q1*q6 + 6*p1^3*q6 + 10*p1^2*q4^2 + 40*p1*q2^2*q4 + 32*p2*q1*q2*q4 + 36*p1^2*q1*q4 + 28*p2*q1*q3^2 + 24*p2*p1*q3^2 + 14*p1^2*q1*q3 + 4*p2*p1*q1*q3 + 6*p5*p1^2*q3 + 24*p2^2*p1*q3 + 28*p1*q1*q2^2 + 46*p2*q2^2 + 8*p5*p1*q2^2 + 32*p1^2*q1*q2 + 4*p2*q1^2*q2 + 8*p2*p1*q1*q2 + 66*p5*p1*q1*q2 + 72*p5*p2*q1*q2 + 42*p5*p2*q2 + 4*p1^3*q1 + 24*p5*p2*q1^2 + 54*p5*p1^3 + 14*q2^2*q6 + 8*p2*q2^2*q3 + 4*p2^2*q2^2 := by positivity
        apply contradiction.ne'
        linear_combination
          (- 27 + 28*q3 + 4*q2 - 11*p1 + 17*p2 + 3*p5 - 4*p2*q7 + 4*q3*q6 - 14*p1*q6 - 18*p1*q4 + 4*p2*q4 - 4*q2*q3 +
              18*p1*q3 - 22*p5*q3 - 8*p1*q2 - 14*p2*q2 - 28*p5*q1 - 4*p2*p1 + 54*p5*p1 + 6*p5*p2 - 3*p1^2*q7 +
              4*p1*q3*q4 + 24*p1*q2^2 + 6*p5*p2*q1 + 54*p5*p1^2) * e1 +
          (12 + 28*q7 + 14*q6 + 4*q4 - 18*q3 + 8*q2 + 6*p5 + 20*p1*q7 + 14*q2*q6 + 28*q1*q6 - 32*q3*q4 + 32*p1*q4 -
              4*p2*q4 + 32*p1*q2 + 18*p2*q2 + 20*p5*q2 + 4*p1^2 - 30*p5*p1) * e2 +
          (20 - 6*q7 - 32*q4 + 14*q2 + 4*p1 - 4*p5 + 32*q2*q4 + 4*p1*q4 + 4*q1*q2 - 24*p1*q2 + 8*p5*q2 + 18*p5*q1 -
              6*p5*p1) * e3 +
          (28*q2 - 18*p1 - 18*p2 + 13*p5 - 28*p1*q4 + 4*p2*q2 + 14*p1*q1 + 27*p5*q1 + 3*p5*p1) * e4 +
          (18 + 28*q4 + 18*p1 + 10*p1*q4 + 28*q1*q3 + 24*p1*q3 + 8*q2^2 - 4*p1*q2 + 4*p1*q1 + 24*p2*p1) * e5 +
          (14 + 4*q3 + 28*q1 - 36*p1 + 4*p2 - 10*p1*q3 + 28*p1*q2 - 24*p1^2) * e6 +
          (22 + 6*q3 - 28*q2 + 38*p1 + 9*p2 + 37*p2*q1 + 6*p1^2 - 3*p2*p1) * e7 +
          (- 18 - 14*q2 - 28*q1 - 9*p1 - 17*p1*q1 + 3*p1^2) * e8 +
          (- 41 - 27*q1 - 13*p1) * e9

set_option maxHeartbeats 40000000 in
private lemma pattern3 (p1 p2 p4 p5 q1 q2 q3 q4 q7 q11 q12 q13 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp4 : 0 < p4) (hp5 : 0 < p5) (hq1 : 0 < q1)
    (hq2 : 0 ≤ q2) (hq3 : 0 < q3) (hq4 : 0 ≤ q4) (hq7 : 0 ≤ q7) (hq11 : 0 ≤ q11)
    (hq12 : 0 ≤ q12) (hq13 : 0 ≤ q13)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (q2 + p1*q1 + p2))
    (e3 : Binary (q3 + p1*q2 + p2*q1))
    (e4 : Binary (q4 + p1*q3 + p2*q2 + p4))
    (e5 : Binary (p1*q4 + p2*q3 + p4*q1 + p5))
    (e6 : Binary (p2*q4 + p4*q2 + p5*q1))
    (e7 : Binary (q7 + p4*q3 + p5*q2))
    (e8 : Binary (p1*q7 + p4*q4 + p5*q3))
    (e9 : Binary (p2*q7 + p5*q4))
    (e11 : Binary (q11 + p4*q7 + q1))
    (e12 : Binary (q12 + p1*q11 + p5*q7 + q2))
    (e13 : Binary (q13 + p1*q12 + p2*q11 + q3)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e5 := one e5 (by positivity)
  have e6 := one e6 (by positivity)
  have e7 := one e7 (by positivity)
  have e8 := one e8 (by positivity)
  have e11 := one e11 (by positivity)
  have e13 := one e13 (by positivity)
  rcases e9 with hzero | e9
  · have zq4 : q4 = 0 := by
      by_contra h
      have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
      have bad : 0 < p2*q7 + p5*q4 := by positivity
      exact bad.ne' hzero
    have zq7 : q7 = 0 := by
      by_contra h
      have pos : 0 < q7 := lt_of_le_of_ne hq7 (Ne.symm h)
      have bad : 0 < p2*q7 + p5*q4 := by positivity
      exact bad.ne' hzero
    simp only [zq4, zq7, add_zero, mul_zero, zero_add] at e4 e5 e6 e7 e8 e11 e12
    rcases e12 with hzero | e12
    · have zq2 : q2 = 0 := by
        by_contra h
        have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
        have bad : 0 < q12 + p1*q11 + q2 := by positivity
        exact bad.ne' hzero
      have zq11 : q11 = 0 := by
        by_contra h
        have pos : 0 < q11 := lt_of_le_of_ne hq11 (Ne.symm h)
        have bad : 0 < q12 + p1*q11 + q2 := by positivity
        exact bad.ne' hzero
      have zq12 : q12 = 0 := by
        by_contra h
        have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
        have bad : 0 < q12 + p1*q11 + q2 := by positivity
        exact bad.ne' hzero
      simp only [zq2, zq11, zq12, add_zero, mul_zero, zero_add] at e2 e3 e4 e6 e7 e11 e13
      have contradiction : 0 < p4*q1 + p5*p1 + p2*q3 := by positivity
      apply contradiction.ne'
      linear_combination
        (p5) * e1 +
        (1) * e5 +
        (- 1) * e6
    · have contradiction : 0 < p1*q2 + p2*q1 + p4*q1*q3 + p2*q3^2 := by positivity
      apply contradiction.ne'
      linear_combination
        (1) * e3 +
        (q3) * e5 +
        (- 1) * e8
  · rcases e12 with hzero | e12
    · have zq2 : q2 = 0 := by
        by_contra h
        have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
        have bad : 0 < q12 + p1*q11 + p5*q7 + q2 := by positivity
        exact bad.ne' hzero
      have zq7 : q7 = 0 := by
        by_contra h
        have pos : 0 < q7 := lt_of_le_of_ne hq7 (Ne.symm h)
        have bad : 0 < q12 + p1*q11 + p5*q7 + q2 := by positivity
        exact bad.ne' hzero
      have zq11 : q11 = 0 := by
        by_contra h
        have pos : 0 < q11 := lt_of_le_of_ne hq11 (Ne.symm h)
        have bad : 0 < q12 + p1*q11 + p5*q7 + q2 := by positivity
        exact bad.ne' hzero
      have zq12 : q12 = 0 := by
        by_contra h
        have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
        have bad : 0 < q12 + p1*q11 + p5*q7 + q2 := by positivity
        exact bad.ne' hzero
      simp only [zq2, zq7, zq11, zq12, add_zero, mul_zero, zero_add] at e2 e3 e4 e6 e7 e8 e9 e11 e13
      have contradiction : 0 < p1*q4 + p4*q1 + p2*q3 + p5*p1*q3 + p5*p4 := by positivity
      apply contradiction.ne'
      linear_combination
        (p5) * e4 +
        (1) * e5 +
        (- 1) * e9
    · have contradiction : 0 < 2*q2*q7 + 7*p1*q4^2 + 2*p1*q3*q4 + 28*p1*q2*q4 + 4*p1*q1*q4 + 5*p4*q1*q4 + 3*p1*q2*q3 + 4*p2*p1*q3 + 18*p4*p1*q3 + 8*p2*q1*q2 + 3*p2*q2 + 16*p5*p1*q2 + 13*p1^2*q1 + 6*p4*q1^2 + 4*p5*p4*p1 + p1^2*q4^2 + 2*p1^2*q3*q4 + 19*p2*p1*q3*q4 + 3*p1*q2^2*q4 + 3*p2*q1*q2*q4 + p2*p1*q2*q4 + 28*p1^2*q1*q4 + 11*p4*p1*q1*q4 + 3*p2*q1*q3^2 + 2*p2*q3^2 + 17*p1^2*q2*q3 + 17*p2*p1*q1*q3 + 3*p4*q1^2*q3 + 3*p4*p1*q1*q3 + 6*p1^3*q3 + 6*p5*p1^2*q3 + 6*p2^2*p1*q3 + 28*p4*p2*q1*q3 + 47*p4*p2*p1*q3 + 4*p4*p2*q3 + p1*q1*q2^2 + 17*p2*p1*q2^2 + 3*p2*q2^2 + 2*p5*p1*q2^2 + 2*p2*q1^2*q2 + 6*p2*p1^2*q2 + 3*p2^2*q1*q2 + 14*p2^2*q2 + 3*p4*p2*q1*q2 + 4*p4*p2*q2 + 2*p5*p2*q1*q2 + 25*p5*p2*p1*q2 + 7*p5*p2*q2 + 4*p2*p1*q1^2 + 14*p4*p1*q1^2 + 3*p1^3*q1 + p5*p2*q1^2 + 10*p4^2*q1^2 + 10*p4^2*p1*q1 + 6*p4*p2^2 + 36*p4^2*p2 + 6*p2^3*q2 + 26*p4*p2^2*q2 + 18*p2^2*q3^2 := by positivity
      apply contradiction.ne'
      linear_combination
        (4 - q4 + 2*q3 + q2 + q1 + 9*p1 + 5*p2 - 6*p4 + 10*p5 - q1*q4 - 4*p2*q3 - 2*p4*q3 + 4*p2*q2 - 3*p2*p1 -
            6*p4*p1 + 2*p5*p1*q3) * e1 +
        (4 + 2*q7 + 13*p1 + 6*p2 + 12*p4 - 3*q3*q4 + 14*p1*q4 - q1*q3 + p4*q3 - 2*p5*q3 + 4*p2*q1 + 3*p1^2 + 10*p4^2) * e2 +
        (- 3*p1 - 4*p2 + 6*p5 + 3*q2*q4 - p2*q4 + 3*p1*q3 + q1*q2 + 3*p2*q2 + 2*p5*q2) * e3 +
        (4 - 3*q3 + 3*q2 + 14*p2 + 10*p4 + 2*p5 + 2*p1*q4 + 14*p1*q2 + q1^2 + 2*p4*q1 + 6*p1^2 + 4*p5*p1 + 6*p2^2 +
            26*p4*p2) * e4 +
        (18 + 5*q4 + 2*q3 + 5*q1 - 6*p1 - 2*p4 + p1*q4 + 3*q1*q3 + 18*p2*q3 + 14*p1*q1 + 10*p4*q1) * e5 +
        (- 15 - q3 - 14*p1 - 6*p2 - 10*p4 + p2*q1) * e6 +
        (2 + 10*p1 + 5*p2 + 21*p2*p1) * e7 +
        (- 10 - 2*q1 - 16*p2) * e8 +
        (- 7 - 5*p1) * e9

set_option maxHeartbeats 40000000 in
private lemma pattern4 (p1 p2 p6 q1 q2 q3 q5 q6 q7 q11 q12 q13 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp6 : 0 < p6) (hq1 : 0 < q1) (hq2 : 0 ≤ q2)
    (hq3 : 0 < q3) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq11 : 0 ≤ q11)
    (hq12 : 0 ≤ q12) (hq13 : 0 ≤ q13)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (q2 + p1*q1 + p2))
    (e3 : Binary (q3 + p1*q2 + p2*q1))
    (e4 : Binary (p1*q3 + p2*q2))
    (e5 : Binary (q5 + p2*q3))
    (e6 : Binary (q6 + p1*q5 + p6))
    (e7 : Binary (q7 + p1*q6 + p2*q5 + p6*q1))
    (e8 : Binary (p1*q7 + p2*q6 + p6*q2))
    (e9 : Binary (p2*q7 + p6*q3))
    (e11 : Binary (q11 + p6*q5 + q1))
    (e12 : Binary (q12 + p1*q11 + p6*q6 + q2))
    (e13 : Binary (q13 + p1*q12 + p2*q11 + p6*q7 + q3)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e5 := one e5 (by positivity)
  have e6 := one e6 (by positivity)
  have e7 := one e7 (by positivity)
  have e9 := one e9 (by positivity)
  have e11 := one e11 (by positivity)
  have e13 := one e13 (by positivity)
  rcases e8 with hzero | e8
  · have zq2 : q2 = 0 := by
      by_contra h
      have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
      have bad : 0 < p1*q7 + p2*q6 + p6*q2 := by positivity
      exact bad.ne' hzero
    have zq6 : q6 = 0 := by
      by_contra h
      have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
      have bad : 0 < p1*q7 + p2*q6 + p6*q2 := by positivity
      exact bad.ne' hzero
    have zq7 : q7 = 0 := by
      by_contra h
      have pos : 0 < q7 := lt_of_le_of_ne hq7 (Ne.symm h)
      have bad : 0 < p1*q7 + p2*q6 + p6*q2 := by positivity
      exact bad.ne' hzero
    simp only [zq2, zq6, zq7, add_zero, mul_zero, zero_add] at e2 e3 e4 e6 e7 e9 e12 e13
    rcases e12 with hzero | e12
    · have zq11 : q11 = 0 := by
        by_contra h
        have pos : 0 < q11 := lt_of_le_of_ne hq11 (Ne.symm h)
        have bad : 0 < q12 + p1*q11 := by positivity
        exact bad.ne' hzero
      have zq12 : q12 = 0 := by
        by_contra h
        have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
        have bad : 0 < q12 + p1*q11 := by positivity
        exact bad.ne' hzero
      simp only [zq11, zq12, add_zero, mul_zero, zero_add] at e11 e13
      have contradiction : 0 < q1*q3 + p2*q1 := by positivity
      apply contradiction.ne'
      linear_combination
        (q3) * e1 +
        (1) * e3 +
        (- 1) * e4
    · have contradiction : 0 < q1*q3 + p2*q1 := by positivity
      apply contradiction.ne'
      linear_combination
        (q3) * e1 +
        (1) * e3 +
        (- 1) * e4
  · rcases e12 with hzero | e12
    · have zq2 : q2 = 0 := by
        by_contra h
        have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
        have bad : 0 < q12 + p1*q11 + p6*q6 + q2 := by positivity
        exact bad.ne' hzero
      have zq6 : q6 = 0 := by
        by_contra h
        have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
        have bad : 0 < q12 + p1*q11 + p6*q6 + q2 := by positivity
        exact bad.ne' hzero
      have zq11 : q11 = 0 := by
        by_contra h
        have pos : 0 < q11 := lt_of_le_of_ne hq11 (Ne.symm h)
        have bad : 0 < q12 + p1*q11 + p6*q6 + q2 := by positivity
        exact bad.ne' hzero
      have zq12 : q12 = 0 := by
        by_contra h
        have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
        have bad : 0 < q12 + p1*q11 + p6*q6 + q2 := by positivity
        exact bad.ne' hzero
      simp only [zq2, zq6, zq11, zq12, add_zero, mul_zero, zero_add] at e2 e3 e4 e6 e7 e8 e11 e13
      have contradiction : 0 < q1*q3 + p2*q1 := by positivity
      apply contradiction.ne'
      linear_combination
        (q3) * e1 +
        (1) * e3 +
        (- 1) * e4
    · have contradiction : 0 < p2*q1 + q2^2 + p1*q1^2 + p2*p1*q1 := by positivity
      apply contradiction.ne'
      linear_combination
        (1 - q2 - p1*q2) * e1 +
        (q2 + q1) * e2 +
        (p1) * e3 +
        (- 1) * e4

set_option maxHeartbeats 40000000 in
private lemma pattern5 (p1 p2 p4 p6 q1 q2 q3 q5 q7 q11 q12 q13 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp4 : 0 < p4) (hp6 : 0 < p6) (hq1 : 0 < q1)
    (hq2 : 0 ≤ q2) (hq3 : 0 < q3) (hq5 : 0 ≤ q5) (hq7 : 0 ≤ q7) (hq11 : 0 ≤ q11)
    (hq12 : 0 ≤ q12) (hq13 : 0 ≤ q13)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (q2 + p1*q1 + p2))
    (e3 : Binary (q3 + p1*q2 + p2*q1))
    (e4 : Binary (p1*q3 + p2*q2 + p4))
    (e5 : Binary (q5 + p2*q3 + p4*q1))
    (e6 : Binary (p1*q5 + p4*q2 + p6))
    (e7 : Binary (q7 + p2*q5 + p4*q3 + p6*q1))
    (e8 : Binary (p1*q7 + p6*q2))
    (e9 : Binary (p2*q7 + p4*q5 + p6*q3))
    (e11 : Binary (q11 + p4*q7 + p6*q5 + q1))
    (e12 : Binary (q12 + p1*q11 + q2))
    (e13 : Binary (q13 + p1*q12 + p2*q11 + p6*q7 + q3)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e5 := one e5 (by positivity)
  have e6 := one e6 (by positivity)
  have e7 := one e7 (by positivity)
  have e9 := one e9 (by positivity)
  have e11 := one e11 (by positivity)
  have e13 := one e13 (by positivity)
  rcases e8 with hzero | e8
  · have zq2 : q2 = 0 := by
      by_contra h
      have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
      have bad : 0 < p1*q7 + p6*q2 := by positivity
      exact bad.ne' hzero
    have zq7 : q7 = 0 := by
      by_contra h
      have pos : 0 < q7 := lt_of_le_of_ne hq7 (Ne.symm h)
      have bad : 0 < p1*q7 + p6*q2 := by positivity
      exact bad.ne' hzero
    simp only [zq2, zq7, add_zero, mul_zero, zero_add] at e2 e3 e4 e6 e7 e9 e11 e12 e13
    rcases e12 with hzero | e12
    · have zq11 : q11 = 0 := by
        by_contra h
        have pos : 0 < q11 := lt_of_le_of_ne hq11 (Ne.symm h)
        have bad : 0 < q12 + p1*q11 := by positivity
        exact bad.ne' hzero
      have zq12 : q12 = 0 := by
        by_contra h
        have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
        have bad : 0 < q12 + p1*q11 := by positivity
        exact bad.ne' hzero
      simp only [zq11, zq12, add_zero, mul_zero, zero_add] at e11 e13
      have contradiction : 0 < p1*q5^2 + q1^2*q3 + p1^2*q3 := by positivity
      apply contradiction.ne'
      linear_combination
        (1 + q3 - p4 + q1*q3) * e1 +
        (- q3) * e2 +
        (- 1 + p1) * e4 +
        (1) * e5 +
        (q5) * e6 +
        (- 1) * e11
    · have contradiction : 0 < 4*p1*q3*q5 + p1^2*q5 + 3*p1^2*q3*q5 + 4*p4*p2*q1*q3 + 2*q1^4 + 2*p1*q1^3 + p4*p1*q1^2 + p6*p2*q1^2 + 4*p4^2*q1^2 := by positivity
      apply contradiction.ne'
      linear_combination
        (1 + 2*q1 - p6 - 3*p4*q5 + 2*q1^2 + 2*q1^3) * e1 +
        (- 1 - 2*q3 - 2*q1 + p2*q5 + p4*q1 - p6*q1) * e2 +
        (- p4 + 4*p6 + p6*q1) * e3 +
        (2*q5 + 2*q1 + 3*p1*q5 - p4*q1) * e4 +
        (2 + p4 + 4*p4*q1) * e5 +
        (3 + 2*q3 + p1 - 2*p2*q1) * e6 +
        (1 - p2 + p1*q1) * e7 +
        (- 6 - q1) * e9
  · rcases e12 with hzero | e12
    · have zq2 : q2 = 0 := by
        by_contra h
        have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
        have bad : 0 < q12 + p1*q11 + q2 := by positivity
        exact bad.ne' hzero
      have zq11 : q11 = 0 := by
        by_contra h
        have pos : 0 < q11 := lt_of_le_of_ne hq11 (Ne.symm h)
        have bad : 0 < q12 + p1*q11 + q2 := by positivity
        exact bad.ne' hzero
      have zq12 : q12 = 0 := by
        by_contra h
        have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
        have bad : 0 < q12 + p1*q11 + q2 := by positivity
        exact bad.ne' hzero
      simp only [zq2, zq11, zq12, add_zero, mul_zero, zero_add] at e2 e3 e4 e6 e8 e11 e13
      have contradiction : 0 < q1*q7 + p6*q1 + p2*q5 + p4*q3 := by positivity
      apply contradiction.ne'
      linear_combination
        (q7) * e1 +
        (1) * e7 +
        (- 1) * e8
    · have contradiction : 0 < q1^2*q7 + p2*q1*q3 + 2*p4*p1*q3 + p2*p1*q2 + p4*q1*q2 + p1*q1^2 + p2*p1*q1 + p4*q1^2 + 4*p6*p1*q1 + p4*p1^2 + p2^2*q1 + p6*p2*q1 + 2*p2*p1*q1*q3 + 2*p4*q2^2 + p2*p1^2*q2 + 2*p2^2*q1*q2 + p2^2*p1*q2 + p6*p1*q1^2 + p2^2*p1*q1 + p2^3*q1 + p2^2*q2^2 := by positivity
      apply contradiction.ne'
      linear_combination
        (1 + q7 - q5 - q2 + p2 + p4 + q1*q7 + p4*q2 + p4*p1) * e1 +
        (q1 + p2 + 2*p6 + p4*q2 + p6*q1) * e2 +
        (p2 - p4 + p2*p1 + p2^2) * e3 +
        (p2*q2 + 2*p2*q1) * e4 +
        (- 1 + q1 - p1 - p2 - p1*q2) * e5 +
        (2 + q2 - 2*p2) * e6 +
        (1 + 2*p1) * e7 +
        (- 3 - q1) * e8

set_option maxHeartbeats 40000000 in
private lemma pattern6 (p1 p2 p5 p6 q1 q2 q3 q6 q7 q11 q12 q13 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp5 : 0 < p5) (hp6 : 0 < p6) (hq1 : 0 < q1)
    (hq2 : 0 ≤ q2) (hq3 : 0 < q3) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq11 : 0 ≤ q11)
    (hq12 : 0 ≤ q12) (hq13 : 0 ≤ q13)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (q2 + p1*q1 + p2))
    (e3 : Binary (q3 + p1*q2 + p2*q1))
    (e4 : Binary (p1*q3 + p2*q2))
    (e5 : Binary (p2*q3 + p5))
    (e6 : Binary (q6 + p5*q1 + p6))
    (e7 : Binary (q7 + p1*q6 + p5*q2 + p6*q1))
    (e8 : Binary (p1*q7 + p2*q6 + p5*q3 + p6*q2))
    (e9 : Binary (p2*q7 + p6*q3))
    (e11 : Binary (q11 + p5*q6 + q1))
    (e12 : Binary (q12 + p1*q11 + p5*q7 + p6*q6 + q2))
    (e13 : Binary (q13 + p1*q12 + p2*q11 + p6*q7 + q3)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e5 := one e5 (by positivity)
  have e6 := one e6 (by positivity)
  have e7 := one e7 (by positivity)
  have e8 := one e8 (by positivity)
  have e9 := one e9 (by positivity)
  have e11 := one e11 (by positivity)
  have e13 := one e13 (by positivity)
  rcases e12 with hzero | e12
  · have zq2 : q2 = 0 := by
      by_contra h
      have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
      have bad : 0 < q12 + p1*q11 + p5*q7 + p6*q6 + q2 := by positivity
      exact bad.ne' hzero
    have zq6 : q6 = 0 := by
      by_contra h
      have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
      have bad : 0 < q12 + p1*q11 + p5*q7 + p6*q6 + q2 := by positivity
      exact bad.ne' hzero
    have zq7 : q7 = 0 := by
      by_contra h
      have pos : 0 < q7 := lt_of_le_of_ne hq7 (Ne.symm h)
      have bad : 0 < q12 + p1*q11 + p5*q7 + p6*q6 + q2 := by positivity
      exact bad.ne' hzero
    have zq11 : q11 = 0 := by
      by_contra h
      have pos : 0 < q11 := lt_of_le_of_ne hq11 (Ne.symm h)
      have bad : 0 < q12 + p1*q11 + p5*q7 + p6*q6 + q2 := by positivity
      exact bad.ne' hzero
    have zq12 : q12 = 0 := by
      by_contra h
      have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
      have bad : 0 < q12 + p1*q11 + p5*q7 + p6*q6 + q2 := by positivity
      exact bad.ne' hzero
    simp only [zq2, zq6, zq7, zq11, zq12, add_zero, mul_zero, zero_add] at e2 e3 e4 e6 e7 e8 e9 e11 e13
    have contradiction : 0 < q1*q3 + p2*q1 := by positivity
    apply contradiction.ne'
    linear_combination
      (q3) * e1 +
      (1) * e3 +
      (- 1) * e4
  · have contradiction : 0 < q2^2 + p1*q1^2 + p2*q1^2 + 2*p2*p1*q1 := by positivity
    apply contradiction.ne'
    linear_combination
      (1 - q2 - p1*q2 + p2*q1) * e1 +
      (q2 + q1) * e2 +
      (p1) * e3 +
      (- 1) * e4

set_option maxHeartbeats 40000000 in
private lemma pattern7 (p1 p2 p4 p5 p6 q1 q2 q3 q7 q11 q12 q13 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp4 : 0 < p4) (hp5 : 0 < p5) (hp6 : 0 < p6)
    (hq1 : 0 < q1) (hq2 : 0 ≤ q2) (hq3 : 0 < q3) (hq7 : 0 ≤ q7) (hq11 : 0 ≤ q11)
    (hq12 : 0 ≤ q12) (hq13 : 0 ≤ q13)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (q2 + p1*q1 + p2))
    (e3 : Binary (q3 + p1*q2 + p2*q1))
    (e4 : Binary (p1*q3 + p2*q2 + p4))
    (e5 : Binary (p2*q3 + p4*q1 + p5))
    (e6 : Binary (p4*q2 + p5*q1 + p6))
    (e7 : Binary (q7 + p4*q3 + p5*q2 + p6*q1))
    (e8 : Binary (p1*q7 + p5*q3 + p6*q2))
    (e9 : Binary (p2*q7 + p6*q3))
    (e11 : Binary (q11 + p4*q7 + q1))
    (e12 : Binary (q12 + p1*q11 + p5*q7 + q2))
    (e13 : Binary (q13 + p1*q12 + p2*q11 + p6*q7 + q3)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e5 := one e5 (by positivity)
  have e6 := one e6 (by positivity)
  have e7 := one e7 (by positivity)
  have e8 := one e8 (by positivity)
  have e9 := one e9 (by positivity)
  have e11 := one e11 (by positivity)
  have e13 := one e13 (by positivity)
  rcases e12 with hzero | e12
  · have zq2 : q2 = 0 := by
      by_contra h
      have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
      have bad : 0 < q12 + p1*q11 + p5*q7 + q2 := by positivity
      exact bad.ne' hzero
    have zq7 : q7 = 0 := by
      by_contra h
      have pos : 0 < q7 := lt_of_le_of_ne hq7 (Ne.symm h)
      have bad : 0 < q12 + p1*q11 + p5*q7 + q2 := by positivity
      exact bad.ne' hzero
    have zq11 : q11 = 0 := by
      by_contra h
      have pos : 0 < q11 := lt_of_le_of_ne hq11 (Ne.symm h)
      have bad : 0 < q12 + p1*q11 + p5*q7 + q2 := by positivity
      exact bad.ne' hzero
    have zq12 : q12 = 0 := by
      by_contra h
      have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
      have bad : 0 < q12 + p1*q11 + p5*q7 + q2 := by positivity
      exact bad.ne' hzero
    simp only [zq2, zq7, zq11, zq12, add_zero, mul_zero, zero_add] at e2 e3 e4 e6 e7 e8 e9 e11 e13
    have contradiction : 0 < p2*q1 + p4*q1*q3 + p2*q3^2 := by positivity
    apply contradiction.ne'
    linear_combination
      (1) * e3 +
      (q3) * e5 +
      (- 1) * e8
  · have contradiction : 0 < 62*p1*q12 + 47*q2*q7 + 7*p2*q1*q3 + 81*p1*q1^2 + 28*p2*p1*q1 + 5*p4*p1*q1 + 20*p5*p4*q1 + 62*p1*q2*q3*q7 + 16*p5*q1*q3^2 + 9*p1*q1*q2*q3 + 9*p4*p1*q2*q3 + 132*p4*q2*q3 + 8*p6*p1*q2*q3 + 19*p2*q1^2*q3 + 40*p2*p1*q1*q3 + 23*p4*p1*q1*q3 + 17*p2^2*q3 + 84*p4*p2*q1*q3 + 9*p4*p2*p1*q3 + 23*p5*p2*q1*q3 + 13*p6*p2*q1*q3 + 11*p4^2*q1*q3 + 11*p4^2*p1*q3 + 90*p5*p4*q1*q3 + 16*p2*p1*q2^2 + 132*p4*q1*q2^2 + 7*p2*p1*q1*q2 + 5*p4*p1*q1*q2 + 132*p5*q1^2*q2 + 23*p5*p1*q1*q2 + 55*p6*p1*q1*q2 + 16*p2^2*q1*q2 + 47*p2^2*q2 + 46*p5*p2*q1*q2 + 9*p5*p2*p1*q2 + 16*p5*p4*q1*q2 + 11*p5*p4*p1*q2 + 62*p5^2*q1*q2 + 10*p4*q1^3 + 40*p4*p1*q1^2 + 5*p5*p1*q1^2 + 23*p6*p1*q1^2 + 110*p6*p2*q1^2 + 9*p6*p2*p1*q1 + 29*p4^2*q1^2 + 11*p6*p4*p1*q1 + 62*p6*p5*q1^2 + 23*p6*p2^2*q1 + 90*p6*p4*p2*q1 + 62*p2*q2^2*q7 + 23*p4*p2*q2*q3 + 23*p5*p2^2*q2 + 90*p5*p4*p2*q2 + 6*p4*p2*q3^2 + 5*p2^3*q3 + 23*p4*p2^2*q3 + 90*p4^2*p2*q3 + 16*p4*q2*q3^2 + 28*p4^2*q2*q3 + 16*p4^2*q2^2 + 101*q13 := by positivity
    apply contradiction.ne'
    linear_combination
      (- 49 - 39*q12 + 39*q11 + 9*q3 - 27*q2 + 49*q1 + 14*p2 + 11*p4 + 40*p5 - 9*q3^2 + 17*p4*q2 - 18*p5*q1 - 5*p6*p2) * e1 +
      (19 - 39*q11 + 109*q7 + 81*q1 + 28*p2 + 45*p4 - 22*p5 - 5*p6 + 7*p2*q2 - 5*p5*p2) * e2 +
      (27 + 7*q3 - 17*p4 - 5*p2*q7 + 9*q1*q3 + 13*p6*q3 + 16*p2*q2 + 55*p6*q1 - 5*p4*p2) * e3 +
      (9*q3 - 7*q2 + 40*p2 + 62*q2*q7 - 5*p6*q2 - 9*p5*q1) * e4 +
      (18 + 39*q7 - 25*q2 - 40*p1 + 17*p2 + 11*p4*q3 + 10*q1^2 + 40*p1*q1 + 29*p4*q1 + 5*p2^2) * e5 +
      (- 5 - 101*q7 + 132*q3 + 8*q1 + 16*q3^2 + 9*p1*q3 + 23*p2*q3 + 28*p4*q3 + 132*q1*q2 + 16*p4*q2 + 5*p1*q1 + 5*p2*p1) * e6 +
      (47 + 5*p2 - 5*p2*q3 + 23*p1*q1 + 55*p2*q1 + 62*p5*q1 + 9*p2*p1 + 11*p4*p1 + 23*p2^2 + 90*p4*p2) * e7 +
      (- 132*q1 - 11*p4 + 5*p2*q2) * e8 +
      (- 119 - 29*q3 - 55*q1 - 9*p1 - 23*p2 - 28*p4 + 5*p2*q1) * e9 +
      (39*q2 - 39*q1 - 62*p2) * e11 +
      (- 39 + 39*q1) * e12 +
      (101) * e13

set_option maxHeartbeats 40000000 in
private lemma pattern8 (p1 p2 p8 q1 q3 q4 q5 q6 q7 q11 q12 q13 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp8 : 0 < p8) (hq1 : 0 < q1) (hq3 : 0 < q3)
    (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq11 : 0 ≤ q11)
    (hq12 : 0 ≤ q12) (hq13 : 0 ≤ q13)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (p1*q1 + p2))
    (e3 : Binary (q3 + p2*q1))
    (e4 : Binary (q4 + p1*q3))
    (e5 : Binary (q5 + p1*q4 + p2*q3))
    (e6 : Binary (q6 + p1*q5 + p2*q4))
    (e7 : Binary (q7 + p1*q6 + p2*q5))
    (e8 : Binary (p1*q7 + p2*q6 + p8))
    (e9 : Binary (p2*q7 + p8*q1))
    (e11 : Binary (q11 + p8*q3 + q1))
    (e12 : Binary (q12 + p1*q11 + p8*q4))
    (e13 : Binary (q13 + p1*q12 + p2*q11 + p8*q5 + q3)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e5 := one e5 (by positivity)
  have e8 := one e8 (by positivity)
  have e9 := one e9 (by positivity)
  have e11 := one e11 (by positivity)
  have e13 := one e13 (by positivity)
  rcases e6 with hzero | e6
  · have zq4 : q4 = 0 := by
      by_contra h
      have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
      have bad : 0 < q6 + p1*q5 + p2*q4 := by positivity
      exact bad.ne' hzero
    have zq5 : q5 = 0 := by
      by_contra h
      have pos : 0 < q5 := lt_of_le_of_ne hq5 (Ne.symm h)
      have bad : 0 < q6 + p1*q5 + p2*q4 := by positivity
      exact bad.ne' hzero
    have zq6 : q6 = 0 := by
      by_contra h
      have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
      have bad : 0 < q6 + p1*q5 + p2*q4 := by positivity
      exact bad.ne' hzero
    simp only [zq4, zq5, zq6, add_zero, mul_zero, zero_add] at e4 e5 e7 e8 e12 e13
    rcases e7 with hzero | e7
    · have zq7 : q7 = 0 := by
        by_contra h
        have pos : 0 < q7 := lt_of_le_of_ne hq7 (Ne.symm h)
        have bad : 0 < q7 := by positivity
        exact bad.ne' hzero
      simp only [zq7, mul_zero, zero_add] at e8 e9
      rcases e12 with hzero | e12
      · have zq11 : q11 = 0 := by
          by_contra h
          have pos : 0 < q11 := lt_of_le_of_ne hq11 (Ne.symm h)
          have bad : 0 < q12 + p1*q11 := by positivity
          exact bad.ne' hzero
        have zq12 : q12 = 0 := by
          by_contra h
          have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
          have bad : 0 < q12 + p1*q11 := by positivity
          exact bad.ne' hzero
        simp only [zq11, zq12, add_zero, mul_zero, zero_add] at e11 e13
        have contradiction : 0 < q1*q3 + p2*q1 := by positivity
        apply contradiction.ne'
        linear_combination
          (q3) * e1 +
          (1) * e3 +
          (- 1) * e4
      · have contradiction : 0 < q1*q3 + p2*q1 := by positivity
        apply contradiction.ne'
        linear_combination
          (q3) * e1 +
          (1) * e3 +
          (- 1) * e4
    · rcases e12 with hzero | e12
      · have zq11 : q11 = 0 := by
          by_contra h
          have pos : 0 < q11 := lt_of_le_of_ne hq11 (Ne.symm h)
          have bad : 0 < q12 + p1*q11 := by positivity
          exact bad.ne' hzero
        have zq12 : q12 = 0 := by
          by_contra h
          have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
          have bad : 0 < q12 + p1*q11 := by positivity
          exact bad.ne' hzero
        simp only [zq11, zq12, add_zero, mul_zero, zero_add] at e11 e13
        have contradiction : 0 < q1*q3 + p2*q1 := by positivity
        apply contradiction.ne'
        linear_combination
          (q3) * e1 +
          (1) * e3 +
          (- 1) * e4
      · have contradiction : 0 < q1*q3 + p2*q1 := by positivity
        apply contradiction.ne'
        linear_combination
          (q3) * e1 +
          (1) * e3 +
          (- 1) * e4
  · rcases e7 with hzero | e7
    · have zq5 : q5 = 0 := by
        by_contra h
        have pos : 0 < q5 := lt_of_le_of_ne hq5 (Ne.symm h)
        have bad : 0 < q7 + p1*q6 + p2*q5 := by positivity
        exact bad.ne' hzero
      have zq6 : q6 = 0 := by
        by_contra h
        have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
        have bad : 0 < q7 + p1*q6 + p2*q5 := by positivity
        exact bad.ne' hzero
      have zq7 : q7 = 0 := by
        by_contra h
        have pos : 0 < q7 := lt_of_le_of_ne hq7 (Ne.symm h)
        have bad : 0 < q7 + p1*q6 + p2*q5 := by positivity
        exact bad.ne' hzero
      simp only [zq5, zq6, zq7, add_zero, mul_zero, zero_add] at e5 e6 e8 e9 e13
      rcases e12 with hzero | e12
      · have zq4 : q4 = 0 := by
          by_contra h
          have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
          have bad : 0 < q12 + p1*q11 + p8*q4 := by positivity
          exact bad.ne' hzero
        have zq11 : q11 = 0 := by
          by_contra h
          have pos : 0 < q11 := lt_of_le_of_ne hq11 (Ne.symm h)
          have bad : 0 < q12 + p1*q11 + p8*q4 := by positivity
          exact bad.ne' hzero
        have zq12 : q12 = 0 := by
          by_contra h
          have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
          have bad : 0 < q12 + p1*q11 + p8*q4 := by positivity
          exact bad.ne' hzero
        simp only [zq4, zq11, zq12, add_zero, mul_zero, zero_add] at e4 e5 e6 e11 e13
        norm_num at e6
      · have contradiction : 0 < p1*q1 + p1^2 := by positivity
        apply contradiction.ne'
        linear_combination
          (1 + p1) * e1 +
          (q1) * e8 +
          (- 1) * e9
    · rcases e12 with hzero | e12
      · have zq4 : q4 = 0 := by
          by_contra h
          have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
          have bad : 0 < q12 + p1*q11 + p8*q4 := by positivity
          exact bad.ne' hzero
        have zq11 : q11 = 0 := by
          by_contra h
          have pos : 0 < q11 := lt_of_le_of_ne hq11 (Ne.symm h)
          have bad : 0 < q12 + p1*q11 + p8*q4 := by positivity
          exact bad.ne' hzero
        have zq12 : q12 = 0 := by
          by_contra h
          have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
          have bad : 0 < q12 + p1*q11 + p8*q4 := by positivity
          exact bad.ne' hzero
        simp only [zq4, zq11, zq12, add_zero, mul_zero, zero_add] at e4 e5 e6 e11 e13
        have contradiction : 0 < q1*q3 + p2*q1 := by positivity
        apply contradiction.ne'
        linear_combination
          (q3) * e1 +
          (1) * e3 +
          (- 1) * e4
      · have contradiction : 0 < 8032*q1*q11 + 4928*q1^2*q11 + 806*p1*q1^2*q11 + 806*p1^2*q6^2 + 1032*p2*p1*q3*q6 + 1866*p2*p1^2*q6 + 4528*p1^3*q5 + 430*p1*q3^3 + 1540*p1^3*q3 + 1510*p1^3*q1 + 2686*p1^4 + 2570*p8*p1^3 := by positivity
        apply contradiction.ne'
        linear_combination
          (- 403*q12 + 4144*q11 - 3520*q7 - 1230*q6 + 2362*q5 - 1178*q4 - 1472*q3 - 6780*q1 + 5172*p1 + 3099*p2 -
              806*q1*q12 + 4928*q1*q11 + 3790*q4*q7 - 1866*p1*q7 - 3056*p2*q7 + 1520*q6^2 - 3020*q5*q6 + 688*p2*q6 -
              62*q4*q5 + 4164*p1*q5 + 2522*p2*q5 - 806*p8*q5 - 430*q3*q4 - 4616*p1*q4 - 1506*p2*q4 + 1300*p8*q1 +
              2686*p1^2 + 1176*p2*p1 + 704*p8*p1 + 1049*p8*p2 + 1520*p1*q4*q7 - 806*p2*q4*q7 - 1762*p1*q3*q7 -
              1866*p1^2*q7 + 1405*p2*p1*q7 - 58*p2^2*q6 - 750*p1*q4*q5 + 5482*p1^2*q5 - 3076*p1^2*q4 - 898*p2*p1*q4 +
              4030*p8*p2*q3 + 2686*p1^3 + 2570*p8*p1^2) * e1 +
          (4990 + 403*q12 - 4525*q11 + 2554*q7 - 3002*q5 + 4616*q4 - 1204*q3 - 2283*p1 - 1852*p2 - 3787*p8 -
              403*p1*q11 - 3224*q5*q7 - 3040*q4*q7 + 8796*q3*q7 - 1230*q1*q7 + 2272*p1*q7 + 1049*p2*q7 + 1612*q6^2 +
              1520*q5*q6 - 3244*q4*q6 - 58*p2*q6 + 112*q5^2 + 750*q4*q5 - 2092*q3*q5 - 5482*p1*q5 + 688*p2*q5 +
              800*q4^2 + 4238*p1*q4 + 1698*p2*q4 + 3627*p8*q4 - 430*q3^2 - 1204*p2*q3 + 311*p8*q3 - 1176*p1^2 -
              1107*p8*p1) * e2 +
          (- 5258 + 6816*q7 - 2522*q5 - 860*q4 - 130*p1 - 2454*p1*q7 - 1230*q1*q6 + 464*p1*q6 + 58*p2*q6 -
              688*p1*q5 - 430*q3*q4 - 800*p1*q4) * e3 +
          (2634 - 2444*q6 + 688*q5 + 800*q4 + 1204*q1 + 3515*p8 - 3902*q1*q7 + 730*p1*q7 + 1520*p2*q7 + 862*q1*q5 -
              750*p2*q5 + 430*q3^2 + 430*q1*q3 + 2366*p2*q1 - 311*p8*q1 + 1540*p1^2 - 3076*p2*p1 + 403*p8*p1 -
              1852*p2^2 - 4836*p8*p2) * e4 +
          (- 3112*q7 - 750*q6 + 112*q5 + 430*q3 + 1204*p2 - 806*p8 - 1520*p1*q7 + 3132*q1*q6 + 750*p1*q5 -
              800*q1*q4 - 1162*p1*q1 - 4030*p8*q1 + 3076*p1^2 + 1852*p2*p1) * e5 +
          (- 3618 + 1520*q7 + 3132*q6 - 750*q5 - 800*q4 - 1758*p1 + 154*p2 + 806*p8 + 1612*q1*q7 - 1520*q1*q6 -
              806*p2*q6 - 112*q1*q5 + 1230*q1*q3 - 954*p1^2) * e6 +
          (4258 - 1520*q6 - 112*q5 + 750*q4 + 1980*q3 + 954*p1 - 688*p2 - 1612*q1*q6 + 806*p1*q6 + 112*q1*q4) * e7 +
          (- 272 - 806*q6 + 112*q4 + 692*q3 - 688*q1 + 1612*q1*q5 + 1520*q1*q4 + 806*p2*q4 - 3132*q1*q3 +
              1032*p1*q3 + 1230*q1^2 - 406*p1*q1 + 1866*p1^2 + 58*p2*p1) * e8 +
          (- 2353 + 3224*q5 - 806*q4 - 5684*q3 - 2530*q1 + 2189*p1 - 1049*p2 - 806*q1*q4 - 1463*p1^2) * e9 +
          (- 381 + 8816*q1 - 4547*p1 + 4525*p2 - 403*p1^2 + 806*p2*p1) * e11 +
          (- 403*q1 + 403*p1 - 403*p2 + 806*q1^2 + 403*p1*q1) * e12

set_option maxHeartbeats 40000000 in
private lemma pattern9 (p1 p2 p4 p8 q1 q3 q4 q5 q7 q11 q12 q13 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp4 : 0 < p4) (hp8 : 0 < p8) (hq1 : 0 < q1)
    (hq3 : 0 < q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq7 : 0 ≤ q7) (hq11 : 0 ≤ q11)
    (hq12 : 0 ≤ q12) (hq13 : 0 ≤ q13)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (p1*q1 + p2))
    (e3 : Binary (q3 + p2*q1))
    (e4 : Binary (q4 + p1*q3 + p4))
    (e5 : Binary (q5 + p1*q4 + p2*q3 + p4*q1))
    (e6 : Binary (p1*q5 + p2*q4))
    (e7 : Binary (q7 + p2*q5 + p4*q3))
    (e8 : Binary (p1*q7 + p4*q4 + p8))
    (e9 : Binary (p2*q7 + p4*q5 + p8*q1))
    (e11 : Binary (q11 + p4*q7 + p8*q3 + q1))
    (e12 : Binary (q12 + p1*q11 + p8*q4))
    (e13 : Binary (q13 + p1*q12 + p2*q11 + p8*q5 + q3)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e5 := one e5 (by positivity)
  have e7 := one e7 (by positivity)
  have e8 := one e8 (by positivity)
  have e9 := one e9 (by positivity)
  have e11 := one e11 (by positivity)
  have e13 := one e13 (by positivity)
  rcases e6 with hzero | e6
  · have zq4 : q4 = 0 := by
      by_contra h
      have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
      have bad : 0 < p1*q5 + p2*q4 := by positivity
      exact bad.ne' hzero
    have zq5 : q5 = 0 := by
      by_contra h
      have pos : 0 < q5 := lt_of_le_of_ne hq5 (Ne.symm h)
      have bad : 0 < p1*q5 + p2*q4 := by positivity
      exact bad.ne' hzero
    simp only [zq4, zq5, add_zero, mul_zero, zero_add] at e4 e5 e7 e8 e9 e12 e13
    rcases e12 with hzero | e12
    · have zq11 : q11 = 0 := by
        by_contra h
        have pos : 0 < q11 := lt_of_le_of_ne hq11 (Ne.symm h)
        have bad : 0 < q12 + p1*q11 := by positivity
        exact bad.ne' hzero
      have zq12 : q12 = 0 := by
        by_contra h
        have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
        have bad : 0 < q12 + p1*q11 := by positivity
        exact bad.ne' hzero
      simp only [zq11, zq12, add_zero, mul_zero, zero_add] at e11 e13
      have contradiction : 0 < p1^2*q1*q3 + 2*p4*p1^3 := by positivity
      apply contradiction.ne'
      linear_combination
        (- 1 - p1 - p2 + 2*p4 + 2*p4*p1 + 2*p4*p1^2) * e1 +
        (1 + q3 - p8 + p1*q3 - p4*p1 - p4^2) * e2 +
        (1) * e3 +
        (1 - q1 + p2 - p4 + p2*p1 + p4*p2) * e4 +
        (- 1 - 2*p1 - p1^2 + p4*p1) * e5 +
        (p1 - 2*p2*p1) * e7 +
        (- 1 + p2) * e8 +
        (p1) * e9
    · have contradiction : 0 < p1^2*q1*q3 + 2*p4*p1^3 := by positivity
      apply contradiction.ne'
      linear_combination
        (- 1 - p1 - p2 + 2*p4 + 2*p4*p1 + 2*p4*p1^2) * e1 +
        (1 + q3 - p8 + p1*q3 - p4*p1 - p4^2) * e2 +
        (1) * e3 +
        (1 - q1 + p2 - p4 + p2*p1 + p4*p2) * e4 +
        (- 1 - 2*p1 - p1^2 + p4*p1) * e5 +
        (p1 - 2*p2*p1) * e7 +
        (- 1 + p2) * e8 +
        (p1) * e9
  · rcases e12 with hzero | e12
    · have zq4 : q4 = 0 := by
        by_contra h
        have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
        have bad : 0 < q12 + p1*q11 + p8*q4 := by positivity
        exact bad.ne' hzero
      have zq11 : q11 = 0 := by
        by_contra h
        have pos : 0 < q11 := lt_of_le_of_ne hq11 (Ne.symm h)
        have bad : 0 < q12 + p1*q11 + p8*q4 := by positivity
        exact bad.ne' hzero
      have zq12 : q12 = 0 := by
        by_contra h
        have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
        have bad : 0 < q12 + p1*q11 + p8*q4 := by positivity
        exact bad.ne' hzero
      simp only [zq4, zq11, zq12, add_zero, mul_zero, zero_add] at e4 e5 e6 e8 e11 e13
      have contradiction : 0 < q1*q5 + p4*q1 + p2*q3 := by positivity
      apply contradiction.ne'
      linear_combination
        (q5) * e1 +
        (1) * e5 +
        (- 1) * e6
    · have contradiction : 0 < p4*q1 + p1*q1*q3 + p2*p1*q3 + p4*p1*q1 := by positivity
      apply contradiction.ne'
      linear_combination
        (1 - q4 - p1*q4) * e1 +
        (q4) * e2 +
        (q1) * e4 +
        (p1) * e5 +
        (- 1) * e6

set_option maxHeartbeats 40000000 in
private lemma pattern10 (p1 p2 p5 p8 q1 q3 q4 q6 q7 q11 q12 q13 q14 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp5 : 0 < p5) (hp8 : 0 < p8) (hq1 : 0 < q1)
    (hq3 : 0 < q3) (hq4 : 0 ≤ q4) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq11 : 0 ≤ q11)
    (hq12 : 0 ≤ q12) (hq13 : 0 ≤ q13) (hq14 : 0 ≤ q14)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (p1*q1 + p2))
    (e3 : Binary (q3 + p2*q1))
    (e4 : Binary (q4 + p1*q3))
    (e5 : Binary (p1*q4 + p2*q3 + p5))
    (e6 : Binary (q6 + p2*q4 + p5*q1))
    (e7 : Binary (q7 + p1*q6))
    (e8 : Binary (p1*q7 + p2*q6 + p5*q3 + p8))
    (e9 : Binary (p2*q7 + p5*q4 + p8*q1))
    (e11 : Binary (q11 + p5*q6 + p8*q3 + q1))
    (e12 : Binary (q12 + p1*q11 + p5*q7 + p8*q4))
    (e13 : Binary (q13 + p1*q12 + p2*q11 + q3))
    (e14 : Binary (q14 + p1*q13 + p2*q12 + p8*q6 + q4)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e5 := one e5 (by positivity)
  have e6 := one e6 (by positivity)
  have e8 := one e8 (by positivity)
  have e9 := one e9 (by positivity)
  have e11 := one e11 (by positivity)
  have e13 := one e13 (by positivity)
  rcases e7 with hzero | e7
  · have zq6 : q6 = 0 := by
      by_contra h
      have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
      have bad : 0 < q7 + p1*q6 := by positivity
      exact bad.ne' hzero
    have zq7 : q7 = 0 := by
      by_contra h
      have pos : 0 < q7 := lt_of_le_of_ne hq7 (Ne.symm h)
      have bad : 0 < q7 + p1*q6 := by positivity
      exact bad.ne' hzero
    simp only [zq6, zq7, add_zero, mul_zero, zero_add] at e6 e8 e9 e11 e12 e14
    rcases e12 with hzero | e12
    · have zq4 : q4 = 0 := by
        by_contra h
        have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
        have bad : 0 < q12 + p1*q11 + p8*q4 := by positivity
        exact bad.ne' hzero
      have zq11 : q11 = 0 := by
        by_contra h
        have pos : 0 < q11 := lt_of_le_of_ne hq11 (Ne.symm h)
        have bad : 0 < q12 + p1*q11 + p8*q4 := by positivity
        exact bad.ne' hzero
      have zq12 : q12 = 0 := by
        by_contra h
        have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
        have bad : 0 < q12 + p1*q11 + p8*q4 := by positivity
        exact bad.ne' hzero
      simp only [zq4, zq11, zq12, add_zero, mul_zero, zero_add] at e4 e5 e6 e9 e11 e13 e14
      rcases e14 with hzero | e14
      · have zq13 : q13 = 0 := by
          by_contra h
          have pos : 0 < q13 := lt_of_le_of_ne hq13 (Ne.symm h)
          have bad : 0 < q14 + p1*q13 := by positivity
          exact bad.ne' hzero
        have zq14 : q14 = 0 := by
          by_contra h
          have pos : 0 < q14 := lt_of_le_of_ne hq14 (Ne.symm h)
          have bad : 0 < q14 + p1*q13 := by positivity
          exact bad.ne' hzero
        simp only [zq13, zq14, zero_add] at e13
        have contradiction : 0 < q1*q3 + p2*q1 := by positivity
        apply contradiction.ne'
        linear_combination
          (q3) * e1 +
          (1) * e3 +
          (- 1) * e4
      · have contradiction : 0 < q1*q3 + p2*q1 := by positivity
        apply contradiction.ne'
        linear_combination
          (q3) * e1 +
          (1) * e3 +
          (- 1) * e4
    · rcases e14 with hzero | e14
      · have zq4 : q4 = 0 := by
          by_contra h
          have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
          have bad : 0 < q14 + p1*q13 + p2*q12 + q4 := by positivity
          exact bad.ne' hzero
        have zq12 : q12 = 0 := by
          by_contra h
          have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
          have bad : 0 < q14 + p1*q13 + p2*q12 + q4 := by positivity
          exact bad.ne' hzero
        have zq13 : q13 = 0 := by
          by_contra h
          have pos : 0 < q13 := lt_of_le_of_ne hq13 (Ne.symm h)
          have bad : 0 < q14 + p1*q13 + p2*q12 + q4 := by positivity
          exact bad.ne' hzero
        have zq14 : q14 = 0 := by
          by_contra h
          have pos : 0 < q14 := lt_of_le_of_ne hq14 (Ne.symm h)
          have bad : 0 < q14 + p1*q13 + p2*q12 + q4 := by positivity
          exact bad.ne' hzero
        simp only [zq4, zq12, zq13, zq14, add_zero, mul_zero, zero_add] at e4 e5 e6 e9 e12 e13
        have contradiction : 0 < q1*q3 + p2*q1 := by positivity
        apply contradiction.ne'
        linear_combination
          (q3) * e1 +
          (1) * e3 +
          (- 1) * e4
      · have contradiction : 0 < q11 + p5^2*p1 := by positivity
        apply contradiction.ne'
        linear_combination
          (- 1 + p5^2) * e1 +
          (p8) * e2 +
          (- p8) * e3 +
          (p5) * e5 +
          (- p5) * e6 +
          (- p2) * e8 +
          (- p1 + p2) * e9 +
          (1) * e11
  · rcases e12 with hzero | e12
    · have zq4 : q4 = 0 := by
        by_contra h
        have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
        have bad : 0 < q12 + p1*q11 + p5*q7 + p8*q4 := by positivity
        exact bad.ne' hzero
      have zq7 : q7 = 0 := by
        by_contra h
        have pos : 0 < q7 := lt_of_le_of_ne hq7 (Ne.symm h)
        have bad : 0 < q12 + p1*q11 + p5*q7 + p8*q4 := by positivity
        exact bad.ne' hzero
      have zq11 : q11 = 0 := by
        by_contra h
        have pos : 0 < q11 := lt_of_le_of_ne hq11 (Ne.symm h)
        have bad : 0 < q12 + p1*q11 + p5*q7 + p8*q4 := by positivity
        exact bad.ne' hzero
      have zq12 : q12 = 0 := by
        by_contra h
        have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
        have bad : 0 < q12 + p1*q11 + p5*q7 + p8*q4 := by positivity
        exact bad.ne' hzero
      simp only [zq4, zq7, zq11, zq12, add_zero, mul_zero, zero_add] at e4 e5 e6 e7 e8 e9 e11 e13 e14
      rcases e14 with hzero | e14
      · have zq6 : q6 = 0 := by
          by_contra h
          have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
          have bad : 0 < q14 + p1*q13 + p8*q6 := by positivity
          exact bad.ne' hzero
        have zq13 : q13 = 0 := by
          by_contra h
          have pos : 0 < q13 := lt_of_le_of_ne hq13 (Ne.symm h)
          have bad : 0 < q14 + p1*q13 + p8*q6 := by positivity
          exact bad.ne' hzero
        have zq14 : q14 = 0 := by
          by_contra h
          have pos : 0 < q14 := lt_of_le_of_ne hq14 (Ne.symm h)
          have bad : 0 < q14 + p1*q13 + p8*q6 := by positivity
          exact bad.ne' hzero
        simp only [zq6, zq13, zq14, mul_zero, zero_add] at e6 e7 e8 e11 e13
        norm_num at e7
      · have contradiction : 0 < q1*q3 + p2*q1 := by positivity
        apply contradiction.ne'
        linear_combination
          (q3) * e1 +
          (1) * e3 +
          (- 1) * e4
    · rcases e14 with hzero | e14
      · have zq4 : q4 = 0 := by
          by_contra h
          have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
          have bad : 0 < q14 + p1*q13 + p2*q12 + p8*q6 + q4 := by positivity
          exact bad.ne' hzero
        have zq6 : q6 = 0 := by
          by_contra h
          have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
          have bad : 0 < q14 + p1*q13 + p2*q12 + p8*q6 + q4 := by positivity
          exact bad.ne' hzero
        have zq12 : q12 = 0 := by
          by_contra h
          have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
          have bad : 0 < q14 + p1*q13 + p2*q12 + p8*q6 + q4 := by positivity
          exact bad.ne' hzero
        have zq13 : q13 = 0 := by
          by_contra h
          have pos : 0 < q13 := lt_of_le_of_ne hq13 (Ne.symm h)
          have bad : 0 < q14 + p1*q13 + p2*q12 + p8*q6 + q4 := by positivity
          exact bad.ne' hzero
        have zq14 : q14 = 0 := by
          by_contra h
          have pos : 0 < q14 := lt_of_le_of_ne hq14 (Ne.symm h)
          have bad : 0 < q14 + p1*q13 + p2*q12 + p8*q6 + q4 := by positivity
          exact bad.ne' hzero
        simp only [zq4, zq6, zq12, zq13, zq14, add_zero, mul_zero, zero_add] at e4 e5 e6 e7 e8 e9 e11 e12 e13
        have contradiction : 0 < q1*q3 + p2*q1 := by positivity
        apply contradiction.ne'
        linear_combination
          (q3) * e1 +
          (1) * e3 +
          (- 1) * e4
      · have contradiction : 0 < 18394*p1*q13 + 7426*p1^2*q1*q11 + 1142*p5^2*q1*q3 + 9670*p5*p1^3*q6 + 1988*p1^3*q4^2 + 922*p5*p1^2*q3^2 + 266*p5*p2*p1*q3^2 + 5614*p8*p1*q1^2*q3 + 7098*p5*p1^3*q3 + 26166*p8*p1^3*q3 + 946*p5*p2*p1^2*q3 + 3470*p1^3*q1^2 + 19136*p8*p1^2*q1^2 + 7364*p5^2*q1^3 + 25960*p5^2*p1*q1^2 + 4542*p1^4*q1 + 1516*p8*p1^3*q1 + 24706*p5^2*p1^2*q1 + 4380*p5^2*p2*p1*q1 + 9144*p5^2*p1^3 + 10420*q14 := by positivity
        apply contradiction.ne'
        linear_combination
          (7669 - 390*q13 + 517*q12 - 14*q6 - 6600*q4 - 656*q3 - 2155*p1 + 7030*p2 + 2369*p5 + 127*p2*q11 +
              28*q6*q7 - 930*q4*q7 + 1485*p2*q7 + 14*p2*q6 - 42*p5*q6 - 5520*p1*q4 - 503*p5*q4 + 1020*p8*q3 +
              237*p2*q1 + 8364*p1^2 + 3822*p2*p1 + 810*p5*p1 + 15715*p8*p1 + 946*p5*p2 - 9448*p8*p2 + 13524*p5^2 +
              2112*p8*p5 + 1544*p1*q3*q7 - 1960*p1^2*q7 + 430*p2^2*q7 - 14*q3*q4*q6 + 14*p2*q4*q6 + 1872*p5*p1*q6 +
              486*p2^2*q6 - 1171*p5*p2*q6 - 531*p8*q1*q4 - 2474*p1^2*q4 - 141*p8*p1*q4 - 14*p5*q1*q3 + 680*p5*p1*q3 -
              4063*p8*p2*q1 + 7364*p5^2*q1 + 9144*p5^2*p1 + 5120*p5*p1^2*q3 + 127*p8*p1^2*q3 + 7364*p5^2*q1^2 +
              4542*p1^3*q1 + 1516*p8*p1^2*q1 + 15562*p5^2*p1*q1 + 9144*p5^2*p1^2) * e1 +
          (- 5534*q12 + 517*q11 + 14*q7 - 930*q6 + 5520*q4 - 6586*q3 - 9563*p1 - 4452*p2 + 112*p5 + 4778*p8 +
              2282*p1*q11 - 2474*q3*q7 + 1960*p1*q7 - 6552*p5*q7 + 28*q6^2 - 14*q4*q6 - 472*p2*q6 - 3283*p5*q6 +
              14*q4^2 + 2474*p1*q4 + 14*p2*q4 + 94*p8*q4 - 666*p5*q3 - 3822*p1^2 + 5482*p8*p1 - 430*p2*p1*q7 -
              14*q3^2*q6 + 5083*p8*q1*q3 - 3132*p5*p1*q3 - 127*p8*p1*q3 - 1072*p1^2*q1 + 17620*p8*p1*q1 + 2112*p5^2*q1) * e2 +
          (- 6572 - 280*q11 - 2474*q7 + 6280*p1 - 932*p5 + 503*p8 - 430*p2*q7 - 14*q4*q6 - 14*q3*q6 + 14*p1*q6 -
              486*p2*q6 - 14*p1*q4 - 280*p8*q3 + 4063*p8*q1 + 1072*p1^2 - 13557*p8*p1 - 2112*p5^2 + 430*p1^2*q7 -
              922*p5*p1*q4 + 4380*p5^2*p1) * e3 +
          (- 12000 - 444*q7 - 14*q6 + 14*q4 + 6586*q1 - 3060*p1 - 5034*p2 + 5111*p8 + 930*q1*q7 - 1974*p1*q7 -
              14*p2*q7 + 14*p5*q4 - 2474*p2*p1 + 2480*p5*p1 - 834*p5*p2 + 15184*p8*p2 - 11438*p5^2 + 14*q1*q3*q6 +
              922*p5*p1*q3 + 266*p5*p2*q3 + 531*p8*q1^2 + 1978*p5*p1^2 + 17675*p8*p1^2 + 946*p5*p2*p1) * e4 +
          (6586 + 2904*q7 + 486*q6 + 5034*p1 - 26*p5 + 14*p1*q7 + 14*q3*q6 + 14*q1*q6 - 14*q1*q4 - 4566*p8*q1 +
              2474*p1^2 - 9170*p8*p1 + 1988*p1^2*q4) * e5 +
          (- 472 + 28*q7 + 28*q6 - 14*q4 - 14*p2 - 4048*p5 - 10392*p8 + 14*q1*q3 - 266*p5*q3 - 946*p5*p1 -
              1988*p1^2*q3 + 922*p5*p1*q1) * e6 +
          (28 - 486*q4 + 930*q1 + 1516*p2 - 4439*p5 - 28*q1*q6 + 1988*p1*q3 + 458*p2*q1 + 489*p5*q1 - 1960*p2*p1 -
              1999*p5*p1 - 4452*p2^2 + 1306*p5*p1^2) * e7 +
          (- 28*q6 - 14*q1 - 1530*p1 + 958*p2 + 2112*p5 - 14*p1*q4 + 1408*p5*q1 + 1960*p1^2 + 3966*p2*p1 + 7058*p5*p1) * e8 +
          (- 489 - 14*q4 + 531*q1 - 2873*p1 + 4882*p2 + 11438*p5 - 3966*p1^2) * e9 +
          (237 + 280*q3 + 7299*p1 - 237*p2*q1 + 127*p1^2 - 5887*p2*p1 + 8364*p1^3) * e11 +
          (- 5017 - 517*q1 - 127*p1 - 4886*p2 + 5144*p1*q1 - 8364*p1^2) * e12 +
          (- 390 + 390*q1 + 8364*p1) * e13 +
          (10420) * e14

set_option maxHeartbeats 40000000 in
private lemma pattern11 (p1 p2 p4 p5 p8 q1 q3 q4 q7 q11 q12 q13 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp4 : 0 < p4) (hp5 : 0 < p5) (hp8 : 0 < p8)
    (hq1 : 0 < q1) (hq3 : 0 < q3) (hq4 : 0 ≤ q4) (hq7 : 0 ≤ q7) (hq11 : 0 ≤ q11)
    (hq12 : 0 ≤ q12) (hq13 : 0 ≤ q13)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (p1*q1 + p2))
    (e3 : Binary (q3 + p2*q1))
    (e4 : Binary (q4 + p1*q3 + p4))
    (e5 : Binary (p1*q4 + p2*q3 + p4*q1 + p5))
    (e6 : Binary (p2*q4 + p5*q1))
    (e7 : Binary (q7 + p4*q3))
    (e8 : Binary (p1*q7 + p4*q4 + p5*q3 + p8))
    (e9 : Binary (p2*q7 + p5*q4 + p8*q1))
    (e11 : Binary (q11 + p4*q7 + p8*q3 + q1))
    (e12 : Binary (q12 + p1*q11 + p5*q7 + p8*q4))
    (e13 : Binary (q13 + p1*q12 + p2*q11 + q3)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e5 := one e5 (by positivity)
  have e6 := one e6 (by positivity)
  have e7 := one e7 (by positivity)
  have e8 := one e8 (by positivity)
  have e9 := one e9 (by positivity)
  have e11 := one e11 (by positivity)
  have e13 := one e13 (by positivity)
  rcases e12 with hzero | e12
  · have zq4 : q4 = 0 := by
      by_contra h
      have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
      have bad : 0 < q12 + p1*q11 + p5*q7 + p8*q4 := by positivity
      exact bad.ne' hzero
    have zq7 : q7 = 0 := by
      by_contra h
      have pos : 0 < q7 := lt_of_le_of_ne hq7 (Ne.symm h)
      have bad : 0 < q12 + p1*q11 + p5*q7 + p8*q4 := by positivity
      exact bad.ne' hzero
    have zq11 : q11 = 0 := by
      by_contra h
      have pos : 0 < q11 := lt_of_le_of_ne hq11 (Ne.symm h)
      have bad : 0 < q12 + p1*q11 + p5*q7 + p8*q4 := by positivity
      exact bad.ne' hzero
    have zq12 : q12 = 0 := by
      by_contra h
      have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
      have bad : 0 < q12 + p1*q11 + p5*q7 + p8*q4 := by positivity
      exact bad.ne' hzero
    simp only [zq4, zq7, zq11, zq12, add_zero, mul_zero, zero_add] at e4 e5 e6 e7 e8 e9 e11 e13
    have contradiction : 0 < p4*q1 + p5*p1 + p2*q3 := by positivity
    apply contradiction.ne'
    linear_combination
      (p5) * e1 +
      (1) * e5 +
      (- 1) * e6
  · have contradiction : 0 < p4*p1*q4 + p2*p1*q3 + p1^2*q1 + p4*p1^2 + 2*p5*p1^2 + p4*p2*p1 + 2*p4^2*q1 + p1*q1*q3*q4 + p1^2*q3*q4 + p1^2*q1*q4 + p4*p1*q1*q4 + p2*q1*q3^2 + p2*p1*q3^2 + p4*q1^2*q3 + 3*p4*p1*q1*q3 + p1^3*q3 + p2*p1^2*q3 + p4*p2*q1*q3 + p4*p2*p1*q3 + p4^2*q1^2 + p4^2*p2 := by positivity
    apply contradiction.ne'
    linear_combination
      (- q4 + q3 + p1 + 2*p5 - p1*q4 + 2*p5*p1) * e1 +
      (q4 - q3 + p1 + p1*q4) * e2 +
      (q1 + p2 - p5 + p4*q1 + p1^2 + p2*p1 + p4*p2) * e4 +
      (1 + p4 + q1*q3 + p1*q3 + p4*q1) * e5 +
      (- 2 - 2*p1 - p4) * e6 +
      (- p2 + p1*q1) * e7 +
      (- q1) * e8 +
      (1) * e9

set_option maxHeartbeats 40000000 in
private lemma pattern12 (p1 p2 p6 p8 q1 q3 q5 q6 q7 q11 q12 q13 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp6 : 0 < p6) (hp8 : 0 < p8) (hq1 : 0 < q1)
    (hq3 : 0 < q3) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq11 : 0 ≤ q11)
    (hq12 : 0 ≤ q12) (hq13 : 0 ≤ q13)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (p1*q1 + p2))
    (e3 : Binary (q3 + p2*q1))
    (e4 : Binary (p1*q3))
    (e5 : Binary (q5 + p2*q3))
    (e6 : Binary (q6 + p1*q5 + p6))
    (e7 : Binary (q7 + p1*q6 + p2*q5 + p6*q1))
    (e8 : Binary (p1*q7 + p2*q6 + p8))
    (e9 : Binary (p2*q7 + p6*q3 + p8*q1))
    (e11 : Binary (q11 + p6*q5 + p8*q3 + q1))
    (e12 : Binary (q12 + p1*q11 + p6*q6))
    (e13 : Binary (q13 + p1*q12 + p2*q11 + p6*q7 + p8*q5 + q3)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e5 := one e5 (by positivity)
  have e6 := one e6 (by positivity)
  have e7 := one e7 (by positivity)
  have e8 := one e8 (by positivity)
  have e9 := one e9 (by positivity)
  have e11 := one e11 (by positivity)
  have e13 := one e13 (by positivity)
  rcases e12 with hzero | e12
  · have zq6 : q6 = 0 := by
      by_contra h
      have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
      have bad : 0 < q12 + p1*q11 + p6*q6 := by positivity
      exact bad.ne' hzero
    have zq11 : q11 = 0 := by
      by_contra h
      have pos : 0 < q11 := lt_of_le_of_ne hq11 (Ne.symm h)
      have bad : 0 < q12 + p1*q11 + p6*q6 := by positivity
      exact bad.ne' hzero
    have zq12 : q12 = 0 := by
      by_contra h
      have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
      have bad : 0 < q12 + p1*q11 + p6*q6 := by positivity
      exact bad.ne' hzero
    simp only [zq6, zq11, zq12, add_zero, mul_zero, zero_add] at e6 e7 e8 e11 e13
    have contradiction : 0 < q1*q3 + p2*q1 := by positivity
    apply contradiction.ne'
    linear_combination
      (q3) * e1 +
      (1) * e3 +
      (- 1) * e4
  · have contradiction : 0 < q1*q3 + p2*q1 := by positivity
    apply contradiction.ne'
    linear_combination
      (q3) * e1 +
      (1) * e3 +
      (- 1) * e4

set_option maxHeartbeats 40000000 in
private lemma pattern13 (p1 p2 p4 p6 p8 q1 q3 q5 q7 q11 q12 q13 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp4 : 0 < p4) (hp6 : 0 < p6) (hp8 : 0 < p8)
    (hq1 : 0 < q1) (hq3 : 0 < q3) (hq5 : 0 ≤ q5) (hq7 : 0 ≤ q7) (hq11 : 0 ≤ q11)
    (hq12 : 0 ≤ q12) (hq13 : 0 ≤ q13)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (p1*q1 + p2))
    (e3 : Binary (q3 + p2*q1))
    (e4 : Binary (p1*q3 + p4))
    (e5 : Binary (q5 + p2*q3 + p4*q1))
    (e6 : Binary (p1*q5 + p6))
    (e7 : Binary (q7 + p2*q5 + p4*q3 + p6*q1))
    (e8 : Binary (p1*q7 + p8))
    (e9 : Binary (p2*q7 + p4*q5 + p6*q3 + p8*q1))
    (e11 : Binary (q11 + p4*q7 + p6*q5 + p8*q3 + q1))
    (e12 : Binary (q12 + p1*q11))
    (e13 : Binary (q13 + p1*q12 + p2*q11 + p6*q7 + p8*q5 + q3)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e5 := one e5 (by positivity)
  have e6 := one e6 (by positivity)
  have e7 := one e7 (by positivity)
  have e8 := one e8 (by positivity)
  have e9 := one e9 (by positivity)
  have e11 := one e11 (by positivity)
  have e13 := one e13 (by positivity)
  rcases e12 with hzero | e12
  · have zq11 : q11 = 0 := by
      by_contra h
      have pos : 0 < q11 := lt_of_le_of_ne hq11 (Ne.symm h)
      have bad : 0 < q12 + p1*q11 := by positivity
      exact bad.ne' hzero
    have zq12 : q12 = 0 := by
      by_contra h
      have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
      have bad : 0 < q12 + p1*q11 := by positivity
      exact bad.ne' hzero
    simp only [zq11, zq12, add_zero, mul_zero, zero_add] at e11 e13
    have contradiction : 0 < q1^2*q7 + 2*p4*q1*q7 + p6*q1*q5 + p4*p1*q1*q5 + p4*p2*q5 + 2*p1*q1^2*q3 + p1*q1^3 +
        p1^2*q1^2 + p2*p1*q1^2 := by positivity
    apply contradiction.ne'
    linear_combination
      (2*q7 + q5 + q1*q7 + p1*q1^2) * e1 +
      (- q7 + q1 - p2*q7 + q1*q3 + p2*q1) * e2 +
      (- p2 - p8 + p1*q7) * e3 +
      (- q7 + q1*q7 + q1^2) * e4 +
      (1 - q1 - p6) * e5 +
      (- 1 + p4*q1) * e6 +
      (- 1 - q1*q3) * e8 +
      (p2) * e9 +
      (1 + q1) * e11
  · have contradiction : 0 < q1*q11 + q11 + q1^2*q7 + 2*p4*q1*q7 + p6*q1*q5 + p4*p1*q1*q5 + p4*p2*q5 + 2*p1*q1^2*q3 + p1*q1^3 + p1^2*q1^2 + p2*p1*q1^2 := by positivity
    apply contradiction.ne'
    linear_combination
      (2*q7 + q5 + q1*q7 + p1*q1^2) * e1 +
      (- q7 + q1 - p2*q7 + q1*q3 + p2*q1) * e2 +
      (- p2 - p8 + p1*q7) * e3 +
      (- q7 + q1*q7 + q1^2) * e4 +
      (1 - q1 - p6) * e5 +
      (- 1 + p4*q1) * e6 +
      (- 1 - q1*q3) * e8 +
      (p2) * e9 +
      (1 + q1) * e11

set_option maxHeartbeats 40000000 in
private lemma pattern14 (p1 p2 p5 p6 p8 q1 q3 q6 q7 q11 q12 q13 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp5 : 0 < p5) (hp6 : 0 < p6) (hp8 : 0 < p8)
    (hq1 : 0 < q1) (hq3 : 0 < q3) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq11 : 0 ≤ q11)
    (hq12 : 0 ≤ q12) (hq13 : 0 ≤ q13)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (p1*q1 + p2))
    (e3 : Binary (q3 + p2*q1))
    (e4 : Binary (p1*q3))
    (e5 : Binary (p2*q3 + p5))
    (e6 : Binary (q6 + p5*q1 + p6))
    (e7 : Binary (q7 + p1*q6 + p6*q1))
    (e8 : Binary (p1*q7 + p2*q6 + p5*q3 + p8))
    (e9 : Binary (p2*q7 + p6*q3 + p8*q1))
    (e11 : Binary (q11 + p5*q6 + p8*q3 + q1))
    (e12 : Binary (q12 + p1*q11 + p5*q7 + p6*q6))
    (e13 : Binary (q13 + p1*q12 + p2*q11 + p6*q7 + q3)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e5 := one e5 (by positivity)
  have e6 := one e6 (by positivity)
  have e7 := one e7 (by positivity)
  have e8 := one e8 (by positivity)
  have e9 := one e9 (by positivity)
  have e11 := one e11 (by positivity)
  have e13 := one e13 (by positivity)
  rcases e12 with hzero | e12
  · have zq6 : q6 = 0 := by
      by_contra h
      have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
      have bad : 0 < q12 + p1*q11 + p5*q7 + p6*q6 := by positivity
      exact bad.ne' hzero
    have zq7 : q7 = 0 := by
      by_contra h
      have pos : 0 < q7 := lt_of_le_of_ne hq7 (Ne.symm h)
      have bad : 0 < q12 + p1*q11 + p5*q7 + p6*q6 := by positivity
      exact bad.ne' hzero
    have zq11 : q11 = 0 := by
      by_contra h
      have pos : 0 < q11 := lt_of_le_of_ne hq11 (Ne.symm h)
      have bad : 0 < q12 + p1*q11 + p5*q7 + p6*q6 := by positivity
      exact bad.ne' hzero
    have zq12 : q12 = 0 := by
      by_contra h
      have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
      have bad : 0 < q12 + p1*q11 + p5*q7 + p6*q6 := by positivity
      exact bad.ne' hzero
    simp only [zq6, zq7, zq11, zq12, add_zero, mul_zero, zero_add] at e6 e7 e8 e9 e11 e13
    have contradiction : 0 < q1*q3 + p2*q1 := by positivity
    apply contradiction.ne'
    linear_combination
      (q3) * e1 +
      (1) * e3 +
      (- 1) * e4
  · have contradiction : 0 < q1*q3 + p2*q1 := by positivity
    apply contradiction.ne'
    linear_combination
      (q3) * e1 +
      (1) * e3 +
      (- 1) * e4

set_option maxHeartbeats 40000000 in
private lemma pattern15 (p1 p2 p4 p5 p6 p8 q1 q3 q7 q11 q12 q13 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp4 : 0 < p4) (hp5 : 0 < p5) (hp6 : 0 < p6)
    (hp8 : 0 < p8) (hq1 : 0 < q1) (hq3 : 0 < q3) (hq7 : 0 ≤ q7) (hq11 : 0 ≤ q11)
    (hq12 : 0 ≤ q12) (hq13 : 0 ≤ q13)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (p1*q1 + p2))
    (e3 : Binary (q3 + p2*q1))
    (e4 : Binary (p1*q3 + p4))
    (e5 : Binary (p2*q3 + p4*q1 + p5))
    (e6 : Binary (p5*q1 + p6))
    (e7 : Binary (q7 + p4*q3 + p6*q1))
    (e8 : Binary (p1*q7 + p5*q3 + p8))
    (e9 : Binary (p2*q7 + p6*q3 + p8*q1))
    (e11 : Binary (q11 + p4*q7 + p8*q3 + q1))
    (e12 : Binary (q12 + p1*q11 + p5*q7))
    (e13 : Binary (q13 + p1*q12 + p2*q11 + p6*q7 + q3)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e5 := one e5 (by positivity)
  have e6 := one e6 (by positivity)
  have e7 := one e7 (by positivity)
  have e8 := one e8 (by positivity)
  have e9 := one e9 (by positivity)
  have e11 := one e11 (by positivity)
  have e13 := one e13 (by positivity)
  rcases e12 with hzero | e12
  · have zq7 : q7 = 0 := by
      by_contra h
      have pos : 0 < q7 := lt_of_le_of_ne hq7 (Ne.symm h)
      have bad : 0 < q12 + p1*q11 + p5*q7 := by positivity
      exact bad.ne' hzero
    have zq11 : q11 = 0 := by
      by_contra h
      have pos : 0 < q11 := lt_of_le_of_ne hq11 (Ne.symm h)
      have bad : 0 < q12 + p1*q11 + p5*q7 := by positivity
      exact bad.ne' hzero
    have zq12 : q12 = 0 := by
      by_contra h
      have pos : 0 < q12 := lt_of_le_of_ne hq12 (Ne.symm h)
      have bad : 0 < q12 + p1*q11 + p5*q7 := by positivity
      exact bad.ne' hzero
    simp only [zq7, zq11, zq12, add_zero, mul_zero, zero_add] at e7 e8 e9 e11 e13
    have contradiction : 0 < p5^2*p1 + p5*p1*q3^2 + p5*p2*p1*q3 + 2*p5*q1^3 + p5*p4*p1*q1 + p5^2*q1^2 := by positivity
    apply contradiction.ne'
    linear_combination
      (p5) * e1 +
      (- q3^2) * e2 +
      (q1*q3 + p5*q3) * e4 +
      (q3 + p5*p1) * e5 +
      (q3^2 + 2*q1^2 + p5*q1) * e6 +
      (- 2*q1 - p5) * e7 +
      (- q1*q3) * e8 +
      (- q3) * e9 +
      (2*q1) * e11
  · have contradiction : 0 < 5676*p1*q11 + 1221*q11 + 2298*q1^3*q3 + 2204*p5*p1*q1^2 + 1006*p8*p1*q1^2 + 3855*p5*p2*q1^2 + 7582*p5*p4*q1^2 + 807*p5^2*q1^2 + 3824*p5^2*p1*q1 + 491*p5^2*p1^2 := by positivity
    apply contradiction.ne'
    linear_combination
      (- 3840 + 5461*q11 + 5253*q7 + 4885*q3 + 3163*q1 + 1274*p2 - 1077*p4 + 479*p5 - 891*p6 - 430*p8 + 5461*p2*q7 +
          2298*q1*q3 - 4758*p4*q3 - 289*p4*q1 - 365*p5*p2 + 347*p5*p4 + 798*p5^2 + 2298*q1^2*q3 - 2387*p5*p2*q3 +
          4837*p6*p2*q3 - 208*p6*p4*q1 + 807*p5^2*q1 + 491*p5^2*p1) * e1 +
      (- 1524 - 4851*q3 + 2421*p2 - 1666*p4 + 2544*p5 - 2988*p6 + 3185*p8 - 5461*q3*q7 - 7185*p2*q7 - 2379*q3^2 +
          1077*p4*q3 + 3774*p6*q3 + 1356*p5*q1 + 365*p4*p2 + 215*p8*p2 + 347*p4^2 + 307*p5*p4 + 2949*p6*p4 - 215*p5^2) * e2 +
      (3378 - 5461*q7 - 2587*q3 - 2421*p1 + 1333*p5 - 6682*p8 + 3681*p1*q7 - 5045*p6*q3 + 1701*p5*q1 - 730*p4*p1 -
          694*p6*p1 - 430*p8*p1 - 3001*p6*p2 + 3001*p4^2 + 423*p5*p4) * e3 +
      (- 2464 - 3681*q7 + 2553*q1 - 1955*p2 + 3348*p4 + 3879*p6 + 215*p8 + 5253*q1*q7 + 2379*q1*q3 - 2298*q1^2 -
          1077*p4*q1 - 4780*p6*q1 - 365*p2^2 - 347*p4*p2 + 2694*p5*p2 - 2311*p6*p2) * e4 +
      (4731 + 208*q7 + 2379*q3 + 2587*q1 + 1955*p1 + 1077*p4 + 583*p5 + 9*p5*q1 + 208*p6*q1 + 365*p2*p1 - 347*p4*p1 -
          307*p5*p1 - 2741*p6*p1 - 3001*p4*p2 + 215*p5*p2) * e5 +
      (- 1701*q3 - 2544*p1 - 2324*p2 - 930*p4 - 208*q3^2 - 120*p2*q3 + 848*p1*q1 + 2154*p2*q1 + 7573*p4*q1 +
          2741*p5*p1 - 638*p4*p2) * e6 +
      (- 3681 + 2140*p1 - 2154*p2 - 3001*p4 - 208*p5 + 694*p2*p1 + 3001*p2^2) * e7 +
      (- 3712 - 2970*p2 - 215*p4 + 208*q1*q3 + 2498*p2*q1 - 215*p2^2) * e8 +
      (430 + 5253*q3 - 3185*p1 + 4184*p2 + 1006*p1*q1 + 215*p2*p1) * e9 +
      (6682 - 5461*q1 + 215*p1) * e11

set_option maxHeartbeats 18000000 in
private lemma exclude (p1 p2 p4 p5 p6 p7 p8 p9 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 : ℝ)
    (hp1 : 0 < p1) (lt : p1 < 1) (hp2 : 0 < p2) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5)
    (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7) (hp8 : 0 ≤ p8) (hp9 : 0 ≤ p9) (hq1 : 0 ≤ q1)
    (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6)
    (hq7 : 0 ≤ q7) (hq8 : 0 ≤ q8) (hq9 : 0 ≤ q9) (hq10 : 0 ≤ q10) (hq11 : 0 ≤ q11)
    (hq12 : 0 ≤ q12) (hq13 : 0 ≤ q13) (hq14 : 0 ≤ q14)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (q2 + p1*q1 + p2))
    (e3 : Binary (q3 + p1*q2 + p2*q1))
    (e4 : Binary (q4 + p1*q3 + p2*q2 + p4))
    (e5 : Binary (q5 + p1*q4 + p2*q3 + p4*q1 + p5))
    (e6 : Binary (q6 + p1*q5 + p2*q4 + p4*q2 + p5*q1 + p6))
    (e7 : Binary (q7 + p1*q6 + p2*q5 + p4*q3 + p5*q2 + p6*q1 + p7))
    (e8 : Binary (q8 + p1*q7 + p2*q6 + p4*q4 + p5*q3 + p6*q2 + p7*q1 + p8))
    (e9 : Binary (q9 + p1*q8 + p2*q7 + p4*q5 + p5*q4 + p6*q3 + p7*q2 + p8*q1 + p9))
    (e10 : Binary (q10 + p1*q9 + p2*q8 + p4*q6 + p5*q5 + p6*q4 + p7*q3 + p8*q2 + p9*q1 + 1))
    (e11 : Binary (q11 + p1*q10 + p2*q9 + p4*q7 + p5*q6 + p6*q5 + p7*q4 + p8*q3 + p9*q2 + q1))
    (e12 : Binary (q12 + p1*q11 + p2*q10 + p4*q8 + p5*q7 + p6*q6 + p7*q5 + p8*q4 + p9*q3 + q2))
    (e13 : Binary (q13 + p1*q12 + p2*q11 + p4*q9 + p5*q8 + p6*q7 + p7*q6 + p8*q5 + p9*q4 + q3))
    (e14 : Binary (q14 + p1*q13 + p2*q12 + p4*q10 + p5*q9 + p6*q8 + p7*q7 + p8*q6 + p9*q5 + q4)) : False := by
  have a1 := one e1 (by positivity)
  have hq1 : 0 < q1 := by linarith only [a1, lt]
  have lt1 : q1 < 1 := by linarith only [a1, hp1]
  have a2 := one e2 (by positivity)
  have a3 := one e3 (by positivity)
  have hq3 : 0 < q3 := by
    nlinarith only [a2, a3, mul_pos hp1 hq1, mul_le_mul_of_nonneg_right lt.le hq2,
      mul_le_mul_of_nonneg_left lt1.le hp2.le]
  have top := one e10 (by positivity)
  have nz1 : 0 ≤ p1*q9 := by positivity
  have nz2 : 0 ≤ p2*q8 := by positivity
  have nz4 : 0 ≤ p4*q6 := by positivity
  have nz5 : 0 ≤ p5*q5 := by positivity
  have nz6 : 0 ≤ p6*q4 := by positivity
  have nz7 : 0 ≤ p7*q3 := by positivity
  have nz8 : 0 ≤ p8*q2 := by positivity
  have nz9 : 0 ≤ p9*q1 := by positivity
  have z0 : q10 = 0 := by
    linarith only [top, hq10, nz1, nz2, nz4, nz5, nz6, nz7, nz8, nz9]
  have z1 : p1*q9 = 0 := by
    linarith only [top, hq10, nz1, nz2, nz4, nz5, nz6, nz7, nz8, nz9]
  have z2 : p2*q8 = 0 := by
    linarith only [top, hq10, nz1, nz2, nz4, nz5, nz6, nz7, nz8, nz9]
  have z4 : p4*q6 = 0 := by
    linarith only [top, hq10, nz1, nz2, nz4, nz5, nz6, nz7, nz8, nz9]
  have z5 : p5*q5 = 0 := by
    linarith only [top, hq10, nz1, nz2, nz4, nz5, nz6, nz7, nz8, nz9]
  have z6 : p6*q4 = 0 := by
    linarith only [top, hq10, nz1, nz2, nz4, nz5, nz6, nz7, nz8, nz9]
  have z7 : p7*q3 = 0 := by
    linarith only [top, hq10, nz1, nz2, nz4, nz5, nz6, nz7, nz8, nz9]
  have z8 : p8*q2 = 0 := by
    linarith only [top, hq10, nz1, nz2, nz4, nz5, nz6, nz7, nz8, nz9]
  have z9 : p9*q1 = 0 := by
    linarith only [top, hq10, nz1, nz2, nz4, nz5, nz6, nz7, nz8, nz9]
  have zq10 := z0
  have zq9 := (mul_eq_zero.mp z1).resolve_left hp1.ne'
  have zq8 := (mul_eq_zero.mp z2).resolve_left hp2.ne'
  have zp7 := (mul_eq_zero.mp z7).resolve_right hq3.ne'
  have zp9 := (mul_eq_zero.mp z9).resolve_right hq1.ne'
  simp only [zp7, zp9, zq8, zq9, zq10, add_zero, mul_zero, zero_add, zero_mul] at e7 e8 e9 e11 e12 e13 e14
  rcases eq_or_lt_of_le hp4 with h4 | hp4 <;>
  rcases eq_or_lt_of_le hp5 with h5 | hp5 <;>
  rcases eq_or_lt_of_le hp6 with h6 | hp6 <;>
  rcases eq_or_lt_of_le hp8 with h8 | hp8
  · have zp4 := h4.symm
    have zp5 := h5.symm
    have zp6 := h6.symm
    have zp8 := h8.symm
    simp only [zp4, zp5, zp6, zp8, add_zero, zero_mul] at e4 e5 e6 e7 e8 e9 e11 e12 e13 e14
    exact pattern0 p1 p2 q1 q2 q3 q4 q5 q6 q7 q11 q12 q13 hp1 hp2 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq11 hq12 hq13 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13
  · have zp4 := h4.symm
    have zp5 := h5.symm
    have zp6 := h6.symm
    have zq2 := (mul_eq_zero.mp z8).resolve_left hp8.ne'
    simp only [zp4, zp5, zp6, zq2, add_zero, mul_zero, zero_add, zero_mul] at e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13
    exact pattern8 p1 p2 p8 q1 q3 q4 q5 q6 q7 q11 q12 q13 hp1 hp2 hp8 hq1 hq3 hq4 hq5 hq6 hq7 hq11 hq12 hq13 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13
  · have zp4 := h4.symm
    have zp5 := h5.symm
    have zq4 := (mul_eq_zero.mp z6).resolve_left hp6.ne'
    have zp8 := h8.symm
    simp only [zp4, zp5, zp8, zq4, add_zero, mul_zero, zero_add, zero_mul] at e4 e5 e6 e7 e8 e9 e11 e12 e13 e14
    exact pattern4 p1 p2 p6 q1 q2 q3 q5 q6 q7 q11 q12 q13 hp1 hp2 hp6 hq1 hq2 hq3 hq5 hq6 hq7 hq11 hq12 hq13 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13
  · have zp4 := h4.symm
    have zp5 := h5.symm
    have zq4 := (mul_eq_zero.mp z6).resolve_left hp6.ne'
    have zq2 := (mul_eq_zero.mp z8).resolve_left hp8.ne'
    simp only [zp4, zp5, zq2, zq4, add_zero, mul_zero, zero_add, zero_mul] at e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e14
    exact pattern12 p1 p2 p6 p8 q1 q3 q5 q6 q7 q11 q12 q13 hp1 hp2 hp6 hp8 hq1 hq3 hq5 hq6 hq7 hq11 hq12 hq13 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13
  · have zp4 := h4.symm
    have zq5 := (mul_eq_zero.mp z5).resolve_left hp5.ne'
    have zp6 := h6.symm
    have zp8 := h8.symm
    simp only [zp4, zp6, zp8, zq5, add_zero, mul_zero, zero_add, zero_mul] at e4 e5 e6 e7 e8 e9 e11 e12 e13 e14
    exact pattern2 p1 p2 p5 q1 q2 q3 q4 q6 q7 q11 q12 q13 hp1 hp2 hp5 hq1 hq2 hq3 hq4 hq6 hq7 hq11 hq12 hq13 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13
  · have zp4 := h4.symm
    have zq5 := (mul_eq_zero.mp z5).resolve_left hp5.ne'
    have zp6 := h6.symm
    have zq2 := (mul_eq_zero.mp z8).resolve_left hp8.ne'
    simp only [zp4, zp6, zq2, zq5, add_zero, mul_zero, zero_add, zero_mul] at e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13
    exact pattern10 p1 p2 p5 p8 q1 q3 q4 q6 q7 q11 q12 q13 q14 hp1 hp2 hp5 hp8 hq1 hq3 hq4 hq6 hq7 hq11 hq12 hq13 hq14 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13 e14
  · have zp4 := h4.symm
    have zq5 := (mul_eq_zero.mp z5).resolve_left hp5.ne'
    have zq4 := (mul_eq_zero.mp z6).resolve_left hp6.ne'
    have zp8 := h8.symm
    simp only [zp4, zp8, zq4, zq5, add_zero, mul_zero, zero_add, zero_mul] at e4 e5 e6 e7 e8 e9 e11 e12 e13 e14
    exact pattern6 p1 p2 p5 p6 q1 q2 q3 q6 q7 q11 q12 q13 hp1 hp2 hp5 hp6 hq1 hq2 hq3 hq6 hq7 hq11 hq12 hq13 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13
  · have zp4 := h4.symm
    have zq5 := (mul_eq_zero.mp z5).resolve_left hp5.ne'
    have zq4 := (mul_eq_zero.mp z6).resolve_left hp6.ne'
    have zq2 := (mul_eq_zero.mp z8).resolve_left hp8.ne'
    simp only [zp4, zq2, zq4, zq5, add_zero, mul_zero, zero_add, zero_mul] at e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13 e14
    exact pattern14 p1 p2 p5 p6 p8 q1 q3 q6 q7 q11 q12 q13 hp1 hp2 hp5 hp6 hp8 hq1 hq3 hq6 hq7 hq11 hq12 hq13 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13
  · have zq6 := (mul_eq_zero.mp z4).resolve_left hp4.ne'
    have zp5 := h5.symm
    have zp6 := h6.symm
    have zp8 := h8.symm
    simp only [zp5, zp6, zp8, zq6, add_zero, mul_zero, zero_add, zero_mul] at e5 e6 e7 e8 e9 e11 e12 e13 e14
    exact pattern1 p1 p2 p4 q1 q2 q3 q4 q5 q7 q11 q12 q13 hp1 hp2 hp4 hq1 hq2 hq3 hq4 hq5 hq7 hq11 hq12 hq13 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13
  · have zq6 := (mul_eq_zero.mp z4).resolve_left hp4.ne'
    have zp5 := h5.symm
    have zp6 := h6.symm
    have zq2 := (mul_eq_zero.mp z8).resolve_left hp8.ne'
    simp only [zp5, zp6, zq2, zq6, add_zero, mul_zero, zero_add, zero_mul] at e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13 e14
    exact pattern9 p1 p2 p4 p8 q1 q3 q4 q5 q7 q11 q12 q13 hp1 hp2 hp4 hp8 hq1 hq3 hq4 hq5 hq7 hq11 hq12 hq13 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13
  · have zq6 := (mul_eq_zero.mp z4).resolve_left hp4.ne'
    have zp5 := h5.symm
    have zq4 := (mul_eq_zero.mp z6).resolve_left hp6.ne'
    have zp8 := h8.symm
    simp only [zp5, zp8, zq4, zq6, add_zero, mul_zero, zero_add, zero_mul] at e4 e5 e6 e7 e8 e9 e11 e12 e13 e14
    exact pattern5 p1 p2 p4 p6 q1 q2 q3 q5 q7 q11 q12 q13 hp1 hp2 hp4 hp6 hq1 hq2 hq3 hq5 hq7 hq11 hq12 hq13 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13
  · have zq6 := (mul_eq_zero.mp z4).resolve_left hp4.ne'
    have zp5 := h5.symm
    have zq4 := (mul_eq_zero.mp z6).resolve_left hp6.ne'
    have zq2 := (mul_eq_zero.mp z8).resolve_left hp8.ne'
    simp only [zp5, zq2, zq4, zq6, add_zero, mul_zero, zero_add, zero_mul] at e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e14
    exact pattern13 p1 p2 p4 p6 p8 q1 q3 q5 q7 q11 q12 q13 hp1 hp2 hp4 hp6 hp8 hq1 hq3 hq5 hq7 hq11 hq12 hq13 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13
  · have zq6 := (mul_eq_zero.mp z4).resolve_left hp4.ne'
    have zq5 := (mul_eq_zero.mp z5).resolve_left hp5.ne'
    have zp6 := h6.symm
    have zp8 := h8.symm
    simp only [zp6, zp8, zq5, zq6, add_zero, mul_zero, zero_add, zero_mul] at e5 e6 e7 e8 e9 e11 e12 e13 e14
    exact pattern3 p1 p2 p4 p5 q1 q2 q3 q4 q7 q11 q12 q13 hp1 hp2 hp4 hp5 hq1 hq2 hq3 hq4 hq7 hq11 hq12 hq13 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13
  · have zq6 := (mul_eq_zero.mp z4).resolve_left hp4.ne'
    have zq5 := (mul_eq_zero.mp z5).resolve_left hp5.ne'
    have zp6 := h6.symm
    have zq2 := (mul_eq_zero.mp z8).resolve_left hp8.ne'
    simp only [zp6, zq2, zq5, zq6, add_zero, mul_zero, zero_add, zero_mul] at e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13 e14
    exact pattern11 p1 p2 p4 p5 p8 q1 q3 q4 q7 q11 q12 q13 hp1 hp2 hp4 hp5 hp8 hq1 hq3 hq4 hq7 hq11 hq12 hq13 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13
  · have zq6 := (mul_eq_zero.mp z4).resolve_left hp4.ne'
    have zq5 := (mul_eq_zero.mp z5).resolve_left hp5.ne'
    have zq4 := (mul_eq_zero.mp z6).resolve_left hp6.ne'
    have zp8 := h8.symm
    simp only [zp8, zq4, zq5, zq6, add_zero, mul_zero, zero_add, zero_mul] at e4 e5 e6 e7 e8 e9 e11 e12 e13 e14
    exact pattern7 p1 p2 p4 p5 p6 q1 q2 q3 q7 q11 q12 q13 hp1 hp2 hp4 hp5 hp6 hq1 hq2 hq3 hq7 hq11 hq12 hq13 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13
  · have zq6 := (mul_eq_zero.mp z4).resolve_left hp4.ne'
    have zq5 := (mul_eq_zero.mp z5).resolve_left hp5.ne'
    have zq4 := (mul_eq_zero.mp z6).resolve_left hp6.ne'
    have zq2 := (mul_eq_zero.mp z8).resolve_left hp8.ne'
    simp only [zq2, zq4, zq5, zq6, add_zero, mul_zero, zero_add] at e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13 e14
    exact pattern15 p1 p2 p4 p5 p6 p8 q1 q3 q7 q11 q12 q13 hp1 hp2 hp4 hp5 hp6 hp8 hq1 hq3 hq7 hq11 hq12 hq13 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13

end Supp

open Polynomial

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro P Q _ pm _ pn qn p0 q0 deg h hx hy p2 p3
  have p10 : P.coeff 10 = 1 := deg ▸ pm.coeff_natDegree
  have p11 : P.coeff 11 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have p12 : P.coeff 12 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have p13 : P.coeff 13 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have p14 : P.coeff 14 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  refine Supp.exclude
    (P.coeff 1) (P.coeff 2) (P.coeff 4) (P.coeff 5) (P.coeff 6) (P.coeff 7)
    (P.coeff 8) (P.coeff 9) (Q.coeff 1) (Q.coeff 2) (Q.coeff 3) (Q.coeff 4)
    (Q.coeff 5) (Q.coeff 6) (Q.coeff 7) (Q.coeff 8) (Q.coeff 9) (Q.coeff 10)
    (Q.coeff 11) (Q.coeff 12) (Q.coeff 13) (Q.coeff 14)
    hx hy p2
    (pn 4) (pn 5) (pn 6) (pn 7) (pn 8) (pn 9)
    (qn 1) (qn 2) (qn 3) (qn 4) (qn 5) (qn 6)
    (qn 7) (qn 8) (qn 9) (qn 10) (qn 11) (qn 12)
    (qn 13) (qn 14)
    ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_
  · simpa [Supp.Binary, coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0, p3,
      add_assoc, add_left_comm, add_comm] using h 1
  · simpa [Supp.Binary, coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0, p3,
      add_assoc, add_left_comm, add_comm] using h 2
  · simpa [Supp.Binary, coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0, p3,
      add_assoc, add_left_comm, add_comm] using h 3
  · simpa [Supp.Binary, coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0, p3,
      add_assoc, add_left_comm, add_comm] using h 4
  · simpa [Supp.Binary, coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0, p3,
      add_assoc, add_left_comm, add_comm] using h 5
  · simpa [Supp.Binary, coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0, p3,
      add_assoc, add_left_comm, add_comm] using h 6
  · simpa [Supp.Binary, coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0, p3,
      add_assoc, add_left_comm, add_comm] using h 7
  · simpa [Supp.Binary, coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0, p3,
      add_assoc, add_left_comm, add_comm] using h 8
  · simpa [Supp.Binary, coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0, p3,
      add_assoc, add_left_comm, add_comm] using h 9
  · simpa [Supp.Binary, coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0, p3,
      p10, add_assoc, add_left_comm, add_comm] using h 10
  · simpa [Supp.Binary, coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0, p3,
      p10, p11, add_assoc, add_left_comm, add_comm] using h 11
  · simpa [Supp.Binary, coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0, p3,
      p10, p11, p12, add_assoc, add_left_comm, add_comm] using h 12
  · simpa [Supp.Binary, coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0, p3,
      p10, p11, p12, p13, add_assoc, add_left_comm, add_comm] using h 13
  · simpa [Supp.Binary, coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0, p3,
      p10, p11, p12, p13, p14, add_assoc, add_left_comm, add_comm] using h 14