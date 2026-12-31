import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
# Degree ten with positive quadratic and cubic coefficients

Write pi and qi for the coefficients. The coefficient of degree one
forces q1 to be positive. At degree ten the leading term accounts
for the entire coefficient, so p9 and q7, q8, q9, q10 vanish.
Split according to which of p4 through p8 are positive. Most patterns
need coefficients only through degree eleven. When p7 alone is
positive among those five, we use coefficients through degree sixteen.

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

set_option maxHeartbeats 60000000 in
private lemma pattern0 (p1 p2 p3 q1 q2 q3 q4 q5 q6 q11 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hq1 : 0 < q1) (hq2 : 0 ≤ q2)
    (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq11 : 0 ≤ q11)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (q2 + p1*q1 + p2))
    (e3 : Binary (q3 + p1*q2 + p2*q1 + p3))
    (e4 : Binary (q4 + p1*q3 + p2*q2 + p3*q1))
    (e5 : Binary (q5 + p1*q4 + p2*q3 + p3*q2))
    (e6 : Binary (q6 + p1*q5 + p2*q4 + p3*q3))
    (e7 : Binary (p1*q6 + p2*q5 + p3*q4))
    (e8 : Binary (p2*q6 + p3*q5))
    (e9 : Binary (p3*q6))
    (e11 : Binary (q11 + q1)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e11 := one e11 (by positivity)
  rcases e5 with hzero | e5
  · have zq2 : q2 = 0 := by
      by_contra h
      have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
      have bad : 0 < q5 + p1*q4 + p2*q3 + p3*q2 := by positivity
      exact bad.ne' hzero
    have zq3 : q3 = 0 := by
      by_contra h
      have pos : 0 < q3 := lt_of_le_of_ne hq3 (Ne.symm h)
      have bad : 0 < q5 + p1*q4 + p2*q3 + p3*q2 := by positivity
      exact bad.ne' hzero
    have zq4 : q4 = 0 := by
      by_contra h
      have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
      have bad : 0 < q5 + p1*q4 + p2*q3 + p3*q2 := by positivity
      exact bad.ne' hzero
    have zq5 : q5 = 0 := by
      by_contra h
      have pos : 0 < q5 := lt_of_le_of_ne hq5 (Ne.symm h)
      have bad : 0 < q5 + p1*q4 + p2*q3 + p3*q2 := by positivity
      exact bad.ne' hzero
    simp only [zq2, zq3, zq4, zq5, add_zero, mul_zero, zero_add] at e2 e3 e4 e6 e7 e8
    rcases e6 with hzero | e6
    · have zq6 : q6 = 0 := by
        by_contra h
        have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
        have bad : 0 < q6 := by positivity
        exact bad.ne' hzero
      simp only [zq6, mul_zero] at e7 e8 e9
      have contradiction : 0 < p2*q1 + p3*p1 := by positivity
      apply contradiction.ne'
      linear_combination
        (p3) * e1 +
        (1) * e3 +
        (- 1) * e4
    · rcases e7 with hzero | e7
      · have zq6 : q6 = 0 := by
          by_contra h
          have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
          have bad : 0 < p1*q6 := by positivity
          exact bad.ne' hzero
        simp only [zq6, mul_zero] at e6 e8 e9
        norm_num at e6
      · rcases e8 with hzero | e8
        · have zq6 : q6 = 0 := by
            by_contra h
            have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
            have bad : 0 < p2*q6 := by positivity
            exact bad.ne' hzero
          simp only [zq6, mul_zero] at e6 e7 e9
          norm_num at e6
        · rcases e9 with hzero | e9
          · have zq6 : q6 = 0 := by
              by_contra h
              have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
              have bad : 0 < p3*q6 := by positivity
              exact bad.ne' hzero
            simp only [zq6, mul_zero] at e6 e7 e8
            norm_num at e6
          · have contradiction : 0 < p2*q1 + p3*p1 := by positivity
            apply contradiction.ne'
            linear_combination
              (p3) * e1 +
              (1) * e3 +
              (- 1) * e4
  · rcases e6 with hzero | e6
    · have zq3 : q3 = 0 := by
        by_contra h
        have pos : 0 < q3 := lt_of_le_of_ne hq3 (Ne.symm h)
        have bad : 0 < q6 + p1*q5 + p2*q4 + p3*q3 := by positivity
        exact bad.ne' hzero
      have zq4 : q4 = 0 := by
        by_contra h
        have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
        have bad : 0 < q6 + p1*q5 + p2*q4 + p3*q3 := by positivity
        exact bad.ne' hzero
      have zq5 : q5 = 0 := by
        by_contra h
        have pos : 0 < q5 := lt_of_le_of_ne hq5 (Ne.symm h)
        have bad : 0 < q6 + p1*q5 + p2*q4 + p3*q3 := by positivity
        exact bad.ne' hzero
      have zq6 : q6 = 0 := by
        by_contra h
        have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
        have bad : 0 < q6 + p1*q5 + p2*q4 + p3*q3 := by positivity
        exact bad.ne' hzero
      simp only [zq3, zq4, zq5, zq6, add_zero, mul_zero, zero_add] at e3 e4 e5 e7 e8 e9
      have contradiction : 0 < p1*q2 + p2*q1 + p3*p1*q1 + p3*p2 := by positivity
      apply contradiction.ne'
      linear_combination
        (p3) * e2 +
        (1) * e3 +
        (- 1) * e5
    · rcases e7 with hzero | e7
      · have zq4 : q4 = 0 := by
          by_contra h
          have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
          have bad : 0 < p1*q6 + p2*q5 + p3*q4 := by positivity
          exact bad.ne' hzero
        have zq5 : q5 = 0 := by
          by_contra h
          have pos : 0 < q5 := lt_of_le_of_ne hq5 (Ne.symm h)
          have bad : 0 < p1*q6 + p2*q5 + p3*q4 := by positivity
          exact bad.ne' hzero
        have zq6 : q6 = 0 := by
          by_contra h
          have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
          have bad : 0 < p1*q6 + p2*q5 + p3*q4 := by positivity
          exact bad.ne' hzero
        simp only [zq4, zq5, zq6, add_zero, mul_zero, zero_add] at e4 e5 e6 e8 e9
        have contradiction : 0 < q3 + p1*q2 + p2*q1 + p3*p1*q2 + p3*p2*q1 + p3^2 := by positivity
        apply contradiction.ne'
        linear_combination
          (1 + p3) * e3 +
          (- 1) * e6
      · rcases e8 with hzero | e8
        · have zq5 : q5 = 0 := by
            by_contra h
            have pos : 0 < q5 := lt_of_le_of_ne hq5 (Ne.symm h)
            have bad : 0 < p2*q6 + p3*q5 := by positivity
            exact bad.ne' hzero
          have zq6 : q6 = 0 := by
            by_contra h
            have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
            have bad : 0 < p2*q6 + p3*q5 := by positivity
            exact bad.ne' hzero
          simp only [zq5, zq6, add_zero, mul_zero, zero_add] at e5 e6 e7 e9
          have contradiction : 0 < q3 + p1*q2 + p2*q1 + p3*p1*q3 + p3^2*q1 + p3*p2*q2 := by positivity
          apply contradiction.ne'
          linear_combination
            (1) * e3 +
            (p3) * e4 +
            (- 1) * e7
        · rcases e9 with hzero | e9
          · have zq6 : q6 = 0 := by
              by_contra h
              have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
              have bad : 0 < p3*q6 := by positivity
              exact bad.ne' hzero
            simp only [zq6, mul_zero, zero_add] at e6 e7 e8
            have contradiction : 0 < q3 + p1*q2 + p2*q1 + p3*p1*q4 + p3*p2*q3 + p3^2*q2 := by positivity
            apply contradiction.ne'
            linear_combination
              (1) * e3 +
              (p3) * e5 +
              (- 1) * e8
          · have contradiction : 0 < q3 + p1*q2 + p2*q1 + p3*p1*q5 + p3*p2*q4 + p3^2*q3 := by positivity
            apply contradiction.ne'
            linear_combination
              (1) * e3 +
              (p3) * e6 +
              (- 1) * e9

set_option maxHeartbeats 60000000 in
private lemma pattern1 (p1 p2 p3 p4 q1 q2 q3 q4 q5 q11 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp4 : 0 < p4) (hq1 : 0 < q1)
    (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq11 : 0 ≤ q11)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (q2 + p1*q1 + p2))
    (e3 : Binary (q3 + p1*q2 + p2*q1 + p3))
    (e4 : Binary (q4 + p1*q3 + p2*q2 + p3*q1 + p4))
    (e5 : Binary (q5 + p1*q4 + p2*q3 + p3*q2 + p4*q1))
    (e6 : Binary (p1*q5 + p2*q4 + p3*q3 + p4*q2))
    (e7 : Binary (p2*q5 + p3*q4 + p4*q3))
    (e8 : Binary (p3*q5 + p4*q4))
    (e9 : Binary (p4*q5))
    (e11 : Binary (q11 + q1)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e5 := one e5 (by positivity)
  have e11 := one e11 (by positivity)
  rcases e6 with hzero | e6
  · have zq2 : q2 = 0 := by
      by_contra h
      have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
      have bad : 0 < p1*q5 + p2*q4 + p3*q3 + p4*q2 := by positivity
      exact bad.ne' hzero
    have zq3 : q3 = 0 := by
      by_contra h
      have pos : 0 < q3 := lt_of_le_of_ne hq3 (Ne.symm h)
      have bad : 0 < p1*q5 + p2*q4 + p3*q3 + p4*q2 := by positivity
      exact bad.ne' hzero
    have zq4 : q4 = 0 := by
      by_contra h
      have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
      have bad : 0 < p1*q5 + p2*q4 + p3*q3 + p4*q2 := by positivity
      exact bad.ne' hzero
    have zq5 : q5 = 0 := by
      by_contra h
      have pos : 0 < q5 := lt_of_le_of_ne hq5 (Ne.symm h)
      have bad : 0 < p1*q5 + p2*q4 + p3*q3 + p4*q2 := by positivity
      exact bad.ne' hzero
    simp only [zq2, zq3, zq4, zq5, add_zero, mul_zero, zero_add] at e2 e3 e4 e5 e7 e8 e9
    have contradiction : 0 < p3*q1 + p4*p1 := by positivity
    apply contradiction.ne'
    linear_combination
      (p4) * e1 +
      (1) * e4 +
      (- 1) * e5
  · rcases e7 with hzero | e7
    · have zq3 : q3 = 0 := by
        by_contra h
        have pos : 0 < q3 := lt_of_le_of_ne hq3 (Ne.symm h)
        have bad : 0 < p2*q5 + p3*q4 + p4*q3 := by positivity
        exact bad.ne' hzero
      have zq4 : q4 = 0 := by
        by_contra h
        have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
        have bad : 0 < p2*q5 + p3*q4 + p4*q3 := by positivity
        exact bad.ne' hzero
      have zq5 : q5 = 0 := by
        by_contra h
        have pos : 0 < q5 := lt_of_le_of_ne hq5 (Ne.symm h)
        have bad : 0 < p2*q5 + p3*q4 + p4*q3 := by positivity
        exact bad.ne' hzero
      simp only [zq3, zq4, zq5, add_zero, mul_zero, zero_add] at e3 e4 e5 e6 e8 e9
      have contradiction : 0 < p3*q1 + p2*q2 + p4*p1*q1 + p4*p2 := by positivity
      apply contradiction.ne'
      linear_combination
        (p4) * e2 +
        (1) * e4 +
        (- 1) * e6
    · rcases e8 with hzero | e8
      · have zq4 : q4 = 0 := by
          by_contra h
          have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
          have bad : 0 < p3*q5 + p4*q4 := by positivity
          exact bad.ne' hzero
        have zq5 : q5 = 0 := by
          by_contra h
          have pos : 0 < q5 := lt_of_le_of_ne hq5 (Ne.symm h)
          have bad : 0 < p3*q5 + p4*q4 := by positivity
          exact bad.ne' hzero
        simp only [zq4, zq5, add_zero, mul_zero, zero_add] at e4 e5 e6 e7 e9
        have contradiction : 0 < p1*q3 + p3*q1 + p2*q2 + p4*p1*q2 + p4*p2*q1 + p4*p3 := by positivity
        apply contradiction.ne'
        linear_combination
          (p4) * e3 +
          (1) * e4 +
          (- 1) * e7
      · rcases e9 with hzero | e9
        · have zq5 : q5 = 0 := by
            by_contra h
            have pos : 0 < q5 := lt_of_le_of_ne hq5 (Ne.symm h)
            have bad : 0 < p4*q5 := by positivity
            exact bad.ne' hzero
          simp only [zq5, mul_zero, zero_add] at e5 e6 e7 e8
          have contradiction : 0 < q4 + p1*q3 + p3*q1 + p4*p1*q3 + p2*q2 + p4*p3*q1 + p4^2 + p4*p2*q2 := by positivity
          apply contradiction.ne'
          linear_combination
            (1 + p4) * e4 +
            (- 1) * e8
        · have contradiction : 0 < q4 + p1*q3 + p3*q1 + p4*p1*q4 + p2*q2 + p4^2*q1 + p4*p2*q3 + p4*p3*q2 := by positivity
          apply contradiction.ne'
          linear_combination
            (1) * e4 +
            (p4) * e5 +
            (- 1) * e9

set_option maxHeartbeats 60000000 in
private lemma pattern2 (p1 p2 p3 p5 q1 q2 q3 q4 q6 q11 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp5 : 0 < p5) (hq1 : 0 < q1)
    (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq6 : 0 ≤ q6) (hq11 : 0 ≤ q11)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (q2 + p1*q1 + p2))
    (e3 : Binary (q3 + p1*q2 + p2*q1 + p3))
    (e4 : Binary (q4 + p1*q3 + p2*q2 + p3*q1))
    (e5 : Binary (p1*q4 + p2*q3 + p3*q2 + p5))
    (e6 : Binary (q6 + p2*q4 + p3*q3 + p5*q1))
    (e7 : Binary (p1*q6 + p3*q4 + p5*q2))
    (e8 : Binary (p2*q6 + p5*q3))
    (e9 : Binary (p3*q6 + p5*q4))
    (e11 : Binary (q11 + p5*q6 + q1)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e5 := one e5 (by positivity)
  have e6 := one e6 (by positivity)
  have e11 := one e11 (by positivity)
  rcases e7 with hzero | e7
  · have zq2 : q2 = 0 := by
      by_contra h
      have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
      have bad : 0 < p1*q6 + p3*q4 + p5*q2 := by positivity
      exact bad.ne' hzero
    have zq4 : q4 = 0 := by
      by_contra h
      have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
      have bad : 0 < p1*q6 + p3*q4 + p5*q2 := by positivity
      exact bad.ne' hzero
    have zq6 : q6 = 0 := by
      by_contra h
      have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
      have bad : 0 < p1*q6 + p3*q4 + p5*q2 := by positivity
      exact bad.ne' hzero
    simp only [zq2, zq4, zq6, add_zero, mul_zero, zero_add] at e2 e3 e4 e5 e6 e8 e9 e11
    rcases e8 with hzero | e8
    · have zq3 : q3 = 0 := by
        by_contra h
        have pos : 0 < q3 := lt_of_le_of_ne hq3 (Ne.symm h)
        have bad : 0 < p5*q3 := by positivity
        exact bad.ne' hzero
      simp only [zq3, mul_zero, zero_add] at e3 e4 e5 e6
      have contradiction : 0 < p2*q1 + p3*p1 := by positivity
      apply contradiction.ne'
      linear_combination
        (p3) * e1 +
        (1) * e3 +
        (- 1) * e4
    · have contradiction : 0 < q1*q3 + p2*q1 + p3*p1 := by positivity
      apply contradiction.ne'
      linear_combination
        (q3 + p3) * e1 +
        (1) * e3 +
        (- 1) * e4
  · rcases e8 with hzero | e8
    · have zq3 : q3 = 0 := by
        by_contra h
        have pos : 0 < q3 := lt_of_le_of_ne hq3 (Ne.symm h)
        have bad : 0 < p2*q6 + p5*q3 := by positivity
        exact bad.ne' hzero
      have zq6 : q6 = 0 := by
        by_contra h
        have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
        have bad : 0 < p2*q6 + p5*q3 := by positivity
        exact bad.ne' hzero
      simp only [zq3, zq6, add_zero, mul_zero, zero_add] at e3 e4 e5 e6 e7 e9 e11
      rcases e9 with hzero | e9
      · have zq4 : q4 = 0 := by
          by_contra h
          have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
          have bad : 0 < p5*q4 := by positivity
          exact bad.ne' hzero
        simp only [zq4, mul_zero, zero_add] at e4 e5 e6 e7
        have contradiction : 0 < p5*p1 + p3*q2 := by positivity
        apply contradiction.ne'
        linear_combination
          (p5) * e1 +
          (1) * e5 +
          (- 1) * e6
      · have contradiction : 0 < p3*p1 + p1*q4^2 + p1^2*q2 + p2*q1*q2 + p3*q2 + p2*p1*q1 + p3*q1^2 + p5*p3*q1 + p5*p2*q2 + p3*q2*q4 := by positivity
        apply contradiction.ne'
        linear_combination
          (1 - q4) * e1 +
          (p1) * e3 +
          (q1 + p5) * e4 +
          (1 + q4) * e5 +
          (- 2) * e9
    · rcases e9 with hzero | e9
      · have zq4 : q4 = 0 := by
          by_contra h
          have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
          have bad : 0 < p3*q6 + p5*q4 := by positivity
          exact bad.ne' hzero
        have zq6 : q6 = 0 := by
          by_contra h
          have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
          have bad : 0 < p3*q6 + p5*q4 := by positivity
          exact bad.ne' hzero
        simp only [zq4, zq6, add_zero, mul_zero, zero_add] at e4 e5 e6 e7 e8 e11
        have contradiction : 0 < q1*q3 + p1*q1 + p3*p1 + p1*q1*q2 + p1^2*q2 + p2*q1^2 + 2*p2*p1*q1 + p2^2 +
            p2*q2*q3 + p3*q2^2 := by positivity
        apply contradiction.ne'
        linear_combination
          (1) * e1 +
          (1 + p2) * e2 +
          (q1 + p1) * e3 +
          (- 1) * e4 +
          (q2) * e5 +
          (- 1) * e7
      · have contradiction : 0 < q2*q6 + p1*q1*q6 + p1*q4^2 + p1*q3*q4 + p1*q2*q3 + p2*q1*q3 + p3*q3 + 2*p3*q1*q2 + p1*q1^2 + 3*p5*p3*q1 + p2*q3*q4 + p3*q2*q4 + 2*p2^2*q1*q4 + p3*p2*q4 + p2*q3^2 + p3*q2*q3 + 2*p3*p2*q1*q3 + p3^2*q3 + p2*q2^2 + 2*p5*p1*q1*q2 + 4*p5*p2*q1^2 := by positivity
        apply contradiction.ne'
        linear_combination
          (- q2) * e1 +
          (q6 - q4 + q1) * e2 +
          (1 + 2*p5*q1) * e3 +
          (q2) * e4 +
          (q4 + q3 + q1) * e5 +
          (1 + p3 + 2*p2*q1) * e6 +
          (- 1 - 2*q1) * e8 +
          (- 1) * e9

set_option maxHeartbeats 60000000 in
private lemma pattern3 (p1 p2 p3 p4 p5 q1 q2 q3 q4 q11 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp4 : 0 < p4) (hp5 : 0 < p5)
    (hq1 : 0 < q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq11 : 0 ≤ q11)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (q2 + p1*q1 + p2))
    (e3 : Binary (q3 + p1*q2 + p2*q1 + p3))
    (e4 : Binary (q4 + p1*q3 + p2*q2 + p3*q1 + p4))
    (e5 : Binary (p1*q4 + p2*q3 + p3*q2 + p4*q1 + p5))
    (e6 : Binary (p2*q4 + p3*q3 + p4*q2 + p5*q1))
    (e7 : Binary (p3*q4 + p4*q3 + p5*q2))
    (e8 : Binary (p4*q4 + p5*q3))
    (e9 : Binary (p5*q4))
    (e11 : Binary (q11 + q1)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e5 := one e5 (by positivity)
  have e6 := one e6 (by positivity)
  have e11 := one e11 (by positivity)
  rcases e7 with hzero | e7
  · have zq2 : q2 = 0 := by
      by_contra h
      have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
      have bad : 0 < p3*q4 + p4*q3 + p5*q2 := by positivity
      exact bad.ne' hzero
    have zq3 : q3 = 0 := by
      by_contra h
      have pos : 0 < q3 := lt_of_le_of_ne hq3 (Ne.symm h)
      have bad : 0 < p3*q4 + p4*q3 + p5*q2 := by positivity
      exact bad.ne' hzero
    have zq4 : q4 = 0 := by
      by_contra h
      have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
      have bad : 0 < p3*q4 + p4*q3 + p5*q2 := by positivity
      exact bad.ne' hzero
    simp only [zq2, zq3, zq4, add_zero, mul_zero, zero_add] at e2 e3 e4 e5 e6 e8 e9
    have contradiction : 0 < p4*q1 + p5*p1 := by positivity
    apply contradiction.ne'
    linear_combination
      (p5) * e1 +
      (1) * e5 +
      (- 1) * e6
  · rcases e8 with hzero | e8
    · have zq3 : q3 = 0 := by
        by_contra h
        have pos : 0 < q3 := lt_of_le_of_ne hq3 (Ne.symm h)
        have bad : 0 < p4*q4 + p5*q3 := by positivity
        exact bad.ne' hzero
      have zq4 : q4 = 0 := by
        by_contra h
        have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
        have bad : 0 < p4*q4 + p5*q3 := by positivity
        exact bad.ne' hzero
      simp only [zq3, zq4, add_zero, mul_zero, zero_add] at e3 e4 e5 e6 e7 e9
      have contradiction : 0 < p4*q1 + p3*q2 + p5*p1*q1 + p5*p2 := by positivity
      apply contradiction.ne'
      linear_combination
        (p5) * e2 +
        (1) * e5 +
        (- 1) * e7
    · rcases e9 with hzero | e9
      · have zq4 : q4 = 0 := by
          by_contra h
          have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
          have bad : 0 < p5*q4 := by positivity
          exact bad.ne' hzero
        simp only [zq4, mul_zero, zero_add] at e4 e5 e6 e7 e8
        have contradiction : 0 < p4*q1 + p2*q3 + p3*q2 + p5*p1*q2 + p5*p2*q1 + p5*p3 := by positivity
        apply contradiction.ne'
        linear_combination
          (p5) * e3 +
          (1) * e5 +
          (- 1) * e8
      · have contradiction : 0 < p1*q4 + p4*q1 + p2*q3 + p5*p1*q3 + p3*q2 + p5*p3*q1 + p5*p2*q2 + p5*p4 := by positivity
        apply contradiction.ne'
        linear_combination
          (p5) * e4 +
          (1) * e5 +
          (- 1) * e9

set_option maxHeartbeats 60000000 in
private lemma pattern4 (p1 p2 p3 p6 q1 q2 q3 q5 q6 q11 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp6 : 0 < p6) (hq1 : 0 < q1)
    (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq11 : 0 ≤ q11)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (q2 + p1*q1 + p2))
    (e3 : Binary (q3 + p1*q2 + p2*q1 + p3))
    (e4 : Binary (p1*q3 + p2*q2 + p3*q1))
    (e5 : Binary (q5 + p2*q3 + p3*q2))
    (e6 : Binary (q6 + p1*q5 + p3*q3 + p6))
    (e7 : Binary (p1*q6 + p2*q5 + p6*q1))
    (e8 : Binary (p2*q6 + p3*q5 + p6*q2))
    (e9 : Binary (p3*q6 + p6*q3))
    (e11 : Binary (q11 + p6*q5 + q1)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e6 := one e6 (by positivity)
  have e7 := one e7 (by positivity)
  have e11 := one e11 (by positivity)
  rcases e5 with hzero | e5
  · have zq2 : q2 = 0 := by
      by_contra h
      have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
      have bad : 0 < q5 + p2*q3 + p3*q2 := by positivity
      exact bad.ne' hzero
    have zq3 : q3 = 0 := by
      by_contra h
      have pos : 0 < q3 := lt_of_le_of_ne hq3 (Ne.symm h)
      have bad : 0 < q5 + p2*q3 + p3*q2 := by positivity
      exact bad.ne' hzero
    have zq5 : q5 = 0 := by
      by_contra h
      have pos : 0 < q5 := lt_of_le_of_ne hq5 (Ne.symm h)
      have bad : 0 < q5 + p2*q3 + p3*q2 := by positivity
      exact bad.ne' hzero
    simp only [zq2, zq3, zq5, add_zero, mul_zero, zero_add] at e2 e3 e4 e6 e7 e8 e9 e11
    rcases e8 with hzero | e8
    · have zq6 : q6 = 0 := by
        by_contra h
        have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
        have bad : 0 < p2*q6 := by positivity
        exact bad.ne' hzero
      simp only [zq6, mul_zero, zero_add] at e6 e7 e9
      have contradiction : 0 < p2*q1 + p3*p1 := by positivity
      apply contradiction.ne'
      linear_combination
        (p3) * e1 +
        (1) * e3 +
        (- 1) * e4
    · rcases e9 with hzero | e9
      · have zq6 : q6 = 0 := by
          by_contra h
          have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
          have bad : 0 < p3*q6 := by positivity
          exact bad.ne' hzero
        simp only [zq6, mul_zero, zero_add] at e6 e7 e8
        norm_num at e8
      · have contradiction : 0 < p1*q1 + p6*p2 := by positivity
        apply contradiction.ne'
        linear_combination
          (1) * e2 +
          (p2) * e6 +
          (- 1) * e8
  · rcases e8 with hzero | e8
    · have zq2 : q2 = 0 := by
        by_contra h
        have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
        have bad : 0 < p2*q6 + p3*q5 + p6*q2 := by positivity
        exact bad.ne' hzero
      have zq5 : q5 = 0 := by
        by_contra h
        have pos : 0 < q5 := lt_of_le_of_ne hq5 (Ne.symm h)
        have bad : 0 < p2*q6 + p3*q5 + p6*q2 := by positivity
        exact bad.ne' hzero
      have zq6 : q6 = 0 := by
        by_contra h
        have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
        have bad : 0 < p2*q6 + p3*q5 + p6*q2 := by positivity
        exact bad.ne' hzero
      simp only [zq2, zq5, zq6, add_zero, mul_zero, zero_add] at e2 e3 e4 e5 e6 e7 e9 e11
      rcases e9 with hzero | e9
      · have zq3 : q3 = 0 := by
          by_contra h
          have pos : 0 < q3 := lt_of_le_of_ne hq3 (Ne.symm h)
          have bad : 0 < p6*q3 := by positivity
          exact bad.ne' hzero
        simp only [zq3, mul_zero, zero_add] at e3 e4 e5 e6
        norm_num at e5
      · have contradiction : 0 < q1*q3 + p2*q1 + p3*p1 := by positivity
        apply contradiction.ne'
        linear_combination
          (q3 + p3) * e1 +
          (1) * e3 +
          (- 1) * e4
    · rcases e9 with hzero | e9
      · have zq3 : q3 = 0 := by
          by_contra h
          have pos : 0 < q3 := lt_of_le_of_ne hq3 (Ne.symm h)
          have bad : 0 < p3*q6 + p6*q3 := by positivity
          exact bad.ne' hzero
        have zq6 : q6 = 0 := by
          by_contra h
          have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
          have bad : 0 < p3*q6 + p6*q3 := by positivity
          exact bad.ne' hzero
        simp only [zq3, zq6, add_zero, mul_zero, zero_add] at e3 e4 e5 e6 e7 e8
        have contradiction : 0 < p1*q2^2 + p1*q1^2 + p1^2*q1 + p3*p1^2 + p2^2*q1 := by positivity
        apply contradiction.ne'
        linear_combination
          (p3 - p2*q2 + p1*q1 + p3*p1) * e1 +
          (1 - p3) * e2 +
          (q2 + p2) * e3 +
          (- 1) * e4
      · have contradiction : 0 < p1*q2 + p2*q1 + p1*q3*q5 + p3*p1*q5 + q3*q6 + p6*p3 + p3*q3^2 + p3^2*q3 := by positivity
        apply contradiction.ne'
        linear_combination
          (1) * e3 +
          (q3 + p3) * e6 +
          (- 1) * e9

set_option maxHeartbeats 60000000 in
private lemma pattern5 (p1 p2 p3 p4 p6 q1 q2 q3 q5 q11 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp4 : 0 < p4) (hp6 : 0 < p6)
    (hq1 : 0 < q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq5 : 0 ≤ q5) (hq11 : 0 ≤ q11)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (q2 + p1*q1 + p2))
    (e3 : Binary (q3 + p1*q2 + p2*q1 + p3))
    (e4 : Binary (p1*q3 + p2*q2 + p3*q1 + p4))
    (e5 : Binary (q5 + p2*q3 + p3*q2 + p4*q1))
    (e6 : Binary (p1*q5 + p3*q3 + p4*q2 + p6))
    (e7 : Binary (p2*q5 + p4*q3 + p6*q1))
    (e8 : Binary (p3*q5 + p6*q2))
    (e9 : Binary (p4*q5 + p6*q3))
    (e11 : Binary (q11 + p6*q5 + q1)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e5 := one e5 (by positivity)
  have e6 := one e6 (by positivity)
  have e7 := one e7 (by positivity)
  have e11 := one e11 (by positivity)
  rcases e8 with hzero | e8
  · have zq2 : q2 = 0 := by
      by_contra h
      have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
      have bad : 0 < p3*q5 + p6*q2 := by positivity
      exact bad.ne' hzero
    have zq5 : q5 = 0 := by
      by_contra h
      have pos : 0 < q5 := lt_of_le_of_ne hq5 (Ne.symm h)
      have bad : 0 < p3*q5 + p6*q2 := by positivity
      exact bad.ne' hzero
    simp only [zq2, zq5, add_zero, mul_zero, zero_add] at e2 e3 e4 e5 e6 e7 e9 e11
    rcases e9 with hzero | e9
    · have zq3 : q3 = 0 := by
        by_contra h
        have pos : 0 < q3 := lt_of_le_of_ne hq3 (Ne.symm h)
        have bad : 0 < p6*q3 := by positivity
        exact bad.ne' hzero
      simp only [zq3, mul_zero, zero_add] at e3 e4 e5 e6 e7
      have contradiction : 0 < p3*q1 + p4*p1 := by positivity
      apply contradiction.ne'
      linear_combination
        (p4) * e1 +
        (1) * e4 +
        (- 1) * e5
    · have contradiction : 0 < p2*q1 + p3 + p3*q3^2 := by positivity
      apply contradiction.ne'
      linear_combination
        (1) * e3 +
        (q3) * e6 +
        (- 1) * e9
  · rcases e9 with hzero | e9
    · have zq3 : q3 = 0 := by
        by_contra h
        have pos : 0 < q3 := lt_of_le_of_ne hq3 (Ne.symm h)
        have bad : 0 < p4*q5 + p6*q3 := by positivity
        exact bad.ne' hzero
      have zq5 : q5 = 0 := by
        by_contra h
        have pos : 0 < q5 := lt_of_le_of_ne hq5 (Ne.symm h)
        have bad : 0 < p4*q5 + p6*q3 := by positivity
        exact bad.ne' hzero
      simp only [zq3, zq5, add_zero, mul_zero, zero_add] at e3 e4 e5 e6 e7 e8 e11
      have contradiction : 0 < p6*p1 + p4*q2 := by positivity
      apply contradiction.ne'
      linear_combination
        (p6) * e1 +
        (1) * e6 +
        (- 1) * e7
    · have contradiction : 0 < 32*p1*q3*q5 + 23*p1*q2*q5 + p1^2*q3 + 4*p2*q1*q3 + 4*p2*p1*q3 + 21*p2*q3 + 8*p3*q3 + 9*p1*q1*q2 + 9*p1^2*q2 + 12*p2*p1*q2 + 4*p1*q1^2 + 9*p2*q1^2 + 11*p2*p1*q1 + 9*p3*p1*q1 + 2*p4*q1^2 + p6*p1*q1 + 20*p2^2*q1 + 8*p3*p2*q1 + 6*p6*p2*q1 + 4*p6*p2*p1 + 18*p4*p3*q1 + 4*p6*p3*p1 + 6*p4^2*q1 + 5*p1^2*q2*q5 + 12*p2*q2*q5 + 4*p2*p1*q1*q5 + 16*p3*q3^2 + p3*p1*q2*q3 + 23*p3*q2*q3 + 16*p4*q2*q3 + 8*p1^2*q1*q3 + 9*p3*p2*p1*q3 + 18*p3*p2*q3 + 4*p4*p2*q3 + 2*p1^2*q2^2 + p4*p1*q2^2 + 23*p4*q2^2 + 9*p1^2*q1*q2 + 14*p2*p1*q1*q2 + 2*p6*p1^2*q2 + 8*p2^2*q2 + 9*p3^2*p1*q2 + 18*p3^2*q2 + 6*p4*p3*q2 + 18*p2*p1*q1^2 + 8*p3*p1*q1^2 + 6*p6*p1*q1^2 + 4*p6*p1^2*q1 + 2*p2^2*q1^2 + 3*p6*p2*p1*q1 + 9*p4*p3*p1*q1 + 2*p4*p2^2*q1 + p4*p3*p2*q1 + p6*p2^2 + p4^2*q2 + 2*p3*p2^2*q2 + p3^2*p2*q2 + 2*p2^3*q3 + p3*p2^2*q3 := by positivity
      apply contradiction.ne'
      linear_combination
        (- 2*q5 - 9*q3 - 4*q2 - p4 + 6*p6 - 6*p3*q5 + 9*p3*q1 + 2*p6*p3) * e1 +
        (17 + 4*q1 + 2*p2 - 10*p3 - 6*p4 + p6 + 2*p2*q2 + 9*p2*q1 + 6*p6*q1 + 4*p6*p1 + p6*p2) * e2 +
        (7 + 9*q1 + 9*p1 + 11*p2 + 2*p6 + 4*p1*q5 + 2*p1*q2 + 9*p1*q1 + 2*p2*q1 + 2*p6*p1) * e3 +
        (12*q5 - 2*q2 - 9*q1 + p1 + 6*p2 - p6 + 8*p1*q1) * e4 +
        (10 + 2*q1 - 2*p1 + 18*p3 + 6*p4 + 9*p3*p1 + 2*p2^2 + p3*p2) * e5 +
        (8 + 16*q3 + 23*q2 + p4 + p1*q2) * e6 +
        (- 2*p2 - p3) * e7 +
        (- 24 - 6*q1 - 7*p1) * e8 +
        (- 18 - p1) * e9

set_option maxHeartbeats 60000000 in
private lemma pattern6 (p1 p2 p3 p5 p6 q1 q2 q3 q6 q11 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp5 : 0 < p5) (hp6 : 0 < p6)
    (hq1 : 0 < q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq6 : 0 ≤ q6) (hq11 : 0 ≤ q11)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (q2 + p1*q1 + p2))
    (e3 : Binary (q3 + p1*q2 + p2*q1 + p3))
    (e4 : Binary (p1*q3 + p2*q2 + p3*q1))
    (e5 : Binary (p2*q3 + p3*q2 + p5))
    (e6 : Binary (q6 + p3*q3 + p5*q1 + p6))
    (e7 : Binary (p1*q6 + p5*q2 + p6*q1))
    (e8 : Binary (p2*q6 + p5*q3 + p6*q2))
    (e9 : Binary (p3*q6 + p6*q3))
    (e11 : Binary (q11 + p5*q6 + q1)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e5 := one e5 (by positivity)
  have e6 := one e6 (by positivity)
  have e7 := one e7 (by positivity)
  have e11 := one e11 (by positivity)
  rcases e8 with hzero | e8
  · have zq2 : q2 = 0 := by
      by_contra h
      have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
      have bad : 0 < p2*q6 + p5*q3 + p6*q2 := by positivity
      exact bad.ne' hzero
    have zq3 : q3 = 0 := by
      by_contra h
      have pos : 0 < q3 := lt_of_le_of_ne hq3 (Ne.symm h)
      have bad : 0 < p2*q6 + p5*q3 + p6*q2 := by positivity
      exact bad.ne' hzero
    have zq6 : q6 = 0 := by
      by_contra h
      have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
      have bad : 0 < p2*q6 + p5*q3 + p6*q2 := by positivity
      exact bad.ne' hzero
    simp only [zq2, zq3, zq6, add_zero, mul_zero, zero_add] at e2 e3 e4 e5 e6 e7 e9 e11
    have contradiction : 0 < p2*q1 + p3*p1 := by positivity
    apply contradiction.ne'
    linear_combination
      (p3) * e1 +
      (1) * e3 +
      (- 1) * e4
  · rcases e9 with hzero | e9
    · have zq3 : q3 = 0 := by
        by_contra h
        have pos : 0 < q3 := lt_of_le_of_ne hq3 (Ne.symm h)
        have bad : 0 < p3*q6 + p6*q3 := by positivity
        exact bad.ne' hzero
      have zq6 : q6 = 0 := by
        by_contra h
        have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
        have bad : 0 < p3*q6 + p6*q3 := by positivity
        exact bad.ne' hzero
      simp only [zq3, zq6, add_zero, mul_zero, zero_add] at e3 e4 e5 e6 e7 e8 e11
      have contradiction : 0 < p5*q1 + p6*p1*q1 + p6*p2 := by positivity
      apply contradiction.ne'
      linear_combination
        (p6) * e2 +
        (1) * e6 +
        (- 1) * e8
    · have contradiction : 0 < p1*q2 + p2*q1 + p5*q1*q3 + p5*p3*q1 + q3*q6 + p6*p3 + p3*q3^2 + p3^2*q3 := by positivity
      apply contradiction.ne'
      linear_combination
        (1) * e3 +
        (q3 + p3) * e6 +
        (- 1) * e9

set_option maxHeartbeats 60000000 in
private lemma pattern7 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q11 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp4 : 0 < p4) (hp5 : 0 < p5)
    (hp6 : 0 < p6) (hq1 : 0 < q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq11 : 0 ≤ q11)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (q2 + p1*q1 + p2))
    (e3 : Binary (q3 + p1*q2 + p2*q1 + p3))
    (e4 : Binary (p1*q3 + p2*q2 + p3*q1 + p4))
    (e5 : Binary (p2*q3 + p3*q2 + p4*q1 + p5))
    (e6 : Binary (p3*q3 + p4*q2 + p5*q1 + p6))
    (e7 : Binary (p4*q3 + p5*q2 + p6*q1))
    (e8 : Binary (p5*q3 + p6*q2))
    (e9 : Binary (p6*q3))
    (e11 : Binary (q11 + q1)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e5 := one e5 (by positivity)
  have e6 := one e6 (by positivity)
  have e7 := one e7 (by positivity)
  have e11 := one e11 (by positivity)
  rcases e8 with hzero | e8
  · have zq2 : q2 = 0 := by
      by_contra h
      have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
      have bad : 0 < p5*q3 + p6*q2 := by positivity
      exact bad.ne' hzero
    have zq3 : q3 = 0 := by
      by_contra h
      have pos : 0 < q3 := lt_of_le_of_ne hq3 (Ne.symm h)
      have bad : 0 < p5*q3 + p6*q2 := by positivity
      exact bad.ne' hzero
    simp only [zq2, zq3, add_zero, mul_zero, zero_add] at e2 e3 e4 e5 e6 e7 e9
    have contradiction : 0 < p5*q1 + p6*p1 := by positivity
    apply contradiction.ne'
    linear_combination
      (p6) * e1 +
      (1) * e6 +
      (- 1) * e7
  · rcases e9 with hzero | e9
    · have zq3 : q3 = 0 := by
        by_contra h
        have pos : 0 < q3 := lt_of_le_of_ne hq3 (Ne.symm h)
        have bad : 0 < p6*q3 := by positivity
        exact bad.ne' hzero
      simp only [zq3, mul_zero, zero_add] at e3 e4 e5 e6 e7 e8
      have contradiction : 0 < p5*q1 + p4*q2 + p6*p1*q1 + p6*p2 := by positivity
      apply contradiction.ne'
      linear_combination
        (p6) * e2 +
        (1) * e6 +
        (- 1) * e8
    · have contradiction : 0 < p5*q1 + p3*q3 + p4*q2 + p6*p1*q2 + p6*p2*q1 + p6*p3 := by positivity
      apply contradiction.ne'
      linear_combination
        (p6) * e3 +
        (1) * e6 +
        (- 1) * e9

set_option maxHeartbeats 60000000 in
private lemma pattern9 (p1 p2 p3 p4 p7 q1 q2 q4 q5 q11 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp4 : 0 < p4) (hp7 : 0 < p7)
    (hq1 : 0 < q1) (hq2 : 0 ≤ q2) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq11 : 0 ≤ q11)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (q2 + p1*q1 + p2))
    (e3 : Binary (p1*q2 + p2*q1 + p3))
    (e4 : Binary (q4 + p2*q2 + p3*q1 + p4))
    (e5 : Binary (q5 + p1*q4 + p3*q2 + p4*q1))
    (e6 : Binary (p1*q5 + p2*q4 + p4*q2))
    (e7 : Binary (p2*q5 + p3*q4 + p7))
    (e8 : Binary (p3*q5 + p4*q4 + p7*q1))
    (e9 : Binary (p4*q5 + p7*q2))
    (e11 : Binary (q11 + p7*q4 + q1)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e5 := one e5 (by positivity)
  have e7 := one e7 (by positivity)
  have e8 := one e8 (by positivity)
  have e11 := one e11 (by positivity)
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
    simp only [zq2, zq4, zq5, add_zero, mul_zero, zero_add] at e2 e3 e4 e5 e7 e8 e9 e11
    have contradiction : 0 < p3*q1 + p4*p1 := by positivity
    apply contradiction.ne'
    linear_combination
      (p4) * e1 +
      (1) * e4 +
      (- 1) * e5
  · rcases e9 with hzero | e9
    · have zq2 : q2 = 0 := by
        by_contra h
        have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
        have bad : 0 < p4*q5 + p7*q2 := by positivity
        exact bad.ne' hzero
      have zq5 : q5 = 0 := by
        by_contra h
        have pos : 0 < q5 := lt_of_le_of_ne hq5 (Ne.symm h)
        have bad : 0 < p4*q5 + p7*q2 := by positivity
        exact bad.ne' hzero
      simp only [zq2, zq5, add_zero, mul_zero, zero_add] at e2 e3 e4 e5 e6 e7 e8
      have contradiction : 0 < q1*q4 + p3*q1 + p4*p1 := by positivity
      apply contradiction.ne'
      linear_combination
        (q4 + p4) * e1 +
        (1) * e4 +
        (- 1) * e5
    · have contradiction : 0 < 21*q1*q4*q5 + 268*q1^2*q5 + 50*p2*q1*q5 + 660*q2*q4 + 120*p1^2*q4 + 142*p3*q1*q4 + 195*p2*q1*q2 + 2*p7*p2*p1 + 44*p4^2*q1 + 859*p2*q1*q2*q5 + 158*p2*p1*q2*q5 + 222*p2*q2*q5 + 21*p2*q1^2*q5 + 20*p1*q1*q4^2 + 102*q2^2*q4 + 21*p2*p1*q2*q4 + 398*p2*q2*q4 + 2056*p3*q1*q2*q4 + 859*p3*p1*q2*q4 + 201*p3*q2*q4 + 828*p1^2*q1*q4 + 21*p3*q1^2*q4 + 21*p3*p1*q1*q4 + 240*p2*p1^2*q4 + 44*p3*p1^2*q4 + 100*q1^2*q2^2 + 47*p2*p1*q2^2 + 703*p2*q2^2 + 102*p3*q1*q2^2 + 503*p2*q1^2*q2 + 872*p3*p1*q1*q2 + 70*p2*p1^2*q2 + 1164*p2^2*q1*q2 + 2*p2^2*q2 + 240*p3*p2*p1*q2 + 2*p4*p2*p1*q2 + 44*p3^2*p1*q2 + 66*p3^2*q2 + 860*p4*p3*q1*q2 + 715*p1*q1^3 + 614*p1^2*q1^2 + 984*p3*q1^3 + 381*p3*p1*q1^2 + 1954*p4*p1*q1^2 + 42*p2^2*q1^2 + 78*p2^2*p1*q1 + 1173*p3*p2*q1^2 + 2058*p4*p2*q1^2 + 2558*p4*p2*p1*q1 + 10*p3^2*q1^2 + 87*p4*p3*q1^2 + 108*p4*p3*p1*q1 + 158*p4^2*q1^2 + 2*p4*p2^2*q1 + 1217*q2*q4^2 + 1197*p2*q2^2*q4 + 159*p2^2*q2*q4 + 102*p2*q2^3 + 240*p2^2*q2^2 + 860*p3^2*q2^2 := by positivity
      apply contradiction.ne'
      linear_combination
        (871*q5 - 916*q4 + 44*q2 + 725*q1 + 24*p1 + 286*p2 + 21*q4*q5 + 268*q1*q5 + 21*p1*q5 - 158*p4*q5 -
            603*q1*q4 + 52*p1*q4 - 56*p3*q4 + 100*q2^2 - 101*q1*q2 - 18*p2*q2 - 33*p4*q2 + p7*q2 + 68*p3*q1 -
            34*p4*p1 - 2*p3*p2 + 2*p7*p2 + 10*p1^2*q5 + 100*q1*q2^2 + 614*p1*q1^2 + 381*p3*q1^2 + 42*p2^2*q1 +
            2298*p4*p2*q1 + 10*p3^2*q1 + 66*p4*p3*q1) * e1 +
        (88 + 1154*q4 + 202*q2 + 614*q1 - 44*p3 + 2*p7 - 10*p1*q5 + 20*q4^2 + 12*p1*q4 + 240*p2*q4 - 158*p4*q4 +
            101*q1^2 + 1138*p4*q1 - 34*p3*p1 - 2*p4*p3) * e2 +
        (112*q5 - 56*q4 - 100*q2 - 101*q1 + 42*p2 - p7 + 21*p2*q4 - p3*q4 - 100*q1*q2 + 3*p2*q2 + 12*p3*q1 +
            36*p2*p1 + 10*p4*p1 + 2*p4*p2) * e3 +
        (181 + 21*q5 + 20*q4 + 703*q2 + 313*q1 - 24*p1 + 2*p2 - 2*p3 + 1197*q2*q4 + p2*q4 + 102*q2^2 + 44*p1*q2 +
            240*p2*q2 - 158*p4*q2 + 603*q1^2 + 1161*p2*q1 + 21*p4*q1 + 34*p1^2 - 10*p3*p1) * e4 +
        (1004 - 603*q1 + 34*p1 - p2 + 66*p3 + 23*p4 + 860*p3*q2 + 816*p1*q1 - 240*p2*q1 + 158*p4*q1 + 250*p2*p1 +
            44*p3*p1) * e5 +
        (- 894 - 21*q4 - 102*q2 - 1105*q1 - 11*p1 - 240*p2 - 21*p3 + 158*p4 + 158*p2*q2 - 21*p2*q1 - 10*p1^2) * e6 +
        (1 + 201*q2 + 178*q1 + p3 + 859*q1*q2 + 21*q1^2 + 21*p1*q1) * e7 +
        (- 178 - 860*q2 - 21*q1 - 23*p1 - p2) * e8 +
        (- 202) * e9

set_option maxHeartbeats 60000000 in
private lemma pattern10 (p1 p2 p3 p5 p7 q1 q2 q4 q6 q11 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp5 : 0 < p5) (hp7 : 0 < p7)
    (hq1 : 0 < q1) (hq2 : 0 ≤ q2) (hq4 : 0 ≤ q4) (hq6 : 0 ≤ q6) (hq11 : 0 ≤ q11)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (q2 + p1*q1 + p2))
    (e3 : Binary (p1*q2 + p2*q1 + p3))
    (e4 : Binary (q4 + p2*q2 + p3*q1))
    (e5 : Binary (p1*q4 + p3*q2 + p5))
    (e6 : Binary (q6 + p2*q4 + p5*q1))
    (e7 : Binary (p1*q6 + p3*q4 + p5*q2 + p7))
    (e8 : Binary (p2*q6 + p7*q1))
    (e9 : Binary (p3*q6 + p5*q4 + p7*q2))
    (e11 : Binary (q11 + p5*q6 + p7*q4 + q1)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e5 := one e5 (by positivity)
  have e6 := one e6 (by positivity)
  have e7 := one e7 (by positivity)
  have e8 := one e8 (by positivity)
  have e11 := one e11 (by positivity)
  rcases e9 with hzero | e9
  · have zq2 : q2 = 0 := by
      by_contra h
      have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
      have bad : 0 < p3*q6 + p5*q4 + p7*q2 := by positivity
      exact bad.ne' hzero
    have zq4 : q4 = 0 := by
      by_contra h
      have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
      have bad : 0 < p3*q6 + p5*q4 + p7*q2 := by positivity
      exact bad.ne' hzero
    have zq6 : q6 = 0 := by
      by_contra h
      have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
      have bad : 0 < p3*q6 + p5*q4 + p7*q2 := by positivity
      exact bad.ne' hzero
    simp only [zq2, zq4, zq6, add_zero, mul_zero, zero_add] at e2 e3 e4 e5 e6 e7 e8 e11
    have contradiction : 0 < p2*q1 + p3*p1 := by positivity
    apply contradiction.ne'
    linear_combination
      (p3) * e1 +
      (1) * e3 +
      (- 1) * e4
  · have contradiction : 0 < 6*p1*q2*q6 + 4*p1*q1*q6 + q1*q2*q4 + 4*p1*q2^2 + 3*p3*p1*q2 + 3*p5*p1*q2 + 2*p7*p2*p1 + 4*p1^2*q1*q6 + 3*q2^2*q4 + 2*p1*q1*q2*q4 + p2*p1^2*q4 + 2*p2^2*p1*q4 + p2^2*q4 + 6*p2*p1*q2^2 + 5*p2*q2^2 + p1^2*q1*q2 + 4*p2*p1*q1*q2 + 10*p3*p1*q1*q2 + 2*p5*p1*q1*q2 + 2*p5*p2*q2 + 6*p1^2*q1^2 + 2*p3*p1*q1^2 + p5*q1^3 + 9*p1^3*q1 + 5*p2*p1^2*q1 + 6*p7*p1^2*q1 + 3*p2^2*p1*q1 + 2*p5*p2*q1^2 + 2*p5*p2*p1*q1 + 3*p3^2*p1*q1 + 3*p2*p1^3 + 6*p7*p1^3 + 2*p2^2*p1^2 + 3*p3^2*p1^2 + p2^3*q1 + p2^3*p1 + 2*p5*p2^2*q1 + p2^2*q2^2 + 2*p2^3*q4 := by positivity
    apply contradiction.ne'
    linear_combination
      (- 2*q6 + 3*p1 - 2*p2 + 3*p3 + 6*p7 - q1*q6 - 2*p2*q6 + p2*q4 - 3*p2*q2 + 3*p5*q2 + 6*p7*p1 + 2*p7*p2 +
          3*p3^2 + p2*p1*q4 + p3*q1*q2 + 6*p1^2*q1 + 3*p2*p1^2 + 6*p7*p1^2 + 2*p2^2*p1 + 3*p3^2*p1 + p2^3) * e1 +
      (- 1 + 4*q6 + 6*p1 + 3*p2 + 4*p1*q6 + 3*q2*q4 + q1*q4 + p1*q2 + 2*p2*q2 + 3*p3*q2 + 3*p1^2 + 2*p2*p1 + p2^2) * e2 +
      (1 + 2*q6 - 3*q4 + 3*q2 - 3*p1 + 3*p3 - q1*q4 + 2*p5*q1) * e3 +
      (- 3 + 3*q2 - 3*p2 - 3*p3 + 6*p1*q2 + p2*q2 + 2*p1*q1) * e4 +
      (- 3*q2 - 2*q1 - q1^2 - p2*q1) * e5 +
      (4 - 4*q2 + q1 + p2 - 2*p3 + q1^2 + 2*p2*p1 + 2*p2^2) * e6 +
      (6 + q1 + 2*p2) * e7 +
      (- 7 - 6*p1 - 2*p2) * e8

set_option maxHeartbeats 60000000 in
private lemma pattern11 (p1 p2 p3 p4 p5 p7 q1 q2 q4 q11 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp4 : 0 < p4) (hp5 : 0 < p5)
    (hp7 : 0 < p7) (hq1 : 0 < q1) (hq2 : 0 ≤ q2) (hq4 : 0 ≤ q4) (hq11 : 0 ≤ q11)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (q2 + p1*q1 + p2))
    (e3 : Binary (p1*q2 + p2*q1 + p3))
    (e4 : Binary (q4 + p2*q2 + p3*q1 + p4))
    (e5 : Binary (p1*q4 + p3*q2 + p4*q1 + p5))
    (e6 : Binary (p2*q4 + p4*q2 + p5*q1))
    (e7 : Binary (p3*q4 + p5*q2 + p7))
    (e8 : Binary (p4*q4 + p7*q1))
    (e9 : Binary (p5*q4 + p7*q2))
    (e11 : Binary (q11 + p7*q4 + q1)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e5 := one e5 (by positivity)
  have e6 := one e6 (by positivity)
  have e7 := one e7 (by positivity)
  have e8 := one e8 (by positivity)
  have e11 := one e11 (by positivity)
  rcases e9 with hzero | e9
  · have zq2 : q2 = 0 := by
      by_contra h
      have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
      have bad : 0 < p5*q4 + p7*q2 := by positivity
      exact bad.ne' hzero
    have zq4 : q4 = 0 := by
      by_contra h
      have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
      have bad : 0 < p5*q4 + p7*q2 := by positivity
      exact bad.ne' hzero
    simp only [zq2, zq4, add_zero, mul_zero, zero_add] at e2 e3 e4 e5 e6 e7 e8 e11
    have contradiction : 0 < p4*q1 + p5*p1 := by positivity
    apply contradiction.ne'
    linear_combination
      (p5) * e1 +
      (1) * e5 +
      (- 1) * e6
  · have contradiction : 0 < p2*p1 + p1*q4^2 + p3*q1*q4 + p4*q1*q4 + p2*q2 + p5*q1*q2 + 2*p2*p1*q1 + p4*p3*q1 + p4^2 + 2*p3*q2*q4 + p5*q2^2 + p4*p2*q2 + p1^2*q1^2 := by positivity
    apply contradiction.ne'
    linear_combination
      (p2 + p2*q1) * e1 +
      (1 + p1*q1) * e2 +
      (- q1) * e3 +
      (1 + p4) * e4 +
      (q4) * e5 +
      (q2 + q1) * e7 +
      (- 1) * e8 +
      (- 1) * e9

set_option maxHeartbeats 60000000 in
private lemma pattern12 (p1 p2 p3 p6 p7 q1 q2 q5 q6 q11 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp6 : 0 < p6) (hp7 : 0 < p7)
    (hq1 : 0 < q1) (hq2 : 0 ≤ q2) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq11 : 0 ≤ q11)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (q2 + p1*q1 + p2))
    (e3 : Binary (p1*q2 + p2*q1 + p3))
    (e4 : Binary (p2*q2 + p3*q1))
    (e5 : Binary (q5 + p3*q2))
    (e6 : Binary (q6 + p1*q5 + p6))
    (e7 : Binary (p1*q6 + p2*q5 + p6*q1 + p7))
    (e8 : Binary (p2*q6 + p3*q5 + p6*q2 + p7*q1))
    (e9 : Binary (p3*q6 + p7*q2))
    (e11 : Binary (q11 + p6*q5 + q1)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e6 := one e6 (by positivity)
  have e7 := one e7 (by positivity)
  have e8 := one e8 (by positivity)
  have e11 := one e11 (by positivity)
  rcases e5 with hzero | e5
  · have zq2 : q2 = 0 := by
      by_contra h
      have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
      have bad : 0 < q5 + p3*q2 := by positivity
      exact bad.ne' hzero
    have zq5 : q5 = 0 := by
      by_contra h
      have pos : 0 < q5 := lt_of_le_of_ne hq5 (Ne.symm h)
      have bad : 0 < q5 + p3*q2 := by positivity
      exact bad.ne' hzero
    simp only [zq2, zq5, add_zero, mul_zero, zero_add] at e2 e3 e4 e6 e7 e8 e9 e11
    rcases e9 with hzero | e9
    · have zq6 : q6 = 0 := by
        by_contra h
        have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
        have bad : 0 < p3*q6 := by positivity
        exact bad.ne' hzero
      simp only [zq6, mul_zero, zero_add] at e6 e7 e8
      have contradiction : 0 < p2*q1 + p3*p1 := by positivity
      apply contradiction.ne'
      linear_combination
        (p3) * e1 +
        (1) * e3 +
        (- 1) * e4
    · have contradiction : 0 < p2*q1 + p3*p1 := by positivity
      apply contradiction.ne'
      linear_combination
        (p3) * e1 +
        (1) * e3 +
        (- 1) * e4
  · rcases e9 with hzero | e9
    · have zq2 : q2 = 0 := by
        by_contra h
        have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
        have bad : 0 < p3*q6 + p7*q2 := by positivity
        exact bad.ne' hzero
      have zq6 : q6 = 0 := by
        by_contra h
        have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
        have bad : 0 < p3*q6 + p7*q2 := by positivity
        exact bad.ne' hzero
      simp only [zq2, zq6, add_zero, mul_zero, zero_add] at e2 e3 e4 e5 e6 e7 e8
      have contradiction : 0 < p2*q1 + p3*p1 := by positivity
      apply contradiction.ne'
      linear_combination
        (p3) * e1 +
        (1) * e3 +
        (- 1) * e4
    · have contradiction : 0 < p1*q2^2 + p1*q1^2 + p1^2*q1 + p3*p1^2 + p2^2*q1 := by positivity
      apply contradiction.ne'
      linear_combination
        (p3 - p2*q2 + p1*q1 + p3*p1) * e1 +
        (1 - p3) * e2 +
        (q2 + p2) * e3 +
        (- 1) * e4

set_option maxHeartbeats 60000000 in
private lemma pattern13 (p1 p2 p3 p4 p6 p7 q1 q2 q5 q11 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp4 : 0 < p4) (hp6 : 0 < p6)
    (hp7 : 0 < p7) (hq1 : 0 < q1) (hq2 : 0 ≤ q2) (hq5 : 0 ≤ q5) (hq11 : 0 ≤ q11)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (q2 + p1*q1 + p2))
    (e3 : Binary (p1*q2 + p2*q1 + p3))
    (e4 : Binary (p2*q2 + p3*q1 + p4))
    (e5 : Binary (q5 + p3*q2 + p4*q1))
    (e6 : Binary (p1*q5 + p4*q2 + p6))
    (e7 : Binary (p2*q5 + p6*q1 + p7))
    (e8 : Binary (p3*q5 + p6*q2 + p7*q1))
    (e9 : Binary (p4*q5 + p7*q2))
    (e11 : Binary (q11 + p6*q5 + q1)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e5 := one e5 (by positivity)
  have e6 := one e6 (by positivity)
  have e7 := one e7 (by positivity)
  have e8 := one e8 (by positivity)
  have e11 := one e11 (by positivity)
  rcases e9 with hzero | e9
  · have zq2 : q2 = 0 := by
      by_contra h
      have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
      have bad : 0 < p4*q5 + p7*q2 := by positivity
      exact bad.ne' hzero
    have zq5 : q5 = 0 := by
      by_contra h
      have pos : 0 < q5 := lt_of_le_of_ne hq5 (Ne.symm h)
      have bad : 0 < p4*q5 + p7*q2 := by positivity
      exact bad.ne' hzero
    simp only [zq2, zq5, add_zero, mul_zero, zero_add] at e2 e3 e4 e5 e6 e7 e8 e11
    have contradiction : 0 < p3*q1 + p4*p1 := by positivity
    apply contradiction.ne'
    linear_combination
      (p4) * e1 +
      (1) * e4 +
      (- 1) * e5
  · have contradiction : 0 < 5*p2*q1*q5 + 6*p7*p2*p1 + 9*p6*p3*p1 + 69*p2*p1*q2*q5 + 104*p2*q2*q5 + 50*p2*q1^2*q5 + 18*p2^2*q1*q5 + 6*p1^2*q1*q2 + 4*p2*p1*q1*q2 + 58*p3*p1*q1*q2 + 27*p6*p1*q1*q2 + 12*p2^2*q1*q2 + 35*p2^2*q2 + 28*p4*p2*p1*q2 + 18*p3^2*p1*q2 + 3*p3^2*q2 + 10*p4*p3*q1*q2 + 64*p2*p1*q1^2 + 9*p3*p1*q1^2 + 105*p4*p1*q1^2 + 50*p6*q1^3 + 18*p2*p1^2*q1 + 25*p6*p1^2*q1 + 43*p2^2*q1^2 + 63*p2^2*p1*q1 + 56*p6*p2*p1*q1 + 5*p4^2*q1^2 + 49*p6*p2*p1^2 + 41*p4*p2^2*q1 + 3*p4*p3*p2*q1 + 7*p6*p2^2 + 5*p2^2*q2^2 + 18*p3*p2^2*q2 + 3*p4*p2^2*q2 + 16*p3^2*q2^2 := by positivity
    apply contradiction.ne'
    linear_combination
      (- 42 + 50*q1 + 18*p3 + 8*p7 - 25*p1*q5 - 9*p3*q5 - 2*p4*q5 - 28*p2*q2 + 15*p3*q2 + 10*p4*q2 + 5*p6*q2 +
          12*p3*q1 - 15*p6*q1 + 24*p6*p2 + 6*p7*p2 + 9*p6*p3 - 5*p4^2 + 18*p2*p1*q1 + 63*p2^2*q1 + 3*p4^2*q1 +
          49*p6*p2*p1) * e1 +
      (35 + 18*p2 - 23*p3 + 6*p4 + 23*p6 + 24*p7 - 16*p3*q5 + 15*p2*q2 - 5*p4*q2 + 40*p2*q1 + 35*p4*q1 + 25*p6*p1 +
          7*p6*p2 - 23*p4*p3 - 3*p4^2) * e2 +
      (15 - 5*q5 + 23*p2 - 23*p4 - 6*p6 - 2*p7 + 18*p2*q5 + 12*p2*q2 + 6*p1*q1 - 20*p2*q1 + 5*p4*q1 + 23*p4*p2) * e3 +
      (- 14 + 59*q5 - 15*q2 - 12*q1 + 5*p1 + 20*p2 - 8*p4 - 3*p6 + 24*p1*q5 - 12*p1*q2 + 5*p2*q2 + 9*p1*q1 +
          5*p4*p1 + 3*p4*p2) * e4 +
      (54 - 15*p1 - 12*p2 + 3*p3 + 8*p4 + 16*p3*q2 + 70*p1*q1 - 5*p2*q1 + 2*p4*q1 + 18*p3*p1 + 18*p2^2) * e5 +
      (14 + 5*q2 - 45*q1 + 25*p1 + 8*p2 + 15*p3 + 3*p4 - 8*p3*q1) * e6 +
      (30 + 45*q2 + 15*q1 - 8*p1 - 18*p2 + 2*p3 + 27*p1*q2 + 50*q1^2) * e7 +
      (- 23 - 50*q1 - 24*p1 - 4*p2) * e8 +
      (- 69 - 25*p1) * e9

set_option maxHeartbeats 60000000 in
private lemma pattern14 (p1 p2 p3 p5 p6 p7 q1 q2 q6 q11 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp5 : 0 < p5) (hp6 : 0 < p6)
    (hp7 : 0 < p7) (hq1 : 0 < q1) (hq2 : 0 ≤ q2) (hq6 : 0 ≤ q6) (hq11 : 0 ≤ q11)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (q2 + p1*q1 + p2))
    (e3 : Binary (p1*q2 + p2*q1 + p3))
    (e4 : Binary (p2*q2 + p3*q1))
    (e5 : Binary (p3*q2 + p5))
    (e6 : Binary (q6 + p5*q1 + p6))
    (e7 : Binary (p1*q6 + p5*q2 + p6*q1 + p7))
    (e8 : Binary (p2*q6 + p6*q2 + p7*q1))
    (e9 : Binary (p3*q6 + p7*q2))
    (e11 : Binary (q11 + p5*q6 + q1)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e5 := one e5 (by positivity)
  have e6 := one e6 (by positivity)
  have e7 := one e7 (by positivity)
  have e8 := one e8 (by positivity)
  have e11 := one e11 (by positivity)
  rcases e9 with hzero | e9
  · have zq2 : q2 = 0 := by
      by_contra h
      have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
      have bad : 0 < p3*q6 + p7*q2 := by positivity
      exact bad.ne' hzero
    have zq6 : q6 = 0 := by
      by_contra h
      have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
      have bad : 0 < p3*q6 + p7*q2 := by positivity
      exact bad.ne' hzero
    simp only [zq2, zq6, add_zero, mul_zero, zero_add] at e2 e3 e4 e5 e6 e7 e8 e11
    have contradiction : 0 < p2*q1 + p3*p1 := by positivity
    apply contradiction.ne'
    linear_combination
      (p3) * e1 +
      (1) * e3 +
      (- 1) * e4
  · have contradiction : 0 < p1*q2^2 + p1*q1^2 + p1^2*q1 + p3*p1^2 + p2^2*q1 := by positivity
    apply contradiction.ne'
    linear_combination
      (p3 - p2*q2 + p1*q1 + p3*p1) * e1 +
      (1 - p3) * e2 +
      (q2 + p2) * e3 +
      (- 1) * e4

set_option maxHeartbeats 60000000 in
private lemma pattern15 (p1 p2 p3 p4 p5 p6 p7 q1 q2 q11 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp4 : 0 < p4) (hp5 : 0 < p5)
    (hp6 : 0 < p6) (hp7 : 0 < p7) (hq1 : 0 < q1) (hq2 : 0 ≤ q2) (hq11 : 0 ≤ q11)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (q2 + p1*q1 + p2))
    (e3 : Binary (p1*q2 + p2*q1 + p3))
    (e4 : Binary (p2*q2 + p3*q1 + p4))
    (e5 : Binary (p3*q2 + p4*q1 + p5))
    (e6 : Binary (p4*q2 + p5*q1 + p6))
    (e7 : Binary (p5*q2 + p6*q1 + p7))
    (e8 : Binary (p6*q2 + p7*q1))
    (e9 : Binary (p7*q2))
    (e11 : Binary (q11 + q1)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e5 := one e5 (by positivity)
  have e6 := one e6 (by positivity)
  have e7 := one e7 (by positivity)
  have e8 := one e8 (by positivity)
  have e11 := one e11 (by positivity)
  rcases e9 with hzero | e9
  · have zq2 : q2 = 0 := by
      by_contra h
      have pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h)
      have bad : 0 < p7*q2 := by positivity
      exact bad.ne' hzero
    simp only [zq2, mul_zero, zero_add] at e2 e3 e4 e5 e6 e7 e8
    have contradiction : 0 < p6*q1 + p7*p1 := by positivity
    apply contradiction.ne'
    linear_combination
      (p7) * e1 +
      (1) * e7 +
      (- 1) * e8
  · have contradiction : 0 < p6*q1 + p5*q2 + p7*p1*q1 + p7*p2 := by positivity
    apply contradiction.ne'
    linear_combination
      (p7) * e2 +
      (1) * e7 +
      (- 1) * e9

set_option maxHeartbeats 60000000 in
private lemma pattern16 (p1 p2 p3 p8 q1 q3 q4 q5 q6 q11 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp8 : 0 < p8) (hq1 : 0 < q1)
    (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq11 : 0 ≤ q11)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (p1*q1 + p2))
    (e3 : Binary (q3 + p2*q1 + p3))
    (e4 : Binary (q4 + p1*q3 + p3*q1))
    (e5 : Binary (q5 + p1*q4 + p2*q3))
    (e6 : Binary (q6 + p1*q5 + p2*q4 + p3*q3))
    (e7 : Binary (p1*q6 + p2*q5 + p3*q4))
    (e8 : Binary (p2*q6 + p3*q5 + p8))
    (e9 : Binary (p3*q6 + p8*q1))
    (e11 : Binary (q11 + p8*q3 + q1)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e8 := one e8 (by positivity)
  have e9 := one e9 (by positivity)
  have e11 := one e11 (by positivity)
  rcases e5 with hzero | e5
  · have zq3 : q3 = 0 := by
      by_contra h
      have pos : 0 < q3 := lt_of_le_of_ne hq3 (Ne.symm h)
      have bad : 0 < q5 + p1*q4 + p2*q3 := by positivity
      exact bad.ne' hzero
    have zq4 : q4 = 0 := by
      by_contra h
      have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
      have bad : 0 < q5 + p1*q4 + p2*q3 := by positivity
      exact bad.ne' hzero
    have zq5 : q5 = 0 := by
      by_contra h
      have pos : 0 < q5 := lt_of_le_of_ne hq5 (Ne.symm h)
      have bad : 0 < q5 + p1*q4 + p2*q3 := by positivity
      exact bad.ne' hzero
    simp only [zq3, zq4, zq5, add_zero, mul_zero, zero_add] at e3 e4 e6 e7 e8 e11
    rcases e6 with hzero | e6
    · have zq6 : q6 = 0 := by
        by_contra h
        have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
        have bad : 0 < q6 := by positivity
        exact bad.ne' hzero
      simp only [zq6, mul_zero, zero_add] at e7 e8 e9
      have contradiction : 0 < p2*q1 + p3*p1 := by positivity
      apply contradiction.ne'
      linear_combination
        (p3) * e1 +
        (1) * e3 +
        (- 1) * e4
    · rcases e7 with hzero | e7
      · have zq6 : q6 = 0 := by
          by_contra h
          have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
          have bad : 0 < p1*q6 := by positivity
          exact bad.ne' hzero
        simp only [zq6, mul_zero, zero_add] at e6 e8 e9
        norm_num at e6
      · have contradiction : 0 < p2*q1 + p3*p1 := by positivity
        apply contradiction.ne'
        linear_combination
          (p3) * e1 +
          (1) * e3 +
          (- 1) * e4
  · rcases e6 with hzero | e6
    · have zq3 : q3 = 0 := by
        by_contra h
        have pos : 0 < q3 := lt_of_le_of_ne hq3 (Ne.symm h)
        have bad : 0 < q6 + p1*q5 + p2*q4 + p3*q3 := by positivity
        exact bad.ne' hzero
      have zq4 : q4 = 0 := by
        by_contra h
        have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
        have bad : 0 < q6 + p1*q5 + p2*q4 + p3*q3 := by positivity
        exact bad.ne' hzero
      have zq5 : q5 = 0 := by
        by_contra h
        have pos : 0 < q5 := lt_of_le_of_ne hq5 (Ne.symm h)
        have bad : 0 < q6 + p1*q5 + p2*q4 + p3*q3 := by positivity
        exact bad.ne' hzero
      have zq6 : q6 = 0 := by
        by_contra h
        have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
        have bad : 0 < q6 + p1*q5 + p2*q4 + p3*q3 := by positivity
        exact bad.ne' hzero
      simp only [zq3, zq4, zq5, zq6, add_zero, mul_zero, zero_add] at e3 e4 e5 e7 e8 e9 e11
      norm_num at e5
    · rcases e7 with hzero | e7
      · have zq4 : q4 = 0 := by
          by_contra h
          have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
          have bad : 0 < p1*q6 + p2*q5 + p3*q4 := by positivity
          exact bad.ne' hzero
        have zq5 : q5 = 0 := by
          by_contra h
          have pos : 0 < q5 := lt_of_le_of_ne hq5 (Ne.symm h)
          have bad : 0 < p1*q6 + p2*q5 + p3*q4 := by positivity
          exact bad.ne' hzero
        have zq6 : q6 = 0 := by
          by_contra h
          have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
          have bad : 0 < p1*q6 + p2*q5 + p3*q4 := by positivity
          exact bad.ne' hzero
        simp only [zq4, zq5, zq6, add_zero, mul_zero, zero_add] at e4 e5 e6 e8 e9
        have contradiction : 0 < p1*q1 + p1^2 := by positivity
        apply contradiction.ne'
        linear_combination
          (1 + p1) * e1 +
          (q1) * e8 +
          (- 1) * e9
      · have contradiction : 0 < 2*q3*q6 + 2*p2*q1*q6 + p3*q1*q5 + p8*p1^2 + q1^3*q6 + p3*p1^2*q5 + p3*p2*p1*q4 + p1^2*q1*q3 + p3*p1*q1*q3 + p1^3*q3 + p3*p1^2*q3 + p3^2*p1*q3 + p1^2*q1^2 + p2*p1*q1^2 + p3*p1*q1^2 + p1^3*q1 + p2*p1^2*q1 + p3*p1^2*q1 + p2^2*p1*q1 + p3*p2*p1*q1 + p3^2*p1*q1 + p3*p2*p1^2 := by positivity
        apply contradiction.ne'
        linear_combination
          (1 + p1 + p3 + p8 + q1*q6 + p8*p1 + q1^2*q6 + p1^2*q1 + p2*p1*q1 + p3*p2*p1) * e1 +
          (- q6 - q4 + p1 - q1*q6 + p3*q3) * e2 +
          (2*q6 + p1 + p2*p1) * e3 +
          (- 1 + p1*q1 + p1^2 + p3*p1) * e4 +
          (- p1 - p3) * e5 +
          (1 + p3*p1) * e6 +
          (1 + q1) * e8 +
          (- 2 - p1) * e9

set_option maxHeartbeats 60000000 in
private lemma pattern17 (p1 p2 p3 p4 p8 q1 q3 q4 q5 q11 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp4 : 0 < p4) (hp8 : 0 < p8)
    (hq1 : 0 < q1) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq11 : 0 ≤ q11)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (p1*q1 + p2))
    (e3 : Binary (q3 + p2*q1 + p3))
    (e4 : Binary (q4 + p1*q3 + p3*q1 + p4))
    (e5 : Binary (q5 + p1*q4 + p2*q3 + p4*q1))
    (e6 : Binary (p1*q5 + p2*q4 + p3*q3))
    (e7 : Binary (p2*q5 + p3*q4 + p4*q3))
    (e8 : Binary (p3*q5 + p4*q4 + p8))
    (e9 : Binary (p4*q5 + p8*q1))
    (e11 : Binary (q11 + p8*q3 + q1)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e5 := one e5 (by positivity)
  have e8 := one e8 (by positivity)
  have e9 := one e9 (by positivity)
  have e11 := one e11 (by positivity)
  rcases e6 with hzero | e6
  · have zq3 : q3 = 0 := by
      by_contra h
      have pos : 0 < q3 := lt_of_le_of_ne hq3 (Ne.symm h)
      have bad : 0 < p1*q5 + p2*q4 + p3*q3 := by positivity
      exact bad.ne' hzero
    have zq4 : q4 = 0 := by
      by_contra h
      have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
      have bad : 0 < p1*q5 + p2*q4 + p3*q3 := by positivity
      exact bad.ne' hzero
    have zq5 : q5 = 0 := by
      by_contra h
      have pos : 0 < q5 := lt_of_le_of_ne hq5 (Ne.symm h)
      have bad : 0 < p1*q5 + p2*q4 + p3*q3 := by positivity
      exact bad.ne' hzero
    simp only [zq3, zq4, zq5, add_zero, mul_zero, zero_add] at e3 e4 e5 e7 e8 e9 e11
    have contradiction : 0 < p3*q1 + p4*p1 := by positivity
    apply contradiction.ne'
    linear_combination
      (p4) * e1 +
      (1) * e4 +
      (- 1) * e5
  · rcases e7 with hzero | e7
    · have zq3 : q3 = 0 := by
        by_contra h
        have pos : 0 < q3 := lt_of_le_of_ne hq3 (Ne.symm h)
        have bad : 0 < p2*q5 + p3*q4 + p4*q3 := by positivity
        exact bad.ne' hzero
      have zq4 : q4 = 0 := by
        by_contra h
        have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
        have bad : 0 < p2*q5 + p3*q4 + p4*q3 := by positivity
        exact bad.ne' hzero
      have zq5 : q5 = 0 := by
        by_contra h
        have pos : 0 < q5 := lt_of_le_of_ne hq5 (Ne.symm h)
        have bad : 0 < p2*q5 + p3*q4 + p4*q3 := by positivity
        exact bad.ne' hzero
      simp only [zq3, zq4, zq5, add_zero, mul_zero, zero_add] at e3 e4 e5 e6 e8 e9 e11
      norm_num at e6
    · have contradiction : 0 < 2*q3*q4 + p1*q3^2 + p3*q1^2 + 2*p4*q1^2 + 2*p4*p1*q1 := by positivity
      apply contradiction.ne'
      linear_combination
        (- q4 + 2*p4*q1) * e1 +
        (q5 - q3) * e2 +
        (q4) * e3 +
        (q3 + q1) * e4 +
        (1) * e5 +
        (- q1) * e6 +
        (- 1) * e7

set_option maxHeartbeats 60000000 in
private lemma pattern18 (p1 p2 p3 p5 p8 q1 q3 q4 q6 q11 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp5 : 0 < p5) (hp8 : 0 < p8)
    (hq1 : 0 < q1) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq6 : 0 ≤ q6) (hq11 : 0 ≤ q11)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (p1*q1 + p2))
    (e3 : Binary (q3 + p2*q1 + p3))
    (e4 : Binary (q4 + p1*q3 + p3*q1))
    (e5 : Binary (p1*q4 + p2*q3 + p5))
    (e6 : Binary (q6 + p2*q4 + p3*q3 + p5*q1))
    (e7 : Binary (p1*q6 + p3*q4))
    (e8 : Binary (p2*q6 + p5*q3 + p8))
    (e9 : Binary (p3*q6 + p5*q4 + p8*q1))
    (e11 : Binary (q11 + p5*q6 + p8*q3 + q1)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e5 := one e5 (by positivity)
  have e6 := one e6 (by positivity)
  have e8 := one e8 (by positivity)
  have e9 := one e9 (by positivity)
  have e11 := one e11 (by positivity)
  rcases e7 with hzero | e7
  · have zq4 : q4 = 0 := by
      by_contra h
      have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
      have bad : 0 < p1*q6 + p3*q4 := by positivity
      exact bad.ne' hzero
    have zq6 : q6 = 0 := by
      by_contra h
      have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
      have bad : 0 < p1*q6 + p3*q4 := by positivity
      exact bad.ne' hzero
    simp only [zq4, zq6, add_zero, mul_zero, zero_add] at e4 e5 e6 e8 e9 e11
    have contradiction : 0 < q1*q3 + p2*q1 + p3*p1 := by positivity
    apply contradiction.ne'
    linear_combination
      (q3 + p3) * e1 +
      (1) * e3 +
      (- 1) * e4
  · have contradiction : 0 < q3*q4 + p2*q1*q3 + p3*p1*q3 + p5*q1^2 + 2*p5*p1*q1 := by positivity
    apply contradiction.ne'
    linear_combination
      (1 - p2*q4 + p5*q1) * e1 +
      (- q4) * e2 +
      (q4) * e3 +
      (q1) * e5 +
      (p1) * e6 +
      (- 1) * e7

set_option maxHeartbeats 60000000 in
private lemma pattern19 (p1 p2 p3 p4 p5 p8 q1 q3 q4 q11 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp4 : 0 < p4) (hp5 : 0 < p5)
    (hp8 : 0 < p8) (hq1 : 0 < q1) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq11 : 0 ≤ q11)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (p1*q1 + p2))
    (e3 : Binary (q3 + p2*q1 + p3))
    (e4 : Binary (q4 + p1*q3 + p3*q1 + p4))
    (e5 : Binary (p1*q4 + p2*q3 + p4*q1 + p5))
    (e6 : Binary (p2*q4 + p3*q3 + p5*q1))
    (e7 : Binary (p3*q4 + p4*q3))
    (e8 : Binary (p4*q4 + p5*q3 + p8))
    (e9 : Binary (p5*q4 + p8*q1))
    (e11 : Binary (q11 + p8*q3 + q1)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e5 := one e5 (by positivity)
  have e6 := one e6 (by positivity)
  have e8 := one e8 (by positivity)
  have e9 := one e9 (by positivity)
  have e11 := one e11 (by positivity)
  rcases e7 with hzero | e7
  · have zq3 : q3 = 0 := by
      by_contra h
      have pos : 0 < q3 := lt_of_le_of_ne hq3 (Ne.symm h)
      have bad : 0 < p3*q4 + p4*q3 := by positivity
      exact bad.ne' hzero
    have zq4 : q4 = 0 := by
      by_contra h
      have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
      have bad : 0 < p3*q4 + p4*q3 := by positivity
      exact bad.ne' hzero
    simp only [zq3, zq4, add_zero, mul_zero, zero_add] at e3 e4 e5 e6 e8 e9 e11
    have contradiction : 0 < p4*q1 + p5*p1 := by positivity
    apply contradiction.ne'
    linear_combination
      (p5) * e1 +
      (1) * e5 +
      (- 1) * e6
  · have contradiction : 0 < p2*q1 + q3*q4 + p1*q3^2 + p3*q1*q3 + p3*p1*q3 + p3^2*q1 + p4*p3 := by positivity
    apply contradiction.ne'
    linear_combination
      (1) * e3 +
      (q3 + p3) * e4 +
      (- 1) * e7

set_option maxHeartbeats 60000000 in
private lemma pattern20 (p1 p2 p3 p6 p8 q1 q3 q5 q6 q11 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp6 : 0 < p6) (hp8 : 0 < p8)
    (hq1 : 0 < q1) (hq3 : 0 ≤ q3) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq11 : 0 ≤ q11)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (p1*q1 + p2))
    (e3 : Binary (q3 + p2*q1 + p3))
    (e4 : Binary (p1*q3 + p3*q1))
    (e5 : Binary (q5 + p2*q3))
    (e6 : Binary (q6 + p1*q5 + p3*q3 + p6))
    (e7 : Binary (p1*q6 + p2*q5 + p6*q1))
    (e8 : Binary (p2*q6 + p3*q5 + p8))
    (e9 : Binary (p3*q6 + p6*q3 + p8*q1))
    (e11 : Binary (q11 + p6*q5 + p8*q3 + q1)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e6 := one e6 (by positivity)
  have e7 := one e7 (by positivity)
  have e8 := one e8 (by positivity)
  have e9 := one e9 (by positivity)
  have e11 := one e11 (by positivity)
  rcases e5 with hzero | e5
  · have zq3 : q3 = 0 := by
      by_contra h
      have pos : 0 < q3 := lt_of_le_of_ne hq3 (Ne.symm h)
      have bad : 0 < q5 + p2*q3 := by positivity
      exact bad.ne' hzero
    have zq5 : q5 = 0 := by
      by_contra h
      have pos : 0 < q5 := lt_of_le_of_ne hq5 (Ne.symm h)
      have bad : 0 < q5 + p2*q3 := by positivity
      exact bad.ne' hzero
    simp only [zq3, zq5, add_zero, mul_zero, zero_add] at e3 e4 e6 e7 e8 e9 e11
    have contradiction : 0 < p2*q1 + p3*p1 := by positivity
    apply contradiction.ne'
    linear_combination
      (p3) * e1 +
      (1) * e3 +
      (- 1) * e4
  · have contradiction : 0 < q1*q3 + p2*q1 + p3*p1 := by positivity
    apply contradiction.ne'
    linear_combination
      (q3 + p3) * e1 +
      (1) * e3 +
      (- 1) * e4

set_option maxHeartbeats 60000000 in
private lemma pattern21 (p1 p2 p3 p4 p6 p8 q1 q3 q5 q11 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp4 : 0 < p4) (hp6 : 0 < p6)
    (hp8 : 0 < p8) (hq1 : 0 < q1) (hq3 : 0 ≤ q3) (hq5 : 0 ≤ q5) (hq11 : 0 ≤ q11)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (p1*q1 + p2))
    (e3 : Binary (q3 + p2*q1 + p3))
    (e4 : Binary (p1*q3 + p3*q1 + p4))
    (e5 : Binary (q5 + p2*q3 + p4*q1))
    (e6 : Binary (p1*q5 + p3*q3 + p6))
    (e7 : Binary (p2*q5 + p4*q3 + p6*q1))
    (e8 : Binary (p3*q5 + p8))
    (e9 : Binary (p4*q5 + p6*q3 + p8*q1))
    (e11 : Binary (q11 + p6*q5 + p8*q3 + q1)) : False := by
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
  have contradiction : 0 < 1818068*q1*q11 + 1276122*p1*q3^2*q5 + 666790*p3*q1*q3^2 + 83597*p3*p1*q3^2 +
      687390*p3*p2*q1*q3^2 + 417734*p3*p2*p1*q3^2 + 197730*p3*p2*q3^2 + 295824*p1^2*q1^2*q3 + 474252*p3*p1*q1^2*q3 +
      639596*p3^2*p1*q1*q3 + 687390*p4*p3*q1^2*q3 + 592086*p1^4*q3 + 432970*p3^2*p2*p1*q3 + 152668*p1^2*q1^3 +
      311492*p3*q1^4 + 663578*p3*p1*q1^3 + 66516*p3*p1^2*q1^2 + 638309*p3^2*q1^3 + 843581*p3^2*p1*q1^2 +
      38476*p4*p3*q1^3 + 39314*p6*p3*p1*q1^2 + 200520*p3*p1^3*q1 + 152416*p6*p1^3*q1 + 381346*p3^2*p1^2*q1 +
      11664*p4*p3*p1^2*q1 + 1321000*p6*p3*p1^2*q1 + 679032*p3^3*q1^2 + 1349168*p4*p3^2*p1*q1 + 462770*p6*p3*p1^3 +
      126958*p3*q3^3 := by positivity
  apply contradiction.ne'
  linear_combination
    (- 702534*q5 - 441780*q3 - 1573092*q1 + 544410*p1 + 177192*p2 + 68636*p3 - 332226*p4 + 313648*p6 + 636532*p8 -
        223476*p1*q5 - 273760*p2*q5 - 199072*p4*q5 - 146590*p1*q3 + 707364*p3*q3 - 197730*p8*q3 + 135250*p3*q1 +
        262096*p6*q1 + 671486*p8*q1 + 200520*p1^2 + 237166*p3*p1 - 347110*p4*p1 + 152416*p6*p1 - 90576*p3*p2 -
        3220*p4*p2 - 152416*p6*p2 + 670136*p3^2 + 512528*p6*p3 + 11664*p2^2*q5 - 244976*p1*q1*q3 - 48026*p3*q1*q3 +
        244976*p1^2*q3 + 194266*p2*p1*q3 - 197730*p4*p3*q3 + 66516*p3*q1^2 + 381346*p3^2*q1 - 200520*p4*p1^2 -
        152416*p6*p2*p1 + 462770*p6*p3*p1 + 11664*p3*p2*q1*q3 + 391566*p1^3*q3 - 237166*p4*p3*p1*q3 +
        311492*p3*q1^3 + 66516*p3*p1*q1^2 + 456403*p3^2*q1^2 + 381346*p3^2*p1*q1 + 11664*p4*p3*p1*q1 +
        383898*p6*p3*p1*q1 + 679032*p4*p3^2*q1 + 462770*p6*p3*p1^2) * e1 +
    (963126 + 200918*q5 + 64536*q3 + 325066*q1 - 188856*p1 + 162776*p2 - 253352*p3 + 68980*p4 - 426176*p6 -
        671486*p8 + 795862*q5^2 - 664058*q3*q5 + 98776*p2*q5 + 86329*p3*q5 - 48026*q3^2 - 27031*p3*q3 -
        285570*p4*q1 - 87112*p6*q1 - 146590*p3*p1 + 3220*p4*p1 - 162776*p8*p2 + 39436*p3*p1*q5 + 14396*p2*q3^2 +
        10254*p1*q1*q3 + 292346*p3*q1*q3 - 38476*p4*q1*q3 - 391566*p1^2*q3 - 5832*p3*p1*q3 - 8896*p4*p3*q3 +
        152668*p1*q1^2 + 113172*p8*q1^2 - 11664*p6*p1*q1 - 344584*p6*p3*q1 + 152416*p6*p1^2 + 237166*p6*p3*p1) * e2 +
    (- 688146 + 422684*q5 + 81664*q3 - 174440*p1 + 670136*p3 + 288790*p4 + 512528*p6 - 11664*p2*q5 - 204520*p1*q3 +
        103012*p4*q3 + 226344*p6*q3 - 152668*p1*q1 - 113172*p8*q1 + 187408*p6*p1 + 162776*p8*p1 + 113172*p3*q1*q5 -
        507360*p3*p1*q5 - 2732*p1*q3^2) * e3 +
    (265110 + 201788*q3 - 72200*p2 - 117118*p3 - 187408*p6 + 34954*p8 + 1149164*q3*q5 + 89626*p3*q5 + 2732*q3^2 +
        48026*q1*q3 + 86329*p3*q3 + 244976*q1^2 + 75057*p3*q1 - 87112*p4*q1 + 146590*p1^2 - 11664*p2*q1*q3 +
        285570*p1*q1^2 + 181906*p3*q1^2 + 38476*p4*q1^2 + 113172*p6*q1^2 + 5832*p3*p1*q1 - 11664*p4*p1*q1 +
        679032*p3^2*q1 - 171672*p4*p3*q1 + 200520*p1^3) * e4 +
    (- 78932 + 795862*q5 + 62422*q3 - 93328*q1 + 266466*p1 - 246729*p3 + 87112*p4 - 14396*p2*q3 + 197730*p3*q3 -
        94794*p3*q1 - 38476*p4*q1 - 226344*p6*q1 + 197300*p1^2 + 5832*p3*p1 + 11664*p4*p1 + 171672*p4*p3 +
        687390*p3*q1*q3 + 417734*p3*p1*q3 - 507360*p3^2*q1 + 670136*p3^2*p1) * e5 +
    (212592 + 22558*q1 + 26176*p1 + 273760*p2 + 187408*p4 - 795862*q1*q5 + 126958*q3^2 + 664058*q1*q3 -
        185888*p2*q1 - 86329*p3*q1 + 113172*p4*q1^2 - 11664*p2*p1*q1 - 39436*p3*p1*q1 + 507360*p3*p2*q1 -
        237166*p3*p2*p1) * e6 +
    (- 387566 - 795862*q5 - 105744*q3 - 148924*q1 - 87112*p2 - 583375*p3 + 87112*p1*q1 - 11664*p2*p1 - 39436*p3*p1 -
        162776*p3*p2 - 113172*p3*q1^2 + 11664*p1^2*q1 + 237166*p3*p1^2) * e7 +
    (- 197730*q3 + 207966*q1 - 473756*p1 + 508710*p2 - 34954*p4 - 1153864*q1*q3 + 304562*p3*q1 - 162776*p3*p1 +
        162776*p2^2) * e8 +
    (- 286184 - 353302*q3 - 558314*q1 - 226344*p3 - 113172*p1*q1^2) * e9 +
    (1818068*q1) * e11

set_option maxHeartbeats 60000000 in
private lemma pattern22 (p1 p2 p3 p5 p6 p8 q1 q3 q6 q11 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp5 : 0 < p5) (hp6 : 0 < p6)
    (hp8 : 0 < p8) (hq1 : 0 < q1) (hq3 : 0 ≤ q3) (hq6 : 0 ≤ q6) (hq11 : 0 ≤ q11)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (p1*q1 + p2))
    (e3 : Binary (q3 + p2*q1 + p3))
    (e4 : Binary (p1*q3 + p3*q1))
    (e5 : Binary (p2*q3 + p5))
    (e6 : Binary (q6 + p3*q3 + p5*q1 + p6))
    (e7 : Binary (p1*q6 + p6*q1))
    (e8 : Binary (p2*q6 + p5*q3 + p8))
    (e9 : Binary (p3*q6 + p6*q3 + p8*q1))
    (e11 : Binary (q11 + p5*q6 + p8*q3 + q1)) : False := by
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
  have contradiction : 0 < q1*q3 + p2*q1 + p3*p1 := by positivity
  apply contradiction.ne'
  linear_combination
    (q3 + p3) * e1 +
    (1) * e3 +
    (- 1) * e4

set_option maxHeartbeats 60000000 in
private lemma pattern23 (p1 p2 p3 p4 p5 p6 p8 q1 q3 q11 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp4 : 0 < p4) (hp5 : 0 < p5)
    (hp6 : 0 < p6) (hp8 : 0 < p8) (hq1 : 0 < q1) (hq3 : 0 ≤ q3) (hq11 : 0 ≤ q11)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (p1*q1 + p2))
    (e3 : Binary (q3 + p2*q1 + p3))
    (e4 : Binary (p1*q3 + p3*q1 + p4))
    (e5 : Binary (p2*q3 + p4*q1 + p5))
    (e6 : Binary (p3*q3 + p5*q1 + p6))
    (e7 : Binary (p4*q3 + p6*q1))
    (e8 : Binary (p5*q3 + p8))
    (e9 : Binary (p6*q3 + p8*q1))
    (e11 : Binary (q11 + p8*q3 + q1)) : False := by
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
  have contradiction : 0 < 76*q1*q11 + 80*q11 + 29*p1*q3^2 + 55*p1^2*q3^2 + 197*p3*p1*q3^2 + 14*p5*p1*q3^2 +
      55*p3*q1^2*q3 + p1^3*q3 + 397*p3^2*q1*q3 + 219*p5*p3*q1*q3 + 6*p5*p3*q3 + 10*p3*q1^3 + 21*p3*p1*q1^2 +
      55*p5*q1^3 + 10*p1^3*q1 + 43*p3*p1^2*q1 + 88*p5*p1^2*q1 + 181*p3*p2*p1*q1 + 38*p5*p2*q1^2 + 181*p3^2*p1*q1 +
      277*p5*p3*q1^2 + 77*p5*p3*p1*q1 + 130*p5^2*q1^2 + p5^2*p1*q1 + 5*p1^4 + 21*p3*p1^3 + 88*p5*p1^3 +
      181*p3^2*p1^2 + 3*p4*p3*p2*q1 + 39*p5*p4*p2*q1 + 3*p4*p3^2*q1 + 3*p4*p3^2*p1 + 39*p5*p4*p3 + 76*p3*q3^3 := by positivity
  apply contradiction.ne'
  linear_combination
    (- 80 - 10*q3 - 11*q1 + 11*p1 + 197*p3 - p4 + 87*p5 + 91*p6 + p8 - p2*q3 - 87*p3*q3 - 38*p5*q3 + 5*p1^2 -
        5*p2*p1 + 21*p3*p1 - p4*p1 + 88*p5*p1 + 55*p1*q3^2 - 76*p5*q3^2 + 21*p3*p1*q1 + 77*p5*p3*q1 + p5^2*q1 +
        5*p1^3 + 21*p3*p1^2 + 88*p5*p1^2 + 181*p3^2*p1 + 3*p4*p3^2) * e1 +
    (- 5*p1 + 3*p5 - 55*q3^2 - 10*q1*q3 + 3*p2*q3 - p6*q3 + 5*p1^2) * e2 +
    (21*q3 + 5*p1 + 3*p4 - 3*p8 - 3*p1*q3 + p5*q3 + 38*p5*q1 + 181*p3*p1 + 3*p4*p3 + 39*p5*p4) * e3 +
    (2 + 87*q3 + 39*p5 + 197*p3*q3 + 90*p5*q3 + 10*q1^2 + p6*q1 + p1^2) * e4 +
    (1 + 55*q3 - 10*q1 + p1 - 3*p2 - p6 + p3*q3) * e5 +
    (90 - 91*p1 + p5 + 76*q3^2 - p2*q3 + 55*q1^2 + 200*p3*q1 + 129*p5*q1) * e6 +
    (- 90 - 55*q1 - 200*p3 - 129*p5 - p3*q1) * e7 +
    (- 2 - 77*q3 - p1 + 3*p3) * e8 +
    (- 1 - 76*q3 + 3*p2) * e9 +
    (80 + 76*q1) * e11

set_option maxHeartbeats 60000000 in
private lemma pattern24 (p1 p2 p3 p7 p8 q1 q4 q5 q6 q11 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp7 : 0 < p7) (hp8 : 0 < p8)
    (hq1 : 0 < q1) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq11 : 0 ≤ q11)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (p1*q1 + p2))
    (e3 : Binary (p2*q1 + p3))
    (e4 : Binary (q4 + p3*q1))
    (e5 : Binary (q5 + p1*q4))
    (e6 : Binary (q6 + p1*q5 + p2*q4))
    (e7 : Binary (p1*q6 + p2*q5 + p3*q4 + p7))
    (e8 : Binary (p2*q6 + p3*q5 + p7*q1 + p8))
    (e9 : Binary (p3*q6 + p8*q1))
    (e11 : Binary (q11 + p7*q4 + q1)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e7 := one e7 (by positivity)
  have e8 := one e8 (by positivity)
  have e9 := one e9 (by positivity)
  have e11 := one e11 (by positivity)
  rcases e5 with hzero | e5
  · have zq4 : q4 = 0 := by
      by_contra h
      have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
      have bad : 0 < q5 + p1*q4 := by positivity
      exact bad.ne' hzero
    have zq5 : q5 = 0 := by
      by_contra h
      have pos : 0 < q5 := lt_of_le_of_ne hq5 (Ne.symm h)
      have bad : 0 < q5 + p1*q4 := by positivity
      exact bad.ne' hzero
    simp only [zq4, zq5, add_zero, mul_zero, zero_add] at e4 e6 e7 e8 e11
    rcases e6 with hzero | e6
    · have zq6 : q6 = 0 := by
        by_contra h
        have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
        have bad : 0 < q6 := by positivity
        exact bad.ne' hzero
      simp only [zq6, mul_zero, zero_add] at e7 e8 e9
      have contradiction : 0 < p2*q1 + p3*p1 := by positivity
      apply contradiction.ne'
      linear_combination
        (p3) * e1 +
        (1) * e3 +
        (- 1) * e4
    · have contradiction : 0 < p2*q1 + p3*p1 := by positivity
      apply contradiction.ne'
      linear_combination
        (p3) * e1 +
        (1) * e3 +
        (- 1) * e4
  · rcases e6 with hzero | e6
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
      simp only [zq4, zq5, zq6, add_zero, mul_zero, zero_add] at e4 e5 e7 e8 e9 e11
      norm_num at e5
    · have contradiction : 0 < 2*p7*q1 + p8*p1 + p2*q1*q6 + p3*q1*q4 + p3*p1*q1 := by positivity
      apply contradiction.ne'
      linear_combination
        (1 + p8) * e1 +
        (- q6) * e2 +
        (q6 - q5) * e3 +
        (p1) * e4 +
        (- 1) * e5 +
        (q1) * e7 +
        (1) * e8 +
        (- 1) * e9

set_option maxHeartbeats 60000000 in
private lemma pattern25 (p1 p2 p3 p4 p7 p8 q1 q4 q5 q11 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp4 : 0 < p4) (hp7 : 0 < p7)
    (hp8 : 0 < p8) (hq1 : 0 < q1) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq11 : 0 ≤ q11)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (p1*q1 + p2))
    (e3 : Binary (p2*q1 + p3))
    (e4 : Binary (q4 + p3*q1 + p4))
    (e5 : Binary (q5 + p1*q4 + p4*q1))
    (e6 : Binary (p1*q5 + p2*q4))
    (e7 : Binary (p2*q5 + p3*q4 + p7))
    (e8 : Binary (p3*q5 + p4*q4 + p7*q1 + p8))
    (e9 : Binary (p4*q5 + p8*q1))
    (e11 : Binary (q11 + p7*q4 + q1)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e5 := one e5 (by positivity)
  have e7 := one e7 (by positivity)
  have e8 := one e8 (by positivity)
  have e9 := one e9 (by positivity)
  have e11 := one e11 (by positivity)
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
    simp only [zq4, zq5, add_zero, mul_zero, zero_add] at e4 e5 e7 e8 e9 e11
    have contradiction : 0 < p3*q1 + p4*p1 := by positivity
    apply contradiction.ne'
    linear_combination
      (p4) * e1 +
      (1) * e4 +
      (- 1) * e5
  · have contradiction : 0 < p3*q1 + p3*q1*q5 + p1*q1*q4 + p1^2*q4 + p4*q1*q4 + p4*p1*q4 + p4*p1*q1 + p7*q1^2 + p4^2*q1 := by positivity
    apply contradiction.ne'
    linear_combination
      (1) * e1 +
      (q4) * e2 +
      (1) * e4 +
      (p1 + p4) * e5 +
      (- 1) * e6 +
      (q1) * e8 +
      (- 1) * e9

set_option maxHeartbeats 60000000 in
private lemma pattern26 (p1 p2 p3 p5 p7 p8 q1 q4 q6 q11 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp5 : 0 < p5) (hp7 : 0 < p7)
    (hp8 : 0 < p8) (hq1 : 0 < q1) (hq4 : 0 ≤ q4) (hq6 : 0 ≤ q6) (hq11 : 0 ≤ q11)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (p1*q1 + p2))
    (e3 : Binary (p2*q1 + p3))
    (e4 : Binary (q4 + p3*q1))
    (e5 : Binary (p1*q4 + p5))
    (e6 : Binary (q6 + p2*q4 + p5*q1))
    (e7 : Binary (p1*q6 + p3*q4 + p7))
    (e8 : Binary (p2*q6 + p7*q1 + p8))
    (e9 : Binary (p3*q6 + p5*q4 + p8*q1))
    (e11 : Binary (q11 + p5*q6 + p7*q4 + q1)) : False := by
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
  have contradiction : 0 < 10*p1^2*q1*q6 + 11*p7*q1^3 + 7*p7*p1^3 + 269*q1^4*q6 + 127*p1^3*q1*q6 + 194*p1*q1^4 +
      153*p1^2*q1^3 + 57*p5*p1*q1^3 + 46*p3^2*q1^3 + 48*p1^4*q1 + 48*p1^5 + 44*p3*p1^4 + 118*p3^2*p1^3 := by positivity
  apply contradiction.ne'
  linear_combination
    (90 + 138*q1 - 7*p1 - 26*p2 + 30*p3 - 88*p5 - 92*p7 + 69*p8 + 59*q1*q6 - 119*q4^2 + 37*q1*q4 + 87*p3*q4 +
        11*p5*q4 + 4*q1^2 - 13*p7*q1 + 4*p1^2 - 6*p3*p1 - 44*p5*p1 + 7*p7*p1 + 11*p8*p1 + 24*p3*p2 - 98*p5*p3 +
        269*q1^2*q6 + 103*p2*q1*q6 - 112*p2*p1*q6 - 48*q1*q4^2 + 48*p1^3 + 44*p3*p1^2 + 7*p7*p1^2 + 70*p3^2*p1 +
        20*p3^2*p2 + 269*q1^3*q6 + 153*p1*q1^3 + 48*p1^4 + 44*p3*p1^3 + 118*p3^2*p1^2) * e1 +
    (- 121 - 69*q6 - 12*q4 - 4*q1 + 4*p3 - 3*p5 + 54*p7 - 152*q1*q6 - 91*q1*q4 + 153*q1^2 - 48*p1^2 - 24*p3*p1 -
        24*p5*p1 + 20*p3^2 - 221*q1^2*q6 + 123*p1^2*q6 - 11*q1^2*q4 - 2*p3*p1*q4 + 41*q1^3 + 57*p5*q1^2 - 20*p3^2*p1) * e2 +
    (30 + 125*q6 + 125*q4 - 153*q1 + 20*p3 + 59*q1*q6 + 9*p1*q6 + 22*q1*q4 - 41*q1^2 - 57*p5*q1 + 50*p3*p1 + 48*p3*p1^2) * e3 +
    (113 - 119*q4 + 87*q1 - 44*p2 + 91*p5 + 71*q1*q4 - 20*p1^2 - 50*p2*p1 - 90*p3*p1 - 20*p3*p2 + 48*q1^2*q4 +
        46*p3*q1^2 - 44*p1^3 - 48*p2*p1^2 - 98*p3*p1^2) * e4 +
    (119*q4 - 25*q1 + 20*p1 + 3*p2 - 98*p3 + 48*q1*q4 + 91*q1^2 - 10*p3*q1 + 44*p1^2 + 24*p2*p1 + 98*p3*p1 +
        11*q1^3 - 2*p3*p1*q1) * e5 +
    (56 - 34*q1 + 47*p1 + 74*p3 - 11*q1^2 + 24*p1^2 + 2*p3*p1) * e6 +
    (- 38 + 10*q1 + 99*p1 - 54*p2 - 117*q1^2 + 10*p1*q1 - 48*q1^3 + 4*p1^2*q1) * e7 +
    (69 + 130*q1 - 58*p1 + 59*q1^2 - 11*p1^2) * e8 +
    (- 199 - 59*q1 - 11*p1) * e9

set_option maxHeartbeats 60000000 in
private lemma pattern27 (p1 p2 p3 p4 p5 p7 p8 q1 q4 q11 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp4 : 0 < p4) (hp5 : 0 < p5)
    (hp7 : 0 < p7) (hp8 : 0 < p8) (hq1 : 0 < q1) (hq4 : 0 ≤ q4) (hq11 : 0 ≤ q11)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (p1*q1 + p2))
    (e3 : Binary (p2*q1 + p3))
    (e4 : Binary (q4 + p3*q1 + p4))
    (e5 : Binary (p1*q4 + p4*q1 + p5))
    (e6 : Binary (p2*q4 + p5*q1))
    (e7 : Binary (p3*q4 + p7))
    (e8 : Binary (p4*q4 + p7*q1 + p8))
    (e9 : Binary (p5*q4 + p8*q1))
    (e11 : Binary (q11 + p7*q4 + q1)) : False := by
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
  have contradiction : 0 < 20*q1*q11 + 76*q11 + 229*p4*q1*q4 + 304*p4*p1*q1 + 166*p8*p1^2 + 201*p4*p3*q1 +
      130*p4*p3*p1 + 223*p4^2*p1 + 85*p5*p4*p1 + 147*p1^2*q4^2 + 15*p4*q1^2*q4 + 781*p4*p1*q1*q4 + 2*p3*p1^2*q4 +
      96*p4*p3*q4 + 55*p4*q1^3 + 130*p4*p2*p1*q1 + 201*p3^2*q1^2 + 225*p4*p3*p1*q1 + 443*p4^2*q1^2 + 4*p1^4 +
      10*p8*p1^3 + 319*p4*p3*p2*q1 + 311*p4^2*p2 + 10*p5*p4*p3 := by positivity
  apply contradiction.ne'
  linear_combination
    (- 277 - 12*q4 + 7*q1 + 8*p2 - 2*p3 + 371*p4 + 13*p5 + 244*p8 - 28*q4^2 - 3*p1*q4 + 13*p5*q4 - 10*p7*q4 +
        4*p1^2 + 4*p2*p1 + 176*p8*p1 + 10*p8*p2 - 2*p5*p3 + 69*p5*p4 - 43*p2*q4^2 + 10*p7*p3*q1 + 4*p1^3 + 10*p8*p1^2) * e1 +
    (71 + 3*q4 - 4*p1 + 18*p3 + 301*p4 - 15*q4^2 - 55*q1*q4 + 67*p3*q4 + 191*p4*q4 - 43*p5*q4 - 4*p1^2 - 10*p8*p1 -
        8*p5*p3 - 10*p7*p3) * e2 +
    (- 8 + 110*q4 - 4*p1 - 10*p3 - 10*p7 - 53*p8 + 43*q4^2 + 130*p4*p1) * e3 +
    (203 - 18*p1 + 10*p2 + 69*p5 - 43*p7 + 28*q1*q4 - 145*p1*q4 + 201*p3*q1 - 10*p7*q1 + 223*p4*p1 + 16*p5*p1 +
        311*p4*p2 + 10*p5*p3) * e4 +
    (72 + 173*q4 + 3*p1 + 10*p7 + 15*q1*q4 + 147*p1*q4 + 55*q1^2 + 443*p4*q1 + 2*p3*p1 + 8*p3*p2) * e5 +
    (- 13 - 28*q4 - 55*q1 - 67*p3 - 512*p4 + 43*p1*q4 - 8*p3*p1 - 10*p3^2) * e6 +
    (- 43 - 43*q4 - 201*q1 + 43*p4 - 10*p5 - 28*q1^2 + 78*p1*q1 + 10*p3*p2) * e7 +
    (191 + 28*q1 - 78*p1 + 10*p2 + 53*p3) * e8 +
    (- 272 - 176*p1 + 43*p2) * e9 +
    (76 + 20*q1) * e11

set_option maxHeartbeats 60000000 in
private lemma pattern28 (p1 p2 p3 p6 p7 p8 q1 q5 q6 q11 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp6 : 0 < p6) (hp7 : 0 < p7)
    (hp8 : 0 < p8) (hq1 : 0 < q1) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq11 : 0 ≤ q11)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (p1*q1 + p2))
    (e3 : Binary (p2*q1 + p3))
    (e4 : Binary (p3*q1))
    (e5 : Binary (q5))
    (e6 : Binary (q6 + p1*q5 + p6))
    (e7 : Binary (p1*q6 + p2*q5 + p6*q1 + p7))
    (e8 : Binary (p2*q6 + p3*q5 + p7*q1 + p8))
    (e9 : Binary (p3*q6 + p8*q1))
    (e11 : Binary (q11 + p6*q5 + q1)) : False := by
  have e1 := one e1 (by positivity)
  have e2 := one e2 (by positivity)
  have e3 := one e3 (by positivity)
  have e4 := one e4 (by positivity)
  have e6 := one e6 (by positivity)
  have e7 := one e7 (by positivity)
  have e8 := one e8 (by positivity)
  have e9 := one e9 (by positivity)
  have e11 := one e11 (by positivity)
  rcases e5 with hzero | e5
  · have zq5 : q5 = 0 := by
      by_contra h
      have pos : 0 < q5 := lt_of_le_of_ne hq5 (Ne.symm h)
      have bad : 0 < q5 := by positivity
      exact bad.ne' hzero
    simp only [zq5, add_zero, mul_zero] at e6 e7 e8 e11
    have contradiction : 0 < p2*q1 + p3*p1 := by positivity
    apply contradiction.ne'
    linear_combination
      (p3) * e1 +
      (1) * e3 +
      (- 1) * e4
  · have contradiction : 0 < p2*q1 + p3*p1 := by positivity
    apply contradiction.ne'
    linear_combination
      (p3) * e1 +
      (1) * e3 +
      (- 1) * e4

set_option maxHeartbeats 60000000 in
private lemma pattern29 (p1 p2 p3 p4 p6 p7 p8 q1 q5 q11 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp4 : 0 < p4) (hp6 : 0 < p6)
    (hp7 : 0 < p7) (hp8 : 0 < p8) (hq1 : 0 < q1) (hq5 : 0 ≤ q5) (hq11 : 0 ≤ q11)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (p1*q1 + p2))
    (e3 : Binary (p2*q1 + p3))
    (e4 : Binary (p3*q1 + p4))
    (e5 : Binary (q5 + p4*q1))
    (e6 : Binary (p1*q5 + p6))
    (e7 : Binary (p2*q5 + p6*q1 + p7))
    (e8 : Binary (p3*q5 + p7*q1 + p8))
    (e9 : Binary (p4*q5 + p8*q1))
    (e11 : Binary (q11 + p6*q5 + q1)) : False := by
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
  have contradiction : 0 < 2*p8*p1^2 + 2*p7*q1^3 + 4*p7*p1*q1^2 + 3*p7*p1^2*q1 := by positivity
  apply contradiction.ne'
  linear_combination
    (q5 - q1 + p1 + p8 - p3*q5 + 2*p7*q1 + p8*p1 - p3*p1*q5 + 2*p7*q1^2 + 2*p7*p1*q1) * e1 +
    (q1*q5) * e2 +
    (- 2*q5) * e3 +
    (q5 + p1*q5) * e4 +
    (- q1^2) * e6 +
    (q1) * e7 +
    (1 + p1^2) * e8 +
    (- 1 - p1) * e9

set_option maxHeartbeats 60000000 in
private lemma pattern30 (p1 p2 p3 p5 p6 p7 p8 q1 q6 q11 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp5 : 0 < p5) (hp6 : 0 < p6)
    (hp7 : 0 < p7) (hp8 : 0 < p8) (hq1 : 0 < q1) (hq6 : 0 ≤ q6) (hq11 : 0 ≤ q11)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (p1*q1 + p2))
    (e3 : Binary (p2*q1 + p3))
    (e4 : Binary (p3*q1))
    (e5 : Binary (p5))
    (e6 : Binary (q6 + p5*q1 + p6))
    (e7 : Binary (p1*q6 + p6*q1 + p7))
    (e8 : Binary (p2*q6 + p7*q1 + p8))
    (e9 : Binary (p3*q6 + p8*q1))
    (e11 : Binary (q11 + p5*q6 + q1)) : False := by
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
  have contradiction : 0 < p2*q1 + p3*p1 := by positivity
  apply contradiction.ne'
  linear_combination
    (p3) * e1 +
    (1) * e3 +
    (- 1) * e4

set_option maxHeartbeats 60000000 in
private lemma pattern31 (p1 p2 p3 p4 p5 p6 p7 p8 q1 q11 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp4 : 0 < p4) (hp5 : 0 < p5)
    (hp6 : 0 < p6) (hp7 : 0 < p7) (hp8 : 0 < p8) (hq1 : 0 < q1) (hq11 : 0 ≤ q11)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (p1*q1 + p2))
    (e3 : Binary (p2*q1 + p3))
    (e4 : Binary (p3*q1 + p4))
    (e5 : Binary (p4*q1 + p5))
    (e6 : Binary (p5*q1 + p6))
    (e7 : Binary (p6*q1 + p7))
    (e8 : Binary (p7*q1 + p8))
    (e9 : Binary (p8*q1))
    (e11 : Binary (q11 + q1)) : False := by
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
  have contradiction : 0 < p7*q1 + p8*p1 := by positivity
  apply contradiction.ne'
  linear_combination
    (p8) * e1 +
    (1) * e8 +
    (- 1) * e9

set_option maxHeartbeats 60000000 in
private lemma pattern8 (p1 p2 p3 p7 q1 q2 q4 q5 q6 q11 q12 q13 q14 q15 q16 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp7 : 0 < p7) (hq1 : 0 < q1)
    (hq2 : 0 ≤ q2) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq11 : 0 ≤ q11)
    (hq12 : 0 ≤ q12) (hq13 : 0 ≤ q13) (hq14 : 0 ≤ q14) (hq15 : 0 ≤ q15) (hq16 : 0 ≤ q16)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (q2 + p1*q1 + p2))
    (e3 : Binary (p1*q2 + p2*q1 + p3))
    (e4 : Binary (q4 + p2*q2 + p3*q1))
    (e5 : Binary (q5 + p1*q4 + p3*q2))
    (e6 : Binary (q6 + p1*q5 + p2*q4))
    (e7 : Binary (p1*q6 + p2*q5 + p3*q4 + p7))
    (e8 : Binary (p2*q6 + p3*q5 + p7*q1))
    (e9 : Binary (p3*q6 + p7*q2))
    (e11 : Binary (q11 + p7*q4 + q1))
    (e12 : Binary (q12 + p1*q11 + p7*q5 + q2))
    (e13 : Binary (q13 + p1*q12 + p2*q11 + p7*q6))
    (e14 : Binary (q14 + p1*q13 + p2*q12 + p3*q11 + q4))
    (e15 : Binary (q15 + p1*q14 + p2*q13 + p3*q12 + q5))
    (e16 : Binary (q16 + p1*q15 + p2*q14 + p3*q13 + q6)) : False := by
  rcases eq_or_lt_of_le hq2 with zz | hq2
  · have zq2 := zz.symm
    simp only [zq2, add_zero, mul_zero, zero_add] at e2 e3 e4 e5 e9
    have e1 := one e1 (by positivity)
    have e2 := one e2 (by positivity)
    have e3 := one e3 (by positivity)
    have e4 := one e4 (by positivity)
    have e7 := one e7 (by positivity)
    have e8 := one e8 (by positivity)
    have e11 := one e11 (by positivity)
    rcases e5 with hzero | e5
    · have zq4 : q4 = 0 := by
        by_contra h
        have pos : 0 < q4 := lt_of_le_of_ne hq4 (Ne.symm h)
        have bad : 0 < q5 + p1*q4 := by positivity
        exact bad.ne' hzero
      have zq5 : q5 = 0 := by
        by_contra h
        have pos : 0 < q5 := lt_of_le_of_ne hq5 (Ne.symm h)
        have bad : 0 < q5 + p1*q4 := by positivity
        exact bad.ne' hzero
      simp only [zq4, zq5, add_zero, mul_zero, zero_add] at e4 e6 e7 e8 e11
      rcases e6 with hzero | e6
      · have zq6 : q6 = 0 := by
          by_contra h
          have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
          have bad : 0 < q6 := by positivity
          exact bad.ne' hzero
        simp only [zq6, mul_zero, zero_add] at e7 e8 e9
        have contradiction : 0 < p2*q1 + p3*p1 := by positivity
        apply contradiction.ne'
        linear_combination
          (p3) * e1 +
          (1) * e3 +
          (- 1) * e4
      · rcases e9 with hzero | e9
        · have zq6 : q6 = 0 := by
            by_contra h
            have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
            have bad : 0 < p3*q6 := by positivity
            exact bad.ne' hzero
          simp only [zq6, mul_zero, zero_add] at e6 e7 e8
          norm_num at e6
        · have contradiction : 0 < p2*q1 + p3*p1 := by positivity
          apply contradiction.ne'
          linear_combination
            (p3) * e1 +
            (1) * e3 +
            (- 1) * e4
    · rcases e6 with hzero | e6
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
        simp only [zq4, zq5, zq6, add_zero, mul_zero, zero_add] at e4 e5 e7 e8 e9 e11
        norm_num at e5
      · rcases e9 with hzero | e9
        · have zq6 : q6 = 0 := by
            by_contra h
            have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
            have bad : 0 < p3*q6 := by positivity
            exact bad.ne' hzero
          simp only [zq6, mul_zero, zero_add] at e6 e7 e8
          have contradiction : 0 < p7*q1^2 + 2*p7*p1*q1 + p7*p1^2 := by positivity
          apply contradiction.ne'
          linear_combination
            (q5 + p7 + p7*q1 + p7*p1) * e1 +
            (- q5 + q4) * e2 +
            (- q4) * e3 +
            (- q1) * e5 +
            (- 1 + q1) * e6 +
            (1) * e7
        · have contradiction : 0 < p2*q1 + p3*p1*q5 + p3*p2*q4 := by positivity
          apply contradiction.ne'
          linear_combination
            (1) * e3 +
            (p3) * e6 +
            (- 1) * e9
  rcases eq_or_lt_of_le hq4 with zz | hq4
  · have zq4 := zz.symm
    simp only [zq4, add_zero, mul_zero, zero_add] at e4 e5 e6 e7 e11
    have e1 := one e1 (by positivity)
    have e2 := one e2 (by positivity)
    have e3 := one e3 (by positivity)
    have e4 := one e4 (by positivity)
    have e5 := one e5 (by positivity)
    have e7 := one e7 (by positivity)
    have e8 := one e8 (by positivity)
    have e9 := one e9 (by positivity)
    have e11 := one e11 (by positivity)
    rcases e6 with hzero | e6
    · have zq5 : q5 = 0 := by
        by_contra h
        have pos : 0 < q5 := lt_of_le_of_ne hq5 (Ne.symm h)
        have bad : 0 < q6 + p1*q5 := by positivity
        exact bad.ne' hzero
      have zq6 : q6 = 0 := by
        by_contra h
        have pos : 0 < q6 := lt_of_le_of_ne hq6 (Ne.symm h)
        have bad : 0 < q6 + p1*q5 := by positivity
        exact bad.ne' hzero
      simp only [zq5, zq6, add_zero, mul_zero, zero_add] at e5 e7 e8 e9
      have contradiction : 0 < p1*q1 + p2 := by positivity
      apply contradiction.ne'
      linear_combination
        (1) * e2 +
        (q2) * e7 +
        (- 1) * e9
    · have contradiction : 0 < p1*q2 + p1*q1*q2 + p1^2*q1 + p2^2 := by positivity
      apply contradiction.ne'
      linear_combination
        (1 - p2 - p2*q1) * e1 +
        (p1 + p2) * e2 +
        (q1) * e3 +
        (- 1) * e4
  rcases eq_or_lt_of_le hq5 with zz | hq5
  · have zq5 := zz.symm
    simp only [zq5, add_zero, mul_zero, zero_add] at e5 e6 e7 e8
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
    have contradiction : 0 < p1*q1 + p1*q1*q6 + p3*q1*q4 + p1*q2^2 + p2*q1*q2 + p2*p1*q2 + p3*p1*q1 + p2^2*q4 := by positivity
    apply contradiction.ne'
    linear_combination
      (1) * e1 +
      (1) * e2 +
      (q2) * e3 +
      (p1) * e4 +
      (- 1) * e5 +
      (p2) * e6 +
      (q1) * e7 +
      (- 1) * e8
  rcases eq_or_lt_of_le hq6 with zz | hq6
  · have zq6 := zz.symm
    simp only [zq6, mul_zero, zero_add] at e6 e7 e8 e9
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
    have contradiction : 0 < p1*q1 + p2 + p2*q2*q5 + p3*q2*q4 := by positivity
    apply contradiction.ne'
    linear_combination
      (1) * e2 +
      (q2) * e7 +
      (- 1) * e9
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
  have e12 := one e12 (by positivity)
  have e13 := one e13 (by positivity)
  have e14 := one e14 (by positivity)
  have e15 := one e15 (by positivity)
  have e16 := one e16 (by positivity)
  have contradiction : 0 < 272253254113*q1*q16 + 1165296103162*q16 + 1037233268783*p1*q15 + 175993306181*p1*q1*q15 +
      257566254007*p1^2*q14 + 203231374477*p2*q1*q14 + 16528359765*p2*p1*q14 + 531432396151*p2*q14 +
      38668797281*q1^2*q12 + 218415557575*p2*q1*q12 + 1013766579301*p1*q2*q11 + 227779768719*p1^2*q11 +
      66113439060*p1^2*q1*q14 + 20670788430*p1*q1^2*q13 + 56265527266*p1^3*q13 + 438760902951*p1^2*q2*q12 +
      145845027227*p2*q1*q2*q12 + 285873173302*p2*p1*q2*q12 + 175504209945*p2*q2*q12 + 349076401704*p3*q1^2*q12 +
      93351507356*p2^2*q1*q12 + 1289642531909*q2^2*q11 + 1330363760108*p1*q1*q2*q11 + 147806453482*p1^2*q2*q11 +
      652886403769*p2*p1*q2*q11 + 145845027227*p3*q1*q2*q11 + 142936586651*p3*p1*q2*q11 + 1317839650405*p3*q2*q11 +
      531447577325*p1^2*q1*q11 + 250280779481*p2*q1^2*q11 + 152911252451*p3*p1^2*q11 + 141443935120*p2^2*q1*q11 +
      5530813400*p1^2*q6^2 + 1462258976736*p2*p1*q6^2 + 43711399486*p1*q4^2*q6 + 750837609110*p1*q2*q4*q6 +
      1719237814995*p1^2*q2*q6 + 444457874282*p2*p1*q1*q6 + 121128390191*p7*p1^2*q6 + 19453418772*p2^2*q1*q6 +
      20855828118*p7*p2*p1*q6 + 30937600253*p1^2*q5^2 + 92726204306*p2*q1*q5^2 + 12968945848*p1^2*q4*q5 +
      10341398902*p2*p1*q4*q5 + 2128863581070*p3*p1*q4*q5 + 2327051607684*p2*p1*q2*q5 + 283959658736*p1^3*q5 +
      662550178088*p2*p1^2*q5 + 22360411318*p3*p1^2*q5 + 119166963936*p7*p1^2*q5 + 1173805429165*p2^2*q1*q5 +
      1295339191359*p2^2*p1*q5 + 101796243018*p7*p2*p1*q5 + 69696125593*q1*q4^3 + 38906837544*p1*q2*q4^2 +
      638524673027*p1*q1*q4^2 + 4033388256*p1^2*q4^2 + 177630876059*p3*p1*q2*q4 + 996044249346*p1^2*q1*q4 +
      550845147861*p7*p1*q1*q4 + 118322114214*p2*p1^2*q4 + 993825267132*p2^2*p1*q4 + 22360411318*p3*p2*p1*q4 +
      59014606446*p7*p2*p1*q4 + 141468899483*p1^2*q1*q2 + 846901685194*p2^2*q1*q2 + 310508827765*p2^2*p1*q2 +
      1017986890215*p1^3*q1 + 82150568605*p7*p1^2*q1 + 438108468344*p7*p2*p1*q1 + 414456141806*p7*p2*p1^2 +
      389262622113*p7^2*p1^2 + 44448039505*p3*p2^2*q1 + 586456550256*p7*p2^2*q1 + 586456550256*p7*p2^2*p1 +
      16528359765*p7^2*p2*p1 + 142936586651*p2^2*q2*q11 + 78425352824*p2*q2*q5*q6 + 27654067000*p2*q2*q4*q6 +
      472658996192*p2*q2*q4*q5 + 12968945848*p2^2*q2*q5 + 425992949312*p3*q2*q4^2 + 5530813400*p3*p2*q4*q5 +
      5530813400*p2*q4^3 + 2128863581070*p3*p2*q4^2 + 1295339191359*p2^3*q4 + 562804223718*p3*p2^2*q4 +
      20596201351*p3^2*p2*q4 + 438534565762*p7*p3*p2*q4 + 558999101484*p2^2*q5*q6 + 281402111859*p2^3*q5 +
      640974107546*p7*p2^2*q5 + 142936586651*p7*p2^2*q6 + 142936586651*p2^3*q11 := by positivity
  apply contradiction.ne'
  linear_combination
    (- 1237333112152 - 329363561120*q15 + 345891920885*q14 + 7340757459*q12 + 123456514375*q6 - 10126693783*q5 +
        276438340886*q4 - 1071347886168*q2 - 117404698102*q1 + 1260874409354*p1 - 898427196416*p2 +
        1013038411390*p3 + 228738981593*p7 - 145845027227*q1*q15 - 20670788430*q2*q13 + 305309973643*p2*q13 -
        16528359765*p3*q13 + 43711399486*q2*q12 + 38668797281*q1*q12 + 145845027227*p1*q12 + 282269362587*p3*q12 -
        254093777982*p2*q11 + 92726204306*q6^2 + 51875783392*q4*q6 - 118322114214*p1*q6 - 12968945848*q5^2 -
        145845027227*q1*q5 - 76741465512*p2*q5 + 139058980839*p7*q5 - 145845027227*q2*q4 - 122136752310*q2^2 -
        33401694015*p2*q1 - 241456168631*p3*q1 - 72768933933*p7*q1 - 1017986890215*p2*p1 + 381319684980*p7*p2 +
        241456168631*p7^2 + 203231374477*p3*q1*q12 - 142936586651*p2^2*q12 - 343252411649*p2^2*q11 +
        16528359765*p3*p2*q11 + 5530813400*p1*q6^2 + 122136752310*p2*q6^2 - 92726204306*p2*q4*q6 -
        26678063291*p7*p1*q6 + 20596201351*p3^2*q6 - 5530813400*p3*q5^2 + 76741465512*p1^2*q5 - 20596201351*p3^2*q5 +
        69696125593*q4^3 + 638524673027*p1*q4^2 + 69696125593*p7*q1*q4 + 331275089044*p2^2*q4 +
        35678207313*p7*p2*q4 + 310508827765*p2^2*q2 + 33056719530*p7^2*q2 + 49014111779*p7*p1*q1 +
        414456141806*p7*p2*p1 + 389262622113*p7^2*p1 + 586456550256*p7*p2^2 + 16528359765*p7^2*p2) * e1 +
    (- 788319117496 + 49585079295*q15 - 183518533893*q14 + 491736948112*q13 - 95017793024*q12 - 31328039822*q11 +
        188697656854*q6 - 69079901328*q2 + 20596201351*p1 + 2165206039248*p2 + 465389163959*p3 + 881820081544*p7 -
        145845027227*q1*q14 + 66113439060*p1*q14 + 20670788430*q1*q13 - 93351507356*p2*q13 - 92109352448*p2*q12 -
        93351507356*p3*q12 + 1123794380113*q2*q11 + 495769370012*p1*q11 - 389262622113*p2*q11 + 525113044006*p3*q11 -
        22123253600*q6^2 + 92726204306*q5*q6 + 69696125593*q4*q6 + 48743428872*p1*q6 - 414901029276*p2*q6 +
        19453418772*p3*q6 - 512988891020*p7*q6 + 51875783392*q4*q5 - 76741465512*p1*q5 - 85288071858*p3*q5 +
        391324635373*p1*q4 - 331275089044*p3*q4 + 553279025223*p7*q4 + 122136752310*p1*q2 - 68326756544*p3*q2 -
        19332147173*p2*q1 + 206821834052*p7*q1 + 1017986890215*p1^2 + 33136456826*p7*p1 + 305054438397*p7*p2 -
        44448039505*p3^2 - 224927808866*p7^2) * e2 +
    (1498149892089 - 16528359765*q14 - 509499295966*q13 + 468696337056*q12 + 379268016779*q11 - 72768933933*q6 +
        147117008152*q5 + 365523079390*q4 + 33401694015*q1 - 1017986890215*p1 - 26678063291*p2 - 40380197919*p3 +
        84217447827*p7 - 145845027227*q1*q13 + 92109352448*p1*q12 + 142936586651*p2*q12 + 250280779481*q1*q11 +
        147806453482*p1*q11 + 484696346769*p2*q11 - 122136752310*q6^2 - 16592440200*q5*q6 + 255148534205*q4*q6 -
        25937891696*q2*q6 + 907115654165*p1*q6 + 19453418772*p2*q6 + 92726204306*q5^2 + 69696125593*q4*q5 +
        48743428872*p1*q5 + 965726233941*p2*q5 - 12968945848*p3*q5 + 64844729240*q4^2 - 331275089044*p2*q4 +
        536392857429*p2*q2 + 19332147173*p1*q1 + 44448039505*p3*p2 - 16528359765*p7^2) * e3 +
    (- 1346746491574 + 206821834052*q6 - 72768933933*q5 + 70375542640*q4 - 84095028500*q2 - 95458689019*p1 -
        89009111150*p2 + 16528359765*p3 + 7627255503*p7 - 262556522003*p1*q11 - 43711399486*q5*q6 -
        5530813400*q4*q6 + 12968945848*q1*q6 - 19453418772*p1*q6 - 92726204306*p3*q6 + 5530813400*q5^2 +
        69696125593*q4*q5 - 25937891696*q2*q5 + 341124017689*p1*q5 + 12968945848*p2*q5 + 20596201351*p3*q5 +
        262556522003*p7*q5 + 69696125593*q4^2 + 380018517916*p1*q4 - 208079195224*p2*q4 - 536392857429*p1*q2 +
        44448039505*p3*p1) * e4 +
    (- 44127783349 + 262556522003*q11 + 32422364620*q6 + 85288071858*q5 + 258506155111*q4 - 74609830107*q2 -
        56265527266*p1 - 468066100885*p2 + 44448039505*p3 + 43711399486*q4*q6 + 92726204306*p2*q6 -
        5530813400*q4*q5 + 12968945848*q1*q5 + 12968945848*p1*q5 - 20596201351*p2*q5 - 69696125593*q4^2 -
        25937891696*q2*q4 - 634491284771*p1*q4 + 604719613973*p1*q1 - 72130002955*p7*q1 - 88896079010*p2*p1 +
        20596201351*p7*p1) * e5 +
    (- 51533801604*q6 + 208079195224*q4 - 70375542640*q2 - 458874586746*q1 + 76741465512*p1 + 331275089044*p2 +
        662550178088*p3 - 408031152260*p7 + 22123253600*q2*q6 - 92726204306*q1*q6 - 558999101484*p3*q6 -
        92726204306*q2*q5 + 30937600253*p1*q5 + 5530813400*p3*q5 + 5530813400*q4^2 - 69696125593*q2*q4 -
        64844729240*q1*q4 + 2128863581070*p3*q4 - 48743428872*p1*q2 + 208079195224*p2*q2 + 222124021458*p7*q2 -
        35678207313*p7*q1 + 207218193224*p1^2 + 662550178088*p2*p1 + 22360411318*p3*p1 + 119166963936*p7*p1 +
        1295339191359*p2^2 + 281402111859*p3*p2 - 46010210464*p7*p2 + 20596201351*p3^2 + 67689088062*p7*p3) * e6 +
    (1399008693106 - 87195390906*q6 + 20596201351*q5 - 64844729240*q4 + 72768933933*q2 - 70375542640*q1 -
        88896079010*p1 + 122136752310*q2*q6 + 16592440200*q1*q6 + 558999101484*p2*q6 - 5530813400*q2*q5 +
        495689074905*q2*q4 - 69696125593*q1*q4 + 25937891696*q2^2 + 812122160830*p1*q2 - 346651550503*p7*q2 -
        48743428872*p1*q1 + 208079195224*p2*q1 - 241456168631*p7*q1 + 147806453482*p7*p1 + 281402111859*p2^2 +
        241456168631*p7*p2 + 16528359765*p7*p3) * e7 +
    (- 263695050612 + 144260005910*q6 - 98257017706*q5 - 110888528295*q4 + 72768933933*q1 - 711293606960*p1 -
        880438162083*p2 - 7627255503*p3 + 781123122942*p1*q6 + 11061626800*q2*q4 - 69696125593*q1*q4 +
        12968945848*q1*q2 - 142936586651*p7*q2 - 255835945831*p1*q1 - 281402111859*p2*p1 - 164334813247*p7*p1) * e8 +
    (- 1222053131173 + 681135853794*q6 - 133198379110*q5 - 2204090520063*q4 - 25937891696*q2 - 206821834052*q1 -
        929476065483*p1 - 312681693900*p2 + 604636078899*p7 + 43711399486*q1*q5 - 222124021458*p1*q5 -
        165848151796*q2*q4 - 11061626800*q1*q4 - 12968945848*q1^2 + 72130002955*p3*q1 + 109879867121*p7*q1 -
        20596201351*p3*p1 - 16528359765*p7*p1) * e9 +
    (610496498960 - 262556522003*q5 + 1155122419935*q2 + 250280779481*q1 - 109569665650*p2 + 165848151796*q2^2 -
        222124021458*p2*q2 + 346651550503*p3*q2 + 241456168631*p3*q1 - 20596201351*p1^2 - 95830564803*p2*p1 -
        147806453482*p3*p1 + 46010210464*p2^2 + 129389309069*p3*p2 - 16528359765*p3^2) * e11 +
    (381019301491 + 138729192510*q2 + 31328039822*q1 + 248375970070*p1 - 43711399486*q1*q2 + 84095028500*p2*q2 +
        142936586651*p3*q2 + 35678207313*p1*q1 + 241456168631*p2*q1 - 262556522003*p3*q1 + 96645725185*p3*p1 +
        399517938915*p2^2 - 16528359765*p3*p2) * e12 +
    (- 17762347854 - 512407736542*q2 - 125174238797*q1 - 145845027227*p1 - 672325166961*p3 + 346651550503*p1*q2 +
        142936586651*p2*q2 - 109879867121*p3*q1 - 56265527266*p2*p1 + 142936586651*p2^2) * e13 +
    (145845027227 + 183518533893*q2 - 491736948112*q1 - 450345173118*p2 + 16528359765*p3 + 145845027227*q1*q2 +
        93351507356*p2*q1 + 56265527266*p1^2) * e14 +
    (- 279778481825 - 49585079295*q2 + 183518533893*q1 + 201300726741*p1 - 49585079295*p2 + 145845027227*q1^2) * e15 +
    (1165296103162 + 272253254113*q1) * e16

set_option maxHeartbeats 18000000 in
private lemma exclude (p1 p2 p3 p4 p5 p6 p7 p8 p9 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 : ℝ)
    (hp1 : 0 < p1) (lt : p1 < 1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp4 : 0 ≤ p4)
    (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7) (hp8 : 0 ≤ p8) (hp9 : 0 ≤ p9)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5)
    (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq8 : 0 ≤ q8) (hq9 : 0 ≤ q9) (hq10 : 0 ≤ q10)
    (hq11 : 0 ≤ q11) (hq12 : 0 ≤ q12) (hq13 : 0 ≤ q13) (hq14 : 0 ≤ q14) (hq15 : 0 ≤ q15)
    (hq16 : 0 ≤ q16)
    (e1 : Binary (q1 + p1))
    (e2 : Binary (q2 + p1*q1 + p2))
    (e3 : Binary (q3 + p1*q2 + p2*q1 + p3))
    (e4 : Binary (q4 + p1*q3 + p2*q2 + p3*q1 + p4))
    (e5 : Binary (q5 + p1*q4 + p2*q3 + p3*q2 + p4*q1 + p5))
    (e6 : Binary (q6 + p1*q5 + p2*q4 + p3*q3 + p4*q2 + p5*q1 + p6))
    (e7 : Binary (q7 + p1*q6 + p2*q5 + p3*q4 + p4*q3 + p5*q2 + p6*q1 + p7))
    (e8 : Binary (q8 + p1*q7 + p2*q6 + p3*q5 + p4*q4 + p5*q3 + p6*q2 + p7*q1 + p8))
    (e9 : Binary (q9 + p1*q8 + p2*q7 + p3*q6 + p4*q5 + p5*q4 + p6*q3 + p7*q2 + p8*q1 + p9))
    (e10 : Binary (q10 + p1*q9 + p2*q8 + p3*q7 + p4*q6 + p5*q5 + p6*q4 + p7*q3 + p8*q2 + p9*q1 + 1))
    (e11 : Binary (q11 + p1*q10 + p2*q9 + p3*q8 + p4*q7 + p5*q6 + p6*q5 + p7*q4 + p8*q3 + p9*q2 + q1))
    (e12 : Binary (q12 + p1*q11 + p2*q10 + p3*q9 + p4*q8 + p5*q7 + p6*q6 + p7*q5 + p8*q4 + p9*q3 + q2))
    (e13 : Binary (q13 + p1*q12 + p2*q11 + p3*q10 + p4*q9 + p5*q8 + p6*q7 + p7*q6 + p8*q5 + p9*q4 + q3))
    (e14 : Binary (q14 + p1*q13 + p2*q12 + p3*q11 + p4*q10 + p5*q9 + p6*q8 + p7*q7 + p8*q6 + p9*q5 + q4))
    (e15 : Binary (q15 + p1*q14 + p2*q13 + p3*q12 + p4*q11 + p5*q10 + p6*q9 + p7*q8 + p8*q7 + p9*q6 + q5))
    (e16 : Binary (q16 + p1*q15 + p2*q14 + p3*q13 + p4*q12 + p5*q11 + p6*q10 + p7*q9 + p8*q8 + p9*q7 + q6)) : False := by
  have a1 := one e1 (by positivity)
  have hq1 : 0 < q1 := by linarith only [a1, lt]
  have top := one e10 (by positivity)
  have nz1 : 0 ≤ p1*q9 := by positivity
  have nz2 : 0 ≤ p2*q8 := by positivity
  have nz3 : 0 ≤ p3*q7 := by positivity
  have nz4 : 0 ≤ p4*q6 := by positivity
  have nz5 : 0 ≤ p5*q5 := by positivity
  have nz6 : 0 ≤ p6*q4 := by positivity
  have nz7 : 0 ≤ p7*q3 := by positivity
  have nz8 : 0 ≤ p8*q2 := by positivity
  have nz9 : 0 ≤ p9*q1 := by positivity
  have z0 : q10 = 0 := by
    linarith only [top, hq10, nz1, nz2, nz3, nz4, nz5, nz6, nz7, nz8, nz9]
  have z1 : p1*q9 = 0 := by
    linarith only [top, hq10, nz1, nz2, nz3, nz4, nz5, nz6, nz7, nz8, nz9]
  have z2 : p2*q8 = 0 := by
    linarith only [top, hq10, nz1, nz2, nz3, nz4, nz5, nz6, nz7, nz8, nz9]
  have z3 : p3*q7 = 0 := by
    linarith only [top, hq10, nz1, nz2, nz3, nz4, nz5, nz6, nz7, nz8, nz9]
  have z4 : p4*q6 = 0 := by
    linarith only [top, hq10, nz1, nz2, nz3, nz4, nz5, nz6, nz7, nz8, nz9]
  have z5 : p5*q5 = 0 := by
    linarith only [top, hq10, nz1, nz2, nz3, nz4, nz5, nz6, nz7, nz8, nz9]
  have z6 : p6*q4 = 0 := by
    linarith only [top, hq10, nz1, nz2, nz3, nz4, nz5, nz6, nz7, nz8, nz9]
  have z7 : p7*q3 = 0 := by
    linarith only [top, hq10, nz1, nz2, nz3, nz4, nz5, nz6, nz7, nz8, nz9]
  have z8 : p8*q2 = 0 := by
    linarith only [top, hq10, nz1, nz2, nz3, nz4, nz5, nz6, nz7, nz8, nz9]
  have z9 : p9*q1 = 0 := by
    linarith only [top, hq10, nz1, nz2, nz3, nz4, nz5, nz6, nz7, nz8, nz9]
  have zq10 := z0
  have zq9 := (mul_eq_zero.mp z1).resolve_left hp1.ne'
  have zq8 := (mul_eq_zero.mp z2).resolve_left hp2.ne'
  have zq7 := (mul_eq_zero.mp z3).resolve_left hp3.ne'
  have zp9 := (mul_eq_zero.mp z9).resolve_right hq1.ne'
  simp only [zp9, zq7, zq8, zq9, zq10, add_zero, mul_zero, zero_add, zero_mul] at e7 e8 e9 e11 e12 e13 e14 e15 e16
  rcases eq_or_lt_of_le hp4 with h4 | hp4 <;>
  rcases eq_or_lt_of_le hp5 with h5 | hp5 <;>
  rcases eq_or_lt_of_le hp6 with h6 | hp6 <;>
  rcases eq_or_lt_of_le hp7 with h7 | hp7 <;>
  rcases eq_or_lt_of_le hp8 with h8 | hp8
  · have zp4 := h4.symm
    have zp5 := h5.symm
    have zp6 := h6.symm
    have zp7 := h7.symm
    have zp8 := h8.symm
    simp only [zp4, zp5, zp6, zp7, zp8, add_zero, zero_mul] at e4 e5 e6 e7 e8 e9 e11 e12 e13 e14 e15 e16
    exact pattern0 p1 p2 p3 q1 q2 q3 q4 q5 q6 q11 hp1 hp2 hp3 hq1 hq2 hq3 hq4 hq5 hq6 hq11 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11
  · have zp4 := h4.symm
    have zp5 := h5.symm
    have zp6 := h6.symm
    have zp7 := h7.symm
    have zq2 := (mul_eq_zero.mp z8).resolve_left hp8.ne'
    simp only [zp4, zp5, zp6, zp7, zq2, add_zero, mul_zero, zero_add, zero_mul] at e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13 e15 e16
    exact pattern16 p1 p2 p3 p8 q1 q3 q4 q5 q6 q11 hp1 hp2 hp3 hp8 hq1 hq3 hq4 hq5 hq6 hq11 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11
  · have zp4 := h4.symm
    have zp5 := h5.symm
    have zp6 := h6.symm
    have zq3 := (mul_eq_zero.mp z7).resolve_left hp7.ne'
    have zp8 := h8.symm
    simp only [zp4, zp5, zp6, zp8, zq3, add_zero, mul_zero, zero_add, zero_mul] at e3 e4 e5 e6 e7 e8 e9 e11 e12 e13 e14 e15 e16
    exact pattern8 p1 p2 p3 p7 q1 q2 q4 q5 q6 q11 q12 q13 q14 q15 q16 hp1 hp2 hp3 hp7 hq1 hq2 hq4 hq5 hq6 hq11 hq12 hq13 hq14 hq15 hq16 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13 e14 e15 e16
  · have zp4 := h4.symm
    have zp5 := h5.symm
    have zp6 := h6.symm
    have zq3 := (mul_eq_zero.mp z7).resolve_left hp7.ne'
    have zq2 := (mul_eq_zero.mp z8).resolve_left hp8.ne'
    simp only [zp4, zp5, zp6, zq2, zq3, add_zero, mul_zero, zero_add, zero_mul] at e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13 e15 e16
    exact pattern24 p1 p2 p3 p7 p8 q1 q4 q5 q6 q11 hp1 hp2 hp3 hp7 hp8 hq1 hq4 hq5 hq6 hq11 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11
  · have zp4 := h4.symm
    have zp5 := h5.symm
    have zq4 := (mul_eq_zero.mp z6).resolve_left hp6.ne'
    have zp7 := h7.symm
    have zp8 := h8.symm
    simp only [zp4, zp5, zp7, zp8, zq4, add_zero, mul_zero, zero_add, zero_mul] at e4 e5 e6 e7 e8 e9 e11 e12 e13 e14 e15 e16
    exact pattern4 p1 p2 p3 p6 q1 q2 q3 q5 q6 q11 hp1 hp2 hp3 hp6 hq1 hq2 hq3 hq5 hq6 hq11 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11
  · have zp4 := h4.symm
    have zp5 := h5.symm
    have zq4 := (mul_eq_zero.mp z6).resolve_left hp6.ne'
    have zp7 := h7.symm
    have zq2 := (mul_eq_zero.mp z8).resolve_left hp8.ne'
    simp only [zp4, zp5, zp7, zq2, zq4, add_zero, mul_zero, zero_add, zero_mul] at e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13 e14 e15 e16
    exact pattern20 p1 p2 p3 p6 p8 q1 q3 q5 q6 q11 hp1 hp2 hp3 hp6 hp8 hq1 hq3 hq5 hq6 hq11 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11
  · have zp4 := h4.symm
    have zp5 := h5.symm
    have zq4 := (mul_eq_zero.mp z6).resolve_left hp6.ne'
    have zq3 := (mul_eq_zero.mp z7).resolve_left hp7.ne'
    have zp8 := h8.symm
    simp only [zp4, zp5, zp8, zq3, zq4, add_zero, mul_zero, zero_add, zero_mul] at e3 e4 e5 e6 e7 e8 e9 e11 e12 e13 e14 e15 e16
    exact pattern12 p1 p2 p3 p6 p7 q1 q2 q5 q6 q11 hp1 hp2 hp3 hp6 hp7 hq1 hq2 hq5 hq6 hq11 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11
  · have zp4 := h4.symm
    have zp5 := h5.symm
    have zq4 := (mul_eq_zero.mp z6).resolve_left hp6.ne'
    have zq3 := (mul_eq_zero.mp z7).resolve_left hp7.ne'
    have zq2 := (mul_eq_zero.mp z8).resolve_left hp8.ne'
    simp only [zp4, zp5, zq2, zq3, zq4, add_zero, mul_zero, zero_add, zero_mul] at e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13 e14 e15 e16
    exact pattern28 p1 p2 p3 p6 p7 p8 q1 q5 q6 q11 hp1 hp2 hp3 hp6 hp7 hp8 hq1 hq5 hq6 hq11 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11
  · have zp4 := h4.symm
    have zq5 := (mul_eq_zero.mp z5).resolve_left hp5.ne'
    have zp6 := h6.symm
    have zp7 := h7.symm
    have zp8 := h8.symm
    simp only [zp4, zp6, zp7, zp8, zq5, add_zero, mul_zero, zero_add, zero_mul] at e4 e5 e6 e7 e8 e9 e11 e12 e13 e14 e15 e16
    exact pattern2 p1 p2 p3 p5 q1 q2 q3 q4 q6 q11 hp1 hp2 hp3 hp5 hq1 hq2 hq3 hq4 hq6 hq11 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11
  · have zp4 := h4.symm
    have zq5 := (mul_eq_zero.mp z5).resolve_left hp5.ne'
    have zp6 := h6.symm
    have zp7 := h7.symm
    have zq2 := (mul_eq_zero.mp z8).resolve_left hp8.ne'
    simp only [zp4, zp6, zp7, zq2, zq5, add_zero, mul_zero, zero_add, zero_mul] at e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13 e15 e16
    exact pattern18 p1 p2 p3 p5 p8 q1 q3 q4 q6 q11 hp1 hp2 hp3 hp5 hp8 hq1 hq3 hq4 hq6 hq11 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11
  · have zp4 := h4.symm
    have zq5 := (mul_eq_zero.mp z5).resolve_left hp5.ne'
    have zp6 := h6.symm
    have zq3 := (mul_eq_zero.mp z7).resolve_left hp7.ne'
    have zp8 := h8.symm
    simp only [zp4, zp6, zp8, zq3, zq5, add_zero, mul_zero, zero_add, zero_mul] at e3 e4 e5 e6 e7 e8 e9 e11 e12 e13 e14 e15 e16
    exact pattern10 p1 p2 p3 p5 p7 q1 q2 q4 q6 q11 hp1 hp2 hp3 hp5 hp7 hq1 hq2 hq4 hq6 hq11 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11
  · have zp4 := h4.symm
    have zq5 := (mul_eq_zero.mp z5).resolve_left hp5.ne'
    have zp6 := h6.symm
    have zq3 := (mul_eq_zero.mp z7).resolve_left hp7.ne'
    have zq2 := (mul_eq_zero.mp z8).resolve_left hp8.ne'
    simp only [zp4, zp6, zq2, zq3, zq5, add_zero, mul_zero, zero_add, zero_mul] at e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13 e15 e16
    exact pattern26 p1 p2 p3 p5 p7 p8 q1 q4 q6 q11 hp1 hp2 hp3 hp5 hp7 hp8 hq1 hq4 hq6 hq11 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11
  · have zp4 := h4.symm
    have zq5 := (mul_eq_zero.mp z5).resolve_left hp5.ne'
    have zq4 := (mul_eq_zero.mp z6).resolve_left hp6.ne'
    have zp7 := h7.symm
    have zp8 := h8.symm
    simp only [zp4, zp7, zp8, zq4, zq5, add_zero, mul_zero, zero_add, zero_mul] at e4 e5 e6 e7 e8 e9 e11 e12 e13 e14 e15 e16
    exact pattern6 p1 p2 p3 p5 p6 q1 q2 q3 q6 q11 hp1 hp2 hp3 hp5 hp6 hq1 hq2 hq3 hq6 hq11 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11
  · have zp4 := h4.symm
    have zq5 := (mul_eq_zero.mp z5).resolve_left hp5.ne'
    have zq4 := (mul_eq_zero.mp z6).resolve_left hp6.ne'
    have zp7 := h7.symm
    have zq2 := (mul_eq_zero.mp z8).resolve_left hp8.ne'
    simp only [zp4, zp7, zq2, zq4, zq5, add_zero, mul_zero, zero_add, zero_mul] at e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13 e14 e15 e16
    exact pattern22 p1 p2 p3 p5 p6 p8 q1 q3 q6 q11 hp1 hp2 hp3 hp5 hp6 hp8 hq1 hq3 hq6 hq11 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11
  · have zp4 := h4.symm
    have zq5 := (mul_eq_zero.mp z5).resolve_left hp5.ne'
    have zq4 := (mul_eq_zero.mp z6).resolve_left hp6.ne'
    have zq3 := (mul_eq_zero.mp z7).resolve_left hp7.ne'
    have zp8 := h8.symm
    simp only [zp4, zp8, zq3, zq4, zq5, add_zero, mul_zero, zero_add, zero_mul] at e3 e4 e5 e6 e7 e8 e9 e11 e12 e13 e14 e15 e16
    exact pattern14 p1 p2 p3 p5 p6 p7 q1 q2 q6 q11 hp1 hp2 hp3 hp5 hp6 hp7 hq1 hq2 hq6 hq11 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11
  · have zp4 := h4.symm
    have zq5 := (mul_eq_zero.mp z5).resolve_left hp5.ne'
    have zq4 := (mul_eq_zero.mp z6).resolve_left hp6.ne'
    have zq3 := (mul_eq_zero.mp z7).resolve_left hp7.ne'
    have zq2 := (mul_eq_zero.mp z8).resolve_left hp8.ne'
    simp only [zp4, zq2, zq3, zq4, zq5, add_zero, mul_zero, zero_add, zero_mul] at e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13 e14 e15 e16
    exact pattern30 p1 p2 p3 p5 p6 p7 p8 q1 q6 q11 hp1 hp2 hp3 hp5 hp6 hp7 hp8 hq1 hq6 hq11 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11
  · have zq6 := (mul_eq_zero.mp z4).resolve_left hp4.ne'
    have zp5 := h5.symm
    have zp6 := h6.symm
    have zp7 := h7.symm
    have zp8 := h8.symm
    simp only [zp5, zp6, zp7, zp8, zq6, add_zero, mul_zero, zero_add, zero_mul] at e5 e6 e7 e8 e9 e11 e12 e13 e14 e16
    exact pattern1 p1 p2 p3 p4 q1 q2 q3 q4 q5 q11 hp1 hp2 hp3 hp4 hq1 hq2 hq3 hq4 hq5 hq11 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11
  · have zq6 := (mul_eq_zero.mp z4).resolve_left hp4.ne'
    have zp5 := h5.symm
    have zp6 := h6.symm
    have zp7 := h7.symm
    have zq2 := (mul_eq_zero.mp z8).resolve_left hp8.ne'
    simp only [zp5, zp6, zp7, zq2, zq6, add_zero, mul_zero, zero_add, zero_mul] at e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13 e14 e16
    exact pattern17 p1 p2 p3 p4 p8 q1 q3 q4 q5 q11 hp1 hp2 hp3 hp4 hp8 hq1 hq3 hq4 hq5 hq11 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11
  · have zq6 := (mul_eq_zero.mp z4).resolve_left hp4.ne'
    have zp5 := h5.symm
    have zp6 := h6.symm
    have zq3 := (mul_eq_zero.mp z7).resolve_left hp7.ne'
    have zp8 := h8.symm
    simp only [zp5, zp6, zp8, zq3, zq6, add_zero, mul_zero, zero_add, zero_mul] at e3 e4 e5 e6 e7 e8 e9 e11 e12 e13 e14 e16
    exact pattern9 p1 p2 p3 p4 p7 q1 q2 q4 q5 q11 hp1 hp2 hp3 hp4 hp7 hq1 hq2 hq4 hq5 hq11 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11
  · have zq6 := (mul_eq_zero.mp z4).resolve_left hp4.ne'
    have zp5 := h5.symm
    have zp6 := h6.symm
    have zq3 := (mul_eq_zero.mp z7).resolve_left hp7.ne'
    have zq2 := (mul_eq_zero.mp z8).resolve_left hp8.ne'
    simp only [zp5, zp6, zq2, zq3, zq6, add_zero, mul_zero, zero_add, zero_mul] at e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13 e14 e16
    exact pattern25 p1 p2 p3 p4 p7 p8 q1 q4 q5 q11 hp1 hp2 hp3 hp4 hp7 hp8 hq1 hq4 hq5 hq11 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11
  · have zq6 := (mul_eq_zero.mp z4).resolve_left hp4.ne'
    have zp5 := h5.symm
    have zq4 := (mul_eq_zero.mp z6).resolve_left hp6.ne'
    have zp7 := h7.symm
    have zp8 := h8.symm
    simp only [zp5, zp7, zp8, zq4, zq6, add_zero, mul_zero, zero_add, zero_mul] at e4 e5 e6 e7 e8 e9 e11 e12 e13 e14 e16
    exact pattern5 p1 p2 p3 p4 p6 q1 q2 q3 q5 q11 hp1 hp2 hp3 hp4 hp6 hq1 hq2 hq3 hq5 hq11 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11
  · have zq6 := (mul_eq_zero.mp z4).resolve_left hp4.ne'
    have zp5 := h5.symm
    have zq4 := (mul_eq_zero.mp z6).resolve_left hp6.ne'
    have zp7 := h7.symm
    have zq2 := (mul_eq_zero.mp z8).resolve_left hp8.ne'
    simp only [zp5, zp7, zq2, zq4, zq6, add_zero, mul_zero, zero_add, zero_mul] at e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13 e14 e16
    exact pattern21 p1 p2 p3 p4 p6 p8 q1 q3 q5 q11 hp1 hp2 hp3 hp4 hp6 hp8 hq1 hq3 hq5 hq11 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11
  · have zq6 := (mul_eq_zero.mp z4).resolve_left hp4.ne'
    have zp5 := h5.symm
    have zq4 := (mul_eq_zero.mp z6).resolve_left hp6.ne'
    have zq3 := (mul_eq_zero.mp z7).resolve_left hp7.ne'
    have zp8 := h8.symm
    simp only [zp5, zp8, zq3, zq4, zq6, add_zero, mul_zero, zero_add, zero_mul] at e3 e4 e5 e6 e7 e8 e9 e11 e12 e13 e14 e16
    exact pattern13 p1 p2 p3 p4 p6 p7 q1 q2 q5 q11 hp1 hp2 hp3 hp4 hp6 hp7 hq1 hq2 hq5 hq11 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11
  · have zq6 := (mul_eq_zero.mp z4).resolve_left hp4.ne'
    have zp5 := h5.symm
    have zq4 := (mul_eq_zero.mp z6).resolve_left hp6.ne'
    have zq3 := (mul_eq_zero.mp z7).resolve_left hp7.ne'
    have zq2 := (mul_eq_zero.mp z8).resolve_left hp8.ne'
    simp only [zp5, zq2, zq3, zq4, zq6, add_zero, mul_zero, zero_add, zero_mul] at e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13 e14 e16
    exact pattern29 p1 p2 p3 p4 p6 p7 p8 q1 q5 q11 hp1 hp2 hp3 hp4 hp6 hp7 hp8 hq1 hq5 hq11 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11
  · have zq6 := (mul_eq_zero.mp z4).resolve_left hp4.ne'
    have zq5 := (mul_eq_zero.mp z5).resolve_left hp5.ne'
    have zp6 := h6.symm
    have zp7 := h7.symm
    have zp8 := h8.symm
    simp only [zp6, zp7, zp8, zq5, zq6, add_zero, mul_zero, zero_add, zero_mul] at e5 e6 e7 e8 e9 e11 e12 e13 e14 e15 e16
    exact pattern3 p1 p2 p3 p4 p5 q1 q2 q3 q4 q11 hp1 hp2 hp3 hp4 hp5 hq1 hq2 hq3 hq4 hq11 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11
  · have zq6 := (mul_eq_zero.mp z4).resolve_left hp4.ne'
    have zq5 := (mul_eq_zero.mp z5).resolve_left hp5.ne'
    have zp6 := h6.symm
    have zp7 := h7.symm
    have zq2 := (mul_eq_zero.mp z8).resolve_left hp8.ne'
    simp only [zp6, zp7, zq2, zq5, zq6, add_zero, mul_zero, zero_add, zero_mul] at e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13 e14 e15 e16
    exact pattern19 p1 p2 p3 p4 p5 p8 q1 q3 q4 q11 hp1 hp2 hp3 hp4 hp5 hp8 hq1 hq3 hq4 hq11 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11
  · have zq6 := (mul_eq_zero.mp z4).resolve_left hp4.ne'
    have zq5 := (mul_eq_zero.mp z5).resolve_left hp5.ne'
    have zp6 := h6.symm
    have zq3 := (mul_eq_zero.mp z7).resolve_left hp7.ne'
    have zp8 := h8.symm
    simp only [zp6, zp8, zq3, zq5, zq6, add_zero, mul_zero, zero_add, zero_mul] at e3 e4 e5 e6 e7 e8 e9 e11 e12 e13 e14 e15 e16
    exact pattern11 p1 p2 p3 p4 p5 p7 q1 q2 q4 q11 hp1 hp2 hp3 hp4 hp5 hp7 hq1 hq2 hq4 hq11 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11
  · have zq6 := (mul_eq_zero.mp z4).resolve_left hp4.ne'
    have zq5 := (mul_eq_zero.mp z5).resolve_left hp5.ne'
    have zp6 := h6.symm
    have zq3 := (mul_eq_zero.mp z7).resolve_left hp7.ne'
    have zq2 := (mul_eq_zero.mp z8).resolve_left hp8.ne'
    simp only [zp6, zq2, zq3, zq5, zq6, add_zero, mul_zero, zero_add, zero_mul] at e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13 e14 e15 e16
    exact pattern27 p1 p2 p3 p4 p5 p7 p8 q1 q4 q11 hp1 hp2 hp3 hp4 hp5 hp7 hp8 hq1 hq4 hq11 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11
  · have zq6 := (mul_eq_zero.mp z4).resolve_left hp4.ne'
    have zq5 := (mul_eq_zero.mp z5).resolve_left hp5.ne'
    have zq4 := (mul_eq_zero.mp z6).resolve_left hp6.ne'
    have zp7 := h7.symm
    have zp8 := h8.symm
    simp only [zp7, zp8, zq4, zq5, zq6, add_zero, mul_zero, zero_add, zero_mul] at e4 e5 e6 e7 e8 e9 e11 e12 e13 e14 e15 e16
    exact pattern7 p1 p2 p3 p4 p5 p6 q1 q2 q3 q11 hp1 hp2 hp3 hp4 hp5 hp6 hq1 hq2 hq3 hq11 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11
  · have zq6 := (mul_eq_zero.mp z4).resolve_left hp4.ne'
    have zq5 := (mul_eq_zero.mp z5).resolve_left hp5.ne'
    have zq4 := (mul_eq_zero.mp z6).resolve_left hp6.ne'
    have zp7 := h7.symm
    have zq2 := (mul_eq_zero.mp z8).resolve_left hp8.ne'
    simp only [zp7, zq2, zq4, zq5, zq6, add_zero, mul_zero, zero_add, zero_mul] at e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13 e14 e15 e16
    exact pattern23 p1 p2 p3 p4 p5 p6 p8 q1 q3 q11 hp1 hp2 hp3 hp4 hp5 hp6 hp8 hq1 hq3 hq11 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11
  · have zq6 := (mul_eq_zero.mp z4).resolve_left hp4.ne'
    have zq5 := (mul_eq_zero.mp z5).resolve_left hp5.ne'
    have zq4 := (mul_eq_zero.mp z6).resolve_left hp6.ne'
    have zq3 := (mul_eq_zero.mp z7).resolve_left hp7.ne'
    have zp8 := h8.symm
    simp only [zp8, zq3, zq4, zq5, zq6, add_zero, mul_zero, zero_add, zero_mul] at e3 e4 e5 e6 e7 e8 e9 e11 e12 e13 e14 e15 e16
    exact pattern15 p1 p2 p3 p4 p5 p6 p7 q1 q2 q11 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hq1 hq2 hq11 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11
  · have zq6 := (mul_eq_zero.mp z4).resolve_left hp4.ne'
    have zq5 := (mul_eq_zero.mp z5).resolve_left hp5.ne'
    have zq4 := (mul_eq_zero.mp z6).resolve_left hp6.ne'
    have zq3 := (mul_eq_zero.mp z7).resolve_left hp7.ne'
    have zq2 := (mul_eq_zero.mp z8).resolve_left hp8.ne'
    simp only [zq2, zq3, zq4, zq5, zq6, add_zero, mul_zero, zero_add] at e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13 e14 e15 e16
    exact pattern31 p1 p2 p3 p4 p5 p6 p7 p8 q1 q11 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 hq1 hq11 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11

end Supp

open Polynomial

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro P Q _ pm _ pn qn p0 q0 deg h hx hy p2 p3
  have p10 : P.coeff 10 = 1 := deg ▸ pm.coeff_natDegree
  have p11 : P.coeff 11 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have p12 : P.coeff 12 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have p13 : P.coeff 13 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have p14 : P.coeff 14 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have p15 : P.coeff 15 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have p16 : P.coeff 16 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  refine Supp.exclude
    (P.coeff 1) (P.coeff 2) (P.coeff 3) (P.coeff 4) (P.coeff 5) (P.coeff 6)
    (P.coeff 7) (P.coeff 8) (P.coeff 9) (Q.coeff 1) (Q.coeff 2) (Q.coeff 3)
    (Q.coeff 4) (Q.coeff 5) (Q.coeff 6) (Q.coeff 7) (Q.coeff 8) (Q.coeff 9)
    (Q.coeff 10) (Q.coeff 11) (Q.coeff 12) (Q.coeff 13) (Q.coeff 14) (Q.coeff 15)
    (Q.coeff 16)
    hx hy p2 p3
    (pn 4) (pn 5) (pn 6) (pn 7) (pn 8) (pn 9)
    (qn 1) (qn 2) (qn 3) (qn 4) (qn 5) (qn 6)
    (qn 7) (qn 8) (qn 9) (qn 10) (qn 11) (qn 12)
    (qn 13) (qn 14) (qn 15) (qn 16)
    ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_
  · simpa [Supp.Binary, coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0,
      add_assoc, add_left_comm, add_comm] using h 1
  · simpa [Supp.Binary, coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0,
      add_assoc, add_left_comm, add_comm] using h 2
  · simpa [Supp.Binary, coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0,
      add_assoc, add_left_comm, add_comm] using h 3
  · simpa [Supp.Binary, coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0,
      add_assoc, add_left_comm, add_comm] using h 4
  · simpa [Supp.Binary, coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0,
      add_assoc, add_left_comm, add_comm] using h 5
  · simpa [Supp.Binary, coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0,
      add_assoc, add_left_comm, add_comm] using h 6
  · simpa [Supp.Binary, coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0,
      add_assoc, add_left_comm, add_comm] using h 7
  · simpa [Supp.Binary, coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0,
      add_assoc, add_left_comm, add_comm] using h 8
  · simpa [Supp.Binary, coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0,
      add_assoc, add_left_comm, add_comm] using h 9
  · simpa [Supp.Binary, coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0,
      p10, add_assoc, add_left_comm, add_comm] using h 10
  · simpa [Supp.Binary, coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0,
      p10, p11, add_assoc, add_left_comm, add_comm] using h 11
  · simpa [Supp.Binary, coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0,
      p10, p11, p12, add_assoc, add_left_comm, add_comm] using h 12
  · simpa [Supp.Binary, coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0,
      p10, p11, p12, p13, add_assoc, add_left_comm, add_comm] using h 13
  · simpa [Supp.Binary, coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0,
      p10, p11, p12, p13, p14, add_assoc, add_left_comm, add_comm] using h 14
  · simpa [Supp.Binary, coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0,
      p10, p11, p12, p13, p14, p15, add_assoc, add_left_comm, add_comm] using h 15
  · simpa [Supp.Binary, coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0,
      p10, p11, p12, p13, p14, p15, p16, add_assoc, add_left_comm, add_comm] using h 16