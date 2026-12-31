import OMAReductions.R_oeis_a069199_R2

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A069199
-- Uses the peak and coprimality lemmas of @Qwert-ly, PR #413324.
-- Work backwards through eight predecessors. A multiple of three
-- cannot have arisen by halving. Coprimality also controls which
-- divisors could have been used, and the ratio bounds prune
-- histories even when the congruences alone do not.
namespace OMA.R_oeis_a069199_R2_H2_R1
open OMA.S_oeis_a069199 OMA.R_oeis_a069199_R2

lemma ratio (i : ℕ) :
    3 * a (i+2) < 7 * a (i+3) ∧ 3 * a (i+3) < 10 * a (i+2) := by
  induction i with
  | zero => decide
  | succ i ih =>
    have hb := bounds (a (i+3) + a (i+2))
    rw [← rec_step (i+1)] at hb
    change a (i+3) + a (i+2) ≤ 3 * a (i+4) ∧ a (i+4) ≤ a (i+3) + a (i+2) at hb
    change 3 * a (i+3) < 7 * a (i+4) ∧ 3 * a (i+4) < 10 * a (i+3)
    omega

lemma back (i : ℕ) :
    let p := a (i+2)
    let x := a (i+3)
    let y := a (i+4)
    (p+x=y ∧ ¬ 2 ∣ y ∧ ¬ 3 ∣ y) ∨
    (p+x=2*y ∧ ¬ 2 ∣ x ∧ ¬ 3 ∣ y) ∨
    (p+x=3*y ∧ ¬ 3 ∣ x) := by
  dsimp only
  have hp := primitive (i+1)
  change Nat.Coprime (a (i+2)) (a (i+3)) at hp
  have e : a (i+4) = step (a (i+3) + a (i+2)) := rec_step (i+1)
  unfold step at e
  split at e
  · right; right
    refine ⟨by omega, fun hx => ?_⟩
    exact (show ¬ 3 ∣ 1 by decide) (hp.gcd_eq_one ▸ Nat.dvd_gcd (by omega) hx)
  · split at e
    · right; left
      refine ⟨by omega, fun hx => ?_,by omega⟩
      exact (show ¬ 2 ∣ 1 by decide) (hp.gcd_eq_one ▸ Nat.dvd_gcd (by omega) hx)
    · left; omega

-- A potential ceiling has only a small set of admissible histories.
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 8192 in
theorem narrow (k : ℕ) (x y : ℕ)
    (hx : a (k+10) = x) (hy : a (k+11) = y)
    (cap : ∀ i, a i ≤ x+y)
    (odd : ¬ 2 ∣ x+y) (_third : ¬ 3 ∣ x+y) (res : y % 6 = 3) :
    ((2337*y ≤ 2225*x ∧ 463*x ≤ 489*y) ∨
      (2883*y ≤ 2719*x ∧ 653*x ≤ 699*y)) ∨ ((16*y ≤ 13*x ∧ 25*x ≤ 31*y) ∨
      (591*y ≤ 475*x ∧ 1219*x ≤ 1527*y) ∨
      (2859*y ≤ 2281*x ∧ 587*x ≤ 741*y) ∨
      (2013*y ≤ 1579*x ∧ 143*x ≤ 183*y) ∨
      (3351*y ≤ 2609*x ∧ 679*x ≤ 879*y)) ∨ ((38*y ≤ 29*x ∧ 259*x ≤ 340*y) ∨
      (372*y ≤ 283*x ∧ 1034*x ≤ 1365*y) ∨
      (152*y ≤ 115*x ∧ 3*x ≤ 4*y)) ∨ ((1917*y ≤ 1435*x ∧ 1349*x ≤ 1809*y) ∨
      (369*y ≤ 275*x ∧ 983*x ≤ 1323*y) ∨
      (3375*y ≤ 2507*x ∧ 991*x ≤ 1359*y) ∨
      (1251*y ≤ 911*x ∧ 1181*x ≤ 1629*y)) := by
  have hne : x ≠ y := by omega
  have h0 := ratio (k+7)
  have c0 := cap (k+9)
  have b0 := back (k+7)
  simp only [Nat.add_assoc, Nat.reduceAdd] at b0 h0
  rcases b0 with ⟨e0,p0,r0⟩ | ⟨e0,p0,r0⟩ | ⟨e0,p0⟩
  · exfalso; omega
  · exfalso; omega
  · have h1 := ratio (k+6)
    have c1 := cap (k+8)
    have b1 := back (k+6)
    simp only [Nat.add_assoc, Nat.reduceAdd] at b1 h1
    rcases b1 with ⟨e1,p1,r1⟩ | ⟨e1,p1,r1⟩ | ⟨e1,p1⟩
    · exfalso; omega
    · have h2 := ratio (k+5)
      have c2 := cap (k+7)
      have b2 := back (k+5)
      simp only [Nat.add_assoc, Nat.reduceAdd] at b2 h2
      rcases b2 with ⟨e2,p2,r2⟩ | ⟨e2,p2,r2⟩ | ⟨e2,p2⟩
      · have h3 := ratio (k+4)
        have c3 := cap (k+6)
        have b3 := back (k+4)
        simp only [Nat.add_assoc, Nat.reduceAdd] at b3 h3
        rcases b3 with ⟨e3,p3,r3⟩ | ⟨e3,p3,r3⟩ | ⟨e3,p3⟩
        · exfalso; omega
        · exfalso; omega
        · have h4 := ratio (k+3)
          have c4 := cap (k+5)
          have b4 := back (k+3)
          simp only [Nat.add_assoc, Nat.reduceAdd] at b4 h4
          rcases b4 with ⟨e4,p4,r4⟩ | ⟨e4,p4,r4⟩ | ⟨e4,p4⟩
          · exfalso; omega
          · have h5 := ratio (k+2)
            have c5 := cap (k+4)
            have b5 := back (k+2)
            simp only [Nat.add_assoc, Nat.reduceAdd] at b5 h5
            rcases b5 with ⟨e5,p5,r5⟩ | ⟨e5,p5,r5⟩ | ⟨e5,p5⟩
            · have h6 := ratio (k+1)
              have c6 := cap (k+3)
              have b6 := back (k+1)
              simp only [Nat.add_assoc, Nat.reduceAdd] at b6 h6
              rcases b6 with ⟨e6,p6,r6⟩ | ⟨e6,p6,r6⟩ | ⟨e6,p6⟩
              · exfalso; omega
              · exfalso; omega
              · have h7 := ratio (k+0)
                have c7 := cap (k+2)
                have b7 := back (k+0)
                simp only [Nat.add_zero] at b7 h7
                rcases b7 with ⟨e7,p7,r7⟩ | ⟨e7,p7,r7⟩ | ⟨e7,p7⟩
                · exfalso; omega
                · right; left; right; right; left; constructor <;> omega
                · right; left; right; right; left; constructor <;> omega
            · have h6 := ratio (k+1)
              have c6 := cap (k+3)
              have b6 := back (k+1)
              simp only [Nat.add_assoc, Nat.reduceAdd] at b6 h6
              rcases b6 with ⟨e6,p6,r6⟩ | ⟨e6,p6,r6⟩ | ⟨e6,p6⟩
              · exfalso; omega
              · exfalso; omega
              · have h7 := ratio (k+0)
                have c7 := cap (k+2)
                have b7 := back (k+0)
                simp only [Nat.add_zero] at b7 h7
                rcases b7 with ⟨e7,p7,r7⟩ | ⟨e7,p7,r7⟩ | ⟨e7,p7⟩
                · right; left; right; left; constructor <;> omega
                · exfalso; omega
                · right; left; left; constructor <;> omega
            · exfalso; omega
          · have h5 := ratio (k+2)
            have c5 := cap (k+4)
            have b5 := back (k+2)
            simp only [Nat.add_assoc, Nat.reduceAdd] at b5 h5
            rcases b5 with ⟨e5,p5,r5⟩ | ⟨e5,p5,r5⟩ | ⟨e5,p5⟩
            · have h6 := ratio (k+1)
              have c6 := cap (k+3)
              have b6 := back (k+1)
              simp only [Nat.add_assoc, Nat.reduceAdd] at b6 h6
              rcases b6 with ⟨e6,p6,r6⟩ | ⟨e6,p6,r6⟩ | ⟨e6,p6⟩
              · have h7 := ratio (k+0)
                have c7 := cap (k+2)
                have b7 := back (k+0)
                simp only [Nat.add_zero] at b7 h7
                rcases b7 with ⟨e7,p7,r7⟩ | ⟨e7,p7,r7⟩ | ⟨e7,p7⟩
                · exfalso; omega
                · right; left; right; right; right; left; constructor <;> omega
                · exfalso; omega
              · exfalso; omega
              · have h7 := ratio (k+0)
                have c7 := cap (k+2)
                have b7 := back (k+0)
                simp only [Nat.add_zero] at b7 h7
                rcases b7 with ⟨e7,p7,r7⟩ | ⟨e7,p7,r7⟩ | ⟨e7,p7⟩
                · exfalso; omega
                · right; left; right; right; right; right; constructor <;> omega
                · right; left; right; right; right; right; constructor <;> omega
            · have h6 := ratio (k+1)
              have c6 := cap (k+3)
              have b6 := back (k+1)
              simp only [Nat.add_assoc, Nat.reduceAdd] at b6 h6
              rcases b6 with ⟨e6,p6,r6⟩ | ⟨e6,p6,r6⟩ | ⟨e6,p6⟩
              · have h7 := ratio (k+0)
                have c7 := cap (k+2)
                have b7 := back (k+0)
                simp only [Nat.add_zero] at b7 h7
                rcases b7 with ⟨e7,p7,r7⟩ | ⟨e7,p7,r7⟩ | ⟨e7,p7⟩
                · exfalso; omega
                · exfalso; omega
                · right; left; right; left; constructor <;> omega
              · have h7 := ratio (k+0)
                have c7 := cap (k+2)
                have b7 := back (k+0)
                simp only [Nat.add_zero] at b7 h7
                rcases b7 with ⟨e7,p7,r7⟩ | ⟨e7,p7,r7⟩ | ⟨e7,p7⟩
                · exfalso; omega
                · exfalso; omega
                · right; left; right; right; left; constructor <;> omega
              · exfalso; omega
            · have h6 := ratio (k+1)
              have c6 := cap (k+3)
              have b6 := back (k+1)
              simp only [Nat.add_assoc, Nat.reduceAdd] at b6 h6
              rcases b6 with ⟨e6,p6,r6⟩ | ⟨e6,p6,r6⟩ | ⟨e6,p6⟩
              · have h7 := ratio (k+0)
                have c7 := cap (k+2)
                have b7 := back (k+0)
                simp only [Nat.add_zero] at b7 h7
                rcases b7 with ⟨e7,p7,r7⟩ | ⟨e7,p7,r7⟩ | ⟨e7,p7⟩
                · exfalso; omega
                · right; left; left; constructor <;> omega
                · right; left; left; constructor <;> omega
              · exfalso; omega
              · exfalso; omega
      · have h3 := ratio (k+4)
        have c3 := cap (k+6)
        have b3 := back (k+4)
        simp only [Nat.add_assoc, Nat.reduceAdd] at b3 h3
        rcases b3 with ⟨e3,p3,r3⟩ | ⟨e3,p3,r3⟩ | ⟨e3,p3⟩
        · exfalso; omega
        · exfalso; omega
        · have h4 := ratio (k+3)
          have c4 := cap (k+5)
          have b4 := back (k+3)
          simp only [Nat.add_assoc, Nat.reduceAdd] at b4 h4
          rcases b4 with ⟨e4,p4,r4⟩ | ⟨e4,p4,r4⟩ | ⟨e4,p4⟩
          · have h5 := ratio (k+2)
            have c5 := cap (k+4)
            have b5 := back (k+2)
            simp only [Nat.add_assoc, Nat.reduceAdd] at b5 h5
            rcases b5 with ⟨e5,p5,r5⟩ | ⟨e5,p5,r5⟩ | ⟨e5,p5⟩
            · exfalso; omega
            · have h6 := ratio (k+1)
              have c6 := cap (k+3)
              have b6 := back (k+1)
              simp only [Nat.add_assoc, Nat.reduceAdd] at b6 h6
              rcases b6 with ⟨e6,p6,r6⟩ | ⟨e6,p6,r6⟩ | ⟨e6,p6⟩
              · have h7 := ratio (k+0)
                have c7 := cap (k+2)
                have b7 := back (k+0)
                simp only [Nat.add_zero] at b7 h7
                rcases b7 with ⟨e7,p7,r7⟩ | ⟨e7,p7,r7⟩ | ⟨e7,p7⟩
                · right; right; right; right; right; left; constructor <;> omega
                · exfalso; omega
                · exfalso; omega
              · have h7 := ratio (k+0)
                have c7 := cap (k+2)
                have b7 := back (k+0)
                simp only [Nat.add_zero] at b7 h7
                rcases b7 with ⟨e7,p7,r7⟩ | ⟨e7,p7,r7⟩ | ⟨e7,p7⟩
                · right; right; right; right; right; left; constructor <;> omega
                · right; right; right; right; right; left; constructor <;> omega
                · right; right; right; right; right; left; constructor <;> omega
              · have h7 := ratio (k+0)
                have c7 := cap (k+2)
                have b7 := back (k+0)
                simp only [Nat.add_zero] at b7 h7
                rcases b7 with ⟨e7,p7,r7⟩ | ⟨e7,p7,r7⟩ | ⟨e7,p7⟩
                · right; right; right; right; right; right; constructor <;> omega
                · exfalso; omega
                · right; right; right; right; right; left; constructor <;> omega
            · have h6 := ratio (k+1)
              have c6 := cap (k+3)
              have b6 := back (k+1)
              simp only [Nat.add_assoc, Nat.reduceAdd] at b6 h6
              rcases b6 with ⟨e6,p6,r6⟩ | ⟨e6,p6,r6⟩ | ⟨e6,p6⟩
              · have h7 := ratio (k+0)
                have c7 := cap (k+2)
                have b7 := back (k+0)
                simp only [Nat.add_zero] at b7 h7
                rcases b7 with ⟨e7,p7,r7⟩ | ⟨e7,p7,r7⟩ | ⟨e7,p7⟩
                · right; right; right; right; left; constructor <;> omega
                · exfalso; omega
                · right; right; right; left; constructor <;> omega
              · have h7 := ratio (k+0)
                have c7 := cap (k+2)
                have b7 := back (k+0)
                simp only [Nat.add_zero] at b7 h7
                rcases b7 with ⟨e7,p7,r7⟩ | ⟨e7,p7,r7⟩ | ⟨e7,p7⟩
                · right; right; right; right; right; left; constructor <;> omega
                · right; right; right; right; right; left; constructor <;> omega
                · exfalso; omega
              · have h7 := ratio (k+0)
                have c7 := cap (k+2)
                have b7 := back (k+0)
                simp only [Nat.add_zero] at b7 h7
                rcases b7 with ⟨e7,p7,r7⟩ | ⟨e7,p7,r7⟩ | ⟨e7,p7⟩
                · right; right; right; right; right; left; constructor <;> omega
                · exfalso; omega
                · right; right; right; right; right; left; constructor <;> omega
          · exfalso; omega
          · exfalso; omega
      · exfalso; omega
    · have h2 := ratio (k+5)
      have c2 := cap (k+7)
      have b2 := back (k+5)
      simp only [Nat.add_assoc, Nat.reduceAdd] at b2 h2
      rcases b2 with ⟨e2,p2,r2⟩ | ⟨e2,p2,r2⟩ | ⟨e2,p2⟩
      · have h3 := ratio (k+4)
        have c3 := cap (k+6)
        have b3 := back (k+4)
        simp only [Nat.add_assoc, Nat.reduceAdd] at b3 h3
        rcases b3 with ⟨e3,p3,r3⟩ | ⟨e3,p3,r3⟩ | ⟨e3,p3⟩
        · have h4 := ratio (k+3)
          have c4 := cap (k+5)
          have b4 := back (k+3)
          simp only [Nat.add_assoc, Nat.reduceAdd] at b4 h4
          rcases b4 with ⟨e4,p4,r4⟩ | ⟨e4,p4,r4⟩ | ⟨e4,p4⟩
          · exfalso; omega
          · have h5 := ratio (k+2)
            have c5 := cap (k+4)
            have b5 := back (k+2)
            simp only [Nat.add_assoc, Nat.reduceAdd] at b5 h5
            rcases b5 with ⟨e5,p5,r5⟩ | ⟨e5,p5,r5⟩ | ⟨e5,p5⟩
            · exfalso; omega
            · exfalso; omega
            · have h6 := ratio (k+1)
              have c6 := cap (k+3)
              have b6 := back (k+1)
              simp only [Nat.add_assoc, Nat.reduceAdd] at b6 h6
              rcases b6 with ⟨e6,p6,r6⟩ | ⟨e6,p6,r6⟩ | ⟨e6,p6⟩
              · have h7 := ratio (k+0)
                have c7 := cap (k+2)
                have b7 := back (k+0)
                simp only [Nat.add_zero] at b7 h7
                rcases b7 with ⟨e7,p7,r7⟩ | ⟨e7,p7,r7⟩ | ⟨e7,p7⟩
                · exfalso; omega
                · left; left; constructor <;> omega
                · left; left; constructor <;> omega
              · exfalso; omega
              · have h7 := ratio (k+0)
                have c7 := cap (k+2)
                have b7 := back (k+0)
                simp only [Nat.add_zero] at b7 h7
                rcases b7 with ⟨e7,p7,r7⟩ | ⟨e7,p7,r7⟩ | ⟨e7,p7⟩
                · exfalso; omega
                · left; right; constructor <;> omega
                · left; right; constructor <;> omega
          · exfalso; omega
        · exfalso; omega
        · exfalso; omega
      · have h3 := ratio (k+4)
        have c3 := cap (k+6)
        have b3 := back (k+4)
        simp only [Nat.add_assoc, Nat.reduceAdd] at b3 h3
        rcases b3 with ⟨e3,p3,r3⟩ | ⟨e3,p3,r3⟩ | ⟨e3,p3⟩
        · have h4 := ratio (k+3)
          have c4 := cap (k+5)
          have b4 := back (k+3)
          simp only [Nat.add_assoc, Nat.reduceAdd] at b4 h4
          rcases b4 with ⟨e4,p4,r4⟩ | ⟨e4,p4,r4⟩ | ⟨e4,p4⟩
          · exfalso; omega
          · exfalso; omega
          · have h5 := ratio (k+2)
            have c5 := cap (k+4)
            have b5 := back (k+2)
            simp only [Nat.add_assoc, Nat.reduceAdd] at b5 h5
            rcases b5 with ⟨e5,p5,r5⟩ | ⟨e5,p5,r5⟩ | ⟨e5,p5⟩
            · exfalso; omega
            · have h6 := ratio (k+1)
              have c6 := cap (k+3)
              have b6 := back (k+1)
              simp only [Nat.add_assoc, Nat.reduceAdd] at b6 h6
              rcases b6 with ⟨e6,p6,r6⟩ | ⟨e6,p6,r6⟩ | ⟨e6,p6⟩
              · have h7 := ratio (k+0)
                have c7 := cap (k+2)
                have b7 := back (k+0)
                simp only [Nat.add_zero] at b7 h7
                rcases b7 with ⟨e7,p7,r7⟩ | ⟨e7,p7,r7⟩ | ⟨e7,p7⟩
                · exfalso; omega
                · exfalso; omega
                · right; right; left; right; right; constructor <;> omega
              · exfalso; omega
              · exfalso; omega
            · have h6 := ratio (k+1)
              have c6 := cap (k+3)
              have b6 := back (k+1)
              simp only [Nat.add_assoc, Nat.reduceAdd] at b6 h6
              rcases b6 with ⟨e6,p6,r6⟩ | ⟨e6,p6,r6⟩ | ⟨e6,p6⟩
              · have h7 := ratio (k+0)
                have c7 := cap (k+2)
                have b7 := back (k+0)
                simp only [Nat.add_zero] at b7 h7
                rcases b7 with ⟨e7,p7,r7⟩ | ⟨e7,p7,r7⟩ | ⟨e7,p7⟩
                · right; right; left; right; left; constructor <;> omega
                · exfalso; omega
                · right; right; left; left; constructor <;> omega
              · have h7 := ratio (k+0)
                have c7 := cap (k+2)
                have b7 := back (k+0)
                simp only [Nat.add_zero] at b7 h7
                rcases b7 with ⟨e7,p7,r7⟩ | ⟨e7,p7,r7⟩ | ⟨e7,p7⟩
                · right; right; left; right; right; constructor <;> omega
                · right; right; left; right; right; constructor <;> omega
                · exfalso; omega
              · exfalso; omega
        · have h4 := ratio (k+3)
          have c4 := cap (k+5)
          have b4 := back (k+3)
          simp only [Nat.add_assoc, Nat.reduceAdd] at b4 h4
          rcases b4 with ⟨e4,p4,r4⟩ | ⟨e4,p4,r4⟩ | ⟨e4,p4⟩
          · exfalso; omega
          · exfalso; omega
          · exfalso; omega
        · exfalso; omega
      · exfalso; omega

-- Track the four forced updates. If the following sum survives
-- undivided, it is itself large enough to apply the high-pair argument.
lemma high_sum (i r t M : ℕ) (cap : ∀ j, a j ≤ M)
    (hr : a (i+1) = r) (ht : a (i+2) = t)
    (h : ¬ 3 ∣ t) (largeT : M < 2*t) (largeSum : M < r+t) :
    3 ∣ r ∨ 3 ∣ r+t := by
  by_contra! hn
  have eq : a (i+3) = step (r+t) := by rw [rec_step,hr,ht,add_comm]
  have bound : a (i+3) ≤ M := cap _
  have half : 2*a (i+3) = r+t := by
    rw [step,if_neg hn.2] at eq
    split at eq <;> omega
  have cls : r%3 = t%3 := same_class r t hn.1 h (by omega)
  apply high_pair M cap M (i+1)
  · change M < 2*a (i+2); omega
  · change M < 2*a (i+3); omega
  · change a (i+2)%3 = a (i+3)%3; omega
  · change ¬ 3 ∣ a (i+2); omega
  · change a (i+2) ≤ a (i+3)+M ∧ a (i+3) ≤ a (i+2)+M
    have := cap (i+2)
    omega

lemma forecast (i x y : ℕ) (hx : a (i+1) = x) (hy : a (i+2) = y)
    (cap : ∀ j, a j ≤ x+y) (odd : ¬ 2 ∣ x+y) (third : ¬ 3 ∣ x+y)
    (res : y%6=3) (nine : 9 ∣ 3*(x+y)+2*y) :
    36 ∣ 15*x+22*y ∨ 54 ∣ 15*x+22*y ∨
    (4*y ≤ 3*x ∧ (27 ∣ 3*x+5*y ∨ 54 ∣ 21*x+32*y)) := by
  have p : a (i+3) = x+y := by rw [rec_step,hy,hx,add_comm,step,if_neg third,if_neg odd]
  have z : 2*a (i+4) = x+2*y := by
    have hz : a (i+4) = step (a (i+3)+a (i+2)) := rec_step (i+1)
    rw [p, hy, step, if_neg (by omega),if_pos (by omega)] at hz
    omega
  have w : 6*a (i+5) = 3*x+4*y := by
    have hw : a (i+5) = step (a (i+4)+a (i+3)) := rec_step (i+2)
    rw [p, step, if_pos (by omega)] at hw
    omega
  have r : 9*a (i+6) = 3*x+5*y := by
    have hr : a (i+6) = step (a (i+5)+a (i+4)) := rec_step (i+3)
    rw [step, if_pos (by omega)] at hr
    omega
  have T : 18*(a (i+6)+a (i+5)) = 15*x+22*y := by omega
  by_cases b : 2 ∣ a (i+6)+a (i+5)
  · left; omega
  by_cases c : 3 ∣ a (i+6)+a (i+5)
  · right; left; omega
  have t : a (i+7) = a (i+6)+a (i+5) := by
    have e : a (i+7) = step (a (i+6)+a (i+5)) := rec_step (i+4)
    rwa [step,if_neg c,if_neg b] at e
  have hmax := cap (i+7)
  have necessary := high_sum (i+5) (a (i+6)) (a (i+6)+a (i+5)) (x+y) cap rfl t c
    (by omega) (by omega)
  right; right; omega

set_option maxRecDepth 8000 in
lemma initial : a 200 = 1467652814 := by decide +kernel

lemma away (n x y : ℕ) (hx : a (n+1) = x) (hy : a (n+2) = y)
    (big : 1467652814 ≤ x+y) : 3*x ≠ 4*y := by
  intro h
  have hc := primitive n
  rw [hx,hy] at hc
  have dx : x-y ∣ x := ⟨4,by omega⟩
  have dy : x-y ∣ y := ⟨3,by omega⟩
  have d := Nat.dvd_gcd dx dy
  rw [hc.gcd_eq_one] at d
  have := Nat.eq_one_of_dvd_one d
  omega

def H1 : Prop :=
  ∀ n : ℕ, 9 ≤ n →
    let x := a (n+1)
    let y := a (n+2)
    1467652814 ≤ x+y → ¬ 2 ∣ x+y → ¬ 3 ∣ x+y → y%6 = 3 →
    9 ∣ 3*(x+y)+2*y →
    (36 ∣ 15*x+22*y ∨ 54 ∣ 15*x+22*y) →
    ((2337*y ≤ 2225*x ∧ 463*x ≤ 489*y) ∨
      (2883*y ≤ 2719*x ∧ 653*x ≤ 699*y)) →
    ∃ k : ℕ, x+y < a k

def H2 : Prop :=
  ∀ n : ℕ, 9 ≤ n →
    let x := a (n+1)
    let y := a (n+2)
    1467652814 ≤ x+y → ¬ 2 ∣ x+y → ¬ 3 ∣ x+y → y%6 = 3 →
    9 ∣ 3*(x+y)+2*y →
    (36 ∣ 15*x+22*y ∨ 54 ∣ 15*x+22*y) →
    ((16*y ≤ 13*x ∧ 25*x ≤ 31*y) ∨
      (591*y ≤ 475*x ∧ 1219*x ≤ 1527*y) ∨
      (2859*y ≤ 2281*x ∧ 587*x ≤ 741*y) ∨
      (2013*y ≤ 1579*x ∧ 143*x ≤ 183*y) ∨
      (3351*y ≤ 2609*x ∧ 679*x ≤ 879*y)) →
    ∃ k : ℕ, x+y < a k

def H3 : Prop :=
  ∀ n : ℕ, 9 ≤ n →
    let x := a (n+1)
    let y := a (n+2)
    1467652814 ≤ x+y → ¬ 2 ∣ x+y → ¬ 3 ∣ x+y → y%6 = 3 →
    9 ∣ 3*(x+y)+2*y →
    (36 ∣ 15*x+22*y ∨ 54 ∣ 15*x+22*y) →
    ((38*y ≤ 29*x ∧ 259*x ≤ 340*y) ∨
      (372*y ≤ 283*x ∧ 1034*x ≤ 1365*y) ∨
      (152*y ≤ 115*x ∧ 3*x ≤ 4*y)) →
    ∃ k : ℕ, x+y < a k

def H4 : Prop :=
  ∀ n : ℕ, 9 ≤ n →
    let x := a (n+1)
    let y := a (n+2)
    1467652814 ≤ x+y → ¬ 2 ∣ x+y → ¬ 3 ∣ x+y → y%6 = 3 →
    9 ∣ 3*(x+y)+2*y →
    (36 ∣ 15*x+22*y ∨ 54 ∣ 15*x+22*y ∨ 27 ∣ 3*x+5*y ∨ 54 ∣ 21*x+32*y) →
    ((1917*y ≤ 1435*x ∧ 1349*x ≤ 1809*y) ∨
      (369*y ≤ 275*x ∧ 983*x ≤ 1323*y) ∨
      (3375*y ≤ 2507*x ∧ 991*x ≤ 1359*y) ∨
      (1251*y ≤ 911*x ∧ 1181*x ≤ 1629*y)) →
    ∃ k : ℕ, x+y < a k

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a069199_R2.H2 := by
  intro h1 h2 h3 h4 i
  dsimp only
  intro ho ht hy hd
  by_contra! cap
  have big := cap 200
  rw [initial] at big
  have hi : 9 ≤ i := by
    by_contra! hs
    interval_cases i <;> revert big <;> decide
  have ha := away i _ _ rfl rfl big
  have hnext := forecast i _ _ rfl rfl cap ho ht hy hd
  have aux : 3 * a (i+1) ≤ 4 * a (i+2) →
      (36 ∣ 15*a (i+1)+22*a (i+2) ∨ 54 ∣ 15*a (i+1)+22*a (i+2)) := by
    intro h
    rcases hnext with h | h | ⟨h',_⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (ha (Nat.le_antisymm h h'))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hi
  simp only [Nat.add_assoc, Nat.reduceAdd] at aux
  have ranges := narrow k _ _ rfl rfl cap ho ht hy
  have nope : ¬ ∃ j, a (k+10)+a (k+11) < a j := by
    rintro ⟨j,hj⟩
    exact (cap j).not_gt hj
  rcases ranges with h | h | h | h
  · exact nope (h1 _ hi big ho ht hy hd (aux (by rcases h with h | h <;> omega)) h)
  · exact nope (h2 _ hi big ho ht hy hd (aux (by rcases h with h | h | h | h | h <;> omega)) h)
  · exact nope (h3 _ hi big ho ht hy hd (aux (by rcases h with h | h | h <;> omega)) h)
  · exact nope (h4 _ hi big ho ht hy hd (hnext.imp_right (fun v => v.imp_right And.right)) h)

end OMA.R_oeis_a069199_R2_H2_R1
