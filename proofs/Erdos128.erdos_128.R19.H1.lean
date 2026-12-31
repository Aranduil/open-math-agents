-- Credit: @GusEllerm
import OMAReductions.R_Erdos128_erdos_128_R19

open Finset

namespace Erdos128R19H1Proof

private def qTerm (a : Fin 5 → ℚ) (i : Fin 5) (ch : Fin 3) : ℚ :=
  let r := ∑ j : Fin 5, a j
  let w := a (i + 1) + a (i + 4)
  match ch with
  | 0 => 0
  | 1 => w * (3 * w - (21 / 10 : ℚ) * r + a i / 2 + (a (i + 4) + a (i + 2))) / 4
  | 2 => w * (3 * w - (21 / 10 : ℚ) * r + a i / 2 + (a (i + 1) + a (i + 3))) / 4

private def rhsSum (a : Fin 5 → ℚ) : ℚ :=
  let r := ∑ j : Fin 5, a j
  ∑ i : Fin 5, (a (i + 1) + a (i + 4) - 2 * r / 5) ^ 2

private def lhsSum (a : Fin 5 → ℚ) (ch : Fin 5 → Fin 3) : ℚ :=
  ∑ i : Fin 5, qTerm a i (ch i)

private def swap12 : Fin 3 → Fin 3
  | 0 => 0
  | 1 => 2
  | 2 => 1

private def actA (ref : Bool) (k : Fin 5) (a : Fin 5 → ℚ) : Fin 5 → ℚ :=
  fun i => if ref then a (-i + k) else a (i + k)

private def actCh (ref : Bool) (k : Fin 5) (ch : Fin 5 → Fin 3) : Fin 5 → Fin 3 :=
  fun i => if ref then swap12 (ch (-i + k)) else ch (i + k)

private lemma sum_actA (ref : Bool) (k : Fin 5) (a : Fin 5 → ℚ) :
    ∑ j : Fin 5, actA ref k a j = ∑ j : Fin 5, a j := by
  cases ref
  · simp only [actA, Bool.false_eq_true, ↓reduceIte]
    exact Equiv.sum_comp (Equiv.addRight k) a
  · simp only [actA, ↓reduceIte]
    let e : Fin 5 ≃ Fin 5 := (Equiv.neg (Fin 5)).trans (Equiv.addRight k)
    exact Equiv.sum_comp e a

private lemma rhsSum_actA (ref : Bool) (k : Fin 5) (a : Fin 5 → ℚ) :
    rhsSum (actA ref k a) = rhsSum a := by
  unfold rhsSum
  rw [sum_actA]
  cases ref
  · simp only [actA, Bool.false_eq_true, ↓reduceIte]
    have h := Equiv.sum_comp (Equiv.addRight k)
      (fun i : Fin 5 => (a (i + 1) + a (i + 4) - 2 * (∑ j, a j) / 5) ^ 2)
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (a (i + 1 + k) + a (i + 4 + k) - 2 * (∑ j, a j) / 5) ^ 2 =
      (a (i + k + 1) + a (i + k + 4) - 2 * (∑ j, a j) / 5) ^ 2
    rw [add_right_comm i 1 k, add_right_comm i 4 k]
  · simp only [actA, ↓reduceIte]
    let e : Fin 5 ≃ Fin 5 := (Equiv.neg (Fin 5)).trans (Equiv.addRight k)
    have h := Equiv.sum_comp e
      (fun i : Fin 5 => (a (i + 1) + a (i + 4) - 2 * (∑ j, a j) / 5) ^ 2)
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : -(i + 1) + k = -i + k + 4 := by
      have : (-1 : Fin 5) = 4 := by decide
      rw [neg_add, add_right_comm, this]
    have h4 : -(i + 4) + k = -i + k + 1 := by
      have : (-4 : Fin 5) = 1 := by decide
      rw [neg_add, add_right_comm, this]
    change (a (-(i + 1) + k) + a (-(i + 4) + k) - 2 * (∑ j, a j) / 5) ^ 2 =
      (a (-i + k + 1) + a (-i + k + 4) - 2 * (∑ j, a j) / 5) ^ 2
    rw [h1, h4]
    ring

private lemma lhsSum_act (ref : Bool) (k : Fin 5) (a : Fin 5 → ℚ) (ch : Fin 5 → Fin 3) :
    lhsSum (actA ref k a) (actCh ref k ch) = lhsSum a ch := by
  unfold lhsSum
  cases ref
  · have h := Equiv.sum_comp (Equiv.addRight k) (fun i : Fin 5 => qTerm a i (ch i))
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs := sum_actA false k a
    change qTerm (actA false k a) i (ch (i + k)) = qTerm a (i + k) (ch (i + k))
    simp only [qTerm, hs]
    simp only [actA, Bool.false_eq_true, ↓reduceIte]
    rw [add_right_comm i 1 k, add_right_comm i 2 k, add_right_comm i 3 k, add_right_comm i 4 k]
  · let e : Fin 5 ≃ Fin 5 := (Equiv.neg (Fin 5)).trans (Equiv.addRight k)
    have h := Equiv.sum_comp e (fun i : Fin 5 => qTerm a i (ch i))
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs := sum_actA true k a
    have h1 : -(i + 1) + k = -i + k + 4 := by
      have : (-1 : Fin 5) = 4 := by decide
      rw [neg_add, add_right_comm, this]
    have h2 : -(i + 2) + k = -i + k + 3 := by
      have : (-2 : Fin 5) = 3 := by decide
      rw [neg_add, add_right_comm, this]
    have h3 : -(i + 3) + k = -i + k + 2 := by
      have : (-3 : Fin 5) = 2 := by decide
      rw [neg_add, add_right_comm, this]
    have h4 : -(i + 4) + k = -i + k + 1 := by
      have : (-4 : Fin 5) = 1 := by decide
      rw [neg_add, add_right_comm, this]
    change qTerm (actA true k a) i (swap12 (ch (-i + k))) = qTerm a (-i + k) (ch (-i + k))
    simp only [qTerm, hs]
    simp only [actA, ↓reduceIte, h1, h2, h3, h4]
    generalize ch (-i + k) = c
    fin_cases c <;> simp only [swap12] <;> ring

private def q5 (r a_i a_p1 a_p2 a_p3 a_p4 : ℚ) (ch : Fin 3) : ℚ :=
  let w := a_p1 + a_p4
  match ch with
  | 0 => 0
  | 1 => w * (3 * w - (21 / 10 : ℚ) * r + a_i / 2 + (a_p4 + a_p2)) / 4
  | 2 => w * (3 * w - (21 / 10 : ℚ) * r + a_i / 2 + (a_p1 + a_p3)) / 4

private def diff5 (a0 a1 a2 a3 a4 : ℚ) (c0 c1 c2 c3 c4 : Fin 3) : ℚ :=
  let r := a0 + a1 + a2 + a3 + a4
  ((a1 + a4 - 2 * r / 5) ^ 2 + (a2 + a0 - 2 * r / 5) ^ 2 + (a3 + a1 - 2 * r / 5) ^ 2 +
   (a4 + a2 - 2 * r / 5) ^ 2 + (a0 + a3 - 2 * r / 5) ^ 2) -
  (q5 r a0 a1 a2 a3 a4 c0 + q5 r a1 a2 a3 a4 a0 c1 + q5 r a2 a3 a4 a0 a1 c2 +
   q5 r a3 a4 a0 a1 a2 c3 + q5 r a4 a0 a1 a2 a3 c4)

private lemma rhs_sub_lhs_eq_diff5 (a : Fin 5 → ℚ) (ch : Fin 5 → Fin 3) :
    rhsSum a - lhsSum a ch = diff5 (a 0) (a 1) (a 2) (a 3) (a 4) (ch 0) (ch 1) (ch 2) (ch 3) (ch 4) := by
  simp only [rhsSum, lhsSum, qTerm, diff5, q5, Fin.sum_univ_five]
  have h01 : (0 : Fin 5) + 1 = 1 := by decide
  have h02 : (0 : Fin 5) + 2 = 2 := by decide
  have h03 : (0 : Fin 5) + 3 = 3 := by decide
  have h04 : (0 : Fin 5) + 4 = 4 := by decide
  have h11 : (1 : Fin 5) + 1 = 2 := by decide
  have h12 : (1 : Fin 5) + 2 = 3 := by decide
  have h13 : (1 : Fin 5) + 3 = 4 := by decide
  have h14 : (1 : Fin 5) + 4 = 0 := by decide
  have h21 : (2 : Fin 5) + 1 = 3 := by decide
  have h22 : (2 : Fin 5) + 2 = 4 := by decide
  have h23 : (2 : Fin 5) + 3 = 0 := by decide
  have h24 : (2 : Fin 5) + 4 = 1 := by decide
  have h31 : (3 : Fin 5) + 1 = 4 := by decide
  have h32 : (3 : Fin 5) + 2 = 0 := by decide
  have h33 : (3 : Fin 5) + 3 = 1 := by decide
  have h34 : (3 : Fin 5) + 4 = 2 := by decide
  have h41 : (4 : Fin 5) + 1 = 0 := by decide
  have h42 : (4 : Fin 5) + 2 = 1 := by decide
  have h43 : (4 : Fin 5) + 3 = 2 := by decide
  have h44 : (4 : Fin 5) + 4 = 3 := by decide
  simp only [h01, h02, h03, h04, h11, h12, h13, h14, h21, h22, h23, h24,
    h31, h32, h33, h34, h41, h42, h43, h44]

private lemma orb_0 (a0 a1 a2 a3 a4 : ℚ) :
    0 ≤ diff5 a0 a1 a2 a3 a4 0 0 0 0 0 := by
  have hsos : 0 ≤ (6 / 5 : ℚ) * (a0 + (-2 / 3 : ℚ) * a1 + (1 / 6 : ℚ) * a2 + (1 / 6 : ℚ) * a3 + (-2 / 3 : ℚ) * a4) ^ 2 + (7 / 6 : ℚ) * ((-4 / 7 : ℚ) * a1 + a2 + (-5 / 7 : ℚ) * a3 + (2 / 7 : ℚ) * a4) ^ 2 + (4 / 7 : ℚ) * ((-1 / 4 : ℚ) * a1 + a3 + (-3 / 4 : ℚ) * a4) ^ 2 + (1 / 4 : ℚ) * (a1 + (-a4)) ^ 2 := by positivity
  have hid : diff5 a0 a1 a2 a3 a4 0 0 0 0 0 = (6 / 5 : ℚ) * (a0 + (-2 / 3 : ℚ) * a1 + (1 / 6 : ℚ) * a2 + (1 / 6 : ℚ) * a3 + (-2 / 3 : ℚ) * a4) ^ 2 + (7 / 6 : ℚ) * ((-4 / 7 : ℚ) * a1 + a2 + (-5 / 7 : ℚ) * a3 + (2 / 7 : ℚ) * a4) ^ 2 + (4 / 7 : ℚ) * ((-1 / 4 : ℚ) * a1 + a3 + (-3 / 4 : ℚ) * a4) ^ 2 + (1 / 4 : ℚ) * (a1 + (-a4)) ^ 2 := by
    simp only [diff5, q5]
    ring
  linarith

private lemma orb_1 (a0 a1 a2 a3 a4 : ℚ) :
    0 ≤ diff5 a0 a1 a2 a3 a4 0 0 0 0 1 := by
  have hsos : 0 ≤ (6 / 5 : ℚ) * ((-53 / 96 : ℚ) * a0 + a1 + (-2 / 3 : ℚ) * a2 + (9 / 32 : ℚ) * a3 + (1 / 6 : ℚ) * a4) ^ 2 + (7 / 6 : ℚ) * ((-47 / 112 : ℚ) * a0 + (2 / 7 : ℚ) * a2 + (-9 / 16 : ℚ) * a3 + a4) ^ 2 + (4 / 7 : ℚ) * ((9 / 32 : ℚ) * a0 + a2 + (-7 / 32 : ℚ) * a3) ^ 2 + (459 / 1280 : ℚ) * (a0 + (-29 / 51 : ℚ) * a3) ^ 2 + (2 / 17 : ℚ) * (a3) ^ 2 := by positivity
  have hid : diff5 a0 a1 a2 a3 a4 0 0 0 0 1 = (6 / 5 : ℚ) * ((-53 / 96 : ℚ) * a0 + a1 + (-2 / 3 : ℚ) * a2 + (9 / 32 : ℚ) * a3 + (1 / 6 : ℚ) * a4) ^ 2 + (7 / 6 : ℚ) * ((-47 / 112 : ℚ) * a0 + (2 / 7 : ℚ) * a2 + (-9 / 16 : ℚ) * a3 + a4) ^ 2 + (4 / 7 : ℚ) * ((9 / 32 : ℚ) * a0 + a2 + (-7 / 32 : ℚ) * a3) ^ 2 + (459 / 1280 : ℚ) * (a0 + (-29 / 51 : ℚ) * a3) ^ 2 + (2 / 17 : ℚ) * (a3) ^ 2 := by
    simp only [diff5, q5]
    ring
  linarith

private lemma orb_2 (a0 a1 a2 a3 a4 : ℚ) :
    0 ≤ diff5 a0 a1 a2 a3 a4 0 0 0 1 1 := by
  have hsos : 0 ≤ (6 / 5 : ℚ) * ((-53 / 96 : ℚ) * a0 + a1 + (-43 / 96 : ℚ) * a2 + (9 / 32 : ℚ) * a3 + (37 / 96 : ℚ) * a4) ^ 2 + (6119 / 7680 : ℚ) * ((-1591 / 6119 : ℚ) * a0 + (439 / 6119 : ℚ) * a2 + (-4071 / 6119 : ℚ) * a3 + a4) ^ 2 + (27187 / 48952 : ℚ) * (a0 + (31145 / 54374 : ℚ) * a2 + (-9937 / 54374 : ℚ) * a3) ^ 2 + (259193 / 869984 : ℚ) * (a2 + (-78439 / 259193 : ℚ) * a3) ^ 2 + (60024 / 259193 : ℚ) * (a3) ^ 2 := by positivity
  have hid : diff5 a0 a1 a2 a3 a4 0 0 0 1 1 = (6 / 5 : ℚ) * ((-53 / 96 : ℚ) * a0 + a1 + (-43 / 96 : ℚ) * a2 + (9 / 32 : ℚ) * a3 + (37 / 96 : ℚ) * a4) ^ 2 + (6119 / 7680 : ℚ) * ((-1591 / 6119 : ℚ) * a0 + (439 / 6119 : ℚ) * a2 + (-4071 / 6119 : ℚ) * a3 + a4) ^ 2 + (27187 / 48952 : ℚ) * (a0 + (31145 / 54374 : ℚ) * a2 + (-9937 / 54374 : ℚ) * a3) ^ 2 + (259193 / 869984 : ℚ) * (a2 + (-78439 / 259193 : ℚ) * a3) ^ 2 + (60024 / 259193 : ℚ) * (a3) ^ 2 := by
    simp only [diff5, q5]
    ring
  linarith

private lemma orb_3 (a0 a1 a2 a3 a4 : ℚ) :
    0 ≤ diff5 a0 a1 a2 a3 a4 0 0 0 1 2 := by
  have hsos : 0 ≤ (6 / 5 : ℚ) * ((-43 / 96 : ℚ) * a0 + a1 + (-43 / 96 : ℚ) * a2 + (37 / 96 : ℚ) * a3 + (37 / 96 : ℚ) * a4) ^ 2 + (6119 / 7680 : ℚ) * ((439 / 6119 : ℚ) * a0 + (-1961 / 6119 : ℚ) * a2 + a3 + (-4441 / 6119 : ℚ) * a4) ^ 2 + (2938 / 6119 : ℚ) * (a0 + (24727 / 47008 : ℚ) * a2 + (-20937 / 47008 : ℚ) * a4) ^ 2 + (211961 / 752128 : ℚ) * ((-11783 / 211961 : ℚ) * a2 + a4) ^ 2 + (56952 / 211961 : ℚ) * (a2) ^ 2 := by positivity
  have hid : diff5 a0 a1 a2 a3 a4 0 0 0 1 2 = (6 / 5 : ℚ) * ((-43 / 96 : ℚ) * a0 + a1 + (-43 / 96 : ℚ) * a2 + (37 / 96 : ℚ) * a3 + (37 / 96 : ℚ) * a4) ^ 2 + (6119 / 7680 : ℚ) * ((439 / 6119 : ℚ) * a0 + (-1961 / 6119 : ℚ) * a2 + a3 + (-4441 / 6119 : ℚ) * a4) ^ 2 + (2938 / 6119 : ℚ) * (a0 + (24727 / 47008 : ℚ) * a2 + (-20937 / 47008 : ℚ) * a4) ^ 2 + (211961 / 752128 : ℚ) * ((-11783 / 211961 : ℚ) * a2 + a4) ^ 2 + (56952 / 211961 : ℚ) * (a2) ^ 2 := by
    simp only [diff5, q5]
    ring
  linarith

private lemma orb_4 (a0 a1 a2 a3 a4 : ℚ) :
    0 ≤ diff5 a0 a1 a2 a3 a4 0 0 0 2 1 := by
  have hsos : 0 ≤ (6 / 5 : ℚ) * ((-53 / 96 : ℚ) * a0 + a1 + (-53 / 96 : ℚ) * a2 + (9 / 32 : ℚ) * a3 + (9 / 32 : ℚ) * a4) ^ 2 + (1613 / 2560 : ℚ) * ((93 / 1613 : ℚ) * a0 + (-387 / 1613 : ℚ) * a2 + a3 + (-1267 / 1613 : ℚ) * a4) ^ 2 + (2938 / 4839 : ℚ) * (a0 + (28489 / 47008 : ℚ) * a2 + (-9495 / 47008 : ℚ) * a4) ^ 2 + (263225 / 752128 : ℚ) * (a2 + (-6087 / 263225 : ℚ) * a4) ^ 2 + (56952 / 263225 : ℚ) * (a4) ^ 2 := by positivity
  have hid : diff5 a0 a1 a2 a3 a4 0 0 0 2 1 = (6 / 5 : ℚ) * ((-53 / 96 : ℚ) * a0 + a1 + (-53 / 96 : ℚ) * a2 + (9 / 32 : ℚ) * a3 + (9 / 32 : ℚ) * a4) ^ 2 + (1613 / 2560 : ℚ) * ((93 / 1613 : ℚ) * a0 + (-387 / 1613 : ℚ) * a2 + a3 + (-1267 / 1613 : ℚ) * a4) ^ 2 + (2938 / 4839 : ℚ) * (a0 + (28489 / 47008 : ℚ) * a2 + (-9495 / 47008 : ℚ) * a4) ^ 2 + (263225 / 752128 : ℚ) * (a2 + (-6087 / 263225 : ℚ) * a4) ^ 2 + (56952 / 263225 : ℚ) * (a4) ^ 2 := by
    simp only [diff5, q5]
    ring
  linarith

private lemma orb_5 (a0 a1 a2 a3 a4 : ℚ) :
    0 ≤ diff5 a0 a1 a2 a3 a4 0 0 1 0 1 := by
  have hsos : 0 ≤ (6 / 5 : ℚ) * ((37 / 96 : ℚ) * a0 + (-1 / 2 : ℚ) * a1 + a2 + (-9 / 32 : ℚ) * a3 + (1 / 6 : ℚ) * a4) ^ 2 + (7 / 6 : ℚ) * ((-65 / 112 : ℚ) * a0 + (3 / 8 : ℚ) * a1 + (-39 / 112 : ℚ) * a3 + a4) ^ 2 + (1809 / 4480 : ℚ) * (a0 + (763 / 3618 : ℚ) * a1 + (61 / 3618 : ℚ) * a3) ^ 2 + (244057 / 926208 : ℚ) * ((-28103 / 244057 : ℚ) * a1 + a3) ^ 2 + (58448 / 244057 : ℚ) * (a1) ^ 2 := by positivity
  have hid : diff5 a0 a1 a2 a3 a4 0 0 1 0 1 = (6 / 5 : ℚ) * ((37 / 96 : ℚ) * a0 + (-1 / 2 : ℚ) * a1 + a2 + (-9 / 32 : ℚ) * a3 + (1 / 6 : ℚ) * a4) ^ 2 + (7 / 6 : ℚ) * ((-65 / 112 : ℚ) * a0 + (3 / 8 : ℚ) * a1 + (-39 / 112 : ℚ) * a3 + a4) ^ 2 + (1809 / 4480 : ℚ) * (a0 + (763 / 3618 : ℚ) * a1 + (61 / 3618 : ℚ) * a3) ^ 2 + (244057 / 926208 : ℚ) * ((-28103 / 244057 : ℚ) * a1 + a3) ^ 2 + (58448 / 244057 : ℚ) * (a1) ^ 2 := by
    simp only [diff5, q5]
    ring
  linarith

private lemma orb_6 (a0 a1 a2 a3 a4 : ℚ) :
    0 ≤ diff5 a0 a1 a2 a3 a4 0 0 1 0 2 := by
  have hsos : 0 ≤ (6 / 5 : ℚ) * ((9 / 32 : ℚ) * a0 + (-1 / 2 : ℚ) * a1 + a2 + (-37 / 96 : ℚ) * a3 + (1 / 6 : ℚ) * a4) ^ 2 + (7 / 6 : ℚ) * ((-9 / 16 : ℚ) * a0 + (3 / 8 : ℚ) * a1 + (-37 / 112 : ℚ) * a3 + a4) ^ 2 + (1991 / 4480 : ℚ) * ((21 / 362 : ℚ) * a0 + (21 / 362 : ℚ) * a1 + a3) ^ 2 + (24043 / 92672 : ℚ) * (a0 + (12821 / 24043 : ℚ) * a1) ^ 2 + (4464 / 24043 : ℚ) * (a1) ^ 2 := by positivity
  have hid : diff5 a0 a1 a2 a3 a4 0 0 1 0 2 = (6 / 5 : ℚ) * ((9 / 32 : ℚ) * a0 + (-1 / 2 : ℚ) * a1 + a2 + (-37 / 96 : ℚ) * a3 + (1 / 6 : ℚ) * a4) ^ 2 + (7 / 6 : ℚ) * ((-9 / 16 : ℚ) * a0 + (3 / 8 : ℚ) * a1 + (-37 / 112 : ℚ) * a3 + a4) ^ 2 + (1991 / 4480 : ℚ) * ((21 / 362 : ℚ) * a0 + (21 / 362 : ℚ) * a1 + a3) ^ 2 + (24043 / 92672 : ℚ) * (a0 + (12821 / 24043 : ℚ) * a1) ^ 2 + (4464 / 24043 : ℚ) * (a1) ^ 2 := by
    simp only [diff5, q5]
    ring
  linarith

private lemma orb_7 (a0 a1 a2 a3 a4 : ℚ) :
    0 ≤ diff5 a0 a1 a2 a3 a4 0 0 1 1 1 := by
  have hsos : 0 ≤ (39 / 40 : ℚ) * (a0 + (-16 / 39 : ℚ) * a1 + (8 / 13 : ℚ) * a2 + (3 / 26 : ℚ) * a3 + (-37 / 78 : ℚ) * a4) ^ 2 + (943 / 1248 : ℚ) * ((512 / 943 : ℚ) * a1 + (168 / 943 : ℚ) * a2 + (-261 / 943 : ℚ) * a3 + a4) ^ 2 + (16187 / 37720 : ℚ) * ((11105 / 32374 : ℚ) * a1 + (-12785 / 32374 : ℚ) * a2 + a3) ^ 2 + (149001 / 517984 : ℚ) * (a1 + (-55063 / 149001 : ℚ) * a2) ^ 2 + (33611 / 149001 : ℚ) * (a2) ^ 2 := by positivity
  have hid : diff5 a0 a1 a2 a3 a4 0 0 1 1 1 = (39 / 40 : ℚ) * (a0 + (-16 / 39 : ℚ) * a1 + (8 / 13 : ℚ) * a2 + (3 / 26 : ℚ) * a3 + (-37 / 78 : ℚ) * a4) ^ 2 + (943 / 1248 : ℚ) * ((512 / 943 : ℚ) * a1 + (168 / 943 : ℚ) * a2 + (-261 / 943 : ℚ) * a3 + a4) ^ 2 + (16187 / 37720 : ℚ) * ((11105 / 32374 : ℚ) * a1 + (-12785 / 32374 : ℚ) * a2 + a3) ^ 2 + (149001 / 517984 : ℚ) * (a1 + (-55063 / 149001 : ℚ) * a2) ^ 2 + (33611 / 149001 : ℚ) * (a2) ^ 2 := by
    simp only [diff5, q5]
    ring
  linarith

private lemma orb_8 (a0 a1 a2 a3 a4 : ℚ) :
    0 ≤ diff5 a0 a1 a2 a3 a4 0 0 1 1 2 := by
  have hsos : 0 ≤ (39 / 40 : ℚ) * ((-37 / 78 : ℚ) * a0 + (8 / 13 : ℚ) * a1 + (-2 / 13 : ℚ) * a2 + (-7 / 26 : ℚ) * a3 + a4) ^ 2 + (73 / 104 : ℚ) * ((42 / 73 : ℚ) * a0 + (-51 / 146 : ℚ) * a1 + a2 + (-63 / 146 : ℚ) * a3) ^ 2 + (801 / 1460 : ℚ) * ((1895 / 6408 : ℚ) * a0 + (655 / 2136 : ℚ) * a1 + a3) ^ 2 + (46195 / 205056 : ℚ) * (a0 + (20697 / 46195 : ℚ) * a1) ^ 2 + (8006 / 46195 : ℚ) * (a1) ^ 2 := by positivity
  have hid : diff5 a0 a1 a2 a3 a4 0 0 1 1 2 = (39 / 40 : ℚ) * ((-37 / 78 : ℚ) * a0 + (8 / 13 : ℚ) * a1 + (-2 / 13 : ℚ) * a2 + (-7 / 26 : ℚ) * a3 + a4) ^ 2 + (73 / 104 : ℚ) * ((42 / 73 : ℚ) * a0 + (-51 / 146 : ℚ) * a1 + a2 + (-63 / 146 : ℚ) * a3) ^ 2 + (801 / 1460 : ℚ) * ((1895 / 6408 : ℚ) * a0 + (655 / 2136 : ℚ) * a1 + a3) ^ 2 + (46195 / 205056 : ℚ) * (a0 + (20697 / 46195 : ℚ) * a1) ^ 2 + (8006 / 46195 : ℚ) * (a1) ^ 2 := by
    simp only [diff5, q5]
    ring
  linarith

private lemma orb_9 (a0 a1 a2 a3 a4 : ℚ) :
    0 ≤ diff5 a0 a1 a2 a3 a4 0 0 1 2 1 := by
  have hsos : 0 ≤ (39 / 40 : ℚ) * (a0 + (-16 / 39 : ℚ) * a1 + (29 / 39 : ℚ) * a2 + (3 / 26 : ℚ) * a3 + (-9 / 26 : ℚ) * a4) ^ 2 + (253 / 416 : ℚ) * ((140 / 253 : ℚ) * a1 + (42 / 253 : ℚ) * a2 + (-93 / 253 : ℚ) * a3 + a4) ^ 2 + (2545 / 6072 : ℚ) * ((-2683 / 5090 : ℚ) * a1 + a2 + (-447 / 1018 : ℚ) * a3) ^ 2 + (26389 / 81440 : ℚ) * ((4915 / 26389 : ℚ) * a1 + a3) ^ 2 + (32587 / 131945 : ℚ) * (a1) ^ 2 := by positivity
  have hid : diff5 a0 a1 a2 a3 a4 0 0 1 2 1 = (39 / 40 : ℚ) * (a0 + (-16 / 39 : ℚ) * a1 + (29 / 39 : ℚ) * a2 + (3 / 26 : ℚ) * a3 + (-9 / 26 : ℚ) * a4) ^ 2 + (253 / 416 : ℚ) * ((140 / 253 : ℚ) * a1 + (42 / 253 : ℚ) * a2 + (-93 / 253 : ℚ) * a3 + a4) ^ 2 + (2545 / 6072 : ℚ) * ((-2683 / 5090 : ℚ) * a1 + a2 + (-447 / 1018 : ℚ) * a3) ^ 2 + (26389 / 81440 : ℚ) * ((4915 / 26389 : ℚ) * a1 + a3) ^ 2 + (32587 / 131945 : ℚ) * (a1) ^ 2 := by
    simp only [diff5, q5]
    ring
  linarith

private lemma orb_10 (a0 a1 a2 a3 a4 : ℚ) :
    0 ≤ diff5 a0 a1 a2 a3 a4 0 0 2 0 1 := by
  have hsos : 0 ≤ (6 / 5 : ℚ) * ((37 / 96 : ℚ) * a0 + (-1 / 2 : ℚ) * a1 + a2 + (-9 / 32 : ℚ) * a3 + (1 / 6 : ℚ) * a4) ^ 2 + (7 / 6 : ℚ) * ((-65 / 112 : ℚ) * a0 + (27 / 56 : ℚ) * a1 + (-27 / 112 : ℚ) * a3 + a4) ^ 2 + (1809 / 4480 : ℚ) * (a0 + (293 / 3618 : ℚ) * a1 + (-409 / 3618 : ℚ) * a3) ^ 2 + (371545 / 926208 : ℚ) * (a1 + (-409 / 3911 : ℚ) * a3) ^ 2 + (304 / 3911 : ℚ) * (a3) ^ 2 := by positivity
  have hid : diff5 a0 a1 a2 a3 a4 0 0 2 0 1 = (6 / 5 : ℚ) * ((37 / 96 : ℚ) * a0 + (-1 / 2 : ℚ) * a1 + a2 + (-9 / 32 : ℚ) * a3 + (1 / 6 : ℚ) * a4) ^ 2 + (7 / 6 : ℚ) * ((-65 / 112 : ℚ) * a0 + (27 / 56 : ℚ) * a1 + (-27 / 112 : ℚ) * a3 + a4) ^ 2 + (1809 / 4480 : ℚ) * (a0 + (293 / 3618 : ℚ) * a1 + (-409 / 3618 : ℚ) * a3) ^ 2 + (371545 / 926208 : ℚ) * (a1 + (-409 / 3911 : ℚ) * a3) ^ 2 + (304 / 3911 : ℚ) * (a3) ^ 2 := by
    simp only [diff5, q5]
    ring
  linarith

private lemma orb_11 (a0 a1 a2 a3 a4 : ℚ) :
    0 ≤ diff5 a0 a1 a2 a3 a4 0 0 2 1 1 := by
  have hsos : 0 ≤ (39 / 40 : ℚ) * (a0 + (-7 / 13 : ℚ) * a1 + (8 / 13 : ℚ) * a2 + (-1 / 78 : ℚ) * a3 + (-37 / 78 : ℚ) * a4) ^ 2 + (943 / 1248 : ℚ) * ((594 / 943 : ℚ) * a1 + (168 / 943 : ℚ) * a2 + (-179 / 943 : ℚ) * a3 + a4) ^ 2 + (2961 / 7544 : ℚ) * (a1 + (-499 / 1974 : ℚ) * a2 + (1073 / 5922 : ℚ) * a3) ^ 2 + (3229 / 10528 : ℚ) * (a2 + (-2725 / 9687 : ℚ) * a3) ^ 2 + (26948 / 145305 : ℚ) * (a3) ^ 2 := by positivity
  have hid : diff5 a0 a1 a2 a3 a4 0 0 2 1 1 = (39 / 40 : ℚ) * (a0 + (-7 / 13 : ℚ) * a1 + (8 / 13 : ℚ) * a2 + (-1 / 78 : ℚ) * a3 + (-37 / 78 : ℚ) * a4) ^ 2 + (943 / 1248 : ℚ) * ((594 / 943 : ℚ) * a1 + (168 / 943 : ℚ) * a2 + (-179 / 943 : ℚ) * a3 + a4) ^ 2 + (2961 / 7544 : ℚ) * (a1 + (-499 / 1974 : ℚ) * a2 + (1073 / 5922 : ℚ) * a3) ^ 2 + (3229 / 10528 : ℚ) * (a2 + (-2725 / 9687 : ℚ) * a3) ^ 2 + (26948 / 145305 : ℚ) * (a3) ^ 2 := by
    simp only [diff5, q5]
    ring
  linarith

private lemma orb_12 (a0 a1 a2 a3 a4 : ℚ) :
    0 ≤ diff5 a0 a1 a2 a3 a4 0 1 0 1 1 := by
  have hsos : 0 ≤ (6 / 5 : ℚ) * ((-37 / 96 : ℚ) * a0 + a1 + (-9 / 32 : ℚ) * a2 + (9 / 32 : ℚ) * a3 + (37 / 96 : ℚ) * a4) ^ 2 + (6119 / 7680 : ℚ) * ((-167 / 6119 : ℚ) * a0 + (1863 / 6119 : ℚ) * a2 + (-4071 / 6119 : ℚ) * a3 + a4) ^ 2 + (8107 / 24476 : ℚ) * ((12389 / 32428 : ℚ) * a0 + a2 + (5513 / 32428 : ℚ) * a3) ^ 2 + (141545 / 518848 : ℚ) * (a0 + (42337 / 141545 : ℚ) * a3) ^ 2 + (34457 / 141545 : ℚ) * (a3) ^ 2 := by positivity
  have hid : diff5 a0 a1 a2 a3 a4 0 1 0 1 1 = (6 / 5 : ℚ) * ((-37 / 96 : ℚ) * a0 + a1 + (-9 / 32 : ℚ) * a2 + (9 / 32 : ℚ) * a3 + (37 / 96 : ℚ) * a4) ^ 2 + (6119 / 7680 : ℚ) * ((-167 / 6119 : ℚ) * a0 + (1863 / 6119 : ℚ) * a2 + (-4071 / 6119 : ℚ) * a3 + a4) ^ 2 + (8107 / 24476 : ℚ) * ((12389 / 32428 : ℚ) * a0 + a2 + (5513 / 32428 : ℚ) * a3) ^ 2 + (141545 / 518848 : ℚ) * (a0 + (42337 / 141545 : ℚ) * a3) ^ 2 + (34457 / 141545 : ℚ) * (a3) ^ 2 := by
    simp only [diff5, q5]
    ring
  linarith

private lemma orb_13 (a0 a1 a2 a3 a4 : ℚ) :
    0 ≤ diff5 a0 a1 a2 a3 a4 0 1 0 1 2 := by
  have hsos : 0 ≤ (6 / 5 : ℚ) * ((-9 / 32 : ℚ) * a0 + a1 + (-9 / 32 : ℚ) * a2 + (37 / 96 : ℚ) * a3 + (37 / 96 : ℚ) * a4) ^ 2 + (6119 / 7680 : ℚ) * ((903 / 6119 : ℚ) * a0 + (-1497 / 6119 : ℚ) * a2 + a3 + (-4441 / 6119 : ℚ) * a4) ^ 2 + (9229 / 24476 : ℚ) * ((1509 / 36916 : ℚ) * a0 + (9899 / 36916 : ℚ) * a2 + a4) ^ 2 + (195081 / 590656 : ℚ) * ((32315 / 195081 : ℚ) * a0 + a2) ^ 2 + (24977 / 195081 : ℚ) * (a0) ^ 2 := by positivity
  have hid : diff5 a0 a1 a2 a3 a4 0 1 0 1 2 = (6 / 5 : ℚ) * ((-9 / 32 : ℚ) * a0 + a1 + (-9 / 32 : ℚ) * a2 + (37 / 96 : ℚ) * a3 + (37 / 96 : ℚ) * a4) ^ 2 + (6119 / 7680 : ℚ) * ((903 / 6119 : ℚ) * a0 + (-1497 / 6119 : ℚ) * a2 + a3 + (-4441 / 6119 : ℚ) * a4) ^ 2 + (9229 / 24476 : ℚ) * ((1509 / 36916 : ℚ) * a0 + (9899 / 36916 : ℚ) * a2 + a4) ^ 2 + (195081 / 590656 : ℚ) * ((32315 / 195081 : ℚ) * a0 + a2) ^ 2 + (24977 / 195081 : ℚ) * (a0) ^ 2 := by
    simp only [diff5, q5]
    ring
  linarith

private lemma orb_14 (a0 a1 a2 a3 a4 : ℚ) :
    0 ≤ diff5 a0 a1 a2 a3 a4 0 1 0 2 1 := by
  have hsos : 0 ≤ (6 / 5 : ℚ) * ((-37 / 96 : ℚ) * a0 + a1 + (-37 / 96 : ℚ) * a2 + (9 / 32 : ℚ) * a3 + (9 / 32 : ℚ) * a4) ^ 2 + (1613 / 2560 : ℚ) * ((301 / 1613 : ℚ) * a0 + (-179 / 1613 : ℚ) * a2 + a3 + (-1267 / 1613 : ℚ) * a4) ^ 2 + (21833 / 38712 : ℚ) * ((16243 / 43666 : ℚ) * a0 + a2 + (14529 / 43666 : ℚ) * a4) ^ 2 + (154937 / 698656 : ℚ) * (a0 + (54237 / 154937 : ℚ) * a4) ^ 2 + (23505 / 154937 : ℚ) * (a4) ^ 2 := by positivity
  have hid : diff5 a0 a1 a2 a3 a4 0 1 0 2 1 = (6 / 5 : ℚ) * ((-37 / 96 : ℚ) * a0 + a1 + (-37 / 96 : ℚ) * a2 + (9 / 32 : ℚ) * a3 + (9 / 32 : ℚ) * a4) ^ 2 + (1613 / 2560 : ℚ) * ((301 / 1613 : ℚ) * a0 + (-179 / 1613 : ℚ) * a2 + a3 + (-1267 / 1613 : ℚ) * a4) ^ 2 + (21833 / 38712 : ℚ) * ((16243 / 43666 : ℚ) * a0 + a2 + (14529 / 43666 : ℚ) * a4) ^ 2 + (154937 / 698656 : ℚ) * (a0 + (54237 / 154937 : ℚ) * a4) ^ 2 + (23505 / 154937 : ℚ) * (a4) ^ 2 := by
    simp only [diff5, q5]
    ring
  linarith

private lemma orb_15 (a0 a1 a2 a3 a4 : ℚ) :
    0 ≤ diff5 a0 a1 a2 a3 a4 0 1 0 2 2 := by
  have hsos : 0 ≤ (6 / 5 : ℚ) * ((-9 / 32 : ℚ) * a0 + a1 + (-37 / 96 : ℚ) * a2 + (37 / 96 : ℚ) * a3 + (9 / 32 : ℚ) * a4) ^ 2 + (6119 / 7680 : ℚ) * ((903 / 6119 : ℚ) * a0 + (-1127 / 6119 : ℚ) * a2 + a3 + (-4071 / 6119 : ℚ) * a4) ^ 2 + (26665 / 48952 : ℚ) * ((13861 / 53330 : ℚ) * a0 + a2 + (14191 / 53330 : ℚ) * a4) ^ 2 + (203801 / 853280 : ℚ) * ((51601 / 203801 : ℚ) * a0 + a4) ^ 2 + (17449 / 203801 : ℚ) * (a0) ^ 2 := by positivity
  have hid : diff5 a0 a1 a2 a3 a4 0 1 0 2 2 = (6 / 5 : ℚ) * ((-9 / 32 : ℚ) * a0 + a1 + (-37 / 96 : ℚ) * a2 + (37 / 96 : ℚ) * a3 + (9 / 32 : ℚ) * a4) ^ 2 + (6119 / 7680 : ℚ) * ((903 / 6119 : ℚ) * a0 + (-1127 / 6119 : ℚ) * a2 + a3 + (-4071 / 6119 : ℚ) * a4) ^ 2 + (26665 / 48952 : ℚ) * ((13861 / 53330 : ℚ) * a0 + a2 + (14191 / 53330 : ℚ) * a4) ^ 2 + (203801 / 853280 : ℚ) * ((51601 / 203801 : ℚ) * a0 + a4) ^ 2 + (17449 / 203801 : ℚ) * (a0) ^ 2 := by
    simp only [diff5, q5]
    ring
  linarith

private lemma orb_16 (a0 a1 a2 a3 a4 : ℚ) :
    0 ≤ diff5 a0 a1 a2 a3 a4 0 1 1 1 1 := by
  have hsos : 0 ≤ (39 / 40 : ℚ) * ((-8 / 39 : ℚ) * a0 + (8 / 13 : ℚ) * a1 + (3 / 26 : ℚ) * a2 + (-7 / 26 : ℚ) * a3 + a4) ^ 2 + (1013 / 2080 : ℚ) * ((568 / 1013 : ℚ) * a0 + (-430 / 1013 : ℚ) * a1 + a2 + (63 / 1013 : ℚ) * a3) ^ 2 + (433 / 1013 : ℚ) * ((363 / 866 : ℚ) * a0 + (164 / 433 : ℚ) * a1 + a3) ^ 2 + (1199 / 5196 : ℚ) * (a0 + (-150 / 1199 : ℚ) * a1) ^ 2 + (487 / 2398 : ℚ) * (a1) ^ 2 := by positivity
  have hid : diff5 a0 a1 a2 a3 a4 0 1 1 1 1 = (39 / 40 : ℚ) * ((-8 / 39 : ℚ) * a0 + (8 / 13 : ℚ) * a1 + (3 / 26 : ℚ) * a2 + (-7 / 26 : ℚ) * a3 + a4) ^ 2 + (1013 / 2080 : ℚ) * ((568 / 1013 : ℚ) * a0 + (-430 / 1013 : ℚ) * a1 + a2 + (63 / 1013 : ℚ) * a3) ^ 2 + (433 / 1013 : ℚ) * ((363 / 866 : ℚ) * a0 + (164 / 433 : ℚ) * a1 + a3) ^ 2 + (1199 / 5196 : ℚ) * (a0 + (-150 / 1199 : ℚ) * a1) ^ 2 + (487 / 2398 : ℚ) * (a1) ^ 2 := by
    simp only [diff5, q5]
    ring
  linarith

private lemma orb_17 (a0 a1 a2 a3 a4 : ℚ) :
    0 ≤ diff5 a0 a1 a2 a3 a4 0 1 1 1 2 := by
  have hsos : 0 ≤ (39 / 40 : ℚ) * ((-8 / 39 : ℚ) * a0 + (8 / 13 : ℚ) * a1 + (3 / 26 : ℚ) * a2 + (-7 / 26 : ℚ) * a3 + a4) ^ 2 + (1413 / 2080 : ℚ) * ((136 / 471 : ℚ) * a0 + (190 / 471 : ℚ) * a1 + (-197 / 1413 : ℚ) * a2 + a3) ^ 2 + (1339 / 2826 : ℚ) * ((1983 / 5356 : ℚ) * a0 + (-1905 / 5356 : ℚ) * a1 + a2) ^ 2 + (7939 / 42848 : ℚ) * ((79 / 467 : ℚ) * a0 + a1) ^ 2 + (115 / 1401 : ℚ) * (a0) ^ 2 := by positivity
  have hid : diff5 a0 a1 a2 a3 a4 0 1 1 1 2 = (39 / 40 : ℚ) * ((-8 / 39 : ℚ) * a0 + (8 / 13 : ℚ) * a1 + (3 / 26 : ℚ) * a2 + (-7 / 26 : ℚ) * a3 + a4) ^ 2 + (1413 / 2080 : ℚ) * ((136 / 471 : ℚ) * a0 + (190 / 471 : ℚ) * a1 + (-197 / 1413 : ℚ) * a2 + a3) ^ 2 + (1339 / 2826 : ℚ) * ((1983 / 5356 : ℚ) * a0 + (-1905 / 5356 : ℚ) * a1 + a2) ^ 2 + (7939 / 42848 : ℚ) * ((79 / 467 : ℚ) * a0 + a1) ^ 2 + (115 / 1401 : ℚ) * (a0) ^ 2 := by
    simp only [diff5, q5]
    ring
  linarith

private lemma orb_18 (a0 a1 a2 a3 a4 : ℚ) :
    0 ≤ diff5 a0 a1 a2 a3 a4 0 1 1 2 1 := by
  have hsos : 0 ≤ (3 / 4 : ℚ) * ((1 / 2 : ℚ) * a0 + (-7 / 20 : ℚ) * a1 + a2 + (3 / 20 : ℚ) * a4) ^ 2 + (1133 / 1600 : ℚ) * ((-210 / 1133 : ℚ) * a0 + (823 / 1133 : ℚ) * a1 + (-420 / 1133 : ℚ) * a3 + a4) ^ 2 + (1825 / 4532 : ℚ) * ((1 / 2 : ℚ) * a0 + (323 / 730 : ℚ) * a1 + a3) ^ 2 + (3 / 16 : ℚ) * (a0 + (-1 / 3 : ℚ) * a1) ^ 2 + (35 / 219 : ℚ) * (a1) ^ 2 := by positivity
  have hid : diff5 a0 a1 a2 a3 a4 0 1 1 2 1 = (3 / 4 : ℚ) * ((1 / 2 : ℚ) * a0 + (-7 / 20 : ℚ) * a1 + a2 + (3 / 20 : ℚ) * a4) ^ 2 + (1133 / 1600 : ℚ) * ((-210 / 1133 : ℚ) * a0 + (823 / 1133 : ℚ) * a1 + (-420 / 1133 : ℚ) * a3 + a4) ^ 2 + (1825 / 4532 : ℚ) * ((1 / 2 : ℚ) * a0 + (323 / 730 : ℚ) * a1 + a3) ^ 2 + (3 / 16 : ℚ) * (a0 + (-1 / 3 : ℚ) * a1) ^ 2 + (35 / 219 : ℚ) * (a1) ^ 2 := by
    simp only [diff5, q5]
    ring
  linarith

private lemma orb_19 (a0 a1 a2 a3 a4 : ℚ) :
    0 ≤ diff5 a0 a1 a2 a3 a4 0 1 1 2 2 := by
  have hsos : 0 ≤ (3 / 4 : ℚ) * ((1 / 3 : ℚ) * a0 + (-7 / 20 : ℚ) * a1 + a2 + (-1 / 6 : ℚ) * a3 + (3 / 20 : ℚ) * a4) ^ 2 + (35 / 48 : ℚ) * ((2 / 5 : ℚ) * a0 + (33 / 350 : ℚ) * a1 + a3 + (-117 / 350 : ℚ) * a4) ^ 2 + (8773 / 14000 : ℚ) * ((-210 / 8773 : ℚ) * a0 + a1 + (7523 / 8773 : ℚ) * a4) ^ 2 + (1455 / 8773 : ℚ) * ((-5 / 388 : ℚ) * a0 + a4) ^ 2 + (77 / 1552 : ℚ) * (a0) ^ 2 := by positivity
  have hid : diff5 a0 a1 a2 a3 a4 0 1 1 2 2 = (3 / 4 : ℚ) * ((1 / 3 : ℚ) * a0 + (-7 / 20 : ℚ) * a1 + a2 + (-1 / 6 : ℚ) * a3 + (3 / 20 : ℚ) * a4) ^ 2 + (35 / 48 : ℚ) * ((2 / 5 : ℚ) * a0 + (33 / 350 : ℚ) * a1 + a3 + (-117 / 350 : ℚ) * a4) ^ 2 + (8773 / 14000 : ℚ) * ((-210 / 8773 : ℚ) * a0 + a1 + (7523 / 8773 : ℚ) * a4) ^ 2 + (1455 / 8773 : ℚ) * ((-5 / 388 : ℚ) * a0 + a4) ^ 2 + (77 / 1552 : ℚ) * (a0) ^ 2 := by
    simp only [diff5, q5]
    ring
  linarith

private lemma orb_20 (a0 a1 a2 a3 a4 : ℚ) :
    0 ≤ diff5 a0 a1 a2 a3 a4 0 1 2 1 1 := by
  have hsos : 0 ≤ (39 / 40 : ℚ) * ((-1 / 3 : ℚ) * a0 + a1 + (-11 / 78 : ℚ) * a2 + (-1 / 78 : ℚ) * a3 + (29 / 39 : ℚ) * a4) ^ 2 + (2999 / 6240 : ℚ) * ((1274 / 2999 : ℚ) * a0 + a2 + (-11 / 2999 : ℚ) * a3 + (1340 / 2999 : ℚ) * a4) ^ 2 + (2039 / 5998 : ℚ) * ((-1189 / 8156 : ℚ) * a0 + (-3057 / 8156 : ℚ) * a3 + a4) ^ 2 + (19425 / 65248 : ℚ) * (a0 + (6721 / 19425 : ℚ) * a3) ^ 2 + (3233 / 19425 : ℚ) * (a3) ^ 2 := by positivity
  have hid : diff5 a0 a1 a2 a3 a4 0 1 2 1 1 = (39 / 40 : ℚ) * ((-1 / 3 : ℚ) * a0 + a1 + (-11 / 78 : ℚ) * a2 + (-1 / 78 : ℚ) * a3 + (29 / 39 : ℚ) * a4) ^ 2 + (2999 / 6240 : ℚ) * ((1274 / 2999 : ℚ) * a0 + a2 + (-11 / 2999 : ℚ) * a3 + (1340 / 2999 : ℚ) * a4) ^ 2 + (2039 / 5998 : ℚ) * ((-1189 / 8156 : ℚ) * a0 + (-3057 / 8156 : ℚ) * a3 + a4) ^ 2 + (19425 / 65248 : ℚ) * (a0 + (6721 / 19425 : ℚ) * a3) ^ 2 + (3233 / 19425 : ℚ) * (a3) ^ 2 := by
    simp only [diff5, q5]
    ring
  linarith

private lemma orb_21 (a0 a1 a2 a3 a4 : ℚ) :
    0 ≤ diff5 a0 a1 a2 a3 a4 0 1 2 1 2 := by
  have hsos : 0 ≤ (39 / 40 : ℚ) * ((-8 / 39 : ℚ) * a0 + a1 + (-11 / 78 : ℚ) * a2 + (3 / 26 : ℚ) * a3 + (29 / 39 : ℚ) * a4) ^ 2 + (1013 / 2080 : ℚ) * ((308 / 1013 : ℚ) * a0 + (-227 / 1013 : ℚ) * a2 + a3 + (-460 / 1013 : ℚ) * a4) ^ 2 + (5545 / 12156 : ℚ) * ((316 / 1109 : ℚ) * a0 + a2 + (2008 / 5545 : ℚ) * a4) ^ 2 + (3057 / 11090 : ℚ) * ((-115 / 1019 : ℚ) * a0 + a4) ^ 2 + (503 / 4076 : ℚ) * (a0) ^ 2 := by positivity
  have hid : diff5 a0 a1 a2 a3 a4 0 1 2 1 2 = (39 / 40 : ℚ) * ((-8 / 39 : ℚ) * a0 + a1 + (-11 / 78 : ℚ) * a2 + (3 / 26 : ℚ) * a3 + (29 / 39 : ℚ) * a4) ^ 2 + (1013 / 2080 : ℚ) * ((308 / 1013 : ℚ) * a0 + (-227 / 1013 : ℚ) * a2 + a3 + (-460 / 1013 : ℚ) * a4) ^ 2 + (5545 / 12156 : ℚ) * ((316 / 1109 : ℚ) * a0 + a2 + (2008 / 5545 : ℚ) * a4) ^ 2 + (3057 / 11090 : ℚ) * ((-115 / 1019 : ℚ) * a0 + a4) ^ 2 + (503 / 4076 : ℚ) * (a0) ^ 2 := by
    simp only [diff5, q5]
    ring
  linarith

private lemma orb_22 (a0 a1 a2 a3 a4 : ℚ) :
    0 ≤ diff5 a0 a1 a2 a3 a4 0 1 2 2 1 := by
  have hsos : 0 ≤ (39 / 40 : ℚ) * ((-1 / 3 : ℚ) * a0 + a1 + (-7 / 26 : ℚ) * a2 + (-1 / 78 : ℚ) * a3 + (8 / 13 : ℚ) * a4) ^ 2 + (1413 / 2080 : ℚ) * ((598 / 1413 : ℚ) * a0 + a2 + (-7 / 1413 : ℚ) * a3 + (190 / 471 : ℚ) * a4) ^ 2 + (763 / 2826 : ℚ) * (a0 + (691 / 1526 : ℚ) * a3 + (51 / 1526 : ℚ) * a4) ^ 2 + (1495 / 6104 : ℚ) * ((-809 / 1495 : ℚ) * a3 + a4) ^ 2 + (367 / 2990 : ℚ) * (a3) ^ 2 := by positivity
  have hid : diff5 a0 a1 a2 a3 a4 0 1 2 2 1 = (39 / 40 : ℚ) * ((-1 / 3 : ℚ) * a0 + a1 + (-7 / 26 : ℚ) * a2 + (-1 / 78 : ℚ) * a3 + (8 / 13 : ℚ) * a4) ^ 2 + (1413 / 2080 : ℚ) * ((598 / 1413 : ℚ) * a0 + a2 + (-7 / 1413 : ℚ) * a3 + (190 / 471 : ℚ) * a4) ^ 2 + (763 / 2826 : ℚ) * (a0 + (691 / 1526 : ℚ) * a3 + (51 / 1526 : ℚ) * a4) ^ 2 + (1495 / 6104 : ℚ) * ((-809 / 1495 : ℚ) * a3 + a4) ^ 2 + (367 / 2990 : ℚ) * (a3) ^ 2 := by
    simp only [diff5, q5]
    ring
  linarith

private lemma orb_23 (a0 a1 a2 a3 a4 : ℚ) :
    0 ≤ diff5 a0 a1 a2 a3 a4 0 2 1 1 1 := by
  have hsos : 0 ≤ (39 / 40 : ℚ) * ((-1 / 3 : ℚ) * a0 + (8 / 13 : ℚ) * a1 + (-1 / 78 : ℚ) * a2 + (-7 / 26 : ℚ) * a3 + a4) ^ 2 + (77 / 120 : ℚ) * (a0 + (59 / 154 : ℚ) * a2 + (69 / 154 : ℚ) * a3) ^ 2 + (37 / 104 : ℚ) * (a1 + (-27 / 74 : ℚ) * a2 + (31 / 74 : ℚ) * a3) ^ 2 + (21705 / 91168 : ℚ) * ((1201 / 4341 : ℚ) * a2 + a3) ^ 2 + (391 / 4341 : ℚ) * (a2) ^ 2 := by positivity
  have hid : diff5 a0 a1 a2 a3 a4 0 2 1 1 1 = (39 / 40 : ℚ) * ((-1 / 3 : ℚ) * a0 + (8 / 13 : ℚ) * a1 + (-1 / 78 : ℚ) * a2 + (-7 / 26 : ℚ) * a3 + a4) ^ 2 + (77 / 120 : ℚ) * (a0 + (59 / 154 : ℚ) * a2 + (69 / 154 : ℚ) * a3) ^ 2 + (37 / 104 : ℚ) * (a1 + (-27 / 74 : ℚ) * a2 + (31 / 74 : ℚ) * a3) ^ 2 + (21705 / 91168 : ℚ) * ((1201 / 4341 : ℚ) * a2 + a3) ^ 2 + (391 / 4341 : ℚ) * (a2) ^ 2 := by
    simp only [diff5, q5]
    ring
  linarith

private lemma orb_24 (a0 a1 a2 a3 a4 : ℚ) :
    0 ≤ diff5 a0 a1 a2 a3 a4 0 2 1 2 1 := by
  have hsos : 0 ≤ (3 / 4 : ℚ) * (a0 + (-4 / 15 : ℚ) * a1 + (1 / 2 : ℚ) * a2 + (1 / 2 : ℚ) * a3 + (-4 / 15 : ℚ) * a4) ^ 2 + (403 / 600 : ℚ) * (a1 + (-15 / 62 : ℚ) * a2 + (105 / 806 : ℚ) * a3 + (253 / 403 : ℚ) * a4) ^ 2 + (164 / 403 : ℚ) * ((611 / 1312 : ℚ) * a2 + (-701 / 1312 : ℚ) * a3 + a4) ^ 2 + (1941 / 10496 : ℚ) * (a2 + (629 / 1941 : ℚ) * a3) ^ 2 + (1285 / 7764 : ℚ) * (a3) ^ 2 := by positivity
  have hid : diff5 a0 a1 a2 a3 a4 0 2 1 2 1 = (3 / 4 : ℚ) * (a0 + (-4 / 15 : ℚ) * a1 + (1 / 2 : ℚ) * a2 + (1 / 2 : ℚ) * a3 + (-4 / 15 : ℚ) * a4) ^ 2 + (403 / 600 : ℚ) * (a1 + (-15 / 62 : ℚ) * a2 + (105 / 806 : ℚ) * a3 + (253 / 403 : ℚ) * a4) ^ 2 + (164 / 403 : ℚ) * ((611 / 1312 : ℚ) * a2 + (-701 / 1312 : ℚ) * a3 + a4) ^ 2 + (1941 / 10496 : ℚ) * (a2 + (629 / 1941 : ℚ) * a3) ^ 2 + (1285 / 7764 : ℚ) * (a3) ^ 2 := by
    simp only [diff5, q5]
    ring
  linarith

private lemma orb_25 (a0 a1 a2 a3 a4 : ℚ) :
    0 ≤ diff5 a0 a1 a2 a3 a4 0 2 2 1 1 := by
  have hsos : 0 ≤ (39 / 40 : ℚ) * ((-1 / 3 : ℚ) * a0 + a1 + (-11 / 78 : ℚ) * a2 + (-1 / 78 : ℚ) * a3 + (29 / 39 : ℚ) * a4) ^ 2 + (77 / 120 : ℚ) * (a0 + (7 / 22 : ℚ) * a2 + (59 / 154 : ℚ) * a3 + (-10 / 77 : ℚ) * a4) ^ 2 + (851 / 2002 : ℚ) * ((931 / 3404 : ℚ) * a2 + (-771 / 3404 : ℚ) * a3 + a4) ^ 2 + (3645 / 27232 : ℚ) * (a2 + (1943 / 3645 : ℚ) * a3) ^ 2 + (1397 / 14580 : ℚ) * (a3) ^ 2 := by positivity
  have hid : diff5 a0 a1 a2 a3 a4 0 2 2 1 1 = (39 / 40 : ℚ) * ((-1 / 3 : ℚ) * a0 + a1 + (-11 / 78 : ℚ) * a2 + (-1 / 78 : ℚ) * a3 + (29 / 39 : ℚ) * a4) ^ 2 + (77 / 120 : ℚ) * (a0 + (7 / 22 : ℚ) * a2 + (59 / 154 : ℚ) * a3 + (-10 / 77 : ℚ) * a4) ^ 2 + (851 / 2002 : ℚ) * ((931 / 3404 : ℚ) * a2 + (-771 / 3404 : ℚ) * a3 + a4) ^ 2 + (3645 / 27232 : ℚ) * (a2 + (1943 / 3645 : ℚ) * a3) ^ 2 + (1397 / 14580 : ℚ) * (a3) ^ 2 := by
    simp only [diff5, q5]
    ring
  linarith

private lemma orb_26 (a0 a1 a2 a3 a4 : ℚ) :
    0 ≤ diff5 a0 a1 a2 a3 a4 1 1 1 1 1 := by
  have hsos : 0 ≤ (1 / 2 : ℚ) * (a0 + (1 / 2 : ℚ) * a2 + (1 / 2 : ℚ) * a3) ^ 2 + (1 / 2 : ℚ) * (a1 + (1 / 2 : ℚ) * a3 + (1 / 2 : ℚ) * a4) ^ 2 + (3 / 8 : ℚ) * (a2 + (-1 / 3 : ℚ) * a3 + (2 / 3 : ℚ) * a4) ^ 2 + (5 / 24 : ℚ) * (a3 + (-1 / 5 : ℚ) * a4) ^ 2 + (1 / 5 : ℚ) * (a4) ^ 2 := by positivity
  have hid : diff5 a0 a1 a2 a3 a4 1 1 1 1 1 = (1 / 2 : ℚ) * (a0 + (1 / 2 : ℚ) * a2 + (1 / 2 : ℚ) * a3) ^ 2 + (1 / 2 : ℚ) * (a1 + (1 / 2 : ℚ) * a3 + (1 / 2 : ℚ) * a4) ^ 2 + (3 / 8 : ℚ) * (a2 + (-1 / 3 : ℚ) * a3 + (2 / 3 : ℚ) * a4) ^ 2 + (5 / 24 : ℚ) * (a3 + (-1 / 5 : ℚ) * a4) ^ 2 + (1 / 5 : ℚ) * (a4) ^ 2 := by
    simp only [diff5, q5]
    ring
  linarith

private lemma orb_27 (a0 a1 a2 a3 a4 : ℚ) :
    0 ≤ diff5 a0 a1 a2 a3 a4 1 1 1 1 2 := by
  have hsos : 0 ≤ (3 / 4 : ℚ) * ((1 / 3 : ℚ) * a0 + (1 / 2 : ℚ) * a1 + (-1 / 6 : ℚ) * a2 + a3) ^ 2 + (1 / 2 : ℚ) * ((1 / 2 : ℚ) * a1 + (1 / 2 : ℚ) * a2 + a4) ^ 2 + (17 / 48 : ℚ) * ((8 / 17 : ℚ) * a0 + (-3 / 17 : ℚ) * a1 + a2) ^ 2 + (3 / 17 : ℚ) * ((1 / 6 : ℚ) * a0 + a1) ^ 2 + (1 / 12 : ℚ) * (a0) ^ 2 := by positivity
  have hid : diff5 a0 a1 a2 a3 a4 1 1 1 1 2 = (3 / 4 : ℚ) * ((1 / 3 : ℚ) * a0 + (1 / 2 : ℚ) * a1 + (-1 / 6 : ℚ) * a2 + a3) ^ 2 + (1 / 2 : ℚ) * ((1 / 2 : ℚ) * a1 + (1 / 2 : ℚ) * a2 + a4) ^ 2 + (17 / 48 : ℚ) * ((8 / 17 : ℚ) * a0 + (-3 / 17 : ℚ) * a1 + a2) ^ 2 + (3 / 17 : ℚ) * ((1 / 6 : ℚ) * a0 + a1) ^ 2 + (1 / 12 : ℚ) * (a0) ^ 2 := by
    simp only [diff5, q5]
    ring
  linarith

private lemma orb_28 (a0 a1 a2 a3 a4 : ℚ) :
    0 ≤ diff5 a0 a1 a2 a3 a4 1 1 1 2 2 := by
  have hsos : 0 ≤ (3 / 4 : ℚ) * ((1 / 3 : ℚ) * a0 + (-1 / 6 : ℚ) * a1 + a2 + (-1 / 6 : ℚ) * a3 + (1 / 3 : ℚ) * a4) ^ 2 + (35 / 48 : ℚ) * ((2 / 5 : ℚ) * a0 + (17 / 35 : ℚ) * a1 + a3 + (2 / 35 : ℚ) * a4) ^ 2 + (43 / 140 : ℚ) * ((7 / 86 : ℚ) * a0 + a1 + (41 / 86 : ℚ) * a4) ^ 2 + (65 / 688 : ℚ) * ((9 / 65 : ℚ) * a0 + a4) ^ 2 + (3 / 65 : ℚ) * (a0) ^ 2 := by positivity
  have hid : diff5 a0 a1 a2 a3 a4 1 1 1 2 2 = (3 / 4 : ℚ) * ((1 / 3 : ℚ) * a0 + (-1 / 6 : ℚ) * a1 + a2 + (-1 / 6 : ℚ) * a3 + (1 / 3 : ℚ) * a4) ^ 2 + (35 / 48 : ℚ) * ((2 / 5 : ℚ) * a0 + (17 / 35 : ℚ) * a1 + a3 + (2 / 35 : ℚ) * a4) ^ 2 + (43 / 140 : ℚ) * ((7 / 86 : ℚ) * a0 + a1 + (41 / 86 : ℚ) * a4) ^ 2 + (65 / 688 : ℚ) * ((9 / 65 : ℚ) * a0 + a4) ^ 2 + (3 / 65 : ℚ) * (a0) ^ 2 := by
    simp only [diff5, q5]
    ring
  linarith

private lemma orb_29 (a0 a1 a2 a3 a4 : ℚ) :
    0 ≤ diff5 a0 a1 a2 a3 a4 1 1 2 1 2 := by
  have hsos : 0 ≤ (3 / 4 : ℚ) * (a1 + (1 / 2 : ℚ) * a3 + (1 / 2 : ℚ) * a4) ^ 2 + (1 / 2 : ℚ) * ((1 / 4 : ℚ) * a0 + a2 + (-1 / 4 : ℚ) * a3 + (1 / 2 : ℚ) * a4) ^ 2 + (9 / 32 : ℚ) * ((5 / 9 : ℚ) * a0 + a3) ^ 2 + (3 / 16 : ℚ) * ((-1 / 3 : ℚ) * a0 + a4) ^ 2 + (1 / 9 : ℚ) * (a0) ^ 2 := by positivity
  have hid : diff5 a0 a1 a2 a3 a4 1 1 2 1 2 = (3 / 4 : ℚ) * (a1 + (1 / 2 : ℚ) * a3 + (1 / 2 : ℚ) * a4) ^ 2 + (1 / 2 : ℚ) * ((1 / 4 : ℚ) * a0 + a2 + (-1 / 4 : ℚ) * a3 + (1 / 2 : ℚ) * a4) ^ 2 + (9 / 32 : ℚ) * ((5 / 9 : ℚ) * a0 + a3) ^ 2 + (3 / 16 : ℚ) * ((-1 / 3 : ℚ) * a0 + a4) ^ 2 + (1 / 9 : ℚ) * (a0) ^ 2 := by
    simp only [diff5, q5]
    ring
  linarith

private def orbitList : List (Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3) := [
(0, 0, 0, 0, 0),
  (0, 0, 0, 0, 1),
  (0, 0, 0, 1, 1),
  (0, 0, 0, 1, 2),
  (0, 0, 0, 2, 1),
  (0, 0, 1, 0, 1),
  (0, 0, 1, 0, 2),
  (0, 0, 1, 1, 1),
  (0, 0, 1, 1, 2),
  (0, 0, 1, 2, 1),
  (0, 0, 2, 0, 1),
  (0, 0, 2, 1, 1),
  (0, 1, 0, 1, 1),
  (0, 1, 0, 1, 2),
  (0, 1, 0, 2, 1),
  (0, 1, 0, 2, 2),
  (0, 1, 1, 1, 1),
  (0, 1, 1, 1, 2),
  (0, 1, 1, 2, 1),
  (0, 1, 1, 2, 2),
  (0, 1, 2, 1, 1),
  (0, 1, 2, 1, 2),
  (0, 1, 2, 2, 1),
  (0, 2, 1, 1, 1),
  (0, 2, 1, 2, 1),
  (0, 2, 2, 1, 1),
  (1, 1, 1, 1, 1),
  (1, 1, 1, 1, 2),
  (1, 1, 1, 2, 2),
  (1, 1, 2, 1, 2)
]

private lemma orbit_ineq (a0 a1 a2 a3 a4 : ℚ) (c0 c1 c2 c3 c4 : Fin 3)
    (h : (c0, c1, c2, c3, c4) ∈ orbitList) :
    0 ≤ diff5 a0 a1 a2 a3 a4 c0 c1 c2 c3 c4 := by
  simp only [orbitList, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact orb_0 a0 a1 a2 a3 a4
  · exact orb_1 a0 a1 a2 a3 a4
  · exact orb_2 a0 a1 a2 a3 a4
  · exact orb_3 a0 a1 a2 a3 a4
  · exact orb_4 a0 a1 a2 a3 a4
  · exact orb_5 a0 a1 a2 a3 a4
  · exact orb_6 a0 a1 a2 a3 a4
  · exact orb_7 a0 a1 a2 a3 a4
  · exact orb_8 a0 a1 a2 a3 a4
  · exact orb_9 a0 a1 a2 a3 a4
  · exact orb_10 a0 a1 a2 a3 a4
  · exact orb_11 a0 a1 a2 a3 a4
  · exact orb_12 a0 a1 a2 a3 a4
  · exact orb_13 a0 a1 a2 a3 a4
  · exact orb_14 a0 a1 a2 a3 a4
  · exact orb_15 a0 a1 a2 a3 a4
  · exact orb_16 a0 a1 a2 a3 a4
  · exact orb_17 a0 a1 a2 a3 a4
  · exact orb_18 a0 a1 a2 a3 a4
  · exact orb_19 a0 a1 a2 a3 a4
  · exact orb_20 a0 a1 a2 a3 a4
  · exact orb_21 a0 a1 a2 a3 a4
  · exact orb_22 a0 a1 a2 a3 a4
  · exact orb_23 a0 a1 a2 a3 a4
  · exact orb_24 a0 a1 a2 a3 a4
  · exact orb_25 a0 a1 a2 a3 a4
  · exact orb_26 a0 a1 a2 a3 a4
  · exact orb_27 a0 a1 a2 a3 a4
  · exact orb_28 a0 a1 a2 a3 a4
  · exact orb_29 a0 a1 a2 a3 a4

private lemma exists_sym_in_orbit (c0 c1 c2 c3 c4 : Fin 3) :
    ∃ (ref : Bool) (k : Fin 5),
      let ch' := actCh ref k ![c0, c1, c2, c3, c4]
      (ch' 0, ch' 1, ch' 2, ch' 3, ch' 4) ∈ orbitList := by
  revert c0 c1 c2 c3 c4
  decide

private lemma main_quad (a : Fin 5 → ℚ) (ch : Fin 5 → Fin 3) :
    lhsSum a ch ≤ rhsSum a := by
  have hch : ch = ![ch 0, ch 1, ch 2, ch 3, ch 4] := by
    funext i; fin_cases i <;> rfl
  rw [hch]
  obtain ⟨ref, k, hmem⟩ := exists_sym_in_orbit (ch 0) (ch 1) (ch 2) (ch 3) (ch 4)
  rw [← lhsSum_act ref k a, ← rhsSum_actA ref k a]
  set a' := actA ref k a
  set ch' := actCh ref k ![ch 0, ch 1, ch 2, ch 3, ch 4]
  have hdiff := orbit_ineq (a' 0) (a' 1) (a' 2) (a' 3) (a' 4) (ch' 0) (ch' 1) (ch' 2) (ch' 3) (ch' 4) hmem
  rw [← rhs_sub_lhs_eq_diff5 a' ch'] at hdiff
  linarith

private lemma term_bound (a : Fin 5 → ℚ) (r s : ℚ) (hs : 0 < s) (hr : 0 ≤ r)
    (hsum : (∑ j : Fin 5, a j) = r) (ha : ∀ j, 0 ≤ a j) (h85 : 8 * r ≤ 5 * s)
    (i : Fin 5) (d m : ℚ) (hd : 0 ≤ d) (hm : 0 ≤ m)
    (hd1 : 4 * d ≤ (a (i + 1) + a (i + 4)) ^ 2)
    (hd2 : s * d ≤ (a (i + 1) + a (i + 4)) * m) :
    ∃ ch : Fin 3,
      3 * d - ((s + r / 2 - a i / 2 - max (a (i + 4) + a (i + 2)) (a (i + 1) + a (i + 3))) / s) * m ≤
        qTerm a i ch := by
  set w := a (i + 1) + a (i + 4)
  set mx := max (a (i + 4) + a (i + 2)) (a (i + 1) + a (i + 3))
  set c := s + r / 2 - a i / 2 - mx
  set cstar := (21 / 10 : ℚ) * r - a i / 2 - mx
  have hw0 : 0 ≤ w := add_nonneg (ha _) (ha _)
  have hsum5 : a i + a (i + 1) + a (i + 2) + a (i + 3) + a (i + 4) = r := by
    rw [← hsum]
    have hrot := Equiv.sum_comp (Equiv.addLeft i) a
    rw [← hrot, Fin.sum_univ_five]
    change a i + a (i + 1) + a (i + 2) + a (i + 3) + a (i + 4) =
      a (i + 0) + a (i + 1) + a (i + 2) + a (i + 3) + a (i + 4)
    rw [add_zero]
  have hmx_le : mx ≤ r - a i := by
    apply max_le
    · linarith [ha (i + 1), ha (i + 3)]
    · linarith [ha (i + 2), ha (i + 4)]
  have hcstar_nonneg : 0 ≤ cstar := by
    dsimp only [cstar]
    linarith [ha i]
  have hcstar_le_c : cstar ≤ c := by
    dsimp only [cstar, c]
    linarith
  have hc_nonneg : 0 ≤ c := le_trans hcstar_nonneg hcstar_le_c
  by_cases hw : w = 0
  · refine ⟨0, ?_⟩
    have hd0 : d = 0 := by nlinarith
    have hcm : 0 ≤ c / s * m := mul_nonneg (div_nonneg hc_nonneg hs.le) hm
    simp only [qTerm, hd0]
    linarith
  · have hwpos : 0 < w := lt_of_le_of_ne hw0 (Ne.symm hw)
    have hstep1 : 3 * d - (c / s) * m ≤ d * (3 - cstar / w) := by
      have h1 : (cstar / s) * m ≤ (c / s) * m :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcstar_le_c hs.le) hm
      have h2 : cstar * d / w ≤ (cstar / s) * m := by
        rw [div_le_iff₀ hwpos]
        have : cstar * (s * d) ≤ cstar * (w * m) := mul_le_mul_of_nonneg_left hd2 hcstar_nonneg
        field_simp
        linarith
      have heq : d * (3 - cstar / w) = 3 * d - cstar * d / w := by ring
      linarith
    by_cases hsign : 3 * w ≤ cstar
    · refine ⟨0, ?_⟩
      have h3 : 3 - cstar / w ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ hwpos]
        linarith
      have : d * (3 - cstar / w) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd h3
      simp only [qTerm]
      linarith
    · push Not at hsign
      have h3pos : 0 ≤ 3 - cstar / w := by
        rw [sub_nonneg, div_le_iff₀ hwpos]
        linarith
      have hdle : d ≤ w ^ 2 / 4 := by linarith
      have hstep2 : d * (3 - cstar / w) ≤ w * (3 * w - cstar) / 4 := by
        have hmul := mul_le_mul_of_nonneg_right hdle h3pos
        have heq : w ^ 2 / 4 * (3 - cstar / w) = w * (3 * w - cstar) / 4 := by
          field_simp
        linarith
      rcases le_total (a (i + 1) + a (i + 3)) (a (i + 4) + a (i + 2)) with hmx | hmx
      · refine ⟨1, ?_⟩
        have hmx_eq : mx = a (i + 4) + a (i + 2) := max_eq_left hmx
        have hq : qTerm a i 1 = w * (3 * w - cstar) / 4 := by
          simp only [qTerm, hsum, w, cstar, hmx_eq]
          ring
        linarith
      · refine ⟨2, ?_⟩
        have hmx_eq : mx = a (i + 1) + a (i + 3) := max_eq_right hmx
        have hq : qTerm a i 2 = w * (3 * w - cstar) / 4 := by
          simp only [qTerm, hsum, w, cstar, hmx_eq]
          ring
        linarith

end Erdos128R19H1Proof

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R19.H1 := by
  intro a r s hs hr hsum ha h85 d m hd hm hd1 hd2
  have hch : ∀ i : Fin 5, ∃ ch : Fin 3,
      3 * d i - ((s + r / 2 - a i / 2 - max (a (i + 4) + a (i + 2)) (a (i + 1) + a (i + 3))) / s) * m i ≤
        Erdos128R19H1Proof.qTerm a i ch := fun i =>
    Erdos128R19H1Proof.term_bound a r s hs hr hsum ha h85 i (d i) (m i) (hd i) (hm i) (hd1 i) (hd2 i)
  choose ch hch using hch
  have h1 : (∑ i : Fin 5, (3 * d i - ((s + r / 2 - a i / 2 - max (a (i + 4) + a (i + 2)) (a (i + 1) + a (i + 3))) / s) * m i)) ≤
      Erdos128R19H1Proof.lhsSum a ch := Finset.sum_le_sum fun i _ => hch i
  have h2 := Erdos128R19H1Proof.main_quad a ch
  have h3 : Erdos128R19H1Proof.rhsSum a = ∑ i : Fin 5, (a (i + 1) + a (i + 4) - 2 * r / 5) ^ 2 := by
    simp only [Erdos128R19H1Proof.rhsSum, hsum]
  linarith
