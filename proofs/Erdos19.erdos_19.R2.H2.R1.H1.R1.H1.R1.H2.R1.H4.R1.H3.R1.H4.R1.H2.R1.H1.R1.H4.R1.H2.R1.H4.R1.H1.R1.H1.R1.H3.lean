import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1

/-! Leaf H3 of H1.R1 (rdeg <= 6 split-by-ew sequential decide+kernel). -/

open private checkM0M1 checkEW anyRange anyUp
  b4Forb mk3 b2n c2 B4 B5
  B5.ofNat B5.disj B4.mk B4.cnt B4.b0 B4.b1 B4.b2 B4.b3 G3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1

open R7B2Decide

namespace E19H1H1_Leaf3

private lemma anyRange_0_31_false (f : Nat → Bool)
    (h0 : f 0 = false) (h1 : f 1 = false) (h2 : f 2 = false) (h3 : f 3 = false) (h4 : f 4 = false) (h5 : f 5 = false) (h6 : f 6 = false) (h7 : f 7 = false) (h8 : f 8 = false) (h9 : f 9 = false) (h10 : f 10 = false) (h11 : f 11 = false) (h12 : f 12 = false) (h13 : f 13 = false) (h14 : f 14 = false) (h15 : f 15 = false) (h16 : f 16 = false) (h17 : f 17 = false) (h18 : f 18 = false) (h19 : f 19 = false) (h20 : f 20 = false) (h21 : f 21 = false) (h22 : f 22 = false) (h23 : f 23 = false) (h24 : f 24 = false) (h25 : f 25 = false) (h26 : f 26 = false) (h27 : f 27 = false) (h28 : f 28 = false) (h29 : f 29 = false) (h30 : f 30 = false) (h31 : f 31 = false) : anyRange 0 31 f = false := by
  simp only [anyRange, anyUp, Nat.reduceAdd, Nat.reduceSub,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, Bool.false_or, ite_self]

private def checkOneEw (m0 m1 : B4) (ewm : Nat) : Bool :=
  let t0 := 3 - (B4.cnt m0)
  let t1 := 3 - (B4.cnt m1)
  let forb0 := b4Forb m0
  let forb1 := b4Forb m1
  let b0 := mk3 true (B4.b0 m1) false
  let b1 := mk3 (B4.b1 m0) true false
  let b2 := mk3 (B4.b2 m0) (B4.b2 m1) true
  let b3 := mk3 (B4.b3 m0) (B4.b3 m1) true
  let td0 := b2n (B4.b0 m0) + b2n (B4.b0 m1)
  let td1 := b2n (B4.b1 m0) + b2n (B4.b1 m1)
  let td2 := 1 + b2n (B4.b2 m0) + b2n (B4.b2 m1)
  let td3 := 1 + b2n (B4.b3 m0) + b2n (B4.b3 m1)
  let cap0 := min 9 (11 - 2 * td0)
  let cap1 := min 9 (11 - 2 * td1)
  let cap2 := min 9 (11 - 2 * td2)
  let cap3 := min 9 (11 - 2 * td3)
  let ruLim := 55 - t0 - t1
  let maxNY6 := min 5 (7 - max t0 t1)
  let maxEAY := min (c2 maxNY6) ((3 * maxNY6) / 2)
  let hbLim := 14 + 2 * maxEAY - 2 * (t0 + t1)
  let ew := B5.ofNat ewm
  if !B5.disj ew forb0 || !B5.disj ew forb1 then false
  else checkEW t0 t1 ruLim maxNY6 hbLim b0 b1 b2 b3 cap0 cap1 cap2 cap3 ew

private lemma checkM0M1_eq_anyRange (m0 m1 : B4) :
    checkM0M1 m0 m1 = anyRange 0 31 (checkOneEw m0 m1) := rfl

end E19H1H1_Leaf3

open E19H1H1_Leaf3 in
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
  have k_09 : checkM0M1 (B4.mk false true false false) (B4.mk true false true false) = false := by
    rw [checkM0M1_eq_anyRange]
    have h_0 : checkOneEw (B4.mk false true false false) (B4.mk true false true false) 0 = false := by decide +kernel
    have h_1 : checkOneEw (B4.mk false true false false) (B4.mk true false true false) 1 = false := by decide +kernel
    have h_2 : checkOneEw (B4.mk false true false false) (B4.mk true false true false) 2 = false := rfl
    have h_3 : checkOneEw (B4.mk false true false false) (B4.mk true false true false) 3 = false := rfl
    have h_4 : checkOneEw (B4.mk false true false false) (B4.mk true false true false) 4 = false := by decide +kernel
    have h_5 : checkOneEw (B4.mk false true false false) (B4.mk true false true false) 5 = false := by decide +kernel
    have h_6 : checkOneEw (B4.mk false true false false) (B4.mk true false true false) 6 = false := rfl
    have h_7 : checkOneEw (B4.mk false true false false) (B4.mk true false true false) 7 = false := rfl
    have h_8 : checkOneEw (B4.mk false true false false) (B4.mk true false true false) 8 = false := by decide +kernel
    have h_9 : checkOneEw (B4.mk false true false false) (B4.mk true false true false) 9 = false := by decide +kernel
    have h_10 : checkOneEw (B4.mk false true false false) (B4.mk true false true false) 10 = false := rfl
    have h_11 : checkOneEw (B4.mk false true false false) (B4.mk true false true false) 11 = false := rfl
    have h_12 : checkOneEw (B4.mk false true false false) (B4.mk true false true false) 12 = false := by decide +kernel
    have h_13 : checkOneEw (B4.mk false true false false) (B4.mk true false true false) 13 = false := by decide +kernel
    have h_14 : checkOneEw (B4.mk false true false false) (B4.mk true false true false) 14 = false := rfl
    have h_15 : checkOneEw (B4.mk false true false false) (B4.mk true false true false) 15 = false := rfl
    have h_16 : checkOneEw (B4.mk false true false false) (B4.mk true false true false) 16 = false := by decide +kernel
    have h_17 : checkOneEw (B4.mk false true false false) (B4.mk true false true false) 17 = false := by decide +kernel
    have h_18 : checkOneEw (B4.mk false true false false) (B4.mk true false true false) 18 = false := rfl
    have h_19 : checkOneEw (B4.mk false true false false) (B4.mk true false true false) 19 = false := rfl
    have h_20 : checkOneEw (B4.mk false true false false) (B4.mk true false true false) 20 = false := by decide +kernel
    have h_21 : checkOneEw (B4.mk false true false false) (B4.mk true false true false) 21 = false := by decide +kernel
    have h_22 : checkOneEw (B4.mk false true false false) (B4.mk true false true false) 22 = false := rfl
    have h_23 : checkOneEw (B4.mk false true false false) (B4.mk true false true false) 23 = false := rfl
    have h_24 : checkOneEw (B4.mk false true false false) (B4.mk true false true false) 24 = false := by decide +kernel
    have h_25 : checkOneEw (B4.mk false true false false) (B4.mk true false true false) 25 = false := by decide +kernel
    have h_26 : checkOneEw (B4.mk false true false false) (B4.mk true false true false) 26 = false := rfl
    have h_27 : checkOneEw (B4.mk false true false false) (B4.mk true false true false) 27 = false := rfl
    have h_28 : checkOneEw (B4.mk false true false false) (B4.mk true false true false) 28 = false := by decide +kernel
    have h_29 : checkOneEw (B4.mk false true false false) (B4.mk true false true false) 29 = false := by decide +kernel
    have h_30 : checkOneEw (B4.mk false true false false) (B4.mk true false true false) 30 = false := rfl
    have h_31 : checkOneEw (B4.mk false true false false) (B4.mk true false true false) 31 = false := rfl
    exact anyRange_0_31_false _ h_0 h_1 h_2 h_3 h_4 h_5 h_6 h_7 h_8 h_9 h_10 h_11 h_12 h_13 h_14 h_15 h_16 h_17 h_18 h_19 h_20 h_21 h_22 h_23 h_24 h_25 h_26 h_27 h_28 h_29 h_30 h_31
  have k_10 : checkM0M1 (B4.mk false true false false) (B4.mk false false false true) = false := by
    rw [checkM0M1_eq_anyRange]
    have h_0 : checkOneEw (B4.mk false true false false) (B4.mk false false false true) 0 = false := by decide +kernel
    have h_1 : checkOneEw (B4.mk false true false false) (B4.mk false false false true) 1 = false := by decide +kernel
    have h_2 : checkOneEw (B4.mk false true false false) (B4.mk false false false true) 2 = false := by decide +kernel
    have h_3 : checkOneEw (B4.mk false true false false) (B4.mk false false false true) 3 = false := by decide +kernel
    have h_4 : checkOneEw (B4.mk false true false false) (B4.mk false false false true) 4 = false := by decide +kernel
    have h_5 : checkOneEw (B4.mk false true false false) (B4.mk false false false true) 5 = false := by decide +kernel
    have h_6 : checkOneEw (B4.mk false true false false) (B4.mk false false false true) 6 = false := by decide +kernel
    have h_7 : checkOneEw (B4.mk false true false false) (B4.mk false false false true) 7 = false := by decide +kernel
    have h_8 : checkOneEw (B4.mk false true false false) (B4.mk false false false true) 8 = false := by decide +kernel
    have h_9 : checkOneEw (B4.mk false true false false) (B4.mk false false false true) 9 = false := by decide +kernel
    have h_10 : checkOneEw (B4.mk false true false false) (B4.mk false false false true) 10 = false := by decide +kernel
    have h_11 : checkOneEw (B4.mk false true false false) (B4.mk false false false true) 11 = false := by decide +kernel
    have h_12 : checkOneEw (B4.mk false true false false) (B4.mk false false false true) 12 = false := by decide +kernel
    have h_13 : checkOneEw (B4.mk false true false false) (B4.mk false false false true) 13 = false := by decide +kernel
    have h_14 : checkOneEw (B4.mk false true false false) (B4.mk false false false true) 14 = false := by decide +kernel
    have h_15 : checkOneEw (B4.mk false true false false) (B4.mk false false false true) 15 = false := by decide +kernel
    have h_16 : checkOneEw (B4.mk false true false false) (B4.mk false false false true) 16 = false := by decide +kernel
    have h_17 : checkOneEw (B4.mk false true false false) (B4.mk false false false true) 17 = false := by decide +kernel
    have h_18 : checkOneEw (B4.mk false true false false) (B4.mk false false false true) 18 = false := by decide +kernel
    have h_19 : checkOneEw (B4.mk false true false false) (B4.mk false false false true) 19 = false := by decide +kernel
    have h_20 : checkOneEw (B4.mk false true false false) (B4.mk false false false true) 20 = false := by decide +kernel
    have h_21 : checkOneEw (B4.mk false true false false) (B4.mk false false false true) 21 = false := by decide +kernel
    have h_22 : checkOneEw (B4.mk false true false false) (B4.mk false false false true) 22 = false := by decide +kernel
    have h_23 : checkOneEw (B4.mk false true false false) (B4.mk false false false true) 23 = false := by decide +kernel
    have h_24 : checkOneEw (B4.mk false true false false) (B4.mk false false false true) 24 = false := by decide +kernel
    have h_25 : checkOneEw (B4.mk false true false false) (B4.mk false false false true) 25 = false := by decide +kernel
    have h_26 : checkOneEw (B4.mk false true false false) (B4.mk false false false true) 26 = false := by decide +kernel
    have h_27 : checkOneEw (B4.mk false true false false) (B4.mk false false false true) 27 = false := by decide +kernel
    have h_28 : checkOneEw (B4.mk false true false false) (B4.mk false false false true) 28 = false := by decide +kernel
    have h_29 : checkOneEw (B4.mk false true false false) (B4.mk false false false true) 29 = false := by decide +kernel
    have h_30 : checkOneEw (B4.mk false true false false) (B4.mk false false false true) 30 = false := by decide +kernel
    have h_31 : checkOneEw (B4.mk false true false false) (B4.mk false false false true) 31 = false := by decide +kernel
    exact anyRange_0_31_false _ h_0 h_1 h_2 h_3 h_4 h_5 h_6 h_7 h_8 h_9 h_10 h_11 h_12 h_13 h_14 h_15 h_16 h_17 h_18 h_19 h_20 h_21 h_22 h_23 h_24 h_25 h_26 h_27 h_28 h_29 h_30 h_31
  have k_11 : checkM0M1 (B4.mk false true false false) (B4.mk true false false true) = false := by
    rw [checkM0M1_eq_anyRange]
    have h_0 : checkOneEw (B4.mk false true false false) (B4.mk true false false true) 0 = false := by decide +kernel
    have h_1 : checkOneEw (B4.mk false true false false) (B4.mk true false false true) 1 = false := by decide +kernel
    have h_2 : checkOneEw (B4.mk false true false false) (B4.mk true false false true) 2 = false := by decide +kernel
    have h_3 : checkOneEw (B4.mk false true false false) (B4.mk true false false true) 3 = false := by decide +kernel
    have h_4 : checkOneEw (B4.mk false true false false) (B4.mk true false false true) 4 = false := rfl
    have h_5 : checkOneEw (B4.mk false true false false) (B4.mk true false false true) 5 = false := rfl
    have h_6 : checkOneEw (B4.mk false true false false) (B4.mk true false false true) 6 = false := rfl
    have h_7 : checkOneEw (B4.mk false true false false) (B4.mk true false false true) 7 = false := rfl
    have h_8 : checkOneEw (B4.mk false true false false) (B4.mk true false false true) 8 = false := by decide +kernel
    have h_9 : checkOneEw (B4.mk false true false false) (B4.mk true false false true) 9 = false := by decide +kernel
    have h_10 : checkOneEw (B4.mk false true false false) (B4.mk true false false true) 10 = false := by decide +kernel
    have h_11 : checkOneEw (B4.mk false true false false) (B4.mk true false false true) 11 = false := by decide +kernel
    have h_12 : checkOneEw (B4.mk false true false false) (B4.mk true false false true) 12 = false := rfl
    have h_13 : checkOneEw (B4.mk false true false false) (B4.mk true false false true) 13 = false := rfl
    have h_14 : checkOneEw (B4.mk false true false false) (B4.mk true false false true) 14 = false := rfl
    have h_15 : checkOneEw (B4.mk false true false false) (B4.mk true false false true) 15 = false := rfl
    have h_16 : checkOneEw (B4.mk false true false false) (B4.mk true false false true) 16 = false := by decide +kernel
    have h_17 : checkOneEw (B4.mk false true false false) (B4.mk true false false true) 17 = false := by decide +kernel
    have h_18 : checkOneEw (B4.mk false true false false) (B4.mk true false false true) 18 = false := by decide +kernel
    have h_19 : checkOneEw (B4.mk false true false false) (B4.mk true false false true) 19 = false := by decide +kernel
    have h_20 : checkOneEw (B4.mk false true false false) (B4.mk true false false true) 20 = false := rfl
    have h_21 : checkOneEw (B4.mk false true false false) (B4.mk true false false true) 21 = false := rfl
    have h_22 : checkOneEw (B4.mk false true false false) (B4.mk true false false true) 22 = false := rfl
    have h_23 : checkOneEw (B4.mk false true false false) (B4.mk true false false true) 23 = false := rfl
    have h_24 : checkOneEw (B4.mk false true false false) (B4.mk true false false true) 24 = false := by decide +kernel
    have h_25 : checkOneEw (B4.mk false true false false) (B4.mk true false false true) 25 = false := by decide +kernel
    have h_26 : checkOneEw (B4.mk false true false false) (B4.mk true false false true) 26 = false := by decide +kernel
    have h_27 : checkOneEw (B4.mk false true false false) (B4.mk true false false true) 27 = false := by decide +kernel
    have h_28 : checkOneEw (B4.mk false true false false) (B4.mk true false false true) 28 = false := rfl
    have h_29 : checkOneEw (B4.mk false true false false) (B4.mk true false false true) 29 = false := rfl
    have h_30 : checkOneEw (B4.mk false true false false) (B4.mk true false false true) 30 = false := rfl
    have h_31 : checkOneEw (B4.mk false true false false) (B4.mk true false false true) 31 = false := rfl
    exact anyRange_0_31_false _ h_0 h_1 h_2 h_3 h_4 h_5 h_6 h_7 h_8 h_9 h_10 h_11 h_12 h_13 h_14 h_15 h_16 h_17 h_18 h_19 h_20 h_21 h_22 h_23 h_24 h_25 h_26 h_27 h_28 h_29 h_30 h_31
  have k_12 : checkM0M1 (B4.mk false false true false) (B4.mk true false false false) = false := by
    rw [checkM0M1_eq_anyRange]
    have h_0 : checkOneEw (B4.mk false false true false) (B4.mk true false false false) 0 = false := by decide +kernel
    have h_1 : checkOneEw (B4.mk false false true false) (B4.mk true false false false) 1 = false := by decide +kernel
    have h_2 : checkOneEw (B4.mk false false true false) (B4.mk true false false false) 2 = false := by decide +kernel
    have h_3 : checkOneEw (B4.mk false false true false) (B4.mk true false false false) 3 = false := by decide +kernel
    have h_4 : checkOneEw (B4.mk false false true false) (B4.mk true false false false) 4 = false := by decide +kernel
    have h_5 : checkOneEw (B4.mk false false true false) (B4.mk true false false false) 5 = false := by decide +kernel
    have h_6 : checkOneEw (B4.mk false false true false) (B4.mk true false false false) 6 = false := by decide +kernel
    have h_7 : checkOneEw (B4.mk false false true false) (B4.mk true false false false) 7 = false := by decide +kernel
    have h_8 : checkOneEw (B4.mk false false true false) (B4.mk true false false false) 8 = false := by decide +kernel
    have h_9 : checkOneEw (B4.mk false false true false) (B4.mk true false false false) 9 = false := by decide +kernel
    have h_10 : checkOneEw (B4.mk false false true false) (B4.mk true false false false) 10 = false := by decide +kernel
    have h_11 : checkOneEw (B4.mk false false true false) (B4.mk true false false false) 11 = false := by decide +kernel
    have h_12 : checkOneEw (B4.mk false false true false) (B4.mk true false false false) 12 = false := by decide +kernel
    have h_13 : checkOneEw (B4.mk false false true false) (B4.mk true false false false) 13 = false := by decide +kernel
    have h_14 : checkOneEw (B4.mk false false true false) (B4.mk true false false false) 14 = false := by decide +kernel
    have h_15 : checkOneEw (B4.mk false false true false) (B4.mk true false false false) 15 = false := by decide +kernel
    have h_16 : checkOneEw (B4.mk false false true false) (B4.mk true false false false) 16 = false := by decide +kernel
    have h_17 : checkOneEw (B4.mk false false true false) (B4.mk true false false false) 17 = false := by decide +kernel
    have h_18 : checkOneEw (B4.mk false false true false) (B4.mk true false false false) 18 = false := by decide +kernel
    have h_19 : checkOneEw (B4.mk false false true false) (B4.mk true false false false) 19 = false := by decide +kernel
    have h_20 : checkOneEw (B4.mk false false true false) (B4.mk true false false false) 20 = false := by decide +kernel
    have h_21 : checkOneEw (B4.mk false false true false) (B4.mk true false false false) 21 = false := by decide +kernel
    have h_22 : checkOneEw (B4.mk false false true false) (B4.mk true false false false) 22 = false := by decide +kernel
    have h_23 : checkOneEw (B4.mk false false true false) (B4.mk true false false false) 23 = false := by decide +kernel
    have h_24 : checkOneEw (B4.mk false false true false) (B4.mk true false false false) 24 = false := by decide +kernel
    have h_25 : checkOneEw (B4.mk false false true false) (B4.mk true false false false) 25 = false := by decide +kernel
    have h_26 : checkOneEw (B4.mk false false true false) (B4.mk true false false false) 26 = false := by decide +kernel
    have h_27 : checkOneEw (B4.mk false false true false) (B4.mk true false false false) 27 = false := by decide +kernel
    have h_28 : checkOneEw (B4.mk false false true false) (B4.mk true false false false) 28 = false := by decide +kernel
    have h_29 : checkOneEw (B4.mk false false true false) (B4.mk true false false false) 29 = false := by decide +kernel
    have h_30 : checkOneEw (B4.mk false false true false) (B4.mk true false false false) 30 = false := by decide +kernel
    have h_31 : checkOneEw (B4.mk false false true false) (B4.mk true false false false) 31 = false := by decide +kernel
    exact anyRange_0_31_false _ h_0 h_1 h_2 h_3 h_4 h_5 h_6 h_7 h_8 h_9 h_10 h_11 h_12 h_13 h_14 h_15 h_16 h_17 h_18 h_19 h_20 h_21 h_22 h_23 h_24 h_25 h_26 h_27 h_28 h_29 h_30 h_31
  have k_13 : checkM0M1 (B4.mk false false true false) (B4.mk false false true false) = false := by
    rw [checkM0M1_eq_anyRange]
    have h_0 : checkOneEw (B4.mk false false true false) (B4.mk false false true false) 0 = false := by decide +kernel
    have h_1 : checkOneEw (B4.mk false false true false) (B4.mk false false true false) 1 = false := by decide +kernel
    have h_2 : checkOneEw (B4.mk false false true false) (B4.mk false false true false) 2 = false := by decide +kernel
    have h_3 : checkOneEw (B4.mk false false true false) (B4.mk false false true false) 3 = false := by decide +kernel
    have h_4 : checkOneEw (B4.mk false false true false) (B4.mk false false true false) 4 = false := by decide +kernel
    have h_5 : checkOneEw (B4.mk false false true false) (B4.mk false false true false) 5 = false := by decide +kernel
    have h_6 : checkOneEw (B4.mk false false true false) (B4.mk false false true false) 6 = false := by decide +kernel
    have h_7 : checkOneEw (B4.mk false false true false) (B4.mk false false true false) 7 = false := by decide +kernel
    have h_8 : checkOneEw (B4.mk false false true false) (B4.mk false false true false) 8 = false := by decide +kernel
    have h_9 : checkOneEw (B4.mk false false true false) (B4.mk false false true false) 9 = false := by decide +kernel
    have h_10 : checkOneEw (B4.mk false false true false) (B4.mk false false true false) 10 = false := by decide +kernel
    have h_11 : checkOneEw (B4.mk false false true false) (B4.mk false false true false) 11 = false := by decide +kernel
    have h_12 : checkOneEw (B4.mk false false true false) (B4.mk false false true false) 12 = false := by decide +kernel
    have h_13 : checkOneEw (B4.mk false false true false) (B4.mk false false true false) 13 = false := by decide +kernel
    have h_14 : checkOneEw (B4.mk false false true false) (B4.mk false false true false) 14 = false := by decide +kernel
    have h_15 : checkOneEw (B4.mk false false true false) (B4.mk false false true false) 15 = false := by decide +kernel
    have h_16 : checkOneEw (B4.mk false false true false) (B4.mk false false true false) 16 = false := by decide +kernel
    have h_17 : checkOneEw (B4.mk false false true false) (B4.mk false false true false) 17 = false := by decide +kernel
    have h_18 : checkOneEw (B4.mk false false true false) (B4.mk false false true false) 18 = false := by decide +kernel
    have h_19 : checkOneEw (B4.mk false false true false) (B4.mk false false true false) 19 = false := by decide +kernel
    have h_20 : checkOneEw (B4.mk false false true false) (B4.mk false false true false) 20 = false := by decide +kernel
    have h_21 : checkOneEw (B4.mk false false true false) (B4.mk false false true false) 21 = false := by decide +kernel
    have h_22 : checkOneEw (B4.mk false false true false) (B4.mk false false true false) 22 = false := by decide +kernel
    have h_23 : checkOneEw (B4.mk false false true false) (B4.mk false false true false) 23 = false := by decide +kernel
    have h_24 : checkOneEw (B4.mk false false true false) (B4.mk false false true false) 24 = false := by decide +kernel
    have h_25 : checkOneEw (B4.mk false false true false) (B4.mk false false true false) 25 = false := by decide +kernel
    have h_26 : checkOneEw (B4.mk false false true false) (B4.mk false false true false) 26 = false := by decide +kernel
    have h_27 : checkOneEw (B4.mk false false true false) (B4.mk false false true false) 27 = false := by decide +kernel
    have h_28 : checkOneEw (B4.mk false false true false) (B4.mk false false true false) 28 = false := by decide +kernel
    have h_29 : checkOneEw (B4.mk false false true false) (B4.mk false false true false) 29 = false := by decide +kernel
    have h_30 : checkOneEw (B4.mk false false true false) (B4.mk false false true false) 30 = false := by decide +kernel
    have h_31 : checkOneEw (B4.mk false false true false) (B4.mk false false true false) 31 = false := by decide +kernel
    exact anyRange_0_31_false _ h_0 h_1 h_2 h_3 h_4 h_5 h_6 h_7 h_8 h_9 h_10 h_11 h_12 h_13 h_14 h_15 h_16 h_17 h_18 h_19 h_20 h_21 h_22 h_23 h_24 h_25 h_26 h_27 h_28 h_29 h_30 h_31
  exact ⟨k_09, k_10, k_11, k_12, k_13⟩
