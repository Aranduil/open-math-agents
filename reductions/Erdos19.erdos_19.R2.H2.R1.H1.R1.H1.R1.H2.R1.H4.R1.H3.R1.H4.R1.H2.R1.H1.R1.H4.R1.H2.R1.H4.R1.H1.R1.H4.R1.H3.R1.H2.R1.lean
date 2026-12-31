import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1

open private c2 b2n bit pop3 pop5
  and5 or10 mF fD minR3
  mpr vrW aR anyUp
  ceF cny2 cm01
  aR_eq_true aR_exists if_false_eq_true
  G3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1

namespace B14H3Help
open B14Decide

private def checkM0M1P0Fast (m0 m1 p0 : Nat) : Bool :=
  let t0 := 3 - pop5 m0; let t1 := 3 - pop5 m1; let ttMin := t0 + t1; let c2B := c2 t0 + c2 t1
  let forb := or10 (mF 28) (or10 (mF m0) (mF m1))
  let fd0 := fD forb 0; let fd1 := fD forb 1; let fd2 := fD forb 2
  let fd3 := fD forb 3; let fd4 := fD forb 4
  let td0 := b2n (bit m1 0); let td1 := b2n (bit m0 1)
  let td2 := 1 + b2n (bit m0 2) + b2n (bit m1 2)
  let td3 := 1 + b2n (bit m0 3) + b2n (bit m1 3)
  let td4 := 1 + b2n (bit m0 4) + b2n (bit m1 4)
  let bu0 := 1 + b2n (bit m1 0) * 2
  let bu1 := 2 + b2n (bit m0 1)
  let bu2 := 4 + b2n (bit m0 2) + b2n (bit m1 2) * 2
  let bu3 := 4 + b2n (bit m0 3) + b2n (bit m1 3) * 2
  let bu4 := 4 + b2n (bit m0 4) + b2n (bit m1 4) * 2
  let bp0 := pop3 bu0; let bp1 := pop3 bu1; let bp2 := pop3 bu2; let bp3 := pop3 bu3; let bp4 := pop3 bu4
  let buPopSum := bp0 + bp1 + bp2 + bp3 + bp4
  let minExT := if pop5 (and5 m0 28) == 0 && pop5 (and5 m1 28) == 0 then 1
                else if pop5 (and5 m0 28) == 0 || pop5 (and5 m1 28) == 0 then 1 else 0
  let mp0 := mpr td0 0 fd0 1; let mp1 := mpr td1 0 fd1 1
  let mp2 := mpr td2 1 fd2 0; let mp3 := mpr td3 1 fd3 0; let mp4 := mpr td4 1 fd4 0
  if mp0 < p0 then false else
    if !vrW td0 0 bp0 fd0 1 p0 then false else
    aR 0 mp1 fun p1 =>
      if !vrW td1 0 bp1 fd1 1 p1 then false else
      aR 0 mp2 fun p2 =>
        if !vrW td2 1 bp2 fd2 0 p2 then false else
        aR 0 mp3 fun p3 =>
          if !vrW td3 1 bp3 fd3 0 p3 then false else
          aR 0 mp4 fun p4 =>
            if !vrW td4 1 bp4 fd4 0 p4 then false else
            let P := p0 + p1 + p2 + p3 + p4
            if 16 < P then false else
            let rMin := minR3 c2B P
            if 13 < 3 + minExT + rMin then false else
            let maxSpAll := min 72 (126 - 6 * (3 + minExT + rMin))
            let s0 := decide (0 < p0); let s1 := decide (0 < p1); let s2 := decide (0 < p2)
            let s3 := decide (0 < p3); let s4 := decide (0 < p4)
            let cntS := b2n s0 + b2n s1 + b2n s2 + b2n s3 + b2n s4
            let freeInS :=
              b2n (s0 && s1 && !bit forb 0) + b2n (s0 && s2 && !bit forb 1) +
              b2n (s0 && s3 && !bit forb 2) + b2n (s0 && s4 && !bit forb 3) +
              b2n (s1 && s2 && !bit forb 4) + b2n (s1 && s3 && !bit forb 5) +
              b2n (s1 && s4 && !bit forb 6)
            let eRYW_lo :=
              (if s0 then 5 - fd0 else 0) + (if s1 then 5 - fd1 else 0) +
              (if s2 then 5 - fd2 else 0) + (if s3 then 5 - fd3 else 0) + (if s4 then 5 - fd4 else 0)
            let sumRNw := max (10 * cntS - 2 * freeInS) (5 * cntS + eRYW_lo)
            let pdA_lo := sumRNw + 2 + 2 * P
            let ruA_lo := sumRNw + buPopSum + P
            if maxSpAll < 14 + pdA_lo || 100 < 39 + ttMin + ruA_lo || 12 + P < eRYW_lo + 2 * ttMin then false else
            let r0m := if s0 then 5 else 0; let r1m := if s1 then 5 else 0
            let r2m := if s2 then 5 else 0; let r3m := if s3 then 5 else 0; let r4m := if s4 then 5 else 0
            let mtSum :=
              min (4 - p0) ((11 - r0m - bp0 - td0 - p0) / 2) +
              min (4 - p1) ((11 - r1m - bp1 - td1 - p1) / 2) +
              min (4 - p2) ((10 - r2m - bp2 - td2 - p2) / 2) +
              min (4 - p3) ((10 - r3m - bp3 - td3 - p3) / 2) +
              min (4 - p4) ((10 - r4m - bp4 - td4 - p4) / 2)
            if (24 - P + mtSum) / 3 < rMin then false else
            let cap0 := min (if s0 then 8 else 9) (11 - 2 * td0)
            let cap1 := min (if s1 then 8 else 9) (11 - 2 * td1)
            let ma0 := cap0 - r0m; let ma1 := cap1 - r1m
            let uHi0 := min 7 ((11 - r0m + ma0) / 2); let uHi1 := min 7 ((11 - r1m + ma1) / 2)
            aR 0 3 fun bm =>
              let mf0 := if !bit bm 0 then 4 else p0; let mf1 := if !bit bm 1 then 4 else p1
              if uHi0 < bp0 + mf0 || uHi1 < bp1 + mf1 then false else
              let na0b := max (1 + p0) (2 * (bp0 + mf0) + r0m - 11)
              let na1b := max (1 + p1) (2 * (bp1 + mf1) + r1m - 11)
              let covBm := (if bit bm 0 then 6 else t0) + (if bit bm 1 then 6 else t1)
              let spBm := 14 + pdA_lo + (na0b - (1 + p0)) + (na1b - (1 + p1))
              if ma0 < na0b || ma1 < na1b || 12 + P < eRYW_lo + ttMin + covBm || maxSpAll < spBm then false else
              ceF m0 m1 forb td0 td1 td2 td3 td4 bu0 bu1 bu2 bu3 bu4 buPopSum
                p0 p1 p2 p3 p4 P bm na0b na1b t0 t1 ttMin covBm c2B rMin maxSpAll




private lemma checkM0M1P0Fast_false_imp_P01 {m0 m1 p0 p1 : Nat}
    (h : checkM0M1P0Fast m0 m1 p0 = false) :
    cm01 m0 m1 p0 p1 = false := by
  by_contra hne
  have ht : cm01 m0 m1 p0 p1 = true := Bool.eq_true_of_not_eq_false hne
  unfold cm01 at ht
  dsimp only at ht
  obtain ⟨h1, ht⟩ := if_false_eq_true ht
  obtain ⟨h2, ht⟩ := if_false_eq_true ht
  obtain ⟨h3, ht⟩ := if_false_eq_true ht
  have ht0 : checkM0M1P0Fast m0 m1 p0 = true := by
    unfold checkM0M1P0Fast
    dsimp only
    rw [if_neg h1, if_neg h2]
    exact aR_eq_true (Nat.zero_le _) (Nat.le_of_not_lt h3) ht
  rw [h] at ht0
  exact Bool.false_ne_true ht0



private def checkM0M1P012Fast (m0 m1 p0 p1 p2 : Nat) : Bool :=
  let t0 := 3 - pop5 m0; let t1 := 3 - pop5 m1; let ttMin := t0 + t1; let c2B := c2 t0 + c2 t1
  let forb := or10 (mF 28) (or10 (mF m0) (mF m1))
  let fd0 := fD forb 0; let fd1 := fD forb 1; let fd2 := fD forb 2
  let fd3 := fD forb 3; let fd4 := fD forb 4
  let td0 := b2n (bit m1 0); let td1 := b2n (bit m0 1)
  let td2 := 1 + b2n (bit m0 2) + b2n (bit m1 2)
  let td3 := 1 + b2n (bit m0 3) + b2n (bit m1 3)
  let td4 := 1 + b2n (bit m0 4) + b2n (bit m1 4)
  let bu0 := 1 + b2n (bit m1 0) * 2
  let bu1 := 2 + b2n (bit m0 1)
  let bu2 := 4 + b2n (bit m0 2) + b2n (bit m1 2) * 2
  let bu3 := 4 + b2n (bit m0 3) + b2n (bit m1 3) * 2
  let bu4 := 4 + b2n (bit m0 4) + b2n (bit m1 4) * 2
  let bp0 := pop3 bu0; let bp1 := pop3 bu1; let bp2 := pop3 bu2; let bp3 := pop3 bu3; let bp4 := pop3 bu4
  let buPopSum := bp0 + bp1 + bp2 + bp3 + bp4
  let minExT := if pop5 (and5 m0 28) == 0 && pop5 (and5 m1 28) == 0 then 1
                else if pop5 (and5 m0 28) == 0 || pop5 (and5 m1 28) == 0 then 1 else 0
  let mp0 := mpr td0 0 fd0 1; let mp1 := mpr td1 0 fd1 1
  let mp2 := mpr td2 1 fd2 0; let mp3 := mpr td3 1 fd3 0; let mp4 := mpr td4 1 fd4 0
  if mp0 < p0 then false else
    if !vrW td0 0 bp0 fd0 1 p0 then false else
    if mp1 < p1 then false else
      if !vrW td1 0 bp1 fd1 1 p1 then false else
      if mp2 < p2 then false else
        if !vrW td2 1 bp2 fd2 0 p2 then false else
        aR 0 mp3 fun p3 =>
          if !vrW td3 1 bp3 fd3 0 p3 then false else
          aR 0 mp4 fun p4 =>
            if !vrW td4 1 bp4 fd4 0 p4 then false else
            let P := p0 + p1 + p2 + p3 + p4
            if 16 < P then false else
            let rMin := minR3 c2B P
            if 13 < 3 + minExT + rMin then false else
            let maxSpAll := min 72 (126 - 6 * (3 + minExT + rMin))
            let s0 := decide (0 < p0); let s1 := decide (0 < p1); let s2 := decide (0 < p2)
            let s3 := decide (0 < p3); let s4 := decide (0 < p4)
            let cntS := b2n s0 + b2n s1 + b2n s2 + b2n s3 + b2n s4
            let freeInS :=
              b2n (s0 && s1 && !bit forb 0) + b2n (s0 && s2 && !bit forb 1) +
              b2n (s0 && s3 && !bit forb 2) + b2n (s0 && s4 && !bit forb 3) +
              b2n (s1 && s2 && !bit forb 4) + b2n (s1 && s3 && !bit forb 5) +
              b2n (s1 && s4 && !bit forb 6)
            let eRYW_lo :=
              (if s0 then 5 - fd0 else 0) + (if s1 then 5 - fd1 else 0) +
              (if s2 then 5 - fd2 else 0) + (if s3 then 5 - fd3 else 0) + (if s4 then 5 - fd4 else 0)
            let sumRNw := max (10 * cntS - 2 * freeInS) (5 * cntS + eRYW_lo)
            let pdA_lo := sumRNw + 2 + 2 * P
            let ruA_lo := sumRNw + buPopSum + P
            if maxSpAll < 14 + pdA_lo || 100 < 39 + ttMin + ruA_lo || 12 + P < eRYW_lo + 2 * ttMin then false else
            let r0m := if s0 then 5 else 0; let r1m := if s1 then 5 else 0
            let r2m := if s2 then 5 else 0; let r3m := if s3 then 5 else 0; let r4m := if s4 then 5 else 0
            let mtSum :=
              min (4 - p0) ((11 - r0m - bp0 - td0 - p0) / 2) +
              min (4 - p1) ((11 - r1m - bp1 - td1 - p1) / 2) +
              min (4 - p2) ((10 - r2m - bp2 - td2 - p2) / 2) +
              min (4 - p3) ((10 - r3m - bp3 - td3 - p3) / 2) +
              min (4 - p4) ((10 - r4m - bp4 - td4 - p4) / 2)
            if (24 - P + mtSum) / 3 < rMin then false else
            let cap0 := min (if s0 then 8 else 9) (11 - 2 * td0)
            let cap1 := min (if s1 then 8 else 9) (11 - 2 * td1)
            let ma0 := cap0 - r0m; let ma1 := cap1 - r1m
            let uHi0 := min 7 ((11 - r0m + ma0) / 2); let uHi1 := min 7 ((11 - r1m + ma1) / 2)
            aR 0 3 fun bm =>
              let mf0 := if !bit bm 0 then 4 else p0; let mf1 := if !bit bm 1 then 4 else p1
              if uHi0 < bp0 + mf0 || uHi1 < bp1 + mf1 then false else
              let na0b := max (1 + p0) (2 * (bp0 + mf0) + r0m - 11)
              let na1b := max (1 + p1) (2 * (bp1 + mf1) + r1m - 11)
              let covBm := (if bit bm 0 then 6 else t0) + (if bit bm 1 then 6 else t1)
              let spBm := 14 + pdA_lo + (na0b - (1 + p0)) + (na1b - (1 + p1))
              if ma0 < na0b || ma1 < na1b || 12 + P < eRYW_lo + ttMin + covBm || maxSpAll < spBm then false else
              ceF m0 m1 forb td0 td1 td2 td3 td4 bu0 bu1 bu2 bu3 bu4 buPopSum
                p0 p1 p2 p3 p4 P bm na0b na1b t0 t1 ttMin covBm c2B rMin maxSpAll


private lemma checkM0M1P012Fast_false_imp_P01 {m0 m1 p0 p1 : Nat}
    (h0 : checkM0M1P012Fast m0 m1 p0 p1 0 = false)
    (h1 : checkM0M1P012Fast m0 m1 p0 p1 1 = false)
    (h2 : checkM0M1P012Fast m0 m1 p0 p1 2 = false)
    (h3 : checkM0M1P012Fast m0 m1 p0 p1 3 = false) :
    cm01 m0 m1 p0 p1 = false := by
  by_contra ht
  have ht' : cm01 m0 m1 p0 p1 = true := Bool.eq_true_of_not_eq_false ht
  unfold cm01 at ht'
  dsimp only at ht'
  obtain ⟨hmp0, ht'⟩ := if_false_eq_true ht'
  obtain ⟨hv0, ht'⟩ := if_false_eq_true ht'
  obtain ⟨hmp1, ht'⟩ := if_false_eq_true ht'
  obtain ⟨hv1, ht'⟩ := if_false_eq_true ht'
  obtain ⟨p2, _, hp2_le, hp2_t⟩ := aR_exists ht'
  have hmp2_le : mpr (1 + b2n (bit m0 2) + b2n (bit m1 2)) 1
      (fD (or10 (mF 28) (or10 (mF m0) (mF m1))) 2) 0 ≤ 3 := by
    unfold mpr; dsimp only; split_ifs <;> omega
  have hp2c : p2 = 0 ∨ p2 = 1 ∨ p2 = 2 ∨ p2 = 3 := by omega
  have h12 : checkM0M1P012Fast m0 m1 p0 p1 p2 = true := by
    unfold checkM0M1P012Fast; dsimp only
    rw [if_neg hmp0, if_neg hv0, if_neg hmp1, if_neg hv1, if_neg (by omega)]
    exact hp2_t
  rcases hp2c with rfl | rfl | rfl | rfl
  · rw [h0] at h12; exact nomatch h12
  · rw [h1] at h12; exact nomatch h12
  · rw [h2] at h12; exact nomatch h12
  · rw [h3] at h12; exact nomatch h12


private def checkM0M1P0123Fast (m0 m1 p0 p1 p2 p3 : Nat) : Bool :=
  let t0 := 3 - pop5 m0; let t1 := 3 - pop5 m1; let ttMin := t0 + t1; let c2B := c2 t0 + c2 t1
  let forb := or10 (mF 28) (or10 (mF m0) (mF m1))
  let fd0 := fD forb 0; let fd1 := fD forb 1; let fd2 := fD forb 2
  let fd3 := fD forb 3; let fd4 := fD forb 4
  let td0 := b2n (bit m1 0); let td1 := b2n (bit m0 1)
  let td2 := 1 + b2n (bit m0 2) + b2n (bit m1 2)
  let td3 := 1 + b2n (bit m0 3) + b2n (bit m1 3)
  let td4 := 1 + b2n (bit m0 4) + b2n (bit m1 4)
  let bu0 := 1 + b2n (bit m1 0) * 2
  let bu1 := 2 + b2n (bit m0 1)
  let bu2 := 4 + b2n (bit m0 2) + b2n (bit m1 2) * 2
  let bu3 := 4 + b2n (bit m0 3) + b2n (bit m1 3) * 2
  let bu4 := 4 + b2n (bit m0 4) + b2n (bit m1 4) * 2
  let bp0 := pop3 bu0; let bp1 := pop3 bu1; let bp2 := pop3 bu2; let bp3 := pop3 bu3; let bp4 := pop3 bu4
  let buPopSum := bp0 + bp1 + bp2 + bp3 + bp4
  let minExT := if pop5 (and5 m0 28) == 0 && pop5 (and5 m1 28) == 0 then 1
                else if pop5 (and5 m0 28) == 0 || pop5 (and5 m1 28) == 0 then 1 else 0
  let mp0 := mpr td0 0 fd0 1; let mp1 := mpr td1 0 fd1 1
  let mp2 := mpr td2 1 fd2 0; let mp3 := mpr td3 1 fd3 0; let mp4 := mpr td4 1 fd4 0
  if mp0 < p0 then false else
    if !vrW td0 0 bp0 fd0 1 p0 then false else
    if mp1 < p1 then false else
      if !vrW td1 0 bp1 fd1 1 p1 then false else
      if mp2 < p2 then false else
        if !vrW td2 1 bp2 fd2 0 p2 then false else
        if mp3 < p3 then false else
          if !vrW td3 1 bp3 fd3 0 p3 then false else
          aR 0 mp4 fun p4 =>
            if !vrW td4 1 bp4 fd4 0 p4 then false else
            let P := p0 + p1 + p2 + p3 + p4
            if 16 < P then false else
            let rMin := minR3 c2B P
            if 13 < 3 + minExT + rMin then false else
            let maxSpAll := min 72 (126 - 6 * (3 + minExT + rMin))
            let s0 := decide (0 < p0); let s1 := decide (0 < p1); let s2 := decide (0 < p2)
            let s3 := decide (0 < p3); let s4 := decide (0 < p4)
            let cntS := b2n s0 + b2n s1 + b2n s2 + b2n s3 + b2n s4
            let freeInS :=
              b2n (s0 && s1 && !bit forb 0) + b2n (s0 && s2 && !bit forb 1) +
              b2n (s0 && s3 && !bit forb 2) + b2n (s0 && s4 && !bit forb 3) +
              b2n (s1 && s2 && !bit forb 4) + b2n (s1 && s3 && !bit forb 5) +
              b2n (s1 && s4 && !bit forb 6)
            let eRYW_lo :=
              (if s0 then 5 - fd0 else 0) + (if s1 then 5 - fd1 else 0) +
              (if s2 then 5 - fd2 else 0) + (if s3 then 5 - fd3 else 0) + (if s4 then 5 - fd4 else 0)
            let sumRNw := max (10 * cntS - 2 * freeInS) (5 * cntS + eRYW_lo)
            let pdA_lo := sumRNw + 2 + 2 * P
            let ruA_lo := sumRNw + buPopSum + P
            if maxSpAll < 14 + pdA_lo || 100 < 39 + ttMin + ruA_lo || 12 + P < eRYW_lo + 2 * ttMin then false else
            let r0m := if s0 then 5 else 0; let r1m := if s1 then 5 else 0
            let r2m := if s2 then 5 else 0; let r3m := if s3 then 5 else 0; let r4m := if s4 then 5 else 0
            let mtSum :=
              min (4 - p0) ((11 - r0m - bp0 - td0 - p0) / 2) +
              min (4 - p1) ((11 - r1m - bp1 - td1 - p1) / 2) +
              min (4 - p2) ((10 - r2m - bp2 - td2 - p2) / 2) +
              min (4 - p3) ((10 - r3m - bp3 - td3 - p3) / 2) +
              min (4 - p4) ((10 - r4m - bp4 - td4 - p4) / 2)
            if (24 - P + mtSum) / 3 < rMin then false else
            let cap0 := min (if s0 then 8 else 9) (11 - 2 * td0)
            let cap1 := min (if s1 then 8 else 9) (11 - 2 * td1)
            let ma0 := cap0 - r0m; let ma1 := cap1 - r1m
            let uHi0 := min 7 ((11 - r0m + ma0) / 2); let uHi1 := min 7 ((11 - r1m + ma1) / 2)
            aR 0 3 fun bm =>
              let mf0 := if !bit bm 0 then 4 else p0; let mf1 := if !bit bm 1 then 4 else p1
              if uHi0 < bp0 + mf0 || uHi1 < bp1 + mf1 then false else
              let na0b := max (1 + p0) (2 * (bp0 + mf0) + r0m - 11)
              let na1b := max (1 + p1) (2 * (bp1 + mf1) + r1m - 11)
              let covBm := (if bit bm 0 then 6 else t0) + (if bit bm 1 then 6 else t1)
              let spBm := 14 + pdA_lo + (na0b - (1 + p0)) + (na1b - (1 + p1))
              if ma0 < na0b || ma1 < na1b || 12 + P < eRYW_lo + ttMin + covBm || maxSpAll < spBm then false else
              ceF m0 m1 forb td0 td1 td2 td3 td4 bu0 bu1 bu2 bu3 bu4 buPopSum
                p0 p1 p2 p3 p4 P bm na0b na1b t0 t1 ttMin covBm c2B rMin maxSpAll



private lemma checkM0M1P0123Fast_false_imp_P012 {m0 m1 p0 p1 p2 : Nat}
    (h0 : checkM0M1P0123Fast m0 m1 p0 p1 p2 0 = false)
    (h1 : checkM0M1P0123Fast m0 m1 p0 p1 p2 1 = false)
    (h2 : checkM0M1P0123Fast m0 m1 p0 p1 p2 2 = false)
    (h3 : checkM0M1P0123Fast m0 m1 p0 p1 p2 3 = false) :
    checkM0M1P012Fast m0 m1 p0 p1 p2 = false := by
  by_contra ht
  have ht' : checkM0M1P012Fast m0 m1 p0 p1 p2 = true := Bool.eq_true_of_not_eq_false ht
  unfold checkM0M1P012Fast at ht'
  dsimp only at ht'
  obtain ⟨hmp0, ht'⟩ := if_false_eq_true ht'
  obtain ⟨hv0, ht'⟩ := if_false_eq_true ht'
  obtain ⟨hmp1, ht'⟩ := if_false_eq_true ht'
  obtain ⟨hv1, ht'⟩ := if_false_eq_true ht'
  obtain ⟨hmp2, ht'⟩ := if_false_eq_true ht'
  obtain ⟨hv2, ht'⟩ := if_false_eq_true ht'
  obtain ⟨p3, _, hp3_le, hp3_t⟩ := aR_exists ht'
  have hmp3_le : mpr (1 + b2n (bit m0 3) + b2n (bit m1 3)) 1
      (fD (or10 (mF 28) (or10 (mF m0) (mF m1))) 3) 0 ≤ 3 := by
    unfold mpr; dsimp only; split_ifs <;> omega
  have hp3c : p3 = 0 ∨ p3 = 1 ∨ p3 = 2 ∨ p3 = 3 := by omega
  have h123 : checkM0M1P0123Fast m0 m1 p0 p1 p2 p3 = true := by
    unfold checkM0M1P0123Fast; dsimp only
    rw [if_neg hmp0, if_neg hv0, if_neg hmp1, if_neg hv1, if_neg hmp2, if_neg hv2, if_neg (by omega)]
    exact hp3_t
  rcases hp3c with rfl | rfl | rfl | rfl
  · rw [h0] at h123; exact nomatch h123
  · rw [h1] at h123; exact nomatch h123
  · rw [h2] at h123; exact nomatch h123
  · rw [h3] at h123; exact nomatch h123

private def checkM0M1P01234Fast (m0 m1 p0 p1 p2 p3 p4 : Nat) : Bool :=
  let t0 := 3 - pop5 m0; let t1 := 3 - pop5 m1; let ttMin := t0 + t1; let c2B := c2 t0 + c2 t1
  let forb := or10 (mF 28) (or10 (mF m0) (mF m1))
  let fd0 := fD forb 0; let fd1 := fD forb 1; let fd2 := fD forb 2
  let fd3 := fD forb 3; let fd4 := fD forb 4
  let td0 := b2n (bit m1 0); let td1 := b2n (bit m0 1)
  let td2 := 1 + b2n (bit m0 2) + b2n (bit m1 2)
  let td3 := 1 + b2n (bit m0 3) + b2n (bit m1 3)
  let td4 := 1 + b2n (bit m0 4) + b2n (bit m1 4)
  let bu0 := 1 + b2n (bit m1 0) * 2
  let bu1 := 2 + b2n (bit m0 1)
  let bu2 := 4 + b2n (bit m0 2) + b2n (bit m1 2) * 2
  let bu3 := 4 + b2n (bit m0 3) + b2n (bit m1 3) * 2
  let bu4 := 4 + b2n (bit m0 4) + b2n (bit m1 4) * 2
  let bp0 := pop3 bu0; let bp1 := pop3 bu1; let bp2 := pop3 bu2; let bp3 := pop3 bu3; let bp4 := pop3 bu4
  let buPopSum := bp0 + bp1 + bp2 + bp3 + bp4
  let minExT := if pop5 (and5 m0 28) == 0 && pop5 (and5 m1 28) == 0 then 1
                else if pop5 (and5 m0 28) == 0 || pop5 (and5 m1 28) == 0 then 1 else 0
  let mp0 := mpr td0 0 fd0 1; let mp1 := mpr td1 0 fd1 1
  let mp2 := mpr td2 1 fd2 0; let mp3 := mpr td3 1 fd3 0; let mp4 := mpr td4 1 fd4 0
  if mp0 < p0 then false else
    if !vrW td0 0 bp0 fd0 1 p0 then false else
    if mp1 < p1 then false else
      if !vrW td1 0 bp1 fd1 1 p1 then false else
      if mp2 < p2 then false else
        if !vrW td2 1 bp2 fd2 0 p2 then false else
        if mp3 < p3 then false else
          if !vrW td3 1 bp3 fd3 0 p3 then false else
          if mp4 < p4 then false else
            if !vrW td4 1 bp4 fd4 0 p4 then false else
            let P := p0 + p1 + p2 + p3 + p4
            if 16 < P then false else
            let rMin := minR3 c2B P
            if 13 < 3 + minExT + rMin then false else
            let maxSpAll := min 72 (126 - 6 * (3 + minExT + rMin))
            let s0 := decide (0 < p0); let s1 := decide (0 < p1); let s2 := decide (0 < p2)
            let s3 := decide (0 < p3); let s4 := decide (0 < p4)
            let cntS := b2n s0 + b2n s1 + b2n s2 + b2n s3 + b2n s4
            let freeInS :=
              b2n (s0 && s1 && !bit forb 0) + b2n (s0 && s2 && !bit forb 1) +
              b2n (s0 && s3 && !bit forb 2) + b2n (s0 && s4 && !bit forb 3) +
              b2n (s1 && s2 && !bit forb 4) + b2n (s1 && s3 && !bit forb 5) +
              b2n (s1 && s4 && !bit forb 6)
            let eRYW_lo :=
              (if s0 then 5 - fd0 else 0) + (if s1 then 5 - fd1 else 0) +
              (if s2 then 5 - fd2 else 0) + (if s3 then 5 - fd3 else 0) + (if s4 then 5 - fd4 else 0)
            let sumRNw := max (10 * cntS - 2 * freeInS) (5 * cntS + eRYW_lo)
            let pdA_lo := sumRNw + 2 + 2 * P
            let ruA_lo := sumRNw + buPopSum + P
            if maxSpAll < 14 + pdA_lo || 100 < 39 + ttMin + ruA_lo || 12 + P < eRYW_lo + 2 * ttMin then false else
            let r0m := if s0 then 5 else 0; let r1m := if s1 then 5 else 0
            let r2m := if s2 then 5 else 0; let r3m := if s3 then 5 else 0; let r4m := if s4 then 5 else 0
            let mtSum :=
              min (4 - p0) ((11 - r0m - bp0 - td0 - p0) / 2) +
              min (4 - p1) ((11 - r1m - bp1 - td1 - p1) / 2) +
              min (4 - p2) ((10 - r2m - bp2 - td2 - p2) / 2) +
              min (4 - p3) ((10 - r3m - bp3 - td3 - p3) / 2) +
              min (4 - p4) ((10 - r4m - bp4 - td4 - p4) / 2)
            if (24 - P + mtSum) / 3 < rMin then false else
            let cap0 := min (if s0 then 8 else 9) (11 - 2 * td0)
            let cap1 := min (if s1 then 8 else 9) (11 - 2 * td1)
            let ma0 := cap0 - r0m; let ma1 := cap1 - r1m
            let uHi0 := min 7 ((11 - r0m + ma0) / 2); let uHi1 := min 7 ((11 - r1m + ma1) / 2)
            aR 0 3 fun bm =>
              let mf0 := if !bit bm 0 then 4 else p0; let mf1 := if !bit bm 1 then 4 else p1
              if uHi0 < bp0 + mf0 || uHi1 < bp1 + mf1 then false else
              let na0b := max (1 + p0) (2 * (bp0 + mf0) + r0m - 11)
              let na1b := max (1 + p1) (2 * (bp1 + mf1) + r1m - 11)
              let covBm := (if bit bm 0 then 6 else t0) + (if bit bm 1 then 6 else t1)
              let spBm := 14 + pdA_lo + (na0b - (1 + p0)) + (na1b - (1 + p1))
              if ma0 < na0b || ma1 < na1b || 12 + P < eRYW_lo + ttMin + covBm || maxSpAll < spBm then false else
              ceF m0 m1 forb td0 td1 td2 td3 td4 bu0 bu1 bu2 bu3 bu4 buPopSum
                p0 p1 p2 p3 p4 P bm na0b na1b t0 t1 ttMin covBm c2B rMin maxSpAll

private def checkM0M1P01234BmFast (m0 m1 p0 p1 p2 p3 p4 bm : Nat) : Bool :=
  let t0 := 3 - pop5 m0; let t1 := 3 - pop5 m1; let ttMin := t0 + t1; let c2B := c2 t0 + c2 t1
  let forb := or10 (mF 28) (or10 (mF m0) (mF m1))
  let fd0 := fD forb 0; let fd1 := fD forb 1; let fd2 := fD forb 2
  let fd3 := fD forb 3; let fd4 := fD forb 4
  let td0 := b2n (bit m1 0); let td1 := b2n (bit m0 1)
  let td2 := 1 + b2n (bit m0 2) + b2n (bit m1 2)
  let td3 := 1 + b2n (bit m0 3) + b2n (bit m1 3)
  let td4 := 1 + b2n (bit m0 4) + b2n (bit m1 4)
  let bu0 := 1 + b2n (bit m1 0) * 2
  let bu1 := 2 + b2n (bit m0 1)
  let bu2 := 4 + b2n (bit m0 2) + b2n (bit m1 2) * 2
  let bu3 := 4 + b2n (bit m0 3) + b2n (bit m1 3) * 2
  let bu4 := 4 + b2n (bit m0 4) + b2n (bit m1 4) * 2
  let bp0 := pop3 bu0; let bp1 := pop3 bu1; let bp2 := pop3 bu2; let bp3 := pop3 bu3; let bp4 := pop3 bu4
  let buPopSum := bp0 + bp1 + bp2 + bp3 + bp4
  let minExT := if pop5 (and5 m0 28) == 0 && pop5 (and5 m1 28) == 0 then 1
                else if pop5 (and5 m0 28) == 0 || pop5 (and5 m1 28) == 0 then 1 else 0
  let mp0 := mpr td0 0 fd0 1; let mp1 := mpr td1 0 fd1 1
  let mp2 := mpr td2 1 fd2 0; let mp3 := mpr td3 1 fd3 0; let mp4 := mpr td4 1 fd4 0
  if mp0 < p0 then false else
    if !vrW td0 0 bp0 fd0 1 p0 then false else
    if mp1 < p1 then false else
      if !vrW td1 0 bp1 fd1 1 p1 then false else
      if mp2 < p2 then false else
        if !vrW td2 1 bp2 fd2 0 p2 then false else
        if mp3 < p3 then false else
          if !vrW td3 1 bp3 fd3 0 p3 then false else
          if mp4 < p4 then false else
            if !vrW td4 1 bp4 fd4 0 p4 then false else
            let P := p0 + p1 + p2 + p3 + p4
            if 16 < P then false else
            let rMin := minR3 c2B P
            if 13 < 3 + minExT + rMin then false else
            let maxSpAll := min 72 (126 - 6 * (3 + minExT + rMin))
            let s0 := decide (0 < p0); let s1 := decide (0 < p1); let s2 := decide (0 < p2)
            let s3 := decide (0 < p3); let s4 := decide (0 < p4)
            let cntS := b2n s0 + b2n s1 + b2n s2 + b2n s3 + b2n s4
            let freeInS :=
              b2n (s0 && s1 && !bit forb 0) + b2n (s0 && s2 && !bit forb 1) +
              b2n (s0 && s3 && !bit forb 2) + b2n (s0 && s4 && !bit forb 3) +
              b2n (s1 && s2 && !bit forb 4) + b2n (s1 && s3 && !bit forb 5) +
              b2n (s1 && s4 && !bit forb 6)
            let eRYW_lo :=
              (if s0 then 5 - fd0 else 0) + (if s1 then 5 - fd1 else 0) +
              (if s2 then 5 - fd2 else 0) + (if s3 then 5 - fd3 else 0) + (if s4 then 5 - fd4 else 0)
            let sumRNw := max (10 * cntS - 2 * freeInS) (5 * cntS + eRYW_lo)
            let pdA_lo := sumRNw + 2 + 2 * P
            let ruA_lo := sumRNw + buPopSum + P
            if maxSpAll < 14 + pdA_lo || 100 < 39 + ttMin + ruA_lo || 12 + P < eRYW_lo + 2 * ttMin then false else
            let r0m := if s0 then 5 else 0; let r1m := if s1 then 5 else 0
            let r2m := if s2 then 5 else 0; let r3m := if s3 then 5 else 0; let r4m := if s4 then 5 else 0
            let mtSum :=
              min (4 - p0) ((11 - r0m - bp0 - td0 - p0) / 2) +
              min (4 - p1) ((11 - r1m - bp1 - td1 - p1) / 2) +
              min (4 - p2) ((10 - r2m - bp2 - td2 - p2) / 2) +
              min (4 - p3) ((10 - r3m - bp3 - td3 - p3) / 2) +
              min (4 - p4) ((10 - r4m - bp4 - td4 - p4) / 2)
            if (24 - P + mtSum) / 3 < rMin then false else
            let cap0 := min (if s0 then 8 else 9) (11 - 2 * td0)
            let cap1 := min (if s1 then 8 else 9) (11 - 2 * td1)
            let ma0 := cap0 - r0m; let ma1 := cap1 - r1m
            let uHi0 := min 7 ((11 - r0m + ma0) / 2); let uHi1 := min 7 ((11 - r1m + ma1) / 2)
            let mf0 := if !bit bm 0 then 4 else p0; let mf1 := if !bit bm 1 then 4 else p1
            if uHi0 < bp0 + mf0 || uHi1 < bp1 + mf1 then false else
            let na0b := max (1 + p0) (2 * (bp0 + mf0) + r0m - 11)
            let na1b := max (1 + p1) (2 * (bp1 + mf1) + r1m - 11)
            let covBm := (if bit bm 0 then 6 else t0) + (if bit bm 1 then 6 else t1)
            let spBm := 14 + pdA_lo + (na0b - (1 + p0)) + (na1b - (1 + p1))
            if ma0 < na0b || ma1 < na1b || 12 + P < eRYW_lo + ttMin + covBm || maxSpAll < spBm then false else
            ceF m0 m1 forb td0 td1 td2 td3 td4 bu0 bu1 bu2 bu3 bu4 buPopSum
              p0 p1 p2 p3 p4 P bm na0b na1b t0 t1 ttMin covBm c2B rMin maxSpAll

private lemma checkM0M1P01234BmFast_imp_4 {m0 m1 p0 p1 p2 p3 p4 : Nat}
    (h0 : checkM0M1P01234BmFast m0 m1 p0 p1 p2 p3 p4 0 = false)
    (h1 : checkM0M1P01234BmFast m0 m1 p0 p1 p2 p3 p4 1 = false)
    (h2 : checkM0M1P01234BmFast m0 m1 p0 p1 p2 p3 p4 2 = false)
    (h3 : checkM0M1P01234BmFast m0 m1 p0 p1 p2 p3 p4 3 = false) :
    checkM0M1P01234Fast m0 m1 p0 p1 p2 p3 p4 = false := by
  by_contra ht
  have ht' : checkM0M1P01234Fast m0 m1 p0 p1 p2 p3 p4 = true := Bool.eq_true_of_not_eq_false ht
  unfold checkM0M1P01234Fast at ht'; dsimp only at ht'
  obtain ⟨c1, ht'⟩ := if_false_eq_true ht'; obtain ⟨c2', ht'⟩ := if_false_eq_true ht'
  obtain ⟨c3, ht'⟩ := if_false_eq_true ht'; obtain ⟨c4, ht'⟩ := if_false_eq_true ht'
  obtain ⟨c5, ht'⟩ := if_false_eq_true ht'; obtain ⟨c6, ht'⟩ := if_false_eq_true ht'
  obtain ⟨c7, ht'⟩ := if_false_eq_true ht'; obtain ⟨c8, ht'⟩ := if_false_eq_true ht'
  obtain ⟨c9, ht'⟩ := if_false_eq_true ht'; obtain ⟨c10, ht'⟩ := if_false_eq_true ht'
  obtain ⟨c11, ht'⟩ := if_false_eq_true ht'; obtain ⟨c12, ht'⟩ := if_false_eq_true ht'
  obtain ⟨c13, ht'⟩ := if_false_eq_true ht'; obtain ⟨c14, ht'⟩ := if_false_eq_true ht'
  obtain ⟨bm, _, hbm_le, hbm_t⟩ := aR_exists ht'
  have hb : checkM0M1P01234BmFast m0 m1 p0 p1 p2 p3 p4 bm = true := by
    unfold checkM0M1P01234BmFast; dsimp only
    rw [if_neg c1, if_neg c2', if_neg c3, if_neg c4, if_neg c5, if_neg c6, if_neg c7, if_neg c8, if_neg c9, if_neg c10, if_neg c11, if_neg c12, if_neg c13, if_neg c14]
    exact hbm_t
  have hbmc : bm = 0 ∨ bm = 1 ∨ bm = 2 ∨ bm = 3 := by omega
  rcases hbmc with rfl | rfl | rfl | rfl
  · rw [h0] at hb; exact nomatch hb
  · rw [h1] at hb; exact nomatch hb
  · rw [h2] at hb; exact nomatch hb
  · rw [h3] at hb; exact nomatch hb

private lemma checkM0M1P01234Fast_imp_3 {m0 m1 p0 p1 p2 p3 : Nat}
    (h0 : checkM0M1P01234Fast m0 m1 p0 p1 p2 p3 0 = false)
    (h1 : checkM0M1P01234Fast m0 m1 p0 p1 p2 p3 1 = false)
    (h2 : checkM0M1P01234Fast m0 m1 p0 p1 p2 p3 2 = false)
    (h3 : checkM0M1P01234Fast m0 m1 p0 p1 p2 p3 3 = false) :
    checkM0M1P0123Fast m0 m1 p0 p1 p2 p3 = false := by
  by_contra ht
  have ht' : checkM0M1P0123Fast m0 m1 p0 p1 p2 p3 = true := Bool.eq_true_of_not_eq_false ht
  unfold checkM0M1P0123Fast at ht'; dsimp only at ht'
  obtain ⟨c1, ht'⟩ := if_false_eq_true ht'; obtain ⟨c2', ht'⟩ := if_false_eq_true ht'
  obtain ⟨c3, ht'⟩ := if_false_eq_true ht'; obtain ⟨c4, ht'⟩ := if_false_eq_true ht'
  obtain ⟨c5, ht'⟩ := if_false_eq_true ht'; obtain ⟨c6, ht'⟩ := if_false_eq_true ht'
  obtain ⟨c7, ht'⟩ := if_false_eq_true ht'; obtain ⟨c8, ht'⟩ := if_false_eq_true ht'
  obtain ⟨p4, _, hp4_le, hp4_t⟩ := aR_exists ht'
  have hmp4_le : mpr (1 + b2n (bit m0 4) + b2n (bit m1 4)) 1
      (fD (or10 (mF 28) (or10 (mF m0) (mF m1))) 4) 0 ≤ 3 := by
    unfold mpr; dsimp only; split_ifs <;> omega
  have hp4c : p4 = 0 ∨ p4 = 1 ∨ p4 = 2 ∨ p4 = 3 := by omega
  have h1234 : checkM0M1P01234Fast m0 m1 p0 p1 p2 p3 p4 = true := by
    unfold checkM0M1P01234Fast; dsimp only
    rw [if_neg c1, if_neg c2', if_neg c3, if_neg c4, if_neg c5, if_neg c6, if_neg c7, if_neg c8, if_neg (by omega)]
    exact hp4_t
  rcases hp4c with rfl | rfl | rfl | rfl
  · rw [h0] at h1234; exact nomatch h1234
  · rw [h1] at h1234; exact nomatch h1234
  · rw [h2] at h1234; exact nomatch h1234
  · rw [h3] at h1234; exact nomatch h1234


end B14H3Help

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1
open B14Decide
def H1 : Prop := ∀ m1 p0 p1, (m1 = 1 ∨ m1 = 4 ∨ m1 = 8) → p0 ≤ 2 → p1 ≤ 2 → cm01 4 m1 p0 p1 = false
def H2 : Prop := ∀ m1 p0 p1, (m1 = 5 ∧ p0 = 0) → p0 ≤ 2 → p1 ≤ 2 → cm01 4 m1 p0 p1 = false
def H3 : Prop := ∀ m1 p0 p1, (m1 = 5 ∧ (p0 = 1 ∨ p0 = 2)) → p0 ≤ 2 → p1 ≤ 2 → cm01 4 m1 p0 p1 = false
def H4 : Prop := ∀ m1 p0 p1, (m1 = 9) → p0 ≤ 2 → p1 ≤ 2 → cm01 4 m1 p0 p1 = false
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 m1 p0 p1 hm1 hp0 hp1
  rcases hm1 with rfl | rfl | rfl | rfl | rfl
  · exact h1 1 p0 p1 (Or.inl rfl) hp0 hp1
  · exact h1 4 p0 p1 (Or.inr (Or.inl rfl)) hp0 hp1
  · by_cases hp00 : p0 = 0
    · exact h2 5 p0 p1 ⟨rfl, hp00⟩ hp0 hp1
    · exact h3 5 p0 p1 ⟨rfl, by omega⟩ hp0 hp1
  · exact h1 8 p0 p1 (Or.inr (Or.inr rfl)) hp0 hp1
  · exact h4 9 p0 p1 rfl hp0 hp1
end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1
