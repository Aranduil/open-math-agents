import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
open private cm01 cny2 ceF ceF2 clF aR anyUp anyF bit b2n pop5 pop3 pop3F c2 or10 mF fD and5 mpr vrW vW minR3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.subL1 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1

namespace E19H4H2_L_1_1_1
open B13Decide

private abbrev CeFn := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
  Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool

private def ceF6 (b0 b1 b2 b3 b4 b5 : Bool) (m0 m1 forb td0 td1 td2 td3 td4 bu0 bu1 bu2 bu3 bu4 buPopSum
    p0 p1 p2 p3 p4 P bm na0b na1b tMin0 tMin1 ttMin covBm c2B rMin maxSpAll : Nat) : Bool :=
  let s0 := decide (0 < p0); let s1 := decide (0 < p1); let s2 := decide (0 < p2); let s3 := decide (0 < p3); let s4 := decide (0 < p4)
  let bp0 := pop3F bu0; let bp1 := pop3F bu1; let bp2 := pop3F bu2; let bp3 := pop3F bu3; let bp4 := pop3F bu4
  let extraBm := (na0b - (1 + p0)) + (na1b - (1 + p1))
  let f0 := bit forb 0; let f1 := bit forb 1; let f2 := bit forb 2; let f3 := bit forb 3; let f4 := bit forb 4; let f5 := bit forb 5; let f6 := bit forb 6; let f8 := bit forb 8; let f9 := bit forb 9
  anyF f6 fun b6 => anyF f8 fun b8 => anyF f9 fun b9 =>
    let e0 := b2n b0 + b2n b1 + b2n b2 + b2n b3
    let e1 := b2n b0 + b2n b4 + b2n b5 + b2n b6
    let e2 := b2n b1 + b2n b4 + b2n b8
    let e3 := b2n b2 + b2n b5 + b2n b9
    let e4 := b2n b3 + b2n b6 + b2n b8 + b2n b9
    let sr := (if s0 then 10 - e0 else e0) + (if s1 then 10 - e1 else e1) + (if s2 then 10 - e2 else e2) + (if s3 then 10 - e3 else e3) + (if s4 then 10 - e4 else e4)
    let eRYW_e := (if s0 then 5 - e0 else 0) + (if s1 then 5 - e1 else 0) + (if s2 then 5 - e2 else 0) + (if s3 then 5 - e3 else 0) + (if s4 then 5 - e4 else 0)
    let sp_e := 14 + sr + 2 + 2 * P + extraBm
    let ru_e := 39 + ttMin + sr + buPopSum + P
    if maxSpAll < sp_e || 100 < ru_e || 12 + P < eRYW_e + ttMin + covBm then false else
    aR (if s0 then 5 else e0) (if s0 then 6 else e0) fun r0 =>
      if !vW td0 0 bp0 e0 1 p0 r0 then false else
      aR (if s1 then 5 else e1) (if s1 then 6 else e1) fun r1 =>
        if !vW td1 0 bp1 e1 1 p1 r1 then false else
        aR (if s2 then 5 else e2) (if s2 then 6 else e2) fun r2 =>
          if !vW td2 0 bp2 e2 0 p2 r2 then false else
          aR (if s3 then 5 else e3) (if s3 then 6 else e3) fun r3 =>
            if !vW td3 0 bp3 e3 0 p3 r3 then false else
            aR (if s4 then 5 else e4) (if s4 then 6 else e4) fun r4 =>
              if !vW td4 0 bp4 e4 0 p4 r4 then false else
              clF m0 m1 bm P tMin0 tMin1 ttMin c2B covBm rMin
                td0 td1 td2 td3 td4 bu0 bu1 bu2 bu3 bu4 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 e0 e1 e2 e3 e4
                b0 b1 b2 b3 b4 b5 b6 b8 b9 (!(b0 || f0)) (!(b1 || f1)) (!(b2 || f2)) (!(b3 || f3)) (!(b4 || f4)) (!(b5 || f5)) (!(b6 || f6))

private def ceF5 (b0 b1 b2 b3 b4 : Bool) : CeFn := fun m0 m1 forb td0 td1 td2 td3 td4 bu0 bu1 bu2 bu3 bu4 buPopSum p0 p1 p2 p3 p4 P bm na0b na1b t0 t1 ttMin covBm c2B rMin maxSpAll =>
  anyF (bit forb 5) fun b5 => ceF6 b0 b1 b2 b3 b4 b5 m0 m1 forb td0 td1 td2 td3 td4 bu0 bu1 bu2 bu3 bu4 buPopSum p0 p1 p2 p3 p4 P bm na0b na1b t0 t1 ttMin covBm c2B rMin maxSpAll
private def ceF4 (b0 b1 b2 b3 : Bool) : CeFn := fun m0 m1 forb td0 td1 td2 td3 td4 bu0 bu1 bu2 bu3 bu4 buPopSum p0 p1 p2 p3 p4 P bm na0b na1b t0 t1 ttMin covBm c2B rMin maxSpAll =>
  anyF (bit forb 4) fun b4 => ceF5 b0 b1 b2 b3 b4 m0 m1 forb td0 td1 td2 td3 td4 bu0 bu1 bu2 bu3 bu4 buPopSum p0 p1 p2 p3 p4 P bm na0b na1b t0 t1 ttMin covBm c2B rMin maxSpAll
private def ceF3 (b0 b1 b2 : Bool) : CeFn := fun m0 m1 forb td0 td1 td2 td3 td4 bu0 bu1 bu2 bu3 bu4 buPopSum p0 p1 p2 p3 p4 P bm na0b na1b t0 t1 ttMin covBm c2B rMin maxSpAll =>
  anyF (bit forb 3) fun b3 => ceF4 b0 b1 b2 b3 m0 m1 forb td0 td1 td2 td3 td4 bu0 bu1 bu2 bu3 bu4 buPopSum p0 p1 p2 p3 p4 P bm na0b na1b t0 t1 ttMin covBm c2B rMin maxSpAll
private def ceF2' (b0 b1 : Bool) : CeFn := fun m0 m1 forb td0 td1 td2 td3 td4 bu0 bu1 bu2 bu3 bu4 buPopSum p0 p1 p2 p3 p4 P bm na0b na1b t0 t1 ttMin covBm c2B rMin maxSpAll =>
  anyF (bit forb 2) fun b2 => ceF3 b0 b1 b2 m0 m1 forb td0 td1 td2 td3 td4 bu0 bu1 bu2 bu3 bu4 buPopSum p0 p1 p2 p3 p4 P bm na0b na1b t0 t1 ttMin covBm c2B rMin maxSpAll
private def ceF1 (b0 : Bool) : CeFn := fun m0 m1 forb td0 td1 td2 td3 td4 bu0 bu1 bu2 bu3 bu4 buPopSum p0 p1 p2 p3 p4 P bm na0b na1b t0 t1 ttMin covBm c2B rMin maxSpAll =>
  anyF (bit forb 1) fun b1 => ceF2' b0 b1 m0 m1 forb td0 td1 td2 td3 td4 bu0 bu1 bu2 bu3 bu4 buPopSum p0 p1 p2 p3 p4 P bm na0b na1b t0 t1 ttMin covBm c2B rMin maxSpAll
private def ceF0 : CeFn := fun m0 m1 forb td0 td1 td2 td3 td4 bu0 bu1 bu2 bu3 bu4 buPopSum p0 p1 p2 p3 p4 P bm na0b na1b t0 t1 ttMin covBm c2B rMin maxSpAll =>
  anyF (bit forb 0) fun b0 => ceF1 b0 m0 m1 forb td0 td1 td2 td3 td4 bu0 bu1 bu2 bu3 bu4 buPopSum p0 p1 p2 p3 p4 P bm na0b na1b t0 t1 ttMin covBm c2B rMin maxSpAll

private def checkBmFn (fn : CeFn) (m0 m1 p0 p1 p2 p3 p4 bm : Nat) : Bool :=
  let t0 := 3 - pop5 m0; let t1 := 3 - pop5 m1; let ttMin := t0 + t1; let c2B := c2 t0 + c2 t1
  let forb := or10 (mF 12) (or10 (mF m0) (mF m1))
  let fd0 := fD forb 0; let fd1 := fD forb 1; let fd2 := fD forb 2; let fd3 := fD forb 3; let fd4 := fD forb 4
  let td0 := b2n (bit m1 0); let td1 := b2n (bit m0 1)
  let td2 := 1 + b2n (bit m0 2) + b2n (bit m1 2); let td3 := 1 + b2n (bit m0 3) + b2n (bit m1 3)
  let td4 := b2n (bit m0 4) + b2n (bit m1 4)
  let bu0 := 1 + b2n (bit m1 0) * 2; let bu1 := 2 + b2n (bit m0 1)
  let bu2 := 4 + b2n (bit m0 2) + b2n (bit m1 2) * 2; let bu3 := 4 + b2n (bit m0 3) + b2n (bit m1 3) * 2
  let bu4 := b2n (bit m0 4) + b2n (bit m1 4) * 2
  let bp0 := pop3 bu0; let bp1 := pop3 bu1; let bp2 := pop3 bu2; let bp3 := pop3 bu3; let bp4 := pop3 bu4
  let buPopSum := bp0 + bp1 + bp2 + bp3 + bp4
  let minExT := if pop5 (and5 m0 12) == 0 && pop5 (and5 m1 12) == 0 then 1
                else if pop5 (and5 m0 12) == 0 || pop5 (and5 m1 12) == 0 then 1 else 0
  let mp0 := mpr td0 0 fd0 1; let mp1 := mpr td1 0 fd1 1
  let mp2 := mpr td2 0 fd2 0; let mp3 := mpr td3 0 fd3 0; let mp4 := mpr td4 0 fd4 0
  if mp0 < p0 then false else if !vrW td0 0 bp0 fd0 1 p0 then false else
  if mp1 < p1 then false else if !vrW td1 0 bp1 fd1 1 p1 then false else
  if mp2 < p2 then false else if !vrW td2 0 bp2 fd2 0 p2 then false else
  if mp3 < p3 then false else if !vrW td3 0 bp3 fd3 0 p3 then false else
  if mp4 < p4 then false else if !vrW td4 0 bp4 fd4 0 p4 then false else
  let P := p0 + p1 + p2 + p3 + p4
  if 16 < P then false else
  let rMin := minR3 c2B P
  if 13 < 3 + minExT + rMin then false else
  let maxSpAll := min 72 (126 - 6 * (3 + minExT + rMin))
  let s0 := decide (0 < p0); let s1 := decide (0 < p1); let s2 := decide (0 < p2); let s3 := decide (0 < p3); let s4 := decide (0 < p4)
  let cntS := b2n s0 + b2n s1 + b2n s2 + b2n s3 + b2n s4
  let freeInS := b2n (s0&&s1&&!bit forb 0)+b2n (s0&&s2&&!bit forb 1)+b2n (s0&&s3&&!bit forb 2)+b2n (s0&&s4&&!bit forb 3)+b2n (s1&&s2&&!bit forb 4)+b2n (s1&&s3&&!bit forb 5)+b2n (s1&&s4&&!bit forb 6)+b2n (s2&&s4&&!bit forb 8)+b2n (s3&&s4&&!bit forb 9)
  let eRYW_lo := (if s0 then 5-fd0 else 0)+(if s1 then 5-fd1 else 0)+(if s2 then 5-fd2 else 0)+(if s3 then 5-fd3 else 0)+(if s4 then 5-fd4 else 0)
  let sumRNw := max (10*cntS - 2*freeInS) (5*cntS + eRYW_lo)
  let pdA_lo := sumRNw + 2 + 2*P; let ruA_lo := sumRNw + buPopSum + P
  if maxSpAll < 14 + pdA_lo || 100 < 39 + ttMin + ruA_lo || 12 + P < eRYW_lo + 2*ttMin then false else
  let r0m := if s0 then 5 else 0; let r1m := if s1 then 5 else 0; let r2m := if s2 then 5 else 0; let r3m := if s3 then 5 else 0; let r4m := if s4 then 5 else 0
  let mtSum := min (4-p0) ((11-r0m-bp0-td0-p0)/2)+min (4-p1) ((11-r1m-bp1-td1-p1)/2)+min (4-p2) ((11-r2m-bp2-td2-p2)/2)+min (4-p3) ((11-r3m-bp3-td3-p3)/2)+min (4-p4) ((11-r4m-bp4-td4-p4)/2)
  if (24 - P + mtSum) / 3 < rMin then false else
  let cap0 := min (if s0 then 8 else 9) (11 - 2*td0); let cap1 := min (if s1 then 8 else 9) (11 - 2*td1)
  let ma0 := cap0 - r0m; let ma1 := cap1 - r1m
  let uHi0 := min 7 ((11-r0m+ma0)/2); let uHi1 := min 7 ((11-r1m+ma1)/2)
  let mf0 := if !bit bm 0 then 4 else p0; let mf1 := if !bit bm 1 then 4 else p1
  if uHi0 < bp0 + mf0 || uHi1 < bp1 + mf1 then false else
  let na0b := max (1+p0) (2*(bp0+mf0)+r0m-11); let na1b := max (1+p1) (2*(bp1+mf1)+r1m-11)
  let covBm := (if bit bm 0 then 6 else t0) + (if bit bm 1 then 6 else t1)
  let spBm := 14 + pdA_lo + (na0b - (1+p0)) + (na1b - (1+p1))
  if ma0 < na0b || ma1 < na1b || 12 + P < eRYW_lo + ttMin + covBm || maxSpAll < spBm then false else
  fn m0 m1 forb td0 td1 td2 td3 td4 bu0 bu1 bu2 bu3 bu4 buPopSum
    p0 p1 p2 p3 p4 P bm na0b na1b t0 t1 ttMin covBm c2B rMin maxSpAll

private def checkBody (m0 m1 p0 p1 p2 p3 p4 : Nat) : Bool :=
  let t0 := 3 - pop5 m0; let t1 := 3 - pop5 m1; let ttMin := t0 + t1; let c2B := c2 t0 + c2 t1
  let forb := or10 (mF 12) (or10 (mF m0) (mF m1))
  let fd0 := fD forb 0; let fd1 := fD forb 1; let fd2 := fD forb 2; let fd3 := fD forb 3; let fd4 := fD forb 4
  let td0 := b2n (bit m1 0); let td1 := b2n (bit m0 1)
  let td2 := 1 + b2n (bit m0 2) + b2n (bit m1 2); let td3 := 1 + b2n (bit m0 3) + b2n (bit m1 3)
  let td4 := b2n (bit m0 4) + b2n (bit m1 4)
  let bu0 := 1 + b2n (bit m1 0) * 2; let bu1 := 2 + b2n (bit m0 1)
  let bu2 := 4 + b2n (bit m0 2) + b2n (bit m1 2) * 2; let bu3 := 4 + b2n (bit m0 3) + b2n (bit m1 3) * 2
  let bu4 := b2n (bit m0 4) + b2n (bit m1 4) * 2
  let bp0 := pop3 bu0; let bp1 := pop3 bu1; let bp2 := pop3 bu2; let bp3 := pop3 bu3; let bp4 := pop3 bu4
  let buPopSum := bp0 + bp1 + bp2 + bp3 + bp4
  let minExT := if pop5 (and5 m0 12) == 0 && pop5 (and5 m1 12) == 0 then 1
                else if pop5 (and5 m0 12) == 0 || pop5 (and5 m1 12) == 0 then 1 else 0
  let mp0 := mpr td0 0 fd0 1; let mp1 := mpr td1 0 fd1 1
  let mp2 := mpr td2 0 fd2 0; let mp3 := mpr td3 0 fd3 0; let mp4 := mpr td4 0 fd4 0
  if mp0 < p0 then false else if !vrW td0 0 bp0 fd0 1 p0 then false else
  if mp1 < p1 then false else if !vrW td1 0 bp1 fd1 1 p1 then false else
  if mp2 < p2 then false else if !vrW td2 0 bp2 fd2 0 p2 then false else
  if mp3 < p3 then false else if !vrW td3 0 bp3 fd3 0 p3 then false else
  if mp4 < p4 then false else if !vrW td4 0 bp4 fd4 0 p4 then false else
  let P := p0 + p1 + p2 + p3 + p4
  if 16 < P then false else
  let rMin := minR3 c2B P
  if 13 < 3 + minExT + rMin then false else
  let maxSpAll := min 72 (126 - 6 * (3 + minExT + rMin))
  let s0 := decide (0 < p0); let s1 := decide (0 < p1); let s2 := decide (0 < p2); let s3 := decide (0 < p3); let s4 := decide (0 < p4)
  let cntS := b2n s0 + b2n s1 + b2n s2 + b2n s3 + b2n s4
  let freeInS := b2n (s0&&s1&&!bit forb 0)+b2n (s0&&s2&&!bit forb 1)+b2n (s0&&s3&&!bit forb 2)+b2n (s0&&s4&&!bit forb 3)+b2n (s1&&s2&&!bit forb 4)+b2n (s1&&s3&&!bit forb 5)+b2n (s1&&s4&&!bit forb 6)+b2n (s2&&s4&&!bit forb 8)+b2n (s3&&s4&&!bit forb 9)
  let eRYW_lo := (if s0 then 5-fd0 else 0)+(if s1 then 5-fd1 else 0)+(if s2 then 5-fd2 else 0)+(if s3 then 5-fd3 else 0)+(if s4 then 5-fd4 else 0)
  let sumRNw := max (10*cntS - 2*freeInS) (5*cntS + eRYW_lo)
  let pdA_lo := sumRNw + 2 + 2*P; let ruA_lo := sumRNw + buPopSum + P
  if maxSpAll < 14 + pdA_lo || 100 < 39 + ttMin + ruA_lo || 12 + P < eRYW_lo + 2*ttMin then false else
  let r0m := if s0 then 5 else 0; let r1m := if s1 then 5 else 0; let r2m := if s2 then 5 else 0; let r3m := if s3 then 5 else 0; let r4m := if s4 then 5 else 0
  let mtSum := min (4-p0) ((11-r0m-bp0-td0-p0)/2)+min (4-p1) ((11-r1m-bp1-td1-p1)/2)+min (4-p2) ((11-r2m-bp2-td2-p2)/2)+min (4-p3) ((11-r3m-bp3-td3-p3)/2)+min (4-p4) ((11-r4m-bp4-td4-p4)/2)
  if (24 - P + mtSum) / 3 < rMin then false else
  let cap0 := min (if s0 then 8 else 9) (11 - 2*td0); let cap1 := min (if s1 then 8 else 9) (11 - 2*td1)
  let ma0 := cap0 - r0m; let ma1 := cap1 - r1m
  let uHi0 := min 7 ((11-r0m+ma0)/2); let uHi1 := min 7 ((11-r1m+ma1)/2)
  aR 0 3 fun bm =>
    let mf0 := if !bit bm 0 then 4 else p0; let mf1 := if !bit bm 1 then 4 else p1
    if uHi0 < bp0 + mf0 || uHi1 < bp1 + mf1 then false else
    let na0b := max (1+p0) (2*(bp0+mf0)+r0m-11); let na1b := max (1+p1) (2*(bp1+mf1)+r1m-11)
    let covBm := (if bit bm 0 then 6 else t0) + (if bit bm 1 then 6 else t1)
    let spBm := 14 + pdA_lo + (na0b - (1+p0)) + (na1b - (1+p1))
    if ma0 < na0b || ma1 < na1b || 12 + P < eRYW_lo + ttMin + covBm || maxSpAll < spBm then false else
    ceF m0 m1 forb td0 td1 td2 td3 td4 bu0 bu1 bu2 bu3 bu4 buPopSum
      p0 p1 p2 p3 p4 P bm na0b na1b t0 t1 ttMin covBm c2B rMin maxSpAll

private def checkP012 (m0 m1 p0 p1 p2 : Nat) : Bool :=
  aR 0 3 fun p3 => aR 0 3 fun p4 => checkBody m0 m1 p0 p1 p2 p3 p4
private def checkP0123 (m0 m1 p0 p1 p2 p3 : Nat) : Bool :=
  aR 0 3 fun p4 => checkBody m0 m1 p0 p1 p2 p3 p4

private theorem anyUp_exists {n lo : Nat} {f : Nat → Bool} (h : anyUp n lo f = true) :
    ∃ x, lo ≤ x ∧ x < lo + n ∧ f x = true := by
  induction n generalizing lo with
  | zero => simp [anyUp] at h
  | succ k ih =>
    simp only [anyUp, Bool.or_eq_true] at h
    rcases h with hlo | hrest
    · exact ⟨lo, Nat.le_refl _, by omega, hlo⟩
    · obtain ⟨x, hx1, hx2, hfx⟩ := ih hrest
      exact ⟨x, by omega, by omega, hfx⟩

private theorem aR_exists {lo hi : Nat} {f : Nat → Bool} (h : aR lo hi f = true) :
    ∃ x, lo ≤ x ∧ x ≤ hi ∧ f x = true := by
  unfold aR at h
  split at h
  · exact absurd h Bool.false_ne_true
  · obtain ⟨x, hx1, hx2, hfx⟩ := anyUp_exists h
    exact ⟨x, hx1, by omega, hfx⟩

private theorem if_false_eq_true {c : Prop} [Decidable c] {b : Bool}
    (h : (if c then false else b) = true) : ¬c ∧ b = true := by
  split at h
  · exact absurd h Bool.false_ne_true
  · exact ⟨‹¬c›, h⟩

private theorem mpr_le_3 (tdw fd : Nat) : mpr tdw 0 fd 0 ≤ 3 := by
  unfold mpr; dsimp only; split <;> omega

private theorem checkBmFn_or {f1 f2 : CeFn} {m0 m1 p0 p1 p2 p3 p4 bm : Nat}
    (h1 : checkBmFn f1 m0 m1 p0 p1 p2 p3 p4 bm = false)
    (h2 : checkBmFn f2 m0 m1 p0 p1 p2 p3 p4 bm = false) :
    checkBmFn (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 =>
      f1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 ||
      f2 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30)
      m0 m1 p0 p1 p2 p3 p4 bm = false := by
  cases ht' : checkBmFn (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 =>
      f1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 ||
      f2 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30)
      m0 m1 p0 p1 p2 p3 p4 bm with
  | false => rfl
  | true =>
    exfalso
    unfold checkBmFn at h1 h2 ht'; dsimp only at h1 h2 ht'
    obtain ⟨c1, ht'⟩ := if_false_eq_true ht'; obtain ⟨c2', ht'⟩ := if_false_eq_true ht'
    obtain ⟨c3, ht'⟩ := if_false_eq_true ht'; obtain ⟨c4, ht'⟩ := if_false_eq_true ht'
    obtain ⟨c5, ht'⟩ := if_false_eq_true ht'; obtain ⟨c6, ht'⟩ := if_false_eq_true ht'
    obtain ⟨c7, ht'⟩ := if_false_eq_true ht'; obtain ⟨c8, ht'⟩ := if_false_eq_true ht'
    obtain ⟨c9, ht'⟩ := if_false_eq_true ht'; obtain ⟨c10, ht'⟩ := if_false_eq_true ht'
    obtain ⟨c11, ht'⟩ := if_false_eq_true ht'; obtain ⟨c12, ht'⟩ := if_false_eq_true ht'
    obtain ⟨c13, ht'⟩ := if_false_eq_true ht'; obtain ⟨c14, ht'⟩ := if_false_eq_true ht'
    obtain ⟨c15, ht'⟩ := if_false_eq_true ht'; obtain ⟨c16, ht'⟩ := if_false_eq_true ht'
    rw [if_neg c1, if_neg c2', if_neg c3, if_neg c4, if_neg c5, if_neg c6, if_neg c7, if_neg c8, if_neg c9, if_neg c10, if_neg c11, if_neg c12, if_neg c13, if_neg c14, if_neg c15, if_neg c16] at h1 h2
    rw [h1, h2] at ht'; exact Bool.false_ne_true ht'

private theorem checkBmFn_anyF {k : Nat} {g : Bool → CeFn} {m0 m1 p0 p1 p2 p3 p4 bm : Nat}
    (hf : checkBmFn (g false) m0 m1 p0 p1 p2 p3 p4 bm = false)
    (ht : bit (or10 (mF 12) (or10 (mF m0) (mF m1))) k = false → checkBmFn (g true) m0 m1 p0 p1 p2 p3 p4 bm = false) :
    checkBmFn (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 =>
      anyF (bit a3 k) fun b => g b a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30)
      m0 m1 p0 p1 p2 p3 p4 bm = false := by
  cases hbit : bit (or10 (mF 12) (or10 (mF m0) (mF m1))) k with
  | true =>
    cases ht' : checkBmFn (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 =>
        anyF (bit a3 k) fun b => g b a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30)
        m0 m1 p0 p1 p2 p3 p4 bm with
    | false => rfl
    | true =>
      exfalso
      unfold checkBmFn at hf ht'; dsimp only at hf ht'
      obtain ⟨c1, ht'⟩ := if_false_eq_true ht'; obtain ⟨c2', ht'⟩ := if_false_eq_true ht'
      obtain ⟨c3, ht'⟩ := if_false_eq_true ht'; obtain ⟨c4, ht'⟩ := if_false_eq_true ht'
      obtain ⟨c5, ht'⟩ := if_false_eq_true ht'; obtain ⟨c6, ht'⟩ := if_false_eq_true ht'
      obtain ⟨c7, ht'⟩ := if_false_eq_true ht'; obtain ⟨c8, ht'⟩ := if_false_eq_true ht'
      obtain ⟨c9, ht'⟩ := if_false_eq_true ht'; obtain ⟨c10, ht'⟩ := if_false_eq_true ht'
      obtain ⟨c11, ht'⟩ := if_false_eq_true ht'; obtain ⟨c12, ht'⟩ := if_false_eq_true ht'
      obtain ⟨c13, ht'⟩ := if_false_eq_true ht'; obtain ⟨c14, ht'⟩ := if_false_eq_true ht'
      obtain ⟨c15, ht'⟩ := if_false_eq_true ht'; obtain ⟨c16, ht'⟩ := if_false_eq_true ht'
      rw [if_neg c1, if_neg c2', if_neg c3, if_neg c4, if_neg c5, if_neg c6, if_neg c7, if_neg c8, if_neg c9, if_neg c10, if_neg c11, if_neg c12, if_neg c13, if_neg c14, if_neg c15, if_neg c16] at hf
      simp only [hbit, anyF] at ht'
      exact Bool.false_ne_true (hf.symm.trans ht')
  | false =>
    cases ht' : checkBmFn (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 =>
        anyF (bit a3 k) fun b => g b a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30)
        m0 m1 p0 p1 p2 p3 p4 bm with
    | false => rfl
    | true =>
      exfalso
      have h2 := ht hbit
      unfold checkBmFn at hf h2 ht'; dsimp only at hf h2 ht'
      obtain ⟨c1, ht'⟩ := if_false_eq_true ht'; obtain ⟨c2', ht'⟩ := if_false_eq_true ht'
      obtain ⟨c3, ht'⟩ := if_false_eq_true ht'; obtain ⟨c4, ht'⟩ := if_false_eq_true ht'
      obtain ⟨c5, ht'⟩ := if_false_eq_true ht'; obtain ⟨c6, ht'⟩ := if_false_eq_true ht'
      obtain ⟨c7, ht'⟩ := if_false_eq_true ht'; obtain ⟨c8, ht'⟩ := if_false_eq_true ht'
      obtain ⟨c9, ht'⟩ := if_false_eq_true ht'; obtain ⟨c10, ht'⟩ := if_false_eq_true ht'
      obtain ⟨c11, ht'⟩ := if_false_eq_true ht'; obtain ⟨c12, ht'⟩ := if_false_eq_true ht'
      obtain ⟨c13, ht'⟩ := if_false_eq_true ht'; obtain ⟨c14, ht'⟩ := if_false_eq_true ht'
      obtain ⟨c15, ht'⟩ := if_false_eq_true ht'; obtain ⟨c16, ht'⟩ := if_false_eq_true ht'
      rw [if_neg c1, if_neg c2', if_neg c3, if_neg c4, if_neg c5, if_neg c6, if_neg c7, if_neg c8, if_neg c9, if_neg c10, if_neg c11, if_neg c12, if_neg c13, if_neg c14, if_neg c15, if_neg c16] at hf h2
      simp only [hbit, anyF, hf, h2, Bool.or_self] at ht'
      exact Bool.false_ne_true ht'

private theorem checkBm_imp_Body {m0 m1 p0 p1 p2 p3 p4 : Nat}
    (h0 : checkBmFn ceF0 m0 m1 p0 p1 p2 p3 p4 0 = false)
    (h1 : checkBmFn ceF0 m0 m1 p0 p1 p2 p3 p4 1 = false)
    (h2 : checkBmFn ceF0 m0 m1 p0 p1 p2 p3 p4 2 = false)
    (h3 : checkBmFn ceF0 m0 m1 p0 p1 p2 p3 p4 3 = false) :
    checkBody m0 m1 p0 p1 p2 p3 p4 = false := by
  cases ht' : checkBody m0 m1 p0 p1 p2 p3 p4 with
  | false => rfl
  | true =>
    exfalso
    unfold checkBody at ht'; dsimp only at ht'
    obtain ⟨c1, ht'⟩ := if_false_eq_true ht'; obtain ⟨c2', ht'⟩ := if_false_eq_true ht'
    obtain ⟨c3, ht'⟩ := if_false_eq_true ht'; obtain ⟨c4, ht'⟩ := if_false_eq_true ht'
    obtain ⟨c5, ht'⟩ := if_false_eq_true ht'; obtain ⟨c6, ht'⟩ := if_false_eq_true ht'
    obtain ⟨c7, ht'⟩ := if_false_eq_true ht'; obtain ⟨c8, ht'⟩ := if_false_eq_true ht'
    obtain ⟨c9, ht'⟩ := if_false_eq_true ht'; obtain ⟨c10, ht'⟩ := if_false_eq_true ht'
    obtain ⟨c11, ht'⟩ := if_false_eq_true ht'; obtain ⟨c12, ht'⟩ := if_false_eq_true ht'
    obtain ⟨c13, ht'⟩ := if_false_eq_true ht'; obtain ⟨c14, ht'⟩ := if_false_eq_true ht'
    obtain ⟨bm, _, hbm, hbm_t⟩ := aR_exists ht'
    have hb : checkBmFn ceF0 m0 m1 p0 p1 p2 p3 p4 bm = true := by
      unfold checkBmFn; dsimp only
      rw [if_neg c1, if_neg c2', if_neg c3, if_neg c4, if_neg c5, if_neg c6, if_neg c7, if_neg c8, if_neg c9, if_neg c10, if_neg c11, if_neg c12, if_neg c13, if_neg c14]
      exact hbm_t
    have hbmc : bm = 0 ∨ bm = 1 ∨ bm = 2 ∨ bm = 3 := by omega
    rcases hbmc with rfl | rfl | rfl | rfl <;> simp_all

private theorem checkBody_imp_P0123 {m0 m1 p0 p1 p2 p3 : Nat}
    (h0 : checkBody m0 m1 p0 p1 p2 p3 0 = false)
    (h1 : checkBody m0 m1 p0 p1 p2 p3 1 = false)
    (h2 : checkBody m0 m1 p0 p1 p2 p3 2 = false)
    (h3 : checkBody m0 m1 p0 p1 p2 p3 3 = false) :
    checkP0123 m0 m1 p0 p1 p2 p3 = false := by
  cases ht' : checkP0123 m0 m1 p0 p1 p2 p3 with
  | false => rfl
  | true =>
    exfalso
    unfold checkP0123 at ht'
    obtain ⟨p4, _, hp4, hp4t⟩ := aR_exists ht'
    have hc : p4 = 0 ∨ p4 = 1 ∨ p4 = 2 ∨ p4 = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;> simp_all

private theorem checkP0123_imp_P012 {m0 m1 p0 p1 p2 : Nat}
    (h0 : checkP0123 m0 m1 p0 p1 p2 0 = false)
    (h1 : checkP0123 m0 m1 p0 p1 p2 1 = false)
    (h2 : checkP0123 m0 m1 p0 p1 p2 2 = false)
    (h3 : checkP0123 m0 m1 p0 p1 p2 3 = false) :
    checkP012 m0 m1 p0 p1 p2 = false := by
  cases ht' : checkP012 m0 m1 p0 p1 p2 with
  | false => rfl
  | true =>
    exfalso
    unfold checkP012 at ht'
    obtain ⟨p3, _, hp3, hp3t⟩ := aR_exists ht'
    unfold checkP0123 at h0 h1 h2 h3
    have hc : p3 = 0 ∨ p3 = 1 ∨ p3 = 2 ∨ p3 = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;> simp_all

private theorem checkP012_imp_cm01 {m0 m1 p0 p1 : Nat}
    (h0 : checkP012 m0 m1 p0 p1 0 = false)
    (h1 : checkP012 m0 m1 p0 p1 1 = false)
    (h2 : checkP012 m0 m1 p0 p1 2 = false)
    (h3 : checkP012 m0 m1 p0 p1 3 = false) :
    cm01 m0 m1 p0 p1 = false := by
  cases ht' : cm01 m0 m1 p0 p1 with
  | false => rfl
  | true =>
    exfalso
    unfold cm01 at ht'; dsimp only at ht'
    obtain ⟨c1, ht'⟩ := if_false_eq_true ht'; obtain ⟨c2', ht'⟩ := if_false_eq_true ht'
    obtain ⟨c3, ht'⟩ := if_false_eq_true ht'; obtain ⟨c4, ht'⟩ := if_false_eq_true ht'
    obtain ⟨p2, _, hp2, ht'⟩ := aR_exists ht'
    obtain ⟨c5, ht'⟩ := if_false_eq_true ht'
    obtain ⟨p3, _, hp3, ht'⟩ := aR_exists ht'
    obtain ⟨c6, ht'⟩ := if_false_eq_true ht'
    obtain ⟨p4, _, hp4, ht'⟩ := aR_exists ht'
    obtain ⟨c7, ht'⟩ := if_false_eq_true ht'
    have hb : checkBody m0 m1 p0 p1 p2 p3 p4 = true := by
      unfold checkBody; dsimp only
      rw [if_neg c1, if_neg c2', if_neg c3, if_neg c4, if_neg (by omega), if_neg c5, if_neg (by omega), if_neg c6, if_neg (by omega), if_neg c7]
      exact ht'
    have hp2_3 : p2 ≤ 3 := Nat.le_trans hp2 (mpr_le_3 _ _)
    have hp3_3 : p3 ≤ 3 := Nat.le_trans hp3 (mpr_le_3 _ _)
    have hp4_3 : p4 ≤ 3 := Nat.le_trans hp4 (mpr_le_3 _ _)
    have h12t : checkP012 m0 m1 p0 p1 p2 = true := by
      unfold checkP012
      have aR03 {f : Nat → Bool} {x : Nat} (hx : x ≤ 3) (hf : f x = true) : aR 0 3 f = true := by
        have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> simp [aR, anyUp, hf]
      exact aR03 hp3_3 (aR03 hp4_3 hb)
    have hc : p2 = 0 ∨ p2 = 1 ∨ p2 = 2 ∨ p2 = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;> simp_all


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem grpChk0 :
    (cny2 0 = false) ∧
    (cny2 16 = false) ∧
    (checkP0123 2 16 0 0 0 0 = false) ∧
    (checkBmFn (ceF5 false false false false false) 2 16 0 0 0 1 3 0 = false) ∧
    (checkBmFn (ceF5 false false false true true) 2 16 0 0 0 1 3 0 = false) ∧
    (checkBmFn (ceF3 false true true) 2 16 0 0 0 1 3 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 0 1 3 1 = false) ∧
    (checkBmFn ceF0 2 16 0 0 0 1 3 3 = false) ∧
    (checkBmFn (ceF6 false false false false false true) 2 16 0 0 0 2 2 0 = false) ∧
    (checkBmFn (ceF5 false false false true true) 2 16 0 0 0 2 2 0 = false) ∧
    (checkBmFn (ceF3 false true false) 2 16 0 0 0 2 2 0 = false) ∧
    (checkBmFn (ceF4 true false true false) 2 16 0 0 0 2 2 0 = false) ∧
    (checkBmFn (ceF4 true true true true) 2 16 0 0 0 2 2 0 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 0 2 2 2 = false) ∧
    (checkBmFn (ceF2' true false) 2 16 0 0 0 2 3 0 = false) ∧
    (checkBmFn (ceF3 false false false) 2 16 0 0 0 2 3 2 = false) ∧
    (checkBmFn ceF0 2 16 0 0 0 2 3 3 = false) ∧
    (checkBmFn (ceF2' false true) 2 16 0 0 0 3 1 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 0 3 1 2 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 0 3 2 0 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 0 3 2 2 = false) ∧
    (checkBmFn (ceF2' false false) 2 16 0 0 0 3 3 1 = false) ∧
    (checkBmFn (ceF3 false false true) 2 16 0 0 0 3 3 2 = false) ∧
    (checkBody 2 16 0 0 1 0 0 = false) ∧
    (checkBmFn (ceF5 false false false false true) 2 16 0 0 1 0 3 0 = false) ∧
    (checkBmFn (ceF4 false true false false) 2 16 0 0 1 0 3 0 = false) ∧
    (checkBmFn (ceF3 true true false) 2 16 0 0 1 0 3 0 = false) ∧
    (checkBmFn (ceF2' false true) 2 16 0 0 1 0 3 2 = false) ∧
    (checkBody 2 16 0 0 1 2 0 = false) ∧
    (checkBmFn (ceF2' false true) 2 16 0 0 1 2 3 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 1 2 3 3 = false) ∧
    (checkBmFn (ceF2' true true) 2 16 0 0 1 3 0 0 = false) ∧
    (checkBody 2 16 0 0 1 3 1 = false) ∧
    (checkBmFn ceF0 2 16 0 0 1 3 2 1 = false) ∧
    (checkBmFn (ceF2' false true) 2 16 0 0 1 3 3 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 1 3 3 2 = false) ∧
    (checkBmFn (ceF5 false false false false false) 2 16 0 0 2 0 2 0 = false) ∧
    (checkBmFn (ceF5 false false false true true) 2 16 0 0 2 0 2 0 = false) ∧
    (checkBmFn (ceF4 false true false true) 2 16 0 0 2 0 2 0 = false) ∧
    (checkBmFn (ceF3 true false true) 2 16 0 0 2 0 2 0 = false) ∧
    (checkBmFn (ceF4 true true true true) 2 16 0 0 2 0 2 0 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 2 0 2 2 = false) ∧
    (checkBmFn (ceF2' true false) 2 16 0 0 2 0 3 0 = false) ∧
    (checkBmFn (ceF2' false false) 2 16 0 0 2 0 3 2 = false) ∧
    (checkBody 2 16 0 0 2 1 0 = false) ∧
    (checkBmFn (ceF2' false true) 2 16 0 0 2 1 3 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 2 1 3 3 = false) ∧
    (checkBmFn (ceF3 false true false) 2 16 0 0 2 2 0 0 = false) ∧
    (checkBmFn (ceF3 true true false) 2 16 0 0 2 2 0 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 2 2 0 3 = false) ∧
    (checkBmFn (ceF3 false true false) 2 16 0 0 2 2 2 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 2 2 2 2 = false) ∧
    (checkBmFn (ceF3 false true true) 2 16 0 0 2 2 3 0 = false) ∧
    (checkBmFn (ceF1 false) 2 16 0 0 2 2 3 1 = false) ∧
    (checkBmFn ceF0 2 16 0 0 2 2 3 3 = false) ∧
    (checkBmFn ceF0 2 16 0 0 2 3 0 2 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 2 3 1 0 = false) ∧
    (checkBmFn (ceF2' false false) 2 16 0 0 2 3 2 0 = false) ∧
    (checkBmFn (ceF3 true true false) 2 16 0 0 2 3 2 0 = false) ∧
    (checkBmFn (ceF1 false) 2 16 0 0 2 3 2 2 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 2 3 3 0 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 2 3 3 2 = false) ∧
    (checkBmFn (ceF3 false true false) 2 16 0 0 3 0 1 0 = false) ∧
    (checkBmFn (ceF3 true true true) 2 16 0 0 3 0 1 0 = false) ∧
    (checkBmFn (ceF2' false false) 2 16 0 0 3 0 2 0 = false) ∧
    (checkBmFn (ceF1 false) 2 16 0 0 3 0 2 1 = false) ∧
    (checkBmFn ceF0 2 16 0 0 3 0 2 3 = false) ∧
    (checkBmFn (ceF2' false false) 2 16 0 0 3 0 3 1 = false) ∧
    (checkBmFn (ceF3 false false true) 2 16 0 0 3 0 3 2 = false) ∧
    (checkBmFn (ceF2' false false) 2 16 0 0 3 1 0 0 = false) ∧
    (checkBmFn (ceF2' true true) 2 16 0 0 3 1 0 0 = false) ∧
    (checkBody 2 16 0 0 3 1 1 = false) ∧
    (checkBmFn ceF0 2 16 0 0 3 1 2 1 = false) ∧
    (checkBmFn (ceF2' false true) 2 16 0 0 3 1 3 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 3 1 3 2 = false) ∧
    (checkBmFn ceF0 2 16 0 0 3 2 0 1 = false) ∧
    (checkBmFn (ceF2' false true) 2 16 0 0 3 2 1 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 3 2 1 3 = false) ∧
    (checkBmFn (ceF2' true false) 2 16 0 0 3 2 2 0 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 3 2 2 1 = false) ∧
    (checkBmFn (ceF1 false) 2 16 0 0 3 2 3 0 = false) ∧
    (checkBmFn (ceF1 false) 2 16 0 0 3 2 3 2 = false) ∧
    (checkBmFn ceF0 2 16 0 0 3 3 0 1 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 3 3 1 0 = false) ∧
    (checkBmFn (ceF1 false) 2 16 0 0 3 3 2 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 3 3 2 3 = false) ∧
    (checkBmFn ceF0 2 16 0 0 3 3 3 3 = false) ∧
    (checkP0123 2 21 1 0 0 3 = false) ∧
    (cm01 2 21 1 1 = false) ∧
    (checkP0123 4 21 2 0 0 1 = false) ∧
    (checkBody 4 21 2 0 0 2 3 = false) ∧
    (checkP012 4 21 2 0 3 = false) := by
  exact ⟨by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem grpChk1 :
    (cny2 2 = false) ∧
    (cny2 18 = false) ∧
    (checkBody 2 16 0 0 0 1 0 = false) ∧
    (checkBmFn (ceF5 false false false false true) 2 16 0 0 0 1 3 0 = false) ∧
    (checkBmFn (ceF4 false false true false) 2 16 0 0 0 1 3 0 = false) ∧
    (checkBmFn (ceF3 true false false) 2 16 0 0 0 1 3 0 = false) ∧
    (checkBmFn (ceF2' false false) 2 16 0 0 0 1 3 2 = false) ∧
    (checkBody 2 16 0 0 0 2 0 = false) ∧
    (checkBmFn (ceF5 false false false false true) 2 16 0 0 0 2 2 0 = false) ∧
    (checkBmFn (ceF5 false false true false false) 2 16 0 0 0 2 2 0 = false) ∧
    (checkBmFn (ceF4 false true true false) 2 16 0 0 0 2 2 0 = false) ∧
    (checkBmFn (ceF4 true false true true) 2 16 0 0 0 2 2 0 = false) ∧
    (checkBmFn (ceF1 false) 2 16 0 0 0 2 2 1 = false) ∧
    (checkBmFn ceF0 2 16 0 0 0 2 2 3 = false) ∧
    (checkBmFn (ceF2' true true) 2 16 0 0 0 2 3 0 = false) ∧
    (checkBmFn (ceF3 false false true) 2 16 0 0 0 2 3 2 = false) ∧
    (checkBody 2 16 0 0 0 3 0 = false) ∧
    (checkBmFn (ceF2' true false) 2 16 0 0 0 3 1 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 0 3 1 3 = false) ∧
    (checkBmFn (ceF1 false) 2 16 0 0 0 3 2 1 = false) ∧
    (checkBmFn ceF0 2 16 0 0 0 3 2 3 = false) ∧
    (checkBmFn (ceF2' false true) 2 16 0 0 0 3 3 1 = false) ∧
    (checkBmFn (ceF2' false true) 2 16 0 0 0 3 3 2 = false) ∧
    (checkBody 2 16 0 0 1 0 1 = false) ∧
    (checkBmFn (ceF5 false false false true false) 2 16 0 0 1 0 3 0 = false) ∧
    (checkBmFn (ceF4 false true false true) 2 16 0 0 1 0 3 0 = false) ∧
    (checkBmFn (ceF3 true true true) 2 16 0 0 1 0 3 0 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 1 0 3 2 = false) ∧
    (checkBody 2 16 0 0 1 2 1 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 1 2 3 0 = false) ∧
    (checkBmFn (ceF2' false false) 2 16 0 0 1 3 0 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 1 3 0 1 = false) ∧
    (checkBmFn (ceF2' false false) 2 16 0 0 1 3 2 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 1 3 2 2 = false) ∧
    (checkBmFn (ceF2' true false) 2 16 0 0 1 3 3 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 1 3 3 3 = false) ∧
    (checkBmFn (ceF6 false false false false true false) 2 16 0 0 2 0 2 0 = false) ∧
    (checkBmFn (ceF3 false false true) 2 16 0 0 2 0 2 0 = false) ∧
    (checkBmFn (ceF4 false true true false) 2 16 0 0 2 0 2 0 = false) ∧
    (checkBmFn (ceF4 true true false false) 2 16 0 0 2 0 2 0 = false) ∧
    (checkBmFn (ceF1 false) 2 16 0 0 2 0 2 1 = false) ∧
    (checkBmFn ceF0 2 16 0 0 2 0 2 3 = false) ∧
    (checkBmFn (ceF2' true true) 2 16 0 0 2 0 3 0 = false) ∧
    (checkBmFn (ceF2' false true) 2 16 0 0 2 0 3 2 = false) ∧
    (checkBody 2 16 0 0 2 1 1 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 2 1 3 0 = false) ∧
    (checkBmFn (ceF4 false false false false) 2 16 0 0 2 2 0 0 = false) ∧
    (checkBmFn (ceF4 false true true false) 2 16 0 0 2 2 0 0 = false) ∧
    (checkBmFn (ceF3 true true true) 2 16 0 0 2 2 0 0 = false) ∧
    (checkBody 2 16 0 0 2 2 1 = false) ∧
    (checkBmFn (ceF3 false true true) 2 16 0 0 2 2 2 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 2 2 2 3 = false) ∧
    (checkBmFn (ceF2' true false) 2 16 0 0 2 2 3 0 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 2 2 3 1 = false) ∧
    (checkBmFn (ceF1 false) 2 16 0 0 2 3 0 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 2 3 0 3 = false) ∧
    (checkBmFn ceF0 2 16 0 0 2 3 1 1 = false) ∧
    (checkBmFn (ceF3 false true false) 2 16 0 0 2 3 2 0 = false) ∧
    (checkBmFn (ceF3 true true true) 2 16 0 0 2 3 2 0 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 2 3 2 2 = false) ∧
    (checkBmFn (ceF1 false) 2 16 0 0 2 3 3 1 = false) ∧
    (checkBmFn ceF0 2 16 0 0 2 3 3 3 = false) ∧
    (checkBmFn (ceF3 false true true) 2 16 0 0 3 0 1 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 3 0 1 1 = false) ∧
    (checkBmFn (ceF3 false true false) 2 16 0 0 3 0 2 0 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 3 0 2 1 = false) ∧
    (checkBmFn (ceF2' false false) 2 16 0 0 3 0 3 0 = false) ∧
    (checkBmFn (ceF2' false true) 2 16 0 0 3 0 3 1 = false) ∧
    (checkBmFn (ceF2' false true) 2 16 0 0 3 0 3 2 = false) ∧
    (checkBmFn (ceF3 false true false) 2 16 0 0 3 1 0 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 3 1 0 1 = false) ∧
    (checkBmFn (ceF2' false false) 2 16 0 0 3 1 2 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 3 1 2 2 = false) ∧
    (checkBmFn (ceF2' true false) 2 16 0 0 3 1 3 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 3 1 3 3 = false) ∧
    (checkBmFn ceF0 2 16 0 0 3 2 0 2 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 3 2 1 0 = false) ∧
    (checkBmFn (ceF2' false false) 2 16 0 0 3 2 2 0 = false) ∧
    (checkBmFn (ceF3 true true false) 2 16 0 0 3 2 2 0 = false) ∧
    (checkBmFn (ceF1 false) 2 16 0 0 3 2 2 2 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 3 2 3 0 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 3 2 3 2 = false) ∧
    (checkBmFn ceF0 2 16 0 0 3 3 0 2 = false) ∧
    (checkBmFn ceF0 2 16 0 0 3 3 1 1 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 3 3 2 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 3 3 3 0 = false) ∧
    (checkP0123 2 21 1 0 0 0 = false) ∧
    (checkP012 2 21 1 0 1 = false) ∧
    (cm01 4 8 1 1 = false) ∧
    (checkBody 4 21 2 0 0 2 0 = false) ∧
    (checkP0123 4 21 2 0 0 3 = false) ∧
    (cm01 4 25 1 2 = false) := by
  exact ⟨by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem grpChk2 :
    (cny2 4 = false) ∧
    (cny2 20 = false) ∧
    (checkBody 2 16 0 0 0 1 1 = false) ∧
    (checkBmFn (ceF6 false false false true false false) 2 16 0 0 0 1 3 0 = false) ∧
    (checkBmFn (ceF4 false false true true) 2 16 0 0 0 1 3 0 = false) ∧
    (checkBmFn (ceF3 true false true) 2 16 0 0 0 1 3 0 = false) ∧
    (checkBmFn (ceF2' false true) 2 16 0 0 0 1 3 2 = false) ∧
    (checkBody 2 16 0 0 0 2 1 = false) ∧
    (checkBmFn (ceF6 false false false true false false) 2 16 0 0 0 2 2 0 = false) ∧
    (checkBmFn (ceF5 false false true false true) 2 16 0 0 0 2 2 0 = false) ∧
    (checkBmFn (ceF4 false true true true) 2 16 0 0 0 2 2 0 = false) ∧
    (checkBmFn (ceF3 true true false) 2 16 0 0 0 2 2 0 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 0 2 2 1 = false) ∧
    (checkBmFn (ceF2' false false) 2 16 0 0 0 2 3 0 = false) ∧
    (checkBmFn (ceF1 false) 2 16 0 0 0 2 3 1 = false) ∧
    (checkBmFn (ceF2' false true) 2 16 0 0 0 2 3 2 = false) ∧
    (checkBmFn (ceF3 false false false) 2 16 0 0 0 3 1 0 = false) ∧
    (checkBmFn (ceF2' true true) 2 16 0 0 0 3 1 0 = false) ∧
    (checkBmFn (ceF2' false false) 2 16 0 0 0 3 2 0 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 0 3 2 1 = false) ∧
    (checkBmFn (ceF1 false) 2 16 0 0 0 3 3 0 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 0 3 3 1 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 0 3 3 2 = false) ∧
    (checkBody 2 16 0 0 1 0 2 = false) ∧
    (checkBmFn (ceF5 false false false true true) 2 16 0 0 1 0 3 0 = false) ∧
    (checkBmFn (ceF3 false true true) 2 16 0 0 1 0 3 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 1 0 3 1 = false) ∧
    (checkBmFn ceF0 2 16 0 0 1 0 3 3 = false) ∧
    (checkBody 2 16 0 0 1 2 2 = false) ∧
    (checkBmFn ceF0 2 16 0 0 1 2 3 1 = false) ∧
    (checkBmFn (ceF2' false true) 2 16 0 0 1 3 0 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 1 3 0 2 = false) ∧
    (checkBmFn (ceF2' false true) 2 16 0 0 1 3 2 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 1 3 2 3 = false) ∧
    (checkBmFn (ceF2' true true) 2 16 0 0 1 3 3 0 = false) ∧
    (checkBody 2 16 0 0 2 0 0 = false) ∧
    (checkBmFn (ceF6 false false false false true true) 2 16 0 0 2 0 2 0 = false) ∧
    (checkBmFn (ceF5 false true false false false) 2 16 0 0 2 0 2 0 = false) ∧
    (checkBmFn (ceF4 false true true true) 2 16 0 0 2 0 2 0 = false) ∧
    (checkBmFn (ceF4 true true false true) 2 16 0 0 2 0 2 0 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 2 0 2 1 = false) ∧
    (checkBmFn (ceF2' false false) 2 16 0 0 2 0 3 0 = false) ∧
    (checkBmFn (ceF1 false) 2 16 0 0 2 0 3 1 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 2 0 3 2 = false) ∧
    (checkBody 2 16 0 0 2 1 2 = false) ∧
    (checkBmFn ceF0 2 16 0 0 2 1 3 1 = false) ∧
    (checkBmFn (ceF4 false false false true) 2 16 0 0 2 2 0 0 = false) ∧
    (checkBmFn (ceF4 false true true true) 2 16 0 0 2 2 0 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 2 2 0 1 = false) ∧
    (checkBmFn (ceF3 false false false) 2 16 0 0 2 2 2 0 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 2 2 2 0 = false) ∧
    (checkBmFn (ceF2' false false) 2 16 0 0 2 2 3 0 = false) ∧
    (checkBmFn (ceF3 true true false) 2 16 0 0 2 2 3 0 = false) ∧
    (checkBmFn (ceF1 false) 2 16 0 0 2 2 3 2 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 2 3 0 0 = false) ∧
    (checkBmFn (ceF2' false false) 2 16 0 0 2 3 1 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 2 3 1 2 = false) ∧
    (checkBmFn (ceF3 false true true) 2 16 0 0 2 3 2 0 = false) ∧
    (checkBmFn (ceF1 false) 2 16 0 0 2 3 2 1 = false) ∧
    (checkBmFn ceF0 2 16 0 0 2 3 2 3 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 2 3 3 1 = false) ∧
    (checkBody 2 16 0 0 3 0 0 = false) ∧
    (checkBmFn (ceF2' true false) 2 16 0 0 3 0 1 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 3 0 1 2 = false) ∧
    (checkBmFn (ceF3 false true true) 2 16 0 0 3 0 2 0 = false) ∧
    (checkBmFn (ceF1 false) 2 16 0 0 3 0 2 2 = false) ∧
    (checkBmFn (ceF2' false true) 2 16 0 0 3 0 3 0 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 3 0 3 1 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 3 0 3 2 = false) ∧
    (checkBmFn (ceF3 false true true) 2 16 0 0 3 1 0 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 3 1 0 2 = false) ∧
    (checkBmFn (ceF2' false true) 2 16 0 0 3 1 2 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 3 1 2 3 = false) ∧
    (checkBmFn (ceF2' true true) 2 16 0 0 3 1 3 0 = false) ∧
    (checkBmFn (ceF1 false) 2 16 0 0 3 2 0 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 3 2 0 3 = false) ∧
    (checkBmFn ceF0 2 16 0 0 3 2 1 1 = false) ∧
    (checkBmFn (ceF3 false true false) 2 16 0 0 3 2 2 0 = false) ∧
    (checkBmFn (ceF3 true true true) 2 16 0 0 3 2 2 0 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 3 2 2 2 = false) ∧
    (checkBmFn (ceF1 false) 2 16 0 0 3 2 3 1 = false) ∧
    (checkBmFn ceF0 2 16 0 0 3 2 3 3 = false) ∧
    (checkBmFn ceF0 2 16 0 0 3 3 0 3 = false) ∧
    (checkBmFn ceF0 2 16 0 0 3 3 1 2 = false) ∧
    (checkBmFn ceF0 2 16 0 0 3 3 2 1 = false) ∧
    (checkBmFn ceF0 2 16 0 0 3 3 3 1 = false) ∧
    (checkP0123 2 21 1 0 0 1 = false) ∧
    (checkP012 2 21 1 0 2 = false) ∧
    (cm01 4 17 1 2 = false) ∧
    (checkBody 4 21 2 0 0 2 1 = false) ∧
    (checkP012 4 21 2 0 1 = false) := by
  exact ⟨by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem grpChk3 :
    (cny2 6 = false) ∧
    (cny2 22 = false) ∧
    (checkBody 2 16 0 0 0 1 2 = false) ∧
    (checkBmFn (ceF6 false false false true false true) 2 16 0 0 0 1 3 0 = false) ∧
    (checkBmFn (ceF3 false true false) 2 16 0 0 0 1 3 0 = false) ∧
    (checkBmFn (ceF2' true true) 2 16 0 0 0 1 3 0 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 0 1 3 2 = false) ∧
    (checkBmFn (ceF6 false false false false false false) 2 16 0 0 0 2 2 0 = false) ∧
    (checkBmFn (ceF6 false false false true false true) 2 16 0 0 0 2 2 0 = false) ∧
    (checkBmFn (ceF4 false false true true) 2 16 0 0 0 2 2 0 = false) ∧
    (checkBmFn (ceF3 true false false) 2 16 0 0 0 2 2 0 = false) ∧
    (checkBmFn (ceF4 true true true false) 2 16 0 0 0 2 2 0 = false) ∧
    (checkBmFn (ceF1 false) 2 16 0 0 0 2 2 2 = false) ∧
    (checkBmFn (ceF2' false true) 2 16 0 0 0 2 3 0 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 0 2 3 1 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 0 2 3 2 = false) ∧
    (checkBmFn (ceF3 false false true) 2 16 0 0 0 3 1 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 0 3 1 1 = false) ∧
    (checkBmFn (ceF2' false true) 2 16 0 0 0 3 2 0 = false) ∧
    (checkBmFn (ceF1 false) 2 16 0 0 0 3 2 2 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 0 3 3 0 = false) ∧
    (checkBmFn (ceF3 false false false) 2 16 0 0 0 3 3 2 = false) ∧
    (checkBmFn ceF0 2 16 0 0 0 3 3 3 = false) ∧
    (checkBmFn (ceF5 false false false false false) 2 16 0 0 1 0 3 0 = false) ∧
    (checkBmFn (ceF3 false false true) 2 16 0 0 1 0 3 0 = false) ∧
    (checkBmFn (ceF2' true false) 2 16 0 0 1 0 3 0 = false) ∧
    (checkBmFn (ceF2' false false) 2 16 0 0 1 0 3 2 = false) ∧
    (checkP0123 2 16 0 0 1 1 = false) ∧
    (checkBmFn (ceF2' false false) 2 16 0 0 1 2 3 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 1 2 3 2 = false) ∧
    (checkBmFn (ceF2' true false) 2 16 0 0 1 3 0 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 1 3 0 3 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 1 3 2 0 = false) ∧
    (checkBmFn (ceF2' false false) 2 16 0 0 1 3 3 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 1 3 3 1 = false) ∧
    (checkBody 2 16 0 0 2 0 1 = false) ∧
    (checkBmFn (ceF5 false false false true false) 2 16 0 0 2 0 2 0 = false) ∧
    (checkBmFn (ceF5 false true false false true) 2 16 0 0 2 0 2 0 = false) ∧
    (checkBmFn (ceF3 true false false) 2 16 0 0 2 0 2 0 = false) ∧
    (checkBmFn (ceF4 true true true false) 2 16 0 0 2 0 2 0 = false) ∧
    (checkBmFn (ceF1 false) 2 16 0 0 2 0 2 2 = false) ∧
    (checkBmFn (ceF2' false true) 2 16 0 0 2 0 3 0 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 2 0 3 1 = false) ∧
    (checkBmFn ceF0 2 16 0 0 2 0 3 3 = false) ∧
    (checkBmFn (ceF2' false false) 2 16 0 0 2 1 3 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 2 1 3 2 = false) ∧
    (checkBmFn (ceF3 false false true) 2 16 0 0 2 2 0 0 = false) ∧
    (checkBmFn (ceF2' true false) 2 16 0 0 2 2 0 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 2 2 0 2 = false) ∧
    (checkBmFn (ceF3 false false true) 2 16 0 0 2 2 2 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 2 2 2 1 = false) ∧
    (checkBmFn (ceF3 false true false) 2 16 0 0 2 2 3 0 = false) ∧
    (checkBmFn (ceF3 true true true) 2 16 0 0 2 2 3 0 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 2 2 3 2 = false) ∧
    (checkBmFn ceF0 2 16 0 0 2 3 0 1 = false) ∧
    (checkBmFn (ceF2' false true) 2 16 0 0 2 3 1 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 2 3 1 3 = false) ∧
    (checkBmFn (ceF2' true false) 2 16 0 0 2 3 2 0 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 2 3 2 1 = false) ∧
    (checkBmFn (ceF1 false) 2 16 0 0 2 3 3 0 = false) ∧
    (checkBmFn (ceF1 false) 2 16 0 0 2 3 3 2 = false) ∧
    (checkBmFn (ceF2' false false) 2 16 0 0 3 0 1 0 = false) ∧
    (checkBmFn (ceF3 true true false) 2 16 0 0 3 0 1 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 3 0 1 3 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 3 0 2 0 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 3 0 2 2 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 3 0 3 0 = false) ∧
    (checkBmFn (ceF3 false false false) 2 16 0 0 3 0 3 2 = false) ∧
    (checkBmFn ceF0 2 16 0 0 3 0 3 3 = false) ∧
    (checkBmFn (ceF2' true false) 2 16 0 0 3 1 0 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 3 1 0 3 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 3 1 2 0 = false) ∧
    (checkBmFn (ceF2' false false) 2 16 0 0 3 1 3 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 3 1 3 1 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 3 2 0 0 = false) ∧
    (checkBmFn (ceF2' false false) 2 16 0 0 3 2 1 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 3 2 1 2 = false) ∧
    (checkBmFn (ceF3 false true true) 2 16 0 0 3 2 2 0 = false) ∧
    (checkBmFn (ceF1 false) 2 16 0 0 3 2 2 1 = false) ∧
    (checkBmFn ceF0 2 16 0 0 3 2 2 3 = false) ∧
    (checkBmFn (ceF1 true) 2 16 0 0 3 2 3 1 = false) ∧
    (checkBmFn ceF0 2 16 0 0 3 3 0 0 = false) ∧
    (checkBmFn (ceF1 false) 2 16 0 0 3 3 1 0 = false) ∧
    (checkBmFn ceF0 2 16 0 0 3 3 1 3 = false) ∧
    (checkBmFn ceF0 2 16 0 0 3 3 2 2 = false) ∧
    (checkBmFn ceF0 2 16 0 0 3 3 3 2 = false) ∧
    (checkP0123 2 21 1 0 0 2 = false) ∧
    (checkP012 2 21 1 0 3 = false) ∧
    (checkP0123 4 21 2 0 0 0 = false) ∧
    (checkBody 4 21 2 0 0 2 2 = false) ∧
    (checkP012 4 21 2 0 2 = false) := by
  exact ⟨by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel⟩

private theorem k_cny2_0 : cny2 0 = false := grpChk0.1
private theorem k_cny2_2 : cny2 2 = false := grpChk1.1
private theorem k_cny2_4 : cny2 4 = false := grpChk2.1
private theorem k_cny2_6 : cny2 6 = false := grpChk3.1
private theorem k_cny2_16 : cny2 16 = false := grpChk0.2.1
private theorem k_cny2_18 : cny2 18 = false := grpChk1.2.1
private theorem k_cny2_20 : cny2 20 = false := grpChk2.2.1
private theorem k_cny2_22 : cny2 22 = false := grpChk3.2.1
private theorem k_2_16_0_0_0_0 : checkP0123 2 16 0 0 0 0 = false := grpChk0.2.2.1
private theorem k_2_16_0_0_0_1_0 : checkBody 2 16 0 0 0 1 0 = false := grpChk1.2.2.1
private theorem k_2_16_0_0_0_1_1 : checkBody 2 16 0 0 0 1 1 = false := grpChk2.2.2.1
private theorem k_2_16_0_0_0_1_2 : checkBody 2 16 0 0 0 1 2 = false := grpChk3.2.2.1
private theorem k_2_16_0_0_0_1_3_0_fffff : checkBmFn (ceF5 false false false false false) 2 16 0 0 0 1 3 0 = false := grpChk0.2.2.2.1
private theorem k_2_16_0_0_0_1_3_0_fffft : checkBmFn (ceF5 false false false false true) 2 16 0 0 0 1 3 0 = false := grpChk1.2.2.2.1
private theorem k_2_16_0_0_0_1_3_0_ffftff : checkBmFn (ceF6 false false false true false false) 2 16 0 0 0 1 3 0 = false := grpChk2.2.2.2.1
private theorem k_2_16_0_0_0_1_3_0_ffftft : checkBmFn (ceF6 false false false true false true) 2 16 0 0 0 1 3 0 = false := grpChk3.2.2.2.1
private theorem k_2_16_0_0_0_1_3_0_ffftt : checkBmFn (ceF5 false false false true true) 2 16 0 0 0 1 3 0 = false := grpChk0.2.2.2.2.1
private theorem k_2_16_0_0_0_1_3_0_fftf : checkBmFn (ceF4 false false true false) 2 16 0 0 0 1 3 0 = false := grpChk1.2.2.2.2.1
private theorem k_2_16_0_0_0_1_3_0_fftt : checkBmFn (ceF4 false false true true) 2 16 0 0 0 1 3 0 = false := grpChk2.2.2.2.2.1
private theorem k_2_16_0_0_0_1_3_0_ftf : checkBmFn (ceF3 false true false) 2 16 0 0 0 1 3 0 = false := grpChk3.2.2.2.2.1
private theorem k_2_16_0_0_0_1_3_0_ftt : checkBmFn (ceF3 false true true) 2 16 0 0 0 1 3 0 = false := grpChk0.2.2.2.2.2.1
private theorem k_2_16_0_0_0_1_3_0_tff : checkBmFn (ceF3 true false false) 2 16 0 0 0 1 3 0 = false := grpChk1.2.2.2.2.2.1
private theorem k_2_16_0_0_0_1_3_0_tft : checkBmFn (ceF3 true false true) 2 16 0 0 0 1 3 0 = false := grpChk2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_1_3_0_tt : checkBmFn (ceF2' true true) 2 16 0 0 0 1 3 0 = false := grpChk3.2.2.2.2.2.1
private theorem k_2_16_0_0_0_1_3_1 : checkBmFn ceF0 2 16 0 0 0 1 3 1 = false := grpChk0.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_1_3_2_ff : checkBmFn (ceF2' false false) 2 16 0 0 0 1 3 2 = false := grpChk1.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_1_3_2_ft : checkBmFn (ceF2' false true) 2 16 0 0 0 1 3 2 = false := grpChk2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_1_3_2_t : checkBmFn (ceF1 true) 2 16 0 0 0 1 3 2 = false := grpChk3.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_1_3_3 : checkBmFn ceF0 2 16 0 0 0 1 3 3 = false := grpChk0.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_2_0 : checkBody 2 16 0 0 0 2 0 = false := grpChk1.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_2_1 : checkBody 2 16 0 0 0 2 1 = false := grpChk2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_2_2_0_ffffff : checkBmFn (ceF6 false false false false false false) 2 16 0 0 0 2 2 0 = false := grpChk3.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_2_2_0_ffffft : checkBmFn (ceF6 false false false false false true) 2 16 0 0 0 2 2 0 = false := grpChk0.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_2_2_0_fffft : checkBmFn (ceF5 false false false false true) 2 16 0 0 0 2 2 0 = false := grpChk1.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_2_2_0_ffftff : checkBmFn (ceF6 false false false true false false) 2 16 0 0 0 2 2 0 = false := grpChk2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_2_2_0_ffftft : checkBmFn (ceF6 false false false true false true) 2 16 0 0 0 2 2 0 = false := grpChk3.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_2_2_0_ffftt : checkBmFn (ceF5 false false false true true) 2 16 0 0 0 2 2 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_2_2_0_fftff : checkBmFn (ceF5 false false true false false) 2 16 0 0 0 2 2 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_2_2_0_fftft : checkBmFn (ceF5 false false true false true) 2 16 0 0 0 2 2 0 = false := grpChk2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_2_2_0_fftt : checkBmFn (ceF4 false false true true) 2 16 0 0 0 2 2 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_2_2_0_ftf : checkBmFn (ceF3 false true false) 2 16 0 0 0 2 2 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_2_2_0_fttf : checkBmFn (ceF4 false true true false) 2 16 0 0 0 2 2 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_2_2_0_fttt : checkBmFn (ceF4 false true true true) 2 16 0 0 0 2 2 0 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_2_2_0_tff : checkBmFn (ceF3 true false false) 2 16 0 0 0 2 2 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_2_2_0_tftf : checkBmFn (ceF4 true false true false) 2 16 0 0 0 2 2 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_2_2_0_tftt : checkBmFn (ceF4 true false true true) 2 16 0 0 0 2 2 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_2_2_0_ttf : checkBmFn (ceF3 true true false) 2 16 0 0 0 2 2 0 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_2_2_0_tttf : checkBmFn (ceF4 true true true false) 2 16 0 0 0 2 2 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_2_2_0_tttt : checkBmFn (ceF4 true true true true) 2 16 0 0 0 2 2 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_2_2_1_f : checkBmFn (ceF1 false) 2 16 0 0 0 2 2 1 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_2_2_1_t : checkBmFn (ceF1 true) 2 16 0 0 0 2 2 1 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_2_2_2_f : checkBmFn (ceF1 false) 2 16 0 0 0 2 2 2 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_2_2_2_t : checkBmFn (ceF1 true) 2 16 0 0 0 2 2 2 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_2_2_3 : checkBmFn ceF0 2 16 0 0 0 2 2 3 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_2_3_0_ff : checkBmFn (ceF2' false false) 2 16 0 0 0 2 3 0 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_2_3_0_ft : checkBmFn (ceF2' false true) 2 16 0 0 0 2 3 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_2_3_0_tf : checkBmFn (ceF2' true false) 2 16 0 0 0 2 3 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_2_3_0_tt : checkBmFn (ceF2' true true) 2 16 0 0 0 2 3 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_2_3_1_f : checkBmFn (ceF1 false) 2 16 0 0 0 2 3 1 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_2_3_1_t : checkBmFn (ceF1 true) 2 16 0 0 0 2 3 1 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_2_3_2_fff : checkBmFn (ceF3 false false false) 2 16 0 0 0 2 3 2 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_2_3_2_fft : checkBmFn (ceF3 false false true) 2 16 0 0 0 2 3 2 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_2_3_2_ft : checkBmFn (ceF2' false true) 2 16 0 0 0 2 3 2 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_2_3_2_t : checkBmFn (ceF1 true) 2 16 0 0 0 2 3 2 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_2_3_3 : checkBmFn ceF0 2 16 0 0 0 2 3 3 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_3_0 : checkBody 2 16 0 0 0 3 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_3_1_0_fff : checkBmFn (ceF3 false false false) 2 16 0 0 0 3 1 0 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_3_1_0_fft : checkBmFn (ceF3 false false true) 2 16 0 0 0 3 1 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_3_1_0_ft : checkBmFn (ceF2' false true) 2 16 0 0 0 3 1 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_3_1_0_tf : checkBmFn (ceF2' true false) 2 16 0 0 0 3 1 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_3_1_0_tt : checkBmFn (ceF2' true true) 2 16 0 0 0 3 1 0 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_3_1_1 : checkBmFn ceF0 2 16 0 0 0 3 1 1 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_3_1_2 : checkBmFn ceF0 2 16 0 0 0 3 1 2 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_3_1_3 : checkBmFn ceF0 2 16 0 0 0 3 1 3 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_3_2_0_ff : checkBmFn (ceF2' false false) 2 16 0 0 0 3 2 0 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_3_2_0_ft : checkBmFn (ceF2' false true) 2 16 0 0 0 3 2 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_3_2_0_t : checkBmFn (ceF1 true) 2 16 0 0 0 3 2 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_3_2_1_f : checkBmFn (ceF1 false) 2 16 0 0 0 3 2 1 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_3_2_1_t : checkBmFn (ceF1 true) 2 16 0 0 0 3 2 1 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_3_2_2_f : checkBmFn (ceF1 false) 2 16 0 0 0 3 2 2 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_3_2_2_t : checkBmFn (ceF1 true) 2 16 0 0 0 3 2 2 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_3_2_3 : checkBmFn ceF0 2 16 0 0 0 3 2 3 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_3_3_0_f : checkBmFn (ceF1 false) 2 16 0 0 0 3 3 0 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_3_3_0_t : checkBmFn (ceF1 true) 2 16 0 0 0 3 3 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_3_3_1_ff : checkBmFn (ceF2' false false) 2 16 0 0 0 3 3 1 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_3_3_1_ft : checkBmFn (ceF2' false true) 2 16 0 0 0 3 3 1 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_3_3_1_t : checkBmFn (ceF1 true) 2 16 0 0 0 3 3 1 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_3_3_2_fff : checkBmFn (ceF3 false false false) 2 16 0 0 0 3 3 2 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_3_3_2_fft : checkBmFn (ceF3 false false true) 2 16 0 0 0 3 3 2 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_3_3_2_ft : checkBmFn (ceF2' false true) 2 16 0 0 0 3 3 2 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_3_3_2_t : checkBmFn (ceF1 true) 2 16 0 0 0 3 3 2 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_0_3_3_3 : checkBmFn ceF0 2 16 0 0 0 3 3 3 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_0_0 : checkBody 2 16 0 0 1 0 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_0_1 : checkBody 2 16 0 0 1 0 1 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_0_2 : checkBody 2 16 0 0 1 0 2 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_0_3_0_fffff : checkBmFn (ceF5 false false false false false) 2 16 0 0 1 0 3 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_0_3_0_fffft : checkBmFn (ceF5 false false false false true) 2 16 0 0 1 0 3 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_0_3_0_ffftf : checkBmFn (ceF5 false false false true false) 2 16 0 0 1 0 3 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_0_3_0_ffftt : checkBmFn (ceF5 false false false true true) 2 16 0 0 1 0 3 0 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_0_3_0_fft : checkBmFn (ceF3 false false true) 2 16 0 0 1 0 3 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_0_3_0_ftff : checkBmFn (ceF4 false true false false) 2 16 0 0 1 0 3 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_0_3_0_ftft : checkBmFn (ceF4 false true false true) 2 16 0 0 1 0 3 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_0_3_0_ftt : checkBmFn (ceF3 false true true) 2 16 0 0 1 0 3 0 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_0_3_0_tf : checkBmFn (ceF2' true false) 2 16 0 0 1 0 3 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_0_3_0_ttf : checkBmFn (ceF3 true true false) 2 16 0 0 1 0 3 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_0_3_0_ttt : checkBmFn (ceF3 true true true) 2 16 0 0 1 0 3 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_0_3_1 : checkBmFn ceF0 2 16 0 0 1 0 3 1 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_0_3_2_ff : checkBmFn (ceF2' false false) 2 16 0 0 1 0 3 2 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_0_3_2_ft : checkBmFn (ceF2' false true) 2 16 0 0 1 0 3 2 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_0_3_2_t : checkBmFn (ceF1 true) 2 16 0 0 1 0 3 2 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_0_3_3 : checkBmFn ceF0 2 16 0 0 1 0 3 3 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_1 : checkP0123 2 16 0 0 1 1 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_2_0 : checkBody 2 16 0 0 1 2 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_2_1 : checkBody 2 16 0 0 1 2 1 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_2_2 : checkBody 2 16 0 0 1 2 2 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_2_3_0_ff : checkBmFn (ceF2' false false) 2 16 0 0 1 2 3 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_2_3_0_ft : checkBmFn (ceF2' false true) 2 16 0 0 1 2 3 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_2_3_0_t : checkBmFn (ceF1 true) 2 16 0 0 1 2 3 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_2_3_1 : checkBmFn ceF0 2 16 0 0 1 2 3 1 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_2_3_2 : checkBmFn ceF0 2 16 0 0 1 2 3 2 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_2_3_3 : checkBmFn ceF0 2 16 0 0 1 2 3 3 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_3_0_0_ff : checkBmFn (ceF2' false false) 2 16 0 0 1 3 0 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_3_0_0_ft : checkBmFn (ceF2' false true) 2 16 0 0 1 3 0 0 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_3_0_0_tf : checkBmFn (ceF2' true false) 2 16 0 0 1 3 0 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_3_0_0_tt : checkBmFn (ceF2' true true) 2 16 0 0 1 3 0 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_3_0_1 : checkBmFn ceF0 2 16 0 0 1 3 0 1 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_3_0_2 : checkBmFn ceF0 2 16 0 0 1 3 0 2 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_3_0_3 : checkBmFn ceF0 2 16 0 0 1 3 0 3 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_3_1 : checkBody 2 16 0 0 1 3 1 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_3_2_0_ff : checkBmFn (ceF2' false false) 2 16 0 0 1 3 2 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_3_2_0_ft : checkBmFn (ceF2' false true) 2 16 0 0 1 3 2 0 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_3_2_0_t : checkBmFn (ceF1 true) 2 16 0 0 1 3 2 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_3_2_1 : checkBmFn ceF0 2 16 0 0 1 3 2 1 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_3_2_2 : checkBmFn ceF0 2 16 0 0 1 3 2 2 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_3_2_3 : checkBmFn ceF0 2 16 0 0 1 3 2 3 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_3_3_0_ff : checkBmFn (ceF2' false false) 2 16 0 0 1 3 3 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_3_3_0_ft : checkBmFn (ceF2' false true) 2 16 0 0 1 3 3 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_3_3_0_tf : checkBmFn (ceF2' true false) 2 16 0 0 1 3 3 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_3_3_0_tt : checkBmFn (ceF2' true true) 2 16 0 0 1 3 3 0 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_3_3_1 : checkBmFn ceF0 2 16 0 0 1 3 3 1 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_3_3_2 : checkBmFn ceF0 2 16 0 0 1 3 3 2 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_1_3_3_3 : checkBmFn ceF0 2 16 0 0 1 3 3 3 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_0_0 : checkBody 2 16 0 0 2 0 0 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_0_1 : checkBody 2 16 0 0 2 0 1 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_0_2_0_fffff : checkBmFn (ceF5 false false false false false) 2 16 0 0 2 0 2 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_0_2_0_fffftf : checkBmFn (ceF6 false false false false true false) 2 16 0 0 2 0 2 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_0_2_0_fffftt : checkBmFn (ceF6 false false false false true true) 2 16 0 0 2 0 2 0 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_0_2_0_ffftf : checkBmFn (ceF5 false false false true false) 2 16 0 0 2 0 2 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_0_2_0_ffftt : checkBmFn (ceF5 false false false true true) 2 16 0 0 2 0 2 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_0_2_0_fft : checkBmFn (ceF3 false false true) 2 16 0 0 2 0 2 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_0_2_0_ftfff : checkBmFn (ceF5 false true false false false) 2 16 0 0 2 0 2 0 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_0_2_0_ftfft : checkBmFn (ceF5 false true false false true) 2 16 0 0 2 0 2 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_0_2_0_ftft : checkBmFn (ceF4 false true false true) 2 16 0 0 2 0 2 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_0_2_0_fttf : checkBmFn (ceF4 false true true false) 2 16 0 0 2 0 2 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_0_2_0_fttt : checkBmFn (ceF4 false true true true) 2 16 0 0 2 0 2 0 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_0_2_0_tff : checkBmFn (ceF3 true false false) 2 16 0 0 2 0 2 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_0_2_0_tft : checkBmFn (ceF3 true false true) 2 16 0 0 2 0 2 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_0_2_0_ttff : checkBmFn (ceF4 true true false false) 2 16 0 0 2 0 2 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_0_2_0_ttft : checkBmFn (ceF4 true true false true) 2 16 0 0 2 0 2 0 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_0_2_0_tttf : checkBmFn (ceF4 true true true false) 2 16 0 0 2 0 2 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_0_2_0_tttt : checkBmFn (ceF4 true true true true) 2 16 0 0 2 0 2 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_0_2_1_f : checkBmFn (ceF1 false) 2 16 0 0 2 0 2 1 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_0_2_1_t : checkBmFn (ceF1 true) 2 16 0 0 2 0 2 1 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_0_2_2_f : checkBmFn (ceF1 false) 2 16 0 0 2 0 2 2 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_0_2_2_t : checkBmFn (ceF1 true) 2 16 0 0 2 0 2 2 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_0_2_3 : checkBmFn ceF0 2 16 0 0 2 0 2 3 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_0_3_0_ff : checkBmFn (ceF2' false false) 2 16 0 0 2 0 3 0 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_0_3_0_ft : checkBmFn (ceF2' false true) 2 16 0 0 2 0 3 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_0_3_0_tf : checkBmFn (ceF2' true false) 2 16 0 0 2 0 3 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_0_3_0_tt : checkBmFn (ceF2' true true) 2 16 0 0 2 0 3 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_0_3_1_f : checkBmFn (ceF1 false) 2 16 0 0 2 0 3 1 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_0_3_1_t : checkBmFn (ceF1 true) 2 16 0 0 2 0 3 1 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_0_3_2_ff : checkBmFn (ceF2' false false) 2 16 0 0 2 0 3 2 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_0_3_2_ft : checkBmFn (ceF2' false true) 2 16 0 0 2 0 3 2 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_0_3_2_t : checkBmFn (ceF1 true) 2 16 0 0 2 0 3 2 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_0_3_3 : checkBmFn ceF0 2 16 0 0 2 0 3 3 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_1_0 : checkBody 2 16 0 0 2 1 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_1_1 : checkBody 2 16 0 0 2 1 1 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_1_2 : checkBody 2 16 0 0 2 1 2 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_1_3_0_ff : checkBmFn (ceF2' false false) 2 16 0 0 2 1 3 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_1_3_0_ft : checkBmFn (ceF2' false true) 2 16 0 0 2 1 3 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_1_3_0_t : checkBmFn (ceF1 true) 2 16 0 0 2 1 3 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_1_3_1 : checkBmFn ceF0 2 16 0 0 2 1 3 1 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_1_3_2 : checkBmFn ceF0 2 16 0 0 2 1 3 2 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_1_3_3 : checkBmFn ceF0 2 16 0 0 2 1 3 3 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_2_0_0_ffff : checkBmFn (ceF4 false false false false) 2 16 0 0 2 2 0 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_2_0_0_ffft : checkBmFn (ceF4 false false false true) 2 16 0 0 2 2 0 0 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_2_0_0_fft : checkBmFn (ceF3 false false true) 2 16 0 0 2 2 0 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_2_0_0_ftf : checkBmFn (ceF3 false true false) 2 16 0 0 2 2 0 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_2_0_0_fttf : checkBmFn (ceF4 false true true false) 2 16 0 0 2 2 0 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_2_0_0_fttt : checkBmFn (ceF4 false true true true) 2 16 0 0 2 2 0 0 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_2_0_0_tf : checkBmFn (ceF2' true false) 2 16 0 0 2 2 0 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_2_0_0_ttf : checkBmFn (ceF3 true true false) 2 16 0 0 2 2 0 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_2_0_0_ttt : checkBmFn (ceF3 true true true) 2 16 0 0 2 2 0 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_2_0_1 : checkBmFn ceF0 2 16 0 0 2 2 0 1 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_2_0_2 : checkBmFn ceF0 2 16 0 0 2 2 0 2 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_2_0_3 : checkBmFn ceF0 2 16 0 0 2 2 0 3 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_2_1 : checkBody 2 16 0 0 2 2 1 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_2_2_0_fff : checkBmFn (ceF3 false false false) 2 16 0 0 2 2 2 0 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_2_2_0_fft : checkBmFn (ceF3 false false true) 2 16 0 0 2 2 2 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_2_2_0_ftf : checkBmFn (ceF3 false true false) 2 16 0 0 2 2 2 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_2_2_0_ftt : checkBmFn (ceF3 false true true) 2 16 0 0 2 2 2 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_2_2_0_t : checkBmFn (ceF1 true) 2 16 0 0 2 2 2 0 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_2_2_1 : checkBmFn ceF0 2 16 0 0 2 2 2 1 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_2_2_2 : checkBmFn ceF0 2 16 0 0 2 2 2 2 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_2_2_3 : checkBmFn ceF0 2 16 0 0 2 2 2 3 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_2_3_0_ff : checkBmFn (ceF2' false false) 2 16 0 0 2 2 3 0 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_2_3_0_ftf : checkBmFn (ceF3 false true false) 2 16 0 0 2 2 3 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_2_3_0_ftt : checkBmFn (ceF3 false true true) 2 16 0 0 2 2 3 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_2_3_0_tf : checkBmFn (ceF2' true false) 2 16 0 0 2 2 3 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_2_3_0_ttf : checkBmFn (ceF3 true true false) 2 16 0 0 2 2 3 0 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_2_3_0_ttt : checkBmFn (ceF3 true true true) 2 16 0 0 2 2 3 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_2_3_1_f : checkBmFn (ceF1 false) 2 16 0 0 2 2 3 1 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_2_3_1_t : checkBmFn (ceF1 true) 2 16 0 0 2 2 3 1 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_2_3_2_f : checkBmFn (ceF1 false) 2 16 0 0 2 2 3 2 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_2_3_2_t : checkBmFn (ceF1 true) 2 16 0 0 2 2 3 2 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_2_3_3 : checkBmFn ceF0 2 16 0 0 2 2 3 3 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_3_0_0_f : checkBmFn (ceF1 false) 2 16 0 0 2 3 0 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_3_0_0_t : checkBmFn (ceF1 true) 2 16 0 0 2 3 0 0 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_3_0_1 : checkBmFn ceF0 2 16 0 0 2 3 0 1 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_3_0_2 : checkBmFn ceF0 2 16 0 0 2 3 0 2 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_3_0_3 : checkBmFn ceF0 2 16 0 0 2 3 0 3 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_3_1_0_ff : checkBmFn (ceF2' false false) 2 16 0 0 2 3 1 0 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_3_1_0_ft : checkBmFn (ceF2' false true) 2 16 0 0 2 3 1 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_3_1_0_t : checkBmFn (ceF1 true) 2 16 0 0 2 3 1 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_3_1_1 : checkBmFn ceF0 2 16 0 0 2 3 1 1 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_3_1_2 : checkBmFn ceF0 2 16 0 0 2 3 1 2 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_3_1_3 : checkBmFn ceF0 2 16 0 0 2 3 1 3 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_3_2_0_ff : checkBmFn (ceF2' false false) 2 16 0 0 2 3 2 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_3_2_0_ftf : checkBmFn (ceF3 false true false) 2 16 0 0 2 3 2 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_3_2_0_ftt : checkBmFn (ceF3 false true true) 2 16 0 0 2 3 2 0 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_3_2_0_tf : checkBmFn (ceF2' true false) 2 16 0 0 2 3 2 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_3_2_0_ttf : checkBmFn (ceF3 true true false) 2 16 0 0 2 3 2 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_3_2_0_ttt : checkBmFn (ceF3 true true true) 2 16 0 0 2 3 2 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_3_2_1_f : checkBmFn (ceF1 false) 2 16 0 0 2 3 2 1 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_3_2_1_t : checkBmFn (ceF1 true) 2 16 0 0 2 3 2 1 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_3_2_2_f : checkBmFn (ceF1 false) 2 16 0 0 2 3 2 2 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_3_2_2_t : checkBmFn (ceF1 true) 2 16 0 0 2 3 2 2 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_3_2_3 : checkBmFn ceF0 2 16 0 0 2 3 2 3 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_3_3_0_f : checkBmFn (ceF1 false) 2 16 0 0 2 3 3 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_3_3_0_t : checkBmFn (ceF1 true) 2 16 0 0 2 3 3 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_3_3_1_f : checkBmFn (ceF1 false) 2 16 0 0 2 3 3 1 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_3_3_1_t : checkBmFn (ceF1 true) 2 16 0 0 2 3 3 1 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_3_3_2_f : checkBmFn (ceF1 false) 2 16 0 0 2 3 3 2 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_3_3_2_t : checkBmFn (ceF1 true) 2 16 0 0 2 3 3 2 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_2_3_3_3 : checkBmFn ceF0 2 16 0 0 2 3 3 3 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_0_0 : checkBody 2 16 0 0 3 0 0 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_0_1_0_ff : checkBmFn (ceF2' false false) 2 16 0 0 3 0 1 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_0_1_0_ftf : checkBmFn (ceF3 false true false) 2 16 0 0 3 0 1 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_0_1_0_ftt : checkBmFn (ceF3 false true true) 2 16 0 0 3 0 1 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_0_1_0_tf : checkBmFn (ceF2' true false) 2 16 0 0 3 0 1 0 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_0_1_0_ttf : checkBmFn (ceF3 true true false) 2 16 0 0 3 0 1 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_0_1_0_ttt : checkBmFn (ceF3 true true true) 2 16 0 0 3 0 1 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_0_1_1 : checkBmFn ceF0 2 16 0 0 3 0 1 1 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_0_1_2 : checkBmFn ceF0 2 16 0 0 3 0 1 2 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_0_1_3 : checkBmFn ceF0 2 16 0 0 3 0 1 3 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_0_2_0_ff : checkBmFn (ceF2' false false) 2 16 0 0 3 0 2 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_0_2_0_ftf : checkBmFn (ceF3 false true false) 2 16 0 0 3 0 2 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_0_2_0_ftt : checkBmFn (ceF3 false true true) 2 16 0 0 3 0 2 0 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_0_2_0_t : checkBmFn (ceF1 true) 2 16 0 0 3 0 2 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_0_2_1_f : checkBmFn (ceF1 false) 2 16 0 0 3 0 2 1 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_0_2_1_t : checkBmFn (ceF1 true) 2 16 0 0 3 0 2 1 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_0_2_2_f : checkBmFn (ceF1 false) 2 16 0 0 3 0 2 2 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_0_2_2_t : checkBmFn (ceF1 true) 2 16 0 0 3 0 2 2 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_0_2_3 : checkBmFn ceF0 2 16 0 0 3 0 2 3 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_0_3_0_ff : checkBmFn (ceF2' false false) 2 16 0 0 3 0 3 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_0_3_0_ft : checkBmFn (ceF2' false true) 2 16 0 0 3 0 3 0 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_0_3_0_t : checkBmFn (ceF1 true) 2 16 0 0 3 0 3 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_0_3_1_ff : checkBmFn (ceF2' false false) 2 16 0 0 3 0 3 1 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_0_3_1_ft : checkBmFn (ceF2' false true) 2 16 0 0 3 0 3 1 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_0_3_1_t : checkBmFn (ceF1 true) 2 16 0 0 3 0 3 1 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_0_3_2_fff : checkBmFn (ceF3 false false false) 2 16 0 0 3 0 3 2 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_0_3_2_fft : checkBmFn (ceF3 false false true) 2 16 0 0 3 0 3 2 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_0_3_2_ft : checkBmFn (ceF2' false true) 2 16 0 0 3 0 3 2 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_0_3_2_t : checkBmFn (ceF1 true) 2 16 0 0 3 0 3 2 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_0_3_3 : checkBmFn ceF0 2 16 0 0 3 0 3 3 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_1_0_0_ff : checkBmFn (ceF2' false false) 2 16 0 0 3 1 0 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_1_0_0_ftf : checkBmFn (ceF3 false true false) 2 16 0 0 3 1 0 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_1_0_0_ftt : checkBmFn (ceF3 false true true) 2 16 0 0 3 1 0 0 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_1_0_0_tf : checkBmFn (ceF2' true false) 2 16 0 0 3 1 0 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_1_0_0_tt : checkBmFn (ceF2' true true) 2 16 0 0 3 1 0 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_1_0_1 : checkBmFn ceF0 2 16 0 0 3 1 0 1 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_1_0_2 : checkBmFn ceF0 2 16 0 0 3 1 0 2 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_1_0_3 : checkBmFn ceF0 2 16 0 0 3 1 0 3 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_1_1 : checkBody 2 16 0 0 3 1 1 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_1_2_0_ff : checkBmFn (ceF2' false false) 2 16 0 0 3 1 2 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_1_2_0_ft : checkBmFn (ceF2' false true) 2 16 0 0 3 1 2 0 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_1_2_0_t : checkBmFn (ceF1 true) 2 16 0 0 3 1 2 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_1_2_1 : checkBmFn ceF0 2 16 0 0 3 1 2 1 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_1_2_2 : checkBmFn ceF0 2 16 0 0 3 1 2 2 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_1_2_3 : checkBmFn ceF0 2 16 0 0 3 1 2 3 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_1_3_0_ff : checkBmFn (ceF2' false false) 2 16 0 0 3 1 3 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_1_3_0_ft : checkBmFn (ceF2' false true) 2 16 0 0 3 1 3 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_1_3_0_tf : checkBmFn (ceF2' true false) 2 16 0 0 3 1 3 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_1_3_0_tt : checkBmFn (ceF2' true true) 2 16 0 0 3 1 3 0 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_1_3_1 : checkBmFn ceF0 2 16 0 0 3 1 3 1 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_1_3_2 : checkBmFn ceF0 2 16 0 0 3 1 3 2 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_1_3_3 : checkBmFn ceF0 2 16 0 0 3 1 3 3 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_2_0_0_f : checkBmFn (ceF1 false) 2 16 0 0 3 2 0 0 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_2_0_0_t : checkBmFn (ceF1 true) 2 16 0 0 3 2 0 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_2_0_1 : checkBmFn ceF0 2 16 0 0 3 2 0 1 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_2_0_2 : checkBmFn ceF0 2 16 0 0 3 2 0 2 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_2_0_3 : checkBmFn ceF0 2 16 0 0 3 2 0 3 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_2_1_0_ff : checkBmFn (ceF2' false false) 2 16 0 0 3 2 1 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_2_1_0_ft : checkBmFn (ceF2' false true) 2 16 0 0 3 2 1 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_2_1_0_t : checkBmFn (ceF1 true) 2 16 0 0 3 2 1 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_2_1_1 : checkBmFn ceF0 2 16 0 0 3 2 1 1 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_2_1_2 : checkBmFn ceF0 2 16 0 0 3 2 1 2 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_2_1_3 : checkBmFn ceF0 2 16 0 0 3 2 1 3 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_2_2_0_ff : checkBmFn (ceF2' false false) 2 16 0 0 3 2 2 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_2_2_0_ftf : checkBmFn (ceF3 false true false) 2 16 0 0 3 2 2 0 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_2_2_0_ftt : checkBmFn (ceF3 false true true) 2 16 0 0 3 2 2 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_2_2_0_tf : checkBmFn (ceF2' true false) 2 16 0 0 3 2 2 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_2_2_0_ttf : checkBmFn (ceF3 true true false) 2 16 0 0 3 2 2 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_2_2_0_ttt : checkBmFn (ceF3 true true true) 2 16 0 0 3 2 2 0 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_2_2_1_f : checkBmFn (ceF1 false) 2 16 0 0 3 2 2 1 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_2_2_1_t : checkBmFn (ceF1 true) 2 16 0 0 3 2 2 1 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_2_2_2_f : checkBmFn (ceF1 false) 2 16 0 0 3 2 2 2 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_2_2_2_t : checkBmFn (ceF1 true) 2 16 0 0 3 2 2 2 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_2_2_3 : checkBmFn ceF0 2 16 0 0 3 2 2 3 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_2_3_0_f : checkBmFn (ceF1 false) 2 16 0 0 3 2 3 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_2_3_0_t : checkBmFn (ceF1 true) 2 16 0 0 3 2 3 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_2_3_1_f : checkBmFn (ceF1 false) 2 16 0 0 3 2 3 1 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_2_3_1_t : checkBmFn (ceF1 true) 2 16 0 0 3 2 3 1 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_2_3_2_f : checkBmFn (ceF1 false) 2 16 0 0 3 2 3 2 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_2_3_2_t : checkBmFn (ceF1 true) 2 16 0 0 3 2 3 2 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_2_3_3 : checkBmFn ceF0 2 16 0 0 3 2 3 3 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_3_0_0 : checkBmFn ceF0 2 16 0 0 3 3 0 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_3_0_1 : checkBmFn ceF0 2 16 0 0 3 3 0 1 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_3_0_2 : checkBmFn ceF0 2 16 0 0 3 3 0 2 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_3_0_3 : checkBmFn ceF0 2 16 0 0 3 3 0 3 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_3_1_0_f : checkBmFn (ceF1 false) 2 16 0 0 3 3 1 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_3_1_0_t : checkBmFn (ceF1 true) 2 16 0 0 3 3 1 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_3_1_1 : checkBmFn ceF0 2 16 0 0 3 3 1 1 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_3_1_2 : checkBmFn ceF0 2 16 0 0 3 3 1 2 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_3_1_3 : checkBmFn ceF0 2 16 0 0 3 3 1 3 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_3_2_0_f : checkBmFn (ceF1 false) 2 16 0 0 3 3 2 0 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_3_2_0_t : checkBmFn (ceF1 true) 2 16 0 0 3 3 2 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_3_2_1 : checkBmFn ceF0 2 16 0 0 3 3 2 1 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_3_2_2 : checkBmFn ceF0 2 16 0 0 3 3 2 2 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_3_2_3 : checkBmFn ceF0 2 16 0 0 3 3 2 3 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_3_3_0 : checkBmFn ceF0 2 16 0 0 3 3 3 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_3_3_1 : checkBmFn ceF0 2 16 0 0 3 3 3 1 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_3_3_2 : checkBmFn ceF0 2 16 0 0 3 3 3 2 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_16_0_0_3_3_3_3 : checkBmFn ceF0 2 16 0 0 3 3 3 3 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_21_1_0_0_0 : checkP0123 2 21 1 0 0 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_21_1_0_0_1 : checkP0123 2 21 1 0 0 1 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_21_1_0_0_2 : checkP0123 2 21 1 0 0 2 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_21_1_0_0_3 : checkP0123 2 21 1 0 0 3 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_21_1_0_1 : checkP012 2 21 1 0 1 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_21_1_0_2 : checkP012 2 21 1 0 2 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_21_1_0_3 : checkP012 2 21 1 0 3 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_2_21_1_1 : cm01 2 21 1 1 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_4_8_1_1 : cm01 4 8 1 1 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_4_17_1_2 : cm01 4 17 1 2 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_4_21_2_0_0_0 : checkP0123 4 21 2 0 0 0 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_4_21_2_0_0_1 : checkP0123 4 21 2 0 0 1 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_4_21_2_0_0_2_0 : checkBody 4 21 2 0 0 2 0 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_4_21_2_0_0_2_1 : checkBody 4 21 2 0 0 2 1 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_4_21_2_0_0_2_2 : checkBody 4 21 2 0 0 2 2 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_4_21_2_0_0_2_3 : checkBody 4 21 2 0 0 2 3 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_4_21_2_0_0_3 : checkP0123 4 21 2 0 0 3 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_4_21_2_0_1 : checkP012 4 21 2 0 1 = false := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private theorem k_4_21_2_0_2 : checkP012 4 21 2 0 2 = false := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private theorem k_4_21_2_0_3 : checkP012 4 21 2 0 3 = false := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private theorem k_4_25_1_2 : cm01 4 25 1 2 = false := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private theorem all_cny2 : (∀ m0, (m0=0 ∨ m0=2 ∨ m0=4 ∨ m0=6 ∨ m0=16 ∨ m0=18 ∨ m0=20 ∨ m0=22) → cny2 m0 = false) := by
  intro m0 hm0; rcases hm0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_cny2_0
  · exact k_cny2_2
  · exact k_cny2_4
  · exact k_cny2_6
  · exact k_cny2_16
  · exact k_cny2_18
  · exact k_cny2_20
  · exact k_cny2_22

theorem leaf_ok : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
  refine ⟨all_cny2, ?_⟩
  have ht_0 : cm01 2 16 0 0 = false := (checkP012_imp_cm01 (checkP0123_imp_P012 k_2_16_0_0_0_0 (checkBody_imp_P0123 k_2_16_0_0_0_1_0 k_2_16_0_0_0_1_1 k_2_16_0_0_0_1_2 (checkBm_imp_Body (checkBmFn_anyF (k := 0) (g := ceF1) (checkBmFn_anyF (k := 1) (g := ceF2' false) (checkBmFn_anyF (k := 2) (g := ceF3 false false) (checkBmFn_anyF (k := 3) (g := ceF4 false false false) (checkBmFn_anyF (k := 4) (g := ceF5 false false false false) k_2_16_0_0_0_1_3_0_fffff (fun _ => k_2_16_0_0_0_1_3_0_fffft)) (fun _ => (checkBmFn_anyF (k := 4) (g := ceF5 false false false true) (checkBmFn_anyF (k := 5) (g := ceF6 false false false true false) k_2_16_0_0_0_1_3_0_ffftff (fun _ => k_2_16_0_0_0_1_3_0_ffftft)) (fun _ => k_2_16_0_0_0_1_3_0_ffftt)))) (fun _ => (checkBmFn_anyF (k := 3) (g := ceF4 false false true) k_2_16_0_0_0_1_3_0_fftf (fun _ => k_2_16_0_0_0_1_3_0_fftt)))) (fun _ => (checkBmFn_anyF (k := 2) (g := ceF3 false true) k_2_16_0_0_0_1_3_0_ftf (fun _ => k_2_16_0_0_0_1_3_0_ftt)))) (fun _ => (checkBmFn_anyF (k := 1) (g := ceF2' true) (checkBmFn_anyF (k := 2) (g := ceF3 true false) k_2_16_0_0_0_1_3_0_tff (fun _ => k_2_16_0_0_0_1_3_0_tft)) (fun _ => k_2_16_0_0_0_1_3_0_tt)))) k_2_16_0_0_0_1_3_1 (checkBmFn_anyF (k := 0) (g := ceF1) (checkBmFn_anyF (k := 1) (g := ceF2' false) k_2_16_0_0_0_1_3_2_ff (fun _ => k_2_16_0_0_0_1_3_2_ft)) (fun _ => k_2_16_0_0_0_1_3_2_t)) k_2_16_0_0_0_1_3_3)) (checkBody_imp_P0123 k_2_16_0_0_0_2_0 k_2_16_0_0_0_2_1 (checkBm_imp_Body (checkBmFn_anyF (k := 0) (g := ceF1) (checkBmFn_anyF (k := 1) (g := ceF2' false) (checkBmFn_anyF (k := 2) (g := ceF3 false false) (checkBmFn_anyF (k := 3) (g := ceF4 false false false) (checkBmFn_anyF (k := 4) (g := ceF5 false false false false) (checkBmFn_anyF (k := 5) (g := ceF6 false false false false false) k_2_16_0_0_0_2_2_0_ffffff (fun _ => k_2_16_0_0_0_2_2_0_ffffft)) (fun _ => k_2_16_0_0_0_2_2_0_fffft)) (fun _ => (checkBmFn_anyF (k := 4) (g := ceF5 false false false true) (checkBmFn_anyF (k := 5) (g := ceF6 false false false true false) k_2_16_0_0_0_2_2_0_ffftff (fun _ => k_2_16_0_0_0_2_2_0_ffftft)) (fun _ => k_2_16_0_0_0_2_2_0_ffftt)))) (fun _ => (checkBmFn_anyF (k := 3) (g := ceF4 false false true) (checkBmFn_anyF (k := 4) (g := ceF5 false false true false) k_2_16_0_0_0_2_2_0_fftff (fun _ => k_2_16_0_0_0_2_2_0_fftft)) (fun _ => k_2_16_0_0_0_2_2_0_fftt)))) (fun _ => (checkBmFn_anyF (k := 2) (g := ceF3 false true) k_2_16_0_0_0_2_2_0_ftf (fun _ => (checkBmFn_anyF (k := 3) (g := ceF4 false true true) k_2_16_0_0_0_2_2_0_fttf (fun _ => k_2_16_0_0_0_2_2_0_fttt)))))) (fun _ => (checkBmFn_anyF (k := 1) (g := ceF2' true) (checkBmFn_anyF (k := 2) (g := ceF3 true false) k_2_16_0_0_0_2_2_0_tff (fun _ => (checkBmFn_anyF (k := 3) (g := ceF4 true false true) k_2_16_0_0_0_2_2_0_tftf (fun _ => k_2_16_0_0_0_2_2_0_tftt)))) (fun _ => (checkBmFn_anyF (k := 2) (g := ceF3 true true) k_2_16_0_0_0_2_2_0_ttf (fun _ => (checkBmFn_anyF (k := 3) (g := ceF4 true true true) k_2_16_0_0_0_2_2_0_tttf (fun _ => k_2_16_0_0_0_2_2_0_tttt)))))))) (checkBmFn_anyF (k := 0) (g := ceF1) k_2_16_0_0_0_2_2_1_f (fun _ => k_2_16_0_0_0_2_2_1_t)) (checkBmFn_anyF (k := 0) (g := ceF1) k_2_16_0_0_0_2_2_2_f (fun _ => k_2_16_0_0_0_2_2_2_t)) k_2_16_0_0_0_2_2_3) (checkBm_imp_Body (checkBmFn_anyF (k := 0) (g := ceF1) (checkBmFn_anyF (k := 1) (g := ceF2' false) k_2_16_0_0_0_2_3_0_ff (fun _ => k_2_16_0_0_0_2_3_0_ft)) (fun _ => (checkBmFn_anyF (k := 1) (g := ceF2' true) k_2_16_0_0_0_2_3_0_tf (fun _ => k_2_16_0_0_0_2_3_0_tt)))) (checkBmFn_anyF (k := 0) (g := ceF1) k_2_16_0_0_0_2_3_1_f (fun _ => k_2_16_0_0_0_2_3_1_t)) (checkBmFn_anyF (k := 0) (g := ceF1) (checkBmFn_anyF (k := 1) (g := ceF2' false) (checkBmFn_anyF (k := 2) (g := ceF3 false false) k_2_16_0_0_0_2_3_2_fff (fun _ => k_2_16_0_0_0_2_3_2_fft)) (fun _ => k_2_16_0_0_0_2_3_2_ft)) (fun _ => k_2_16_0_0_0_2_3_2_t)) k_2_16_0_0_0_2_3_3)) (checkBody_imp_P0123 k_2_16_0_0_0_3_0 (checkBm_imp_Body (checkBmFn_anyF (k := 0) (g := ceF1) (checkBmFn_anyF (k := 1) (g := ceF2' false) (checkBmFn_anyF (k := 2) (g := ceF3 false false) k_2_16_0_0_0_3_1_0_fff (fun _ => k_2_16_0_0_0_3_1_0_fft)) (fun _ => k_2_16_0_0_0_3_1_0_ft)) (fun _ => (checkBmFn_anyF (k := 1) (g := ceF2' true) k_2_16_0_0_0_3_1_0_tf (fun _ => k_2_16_0_0_0_3_1_0_tt)))) k_2_16_0_0_0_3_1_1 k_2_16_0_0_0_3_1_2 k_2_16_0_0_0_3_1_3) (checkBm_imp_Body (checkBmFn_anyF (k := 0) (g := ceF1) (checkBmFn_anyF (k := 1) (g := ceF2' false) k_2_16_0_0_0_3_2_0_ff (fun _ => k_2_16_0_0_0_3_2_0_ft)) (fun _ => k_2_16_0_0_0_3_2_0_t)) (checkBmFn_anyF (k := 0) (g := ceF1) k_2_16_0_0_0_3_2_1_f (fun _ => k_2_16_0_0_0_3_2_1_t)) (checkBmFn_anyF (k := 0) (g := ceF1) k_2_16_0_0_0_3_2_2_f (fun _ => k_2_16_0_0_0_3_2_2_t)) k_2_16_0_0_0_3_2_3) (checkBm_imp_Body (checkBmFn_anyF (k := 0) (g := ceF1) k_2_16_0_0_0_3_3_0_f (fun _ => k_2_16_0_0_0_3_3_0_t)) (checkBmFn_anyF (k := 0) (g := ceF1) (checkBmFn_anyF (k := 1) (g := ceF2' false) k_2_16_0_0_0_3_3_1_ff (fun _ => k_2_16_0_0_0_3_3_1_ft)) (fun _ => k_2_16_0_0_0_3_3_1_t)) (checkBmFn_anyF (k := 0) (g := ceF1) (checkBmFn_anyF (k := 1) (g := ceF2' false) (checkBmFn_anyF (k := 2) (g := ceF3 false false) k_2_16_0_0_0_3_3_2_fff (fun _ => k_2_16_0_0_0_3_3_2_fft)) (fun _ => k_2_16_0_0_0_3_3_2_ft)) (fun _ => k_2_16_0_0_0_3_3_2_t)) k_2_16_0_0_0_3_3_3))) (checkP0123_imp_P012 (checkBody_imp_P0123 k_2_16_0_0_1_0_0 k_2_16_0_0_1_0_1 k_2_16_0_0_1_0_2 (checkBm_imp_Body (checkBmFn_anyF (k := 0) (g := ceF1) (checkBmFn_anyF (k := 1) (g := ceF2' false) (checkBmFn_anyF (k := 2) (g := ceF3 false false) (checkBmFn_anyF (k := 3) (g := ceF4 false false false) (checkBmFn_anyF (k := 4) (g := ceF5 false false false false) k_2_16_0_0_1_0_3_0_fffff (fun _ => k_2_16_0_0_1_0_3_0_fffft)) (fun _ => (checkBmFn_anyF (k := 4) (g := ceF5 false false false true) k_2_16_0_0_1_0_3_0_ffftf (fun _ => k_2_16_0_0_1_0_3_0_ffftt)))) (fun _ => k_2_16_0_0_1_0_3_0_fft)) (fun _ => (checkBmFn_anyF (k := 2) (g := ceF3 false true) (checkBmFn_anyF (k := 3) (g := ceF4 false true false) k_2_16_0_0_1_0_3_0_ftff (fun _ => k_2_16_0_0_1_0_3_0_ftft)) (fun _ => k_2_16_0_0_1_0_3_0_ftt)))) (fun _ => (checkBmFn_anyF (k := 1) (g := ceF2' true) k_2_16_0_0_1_0_3_0_tf (fun _ => (checkBmFn_anyF (k := 2) (g := ceF3 true true) k_2_16_0_0_1_0_3_0_ttf (fun _ => k_2_16_0_0_1_0_3_0_ttt)))))) k_2_16_0_0_1_0_3_1 (checkBmFn_anyF (k := 0) (g := ceF1) (checkBmFn_anyF (k := 1) (g := ceF2' false) k_2_16_0_0_1_0_3_2_ff (fun _ => k_2_16_0_0_1_0_3_2_ft)) (fun _ => k_2_16_0_0_1_0_3_2_t)) k_2_16_0_0_1_0_3_3)) k_2_16_0_0_1_1 (checkBody_imp_P0123 k_2_16_0_0_1_2_0 k_2_16_0_0_1_2_1 k_2_16_0_0_1_2_2 (checkBm_imp_Body (checkBmFn_anyF (k := 0) (g := ceF1) (checkBmFn_anyF (k := 1) (g := ceF2' false) k_2_16_0_0_1_2_3_0_ff (fun _ => k_2_16_0_0_1_2_3_0_ft)) (fun _ => k_2_16_0_0_1_2_3_0_t)) k_2_16_0_0_1_2_3_1 k_2_16_0_0_1_2_3_2 k_2_16_0_0_1_2_3_3)) (checkBody_imp_P0123 (checkBm_imp_Body (checkBmFn_anyF (k := 0) (g := ceF1) (checkBmFn_anyF (k := 1) (g := ceF2' false) k_2_16_0_0_1_3_0_0_ff (fun _ => k_2_16_0_0_1_3_0_0_ft)) (fun _ => (checkBmFn_anyF (k := 1) (g := ceF2' true) k_2_16_0_0_1_3_0_0_tf (fun _ => k_2_16_0_0_1_3_0_0_tt)))) k_2_16_0_0_1_3_0_1 k_2_16_0_0_1_3_0_2 k_2_16_0_0_1_3_0_3) k_2_16_0_0_1_3_1 (checkBm_imp_Body (checkBmFn_anyF (k := 0) (g := ceF1) (checkBmFn_anyF (k := 1) (g := ceF2' false) k_2_16_0_0_1_3_2_0_ff (fun _ => k_2_16_0_0_1_3_2_0_ft)) (fun _ => k_2_16_0_0_1_3_2_0_t)) k_2_16_0_0_1_3_2_1 k_2_16_0_0_1_3_2_2 k_2_16_0_0_1_3_2_3) (checkBm_imp_Body (checkBmFn_anyF (k := 0) (g := ceF1) (checkBmFn_anyF (k := 1) (g := ceF2' false) k_2_16_0_0_1_3_3_0_ff (fun _ => k_2_16_0_0_1_3_3_0_ft)) (fun _ => (checkBmFn_anyF (k := 1) (g := ceF2' true) k_2_16_0_0_1_3_3_0_tf (fun _ => k_2_16_0_0_1_3_3_0_tt)))) k_2_16_0_0_1_3_3_1 k_2_16_0_0_1_3_3_2 k_2_16_0_0_1_3_3_3))) (checkP0123_imp_P012 (checkBody_imp_P0123 k_2_16_0_0_2_0_0 k_2_16_0_0_2_0_1 (checkBm_imp_Body (checkBmFn_anyF (k := 0) (g := ceF1) (checkBmFn_anyF (k := 1) (g := ceF2' false) (checkBmFn_anyF (k := 2) (g := ceF3 false false) (checkBmFn_anyF (k := 3) (g := ceF4 false false false) (checkBmFn_anyF (k := 4) (g := ceF5 false false false false) k_2_16_0_0_2_0_2_0_fffff (fun _ => (checkBmFn_anyF (k := 5) (g := ceF6 false false false false true) k_2_16_0_0_2_0_2_0_fffftf (fun _ => k_2_16_0_0_2_0_2_0_fffftt)))) (fun _ => (checkBmFn_anyF (k := 4) (g := ceF5 false false false true) k_2_16_0_0_2_0_2_0_ffftf (fun _ => k_2_16_0_0_2_0_2_0_ffftt)))) (fun _ => k_2_16_0_0_2_0_2_0_fft)) (fun _ => (checkBmFn_anyF (k := 2) (g := ceF3 false true) (checkBmFn_anyF (k := 3) (g := ceF4 false true false) (checkBmFn_anyF (k := 4) (g := ceF5 false true false false) k_2_16_0_0_2_0_2_0_ftfff (fun _ => k_2_16_0_0_2_0_2_0_ftfft)) (fun _ => k_2_16_0_0_2_0_2_0_ftft)) (fun _ => (checkBmFn_anyF (k := 3) (g := ceF4 false true true) k_2_16_0_0_2_0_2_0_fttf (fun _ => k_2_16_0_0_2_0_2_0_fttt)))))) (fun _ => (checkBmFn_anyF (k := 1) (g := ceF2' true) (checkBmFn_anyF (k := 2) (g := ceF3 true false) k_2_16_0_0_2_0_2_0_tff (fun _ => k_2_16_0_0_2_0_2_0_tft)) (fun _ => (checkBmFn_anyF (k := 2) (g := ceF3 true true) (checkBmFn_anyF (k := 3) (g := ceF4 true true false) k_2_16_0_0_2_0_2_0_ttff (fun _ => k_2_16_0_0_2_0_2_0_ttft)) (fun _ => (checkBmFn_anyF (k := 3) (g := ceF4 true true true) k_2_16_0_0_2_0_2_0_tttf (fun _ => k_2_16_0_0_2_0_2_0_tttt)))))))) (checkBmFn_anyF (k := 0) (g := ceF1) k_2_16_0_0_2_0_2_1_f (fun _ => k_2_16_0_0_2_0_2_1_t)) (checkBmFn_anyF (k := 0) (g := ceF1) k_2_16_0_0_2_0_2_2_f (fun _ => k_2_16_0_0_2_0_2_2_t)) k_2_16_0_0_2_0_2_3) (checkBm_imp_Body (checkBmFn_anyF (k := 0) (g := ceF1) (checkBmFn_anyF (k := 1) (g := ceF2' false) k_2_16_0_0_2_0_3_0_ff (fun _ => k_2_16_0_0_2_0_3_0_ft)) (fun _ => (checkBmFn_anyF (k := 1) (g := ceF2' true) k_2_16_0_0_2_0_3_0_tf (fun _ => k_2_16_0_0_2_0_3_0_tt)))) (checkBmFn_anyF (k := 0) (g := ceF1) k_2_16_0_0_2_0_3_1_f (fun _ => k_2_16_0_0_2_0_3_1_t)) (checkBmFn_anyF (k := 0) (g := ceF1) (checkBmFn_anyF (k := 1) (g := ceF2' false) k_2_16_0_0_2_0_3_2_ff (fun _ => k_2_16_0_0_2_0_3_2_ft)) (fun _ => k_2_16_0_0_2_0_3_2_t)) k_2_16_0_0_2_0_3_3)) (checkBody_imp_P0123 k_2_16_0_0_2_1_0 k_2_16_0_0_2_1_1 k_2_16_0_0_2_1_2 (checkBm_imp_Body (checkBmFn_anyF (k := 0) (g := ceF1) (checkBmFn_anyF (k := 1) (g := ceF2' false) k_2_16_0_0_2_1_3_0_ff (fun _ => k_2_16_0_0_2_1_3_0_ft)) (fun _ => k_2_16_0_0_2_1_3_0_t)) k_2_16_0_0_2_1_3_1 k_2_16_0_0_2_1_3_2 k_2_16_0_0_2_1_3_3)) (checkBody_imp_P0123 (checkBm_imp_Body (checkBmFn_anyF (k := 0) (g := ceF1) (checkBmFn_anyF (k := 1) (g := ceF2' false) (checkBmFn_anyF (k := 2) (g := ceF3 false false) (checkBmFn_anyF (k := 3) (g := ceF4 false false false) k_2_16_0_0_2_2_0_0_ffff (fun _ => k_2_16_0_0_2_2_0_0_ffft)) (fun _ => k_2_16_0_0_2_2_0_0_fft)) (fun _ => (checkBmFn_anyF (k := 2) (g := ceF3 false true) k_2_16_0_0_2_2_0_0_ftf (fun _ => (checkBmFn_anyF (k := 3) (g := ceF4 false true true) k_2_16_0_0_2_2_0_0_fttf (fun _ => k_2_16_0_0_2_2_0_0_fttt)))))) (fun _ => (checkBmFn_anyF (k := 1) (g := ceF2' true) k_2_16_0_0_2_2_0_0_tf (fun _ => (checkBmFn_anyF (k := 2) (g := ceF3 true true) k_2_16_0_0_2_2_0_0_ttf (fun _ => k_2_16_0_0_2_2_0_0_ttt)))))) k_2_16_0_0_2_2_0_1 k_2_16_0_0_2_2_0_2 k_2_16_0_0_2_2_0_3) k_2_16_0_0_2_2_1 (checkBm_imp_Body (checkBmFn_anyF (k := 0) (g := ceF1) (checkBmFn_anyF (k := 1) (g := ceF2' false) (checkBmFn_anyF (k := 2) (g := ceF3 false false) k_2_16_0_0_2_2_2_0_fff (fun _ => k_2_16_0_0_2_2_2_0_fft)) (fun _ => (checkBmFn_anyF (k := 2) (g := ceF3 false true) k_2_16_0_0_2_2_2_0_ftf (fun _ => k_2_16_0_0_2_2_2_0_ftt)))) (fun _ => k_2_16_0_0_2_2_2_0_t)) k_2_16_0_0_2_2_2_1 k_2_16_0_0_2_2_2_2 k_2_16_0_0_2_2_2_3) (checkBm_imp_Body (checkBmFn_anyF (k := 0) (g := ceF1) (checkBmFn_anyF (k := 1) (g := ceF2' false) k_2_16_0_0_2_2_3_0_ff (fun _ => (checkBmFn_anyF (k := 2) (g := ceF3 false true) k_2_16_0_0_2_2_3_0_ftf (fun _ => k_2_16_0_0_2_2_3_0_ftt)))) (fun _ => (checkBmFn_anyF (k := 1) (g := ceF2' true) k_2_16_0_0_2_2_3_0_tf (fun _ => (checkBmFn_anyF (k := 2) (g := ceF3 true true) k_2_16_0_0_2_2_3_0_ttf (fun _ => k_2_16_0_0_2_2_3_0_ttt)))))) (checkBmFn_anyF (k := 0) (g := ceF1) k_2_16_0_0_2_2_3_1_f (fun _ => k_2_16_0_0_2_2_3_1_t)) (checkBmFn_anyF (k := 0) (g := ceF1) k_2_16_0_0_2_2_3_2_f (fun _ => k_2_16_0_0_2_2_3_2_t)) k_2_16_0_0_2_2_3_3)) (checkBody_imp_P0123 (checkBm_imp_Body (checkBmFn_anyF (k := 0) (g := ceF1) k_2_16_0_0_2_3_0_0_f (fun _ => k_2_16_0_0_2_3_0_0_t)) k_2_16_0_0_2_3_0_1 k_2_16_0_0_2_3_0_2 k_2_16_0_0_2_3_0_3) (checkBm_imp_Body (checkBmFn_anyF (k := 0) (g := ceF1) (checkBmFn_anyF (k := 1) (g := ceF2' false) k_2_16_0_0_2_3_1_0_ff (fun _ => k_2_16_0_0_2_3_1_0_ft)) (fun _ => k_2_16_0_0_2_3_1_0_t)) k_2_16_0_0_2_3_1_1 k_2_16_0_0_2_3_1_2 k_2_16_0_0_2_3_1_3) (checkBm_imp_Body (checkBmFn_anyF (k := 0) (g := ceF1) (checkBmFn_anyF (k := 1) (g := ceF2' false) k_2_16_0_0_2_3_2_0_ff (fun _ => (checkBmFn_anyF (k := 2) (g := ceF3 false true) k_2_16_0_0_2_3_2_0_ftf (fun _ => k_2_16_0_0_2_3_2_0_ftt)))) (fun _ => (checkBmFn_anyF (k := 1) (g := ceF2' true) k_2_16_0_0_2_3_2_0_tf (fun _ => (checkBmFn_anyF (k := 2) (g := ceF3 true true) k_2_16_0_0_2_3_2_0_ttf (fun _ => k_2_16_0_0_2_3_2_0_ttt)))))) (checkBmFn_anyF (k := 0) (g := ceF1) k_2_16_0_0_2_3_2_1_f (fun _ => k_2_16_0_0_2_3_2_1_t)) (checkBmFn_anyF (k := 0) (g := ceF1) k_2_16_0_0_2_3_2_2_f (fun _ => k_2_16_0_0_2_3_2_2_t)) k_2_16_0_0_2_3_2_3) (checkBm_imp_Body (checkBmFn_anyF (k := 0) (g := ceF1) k_2_16_0_0_2_3_3_0_f (fun _ => k_2_16_0_0_2_3_3_0_t)) (checkBmFn_anyF (k := 0) (g := ceF1) k_2_16_0_0_2_3_3_1_f (fun _ => k_2_16_0_0_2_3_3_1_t)) (checkBmFn_anyF (k := 0) (g := ceF1) k_2_16_0_0_2_3_3_2_f (fun _ => k_2_16_0_0_2_3_3_2_t)) k_2_16_0_0_2_3_3_3))) (checkP0123_imp_P012 (checkBody_imp_P0123 k_2_16_0_0_3_0_0 (checkBm_imp_Body (checkBmFn_anyF (k := 0) (g := ceF1) (checkBmFn_anyF (k := 1) (g := ceF2' false) k_2_16_0_0_3_0_1_0_ff (fun _ => (checkBmFn_anyF (k := 2) (g := ceF3 false true) k_2_16_0_0_3_0_1_0_ftf (fun _ => k_2_16_0_0_3_0_1_0_ftt)))) (fun _ => (checkBmFn_anyF (k := 1) (g := ceF2' true) k_2_16_0_0_3_0_1_0_tf (fun _ => (checkBmFn_anyF (k := 2) (g := ceF3 true true) k_2_16_0_0_3_0_1_0_ttf (fun _ => k_2_16_0_0_3_0_1_0_ttt)))))) k_2_16_0_0_3_0_1_1 k_2_16_0_0_3_0_1_2 k_2_16_0_0_3_0_1_3) (checkBm_imp_Body (checkBmFn_anyF (k := 0) (g := ceF1) (checkBmFn_anyF (k := 1) (g := ceF2' false) k_2_16_0_0_3_0_2_0_ff (fun _ => (checkBmFn_anyF (k := 2) (g := ceF3 false true) k_2_16_0_0_3_0_2_0_ftf (fun _ => k_2_16_0_0_3_0_2_0_ftt)))) (fun _ => k_2_16_0_0_3_0_2_0_t)) (checkBmFn_anyF (k := 0) (g := ceF1) k_2_16_0_0_3_0_2_1_f (fun _ => k_2_16_0_0_3_0_2_1_t)) (checkBmFn_anyF (k := 0) (g := ceF1) k_2_16_0_0_3_0_2_2_f (fun _ => k_2_16_0_0_3_0_2_2_t)) k_2_16_0_0_3_0_2_3) (checkBm_imp_Body (checkBmFn_anyF (k := 0) (g := ceF1) (checkBmFn_anyF (k := 1) (g := ceF2' false) k_2_16_0_0_3_0_3_0_ff (fun _ => k_2_16_0_0_3_0_3_0_ft)) (fun _ => k_2_16_0_0_3_0_3_0_t)) (checkBmFn_anyF (k := 0) (g := ceF1) (checkBmFn_anyF (k := 1) (g := ceF2' false) k_2_16_0_0_3_0_3_1_ff (fun _ => k_2_16_0_0_3_0_3_1_ft)) (fun _ => k_2_16_0_0_3_0_3_1_t)) (checkBmFn_anyF (k := 0) (g := ceF1) (checkBmFn_anyF (k := 1) (g := ceF2' false) (checkBmFn_anyF (k := 2) (g := ceF3 false false) k_2_16_0_0_3_0_3_2_fff (fun _ => k_2_16_0_0_3_0_3_2_fft)) (fun _ => k_2_16_0_0_3_0_3_2_ft)) (fun _ => k_2_16_0_0_3_0_3_2_t)) k_2_16_0_0_3_0_3_3)) (checkBody_imp_P0123 (checkBm_imp_Body (checkBmFn_anyF (k := 0) (g := ceF1) (checkBmFn_anyF (k := 1) (g := ceF2' false) k_2_16_0_0_3_1_0_0_ff (fun _ => (checkBmFn_anyF (k := 2) (g := ceF3 false true) k_2_16_0_0_3_1_0_0_ftf (fun _ => k_2_16_0_0_3_1_0_0_ftt)))) (fun _ => (checkBmFn_anyF (k := 1) (g := ceF2' true) k_2_16_0_0_3_1_0_0_tf (fun _ => k_2_16_0_0_3_1_0_0_tt)))) k_2_16_0_0_3_1_0_1 k_2_16_0_0_3_1_0_2 k_2_16_0_0_3_1_0_3) k_2_16_0_0_3_1_1 (checkBm_imp_Body (checkBmFn_anyF (k := 0) (g := ceF1) (checkBmFn_anyF (k := 1) (g := ceF2' false) k_2_16_0_0_3_1_2_0_ff (fun _ => k_2_16_0_0_3_1_2_0_ft)) (fun _ => k_2_16_0_0_3_1_2_0_t)) k_2_16_0_0_3_1_2_1 k_2_16_0_0_3_1_2_2 k_2_16_0_0_3_1_2_3) (checkBm_imp_Body (checkBmFn_anyF (k := 0) (g := ceF1) (checkBmFn_anyF (k := 1) (g := ceF2' false) k_2_16_0_0_3_1_3_0_ff (fun _ => k_2_16_0_0_3_1_3_0_ft)) (fun _ => (checkBmFn_anyF (k := 1) (g := ceF2' true) k_2_16_0_0_3_1_3_0_tf (fun _ => k_2_16_0_0_3_1_3_0_tt)))) k_2_16_0_0_3_1_3_1 k_2_16_0_0_3_1_3_2 k_2_16_0_0_3_1_3_3)) (checkBody_imp_P0123 (checkBm_imp_Body (checkBmFn_anyF (k := 0) (g := ceF1) k_2_16_0_0_3_2_0_0_f (fun _ => k_2_16_0_0_3_2_0_0_t)) k_2_16_0_0_3_2_0_1 k_2_16_0_0_3_2_0_2 k_2_16_0_0_3_2_0_3) (checkBm_imp_Body (checkBmFn_anyF (k := 0) (g := ceF1) (checkBmFn_anyF (k := 1) (g := ceF2' false) k_2_16_0_0_3_2_1_0_ff (fun _ => k_2_16_0_0_3_2_1_0_ft)) (fun _ => k_2_16_0_0_3_2_1_0_t)) k_2_16_0_0_3_2_1_1 k_2_16_0_0_3_2_1_2 k_2_16_0_0_3_2_1_3) (checkBm_imp_Body (checkBmFn_anyF (k := 0) (g := ceF1) (checkBmFn_anyF (k := 1) (g := ceF2' false) k_2_16_0_0_3_2_2_0_ff (fun _ => (checkBmFn_anyF (k := 2) (g := ceF3 false true) k_2_16_0_0_3_2_2_0_ftf (fun _ => k_2_16_0_0_3_2_2_0_ftt)))) (fun _ => (checkBmFn_anyF (k := 1) (g := ceF2' true) k_2_16_0_0_3_2_2_0_tf (fun _ => (checkBmFn_anyF (k := 2) (g := ceF3 true true) k_2_16_0_0_3_2_2_0_ttf (fun _ => k_2_16_0_0_3_2_2_0_ttt)))))) (checkBmFn_anyF (k := 0) (g := ceF1) k_2_16_0_0_3_2_2_1_f (fun _ => k_2_16_0_0_3_2_2_1_t)) (checkBmFn_anyF (k := 0) (g := ceF1) k_2_16_0_0_3_2_2_2_f (fun _ => k_2_16_0_0_3_2_2_2_t)) k_2_16_0_0_3_2_2_3) (checkBm_imp_Body (checkBmFn_anyF (k := 0) (g := ceF1) k_2_16_0_0_3_2_3_0_f (fun _ => k_2_16_0_0_3_2_3_0_t)) (checkBmFn_anyF (k := 0) (g := ceF1) k_2_16_0_0_3_2_3_1_f (fun _ => k_2_16_0_0_3_2_3_1_t)) (checkBmFn_anyF (k := 0) (g := ceF1) k_2_16_0_0_3_2_3_2_f (fun _ => k_2_16_0_0_3_2_3_2_t)) k_2_16_0_0_3_2_3_3)) (checkBody_imp_P0123 (checkBm_imp_Body k_2_16_0_0_3_3_0_0 k_2_16_0_0_3_3_0_1 k_2_16_0_0_3_3_0_2 k_2_16_0_0_3_3_0_3) (checkBm_imp_Body (checkBmFn_anyF (k := 0) (g := ceF1) k_2_16_0_0_3_3_1_0_f (fun _ => k_2_16_0_0_3_3_1_0_t)) k_2_16_0_0_3_3_1_1 k_2_16_0_0_3_3_1_2 k_2_16_0_0_3_3_1_3) (checkBm_imp_Body (checkBmFn_anyF (k := 0) (g := ceF1) k_2_16_0_0_3_3_2_0_f (fun _ => k_2_16_0_0_3_3_2_0_t)) k_2_16_0_0_3_3_2_1 k_2_16_0_0_3_3_2_2 k_2_16_0_0_3_3_2_3) (checkBm_imp_Body k_2_16_0_0_3_3_3_0 k_2_16_0_0_3_3_3_1 k_2_16_0_0_3_3_3_2 k_2_16_0_0_3_3_3_3))))
  have ht_1 : cm01 2 21 1 0 = false := (checkP012_imp_cm01 (checkP0123_imp_P012 k_2_21_1_0_0_0 k_2_21_1_0_0_1 k_2_21_1_0_0_2 k_2_21_1_0_0_3) k_2_21_1_0_1 k_2_21_1_0_2 k_2_21_1_0_3)
  have ht_2 : cm01 2 21 1 1 = false := k_2_21_1_1
  have ht_3 : cm01 4 8 1 1 = false := k_4_8_1_1
  have ht_4 : cm01 4 17 1 2 = false := k_4_17_1_2
  have ht_5 : cm01 4 21 2 0 = false := (checkP012_imp_cm01 (checkP0123_imp_P012 k_4_21_2_0_0_0 k_4_21_2_0_0_1 (checkBody_imp_P0123 k_4_21_2_0_0_2_0 k_4_21_2_0_0_2_1 k_4_21_2_0_0_2_2 k_4_21_2_0_0_2_3) k_4_21_2_0_0_3) k_4_21_2_0_1 k_4_21_2_0_2 k_4_21_2_0_3)
  have ht_6 : cm01 4 25 1 2 = false := k_4_25_1_2
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.subL1, List.all_cons, List.all_nil, Bool.and_true, ht_0, ht_1, ht_2, ht_3, ht_4, ht_5, ht_6]
  rfl
end E19H4H2_L_1_1_1

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := E19H4H2_L_1_1_1.leaf_ok
