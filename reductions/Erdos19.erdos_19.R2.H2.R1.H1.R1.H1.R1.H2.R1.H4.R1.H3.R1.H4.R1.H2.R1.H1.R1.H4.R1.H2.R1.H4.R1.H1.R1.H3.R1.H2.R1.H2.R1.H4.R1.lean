import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1

open private Point Block Space large pairDegree largeDegree quadDegree
  QuadFrame QuadCore QuadCore.subset QuadCore.vertexBudget QuadCore.upper QuadCore.noAbsorption CanAbsorb
  QuadFrame.budget QuadFrame.hasQuad QuadFrame.linear
  QuadFrame.maxSize QuadFrame.fullSupport QuadFrame.vertexBudget
  QuadFrame.cover QuadFrame.minSize QuadFrame.enoughLarge
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B S I Entry Assign Pairs Triples PairDegree Paint Proper Linear pd td
  Valid ti ai ac tc pc used remaining rdeg phi phi2 cblk csz balScore nb cover
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private a1a0_Y5 a1a0_F4 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
open private c2 b2n pow2 bit minN maxN pop3 pop5 and3 or3 diff3 sub3 and5 or9 disj9 maskToForb9 degW minC2Bal buW td0W tdMinW uYW mfW get13 dpF4_0_1 dpF4_0_2 dpF4_1_1 dpF4_1_2 dpF4_2_1 dpF4_2_2 dpF4_3_1 dpF4_3_2 dpF4_4_1 dpF4_4_2 dpF4_5_1 dpF4_5_2 dpF4_6_1 dpF4_6_2 dpF4 tblF4_0_1 tblF4_0_2 tblF4_1_1 tblF4_1_2 tblF4_2_1 tblF4_2_2 tblF4_3_1 tblF4_3_2 tblF4_4_1 tblF4_4_2 tblF4_5_1 tblF4_5_2 tblF4_6_1 tblF4_6_2 tblF4 b1Lim b2Lim UOpt UOpt.mk UOpt.u UOpt.na UOpt.uMin UOpt.uh UOpt.mt0 UOpt.pt UOpt.miss UOpt.pd UOpt.ru UOpt.nwHi UOpt.mtSlack UOpt.f2 UOpt.f3 UOpt.f4 EOpt EOpt.mk EOpt.p EOpt.r EOpt.nw EOpt.ma EOpt.ba EOpt.minNa EOpt.minPd EOpt.minRu EOpt.minF2 EOpt.minF3 EOpt.minF4 EOpt.maxRy EOpt.maxPt EOpt.maxUh EOpt.maxMt EOpt.uOr EOpt.us SMin5 SMin5.mk SMin5.m0 SMin5.m1 SMin5.m2 SMin5.m3 SMin5.m4 minOpt5Go minOpt5 addSMin5 sup3 buildUs packEOpt tryEOpt buildEOpts anyRange checkC3Ex checkNy5Leaf soloYCnt checkULeaf checkELeaf checkEw checkEwTree checkPair checkPairs B1_1 B1_2 B1_3 B1_4 G1 B2_1 B2_2 B2_3 B2_4 G2 B3_1 B3_2 B3_3 B3_4 G3 B4_1 B4_2 B4_3 B4_4 G4 canon65List allRange dpF4Le99Ok dpF4StepOk tblF4Ok tblF4AntiOk b12LimOk canon65Ok DpNy2Ok
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1


namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
open E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H3_H2

private structure Ny2DecideSound : Prop where
  tblF4_anti (hDp : DpNy2Ok) {y1 y2 csz3 totY R1 R2 : Nat}
      (hy12 : y1 ≤ y2) (hy2 : y2 ≤ 6) (hcsz : 1 ≤ csz3 ∧ csz3 ≤ 2) (htotY : totY ≤ 24)
      (hR12 : R1 ≤ R2) (hR2 : R2 ≤ 12) :
      tblF4 y2 csz3 totY R2 ≤ tblF4 y1 csz3 totY R1
  tblF4_le_dp (hDp : DpNy2Ok) {yHi csz3 totY Rmax R : Nat}
      (hyHi : yHi ≤ 6) (hcsz : 1 ≤ csz3 ∧ csz3 ≤ 2) (htotY : totY ≤ 24)
      (hRmax : Rmax ≤ 12) (hR : R ≤ Rmax) :
      tblF4 yHi csz3 totY Rmax ≤ dpF4 yHi csz3 4 totY R
  b12_le (hDp : DpNy2Ok) {csz3 c2B P eAY pdA : Nat}
      (hcsz : 1 ≤ csz3 ∧ csz3 ≤ 2) (hc2B : c2B ≤ 6) (hP : P ≤ 16)
      (heAY : 1 ≤ eAY ∧ eAY ≤ 15) (h24 : P + 2 * eAY ≤ 24)
      (hpdA : pdA ≤ 72) (hsp : 15 + pdA + 2 * eAY ≤ 72)
      (hRm : 4 ≤ minN (minN 13 ((126 - (15 + pdA + 2 * eAY)) / 6) - 3 - (csz3 - 1)) (4 * (csz3 + 1)))
      (h15 : c2B + tblF4 6 csz3 (24 - P - 2 * eAY) (minN (minN 13 ((126 - (15 + pdA + 2 * eAY)) / 6) - 3 - (csz3 - 1)) (4 * (csz3 + 1))) + eAY ≤ 15) :
      pdA + (20 - P) ≤ b1Lim csz3 c2B ∧ pdA + 2 * (20 - P) ≤ b2Lim csz3 c2B
  dpF4_sum4 (hDp : DpNy2Ok) {yHi csz3 : Nat}
      (hyHi : yHi ≤ 6) (hcsz : 1 ≤ csz3 ∧ csz3 ≤ 2)
      {y0 y1 y2 y3 k0 k1 k2 k3 : Nat}
      (hy0 : y0 ≤ yHi) (hy1 : y1 ≤ yHi) (hy2 : y2 ≤ yHi) (hy3 : y3 ≤ yHi)
      (hk0 : 1 ≤ k0 ∧ k0 ≤ csz3 + 1) (hk1 : 1 ≤ k1 ∧ k1 ≤ csz3 + 1)
      (hk2 : 1 ≤ k2 ∧ k2 ≤ csz3 + 1) (hk3 : 1 ≤ k3 ∧ k3 ≤ csz3 + 1)
      (h11_0 : 3 * k0 + (6 - y0) ≤ 11) (h4_0 : y0 ≤ 4 * k0)
      (h11_1 : 3 * k1 + (6 - y1) ≤ 11) (h4_1 : y1 ≤ 4 * k1)
      (h11_2 : 3 * k2 + (6 - y2) ≤ 11) (h4_2 : y2 ≤ 4 * k2)
      (h11_3 : 3 * k3 + (6 - y3) ≤ 11) (h4_3 : y3 ≤ 4 * k3) :
      dpF4 yHi csz3 4 (y0 + y1 + y2 + y3) (k0 + k1 + k2 + k3) ≤
        minC2Bal k0 y0 + minC2Bal k1 y1 + minC2Bal k2 y2 + minC2Bal k3 y3
  mem_sup3 {bu u : Nat} (hbu : bu < 8) (hu : u < 8) (hsub : sub3 bu u = true) :
      u ∈ sup3 bu
  buildUs_go_mem {w csz3 ew_w ba maxF4 bu td0 uY cap p r : Nat}
      {us : List Nat} {acc : List UOpt} {u : Nat} (hu : u ∈ us)
      (hna : maxN (ba + p + (if csz3 == 1 && bit (diff3 u bu) 2 then 1 else 0)) (2 * (pop3 u + mfW w p) + r - 11) ≤ cap - r)
      (huh : pop3 u + mfW w p ≤ minN 7 (minN (maxF4 + pop3 u) ((11 - r + (cap - r)) / 2)))
      (hp0 : p = 0 → ew_w ≤ minN 6 (minN (cap - ba - (if csz3 == 1 && bit (diff3 u bu) 2 then 1 else 0)) ((11 + cap - 2 * (pop3 u + mfW w p)) / 2))) :
      let nw := r - ew_w; let ma := cap - r; let mfF4 := mfW w p
      let pu := pop3 u; let uMin := pu + mfF4; let miss := diff3 u bu
      let forcedA := if csz3 == 1 && bit miss 2 then 1 else 0
      let na := maxN (ba + p + forcedA) (2 * uMin + r - 11)
      let uh := minN 7 (minN (maxF4 + pu) ((11 - r + ma) / 2))
      let mtCap := (if w == 0 then 2 else 4) - p
      let mtRaw := 11 - r - uMin - td0
      let mt0 := minN mtCap mtRaw; let pt := (11 + r + ma) / 2
      let pd := r + na + nw + p; let ru := r + uMin + nw
      let f2 := r + na + 2 * nw; let f3 := pd + 4 - p; let f4 := pd + 8 - 2 * p
      let rCapU := minN 6 (minN (cap - ba - forcedA) ((11 + cap - 2 * uMin) / 2))
      let nwHi := if p == 0 then minN (6 - uY) (rCapU - ew_w) else nw
      let mtSlack := if p == 0 then minN nwHi (mtRaw - mtCap) else 0
      (UOpt.mk u na uMin uh mt0 pt miss pd ru nwHi mtSlack f2 f3 f4) ∈
        buildUs.go w csz3 ew_w ba maxF4 bu td0 uY cap p r nw ma mfF4 us acc
  packEOpt_spec {p r nw ma ba : Nat} {us : List UOpt} {u : UOpt} (hu : u ∈ us) :
      ∃ eo : EOpt, packEOpt p r nw ma ba us = some eo ∧
        (EOpt.p eo) = p ∧ (EOpt.r eo) = r ∧ (EOpt.nw eo) = nw ∧ (EOpt.ma eo) = ma ∧ (EOpt.ba eo) = ba ∧ (EOpt.us eo) = us ∧
        (EOpt.minNa eo) ≤ (UOpt.na u) ∧ (EOpt.minPd eo) ≤ (UOpt.pd u) ∧ (EOpt.minRu eo) ≤ (UOpt.ru u) ∧
        (EOpt.minF2 eo) ≤ (UOpt.f2 u) ∧ (EOpt.minF3 eo) ≤ (UOpt.f3 u) ∧ (EOpt.minF4 eo) ≤ (UOpt.f4 u) ∧
        (if Nat.ble 2 (pop3 (UOpt.u u)) then (UOpt.nwHi u) else 0) ≤ (EOpt.maxRy eo) ∧
        (UOpt.pt u) ≤ (EOpt.maxPt eo) ∧ (UOpt.uh u) ≤ (EOpt.maxUh eo) ∧ (UOpt.mt0 u) ≤ (EOpt.maxMt eo) ∧
        sub3 (UOpt.u u) (EOpt.uOr eo) = true
  checkEwTree_false_of_pair {m1 m2 csz3 ew : Nat}
      (hp : checkPair m1 m2 = false) (hcsz : csz3 = 1 ∨ csz3 = 2)
      (hew_lt : ew < 512) (hdisj : disj9 ew (or9 (maskToForb9 m1) (maskToForb9 m2)) = true) :
      checkEw m1 m2 csz3 ew = false
  canon_checkPair (hDp : DpNy2Ok) (hG1 : G1) (hG2 : G2) (hG3 : G3) (hG4 : G4)
      {m1 m2 : Nat} (hm1 : m1 < 32) (hm2 : m2 < 32)
      (hb1 : bit m1 1 = false) (hb2 : bit m2 2 = false)
      (h1_34 : pop5 (and5 m1 24) ≤ 1) (h2_34 : pop5 (and5 m2 24) ≤ 1)
      (h1_4 : pop5 m1 ≤ 4) (h2_4 : pop5 m2 ≤ 4)
      (h12 : pop5 (and5 m1 m2) ≤ 1) (hle : pop5 m1 ≤ pop5 m2) (h1_4f : bit m1 4 = false) :
      checkPair m1 m2 = false
  checkC3Ex_sound {csz3 yHi mci totY c2B eAY eAY_u3 need kE2_tc nY5 yRem mT ex0 ex1 sumMtEff mc y5TriCap tdU3Yrem yRemBase c3Ex : Nat}
      (hc3Lo : (if csz3 == 1 then 0 else 1) ≤ c3Ex)
      (hc3Hi : c3Ex ≤ (if csz3 == 1 then 0 else maxN 1 (minN 4 kE2_tc)))
      (hbody :
        let Rmax := minN (mT - 3 - ex0 - ex1 - c3Ex) (minN ((totY + sumMtEff) / 3) (4 * mc))
        let y5Cap := if eAY == c2 nY5 then minN Rmax y5TriCap else y5TriCap
        4 ≤ Rmax ∧
        (y5Cap < totY → minC2Bal Rmax (totY - y5Cap) ≤ c2 yRem) ∧
        yRemBase + (totY - y5Cap) + tdU3Yrem ≤ 11 * yRem ∧
        c2B + tblF4 yHi csz3 totY Rmax + eAY + eAY_u3 +
          (if Nat.blt 0 c3Ex && Nat.blt 0 kE2_tc then minC2Bal c3Ex kE2_tc else 0) + need ≤ 15) :
      checkC3Ex csz3 yHi mci totY c2B eAY eAY_u3 need kE2_tc nY5 yRem mT ex0 ex1 sumMtEff mc y5TriCap tdU3Yrem yRemBase = true
  checkNy5Leaf_sound {csz3 t1m t2m c2B P eRYW_p ruA sumMt sumMtSlack wAvailU3 w012U3Cap
      ex0 ex1 pdA s034Cap nY5Mask : Nat}
      {o0 o1 o2 o3 o4 : EOpt} {u0 u1 u2 u3 u4 : UOpt} {ch0 ch1 ch2 ch3 ch4 cov0 cov1 cov2 : Nat}
      {nY5 kE0 kE1 kE2 s0 kETc eAY : Nat}
      (hnY5 : 2 ≤ nY5 ∧ nY5 ≤ 6) (hbit : bit nY5Mask nY5 = true)
      (h72_0 : 15 + pdA + 2 * ((nY5 + 1) / 2) ≤ 72)
      (heAYMax : (nY5 + 1) / 2 ≤ c2 nY5 - c2 (t1m - (6 - nY5)) - c2 (t2m - (6 - nY5)))
      (hkLo : maxN (t1m - (6 - nY5)) (cov0 - (6 - nY5)) + maxN (t2m - (6 - nY5)) (cov1 - (6 - nY5)) + (cov2 - (6 - nY5)) ≤ nY5)
      (hkE0 : maxN (t1m - (6 - nY5)) (cov0 - (6 - nY5)) ≤ kE0 ∧ kE0 ≤ nY5)
      (hkE1 : maxN (t2m - (6 - nY5)) (cov1 - (6 - nY5)) ≤ kE1 ∧ kE1 ≤ nY5 - kE0)
      (hkE2 : cov2 - (6 - nY5) ≤ kE2 ∧ kE2 ≤ nY5 - kE0 - kE1)
      (hbody :
        let mci := csz3 - 1; let mc := csz3 + 1; let yRem := 6 - nY5
        let eAYLo := (nY5 + 1) / 2; let b1Y5 := t1m - yRem; let b2Y5 := t2m - yRem
        let minKETc := b1Y5 + b2Y5; let eAYMax := c2 nY5 - c2 b1Y5 - c2 b2Y5
        let cov2' := maxN cov2 kE2; let kE := kE0 + kE1 + kE2; let n0 := nY5 - kE
        let capN0 (u : UOpt) : Nat := if (UOpt.u u) == 7 then minN n0 (UOpt.nwHi u) else 0
        let capTot (u : UOpt) : Nat :=
          if (UOpt.u u) == 7 then minN nY5 (UOpt.nwHi u) else if (UOpt.u u) == 6 then minN kE0 (UOpt.nwHi u)
          else if (UOpt.u u) == 5 then minN kE1 (UOpt.nwHi u) else if (UOpt.u u) == 3 then minN kE2 (UOpt.nwHi u) else 0
        let cn0 := capN0 u0; let cn1 := capN0 u1; let cn2 := capN0 u2; let cn3 := capN0 u3; let cn4 := capN0 u4
        let ct0 := capTot u0; let ct1 := capTot u1; let ct2 := capTot u2; let ct3 := capTot u3; let ct4 := capTot u4
        let ryN0P := (if Nat.blt 0 (EOpt.p o0) then cn0 else 0) + (if Nat.blt 0 (EOpt.p o1) then cn1 else 0) +
                     (if Nat.blt 0 (EOpt.p o2) then cn2 else 0) + (if Nat.blt 0 (EOpt.p o3) then cn3 else 0) + (if Nat.blt 0 (EOpt.p o4) then cn4 else 0)
        let ryTotP := (if Nat.blt 0 (EOpt.p o0) then ct0 else 0) + (if Nat.blt 0 (EOpt.p o1) then ct1 else 0) +
                      (if Nat.blt 0 (EOpt.p o2) then ct2 else 0) + (if Nat.blt 0 (EOpt.p o3) then ct3 else 0) + (if Nat.blt 0 (EOpt.p o4) then ct4 else 0)
        let ryN0_012 := (if (EOpt.p o0) == 0 then cn0 else 0) + (if (EOpt.p o1) == 0 then cn1 else 0) + (if (EOpt.p o2) == 0 then cn2 else 0)
        let ryN0_34 := (if (EOpt.p o3) == 0 then cn3 else 0) + (if (EOpt.p o4) == 0 then cn4 else 0)
        let ryTot_012 := (if (EOpt.p o0) == 0 then ct0 else 0) + (if (EOpt.p o1) == 0 then ct1 else 0) + (if (EOpt.p o2) == 0 then ct2 else 0)
        let ryTot_34 := (if (EOpt.p o3) == 0 then ct3 else 0) + (if (EOpt.p o4) == 0 then ct4 else 0)
        let ch012 := (if (EOpt.p o0) == 0 then minN ct0 ch0 else 0) + (if (EOpt.p o1) == 0 then minN ct1 ch1 else 0) + (if (EOpt.p o2) == 0 then minN ct2 ch2 else 0)
        let ch34 := (if (EOpt.p o3) == 0 then minN ct3 ch3 else 0) + (if (EOpt.p o4) == 0 then minN ct4 ch4 else 0)
        let ryN0_0 := ryN0_012 + minN ryN0_34 s034Cap
        let ryTot_0 := ryTot_012 + minN ryTot_34 s034Cap
        let cheapCap := ch012 + minN ch34 s034Cap
        let s0Hi := ryTot_0
        let needN0 := 4 * n0 - ryN0P - minN s0 ryN0_0
        let need := maxN needN0 (4 * nY5 - ryTotP - s0)
        let minZ0 := (needN0 + 1) / 2
        let minZ := maxN minZ0 ((need + 2) / 3)
        let zNoZ0 := if kE == 0 then 0 else (need + minN 3 kE - 1) / minN 3 kE
        let u3YremMin := maxN (maxN (3 * minZ0) (2 * minZ)) (if needN0 == 0 && Nat.blt 0 need then minN 3 (2 * zNoZ0) else 0)
        let u3Y := maxN (cov0 + cov1 + cov2') (kE + u3YremMin)
        let s0ExPd := s0 - cheapCap
        let sumMtEff := sumMt - (s0 - sumMtSlack)
        let nPosP := b2n (Nat.blt 0 (EOpt.p o0)) + b2n (Nat.blt 0 (EOpt.p o1)) + b2n (Nat.blt 0 (EOpt.p o2)) + b2n (Nat.blt 0 (EOpt.p o3)) + b2n (Nat.blt 0 (EOpt.p o4))
        let sumAcRem := maxN (4 * minZ0 + needN0) (2 * minZ + need)
        let maxTc0 := if ex0 == 1 then kE0 else minN kE0 (t1m + 1)
        let maxTc1 := if ex1 == 1 then kE1 else minN kE1 (t2m + 1)
        let maxTc2 := if csz3 == 1 then 0 else kE2
        let maxKETcRaw := maxTc0 + maxTc1 + maxTc2
        let needP := 5 - nY5
        let maxKETc := if Nat.blt 0 needP then minN maxKETcRaw (P / needP) else maxKETcRaw
        let eAYIs3 := if csz3 == 1 then (cov2' - w012U3Cap + 1) / 2 else 0
        let ryTotPEff := if Nat.blt 0 needP then minN ryTotP (nPosP * nY5 - needP * kETc) else ryTotP
        let needK := maxN need (4 * nY5 - ryTotPEff - s0)
        let ruTot := 40 + ruA + 2 * s0 + u3Y + 2 * needK
        let kEPc := kE - kETc
        let exAc0 := if csz3 == 1 then kE0 + kE1 - kETc + cov2' else kEPc
        let exAc1 := if ex0 == 0 then maxN exAc0 ((cov0 - (t1m + 1)) + (if csz3 == 1 then cov2' else 0)) else exAc0
        let exAcU3 := if ex1 == 0 then maxN exAc1 ((cov1 - (t2m + 1)) + (if csz3 == 1 then cov2' else 0)) else exAc1
        let kE2Tc := kETc - maxTc0 - maxTc1
        let yHi := 6 - kETc
        let eAYU3 := maxN eAYIs3 ((exAcU3 - wAvailU3 + 1) / 2)
        let eAYTop := minN eAYMax ((24 - P) / 2)
        let tdU3Yrem := (t1m - kE0) + (t2m - kE1)
        let yRemBase := (yRem + needK) + (4 * yRem + (u3Y - kE))
        let sumAcY := maxN (P + 2 * eAY + exAcU3) (maxN (2 * eAY + kEPc) (4 * kE + 2 * n0) + sumAcRem)
        let sp := 15 + pdA + 2 * s0 + s0ExPd + 2 * needK + (sumAcY - P)
        let totY := 24 - P - 2 * eAY
        let spEv := ((sp + 1) / 2) * 2
        let mT := minN 13 (minN ((126 - spEv) / 6) ((127 - ruTot) / 3))
        let y5TriCap := 4 * nY5 - maxN (2 * eAY) (4 * kETc + 3 * kEPc + 2 * n0)
        s0 ≤ s0Hi ∧ needN0 ≤ minN n0 2 * yRem ∧ need ≤ minN nY5 3 * yRem ∧
        u3Y ≤ kE + 3 * yRem ∧ 40 + ruA + 2 * s0 + u3Y + 2 * need ≤ 100 ∧
        minKETc ≤ kETc ∧ kETc ≤ maxKETc ∧ needK ≤ minN nY5 3 * yRem ∧ ruTot ≤ 100 ∧
        eAYLo ≤ eAY ∧ eAY ≤ eAYTop ∧
        4 * kETc + 3 * kEPc + 2 * n0 ≤ P + 2 * eAY ∧ sp ≤ 72 ∧
        eRYW_p + s0 + 2 * need + u3Y + t1m + t2m + kE2Tc + totY ≤ 36 ∧
        checkC3Ex csz3 yHi mci totY c2B eAY eAYU3 needK kE2Tc nY5 yRem mT ex0 ex1 sumMtEff mc y5TriCap tdU3Yrem yRemBase = true) :
      checkNy5Leaf csz3 t1m t2m c2B P eRYW_p ruA sumMt sumMtSlack wAvailU3 w012U3Cap
        ex0 ex1 pdA s034Cap nY5Mask o0 o1 o2 o3 o4 u0 u1 u2 u3 u4 ch0 ch1 ch2 ch3 ch4 cov0 cov1 cov2 = true
  checkULeaf_sound {m1 m2 csz3 ew t1m t2m c2B P eRYW_p uPdLim nY5Mask cov0 cov1 cov2 ex0 ex1 : Nat}
      {o0 o1 o2 o3 o4 : EOpt} {u0 u1 u2 u3 u4 : UOpt}
      (hex0 : ex0 = 0 ∨ ex0 = 1) (hex1 : ex1 = 0 ∨ ex1 = 1)
      (hcsz3_6 : csz3 = 1 → (EOpt.r o3) + (UOpt.na u3) + (EOpt.r o4) + (UOpt.na u4) ≤ 6)
      (hru100 : 40 + ((UOpt.ru u0) + (UOpt.ru u1) + (UOpt.ru u2) + (UOpt.ru u3) + (UOpt.ru u4)) + cov0 + cov1 + cov2 ≤ 100)
      (hrun :
        let ruA := (UOpt.ru u0) + (UOpt.ru u1) + (UOpt.ru u2) + (UOpt.ru u3) + (UOpt.ru u4)
        let sumMt := (UOpt.mt0 u0) + (UOpt.mt0 u1) + (UOpt.mt0 u2) + (UOpt.mt0 u3) + (UOpt.mt0 u4)
        let sumMtSlack := (UOpt.mtSlack u0) + (UOpt.mtSlack u1) + (UOpt.mtSlack u2) + (UOpt.mtSlack u3) + (UOpt.mtSlack u4)
        let rm0 := (EOpt.ma o0) - (EOpt.ba o0) - (EOpt.p o0); let rm1 := (EOpt.ma o1) - (EOpt.ba o1) - (EOpt.p o1); let rm2 := (EOpt.ma o2) - (EOpt.ba o2) - (EOpt.p o2)
        let rm3 := (EOpt.ma o3) - (EOpt.ba o3) - (EOpt.p o3); let rm4 := (EOpt.ma o4) - (EOpt.ba o4) - (EOpt.p o4)
        let wAvailU3 := rm0 + rm1 + rm2 + rm3 + rm4
        let w012U3Cap := (if bit (UOpt.u u0) 2 then minN 1 rm0 else 0) + (if bit (UOpt.u u1) 2 then minN 1 rm1 else 0) + (if bit (UOpt.u u2) 2 then minN 1 rm2 else 0)
        let fm := (if ex0 == 0 then 1 else 0) + (if ex1 == 0 then 2 else 0) + (if csz3 == 1 then 4 else 0)
        let fa0 := pop3 (and3 (UOpt.miss u0) fm); let fa1 := pop3 (and3 (UOpt.miss u1) fm); let fa2 := pop3 (and3 (UOpt.miss u2) fm)
        let fa3 := pop3 (and3 (UOpt.miss u3) fm); let fa4 := pop3 (and3 (UOpt.miss u4) fm)
        let na0 := maxN (UOpt.na u0) ((EOpt.ba o0) + (EOpt.p o0) + fa0); let na1 := maxN (UOpt.na u1) ((EOpt.ba o1) + (EOpt.p o1) + fa1)
        let na2 := maxN (UOpt.na u2) ((EOpt.ba o2) + (EOpt.p o2) + fa2); let na3 := maxN (UOpt.na u3) ((EOpt.ba o3) + (EOpt.p o3) + fa3)
        let na4 := maxN (UOpt.na u4) ((EOpt.ba o4) + (EOpt.p o4) + fa4)
        let pdA := ((EOpt.r o0) + na0 + (EOpt.nw o0) + (EOpt.p o0)) + ((EOpt.r o1) + na1 + (EOpt.nw o1) + (EOpt.p o1)) + ((EOpt.r o2) + na2 + (EOpt.nw o2) + (EOpt.p o2)) +
                   ((EOpt.r o3) + na3 + (EOpt.nw o3) + (EOpt.p o3)) + ((EOpt.r o4) + na4 + (EOpt.nw o4) + (EOpt.p o4))
        let s034Cap := if csz3 == 1 then 6 - ((EOpt.r o3) + na3 + (EOpt.r o4) + na4) else 99
        let chOf (o : EOpt) (u : UOpt) (fa : Nat) : Nat :=
          if (EOpt.p o) == 0 then minN (UOpt.nwHi u) ((11 + (EOpt.ba o) + fa) - (2 * (UOpt.uMin u) + (EOpt.r o))) else 0
        na0 ≤ (EOpt.ma o0) ∧ na1 ≤ (EOpt.ma o1) ∧ na2 ≤ (EOpt.ma o2) ∧ na3 ≤ (EOpt.ma o3) ∧ na4 ≤ (EOpt.ma o4) ∧
        pdA ≤ uPdLim ∧ (csz3 = 1 → (EOpt.r o3) + na3 + (EOpt.r o4) + na4 ≤ 6) ∧
        (0 < (EOpt.p o0) → (EOpt.nw o0) + (EOpt.p o0) + uYW m1 m2 0 + soloYCnt ew (and3 (UOpt.miss u0) fm) (and3 (UOpt.miss u1) fm) (and3 (UOpt.miss u2) fm) (and3 (UOpt.miss u3) fm) (and3 (UOpt.miss u4) fm) 0 ≤ 6) ∧
        (0 < (EOpt.p o1) → (EOpt.nw o1) + (EOpt.p o1) + uYW m1 m2 1 + soloYCnt ew (and3 (UOpt.miss u0) fm) (and3 (UOpt.miss u1) fm) (and3 (UOpt.miss u2) fm) (and3 (UOpt.miss u3) fm) (and3 (UOpt.miss u4) fm) 1 ≤ 6) ∧
        (0 < (EOpt.p o2) → (EOpt.nw o2) + (EOpt.p o2) + uYW m1 m2 2 + soloYCnt ew (and3 (UOpt.miss u0) fm) (and3 (UOpt.miss u1) fm) (and3 (UOpt.miss u2) fm) (and3 (UOpt.miss u3) fm) (and3 (UOpt.miss u4) fm) 2 ≤ 6) ∧
        (0 < (EOpt.p o3) → (EOpt.nw o3) + (EOpt.p o3) + uYW m1 m2 3 + soloYCnt ew (and3 (UOpt.miss u0) fm) (and3 (UOpt.miss u1) fm) (and3 (UOpt.miss u2) fm) (and3 (UOpt.miss u3) fm) (and3 (UOpt.miss u4) fm) 3 ≤ 6) ∧
        (0 < (EOpt.p o4) → (EOpt.nw o4) + (EOpt.p o4) + uYW m1 m2 4 + soloYCnt ew (and3 (UOpt.miss u0) fm) (and3 (UOpt.miss u1) fm) (and3 (UOpt.miss u2) fm) (and3 (UOpt.miss u3) fm) (and3 (UOpt.miss u4) fm) 4 ≤ 6) ∧
        checkNy5Leaf csz3 t1m t2m c2B P eRYW_p ruA sumMt sumMtSlack wAvailU3 w012U3Cap
          ex0 ex1 pdA s034Cap nY5Mask o0 o1 o2 o3 o4 u0 u1 u2 u3 u4
          (chOf o0 u0 fa0) (chOf o1 u1 fa1) (chOf o2 u2 fa2) (chOf o3 u3 fa3) (chOf o4 u4 fa4) cov0 cov1 cov2 = true) :
      checkULeaf m1 m2 csz3 ew t1m t2m c2B P eRYW_p uPdLim nY5Mask cov0 cov1 cov2 o0 o1 o2 o3 o4 u0 u1 u2 u3 u4 = true
  scanN_spec {csz3 t1m t2m c2B P eRYW_p sumMtHi pdLo ruLo : Nat}
      {o0 o1 o2 o3 o4 : EOpt} {nY5 eAY : Nat}
      (hn : 2 ≤ nY5 ∧ nY5 ≤ 6)
      (he :
        let yRem := 6 - nY5; let eAYLo := (nY5 + 1) / 2
        let b1Y5 := t1m - yRem; let b2Y5 := t2m - yRem
        let eAYHi := c2 nY5 - c2 b1Y5 - c2 b2Y5
        let ryPHi := (if Nat.blt 0 (EOpt.p o0) then minN nY5 (EOpt.maxRy o0) else 0) + (if Nat.blt 0 (EOpt.p o1) then minN nY5 (EOpt.maxRy o1) else 0) +
                     (if Nat.blt 0 (EOpt.p o2) then minN nY5 (EOpt.maxRy o2) else 0) + (if Nat.blt 0 (EOpt.p o3) then minN nY5 (EOpt.maxRy o3) else 0) +
                     (if Nat.blt 0 (EOpt.p o4) then minN nY5 (EOpt.maxRy o4) else 0)
        let ry0Hi := (if (EOpt.p o0) == 0 then minN nY5 (EOpt.maxRy o0) else 0) + (if (EOpt.p o1) == 0 then minN nY5 (EOpt.maxRy o1) else 0) +
                     (if (EOpt.p o2) == 0 then minN nY5 (EOpt.maxRy o2) else 0) + (if (EOpt.p o3) == 0 then minN nY5 (EOpt.maxRy o3) else 0) +
                     (if (EOpt.p o4) == 0 then minN nY5 (EOpt.maxRy o4) else 0)
        let snMin := 4 * nY5 - ryPHi; let needLo := 4 * nY5 - ryPHi - ry0Hi
        let spE := 15 + pdLo + 2 * snMin + 2 * eAY
        let mTe := minN 13 ((126 - spE) / 6)
        let Rm := minN (mTe - 3 - (csz3 - 1)) (minN ((24 - P - 2 * eAY + sumMtHi) / 3) (4 * (csz3 + 1)))
        eAYLo ≤ eAY ∧ eAY ≤ eAYHi ∧ P + 2 * eAY ≤ 24 ∧ needLo ≤ minN nY5 3 * yRem ∧
        spE ≤ 72 ∧ 40 + ruLo + t1m + t2m + 2 * snMin ≤ 100 ∧
        eRYW_p + snMin + 2 * (t1m + t2m) + (24 - P - 2 * eAY) ≤ 36 ∧
        4 ≤ Rm ∧ c2B + tblF4 6 csz3 (24 - P - 2 * eAY) Rm + eAY + needLo ≤ 15) :
      let res := checkELeaf.scanN csz3 t1m t2m c2B pdLo ruLo o0 o1 o2 o3 o4 P eRYW_p sumMtHi (csz3 - 1) (csz3 + 1) 6 0 999 999
      let ryPHi := (if Nat.blt 0 (EOpt.p o0) then minN nY5 (EOpt.maxRy o0) else 0) + (if Nat.blt 0 (EOpt.p o1) then minN nY5 (EOpt.maxRy o1) else 0) +
                   (if Nat.blt 0 (EOpt.p o2) then minN nY5 (EOpt.maxRy o2) else 0) + (if Nat.blt 0 (EOpt.p o3) then minN nY5 (EOpt.maxRy o3) else 0) +
                   (if Nat.blt 0 (EOpt.p o4) then minN nY5 (EOpt.maxRy o4) else 0)
      let snMin := 4 * nY5 - ryPHi
      res.1 ≠ 0 ∧ bit res.1 nY5 = true ∧ res.2.1 ≤ 2 * snMin + 2 * eAY ∧ res.2.2 ≤ 2 * snMin
  checkELeaf_sound {m1 m2 csz3 ew t1m t2m c2B f2Lim f3Lim f4Lim pdLo ruLo f2Lo f3Lo f4Lo : Nat}
      {o0 o1 o2 o3 o4 : EOpt} {u0 u1 u2 u3 u4 : UOpt}
      (hP16 : (EOpt.p o0) + (EOpt.p o1) + (EOpt.p o2) + (EOpt.p o3) + (EOpt.p o4) ≤ 16)
      (hcsz3_6 : csz3 = 1 → (EOpt.r o3) + (EOpt.minNa o3) + (EOpt.r o4) + (EOpt.minNa o4) ≤ 6)
      (hu0 : u0 ∈ (EOpt.us o0)) (hu1 : u1 ∈ (EOpt.us o1)) (hu2 : u2 ∈ (EOpt.us o2)) (hu3 : u3 ∈ (EOpt.us o3)) (hu4 : u4 ∈ (EOpt.us o4))
      (hpdLo : pdLo = (EOpt.minPd o0) + (EOpt.minPd o1) + (EOpt.minPd o2) + (EOpt.minPd o3) + (EOpt.minPd o4))
      (hruLo : ruLo = (EOpt.minRu o0) + (EOpt.minRu o1) + (EOpt.minRu o2) + (EOpt.minRu o3) + (EOpt.minRu o4))
      (hf2Lo : f2Lo = (EOpt.minF2 o0) + (EOpt.minF2 o1) + (EOpt.minF2 o2) + (EOpt.minF2 o3) + (EOpt.minF2 o4))
      (hf3Lo : f3Lo = (EOpt.minF3 o0) + (EOpt.minF3 o1) + (EOpt.minF3 o2) + (EOpt.minF3 o3) + (EOpt.minF3 o4))
      (hf4Lo : f4Lo = (EOpt.minF4 o0) + (EOpt.minF4 o1) + (EOpt.minF4 o2) + (EOpt.minF4 o3) + (EOpt.minF4 o4))
      (hmin0 : (EOpt.minPd o0) ≤ (UOpt.pd u0) ∧ (EOpt.minRu o0) ≤ (UOpt.ru u0) ∧ (EOpt.minF2 o0) ≤ (UOpt.f2 u0) ∧ (EOpt.minF3 o0) ≤ (UOpt.f3 u0) ∧ (EOpt.minF4 o0) ≤ (UOpt.f4 u0))
      (hmin1 : (EOpt.minPd o1) ≤ (UOpt.pd u1) ∧ (EOpt.minRu o1) ≤ (UOpt.ru u1) ∧ (EOpt.minF2 o1) ≤ (UOpt.f2 u1) ∧ (EOpt.minF3 o1) ≤ (UOpt.f3 u1) ∧ (EOpt.minF4 o1) ≤ (UOpt.f4 u1))
      (hmin2 : (EOpt.minPd o2) ≤ (UOpt.pd u2) ∧ (EOpt.minRu o2) ≤ (UOpt.ru u2) ∧ (EOpt.minF2 o2) ≤ (UOpt.f2 u2) ∧ (EOpt.minF3 o2) ≤ (UOpt.f3 u2) ∧ (EOpt.minF4 o2) ≤ (UOpt.f4 u2))
      (hmin3 : (EOpt.minPd o3) ≤ (UOpt.pd u3) ∧ (EOpt.minRu o3) ≤ (UOpt.ru u3) ∧ (EOpt.minF2 o3) ≤ (UOpt.f2 u3) ∧ (EOpt.minF3 o3) ≤ (UOpt.f3 u3) ∧ (EOpt.minF4 o3) ≤ (UOpt.f4 u3))
      (hmin4 : (EOpt.minPd o4) ≤ (UOpt.pd u4) ∧ (EOpt.minRu o4) ≤ (UOpt.ru u4) ∧ (EOpt.minF2 o4) ≤ (UOpt.f2 u4) ∧ (EOpt.minF3 o4) ≤ (UOpt.f3 u4) ∧ (EOpt.minF4 o4) ≤ (UOpt.f4 u4))
      (hf2 : (UOpt.f2 u0) + (UOpt.f2 u1) + (UOpt.f2 u2) + (UOpt.f2 u3) + (UOpt.f2 u4) ≤ f2Lim)
      (hf3 : (UOpt.f3 u0) + (UOpt.f3 u1) + (UOpt.f3 u2) + (UOpt.f3 u3) + (UOpt.f3 u4) ≤ f3Lim)
      (hf4 : (UOpt.f4 u0) + (UOpt.f4 u1) + (UOpt.f4 u2) + (UOpt.f4 u3) + (UOpt.f4 u4) ≤ f4Lim)
      (hscan :
        let P := (EOpt.p o0) + (EOpt.p o1) + (EOpt.p o2) + (EOpt.p o3) + (EOpt.p o4)
        let eRYW_p := (EOpt.nw o0) + (EOpt.nw o1) + (EOpt.nw o2) + (EOpt.nw o3) + (EOpt.nw o4)
        let sumMtHi := (EOpt.maxMt o0) + (EOpt.maxMt o1) + (EOpt.maxMt o2) + (EOpt.maxMt o3) + (EOpt.maxMt o4)
        let sc := checkELeaf.scanN csz3 t1m t2m c2B pdLo ruLo o0 o1 o2 o3 o4 P eRYW_p sumMtHi (csz3 - 1) (csz3 + 1) 6 0 999 999
        let uPdLim := 57 - sc.2.1; let uRuCovLim := 60 - sc.2.2
        let nv (o : EOpt) := if Nat.blt 0 (EOpt.p o) then (EOpt.nw o) + (if (EOpt.r o) == 5 then (EOpt.p o) else 0) else 0
        let c0_0 := maxN t1m (if !bit (UOpt.u u0) 0 then nv o0 else 0)
        let c1_0 := maxN t2m (if !bit (UOpt.u u0) 1 then nv o0 else 0)
        let c2_0 := if !bit (UOpt.u u0) 2 then nv o0 else 0
        let c0_1 := maxN c0_0 (if !bit (UOpt.u u1) 0 then nv o1 else 0)
        let c1_1 := maxN c1_0 (if !bit (UOpt.u u1) 1 then nv o1 else 0)
        let c2_1 := maxN c2_0 (if !bit (UOpt.u u1) 2 then nv o1 else 0)
        let c0_2 := maxN c0_1 (if !bit (UOpt.u u2) 0 then nv o2 else 0)
        let c1_2 := maxN c1_1 (if !bit (UOpt.u u2) 1 then nv o2 else 0)
        let c2_2 := maxN c2_1 (if !bit (UOpt.u u2) 2 then nv o2 else 0)
        let c0_3 := maxN c0_2 (if !bit (UOpt.u u3) 0 then nv o3 else 0)
        let c1_3 := maxN c1_2 (if !bit (UOpt.u u3) 1 then nv o3 else 0)
        let c2_3 := maxN c2_2 (if !bit (UOpt.u u3) 2 then nv o3 else 0)
        let cov0 := maxN c0_3 (if !bit (UOpt.u u4) 0 then nv o4 else 0)
        let cov1 := maxN c1_3 (if !bit (UOpt.u u4) 1 then nv o4 else 0)
        let cov2 := maxN c2_3 (if !bit (UOpt.u u4) 2 then nv o4 else 0)
        let uOk (ei : Nat) (ua ub : UOpt) : Bool :=
          !bit ew ei || (or3 (UOpt.u ua) (UOpt.u ub) == 7 && Nat.ble (7 + pop3 (and3 (UOpt.u ua) (UOpt.u ub))) ((UOpt.uh ua) + (UOpt.uh ub)) && Nat.ble 14 ((UOpt.pt ua) + (UOpt.pt ub)))
        sc.1 ≠ 0 ∧
        (UOpt.pd u0) + (UOpt.pd u1) + (UOpt.pd u2) + (UOpt.pd u3) + (UOpt.pd u4) ≤ uPdLim ∧
        (UOpt.ru u0) + (UOpt.ru u1) + (UOpt.ru u2) + (UOpt.ru u3) + (UOpt.ru u4) + cov0 + cov1 + cov2 ≤ uRuCovLim ∧
        uOk 0 u0 u1 = true ∧ uOk 1 u0 u2 = true ∧ uOk 4 u1 u2 = true ∧
        uOk 2 u0 u3 = true ∧ uOk 5 u1 u3 = true ∧ uOk 7 u2 u3 = true ∧
        uOk 3 u0 u4 = true ∧ uOk 6 u1 u4 = true ∧ uOk 8 u2 u4 = true ∧
        checkULeaf m1 m2 csz3 ew t1m t2m c2B P eRYW_p uPdLim sc.1 cov0 cov1 cov2 o0 o1 o2 o3 o4 u0 u1 u2 u3 u4 = true) :
      checkELeaf m1 m2 csz3 ew t1m t2m c2B f2Lim f3Lim f4Lim pdLo ruLo f2Lo f3Lo f4Lo o0 o1 o2 o3 o4 = true
  checkEw_sound {m1 m2 csz3 ew : Nat} {o0 o1 o2 o3 o4 : EOpt}
      (ho0 : o0 ∈ buildEOpts 0 csz3 (degW ew 0) (buW m1 m2 0) (td0W m1 m2 0) (tdMinW m1 m2 csz3 0) (uYW m1 m2 0))
      (ho1 : o1 ∈ buildEOpts 1 csz3 (degW ew 1) (buW m1 m2 1) (td0W m1 m2 1) (tdMinW m1 m2 csz3 1) (uYW m1 m2 1))
      (ho2 : o2 ∈ buildEOpts 2 csz3 (degW ew 2) (buW m1 m2 2) (td0W m1 m2 2) (tdMinW m1 m2 csz3 2) (uYW m1 m2 2))
      (ho3 : o3 ∈ buildEOpts 3 csz3 (degW ew 3) (buW m1 m2 3) (td0W m1 m2 3) (tdMinW m1 m2 csz3 3) (uYW m1 m2 3))
      (ho4 : o4 ∈ buildEOpts 4 csz3 (degW ew 4) (buW m1 m2 4) (td0W m1 m2 4) (tdMinW m1 m2 csz3 4) (uYW m1 m2 4))
      (hbody :
        let t1m := 3 - pop5 m1; let t2m := 3 - pop5 m2; let c2B := c2 t1m + c2 t2m
        let pdLim := 55; let ruLim := 60 - t1m - t2m; let f2Lim := 69 - 2 * (t1m + t2m)
        let f3Lim := b1Lim csz3 c2B; let f4Lim := b2Lim csz3 c2B
        let pd4 := (EOpt.minPd o0) + (EOpt.minPd o1) + (EOpt.minPd o2) + (EOpt.minPd o3) + (EOpt.minPd o4)
        let ru4 := (EOpt.minRu o0) + (EOpt.minRu o1) + (EOpt.minRu o2) + (EOpt.minRu o3) + (EOpt.minRu o4)
        let f24 := (EOpt.minF2 o0) + (EOpt.minF2 o1) + (EOpt.minF2 o2) + (EOpt.minF2 o3) + (EOpt.minF2 o4)
        let f34 := (EOpt.minF3 o0) + (EOpt.minF3 o1) + (EOpt.minF3 o2) + (EOpt.minF3 o3) + (EOpt.minF3 o4)
        let f44 := (EOpt.minF4 o0) + (EOpt.minF4 o1) + (EOpt.minF4 o2) + (EOpt.minF4 o3) + (EOpt.minF4 o4)
        let pOk (ei : Nat) (oa ob : EOpt) : Bool :=
          !bit ew ei || (or3 (EOpt.uOr oa) (EOpt.uOr ob) == 7 && Nat.ble 7 ((EOpt.maxUh oa) + (EOpt.maxUh ob)) && Nat.ble 14 ((EOpt.maxPt oa) + (EOpt.maxPt ob)))
        pd4 ≤ pdLim ∧ ru4 ≤ ruLim ∧ f24 ≤ f2Lim ∧ f34 ≤ f3Lim ∧ f44 ≤ f4Lim ∧
        pOk 0 o0 o1 = true ∧ pOk 1 o0 o2 = true ∧ pOk 4 o1 o2 = true ∧
        pOk 2 o0 o3 = true ∧ pOk 5 o1 o3 = true ∧ pOk 7 o2 o3 = true ∧
        pOk 3 o0 o4 = true ∧ pOk 6 o1 o4 = true ∧ pOk 8 o2 o4 = true ∧
        checkELeaf m1 m2 csz3 ew t1m t2m c2B f2Lim f3Lim f4Lim pd4 ru4 f24 f34 f44 o0 o1 o2 o3 o4 = true) :
      checkEw m1 m2 csz3 ew = true

def H1 : Prop := Ny2DecideSound

def H2 : Prop := Ny2DecideSound → DpNy2Ok → ∀ (L M : S), QuadFrame L → QuadCore L M → (¬ ∃ c6 : Paint M 6, Proper c6) → ∀ (c : Paint M 7), Proper c → (∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c') → (∀ i : I, 1 ≤ csz c i) → (∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) → ∀ v, rdeg M D v ≤ 6) → ∀ (A : Assign), Valid c A → (∀ D, Valid c D → phi M A ≤ phi M D) → ∀ x : V, rdeg M A x = 6 → ac A x = 3 → td M x = 1 → ∀ p : Entry, p ∈ A → x ∈ p.1 → (∃ f : I, f ∉ used c A x ∧ ∃ w ∈ p.1, w ≠ x ∧ f ∉ used c A w) → (∀ q ∈ A, x ∈ q.1 → q ≠ p → ∀ w ∈ q.1, w ≠ x → ∀ f : I, f ∉ used c A x → f ∈ used c A w) → 2 ≤ (a1a0_Y5 M c A x p).card → ¬ (G1 ∧ G2 ∧ G3 ∧ G4)

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := fun h1 h2 => h2 h1

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
