import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1

/-! Reduction of H2.R1.H2 (A0 with 2 <= Y5.card <= 3) to 4 balanced finite-check leaves. -/

open private Point Block Space large pairDegree largeDegree quadDegree
  QuadFrame QuadCore QuadCore.subset QuadCore.vertexBudget QuadCore.upper QuadCore.noAbsorption CanAbsorb
  QuadFrame.budget QuadFrame.hasQuad QuadFrame.linear
  QuadFrame.maxSize QuadFrame.fullSupport QuadFrame.vertexBudget
  QuadFrame.cover QuadFrame.minSize QuadFrame.enoughLarge
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

open private V B S I Entry Assign Pairs Triples PairDegree Paint Proper Linear pd td
  Valid ti ai ac tc pc used remaining rdeg phi phi2 cblk csz balScore nb cover
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1

open private a0_AY a0_Y5 a0_b2n a0_bit a0_mask5 a0_perm5 a0_applyPerm a0_pick3 a0_key a0_isCanon
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1

open private get13 c2 b2n bit pop3 pop5 minC2 colCostNy dpNy_1 dpNy_2 dpNy_3 dpNy_4 dpNy tbl4Ny_0 tbl4Ny_1 tbl4Ny_2 tbl4Ny_3 tbl4Ny triples1 triples2 triples3 triples4 anyUp anyRange anyF allUp and3 or3 diff3 sub3 and5 sub5 maskForb or10 disj10 degW maxIndepW dpNyStepTE DpNyOk inTriples memTriplesRow TriplesOk buW tdW qdW tdLW baW mf0W capW maxAcW uhOf0 ovOf maxPzNy baseNaW validNyW mt0W maxEx0W maxExUW canY5U reqCNy covBaseNy t2MinNy sANy bmOfIdx checkExactR checkUNy checkLeafNy minVC5 colEdgeMask minExRu minN maxN t2ValNy ROpt ROpt.mk ROpt.rr ROpt.nw ROpt.na ROpt.uh ROpt.ov ROpt.ry ROpt.pd ROpt.ru ROpt.mt ROpt.g1 ROpt.g2 ROpt.g4 mkROpt buildROptsGo buildROpts RMin RMin.mk RMin.g1 RMin.g2 RMin.g4 addRMin minROptGo minROpt checkExactRV5 checkUNyV5 VOpt VOpt.mk VOpt.p VOpt.r VOpt.u VOpt.ov VOpt.nw VOpt.pd VOpt.ru VOpt.mt0 VOpt.ry VOpt.ce VOpt.f1 VOpt.f2 VOpt.f3 VOpt.f4 VOpt.f5 VOpt.f6 VOpt.f7 mkVOpt baseNaF p0OkNy pMaxNyR addR buildOpts SMin SMin.mk SMin.f0 SMin.f1 SMin.f2 SMin.f3 SMin.f4 SMin.f5 SMin.f6 SMin.f7 minOptGo minOpt addSMin checkLeafNyV5 checkEwNyV5 CtxNy CtxNy.mk CtxNy.m0 CtxNy.m1 CtxNy.m2 CtxNy.forbE CtxNy.bu0 CtxNy.bu1 CtxNy.bu2 CtxNy.bu3 CtxNy.bu4 CtxNy.bp0 CtxNy.bp1 CtxNy.bp2 CtxNy.bp3 CtxNy.bp4 CtxNy.td0 CtxNy.td1 CtxNy.td2 CtxNy.td3 CtxNy.td4 CtxNy.qd0 CtxNy.qd1 CtxNy.qd2 CtxNy.qd3 CtxNy.qd4 CtxNy.cap0 CtxNy.cap1 CtxNy.cap2 CtxNy.cap3 CtxNy.cap4 CtxNy.u50 CtxNy.u51 CtxNy.u52 CtxNy.u53 CtxNy.u54 CtxNy.u60 CtxNy.u61 CtxNy.u62 CtxNy.u63 CtxNy.u64 CtxNy.ttMin CtxNy.c2B mkCtxNy go7 go6 go5 go4 go3 go2 go1 go0 checkT7 checkT6 checkT5 checkT4 checkT3 checkT2 checkT1 checkT0 checkTripleNy forbOf c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F G1 G2 G3 G4 nyT2 nyT2Sum nyC2Ex nyNaW0 nyNaW1 nyPdE nyRy5E nyCovE nySumMtE nySpE nyMRE nyRuE nySAE NyGlobH covers5 checkTbl4P Tbl4POk
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1


namespace A0Ny23Decide

private def CheckLeafNySound : Prop :=
  ∀ (hDp : DpNyOk) {m0 m1 m2 ew badE bm p0 p1 p2 p3 p4 r0 r1 r2 r3 r4
    csz2 u0 u1 u2 u3 u4 nY5 eAY rr0 rr1 rr2 rr3 rr4 : Nat}
    (hcsz : csz2 ≤ 7) (hnY5 : 2 ≤ nY5 ∧ nY5 ≤ 3) (heAY : (nY5 + 1) / 2 ≤ eAY ∧ eAY ≤ c2 nY5)
    (hP15 : p0 + p1 + p2 + p3 + p4 ≤ 15)
    (hpr0 : degW ew 0 ≤ r0 ∧ (0 < p0 → rr0 = r0) ∧ (p0 = 0 → r0 = degW ew 0))
    (hpr1 : degW ew 1 ≤ r1 ∧ (0 < p1 → rr1 = r1) ∧ (p1 = 0 → r1 = degW ew 1))
    (hpr2 : degW ew 2 ≤ r2 ∧ (0 < p2 → rr2 = r2) ∧ (p2 = 0 → r2 = degW ew 2))
    (hpr3 : degW ew 3 ≤ r3 ∧ (0 < p3 → rr3 = r3) ∧ (p3 = 0 → r3 = degW ew 3))
    (hpr4 : degW ew 4 ≤ r4 ∧ (0 < p4 → rr4 = r4) ∧ (p4 = 0 → r4 = degW ew 4))
    (hu0 : u0 ≤ 7 ∧ sub3 (buW m0 m1 m2 0) u0 = true)
    (hu1 : u1 ≤ 7 ∧ sub3 (buW m0 m1 m2 1) u1 = true)
    (hu2 : u2 ≤ 7 ∧ sub3 (buW m0 m1 m2 2) u2 = true)
    (hu3 : u3 ≤ 7 ∧ sub3 (buW m0 m1 m2 3) u3 = true)
    (hu4 : u4 ≤ 7 ∧ sub3 (buW m0 m1 m2 4) u4 = true)
    (hor01 : bit ew 0 = true → or3 u0 u1 = 7) (hor02 : bit ew 1 = true → or3 u0 u2 = 7)
    (hor12 : bit ew 4 = true → or3 u1 u2 = 7) (hor03 : bit ew 2 = true → or3 u0 u3 = 7)
    (hor13 : bit ew 5 = true → or3 u1 u3 = 7) (hor23 : bit ew 7 = true → or3 u2 u3 = 7)
    (hor04 : bit ew 3 = true → or3 u0 u4 = 7) (hor14 : bit ew 6 = true → or3 u1 u4 = 7)
    (hor24 : bit ew 8 = true → or3 u2 u4 = 7)
    (hrr0 : r0 ≤ rr0 ∧ rr0 ≤ (if 0 < p0 || !canY5U bm u0 then r0 else min (r0 + nY5) (degW ew 0 + maxExUW (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) (degW ew 0) 1 (mf0W bm 0) p0 u0)))
    (hrr1 : r1 ≤ rr1 ∧ rr1 ≤ (if 0 < p1 || !canY5U bm u1 then r1 else min (r1 + nY5) (degW ew 1 + maxExUW (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) (degW ew 1) 1 (mf0W bm 1) p1 u1)))
    (hrr2 : r2 ≤ rr2 ∧ rr2 ≤ (if 0 < p2 || !canY5U bm u2 then r2 else min (r2 + nY5) (degW ew 2 + maxExUW (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) (degW ew 2) 1 (mf0W bm 2) p2 u2)))
    (hrr3 : r3 ≤ rr3 ∧ rr3 ≤ (if 0 < p3 || !canY5U bm u3 then r3 else min (r3 + nY5) (degW ew 3 + maxExUW (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) (degW ew 3) 0 0 p3 u3)))
    (hrr4 : r4 ≤ rr4 ∧ rr4 ≤ (if 0 < p4 || !canY5U bm u4 then r4 else min (r4 + nY5) (degW ew 4 + maxExUW (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) (degW ew 4) 0 0 p4 u4)))
    (hw0 :
      let cap := capW (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0)
      let mf := max (mf0W bm 0) p0
      let fA := pop3 (diff3 (diff3 u0 (buW m0 m1 m2 0)) csz2)
      let ma := cap - rr0
      let na := max (1 + p0 + fA) (2 * (pop3 u0 + mf) + rr0 + qdW m0 m1 m2 0 - 11)
      let uh := min 7 (min (4 + pop3 u0) ((11 - rr0 - qdW m0 m1 m2 0 + ma) / 2))
      rr0 + 1 + p0 ≤ cap ∧ (rr0 - degW ew 0) + p0 ≤ 6 ∧ na ≤ ma ∧ pop3 u0 + mf ≤ uh ∧
      rr0 + qdW m0 m1 m2 0 + pop3 u0 + tdW m0 m1 m2 0 + p0 ≤ 11)
    (hw1 :
      let cap := capW (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1)
      let mf := max (mf0W bm 1) p1
      let fA := pop3 (diff3 (diff3 u1 (buW m0 m1 m2 1)) csz2)
      let ma := cap - rr1
      let na := max (1 + p1 + fA) (2 * (pop3 u1 + mf) + rr1 + qdW m0 m1 m2 1 - 11)
      let uh := min 7 (min (4 + pop3 u1) ((11 - rr1 - qdW m0 m1 m2 1 + ma) / 2))
      rr1 + 1 + p1 ≤ cap ∧ (rr1 - degW ew 1) + p1 ≤ 6 ∧ na ≤ ma ∧ pop3 u1 + mf ≤ uh ∧
      rr1 + qdW m0 m1 m2 1 + pop3 u1 + tdW m0 m1 m2 1 + p1 ≤ 11)
    (hw2 :
      let cap := capW (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2)
      let mf := max (mf0W bm 2) p2
      let fA := pop3 (diff3 (diff3 u2 (buW m0 m1 m2 2)) csz2)
      let ma := cap - rr2
      let na := max (1 + p2 + fA) (2 * (pop3 u2 + mf) + rr2 + qdW m0 m1 m2 2 - 11)
      let uh := min 7 (min (4 + pop3 u2) ((11 - rr2 - qdW m0 m1 m2 2 + ma) / 2))
      rr2 + 1 + p2 ≤ cap ∧ (rr2 - degW ew 2) + p2 ≤ 6 ∧ na ≤ ma ∧ pop3 u2 + mf ≤ uh ∧
      rr2 + qdW m0 m1 m2 2 + pop3 u2 + tdW m0 m1 m2 2 + p2 ≤ 11)
    (hw3 :
      let cap := capW (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3)
      let fA := pop3 (diff3 (diff3 u3 (buW m0 m1 m2 3)) csz2)
      let ma := cap - rr3
      let na := max (p3 + fA) (2 * (pop3 u3 + p3) + rr3 + 2 + qdW m0 m1 m2 3 - 11)
      let uh := min 7 (min (4 + pop3 u3) ((11 - rr3 - 2 - qdW m0 m1 m2 3 + ma) / 2))
      rr3 + p3 ≤ cap ∧ (rr3 - degW ew 3) + p3 ≤ 6 ∧ na ≤ ma ∧ pop3 u3 + p3 ≤ uh ∧
      rr3 + 2 + qdW m0 m1 m2 3 + pop3 u3 + tdW m0 m1 m2 3 + p3 ≤ 11)
    (hw4 :
      let cap := capW (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4)
      let fA := pop3 (diff3 (diff3 u4 (buW m0 m1 m2 4)) csz2)
      let ma := cap - rr4
      let na := max (p4 + fA) (2 * (pop3 u4 + p4) + rr4 + 2 + qdW m0 m1 m2 4 - 11)
      let uh := min 7 (min (4 + pop3 u4) ((11 - rr4 - 2 - qdW m0 m1 m2 4 + ma) / 2))
      rr4 + p4 ≤ cap ∧ (rr4 - degW ew 4) + p4 ≤ 6 ∧ na ≤ ma ∧ pop3 u4 + p4 ≤ uh ∧
      rr4 + 2 + qdW m0 m1 m2 4 + pop3 u4 + tdW m0 m1 m2 4 + p4 ≤ 11)
    (he01 : bit ew 0 = true → 7 + pop3 (and3 u0 u1) + ovOf p0 rr0 p1 rr1 ≤
      min 7 (min (4 + pop3 u0) ((11 - rr0 - qdW m0 m1 m2 0 + (capW (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) - rr0)) / 2)) +
      min 7 (min (4 + pop3 u1) ((11 - rr1 - qdW m0 m1 m2 1 + (capW (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) - rr1)) / 2)))
    (he02 : bit ew 1 = true → 7 + pop3 (and3 u0 u2) + ovOf p0 rr0 p2 rr2 ≤
      min 7 (min (4 + pop3 u0) ((11 - rr0 - qdW m0 m1 m2 0 + (capW (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) - rr0)) / 2)) +
      min 7 (min (4 + pop3 u2) ((11 - rr2 - qdW m0 m1 m2 2 + (capW (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) - rr2)) / 2)))
    (he12 : bit ew 4 = true → 7 + pop3 (and3 u1 u2) + ovOf p1 rr1 p2 rr2 ≤
      min 7 (min (4 + pop3 u1) ((11 - rr1 - qdW m0 m1 m2 1 + (capW (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) - rr1)) / 2)) +
      min 7 (min (4 + pop3 u2) ((11 - rr2 - qdW m0 m1 m2 2 + (capW (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) - rr2)) / 2)))
    (he03 : bit ew 2 = true → 7 + pop3 (and3 u0 u3) + ovOf p0 rr0 p3 rr3 ≤
      min 7 (min (4 + pop3 u0) ((11 - rr0 - qdW m0 m1 m2 0 + (capW (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) - rr0)) / 2)) +
      min 7 (min (4 + pop3 u3) ((11 - rr3 - 2 - qdW m0 m1 m2 3 + (capW (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) - rr3)) / 2)))
    (he13 : bit ew 5 = true → 7 + pop3 (and3 u1 u3) + ovOf p1 rr1 p3 rr3 ≤
      min 7 (min (4 + pop3 u1) ((11 - rr1 - qdW m0 m1 m2 1 + (capW (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) - rr1)) / 2)) +
      min 7 (min (4 + pop3 u3) ((11 - rr3 - 2 - qdW m0 m1 m2 3 + (capW (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) - rr3)) / 2)))
    (he23 : bit ew 7 = true → 7 + pop3 (and3 u2 u3) + ovOf p2 rr2 p3 rr3 ≤
      min 7 (min (4 + pop3 u2) ((11 - rr2 - qdW m0 m1 m2 2 + (capW (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) - rr2)) / 2)) +
      min 7 (min (4 + pop3 u3) ((11 - rr3 - 2 - qdW m0 m1 m2 3 + (capW (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) - rr3)) / 2)))
    (he04 : bit ew 3 = true → 7 + pop3 (and3 u0 u4) + ovOf p0 rr0 p4 rr4 ≤
      min 7 (min (4 + pop3 u0) ((11 - rr0 - qdW m0 m1 m2 0 + (capW (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) - rr0)) / 2)) +
      min 7 (min (4 + pop3 u4) ((11 - rr4 - 2 - qdW m0 m1 m2 4 + (capW (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) - rr4)) / 2)))
    (he14 : bit ew 6 = true → 7 + pop3 (and3 u1 u4) + ovOf p1 rr1 p4 rr4 ≤
      min 7 (min (4 + pop3 u1) ((11 - rr1 - qdW m0 m1 m2 1 + (capW (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) - rr1)) / 2)) +
      min 7 (min (4 + pop3 u4) ((11 - rr4 - 2 - qdW m0 m1 m2 4 + (capW (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) - rr4)) / 2)))
    (he24 : bit ew 8 = true → 7 + pop3 (and3 u2 u4) + ovOf p2 rr2 p4 rr4 ≤
      min 7 (min (4 + pop3 u2) ((11 - rr2 - qdW m0 m1 m2 2 + (capW (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) - rr2)) / 2)) +
      min 7 (min (4 + pop3 u4) ((11 - rr4 - 2 - qdW m0 m1 m2 4 + (capW (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) - rr4)) / 2)))
    (hglob : NyGlobH m0 m1 m2 ew bm p0 p1 p2 p3 p4 csz2 u0 u1 u2 u3 u4 nY5 eAY
      (nyT2Sum m0 m1 m2 csz2 badE p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4)
      (nyC2Ex m0 m1 m2 csz2 badE p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4) rr0 rr1 rr2 rr3 rr4),
    checkLeafNy m0 m1 m2 ew badE bm p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 = true

private def CheckTripleNySound : Prop :=
  ∀ (hDp : DpNyOk) (hTp : Tbl4POk) {m0 m1 m2 ew bi p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 : Nat}
    (hew : ew ≤ 511)
    (hdisj : disj10 ew (or10 512 (or10 (maskForb m0) (or10 (maskForb m1) (maskForb m2)))) = true)
    (hbi : bi ≤ 3)
    (hp0 : p0 ≤ maxPzNy (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) (degW ew 0) 1)
    (hp1 : p1 ≤ maxPzNy (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) (degW ew 1) 1)
    (hp2 : p2 ≤ maxPzNy (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) (degW ew 2) 1)
    (hp3 : p3 ≤ maxPzNy (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) (degW ew 3) 0)
    (hp4 : p4 ≤ maxPzNy (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) (degW ew 4) 0)
    (hr0 : (if 0 < p0 then 5 else degW ew 0) ≤ r0 ∧ r0 ≤ (if 0 < p0 then 6 else degW ew 0))
    (hr1 : (if 0 < p1 then 5 else degW ew 1) ≤ r1 ∧ r1 ≤ (if 0 < p1 then 6 else degW ew 1))
    (hr2 : (if 0 < p2 then 5 else degW ew 2) ≤ r2 ∧ r2 ≤ (if 0 < p2 then 6 else degW ew 2))
    (hr3 : (if 0 < p3 then 5 else degW ew 3) ≤ r3 ∧ r3 ≤ (if 0 < p3 then 6 else degW ew 3))
    (hr4 : (if 0 < p4 then 5 else degW ew 4) ≤ r4 ∧ r4 ≤ (if 0 < p4 then 6 else degW ew 4))
    (hv0 : validNyW (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) (buW m0 m1 m2 0) (degW ew 0) 1 (mf0W (bmOfIdx bi) 0) p0 r0 = true)
    (hv1 : validNyW (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) (buW m0 m1 m2 1) (degW ew 1) 1 (mf0W (bmOfIdx bi) 1) p1 r1 = true)
    (hv2 : validNyW (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) (buW m0 m1 m2 2) (degW ew 2) 1 (mf0W (bmOfIdx bi) 2) p2 r2 = true)
    (hv3 : validNyW (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) (buW m0 m1 m2 3) (degW ew 3) 0 0 p3 r3 = true)
    (hv4 : validNyW (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) (buW m0 m1 m2 4) (degW ew 4) 0 0 p4 r4 = true)
    (he01 : bit ew 0 = true → 7 + ovOf p0 r0 p1 r1 ≤ uhOf0 (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) r0 + uhOf0 (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) r1)
    (he02 : bit ew 1 = true → 7 + ovOf p0 r0 p2 r2 ≤ uhOf0 (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) r0 + uhOf0 (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) r2)
    (he12 : bit ew 4 = true → 7 + ovOf p1 r1 p2 r2 ≤ uhOf0 (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) r1 + uhOf0 (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) r2)
    (he03 : bit ew 2 = true → 7 + ovOf p0 r0 p3 r3 ≤ uhOf0 (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) r0 + uhOf0 (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) r3)
    (he13 : bit ew 5 = true → 7 + ovOf p1 r1 p3 r3 ≤ uhOf0 (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) r1 + uhOf0 (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) r3)
    (he23 : bit ew 7 = true → 7 + ovOf p2 r2 p3 r3 ≤ uhOf0 (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) r2 + uhOf0 (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) r3)
    (he04 : bit ew 3 = true → 7 + ovOf p0 r0 p4 r4 ≤ uhOf0 (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) r0 + uhOf0 (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) r4)
    (he14 : bit ew 6 = true → 7 + ovOf p1 r1 p4 r4 ≤ uhOf0 (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) r1 + uhOf0 (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) r4)
    (he24 : bit ew 8 = true → 7 + ovOf p2 r2 p4 r4 ≤ uhOf0 (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) r2 + uhOf0 (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) r4)
    (hleaf : checkLeafNy m0 m1 m2 ew (or10 ew (or10 512 (or10 (maskForb m0) (or10 (maskForb m1) (maskForb m2))))) (bmOfIdx bi) p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 = true),
    checkTripleNy m0 m1 m2 = true

private def NySound : Prop := CheckLeafNySound ∧ CheckTripleNySound

end A0Ny23Decide

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1
open E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H2
def H1 : Prop := A0Ny23Decide.NySound
def H2 : Prop := A0Ny23Decide.NySound → DpNyOk → TriplesOk → Tbl4POk → ∀ (L M : S), QuadFrame L → QuadCore L M → ∀ (c : Paint M 7), Proper c → (∀ i : I, 1 ≤ csz c i) → (∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) → ∀ v, rdeg M D v ≤ 6) → ∀ (A : Assign), Valid c A → (∀ D, Valid c D → phi M A ≤ phi M D) → ∀ x : V, rdeg M A x = 6 → ac A x = 3 → td M x = 0 → 2 ≤ (a0_Y5 M c A x).card → (a0_Y5 M c A x).card ≤ 3 → ∃ t : Nat × Nat × Nat, (t ∈ triples1 ∨ t ∈ triples2 ∨ t ∈ triples3 ∨ t ∈ triples4) ∧ checkTripleNy t.1 t.2.1 t.2.2 = true
theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H4 := fun h1 h2 => h2 h1
end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1
