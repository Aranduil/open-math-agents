import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1

/-! Reduction of H2.R1.H1 (A0 with Y5.card = 0) to 4 balanced finite-check leaves. -/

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

open private c2 b2n bit pop3 pop5 minC2 colCostE0 get13 dpE0_2_0 dpE0_2_1 dpE0_2_2 dpE0_2_3 dpE0_2_4 dpE0_3_0 dpE0_3_1 dpE0_3_2 dpE0_3_3 dpE0_3_4 dpE0 tbl4E0_2_0 tbl4E0_2_1 tbl4E0_2_2 tbl4E0_2_3 tbl4E0_2_4 tbl4E0_3_0 tbl4E0_3_1 tbl4E0_3_2 tbl4E0_3_3 tbl4E0_3_4 tbl4E0 triples1 triples2 triples3 triples4 anyUp anyRange anyF allUp and3 or3 diff3 sub3 and5 or5 sub5 maskForb or10 disj10 degW maxIndepW dpE0StepOk DpE0Ok memTriple checkM0Triples TriplesOk buW tdW qdW tdLW baW capW maxAcW uhOf0 ovOf maxPzE0 validW mt0W minF0W pairIdx pick5 canWvc isForcedAYvc needYv forcedAYc availWEdges sumForcedAY reqCE0 t2MinE0 aCapE0 sAE0 qNeedE0 mcE0 checkUE0 minPTbl checkLeafE0FastBody checkLeafE0Fast checkLeafE0 p0Ok pMaxPos anyClamp checkEwE0 Ctx mkCtx go7 go6 go5 go4 go3 go2 go1 go0 checkT7 checkT6 checkT5 checkT4 checkT3 checkT2 checkT1 checkT0 checkTripleE0 forbOf c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F G1 G2 G3 G4
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1


namespace A0E0Decide

private def CheckLeafE0Sound : Prop :=
  ∀ (hDp : DpE0Ok) {m0 m1 m2 ew badE p0 p1 p2 p3 p4 r0 r1 r2 r3 r4
    bmask csz2 u0 u1 u2 u3 u4 t0 t1 t2 : Nat}
    (hbm : bmask ≤ 7) (hcsz : csz2 ≤ 7)
    (hu0 : u0 ≤ 7 ∧ sub3 (buW m0 m1 m2 0) u0 = true)
    (hu1 : u1 ≤ 7 ∧ sub3 (buW m0 m1 m2 1) u1 = true)
    (hu2 : u2 ≤ 7 ∧ sub3 (buW m0 m1 m2 2) u2 = true)
    (hu3 : u3 ≤ 7 ∧ sub3 (buW m0 m1 m2 3) u3 = true)
    (hu4 : u4 ≤ 7 ∧ sub3 (buW m0 m1 m2 4) u4 = true)
    (hna0 : max (1 + p0 + pop3 (diff3 (diff3 u0 (buW m0 m1 m2 0)) csz2)) (2 * (pop3 u0 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 0) + r0 + qdW m0 m1 m2 0 - 11) ≤ maxAcW (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) r0)
    (hna1 : max (1 + p1 + pop3 (diff3 (diff3 u1 (buW m0 m1 m2 1)) csz2)) (2 * (pop3 u1 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 1) + r1 + qdW m0 m1 m2 1 - 11) ≤ maxAcW (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) r1)
    (hna2 : max (1 + p2 + pop3 (diff3 (diff3 u2 (buW m0 m1 m2 2)) csz2)) (2 * (pop3 u2 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 2) + r2 + qdW m0 m1 m2 2 - 11) ≤ maxAcW (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) r2)
    (hna3 : max (p3 + pop3 (diff3 (diff3 u3 (buW m0 m1 m2 3)) csz2)) (2 * (pop3 u3 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 3) + r3 + 2 + qdW m0 m1 m2 3 - 11) ≤ maxAcW (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) r3)
    (hna4 : max (p4 + pop3 (diff3 (diff3 u4 (buW m0 m1 m2 4)) csz2)) (2 * (pop3 u4 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 4) + r4 + 2 + qdW m0 m1 m2 4 - 11) ≤ maxAcW (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) r4)
    (huh0 : pop3 u0 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 0 ≤ min 7 (min (4 + pop3 u0) ((11 - r0 - qdW m0 m1 m2 0 + maxAcW (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) r0) / 2)))
    (huh1 : pop3 u1 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 1 ≤ min 7 (min (4 + pop3 u1) ((11 - r1 - qdW m0 m1 m2 1 + maxAcW (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) r1) / 2)))
    (huh2 : pop3 u2 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 2 ≤ min 7 (min (4 + pop3 u2) ((11 - r2 - qdW m0 m1 m2 2 + maxAcW (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) r2) / 2)))
    (huh3 : pop3 u3 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 3 ≤ min 7 (min (4 + pop3 u3) ((11 - r3 - 2 - qdW m0 m1 m2 3 + maxAcW (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) r3) / 2)))
    (huh4 : pop3 u4 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 4 ≤ min 7 (min (4 + pop3 u4) ((11 - r4 - 2 - qdW m0 m1 m2 4 + maxAcW (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) r4) / 2)))
    (hr11_0 : r0 + qdW m0 m1 m2 0 + pop3 u0 + tdW m0 m1 m2 0 + p0 ≤ 11)
    (hr11_1 : r1 + qdW m0 m1 m2 1 + pop3 u1 + tdW m0 m1 m2 1 + p1 ≤ 11)
    (hr11_2 : r2 + qdW m0 m1 m2 2 + pop3 u2 + tdW m0 m1 m2 2 + p2 ≤ 11)
    (hr11_3 : r3 + 2 + qdW m0 m1 m2 3 + pop3 u3 + tdW m0 m1 m2 3 + p3 ≤ 11)
    (hr11_4 : r4 + 2 + qdW m0 m1 m2 4 + pop3 u4 + tdW m0 m1 m2 4 + p4 ≤ 11)
    (he01 : bit ew 0 = true → or3 u0 u1 = 7 ∧ 7 + pop3 (and3 u0 u1) + ovOf p0 r0 p1 r1 ≤
      min 7 (min (4 + pop3 u0) ((11 - r0 - qdW m0 m1 m2 0 + maxAcW (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) r0) / 2)) +
      min 7 (min (4 + pop3 u1) ((11 - r1 - qdW m0 m1 m2 1 + maxAcW (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) r1) / 2)))
    (he02 : bit ew 1 = true → or3 u0 u2 = 7 ∧ 7 + pop3 (and3 u0 u2) + ovOf p0 r0 p2 r2 ≤
      min 7 (min (4 + pop3 u0) ((11 - r0 - qdW m0 m1 m2 0 + maxAcW (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) r0) / 2)) +
      min 7 (min (4 + pop3 u2) ((11 - r2 - qdW m0 m1 m2 2 + maxAcW (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) r2) / 2)))
    (he12 : bit ew 4 = true → or3 u1 u2 = 7 ∧ 7 + pop3 (and3 u1 u2) + ovOf p1 r1 p2 r2 ≤
      min 7 (min (4 + pop3 u1) ((11 - r1 - qdW m0 m1 m2 1 + maxAcW (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) r1) / 2)) +
      min 7 (min (4 + pop3 u2) ((11 - r2 - qdW m0 m1 m2 2 + maxAcW (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) r2) / 2)))
    (he03 : bit ew 2 = true → or3 u0 u3 = 7 ∧ 7 + pop3 (and3 u0 u3) + ovOf p0 r0 p3 r3 ≤
      min 7 (min (4 + pop3 u0) ((11 - r0 - qdW m0 m1 m2 0 + maxAcW (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) r0) / 2)) +
      min 7 (min (4 + pop3 u3) ((11 - r3 - 2 - qdW m0 m1 m2 3 + maxAcW (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) r3) / 2)))
    (he13 : bit ew 5 = true → or3 u1 u3 = 7 ∧ 7 + pop3 (and3 u1 u3) + ovOf p1 r1 p3 r3 ≤
      min 7 (min (4 + pop3 u1) ((11 - r1 - qdW m0 m1 m2 1 + maxAcW (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) r1) / 2)) +
      min 7 (min (4 + pop3 u3) ((11 - r3 - 2 - qdW m0 m1 m2 3 + maxAcW (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) r3) / 2)))
    (he23 : bit ew 7 = true → or3 u2 u3 = 7 ∧ 7 + pop3 (and3 u2 u3) + ovOf p2 r2 p3 r3 ≤
      min 7 (min (4 + pop3 u2) ((11 - r2 - qdW m0 m1 m2 2 + maxAcW (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) r2) / 2)) +
      min 7 (min (4 + pop3 u3) ((11 - r3 - 2 - qdW m0 m1 m2 3 + maxAcW (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) r3) / 2)))
    (he04 : bit ew 3 = true → or3 u0 u4 = 7 ∧ 7 + pop3 (and3 u0 u4) + ovOf p0 r0 p4 r4 ≤
      min 7 (min (4 + pop3 u0) ((11 - r0 - qdW m0 m1 m2 0 + maxAcW (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) r0) / 2)) +
      min 7 (min (4 + pop3 u4) ((11 - r4 - 2 - qdW m0 m1 m2 4 + maxAcW (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) r4) / 2)))
    (he14 : bit ew 6 = true → or3 u1 u4 = 7 ∧ 7 + pop3 (and3 u1 u4) + ovOf p1 r1 p4 r4 ≤
      min 7 (min (4 + pop3 u1) ((11 - r1 - qdW m0 m1 m2 1 + maxAcW (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) r1) / 2)) +
      min 7 (min (4 + pop3 u4) ((11 - r4 - 2 - qdW m0 m1 m2 4 + maxAcW (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) r4) / 2)))
    (he24 : bit ew 8 = true → or3 u2 u4 = 7 ∧ 7 + pop3 (and3 u2 u4) + ovOf p2 r2 p4 r4 ≤
      min 7 (min (4 + pop3 u2) ((11 - r2 - qdW m0 m1 m2 2 + maxAcW (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) r2) / 2)) +
      min 7 (min (4 + pop3 u4) ((11 - r4 - 2 - qdW m0 m1 m2 4 + maxAcW (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) r4) / 2)))
    (hP16 : p0 + p1 + p2 + p3 + p4 ≤ 16)
    (hru : (r0 + pop3 (buW m0 m1 m2 0) + p0 + (r0 - degW ew 0)) +
      (r1 + pop3 (buW m0 m1 m2 1) + p1 + (r1 - degW ew 1)) +
      (r2 + pop3 (buW m0 m1 m2 2) + p2 + (r2 - degW ew 2)) +
      (r3 + pop3 (buW m0 m1 m2 3) + p3 + (r3 - degW ew 3)) +
      (r4 + pop3 (buW m0 m1 m2 4) + p4 + (r4 - degW ew 4)) ≤ 61 - ((3 - pop5 m0) + (3 - pop5 m1) + (3 - pop5 m2)))
    (ht0 : 3 - pop5 m0 ≤ t0 ∧ t0 ≤ 4 - pop5 m0)
    (ht1 : 3 - pop5 m1 ≤ t1 ∧ t1 ≤ 4 - pop5 m1)
    (ht2 : 3 - pop5 m2 ≤ t2 ∧ t2 ≤ 4 - pop5 m2)
    (hneed0 : needYv (diff3 (diff3 u0 (buW m0 m1 m2 0)) csz2) (diff3 (diff3 u1 (buW m0 m1 m2 1)) csz2) (diff3 (diff3 u2 (buW m0 m1 m2 2)) csz2) (diff3 (diff3 u3 (buW m0 m1 m2 3)) csz2) (diff3 (diff3 u4 (buW m0 m1 m2 4)) csz2) badE 0 ≤ 6 - ((r0 - degW ew 0) + p0))
    (hneed1 : needYv (diff3 (diff3 u0 (buW m0 m1 m2 0)) csz2) (diff3 (diff3 u1 (buW m0 m1 m2 1)) csz2) (diff3 (diff3 u2 (buW m0 m1 m2 2)) csz2) (diff3 (diff3 u3 (buW m0 m1 m2 3)) csz2) (diff3 (diff3 u4 (buW m0 m1 m2 4)) csz2) badE 1 ≤ 6 - ((r1 - degW ew 1) + p1))
    (hneed2 : needYv (diff3 (diff3 u0 (buW m0 m1 m2 0)) csz2) (diff3 (diff3 u1 (buW m0 m1 m2 1)) csz2) (diff3 (diff3 u2 (buW m0 m1 m2 2)) csz2) (diff3 (diff3 u3 (buW m0 m1 m2 3)) csz2) (diff3 (diff3 u4 (buW m0 m1 m2 4)) csz2) badE 2 ≤ 6 - ((r2 - degW ew 2) + p2))
    (hneed3 : needYv (diff3 (diff3 u0 (buW m0 m1 m2 0)) csz2) (diff3 (diff3 u1 (buW m0 m1 m2 1)) csz2) (diff3 (diff3 u2 (buW m0 m1 m2 2)) csz2) (diff3 (diff3 u3 (buW m0 m1 m2 3)) csz2) (diff3 (diff3 u4 (buW m0 m1 m2 4)) csz2) badE 3 ≤ 6 - ((r3 - degW ew 3) + p3))
    (hneed4 : needYv (diff3 (diff3 u0 (buW m0 m1 m2 0)) csz2) (diff3 (diff3 u1 (buW m0 m1 m2 1)) csz2) (diff3 (diff3 u2 (buW m0 m1 m2 2)) csz2) (diff3 (diff3 u3 (buW m0 m1 m2 3)) csz2) (diff3 (diff3 u4 (buW m0 m1 m2 4)) csz2) badE 4 ≤ 6 - ((r4 - degW ew 4) + p4))
    (hsp :
      let sp0 := 15 + (r0 + 1 + p0 + (r0 - degW ew 0) + p0) + (r1 + 1 + p1 + (r1 - degW ew 1) + p1) +
        (r2 + 1 + p2 + (r2 - degW ew 2) + p2) + (r3 + p3 + (r3 - degW ew 3) + p3) + (r4 + p4 + (r4 - degW ew 4) + p4)
      let exPd :=
        (max (1 + p0 + pop3 (diff3 (diff3 u0 (buW m0 m1 m2 0)) csz2)) (2 * (pop3 u0 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 0) + r0 + qdW m0 m1 m2 0 - 11) - (1 + p0)) +
        (max (1 + p1 + pop3 (diff3 (diff3 u1 (buW m0 m1 m2 1)) csz2)) (2 * (pop3 u1 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 1) + r1 + qdW m0 m1 m2 1 - 11) - (1 + p1)) +
        (max (1 + p2 + pop3 (diff3 (diff3 u2 (buW m0 m1 m2 2)) csz2)) (2 * (pop3 u2 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 2) + r2 + qdW m0 m1 m2 2 - 11) - (1 + p2)) +
        (max (p3 + pop3 (diff3 (diff3 u3 (buW m0 m1 m2 3)) csz2)) (2 * (pop3 u3 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 3) + r3 + 2 + qdW m0 m1 m2 3 - 11) - p3) +
        (max (p4 + pop3 (diff3 (diff3 u4 (buW m0 m1 m2 4)) csz2)) (2 * (pop3 u4 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 4) + r4 + 2 + qdW m0 m1 m2 4 - 11) - p4)
      let sfAY := sumForcedAY (diff3 (diff3 u0 (buW m0 m1 m2 0)) csz2) (diff3 (diff3 u1 (buW m0 m1 m2 1)) csz2)
        (diff3 (diff3 u2 (buW m0 m1 m2 2)) csz2) (diff3 (diff3 u3 (buW m0 m1 m2 3)) csz2) (diff3 (diff3 u4 (buW m0 m1 m2 4)) csz2) badE
      sp0 + exPd + sfAY ≤ 72 ∧ 7 ≤ min 12 ((120 - (sp0 + exPd + sfAY)) / 6))
    (hmain :
      let bu0 := buW m0 m1 m2 0; let bu1 := buW m0 m1 m2 1; let bu2 := buW m0 m1 m2 2
      let bu3 := buW m0 m1 m2 3; let bu4 := buW m0 m1 m2 4
      let td0 := tdW m0 m1 m2 0; let td1 := tdW m0 m1 m2 1; let td2 := tdW m0 m1 m2 2
      let td3 := tdW m0 m1 m2 3; let td4 := tdW m0 m1 m2 4
      let qd0 := qdW m0 m1 m2 0; let qd1 := qdW m0 m1 m2 1; let qd2 := qdW m0 m1 m2 2
      let qd3 := qdW m0 m1 m2 3; let qd4 := qdW m0 m1 m2 4
      let ma0 := maxAcW td0 0 qd0 r0; let ma1 := maxAcW td1 0 qd1 r1; let ma2 := maxAcW td2 0 qd2 r2
      let ma3 := maxAcW td3 1 qd3 r3; let ma4 := maxAcW td4 1 qd4 r4
      let nw0 := r0 - degW ew 0; let nw1 := r1 - degW ew 1; let nw2 := r2 - degW ew 2
      let nw3 := r3 - degW ew 3; let nw4 := r4 - degW ew 4
      let P := p0 + p1 + p2 + p3 + p4
      let mpF := min 4 (b2n (0 < p0) + b2n (0 < p1) + b2n (0 < p2) + b2n (0 < p3) + b2n (0 < p4))
      let eRYW := nw0 + nw1 + nw2 + nw3 + nw4
      let sp0 := 15 + (r0 + 1 + p0 + nw0 + p0) + (r1 + 1 + p1 + nw1 + p1) +
        (r2 + 1 + p2 + nw2 + p2) + (r3 + p3 + nw3 + p3) + (r4 + p4 + nw4 + p4)
      let fu0 := diff3 (diff3 u0 bu0) csz2; let fu1 := diff3 (diff3 u1 bu1) csz2
      let fu2 := diff3 (diff3 u2 bu2) csz2; let fu3 := diff3 (diff3 u3 bu3) csz2; let fu4 := diff3 (diff3 u4 bu4) csz2
      let mf0 := minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 0
      let mf1 := minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 1
      let mf2 := minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 2
      let mf3 := minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 3
      let mf4 := minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 4
      let exPd :=
        (max (1 + p0 + pop3 fu0) (2 * (pop3 u0 + mf0) + r0 + qd0 - 11) - (1 + p0)) +
        (max (1 + p1 + pop3 fu1) (2 * (pop3 u1 + mf1) + r1 + qd1 - 11) - (1 + p1)) +
        (max (1 + p2 + pop3 fu2) (2 * (pop3 u2 + mf2) + r2 + qd2 - 11) - (1 + p2)) +
        (max (p3 + pop3 fu3) (2 * (pop3 u3 + mf3) + r3 + 2 + qd3 - 11) - p3) +
        (max (p4 + pop3 fu4) (2 * (pop3 u4 + mf4) + r4 + 2 + qd4 - 11) - p4)
      let r11_0 := 11 - r0 - qd0 - pop3 u0 - td0 - p0
      let r11_1 := 11 - r1 - qd1 - pop3 u1 - td1 - p1
      let r11_2 := 11 - r2 - qd2 - pop3 u2 - td2 - p2
      let r11_3 := 11 - r3 - 2 - qd3 - pop3 u3 - td3 - p3
      let r11_4 := 11 - r4 - 2 - qd4 - pop3 u4 - td4 - p4
      let mt0 := min (4 - p0) (r11_0 / 2); let mt1 := min (4 - p1) (r11_1 / 2)
      let mt2 := min (4 - p2) (r11_2 / 2); let mt3 := min (4 - p3) (r11_3 / 2); let mt4 := min (4 - p4) (r11_4 / 2)
      let sumMt := mt0 + mt1 + mt2 + mt3 + mt4
      let blkW := b2n (mt0 == 0) + b2n (mt1 == 0) * 2 + b2n (mt2 == 0) * 4 + b2n (mt3 == 0) * 8 + b2n (mt4 == 0) * 16
      let nv0 := nw0 + (if r0 == 5 then p0 else 0); let nv1 := nw1 + (if r1 == 5 then p1 else 0)
      let nv2 := nw2 + (if r2 == 5 then p2 else 0); let nv3 := nw3 + (if r3 == 5 then p3 else 0)
      let nv4 := nw4 + (if r4 == 5 then p4 else 0)
      let rq0 := reqCE0 bmask nv0 nv1 nv2 nv3 nv4 u0 u1 u2 u3 u4 0
      let rq1 := reqCE0 bmask nv0 nv1 nv2 nv3 nv4 u0 u1 u2 u3 u4 1
      let rq2 := reqCE0 bmask nv0 nv1 nv2 nv3 nv4 u0 u1 u2 u3 u4 2
      let sfAY := sumForcedAY fu0 fu1 fu2 fu3 fu4 badE
      let t2_0 := t2MinE0 m0 m1 m2 csz2 badE u0 u1 u2 u3 u4 (decide (1 ≤ r11_0)) (decide (1 ≤ r11_1)) (decide (1 ≤ r11_2)) (decide (1 ≤ r11_3)) (decide (1 ≤ r11_4)) 0
      let t2_1 := t2MinE0 m0 m1 m2 csz2 badE u0 u1 u2 u3 u4 (decide (1 ≤ r11_0)) (decide (1 ≤ r11_1)) (decide (1 ≤ r11_2)) (decide (1 ≤ r11_3)) (decide (1 ≤ r11_4)) 1
      let t2_2 := t2MinE0 m0 m1 m2 csz2 badE u0 u1 u2 u3 u4 (decide (1 ≤ r11_0)) (decide (1 ≤ r11_1)) (decide (1 ≤ r11_2)) (decide (1 ≤ r11_3)) (decide (1 ≤ r11_4)) 2
      let c2Ex := c2 t2_0 + c2 t2_1 + c2 t2_2
      let cy0 := min (ma0 - 1 - p0) (6 - (nw0 + p0)); let cy1 := min (ma1 - 1 - p1) (6 - (nw1 + p1))
      let cy2 := min (ma2 - 1 - p2) (6 - (nw2 + p2)); let cy3 := min (ma3 - p3) (6 - (nw3 + p3))
      let cy4 := min (ma4 - p4) (6 - (nw4 + p4))
      let ac0 := aCapE0 bu0 bu1 bu2 bu3 bu4 u0 u1 u2 u3 u4 cy0 cy1 cy2 cy3 cy4 0
      let ac1 := aCapE0 bu0 bu1 bu2 bu3 bu4 u0 u1 u2 u3 u4 cy0 cy1 cy2 cy3 cy4 1
      let ac2 := aCapE0 bu0 bu1 bu2 bu3 bu4 u0 u1 u2 u3 u4 cy0 cy1 cy2 cy3 cy4 2
      let sA := sAE0 bu0 bu1 bu2 bu3 bu4 u0 u1 u2 u3 u4 cy0 cy1 cy2 cy3 cy4
      let fAY0 := forcedAYc fu0 fu1 fu2 fu3 fu4 badE 0
      let fAY1 := forcedAYc fu0 fu1 fu2 fu3 fu4 badE 1
      let fAY2 := forcedAYc fu0 fu1 fu2 fu3 fu4 badE 2
      let maxT3 := min 12 ((120 - (sp0 + exPd + sfAY)) / 6)
      let mc := mcE0 m0 m1 m2 csz2 blkW t0 t1 t2
      let maxR3 := min (maxT3 - 3 - pop3 csz2) (min ((24 - P + sumMt) / 3) (4 * mc))
      let usedC2 := c2 t0 + c2 t1 + c2 t2 + c2Ex + tbl4E0 mc mpF P maxR3
      let remQ := 15 - usedC2
      let tt := t0 + t1 + t2 + t2_0 + t2_1 + t2_2
      let c0m := max rq0 (t0 + t2_0 + fAY0)
      let c1m := max rq1 (t1 + t2_1 + fAY1)
      let c2m := max rq2 (t2 + t2_2 + fAY2)
      let covMin := max (c0m + c1m + c2m) (tt + sfAY)
      4 ≤ maxR3 ∧ usedC2 ≤ 15 ∧
      c0m ≤ 6 ∧ c1m ≤ 6 ∧ c2m ≤ 6 ∧
      eRYW + tt + covMin ≤ 12 + P ∧
      2 * covMin ≤ (12 + P - eRYW) + sA + 2 * remQ ∧
      qNeedE0 csz2 rq0 rq1 rq2 t0 t1 t2 ac0 ac1 ac2 ≤ remQ),
    checkLeafE0 m0 m1 m2 ew badE p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 = true

private def CheckTripleE0Sound : Prop :=
  ∀ {m0 m1 m2 ew p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 : Nat}
    (hew : ew ≤ 511)
    (hdisj : disj10 ew (or10 512 (or10 (maskForb m0) (or10 (maskForb m1) (maskForb m2)))) = true)
    (hp0 : p0 ≤ maxPzE0 (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) (degW ew 0) 1)
    (hp1 : p1 ≤ maxPzE0 (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) (degW ew 1) 1)
    (hp2 : p2 ≤ maxPzE0 (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) (degW ew 2) 1)
    (hp3 : p3 ≤ maxPzE0 (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) (degW ew 3) 0)
    (hp4 : p4 ≤ maxPzE0 (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) (degW ew 4) 0)
    (hr0 : (if 0 < p0 then 5 else degW ew 0) ≤ r0 ∧ r0 ≤ (if 0 < p0 then 6 else degW ew 0))
    (hr1 : (if 0 < p1 then 5 else degW ew 1) ≤ r1 ∧ r1 ≤ (if 0 < p1 then 6 else degW ew 1))
    (hr2 : (if 0 < p2 then 5 else degW ew 2) ≤ r2 ∧ r2 ≤ (if 0 < p2 then 6 else degW ew 2))
    (hr3 : (if 0 < p3 then 5 else degW ew 3) ≤ r3 ∧ r3 ≤ (if 0 < p3 then 6 else degW ew 3))
    (hr4 : (if 0 < p4 then 5 else degW ew 4) ≤ r4 ∧ r4 ≤ (if 0 < p4 then 6 else degW ew 4))
    (hv0 : validW (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) (buW m0 m1 m2 0) (degW ew 0) 1 p0 r0 = true)
    (hv1 : validW (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) (buW m0 m1 m2 1) (degW ew 1) 1 p1 r1 = true)
    (hv2 : validW (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) (buW m0 m1 m2 2) (degW ew 2) 1 p2 r2 = true)
    (hv3 : validW (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) (buW m0 m1 m2 3) (degW ew 3) 0 p3 r3 = true)
    (hv4 : validW (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) (buW m0 m1 m2 4) (degW ew 4) 0 p4 r4 = true)
    (hov01 : bit ew 0 = true → 7 + ovOf p0 r0 p1 r1 ≤ uhOf0 (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) r0 + uhOf0 (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) r1)
    (hov02 : bit ew 1 = true → 7 + ovOf p0 r0 p2 r2 ≤ uhOf0 (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) r0 + uhOf0 (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) r2)
    (hov12 : bit ew 4 = true → 7 + ovOf p1 r1 p2 r2 ≤ uhOf0 (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) r1 + uhOf0 (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) r2)
    (hov03 : bit ew 2 = true → 7 + ovOf p0 r0 p3 r3 ≤ uhOf0 (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) r0 + uhOf0 (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) r3)
    (hov13 : bit ew 5 = true → 7 + ovOf p1 r1 p3 r3 ≤ uhOf0 (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) r1 + uhOf0 (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) r3)
    (hov23 : bit ew 7 = true → 7 + ovOf p2 r2 p3 r3 ≤ uhOf0 (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) r2 + uhOf0 (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) r3)
    (hov04 : bit ew 3 = true → 7 + ovOf p0 r0 p4 r4 ≤ uhOf0 (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) r0 + uhOf0 (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) r4)
    (hov14 : bit ew 6 = true → 7 + ovOf p1 r1 p4 r4 ≤ uhOf0 (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) r1 + uhOf0 (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) r4)
    (hov24 : bit ew 8 = true → 7 + ovOf p2 r2 p4 r4 ≤ uhOf0 (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) r2 + uhOf0 (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) r4)
    (_hpd0 : 15 + (r0 + 1 + p0 + (r0 - degW ew 0) + p0) ≤ 72)
    (_hpd1 : 15 + (r0 + 1 + p0 + (r0 - degW ew 0) + p0) + (r1 + 1 + p1 + (r1 - degW ew 1) + p1) ≤ 72)
    (_hpd2 : 15 + (r0 + 1 + p0 + (r0 - degW ew 0) + p0) + (r1 + 1 + p1 + (r1 - degW ew 1) + p1) + (r2 + 1 + p2 + (r2 - degW ew 2) + p2) ≤ 72)
    (_hpd3 : 15 + (r0 + 1 + p0 + (r0 - degW ew 0) + p0) + (r1 + 1 + p1 + (r1 - degW ew 1) + p1) + (r2 + 1 + p2 + (r2 - degW ew 2) + p2) + (r3 + p3 + (r3 - degW ew 3) + p3) ≤ 72)
    (hleaf : checkLeafE0 m0 m1 m2 ew (or10 ew (or10 512 (or10 (maskForb m0) (or10 (maskForb m1) (maskForb m2)))))
      p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 = true),
    checkTripleE0 m0 m1 m2 = true

private def E0Sound : Prop := CheckLeafE0Sound ∧ CheckTripleE0Sound

end A0E0Decide

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1
open E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H2
def H1 : Prop := A0E0Decide.E0Sound
def H2 : Prop := A0E0Decide.E0Sound → DpE0Ok → TriplesOk → ∀ (L M : S), QuadFrame L → QuadCore L M → ∀ (c : Paint M 7), Proper c → (∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c') → (∀ i : I, 1 ≤ csz c i) → (∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) → ∀ v, rdeg M D v ≤ 6) → ∀ (A : Assign), Valid c A → (∀ D, Valid c D → phi M A ≤ phi M D) → ∀ x : V, rdeg M A x = 6 → ac A x = 3 → td M x = 0 → (a0_Y5 M c A x).card = 0 → ∃ t : Nat × Nat × Nat, (t ∈ triples1 ∨ t ∈ triples2 ∨ t ∈ triples3 ∨ t ∈ triples4) ∧ checkTripleE0 t.1 t.2.1 t.2.2 = true
theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H4 := fun h1 h2 => h2 h1
end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1
