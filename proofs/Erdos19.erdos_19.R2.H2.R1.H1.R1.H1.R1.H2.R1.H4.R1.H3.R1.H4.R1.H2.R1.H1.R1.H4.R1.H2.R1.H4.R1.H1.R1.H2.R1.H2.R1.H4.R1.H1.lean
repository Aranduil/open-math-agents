import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1
open private A0Ny23Decide.CheckLeafNySound A0Ny23Decide.CheckTripleNySound A0Ny23Decide.NySound from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1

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
open E19H4Absorb7Pd9H2

private lemma anyUp_eq_true {n lo x : Nat} {f : Nat → Bool}
    (h1 : lo ≤ x) (h2 : x < lo + n) (hx : f x = true) :
    anyUp n lo f = true := by
  induction n generalizing lo with
  | zero => omega
  | succ k ih =>
    unfold anyUp
    by_cases h : lo = x
    · subst h; simp [hx]
    · simp only [Bool.or_eq_true]; exact Or.inr (ih (by omega) (by omega))

private lemma anyUp_exists {n lo : Nat} {f : Nat → Bool}
    (h : anyUp n lo f = true) : ∃ x, lo ≤ x ∧ x < lo + n ∧ f x = true := by
  induction n generalizing lo with
  | zero => simp [anyUp] at h
  | succ k ih =>
    unfold anyUp at h; simp only [Bool.or_eq_true] at h
    rcases h with h0 | h1
    · exact ⟨lo, le_rfl, by omega, h0⟩
    · obtain ⟨x, hx1, hx2, hfx⟩ := ih h1
      exact ⟨x, by omega, by omega, hfx⟩

private lemma anyRange_eq_true {lo hi x : Nat} {f : Nat → Bool}
    (hlo : lo ≤ x) (hhi : x ≤ hi) (hx : f x = true) :
    anyRange lo hi f = true := by
  unfold anyRange; rw [if_pos (by omega)]
  exact anyUp_eq_true hlo (by omega) hx

private lemma anyRange_exists {lo hi : Nat} {f : Nat → Bool}
    (h : anyRange lo hi f = true) : ∃ x, lo ≤ x ∧ x ≤ hi ∧ f x = true := by
  unfold anyRange at h
  split_ifs at h with hle
  obtain ⟨x, hx1, hx2, hfx⟩ := anyUp_exists h
  exact ⟨x, hx1, by omega, hfx⟩

private lemma allUp_of_eq_true {n lo : Nat} {f : Nat → Bool}
    (hall : allUp n lo f = true) (x : Nat) (h1 : lo ≤ x) (h2 : x < lo + n) : f x = true := by
  induction n generalizing lo with
  | zero => omega
  | succ k ih =>
    unfold allUp at hall
    simp only [Bool.and_eq_true] at hall
    by_cases h : lo = x
    · subst h; exact hall.1
    · exact ih hall.2 (by omega) (by omega)

private lemma anyF_eq_true {forb b : Bool} {f : Bool → Bool}
    (hdisj : (!(b && forb)) = true) (hb : f b = true) : anyF forb f = true := by
  unfold anyF
  cases forb <;> cases b <;> simp_all

private lemma maxIndepW_ge {wMask badE s : Nat} (hs : s ≤ 31)
    (hsub : sub5 s wMask = true) (hdisj : disj10 (maskForb s) badE = true) :
    min 3 (pop5 s) ≤ maxIndepW wMask badE := by
  have hcheck : ∀ (w0 w1 w2 w3 w4 s0 s1 s2 s3 s4 : Bool)
      (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool),
      (!s0 || w0) = true → (!s1 || w1) = true → (!s2 || w2) = true → (!s3 || w3) = true → (!s4 || w4) = true →
      (!(s0 && s1 && b0)) = true → (!(s0 && s2 && b1)) = true → (!(s0 && s3 && b2)) = true → (!(s0 && s4 && b3)) = true →
      (!(s1 && s2 && b4)) = true → (!(s1 && s3 && b5)) = true → (!(s1 && s4 && b6)) = true →
      (!(s2 && s3 && b7)) = true → (!(s2 && s4 && b8)) = true → (!(s3 && s4 && b9)) = true →
      min 3 (b2n s0 + b2n s1 + b2n s2 + b2n s3 + b2n s4) ≤
      (if (w0 && w1 && w2 && !b0 && !b1 && !b4) || (w0 && w1 && w3 && !b0 && !b2 && !b5) ||
          (w0 && w1 && w4 && !b0 && !b3 && !b6) || (w0 && w2 && w3 && !b1 && !b2 && !b7) ||
          (w0 && w2 && w4 && !b1 && !b3 && !b8) || (w0 && w3 && w4 && !b2 && !b3 && !b9) ||
          (w1 && w2 && w3 && !b4 && !b5 && !b7) || (w1 && w2 && w4 && !b4 && !b6 && !b8) ||
          (w1 && w3 && w4 && !b5 && !b6 && !b9) || (w2 && w3 && w4 && !b7 && !b8 && !b9) then 3
       else if (w0 && w1 && !b0) || (w0 && w2 && !b1) || (w0 && w3 && !b2) || (w0 && w4 && !b3) ||
               (w1 && w2 && !b4) || (w1 && w3 && !b5) || (w1 && w4 && !b6) ||
               (w2 && w3 && !b7) || (w2 && w4 && !b8) || (w3 && w4 && !b9) then 2
       else if w0 || w1 || w2 || w3 || w4 then 1 else 0) := by
    intro w0 w1 w2 w3 w4 s0 s1 s2 s3 s4 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
    intro hw0 hw1 hw2 hw3 hw4 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    have hs_ge3 : 3 ≤ b2n s0 + b2n s1 + b2n s2 + b2n s3 + b2n s4 →
        (s0 && s1 && s2) = true ∨ (s0 && s1 && s3) = true ∨ (s0 && s1 && s4) = true ∨
        (s0 && s2 && s3) = true ∨ (s0 && s2 && s4) = true ∨ (s0 && s3 && s4) = true ∨
        (s1 && s2 && s3) = true ∨ (s1 && s2 && s4) = true ∨ (s1 && s3 && s4) = true ∨
        (s2 && s3 && s4) = true := by
      cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;> cases s4 <;> simp [b2n]
    have hs_ge2 : 2 ≤ b2n s0 + b2n s1 + b2n s2 + b2n s3 + b2n s4 →
        (s0 && s1) = true ∨ (s0 && s2) = true ∨ (s0 && s3) = true ∨ (s0 && s4) = true ∨
        (s1 && s2) = true ∨ (s1 && s3) = true ∨ (s1 && s4) = true ∨
        (s2 && s3) = true ∨ (s2 && s4) = true ∨ (s3 && s4) = true := by
      cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;> cases s4 <;> simp [b2n]
    have hs_ge1 : 1 ≤ b2n s0 + b2n s1 + b2n s2 + b2n s3 + b2n s4 →
        s0 = true ∨ s1 = true ∨ s2 = true ∨ s3 = true ∨ s4 = true := by
      cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;> cases s4 <;> simp [b2n]
    have imp1 (x y : Bool) (h : (!x || y) = true) (hx : x = true) : y = true := by subst hx; simpa using h
    have impE (x y b : Bool) (h : (!(x && y && b)) = true) (hx : x = true) (hy : y = true) : (!b) = true := by subst hx hy; simpa using h
    have mk3 (xa xb xc wa wb wc ba bb bc : Bool) (h1 : (!xa || wa) = true) (h2 : (!xb || wb) = true) (h3 : (!xc || wc) = true)
        (e1 : (!(xa && xb && ba)) = true) (e2 : (!(xa && xc && bb)) = true) (e3 : (!(xb && xc && bc)) = true)
        (hs : (xa && xb && xc) = true) : (wa && wb && wc && !ba && !bb && !bc) = true := by
      simp only [Bool.and_eq_true] at hs
      rw [imp1 _ _ h1 hs.1.1, imp1 _ _ h2 hs.1.2, imp1 _ _ h3 hs.2,
          impE _ _ _ e1 hs.1.1 hs.1.2, impE _ _ _ e2 hs.1.1 hs.2, impE _ _ _ e3 hs.1.2 hs.2]; rfl
    have mk2 (xa xb wa wb ba : Bool) (h1 : (!xa || wa) = true) (h2 : (!xb || wb) = true)
        (e1 : (!(xa && xb && ba)) = true) (hs : (xa && xb) = true) : (wa && wb && !ba) = true := by
      simp only [Bool.and_eq_true] at hs
      rw [imp1 _ _ h1 hs.1, imp1 _ _ h2 hs.2, impE _ _ _ e1 hs.1 hs.2]; rfl
    split_ifs with h3t h2t h1t
    · omega
    · by_cases hge3 : 3 ≤ b2n s0 + b2n s1 + b2n s2 + b2n s3 + b2n s4
      · exfalso; apply h3t
        simp only [Bool.or_eq_true]
        rcases hs_ge3 hge3 with h | h | h | h | h | h | h | h | h | h
        · left; left; left; left; left; left; left; left; left; exact mk3 _ _ _ _ _ _ _ _ _ hw0 hw1 hw2 h0 h1 h4 h
        · left; left; left; left; left; left; left; left; right; exact mk3 _ _ _ _ _ _ _ _ _ hw0 hw1 hw3 h0 h2 h5 h
        · left; left; left; left; left; left; left; right; exact mk3 _ _ _ _ _ _ _ _ _ hw0 hw1 hw4 h0 h3 h6 h
        · left; left; left; left; left; left; right; exact mk3 _ _ _ _ _ _ _ _ _ hw0 hw2 hw3 h1 h2 h7 h
        · left; left; left; left; left; right; exact mk3 _ _ _ _ _ _ _ _ _ hw0 hw2 hw4 h1 h3 h8 h
        · left; left; left; left; right; exact mk3 _ _ _ _ _ _ _ _ _ hw0 hw3 hw4 h2 h3 h9 h
        · left; left; left; right; exact mk3 _ _ _ _ _ _ _ _ _ hw1 hw2 hw3 h4 h5 h7 h
        · left; left; right; exact mk3 _ _ _ _ _ _ _ _ _ hw1 hw2 hw4 h4 h6 h8 h
        · left; right; exact mk3 _ _ _ _ _ _ _ _ _ hw1 hw3 hw4 h5 h6 h9 h
        · right; exact mk3 _ _ _ _ _ _ _ _ _ hw2 hw3 hw4 h7 h8 h9 h
      · omega
    · by_cases hge2 : 2 ≤ b2n s0 + b2n s1 + b2n s2 + b2n s3 + b2n s4
      · exfalso; apply h2t
        simp only [Bool.or_eq_true]
        rcases hs_ge2 hge2 with h | h | h | h | h | h | h | h | h | h
        · left; left; left; left; left; left; left; left; left; exact mk2 _ _ _ _ _ hw0 hw1 h0 h
        · left; left; left; left; left; left; left; left; right; exact mk2 _ _ _ _ _ hw0 hw2 h1 h
        · left; left; left; left; left; left; left; right; exact mk2 _ _ _ _ _ hw0 hw3 h2 h
        · left; left; left; left; left; left; right; exact mk2 _ _ _ _ _ hw0 hw4 h3 h
        · left; left; left; left; left; right; exact mk2 _ _ _ _ _ hw1 hw2 h4 h
        · left; left; left; left; right; exact mk2 _ _ _ _ _ hw1 hw3 h5 h
        · left; left; left; right; exact mk2 _ _ _ _ _ hw1 hw4 h6 h
        · left; left; right; exact mk2 _ _ _ _ _ hw2 hw3 h7 h
        · left; right; exact mk2 _ _ _ _ _ hw2 hw4 h8 h
        · right; exact mk2 _ _ _ _ _ hw3 hw4 h9 h
      · omega
    · by_cases h1' : 1 ≤ b2n s0 + b2n s1 + b2n s2 + b2n s3 + b2n s4
      · exfalso; apply h1t
        simp only [Bool.or_eq_true]
        rcases hs_ge1 h1' with h | h | h | h | h
        · left; left; left; left; exact imp1 _ _ hw0 h
        · left; left; left; right; exact imp1 _ _ hw1 h
        · left; left; right; exact imp1 _ _ hw2 h
        · left; right; exact imp1 _ _ hw3 h
        · right; exact imp1 _ _ hw4 h
      · omega
  have hmf : bit (maskForb s) 0 = (bit s 0 && bit s 1) ∧ bit (maskForb s) 1 = (bit s 0 && bit s 2) ∧
      bit (maskForb s) 2 = (bit s 0 && bit s 3) ∧ bit (maskForb s) 3 = (bit s 0 && bit s 4) ∧
      bit (maskForb s) 4 = (bit s 1 && bit s 2) ∧ bit (maskForb s) 5 = (bit s 1 && bit s 3) ∧
      bit (maskForb s) 6 = (bit s 1 && bit s 4) ∧ bit (maskForb s) 7 = (bit s 2 && bit s 3) ∧
      bit (maskForb s) 8 = (bit s 2 && bit s 4) ∧ bit (maskForb s) 9 = (bit s 3 && bit s 4) := by
    have hall : (List.range 32).all (fun m =>
      (bit (maskForb m) 0 == (bit m 0 && bit m 1)) && (bit (maskForb m) 1 == (bit m 0 && bit m 2)) &&
      (bit (maskForb m) 2 == (bit m 0 && bit m 3)) && (bit (maskForb m) 3 == (bit m 0 && bit m 4)) &&
      (bit (maskForb m) 4 == (bit m 1 && bit m 2)) && (bit (maskForb m) 5 == (bit m 1 && bit m 3)) &&
      (bit (maskForb m) 6 == (bit m 1 && bit m 4)) && (bit (maskForb m) 7 == (bit m 2 && bit m 3)) &&
      (bit (maskForb m) 8 == (bit m 2 && bit m 4)) && (bit (maskForb m) 9 == (bit m 3 && bit m 4))) = true := by decide +kernel
    have hm := List.all_eq_true.mp hall s (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    exact ⟨hm.1.1.1.1.1.1.1.1.1, hm.1.1.1.1.1.1.1.1.2, hm.1.1.1.1.1.1.1.2, hm.1.1.1.1.1.1.2,
      hm.1.1.1.1.1.2, hm.1.1.1.1.2, hm.1.1.1.2, hm.1.1.2, hm.1.2, hm.2⟩
  unfold sub5 at hsub; simp only [Bool.and_eq_true] at hsub
  unfold disj10 at hdisj; simp only [Bool.and_eq_true] at hdisj
  rw [hmf.1, hmf.2.1, hmf.2.2.1, hmf.2.2.2.1, hmf.2.2.2.2.1, hmf.2.2.2.2.2.1, hmf.2.2.2.2.2.2.1,
      hmf.2.2.2.2.2.2.2.1, hmf.2.2.2.2.2.2.2.2.1, hmf.2.2.2.2.2.2.2.2.2] at hdisj
  unfold pop5 maxIndepW
  exact hcheck _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hsub.1.1.1.1 hsub.1.1.1.2 hsub.1.1.2 hsub.1.2 hsub.2
    hdisj.1.1.1.1.1.1.1.1.1 hdisj.1.1.1.1.1.1.1.1.2 hdisj.1.1.1.1.1.1.1.2 hdisj.1.1.1.1.1.1.2
    hdisj.1.1.1.1.1.2 hdisj.1.1.1.1.2 hdisj.1.1.1.2 hdisj.1.1.2 hdisj.1.2 hdisj.2

private lemma dpNy_le_999 (hDp : DpNyOk) {t P e R : Nat} (ht : t ≤ 4) (hP : P ≤ 16) (he : e ≤ 3) (hR : R ≤ 12) :
    dpNy t P e R ≤ 999 := by
  have c1 := allUp_of_eq_true hDp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t (Nat.zero_le _) (by omega)
  have c2 := allUp_of_eq_true c1 P (Nat.zero_le _) (by omega)
  have c3 := allUp_of_eq_true c2 e (Nat.zero_le _) (by omega)
  have c4 := allUp_of_eq_true c3 R (Nat.zero_le _) (by omega)
  exact Nat.le_of_ble_eq_true c4

private lemma dpNy_step (hDp : DpNyOk) {t P e R p q k : Nat}
    (ht : t < 4) (hP : P + p ≤ 16) (he : e + q ≤ 3) (hR : R + k ≤ 12)
    (hp : p ≤ 4) (hq : q ≤ 3) (hk : k ≤ 3) :
    dpNy (t + 1) (P + p) (e + q) (R + k) ≤ dpNy t P e R + colCostNy p q k := by
  have hle := dpNy_le_999 hDp (t := t + 1) (P := P + p) (e := e + q) (R := R + k) (by omega) hP he hR
  by_cases hbase : dpNy t P e R = 999
  · omega
  by_cases hcc : colCostNy p q k = 999
  · omega
  have hrow : dpNyStepTE t e = true := by
    have he_le : e ≤ 3 := by omega
    interval_cases t <;> interval_cases e
    · exact hDp.1
    · exact hDp.2.1
    · exact hDp.2.2.1
    · exact hDp.2.2.2.1
    · exact hDp.2.2.2.2.1
    · exact hDp.2.2.2.2.2.1
    · exact hDp.2.2.2.2.2.2.1
    · exact hDp.2.2.2.2.2.2.2.1
    · exact hDp.2.2.2.2.2.2.2.2.1
    · exact hDp.2.2.2.2.2.2.2.2.2.1
    · exact hDp.2.2.2.2.2.2.2.2.2.2.1
    · exact hDp.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hDp.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hDp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hDp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hDp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have c2 := allUp_of_eq_true hrow P (Nat.zero_le _) (by omega)
  have c3 := allUp_of_eq_true c2 R (Nat.zero_le _) (by omega)
  dsimp only at c3
  rw [if_neg (by simp [hbase])] at c3
  have c4 := allUp_of_eq_true c3 p (Nat.zero_le _) (by omega)
  have c5 := allUp_of_eq_true c4 q (Nat.zero_le _) (by omega)
  have c6 := allUp_of_eq_true c5 k (Nat.zero_le _) (by omega)
  rw [if_pos (by simp [hP, he, hR])] at c6
  rw [if_neg (by simp [hcc])] at c6
  exact Nat.le_of_ble_eq_true c6

private lemma tbl4Ny_le_dp (hDp : DpNyOk) {P e R1 R2 : Nat}
    (hP : P ≤ 16) (he : e ≤ 3) (hR1 : R1 ≤ R2) (hR2 : R2 ≤ 12) :
    tbl4Ny P e R2 ≤ dpNy 4 P e R1 := by
  have c1 := allUp_of_eq_true hDp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 P (Nat.zero_le _) (by omega)
  have c2 := allUp_of_eq_true c1 e (Nat.zero_le _) (by omega)
  have c3 := allUp_of_eq_true c2 R1 (Nat.zero_le _) (by omega)
  have c4 := allUp_of_eq_true c3 R2 (Nat.zero_le _) (by omega)
  rw [if_pos hR1] at c4; exact Nat.le_of_ble_eq_true c4

private lemma tbl4Ny_mono (hDp : DpNyOk) {P e R1 R2 : Nat}
    (hP : P ≤ 16) (he : e ≤ 3) (hR1 : R1 ≤ R2) (hR2 : R2 ≤ 12) :
    tbl4Ny P e R2 ≤ tbl4Ny P e R1 := by
  have c1 := allUp_of_eq_true hDp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 P (Nat.zero_le _) (by omega)
  have c2 := allUp_of_eq_true c1 e (Nat.zero_le _) (by omega)
  have c3 := allUp_of_eq_true c2 R1 (Nat.zero_le _) (by omega)
  have c4 := allUp_of_eq_true c3 R2 (Nat.zero_le _) (by omega)
  rw [if_pos hR1] at c4; exact Nat.le_of_ble_eq_true c4

private lemma tbl4Ny_sound (hDp : DpNyOk) {p0 p1 p2 p3 q0 q1 q2 q3 k0 k1 k2 k3 Rmax : Nat}
    (hq_tot : q0 + q1 + q2 + q3 ≤ 3)
    (h0 : p0 + 2 * q0 ≤ 6 ∧ 1 ≤ k0 ∧ k0 ≤ 3 ∧ 2 * p0 + 2 * q0 + 3 * k0 ≤ 11)
    (h1 : p1 + 2 * q1 ≤ 6 ∧ 1 ≤ k1 ∧ k1 ≤ 3 ∧ 2 * p1 + 2 * q1 + 3 * k1 ≤ 11)
    (h2 : p2 + 2 * q2 ≤ 6 ∧ 1 ≤ k2 ∧ k2 ≤ 3 ∧ 2 * p2 + 2 * q2 + 3 * k2 ≤ 11)
    (h3 : p3 + 2 * q3 ≤ 6 ∧ 1 ≤ k3 ∧ k3 ≤ 3 ∧ 2 * p3 + 2 * q3 + 3 * k3 ≤ 11)
    (hR : k0 + k1 + k2 + k3 ≤ Rmax) (hR12 : Rmax ≤ 12) :
    tbl4Ny (p0 + p1 + p2 + p3) (q0 + q1 + q2 + q3) Rmax ≤
      minC2 k0 (6 - p0 - 2 * q0) + minC2 k1 (6 - p1 - 2 * q1) +
      minC2 k2 (6 - p2 - 2 * q2) + minC2 k3 (6 - p3 - 2 * q3) := by
  have hc (p q k : Nat) (h : p + 2 * q ≤ 6 ∧ 1 ≤ k ∧ k ≤ 3 ∧ 2 * p + 2 * q + 3 * k ≤ 11) :
      colCostNy p q k = minC2 k (6 - p - 2 * q) := by
    unfold colCostNy; rw [if_neg (by simp; omega)]
  have s0 : dpNy 1 p0 q0 k0 ≤ minC2 k0 (6 - p0 - 2 * q0) := by
    have := dpNy_step hDp (t := 0) (P := 0) (e := 0) (R := 0) (p := p0) (q := q0) (k := k0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [Nat.zero_add, Nat.zero_add, Nat.zero_add, hc p0 q0 k0 h0] at this
    have hz : dpNy 0 0 0 0 = 0 := by rfl
    rw [hz] at this; simpa using this
  have s1 : dpNy 2 (p0 + p1) (q0 + q1) (k0 + k1) ≤ dpNy 1 p0 q0 k0 + minC2 k1 (6 - p1 - 2 * q1) := by
    have := dpNy_step hDp (t := 1) (P := p0) (e := q0) (R := k0) (p := p1) (q := q1) (k := k1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hc p1 q1 k1 h1] at this; exact this
  have s2 : dpNy 3 (p0 + p1 + p2) (q0 + q1 + q2) (k0 + k1 + k2) ≤
      dpNy 2 (p0 + p1) (q0 + q1) (k0 + k1) + minC2 k2 (6 - p2 - 2 * q2) := by
    have := dpNy_step hDp (t := 2) (P := p0 + p1) (e := q0 + q1) (R := k0 + k1) (p := p2) (q := q2) (k := k2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hc p2 q2 k2 h2] at this; exact this
  have s3 : dpNy 4 (p0 + p1 + p2 + p3) (q0 + q1 + q2 + q3) (k0 + k1 + k2 + k3) ≤
      dpNy 3 (p0 + p1 + p2) (q0 + q1 + q2) (k0 + k1 + k2) + minC2 k3 (6 - p3 - 2 * q3) := by
    have := dpNy_step hDp (t := 3) (P := p0 + p1 + p2) (e := q0 + q1 + q2) (R := k0 + k1 + k2) (p := p3) (q := q3) (k := k3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hc p3 q3 k3 h3] at this; exact this
  have st := tbl4Ny_le_dp hDp (P := p0 + p1 + p2 + p3) (e := q0 + q1 + q2 + q3) (R1 := k0 + k1 + k2 + k3) (R2 := Rmax) (by omega) hq_tot hR hR12
  omega

private lemma mem_of_inTriples {a b c : Nat} : ∀ {l : List (Nat × Nat × Nat)}, inTriples a b c l = true → (a, b, c) ∈ l
  | [], h => by cases h
  | (x, y, z) :: rest, h => by
    unfold inTriples at h
    rcases Bool.or_eq_true_iff.mp h with heq | hrest
    · simp only [Bool.and_eq_true, beq_iff_eq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_inTriples hrest)

private lemma mem_triples_of_valid (hTr : TriplesOk) {m0 m1 m2 : Nat}
    (h0 : m0 ≤ 31 ∧ bit m0 0 = false ∧ pop5 (and5 m0 24) ≤ 1 ∧ pop5 m0 ≤ 4)
    (h1 : m1 ≤ 31 ∧ bit m1 1 = false ∧ pop5 (and5 m1 24) ≤ 1 ∧ pop5 m1 ≤ 4)
    (h2 : m2 ≤ 31 ∧ bit m2 2 = false ∧ pop5 (and5 m2 24) ≤ 1 ∧ pop5 m2 ≤ 4)
    (hov01 : pop5 (and5 m0 m1) ≤ 1) (hov02 : pop5 (and5 m0 m2) ≤ 1) (hov12 : pop5 (and5 m1 m2) ≤ 1)
    (hcan : a0_isCanon m0 m1 m2 = true) :
    (m0, m1, m2) ∈ triples1 ∨ (m0, m1, m2) ∈ triples2 ∨ (m0, m1, m2) ∈ triples3 ∨ (m0, m1, m2) ∈ triples4 := by
  have c0 : memTriplesRow m0 = true := List.all_eq_true.mp hTr m0 (List.mem_range.mpr (by omega))
  unfold memTriplesRow at c0
  rw [if_neg (by simp [h0.2.1]; omega)] at c0
  have c1 := allUp_of_eq_true c0 m1 (Nat.zero_le _) (by omega)
  rw [if_neg (by simp [h1.2.1]; omega)] at c1
  have c2 := allUp_of_eq_true c1 m2 (Nat.zero_le _) (by omega)
  rw [if_neg (by simp [h2.2.1, hcan]; omega)] at c2
  simp only [Bool.or_eq_true] at c2
  rcases c2 with ((h | h) | h) | h
  · exact Or.inl (mem_of_inTriples h)
  · exact Or.inr (Or.inl (mem_of_inTriples h))
  · exact Or.inr (Or.inr (Or.inl (mem_of_inTriples h)))
  · exact Or.inr (Or.inr (Or.inr (mem_of_inTriples h)))

private lemma checkTripleNy_all_false (hTr : TriplesOk) (h1 : G1) (h2 : G2) (h3 : G3) (h4 : G4)
    {m0 m1 m2 : Nat}
    (hm0 : m0 ≤ 31 ∧ bit m0 0 = false ∧ pop5 (and5 m0 24) ≤ 1 ∧ pop5 m0 ≤ 4)
    (hm1 : m1 ≤ 31 ∧ bit m1 1 = false ∧ pop5 (and5 m1 24) ≤ 1 ∧ pop5 m1 ≤ 4)
    (hm2 : m2 ≤ 31 ∧ bit m2 2 = false ∧ pop5 (and5 m2 24) ≤ 1 ∧ pop5 m2 ≤ 4)
    (hov01 : pop5 (and5 m0 m1) ≤ 1) (hov02 : pop5 (and5 m0 m2) ≤ 1) (hov12 : pop5 (and5 m1 m2) ≤ 1)
    (hcan : a0_isCanon m0 m1 m2 = true) :
    checkTripleNy m0 m1 m2 = false := by
  have hmem := mem_triples_of_valid hTr hm0 hm1 hm2 hov01 hov02 hov12 hcan
  rcases hmem with h | h | h | h
  · have := List.all_eq_true.mp h1 (m0, m1, m2) h; simpa using this
  · have := List.all_eq_true.mp h2 (m0, m1, m2) h; simpa using this
  · have := List.all_eq_true.mp h3 (m0, m1, m2) h; simpa using this
  · have := List.all_eq_true.mp h4 (m0, m1, m2) h; simpa using this


private lemma sub3_pop3_le {a b : Nat} (ha : a ≤ 7) (hb : b ≤ 7) (hs : sub3 a b = true) :
    pop3 a ≤ pop3 b := by
  interval_cases a <;> interval_cases b <;> revert hs <;> decide

private lemma buW_le (m0 m1 m2 v : Nat) : buW m0 m1 m2 v ≤ 7 := by
  have hb : ∀ b : Bool, b2n b ≤ 1 := fun b => by cases b <;> decide
  match v with
  | 0 => simp only [buW]; have := hb (bit m1 0); have := hb (bit m2 0); omega
  | 1 => simp only [buW]; have := hb (bit m0 1); have := hb (bit m2 1); omega
  | 2 => simp only [buW]; have := hb (bit m0 2); have := hb (bit m1 2); omega
  | 3 => simp only [buW]; have := hb (bit m0 3); have := hb (bit m1 3); have := hb (bit m2 3); omega
  | _ + 4 => simp only [buW]; have := hb (bit m0 4); have := hb (bit m1 4); have := hb (bit m2 4); omega

private lemma hc2_mono {a b : Nat} (h : a ≤ b) : c2 a ≤ c2 b := by
  unfold c2; exact Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

private lemma bit_mask3 (b0 b1 b2 : Bool) :
    let m := b2n b0 + 2 * b2n b1 + 4 * b2n b2
    m ≤ 7 ∧ bit m 0 = b0 ∧ bit m 1 = b1 ∧ bit m 2 = b2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide

private lemma bit_mask5 (b0 b1 b2 b3 b4 : Bool) :
    let m := b2n b0 + 2 * b2n b1 + 4 * b2n b2 + 8 * b2n b3 + 16 * b2n b4
    m ≤ 31 ∧ bit m 0 = b0 ∧ bit m 1 = b1 ∧ bit m 2 = b2 ∧ bit m 3 = b3 ∧ bit m 4 = b4 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

private lemma bit_or10_eq (a b : Nat) (_ha : a ≤ 1023) (_hb : b ≤ 1023) (e : Nat) (he : e < 10) :
    bit (or10 a b) e = (bit a e || bit b e) := by
  have hb : ∀ x : Bool, b2n x ≤ 1 := fun x => by cases x <;> decide
  have h0 := hb (bit a 0 || bit b 0); have h1 := hb (bit a 1 || bit b 1)
  have h2 := hb (bit a 2 || bit b 2); have h3 := hb (bit a 3 || bit b 3)
  have h4 := hb (bit a 4 || bit b 4); have h5 := hb (bit a 5 || bit b 5)
  have h6 := hb (bit a 6 || bit b 6); have h7 := hb (bit a 7 || bit b 7)
  have h8 := hb (bit a 8 || bit b 8); have h9 := hb (bit a 9 || bit b 9)
  have hbit (k : Nat) (x : Bool) (m : Nat) (hm : (m / 2 ^ k) % 2 = b2n x) : bit m k = x := by
    unfold bit; rw [hm]; cases x <;> rfl
  unfold or10
  interval_cases e <;> apply hbit <;> omega

private lemma or10_le (a b : Nat) : or10 a b ≤ 1023 := by
  unfold or10
  have h : ∀ x : Bool, b2n x ≤ 1 := fun x => by cases x <;> decide
  have := h (bit a 0 || bit b 0); have := h (bit a 1 || bit b 1)
  have := h (bit a 2 || bit b 2); have := h (bit a 3 || bit b 3)
  have := h (bit a 4 || bit b 4); have := h (bit a 5 || bit b 5)
  have := h (bit a 6 || bit b 6); have := h (bit a 7 || bit b 7)
  have := h (bit a 8 || bit b 8); have := h (bit a 9 || bit b 9)
  omega

private lemma maskForb_le (m : Nat) : maskForb m ≤ 1023 := by
  unfold maskForb
  have h : ∀ b : Bool, b2n b ≤ 1 := fun b => by cases b <;> decide
  have := h (bit m 0 && bit m 1); have := h (bit m 0 && bit m 2); have := h (bit m 0 && bit m 3)
  have := h (bit m 0 && bit m 4); have := h (bit m 1 && bit m 2); have := h (bit m 1 && bit m 3)
  have := h (bit m 1 && bit m 4); have := h (bit m 2 && bit m 3); have := h (bit m 2 && bit m 4)
  have := h (bit m 3 && bit m 4); omega

private lemma disj10_iff (a b : Nat) :
    disj10 a b = true ↔ ∀ e < 10, !(bit a e && bit b e) = true := by
  unfold disj10
  simp only [Bool.and_eq_true]
  constructor
  · intro h e he; interval_cases e <;> simp_all
  · intro h
    have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
    have h3 := h 3 (by omega); have h4 := h 4 (by omega); have h5 := h 5 (by omega)
    have h6 := h 6 (by omega); have h7 := h 7 (by omega); have h8 := h 8 (by omega)
    have h9 := h 9 (by omega)
    simp_all

private lemma disj10_or10_right {a b c : Nat} (hb : b ≤ 1023) (hc : c ≤ 1023)
    (hab : disj10 a b = true) (hac : disj10 a c = true) :
    disj10 a (or10 b c) = true := by
  rw [disj10_iff] at hab hac ⊢
  intro e he
  rw [bit_or10_eq b c hb hc e he]
  have h1 := hab e he; have h2 := hac e he
  cases ha : bit a e <;> cases hb' : bit b e <;> cases hc' : bit c e <;> simp [ha, hb', hc'] at h1 h2 ⊢

private lemma sub3_of_bits {a b : Nat}
    (h0 : bit a 0 = true → bit b 0 = true)
    (h1 : bit a 1 = true → bit b 1 = true)
    (h2 : bit a 2 = true → bit b 2 = true) : sub3 a b = true := by
  unfold sub3; cases ha0 : bit a 0 <;> cases ha1 : bit a 1 <;> cases ha2 : bit a 2 <;> simp_all

private lemma sub5_of_bits {a b : Nat}
    (h0 : bit a 0 = true → bit b 0 = true) (h1 : bit a 1 = true → bit b 1 = true)
    (h2 : bit a 2 = true → bit b 2 = true) (h3 : bit a 3 = true → bit b 3 = true)
    (h4 : bit a 4 = true → bit b 4 = true) : sub5 a b = true := by
  unfold sub5
  cases ha0 : bit a 0 <;> cases ha1 : bit a 1 <;> cases ha2 : bit a 2 <;>
  cases ha3 : bit a 3 <;> cases ha4 : bit a 4 <;> simp_all

private lemma bit_and5_eq (a b k : Nat) (hk : k < 5) : bit (and5 a b) k = (bit a k && bit b k) := by
  unfold and5
  have h := bit_mask5 (bit a 0 && bit b 0) (bit a 1 && bit b 1) (bit a 2 && bit b 2) (bit a 3 && bit b 3) (bit a 4 && bit b 4)
  have heq : b2n (bit a 0 && bit b 0) + b2n (bit a 1 && bit b 1) * 2 + b2n (bit a 2 && bit b 2) * 4 +
      b2n (bit a 3 && bit b 3) * 8 + b2n (bit a 4 && bit b 4) * 16 =
      b2n (bit a 0 && bit b 0) + 2 * b2n (bit a 1 && bit b 1) + 4 * b2n (bit a 2 && bit b 2) +
      8 * b2n (bit a 3 && bit b 3) + 16 * b2n (bit a 4 && bit b 4) := by ring
  rw [heq]; interval_cases k
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2

private lemma pop5_and5 (a b : Nat) :
    pop5 (and5 a b) = b2n (bit a 0 && bit b 0) + b2n (bit a 1 && bit b 1) +
      b2n (bit a 2 && bit b 2) + b2n (bit a 3 && bit b 3) + b2n (bit a 4 && bit b 4) := by
  unfold pop5
  rw [bit_and5_eq a b 0 (by omega), bit_and5_eq a b 1 (by omega), bit_and5_eq a b 2 (by omega),
      bit_and5_eq a b 3 (by omega), bit_and5_eq a b 4 (by omega)]

private lemma or3_eq_seven {a b : Nat}
    (h0 : bit a 0 = true ∨ bit b 0 = true)
    (h1 : bit a 1 = true ∨ bit b 1 = true)
    (h2 : bit a 2 = true ∨ bit b 2 = true) : or3 a b = 7 := by
  unfold or3
  have hb0 : (bit a 0 || bit b 0) = true := by rcases h0 with h | h <;> simp [h]
  have hb1 : (bit a 1 || bit b 1) = true := by rcases h1 with h | h <;> simp [h]
  have hb2 : (bit a 2 || bit b 2) = true := by rcases h2 with h | h <;> simp [h]
  rw [hb0, hb1, hb2]; decide

private lemma pop3_and3 (a b : Nat) :
    pop3 (and3 a b) = b2n (bit a 0 && bit b 0) + b2n (bit a 1 && bit b 1) + b2n (bit a 2 && bit b 2) := by
  unfold pop3 and3
  have h := bit_mask3 (bit a 0 && bit b 0) (bit a 1 && bit b 1) (bit a 2 && bit b 2)
  have heq : b2n (bit a 0 && bit b 0) + b2n (bit a 1 && bit b 1) * 2 + b2n (bit a 2 && bit b 2) * 4 =
      b2n (bit a 0 && bit b 0) + 2 * b2n (bit a 1 && bit b 1) + 4 * b2n (bit a 2 && bit b 2) := by ring
  rw [heq, h.2.1, h.2.2.1, h.2.2.2]

private lemma bit_diff3_diff3 (a b c k : Nat) (hk : k < 3) :
    bit (diff3 (diff3 a b) c) k = (bit a k && !bit b k && !bit c k) := by
  unfold diff3
  have h1 := bit_mask3 (bit a 0 && !bit b 0) (bit a 1 && !bit b 1) (bit a 2 && !bit b 2)
  have heq1 : b2n (bit a 0 && !bit b 0) + b2n (bit a 1 && !bit b 1) * 2 + b2n (bit a 2 && !bit b 2) * 4 =
      b2n (bit a 0 && !bit b 0) + 2 * b2n (bit a 1 && !bit b 1) + 4 * b2n (bit a 2 && !bit b 2) := by ring
  rw [heq1, h1.2.1, h1.2.2.1, h1.2.2.2]
  have h2 := bit_mask3 (bit a 0 && !bit b 0 && !bit c 0) (bit a 1 && !bit b 1 && !bit c 1) (bit a 2 && !bit b 2 && !bit c 2)
  have heq2 : b2n (bit a 0 && !bit b 0 && !bit c 0) + b2n (bit a 1 && !bit b 1 && !bit c 1) * 2 +
      b2n (bit a 2 && !bit b 2 && !bit c 2) * 4 =
      b2n (bit a 0 && !bit b 0 && !bit c 0) + 2 * b2n (bit a 1 && !bit b 1 && !bit c 1) +
      4 * b2n (bit a 2 && !bit b 2 && !bit c 2) := by ring
  rw [heq2]; interval_cases k
  · exact h2.2.1
  · exact h2.2.2.1
  · exact h2.2.2.2

private lemma pop3_diff3 (a b c : Nat) :
    pop3 (diff3 (diff3 a b) c) =
      b2n (bit a 0 && !bit b 0 && !bit c 0) +
      b2n (bit a 1 && !bit b 1 && !bit c 1) +
      b2n (bit a 2 && !bit b 2 && !bit c 2) := by
  unfold pop3
  rw [bit_diff3_diff3 a b c 0 (by omega), bit_diff3_diff3 a b c 1 (by omega), bit_diff3_diff3 a b c 2 (by omega)]

private lemma reqCNy_mono {bm nv0 nv1 nv2 nv3 nv4 nv0' nv1' nv2' nv3' nv4' u0 u1 u2 u3 u4 c : Nat}
    (h0 : nv0 ≤ nv0') (h1 : nv1 ≤ nv1') (h2 : nv2 ≤ nv2') (h3 : nv3 ≤ nv3') (h4 : nv4 ≤ nv4') :
    reqCNy bm nv0 nv1 nv2 nv3 nv4 u0 u1 u2 u3 u4 c ≤ reqCNy bm nv0' nv1' nv2' nv3' nv4' u0 u1 u2 u3 u4 c := by
  have hstep (r r' nv nv' : Nat) (b : Bool) (hr : r ≤ r') (hnv : nv ≤ nv') :
      (if 0 < nv && b then max r nv else r) ≤ (if 0 < nv' && b then max r' nv' else r') := by
    cases b <;> simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    · exact hr
    · split_ifs <;> omega
  unfold reqCNy
  exact hstep _ _ _ _ _ (hstep _ _ _ _ _ (hstep _ _ _ _ _ (hstep _ _ _ _ _ (hstep _ _ _ _ _ le_rfl h0) h1) h2) h3) h4

private lemma covBaseNy_mono {m0 m1 m2 bm nv0 nv1 nv2 nv3 nv4 nv0' nv1' nv2' nv3' nv4' u0 u1 u2 u3 u4 : Nat}
    (h0 : nv0 ≤ nv0') (h1 : nv1 ≤ nv1') (h2 : nv2 ≤ nv2') (h3 : nv3 ≤ nv3') (h4 : nv4 ≤ nv4') :
    covBaseNy m0 m1 m2 bm nv0 nv1 nv2 nv3 nv4 u0 u1 u2 u3 u4 ≤
    covBaseNy m0 m1 m2 bm nv0' nv1' nv2' nv3' nv4' u0 u1 u2 u3 u4 := by
  unfold covBaseNy
  exact Nat.add_le_add (Nat.add_le_add
    (max_le_max_right _ (reqCNy_mono h0 h1 h2 h3 h4))
    (max_le_max_right _ (reqCNy_mono h0 h1 h2 h3 h4)))
    (max_le_max_right _ (reqCNy_mono h0 h1 h2 h3 h4))

private lemma covBaseNy_ge_ttMin (m0 m1 m2 bm nv0 nv1 nv2 nv3 nv4 u0 u1 u2 u3 u4 : Nat) :
    (3 - pop5 m0) + (3 - pop5 m1) + (3 - pop5 m2) ≤
    covBaseNy m0 m1 m2 bm nv0 nv1 nv2 nv3 nv4 u0 u1 u2 u3 u4 := by
  unfold covBaseNy
  exact Nat.add_le_add (Nat.add_le_add (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)

private lemma sANy_mono {bu0 bu1 bu2 bu3 bu4 u0 u1 u2 u3 u4 s0 s1 s2 s3 s4 s0' s1' s2' s3' s4' : Nat}
    (h0 : s0 ≤ s0') (h1 : s1 ≤ s1') (h2 : s2 ≤ s2') (h3 : s3 ≤ s3') (h4 : s4 ≤ s4') :
    sANy bu0 bu1 bu2 bu3 bu4 u0 u1 u2 u3 u4 s0 s1 s2 s3 s4 ≤
    sANy bu0 bu1 bu2 bu3 bu4 u0 u1 u2 u3 u4 s0' s1' s2' s3' s4' := by
  unfold sANy
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (min_le_min_right _ h0) (min_le_min_right _ h1)) (min_le_min_right _ h2))
    (min_le_min_right _ h3)) (min_le_min_right _ h4)

private lemma maxExUW_le_maxEx0W {td tdL qd bu eW ba mf0 u : Nat}
    (hpop : pop3 bu ≤ pop3 u) (h2 : 2 ≤ pop3 u) :
    maxExUW td tdL qd eW ba mf0 0 u ≤ maxEx0W td tdL qd bu eW ba mf0 0 := by
  unfold maxExUW maxEx0W
  simp only [Nat.lt_irrefl, ↓reduceIte]
  apply Nat.sub_le_sub_right
  have hu : max (pop3 bu) 2 + mf0 ≤ pop3 u + mf0 := by omega
  have h1 : pop3 bu + mf0 ≤ pop3 u + mf0 := by omega
  exact Nat.le_min.mpr ⟨
    Nat.le_min.mpr ⟨Nat.min_le_left _ _,
      Nat.le_min.mpr ⟨(Nat.min_le_right _ _).trans (Nat.min_le_left _ _),
        (Nat.min_le_right _ _).trans ((Nat.min_le_right _ _).trans ((Nat.min_le_left _ _).trans (Nat.sub_le_sub_left h1 10)))⟩⟩,
    Nat.le_min.mpr ⟨(Nat.min_le_right _ _).trans ((Nat.min_le_right _ _).trans ((Nat.min_le_left _ _).trans (Nat.sub_le_sub_left hu 10))),
      (Nat.min_le_right _ _).trans ((Nat.min_le_right _ _).trans ((Nat.min_le_right _ _).trans
        (Nat.div_le_div_right (by omega))))⟩⟩

private lemma checkExactR_sound {m0 m1 m2 ew bm p0 p1 p2 p3 p4 r0 r1 r2 r3 r4
    csz2 u0 u1 u2 u3 u4 nY5 eAY t2Sum c2Ex exMax0 exMax1 exMax2 exMax3 exMax4
    rr0 rr1 rr2 rr3 rr4 : Nat}
    (hrr0 : r0 ≤ rr0 ∧ rr0 ≤ (if 0 < p0 || !canY5U bm u0 then r0 else min (r0 + nY5) (degW ew 0 + exMax0)))
    (hrr1 : r1 ≤ rr1 ∧ rr1 ≤ (if 0 < p1 || !canY5U bm u1 then r1 else min (r1 + nY5) (degW ew 1 + exMax1)))
    (hrr2 : r2 ≤ rr2 ∧ rr2 ≤ (if 0 < p2 || !canY5U bm u2 then r2 else min (r2 + nY5) (degW ew 2 + exMax2)))
    (hrr3 : r3 ≤ rr3 ∧ rr3 ≤ (if 0 < p3 || !canY5U bm u3 then r3 else min (r3 + nY5) (degW ew 3 + exMax3)))
    (hrr4 : r4 ≤ rr4 ∧ rr4 ≤ (if 0 < p4 || !canY5U bm u4 then r4 else min (r4 + nY5) (degW ew 4 + exMax4)))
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
    (hglob : NyGlobH m0 m1 m2 ew bm p0 p1 p2 p3 p4 csz2 u0 u1 u2 u3 u4 nY5 eAY t2Sum c2Ex rr0 rr1 rr2 rr3 rr4) :
    checkExactR m0 m1 m2 ew bm p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 csz2 u0 u1 u2 u3 u4
      nY5 eAY t2Sum c2Ex exMax0 exMax1 exMax2 exMax3 exMax4 = true := by
  dsimp only at hw0 hw1 hw2 hw3 hw4
  rcases hglob with ⟨hnd, hcov, hsp, hru, hhb, hmRE, huC2, hsumAc⟩
  unfold checkExactR; dsimp only
  refine anyRange_eq_true hrr0.1 hrr0.2 ?_
  rw [if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt]; exact ⟨hw0.1, hw0.2.1⟩),
      if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt]; exact ⟨⟨hw0.2.2.1, hw0.2.2.2.1⟩, hw0.2.2.2.2⟩)]
  refine anyRange_eq_true hrr1.1 hrr1.2 ?_
  rw [if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt]; exact ⟨hw1.1, hw1.2.1⟩),
      if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt]; exact ⟨⟨hw1.2.2.1, hw1.2.2.2.1⟩, hw1.2.2.2.2⟩)]
  rw [if_neg (by
    cases hb : bit ew 0
    · simp
    · simp only [Bool.true_and, decide_eq_true_eq, not_lt]; exact he01 hb)]
  refine anyRange_eq_true hrr2.1 hrr2.2 ?_
  rw [if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt]; exact ⟨hw2.1, hw2.2.1⟩),
      if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt]; exact ⟨⟨hw2.2.2.1, hw2.2.2.2.1⟩, hw2.2.2.2.2⟩)]
  rw [if_neg (by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and, not_lt]
    exact ⟨fun h => he02 h, fun h => he12 h⟩)]
  refine anyRange_eq_true hrr3.1 hrr3.2 ?_
  rw [if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt]; exact ⟨hw3.1, hw3.2.1⟩),
      if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt]; exact ⟨⟨hw3.2.2.1, hw3.2.2.2.1⟩, hw3.2.2.2.2⟩)]
  rw [if_neg (by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and, not_lt]
    exact ⟨⟨fun h => he03 h, fun h => he13 h⟩, fun h => he23 h⟩)]
  refine anyRange_eq_true hrr4.1 hrr4.2 ?_
  rw [if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt]; exact ⟨hw4.1, hw4.2.1⟩),
      if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt]; exact ⟨⟨hw4.2.2.1, hw4.2.2.2.1⟩, hw4.2.2.2.2⟩)]
  rw [if_neg (by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and, not_lt]
    exact ⟨⟨fun h => he04 h, fun h => he14 h⟩, fun h => he24 h⟩)]
  rw [if_neg (by simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_or, not_and, not_lt]; exact hnd),
      if_neg (by simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_or, not_and, not_lt]; exact hcov),
      if_neg (by simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_or, not_and, not_lt]; exact ⟨hsp, hru⟩),
      if_neg (by simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_or, not_and, not_lt]; exact hhb),
      if_neg (by simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_or, not_and, not_lt]; exact hmRE),
      if_neg (by simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_or, not_and, not_lt]; exact huC2)]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  exact hsumAc

private lemma ny_mono_step {P eAY bm nY5 csz2 pdA pdE ry5A ry5E mtA mtE spE mRE : Nat}
    (hpd : pdA ≤ pdE) (hry : ry5E ≤ ry5A) (hmt : mtE ≤ mtA)
    (hspE_eq : spE = 15 + pdE + 2 * (4 * nY5 - ry5E) +
      (max (P + 2 * eAY) ((if bm == 0 then 2 else 4) * nY5 + 2 * ((4 * nY5 - ry5E + 2) / 3) + (4 * nY5 - ry5E)) - P))
    (hmRE_eq : mRE = min (min 12 ((120 - spE) / 6) - 3 - csz2) (min ((24 - P - 2 * eAY + mtE) / 3) 12)) :
    let ndA := 4 * nY5 - ry5A
    let spA := 15 + pdA + 2 * ndA +
      (max (P + 2 * eAY) ((if bm == 0 then 2 else 4) * nY5 + 2 * ((ndA + 2) / 3) + ndA) - P)
    let mRA := min (min 12 ((120 - spA) / 6) - 3 - csz2) (min ((24 - P - 2 * eAY + mtA) / 3) 12)
    let mRA0 := min (min 12 ((120 - spA) / 6) - 3) (min ((24 - P - 2 * eAY + mtA) / 3) 12)
    ndA ≤ 4 * nY5 - ry5E ∧ spA ≤ spE ∧ mRE ≤ mRA ∧ mRE ≤ mRA0 := by
  intro ndA spA mRA mRA0
  have hnd : ndA ≤ 4 * nY5 - ry5E := Nat.sub_le_sub_left hry _
  have hmz : (ndA + 2) / 3 ≤ (4 * nY5 - ry5E + 2) / 3 := Nat.div_le_div_right (by omega)
  have hsp : spA ≤ spE := by dsimp only [spA]; rw [hspE_eq]; omega
  have hmT : (120 - spE) / 6 ≤ (120 - spA) / 6 := Nat.div_le_div_right (by omega)
  have hmM : (24 - P - 2 * eAY + mtE) / 3 ≤ (24 - P - 2 * eAY + mtA) / 3 := Nat.div_le_div_right (by omega)
  have hm1 : mRE ≤ mRA := by
    dsimp only [mRA]; rw [hmRE_eq]
    exact min_le_min (Nat.sub_le_sub_right (Nat.sub_le_sub_right (min_le_min_left 12 hmT) 3) csz2) (min_le_min_right 12 hmM)
  have hm0 : mRE ≤ mRA0 := by
    dsimp only [mRA0]; rw [hmRE_eq]
    exact min_le_min ((Nat.sub_le _ csz2).trans (Nat.sub_le_sub_right (min_le_min_left 12 hmT) 3)) (min_le_min_right 12 hmM)
  exact ⟨hnd, hsp, hm1, hm0⟩

private lemma ny_hst (td tdL qd r rr e ba p : Nat) (hrr : r ≤ rr) :
    min (capW td tdL qd - rr - ba - p) (6 - ((rr - e) + p)) ≤
    min (maxAcW td tdL qd r - ba - p) (6 - ((r - e) + p)) := by
  have hc9 : capW td tdL qd ≤ 9 := Nat.min_le_left 9 _
  unfold maxAcW; omega

private lemma ny_hst0 (td tdL qd r rr e p : Nat) (hrr : r ≤ rr) :
    min (capW td tdL qd - rr - p) (6 - ((rr - e) + p)) ≤
    min (maxAcW td tdL qd r - p) (6 - ((r - e) + p)) := by
  have hc9 : capW td tdL qd ≤ 9 := Nat.min_le_left 9 _
  unfold maxAcW; omega

private lemma if_neg_eq_true {c : Prop} [Decidable c] {b : Bool} (hc : ¬ c) (hb : b = true) :
    (if c then false else b) = true := by
  rw [if_neg hc]; exact hb

private lemma aux_pd_rel_5 {r0 r1 r2 r3 r4 rr0 rr1 rr2 rr3 rr4 e0 e1 e2 e3 e4 p0 p1 p2 p3 p4
    bna0 bna1 bna2 bna3 bna4 na0 na1 na2 na3 na4 na0E na1E na2E na3E na4E : Nat}
    (h0 : bna0 ≤ na0 ∧ na0 ≤ na0E) (h1 : bna1 ≤ na1 ∧ na1 ≤ na1E)
    (h2 : bna2 ≤ na2 ∧ na2 ≤ na2E) (h3 : bna3 ≤ na3 ∧ na3 ≤ na3E) (h4 : bna4 ≤ na4 ∧ na4 ≤ na4E)
    (a0 : r0 ≤ rr0) (a1 : r1 ≤ rr1) (a2 : r2 ≤ rr2) (a3 : r3 ≤ rr3) (a4 : r4 ≤ rr4)
    (b0 : e0 ≤ r0) (b1 : e1 ≤ r1) (b2 : e2 ≤ r2) (b3 : e3 ≤ r3) (b4 : e4 ≤ r4) :
    ((r0 + bna0 + (r0 - e0) + p0) + (r1 + bna1 + (r1 - e1) + p1) + (r2 + bna2 + (r2 - e2) + p2) +
      (r3 + bna3 + (r3 - e3) + p3) + (r4 + bna4 + (r4 - e4) + p4)) +
    ((na0 - bna0) + (na1 - bna1) + (na2 - bna2) + (na3 - bna3) + (na4 - bna4)) +
    2 * ((rr0 - r0) + (rr1 - r1) + (rr2 - r2) + (rr3 - r3) + (rr4 - r4)) ≤
    (rr0 + na0E + (rr0 - e0) + p0) + (rr1 + na1E + (rr1 - e1) + p1) +
    (rr2 + na2E + (rr2 - e2) + p2) + (rr3 + na3E + (rr3 - e3) + p3) +
    (rr4 + na4E + (rr4 - e4) + p4) := by omega

private lemma aux_ru_rel_5 {r0 r1 r2 r3 r4 rr0 rr1 rr2 rr3 rr4 e0 e1 e2 e3 e4 m0 m1 m2 m3 m4
    bu0 bu1 bu2 bu3 bu4 u0 u1 u2 u3 u4 : Nat}
    (hp0 : bu0 ≤ u0) (hp1 : bu1 ≤ u1) (hp2 : bu2 ≤ u2) (hp3 : bu3 ≤ u3) (hp4 : bu4 ≤ u4)
    (a0 : r0 ≤ rr0) (a1 : r1 ≤ rr1) (a2 : r2 ≤ rr2) (a3 : r3 ≤ rr3) (a4 : r4 ≤ rr4)
    (b0 : e0 ≤ r0) (b1 : e1 ≤ r1) (b2 : e2 ≤ r2) (b3 : e3 ≤ r3) (b4 : e4 ≤ r4) :
    ((r0 + bu0 + m0 + (r0 - e0)) + (r1 + bu1 + m1 + (r1 - e1)) +
      (r2 + bu2 + m2 + (r2 - e2)) + (r3 + bu3 + m3 + (r3 - e3)) + (r4 + bu4 + m4 + (r4 - e4))) +
    ((u0 - bu0) + (u1 - bu1) + (u2 - bu2) + (u3 - bu3) + (u4 - bu4)) +
    2 * ((rr0 - r0) + (rr1 - r1) + (rr2 - r2) + (rr3 - r3) + (rr4 - r4)) =
    (rr0 + u0 + m0 + (rr0 - e0)) + (rr1 + u1 + m1 + (rr1 - e1)) +
    (rr2 + u2 + m2 + (rr2 - e2)) + (rr3 + u3 + m3 + (rr3 - e3)) + (rr4 + u4 + m4 + (rr4 - e4)) := by omega

private lemma aux_spE_eq (a0 a1 a2 a3 a4 x y : Nat) :
    15 + a0 + a1 + a2 + a3 + a4 + x + y = 15 + (a0 + a1 + a2 + a3 + a4) + x + y := by omega

private lemma aux_spE_ge17 {pdE ndE P eAY rhs spE : Nat}
    (heq : spE = 15 + pdE + 2 * ndE + (max (P + 2 * eAY) rhs - P)) (he1 : 1 ≤ eAY) :
    17 + pdE ≤ spE := by omega

private lemma aux_hw_mono0 {cap r rr qd td p u mf fA : Nat}
    (hrr : r ≤ rr)
    (hw : max (1 + p + fA) (2 * (u + mf) + rr + qd - 11) ≤ cap - rr ∧
          u + mf ≤ min 7 (min (4 + u) ((11 - rr - qd + (cap - rr)) / 2)) ∧
          rr + qd + u + td + p ≤ 11) :
    (max (1 + p + fA) (2 * (u + mf) + r + qd - 11) ≤ cap - r ∧
     u + mf ≤ min 7 (min (4 + u) ((11 - r - qd + (cap - r)) / 2))) ∧
    r + qd + u + td + p ≤ 11 := by omega

private lemma aux_hw_mono1 {cap r rr qd td p u fA : Nat}
    (hrr : r ≤ rr)
    (hw : max (p + fA) (2 * (u + p) + rr + 2 + qd - 11) ≤ cap - rr ∧
          u + p ≤ min 7 (min (4 + u) ((11 - rr - 2 - qd + (cap - rr)) / 2)) ∧
          rr + 2 + qd + u + td + p ≤ 11) :
    (max (p + fA) (2 * (u + p) + r + 2 + qd - 11) ≤ cap - r ∧
     u + p ≤ min 7 (min (4 + u) ((11 - r - 2 - qd + (cap - r)) / 2))) ∧
    r + 2 + qd + u + td + p ≤ 11 := by omega

private lemma aux_uh_mono {c r rr q u : Nat} (h : r ≤ rr) :
    min 7 (min (4 + u) ((11 - rr - q + (c - rr)) / 2)) ≤
    min 7 (min (4 + u) ((11 - r - q + (c - r)) / 2)) := by omega

private lemma aux_uh_mono1 {c r rr q u : Nat} (h : r ≤ rr) :
    min 7 (min (4 + u) ((11 - rr - 2 - q + (c - rr)) / 2)) ≤
    min 7 (min (4 + u) ((11 - r - 2 - q + (c - r)) / 2)) := by omega

private lemma aux_he_mono {a c1 c2 r1 rr1 r2 rr2 q1 q2 u1 u2 ov : Nat}
    (h1 : r1 ≤ rr1) (h2 : r2 ≤ rr2)
    (he : a + ov ≤ min 7 (min (4 + u1) ((11 - rr1 - q1 + (c1 - rr1)) / 2)) +
                   min 7 (min (4 + u2) ((11 - rr2 - q2 + (c2 - rr2)) / 2))) :
    a ≤ min 7 (min (4 + u1) ((11 - r1 - q1 + (c1 - r1)) / 2)) +
        min 7 (min (4 + u2) ((11 - r2 - q2 + (c2 - r2)) / 2)) :=
  le_trans (Nat.le_add_right a ov) (le_trans he (Nat.add_le_add (aux_uh_mono h1) (aux_uh_mono h2)))

private lemma aux_he_mono1 {a c1 c2 r1 rr1 r2 rr2 q1 q2 u1 u2 ov : Nat}
    (h1 : r1 ≤ rr1) (h2 : r2 ≤ rr2)
    (he : a + ov ≤ min 7 (min (4 + u1) ((11 - rr1 - q1 + (c1 - rr1)) / 2)) +
                   min 7 (min (4 + u2) ((11 - rr2 - 2 - q2 + (c2 - rr2)) / 2))) :
    a ≤ min 7 (min (4 + u1) ((11 - r1 - q1 + (c1 - r1)) / 2)) +
        min 7 (min (4 + u2) ((11 - r2 - 2 - q2 + (c2 - r2)) / 2)) :=
  le_trans (Nat.le_add_right a ov) (le_trans he (Nat.add_le_add (aux_uh_mono h1) (aux_uh_mono1 h2)))

private lemma aux_sp3_eq (a b c d e f : Nat) :
    a + b + c + d + e + f = a + (b + c + d) + e + f := by omega

private lemma aux_sp2_eq (a b c d e : Nat) :
    a + b + c + d + e = a + (b + c) + d + e := by omega

private lemma aux_ru_le_u {ruE covB covE ruA exRu ex nd ndE : Nat}
    (heq : ruE = 39 + covE + (ruA + exRu + 2 * ex) + 2 * ndE)
    (hcov : covB ≤ covE) (hnd : nd ≤ ndE) (hru : ruE ≤ 100) :
    39 + covB + ruA + exRu + 2 * ex + 2 * nd ≤ 100 := by omega

private lemma aux_ru_le_c {ruE covB covE ruA exRu ex nd ndE : Nat}
    (heq : ruE = 39 + covE + (ruA + exRu + 2 * ex) + 2 * ndE)
    (hcov : covB ≤ covE) (hnd : nd ≤ ndE) (hru : ruE ≤ 100) :
    39 + covB + ruA + 2 * ex + 2 * nd ≤ 100 := by omega

private lemma aux_pre_u {pdA exPd ex pdE spE ruE covB covE ruA exRu ndE nY5 : Nat}
    (hpd : pdA + exPd + 2 * ex ≤ pdE) (hspG : 17 + pdE ≤ spE) (hsp : spE ≤ 72)
    (hruEq : ruE = 39 + covE + (ruA + exRu + 2 * ex) + 2 * ndE) (hru : ruE ≤ 100)
    (hcb : covB ≤ covE) (hcov : covE ≤ 18 - 2 * nY5) (hnY : 2 ≤ nY5 ∧ nY5 ≤ 3) :
    (pdA + exPd ≤ 57 ∧ 39 + covB + ruA + exRu ≤ 100) ∧ covB ≤ 18 - 2 * nY5 := by omega

private lemma aux_pre_leaf {P pdA exPd ex pdE spE ruE ttMin covE ruA exRu ndE : Nat}
    (hP : P ≤ 15) (hpd : pdA + exPd + 2 * ex ≤ pdE) (hspG : 17 + pdE ≤ spE) (hsp : spE ≤ 72)
    (hruEq : ruE = 39 + covE + (ruA + exRu + 2 * ex) + 2 * ndE) (hru : ruE ≤ 100)
    (htt : ttMin ≤ covE) :
    (pdA ≤ 55 ∧ ruA ≤ 61 - ttMin) ∧ P ≤ 15 := by omega

private lemma aux_ex_57_u {pdA exPd ex pdE spE : Nat}
    (hpd : pdA + exPd + 2 * ex ≤ pdE) (hspG : 17 + pdE ≤ spE) (hsp : spE ≤ 72) :
    ex ≤ (57 - pdA - exPd) / 2 := by omega

private lemma aux_ex_57_c {pdA exPd ex pdE spE : Nat}
    (hpd : pdA + exPd + 2 * ex ≤ pdE) (hspG : 17 + pdE ≤ spE) (hsp : spE ≤ 72) :
    ex ≤ (57 - pdA) / 2 := by omega

private lemma aux_c2_drop {c2B c2Ex nd ndE eAY t1 t2 : Nat}
    (h : c2B + c2Ex + ndE + eAY + t1 ≤ 15) (hnd : nd ≤ ndE) (ht : t2 ≤ t1) :
    c2B + nd + eAY + t2 ≤ 15 := by omega

private lemma aux_sp_assoc {a b c d e f : Nat} (h : a + (b + c + d) + e + f ≤ 72) :
    a + b + c + d + e + f ≤ 72 := by omega

private lemma aux_hb_rel_5_u {P eAY r0 r1 r2 r3 r4 rr0 rr1 rr2 rr3 rr4 e0 e1 e2 e3 e4 nd ndE tt t2 covB covE : Nat}
    (hhb : ((rr0 - e0) + (rr1 - e1) + (rr2 - e2) + (rr3 - e3) + (rr4 - e4)) + 2 * ndE + (tt + t2) + max covE (tt + t2) ≤ 12 + P + 2 * eAY)
    (hnd : nd ≤ ndE) (hcov : covB ≤ covE)
    (a0 : r0 ≤ rr0) (a1 : r1 ≤ rr1) (a2 : r2 ≤ rr2) (a3 : r3 ≤ rr3) (a4 : r4 ≤ rr4)
    (b0 : e0 ≤ r0) (b1 : e1 ≤ r1) (b2 : e2 ≤ r2) (b3 : e3 ≤ r3) (b4 : e4 ≤ r4) :
    ((r0 - e0) + (r1 - e1) + (r2 - e2) + (r3 - e3) + (r4 - e4)) +
      ((rr0 - r0) + (rr1 - r1) + (rr2 - r2) + (rr3 - r3) + (rr4 - r4)) + 2 * nd + (tt + t2) + max covB (tt + t2) ≤
    12 + P + 2 * eAY := by omega

private lemma aux_hb_rel_5_c {P eAY r0 r1 r2 r3 r4 rr0 rr1 rr2 rr3 rr4 e0 e1 e2 e3 e4 nd ndE tt t2 covE : Nat}
    (hhb : ((rr0 - e0) + (rr1 - e1) + (rr2 - e2) + (rr3 - e3) + (rr4 - e4)) + 2 * ndE + (tt + t2) + max covE (tt + t2) ≤ 12 + P + 2 * eAY)
    (hnd : nd ≤ ndE) (htt : tt ≤ covE)
    (a0 : r0 ≤ rr0) (a1 : r1 ≤ rr1) (a2 : r2 ≤ rr2) (a3 : r3 ≤ rr3) (a4 : r4 ≤ rr4)
    (b0 : e0 ≤ r0) (b1 : e1 ≤ r1) (b2 : e2 ≤ r2) (b3 : e3 ≤ r3) (b4 : e4 ≤ r4) :
    ((r0 - e0) + (r1 - e1) + (r2 - e2) + (r3 - e3) + (r4 - e4)) +
      ((rr0 - r0) + (rr1 - r1) + (rr2 - r2) + (rr3 - r3) + (rr4 - r4)) + 2 * nd + 2 * tt ≤
    12 + P + 2 * eAY := by omega

private lemma aux_uC2_u {c2B c2Ex nd ndE eAY t1 t2 P sA sAE bmF nY5 : Nat}
    (h1 : c2B + c2Ex + ndE + eAY + t1 ≤ 15)
    (h2 : max (P + 2 * eAY) (bmF * nY5 + 2 * ((ndE + 2) / 3) + ndE) ≤ P + 2 * eAY + sAE + 2 * (15 - (c2B + c2Ex + ndE + eAY + t1)))
    (hnd : nd ≤ ndE) (ht : t2 ≤ t1) (hs : sAE ≤ sA) :
    c2B + c2Ex + nd + eAY + t2 ≤ 15 ∧
    max (P + 2 * eAY) (bmF * nY5 + 2 * ((nd + 2) / 3) + nd) ≤ P + 2 * eAY + sA + 2 * (15 - (c2B + c2Ex + nd + eAY + t2)) := by omega

set_option maxHeartbeats 1200000 in
private lemma checkLeafNy_sound (hDp : DpNyOk) {m0 m1 m2 ew badE bm p0 p1 p2 p3 p4 r0 r1 r2 r3 r4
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
      (nyC2Ex m0 m1 m2 csz2 badE p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4) rr0 rr1 rr2 rr3 rr4) :
    checkLeafNy m0 m1 m2 ew badE bm p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 = true := by
  have hexact : checkExactR m0 m1 m2 ew bm p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 csz2 u0 u1 u2 u3 u4 nY5 eAY
      (nyT2Sum m0 m1 m2 csz2 badE p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4)
      (nyC2Ex m0 m1 m2 csz2 badE p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4)
      (maxExUW (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) (degW ew 0) 1 (mf0W bm 0) p0 u0)
      (maxExUW (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) (degW ew 1) 1 (mf0W bm 1) p1 u1)
      (maxExUW (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) (degW ew 2) 1 (mf0W bm 2) p2 u2)
      (maxExUW (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) (degW ew 3) 0 0 p3 u3)
      (maxExUW (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) (degW ew 4) 0 0 p4 u4) = true :=
    checkExactR_sound hrr0 hrr1 hrr2 hrr3 hrr4 hw0 hw1 hw2 hw3 hw4
      he01 he02 he12 he03 he13 he23 he04 he14 he24 hglob
  rcases hglob with ⟨hndE, hcovE, hspE, hruE, hhbE, hmRE, huC2E, hsumAcE⟩
  dsimp only at hw0 hw1 hw2 hw3 hw4
  let e0 := degW ew 0; let e1 := degW ew 1; let e2 := degW ew 2; let e3 := degW ew 3; let e4 := degW ew 4
  let bu0 := buW m0 m1 m2 0; let bu1 := buW m0 m1 m2 1; let bu2 := buW m0 m1 m2 2
  let bu3 := buW m0 m1 m2 3; let bu4 := buW m0 m1 m2 4
  let td0 := tdW m0 m1 m2 0; let td1 := tdW m0 m1 m2 1; let td2 := tdW m0 m1 m2 2
  let td3 := tdW m0 m1 m2 3; let td4 := tdW m0 m1 m2 4
  let qd0 := qdW m0 m1 m2 0; let qd1 := qdW m0 m1 m2 1; let qd2 := qdW m0 m1 m2 2
  let qd3 := qdW m0 m1 m2 3; let qd4 := qdW m0 m1 m2 4
  let mf0_0 := max (mf0W bm 0) p0; let mf0_1 := max (mf0W bm 1) p1; let mf0_2 := max (mf0W bm 2) p2
  let bna0 := baseNaW 0 qd0 bu0 1 (mf0W bm 0) p0 r0; let bna1 := baseNaW 0 qd1 bu1 1 (mf0W bm 1) p1 r1
  let bna2 := baseNaW 0 qd2 bu2 1 (mf0W bm 2) p2 r2; let bna3 := baseNaW 1 qd3 bu3 0 0 p3 r3
  let bna4 := baseNaW 1 qd4 bu4 0 0 p4 r4
  let fA0 := pop3 (diff3 (diff3 u0 bu0) csz2); let fA1 := pop3 (diff3 (diff3 u1 bu1) csz2)
  let fA2 := pop3 (diff3 (diff3 u2 bu2) csz2); let fA3 := pop3 (diff3 (diff3 u3 bu3) csz2); let fA4 := pop3 (diff3 (diff3 u4 bu4) csz2)
  let na0 := max (1 + p0 + fA0) (2 * (pop3 u0 + mf0_0) + r0 + qd0 - 11)
  let na1 := max (1 + p1 + fA1) (2 * (pop3 u1 + mf0_1) + r1 + qd1 - 11)
  let na2 := max (1 + p2 + fA2) (2 * (pop3 u2 + mf0_2) + r2 + qd2 - 11)
  let na3 := max (p3 + fA3) (2 * (pop3 u3 + p3) + r3 + 2 + qd3 - 11)
  let na4 := max (p4 + fA4) (2 * (pop3 u4 + p4) + r4 + 2 + qd4 - 11)
  let na0E := nyNaW0 qd0 bu0 (mf0W bm 0) csz2 p0 rr0 u0
  let na1E := nyNaW0 qd1 bu1 (mf0W bm 1) csz2 p1 rr1 u1
  let na2E := nyNaW0 qd2 bu2 (mf0W bm 2) csz2 p2 rr2 u2
  let na3E := nyNaW1 qd3 bu3 csz2 p3 rr3 u3
  let na4E := nyNaW1 qd4 bu4 csz2 p4 rr4 u4
  let pdE := nyPdE m0 m1 m2 ew bm csz2 p0 p1 p2 p3 p4 u0 u1 u2 u3 u4 rr0 rr1 rr2 rr3 rr4
  let ry5E := nyRy5E ew bm nY5 u0 u1 u2 u3 u4 rr0 rr1 rr2 rr3 rr4
  let ndE := 4 * nY5 - ry5E
  let sumMtE := nySumMtE m0 m1 m2 p0 p1 p2 p3 p4 u0 u1 u2 u3 u4 rr0 rr1 rr2 rr3 rr4
  let spE := nySpE m0 m1 m2 ew bm csz2 p0 p1 p2 p3 p4 u0 u1 u2 u3 u4 nY5 eAY rr0 rr1 rr2 rr3 rr4
  let mRE := nyMRE m0 m1 m2 ew bm csz2 p0 p1 p2 p3 p4 u0 u1 u2 u3 u4 nY5 eAY rr0 rr1 rr2 rr3 rr4
  let covE := nyCovE m0 m1 m2 ew bm p0 p1 p2 p3 p4 u0 u1 u2 u3 u4 rr0 rr1 rr2 rr3 rr4
  let ruE := nyRuE m0 m1 m2 ew bm p0 p1 p2 p3 p4 u0 u1 u2 u3 u4 nY5 rr0 rr1 rr2 rr3 rr4
  let ttMin := (3 - pop5 m0) + (3 - pop5 m1) + (3 - pop5 m2)
  let c2B := c2 (3 - pop5 m0) + c2 (3 - pop5 m1) + c2 (3 - pop5 m2)
  let t2Sum := nyT2Sum m0 m1 m2 csz2 badE p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4
  let c2Ex := nyC2Ex m0 m1 m2 csz2 badE p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4
  have hpop0 := sub3_pop3_le (buW_le m0 m1 m2 0) hu0.1 hu0.2
  have hpop1 := sub3_pop3_le (buW_le m0 m1 m2 1) hu1.1 hu1.2
  have hpop2 := sub3_pop3_le (buW_le m0 m1 m2 2) hu2.1 hu2.2
  have hpop3 := sub3_pop3_le (buW_le m0 m1 m2 3) hu3.1 hu3.2
  have hpop4 := sub3_pop3_le (buW_le m0 m1 m2 4) hu4.1 hu4.2
  have hbna0 : bna0 ≤ na0 ∧ na0 ≤ na0E := by
    dsimp only [bna0, baseNaW, na0, na0E, nyNaW0, mf0_0, fA0, bu0, qd0]; have h1 := hpop0; have h2 := hrr0.1; clear * - h1 h2; omega
  have hbna1 : bna1 ≤ na1 ∧ na1 ≤ na1E := by
    dsimp only [bna1, baseNaW, na1, na1E, nyNaW0, mf0_1, fA1, bu1, qd1]; have h1 := hpop1; have h2 := hrr1.1; clear * - h1 h2; omega
  have hbna2 : bna2 ≤ na2 ∧ na2 ≤ na2E := by
    dsimp only [bna2, baseNaW, na2, na2E, nyNaW0, mf0_2, fA2, bu2, qd2]; have h1 := hpop2; have h2 := hrr2.1; clear * - h1 h2; omega
  have hbna3 : bna3 ≤ na3 ∧ na3 ≤ na3E := by
    dsimp only [bna3, baseNaW, na3, na3E, nyNaW1, fA3, bu3, qd3]; have h1 := hpop3; have h2 := hrr3.1; clear * - h1 h2; omega
  have hbna4 : bna4 ≤ na4 ∧ na4 ≤ na4E := by
    dsimp only [bna4, baseNaW, na4, na4E, nyNaW1, fA4, bu4, qd4]; have h1 := hpop4; have h2 := hrr4.1; clear * - h1 h2; omega
  have heAY_rng : 1 ≤ eAY ∧ eAY ≤ 3 := by
    have hc2 : c2 nY5 ≤ 3 := by rcases hnY5 with ⟨h2, h3⟩; interval_cases nY5 <;> decide
    clear * - hnY5 heAY hc2; omega
  have hnv_le (p e r rr : Nat) (h1 : r ≤ rr) (h2 : 0 < p → rr = r) :
      (r - e) + (if r == 5 then p else 0) ≤ (rr - e) + (if rr == 5 then p else 0) := by
    by_cases hp : 0 < p
    · rw [h2 hp]
    · have hp0 : p = 0 := by clear * - hp; omega
      subst hp0; simp; clear * - h1; omega
  have hcovB_le : covBaseNy m0 m1 m2 bm
      ((r0 - e0) + (if r0 == 5 then p0 else 0)) ((r1 - e1) + (if r1 == 5 then p1 else 0))
      ((r2 - e2) + (if r2 == 5 then p2 else 0)) ((r3 - e3) + (if r3 == 5 then p3 else 0))
      ((r4 - e4) + (if r4 == 5 then p4 else 0)) u0 u1 u2 u3 u4 ≤
      covBaseNy m0 m1 m2 bm
      ((rr0 - e0) + (if rr0 == 5 then p0 else 0)) ((rr1 - e1) + (if rr1 == 5 then p1 else 0))
      ((rr2 - e2) + (if rr2 == 5 then p2 else 0)) ((rr3 - e3) + (if rr3 == 5 then p3 else 0))
      ((rr4 - e4) + (if rr4 == 5 then p4 else 0)) u0 u1 u2 u3 u4 :=
    covBaseNy_mono (hnv_le p0 e0 r0 rr0 hrr0.1 hpr0.2.1) (hnv_le p1 e1 r1 rr1 hrr1.1 hpr1.2.1)
      (hnv_le p2 e2 r2 rr2 hrr2.1 hpr2.2.1) (hnv_le p3 e3 r3 rr3 hrr3.1 hpr3.2.1)
      (hnv_le p4 e4 r4 rr4 hrr4.1 hpr4.2.1)
  have hcov_ttMin := covBaseNy_ge_ttMin m0 m1 m2 bm
    ((r0 - e0) + (if r0 == 5 then p0 else 0)) ((r1 - e1) + (if r1 == 5 then p1 else 0))
    ((r2 - e2) + (if r2 == 5 then p2 else 0)) ((r3 - e3) + (if r3 == 5 then p3 else 0))
    ((r4 - e4) + (if r4 == 5 then p4 else 0)) u0 u1 u2 u3 u4
  have hsA_le : sANy bu0 bu1 bu2 bu3 bu4 u0 u1 u2 u3 u4
      (min (capW td0 0 qd0 - rr0 - 1 - p0) (6 - ((rr0 - e0) + p0)))
      (min (capW td1 0 qd1 - rr1 - 1 - p1) (6 - ((rr1 - e1) + p1)))
      (min (capW td2 0 qd2 - rr2 - 1 - p2) (6 - ((rr2 - e2) + p2)))
      (min (capW td3 1 qd3 - rr3 - p3) (6 - ((rr3 - e3) + p3)))
      (min (capW td4 1 qd4 - rr4 - p4) (6 - ((rr4 - e4) + p4))) ≤
      sANy bu0 bu1 bu2 bu3 bu4 u0 u1 u2 u3 u4
      (min (maxAcW td0 0 qd0 r0 - 1 - p0) (6 - ((r0 - e0) + p0)))
      (min (maxAcW td1 0 qd1 r1 - 1 - p1) (6 - ((r1 - e1) + p1)))
      (min (maxAcW td2 0 qd2 r2 - 1 - p2) (6 - ((r2 - e2) + p2)))
      (min (maxAcW td3 1 qd3 r3 - p3) (6 - ((r3 - e3) + p3)))
      (min (maxAcW td4 1 qd4 r4 - p4) (6 - ((r4 - e4) + p4))) := by
    exact sANy_mono (ny_hst _ _ _ _ _ _ _ _ hrr0.1) (ny_hst _ _ _ _ _ _ _ _ hrr1.1) (ny_hst _ _ _ _ _ _ _ _ hrr2.1)
      (ny_hst0 _ _ _ _ _ _ _ hrr3.1) (ny_hst0 _ _ _ _ _ _ _ hrr4.1)
  let ex := (rr0 - r0) + (rr1 - r1) + (rr2 - r2) + (rr3 - r3) + (rr4 - r4)
  have hex_k (p e r rr exM u : Nat) (hpr : (0 < p → rr = r) ∧ (p = 0 → r = e))
      (hrr : r ≤ rr ∧ rr ≤ (if 0 < p || !canY5U bm u then r else min (r + nY5) (e + exM))) :
      rr - r ≤ (if p == 0 && canY5U bm u then min nY5 exM else 0) := by
    by_cases hp : p = 0
    · subst hp; have hre := hpr.2 rfl
      cases hc : canY5U bm u
      · rw [hc] at hrr; simp at hrr ⊢; clear * - hrr; omega
      · rw [hc] at hrr; simp [hre] at hrr ⊢; clear * - hrr; omega
    · have hrr' := hpr.1 (by clear * - hp; omega)
      simp [hp, hrr']
  have hex_cap : ex ≤
      (if p0 == 0 && canY5U bm u0 then min nY5 (maxExUW td0 0 qd0 e0 1 (mf0W bm 0) p0 u0) else 0) +
      (if p1 == 0 && canY5U bm u1 then min nY5 (maxExUW td1 0 qd1 e1 1 (mf0W bm 1) p1 u1) else 0) +
      (if p2 == 0 && canY5U bm u2 then min nY5 (maxExUW td2 0 qd2 e2 1 (mf0W bm 2) p2 u2) else 0) +
      (if p3 == 0 && canY5U bm u3 then min nY5 (maxExUW td3 1 qd3 e3 0 0 p3 u3) else 0) +
      (if p4 == 0 && canY5U bm u4 then min nY5 (maxExUW td4 1 qd4 e4 0 0 p4 u4) else 0) := by
    have a0 := hex_k p0 e0 r0 rr0 _ u0 hpr0.2 hrr0
    have a1 := hex_k p1 e1 r1 rr1 _ u1 hpr1.2 hrr1
    have a2 := hex_k p2 e2 r2 rr2 _ u2 hpr2.2 hrr2
    have a3 := hex_k p3 e3 r3 rr3 _ u3 hpr3.2 hrr3
    have a4 := hex_k p4 e4 r4 rr4 _ u4 hpr4.2 hrr4
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a0 a1) a2) a3) a4
  have hry5_k (p e r rr u : Nat) (hpr : (0 < p → rr = r) ∧ (p = 0 → r = e)) (hrr : r ≤ rr) :
      (if canY5U bm u then min nY5 (rr - e) else 0) ≤
      (if 0 < p && canY5U bm u then min nY5 (r - e) else 0) + (rr - r) := by
    by_cases hp : 0 < p
    · rw [hpr.1 hp]; cases canY5U bm u <;> simp [hp]
    · have hp0 : p = 0 := by clear * - hp; omega
      rw [hpr.2 hp0]; cases canY5U bm u <;> simp [hp0]
  have hry5_le :
      (if canY5U bm u0 then min nY5 (rr0 - e0) else 0) + (if canY5U bm u1 then min nY5 (rr1 - e1) else 0) +
      (if canY5U bm u2 then min nY5 (rr2 - e2) else 0) + (if canY5U bm u3 then min nY5 (rr3 - e3) else 0) +
      (if canY5U bm u4 then min nY5 (rr4 - e4) else 0) ≤
      ((if 0 < p0 && canY5U bm u0 then min nY5 (r0 - e0) else 0) +
       (if 0 < p1 && canY5U bm u1 then min nY5 (r1 - e1) else 0) +
       (if 0 < p2 && canY5U bm u2 then min nY5 (r2 - e2) else 0) +
       (if 0 < p3 && canY5U bm u3 then min nY5 (r3 - e3) else 0) +
       (if 0 < p4 && canY5U bm u4 then min nY5 (r4 - e4) else 0)) + ex := by
    have a0 := hry5_k p0 e0 r0 rr0 u0 hpr0.2 hrr0.1
    have a1 := hry5_k p1 e1 r1 rr1 u1 hpr1.2 hrr1.1
    have a2 := hry5_k p2 e2 r2 rr2 u2 hpr2.2 hrr2.1
    have a3 := hry5_k p3 e3 r3 rr3 u3 hpr3.2 hrr3.1
    have a4 := hry5_k p4 e4 r4 rr4 u4 hpr4.2 hrr4.1
    have hs := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a0 a1) a2) a3) a4
    dsimp only [ex]; clear_value ex; clear * - hs; omega
  have hcan_uh (td tdL qd p r rr u mf : Nat) (hrr : r ≤ rr)
      (huh : pop3 u + mf ≤ min 7 (min (4 + pop3 u) ((11 - rr - 2 * tdL - qd + (capW td tdL qd - rr)) / 2))) :
      (if 0 < p && canY5U bm u then min nY5 (r - degW ew 0) else 0) ≤
      (if 0 < p && 2 + mf ≤ uhOf0 td tdL qd r then min nY5 (r - degW ew 0) else 0) := by
    by_cases h1 : 0 < p && canY5U bm u
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      have h2 : 2 ≤ pop3 u := by unfold canY5U at h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1.2.1
      have huh0 : 2 + mf ≤ uhOf0 td tdL qd r := by unfold uhOf0 maxAcW; clear * - hrr huh h2; omega
      rw [if_pos (by simp [h1.1, h1.2]), if_pos (by simp [h1.1, huh0])]
    · rw [if_neg h1]; exact Nat.zero_le _
  have hcan_uh' (td tdL qd p r rr u mf w : Nat) (hrr : r ≤ rr)
      (huh : pop3 u + mf ≤ min 7 (min (4 + pop3 u) ((11 - rr - 2 * tdL - qd + (capW td tdL qd - rr)) / 2))) :
      (if 0 < p && canY5U bm u then min nY5 w else 0) ≤
      (if 0 < p && 2 + mf ≤ uhOf0 td tdL qd r then min nY5 w else 0) := by
    by_cases h1 : 0 < p && canY5U bm u
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      have h2 : 2 ≤ pop3 u := by unfold canY5U at h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1.2.1
      have huh0 : 2 + mf ≤ uhOf0 td tdL qd r := by unfold uhOf0 maxAcW; clear * - hrr huh h2; omega
      rw [if_pos (by simp [h1.1, h1.2]), if_pos (by simp [h1.1, huh0])]
    · rw [if_neg h1]; exact Nat.zero_le _
  have hcan_ex (td tdL qd bu eW ba mf0 p u : Nat) (hpop : pop3 bu ≤ pop3 u) :
      (if p == 0 && canY5U bm u then min nY5 (maxExUW td tdL qd eW ba mf0 p u) else 0) ≤
      (if p == 0 then min nY5 (maxEx0W td tdL qd bu eW ba mf0 p) else 0) := by
    by_cases h1 : p == 0 && canY5U bm u
    · simp only [Bool.and_eq_true, beq_iff_eq] at h1
      rcases h1 with ⟨rfl, hc⟩
      have h2 : 2 ≤ pop3 u := by unfold canY5U at hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1
      have hle := maxExUW_le_maxEx0W (td := td) (tdL := tdL) (qd := qd) (eW := eW) (ba := ba) (mf0 := mf0) hpop h2
      rw [if_pos (by simp [hc]), if_pos (by simp)]
      exact min_le_min_left _ hle
    · rw [if_neg h1]; exact Nat.zero_le _
  have hmt_le (td tdL qd bu u p r rr : Nat) (hpop : pop3 bu ≤ pop3 u) (hrr : r ≤ rr) :
      min (4 - p) ((11 - rr - 2 * tdL - qd - pop3 u - td - p) / 2) ≤
      min (4 - p) ((11 - r - 2 * tdL - qd - pop3 u - td - p) / 2) ∧
      min (4 - p) ((11 - r - 2 * tdL - qd - pop3 u - td - p) / 2) ≤ mt0W td tdL qd bu p r := by
    unfold mt0W; clear * - hpop hrr; exact ⟨by omega, by omega⟩
  have hm0 := hmt_le td0 0 qd0 bu0 u0 p0 r0 rr0 hpop0 hrr0.1
  have hm1 := hmt_le td1 0 qd1 bu1 u1 p1 r1 rr1 hpop1 hrr1.1
  have hm2 := hmt_le td2 0 qd2 bu2 u2 p2 r2 rr2 hpop2 hrr2.1
  have hm3 := hmt_le td3 1 qd3 bu3 u3 p3 r3 rr3 hpop3 hrr3.1
  have hm4 := hmt_le td4 1 qd4 bu4 u4 p4 r4 rr4 hpop4 hrr4.1
  let pdA := (r0 + bna0 + (r0 - e0) + p0) + (r1 + bna1 + (r1 - e1) + p1) + (r2 + bna2 + (r2 - e2) + p2) +
    (r3 + bna3 + (r3 - e3) + p3) + (r4 + bna4 + (r4 - e4) + p4)
  let exPd := (na0 - bna0) + (na1 - bna1) + (na2 - bna2) + (na3 - bna3) + (na4 - bna4)
  let ruA := (r0 + pop3 bu0 + mf0_0 + (r0 - e0)) + (r1 + pop3 bu1 + mf0_1 + (r1 - e1)) +
    (r2 + pop3 bu2 + mf0_2 + (r2 - e2)) + (r3 + pop3 bu3 + p3 + (r3 - e3)) + (r4 + pop3 bu4 + p4 + (r4 - e4))
  let exRu := (pop3 u0 - pop3 bu0) + (pop3 u1 - pop3 bu1) + (pop3 u2 - pop3 bu2) + (pop3 u3 - pop3 bu3) + (pop3 u4 - pop3 bu4)
  have hpd_rel : pdA + exPd + 2 * ex ≤ pdE :=
    aux_pd_rel_5 hbna0 hbna1 hbna2 hbna3 hbna4 hrr0.1 hrr1.1 hrr2.1 hrr3.1 hrr4.1 hpr0.1 hpr1.1 hpr2.1 hpr3.1 hpr4.1
  have hru_rel : ruA + exRu + 2 * ex =
      (rr0 + pop3 u0 + mf0_0 + (rr0 - e0)) + (rr1 + pop3 u1 + mf0_1 + (rr1 - e1)) +
      (rr2 + pop3 u2 + mf0_2 + (rr2 - e2)) + (rr3 + pop3 u3 + p3 + (rr3 - e3)) + (rr4 + pop3 u4 + p4 + (rr4 - e4)) :=
    aux_ru_rel_5 hpop0 hpop1 hpop2 hpop3 hpop4 hrr0.1 hrr1.1 hrr2.1 hrr3.1 hrr4.1 hpr0.1 hpr1.1 hpr2.1 hpr3.1 hpr4.1
  have hspE_eq : spE = 15 + pdE + 2 * ndE + (max ((p0 + p1 + p2 + p3 + p4) + 2 * eAY)
      ((if bm == 0 then 2 else 4) * nY5 + 2 * ((ndE + 2) / 3) + ndE) - (p0 + p1 + p2 + p3 + p4)) := aux_spE_eq _ _ _ _ _ _ _
  have hspE_ge : 17 + pdE ≤ spE := aux_spE_ge17 hspE_eq heAY_rng.1
  have hruE_eq : ruE = 39 + covE + (ruA + exRu + 2 * ex) + 2 * ndE := by
    rw [hru_rel]; dsimp only [ruE, nyRuE, covE, nyCovE, ndE, ry5E, e0, e1, e2, e3, e4, mf0_0, mf0_1, mf0_2]; ac_rfl
  have hspE' : spE ≤ 72 := hspE
  have hruE' : ruE ≤ 100 := hruE
  have hcovE' : covE ≤ 18 - 2 * nY5 := hcovE
  have hcovB_le' : covBaseNy m0 m1 m2 bm
      ((r0 - e0) + (if r0 == 5 then p0 else 0)) ((r1 - e1) + (if r1 == 5 then p1 else 0))
      ((r2 - e2) + (if r2 == 5 then p2 else 0)) ((r3 - e3) + (if r3 == 5 then p3 else 0))
      ((r4 - e4) + (if r4 == 5 then p4 else 0)) u0 u1 u2 u3 u4 ≤ covE := hcovB_le
  have hcheckU : checkUNy m0 m1 m2 ew badE bm p0 p1 p2 p3 p4 r0 r1 r2 r3 r4
      pdA ruA (p0 + p1 + p2 + p3 + p4) ((r0 - e0) + (r1 - e1) + (r2 - e2) + (r3 - e3) + (r4 - e4)) nY5 csz2 = true := by
    unfold checkUNy maxAcW; extract_lets
    refine anyRange_eq_true (Nat.zero_le _) hu0.1 ?_; extract_lets
    refine if_neg_eq_true (by simp; exact hu0.2) ?_
    refine if_neg_eq_true (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt]; exact aux_hw_mono0 hrr0.1 hw0.2.2) ?_
    refine anyRange_eq_true (Nat.zero_le _) hu1.1 ?_; extract_lets
    refine if_neg_eq_true (by simp; exact hu1.2) ?_
    refine if_neg_eq_true (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt]; exact aux_hw_mono0 hrr1.1 hw1.2.2) ?_
    refine if_neg_eq_true (by
      cases hb : bit ew 0
      · simp
      · have h1 := hor01 hb; have h2 := he01 hb
        simp only [Bool.true_and, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, not_not, not_lt]
        exact ⟨h1, by exact aux_he_mono hrr0.1 hrr1.1 h2⟩) ?_
    refine anyRange_eq_true (Nat.zero_le _) hu2.1 ?_; extract_lets
    refine if_neg_eq_true (by simp; exact hu2.2) ?_
    refine if_neg_eq_true (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt]; exact aux_hw_mono0 hrr2.1 hw2.2.2) ?_
    refine if_neg_eq_true (by
      simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, not_and, not_not, not_lt]
      exact ⟨fun h => ⟨hor02 h, by have := he02 h; exact aux_he_mono hrr0.1 hrr2.1 this⟩,
             fun h => ⟨hor12 h, by have := he12 h; exact aux_he_mono hrr1.1 hrr2.1 this⟩⟩) ?_
    refine anyRange_eq_true (Nat.zero_le _) hu3.1 ?_; extract_lets
    refine if_neg_eq_true (by simp; exact hu3.2) ?_
    refine if_neg_eq_true (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt]; exact aux_hw_mono1 hrr3.1 hw3.2.2) ?_
    refine if_neg_eq_true (by
      simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, not_and, not_not, not_lt]
      exact ⟨⟨fun h => ⟨hor03 h, by have := he03 h; exact aux_he_mono1 hrr0.1 hrr3.1 this⟩,
              fun h => ⟨hor13 h, by have := he13 h; exact aux_he_mono1 hrr1.1 hrr3.1 this⟩⟩,
             fun h => ⟨hor23 h, by have := he23 h; exact aux_he_mono1 hrr2.1 hrr3.1 this⟩⟩) ?_
    refine anyRange_eq_true (Nat.zero_le _) hu4.1 ?_; extract_lets
    refine if_neg_eq_true (by simp; exact hu4.2) ?_
    refine if_neg_eq_true (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt]; exact aux_hw_mono1 hrr4.1 hw4.2.2) ?_
    refine if_neg_eq_true (by
      simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, not_and, not_not, not_lt]
      exact ⟨⟨fun h => ⟨hor04 h, by have := he04 h; exact aux_he_mono1 hrr0.1 hrr4.1 this⟩,
              fun h => ⟨hor14 h, by have := he14 h; exact aux_he_mono1 hrr1.1 hrr4.1 this⟩⟩,
             fun h => ⟨hor24 h, by have := he24 h; exact aux_he_mono1 hrr2.1 hrr4.1 this⟩⟩) ?_
    refine if_neg_eq_true (by simp only [decide_eq_true_eq, not_lt]; exact hcovB_le'.trans hcovE') ?_
    refine anyRange_eq_true (Nat.zero_le _) (le_min hex_cap (aux_ex_57_u hpd_rel hspE_ge hspE')) ?_; extract_lets
    refine if_neg_eq_true (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt]; exact le_trans (Nat.sub_le_sub_left hry5_le _) hndE) ?_
    refine anyRange_eq_true heAY.1 heAY.2 ?_; extract_lets
    let sumMtU := min (4 - p0) ((11 - r0 - qd0 - pop3 u0 - td0 - p0) / 2) +
      min (4 - p1) ((11 - r1 - qd1 - pop3 u1 - td1 - p1) / 2) +
      min (4 - p2) ((11 - r2 - qd2 - pop3 u2 - td2 - p2) / 2) +
      min (4 - p3) ((11 - r3 - 2 - qd3 - pop3 u3 - td3 - p3) / 2) +
      min (4 - p4) ((11 - r4 - 2 - qd4 - pop3 u4 - td4 - p4) / 2)
    have hmtU_ge : sumMtE ≤ sumMtU := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hm0.1 hm1.1) hm2.1) hm3.1) hm4.1
    obtain ⟨hndU_le, hspU_le, hmRU_ge, _⟩ := ny_mono_step
      (P := p0 + p1 + p2 + p3 + p4) (eAY := eAY) (bm := bm) (nY5 := nY5) (csz2 := pop3 csz2)
      hpd_rel hry5_le hmtU_ge hspE_eq rfl
    have htbl_mono := tbl4Ny_mono hDp (hP15.trans (by decide)) heAY_rng.2 hmRU_ge (min_le_of_right_le (min_le_right _ _))
    rw [← aux_sp3_eq] at hspU_le hmRU_ge htbl_mono
    refine if_neg_eq_true (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt]; exact ⟨hspU_le.trans hspE, aux_ru_le_u hruE_eq hcovB_le' hndU_le hruE'⟩) ?_
    refine if_neg_eq_true (by simp only [decide_eq_true_eq, not_lt]; exact aux_hb_rel_5_u hhbE hndU_le hcovB_le hrr0.1 hrr1.1 hrr2.1 hrr3.1 hrr4.1 hpr0.1 hpr1.1 hpr2.1 hpr3.1 hpr4.1) ?_
    refine if_neg_eq_true (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt]; exact hmRE.trans hmRU_ge) ?_
    refine if_neg_eq_true (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt]; exact aux_uC2_u huC2E hsumAcE hndU_le htbl_mono hsA_le) ?_
    exact hexact
  unfold checkLeafNy; extract_lets
  refine if_neg_eq_true (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt]; exact aux_pre_leaf hP15 hpd_rel hspE_ge hspE' hruE_eq hruE' (hcov_ttMin.trans hcovB_le')) ?_
  refine anyRange_eq_true hnY5.1 hnY5.2 ?_; extract_lets
  have hry5_pz_ge :
      (if 0 < p0 && canY5U bm u0 then min nY5 (r0 - e0) else 0) +
      (if 0 < p1 && canY5U bm u1 then min nY5 (r1 - e1) else 0) +
      (if 0 < p2 && canY5U bm u2 then min nY5 (r2 - e2) else 0) +
      (if 0 < p3 && canY5U bm u3 then min nY5 (r3 - e3) else 0) +
      (if 0 < p4 && canY5U bm u4 then min nY5 (r4 - e4) else 0) ≤
      (if 0 < p0 && 2 + mf0_0 ≤ uhOf0 td0 0 qd0 r0 then min nY5 (r0 - e0) else 0) +
      (if 0 < p1 && 2 + mf0_1 ≤ uhOf0 td1 0 qd1 r1 then min nY5 (r1 - e1) else 0) +
      (if 0 < p2 && 2 + mf0_2 ≤ uhOf0 td2 0 qd2 r2 then min nY5 (r2 - e2) else 0) +
      (if 0 < p3 && 2 + p3 ≤ uhOf0 td3 1 qd3 r3 then min nY5 (r3 - e3) else 0) +
      (if 0 < p4 && 2 + p4 ≤ uhOf0 td4 1 qd4 r4 then min nY5 (r4 - e4) else 0) :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (hcan_uh' td0 0 qd0 p0 r0 rr0 u0 mf0_0 (r0 - e0) hrr0.1 hw0.2.2.2.1)
      (hcan_uh' td1 0 qd1 p1 r1 rr1 u1 mf0_1 (r1 - e1) hrr1.1 hw1.2.2.2.1))
      (hcan_uh' td2 0 qd2 p2 r2 rr2 u2 mf0_2 (r2 - e2) hrr2.1 hw2.2.2.2.1))
      (hcan_uh' td3 1 qd3 p3 r3 rr3 u3 p3 (r3 - e3) hrr3.1 hw3.2.2.2.1))
      (hcan_uh' td4 1 qd4 p4 r4 rr4 u4 p4 (r4 - e4) hrr4.1 hw4.2.2.2.1)
  have hcap_ex_ge :
      (if p0 == 0 && canY5U bm u0 then min nY5 (maxExUW td0 0 qd0 e0 1 (mf0W bm 0) p0 u0) else 0) +
      (if p1 == 0 && canY5U bm u1 then min nY5 (maxExUW td1 0 qd1 e1 1 (mf0W bm 1) p1 u1) else 0) +
      (if p2 == 0 && canY5U bm u2 then min nY5 (maxExUW td2 0 qd2 e2 1 (mf0W bm 2) p2 u2) else 0) +
      (if p3 == 0 && canY5U bm u3 then min nY5 (maxExUW td3 1 qd3 e3 0 0 p3 u3) else 0) +
      (if p4 == 0 && canY5U bm u4 then min nY5 (maxExUW td4 1 qd4 e4 0 0 p4 u4) else 0) ≤
      (if p0 == 0 then min nY5 (maxEx0W td0 0 qd0 bu0 e0 1 (mf0W bm 0) p0) else 0) +
      (if p1 == 0 then min nY5 (maxEx0W td1 0 qd1 bu1 e1 1 (mf0W bm 1) p1) else 0) +
      (if p2 == 0 then min nY5 (maxEx0W td2 0 qd2 bu2 e2 1 (mf0W bm 2) p2) else 0) +
      (if p3 == 0 then min nY5 (maxEx0W td3 1 qd3 bu3 e3 0 0 p3) else 0) +
      (if p4 == 0 then min nY5 (maxEx0W td4 1 qd4 bu4 e4 0 0 p4) else 0) :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (hcan_ex td0 0 qd0 bu0 e0 1 (mf0W bm 0) p0 u0 hpop0)
      (hcan_ex td1 0 qd1 bu1 e1 1 (mf0W bm 1) p1 u1 hpop1))
      (hcan_ex td2 0 qd2 bu2 e2 1 (mf0W bm 2) p2 u2 hpop2))
      (hcan_ex td3 1 qd3 bu3 e3 0 0 p3 u3 hpop3))
      (hcan_ex td4 1 qd4 bu4 e4 0 0 p4 u4 hpop4)
  have hanyE : anyRange 0 (min
      ((if p0 == 0 then min nY5 (maxEx0W td0 0 qd0 bu0 e0 1 (mf0W bm 0) p0) else 0) +
       (if p1 == 0 then min nY5 (maxEx0W td1 0 qd1 bu1 e1 1 (mf0W bm 1) p1) else 0) +
       (if p2 == 0 then min nY5 (maxEx0W td2 0 qd2 bu2 e2 1 (mf0W bm 2) p2) else 0) +
       (if p3 == 0 then min nY5 (maxEx0W td3 1 qd3 bu3 e3 0 0 p3) else 0) +
       (if p4 == 0 then min nY5 (maxEx0W td4 1 qd4 bu4 e4 0 0 p4) else 0)) ((57 - pdA) / 2))
      (fun ex' =>
        let nd := 4 * nY5 - (((if 0 < p0 && 2 + mf0_0 ≤ uhOf0 td0 0 qd0 r0 then min nY5 (r0 - e0) else 0) +
          (if 0 < p1 && 2 + mf0_1 ≤ uhOf0 td1 0 qd1 r1 then min nY5 (r1 - e1) else 0) +
          (if 0 < p2 && 2 + mf0_2 ≤ uhOf0 td2 0 qd2 r2 then min nY5 (r2 - e2) else 0) +
          (if 0 < p3 && 2 + p3 ≤ uhOf0 td3 1 qd3 r3 then min nY5 (r3 - e3) else 0) +
          (if 0 < p4 && 2 + p4 ≤ uhOf0 td4 1 qd4 r4 then min nY5 (r4 - e4) else 0)) + ex')
        if nY5 * (6 - nY5) < nd then false else
        let mz := (nd + 2) / 3
        anyRange ((nY5 + 1) / 2) (c2 nY5) fun eAY' =>
          let sumAcY := max (p0 + p1 + p2 + p3 + p4 + 2 * eAY') ((if bm == 0 then 2 else 4) * nY5 + 2 * mz + nd)
          let sp := 15 + pdA + 2 * ex' + 2 * nd + (sumAcY - (p0 + p1 + p2 + p3 + p4))
          if 72 < sp || 100 < 39 + ((3 - pop5 m0) + (3 - pop5 m1) + (3 - pop5 m2)) + ruA + 2 * ex' + 2 * nd then false else
          if 12 + (p0 + p1 + p2 + p3 + p4) + 2 * eAY' < ((r0 - e0) + (r1 - e1) + (r2 - e2) + (r3 - e3) + (r4 - e4)) + ex' + 2 * nd + 2 * ((3 - pop5 m0) + (3 - pop5 m1) + (3 - pop5 m2)) then false else
          let mT := min 12 ((120 - sp) / 6)
          let mR := min (mT - 3) (min ((24 - (p0 + p1 + p2 + p3 + p4) - 2 * eAY' +
            (mt0W td0 0 qd0 bu0 p0 r0 + mt0W td1 0 qd1 bu1 p1 r1 + mt0W td2 0 qd2 bu2 p2 r2 + mt0W td3 1 qd3 bu3 p3 r3 + mt0W td4 1 qd4 bu4 p4 r4)) / 3) 12)
          4 ≤ mR && c2 (3 - pop5 m0) + c2 (3 - pop5 m1) + c2 (3 - pop5 m2) + nd + eAY' + tbl4Ny (p0 + p1 + p2 + p3 + p4) eAY' mR ≤ 15) = true := by
    refine anyRange_eq_true (Nat.zero_le _) (le_min (hex_cap.trans hcap_ex_ge) (aux_ex_57_c hpd_rel hspE_ge hspE')) ?_
    let sumMtC := mt0W td0 0 qd0 bu0 p0 r0 + mt0W td1 0 qd1 bu1 p1 r1 + mt0W td2 0 qd2 bu2 p2 r2 + mt0W td3 1 qd3 bu3 p3 r3 + mt0W td4 1 qd4 bu4 p4 r4
    have hmtC_ge : sumMtE ≤ sumMtC := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hm0.1.trans hm0.2) (hm1.1.trans hm1.2)) (hm2.1.trans hm2.2)) (hm3.1.trans hm3.2)) (hm4.1.trans hm4.2)
    obtain ⟨hndC_le, hspC_le, _, hmRC_ge⟩ := ny_mono_step
      (P := p0 + p1 + p2 + p3 + p4) (eAY := eAY) (bm := bm) (nY5 := nY5) (csz2 := pop3 csz2)
      (le_trans (Nat.add_le_add_right (Nat.le_add_right pdA exPd) (2 * ex)) hpd_rel) (hry5_le.trans (Nat.add_le_add_right hry5_pz_ge ex)) hmtC_ge hspE_eq rfl
    have htbl_c := tbl4Ny_mono hDp (hP15.trans (by decide)) heAY_rng.2 hmRC_ge (min_le_of_right_le (min_le_right _ _))
    rw [← aux_sp2_eq] at hspC_le hmRC_ge htbl_c
    extract_lets
    refine if_neg_eq_true (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt]; exact hndC_le.trans hndE) ?_
    refine anyRange_eq_true heAY.1 heAY.2 ?_
    extract_lets
    refine if_neg_eq_true (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt]; exact ⟨hspC_le.trans hspE, aux_ru_le_c hruE_eq (hcov_ttMin.trans hcovB_le') hndC_le hruE'⟩) ?_
    refine if_neg_eq_true (by simp only [decide_eq_true_eq, not_lt]; exact aux_hb_rel_5_c hhbE hndC_le (hcov_ttMin.trans hcovB_le) hrr0.1 hrr1.1 hrr2.1 hrr3.1 hrr4.1 hpr0.1 hpr1.1 hpr2.1 hpr3.1 hpr4.1) ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hmRE.trans hmRC_ge, aux_c2_drop huC2E hndC_le htbl_c⟩
  refine if_neg_eq_true (by simp; exact hanyE) ?_
  exact anyRange_eq_true (Nat.zero_le _) hcsz hcheckU

private lemma bit_mask9_props (ew : Nat) (hew : ew ≤ 511) :
    ew = b2n (bit ew 0) + b2n (bit ew 1) * 2 + b2n (bit ew 2) * 4 + b2n (bit ew 3) * 8 +
      b2n (bit ew 4) * 16 + b2n (bit ew 5) * 32 + b2n (bit ew 6) * 64 +
      b2n (bit ew 7) * 128 + b2n (bit ew 8) * 256 ∧
    degW ew 0 = b2n (bit ew 0) + b2n (bit ew 1) + b2n (bit ew 2) + b2n (bit ew 3) ∧
    degW ew 1 = b2n (bit ew 0) + b2n (bit ew 4) + b2n (bit ew 5) + b2n (bit ew 6) ∧
    degW ew 2 = b2n (bit ew 1) + b2n (bit ew 4) + b2n (bit ew 7) + b2n (bit ew 8) ∧
    degW ew 3 = b2n (bit ew 2) + b2n (bit ew 5) + b2n (bit ew 7) ∧
    degW ew 4 = b2n (bit ew 3) + b2n (bit ew 6) + b2n (bit ew 8) := by
  have h9 : bit ew 9 = false := by unfold bit; simp; omega
  have heq : ew = b2n (bit ew 0) + b2n (bit ew 1) * 2 + b2n (bit ew 2) * 4 + b2n (bit ew 3) * 8 +
      b2n (bit ew 4) * 16 + b2n (bit ew 5) * 32 + b2n (bit ew 6) * 64 +
      b2n (bit ew 7) * 128 + b2n (bit ew 8) * 256 := by
    have hb : ∀ k, b2n (bit ew k) = (ew / 2 ^ k) % 2 := fun k => by
      unfold bit b2n
      have : (ew / 2 ^ k) % 2 = 0 ∨ (ew / 2 ^ k) % 2 = 1 := by omega
      rcases this with h | h <;> simp [h]
    rw [hb 0, hb 1, hb 2, hb 3, hb 4, hb 5, hb 6, hb 7, hb 8]
    omega
  exact ⟨heq, rfl, rfl, rfl, by unfold degW; rw [h9]; rfl, by unfold degW; rw [h9]; rfl⟩


private lemma minN_eq (a b : Nat) : minN a b = min a b := by
  unfold minN; cases h : Nat.ble a b
  · have : ¬ a ≤ b := fun hle => by rw [Nat.ble_eq.mpr hle] at h; exact Bool.false_ne_true h.symm
    simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · have := Nat.ble_eq.mp h; simp only [↓reduceIte]; omega

private lemma maxN_eq (a b : Nat) : maxN a b = max a b := by
  unfold maxN; cases h : Nat.ble a b
  · have : ¬ a ≤ b := fun hle => by rw [Nat.ble_eq.mpr hle] at h; exact Bool.false_ne_true h.symm
    simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · have := Nat.ble_eq.mp h; simp only [↓reduceIte]; omega

private lemma ble_eq_decide (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  cases h : Nat.ble a b
  · have : ¬ a ≤ b := fun hle => by rw [Nat.ble_eq.mpr hle] at h; exact Bool.false_ne_true h.symm
    simp [this]
  · simp [Nat.ble_eq.mp h]

private lemma blt_eq_decide (a b : Nat) : Nat.blt a b = decide (a < b) := by
  cases h : Nat.blt a b
  · have : ¬ a < b := fun hlt => by rw [Nat.blt_eq.mpr hlt] at h; exact Bool.false_ne_true h.symm
    simp [this]
  · simp [Nat.blt_eq.mp h]

private lemma blt_false_of_le {a b : Nat} (h : b ≤ a) : Nat.blt a b = false := by
  cases hb : Nat.blt a b
  · rfl
  · exact absurd (Nat.blt_eq.mp hb) (by omega)

private lemma or3_false {a b c : Bool} (ha : a = false) (hb : b = false) (hc : c = false) :
    (a || b || c) = false := by
  rw [ha, hb, hc]; rfl

private lemma or5_false {a b c d e : Bool}
    (ha : a = false) (hb : b = false) (hc : c = false) (hd : d = false) (he : e = false) :
    (a || b || c || d || e) = false := by
  rw [ha, hb, hc, hd, he]; rfl

private lemma or8_false {a b c d e f g h : Bool}
    (ha : a = false) (hb : b = false) (hc : c = false) (hd : d = false)
    (he : e = false) (hf : f = false) (hg : g = false) (hh : h = false) :
    (a || b || c || d || e || f || g || h) = false := by
  rw [ha, hb, hc, hd, he, hf, hg, hh]; rfl

private lemma if_bool_false_eq_true_of {c : Bool} {b : Bool} (hc : c = false) (hb : b = true) :
    (if c = true then false else b) = true := by
  rw [hc]; exact hb
private lemma not_eq_false_of {b : Bool} (h : b = true) : (!b) = false := by rw [h]; rfl

private lemma if_false_eq_true_elim {c : Bool} {b : Bool} (h : (if c = true then false else b) = true) :
    c = false ∧ b = true := by
  cases c
  · exact ⟨rfl, h⟩
  · cases h

private lemma if_prop_false_eq_true_elim {p : Prop} [Decidable p] {b : Bool} (h : (if p then false else b) = true) :
    ¬ p ∧ b = true := by
  by_cases hp : p
  · rw [if_pos hp] at h; cases h
  · rw [if_neg hp] at h; exact ⟨hp, h⟩

private lemma covers5_zero {em : Nat} (hem : em < 512) (hc : covers5 em 0 = true) : em = 0 := by
  have hb : bit 0 0 = false ∧ bit 0 1 = false ∧ bit 0 2 = false ∧ bit 0 3 = false ∧ bit 0 4 = false := by decide
  unfold covers5 at hc
  simp only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2, Bool.or_false, Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hc
  have h := (bit_mask9_props em (by omega)).1
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8] at h
  exact h

private lemma minVC5_le {em m : Nat} (hem : em < 512) (hm : m < 32) (hc : covers5 em m = true) :
    minVC5 em ≤ pop5 m := by
  unfold minVC5
  by_cases h0 : em = 0
  · simp [h0]
  · rw [if_neg (by simp [h0])]
    change (if covers5 em 1 || covers5 em 2 || covers5 em 4 || covers5 em 8 || covers5 em 16 then 1
      else if covers5 em 3 || covers5 em 5 || covers5 em 6 || covers5 em 9 || covers5 em 10 || covers5 em 12 || covers5 em 17 || covers5 em 18 || covers5 em 20 || covers5 em 24 then 2
      else if covers5 em 7 || covers5 em 11 || covers5 em 13 || covers5 em 14 || covers5 em 19 || covers5 em 21 || covers5 em 22 || covers5 em 25 || covers5 em 26 || covers5 em 28 then 3
      else 4) ≤ pop5 m
    have hle1 : ∀ c1 c2 c3 : Bool, c1 = true → (if c1 = true then 1 else if c2 = true then 2 else if c3 = true then 3 else 4) ≤ 1 := by
      intro c1 c2 c3 h; cases c1 <;> cases c2 <;> cases c3 <;> simp_all
    have hle2 : ∀ c1 c2 c3 : Bool, c2 = true → (if c1 = true then 1 else if c2 = true then 2 else if c3 = true then 3 else 4) ≤ 2 := by
      intro c1 c2 c3 h; cases c1 <;> cases c2 <;> cases c3 <;> simp_all
    have hle3 : ∀ c1 c2 c3 : Bool, c3 = true → (if c1 = true then 1 else if c2 = true then 2 else if c3 = true then 3 else 4) ≤ 3 := by
      intro c1 c2 c3 h; cases c1 <;> cases c2 <;> cases c3 <;> simp_all
    have hle4 : ∀ c1 c2 c3 : Bool, (if c1 = true then 1 else if c2 = true then 2 else if c3 = true then 3 else 4) ≤ 4 := by
      intro c1 c2 c3; cases c1 <;> cases c2 <;> cases c3 <;> decide
    interval_cases m
    · exact absurd (covers5_zero hem hc) h0
    all_goals first
      | (refine le_trans (hle1 _ _ _ ?_) (by decide); simp [hc]; done)
      | (refine le_trans (hle2 _ _ _ ?_) (by decide); simp [hc]; done)
      | (refine le_trans (hle3 _ _ _ ?_) (by decide); simp [hc]; done)
      | exact le_trans (hle4 _ _ _) (by decide)

private lemma colEdgeMask_lt (ew bu0 bu1 bu2 bu3 bu4 c : Nat) :
    colEdgeMask ew bu0 bu1 bu2 bu3 bu4 c < 512 := by
  unfold colEdgeMask; dsimp only
  have hb : ∀ x : Bool, b2n x ≤ 1 := fun x => by cases x <;> decide
  have := hb (bit ew 0 && !bit bu0 c && !bit bu1 c)
  have := hb (bit ew 1 && !bit bu0 c && !bit bu2 c)
  have := hb (bit ew 2 && !bit bu0 c && !bit bu3 c)
  have := hb (bit ew 3 && !bit bu0 c && !bit bu4 c)
  have := hb (bit ew 4 && !bit bu1 c && !bit bu2 c)
  have := hb (bit ew 5 && !bit bu1 c && !bit bu3 c)
  have := hb (bit ew 6 && !bit bu1 c && !bit bu4 c)
  have := hb (bit ew 7 && !bit bu2 c && !bit bu3 c)
  have := hb (bit ew 8 && !bit bu2 c && !bit bu4 c)
  omega

private lemma bit_mask5_props (b0 b1 b2 b3 b4 : Bool) :
    let m := b2n b0 + b2n b1 * 2 + b2n b2 * 4 + b2n b3 * 8 + b2n b4 * 16
    m < 32 ∧ pop5 m = b2n b0 + b2n b1 + b2n b2 + b2n b3 + b2n b4 ∧
    bit m 0 = b0 ∧ bit m 1 = b1 ∧ bit m 2 = b2 ∧ bit m 3 = b3 ∧ bit m 4 = b4 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

private lemma bit_b2n_0 (b : Bool) : bit (b2n b) 0 = b := by cases b <;> decide
private lemma bit_horner_0 (b : Bool) (n : Nat) : bit (b2n b + n * 2) 0 = b := by
  unfold bit; cases b <;> simp [b2n]
private lemma bit_horner_succ (b : Bool) (n k : Nat) : bit (b2n b + n * 2) (k + 1) = bit n k := by
  unfold bit
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.div_div_eq_div_mul]
  have hdiv : (b2n b + n * 2) / 2 = n := by cases b <;> simp [b2n] <;> omega
  rw [hdiv]

private lemma bit_mask9_v5 (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) :
    let ew := b2n b0 + b2n b1 * 2 + b2n b2 * 4 + b2n b3 * 8 + b2n b4 * 16 +
      b2n b5 * 32 + b2n b6 * 64 + b2n b7 * 128 + b2n b8 * 256
    bit ew 0 = b0 ∧ bit ew 1 = b1 ∧ bit ew 2 = b2 ∧ bit ew 3 = b3 ∧ bit ew 4 = b4 ∧
    bit ew 5 = b5 ∧ bit ew 6 = b6 ∧ bit ew 7 = b7 ∧ bit ew 8 = b8 := by
  have hh : b2n b0 + b2n b1 * 2 + b2n b2 * 4 + b2n b3 * 8 + b2n b4 * 16 +
      b2n b5 * 32 + b2n b6 * 64 + b2n b7 * 128 + b2n b8 * 256 =
      b2n b0 + (b2n b1 + (b2n b2 + (b2n b3 + (b2n b4 + (b2n b5 + (b2n b6 + (b2n b7 + b2n b8 * 2) * 2) * 2) * 2) * 2) * 2) * 2) * 2 := by
    omega
  dsimp only; rw [hh]
  refine ⟨bit_horner_0 _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bit_horner_succ, bit_horner_0]
  · rw [bit_horner_succ, bit_horner_succ, bit_horner_0]
  · rw [bit_horner_succ, bit_horner_succ, bit_horner_succ, bit_horner_0]
  · rw [bit_horner_succ, bit_horner_succ, bit_horner_succ, bit_horner_succ, bit_horner_0]
  · rw [bit_horner_succ, bit_horner_succ, bit_horner_succ, bit_horner_succ, bit_horner_succ, bit_horner_0]
  · rw [bit_horner_succ, bit_horner_succ, bit_horner_succ, bit_horner_succ, bit_horner_succ, bit_horner_succ, bit_horner_0]
  · rw [bit_horner_succ, bit_horner_succ, bit_horner_succ, bit_horner_succ, bit_horner_succ, bit_horner_succ, bit_horner_succ, bit_horner_0]
  · rw [bit_horner_succ, bit_horner_succ, bit_horner_succ, bit_horner_succ, bit_horner_succ, bit_horner_succ, bit_horner_succ, bit_horner_succ, bit_b2n_0]

private lemma bit_colEdgeMask (ew bu0 bu1 bu2 bu3 bu4 c : Nat) :
    let em := colEdgeMask ew bu0 bu1 bu2 bu3 bu4 c
    bit em 0 = (bit ew 0 && !bit bu0 c && !bit bu1 c) ∧
    bit em 1 = (bit ew 1 && !bit bu0 c && !bit bu2 c) ∧
    bit em 2 = (bit ew 2 && !bit bu0 c && !bit bu3 c) ∧
    bit em 3 = (bit ew 3 && !bit bu0 c && !bit bu4 c) ∧
    bit em 4 = (bit ew 4 && !bit bu1 c && !bit bu2 c) ∧
    bit em 5 = (bit ew 5 && !bit bu1 c && !bit bu3 c) ∧
    bit em 6 = (bit ew 6 && !bit bu1 c && !bit bu4 c) ∧
    bit em 7 = (bit ew 7 && !bit bu2 c && !bit bu3 c) ∧
    bit em 8 = (bit ew 8 && !bit bu2 c && !bit bu4 c) := by
  unfold colEdgeMask; dsimp only
  exact bit_mask9_v5 (bit ew 0 && !bit bu0 c && !bit bu1 c)
    (bit ew 1 && !bit bu0 c && !bit bu2 c) (bit ew 2 && !bit bu0 c && !bit bu3 c)
    (bit ew 3 && !bit bu0 c && !bit bu4 c) (bit ew 4 && !bit bu1 c && !bit bu2 c)
    (bit ew 5 && !bit bu1 c && !bit bu3 c) (bit ew 6 && !bit bu1 c && !bit bu4 c)
    (bit ew 7 && !bit bu2 c && !bit bu3 c) (bit ew 8 && !bit bu2 c && !bit bu4 c)

private lemma pop3_sub_bits {bu u : Nat} (hbu : bu ≤ 7) (hu : u ≤ 7) (hs : sub3 bu u = true) :
    pop3 u - pop3 bu = b2n (!bit bu 0 && bit u 0) + b2n (!bit bu 1 && bit u 1) + b2n (!bit bu 2 && bit u 2) := by
  interval_cases bu <;> interval_cases u <;> revert hs <;> decide

private lemma or3_eq7_bit {a b c : Nat} (ha : a ≤ 7) (hb : b ≤ 7) (hc : c < 3) (h : or3 a b = 7) :
    bit a c = true ∨ bit b c = true := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> revert h <;> decide

private lemma minExRu_le {ew bu0 bu1 bu2 bu3 bu4 u0 u1 u2 u3 u4 : Nat}
    (hbu0 : bu0 ≤ 7) (hbu1 : bu1 ≤ 7) (hbu2 : bu2 ≤ 7) (hbu3 : bu3 ≤ 7) (hbu4 : bu4 ≤ 7)
    (hu0 : u0 ≤ 7) (hu1 : u1 ≤ 7) (hu2 : u2 ≤ 7) (hu3 : u3 ≤ 7) (hu4 : u4 ≤ 7)
    (hs0 : sub3 bu0 u0 = true) (hs1 : sub3 bu1 u1 = true) (hs2 : sub3 bu2 u2 = true)
    (hs3 : sub3 bu3 u3 = true) (hs4 : sub3 bu4 u4 = true)
    (he01 : bit ew 0 = true → or3 u0 u1 = 7) (he02 : bit ew 1 = true → or3 u0 u2 = 7)
    (he03 : bit ew 2 = true → or3 u0 u3 = 7) (he04 : bit ew 3 = true → or3 u0 u4 = 7)
    (he12 : bit ew 4 = true → or3 u1 u2 = 7) (he13 : bit ew 5 = true → or3 u1 u3 = 7)
    (he14 : bit ew 6 = true → or3 u1 u4 = 7) (he23 : bit ew 7 = true → or3 u2 u3 = 7)
    (he24 : bit ew 8 = true → or3 u2 u4 = 7) :
    minExRu ew bu0 bu1 bu2 bu3 bu4 ≤
      (pop3 u0 - pop3 bu0) + (pop3 u1 - pop3 bu1) + (pop3 u2 - pop3 bu2) + (pop3 u3 - pop3 bu3) + (pop3 u4 - pop3 bu4) := by
  have hcol (c : Nat) (hc : c < 3) :
      minVC5 (colEdgeMask ew bu0 bu1 bu2 bu3 bu4 c) ≤
        b2n (!bit bu0 c && bit u0 c) + b2n (!bit bu1 c && bit u1 c) + b2n (!bit bu2 c && bit u2 c) +
        b2n (!bit bu3 c && bit u3 c) + b2n (!bit bu4 c && bit u4 c) := by
    let d0 := !bit bu0 c && bit u0 c; let d1 := !bit bu1 c && bit u1 c
    let d2 := !bit bu2 c && bit u2 c; let d3 := !bit bu3 c && bit u3 c; let d4 := !bit bu4 c && bit u4 c
    let m := b2n d0 + b2n d1 * 2 + b2n d2 * 4 + b2n d3 * 8 + b2n d4 * 16
    have hm := bit_mask5_props d0 d1 d2 d3 d4
    have hbm := bit_colEdgeMask ew bu0 bu1 bu2 bu3 bu4 c
    have hcov : covers5 (colEdgeMask ew bu0 bu1 bu2 bu3 bu4 c) m = true := by
      have edge_ok : ∀ (eb : Bool) (bua bub ua ub : Bool) (hor : eb = true → ua = true ∨ ub = true),
          (!(eb && !bua && !bub) || (!bua && ua) || (!bub && ub)) = true := by
        intro eb bua bub ua ub hor
        cases eb <;> cases bua <;> cases bub <;> simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, Bool.true_or, Bool.false_or]
        rcases hor rfl with h | h <;> simp [h]
      unfold covers5
      rw [hbm.1, hbm.2.1, hbm.2.2.1, hbm.2.2.2.1, hbm.2.2.2.2.1, hbm.2.2.2.2.2.1,
          hbm.2.2.2.2.2.2.1, hbm.2.2.2.2.2.2.2.1, hbm.2.2.2.2.2.2.2.2,
          hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2]
      simp only [Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨edge_ok _ _ _ _ _ (fun h => or3_eq7_bit hu0 hu1 hc (he01 h)),
        edge_ok _ _ _ _ _ (fun h => or3_eq7_bit hu0 hu2 hc (he02 h))⟩,
        edge_ok _ _ _ _ _ (fun h => or3_eq7_bit hu0 hu3 hc (he03 h))⟩,
        edge_ok _ _ _ _ _ (fun h => or3_eq7_bit hu0 hu4 hc (he04 h))⟩,
        edge_ok _ _ _ _ _ (fun h => or3_eq7_bit hu1 hu2 hc (he12 h))⟩,
        edge_ok _ _ _ _ _ (fun h => or3_eq7_bit hu1 hu3 hc (he13 h))⟩,
        edge_ok _ _ _ _ _ (fun h => or3_eq7_bit hu1 hu4 hc (he14 h))⟩,
        edge_ok _ _ _ _ _ (fun h => or3_eq7_bit hu2 hu3 hc (he23 h))⟩,
        edge_ok _ _ _ _ _ (fun h => or3_eq7_bit hu2 hu4 hc (he24 h))⟩
    have hle := minVC5_le (colEdgeMask_lt ew bu0 bu1 bu2 bu3 bu4 c) hm.1 hcov
    rw [hm.2.1] at hle; exact hle
  have h0 := hcol 0 (by decide); have h1 := hcol 1 (by decide); have h2 := hcol 2 (by decide)
  rw [pop3_sub_bits hbu0 hu0 hs0, pop3_sub_bits hbu1 hu1 hs1, pop3_sub_bits hbu2 hu2 hs2,
      pop3_sub_bits hbu3 hu3 hs3, pop3_sub_bits hbu4 hu4 hs4]
  unfold minExRu; omega

private lemma tbl4Ny_planes (hTp : Tbl4POk) {P eAY mR : Nat} (he1 : 1 ≤ eAY) (he3 : eAY ≤ 3) (hP : P ≤ 15)
    (hm4 : 4 ≤ mR) (hm12 : mR ≤ 12) (ht : tbl4Ny P eAY mR ≤ 15) :
    120 - 10 * eAY ≤ 6 * mR + 4 * tbl4Ny P eAY mR + 5 * P ∧
    48 - 4 * eAY ≤ 3 * mR + tbl4Ny P eAY mR + 2 * P := by
  have hck : checkTbl4P eAY = true := by
    interval_cases eAY
    · exact hTp.1
    · exact hTp.2.1
    · exact hTp.2.2
  have h := allUp_of_eq_true (allUp_of_eq_true hck P (Nat.zero_le _) (by omega)) mR hm4 (by omega)
  simp only [Nat.ble_eq.mpr ht, ↓reduceIte, Bool.and_eq_true] at h
  exact ⟨Nat.ble_eq.mp h.1, Nat.ble_eq.mp h.2⟩

private lemma list_isEmpty_false_of_mem {α : Type} {x : α} {xs : List α} (h : x ∈ xs) :
    xs.isEmpty = false := by
  cases xs with
  | nil => cases h
  | cons _ _ => rfl

private lemma list_any_eq_true_of_mem {α : Type} {x : α} {xs : List α} {f : α → Bool}
    (hm : x ∈ xs) (hf : f x = true) : xs.any f = true :=
  List.any_eq_true.mpr ⟨x, hm, hf⟩

private lemma sum5_sub {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Nat}
    (h0 : b0 ≤ a0) (h1 : b1 ≤ a1) (h2 : b2 ≤ a2) (h3 : b3 ≤ a3) (h4 : b4 ≤ a4) :
    (a0 - b0) + (a1 - b1) + (a2 - b2) + (a3 - b3) + (a4 - b4) =
      (a0 + a1 + a2 + a3 + a4) - (b0 + b1 + b2 + b3 + b4) := by omega

private lemma reqCNy_ge_bm (bm nv0 nv1 nv2 nv3 nv4 u0 u1 u2 u3 u4 c : Nat) :
    (if bit bm c then 6 else 0) ≤ reqCNy bm nv0 nv1 nv2 nv3 nv4 u0 u1 u2 u3 u4 c := by
  unfold reqCNy; dsimp only
  split_ifs <;> omega

private lemma covB0_le_covBaseNy (m0 m1 m2 bm nv0 nv1 nv2 nv3 nv4 u0 u1 u2 u3 u4 : Nat) :
    maxN (if bit bm 0 then 6 else 0) (3 - pop5 m0) +
    maxN (if bit bm 1 then 6 else 0) (3 - pop5 m1) +
    maxN (if bit bm 2 then 6 else 0) (3 - pop5 m2) ≤
    covBaseNy m0 m1 m2 bm nv0 nv1 nv2 nv3 nv4 u0 u1 u2 u3 u4 := by
  rw [maxN_eq, maxN_eq, maxN_eq]; unfold covBaseNy
  have r0' := reqCNy_ge_bm bm nv0 nv1 nv2 nv3 nv4 u0 u1 u2 u3 u4 0
  have r1' := reqCNy_ge_bm bm nv0 nv1 nv2 nv3 nv4 u0 u1 u2 u3 u4 1
  have r2' := reqCNy_ge_bm bm nv0 nv1 nv2 nv3 nv4 u0 u1 u2 u3 u4 2
  omega

private lemma t2MinNy_eq (m0 m1 m2 csz2 badE u0 u1 u2 u3 u4 : Nat) (ok0 ok1 ok2 ok3 ok4 : Bool) (c : Nat) :
    (if bit csz2 c then t2ValNy m0 m1 m2 badE u0 u1 u2 u3 u4 ok0 ok1 ok2 ok3 ok4 c else 0) =
    t2MinNy m0 m1 m2 csz2 badE u0 u1 u2 u3 u4 ok0 ok1 ok2 ok3 ok4 c := by
  unfold t2MinNy t2ValNy; cases bit csz2 c <;> rfl

private lemma mem_buildROptsGo_acc {td tdL qd eW ba mf0 fA p u bm nY5 k lo : Nat} {o : ROpt} {acc : List ROpt}
    (ho : o ∈ acc) : o ∈ buildROptsGo td tdL qd eW ba mf0 fA p u bm nY5 k lo acc := by
  induction k generalizing lo acc with
  | zero => exact ho
  | succ k ih =>
    unfold buildROptsGo; dsimp only
    split_ifs
    · exact ih (List.mem_cons_of_mem _ ho)
    · exact ih ho

private lemma mem_buildROptsGo {td tdL qd eW ba mf0 fA p u bm nY5 k lo rr : Nat} {acc : List ROpt}
    (hlo : lo ≤ rr) (hhi : rr < lo + k)
    (h1 : rr + ba + p ≤ capW td tdL qd) (h2 : (rr - eW) + p ≤ 6)
    (h3 : max (ba + p + fA) (2 * (pop3 u + mf0) + rr + 2 * tdL + qd - 11) ≤ capW td tdL qd - rr)
    (h4 : pop3 u + mf0 ≤ min 7 (min (4 + pop3 u) ((11 - rr - 2 * tdL - qd + (capW td tdL qd - rr)) / 2)))
    (h5 : rr + 2 * tdL + qd + pop3 u + td + p ≤ 11) :
    mkROpt td tdL qd eW ba mf0 fA p u bm nY5 rr ∈ buildROptsGo td tdL qd eW ba mf0 fA p u bm nY5 k lo acc := by
  induction k generalizing lo acc with
  | zero => omega
  | succ k ih =>
    unfold buildROptsGo; dsimp only
    by_cases heq : rr = lo
    · subst heq
      have hcond : (Nat.ble (rr + ba + p) (capW td tdL qd) && Nat.ble (rr - eW + p) 6 &&
          Nat.ble (maxN (ba + p + fA) (2 * (pop3 u + mf0) + rr + 2 * tdL + qd - 11)) (capW td tdL qd - rr) &&
          Nat.ble (pop3 u + mf0) (minN 7 (minN (4 + pop3 u) ((11 - rr - 2 * tdL - qd + (capW td tdL qd - rr)) / 2))) &&
          Nat.ble (rr + 2 * tdL + qd + pop3 u + td + p) 11) = true := by
        simp only [Bool.and_eq_true, Nat.ble_eq, maxN_eq, minN_eq]
        exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
      rw [if_pos hcond]
      exact mem_buildROptsGo_acc (List.mem_cons_self ..)
    · exact ih (by omega) (by omega)

private lemma mem_buildROpts {td tdL qd eW ba mf0 fA p u bm nY5 rLo rHi rr : Nat}
    (hlo : rLo ≤ rr) (hhi : rr ≤ rHi)
    (h1 : rr + ba + p ≤ capW td tdL qd) (h2 : (rr - eW) + p ≤ 6)
    (h3 : max (ba + p + fA) (2 * (pop3 u + mf0) + rr + 2 * tdL + qd - 11) ≤ capW td tdL qd - rr)
    (h4 : pop3 u + mf0 ≤ min 7 (min (4 + pop3 u) ((11 - rr - 2 * tdL - qd + (capW td tdL qd - rr)) / 2)))
    (h5 : rr + 2 * tdL + qd + pop3 u + td + p ≤ 11) :
    mkROpt td tdL qd eW ba mf0 fA p u bm nY5 rr ∈ buildROpts td tdL qd eW ba mf0 fA p u bm nY5 rLo rHi := by
  unfold buildROpts
  rw [if_pos (Nat.ble_eq.mpr (le_trans hlo hhi))]
  exact mem_buildROptsGo hlo (by omega) h1 h2 h3 h4 h5

private lemma minROptGo_le {xs : List ROpt} {o : ROpt} (ho : o ∈ xs) (s : RMin) :
    (RMin.g1 (minROptGo xs s)) ≤ (ROpt.g1 o) ∧ (RMin.g2 (minROptGo xs s)) ≤ (ROpt.g2 o) ∧ (RMin.g4 (minROptGo xs s)) ≤ (ROpt.g4 o) := by
  have hmono : ∀ (l : List ROpt) (s0 : RMin),
      (RMin.g1 (minROptGo l s0)) ≤ (RMin.g1 s0) ∧ (RMin.g2 (minROptGo l s0)) ≤ (RMin.g2 s0) ∧ (RMin.g4 (minROptGo l s0)) ≤ (RMin.g4 s0) := by
    intro l; induction l with
    | nil => intro s0; exact ⟨le_rfl, le_rfl, le_rfl⟩
    | cons x xs ih =>
      intro s0; unfold minROptGo
      have h := ih (RMin.mk (minN (RMin.g1 s0) (ROpt.g1 x)) (minN (RMin.g2 s0) (ROpt.g2 x)) (minN (RMin.g4 s0) (ROpt.g4 x)))
      exact ⟨le_trans h.1 (by dsimp only; rw [minN_eq]; exact Nat.min_le_left _ _),
             le_trans h.2.1 (by dsimp only; rw [minN_eq]; exact Nat.min_le_left _ _),
             le_trans h.2.2 (by dsimp only; rw [minN_eq]; exact Nat.min_le_left _ _)⟩
  induction xs generalizing s with
  | nil => cases ho
  | cons x xs ih =>
    unfold minROptGo
    rcases List.mem_cons.mp ho with rfl | hmem
    · have h := hmono xs (RMin.mk (minN (RMin.g1 s) (ROpt.g1 o)) (minN (RMin.g2 s) (ROpt.g2 o)) (minN (RMin.g4 s) (ROpt.g4 o)))
      exact ⟨le_trans h.1 (by dsimp only; rw [minN_eq]; exact Nat.min_le_right _ _),
             le_trans h.2.1 (by dsimp only; rw [minN_eq]; exact Nat.min_le_right _ _),
             le_trans h.2.2 (by dsimp only; rw [minN_eq]; exact Nat.min_le_right _ _)⟩
    · exact ih hmem _

private lemma minROpt_le {xs : List ROpt} {o : ROpt} (ho : o ∈ xs) :
    (RMin.g1 (minROpt xs)) ≤ (ROpt.g1 o) ∧ (RMin.g2 (minROpt xs)) ≤ (ROpt.g2 o) ∧ (RMin.g4 (minROpt xs)) ≤ (ROpt.g4 o) :=
  minROptGo_le ho _

private lemma mkROpt_parts (td tdL qd eW ba mf0 fA p u bm nY5 rr : Nat) (hp4 : p ≤ 4) (hn3 : nY5 ≤ 3) :
    let o := mkROpt td tdL qd eW ba mf0 fA p u bm nY5 rr
    (ROpt.rr o) = rr ∧ (ROpt.nw o) = rr - eW ∧
    (ROpt.na o) = max (ba + p + fA) (2 * (pop3 u + mf0) + rr + 2 * tdL + qd - 11) ∧
    (ROpt.uh o) = min 7 (min (4 + pop3 u) ((11 - rr - 2 * tdL - qd + (capW td tdL qd - rr)) / 2)) ∧
    (ROpt.ov o) = (if rr == 5 then p else 0) ∧
    (ROpt.ry o) = (if canY5U bm u then min nY5 (rr - eW) else 0) ∧
    (ROpt.pd o) = rr + (ROpt.na o) + (ROpt.nw o) + p ∧
    (ROpt.ru o) = rr + pop3 u + mf0 + (ROpt.nw o) ∧
    (ROpt.mt o) = min (4 - p) ((11 - rr - 2 * tdL - qd - pop3 u - td - p) / 2) ∧
    2 * (ROpt.ry o) ≤ 6 + (ROpt.ru o) ∧ (ROpt.g1 o) = (6 + (ROpt.ru o)) - 2 * (ROpt.ry o) ∧
    2 * (ROpt.ry o) ≤ 6 + (ROpt.pd o) ∧ (ROpt.g2 o) = (6 + (ROpt.pd o)) - 2 * (ROpt.ry o) ∧
    5 * p + 6 * (ROpt.ry o) ≤ 40 + (ROpt.pd o) ∧ (ROpt.g4 o) = (40 + (ROpt.pd o)) - (5 * p + 6 * (ROpt.ry o)) := by
  dsimp only [mkROpt]
  have hry_eq : (if canY5U bm u = true then minN nY5 (rr - eW) else 0) =
      (if canY5U bm u then min nY5 (rr - eW) else 0) := by rw [minN_eq]
  have hry3 : (if canY5U bm u = true then minN nY5 (rr - eW) else 0) ≤ 3 := by
    rw [hry_eq]; split_ifs <;> omega
  refine ⟨rfl, rfl, maxN_eq _ _, by rw [minN_eq, minN_eq], rfl, hry_eq, rfl, rfl, minN_eq _ _,
    by omega, rfl, by omega, rfl, by omega, by omega⟩

private lemma a0ny_exr_arith (hTp : Tbl4POk) {nY5 eAY P pdE ruE ry5E ndE c2B c2Ex covB0 covE bmF mRE : Nat}
    (he1 : 1 ≤ eAY) (he3 : eAY ≤ 3) (hP : P ≤ 15)
    (hnd : ndE = 4 * nY5 - ry5E) (hcov : covB0 ≤ covE)
    (hsp : 15 + pdE + 2 * ndE + (max (P + 2 * eAY) (bmF * nY5 + 2 * ((ndE + 2) / 3) + ndE) - P) ≤ 72)
    (hru : 39 + covE + ruE + 2 * ndE ≤ 100)
    (hmR4 : 4 ≤ mRE) (hmR12 : mRE ≤ 12)
    (hmR_sp : mRE + 3 ≤ (120 - (15 + pdE + 2 * ndE + (max (P + 2 * eAY) (bmF * nY5 + 2 * ((ndE + 2) / 3) + ndE) - P))) / 6)
    (htbl : c2B + c2Ex + ndE + eAY + tbl4Ny P eAY mRE ≤ 15)
    (hry_ru : 2 * ry5E ≤ 30 + ruE) (hry_pd : 2 * ry5E ≤ 30 + pdE) (hry_g4 : 5 * P + 6 * ry5E ≤ 200 + pdE) :
    30 + ruE - 2 * ry5E ≤ 91 - covB0 - 8 * nY5 ∧
    30 + pdE - 2 * ry5E ≤ 87 - 8 * nY5 - 2 * eAY ∧
    200 + pdE - 5 * P - 6 * ry5E ≤ 227 + 4 * eAY - 4 * (c2B + c2Ex) - 24 * nY5 := by
  have hpl := tbl4Ny_planes hTp he1 he3 hP hmR4 hmR12 (by clear * - htbl; omega)
  have hmax1 : 2 * eAY ≤ max (P + 2 * eAY) (bmF * nY5 + 2 * ((ndE + 2) / 3) + ndE) - P := by
    have := Nat.le_max_left (P + 2 * eAY) (bmF * nY5 + 2 * ((ndE + 2) / 3) + ndE)
    clear * - this; omega
  generalize max (P + 2 * eAY) (bmF * nY5 + 2 * ((ndE + 2) / 3) + ndE) - P = sac at hsp hmR_sp hmax1
  have hsp_6mR : 15 + pdE + 2 * ndE + sac + 6 * mRE ≤ 102 := by clear * - hmR_sp; omega
  have hnd_ge : 4 * nY5 ≤ ry5E + ndE := by clear * - hnd; omega
  refine ⟨by clear * - hru hcov hnd_ge hry_ru; omega,
          by clear * - hsp hmax1 hnd_ge hry_pd; omega,
          by clear * - hsp_6mR hmax1 hpl htbl hnd_ge hry_g4; omega⟩

private lemma mR_sub_le_sp {d k a : Nat} (h4 : 4 ≤ min (min 12 d - 3 - k) a) :
    min (min 12 d - 3 - k) a + 3 ≤ d := by
  have h1 : min (min 12 d - 3 - k) a ≤ min 12 d - 3 - k := Nat.min_le_left _ _
  have h2 : min 12 d ≤ d := Nat.min_le_right _ _
  omega

private lemma sp_mono_nd {pdA ex P eAY bmF nY5 nd1 nd2 : Nat} (hnd : nd1 ≤ nd2) :
    15 + pdA + 2 * ex + 2 * nd1 + (max (P + 2 * eAY) (bmF * nY5 + 2 * ((nd1 + 2) / 3) + nd1) - P) ≤
    15 + pdA + 2 * ex + 2 * nd2 + (max (P + 2 * eAY) (bmF * nY5 + 2 * ((nd2 + 2) / 3) + nd2) - P) := by
  have hdiv : (nd1 + 2) / 3 ≤ (nd2 + 2) / 3 := Nat.div_le_div_right (by omega)
  have hmul : bmF * nY5 + 2 * ((nd1 + 2) / 3) + nd1 ≤ bmF * nY5 + 2 * ((nd2 + 2) / 3) + nd2 := by omega
  have hmax : max (P + 2 * eAY) (bmF * nY5 + 2 * ((nd1 + 2) / 3) + nd1) ≤
      max (P + 2 * eAY) (bmF * nY5 + 2 * ((nd2 + 2) / 3) + nd2) := max_le_max_left _ hmul
  omega

private lemma mR_mono_full {sp1 sp2 k P eAY mt1 mt2 : Nat} (hsp : sp1 ≤ sp2) (hmt : mt1 ≤ mt2) :
    min (min 12 ((120 - sp2) / 6) - 3 - k) (min ((24 - P - 2 * eAY + mt1) / 3) 12) ≤
    min (min 12 ((120 - sp1) / 6) - 3) (min ((24 - P - 2 * eAY + mt2) / 3) 12) := by
  have h1 : (120 - sp2) / 6 ≤ (120 - sp1) / 6 := Nat.div_le_div_right (by omega)
  have h2 : (24 - P - 2 * eAY + mt1) / 3 ≤ (24 - P - 2 * eAY + mt2) / 3 := Nat.div_le_div_right (by omega)
  omega

private lemma le5_trans {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 L : Nat}
    (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4)
    (hL : b0 + b1 + b2 + b3 + b4 ≤ L) : a0 + (a1 + (a2 + (a3 + a4))) ≤ L := by omega

private lemma le4_trans {b0 a1 a2 a3 a4 b1 b2 b3 b4 L : Nat}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4)
    (hL : b0 + b1 + b2 + b3 + b4 ≤ L) : b0 + (a1 + (a2 + (a3 + a4))) ≤ L := by omega

private lemma le3_trans {b0 b1 a2 a3 a4 b2 b3 b4 L : Nat}
    (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4)
    (hL : b0 + b1 + b2 + b3 + b4 ≤ L) : b0 + b1 + (a2 + (a3 + a4)) ≤ L := by omega

private lemma le2_trans {b0 b1 b2 a3 a4 b3 b4 L : Nat}
    (h3 : a3 ≤ b3) (h4 : a4 ≤ b4)
    (hL : b0 + b1 + b2 + b3 + b4 ≤ L) : b0 + b1 + b2 + (a3 + a4) ≤ L := by omega

private lemma le1_trans {b0 b1 b2 b3 a4 b4 L : Nat}
    (h4 : a4 ≤ b4) (hL : b0 + b1 + b2 + b3 + b4 ≤ L) : b0 + b1 + b2 + b3 + a4 ≤ L := by omega

set_option maxHeartbeats 1200000 in
private lemma checkExactR_imp_V5 (hTp : Tbl4POk) {m0 m1 m2 ew bm p0 p1 p2 p3 p4 r0 r1 r2 r3 r4
    csz2 u0 u1 u2 u3 u4 nY5 eAY t2Sum c2Ex exMax0 exMax1 exMax2 exMax3 exMax4 : Nat}
    (hp0 : p0 ≤ 4) (hp1 : p1 ≤ 4) (hp2 : p2 ≤ 4) (hp3 : p3 ≤ 4) (hp4 : p4 ≤ 4)
    (hP15 : p0 + p1 + p2 + p3 + p4 ≤ 15) (hn3 : nY5 ≤ 3) (he1 : 1 ≤ eAY) (he3 : eAY ≤ 3)
    (hEX : checkExactR m0 m1 m2 ew bm p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 csz2 u0 u1 u2 u3 u4
      nY5 eAY t2Sum c2Ex exMax0 exMax1 exMax2 exMax3 exMax4 = true) :
    checkExactRV5 m0 m1 m2 ew bm p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 csz2 u0 u1 u2 u3 u4
      nY5 eAY t2Sum c2Ex exMax0 exMax1 exMax2 exMax3 exMax4 = true := by
  unfold checkExactR at hEX
  obtain ⟨rr0, hrr0_lo, hrr0_hi, hEX⟩ := anyRange_exists hEX
  obtain ⟨h0a, hEX⟩ := if_false_eq_true_elim hEX
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at h0a
  obtain ⟨h0b, hEX⟩ := if_false_eq_true_elim hEX
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at h0b
  obtain ⟨rr1, hrr1_lo, hrr1_hi, hEX⟩ := anyRange_exists hEX
  obtain ⟨h1a, hEX⟩ := if_false_eq_true_elim hEX
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at h1a
  obtain ⟨h1b, hEX⟩ := if_false_eq_true_elim hEX
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at h1b
  obtain ⟨he01_f, hEX⟩ := if_false_eq_true_elim hEX
  obtain ⟨rr2, hrr2_lo, hrr2_hi, hEX⟩ := anyRange_exists hEX
  obtain ⟨h2a, hEX⟩ := if_false_eq_true_elim hEX
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at h2a
  obtain ⟨h2b, hEX⟩ := if_false_eq_true_elim hEX
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at h2b
  obtain ⟨he2_f, hEX⟩ := if_false_eq_true_elim hEX
  obtain ⟨rr3, hrr3_lo, hrr3_hi, hEX⟩ := anyRange_exists hEX
  obtain ⟨h3a, hEX⟩ := if_false_eq_true_elim hEX
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at h3a
  obtain ⟨h3b, hEX⟩ := if_false_eq_true_elim hEX
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at h3b
  obtain ⟨he3_f, hEX⟩ := if_false_eq_true_elim hEX
  obtain ⟨rr4, hrr4_lo, hrr4_hi, hEX⟩ := anyRange_exists hEX
  obtain ⟨h4a, hEX⟩ := if_false_eq_true_elim hEX
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at h4a
  obtain ⟨h4b, hEX⟩ := if_false_eq_true_elim hEX
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at h4b
  obtain ⟨he4_f, hEX⟩ := if_false_eq_true_elim hEX
  obtain ⟨hnd_f, hEX⟩ := if_prop_false_eq_true_elim hEX
  rw [not_lt] at hnd_f
  obtain ⟨hcov_f, hEX⟩ := if_prop_false_eq_true_elim hEX
  rw [not_lt] at hcov_f
  obtain ⟨hspru_f, hEX⟩ := if_false_eq_true_elim hEX
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at hspru_f
  obtain ⟨hery_f, hEX⟩ := if_prop_false_eq_true_elim hEX
  rw [not_lt] at hery_f
  obtain ⟨hmR_f, hEX⟩ := if_prop_false_eq_true_elim hEX
  rw [not_lt] at hmR_f
  obtain ⟨huC2_f, hEX⟩ := if_prop_false_eq_true_elim hEX
  rw [not_lt] at huC2_f
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hEX
  have hrHi_eq : ∀ (p u r e exM : Nat),
      (if Nat.blt 0 p || !canY5U bm u then r else minN (r + nY5) (e + exM)) =
      (if 0 < p || !canY5U bm u then r else min (r + nY5) (e + exM)) := fun p u r e exM => by
    rw [blt_eq_decide, minN_eq]
  have hmem0 : mkROpt (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) (degW ew 0) 1 (maxN (mf0W bm 0) p0) (pop3 (diff3 (diff3 u0 (buW m0 m1 m2 0)) csz2)) p0 u0 bm nY5 rr0 ∈
      buildROpts (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) (degW ew 0) 1 (maxN (mf0W bm 0) p0) (pop3 (diff3 (diff3 u0 (buW m0 m1 m2 0)) csz2)) p0 u0 bm nY5 r0
        (if Nat.blt 0 p0 || !canY5U bm u0 then r0 else minN (r0 + nY5) (degW ew 0 + exMax0)) := by
    rw [maxN_eq, hrHi_eq]; exact mem_buildROpts hrr0_lo hrr0_hi h0a.1 h0a.2 h0b.1.1 h0b.1.2 h0b.2
  have hmem1 : mkROpt (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) (degW ew 1) 1 (maxN (mf0W bm 1) p1) (pop3 (diff3 (diff3 u1 (buW m0 m1 m2 1)) csz2)) p1 u1 bm nY5 rr1 ∈
      buildROpts (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) (degW ew 1) 1 (maxN (mf0W bm 1) p1) (pop3 (diff3 (diff3 u1 (buW m0 m1 m2 1)) csz2)) p1 u1 bm nY5 r1
        (if Nat.blt 0 p1 || !canY5U bm u1 then r1 else minN (r1 + nY5) (degW ew 1 + exMax1)) := by
    rw [maxN_eq, hrHi_eq]; exact mem_buildROpts hrr1_lo hrr1_hi h1a.1 h1a.2 h1b.1.1 h1b.1.2 h1b.2
  have hmem2 : mkROpt (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) (degW ew 2) 1 (maxN (mf0W bm 2) p2) (pop3 (diff3 (diff3 u2 (buW m0 m1 m2 2)) csz2)) p2 u2 bm nY5 rr2 ∈
      buildROpts (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) (degW ew 2) 1 (maxN (mf0W bm 2) p2) (pop3 (diff3 (diff3 u2 (buW m0 m1 m2 2)) csz2)) p2 u2 bm nY5 r2
        (if Nat.blt 0 p2 || !canY5U bm u2 then r2 else minN (r2 + nY5) (degW ew 2 + exMax2)) := by
    rw [maxN_eq, hrHi_eq]; exact mem_buildROpts hrr2_lo hrr2_hi h2a.1 h2a.2 h2b.1.1 h2b.1.2 h2b.2
  have hmem3 : mkROpt (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) (degW ew 3) 0 p3 (pop3 (diff3 (diff3 u3 (buW m0 m1 m2 3)) csz2)) p3 u3 bm nY5 rr3 ∈
      buildROpts (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) (degW ew 3) 0 p3 (pop3 (diff3 (diff3 u3 (buW m0 m1 m2 3)) csz2)) p3 u3 bm nY5 r3
        (if Nat.blt 0 p3 || !canY5U bm u3 then r3 else minN (r3 + nY5) (degW ew 3 + exMax3)) := by
    rw [hrHi_eq]; exact mem_buildROpts hrr3_lo hrr3_hi (by simpa using h3a.1) h3a.2 (by simpa using h3b.1.1) h3b.1.2 (by simpa using h3b.2)
  have hmem4 : mkROpt (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) (degW ew 4) 0 p4 (pop3 (diff3 (diff3 u4 (buW m0 m1 m2 4)) csz2)) p4 u4 bm nY5 rr4 ∈
      buildROpts (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) (degW ew 4) 0 p4 (pop3 (diff3 (diff3 u4 (buW m0 m1 m2 4)) csz2)) p4 u4 bm nY5 r4
        (if Nat.blt 0 p4 || !canY5U bm u4 then r4 else minN (r4 + nY5) (degW ew 4 + exMax4)) := by
    rw [hrHi_eq]; exact mem_buildROpts hrr4_lo hrr4_hi (by simpa using h4a.1) h4a.2 (by simpa using h4b.1.1) h4b.1.2 (by simpa using h4b.2)
  have q0 := mkROpt_parts (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) (degW ew 0) 1 (maxN (mf0W bm 0) p0) (pop3 (diff3 (diff3 u0 (buW m0 m1 m2 0)) csz2)) p0 u0 bm nY5 rr0 hp0 hn3
  have q1 := mkROpt_parts (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) (degW ew 1) 1 (maxN (mf0W bm 1) p1) (pop3 (diff3 (diff3 u1 (buW m0 m1 m2 1)) csz2)) p1 u1 bm nY5 rr1 hp1 hn3
  have q2 := mkROpt_parts (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) (degW ew 2) 1 (maxN (mf0W bm 2) p2) (pop3 (diff3 (diff3 u2 (buW m0 m1 m2 2)) csz2)) p2 u2 bm nY5 rr2 hp2 hn3
  have q3 := mkROpt_parts (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) (degW ew 3) 0 p3 (pop3 (diff3 (diff3 u3 (buW m0 m1 m2 3)) csz2)) p3 u3 bm nY5 rr3 hp3 hn3
  have q4 := mkROpt_parts (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) (degW ew 4) 0 p4 (pop3 (diff3 (diff3 u4 (buW m0 m1 m2 4)) csz2)) p4 u4 bm nY5 rr4 hp4 hn3
  generalize mkROpt (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) (degW ew 0) 1 (maxN (mf0W bm 0) p0) (pop3 (diff3 (diff3 u0 (buW m0 m1 m2 0)) csz2)) p0 u0 bm nY5 rr0 = o0 at hmem0 q0
  generalize mkROpt (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) (degW ew 1) 1 (maxN (mf0W bm 1) p1) (pop3 (diff3 (diff3 u1 (buW m0 m1 m2 1)) csz2)) p1 u1 bm nY5 rr1 = o1 at hmem1 q1
  generalize mkROpt (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) (degW ew 2) 1 (maxN (mf0W bm 2) p2) (pop3 (diff3 (diff3 u2 (buW m0 m1 m2 2)) csz2)) p2 u2 bm nY5 rr2 = o2 at hmem2 q2
  generalize mkROpt (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) (degW ew 3) 0 p3 (pop3 (diff3 (diff3 u3 (buW m0 m1 m2 3)) csz2)) p3 u3 bm nY5 rr3 = o3 at hmem3 q3
  generalize mkROpt (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) (degW ew 4) 0 p4 (pop3 (diff3 (diff3 u4 (buW m0 m1 m2 4)) csz2)) p4 u4 bm nY5 rr4 = o4 at hmem4 q4
  have hg1_eq : (ROpt.g1 o0) + (ROpt.g1 o1) + (ROpt.g1 o2) + (ROpt.g1 o3) + (ROpt.g1 o4) = 30 + ((ROpt.ru o0) + (ROpt.ru o1) + (ROpt.ru o2) + (ROpt.ru o3) + (ROpt.ru o4)) - 2 * ((ROpt.ry o0) + (ROpt.ry o1) + (ROpt.ry o2) + (ROpt.ry o3) + (ROpt.ry o4)) := by
    rw [q0.2.2.2.2.2.2.2.2.2.2.1, q1.2.2.2.2.2.2.2.2.2.2.1, q2.2.2.2.2.2.2.2.2.2.2.1, q3.2.2.2.2.2.2.2.2.2.2.1, q4.2.2.2.2.2.2.2.2.2.2.1,
        sum5_sub q0.2.2.2.2.2.2.2.2.2.1 q1.2.2.2.2.2.2.2.2.2.1 q2.2.2.2.2.2.2.2.2.2.1 q3.2.2.2.2.2.2.2.2.2.1 q4.2.2.2.2.2.2.2.2.2.1]; clear * -; omega
  have hg2_eq : (ROpt.g2 o0) + (ROpt.g2 o1) + (ROpt.g2 o2) + (ROpt.g2 o3) + (ROpt.g2 o4) = 30 + ((ROpt.pd o0) + (ROpt.pd o1) + (ROpt.pd o2) + (ROpt.pd o3) + (ROpt.pd o4)) - 2 * ((ROpt.ry o0) + (ROpt.ry o1) + (ROpt.ry o2) + (ROpt.ry o3) + (ROpt.ry o4)) := by
    rw [q0.2.2.2.2.2.2.2.2.2.2.2.2.1, q1.2.2.2.2.2.2.2.2.2.2.2.2.1, q2.2.2.2.2.2.2.2.2.2.2.2.2.1, q3.2.2.2.2.2.2.2.2.2.2.2.2.1, q4.2.2.2.2.2.2.2.2.2.2.2.2.1,
        sum5_sub q0.2.2.2.2.2.2.2.2.2.2.2.1 q1.2.2.2.2.2.2.2.2.2.2.2.1 q2.2.2.2.2.2.2.2.2.2.2.2.1 q3.2.2.2.2.2.2.2.2.2.2.2.1 q4.2.2.2.2.2.2.2.2.2.2.2.1]; clear * -; omega
  have hg4_eq : (ROpt.g4 o0) + (ROpt.g4 o1) + (ROpt.g4 o2) + (ROpt.g4 o3) + (ROpt.g4 o4) = 200 + ((ROpt.pd o0) + (ROpt.pd o1) + (ROpt.pd o2) + (ROpt.pd o3) + (ROpt.pd o4)) - 5 * (p0 + p1 + p2 + p3 + p4) - 6 * ((ROpt.ry o0) + (ROpt.ry o1) + (ROpt.ry o2) + (ROpt.ry o3) + (ROpt.ry o4)) := by
    rw [q0.2.2.2.2.2.2.2.2.2.2.2.2.2.2, q1.2.2.2.2.2.2.2.2.2.2.2.2.2.2, q2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, q3.2.2.2.2.2.2.2.2.2.2.2.2.2.2, q4.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
        sum5_sub q0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q3.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q4.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; clear * -; omega
  have hry_eq : (ROpt.ry o0) + (ROpt.ry o1) + (ROpt.ry o2) + (ROpt.ry o3) + (ROpt.ry o4) =
      (if canY5U bm u0 then min nY5 (rr0 - degW ew 0) else 0) +
      (if canY5U bm u1 then min nY5 (rr1 - degW ew 1) else 0) +
      (if canY5U bm u2 then min nY5 (rr2 - degW ew 2) else 0) +
      (if canY5U bm u3 then min nY5 (rr3 - degW ew 3) else 0) +
      (if canY5U bm u4 then min nY5 (rr4 - degW ew 4) else 0) := by
    rw [q0.2.2.2.2.2.1, q1.2.2.2.2.2.1, q2.2.2.2.2.2.1, q3.2.2.2.2.2.1, q4.2.2.2.2.2.1]
  have hpd_eq : 15 + ((ROpt.pd o0) + (ROpt.pd o1) + (ROpt.pd o2) + (ROpt.pd o3) + (ROpt.pd o4)) =
      15 + (rr0 + max (1 + p0 + pop3 (diff3 (diff3 u0 (buW m0 m1 m2 0)) csz2)) (2 * (pop3 u0 + max (mf0W bm 0) p0) + rr0 + qdW m0 m1 m2 0 - 11) + (rr0 - degW ew 0) + p0) +
      (rr1 + max (1 + p1 + pop3 (diff3 (diff3 u1 (buW m0 m1 m2 1)) csz2)) (2 * (pop3 u1 + max (mf0W bm 1) p1) + rr1 + qdW m0 m1 m2 1 - 11) + (rr1 - degW ew 1) + p1) +
      (rr2 + max (1 + p2 + pop3 (diff3 (diff3 u2 (buW m0 m1 m2 2)) csz2)) (2 * (pop3 u2 + max (mf0W bm 2) p2) + rr2 + qdW m0 m1 m2 2 - 11) + (rr2 - degW ew 2) + p2) +
      (rr3 + max (p3 + pop3 (diff3 (diff3 u3 (buW m0 m1 m2 3)) csz2)) (2 * (pop3 u3 + p3) + rr3 + 2 + qdW m0 m1 m2 3 - 11) + (rr3 - degW ew 3) + p3) +
      (rr4 + max (p4 + pop3 (diff3 (diff3 u4 (buW m0 m1 m2 4)) csz2)) (2 * (pop3 u4 + p4) + rr4 + 2 + qdW m0 m1 m2 4 - 11) + (rr4 - degW ew 4) + p4) := by
    rw [q0.2.2.2.2.2.2.1, q1.2.2.2.2.2.2.1, q2.2.2.2.2.2.2.1, q3.2.2.2.2.2.2.1, q4.2.2.2.2.2.2.1,
        q0.2.2.1, q1.2.2.1, q2.2.2.1, q3.2.2.1, q4.2.2.1, q0.2.1, q1.2.1, q2.2.1, q3.2.1, q4.2.1]
    simp only [maxN_eq, Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.add_assoc]
  have hcov_eq : covBaseNy m0 m1 m2 bm ((ROpt.nw o0) + (ROpt.ov o0)) ((ROpt.nw o1) + (ROpt.ov o1)) ((ROpt.nw o2) + (ROpt.ov o2)) ((ROpt.nw o3) + (ROpt.ov o3)) ((ROpt.nw o4) + (ROpt.ov o4)) u0 u1 u2 u3 u4 =
      covBaseNy m0 m1 m2 bm ((rr0 - degW ew 0) + (if rr0 == 5 then p0 else 0))
        ((rr1 - degW ew 1) + (if rr1 == 5 then p1 else 0))
        ((rr2 - degW ew 2) + (if rr2 == 5 then p2 else 0))
        ((rr3 - degW ew 3) + (if rr3 == 5 then p3 else 0))
        ((rr4 - degW ew 4) + (if rr4 == 5 then p4 else 0)) u0 u1 u2 u3 u4 := by
    rw [q0.2.1, q1.2.1, q2.2.1, q3.2.1, q4.2.1, q0.2.2.2.2.1, q1.2.2.2.2.1, q2.2.2.2.2.1, q3.2.2.2.2.1, q4.2.2.2.2.1]
  have hru_eq : 39 + covBaseNy m0 m1 m2 bm ((ROpt.nw o0) + (ROpt.ov o0)) ((ROpt.nw o1) + (ROpt.ov o1)) ((ROpt.nw o2) + (ROpt.ov o2)) ((ROpt.nw o3) + (ROpt.ov o3)) ((ROpt.nw o4) + (ROpt.ov o4)) u0 u1 u2 u3 u4 +
      ((ROpt.ru o0) + (ROpt.ru o1) + (ROpt.ru o2) + (ROpt.ru o3) + (ROpt.ru o4)) =
      39 + covBaseNy m0 m1 m2 bm ((rr0 - degW ew 0) + (if rr0 == 5 then p0 else 0))
        ((rr1 - degW ew 1) + (if rr1 == 5 then p1 else 0))
        ((rr2 - degW ew 2) + (if rr2 == 5 then p2 else 0))
        ((rr3 - degW ew 3) + (if rr3 == 5 then p3 else 0))
        ((rr4 - degW ew 4) + (if rr4 == 5 then p4 else 0)) u0 u1 u2 u3 u4 +
      (rr0 + pop3 u0 + max (mf0W bm 0) p0 + (rr0 - degW ew 0)) +
      (rr1 + pop3 u1 + max (mf0W bm 1) p1 + (rr1 - degW ew 1)) +
      (rr2 + pop3 u2 + max (mf0W bm 2) p2 + (rr2 - degW ew 2)) +
      (rr3 + pop3 u3 + p3 + (rr3 - degW ew 3)) +
      (rr4 + pop3 u4 + p4 + (rr4 - degW ew 4)) := by
    rw [hcov_eq, q0.2.2.2.2.2.2.2.1, q1.2.2.2.2.2.2.2.1, q2.2.2.2.2.2.2.2.1, q3.2.2.2.2.2.2.2.1, q4.2.2.2.2.2.2.2.1,
        q0.2.1, q1.2.1, q2.2.1, q3.2.1, q4.2.1, maxN_eq, maxN_eq, maxN_eq]
    simp only [Nat.add_assoc]
  have hsp_le_o : 15 + ((ROpt.pd o0) + (ROpt.pd o1) + (ROpt.pd o2) + (ROpt.pd o3) + (ROpt.pd o4)) + 2 * (4 * nY5 - ((ROpt.ry o0) + (ROpt.ry o1) + (ROpt.ry o2) + (ROpt.ry o3) + (ROpt.ry o4))) +
      (max (p0 + p1 + p2 + p3 + p4 + 2 * eAY) ((if bm == 0 then 2 else 4) * nY5 + 2 * ((4 * nY5 - ((ROpt.ry o0) + (ROpt.ry o1) + (ROpt.ry o2) + (ROpt.ry o3) + (ROpt.ry o4)) + 2) / 3) + (4 * nY5 - ((ROpt.ry o0) + (ROpt.ry o1) + (ROpt.ry o2) + (ROpt.ry o3) + (ROpt.ry o4)))) - (p0 + p1 + p2 + p3 + p4)) ≤ 72 := by
    rw [hpd_eq, hry_eq]; exact hspru_f.1
  have hru_le_o : 39 + covBaseNy m0 m1 m2 bm ((ROpt.nw o0) + (ROpt.ov o0)) ((ROpt.nw o1) + (ROpt.ov o1)) ((ROpt.nw o2) + (ROpt.ov o2)) ((ROpt.nw o3) + (ROpt.ov o3)) ((ROpt.nw o4) + (ROpt.ov o4)) u0 u1 u2 u3 u4 +
      ((ROpt.ru o0) + (ROpt.ru o1) + (ROpt.ru o2) + (ROpt.ru o3) + (ROpt.ru o4)) + 2 * (4 * nY5 - ((ROpt.ry o0) + (ROpt.ry o1) + (ROpt.ry o2) + (ROpt.ry o3) + (ROpt.ry o4))) ≤ 100 := by
    rw [hru_eq, hry_eq]; exact hspru_f.2
  have hmt_eq : (ROpt.mt o0) + (ROpt.mt o1) + (ROpt.mt o2) + (ROpt.mt o3) + (ROpt.mt o4) =
      min (4 - p0) ((11 - rr0 - qdW m0 m1 m2 0 - pop3 u0 - tdW m0 m1 m2 0 - p0) / 2) +
      min (4 - p1) ((11 - rr1 - qdW m0 m1 m2 1 - pop3 u1 - tdW m0 m1 m2 1 - p1) / 2) +
      min (4 - p2) ((11 - rr2 - qdW m0 m1 m2 2 - pop3 u2 - tdW m0 m1 m2 2 - p2) / 2) +
      min (4 - p3) ((11 - rr3 - 2 - qdW m0 m1 m2 3 - pop3 u3 - tdW m0 m1 m2 3 - p3) / 2) +
      min (4 - p4) ((11 - rr4 - 2 - qdW m0 m1 m2 4 - pop3 u4 - tdW m0 m1 m2 4 - p4) / 2) := by
    rw [q0.2.2.2.2.2.2.2.2.1, q1.2.2.2.2.2.2.2.2.1, q2.2.2.2.2.2.2.2.2.1, q3.2.2.2.2.2.2.2.2.1, q4.2.2.2.2.2.2.2.2.1]
    simp only [Nat.mul_zero, Nat.sub_zero, Nat.mul_one]
  have hmR_o : 4 ≤ min (min 12 ((120 - (15 + ((ROpt.pd o0) + (ROpt.pd o1) + (ROpt.pd o2) + (ROpt.pd o3) + (ROpt.pd o4)) + 2 * (4 * nY5 - ((ROpt.ry o0) + (ROpt.ry o1) + (ROpt.ry o2) + (ROpt.ry o3) + (ROpt.ry o4))) +
      (max (p0 + p1 + p2 + p3 + p4 + 2 * eAY) ((if bm == 0 then 2 else 4) * nY5 + 2 * ((4 * nY5 - ((ROpt.ry o0) + (ROpt.ry o1) + (ROpt.ry o2) + (ROpt.ry o3) + (ROpt.ry o4)) + 2) / 3) + (4 * nY5 - ((ROpt.ry o0) + (ROpt.ry o1) + (ROpt.ry o2) + (ROpt.ry o3) + (ROpt.ry o4)))) - (p0 + p1 + p2 + p3 + p4)))) / 6) - 3 - pop3 csz2)
      (min ((24 - (p0 + p1 + p2 + p3 + p4) - 2 * eAY + ((ROpt.mt o0) + (ROpt.mt o1) + (ROpt.mt o2) + (ROpt.mt o3) + (ROpt.mt o4))) / 3) 12) := by
    rw [hpd_eq, hry_eq, hmt_eq]; exact hmR_f
  have huC2_o : c2 (3 - pop5 m0) + c2 (3 - pop5 m1) + c2 (3 - pop5 m2) + c2Ex + (4 * nY5 - ((ROpt.ry o0) + (ROpt.ry o1) + (ROpt.ry o2) + (ROpt.ry o3) + (ROpt.ry o4))) + eAY +
      tbl4Ny (p0 + p1 + p2 + p3 + p4) eAY
        (min (min 12 ((120 - (15 + ((ROpt.pd o0) + (ROpt.pd o1) + (ROpt.pd o2) + (ROpt.pd o3) + (ROpt.pd o4)) + 2 * (4 * nY5 - ((ROpt.ry o0) + (ROpt.ry o1) + (ROpt.ry o2) + (ROpt.ry o3) + (ROpt.ry o4))) +
          (max (p0 + p1 + p2 + p3 + p4 + 2 * eAY) ((if bm == 0 then 2 else 4) * nY5 + 2 * ((4 * nY5 - ((ROpt.ry o0) + (ROpt.ry o1) + (ROpt.ry o2) + (ROpt.ry o3) + (ROpt.ry o4)) + 2) / 3) + (4 * nY5 - ((ROpt.ry o0) + (ROpt.ry o1) + (ROpt.ry o2) + (ROpt.ry o3) + (ROpt.ry o4)))) - (p0 + p1 + p2 + p3 + p4)))) / 6) - 3 - pop3 csz2)
          (min ((24 - (p0 + p1 + p2 + p3 + p4) - 2 * eAY + ((ROpt.mt o0) + (ROpt.mt o1) + (ROpt.mt o2) + (ROpt.mt o3) + (ROpt.mt o4))) / 3) 12)) ≤ 15 := by
    rw [hpd_eq, hry_eq, hmt_eq]; exact huC2_f
  have harith := a0ny_exr_arith hTp he1 he3 hP15
    (c2B := c2 (3 - pop5 m0) + c2 (3 - pop5 m1) + c2 (3 - pop5 m2)) (c2Ex := c2Ex)
    (ndE := 4 * nY5 - ((ROpt.ry o0) + (ROpt.ry o1) + (ROpt.ry o2) + (ROpt.ry o3) + (ROpt.ry o4)))
    rfl (covB0_le_covBaseNy m0 m1 m2 bm _ _ _ _ _ u0 u1 u2 u3 u4)
    hsp_le_o hru_le_o hmR_o
    (le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _))
    (mR_sub_le_sp hmR_o)
    huC2_o
    (by have a0 := q0.2.2.2.2.2.2.2.2.2.1; have a1 := q1.2.2.2.2.2.2.2.2.2.1; have a2 := q2.2.2.2.2.2.2.2.2.2.1; have a3 := q3.2.2.2.2.2.2.2.2.2.1; have a4 := q4.2.2.2.2.2.2.2.2.2.1; clear * - a0 a1 a2 a3 a4; omega)
    (by have a0 := q0.2.2.2.2.2.2.2.2.2.2.2.1; have a1 := q1.2.2.2.2.2.2.2.2.2.2.2.1; have a2 := q2.2.2.2.2.2.2.2.2.2.2.2.1; have a3 := q3.2.2.2.2.2.2.2.2.2.2.2.1; have a4 := q4.2.2.2.2.2.2.2.2.2.2.2.1; clear * - a0 a1 a2 a3 a4; omega)
    (by have a0 := q0.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have a1 := q1.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have a2 := q2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have a3 := q3.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have a4 := q4.2.2.2.2.2.2.2.2.2.2.2.2.2.1; clear * - a0 a1 a2 a3 a4; omega)
  have hg1_le := hg1_eq.symm ▸ harith.1
  have hg2_le := hg2_eq.symm ▸ harith.2.1
  have hg4_le := hg4_eq.symm ▸ harith.2.2
  have hm0 := minROpt_le hmem0; have hm1 := minROpt_le hmem1; have hm2 := minROpt_le hmem2
  have hm3 := minROpt_le hmem3; have hm4 := minROpt_le hmem4
  have hg3 : ∀ l1 l2 l4 x1 x2 x4, x1 ≤ l1 → x2 ≤ l2 → x4 ≤ l4 →
      (Nat.blt l1 x1 || Nat.blt l2 x2 || Nat.blt l4 x4) = false :=
    fun _ _ _ _ _ _ a1 a2 a4 => or3_false (blt_false_of_le a1) (blt_false_of_le a2) (blt_false_of_le a4)
  unfold checkExactRV5
  refine if_bool_false_eq_true_of (by rw [list_isEmpty_false_of_mem hmem0, list_isEmpty_false_of_mem hmem1, list_isEmpty_false_of_mem hmem2, list_isEmpty_false_of_mem hmem3, list_isEmpty_false_of_mem hmem4]; rfl) ?_
  refine if_bool_false_eq_true_of (hg3 _ _ _ _ _ _
    (le5_trans hm0.1 hm1.1 hm2.1 hm3.1 hm4.1 hg1_le)
    (le5_trans hm0.2.1 hm1.2.1 hm2.2.1 hm3.2.1 hm4.2.1 hg2_le)
    (le5_trans hm0.2.2 hm1.2.2 hm2.2.2 hm3.2.2 hm4.2.2 hg4_le)) ?_
  refine list_any_eq_true_of_mem hmem0 ?_
  refine if_bool_false_eq_true_of (hg3 _ _ _ _ _ _
    (le4_trans hm1.1 hm2.1 hm3.1 hm4.1 hg1_le)
    (le4_trans hm1.2.1 hm2.2.1 hm3.2.1 hm4.2.1 hg2_le)
    (le4_trans hm1.2.2 hm2.2.2 hm3.2.2 hm4.2.2 hg4_le)) ?_
  refine list_any_eq_true_of_mem hmem1 ?_
  have he01' : (bit ew 0 && Nat.blt ((ROpt.uh o0) + (ROpt.uh o1)) (7 + pop3 (and3 u0 u1) + maxN (ROpt.ov o0) (ROpt.ov o1))) = false := by
    rw [maxN_eq, q0.2.2.2.1, q1.2.2.2.1, q0.2.2.2.2.1, q1.2.2.2.2.1, blt_eq_decide]; exact he01_f
  refine if_bool_false_eq_true_of he01' ?_
  refine if_bool_false_eq_true_of (hg3 _ _ _ _ _ _
    (le3_trans hm2.1 hm3.1 hm4.1 hg1_le)
    (le3_trans hm2.2.1 hm3.2.1 hm4.2.1 hg2_le)
    (le3_trans hm2.2.2 hm3.2.2 hm4.2.2 hg4_le)) ?_
  refine list_any_eq_true_of_mem hmem2 ?_
  have he2' : ((bit ew 1 && Nat.blt ((ROpt.uh o0) + (ROpt.uh o2)) (7 + pop3 (and3 u0 u2) + maxN (ROpt.ov o0) (ROpt.ov o2))) ||
      (bit ew 4 && Nat.blt ((ROpt.uh o1) + (ROpt.uh o2)) (7 + pop3 (and3 u1 u2) + maxN (ROpt.ov o1) (ROpt.ov o2)))) = false := by
    rw [maxN_eq, maxN_eq, q0.2.2.2.1, q1.2.2.2.1, q2.2.2.2.1, q0.2.2.2.2.1, q1.2.2.2.2.1, q2.2.2.2.2.1, blt_eq_decide, blt_eq_decide]; exact he2_f
  refine if_bool_false_eq_true_of he2' ?_
  refine if_bool_false_eq_true_of (hg3 _ _ _ _ _ _
    (le2_trans hm3.1 hm4.1 hg1_le)
    (le2_trans hm3.2.1 hm4.2.1 hg2_le)
    (le2_trans hm3.2.2 hm4.2.2 hg4_le)) ?_
  refine list_any_eq_true_of_mem hmem3 ?_
  have he3' : ((bit ew 2 && Nat.blt ((ROpt.uh o0) + (ROpt.uh o3)) (7 + pop3 (and3 u0 u3) + maxN (ROpt.ov o0) (ROpt.ov o3))) ||
      (bit ew 5 && Nat.blt ((ROpt.uh o1) + (ROpt.uh o3)) (7 + pop3 (and3 u1 u3) + maxN (ROpt.ov o1) (ROpt.ov o3))) ||
      (bit ew 7 && Nat.blt ((ROpt.uh o2) + (ROpt.uh o3)) (7 + pop3 (and3 u2 u3) + maxN (ROpt.ov o2) (ROpt.ov o3)))) = false := by
    rw [maxN_eq, maxN_eq, maxN_eq, q0.2.2.2.1, q1.2.2.2.1, q2.2.2.2.1, q3.2.2.2.1, q0.2.2.2.2.1, q1.2.2.2.2.1, q2.2.2.2.2.1, q3.2.2.2.2.1, blt_eq_decide, blt_eq_decide, blt_eq_decide]; exact he3_f
  refine if_bool_false_eq_true_of he3' ?_
  refine if_bool_false_eq_true_of (hg3 _ _ _ _ _ _
    (le1_trans hm4.1 hg1_le)
    (le1_trans hm4.2.1 hg2_le)
    (le1_trans hm4.2.2 hg4_le)) ?_
  refine list_any_eq_true_of_mem hmem4 ?_
  have he4' : ((bit ew 3 && Nat.blt ((ROpt.uh o0) + (ROpt.uh o4)) (7 + pop3 (and3 u0 u4) + maxN (ROpt.ov o0) (ROpt.ov o4))) ||
      (bit ew 6 && Nat.blt ((ROpt.uh o1) + (ROpt.uh o4)) (7 + pop3 (and3 u1 u4) + maxN (ROpt.ov o1) (ROpt.ov o4))) ||
      (bit ew 8 && Nat.blt ((ROpt.uh o2) + (ROpt.uh o4)) (7 + pop3 (and3 u2 u4) + maxN (ROpt.ov o2) (ROpt.ov o4)))) = false := by
    rw [maxN_eq, maxN_eq, maxN_eq, q0.2.2.2.1, q1.2.2.2.1, q2.2.2.2.1, q4.2.2.2.1, q0.2.2.2.2.1, q1.2.2.2.2.1, q2.2.2.2.2.1, q4.2.2.2.2.1, blt_eq_decide, blt_eq_decide, blt_eq_decide]; exact he4_f
  refine if_bool_false_eq_true_of he4' ?_
  refine if_bool_false_eq_true_of (hg3 _ _ _ _ _ _ hg1_le hg2_le hg4_le) ?_
  refine if_bool_false_eq_true_of (blt_false_of_le (by rw [hry_eq]; exact hnd_f)) ?_
  refine if_bool_false_eq_true_of (blt_false_of_le (by rw [hcov_eq]; exact hcov_f)) ?_
  refine if_bool_false_eq_true_of (by
    rw [blt_false_of_le (by rw [maxN_eq]; exact hsp_le_o),
        blt_false_of_le hru_le_o]; rfl) ?_
  refine if_bool_false_eq_true_of (blt_false_of_le (by rw [maxN_eq, hcov_eq, hry_eq, q0.2.1, q1.2.1, q2.2.1, q3.2.1, q4.2.1]; exact hery_f)) ?_
  refine if_bool_false_eq_true_of (blt_false_of_le (by simp only [minN_eq, maxN_eq]; exact hmR_o)) ?_
  refine if_bool_false_eq_true_of (blt_false_of_le (by simp only [minN_eq, maxN_eq]; exact huC2_o)) ?_
  simp only [minN_eq, maxN_eq, Nat.ble_eq]
  rw [hpd_eq, hry_eq, hmt_eq, q0.1, q1.1, q2.1, q3.1, q4.1, q0.2.1, q1.2.1, q2.2.1, q3.2.1, q4.2.1]
  exact hEX

private lemma a0ny_v5_arith (hTp : Tbl4POk) {nY5 eAY P pdA ruA eRYW sumMt0 ry5_pz cap_ex ex nd ttMin c2B covB0 exRuMin bmF mR : Nat}
    (hn2 : 2 ≤ nY5) (hn3 : nY5 ≤ 3) (he1 : 1 ≤ eAY) (he3 : eAY ≤ 3)
    (hbmF : bmF = 2 ∨ bmF = 4) (hP : P ≤ 15) (hpd : pdA ≤ 55)
    (hex : ex ≤ cap_ex) (hnd : nd = 4 * nY5 - (ry5_pz + ex))
    (hsp : 15 + pdA + 2 * ex + 2 * nd + (max (P + 2 * eAY) (bmF * nY5 + 2 * ((nd + 2) / 3) + nd) - P) ≤ 72)
    (hru : 39 + covB0 + exRuMin + ruA + 2 * ex + 2 * nd ≤ 100)
    (hery : eRYW + ex + 2 * nd + ttMin + covB0 ≤ 12 + P + 2 * eAY)
    (hmR4 : 4 ≤ mR) (hmR12 : mR ≤ 12)
    (hmR_sp : mR + 3 ≤ (120 - (15 + pdA + 2 * ex + 2 * nd + (max (P + 2 * eAY) (bmF * nY5 + 2 * ((nd + 2) / 3) + nd) - P))) / 6)
    (hmR_mt : mR ≤ (24 - P - 2 * eAY + sumMt0) / 3)
    (htbl : c2B + nd + eAY + tbl4Ny P eAY mR ≤ 15)
    (hsum_p : 4 * P + 4 * ry5_pz + 2 * cap_ex ≤ 170 + pdA)
    (hsum_p4 : 5 * P + 6 * ry5_pz + 4 * cap_ex ≤ 250 + pdA)
    (hsum_p5 : P + 2 * ry5_pz + cap_ex ≤ 65 + eRYW)
    (hsum_p6 : sumMt0 + P + ry5_pz + cap_ex ≤ 70)
    (hsum_p7 : 6 * P + 7 * ry5_pz + 5 * cap_ex ≤ 300 + pdA)
    (hry_le : 2 * ry5_pz ≤ 30) :
    30 + ruA - 2 * ry5_pz ≤ 91 - covB0 - exRuMin - 8 * nY5 ∧
    30 + pdA - 2 * ry5_pz ≤ 87 - 8 * nY5 - 2 * eAY ∧
    170 + pdA - 4 * P - 4 * ry5_pz - 2 * cap_ex ≤ 191 + 4 * eAY - 2 * c2B - 16 * nY5 ∧
    250 + pdA - 5 * P - 6 * ry5_pz - 4 * cap_ex ≤ 277 + 4 * eAY - 4 * c2B - 24 * nY5 ∧
    65 + eRYW - P - 2 * ry5_pz - cap_ex ≤ 77 + 2 * eAY - ttMin - covB0 - 8 * nY5 ∧
    70 - (sumMt0 + P + ry5_pz + cap_ex) ≤ 61 + eAY - 4 * nY5 - c2B ∧
    300 + pdA - 6 * P - 7 * ry5_pz - 5 * cap_ex ≤ 327 + 6 * eAY - 4 * c2B - (28 + bmF) * nY5 := by
  have hpl := tbl4Ny_planes hTp he1 he3 hP hmR4 hmR12 (by clear * - htbl; omega)
  have hmax1 : 2 * eAY ≤ max (P + 2 * eAY) (bmF * nY5 + 2 * ((nd + 2) / 3) + nd) - P := by
    have := Nat.le_max_left (P + 2 * eAY) (bmF * nY5 + 2 * ((nd + 2) / 3) + nd)
    clear * - this; omega
  have hmax2 : bmF * nY5 + nd ≤ (max (P + 2 * eAY) (bmF * nY5 + 2 * ((nd + 2) / 3) + nd) - P) + P := by
    have := Nat.le_max_right (P + 2 * eAY) (bmF * nY5 + 2 * ((nd + 2) / 3) + nd)
    clear * - this; omega
  generalize max (P + 2 * eAY) (bmF * nY5 + 2 * ((nd + 2) / 3) + nd) - P = sac at hsp hmR_sp hmax1 hmax2
  have hsp_6mR : 15 + pdA + 2 * ex + 2 * nd + sac + 6 * mR ≤ 102 := by clear * - hmR_sp; omega
  have h3mR : 3 * mR + P + 2 * eAY ≤ 24 + sumMt0 := by clear * - hmR_mt hP he3; omega
  have hexnd : 4 * nY5 ≤ ry5_pz + ex + nd := by clear * - hnd; omega
  have hpl1 : 120 ≤ 6 * mR + 4 * tbl4Ny P eAY mR + 5 * P + 10 * eAY := by clear * - hpl; omega
  have hpl2 : 48 ≤ 3 * mR + tbl4Ny P eAY mR + 2 * P + 4 * eAY := by clear * - hpl; omega
  have nsl : ∀ {a b c d : Nat}, b ≤ a → a + d ≤ c + b → a - b ≤ c - d := fun hb h => by clear * - hb h; omega
  have g1 : 30 + ruA - 2 * ry5_pz ≤ 91 - covB0 - exRuMin - 8 * nY5 := by
    rw [Nat.sub_sub, Nat.sub_sub]
    exact nsl (by clear * - hry_le; omega) (by clear * - hru hexnd; omega)
  have g2 : 30 + pdA - 2 * ry5_pz ≤ 87 - 8 * nY5 - 2 * eAY := by
    rw [Nat.sub_sub]
    exact nsl (by clear * - hry_le; omega) (by clear * - hsp hmax1 hexnd; omega)
  have g3 : 170 + pdA - 4 * P - 4 * ry5_pz - 2 * cap_ex ≤ 191 + 4 * eAY - 2 * c2B - 16 * nY5 := by
    rw [Nat.sub_sub, Nat.sub_sub, Nat.sub_sub]
    exact nsl (by clear * - hsum_p; omega) (by clear * - hsp_6mR hmax1 hpl2 htbl hex hexnd; omega)
  have g4 : 250 + pdA - 5 * P - 6 * ry5_pz - 4 * cap_ex ≤ 277 + 4 * eAY - 4 * c2B - 24 * nY5 := by
    rw [Nat.sub_sub, Nat.sub_sub, Nat.sub_sub]
    exact nsl (by clear * - hsum_p4; omega) (by clear * - hsp_6mR hmax1 hpl1 htbl hex hexnd; omega)
  have g5 : 65 + eRYW - P - 2 * ry5_pz - cap_ex ≤ 77 + 2 * eAY - ttMin - covB0 - 8 * nY5 := by
    rw [Nat.sub_sub, Nat.sub_sub, Nat.sub_sub, Nat.sub_sub]
    exact nsl (by clear * - hsum_p5; omega) (by clear * - hery hex hexnd; omega)
  have g6 : 70 - (sumMt0 + P + ry5_pz + cap_ex) ≤ 61 + eAY - 4 * nY5 - c2B := by
    rw [Nat.sub_sub]
    exact nsl (by clear * - hsum_p6; omega) (by clear * - h3mR hpl2 htbl hex hexnd; omega)
  have g7 : 300 + pdA - 6 * P - 7 * ry5_pz - 5 * cap_ex ≤ 327 + 6 * eAY - 4 * c2B - (28 + bmF) * nY5 := by
    rw [Nat.sub_sub, Nat.sub_sub, Nat.sub_sub]
    rcases hbmF with rfl | rfl
    · exact nsl (by clear * - hsum_p7; omega) (by clear * - hsp_6mR hmax2 hpl1 htbl hex hexnd; omega)
    · exact nsl (by clear * - hsum_p7; omega) (by clear * - hsp_6mR hmax2 hpl1 htbl hex hexnd; omega)
  exact ⟨g1, g2, g3, g4, g5, g6, g7⟩

private lemma addR_mem {td tdL qd bu eW ba mf0 nY5 r u k p : Nat} {acc : List VOpt}
    (hp1 : 1 ≤ p) (hpk : p ≤ k) :
    mkVOpt td tdL qd bu eW ba mf0 nY5 p r u ∈ addR td tdL qd bu eW ba mf0 nY5 r u k acc := by
  induction k generalizing acc with
  | zero => omega
  | succ m ih =>
    unfold addR
    by_cases hpm : p = m + 1
    · subst hpm
      have hsub : ∀ j l, mkVOpt td tdL qd bu eW ba mf0 nY5 (m + 1) r u ∈ l →
          mkVOpt td tdL qd bu eW ba mf0 nY5 (m + 1) r u ∈ addR td tdL qd bu eW ba mf0 nY5 r u j l := by
        intro j; induction j with
        | zero => intro l hl; exact hl
        | succ j ihj => intro l hl; exact ihj _ (List.mem_cons_of_mem _ hl)
      exact hsub m _ (List.mem_cons_self ..)
    · exact ih (by omega)

private lemma addR_mem_acc {td tdL qd bu eW ba mf0 nY5 r u k : Nat} {o : VOpt} {acc : List VOpt}
    (ho : o ∈ acc) : o ∈ addR td tdL qd bu eW ba mf0 nY5 r u k acc := by
  induction k generalizing acc with
  | zero => exact ho
  | succ m ih => exact ih (List.mem_cons_of_mem _ ho)

private lemma validNyW_mem_buildOpts {td tdL qd bu eW ba mf0 p r nY5 : Nat}
    (hp4 : p ≤ 4) (he4 : eW ≤ 4)
    (hr : (if 0 < p then 5 else eW) ≤ r ∧ r ≤ (if 0 < p then 6 else eW))
    (hv : validNyW td tdL qd bu eW ba mf0 p r = true) :
    mkVOpt td tdL qd bu eW ba mf0 nY5 p r (uhOf0 td tdL qd r) ∈
      buildOpts (capW td tdL qd) td tdL qd bu (pop3 bu) eW ba mf0
        (uhOf0 td tdL qd eW) (uhOf0 td tdL qd 5) (uhOf0 td tdL qd 6) nY5 := by
  unfold validNyW at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hv
  have hbna : baseNaF tdL qd (pop3 bu) ba mf0 p r = max (ba + p) (2 * (pop3 bu + max mf0 p) + r + 2 * tdL + qd - 11) := by
    unfold baseNaF; rw [maxN_eq, maxN_eq]
  have huh_eq : min 7 ((11 - r - 2 * tdL - qd + (capW td tdL qd - r)) / 2) = uhOf0 td tdL qd r := rfl
  rw [huh_eq] at h5
  unfold buildOpts
  by_cases hp0 : p = 0
  · subst hp0
    rw [if_neg (by omega), if_neg (by omega)] at hr
    have hre : r = eW := by omega
    subst r
    have hp0ok : p0OkNy (capW td tdL qd) td tdL qd (pop3 bu) eW ba mf0 (uhOf0 td tdL qd eW) = true := by
      unfold p0OkNy; simp only [Bool.and_eq_true, Nat.ble_eq, hbna]
      have hmf : max mf0 0 = mf0 := Nat.max_zero mf0
      rw [hmf] at h5
      exact ⟨⟨⟨by omega, h4⟩, h5⟩, by omega⟩
    apply addR_mem_acc; apply addR_mem_acc
    simp only [hp0ok, ↓reduceIte, List.mem_singleton]
  · have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0
    rw [if_pos hp_pos, if_pos hp_pos] at hr
    have hp_le_pm : p ≤ pMaxNyR (capW td tdL qd) td tdL qd (pop3 bu) eW ba mf0 r (uhOf0 td tdL qd r) := by
      unfold pMaxNyR
      have hng : (Nat.blt r eW || Nat.blt (capW td tdL qd) (r + ba) || Nat.blt 6 (r - eW) ||
          Nat.blt 11 (r + 2 * tdL + qd + pop3 bu + td) || Nat.blt (uhOf0 td tdL qd r) (pop3 bu + mf0)) = false := by
        rw [blt_false_of_le h1, blt_false_of_le (by omega), blt_false_of_le (by omega),
            blt_false_of_le (by omega), blt_false_of_le (by omega)]; rfl
      rw [hng]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hm2_ge : pop3 bu + max mf0 p ≤ (capW td tdL qd - r + 11 - r - 2 * tdL - qd) / 2 := by omega
      have hng2 : Nat.blt ((capW td tdL qd - r + 11 - r - 2 * tdL - qd) / 2) (pop3 bu + mf0) = false :=
        blt_false_of_le (by omega)
      rw [hng2]; simp only [Bool.false_eq_true, ↓reduceIte, minN_eq]
      refine le_min (le_min hp4 (le_min (by clear * - h2; omega) (le_min (by clear * - h3; omega)
        (le_min (by clear * - h5; omega) (by clear * - h6; omega))))) (by clear * - hm2_ge; omega)
    have hr56 : r = 5 ∨ r = 6 := by omega
    rcases hr56 with rfl | rfl
    · exact addR_mem hp_pos hp_le_pm
    · exact addR_mem_acc (addR_mem hp_pos hp_le_pm)

private lemma minOptGo_le {xs : List VOpt} {o : VOpt} (ho : o ∈ xs) (s : SMin) :
    (SMin.f0 (minOptGo xs s)) ≤ (VOpt.pd o) ∧ (SMin.f1 (minOptGo xs s)) ≤ (VOpt.f1 o) ∧ (SMin.f2 (minOptGo xs s)) ≤ (VOpt.f2 o) ∧
    (SMin.f3 (minOptGo xs s)) ≤ (VOpt.f3 o) ∧ (SMin.f4 (minOptGo xs s)) ≤ (VOpt.f4 o) ∧ (SMin.f5 (minOptGo xs s)) ≤ (VOpt.f5 o) ∧
    (SMin.f6 (minOptGo xs s)) ≤ (VOpt.f6 o) ∧ (SMin.f7 (minOptGo xs s)) ≤ (VOpt.f7 o) := by
  have hmono : ∀ (l : List VOpt) (s0 : SMin),
      (SMin.f0 (minOptGo l s0)) ≤ (SMin.f0 s0) ∧ (SMin.f1 (minOptGo l s0)) ≤ (SMin.f1 s0) ∧ (SMin.f2 (minOptGo l s0)) ≤ (SMin.f2 s0) ∧
      (SMin.f3 (minOptGo l s0)) ≤ (SMin.f3 s0) ∧ (SMin.f4 (minOptGo l s0)) ≤ (SMin.f4 s0) ∧ (SMin.f5 (minOptGo l s0)) ≤ (SMin.f5 s0) ∧
      (SMin.f6 (minOptGo l s0)) ≤ (SMin.f6 s0) ∧ (SMin.f7 (minOptGo l s0)) ≤ (SMin.f7 s0) := by
    intro l; induction l with
    | nil => intro s0; exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
    | cons x xs ih =>
      intro s0; unfold minOptGo
      have h := ih (SMin.mk (minN (SMin.f0 s0) (VOpt.pd x)) (minN (SMin.f1 s0) (VOpt.f1 x)) (minN (SMin.f2 s0) (VOpt.f2 x)) (minN (SMin.f3 s0) (VOpt.f3 x)) (minN (SMin.f4 s0) (VOpt.f4 x)) (minN (SMin.f5 s0) (VOpt.f5 x)) (minN (SMin.f6 s0) (VOpt.f6 x)) (minN (SMin.f7 s0) (VOpt.f7 x)))
      have ml : ∀ a b, minN a b ≤ a := fun a b => by rw [minN_eq]; exact Nat.min_le_left a b
      exact ⟨le_trans h.1 (ml _ _), le_trans h.2.1 (ml _ _),
             le_trans h.2.2.1 (ml _ _), le_trans h.2.2.2.1 (ml _ _),
             le_trans h.2.2.2.2.1 (ml _ _), le_trans h.2.2.2.2.2.1 (ml _ _),
             le_trans h.2.2.2.2.2.2.1 (ml _ _), le_trans h.2.2.2.2.2.2.2 (ml _ _)⟩
  induction xs generalizing s with
  | nil => cases ho
  | cons x xs ih =>
    unfold minOptGo
    rcases List.mem_cons.mp ho with rfl | hmem
    · have h := hmono xs (SMin.mk (minN (SMin.f0 s) (VOpt.pd o)) (minN (SMin.f1 s) (VOpt.f1 o)) (minN (SMin.f2 s) (VOpt.f2 o)) (minN (SMin.f3 s) (VOpt.f3 o)) (minN (SMin.f4 s) (VOpt.f4 o)) (minN (SMin.f5 s) (VOpt.f5 o)) (minN (SMin.f6 s) (VOpt.f6 o)) (minN (SMin.f7 s) (VOpt.f7 o)))
      have mr : ∀ a b, minN a b ≤ b := fun a b => by rw [minN_eq]; exact Nat.min_le_right a b
      exact ⟨le_trans h.1 (mr _ _), le_trans h.2.1 (mr _ _),
             le_trans h.2.2.1 (mr _ _), le_trans h.2.2.2.1 (mr _ _),
             le_trans h.2.2.2.2.1 (mr _ _), le_trans h.2.2.2.2.2.1 (mr _ _),
             le_trans h.2.2.2.2.2.2.1 (mr _ _), le_trans h.2.2.2.2.2.2.2 (mr _ _)⟩
    · exact ih hmem _

private lemma minOpt_le {xs : List VOpt} {o : VOpt} (ho : o ∈ xs) :
    (SMin.f0 (minOpt xs)) ≤ (VOpt.pd o) ∧ (SMin.f1 (minOpt xs)) ≤ (VOpt.f1 o) ∧ (SMin.f2 (minOpt xs)) ≤ (VOpt.f2 o) ∧
    (SMin.f3 (minOpt xs)) ≤ (VOpt.f3 o) ∧ (SMin.f4 (minOpt xs)) ≤ (VOpt.f4 o) ∧ (SMin.f5 (minOpt xs)) ≤ (VOpt.f5 o) ∧
    (SMin.f6 (minOpt xs)) ≤ (VOpt.f6 o) ∧ (SMin.f7 (minOpt xs)) ≤ (VOpt.f7 o) :=
  minOptGo_le ho _

private lemma maxExUW_le_maxEx0W_v5 {td tdL qd bu eW ba mf0 p u : Nat}
    (hbu : bu ≤ 7) (hu : u ≤ 7) (hs : sub3 bu u = true) (h2 : 2 ≤ pop3 u) :
    maxExUW td tdL qd eW ba mf0 p u ≤ maxEx0W td tdL qd bu eW ba mf0 p := by
  have hsub : pop3 bu ≤ pop3 u := sub3_pop3_le hbu hu hs
  unfold maxExUW maxEx0W
  split_ifs
  · exact le_rfl
  · dsimp only
    apply Nat.sub_le_sub_right
    have hu_ge : max (pop3 bu) 2 + mf0 ≤ pop3 u + mf0 := by clear * - hsub h2; omega
    have hu_le : pop3 bu + mf0 ≤ pop3 u + mf0 := by clear * - hsub; omega
    have hdiv : (11 + capW td tdL qd - 2 * (pop3 u + mf0) - 2 * tdL - qd) / 2 ≤
        (11 + capW td tdL qd - 2 * (max (pop3 bu) 2 + mf0) - 2 * tdL - qd) / 2 :=
      Nat.div_le_div_right (by clear * - hu_ge; omega)
    exact le_min (le_min (Nat.min_le_left _ _) (le_min (le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _))
        (le_trans (Nat.min_le_right _ _) (le_trans (Nat.min_le_right _ _) (le_trans (Nat.min_le_left _ _) (by clear * - hu_le; omega))))))
      (le_min (le_trans (Nat.min_le_right _ _) (le_trans (Nat.min_le_right _ _) (le_trans (Nat.min_le_left _ _) (by clear * - hu_ge; omega))))
        (le_trans (Nat.min_le_right _ _) (le_trans (Nat.min_le_right _ _) (le_trans (Nat.min_le_right _ _) hdiv))))

private lemma buW_le7 (m0 m1 m2 v : Nat) : buW m0 m1 m2 v ≤ 7 := by
  have hb : ∀ x : Bool, b2n x ≤ 1 := fun x => by cases x <;> decide
  match v with
  | 0 => simp only [buW]; have := hb (bit m1 0); have := hb (bit m2 0); omega
  | 1 => simp only [buW]; have := hb (bit m0 1); have := hb (bit m2 1); omega
  | 2 => simp only [buW]; have := hb (bit m0 2); have := hb (bit m1 2); omega
  | 3 => simp only [buW]; have := hb (bit m0 3); have := hb (bit m1 3); have := hb (bit m2 3); omega
  | _ + 4 => simp only [buW]; have := hb (bit m0 4); have := hb (bit m1 4); have := hb (bit m2 4); omega

private lemma mkVOpt_parts (td tdL qd bu eW ba mf0 nY5 p r u : Nat)
    (hp4 : p ≤ 4) (hn3 : nY5 ≤ 3) :
    let o := mkVOpt td tdL qd bu eW ba mf0 nY5 p r u
    (VOpt.p o) = p ∧ (VOpt.r o) = r ∧ (VOpt.u o) = u ∧ (VOpt.ov o) = (if r == 5 then p else 0) ∧
    (VOpt.nw o) = r - eW ∧ (VOpt.pd o) = r + baseNaW tdL qd bu ba mf0 p r + (r - eW) + p ∧
    (VOpt.ru o) = r + pop3 bu + max mf0 p + (r - eW) ∧ (VOpt.mt0 o) = mt0W td tdL qd bu p r ∧
    (VOpt.ry o) = (if 0 < p && 2 + max mf0 p ≤ u then min nY5 (r - eW) else 0) ∧
    (VOpt.ce o) = (if p == 0 then min nY5 (maxEx0W td tdL qd bu eW ba mf0 0) else 0) ∧
    (VOpt.ry o) ≤ 3 ∧ (VOpt.ce o) ≤ 3 ∧ (0 < p → (VOpt.ce o) = 0) ∧ (p = 0 → (VOpt.ry o) = 0) ∧
    (VOpt.mt0 o) + (VOpt.p o) ≤ 4 ∧
    (VOpt.f1 o) = 6 + (VOpt.ru o) - 2 * (VOpt.ry o) ∧ (VOpt.f2 o) = 6 + (VOpt.pd o) - 2 * (VOpt.ry o) ∧
    (VOpt.f3 o) = 34 + (VOpt.pd o) - 4 * (VOpt.p o) - 4 * (VOpt.ry o) - 2 * (VOpt.ce o) ∧
    (VOpt.f4 o) = 50 + (VOpt.pd o) - 5 * (VOpt.p o) - 6 * (VOpt.ry o) - 4 * (VOpt.ce o) ∧
    (VOpt.f5 o) = 13 + (VOpt.nw o) - (VOpt.p o) - 2 * (VOpt.ry o) - (VOpt.ce o) ∧
    (VOpt.f6 o) = 14 - ((VOpt.mt0 o) + (VOpt.p o) + (VOpt.ry o) + (VOpt.ce o)) ∧
    (VOpt.f7 o) = 60 + (VOpt.pd o) - 6 * (VOpt.p o) - 7 * (VOpt.ry o) - 5 * (VOpt.ce o) := by
  dsimp only [mkVOpt]
  have hry_eq : (if (Nat.blt 0 p && Nat.ble (2 + maxN mf0 p) u) = true then minN nY5 (r - eW) else 0) =
      (if 0 < p && 2 + max mf0 p ≤ u then min nY5 (r - eW) else 0) := by
    rw [blt_eq_decide, maxN_eq, ble_eq_decide, minN_eq]
  have hce_eq : (if (p == 0) = true then minN nY5 (maxEx0W td tdL qd bu eW ba mf0 0) else 0) =
      (if p == 0 then min nY5 (maxEx0W td tdL qd bu eW ba mf0 0) else 0) := by
    rw [minN_eq]
  have hmt_le : mt0W td tdL qd bu p r + p ≤ 4 := by unfold mt0W; omega
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by rw [maxN_eq], rfl, hry_eq, hce_eq, ?_, ?_, ?_, ?_, hmt_le,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [hry_eq]; split_ifs <;> omega
  · rw [hce_eq]; split_ifs <;> omega
  · intro hp; rw [hce_eq]; rw [if_neg (by simp [Nat.ne_of_gt hp])]
  · intro hp; subst hp; rw [hry_eq]; rfl

private lemma vopt_1_bounds (o : VOpt) (hp : (VOpt.p o) ≤ 4) (hry : (VOpt.ry o) ≤ 3) (hce : (VOpt.ce o) ≤ 3)
    (hx : (0 < (VOpt.p o) → (VOpt.ce o) = 0) ∧ ((VOpt.p o) = 0 → (VOpt.ry o) = 0)) (hm : (VOpt.mt0 o) + (VOpt.p o) ≤ 4)
    (hf1 : (VOpt.f1 o) = 6 + (VOpt.ru o) - 2 * (VOpt.ry o)) (hf2 : (VOpt.f2 o) = 6 + (VOpt.pd o) - 2 * (VOpt.ry o))
    (hf3 : (VOpt.f3 o) = 34 + (VOpt.pd o) - 4 * (VOpt.p o) - 4 * (VOpt.ry o) - 2 * (VOpt.ce o))
    (hf4 : (VOpt.f4 o) = 50 + (VOpt.pd o) - 5 * (VOpt.p o) - 6 * (VOpt.ry o) - 4 * (VOpt.ce o))
    (hf5 : (VOpt.f5 o) = 13 + (VOpt.nw o) - (VOpt.p o) - 2 * (VOpt.ry o) - (VOpt.ce o))
    (hf6 : (VOpt.f6 o) = 14 - ((VOpt.mt0 o) + (VOpt.p o) + (VOpt.ry o) + (VOpt.ce o)))
    (hf7 : (VOpt.f7 o) = 60 + (VOpt.pd o) - 6 * (VOpt.p o) - 7 * (VOpt.ry o) - 5 * (VOpt.ce o)) :
    (2 * (VOpt.ry o) ≤ 6 + (VOpt.ru o) ∧ (VOpt.f1 o) = (6 + (VOpt.ru o)) - 2 * (VOpt.ry o)) ∧
    (2 * (VOpt.ry o) ≤ 6 + (VOpt.pd o) ∧ (VOpt.f2 o) = (6 + (VOpt.pd o)) - 2 * (VOpt.ry o)) ∧
    (4 * (VOpt.p o) + 4 * (VOpt.ry o) + 2 * (VOpt.ce o) ≤ 34 + (VOpt.pd o) ∧ (VOpt.f3 o) = (34 + (VOpt.pd o)) - (4 * (VOpt.p o) + 4 * (VOpt.ry o) + 2 * (VOpt.ce o))) ∧
    (5 * (VOpt.p o) + 6 * (VOpt.ry o) + 4 * (VOpt.ce o) ≤ 50 + (VOpt.pd o) ∧ (VOpt.f4 o) = (50 + (VOpt.pd o)) - (5 * (VOpt.p o) + 6 * (VOpt.ry o) + 4 * (VOpt.ce o))) ∧
    ((VOpt.p o) + 2 * (VOpt.ry o) + (VOpt.ce o) ≤ 13 + (VOpt.nw o) ∧ (VOpt.f5 o) = (13 + (VOpt.nw o)) - ((VOpt.p o) + 2 * (VOpt.ry o) + (VOpt.ce o))) ∧
    ((VOpt.mt0 o) + (VOpt.p o) + (VOpt.ry o) + (VOpt.ce o) ≤ 14 ∧ (VOpt.f6 o) = 14 - ((VOpt.mt0 o) + (VOpt.p o) + (VOpt.ry o) + (VOpt.ce o))) ∧
    (6 * (VOpt.p o) + 7 * (VOpt.ry o) + 5 * (VOpt.ce o) ≤ 60 + (VOpt.pd o) ∧ (VOpt.f7 o) = (60 + (VOpt.pd o)) - (6 * (VOpt.p o) + 7 * (VOpt.ry o) + 5 * (VOpt.ce o))) := by
  by_cases h : (VOpt.p o) = 0
  · have hry0 := hx.2 h
    refine ⟨⟨by clear * - hry0; omega, hf1⟩, ⟨by clear * - hry0; omega, hf2⟩,
      ⟨by clear * - h hry0 hce; omega, by rw [hf3, Nat.sub_sub, Nat.sub_sub]; congr 1; clear * -; omega⟩,
      ⟨by clear * - h hry0 hce; omega, by rw [hf4, Nat.sub_sub, Nat.sub_sub]; congr 1; clear * -; omega⟩,
      ⟨by clear * - h hry0 hce; omega, by rw [hf5, Nat.sub_sub, Nat.sub_sub]; congr 1; clear * -; omega⟩,
      ⟨by clear * - hm hry0 hce; omega, hf6⟩,
      ⟨by clear * - h hry0 hce; omega, by rw [hf7, Nat.sub_sub, Nat.sub_sub]; congr 1; clear * -; omega⟩⟩
  · have hce0 := hx.1 (Nat.pos_of_ne_zero h)
    refine ⟨⟨by clear * - hry; omega, hf1⟩, ⟨by clear * - hry; omega, hf2⟩,
      ⟨by clear * - hp hry hce0; omega, by rw [hf3, Nat.sub_sub, Nat.sub_sub]; congr 1; clear * -; omega⟩,
      ⟨by clear * - hp hry hce0; omega, by rw [hf4, Nat.sub_sub, Nat.sub_sub]; congr 1; clear * -; omega⟩,
      ⟨by clear * - hp hry hce0; omega, by rw [hf5, Nat.sub_sub, Nat.sub_sub]; congr 1; clear * -; omega⟩,
      ⟨by clear * - hm hry hce0; omega, hf6⟩,
      ⟨by clear * - hp hry hce0; omega, by rw [hf7, Nat.sub_sub, Nat.sub_sub]; congr 1; clear * -; omega⟩⟩

private lemma vopt_sum5_exact (o0 o1 o2 o3 o4 : VOpt)
    (b0 : (2 * (VOpt.ry o0) ≤ 6 + (VOpt.ru o0) ∧ (VOpt.f1 o0) = (6 + (VOpt.ru o0)) - 2 * (VOpt.ry o0)) ∧
      (2 * (VOpt.ry o0) ≤ 6 + (VOpt.pd o0) ∧ (VOpt.f2 o0) = (6 + (VOpt.pd o0)) - 2 * (VOpt.ry o0)) ∧
      (4 * (VOpt.p o0) + 4 * (VOpt.ry o0) + 2 * (VOpt.ce o0) ≤ 34 + (VOpt.pd o0) ∧ (VOpt.f3 o0) = (34 + (VOpt.pd o0)) - (4 * (VOpt.p o0) + 4 * (VOpt.ry o0) + 2 * (VOpt.ce o0))) ∧
      (5 * (VOpt.p o0) + 6 * (VOpt.ry o0) + 4 * (VOpt.ce o0) ≤ 50 + (VOpt.pd o0) ∧ (VOpt.f4 o0) = (50 + (VOpt.pd o0)) - (5 * (VOpt.p o0) + 6 * (VOpt.ry o0) + 4 * (VOpt.ce o0))) ∧
      ((VOpt.p o0) + 2 * (VOpt.ry o0) + (VOpt.ce o0) ≤ 13 + (VOpt.nw o0) ∧ (VOpt.f5 o0) = (13 + (VOpt.nw o0)) - ((VOpt.p o0) + 2 * (VOpt.ry o0) + (VOpt.ce o0))) ∧
      ((VOpt.mt0 o0) + (VOpt.p o0) + (VOpt.ry o0) + (VOpt.ce o0) ≤ 14 ∧ (VOpt.f6 o0) = 14 - ((VOpt.mt0 o0) + (VOpt.p o0) + (VOpt.ry o0) + (VOpt.ce o0))) ∧
      (6 * (VOpt.p o0) + 7 * (VOpt.ry o0) + 5 * (VOpt.ce o0) ≤ 60 + (VOpt.pd o0) ∧ (VOpt.f7 o0) = (60 + (VOpt.pd o0)) - (6 * (VOpt.p o0) + 7 * (VOpt.ry o0) + 5 * (VOpt.ce o0))))
    (b1 : (2 * (VOpt.ry o1) ≤ 6 + (VOpt.ru o1) ∧ (VOpt.f1 o1) = (6 + (VOpt.ru o1)) - 2 * (VOpt.ry o1)) ∧
      (2 * (VOpt.ry o1) ≤ 6 + (VOpt.pd o1) ∧ (VOpt.f2 o1) = (6 + (VOpt.pd o1)) - 2 * (VOpt.ry o1)) ∧
      (4 * (VOpt.p o1) + 4 * (VOpt.ry o1) + 2 * (VOpt.ce o1) ≤ 34 + (VOpt.pd o1) ∧ (VOpt.f3 o1) = (34 + (VOpt.pd o1)) - (4 * (VOpt.p o1) + 4 * (VOpt.ry o1) + 2 * (VOpt.ce o1))) ∧
      (5 * (VOpt.p o1) + 6 * (VOpt.ry o1) + 4 * (VOpt.ce o1) ≤ 50 + (VOpt.pd o1) ∧ (VOpt.f4 o1) = (50 + (VOpt.pd o1)) - (5 * (VOpt.p o1) + 6 * (VOpt.ry o1) + 4 * (VOpt.ce o1))) ∧
      ((VOpt.p o1) + 2 * (VOpt.ry o1) + (VOpt.ce o1) ≤ 13 + (VOpt.nw o1) ∧ (VOpt.f5 o1) = (13 + (VOpt.nw o1)) - ((VOpt.p o1) + 2 * (VOpt.ry o1) + (VOpt.ce o1))) ∧
      ((VOpt.mt0 o1) + (VOpt.p o1) + (VOpt.ry o1) + (VOpt.ce o1) ≤ 14 ∧ (VOpt.f6 o1) = 14 - ((VOpt.mt0 o1) + (VOpt.p o1) + (VOpt.ry o1) + (VOpt.ce o1))) ∧
      (6 * (VOpt.p o1) + 7 * (VOpt.ry o1) + 5 * (VOpt.ce o1) ≤ 60 + (VOpt.pd o1) ∧ (VOpt.f7 o1) = (60 + (VOpt.pd o1)) - (6 * (VOpt.p o1) + 7 * (VOpt.ry o1) + 5 * (VOpt.ce o1))))
    (b2 : (2 * (VOpt.ry o2) ≤ 6 + (VOpt.ru o2) ∧ (VOpt.f1 o2) = (6 + (VOpt.ru o2)) - 2 * (VOpt.ry o2)) ∧
      (2 * (VOpt.ry o2) ≤ 6 + (VOpt.pd o2) ∧ (VOpt.f2 o2) = (6 + (VOpt.pd o2)) - 2 * (VOpt.ry o2)) ∧
      (4 * (VOpt.p o2) + 4 * (VOpt.ry o2) + 2 * (VOpt.ce o2) ≤ 34 + (VOpt.pd o2) ∧ (VOpt.f3 o2) = (34 + (VOpt.pd o2)) - (4 * (VOpt.p o2) + 4 * (VOpt.ry o2) + 2 * (VOpt.ce o2))) ∧
      (5 * (VOpt.p o2) + 6 * (VOpt.ry o2) + 4 * (VOpt.ce o2) ≤ 50 + (VOpt.pd o2) ∧ (VOpt.f4 o2) = (50 + (VOpt.pd o2)) - (5 * (VOpt.p o2) + 6 * (VOpt.ry o2) + 4 * (VOpt.ce o2))) ∧
      ((VOpt.p o2) + 2 * (VOpt.ry o2) + (VOpt.ce o2) ≤ 13 + (VOpt.nw o2) ∧ (VOpt.f5 o2) = (13 + (VOpt.nw o2)) - ((VOpt.p o2) + 2 * (VOpt.ry o2) + (VOpt.ce o2))) ∧
      ((VOpt.mt0 o2) + (VOpt.p o2) + (VOpt.ry o2) + (VOpt.ce o2) ≤ 14 ∧ (VOpt.f6 o2) = 14 - ((VOpt.mt0 o2) + (VOpt.p o2) + (VOpt.ry o2) + (VOpt.ce o2))) ∧
      (6 * (VOpt.p o2) + 7 * (VOpt.ry o2) + 5 * (VOpt.ce o2) ≤ 60 + (VOpt.pd o2) ∧ (VOpt.f7 o2) = (60 + (VOpt.pd o2)) - (6 * (VOpt.p o2) + 7 * (VOpt.ry o2) + 5 * (VOpt.ce o2))))
    (b3 : (2 * (VOpt.ry o3) ≤ 6 + (VOpt.ru o3) ∧ (VOpt.f1 o3) = (6 + (VOpt.ru o3)) - 2 * (VOpt.ry o3)) ∧
      (2 * (VOpt.ry o3) ≤ 6 + (VOpt.pd o3) ∧ (VOpt.f2 o3) = (6 + (VOpt.pd o3)) - 2 * (VOpt.ry o3)) ∧
      (4 * (VOpt.p o3) + 4 * (VOpt.ry o3) + 2 * (VOpt.ce o3) ≤ 34 + (VOpt.pd o3) ∧ (VOpt.f3 o3) = (34 + (VOpt.pd o3)) - (4 * (VOpt.p o3) + 4 * (VOpt.ry o3) + 2 * (VOpt.ce o3))) ∧
      (5 * (VOpt.p o3) + 6 * (VOpt.ry o3) + 4 * (VOpt.ce o3) ≤ 50 + (VOpt.pd o3) ∧ (VOpt.f4 o3) = (50 + (VOpt.pd o3)) - (5 * (VOpt.p o3) + 6 * (VOpt.ry o3) + 4 * (VOpt.ce o3))) ∧
      ((VOpt.p o3) + 2 * (VOpt.ry o3) + (VOpt.ce o3) ≤ 13 + (VOpt.nw o3) ∧ (VOpt.f5 o3) = (13 + (VOpt.nw o3)) - ((VOpt.p o3) + 2 * (VOpt.ry o3) + (VOpt.ce o3))) ∧
      ((VOpt.mt0 o3) + (VOpt.p o3) + (VOpt.ry o3) + (VOpt.ce o3) ≤ 14 ∧ (VOpt.f6 o3) = 14 - ((VOpt.mt0 o3) + (VOpt.p o3) + (VOpt.ry o3) + (VOpt.ce o3))) ∧
      (6 * (VOpt.p o3) + 7 * (VOpt.ry o3) + 5 * (VOpt.ce o3) ≤ 60 + (VOpt.pd o3) ∧ (VOpt.f7 o3) = (60 + (VOpt.pd o3)) - (6 * (VOpt.p o3) + 7 * (VOpt.ry o3) + 5 * (VOpt.ce o3))))
    (b4 : (2 * (VOpt.ry o4) ≤ 6 + (VOpt.ru o4) ∧ (VOpt.f1 o4) = (6 + (VOpt.ru o4)) - 2 * (VOpt.ry o4)) ∧
      (2 * (VOpt.ry o4) ≤ 6 + (VOpt.pd o4) ∧ (VOpt.f2 o4) = (6 + (VOpt.pd o4)) - 2 * (VOpt.ry o4)) ∧
      (4 * (VOpt.p o4) + 4 * (VOpt.ry o4) + 2 * (VOpt.ce o4) ≤ 34 + (VOpt.pd o4) ∧ (VOpt.f3 o4) = (34 + (VOpt.pd o4)) - (4 * (VOpt.p o4) + 4 * (VOpt.ry o4) + 2 * (VOpt.ce o4))) ∧
      (5 * (VOpt.p o4) + 6 * (VOpt.ry o4) + 4 * (VOpt.ce o4) ≤ 50 + (VOpt.pd o4) ∧ (VOpt.f4 o4) = (50 + (VOpt.pd o4)) - (5 * (VOpt.p o4) + 6 * (VOpt.ry o4) + 4 * (VOpt.ce o4))) ∧
      ((VOpt.p o4) + 2 * (VOpt.ry o4) + (VOpt.ce o4) ≤ 13 + (VOpt.nw o4) ∧ (VOpt.f5 o4) = (13 + (VOpt.nw o4)) - ((VOpt.p o4) + 2 * (VOpt.ry o4) + (VOpt.ce o4))) ∧
      ((VOpt.mt0 o4) + (VOpt.p o4) + (VOpt.ry o4) + (VOpt.ce o4) ≤ 14 ∧ (VOpt.f6 o4) = 14 - ((VOpt.mt0 o4) + (VOpt.p o4) + (VOpt.ry o4) + (VOpt.ce o4))) ∧
      (6 * (VOpt.p o4) + 7 * (VOpt.ry o4) + 5 * (VOpt.ce o4) ≤ 60 + (VOpt.pd o4) ∧ (VOpt.f7 o4) = (60 + (VOpt.pd o4)) - (6 * (VOpt.p o4) + 7 * (VOpt.ry o4) + 5 * (VOpt.ce o4))))
    (hry0 : (VOpt.ry o0) ≤ 3) (hry1 : (VOpt.ry o1) ≤ 3) (hry2 : (VOpt.ry o2) ≤ 3) (hry3 : (VOpt.ry o3) ≤ 3) (hry4 : (VOpt.ry o4) ≤ 3) :
    let P := (VOpt.p o0) + (VOpt.p o1) + (VOpt.p o2) + (VOpt.p o3) + (VOpt.p o4)
    let pdA := (VOpt.pd o0) + (VOpt.pd o1) + (VOpt.pd o2) + (VOpt.pd o3) + (VOpt.pd o4)
    let ruA := (VOpt.ru o0) + (VOpt.ru o1) + (VOpt.ru o2) + (VOpt.ru o3) + (VOpt.ru o4)
    let eRYW := (VOpt.nw o0) + (VOpt.nw o1) + (VOpt.nw o2) + (VOpt.nw o3) + (VOpt.nw o4)
    let sumMt0 := (VOpt.mt0 o0) + (VOpt.mt0 o1) + (VOpt.mt0 o2) + (VOpt.mt0 o3) + (VOpt.mt0 o4)
    let ry := (VOpt.ry o0) + (VOpt.ry o1) + (VOpt.ry o2) + (VOpt.ry o3) + (VOpt.ry o4)
    let ce := (VOpt.ce o0) + (VOpt.ce o1) + (VOpt.ce o2) + (VOpt.ce o3) + (VOpt.ce o4)
    ((VOpt.f1 o0) + (VOpt.f1 o1) + (VOpt.f1 o2) + (VOpt.f1 o3) + (VOpt.f1 o4) = 30 + ruA - 2 * ry) ∧
    ((VOpt.f2 o0) + (VOpt.f2 o1) + (VOpt.f2 o2) + (VOpt.f2 o3) + (VOpt.f2 o4) = 30 + pdA - 2 * ry) ∧
    ((VOpt.f3 o0) + (VOpt.f3 o1) + (VOpt.f3 o2) + (VOpt.f3 o3) + (VOpt.f3 o4) = 170 + pdA - 4 * P - 4 * ry - 2 * ce) ∧
    ((VOpt.f4 o0) + (VOpt.f4 o1) + (VOpt.f4 o2) + (VOpt.f4 o3) + (VOpt.f4 o4) = 250 + pdA - 5 * P - 6 * ry - 4 * ce) ∧
    ((VOpt.f5 o0) + (VOpt.f5 o1) + (VOpt.f5 o2) + (VOpt.f5 o3) + (VOpt.f5 o4) = 65 + eRYW - P - 2 * ry - ce) ∧
    ((VOpt.f6 o0) + (VOpt.f6 o1) + (VOpt.f6 o2) + (VOpt.f6 o3) + (VOpt.f6 o4) = 70 - (sumMt0 + P + ry + ce)) ∧
    ((VOpt.f7 o0) + (VOpt.f7 o1) + (VOpt.f7 o2) + (VOpt.f7 o3) + (VOpt.f7 o4) = 300 + pdA - 6 * P - 7 * ry - 5 * ce) ∧
    4 * P + 4 * ry + 2 * ce ≤ 170 + pdA ∧
    5 * P + 6 * ry + 4 * ce ≤ 250 + pdA ∧
    P + 2 * ry + ce ≤ 65 + eRYW ∧
    sumMt0 + P + ry + ce ≤ 70 ∧
    6 * P + 7 * ry + 5 * ce ≤ 300 + pdA ∧
    2 * ry ≤ 30 := by
  dsimp only
  refine ⟨by rw [b0.1.2, b1.1.2, b2.1.2, b3.1.2, b4.1.2, sum5_sub b0.1.1 b1.1.1 b2.1.1 b3.1.1 b4.1.1]; congr 1 <;> (clear * -; omega),
    by rw [b0.2.1.2, b1.2.1.2, b2.2.1.2, b3.2.1.2, b4.2.1.2, sum5_sub b0.2.1.1 b1.2.1.1 b2.2.1.1 b3.2.1.1 b4.2.1.1]; congr 1 <;> (clear * -; omega),
    by rw [b0.2.2.1.2, b1.2.2.1.2, b2.2.2.1.2, b3.2.2.1.2, b4.2.2.1.2, sum5_sub b0.2.2.1.1 b1.2.2.1.1 b2.2.2.1.1 b3.2.2.1.1 b4.2.2.1.1, Nat.sub_sub, Nat.sub_sub]; congr 1 <;> (clear * -; omega),
    by rw [b0.2.2.2.1.2, b1.2.2.2.1.2, b2.2.2.2.1.2, b3.2.2.2.1.2, b4.2.2.2.1.2, sum5_sub b0.2.2.2.1.1 b1.2.2.2.1.1 b2.2.2.2.1.1 b3.2.2.2.1.1 b4.2.2.2.1.1, Nat.sub_sub, Nat.sub_sub]; congr 1 <;> (clear * -; omega),
    by rw [b0.2.2.2.2.1.2, b1.2.2.2.2.1.2, b2.2.2.2.2.1.2, b3.2.2.2.2.1.2, b4.2.2.2.2.1.2, sum5_sub b0.2.2.2.2.1.1 b1.2.2.2.2.1.1 b2.2.2.2.2.1.1 b3.2.2.2.2.1.1 b4.2.2.2.2.1.1, Nat.sub_sub, Nat.sub_sub]; congr 1 <;> (clear * -; omega),
    by rw [b0.2.2.2.2.2.1.2, b1.2.2.2.2.2.1.2, b2.2.2.2.2.2.1.2, b3.2.2.2.2.2.1.2, b4.2.2.2.2.2.1.2, sum5_sub b0.2.2.2.2.2.1.1 b1.2.2.2.2.2.1.1 b2.2.2.2.2.2.1.1 b3.2.2.2.2.2.1.1 b4.2.2.2.2.2.1.1]; congr 1 <;> (clear * -; omega),
    by rw [b0.2.2.2.2.2.2.2, b1.2.2.2.2.2.2.2, b2.2.2.2.2.2.2.2, b3.2.2.2.2.2.2.2, b4.2.2.2.2.2.2.2, sum5_sub b0.2.2.2.2.2.2.1 b1.2.2.2.2.2.2.1 b2.2.2.2.2.2.2.1 b3.2.2.2.2.2.2.1 b4.2.2.2.2.2.2.1, Nat.sub_sub, Nat.sub_sub]; congr 1 <;> (clear * -; omega),
    by have a0 := b0.2.2.1.1; have a1 := b1.2.2.1.1; have a2 := b2.2.2.1.1; have a3 := b3.2.2.1.1; have a4 := b4.2.2.1.1; clear * - a0 a1 a2 a3 a4; omega,
    by have a0 := b0.2.2.2.1.1; have a1 := b1.2.2.2.1.1; have a2 := b2.2.2.2.1.1; have a3 := b3.2.2.2.1.1; have a4 := b4.2.2.2.1.1; clear * - a0 a1 a2 a3 a4; omega,
    by have a0 := b0.2.2.2.2.1.1; have a1 := b1.2.2.2.2.1.1; have a2 := b2.2.2.2.2.1.1; have a3 := b3.2.2.2.2.1.1; have a4 := b4.2.2.2.2.1.1; clear * - a0 a1 a2 a3 a4; omega,
    by have a0 := b0.2.2.2.2.2.1.1; have a1 := b1.2.2.2.2.2.1.1; have a2 := b2.2.2.2.2.2.1.1; have a3 := b3.2.2.2.2.2.1.1; have a4 := b4.2.2.2.2.2.1.1; clear * - a0 a1 a2 a3 a4; omega,
    by have a0 := b0.2.2.2.2.2.2.1; have a1 := b1.2.2.2.2.2.2.1; have a2 := b2.2.2.2.2.2.2.1; have a3 := b3.2.2.2.2.2.2.1; have a4 := b4.2.2.2.2.2.2.1; clear * - a0 a1 a2 a3 a4; omega,
    by clear * - hry0 hry1 hry2 hry3 hry4; omega⟩

private lemma le_add_mid3 {a x b c d : Nat} : a + b + c + d ≤ a + x + b + c + d := by omega
private lemma max_add_le_of {a b c m : Nat} (h : max (a + b) c ≤ m) : max a c ≤ m :=
  max_le (le_trans (Nat.le_add_right a b) (le_trans (le_max_left _ _) h)) (le_trans (le_max_right _ _) h)
private lemma v5_ru_bound {a x y z m : Nat} (h : a + 2 * x + 2 * (y - (z + x)) ≤ m) :
    a + 2 * (y - z) ≤ m := by omega
private lemma v5_sp_bound {a e0 e1 x y z s P eAY m : Nat} (he : e0 ≤ e1) (hs : P + 2 * eAY ≤ s)
    (h : a + e1 + 2 * x + 2 * (y - (z + x)) + (s - P) ≤ m) :
    a + e0 + 2 * (y - z) + 2 * eAY ≤ m := by omega
private lemma v5_ery_bound {e x y z t cov lim cap : Nat} (hx : x ≤ cap)
    (h : e + x + 2 * (y - (z + x)) + t + cov ≤ lim) :
    e + 2 * (y - z) + t + cov ≤ lim + cap := by omega
private lemma sub_max_add_le {a b c d : Nat} : max a c - d ≤ max (a + b) c - d :=
  Nat.sub_le_sub_right (max_le (le_trans (Nat.le_add_right a b) (le_max_left _ _)) (le_max_right _ _)) d
private lemma hru_mono_v5 {c0 c1 r e0 e1 x n0 n1 : Nat} (hc : c0 ≤ c1) (he : e0 ≤ e1) (hn : n0 ≤ n1)
    (h : 39 + c1 + r + e1 + 2 * x + 2 * n1 ≤ 100) : 39 + c0 + e0 + r + 2 * x + 2 * n0 ≤ 100 := by omega
private lemma hery_mono_v5 {e x n0 n1 t c0 c1 lim : Nat} (hn : n0 ≤ n1) (hc : c0 ≤ c1)
    (h : e + x + 2 * n1 + t + c1 ≤ lim) : e + x + 2 * n0 + t + c0 ≤ lim := by omega
private lemma htbl_mono_v5 {c n0 n1 e t0 t1 : Nat} (hn : n0 ≤ n1) (ht : t0 ≤ t1)
    (h : c + n1 + e + t1 ≤ 15) : c + n0 + e + t0 ≤ 15 := by omega
private lemma hery_drop_t2 {e x n t t2 cov lim : Nat} (h : e + x + 2 * n + (t + t2) + max cov (t + t2) ≤ lim) :
    e + x + 2 * n + t + cov ≤ lim := by
  have := Nat.le_max_left cov (t + t2); omega
private lemma htbl_drop_c2 {c2B c2E nd eAY t1 t2 : Nat} (ht : t2 ≤ t1) (h : c2B + c2E + nd + eAY + t1 ≤ 15) :
    c2B + nd + eAY + t2 ≤ 15 := by omega

set_option maxHeartbeats 1600000 in
private lemma checkUNy_extract (hDp : DpNyOk) (hTp : Tbl4POk) {m0 m1 m2 ew badE bm p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 pdA ruA P eRYW nY5 csz2 : Nat}
    (hp0 : p0 ≤ 4) (hp1 : p1 ≤ 4) (hp2 : p2 ≤ 4) (hp3 : p3 ≤ 4) (hp4 : p4 ≤ 4)
    (hP_eq : P = p0 + p1 + p2 + p3 + p4) (hP15 : P ≤ 15) (hn2 : 2 ≤ nY5) (hn3 : nY5 ≤ 3)
    (hcsz : csz2 ≤ 7)
    (hU : checkUNy m0 m1 m2 ew badE bm p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 pdA ruA P eRYW nY5 csz2 = true) :
    ∃ u0 u1 u2 u3 u4 ex eAY,
      u0 ≤ 7 ∧ u1 ≤ 7 ∧ u2 ≤ 7 ∧ u3 ≤ 7 ∧ u4 ≤ 7 ∧
      sub3 (buW m0 m1 m2 0) u0 = true ∧ sub3 (buW m0 m1 m2 1) u1 = true ∧
      sub3 (buW m0 m1 m2 2) u2 = true ∧ sub3 (buW m0 m1 m2 3) u3 = true ∧ sub3 (buW m0 m1 m2 4) u4 = true ∧
      pop3 u0 + max (mf0W bm 0) p0 ≤ min 7 (min (4 + pop3 u0) ((11 - r0 - qdW m0 m1 m2 0 + maxAcW (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) r0) / 2)) ∧
      pop3 u1 + max (mf0W bm 1) p1 ≤ min 7 (min (4 + pop3 u1) ((11 - r1 - qdW m0 m1 m2 1 + maxAcW (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) r1) / 2)) ∧
      pop3 u2 + max (mf0W bm 2) p2 ≤ min 7 (min (4 + pop3 u2) ((11 - r2 - qdW m0 m1 m2 2 + maxAcW (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) r2) / 2)) ∧
      pop3 u3 + p3 ≤ min 7 (min (4 + pop3 u3) ((11 - r3 - 2 - qdW m0 m1 m2 3 + maxAcW (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) r3) / 2)) ∧
      pop3 u4 + p4 ≤ min 7 (min (4 + pop3 u4) ((11 - r4 - 2 - qdW m0 m1 m2 4 + maxAcW (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) r4) / 2)) ∧
      (bit ew 0 = true → or3 u0 u1 = 7) ∧ (bit ew 1 = true → or3 u0 u2 = 7) ∧
      (bit ew 2 = true → or3 u0 u3 = 7) ∧ (bit ew 3 = true → or3 u0 u4 = 7) ∧
      (bit ew 4 = true → or3 u1 u2 = 7) ∧ (bit ew 5 = true → or3 u1 u3 = 7) ∧
      (bit ew 6 = true → or3 u1 u4 = 7) ∧ (bit ew 7 = true → or3 u2 u3 = 7) ∧
      (bit ew 8 = true → or3 u2 u4 = 7) ∧
      let covB := covBaseNy m0 m1 m2 bm ((r0 - degW ew 0) + if r0 == 5 then p0 else 0)
        ((r1 - degW ew 1) + if r1 == 5 then p1 else 0) ((r2 - degW ew 2) + if r2 == 5 then p2 else 0)
        ((r3 - degW ew 3) + if r3 == 5 then p3 else 0) ((r4 - degW ew 4) + if r4 == 5 then p4 else 0)
        u0 u1 u2 u3 u4
      let ry5p :=
        (if 0 < p0 && canY5U bm u0 then min nY5 (r0 - degW ew 0) else 0) +
        (if 0 < p1 && canY5U bm u1 then min nY5 (r1 - degW ew 1) else 0) +
        (if 0 < p2 && canY5U bm u2 then min nY5 (r2 - degW ew 2) else 0) +
        (if 0 < p3 && canY5U bm u3 then min nY5 (r3 - degW ew 3) else 0) +
        (if 0 < p4 && canY5U bm u4 then min nY5 (r4 - degW ew 4) else 0)
      let capE :=
        (if p0 == 0 && canY5U bm u0 then min nY5 (maxExUW (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) (degW ew 0) 1 (mf0W bm 0) p0 u0) else 0) +
        (if p1 == 0 && canY5U bm u1 then min nY5 (maxExUW (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) (degW ew 1) 1 (mf0W bm 1) p1 u1) else 0) +
        (if p2 == 0 && canY5U bm u2 then min nY5 (maxExUW (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) (degW ew 2) 1 (mf0W bm 2) p2 u2) else 0) +
        (if p3 == 0 && canY5U bm u3 then min nY5 (maxExUW (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) (degW ew 3) 0 0 p3 u3) else 0) +
        (if p4 == 0 && canY5U bm u4 then min nY5 (maxExUW (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) (degW ew 4) 0 0 p4 u4) else 0)
      let sumMt2 :=
        min (4 - p0) ((11 - r0 - qdW m0 m1 m2 0 - pop3 u0 - tdW m0 m1 m2 0 - p0) / 2) +
        min (4 - p1) ((11 - r1 - qdW m0 m1 m2 1 - pop3 u1 - tdW m0 m1 m2 1 - p1) / 2) +
        min (4 - p2) ((11 - r2 - qdW m0 m1 m2 2 - pop3 u2 - tdW m0 m1 m2 2 - p2) / 2) +
        min (4 - p3) ((11 - r3 - 2 - qdW m0 m1 m2 3 - pop3 u3 - tdW m0 m1 m2 3 - p3) / 2) +
        min (4 - p4) ((11 - r4 - 2 - qdW m0 m1 m2 4 - pop3 u4 - tdW m0 m1 m2 4 - p4) / 2)
      let exRu := (pop3 u0 - pop3 (buW m0 m1 m2 0)) + (pop3 u1 - pop3 (buW m0 m1 m2 1)) +
        (pop3 u2 - pop3 (buW m0 m1 m2 2)) + (pop3 u3 - pop3 (buW m0 m1 m2 3)) + (pop3 u4 - pop3 (buW m0 m1 m2 4))
      let nd := 4 * nY5 - (ry5p + ex)
      let sumAcY := max (P + 2 * eAY) ((if bm == 0 then 2 else 4) * nY5 + 2 * ((nd + 2) / 3) + nd)
      let sp0 := 15 + pdA + 2 * ex + 2 * nd + (sumAcY - P)
      let mR0 := min (min 12 ((120 - sp0) / 6) - 3) (min ((24 - P - 2 * eAY + sumMt2) / 3) 12)
      covB ≤ 18 - 2 * nY5 ∧ ex ≤ capE ∧ ex ≤ (57 - pdA) / 2 ∧ nd ≤ nY5 * (6 - nY5) ∧
      (nY5 + 1) / 2 ≤ eAY ∧ eAY ≤ c2 nY5 ∧
      sp0 ≤ 72 ∧ 39 + covB + ruA + exRu + 2 * ex + 2 * nd ≤ 100 ∧
      eRYW + ex + 2 * nd + ((3 - pop5 m0) + (3 - pop5 m1) + (3 - pop5 m2)) + covB ≤ 12 + P + 2 * eAY ∧
      4 ≤ mR0 ∧ c2 (3 - pop5 m0) + c2 (3 - pop5 m1) + c2 (3 - pop5 m2) + nd + eAY + tbl4Ny P eAY mR0 ≤ 15 ∧
      checkUNyV5 m0 m1 m2 ew badE bm p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 pdA ruA P eRYW nY5 eAY = true := by
  unfold checkUNy at hU
  obtain ⟨u0, _, hu0_7, hU⟩ := anyRange_exists hU
  obtain ⟨hs0_f, hU⟩ := if_false_eq_true_elim hU
  have hs0 : sub3 (buW m0 m1 m2 0) u0 = true := by simpa using hs0_f
  obtain ⟨hc0_f, hU⟩ := if_false_eq_true_elim hU
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at hc0_f
  obtain ⟨u1, _, hu1_7, hU⟩ := anyRange_exists hU
  obtain ⟨hs1_f, hU⟩ := if_false_eq_true_elim hU
  have hs1 : sub3 (buW m0 m1 m2 1) u1 = true := by simpa using hs1_f
  obtain ⟨hc1_f, hU⟩ := if_false_eq_true_elim hU
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at hc1_f
  obtain ⟨he01_f, hU⟩ := if_false_eq_true_elim hU
  have he01 : bit ew 0 = true → or3 u0 u1 = 7 := fun hb => by
    simp only [hb, Bool.true_and, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at he01_f; exact he01_f.1
  obtain ⟨u2, _, hu2_7, hU⟩ := anyRange_exists hU
  obtain ⟨hs2_f, hU⟩ := if_false_eq_true_elim hU
  have hs2 : sub3 (buW m0 m1 m2 2) u2 = true := by simpa using hs2_f
  obtain ⟨hc2_f, hU⟩ := if_false_eq_true_elim hU
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at hc2_f
  obtain ⟨he2_f, hU⟩ := if_false_eq_true_elim hU
  have he02 : bit ew 1 = true → or3 u0 u2 = 7 := fun hb => by
    simp only [hb, Bool.true_and, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at he2_f; exact he2_f.1.1
  have he12 : bit ew 4 = true → or3 u1 u2 = 7 := fun hb => by
    simp only [hb, Bool.true_and, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at he2_f; exact he2_f.2.1
  obtain ⟨u3, _, hu3_7, hU⟩ := anyRange_exists hU
  obtain ⟨hs3_f, hU⟩ := if_false_eq_true_elim hU
  have hs3 : sub3 (buW m0 m1 m2 3) u3 = true := by simpa using hs3_f
  obtain ⟨hc3_f, hU⟩ := if_false_eq_true_elim hU
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at hc3_f
  obtain ⟨he3_f, hU⟩ := if_false_eq_true_elim hU
  have he03 : bit ew 2 = true → or3 u0 u3 = 7 := fun hb => by
    simp only [hb, Bool.true_and, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at he3_f; exact he3_f.1.1.1
  have he13 : bit ew 5 = true → or3 u1 u3 = 7 := fun hb => by
    simp only [hb, Bool.true_and, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at he3_f; exact he3_f.1.2.1
  have he23 : bit ew 7 = true → or3 u2 u3 = 7 := fun hb => by
    simp only [hb, Bool.true_and, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at he3_f; exact he3_f.2.1
  obtain ⟨u4, _, hu4_7, hU⟩ := anyRange_exists hU
  obtain ⟨hs4_f, hU⟩ := if_false_eq_true_elim hU
  have hs4 : sub3 (buW m0 m1 m2 4) u4 = true := by simpa using hs4_f
  obtain ⟨hc4_f, hU⟩ := if_false_eq_true_elim hU
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at hc4_f
  obtain ⟨he4_f, hU⟩ := if_false_eq_true_elim hU
  have he04 : bit ew 3 = true → or3 u0 u4 = 7 := fun hb => by
    simp only [hb, Bool.true_and, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at he4_f; exact he4_f.1.1.1
  have he14 : bit ew 6 = true → or3 u1 u4 = 7 := fun hb => by
    simp only [hb, Bool.true_and, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at he4_f; exact he4_f.1.2.1
  have he24 : bit ew 8 = true → or3 u2 u4 = 7 := fun hb => by
    simp only [hb, Bool.true_and, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at he4_f; exact he4_f.2.1
  obtain ⟨hcov_f, hU⟩ := if_prop_false_eq_true_elim hU
  rw [not_lt] at hcov_f
  obtain ⟨ex, _, hex_hi, hU⟩ := anyRange_exists hU
  obtain ⟨hnd_f, hU⟩ := if_prop_false_eq_true_elim hU
  rw [not_lt] at hnd_f
  obtain ⟨eAY, heLo, heHi, hU⟩ := anyRange_exists hU
  obtain ⟨hsp_f, hU⟩ := if_false_eq_true_elim hU
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at hsp_f
  obtain ⟨hery_f, hU⟩ := if_prop_false_eq_true_elim hU
  rw [not_lt] at hery_f
  obtain ⟨hmR_f, hU⟩ := if_prop_false_eq_true_elim hU
  rw [not_lt] at hmR_f
  obtain ⟨huC2_f, hEX⟩ := if_false_eq_true_elim hU
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at huC2_f
  have he1 : 1 ≤ eAY := by clear * - hn2 heLo; omega
  have he3 : eAY ≤ 3 := by
    have hc2 : c2 nY5 ≤ 3 := by clear * - hn2 hn3; interval_cases nY5 <;> decide
    clear * - heHi hc2; omega
  refine ⟨u0, u1, u2, u3, u4, ex, eAY, hu0_7, hu1_7, hu2_7, hu3_7, hu4_7,
    hs0, hs1, hs2, hs3, hs4, hc0_f.1.2, hc1_f.1.2, hc2_f.1.2, hc3_f.1.2, hc4_f.1.2,
    he01, he02, he03, he04, he12, he13, he14, he23, he24, ?_⟩
  set covB := covBaseNy m0 m1 m2 bm ((r0 - degW ew 0) + if r0 == 5 then p0 else 0)
    ((r1 - degW ew 1) + if r1 == 5 then p1 else 0) ((r2 - degW ew 2) + if r2 == 5 then p2 else 0)
    ((r3 - degW ew 3) + if r3 == 5 then p3 else 0) ((r4 - degW ew 4) + if r4 == 5 then p4 else 0)
    u0 u1 u2 u3 u4
  set ry5p :=
    (if 0 < p0 && canY5U bm u0 then min nY5 (r0 - degW ew 0) else 0) +
    (if 0 < p1 && canY5U bm u1 then min nY5 (r1 - degW ew 1) else 0) +
    (if 0 < p2 && canY5U bm u2 then min nY5 (r2 - degW ew 2) else 0) +
    (if 0 < p3 && canY5U bm u3 then min nY5 (r3 - degW ew 3) else 0) +
    (if 0 < p4 && canY5U bm u4 then min nY5 (r4 - degW ew 4) else 0)
  set sumMt2 :=
    min (4 - p0) ((11 - r0 - qdW m0 m1 m2 0 - pop3 u0 - tdW m0 m1 m2 0 - p0) / 2) +
    min (4 - p1) ((11 - r1 - qdW m0 m1 m2 1 - pop3 u1 - tdW m0 m1 m2 1 - p1) / 2) +
    min (4 - p2) ((11 - r2 - qdW m0 m1 m2 2 - pop3 u2 - tdW m0 m1 m2 2 - p2) / 2) +
    min (4 - p3) ((11 - r3 - 2 - qdW m0 m1 m2 3 - pop3 u3 - tdW m0 m1 m2 3 - p3) / 2) +
    min (4 - p4) ((11 - r4 - 2 - qdW m0 m1 m2 4 - pop3 u4 - tdW m0 m1 m2 4 - p4) / 2)
  set exRu := (pop3 u0 - pop3 (buW m0 m1 m2 0)) + (pop3 u1 - pop3 (buW m0 m1 m2 1)) +
    (pop3 u2 - pop3 (buW m0 m1 m2 2)) + (pop3 u3 - pop3 (buW m0 m1 m2 3)) + (pop3 u4 - pop3 (buW m0 m1 m2 4))
  set nd := 4 * nY5 - (ry5p + ex)
  set sumAcY := max (P + 2 * eAY) ((if bm == 0 then 2 else 4) * nY5 + 2 * ((nd + 2) / 3) + nd)
  set sp0 := 15 + pdA + 2 * ex + 2 * nd + (sumAcY - P)
  set mR0 := min (min 12 ((120 - sp0) / 6) - 3) (min ((24 - P - 2 * eAY + sumMt2) / 3) 12)
  have hle_mR : min (min 12 ((120 - (15 + pdA +
      ((max (1 + p0 + pop3 (diff3 (diff3 u0 (buW m0 m1 m2 0)) csz2)) (2 * (pop3 u0 + max (mf0W bm 0) p0) + r0 + qdW m0 m1 m2 0 - 11) - baseNaW 0 (qdW m0 m1 m2 0) (buW m0 m1 m2 0) 1 (mf0W bm 0) p0 r0) +
       (max (1 + p1 + pop3 (diff3 (diff3 u1 (buW m0 m1 m2 1)) csz2)) (2 * (pop3 u1 + max (mf0W bm 1) p1) + r1 + qdW m0 m1 m2 1 - 11) - baseNaW 0 (qdW m0 m1 m2 1) (buW m0 m1 m2 1) 1 (mf0W bm 1) p1 r1) +
       (max (1 + p2 + pop3 (diff3 (diff3 u2 (buW m0 m1 m2 2)) csz2)) (2 * (pop3 u2 + max (mf0W bm 2) p2) + r2 + qdW m0 m1 m2 2 - 11) - baseNaW 0 (qdW m0 m1 m2 2) (buW m0 m1 m2 2) 1 (mf0W bm 2) p2 r2) +
       (max (p3 + pop3 (diff3 (diff3 u3 (buW m0 m1 m2 3)) csz2)) (2 * (pop3 u3 + p3) + r3 + 2 + qdW m0 m1 m2 3 - 11) - baseNaW 1 (qdW m0 m1 m2 3) (buW m0 m1 m2 3) 0 0 p3 r3) +
       (max (p4 + pop3 (diff3 (diff3 u4 (buW m0 m1 m2 4)) csz2)) (2 * (pop3 u4 + p4) + r4 + 2 + qdW m0 m1 m2 4 - 11) - baseNaW 1 (qdW m0 m1 m2 4) (buW m0 m1 m2 4) 0 0 p4 r4)) +
      2 * ex + 2 * nd + (sumAcY - P))) / 6) - 3 - pop3 csz2)
      (min ((24 - P - 2 * eAY + sumMt2) / 3) 12) ≤ mR0 := by
    exact mR_mono_full (le_add_mid3 (a := 15 + pdA)) le_rfl
  have hsp0 : sp0 ≤ 72 := le_trans (le_add_mid3 (a := 15 + pdA)) hsp_f.1
  have hru0 : 39 + covB + ruA + exRu + 2 * ex + 2 * nd ≤ 100 := by
    have h1 : 39 + covB + ruA + exRu + 2 * ex + 2 * nd = 39 + covB + ruA + exRu + 2 * ex + 2 * nd := rfl
    exact hsp_f.2
  have hery0 : eRYW + ex + 2 * nd + ((3 - pop5 m0) + (3 - pop5 m1) + (3 - pop5 m2)) + covB ≤ 12 + P + 2 * eAY :=
    hery_drop_t2 hery_f
  have htbl0 : c2 (3 - pop5 m0) + c2 (3 - pop5 m1) + c2 (3 - pop5 m2) + nd + eAY + tbl4Ny P eAY mR0 ≤ 15 :=
    htbl_drop_c2 (tbl4Ny_mono hDp (Nat.le_succ_of_le hP15) he3 hle_mR (le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _))) huC2_f.1
  have hUV5 : checkUNyV5 m0 m1 m2 ew badE bm p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 pdA ruA P eRYW nY5 eAY = true := by
    have hEX5 := checkExactR_imp_V5 hTp hp0 hp1 hp2 hp3 hp4 (hP_eq ▸ hP15) hn3 he1 he3 hEX
    unfold checkUNyV5
    refine anyRange_eq_true (Nat.zero_le u0) hu0_7 ?_
    refine if_bool_false_eq_true_of hs0_f ?_
    refine if_bool_false_eq_true_of (or3_false (blt_false_of_le (by rw [maxN_eq, maxN_eq]; exact max_add_le_of hc0_f.1.1)) (blt_false_of_le (by rw [minN_eq, minN_eq, maxN_eq]; exact hc0_f.1.2)) (blt_false_of_le hc0_f.2)) ?_
    refine anyRange_eq_true (Nat.zero_le u1) hu1_7 ?_
    refine if_bool_false_eq_true_of hs1_f ?_
    refine if_bool_false_eq_true_of (or3_false (blt_false_of_le (by rw [maxN_eq, maxN_eq]; exact max_add_le_of hc1_f.1.1)) (blt_false_of_le (by rw [minN_eq, minN_eq, maxN_eq]; exact hc1_f.1.2)) (blt_false_of_le hc1_f.2)) ?_
    refine if_bool_false_eq_true_of (by simp only [minN_eq, blt_eq_decide]; exact he01_f) ?_
    refine anyRange_eq_true (Nat.zero_le u2) hu2_7 ?_
    refine if_bool_false_eq_true_of hs2_f ?_
    refine if_bool_false_eq_true_of (or3_false (blt_false_of_le (by rw [maxN_eq, maxN_eq]; exact max_add_le_of hc2_f.1.1)) (blt_false_of_le (by rw [minN_eq, minN_eq, maxN_eq]; exact hc2_f.1.2)) (blt_false_of_le hc2_f.2)) ?_
    refine if_bool_false_eq_true_of (by simp only [minN_eq, blt_eq_decide]; exact he2_f) ?_
    refine anyRange_eq_true (Nat.zero_le u3) hu3_7 ?_
    refine if_bool_false_eq_true_of hs3_f ?_
    refine if_bool_false_eq_true_of (or3_false (blt_false_of_le (by rw [maxN_eq]; exact max_add_le_of hc3_f.1.1)) (blt_false_of_le (by rw [minN_eq, minN_eq]; exact hc3_f.1.2)) (blt_false_of_le hc3_f.2)) ?_
    refine if_bool_false_eq_true_of (by simp only [minN_eq, blt_eq_decide]; exact he3_f) ?_
    refine anyRange_eq_true (Nat.zero_le u4) hu4_7 ?_
    refine if_bool_false_eq_true_of hs4_f ?_
    refine if_bool_false_eq_true_of (or3_false (blt_false_of_le (by rw [maxN_eq]; exact max_add_le_of hc4_f.1.1)) (blt_false_of_le (by rw [minN_eq, minN_eq]; exact hc4_f.1.2)) (blt_false_of_le hc4_f.2)) ?_
    refine if_bool_false_eq_true_of (by simp only [minN_eq, blt_eq_decide]; exact he4_f) ?_
    refine if_bool_false_eq_true_of (blt_false_of_le hcov_f) ?_
    refine if_bool_false_eq_true_of (blt_false_of_le (by simp only [blt_eq_decide, minN_eq]; exact v5_ru_bound hsp_f.2)) ?_
    refine if_bool_false_eq_true_of (blt_false_of_le (by
      simp only [blt_eq_decide, minN_eq, maxN_eq]
      have hexPd :
          (max (1 + p0) (2 * (pop3 u0 + max (mf0W bm 0) p0) + r0 + qdW m0 m1 m2 0 - 11) - baseNaW 0 (qdW m0 m1 m2 0) (buW m0 m1 m2 0) 1 (mf0W bm 0) p0 r0) +
          (max (1 + p1) (2 * (pop3 u1 + max (mf0W bm 1) p1) + r1 + qdW m0 m1 m2 1 - 11) - baseNaW 0 (qdW m0 m1 m2 1) (buW m0 m1 m2 1) 1 (mf0W bm 1) p1 r1) +
          (max (1 + p2) (2 * (pop3 u2 + max (mf0W bm 2) p2) + r2 + qdW m0 m1 m2 2 - 11) - baseNaW 0 (qdW m0 m1 m2 2) (buW m0 m1 m2 2) 1 (mf0W bm 2) p2 r2) +
          (max p3 (2 * (pop3 u3 + p3) + r3 + 2 + qdW m0 m1 m2 3 - 11) - baseNaW 1 (qdW m0 m1 m2 3) (buW m0 m1 m2 3) 0 0 p3 r3) +
          (max p4 (2 * (pop3 u4 + p4) + r4 + 2 + qdW m0 m1 m2 4 - 11) - baseNaW 1 (qdW m0 m1 m2 4) (buW m0 m1 m2 4) 0 0 p4 r4) ≤
          (max (1 + p0 + pop3 (diff3 (diff3 u0 (buW m0 m1 m2 0)) csz2)) (2 * (pop3 u0 + max (mf0W bm 0) p0) + r0 + qdW m0 m1 m2 0 - 11) - baseNaW 0 (qdW m0 m1 m2 0) (buW m0 m1 m2 0) 1 (mf0W bm 0) p0 r0) +
          (max (1 + p1 + pop3 (diff3 (diff3 u1 (buW m0 m1 m2 1)) csz2)) (2 * (pop3 u1 + max (mf0W bm 1) p1) + r1 + qdW m0 m1 m2 1 - 11) - baseNaW 0 (qdW m0 m1 m2 1) (buW m0 m1 m2 1) 1 (mf0W bm 1) p1 r1) +
          (max (1 + p2 + pop3 (diff3 (diff3 u2 (buW m0 m1 m2 2)) csz2)) (2 * (pop3 u2 + max (mf0W bm 2) p2) + r2 + qdW m0 m1 m2 2 - 11) - baseNaW 0 (qdW m0 m1 m2 2) (buW m0 m1 m2 2) 1 (mf0W bm 2) p2 r2) +
          (max (p3 + pop3 (diff3 (diff3 u3 (buW m0 m1 m2 3)) csz2)) (2 * (pop3 u3 + p3) + r3 + 2 + qdW m0 m1 m2 3 - 11) - baseNaW 1 (qdW m0 m1 m2 3) (buW m0 m1 m2 3) 0 0 p3 r3) +
          (max (p4 + pop3 (diff3 (diff3 u4 (buW m0 m1 m2 4)) csz2)) (2 * (pop3 u4 + p4) + r4 + 2 + qdW m0 m1 m2 4 - 11) - baseNaW 1 (qdW m0 m1 m2 4) (buW m0 m1 m2 4) 0 0 p4 r4) :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add sub_max_add_le sub_max_add_le) sub_max_add_le) sub_max_add_le) sub_max_add_le
      exact v5_sp_bound hexPd (le_max_left _ _) hsp_f.1)) ?_
    refine if_bool_false_eq_true_of (blt_false_of_le (by simp only [blt_eq_decide, minN_eq]; exact v5_ery_bound (le_trans hex_hi (Nat.min_le_left _ _)) hery0)) ?_
    refine anyRange_eq_true (Nat.zero_le csz2) hcsz ?_
    refine if_bool_false_eq_true_of (or5_false
      (blt_false_of_le (by rw [maxN_eq, maxN_eq]; exact hc0_f.1.1))
      (blt_false_of_le (by rw [maxN_eq, maxN_eq]; exact hc1_f.1.1))
      (blt_false_of_le (by rw [maxN_eq, maxN_eq]; exact hc2_f.1.1))
      (blt_false_of_le (by rw [maxN_eq]; exact hc3_f.1.1))
      (blt_false_of_le (by rw [maxN_eq]; exact hc4_f.1.1))) ?_
    refine if_bool_false_eq_true_of (not_eq_false_of ?_) ?_
    · refine anyRange_eq_true (Nat.zero_le ex) (by simp only [minN_eq, maxN_eq]; exact hex_hi) ?_
      dsimp only
      refine if_bool_false_eq_true_of (blt_false_of_le (by simp only [blt_eq_decide, minN_eq]; exact hnd_f)) ?_
      refine if_bool_false_eq_true_of (by rw [blt_false_of_le (by simp only [blt_eq_decide, minN_eq, maxN_eq]; exact hsp_f.1), blt_false_of_le (by simp only [blt_eq_decide, minN_eq]; exact hsp_f.2)]; rfl) ?_
      refine if_bool_false_eq_true_of (blt_false_of_le (by simp only [blt_eq_decide, ble_eq_decide, minN_eq, maxN_eq, t2MinNy_eq]; exact hery_f)) ?_
      refine if_bool_false_eq_true_of (blt_false_of_le (by simp only [blt_eq_decide, minN_eq, maxN_eq]; exact hmR_f)) ?_
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]
      simp only [blt_eq_decide, ble_eq_decide, minN_eq, maxN_eq, t2MinNy_eq]
      exact ⟨huC2_f.1, huC2_f.2⟩
    simp only [ble_eq_decide, t2MinNy_eq]
    exact hEX5
  refine ⟨hcov_f, le_trans hex_hi (Nat.min_le_left _ _), by have h := le_trans hex_hi (Nat.min_le_right _ _); clear * - h; omega,
    hnd_f, heLo, heHi, hsp0, hru0, hery0, le_trans hmR_f hle_mR, htbl0, hUV5⟩

set_option maxHeartbeats 1200000 in
private lemma checkLeafNy_imp_V5 (hDp : DpNyOk) (hTp : Tbl4POk) {m0 m1 m2 ew badE bm p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 : Nat}
    (hp0 : p0 ≤ 4) (hp1 : p1 ≤ 4) (hp2 : p2 ≤ 4) (hp3 : p3 ≤ 4) (hp4 : p4 ≤ 4)
    (hcap0 : r0 ≤ capW (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0))
    (hcap1 : r1 ≤ capW (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1))
    (hcap2 : r2 ≤ capW (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2))
    (hcap3 : r3 ≤ capW (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3))
    (hcap4 : r4 ≤ capW (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4))
    (hleaf : checkLeafNy m0 m1 m2 ew badE bm p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 = true) :
    ∃ nY5 eAY, 2 ≤ nY5 ∧ nY5 ≤ 3 ∧ (nY5 + 1) / 2 ≤ eAY ∧ eAY ≤ c2 nY5 ∧
      let bu0 := buW m0 m1 m2 0; let bu1 := buW m0 m1 m2 1; let bu2 := buW m0 m1 m2 2
      let bu3 := buW m0 m1 m2 3; let bu4 := buW m0 m1 m2 4
      let td0 := tdW m0 m1 m2 0; let td1 := tdW m0 m1 m2 1; let td2 := tdW m0 m1 m2 2
      let td3 := tdW m0 m1 m2 3; let td4 := tdW m0 m1 m2 4
      let qd0 := qdW m0 m1 m2 0; let qd1 := qdW m0 m1 m2 1; let qd2 := qdW m0 m1 m2 2
      let qd3 := qdW m0 m1 m2 3; let qd4 := qdW m0 m1 m2 4
      let e0 := degW ew 0; let e1 := degW ew 1; let e2 := degW ew 2; let e3 := degW ew 3; let e4 := degW ew 4
      let o0 := mkVOpt td0 0 qd0 bu0 e0 1 (mf0W bm 0) nY5 p0 r0 (uhOf0 td0 0 qd0 r0)
      let o1 := mkVOpt td1 0 qd1 bu1 e1 1 (mf0W bm 1) nY5 p1 r1 (uhOf0 td1 0 qd1 r1)
      let o2 := mkVOpt td2 0 qd2 bu2 e2 1 (mf0W bm 2) nY5 p2 r2 (uhOf0 td2 0 qd2 r2)
      let o3 := mkVOpt td3 1 qd3 bu3 e3 0 0 nY5 p3 r3 (uhOf0 td3 1 qd3 r3)
      let o4 := mkVOpt td4 1 qd4 bu4 e4 0 0 nY5 p4 r4 (uhOf0 td4 1 qd4 r4)
      let ttMin := (3 - pop5 m0) + (3 - pop5 m1) + (3 - pop5 m2)
      let c2B := c2 (3 - pop5 m0) + c2 (3 - pop5 m1) + c2 (3 - pop5 m2)
      let covB0 := maxN (if bit bm 0 then 6 else 0) (3 - pop5 m0) +
                   maxN (if bit bm 1 then 6 else 0) (3 - pop5 m1) +
                   maxN (if bit bm 2 then 6 else 0) (3 - pop5 m2)
      let exRuMin := minExRu ew bu0 bu1 bu2 bu3 bu4
      let bmF := if bm == 0 then 2 else 4
      covB0 ≤ 18 - 2 * nY5 ∧
      p0 + p1 + p2 + p3 + p4 ≤ 15 ∧
      (VOpt.pd o0) + (VOpt.pd o1) + (VOpt.pd o2) + (VOpt.pd o3) + (VOpt.pd o4) ≤ 55 ∧
      (VOpt.f1 o0) + (VOpt.f1 o1) + (VOpt.f1 o2) + (VOpt.f1 o3) + (VOpt.f1 o4) ≤ 91 - covB0 - exRuMin - 8 * nY5 ∧
      (VOpt.f2 o0) + (VOpt.f2 o1) + (VOpt.f2 o2) + (VOpt.f2 o3) + (VOpt.f2 o4) ≤ 87 - 8 * nY5 - 2 * eAY ∧
      (VOpt.f3 o0) + (VOpt.f3 o1) + (VOpt.f3 o2) + (VOpt.f3 o3) + (VOpt.f3 o4) ≤ 191 + 4 * eAY - 2 * c2B - 16 * nY5 ∧
      (VOpt.f4 o0) + (VOpt.f4 o1) + (VOpt.f4 o2) + (VOpt.f4 o3) + (VOpt.f4 o4) ≤ 277 + 4 * eAY - 4 * c2B - 24 * nY5 ∧
      (VOpt.f5 o0) + (VOpt.f5 o1) + (VOpt.f5 o2) + (VOpt.f5 o3) + (VOpt.f5 o4) ≤ 77 + 2 * eAY - ttMin - covB0 - 8 * nY5 ∧
      (VOpt.f6 o0) + (VOpt.f6 o1) + (VOpt.f6 o2) + (VOpt.f6 o3) + (VOpt.f6 o4) ≤ 61 + eAY - 4 * nY5 - c2B ∧
      (VOpt.f7 o0) + (VOpt.f7 o1) + (VOpt.f7 o2) + (VOpt.f7 o3) + (VOpt.f7 o4) ≤ 327 + 6 * eAY - 4 * c2B - (28 + bmF) * nY5 ∧
      checkLeafNyV5 m0 m1 m2 ew badE bm ttMin c2B covB0 exRuMin nY5 eAY o0 o1 o2 o3 o4 = true := by
  unfold checkLeafNy at hleaf
  obtain ⟨h1_f, hleaf⟩ := if_false_eq_true_elim hleaf
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at h1_f
  obtain ⟨⟨hpd55, hru61⟩, hP15⟩ := h1_f
  obtain ⟨nY5, hn2, hn3, hny⟩ := anyRange_exists hleaf
  obtain ⟨_, hny⟩ := if_false_eq_true_elim hny
  obtain ⟨csz2, hcsz0, hcsz7, hU⟩ := anyRange_exists hny
  obtain ⟨u0, u1, u2, u3, u4, ex, eAY, hu0_7, hu1_7, hu2_7, hu3_7, hu4_7,
    hs0, hs1, hs2, hs3, hs4, hu0_uh, hu1_uh, hu2_uh, hu3_uh, hu4_uh,
    he01, he02, he03, he04, he12, he13, he14, he23, he24,
    hcov_b, hex_capE, hex_57, hnd_u_le, heLo, heHi, hsp_u, hru_u, hery_u, hmR_u, htbl_u, hUV5⟩ :=
    checkUNy_extract hDp hTp hp0 hp1 hp2 hp3 hp4 rfl hP15 hn2 hn3 hcsz7 hU
  have hexRu := minExRu_le (buW_le7 m0 m1 m2 0) (buW_le7 m0 m1 m2 1) (buW_le7 m0 m1 m2 2) (buW_le7 m0 m1 m2 3) (buW_le7 m0 m1 m2 4)
    hu0_7 hu1_7 hu2_7 hu3_7 hu4_7 hs0 hs1 hs2 hs3 hs4 he01 he02 he03 he04 he12 he13 he14 he23 he24
  have hcov0 := covB0_le_covBaseNy m0 m1 m2 bm ((r0 - degW ew 0) + if r0 == 5 then p0 else 0)
    ((r1 - degW ew 1) + if r1 == 5 then p1 else 0) ((r2 - degW ew 2) + if r2 == 5 then p2 else 0)
    ((r3 - degW ew 3) + if r3 == 5 then p3 else 0) ((r4 - degW ew 4) + if r4 == 5 then p4 else 0)
    u0 u1 u2 u3 u4
  have hry_le_v (td tdL qd r p mf u nw : Nat) (hcap : r ≤ capW td tdL qd)
      (huh : pop3 u + mf ≤ min 7 (min (4 + pop3 u) ((11 - r - 2 * tdL - qd + maxAcW td tdL qd r) / 2))) :
      (if 0 < p && canY5U bm u then min nY5 nw else 0) ≤ (if 0 < p && 2 + mf ≤ uhOf0 td tdL qd r then min nY5 nw else 0) := by
    by_cases hc : (0 < p && canY5U bm u) = true
    · simp only [hc, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have h2 : 2 ≤ pop3 u := by unfold canY5U at hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2.1
      have huh0 : min 7 (min (4 + pop3 u) ((11 - r - 2 * tdL - qd + maxAcW td tdL qd r) / 2)) ≤ uhOf0 td tdL qd r := by
        unfold uhOf0; omega
      rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hc.1, by omega⟩)]
    · rw [if_neg hc]; exact Nat.zero_le _
  have hce_le_v (td tdL qd bu eW ba mf p u : Nat) (hbu : bu ≤ 7) (hu : u ≤ 7) (hs : sub3 bu u = true) :
      (if p == 0 && canY5U bm u then min nY5 (maxExUW td tdL qd eW ba mf p u) else 0) ≤
      (if p == 0 then min nY5 (maxEx0W td tdL qd bu eW ba mf 0) else 0) := by
    by_cases hc : (p == 0 && canY5U bm u) = true
    · simp only [hc, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨rfl, hcan⟩
      have h2 : 2 ≤ pop3 u := by unfold canY5U at hcan; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcan; exact hcan.1
      have hmx := maxExUW_le_maxEx0W_v5 (td := td) (tdL := tdL) (qd := qd) (eW := eW) (ba := ba) (mf0 := mf) (p := 0) hbu hu hs h2
      simp only [beq_self_eq_true, ↓reduceIte]; omega
    · rw [if_neg hc]; exact Nat.zero_le _
  have hmt_le_v (td tdL qd bu p r u : Nat) (hbu : bu ≤ 7) (hu : u ≤ 7) (hs : sub3 bu u = true) :
      min (4 - p) ((11 - r - 2 * tdL - qd - pop3 u - td - p) / 2) ≤ mt0W td tdL qd bu p r := by
    have hsub := sub3_pop3_le hbu hu hs; unfold mt0W; omega
  have hry_cmp0 := hry_le_v (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) r0 p0 (max (mf0W bm 0) p0) u0 (r0 - degW ew 0) hcap0 hu0_uh
  have hry_cmp1 := hry_le_v (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) r1 p1 (max (mf0W bm 1) p1) u1 (r1 - degW ew 1) hcap1 hu1_uh
  have hry_cmp2 := hry_le_v (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) r2 p2 (max (mf0W bm 2) p2) u2 (r2 - degW ew 2) hcap2 hu2_uh
  have hry_cmp3 := hry_le_v (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) r3 p3 p3 u3 (r3 - degW ew 3) hcap3 hu3_uh
  have hry_cmp4 := hry_le_v (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) r4 p4 p4 u4 (r4 - degW ew 4) hcap4 hu4_uh
  have hce_cmp0 := hce_le_v (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) (buW m0 m1 m2 0) (degW ew 0) 1 (mf0W bm 0) p0 u0 (buW_le7 m0 m1 m2 0) hu0_7 hs0
  have hce_cmp1 := hce_le_v (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) (buW m0 m1 m2 1) (degW ew 1) 1 (mf0W bm 1) p1 u1 (buW_le7 m0 m1 m2 1) hu1_7 hs1
  have hce_cmp2 := hce_le_v (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) (buW m0 m1 m2 2) (degW ew 2) 1 (mf0W bm 2) p2 u2 (buW_le7 m0 m1 m2 2) hu2_7 hs2
  have hce_cmp3 := hce_le_v (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) (buW m0 m1 m2 3) (degW ew 3) 0 0 p3 u3 (buW_le7 m0 m1 m2 3) hu3_7 hs3
  have hce_cmp4 := hce_le_v (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) (buW m0 m1 m2 4) (degW ew 4) 0 0 p4 u4 (buW_le7 m0 m1 m2 4) hu4_7 hs4
  have hmt_cmp0 := hmt_le_v (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) (buW m0 m1 m2 0) p0 r0 u0 (buW_le7 m0 m1 m2 0) hu0_7 hs0
  have hmt_cmp1 := hmt_le_v (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) (buW m0 m1 m2 1) p1 r1 u1 (buW_le7 m0 m1 m2 1) hu1_7 hs1
  have hmt_cmp2 := hmt_le_v (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) (buW m0 m1 m2 2) p2 r2 u2 (buW_le7 m0 m1 m2 2) hu2_7 hs2
  have hmt_cmp3 := hmt_le_v (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) (buW m0 m1 m2 3) p3 r3 u3 (buW_le7 m0 m1 m2 3) hu3_7 hs3
  have hmt_cmp4 := hmt_le_v (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) (buW m0 m1 m2 4) p4 r4 u4 (buW_le7 m0 m1 m2 4) hu4_7 hs4
  refine ⟨nY5, eAY, hn2, hn3, heLo, heHi, ?_⟩
  dsimp only
  have q0 := mkVOpt_parts (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) (buW m0 m1 m2 0) (degW ew 0) 1 (mf0W bm 0) nY5 p0 r0 (uhOf0 (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) r0) hp0 hn3
  have q1 := mkVOpt_parts (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) (buW m0 m1 m2 1) (degW ew 1) 1 (mf0W bm 1) nY5 p1 r1 (uhOf0 (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) r1) hp1 hn3
  have q2 := mkVOpt_parts (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) (buW m0 m1 m2 2) (degW ew 2) 1 (mf0W bm 2) nY5 p2 r2 (uhOf0 (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) r2) hp2 hn3
  have q3 := mkVOpt_parts (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) (buW m0 m1 m2 3) (degW ew 3) 0 0 nY5 p3 r3 (uhOf0 (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) r3) hp3 hn3
  have q4 := mkVOpt_parts (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) (buW m0 m1 m2 4) (degW ew 4) 0 0 nY5 p4 r4 (uhOf0 (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) r4) hp4 hn3
  generalize mkVOpt (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) (buW m0 m1 m2 0) (degW ew 0) 1 (mf0W bm 0) nY5 p0 r0 (uhOf0 (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) r0) = o0 at q0 ⊢
  generalize mkVOpt (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) (buW m0 m1 m2 1) (degW ew 1) 1 (mf0W bm 1) nY5 p1 r1 (uhOf0 (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) r1) = o1 at q1 ⊢
  generalize mkVOpt (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) (buW m0 m1 m2 2) (degW ew 2) 1 (mf0W bm 2) nY5 p2 r2 (uhOf0 (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) r2) = o2 at q2 ⊢
  generalize mkVOpt (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) (buW m0 m1 m2 3) (degW ew 3) 0 0 nY5 p3 r3 (uhOf0 (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) r3) = o3 at q3 ⊢
  generalize mkVOpt (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) (buW m0 m1 m2 4) (degW ew 4) 0 0 nY5 p4 r4 (uhOf0 (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) r4) = o4 at q4 ⊢
  have vb0 := vopt_1_bounds o0 (q0.1.symm ▸ hp0) q0.2.2.2.2.2.2.2.2.2.2.1 q0.2.2.2.2.2.2.2.2.2.2.2.1
    ⟨fun h => q0.2.2.2.2.2.2.2.2.2.2.2.2.1 (q0.1 ▸ h), fun h => q0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (q0.1 ▸ h)⟩
    q0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    q0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    q0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    q0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have vb1 := vopt_1_bounds o1 (q1.1.symm ▸ hp1) q1.2.2.2.2.2.2.2.2.2.2.1 q1.2.2.2.2.2.2.2.2.2.2.2.1
    ⟨fun h => q1.2.2.2.2.2.2.2.2.2.2.2.2.1 (q1.1 ▸ h), fun h => q1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (q1.1 ▸ h)⟩
    q1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    q1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    q1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    q1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have vb2 := vopt_1_bounds o2 (q2.1.symm ▸ hp2) q2.2.2.2.2.2.2.2.2.2.2.1 q2.2.2.2.2.2.2.2.2.2.2.2.1
    ⟨fun h => q2.2.2.2.2.2.2.2.2.2.2.2.2.1 (q2.1 ▸ h), fun h => q2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (q2.1 ▸ h)⟩
    q2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    q2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    q2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    q2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have vb3 := vopt_1_bounds o3 (q3.1.symm ▸ hp3) q3.2.2.2.2.2.2.2.2.2.2.1 q3.2.2.2.2.2.2.2.2.2.2.2.1
    ⟨fun h => q3.2.2.2.2.2.2.2.2.2.2.2.2.1 (q3.1 ▸ h), fun h => q3.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (q3.1 ▸ h)⟩
    q3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    q3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    q3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    q3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have vb4 := vopt_1_bounds o4 (q4.1.symm ▸ hp4) q4.2.2.2.2.2.2.2.2.2.2.1 q4.2.2.2.2.2.2.2.2.2.2.2.1
    ⟨fun h => q4.2.2.2.2.2.2.2.2.2.2.2.2.1 (q4.1 ▸ h), fun h => q4.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (q4.1 ▸ h)⟩
    q4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    q4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    q4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    q4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsum5 := vopt_sum5_exact o0 o1 o2 o3 o4 vb0 vb1 vb2 vb3 vb4
    q0.2.2.2.2.2.2.2.2.2.2.1 q1.2.2.2.2.2.2.2.2.2.2.1 q2.2.2.2.2.2.2.2.2.2.2.1 q3.2.2.2.2.2.2.2.2.2.2.1 q4.2.2.2.2.2.2.2.2.2.2.1
  have heAY1 : 1 ≤ eAY := by clear * - hn2 heLo; omega
  have heAY3 : eAY ≤ 3 := by
    have hc2 : c2 nY5 ≤ 3 := by clear * - hn2 hn3; interval_cases nY5 <;> decide
    clear * - heHi hc2; omega
  have hbmF : (if bm == 0 then 2 else 4) = 2 ∨ (if bm == 0 then 2 else 4) = 4 := by
    split_ifs <;> simp
  set P := (VOpt.p o0) + (VOpt.p o1) + (VOpt.p o2) + (VOpt.p o3) + (VOpt.p o4)
  set pdA := (VOpt.pd o0) + (VOpt.pd o1) + (VOpt.pd o2) + (VOpt.pd o3) + (VOpt.pd o4)
  set ruA := (VOpt.ru o0) + (VOpt.ru o1) + (VOpt.ru o2) + (VOpt.ru o3) + (VOpt.ru o4)
  set eRYW := (VOpt.nw o0) + (VOpt.nw o1) + (VOpt.nw o2) + (VOpt.nw o3) + (VOpt.nw o4)
  set sumMt0 := (VOpt.mt0 o0) + (VOpt.mt0 o1) + (VOpt.mt0 o2) + (VOpt.mt0 o3) + (VOpt.mt0 o4)
  set ry := (VOpt.ry o0) + (VOpt.ry o1) + (VOpt.ry o2) + (VOpt.ry o3) + (VOpt.ry o4)
  set ce := (VOpt.ce o0) + (VOpt.ce o1) + (VOpt.ce o2) + (VOpt.ce o3) + (VOpt.ce o4)
  have hP_eq : P = p0 + p1 + p2 + p3 + p4 := by simp only [P, q0.1, q1.1, q2.1, q3.1, q4.1]
  have hpd_eq : pdA = (r0 + baseNaW 0 (qdW m0 m1 m2 0) (buW m0 m1 m2 0) 1 (mf0W bm 0) p0 r0 + (r0 - degW ew 0) + p0) +
      (r1 + baseNaW 0 (qdW m0 m1 m2 1) (buW m0 m1 m2 1) 1 (mf0W bm 1) p1 r1 + (r1 - degW ew 1) + p1) +
      (r2 + baseNaW 0 (qdW m0 m1 m2 2) (buW m0 m1 m2 2) 1 (mf0W bm 2) p2 r2 + (r2 - degW ew 2) + p2) +
      (r3 + baseNaW 1 (qdW m0 m1 m2 3) (buW m0 m1 m2 3) 0 0 p3 r3 + (r3 - degW ew 3) + p3) +
      (r4 + baseNaW 1 (qdW m0 m1 m2 4) (buW m0 m1 m2 4) 0 0 p4 r4 + (r4 - degW ew 4) + p4) := by
    simp only [pdA, q0.2.2.2.2.2.1, q1.2.2.2.2.2.1, q2.2.2.2.2.2.1, q3.2.2.2.2.2.1, q4.2.2.2.2.2.1]
  have hru_eq : ruA = (r0 + pop3 (buW m0 m1 m2 0) + max (mf0W bm 0) p0 + (r0 - degW ew 0)) +
      (r1 + pop3 (buW m0 m1 m2 1) + max (mf0W bm 1) p1 + (r1 - degW ew 1)) +
      (r2 + pop3 (buW m0 m1 m2 2) + max (mf0W bm 2) p2 + (r2 - degW ew 2)) +
      (r3 + pop3 (buW m0 m1 m2 3) + p3 + (r3 - degW ew 3)) +
      (r4 + pop3 (buW m0 m1 m2 4) + p4 + (r4 - degW ew 4)) := by
    simp only [ruA, q0.2.2.2.2.2.2.1, q1.2.2.2.2.2.2.1, q2.2.2.2.2.2.2.1, q3.2.2.2.2.2.2.1, q4.2.2.2.2.2.2.1, Nat.zero_max]
  have hnw_eq : eRYW = (r0 - degW ew 0) + (r1 - degW ew 1) + (r2 - degW ew 2) + (r3 - degW ew 3) + (r4 - degW ew 4) := by
    simp only [eRYW, q0.2.2.2.2.1, q1.2.2.2.2.1, q2.2.2.2.2.1, q3.2.2.2.2.1, q4.2.2.2.2.1]
  have hmt_eq : sumMt0 = mt0W (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) (buW m0 m1 m2 0) p0 r0 +
      mt0W (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) (buW m0 m1 m2 1) p1 r1 +
      mt0W (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) (buW m0 m1 m2 2) p2 r2 +
      mt0W (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) (buW m0 m1 m2 3) p3 r3 +
      mt0W (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) (buW m0 m1 m2 4) p4 r4 := by
    simp only [sumMt0, q0.2.2.2.2.2.2.2.1, q1.2.2.2.2.2.2.2.1, q2.2.2.2.2.2.2.2.1, q3.2.2.2.2.2.2.2.1, q4.2.2.2.2.2.2.2.1]
  have hry_eq : ry = (if 0 < p0 && 2 + max (mf0W bm 0) p0 ≤ uhOf0 (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) r0 then min nY5 (r0 - degW ew 0) else 0) +
      (if 0 < p1 && 2 + max (mf0W bm 1) p1 ≤ uhOf0 (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) r1 then min nY5 (r1 - degW ew 1) else 0) +
      (if 0 < p2 && 2 + max (mf0W bm 2) p2 ≤ uhOf0 (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) r2 then min nY5 (r2 - degW ew 2) else 0) +
      (if 0 < p3 && 2 + p3 ≤ uhOf0 (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) r3 then min nY5 (r3 - degW ew 3) else 0) +
      (if 0 < p4 && 2 + p4 ≤ uhOf0 (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) r4 then min nY5 (r4 - degW ew 4) else 0) := by
    simp only [ry, q0.2.2.2.2.2.2.2.2.1, q1.2.2.2.2.2.2.2.2.1, q2.2.2.2.2.2.2.2.2.1, q3.2.2.2.2.2.2.2.2.1, q4.2.2.2.2.2.2.2.2.1, Nat.zero_max]
  have hce_eq : ce = (if p0 == 0 then min nY5 (maxEx0W (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) (buW m0 m1 m2 0) (degW ew 0) 1 (mf0W bm 0) 0) else 0) +
      (if p1 == 0 then min nY5 (maxEx0W (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) (buW m0 m1 m2 1) (degW ew 1) 1 (mf0W bm 1) 0) else 0) +
      (if p2 == 0 then min nY5 (maxEx0W (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) (buW m0 m1 m2 2) (degW ew 2) 1 (mf0W bm 2) 0) else 0) +
      (if p3 == 0 then min nY5 (maxEx0W (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) (buW m0 m1 m2 3) (degW ew 3) 0 0 0) else 0) +
      (if p4 == 0 then min nY5 (maxEx0W (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) (buW m0 m1 m2 4) (degW ew 4) 0 0 0) else 0) := by
    simp only [ce, q0.2.2.2.2.2.2.2.2.2.1, q1.2.2.2.2.2.2.2.2.2.1, q2.2.2.2.2.2.2.2.2.2.1, q3.2.2.2.2.2.2.2.2.2.1, q4.2.2.2.2.2.2.2.2.2.1]
  set nd := 4 * nY5 - (ry + ex)
  set sumAcY := max (P + 2 * eAY) ((if bm == 0 then 2 else 4) * nY5 + 2 * ((nd + 2) / 3) + nd)
  set sp := 15 + pdA + 2 * ex + 2 * nd + (sumAcY - P)
  set mR := min (min 12 ((120 - sp) / 6) - 3) (min ((24 - P - 2 * eAY + sumMt0) / 3) 12)
  have hry_le_tot := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hry_cmp0 hry_cmp1) hry_cmp2) hry_cmp3) hry_cmp4
  rw [← hry_eq] at hry_le_tot
  have hce_le_tot := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hce_cmp0 hce_cmp1) hce_cmp2) hce_cmp3) hce_cmp4
  rw [← hce_eq] at hce_le_tot
  have hmt_le_tot := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hmt_cmp0 hmt_cmp1) hmt_cmp2) hmt_cmp3) hmt_cmp4
  rw [← hmt_eq] at hmt_le_tot
  have hex_le_ce : ex ≤ ce := le_trans hex_capE hce_le_tot
  have hex_le_57 : ex ≤ (57 - pdA) / 2 := by rw [hpd_eq]; exact hex_57
  set ry0 :=
    (if 0 < p0 && canY5U bm u0 then min nY5 (r0 - degW ew 0) else 0) +
    (if 0 < p1 && canY5U bm u1 then min nY5 (r1 - degW ew 1) else 0) +
    (if 0 < p2 && canY5U bm u2 then min nY5 (r2 - degW ew 2) else 0) +
    (if 0 < p3 && canY5U bm u3 then min nY5 (r3 - degW ew 3) else 0) +
    (if 0 < p4 && canY5U bm u4 then min nY5 (r4 - degW ew 4) else 0)
  set sumMt2 :=
    min (4 - p0) ((11 - r0 - qdW m0 m1 m2 0 - pop3 u0 - tdW m0 m1 m2 0 - p0) / 2) +
    min (4 - p1) ((11 - r1 - qdW m0 m1 m2 1 - pop3 u1 - tdW m0 m1 m2 1 - p1) / 2) +
    min (4 - p2) ((11 - r2 - qdW m0 m1 m2 2 - pop3 u2 - tdW m0 m1 m2 2 - p2) / 2) +
    min (4 - p3) ((11 - r3 - 2 - qdW m0 m1 m2 3 - pop3 u3 - tdW m0 m1 m2 3 - p3) / 2) +
    min (4 - p4) ((11 - r4 - 2 - qdW m0 m1 m2 4 - pop3 u4 - tdW m0 m1 m2 4 - p4) / 2)
  set nd0 := 4 * nY5 - (ry0 + ex)
  set sumAcY0 := max (P + 2 * eAY) ((if bm == 0 then 2 else 4) * nY5 + 2 * ((nd0 + 2) / 3) + nd0)
  set sp0 := 15 + pdA + 2 * ex + 2 * nd0 + (sumAcY0 - P)
  set mR0 := min (min 12 ((120 - sp0) / 6) - 3) (min ((24 - P - 2 * eAY + sumMt2) / 3) 12)
  have hnd_le0 : nd ≤ nd0 := Nat.sub_le_sub_left (Nat.add_le_add_right hry_le_tot ex) _
  have hnd_le : nd ≤ nY5 * (6 - nY5) := le_trans hnd_le0 hnd_u_le
  have hsp_le0 : sp ≤ sp0 := sp_mono_nd hnd_le0
  have hsp_le : sp ≤ 72 := by rw [← hpd_eq, ← hP_eq] at hsp_u; exact le_trans hsp_le0 hsp_u
  have hru_le : 39 + (maxN (if bit bm 0 then 6 else 0) (3 - pop5 m0) +
      maxN (if bit bm 1 then 6 else 0) (3 - pop5 m1) +
      maxN (if bit bm 2 then 6 else 0) (3 - pop5 m2)) +
      minExRu ew (buW m0 m1 m2 0) (buW m0 m1 m2 1) (buW m0 m1 m2 2) (buW m0 m1 m2 3) (buW m0 m1 m2 4) +
      ruA + 2 * ex + 2 * nd ≤ 100 := by
    rw [← hru_eq] at hru_u
    exact hru_mono_v5 hcov0 hexRu hnd_le0 hru_u
  have hery_le : eRYW + ex + 2 * nd + ((3 - pop5 m0) + (3 - pop5 m1) + (3 - pop5 m2)) +
      (maxN (if bit bm 0 then 6 else 0) (3 - pop5 m0) +
      maxN (if bit bm 1 then 6 else 0) (3 - pop5 m1) +
      maxN (if bit bm 2 then 6 else 0) (3 - pop5 m2)) ≤ 12 + P + 2 * eAY := by
    rw [← hnw_eq, ← hP_eq] at hery_u
    exact hery_mono_v5 hnd_le0 hcov0 hery_u
  have hmR_le_cmp : mR0 ≤ mR := mR_mono_full (k := 0) hsp_le0 hmt_le_tot
  have hmR_ge : 4 ≤ mR := by rw [← hpd_eq, ← hP_eq] at hmR_u; exact le_trans hmR_u hmR_le_cmp
  have hmR_le12 : mR ≤ 12 := le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
  have hmR_sp_le : mR + 3 ≤ (120 - sp) / 6 := mR_sub_le_sp (k := 0) hmR_ge
  have hmR_mt_le : mR ≤ (24 - P - 2 * eAY + sumMt0) / 3 := le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
  have htbl_le : c2 (3 - pop5 m0) + c2 (3 - pop5 m1) + c2 (3 - pop5 m2) + nd + eAY + tbl4Ny P eAY mR ≤ 15 := by
    rw [← hpd_eq, ← hP_eq] at htbl_u
    have hanti := tbl4Ny_mono hDp (Nat.le_succ_of_le (hP_eq ▸ hP15)) heAY3 hmR_le_cmp hmR_le12
    exact htbl_mono_v5 hnd_le0 hanti htbl_u
  have harith := a0ny_v5_arith hTp hn2 hn3 heAY1 heAY3 hbmF (by clear * - hP_eq hP15; omega) (by rw [hpd_eq]; exact hpd55) hex_le_ce rfl
    hsp_le hru_le hery_le hmR_ge hmR_le12 hmR_sp_le hmR_mt_le htbl_le
    hsum5.2.2.2.2.2.2.2.1 hsum5.2.2.2.2.2.2.2.2.1 hsum5.2.2.2.2.2.2.2.2.2.1
    hsum5.2.2.2.2.2.2.2.2.2.2.1 hsum5.2.2.2.2.2.2.2.2.2.2.2.1 hsum5.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨le_trans hcov0 hcov_b, hP15, by rw [hpd_eq]; exact hpd55,
    hsum5.1.symm ▸ harith.1, hsum5.2.1.symm ▸ harith.2.1, hsum5.2.2.1.symm ▸ harith.2.2.1,
    hsum5.2.2.2.1.symm ▸ harith.2.2.2.1, hsum5.2.2.2.2.1.symm ▸ harith.2.2.2.2.1,
    hsum5.2.2.2.2.2.1.symm ▸ harith.2.2.2.2.2.1, hsum5.2.2.2.2.2.2.1.symm ▸ harith.2.2.2.2.2.2, ?_⟩
  unfold checkLeafNyV5
  have hanyE : (anyRange 0 (minN ce ((57 - pdA) / 2)) fun ex =>
      let nd := 4 * nY5 - (ry + ex)
      if Nat.blt (nY5 * (6 - nY5)) nd then false else
      let mz := (nd + 2) / 3
      let sumAcY := maxN (P + 2 * eAY) ((if bm == 0 then 2 else 4) * nY5 + 2 * mz + nd)
      let sp := 15 + pdA + 2 * ex + 2 * nd + (sumAcY - P)
      if Nat.blt 72 sp || Nat.blt 100 (39 + (maxN (if bit bm 0 then 6 else 0) (3 - pop5 m0) +
          maxN (if bit bm 1 then 6 else 0) (3 - pop5 m1) +
          maxN (if bit bm 2 then 6 else 0) (3 - pop5 m2)) +
          minExRu ew (buW m0 m1 m2 0) (buW m0 m1 m2 1) (buW m0 m1 m2 2) (buW m0 m1 m2 3) (buW m0 m1 m2 4) +
          ruA + 2 * ex + 2 * nd) then false else
      if Nat.blt (12 + P + 2 * eAY) (eRYW + ex + 2 * nd + ((3 - pop5 m0) + (3 - pop5 m1) + (3 - pop5 m2)) +
          (maxN (if bit bm 0 then 6 else 0) (3 - pop5 m0) +
          maxN (if bit bm 1 then 6 else 0) (3 - pop5 m1) +
          maxN (if bit bm 2 then 6 else 0) (3 - pop5 m2))) then false else
      let mT := minN 12 ((120 - sp) / 6)
      let mR := minN (mT - 3) (minN ((24 - P - 2 * eAY + sumMt0) / 3) 12)
      Nat.ble 4 mR && Nat.ble (c2 (3 - pop5 m0) + c2 (3 - pop5 m1) + c2 (3 - pop5 m2) + nd + eAY + tbl4Ny P eAY mR) 15) = true := by
    refine anyRange_eq_true (Nat.zero_le ex) (by rw [minN_eq]; exact le_min hex_le_ce hex_le_57) ?_
    dsimp only
    rw [blt_false_of_le hnd_le]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [maxN_eq, blt_false_of_le hsp_le, blt_false_of_le hru_le]; simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [blt_false_of_le hery_le]; simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [minN_eq, Bool.and_eq_true, Nat.ble_eq]
    exact ⟨hmR_ge, htbl_le⟩
  dsimp only
  rw [hanyE]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [q0.1, q1.1, q2.1, q3.1, q4.1, q0.2.1, q1.2.1, q2.2.1, q3.2.1, q4.2.1]
  rw [← hpd_eq, ← hru_eq, ← hnw_eq] at hUV5
  exact hUV5

private lemma checkEwNyV5_eq_true (hDp : DpNyOk) (hTp : Tbl4POk) {m0 m1 m2 forbE ew bi p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 : Nat}
    (hbi : bi ≤ 3)
    (hew : b2n (bit ew 0) + b2n (bit ew 1) * 2 + b2n (bit ew 2) * 4 + b2n (bit ew 3) * 8 +
           b2n (bit ew 4) * 16 + b2n (bit ew 5) * 32 + b2n (bit ew 6) * 64 + b2n (bit ew 7) * 128 + b2n (bit ew 8) * 256 = ew)
    (he0 : b2n (bit ew 0) + b2n (bit ew 1) + b2n (bit ew 2) + b2n (bit ew 3) = degW ew 0)
    (he1 : b2n (bit ew 0) + b2n (bit ew 4) + b2n (bit ew 5) + b2n (bit ew 6) = degW ew 1)
    (he2 : b2n (bit ew 1) + b2n (bit ew 4) + b2n (bit ew 7) + b2n (bit ew 8) = degW ew 2)
    (he3 : b2n (bit ew 2) + b2n (bit ew 5) + b2n (bit ew 7) = degW ew 3)
    (he4 : b2n (bit ew 3) + b2n (bit ew 6) + b2n (bit ew 8) = degW ew 4)
    (hp0 : p0 ≤ 4) (hp1 : p1 ≤ 4) (hp2 : p2 ≤ 4) (hp3 : p3 ≤ 4) (hp4 : p4 ≤ 4)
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
    (hdeg0 : degW ew 0 ≤ 4) (hdeg1 : degW ew 1 ≤ 4) (hdeg2 : degW ew 2 ≤ 4) (hdeg3 : degW ew 3 ≤ 4) (hdeg4 : degW ew 4 ≤ 4)
    (he01 : bit ew 0 = true → 7 + ovOf p0 r0 p1 r1 ≤ uhOf0 (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) r0 + uhOf0 (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) r1)
    (he02 : bit ew 1 = true → 7 + ovOf p0 r0 p2 r2 ≤ uhOf0 (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) r0 + uhOf0 (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) r2)
    (he12 : bit ew 4 = true → 7 + ovOf p1 r1 p2 r2 ≤ uhOf0 (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) r1 + uhOf0 (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) r2)
    (he03 : bit ew 2 = true → 7 + ovOf p0 r0 p3 r3 ≤ uhOf0 (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) r0 + uhOf0 (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) r3)
    (he13 : bit ew 5 = true → 7 + ovOf p1 r1 p3 r3 ≤ uhOf0 (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) r1 + uhOf0 (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) r3)
    (he23 : bit ew 7 = true → 7 + ovOf p2 r2 p3 r3 ≤ uhOf0 (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) r2 + uhOf0 (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) r3)
    (he04 : bit ew 3 = true → 7 + ovOf p0 r0 p4 r4 ≤ uhOf0 (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) r0 + uhOf0 (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) r4)
    (he14 : bit ew 6 = true → 7 + ovOf p1 r1 p4 r4 ≤ uhOf0 (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) r1 + uhOf0 (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) r4)
    (he24 : bit ew 8 = true → 7 + ovOf p2 r2 p4 r4 ≤ uhOf0 (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) r2 + uhOf0 (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) r4)
    (hleaf : checkLeafNy m0 m1 m2 ew (or10 ew forbE) (bmOfIdx bi) p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 = true) :
    checkEwNyV5 m0 m1 m2 forbE
      (buW m0 m1 m2 0) (buW m0 m1 m2 1) (buW m0 m1 m2 2) (buW m0 m1 m2 3) (buW m0 m1 m2 4)
      (pop3 (buW m0 m1 m2 0)) (pop3 (buW m0 m1 m2 1)) (pop3 (buW m0 m1 m2 2)) (pop3 (buW m0 m1 m2 3)) (pop3 (buW m0 m1 m2 4))
      (tdW m0 m1 m2 0) (tdW m0 m1 m2 1) (tdW m0 m1 m2 2) (tdW m0 m1 m2 3) (tdW m0 m1 m2 4)
      (qdW m0 m1 m2 0) (qdW m0 m1 m2 1) (qdW m0 m1 m2 2) (qdW m0 m1 m2 3) (qdW m0 m1 m2 4)
      (capW (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0)) (capW (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1))
      (capW (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2)) (capW (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3))
      (capW (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4))
      (uhOf0 (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) 5) (uhOf0 (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) 5)
      (uhOf0 (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) 5) (uhOf0 (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) 5)
      (uhOf0 (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) 5)
      (uhOf0 (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) 6) (uhOf0 (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) 6)
      (uhOf0 (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) 6) (uhOf0 (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) 6)
      (uhOf0 (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) 6)
      ((3 - pop5 m0) + (3 - pop5 m1) + (3 - pop5 m2))
      (c2 (3 - pop5 m0) + c2 (3 - pop5 m1) + c2 (3 - pop5 m2))
      (bit ew 0) (bit ew 1) (bit ew 2) (bit ew 3) (bit ew 4) (bit ew 5) (bit ew 6) (bit ew 7) (bit ew 8) = true := by
  have hcap_of : ∀ {td tdL qd bu eW ba mf0 p r}, validNyW td tdL qd bu eW ba mf0 p r = true → r ≤ capW td tdL qd := by
    intro td tdL qd bu eW ba mf0 p r hv; unfold validNyW at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv; omega
  obtain ⟨nY5, eAY, hn2, hn3, heLo, heHi, hcovB0, hP15, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hv5⟩ :=
    checkLeafNy_imp_V5 hDp hTp hp0 hp1 hp2 hp3 hp4
      (hcap_of hv0) (hcap_of hv1) (hcap_of hv2) (hcap_of hv3) (hcap_of hv4) hleaf
  have hmem0 := validNyW_mem_buildOpts (nY5 := nY5) hp0 hdeg0 hr0 hv0
  have hmem1 := validNyW_mem_buildOpts (nY5 := nY5) hp1 hdeg1 hr1 hv1
  have hmem2 := validNyW_mem_buildOpts (nY5 := nY5) hp2 hdeg2 hr2 hv2
  have hmem3 := validNyW_mem_buildOpts (nY5 := nY5) hp3 hdeg3 hr3 hv3
  have hmem4 := validNyW_mem_buildOpts (nY5 := nY5) hp4 hdeg4 hr4 hv4
  have qp0 := mkVOpt_parts (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) (buW m0 m1 m2 0) (degW ew 0) 1 (mf0W (bmOfIdx bi) 0) nY5 p0 r0 (uhOf0 (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) r0) hp0 hn3
  have qp1 := mkVOpt_parts (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) (buW m0 m1 m2 1) (degW ew 1) 1 (mf0W (bmOfIdx bi) 1) nY5 p1 r1 (uhOf0 (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) r1) hp1 hn3
  have qp2 := mkVOpt_parts (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) (buW m0 m1 m2 2) (degW ew 2) 1 (mf0W (bmOfIdx bi) 2) nY5 p2 r2 (uhOf0 (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) r2) hp2 hn3
  have qp3 := mkVOpt_parts (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) (buW m0 m1 m2 3) (degW ew 3) 0 0 nY5 p3 r3 (uhOf0 (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) r3) hp3 hn3
  have qp4 := mkVOpt_parts (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) (buW m0 m1 m2 4) (degW ew 4) 0 0 nY5 p4 r4 (uhOf0 (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) r4) hp4 hn3
  generalize mkVOpt (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) (buW m0 m1 m2 0) (degW ew 0) 1 (mf0W (bmOfIdx bi) 0) nY5 p0 r0 (uhOf0 (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) r0) = o0 at qp0 hmem0 hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hv5
  generalize mkVOpt (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) (buW m0 m1 m2 1) (degW ew 1) 1 (mf0W (bmOfIdx bi) 1) nY5 p1 r1 (uhOf0 (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) r1) = o1 at qp1 hmem1 hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hv5
  generalize mkVOpt (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) (buW m0 m1 m2 2) (degW ew 2) 1 (mf0W (bmOfIdx bi) 2) nY5 p2 r2 (uhOf0 (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) r2) = o2 at qp2 hmem2 hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hv5
  generalize mkVOpt (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) (buW m0 m1 m2 3) (degW ew 3) 0 0 nY5 p3 r3 (uhOf0 (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) r3) = o3 at qp3 hmem3 hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hv5
  generalize mkVOpt (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) (buW m0 m1 m2 4) (degW ew 4) 0 0 nY5 p4 r4 (uhOf0 (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) r4) = o4 at qp4 hmem4 hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hv5
  have hedge_ok : ∀ {b : Bool} {pa ra pb rb ua ub : Nat},
      (b = true → 7 + ovOf pa ra pb rb ≤ ua + ub) →
      (b && Nat.blt (ua + ub) (7 + maxN (if ra == 5 then pa else 0) (if rb == 5 then pb else 0))) = false := by
    intro b pa ra pb rb ua ub h
    cases b
    · rfl
    · simp only [Bool.true_and, maxN_eq]; exact blt_false_of_le (h rfl)
  have hm0 := minOpt_le hmem0; have hm1 := minOpt_le hmem1; have hm2 := minOpt_le hmem2
  have hm3 := minOpt_le hmem3; have hm4 := minOpt_le hmem4
  have g0 : ∀ r0 r1 r2 r3 r4 r5 r6 r7 x0 x1 x2 x3 x4 x5 x6 x7,
      x0 ≤ r0 → x1 ≤ r1 → x2 ≤ r2 → x3 ≤ r3 → x4 ≤ r4 → x5 ≤ r5 → x6 ≤ r6 → x7 ≤ r7 →
      (Nat.blt r0 x0 || Nat.blt r1 x1 || Nat.blt r2 x2 || Nat.blt r3 x3 ||
       Nat.blt r4 x4 || Nat.blt r5 x5 || Nat.blt r6 x6 || Nat.blt r7 x7) = false :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a0 a1 a2 a3 a4 a5 a6 a7 =>
      or8_false (blt_false_of_le a0) (blt_false_of_le a1) (blt_false_of_le a2) (blt_false_of_le a3)
                (blt_false_of_le a4) (blt_false_of_le a5) (blt_false_of_le a6) (blt_false_of_le a7)
  unfold checkEwNyV5
  simp only [hew, he0, he1, he2, he3, he4]
  refine anyRange_eq_true hn2 hn3 ?_
  have hne34 : ((buildOpts (capW (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3)) (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) (buW m0 m1 m2 3) (pop3 (buW m0 m1 m2 3)) (degW ew 3) 0 0 (uhOf0 (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) (degW ew 3)) (uhOf0 (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) 5) (uhOf0 (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) 6) nY5).isEmpty ||
      (buildOpts (capW (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4)) (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) (buW m0 m1 m2 4) (pop3 (buW m0 m1 m2 4)) (degW ew 4) 0 0 (uhOf0 (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) (degW ew 4)) (uhOf0 (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) 5) (uhOf0 (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) 6) nY5).isEmpty) = false := by
    rw [list_isEmpty_false_of_mem hmem3, list_isEmpty_false_of_mem hmem4]; rfl
  refine if_bool_false_eq_true_of hne34 ?_
  refine anyRange_eq_true (Nat.zero_le bi) hbi ?_
  refine if_bool_false_eq_true_of (blt_false_of_le hcovB0) ?_
  have hne012 : ((buildOpts (capW (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0)) (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) (buW m0 m1 m2 0) (pop3 (buW m0 m1 m2 0)) (degW ew 0) 1 (mf0W (bmOfIdx bi) 0) (uhOf0 (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) (degW ew 0)) (uhOf0 (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) 5) (uhOf0 (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) 6) nY5).isEmpty ||
      (buildOpts (capW (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1)) (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) (buW m0 m1 m2 1) (pop3 (buW m0 m1 m2 1)) (degW ew 1) 1 (mf0W (bmOfIdx bi) 1) (uhOf0 (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) (degW ew 1)) (uhOf0 (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) 5) (uhOf0 (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) 6) nY5).isEmpty ||
      (buildOpts (capW (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2)) (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) (buW m0 m1 m2 2) (pop3 (buW m0 m1 m2 2)) (degW ew 2) 1 (mf0W (bmOfIdx bi) 2) (uhOf0 (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) (degW ew 2)) (uhOf0 (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) 5) (uhOf0 (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) 6) nY5).isEmpty) = false := by
    rw [list_isEmpty_false_of_mem hmem0, list_isEmpty_false_of_mem hmem1, list_isEmpty_false_of_mem hmem2]; rfl
  refine if_bool_false_eq_true_of hne012 ?_
  refine anyRange_eq_true heLo heHi ?_
  refine if_bool_false_eq_true_of (g0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (le5_trans hm0.1 hm1.1 hm2.1 hm3.1 hm4.1 hf0)
    (le5_trans hm0.2.1 hm1.2.1 hm2.2.1 hm3.2.1 hm4.2.1 hf1)
    (le5_trans hm0.2.2.1 hm1.2.2.1 hm2.2.2.1 hm3.2.2.1 hm4.2.2.1 hf2)
    (le5_trans hm0.2.2.2.1 hm1.2.2.2.1 hm2.2.2.2.1 hm3.2.2.2.1 hm4.2.2.2.1 hf3)
    (le5_trans hm0.2.2.2.2.1 hm1.2.2.2.2.1 hm2.2.2.2.2.1 hm3.2.2.2.2.1 hm4.2.2.2.2.1 hf4)
    (le5_trans hm0.2.2.2.2.2.1 hm1.2.2.2.2.2.1 hm2.2.2.2.2.2.1 hm3.2.2.2.2.2.1 hm4.2.2.2.2.2.1 hf5)
    (le5_trans hm0.2.2.2.2.2.2.1 hm1.2.2.2.2.2.2.1 hm2.2.2.2.2.2.2.1 hm3.2.2.2.2.2.2.1 hm4.2.2.2.2.2.2.1 hf6)
    (le5_trans hm0.2.2.2.2.2.2.2 hm1.2.2.2.2.2.2.2 hm2.2.2.2.2.2.2.2 hm3.2.2.2.2.2.2.2 hm4.2.2.2.2.2.2.2 hf7)) ?_
  refine list_any_eq_true_of_mem hmem0 ?_
  refine if_bool_false_eq_true_of (g0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (le4_trans hm1.1 hm2.1 hm3.1 hm4.1 hf0)
    (le4_trans hm1.2.1 hm2.2.1 hm3.2.1 hm4.2.1 hf1)
    (le4_trans hm1.2.2.1 hm2.2.2.1 hm3.2.2.1 hm4.2.2.1 hf2)
    (le4_trans hm1.2.2.2.1 hm2.2.2.2.1 hm3.2.2.2.1 hm4.2.2.2.1 hf3)
    (le4_trans hm1.2.2.2.2.1 hm2.2.2.2.2.1 hm3.2.2.2.2.1 hm4.2.2.2.2.1 hf4)
    (le4_trans hm1.2.2.2.2.2.1 hm2.2.2.2.2.2.1 hm3.2.2.2.2.2.1 hm4.2.2.2.2.2.1 hf5)
    (le4_trans hm1.2.2.2.2.2.2.1 hm2.2.2.2.2.2.2.1 hm3.2.2.2.2.2.2.1 hm4.2.2.2.2.2.2.1 hf6)
    (le4_trans hm1.2.2.2.2.2.2.2 hm2.2.2.2.2.2.2.2 hm3.2.2.2.2.2.2.2 hm4.2.2.2.2.2.2.2 hf7)) ?_
  refine list_any_eq_true_of_mem hmem1 ?_
  refine if_bool_false_eq_true_of (by rw [qp0.2.2.1, qp1.2.2.1, qp0.2.2.2.1, qp1.2.2.2.1]; exact hedge_ok he01) ?_
  refine if_bool_false_eq_true_of (g0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (le3_trans hm2.1 hm3.1 hm4.1 hf0)
    (le3_trans hm2.2.1 hm3.2.1 hm4.2.1 hf1)
    (le3_trans hm2.2.2.1 hm3.2.2.1 hm4.2.2.1 hf2)
    (le3_trans hm2.2.2.2.1 hm3.2.2.2.1 hm4.2.2.2.1 hf3)
    (le3_trans hm2.2.2.2.2.1 hm3.2.2.2.2.1 hm4.2.2.2.2.1 hf4)
    (le3_trans hm2.2.2.2.2.2.1 hm3.2.2.2.2.2.1 hm4.2.2.2.2.2.1 hf5)
    (le3_trans hm2.2.2.2.2.2.2.1 hm3.2.2.2.2.2.2.1 hm4.2.2.2.2.2.2.1 hf6)
    (le3_trans hm2.2.2.2.2.2.2.2 hm3.2.2.2.2.2.2.2 hm4.2.2.2.2.2.2.2 hf7)) ?_
  refine list_any_eq_true_of_mem hmem2 ?_
  refine if_bool_false_eq_true_of (by rw [qp0.2.2.1, qp1.2.2.1, qp2.2.2.1, qp0.2.2.2.1, qp1.2.2.2.1, qp2.2.2.2.1, hedge_ok he02, hedge_ok he12]; rfl) ?_
  refine if_bool_false_eq_true_of (g0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (le2_trans hm3.1 hm4.1 hf0)
    (le2_trans hm3.2.1 hm4.2.1 hf1)
    (le2_trans hm3.2.2.1 hm4.2.2.1 hf2)
    (le2_trans hm3.2.2.2.1 hm4.2.2.2.1 hf3)
    (le2_trans hm3.2.2.2.2.1 hm4.2.2.2.2.1 hf4)
    (le2_trans hm3.2.2.2.2.2.1 hm4.2.2.2.2.2.1 hf5)
    (le2_trans hm3.2.2.2.2.2.2.1 hm4.2.2.2.2.2.2.1 hf6)
    (le2_trans hm3.2.2.2.2.2.2.2 hm4.2.2.2.2.2.2.2 hf7)) ?_
  refine list_any_eq_true_of_mem hmem3 ?_
  refine if_bool_false_eq_true_of (blt_false_of_le (by rw [qp0.1, qp1.1, qp2.1, qp3.1]; clear * - hP15; omega)) ?_
  refine if_bool_false_eq_true_of (by rw [qp0.2.2.1, qp1.2.2.1, qp2.2.2.1, qp3.2.2.1, qp0.2.2.2.1, qp1.2.2.2.1, qp2.2.2.2.1, qp3.2.2.2.1, hedge_ok he03, hedge_ok he13, hedge_ok he23]; rfl) ?_
  refine if_bool_false_eq_true_of (g0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (le1_trans hm4.1 hf0)
    (le1_trans hm4.2.1 hf1)
    (le1_trans hm4.2.2.1 hf2)
    (le1_trans hm4.2.2.2.1 hf3)
    (le1_trans hm4.2.2.2.2.1 hf4)
    (le1_trans hm4.2.2.2.2.2.1 hf5)
    (le1_trans hm4.2.2.2.2.2.2.1 hf6)
    (le1_trans hm4.2.2.2.2.2.2.2 hf7)) ?_
  refine list_any_eq_true_of_mem hmem4 ?_
  refine if_bool_false_eq_true_of (blt_false_of_le (by rw [qp0.1, qp1.1, qp2.1, qp3.1, qp4.1]; exact hP15)) ?_
  refine if_bool_false_eq_true_of (by rw [qp0.2.2.1, qp1.2.2.1, qp2.2.2.1, qp4.2.2.1, qp0.2.2.2.1, qp1.2.2.2.1, qp2.2.2.2.1, qp4.2.2.2.1, hedge_ok he04, hedge_ok he14, hedge_ok he24]; rfl) ?_
  refine if_bool_false_eq_true_of (g0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7) ?_
  exact hv5

private lemma checkTripleNy_sound (hDp : DpNyOk) (hTp : Tbl4POk) {m0 m1 m2 ew bi p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 : Nat}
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
    (hleaf : checkLeafNy m0 m1 m2 ew (or10 ew (or10 512 (or10 (maskForb m0) (or10 (maskForb m1) (maskForb m2))))) (bmOfIdx bi) p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 = true) :
    checkTripleNy m0 m1 m2 = true := by
  have hmaxp : ∀ td tdL qd eW ba, maxPzNy td tdL qd eW ba ≤ 4 := by
    intro td tdL qd eW ba; unfold maxPzNy; dsimp only; split_ifs <;> omega
  have hdeg_le4 : ∀ v, degW ew v ≤ 4 := by
    intro v; have hb : ∀ k, b2n (bit ew k) ≤ 1 := fun k => by cases bit ew k <;> decide
    have := hb 0; have := hb 1; have := hb 2; have := hb 3; have := hb 4
    have := hb 5; have := hb 6; have := hb 7; have := hb 8; have := hb 9
    match v with
    | 0 => simp only [degW]; omega | 1 => simp only [degW]; omega | 2 => simp only [degW]; omega
    | 3 => simp only [degW]; omega | _ + 4 => simp only [degW]; omega
  have hdj := disj10_iff ew (or10 512 (or10 (maskForb m0) (or10 (maskForb m1) (maskForb m2)))) |>.mp hdisj
  have hforb : ∀ k < 9, (!(bit ew k && bit (or10 512 (or10 (maskForb m0) (or10 (maskForb m1) (maskForb m2)))) k)) = true :=
    fun k hk => by simpa using hdj k (by omega)
  obtain ⟨hew_eq, hd0, hd1, hd2, hd3, hd4⟩ := bit_mask9_props ew hew
  unfold checkTripleNy checkT0 go0 go1 go2 go3 go4 go5 go6 go7 mkCtxNy
  refine anyF_eq_true (hforb 0 (by omega)) <| anyF_eq_true (hforb 1 (by omega)) <|
    anyF_eq_true (hforb 2 (by omega)) <| anyF_eq_true (hforb 3 (by omega)) <|
    anyF_eq_true (hforb 4 (by omega)) <| anyF_eq_true (hforb 5 (by omega)) <|
    anyF_eq_true (hforb 6 (by omega)) <| anyF_eq_true (hforb 7 (by omega)) <|
    anyF_eq_true (hforb 8 (by omega)) ?_
  exact checkEwNyV5_eq_true hDp hTp hbi hew_eq.symm hd0.symm hd1.symm hd2.symm hd3.symm hd4.symm
    (hp0.trans (hmaxp _ _ _ _ _)) (hp1.trans (hmaxp _ _ _ _ _)) (hp2.trans (hmaxp _ _ _ _ _))
    (hp3.trans (hmaxp _ _ _ _ _)) (hp4.trans (hmaxp _ _ _ _ _))
    hr0 hr1 hr2 hr3 hr4 hv0 hv1 hv2 hv3 hv4
    (hdeg_le4 0) (hdeg_le4 1) (hdeg_le4 2) (hdeg_le4 3) (hdeg_le4 4)
    he01 he02 he12 he03 he13 he23 he04 he14 he24 hleaf


end A0Ny23Decide

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 :=
  ⟨@A0Ny23Decide.checkLeafNy_sound, @A0Ny23Decide.checkTripleNy_sound⟩
