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


end A0Ny23Decide


namespace E19H4Absorb7Pd9H2_H2
open Finset E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H1 E19H4Absorb7Pd9H2 A0Ny23Decide
open scoped Classical

private lemma c2_eq_choose (n : Nat) : c2 n = n.choose 2 := by
  unfold c2; exact (Nat.choose_two_right n).symm

private lemma minC2_le_sum_choose2_aux {α : Type*} (s : Finset α) (f : α → Nat)
    (hk : 1 ≤ s.card) (h4 : ∀ a ∈ s, f a ≤ 4) :
    minC2 s.card (∑ a ∈ s, f a) ≤ ∑ a ∈ s, (f a).choose 2 := by
  have hsum_le : ∑ a ∈ s, f a ≤ 4 * s.card := by
    calc ∑ a ∈ s, f a ≤ ∑ _a ∈ s, 4 := sum_le_sum h4
      _ = 4 * s.card := by simp [mul_comm]
  unfold minC2
  rw [if_neg (by simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega)]
  set k := s.card; set S := ∑ a ∈ s, f a; set q := S / k; set r := S % k
  have hqr : k * q + r = S := Nat.div_add_mod S k
  have hrlt : r < k := Nat.mod_lt S (by omega)
  have hconv : ∀ (q' x : Nat), 2 * q' * x ≤ 2 * (x.choose 2) + q' * (q' + 1) := by
    intro q' x
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self x).two_dvd]
    cases x with
    | zero => simp
    | succ x' =>
      simp only [Nat.add_sub_cancel]
      by_cases hxq : x' + 1 ≤ q'
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxq
        have : 2 * (x' + 1 + d) * (x' + 1) + d * (d + 1) = (x' + 1) * x' + (x' + 1 + d) * (x' + 1 + d + 1) := by ring
        omega
      · have hqx : q' ≤ x' := by omega
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hqx
        have : 2 * q' * (q' + d + 1) + d * (d + 1) = (q' + d + 1) * (q' + d) + q' * (q' + 1) := by ring
        omega
  have hsum2 := sum_le_sum fun a (_ : a ∈ s) => hconv q (f a)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at hsum2
  -- 2*q*S <= 2*∑ choose + k*q*(q+1)
  -- And 2*(r*c2(q+1) + (k-r)*c2(q)) = r*q*(q+1) + (k-r)*q*(q-1) = q*(k*q - k + 2*r) = 2*q*S - k*q*(q+1)!
  have h2lhs : 2 * (r * c2 (q + 1) + (k - r) * c2 q) + k * q * (q + 1) = 2 * q * S := by
    have hq1 : 2 * c2 (q + 1) = (q + 1) * q := by
      unfold c2; rw [Nat.add_sub_cancel]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (q + 1)).two_dvd
    have hq0 : 2 * c2 q = q * (q - 1) := by
      unfold c2; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self q).two_dvd
    have hrle : r ≤ k := by omega
    zify [hrle]
    have hq0z : (2 * c2 q : Int) = (q : Int) * ((q : Int) - 1) := by
      rcases Nat.eq_zero_or_pos q with h0 | h1
      · rw [h0]; decide
      · have h := congrArg (fun n : Nat => (n : Int)) hq0
        simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h1, Nat.cast_one] at h; exact h
    have hq1z : (2 * c2 (q + 1) : Int) = ((q : Int) + 1) * (q : Int) := by
      have h := congrArg (fun n : Nat => (n : Int)) hq1
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h; exact h
    have hqrz : (k : Int) * (q : Int) + (r : Int) = (S : Int) := by exact_mod_cast hqr
    nlinarith
  dsimp only
  have hmul : 2 * q * S = (2 * q) * S := rfl
  have hsum2' : 2 * q * S ≤ 2 * (∑ a ∈ s, (f a).choose 2) + k * q * (q + 1) := by
    simpa only [Nat.mul_assoc] using hsum2
  omega

private lemma minC2_le_sum_choose2 {α : Type*} (T : Finset α) (f : α → Nat) (hf4 : ∀ x ∈ T, f x ≤ 4) (hpos : 1 ≤ T.card) : minC2 T.card (∑ x ∈ T, f x) ≤ ∑ x ∈ T, (f x).choose 2 := minC2_le_sum_choose2_aux T f hpos hf4

private lemma card_eq_four_ext {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.card = 4) :
    ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ s = {a, b, c, d} := by
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < s.card)
  have h3 : (s.erase a).card = 3 := by rw [card_erase_of_mem ha, hs]
  obtain ⟨b, c, d, hbc, hbd, hcd, heq⟩ := card_eq_three.mp h3
  have hab : a ≠ b := (mem_erase.mp (heq.symm ▸ (by simp : b ∈ ({b, c, d} : Finset α)))).1.symm
  have hac : a ≠ c := (mem_erase.mp (heq.symm ▸ (by simp : c ∈ ({b, c, d} : Finset α)))).1.symm
  have had : a ≠ d := (mem_erase.mp (heq.symm ▸ (by simp : d ∈ ({b, c, d} : Finset α)))).1.symm
  exact ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, by rw [← insert_erase ha, heq]⟩

private def pairIdx (a b : Nat) : Nat :=
  let lo := min a b; let hi := max a b
  if lo == 0 then hi - 1 else if lo == 1 then 2 + hi else if lo == 2 then 4 + hi else 9

set_option maxHeartbeats 1200000 in
private lemma a0ny_maskForb_bits (m : Nat) :
    bit (maskForb m) 0 = (bit m 0 && bit m 1) ∧ bit (maskForb m) 1 = (bit m 0 && bit m 2) ∧
    bit (maskForb m) 2 = (bit m 0 && bit m 3) ∧ bit (maskForb m) 3 = (bit m 0 && bit m 4) ∧
    bit (maskForb m) 4 = (bit m 1 && bit m 2) ∧ bit (maskForb m) 5 = (bit m 1 && bit m 3) ∧
    bit (maskForb m) 6 = (bit m 1 && bit m 4) ∧ bit (maskForb m) 7 = (bit m 2 && bit m 3) ∧
    bit (maskForb m) 8 = (bit m 2 && bit m 4) ∧ bit (maskForb m) 9 = (bit m 3 && bit m 4) := by
  unfold maskForb; cases bit m 0 <;> cases bit m 1 <;> cases bit m 2 <;> cases bit m 3 <;> cases bit m 4 <;> decide

private lemma a0ny_maskForb_pair (x1 x2 : Fin 5) (hne : x1 ≠ x2) (m : Nat) :
    bit (maskForb m) (pairIdx x1.1 x2.1) = (bit m x1.1 && bit m x2.1) := by
  have hm := a0ny_maskForb_bits m
  fin_cases x1 <;> fin_cases x2 <;>
    (try exact absurd rfl hne) <;>
    (dsimp only [pairIdx, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num only;
     first | exact hm.1 | exact hm.2.1 | exact hm.2.2.1 | exact hm.2.2.2.1 |
       exact hm.2.2.2.2.1 | exact hm.2.2.2.2.2.1 | exact hm.2.2.2.2.2.2.1 | exact hm.2.2.2.2.2.2.2.1 |
       exact hm.2.2.2.2.2.2.2.2.1 | exact hm.2.2.2.2.2.2.2.2.2 |
       (rw [Bool.and_comm];
        (first | exact hm.1 | exact hm.2.1 | exact hm.2.2.1 | exact hm.2.2.2.1 |
         exact hm.2.2.2.2.1 | exact hm.2.2.2.2.2.1 | exact hm.2.2.2.2.2.2.1 | exact hm.2.2.2.2.2.2.2.1 |
         exact hm.2.2.2.2.2.2.2.2.1 | exact hm.2.2.2.2.2.2.2.2.2)))

private lemma a0ny_pairIdx_lt10 (a b : Fin 5) (hab : a ≠ b) : pairIdx a.1 b.1 < 10 := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

private lemma a0ny_eOf_pair (f : Fin 5 → Fin 5 → Bool) (hsym : ∀ a b, f a b = f b a) (h34 : f 3 4 = false)
    (a b : Fin 5) (hab : a ≠ b) :
    (match pairIdx a.1 b.1 with
     | 0 => f 0 1 | 1 => f 0 2 | 2 => f 0 3 | 3 => f 0 4
     | 4 => f 1 2 | 5 => f 1 3 | 6 => f 1 4 | 7 => f 2 3
     | 8 => f 2 4 | _ => false) = f a b := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | rfl | exact hsym _ _ | exact h34.symm | exact (hsym 3 4 ▸ h34).symm

private lemma a0ny_tdW_fin (m0 m1 m2 : Nat) (k : Fin 5)
    (b0 : bit m0 0 = false) (b1 : bit m1 1 = false) (b2 : bit m2 2 = false) :
    tdW m0 m1 m2 k.1 = b2n (bit m0 k.1) + b2n (bit m1 k.1) + b2n (bit m2 k.1) := by
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by fin_cases k <;> simp
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [tdW, b0, b1, b2, b2n]

private lemma a0ny_ite_eq_b2n (p : Prop) [Decidable p] {b : Bool} (h : b = decide p) :
    (if p then 1 else 0) = b2n b := by
  rw [h]; by_cases hp : p <;> simp [b2n, hp]
private lemma a0ny_ite_and_eq_b2n (a : Nat) (p : Prop) [Decidable p] {b : Bool} (h : b = decide p) :
    (if a = 4 ∧ p then 1 else 0) = b2n ((a == 4) && b) := by
  rw [h]; by_cases h1 : a = 4 <;> by_cases h2 : p <;> simp [b2n, h1, h2]
private lemma a0ny_ite_and2_eq_b2n (p q : Prop) [Decidable p] [Decidable q] {b1 b2 : Bool}
    (h1 : b1 = decide p) (h2 : b2 = decide q) :
    (if p ∧ q then 1 else 0) = b2n (b1 && b2) := by
  rw [h1, h2]; by_cases hp : p <;> by_cases hq : q <;> simp [b2n, hp, hq]

private lemma a0ny_bit512_pairIdx (a b : Fin 5) (hab : a ≠ b) (h34 : ¬((a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3))) :
    bit 512 (pairIdx a.1 b.1) = false := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide | (exfalso; exact h34 (Or.inl ⟨rfl, rfl⟩)) | (exfalso; exact h34 (Or.inr ⟨rfl, rfl⟩))

private lemma a0ny_sum_nb_comm (E : S) (A0 B0 : B) :
    ∑ y ∈ A0, (nb E y ∩ B0).card = ∑ v ∈ B0, (nb E v ∩ A0).card := by
  calc ∑ y ∈ A0, (nb E y ∩ B0).card
      = ∑ y ∈ A0, ∑ v ∈ B0, if ({y, v} : B) ∈ E then 1 else 0 := sum_congr rfl fun y _ => by
          rw [← sum_filter, card_eq_sum_ones]; congr 1; ext v; simp [mem_inter, mem_filter, mem_nb, and_comm]
    _ = ∑ v ∈ B0, ∑ y ∈ A0, if ({y, v} : B) ∈ E then 1 else 0 := sum_comm
    _ = ∑ v ∈ B0, (nb E v ∩ A0).card := sum_congr rfl fun v _ => by
          rw [← sum_filter, card_eq_sum_ones]; congr 1; ext y; simp [mem_inter, mem_filter, mem_nb, Finset.pair_comm, and_comm]

private lemma a0ny_bm_of_sum (b0 b1 b2 : Bool) (h : b2n b0 + b2n b1 + b2n b2 ≤ 1) :
    ∃ bi ≤ 3, bmOfIdx bi = b2n b0 + 2 * b2n b1 + 4 * b2n b2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> simp [b2n] at h ⊢
  · exact ⟨0, by omega, rfl⟩
  · exact ⟨3, by omega, rfl⟩
  · exact ⟨2, by omega, rfl⟩
  · exact ⟨1, by omega, rfl⟩

private lemma aux_ny_mT {t s : Nat} (h1 : s + 6 * t ≤ 120) (h2 : t ≤ 12) :
    t ≤ min 12 ((120 - s) / 6) := by omega

private lemma aux_ny_R0 {r0 pc mT totS mt : Nat} (h1 : r0 + 3 + pc ≤ mT) (h2 : 3 * r0 ≤ totS + mt) (h3 : r0 ≤ 12) :
    r0 ≤ min (mT - 3 - pc) (min ((totS + mt) / 3) 12) := by omega

private lemma aux_ny_uC2 {cb ce nd e5R eA tb sR au : Nat}
    (h1 : cb + ce + e5R + eA + sR + au ≤ 15) (h2 : nd ≤ e5R) (h3 : tb ≤ sR) :
    cb + ce + nd + eA + tb + au ≤ 15 := by omega

private lemma aux_ny_sumAc {sY sA p0 eA wy sa yy uc : Nat}
    (h1 : sY ≤ sA) (h2 : sA = p0 + 2 * eA + wy + 2 * yy) (h3 : wy ≤ sa) (h4 : uc + yy ≤ 15) :
    sY ≤ p0 + 2 * eA + sa + 2 * (15 - uc) := by omega


set_option maxHeartbeats 800000 in
private lemma a0_ny23_ex_B2
    {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c)
    {A : Assign} (hA : Valid c A) {x : V}
    {ws : Fin 5 → V} {is : Fin 3 → I} {Bs : Fin 3 → ↑(Triples M)} {TxL : B}
    (hws_inj : Function.Injective ws) (his_inj : Function.Injective is)
    (hws_W : ∀ k : Fin 5, ws k ∈ (univ : B) \ insert x (nb (remaining M A) x))
    (hWeq : (univ : B) \ insert x (nb (remaining M A) x) = {ws 0, ws 1, ws 2, ws 3, ws 4})
    (hTxL : TxL ∈ Triples L) (hTxL_notM : TxL ∉ M) (hTxL_ws : TxL = {x, ws 3, ws 4})
    (hA_xw : ∀ j : Fin 3, (({x, ws ⟨j.1, by omega⟩} : B), is j) ∈ A)
    (hBs_c : ∀ j : Fin 3, c (Bs j) = is j)
    {m0 m1 m2 ew forbE badE csz2 u0 u1 u2 u3 u4 : Nat}
    (hm_bits : ∀ (j : Fin 3) (k : Fin 5), bit (match j.1 with | 0 => m0 | 1 => m1 | _ => m2) k.1 = decide (ws k ∈ (Bs j).1))
    (hew_props : ew ≤ 511 ∧ bit ew 9 = false)
    (hew_pair : ∀ (a b : Fin 5), a ≠ b → bit ew (pairIdx a.1 b.1) = decide (({ws a, ws b} : B) ∈ remaining M A))
    (hforb_le : forbE ≤ 1023)
    (hforbE_def : forbE = or10 512 (or10 (maskForb m0) (or10 (maskForb m1) (maskForb m2))))
    (hbadE_def : badE = or10 ew forbE)
    (hu_bit : ∀ (k : Fin 5) (j : Fin 3), bit (match k.1 with | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | _ => u4) j.1 = decide (is j ∈ used c A (ws k)))
    (hcsz_bit : ∀ j : Fin 3, bit csz2 j.1 = decide (2 ≤ csz c (is j)))
    (hqd_le : ∀ k : Fin 5, qdW m0 m1 m2 k.1 ≤ ((Triples M).filter fun T => T.card = 4 ∧ ws k ∈ T).card)
    (hr_le_rdeg : ∀ k : Fin 5, (if 0 < ((A.filter fun p => p.2 ∉ used c A x).filter fun p => ws k ∈ p.1 ∧ (p.1 ∩ nb (remaining M A) x).Nonempty).card then rdeg M A (ws k) else degW ew k.1) ≤ rdeg M A (ws k))
    (hU_inter : ∀ k : Fin 5, (used c A (ws k) ∩ used c A x).card = pop3 (match k.1 with | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | _ => u4))
    (hused_F0_split : ∀ k : Fin 5, ((A.filter fun p => p.2 ∉ used c A x).filter fun p => ws k ∈ p.1 ∧ (p.1 ∩ nb (remaining M A) x).Nonempty).card + (tc c (ws k) \ used c A x).card ≤ (used c A (ws k) \ used c A x).card ∧ (used c A (ws k) \ used c A x).card ≤ 4)
    (j : Fin 3) :
    let E := remaining M A
    let Y := nb E x
    let AF := A.filter fun p => p.2 ∉ used c A x
    let pzS (w : V) : Assign := AF.filter fun p => w ∈ p.1 ∧ (p.1 ∩ Y).Nonempty
    let pOf (k : Fin 5) : Nat := (pzS (ws k)).card
    let rOf (k : Fin 5) : Nat := if 0 < pOf k then rdeg M A (ws k) else degW ew k.1
    let uOf (k : Fin 5) : Nat := match k.1 with | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | _ => u4
    let r11Of (k : Fin 5) : Nat := 11 - rOf k - 2 * tdLW k.1 - qdW m0 m1 m2 k.1 - pop3 (uOf k) - tdW m0 m1 m2 k.1 - pOf k
    ∃ S2 : Finset (↑(Triples M)),
      S2 ⊆ (cblk c (is j)).erase (Bs j) ∧ S2.card = b2n (bit csz2 j.1) ∧
      t2MinNy m0 m1 m2 csz2 badE u0 u1 u2 u3 u4 (decide (1 ≤ r11Of 0)) (decide (1 ≤ r11Of 1)) (decide (1 ≤ r11Of 2)) (decide (1 ≤ r11Of 3)) (decide (1 ≤ r11Of 4)) j.1 ≤ ∑ T ∈ S2, (T.1 ∩ Y).card ∧
      c2 (t2MinNy m0 m1 m2 csz2 badE u0 u1 u2 u3 u4 (decide (1 ≤ r11Of 0)) (decide (1 ≤ r11Of 1)) (decide (1 ≤ r11Of 2)) (decide (1 ≤ r11Of 3)) (decide (1 ≤ r11Of 4)) j.1) ≤ ∑ T ∈ S2, (T.1 ∩ Y).card.choose 2 := by
  intro E Y AF pzS pOf rOf uOf r11Of
  let W := (univ : B) \ insert x Y
  let mOf (j : Fin 3) : Nat := match j.1 with | 0 => m0 | 1 => m1 | _ => m2
  change W = {ws 0, ws 1, ws 2, ws 3, ws 4} at hWeq
  by_cases h2 : bit csz2 j.1 = true
  · have hge2 : 2 ≤ (cblk c (is j)).card := by rw [hcsz_bit j, decide_eq_true_eq] at h2; exact h2
    have hBmem : Bs j ∈ cblk c (is j) := mem_filter.mpr ⟨mem_attach _ _, hBs_c j⟩
    obtain ⟨T2, hT2⟩ := card_pos.mp (by rw [card_erase_of_mem hBmem]; omega : 0 < ((cblk c (is j)).erase (Bs j)).card)
    have hT2ne : T2 ≠ Bs j := (mem_erase.mp hT2).1
    have hT2c : c T2 = is j := (mem_filter.mp (mem_erase.mp hT2).2).2
    let s := a0_mask5 (decide (ws 0 ∈ T2.1)) (decide (ws 1 ∈ T2.1)) (decide (ws 2 ∈ T2.1)) (decide (ws 3 ∈ T2.1)) (decide (ws 4 ∈ T2.1))
    have hs_bits (k : Fin 5) : bit s k.1 = decide (ws k ∈ T2.1) := a0_bit_mask5_fin (fun t => decide (ws t ∈ T2.1)) k
    have hs_le31 : s ≤ 31 := (a0_bit_mask5 _ _ _ _ _).1
    have hb0 : bit s 0 = decide (ws 0 ∈ T2.1) := hs_bits 0
    have hb1 : bit s 1 = decide (ws 1 ∈ T2.1) := hs_bits 1
    have hb2 : bit s 2 = decide (ws 2 ∈ T2.1) := hs_bits 2
    have hb3 : bit s 3 = decide (ws 3 ∈ T2.1) := hs_bits 3
    have hb4 : bit s 4 = decide (ws 4 ∈ T2.1) := hs_bits 4
    have hs_pop : pop5 s = (T2.1 ∩ W).card := by
      have h1 : T2.1 ∩ W = W.filter (fun v => v ∈ T2.1) := by ext v; simp [and_comm]
      rw [h1, hWeq, card_eq_sum_ones, sum_filter, sum_insert (by simp [hws_inj.ne]), sum_insert (by simp [hws_inj.ne]),
          sum_insert (by simp [hws_inj.ne]), sum_pair (hws_inj.ne (by decide))]
      unfold pop5; rw [a0ny_ite_eq_b2n _ hb0, a0ny_ite_eq_b2n _ hb1, a0ny_ite_eq_b2n _ hb2, a0ny_ite_eq_b2n _ hb3, a0ny_ite_eq_b2n _ hb4]; clear * -; omega
    have hT2_disj_B : Disjoint T2.1 (Bs j).1 := disjoint_left.mpr fun v h1 h2 => hc T2 (Bs j) hT2ne ⟨v, mem_inter.mpr ⟨h1, h2⟩⟩ (hT2c.trans (hBs_c j).symm)
    have hT2_disj_xw : Disjoint ({x, ws ⟨j.1, by omega⟩} : B) T2.1 := ((hA.1 _ (hA_xw j)).2 T2 hT2c).symm
    have hk_ok (k : Fin 5) (hkT : ws k ∈ T2.1) : k.1 ≠ j.1 ∧ bit (mOf j) k.1 = false ∧ bit (uOf k) j.1 = true ∧ 1 ≤ r11Of k := by
      have hne : k.1 ≠ j.1 := fun h => disjoint_left.mp hT2_disj_xw (by simp [show ws k = ws ⟨j.1, by omega⟩ from congrArg ws (Fin.ext h)]) hkT
      have hnotB : ws k ∉ (Bs j).1 := fun h => disjoint_left.mp hT2_disj_B hkT h
      have hum : is j ∈ used c A (ws k) := mem_union_left _ (mem_tc.mpr ⟨T2, hkT, hT2c⟩)
      have htd_plus1 : tdW m0 m1 m2 k.1 + 1 ≤ td M (ws k) := by
        have hT2_ne_Bs (c0 : Fin 3) : T2 ≠ Bs c0 := fun h => hT2ne ((his_inj ((hBs_c c0).symm.trans (h ▸ hT2c))) ▸ h)
        let S_t : Finset (↑(Triples M)) := insert T2 ((univ.filter fun c0 : Fin 3 => ws k ∈ (Bs c0).1).image Bs)
        have hsub_t : S_t ⊆ ti (M := M) (ws k) := insert_subset (mem_filter.mpr ⟨mem_attach _ _, hkT⟩) fun B hB => by
          obtain ⟨c0, hc0, rfl⟩ := mem_image.mp hB; exact mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hc0).2⟩
        have hnot_in : T2 ∉ (univ.filter fun c0 : Fin 3 => ws k ∈ (Bs c0).1).image Bs := fun h => by
          obtain ⟨c0, _, hEq⟩ := mem_image.mp h; exact hT2_ne_Bs c0 hEq.symm
        have hcard_img : ((univ.filter fun c0 : Fin 3 => ws k ∈ (Bs c0).1).image Bs).card = tdW m0 m1 m2 k.1 := by
          rw [card_image_of_injOn fun a _ b _ h => his_inj ((hBs_c a).symm.trans ((congrArg c h).trans (hBs_c b))),
              card_eq_sum_ones, sum_filter, Fin.sum_univ_three]
          have hnot (c0 : Fin 3) : ws ⟨c0.1, by omega⟩ ∉ (Bs c0).1 := fun h => disjoint_left.mp ((hA.1 _ (hA_xw c0)).2 (Bs c0) (hBs_c c0)) h (by simp)
          have hm0' : bit m0 0 = decide (ws 0 ∈ (Bs 0).1) := hm_bits 0 0
          have hm1' : bit m1 1 = decide (ws 1 ∈ (Bs 1).1) := hm_bits 1 1
          have hm2' : bit m2 2 = decide (ws 2 ∈ (Bs 2).1) := hm_bits 2 2
          have hm0k : bit m0 k.1 = decide (ws k ∈ (Bs 0).1) := hm_bits 0 k
          have hm1k : bit m1 k.1 = decide (ws k ∈ (Bs 1).1) := hm_bits 1 k
          have hm2k : bit m2 k.1 = decide (ws k ∈ (Bs 2).1) := hm_bits 2 k
          rw [a0ny_tdW_fin m0 m1 m2 k (by rw [hm0']; exact decide_eq_false (hnot 0))
            (by rw [hm1']; exact decide_eq_false (hnot 1))
            (by rw [hm2']; exact decide_eq_false (hnot 2)), hm0k, hm1k, hm2k]
          simp only [b2n, decide_eq_true_eq]
        have hc' := card_le_card hsub_t; rw [card_insert_of_notMem hnot_in, hcard_img, ti_card] at hc'; exact hc'
      have hdbx := a0_d_bound_ex hM hTxL hTxL_notM (ws k)
      have htxl_eq : (if ws k ∈ TxL then 1 else 0) = tdLW k.1 := by
        have hws_ne_x : ∀ j : Fin 5, ws j ≠ x := fun j h => (mem_sdiff.mp (hws_W j)).2 (h.symm ▸ mem_insert_self x Y)
        rw [hTxL_ws]; fin_cases k <;> simp [tdLW, hws_inj.ne, hws_ne_x]
      rw [htxl_eq] at hdbx
      have hsp := residual_split hA (ws k); have huc := used_card hc hA (ws k); have hqd := hqd_le k
      have hrle := hr_le_rdeg k; have hU := hU_inter k; have husp := card_sdiff_add_card_inter (used c A (ws k)) (used c A x)
      have hF0s := hused_F0_split k
      refine ⟨hne, by rw [hm_bits j k, decide_eq_false_iff_not]; exact hnotB, by rw [hu_bit k j, decide_eq_true_eq]; exact hum, ?_⟩
      change rOf k ≤ rdeg M A (ws k) at hrle
      change (used c A (ws k) ∩ used c A x).card = pop3 (uOf k) at hU
      change pOf k + (tc c (ws k) \ used c A x).card ≤ (used c A (ws k) \ used c A x).card ∧ (used c A (ws k) \ used c A x).card ≤ 4 at hF0s
      have hr11 : r11Of k = 11 - rOf k - 2 * tdLW k.1 - qdW m0 m1 m2 k.1 - pop3 (uOf k) - tdW m0 m1 m2 k.1 - pOf k := rfl
      clear * - htd_plus1 hdbx hsp huc hqd hrle hU husp hF0s hr11; omega
    have hdisj_s : disj10 (maskForb s) badE = true := by
      rw [disj10_iff]; intro e he
      have hpair_bad (a b : Fin 5) (hab : a ≠ b) (ha : ws a ∈ T2.1) (hb : ws b ∈ T2.1) : bit badE (pairIdx a.1 b.1) = false := by
        have hlt10 : pairIdx a.1 b.1 < 10 := a0ny_pairIdx_lt10 a b hab
        rw [hbadE_def, bit_or10_eq ew forbE (by omega) hforb_le _ hlt10, Bool.or_eq_false_iff]; constructor
        · rw [hew_pair a b hab, decide_eq_false_iff_not]; exact fun hE => E19H4Absorb7Pd9.lin_disj_pair_triple hL hM (T := T2) (hws_inj.ne hab) ha hb (mem_sdiff.mp hE).1
        · have hnot512 : bit 512 (pairIdx a.1 b.1) = false := by
            have hne : T2.1 ≠ TxL := fun h => hTxL_notM (h ▸ (mem_filter.mp T2.2).1)
            have hlin := QuadFrame.linear hL T2.1 (QuadCore.subset hM (mem_filter.mp T2.2).1) TxL (mem_filter.mp hTxL).1 hne
            have hnot34 : ¬ (ws 3 ∈ T2.1 ∧ ws 4 ∈ T2.1) := fun ⟨h3, h4⟩ => by
              have hsub : ({ws 3, ws 4} : B) ⊆ T2.1 ∩ TxL := fun u hu => mem_inter.mpr ⟨by rcases (show u = ws 3 ∨ u = ws 4 by simpa using hu) with rfl | rfl <;> assumption, by rw [hTxL_ws]; rcases (show u = ws 3 ∨ u = ws 4 by simpa using hu) with rfl | rfl <;> simp⟩
              have hc' := (card_le_card hsub).trans hlin; rw [card_pair (hws_inj.ne (by decide))] at hc'; omega
            exact a0ny_bit512_pairIdx a b hab (by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exact hnot34 ⟨ha, hb⟩; exact hnot34 ⟨hb, ha⟩)
          have hnotM (c0 : Fin 3) : bit (maskForb (mOf c0)) (pairIdx a.1 b.1) = false := by
            have hT2neB : T2.1 ≠ (Bs c0).1 := fun h => hT2ne ((his_inj ((hBs_c c0).symm.trans ((Subtype.ext h : T2 = Bs c0) ▸ hT2c))) ▸ (Subtype.ext h))
            have hlin := QuadFrame.linear hL T2.1 (QuadCore.subset hM (mem_filter.mp T2.2).1) (Bs c0).1 (QuadCore.subset hM (mem_filter.mp (Bs c0).2).1) hT2neB
            have hnotAB : ¬ (ws a ∈ (Bs c0).1 ∧ ws b ∈ (Bs c0).1) := fun ⟨h1, h2⟩ => by
              have hsub : ({ws a, ws b} : B) ⊆ T2.1 ∩ (Bs c0).1 := fun u hu => mem_inter.mpr ⟨by rcases (show u = ws a ∨ u = ws b by simpa using hu) with rfl | rfl <;> assumption, by rcases (show u = ws a ∨ u = ws b by simpa using hu) with rfl | rfl <;> assumption⟩
              have hc' := (card_le_card hsub).trans hlin; rw [card_pair (hws_inj.ne hab)] at hc'; omega
            rw [a0ny_maskForb_pair a b hab (mOf c0), hm_bits c0 a, hm_bits c0 b]
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
            exact not_and_or.mp hnotAB
          rw [hforbE_def]
          rw [bit_or10_eq 512 _ (by omega) (or10_le _ _) _ hlt10, hnot512, Bool.false_or,
              bit_or10_eq (maskForb m0) _ (maskForb_le _) (or10_le _ _) _ hlt10, show bit (maskForb m0) _ = false from hnotM 0, Bool.false_or,
              bit_or10_eq (maskForb m1) (maskForb m2) (maskForb_le _) (maskForb_le _) _ hlt10, show bit (maskForb m1) _ = false from hnotM 1, show bit (maskForb m2) _ = false from hnotM 2]; rfl
      have hmf := a0ny_maskForb_bits s
      interval_cases e
      · rw [hmf.1, hb0, hb1]; by_cases h1 : ws 0 ∈ T2.1 <;> by_cases h2 : ws 1 ∈ T2.1 <;> simp [h1, h2]; exact hpair_bad 0 1 (by decide) h1 h2
      · rw [hmf.2.1, hb0, hb2]; by_cases h1 : ws 0 ∈ T2.1 <;> by_cases h2 : ws 2 ∈ T2.1 <;> simp [h1, h2]; exact hpair_bad 0 2 (by decide) h1 h2
      · rw [hmf.2.2.1, hb0, hb3]; by_cases h1 : ws 0 ∈ T2.1 <;> by_cases h2 : ws 3 ∈ T2.1 <;> simp [h1, h2]; exact hpair_bad 0 3 (by decide) h1 h2
      · rw [hmf.2.2.2.1, hb0, hb4]; by_cases h1 : ws 0 ∈ T2.1 <;> by_cases h2 : ws 4 ∈ T2.1 <;> simp [h1, h2]; exact hpair_bad 0 4 (by decide) h1 h2
      · rw [hmf.2.2.2.2.1, hb1, hb2]; by_cases h1 : ws 1 ∈ T2.1 <;> by_cases h2 : ws 2 ∈ T2.1 <;> simp [h1, h2]; exact hpair_bad 1 2 (by decide) h1 h2
      · rw [hmf.2.2.2.2.2.1, hb1, hb3]; by_cases h1 : ws 1 ∈ T2.1 <;> by_cases h2 : ws 3 ∈ T2.1 <;> simp [h1, h2]; exact hpair_bad 1 3 (by decide) h1 h2
      · rw [hmf.2.2.2.2.2.2.1, hb1, hb4]; by_cases h1 : ws 1 ∈ T2.1 <;> by_cases h2 : ws 4 ∈ T2.1 <;> simp [h1, h2]; exact hpair_bad 1 4 (by decide) h1 h2
      · rw [hmf.2.2.2.2.2.2.2.1, hb2, hb3]; by_cases h1 : ws 2 ∈ T2.1 <;> by_cases h2 : ws 3 ∈ T2.1 <;> simp [h1, h2]; exact hpair_bad 2 3 (by decide) h1 h2
      · rw [hmf.2.2.2.2.2.2.2.2.1, hb2, hb4]; by_cases h1 : ws 2 ∈ T2.1 <;> by_cases h2 : ws 4 ∈ T2.1 <;> simp [h1, h2]; exact hpair_bad 2 4 (by decide) h1 h2
      · rw [hmf.2.2.2.2.2.2.2.2.2, hb3, hb4]; by_cases h1 : ws 3 ∈ T2.1 <;> by_cases h2 : ws 4 ∈ T2.1 <;> simp [h1, h2]; exact hpair_bad 3 4 (by decide) h1 h2
    have ht2_le : t2MinNy m0 m1 m2 csz2 badE u0 u1 u2 u3 u4 (decide (1 ≤ r11Of 0)) (decide (1 ≤ r11Of 1)) (decide (1 ≤ r11Of 2)) (decide (1 ≤ r11Of 3)) (decide (1 ≤ r11Of 4)) j.1 ≤ (T2.1 ∩ Y).card := by
      unfold t2MinNy; rw [h2]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hmc_eq : (if j.1 == 0 then m0 else if j.1 == 1 then m1 else m2) = mOf j := by fin_cases j <;> rfl
      rw [hmc_eq]
      have hb5 := bit_mask5 (0 != j.1 && !bit (mOf j) 0 && bit u0 j.1 && decide (1 ≤ r11Of 0))
        (1 != j.1 && !bit (mOf j) 1 && bit u1 j.1 && decide (1 ≤ r11Of 1))
        (2 != j.1 && !bit (mOf j) 2 && bit u2 j.1 && decide (1 ≤ r11Of 2))
        (!bit (mOf j) 3 && bit u3 j.1 && decide (1 ≤ r11Of 3))
        (!bit (mOf j) 4 && bit u4 j.1 && decide (1 ≤ r11Of 4))
      have heq5 : b2n (0 != j.1 && !bit (mOf j) 0 && bit u0 j.1 && decide (1 ≤ r11Of 0)) +
          b2n (1 != j.1 && !bit (mOf j) 1 && bit u1 j.1 && decide (1 ≤ r11Of 1)) * 2 +
          b2n (2 != j.1 && !bit (mOf j) 2 && bit u2 j.1 && decide (1 ≤ r11Of 2)) * 4 +
          b2n (!bit (mOf j) 3 && bit u3 j.1 && decide (1 ≤ r11Of 3)) * 8 +
          b2n (!bit (mOf j) 4 && bit u4 j.1 && decide (1 ≤ r11Of 4)) * 16 =
          b2n (0 != j.1 && !bit (mOf j) 0 && bit u0 j.1 && decide (1 ≤ r11Of 0)) +
          2 * b2n (1 != j.1 && !bit (mOf j) 1 && bit u1 j.1 && decide (1 ≤ r11Of 1)) +
          4 * b2n (2 != j.1 && !bit (mOf j) 2 && bit u2 j.1 && decide (1 ≤ r11Of 2)) +
          8 * b2n (!bit (mOf j) 3 && bit u3 j.1 && decide (1 ≤ r11Of 3)) +
          16 * b2n (!bit (mOf j) 4 && bit u4 j.1 && decide (1 ≤ r11Of 4)) := by ring
      have hsub_w : sub5 s (b2n (0 != j.1 && !bit (mOf j) 0 && bit u0 j.1 && decide (1 ≤ r11Of 0)) + b2n (1 != j.1 && !bit (mOf j) 1 && bit u1 j.1 && decide (1 ≤ r11Of 1)) * 2 + b2n (2 != j.1 && !bit (mOf j) 2 && bit u2 j.1 && decide (1 ≤ r11Of 2)) * 4 + b2n (!bit (mOf j) 3 && bit u3 j.1 && decide (1 ≤ r11Of 3)) * 8 + b2n (!bit (mOf j) 4 && bit u4 j.1 && decide (1 ≤ r11Of 4)) * 16) = true := by
        rw [heq5]; refine sub5_of_bits ?_ ?_ ?_ ?_ ?_
        · intro h; rw [hb0, decide_eq_true_eq] at h; obtain ⟨h1, h2, h3, h4⟩ := hk_ok 0 h; change 0 ≠ j.1 at h1; change bit (mOf j) 0 = false at h2; change bit u0 j.1 = true at h3; rw [hb5.2.1]; simp [bne_iff_ne, h1, h2, h3, h4]
        · intro h; rw [hb1, decide_eq_true_eq] at h; obtain ⟨h1, h2, h3, h4⟩ := hk_ok 1 h; change 1 ≠ j.1 at h1; change bit (mOf j) 1 = false at h2; change bit u1 j.1 = true at h3; rw [hb5.2.2.1]; simp [bne_iff_ne, h1, h2, h3, h4]
        · intro h; rw [hb2, decide_eq_true_eq] at h; obtain ⟨h1, h2, h3, h4⟩ := hk_ok 2 h; change 2 ≠ j.1 at h1; change bit (mOf j) 2 = false at h2; change bit u2 j.1 = true at h3; rw [hb5.2.2.2.1]; simp [bne_iff_ne, h1, h2, h3, h4]
        · intro h; rw [hb3, decide_eq_true_eq] at h; obtain ⟨_, h2, h3, h4⟩ := hk_ok 3 h; change bit (mOf j) 3 = false at h2; change bit u3 j.1 = true at h3; rw [hb5.2.2.2.2.1]; simp [h2, h3, h4]
        · intro h; rw [hb4, decide_eq_true_eq] at h; obtain ⟨_, h2, h3, h4⟩ := hk_ok 4 h; change bit (mOf j) 4 = false at h2; change bit u4 j.1 = true at h3; rw [hb5.2.2.2.2.2]; simp [h2, h3, h4]
      have hmi := maxIndepW_ge hs_le31 hsub_w hdisj_s
      have h3 : 3 ≤ T2.1.card := (mem_filter.mp T2.2).2
      have hxT2 : x ∉ T2.1 := fun h => disjoint_left.mp hT2_disj_xw (by simp) h
      have hdWY : Disjoint (T2.1 ∩ W) (T2.1 ∩ Y) := disjoint_left.mpr fun u h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_insert_of_mem (mem_inter.mp h2).2)
      have huWY : (T2.1 ∩ W) ∪ (T2.1 ∩ Y) = T2.1 := by
        ext u; simp only [mem_union, mem_inter]; constructor; · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hu; by_cases huY : u ∈ Y; · exact Or.inr ⟨hu, huY⟩
          · exact Or.inl ⟨hu, mem_sdiff.mpr ⟨mem_univ u, by simp [show u ≠ x from fun h => hxT2 (h ▸ hu), huY]⟩⟩
      have hc' := card_union_of_disjoint hdWY; rw [huWY, ← hs_pop] at hc'; omega
    refine ⟨{T2}, singleton_subset_iff.mpr hT2, by simp [h2, b2n], by simpa using ht2_le, ?_⟩
    simpa [c2_eq_choose] using Nat.choose_le_choose 2 ht2_le
  · have hf : bit csz2 j.1 = false := Bool.eq_false_iff.mpr h2
    refine ⟨∅, empty_subset _, by simp [hf, b2n], ?_, ?_⟩
    · unfold t2MinNy; rw [hf]; simp
    · unfold t2MinNy; rw [hf]; simp [c2]


private lemma a0ny_sum_four {α : Type*} [DecidableEq α] {f0 f1 f2 f3 : α}
    (h01 : f0 ≠ f1) (h02 : f0 ≠ f2) (h03 : f0 ≠ f3) (h12 : f1 ≠ f2) (h13 : f1 ≠ f3) (h23 : f2 ≠ f3)
    (g : α → Nat) : ∑ a ∈ ({f0, f1, f2, f3} : Finset α), g a = g f0 + g f1 + g f2 + g f3 := by
  rw [sum_insert (by simp [h01, h02, h03]), sum_insert (by simp [h12, h13]), sum_pair h23]; omega

set_option maxHeartbeats 800000 in
private lemma a0_ny23_P_and_tbl (hDp : DpNyOk)
    {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) (hpos : ∀ i : I, 1 ≤ csz c i)
    {A : Assign} (hA : Valid c A) {x : V}
    {ws : Fin 5 → V} {is : Fin 3 → I}
    (his_inj : Function.Injective is)
    (hYcard : (nb (remaining M A) x).card = 6)
    (hF0_card : ((univ : Finset I) \ used c A x).card = 4)
    (hF0_sub_Y : ∀ y ∈ nb (remaining M A) x, (univ : Finset I) \ used c A x ⊆ used c A y)
    (husedx : used c A x = {is 0, is 1, is 2})
    (hY5_ge2 : 2 ≤ (a0_Y5 M c A x).card) (hY5_le3 : (a0_Y5 M c A x).card ≤ 3)
    (heAY_rng : ((a0_Y5 M c A x).card + 1) / 2 ≤ (a0_AY M c A x).card ∧ (a0_AY M c A x).card ≤ c2 (a0_Y5 M c A x).card)
    {m0 m1 m2 ew csz2 u0 u1 u2 u3 u4 : Nat}
    (hcsz_bit : ∀ j : Fin 3, bit csz2 j.1 = decide (2 ≤ csz c (is j)))
    (hsum_W : ∀ f : V → Nat, ∑ w ∈ (univ : B) \ insert x (nb (remaining M A) x), f w = f (ws 0) + f (ws 1) + f (ws 2) + f (ws 3) + f (ws 4))
    (hAF_WY_card : ((A.filter fun p => p.2 ∉ used c A x).filter fun p =>
      (p.1 ∩ ((univ : B) \ insert x (nb (remaining M A) x))).Nonempty ∧ (p.1 ∩ nb (remaining M A) x).Nonempty).card =
      ((A.filter fun p => p.2 ∉ used c A x).filter fun p => ws 0 ∈ p.1 ∧ (p.1 ∩ nb (remaining M A) x).Nonempty).card +
      ((A.filter fun p => p.2 ∉ used c A x).filter fun p => ws 1 ∈ p.1 ∧ (p.1 ∩ nb (remaining M A) x).Nonempty).card +
      ((A.filter fun p => p.2 ∉ used c A x).filter fun p => ws 2 ∈ p.1 ∧ (p.1 ∩ nb (remaining M A) x).Nonempty).card +
      ((A.filter fun p => p.2 ∉ used c A x).filter fun p => ws 3 ∈ p.1 ∧ (p.1 ∩ nb (remaining M A) x).Nonempty).card +
      ((A.filter fun p => p.2 ∉ used c A x).filter fun p => ws 4 ∈ p.1 ∧ (p.1 ∩ nb (remaining M A) x).Nonempty).card)
    (hused_F0_split : ∀ k : Fin 5,
      ((A.filter fun p => p.2 ∉ used c A x).filter fun p => ws k ∈ p.1 ∧ (p.1 ∩ nb (remaining M A) x).Nonempty).card +
      (tc c (ws k) \ used c A x).card ≤ (used c A (ws k) \ used c A x).card ∧
      (used c A (ws k) \ used c A x).card ≤ 4)
    (hrr11_k : ∀ k : Fin 5,
      let Y := nb (remaining M A) x
      let AF := A.filter fun p => p.2 ∉ used c A x
      let p := (AF.filter fun p => ws k ∈ p.1 ∧ (p.1 ∩ Y).Nonempty).card
      let rr := if 0 < p then rdeg M A (ws k) else degW ew k.1 + (nb (remaining M A) (ws k) ∩ a0_Y5 M c A x).card
      let u := match k.1 with | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | _ => u4
      rr + 2 * tdLW k.1 + qdW m0 m1 m2 k.1 + pop3 u + tdW m0 m1 m2 k.1 + p + 2 * (tc c (ws k) \ used c A x).card ≤ 11) :
    let E := remaining M A
    let Y := nb E x
    let W := (univ : B) \ insert x Y
    let AY := a0_AY M c A x
    let eAY := AY.card
    let AF := A.filter fun p => p.2 ∉ used c A x
    let pzS (w : V) : Assign := AF.filter fun p => w ∈ p.1 ∧ (p.1 ∩ Y).Nonempty
    let pOf (k : Fin 5) : Nat := (pzS (ws k)).card
    let p0 := pOf 0; let p1 := pOf 1; let p2 := pOf 2; let p3 := pOf 3; let p4 := pOf 4
    let rrOf (k : Fin 5) : Nat := if 0 < pOf k then rdeg M A (ws k) else degW ew k.1 + (nb E (ws k) ∩ a0_Y5 M c A x).card
    let rr0 := rrOf 0; let rr1 := rrOf 1; let rr2 := rrOf 2; let rr3 := rrOf 3; let rr4 := rrOf 4
    let P := p0 + p1 + p2 + p3 + p4
    let R0S := (Triples M).attach.filter fun b => c b ∉ used c A x
    let sumMtE :=
      min (4 - p0) ((11 - rr0 - qdW m0 m1 m2 0 - pop3 u0 - tdW m0 m1 m2 0 - p0) / 2) +
      min (4 - p1) ((11 - rr1 - qdW m0 m1 m2 1 - pop3 u1 - tdW m0 m1 m2 1 - p1) / 2) +
      min (4 - p2) ((11 - rr2 - qdW m0 m1 m2 2 - pop3 u2 - tdW m0 m1 m2 2 - p2) / 2) +
      min (4 - p3) ((11 - rr3 - 2 - qdW m0 m1 m2 3 - pop3 u3 - tdW m0 m1 m2 3 - p3) / 2) +
      min (4 - p4) ((11 - rr4 - 2 - qdW m0 m1 m2 4 - pop3 u4 - tdW m0 m1 m2 4 - p4) / 2)
    P ≤ 15 ∧ 4 ≤ R0S.card ∧ R0S.card + 3 + pop3 csz2 ≤ (Triples M).card ∧
    ∑ T ∈ R0S, (T.1 ∩ Y).card = 24 - P - 2 * eAY ∧
    3 * R0S.card ≤ (24 - P - 2 * eAY) + sumMtE ∧
    ∀ Rmax, R0S.card ≤ Rmax → Rmax ≤ 12 → tbl4Ny P eAY Rmax ≤ ∑ T ∈ R0S, (T.1 ∩ Y).card.choose 2 := by
  intro E Y W AY eAY AF pzS pOf p0 p1 p2 p3 p4 rrOf rr0 rr1 rr2 rr3 rr4 P R0S sumMtE
  let F0 : Finset I := univ \ used c A x
  let Y5 := a0_Y5 M c A x
  let nY5 := Y5.card
  let AF_WY : Assign := AF.filter fun p => (p.1 ∩ W).Nonempty ∧ (p.1 ∩ Y).Nonempty
  let uOf (k : Fin 5) : Nat := match k.1 with | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | _ => u4
  change F0.card = 4 at hF0_card
  change ∀ y ∈ Y, F0 ⊆ used c A y at hF0_sub_Y
  change AF_WY.card = P at hAF_WY_card
  have hw_all_11 := hrr11_k
  obtain ⟨f0, f1, f2, f3, hf01, hf02, hf03, hf12, hf13, hf23, hF0_eq⟩ := card_eq_four_ext hF0_card
  have hf_mem (f : I) (h : f = f0 ∨ f = f1 ∨ f = f2 ∨ f = f3) : f ∈ F0 := by rw [hF0_eq]; rcases h with rfl | rfl | rfl | rfl <;> simp
  have hcol_stats (f : I) (hf : f ∈ F0) :
      let pf := (AF_WY.filter fun p => p.2 = f).card
      let qf := (AY.filter fun p => p.2 = f).card
      let kf := csz c f
      pf + 2 * qf ≤ 6 ∧ 1 ≤ kf ∧ kf ≤ 3 ∧ 2 * pf + 2 * qf + 3 * kf ≤ 11 ∧
      ∑ T ∈ cblk c f, (T.1 ∩ Y).card = 6 - pf - 2 * qf ∧
      minC2 kf (6 - pf - 2 * qf) ≤ ∑ T ∈ cblk c f, (T.1 ∩ Y).card.choose 2 := by
    intro pf qf kf
    have hkf1 : 1 ≤ kf := hpos f
    have h2p2q3k : 2 * pf + 2 * qf + 3 * kf ≤ 11 := by
      let S_p := (AF_WY.filter fun p => p.2 = f).biUnion Prod.fst
      let S_q := (AY.filter fun p => p.2 = f).biUnion Prod.fst
      let S_t := (cblk c f).biUnion Subtype.val
      have hc_p : S_p.card = 2 * pf := by
        rw [card_biUnion]
        · calc ∑ p ∈ AF_WY.filter (fun p => p.2 = f), p.1.card = ∑ _p ∈ AF_WY.filter (fun p => p.2 = f), 2 :=
                sum_congr rfl fun p hp => pair2 (hA.1 p (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1).1
            _ = 2 * pf := by rw [sum_const, smul_eq_mul, mul_comm]
        · intro p hp q hq hne; exact (hA.2 p (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1 q (mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).1 hne).2 ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
      have hc_q : S_q.card = 2 * qf := by
        rw [card_biUnion]
        · calc ∑ p ∈ AY.filter (fun p => p.2 = f), p.1.card = ∑ _p ∈ AY.filter (fun p => p.2 = f), 2 :=
                sum_congr rfl fun p hp => pair2 (hA.1 p (mem_filter.mp (mem_filter.mp hp).1).1).1
            _ = 2 * qf := by simp [qf, mul_comm]
        · intro p hp q hq hne; exact (hA.2 p (mem_filter.mp (mem_filter.mp hp).1).1 q (mem_filter.mp (mem_filter.mp hq).1).1 hne).2 ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
      have hc_t : 3 * kf ≤ S_t.card := by
        rw [card_biUnion]
        · calc 3 * kf = ∑ _T ∈ cblk c f, 3 := by rw [sum_const, smul_eq_mul, mul_comm]; rfl
            _ ≤ ∑ T ∈ cblk c f, T.1.card := sum_le_sum fun T _ => (mem_filter.mp T.2).2
        · intro a ha b hb hne; exact disjoint_left.mpr fun v h1 h2 => hc a b hne ⟨v, mem_inter.mpr ⟨h1, h2⟩⟩ ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
      have hd_pq : Disjoint S_p S_q := disjoint_left.mpr fun v h1 h2 => by
        obtain ⟨p, hp, hvp⟩ := mem_biUnion.mp h1; obtain ⟨q, hq, hvq⟩ := mem_biUnion.mp h2
        have hne : p ≠ q := fun h => by
          obtain ⟨_, ⟨w, hw⟩, _⟩ := mem_filter.mp (mem_filter.mp hp).1
          exact (mem_sdiff.mp (mem_inter.mp hw).2).2 (mem_insert_of_mem ((mem_filter.mp (mem_filter.mp hq).1).2.2 (h ▸ (mem_inter.mp hw).1)))
        exact disjoint_left.mp ((hA.2 p (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1 q (mem_filter.mp (mem_filter.mp hq).1).1 hne).2 ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)) hvp hvq
      have hd_pqt : Disjoint (S_p ∪ S_q) S_t := disjoint_left.mpr fun v h1 h2 => by
        obtain ⟨T, hT, hvT⟩ := mem_biUnion.mp h2
        rcases mem_union.mp h1 with h | h
        · obtain ⟨p, hp, hvp⟩ := mem_biUnion.mp h
          exact disjoint_left.mp ((hA.1 p (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1).2 T ((mem_filter.mp hT).2.trans (mem_filter.mp hp).2.symm)) hvT hvp
        · obtain ⟨q, hq, hvq⟩ := mem_biUnion.mp h
          exact disjoint_left.mp ((hA.1 q (mem_filter.mp (mem_filter.mp hq).1).1).2 T ((mem_filter.mp hT).2.trans (mem_filter.mp hq).2.symm)) hvT hvq
      have hsub : (S_p ∪ S_q) ∪ S_t ⊆ (univ : B).erase x := fun v hv => mem_erase.mpr ⟨fun h => by
        subst h; rcases mem_union.mp hv with h1 | h2
        · rcases mem_union.mp h1 with h | h
          · obtain ⟨p, hp, hxp⟩ := mem_biUnion.mp h; exact (mem_sdiff.mp hf).2 (mem_union_right _ (mem_pc.mpr ⟨p, (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1, hxp, (mem_filter.mp hp).2⟩))
          · obtain ⟨q, hq, hxq⟩ := mem_biUnion.mp h; exact (mem_sdiff.mp hf).2 (mem_union_right _ (mem_pc.mpr ⟨q, (mem_filter.mp (mem_filter.mp hq).1).1, hxq, (mem_filter.mp hq).2⟩))
        · obtain ⟨T, hT, hxT⟩ := mem_biUnion.mp h2; exact (mem_sdiff.mp hf).2 (mem_union_left _ (mem_tc.mpr ⟨T, hxT, (mem_filter.mp hT).2⟩)), mem_univ v⟩
      have hc' := card_le_card hsub
      rw [card_union_of_disjoint hd_pqt, card_union_of_disjoint hd_pq, hc_p, hc_q, card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin] at hc'; omega
    have hkf3 : kf ≤ 3 := by omega
    have hYcov : pf + 2 * qf + ∑ T ∈ cblk c f, (T.1 ∩ Y).card = 6 := by
      let Y_p := (AF_WY.filter fun p => p.2 = f).biUnion fun p => p.1 ∩ Y
      let Y_q := (AY.filter fun p => p.2 = f).biUnion fun p => p.1 ∩ Y
      let Y_t := (cblk c f).biUnion fun T => T.1 ∩ Y
      have hc_Yp : Y_p.card = pf := by
        rw [card_biUnion]
        · calc ∑ p ∈ AF_WY.filter (fun p => p.2 = f), (p.1 ∩ Y).card = ∑ _p ∈ AF_WY.filter (fun p => p.2 = f), 1 := sum_congr rfl fun p hp => by
                obtain ⟨hpWY, _⟩ := mem_filter.mp hp; obtain ⟨hpAF, ⟨w, hw⟩, ⟨y, hy⟩⟩ := mem_filter.mp hpWY; have hpA := (mem_filter.mp hpAF).1
                have hwy : w ≠ y := fun h => (mem_sdiff.mp (mem_inter.mp hw).2).2 (mem_insert_of_mem (h ▸ (mem_inter.mp hy).2))
                have hpeq : p.1 = {w, y} := by obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 p hpA).1) (mem_inter.mp hw).1; rw [hz, (show y = w ∨ y = z by simpa [hz] using (mem_inter.mp hy).1).resolve_left hwy.symm]
                have hwY : w ∉ Y := fun h => (mem_sdiff.mp (mem_inter.mp hw).2).2 (mem_insert_of_mem h)
                have : p.1 ∩ Y = {y} := by rw [hpeq]; ext u; simp [(mem_inter.mp hy).2, hwY]
                rw [this, card_singleton]
            _ = pf := by simp [pf]
        · intro p hp q hq hne; exact Disjoint.mono inter_subset_left inter_subset_left
            ((hA.2 p (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1 q (mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).1 hne).2 ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm))
      have hc_Yq : Y_q.card = 2 * qf := by
        rw [card_biUnion]
        · calc ∑ p ∈ AY.filter (fun p => p.2 = f), (p.1 ∩ Y).card = ∑ _p ∈ AY.filter (fun p => p.2 = f), 2 := sum_congr rfl fun p hp => by
                rw [inter_eq_left.mpr (mem_filter.mp (mem_filter.mp hp).1).2.2, pair2 (hA.1 p (mem_filter.mp (mem_filter.mp hp).1).1).1]
            _ = 2 * qf := by simp [qf, mul_comm]
        · intro p hp q hq hne; exact Disjoint.mono inter_subset_left inter_subset_left
            ((hA.2 p (mem_filter.mp (mem_filter.mp hp).1).1 q (mem_filter.mp (mem_filter.mp hq).1).1 hne).2 ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm))
      have hc_Yt : Y_t.card = ∑ T ∈ cblk c f, (T.1 ∩ Y).card :=
        card_biUnion fun a ha b hb hne => disjoint_left.mpr fun v h1 h2 => hc a b hne ⟨v, mem_inter.mpr ⟨(mem_inter.mp h1).1, (mem_inter.mp h2).1⟩⟩ ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
      have hd_pq : Disjoint Y_p Y_q := disjoint_left.mpr fun v h1 h2 => by
        obtain ⟨p, hp, hvp⟩ := mem_biUnion.mp h1; obtain ⟨q, hq, hvq⟩ := mem_biUnion.mp h2
        have hne : p ≠ q := fun h => by
          obtain ⟨_, ⟨w, hw⟩, _⟩ := mem_filter.mp (mem_filter.mp hp).1
          exact (mem_sdiff.mp (mem_inter.mp hw).2).2 (mem_insert_of_mem ((mem_filter.mp (mem_filter.mp hq).1).2.2 (h ▸ (mem_inter.mp hw).1)))
        exact disjoint_left.mp ((hA.2 p (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1 q (mem_filter.mp (mem_filter.mp hq).1).1 hne).2 ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)) (mem_inter.mp hvp).1 (mem_inter.mp hvq).1
      have hd_pqt : Disjoint (Y_p ∪ Y_q) Y_t := disjoint_left.mpr fun v h1 h2 => by
        obtain ⟨T, hT, hvT⟩ := mem_biUnion.mp h2
        rcases mem_union.mp h1 with h | h
        · obtain ⟨p, hp, hvp⟩ := mem_biUnion.mp h
          exact disjoint_left.mp ((hA.1 p (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1).2 T ((mem_filter.mp hT).2.trans (mem_filter.mp hp).2.symm)) (mem_inter.mp hvT).1 (mem_inter.mp hvp).1
        · obtain ⟨q, hq, hvq⟩ := mem_biUnion.mp h
          exact disjoint_left.mp ((hA.1 q (mem_filter.mp (mem_filter.mp hq).1).1).2 T ((mem_filter.mp hT).2.trans (mem_filter.mp hq).2.symm)) (mem_inter.mp hvT).1 (mem_inter.mp hvq).1
      have hun : (Y_p ∪ Y_q) ∪ Y_t = Y := by
        refine Subset.antisymm (union_subset (union_subset (biUnion_subset.mpr fun _ _ => inter_subset_right) (biUnion_subset.mpr fun _ _ => inter_subset_right)) (biUnion_subset.mpr fun _ _ => inter_subset_right)) ?_
        intro y hy
        rcases mem_union.mp (hF0_sub_Y y hy hf) with htc | hpc
        · obtain ⟨T, hyT, hTc⟩ := mem_tc.mp htc
          exact mem_union_right _ (mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, hTc⟩, mem_inter.mpr ⟨hyT, hy⟩⟩)
        · obtain ⟨p, hpA, hyp, hpf⟩ := mem_pc.mp hpc
          obtain ⟨z, _, hpeq⟩ := ends (pair2 (hA.1 p hpA).1) hyp
          have hzx : z ≠ x := fun h => (mem_sdiff.mp (mem_nb.mp hy)).2 (mem_image.mpr ⟨p, hpA, (h ▸ hpeq).trans (Finset.pair_comm y x)⟩)
          by_cases hzY : z ∈ Y
          · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_filter.mpr ⟨hpA, hpf ▸ (mem_sdiff.mp hf).2, fun v hv => by rcases (show v = y ∨ v = z by simpa [hpeq] using hv) with rfl | rfl; exact hy; exact hzY⟩, hpf⟩, mem_inter.mpr ⟨hyp, hy⟩⟩))
          · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hpA, hpf ▸ (mem_sdiff.mp hf).2⟩, ⟨z, mem_inter.mpr ⟨by simp [hpeq], mem_sdiff.mpr ⟨mem_univ z, by simp [hzx, hzY]⟩⟩⟩, ⟨y, mem_inter.mpr ⟨hyp, hy⟩⟩⟩, hpf⟩, mem_inter.mpr ⟨hyp, hy⟩⟩))
      have hc' := card_union_of_disjoint hd_pqt; rw [card_union_of_disjoint hd_pq, hun, hc_Yp, hc_Yq, hc_Yt, hYcard] at hc'; omega
    have hmc2 := minC2_le_sum_choose2 (cblk c f) (fun T => (T.1 ∩ Y).card)
      (fun T _ => (card_le_card inter_subset_left).trans (QuadFrame.maxSize hL _ (QuadCore.subset hM (mem_filter.mp T.2).1))) hkf1
    rw [show ∑ T ∈ cblk c f, (T.1 ∩ Y).card = 6 - pf - 2 * qf by omega] at hmc2
    exact ⟨by omega, hkf1, hkf3, h2p2q3k, by omega, hmc2⟩
  have hs0 := hcol_stats f0 (hf_mem f0 (Or.inl rfl))
  have hs1 := hcol_stats f1 (hf_mem f1 (Or.inr (Or.inl rfl)))
  have hs2 := hcol_stats f2 (hf_mem f2 (Or.inr (Or.inr (Or.inl rfl))))
  have hs3 := hcol_stats f3 (hf_mem f3 (Or.inr (Or.inr (Or.inr rfl))))
  have hP_sum : (AF_WY.filter fun p => p.2 = f0).card + (AF_WY.filter fun p => p.2 = f1).card +
      (AF_WY.filter fun p => p.2 = f2).card + (AF_WY.filter fun p => p.2 = f3).card = P := by
    have h1 := sum_group_colors AF_WY F0 Prod.snd (fun _ => 1)
    have hf_eq : AF_WY.filter (fun p => p.2 ∈ F0) = AF_WY := filter_true_of_mem fun p hp => mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hp).1).2⟩
    rw [hf_eq, sum_const, smul_eq_mul, mul_one, hAF_WY_card, hF0_eq, a0ny_sum_four hf01 hf02 hf03 hf12 hf13 hf23] at h1
    simp only [sum_const, smul_eq_mul, mul_one] at h1; exact h1
  have hQ_sum : (AY.filter fun p => p.2 = f0).card + (AY.filter fun p => p.2 = f1).card +
      (AY.filter fun p => p.2 = f2).card + (AY.filter fun p => p.2 = f3).card = eAY := by
    have h1 := sum_group_colors AY F0 Prod.snd (fun _ => 1)
    have hf_eq : AY.filter (fun p => p.2 ∈ F0) = AY := filter_true_of_mem fun p hp => mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp hp).2.1⟩
    rw [hf_eq, sum_const, smul_eq_mul, mul_one, hF0_eq, a0ny_sum_four hf01 hf02 hf03 hf12 hf13 hf23] at h1
    simp only [sum_const, smul_eq_mul, mul_one] at h1; exact h1
  have hR0_sum : csz c f0 + csz c f1 + csz c f2 + csz c f3 = R0S.card := by
    have h1 := sum_group_colors (Triples M).attach F0 c (fun _ => 1)
    have hf_eq : (Triples M).attach.filter (fun b => c b ∈ F0) = R0S := by ext b; simp [R0S, F0]
    rw [hf_eq, sum_const, smul_eq_mul, mul_one, hF0_eq, a0ny_sum_four hf01 hf02 hf03 hf12 hf13 hf23] at h1
    simp only [sum_const, smul_eq_mul, mul_one] at h1; exact h1
  have hR0_y : (∑ T ∈ cblk c f0, (T.1 ∩ Y).card) + (∑ T ∈ cblk c f1, (T.1 ∩ Y).card) +
      (∑ T ∈ cblk c f2, (T.1 ∩ Y).card) + (∑ T ∈ cblk c f3, (T.1 ∩ Y).card) = ∑ T ∈ R0S, (T.1 ∩ Y).card := by
    have h1 := sum_group_colors (Triples M).attach F0 c (fun T => (T.1 ∩ Y).card)
    have hf_eq : (Triples M).attach.filter (fun b => c b ∈ F0) = R0S := by ext b; simp [R0S, F0]
    rw [hf_eq, hF0_eq, a0ny_sum_four hf01 hf02 hf03 hf12 hf13 hf23] at h1
    exact h1
  have hR0_ch : (∑ T ∈ cblk c f0, (T.1 ∩ Y).card.choose 2) + (∑ T ∈ cblk c f1, (T.1 ∩ Y).card.choose 2) +
      (∑ T ∈ cblk c f2, (T.1 ∩ Y).card.choose 2) + (∑ T ∈ cblk c f3, (T.1 ∩ Y).card.choose 2) = ∑ T ∈ R0S, (T.1 ∩ Y).card.choose 2 := by
    have h1 := sum_group_colors (Triples M).attach F0 c (fun T => (T.1 ∩ Y).card.choose 2)
    have hf_eq : (Triples M).attach.filter (fun b => c b ∈ F0) = R0S := by ext b; simp [R0S, F0]
    rw [hf_eq, hF0_eq, a0ny_sum_four hf01 hf02 hf03 hf12 hf13 hf23] at h1
    exact h1
  have hR0_card_M : R0S.card + 3 + pop3 csz2 ≤ (Triples M).card := by
    have htot := sum_group_colors (Triples M).attach (univ : Finset I) c (fun _ => 1)
    have hall : (Triples M).attach.filter (fun b => c b ∈ (univ : Finset I)) = (Triples M).attach := filter_true_of_mem fun _ _ => mem_univ _
    rw [hall, sum_const, smul_eq_mul, mul_one, card_attach] at htot
    have hu : F0 ∪ used c A x = univ := by ext col; simp [F0]
    rw [← hu, sum_union disjoint_sdiff_self_left, husedx,
        sum_insert (by simp [his_inj.ne]), sum_pair (his_inj.ne (by decide))] at htot
    have hF0_sum : ∑ i ∈ F0, ∑ _a ∈ (Triples M).attach.filter (fun b => c b = i), 1 = R0S.card := by
      have h1 := sum_group_colors (Triples M).attach F0 c (fun _ => 1)
      have hf_eq : (Triples M).attach.filter (fun b => c b ∈ F0) = R0S := by ext b; simp [R0S, F0]
      rw [hf_eq, sum_const, smul_eq_mul, mul_one] at h1; exact h1
    rw [hF0_sum] at htot; simp only [sum_const, smul_eq_mul, mul_one] at htot
    have hc_ge (j : Fin 3) : 1 + b2n (bit csz2 j.1) ≤ csz c (is j) := by
      rw [hcsz_bit j]; have := hpos (is j); by_cases h : 2 ≤ csz c (is j) <;> simp [h, b2n] <;> omega
    unfold pop3
    have g0 : 1 + b2n (bit csz2 0) ≤ ((Triples M).attach.filter fun b => c b = is 0).card := hc_ge 0
    have g1 : 1 + b2n (bit csz2 1) ≤ ((Triples M).attach.filter fun b => c b = is 1).card := hc_ge 1
    have g2 : 1 + b2n (bit csz2 2) ≤ ((Triples M).attach.filter fun b => c b = is 2).card := hc_ge 2
    clear * - htot g0 g1 g2; omega
  have h3R0 : 3 * R0S.card ≤ (24 - P - 2 * eAY) + sumMtE := by
    have h1 : 3 * R0S.card ≤ ∑ T ∈ R0S, T.1.card := by
      calc 3 * R0S.card = ∑ _T ∈ R0S, 3 := by simp [mul_comm]
        _ ≤ ∑ T ∈ R0S, T.1.card := sum_le_sum fun T _ => (mem_filter.mp T.2).2
    have hsplit : ∀ T ∈ R0S, T.1.card = (T.1 ∩ Y).card + (T.1 ∩ W).card := fun T hT => by
      have hxT : x ∉ T.1 := fun h => (mem_filter.mp hT).2 (mem_union_left _ (mem_tc.mpr ⟨T, h, rfl⟩))
      have hd : Disjoint (T.1 ∩ Y) (T.1 ∩ W) := disjoint_left.mpr fun u h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_insert_of_mem (mem_inter.mp h1).2)
      have hu : (T.1 ∩ Y) ∪ (T.1 ∩ W) = T.1 := by
        ext u; simp only [mem_union, mem_inter]; constructor; · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hu; by_cases huY : u ∈ Y; · exact Or.inl ⟨hu, huY⟩
          · exact Or.inr ⟨hu, mem_sdiff.mpr ⟨mem_univ u, by simp [show u ≠ x from fun h => hxT (h ▸ hu), huY]⟩⟩
      have hc' := card_union_of_disjoint hd; rw [hu] at hc'; exact hc'
    rw [sum_congr rfl hsplit, sum_add_distrib] at h1
    have hW_sum : ∑ T ∈ R0S, (T.1 ∩ W).card = ∑ w ∈ W, (tc c w \ used c A x).card := by
      rw [sum_inter_incidence R0S Subtype.val W]
      refine sum_congr rfl fun w _ => ?_
      refine card_bij (fun T _ => c T) ?_ ?_ ?_
      · intro T hT; obtain ⟨hTR, hwT⟩ := mem_filter.mp hT
        exact mem_sdiff.mpr ⟨mem_tc.mpr ⟨T, hwT, rfl⟩, (mem_filter.mp hTR).2⟩
      · intro a ha b hb heq; by_contra hne
        exact hc a b hne ⟨w, mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩⟩ heq
      · intro col hcol; obtain ⟨htc, hnot⟩ := mem_sdiff.mp hcol; obtain ⟨T, hwT, rfl⟩ := mem_tc.mp htc
        exact ⟨T, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_attach _ _, hnot⟩, hwT⟩, rfl⟩
    rw [hW_sum, hsum_W] at h1
    have hmt_k (k : Fin 5) : (tc c (ws k) \ used c A x).card ≤ min (4 - pOf k) ((11 - rrOf k - 2 * tdLW k.1 - qdW m0 m1 m2 k.1 - pop3 (uOf k) - tdW m0 m1 m2 k.1 - pOf k) / 2) := by
      have hF := hused_F0_split k; have h11 := hw_all_11 k; change pOf k + (tc c (ws k) \ used c A x).card ≤ (used c A (ws k) \ used c A x).card ∧ (used c A (ws k) \ used c A x).card ≤ 4 at hF; change rrOf k + 2 * tdLW k.1 + qdW m0 m1 m2 k.1 + pop3 (uOf k) + tdW m0 m1 m2 k.1 + pOf k + 2 * (tc c (ws k) \ used c A x).card ≤ 11 at h11; clear * - hF h11; omega
    have m0' := hmt_k 0; have m1' := hmt_k 1; have m2' := hmt_k 2; have m3' := hmt_k 3; have m4' := hmt_k 4
    have hsm : sumMtE = min (4 - p0) ((11 - rr0 - qdW m0 m1 m2 0 - pop3 u0 - tdW m0 m1 m2 0 - p0) / 2) + min (4 - p1) ((11 - rr1 - qdW m0 m1 m2 1 - pop3 u1 - tdW m0 m1 m2 1 - p1) / 2) + min (4 - p2) ((11 - rr2 - qdW m0 m1 m2 2 - pop3 u2 - tdW m0 m1 m2 2 - p2) / 2) + min (4 - p3) ((11 - rr3 - 2 - qdW m0 m1 m2 3 - pop3 u3 - tdW m0 m1 m2 3 - p3) / 2) + min (4 - p4) ((11 - rr4 - 2 - qdW m0 m1 m2 4 - pop3 u4 - tdW m0 m1 m2 4 - p4) / 2) := rfl
    change (tc c (ws 0) \ used c A x).card ≤ min (4 - p0) ((11 - rr0 - qdW m0 m1 m2 0 - pop3 u0 - tdW m0 m1 m2 0 - p0) / 2) at m0'
    change (tc c (ws 1) \ used c A x).card ≤ min (4 - p1) ((11 - rr1 - qdW m0 m1 m2 1 - pop3 u1 - tdW m0 m1 m2 1 - p1) / 2) at m1'
    change (tc c (ws 2) \ used c A x).card ≤ min (4 - p2) ((11 - rr2 - qdW m0 m1 m2 2 - pop3 u2 - tdW m0 m1 m2 2 - p2) / 2) at m2'
    change (tc c (ws 3) \ used c A x).card ≤ min (4 - p3) ((11 - rr3 - 2 - qdW m0 m1 m2 3 - pop3 u3 - tdW m0 m1 m2 3 - p3) / 2) at m3'
    change (tc c (ws 4) \ used c A x).card ≤ min (4 - p4) ((11 - rr4 - 2 - qdW m0 m1 m2 4 - pop3 u4 - tdW m0 m1 m2 4 - p4) / 2) at m4'
    have hW_le : (tc c (ws 0) \ used c A x).card + (tc c (ws 1) \ used c A x).card + (tc c (ws 2) \ used c A x).card + (tc c (ws 3) \ used c A x).card + (tc c (ws 4) \ used c A x).card ≤ sumMtE := by
      rw [hsm]; exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add m0' m1') m2') m3') m4'
    have hY_eq : ∑ T ∈ R0S, (T.1 ∩ Y).card = 24 - P - 2 * eAY := by
      have s0 := hs0.1; have s1 := hs1.1; have s2 := hs2.1; have s3 := hs3.1
      have y0 := hs0.2.2.2.2.1; have y1 := hs1.2.2.2.2.1; have y2 := hs2.2.2.2.2.1; have y3 := hs3.2.2.2.2.1
      clear * - hR0_y hP_sum hQ_sum s0 s1 s2 s3 y0 y1 y2 y3; omega
    clear * - h1 hW_le hY_eq; omega
  have heAY_ge1 : 1 ≤ eAY := by have h1 := heAY_rng.1; change (nY5 + 1) / 2 ≤ eAY at h1; change 2 ≤ nY5 at hY5_ge2; clear * - h1 hY5_ge2; omega
  have hP15 : P ≤ 15 := by have a0 := hs0.2.2.2.1; have a1 := hs1.2.2.2.1; have a2 := hs2.2.2.2.1; have a3 := hs3.2.2.2.1; have b0 := hs0.2.1; have b1 := hs1.2.1; have b2 := hs2.2.1; have b3 := hs3.2.1; clear * - hP_sum hQ_sum heAY_ge1 a0 a1 a2 a3 b0 b1 b2 b3; omega
  have hR0_ge4 : 4 ≤ R0S.card := by have b0 := hs0.2.1; have b1 := hs1.2.1; have b2 := hs2.2.1; have b3 := hs3.2.1; clear * - hR0_sum b0 b1 b2 b3; omega
  have hR0_Y_eq : ∑ T ∈ R0S, (T.1 ∩ Y).card = 24 - P - 2 * eAY := by
    have s0 := hs0.1; have s1 := hs1.1; have s2 := hs2.1; have s3 := hs3.1
    have y0 := hs0.2.2.2.2.1; have y1 := hs1.2.2.2.2.1; have y2 := hs2.2.2.2.2.1; have y3 := hs3.2.2.2.2.1
    clear * - hR0_y hP_sum hQ_sum s0 s1 s2 s3 y0 y1 y2 y3; omega
  refine ⟨hP15, hR0_ge4, hR0_card_M, hR0_Y_eq, h3R0, ?_⟩
  intro Rmax hRmax hR12
  have hq_le3 : eAY ≤ 3 := by
    have h := heAY_rng.2; change eAY ≤ c2 nY5 at h; change 2 ≤ nY5 at hY5_ge2; change nY5 ≤ 3 at hY5_le3
    rcases (show nY5 = 2 ∨ nY5 = 3 by clear * - hY5_ge2 hY5_le3; omega) with h2 | h3
    · rw [h2] at h; unfold c2 at h; clear * - h; omega
    · rw [h3] at h; unfold c2 at h; clear * - h; omega
  obtain ⟨hp0, hk0_1, hk0_3, h20, _, hm0⟩ := hs0
  obtain ⟨hp1, hk1_1, hk1_3, h21, _, hm1⟩ := hs1
  obtain ⟨hp2, hk2_1, hk2_3, h22, _, hm2⟩ := hs2
  obtain ⟨hp3, hk3_1, hk3_3, h23, _, hm3⟩ := hs3
  have hfin : ∀ (p0' p1' p2' p3' q0' q1' q2' q3' k0' k1' k2' k3' P' e' R' c0' c1' c2' c3' cTot : Nat),
      p0' + p1' + p2' + p3' = P' → q0' + q1' + q2' + q3' = e' → e' ≤ 3 →
      k0' + k1' + k2' + k3' = R' → R' ≤ Rmax → Rmax ≤ 12 →
      (p0' + 2 * q0' ≤ 6 ∧ 1 ≤ k0' ∧ k0' ≤ 3 ∧ 2 * p0' + 2 * q0' + 3 * k0' ≤ 11) →
      (p1' + 2 * q1' ≤ 6 ∧ 1 ≤ k1' ∧ k1' ≤ 3 ∧ 2 * p1' + 2 * q1' + 3 * k1' ≤ 11) →
      (p2' + 2 * q2' ≤ 6 ∧ 1 ≤ k2' ∧ k2' ≤ 3 ∧ 2 * p2' + 2 * q2' + 3 * k2' ≤ 11) →
      (p3' + 2 * q3' ≤ 6 ∧ 1 ≤ k3' ∧ k3' ≤ 3 ∧ 2 * p3' + 2 * q3' + 3 * k3' ≤ 11) →
      minC2 k0' (6 - p0' - 2 * q0') ≤ c0' → minC2 k1' (6 - p1' - 2 * q1') ≤ c1' →
      minC2 k2' (6 - p2' - 2 * q2') ≤ c2' → minC2 k3' (6 - p3' - 2 * q3') ≤ c3' →
      c0' + c1' + c2' + c3' = cTot → tbl4Ny P' e' Rmax ≤ cTot := by
    clear * - hDp
    intro p0' p1' p2' p3' q0' q1' q2' q3' k0' k1' k2' k3' P' e' R' c0' c1' c2' c3' cTot hP hQ he hR hRm hR12 h0 h1 h2 h3 m0 m1 m2 m3 hC
    have ht := tbl4Ny_sound hDp (by omega) h0 h1 h2 h3 (by omega) hR12
    rw [hP, hQ] at ht
    exact ht.trans (by rw [← hC]; exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add m0 m1) m2) m3)
  exact hfin _ _ _ _ _ _ _ _ _ _ _ _ P eAY R0S.card _ _ _ _ _
    hP_sum hQ_sum hq_le3 hR0_sum hRmax hR12
    ⟨hp0, hk0_1, hk0_3, h20⟩ ⟨hp1, hk1_1, hk1_3, h21⟩ ⟨hp2, hk2_1, hk2_3, h22⟩ ⟨hp3, hk3_1, hk3_3, h23⟩
    hm0 hm1 hm2 hm3 hR0_ch


set_option maxHeartbeats 800000 in
private lemma a0_ny23_Y_mass
    {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} {A : Assign} (hA : Valid c A) {x : V}
    {is : Fin 3 → I} {Bs : Fin 3 → ↑(Triples M)}
    (his_inj : Function.Injective is)
    (hE2 : ∀ e ∈ remaining M A, e.card = 2)
    (hYcard : (nb (remaining M A) x).card = 6)
    (husedx : used c A x = {is 0, is 1, is 2})
    (hBs_c : ∀ j : Fin 3, c (Bs j) = is j)
    {m0 m1 m2 csz2 badE u0 u1 u2 u3 u4 : Nat}
    {r11_0 r11_1 r11_2 r11_3 r11_4 : Bool}
    {S2 : Fin 3 → Finset (↑(Triples M))}
    (hS2 : ∀ j : Fin 3,
      S2 j ⊆ (cblk c (is j)).erase (Bs j) ∧ (S2 j).card = b2n (bit csz2 j.1) ∧
      t2MinNy m0 m1 m2 csz2 badE u0 u1 u2 u3 u4 r11_0 r11_1 r11_2 r11_3 r11_4 j.1 ≤ ∑ T ∈ S2 j, (T.1 ∩ nb (remaining M A) x).card ∧
      c2 (t2MinNy m0 m1 m2 csz2 badE u0 u1 u2 u3 u4 r11_0 r11_1 r11_2 r11_3 r11_4 j.1) ≤ ∑ T ∈ S2 j, (T.1 ∩ nb (remaining M A) x).card.choose 2)
    (hBs_Y_ge : ∀ j : Fin 3, 3 - pop5 (match j.1 with | 0 => m0 | 1 => m1 | _ => m2) ≤ ((Bs j).1 ∩ nb (remaining M A) x).card)
    (hEY5R_sub_EY : ((remaining M A).filter fun e => (e ∩ a0_Y5 M c A x).Nonempty ∧ (e ∩ (nb (remaining M A) x \ a0_Y5 M c A x)).Nonempty) ⊆ (remaining M A).filter fun e => e ⊆ nb (remaining M A) x) :
    let E := remaining M A
    let Y := nb E x
    let Y5 := a0_Y5 M c A x
    let Yrest := Y \ Y5
    let AY := a0_AY M c A x
    let eAY := AY.card
    let EY5R : S := E.filter fun e => (e ∩ Y5).Nonempty ∧ (e ∩ Yrest).Nonempty
    let AU0 := A.filter fun p => p.2 ∈ used c A x
    let AU0_YY := AU0.filter fun p => p.1 ⊆ Y
    let R0S := (Triples M).attach.filter fun b => c b ∉ used c A x
    let t2_0 := t2MinNy m0 m1 m2 csz2 badE u0 u1 u2 u3 u4 r11_0 r11_1 r11_2 r11_3 r11_4 0
    let t2_1 := t2MinNy m0 m1 m2 csz2 badE u0 u1 u2 u3 u4 r11_0 r11_1 r11_2 r11_3 r11_4 1
    let t2_2 := t2MinNy m0 m1 m2 csz2 badE u0 u1 u2 u3 u4 r11_0 r11_1 r11_2 r11_3 r11_4 2
    (c2 (3 - pop5 m0) + c2 (3 - pop5 m1) + c2 (3 - pop5 m2)) + (c2 t2_0 + c2 t2_1 + c2 t2_2) +
    EY5R.card + eAY + (∑ T ∈ R0S, (T.1 ∩ Y).card.choose 2) + AU0_YY.card ≤ 15 := by
  intro E Y Y5 Yrest AY eAY EY5R AU0 AU0_YY R0S
  intro t2_0 t2_1 t2_2
  have hlinM : Linear M := fun a ha b hb hab => QuadFrame.linear hL a (QuadCore.subset hM ha) b (QuadCore.subset hM hb) hab
  have hmass := sum_choose_two_inter_le hlinM Y
  rw [hYcard] at hmass
  have h15 : (6 : Nat).choose 2 = 15 := rfl
  rw [h15] at hmass
  let S_B : Finset (↑(Triples M)) := {Bs 0, Bs 1, Bs 2}
  let S_2 : Finset (↑(Triples M)) := S2 0 ∪ (S2 1 ∪ S2 2)
  have hne01 : Bs 0 ≠ Bs 1 := fun h => his_inj.ne (by decide) ((hBs_c 0).symm.trans ((congrArg c h).trans (hBs_c 1)))
  have hne02 : Bs 0 ≠ Bs 2 := fun h => his_inj.ne (by decide) ((hBs_c 0).symm.trans ((congrArg c h).trans (hBs_c 2)))
  have hne12 : Bs 1 ≠ Bs 2 := fun h => his_inj.ne (by decide) ((hBs_c 1).symm.trans ((congrArg c h).trans (hBs_c 2)))
  have hd_S2 (a b : Fin 3) (hab : a ≠ b) : Disjoint (S2 a) (S2 b) := disjoint_left.mpr fun T h1 h2 =>
    his_inj.ne hab ((mem_filter.mp (mem_erase.mp ((hS2 a).1 h1)).2).2.symm.trans (mem_filter.mp (mem_erase.mp ((hS2 b).1 h2)).2).2)
  have hd_BS2 : Disjoint S_B S_2 := disjoint_left.mpr fun T h1 h2 => by
    have hne_j (j : Fin 3) (hT : T ∈ S2 j) : T ≠ Bs 0 ∧ T ≠ Bs 1 ∧ T ≠ Bs 2 := by
      have hTm := (hS2 j).1 hT; have hTne := (mem_erase.mp hTm).1; have hTc := (mem_filter.mp (mem_erase.mp hTm).2).2
      refine ⟨fun h => hTne ((his_inj (hTc.symm.trans (h ▸ hBs_c 0))) ▸ h),
              fun h => hTne ((his_inj (hTc.symm.trans (h ▸ hBs_c 1))) ▸ h),
              fun h => hTne ((his_inj (hTc.symm.trans (h ▸ hBs_c 2))) ▸ h)⟩
    have hneT : T ≠ Bs 0 ∧ T ≠ Bs 1 ∧ T ≠ Bs 2 := by
      rcases mem_union.mp h2 with h | h; · exact hne_j 0 h
      · rcases mem_union.mp h with h | h; exact hne_j 1 h; exact hne_j 2 h
    rcases (show T = Bs 0 ∨ T = Bs 1 ∨ T = Bs 2 by simpa [S_B] using h1) with rfl | rfl | rfl <;> simp at hneT
  have hd_BR0 : Disjoint (S_B ∪ S_2) R0S := disjoint_left.mpr fun T h1 h2 => by
    have hU : c T ∈ used c A x := by
      rcases mem_union.mp h1 with h | h
      · rcases (show T = Bs 0 ∨ T = Bs 1 ∨ T = Bs 2 by simpa [S_B] using h) with rfl | rfl | rfl <;> simp [husedx, hBs_c]
      · rcases mem_union.mp h with h | h
        · rw [(mem_filter.mp (mem_erase.mp ((hS2 0).1 h)).2).2, husedx]; simp
        · rcases mem_union.mp h with h | h
          · rw [(mem_filter.mp (mem_erase.mp ((hS2 1).1 h)).2).2, husedx]; simp
          · rw [(mem_filter.mp (mem_erase.mp ((hS2 2).1 h)).2).2, husedx]; simp
    exact (mem_filter.mp h2).2 hU
  let AllT : S := ((S_B ∪ S_2) ∪ R0S).image Subtype.val
  let AY_B : S := AY.image Prod.fst
  let AUY_B : S := AU0_YY.image Prod.fst
  have hd_T_P : Disjoint AllT (EY5R ∪ (AY_B ∪ AUY_B)) := disjoint_left.mpr fun b h1 h2 => by
    obtain ⟨T, _, rfl⟩ := mem_image.mp h1; have h3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2
    rcases mem_union.mp h2 with h | h
    · have := hE2 T.1 (mem_filter.mp h).1; omega
    · rcases mem_union.mp h with h | h
      · obtain ⟨p, hp, heq⟩ := mem_image.mp h; have h2p := pair2 (hA.1 p (mem_filter.mp hp).1).1; rw [heq] at h2p; omega
      · obtain ⟨p, hp, heq⟩ := mem_image.mp h; have h2p := pair2 (hA.1 p (mem_filter.mp (mem_filter.mp hp).1).1).1; rw [heq] at h2p; omega
  have hd_E_A : Disjoint EY5R (AY_B ∪ AUY_B) := disjoint_left.mpr fun b h1 h2 => by
    have hnotA := (mem_sdiff.mp (mem_filter.mp h1).1).2
    rcases mem_union.mp h2 with h | h
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp h; exact hnotA (mem_image.mpr ⟨p, (mem_filter.mp hp).1, rfl⟩)
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp h; exact hnotA (mem_image.mpr ⟨p, (mem_filter.mp (mem_filter.mp hp).1).1, rfl⟩)
  have hd_AY_AU : Disjoint AY_B AUY_B := disjoint_left.mpr fun b h1 h2 => by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp h1; obtain ⟨q, hq, heq⟩ := mem_image.mp h2
    have hne : p ≠ q := fun h => (mem_filter.mp hp).2.1 (h ▸ (mem_filter.mp (mem_filter.mp hq).1).2)
    exact (hA.2 p (mem_filter.mp hp).1 q (mem_filter.mp (mem_filter.mp hq).1).1 hne).1 heq.symm
  have hsubM : AllT ∪ (EY5R ∪ (AY_B ∪ AUY_B)) ⊆ M := union_subset
    (fun b hb => by obtain ⟨T, _, rfl⟩ := mem_image.mp hb; exact (mem_filter.mp T.2).1)
    (union_subset (fun b hb => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hb).1).1).1)
      (union_subset (fun b hb => by obtain ⟨p, hp, rfl⟩ := mem_image.mp hb; exact (mem_filter.mp (hA.1 p (mem_filter.mp hp).1).1).1)
        (fun b hb => by obtain ⟨p, hp, rfl⟩ := mem_image.mp hb; exact (mem_filter.mp (hA.1 p (mem_filter.mp (mem_filter.mp hp).1).1).1).1)))
  have hle := (sum_le_sum_of_subset_of_nonneg hsubM fun _ _ _ => Nat.zero_le _).trans hmass
  rw [sum_union hd_T_P, sum_union hd_E_A, sum_union hd_AY_AU] at hle
  have hT_sum : ∑ b ∈ AllT, (b ∩ Y).card.choose 2 =
      (((Bs 0).1 ∩ Y).card.choose 2 + ((Bs 1).1 ∩ Y).card.choose 2 + ((Bs 2).1 ∩ Y).card.choose 2) +
      ((∑ T ∈ S2 0, (T.1 ∩ Y).card.choose 2) + (∑ T ∈ S2 1, (T.1 ∩ Y).card.choose 2) + (∑ T ∈ S2 2, (T.1 ∩ Y).card.choose 2)) +
      ∑ T ∈ R0S, (T.1 ∩ Y).card.choose 2 := by
    dsimp only [AllT]; rw [sum_image fun a _ b _ h => Subtype.ext h, sum_union hd_BR0, sum_union hd_BS2,
      sum_union (disjoint_union_right.mpr ⟨hd_S2 0 1 (by decide), hd_S2 0 2 (by decide)⟩), sum_union (hd_S2 1 2 (by decide)),
      sum_insert (by simp [hne01, hne02]), sum_pair hne12]; omega
  have hE_sum : ∑ b ∈ EY5R, (b ∩ Y).card.choose 2 = EY5R.card := by
    calc ∑ b ∈ EY5R, (b ∩ Y).card.choose 2 = ∑ _b ∈ EY5R, 1 := sum_congr rfl fun b hb => by
          rw [inter_eq_left.mpr (mem_filter.mp (hEY5R_sub_EY hb)).2, hE2 b (mem_filter.mp hb).1]; rfl
      _ = EY5R.card := by simp
  have hAY_sum : ∑ b ∈ AY_B, (b ∩ Y).card.choose 2 = eAY := by
    calc ∑ b ∈ AY_B, (b ∩ Y).card.choose 2 = ∑ _b ∈ AY_B, 1 := sum_congr rfl fun b hb => by
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hb; rw [inter_eq_left.mpr (mem_filter.mp hp).2.2, pair2 (hA.1 p (mem_filter.mp hp).1).1]; rfl
      _ = AY_B.card := by simp
      _ = eAY := card_image_of_injOn fun p hp q hq heq => by by_contra hne; exact (hA.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hne).1 heq
  have hAU_sum : ∑ b ∈ AUY_B, (b ∩ Y).card.choose 2 = AU0_YY.card := by
    calc ∑ b ∈ AUY_B, (b ∩ Y).card.choose 2 = ∑ _b ∈ AUY_B, 1 := sum_congr rfl fun b hb => by
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hb; rw [inter_eq_left.mpr (mem_filter.mp hp).2, pair2 (hA.1 p (mem_filter.mp (mem_filter.mp hp).1).1).1]; rfl
      _ = AUY_B.card := by simp
      _ = AU0_YY.card := card_image_of_injOn fun p hp q hq heq => by by_contra hne; exact (hA.2 p (mem_filter.mp (mem_filter.mp hp).1).1 q (mem_filter.mp (mem_filter.mp hq).1).1 hne).1 heq
  rw [hT_sum, hE_sum, hAY_sum, hAU_sum] at hle
  have cB0 : c2 (3 - pop5 m0) ≤ ((Bs 0).1 ∩ Y).card.choose 2 := by rw [c2_eq_choose]; exact Nat.choose_le_choose 2 (hBs_Y_ge 0)
  have cB1 : c2 (3 - pop5 m1) ≤ ((Bs 1).1 ∩ Y).card.choose 2 := by rw [c2_eq_choose]; exact Nat.choose_le_choose 2 (hBs_Y_ge 1)
  have cB2 : c2 (3 - pop5 m2) ≤ ((Bs 2).1 ∩ Y).card.choose 2 := by rw [c2_eq_choose]; exact Nat.choose_le_choose 2 (hBs_Y_ge 2)
  have s0 : c2 t2_0 ≤ ∑ T ∈ S2 0, (T.1 ∩ Y).card.choose 2 := (hS2 0).2.2.2
  have s1 : c2 t2_1 ≤ ∑ T ∈ S2 1, (T.1 ∩ Y).card.choose 2 := (hS2 1).2.2.2
  have s2 : c2 t2_2 ≤ ∑ T ∈ S2 2, (T.1 ∩ Y).card.choose 2 := (hS2 2).2.2.2
  clear * - hle cB0 cB1 cB2 s0 s1 s2; omega


private lemma aux_ny_pick_pr {e p r rr : Nat} (h : e ≤ r ∧ (0 < p → rr = r) ∧ (p = 0 → r = e)) :
    e ≤ r ∧ (0 < p → rr = r) ∧ (p = 0 → r = e) := h

set_option maxHeartbeats 800000 in
private lemma a0_ny23_finish (hSound : A0Ny23Decide.NySound) (hDp : DpNyOk) (hTp : Tbl4POk)
    {m0 m1 m2 ew forbE badE bm bi p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 rr0 rr1 rr2 rr3 rr4
      csz2 u0 u1 u2 u3 u4 nY5 eAY
      ndE EY5R_card covY tcU0_Y R0S_card R0S_c2 M_card AU0_WY_card AU0_YY_card sumAcY : Nat}
    {pdW nbW uCard acW : Fin 5 → Nat}
    (hforbE_def : forbE = or10 512 (or10 (maskForb m0) (or10 (maskForb m1) (maskForb m2))))
    (hbadE_def : badE = or10 ew forbE)
    (hbm_eq : bm = bmOfIdx bi)
    (hfalse : checkTripleNy m0 m1 m2 = false)
    (hew511 : ew ≤ 511) (hdisj_forb : disj10 ew forbE = true) (hbi : bi ≤ 3)
    (hcsz_le7 : csz2 ≤ 7) (hnY5 : 2 ≤ nY5 ∧ nY5 ≤ 3)
    (heAY_rng : (nY5 + 1) / 2 ≤ eAY ∧ eAY ≤ c2 nY5) (hT12 : M_card ≤ 12)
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
    (hp0_max : p0 ≤ maxPzNy (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) (degW ew 0) 1)
    (hp1_max : p1 ≤ maxPzNy (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) (degW ew 1) 1)
    (hp2_max : p2 ≤ maxPzNy (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) (degW ew 2) 1)
    (hp3_max : p3 ≤ maxPzNy (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) (degW ew 3) 0)
    (hp4_max : p4 ≤ maxPzNy (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) (degW ew 4) 0)
    (hr0_rng : (if 0 < p0 then 5 else degW ew 0) ≤ r0 ∧ r0 ≤ (if 0 < p0 then 6 else degW ew 0))
    (hr1_rng : (if 0 < p1 then 5 else degW ew 1) ≤ r1 ∧ r1 ≤ (if 0 < p1 then 6 else degW ew 1))
    (hr2_rng : (if 0 < p2 then 5 else degW ew 2) ≤ r2 ∧ r2 ≤ (if 0 < p2 then 6 else degW ew 2))
    (hr3_rng : (if 0 < p3 then 5 else degW ew 3) ≤ r3 ∧ r3 ≤ (if 0 < p3 then 6 else degW ew 3))
    (hr4_rng : (if 0 < p4 then 5 else degW ew 4) ≤ r4 ∧ r4 ≤ (if 0 < p4 then 6 else degW ew 4))
    (hv0 : validNyW (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) (buW m0 m1 m2 0) (degW ew 0) 1 (mf0W bm 0) p0 r0 = true)
    (hv1 : validNyW (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) (buW m0 m1 m2 1) (degW ew 1) 1 (mf0W bm 1) p1 r1 = true)
    (hv2 : validNyW (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) (buW m0 m1 m2 2) (degW ew 2) 1 (mf0W bm 2) p2 r2 = true)
    (hv3 : validNyW (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) (buW m0 m1 m2 3) (degW ew 3) 0 0 p3 r3 = true)
    (hv4 : validNyW (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) (buW m0 m1 m2 4) (degW ew 4) 0 0 p4 r4 = true)
    (hrr0 : r0 ≤ rr0 ∧ rr0 ≤ (if 0 < p0 || !canY5U bm u0 then r0 else min (r0 + nY5) (degW ew 0 + maxExUW (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) (degW ew 0) 1 (mf0W bm 0) p0 u0)))
    (hrr1 : r1 ≤ rr1 ∧ rr1 ≤ (if 0 < p1 || !canY5U bm u1 then r1 else min (r1 + nY5) (degW ew 1 + maxExUW (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) (degW ew 1) 1 (mf0W bm 1) p1 u1)))
    (hrr2 : r2 ≤ rr2 ∧ rr2 ≤ (if 0 < p2 || !canY5U bm u2 then r2 else min (r2 + nY5) (degW ew 2 + maxExUW (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) (degW ew 2) 1 (mf0W bm 2) p2 u2)))
    (hrr3 : r3 ≤ rr3 ∧ rr3 ≤ (if 0 < p3 || !canY5U bm u3 then r3 else min (r3 + nY5) (degW ew 3 + maxExUW (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) (degW ew 3) 0 0 p3 u3)))
    (hrr4 : r4 ≤ rr4 ∧ rr4 ≤ (if 0 < p4 || !canY5U bm u4 then r4 else min (r4 + nY5) (degW ew 4 + maxExUW (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) (degW ew 4) 0 0 p4 u4)))
    (hw0_leaf :
      let cap := capW (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0)
      let mf := max (mf0W bm 0) p0
      let fA := pop3 (diff3 (diff3 u0 (buW m0 m1 m2 0)) csz2)
      let ma := cap - rr0
      let na := max (1 + p0 + fA) (2 * (pop3 u0 + mf) + rr0 + qdW m0 m1 m2 0 - 11)
      let uh := min 7 (min (4 + pop3 u0) ((11 - rr0 - qdW m0 m1 m2 0 + ma) / 2))
      rr0 + 1 + p0 ≤ cap ∧ (rr0 - degW ew 0) + p0 ≤ 6 ∧ na ≤ acW 0 ∧ acW 0 ≤ ma ∧
      pop3 u0 + mf ≤ uCard 0 ∧ uCard 0 ≤ uh ∧ uh ≤ uhOf0 (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) r0 ∧
      rr0 + qdW m0 m1 m2 0 + pop3 u0 + tdW m0 m1 m2 0 + p0 ≤ 11)
    (hw1_leaf :
      let cap := capW (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1)
      let mf := max (mf0W bm 1) p1
      let fA := pop3 (diff3 (diff3 u1 (buW m0 m1 m2 1)) csz2)
      let ma := cap - rr1
      let na := max (1 + p1 + fA) (2 * (pop3 u1 + mf) + rr1 + qdW m0 m1 m2 1 - 11)
      let uh := min 7 (min (4 + pop3 u1) ((11 - rr1 - qdW m0 m1 m2 1 + ma) / 2))
      rr1 + 1 + p1 ≤ cap ∧ (rr1 - degW ew 1) + p1 ≤ 6 ∧ na ≤ acW 1 ∧ acW 1 ≤ ma ∧
      pop3 u1 + mf ≤ uCard 1 ∧ uCard 1 ≤ uh ∧ uh ≤ uhOf0 (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) r1 ∧
      rr1 + qdW m0 m1 m2 1 + pop3 u1 + tdW m0 m1 m2 1 + p1 ≤ 11)
    (hw2_leaf :
      let cap := capW (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2)
      let mf := max (mf0W bm 2) p2
      let fA := pop3 (diff3 (diff3 u2 (buW m0 m1 m2 2)) csz2)
      let ma := cap - rr2
      let na := max (1 + p2 + fA) (2 * (pop3 u2 + mf) + rr2 + qdW m0 m1 m2 2 - 11)
      let uh := min 7 (min (4 + pop3 u2) ((11 - rr2 - qdW m0 m1 m2 2 + ma) / 2))
      rr2 + 1 + p2 ≤ cap ∧ (rr2 - degW ew 2) + p2 ≤ 6 ∧ na ≤ acW 2 ∧ acW 2 ≤ ma ∧
      pop3 u2 + mf ≤ uCard 2 ∧ uCard 2 ≤ uh ∧ uh ≤ uhOf0 (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) r2 ∧
      rr2 + qdW m0 m1 m2 2 + pop3 u2 + tdW m0 m1 m2 2 + p2 ≤ 11)
    (hw3_leaf :
      let cap := capW (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3)
      let fA := pop3 (diff3 (diff3 u3 (buW m0 m1 m2 3)) csz2)
      let ma := cap - rr3
      let na := max (p3 + fA) (2 * (pop3 u3 + p3) + rr3 + 2 + qdW m0 m1 m2 3 - 11)
      let uh := min 7 (min (4 + pop3 u3) ((11 - rr3 - 2 - qdW m0 m1 m2 3 + ma) / 2))
      rr3 + p3 ≤ cap ∧ (rr3 - degW ew 3) + p3 ≤ 6 ∧ na ≤ acW 3 ∧ acW 3 ≤ ma ∧
      pop3 u3 + p3 ≤ uCard 3 ∧ uCard 3 ≤ uh ∧ uh ≤ uhOf0 (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) r3 ∧
      rr3 + 2 + qdW m0 m1 m2 3 + pop3 u3 + tdW m0 m1 m2 3 + p3 ≤ 11)
    (hw4_leaf :
      let cap := capW (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4)
      let fA := pop3 (diff3 (diff3 u4 (buW m0 m1 m2 4)) csz2)
      let ma := cap - rr4
      let na := max (p4 + fA) (2 * (pop3 u4 + p4) + rr4 + 2 + qdW m0 m1 m2 4 - 11)
      let uh := min 7 (min (4 + pop3 u4) ((11 - rr4 - 2 - qdW m0 m1 m2 4 + ma) / 2))
      rr4 + p4 ≤ cap ∧ (rr4 - degW ew 4) + p4 ≤ 6 ∧ na ≤ acW 4 ∧ acW 4 ≤ ma ∧
      pop3 u4 + p4 ≤ uCard 4 ∧ uCard 4 ≤ uh ∧ uh ≤ uhOf0 (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) r4 ∧
      rr4 + 2 + qdW m0 m1 m2 4 + pop3 u4 + tdW m0 m1 m2 4 + p4 ≤ 11)
    (he01 : bit ew 0 = true → or3 u0 u1 = 7 ∧ 7 + pop3 (and3 u0 u1) + ovOf p0 rr0 p1 rr1 ≤ uCard 0 + uCard 1 ∧ ovOf p0 r0 p1 r1 = ovOf p0 rr0 p1 rr1)
    (he02 : bit ew 1 = true → or3 u0 u2 = 7 ∧ 7 + pop3 (and3 u0 u2) + ovOf p0 rr0 p2 rr2 ≤ uCard 0 + uCard 2 ∧ ovOf p0 r0 p2 r2 = ovOf p0 rr0 p2 rr2)
    (he12 : bit ew 4 = true → or3 u1 u2 = 7 ∧ 7 + pop3 (and3 u1 u2) + ovOf p1 rr1 p2 rr2 ≤ uCard 1 + uCard 2 ∧ ovOf p1 r1 p2 r2 = ovOf p1 rr1 p2 rr2)
    (he03 : bit ew 2 = true → or3 u0 u3 = 7 ∧ 7 + pop3 (and3 u0 u3) + ovOf p0 rr0 p3 rr3 ≤ uCard 0 + uCard 3 ∧ ovOf p0 r0 p3 r3 = ovOf p0 rr0 p3 rr3)
    (he13 : bit ew 5 = true → or3 u1 u3 = 7 ∧ 7 + pop3 (and3 u1 u3) + ovOf p1 rr1 p3 rr3 ≤ uCard 1 + uCard 3 ∧ ovOf p1 r1 p3 r3 = ovOf p1 rr1 p3 rr3)
    (he23 : bit ew 7 = true → or3 u2 u3 = 7 ∧ 7 + pop3 (and3 u2 u3) + ovOf p2 rr2 p3 rr3 ≤ uCard 2 + uCard 3 ∧ ovOf p2 r2 p3 r3 = ovOf p2 rr2 p3 rr3)
    (he04 : bit ew 3 = true → or3 u0 u4 = 7 ∧ 7 + pop3 (and3 u0 u4) + ovOf p0 rr0 p4 rr4 ≤ uCard 0 + uCard 4 ∧ ovOf p0 r0 p4 r4 = ovOf p0 rr0 p4 rr4)
    (he14 : bit ew 6 = true → or3 u1 u4 = 7 ∧ 7 + pop3 (and3 u1 u4) + ovOf p1 rr1 p4 rr4 ≤ uCard 1 + uCard 4 ∧ ovOf p1 r1 p4 r4 = ovOf p1 rr1 p4 rr4)
    (he24 : bit ew 8 = true → or3 u2 u4 = 7 ∧ 7 + pop3 (and3 u2 u4) + ovOf p2 rr2 p4 rr4 ≤ uCard 2 + uCard 4 ∧ ovOf p2 r2 p4 r4 = ovOf p2 rr2 p4 rr4)
    (hpd_w0 : rr0 + acW 0 ≤ pdW 0) (hpd_w1 : rr1 + acW 1 ≤ pdW 1) (hpd_w2 : rr2 + acW 2 ≤ pdW 2) (hpd_w3 : rr3 + acW 3 ≤ pdW 3) (hpd_w4 : rr4 + acW 4 ≤ pdW 4)
    (hnw0 : rr0 - degW ew 0 ≤ nbW 0) (hnw1 : rr1 - degW ew 1 ≤ nbW 1) (hnw2 : rr2 - degW ew 2 ≤ nbW 2) (hnw3 : rr3 - degW ew 3 ≤ nbW 3) (hnw4 : rr4 - degW ew 4 ≤ nbW 4)
    (hnd_def : ndE = 4 * nY5 - nyRy5E ew bm nY5 u0 u1 u2 u3 u4 rr0 rr1 rr2 rr3 rr4)
    (hnd_le : ndE ≤ EY5R_card ∧ EY5R_card ≤ nY5 * (6 - nY5))
    (hcov_bounds : nyCovE m0 m1 m2 ew bm p0 p1 p2 p3 p4 u0 u1 u2 u3 u4 rr0 rr1 rr2 rr3 rr4 ≤ covY ∧ covY ≤ 18 - 2 * nY5 ∧ tcU0_Y ≤ covY)
    (htc_ge : (3 - pop5 m0) + (3 - pop5 m1) + (3 - pop5 m2) + nyT2Sum m0 m1 m2 csz2 badE p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 ≤ tcU0_Y)
    (hsumAcY_exact : sumAcY = (p0 + p1 + p2 + p3 + p4) + 2 * eAY + AU0_WY_card + 2 * AU0_YY_card)
    (hsumAcY_le : max ((p0 + p1 + p2 + p3 + p4) + 2 * eAY) ((if bm == 0 then 2 else 4) * nY5 + 2 * ((ndE + 2) / 3) + ndE) ≤ sumAcY)
    (hsAE_bound : AU0_WY_card ≤ nySAE m0 m1 m2 ew p0 p1 p2 p3 p4 u0 u1 u2 u3 u4 rr0 rr1 rr2 rr3 rr4)
    (hR0_ge4 : 4 ≤ R0S_card) (hR0_M : R0S_card + 3 + pop3 csz2 ≤ M_card)
    (h3R0 : 3 * R0S_card ≤ (24 - (p0 + p1 + p2 + p3 + p4) - 2 * eAY) +
      (min (4 - p0) ((11 - rr0 - qdW m0 m1 m2 0 - pop3 u0 - tdW m0 m1 m2 0 - p0) / 2) +
       min (4 - p1) ((11 - rr1 - qdW m0 m1 m2 1 - pop3 u1 - tdW m0 m1 m2 1 - p1) / 2) +
       min (4 - p2) ((11 - rr2 - qdW m0 m1 m2 2 - pop3 u2 - tdW m0 m1 m2 2 - p2) / 2) +
       min (4 - p3) ((11 - rr3 - 2 - qdW m0 m1 m2 3 - pop3 u3 - tdW m0 m1 m2 3 - p3) / 2) +
       min (4 - p4) ((11 - rr4 - 2 - qdW m0 m1 m2 4 - pop3 u4 - tdW m0 m1 m2 4 - p4) / 2)))
    (htbl_fn : ∀ Rmax, R0S_card ≤ Rmax → Rmax ≤ 12 → tbl4Ny (p0 + p1 + p2 + p3 + p4) eAY Rmax ≤ R0S_c2)
    (hY_mass : (c2 (3 - pop5 m0) + c2 (3 - pop5 m1) + c2 (3 - pop5 m2)) +
      nyC2Ex m0 m1 m2 csz2 badE p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 +
      EY5R_card + eAY + R0S_c2 + AU0_YY_card ≤ 15)
    (hhb_raw : (nbW 0 + nbW 1 + nbW 2 + nbW 3 + nbW 4) + 2 * EY5R_card + tcU0_Y + covY ≤ 12 + (p0 + p1 + p2 + p3 + p4) + 2 * eAY)
    (hsp_raw : 15 + pdW 0 + pdW 1 + pdW 2 + pdW 3 + pdW 4 +
      ((rr0 - degW ew 0) + (rr1 - degW ew 1) + (rr2 - degW ew 2) + (rr3 - degW ew 3) + (rr4 - degW ew 4)) +
      2 * ndE + sumAcY + 6 * M_card ≤ 120 ∧
      15 + pdW 0 + pdW 1 + pdW 2 + pdW 3 + pdW 4 +
      ((rr0 - degW ew 0) + (rr1 - degW ew 1) + (rr2 - degW ew 2) + (rr3 - degW ew 3) + (rr4 - degW ew 4)) +
      2 * ndE + sumAcY ≤ 72)
    (hru_raw : 39 + covY + (rr0 + uCard 0 + (rr0 - degW ew 0)) + (rr1 + uCard 1 + (rr1 - degW ew 1)) +
      (rr2 + uCard 2 + (rr2 - degW ew 2)) + (rr3 + uCard 3 + (rr3 - degW ew 3)) + (rr4 + uCard 4 + (rr4 - degW ew 4)) + 2 * ndE ≤ 100) :
    False := by
  let P := p0 + p1 + p2 + p3 + p4
  let nw0 := rr0 - degW ew 0; let nw1 := rr1 - degW ew 1; let nw2 := rr2 - degW ew 2; let nw3 := rr3 - degW ew 3; let nw4 := rr4 - degW ew 4
  let mf0_0 := max (mf0W bm 0) p0; let mf0_1 := max (mf0W bm 1) p1; let mf0_2 := max (mf0W bm 2) p2
  let fA0 := pop3 (diff3 (diff3 u0 (buW m0 m1 m2 0)) csz2)
  let fA1 := pop3 (diff3 (diff3 u1 (buW m0 m1 m2 1)) csz2)
  let fA2 := pop3 (diff3 (diff3 u2 (buW m0 m1 m2 2)) csz2)
  let fA3 := pop3 (diff3 (diff3 u3 (buW m0 m1 m2 3)) csz2)
  let fA4 := pop3 (diff3 (diff3 u4 (buW m0 m1 m2 4)) csz2)
  let na0 := max (1 + p0 + fA0) (2 * (pop3 u0 + mf0_0) + rr0 + qdW m0 m1 m2 0 - 11)
  let na1 := max (1 + p1 + fA1) (2 * (pop3 u1 + mf0_1) + rr1 + qdW m0 m1 m2 1 - 11)
  let na2 := max (1 + p2 + fA2) (2 * (pop3 u2 + mf0_2) + rr2 + qdW m0 m1 m2 2 - 11)
  let na3 := max (p3 + fA3) (2 * (pop3 u3 + p3) + rr3 + 2 + qdW m0 m1 m2 3 - 11)
  let na4 := max (p4 + fA4) (2 * (pop3 u4 + p4) + rr4 + 2 + qdW m0 m1 m2 4 - 11)
  let ttMin := (3 - pop5 m0) + (3 - pop5 m1) + (3 - pop5 m2)
  let c2B := c2 (3 - pop5 m0) + c2 (3 - pop5 m1) + c2 (3 - pop5 m2)
  let t2Sum := nyT2Sum m0 m1 m2 csz2 badE p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4
  let c2Ex := nyC2Ex m0 m1 m2 csz2 badE p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4
  let covE := nyCovE m0 m1 m2 ew bm p0 p1 p2 p3 p4 u0 u1 u2 u3 u4 rr0 rr1 rr2 rr3 rr4
  let sumAcYE := max (P + 2 * eAY) ((if bm == 0 then 2 else 4) * nY5 + 2 * ((ndE + 2) / 3) + ndE)
  let spE := nySpE m0 m1 m2 ew bm csz2 p0 p1 p2 p3 p4 u0 u1 u2 u3 u4 nY5 eAY rr0 rr1 rr2 rr3 rr4
  let ruE := nyRuE m0 m1 m2 ew bm p0 p1 p2 p3 p4 u0 u1 u2 u3 u4 nY5 rr0 rr1 rr2 rr3 rr4
  let eRYWE := nw0 + nw1 + nw2 + nw3 + nw4
  let mTE := min 12 ((120 - spE) / 6)
  let mRE := nyMRE m0 m1 m2 ew bm csz2 p0 p1 p2 p3 p4 u0 u1 u2 u3 u4 nY5 eAY rr0 rr1 rr2 rr3 rr4
  let uC2E := c2B + c2Ex + ndE + eAY + tbl4Ny P eAY mRE
  let sAE := nySAE m0 m1 m2 ew p0 p1 p2 p3 p4 u0 u1 u2 u3 u4 rr0 rr1 rr2 rr3 rr4
  have hP_le_ac : P ≤ sumAcYE := le_trans (Nat.le_add_right P (2 * eAY)) (le_max_left _ _)
  have hp0 : rr0 + na0 ≤ pdW 0 := (Nat.add_le_add_left hw0_leaf.2.2.1 rr0).trans hpd_w0
  have hp1 : rr1 + na1 ≤ pdW 1 := (Nat.add_le_add_left hw1_leaf.2.2.1 rr1).trans hpd_w1
  have hp2 : rr2 + na2 ≤ pdW 2 := (Nat.add_le_add_left hw2_leaf.2.2.1 rr2).trans hpd_w2
  have hp3 : rr3 + na3 ≤ pdW 3 := (Nat.add_le_add_left hw3_leaf.2.2.1 rr3).trans hpd_w3
  have hp4 : rr4 + na4 ≤ pdW 4 := (Nat.add_le_add_left hw4_leaf.2.2.1 rr4).trans hpd_w4
  have hsp_both : spE + 6 * M_card ≤ 120 ∧ spE ≤ 72 := by
    have hfin : ∀ (q0 q1 q2 q3 q4 p0' p1' p2' p3' p4' a0 a1 a2 a3 a4 n0 n1 n2 n3 n4 nd sA sAcY pSum mT : Nat),
        q0 ≤ p0' → q1 ≤ p1' → q2 ≤ p2' → q3 ≤ p3' → q4 ≤ p4' →
        a0 + a1 + a2 + a3 + a4 = pSum → pSum ≤ sA → sA ≤ sAcY →
        15 + p0' + p1' + p2' + p3' + p4' + (n0 + n1 + n2 + n3 + n4) + 2 * nd + sAcY + 6 * mT ≤ 120 →
        15 + p0' + p1' + p2' + p3' + p4' + (n0 + n1 + n2 + n3 + n4) + 2 * nd + sAcY ≤ 72 →
        (15 + (q0 + n0 + a0) + (q1 + n1 + a1) + (q2 + n2 + a2) + (q3 + n3 + a3) + (q4 + n4 + a4) + 2 * nd + (sA - pSum)) + 6 * mT ≤ 120 ∧
        15 + (q0 + n0 + a0) + (q1 + n1 + a1) + (q2 + n2 + a2) + (q3 + n3 + a3) + (q4 + n4 + a4) + 2 * nd + (sA - pSum) ≤ 72 := by
      clear * -; intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; exact ⟨by omega, by omega⟩
    have h := hfin (rr0 + na0) (rr1 + na1) (rr2 + na2) (rr3 + na3) (rr4 + na4)
      (pdW 0) (pdW 1) (pdW 2) (pdW 3) (pdW 4)
      p0 p1 p2 p3 p4 nw0 nw1 nw2 nw3 nw4 ndE sumAcYE sumAcY P M_card
      hp0 hp1 hp2 hp3 hp4 rfl hP_le_ac hsumAcY_le hsp_raw.1 hsp_raw.2
    have hsp_eq : spE = 15 + (rr0 + na0 + nw0 + p0) + (rr1 + na1 + nw1 + p1) + (rr2 + na2 + nw2 + p2) + (rr3 + na3 + nw3 + p3) + (rr4 + na4 + nw4 + p4) + 2 * ndE + (sumAcYE - P) := by
      unfold spE nySpE; rw [← hnd_def]; rfl
    rw [hsp_eq]; exact ⟨by simpa only [Nat.add_assoc] using h.1, by simpa only [Nat.add_assoc] using h.2⟩
  have hru_le : ruE ≤ 100 := by
    have hfin : ∀ (cE cY r0' r1' r2' r3' r4' v0 v1 v2 v3 v4 u0' u1' u2' u3' u4' n0 n1 n2 n3 n4 nd : Nat),
        cE ≤ cY → v0 ≤ u0' → v1 ≤ u1' → v2 ≤ u2' → v3 ≤ u3' → v4 ≤ u4' →
        39 + cY + (r0' + u0' + n0) + (r1' + u1' + n1) + (r2' + u2' + n2) + (r3' + u3' + n3) + (r4' + u4' + n4) + 2 * nd ≤ 100 →
        39 + cE + (r0' + v0 + n0) + (r1' + v1 + n1) + (r2' + v2 + n2) + (r3' + v3 + n3) + (r4' + v4 + n4) + 2 * nd ≤ 100 := by
      clear * -; intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; omega
    have h := hfin covE covY rr0 rr1 rr2 rr3 rr4
      (pop3 u0 + mf0_0) (pop3 u1 + mf0_1) (pop3 u2 + mf0_2) (pop3 u3 + p3) (pop3 u4 + p4)
      (uCard 0) (uCard 1) (uCard 2) (uCard 3) (uCard 4)
      nw0 nw1 nw2 nw3 nw4 ndE hcov_bounds.1
      hw0_leaf.2.2.2.2.1 hw1_leaf.2.2.2.2.1 hw2_leaf.2.2.2.2.1 hw3_leaf.2.2.2.2.1 hw4_leaf.2.2.2.2.1 hru_raw
    have hru_eq : ruE = 39 + covE + (rr0 + (pop3 u0 + mf0_0) + nw0) + (rr1 + (pop3 u1 + mf0_1) + nw1) + (rr2 + (pop3 u2 + mf0_2) + nw2) + (rr3 + (pop3 u3 + p3) + nw3) + (rr4 + (pop3 u4 + p4) + nw4) + 2 * ndE := by
      unfold ruE nyRuE; rw [← hnd_def]; simp only [Nat.add_assoc, covE, nw0, nw1, nw2, nw3, nw4, mf0_0, mf0_1, mf0_2]
    rw [hru_eq]; simpa only [Nat.add_assoc] using h
  have hhb_le : eRYWE + 2 * ndE + (ttMin + t2Sum) + max covE (ttMin + t2Sum) ≤ 12 + P + 2 * eAY := by
    have hmax_le : max covE (ttMin + t2Sum) ≤ covY := max_le hcov_bounds.1 (htc_ge.trans hcov_bounds.2.2)
    have hnw_sum : eRYWE ≤ nbW 0 + nbW 1 + nbW 2 + nbW 3 + nbW 4 :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hnw0 hnw1) hnw2) hnw3) hnw4
    have hfin : ∀ (eW eWY nd e5R tt tcU mc cY rhs : Nat),
        eW ≤ eWY → nd ≤ e5R → tt ≤ tcU → mc ≤ cY → eWY + 2 * e5R + tcU + cY ≤ rhs → eW + 2 * nd + tt + mc ≤ rhs :=
      fun _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 => by clear * - h1 h2 h3 h4 h5; omega
    exact hfin eRYWE _ ndE EY5R_card (ttMin + t2Sum) tcU0_Y (max covE (ttMin + t2Sum)) covY (12 + P + 2 * eAY)
      hnw_sum hnd_le.1 htc_ge hmax_le hhb_raw
  have hmT_le : M_card ≤ mTE := aux_ny_mT hsp_both.1 hT12
  have hR0_le : R0S_card ≤ mRE :=
    aux_ny_R0 (hR0_M.trans hmT_le) h3R0 (by clear * - hR0_M hT12; omega)
  have hmRE_ge4 : 4 ≤ mRE := hR0_ge4.trans hR0_le
  have htbl_le : tbl4Ny P eAY mRE ≤ R0S_c2 :=
    htbl_fn mRE hR0_le ((min_le_right _ _).trans (min_le_right _ _))
  have huC2_AU : uC2E + AU0_YY_card ≤ 15 := aux_ny_uC2 hY_mass hnd_le.1 htbl_le
  have hsumAc_le : sumAcYE ≤ P + 2 * eAY + sAE + 2 * (15 - uC2E) :=
    aux_ny_sumAc hsumAcY_le hsumAcY_exact hsAE_bound huC2_AU
  have hglob_leaf : NyGlobH m0 m1 m2 ew bm p0 p1 p2 p3 p4 csz2 u0 u1 u2 u3 u4 nY5 eAY t2Sum c2Ex rr0 rr1 rr2 rr3 rr4 := by
    unfold NyGlobH; rw [← hnd_def]
    exact ⟨hnd_le.1.trans hnd_le.2, hcov_bounds.1.trans hcov_bounds.2.1, hsp_both.2, hru_le, hhb_le, hmRE_ge4, Nat.le_of_add_right_le huC2_AU, hsumAc_le⟩
  have hleafS : A0Ny23Decide.CheckLeafNySound := hSound.1
  have htripleS : A0Ny23Decide.CheckTripleNySound := hSound.2
  have hleaf : checkLeafNy m0 m1 m2 ew badE bm p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 = true :=
    hleafS hDp hcsz_le7 hnY5 heAY_rng hP15 hpr0 hpr1 hpr2 hpr3 hpr4 hu0 hu1 hu2 hu3 hu4
      (fun h => (he01 h).1) (fun h => (he02 h).1) (fun h => (he12 h).1)
      (fun h => (he03 h).1) (fun h => (he13 h).1) (fun h => (he23 h).1)
      (fun h => (he04 h).1) (fun h => (he14 h).1) (fun h => (he24 h).1)
      hrr0 hrr1 hrr2 hrr3 hrr4
      ⟨hw0_leaf.1, hw0_leaf.2.1, hw0_leaf.2.2.1.trans hw0_leaf.2.2.2.1, hw0_leaf.2.2.2.2.1.trans hw0_leaf.2.2.2.2.2.1, hw0_leaf.2.2.2.2.2.2.2⟩
      ⟨hw1_leaf.1, hw1_leaf.2.1, hw1_leaf.2.2.1.trans hw1_leaf.2.2.2.1, hw1_leaf.2.2.2.2.1.trans hw1_leaf.2.2.2.2.2.1, hw1_leaf.2.2.2.2.2.2.2⟩
      ⟨hw2_leaf.1, hw2_leaf.2.1, hw2_leaf.2.2.1.trans hw2_leaf.2.2.2.1, hw2_leaf.2.2.2.2.1.trans hw2_leaf.2.2.2.2.2.1, hw2_leaf.2.2.2.2.2.2.2⟩
      ⟨hw3_leaf.1, hw3_leaf.2.1, hw3_leaf.2.2.1.trans hw3_leaf.2.2.2.1, hw3_leaf.2.2.2.2.1.trans hw3_leaf.2.2.2.2.2.1, hw3_leaf.2.2.2.2.2.2.2⟩
      ⟨hw4_leaf.1, hw4_leaf.2.1, hw4_leaf.2.2.1.trans hw4_leaf.2.2.2.1, hw4_leaf.2.2.2.2.1.trans hw4_leaf.2.2.2.2.2.1, hw4_leaf.2.2.2.2.2.2.2⟩
      (fun h => (he01 h).2.1.trans (Nat.add_le_add hw0_leaf.2.2.2.2.2.1 hw1_leaf.2.2.2.2.2.1))
      (fun h => (he02 h).2.1.trans (Nat.add_le_add hw0_leaf.2.2.2.2.2.1 hw2_leaf.2.2.2.2.2.1))
      (fun h => (he12 h).2.1.trans (Nat.add_le_add hw1_leaf.2.2.2.2.2.1 hw2_leaf.2.2.2.2.2.1))
      (fun h => (he03 h).2.1.trans (Nat.add_le_add hw0_leaf.2.2.2.2.2.1 hw3_leaf.2.2.2.2.2.1))
      (fun h => (he13 h).2.1.trans (Nat.add_le_add hw1_leaf.2.2.2.2.2.1 hw3_leaf.2.2.2.2.2.1))
      (fun h => (he23 h).2.1.trans (Nat.add_le_add hw2_leaf.2.2.2.2.2.1 hw3_leaf.2.2.2.2.2.1))
      (fun h => (he04 h).2.1.trans (Nat.add_le_add hw0_leaf.2.2.2.2.2.1 hw4_leaf.2.2.2.2.2.1))
      (fun h => (he14 h).2.1.trans (Nat.add_le_add hw1_leaf.2.2.2.2.2.1 hw4_leaf.2.2.2.2.2.1))
      (fun h => (he24 h).2.1.trans (Nat.add_le_add hw2_leaf.2.2.2.2.2.1 hw4_leaf.2.2.2.2.2.1))
      hglob_leaf
  have htrue : checkTripleNy m0 m1 m2 = true :=
    htripleS hDp hTp hew511 (hforbE_def ▸ hdisj_forb) hbi
      hp0_max hp1_max hp2_max hp3_max hp4_max
      hr0_rng hr1_rng hr2_rng hr3_rng hr4_rng
      (hbm_eq ▸ hv0) (hbm_eq ▸ hv1) (hbm_eq ▸ hv2) hv3 hv4
      (fun h => let e := he01 h; (show 7 + ovOf p0 r0 p1 r1 ≤ uCard 0 + uCard 1 by have h1 := e.2.1; rw [e.2.2]; clear * - h1; omega).trans (Nat.add_le_add (hw0_leaf.2.2.2.2.2.1.trans hw0_leaf.2.2.2.2.2.2.1) (hw1_leaf.2.2.2.2.2.1.trans hw1_leaf.2.2.2.2.2.2.1)))
      (fun h => let e := he02 h; (show 7 + ovOf p0 r0 p2 r2 ≤ uCard 0 + uCard 2 by have h1 := e.2.1; rw [e.2.2]; clear * - h1; omega).trans (Nat.add_le_add (hw0_leaf.2.2.2.2.2.1.trans hw0_leaf.2.2.2.2.2.2.1) (hw2_leaf.2.2.2.2.2.1.trans hw2_leaf.2.2.2.2.2.2.1)))
      (fun h => let e := he12 h; (show 7 + ovOf p1 r1 p2 r2 ≤ uCard 1 + uCard 2 by have h1 := e.2.1; rw [e.2.2]; clear * - h1; omega).trans (Nat.add_le_add (hw1_leaf.2.2.2.2.2.1.trans hw1_leaf.2.2.2.2.2.2.1) (hw2_leaf.2.2.2.2.2.1.trans hw2_leaf.2.2.2.2.2.2.1)))
      (fun h => let e := he03 h; (show 7 + ovOf p0 r0 p3 r3 ≤ uCard 0 + uCard 3 by have h1 := e.2.1; rw [e.2.2]; clear * - h1; omega).trans (Nat.add_le_add (hw0_leaf.2.2.2.2.2.1.trans hw0_leaf.2.2.2.2.2.2.1) (hw3_leaf.2.2.2.2.2.1.trans hw3_leaf.2.2.2.2.2.2.1)))
      (fun h => let e := he13 h; (show 7 + ovOf p1 r1 p3 r3 ≤ uCard 1 + uCard 3 by have h1 := e.2.1; rw [e.2.2]; clear * - h1; omega).trans (Nat.add_le_add (hw1_leaf.2.2.2.2.2.1.trans hw1_leaf.2.2.2.2.2.2.1) (hw3_leaf.2.2.2.2.2.1.trans hw3_leaf.2.2.2.2.2.2.1)))
      (fun h => let e := he23 h; (show 7 + ovOf p2 r2 p3 r3 ≤ uCard 2 + uCard 3 by have h1 := e.2.1; rw [e.2.2]; clear * - h1; omega).trans (Nat.add_le_add (hw2_leaf.2.2.2.2.2.1.trans hw2_leaf.2.2.2.2.2.2.1) (hw3_leaf.2.2.2.2.2.1.trans hw3_leaf.2.2.2.2.2.2.1)))
      (fun h => let e := he04 h; (show 7 + ovOf p0 r0 p4 r4 ≤ uCard 0 + uCard 4 by have h1 := e.2.1; rw [e.2.2]; clear * - h1; omega).trans (Nat.add_le_add (hw0_leaf.2.2.2.2.2.1.trans hw0_leaf.2.2.2.2.2.2.1) (hw4_leaf.2.2.2.2.2.1.trans hw4_leaf.2.2.2.2.2.2.1)))
      (fun h => let e := he14 h; (show 7 + ovOf p1 r1 p4 r4 ≤ uCard 1 + uCard 4 by have h1 := e.2.1; rw [e.2.2]; clear * - h1; omega).trans (Nat.add_le_add (hw1_leaf.2.2.2.2.2.1.trans hw1_leaf.2.2.2.2.2.2.1) (hw4_leaf.2.2.2.2.2.1.trans hw4_leaf.2.2.2.2.2.2.1)))
      (fun h => let e := he24 h; (show 7 + ovOf p2 r2 p4 r4 ≤ uCard 2 + uCard 4 by have h1 := e.2.1; rw [e.2.2]; clear * - h1; omega).trans (Nat.add_le_add (hw2_leaf.2.2.2.2.2.1.trans hw2_leaf.2.2.2.2.2.2.1) (hw4_leaf.2.2.2.2.2.1.trans hw4_leaf.2.2.2.2.2.2.1)))
      (by rw [← hforbE_def, ← hbadE_def, ← hbm_eq]; exact hleaf)
  rw [hfalse] at htrue; exact Bool.false_ne_true htrue

set_option maxHeartbeats 3200000 in
lemma a0_ny23_main (hSound : A0Ny23Decide.NySound) (hDp : DpNyOk) (hTr : TriplesOk) (hTp : Tbl4POk) (hG1 : G1) (hG2 : G2) (hG3 : G3) (hG4 : G4)
    {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c)
    (hpos : ∀ i : I, 1 ≤ csz c i)
    (hr6 : ∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) → ∀ v, rdeg M D v ≤ 6)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hrx : rdeg M A x = 6) (hacx : ac A x = 3) (htdx : td M x = 0)
    (hY5_ge2 : 2 ≤ (a0_Y5 M c A x).card) (hY5_le3 : (a0_Y5 M c A x).card ≤ 3) : False := by
  let E := remaining M A
  have hE2 : ∀ e ∈ E, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  let Y := nb E x
  have hYcard : Y.card = 6 := (nb_card hE2 x).trans hrx
  have hxY : x ∉ Y := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  let W := (univ : B) \ insert x Y
  have hWcard : W.card = 5 := by
    have h1 := card_sdiff_add_card_eq_card (subset_univ (insert x Y))
    rw [card_univ, Fintype.card_fin, card_insert_of_notMem hxY, hYcard] at h1
    change W.card + _ = 12 at h1; omega
  obtain ⟨ws, is, Bs, TxL, hws_inj, his_inj, hws_W, hWeq, husedx, hTxL, hTxL_notM, hTxL_ws,
    hw34_notP, hA_xw, hBs_c, hT12, h120, hcanon⟩ := a0_setup hL hM hc hpos hA hrx hacx htdx
  change W = {ws 0, ws 1, ws 2, ws 3, ws 4} at hWeq
  let AY := a0_AY M c A x
  let Y5 := a0_Y5 M c A x
  let Yrest := Y \ Y5
  let nY5 := Y5.card
  let eAY := AY.card
  have hY5_sub : Y5 ⊆ Y := filter_subset _ _
  have hYrest_card : Yrest.card = 6 - nY5 := by have := card_sdiff_add_card_eq_card hY5_sub; rw [hYcard] at this; dsimp only [Yrest, nY5] at *; omega
  have hux_card : (used c A x).card = 3 := by rw [used_card hc hA x, htdx, hacx]
  let F0 : Finset I := univ \ used c A x
  have hF0_card : F0.card = 4 := by
    have := card_sdiff_add_card_eq_card (subset_univ (used c A x))
    rw [card_univ, Fintype.card_fin, hux_card] at this
    change F0.card + _ = 7 at this; omega
  have hfull : ∀ y ∈ Y, used c A x ∪ used c A y = univ := fun y hy => no_add hA hmin (mem_nb.mp hy)
  have hF0_sub_Y : ∀ y ∈ Y, F0 ⊆ used c A y := fun y hy col hcol =>
    (mem_union.mp (hfull y hy ▸ mem_univ col)).resolve_left (mem_sdiff.mp hcol).2
  have heAY_rng : (nY5 + 1) / 2 ≤ eAY ∧ eAY ≤ c2 nY5 := by
    have hlo : nY5 ≤ 2 * eAY := by
      have hsub : Y5 ⊆ AY.biUnion Prod.fst := fun y hy => by
        obtain ⟨_, p, hpAY, hyp⟩ := mem_filter.mp hy; exact mem_biUnion.mpr ⟨p, hpAY, hyp⟩
      calc nY5 ≤ (AY.biUnion Prod.fst).card := card_le_card hsub
        _ ≤ ∑ p ∈ AY, p.1.card := card_biUnion_le
        _ = ∑ _p ∈ AY, 2 := sum_congr rfl fun p hp => pair2 (hA.1 p (mem_filter.mp hp).1).1
        _ = 2 * eAY := by simp [eAY, mul_comm]
    have hhi : eAY ≤ c2 nY5 := by
      rw [c2_eq_choose, ← card_powersetCard 2 Y5]
      refine card_le_card_of_injOn Prod.fst ?_ ?_
      · intro p hp; obtain ⟨hpA, _, hpsub⟩ := mem_filter.mp hp
        refine mem_powersetCard.mpr ⟨fun v hv => mem_filter.mpr ⟨hpsub hv, p, hp, hv⟩, pair2 (hA.1 p hpA).1⟩
      · intro p hp q hq heq; by_contra hne
        exact (hA.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hne).1 heq
    exact ⟨by omega, hhi⟩
  let m0 : Nat := a0_mask5 (decide (ws 0 ∈ (Bs 0).1)) (decide (ws 1 ∈ (Bs 0).1)) (decide (ws 2 ∈ (Bs 0).1)) (decide (ws 3 ∈ (Bs 0).1)) (decide (ws 4 ∈ (Bs 0).1))
  let m1 : Nat := a0_mask5 (decide (ws 0 ∈ (Bs 1).1)) (decide (ws 1 ∈ (Bs 1).1)) (decide (ws 2 ∈ (Bs 1).1)) (decide (ws 3 ∈ (Bs 1).1)) (decide (ws 4 ∈ (Bs 1).1))
  let m2 : Nat := a0_mask5 (decide (ws 0 ∈ (Bs 2).1)) (decide (ws 1 ∈ (Bs 2).1)) (decide (ws 2 ∈ (Bs 2).1)) (decide (ws 3 ∈ (Bs 2).1)) (decide (ws 4 ∈ (Bs 2).1))
  let mOf (j : Fin 3) : Nat := match j.1 with | 0 => m0 | 1 => m1 | _ => m2
  have hm_bits (j : Fin 3) (k : Fin 5) : bit (mOf j) k.1 = decide (ws k ∈ (Bs j).1) := by
    fin_cases j
    · exact a0_bit_mask5_fin (fun t => decide (ws t ∈ (Bs 0).1)) k
    · exact a0_bit_mask5_fin (fun t => decide (ws t ∈ (Bs 1).1)) k
    · exact a0_bit_mask5_fin (fun t => decide (ws t ∈ (Bs 2).1)) k
  have hm0_bits (k : Fin 5) : bit m0 k.1 = decide (ws k ∈ (Bs 0).1) := hm_bits 0 k
  have hm1_bits (k : Fin 5) : bit m1 k.1 = decide (ws k ∈ (Bs 1).1) := hm_bits 1 k
  have hm2_bits (k : Fin 5) : bit m2 k.1 = decide (ws k ∈ (Bs 2).1) := hm_bits 2 k
  have hm_b0 (j : Fin 3) : bit (mOf j) 0 = decide (ws 0 ∈ (Bs j).1) := hm_bits j 0
  have hm_b1 (j : Fin 3) : bit (mOf j) 1 = decide (ws 1 ∈ (Bs j).1) := hm_bits j 1
  have hm_b2 (j : Fin 3) : bit (mOf j) 2 = decide (ws 2 ∈ (Bs j).1) := hm_bits j 2
  have hm_b3 (j : Fin 3) : bit (mOf j) 3 = decide (ws 3 ∈ (Bs j).1) := hm_bits j 3
  have hm_b4 (j : Fin 3) : bit (mOf j) 4 = decide (ws 4 ∈ (Bs j).1) := hm_bits j 4
  have hm_le (j : Fin 3) : mOf j ≤ 31 := by
    fin_cases j <;> exact (a0_bit_mask5 _ _ _ _ _).1
  have hm_pop (j : Fin 3) : pop5 (mOf j) = ((Bs j).1 ∩ W).card := by
    have h1 : (Bs j).1 ∩ W = W.filter (fun v => v ∈ (Bs j).1) := by ext v; simp [and_comm]
    rw [h1, hWeq, card_eq_sum_ones, sum_filter,
        sum_insert (by simp [hws_inj.ne]), sum_insert (by simp [hws_inj.ne]),
        sum_insert (by simp [hws_inj.ne]), sum_pair (hws_inj.ne (by decide))]
    unfold pop5; rw [hm_b0 j, hm_b1 j, hm_b2 j, hm_b3 j, hm_b4 j]
    simp only [b2n, decide_eq_true_eq]; omega
  have hm_valid (j : Fin 3) :
      mOf j ≤ 31 ∧ bit (mOf j) j.1 = false ∧ pop5 (and5 (mOf j) 24) ≤ 1 ∧ pop5 (mOf j) ≤ 4 := by
    refine ⟨hm_le j, ?_, ?_, ?_⟩
    · rw [hm_bits j ⟨j.1, by omega⟩, decide_eq_false_iff_not]
      intro hmem; exact disjoint_left.mp ((hA.1 _ (hA_xw j)).2 (Bs j) (hBs_c j)) hmem (by simp)
    · rw [pop5_and5]
      have hb24 : bit 24 0 = false ∧ bit 24 1 = false ∧ bit 24 2 = false ∧ bit 24 3 = true ∧ bit 24 4 = true := by decide
      rw [hb24.1, hb24.2.1, hb24.2.2.1, hb24.2.2.2.1, hb24.2.2.2.2, hm_b3 j, hm_b4 j]
      simp only [Bool.and_false, Bool.and_true, b2n, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte, zero_add]
      by_contra! hgt
      have h3 : ws 3 ∈ (Bs j).1 := by split_ifs at hgt with h3 h4 <;> omega
      have h4 : ws 4 ∈ (Bs j).1 := by split_ifs at hgt with h3 h4 <;> omega
      have hne : (Bs j).1 ≠ TxL := fun h => hTxL_notM (h ▸ (mem_filter.mp (Bs j).2).1)
      have hlin := QuadFrame.linear hL (Bs j).1 (QuadCore.subset hM (mem_filter.mp (Bs j).2).1) TxL (mem_filter.mp hTxL).1 hne
      have hsub : ({ws 3, ws 4} : B) ⊆ (Bs j).1 ∩ TxL := fun v hv =>
        mem_inter.mpr ⟨by rcases (show v = ws 3 ∨ v = ws 4 by simpa using hv) with rfl | rfl <;> assumption,
          by rw [hTxL_ws]; rcases (show v = ws 3 ∨ v = ws 4 by simpa using hv) with rfl | rfl <;> simp⟩
      have hc' := (card_le_card hsub).trans hlin; rw [card_pair (hws_inj.ne (by decide))] at hc'; omega
    · rw [hm_pop j]
      exact (card_le_card inter_subset_left).trans (QuadFrame.maxSize hL _ (QuadCore.subset hM (mem_filter.mp (Bs j).2).1))
  have hm_ov (a b : Fin 3) (hab : a ≠ b) : pop5 (and5 (mOf a) (mOf b)) ≤ 1 := by
    have hne : (Bs a).1 ≠ (Bs b).1 := fun h => his_inj.ne hab ((hBs_c a).symm.trans ((congrArg c (Subtype.ext h)).trans (hBs_c b)))
    have hlin := QuadFrame.linear hL _ (QuadCore.subset hM (mem_filter.mp (Bs a).2).1) _ (QuadCore.subset hM (mem_filter.mp (Bs b).2).1) hne
    have heq : pop5 (and5 (mOf a) (mOf b)) = (((Bs a).1 ∩ (Bs b).1) ∩ W).card := by
      have h1 : ((Bs a).1 ∩ (Bs b).1) ∩ W = W.filter (fun v => v ∈ (Bs a).1 ∧ v ∈ (Bs b).1) := by
        ext v; simp only [mem_inter, mem_filter]
        exact ⟨fun ⟨⟨ha, hb⟩, hw⟩ => ⟨hw, ha, hb⟩, fun ⟨hw, ha, hb⟩ => ⟨⟨ha, hb⟩, hw⟩⟩
      rw [h1, hWeq, card_eq_sum_ones, sum_filter,
          sum_insert (by simp [hws_inj.ne]), sum_insert (by simp [hws_inj.ne]),
          sum_insert (by simp [hws_inj.ne]), sum_pair (hws_inj.ne (by decide)),
          pop5_and5, hm_b0 a, hm_b0 b, hm_b1 a, hm_b1 b,
          hm_b2 a, hm_b2 b, hm_b3 a, hm_b3 b, hm_b4 a, hm_b4 b]
      simp only [b2n, Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [heq]; exact (card_le_card inter_subset_left).trans hlin
  have hfalse : checkTripleNy m0 m1 m2 = false :=
    checkTripleNy_all_false hTr hG1 hG2 hG3 hG4 (hm_valid 0) (hm_valid 1) (hm_valid 2)
      (hm_ov 0 1 (by decide)) (hm_ov 0 2 (by decide)) (hm_ov 1 2 (by decide)) hcanon
  let eOf (k : Nat) : Bool :=
    match k with
    | 0 => decide (({ws 0, ws 1} : B) ∈ E) | 1 => decide (({ws 0, ws 2} : B) ∈ E)
    | 2 => decide (({ws 0, ws 3} : B) ∈ E) | 3 => decide (({ws 0, ws 4} : B) ∈ E)
    | 4 => decide (({ws 1, ws 2} : B) ∈ E) | 5 => decide (({ws 1, ws 3} : B) ∈ E)
    | 6 => decide (({ws 1, ws 4} : B) ∈ E) | 7 => decide (({ws 2, ws 3} : B) ∈ E)
    | 8 => decide (({ws 2, ws 4} : B) ∈ E) | _ => false
  let ew : Nat :=
    b2n (eOf 0) + 2 * b2n (eOf 1) + 4 * b2n (eOf 2) + 8 * b2n (eOf 3) + 16 * b2n (eOf 4) +
    32 * b2n (eOf 5) + 64 * b2n (eOf 6) + 128 * b2n (eOf 7) + 256 * b2n (eOf 8)
  have hew_props : ew ≤ 511 ∧ (∀ k < 10, bit ew k = eOf k) := by
    have hbit_cons (b : Bool) (n k : Nat) :
        bit (b2n b + 2 * n) 0 = b ∧ bit (b2n b + 2 * n) (k + 1) = bit n k := by
      constructor
      · cases b <;> simp [bit, b2n]
      · unfold bit; rw [Nat.pow_succ']
        have hdiv : (b2n b + 2 * n) / (2 * 2 ^ k) = ((b2n b + 2 * n) / 2) / 2 ^ k := by
          rw [Nat.div_div_eq_div_mul]
        have h2 : (b2n b + 2 * n) / 2 = n := by cases b <;> simp [b2n] <;> omega
        rw [hdiv, h2]
    have hbit9 (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) :
        let v := b2n b0 + 2 * b2n b1 + 4 * b2n b2 + 8 * b2n b3 + 16 * b2n b4 +
                 32 * b2n b5 + 64 * b2n b6 + 128 * b2n b7 + 256 * b2n b8
        v ≤ 511 ∧ bit v 0 = b0 ∧ bit v 1 = b1 ∧ bit v 2 = b2 ∧ bit v 3 = b3 ∧
        bit v 4 = b4 ∧ bit v 5 = b5 ∧ bit v 6 = b6 ∧ bit v 7 = b7 ∧ bit v 8 = b8 ∧ bit v 9 = false := by
      dsimp only
      have hb : ∀ x : Bool, b2n x ≤ 1 := fun x => by cases x <;> decide
      have hv_eq : b2n b0 + 2 * b2n b1 + 4 * b2n b2 + 8 * b2n b3 + 16 * b2n b4 +
                   32 * b2n b5 + 64 * b2n b6 + 128 * b2n b7 + 256 * b2n b8 =
                   b2n b0 + 2 * (b2n b1 + 2 * (b2n b2 + 2 * (b2n b3 + 2 * (b2n b4 +
                   2 * (b2n b5 + 2 * (b2n b6 + 2 * (b2n b7 + 2 * (b2n b8 + 2 * 0)))))))) := by ring
      have hv_le : b2n b0 + 2 * b2n b1 + 4 * b2n b2 + 8 * b2n b3 + 16 * b2n b4 +
                   32 * b2n b5 + 64 * b2n b6 + 128 * b2n b7 + 256 * b2n b8 ≤ 511 := by
        have := hb b0; have := hb b1; have := hb b2; have := hb b3; have := hb b4
        have := hb b5; have := hb b6; have := hb b7; have := hb b8; omega
      refine ⟨hv_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hv_eq]
      · exact (hbit_cons _ _ 0).1
      · rw [(hbit_cons _ _ 0).2]; exact (hbit_cons _ _ 0).1
      · rw [(hbit_cons _ _ 1).2, (hbit_cons _ _ 0).2]; exact (hbit_cons _ _ 0).1
      · rw [(hbit_cons _ _ 2).2, (hbit_cons _ _ 1).2, (hbit_cons _ _ 0).2]; exact (hbit_cons _ _ 0).1
      · rw [(hbit_cons _ _ 3).2, (hbit_cons _ _ 2).2, (hbit_cons _ _ 1).2, (hbit_cons _ _ 0).2]; exact (hbit_cons _ _ 0).1
      · rw [(hbit_cons _ _ 4).2, (hbit_cons _ _ 3).2, (hbit_cons _ _ 2).2, (hbit_cons _ _ 1).2, (hbit_cons _ _ 0).2]; exact (hbit_cons _ _ 0).1
      · rw [(hbit_cons _ _ 5).2, (hbit_cons _ _ 4).2, (hbit_cons _ _ 3).2, (hbit_cons _ _ 2).2, (hbit_cons _ _ 1).2, (hbit_cons _ _ 0).2]; exact (hbit_cons _ _ 0).1
      · rw [(hbit_cons _ _ 6).2, (hbit_cons _ _ 5).2, (hbit_cons _ _ 4).2, (hbit_cons _ _ 3).2, (hbit_cons _ _ 2).2, (hbit_cons _ _ 1).2, (hbit_cons _ _ 0).2]; exact (hbit_cons _ _ 0).1
      · rw [(hbit_cons _ _ 7).2, (hbit_cons _ _ 6).2, (hbit_cons _ _ 5).2, (hbit_cons _ _ 4).2, (hbit_cons _ _ 3).2, (hbit_cons _ _ 2).2, (hbit_cons _ _ 1).2, (hbit_cons _ _ 0).2]; exact (hbit_cons _ _ 0).1
      · rw [(hbit_cons _ _ 8).2, (hbit_cons _ _ 7).2, (hbit_cons _ _ 6).2, (hbit_cons _ _ 5).2, (hbit_cons _ _ 4).2, (hbit_cons _ _ 3).2, (hbit_cons _ _ 2).2, (hbit_cons _ _ 1).2, (hbit_cons _ _ 0).2]; rfl
    have h := hbit9 (eOf 0) (eOf 1) (eOf 2) (eOf 3) (eOf 4) (eOf 5) (eOf 6) (eOf 7) (eOf 8)
    refine ⟨h.1, fun k hk => ?_⟩
    interval_cases k
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1
    · exact h.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2
  have hw34_notE : ({ws 3, ws 4} : B) ∉ E := fun h => hw34_notP (mem_sdiff.mp h).1
  have hew_pair (a b : Fin 5) (hab : a ≠ b) : bit ew (pairIdx a.1 b.1) = decide (({ws a, ws b} : B) ∈ E) := by
    rw [hew_props.2 _ (a0ny_pairIdx_lt10 a b hab)]
    exact a0ny_eOf_pair (fun u v => decide (({ws u, ws v} : B) ∈ E))
      (fun u v => by rw [Finset.pair_comm]) (decide_eq_false hw34_notE) a b hab
  let forbE := or10 512 (or10 (maskForb m0) (or10 (maskForb m1) (maskForb m2)))
  let badE := or10 ew forbE
  have hforb_le : forbE ≤ 1023 := or10_le _ _
  have hdisj_forb : disj10 ew forbE = true := by
    have h512 : disj10 ew 512 = true := by
      rw [disj10_iff]; intro e he; rw [hew_props.2 e he]; interval_cases e <;> simp [eOf, bit]
    have hm_disj (j : Fin 3) : disj10 ew (maskForb (mOf j)) = true := by
      rw [disj10_iff]; intro e he
      have hpair_not (a b : Fin 5) (hab : a ≠ b) (hE : ({ws a, ws b} : B) ∈ E) (ha : ws a ∈ (Bs j).1) (hb : ws b ∈ (Bs j).1) : False :=
        E19H4Absorb7Pd9.lin_disj_pair_triple hL hM (T := Bs j) (hws_inj.ne hab) ha hb (mem_sdiff.mp hE).1
      have hchk (a b : Fin 5) (hab : a ≠ b) (h1 : bit ew e = decide (({ws a, ws b} : B) ∈ E))
          (h2 : bit (maskForb (mOf j)) e = (bit (mOf j) a.1 && bit (mOf j) b.1)) :
          (!(bit ew e && bit (maskForb (mOf j)) e)) = true := by
        rw [h1, h2, hm_bits j a, hm_bits j b, Bool.not_eq_true']; by_contra h
        have h' := Bool.eq_true_of_not_eq_false h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
        exact hpair_not a b hab h'.1 h'.2.1 h'.2.2
      have hm := a0ny_maskForb_bits (mOf j)
      have hew_e := hew_props.2 e he
      interval_cases e
      · simpa using hchk 0 1 (by decide) hew_e hm.1
      · simpa using hchk 0 2 (by decide) hew_e hm.2.1
      · simpa using hchk 0 3 (by decide) hew_e hm.2.2.1
      · simpa using hchk 0 4 (by decide) hew_e hm.2.2.2.1
      · simpa using hchk 1 2 (by decide) hew_e hm.2.2.2.2.1
      · simpa using hchk 1 3 (by decide) hew_e hm.2.2.2.2.2.1
      · simpa using hchk 1 4 (by decide) hew_e hm.2.2.2.2.2.2.1
      · simpa using hchk 2 3 (by decide) hew_e hm.2.2.2.2.2.2.2.1
      · simpa using hchk 2 4 (by decide) hew_e hm.2.2.2.2.2.2.2.2.1
      · rw [hew_e]; rfl
    exact disj10_or10_right (by omega) (or10_le _ _) h512
      (disj10_or10_right (maskForb_le _) (or10_le _ _) (hm_disj 0)
        (disj10_or10_right (maskForb_le _) (maskForb_le _) (hm_disj 1) (hm_disj 2)))
  have hdegW_eq (k : Fin 5) : (nb E (ws k) ∩ W).card = degW ew k.1 := by
    have h1 : nb E (ws k) ∩ W = W.filter (fun u => ({ws k, u} : B) ∈ E) := by
      ext u; simp only [mem_inter, mem_filter, mem_nb, and_comm]
    have hno (v : V) : ({v, v} : B) ∉ E := fun h => not_self_nb v (mem_nb.mpr (mem_sdiff.mp h).1)
    rw [h1, hWeq, card_eq_sum_ones, sum_filter,
        sum_insert (by simp [hws_inj.ne]), sum_insert (by simp [hws_inj.ne]),
        sum_insert (by simp [hws_inj.ne]), sum_pair (hws_inj.ne (by decide))]
    have hself (i : Fin 5) : (if ({ws i, ws i} : B) ∈ E then 1 else 0) = 0 := if_neg (hno (ws i))
    have hpe (a b : Fin 5) (hab : a ≠ b) (e : Nat) (he : pairIdx a.1 b.1 = e) :
        (if ({ws a, ws b} : B) ∈ E then 1 else 0) = b2n (bit ew e) := by
      rw [← he]; exact a0ny_ite_eq_b2n _ (hew_pair a b hab)
    have hdw0 : degW ew (0 : Fin 5).1 = b2n (bit ew 0) + b2n (bit ew 1) + b2n (bit ew 2) + b2n (bit ew 3) := rfl
    have hdw1 : degW ew (1 : Fin 5).1 = b2n (bit ew 0) + b2n (bit ew 4) + b2n (bit ew 5) + b2n (bit ew 6) := rfl
    have hdw2 : degW ew (2 : Fin 5).1 = b2n (bit ew 1) + b2n (bit ew 4) + b2n (bit ew 7) + b2n (bit ew 8) := rfl
    have hdw3 : degW ew (3 : Fin 5).1 = b2n (bit ew 2) + b2n (bit ew 5) + b2n (bit ew 7) + b2n (bit ew 9) := rfl
    have hdw4 : degW ew (4 : Fin 5).1 = b2n (bit ew 3) + b2n (bit ew 6) + b2n (bit ew 8) + b2n (bit ew 9) := rfl
    have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by fin_cases k <;> simp
    rcases hcase with rfl | rfl | rfl | rfl | rfl
    · rw [hdw0, hself 0, hpe 0 1 (by decide) 0 rfl, hpe 0 2 (by decide) 1 rfl, hpe 0 3 (by decide) 2 rfl, hpe 0 4 (by decide) 3 rfl]; omega
    · rw [hdw1, hpe 1 0 (by decide) 0 rfl, hself 1, hpe 1 2 (by decide) 4 rfl, hpe 1 3 (by decide) 5 rfl, hpe 1 4 (by decide) 6 rfl]; omega
    · rw [hdw2, hpe 2 0 (by decide) 1 rfl, hpe 2 1 (by decide) 4 rfl, hself 2, hpe 2 3 (by decide) 7 rfl, hpe 2 4 (by decide) 8 rfl]; omega
    · rw [hdw3, hpe 3 0 (by decide) 2 rfl, hpe 3 1 (by decide) 5 rfl, hpe 3 2 (by decide) 7 rfl, hself 3, hpe 3 4 (by decide) 9 rfl]; omega
    · rw [hdw4, hpe 4 0 (by decide) 3 rfl, hpe 4 1 (by decide) 6 rfl, hpe 4 2 (by decide) 8 rfl, hpe 4 3 (by decide) 9 rfl, hself 4]; omega
  let AF := A.filter fun p => p.2 ∉ used c A x
  let pzS (w : V) : Assign := AF.filter fun p => w ∈ p.1 ∧ (p.1 ∩ Y).Nonempty
  let pOf (k : Fin 5) : Nat := (pzS (ws k)).card
  let p0 := pOf 0; let p1 := pOf 1; let p2 := pOf 2; let p3 := pOf 3; let p4 := pOf 4
  let rOf (k : Fin 5) : Nat := if 0 < pOf k then rdeg M A (ws k) else degW ew k.1
  let r0 := rOf 0; let r1 := rOf 1; let r2 := rOf 2; let r3 := rOf 3; let r4 := rOf 4
  let rrOf (k : Fin 5) : Nat := if 0 < pOf k then rdeg M A (ws k) else degW ew k.1 + (nb E (ws k) ∩ Y5).card
  let rr0 := rrOf 0; let rr1 := rrOf 1; let rr2 := rrOf 2; let rr3 := rrOf 3; let rr4 := rrOf 4
  have hnb_split (k : Fin 5) : degW ew k.1 + (nb E (ws k) ∩ Y).card = rdeg M A (ws k) := by
    change degW ew k.1 + (nb E (ws k) ∩ Y).card = PairDegree E (ws k)
    rw [← hdegW_eq k, ← nb_card hE2 (ws k)]
    have hdisj : Disjoint (nb E (ws k) ∩ W) (nb E (ws k) ∩ Y) := disjoint_left.mpr fun u h1 h2 =>
      (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_insert_of_mem (mem_inter.mp h2).2)
    have hun : (nb E (ws k) ∩ W) ∪ (nb E (ws k) ∩ Y) = nb E (ws k) := by
      ext u; simp only [mem_union, mem_inter]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hu; by_cases huY : u ∈ Y
        · exact Or.inr ⟨hu, huY⟩
        · have hux : u ≠ x := fun h => by
            subst h; have h1 := mem_nb.mp hu; rw [Finset.pair_comm] at h1
            exact (mem_sdiff.mp (hws_W k)).2 (mem_insert_of_mem (mem_nb.mpr h1))
          exact Or.inl ⟨hu, mem_sdiff.mpr ⟨mem_univ u, by simp [hux, huY]⟩⟩
    rw [← card_union_of_disjoint hdisj, hun]
  have hrr_le_rdeg (k : Fin 5) : rOf k ≤ rrOf k ∧ rrOf k ≤ rdeg M A (ws k) := by
    have h5 : (nb E (ws k) ∩ Y5).card ≤ (nb E (ws k) ∩ Y).card := card_le_card (inter_subset_inter (Subset.refl _) hY5_sub)
    have hs := hnb_split k
    dsimp only [rOf, rrOf]; split_ifs <;> omega
  have hr_le_rdeg (k : Fin 5) : rOf k ≤ rdeg M A (ws k) := (hrr_le_rdeg k).1.trans (hrr_le_rdeg k).2
  have hnw_rr_le (k : Fin 5) : rrOf k - degW ew k.1 ≤ (nb E (ws k) ∩ Y).card := by
    have := hnb_split k; have := (hrr_le_rdeg k).2; omega
  have hnw_rr_ge_y5 (k : Fin 5) : (nb E (ws k) ∩ Y5).card ≤ rrOf k - degW ew k.1 := by
    have h5 : (nb E (ws k) ∩ Y5).card ≤ (nb E (ws k) ∩ Y).card := card_le_card (inter_subset_inter (Subset.refl _) hY5_sub)
    have hs := hnb_split k
    dsimp only [rrOf]; split_ifs <;> omega
  have hpz_rdeg (k : Fin 5) (hp : 0 < pOf k) : 5 ≤ rdeg M A (ws k) ∧ rdeg M A (ws k) ≤ 6 := by
    obtain ⟨p, hp'⟩ := card_pos.mp hp
    obtain ⟨hpAF, hwp, ⟨y, hy⟩⟩ := mem_filter.mp hp'
    obtain ⟨hpA, hpcol⟩ := mem_filter.mp hpAF
    have hyP := (mem_inter.mp hy).1; have hyY := (mem_inter.mp hy).2
    have hwy : ws k ≠ y := fun h => (mem_sdiff.mp (hws_W k)).2 (mem_insert_of_mem (h ▸ hyY))
    have hpeq : p.1 = {y, ws k} := by
      obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 p hpA).1) hyP
      rw [hz, (show ws k = y ∨ ws k = z by simpa [hz] using hwp).resolve_left hwy]
    have hp1 : (({y, ws k} : B), p.2) ∈ A := (Prod.ext hpeq rfl : p = ({y, ws k}, p.2)) ▸ hpA
    have h5 := (swap_rdeg_ge hA hmin (mem_nb.mp hyY) hp1 hpcol).2
    exact ⟨by omega, hr6 A hA hmin (ws k)⟩
  have hnbY_add_pz (k : Fin 5) : (nb E (ws k) ∩ Y).card + pOf k ≤ 6 := by
    let Sy := (pzS (ws k)).biUnion fun p => p.1 ∩ Y
    have hcard : Sy.card = pOf k := by
      rw [card_biUnion]
      · calc ∑ p ∈ pzS (ws k), (p.1 ∩ Y).card = ∑ _p ∈ pzS (ws k), 1 := sum_congr rfl fun p hp => by
              obtain ⟨hpAF, hwp, ⟨y, hy⟩⟩ := mem_filter.mp hp; have hpA := (mem_filter.mp hpAF).1
              have hwy : ws k ≠ y := fun h => (mem_sdiff.mp (hws_W k)).2 (mem_insert_of_mem (h ▸ (mem_inter.mp hy).2))
              have hpeq : p.1 = {y, ws k} := by obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 p hpA).1) (mem_inter.mp hy).1; rw [hz, (show ws k = y ∨ ws k = z by simpa [hz] using hwp).resolve_left hwy]
              have hwY : ws k ∉ Y := fun h => (mem_sdiff.mp (hws_W k)).2 (mem_insert_of_mem h)
              have : p.1 ∩ Y = {y} := by rw [hpeq]; ext u; simp [(mem_inter.mp hy).2, hwY]
              rw [this, card_singleton]
          _ = pOf k := by rw [sum_const, smul_eq_mul, mul_one]
      · intro p hp q hq hne; refine disjoint_left.mpr fun y h1 h2 => ?_
        have hpA := (mem_filter.mp (mem_filter.mp hp).1).1; have hqA := (mem_filter.mp (mem_filter.mp hq).1).1
        have hwy : ws k ≠ y := fun h => (mem_sdiff.mp (hws_W k)).2 (mem_insert_of_mem (h ▸ (mem_inter.mp h1).2))
        have heqp : p.1 = {y, ws k} := by obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 p hpA).1) (mem_inter.mp h1).1; rw [hz, (show ws k = y ∨ ws k = z by simpa [hz] using (mem_filter.mp hp).2.1).resolve_left hwy]
        have heqq : q.1 = {y, ws k} := by obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 q hqA).1) (mem_inter.mp h2).1; rw [hz, (show ws k = y ∨ ws k = z by simpa [hz] using (mem_filter.mp hq).2.1).resolve_left hwy]
        exact (hA.2 p hpA q hqA hne).1 (heqp.trans heqq.symm)
    have hdisj : Disjoint (nb E (ws k) ∩ Y) Sy := disjoint_left.mpr fun y h1 h2 => by
      obtain ⟨p, hp, hy⟩ := mem_biUnion.mp h2; have hpA := (mem_filter.mp (mem_filter.mp hp).1).1
      have hwy : ws k ≠ y := fun h => (mem_sdiff.mp (hws_W k)).2 (mem_insert_of_mem (h ▸ (mem_inter.mp h1).2))
      have heq : p.1 = {ws k, y} := by obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 p hpA).1) (mem_filter.mp hp).2.1; rw [hz, (show y = ws k ∨ y = z by simpa [hz] using (mem_inter.mp hy).1).resolve_left hwy.symm]
      exact (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h1).1)).2 (mem_image.mpr ⟨p, hpA, heq⟩)
    have hc' : ((nb E (ws k) ∩ Y) ∪ Sy).card ≤ Y.card := card_le_card (union_subset inter_subset_right (biUnion_subset.mpr fun _ _ => inter_subset_right))
    rw [card_union_of_disjoint hdisj, hcard, hYcard] at hc'; exact hc'
  let isRec (j : Fin 3) : Prop := ∃ f : I, f ∉ used c A x ∧ f ∉ used c A (ws ⟨j.1, by omega⟩)
  have hrec_card : (univ.filter isRec).card ≤ 1 := by
    by_contra! hgt
    obtain ⟨j1, hj1, j2, hj2, hj12⟩ := one_lt_card.mp hgt
    obtain ⟨f1, hf1x, hf1w⟩ := (mem_filter.mp hj1).2
    obtain ⟨f2, hf2x, hf2w⟩ := (mem_filter.mp hj2).2
    obtain ⟨y, hy⟩ := card_pos.mp (by change 0 < (a0_Y5 M c A x).card; omega : 0 < Y5.card)
    have hi1 : is j1 ∈ used c A y := a0_recolor_mem hA hmin (hA_xw j1) hf1x hf1w (mem_nb.mp (hY5_sub hy))
    have hi2 : is j2 ∈ used c A y := a0_recolor_mem hA hmin (hA_xw j2) hf2x hf2w (mem_nb.mp (hY5_sub hy))
    have hsub : ({is j1, is j2} : Finset I) ⊆ used c A y ∩ used c A x := fun col hcol => by
      rcases (show col = is j1 ∨ col = is j2 by simpa using hcol) with rfl | rfl
      · exact mem_inter.mpr ⟨hi1, by rw [husedx]; fin_cases j1 <;> simp⟩
      · exact mem_inter.mpr ⟨hi2, by rw [husedx]; fin_cases j2 <;> simp⟩
    have hc' := (card_le_card hsub).trans (a0_y5_props hM hc hA hmin hrx hacx htdx hy).2.1
    rw [card_pair (his_inj.ne hj12)] at hc'; omega
  let bm : Nat := b2n (decide (isRec 0)) + 2 * b2n (decide (isRec 1)) + 4 * b2n (decide (isRec 2))
  let csz2 : Nat := b2n (decide (2 ≤ csz c (is 0))) + 2 * b2n (decide (2 ≤ csz c (is 1))) + 4 * b2n (decide (2 ≤ csz c (is 2)))
  let u0 : Nat := b2n (decide (is 0 ∈ used c A (ws 0))) + 2 * b2n (decide (is 1 ∈ used c A (ws 0))) + 4 * b2n (decide (is 2 ∈ used c A (ws 0)))
  let u1 : Nat := b2n (decide (is 0 ∈ used c A (ws 1))) + 2 * b2n (decide (is 1 ∈ used c A (ws 1))) + 4 * b2n (decide (is 2 ∈ used c A (ws 1)))
  let u2 : Nat := b2n (decide (is 0 ∈ used c A (ws 2))) + 2 * b2n (decide (is 1 ∈ used c A (ws 2))) + 4 * b2n (decide (is 2 ∈ used c A (ws 2)))
  let u3 : Nat := b2n (decide (is 0 ∈ used c A (ws 3))) + 2 * b2n (decide (is 1 ∈ used c A (ws 3))) + 4 * b2n (decide (is 2 ∈ used c A (ws 3)))
  let u4 : Nat := b2n (decide (is 0 ∈ used c A (ws 4))) + 2 * b2n (decide (is 1 ∈ used c A (ws 4))) + 4 * b2n (decide (is 2 ∈ used c A (ws 4)))
  let uOf (k : Fin 5) : Nat := match k.1 with | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | _ => u4
  have hbm_props := bit_mask3 (decide (isRec 0)) (decide (isRec 1)) (decide (isRec 2))
  have hcsz_props := bit_mask3 (decide (2 ≤ csz c (is 0))) (decide (2 ≤ csz c (is 1))) (decide (2 ≤ csz c (is 2)))
  have hu_le (k : Fin 5) : uOf k ≤ 7 := by fin_cases k <;> exact (bit_mask3 _ _ _).1
  have hu_bit (k : Fin 5) (j : Fin 3) : bit (uOf k) j.1 = decide (is j ∈ used c A (ws k)) := by
    have h (w : V) :
        bit (b2n (decide (is 0 ∈ used c A w)) + 2 * b2n (decide (is 1 ∈ used c A w)) + 4 * b2n (decide (is 2 ∈ used c A w))) j.1 =
        decide (is j ∈ used c A w) := by
      have hm := bit_mask3 (decide (is 0 ∈ used c A w)) (decide (is 1 ∈ used c A w)) (decide (is 2 ∈ used c A w))
      fin_cases j; exact hm.2.1; exact hm.2.2.1; exact hm.2.2.2
    fin_cases k <;> exact h _
  have hcsz_bit (j : Fin 3) : bit csz2 j.1 = decide (2 ≤ csz c (is j)) := by
    fin_cases j; exact hcsz_props.2.1; exact hcsz_props.2.2.1; exact hcsz_props.2.2.2
  have hbm_bit (j : Fin 3) : bit bm j.1 = decide (isRec j) := by
    fin_cases j; exact hbm_props.2.1; exact hbm_props.2.2.1; exact hbm_props.2.2.2
  have hbi_ex : ∃ bi ≤ 3, bmOfIdx bi = bm := by
    have hcnt : b2n (decide (isRec 0)) + b2n (decide (isRec 1)) + b2n (decide (isRec 2)) ≤ 1 := by
      have h1 : (univ.filter isRec).card = b2n (decide (isRec 0)) + b2n (decide (isRec 1)) + b2n (decide (isRec 2)) := by
        rw [card_eq_sum_ones, sum_filter, Fin.sum_univ_three, a0ny_ite_eq_b2n _ rfl, a0ny_ite_eq_b2n _ rfl, a0ny_ite_eq_b2n _ rfl]
      omega
    exact a0ny_bm_of_sum (decide (isRec 0)) (decide (isRec 1)) (decide (isRec 2)) hcnt
  obtain ⟨bi, hbi, hbm_eq⟩ := hbi_ex
  have hbu_bit (k : Fin 5) (j : Fin 3) : bit (buW m0 m1 m2 k.1) j.1 = decide (k.1 = j.1 ∨ ws k ∈ (Bs j).1) := by
    have h3 (b0 b1 b2 : Bool) : bit (b2n b0 + 2 * b2n b1 + 4 * b2n b2) 0 = b0 ∧ bit (b2n b0 + 2 * b2n b1 + 4 * b2n b2) 1 = b1 ∧ bit (b2n b0 + 2 * b2n b1 + 4 * b2n b2) 2 = b2 := (bit_mask3 b0 b1 b2).2
    have h0' (b1 b2 : Bool) : bit (1 + 2 * b2n b1 + 4 * b2n b2) 0 = true ∧ bit (1 + 2 * b2n b1 + 4 * b2n b2) 1 = b1 ∧ bit (1 + 2 * b2n b1 + 4 * b2n b2) 2 = b2 := by cases b1 <;> cases b2 <;> decide
    have h1' (b0 b2 : Bool) : bit (2 + b2n b0 + 4 * b2n b2) 0 = b0 ∧ bit (2 + b2n b0 + 4 * b2n b2) 1 = true ∧ bit (2 + b2n b0 + 4 * b2n b2) 2 = b2 := by cases b0 <;> cases b2 <;> decide
    have h2' (b0 b1 : Bool) : bit (4 + b2n b0 + 2 * b2n b1) 0 = b0 ∧ bit (4 + b2n b0 + 2 * b2n b1) 1 = b1 ∧ bit (4 + b2n b0 + 2 * b2n b1) 2 = true := by cases b0 <;> cases b1 <;> decide
    fin_cases k <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, buW]
    · simp [(h0' _ _).1]
    · rw [(h0' _ _).2.1]; simpa using hm1_bits 0
    · rw [(h0' _ _).2.2]; simpa using hm2_bits 0
    · rw [(h1' _ _).1]; simpa using hm0_bits 1
    · simp [(h1' _ _).2.1]
    · rw [(h1' _ _).2.2]; simpa using hm2_bits 1
    · rw [(h2' _ _).1]; simpa using hm0_bits 2
    · rw [(h2' _ _).2.1]; simpa using hm1_bits 2
    · simp [(h2' _ _).2.2]
    · rw [(h3 _ _ _).1]; simpa using hm0_bits 3
    · rw [(h3 _ _ _).2.1]; simpa using hm1_bits 3
    · rw [(h3 _ _ _).2.2]; simpa using hm2_bits 3
    · rw [(h3 _ _ _).1]; simpa using hm0_bits 4
    · rw [(h3 _ _ _).2.1]; simpa using hm1_bits 4
    · rw [(h3 _ _ _).2.2]; simpa using hm2_bits 4
  have hsub_bu (k : Fin 5) : sub3 (buW m0 m1 m2 k.1) (uOf k) = true := by
    refine sub3_of_bits ?_ ?_ ?_
    · intro h; have hb := hbu_bit k 0; dsimp only [Fin.val_zero] at hb; rw [hb, decide_eq_true_eq] at h
      have hu := hu_bit k 0; dsimp only [Fin.val_zero] at hu; rw [hu, decide_eq_true_eq]
      rcases h with hk0 | hmem
      · exact (show ws ⟨0, by decide⟩ = ws k from congrArg ws (Fin.ext hk0.symm)) ▸ mem_union_right _ (mem_pc.mpr ⟨_, hA_xw 0, by simp, rfl⟩)
      · exact mem_union_left _ (mem_tc.mpr ⟨Bs 0, hmem, hBs_c 0⟩)
    · intro h; have hb := hbu_bit k 1; dsimp only [Fin.val_one] at hb; rw [hb, decide_eq_true_eq] at h
      have hu := hu_bit k 1; dsimp only [Fin.val_one] at hu; rw [hu, decide_eq_true_eq]
      rcases h with hk1 | hmem
      · exact (show ws ⟨1, by decide⟩ = ws k from congrArg ws (Fin.ext hk1.symm)) ▸ mem_union_right _ (mem_pc.mpr ⟨_, hA_xw 1, by simp, rfl⟩)
      · exact mem_union_left _ (mem_tc.mpr ⟨Bs 1, hmem, hBs_c 1⟩)
    · intro h; have hb := hbu_bit k 2; dsimp only [Fin.val_two] at hb; rw [hb, decide_eq_true_eq] at h
      have hu := hu_bit k 2; dsimp only [Fin.val_two] at hu; rw [hu, decide_eq_true_eq]
      rcases h with hk2 | hmem
      · exact (show ws ⟨2, by decide⟩ = ws k from congrArg ws (Fin.ext hk2.symm)) ▸ mem_union_right _ (mem_pc.mpr ⟨_, hA_xw 2, by simp, rfl⟩)
      · exact mem_union_left _ (mem_tc.mpr ⟨Bs 2, hmem, hBs_c 2⟩)
  have hcanY5_of_nb (k : Fin 5) (hne : (nb E (ws k) ∩ Y5).Nonempty) : canY5U bm (uOf k) = true := by
    obtain ⟨y, hy⟩ := hne
    have hy5 := (mem_inter.mp hy).2
    have hun := no_add hA hmin (mem_nb.mp (mem_inter.mp hy).1)
    have hyu := (a0_y5_props hM hc hA hmin hrx hacx htdx hy5).2.1
    have hU2 : 2 ≤ pop3 (uOf k) := by
      have hU_eq : (used c A (ws k) ∩ used c A x).card = pop3 (uOf k) := by
        have h1 : used c A (ws k) ∩ used c A x = (used c A x).filter (fun col => col ∈ used c A (ws k)) := by ext col; simp [and_comm]
        rw [h1, husedx, card_eq_sum_ones, sum_filter, sum_insert (by simp [his_inj.ne]), sum_pair (his_inj.ne (by decide))]
        unfold pop3; rw [a0ny_ite_eq_b2n _ (hu_bit k 0), a0ny_ite_eq_b2n _ (hu_bit k 1), a0ny_ite_eq_b2n _ (hu_bit k 2)]
        dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]; omega
      have hsub : used c A x \ (used c A y ∩ used c A x) ⊆ used c A (ws k) ∩ used c A x := fun col hcol => by
        have hc1 := (mem_sdiff.mp hcol).1
        have hny : col ∉ used c A y := fun h => (mem_sdiff.mp hcol).2 (mem_inter.mpr ⟨h, hc1⟩)
        exact mem_inter.mpr ⟨(mem_union.mp (hun ▸ mem_univ col)).resolve_right hny, hc1⟩
      have hs := card_sdiff_add_card_eq_card (inter_subset_right (s₁ := used c A y) (s₂ := used c A x))
      have hc' := card_le_card hsub; omega
    unfold canY5U
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨hU2, ?_⟩
    by_cases hbm0 : bm = 0
    · exact Or.inl hbm0
    · right
      have hex_j : ∃ j : Fin 3, isRec j := by
        by_contra! hnone
        have : bm = 0 := by dsimp only [bm]; simp [hnone 0, hnone 1, hnone 2, b2n]
        exact hbm0 this
      obtain ⟨j, f, hfx, hfw⟩ := hex_j
      have hij_y : is j ∈ used c A y := a0_recolor_mem hA hmin (hA_xw j) hfx hfw (mem_nb.mp (hY5_sub hy5))
      have hbit_j : bit bm j.1 = true := by rw [hbm_bit j, decide_eq_true_eq]; exact ⟨f, hfx, hfw⟩
      have hother (c0 : Fin 3) : bit (uOf k) c0.1 = true ∨ bit bm c0.1 = true := by
        by_cases hcj : c0 = j
        · exact Or.inr (hcj ▸ hbit_j)
        · left; rw [hu_bit k c0, decide_eq_true_eq]
          have hnot_y : is c0 ∉ used c A y := fun hc0y => by
            have hsub : ({is j, is c0} : Finset I) ⊆ used c A y ∩ used c A x := fun col hcol => by
              rcases (show col = is j ∨ col = is c0 by simpa using hcol) with rfl | rfl
              · exact mem_inter.mpr ⟨hij_y, by rw [husedx]; fin_cases j <;> simp⟩
              · exact mem_inter.mpr ⟨hc0y, by rw [husedx]; fin_cases c0 <;> simp⟩
            have hc' := (card_le_card hsub).trans hyu
            rw [card_pair (his_inj.ne (Ne.symm hcj))] at hc'; omega
          exact (mem_union.mp (hun ▸ mem_univ (is c0))).resolve_right hnot_y
      exact or3_eq_seven (hother 0) (hother 1) (hother 2)
  have hqd_le (k : Fin 5) : qdW m0 m1 m2 k.1 ≤ ((Triples M).filter fun T => T.card = 4 ∧ ws k ∈ T).card := by
    let Q3 : Finset (Fin 3) := univ.filter fun j => pop5 (mOf j) = 4 ∧ ws k ∈ (Bs j).1
    have hcard_Q : Q3.card = qdW m0 m1 m2 k.1 := by
      unfold qdW; rw [card_eq_sum_ones, sum_filter, Fin.sum_univ_three]
      change (if pop5 m0 = 4 ∧ ws k ∈ (Bs 0).1 then 1 else 0) +
             (if pop5 m1 = 4 ∧ ws k ∈ (Bs 1).1 then 1 else 0) +
             (if pop5 m2 = 4 ∧ ws k ∈ (Bs 2).1 then 1 else 0) = _
      rw [a0ny_ite_and_eq_b2n (pop5 m0) _ (hm0_bits k), a0ny_ite_and_eq_b2n (pop5 m1) _ (hm1_bits k), a0ny_ite_and_eq_b2n (pop5 m2) _ (hm2_bits k)]
    rw [← hcard_Q]
    refine card_le_card_of_injOn (fun j => (Bs j).1) ?_ ?_
    · intro j hj; obtain ⟨_, hp4, hmem⟩ := mem_filter.mp hj
      have h4 : (Bs j).1.card = 4 := by
        have hge : 4 ≤ (Bs j).1.card := by rw [← hp4, hm_pop j]; exact card_le_card inter_subset_left
        have hle := QuadFrame.maxSize hL _ (QuadCore.subset hM (mem_filter.mp (Bs j).2).1); omega
      exact mem_filter.mpr ⟨(Bs j).2, h4, hmem⟩
    · intro a _ b _ heq; exact his_inj ((hBs_c a).symm.trans ((congrArg c (Subtype.ext heq)).trans (hBs_c b)))
  have hforbE_def : forbE = or10 512 (or10 (maskForb m0) (or10 (maskForb m1) (maskForb m2))) := rfl
  have hbadE_def : badE = or10 ew forbE := rfl
  have hcsz_le7 : csz2 ≤ 7 := hcsz_props.1
  have hew_9 : bit ew 9 = false := hew_props.2 9 (by omega)
  clear_value badE forbE ew eOf bm csz2 u0 u1 u2 u3 u4 m0 m1 m2
  have htd_le (k : Fin 5) : tdW m0 m1 m2 k.1 + (tc c (ws k) \ used c A x).card ≤ td M (ws k) := by
    have htc_card : (tc c (ws k)).card = td M (ws k) := by
      rw [← ti_card]; unfold tc; exact card_image_of_injOn fun a ha b hb he => by
        by_contra hn; exact hc a b hn ⟨ws k, mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩⟩ he
    have hsp := card_sdiff_add_card_inter (tc c (ws k)) (used c A x)
    have hU : tdW m0 m1 m2 k.1 ≤ (tc c (ws k) ∩ used c A x).card := by
      let T3 : Finset (Fin 3) := univ.filter fun j => ws k ∈ (Bs j).1
      have hcard_T : T3.card = tdW m0 m1 m2 k.1 := by
        rw [card_eq_sum_ones, sum_filter, Fin.sum_univ_three]
        have hnot0 : ws 0 ∉ (Bs 0).1 := fun h => disjoint_left.mp ((hA.1 _ (hA_xw 0)).2 (Bs 0) (hBs_c 0)) h (by simp)
        have hnot1 : ws 1 ∉ (Bs 1).1 := fun h => disjoint_left.mp ((hA.1 _ (hA_xw 1)).2 (Bs 1) (hBs_c 1)) h (by simp)
        have hnot2 : ws 2 ∉ (Bs 2).1 := fun h => disjoint_left.mp ((hA.1 _ (hA_xw 2)).2 (Bs 2) (hBs_c 2)) h (by simp)
        rw [a0ny_tdW_fin m0 m1 m2 k (by have h0 := hm0_bits 0; dsimp only [Fin.val_zero] at h0; rw [h0]; exact decide_eq_false hnot0)
          (by have h1 := hm1_bits 1; dsimp only [Fin.val_one] at h1; rw [h1]; exact decide_eq_false hnot1)
          (by have h2 := hm2_bits 2; dsimp only [Fin.val_two] at h2; rw [h2]; exact decide_eq_false hnot2), hm0_bits k, hm1_bits k, hm2_bits k]
        simp only [b2n, decide_eq_true_eq]
      rw [← hcard_T]
      refine card_le_card_of_injOn is ?_ (fun a _ b _ h => his_inj h)
      intro j hj; exact mem_inter.mpr ⟨mem_tc.mpr ⟨Bs j, (mem_filter.mp hj).2, hBs_c j⟩, by rw [husedx]; fin_cases j <;> simp⟩
    omega
  have hU_inter (k : Fin 5) : (used c A (ws k) ∩ used c A x).card = pop3 (uOf k) := by
    have h1 : used c A (ws k) ∩ used c A x = (used c A x).filter (fun col => col ∈ used c A (ws k)) := by ext col; simp [and_comm]
    rw [h1, husedx, card_eq_sum_ones, sum_filter, sum_insert (by simp [his_inj.ne]), sum_pair (his_inj.ne (by decide))]
    unfold pop3; rw [a0ny_ite_eq_b2n _ (hu_bit k 0), a0ny_ite_eq_b2n _ (hu_bit k 1), a0ny_ite_eq_b2n _ (hu_bit k 2)]; dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]; omega
  have hpz_F0_colors (k : Fin 5) : pOf k ≤ (pc A (ws k) \ used c A x).card := by
    refine card_le_card_of_injOn Prod.snd ?_ ?_
    · intro p hp; obtain ⟨hpAF, hwp, _⟩ := mem_filter.mp hp; obtain ⟨hpA, hcol⟩ := mem_filter.mp hpAF
      exact mem_sdiff.mpr ⟨mem_pc.mpr ⟨p, hpA, hwp, rfl⟩, hcol⟩
    · intro p hp q hq heq; by_contra hne
      exact disjoint_left.mp ((hA.2 p (mem_filter.mp (mem_filter.mp hp).1).1 q (mem_filter.mp (mem_filter.mp hq).1).1 hne).2 heq)
        (mem_filter.mp hp).2.1 (mem_filter.mp hq).2.1
  have hpc_tc_disj (v : V) : Disjoint (tc c v) (pc A v) := disjoint_left.mpr fun col h1 h2 => by
    obtain ⟨T, hvT, hTc⟩ := mem_tc.mp h1; obtain ⟨p, hpA, hvp, hpc⟩ := mem_pc.mp h2
    exact disjoint_left.mp ((hA.1 p hpA).2 T (hTc.trans hpc.symm)) hvT hvp
  have hused_F0_split (k : Fin 5) :
      pOf k + (tc c (ws k) \ used c A x).card ≤ (used c A (ws k) \ used c A x).card ∧
      (used c A (ws k) \ used c A x).card ≤ 4 := by
    have hdisj : Disjoint (pc A (ws k) \ used c A x) (tc c (ws k) \ used c A x) :=
      (hpc_tc_disj (ws k)).symm.mono sdiff_subset sdiff_subset
    have hsub : (pc A (ws k) \ used c A x) ∪ (tc c (ws k) \ used c A x) ⊆ used c A (ws k) \ used c A x :=
      union_subset (sdiff_subset_sdiff subset_union_right (Subset.refl _)) (sdiff_subset_sdiff subset_union_left (Subset.refl _))
    have hc1 := card_le_card hsub; rw [card_union_of_disjoint hdisj] at hc1
    have hc4 : (used c A (ws k) \ used c A x).card ≤ F0.card := card_le_card (sdiff_subset_sdiff (subset_univ _) (Subset.refl (used c A x))); rw [hF0_card] at hc4
    have hp := hpz_F0_colors k; omega
  have hmf0_le (k : Fin 5) : max (mf0W bm k.1) (pOf k) ≤ (used c A (ws k) \ used c A x).card := by
    refine max_le ?_ (by have := (hused_F0_split k).1; omega)
    unfold mf0W; split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      have hnot : ¬ isRec ⟨k.1, h.1⟩ := decide_eq_false_iff_not.mp ((hbm_bit ⟨k.1, h.1⟩).symm.trans h.2)
      have hsub : F0 ⊆ used c A (ws k) \ used c A x := fun col hcol => mem_sdiff.mpr ⟨by
        by_contra hnw; exact hnot ⟨col, (mem_sdiff.mp hcol).2, hnw⟩, (mem_sdiff.mp hcol).2⟩
      rw [← hF0_card]; exact card_le_card hsub
    · exact Nat.zero_le _
  let fuOf (k : Fin 5) : Nat := diff3 (diff3 (uOf k) (buW m0 m1 m2 k.1)) csz2
  have hfu_pc (k : Fin 5) (j : Fin 3) (hbit : bit (fuOf k) j.1 = true) :
      is j ∈ pc A (ws k) ∧ k.1 ≠ j.1 ∧ ws k ∉ (Bs j).1 ∧ csz c (is j) = 1 := by
    dsimp only [fuOf] at hbit
    rw [bit_diff3_diff3 _ _ _ j.1 j.2, hu_bit k j, hbu_bit k j, hcsz_bit j] at hbit
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, not_or] at hbit
    have hcsz1 : csz c (is j) = 1 := by have := hpos (is j); omega
    have hpc : is j ∈ pc A (ws k) := by
      rcases mem_union.mp hbit.1.1 with ht | hp
      · obtain ⟨T, hwT, hTc⟩ := mem_tc.mp ht
        obtain ⟨Z, hZ⟩ := card_eq_one.mp hcsz1
        have h1T : T ∈ cblk c (is j) := mem_filter.mpr ⟨mem_attach _ _, hTc⟩
        have h2B : Bs j ∈ cblk c (is j) := mem_filter.mpr ⟨mem_attach _ _, hBs_c j⟩
        rw [hZ, mem_singleton] at h1T h2B
        have hTeq : T = Bs j := h1T.trans h2B.symm
        exact (hbit.1.2.2 (hTeq ▸ hwT)).elim
      · exact hp
    exact ⟨hpc, hbit.1.2.1, hbit.1.2.2, hcsz1⟩
  have hac_lower (k : Fin 5) : baW k.1 + pOf k + pop3 (fuOf k) ≤ ac A (ws k) := by
    have hpc_card : (pc A (ws k)).card = ac A (ws k) := by
      unfold pc; exact card_image_of_injOn fun a ha b hb he => by
        by_contra hn; exact disjoint_left.mp ((hA.2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hn).2 he)
          (mem_filter.mp ha).2 (mem_filter.mp hb).2
    have hsp := card_sdiff_add_card_inter (pc A (ws k)) (used c A x)
    have hU : baW k.1 + pop3 (fuOf k) ≤ (pc A (ws k) ∩ used c A x).card := by
      have h1 : pc A (ws k) ∩ used c A x = (used c A x).filter (fun col => col ∈ pc A (ws k)) := by ext col; simp [and_comm]
      rw [h1, husedx, card_eq_sum_ones, sum_filter, sum_insert (by simp [his_inj.ne]), sum_pair (his_inj.ne (by decide))]
      unfold pop3
      have hterm (j : Fin 3) : (if k.1 = j.1 then 1 else 0) + b2n (bit (fuOf k) j.1) ≤ (if is j ∈ pc A (ws k) then 1 else 0) := by
        by_cases hkj : k.1 = j.1
        · have hmem : is j ∈ pc A (ws k) := (show ws ⟨j.1, by omega⟩ = ws k from congrArg ws (Fin.ext hkj.symm)) ▸ mem_pc.mpr ⟨_, hA_xw j, by simp, rfl⟩
          have hbf : bit (fuOf k) j.1 = false := by by_contra ht; exact (hfu_pc k j (Bool.eq_true_of_not_eq_false ht)).2.1 hkj
          simp [hkj, hmem, hbf, b2n]
        · simp only [hkj, ↓reduceIte, zero_add]
          cases hb : bit (fuOf k) j.1
          · simp [b2n]
          · have hmem := (hfu_pc k j hb).1; simp [b2n, hmem]
      have t0 := hterm 0; have t1 := hterm 1; have t2 := hterm 2
      dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at t0 t1 t2
      have hba_eq : baW k.1 = (if k.1 = 0 then 1 else 0) + (if k.1 = 1 then 1 else 0) + (if k.1 = 2 then 1 else 0) := by fin_cases k <;> decide
      omega
    have hp := hpz_F0_colors k; omega
  have hw_all (k : Fin 5) :
      let td := tdW m0 m1 m2 k.1; let tdL := tdLW k.1; let qd := qdW m0 m1 m2 k.1
      let bu := buW m0 m1 m2 k.1; let ba := baW k.1; let mf0 := mf0W bm k.1
      let r := rOf k; let rr := rrOf k; let p := pOf k; let u := uOf k
      let mf := max mf0 p; let cap := capW td tdL qd
      let maE := cap - rr
      let naE := max (ba + p + pop3 (fuOf k)) (2 * (pop3 u + mf) + rr + 2 * tdL + qd - 11)
      let uhE := min 7 (min (4 + pop3 u) ((11 - rr - 2 * tdL - qd + maE) / 2))
      p ≤ maxPzNy td tdL qd (degW ew k.1) ba ∧
      ((if 0 < p then 5 else degW ew k.1) ≤ r ∧ r ≤ (if 0 < p then 6 else degW ew k.1)) ∧
      validNyW td tdL qd bu (degW ew k.1) ba mf0 p r = true ∧
      (r ≤ rr ∧ rr ≤ (if 0 < p || !canY5U bm u then r else min (r + nY5) (degW ew k.1 + maxExUW td tdL qd (degW ew k.1) ba mf0 p u))) ∧
      (rr + ba + p ≤ cap ∧ (rr - degW ew k.1) + p ≤ 6 ∧ naE ≤ ac A (ws k) ∧ ac A (ws k) ≤ maE ∧
       pop3 u + mf ≤ (used c A (ws k)).card ∧ (used c A (ws k)).card ≤ uhE ∧ uhE ≤ uhOf0 td tdL qd r ∧
       rr + 2 * tdL + qd + pop3 u + td + p + 2 * (tc c (ws k) \ used c A x).card ≤ 11) := by
    intro td tdL qd bu ba mf0 r rr p u mf cap maE naE uhE
    have hdbx := a0_d_bound_ex hM hTxL hTxL_notM (ws k)
    have hws_ne_x : ∀ j : Fin 5, ws j ≠ x := fun j h => (mem_sdiff.mp (hws_W j)).2 (h.symm ▸ mem_insert_self x Y)
    have htxl_eq : (if ws k ∈ TxL then 1 else 0) = tdL := by
      rw [hTxL_ws]; fin_cases k <;> simp [tdL, tdLW, hws_inj.ne, hws_ne_x]
    rw [htxl_eq] at hdbx
    have hsp := residual_split hA (ws k); have huc := used_card hc hA (ws k); have hpd9 := pd_le_nine hM (ws k)
    have hru10 := rdeg_add_used_le_ten hM hc hA (ws k); have hr6k := hr6 A hA hmin (ws k)
    have hqd := hqd_le k; have htd := htd_le k; have hrrle := hrr_le_rdeg k
    have hdeg_le : degW ew k.1 ≤ r := by
      dsimp only [r, rOf]; by_cases hp : 0 < pOf k
      · rw [if_pos hp]; have := hnb_split k; omega
      · rw [if_neg hp]
    have hnwp := hnbY_add_pz k; have hnwrr := hnw_rr_le k; have hU := hU_inter k
    have hF0s := hused_F0_split k; have hmf := hmf0_le k; have hba_ac := hac_lower k
    have husp := card_sdiff_add_card_inter (used c A (ws k)) (used c A x)
    have hu7 : (used c A (ws k)).card ≤ 7 := (card_le_card (subset_univ _)).trans (by simp)
    have hpop_bu : pop3 bu ≤ pop3 u := sub3_pop3_le (buW_le m0 m1 m2 k.1) (hu_le k) (hsub_bu k)
    have hnb_sp := hnb_split k
    have hpz_r := hpz_rdeg k
    have hcan5 := hcanY5_of_nb k
    have hrr_eq_p : 0 < p → r = rdeg M A (ws k) ∧ rr = rdeg M A (ws k) := fun hp => by
      dsimp only [r, rr, rOf, rrOf]; rw [if_pos hp, if_pos hp]; exact ⟨rfl, rfl⟩
    have hrr_eq_0 : ¬ 0 < p → r = degW ew k.1 ∧ rr = degW ew k.1 + (nb E (ws k) ∩ Y5).card := fun hp => by
      dsimp only [r, rr, rOf, rrOf]; rw [if_neg hp, if_neg hp]; exact ⟨rfl, rfl⟩
    have hc5_le : (nb E (ws k) ∩ Y5).card ≤ nY5 := card_le_card inter_subset_right
    have hqd_e : qdW m0 m1 m2 k.1 = qd := rfl
    have htd_e : tdW m0 m1 m2 k.1 = td := rfl
    have hbu_e : buW m0 m1 m2 k.1 = bu := rfl
    have hba_e : baW k.1 = ba := rfl
    have hmf0_e : mf0W bm k.1 = mf0 := rfl
    have hr_e : rOf k = r := rfl
    have hrr_e : rrOf k = rr := rfl
    have hp_e : pOf k = p := rfl
    have hu_e : uOf k = u := rfl
    rw [hqd_e] at hqd; rw [htd_e] at htd; rw [hr_e, hrr_e] at hrrle; rw [hp_e] at hnwp hF0s hmf hba_ac hpz_r
    rw [hrr_e] at hnwrr; rw [hu_e] at hU; rw [hmf0_e] at hmf; rw [hba_e] at hba_ac
    have hcap_def : cap = min 9 (11 - 2 * (td + tdL) - qd) := rfl
    have hmaE_def : maE = cap - rr := rfl
    have hnaE_def : naE = max (ba + p + pop3 (fuOf k)) (2 * (pop3 u + mf) + rr + 2 * tdL + qd - 11) := rfl
    have huhE_def : uhE = min 7 (min (4 + pop3 u) ((11 - rr - 2 * tdL - qd + maE) / 2)) := rfl
    have hmf_def : mf = max mf0 p := rfl
    clear * - hdbx hsp huc hpd9 hru10 hr6k hqd htd hrrle hdeg_le hnwp hnwrr hU hF0s hmf hba_ac husp hu7 hpop_bu hnb_sp hpz_r hcan5 hrr_eq_p hrr_eq_0 hc5_le hcap_def hmaE_def hnaE_def huhE_def hmf_def
    have hcap_le : rdeg M A (ws k) + ac A (ws k) ≤ cap := by clear * - hdbx hsp hpd9 hqd htd hcap_def; omega
    have hac_le_maE : ac A (ws k) ≤ maE := by clear * - hcap_le hrrle hmaE_def; omega
    have hnaE_le : naE ≤ ac A (ws k) := by clear * - hba_ac hsp huc hU hmf husp hrrle hdbx hqd htd hnaE_def hmf_def; omega
    have hu_le_uhE : (used c A (ws k)).card ≤ uhE := by clear * - hu7 hU hF0s husp huc hsp hdbx hqd htd hrrle hcap_le hmaE_def huhE_def; omega
    have huhE_le : uhE ≤ uhOf0 td tdL qd r := by unfold uhOf0 maxAcW capW; clear * - hrrle hcap_def hmaE_def huhE_def; omega
    have hrr11 : rr + 2 * tdL + qd + pop3 u + td + p + 2 * (tc c (ws k) \ used c A x).card ≤ 11 := by
      clear * - hdbx hsp huc hU hF0s husp hqd htd hrrle; omega
    have hp_max : p ≤ maxPzNy td tdL qd (degW ew k.1) ba := by
      unfold maxPzNy
      by_cases hp0 : p = 0; · rw [hp0]; exact Nat.zero_le _
      · have hr56 := hpz_r (by clear * - hp0; omega)
        have hpos : 0 < p := by clear * - hp0; omega
        have hr_eq := (hrr_eq_p hpos).1
        rw [if_pos (by clear * - hcap_le hba_ac hr56 hnb_sp hcap_def; omega)]
        clear * - hcap_le hba_ac hr56 hnb_sp hnwp hcap_def; omega
    have hr_rng : (if 0 < p then 5 else degW ew k.1) ≤ r ∧ r ≤ (if 0 < p then 6 else degW ew k.1) := by
      by_cases hp : 0 < p
      · rw [if_pos hp, if_pos hp, (hrr_eq_p hp).1]; exact hpz_r hp
      · rw [if_neg hp, if_neg hp, (hrr_eq_0 hp).1]; exact ⟨le_rfl, le_rfl⟩
    have hval : validNyW td tdL qd bu (degW ew k.1) ba mf0 p r = true := by
      unfold validNyW; simp only [Bool.and_eq_true, decide_eq_true_eq]
      have h_used_lb : pop3 bu + max mf0 p ≤ (used c A (ws k)).card := by clear * - hpop_bu hU hmf husp; omega
      have huh_r : uhE ≤ min 7 ((11 - r - 2 * tdL - qd + (capW td tdL qd - r)) / 2) := by
        unfold capW; clear * - hrrle hcap_def hmaE_def huhE_def; omega
      refine ⟨⟨⟨⟨⟨hdeg_le, by unfold capW; clear * - hrrle hcap_le hba_ac hcap_def; omega⟩, by clear * - hrrle hnwrr hnwp; omega⟩, by unfold capW; clear * - hrrle hcap_le hba_ac hcap_def hsp huc hU hmf husp hdbx hqd htd hpop_bu hnaE_le hac_le_maE hmaE_def hmf_def; omega⟩, ?_⟩, ?_⟩
      · clear * - h_used_lb hu_le_uhE huh_r; omega
      · clear * - hrr11 hpop_bu hrrle; omega
    have hrr_hi : rr ≤ (if 0 < p || !canY5U bm u then r else min (r + nY5) (degW ew k.1 + maxExUW td tdL qd (degW ew k.1) ba mf0 p u)) := by
      by_cases hp : 0 < p
      · rw [if_pos (by simp [hp]), (hrr_eq_p hp).1, (hrr_eq_p hp).2]
      · have hp0 : p = 0 := by clear * - hp; omega
        by_cases hcy : canY5U bm u = true
        · rw [if_neg (by simp [hp, hcy])]
          have h1 : rr ≤ r + nY5 := by rw [(hrr_eq_0 hp).1, (hrr_eq_0 hp).2]; clear * - hc5_le; omega
          have h2 : rr ≤ degW ew k.1 + maxExUW td tdL qd (degW ew k.1) ba mf0 p u := by
            unfold maxExUW; rw [if_neg hp]
            have hmf_eq : mf0 = mf := by clear * - hmf_def hp0; omega
            have h2r : 2 * rdeg M A (ws k) + 2 * (pop3 u + mf0) + 2 * tdL + qd ≤ 11 + cap := by
              clear * - hcap_le hsp huc hU hmf husp hdbx hqd htd hmf_def hmf_eq; omega
            dsimp only []; unfold capW; clear * - h2r hrrle hcap_le hba_ac hnwrr hnwp hrr11 hru10 hr6k hU hmf husp hmf_def hmf_eq hp0 hcap_def; omega
          exact le_min h1 h2
        · rw [if_pos (by simp [hcy])]
          have h0 : (nb E (ws k) ∩ Y5).card = 0 := by
            by_contra hpos5; exact hcy (hcan5 (card_pos.mp (by clear * - hpos5; omega)))
          rw [(hrr_eq_0 hp).1, (hrr_eq_0 hp).2, h0, add_zero]
    exact ⟨hp_max, hr_rng, hval, ⟨hrrle.1, hrr_hi⟩, by clear * - hrrle hcap_le hba_ac; omega, by clear * - hnwrr hnwp; omega, hnaE_le, hac_le_maE, by clear * - hU hmf husp hmf_def; omega, hu_le_uhE, huhE_le, hrr11⟩
  have hswap_F0_edge (a b : Fin 5) (hab : a ≠ b) (hE : ({ws a, ws b} : B) ∈ E) (hrr5 : rrOf a = 5) :
      pOf a ≤ ((used c A (ws a) ∩ used c A (ws b)) \ used c A x).card := by
    by_cases hp0 : pOf a = 0
    · rw [hp0]; exact Nat.zero_le _
    · have hra5 : rdeg M A (ws a) = 5 := by dsimp only [rrOf] at hrr5; rw [if_pos (by omega)] at hrr5; exact hrr5
      refine card_le_card_of_injOn Prod.snd ?_ ?_
      · intro p hp; obtain ⟨hpAF, hwp, ⟨y, hy⟩⟩ := mem_filter.mp hp; obtain ⟨hpA, hpcol⟩ := mem_filter.mp hpAF
        have hwy : ws a ≠ y := fun h => (mem_sdiff.mp (hws_W a)).2 (mem_insert_of_mem (h ▸ (mem_inter.mp hy).2))
        have hpeq : p.1 = {y, ws a} := by obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 p hpA).1) (mem_inter.mp hy).1; rw [hz, (show ws a = y ∨ ws a = z by simpa [hz] using hwp).resolve_left hwy]
        have hp1 : (({y, ws a} : B), p.2) ∈ A := (Prod.ext hpeq rfl : p = ({y, ws a}, p.2)) ▸ hpA
        have hbx : ws b ≠ x := fun h => (mem_sdiff.mp (hws_W b)).2 (h ▸ mem_insert_self _ _)
        exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨p, hpA, hwp, rfl⟩),
          a0_swap_color_in_adj hA hmin hrx hra5 (mem_nb.mp (mem_inter.mp hy).2) hp1 hpcol hE hbx⟩, hpcol⟩
      · intro p hp q hq heq; by_contra hne
        exact disjoint_left.mp ((hA.2 p (mem_filter.mp (mem_filter.mp hp).1).1 q (mem_filter.mp (mem_filter.mp hq).1).1 hne).2 heq)
          (mem_filter.mp hp).2.1 (mem_filter.mp hq).2.1
  have hedge_W (a b : Fin 5) (hab : a ≠ b) (hbit : bit ew (pairIdx a.1 b.1) = true) :
      or3 (uOf a) (uOf b) = 7 ∧
      7 + pop3 (and3 (uOf a) (uOf b)) + ovOf (pOf a) (rrOf a) (pOf b) (rrOf b) ≤ (used c A (ws a)).card + (used c A (ws b)).card ∧
      ovOf (pOf a) (rOf a) (pOf b) (rOf b) = ovOf (pOf a) (rrOf a) (pOf b) (rrOf b) := by
    rw [hew_pair a b hab, decide_eq_true_eq] at hbit
    have hun := no_add hA hmin hbit
    have hor : or3 (uOf a) (uOf b) = 7 := by
      refine or3_eq_seven ?_ ?_ ?_
      · have h0a := hu_bit a 0; have h0b := hu_bit b 0; dsimp only [Fin.val_zero] at h0a h0b; rw [h0a, h0b, decide_eq_true_eq, decide_eq_true_eq]; exact mem_union.mp (hun ▸ mem_univ (is 0))
      · have h1a := hu_bit a 1; have h1b := hu_bit b 1; dsimp only [Fin.val_one] at h1a h1b; rw [h1a, h1b, decide_eq_true_eq, decide_eq_true_eq]; exact mem_union.mp (hun ▸ mem_univ (is 1))
      · have h2a := hu_bit a 2; have h2b := hu_bit b 2; dsimp only [Fin.val_two] at h2a h2b; rw [h2a, h2b, decide_eq_true_eq, decide_eq_true_eq]; exact mem_union.mp (hun ▸ mem_univ (is 2))
    have hcu := card_union_add_card_inter (used c A (ws a)) (used c A (ws b))
    rw [hun, card_univ, Fintype.card_fin] at hcu
    have hsp := card_sdiff_add_card_inter (used c A (ws a) ∩ used c A (ws b)) (used c A x)
    have hU : ((used c A (ws a) ∩ used c A (ws b)) ∩ used c A x).card = pop3 (and3 (uOf a) (uOf b)) := by
      have h1 : (used c A (ws a) ∩ used c A (ws b)) ∩ used c A x = (used c A x).filter (fun col => col ∈ used c A (ws a) ∧ col ∈ used c A (ws b)) := by
        ext col; simp only [mem_inter, mem_filter]; exact ⟨fun ⟨⟨ha, hb⟩, hu⟩ => ⟨hu, ha, hb⟩, fun ⟨hu, ha, hb⟩ => ⟨⟨ha, hb⟩, hu⟩⟩
      rw [h1, husedx, card_eq_sum_ones, sum_filter, sum_insert (by simp [his_inj.ne]), sum_pair (his_inj.ne (by decide)),
          pop3_and3,
          a0ny_ite_and2_eq_b2n _ _ (hu_bit a 0) (hu_bit b 0),
          a0ny_ite_and2_eq_b2n _ _ (hu_bit a 1) (hu_bit b 1),
          a0ny_ite_and2_eq_b2n _ _ (hu_bit a 2) (hu_bit b 2)]
      dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]; omega
    have hov : ovOf (pOf a) (rrOf a) (pOf b) (rrOf b) ≤ ((used c A (ws a) ∩ used c A (ws b)) \ used c A x).card := by
      unfold ovOf; refine max_le ?_ ?_
      · split_ifs with h
        · exact hswap_F0_edge a b hab hbit (beq_iff_eq.mp h)
        · exact Nat.zero_le _
      · split_ifs with h
        · have hs := hswap_F0_edge b a hab.symm (Finset.pair_comm (ws a) (ws b) ▸ hbit) (beq_iff_eq.mp h); rw [inter_comm] at hs; exact hs
        · exact Nat.zero_le _
    have hoveq : ovOf (pOf a) (rOf a) (pOf b) (rOf b) = ovOf (pOf a) (rrOf a) (pOf b) (rrOf b) := by
      have ht (k : Fin 5) : (if rOf k == 5 then pOf k else 0) = (if rrOf k == 5 then pOf k else 0) := by
        by_cases hp : 0 < pOf k
        · have : rOf k = rrOf k := by dsimp only [rOf, rrOf]; rw [if_pos hp, if_pos hp]
          rw [this]
        · have hp0 : pOf k = 0 := by omega
          simp [hp0]
      unfold ovOf; rw [ht a, ht b]
    exact ⟨hor, by omega, hoveq⟩
  have hsum_W (f : V → Nat) : ∑ w ∈ W, f w = f (ws 0) + f (ws 1) + f (ws 2) + f (ws 3) + f (ws 4) := by
    rw [hWeq, sum_insert (by simp [hws_inj.ne]), sum_insert (by simp [hws_inj.ne]),
        sum_insert (by simp [hws_inj.ne]), sum_pair (hws_inj.ne (by decide))]; omega
  let ry5E :=
    (if canY5U bm u0 then min nY5 (rr0 - degW ew 0) else 0) +
    (if canY5U bm u1 then min nY5 (rr1 - degW ew 1) else 0) +
    (if canY5U bm u2 then min nY5 (rr2 - degW ew 2) else 0) +
    (if canY5U bm u3 then min nY5 (rr3 - degW ew 3) else 0) +
    (if canY5U bm u4 then min nY5 (rr4 - degW ew 4) else 0)
  let ndE := 4 * nY5 - ry5E
  let mzE := (ndE + 2) / 3
  let EY5R : S := E.filter fun e => (e ∩ Y5).Nonempty ∧ (e ∩ Yrest).Nonempty
  have hEY5R_card : EY5R.card = ∑ z ∈ Yrest, (nb E z ∩ Y5).card := by
    have h1 : ∀ z ∈ Yrest, (nb E z ∩ Y5).card = (EY5R.filter fun e => z ∈ e).card := fun z hz => by
      refine card_bij (fun y _ => ({z, y} : B)) ?_ ?_ ?_
      · intro y hy; exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_nb.mp (mem_inter.mp hy).1,
          ⟨y, mem_inter.mpr ⟨by simp, (mem_inter.mp hy).2⟩⟩, ⟨z, mem_inter.mpr ⟨by simp, hz⟩⟩⟩, by simp⟩
      · intro a ha b _ heq
        have haz : a ≠ z := (mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp ha).1)).1).symm
        have hmem : a ∈ ({z, b} : B) := heq ▸ (by simp); exact (show a = z ∨ a = b by simpa using hmem).resolve_left haz
      · intro e he; obtain ⟨he5, hze⟩ := mem_filter.mp he; obtain ⟨heE, ⟨y, hy⟩, _⟩ := mem_filter.mp he5
        have hyz : y ≠ z := fun h => (mem_sdiff.mp hz).2 (h ▸ (mem_inter.mp hy).2)
        obtain ⟨u, _, heq⟩ := ends (hE2 e heE) hze
        have huy : u = y := (show y = z ∨ y = u by simpa [heq] using (mem_inter.mp hy).1).resolve_left hyz |>.symm
        have heq' : e = {z, y} := by rw [heq, huy]
        exact ⟨y, mem_inter.mpr ⟨mem_nb.mpr (heq' ▸ heE), (mem_inter.mp hy).2⟩, heq'.symm⟩
    have hsi := sum_inter_incidence EY5R id Yrest; dsimp only [id] at hsi; rw [sum_congr rfl h1, ← hsi]
    symm
    calc ∑ e ∈ EY5R, (e ∩ Yrest).card = ∑ _e ∈ EY5R, 1 := sum_congr rfl fun e he => by
            obtain ⟨heE, ⟨y, hy⟩, ⟨z, hz⟩⟩ := mem_filter.mp he
            have hyz : y ≠ z := fun h => (mem_sdiff.mp (mem_inter.mp hz).2).2 (h ▸ (mem_inter.mp hy).2)
            obtain ⟨u, _, heq⟩ := ends (hE2 e heE) (mem_inter.mp hz).1
            have huy : u = y := (show y = z ∨ y = u by simpa [heq] using (mem_inter.mp hy).1).resolve_left hyz |>.symm
            have hyn : y ∉ Yrest := fun h => (mem_sdiff.mp h).2 (mem_inter.mp hy).2
            have : e ∩ Yrest = {z} := by rw [heq, huy]; ext v; simp [(mem_inter.mp hz).2, hyn]
            rw [this, card_singleton]
      _ = EY5R.card := by simp
  have hndE_le : ndE ≤ EY5R.card ∧ EY5R.card ≤ nY5 * (6 - nY5) := by
    have hy4 : ∀ y ∈ Y5, 4 ≤ (nb E y ∩ Yrest).card + (nb E y ∩ W).card := fun y hy => by
      have hry := (a0_y5_props hM hc hA hmin hrx hacx htdx hy).1
      have hsub : nb E y ⊆ insert x ((nb E y ∩ Yrest) ∪ (nb E y ∩ W)) := fun v hv => by
        by_cases hvx : v = x; · exact hvx ▸ mem_insert_self _ _
        · apply mem_insert_of_mem; by_cases hvY : v ∈ Y
          · exact mem_union_left _ (mem_inter.mpr ⟨hv, mem_sdiff.mpr ⟨hvY, fun hv5 => a0_y5_indep hM hc hA hmin hrx hacx htdx hy hv5 (mem_nb.mp hv)⟩⟩)
          · exact mem_union_right _ (mem_inter.mpr ⟨hv, mem_sdiff.mpr ⟨mem_univ v, by simp [hvx, hvY]⟩⟩)
      have hc' := (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) 1))
      rw [nb_card hE2 y] at hc'; change rdeg M A y ≤ _ at hc'; clear * - hry hc'; omega
    have hsum := sum_le_sum hy4
    rw [sum_const, smul_eq_mul, mul_comm, sum_add_distrib] at hsum
    have hcomm (S0 : B) : ∑ y ∈ Y5, (nb E y ∩ S0).card = ∑ v ∈ S0, (nb E v ∩ Y5).card := a0ny_sum_nb_comm E Y5 S0
    rw [hcomm Yrest, hcomm W, ← hEY5R_card, hsum_W] at hsum
    have hw_y5 (k : Fin 5) : (nb E (ws k) ∩ Y5).card ≤ (if canY5U bm (uOf k) then min nY5 (rrOf k - degW ew k.1) else 0) := by
      by_cases hpos5 : 0 < (nb E (ws k) ∩ Y5).card
      · rw [if_pos (hcanY5_of_nb k (card_pos.mp hpos5))]
        exact le_min (card_le_card inter_subset_right) (hnw_rr_ge_y5 k)
      · rw [Nat.eq_zero_of_not_pos hpos5]; exact Nat.zero_le _
    have h0 := hw_y5 0; have h1 := hw_y5 1; have h2 := hw_y5 2; have h3 := hw_y5 3; have h4 := hw_y5 4
    have hhi : EY5R.card ≤ nY5 * (6 - nY5) := by
      rw [hEY5R_card]
      calc ∑ z ∈ Yrest, (nb E z ∩ Y5).card ≤ ∑ _z ∈ Yrest, nY5 := sum_le_sum fun z _ => card_le_card inter_subset_right
        _ = Yrest.card * nY5 := by simp
        _ = nY5 * (6 - nY5) := by rw [hYrest_card, mul_comm]
    have h0' : (nb E (ws 0) ∩ Y5).card ≤ (if canY5U bm u0 then min nY5 (rr0 - degW ew 0) else 0) := h0
    have h1' : (nb E (ws 1) ∩ Y5).card ≤ (if canY5U bm u1 then min nY5 (rr1 - degW ew 1) else 0) := h1
    have h2' : (nb E (ws 2) ∩ Y5).card ≤ (if canY5U bm u2 then min nY5 (rr2 - degW ew 2) else 0) := h2
    have h3' : (nb E (ws 3) ∩ Y5).card ≤ (if canY5U bm u3 then min nY5 (rr3 - degW ew 3) else 0) := h3
    have h4' : (nb E (ws 4) ∩ Y5).card ≤ (if canY5U bm u4 then min nY5 (rr4 - degW ew 4) else 0) := h4
    have hry_eq : ry5E = (if canY5U bm u0 then min nY5 (rr0 - degW ew 0) else 0) + (if canY5U bm u1 then min nY5 (rr1 - degW ew 1) else 0) + (if canY5U bm u2 then min nY5 (rr2 - degW ew 2) else 0) + (if canY5U bm u3 then min nY5 (rr3 - degW ew 3) else 0) + (if canY5U bm u4 then min nY5 (rr4 - degW ew 4) else 0) := rfl
    have hnd_eq : ndE = 4 * nY5 - ry5E := rfl
    exact ⟨by clear * - hsum h0' h1' h2' h3' h4' hry_eq hnd_eq; omega, hhi⟩
  let EY : S := E.filter fun e => e ⊆ Y
  have hEY5R_sub_EY : EY5R ⊆ EY := fun e he => by
    obtain ⟨heE, ⟨y, hy⟩, ⟨z, hz⟩⟩ := mem_filter.mp he
    have hyz : y ≠ z := fun h => (mem_sdiff.mp (mem_inter.mp hz).2).2 (h ▸ (mem_inter.mp hy).2)
    obtain ⟨u, _, heq⟩ := ends (hE2 e heE) (mem_inter.mp hz).1
    have huy : u = y := (show y = z ∨ y = u by simpa [heq] using (mem_inter.mp hy).1).resolve_left hyz |>.symm
    exact mem_filter.mpr ⟨heE, fun v hv => by rcases (show v = z ∨ v = y by simpa [heq, huy] using hv) with rfl | rfl; exact (mem_sdiff.mp (mem_inter.mp hz).2).1; exact hY5_sub (mem_inter.mp hy).2⟩
  have hsum_rdegY : 6 + ((nb E (ws 0) ∩ Y).card + (nb E (ws 1) ∩ Y).card + (nb E (ws 2) ∩ Y).card + (nb E (ws 3) ∩ Y).card + (nb E (ws 4) ∩ Y).card) + 2 * EY5R.card ≤ ∑ y ∈ Y, rdeg M A y := by
    have h1 : ∀ y ∈ Y, rdeg M A y = 1 + (nb E y ∩ W).card + (nb E y ∩ Y).card := fun y hy => by
      have hd1 : Disjoint ({x} : B) (nb E y ∩ W) := by simp only [disjoint_singleton_left, mem_inter]; intro h; exact (mem_sdiff.mp h.2).2 (mem_insert_self x Y)
      have hd2 : Disjoint (insert x (nb E y ∩ W)) (nb E y ∩ Y) := disjoint_left.mpr fun u h1 h2 => by
        rcases mem_insert.mp h1 with rfl | h1'; · exact hxY (mem_inter.mp h2).2
        · exact (mem_sdiff.mp (mem_inter.mp h1').2).2 (mem_insert_of_mem (mem_inter.mp h2).2)
      have hun : insert x (nb E y ∩ W) ∪ (nb E y ∩ Y) = nb E y := by
        ext u; simp only [mem_union, mem_insert, mem_inter]; constructor
        · rintro ((rfl | ⟨h, _⟩) | ⟨h, _⟩)
          · exact mem_nb.mpr (by rw [Finset.pair_comm]; exact mem_nb.mp hy)
          · exact h
          · exact h
        · intro hu; by_cases hux : u = x; · exact Or.inl (Or.inl hux)
          · by_cases huY : u ∈ Y; · exact Or.inr ⟨hu, huY⟩
            · exact Or.inl (Or.inr ⟨hu, mem_sdiff.mpr ⟨mem_univ u, by simp [hux, huY]⟩⟩)
      have hc' := card_union_of_disjoint hd2; rw [hun, nb_card hE2 y, card_insert_of_notMem (by simpa using hd1)] at hc'; change rdeg M A y = _ at hc'; clear * - hc'; omega
    rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one, hYcard]
    have hcommW : ∑ y ∈ Y, (nb E y ∩ W).card = (nb E (ws 0) ∩ Y).card + (nb E (ws 1) ∩ Y).card + (nb E (ws 2) ∩ Y).card + (nb E (ws 3) ∩ Y).card + (nb E (ws 4) ∩ Y).card :=
      (a0ny_sum_nb_comm E Y W).trans (hsum_W _)
    have hcommY : ∑ y ∈ Y, (nb E y ∩ Y).card = 2 * EY.card := by
      calc ∑ y ∈ Y, (nb E y ∩ Y).card = ∑ y ∈ Y, (EY.filter fun e => y ∈ e).card := sum_congr rfl fun y hy => by
            refine card_bij (fun z _ => ({y, z} : B)) ?_ ?_ ?_
            · intro z hz; exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_nb.mp (mem_inter.mp hz).1, fun u hu => by rcases (show u = y ∨ u = z by simpa using hu) with rfl | rfl; exact hy; exact (mem_inter.mp hz).2⟩, by simp⟩
            · intro a ha b _ heq; have hay : a ≠ y := (mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp ha).1)).1).symm
              have hmem : a ∈ ({y, b} : B) := heq ▸ (by simp); exact (show a = y ∨ a = b by simpa using hmem).resolve_left hay
            · intro e he; obtain ⟨heEY, hye⟩ := mem_filter.mp he; obtain ⟨z, _, heq⟩ := ends (hE2 e (mem_filter.mp heEY).1) hye
              exact ⟨z, mem_inter.mpr ⟨mem_nb.mpr (heq ▸ (mem_filter.mp heEY).1), (mem_filter.mp heEY).2 (by simp [heq])⟩, heq.symm⟩
        _ = ∑ e ∈ EY, (e ∩ Y).card := (sum_inter_incidence EY id Y).symm
        _ = ∑ _e ∈ EY, 2 := sum_congr rfl fun e he => by rw [inter_eq_left.mpr (mem_filter.mp he).2, hE2 e (mem_filter.mp he).1]
        _ = 2 * EY.card := by simp [mul_comm]
    have hEY_ge : EY5R.card ≤ EY.card := card_le_card hEY5R_sub_EY
    rw [hcommW, hcommY]; omega
  let AF_WY : Assign := AF.filter fun p => (p.1 ∩ W).Nonempty ∧ (p.1 ∩ Y).Nonempty
  let P := p0 + p1 + p2 + p3 + p4
  have hAF_WY_card : AF_WY.card = P := by
    have hdisj_k : ∀ a b : Fin 5, a ≠ b → Disjoint (pzS (ws a)) (pzS (ws b)) := fun a b hab => disjoint_left.mpr fun p h1 h2 => by
      obtain ⟨hpAF, haw, ⟨y, hy⟩⟩ := mem_filter.mp h1; have hbw := (mem_filter.mp h2).2.1
      have hpA := (mem_filter.mp hpAF).1
      have hwy : ws a ≠ y := fun h => (mem_sdiff.mp (hws_W a)).2 (mem_insert_of_mem (h ▸ (mem_inter.mp hy).2))
      have hpeq : p.1 = {ws a, y} := by obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 p hpA).1) haw; rw [hz, (show y = ws a ∨ y = z by simpa [hz] using (mem_inter.mp hy).1).resolve_left hwy.symm]
      rcases (show ws b = ws a ∨ ws b = y by simpa [hpeq] using hbw) with h | h
      · exact hab (hws_inj h).symm
      · exact (mem_sdiff.mp (hws_W b)).2 (mem_insert_of_mem (h ▸ (mem_inter.mp hy).2))
    have hun : AF_WY = pzS (ws 0) ∪ (pzS (ws 1) ∪ (pzS (ws 2) ∪ (pzS (ws 3) ∪ pzS (ws 4)))) := by
      ext p; simp only [AF_WY, pzS, mem_union, mem_filter]
      constructor
      · rintro ⟨hpAF, ⟨w, hw⟩, hy⟩
        have hwW := (mem_inter.mp hw).2; rw [hWeq] at hwW
        rcases (show w = ws 0 ∨ w = ws 1 ∨ w = ws 2 ∨ w = ws 3 ∨ w = ws 4 by simpa using hwW) with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl ⟨hpAF, (mem_inter.mp hw).1, hy⟩
        · exact Or.inr (Or.inl ⟨hpAF, (mem_inter.mp hw).1, hy⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hpAF, (mem_inter.mp hw).1, hy⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hpAF, (mem_inter.mp hw).1, hy⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hpAF, (mem_inter.mp hw).1, hy⟩)))
      · rintro (⟨hp, h, hy⟩ | ⟨hp, h, hy⟩ | ⟨hp, h, hy⟩ | ⟨hp, h, hy⟩ | ⟨hp, h, hy⟩)
        · exact ⟨hp, ⟨ws 0, mem_inter.mpr ⟨h, hws_W 0⟩⟩, hy⟩
        · exact ⟨hp, ⟨ws 1, mem_inter.mpr ⟨h, hws_W 1⟩⟩, hy⟩
        · exact ⟨hp, ⟨ws 2, mem_inter.mpr ⟨h, hws_W 2⟩⟩, hy⟩
        · exact ⟨hp, ⟨ws 3, mem_inter.mpr ⟨h, hws_W 3⟩⟩, hy⟩
        · exact ⟨hp, ⟨ws 4, mem_inter.mpr ⟨h, hws_W 4⟩⟩, hy⟩
    rw [hun, card_union_of_disjoint (disjoint_union_right.mpr ⟨hdisj_k 0 1 (by decide), disjoint_union_right.mpr ⟨hdisj_k 0 2 (by decide), disjoint_union_right.mpr ⟨hdisj_k 0 3 (by decide), hdisj_k 0 4 (by decide)⟩⟩⟩),
        card_union_of_disjoint (disjoint_union_right.mpr ⟨hdisj_k 1 2 (by decide), disjoint_union_right.mpr ⟨hdisj_k 1 3 (by decide), hdisj_k 1 4 (by decide)⟩⟩),
        card_union_of_disjoint (disjoint_union_right.mpr ⟨hdisj_k 2 3 (by decide), hdisj_k 2 4 (by decide)⟩),
        card_union_of_disjoint (hdisj_k 3 4 (by decide))]
    have hP_eq : P = pOf 0 + pOf 1 + pOf 2 + pOf 3 + pOf 4 := rfl
    rw [hP_eq]; dsimp only [pOf]; clear * -; omega
  let AU0 := A.filter fun p => p.2 ∈ used c A x
  let AU0_WY := AU0.filter fun p => (p.1 ∩ W).Nonempty ∧ (p.1 ∩ Y).Nonempty
  let AU0_YY := AU0.filter fun p => p.1 ⊆ Y
  have hsum_acY_exact : ∑ y ∈ Y, ac A y = P + 2 * eAY + AU0_WY.card + 2 * AU0_YY.card := by
    let AYall := A.filter fun p => (p.1 ∩ Y).Nonempty
    have h1 : ∑ y ∈ Y, ac A y = ∑ p ∈ AYall, (p.1 ∩ Y).card := by
      calc ∑ y ∈ Y, ac A y = ∑ y ∈ Y, (AYall.filter fun p => y ∈ p.1).card := sum_congr rfl fun y hy => by
            unfold ac ai; exact congrArg Finset.card (by ext p; simp only [AYall, mem_filter]; exact ⟨fun ⟨hpA, hyp⟩ => ⟨⟨hpA, ⟨y, mem_inter.mpr ⟨hyp, hy⟩⟩⟩, hyp⟩, fun ⟨⟨hpA, _⟩, hyp⟩ => ⟨hpA, hyp⟩⟩)
        _ = ∑ p ∈ AYall, (p.1 ∩ Y).card := (sum_inter_incidence AYall Prod.fst Y).symm
    have hpart : AYall = (AF_WY ∪ AY) ∪ (AU0_WY ∪ AU0_YY) := by
      ext p; simp only [AYall, AF_WY, AY, a0_AY, AU0_WY, AU0_YY, AF, AU0, mem_union, mem_filter]
      constructor
      · rintro ⟨hpA, ⟨y, hy⟩⟩
        have hyP := (mem_inter.mp hy).1; have hyY := (mem_inter.mp hy).2
        obtain ⟨z, hzy, hpeq⟩ := ends (pair2 (hA.1 p hpA).1) hyP
        have hzx : z ≠ x := fun h => (mem_sdiff.mp (mem_nb.mp hyY)).2 (mem_image.mpr ⟨p, hpA, (h ▸ hpeq).trans (Finset.pair_comm y x)⟩)
        by_cases hcol : p.2 ∈ used c A x
        · right; by_cases hzY : z ∈ Y
          · exact Or.inr ⟨⟨hpA, hcol⟩, fun v hv => by rcases (show v = y ∨ v = z by simpa [hpeq] using hv) with rfl | rfl; exact hyY; exact hzY⟩
          · exact Or.inl ⟨⟨hpA, hcol⟩, ⟨z, mem_inter.mpr ⟨by simp [hpeq], mem_sdiff.mpr ⟨mem_univ z, by simp [hzx, hzY]⟩⟩⟩, ⟨y, hy⟩⟩
        · left; by_cases hzY : z ∈ Y
          · exact Or.inr ⟨hpA, hcol, fun v hv => by rcases (show v = y ∨ v = z by simpa [hpeq] using hv) with rfl | rfl; exact hyY; exact hzY⟩
          · exact Or.inl ⟨⟨hpA, hcol⟩, ⟨z, mem_inter.mpr ⟨by simp [hpeq], mem_sdiff.mpr ⟨mem_univ z, by simp [hzx, hzY]⟩⟩⟩, ⟨y, hy⟩⟩
      · rintro ((⟨⟨hpA, _⟩, _, hy⟩ | ⟨hpA, _, hsub⟩) | (⟨⟨hpA, _⟩, _, hy⟩ | ⟨⟨hpA, _⟩, hsub⟩))
        · exact ⟨hpA, hy⟩
        · obtain ⟨u, hu⟩ := card_pos.mp (by rw [pair2 (hA.1 p hpA).1]; decide)
          exact ⟨hpA, ⟨u, mem_inter.mpr ⟨hu, hsub hu⟩⟩⟩
        · exact ⟨hpA, hy⟩
        · obtain ⟨u, hu⟩ := card_pos.mp (by rw [pair2 (hA.1 p hpA).1]; decide)
          exact ⟨hpA, ⟨u, mem_inter.mpr ⟨hu, hsub hu⟩⟩⟩
    have hd_FU : Disjoint (AF_WY ∪ AY) (AU0_WY ∪ AU0_YY) := disjoint_left.mpr fun p h1 h2 => by
      have hnot : p.2 ∉ used c A x := by rcases mem_union.mp h1 with h | h; exact (mem_filter.mp (mem_filter.mp h).1).2; exact (mem_filter.mp h).2.1
      have hmem : p.2 ∈ used c A x := by rcases mem_union.mp h2 with h | h; exact (mem_filter.mp (mem_filter.mp h).1).2; exact (mem_filter.mp (mem_filter.mp h).1).2
      exact hnot hmem
    have hd_FY : Disjoint AF_WY AY := disjoint_left.mpr fun p h1 h2 => by
      obtain ⟨_, ⟨w, hw⟩, _⟩ := mem_filter.mp h1
      exact (mem_sdiff.mp (mem_inter.mp hw).2).2 (mem_insert_of_mem ((mem_filter.mp h2).2.2 (mem_inter.mp hw).1))
    have hd_UY : Disjoint AU0_WY AU0_YY := disjoint_left.mpr fun p h1 h2 => by
      obtain ⟨_, ⟨w, hw⟩, _⟩ := mem_filter.mp h1
      exact (mem_sdiff.mp (mem_inter.mp hw).2).2 (mem_insert_of_mem ((mem_filter.mp h2).2 (mem_inter.mp hw).1))
    have hcard_WY (p : Entry) (hpA : p ∈ A) (hw : (p.1 ∩ W).Nonempty) (hy : (p.1 ∩ Y).Nonempty) : (p.1 ∩ Y).card = 1 := by
      obtain ⟨w, hwp⟩ := hw; obtain ⟨y, hyp⟩ := hy
      have hwy : w ≠ y := fun h => (mem_sdiff.mp (mem_inter.mp hwp).2).2 (mem_insert_of_mem (h ▸ (mem_inter.mp hyp).2))
      have hpeq : p.1 = {w, y} := by obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 p hpA).1) (mem_inter.mp hwp).1; rw [hz, (show y = w ∨ y = z by simpa [hz] using (mem_inter.mp hyp).1).resolve_left hwy.symm]
      have hwY : w ∉ Y := fun h => (mem_sdiff.mp (mem_inter.mp hwp).2).2 (mem_insert_of_mem h)
      have : p.1 ∩ Y = {y} := by rw [hpeq]; ext u; simp [(mem_inter.mp hyp).2, hwY]
      rw [this, card_singleton]
    rw [h1, hpart, sum_union hd_FU, sum_union hd_FY, sum_union hd_UY]
    have s1 : ∑ p ∈ AF_WY, (p.1 ∩ Y).card = P := by
      rw [← hAF_WY_card]; calc ∑ p ∈ AF_WY, (p.1 ∩ Y).card = ∑ _p ∈ AF_WY, 1 := sum_congr rfl fun p hp => hcard_WY p (mem_filter.mp (mem_filter.mp hp).1).1 (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2
        _ = AF_WY.card := by simp
    have s2 : ∑ p ∈ AY, (p.1 ∩ Y).card = 2 * eAY := by
      calc ∑ p ∈ AY, (p.1 ∩ Y).card = ∑ _p ∈ AY, 2 := sum_congr rfl fun p hp => by rw [inter_eq_left.mpr (mem_filter.mp hp).2.2, pair2 (hA.1 p (mem_filter.mp hp).1).1]
        _ = 2 * eAY := by simp [eAY, mul_comm]
    have s3 : ∑ p ∈ AU0_WY, (p.1 ∩ Y).card = AU0_WY.card := by
      calc ∑ p ∈ AU0_WY, (p.1 ∩ Y).card = ∑ _p ∈ AU0_WY, 1 := sum_congr rfl fun p hp => hcard_WY p (mem_filter.mp (mem_filter.mp hp).1).1 (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2
        _ = AU0_WY.card := by simp
    have s4 : ∑ p ∈ AU0_YY, (p.1 ∩ Y).card = 2 * AU0_YY.card := by
      calc ∑ p ∈ AU0_YY, (p.1 ∩ Y).card = ∑ _p ∈ AU0_YY, 2 := sum_congr rfl fun p hp => by rw [inter_eq_left.mpr (mem_filter.mp hp).2, pair2 (hA.1 p (mem_filter.mp (mem_filter.mp hp).1).1).1]
        _ = 2 * AU0_YY.card := by simp [mul_comm]
    rw [s1, s2, s3, s4]; clear * -; omega
  have hsum_acY_struct : (if bm == 0 then 2 else 4) * nY5 + 2 * mzE + ndE ≤ ∑ y ∈ Y, ac A y := by
    have hd : Disjoint Y5 Yrest := disjoint_sdiff_self_right
    have hu : Y5 ∪ Yrest = Y := union_sdiff_of_subset hY5_sub
    rw [← hu, sum_union hd]
    have hY5_ac : (if bm == 0 then 2 else 4) * nY5 ≤ ∑ y ∈ Y5, ac A y := by
      calc (if bm == 0 then 2 else 4) * nY5 = ∑ _y ∈ Y5, (if bm == 0 then 2 else 4) := by simp [nY5, mul_comm]
        _ ≤ ∑ y ∈ Y5, ac A y := sum_le_sum fun y hy => by
          have hp := a0_y5_props hM hc hA hmin hrx hacx htdx hy
          split_ifs with hbm0
          · exact hp.2.2.1
          · have hbm_ne : bm ≠ 0 := fun h => hbm0 (beq_iff_eq.mpr h)
            have hex_j : ∃ j : Fin 3, isRec j := by
              by_contra! hn; have h0 := hbm_bit 0; have h1 := hbm_bit 1; have h2 := hbm_bit 2; simp only [hn 0, hn 1, hn 2, decide_false, ← hbm_eq] at h0 h1 h2; rw [← hbm_eq] at hbm_ne; exact match bi, hbi, hbm_ne, h0, h1, h2 with | 0, _, hne, _, _, _ => hne rfl | 1, _, _, h0, _, _ => absurd h0 (by decide) | 2, _, _, _, h1, _ => absurd h1 (by decide) | 3, _, _, _, _, h2 => absurd h2 (by decide) | _ + 4, hbi, _, _, _, _ => by clear * - hbi; omega
            obtain ⟨j, f, hfx, hfw⟩ := hex_j
            have hij := a0_recolor_mem hA hmin (hA_xw j) hfx hfw (mem_nb.mp (hY5_sub hy))
            have hdisj : Disjoint ({is j} : Finset I) F0 := disjoint_singleton_left.mpr fun h =>
              (mem_sdiff.mp h).2 (by rw [husedx]; fin_cases j <;> simp)
            have hu5 : 5 ≤ (used c A y).card := by
              have hsub : insert (is j) F0 ⊆ used c A y := insert_subset hij (hF0_sub_Y y (hY5_sub hy))
              have hc' := card_le_card hsub; rw [card_insert_of_notMem (by simpa using hdisj), hF0_card] at hc'; exact hc'
            have hsp := residual_split hA y; have huc := used_card hc hA y; have hdb := d_bound hM y
            omega
    let Zpos := Yrest.filter fun z => 0 < (nb E z ∩ Y5).card
    have hZ_props (z : V) (hz : z ∈ Zpos) : (nb E z ∩ Y5).card ≤ 3 ∧ 2 + (nb E z ∩ Y5).card ≤ ac A z := by
      obtain ⟨hzR, hposz⟩ := mem_filter.mp hz
      have hzY := (mem_sdiff.mp hzR).1
      obtain ⟨y, hy⟩ := card_pos.mp hposz
      have hy5 := (mem_inter.mp hy).2
      have hun := no_add hA hmin (mem_nb.mp (mem_inter.mp hy).1)
      have hyu := (a0_y5_props hM hc hA hmin hrx hacx htdx hy5).2.1
      have hU2 : 2 ≤ (used c A z ∩ used c A x).card := by
        have hsub : used c A x \ (used c A y ∩ used c A x) ⊆ used c A z ∩ used c A x := fun col hcol => by
          have hc1 := (mem_sdiff.mp hcol).1
          exact mem_inter.mpr ⟨(mem_union.mp (hun ▸ mem_univ col)).resolve_right fun h => (mem_sdiff.mp hcol).2 (mem_inter.mpr ⟨h, hc1⟩), hc1⟩
        have hs := card_sdiff_add_card_eq_card (inter_subset_right (s₁ := used c A y) (s₂ := used c A x))
        have hc' := card_le_card hsub; omega
      have hu6 : 6 ≤ (used c A z).card := by
        have hdisj : Disjoint (used c A z ∩ used c A x) F0 := disjoint_left.mpr fun col h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
        have hc' := card_le_card (union_subset (inter_subset_left (s₁ := used c A z) (s₂ := used c A x)) (hF0_sub_Y z hzY))
        rw [card_union_of_disjoint hdisj, hF0_card] at hc'; omega
      have hxz : x ∈ nb E z := mem_nb.mpr (by rw [Finset.pair_comm]; exact mem_nb.mp hzY)
      have hrz : 1 + (nb E z ∩ Y5).card ≤ rdeg M A z := by
        have hc' := card_le_card (insert_subset hxz (inter_subset_left (s₁ := nb E z) (s₂ := Y5)))
        rw [card_insert_of_notMem (fun h => hxY (hY5_sub (mem_inter.mp h).2)), nb_card hE2 z, Nat.add_comm] at hc'; exact hc'
      have hsp := residual_split hA z; have huc := used_card hc hA z; have hdb := d_bound hM z
      have hru := rdeg_add_used_le_ten hM hc hA z
      exact ⟨by omega, by omega⟩
    have hZ_sum : ∑ z ∈ Zpos, (nb E z ∩ Y5).card = EY5R.card := by
      rw [hEY5R_card, ← sum_filter_add_sum_filter_not Yrest (fun z => 0 < (nb E z ∩ Y5).card)]
      have hzero : ∑ z ∈ Yrest.filter (fun z => ¬ 0 < (nb E z ∩ Y5).card), (nb E z ∩ Y5).card = 0 :=
        sum_eq_zero fun z hz => by have := (mem_filter.mp hz).2; omega
      rw [hzero, add_zero]
    have hZ_card : mzE ≤ Zpos.card := by
      have h3 : EY5R.card ≤ 3 * Zpos.card := by
        rw [← hZ_sum]; calc ∑ z ∈ Zpos, (nb E z ∩ Y5).card ≤ ∑ _z ∈ Zpos, 3 := sum_le_sum fun z hz => (hZ_props z hz).1
          _ = 3 * Zpos.card := by simp [mul_comm]
      have hnd := hndE_le.1; have hmz : mzE = (ndE + 2) / 3 := rfl; clear * - h3 hnd hmz; omega
    have hYrest_ac : 2 * mzE + ndE ≤ ∑ z ∈ Yrest, ac A z := by
      have h1 : 2 * Zpos.card + EY5R.card ≤ ∑ z ∈ Zpos, ac A z := by
        calc 2 * Zpos.card + EY5R.card = ∑ z ∈ Zpos, (2 + (nb E z ∩ Y5).card) := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, hZ_sum]
          _ ≤ ∑ z ∈ Zpos, ac A z := sum_le_sum fun z hz => (hZ_props z hz).2
      have h2 : ∑ z ∈ Zpos, ac A z ≤ ∑ z ∈ Yrest, ac A z := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
      have hnd := hndE_le.1; clear * - h1 h2 hZ_card hnd; omega
    clear * - hY5_ac hYrest_ac; omega
  let maEOf (k : Fin 5) : Nat := capW (tdW m0 m1 m2 k.1) (tdLW k.1) (qdW m0 m1 m2 k.1) - rrOf k
  let slEOf (k : Fin 5) : Nat := min (maEOf k - baW k.1 - pOf k) (6 - ((rrOf k - degW ew k.1) + pOf k))
  have hsAE_bound : AU0_WY.card ≤ sANy (buW m0 m1 m2 0) (buW m0 m1 m2 1) (buW m0 m1 m2 2) (buW m0 m1 m2 3) (buW m0 m1 m2 4)
      u0 u1 u2 u3 u4 (slEOf 0) (slEOf 1) (slEOf 2) (slEOf 3) (slEOf 4) := by
    have hk_le (k : Fin 5) : (AU0_WY.filter fun p => ws k ∈ p.1).card ≤ min (slEOf k) (pop3 (diff3 (uOf k) (buW m0 m1 m2 k.1))) := by
      have h1 : (AU0_WY.filter fun p => ws k ∈ p.1).card ≤ slEOf k := by
        have ha : (AU0_WY.filter fun p => ws k ∈ p.1).card ≤ maEOf k - baW k.1 - pOf k := by
          let S_base := (univ.filter fun j : Fin 3 => k.1 = j.1).image (fun j => (({x, ws ⟨j.1, by omega⟩} : B), is j))
          have hsub : (S_base ∪ pzS (ws k)) ∪ (AU0_WY.filter fun p => ws k ∈ p.1) ⊆ ai A (ws k) := by
            refine union_subset (union_subset ?_ ?_) ?_
            · intro p hp; obtain ⟨j, hj, rfl⟩ := mem_image.mp hp; have hkj := (mem_filter.mp hj).2
              exact mem_filter.mpr ⟨hA_xw j, by simp [show ws ⟨j.1, by omega⟩ = ws k from congrArg ws (Fin.ext hkj.symm)]⟩
            · intro p hp; exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2.1⟩
            · intro p hp; exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1, (mem_filter.mp hp).2⟩
          have hd1 : Disjoint S_base (pzS (ws k)) := disjoint_left.mpr fun p h1 h2 => by
            obtain ⟨j, _, rfl⟩ := mem_image.mp h1; exact (mem_filter.mp (mem_filter.mp h2).1).2 (by rw [husedx]; fin_cases j <;> simp)
          have hd2 : Disjoint (S_base ∪ pzS (ws k)) (AU0_WY.filter fun p => ws k ∈ p.1) := disjoint_left.mpr fun p h1 h2 => by
            rcases mem_union.mp h1 with h | h
            · obtain ⟨j, _, rfl⟩ := mem_image.mp h; obtain ⟨_, ⟨y, hy⟩⟩ := (mem_filter.mp (mem_filter.mp h2).1).2
              rcases (show y = x ∨ y = ws ⟨j.1, by omega⟩ by simpa using (mem_inter.mp hy).1) with rfl | rfl
              · exact hxY (mem_inter.mp hy).2
              · exact (mem_sdiff.mp (hws_W ⟨j.1, by omega⟩)).2 (mem_insert_of_mem (mem_inter.mp hy).2)
            · exact (mem_filter.mp (mem_filter.mp h).1).2 (mem_filter.mp (mem_filter.mp (mem_filter.mp h2).1).1).2
          have hcard_base : S_base.card = baW k.1 := by
            rw [card_image_of_injOn fun a _ b _ h => his_inj (congrArg Prod.snd h), card_eq_sum_ones, sum_filter, Fin.sum_univ_three]
            fin_cases k <;> decide
          have hc' := card_le_card hsub
          rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, hcard_base] at hc'
          have hma := (hw_all k).2.2.2.2.2.2.2.1; change (ai A (ws k)).card ≤ maEOf k at hma; have hle : baW k.1 + pOf k + (AU0_WY.filter fun p => ws k ∈ p.1).card ≤ maEOf k := hc'.trans hma; clear * - hle; omega
        have hb : (AU0_WY.filter fun p => ws k ∈ p.1).card ≤ 6 - ((rrOf k - degW ew k.1) + pOf k) := by
          let S_F := (pzS (ws k)).biUnion fun p => p.1 ∩ Y
          let S_U := (AU0_WY.filter fun p => ws k ∈ p.1).biUnion fun p => p.1 ∩ Y
          have hcard_F : S_F.card = pOf k := by
            rw [card_biUnion]
            · calc ∑ p ∈ pzS (ws k), (p.1 ∩ Y).card = ∑ _p ∈ pzS (ws k), 1 := sum_congr rfl fun p hp => by
                    obtain ⟨hpAF, hwp, ⟨y, hy⟩⟩ := mem_filter.mp hp; have hpA := (mem_filter.mp hpAF).1
                    have hwy : ws k ≠ y := fun h => (mem_sdiff.mp (hws_W k)).2 (mem_insert_of_mem (h ▸ (mem_inter.mp hy).2))
                    have hpeq : p.1 = {y, ws k} := by obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 p hpA).1) (mem_inter.mp hy).1; rw [hz, (show ws k = y ∨ ws k = z by simpa [hz] using hwp).resolve_left hwy]
                    have hwY : ws k ∉ Y := fun h => (mem_sdiff.mp (hws_W k)).2 (mem_insert_of_mem h)
                    have : p.1 ∩ Y = {y} := by rw [hpeq]; ext u; simp [(mem_inter.mp hy).2, hwY]
                    rw [this, card_singleton]
                _ = pOf k := by rw [sum_const, smul_eq_mul, mul_one]
            · intro p hp q hq hne; refine disjoint_left.mpr fun y h1 h2 => ?_
              have hpA := (mem_filter.mp (mem_filter.mp hp).1).1; have hqA := (mem_filter.mp (mem_filter.mp hq).1).1
              have hwy : ws k ≠ y := fun h => (mem_sdiff.mp (hws_W k)).2 (mem_insert_of_mem (h ▸ (mem_inter.mp h1).2))
              have heqp : p.1 = {y, ws k} := by obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 p hpA).1) (mem_inter.mp h1).1; rw [hz, (show ws k = y ∨ ws k = z by simpa [hz] using (mem_filter.mp hp).2.1).resolve_left hwy]
              have heqq : q.1 = {y, ws k} := by obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 q hqA).1) (mem_inter.mp h2).1; rw [hz, (show ws k = y ∨ ws k = z by simpa [hz] using (mem_filter.mp hq).2.1).resolve_left hwy]
              exact (hA.2 p hpA q hqA hne).1 (heqp.trans heqq.symm)
          have hcard_U : S_U.card = (AU0_WY.filter fun p => ws k ∈ p.1).card := by
            rw [card_biUnion]
            · calc ∑ p ∈ AU0_WY.filter (fun p => ws k ∈ p.1), (p.1 ∩ Y).card = ∑ _p ∈ AU0_WY.filter (fun p => ws k ∈ p.1), 1 := sum_congr rfl fun p hp => by
                    obtain ⟨hpWY, hwp⟩ := mem_filter.mp hp; obtain ⟨hpU, _, ⟨y, hy⟩⟩ := mem_filter.mp hpWY; have hpA := (mem_filter.mp hpU).1
                    have hwy : ws k ≠ y := fun h => (mem_sdiff.mp (hws_W k)).2 (mem_insert_of_mem (h ▸ (mem_inter.mp hy).2))
                    have hpeq : p.1 = {y, ws k} := by obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 p hpA).1) (mem_inter.mp hy).1; rw [hz, (show ws k = y ∨ ws k = z by simpa [hz] using hwp).resolve_left hwy]
                    have hwY : ws k ∉ Y := fun h => (mem_sdiff.mp (hws_W k)).2 (mem_insert_of_mem h)
                    have : p.1 ∩ Y = {y} := by rw [hpeq]; ext u; simp [(mem_inter.mp hy).2, hwY]
                    rw [this, card_singleton]
                _ = _ := by simp
            · intro p hp q hq hne; refine disjoint_left.mpr fun y h1 h2 => ?_
              have hpA := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1; have hqA := (mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
              have hwy : ws k ≠ y := fun h => (mem_sdiff.mp (hws_W k)).2 (mem_insert_of_mem (h ▸ (mem_inter.mp h1).2))
              have heqp : p.1 = {y, ws k} := by obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 p hpA).1) (mem_inter.mp h1).1; rw [hz, (show ws k = y ∨ ws k = z by simpa [hz] using (mem_filter.mp hp).2).resolve_left hwy]
              have heqq : q.1 = {y, ws k} := by obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 q hqA).1) (mem_inter.mp h2).1; rw [hz, (show ws k = y ∨ ws k = z by simpa [hz] using (mem_filter.mp hq).2).resolve_left hwy]
              exact (hA.2 p hpA q hqA hne).1 (heqp.trans heqq.symm)
          have hd1 : Disjoint (nb E (ws k) ∩ Y) S_F := disjoint_left.mpr fun y h1 h2 => by
            obtain ⟨p, hp, hy⟩ := mem_biUnion.mp h2; have hpA := (mem_filter.mp (mem_filter.mp hp).1).1
            have hwy : ws k ≠ y := fun h => (mem_sdiff.mp (hws_W k)).2 (mem_insert_of_mem (h ▸ (mem_inter.mp h1).2))
            have heq : p.1 = {ws k, y} := by obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 p hpA).1) (mem_filter.mp hp).2.1; rw [hz, (show y = ws k ∨ y = z by simpa [hz] using (mem_inter.mp hy).1).resolve_left hwy.symm]
            exact (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h1).1)).2 (mem_image.mpr ⟨p, hpA, heq⟩)
          have hd2 : Disjoint (nb E (ws k) ∩ Y) S_U := disjoint_left.mpr fun y h1 h2 => by
            obtain ⟨p, hp, hy⟩ := mem_biUnion.mp h2; have hpA := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
            have hwy : ws k ≠ y := fun h => (mem_sdiff.mp (hws_W k)).2 (mem_insert_of_mem (h ▸ (mem_inter.mp h1).2))
            have heq : p.1 = {ws k, y} := by obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 p hpA).1) (mem_filter.mp hp).2; rw [hz, (show y = ws k ∨ y = z by simpa [hz] using (mem_inter.mp hy).1).resolve_left hwy.symm]
            exact (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h1).1)).2 (mem_image.mpr ⟨p, hpA, heq⟩)
          have hd3 : Disjoint S_F S_U := disjoint_left.mpr fun y h1 h2 => by
            obtain ⟨p, hp, hyp⟩ := mem_biUnion.mp h1; obtain ⟨q, hq, hyq⟩ := mem_biUnion.mp h2
            have hpA := (mem_filter.mp (mem_filter.mp hp).1).1; have hqA := (mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
            have hne : p ≠ q := fun h => (mem_filter.mp (mem_filter.mp hp).1).2 (h ▸ (mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).2)
            have hwy : ws k ≠ y := fun h => (mem_sdiff.mp (hws_W k)).2 (mem_insert_of_mem (h ▸ (mem_inter.mp hyp).2))
            have heqp : p.1 = {ws k, y} := by obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 p hpA).1) (mem_filter.mp hp).2.1; rw [hz, (show y = ws k ∨ y = z by simpa [hz] using (mem_inter.mp hyp).1).resolve_left hwy.symm]
            have heqq : q.1 = {ws k, y} := by obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 q hqA).1) (mem_filter.mp hq).2; rw [hz, (show y = ws k ∨ y = z by simpa [hz] using (mem_inter.mp hyq).1).resolve_left hwy.symm]
            exact (hA.2 p hpA q hqA hne).1 (heqp.trans heqq.symm)
          have hc' : ((nb E (ws k) ∩ Y) ∪ (S_F ∪ S_U)).card ≤ Y.card := card_le_card (union_subset inter_subset_right (union_subset (biUnion_subset.mpr fun _ _ => inter_subset_right) (biUnion_subset.mpr fun _ _ => inter_subset_right)))
          rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hd1, hd2⟩), card_union_of_disjoint hd3, hcard_F, hcard_U, hYcard] at hc'
          have hnw := hnw_rr_le k; clear * - hc' hnw; omega
        exact le_min ha hb
      have h2 : (AU0_WY.filter fun p => ws k ∈ p.1).card ≤ pop3 (diff3 (uOf k) (buW m0 m1 m2 k.1)) := by
        let D3 : Finset (Fin 3) := univ.filter fun j => bit (uOf k) j.1 = true ∧ bit (buW m0 m1 m2 k.1) j.1 = false
        have hD3 : D3.card = pop3 (diff3 (uOf k) (buW m0 m1 m2 k.1)) := by
          rw [card_eq_sum_ones, sum_filter, Fin.sum_univ_three]
          unfold pop3 diff3
          have h := bit_mask3 (bit (uOf k) 0 && !bit (buW m0 m1 m2 k.1) 0) (bit (uOf k) 1 && !bit (buW m0 m1 m2 k.1) 1) (bit (uOf k) 2 && !bit (buW m0 m1 m2 k.1) 2)
          have heq : b2n (bit (uOf k) 0 && !bit (buW m0 m1 m2 k.1) 0) + b2n (bit (uOf k) 1 && !bit (buW m0 m1 m2 k.1) 1) * 2 + b2n (bit (uOf k) 2 && !bit (buW m0 m1 m2 k.1) 2) * 4 =
              b2n (bit (uOf k) 0 && !bit (buW m0 m1 m2 k.1) 0) + 2 * b2n (bit (uOf k) 1 && !bit (buW m0 m1 m2 k.1) 1) + 4 * b2n (bit (uOf k) 2 && !bit (buW m0 m1 m2 k.1) 2) := by ring
          rw [heq, h.2.1, h.2.2.1, h.2.2.2]
          simp only [Fin.val_zero, Fin.val_one, Fin.val_two, b2n, Bool.and_eq_true, Bool.not_eq_true']
        rw [← hD3]
        have hex_j (p : Entry) (hp : p ∈ AU0_WY.filter fun p => ws k ∈ p.1) : ∃ j ∈ D3, p.2 = is j := by
          obtain ⟨hpWY, hwp⟩ := mem_filter.mp hp; obtain ⟨hpU, _, ⟨y, hy⟩⟩ := mem_filter.mp hpWY
          obtain ⟨hpA, hcol⟩ := mem_filter.mp hpU
          rw [husedx] at hcol
          have hj_ex : ∃ j : Fin 3, p.2 = is j := by
            rcases (show p.2 = is 0 ∨ p.2 = is 1 ∨ p.2 = is 2 by simpa using hcol) with h | h | h
            · exact ⟨0, h⟩
            · exact ⟨1, h⟩
            · exact ⟨2, h⟩
          obtain ⟨j, hj⟩ := hj_ex
          refine ⟨j, mem_filter.mpr ⟨mem_univ j, ?_, ?_⟩, hj⟩
          · rw [hu_bit k j, decide_eq_true_eq]; exact mem_union_right _ (mem_pc.mpr ⟨p, hpA, hwp, hj⟩)
          · rw [hbu_bit k j, decide_eq_false_iff_not, not_or]; constructor
            · intro hkj
              have hne : p ≠ (({x, ws ⟨j.1, by omega⟩} : B), is j) := fun heq => by
                have hpeq : p.1 = ({x, ws ⟨j.1, by omega⟩} : B) := congrArg Prod.fst heq
                have hmem : y ∈ ({x, ws ⟨j.1, by omega⟩} : B) := hpeq ▸ (mem_inter.mp hy).1
                rcases (show y = x ∨ y = ws ⟨j.1, by omega⟩ by simpa using hmem) with rfl | rfl
                · exact hxY (mem_inter.mp hy).2
                · exact (mem_sdiff.mp (hws_W ⟨j.1, by omega⟩)).2 (mem_insert_of_mem (mem_inter.mp hy).2)
              exact disjoint_left.mp ((hA.2 p hpA _ (hA_xw j) hne).2 hj) hwp (by simp [show ws ⟨j.1, by omega⟩ = ws k from congrArg ws (Fin.ext hkj.symm)])
            · intro hB; exact disjoint_left.mp ((hA.1 p hpA).2 (Bs j) ((hBs_c j).trans hj.symm)) hB hwp
        choose fj hfj using hex_j
        refine card_le_card_of_injOn (fun p => if h : p ∈ AU0_WY.filter (fun p => ws k ∈ p.1) then fj p h else 0) ?_ ?_
        · intro p hp; simp only [mem_coe.mp hp, dite_true]; exact (hfj p (mem_coe.mp hp)).1
        · intro p hp q hq heq
          have hp' := mem_coe.mp hp; have hq' := mem_coe.mp hq; simp only [hp', hq', dite_true] at heq
          by_contra hne
          have hpA := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp').1).1).1
          have hqA := (mem_filter.mp (mem_filter.mp (mem_filter.mp hq').1).1).1
          exact disjoint_left.mp ((hA.2 p hpA q hqA hne).2 ((hfj p hp').2.trans (heq ▸ (hfj q hq').2.symm))) (mem_filter.mp hp').2 (mem_filter.mp hq').2
      exact le_min h1 h2
    have hsum_eq : AU0_WY.card = ∑ w ∈ W, (AU0_WY.filter fun p => w ∈ p.1).card := by
      rw [← sum_inter_incidence AU0_WY Prod.fst W]
      calc AU0_WY.card = ∑ _p ∈ AU0_WY, 1 := by simp
        _ = ∑ p ∈ AU0_WY, (p.1 ∩ W).card := sum_congr rfl fun p hp => by
              obtain ⟨hpU, ⟨w, hw⟩, ⟨y, hy⟩⟩ := mem_filter.mp hp; have hpA := (mem_filter.mp hpU).1
              have hwy : w ≠ y := fun h => (mem_sdiff.mp (mem_inter.mp hw).2).2 (mem_insert_of_mem (h ▸ (mem_inter.mp hy).2))
              have hpeq : p.1 = {w, y} := by obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 p hpA).1) (mem_inter.mp hw).1; rw [hz, (show y = w ∨ y = z by simpa [hz] using (mem_inter.mp hy).1).resolve_left hwy.symm]
              have hyW : y ∉ W := fun h => (mem_sdiff.mp h).2 (mem_insert_of_mem (mem_inter.mp hy).2)
              have : p.1 ∩ W = {w} := by rw [hpeq]; ext u; simp [(mem_inter.mp hw).2, hyW]
              rw [this, card_singleton]
    rw [hsum_eq, hsum_W]; unfold sANy
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hk_le 0) (hk_le 1)) (hk_le 2)) (hk_le 3)) (hk_le 4)
  let r11Of (k : Fin 5) : Nat := 11 - rOf k - 2 * tdLW k.1 - qdW m0 m1 m2 k.1 - pop3 (uOf k) - tdW m0 m1 m2 k.1 - pOf k
  have hex_B2 (j : Fin 3) := a0_ny23_ex_B2 hL hM hc hA hws_inj his_inj hws_W hWeq hTxL hTxL_notM hTxL_ws hA_xw hBs_c
    hm_bits ⟨hew_props.1, hew_9⟩ hew_pair hforb_le hforbE_def hbadE_def hu_bit hcsz_bit hqd_le hr_le_rdeg hU_inter hused_F0_split j
  choose S2 hS2 using hex_B2
  have hBs_Y_ge (j : Fin 3) : 3 - pop5 (mOf j) ≤ ((Bs j).1 ∩ Y).card := by
    have h3 : 3 ≤ (Bs j).1.card := (mem_filter.mp (Bs j).2).2
    have hxB : x ∉ (Bs j).1 := fun h => disjoint_left.mp ((hA.1 _ (hA_xw j)).2 (Bs j) (hBs_c j)) h (by simp)
    have hd : Disjoint ((Bs j).1 ∩ W) ((Bs j).1 ∩ Y) := disjoint_left.mpr fun u h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_insert_of_mem (mem_inter.mp h2).2)
    have hu : ((Bs j).1 ∩ W) ∪ ((Bs j).1 ∩ Y) = (Bs j).1 := by
      ext u; simp only [mem_union, mem_inter]; constructor; · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hu; by_cases huY : u ∈ Y; · exact Or.inr ⟨hu, huY⟩
        · exact Or.inl ⟨hu, mem_sdiff.mpr ⟨mem_univ u, by simp [show u ≠ x from fun h => hxB (h ▸ hu), huY]⟩⟩
    have hc' := card_union_of_disjoint hd; rw [hu, ← hm_pop j] at hc'; omega
  have htcU0_ge (j : Fin 3) : (3 - pop5 (mOf j)) +
      t2MinNy m0 m1 m2 csz2 badE u0 u1 u2 u3 u4 (decide (1 ≤ r11Of 0)) (decide (1 ≤ r11Of 1)) (decide (1 ≤ r11Of 2)) (decide (1 ≤ r11Of 3)) (decide (1 ≤ r11Of 4)) j.1 ≤
      (Y.filter fun y => is j ∈ tc c y).card := by
    have h1 : (Bs j).1 ∩ Y ⊆ Y.filter fun y => is j ∈ tc c y := fun y hy => mem_filter.mpr ⟨(mem_inter.mp hy).2, mem_tc.mpr ⟨Bs j, (mem_inter.mp hy).1, hBs_c j⟩⟩
    have h2 : (S2 j).biUnion (fun T => T.1 ∩ Y) ⊆ Y.filter fun y => is j ∈ tc c y := biUnion_subset.mpr fun T hT y hy =>
      mem_filter.mpr ⟨(mem_inter.mp hy).2, mem_tc.mpr ⟨T, (mem_inter.mp hy).1, (mem_filter.mp (mem_erase.mp ((hS2 j).1 hT)).2).2⟩⟩
    have hd : Disjoint ((Bs j).1 ∩ Y) ((S2 j).biUnion fun T => T.1 ∩ Y) := disjoint_left.mpr fun y h1 h2 => by
      obtain ⟨T, hT, hyT⟩ := mem_biUnion.mp h2; have hTm := (hS2 j).1 hT
      exact hc (Bs j) T (mem_erase.mp hTm).1.symm ⟨y, mem_inter.mpr ⟨(mem_inter.mp h1).1, (mem_inter.mp hyT).1⟩⟩ ((hBs_c j).trans (mem_filter.mp (mem_erase.mp hTm).2).2.symm)
    have hbi : ((S2 j).biUnion fun T => T.1 ∩ Y).card = ∑ T ∈ S2 j, (T.1 ∩ Y).card :=
      card_biUnion fun a ha b hb hne => disjoint_left.mpr fun y h1 h2 =>
        hc a b hne ⟨y, mem_inter.mpr ⟨(mem_inter.mp h1).1, (mem_inter.mp h2).1⟩⟩
          ((mem_filter.mp (mem_erase.mp ((hS2 j).1 ha)).2).2.trans (mem_filter.mp (mem_erase.mp ((hS2 j).1 hb)).2).2.symm)
    have hc' := card_le_card (union_subset h1 h2); rw [card_union_of_disjoint hd, hbi] at hc'
    have hB := hBs_Y_ge j; have ht2 : t2MinNy m0 m1 m2 csz2 badE u0 u1 u2 u3 u4 (decide (1 ≤ r11Of 0)) (decide (1 ≤ r11Of 1)) (decide (1 ≤ r11Of 2)) (decide (1 ≤ r11Of 3)) (decide (1 ≤ r11Of 4)) j.1 ≤ ∑ T ∈ S2 j, (T.1 ∩ Y).card := (hS2 j).2.2.1; exact (Nat.add_le_add hB ht2).trans hc'
  have hcov_ge_tc (j : Fin 3) : (Y.filter fun y => is j ∈ tc c y).card ≤ (Y.filter fun y => is j ∈ used c A y).card :=
    card_le_card fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1, mem_union_left _ (mem_filter.mp hy).2⟩
  let nvEOf (k : Fin 5) : Nat := (rrOf k - degW ew k.1) + (if rrOf k == 5 then pOf k else 0)
  have hreq_le (j : Fin 3) : reqCNy bm (nvEOf 0) (nvEOf 1) (nvEOf 2) (nvEOf 3) (nvEOf 4) u0 u1 u2 u3 u4 j.1 ≤
      (Y.filter fun y => is j ∈ used c A y).card := by
    have hrec_cov : (if bit bm j.1 then 6 else 0) ≤ (Y.filter fun y => is j ∈ used c A y).card := by
      split_ifs with h
      · rw [hbm_bit j, decide_eq_true_eq] at h; obtain ⟨f, hfx, hfw⟩ := h
        have hall : Y.filter (fun y => is j ∈ used c A y) = Y := filter_true_of_mem fun y hy => a0_recolor_mem hA hmin (hA_xw j) hfx hfw (mem_nb.mp hy)
        rw [hall, hYcard]
      · exact Nat.zero_le _
    have hnv_cov (k : Fin 5) (hnot : bit (uOf k) j.1 = false) : nvEOf k ≤ (Y.filter fun y => is j ∈ used c A y).card := by
      rw [hu_bit k j, decide_eq_false_iff_not] at hnot
      have hE_sub : nb E (ws k) ∩ Y ⊆ Y.filter fun y => is j ∈ used c A y := fun y hy =>
        mem_filter.mpr ⟨(mem_inter.mp hy).2, (mem_union.mp (no_add hA hmin (mem_nb.mp (mem_inter.mp hy).1) ▸ mem_univ (is j))).resolve_left hnot⟩
      dsimp only [nvEOf]; split_ifs with hr5
      · by_cases hp0 : pOf k = 0
        · rw [hp0, add_zero]; exact (hnw_rr_le k).trans (card_le_card hE_sub)
        · have hra5 : rdeg M A (ws k) = 5 := by
            have := beq_iff_eq.mp hr5; dsimp only [rrOf] at this; rw [if_pos (by omega)] at this; exact this
          let Sy := (pzS (ws k)).biUnion fun p => p.1 ∩ Y
          have hcard_Sy : Sy.card = pOf k := by
            rw [card_biUnion]
            · calc ∑ p ∈ pzS (ws k), (p.1 ∩ Y).card = ∑ _p ∈ pzS (ws k), 1 := sum_congr rfl fun p hp => by
                    obtain ⟨hpAF, hwp, ⟨y, hy⟩⟩ := mem_filter.mp hp; have hpA := (mem_filter.mp hpAF).1
                    have hwy : ws k ≠ y := fun h => (mem_sdiff.mp (hws_W k)).2 (mem_insert_of_mem (h ▸ (mem_inter.mp hy).2))
                    have hpeq : p.1 = {y, ws k} := by obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 p hpA).1) (mem_inter.mp hy).1; rw [hz, (show ws k = y ∨ ws k = z by simpa [hz] using hwp).resolve_left hwy]
                    have hwY : ws k ∉ Y := fun h => (mem_sdiff.mp (hws_W k)).2 (mem_insert_of_mem h)
                    have : p.1 ∩ Y = {y} := by rw [hpeq]; ext u; simp [(mem_inter.mp hy).2, hwY]
                    rw [this, card_singleton]
                _ = pOf k := by rw [sum_const, smul_eq_mul, mul_one]
            · intro p hp q hq hne; refine disjoint_left.mpr fun y h1 h2 => ?_
              have hpA := (mem_filter.mp (mem_filter.mp hp).1).1; have hqA := (mem_filter.mp (mem_filter.mp hq).1).1
              have hwy : ws k ≠ y := fun h => (mem_sdiff.mp (hws_W k)).2 (mem_insert_of_mem (h ▸ (mem_inter.mp h1).2))
              have heqp : p.1 = {y, ws k} := by obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 p hpA).1) (mem_inter.mp h1).1; rw [hz, (show ws k = y ∨ ws k = z by simpa [hz] using (mem_filter.mp hp).2.1).resolve_left hwy]
              have heqq : q.1 = {y, ws k} := by obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 q hqA).1) (mem_inter.mp h2).1; rw [hz, (show ws k = y ∨ ws k = z by simpa [hz] using (mem_filter.mp hq).2.1).resolve_left hwy]
              exact (hA.2 p hpA q hqA hne).1 (heqp.trans heqq.symm)
          have hSy_sub : Sy ⊆ Y.filter fun y => is j ∈ used c A y := by
            intro y hy; obtain ⟨p, hp, hyI⟩ := mem_biUnion.mp hy
            obtain ⟨hpAF, hwp, _⟩ := mem_filter.mp hp; obtain ⟨hpA, hpcol⟩ := mem_filter.mp hpAF
            have hyP := (mem_inter.mp hyI).1; have hyY := (mem_inter.mp hyI).2
            have hwy : ws k ≠ y := fun h => (mem_sdiff.mp (hws_W k)).2 (mem_insert_of_mem (h ▸ hyY))
            have hpeq : p.1 = {y, ws k} := by obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 p hpA).1) hyP; rw [hz, (show ws k = y ∨ ws k = z by simpa [hz] using hwp).resolve_left hwy]
            have hp1 : (({y, ws k} : B), p.2) ∈ A := (Prod.ext hpeq rfl : p = ({y, ws k}, p.2)) ▸ hpA
            obtain ⟨hD, hphi, _, _, _, _, _, _⟩ := swap_tie_of_rdeg6_5 hA hrx hra5 (mem_nb.mp hyY) hp1 hpcol
            let D := insert (({x, y} : B), p.2) (A.erase (({y, ws k} : B), p.2))
            have hywD : ({y, ws k} : B) ∈ remaining M D := mem_sdiff.mpr ⟨hpeq ▸ (hA.1 p hpA).1, fun h => by
              obtain ⟨q, hqD, hqeq⟩ := mem_image.mp h
              rcases mem_insert.mp hqD with rfl | hq'
              · have hqeq' : ({x, y} : B) = {y, ws k} := hqeq; have hmem : x ∈ ({y, ws k} : B) := hqeq' ▸ (by simp); rcases (show x = y ∨ x = ws k by simpa using hmem) with rfl | hxk
                · exact hxY hyY
                · exact (mem_sdiff.mp (hws_W k)).2 (hxk ▸ mem_insert_self _ _)
              · exact (hA.2 q (mem_erase.mp hq').2 _ hp1 (mem_erase.mp hq').1).1 hqeq⟩
            have hj_not_wD : is j ∉ used c D (ws k) := fun h => by
              rcases mem_union.mp h with ht | hpc; · exact hnot (mem_union_left _ ht)
              · obtain ⟨q, hqD, hkq, hqc⟩ := mem_pc.mp hpc
                rcases mem_insert.mp hqD with rfl | hq'
                · rcases (show ws k = x ∨ ws k = y by simpa using hkq) with h1 | h1
                  · exact (mem_sdiff.mp (hws_W k)).2 (h1 ▸ mem_insert_self _ _)
                  · exact hwy h1
                · exact hnot (mem_union_right _ (mem_pc.mpr ⟨q, (mem_erase.mp hq').2, hkq, hqc⟩))
            have hj_yD : is j ∈ used c D y := (mem_union.mp (no_add hD (fun F hF => hphi.symm ▸ hmin F hF) hywD ▸ mem_univ (is j))).resolve_right hj_not_wD
            have hj_yA : is j ∈ used c A y := by
              rcases mem_union.mp hj_yD with ht | hpc; · exact mem_union_left _ ht
              · obtain ⟨q, hqD, hyq, hqc⟩ := mem_pc.mp hpc
                rcases mem_insert.mp hqD with rfl | hq'
                · exfalso; exact hpcol (hqc ▸ (by rw [husedx]; fin_cases j <;> simp))
                · exact mem_union_right _ (mem_pc.mpr ⟨q, (mem_erase.mp hq').2, hyq, hqc⟩)
            exact mem_filter.mpr ⟨hyY, hj_yA⟩
          have hd_ES : Disjoint (nb E (ws k) ∩ Y) Sy := disjoint_left.mpr fun y h1 h2 => by
            obtain ⟨p, hp, hy⟩ := mem_biUnion.mp h2; have hpA := (mem_filter.mp (mem_filter.mp hp).1).1
            have hwy : ws k ≠ y := fun h => (mem_sdiff.mp (hws_W k)).2 (mem_insert_of_mem (h ▸ (mem_inter.mp h1).2))
            have heq : p.1 = {ws k, y} := by obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 p hpA).1) (mem_filter.mp hp).2.1; rw [hz, (show y = ws k ∨ y = z by simpa [hz] using (mem_inter.mp hy).1).resolve_left hwy.symm]
            exact (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h1).1)).2 (mem_image.mpr ⟨p, hpA, heq⟩)
          have hc' := card_le_card (union_subset hE_sub hSy_sub)
          rw [card_union_of_disjoint hd_ES, hcard_Sy] at hc'; have hnw := hnw_rr_le k; clear * - hc' hnw; omega
      · rw [add_zero]; exact (hnw_rr_le k).trans (card_le_card hE_sub)
    have hstep (k : Fin 5) (nv acc : Nat) (h1 : acc ≤ (Y.filter fun y => is j ∈ used c A y).card) (heq : nv = nvEOf k) :
        (if 0 < nv && !bit (uOf k) j.1 then max acc nv else acc) ≤ (Y.filter fun y => is j ∈ used c A y).card := by
      split_ifs with h
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; exact max_le h1 (heq ▸ hnv_cov k h.2)
      · exact h1
    unfold reqCNy
    exact hstep 4 (nvEOf 4) _ (hstep 3 (nvEOf 3) _ (hstep 2 (nvEOf 2) _ (hstep 1 (nvEOf 1) _ (hstep 0 (nvEOf 0) _ hrec_cov rfl) rfl) rfl) rfl) rfl
  let covY := (Y.filter fun y => is 0 ∈ used c A y).card + (Y.filter fun y => is 1 ∈ used c A y).card + (Y.filter fun y => is 2 ∈ used c A y).card
  let tcU0_Y := (Y.filter fun y => is 0 ∈ tc c y).card + (Y.filter fun y => is 1 ∈ tc c y).card + (Y.filter fun y => is 2 ∈ tc c y).card
  have hcovY_bounds :
      covBaseNy m0 m1 m2 bm (nvEOf 0) (nvEOf 1) (nvEOf 2) (nvEOf 3) (nvEOf 4) u0 u1 u2 u3 u4 ≤ covY ∧
      covY ≤ 18 - 2 * nY5 ∧ tcU0_Y ≤ covY := by
    have hcov_le : covBaseNy m0 m1 m2 bm (nvEOf 0) (nvEOf 1) (nvEOf 2) (nvEOf 3) (nvEOf 4) u0 u1 u2 u3 u4 ≤ covY := by
      unfold covBaseNy; dsimp only [covY]
      have c0 := max_le (hreq_le 0) (le_trans (by have h := htcU0_ge 0; exact h) (hcov_ge_tc 0))
      have c1 := max_le (hreq_le 1) (le_trans (by have h := htcU0_ge 1; exact h) (hcov_ge_tc 1))
      have c2' := max_le (hreq_le 2) (le_trans (by have h := htcU0_ge 2; exact h) (hcov_ge_tc 2))
      dsimp only [mOf, Fin.val_zero, Fin.val_one, Fin.val_two] at c0 c1 c2'; simp only [] at c0 c1 c2'; clear * - c0 c1 c2'; omega
    have hsum_eq : covY = ∑ y ∈ Y, (used c A y ∩ used c A x).card := by
      have h1 (y : V) : (used c A y ∩ used c A x).card = b2n (decide (is 0 ∈ used c A y)) + b2n (decide (is 1 ∈ used c A y)) + b2n (decide (is 2 ∈ used c A y)) := by
        have : used c A y ∩ used c A x = (used c A x).filter (fun col => col ∈ used c A y) := by ext col; simp [and_comm]
        rw [this, husedx, card_eq_sum_ones, sum_filter, sum_insert (by simp [his_inj.ne]), sum_pair (his_inj.ne (by decide))]
        rw [a0ny_ite_eq_b2n _ rfl, a0ny_ite_eq_b2n _ rfl, a0ny_ite_eq_b2n _ rfl]; exact (Nat.add_assoc _ _ _).symm
      rw [sum_congr rfl fun y _ => h1 y, sum_add_distrib, sum_add_distrib]
      have hc' (j : Fin 3) : ∑ y ∈ Y, b2n (decide (is j ∈ used c A y)) = (Y.filter fun y => is j ∈ used c A y).card := by
        rw [card_eq_sum_ones, sum_filter]; exact sum_congr rfl fun y _ => by simp [b2n]
      rw [hc' 0, hc' 1, hc' 2]
    have hcov_hi : covY ≤ 18 - 2 * nY5 := by
      rw [hsum_eq, ← union_sdiff_of_subset hY5_sub, sum_union disjoint_sdiff_self_right]
      have s1 : ∑ y ∈ Y5, (used c A y ∩ used c A x).card ≤ nY5 := by
        calc ∑ y ∈ Y5, (used c A y ∩ used c A x).card ≤ ∑ _y ∈ Y5, 1 := sum_le_sum fun y hy => (a0_y5_props hM hc hA hmin hrx hacx htdx hy).2.1
          _ = nY5 := by simp [nY5]
      have s2 : ∑ z ∈ Yrest, (used c A z ∩ used c A x).card ≤ 3 * (6 - nY5) := by
        calc ∑ z ∈ Yrest, (used c A z ∩ used c A x).card ≤ ∑ _z ∈ Yrest, 3 := sum_le_sum fun z _ => hux_card ▸ card_le_card inter_subset_right
          _ = 3 * (6 - nY5) := by rw [sum_const, smul_eq_mul, hYrest_card, mul_comm]
      change ∑ z ∈ Y \ Y5, (used c A z ∩ used c A x).card ≤ 3 * (6 - nY5) at s2; have hle3 := hY5_le3; change nY5 ≤ 3 at hle3; clear * - s1 s2 hle3; omega
    have htc_le : tcU0_Y ≤ covY := by have h0 := hcov_ge_tc 0; have h1 := hcov_ge_tc 1; have h2 := hcov_ge_tc 2; exact Nat.add_le_add (Nat.add_le_add h0 h1) h2
    exact ⟨hcov_le, hcov_hi, htc_le⟩
  let R0S := (Triples M).attach.filter fun b => c b ∉ used c A x
  let sumMtE :=
    min (4 - p0) ((11 - rr0 - qdW m0 m1 m2 0 - pop3 u0 - tdW m0 m1 m2 0 - p0) / 2) +
    min (4 - p1) ((11 - rr1 - qdW m0 m1 m2 1 - pop3 u1 - tdW m0 m1 m2 1 - p1) / 2) +
    min (4 - p2) ((11 - rr2 - qdW m0 m1 m2 2 - pop3 u2 - tdW m0 m1 m2 2 - p2) / 2) +
    min (4 - p3) ((11 - rr3 - 2 - qdW m0 m1 m2 3 - pop3 u3 - tdW m0 m1 m2 3 - p3) / 2) +
    min (4 - p4) ((11 - rr4 - 2 - qdW m0 m1 m2 4 - pop3 u4 - tdW m0 m1 m2 4 - p4) / 2)
  have hP_and_tbl := a0_ny23_P_and_tbl hDp hL hM hc hpos hA his_inj hYcard hF0_card hF0_sub_Y husedx
    hY5_ge2 hY5_le3 heAY_rng hcsz_bit hsum_W hAF_WY_card hused_F0_split (fun k => (hw_all k).2.2.2.2.2.2.2.2.2.2.2)
  have hY_mass := a0_ny23_Y_mass hL hM hA his_inj hE2 hYcard husedx hBs_c hS2 hBs_Y_ge hEY5R_sub_EY
  have hhb_raw : ((nb E (ws 0) ∩ Y).card + (nb E (ws 1) ∩ Y).card + (nb E (ws 2) ∩ Y).card + (nb E (ws 3) ∩ Y).card + (nb E (ws 4) ∩ Y).card) +
      2 * EY5R.card + tcU0_Y + covY ≤ 12 + P + 2 * eAY := by
    have hP15_hhb : P ≤ 15 := hP_and_tbl.1; have hR0Y_hhb : ∑ T ∈ R0S, (T.1 ∩ Y).card = 24 - P - 2 * eAY := hP_and_tbl.2.2.2.1; clear hP_and_tbl hY_mass hcovY_bounds hsAE_bound
    have hsum66 : ∑ y ∈ Y, (rdeg M A y + (used c A y).card + td M y) ≤ 66 := by
      calc ∑ y ∈ Y, (rdeg M A y + (used c A y).card + td M y) = ∑ y ∈ Y, (pd M y + 2 * td M y) := sum_congr rfl fun y _ => by
            have := residual_split hA y; have := used_card hc hA y; omega
        _ ≤ ∑ _y ∈ Y, 11 := sum_le_sum fun y _ => d_bound hM y
        _ = 66 := by simp [hYcard]
    rw [sum_add_distrib, sum_add_distrib] at hsum66
    have husedY : ∑ y ∈ Y, (used c A y).card = 24 + covY := by
      have h1 (y : V) (hy : y ∈ Y) : (used c A y).card = 4 + b2n (decide (is 0 ∈ used c A y)) + b2n (decide (is 1 ∈ used c A y)) + b2n (decide (is 2 ∈ used c A y)) := by
        have hsp := card_sdiff_add_card_inter (used c A y) (used c A x)
        have hF : (used c A y \ used c A x).card = 4 := by
          have : used c A y \ used c A x = F0 := by ext col; simp only [F0, mem_sdiff, mem_univ, true_and]; exact ⟨And.right, fun h => ⟨hF0_sub_Y y hy (mem_sdiff.mpr ⟨mem_univ col, h⟩), h⟩⟩
          rw [this, hF0_card]
        have hU : (used c A y ∩ used c A x).card = b2n (decide (is 0 ∈ used c A y)) + b2n (decide (is 1 ∈ used c A y)) + b2n (decide (is 2 ∈ used c A y)) := by
          have : used c A y ∩ used c A x = (used c A x).filter (fun col => col ∈ used c A y) := by ext col; simp [and_comm]
          rw [this, husedx, card_eq_sum_ones, sum_filter, sum_insert (by simp [his_inj.ne]), sum_pair (his_inj.ne (by decide))]
          simp only [b2n, decide_eq_true_eq]; omega
        omega
      rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, hYcard]
      have hc' (j : Fin 3) : ∑ y ∈ Y, b2n (decide (is j ∈ used c A y)) = (Y.filter fun y => is j ∈ used c A y).card := by
        rw [card_eq_sum_ones, sum_filter]; exact sum_congr rfl fun y _ => by simp [b2n]
      rw [hc' 0, hc' 1, hc' 2]; have hcv : covY = (Y.filter fun y => is 0 ∈ used c A y).card + (Y.filter fun y => is 1 ∈ used c A y).card + (Y.filter fun y => is 2 ∈ used c A y).card := rfl; rw [hcv]; clear * -; omega
    have htdY : ∑ y ∈ Y, td M y = (24 - P - 2 * eAY) + tcU0_Y := by
      have h1 (y : V) : td M y = (tc c y \ used c A x).card + b2n (decide (is 0 ∈ tc c y)) + b2n (decide (is 1 ∈ tc c y)) + b2n (decide (is 2 ∈ tc c y)) := by
        have htc_card : (tc c y).card = td M y := by
          rw [← ti_card]; unfold tc; exact card_image_of_injOn fun a ha b hb he => by
            by_contra hn; exact hc a b hn ⟨y, mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩⟩ he
        have hsp := card_sdiff_add_card_inter (tc c y) (used c A x)
        have hU : (tc c y ∩ used c A x).card = b2n (decide (is 0 ∈ tc c y)) + b2n (decide (is 1 ∈ tc c y)) + b2n (decide (is 2 ∈ tc c y)) := by
          have : tc c y ∩ used c A x = (used c A x).filter (fun col => col ∈ tc c y) := by ext col; simp [and_comm]
          rw [this, husedx, card_eq_sum_ones, sum_filter, sum_insert (by simp [his_inj.ne]), sum_pair (his_inj.ne (by decide))]
          simp only [b2n, decide_eq_true_eq]; omega
        omega
      rw [sum_congr rfl fun y _ => h1 y, sum_add_distrib, sum_add_distrib, sum_add_distrib]
      have hc' (j : Fin 3) : ∑ y ∈ Y, b2n (decide (is j ∈ tc c y)) = (Y.filter fun y => is j ∈ tc c y).card := by
        rw [card_eq_sum_ones, sum_filter]; exact sum_congr rfl fun y _ => by simp [b2n]
      have hF0_td : ∑ T ∈ R0S, (T.1 ∩ Y).card = ∑ y ∈ Y, (tc c y \ used c A x).card := by
        rw [sum_inter_incidence R0S Subtype.val Y]
        refine sum_congr rfl fun y _ => ?_
        refine card_bij (fun T _ => c T) ?_ ?_ ?_
        · intro T hT; obtain ⟨hTR, hyT⟩ := mem_filter.mp hT
          exact mem_sdiff.mpr ⟨mem_tc.mpr ⟨T, hyT, rfl⟩, (mem_filter.mp hTR).2⟩
        · intro a ha b hb heq; by_contra hne
          exact hc a b hne ⟨y, mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩⟩ heq
        · intro col hcol; obtain ⟨htc, hnot⟩ := mem_sdiff.mp hcol; obtain ⟨T, hyT, rfl⟩ := mem_tc.mp htc
          exact ⟨T, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_attach _ _, hnot⟩, hyT⟩, rfl⟩
      rw [hc' 0, hc' 1, hc' 2, ← hF0_td, hR0Y_hhb]; have htc : tcU0_Y = (Y.filter fun y => is 0 ∈ tc c y).card + (Y.filter fun y => is 1 ∈ tc c y).card + (Y.filter fun y => is 2 ∈ tc c y).card := rfl; rw [htc]; clear * -; omega
    have hfin : ∀ (sRd sU sTd eRYW e5R tcU cov p eA : Nat),
        sRd + sU + sTd ≤ 66 → 6 + eRYW + 2 * e5R ≤ sRd → sU = 24 + cov →
        sTd = (24 - p - 2 * eA) + tcU → p + 2 * eA ≤ 24 →
        eRYW + 2 * e5R + tcU + cov ≤ 12 + p + 2 * eA := by
      clear * -; intro _ _ _ _ _ _ _ _ _ _ _ _ _ _; omega
    have h24 : P + 2 * eAY ≤ 24 := by
      have hp15 := hP15_hhb
      have he3 : eAY ≤ 3 := by
        have h := heAY_rng.2; change eAY ≤ c2 nY5 at h; change 2 ≤ nY5 at hY5_ge2; change nY5 ≤ 3 at hY5_le3
        rcases (show nY5 = 2 ∨ nY5 = 3 by clear * - hY5_ge2 hY5_le3; omega) with h2 | h3
        · rw [h2] at h; unfold c2 at h; clear * - h; omega
        · rw [h3] at h; unfold c2 at h; clear * - h; omega
      clear * - hp15 he3; omega
    exact hfin _ _ _ _ EY5R.card tcU0_Y covY P eAY hsum66 hsum_rdegY husedY htdY h24
  have hsp_raw :
      15 + pd M (ws 0) + pd M (ws 1) + pd M (ws 2) + pd M (ws 3) + pd M (ws 4) +
      ((rr0 - degW ew 0) + (rr1 - degW ew 1) + (rr2 - degW ew 2) + (rr3 - degW ew 3) + (rr4 - degW ew 4)) +
      2 * ndE + (∑ y ∈ Y, ac A y) + 6 * (Triples M).card ≤ 120 ∧
      15 + pd M (ws 0) + pd M (ws 1) + pd M (ws 2) + pd M (ws 3) + pd M (ws 4) +
      ((rr0 - degW ew 0) + (rr1 - degW ew 1) + (rr2 - degW ew 2) + (rr3 - degW ew 3) + (rr4 - degW ew 4)) +
      2 * ndE + (∑ y ∈ Y, ac A y) ≤ 72 := by
    clear hP_and_tbl hY_mass hcovY_bounds hsAE_bound hhb_raw
    have hpd72 := sum_pd_le_72 hL hM
    have hpdx : pd M x = 9 := by have := residual_split hA x; omega
    have hd : Disjoint (insert x Y) W := disjoint_sdiff_self_right
    have hu : insert x Y ∪ W = univ := by ext v; simp only [W, mem_union, mem_sdiff, mem_univ, true_and]; exact iff_true_intro (Classical.em _)
    have hpd_tot : ∑ v : V, pd M v = 9 + (∑ y ∈ Y, pd M y) + (pd M (ws 0) + pd M (ws 1) + pd M (ws 2) + pd M (ws 3) + pd M (ws 4)) := by
      rw [← hu, sum_union hd, sum_insert hxY, hsum_W, hpdx]
    have hpdY : ∑ y ∈ Y, pd M y = (∑ y ∈ Y, rdeg M A y) + ∑ y ∈ Y, ac A y := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun y _ => (residual_split hA y).symm
    have hnw_sum : (rr0 - degW ew 0) + (rr1 - degW ew 1) + (rr2 - degW ew 2) + (rr3 - degW ew 3) + (rr4 - degW ew 4) ≤
        (nb E (ws 0) ∩ Y).card + (nb E (ws 1) ∩ Y).card + (nb E (ws 2) ∩ Y).card + (nb E (ws 3) ∩ Y).card + (nb E (ws 4) ∩ Y).card :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hnw_rr_le 0) (hnw_rr_le 1)) (hnw_rr_le 2)) (hnw_rr_le 3)) (hnw_rr_le 4)
    have hfin : ∀ (sPd sPdY sRdY sAcY p0 p1 p2 p3 p4 nwE nwY nd e5R mT : Nat),
        sPd + 6 * mT ≤ 120 → sPd ≤ 72 → sPd = 9 + sPdY + (p0 + p1 + p2 + p3 + p4) →
        sPdY = sRdY + sAcY → 6 + nwY + 2 * e5R ≤ sRdY → nwE ≤ nwY → nd ≤ e5R →
        15 + p0 + p1 + p2 + p3 + p4 + nwE + 2 * nd + sAcY + 6 * mT ≤ 120 ∧
        15 + p0 + p1 + p2 + p3 + p4 + nwE + 2 * nd + sAcY ≤ 72 := by
      clear * -; intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; exact ⟨by omega, by omega⟩
    exact hfin _ _ _ _ _ _ _ _ _ _ _ ndE EY5R.card (Triples M).card
      h120 hpd72 hpd_tot hpdY hsum_rdegY hnw_sum hndE_le.1
  have hru_raw :
      39 + covY + (rr0 + (used c A (ws 0)).card + (rr0 - degW ew 0)) +
      (rr1 + (used c A (ws 1)).card + (rr1 - degW ew 1)) +
      (rr2 + (used c A (ws 2)).card + (rr2 - degW ew 2)) +
      (rr3 + (used c A (ws 3)).card + (rr3 - degW ew 3)) +
      (rr4 + (used c A (ws 4)).card + (rr4 - degW ew 4)) + 2 * ndE ≤ 100 := by
    clear hP_and_tbl hY_mass hcovY_bounds hsAE_bound hhb_raw hsp_raw
    have h100 := sum_rdeg_add_used_le_100 hL hM hc hA
    have hd : Disjoint (insert x Y) W := disjoint_sdiff_self_right
    have hu : insert x Y ∪ W = univ := by ext v; simp only [W, mem_union, mem_sdiff, mem_univ, true_and]; exact iff_true_intro (Classical.em _)
    have hrtot : ∑ v : V, rdeg M A v = 6 + (∑ y ∈ Y, rdeg M A y) + (rdeg M A (ws 0) + rdeg M A (ws 1) + rdeg M A (ws 2) + rdeg M A (ws 3) + rdeg M A (ws 4)) := by
      rw [← hu, sum_union hd, sum_insert hxY, hsum_W, hrx]
    have hutot : ∑ v : V, (used c A v).card = 3 + (∑ y ∈ Y, (used c A y).card) +
        ((used c A (ws 0)).card + (used c A (ws 1)).card + (used c A (ws 2)).card + (used c A (ws 3)).card + (used c A (ws 4)).card) := by
      rw [← hu, sum_union hd, sum_insert hxY, hsum_W, hux_card]
    have husedY : ∑ y ∈ Y, (used c A y).card = 24 + covY := by
      have h1 (y : V) (hy : y ∈ Y) : (used c A y).card = 4 + b2n (decide (is 0 ∈ used c A y)) + b2n (decide (is 1 ∈ used c A y)) + b2n (decide (is 2 ∈ used c A y)) := by
        have hsp := card_sdiff_add_card_inter (used c A y) (used c A x)
        have hF : (used c A y \ used c A x).card = 4 := by
          have : used c A y \ used c A x = F0 := by ext col; simp only [F0, mem_sdiff, mem_univ, true_and]; exact ⟨And.right, fun h => ⟨hF0_sub_Y y hy (mem_sdiff.mpr ⟨mem_univ col, h⟩), h⟩⟩
          rw [this, hF0_card]
        have hU : (used c A y ∩ used c A x).card = b2n (decide (is 0 ∈ used c A y)) + b2n (decide (is 1 ∈ used c A y)) + b2n (decide (is 2 ∈ used c A y)) := by
          have : used c A y ∩ used c A x = (used c A x).filter (fun col => col ∈ used c A y) := by ext col; simp [and_comm]
          rw [this, husedx, card_eq_sum_ones, sum_filter, sum_insert (by simp [his_inj.ne]), sum_pair (his_inj.ne (by decide))]
          simp only [b2n, decide_eq_true_eq]; omega
        omega
      rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, hYcard]
      have hc' (j : Fin 3) : ∑ y ∈ Y, b2n (decide (is j ∈ used c A y)) = (Y.filter fun y => is j ∈ used c A y).card := by
        rw [card_eq_sum_ones, sum_filter]; exact sum_congr rfl fun y _ => by simp [b2n]
      rw [hc' 0, hc' 1, hc' 2]; have hcv : covY = (Y.filter fun y => is 0 ∈ used c A y).card + (Y.filter fun y => is 1 ∈ used c A y).card + (Y.filter fun y => is 2 ∈ used c A y).card := rfl; rw [hcv]; clear * -; omega
    have hfin : ∀ (sR sU sRdY sUY cov r0 r1 r2 r3 r4 rr0' rr1' rr2' rr3' rr4' u0' u1' u2' u3' u4' nw0 nw1 nw2 nw3 nw4 nwY nd e5R : Nat),
        sR + sU ≤ 100 → sR = 6 + sRdY + (r0 + r1 + r2 + r3 + r4) → sU = 3 + sUY + (u0' + u1' + u2' + u3' + u4') →
        sUY = 24 + cov → 6 + nwY + 2 * e5R ≤ sRdY →
        rr0' ≤ r0 → rr1' ≤ r1 → rr2' ≤ r2 → rr3' ≤ r3 → rr4' ≤ r4 →
        nw0 + nw1 + nw2 + nw3 + nw4 ≤ nwY → nd ≤ e5R →
        39 + cov + (rr0' + u0' + nw0) + (rr1' + u1' + nw1) + (rr2' + u2' + nw2) + (rr3' + u3' + nw3) + (rr4' + u4' + nw4) + 2 * nd ≤ 100 := by
      clear * -; intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; omega
    have hnw_sum : (rr0 - degW ew 0) + (rr1 - degW ew 1) + (rr2 - degW ew 2) + (rr3 - degW ew 3) + (rr4 - degW ew 4) ≤
        (nb E (ws 0) ∩ Y).card + (nb E (ws 1) ∩ Y).card + (nb E (ws 2) ∩ Y).card + (nb E (ws 3) ∩ Y).card + (nb E (ws 4) ∩ Y).card :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hnw_rr_le 0) (hnw_rr_le 1)) (hnw_rr_le 2)) (hnw_rr_le 3)) (hnw_rr_le 4)
    exact hfin _ _ _ _ covY _ _ _ _ _ rr0 rr1 rr2 rr3 rr4 _ _ _ _ _ _ _ _ _ _ _ ndE EY5R.card
      h100 hrtot hutot husedY hsum_rdegY (hrr_le_rdeg 0).2 (hrr_le_rdeg 1).2 (hrr_le_rdeg 2).2 (hrr_le_rdeg 3).2 (hrr_le_rdeg 4).2 hnw_sum hndE_le.1
  have w0 := hw_all 0; have w1 := hw_all 1; have w2 := hw_all 2; have w3 := hw_all 3; have w4 := hw_all 4
  have hsumAcY_le : max (P + 2 * eAY) ((if bm == 0 then 2 else 4) * nY5 + 2 * mzE + ndE) ≤ ∑ y ∈ Y, ac A y :=
    max_le (by clear * - hsum_acY_exact; omega) hsum_acY_struct
  have hpr_k (k : Fin 5) : degW ew k.1 ≤ rOf k ∧ (0 < pOf k → rrOf k = rOf k) ∧ (pOf k = 0 → rOf k = degW ew k.1) := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [rOf]; split_ifs
      · have h := hnb_split k; clear * - h; omega
      · exact le_rfl
    · intro hp; dsimp only [rOf, rrOf]; rw [if_pos hp, if_pos hp]
    · intro hp0; dsimp only [rOf]; rw [if_neg (by clear * - hp0; omega)]
  have hpr0 := hpr_k 0; have hpr1 := hpr_k 1; have hpr2 := hpr_k 2; have hpr3 := hpr_k 3; have hpr4 := hpr_k 4
  have hpd_w (k : Fin 5) : rrOf k + ac A (ws k) ≤ pd M (ws k) :=
    (Nat.add_le_add_right (hrr_le_rdeg k).2 (ac A (ws k))).trans (residual_split hA (ws k)).le
  have hpd0' := hpd_w 0; have hpd1' := hpd_w 1; have hpd2' := hpd_w 2; have hpd3' := hpd_w 3; have hpd4' := hpd_w 4
  have hnw0' := hnw_rr_le 0; have hnw1' := hnw_rr_le 1; have hnw2' := hnw_rr_le 2; have hnw3' := hnw_rr_le 3; have hnw4' := hnw_rr_le 4
  have hu0' : u0 ≤ 7 ∧ sub3 (buW m0 m1 m2 0) u0 = true := ⟨hu_le 0, hsub_bu 0⟩
  have hu1' : u1 ≤ 7 ∧ sub3 (buW m0 m1 m2 1) u1 = true := ⟨hu_le 1, hsub_bu 1⟩
  have hu2' : u2 ≤ 7 ∧ sub3 (buW m0 m1 m2 2) u2 = true := ⟨hu_le 2, hsub_bu 2⟩
  have hu3' : u3 ≤ 7 ∧ sub3 (buW m0 m1 m2 3) u3 = true := ⟨hu_le 3, hsub_bu 3⟩
  have hu4' : u4 ≤ 7 ∧ sub3 (buW m0 m1 m2 4) u4 = true := ⟨hu_le 4, hsub_bu 4⟩
  have he01' := hedge_W 0 1 (by decide); have he02' := hedge_W 0 2 (by decide); have he12' := hedge_W 1 2 (by decide)
  have he03' := hedge_W 0 3 (by decide); have he13' := hedge_W 1 3 (by decide); have he23' := hedge_W 2 3 (by decide)
  have he04' := hedge_W 0 4 (by decide); have he14' := hedge_W 1 4 (by decide); have he24' := hedge_W 2 4 (by decide)
  have g0 := htcU0_ge 0; have g1 := htcU0_ge 1; have g2 := htcU0_ge 2
  have hR0_4 := hP_and_tbl.2.1
  have hR0_M := hP_and_tbl.2.2.1
  have h3R0 := hP_and_tbl.2.2.2.2.1
  have htbl_f := hP_and_tbl.2.2.2.2.2
  have hP15_0 := hP_and_tbl.1
  have hP15_fin : p0 + p1 + p2 + p3 + p4 ≤ 15 := hP15_0
  have hnd_def : ndE = 4 * nY5 - nyRy5E ew bm nY5 u0 u1 u2 u3 u4 rr0 rr1 rr2 rr3 rr4 := rfl
  have hcov_fin : nyCovE m0 m1 m2 ew bm p0 p1 p2 p3 p4 u0 u1 u2 u3 u4 rr0 rr1 rr2 rr3 rr4 ≤ covY ∧ covY ≤ 18 - 2 * nY5 ∧ tcU0_Y ≤ covY := by
    unfold nyCovE; exact hcovY_bounds
  have hsAE_fin : AU0_WY.card ≤ nySAE m0 m1 m2 ew p0 p1 p2 p3 p4 u0 u1 u2 u3 u4 rr0 rr1 rr2 rr3 rr4 := by
    unfold nySAE; exact hsAE_bound
  have hYm_fin : (c2 (3 - pop5 m0) + c2 (3 - pop5 m1) + c2 (3 - pop5 m2)) +
      nyC2Ex m0 m1 m2 csz2 badE p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 +
      EY5R.card + eAY + (∑ T ∈ R0S, (T.1 ∩ Y).card.choose 2) + AU0_YY.card ≤ 15 := by
    unfold nyC2Ex nyT2; exact hY_mass
  have htc_ge_sum : (3 - pop5 m0) + (3 - pop5 m1) + (3 - pop5 m2) +
      nyT2Sum m0 m1 m2 csz2 badE p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 ≤ tcU0_Y := by
    have h1 := Nat.add_le_add (Nat.add_le_add g0 g1) g2
    have hr11_0 : r11Of 0 = 11 - r0 - qdW m0 m1 m2 0 - pop3 u0 - tdW m0 m1 m2 0 - p0 := by
      change 11 - r0 - 0 - qdW m0 m1 m2 0 - pop3 u0 - tdW m0 m1 m2 0 - p0 = _; rw [Nat.sub_zero]
    have hr11_1 : r11Of 1 = 11 - r1 - qdW m0 m1 m2 1 - pop3 u1 - tdW m0 m1 m2 1 - p1 := by
      change 11 - r1 - 0 - qdW m0 m1 m2 1 - pop3 u1 - tdW m0 m1 m2 1 - p1 = _; rw [Nat.sub_zero]
    have hr11_2 : r11Of 2 = 11 - r2 - qdW m0 m1 m2 2 - pop3 u2 - tdW m0 m1 m2 2 - p2 := by
      change 11 - r2 - 0 - qdW m0 m1 m2 2 - pop3 u2 - tdW m0 m1 m2 2 - p2 = _; rw [Nat.sub_zero]
    have hr11_3 : r11Of 3 = 11 - r3 - 2 - qdW m0 m1 m2 3 - pop3 u3 - tdW m0 m1 m2 3 - p3 := rfl
    have hr11_4 : r11Of 4 = 11 - r4 - 2 - qdW m0 m1 m2 4 - pop3 u4 - tdW m0 m1 m2 4 - p4 := rfl
    change ((3 - pop5 m0) + t2MinNy m0 m1 m2 csz2 badE u0 u1 u2 u3 u4 (decide (1 ≤ r11Of 0)) (decide (1 ≤ r11Of 1)) (decide (1 ≤ r11Of 2)) (decide (1 ≤ r11Of 3)) (decide (1 ≤ r11Of 4)) 0) +
        ((3 - pop5 m1) + t2MinNy m0 m1 m2 csz2 badE u0 u1 u2 u3 u4 (decide (1 ≤ r11Of 0)) (decide (1 ≤ r11Of 1)) (decide (1 ≤ r11Of 2)) (decide (1 ≤ r11Of 3)) (decide (1 ≤ r11Of 4)) 1) +
        ((3 - pop5 m2) + t2MinNy m0 m1 m2 csz2 badE u0 u1 u2 u3 u4 (decide (1 ≤ r11Of 0)) (decide (1 ≤ r11Of 1)) (decide (1 ≤ r11Of 2)) (decide (1 ≤ r11Of 3)) (decide (1 ≤ r11Of 4)) 2) ≤ tcU0_Y at h1
    rw [hr11_0, hr11_1, hr11_2, hr11_3, hr11_4] at h1
    unfold nyT2Sum nyT2; clear * - h1; omega
  have hw0_11 : rr0 + qdW m0 m1 m2 0 + pop3 u0 + tdW m0 m1 m2 0 + p0 ≤ 11 := by have h := w0.2.2.2.2.2.2.2.2.2.2.2; change rr0 + 0 + qdW m0 m1 m2 0 + pop3 u0 + tdW m0 m1 m2 0 + p0 + 2 * (tc c (ws 0) \ used c A x).card ≤ 11 at h; clear * - h; omega
  have hw1_11 : rr1 + qdW m0 m1 m2 1 + pop3 u1 + tdW m0 m1 m2 1 + p1 ≤ 11 := by have h := w1.2.2.2.2.2.2.2.2.2.2.2; change rr1 + 0 + qdW m0 m1 m2 1 + pop3 u1 + tdW m0 m1 m2 1 + p1 + 2 * (tc c (ws 1) \ used c A x).card ≤ 11 at h; clear * - h; omega
  have hw2_11 : rr2 + qdW m0 m1 m2 2 + pop3 u2 + tdW m0 m1 m2 2 + p2 ≤ 11 := by have h := w2.2.2.2.2.2.2.2.2.2.2.2; change rr2 + 0 + qdW m0 m1 m2 2 + pop3 u2 + tdW m0 m1 m2 2 + p2 + 2 * (tc c (ws 2) \ used c A x).card ≤ 11 at h; clear * - h; omega
  have hw3_11 : rr3 + 2 + qdW m0 m1 m2 3 + pop3 u3 + tdW m0 m1 m2 3 + p3 ≤ 11 := by have h := w3.2.2.2.2.2.2.2.2.2.2.2; change rr3 + 2 + qdW m0 m1 m2 3 + pop3 u3 + tdW m0 m1 m2 3 + p3 + 2 * (tc c (ws 3) \ used c A x).card ≤ 11 at h; clear * - h; omega
  have hw4_11 : rr4 + 2 + qdW m0 m1 m2 4 + pop3 u4 + tdW m0 m1 m2 4 + p4 ≤ 11 := by have h := w4.2.2.2.2.2.2.2.2.2.2.2; change rr4 + 2 + qdW m0 m1 m2 4 + pop3 u4 + tdW m0 m1 m2 4 + p4 + 2 * (tc c (ws 4) \ used c A x).card ≤ 11 at h; clear * - h; omega
  have hw0_ok := And.intro w0.2.2.2.2.1 (And.intro w0.2.2.2.2.2.1 (And.intro w0.2.2.2.2.2.2.1 (And.intro w0.2.2.2.2.2.2.2.1 (And.intro w0.2.2.2.2.2.2.2.2.1 (And.intro w0.2.2.2.2.2.2.2.2.2.1 (And.intro w0.2.2.2.2.2.2.2.2.2.2.1 hw0_11))))))
  have hw1_ok := And.intro w1.2.2.2.2.1 (And.intro w1.2.2.2.2.2.1 (And.intro w1.2.2.2.2.2.2.1 (And.intro w1.2.2.2.2.2.2.2.1 (And.intro w1.2.2.2.2.2.2.2.2.1 (And.intro w1.2.2.2.2.2.2.2.2.2.1 (And.intro w1.2.2.2.2.2.2.2.2.2.2.1 hw1_11))))))
  have hw2_ok := And.intro w2.2.2.2.2.1 (And.intro w2.2.2.2.2.2.1 (And.intro w2.2.2.2.2.2.2.1 (And.intro w2.2.2.2.2.2.2.2.1 (And.intro w2.2.2.2.2.2.2.2.2.1 (And.intro w2.2.2.2.2.2.2.2.2.2.1 (And.intro w2.2.2.2.2.2.2.2.2.2.2.1 hw2_11))))))
  have hw3_ok : (let cap := capW (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3); let fA := pop3 (diff3 (diff3 u3 (buW m0 m1 m2 3)) csz2); let ma := cap - rr3; let na := max (p3 + fA) (2 * (pop3 u3 + p3) + rr3 + 2 + qdW m0 m1 m2 3 - 11); let uh := min 7 (min (4 + pop3 u3) ((11 - rr3 - 2 - qdW m0 m1 m2 3 + ma) / 2)); rr3 + p3 ≤ cap ∧ (rr3 - degW ew 3) + p3 ≤ 6 ∧ na ≤ ac A (ws 3) ∧ ac A (ws 3) ≤ ma ∧ pop3 u3 + p3 ≤ (used c A (ws 3)).card ∧ (used c A (ws 3)).card ≤ uh ∧ uh ≤ uhOf0 (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) r3 ∧ rr3 + 2 + qdW m0 m1 m2 3 + pop3 u3 + tdW m0 m1 m2 3 + p3 ≤ 11) := by
    have h1 : rr3 + 0 + p3 ≤ capW (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) := w3.2.2.2.2.1
    have h2 := w3.2.2.2.2.2.1
    have h3 : max (0 + p3 + pop3 (diff3 (diff3 u3 (buW m0 m1 m2 3)) csz2)) (2 * (pop3 u3 + max 0 p3) + rr3 + 2 + qdW m0 m1 m2 3 - 11) ≤ ac A (ws 3) := w3.2.2.2.2.2.2.1
    rw [Nat.zero_add, Nat.max_eq_right (Nat.zero_le p3)] at h3
    have h4 := w3.2.2.2.2.2.2.2.1
    have h5 : pop3 u3 + max 0 p3 ≤ (used c A (ws 3)).card := w3.2.2.2.2.2.2.2.2.1
    rw [Nat.max_eq_right (Nat.zero_le p3)] at h5
    have h6 := w3.2.2.2.2.2.2.2.2.2.1
    have h7 := w3.2.2.2.2.2.2.2.2.2.2.1
    exact ⟨by clear * - h1; omega, h2, h3, h4, h5, h6, h7, hw3_11⟩
  have hw4_ok : (let cap := capW (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4); let fA := pop3 (diff3 (diff3 u4 (buW m0 m1 m2 4)) csz2); let ma := cap - rr4; let na := max (p4 + fA) (2 * (pop3 u4 + p4) + rr4 + 2 + qdW m0 m1 m2 4 - 11); let uh := min 7 (min (4 + pop3 u4) ((11 - rr4 - 2 - qdW m0 m1 m2 4 + ma) / 2)); rr4 + p4 ≤ cap ∧ (rr4 - degW ew 4) + p4 ≤ 6 ∧ na ≤ ac A (ws 4) ∧ ac A (ws 4) ≤ ma ∧ pop3 u4 + p4 ≤ (used c A (ws 4)).card ∧ (used c A (ws 4)).card ≤ uh ∧ uh ≤ uhOf0 (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) r4 ∧ rr4 + 2 + qdW m0 m1 m2 4 + pop3 u4 + tdW m0 m1 m2 4 + p4 ≤ 11) := by
    have h1 : rr4 + 0 + p4 ≤ capW (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) := w4.2.2.2.2.1
    have h2 := w4.2.2.2.2.2.1
    have h3 : max (0 + p4 + pop3 (diff3 (diff3 u4 (buW m0 m1 m2 4)) csz2)) (2 * (pop3 u4 + max 0 p4) + rr4 + 2 + qdW m0 m1 m2 4 - 11) ≤ ac A (ws 4) := w4.2.2.2.2.2.2.1
    rw [Nat.zero_add, Nat.max_eq_right (Nat.zero_le p4)] at h3
    have h4 := w4.2.2.2.2.2.2.2.1
    have h5 : pop3 u4 + max 0 p4 ≤ (used c A (ws 4)).card := w4.2.2.2.2.2.2.2.2.1
    rw [Nat.max_eq_right (Nat.zero_le p4)] at h5
    have h6 := w4.2.2.2.2.2.2.2.2.2.1
    have h7 := w4.2.2.2.2.2.2.2.2.2.2.1
    exact ⟨by clear * - h1; omega, h2, h3, h4, h5, h6, h7, hw4_11⟩
  have hv3' : validNyW (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) (buW m0 m1 m2 3) (degW ew 3) 0 0 p3 r3 = true := w3.2.2.1
  have hv4' : validNyW (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) (buW m0 m1 m2 4) (degW ew 4) 0 0 p4 r4 = true := w4.2.2.1
  have hrr3' := w3.2.2.2.1; have hrr4' := w4.2.2.2.1
  have hsumAcY_ex : ∑ y ∈ Y, ac A y = (p0 + p1 + p2 + p3 + p4) + 2 * eAY + AU0_WY.card + 2 * AU0_YY.card := hsum_acY_exact
  have hsumAcY_l : max ((p0 + p1 + p2 + p3 + p4) + 2 * eAY) ((if bm == 0 then 2 else 4) * nY5 + 2 * ((ndE + 2) / 3) + ndE) ≤ ∑ y ∈ Y, ac A y := hsumAcY_le
  clear_value ndE
  exact a0_ny23_finish hSound hDp hTp
    (m0 := m0) (m1 := m1) (m2 := m2) (ew := ew) (forbE := forbE) (badE := badE) (bm := bm) (bi := bi)
    (p0 := p0) (p1 := p1) (p2 := p2) (p3 := p3) (p4 := p4)
    (r0 := r0) (r1 := r1) (r2 := r2) (r3 := r3) (r4 := r4)
    (rr0 := rr0) (rr1 := rr1) (rr2 := rr2) (rr3 := rr3) (rr4 := rr4)
    (csz2 := csz2) (u0 := u0) (u1 := u1) (u2 := u2) (u3 := u3) (u4 := u4)
    (nY5 := nY5) (eAY := eAY) (ndE := ndE) (EY5R_card := EY5R.card)
    (covY := covY) (tcU0_Y := tcU0_Y)
    (R0S_card := R0S.card) (R0S_c2 := ∑ T ∈ R0S, (T.1 ∩ Y).card.choose 2) (M_card := (Triples M).card)
    (AU0_WY_card := AU0_WY.card) (AU0_YY_card := AU0_YY.card) (sumAcY := ∑ y ∈ Y, ac A y)
    (pdW := fun k => pd M (ws k)) (nbW := fun k => (nb E (ws k) ∩ Y).card)
    (uCard := fun k => (used c A (ws k)).card) (acW := fun k => ac A (ws k))
    hforbE_def hbadE_def hbm_eq.symm hfalse hew_props.1 hdisj_forb hbi
    hcsz_le7 ⟨hY5_ge2, hY5_le3⟩ heAY_rng hT12 hP15_fin
    hpr0 hpr1 hpr2 hpr3 hpr4
    hu0' hu1' hu2' hu3' hu4'
    w0.1 w1.1 w2.1 w3.1 w4.1
    w0.2.1 w1.2.1 w2.2.1 w3.2.1 w4.2.1
    w0.2.2.1 w1.2.2.1 w2.2.2.1 hv3' hv4'
    w0.2.2.2.1 w1.2.2.2.1 w2.2.2.2.1 hrr3' hrr4'
    hw0_ok hw1_ok hw2_ok hw3_ok hw4_ok
    he01' he02' he12' he03' he13' he23' he04' he14' he24'
    hpd0' hpd1' hpd2' hpd3' hpd4'
    hnw0' hnw1' hnw2' hnw3' hnw4'
    hnd_def hndE_le hcov_fin htc_ge_sum hsumAcY_ex hsumAcY_l hsAE_fin
    hR0_4 hR0_M h3R0 htbl_f
    hYm_fin hhb_raw hsp_raw hru_raw
end E19H4Absorb7Pd9H2_H2

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro hSound hDp hTr hTp L M hL hM c hc hpos hr6 A hA hmin x hrx hac htd hY5_2 hY5_3
  by_contra hno
  have hG1 : G1 := List.all_eq_true.mpr fun t ht => (by cases hc : checkTripleNy t.1 t.2.1 t.2.2 with | false => rfl | true => exact absurd ⟨t, Or.inl ht, hc⟩ hno)
  have hG2 : G2 := List.all_eq_true.mpr fun t ht => (by cases hc : checkTripleNy t.1 t.2.1 t.2.2 with | false => rfl | true => exact absurd ⟨t, Or.inr (Or.inl ht), hc⟩ hno)
  have hG3 : G3 := List.all_eq_true.mpr fun t ht => (by cases hc : checkTripleNy t.1 t.2.1 t.2.2 with | false => rfl | true => exact absurd ⟨t, Or.inr (Or.inr (Or.inl ht)), hc⟩ hno)
  have hG4 : G4 := List.all_eq_true.mpr fun t ht => (by cases hc : checkTripleNy t.1 t.2.1 t.2.2 with | false => rfl | true => exact absurd ⟨t, Or.inr (Or.inr (Or.inr ht)), hc⟩ hno)
  exact E19H4Absorb7Pd9H2_H2.a0_ny23_main hSound hDp hTr hTp hG1 hG2 hG3 hG4 hL hM hc hpos hr6 hA hmin hrx hac htd hY5_2 hY5_3
