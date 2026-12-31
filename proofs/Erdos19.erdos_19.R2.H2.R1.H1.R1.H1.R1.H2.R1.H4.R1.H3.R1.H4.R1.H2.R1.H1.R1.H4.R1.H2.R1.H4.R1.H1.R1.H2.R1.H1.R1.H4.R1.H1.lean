import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1
open private A0E0Decide.CheckLeafE0Sound A0E0Decide.CheckTripleE0Sound A0E0Decide.E0Sound from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1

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

private lemma anyRange_eq_true {lo hi x : Nat} {f : Nat → Bool}
    (hlo : lo ≤ x) (hhi : x ≤ hi) (hx : f x = true) :
    anyRange lo hi f = true := by
  unfold anyRange; rw [if_pos (by omega)]
  exact anyUp_eq_true hlo (by omega) hx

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

private theorem afT {f : Bool → Bool} (h0 : f false = false) : anyF true f = false := h0
private theorem afF {f : Bool → Bool} (h0 : f false = false) (h1 : f true = false) : anyF false f = false := by
  unfold anyF; rw [if_neg (by decide), h0, h1]; rfl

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

private lemma dpE0_le_999 (hDp : DpE0Ok) {mc mp t P R : Nat} (hmc : mc = 2 ∨ mc = 3) (hmp : mp ≤ 4) (ht : t ≤ 4)
    (hP : P ≤ 16) (hR : R ≤ 12) : dpE0 mc mp t P R ≤ 999 :=
  Nat.le_of_ble_eq_true (allUp_of_eq_true (allUp_of_eq_true (allUp_of_eq_true
    (allUp_of_eq_true (allUp_of_eq_true hDp.1 mc (by omega) (by omega)) mp (Nat.zero_le _) (by omega))
    t (Nat.zero_le _) (by omega)) P (Nat.zero_le _) (by omega)) R (Nat.zero_le _) (by omega))

private lemma dpE0_step (hDp : DpE0Ok) {mc mp t P R p k : Nat}
    (hmc : mc = 2 ∨ mc = 3) (hmp : mp ≤ 4) (ht : t < 4)
    (hP : P + p ≤ 16) (hR : R + k ≤ 12) (hp : p ≤ 4) (hk : k ≤ 3) :
    dpE0 mc mp (t + 1) (P + p) (R + k) ≤ dpE0 mc mp t P R + colCostE0 mc mp p k := by
  have hle999 := dpE0_le_999 hDp hmc hmp (by omega) (by omega) (by omega) (t := t + 1) (P := P + p) (R := R + k)
  by_cases hv : 999 ≤ dpE0 mc mp t P R
  · omega
  · by_cases hact : p ≤ mp ∧ 1 ≤ k ∧ k ≤ mc ∧ 2 * p + 3 * k ≤ 11
    · have hok : dpE0StepOk t = true := by
        rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl | rfl | rfl | rfl
        · exact hDp.2.1
        · exact hDp.2.2.1
        · exact hDp.2.2.2.1
        · exact hDp.2.2.2.2.1
      unfold dpE0StepOk at hok
      have h1 := allUp_of_eq_true hok mc (by omega) (by omega)
      have h2 := allUp_of_eq_true h1 mp (Nat.zero_le _) (by omega)
      have h3 := allUp_of_eq_true h2 P (Nat.zero_le _) (by omega)
      have h4 := allUp_of_eq_true h3 R (Nat.zero_le _) (by omega)
      dsimp only at h4
      rw [if_neg (by rw [Nat.ble_eq]; exact hv)] at h4
      have h5 := allUp_of_eq_true h4 p (Nat.zero_le _) (by omega)
      have h6 := allUp_of_eq_true h5 k hact.2.1 (by omega)
      rw [if_pos (by simp only [Bool.and_eq_true, Nat.ble_eq]; exact ⟨⟨hP, hR⟩, hact.2.2.2⟩)] at h6
      exact Nat.le_of_ble_eq_true h6
    · have h999 : colCostE0 mc mp p k = 999 := by
        unfold colCostE0; rw [if_pos (by simp; omega)]
      omega

private lemma tbl4E0_mono_R (hDp : DpE0Ok) {mc mp P R1 R2 : Nat}
    (hmc : mc = 2 ∨ mc = 3) (hmp : mp ≤ 4) (hP : P ≤ 16) (hR : R1 ≤ R2) (hR2 : R2 ≤ 12) :
    tbl4E0 mc mp P R2 ≤ tbl4E0 mc mp P R1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hR
  induction d with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have hstep := Nat.le_of_ble_eq_true (allUp_of_eq_true (allUp_of_eq_true (allUp_of_eq_true
      (allUp_of_eq_true hDp.2.2.2.2.2.2.1 mc (by omega) (by omega))
      mp (Nat.zero_le _) (by omega)) P (Nat.zero_le _) (by omega)) (R1 + k) (Nat.zero_le _) (show R1 + k < 0 + 12 by omega))
    exact Nat.le_trans hstep (ih (by omega) (by omega))

private lemma tbl4E0_le_dp (hDp : DpE0Ok) {mc mp P R1 R2 : Nat}
    (hmc : mc = 2 ∨ mc = 3) (hmp : mp ≤ 4) (hP : P ≤ 16) (hR1 : R1 ≤ R2) (hR2 : R2 ≤ 12) :
    tbl4E0 mc mp P R2 ≤ dpE0 mc mp 4 P R1 := by
  have heq := Nat.le_of_ble_eq_true (allUp_of_eq_true (allUp_of_eq_true (allUp_of_eq_true
    (allUp_of_eq_true hDp.2.2.2.2.2.1 mc (by omega) (by omega))
    mp (Nat.zero_le _) (by omega)) P (Nat.zero_le _) (by omega)) R1 (Nat.zero_le _) (by omega))
  exact Nat.le_trans (tbl4E0_mono_R hDp hmc hmp hP hR1 hR2) heq

private lemma tbl4E0_sound (hDp : DpE0Ok) {mc mp p0 p1 p2 p3 k0 k1 k2 k3 Rmax : Nat}
    (hmc : mc = 2 ∨ mc = 3) (hmp : mp ≤ 4)
    (hp0 : p0 ≤ mp ∧ p0 ≤ 4) (hp1 : p1 ≤ mp ∧ p1 ≤ 4) (hp2 : p2 ≤ mp ∧ p2 ≤ 4) (hp3 : p3 ≤ mp ∧ p3 ≤ 4)
    (hk0 : 1 ≤ k0 ∧ k0 ≤ mc ∧ 2 * p0 + 3 * k0 ≤ 11)
    (hk1 : 1 ≤ k1 ∧ k1 ≤ mc ∧ 2 * p1 + 3 * k1 ≤ 11)
    (hk2 : 1 ≤ k2 ∧ k2 ≤ mc ∧ 2 * p2 + 3 * k2 ≤ 11)
    (hk3 : 1 ≤ k3 ∧ k3 ≤ mc ∧ 2 * p3 + 3 * k3 ≤ 11)
    (hR : k0 + k1 + k2 + k3 ≤ Rmax) (hR12 : Rmax ≤ 12) :
    tbl4E0 mc mp (p0 + p1 + p2 + p3) Rmax ≤
      minC2 k0 (6 - p0) + minC2 k1 (6 - p1) + minC2 k2 (6 - p2) + minC2 k3 (6 - p3) := by
  have hc (p k : Nat) (hp : p ≤ mp ∧ p ≤ 4) (hk : 1 ≤ k ∧ k ≤ mc ∧ 2 * p + 3 * k ≤ 11) :
      colCostE0 mc mp p k = minC2 k (6 - p) := by
    unfold colCostE0; rw [if_neg (by simp; omega)]
  have s0 : dpE0 mc mp 1 p0 k0 ≤ minC2 k0 (6 - p0) := by
    have := dpE0_step hDp hmc hmp (t := 0) (P := 0) (R := 0) (p := p0) (k := k0) (by omega) (by omega) (by omega) hp0.2 (by omega)
    rw [Nat.zero_add, Nat.zero_add, hc p0 k0 hp0 hk0] at this
    have h0 : dpE0 mc mp 0 0 0 = 0 := by rcases hmc with rfl | rfl <;> (rcases (show mp = 0 ∨ mp = 1 ∨ mp = 2 ∨ mp = 3 ∨ mp = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> rfl)
    simp only [Nat.zero_add, h0] at this; exact this
  have s1 : dpE0 mc mp 2 (p0 + p1) (k0 + k1) ≤ dpE0 mc mp 1 p0 k0 + minC2 k1 (6 - p1) := by
    have := dpE0_step hDp hmc hmp (t := 1) (P := p0) (R := k0) (p := p1) (k := k1) (by omega) (by omega) (by omega) hp1.2 (by omega)
    rw [hc p1 k1 hp1 hk1] at this; exact this
  have s2 : dpE0 mc mp 3 (p0 + p1 + p2) (k0 + k1 + k2) ≤ dpE0 mc mp 2 (p0 + p1) (k0 + k1) + minC2 k2 (6 - p2) := by
    have := dpE0_step hDp hmc hmp (t := 2) (P := p0 + p1) (R := k0 + k1) (p := p2) (k := k2) (by omega) (by omega) (by omega) hp2.2 (by omega)
    rw [hc p2 k2 hp2 hk2] at this; exact this
  have s3 : dpE0 mc mp 4 (p0 + p1 + p2 + p3) (k0 + k1 + k2 + k3) ≤
      dpE0 mc mp 3 (p0 + p1 + p2) (k0 + k1 + k2) + minC2 k3 (6 - p3) := by
    have := dpE0_step hDp hmc hmp (t := 3) (P := p0 + p1 + p2) (R := k0 + k1 + k2) (p := p3) (k := k3) (by omega) (by omega) (by omega) hp3.2 (by omega)
    rw [hc p3 k3 hp3 hk3] at this; exact this
  have st := tbl4E0_le_dp hDp hmc hmp (P := p0 + p1 + p2 + p3) (R1 := k0 + k1 + k2 + k3) (R2 := Rmax) (by omega) hR hR12
  omega

private lemma mem_of_memTriple {L : List (Nat × Nat × Nat)} {m0 m1 m2 : Nat}
    (h : memTriple L m0 m1 m2 = true) : (m0, m1, m2) ∈ L := by
  obtain ⟨⟨a, b, c⟩, hmem, heq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at heq
  rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩; exact hmem

private lemma mem_triples_of_valid (hTr : TriplesOk) {m0 m1 m2 : Nat}
    (h0 : m0 ≤ 31 ∧ bit m0 0 = false ∧ pop5 (and5 m0 24) ≤ 1 ∧ pop5 m0 ≤ 4)
    (h1 : m1 ≤ 31 ∧ bit m1 1 = false ∧ pop5 (and5 m1 24) ≤ 1 ∧ pop5 m1 ≤ 4)
    (h2 : m2 ≤ 31 ∧ bit m2 2 = false ∧ pop5 (and5 m2 24) ≤ 1 ∧ pop5 m2 ≤ 4)
    (hov01 : pop5 (and5 m0 m1) ≤ 1) (hov02 : pop5 (and5 m0 m2) ≤ 1) (hov12 : pop5 (and5 m1 m2) ≤ 1)
    (hcan : a0_isCanon m0 m1 m2 = true) :
    (m0, m1, m2) ∈ triples1 ∨ (m0, m1, m2) ∈ triples2 ∨ (m0, m1, m2) ∈ triples3 ∨ (m0, m1, m2) ∈ triples4 := by
  have c0 := List.all_eq_true.mp hTr m0 (List.mem_range.mpr (by omega))
  unfold checkM0Triples at c0
  rw [if_neg (by simp only [h0.2.1, Bool.false_or, Bool.or_eq_true, Nat.blt_eq]; omega)] at c0
  have c1 := List.all_eq_true.mp c0 m1 (List.mem_range.mpr (by omega))
  rw [if_neg (by simp only [h1.2.1, Bool.false_or, Bool.or_eq_true, Nat.blt_eq]; omega)] at c1
  have c2 := List.all_eq_true.mp c1 m2 (List.mem_range.mpr (by omega))
  rw [if_neg (by simp only [h2.2.1, hcan, Bool.false_or, Bool.not_true, Bool.or_false, Bool.or_eq_true, Nat.blt_eq]; omega)] at c2
  simp only [Bool.or_eq_true] at c2
  rcases c2 with ((h | h) | h) | h
  · exact Or.inl (mem_of_memTriple h)
  · exact Or.inr (Or.inl (mem_of_memTriple h))
  · exact Or.inr (Or.inr (Or.inl (mem_of_memTriple h)))
  · exact Or.inr (Or.inr (Or.inr (mem_of_memTriple h)))


private lemma checkTripleE0_all_false (hTr : TriplesOk) (h1 : G1) (h2 : G2) (h3 : G3) (h4 : G4)
    {m0 m1 m2 : Nat}
    (hm0 : m0 ≤ 31 ∧ bit m0 0 = false ∧ pop5 (and5 m0 24) ≤ 1 ∧ pop5 m0 ≤ 4)
    (hm1 : m1 ≤ 31 ∧ bit m1 1 = false ∧ pop5 (and5 m1 24) ≤ 1 ∧ pop5 m1 ≤ 4)
    (hm2 : m2 ≤ 31 ∧ bit m2 2 = false ∧ pop5 (and5 m2 24) ≤ 1 ∧ pop5 m2 ≤ 4)
    (hov01 : pop5 (and5 m0 m1) ≤ 1) (hov02 : pop5 (and5 m0 m2) ≤ 1) (hov12 : pop5 (and5 m1 m2) ≤ 1)
    (hcan : a0_isCanon m0 m1 m2 = true) :
    checkTripleE0 m0 m1 m2 = false := by
  have hmem := mem_triples_of_valid hTr hm0 hm1 hm2 hov01 hov02 hov12 hcan
  rcases hmem with h | h | h | h
  · have := List.all_eq_true.mp h1 (m0, m1, m2) h; simpa using this
  · have := List.all_eq_true.mp h2 (m0, m1, m2) h; simpa using this
  · have := List.all_eq_true.mp h3 (m0, m1, m2) h; simpa using this
  · have := List.all_eq_true.mp h4 (m0, m1, m2) h; simpa using this


private lemma tbl4E0_mono (hDp : DpE0Ok) {mc1 mc2 mp P R1 R2 : Nat}
    (h1 : mc1 = 2 ∨ mc1 = 3) (h2 : mc2 = 2 ∨ mc2 = 3) (hmc : mc1 ≤ mc2)
    (hmp : mp ≤ 4) (hP : P ≤ 16) (hR : R1 ≤ R2) (hR2 : R2 ≤ 12) :
    tbl4E0 mc2 mp P R2 ≤ tbl4E0 mc1 mp P R1 := by
  have hr := tbl4E0_mono_R hDp h2 hmp hP hR hR2
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact hr
  · have hstep := Nat.le_of_ble_eq_true (allUp_of_eq_true (allUp_of_eq_true (allUp_of_eq_true
      hDp.2.2.2.2.2.2.2 mp (Nat.zero_le _) (by omega))
      P (Nat.zero_le _) (by omega)) R1 (Nat.zero_le _) (by omega))
    exact Nat.le_trans hr hstep
  · omega
  · exact hr

private lemma mcE0_val (m0 m1 m2 csz2 blkW t0 t1 t2 : Nat) :
    mcE0 m0 m1 m2 csz2 blkW t0 t1 t2 = 2 ∨ mcE0 m0 m1 m2 csz2 blkW t0 t1 t2 = 3 := by
  unfold mcE0; split_ifs <;> simp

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
    disj10 a b = true ↔ ∀ e < 10, (!(bit a e && bit b e)) = true := by
  unfold disj10
  simp only [Bool.and_eq_true]
  constructor
  · intro h e he; interval_cases e <;> simp_all
  · intro h
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h 0 (by omega), h 1 (by omega)⟩, h 2 (by omega)⟩, h 3 (by omega)⟩,
      h 4 (by omega)⟩, h 5 (by omega)⟩, h 6 (by omega)⟩, h 7 (by omega)⟩, h 8 (by omega)⟩, h 9 (by omega)⟩

private lemma disj10_or10_right {a b c : Nat} (hb : b ≤ 1023) (hc : c ≤ 1023)
    (hab : disj10 a b = true) (hac : disj10 a c = true) :
    disj10 a (or10 b c) = true := by
  rw [disj10_iff] at hab hac ⊢
  intro e he
  rw [bit_or10_eq b c hb hc e he]
  have h1 := hab e he; have h2 := hac e he
  revert h1 h2; cases bit a e <;> cases bit b e <;> cases bit c e <;> decide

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

set_option maxHeartbeats 2000000 in

private lemma a0_hbad_e (b : Bool) (o lhs rhs : Nat) (h : b = true → o = 7 ∧ rhs ≤ lhs) :
    (b && (o != 7 || decide (lhs < rhs))) = false := by
  cases b
  · rfl
  · obtain ⟨ho, hle⟩ := h rfl; simp [ho]; omega

private lemma a0_hbm_nr_aux {bu_p u_p mf p r qd ma d : Nat} (h1 : bu_p ≤ u_p) (h2 : 4 ≤ mf)
    (h3 : max (1 + p + d) (2 * (u_p + mf) + r + qd - 11) ≤ ma)
    (h4 : u_p + mf ≤ min 7 (min (4 + u_p) ((11 - r - qd + ma) / 2))) :
    max (1 + p) (2 * (bu_p + 4) + r + qd - 11) ≤ ma ∧
    bu_p + 4 ≤ min 7 ((11 - r - qd + ma) / 2) ∧
    max (1 + p) (2 * (bu_p + 4) + r + qd - 11) - (1 + p) ≤
      max (1 + p + d) (2 * (u_p + mf) + r + qd - 11) - (1 + p) := by
  omega

private lemma a0_le_max_step (b : Bool) (x y : Nat) : x ≤ if b then max x y else x := by
  cases b <;> [exact le_rfl; exact Nat.le_max_left x y]

private lemma a0_four_le_minF0W (ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 i : Nat)
    (hi : i = 0 ∨ i = 1 ∨ i = 2) (h : bit bmask i = false) :
    4 ≤ minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 i := by
  rcases hi with rfl | rfl | rfl <;> (
    unfold minF0W; rw [h]; simp only [Bool.not_false, ↓reduceIte]
    exact (((a0_le_max_step _ 4 _).trans (a0_le_max_step _ _ _)).trans (a0_le_max_step _ _ _)).trans (a0_le_max_step _ _ _))

private lemma a0_six_le_reqCE0 (bmask nv0 nv1 nv2 nv3 nv4 u0 u1 u2 u3 u4 c : Nat)
    (h : bit bmask c = true) :
    6 ≤ reqCE0 bmask nv0 nv1 nv2 nv3 nv4 u0 u1 u2 u3 u4 c := by
  unfold reqCE0; rw [h]; simp only [↓reduceIte]
  exact ((((a0_le_max_step _ 6 _).trans (a0_le_max_step _ _ _)).trans (a0_le_max_step _ _ _)).trans (a0_le_max_step _ _ _)).trans (a0_le_max_step _ _ _)

private lemma a0_le_add_add {a b c d : Nat} (h : a ≤ b) : a ≤ b + c + d := by omega

private lemma a0_hex_step (b : Bool) (a c : Nat) (h : b = false → a ≤ c) : (if b = true then 0 else a) ≤ c := by
  cases b
  · exact h rfl
  · exact Nat.zero_le c

private lemma a0_or2_false {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) :
    (decide (b < a) || decide (d < c)) = false := by
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega

private lemma a0_or3_false {a b c d e f : Nat} (h1 : a ≤ b) (h2 : c ≤ d) (h3 : e ≤ f) :
    (decide (b < a) || decide (d < c) || decide (f < e)) = false := by
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega

private lemma a0_or5_false {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 : Nat}
    (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4) :
    (decide (b0 < a0) || decide (b1 < a1) || decide (b2 < a2) || decide (b3 < a3) || decide (b4 < a4)) = false := by
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega

private lemma a0_le_of_add2 {a b c d : Nat} (h : a + b + c ≤ d) : a ≤ d := by omega

private lemma a0_ru_bound {r t0 t1 t2 u0 u1 u2 : Nat}
    (hru : r + (u0 + u1 + u2) ≤ 61) (h0 : t0 ≤ u0) (h1 : t1 ≤ u1) (h2 : t2 ≤ u2) :
    r ≤ 61 - (t0 + t1 + t2) := by omega

private lemma a0_hb_ttMin {eRYW t0 t1 t2 u0 u1 u2 x0 x1 x2 sf P cov : Nat}
    (hhb : eRYW + (u0 + u1 + u2 + x0 + x1 + x2) + max cov (u0 + u1 + u2 + x0 + x1 + x2 + sf) ≤ 12 + P)
    (h0 : t0 ≤ u0) (h1 : t1 ≤ u1) (h2 : t2 ≤ u2) :
    ¬(12 + P < eRYW + 2 * (t0 + t1 + t2)) := by omega

private lemma a0_maxT_ge7 {sp0 ex sf c R : Nat}
    (h : 4 ≤ min (min 12 ((120 - (sp0 + ex + sf)) / 6) - 3 - c) R) :
    ¬(min 12 ((120 - sp0) / 6) < 7) := by omega

private lemma a0_maxT3_ge7 {mT c R : Nat} (h : 4 ≤ min (mT - 3 - c) R) : ¬(mT < 7) := by omega

private lemma a0_c2_le {a0 a1 a2 b0 b1 b2 ex t1 t2 : Nat}
    (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (ht : t1 ≤ t2)
    (hu : b0 + b1 + b2 + ex + t2 ≤ 15) :
    a0 + a1 + a2 + t1 ≤ 15 := by omega

private lemma a0_bm_guard {eRYW P t0 t1 t2 u0 u1 u2 x0 x1 x2 covBm c0 c1 c2 sf : Nat} {b0 b1 b2 : Bool}
    (hhb : eRYW + (u0 + u1 + u2 + x0 + x1 + x2) + max (c0 + c1 + c2) (u0 + u1 + u2 + x0 + x1 + x2 + sf) ≤ 12 + P)
    (hcov : covBm ≤ c0 + c1 + c2) (h0 : t0 ≤ u0) (h1 : t1 ≤ u1) (h2 : t2 ≤ u2)
    (hb0 : b0 = false) (hb1 : b1 = false) (hb2 : b2 = false) :
    (decide (12 + P - eRYW < t0 + t1 + t2 + covBm) || b0 || b1 || b2) = false := by
  simp only [hb0, hb1, hb2, Bool.or_false, decide_eq_false_iff_not]; omega

private lemma a0_sp_bm {a b c d e : Nat} (h1 : b ≤ c) (h2 : a + c + d ≤ e) : ¬(e < a + b) := by omega

private lemma a0_not_lt_of_add {a b c : Nat} (h : a + b ≤ c) : ¬(c < a) := by omega

private lemma a0_not_lt_sub {e tt cov P : Nat} (h : e + tt + cov ≤ 12 + P) : ¬(12 + P - e < tt + cov) := by omega

private lemma a0_not_decide_lt {a b : Nat} (h : a ≤ b) : (!decide (b < a)) = true := by
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]; omega

private lemma a0_if_not_b {c : Bool} {t : Bool} (hc : c = false) (ht : t = true) : (if c = true then false else t) = true := by rw [hc]; exact ht

private lemma a0_if_not_p {P : Prop} [Decidable P] {t : Bool} (hp : ¬P) (ht : t = true) : (if P then false else t) = true := by rw [if_neg hp]; exact ht

private lemma a0_hcov_step (b : Bool) (m r t : Nat) (h6 : b = true → 6 ≤ r) (ht : 3 - m ≤ t) :
    (if b = true then 6 else 3 - m) ≤ max r t := by
  cases b
  · simp; omega
  · simp; have := h6 rfl; omega

private lemma a0_hminR_mono {P sp1 sp2 sm1 sm2 c1 c2 mc1 : Nat}
    (hsp' : sp2 ≤ sp1) (hsm' : sm1 ≤ sm2) (hc' : c2 ≤ c1) (hmc' : mc1 ≤ 3) :
    min (min 12 ((120 - sp1) / 6) - 3 - c1) (min ((24 - P + sm1) / 3) (4 * mc1)) ≤
    min (min 12 ((120 - sp2) / 6) - 3 - c2) (min ((24 - P + sm2) / 3) 12) := by
  exact min_le_min
    (tsub_le_tsub (Nat.sub_le_sub_right (min_le_min_left 12 (Nat.div_le_div_right (Nat.sub_le_sub_left hsp' 120))) 3) hc')
    (min_le_min (Nat.div_le_div_right (Nat.add_le_add_left hsm' _)) (by omega))

set_option maxHeartbeats 2000000 in
private lemma checkLeafE0_sound (hDp : DpE0Ok) {m0 m1 m2 ew badE p0 p1 p2 p3 p4 r0 r1 r2 r3 r4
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
      qNeedE0 csz2 rq0 rq1 rq2 t0 t1 t2 ac0 ac1 ac2 ≤ remQ) :
    checkLeafE0 m0 m1 m2 ew badE p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 = true := by
  dsimp only at hsp hmain
  rcases hmain with ⟨hmaxR3, husedC2, hc0m, hc1m, hc2m, hhb_exact, hcov2, hqneed⟩
  have hpop0 := sub3_pop3_le (buW_le m0 m1 m2 0) hu0.1 hu0.2
  have hpop1 := sub3_pop3_le (buW_le m0 m1 m2 1) hu1.1 hu1.2
  have hpop2 := sub3_pop3_le (buW_le m0 m1 m2 2) hu2.1 hu2.2
  have hpop3 := sub3_pop3_le (buW_le m0 m1 m2 3) hu3.1 hu3.2
  have hpop4 := sub3_pop3_le (buW_le m0 m1 m2 4) hu4.1 hu4.2
  have hmt_le (td tdL qd bu u p r : Nat) (hpop : pop3 bu ≤ pop3 u) :
      min (4 - p) ((11 - r - 2 * tdL - qd - pop3 u - td - p) / 2) ≤ mt0W td tdL qd bu p r := by
    unfold mt0W; omega
  have hm0_le := hmt_le (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) (buW m0 m1 m2 0) u0 p0 r0 hpop0
  have hm1_le := hmt_le (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) (buW m0 m1 m2 1) u1 p1 r1 hpop1
  have hm2_le := hmt_le (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) (buW m0 m1 m2 2) u2 p2 r2 hpop2
  have hm3_le := hmt_le (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) (buW m0 m1 m2 3) u3 p3 r3 hpop3
  have hm4_le := hmt_le (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) (buW m0 m1 m2 4) u4 p4 r4 hpop4
  have hc2t0 : c2 (3 - pop5 m0) ≤ c2 t0 := hc2_mono ht0.1
  have hc2t1 : c2 (3 - pop5 m1) ≤ c2 t1 := hc2_mono ht1.1
  have hc2t2 : c2 (3 - pop5 m2) ≤ c2 t2 := hc2_mono ht2.1
  have hmc_v := mcE0_val m0 m1 m2 csz2
    (b2n (min (4 - p0) ((11 - r0 - qdW m0 m1 m2 0 - pop3 u0 - tdW m0 m1 m2 0 - p0) / 2) == 0) +
     b2n (min (4 - p1) ((11 - r1 - qdW m0 m1 m2 1 - pop3 u1 - tdW m0 m1 m2 1 - p1) / 2) == 0) * 2 +
     b2n (min (4 - p2) ((11 - r2 - qdW m0 m1 m2 2 - pop3 u2 - tdW m0 m1 m2 2 - p2) / 2) == 0) * 4 +
     b2n (min (4 - p3) ((11 - r3 - 2 - qdW m0 m1 m2 3 - pop3 u3 - tdW m0 m1 m2 3 - p3) / 2) == 0) * 8 +
     b2n (min (4 - p4) ((11 - r4 - 2 - qdW m0 m1 m2 4 - pop3 u4 - tdW m0 m1 m2 4 - p4) / 2) == 0) * 16) t0 t1 t2
  have hmc_le3 : mcE0 m0 m1 m2 csz2
      (b2n (min (4 - p0) ((11 - r0 - qdW m0 m1 m2 0 - pop3 u0 - tdW m0 m1 m2 0 - p0) / 2) == 0) +
       b2n (min (4 - p1) ((11 - r1 - qdW m0 m1 m2 1 - pop3 u1 - tdW m0 m1 m2 1 - p1) / 2) == 0) * 2 +
       b2n (min (4 - p2) ((11 - r2 - qdW m0 m1 m2 2 - pop3 u2 - tdW m0 m1 m2 2 - p2) / 2) == 0) * 4 +
       b2n (min (4 - p3) ((11 - r3 - 2 - qdW m0 m1 m2 3 - pop3 u3 - tdW m0 m1 m2 3 - p3) / 2) == 0) * 8 +
       b2n (min (4 - p4) ((11 - r4 - 2 - qdW m0 m1 m2 4 - pop3 u4 - tdW m0 m1 m2 4 - p4) / 2) == 0) * 16) t0 t1 t2 ≤ 3 := by
    rcases hmc_v with h | h <;> omega
  have hsm_le : min (4 - p0) ((11 - r0 - qdW m0 m1 m2 0 - pop3 u0 - tdW m0 m1 m2 0 - p0) / 2) +
      min (4 - p1) ((11 - r1 - qdW m0 m1 m2 1 - pop3 u1 - tdW m0 m1 m2 1 - p1) / 2) +
      min (4 - p2) ((11 - r2 - qdW m0 m1 m2 2 - pop3 u2 - tdW m0 m1 m2 2 - p2) / 2) +
      min (4 - p3) ((11 - r3 - 2 - qdW m0 m1 m2 3 - pop3 u3 - tdW m0 m1 m2 3 - p3) / 2) +
      min (4 - p4) ((11 - r4 - 2 - qdW m0 m1 m2 4 - pop3 u4 - tdW m0 m1 m2 4 - p4) / 2) ≤
      mt0W (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) (buW m0 m1 m2 0) p0 r0 +
      mt0W (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) (buW m0 m1 m2 1) p1 r1 +
      mt0W (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) (buW m0 m1 m2 2) p2 r2 +
      mt0W (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) (buW m0 m1 m2 3) p3 r3 +
      mt0W (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) (buW m0 m1 m2 4) p4 r4 :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hm0_le hm1_le) hm2_le) hm3_le) hm4_le
  let exPdExact :=
    (max (1 + p0 + pop3 (diff3 (diff3 u0 (buW m0 m1 m2 0)) csz2)) (2 * (pop3 u0 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 0) + r0 + qdW m0 m1 m2 0 - 11) - (1 + p0)) +
    (max (1 + p1 + pop3 (diff3 (diff3 u1 (buW m0 m1 m2 1)) csz2)) (2 * (pop3 u1 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 1) + r1 + qdW m0 m1 m2 1 - 11) - (1 + p1)) +
    (max (1 + p2 + pop3 (diff3 (diff3 u2 (buW m0 m1 m2 2)) csz2)) (2 * (pop3 u2 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 2) + r2 + qdW m0 m1 m2 2 - 11) - (1 + p2)) +
    (max (p3 + pop3 (diff3 (diff3 u3 (buW m0 m1 m2 3)) csz2)) (2 * (pop3 u3 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 3) + r3 + 2 + qdW m0 m1 m2 3 - 11) - p3) +
    (max (p4 + pop3 (diff3 (diff3 u4 (buW m0 m1 m2 4)) csz2)) (2 * (pop3 u4 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 4) + r4 + 2 + qdW m0 m1 m2 4 - 11) - p4)
  let sfAYExact := sumForcedAY (diff3 (diff3 u0 (buW m0 m1 m2 0)) csz2) (diff3 (diff3 u1 (buW m0 m1 m2 1)) csz2)
    (diff3 (diff3 u2 (buW m0 m1 m2 2)) csz2) (diff3 (diff3 u3 (buW m0 m1 m2 3)) csz2) (diff3 (diff3 u4 (buW m0 m1 m2 4)) csz2) badE
  have htbl_le_rb :=
    tbl4E0_mono hDp (R2 := min (min 12 ((120 - (15 + (r0 + 1 + p0 + (r0 - degW ew 0) + p0) + (r1 + 1 + p1 + (r1 - degW ew 1) + p1) +
          (r2 + 1 + p2 + (r2 - degW ew 2) + p2) + (r3 + p3 + (r3 - degW ew 3) + p3) + (r4 + p4 + (r4 - degW ew 4) + p4))) / 6) - 3 - pop3 csz2)
          (min ((24 - (p0 + p1 + p2 + p3 + p4) + (mt0W (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) (buW m0 m1 m2 0) p0 r0 +
            mt0W (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) (buW m0 m1 m2 1) p1 r1 +
            mt0W (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) (buW m0 m1 m2 2) p2 r2 +
            mt0W (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) (buW m0 m1 m2 3) p3 r3 +
            mt0W (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) (buW m0 m1 m2 4) p4 r4)) / 3) 12))
      hmc_v (Or.inr rfl) hmc_le3 (Nat.min_le_left 4 (b2n (0 < p0) + b2n (0 < p1) + b2n (0 < p2) + b2n (0 < p3) + b2n (0 < p4))) hP16
      (a0_hminR_mono (c1 := pop3 csz2) (c2 := pop3 csz2) (Nat.le_add_right _ exPdExact |>.trans (Nat.le_add_right _ sfAYExact)) hsm_le le_rfl hmc_le3)
      ((Nat.min_le_right _ _).trans (Nat.min_le_right _ _))
  have htbl_le_r0 :=
    tbl4E0_mono hDp (R2 := min (min 12 ((120 - (15 + (r0 + 1 + p0 + (r0 - degW ew 0) + p0) + (r1 + 1 + p1 + (r1 - degW ew 1) + p1) +
          (r2 + 1 + p2 + (r2 - degW ew 2) + p2) + (r3 + p3 + (r3 - degW ew 3) + p3) + (r4 + p4 + (r4 - degW ew 4) + p4))) / 6) - 3)
          (min ((24 - (p0 + p1 + p2 + p3 + p4) + (mt0W (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) (buW m0 m1 m2 0) p0 r0 +
            mt0W (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) (buW m0 m1 m2 1) p1 r1 +
            mt0W (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) (buW m0 m1 m2 2) p2 r2 +
            mt0W (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) (buW m0 m1 m2 3) p3 r3 +
            mt0W (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) (buW m0 m1 m2 4) p4 r4)) / 3) 12))
      hmc_v (Or.inr rfl) hmc_le3 (Nat.min_le_left 4 (b2n (0 < p0) + b2n (0 < p1) + b2n (0 < p2) + b2n (0 < p3) + b2n (0 < p4))) hP16
      (a0_hminR_mono (c1 := pop3 csz2) (c2 := 0) (Nat.le_add_right _ exPdExact |>.trans (Nat.le_add_right _ sfAYExact)) hsm_le (Nat.zero_le _) hmc_le3)
      ((Nat.min_le_right _ _).trans (Nat.min_le_right _ _))
  have hbm_nr0 : bit bmask 0 = false →
      max (1 + p0) (2 * (pop3 (buW m0 m1 m2 0) + 4) + r0 + qdW m0 m1 m2 0 - 11) ≤ maxAcW (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) r0 ∧
      pop3 (buW m0 m1 m2 0) + 4 ≤ min 7 ((11 - r0 - qdW m0 m1 m2 0 + maxAcW (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) r0) / 2) ∧
      max (1 + p0) (2 * (pop3 (buW m0 m1 m2 0) + 4) + r0 + qdW m0 m1 m2 0 - 11) - (1 + p0) ≤
        max (1 + p0 + pop3 (diff3 (diff3 u0 (buW m0 m1 m2 0)) csz2)) (2 * (pop3 u0 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 0) + r0 + qdW m0 m1 m2 0 - 11) - (1 + p0) := fun h0 =>
    a0_hbm_nr_aux hpop0 (a0_four_le_minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 0 (Or.inl rfl) h0) hna0 huh0
  have hbm_nr1 : bit bmask 1 = false →
      max (1 + p1) (2 * (pop3 (buW m0 m1 m2 1) + 4) + r1 + qdW m0 m1 m2 1 - 11) ≤ maxAcW (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) r1 ∧
      pop3 (buW m0 m1 m2 1) + 4 ≤ min 7 ((11 - r1 - qdW m0 m1 m2 1 + maxAcW (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) r1) / 2) ∧
      max (1 + p1) (2 * (pop3 (buW m0 m1 m2 1) + 4) + r1 + qdW m0 m1 m2 1 - 11) - (1 + p1) ≤
        max (1 + p1 + pop3 (diff3 (diff3 u1 (buW m0 m1 m2 1)) csz2)) (2 * (pop3 u1 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 1) + r1 + qdW m0 m1 m2 1 - 11) - (1 + p1) := fun h1 =>
    a0_hbm_nr_aux hpop1 (a0_four_le_minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 1 (Or.inr (Or.inl rfl)) h1) hna1 huh1
  have hbm_nr2 : bit bmask 2 = false →
      max (1 + p2) (2 * (pop3 (buW m0 m1 m2 2) + 4) + r2 + qdW m0 m1 m2 2 - 11) ≤ maxAcW (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) r2 ∧
      pop3 (buW m0 m1 m2 2) + 4 ≤ min 7 ((11 - r2 - qdW m0 m1 m2 2 + maxAcW (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) r2) / 2) ∧
      max (1 + p2) (2 * (pop3 (buW m0 m1 m2 2) + 4) + r2 + qdW m0 m1 m2 2 - 11) - (1 + p2) ≤
        max (1 + p2 + pop3 (diff3 (diff3 u2 (buW m0 m1 m2 2)) csz2)) (2 * (pop3 u2 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 2) + r2 + qdW m0 m1 m2 2 - 11) - (1 + p2) := fun h2 =>
    a0_hbm_nr_aux hpop2 (a0_four_le_minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 2 (Or.inr (Or.inr rfl)) h2) hna2 huh2
  have hcov_bm : (if bit bmask 0 = true then 6 else 3 - pop5 m0) +
      (if bit bmask 1 = true then 6 else 3 - pop5 m1) +
      (if bit bmask 2 = true then 6 else 3 - pop5 m2) ≤
      max (reqCE0 bmask (r0 - degW ew 0 + if r0 == 5 then p0 else 0) (r1 - degW ew 1 + if r1 == 5 then p1 else 0)
            (r2 - degW ew 2 + if r2 == 5 then p2 else 0) (r3 - degW ew 3 + if r3 == 5 then p3 else 0)
            (r4 - degW ew 4 + if r4 == 5 then p4 else 0) u0 u1 u2 u3 u4 0) (t0 + t2MinE0 m0 m1 m2 csz2 badE u0 u1 u2 u3 u4 (decide (1 ≤ 11 - r0 - qdW m0 m1 m2 0 - pop3 u0 - tdW m0 m1 m2 0 - p0)) (decide (1 ≤ 11 - r1 - qdW m0 m1 m2 1 - pop3 u1 - tdW m0 m1 m2 1 - p1)) (decide (1 ≤ 11 - r2 - qdW m0 m1 m2 2 - pop3 u2 - tdW m0 m1 m2 2 - p2)) (decide (1 ≤ 11 - r3 - 2 - qdW m0 m1 m2 3 - pop3 u3 - tdW m0 m1 m2 3 - p3)) (decide (1 ≤ 11 - r4 - 2 - qdW m0 m1 m2 4 - pop3 u4 - tdW m0 m1 m2 4 - p4)) 0 + forcedAYc (diff3 (diff3 u0 (buW m0 m1 m2 0)) csz2) (diff3 (diff3 u1 (buW m0 m1 m2 1)) csz2) (diff3 (diff3 u2 (buW m0 m1 m2 2)) csz2) (diff3 (diff3 u3 (buW m0 m1 m2 3)) csz2) (diff3 (diff3 u4 (buW m0 m1 m2 4)) csz2) badE 0) +
      max (reqCE0 bmask (r0 - degW ew 0 + if r0 == 5 then p0 else 0) (r1 - degW ew 1 + if r1 == 5 then p1 else 0)
            (r2 - degW ew 2 + if r2 == 5 then p2 else 0) (r3 - degW ew 3 + if r3 == 5 then p3 else 0)
            (r4 - degW ew 4 + if r4 == 5 then p4 else 0) u0 u1 u2 u3 u4 1) (t1 + t2MinE0 m0 m1 m2 csz2 badE u0 u1 u2 u3 u4 (decide (1 ≤ 11 - r0 - qdW m0 m1 m2 0 - pop3 u0 - tdW m0 m1 m2 0 - p0)) (decide (1 ≤ 11 - r1 - qdW m0 m1 m2 1 - pop3 u1 - tdW m0 m1 m2 1 - p1)) (decide (1 ≤ 11 - r2 - qdW m0 m1 m2 2 - pop3 u2 - tdW m0 m1 m2 2 - p2)) (decide (1 ≤ 11 - r3 - 2 - qdW m0 m1 m2 3 - pop3 u3 - tdW m0 m1 m2 3 - p3)) (decide (1 ≤ 11 - r4 - 2 - qdW m0 m1 m2 4 - pop3 u4 - tdW m0 m1 m2 4 - p4)) 1 + forcedAYc (diff3 (diff3 u0 (buW m0 m1 m2 0)) csz2) (diff3 (diff3 u1 (buW m0 m1 m2 1)) csz2) (diff3 (diff3 u2 (buW m0 m1 m2 2)) csz2) (diff3 (diff3 u3 (buW m0 m1 m2 3)) csz2) (diff3 (diff3 u4 (buW m0 m1 m2 4)) csz2) badE 1) +
      max (reqCE0 bmask (r0 - degW ew 0 + if r0 == 5 then p0 else 0) (r1 - degW ew 1 + if r1 == 5 then p1 else 0)
            (r2 - degW ew 2 + if r2 == 5 then p2 else 0) (r3 - degW ew 3 + if r3 == 5 then p3 else 0)
            (r4 - degW ew 4 + if r4 == 5 then p4 else 0) u0 u1 u2 u3 u4 2) (t2 + t2MinE0 m0 m1 m2 csz2 badE u0 u1 u2 u3 u4 (decide (1 ≤ 11 - r0 - qdW m0 m1 m2 0 - pop3 u0 - tdW m0 m1 m2 0 - p0)) (decide (1 ≤ 11 - r1 - qdW m0 m1 m2 1 - pop3 u1 - tdW m0 m1 m2 1 - p1)) (decide (1 ≤ 11 - r2 - qdW m0 m1 m2 2 - pop3 u2 - tdW m0 m1 m2 2 - p2)) (decide (1 ≤ 11 - r3 - 2 - qdW m0 m1 m2 3 - pop3 u3 - tdW m0 m1 m2 3 - p3)) (decide (1 ≤ 11 - r4 - 2 - qdW m0 m1 m2 4 - pop3 u4 - tdW m0 m1 m2 4 - p4)) 2 + forcedAYc (diff3 (diff3 u0 (buW m0 m1 m2 0)) csz2) (diff3 (diff3 u1 (buW m0 m1 m2 1)) csz2) (diff3 (diff3 u2 (buW m0 m1 m2 2)) csz2) (diff3 (diff3 u3 (buW m0 m1 m2 3)) csz2) (diff3 (diff3 u4 (buW m0 m1 m2 4)) csz2) badE 2) := by
    have hrq (c : Nat) : bit bmask c = true → 6 ≤ reqCE0 bmask (r0 - degW ew 0 + if r0 == 5 then p0 else 0) (r1 - degW ew 1 + if r1 == 5 then p1 else 0)
        (r2 - degW ew 2 + if r2 == 5 then p2 else 0) (r3 - degW ew 3 + if r3 == 5 then p3 else 0)
        (r4 - degW ew 4 + if r4 == 5 then p4 else 0) u0 u1 u2 u3 u4 c := by
      exact a0_six_le_reqCE0 _ _ _ _ _ _ _ _ _ _ _ _
    have h0' := hrq 0; have h1' := hrq 1; have h2' := hrq 2
    exact Nat.add_le_add (Nat.add_le_add
      (a0_hcov_step (bit bmask 0) (pop5 m0) _ _ h0' (a0_le_add_add ht0.1))
      (a0_hcov_step (bit bmask 1) (pop5 m1) _ _ h1' (a0_le_add_add ht1.1)))
      (a0_hcov_step (bit bmask 2) (pop5 m2) _ _ h2' (a0_le_add_add ht2.1))
  have hex_bm :
      (if bit bmask 0 = true then 0 else max (1 + p0) (2 * (pop3 (buW m0 m1 m2 0) + 4) + r0 + qdW m0 m1 m2 0 - 11) - (1 + p0)) +
      (if bit bmask 1 = true then 0 else max (1 + p1) (2 * (pop3 (buW m0 m1 m2 1) + 4) + r1 + qdW m0 m1 m2 1 - 11) - (1 + p1)) +
      (if bit bmask 2 = true then 0 else max (1 + p2) (2 * (pop3 (buW m0 m1 m2 2) + 4) + r2 + qdW m0 m1 m2 2 - 11) - (1 + p2)) ≤
      (max (1 + p0 + pop3 (diff3 (diff3 u0 (buW m0 m1 m2 0)) csz2)) (2 * (pop3 u0 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 0) + r0 + qdW m0 m1 m2 0 - 11) - (1 + p0)) +
      (max (1 + p1 + pop3 (diff3 (diff3 u1 (buW m0 m1 m2 1)) csz2)) (2 * (pop3 u1 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 1) + r1 + qdW m0 m1 m2 1 - 11) - (1 + p1)) +
      (max (1 + p2 + pop3 (diff3 (diff3 u2 (buW m0 m1 m2 2)) csz2)) (2 * (pop3 u2 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 2) + r2 + qdW m0 m1 m2 2 - 11) - (1 + p2)) := by
    exact Nat.add_le_add (Nat.add_le_add
      (a0_hex_step _ _ _ fun h => (hbm_nr0 h).2.2)
      (a0_hex_step _ _ _ fun h => (hbm_nr1 h).2.2))
      (a0_hex_step _ _ _ fun h => (hbm_nr2 h).2.2)
  have htbl_le_rb2 :=
    tbl4E0_mono hDp (R2 := min (min 12 ((120 - (15 + (r0 + 1 + p0 + (r0 - degW ew 0) + p0) + (r1 + 1 + p1 + (r1 - degW ew 1) + p1) +
          (r2 + 1 + p2 + (r2 - degW ew 2) + p2) + (r3 + p3 + (r3 - degW ew 3) + p3) + (r4 + p4 + (r4 - degW ew 4) + p4) +
          ((if bit bmask 0 = true then 0 else max (1 + p0) (2 * (pop3 (buW m0 m1 m2 0) + 4) + r0 + qdW m0 m1 m2 0 - 11) - (1 + p0)) +
           (if bit bmask 1 = true then 0 else max (1 + p1) (2 * (pop3 (buW m0 m1 m2 1) + 4) + r1 + qdW m0 m1 m2 1 - 11) - (1 + p1)) +
           (if bit bmask 2 = true then 0 else max (1 + p2) (2 * (pop3 (buW m0 m1 m2 2) + 4) + r2 + qdW m0 m1 m2 2 - 11) - (1 + p2))))) / 6) - 3 - pop3 csz2)
          (min ((24 - (p0 + p1 + p2 + p3 + p4) + (min (4 - p0) ((11 - r0 - qdW m0 m1 m2 0 - pop3 (buW m0 m1 m2 0) - tdW m0 m1 m2 0 - p0) / 2) +
            min (4 - p1) ((11 - r1 - qdW m0 m1 m2 1 - pop3 (buW m0 m1 m2 1) - tdW m0 m1 m2 1 - p1) / 2) +
            min (4 - p2) ((11 - r2 - qdW m0 m1 m2 2 - pop3 (buW m0 m1 m2 2) - tdW m0 m1 m2 2 - p2) / 2) +
            min (4 - p3) ((11 - r3 - 2 - qdW m0 m1 m2 3 - pop3 (buW m0 m1 m2 3) - tdW m0 m1 m2 3 - p3) / 2) +
            min (4 - p4) ((11 - r4 - 2 - qdW m0 m1 m2 4 - pop3 (buW m0 m1 m2 4) - tdW m0 m1 m2 4 - p4) / 2))) / 3) 12))
      hmc_v (Or.inr rfl) hmc_le3 (Nat.min_le_left 4 (b2n (0 < p0) + b2n (0 < p1) + b2n (0 < p2) + b2n (0 < p3) + b2n (0 < p4))) hP16
      (a0_hminR_mono (c1 := pop3 csz2) (c2 := pop3 csz2) (Nat.add_le_add_left (show _ ≤ exPdExact from a0_le_add_add hex_bm) _ |>.trans (Nat.le_add_right _ sfAYExact))
        (by simp only [mt0W] at hsm_le; exact hsm_le) le_rfl hmc_le3)
      ((Nat.min_le_right _ _).trans (Nat.min_le_right _ _))
  unfold checkLeafE0
  refine a0_if_not_b (a0_or2_false (a0_le_of_add2 hsp.1) hru) ?_
  refine a0_if_not_p (Nat.not_lt.mpr hP16) ?_
  refine a0_if_not_p (a0_hb_ttMin hhb_exact ht0.1 ht1.1 ht2.1) ?_
  unfold checkLeafE0Fast
  refine a0_if_not_p (a0_maxT_ge7 hmaxR3) ?_
  simp only [mt0W] at hsm_le htbl_le_r0
  have hr0_ge4 := hmaxR3.trans (a0_hminR_mono (c1 := pop3 csz2) (c2 := 0) (Nat.le_add_right _ exPdExact |>.trans (Nat.le_add_right _ sfAYExact)) hsm_le (Nat.zero_le _) hmc_le3)
  refine a0_if_not_b (a0_or2_false hr0_ge4 (a0_c2_le hc2t0 hc2t1 hc2t2 htbl_le_r0 husedC2)) ?_
  unfold checkLeafE0FastBody
  refine anyRange_eq_true (Nat.zero_le _) hbm ?_
  have hnr_ok : (!bit bmask 0 && !(decide (max (1 + p0) (2 * (pop3 (buW m0 m1 m2 0) + 4) + r0 + qdW m0 m1 m2 0 - 11) ≤ maxAcW (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) r0) &&
      decide (pop3 (buW m0 m1 m2 0) + 4 ≤ min 7 ((11 - r0 - qdW m0 m1 m2 0 + maxAcW (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) r0) / 2)))) = false ∧
    (!bit bmask 1 && !(decide (max (1 + p1) (2 * (pop3 (buW m0 m1 m2 1) + 4) + r1 + qdW m0 m1 m2 1 - 11) ≤ maxAcW (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) r1) &&
      decide (pop3 (buW m0 m1 m2 1) + 4 ≤ min 7 ((11 - r1 - qdW m0 m1 m2 1 + maxAcW (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) r1) / 2)))) = false ∧
    (!bit bmask 2 && !(decide (max (1 + p2) (2 * (pop3 (buW m0 m1 m2 2) + 4) + r2 + qdW m0 m1 m2 2 - 11) ≤ maxAcW (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) r2) &&
      decide (pop3 (buW m0 m1 m2 2) + 4 ≤ min 7 ((11 - r2 - qdW m0 m1 m2 2 + maxAcW (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) r2) / 2)))) = false := by
    refine ⟨?_, ?_, ?_⟩
    · cases h0 : bit bmask 0 <;> [ (have ⟨a, b, _⟩ := hbm_nr0 h0; simp [a, b]) ; rfl ]
    · cases h1 : bit bmask 1 <;> [ (have ⟨a, b, _⟩ := hbm_nr1 h1; simp [a, b]) ; rfl ]
    · cases h2 : bit bmask 2 <;> [ (have ⟨a, b, _⟩ := hbm_nr2 h2; simp [a, b]) ; rfl ]
  refine a0_if_not_b (a0_bm_guard hhb_exact hcov_bm ht0.1 ht1.1 ht2.1 hnr_ok.1 hnr_ok.2.1 hnr_ok.2.2) ?_
  have hex_bm_ex : ((if bit bmask 0 = true then 0 else max (1 + p0) (2 * (pop3 (buW m0 m1 m2 0) + 4) + r0 + qdW m0 m1 m2 0 - 11) - (1 + p0)) +
      (if bit bmask 1 = true then 0 else max (1 + p1) (2 * (pop3 (buW m0 m1 m2 1) + 4) + r1 + qdW m0 m1 m2 1 - 11) - (1 + p1)) +
      (if bit bmask 2 = true then 0 else max (1 + p2) (2 * (pop3 (buW m0 m1 m2 2) + 4) + r2 + qdW m0 m1 m2 2 - 11) - (1 + p2))) ≤ exPdExact :=
    a0_le_add_add hex_bm
  refine a0_if_not_p (a0_sp_bm hex_bm_ex hsp.1) ?_
  refine anyRange_eq_true (Nat.zero_le _) hcsz ?_
  have hrb_ge4 := hmaxR3.trans (a0_hminR_mono (c1 := pop3 csz2) (c2 := pop3 csz2) (Nat.add_le_add_left hex_bm_ex _ |>.trans (Nat.le_add_right _ sfAYExact)) hsm_le le_rfl hmc_le3)
  refine a0_if_not_b (a0_or2_false hrb_ge4 (a0_c2_le hc2t0 hc2t1 hc2t2 htbl_le_rb2 husedC2)) ?_
  unfold checkUE0
  refine anyRange_eq_true (Nat.zero_le _) hu0.1 ?_
  refine a0_if_not_b (by simp [hu0.2]) ?_
  refine a0_if_not_b (a0_or3_false hna0 huh0 hr11_0) ?_
  refine anyRange_eq_true (Nat.zero_le _) hu1.1 ?_
  refine a0_if_not_b (by simp [hu1.2]) ?_
  refine a0_if_not_b (a0_or3_false hna1 huh1 hr11_1) ?_
  refine a0_if_not_b (a0_hbad_e _ _ _ _ he01) ?_
  refine anyRange_eq_true (Nat.zero_le _) hu2.1 ?_
  refine a0_if_not_b (by simp [hu2.2]) ?_
  refine a0_if_not_b (a0_or3_false hna2 huh2 hr11_2) ?_
  refine a0_if_not_b (by simp [a0_hbad_e _ _ _ _ he02, a0_hbad_e _ _ _ _ he12]) ?_
  refine anyRange_eq_true (Nat.zero_le _) hu3.1 ?_
  refine a0_if_not_b (by simp [hu3.2]) ?_
  refine a0_if_not_b (a0_or3_false hna3 huh3 hr11_3) ?_
  refine a0_if_not_b (by simp [a0_hbad_e _ _ _ _ he03, a0_hbad_e _ _ _ _ he13, a0_hbad_e _ _ _ _ he23]) ?_
  refine anyRange_eq_true (Nat.zero_le _) hu4.1 ?_
  refine a0_if_not_b (by simp [hu4.2]) ?_
  refine a0_if_not_b (a0_or3_false hna4 huh4 hr11_4) ?_
  refine a0_if_not_b (by simp [a0_hbad_e _ _ _ _ he04, a0_hbad_e _ _ _ _ he14, a0_hbad_e _ _ _ _ he24]) ?_
  refine a0_if_not_p (a0_not_lt_of_add hsp.1) ?_
  refine a0_if_not_b (a0_or3_false (Nat.le_trans (Nat.le_max_left _ _) hc0m) (Nat.le_trans (Nat.le_max_left _ _) hc1m) (Nat.le_trans (Nat.le_max_left _ _) hc2m)) ?_
  refine a0_if_not_b (a0_or5_false hneed0 hneed1 hneed2 hneed3 hneed4) ?_
  refine a0_if_not_p (Nat.not_lt.mpr hsp.1) ?_
  refine a0_if_not_p (a0_maxT3_ge7 hmaxR3) ?_
  refine anyRange_eq_true ht0.1 ht0.2 <| anyRange_eq_true ht1.1 ht1.2 <| anyRange_eq_true ht2.1 ht2.2 ?_
  refine a0_if_not_p (Nat.not_lt.mpr hmaxR3) ?_
  refine a0_if_not_p (Nat.not_lt.mpr husedC2) ?_
  refine a0_if_not_b (a0_or3_false hc0m hc1m hc2m) ?_
  refine a0_if_not_p (a0_not_lt_sub hhb_exact) ?_
  refine a0_if_not_p (Nat.not_lt.mpr hcov2) ?_
  exact a0_not_decide_lt hqneed

private lemma minPTbl_le {c2Base mp P R : Nat} (hmp : mp ≤ 4) (hP : P ≤ 16) (hR : R ≤ 9)
    (h : c2Base + tbl4E0 3 mp P R ≤ 15) : minPTbl c2Base ≤ P := by
  have hc2 : c2Base ≤ 15 := by omega
  have hlow : allUp 5 0 (fun mp' => allUp 17 0 (fun P' => allUp 10 0 (fun R' =>
      Nat.ble (tbl4E0 3 4 P' 9) (tbl4E0 3 mp' P' R')))) = true := by decide
  have hle_tbl : tbl4E0 3 4 P 9 ≤ tbl4E0 3 mp P R :=
    Nat.le_of_ble_eq_true (allUp_of_eq_true (allUp_of_eq_true (allUp_of_eq_true hlow mp (Nat.zero_le _) (by omega)) P (Nat.zero_le _) (by omega)) R (Nat.zero_le _) (by omega))
  have hall : allUp 16 0 (fun c2b => allUp 17 0 (fun P' =>
      if Nat.ble (c2b + tbl4E0 3 4 P' 9) 15 then Nat.ble (minPTbl c2b) P' else true)) = true := by decide
  have h1 := allUp_of_eq_true (allUp_of_eq_true hall c2Base (Nat.zero_le _) (by omega)) P (Nat.zero_le _) (by omega)
  rw [if_pos (by rw [Nat.ble_eq]; omega)] at h1; exact Nat.le_of_ble_eq_true h1

private lemma bit_mask9_props (ew : Nat) (hew : ew ≤ 511) :
    ew = b2n (bit ew 0) + 2 * b2n (bit ew 1) + 4 * b2n (bit ew 2) + 8 * b2n (bit ew 3) +
      16 * b2n (bit ew 4) + 32 * b2n (bit ew 5) + 64 * b2n (bit ew 6) +
      128 * b2n (bit ew 7) + 256 * b2n (bit ew 8) ∧
    degW ew 0 = b2n (bit ew 0) + b2n (bit ew 1) + b2n (bit ew 2) + b2n (bit ew 3) ∧
    degW ew 1 = b2n (bit ew 0) + b2n (bit ew 4) + b2n (bit ew 5) + b2n (bit ew 6) ∧
    degW ew 2 = b2n (bit ew 1) + b2n (bit ew 4) + b2n (bit ew 7) + b2n (bit ew 8) ∧
    degW ew 3 = b2n (bit ew 2) + b2n (bit ew 5) + b2n (bit ew 7) ∧
    degW ew 4 = b2n (bit ew 3) + b2n (bit ew 6) + b2n (bit ew 8) := by
  have h9 : bit ew 9 = false := by unfold bit; simp; omega
  have heq : ew = b2n (bit ew 0) + 2 * b2n (bit ew 1) + 4 * b2n (bit ew 2) + 8 * b2n (bit ew 3) +
      16 * b2n (bit ew 4) + 32 * b2n (bit ew 5) + 64 * b2n (bit ew 6) +
      128 * b2n (bit ew 7) + 256 * b2n (bit ew 8) := by
    have h1 (k : Nat) : b2n (bit ew k) = (ew / 2 ^ k) % 2 := by
      unfold b2n bit; split_ifs with h <;> simp at h <;> omega
    rw [h1 0, h1 1, h1 2, h1 3, h1 4, h1 5, h1 6, h1 7, h1 8]; omega
  exact ⟨heq, rfl, rfl, rfl, by unfold degW; rw [h9]; rfl, by unfold degW; rw [h9]; rfl⟩

private lemma validW_to_clamp {td tdL qd bu eW ba p r : Nat}
    (hp4 : p ≤ 4) (he4 : eW ≤ 4)
    (hr : (if 0 < p then 5 else eW) ≤ r ∧ r ≤ (if 0 < p then 6 else eW))
    (hv : validW td tdL qd bu eW ba p r = true) :
    let cap := capW td tdL qd; let bp := pop3 bu
    let p0o := p0Ok cap td tdL qd bp eW ba (uhOf0 td tdL qd eW)
    let pm5 := pMaxPos cap td tdL qd bp eW ba 5 (uhOf0 td tdL qd 5)
    let pm6 := pMaxPos cap td tdL qd bp eW ba 6 (uhOf0 td tdL qd 6)
    (p = 0 ∧ r = eW ∧ p0o = true ∨ p > 0 ∧ r = 5 ∧ p ≤ pm5 ∨ p > 0 ∧ r = 6 ∧ p ≤ pm6) ∧
    (p0o = true ∨ 0 < max pm5 pm6) ∧
    p ≤ max pm5 pm6 ∧
    p ≤ (r - eW) + max (if 0 < pm5 then pm5 - (5 - eW) else 0) (if 0 < pm6 then pm6 - (6 - eW) else 0) ∧
    (if p0o then eW + ba else if 0 < pm5 then 10 - eW + ba else 12 - eW + ba) + 2 * p ≤ r + ba + p + (r - eW) + p ∧
    (if p0o then eW else if 0 < pm5 then 10 - eW else 12 - eW) + bp + p ≤ r + bp + p + (r - eW) := by
  unfold validW at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hv
  by_cases hp0 : p = 0
  · subst hp0
    have hre : r = eW := by simp at hr; omega
    subst r
    have hp0o : p0Ok (capW td tdL qd) td tdL qd (pop3 bu) eW ba (uhOf0 td tdL qd eW) = true := by
      unfold p0Ok uhOf0 maxAcW; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    exact ⟨Or.inl ⟨rfl, rfl, hp0o⟩, Or.inl hp0o, by omega, by omega, by rw [if_pos hp0o]; omega, by rw [if_pos hp0o]; omega⟩
  · have hpos : 0 < p := by omega
    simp only [hpos, ↓reduceIte] at hr
    rcases (show r = 5 ∨ r = 6 by omega) with rfl | rfl
    · have hpm5 : p ≤ pMaxPos (capW td tdL qd) td tdL qd (pop3 bu) eW ba 5 (uhOf0 td tdL qd 5) := by
        unfold pMaxPos uhOf0 maxAcW; split_ifs with hc
        · simp only [Bool.or_eq_true, decide_eq_true_eq] at hc; omega
        · omega
      refine ⟨Or.inr (Or.inl ⟨hpos, rfl, hpm5⟩), Or.inr (by omega), by omega, by split_ifs <;> omega, ?_, ?_⟩
      · split_ifs <;> omega
      · split_ifs <;> omega
    · have hpm6 : p ≤ pMaxPos (capW td tdL qd) td tdL qd (pop3 bu) eW ba 6 (uhOf0 td tdL qd 6) := by
        unfold pMaxPos uhOf0 maxAcW; split_ifs with hc
        · simp only [Bool.or_eq_true, decide_eq_true_eq] at hc; omega
        · omega
      refine ⟨Or.inr (Or.inr ⟨hpos, rfl, hpm6⟩), Or.inr (by omega), by omega, by split_ifs <;> omega, ?_, ?_⟩
      · split_ifs <;> omega
      · split_ifs <;> omega

private lemma anyClamp_eq_true {okE ok5 ok6 p0o : Bool} {pm5 pm6 eW ba bp uE u5 u6 : Nat}
    {pdPrev ruPrev wPrev Pprev sPd sRu sP sG minP ttMin ruLim hi5 p r : Nat}
    {fn : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool}
    (heW : eW ≤ 4)
    (hcase : p = 0 ∧ r = eW ∧ p0o = true ∧ okE = true ∨
             p > 0 ∧ r = 5 ∧ p ≤ pm5 ∧ ok5 = true ∧ p ≤ hi5 ∨
             p > 0 ∧ r = 6 ∧ p ≤ pm6 ∧ ok6 = true)
    (hP16 : Pprev + p ≤ 16)
    (hPd : pdPrev + (r + ba + p + (r - eW) + p) + sPd + 2 * (minP - (Pprev + p)) ≤ 72)
    (hRu : ruPrev + (r + bp + p + (r - eW)) + sRu + (minP - (Pprev + p)) ≤ ruLim)
    (hminP : minP ≤ Pprev + p + sP)
    (hG : wPrev + (r - eW) + 2 * ttMin ≤ 12 + (Pprev + p) + sG)
    (hfn : fn p r (if p = 0 then uE else if r = 5 then u5 else u6)
      (pdPrev + (r + ba + p + (r - eW) + p))
      (ruPrev + (r + bp + p + (r - eW)))
      (wPrev + (r - eW)) (Pprev + p) = true) :
    anyClamp okE ok5 ok6 p0o pm5 pm6 eW ba bp uE u5 u6
      pdPrev ruPrev wPrev Pprev sPd sRu sP sG minP ttMin ruLim hi5 fn = true := by
  unfold anyClamp
  rcases hcase with ⟨rfl, rfl, hp0o, hokE⟩ | ⟨hpos, rfl, hpm5, hok5, hhi5⟩ | ⟨hpos, rfl, hpm6, hok6⟩
  · apply Bool.or_eq_true_iff.mpr; left; apply Bool.or_eq_true_iff.mpr; left
    rw [if_pos (by simp [hokE, hp0o])]
    dsimp only
    rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]
    have e1 : pdPrev + r + ba = pdPrev + (r + ba + 0 + (r - r) + 0) := by omega
    have e2 : ruPrev + r + bp = ruPrev + (r + bp + 0 + (r - r)) := by omega
    have e3 : wPrev = wPrev + (r - r) := by omega
    have e4 : Pprev = Pprev + 0 := by omega
    rw [e1, e2, e3, e4]; simpa using hfn
  · apply Bool.or_eq_true_iff.mpr; left; apply Bool.or_eq_true_iff.mpr; right
    rw [if_pos (by simp [hok5]; omega)]
    dsimp only
    rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]
    have hlo : max 1 (max (minP - Pprev - sP) (wPrev + (5 - eW) + 2 * ttMin - 12 - Pprev - sG)) ≤ p :=
      Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, by omega⟩⟩
    have hhi : p ≤ min pm5 (min (16 - Pprev) (min ((72 - (pdPrev + (10 - eW) + ba + sPd)) / 2) (min (ruLim - (ruPrev + (10 - eW) + bp + sRu)) hi5))) :=
      Nat.le_min.mpr ⟨hpm5, Nat.le_min.mpr ⟨by omega, Nat.le_min.mpr ⟨by omega, Nat.le_min.mpr ⟨by omega, hhi5⟩⟩⟩⟩
    rw [if_pos (hlo.trans hhi)]
    refine anyRange_eq_true (x := p) hlo hhi ?_
    clear hlo hhi
    rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]
    have e1 : pdPrev + (10 - eW) + ba + 2 * p = pdPrev + (5 + ba + p + (5 - eW) + p) := by omega
    have e2 : ruPrev + (10 - eW) + bp + p = ruPrev + (5 + bp + p + (5 - eW)) := by omega
    rw [e1, e2]; simpa [show p ≠ 0 by omega] using hfn
  · apply Bool.or_eq_true_iff.mpr; right
    rw [if_pos (by simp [hok6]; omega)]
    dsimp only
    rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]
    have hlo : max 1 (max (minP - Pprev - sP) (wPrev + (6 - eW) + 2 * ttMin - 12 - Pprev - sG)) ≤ p :=
      Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, by omega⟩⟩
    have hhi : p ≤ min pm6 (min (16 - Pprev) (min ((72 - (pdPrev + (12 - eW) + ba + sPd)) / 2) (ruLim - (ruPrev + (12 - eW) + bp + sRu)))) :=
      Nat.le_min.mpr ⟨hpm6, Nat.le_min.mpr ⟨by omega, Nat.le_min.mpr ⟨by omega, by omega⟩⟩⟩
    rw [if_pos (hlo.trans hhi)]
    refine anyRange_eq_true (x := p) hlo hhi ?_
    clear hlo hhi
    rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]
    have e1 : pdPrev + (12 - eW) + ba + 2 * p = pdPrev + (6 + ba + p + (6 - eW) + p) := by omega
    have e2 : ruPrev + (12 - eW) + bp + p = ruPrev + (6 + bp + p + (6 - eW)) := by omega
    rw [e1, e2]; simpa [show p ≠ 0 by omega] using hfn

set_option maxHeartbeats 2000000 in
private lemma a0_hsum_pd {a0 a1 a2 a3 a4 x0 x1 x2 x3 x4 p0' p1' p2' p3' p4' mP : Nat}
    (h0 : a0 + 2 * p0' ≤ x0) (h1 : a1 + 2 * p1' ≤ x1) (h2 : a2 + 2 * p2' ≤ x2) (h3 : a3 + 2 * p3' ≤ x3) (h4 : a4 + 2 * p4' ≤ x4)
    (ht : 15 + x0 + x1 + x2 + x3 + x4 ≤ 72) (hm : mP ≤ p0' + p1' + p2' + p3' + p4') :
    15 + (a4 + a3 + a2 + a1 + a0) + 2 * mP ≤ 72 ∧
    15 + x0 + (a4 + a3 + a2 + a1) + 2 * (mP - (0 + p0')) ≤ 72 ∧
    15 + x0 + x1 + (a4 + a3 + a2) + 2 * (mP - (0 + p0' + p1')) ≤ 72 ∧
    15 + x0 + x1 + x2 + (a4 + a3) + 2 * (mP - (0 + p0' + p1' + p2')) ≤ 72 ∧
    15 + x0 + x1 + x2 + x3 + a4 + 2 * (mP - (0 + p0' + p1' + p2' + p3')) ≤ 72 ∧
    15 + x0 + x1 + x2 + x3 + x4 + 0 + 2 * (mP - (0 + p0' + p1' + p2' + p3' + p4')) ≤ 72 := by
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma a0_hsum_ru {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 x0 x1 x2 x3 x4 p0' p1' p2' p3' p4' mP lim : Nat}
    (h0 : a0 + b0 + p0' ≤ x0) (h1 : a1 + b1 + p1' ≤ x1) (h2 : a2 + b2 + p2' ≤ x2) (h3 : a3 + b3 + p3' ≤ x3) (h4 : a4 + b4 + p4' ≤ x4)
    (ht : x0 + x1 + x2 + x3 + x4 ≤ lim) (hm : mP ≤ p0' + p1' + p2' + p3' + p4') :
    (a4 + b4 + a3 + b3 + a2 + b2 + a1 + b1 + a0 + b0) + mP ≤ lim ∧
    0 + x0 + (a4 + b4 + a3 + b3 + a2 + b2 + a1 + b1) + (mP - (0 + p0')) ≤ lim ∧
    0 + x0 + x1 + (a4 + b4 + a3 + b3 + a2 + b2) + (mP - (0 + p0' + p1')) ≤ lim ∧
    0 + x0 + x1 + x2 + (a4 + b4 + a3 + b3) + (mP - (0 + p0' + p1' + p2')) ≤ lim ∧
    0 + x0 + x1 + x2 + x3 + (a4 + b4) + (mP - (0 + p0' + p1' + p2' + p3')) ≤ lim ∧
    0 + x0 + x1 + x2 + x3 + x4 + 0 + (mP - (0 + p0' + p1' + p2' + p3' + p4')) ≤ lim := by
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma a0_hsum_g {g0 g1 g2 g3 g4 w0 w1 w2 w3 w4 p0' p1' p2' p3' p4' tt : Nat}
    (h0 : p0' ≤ w0 + g0) (h1 : p1' ≤ w1 + g1) (h2 : p2' ≤ w2 + g2) (h3 : p3' ≤ w3 + g3) (h4 : p4' ≤ w4 + g4)
    (ht : w0 + w1 + w2 + w3 + w4 + 2 * tt ≤ 12 + (p0' + p1' + p2' + p3' + p4')) :
    2 * tt ≤ 12 + (g4 + g3 + g2 + g1 + g0) ∧
    0 + w0 + 2 * tt ≤ 12 + (0 + p0') + (g4 + g3 + g2 + g1) ∧
    0 + w0 + w1 + 2 * tt ≤ 12 + (0 + p0' + p1') + (g4 + g3 + g2) ∧
    0 + w0 + w1 + w2 + 2 * tt ≤ 12 + (0 + p0' + p1' + p2') + (g4 + g3) ∧
    0 + w0 + w1 + w2 + w3 + 2 * tt ≤ 12 + (0 + p0' + p1' + p2' + p3') + g4 ∧
    0 + w0 + w1 + w2 + w3 + w4 + 2 * tt ≤ 12 + (0 + p0' + p1' + p2' + p3' + p4') + 0 := by
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma a0_hsum_p {m0' m1' m2' m3' m4' p0' p1' p2' p3' p4' mP : Nat}
    (h0 : p0' ≤ m0') (h1 : p1' ≤ m1') (h2 : p2' ≤ m2') (h3 : p3' ≤ m3') (h4 : p4' ≤ m4')
    (hm : mP ≤ p0' + p1' + p2' + p3' + p4') :
    mP ≤ m4' + m3' + m2' + m1' + m0' ∧
    mP ≤ 0 + p0' + (m4' + m3' + m2' + m1') ∧
    mP ≤ 0 + p0' + p1' + (m4' + m3' + m2') ∧
    mP ≤ 0 + p0' + p1' + p2' + (m4' + m3') ∧
    mP ≤ 0 + p0' + p1' + p2' + p3' + m4' ∧
    mP ≤ 0 + p0' + p1' + p2' + p3' + p4' + 0 := by
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma a0_mp_le4 (a b c d e : Nat) : maxPzE0 a b c d e ≤ 4 := by
  unfold maxPzE0; dsimp only; split_ifs <;> omega

private lemma a0_hov_ok (b : Bool) (ua ub pa ra pb rb : Nat) (hpb4 : pb ≤ 4)
    (h : b = true → 7 + ovOf pa ra pb rb ≤ ua + ub) :
    (!b || decide (7 + (if ra == 5 then pa else 0) ≤ ua + ub)) = true ∧
    (rb = 5 → pb ≤ if b then ua + ub - 7 else 4) := by
  unfold ovOf at h
  cases b
  · exact ⟨by simp, fun _ => by simp; omega⟩
  · have h1 := h rfl; simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
    exact ⟨by omega, fun hrb => by subst hrb; simp at h1 ⊢; omega⟩

private lemma a0_add4_le4 {a b c d : Nat} (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1) :
    a + b + c + d ≤ 4 := by omega

private lemma a0_add3_le4 {a b c : Nat} (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    a + b + c ≤ 4 := by omega

private lemma a0_degW_le4 {ew : Nat} (hew : ew ≤ 511) :
    degW ew 0 ≤ 4 ∧ degW ew 1 ≤ 4 ∧ degW ew 2 ≤ 4 ∧ degW ew 3 ≤ 4 ∧ degW ew 4 ≤ 4 := by
  have hbm9 := bit_mask9_props ew hew
  have hb : ∀ x : Bool, b2n x ≤ 1 := fun x => by cases x <;> decide
  rw [hbm9.2.1, hbm9.2.2.1, hbm9.2.2.2.1, hbm9.2.2.2.2.1, hbm9.2.2.2.2.2]
  exact ⟨a0_add4_le4 (hb _) (hb _) (hb _) (hb _),
         a0_add4_le4 (hb _) (hb _) (hb _) (hb _),
         a0_add4_le4 (hb _) (hb _) (hb _) (hb _),
         a0_add3_le4 (hb _) (hb _) (hb _),
         a0_add3_le4 (hb _) (hb _) (hb _)⟩

private lemma a0_leafFast_minP {m0 m1 m2 ew badE td0 td1 td2 td3 td4 qd0 qd1 qd2 qd3 qd4
    bp0 bp1 bp2 bp3 bp4 tMin0 tMin1 tMin2 ttMin c2Base
    p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 sp0 P eRYW : Nat}
    (hP16 : P ≤ 16)
    (hlf : checkLeafE0Fast m0 m1 m2 ew badE td0 td1 td2 td3 td4 qd0 qd1 qd2 qd3 qd4
      bp0 bp1 bp2 bp3 bp4 tMin0 tMin1 tMin2 ttMin c2Base
      p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 sp0 P eRYW = true) :
    minPTbl c2Base ≤ P := by
  unfold checkLeafE0Fast at hlf; dsimp only at hlf
  split at hlf
  · exact absurd hlf Bool.false_ne_true
  · split at hlf
    · exact absurd hlf Bool.false_ne_true
    · rename_i hmt hmr
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hmr
      exact minPTbl_le (Nat.min_le_left 4 _) hP16
        ((Nat.min_le_left _ _).trans (Nat.sub_le_sub_right (Nat.min_le_left _ _) 3)) hmr.2

private lemma a0_leaf_extract {m0 m1 m2 ew badE p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 : Nat}
    (hleaf : checkLeafE0 m0 m1 m2 ew badE p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 = true) :
    15 + (r0 + 1 + p0 + (r0 - degW ew 0) + p0) + (r1 + 1 + p1 + (r1 - degW ew 1) + p1) +
      (r2 + 1 + p2 + (r2 - degW ew 2) + p2) + (r3 + p3 + (r3 - degW ew 3) + p3) + (r4 + p4 + (r4 - degW ew 4) + p4) ≤ 72 ∧
    (r0 + pop3 (buW m0 m1 m2 0) + p0 + (r0 - degW ew 0)) +
      (r1 + pop3 (buW m0 m1 m2 1) + p1 + (r1 - degW ew 1)) +
      (r2 + pop3 (buW m0 m1 m2 2) + p2 + (r2 - degW ew 2)) +
      (r3 + pop3 (buW m0 m1 m2 3) + p3 + (r3 - degW ew 3)) +
      (r4 + pop3 (buW m0 m1 m2 4) + p4 + (r4 - degW ew 4)) ≤ 61 - ((3 - pop5 m0) + (3 - pop5 m1) + (3 - pop5 m2)) ∧
    p0 + p1 + p2 + p3 + p4 ≤ 16 ∧
    (r0 - degW ew 0) + (r1 - degW ew 1) + (r2 - degW ew 2) + (r3 - degW ew 3) + (r4 - degW ew 4) +
      2 * ((3 - pop5 m0) + (3 - pop5 m1) + (3 - pop5 m2)) ≤ 12 + (p0 + p1 + p2 + p3 + p4) ∧
    checkLeafE0Fast m0 m1 m2 ew badE
      (tdW m0 m1 m2 0) (tdW m0 m1 m2 1) (tdW m0 m1 m2 2) (tdW m0 m1 m2 3) (tdW m0 m1 m2 4)
      (qdW m0 m1 m2 0) (qdW m0 m1 m2 1) (qdW m0 m1 m2 2) (qdW m0 m1 m2 3) (qdW m0 m1 m2 4)
      (pop3 (buW m0 m1 m2 0)) (pop3 (buW m0 m1 m2 1)) (pop3 (buW m0 m1 m2 2)) (pop3 (buW m0 m1 m2 3)) (pop3 (buW m0 m1 m2 4))
      (3 - pop5 m0) (3 - pop5 m1) (3 - pop5 m2)
      ((3 - pop5 m0) + (3 - pop5 m1) + (3 - pop5 m2))
      (c2 (3 - pop5 m0) + c2 (3 - pop5 m1) + c2 (3 - pop5 m2))
      p0 p1 p2 p3 p4 r0 r1 r2 r3 r4
      (15 + (r0 + 1 + p0 + (r0 - degW ew 0) + p0) + (r1 + 1 + p1 + (r1 - degW ew 1) + p1) +
        (r2 + 1 + p2 + (r2 - degW ew 2) + p2) + (r3 + p3 + (r3 - degW ew 3) + p3) + (r4 + p4 + (r4 - degW ew 4) + p4))
      (p0 + p1 + p2 + p3 + p4)
      ((r0 - degW ew 0) + (r1 - degW ew 1) + (r2 - degW ew 2) + (r3 - degW ew 3) + (r4 - degW ew 4)) = true := by
  unfold checkLeafE0 at hleaf; dsimp only at hleaf
  split at hleaf
  · exact absurd hleaf Bool.false_ne_true
  · split at hleaf
    · exact absurd hleaf Bool.false_ne_true
    · split at hleaf
      · exact absurd hleaf Bool.false_ne_true
      · rename_i h1 h2 h3
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at h1 h2 h3
        exact ⟨h1.1, h1.2, h2, h3, hleaf⟩

private lemma a0_p16_prefixes {p0 p1 p2 p3 p4 : Nat} (h : p0 + p1 + p2 + p3 + p4 ≤ 16) :
    0 + p0 ≤ 16 ∧ 0 + p0 + p1 ≤ 16 ∧ 0 + p0 + p1 + p2 ≤ 16 ∧ 0 + p0 + p1 + p2 + p3 ≤ 16 := by
  refine ⟨by omega, by omega, by omega, by omega⟩


private lemma a0_nok1 {b : Bool} {m : Nat} (h : b = true ∨ 0 < m) : (!b && (m == 0)) = false := by
  cases b
  · rcases h with h | h
    · contradiction
    · simp [Nat.ne_of_gt h]
  · rfl

private lemma a0_nok5 {b0 b1 b2 b3 b4 : Bool} {m0 m1 m2 m3 m4 : Nat}
    (h0 : b0 = true ∨ 0 < m0) (h1 : b1 = true ∨ 0 < m1) (h2 : b2 = true ∨ 0 < m2)
    (h3 : b3 = true ∨ 0 < m3) (h4 : b4 = true ∨ 0 < m4) :
    ((!b0 && (m0 == 0)) || (!b1 && (m1 == 0)) || (!b2 && (m2 == 0)) || (!b3 && (m3 == 0)) || (!b4 && (m4 == 0))) = false := by
  simp only [a0_nok1 h0, a0_nok1 h1, a0_nok1 h2, a0_nok1 h3, a0_nok1 h4, Bool.or_false]

private lemma a0_huf (td tdL qd p r eW : Nat)
    (h : p = 0 ∧ r = eW ∨ p > 0 ∧ r = 5 ∨ p > 0 ∧ r = 6) :
    (if p = 0 then uhOf0 td tdL qd eW else if r = 5 then uhOf0 td tdL qd 5 else uhOf0 td tdL qd 6) = uhOf0 td tdL qd r := by
  rcases h with ⟨rfl, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · simp
  · simp [Nat.ne_of_gt h]
  · simp [Nat.ne_of_gt h]

set_option maxHeartbeats 1600000 in
private lemma checkTripleE0_sound {m0 m1 m2 ew p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 : Nat}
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
      p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 = true) :
    checkTripleE0 m0 m1 m2 = true := by
  have hp0_4 : p0 ≤ 4 := hp0.trans (a0_mp_le4 _ _ _ _ _)
  have hp1_4 : p1 ≤ 4 := hp1.trans (a0_mp_le4 _ _ _ _ _)
  have hp2_4 : p2 ≤ 4 := hp2.trans (a0_mp_le4 _ _ _ _ _)
  have hp3_4 : p3 ≤ 4 := hp3.trans (a0_mp_le4 _ _ _ _ _)
  have hp4_4 : p4 ≤ 4 := hp4.trans (a0_mp_le4 _ _ _ _ _)
  have hbm9 := bit_mask9_props ew hew
  have he_le4 := a0_degW_le4 hew
  obtain ⟨hsp0_72, hru_lim, hP16, hhb_lo, hleaf_fast⟩ := a0_leaf_extract hleaf
  have hminP_le := a0_leafFast_minP hP16 hleaf_fast
  have hp16p := a0_p16_prefixes hP16
  obtain ⟨hc0_c, hc0_ok, hc0_p, hc0_g, hc0_pd, hc0_ru⟩ := validW_to_clamp hp0_4 he_le4.1 hr0 hv0
  obtain ⟨hc1_c, hc1_ok, hc1_p, hc1_g, hc1_pd, hc1_ru⟩ := validW_to_clamp hp1_4 he_le4.2.1 hr1 hv1
  obtain ⟨hc2_c, hc2_ok, hc2_p, hc2_g, hc2_pd, hc2_ru⟩ := validW_to_clamp hp2_4 he_le4.2.2.1 hr2 hv2
  obtain ⟨hc3_c, hc3_ok, hc3_p, hc3_g, hc3_pd, hc3_ru⟩ := validW_to_clamp hp3_4 he_le4.2.2.2.1 hr3 hv3
  obtain ⟨hc4_c, hc4_ok, hc4_p, hc4_g, hc4_pd, hc4_ru⟩ := validW_to_clamp hp4_4 he_le4.2.2.2.2 hr4 hv4

  have hpds := a0_hsum_pd hc0_pd hc1_pd hc2_pd hc3_pd hc4_pd hsp0_72 hminP_le
  have hrus := a0_hsum_ru hc0_ru hc1_ru hc2_ru hc3_ru hc4_ru hru_lim hminP_le
  have hgs := a0_hsum_g hc0_g hc1_g hc2_g hc3_g hc4_g hhb_lo
  have hps := a0_hsum_p hc0_p hc1_p hc2_p hc3_p hc4_p hminP_le
  clear hc0_pd hc1_pd hc2_pd hc3_pd hc4_pd hc0_ru hc1_ru hc2_ru hc3_ru hc4_ru hc0_g hc1_g hc2_g hc3_g hc4_g hc0_p hc1_p hc2_p hc3_p hc4_p
  have hd_all := (disj10_iff _ _).mp hdisj
  unfold checkTripleE0 checkT0 go0
  refine anyF_eq_true (hd_all 0 (by decide)) ?_; unfold go1
  refine anyF_eq_true (hd_all 1 (by decide)) ?_; unfold go2
  refine anyF_eq_true (hd_all 2 (by decide)) ?_; unfold go3
  refine anyF_eq_true (hd_all 3 (by decide)) ?_; unfold go4
  refine anyF_eq_true (hd_all 4 (by decide)) ?_; unfold go5
  refine anyF_eq_true (hd_all 5 (by decide)) ?_; unfold go6
  refine anyF_eq_true (hd_all 6 (by decide)) ?_; unfold go7
  refine anyF_eq_true (hd_all 7 (by decide)) ?_
  refine anyF_eq_true (hd_all 8 (by decide)) ?_
  unfold checkEwE0 mkCtx; dsimp only [Ctx.m0, Ctx.m1, Ctx.m2, Ctx.forbE, Ctx.td0, Ctx.td1, Ctx.td2, Ctx.td3, Ctx.td4, Ctx.qd0, Ctx.qd1, Ctx.qd2, Ctx.qd3, Ctx.qd4, Ctx.bp0, Ctx.bp1, Ctx.bp2, Ctx.bp3, Ctx.bp4, Ctx.cap0, Ctx.cap1, Ctx.cap2, Ctx.cap3, Ctx.cap4, Ctx.u50, Ctx.u51, Ctx.u52, Ctx.u53, Ctx.u54, Ctx.u60, Ctx.u61, Ctx.u62, Ctx.u63, Ctx.u64, Ctx.tMin0, Ctx.tMin1, Ctx.tMin2, Ctx.ttMin, Ctx.ruLim, Ctx.c2Base, Ctx.minP]
  rw [← hbm9.2.1, ← hbm9.2.2.1, ← hbm9.2.2.2.1, ← hbm9.2.2.2.2.1, ← hbm9.2.2.2.2.2, ← hbm9.1]
  refine a0_if_not_b (a0_nok5 hc0_ok hc1_ok hc2_ok hc3_ok hc4_ok) ?_
  refine a0_if_not_b (by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
    exact ⟨⟨⟨hps.1, hgs.1⟩, hpds.1⟩, hrus.1⟩) ?_
  have hu0_eq := a0_huf (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) p0 r0 (degW ew 0) (by rcases hc0_c with ⟨a,b,_⟩|⟨a,b,_⟩|⟨a,b,_⟩ <;> [exact Or.inl ⟨a,b⟩; exact Or.inr (Or.inl ⟨a,b⟩); exact Or.inr (Or.inr ⟨a,b⟩)])
  have hu1_eq := a0_huf (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) p1 r1 (degW ew 1) (by rcases hc1_c with ⟨a,b,_⟩|⟨a,b,_⟩|⟨a,b,_⟩ <;> [exact Or.inl ⟨a,b⟩; exact Or.inr (Or.inl ⟨a,b⟩); exact Or.inr (Or.inr ⟨a,b⟩)])
  have hu2_eq := a0_huf (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) p2 r2 (degW ew 2) (by rcases hc2_c with ⟨a,b,_⟩|⟨a,b,_⟩|⟨a,b,_⟩ <;> [exact Or.inl ⟨a,b⟩; exact Or.inr (Or.inl ⟨a,b⟩); exact Or.inr (Or.inr ⟨a,b⟩)])
  have hu3_eq := a0_huf (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) p3 r3 (degW ew 3) (by rcases hc3_c with ⟨a,b,_⟩|⟨a,b,_⟩|⟨a,b,_⟩ <;> [exact Or.inl ⟨a,b⟩; exact Or.inr (Or.inl ⟨a,b⟩); exact Or.inr (Or.inr ⟨a,b⟩)])
  have hu4_eq := a0_huf (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) p4 r4 (degW ew 4) (by rcases hc4_c with ⟨a,b,_⟩|⟨a,b,_⟩|⟨a,b,_⟩ <;> [exact Or.inl ⟨a,b⟩; exact Or.inr (Or.inl ⟨a,b⟩); exact Or.inr (Or.inr ⟨a,b⟩)])
  refine anyClamp_eq_true he_le4.1 ?_ hp16p.1 hpds.2.1 hrus.2.1 hps.2.1 hgs.2.1 ?_
  · rcases hc0_c with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
    · exact Or.inl ⟨a, b, c, rfl⟩
    · exact Or.inr (Or.inl ⟨a, b, c, rfl, hp0_4⟩)
    · exact Or.inr (Or.inr ⟨a, b, c, rfl⟩)
  rw [hu0_eq]
  refine anyClamp_eq_true he_le4.2.1 ?_ hp16p.2.1 hpds.2.2.1 hrus.2.2.1 hps.2.2.1 hgs.2.2.1 ?_
  · have h01 := a0_hov_ok _ _ _ _ _ _ _ hp1_4 hov01
    rcases hc1_c with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
    · exact Or.inl ⟨a, b, c, by subst b; exact h01.1⟩
    · exact Or.inr (Or.inl ⟨a, b, c, by subst b; exact h01.1, by subst b; exact h01.2 rfl⟩)
    · exact Or.inr (Or.inr ⟨a, b, c, by subst b; exact h01.1⟩)
  rw [hu1_eq]
  refine anyClamp_eq_true he_le4.2.2.1 ?_ hp16p.2.2.1 hpds.2.2.2.1 hrus.2.2.2.1 hps.2.2.2.1 hgs.2.2.2.1 ?_
  · have h02 := a0_hov_ok _ _ _ _ _ _ _ hp2_4 hov02; have h12 := a0_hov_ok _ _ _ _ _ _ _ hp2_4 hov12
    rcases hc2_c with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
    · exact Or.inl ⟨a, b, c, by subst b; exact (Bool.and_eq_true _ _).mpr ⟨h02.1, h12.1⟩⟩
    · exact Or.inr (Or.inl ⟨a, b, c, by subst b; exact (Bool.and_eq_true _ _).mpr ⟨h02.1, h12.1⟩, by subst b; exact Nat.le_min.mpr ⟨h02.2 rfl, h12.2 rfl⟩⟩)
    · exact Or.inr (Or.inr ⟨a, b, c, by subst b; exact (Bool.and_eq_true _ _).mpr ⟨h02.1, h12.1⟩⟩)
  rw [hu2_eq]
  refine anyClamp_eq_true he_le4.2.2.2.1 ?_ hp16p.2.2.2 hpds.2.2.2.2.1 hrus.2.2.2.2.1 hps.2.2.2.2.1 hgs.2.2.2.2.1 ?_
  · have h03 := a0_hov_ok _ _ _ _ _ _ _ hp3_4 hov03; have h13 := a0_hov_ok _ _ _ _ _ _ _ hp3_4 hov13; have h23 := a0_hov_ok _ _ _ _ _ _ _ hp3_4 hov23
    rcases hc3_c with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
    · exact Or.inl ⟨a, b, c, by subst b; exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨h03.1, h13.1⟩, h23.1⟩⟩
    · exact Or.inr (Or.inl ⟨a, b, c, by subst b; exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨h03.1, h13.1⟩, h23.1⟩, by subst b; exact Nat.le_min.mpr ⟨h03.2 rfl, Nat.le_min.mpr ⟨h13.2 rfl, h23.2 rfl⟩⟩⟩)
    · exact Or.inr (Or.inr ⟨a, b, c, by subst b; exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨h03.1, h13.1⟩, h23.1⟩⟩)
  refine anyClamp_eq_true he_le4.2.2.2.2 ?_ (by simpa [Nat.zero_add] using hP16) hpds.2.2.2.2.2 hrus.2.2.2.2.2 hps.2.2.2.2.2 hgs.2.2.2.2.2 ?_
  · have h04 := a0_hov_ok _ _ _ _ _ _ _ hp4_4 hov04; have h14 := a0_hov_ok _ _ _ _ _ _ _ hp4_4 hov14; have h24 := a0_hov_ok _ _ _ _ _ _ _ hp4_4 hov24
    rcases hc4_c with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
    · exact Or.inl ⟨a, b, c, by subst b; exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨h04.1, h14.1⟩, h24.1⟩⟩
    · exact Or.inr (Or.inl ⟨a, b, c, by subst b; exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨h04.1, h14.1⟩, h24.1⟩, by subst b; exact Nat.le_min.mpr ⟨h04.2 rfl, Nat.le_min.mpr ⟨h14.2 rfl, h24.2 rfl⟩⟩⟩)
    · exact Or.inr (Or.inr ⟨a, b, c, by subst b; exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨h04.1, h14.1⟩, h24.1⟩⟩)
  simp only [Nat.zero_add]; exact hleaf_fast


end A0E0Decide

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 :=
  ⟨@A0E0Decide.checkLeafE0_sound, @A0E0Decide.checkTripleE0_sound⟩
