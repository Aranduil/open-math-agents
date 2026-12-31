import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1
open private A0E0Decide.CheckLeafE0Sound A0E0Decide.CheckTripleE0Sound from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1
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


end A0E0Decide



namespace E19H4Absorb7Pd9H2_H1
open Finset E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H1 E19H4Absorb7Pd9H2 A0E0Decide
open scoped Classical

private lemma c2_eq_choose (n : Nat) : c2 n = n.choose 2 := by
  unfold c2; rw [Nat.choose_two_right]

private lemma minC2_le_sum {α : Type*} (s : Finset α) (f : α → Nat)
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

private lemma card_eq_four_ext {α : Type*} [DecidableEq α] {s : Finset α} (h : s.card = 4) :
    ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ s = {a, b, c, d} := by
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < s.card)
  have h3 : (s.erase a).card = 3 := by rw [card_erase_of_mem ha, h]
  obtain ⟨b, c, d, hbc, hbd, hcd, heq⟩ := card_eq_three.mp h3
  have hab : a ≠ b := (mem_erase.mp (heq.symm ▸ (by simp : b ∈ ({b, c, d} : Finset α)))).1.symm
  have hac : a ≠ c := (mem_erase.mp (heq.symm ▸ (by simp : c ∈ ({b, c, d} : Finset α)))).1.symm
  have had : a ≠ d := (mem_erase.mp (heq.symm ▸ (by simp : d ∈ ({b, c, d} : Finset α)))).1.symm
  exact ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, by rw [← insert_erase ha, heq]⟩

private lemma pairIdx_eq_pair {a1 b1 a2 b2 : Fin 5} (h1 : a1 ≠ b1) (h2 : a2 ≠ b2)
    (h : pairIdx a1.1 b1.1 = pairIdx a2.1 b2.1) : ({a1, b1} : Finset (Fin 5)) = {a2, b2} := by
  have hAll : ∀ x1 y1 x2 y2 : Fin 5, x1 ≠ y1 → x2 ≠ y2 → pairIdx x1.1 y1.1 = pairIdx x2.1 y2.1 →
      (x1 = x2 ∧ y1 = y2) ∨ (x1 = y2 ∧ y1 = x2) := by decide
  rcases hAll a1 b1 a2 b2 h1 h2 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Finset.pair_comm _ _

private lemma or_decide_eq (p q : Prop) [Decidable p] [Decidable q] :
    (decide p || decide q) = decide (p ∨ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private lemma bit_buW_val (m0 m1 m2 : Nat) (k : Fin 5) (j : Fin 3) :
    bit (buW m0 m1 m2 k.1) j.1 =
      (decide (k.1 = j.1) || match j with | 0 => bit m0 k.1 | 1 => bit m1 k.1 | 2 => bit m2 k.1) := by
  have h3 (a b c : Bool) := (bit_mask3 a b c).2
  have h0e (b c : Bool) : 1 + 2 * b2n b + 4 * b2n c = b2n true + 2 * b2n b + 4 * b2n c := rfl
  have h1e (a c : Bool) : 2 + b2n a + 4 * b2n c = b2n a + 2 * b2n true + 4 * b2n c := by cases a <;> cases c <;> decide
  have h2e (a b : Bool) : 4 + b2n a + 2 * b2n b = b2n a + 2 * b2n b + 4 * b2n true := by cases a <;> cases b <;> decide
  fin_cases k <;> fin_cases j <;> simp only [buW]
  · rw [h0e, (h3 true _ _).1]; rfl
  · rw [h0e, (h3 true _ _).2.1]; rfl
  · rw [h0e, (h3 true _ _).2.2]; rfl
  · rw [h1e, (h3 _ true _).1]; rfl
  · rw [h1e, (h3 _ true _).2.1]; rfl
  · rw [h1e, (h3 _ true _).2.2]; rfl
  · rw [h2e, (h3 _ _ true).1]; rfl
  · rw [h2e, (h3 _ _ true).2.1]; rfl
  · rw [h2e, (h3 _ _ true).2.2]; rfl
  · rw [(h3 _ _ _).1]; rfl
  · rw [(h3 _ _ _).2.1]; rfl
  · rw [(h3 _ _ _).2.2]; rfl
  · rw [(h3 _ _ _).1]; rfl
  · rw [(h3 _ _ _).2.1]; rfl
  · rw [(h3 _ _ _).2.2]; rfl


private lemma a0_maskForb_bits (m : Nat) :
    bit (maskForb m) 0 = (bit m 0 && bit m 1) ∧ bit (maskForb m) 1 = (bit m 0 && bit m 2) ∧
    bit (maskForb m) 2 = (bit m 0 && bit m 3) ∧ bit (maskForb m) 3 = (bit m 0 && bit m 4) ∧
    bit (maskForb m) 4 = (bit m 1 && bit m 2) ∧ bit (maskForb m) 5 = (bit m 1 && bit m 3) ∧
    bit (maskForb m) 6 = (bit m 1 && bit m 4) ∧ bit (maskForb m) 7 = (bit m 2 && bit m 3) ∧
    bit (maskForb m) 8 = (bit m 2 && bit m 4) ∧ bit (maskForb m) 9 = (bit m 3 && bit m 4) := by
  unfold maskForb; cases bit m 0 <;> cases bit m 1 <;> cases bit m 2 <;> cases bit m 3 <;> cases bit m 4 <;> decide

private lemma a0_maskForb_pair (x1 x2 : Fin 5) (hne : x1 ≠ x2) (m : Nat) :
    bit (maskForb m) (pairIdx x1.1 x2.1) = (bit m x1.1 && bit m x2.1) := by
  have hm := a0_maskForb_bits m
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

private lemma a0_pairIdx_lt10 (a b : Fin 5) (hab : a ≠ b) : pairIdx a.1 b.1 < 10 := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

private lemma a0_ite_eq_b2n (p : Prop) [Decidable p] {b : Bool} (h : b = decide p) :
    (if p then 1 else 0) = b2n b := by
  rw [h]; by_cases hp : p <;> simp [b2n, hp]
private lemma a0_ite_and_eq_b2n (a : Nat) (p : Prop) [Decidable p] {b : Bool} (h : b = decide p) :
    (if a = 4 ∧ p then 1 else 0) = b2n ((a == 4) && b) := by
  rw [h]; by_cases h1 : a = 4 <;> by_cases h2 : p <;> simp [b2n, h1, h2]
private lemma a0_ite_and2_eq_b2n (p q : Prop) [Decidable p] [Decidable q] {b1 b2 : Bool}
    (h1 : b1 = decide p) (h2 : b2 = decide q) :
    (if p ∧ q then 1 else 0) = b2n (b1 && b2) := by
  rw [h1, h2]; by_cases hp : p <;> by_cases hq : q <;> simp [b2n, hp, hq]

private lemma a0_bit512_pairIdx (a b : Fin 5) (hab : a ≠ b) (h34 : ¬((a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3))) :
    bit 512 (pairIdx a.1 b.1) = false := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | (exfalso; exact h34 (by decide)) | decide

private lemma a0_eOf_pair (f : Fin 5 → Fin 5 → Bool) (hsym : ∀ a b, f a b = f b a) (h34 : f 3 4 = false)
    (a b : Fin 5) (hab : a ≠ b) :
    (match pairIdx a.1 b.1 with
      | 0 => f 0 1 | 1 => f 0 2 | 2 => f 0 3 | 3 => f 0 4
      | 4 => f 1 2 | 5 => f 1 3 | 6 => f 1 4 | 7 => f 2 3 | 8 => f 2 4 | _ => false) = f a b := by
  fin_cases a <;> fin_cases b <;>
    first | exact absurd rfl hab | rfl | exact hsym _ _ | exact h34.symm | exact (hsym 3 4 ▸ h34).symm

private lemma a0_and3_pair_match (a b : Fin 5) (f : Fin 5 → Nat) (hab : a ≠ b)
    (hnz : and3 (f a) (f b) ≠ 0) :
    (match pairIdx a.1 b.1 with
      | 0 => and3 (f 0) (f 1) != 0 | 1 => and3 (f 0) (f 2) != 0 | 2 => and3 (f 0) (f 3) != 0 | 3 => and3 (f 0) (f 4) != 0
      | 4 => and3 (f 1) (f 2) != 0 | 5 => and3 (f 1) (f 3) != 0 | 6 => and3 (f 1) (f 4) != 0 | 7 => and3 (f 2) (f 3) != 0
      | 8 => and3 (f 2) (f 4) != 0 | _ => and3 (f 3) (f 4) != 0) = true := by
  have hcomm_and : ∀ x y, and3 x y = and3 y x := fun x y => by unfold and3; simp [Bool.and_comm]
  have h1 : ∀ x y, and3 x y ≠ 0 → (and3 x y != 0) = true := fun _ _ h => bne_iff_ne.mpr h
  have h2 : ∀ x y, and3 x y ≠ 0 → (and3 y x != 0) = true := fun x y h => bne_iff_ne.mpr (hcomm_and x y ▸ h)
  fin_cases a <;> fin_cases b <;>
    first | exact absurd rfl hab | exact h1 _ _ hnz | exact h2 _ _ hnz

private lemma a0_tdW_fin (m0 m1 m2 : Nat) (k : Fin 5) :
    tdW m0 m1 m2 k.1 =
      (if k.1 = 0 then 0 else b2n (bit m0 k.1)) +
      (if k.1 = 1 then 0 else b2n (bit m1 k.1)) +
      (if k.1 = 2 then 0 else b2n (bit m2 k.1)) := by
  fin_cases k <;> simp [tdW]

private lemma a0_hw_all_arith {td tdL qd bu eW ba r p u mf fu rd acv tdM qdM ucard tcF0 uF0 nwY : Nat}
    (hdbx : rd + acv + 2 * tdM + 2 * tdL + qdM ≤ 11)
    (huc : ucard = tdM + acv) (hpd9 : rd + acv ≤ 9)
    (hqd : qd ≤ qdM) (htd : td + tcF0 ≤ tdM)
    (hrle : r ≤ rd) (hdeg_le : eW ≤ r)
    (hnb : eW + nwY = rd) (hnwp : nwY + p ≤ 6) (hnwl : r - eW ≤ nwY)
    (hF0s : p + tcF0 ≤ uF0 ∧ uF0 ≤ 4) (hmf : mf ≤ uF0)
    (hba_ac : ba + p + fu ≤ acv) (husp : uF0 + pop3 u = ucard)
    (hu7 : ucard ≤ 7) (hpop_bu : pop3 bu ≤ pop3 u)
    (hr56 : 0 < p → 5 ≤ rd ∧ rd ≤ 6)
    (hr_rng : (if 0 < p then 5 else eW) ≤ r ∧ r ≤ (if 0 < p then 6 else eW)) :
    let ma := maxAcW td tdL qd r
    let na := max (ba + p + fu) (2 * (pop3 u + mf) + r + 2 * tdL + qd - 11)
    let uh := min 7 (min (4 + pop3 u) ((11 - r - 2 * tdL - qd + ma) / 2))
    p ≤ maxPzE0 td tdL qd eW ba ∧
    ((if 0 < p then 5 else eW) ≤ r ∧ r ≤ (if 0 < p then 6 else eW)) ∧
    validW td tdL qd bu eW ba p r = true ∧
    na ≤ acv ∧ acv ≤ ma ∧
    pop3 u + mf ≤ ucard ∧ ucard ≤ uh ∧
    uh ≤ uhOf0 td tdL qd r ∧
    r + 2 * tdL + qd + pop3 u + td + p + 2 * tcF0 ≤ 11 ∧
    tcF0 ≤ min (4 - p) ((11 - r - 2 * tdL - qd - pop3 u - td - p) / 2) := by
  intro ma na uh
  have hcap_le : rd + acv ≤ capW td tdL qd := by unfold capW; omega
  have hac_le_ma : acv ≤ ma := by unfold ma maxAcW; omega
  have hna_le_ac : na ≤ acv := by dsimp only [na]; omega
  have h2u_le : 2 * ucard ≤ 11 - r - 2 * tdL - qd + ma := by omega
  have hu_le_uh : ucard ≤ uh := by dsimp only [uh]; omega
  have huh_le : uh ≤ uhOf0 td tdL qd r := by dsimp only [uh]; unfold uhOf0; omega
  have hr11 : r + 2 * tdL + qd + pop3 u + td + p + 2 * tcF0 ≤ 11 := by omega
  have hp_max : p ≤ maxPzE0 td tdL qd eW ba := by
    unfold maxPzE0
    by_cases hp0 : p = 0
    · rw [hp0]; exact Nat.zero_le _
    · have h56 := hr56 (by omega)
      rw [if_pos (by omega)]; omega
  have hval : validW td tdL qd bu eW ba p r = true := by
    unfold validW; dsimp only
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    have h1 : pop3 bu + p ≤ ucard := by omega
    have h2 : uh ≤ min 7 ((11 - r - 2 * tdL - qd + (capW td tdL qd - r)) / 2) := by
      dsimp only [uh, ma, maxAcW]; omega
    exact ⟨⟨⟨⟨hdeg_le, by omega⟩, by omega⟩, by omega⟩, by omega⟩
  exact ⟨hp_max, hr_rng, hval, hna_le_ac, hac_le_ma, by omega, hu_le_uh, huh_le, hr11, by omega⟩


set_option maxHeartbeats 800000 in
private lemma a0_e0_forced_WY
    {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} {A : Assign} (hA : Valid c A) {x : V}
    {ws : Fin 5 → V} {is : Fin 3 → I} {Bs : Fin 3 → ↑(Triples M)}
    (hws_inj : Function.Injective ws) (his_inj : Function.Injective is)
    (hws_W : ∀ k : Fin 5, ws k ∈ (univ : B) \ insert x (nb (remaining M A) x))
    (hWeq : (univ : B) \ insert x (nb (remaining M A) x) = {ws 0, ws 1, ws 2, ws 3, ws 4})
    (husedx : used c A x = {is 0, is 1, is 2})
    (hw34_notP : ({ws 3, ws 4} : B) ∉ Pairs M)
    (hA_xw : ∀ j : Fin 3, (({x, ws ⟨j.1, by omega⟩} : B), is j) ∈ A)
    (hBs_c : ∀ j : Fin 3, c (Bs j) = is j)
    {m0 m1 m2 ew forbE badE csz2 u0 u1 u2 u3 u4 : Nat}
    (hm_bits : ∀ (j : Fin 3) (k : Fin 5), bit (match j.1 with | 0 => m0 | 1 => m1 | _ => m2) k.1 = decide (ws k ∈ (Bs j).1))
    (hew511 : ew ≤ 511)
    (hew_pair : ∀ (a b : Fin 5), a ≠ b → bit ew (pairIdx a.1 b.1) = decide (({ws a, ws b} : B) ∈ remaining M A))
    (hforb_le : forbE ≤ 1023)
    (hu_bit : ∀ (k : Fin 5) (j : Fin 3), bit (match k.1 with | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | _ => u4) j.1 = decide (is j ∈ used c A (ws k)))
    (hcsz_bit : ∀ j : Fin 3, bit csz2 j.1 = decide (2 ≤ csz c (is j)))
    (hbu_bit : ∀ (k : Fin 5) (j : Fin 3), bit (buW m0 m1 m2 k.1) j.1 = decide (k.1 = j.1 ∨ ws k ∈ (Bs j).1))
    (hforbE_def : forbE = or10 512 (or10 (maskForb m0) (or10 (maskForb m1) (maskForb m2))))
    (hbadE_def : badE = or10 ew forbE)
    (hfu_pc : ∀ (k : Fin 5) (j : Fin 3),
      bit (diff3 (diff3 (match k.1 with | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | _ => u4) (buW m0 m1 m2 k.1)) csz2) j.1 = true →
      is j ∈ pc A (ws k) ∧ k.1 ≠ j.1 ∧ ws k ∉ (Bs j).1 ∧ csz c (is j) = 1)
    (hAU0_WY_sum : ((A.filter fun p => p.2 ∈ used c A x).filter fun p =>
        (p.1 ∩ ((univ : B) \ insert x (nb (remaining M A) x))).Nonempty ∧ (p.1 ∩ nb (remaining M A) x).Nonempty).card =
      (((A.filter fun p => p.2 ∈ used c A x).filter fun p =>
        (p.1 ∩ ((univ : B) \ insert x (nb (remaining M A) x))).Nonempty ∧ (p.1 ∩ nb (remaining M A) x).Nonempty).filter fun p => p.2 = is 0).card +
      (((A.filter fun p => p.2 ∈ used c A x).filter fun p =>
        (p.1 ∩ ((univ : B) \ insert x (nb (remaining M A) x))).Nonempty ∧ (p.1 ∩ nb (remaining M A) x).Nonempty).filter fun p => p.2 = is 1).card +
      (((A.filter fun p => p.2 ∈ used c A x).filter fun p =>
        (p.1 ∩ ((univ : B) \ insert x (nb (remaining M A) x))).Nonempty ∧ (p.1 ∩ nb (remaining M A) x).Nonempty).filter fun p => p.2 = is 2).card) :
    let Y := nb (remaining M A) x
    let W := (univ : B) \ insert x Y
    let uOf (k : Fin 5) : Nat := match k.1 with | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | _ => u4
    let fuOf (k : Fin 5) : Nat := diff3 (diff3 (uOf k) (buW m0 m1 m2 k.1)) csz2
    let AU0 := A.filter fun p => p.2 ∈ used c A x
    let AU0_WY := AU0.filter fun p => (p.1 ∩ W).Nonempty ∧ (p.1 ∩ Y).Nonempty
    let pcWY (j : Fin 3) : Nat := (AU0_WY.filter fun p => p.2 = is j).card
    (∀ k : Fin 5, needYv (fuOf 0) (fuOf 1) (fuOf 2) (fuOf 3) (fuOf 4) badE k.1 ≤ (AU0_WY.filter fun p => ws k ∈ p.1).card) ∧
    (∀ j : Fin 3, forcedAYc (fuOf 0) (fuOf 1) (fuOf 2) (fuOf 3) (fuOf 4) badE j.1 ≤ pcWY j) ∧
    sumForcedAY (fuOf 0) (fuOf 1) (fuOf 2) (fuOf 3) (fuOf 4) badE ≤ AU0_WY.card := by
  intro Y W uOf fuOf AU0 AU0_WY pcWY
  change W = {ws 0, ws 1, ws 2, ws 3, ws 4} at hWeq
  let mOf (j : Fin 3) : Nat := match j.1 with | 0 => m0 | 1 => m1 | _ => m2
  let E := remaining M A
  -- For each (k, j) with bit (fuOf k) j = true, there is a unique A-edge p_{k,j} of color is j at ws k!
  have hex_edge (k : Fin 5) (j : Fin 3) (hb : bit (fuOf k) j.1 = true) :
      ∃ p ∈ AU0, ws k ∈ p.1 ∧ p.2 = is j ∧
        ((p ∈ AU0_WY) ∨ ∃ k2 : Fin 5, k2 ≠ k ∧ bit (fuOf k2) j.1 = true ∧ !bit badE (pairIdx k.1 k2.1) = true ∧ p.1 = {ws k, ws k2}) := by
    obtain ⟨hpc, hkj, hnotB, hcsz1⟩ := hfu_pc k j hb
    obtain ⟨p, hpA, hkp, hpcj⟩ := mem_pc.mp hpc
    have hpU : p ∈ AU0 := mem_filter.mpr ⟨hpA, by rw [hpcj, husedx]; fin_cases j <;> simp⟩
    obtain ⟨v, hvk, hpeq⟩ := ends (pair2 (hA.1 p hpA).1) hkp
    have hvx : v ≠ x := fun h => by
      subst v
      have hne : p ≠ (({x, ws ⟨j.1, by omega⟩} : B), is j) := fun heq => by
        have hp1 : p.1 = ({x, ws ⟨j.1, by omega⟩} : B) := congrArg Prod.fst heq
        have : ws k ∈ ({x, ws ⟨j.1, by omega⟩} : B) := hp1 ▸ hkp
        rcases (show ws k = x ∨ ws k = ws ⟨j.1, by omega⟩ by simpa using this) with hx' | hkj'
        · exact (mem_sdiff.mp (hws_W k)).2 (hx' ▸ mem_insert_self _ _)
        · exact hkj (congrArg Fin.val (hws_inj hkj'))
      exact disjoint_left.mp ((hA.2 p hpA _ (hA_xw j) hne).2 hpcj) (by simp [hpeq] : x ∈ p.1) (by simp)
    by_cases hvY : v ∈ Y
    · exact ⟨p, hpU, hkp, hpcj, Or.inl (mem_filter.mpr ⟨hpU, ⟨ws k, mem_inter.mpr ⟨hkp, hws_W k⟩⟩, ⟨v, mem_inter.mpr ⟨by simp [hpeq], hvY⟩⟩⟩)⟩
    · have hvW : v ∈ W := mem_sdiff.mpr ⟨mem_univ v, by simp [hvx, hvY]⟩
      rw [hWeq] at hvW
      have hexk2 : ∃ k2 : Fin 5, v = ws k2 := by
        rcases (show v = ws 0 ∨ v = ws 1 ∨ v = ws 2 ∨ v = ws 3 ∨ v = ws 4 by simpa using hvW) with h | h | h | h | h
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
        · exact ⟨2, h⟩
        · exact ⟨3, h⟩
        · exact ⟨4, h⟩
      obtain ⟨k2, rfl⟩ := hexk2
      have hk2k : k2 ≠ k := fun h => hvk (congrArg ws h)
      have hnot_kj2 : k2.1 ≠ j.1 := fun h => by
        have hk2j : k2 = ⟨j.1, by omega⟩ := Fin.ext h
        have hne : p ≠ (({x, ws ⟨j.1, by omega⟩} : B), is j) := fun heq => by
          have hp1 : p.1 = ({x, ws ⟨j.1, by omega⟩} : B) := congrArg Prod.fst heq
          have : ws k ∈ ({x, ws ⟨j.1, by omega⟩} : B) := hp1 ▸ hkp
          rcases (show ws k = x ∨ ws k = ws ⟨j.1, by omega⟩ by simpa using this) with hx' | hkj'
          · exact (mem_sdiff.mp (hws_W k)).2 (hx' ▸ mem_insert_self _ _)
          · exact hkj (congrArg Fin.val (hws_inj hkj'))
        exact disjoint_left.mp ((hA.2 p hpA _ (hA_xw j) hne).2 hpcj) (by rw [← hk2j, hpeq]; simp : ws ⟨j.1, by omega⟩ ∈ p.1) (by simp)
      have hnotB2 : ws k2 ∉ (Bs j).1 := fun h =>
        disjoint_left.mp ((hA.1 p hpA).2 (Bs j) ((hBs_c j).trans hpcj.symm)) h (by simp [hpeq])
      have hfu2 : bit (fuOf k2) j.1 = true := by
        dsimp only [fuOf]; rw [bit_diff3_diff3 _ _ _ j.1 j.2, hu_bit k2 j, hbu_bit k2 j, hcsz_bit j]
        have hmem : is j ∈ used c A (ws k2) := mem_union_right _ (mem_pc.mpr ⟨p, hpA, by simp [hpeq], hpcj⟩)
        simp [hmem, hnot_kj2, hnotB2, hcsz1]
      have hnotBad : !bit badE (pairIdx k.1 k2.1) = true := by
        have hlt10 : pairIdx k.1 k2.1 < 10 := a0_pairIdx_lt10 k k2 hk2k.symm
        rw [Bool.not_eq_true', hbadE_def, bit_or10_eq ew forbE (by omega) hforb_le _ hlt10]
        simp only [decide_eq_false_iff_not, Bool.or_eq_true, not_or, Bool.not_eq_true]
        constructor
        · rw [hew_pair k k2 hk2k.symm, decide_eq_false_iff_not]
          exact fun hE => (mem_sdiff.mp hE).2 (mem_image.mpr ⟨p, hpA, hpeq⟩)
        · -- Not in forbE: not {ws 3, ws 4} and not inside any Bs c!
          have hpP : ({ws k, ws k2} : B) ∈ Pairs M := hpeq ▸ (hA.1 p hpA).1
          have hnot512 : bit 512 (pairIdx k.1 k2.1) = false :=
            a0_bit512_pairIdx k k2 hk2k.symm (by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exact hw34_notP hpP; exact hw34_notP (Finset.pair_comm (ws 4) (ws 3) ▸ hpP))
          have hnotM (c0 : Fin 3) : bit (maskForb (mOf c0)) (pairIdx k.1 k2.1) = false := by
            have hdisj_lin : ¬ (ws k ∈ (Bs c0).1 ∧ ws k2 ∈ (Bs c0).1) := fun ⟨ha, hb⟩ =>
              E19H4Absorb7Pd9.lin_disj_pair_triple hL hM (T := Bs c0) (hws_inj.ne hk2k.symm) ha hb hpP
            rw [a0_maskForb_pair k k2 hk2k.symm (mOf c0), hm_bits c0 k, hm_bits c0 k2]
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
            exact not_and_or.mp hdisj_lin
          rw [hforbE_def]
          rw [bit_or10_eq 512 _ (by omega) (or10_le _ _) _ hlt10, hnot512, Bool.false_or,
              bit_or10_eq (maskForb m0) _ (maskForb_le _) (or10_le _ _) _ hlt10,
              show bit (maskForb m0) _ = false from hnotM 0, Bool.false_or,
              bit_or10_eq (maskForb m1) (maskForb m2) (maskForb_le _) (maskForb_le _) _ hlt10,
              show bit (maskForb m1) _ = false from hnotM 1, show bit (maskForb m2) _ = false from hnotM 2]; rfl
      exact ⟨p, hpU, hkp, hpcj, Or.inr ⟨k2, hk2k, hfu2, hnotBad, hpeq⟩⟩
  suffices h : ∀ (f : Fin 5 → Nat) (bE : Nat),
      (∀ k : Fin 5, ∀ j : Fin 3, bit (f k) j.1 = true →
        ∃ p ∈ AU0, ws k ∈ p.1 ∧ p.2 = is j ∧
          ((p ∈ AU0_WY) ∨ ∃ k2 : Fin 5, k2 ≠ k ∧ bit (f k2) j.1 = true ∧ !bit bE (pairIdx k.1 k2.1) = true ∧ p.1 = {ws k, ws k2})) →
      (∀ k : Fin 5, needYv (f 0) (f 1) (f 2) (f 3) (f 4) bE k.1 ≤ (AU0_WY.filter fun p => ws k ∈ p.1).card) ∧
      (∀ j : Fin 3, forcedAYc (f 0) (f 1) (f 2) (f 3) (f 4) bE j.1 ≤ pcWY j) ∧
      sumForcedAY (f 0) (f 1) (f 2) (f 3) (f 4) bE ≤ AU0_WY.card by
    exact h fuOf badE hex_edge
  intro fuOf badE hex_edge
  have hforced_in_WY (k : Fin 5) (j : Fin 3) (hf : isForcedAYvc (fuOf 0) (fuOf 1) (fuOf 2) (fuOf 3) (fuOf 4) badE k.1 j.1 = true) :
      ∃ p ∈ AU0_WY, ws k ∈ p.1 ∧ p.2 = is j := by
    unfold isForcedAYvc at hf
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hf
    have hpick : pick5 (fuOf 0) (fuOf 1) (fuOf 2) (fuOf 3) (fuOf 4) k.1 = fuOf k := by fin_cases k <;> rfl
    rw [hpick] at hf
    obtain ⟨p, hpU, hkp, hpcj, hwy | ⟨k2, hk2k, hfu2, hnotBad, _⟩⟩ := hex_edge k j hf.1
    · exact ⟨p, hwy, hkp, hpcj⟩
    · exfalso
      have hcan : canWvc (fuOf 0) (fuOf 1) (fuOf 2) (fuOf 3) (fuOf 4) badE k.1 j.1 = true := by
        unfold canWvc
        have hne_v : k.1 ≠ k2.1 := Fin.val_ne_of_ne hk2k.symm
        have hnb' : bit badE (pairIdx k.1 k2.1) = false := by simpa using hnotBad
        fin_cases k2 <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk] at hne_v hfu2 hnb' <;>
          simp [hne_v, hne_v.symm, hfu2, hnb']
      rw [hcan] at hf; exact Bool.false_ne_true hf.2.symm
  have hneed : ∀ k : Fin 5, needYv (fuOf 0) (fuOf 1) (fuOf 2) (fuOf 3) (fuOf 4) badE k.1 ≤ (AU0_WY.filter fun p => ws k ∈ p.1).card := by
    intro k
    let S3 : Finset (Fin 3) := univ.filter fun j => isForcedAYvc (fuOf 0) (fuOf 1) (fuOf 2) (fuOf 3) (fuOf 4) badE k.1 j.1 = true
    have hSc : S3.card = needYv (fuOf 0) (fuOf 1) (fuOf 2) (fuOf 3) (fuOf 4) badE k.1 := by
      unfold needYv; rw [card_eq_sum_ones, sum_filter, Fin.sum_univ_three]; simp [b2n]
    rw [← hSc]
    choose fp hfp using fun j : Fin 3 => fun hj : j ∈ S3 => hforced_in_WY k j (mem_filter.mp hj).2
    refine card_le_card_of_injOn (fun j => if h : j ∈ S3 then fp j h else (({x, ws 0} : B), is 0)) ?_ ?_
    · intro j hj; simp only [mem_coe.mp hj, dite_true]; exact mem_filter.mpr ⟨(hfp j (mem_coe.mp hj)).1, (hfp j (mem_coe.mp hj)).2.1⟩
    · intro a ha b hb heq
      simp only [mem_coe.mp ha, mem_coe.mp hb, dite_true] at heq
      exact his_inj ((hfp a (mem_coe.mp ha)).2.2.symm.trans ((congrArg Prod.snd heq).trans (hfp b (mem_coe.mp hb)).2.2))
  have hfc : ∀ j : Fin 3, forcedAYc (fuOf 0) (fuOf 1) (fuOf 2) (fuOf 3) (fuOf 4) badE j.1 ≤ pcWY j := by
    intro j
    let S5 : Finset (Fin 5) := univ.filter fun k => isForcedAYvc (fuOf 0) (fuOf 1) (fuOf 2) (fuOf 3) (fuOf 4) badE k.1 j.1 = true
    have hraw : S5.card ≤ pcWY j := by
      choose fp hfp using fun k : Fin 5 => fun hk : k ∈ S5 => hforced_in_WY k j (mem_filter.mp hk).2
      refine card_le_card_of_injOn (fun k => if h : k ∈ S5 then fp k h else (({x, ws 0} : B), is 0)) ?_ ?_
      · intro k hk; simp only [mem_coe.mp hk, dite_true]; exact mem_filter.mpr ⟨(hfp k (mem_coe.mp hk)).1, (hfp k (mem_coe.mp hk)).2.2⟩
      · intro a ha b hb heq
        simp only [mem_coe.mp ha, mem_coe.mp hb, dite_true] at heq
        by_contra hne
        have hpa := (hfp a (mem_coe.mp ha)).1; have hka := (hfp a (mem_coe.mp ha)).2.1
        have hkb := heq ▸ (hfp b (mem_coe.mp hb)).2.1
        obtain ⟨_, _, ⟨y, hy⟩⟩ := mem_filter.mp hpa
        have hpaA := (mem_filter.mp (mem_filter.mp hpa).1).1
        have hyP := (mem_inter.mp hy).1; have hyY := (mem_inter.mp hy).2
        have hsub : ({ws a, ws b, y} : B) ⊆ (fp a (mem_coe.mp ha)).1 := fun u hu => by
          rcases (show u = ws a ∨ u = ws b ∨ u = y by simpa using hu) with rfl | rfl | rfl <;> assumption
        have hay : ws a ≠ y := fun h => (mem_sdiff.mp (hws_W a)).2 (mem_insert_of_mem (h ▸ hyY))
        have hby : ws b ≠ y := fun h => (mem_sdiff.mp (hws_W b)).2 (mem_insert_of_mem (h ▸ hyY))
        have hc3 := card_le_card hsub
        rw [card_insert_of_notMem (by simp [hws_inj.ne hne, hay]), card_pair hby, pair2 (hA.1 _ hpaA).1] at hc3; omega
    have hS5_eq : S5.card =
        b2n (isForcedAYvc (fuOf 0) (fuOf 1) (fuOf 2) (fuOf 3) (fuOf 4) badE 0 j.1) +
        b2n (isForcedAYvc (fuOf 0) (fuOf 1) (fuOf 2) (fuOf 3) (fuOf 4) badE 1 j.1) +
        b2n (isForcedAYvc (fuOf 0) (fuOf 1) (fuOf 2) (fuOf 3) (fuOf 4) badE 2 j.1) +
        b2n (isForcedAYvc (fuOf 0) (fuOf 1) (fuOf 2) (fuOf 3) (fuOf 4) badE 3 j.1) +
        b2n (isForcedAYvc (fuOf 0) (fuOf 1) (fuOf 2) (fuOf 3) (fuOf 4) badE 4 j.1) := by
      rw [card_eq_sum_ones, sum_filter, Fin.sum_univ_five]; simp [b2n]
    dsimp only [forcedAYc]
    split_ifs with hpar
    · by_contra! h0
      have hpc0 : pcWY j = 0 := by omega
      -- Every k in C5 has its edge inside W, pairing C5 into pairs of size 2 => C5.card is even!
      let C5 : Finset (Fin 5) := univ.filter fun k => bit (fuOf k) j.1 = true
      have hC5_eq : C5.card = b2n (bit (fuOf 0) j.1) + b2n (bit (fuOf 1) j.1) + b2n (bit (fuOf 2) j.1) + b2n (bit (fuOf 3) j.1) + b2n (bit (fuOf 4) j.1) := by
        rw [card_eq_sum_ones, sum_filter, Fin.sum_univ_five]; simp [b2n]
      let EWj := AU0.filter fun p => p.2 = is j ∧ p.1 ⊆ C5.image ws
      have hC5_even : C5.card = 2 * EWj.card := by
        have h1 : C5.card = (C5.image ws).card := (card_image_of_injective C5 hws_inj).symm
        rw [h1]
        have h2 : (C5.image ws).card = ∑ p ∈ EWj, (p.1 ∩ C5.image ws).card := by
          rw [sum_inter_incidence EWj Prod.fst (C5.image ws), card_eq_sum_ones]
          refine sum_congr rfl fun v hv => ?_
          obtain ⟨k, hkC, rfl⟩ := mem_image.mp hv
          obtain ⟨p, hpU, hkp, hpcj, hwy | ⟨k2, _, hfu2, _, hpeq⟩⟩ := hex_edge k j (mem_filter.mp hkC).2
          · exfalso; have : 0 < pcWY j := card_pos.mpr ⟨p, mem_filter.mpr ⟨hwy, hpcj⟩⟩; omega
          · have hpEW : p ∈ EWj := mem_filter.mpr ⟨hpU, hpcj, fun u hu => by
              rw [hpeq] at hu; rcases (show u = ws k ∨ u = ws k2 by simpa using hu) with rfl | rfl
              · exact mem_image.mpr ⟨k, hkC, rfl⟩
              · exact mem_image.mpr ⟨k2, mem_filter.mpr ⟨mem_univ k2, hfu2⟩, rfl⟩⟩
            have hsing : EWj.filter (fun q => ws k ∈ q.1) = {p} := by
              ext q; simp only [mem_filter, mem_singleton]
              constructor
              · rintro ⟨hqE, hkq⟩; by_contra hne
                exact disjoint_left.mp ((hA.2 q (mem_filter.mp (mem_filter.mp hqE).1).1 p (mem_filter.mp hpU).1 hne).2
                  ((mem_filter.mp hqE).2.1.trans hpcj.symm)) hkq hkp
              · rintro rfl; exact ⟨hpEW, hkp⟩
            rw [hsing, card_singleton]
        rw [h2]
        calc ∑ p ∈ EWj, (p.1 ∩ C5.image ws).card = ∑ _p ∈ EWj, 2 := sum_congr rfl fun p hp => by
              rw [inter_eq_left.mpr (mem_filter.mp hp).2.2, pair2 (hA.1 p (mem_filter.mp (mem_filter.mp hp).1).1).1]
          _ = 2 * EWj.card := by simp [mul_comm]
      simp only [Bool.and_eq_true, beq_iff_eq] at hpar; omega
    · rw [← hS5_eq]; exact hraw
  have hsfAY : sumForcedAY (fuOf 0) (fuOf 1) (fuOf 2) (fuOf 3) (fuOf 4) badE ≤ AU0_WY.card := by
    unfold sumForcedAY
    refine max_le ?_ ?_
    · have f0 := hfc 0; have f1 := hfc 1; have f2 := hfc 2
      rw [hAU0_WY_sum]; exact Nat.add_le_add (Nat.add_le_add f0 f1) f2
    · -- totFW <= 2 * availWEdges + AU0_WY.card!
      let P_fw : Finset (Fin 5 × Fin 3) := univ.filter fun kj => bit (fuOf kj.1) kj.2.1 = true
      have hP_fw_card : P_fw.card = pop3 (fuOf 0) + pop3 (fuOf 1) + pop3 (fuOf 2) + pop3 (fuOf 3) + pop3 (fuOf 4) := by
        rw [card_eq_sum_ones, sum_filter, Fintype.sum_prod_type, Fin.sum_univ_five]
        have h1 (k : Fin 5) : ∑ j : Fin 3, (if bit (fuOf k) j.1 = true then 1 else 0) = pop3 (fuOf k) := by
          rw [Fin.sum_univ_three]; unfold pop3; simp [b2n]
        rw [h1 0, h1 1, h1 2, h1 3, h1 4]
      choose fp hfp using fun kj : Fin 5 × Fin 3 => fun hkj : kj ∈ P_fw => hex_edge kj.1 kj.2 (mem_filter.mp hkj).2
      let P_wy := P_fw.filter fun kj => ∃ h : kj ∈ P_fw, fp kj h ∈ AU0_WY
      let P_ww := P_fw \ P_wy
      have hP_wy_le : P_wy.card ≤ AU0_WY.card := by
        refine card_le_card_of_injOn (fun kj => if h : kj ∈ P_fw then fp kj h else (({x, ws 0} : B), is 0)) ?_ ?_
        · intro kj hkj; obtain ⟨h1, _, h2⟩ := mem_filter.mp (mem_coe.mp hkj); simp only [h1, dite_true]; exact h2
        · intro a ha b hb heq
          have haF := (mem_filter.mp (mem_coe.mp ha)).1; have hbF := (mem_filter.mp (mem_coe.mp hb)).1
          simp only [haF, hbF, dite_true] at heq
          have hcol : a.2 = b.2 := his_inj ((hfp a haF).2.2.1.symm.trans ((congrArg Prod.snd heq).trans (hfp b hbF).2.2.1))
          have hka : a.1 = b.1 := by
            by_contra hne
            have hwy : fp a haF ∈ AU0_WY := (mem_filter.mp (mem_coe.mp ha)).2.choose_spec
            obtain ⟨_, _, ⟨y, hy⟩⟩ := mem_filter.mp hwy
            have hpaA := (mem_filter.mp (mem_filter.mp hwy).1).1
            have hyP := (mem_inter.mp hy).1; have hyY := (mem_inter.mp hy).2
            have hsub : ({ws a.1, ws b.1, y} : B) ⊆ (fp a haF).1 := fun u hu => by
              rcases (show u = ws a.1 ∨ u = ws b.1 ∨ u = y by simpa using hu) with rfl | rfl | rfl
              · exact (hfp a haF).2.1
              · exact heq ▸ (hfp b hbF).2.1
              · exact hyP
            have hay : ws a.1 ≠ y := fun h => (mem_sdiff.mp (hws_W a.1)).2 (mem_insert_of_mem (h ▸ hyY))
            have hby : ws b.1 ≠ y := fun h => (mem_sdiff.mp (hws_W b.1)).2 (mem_insert_of_mem (h ▸ hyY))
            have hc3 := card_le_card hsub
            rw [card_insert_of_notMem (by simp [hws_inj.ne hne, hay]), card_pair hby, pair2 (hA.1 _ hpaA).1] at hc3; omega
          exact Prod.ext hka hcol
      -- Map each kj in P_ww to its edge pairIdx e < 10 (each edge hit at most 2 times!)
      let E_ww : Finset (Fin 10) := univ.filter fun e => !bit badE e.1 = true ∧
        (match e.1 with
         | 0 => and3 (fuOf 0) (fuOf 1) != 0 | 1 => and3 (fuOf 0) (fuOf 2) != 0
         | 2 => and3 (fuOf 0) (fuOf 3) != 0 | 3 => and3 (fuOf 0) (fuOf 4) != 0
         | 4 => and3 (fuOf 1) (fuOf 2) != 0 | 5 => and3 (fuOf 1) (fuOf 3) != 0
         | 6 => and3 (fuOf 1) (fuOf 4) != 0 | 7 => and3 (fuOf 2) (fuOf 3) != 0
         | 8 => and3 (fuOf 2) (fuOf 4) != 0 | _ => and3 (fuOf 3) (fuOf 4) != 0) = true
      have hE_ww_card : E_ww.card = availWEdges (fuOf 0) (fuOf 1) (fuOf 2) (fuOf 3) (fuOf 4) badE := by
        rw [card_eq_sum_ones, sum_filter, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_eight]
        unfold availWEdges; simp [b2n, Bool.and_eq_true]; omega
      -- Every kj in P_ww maps to an Entry p = fp kj _ whose pair p.1 is {ws k, ws k2} for some e in E_ww!
      let P_ww_entries := P_ww.image fun kj => if h : kj ∈ P_fw then fp kj h else (({x, ws 0} : B), is 0)
      have hPww_le_2E : P_ww.card ≤ 2 * P_ww_entries.card := by
        have h1 : P_ww.card = ∑ p ∈ P_ww_entries, (P_ww.filter fun kj => (if h : kj ∈ P_fw then fp kj h else (({x, ws 0} : B), is 0)) = p).card :=
          card_eq_sum_card_fiberwise (fun kj hkj => mem_image_of_mem _ hkj)
        rw [h1]
        calc ∑ p ∈ P_ww_entries, (P_ww.filter fun kj => (if h : kj ∈ P_fw then fp kj h else (({x, ws 0} : B), is 0)) = p).card
            ≤ ∑ _p ∈ P_ww_entries, 2 := sum_le_sum fun p hp => by
              obtain ⟨kj0, hkj0, rfl⟩ := mem_image.mp hp
              have hkj0F := (mem_sdiff.mp hkj0).1
              have hp2 : (fp kj0 hkj0F).1.card = 2 := pair2 (hA.1 _ (mem_filter.mp (hfp kj0 hkj0F).1).1).1
              refine le_trans (card_le_card_of_injOn (fun kj => ws kj.1) ?_ ?_) hp2.le
              · intro kj hkj; obtain ⟨hkjW, heq⟩ := mem_filter.mp (mem_coe.mp hkj)
                have hkjF := (mem_sdiff.mp hkjW).1; simp only [hkjF, hkj0F, dite_true] at heq
                exact (congrArg Prod.fst heq) ▸ (hfp kj hkjF).2.1
              · intro a ha b hb hws_eq
                have haF := (mem_sdiff.mp (mem_filter.mp (mem_coe.mp ha)).1).1
                have hbF := (mem_sdiff.mp (mem_filter.mp (mem_coe.mp hb)).1).1
                have hae := (mem_filter.mp (mem_coe.mp ha)).2; simp only [haF, dite_true] at hae
                have hbe := (mem_filter.mp (mem_coe.mp hb)).2; simp only [hbF, dite_true] at hbe
                have hcol : a.2 = b.2 := his_inj ((hfp a haF).2.2.1.symm.trans ((congrArg Prod.snd (hae.trans hbe.symm)).trans (hfp b hbF).2.2.1))
                exact Prod.ext (hws_inj hws_eq) hcol
          _ = 2 * P_ww_entries.card := by simp [mul_comm]
      have hPww_ent_le : P_ww_entries.card ≤ E_ww.card := by
        have hex_idx (p : Entry) (hp : p ∈ P_ww_entries) :
            ∃ e ∈ E_ww, ∃ a b : Fin 5, a ≠ b ∧ pairIdx a.1 b.1 = e.1 ∧ p.1 = {ws a, ws b} := by
          obtain ⟨⟨k1, j1⟩, hkjW, rfl⟩ := mem_image.mp hp
          have hkjF := (mem_sdiff.mp hkjW).1
          simp only [hkjF, dite_true]
          have hnotWY : fp (k1, j1) hkjF ∉ AU0_WY := fun h => (mem_sdiff.mp hkjW).2 (mem_filter.mpr ⟨hkjF, hkjF, h⟩)
          rcases (hfp (k1, j1) hkjF).2.2.2 with hwy | ⟨k2, hk2k, hfu2, hnotBad, hpeq⟩
          · exact (hnotWY hwy).elim
          · have hlt10 : pairIdx k1.1 k2.1 < 10 := a0_pairIdx_lt10 k1 k2 hk2k.symm
            have hand_nz : and3 (fuOf k1) (fuOf k2) ≠ 0 := by
              intro h0
              have hpop : pop3 (and3 (fuOf k1) (fuOf k2)) = 0 := by rw [h0]; decide
              rw [pop3_and3] at hpop
              have h1 := mem_filter.mp hkjF
              fin_cases j1 <;> simp [h1.2, hfu2, b2n] at hpop
            have he_mem : ⟨pairIdx k1.1 k2.1, hlt10⟩ ∈ E_ww := by
              refine mem_filter.mpr ⟨mem_univ _, hnotBad, ?_⟩
              exact a0_and3_pair_match k1 k2 fuOf hk2k.symm hand_nz
            exact ⟨⟨pairIdx k1.1 k2.1, hlt10⟩, he_mem, k1, k2, hk2k.symm, rfl, hpeq⟩
        choose fe hfe using hex_idx
        refine card_le_card_of_injOn (fun p => if h : p ∈ P_ww_entries then fe p h else 0) ?_ ?_
        · intro p hp; simp only [mem_coe.mp hp, dite_true]; exact (hfe p (mem_coe.mp hp)).1
        · intro p hp q hq heq
          have hp' := mem_coe.mp hp; have hq' := mem_coe.mp hq
          simp only [hp', hq', dite_true] at heq
          obtain ⟨_, a1, b1, h1ne, h1idx, hp1⟩ := hfe p hp'
          obtain ⟨_, a2, b2, h2ne, h2idx, hq1⟩ := hfe q hq'
          have hpA : p ∈ A := by
            obtain ⟨kj, hkjW, rfl⟩ := mem_image.mp hp'
            have hkjF := (mem_sdiff.mp hkjW).1; simp only [hkjF, dite_true]; exact (mem_filter.mp (hfp kj hkjF).1).1
          have hqA : q ∈ A := by
            obtain ⟨kj, hkjW, rfl⟩ := mem_image.mp hq'
            have hkjF := (mem_sdiff.mp hkjW).1; simp only [hkjF, dite_true]; exact (mem_filter.mp (hfp kj hkjF).1).1
          have hpair_eq : p.1 = q.1 := by
            have hidx : pairIdx a1.1 b1.1 = pairIdx a2.1 b2.1 := h1idx.trans ((congrArg Fin.val heq).trans h2idx.symm)
            have hset : ({a1, b1} : Finset (Fin 5)) = {a2, b2} := pairIdx_eq_pair h1ne h2ne hidx
            rw [hp1, hq1]; exact congrArg (Finset.image ws) hset |> fun h => by simpa using h
          by_contra hpq
          exact (hA.2 p hpA q hqA hpq).1 hpair_eq
      have hsd : P_ww.card + P_wy.card = P_fw.card := card_sdiff_add_card_eq_card (filter_subset _ P_fw)
      clear * - hP_fw_card hP_wy_le hE_ww_card hPww_le_2E hPww_ent_le hsd; omega
  exact ⟨hneed, hfc, hsfAY⟩
-- aCap and sA bounds on AU0_WY!


set_option maxHeartbeats 800000 in
private lemma a0_e0_P_and_tbl (hDp : DpE0Ok)
    {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) (hpos : ∀ i : I, 1 ≤ csz c i)
    {A : Assign} (hA : Valid c A) {x : V}
    {ws : Fin 5 → V} {is : Fin 3 → I}
    (hws_inj : Function.Injective ws) (his_inj : Function.Injective is)
    (hws_W : ∀ k : Fin 5, ws k ∈ (univ : B) \ insert x (nb (remaining M A) x))
    (hWeq : (univ : B) \ insert x (nb (remaining M A) x) = {ws 0, ws 1, ws 2, ws 3, ws 4})
    (husedx : used c A x = {is 0, is 1, is 2})
    (hYcard : (nb (remaining M A) x).card = 6)
    (hF0_card : ((univ : Finset I) \ used c A x).card = 4)
    (hF0_sub_Y : ∀ y ∈ nb (remaining M A) x, (univ : Finset I) \ used c A x ⊆ used c A y)
    {m0 m1 m2 ew bmask csz2 u0 u1 u2 u3 u4 mc : Nat}
    (hmc_val : mc = 2 ∨ mc = 3)
    (hcsz_bit : ∀ j : Fin 3, bit csz2 j.1 = decide (2 ≤ csz c (is j)))
    (hpc_tc_disj : ∀ v : V, Disjoint (tc c v) (pc A v))
    (hsum_W : ∀ f : V → Nat, ∑ w ∈ (univ : B) \ insert x (nb (remaining M A) x), f w = f (ws 0) + f (ws 1) + f (ws 2) + f (ws 3) + f (ws 4))
    (hAFY_end : ∀ p ∈ (A.filter fun p => p.2 ∉ used c A x).filter (fun p => (p.1 ∩ nb (remaining M A) x).Nonempty),
      ∃ y ∈ nb (remaining M A) x, ∃ w ∈ (univ : B) \ insert x (nb (remaining M A) x), p.1 = {y, w})
    (hAFY_card : ((A.filter fun p => p.2 ∉ used c A x).filter (fun p => (p.1 ∩ nb (remaining M A) x).Nonempty)).card =
      ((A.filter fun p => p.2 ∉ used c A x).filter fun p => ws 0 ∈ p.1 ∧ (p.1 ∩ nb (remaining M A) x).Nonempty).card +
      ((A.filter fun p => p.2 ∉ used c A x).filter fun p => ws 1 ∈ p.1 ∧ (p.1 ∩ nb (remaining M A) x).Nonempty).card +
      ((A.filter fun p => p.2 ∉ used c A x).filter fun p => ws 2 ∈ p.1 ∧ (p.1 ∩ nb (remaining M A) x).Nonempty).card +
      ((A.filter fun p => p.2 ∉ used c A x).filter fun p => ws 3 ∈ p.1 ∧ (p.1 ∩ nb (remaining M A) x).Nonempty).card +
      ((A.filter fun p => p.2 ∉ used c A x).filter fun p => ws 4 ∈ p.1 ∧ (p.1 ∩ nb (remaining M A) x).Nonempty).card)
    (hw_all : ∀ k : Fin 5,
      let Y := nb (remaining M A) x
      let AF := A.filter fun p => p.2 ∉ used c A x
      let pzS (w : V) : Assign := AF.filter fun p => w ∈ p.1 ∧ (p.1 ∩ Y).Nonempty
      let pOf (k : Fin 5) : Nat := (pzS (ws k)).card
      let rOf (k : Fin 5) : Nat := if 0 < pOf k then rdeg M A (ws k) else degW ew k.1
      let uOf (k : Fin 5) : Nat := match k.1 with | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | _ => u4
      let fuOf (k : Fin 5) : Nat := diff3 (diff3 (uOf k) (buW m0 m1 m2 k.1)) csz2
      let td := tdW m0 m1 m2 k.1
      let tdL := tdLW k.1
      let qd := qdW m0 m1 m2 k.1
      let bu := buW m0 m1 m2 k.1
      let ba := baW k.1
      let r := rOf k
      let p := pOf k
      let u := uOf k
      let mf := minF0W ew bmask (pOf 0) (pOf 1) (pOf 2) (pOf 3) (pOf 4) (rOf 0) (rOf 1) (rOf 2) (rOf 3) (rOf 4) k.1
      let ma := maxAcW td tdL qd r
      let na := max (ba + p + pop3 (fuOf k)) (2 * (pop3 u + mf) + r + 2 * tdL + qd - 11)
      let uh := min 7 (min (4 + pop3 u) ((11 - r - 2 * tdL - qd + ma) / 2))
      p ≤ maxPzE0 td tdL qd (degW ew k.1) ba ∧
      ((if 0 < p then 5 else degW ew k.1) ≤ r ∧ r ≤ (if 0 < p then 6 else degW ew k.1)) ∧
      validW td tdL qd bu (degW ew k.1) ba p r = true ∧
      na ≤ ac A (ws k) ∧ ac A (ws k) ≤ ma ∧
      pop3 u + mf ≤ (used c A (ws k)).card ∧ (used c A (ws k)).card ≤ uh ∧
      uh ≤ uhOf0 td tdL qd r ∧
      r + 2 * tdL + qd + pop3 u + td + p + 2 * (tc c (ws k) \ used c A x).card ≤ 11 ∧
      (tc c (ws k) \ used c A x).card ≤ min (4 - p) ((11 - r - 2 * tdL - qd - pop3 u - td - p) / 2))
    (hcsz_le_mc : ∀ f ∈ (univ : Finset I) \ used c A x, csz c f ≤ mc) :
    let Y := nb (remaining M A) x
    let AF := A.filter fun p => p.2 ∉ used c A x
    let pzS (w : V) : Assign := AF.filter fun p => w ∈ p.1 ∧ (p.1 ∩ Y).Nonempty
    let pOf (k : Fin 5) : Nat := (pzS (ws k)).card
    let p0 := pOf 0; let p1 := pOf 1; let p2 := pOf 2; let p3 := pOf 3; let p4 := pOf 4
    let rOf (k : Fin 5) : Nat := if 0 < pOf k then rdeg M A (ws k) else degW ew k.1
    let uOf (k : Fin 5) : Nat := match k.1 with | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | _ => u4
    let r11Of (k : Fin 5) : Nat := 11 - rOf k - 2 * tdLW k.1 - qdW m0 m1 m2 k.1 - pop3 (uOf k) - tdW m0 m1 m2 k.1 - pOf k
    let mtOf (k : Fin 5) : Nat := min (4 - pOf k) (r11Of k / 2)
    let R0S := (Triples M).attach.filter fun b => c b ∉ used c A x
    let mpF := min 4 (b2n (0 < p0) + b2n (0 < p1) + b2n (0 < p2) + b2n (0 < p3) + b2n (0 < p4))
    let P := p0 + p1 + p2 + p3 + p4
    P ≤ 16 ∧ 4 ≤ R0S.card ∧
    R0S.card + 3 + pop3 csz2 ≤ (Triples M).card ∧
    3 * R0S.card ≤ (24 - P) + (mtOf 0 + mtOf 1 + mtOf 2 + mtOf 3 + mtOf 4) ∧
    R0S.card ≤ 4 * mc ∧
    ∀ Rmax, R0S.card ≤ Rmax → Rmax ≤ 12 → tbl4E0 mc mpF P Rmax ≤ ∑ T ∈ R0S, (T.1 ∩ Y).card.choose 2 := by
  intro Y AF pzS pOf p0 p1 p2 p3 p4 rOf uOf r11Of mtOf R0S mpF P
  let W := (univ : B) \ insert x Y
  let F0 : Finset I := (univ : Finset I) \ used c A x
  let AFY := AF.filter fun p => (p.1 ∩ Y).Nonempty
  change W = {ws 0, ws 1, ws 2, ws 3, ws 4} at hWeq
  change F0.card = 4 at hF0_card
  change ∀ y ∈ Y, F0 ⊆ used c A y at hF0_sub_Y
  change ∀ f ∈ F0, csz c f ≤ mc at hcsz_le_mc
  change ∀ p ∈ AFY, ∃ y ∈ Y, ∃ w ∈ W, p.1 = {y, w} at hAFY_end
  change AFY.card = p0 + p1 + p2 + p3 + p4 at hAFY_card
  obtain ⟨f0, f1, f2, f3, hf01, hf02, hf03, hf12, hf13, hf23, hF0_eq⟩ := card_eq_four_ext hF0_card
  have hf_mem (f : I) (h : f = f0 ∨ f = f1 ∨ f = f2 ∨ f = f3) : f ∈ F0 := by rw [hF0_eq]; rcases h with rfl | rfl | rfl | rfl <;> simp
  have hcol_stats (f : I) (hf : f ∈ F0) :
      let pf := (AFY.filter fun p => p.2 = f).card
      let kf := csz c f
      pf ≤ mpF ∧ pf ≤ 4 ∧ 1 ≤ kf ∧ kf ≤ mc ∧ 2 * pf + 3 * kf ≤ 11 ∧
      ∑ T ∈ cblk c f, (T.1 ∩ Y).card = 6 - pf ∧
      minC2 kf (6 - pf) ≤ ∑ T ∈ cblk c f, (T.1 ∩ Y).card.choose 2 := by
    intro pf kf
    have hkf1 : 1 ≤ kf := hpos f
    have hkf_mc : kf ≤ mc := hcsz_le_mc f hf
    -- Disjoint blocks of color f in V \ {x}: pf pairs in AFY + kf triples in cblk c f!
    have h2p3k : 2 * pf + 3 * kf ≤ 11 := by
      let S_p := (AFY.filter fun p => p.2 = f).biUnion Prod.fst
      let S_t := (cblk c f).biUnion Subtype.val
      have hc_p : S_p.card = 2 * pf := by
        rw [card_biUnion]
        · calc ∑ p ∈ AFY.filter (fun p => p.2 = f), p.1.card = ∑ _p ∈ AFY.filter (fun p => p.2 = f), 2 :=
                sum_congr rfl fun p hp => pair2 (hA.1 p (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1).1
            _ = 2 * pf := by rw [sum_const, smul_eq_mul, mul_comm]
        · intro p hp q hq hne
          exact (hA.2 p (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1 q (mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).1 hne).2
            ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
      have hc_t : 3 * kf ≤ S_t.card := by
        rw [card_biUnion]
        · calc 3 * kf = ∑ _T ∈ cblk c f, 3 := by rw [sum_const, smul_eq_mul, mul_comm]; rfl
            _ ≤ ∑ T ∈ cblk c f, T.1.card := sum_le_sum fun T _ => (mem_filter.mp T.2).2
        · intro a ha b hb hne; exact disjoint_left.mpr fun v h1 h2 =>
            hc a b hne ⟨v, mem_inter.mpr ⟨h1, h2⟩⟩ ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
      have hdisj : Disjoint S_p S_t := disjoint_left.mpr fun v h1 h2 => by
        obtain ⟨p, hp, hvp⟩ := mem_biUnion.mp h1; obtain ⟨T, hT, hvT⟩ := mem_biUnion.mp h2
        exact disjoint_left.mp ((hA.1 p (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1).2 T
          ((mem_filter.mp hT).2.trans (mem_filter.mp hp).2.symm)) hvT hvp
      have hsub : S_p ∪ S_t ⊆ (univ : B).erase x := fun v hv => by
        refine mem_erase.mpr ⟨fun h => ?_, mem_univ v⟩
        subst h; rcases mem_union.mp hv with h1 | h2
        · obtain ⟨p, hp, hxp⟩ := mem_biUnion.mp h1
          exact (mem_sdiff.mp hf).2 (mem_union_right _ (mem_pc.mpr ⟨p, (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1, hxp, (mem_filter.mp hp).2⟩))
        · obtain ⟨T, hT, hxT⟩ := mem_biUnion.mp h2
          exact (mem_sdiff.mp hf).2 (mem_union_left _ (mem_tc.mpr ⟨T, hxT, (mem_filter.mp hT).2⟩))
      have hc' := card_le_card hsub
      rw [card_union_of_disjoint hdisj, card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin] at hc'; omega
    have hpf_le4 : pf ≤ 4 := by omega
    have hpf_mp : pf ≤ mpF := by
      -- Each p in AFY.filter (p.2 = f) hits a distinct w in W with pOf k > 0!
      let Wpos : Finset (Fin 5) := univ.filter fun k => 0 < pOf k
      have hWpos_c : Wpos.card = b2n (0 < p0) + b2n (0 < p1) + b2n (0 < p2) + b2n (0 < p3) + b2n (0 < p4) := by
        have hbt (n : Nat) : (if 0 < n then 1 else 0) = b2n (0 < n) := by by_cases h : 0 < n <;> simp [b2n, h]
        rw [card_eq_sum_ones, sum_filter, Fin.sum_univ_five]; simp only [hbt]; rfl
      have hpf_le_Wpos : pf ≤ Wpos.card := by
        have hex_k (p : Entry) (hp : p ∈ AFY.filter fun p => p.2 = f) : ∃ k ∈ Wpos, ws k ∈ p.1 := by
          obtain ⟨y, hyY, w, hwW, hpeq⟩ := hAFY_end p (mem_filter.mp hp).1
          rw [hWeq] at hwW
          have hexk : ∃ k : Fin 5, w = ws k := by
            rcases (show w = ws 0 ∨ w = ws 1 ∨ w = ws 2 ∨ w = ws 3 ∨ w = ws 4 by simpa using hwW) with h | h | h | h | h
            · exact ⟨0, h⟩
            · exact ⟨1, h⟩
            · exact ⟨2, h⟩
            · exact ⟨3, h⟩
            · exact ⟨4, h⟩
          obtain ⟨k, rfl⟩ := hexk
          have hp_pz : p ∈ pzS (ws k) := mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, by simp [hpeq], (mem_filter.mp (mem_filter.mp hp).1).2⟩
          exact ⟨k, mem_filter.mpr ⟨mem_univ k, card_pos.mpr ⟨p, hp_pz⟩⟩, by simp [hpeq]⟩
        choose fk hfk using hex_k
        refine card_le_card_of_injOn (fun p => if h : p ∈ AFY.filter (fun p => p.2 = f) then fk p h else 0) ?_ ?_
        · intro p hp; simp only [mem_coe.mp hp, dite_true]; exact (hfk p (mem_coe.mp hp)).1
        · intro p hp q hq heq
          have hp' := mem_coe.mp hp; have hq' := mem_coe.mp hq
          simp only [hp', hq', dite_true] at heq; by_contra hne
          have hpA := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp').1).1).1
          have hqA := (mem_filter.mp (mem_filter.mp (mem_filter.mp hq').1).1).1
          exact disjoint_left.mp ((hA.2 p hpA q hqA hne).2 ((mem_filter.mp hp').2.trans (mem_filter.mp hq').2.symm))
            (hfk p hp').2 (heq ▸ (hfk q hq').2)
      dsimp only [mpF]; omega
    -- Sum_{T in cblk c f} |T ∩ Y| = 6 - pf!
    have hsumY_f : ∑ T ∈ cblk c f, (T.1 ∩ Y).card = 6 - pf := by
      have hY_part : Y = (Y.filter fun y => f ∈ tc c y) ∪ (Y.filter fun y => f ∈ pc A y) := by
        ext y; simp only [mem_union, mem_filter]
        exact ⟨fun hy => by rcases mem_union.mp (hF0_sub_Y y hy hf) with h | h; exact Or.inl ⟨hy, h⟩; exact Or.inr ⟨hy, h⟩,
               fun h => by rcases h with ⟨hy, _⟩ | ⟨hy, _⟩ <;> exact hy⟩
      have hdisj : Disjoint (Y.filter fun y => f ∈ tc c y) (Y.filter fun y => f ∈ pc A y) :=
        disjoint_left.mpr fun y h1 h2 => disjoint_left.mp (hpc_tc_disj y) (mem_filter.mp h1).2 (mem_filter.mp h2).2
      have htc_sum : (Y.filter fun y => f ∈ tc c y).card = ∑ T ∈ cblk c f, (T.1 ∩ Y).card := by
        rw [sum_inter_incidence (cblk c f) Subtype.val Y, card_eq_sum_ones, sum_filter]
        refine sum_congr rfl fun y _ => ?_
        by_cases ht : f ∈ tc c y
        · rw [if_pos ht]; obtain ⟨T, hyT, hTc⟩ := mem_tc.mp ht
          have hsing : (cblk c f).filter (fun B => y ∈ B.1) = {T} := by
            ext B; simp only [mem_filter, mem_singleton]; constructor
            · rintro ⟨hB, hyB⟩; by_contra hne; exact hc B T hne ⟨y, mem_inter.mpr ⟨hyB, hyT⟩⟩ ((mem_filter.mp hB).2.trans hTc.symm)
            · rintro rfl; exact ⟨mem_filter.mpr ⟨mem_attach _ _, hTc⟩, hyT⟩
          rw [hsing, card_singleton]
        · rw [if_neg ht]
          have hemp : (cblk c f).filter (fun B => y ∈ B.1) = ∅ := by
            rw [eq_empty_iff_forall_notMem]; intro B hB; exact ht (mem_tc.mpr ⟨B, (mem_filter.mp hB).2, (mem_filter.mp (mem_filter.mp hB).1).2⟩)
          rw [hemp, card_empty]
      have hpc_sum : (Y.filter fun y => f ∈ pc A y).card = pf := by
        have h1 : pf = ∑ p ∈ AFY.filter (fun p => p.2 = f), (p.1 ∩ Y).card := by
          calc pf = ∑ _p ∈ AFY.filter (fun p => p.2 = f), 1 := by rw [sum_const, smul_eq_mul, mul_one]
            _ = ∑ p ∈ AFY.filter (fun p => p.2 = f), (p.1 ∩ Y).card := sum_congr rfl fun p hp => by
                  obtain ⟨y, hyY, w, hwW, hpeq⟩ := hAFY_end p (mem_filter.mp hp).1
                  have hwY : w ∉ Y := fun h => (mem_sdiff.mp hwW).2 (mem_insert_of_mem h)
                  have : p.1 ∩ Y = {y} := by
                    rw [hpeq]; ext u; simp only [mem_inter, mem_insert, mem_singleton]
                    exact ⟨fun ⟨h, hY⟩ => h.elim id (fun h1 => (hwY (h1 ▸ hY)).elim), fun h => ⟨Or.inl h, h ▸ hyY⟩⟩
                  rw [this, card_singleton]
        rw [h1, sum_inter_incidence _ Prod.fst Y, card_eq_sum_ones, sum_filter]
        refine sum_congr rfl fun y hy => ?_
        by_cases hp : f ∈ pc A y
        · rw [if_pos hp]; obtain ⟨p, hpA, hyp, hpf⟩ := mem_pc.mp hp
          have hpAFY : p ∈ AFY.filter (fun p => p.2 = f) :=
            mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hpA, hpf.symm ▸ (mem_sdiff.mp hf).2⟩, ⟨y, mem_inter.mpr ⟨hyp, hy⟩⟩⟩, hpf⟩
          have hsing : (AFY.filter fun p => p.2 = f).filter (fun q => y ∈ q.1) = {p} := by
            ext q; simp only [mem_filter, mem_singleton]; constructor
            · rintro ⟨⟨hqAFY, hqf⟩, hyq⟩; by_contra hne
              exact disjoint_left.mp ((hA.2 q (mem_filter.mp (mem_filter.mp hqAFY).1).1 p hpA hne).2
                (hqf.trans hpf.symm)) hyq hyp
            · rintro rfl; exact ⟨⟨(mem_filter.mp hpAFY).1, hpf⟩, hyp⟩
          rw [hsing, card_singleton]
        · rw [if_neg hp]
          have hemp : (AFY.filter fun p => p.2 = f).filter (fun q => y ∈ q.1) = ∅ := by
            rw [eq_empty_iff_forall_notMem]; intro q hq
            exact hp (mem_pc.mpr ⟨q, (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).1).1, (mem_filter.mp hq).2, (mem_filter.mp (mem_filter.mp hq).1).2⟩)
          rw [hemp, card_empty]
      have hc' := card_union_of_disjoint hdisj; rw [← hY_part, hYcard, htc_sum, hpc_sum] at hc'; omega
    have hminc : minC2 kf (6 - pf) ≤ ∑ T ∈ cblk c f, (T.1 ∩ Y).card.choose 2 := by
      rw [← hsumY_f]; exact minC2_le_sum (cblk c f) (fun T => (T.1 ∩ Y).card) hkf1 fun T _ =>
        (card_le_card inter_subset_left).trans (QuadFrame.maxSize hL _ (QuadCore.subset hM (mem_filter.mp T.2).1))
    exact ⟨hpf_mp, hpf_le4, hkf1, hkf_mc, h2p3k, hsumY_f, hminc⟩
  have c0 := hcol_stats f0 (hf_mem f0 (Or.inl rfl))
  have c1 := hcol_stats f1 (hf_mem f1 (Or.inr (Or.inl rfl)))
  have c2s := hcol_stats f2 (hf_mem f2 (Or.inr (Or.inr (Or.inl rfl))))
  have c3 := hcol_stats f3 (hf_mem f3 (Or.inr (Or.inr (Or.inr rfl))))
  have hP_sum : (AFY.filter fun p => p.2 = f0).card + (AFY.filter fun p => p.2 = f1).card +
      (AFY.filter fun p => p.2 = f2).card + (AFY.filter fun p => p.2 = f3).card = P := by
    have h1 := sum_group_colors AFY F0 Prod.snd (fun _ => 1)
    have hsub : ∀ p ∈ AFY, p.2 ∈ F0 := fun p hp => mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hp).1).2⟩
    rw [filter_true_of_mem hsub, hF0_eq, sum_insert (by simp [hf01, hf02, hf03]), sum_insert (by simp [hf12, hf13]), sum_pair hf23] at h1
    simp only [sum_const, smul_eq_mul, mul_one] at h1; rw [hAFY_card] at h1; dsimp only [P]; clear * - h1; omega
  have hR0_sum : csz c f0 + csz c f1 + csz c f2 + csz c f3 = R0S.card := by
    have h1 := sum_group_colors (Triples M).attach F0 c (fun _ => 1)
    rw [hF0_eq, sum_insert (by simp [hf01, hf02, hf03]), sum_insert (by simp [hf12, hf13]), sum_pair hf23] at h1
    simp only [sum_const, smul_eq_mul, mul_one, csz, cblk, R0S, F0, mem_sdiff, mem_univ, true_and] at h1 ⊢
    rw [← hF0_eq] at h1; simp only [F0, mem_sdiff, mem_univ, true_and] at h1; clear * - h1; omega
  have hR0_c2 : (∑ T ∈ cblk c f0, (T.1 ∩ Y).card.choose 2) + (∑ T ∈ cblk c f1, (T.1 ∩ Y).card.choose 2) +
      (∑ T ∈ cblk c f2, (T.1 ∩ Y).card.choose 2) + (∑ T ∈ cblk c f3, (T.1 ∩ Y).card.choose 2) =
      ∑ T ∈ R0S, (T.1 ∩ Y).card.choose 2 := by
    have h1 := sum_group_colors (Triples M).attach F0 c (fun T => (T.1 ∩ Y).card.choose 2)
    rw [hF0_eq, sum_insert (by simp [hf01, hf02, hf03]), sum_insert (by simp [hf12, hf13]), sum_pair hf23] at h1
    rw [← hF0_eq] at h1; simp only [cblk, R0S, F0, mem_sdiff, mem_univ, true_and] at h1 ⊢; clear * - h1; omega
  have hR0_sumY : ∑ T ∈ R0S, (T.1 ∩ Y).card = 24 - P := by
    have h1 := sum_group_colors (Triples M).attach F0 c (fun T => (T.1 ∩ Y).card)
    rw [hF0_eq, sum_insert (by simp [hf01, hf02, hf03]), sum_insert (by simp [hf12, hf13]), sum_pair hf23] at h1
    rw [← hF0_eq] at h1
    have hc0 := c0.2.2.2.2.2.1; have hc1 := c1.2.2.2.2.2.1; have hc2 := c2s.2.2.2.2.2.1; have hc3 := c3.2.2.2.2.2.1
    have hp0 := c0.2.1; have hp1 := c1.2.1; have hp2 := c2s.2.1; have hp3 := c3.2.1
    simp only [cblk, R0S, F0, mem_sdiff, mem_univ, true_and] at h1 hc0 hc1 hc2 hc3 ⊢; clear * - h1 hc0 hc1 hc2 hc3 hp0 hp1 hp2 hp3 hP_sum; omega
  have hR0_sumW : ∑ T ∈ R0S, (T.1 ∩ W).card ≤ mtOf 0 + mtOf 1 + mtOf 2 + mtOf 3 + mtOf 4 := by
    rw [sum_inter_incidence R0S Subtype.val W, hsum_W]
    have hwk (k : Fin 5) : (R0S.filter fun T => ws k ∈ T.1).card ≤ mtOf k := by
      have h1 : (R0S.filter fun T => ws k ∈ T.1).card = (tc c (ws k) \ used c A x).card := by
        refine card_bij (fun T _ => c T) ?_ ?_ ?_
        · intro T hT; exact mem_sdiff.mpr ⟨mem_tc.mpr ⟨T, (mem_filter.mp hT).2, rfl⟩, (mem_filter.mp (mem_filter.mp hT).1).2⟩
        · intro a ha b hb he; by_contra hn; exact hc a b hn ⟨ws k, mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩⟩ he
        · intro col hcol; obtain ⟨T, hT, rfl⟩ := mem_tc.mp (mem_sdiff.mp hcol).1
          exact ⟨T, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_attach _ _, (mem_sdiff.mp hcol).2⟩, hT⟩, rfl⟩
      rw [h1]; exact (hw_all k).2.2.2.2.2.2.2.2.2
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hwk 0) (hwk 1)) (hwk 2)) (hwk 3)) (hwk 4)
  have h3R0 : 3 * R0S.card ≤ (24 - P) + (mtOf 0 + mtOf 1 + mtOf 2 + mtOf 3 + mtOf 4) := by
    have hsum3 : 3 * R0S.card ≤ ∑ T ∈ R0S, T.1.card := by
      calc 3 * R0S.card = ∑ _T ∈ R0S, 3 := by simp [mul_comm]
        _ ≤ ∑ T ∈ R0S, T.1.card := sum_le_sum fun T _ => (mem_filter.mp T.2).2
    have hsplit : ∑ T ∈ R0S, T.1.card = (∑ T ∈ R0S, (T.1 ∩ Y).card) + ∑ T ∈ R0S, (T.1 ∩ W).card := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun T hT => ?_
      have hxT : x ∉ T.1 := fun h => (mem_filter.mp hT).2 (mem_union_left _ (mem_tc.mpr ⟨T, h, rfl⟩))
      have hd : Disjoint (T.1 ∩ Y) (T.1 ∩ W) := disjoint_left.mpr fun u h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_insert_of_mem (mem_inter.mp h1).2)
      have hu : (T.1 ∩ Y) ∪ (T.1 ∩ W) = T.1 := by
        ext u; simp only [mem_union, mem_inter]; constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hu; by_cases huY : u ∈ Y; · exact Or.inl ⟨hu, huY⟩
          · exact Or.inr ⟨hu, mem_sdiff.mpr ⟨mem_univ u, by simp [show u ≠ x from fun h => hxT (h ▸ hu), huY]⟩⟩
      rw [← card_union_of_disjoint hd, hu]
    clear * - hsum3 hsplit hR0_sumY hR0_sumW; omega
  have hR0_mT : R0S.card + 3 + pop3 csz2 ≤ (Triples M).card := by
    have hsum := sum_group_colors (Triples M).attach univ c (fun _ => 1)
    have hsp := sum_sdiff (subset_univ (used c A x)) (f := csz c)
    have hU : ∑ i ∈ used c A x, csz c i = csz c (is 0) + csz c (is 1) + csz c (is 2) := by
      rw [husedx, sum_insert (by simp [his_inj.ne]), sum_pair (his_inj.ne (by decide))]; clear * -; omega
    have hF : ∑ i ∈ F0, csz c i = R0S.card := by
      rw [hF0_eq, sum_insert (by simp [hf01, hf02, hf03]), sum_insert (by simp [hf12, hf13]), sum_pair hf23]; clear * - hR0_sum; omega
    have hall : ∑ i : I, csz c i = (Triples M).card := by
      simp only [sum_const, smul_eq_mul, mul_one, mem_univ, filter_true, card_attach] at hsum; exact hsum
    change ∑ i ∈ F0, csz c i + ∑ i ∈ used c A x, csz c i = ∑ i : I, csz c i at hsp
    rw [hF, hU, hall] at hsp
    have hp0 := hpos (is 0); have hp1 := hpos (is 1); have hp2 := hpos (is 2)
    have hb0 := hcsz_bit 0; have hb1 := hcsz_bit 1; have hb2 := hcsz_bit 2; simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hb0 hb1 hb2; unfold pop3; rw [hb0, hb1, hb2]; simp only [b2n, decide_eq_true_eq]
    clear * - hsp hp0 hp1 hp2
    split_ifs <;> omega
  refine ⟨by have h0 := c0.2.1; have h1 := c1.2.1; have h2 := c2s.2.1; have h3 := c3.2.1; clear * - hP_sum h0 h1 h2 h3; omega,
    by have h0 := c0.2.2.1; have h1 := c1.2.2.1; have h2 := c2s.2.2.1; have h3 := c3.2.2.1; clear * - hR0_sum h0 h1 h2 h3; omega,
    hR0_mT, h3R0,
    by have h0 := c0.2.2.2.1; have h1 := c1.2.2.2.1; have h2 := c2s.2.2.2.1; have h3 := c3.2.2.2.1; clear * - hR0_sum h0 h1 h2 h3; omega,
    fun Rmax hR hR12 => ?_⟩
  have ht := tbl4E0_sound hDp hmc_val (by dsimp only [mpF]; clear * -; omega)
    ⟨c0.1, c0.2.1⟩ ⟨c1.1, c1.2.1⟩ ⟨c2s.1, c2s.2.1⟩ ⟨c3.1, c3.2.1⟩
    ⟨c0.2.2.1, c0.2.2.2.1, c0.2.2.2.2.1⟩ ⟨c1.2.2.1, c1.2.2.2.1, c1.2.2.2.2.1⟩
    ⟨c2s.2.2.1, c2s.2.2.2.1, c2s.2.2.2.2.1⟩ ⟨c3.2.2.1, c3.2.2.2.1, c3.2.2.2.2.1⟩
    (hR0_sum.trans_le hR) hR12
  rw [hP_sum] at ht
  exact ht.trans ((Nat.add_le_add (Nat.add_le_add (Nat.add_le_add c0.2.2.2.2.2.2 c1.2.2.2.2.2.2) c2s.2.2.2.2.2.2) c3.2.2.2.2.2.2).trans hR0_c2.le)


private lemma aux_sp7 {s c m r : Nat} (h1 : s + 6 * m ≤ 120) (h2 : 4 ≤ r) (h3 : r + 3 + c ≤ m) :
    7 ≤ min 12 ((120 - s) / 6) := by omega

private lemma aux_pd_pre {b0 b1 b2 b3 b4 e1 e2 : Nat} (h : 15 + b0 + b1 + b2 + b3 + b4 + e1 + e2 ≤ 72) :
    15 + b0 ≤ 72 ∧ 15 + b0 + b1 ≤ 72 ∧ 15 + b0 + b1 + b2 ≤ 72 ∧ 15 + b0 + b1 + b2 + b3 ≤ 72 := by omega

set_option maxHeartbeats 800000 in
private lemma a0_e0_finish (hSound : A0E0Decide.E0Sound) (hDp : DpE0Ok)
    {m0 m1 m2 ew forbE badE p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 bmask csz2 u0 u1 u2 u3 u4
      t0 t1 t2 R0S_card R0S_c2 M_card AU0_WY_card AU0_YY_card : Nat}
    {pcWY pcYY covU0 tcU0 pcU0 : Fin 3 → Nat}
    {uCard : Fin 5 → Nat}
    (hforbE_def : forbE = or10 512 (or10 (maskForb m0) (or10 (maskForb m1) (maskForb m2))))
    (hbadE_def : badE = or10 ew forbE)
    (hfalse : checkTripleE0 m0 m1 m2 = false)
    (hew511 : ew ≤ 511)
    (hdisj_forb : disj10 ew forbE = true)
    (hbm_le7 : bmask ≤ 7) (hcsz_le7 : csz2 ≤ 7) (hT12 : M_card ≤ 12)
    (hu_le : ∀ k : Fin 5, (pick5 u0 u1 u2 u3 u4 k.1) ≤ 7)
    (hsub_bu : ∀ k : Fin 5, sub3 (buW m0 m1 m2 k.1) (pick5 u0 u1 u2 u3 u4 k.1) = true)
    (hp_le : ∀ k : Fin 5,
      let p := pick5 p0 p1 p2 p3 p4 k.1
      p ≤ maxPzE0 (tdW m0 m1 m2 k.1) (tdLW k.1) (qdW m0 m1 m2 k.1) (degW ew k.1) (baW k.1))
    (hr_rng : ∀ k : Fin 5,
      let p := pick5 p0 p1 p2 p3 p4 k.1
      let r := pick5 r0 r1 r2 r3 r4 k.1
      (if 0 < p then 5 else degW ew k.1) ≤ r ∧ r ≤ (if 0 < p then 6 else degW ew k.1))
    (hvalW : ∀ k : Fin 5,
      let p := pick5 p0 p1 p2 p3 p4 k.1
      let r := pick5 r0 r1 r2 r3 r4 k.1
      validW (tdW m0 m1 m2 k.1) (tdLW k.1) (qdW m0 m1 m2 k.1) (buW m0 m1 m2 k.1) (degW ew k.1) (baW k.1) p r = true)
    (hna_le_ma : ∀ k : Fin 5,
      let p := pick5 p0 p1 p2 p3 p4 k.1
      let r := pick5 r0 r1 r2 r3 r4 k.1
      let u := pick5 u0 u1 u2 u3 u4 k.1
      let fu := diff3 (diff3 u (buW m0 m1 m2 k.1)) csz2
      let mf := minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 k.1
      max (baW k.1 + p + pop3 fu) (2 * (pop3 u + mf) + r + 2 * tdLW k.1 + qdW m0 m1 m2 k.1 - 11) ≤
        maxAcW (tdW m0 m1 m2 k.1) (tdLW k.1) (qdW m0 m1 m2 k.1) r)
    (hmf_le_uh : ∀ k : Fin 5,
      let p := pick5 p0 p1 p2 p3 p4 k.1
      let r := pick5 r0 r1 r2 r3 r4 k.1
      let u := pick5 u0 u1 u2 u3 u4 k.1
      let mf := minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 k.1
      let ma := maxAcW (tdW m0 m1 m2 k.1) (tdLW k.1) (qdW m0 m1 m2 k.1) r
      pop3 u + mf ≤ min 7 (min (4 + pop3 u) ((11 - r - 2 * tdLW k.1 - qdW m0 m1 m2 k.1 + ma) / 2)))
    (huc_le_uh : ∀ k : Fin 5,
      let r := pick5 r0 r1 r2 r3 r4 k.1
      let u := pick5 u0 u1 u2 u3 u4 k.1
      let ma := maxAcW (tdW m0 m1 m2 k.1) (tdLW k.1) (qdW m0 m1 m2 k.1) r
      uCard k ≤ min 7 (min (4 + pop3 u) ((11 - r - 2 * tdLW k.1 - qdW m0 m1 m2 k.1 + ma) / 2)))
    (huh_le : ∀ k : Fin 5,
      let r := pick5 r0 r1 r2 r3 r4 k.1
      let u := pick5 u0 u1 u2 u3 u4 k.1
      let ma := maxAcW (tdW m0 m1 m2 k.1) (tdLW k.1) (qdW m0 m1 m2 k.1) r
      min 7 (min (4 + pop3 u) ((11 - r - 2 * tdLW k.1 - qdW m0 m1 m2 k.1 + ma) / 2)) ≤
        uhOf0 (tdW m0 m1 m2 k.1) (tdLW k.1) (qdW m0 m1 m2 k.1) r)
    (hsum11 : ∀ k : Fin 5,
      let p := pick5 p0 p1 p2 p3 p4 k.1
      let r := pick5 r0 r1 r2 r3 r4 k.1
      let u := pick5 u0 u1 u2 u3 u4 k.1
      r + 2 * tdLW k.1 + qdW m0 m1 m2 k.1 + pop3 u + tdW m0 m1 m2 k.1 + p ≤ 11)
    (hedge : ∀ a b : Fin 5, a ≠ b → bit ew (pairIdx a.1 b.1) = true →
      let pa := pick5 p0 p1 p2 p3 p4 a.1
      let pb := pick5 p0 p1 p2 p3 p4 b.1
      let ra := pick5 r0 r1 r2 r3 r4 a.1
      let rb := pick5 r0 r1 r2 r3 r4 b.1
      let ua := pick5 u0 u1 u2 u3 u4 a.1
      let ub := pick5 u0 u1 u2 u3 u4 b.1
      or3 ua ub = 7 ∧ 7 + pop3 (and3 ua ub) + ovOf pa ra pb rb ≤ uCard a + uCard b)
    (hP_and_tbl :
      let pOf (k : Fin 5) : Nat := pick5 p0 p1 p2 p3 p4 k.1
      let rOf (k : Fin 5) : Nat := pick5 r0 r1 r2 r3 r4 k.1
      let uOf (k : Fin 5) : Nat := pick5 u0 u1 u2 u3 u4 k.1
      let r11Of (k : Fin 5) : Nat := 11 - rOf k - 2 * tdLW k.1 - qdW m0 m1 m2 k.1 - pop3 (uOf k) - tdW m0 m1 m2 k.1 - pOf k
      let mtOf (k : Fin 5) : Nat := min (4 - pOf k) (r11Of k / 2)
      let blkW := b2n (mtOf 0 == 0) + b2n (mtOf 1 == 0) * 2 + b2n (mtOf 2 == 0) * 4 + b2n (mtOf 3 == 0) * 8 + b2n (mtOf 4 == 0) * 16
      let mc := mcE0 m0 m1 m2 csz2 blkW t0 t1 t2
      let mpF := min 4 (b2n (0 < p0) + b2n (0 < p1) + b2n (0 < p2) + b2n (0 < p3) + b2n (0 < p4))
      let P := p0 + p1 + p2 + p3 + p4
      P ≤ 16 ∧ 4 ≤ R0S_card ∧ R0S_card + 3 + pop3 csz2 ≤ M_card ∧
      3 * R0S_card ≤ (24 - P) + (mtOf 0 + mtOf 1 + mtOf 2 + mtOf 3 + mtOf 4) ∧
      R0S_card ≤ 4 * mc ∧
      ∀ Rmax, R0S_card ≤ Rmax → Rmax ≤ 12 → tbl4E0 mc mpF P Rmax ≤ R0S_c2)
    (hru_raw :
      (r0 + pop3 (buW m0 m1 m2 0) + p0 + (r0 - degW ew 0)) +
      (r1 + pop3 (buW m0 m1 m2 1) + p1 + (r1 - degW ew 1)) +
      (r2 + pop3 (buW m0 m1 m2 2) + p2 + (r2 - degW ew 2)) +
      (r3 + pop3 (buW m0 m1 m2 3) + p3 + (r3 - degW ew 3)) +
      (r4 + pop3 (buW m0 m1 m2 4) + p4 + (r4 - degW ew 4)) ≤
        61 - ((3 - pop5 m0) + (3 - pop5 m1) + (3 - pop5 m2)))
    (ht_rng : ∀ j : Fin 3,
      let mj := (if j.1 = 0 then m0 else if j.1 = 1 then m1 else m2)
      let tj := (if j.1 = 0 then t0 else if j.1 = 1 then t1 else t2)
      3 - pop5 mj ≤ tj ∧ tj ≤ 4 - pop5 mj)
    (hneed_k : ∀ k : Fin 5,
      let pOf (k : Fin 5) : Nat := pick5 p0 p1 p2 p3 p4 k.1
      let rOf (k : Fin 5) : Nat := pick5 r0 r1 r2 r3 r4 k.1
      let uOf (k : Fin 5) : Nat := pick5 u0 u1 u2 u3 u4 k.1
      let fuOf (k : Fin 5) : Nat := diff3 (diff3 (uOf k) (buW m0 m1 m2 k.1)) csz2
      needYv (fuOf 0) (fuOf 1) (fuOf 2) (fuOf 3) (fuOf 4) badE k.1 ≤ 6 - ((rOf k - degW ew k.1) + pOf k))
    (hfAY_le : ∀ j : Fin 3,
      let uOf (k : Fin 5) : Nat := pick5 u0 u1 u2 u3 u4 k.1
      let fuOf (k : Fin 5) : Nat := diff3 (diff3 (uOf k) (buW m0 m1 m2 k.1)) csz2
      forcedAYc (fuOf 0) (fuOf 1) (fuOf 2) (fuOf 3) (fuOf 4) badE j.1 ≤ pcWY j)
    (hsf_le :
      let uOf (k : Fin 5) : Nat := pick5 u0 u1 u2 u3 u4 k.1
      let fuOf (k : Fin 5) : Nat := diff3 (diff3 (uOf k) (buW m0 m1 m2 k.1)) csz2
      sumForcedAY (fuOf 0) (fuOf 1) (fuOf 2) (fuOf 3) (fuOf 4) badE ≤ AU0_WY_card)
    (haCap_le : ∀ j : Fin 3,
      let pOf (k : Fin 5) : Nat := pick5 p0 p1 p2 p3 p4 k.1
      let rOf (k : Fin 5) : Nat := pick5 r0 r1 r2 r3 r4 k.1
      let cyOf (k : Fin 5) : Nat := min (maxAcW (tdW m0 m1 m2 k.1) (tdLW k.1) (qdW m0 m1 m2 k.1) (rOf k) - baW k.1 - pOf k) (6 - ((rOf k - degW ew k.1) + pOf k))
      pcWY j ≤ aCapE0 (buW m0 m1 m2 0) (buW m0 m1 m2 1) (buW m0 m1 m2 2) (buW m0 m1 m2 3) (buW m0 m1 m2 4) u0 u1 u2 u3 u4 (cyOf 0) (cyOf 1) (cyOf 2) (cyOf 3) (cyOf 4) j.1)
    (hsA_le :
      let pOf (k : Fin 5) : Nat := pick5 p0 p1 p2 p3 p4 k.1
      let rOf (k : Fin 5) : Nat := pick5 r0 r1 r2 r3 r4 k.1
      let cyOf (k : Fin 5) : Nat := min (maxAcW (tdW m0 m1 m2 k.1) (tdLW k.1) (qdW m0 m1 m2 k.1) (rOf k) - baW k.1 - pOf k) (6 - ((rOf k - degW ew k.1) + pOf k))
      AU0_WY_card ≤ sAE0 (buW m0 m1 m2 0) (buW m0 m1 m2 1) (buW m0 m1 m2 2) (buW m0 m1 m2 3) (buW m0 m1 m2 4) u0 u1 u2 u3 u4 (cyOf 0) (cyOf 1) (cyOf 2) (cyOf 3) (cyOf 4))
    (hreq_le : ∀ j : Fin 3,
      let nv0 := (r0 - degW ew 0) + (if r0 == 5 then p0 else 0)
      let nv1 := (r1 - degW ew 1) + (if r1 == 5 then p1 else 0)
      let nv2 := (r2 - degW ew 2) + (if r2 == 5 then p2 else 0)
      let nv3 := (r3 - degW ew 3) + (if r3 == 5 then p3 else 0)
      let nv4 := (r4 - degW ew 4) + (if r4 == 5 then p4 else 0)
      reqCE0 bmask nv0 nv1 nv2 nv3 nv4 u0 u1 u2 u3 u4 j.1 ≤ covU0 j)
    (htcU0_ge : ∀ j : Fin 3,
      let pOf (k : Fin 5) : Nat := pick5 p0 p1 p2 p3 p4 k.1
      let rOf (k : Fin 5) : Nat := pick5 r0 r1 r2 r3 r4 k.1
      let uOf (k : Fin 5) : Nat := pick5 u0 u1 u2 u3 u4 k.1
      let r11Of (k : Fin 5) : Nat := 11 - rOf k - 2 * tdLW k.1 - qdW m0 m1 m2 k.1 - pop3 (uOf k) - tdW m0 m1 m2 k.1 - pOf k
      let tOf (j : Fin 3) : Nat := (if j.1 = 0 then t0 else if j.1 = 1 then t1 else t2)
      tOf j + t2MinE0 m0 m1 m2 csz2 badE u0 u1 u2 u3 u4 (decide (1 ≤ r11Of 0)) (decide (1 ≤ r11Of 1)) (decide (1 ≤ r11Of 2)) (decide (1 ≤ r11Of 3)) (decide (1 ≤ r11Of 4)) j.1 ≤ tcU0 j)
    (htcU0_eq_when_csz1 : ∀ j : Fin 3, bit csz2 j.1 = false → tcU0 j = ((if j.1 = 0 then t0 else if j.1 = 1 then t1 else t2)))
    (hcov_split : ∀ j : Fin 3, covU0 j = tcU0 j + pcU0 j)
    (hpcU0_eq : ∀ j : Fin 3, pcU0 j = pcWY j + 2 * pcYY j)
    (hcov_le6 : ∀ j : Fin 3, covU0 j ≤ 6)
    (hAU0_WY_sum : AU0_WY_card = pcWY 0 + pcWY 1 + pcWY 2)
    (hAU0_YY_sum : AU0_YY_card = pcYY 0 + pcYY 1 + pcYY 2)
    (hhb_raw : ((r0 - degW ew 0) + (r1 - degW ew 1) + (r2 - degW ew 2) + (r3 - degW ew 3) + (r4 - degW ew 4)) +
      (tcU0 0 + tcU0 1 + tcU0 2) + (covU0 0 + covU0 1 + covU0 2) ≤ 12 + (p0 + p1 + p2 + p3 + p4))
    (hc2_mass :
      let pOf (k : Fin 5) : Nat := pick5 p0 p1 p2 p3 p4 k.1
      let rOf (k : Fin 5) : Nat := pick5 r0 r1 r2 r3 r4 k.1
      let uOf (k : Fin 5) : Nat := pick5 u0 u1 u2 u3 u4 k.1
      let r11Of (k : Fin 5) : Nat := 11 - rOf k - 2 * tdLW k.1 - qdW m0 m1 m2 k.1 - pop3 (uOf k) - tdW m0 m1 m2 k.1 - pOf k
      c2 t0 + c2 t1 + c2 t2 +
      (c2 (t2MinE0 m0 m1 m2 csz2 badE u0 u1 u2 u3 u4 (decide (1 ≤ r11Of 0)) (decide (1 ≤ r11Of 1)) (decide (1 ≤ r11Of 2)) (decide (1 ≤ r11Of 3)) (decide (1 ≤ r11Of 4)) 0) +
       c2 (t2MinE0 m0 m1 m2 csz2 badE u0 u1 u2 u3 u4 (decide (1 ≤ r11Of 0)) (decide (1 ≤ r11Of 1)) (decide (1 ≤ r11Of 2)) (decide (1 ≤ r11Of 3)) (decide (1 ≤ r11Of 4)) 1) +
       c2 (t2MinE0 m0 m1 m2 csz2 badE u0 u1 u2 u3 u4 (decide (1 ≤ r11Of 0)) (decide (1 ≤ r11Of 1)) (decide (1 ≤ r11Of 2)) (decide (1 ≤ r11Of 3)) (decide (1 ≤ r11Of 4)) 2)) +
      R0S_c2 + AU0_YY_card ≤ 15)
    (hsp_final :
      let uOf (k : Fin 5) : Nat := pick5 u0 u1 u2 u3 u4 k.1
      let fuOf (k : Fin 5) : Nat := diff3 (diff3 (uOf k) (buW m0 m1 m2 k.1)) csz2
      let sp0 := 15 + (r0 + 1 + p0 + (r0 - degW ew 0) + p0) + (r1 + 1 + p1 + (r1 - degW ew 1) + p1) +
        (r2 + 1 + p2 + (r2 - degW ew 2) + p2) + (r3 + p3 + (r3 - degW ew 3) + p3) + (r4 + p4 + (r4 - degW ew 4) + p4)
      let exPd :=
        (max (1 + p0 + pop3 (fuOf 0)) (2 * (pop3 u0 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 0) + r0 + qdW m0 m1 m2 0 - 11) - (1 + p0)) +
        (max (1 + p1 + pop3 (fuOf 1)) (2 * (pop3 u1 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 1) + r1 + qdW m0 m1 m2 1 - 11) - (1 + p1)) +
        (max (1 + p2 + pop3 (fuOf 2)) (2 * (pop3 u2 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 2) + r2 + qdW m0 m1 m2 2 - 11) - (1 + p2)) +
        (max (p3 + pop3 (fuOf 3)) (2 * (pop3 u3 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 3) + r3 + 2 + qdW m0 m1 m2 3 - 11) - p3) +
        (max (p4 + pop3 (fuOf 4)) (2 * (pop3 u4 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 4) + r4 + 2 + qdW m0 m1 m2 4 - 11) - p4)
      let sfAY := sumForcedAY (fuOf 0) (fuOf 1) (fuOf 2) (fuOf 3) (fuOf 4) badE
      sp0 + exPd + sfAY + 6 * M_card ≤ 120 ∧ sp0 + exPd + sfAY ≤ 72) : False := by
  let pOf (k : Fin 5) : Nat := pick5 p0 p1 p2 p3 p4 k.1
  let rOf (k : Fin 5) : Nat := pick5 r0 r1 r2 r3 r4 k.1
  let uOf (k : Fin 5) : Nat := pick5 u0 u1 u2 u3 u4 k.1
  let fuOf (k : Fin 5) : Nat := diff3 (diff3 (uOf k) (buW m0 m1 m2 k.1)) csz2
  let tOf (j : Fin 3) : Nat := (if j.1 = 0 then t0 else if j.1 = 1 then t1 else t2)
  let cyOf (k : Fin 5) : Nat := min (maxAcW (tdW m0 m1 m2 k.1) (tdLW k.1) (qdW m0 m1 m2 k.1) (rOf k) - baW k.1 - pOf k) (6 - ((rOf k - degW ew k.1) + pOf k))
  let r11Of (k : Fin 5) : Nat := 11 - rOf k - 2 * tdLW k.1 - qdW m0 m1 m2 k.1 - pop3 (uOf k) - tdW m0 m1 m2 k.1 - pOf k
  let mtOf (k : Fin 5) : Nat := min (4 - pOf k) (r11Of k / 2)
  let blkW := b2n (mtOf 0 == 0) + b2n (mtOf 1 == 0) * 2 + b2n (mtOf 2 == 0) * 4 + b2n (mtOf 3 == 0) * 8 + b2n (mtOf 4 == 0) * 16
  let mc := mcE0 m0 m1 m2 csz2 blkW t0 t1 t2
  let mpF := min 4 (b2n (0 < p0) + b2n (0 < p1) + b2n (0 < p2) + b2n (0 < p3) + b2n (0 < p4))
  let P := p0 + p1 + p2 + p3 + p4
  have hmain_leaf :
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
      qNeedE0 csz2 rq0 rq1 rq2 t0 t1 t2 ac0 ac1 ac2 ≤ remQ := by
    intro bu0 bu1 bu2 bu3 bu4 td0 td1 td2 td3 td4 qd0 qd1 qd2 qd3 qd4 ma0 ma1 ma2 ma3 ma4
      nw0 nw1 nw2 nw3 nw4 P' mpF' eRYW sp0 fu0 fu1 fu2 fu3 fu4 mf0 mf1 mf2 mf3 mf4 exPd
      r11_0 r11_1 r11_2 r11_3 r11_4 mt0 mt1 mt2 mt3 mt4 sumMt blkW' nv0 nv1 nv2 nv3 nv4 rq0 rq1 rq2 sfAY
      t2_0 t2_1 t2_2 c2Ex cy0 cy1 cy2 cy3 cy4 ac0 ac1 ac2 sA fAY0 fAY1 fAY2 maxT3 mc' maxR3 usedC2 remQ tt c0m c1m c2m covMin
    have hsp_f1 : sp0 + exPd + sfAY + 6 * M_card ≤ 120 := hsp_final.1
    have hm_c2 : c2 t0 + c2 t1 + c2 t2 + c2Ex + R0S_c2 + AU0_YY_card ≤ 15 := hc2_mass
    have hrq0 : rq0 ≤ covU0 0 := hreq_le 0
    have hrq1 : rq1 ≤ covU0 1 := hreq_le 1
    have hrq2 : rq2 ≤ covU0 2 := hreq_le 2
    have htc0 : t0 + t2_0 ≤ tcU0 0 := htcU0_ge 0
    have htc1 : t1 + t2_1 ≤ tcU0 1 := htcU0_ge 1
    have htc2 : t2 + t2_2 ≤ tcU0 2 := htcU0_ge 2
    have hf0 : fAY0 ≤ pcWY 0 := hfAY_le 0
    have hf1 : fAY1 ≤ pcWY 1 := hfAY_le 1
    have hf2 : fAY2 ≤ pcWY 2 := hfAY_le 2
    have hsf : sfAY ≤ AU0_WY_card := hsf_le
    have ha0 : pcWY 0 ≤ ac0 := haCap_le 0
    have ha1 : pcWY 1 ≤ ac1 := haCap_le 1
    have ha2 : pcWY 2 ≤ ac2 := haCap_le 2
    have hsA : AU0_WY_card ≤ sA := hsA_le
    have hP16 : P' ≤ 16 := hP_and_tbl.1
    have hR0_ge4 : 4 ≤ R0S_card := hP_and_tbl.2.1
    have hR0_M : R0S_card + 3 + pop3 csz2 ≤ M_card := hP_and_tbl.2.2.1
    have hsumMt2 : 3 * R0S_card ≤ (24 - P') + sumMt := hP_and_tbl.2.2.2.1
    have hR0_mc : R0S_card ≤ 4 * mc' := hP_and_tbl.2.2.2.2.1
    have htbl_fn : ∀ Rmax, R0S_card ≤ Rmax → Rmax ≤ 12 → tbl4E0 mc' mpF' P' Rmax ≤ R0S_c2 := hP_and_tbl.2.2.2.2.2
    have hhb_e : eRYW + (tcU0 0 + tcU0 1 + tcU0 2) + (covU0 0 + covU0 1 + covU0 2) ≤ 12 + P' := hhb_raw
    clear_value bu0 bu1 bu2 bu3 bu4 td0 td1 td2 td3 td4 qd0 qd1 qd2 qd3 qd4 ma0 ma1 ma2 ma3 ma4 nw0 nw1 nw2 nw3 nw4 nv0 nv1 nv2 nv3 nv4 fu0 fu1 fu2 fu3 fu4 mf0 mf1 mf2 mf3 mf4 r11_0 r11_1 r11_2 r11_3 r11_4 mt0 mt1 mt2 mt3 mt4 cy0 cy1 cy2 cy3 cy4 blkW' sp0 exPd sfAY t2_0 t2_1 t2_2 c2Ex ac0 ac1 ac2 sA fAY0 fAY1 fAY2 rq0 rq1 rq2 sumMt eRYW P' mpF' mc'
    have hmT_le : M_card ≤ maxT3 :=
      le_min hT12 ((Nat.le_div_iff_mul_le (by decide)).mpr (by clear * - hsp_f1; omega))
    have hmaxT3_le12 : maxT3 ≤ 12 := min_le_left _ _
    clear_value maxT3
    have hR0_le : R0S_card ≤ maxR3 :=
      le_min (by clear * - hR0_M hmT_le; omega)
        (le_min ((Nat.le_div_iff_mul_le (by decide)).mpr (by clear * - hsumMt2 hP16; omega)) hR0_mc)
    have hmaxR3_ge4 : 4 ≤ maxR3 := hR0_ge4.trans hR0_le
    have htbl_le : tbl4E0 mc' mpF' P' maxR3 ≤ R0S_c2 :=
      htbl_fn maxR3 hR0_le
        (le_trans (min_le_left _ _) (le_trans (Nat.sub_le _ _) (le_trans (Nat.sub_le _ _) hmaxT3_le12)))
    have hAUY_remQ : usedC2 + AU0_YY_card ≤ 15 := by
      have huc : usedC2 = c2 t0 + c2 t1 + c2 t2 + c2Ex + tbl4E0 mc' mpF' P' maxR3 := rfl
      rw [huc]; clear * - hm_c2 htbl_le; omega
    clear_value usedC2
    have hcm_le (j : Fin 3) (rq t2 fAY : Nat) (hrq : rq ≤ covU0 j)
        (ht2 : tOf j + t2 ≤ tcU0 j) (hf : fAY ≤ pcWY j) :
        max rq (tOf j + t2 + fAY) ≤ covU0 j := by
      have hs := hcov_split j; have hp := hpcU0_eq j; exact max_le hrq (by clear * - hs hp ht2 hf; omega)
    have hc0m_le : c0m ≤ covU0 0 := hcm_le 0 rq0 t2_0 fAY0 hrq0 htc0 hf0
    have hc1m_le : c1m ≤ covU0 1 := hcm_le 1 rq1 t2_1 fAY1 hrq1 htc1 hf1
    have hc2m_le : c2m ≤ covU0 2 := hcm_le 2 rq2 t2_2 fAY2 hrq2 htc2 hf2
    have htt_le : tt ≤ tcU0 0 + tcU0 1 + tcU0 2 := by
      clear * - htc0 htc1 htc2; dsimp only [tt]; omega
    clear_value tt c0m c1m
    have hcov_sum_le : covMin ≤ covU0 0 + covU0 1 + covU0 2 := by
      have s0 := hcov_split 0; have s1 := hcov_split 1; have s2 := hcov_split 2
      have p0e := hpcU0_eq 0; have p1e := hpcU0_eq 1; have p2e := hpcU0_eq 2
      exact max_le (Nat.add_le_add (Nat.add_le_add hc0m_le hc1m_le) hc2m_le)
        (by clear * - s0 s1 s2 p0e p1e p2e hsf htt_le hAU0_WY_sum; omega)
    clear_value covMin
    have h2cov : 2 * covMin ≤ (12 + P' - eRYW) + sA + 2 * remQ := by
      have s0 := hcov_split 0; have s1 := hcov_split 1; have s2 := hcov_split 2
      have p0e := hpcU0_eq 0; have p1e := hpcU0_eq 1; have p2e := hpcU0_eq 2
      clear * - s0 s1 s2 p0e p1e p2e hsA hcov_sum_le hhb_e hAU0_WY_sum hAU0_YY_sum hAUY_remQ; omega
    have hq_j (j : Fin 3) (rq acj : Nat) (hrq : rq ≤ covU0 j) (hacj : pcWY j ≤ acj) :
        (if !bit csz2 j.1 then (rq - tOf j - acj + 1) / 2 else 0) ≤ pcYY j := by
      split_ifs with h
      · have htc_eq := htcU0_eq_when_csz1 j (by cases hb : bit csz2 j.1; rfl; simp [hb] at h)
        have hs := hcov_split j; have hp := hpcU0_eq j; dsimp only [tOf]; clear * - htc_eq hs hp hrq hacj; omega
      · exact Nat.zero_le _
    have hq_tot : qNeedE0 csz2 rq0 rq1 rq2 t0 t1 t2 ac0 ac1 ac2 ≤ remQ := by
      unfold qNeedE0
      have q0 : (if !bit csz2 0 then (rq0 - t0 - ac0 + 1) / 2 else 0) ≤ pcYY 0 := hq_j 0 rq0 ac0 hrq0 ha0
      have q1 : (if !bit csz2 1 then (rq1 - t1 - ac1 + 1) / 2 else 0) ≤ pcYY 1 := hq_j 1 rq1 ac1 hrq1 ha1
      have q2 : (if !bit csz2 2 then (rq2 - t2 - ac2 + 1) / 2 else 0) ≤ pcYY 2 := hq_j 2 rq2 ac2 hrq2 ha2
      clear * - q0 q1 q2 hAU0_YY_sum hAUY_remQ; omega
    refine ⟨hmaxR3_ge4, by clear * - hAUY_remQ; omega, hc0m_le.trans (hcov_le6 0), hc1m_le.trans (hcov_le6 1), hc2m_le.trans (hcov_le6 2), by clear * - hhb_e htt_le hcov_sum_le; omega, h2cov, hq_tot⟩
  have hsp_leaf :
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
      sp0 + exPd + sfAY ≤ 72 ∧ 7 ≤ min 12 ((120 - (sp0 + exPd + sfAY)) / 6) := by
    exact ⟨hsp_final.2, aux_sp7 hsp_final.1 hP_and_tbl.2.1 hP_and_tbl.2.2.1⟩
  have huc0 : uCard 0 ≤ min 7 (min (4 + pop3 u0) ((11 - r0 - qdW m0 m1 m2 0 + maxAcW (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) r0) / 2)) := huc_le_uh 0
  have huc1 : uCard 1 ≤ min 7 (min (4 + pop3 u1) ((11 - r1 - qdW m0 m1 m2 1 + maxAcW (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) r1) / 2)) := huc_le_uh 1
  have huc2 : uCard 2 ≤ min 7 (min (4 + pop3 u2) ((11 - r2 - qdW m0 m1 m2 2 + maxAcW (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) r2) / 2)) := huc_le_uh 2
  have huc3 : uCard 3 ≤ min 7 (min (4 + pop3 u3) ((11 - r3 - 2 - qdW m0 m1 m2 3 + maxAcW (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) r3) / 2)) := huc_le_uh 3
  have huc4 : uCard 4 ≤ min 7 (min (4 + pop3 u4) ((11 - r4 - 2 - qdW m0 m1 m2 4 + maxAcW (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) r4) / 2)) := huc_le_uh 4
  have hleafS : A0E0Decide.CheckLeafE0Sound := (show A0E0Decide.CheckLeafE0Sound ∧ A0E0Decide.CheckTripleE0Sound from hSound).1
  have htripleS : A0E0Decide.CheckTripleE0Sound := (show A0E0Decide.CheckLeafE0Sound ∧ A0E0Decide.CheckTripleE0Sound from hSound).2
  have hleaf : checkLeafE0 m0 m1 m2 ew badE p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 = true :=
    hleafS hDp (m0 := m0) (m1 := m1) (m2 := m2) (ew := ew) (badE := badE)
      (p0 := p0) (p1 := p1) (p2 := p2) (p3 := p3) (p4 := p4)
      (r0 := r0) (r1 := r1) (r2 := r2) (r3 := r3) (r4 := r4)
      (bmask := bmask) (csz2 := csz2) (u0 := u0) (u1 := u1) (u2 := u2) (u3 := u3) (u4 := u4)
      (t0 := t0) (t1 := t1) (t2 := t2) hbm_le7 hcsz_le7
      ⟨hu_le 0, hsub_bu 0⟩ ⟨hu_le 1, hsub_bu 1⟩ ⟨hu_le 2, hsub_bu 2⟩
      ⟨hu_le 3, hsub_bu 3⟩ ⟨hu_le 4, hsub_bu 4⟩
      (by have h := hna_le_ma 0; change max (1 + p0 + pop3 (diff3 (diff3 u0 (buW m0 m1 m2 0)) csz2)) (2 * (pop3 u0 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 0) + r0 + 0 + qdW m0 m1 m2 0 - 11) ≤ maxAcW (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) r0 at h; simpa only [Nat.add_zero] using h)
      (by have h := hna_le_ma 1; change max (1 + p1 + pop3 (diff3 (diff3 u1 (buW m0 m1 m2 1)) csz2)) (2 * (pop3 u1 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 1) + r1 + 0 + qdW m0 m1 m2 1 - 11) ≤ maxAcW (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) r1 at h; simpa only [Nat.add_zero] using h)
      (by have h := hna_le_ma 2; change max (1 + p2 + pop3 (diff3 (diff3 u2 (buW m0 m1 m2 2)) csz2)) (2 * (pop3 u2 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 2) + r2 + 0 + qdW m0 m1 m2 2 - 11) ≤ maxAcW (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) r2 at h; simpa only [Nat.add_zero] using h)
      (by have h := hna_le_ma 3; change max (0 + p3 + pop3 (diff3 (diff3 u3 (buW m0 m1 m2 3)) csz2)) (2 * (pop3 u3 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 3) + r3 + 2 + qdW m0 m1 m2 3 - 11) ≤ maxAcW (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) r3 at h; simpa only [Nat.zero_add] using h)
      (by have h := hna_le_ma 4; change max (0 + p4 + pop3 (diff3 (diff3 u4 (buW m0 m1 m2 4)) csz2)) (2 * (pop3 u4 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 4) + r4 + 2 + qdW m0 m1 m2 4 - 11) ≤ maxAcW (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) r4 at h; simpa only [Nat.zero_add] using h)
      (hmf_le_uh 0) (hmf_le_uh 1) (hmf_le_uh 2) (hmf_le_uh 3) (hmf_le_uh 4)
      (by have h := hsum11 0; change r0 + 0 + qdW m0 m1 m2 0 + pop3 u0 + tdW m0 m1 m2 0 + p0 ≤ 11 at h; clear * - h; omega)
      (by have h := hsum11 1; change r1 + 0 + qdW m0 m1 m2 1 + pop3 u1 + tdW m0 m1 m2 1 + p1 ≤ 11 at h; clear * - h; omega)
      (by have h := hsum11 2; change r2 + 0 + qdW m0 m1 m2 2 + pop3 u2 + tdW m0 m1 m2 2 + p2 ≤ 11 at h; clear * - h; omega)
      (by have h := hsum11 3; change r3 + 2 + qdW m0 m1 m2 3 + pop3 u3 + tdW m0 m1 m2 3 + p3 ≤ 11 at h; clear * - h; omega)
      (by have h := hsum11 4; change r4 + 2 + qdW m0 m1 m2 4 + pop3 u4 + tdW m0 m1 m2 4 + p4 ≤ 11 at h; clear * - h; omega)
      (fun h => let e := hedge 0 1 (by decide) h; ⟨e.1, e.2.trans (Nat.add_le_add huc0 huc1)⟩)
      (fun h => let e := hedge 0 2 (by decide) h; ⟨e.1, e.2.trans (Nat.add_le_add huc0 huc2)⟩)
      (fun h => let e := hedge 1 2 (by decide) h; ⟨e.1, e.2.trans (Nat.add_le_add huc1 huc2)⟩)
      (fun h => let e := hedge 0 3 (by decide) h; ⟨e.1, e.2.trans (Nat.add_le_add huc0 huc3)⟩)
      (fun h => let e := hedge 1 3 (by decide) h; ⟨e.1, e.2.trans (Nat.add_le_add huc1 huc3)⟩)
      (fun h => let e := hedge 2 3 (by decide) h; ⟨e.1, e.2.trans (Nat.add_le_add huc2 huc3)⟩)
      (fun h => let e := hedge 0 4 (by decide) h; ⟨e.1, e.2.trans (Nat.add_le_add huc0 huc4)⟩)
      (fun h => let e := hedge 1 4 (by decide) h; ⟨e.1, e.2.trans (Nat.add_le_add huc1 huc4)⟩)
      (fun h => let e := hedge 2 4 (by decide) h; ⟨e.1, e.2.trans (Nat.add_le_add huc2 huc4)⟩)
      hP_and_tbl.1 hru_raw (ht_rng 0) (ht_rng 1) (ht_rng 2)
      (hneed_k 0) (hneed_k 1) (hneed_k 2) (hneed_k 3) (hneed_k 4)
      hsp_leaf hmain_leaf
  have hpd_pre :
      let b0 := r0 + 1 + p0 + (r0 - degW ew 0) + p0
      let b1 := r1 + 1 + p1 + (r1 - degW ew 1) + p1
      let b2 := r2 + 1 + p2 + (r2 - degW ew 2) + p2
      let b3 := r3 + p3 + (r3 - degW ew 3) + p3
      15 + b0 ≤ 72 ∧ 15 + b0 + b1 ≤ 72 ∧ 15 + b0 + b1 + b2 ≤ 72 ∧ 15 + b0 + b1 + b2 + b3 ≤ 72 :=
    aux_pd_pre hsp_final.2
  have hov_le : ∀ {a b c d : Nat}, 7 + a + b ≤ c → c ≤ d → 7 + b ≤ d := fun {a b c d} h1 h2 =>
    Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right 7 a) b) (h1.trans h2)
  have hleaf' : checkLeafE0 m0 m1 m2 ew (or10 ew (or10 512 (or10 (maskForb m0) (or10 (maskForb m1) (maskForb m2)))))
      p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 = true := by
    rw [← hforbE_def, ← hbadE_def]; exact hleaf
  have htrue : checkTripleE0 m0 m1 m2 = true :=
    htripleS (m0 := m0) (m1 := m1) (m2 := m2) (ew := ew) (p0 := p0) (p1 := p1) (p2 := p2) (p3 := p3) (p4 := p4) (r0 := r0) (r1 := r1) (r2 := r2) (r3 := r3) (r4 := r4) hew511 (hforbE_def ▸ hdisj_forb)
      (hp_le 0) (hp_le 1) (hp_le 2) (hp_le 3) (hp_le 4) (hr_rng 0) (hr_rng 1) (hr_rng 2) (hr_rng 3) (hr_rng 4)
      (hvalW 0) (hvalW 1) (hvalW 2) (hvalW 3) (hvalW 4)
      (fun h => hov_le (hedge 0 1 (by decide) h).2 (Nat.add_le_add ((huc_le_uh 0).trans (huh_le 0)) ((huc_le_uh 1).trans (huh_le 1))))
      (fun h => hov_le (hedge 0 2 (by decide) h).2 (Nat.add_le_add ((huc_le_uh 0).trans (huh_le 0)) ((huc_le_uh 2).trans (huh_le 2))))
      (fun h => hov_le (hedge 1 2 (by decide) h).2 (Nat.add_le_add ((huc_le_uh 1).trans (huh_le 1)) ((huc_le_uh 2).trans (huh_le 2))))
      (fun h => hov_le (hedge 0 3 (by decide) h).2 (Nat.add_le_add ((huc_le_uh 0).trans (huh_le 0)) ((huc_le_uh 3).trans (huh_le 3))))
      (fun h => hov_le (hedge 1 3 (by decide) h).2 (Nat.add_le_add ((huc_le_uh 1).trans (huh_le 1)) ((huc_le_uh 3).trans (huh_le 3))))
      (fun h => hov_le (hedge 2 3 (by decide) h).2 (Nat.add_le_add ((huc_le_uh 2).trans (huh_le 2)) ((huc_le_uh 3).trans (huh_le 3))))
      (fun h => hov_le (hedge 0 4 (by decide) h).2 (Nat.add_le_add ((huc_le_uh 0).trans (huh_le 0)) ((huc_le_uh 4).trans (huh_le 4))))
      (fun h => hov_le (hedge 1 4 (by decide) h).2 (Nat.add_le_add ((huc_le_uh 1).trans (huh_le 1)) ((huc_le_uh 4).trans (huh_le 4))))
      (fun h => hov_le (hedge 2 4 (by decide) h).2 (Nat.add_le_add ((huc_le_uh 2).trans (huh_le 2)) ((huc_le_uh 4).trans (huh_le 4))))
      hpd_pre.1 hpd_pre.2.1 hpd_pre.2.2.1 hpd_pre.2.2.2 hleaf'
  rw [hfalse] at htrue; exact Bool.false_ne_true htrue

set_option maxHeartbeats 2400000 in
private lemma a0_e0_main (hSound : A0E0Decide.E0Sound) (hDp : DpE0Ok) (hTr : TriplesOk) (hG1 : G1) (hG2 : G2) (hG3 : G3) (hG4 : G4)
    {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c)
    (hbal : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c')
    (hpos : ∀ i : I, 1 ≤ csz c i)
    (hr6 : ∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) → ∀ v, rdeg M D v ≤ 6)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hrx : rdeg M A x = 6) (hacx : ac A x = 3) (htdx : td M x = 0)
    (hY5_0 : (a0_Y5 M c A x).card = 0) : False := by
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
  have hux_card : (used c A x).card = 3 := by rw [used_card hc hA x, htdx, hacx]
  have hfull : ∀ y ∈ Y, used c A x ∪ used c A y = univ := fun y hy => no_add hA hmin (mem_nb.mp hy)
  let F0 : Finset I := (univ : Finset I) \ used c A x
  have hF0_card : F0.card = 4 := by
    have := card_sdiff_add_card_eq_card (subset_univ (used c A x))
    rw [card_univ, Fintype.card_fin, hux_card] at this
    change F0.card + _ = 7 at this; omega
  have hF0_sub_Y : ∀ y ∈ Y, F0 ⊆ used c A y := fun y hy col hcol =>
    (mem_union.mp (hfull y hy ▸ mem_univ col)).resolve_left (mem_sdiff.mp hcol).2
  -- AY = empty since Y5.card = 0!
  have hAY_empty : a0_AY M c A x = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro p hp
    have hpA := (mem_filter.mp hp).1
    obtain ⟨y, hyp⟩ := card_pos.mp (by rw [pair2 (hA.1 p hpA).1]; omega : 0 < p.1.card)
    have hyY : y ∈ Y := (mem_filter.mp hp).2.2 hyp
    have hy5 : y ∈ a0_Y5 M c A x := mem_filter.mpr ⟨hyY, p, hp, hyp⟩
    have : 0 < (a0_Y5 M c A x).card := card_pos.mpr ⟨y, hy5⟩
    omega
  -- Define m0, m1, m2 (same bits as a0_setup's a0_mask5!)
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
    fin_cases j
    · exact (a0_bit_mask5 _ _ _ _ _).1
    · exact (a0_bit_mask5 _ _ _ _ _).1
    · exact (a0_bit_mask5 _ _ _ _ _).1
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
      intro hmem
      exact disjoint_left.mp ((hA.1 _ (hA_xw j)).2 (Bs j) (hBs_c j)) hmem (by simp)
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
  have hfalse : checkTripleE0 m0 m1 m2 = false :=
    checkTripleE0_all_false hTr hG1 hG2 hG3 hG4 (hm_valid 0) (hm_valid 1) (hm_valid 2)
      (hm_ov 0 1 (by decide)) (hm_ov 0 2 (by decide)) (hm_ov 1 2 (by decide)) hcanon
  -- Edge mask ew on W (bits 0..8; bit 9 = false since {ws 3, ws 4} not in Pairs M!)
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
    have bit_cons (b : Bool) (v : Nat) :
        bit (b2n b + 2 * v) 0 = b ∧ ∀ k, bit (b2n b + 2 * v) (k + 1) = bit v k := by
      constructor
      · unfold bit b2n; cases b <;> simp [Nat.add_mul_mod_self_left]
      · intro k; unfold bit b2n
        have hdiv : (if b = true then 1 else 0) + 2 * v = 2 * v + (if b = true then 1 else 0) := by omega
        rw [hdiv, pow_succ', ← Nat.div_div_eq_div_mul]
        cases b <;> simp [Nat.mul_add_div (by omega : 0 < 2)]
    have hbit9 (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) :
        let v := b2n b0 + 2 * b2n b1 + 4 * b2n b2 + 8 * b2n b3 + 16 * b2n b4 +
                 32 * b2n b5 + 64 * b2n b6 + 128 * b2n b7 + 256 * b2n b8
        v ≤ 511 ∧ bit v 0 = b0 ∧ bit v 1 = b1 ∧ bit v 2 = b2 ∧ bit v 3 = b3 ∧
        bit v 4 = b4 ∧ bit v 5 = b5 ∧ bit v 6 = b6 ∧ bit v 7 = b7 ∧ bit v 8 = b8 ∧ bit v 9 = false := by
      have hb (b : Bool) : b2n b ≤ 1 := by cases b <;> decide
      have hv : b2n b0 + 2 * b2n b1 + 4 * b2n b2 + 8 * b2n b3 + 16 * b2n b4 +
                32 * b2n b5 + 64 * b2n b6 + 128 * b2n b7 + 256 * b2n b8 =
                b2n b0 + 2 * (b2n b1 + 2 * (b2n b2 + 2 * (b2n b3 + 2 * (b2n b4 +
                2 * (b2n b5 + 2 * (b2n b6 + 2 * (b2n b7 + 2 * (b2n b8 + 2 * 0)))))))) := by ring
      refine ⟨by have := hb b0; have := hb b1; have := hb b2; have := hb b3; have := hb b4; have := hb b5; have := hb b6; have := hb b7; have := hb b8; omega, ?_⟩
      rw [hv]; simp only [bit_cons, show bit 0 0 = false from rfl, and_self]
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
    rw [hew_props.2 _ (a0_pairIdx_lt10 a b hab)]
    exact a0_eOf_pair (fun u v => decide (({ws u, ws v} : B) ∈ E))
      (fun u v => by rw [Finset.pair_comm]) (decide_eq_false hw34_notE) a b hab
  let forbE := or10 512 (or10 (maskForb m0) (or10 (maskForb m1) (maskForb m2)))
  let badE := or10 ew forbE
  have hforb_le : forbE ≤ 1023 := or10_le _ _
  have hdisj_forb : disj10 ew forbE = true := by
    have h512 : disj10 ew 512 = true := by
      rw [disj10_iff]; intro e he; rw [hew_props.2 e he]
      interval_cases e <;> simp [eOf, bit]
    have hm_disj (j : Fin 3) : disj10 ew (maskForb (mOf j)) = true := by
      rw [disj10_iff]; intro e he
      have hpair_not (a b : Fin 5) (hab : a ≠ b) (hE : ({ws a, ws b} : B) ∈ E) (ha : ws a ∈ (Bs j).1) (hb : ws b ∈ (Bs j).1) : False :=
        E19H4Absorb7Pd9.lin_disj_pair_triple hL hM (T := Bs j) (hws_inj.ne hab) ha hb (mem_sdiff.mp hE).1
      have hchk (a b : Fin 5) (hab : a ≠ b) (h1 : bit ew e = decide (({ws a, ws b} : B) ∈ E))
          (h2 : bit (maskForb (mOf j)) e = (bit (mOf j) a.1 && bit (mOf j) b.1)) :
          (!(bit ew e && bit (maskForb (mOf j)) e)) = true := by
        rw [h1, h2, hm_bits j a, hm_bits j b]
        rw [Bool.not_eq_true']; by_contra h
        have h' := Bool.eq_true_of_not_eq_false h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
        exact hpair_not a b hab h'.1 h'.2.1 h'.2.2
      have hm := a0_maskForb_bits (mOf j)
      have hew_e := hew_props.2 e he
      interval_cases e
      · exact hchk 0 1 (by decide) hew_e hm.1
      · exact hchk 0 2 (by decide) hew_e hm.2.1
      · exact hchk 0 3 (by decide) hew_e hm.2.2.1
      · exact hchk 0 4 (by decide) hew_e hm.2.2.2.1
      · exact hchk 1 2 (by decide) hew_e hm.2.2.2.2.1
      · exact hchk 1 3 (by decide) hew_e hm.2.2.2.2.2.1
      · exact hchk 1 4 (by decide) hew_e hm.2.2.2.2.2.2.1
      · exact hchk 2 3 (by decide) hew_e hm.2.2.2.2.2.2.2.1
      · exact hchk 2 4 (by decide) hew_e hm.2.2.2.2.2.2.2.2.1
      · rw [hew_e]; rfl
    exact disj10_or10_right (by omega) (or10_le _ _) h512
      (disj10_or10_right (maskForb_le _) (or10_le _ _) (hm_disj 0)
        (disj10_or10_right (maskForb_le _) (maskForb_le _) (hm_disj 1) (hm_disj 2)))
  -- Degrees in R[W]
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
      rw [← he]; exact a0_ite_eq_b2n _ (hew_pair a b hab)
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
  -- F0-colored A-edges touching Y (all go between W and Y since AY = empty!)
  let AF := A.filter fun p => p.2 ∉ used c A x
  let pzS (w : V) : Assign := AF.filter fun p => w ∈ p.1 ∧ (p.1 ∩ Y).Nonempty
  let pOf (k : Fin 5) : Nat := (pzS (ws k)).card
  let p0 := pOf 0; let p1 := pOf 1; let p2 := pOf 2; let p3 := pOf 3; let p4 := pOf 4
  let rOf (k : Fin 5) : Nat := if 0 < pOf k then rdeg M A (ws k) else degW ew k.1
  let r0 := rOf 0; let r1 := rOf 1; let r2 := rOf 2; let r3 := rOf 3; let r4 := rOf 4
  -- Every w in W has nb E w partitioned into W and Y (since x not in nb E w)
  have hnb_split (k : Fin 5) : degW ew k.1 + (nb E (ws k) ∩ Y).card = rdeg M A (ws k) := by
    change degW ew k.1 + (nb E (ws k) ∩ Y).card = PairDegree E (ws k)
    rw [← hdegW_eq k, ← nb_card hE2 (ws k)]
    have hdisj : Disjoint (nb E (ws k) ∩ W) (nb E (ws k) ∩ Y) := disjoint_left.mpr fun u h1 h2 =>
      (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_insert_of_mem (mem_inter.mp h2).2)
    have hun : (nb E (ws k) ∩ W) ∪ (nb E (ws k) ∩ Y) = nb E (ws k) := by
      ext u; simp only [mem_union, mem_inter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hu
        by_cases huY : u ∈ Y
        · exact Or.inr ⟨hu, huY⟩
        · have hux : u ≠ x := fun h => by
            subst h; have h1 := mem_nb.mp hu; rw [Finset.pair_comm] at h1
            exact (mem_sdiff.mp (hws_W k)).2 (mem_insert_of_mem (mem_nb.mpr h1))
          exact Or.inl ⟨hu, mem_sdiff.mpr ⟨mem_univ u, by simp [hux, huY]⟩⟩
    rw [← card_union_of_disjoint hdisj, hun]
  have hr_le_rdeg (k : Fin 5) : rOf k ≤ rdeg M A (ws k) := by
    dsimp only [rOf]
    split_ifs
    · exact le_rfl
    · have := hnb_split k; omega
  have hnw_le (k : Fin 5) : rOf k - degW ew k.1 ≤ (nb E (ws k) ∩ Y).card := by
    have := hnb_split k; have := hr_le_rdeg k; omega
  have hpz_rdeg (k : Fin 5) (hp : 0 < pOf k) : 5 ≤ rdeg M A (ws k) ∧ rdeg M A (ws k) ≤ 6 := by
    obtain ⟨p, hp'⟩ := card_pos.mp hp
    obtain ⟨hpAF, hwp, ⟨y, hy⟩⟩ := mem_filter.mp hp'
    obtain ⟨hpA, hpcol⟩ := mem_filter.mp hpAF
    have hyP := (mem_inter.mp hy).1; have hyY := (mem_inter.mp hy).2
    have hwy : ws k ≠ y := fun h => (mem_sdiff.mp (hws_W k)).2 (mem_insert_of_mem (h ▸ hyY))
    have hpeq : p.1 = {y, ws k} := by
      obtain ⟨z, hzy, hz⟩ := ends (pair2 (hA.1 p hpA).1) hyP
      have : ws k = z := (show ws k = y ∨ ws k = z by simpa [hz] using hwp).resolve_left hwy
      rw [hz, this]
    have hp1 : (({y, ws k} : B), p.2) ∈ A := (Prod.ext hpeq rfl : p = ({y, ws k}, p.2)) ▸ hpA
    have h5 := (swap_rdeg_ge hA hmin (mem_nb.mp hyY) hp1 hpcol).2
    exact ⟨by omega, hr6 A hA hmin (ws k)⟩
  have hnbY_add_pz (k : Fin 5) : (nb E (ws k) ∩ Y).card + pOf k ≤ 6 := by
    let Sy := (pzS (ws k)).biUnion fun p => p.1 ∩ Y
    have hcard : Sy.card = pOf k := by
      rw [card_biUnion]
      · calc ∑ p ∈ pzS (ws k), (p.1 ∩ Y).card = ∑ _p ∈ pzS (ws k), 1 := sum_congr rfl fun p hp => by
              obtain ⟨hpAF, hwp, ⟨y, hy⟩⟩ := mem_filter.mp hp
              have hpA := (mem_filter.mp hpAF).1
              have hyP := (mem_inter.mp hy).1; have hyY := (mem_inter.mp hy).2
              have hwy : ws k ≠ y := fun h => (mem_sdiff.mp (hws_W k)).2 (mem_insert_of_mem (h ▸ hyY))
              have hpeq : p.1 = {y, ws k} := by
                obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 p hpA).1) hyP
                have : ws k = z := (show ws k = y ∨ ws k = z by simpa [hz] using hwp).resolve_left hwy
                rw [hz, this]
              have hwY : ws k ∉ Y := fun h => (mem_sdiff.mp (hws_W k)).2 (mem_insert_of_mem h)
              have : p.1 ∩ Y = {y} := by
                rw [hpeq]; ext u; simp only [mem_inter, mem_insert, mem_singleton]
                exact ⟨fun ⟨h, hY⟩ => h.elim id (fun h1 => (hwY (h1 ▸ hY)).elim), fun h => ⟨Or.inl h, h ▸ hyY⟩⟩
              rw [this, card_singleton]
          _ = pOf k := by rw [sum_const, smul_eq_mul, mul_one]
      · intro p hp q hq hne
        refine disjoint_left.mpr fun y h1 h2 => ?_
        have hpA := (mem_filter.mp (mem_filter.mp hp).1).1; have hqA := (mem_filter.mp (mem_filter.mp hq).1).1
        have hwy : ws k ≠ y := fun h => (mem_sdiff.mp (hws_W k)).2 (mem_insert_of_mem (h ▸ (mem_inter.mp h1).2))
        have heqp : p.1 = {y, ws k} := by
          obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 p hpA).1) (mem_inter.mp h1).1
          have : ws k = z := (show ws k = y ∨ ws k = z by simpa [hz] using (mem_filter.mp hp).2.1).resolve_left hwy
          rw [hz, this]
        have heqq : q.1 = {y, ws k} := by
          obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 q hqA).1) (mem_inter.mp h2).1
          have : ws k = z := (show ws k = y ∨ ws k = z by simpa [hz] using (mem_filter.mp hq).2.1).resolve_left hwy
          rw [hz, this]
        exact (hA.2 p hpA q hqA hne).1 (heqp.trans heqq.symm)
    have hdisj : Disjoint (nb E (ws k) ∩ Y) Sy := disjoint_left.mpr fun y h1 h2 => by
      obtain ⟨p, hp, hy⟩ := mem_biUnion.mp h2
      have hpA := (mem_filter.mp (mem_filter.mp hp).1).1
      have hwy : ws k ≠ y := fun h => (mem_sdiff.mp (hws_W k)).2 (mem_insert_of_mem (h ▸ (mem_inter.mp h1).2))
      have heq : p.1 = {ws k, y} := by
        obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 p hpA).1) (mem_filter.mp hp).2.1
        have : y = z := (show y = ws k ∨ y = z by simpa [hz] using (mem_inter.mp hy).1).resolve_left hwy.symm
        rw [hz, this]
      exact (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h1).1)).2 (mem_image.mpr ⟨p, hpA, heq⟩)
    have hsub : (nb E (ws k) ∩ Y) ∪ Sy ⊆ Y := union_subset inter_subset_right (biUnion_subset.mpr fun _ _ => inter_subset_right)
    have hc' := card_le_card hsub; rw [card_union_of_disjoint hdisj, hcard, hYcard] at hc'; exact hc'
  -- Vertex masks: bmask, csz2, uOf k
  let bmask : Nat :=
    b2n (decide (∃ f : I, f ∉ used c A x ∧ f ∉ used c A (ws 0))) +
    2 * b2n (decide (∃ f : I, f ∉ used c A x ∧ f ∉ used c A (ws 1))) +
    4 * b2n (decide (∃ f : I, f ∉ used c A x ∧ f ∉ used c A (ws 2)))
  let csz2 : Nat :=
    b2n (decide (2 ≤ csz c (is 0))) + 2 * b2n (decide (2 ≤ csz c (is 1))) + 4 * b2n (decide (2 ≤ csz c (is 2)))
  let u0 : Nat := b2n (decide (is 0 ∈ used c A (ws 0))) + 2 * b2n (decide (is 1 ∈ used c A (ws 0))) + 4 * b2n (decide (is 2 ∈ used c A (ws 0)))
  let u1 : Nat := b2n (decide (is 0 ∈ used c A (ws 1))) + 2 * b2n (decide (is 1 ∈ used c A (ws 1))) + 4 * b2n (decide (is 2 ∈ used c A (ws 1)))
  let u2 : Nat := b2n (decide (is 0 ∈ used c A (ws 2))) + 2 * b2n (decide (is 1 ∈ used c A (ws 2))) + 4 * b2n (decide (is 2 ∈ used c A (ws 2)))
  let u3 : Nat := b2n (decide (is 0 ∈ used c A (ws 3))) + 2 * b2n (decide (is 1 ∈ used c A (ws 3))) + 4 * b2n (decide (is 2 ∈ used c A (ws 3)))
  let u4 : Nat := b2n (decide (is 0 ∈ used c A (ws 4))) + 2 * b2n (decide (is 1 ∈ used c A (ws 4))) + 4 * b2n (decide (is 2 ∈ used c A (ws 4)))
  let uOf (k : Fin 5) : Nat := match k.1 with | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | _ => u4
  have hbm_props := bit_mask3 (decide (∃ f : I, f ∉ used c A x ∧ f ∉ used c A (ws 0)))
    (decide (∃ f : I, f ∉ used c A x ∧ f ∉ used c A (ws 1))) (decide (∃ f : I, f ∉ used c A x ∧ f ∉ used c A (ws 2)))
  have hcsz_props := bit_mask3 (decide (2 ≤ csz c (is 0))) (decide (2 ≤ csz c (is 1))) (decide (2 ≤ csz c (is 2)))
  have hu_le (k : Fin 5) : uOf k ≤ 7 := by
    fin_cases k <;> exact (bit_mask3 _ _ _).1
  have hu_bit (k : Fin 5) (j : Fin 3) : bit (uOf k) j.1 = decide (is j ∈ used c A (ws k)) := by
    have h (w : V) :
        bit (b2n (decide (is 0 ∈ used c A w)) + 2 * b2n (decide (is 1 ∈ used c A w)) + 4 * b2n (decide (is 2 ∈ used c A w))) j.1 =
        decide (is j ∈ used c A w) := by
      have hm := bit_mask3 (decide (is 0 ∈ used c A w)) (decide (is 1 ∈ used c A w)) (decide (is 2 ∈ used c A w))
      fin_cases j; exact hm.2.1; exact hm.2.2.1; exact hm.2.2.2
    fin_cases k <;> exact h _
  have hu_b0 (k : Fin 5) : bit (uOf k) 0 = decide (is 0 ∈ used c A (ws k)) := hu_bit k 0
  have hu_b1 (k : Fin 5) : bit (uOf k) 1 = decide (is 1 ∈ used c A (ws k)) := hu_bit k 1
  have hu_b2 (k : Fin 5) : bit (uOf k) 2 = decide (is 2 ∈ used c A (ws k)) := hu_bit k 2
  have hcsz_bit (j : Fin 3) : bit csz2 j.1 = decide (2 ≤ csz c (is j)) := by
    fin_cases j; exact hcsz_props.2.1; exact hcsz_props.2.2.1; exact hcsz_props.2.2.2
  have hbm_bit (j : Fin 3) : bit bmask j.1 = decide (∃ f : I, f ∉ used c A x ∧ f ∉ used c A (ws ⟨j.1, by omega⟩)) := by
    fin_cases j; exact hbm_props.2.1; exact hbm_props.2.2.1; exact hbm_props.2.2.2
  -- buW bit characterization
  have hbu_bit (k : Fin 5) (j : Fin 3) :
      bit (buW m0 m1 m2 k.1) j.1 = decide (k.1 = j.1 ∨ ws k ∈ (Bs j).1) := by
    rw [bit_buW_val m0 m1 m2 k j]
    fin_cases j
    · dsimp only; rw [hm0_bits k, or_decide_eq]; rfl
    · dsimp only; rw [hm1_bits k, or_decide_eq]; rfl
    · dsimp only; rw [hm2_bits k, or_decide_eq]; rfl
  have hbu_b0 (k : Fin 5) : bit (buW m0 m1 m2 k.1) 0 = decide (k.1 = 0 ∨ ws k ∈ (Bs 0).1) := hbu_bit k 0
  have hbu_b1 (k : Fin 5) : bit (buW m0 m1 m2 k.1) 1 = decide (k.1 = 1 ∨ ws k ∈ (Bs 1).1) := hbu_bit k 1
  have hbu_b2 (k : Fin 5) : bit (buW m0 m1 m2 k.1) 2 = decide (k.1 = 2 ∨ ws k ∈ (Bs 2).1) := hbu_bit k 2
  have hsub_bu (k : Fin 5) : sub3 (buW m0 m1 m2 k.1) (uOf k) = true := by
    refine sub3_of_bits ?_ ?_ ?_
    · intro h; rw [hbu_b0 k, decide_eq_true_eq] at h; rw [hu_b0 k, decide_eq_true_eq]
      rcases h with hk0 | hmem
      · have hkeq : k = 0 := Fin.ext hk0; subst hkeq; exact mem_union_right _ (mem_pc.mpr ⟨_, hA_xw 0, by simp, rfl⟩)
      · exact mem_union_left _ (mem_tc.mpr ⟨Bs 0, hmem, hBs_c 0⟩)
    · intro h; rw [hbu_b1 k, decide_eq_true_eq] at h; rw [hu_b1 k, decide_eq_true_eq]
      rcases h with hk1 | hmem
      · have hkeq : k = 1 := Fin.ext hk1; subst hkeq; exact mem_union_right _ (mem_pc.mpr ⟨_, hA_xw 1, by simp, rfl⟩)
      · exact mem_union_left _ (mem_tc.mpr ⟨Bs 1, hmem, hBs_c 1⟩)
    · intro h; rw [hbu_b2 k, decide_eq_true_eq] at h; rw [hu_b2 k, decide_eq_true_eq]
      rcases h with hk2 | hmem
      · have hkeq : k = 2 := Fin.ext hk2; subst hkeq; exact mem_union_right _ (mem_pc.mpr ⟨_, hA_xw 2, by simp, rfl⟩)
      · exact mem_union_left _ (mem_tc.mpr ⟨Bs 2, hmem, hBs_c 2⟩)
  -- td, qd, tdL, used, ac bounds for each ws k
  have hqd_le (k : Fin 5) : qdW m0 m1 m2 k.1 ≤ ((Triples M).filter fun T => T.card = 4 ∧ ws k ∈ T).card := by
    let Q3 : Finset (Fin 3) := univ.filter fun j => pop5 (mOf j) = 4 ∧ ws k ∈ (Bs j).1
    have hcard_Q : Q3.card = qdW m0 m1 m2 k.1 := by
      unfold qdW; rw [card_eq_sum_ones, sum_filter, Fin.sum_univ_three]
      change (if pop5 m0 = 4 ∧ ws k ∈ (Bs 0).1 then 1 else 0) +
             (if pop5 m1 = 4 ∧ ws k ∈ (Bs 1).1 then 1 else 0) +
             (if pop5 m2 = 4 ∧ ws k ∈ (Bs 2).1 then 1 else 0) = _
      rw [a0_ite_and_eq_b2n (pop5 m0) _ (hm0_bits k),
          a0_ite_and_eq_b2n (pop5 m1) _ (hm1_bits k),
          a0_ite_and_eq_b2n (pop5 m2) _ (hm2_bits k)]
    rw [← hcard_Q]
    refine card_le_card_of_injOn (fun j => (Bs j).1) ?_ ?_
    · intro j hj; obtain ⟨_, hp4, hmem⟩ := mem_filter.mp hj
      have h4 : (Bs j).1.card = 4 := by
        have hge : 4 ≤ (Bs j).1.card := by rw [← hp4, hm_pop j]; exact card_le_card inter_subset_left
        have hle := QuadFrame.maxSize hL _ (QuadCore.subset hM (mem_filter.mp (Bs j).2).1); omega
      exact mem_filter.mpr ⟨(Bs j).2, h4, hmem⟩
    · intro a _ b _ heq
      exact his_inj ((hBs_c a).symm.trans ((congrArg c (Subtype.ext heq)).trans (hBs_c b)))
  have hforbE_def : forbE = or10 512 (or10 (maskForb m0) (or10 (maskForb m1) (maskForb m2))) := rfl
  have hbadE_def : badE = or10 ew forbE := rfl
  have hbm_le7 : bmask ≤ 7 := hbm_props.1
  have hcsz_le7 : csz2 ≤ 7 := hcsz_props.1
  have hew_9 : bit ew 9 = false := hew_props.2 9 (by omega)
  clear_value badE forbE ew eOf bmask csz2 u0 u1 u2 u3 u4 m0 m1 m2
  have htd_le (k : Fin 5) : tdW m0 m1 m2 k.1 + (tc c (ws k) \ used c A x).card ≤ td M (ws k) := by
    have htc_card : (tc c (ws k)).card = td M (ws k) := by
      rw [← ti_card]; unfold tc
      exact card_image_of_injOn fun a ha b hb he => by
        by_contra hn; exact hc a b hn ⟨ws k, mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩⟩ he
    have hsp := card_sdiff_add_card_inter (tc c (ws k)) (used c A x)
    have hU : tdW m0 m1 m2 k.1 ≤ (tc c (ws k) ∩ used c A x).card := by
      let T3 : Finset (Fin 3) := univ.filter fun j => ws k ∈ (Bs j).1
      have hcard_T : T3.card = tdW m0 m1 m2 k.1 := by
        rw [card_eq_sum_ones, sum_filter, Fin.sum_univ_three]
        have hmb0 : bit m0 k.1 = decide (ws k ∈ (Bs 0).1) := hm_bits 0 k; have hmb1 : bit m1 k.1 = decide (ws k ∈ (Bs 1).1) := hm_bits 1 k; have hmb2 : bit m2 k.1 = decide (ws k ∈ (Bs 2).1) := hm_bits 2 k; rw [a0_tdW_fin m0 m1 m2 k, hmb0, hmb1, hmb2]
        have hnot (j : Fin 3) (h : k.1 = j.1) : ws k ∉ (Bs j).1 := by
          have hkeq : k = ⟨j.1, by omega⟩ := Fin.ext h; rw [hkeq]
          exact fun hm => disjoint_left.mp ((hA.1 _ (hA_xw j)).2 (Bs j) (hBs_c j)) hm (by simp)
        have hterm (j : Fin 3) : (if ws k ∈ (Bs j).1 then 1 else 0) = if k.1 = j.1 then 0 else b2n (decide (ws k ∈ (Bs j).1)) := by
          by_cases h : k.1 = j.1
          · rw [if_pos h, if_neg (hnot j h)]
          · rw [if_neg h]; by_cases hm : ws k ∈ (Bs j).1 <;> simp [b2n, hm]
        rw [hterm 0, hterm 1, hterm 2]; rfl
      rw [← hcard_T]
      refine card_le_card_of_injOn is ?_ (fun a _ b _ h => his_inj h)
      intro j hj
      exact mem_inter.mpr ⟨mem_tc.mpr ⟨Bs j, (mem_filter.mp hj).2, hBs_c j⟩, by rw [husedx]; fin_cases j <;> simp⟩
    omega
  have hU_inter (k : Fin 5) : (used c A (ws k) ∩ used c A x).card = pop3 (uOf k) := by
    have h1 : used c A (ws k) ∩ used c A x = (used c A x).filter (fun col => col ∈ used c A (ws k)) := by ext col; simp [and_comm]
    rw [h1, husedx, card_eq_sum_ones, sum_filter,
        sum_insert (by simp [his_inj.ne]), sum_pair (his_inj.ne (by decide))]
    unfold pop3; rw [a0_ite_eq_b2n _ (hu_b0 k), a0_ite_eq_b2n _ (hu_b1 k), a0_ite_eq_b2n _ (hu_b2 k)]; omega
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
    have hsub4 : used c A (ws k) \ used c A x ⊆ F0 := sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
    have hc4 := card_le_card hsub4; rw [hF0_card] at hc4
    have hp := hpz_F0_colors k; omega
  -- Swap F0 colors along E-edges when r_a = 5!
  have hswap_F0_edge (a b : Fin 5) (hab : a ≠ b) (hE : ({ws a, ws b} : B) ∈ E) (hr5 : rOf a = 5) :
      pOf a ≤ ((used c A (ws a) ∩ used c A (ws b)) \ used c A x).card := by
    by_cases hp0 : pOf a = 0
    · rw [hp0]; exact Nat.zero_le _
    · have hra5 : rdeg M A (ws a) = 5 := by dsimp only [rOf] at hr5; rw [if_pos (by omega)] at hr5; exact hr5
      refine card_le_card_of_injOn Prod.snd ?_ ?_
      · intro p hp
        obtain ⟨hpAF, hwp, ⟨y, hy⟩⟩ := mem_filter.mp hp
        obtain ⟨hpA, hpcol⟩ := mem_filter.mp hpAF
        have hyP := (mem_inter.mp hy).1; have hyY := (mem_inter.mp hy).2
        have hwy : ws a ≠ y := fun h => (mem_sdiff.mp (hws_W a)).2 (mem_insert_of_mem (h ▸ hyY))
        have hpeq : p.1 = {y, ws a} := by
          obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 p hpA).1) hyP
          have : ws a = z := (show ws a = y ∨ ws a = z by simpa [hz] using hwp).resolve_left hwy
          rw [hz, this]
        have hp1 : (({y, ws a} : B), p.2) ∈ A := (Prod.ext hpeq rfl : p = ({y, ws a}, p.2)) ▸ hpA
        have hbx : ws b ≠ x := fun h => (mem_sdiff.mp (hws_W b)).2 (by rw [← h]; exact mem_insert_self _ _)
        have hfb : p.2 ∈ used c A (ws b) := a0_swap_color_in_adj hA hmin hrx hra5 (mem_nb.mp hyY) hp1 hpcol hE hbx
        have hfa : p.2 ∈ used c A (ws a) := mem_union_right _ (mem_pc.mpr ⟨p, hpA, hwp, rfl⟩)
        exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hfa, hfb⟩, hpcol⟩
      · intro p hp q hq heq; by_contra hne
        exact disjoint_left.mp ((hA.2 p (mem_filter.mp (mem_filter.mp hp).1).1 q (mem_filter.mp (mem_filter.mp hq).1).1 hne).2 heq)
          (mem_filter.mp hp).2.1 (mem_filter.mp hq).2.1
  have hminF0_le (k : Fin 5) : minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 k.1 ≤ (used c A (ws k) \ used c A x).card := by
    have hp_le : pOf k ≤ (used c A (ws k) \ used c A x).card := by have := (hused_F0_split k).1; omega
    have hnb_le (a : Fin 5) (hka : a ≠ k) :
        (if bit ew (pairIdx a.1 k.1) && rOf a == 5 then pOf a else 0) ≤ (used c A (ws k) \ used c A x).card := by
      split_ifs with h
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        rw [hew_pair a k hka, decide_eq_true_eq] at h
        have hs := hswap_F0_edge a k hka h.1 h.2
        exact hs.trans (card_le_card (sdiff_subset_sdiff inter_subset_right (Subset.refl _)))
      · exact Nat.zero_le _
    have hrec_le (j : Fin 3) : (if !bit bmask j.1 then 4 else pOf ⟨j.1, by omega⟩) ≤ (used c A (ws ⟨j.1, by omega⟩) \ used c A x).card := by
      split_ifs with h
      · simp only [Bool.not_eq_true'] at h; rw [hbm_bit j, decide_eq_false_iff_not] at h
        have hsub : F0 ⊆ used c A (ws ⟨j.1, by omega⟩) \ used c A x := fun col hcol => by
          refine mem_sdiff.mpr ⟨?_, (mem_sdiff.mp hcol).2⟩
          by_contra hnot; exact h ⟨col, (mem_sdiff.mp hcol).2, hnot⟩
        rw [← hF0_card]; exact card_le_card hsub
      · exact (hused_F0_split ⟨j.1, by omega⟩).1 |> fun h' => by omega
    have hstep (acc v bound : Nat) (h1 : acc ≤ bound) (h2 : v ≤ bound) (c : Bool) :
        (if c then max acc v else acc) ≤ bound := by split_ifs; exact max_le h1 h2; exact h1
    have hstep' (a : Fin 5) (hka : a ≠ k) (acc : Nat) (h1 : acc ≤ (used c A (ws k) \ used c A x).card) :
        (if bit ew (pairIdx a.1 k.1) && rOf a == 5 then max acc (pOf a) else acc) ≤ (used c A (ws k) \ used c A x).card := by
      have h2 := hnb_le a hka
      by_cases hc : (bit ew (pairIdx a.1 k.1) && rOf a == 5) = true
      · rw [if_pos hc]; rw [if_pos hc] at h2; exact max_le h1 h2
      · rw [if_neg hc]; exact h1
    fin_cases k <;> dsimp only [minF0W]
    · exact hstep' 4 (by decide) _ (hstep' 3 (by decide) _ (hstep' 2 (by decide) _ (hstep' 1 (by decide) _ (hrec_le 0))))
    · exact hstep' 4 (by decide) _ (hstep' 3 (by decide) _ (hstep' 2 (by decide) _ (hstep' 0 (by decide) _ (hrec_le 1))))
    · exact hstep' 4 (by decide) _ (hstep' 3 (by decide) _ (hstep' 1 (by decide) _ (hstep' 0 (by decide) _ (hrec_le 2))))
    · have h9 : bit ew 9 = false := hew_9
      rw [h9]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact hstep' 2 (by decide) _ (hstep' 1 (by decide) _ (hstep' 0 (by decide) _ hp_le))
    · have h9 : bit ew 9 = false := hew_9
      rw [h9]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact hstep' 2 (by decide) _ (hstep' 1 (by decide) _ (hstep' 0 (by decide) _ hp_le))
  -- Forced ac in U0 for each ws k: ba_k + pOf k + pop3 fu_k <= ac A (ws k)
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
        have hT1 : T ∈ cblk c (is j) := mem_filter.mpr ⟨mem_attach _ _, hTc⟩
        have hB1 : Bs j ∈ cblk c (is j) := mem_filter.mpr ⟨mem_attach _ _, hBs_c j⟩
        obtain ⟨Z, hZ⟩ := card_eq_one.mp hcsz1
        have hTeq : T = Bs j := (mem_singleton.mp (hZ ▸ hT1)).trans (mem_singleton.mp (hZ ▸ hB1)).symm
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
      rw [h1, husedx, card_eq_sum_ones, sum_filter,
          sum_insert (by simp [his_inj.ne]), sum_pair (his_inj.ne (by decide))]
      unfold pop3
      have hterm (j : Fin 3) : (if k.1 = j.1 then 1 else 0) + b2n (bit (fuOf k) j.1) ≤ (if is j ∈ pc A (ws k) then 1 else 0) := by
        by_cases hkj : k.1 = j.1
        · have hkeq : k = ⟨j.1, by omega⟩ := Fin.ext hkj
          have hmem : is j ∈ pc A (ws k) := hkeq ▸ mem_pc.mpr ⟨_, hA_xw j, by simp, rfl⟩
          have hbf : bit (fuOf k) j.1 = false := by
            by_contra ht; exact (hfu_pc k j (Bool.eq_true_of_not_eq_false ht)).2.1 hkj
          simp [hkj, hmem, hbf, b2n]
        · simp only [hkj, ↓reduceIte, zero_add]
          cases hb : bit (fuOf k) j.1
          · simp [b2n]
          · have hmem := (hfu_pc k j hb).1; simp [b2n, hmem]
      have t0 := hterm 0; have t1 := hterm 1; have t2 := hterm 2
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at t0 t1 t2
      have hba_eq : baW k.1 = (if k.1 = 0 then 1 else 0) + (if k.1 = 1 then 1 else 0) + (if k.1 = 2 then 1 else 0) := by
        fin_cases k <;> decide
      omega
    have hp := hpz_F0_colors k; omega
  -- Per-vertex structural bounds (all bundled cleanly per k : Fin 5)
  have hw_all (k : Fin 5) :
      let td := tdW m0 m1 m2 k.1
      let tdL := tdLW k.1
      let qd := qdW m0 m1 m2 k.1
      let bu := buW m0 m1 m2 k.1
      let ba := baW k.1
      let r := rOf k
      let p := pOf k
      let u := uOf k
      let mf := minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 k.1
      let ma := maxAcW td tdL qd r
      let na := max (ba + p + pop3 (fuOf k)) (2 * (pop3 u + mf) + r + 2 * tdL + qd - 11)
      let uh := min 7 (min (4 + pop3 u) ((11 - r - 2 * tdL - qd + ma) / 2))
      p ≤ maxPzE0 td tdL qd (degW ew k.1) ba ∧
      ((if 0 < p then 5 else degW ew k.1) ≤ r ∧ r ≤ (if 0 < p then 6 else degW ew k.1)) ∧
      validW td tdL qd bu (degW ew k.1) ba p r = true ∧
      na ≤ ac A (ws k) ∧ ac A (ws k) ≤ ma ∧
      pop3 u + mf ≤ (used c A (ws k)).card ∧ (used c A (ws k)).card ≤ uh ∧
      uh ≤ uhOf0 td tdL qd r ∧
      r + 2 * tdL + qd + pop3 u + td + p + 2 * (tc c (ws k) \ used c A x).card ≤ 11 ∧
      (tc c (ws k) \ used c A x).card ≤ min (4 - p) ((11 - r - 2 * tdL - qd - pop3 u - td - p) / 2) := by
    intro td tdL qd bu ba r p u mf ma na uh
    have hdbx := a0_d_bound_ex hM hTxL hTxL_notM (ws k)
    have hwx_ne (j : Fin 5) : ws j ≠ x := fun h => (mem_sdiff.mp (hws_W j)).2 (h.symm ▸ mem_insert_self _ _)
    have htxl_eq : (if ws k ∈ TxL then 1 else 0) = tdL := by
      rw [hTxL_ws]; fin_cases k <;> simp [tdL, tdLW, hws_inj.ne, hwx_ne]
    rw [htxl_eq] at hdbx
    have hsp := residual_split hA (ws k)
    have huc := used_card hc hA (ws k)
    have hpd9 := pd_le_nine hM (ws k)
    have hqd := hqd_le k
    have htd := htd_le k
    have hrle := hr_le_rdeg k
    have hdeg_le : degW ew k.1 ≤ r := by
      dsimp only [r, rOf]
      split_ifs
      · have := hnb_split k; omega
      · exact le_rfl
    have hnwp := hnbY_add_pz k
    have hnwl := hnw_le k
    have hU := hU_inter k
    have hF0s := hused_F0_split k
    have hmf := hminF0_le k
    have hba_ac := hac_lower k
    have husp := card_sdiff_add_card_inter (used c A (ws k)) (used c A x)
    have hu7 : (used c A (ws k)).card ≤ 7 := (card_le_card (subset_univ _)).trans (by simp)
    have hpop_bu : pop3 bu ≤ pop3 u := sub3_pop3_le (buW_le m0 m1 m2 k.1) (hu_le k) (hsub_bu k)
    have hr_rng : (if 0 < p then 5 else degW ew k.1) ≤ r ∧ r ≤ (if 0 < p then 6 else degW ew k.1) := by
      dsimp only [r, rOf]; split_ifs with hp
      · exact hpz_rdeg k hp
      · exact ⟨le_rfl, le_rfl⟩
    rw [hU] at husp
    exact a0_hw_all_arith (by omega) huc (by omega) hqd htd hrle hdeg_le (hnb_split k) hnwp hnwl hF0s hmf hba_ac husp hu7 hpop_bu (hpz_rdeg k) hr_rng
  -- Edge overlap lemma for any edge {ws a, ws b} in E
  have hedge_W (a b : Fin 5) (hab : a ≠ b) (hbit : bit ew (pairIdx a.1 b.1) = true) :
      or3 (uOf a) (uOf b) = 7 ∧
      7 + pop3 (and3 (uOf a) (uOf b)) + ovOf (pOf a) (rOf a) (pOf b) (rOf b) ≤ (used c A (ws a)).card + (used c A (ws b)).card := by
    rw [hew_pair a b hab, decide_eq_true_eq] at hbit
    have hun := no_add hA hmin hbit
    have hor : or3 (uOf a) (uOf b) = 7 := by
      refine or3_eq_seven ?_ ?_ ?_
      · rw [hu_b0 a, hu_b0 b, decide_eq_true_eq, decide_eq_true_eq]; exact mem_union.mp (hun ▸ mem_univ (is 0))
      · rw [hu_b1 a, hu_b1 b, decide_eq_true_eq, decide_eq_true_eq]; exact mem_union.mp (hun ▸ mem_univ (is 1))
      · rw [hu_b2 a, hu_b2 b, decide_eq_true_eq, decide_eq_true_eq]; exact mem_union.mp (hun ▸ mem_univ (is 2))
    have hcu := card_union_add_card_inter (used c A (ws a)) (used c A (ws b))
    rw [hun, card_univ, Fintype.card_fin] at hcu
    have hsp := card_sdiff_add_card_inter (used c A (ws a) ∩ used c A (ws b)) (used c A x)
    have hU : ((used c A (ws a) ∩ used c A (ws b)) ∩ used c A x).card = pop3 (and3 (uOf a) (uOf b)) := by
      have h1 : (used c A (ws a) ∩ used c A (ws b)) ∩ used c A x =
          (used c A x).filter (fun col => col ∈ used c A (ws a) ∧ col ∈ used c A (ws b)) := by
        ext col; simp only [mem_inter, mem_filter]
        exact ⟨fun ⟨⟨ha, hb⟩, hu⟩ => ⟨hu, ha, hb⟩, fun ⟨hu, ha, hb⟩ => ⟨⟨ha, hb⟩, hu⟩⟩
      rw [h1, husedx, card_eq_sum_ones, sum_filter,
          sum_insert (by simp [his_inj.ne]), sum_pair (his_inj.ne (by decide)),
          pop3_and3,
          a0_ite_and2_eq_b2n _ _ (hu_b0 a) (hu_b0 b),
          a0_ite_and2_eq_b2n _ _ (hu_b1 a) (hu_b1 b),
          a0_ite_and2_eq_b2n _ _ (hu_b2 a) (hu_b2 b)]; omega
    have hov : ovOf (pOf a) (rOf a) (pOf b) (rOf b) ≤ ((used c A (ws a) ∩ used c A (ws b)) \ used c A x).card := by
      unfold ovOf
      refine max_le ?_ ?_
      · split_ifs with h
        · exact hswap_F0_edge a b hab hbit (beq_iff_eq.mp h)
        · exact Nat.zero_le _
      · split_ifs with h
        · have hs := hswap_F0_edge b a hab.symm (Finset.pair_comm (ws a) (ws b) ▸ hbit) (beq_iff_eq.mp h)
          rw [inter_comm] at hs; exact hs
        · exact Nat.zero_le _
    exact ⟨hor, by omega⟩
  -- Now extract t0, t1, t2 = ((Bs j).1 ∩ Y).card and prove all global bounds!
  let tOf (j : Fin 3) : Nat := ((Bs j).1 ∩ Y).card
  let t0 := tOf 0; let t1 := tOf 1; let t2 := tOf 2
  have ht_rng (j : Fin 3) : 3 - pop5 (mOf j) ≤ tOf j ∧ tOf j ≤ 4 - pop5 (mOf j) := by
    have h3 : 3 ≤ (Bs j).1.card := (mem_filter.mp (Bs j).2).2
    have h4 : (Bs j).1.card ≤ 4 := QuadFrame.maxSize hL _ (QuadCore.subset hM (mem_filter.mp (Bs j).2).1)
    have hxB : x ∉ (Bs j).1 := fun h => disjoint_left.mp ((hA.1 _ (hA_xw j)).2 (Bs j) (hBs_c j)) h (by simp)
    have hdisj : Disjoint ((Bs j).1 ∩ W) ((Bs j).1 ∩ Y) := disjoint_left.mpr fun u h1 h2 =>
      (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_insert_of_mem (mem_inter.mp h2).2)
    have hun : ((Bs j).1 ∩ W) ∪ ((Bs j).1 ∩ Y) = (Bs j).1 := by
      ext u; simp only [mem_union, mem_inter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hu; by_cases huY : u ∈ Y
        · exact Or.inr ⟨hu, huY⟩
        · exact Or.inl ⟨hu, mem_sdiff.mpr ⟨mem_univ u, by simp [show u ≠ x from fun h => hxB (h ▸ hu), huY]⟩⟩
    have hc' := card_union_of_disjoint hdisj; rw [hun, ← hm_pop j] at hc'; dsimp only [tOf]; omega
  -- Sum over W helper
  have hsum_W (f : V → Nat) : ∑ w ∈ W, f w = f (ws 0) + f (ws 1) + f (ws 2) + f (ws 3) + f (ws 4) := by
    rw [hWeq,
        sum_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hws_inj.ne (by decide), hws_inj.ne (by decide), hws_inj.ne (by decide), hws_inj.ne (by decide)⟩),
        sum_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hws_inj.ne (by decide), hws_inj.ne (by decide), hws_inj.ne (by decide)⟩),
        sum_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hws_inj.ne (by decide), hws_inj.ne (by decide)⟩),
        sum_pair (hws_inj.ne (by decide))]
    omega
  -- Total P = p0+p1+p2+p3+p4 <= 16 and AF.filter (meets Y) = sum pzS!
  let AFY := AF.filter fun p => (p.1 ∩ Y).Nonempty
  have hAFY_end (p : Entry) (hp : p ∈ AFY) : ∃ y ∈ Y, ∃ w ∈ W, p.1 = {y, w} := by
    obtain ⟨hpAF, ⟨y, hy⟩⟩ := mem_filter.mp hp
    obtain ⟨hpA, hpcol⟩ := mem_filter.mp hpAF
    have hyP := (mem_inter.mp hy).1; have hyY := (mem_inter.mp hy).2
    obtain ⟨v, hvy, hpeq⟩ := ends (pair2 (hA.1 p hpA).1) hyP
    have hvx : v ≠ x := fun h => hpcol (h ▸ mem_union_right _ (mem_pc.mpr ⟨p, hpA, by rw [hpeq]; exact mem_insert_of_mem (mem_singleton_self v), rfl⟩))
    have hvY : v ∉ Y := fun hvY => by
      have hpAY : p ∈ a0_AY M c A x := mem_filter.mpr ⟨hpA, hpcol, fun u hu => by
        rw [hpeq] at hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption⟩
      rw [hAY_empty] at hpAY; exact notMem_empty p hpAY
    exact ⟨y, hyY, v, mem_sdiff.mpr ⟨mem_univ v, by simp only [mem_insert, not_or]; exact ⟨hvx, hvY⟩⟩, hpeq⟩
  have hAFY_card : AFY.card = p0 + p1 + p2 + p3 + p4 := by
    have h1 : ∑ p ∈ AFY, (p.1 ∩ W).card = AFY.card := by
      calc ∑ p ∈ AFY, (p.1 ∩ W).card = ∑ _p ∈ AFY, 1 := sum_congr rfl fun p hp => by
            obtain ⟨y, hyY, w, hwW, hpeq⟩ := hAFY_end p hp
            have hyW : y ∉ W := fun h => (mem_sdiff.mp h).2 (mem_insert_of_mem hyY)
            have : p.1 ∩ W = {w} := by
              rw [hpeq]; ext u; simp only [mem_inter, mem_insert, mem_singleton]
              exact ⟨fun ⟨h, hW⟩ => h.elim (fun h1 => (hyW (h1 ▸ hW)).elim) id, fun h => ⟨Or.inr h, h ▸ hwW⟩⟩
            rw [this, card_singleton]
        _ = AFY.card := by rw [sum_const, smul_eq_mul, mul_one]
    rw [← h1, sum_inter_incidence AFY Prod.fst W, hsum_W]
    have hf (k : Fin 5) : (AFY.filter fun p => ws k ∈ p.1).card = pOf k := by
      dsimp only [pOf]; apply congrArg Finset.card; ext p; simp only [AFY, pzS, mem_filter]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h3, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    rw [hf 0, hf 1, hf 2, hf 3, hf 4]
  have hAF_sumY : ∑ p ∈ AF, (p.1 ∩ Y).card = p0 + p1 + p2 + p3 + p4 := by
    rw [← sum_filter_add_sum_filter_not AF (fun p => (p.1 ∩ Y).Nonempty)]
    have h0 : ∑ p ∈ AF.filter (fun p => ¬ (p.1 ∩ Y).Nonempty), (p.1 ∩ Y).card = 0 :=
      sum_eq_zero fun p hp => by rw [not_nonempty_iff_eq_empty.mp (mem_filter.mp hp).2, card_empty]
    rw [h0, add_zero, ← hAFY_card]
    calc ∑ p ∈ AFY, (p.1 ∩ Y).card = ∑ _p ∈ AFY, 1 := sum_congr rfl fun p hp => by
          obtain ⟨y, hyY, w, hwW, hpeq⟩ := hAFY_end p hp
          have hwY : w ∉ Y := fun h => (mem_sdiff.mp hwW).2 (mem_insert_of_mem h)
          have : p.1 ∩ Y = {y} := by
            rw [hpeq]; ext u; simp only [mem_inter, mem_insert, mem_singleton]
            exact ⟨fun ⟨h, hY⟩ => h.elim id (fun h1 => (hwY (h1 ▸ hY)).elim), fun h => ⟨Or.inl h, h ▸ hyY⟩⟩
          rw [this, card_singleton]
      _ = AFY.card := by simp
  -- Partition A-edges of color in U0 touching Y into AU0_WY and AU0_YY
  let AU0 := A.filter fun p => p.2 ∈ used c A x
  let AU0_WY := AU0.filter fun p => (p.1 ∩ W).Nonempty ∧ (p.1 ∩ Y).Nonempty
  let AU0_YY := AU0.filter fun p => p.1 ⊆ Y
  have hAU0_part (p : Entry) (hp : p ∈ AU0) (hY : (p.1 ∩ Y).Nonempty) : p ∈ AU0_WY ∨ p ∈ AU0_YY := by
    obtain ⟨hpA, hpcol⟩ := mem_filter.mp hp
    obtain ⟨y, hy⟩ := hY
    have hyP := (mem_inter.mp hy).1; have hyY := (mem_inter.mp hy).2
    obtain ⟨v, hvy, hpeq⟩ := ends (pair2 (hA.1 p hpA).1) hyP
    have hvx : v ≠ x := fun h => by
      subst v; rw [husedx] at hpcol
      rcases (show p.2 = is 0 ∨ p.2 = is 1 ∨ p.2 = is 2 by simpa using hpcol) with hc0 | hc1 | hc2
      · have hne : p ≠ (({x, ws 0} : B), is 0) := fun heq => by
          have : y ∈ ({x, ws 0} : B) := by rw [heq] at hyP; exact hyP
          rcases (show y = x ∨ y = ws 0 by simpa using this) with rfl | rfl
          · exact hxY hyY
          · exact (mem_sdiff.mp (hws_W 0)).2 (mem_insert_of_mem hyY)
        exact disjoint_left.mp ((hA.2 p hpA _ (hA_xw 0) hne).2 hc0) (by simp [hpeq] : x ∈ p.1) (by simp)
      · have hne : p ≠ (({x, ws 1} : B), is 1) := fun heq => by
          have : y ∈ ({x, ws 1} : B) := by rw [heq] at hyP; exact hyP
          rcases (show y = x ∨ y = ws 1 by simpa using this) with rfl | rfl
          · exact hxY hyY
          · exact (mem_sdiff.mp (hws_W 1)).2 (mem_insert_of_mem hyY)
        exact disjoint_left.mp ((hA.2 p hpA _ (hA_xw 1) hne).2 hc1) (by simp [hpeq] : x ∈ p.1) (by simp)
      · have hne : p ≠ (({x, ws 2} : B), is 2) := fun heq => by
          have : y ∈ ({x, ws 2} : B) := by rw [heq] at hyP; exact hyP
          rcases (show y = x ∨ y = ws 2 by simpa using this) with rfl | rfl
          · exact hxY hyY
          · exact (mem_sdiff.mp (hws_W 2)).2 (mem_insert_of_mem hyY)
        exact disjoint_left.mp ((hA.2 p hpA _ (hA_xw 2) hne).2 hc2) (by simp [hpeq] : x ∈ p.1) (by simp)
    by_cases hvY : v ∈ Y
    · exact Or.inr (mem_filter.mpr ⟨hp, fun u hu => by rw [hpeq] at hu; rcases (show u = y ∨ u = v by simpa using hu) with rfl | rfl <;> assumption⟩)
    · exact Or.inl (mem_filter.mpr ⟨hp, ⟨v, mem_inter.mpr ⟨by simp [hpeq], mem_sdiff.mpr ⟨mem_univ v, by simp [hvx, hvY]⟩⟩⟩, ⟨y, hy⟩⟩)
  -- Per-color pcU0_j = (AU0_WY_j).card + 2 * (AU0_YY_j).card
  let pcWY (j : Fin 3) : Nat := (AU0_WY.filter fun p => p.2 = is j).card
  let pcYY (j : Fin 3) : Nat := (AU0_YY.filter fun p => p.2 = is j).card
  have hpcU0_eq (j : Fin 3) : (Y.filter fun y => is j ∈ pc A y).card = pcWY j + 2 * pcYY j := by
    have hdisj : Disjoint (AU0_WY.filter fun p => p.2 = is j) (AU0_YY.filter fun p => p.2 = is j) :=
      disjoint_left.mpr fun p h1 h2 => by
        obtain ⟨w, hw⟩ := (mem_filter.mp (mem_filter.mp h1).1).2.1
        exact (mem_sdiff.mp (mem_inter.mp hw).2).2 (mem_insert_of_mem ((mem_filter.mp (mem_filter.mp h2).1).2 (mem_inter.mp hw).1))
    let S_j := (AU0_WY.filter fun p => p.2 = is j) ∪ (AU0_YY.filter fun p => p.2 = is j)
    have h1 : (Y.filter fun y => is j ∈ pc A y).card = ∑ p ∈ S_j, (p.1 ∩ Y).card := by
      rw [sum_inter_incidence S_j Prod.fst Y, card_eq_sum_ones, sum_filter]
      refine sum_congr rfl fun y hy => ?_
      by_cases hpc : is j ∈ pc A y
      · rw [if_pos hpc]
        obtain ⟨p, hpA, hyp, hpcj⟩ := mem_pc.mp hpc
        have hpU : p ∈ AU0 := mem_filter.mpr ⟨hpA, by rw [hpcj, husedx]; fin_cases j <;> simp⟩
        have hpS : p ∈ S_j := by
          rcases hAU0_part p hpU ⟨y, mem_inter.mpr ⟨hyp, hy⟩⟩ with h | h
          · exact mem_union_left _ (mem_filter.mpr ⟨h, hpcj⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨h, hpcj⟩)
        have hsing : S_j.filter (fun q => y ∈ q.1) = {p} := by
          ext q; simp only [mem_filter, mem_singleton]
          constructor
          · rintro ⟨hqS, hyq⟩
            have hqA : q ∈ A := by rcases mem_union.mp hqS with h | h <;> exact (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1
            have hqc : q.2 = is j := by rcases mem_union.mp hqS with h | h <;> exact (mem_filter.mp h).2
            by_contra hne
            exact disjoint_left.mp ((hA.2 q hqA p hpA hne).2 (hqc.trans hpcj.symm)) hyq hyp
          · rintro rfl; exact ⟨hpS, hyp⟩
        rw [hsing, card_singleton]
      · rw [if_neg hpc]
        have hemp : S_j.filter (fun q => y ∈ q.1) = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro q hq
          have hqS := (mem_filter.mp hq).1; have hyq := (mem_filter.mp hq).2
          have hqA : q ∈ A := by rcases mem_union.mp hqS with h | h <;> exact (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1
          have hqc : q.2 = is j := by rcases mem_union.mp hqS with h | h <;> exact (mem_filter.mp h).2
          exact hpc (mem_pc.mpr ⟨q, hqA, hyq, hqc⟩)
        rw [hemp, card_empty]
    rw [h1, sum_union hdisj]
    have s1 : ∑ p ∈ AU0_WY.filter (fun p => p.2 = is j), (p.1 ∩ Y).card = pcWY j := by
      calc ∑ p ∈ AU0_WY.filter (fun p => p.2 = is j), (p.1 ∩ Y).card
          = ∑ _p ∈ AU0_WY.filter (fun p => p.2 = is j), 1 := sum_congr rfl fun p hp => by
            obtain ⟨hpWY, _⟩ := mem_filter.mp hp
            obtain ⟨hpU, ⟨w, hw⟩, ⟨y, hy⟩⟩ := mem_filter.mp hpWY
            have hpA := (mem_filter.mp hpU).1
            have hwy : w ≠ y := fun h => (mem_sdiff.mp (mem_inter.mp hw).2).2 (mem_insert_of_mem (h ▸ (mem_inter.mp hy).2))
            have hpeq : p.1 = {y, w} := by
              obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 p hpA).1) (mem_inter.mp hy).1
              have : w = z := (show w = y ∨ w = z by simpa [hz] using (mem_inter.mp hw).1).resolve_left hwy
              rw [hz, this]
            have hwY : w ∉ Y := fun h => (mem_sdiff.mp (mem_inter.mp hw).2).2 (mem_insert_of_mem h)
            have : p.1 ∩ Y = {y} := by rw [hpeq]; ext u; simp [(mem_inter.mp hy).2, hwY]
            rw [this, card_singleton]
        _ = pcWY j := by rw [sum_const, smul_eq_mul, mul_one]
    have s2 : ∑ p ∈ AU0_YY.filter (fun p => p.2 = is j), (p.1 ∩ Y).card = 2 * pcYY j := by
      calc ∑ p ∈ AU0_YY.filter (fun p => p.2 = is j), (p.1 ∩ Y).card
          = ∑ _p ∈ AU0_YY.filter (fun p => p.2 = is j), 2 := sum_congr rfl fun p hp => by
            have hpYY := (mem_filter.mp hp).1
            rw [inter_eq_left.mpr (mem_filter.mp hpYY).2, pair2 (hA.1 p (mem_filter.mp (mem_filter.mp hpYY).1).1).1]
        _ = 2 * pcYY j := by rw [sum_const, smul_eq_mul, mul_comm]
    rw [s1, s2]
  have hAU0_WY_sum : AU0_WY.card = pcWY 0 + pcWY 1 + pcWY 2 := by
    have h1 := sum_group_colors AU0_WY (used c A x) Prod.snd (fun _ => 1)
    have hsub : ∀ p ∈ AU0_WY, p.2 ∈ used c A x := fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2
    rw [filter_true_of_mem hsub, husedx, sum_insert (by simp [his_inj.ne]), sum_pair (his_inj.ne (by decide))] at h1
    simp only [sum_const, smul_eq_mul, mul_one] at h1
    dsimp only [pcWY]; omega
  have hAU0_YY_sum : AU0_YY.card = pcYY 0 + pcYY 1 + pcYY 2 := by
    have h1 := sum_group_colors AU0_YY (used c A x) Prod.snd (fun _ => 1)
    have hsub : ∀ p ∈ AU0_YY, p.2 ∈ used c A x := fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2
    rw [filter_true_of_mem hsub, husedx, sum_insert (by simp [his_inj.ne]), sum_pair (his_inj.ne (by decide))] at h1
    simp only [sum_const, smul_eq_mul, mul_one] at h1
    dsimp only [pcYY]; omega
  -- Forced AY bounds: needYv, forcedAYc, sumForcedAY!
  have hforced_WY := a0_e0_forced_WY hL hM hA hws_inj his_inj hws_W hWeq husedx hw34_notP hA_xw hBs_c
    hm_bits hew_props.1 hew_pair hforb_le hu_bit hcsz_bit hbu_bit hforbE_def hbadE_def hfu_pc hAU0_WY_sum
  let cyOf (k : Fin 5) : Nat := min (maxAcW (tdW m0 m1 m2 k.1) (tdLW k.1) (qdW m0 m1 m2 k.1) (rOf k) - baW k.1 - pOf k) (6 - ((rOf k - degW ew k.1) + pOf k))
  have haCap_bounds :
      (∀ k : Fin 5, (AU0_WY.filter fun p => ws k ∈ p.1).card ≤ cyOf k) ∧
      (∀ j : Fin 3, pcWY j ≤ aCapE0 (buW m0 m1 m2 0) (buW m0 m1 m2 1) (buW m0 m1 m2 2) (buW m0 m1 m2 3) (buW m0 m1 m2 4) u0 u1 u2 u3 u4 (cyOf 0) (cyOf 1) (cyOf 2) (cyOf 3) (cyOf 4) j.1) ∧
      AU0_WY.card ≤ sAE0 (buW m0 m1 m2 0) (buW m0 m1 m2 1) (buW m0 m1 m2 2) (buW m0 m1 m2 3) (buW m0 m1 m2 4) u0 u1 u2 u3 u4 (cyOf 0) (cyOf 1) (cyOf 2) (cyOf 3) (cyOf 4) := by
    have hcy_k (k : Fin 5) : (AU0_WY.filter fun p => ws k ∈ p.1).card ≤ cyOf k := by
      have hw := hw_all k
      -- (1) <= maxAc - ba - p
      have h1 : (AU0_WY.filter fun p => ws k ∈ p.1).card + baW k.1 + pOf k ≤ ac A (ws k) := by
        have hdisj1 : Disjoint (AU0_WY.filter fun p => ws k ∈ p.1) (pzS (ws k)) :=
          disjoint_left.mpr fun p h1 h2 => (mem_filter.mp (mem_filter.mp h2).1).2 (mem_filter.mp (mem_filter.mp (mem_filter.mp h1).1).1).2
        have hsub1 : (AU0_WY.filter fun p => ws k ∈ p.1) ∪ pzS (ws k) ⊆ ai A (ws k) :=
          union_subset (fun p hp => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1, (mem_filter.mp hp).2⟩)
                       (fun p hp => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2.1⟩)
        by_cases hk3 : k.1 < 3
        · have hba1 : baW k.1 = 1 := by unfold baW; exact if_pos hk3
          let j : Fin 3 := ⟨k.1, hk3⟩
          have hnot_in : (({x, ws k} : B), is j) ∉ (AU0_WY.filter fun p => ws k ∈ p.1) ∪ pzS (ws k) := by
            intro h; rcases mem_union.mp h with h1 | h2
            · obtain ⟨_, _, ⟨y, hy⟩⟩ := mem_filter.mp (mem_filter.mp h1).1
              have hyP := (mem_inter.mp hy).1; have hyY := (mem_inter.mp hy).2
              rcases (show y = x ∨ y = ws k by simpa using hyP) with rfl | rfl
              · exact hxY hyY
              · exact (mem_sdiff.mp (hws_W k)).2 (mem_insert_of_mem hyY)
            · have hj012 : j = 0 ∨ j = 1 ∨ j = 2 := by
                have : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 := by omega
                rcases this with h0 | h1 | h2
                · exact Or.inl (Fin.ext h0)
                · exact Or.inr (Or.inl (Fin.ext h1))
                · exact Or.inr (Or.inr (Fin.ext h2))
              have : is j ∈ used c A x := by rw [husedx]; rcases hj012 with h | h | h <;> rw [h] <;> simp
              exact (mem_filter.mp (mem_filter.mp h2).1).2 this
          have hsub2 : insert (({x, ws k} : B), is j) ((AU0_WY.filter fun p => ws k ∈ p.1) ∪ pzS (ws k)) ⊆ ai A (ws k) :=
            insert_subset (mem_filter.mpr ⟨hA_xw j, by simp⟩) hsub1
          have hc' := card_le_card hsub2
          have hpz : (pzS (ws k)).card = pOf k := rfl
          rw [card_insert_of_notMem hnot_in, card_union_of_disjoint hdisj1, hpz] at hc'; unfold ac; omega
        · have hba0 : baW k.1 = 0 := by unfold baW; exact if_neg hk3
          have hc' := card_le_card hsub1
          have hpz : (pzS (ws k)).card = pOf k := rfl
          rw [card_union_of_disjoint hdisj1, hpz] at hc'; unfold ac; omega
      -- (2) <= 6 - (nw + p) (all neighbors of ws k in Y via E, pzS, AU0_WY are disjoint subsets of Y!)
      have h2 : (AU0_WY.filter fun p => ws k ∈ p.1).card + (nb E (ws k) ∩ Y).card + pOf k ≤ 6 := by
        let S_F := (pzS (ws k)).biUnion fun p => p.1 ∩ Y
        let S_U := (AU0_WY.filter fun p => ws k ∈ p.1).biUnion fun p => p.1 ∩ Y
        have hcard_F : S_F.card = pOf k := by
          rw [card_biUnion]
          · calc ∑ p ∈ pzS (ws k), (p.1 ∩ Y).card = ∑ _p ∈ pzS (ws k), 1 := sum_congr rfl fun p hp => by
                  obtain ⟨hpAF, hwp, ⟨y, hy⟩⟩ := mem_filter.mp hp; have hpA := (mem_filter.mp hpAF).1
                  have hwy : ws k ≠ y := fun h => (mem_sdiff.mp (hws_W k)).2 (mem_insert_of_mem (h ▸ (mem_inter.mp hy).2))
                  have hpeq : p.1 = {y, ws k} := by
                    obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 p hpA).1) (mem_inter.mp hy).1
                    have : ws k = z := (show ws k = y ∨ ws k = z by simpa [hz] using hwp).resolve_left hwy
                    rw [hz, this]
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
        have hsub : (nb E (ws k) ∩ Y) ∪ (S_F ∪ S_U) ⊆ Y :=
          union_subset inter_subset_right (union_subset (biUnion_subset.mpr fun _ _ => inter_subset_right) (biUnion_subset.mpr fun _ _ => inter_subset_right))
        have hc' := card_le_card hsub
        rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hd1, hd2⟩), card_union_of_disjoint hd3, hcard_F, hcard_U, hYcard] at hc'; omega
      have hnw := hnw_le k; dsimp only [cyOf]; omega
    have hac_j (j : Fin 3) : pcWY j ≤ aCapE0 (buW m0 m1 m2 0) (buW m0 m1 m2 1) (buW m0 m1 m2 2) (buW m0 m1 m2 3) (buW m0 m1 m2 4) u0 u1 u2 u3 u4 (cyOf 0) (cyOf 1) (cyOf 2) (cyOf 3) (cyOf 4) j.1 := by
      let S5 : Finset (Fin 5) := univ.filter fun k => 0 < cyOf k ∧ bit (buW m0 m1 m2 k.1) j.1 = false ∧ bit (uOf k) j.1 = true
      have hSc : S5.card = aCapE0 (buW m0 m1 m2 0) (buW m0 m1 m2 1) (buW m0 m1 m2 2) (buW m0 m1 m2 3) (buW m0 m1 m2 4) u0 u1 u2 u3 u4 (cyOf 0) (cyOf 1) (cyOf 2) (cyOf 3) (cyOf 4) j.1 := by
        unfold aCapE0; rw [card_eq_sum_ones, sum_filter, Fin.sum_univ_five]
        have hitem (k : Fin 5) :
            (if 0 < cyOf k ∧ bit (buW m0 m1 m2 k.1) j.1 = false ∧ bit (uOf k) j.1 = true then 1 else 0) =
            b2n (0 < cyOf k && !bit (buW m0 m1 m2 k.1) j.1 && bit (uOf k) j.1) := by
          unfold b2n; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, and_assoc]
        rw [hitem 0, hitem 1, hitem 2, hitem 3, hitem 4]; rfl
      rw [← hSc]
      have hex_w (p : Entry) (hp : p ∈ AU0_WY.filter fun p => p.2 = is j) :
          ∃ k ∈ S5, ws k ∈ p.1 := by
        obtain ⟨hpWY, hpcj⟩ := mem_filter.mp hp
        obtain ⟨hpU, ⟨w, hw⟩, ⟨y, hy⟩⟩ := mem_filter.mp hpWY
        have hpA := (mem_filter.mp hpU).1; have hwP := (mem_inter.mp hw).1; have hwW := (mem_inter.mp hw).2
        rw [hWeq] at hwW
        have hexk : ∃ k : Fin 5, w = ws k := by
          rcases (show w = ws 0 ∨ w = ws 1 ∨ w = ws 2 ∨ w = ws 3 ∨ w = ws 4 by simpa using hwW) with h | h | h | h | h
          · exact ⟨0, h⟩
          · exact ⟨1, h⟩
          · exact ⟨2, h⟩
          · exact ⟨3, h⟩
          · exact ⟨4, h⟩
        obtain ⟨k, rfl⟩ := hexk
        have hcy_pos : 0 < cyOf k := (card_pos.mpr ⟨p, mem_filter.mpr ⟨hpWY, hwP⟩⟩).trans_le (hcy_k k)
        have hu_mem : bit (uOf k) j.1 = true := by
          rw [hu_bit k j, decide_eq_true_eq]; exact mem_union_right _ (mem_pc.mpr ⟨p, hpA, hwP, hpcj⟩)
        have hnot_bu : bit (buW m0 m1 m2 k.1) j.1 = false := by
          rw [hbu_bit k j, decide_eq_false_iff_not, not_or]
          constructor
          · intro hkj; have hkeq : k = ⟨j.1, by omega⟩ := Fin.ext hkj
            have hne : p ≠ (({x, ws ⟨j.1, by omega⟩} : B), is j) := fun heq => by
              have hp1 : p.1 = ({x, ws ⟨j.1, by omega⟩} : B) := congrArg Prod.fst heq
              have : y ∈ ({x, ws ⟨j.1, by omega⟩} : B) := hp1 ▸ (mem_inter.mp hy).1
              rcases (show y = x ∨ y = ws ⟨j.1, by omega⟩ by simpa using this) with rfl | rfl
              · exact hxY (mem_inter.mp hy).2
              · exact (mem_sdiff.mp (hws_W ⟨j.1, by omega⟩)).2 (mem_insert_of_mem (mem_inter.mp hy).2)
            exact disjoint_left.mp ((hA.2 p hpA _ (hA_xw j) hne).2 hpcj) hwP (by rw [← hkeq]; simp)
          · intro hB; exact disjoint_left.mp ((hA.1 p hpA).2 (Bs j) ((hBs_c j).trans hpcj.symm)) hB hwP
        exact ⟨k, mem_filter.mpr ⟨mem_univ k, hcy_pos, hnot_bu, hu_mem⟩, hwP⟩
      choose fk hfk using hex_w
      refine card_le_card_of_injOn (fun p => if h : p ∈ AU0_WY.filter (fun p => p.2 = is j) then fk p h else 0) ?_ ?_
      · intro p hp; simp only [mem_coe.mp hp, dite_true]; exact (hfk p (mem_coe.mp hp)).1
      · intro p hp q hq heq
        have hp' := mem_coe.mp hp; have hq' := mem_coe.mp hq
        simp only [hp', hq', dite_true] at heq
        by_contra hne
        have hpA := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp').1).1).1
        have hqA := (mem_filter.mp (mem_filter.mp (mem_filter.mp hq').1).1).1
        have hdisj := (hA.2 p hpA q hqA hne).2 ((mem_filter.mp hp').2.trans (mem_filter.mp hq').2.symm)
        exact disjoint_left.mp hdisj (hfk p hp').2 (heq ▸ (hfk q hq').2)
    have hAU_le_sumcy : AU0_WY.card ≤ cyOf 0 + cyOf 1 + cyOf 2 + cyOf 3 + cyOf 4 := by
      have h1 : AU0_WY.card = ∑ w ∈ W, (AU0_WY.filter fun p => w ∈ p.1).card := by
        rw [← sum_inter_incidence AU0_WY Prod.fst W]
        calc AU0_WY.card = ∑ _p ∈ AU0_WY, 1 := by simp
          _ = ∑ p ∈ AU0_WY, (p.1 ∩ W).card := sum_congr rfl fun p hp => by
                obtain ⟨hpU, ⟨w, hw⟩, ⟨y, hy⟩⟩ := mem_filter.mp hp; have hpA := (mem_filter.mp hpU).1
                have hwy : w ≠ y := fun h => (mem_sdiff.mp (mem_inter.mp hw).2).2 (mem_insert_of_mem (h ▸ (mem_inter.mp hy).2))
                have hpeq : p.1 = {w, y} := by obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 p hpA).1) (mem_inter.mp hw).1; rw [hz, (show y = w ∨ y = z by simpa [hz] using (mem_inter.mp hy).1).resolve_left hwy.symm]
                have hyW : y ∉ W := fun h => (mem_sdiff.mp h).2 (mem_insert_of_mem (mem_inter.mp hy).2)
                have : p.1 ∩ W = {w} := by rw [hpeq]; ext u; simp [(mem_inter.mp hw).2, hyW]
                rw [this, card_singleton]
      rw [h1, hsum_W]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hcy_k 0) (hcy_k 1)) (hcy_k 2)) (hcy_k 3)) (hcy_k 4)
    have hsA : AU0_WY.card ≤ sAE0 (buW m0 m1 m2 0) (buW m0 m1 m2 1) (buW m0 m1 m2 2) (buW m0 m1 m2 3) (buW m0 m1 m2 4) u0 u1 u2 u3 u4 (cyOf 0) (cyOf 1) (cyOf 2) (cyOf 3) (cyOf 4) := by
      unfold sAE0; exact le_min hAU_le_sumcy (by rw [hAU0_WY_sum]; exact Nat.add_le_add (Nat.add_le_add (hac_j 0) (hac_j 1)) (hac_j 2))
    exact ⟨hcy_k, hac_j, hsA⟩
  -- Second triple B'_j (t2MinE0) when csz c (is j) >= 2!
  let r11Of (k : Fin 5) : Nat := 11 - rOf k - 2 * tdLW k.1 - qdW m0 m1 m2 k.1 - pop3 (uOf k) - tdW m0 m1 m2 k.1 - pOf k
  let mtOf (k : Fin 5) : Nat := min (4 - pOf k) (r11Of k / 2)
  have hex_B2 (j : Fin 3) :
      ∃ S2 : Finset (↑(Triples M)),
        S2 ⊆ (cblk c (is j)).erase (Bs j) ∧
        S2.card = b2n (bit csz2 j.1) ∧
        t2MinE0 m0 m1 m2 csz2 badE u0 u1 u2 u3 u4 (decide (1 ≤ r11Of 0)) (decide (1 ≤ r11Of 1)) (decide (1 ≤ r11Of 2)) (decide (1 ≤ r11Of 3)) (decide (1 ≤ r11Of 4)) j.1 ≤
          ∑ T ∈ S2, (T.1 ∩ Y).card ∧
        c2 (t2MinE0 m0 m1 m2 csz2 badE u0 u1 u2 u3 u4 (decide (1 ≤ r11Of 0)) (decide (1 ≤ r11Of 1)) (decide (1 ≤ r11Of 2)) (decide (1 ≤ r11Of 3)) (decide (1 ≤ r11Of 4)) j.1) ≤
          ∑ T ∈ S2, (T.1 ∩ Y).card.choose 2 := by
    by_cases h2 : bit csz2 j.1 = true
    · have hge2 : 2 ≤ (cblk c (is j)).card := by rw [hcsz_bit j, decide_eq_true_eq] at h2; exact h2
      have hBmem : Bs j ∈ cblk c (is j) := mem_filter.mpr ⟨mem_attach _ _, hBs_c j⟩
      have hpos_er : 0 < ((cblk c (is j)).erase (Bs j)).card := by rw [card_erase_of_mem hBmem]; omega
      obtain ⟨T2, hT2⟩ := card_pos.mp hpos_er
      have hT2ne : T2 ≠ Bs j := (mem_erase.mp hT2).1
      have hT2c : c T2 = is j := (mem_filter.mp (mem_erase.mp hT2).2).2
      -- Build mask s of T2.1 ∩ W and prove s <= wMask and disj10 (maskForb s) badE = true!
      let s := b2n (decide (ws 0 ∈ T2.1)) + 2 * b2n (decide (ws 1 ∈ T2.1)) + 4 * b2n (decide (ws 2 ∈ T2.1)) + 8 * b2n (decide (ws 3 ∈ T2.1)) + 16 * b2n (decide (ws 4 ∈ T2.1))
      have hs_b := bit_mask5 (decide (ws 0 ∈ T2.1)) (decide (ws 1 ∈ T2.1)) (decide (ws 2 ∈ T2.1)) (decide (ws 3 ∈ T2.1)) (decide (ws 4 ∈ T2.1))
      have hs_le31 : s ≤ 31 := hs_b.1
      have hs_pop : pop5 s = (T2.1 ∩ W).card := by
        have h1 : T2.1 ∩ W = W.filter (fun v => v ∈ T2.1) := by ext v; simp [and_comm]
        rw [h1, hWeq, card_eq_sum_ones, sum_filter,
            sum_insert (by simp [hws_inj.ne]), sum_insert (by simp [hws_inj.ne]),
            sum_insert (by simp [hws_inj.ne]), sum_pair (hws_inj.ne (by decide))]
        unfold pop5; dsimp only [s]; rw [a0_ite_eq_b2n _ hs_b.2.1, a0_ite_eq_b2n _ hs_b.2.2.1, a0_ite_eq_b2n _ hs_b.2.2.2.1, a0_ite_eq_b2n _ hs_b.2.2.2.2.1, a0_ite_eq_b2n _ hs_b.2.2.2.2.2]; omega
      have hT2_disj_B : Disjoint T2.1 (Bs j).1 := disjoint_left.mpr fun v h1 h2 =>
        hc T2 (Bs j) hT2ne ⟨v, mem_inter.mpr ⟨h1, h2⟩⟩ (hT2c.trans (hBs_c j).symm)
      have hT2_disj_xw : Disjoint ({x, ws ⟨j.1, by omega⟩} : B) T2.1 := ((hA.1 _ (hA_xw j)).2 T2 hT2c).symm
      have hk_ok (k : Fin 5) (hkT : ws k ∈ T2.1) :
          k.1 ≠ j.1 ∧ bit (mOf j) k.1 = false ∧ bit (uOf k) j.1 = true ∧ 1 ≤ r11Of k := by
        have hne : k.1 ≠ j.1 := fun h => disjoint_left.mp hT2_disj_xw (by simp [show ws k = ws ⟨j.1, by omega⟩ from congrArg ws (Fin.ext h)]) hkT
        have hnotB : ws k ∉ (Bs j).1 := fun h => disjoint_left.mp hT2_disj_B hkT h
        have hum : is j ∈ used c A (ws k) := mem_union_left _ (mem_tc.mpr ⟨T2, hkT, hT2c⟩)
        -- td M (ws k) >= tdW + 1 since T2 is distinct from Bs 0, Bs 1, Bs 2!
        have htd_plus1 : tdW m0 m1 m2 k.1 + 1 ≤ td M (ws k) := by
          have hT2_ne_Bs (c0 : Fin 3) : T2 ≠ Bs c0 := fun h => by
            have hc0j : c0 = j := his_inj ((hBs_c c0).symm.trans (h ▸ hT2c))
            exact hT2ne (hc0j ▸ h)
          let S_t : Finset (↑(Triples M)) := insert T2 ((univ.filter fun c0 : Fin 3 => ws k ∈ (Bs c0).1).image Bs)
          have hsub_t : S_t ⊆ ti (M := M) (ws k) := insert_subset (mem_filter.mpr ⟨mem_attach _ _, hkT⟩) fun B hB => by
            obtain ⟨c0, hc0, rfl⟩ := mem_image.mp hB; exact mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hc0).2⟩
          have hnot_in : T2 ∉ (univ.filter fun c0 : Fin 3 => ws k ∈ (Bs c0).1).image Bs := fun h => by
            obtain ⟨c0, _, hEq⟩ := mem_image.mp h; exact hT2_ne_Bs c0 hEq.symm
          have hcard_img : ((univ.filter fun c0 : Fin 3 => ws k ∈ (Bs c0).1).image Bs).card = tdW m0 m1 m2 k.1 := by
            rw [card_image_of_injOn fun a _ b _ h => his_inj ((hBs_c a).symm.trans ((congrArg c h).trans (hBs_c b))),
                card_eq_sum_ones, sum_filter, Fin.sum_univ_three]
            have hnot (c0 : Fin 3) : ws ⟨c0.1, by omega⟩ ∉ (Bs c0).1 := fun h =>
              disjoint_left.mp ((hA.1 _ (hA_xw c0)).2 (Bs c0) (hBs_c c0)) h (by simp)
            have hnot0 : ws 0 ∉ (Bs 0).1 := hnot 0
            have hnot1 : ws 1 ∉ (Bs 1).1 := hnot 1
            have hnot2 : ws 2 ∉ (Bs 2).1 := hnot 2
            have hmb0 : bit m0 k.1 = decide (ws k ∈ (Bs 0).1) := hm_bits 0 k; have hmb1 : bit m1 k.1 = decide (ws k ∈ (Bs 1).1) := hm_bits 1 k; have hmb2 : bit m2 k.1 = decide (ws k ∈ (Bs 2).1) := hm_bits 2 k; rw [a0_tdW_fin m0 m1 m2 k, hmb0, hmb1, hmb2]
            have hnot (j : Fin 3) (h : k.1 = j.1) : ws k ∉ (Bs j).1 := by
              have hkeq : k = ⟨j.1, by omega⟩ := Fin.ext h; rw [hkeq]
              exact fun hm => disjoint_left.mp ((hA.1 _ (hA_xw j)).2 (Bs j) (hBs_c j)) hm (by simp)
            have hterm (j : Fin 3) : (if ws k ∈ (Bs j).1 then 1 else 0) = if k.1 = j.1 then 0 else b2n (decide (ws k ∈ (Bs j).1)) := by
              by_cases h : k.1 = j.1
              · rw [if_pos h, if_neg (hnot j h)]
              · rw [if_neg h]; by_cases hm : ws k ∈ (Bs j).1 <;> simp [b2n, hm]
            rw [hterm 0, hterm 1, hterm 2]; rfl
          have hc' := card_le_card hsub_t
          rw [card_insert_of_notMem hnot_in, hcard_img, ti_card] at hc'; exact hc'
        have hdbx := a0_d_bound_ex hM hTxL hTxL_notM (ws k)
        have hwx_ne' (j : Fin 5) : ws j ≠ x := fun h => (mem_sdiff.mp (hws_W j)).2 (h.symm ▸ mem_insert_self _ _)
        have htxl_eq : (if ws k ∈ TxL then 1 else 0) = tdLW k.1 := by
          rw [hTxL_ws]; fin_cases k <;> simp [tdLW, hws_inj.ne, hwx_ne']
        rw [htxl_eq] at hdbx
        have hsp := residual_split hA (ws k); have huc := used_card hc hA (ws k)
        have hqd := hqd_le k; have hrle := hr_le_rdeg k; have hU := hU_inter k
        have husp := card_sdiff_add_card_inter (used c A (ws k)) (used c A x)
        have hF0s := hused_F0_split k
        refine ⟨hne, by rw [hm_bits j k, decide_eq_false_iff_not]; exact hnotB, by rw [hu_bit k j, decide_eq_true_eq]; exact hum, ?_⟩
        dsimp only [r11Of]; omega
      -- Show sub5 s wMask = true and disj10 (maskForb s) badE = true
      have hdisj_s : disj10 (maskForb s) badE = true := by
        rw [disj10_iff]; intro e he
        have hpair_bad (a b : Fin 5) (hab : a ≠ b) (ha : ws a ∈ T2.1) (hb : ws b ∈ T2.1) : bit badE (pairIdx a.1 b.1) = false := by
          have hlt10 : pairIdx a.1 b.1 < 10 := a0_pairIdx_lt10 a b hab
          rw [hbadE_def, bit_or10_eq ew forbE (by omega) hforb_le _ hlt10, Bool.or_eq_false_iff]
          constructor
          · rw [hew_pair a b hab, decide_eq_false_iff_not]
            exact fun hE => E19H4Absorb7Pd9.lin_disj_pair_triple hL hM (T := T2) (hws_inj.ne hab) ha hb (mem_sdiff.mp hE).1
          · have hnot512 : bit 512 (pairIdx a.1 b.1) = false := by
              have hne : T2.1 ≠ TxL := fun h => hTxL_notM (h ▸ (mem_filter.mp T2.2).1)
              have hlin := QuadFrame.linear hL T2.1 (QuadCore.subset hM (mem_filter.mp T2.2).1) TxL (mem_filter.mp hTxL).1 hne
              have hnot34 : ¬ (ws 3 ∈ T2.1 ∧ ws 4 ∈ T2.1) := fun ⟨h3, h4⟩ => by
                have hsub : ({ws 3, ws 4} : B) ⊆ T2.1 ∩ TxL := fun u hu =>
                  mem_inter.mpr ⟨by rcases (show u = ws 3 ∨ u = ws 4 by simpa using hu) with rfl | rfl <;> assumption,
                    by rw [hTxL_ws]; rcases (show u = ws 3 ∨ u = ws 4 by simpa using hu) with rfl | rfl <;> simp⟩
                have hc' := (card_le_card hsub).trans hlin; rw [card_pair (hws_inj.ne (by decide))] at hc'; omega
              exact a0_bit512_pairIdx a b hab (by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exact hnot34 ⟨ha, hb⟩; exact hnot34 ⟨hb, ha⟩)
            have hnotM (c0 : Fin 3) : bit (maskForb (mOf c0)) (pairIdx a.1 b.1) = false := by
              have hT2neB : T2.1 ≠ (Bs c0).1 := fun h => by
                have hEq : T2 = Bs c0 := Subtype.ext h
                have hc0j : c0 = j := his_inj ((hBs_c c0).symm.trans (hEq ▸ hT2c))
                exact hT2ne (hc0j ▸ hEq)
              have hlin := QuadFrame.linear hL T2.1 (QuadCore.subset hM (mem_filter.mp T2.2).1) (Bs c0).1 (QuadCore.subset hM (mem_filter.mp (Bs c0).2).1) hT2neB
              have hnotAB : ¬ (ws a ∈ (Bs c0).1 ∧ ws b ∈ (Bs c0).1) := fun ⟨h1, h2⟩ => by
                have hsub : ({ws a, ws b} : B) ⊆ T2.1 ∩ (Bs c0).1 := fun u hu =>
                  mem_inter.mpr ⟨by rcases (show u = ws a ∨ u = ws b by simpa using hu) with rfl | rfl <;> assumption,
                    by rcases (show u = ws a ∨ u = ws b by simpa using hu) with rfl | rfl <;> assumption⟩
                have hc' := (card_le_card hsub).trans hlin; rw [card_pair (hws_inj.ne hab)] at hc'; omega
              rw [a0_maskForb_pair a b hab (mOf c0), hm_bits c0 a, hm_bits c0 b]
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; exact not_and_or.mp hnotAB
            rw [hforbE_def]
            rw [bit_or10_eq 512 _ (by omega) (or10_le _ _) _ hlt10, hnot512, Bool.false_or,
                bit_or10_eq (maskForb m0) _ (maskForb_le _) (or10_le _ _) _ hlt10,
                show bit (maskForb m0) _ = false from hnotM 0, Bool.false_or,
                bit_or10_eq (maskForb m1) (maskForb m2) (maskForb_le _) (maskForb_le _) _ hlt10,
                show bit (maskForb m1) _ = false from hnotM 1, show bit (maskForb m2) _ = false from hnotM 2]; rfl
        have hmf := a0_maskForb_bits s
        interval_cases e
        · rw [hmf.1, hs_b.2.1, hs_b.2.2.1]; by_cases h1 : ws 0 ∈ T2.1 <;> by_cases h2 : ws 1 ∈ T2.1 <;> simp [h1, h2]; exact hpair_bad 0 1 (by decide) h1 h2
        · rw [hmf.2.1, hs_b.2.1, hs_b.2.2.2.1]; by_cases h1 : ws 0 ∈ T2.1 <;> by_cases h2 : ws 2 ∈ T2.1 <;> simp [h1, h2]; exact hpair_bad 0 2 (by decide) h1 h2
        · rw [hmf.2.2.1, hs_b.2.1, hs_b.2.2.2.2.1]; by_cases h1 : ws 0 ∈ T2.1 <;> by_cases h2 : ws 3 ∈ T2.1 <;> simp [h1, h2]; exact hpair_bad 0 3 (by decide) h1 h2
        · rw [hmf.2.2.2.1, hs_b.2.1, hs_b.2.2.2.2.2]; by_cases h1 : ws 0 ∈ T2.1 <;> by_cases h2 : ws 4 ∈ T2.1 <;> simp [h1, h2]; exact hpair_bad 0 4 (by decide) h1 h2
        · rw [hmf.2.2.2.2.1, hs_b.2.2.1, hs_b.2.2.2.1]; by_cases h1 : ws 1 ∈ T2.1 <;> by_cases h2 : ws 2 ∈ T2.1 <;> simp [h1, h2]; exact hpair_bad 1 2 (by decide) h1 h2
        · rw [hmf.2.2.2.2.2.1, hs_b.2.2.1, hs_b.2.2.2.2.1]; by_cases h1 : ws 1 ∈ T2.1 <;> by_cases h2 : ws 3 ∈ T2.1 <;> simp [h1, h2]; exact hpair_bad 1 3 (by decide) h1 h2
        · rw [hmf.2.2.2.2.2.2.1, hs_b.2.2.1, hs_b.2.2.2.2.2]; by_cases h1 : ws 1 ∈ T2.1 <;> by_cases h2 : ws 4 ∈ T2.1 <;> simp [h1, h2]; exact hpair_bad 1 4 (by decide) h1 h2
        · rw [hmf.2.2.2.2.2.2.2.1, hs_b.2.2.2.1, hs_b.2.2.2.2.1]; by_cases h1 : ws 2 ∈ T2.1 <;> by_cases h2 : ws 3 ∈ T2.1 <;> simp [h1, h2]; exact hpair_bad 2 3 (by decide) h1 h2
        · rw [hmf.2.2.2.2.2.2.2.2.1, hs_b.2.2.2.1, hs_b.2.2.2.2.2]; by_cases h1 : ws 2 ∈ T2.1 <;> by_cases h2 : ws 4 ∈ T2.1 <;> simp [h1, h2]; exact hpair_bad 2 4 (by decide) h1 h2
        · rw [hmf.2.2.2.2.2.2.2.2.2, hs_b.2.2.2.2.1, hs_b.2.2.2.2.2]; by_cases h1 : ws 3 ∈ T2.1 <;> by_cases h2 : ws 4 ∈ T2.1 <;> simp [h1, h2]; exact hpair_bad 3 4 (by decide) h1 h2
      have ht2_le : t2MinE0 m0 m1 m2 csz2 badE u0 u1 u2 u3 u4 (decide (1 ≤ r11Of 0)) (decide (1 ≤ r11Of 1)) (decide (1 ≤ r11Of 2)) (decide (1 ≤ r11Of 3)) (decide (1 ≤ r11Of 4)) j.1 ≤ (T2.1 ∩ Y).card := by
        unfold t2MinE0; rw [h2]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hmc_eq : (if j.1 == 0 then m0 else if j.1 == 1 then m1 else m2) = mOf j := by fin_cases j <;> rfl
        rw [hmc_eq]
        have hsub_w : sub5 s (b2n (0 != j.1 && !bit (mOf j) 0 && bit u0 j.1 && decide (1 ≤ r11Of 0)) +
            b2n (1 != j.1 && !bit (mOf j) 1 && bit u1 j.1 && decide (1 ≤ r11Of 1)) * 2 +
            b2n (2 != j.1 && !bit (mOf j) 2 && bit u2 j.1 && decide (1 ≤ r11Of 2)) * 4 +
            b2n (!bit (mOf j) 3 && bit u3 j.1 && decide (1 ≤ r11Of 3)) * 8 +
            b2n (!bit (mOf j) 4 && bit u4 j.1 && decide (1 ≤ r11Of 4)) * 16) = true := by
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
          rw [heq5]
          refine sub5_of_bits ?_ ?_ ?_ ?_ ?_
          · intro h; rw [hs_b.2.1, decide_eq_true_eq] at h; obtain ⟨h1, h2, h3, h4⟩ := hk_ok 0 h; rw [hb5.2.1]; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq]; exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
          · intro h; rw [hs_b.2.2.1, decide_eq_true_eq] at h; obtain ⟨h1, h2, h3, h4⟩ := hk_ok 1 h; rw [hb5.2.2.1]; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq]; exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
          · intro h; rw [hs_b.2.2.2.1, decide_eq_true_eq] at h; obtain ⟨h1, h2, h3, h4⟩ := hk_ok 2 h; rw [hb5.2.2.2.1]; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq]; exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
          · intro h; rw [hs_b.2.2.2.2.1, decide_eq_true_eq] at h; obtain ⟨_, h2, h3, h4⟩ := hk_ok 3 h; rw [hb5.2.2.2.2.1]; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]; exact ⟨⟨h2, h3⟩, h4⟩
          · intro h; rw [hs_b.2.2.2.2.2, decide_eq_true_eq] at h; obtain ⟨_, h2, h3, h4⟩ := hk_ok 4 h; rw [hb5.2.2.2.2.2]; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]; exact ⟨⟨h2, h3⟩, h4⟩
        have hmi := maxIndepW_ge hs_le31 hsub_w hdisj_s
        have h3 : 3 ≤ T2.1.card := (mem_filter.mp T2.2).2
        have hxT2 : x ∉ T2.1 := fun h => disjoint_left.mp hT2_disj_xw (by simp) h
        have hdisjWY : Disjoint (T2.1 ∩ W) (T2.1 ∩ Y) := disjoint_left.mpr fun u h1 h2 =>
          (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_insert_of_mem (mem_inter.mp h2).2)
        have hunWY : (T2.1 ∩ W) ∪ (T2.1 ∩ Y) = T2.1 := by
          ext u; simp only [mem_union, mem_inter]; constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro hu; by_cases huY : u ∈ Y; · exact Or.inr ⟨hu, huY⟩
            · exact Or.inl ⟨hu, mem_sdiff.mpr ⟨mem_univ u, by simp [show u ≠ x from fun h => hxT2 (h ▸ hu), huY]⟩⟩
        have hc' := card_union_of_disjoint hdisjWY; rw [hunWY, ← hs_pop] at hc'; omega
      refine ⟨{T2}, singleton_subset_iff.mpr hT2, by simp [h2, b2n], by simpa using ht2_le, ?_⟩
      simpa [c2_eq_choose] using Nat.choose_le_choose 2 ht2_le
    · have hf : bit csz2 j.1 = false := Bool.eq_false_iff.mpr h2
      refine ⟨∅, empty_subset _, by simp [hf, b2n], ?_, ?_⟩
      · unfold t2MinE0; rw [hf]; simp
      · unfold t2MinE0; rw [hf]; simp [c2]
  choose S2 hS2 using hex_B2
  -- reqCE0 lower bounds on covU0_j = (Y.filter fun y => is j ∈ used c A y).card!
  have hreq_le (j : Fin 3) :
      let nv0 := (r0 - degW ew 0) + (if r0 == 5 then p0 else 0)
      let nv1 := (r1 - degW ew 1) + (if r1 == 5 then p1 else 0)
      let nv2 := (r2 - degW ew 2) + (if r2 == 5 then p2 else 0)
      let nv3 := (r3 - degW ew 3) + (if r3 == 5 then p3 else 0)
      let nv4 := (r4 - degW ew 4) + (if r4 == 5 then p4 else 0)
      reqCE0 bmask nv0 nv1 nv2 nv3 nv4 u0 u1 u2 u3 u4 j.1 ≤ (Y.filter fun y => is j ∈ used c A y).card := by
    intro nv0 nv1 nv2 nv3 nv4
    have hrec_cov : (if bit bmask j.1 then 6 else 0) ≤ (Y.filter fun y => is j ∈ used c A y).card := by
      split_ifs with h
      · rw [hbm_bit j, decide_eq_true_eq] at h; obtain ⟨f, hfx, hfw⟩ := h
        have hall : Y.filter (fun y => is j ∈ used c A y) = Y := filter_true_of_mem fun y hy => a0_recolor_mem hA hmin (hA_xw j) hfx hfw (mem_nb.mp hy)
        rw [hall, hYcard]
      · exact Nat.zero_le _
    have hnv_cov (k : Fin 5) (hnot : bit (uOf k) j.1 = false) :
        (rOf k - degW ew k.1) + (if rOf k == 5 then pOf k else 0) ≤ (Y.filter fun y => is j ∈ used c A y).card := by
      rw [hu_bit k j, decide_eq_false_iff_not] at hnot
      have hE_sub : nb E (ws k) ∩ Y ⊆ Y.filter fun y => is j ∈ used c A y := fun y hy =>
        mem_filter.mpr ⟨(mem_inter.mp hy).2, (mem_union.mp (no_add hA hmin (mem_nb.mp (mem_inter.mp hy).1) ▸ mem_univ (is j))).resolve_left hnot⟩
      split_ifs with hr5
      · by_cases hp0 : pOf k = 0
        · rw [hp0, add_zero]; exact (hnw_le k).trans (card_le_card hE_sub)
        · have hra5 : rdeg M A (ws k) = 5 := by
            have := beq_iff_eq.mp hr5; dsimp only [rOf] at this; rw [if_pos (by omega)] at this; exact this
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
            -- Swap ({x, y}, p.2) for ({y, ws k}, p.2): {y, ws k} enters remaining M D, and is j not in used c D (ws k) => is j in used c D y = used c A y!
            obtain ⟨hD, hphi, _, _, _, _, _, hrest⟩ := swap_tie_of_rdeg6_5 hA hrx hra5 (mem_nb.mp hyY) hp1 hpcol
            let D := insert (({x, y} : B), p.2) (A.erase (({y, ws k} : B), p.2))
            have hywD : ({y, ws k} : B) ∈ remaining M D := by
              refine mem_sdiff.mpr ⟨hpeq ▸ (hA.1 p hpA).1, fun h => ?_⟩
              obtain ⟨q, hqD, hqeq⟩ := mem_image.mp h
              rcases mem_insert.mp hqD with rfl | hq'
              · have hxmem : x ∈ ({y, ws k} : B) := hqeq ▸ (by simp : x ∈ ({x, y} : B))
                rcases (show x = y ∨ x = ws k by simpa using hxmem) with rfl | hxk
                · exact hxY hyY
                · exact (mem_sdiff.mp (hws_W k)).2 (hxk ▸ mem_insert_self _ _)
              · have hne : q ≠ (({y, ws k} : B), p.2) := (mem_erase.mp hq').1
                exact (hA.2 q (mem_erase.mp hq').2 _ hp1 hne).1 hqeq
            have hj_not_wD : is j ∉ used c D (ws k) := by
              intro h; rcases mem_union.mp h with ht | hpc
              · exact hnot (mem_union_left _ ht)
              · obtain ⟨q, hqD, hkq, hqc⟩ := mem_pc.mp hpc
                rcases mem_insert.mp hqD with rfl | hq'
                · have : ws k = x ∨ ws k = y := by simpa using hkq
                  rcases this with h1 | h1
                  · exact (mem_sdiff.mp (hws_W k)).2 (h1 ▸ mem_insert_self _ _)
                  · exact hwy h1
                · exact hnot (mem_union_right _ (mem_pc.mpr ⟨q, (mem_erase.mp hq').2, hkq, hqc⟩))
            have hunD := no_add hD (fun F hF => hphi.symm ▸ hmin F hF) hywD
            have hj_yD : is j ∈ used c D y := (mem_union.mp (hunD ▸ mem_univ (is j))).resolve_right hj_not_wD
            have hj_yA : is j ∈ used c A y := by
              rcases mem_union.mp hj_yD with ht | hpc
              · exact mem_union_left _ ht
              · obtain ⟨q, hqD, hyq, hqc⟩ := mem_pc.mp hpc
                rcases mem_insert.mp hqD with rfl | hq'
                · exfalso; have : is j ∈ used c A x := by rw [husedx]; fin_cases j <;> simp
                  exact hpcol (hqc ▸ this)
                · exact mem_union_right _ (mem_pc.mpr ⟨q, (mem_erase.mp hq').2, hyq, hqc⟩)
            exact mem_filter.mpr ⟨hyY, hj_yA⟩
          have hd_ES : Disjoint (nb E (ws k) ∩ Y) Sy := disjoint_left.mpr fun y h1 h2 => by
            obtain ⟨p, hp, hy⟩ := mem_biUnion.mp h2; have hpA := (mem_filter.mp (mem_filter.mp hp).1).1
            have hwy : ws k ≠ y := fun h => (mem_sdiff.mp (hws_W k)).2 (mem_insert_of_mem (h ▸ (mem_inter.mp h1).2))
            have heq : p.1 = {ws k, y} := by obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 p hpA).1) (mem_filter.mp hp).2.1; rw [hz, (show y = ws k ∨ y = z by simpa [hz] using (mem_inter.mp hy).1).resolve_left hwy.symm]
            exact (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h1).1)).2 (mem_image.mpr ⟨p, hpA, heq⟩)
          have hc' := card_le_card (union_subset hE_sub hSy_sub)
          rw [card_union_of_disjoint hd_ES, hcard_Sy] at hc'; have := hnw_le k; omega
      · rw [add_zero]; exact (hnw_le k).trans (card_le_card hE_sub)
    have hstep (k : Fin 5) (nv acc : Nat) (h1 : acc ≤ (Y.filter fun y => is j ∈ used c A y).card)
        (hnveq : nv = (rOf k - degW ew k.1) + (if rOf k == 5 then pOf k else 0)) :
        (if 0 < nv && !bit (uOf k) j.1 then max acc nv else acc) ≤ (Y.filter fun y => is j ∈ used c A y).card := by
      split_ifs with h
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        exact max_le h1 (hnveq ▸ hnv_cov k h.2)
      · exact h1
    unfold reqCE0
    exact hstep 4 nv4 _ (hstep 3 nv3 _ (hstep 2 nv2 _ (hstep 1 nv1 _ (hstep 0 nv0 _ hrec_cov rfl) rfl) rfl) rfl) rfl
  -- Now prove mcE0 bound: every f in F0 has csz c f <= mc!
  let blkW := b2n (mtOf 0 == 0) + b2n (mtOf 1 == 0) * 2 + b2n (mtOf 2 == 0) * 4 + b2n (mtOf 3 == 0) * 8 + b2n (mtOf 4 == 0) * 16
  let mc := mcE0 m0 m1 m2 csz2 blkW t0 t1 t2
  have hmc_val := mcE0_val m0 m1 m2 csz2 blkW t0 t1 t2
  have hcsz_le_mc (f : I) (hf : f ∈ F0) : csz c f ≤ mc := by
    have hle3 : csz c f ≤ 3 := by
      have hbi : (cblk c f).card * 3 ≤ ((cblk c f).biUnion Subtype.val).card := by
        rw [card_biUnion]
        · calc (cblk c f).card * 3 = ∑ _T ∈ cblk c f, 3 := by simp [mul_comm]
            _ ≤ ∑ T ∈ cblk c f, T.1.card := sum_le_sum fun T _ => (mem_filter.mp T.2).2
        · intro a ha b hb hne; exact disjoint_left.mpr fun v h1 h2 =>
            hc a b hne ⟨v, mem_inter.mpr ⟨h1, h2⟩⟩ ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
      have hsub : (cblk c f).biUnion Subtype.val ⊆ (univ : B).erase x := fun v hv => by
        obtain ⟨T, hT, hvT⟩ := mem_biUnion.mp hv
        refine mem_erase.mpr ⟨fun h => ?_, mem_univ v⟩
        subst h; exact (mem_sdiff.mp hf).2 (mem_union_left _ (mem_tc.mpr ⟨T, hvT, (mem_filter.mp hT).2⟩))
      have hc' := card_le_card hsub; rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin] at hc'; change (cblk c f).card ≤ 3; clear * - hbi hc'; omega
    by_cases hmc3 : mc = 3
    · omega
    · have hmc2 : mc = 2 := by omega
      have hcond : ((!bit csz2 0 && pop5 m0 + t0 - pop5 (and5 m0 blkW) ≤ 2) ||
          (!bit csz2 1 && pop5 m1 + t1 - pop5 (and5 m1 blkW) ≤ 2) ||
          (!bit csz2 2 && pop5 m2 + t2 - pop5 (and5 m2 blkW) ≤ 2)) = true := by
        by_contra h; dsimp only [mc, mcE0] at hmc2; rw [if_neg h] at hmc2; omega
      have hblk_zero (k : Fin 5) (hbk : bit blkW k.1 = true) : ∀ T ∈ cblk c f, ws k ∉ T.1 := by
        have hb5 := bit_mask5 (mtOf 0 == 0) (mtOf 1 == 0) (mtOf 2 == 0) (mtOf 3 == 0) (mtOf 4 == 0)
        have heq5 : blkW = b2n (mtOf 0 == 0) + 2 * b2n (mtOf 1 == 0) + 4 * b2n (mtOf 2 == 0) + 8 * b2n (mtOf 3 == 0) + 16 * b2n (mtOf 4 == 0) := by
          dsimp only [blkW]; ring
        have hmt0 : mtOf k = 0 := by
          rw [heq5] at hbk; fin_cases k
          · rw [hb5.2.1] at hbk; exact beq_iff_eq.mp hbk
          · rw [hb5.2.2.1] at hbk; exact beq_iff_eq.mp hbk
          · rw [hb5.2.2.2.1] at hbk; exact beq_iff_eq.mp hbk
          · rw [hb5.2.2.2.2.1] at hbk; exact beq_iff_eq.mp hbk
          · rw [hb5.2.2.2.2.2] at hbk; exact beq_iff_eq.mp hbk
        have htc0 : (tc c (ws k) \ used c A x).card = 0 := by
          dsimp only [mtOf, r11Of] at hmt0
          have h10 := (hw_all k).2.2.2.2.2.2.2.2.2
          clear * - hmt0 h10; omega
        intro T hT hwT
        have hmem : f ∈ tc c (ws k) \ used c A x := mem_sdiff.mpr ⟨mem_tc.mpr ⟨T, hwT, (mem_filter.mp hT).2⟩, (mem_sdiff.mp hf).2⟩
        have : 0 < (tc c (ws k) \ used c A x).card := card_pos.mpr ⟨f, hmem⟩; omega
      have hbal_j (j : Fin 3) (hcsz_f : bit csz2 j.1 = false) (hsize : pop5 (mOf j) + tOf j - pop5 (and5 (mOf j) blkW) ≤ 2) : csz c f ≤ 2 := by
        have hcsz1 : csz c (is j) = 1 := by rw [hcsz_bit j, decide_eq_false_iff_not] at hcsz_f; have := hpos (is j); omega
        by_contra! hgt2
        let BlkS : B := (univ.filter fun k : Fin 5 => bit blkW k.1 = true).image ws
        have hRem_le2 : ((Bs j).1 \ BlkS).card ≤ 2 := by
          have hcardB : (Bs j).1.card = pop5 (mOf j) + tOf j := by
            have hxB : x ∉ (Bs j).1 := fun h => disjoint_left.mp ((hA.1 _ (hA_xw j)).2 (Bs j) (hBs_c j)) h (by simp)
            have hd : Disjoint ((Bs j).1 ∩ W) ((Bs j).1 ∩ Y) := disjoint_left.mpr fun u h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_insert_of_mem (mem_inter.mp h2).2)
            have hu : ((Bs j).1 ∩ W) ∪ ((Bs j).1 ∩ Y) = (Bs j).1 := by
              ext u; simp only [mem_union, mem_inter]; constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · intro hu; by_cases huY : u ∈ Y; · exact Or.inr ⟨hu, huY⟩
                · exact Or.inl ⟨hu, mem_sdiff.mpr ⟨mem_univ u, by simp [show u ≠ x from fun h => hxB (h ▸ hu), huY]⟩⟩
            have hc' := card_union_of_disjoint hd; rw [hu, ← hm_pop j] at hc'; dsimp only [tOf]; exact hc'
          have hcardI : ((Bs j).1 ∩ BlkS).card = pop5 (and5 (mOf j) blkW) := by
            have h1 : (Bs j).1 ∩ BlkS = (univ.filter fun k : Fin 5 => ws k ∈ (Bs j).1 ∧ bit blkW k.1 = true).image ws := by
              ext v; simp only [mem_inter, mem_image, mem_filter, mem_univ, true_and, BlkS]
              exact ⟨by rintro ⟨hB, k, hbk, rfl⟩; exact ⟨k, ⟨hB, hbk⟩, rfl⟩,
                     by rintro ⟨k, ⟨hB, hbk⟩, rfl⟩; exact ⟨hB, k, hbk, rfl⟩⟩
            have hbt (P : Prop) [Decidable P] (b : Bool) :
                (if P ∧ b = true then 1 else 0) = b2n (decide P && b) := by
              by_cases hP : P <;> cases b <;> simp [b2n, hP]
            rw [h1, card_image_of_injective _ hws_inj, card_eq_sum_ones, sum_filter, Fin.sum_univ_five,
                pop5_and5, hm_b0 j, hm_b1 j, hm_b2 j, hm_b3 j, hm_b4 j]
            simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).1 = 3 from rfl, show (4 : Fin 5).1 = 4 from rfl, hbt]
          have hsp := card_sdiff_add_card_inter (Bs j).1 BlkS; omega
        -- Since cblk c f has >= 3 pairwise-disjoint triples and none meets BlkS, some T in cblk c f is disjoint from (Bs j).1!
        have hex_disj : ∃ T ∈ cblk c f, Disjoint T.1 (Bs j).1 := by
          by_contra! hall
          have hhit (T : ↑(Triples M)) (hT : T ∈ cblk c f) : (T.1 ∩ ((Bs j).1 \ BlkS)).Nonempty := by
            obtain ⟨v, hvT, hvB⟩ := not_disjoint_iff.mp (hall T hT)
            refine ⟨v, mem_inter.mpr ⟨hvT, mem_sdiff.mpr ⟨hvB, fun hvBlk => ?_⟩⟩⟩
            obtain ⟨k, hbk, rfl⟩ := mem_image.mp hvBlk
            exact hblk_zero k (mem_filter.mp hbk).2 T hT hvT
          choose fv hfv using hhit
          have hc' : (cblk c f).card ≤ ((Bs j).1 \ BlkS).card := by
            refine card_le_card_of_injOn (fun T => if h : T ∈ cblk c f then fv T h else x) ?_ ?_
            · intro T hT; simp only [mem_coe.mp hT, dite_true]; exact (mem_inter.mp (hfv T (mem_coe.mp hT))).2
            · intro a ha b hb heq
              have ha' := mem_coe.mp ha; have hb' := mem_coe.mp hb
              simp only [ha', hb', dite_true] at heq; by_contra hne
              exact hc a b hne ⟨fv a ha', mem_inter.mpr ⟨(mem_inter.mp (hfv a ha')).1, heq ▸ (mem_inter.mp (hfv b hb')).1⟩⟩
                ((mem_filter.mp ha').2.trans (mem_filter.mp hb').2.symm)
          change 2 < (cblk c f).card at hgt2; clear * - hgt2 hRem_le2 hc'; omega
        obtain ⟨T, hT, hdisjT⟩ := hex_disj
        obtain ⟨U, hU, hTU⟩ := rebalance_one hc hbal (T := T) (j := is j) (by rw [(mem_filter.mp hT).2]; omega)
        have hBj1 : Bs j ∈ cblk c (is j) := mem_filter.mpr ⟨mem_attach _ _, hBs_c j⟩
        obtain ⟨Z, hZ⟩ := card_eq_one.mp hcsz1
        have hUeq : U = Bs j := (mem_singleton.mp (hZ ▸ hU)).trans (mem_singleton.mp (hZ ▸ hBj1)).symm
        obtain ⟨v, hv⟩ := hUeq ▸ hTU
        exact disjoint_left.mp hdisjT (mem_inter.mp hv).1 (mem_inter.mp hv).2
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
      rw [hmc2]
      rcases hcond with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
      · exact hbal_j 0 h1 h2
      · exact hbal_j 1 h1 h2
      · exact hbal_j 2 h1 h2
  -- Now apply tbl4E0_sound to the 4 colors of F0!
  let R0S := (Triples M).attach.filter fun b => c b ∉ used c A x
  let mpF := min 4 (b2n (0 < p0) + b2n (0 < p1) + b2n (0 < p2) + b2n (0 < p3) + b2n (0 < p4))
  let P := p0 + p1 + p2 + p3 + p4
  have hP_and_tbl := a0_e0_P_and_tbl hDp hL hM hc hpos hA hws_inj his_inj hws_W hWeq husedx hYcard hF0_card hF0_sub_Y
    hmc_val hcsz_bit hpc_tc_disj hsum_W hAFY_end hAFY_card hw_all hcsz_le_mc
  have hsum_rdegY : ∑ y ∈ Y, rdeg M A y ≥ 6 + ((r0 - degW ew 0) + (r1 - degW ew 1) + (r2 - degW ew 2) + (r3 - degW ew 3) + (r4 - degW ew 4)) := by
    have h1 : ∀ y ∈ Y, 1 + (nb E y ∩ W).card ≤ rdeg M A y := by
      intro y hy
      have hxnb : x ∈ nb E y := mem_nb.mpr (by rw [Finset.pair_comm]; exact mem_nb.mp hy)
      have hxnW : x ∉ nb E y ∩ W := fun h => (mem_sdiff.mp (mem_inter.mp h).2).2 (mem_insert_self _ _)
      have hc' := card_le_card (insert_subset hxnb (inter_subset_left (s₂ := W)))
      rw [card_insert_of_notMem hxnW, nb_card hE2 y, add_comm] at hc'; exact hc'
    have hsum := sum_le_sum h1
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, hYcard] at hsum
    have hcomm : ∑ y ∈ Y, (nb E y ∩ W).card = ∑ w ∈ W, (nb E w ∩ Y).card := by
      calc ∑ y ∈ Y, (nb E y ∩ W).card = ∑ y ∈ Y, ∑ w ∈ W, if ({y, w} : B) ∈ E then 1 else 0 := sum_congr rfl fun y _ => by
              rw [← sum_filter, card_eq_sum_ones]; apply Finset.sum_congr _ (fun _ _ => rfl); ext w; simp only [mem_inter, mem_filter, mem_nb, and_comm]
        _ = ∑ w ∈ W, ∑ y ∈ Y, if ({y, w} : B) ∈ E then 1 else 0 := sum_comm
        _ = ∑ w ∈ W, (nb E w ∩ Y).card := sum_congr rfl fun w _ => by
              rw [← sum_filter, card_eq_sum_ones]; apply Finset.sum_congr _ (fun _ _ => rfl); ext y; simp only [mem_inter, mem_filter, mem_nb, Finset.pair_comm, and_comm]
    rw [hcomm, hsum_W] at hsum
    have n0 : r0 - degW ew 0 ≤ (nb E (ws 0) ∩ Y).card := hnw_le 0
    have n1 : r1 - degW ew 1 ≤ (nb E (ws 1) ∩ Y).card := hnw_le 1
    have n2 : r2 - degW ew 2 ≤ (nb E (ws 2) ∩ Y).card := hnw_le 2
    have n3 : r3 - degW ew 3 ≤ (nb E (ws 3) ∩ Y).card := hnw_le 3
    have n4 : r4 - degW ew 4 ≤ (nb E (ws 4) ∩ Y).card := hnw_le 4
    omega
  have hcov_split (j : Fin 3) :
      (Y.filter fun y => is j ∈ used c A y).card =
      (Y.filter fun y => is j ∈ tc c y).card + (Y.filter fun y => is j ∈ pc A y).card := by
    have hd : Disjoint (Y.filter fun y => is j ∈ tc c y) (Y.filter fun y => is j ∈ pc A y) :=
      disjoint_left.mpr fun y h1 h2 => disjoint_left.mp (hpc_tc_disj y) (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hu : (Y.filter fun y => is j ∈ tc c y) ∪ (Y.filter fun y => is j ∈ pc A y) = Y.filter fun y => is j ∈ used c A y := by
      ext y; simp [used, mem_union, and_or_left]
    rw [← card_union_of_disjoint hd, hu]
  have htcU0_ge (j : Fin 3) : tOf j + t2MinE0 m0 m1 m2 csz2 badE u0 u1 u2 u3 u4 (decide (1 ≤ r11Of 0)) (decide (1 ≤ r11Of 1)) (decide (1 ≤ r11Of 2)) (decide (1 ≤ r11Of 3)) (decide (1 ≤ r11Of 4)) j.1 ≤
      (Y.filter fun y => is j ∈ tc c y).card := by
    have hdisj : Disjoint ((Bs j).1 ∩ Y) ((S2 j).biUnion fun T => T.1 ∩ Y) := disjoint_left.mpr fun y h1 h2 => by
      obtain ⟨T, hT, hyT⟩ := mem_biUnion.mp h2
      have hTne : T ≠ Bs j := (mem_erase.mp ((hS2 j).1 hT)).1
      have hTc : c T = is j := (mem_filter.mp (mem_erase.mp ((hS2 j).1 hT)).2).2
      exact hc T (Bs j) hTne ⟨y, mem_inter.mpr ⟨(mem_inter.mp hyT).1, (mem_inter.mp h1).1⟩⟩ (hTc.trans (hBs_c j).symm)
    have hsub : ((Bs j).1 ∩ Y) ∪ ((S2 j).biUnion fun T => T.1 ∩ Y) ⊆ Y.filter fun y => is j ∈ tc c y :=
      union_subset (fun y hy => mem_filter.mpr ⟨(mem_inter.mp hy).2, mem_tc.mpr ⟨Bs j, (mem_inter.mp hy).1, hBs_c j⟩⟩)
        (biUnion_subset.mpr fun T hT y hy => mem_filter.mpr ⟨(mem_inter.mp hy).2, mem_tc.mpr ⟨T, (mem_inter.mp hy).1, (mem_filter.mp (mem_erase.mp ((hS2 j).1 hT)).2).2⟩⟩)
    have hbi : ((S2 j).biUnion fun T => T.1 ∩ Y).card = ∑ T ∈ S2 j, (T.1 ∩ Y).card := by
      rw [card_biUnion]; intro a ha b hb hne; exact disjoint_left.mpr fun y h1 h2 =>
        hc a b hne ⟨y, mem_inter.mpr ⟨(mem_inter.mp h1).1, (mem_inter.mp h2).1⟩⟩
          ((mem_filter.mp (mem_erase.mp ((hS2 j).1 ha)).2).2.trans (mem_filter.mp (mem_erase.mp ((hS2 j).1 hb)).2).2.symm)
    have hc' := card_le_card hsub; rw [card_union_of_disjoint hdisj, hbi] at hc'
    have h2 := (hS2 j).2.2.1; dsimp only [tOf]; omega
  have htcU0_eq_when_csz1 (j : Fin 3) (h1 : bit csz2 j.1 = false) :
      (Y.filter fun y => is j ∈ tc c y).card = tOf j := by
    have hcsz1 : csz c (is j) = 1 := by rw [hcsz_bit j, decide_eq_false_iff_not] at h1; have := hpos (is j); omega
    dsimp only [tOf]; apply congrArg Finset.card; ext y; simp only [mem_filter, mem_inter]
    constructor
    · rintro ⟨hyY, ht⟩; obtain ⟨T, hyT, hTc⟩ := mem_tc.mp ht
      obtain ⟨Z, hZ⟩ := card_eq_one.mp hcsz1
      have h1T : T ∈ cblk c (is j) := mem_filter.mpr ⟨mem_attach _ _, hTc⟩
      have h2B : Bs j ∈ cblk c (is j) := mem_filter.mpr ⟨mem_attach _ _, hBs_c j⟩
      rw [hZ, mem_singleton] at h1T h2B
      have hTeq : T = Bs j := h1T.trans h2B.symm
      exact ⟨hTeq ▸ hyT, hyY⟩
    · rintro ⟨hyB, hyY⟩; exact ⟨hyY, mem_tc.mpr ⟨Bs j, hyB, hBs_c j⟩⟩
  have hsum_acY : ∑ y ∈ Y, ac A y = P + (Y.filter fun y => is 0 ∈ pc A y).card +
      (Y.filter fun y => is 1 ∈ pc A y).card + (Y.filter fun y => is 2 ∈ pc A y).card := by
    have h1 : ∀ y ∈ Y, (AF.filter fun p => y ∈ p.1).card +
        b2n (decide (is 0 ∈ pc A y)) + b2n (decide (is 1 ∈ pc A y)) + b2n (decide (is 2 ∈ pc A y)) = ac A y := by
      intro y _
      have hpc_card : (pc A y).card = ac A y := by
        unfold pc; exact card_image_of_injOn fun a ha b hb he => by
          by_contra hn; exact disjoint_left.mp ((hA.2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hn).2 he)
            (mem_filter.mp ha).2 (mem_filter.mp hb).2
      have h1 : (AF.filter fun p => y ∈ p.1).card = (pc A y \ used c A x).card := by
        refine card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp; obtain ⟨hpAF, hyp⟩ := mem_filter.mp hp; obtain ⟨hpA, hcol⟩ := mem_filter.mp hpAF
          exact mem_sdiff.mpr ⟨mem_pc.mpr ⟨p, hpA, hyp, rfl⟩, hcol⟩
        · intro p hp q hq heq; by_contra hn
          exact disjoint_left.mp ((hA.2 p (mem_filter.mp (mem_filter.mp hp).1).1 q (mem_filter.mp (mem_filter.mp hq).1).1 hn).2 heq)
            (mem_filter.mp hp).2 (mem_filter.mp hq).2
        · intro col hcol; obtain ⟨hcolp, hnot⟩ := mem_sdiff.mp hcol; obtain ⟨p, hpA, hyp, rfl⟩ := mem_pc.mp hcolp
          exact ⟨p, mem_filter.mpr ⟨mem_filter.mpr ⟨hpA, hnot⟩, hyp⟩, rfl⟩
      have h2 : (pc A y ∩ used c A x).card = b2n (decide (is 0 ∈ pc A y)) + b2n (decide (is 1 ∈ pc A y)) + b2n (decide (is 2 ∈ pc A y)) := by
        have : pc A y ∩ used c A x = (used c A x).filter (fun col => col ∈ pc A y) := by ext col; simp [and_comm]
        rw [this, husedx, card_eq_sum_ones, sum_filter, sum_insert (by simp [his_inj.ne]), sum_pair (his_inj.ne (by decide))]
        rw [a0_ite_eq_b2n _ rfl, a0_ite_eq_b2n _ rfl, a0_ite_eq_b2n _ rfl]; omega
      have hsp := card_sdiff_add_card_inter (pc A y) (used c A x); omega
    rw [← sum_congr rfl h1, sum_add_distrib, sum_add_distrib, sum_add_distrib]
    have hAF : ∑ y ∈ Y, (AF.filter fun p => y ∈ p.1).card = P := by rw [← sum_inter_incidence AF Prod.fst Y, hAF_sumY]
    have hcnt (col : I) : ∑ y ∈ Y, b2n (decide (col ∈ pc A y)) = (Y.filter fun y => col ∈ pc A y).card := by
      rw [card_eq_sum_ones, sum_filter]; exact sum_congr rfl fun y _ => by simp [b2n]
    rw [hAF, hcnt (is 0), hcnt (is 1), hcnt (is 2)]
  have hsum_usedY : ∑ y ∈ Y, (used c A y).card = 24 + (Y.filter fun y => is 0 ∈ used c A y).card +
      (Y.filter fun y => is 1 ∈ used c A y).card + (Y.filter fun y => is 2 ∈ used c A y).card := by
    have h1 : ∀ y ∈ Y, (used c A y).card =
        4 + b2n (decide (is 0 ∈ used c A y)) + b2n (decide (is 1 ∈ used c A y)) + b2n (decide (is 2 ∈ used c A y)) := by
      intro y hy
      have hF : (used c A y \ used c A x).card = 4 := by
        have heq : used c A y \ used c A x = F0 := by
          ext col; simp only [F0, mem_sdiff, mem_univ, true_and]
          exact ⟨And.right, fun h => ⟨hF0_sub_Y y hy (mem_sdiff.mpr ⟨mem_univ col, h⟩), h⟩⟩
        rw [heq, hF0_card]
      have h2 : (used c A y ∩ used c A x).card = b2n (decide (is 0 ∈ used c A y)) + b2n (decide (is 1 ∈ used c A y)) + b2n (decide (is 2 ∈ used c A y)) := by
        have : used c A y ∩ used c A x = (used c A x).filter (fun col => col ∈ used c A y) := by ext col; simp [and_comm]
        rw [this, husedx, card_eq_sum_ones, sum_filter, sum_insert (by simp [his_inj.ne]), sum_pair (his_inj.ne (by decide))]
        rw [a0_ite_eq_b2n _ rfl, a0_ite_eq_b2n _ rfl, a0_ite_eq_b2n _ rfl]; omega
      have hsp := card_sdiff_add_card_inter (used c A y) (used c A x); omega
    rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, hYcard]
    have hcnt (col : I) : ∑ y ∈ Y, b2n (decide (col ∈ used c A y)) = (Y.filter fun y => col ∈ used c A y).card := by
      rw [card_eq_sum_ones, sum_filter]; exact sum_congr rfl fun y _ => by simp [b2n]
    rw [hcnt (is 0), hcnt (is 1), hcnt (is 2)]
  -- hb inequality: sum_rdegY - 6 + tcU0_sum + covU0_sum <= 12 + P!
  have hhb_raw :
      ((r0 - degW ew 0) + (r1 - degW ew 1) + (r2 - degW ew 2) + (r3 - degW ew 3) + (r4 - degW ew 4)) +
      ((Y.filter fun y => is 0 ∈ tc c y).card + (Y.filter fun y => is 1 ∈ tc c y).card + (Y.filter fun y => is 2 ∈ tc c y).card) +
      ((Y.filter fun y => is 0 ∈ used c A y).card + (Y.filter fun y => is 1 ∈ used c A y).card + (Y.filter fun y => is 2 ∈ used c A y).card) ≤ 12 + P := by
    have hsum66 : ∑ y ∈ Y, (pd M y + 2 * td M y) ≤ 66 := by
      calc ∑ y ∈ Y, (pd M y + 2 * td M y) ≤ ∑ _y ∈ Y, 11 := sum_le_sum fun y _ => d_bound hM y
        _ = 66 := by simp [hYcard]
    rw [sum_add_distrib, ← mul_sum] at hsum66
    have hpdY : ∑ y ∈ Y, pd M y = (∑ y ∈ Y, rdeg M A y) + ∑ y ∈ Y, ac A y := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun y _ => (residual_split hA y).symm
    have htdY : ∑ y ∈ Y, td M y = (∑ y ∈ Y, (used c A y).card) - ∑ y ∈ Y, ac A y := by
      have h := sum_congr rfl fun y (_ : y ∈ Y) => used_card hc hA y
      rw [sum_add_distrib] at h; omega
    have s0 := hcov_split 0; have s1 := hcov_split 1; have s2 := hcov_split 2
    omega
  -- Linearity on M over Y: c2(t0)+c2(t1)+c2(t2) + sum c2(S2) + sum c2(R0S) + AU0_YY.card <= 15!
  have hc2_mass :
      c2 t0 + c2 t1 + c2 t2 +
      (c2 (t2MinE0 m0 m1 m2 csz2 badE u0 u1 u2 u3 u4 (decide (1 ≤ r11Of 0)) (decide (1 ≤ r11Of 1)) (decide (1 ≤ r11Of 2)) (decide (1 ≤ r11Of 3)) (decide (1 ≤ r11Of 4)) 0) +
       c2 (t2MinE0 m0 m1 m2 csz2 badE u0 u1 u2 u3 u4 (decide (1 ≤ r11Of 0)) (decide (1 ≤ r11Of 1)) (decide (1 ≤ r11Of 2)) (decide (1 ≤ r11Of 3)) (decide (1 ≤ r11Of 4)) 1) +
       c2 (t2MinE0 m0 m1 m2 csz2 badE u0 u1 u2 u3 u4 (decide (1 ≤ r11Of 0)) (decide (1 ≤ r11Of 1)) (decide (1 ≤ r11Of 2)) (decide (1 ≤ r11Of 3)) (decide (1 ≤ r11Of 4)) 2)) +
      (∑ T ∈ R0S, (T.1 ∩ Y).card.choose 2) + AU0_YY.card ≤ 15 := by
    have hlinM : Linear M := fun a ha b hb hab => QuadFrame.linear hL a (QuadCore.subset hM ha) b (QuadCore.subset hM hb) hab
    have hmass := sum_choose_two_inter_le hlinM Y
    rw [hYcard, show Nat.choose 6 2 = 15 by decide] at hmass
    let S_B : Finset (↑(Triples M)) := {Bs 0, Bs 1, Bs 2}
    let S_2 : Finset (↑(Triples M)) := S2 0 ∪ (S2 1 ∪ S2 2)
    have hne01 : Bs 0 ≠ Bs 1 := fun h => his_inj.ne (by decide) ((hBs_c 0).symm.trans ((congrArg c h).trans (hBs_c 1)))
    have hne02 : Bs 0 ≠ Bs 2 := fun h => his_inj.ne (by decide) ((hBs_c 0).symm.trans ((congrArg c h).trans (hBs_c 2)))
    have hne12 : Bs 1 ≠ Bs 2 := fun h => his_inj.ne (by decide) ((hBs_c 1).symm.trans ((congrArg c h).trans (hBs_c 2)))
    have hd_S2_01 : Disjoint (S2 0) (S2 1) := disjoint_left.mpr fun T h0 h1 =>
      his_inj.ne (by decide) ((mem_filter.mp (mem_erase.mp ((hS2 0).1 h0)).2).2.symm.trans (mem_filter.mp (mem_erase.mp ((hS2 1).1 h1)).2).2)
    have hd_S2_02 : Disjoint (S2 0) (S2 2) := disjoint_left.mpr fun T h0 h2 =>
      his_inj.ne (by decide) ((mem_filter.mp (mem_erase.mp ((hS2 0).1 h0)).2).2.symm.trans (mem_filter.mp (mem_erase.mp ((hS2 2).1 h2)).2).2)
    have hd_S2_12 : Disjoint (S2 1) (S2 2) := disjoint_left.mpr fun T h1 h2 =>
      his_inj.ne (by decide) ((mem_filter.mp (mem_erase.mp ((hS2 1).1 h1)).2).2.symm.trans (mem_filter.mp (mem_erase.mp ((hS2 2).1 h2)).2).2)
    have hd_BS2 : Disjoint S_B S_2 := disjoint_left.mpr fun T h1 h2 => by
      have hne_j (j : Fin 3) : T ∈ S2 j → T ≠ Bs 0 ∧ T ≠ Bs 1 ∧ T ≠ Bs 2 := fun hT => by
        have hTc := (mem_filter.mp (mem_erase.mp ((hS2 j).1 hT)).2).2
        have hTne := (mem_erase.mp ((hS2 j).1 hT)).1
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
        · have hj0 : j = 0 := his_inj (hTc.symm.trans (h ▸ hBs_c 0)); exact hTne (hj0 ▸ h)
        · have hj1 : j = 1 := his_inj (hTc.symm.trans (h ▸ hBs_c 1)); exact hTne (hj1 ▸ h)
        · have hj2 : j = 2 := his_inj (hTc.symm.trans (h ▸ hBs_c 2)); exact hTne (hj2 ▸ h)
      have hneT : T ≠ Bs 0 ∧ T ≠ Bs 1 ∧ T ≠ Bs 2 := by
        rcases mem_union.mp h2 with h | h; · exact hne_j 0 h
        · rcases mem_union.mp h with h | h; exact hne_j 1 h; exact hne_j 2 h
      rcases (show T = Bs 0 ∨ T = Bs 1 ∨ T = Bs 2 by simpa [S_B] using h1) with rfl | rfl | rfl <;> simp at hneT
    have hd_BR0 : Disjoint (S_B ∪ S_2) R0S := disjoint_left.mpr fun T h1 h2 => by
      have hU : c T ∈ used c A x := by
        rcases mem_union.mp h1 with h | h
        · rcases (show T = Bs 0 ∨ T = Bs 1 ∨ T = Bs 2 by simpa [S_B] using h) with rfl | rfl | rfl <;>
            simp [husedx, hBs_c]
        · rcases mem_union.mp h with h | h
          · rw [(mem_filter.mp (mem_erase.mp ((hS2 0).1 h)).2).2, husedx]; simp
          · rcases mem_union.mp h with h | h
            · rw [(mem_filter.mp (mem_erase.mp ((hS2 1).1 h)).2).2, husedx]; simp
            · rw [(mem_filter.mp (mem_erase.mp ((hS2 2).1 h)).2).2, husedx]; simp
      exact (mem_filter.mp h2).2 hU
    let AllT : S := ((S_B ∪ S_2) ∪ R0S).image Subtype.val
    let AUY_B : S := AU0_YY.image Prod.fst
    have hd_TA : Disjoint AllT AUY_B := disjoint_left.mpr fun b h1 h2 => by
      obtain ⟨T, _, rfl⟩ := mem_image.mp h1; obtain ⟨p, hp, heq⟩ := mem_image.mp h2
      have h3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2
      have h2c : p.1.card = 2 := pair2 (hA.1 p (mem_filter.mp (mem_filter.mp hp).1).1).1
      rw [heq] at h2c; omega
    have hsubM : AllT ∪ AUY_B ⊆ M := union_subset
      (fun b hb => by obtain ⟨T, _, rfl⟩ := mem_image.mp hb; exact (mem_filter.mp T.2).1)
      (fun b hb => by obtain ⟨p, hp, rfl⟩ := mem_image.mp hb; exact (mem_filter.mp (hA.1 p (mem_filter.mp (mem_filter.mp hp).1).1).1).1)
    have hle := (sum_le_sum_of_subset_of_nonneg hsubM fun _ _ _ => Nat.zero_le _).trans hmass
    rw [sum_union hd_TA] at hle
    have hT_sum : ∑ b ∈ AllT, (b ∩ Y).card.choose 2 =
        (t0.choose 2 + t1.choose 2 + t2.choose 2) +
        ((∑ T ∈ S2 0, (T.1 ∩ Y).card.choose 2) + (∑ T ∈ S2 1, (T.1 ∩ Y).card.choose 2) + (∑ T ∈ S2 2, (T.1 ∩ Y).card.choose 2)) +
        ∑ T ∈ R0S, (T.1 ∩ Y).card.choose 2 := by
      dsimp only [AllT]
      rw [sum_image fun a _ b _ h => Subtype.ext h, sum_union hd_BR0, sum_union hd_BS2,
          sum_union (disjoint_union_right.mpr ⟨hd_S2_01, hd_S2_02⟩), sum_union hd_S2_12,
          sum_insert (by simp [hne01, hne02]), sum_pair hne12]; dsimp only [t0, t1, t2, tOf]; omega
    have hA_sum : ∑ b ∈ AUY_B, (b ∩ Y).card.choose 2 = AU0_YY.card := by
      calc ∑ b ∈ AUY_B, (b ∩ Y).card.choose 2 = ∑ _b ∈ AUY_B, 1 := sum_congr rfl fun b hb => by
            obtain ⟨p, hp, rfl⟩ := mem_image.mp hb
            rw [inter_eq_left.mpr (mem_filter.mp hp).2, pair2 (hA.1 p (mem_filter.mp (mem_filter.mp hp).1).1).1]; rfl
        _ = AUY_B.card := by simp
        _ = AU0_YY.card := card_image_of_injOn fun p hp q hq heq => by
            by_contra hne; exact (hA.2 p (mem_filter.mp (mem_filter.mp hp).1).1 q (mem_filter.mp (mem_filter.mp hq).1).1 hne).1 heq
    rw [hT_sum, hA_sum] at hle
    rw [c2_eq_choose t0, c2_eq_choose t1, c2_eq_choose t2]
    have s0 := (hS2 0).2.2.2; have s1 := (hS2 1).2.2.2; have s2 := (hS2 2).2.2.2; dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue] at s0 s1 s2; omega
  -- Assemble sp_raw, ru_raw, and call checkTripleE0_sound + checkLeafE0_sound!
  have hsp_raw : 15 + pd M (ws 0) + pd M (ws 1) + pd M (ws 2) + pd M (ws 3) + pd M (ws 4) +
      ((r0 - degW ew 0) + (r1 - degW ew 1) + (r2 - degW ew 2) + (r3 - degW ew 3) + (r4 - degW ew 4)) +
      (P + AU0_WY.card) + 6 * (Triples M).card ≤ 120 ∧
      15 + pd M (ws 0) + pd M (ws 1) + pd M (ws 2) + pd M (ws 3) + pd M (ws 4) +
      ((r0 - degW ew 0) + (r1 - degW ew 1) + (r2 - degW ew 2) + (r3 - degW ew 3) + (r4 - degW ew 4)) +
      (P + AU0_WY.card) ≤ 72 := by
    have hpd72 := sum_pd_le_72 hL hM
    have hpdx : pd M x = 9 := by have := residual_split hA x; omega
    have hd : Disjoint (insert x Y) W := disjoint_sdiff_self_right
    have hu : insert x Y ∪ W = univ := by ext v; simp only [W, mem_union, mem_sdiff, mem_univ, true_and]; exact ⟨fun _ => trivial, fun _ => Classical.em _⟩
    have hpd_tot : ∑ v : V, pd M v = 9 + (∑ y ∈ Y, pd M y) + (pd M (ws 0) + pd M (ws 1) + pd M (ws 2) + pd M (ws 3) + pd M (ws 4)) := by
      rw [← hu, sum_union hd, sum_insert hxY, hsum_W, hpdx]
    have hpdY : ∑ y ∈ Y, pd M y = (∑ y ∈ Y, rdeg M A y) + ∑ y ∈ Y, ac A y := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun y _ => (residual_split hA y).symm
    have hpc0 := hpcU0_eq 0; have hpc1 := hpcU0_eq 1; have hpc2 := hpcU0_eq 2
    clear * - h120 hpd72 hpd_tot hpdY hsum_rdegY hsum_acY hAU0_WY_sum hpc0 hpc1 hpc2; omega
  have hru_raw :
      (r0 + pop3 (buW m0 m1 m2 0) + p0 + (r0 - degW ew 0)) +
      (r1 + pop3 (buW m0 m1 m2 1) + p1 + (r1 - degW ew 1)) +
      (r2 + pop3 (buW m0 m1 m2 2) + p2 + (r2 - degW ew 2)) +
      (r3 + pop3 (buW m0 m1 m2 3) + p3 + (r3 - degW ew 3)) +
      (r4 + pop3 (buW m0 m1 m2 4) + p4 + (r4 - degW ew 4)) ≤ 61 - ((3 - pop5 m0) + (3 - pop5 m1) + (3 - pop5 m2)) := by
    have h100 := sum_rdeg_add_used_le_100 hL hM hc hA
    have hd : Disjoint (insert x Y) W := disjoint_sdiff_self_right
    have hu : insert x Y ∪ W = univ := by ext v; simp only [W, mem_union, mem_sdiff, mem_univ, true_and]; exact ⟨fun _ => trivial, fun _ => Classical.em _⟩
    have hrtot : ∑ v : V, rdeg M A v = 6 + (∑ y ∈ Y, rdeg M A y) + (rdeg M A (ws 0) + rdeg M A (ws 1) + rdeg M A (ws 2) + rdeg M A (ws 3) + rdeg M A (ws 4)) := by
      rw [← hu, sum_union hd, sum_insert hxY, hsum_W, hrx]
    have hutot : ∑ v : V, (used c A v).card = 3 + (∑ y ∈ Y, (used c A y).card) +
        ((used c A (ws 0)).card + (used c A (ws 1)).card + (used c A (ws 2)).card + (used c A (ws 3)).card + (used c A (ws 4)).card) := by
      rw [← hu, sum_union hd, sum_insert hxY, hsum_W, hux_card]
    have hwk (k : Fin 5) : pop3 (buW m0 m1 m2 k.1) + pOf k ≤ (used c A (ws k)).card := by
      have hp := sub3_pop3_le (buW_le m0 m1 m2 k.1) (hu_le k) (hsub_bu k)
      have hU := hU_inter k; have hF := (hused_F0_split k).1
      have hsp := card_sdiff_add_card_inter (used c A (ws k)) (used c A x); omega
    have h0 : pop3 (buW m0 m1 m2 0) + p0 ≤ (used c A (ws 0)).card := hwk 0
    have h1 : pop3 (buW m0 m1 m2 1) + p1 ≤ (used c A (ws 1)).card := hwk 1
    have h2 : pop3 (buW m0 m1 m2 2) + p2 ≤ (used c A (ws 2)).card := hwk 2
    have h3 : pop3 (buW m0 m1 m2 3) + p3 ≤ (used c A (ws 3)).card := hwk 3
    have h4 : pop3 (buW m0 m1 m2 4) + p4 ≤ (used c A (ws 4)).card := hwk 4
    have r0l : r0 ≤ rdeg M A (ws 0) := hr_le_rdeg 0
    have r1l : r1 ≤ rdeg M A (ws 1) := hr_le_rdeg 1
    have r2l : r2 ≤ rdeg M A (ws 2) := hr_le_rdeg 2
    have r3l : r3 ≤ rdeg M A (ws 3) := hr_le_rdeg 3
    have r4l : r4 ≤ rdeg M A (ws 4) := hr_le_rdeg 4
    have c0 := hcov_split 0; have c1 := hcov_split 1; have c2s := hcov_split 2
    have t0g := htcU0_ge 0; have t1g := htcU0_ge 1; have t2g := htcU0_ge 2
    have tr0 : 3 - pop5 m0 ≤ tOf 0 := (ht_rng 0).1
    have tr1 : 3 - pop5 m1 ≤ tOf 1 := (ht_rng 1).1
    have tr2 : 3 - pop5 m2 ≤ tOf 2 := (ht_rng 2).1
    clear * - h100 hrtot hutot h0 h1 h2 h3 h4 r0l r1l r2l r3l r4l c0 c1 c2s t0g t1g t2g tr0 tr1 tr2 hsum_rdegY hsum_usedY; omega
  -- Instantiate hw_all cleanly right before checkTripleE0_sound + checkLeafE0_sound (zero mega-omega!)
  have w0 := hw_all 0; have w1 := hw_all 1; have w2 := hw_all 2; have w3 := hw_all 3; have w4 := hw_all 4
  have hsp_final :
      let sp0 := 15 + (r0 + 1 + p0 + (r0 - degW ew 0) + p0) + (r1 + 1 + p1 + (r1 - degW ew 1) + p1) +
        (r2 + 1 + p2 + (r2 - degW ew 2) + p2) + (r3 + p3 + (r3 - degW ew 3) + p3) + (r4 + p4 + (r4 - degW ew 4) + p4)
      let exPd :=
        (max (1 + p0 + pop3 (fuOf 0)) (2 * (pop3 u0 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 0) + r0 + qdW m0 m1 m2 0 - 11) - (1 + p0)) +
        (max (1 + p1 + pop3 (fuOf 1)) (2 * (pop3 u1 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 1) + r1 + qdW m0 m1 m2 1 - 11) - (1 + p1)) +
        (max (1 + p2 + pop3 (fuOf 2)) (2 * (pop3 u2 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 2) + r2 + qdW m0 m1 m2 2 - 11) - (1 + p2)) +
        (max (p3 + pop3 (fuOf 3)) (2 * (pop3 u3 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 3) + r3 + 2 + qdW m0 m1 m2 3 - 11) - p3) +
        (max (p4 + pop3 (fuOf 4)) (2 * (pop3 u4 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 4) + r4 + 2 + qdW m0 m1 m2 4 - 11) - p4)
      let sfAY := sumForcedAY (fuOf 0) (fuOf 1) (fuOf 2) (fuOf 3) (fuOf 4) badE
      sp0 + exPd + sfAY + 6 * (Triples M).card ≤ 120 ∧ sp0 + exPd + sfAY ≤ 72 := by
    have hpd_k (k : Fin 5) (hna : max (baW k.1 + pOf k + pop3 (fuOf k)) (2 * (pop3 (uOf k) + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 k.1) + rOf k + 2 * tdLW k.1 + qdW m0 m1 m2 k.1 - 11) ≤ ac A (ws k)) :
        rOf k + max (baW k.1 + pOf k + pop3 (fuOf k)) (2 * (pop3 (uOf k) + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 k.1) + rOf k + 2 * tdLW k.1 + qdW m0 m1 m2 k.1 - 11) ≤ pd M (ws k) :=
      (Nat.add_le_add (hr_le_rdeg k) hna).trans (residual_split hA (ws k)).le
    have a0 : r0 + max (1 + p0 + pop3 (fuOf 0)) (2 * (pop3 u0 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 0) + r0 + qdW m0 m1 m2 0 - 11) ≤ pd M (ws 0) := hpd_k 0 w0.2.2.2.1
    have a1 : r1 + max (1 + p1 + pop3 (fuOf 1)) (2 * (pop3 u1 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 1) + r1 + qdW m0 m1 m2 1 - 11) ≤ pd M (ws 1) := hpd_k 1 w1.2.2.2.1
    have a2 : r2 + max (1 + p2 + pop3 (fuOf 2)) (2 * (pop3 u2 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 2) + r2 + qdW m0 m1 m2 2 - 11) ≤ pd M (ws 2) := hpd_k 2 w2.2.2.2.1
    have a3 : r3 + max (p3 + pop3 (fuOf 3)) (2 * (pop3 u3 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 3) + r3 + 2 + qdW m0 m1 m2 3 - 11) ≤ pd M (ws 3) := by
      have h := hpd_k 3 w3.2.2.2.1; change r3 + max (0 + p3 + pop3 (fuOf 3)) (2 * (pop3 u3 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 3) + r3 + 2 * 1 + qdW m0 m1 m2 3 - 11) ≤ pd M (ws 3) at h; simpa only [Nat.zero_add, Nat.mul_one] using h
    have a4 : r4 + max (p4 + pop3 (fuOf 4)) (2 * (pop3 u4 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 4) + r4 + 2 + qdW m0 m1 m2 4 - 11) ≤ pd M (ws 4) := by
      have h := hpd_k 4 w4.2.2.2.1; change r4 + max (0 + p4 + pop3 (fuOf 4)) (2 * (pop3 u4 + minF0W ew bmask p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 4) + r4 + 2 * 1 + qdW m0 m1 m2 4 - 11) ≤ pd M (ws 4) at h; simpa only [Nat.zero_add, Nat.mul_one] using h
    have hstep : ∀ x0 x1 x2 x3 x4 sf,
        r0 + (1 + p0) ≤ r0 + x0 → r1 + (1 + p1) ≤ r1 + x1 → r2 + (1 + p2) ≤ r2 + x2 →
        r3 + p3 ≤ r3 + x3 → r4 + p4 ≤ r4 + x4 →
        r0 + x0 ≤ pd M (ws 0) → r1 + x1 ≤ pd M (ws 1) → r2 + x2 ≤ pd M (ws 2) →
        r3 + x3 ≤ pd M (ws 3) → r4 + x4 ≤ pd M (ws 4) → sf ≤ AU0_WY.card →
        let sp0 := 15 + (r0 + 1 + p0 + (r0 - degW ew 0) + p0) + (r1 + 1 + p1 + (r1 - degW ew 1) + p1) +
          (r2 + 1 + p2 + (r2 - degW ew 2) + p2) + (r3 + p3 + (r3 - degW ew 3) + p3) + (r4 + p4 + (r4 - degW ew 4) + p4)
        let exPd := (x0 - (1 + p0)) + (x1 - (1 + p1)) + (x2 - (1 + p2)) + (x3 - p3) + (x4 - p4)
        sp0 + exPd + sf + 6 * (Triples M).card ≤ 120 ∧ sp0 + exPd + sf ≤ 72 := by
      intro x0 x1 x2 x3 x4 sf h0 h1 h2 h3 h4 g0 g1 g2 g3 g4 hsf
      have hr1 := hsp_raw.1; have hr2 := hsp_raw.2
      have s0 : (r0 + 1 + p0) + (x0 - (1 + p0)) ≤ pd M (ws 0) := by clear * - h0 g0; omega
      have s1 : (r1 + 1 + p1) + (x1 - (1 + p1)) ≤ pd M (ws 1) := by clear * - h1 g1; omega
      have s2 : (r2 + 1 + p2) + (x2 - (1 + p2)) ≤ pd M (ws 2) := by clear * - h2 g2; omega
      have s3 : (r3 + p3) + (x3 - p3) ≤ pd M (ws 3) := by clear * - h3 g3; omega
      have s4 : (r4 + p4) + (x4 - p4) ≤ pd M (ws 4) := by clear * - h4 g4; omega
      have hPe : P = p0 + p1 + p2 + p3 + p4 := rfl
      rw [hPe] at hr1 hr2
      exact ⟨by clear * - s0 s1 s2 s3 s4 hsf hr1; omega, by clear * - s0 s1 s2 s3 s4 hsf hr2; omega⟩
    exact hstep _ _ _ _ _ _ (Nat.add_le_add_left (le_trans (by clear * -; omega) (le_max_left _ _)) r0)
      (Nat.add_le_add_left (le_trans (by clear * -; omega) (le_max_left _ _)) r1)
      (Nat.add_le_add_left (le_trans (by clear * -; omega) (le_max_left _ _)) r2)
      (Nat.add_le_add_left (le_trans (by clear * -; omega) (le_max_left _ _)) r3)
      (Nat.add_le_add_left (le_trans (by clear * -; omega) (le_max_left _ _)) r4)
      a0 a1 a2 a3 a4 hforced_WY.2.2
  have hneed_k (k : Fin 5) : needYv (fuOf 0) (fuOf 1) (fuOf 2) (fuOf 3) (fuOf 4) badE k.1 ≤ 6 - ((rOf k - degW ew k.1) + pOf k) :=
    (hforced_WY.1 k).trans ((haCap_bounds.1 k).trans (min_le_right _ _))
  have hcov_le6 (j : Fin 3) : (Y.filter fun y => is j ∈ used c A y).card ≤ 6 := hYcard ▸ card_le_card (filter_subset _ _)
  exact a0_e0_finish hSound hDp
    (m0 := m0) (m1 := m1) (m2 := m2) (ew := ew) (forbE := forbE) (badE := badE)
    (p0 := p0) (p1 := p1) (p2 := p2) (p3 := p3) (p4 := p4)
    (r0 := r0) (r1 := r1) (r2 := r2) (r3 := r3) (r4 := r4)
    (bmask := bmask) (csz2 := csz2) (u0 := u0) (u1 := u1) (u2 := u2) (u3 := u3) (u4 := u4)
    (t0 := t0) (t1 := t1) (t2 := t2)
    (R0S_card := R0S.card) (R0S_c2 := ∑ T ∈ R0S, (T.1 ∩ Y).card.choose 2) (M_card := (Triples M).card)
    (AU0_WY_card := AU0_WY.card) (AU0_YY_card := AU0_YY.card)
    (pcWY := pcWY) (pcYY := pcYY)
    (covU0 := fun j => (Y.filter fun y => is j ∈ used c A y).card)
    (tcU0 := fun j => (Y.filter fun y => is j ∈ tc c y).card)
    (pcU0 := fun j => (Y.filter fun y => is j ∈ pc A y).card)
    (uCard := fun k => (used c A (ws k)).card)
    hforbE_def hbadE_def hfalse hew_props.1 hdisj_forb hbm_le7 hcsz_le7 hT12
    (fun k => match k with | ⟨0, _⟩ => hu_le 0 | ⟨1, _⟩ => hu_le 1 | ⟨2, _⟩ => hu_le 2 | ⟨3, _⟩ => hu_le 3 | ⟨4, _⟩ => hu_le 4)
    (fun k => match k with | ⟨0, _⟩ => hsub_bu 0 | ⟨1, _⟩ => hsub_bu 1 | ⟨2, _⟩ => hsub_bu 2 | ⟨3, _⟩ => hsub_bu 3 | ⟨4, _⟩ => hsub_bu 4)
    (fun k => match k with | ⟨0, _⟩ => (hw_all 0).1 | ⟨1, _⟩ => (hw_all 1).1 | ⟨2, _⟩ => (hw_all 2).1 | ⟨3, _⟩ => (hw_all 3).1 | ⟨4, _⟩ => (hw_all 4).1)
    (fun k => match k with | ⟨0, _⟩ => (hw_all 0).2.1 | ⟨1, _⟩ => (hw_all 1).2.1 | ⟨2, _⟩ => (hw_all 2).2.1 | ⟨3, _⟩ => (hw_all 3).2.1 | ⟨4, _⟩ => (hw_all 4).2.1)
    (fun k => match k with | ⟨0, _⟩ => (hw_all 0).2.2.1 | ⟨1, _⟩ => (hw_all 1).2.2.1 | ⟨2, _⟩ => (hw_all 2).2.2.1 | ⟨3, _⟩ => (hw_all 3).2.2.1 | ⟨4, _⟩ => (hw_all 4).2.2.1)
    (fun k => match k with
      | ⟨0, _⟩ => (hw_all 0).2.2.2.1.trans (hw_all 0).2.2.2.2.1
      | ⟨1, _⟩ => (hw_all 1).2.2.2.1.trans (hw_all 1).2.2.2.2.1
      | ⟨2, _⟩ => (hw_all 2).2.2.2.1.trans (hw_all 2).2.2.2.2.1
      | ⟨3, _⟩ => (hw_all 3).2.2.2.1.trans (hw_all 3).2.2.2.2.1
      | ⟨4, _⟩ => (hw_all 4).2.2.2.1.trans (hw_all 4).2.2.2.2.1)
    (fun k => match k with
      | ⟨0, _⟩ => (hw_all 0).2.2.2.2.2.1.trans (hw_all 0).2.2.2.2.2.2.1
      | ⟨1, _⟩ => (hw_all 1).2.2.2.2.2.1.trans (hw_all 1).2.2.2.2.2.2.1
      | ⟨2, _⟩ => (hw_all 2).2.2.2.2.2.1.trans (hw_all 2).2.2.2.2.2.2.1
      | ⟨3, _⟩ => (hw_all 3).2.2.2.2.2.1.trans (hw_all 3).2.2.2.2.2.2.1
      | ⟨4, _⟩ => (hw_all 4).2.2.2.2.2.1.trans (hw_all 4).2.2.2.2.2.2.1)
    (fun k => match k with
      | ⟨0, _⟩ => (hw_all 0).2.2.2.2.2.2.1
      | ⟨1, _⟩ => (hw_all 1).2.2.2.2.2.2.1
      | ⟨2, _⟩ => (hw_all 2).2.2.2.2.2.2.1
      | ⟨3, _⟩ => (hw_all 3).2.2.2.2.2.2.1
      | ⟨4, _⟩ => (hw_all 4).2.2.2.2.2.2.1)
    (fun k => match k with
      | ⟨0, _⟩ => (hw_all 0).2.2.2.2.2.2.2.1
      | ⟨1, _⟩ => (hw_all 1).2.2.2.2.2.2.2.1
      | ⟨2, _⟩ => (hw_all 2).2.2.2.2.2.2.2.1
      | ⟨3, _⟩ => (hw_all 3).2.2.2.2.2.2.2.1
      | ⟨4, _⟩ => (hw_all 4).2.2.2.2.2.2.2.1)
    (fun k => match k with
      | ⟨0, _⟩ => Nat.le_trans (Nat.le_add_right _ _) (hw_all 0).2.2.2.2.2.2.2.2.1
      | ⟨1, _⟩ => Nat.le_trans (Nat.le_add_right _ _) (hw_all 1).2.2.2.2.2.2.2.2.1
      | ⟨2, _⟩ => Nat.le_trans (Nat.le_add_right _ _) (hw_all 2).2.2.2.2.2.2.2.2.1
      | ⟨3, _⟩ => Nat.le_trans (Nat.le_add_right _ _) (hw_all 3).2.2.2.2.2.2.2.2.1
      | ⟨4, _⟩ => Nat.le_trans (Nat.le_add_right _ _) (hw_all 4).2.2.2.2.2.2.2.2.1)
    (fun a b hab hbit => match a, b with
      | ⟨0, _⟩, ⟨0, _⟩ => absurd rfl hab | ⟨1, _⟩, ⟨1, _⟩ => absurd rfl hab | ⟨2, _⟩, ⟨2, _⟩ => absurd rfl hab | ⟨3, _⟩, ⟨3, _⟩ => absurd rfl hab | ⟨4, _⟩, ⟨4, _⟩ => absurd rfl hab
      | ⟨0, _⟩, ⟨1, _⟩ => hedge_W 0 1 hab hbit | ⟨0, _⟩, ⟨2, _⟩ => hedge_W 0 2 hab hbit | ⟨0, _⟩, ⟨3, _⟩ => hedge_W 0 3 hab hbit | ⟨0, _⟩, ⟨4, _⟩ => hedge_W 0 4 hab hbit
      | ⟨1, _⟩, ⟨0, _⟩ => hedge_W 1 0 hab hbit | ⟨1, _⟩, ⟨2, _⟩ => hedge_W 1 2 hab hbit | ⟨1, _⟩, ⟨3, _⟩ => hedge_W 1 3 hab hbit | ⟨1, _⟩, ⟨4, _⟩ => hedge_W 1 4 hab hbit
      | ⟨2, _⟩, ⟨0, _⟩ => hedge_W 2 0 hab hbit | ⟨2, _⟩, ⟨1, _⟩ => hedge_W 2 1 hab hbit | ⟨2, _⟩, ⟨3, _⟩ => hedge_W 2 3 hab hbit | ⟨2, _⟩, ⟨4, _⟩ => hedge_W 2 4 hab hbit
      | ⟨3, _⟩, ⟨0, _⟩ => hedge_W 3 0 hab hbit | ⟨3, _⟩, ⟨1, _⟩ => hedge_W 3 1 hab hbit | ⟨3, _⟩, ⟨2, _⟩ => hedge_W 3 2 hab hbit | ⟨3, _⟩, ⟨4, _⟩ => hedge_W 3 4 hab hbit
      | ⟨4, _⟩, ⟨0, _⟩ => hedge_W 4 0 hab hbit | ⟨4, _⟩, ⟨1, _⟩ => hedge_W 4 1 hab hbit | ⟨4, _⟩, ⟨2, _⟩ => hedge_W 4 2 hab hbit | ⟨4, _⟩, ⟨3, _⟩ => hedge_W 4 3 hab hbit)
    hP_and_tbl hru_raw
    (fun j => match j with | ⟨0, _⟩ => ht_rng 0 | ⟨1, _⟩ => ht_rng 1 | ⟨2, _⟩ => ht_rng 2)
    (fun k => match k with | ⟨0, _⟩ => hneed_k 0 | ⟨1, _⟩ => hneed_k 1 | ⟨2, _⟩ => hneed_k 2 | ⟨3, _⟩ => hneed_k 3 | ⟨4, _⟩ => hneed_k 4)
    hforced_WY.2.1 hforced_WY.2.2 haCap_bounds.2.1 haCap_bounds.2.2
    hreq_le
    (fun j => match j with | ⟨0, _⟩ => htcU0_ge 0 | ⟨1, _⟩ => htcU0_ge 1 | ⟨2, _⟩ => htcU0_ge 2)
    (fun j h => match j with | ⟨0, _⟩ => htcU0_eq_when_csz1 0 h | ⟨1, _⟩ => htcU0_eq_when_csz1 1 h | ⟨2, _⟩ => htcU0_eq_when_csz1 2 h)
    hcov_split hpcU0_eq hcov_le6 hAU0_WY_sum hAU0_YY_sum hhb_raw hc2_mass hsp_final

end E19H4Absorb7Pd9H2_H1

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro hSound hDp hTr L M hL hM c hc hbal hpos hr6 A hA hmin x hrx hac htd hY5
  by_contra hno
  have hG1 : G1 := List.all_eq_true.mpr fun t ht => (by cases hc : checkTripleE0 t.1 t.2.1 t.2.2 with | false => rfl | true => exact absurd ⟨t, Or.inl ht, hc⟩ hno)
  have hG2 : G2 := List.all_eq_true.mpr fun t ht => (by cases hc : checkTripleE0 t.1 t.2.1 t.2.2 with | false => rfl | true => exact absurd ⟨t, Or.inr (Or.inl ht), hc⟩ hno)
  have hG3 : G3 := List.all_eq_true.mpr fun t ht => (by cases hc : checkTripleE0 t.1 t.2.1 t.2.2 with | false => rfl | true => exact absurd ⟨t, Or.inr (Or.inr (Or.inl ht)), hc⟩ hno)
  have hG4 : G4 := List.all_eq_true.mpr fun t ht => (by cases hc : checkTripleE0 t.1 t.2.1 t.2.2 with | false => rfl | true => exact absurd ⟨t, Or.inr (Or.inr (Or.inr ht)), hc⟩ hno)
  exact E19H4Absorb7Pd9H2_H1.a0_e0_main hSound hDp hTr hG1 hG2 hG3 hG4 hL hM hc hbal hpos hr6 hA hmin hrx hac htd hY5
