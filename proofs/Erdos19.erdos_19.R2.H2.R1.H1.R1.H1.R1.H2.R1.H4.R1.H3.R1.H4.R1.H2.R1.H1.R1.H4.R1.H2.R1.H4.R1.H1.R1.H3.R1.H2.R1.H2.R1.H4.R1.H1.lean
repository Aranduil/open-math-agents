import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1

open private c2 b2n pow2 bit minN maxN pop3 pop5 and3 or3 diff3 sub3 and5 or9 disj9 maskToForb9 degW minC2Bal buW td0W tdMinW uYW mfW get13 dpF4_0_1 dpF4_0_2 dpF4_1_1 dpF4_1_2 dpF4_2_1 dpF4_2_2 dpF4_3_1 dpF4_3_2 dpF4_4_1 dpF4_4_2 dpF4_5_1 dpF4_5_2 dpF4_6_1 dpF4_6_2 dpF4 tblF4_0_1 tblF4_0_2 tblF4_1_1 tblF4_1_2 tblF4_2_1 tblF4_2_2 tblF4_3_1 tblF4_3_2 tblF4_4_1 tblF4_4_2 tblF4_5_1 tblF4_5_2 tblF4_6_1 tblF4_6_2 tblF4 b1Lim b2Lim UOpt UOpt.mk UOpt.u UOpt.na UOpt.uMin UOpt.uh UOpt.mt0 UOpt.pt UOpt.miss UOpt.pd UOpt.ru UOpt.nwHi UOpt.mtSlack UOpt.f2 UOpt.f3 UOpt.f4 EOpt EOpt.mk EOpt.p EOpt.r EOpt.nw EOpt.ma EOpt.ba EOpt.minNa EOpt.minPd EOpt.minRu EOpt.minF2 EOpt.minF3 EOpt.minF4 EOpt.maxRy EOpt.maxPt EOpt.maxUh EOpt.maxMt EOpt.uOr EOpt.us SMin5 SMin5.mk SMin5.m0 SMin5.m1 SMin5.m2 SMin5.m3 SMin5.m4 minOpt5Go minOpt5 addSMin5 sup3 buildUs packEOpt tryEOpt buildEOpts anyRange checkC3Ex checkNy5Leaf soloYCnt checkULeaf checkELeaf checkEw checkEwTree checkPair checkPairs B1_1 B1_2 B1_3 B1_4 G1 B2_1 B2_2 B2_3 B2_4 G2 B3_1 B3_2 B3_3 B3_4 G3 B4_1 B4_2 B4_3 B4_4 G4 canon65List allRange dpF4Le99Ok dpF4StepOk tblF4Ok tblF4AntiOk b12LimOk canon65Ok DpNy2Ok
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
open private Ny2DecideSound Ny2DecideSound.mk from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1

namespace SubA0Ny2Decide

private lemma ble_eq_false {a b : Nat} : Nat.ble a b = false ↔ b < a := by
  cases h : Nat.ble a b
  · simp only [true_iff]; by_contra hle; rw [Nat.not_lt] at hle
    exact Bool.false_ne_true (h.symm.trans (Nat.ble_eq.mpr hle))
  · simp only [Bool.true_eq_false, false_iff, Nat.not_lt]; exact Nat.ble_eq.mp h

private lemma blt_eq_false {a b : Nat} : Nat.blt a b = false ↔ b ≤ a := by
  unfold Nat.blt; rw [ble_eq_false]; omega

private lemma minN_eq (a b : Nat) : minN a b = min a b := by
  unfold minN; cases h : Nat.ble a b
  · rw [ble_eq_false] at h; rw [min_eq_right (Nat.le_of_lt h)]; rfl
  · rw [Nat.ble_eq] at h; rw [min_eq_left h]; rfl

private lemma maxN_eq (a b : Nat) : maxN a b = max a b := by
  unfold maxN; cases h : Nat.ble a b
  · rw [ble_eq_false] at h; rw [max_eq_left (Nat.le_of_lt h)]; rfl
  · rw [Nat.ble_eq] at h; rw [max_eq_right h]; rfl

private lemma anyRange_go_eq_true {f : Nat → Bool} :
    ∀ (rem cur x : Nat), cur ≤ x → x ≤ cur + rem → f x = true → anyRange.go f cur rem = true
  | 0, cur, x, h1, h2, hf => by
    have : x = cur := by omega
    subst this; exact hf
  | n + 1, cur, x, h1, h2, hf => by
    unfold anyRange.go
    by_cases heq : x = cur
    · subst heq; simp [hf]
    · split_ifs
      · rfl
      · exact anyRange_go_eq_true n (cur + 1) x (by omega) (by omega) hf

private lemma anyRange_eq_true {lo hi x : Nat} {f : Nat → Bool}
    (h1 : lo ≤ x) (h2 : x ≤ hi) (hf : f x = true) : anyRange lo hi f = true := by
  unfold anyRange
  have hnb : Nat.blt hi lo = false := by rw [blt_eq_false]; omega
  rw [hnb]
  exact anyRange_go_eq_true (hi - lo) lo x h1 (by omega) hf

private lemma allRange_spec {lo hi x : Nat} {f : Nat → Bool}
    (hall : allRange lo hi f = true) (h1 : lo ≤ x) (h2 : x ≤ hi) : f x = true := by
  by_contra h
  have hf : (!f x) = true := by cases hf' : f x <;> simp_all
  have hany := anyRange_eq_true (f := fun y => !f y) h1 h2 hf
  unfold allRange at hall; rw [hany] at hall; exact Bool.false_ne_true hall

-- DpNy2Ok consequences
private lemma dpF4_le_99 (hDp : DpNy2Ok) {yHi csz3 t sy sk : Nat}
    (hyHi : yHi ≤ 6) (hcsz : 1 ≤ csz3 ∧ csz3 ≤ 2) (ht : t ≤ 4)
    (hsy : sy ≤ 24) (hsk : sk ≤ 12) :
    dpF4 yHi csz3 t sy sk ≤ 99 := by
  have hle : dpF4Le99Ok = true := (Bool.and_eq_true _ _).mp hDp.1 |>.1
  have h0 := allRange_spec hle (Nat.zero_le yHi) hyHi
  have h1 := allRange_spec h0 hcsz.1 hcsz.2
  have h2 := allRange_spec h1 (Nat.zero_le t) ht
  have h3 := allRange_spec h2 (Nat.zero_le sy) hsy
  have h4 := allRange_spec h3 (Nat.zero_le sk) hsk
  exact Nat.ble_eq.mp h4

private lemma dpF4_step (hDp : DpNy2Ok) {yHi csz3 t sy sk yT k : Nat}
    (hyHi : yHi ≤ 6) (hcsz : 1 ≤ csz3 ∧ csz3 ≤ 2) (ht : t ≤ 3)
    (hsy : sy ≤ 24) (hsk : sk ≤ 12) (hyT : yT ≤ yHi) (hk : 1 ≤ k ∧ k ≤ csz3 + 1)
    (hsy' : sy + yT ≤ 24) (hsk' : sk + k ≤ 12) (h11 : 3 * k + (6 - yT) ≤ 11) (h4k : yT ≤ 4 * k) :
    dpF4 yHi csz3 (t + 1) (sy + yT) (sk + k) ≤ dpF4 yHi csz3 t sy sk + minC2Bal k yT := by
  by_cases h99 : 99 ≤ dpF4 yHi csz3 t sy sk
  · have hnext := dpF4_le_99 hDp hyHi hcsz (t := t + 1) (sy := sy + yT) (sk := sk + k) (by omega) hsy' hsk'
    omega
  · have hst := (Bool.and_eq_true _ _).mp hDp.1 |>.2
    have h0 := allRange_spec hst (Nat.zero_le yHi) hyHi
    have h1 := allRange_spec h0 hcsz.1 hcsz.2
    have h2 := allRange_spec h1 (Nat.zero_le t) ht
    have h3 := allRange_spec h2 (Nat.zero_le sy) hsy
    have h4 := allRange_spec h3 (Nat.zero_le sk) hsk
    dsimp only at h4
    rw [show Nat.ble 99 (dpF4 yHi csz3 t sy sk) = false by rw [ble_eq_false]; omega] at h4
    have h5 := allRange_spec h4 (Nat.zero_le yT) hyT
    rw [show Nat.blt 24 (sy + yT) = false by rw [blt_eq_false]; omega] at h5
    have h6 := allRange_spec h5 hk.1 hk.2
    have hcond : (Nat.blt 12 (sk + k) || Nat.blt 11 (3 * k + (6 - yT)) || Nat.blt (4 * k) yT) = false := by
      simp only [Bool.or_eq_false_iff, blt_eq_false]; omega
    rw [hcond] at h6; try dsimp only at h6
    exact Nat.ble_eq.mp h6

private lemma tblF4_anti (hDp : DpNy2Ok) {y1 y2 csz3 totY R1 R2 : Nat}
    (hy12 : y1 ≤ y2) (hy2 : y2 ≤ 6) (hcsz : 1 ≤ csz3 ∧ csz3 ≤ 2) (htotY : totY ≤ 24)
    (hR12 : R1 ≤ R2) (hR2 : R2 ≤ 12) :
    tblF4 y2 csz3 totY R2 ≤ tblF4 y1 csz3 totY R1 := by
  have hanti := (Bool.and_eq_true _ _).mp hDp.2.2.1
  have hy_mono : ∀ y, y1 ≤ y → y ≤ 6 → tblF4 y csz3 totY R1 ≤ tblF4 y1 csz3 totY R1 := by
    intro y hy1 hy6
    induction y, hy1 using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      have hs0 := allRange_spec hanti.1 (Nat.zero_le k) (by omega)
      have hs1 := allRange_spec hs0 hcsz.1 hcsz.2
      have hs2 := allRange_spec hs1 (Nat.zero_le totY) htotY
      have hs3 := allRange_spec hs2 (Nat.zero_le R1) (by omega)
      exact (Nat.ble_eq.mp hs3).trans (ih (by omega))
  have hR_mono : ∀ R, R1 ≤ R → R ≤ 12 → tblF4 y2 csz3 totY R ≤ tblF4 y2 csz3 totY R1 := by
    intro R hR1 hR12'
    induction R, hR1 using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      have hs0 := allRange_spec hanti.2 (Nat.zero_le y2) hy2
      have hs1 := allRange_spec hs0 hcsz.1 hcsz.2
      have hs2 := allRange_spec hs1 (Nat.zero_le totY) htotY
      have hs3 := allRange_spec hs2 (Nat.zero_le k) (by omega)
      exact (Nat.ble_eq.mp hs3).trans (ih (by omega))
  exact (hR_mono R2 hR12 hR2).trans (hy_mono y2 hy12 hy2)

private lemma tblF4_le_dp (hDp : DpNy2Ok) {yHi csz3 totY Rmax R : Nat}
    (hyHi : yHi ≤ 6) (hcsz : 1 ≤ csz3 ∧ csz3 ≤ 2) (htotY : totY ≤ 24)
    (hRmax : Rmax ≤ 12) (hR : R ≤ Rmax) :
    tblF4 yHi csz3 totY Rmax ≤ dpF4 yHi csz3 4 totY R := by
  have h0 := allRange_spec hDp.2.1 (Nat.zero_le yHi) hyHi
  have h1 := allRange_spec h0 hcsz.1 hcsz.2
  have h2 := allRange_spec h1 (Nat.zero_le totY) htotY
  have h3 := allRange_spec h2 (Nat.zero_le R) (hR.trans hRmax)
  exact (tblF4_anti hDp le_rfl hyHi hcsz htotY hR hRmax).trans (Nat.ble_eq.mp h3)

private lemma b12_le (hDp : DpNy2Ok) {csz3 c2B P eAY pdA : Nat}
    (hcsz : 1 ≤ csz3 ∧ csz3 ≤ 2) (hc2B : c2B ≤ 6) (hP : P ≤ 16)
    (heAY : 1 ≤ eAY ∧ eAY ≤ 15) (h24 : P + 2 * eAY ≤ 24)
    (hpdA : pdA ≤ 72) (hsp : 15 + pdA + 2 * eAY ≤ 72)
    (hRm : 4 ≤ minN (minN 13 ((126 - (15 + pdA + 2 * eAY)) / 6) - 3 - (csz3 - 1)) (4 * (csz3 + 1)))
    (h15 : c2B + tblF4 6 csz3 (24 - P - 2 * eAY) (minN (minN 13 ((126 - (15 + pdA + 2 * eAY)) / 6) - 3 - (csz3 - 1)) (4 * (csz3 + 1))) + eAY ≤ 15) :
    pdA + (20 - P) ≤ b1Lim csz3 c2B ∧ pdA + 2 * (20 - P) ≤ b2Lim csz3 c2B := by
  set mT := minN 13 ((126 - (15 + pdA + 2 * eAY)) / 6)
  have hmT_eq : mT = min 13 ((126 - (15 + pdA + 2 * eAY)) / 6) := minN_eq _ _
  have hmT_rng : 9 ≤ mT ∧ mT ≤ 13 := by omega
  have h111 : 6 * mT + 2 * eAY ≤ 111 := by omega
  have hpdLe : pdA ≤ 111 - 6 * mT - 2 * eAY := by omega
  have h0 := allRange_spec hDp.2.2.2.1 hcsz.1 hcsz.2
  have h1 := allRange_spec h0 (Nat.zero_le c2B) hc2B
  have h2 := allRange_spec h1 (Nat.zero_le P) hP
  have h3 := allRange_spec h2 heAY.1 (by omega)
  dsimp only at h3
  rw [show Nat.blt 24 (P + 2 * eAY) = false by rw [blt_eq_false]; omega] at h3
  have h4 := allRange_spec h3 hmT_rng.1 hmT_rng.2
  rw [show Nat.blt 111 (6 * mT + 2 * eAY) = false by rw [blt_eq_false]; omega] at h4
  rw [show Nat.blt (minN (mT - 3 - (csz3 - 1)) (4 * (csz3 + 1))) 4 = false by rw [blt_eq_false]; exact hRm] at h4
  rw [show Nat.blt 15 (c2B + tblF4 6 csz3 (24 - P - 2 * eAY) (minN (mT - 3 - (csz3 - 1)) (4 * (csz3 + 1))) + eAY) = false by rw [blt_eq_false]; exact h15] at h4
  simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, Nat.ble_eq] at h4
  omega

private lemma dpF4_sum4 (hDp : DpNy2Ok) {yHi csz3 : Nat}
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
      minC2Bal k0 y0 + minC2Bal k1 y1 + minC2Bal k2 y2 + minC2Bal k3 y3 := by
  have hs1 := dpF4_step hDp hyHi hcsz (t := 0) (sy := 0) (sk := 0) (by omega) (by omega) (by omega) hy0 hk0 (by omega) (by omega) h11_0 h4_0
  have hs2 := dpF4_step hDp hyHi hcsz (t := 1) (sy := y0) (sk := k0) (by omega) (by omega) (by omega) hy1 hk1 (by omega) (by omega) h11_1 h4_1
  have hs3 := dpF4_step hDp hyHi hcsz (t := 2) (sy := y0 + y1) (sk := k0 + k1) (by omega) (by omega) (by omega) hy2 hk2 (by omega) (by omega) h11_2 h4_2
  have hs4 := dpF4_step hDp hyHi hcsz (t := 3) (sy := y0 + y1 + y2) (sk := k0 + k1 + k2) (by omega) (by omega) (by omega) hy3 hk3 (by omega) (by omega) h11_3 h4_3
  have hbase : dpF4 yHi csz3 0 0 0 = 0 := by unfold dpF4; rfl
  simp only [Nat.zero_add, hbase] at hs1 hs2 hs3 hs4
  change dpF4 yHi csz3 1 y0 k0 ≤ minC2Bal k0 y0 at hs1
  change dpF4 yHi csz3 2 (y0 + y1) (k0 + k1) ≤ dpF4 yHi csz3 1 y0 k0 + minC2Bal k1 y1 at hs2
  change dpF4 yHi csz3 3 (y0 + y1 + y2) (k0 + k1 + k2) ≤ dpF4 yHi csz3 2 (y0 + y1) (k0 + k1) + minC2Bal k2 y2 at hs3
  change dpF4 yHi csz3 4 (y0 + y1 + y2 + y3) (k0 + k1 + k2 + k3) ≤ dpF4 yHi csz3 3 (y0 + y1 + y2) (k0 + k1 + k2) + minC2Bal k3 y3 at hs4
  omega

private lemma mem_sup3 {bu u : Nat} (hbu : bu < 8) (hu : u < 8) (hsub : sub3 bu u = true) :
    u ∈ sup3 bu := by
  have hd : ∀ a b : Fin 8, sub3 a.1 b.1 = true → b.1 ∈ sup3 a.1 := by decide
  exact hd ⟨bu, hbu⟩ ⟨u, hu⟩ hsub

private lemma buildUs_go_mem {w csz3 ew_w ba maxF4 bu td0 uY cap p r : Nat}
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
      buildUs.go w csz3 ew_w ba maxF4 bu td0 uY cap p r nw ma mfF4 us acc := by
  induction us generalizing acc with
  | nil => cases hu
  | cons x xs ih =>
    have hsub_acc : ∀ (l : List Nat) (a : List UOpt) (y : UOpt), y ∈ a →
        y ∈ buildUs.go w csz3 ew_w ba maxF4 bu td0 uY cap p r (r - ew_w) (cap - r) (mfW w p) l a := by
      intro l; induction l with
      | nil => intro a y hy; exact hy
      | cons z zs ihz =>
        intro a y hy; unfold buildUs.go; apply ihz
        dsimp only; split_ifs <;> first | exact hy | exact List.mem_cons_of_mem _ hy
    rcases List.mem_cons.mp hu with rfl | hxs
    · unfold buildUs.go; dsimp only
      rw [show Nat.blt (cap - r) _ = false by rw [blt_eq_false]; exact hna]
      rw [show Nat.blt (minN 7 _) (pop3 u + mfW w p) = false by rw [blt_eq_false]; exact huh]
      have hp0_f : (p == 0 && Nat.blt (minN 6 (minN (cap - ba - (if csz3 == 1 && bit (diff3 u bu) 2 then 1 else 0)) ((11 + cap - 2 * (pop3 u + mfW w p)) / 2))) ew_w) = false := by
        by_cases h : p = 0
        · have h' := hp0 h; subst h; simp only [beq_self_eq_true, Bool.true_and, blt_eq_false]; exact h'
        · simp [h]
      rw [hp0_f]
      exact hsub_acc xs _ _ (List.mem_cons_self ..)
    · unfold buildUs.go; exact ih hxs

private lemma packEOpt_spec {p r nw ma ba : Nat} {us : List UOpt} {u : UOpt} (hu : u ∈ us) :
    ∃ eo : EOpt, packEOpt p r nw ma ba us = some eo ∧
      (EOpt.p eo) = p ∧ (EOpt.r eo) = r ∧ (EOpt.nw eo) = nw ∧ (EOpt.ma eo) = ma ∧ (EOpt.ba eo) = ba ∧ (EOpt.us eo) = us ∧
      (EOpt.minNa eo) ≤ (UOpt.na u) ∧ (EOpt.minPd eo) ≤ (UOpt.pd u) ∧ (EOpt.minRu eo) ≤ (UOpt.ru u) ∧
      (EOpt.minF2 eo) ≤ (UOpt.f2 u) ∧ (EOpt.minF3 eo) ≤ (UOpt.f3 u) ∧ (EOpt.minF4 eo) ≤ (UOpt.f4 u) ∧
      (if Nat.ble 2 (pop3 (UOpt.u u)) then (UOpt.nwHi u) else 0) ≤ (EOpt.maxRy eo) ∧
      (UOpt.pt u) ≤ (EOpt.maxPt eo) ∧ (UOpt.uh u) ≤ (EOpt.maxUh eo) ∧ (UOpt.mt0 u) ≤ (EOpt.maxMt eo) ∧
      sub3 (UOpt.u u) (EOpt.uOr eo) = true := by
  have hagg : ∀ (l : List UOpt) (st : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat),
      let res := packEOpt.agg l st
      (res.1 ≤ st.1 ∧ res.2.1 ≤ st.2.1 ∧ res.2.2.1 ≤ st.2.2.1 ∧ res.2.2.2.1 ≤ st.2.2.2.1 ∧
       res.2.2.2.2.1 ≤ st.2.2.2.2.1 ∧ res.2.2.2.2.2.1 ≤ st.2.2.2.2.2.1 ∧
       st.2.2.2.2.2.2.1 ≤ res.2.2.2.2.2.2.1 ∧ st.2.2.2.2.2.2.2.1 ≤ res.2.2.2.2.2.2.2.1 ∧
       st.2.2.2.2.2.2.2.2.1 ≤ res.2.2.2.2.2.2.2.2.1 ∧ st.2.2.2.2.2.2.2.2.2.1 ≤ res.2.2.2.2.2.2.2.2.2.1 ∧
       sub3 st.2.2.2.2.2.2.2.2.2.2 res.2.2.2.2.2.2.2.2.2.2 = true) ∧
      (u ∈ l →
       res.1 ≤ (UOpt.na u) ∧ res.2.1 ≤ (UOpt.pd u) ∧ res.2.2.1 ≤ (UOpt.ru u) ∧ res.2.2.2.1 ≤ (UOpt.f2 u) ∧
       res.2.2.2.2.1 ≤ (UOpt.f3 u) ∧ res.2.2.2.2.2.1 ≤ (UOpt.f4 u) ∧
       (if Nat.ble 2 (pop3 (UOpt.u u)) then (UOpt.nwHi u) else 0) ≤ res.2.2.2.2.2.2.1 ∧
       (UOpt.pt u) ≤ res.2.2.2.2.2.2.2.1 ∧ (UOpt.uh u) ≤ res.2.2.2.2.2.2.2.2.1 ∧ (UOpt.mt0 u) ≤ res.2.2.2.2.2.2.2.2.2.1 ∧
       sub3 (UOpt.u u) res.2.2.2.2.2.2.2.2.2.2 = true) := by
    have hsub3_or : ∀ a b : Nat, sub3 a (or3 a b) = true ∧ sub3 b (or3 a b) = true := by
      intro a b; unfold sub3 or3
      have hb : ∀ x y z : Bool, bit (b2n x + b2n y * 2 + b2n z * 4) 0 = x ∧
          bit (b2n x + b2n y * 2 + b2n z * 4) 1 = y ∧ bit (b2n x + b2n y * 2 + b2n z * 4) 2 = z := by decide
      have h := hb (bit a 0 || bit b 0) (bit a 1 || bit b 1) (bit a 2 || bit b 2)
      rw [h.1, h.2.1, h.2.2]
      cases bit a 0 <;> cases bit a 1 <;> cases bit a 2 <;> cases bit b 0 <;> cases bit b 1 <;> cases bit b 2 <;> decide
    have hsub3_tr : ∀ a b c : Nat, sub3 a b = true → sub3 b c = true → sub3 a c = true := by
      intro a b c h1 h2; unfold sub3 at *
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h1 h2 ⊢
      rcases h1 with ⟨⟨h10, h11⟩, h12⟩; rcases h2 with ⟨⟨h20, h21⟩, h22⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rcases h10 with h | h; exact Or.inl h; rw [h] at h20; exact Or.inr (h20.resolve_left (by decide))
      · rcases h11 with h | h; exact Or.inl h; rw [h] at h21; exact Or.inr (h21.resolve_left (by decide))
      · rcases h12 with h | h; exact Or.inl h; rw [h] at h22; exact Or.inr (h22.resolve_left (by decide))
    intro l; induction l with
    | nil =>
      intro st; dsimp only [packEOpt.agg]
      refine ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, ?_⟩, fun h => by cases h⟩
      unfold sub3; cases bit st.2.2.2.2.2.2.2.2.2.2 0 <;> cases bit st.2.2.2.2.2.2.2.2.2.2 1 <;> cases bit st.2.2.2.2.2.2.2.2.2.2 2 <;> decide
    | cons x xs ih =>
      intro st; unfold packEOpt.agg
      have hst := ih (minN st.1 (UOpt.na x), minN st.2.1 (UOpt.pd x), minN st.2.2.1 (UOpt.ru x), minN st.2.2.2.1 (UOpt.f2 x),
        minN st.2.2.2.2.1 (UOpt.f3 x), minN st.2.2.2.2.2.1 (UOpt.f4 x),
        maxN st.2.2.2.2.2.2.1 (if Nat.ble 2 (pop3 (UOpt.u x)) then (UOpt.nwHi x) else 0),
        maxN st.2.2.2.2.2.2.2.1 (UOpt.pt x), maxN st.2.2.2.2.2.2.2.2.1 (UOpt.uh x),
        maxN st.2.2.2.2.2.2.2.2.2.1 (UOpt.mt0 x), or3 st.2.2.2.2.2.2.2.2.2.2 (UOpt.u x))
      dsimp only at hst
      have minN_l : ∀ a b, minN a b ≤ a := fun a b => by rw [minN_eq]; exact min_le_left a b
      have minN_r : ∀ a b, minN a b ≤ b := fun a b => by rw [minN_eq]; exact min_le_right a b
      have maxN_l : ∀ a b, a ≤ maxN a b := fun a b => by rw [maxN_eq]; exact le_max_left a b
      have maxN_r : ∀ a b, b ≤ maxN a b := fun a b => by rw [maxN_eq]; exact le_max_right a b
      have hor := hsub3_or st.2.2.2.2.2.2.2.2.2.2 (UOpt.u x)
      refine ⟨⟨hst.1.1.trans (minN_l _ _), hst.1.2.1.trans (minN_l _ _), hst.1.2.2.1.trans (minN_l _ _),
        hst.1.2.2.2.1.trans (minN_l _ _), hst.1.2.2.2.2.1.trans (minN_l _ _), hst.1.2.2.2.2.2.1.trans (minN_l _ _),
        (maxN_l _ _).trans hst.1.2.2.2.2.2.2.1, (maxN_l _ _).trans hst.1.2.2.2.2.2.2.2.1,
        (maxN_l _ _).trans hst.1.2.2.2.2.2.2.2.2.1, (maxN_l _ _).trans hst.1.2.2.2.2.2.2.2.2.2.1,
        hsub3_tr _ _ _ hor.1 hst.1.2.2.2.2.2.2.2.2.2.2⟩, fun hmem => ?_⟩
      rcases List.mem_cons.mp hmem with rfl | hxs
      · exact ⟨hst.1.1.trans (minN_r _ _), hst.1.2.1.trans (minN_r _ _), hst.1.2.2.1.trans (minN_r _ _),
          hst.1.2.2.2.1.trans (minN_r _ _), hst.1.2.2.2.2.1.trans (minN_r _ _), hst.1.2.2.2.2.2.1.trans (minN_r _ _),
          (maxN_r _ _).trans hst.1.2.2.2.2.2.2.1, (maxN_r _ _).trans hst.1.2.2.2.2.2.2.2.1,
          (maxN_r _ _).trans hst.1.2.2.2.2.2.2.2.2.1, (maxN_r _ _).trans hst.1.2.2.2.2.2.2.2.2.2.1,
          hsub3_tr _ _ _ hor.2 hst.1.2.2.2.2.2.2.2.2.2.2⟩
      · exact hst.2 hxs
  cases us with
  | nil => cases hu
  | cons x xs =>
    unfold packEOpt; dsimp only
    have h := (hagg (x :: xs) (99, 999, 999, 999, 999, 999, 0, 0, 0, 0, 0)).2 hu
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩

private lemma minOpt5_le {xs : List EOpt} {o : EOpt} (ho : o ∈ xs) :
    (SMin5.m0 (minOpt5 xs)) ≤ (EOpt.minPd o) ∧ (SMin5.m1 (minOpt5 xs)) ≤ (EOpt.minRu o) ∧
    (SMin5.m2 (minOpt5 xs)) ≤ (EOpt.minF2 o) ∧ (SMin5.m3 (minOpt5 xs)) ≤ (EOpt.minF3 o) ∧ (SMin5.m4 (minOpt5 xs)) ≤ (EOpt.minF4 o) := by
  have hgo : ∀ (l : List EOpt) (a : SMin5),
      let r := minOpt5Go l a
      ((SMin5.m0 r) ≤ (SMin5.m0 a) ∧ (SMin5.m1 r) ≤ (SMin5.m1 a) ∧ (SMin5.m2 r) ≤ (SMin5.m2 a) ∧ (SMin5.m3 r) ≤ (SMin5.m3 a) ∧ (SMin5.m4 r) ≤ (SMin5.m4 a)) ∧
      (o ∈ l → (SMin5.m0 r) ≤ (EOpt.minPd o) ∧ (SMin5.m1 r) ≤ (EOpt.minRu o) ∧ (SMin5.m2 r) ≤ (EOpt.minF2 o) ∧ (SMin5.m3 r) ≤ (EOpt.minF3 o) ∧ (SMin5.m4 r) ≤ (EOpt.minF4 o)) := by
    intro l; induction l with
    | nil => intro a; exact ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩, fun h => by cases h⟩
    | cons x xs ih =>
      intro a; unfold minOpt5Go
      have h := ih (SMin5.mk (minN (SMin5.m0 a) (EOpt.minPd x)) (minN (SMin5.m1 a) (EOpt.minRu x)) (minN (SMin5.m2 a) (EOpt.minF2 x)) (minN (SMin5.m3 a) (EOpt.minF3 x)) (minN (SMin5.m4 a) (EOpt.minF4 x)))
      dsimp only at h
      have minN_l : ∀ u v, minN u v ≤ u := fun u v => by rw [minN_eq]; exact min_le_left u v
      have minN_r : ∀ u v, minN u v ≤ v := fun u v => by rw [minN_eq]; exact min_le_right u v
      refine ⟨⟨h.1.1.trans (minN_l _ _), h.1.2.1.trans (minN_l _ _), h.1.2.2.1.trans (minN_l _ _),
        h.1.2.2.2.1.trans (minN_l _ _), h.1.2.2.2.2.trans (minN_l _ _)⟩, fun hm => ?_⟩
      rcases List.mem_cons.mp hm with rfl | hxs
      · exact ⟨h.1.1.trans (minN_r _ _), h.1.2.1.trans (minN_r _ _), h.1.2.2.1.trans (minN_r _ _),
          h.1.2.2.2.1.trans (minN_r _ _), h.1.2.2.2.2.trans (minN_r _ _)⟩
      · exact h.2 hxs
  exact (hgo xs (SMin5.mk 999 999 999 999 999)).2 ho

private lemma pow2_eq_two_pow (k : Nat) : pow2 k = 2 ^ k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | n + 10 => rfl

private lemma bit_lt_512_eq {a b : Nat} (ha : a < 512) (hb : b < 512)
    (h : ∀ i < 9, bit a i = bit b i) : a = b := by
  have hm : ∀ i < 9, (a / pow2 i) % 2 = (b / pow2 i) % 2 := fun i hi => by
    have := h i hi; unfold bit at this
    cases h1 : ((a / pow2 i) % 2 == 1) <;> cases h2 : ((b / pow2 i) % 2 == 1) <;> simp_all <;> omega
  have h0 := hm 0 (by omega); have h1 := hm 1 (by omega); have h2 := hm 2 (by omega)
  have h3 := hm 3 (by omega); have h4 := hm 4 (by omega); have h5 := hm 5 (by omega)
  have h6 := hm 6 (by omega); have h7 := hm 7 (by omega); have h8 := hm 8 (by omega)
  simp only [pow2] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  omega

private lemma bit_add_pow2_lt9 {acc k i : Nat} (hk : k < 9) (hi : i < 9) (_hacc : acc < 512)
    (hzero : bit acc k = false) :
    bit (acc + pow2 k) i = if i == k then true else bit acc i := by
  have hz : (acc / 2 ^ k) % 2 = 0 := by
    unfold bit at hzero; rw [pow2_eq_two_pow] at hzero
    simp only [beq_eq_false_iff_ne] at hzero; omega
  by_cases hik : i = k
  · subst hik; rw [beq_self_eq_true, if_pos rfl]
    unfold bit; rw [pow2_eq_two_pow, Nat.add_div_right _ (by positivity)]
    simp only [beq_iff_eq]; omega
  · rw [if_neg (by simp [hik])]
    unfold bit; rw [pow2_eq_two_pow, pow2_eq_two_pow]
    rcases lt_or_gt_of_ne hik with hilt | hklt
    · have hmul : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by
        rw [← Nat.pow_succ', ← pow_add]; congr 1; omega
      rw [hmul, mul_comm (2 ^ i), Nat.add_mul_div_right _ _ (by positivity)]
      have hmod : (acc / 2 ^ i + 2 * 2 ^ (k - i - 1)) % 2 = (acc / 2 ^ i) % 2 := by omega
      rw [hmod]
    · have hdiv : (acc + 2 ^ k) / 2 ^ i = acc / 2 ^ i := by
        have h1 : 2 ^ i = 2 ^ k * (2 * 2 ^ (i - k - 1)) := by
          rw [← Nat.pow_succ', ← pow_add]; congr 1; omega
        have hrem : acc % 2 ^ i + 2 ^ k < 2 ^ i := by
          have hq : acc = 2 ^ i * (acc / 2 ^ i) + acc % 2 ^ i := (Nat.div_add_mod acc (2 ^ i)).symm
          have hrk : (acc % 2 ^ i / 2 ^ k) % 2 = 0 := by
            have hdivk : acc / 2 ^ k = (2 * 2 ^ (i - k - 1)) * (acc / 2 ^ i) + (acc % 2 ^ i) / 2 ^ k := by
              have hposk : 0 < 2 ^ k := Nat.two_pow_pos k
              rw [show acc / 2 ^ k = (2 ^ k * ((2 * 2 ^ (i - k - 1)) * (acc / 2 ^ i)) + acc % 2 ^ i) / 2 ^ k by
                congr 1; rw [← mul_assoc, ← h1]; exact hq, Nat.mul_add_div hposk]
            rw [mul_assoc] at hdivk; omega
          have hq2 := Nat.div_add_mod (acc % 2 ^ i) (2 ^ k)
          have hlt2 : acc % 2 ^ i < 2 ^ i := Nat.mod_lt _ (by positivity)
          have hdiv_lt : (acc % 2 ^ i) / 2 ^ k < 2 * 2 ^ (i - k - 1) := by
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), mul_comm, ← h1]; exact hlt2
          have hdiv_le : (acc % 2 ^ i) / 2 ^ k + 1 < 2 * 2 ^ (i - k - 1) := by omega
          have hle_mul : 2 ^ k * ((acc % 2 ^ i) / 2 ^ k + 1) ≤ 2 ^ k * (2 * 2 ^ (i - k - 1) - 1) :=
            Nat.mul_le_mul_left _ (by omega)
          have hmod_lt : (acc % 2 ^ i) % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
          have hsub_mul : 2 ^ k * (2 * 2 ^ (i - k - 1) - 1) + 2 ^ k = 2 ^ i := by
            rw [h1, Nat.mul_sub, Nat.mul_one, Nat.sub_add_cancel]
            exact Nat.le_mul_of_pos_right _ (by positivity)
          linarith
        have hq := (Nat.div_add_mod acc (2 ^ i)).symm
        conv_lhs => rw [hq, add_assoc, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrem, Nat.add_zero]
      rw [hdiv]

private lemma checkEwTree_sound {m1 m2 csz3 forbE ew : Nat} (hew_lt : ew < 512) :
    ∀ (k : Nat) (hk : k ≤ 9) (acc : Nat) (hacc : acc < 512),
      (∀ i < k, bit acc i = false) →
      (∀ i < k, bit ew i = true → bit forbE i = false) →
      (∀ i, k ≤ i → i < 9 → bit ew i = bit acc i) →
      checkEw m1 m2 csz3 ew = true →
      checkEwTree m1 m2 csz3 forbE k acc = true := by
  intro k; induction k with
  | zero =>
    intro _ acc hacc _ _ hbits hew
    have heq : ew = acc := bit_lt_512_eq hew_lt hacc fun i hi => hbits i (Nat.zero_le _) hi
    rw [← heq]; exact hew
  | succ k ih =>
    intro hk acc hacc hzero hdisj hbits hew
    unfold checkEwTree
    have hzk : bit acc k = false := hzero k (by omega)
    split_ifs with hfb
    · exact ih (by omega) acc hacc (fun i hi => hzero i (by omega)) (fun i hi => hdisj i (by omega))
        (fun i hi1 hi2 => by
          by_cases hik : i = k
          · subst hik
            cases he : bit ew i
            · rw [hzk]
            · exact absurd (hdisj i (by omega) he) (by rw [hfb]; decide)
          · exact hbits i (by omega) hi2) hew
    · cases hek : bit ew k
      · rw [ih (by omega) acc hacc (fun i hi => hzero i (by omega)) (fun i hi => hdisj i (by omega))
          (fun i hi1 hi2 => by
            by_cases hik : i = k
            · subst hik; rw [hek, hzk]
            · exact hbits i (by omega) hi2) hew]; rfl
      · have hadd_lt : acc + pow2 k < 512 := by
          unfold bit at hzk; simp only [beq_eq_false_iff_ne] at hzk
          have hk9 : k < 9 := by omega
          interval_cases k <;> simp only [pow2] at hzk ⊢ <;> omega
        rw [ih (by omega) (acc + pow2 k) hadd_lt
          (fun i hi => by rw [bit_add_pow2_lt9 (by omega) (by omega) hacc hzk, if_neg (by simp; omega)]; exact hzero i (by omega))
          (fun i hi => hdisj i (by omega))
          (fun i hi1 hi2 => by
            rw [bit_add_pow2_lt9 (by omega) hi2 hacc hzk]
            by_cases hik : i = k
            · subst hik; simp [hek]
            · rw [if_neg (by simp [hik])]; exact hbits i (by omega) hi2) hew]
        simp

private lemma checkEwTree_false_of_pair {m1 m2 csz3 ew : Nat}
    (hp : checkPair m1 m2 = false) (hcsz : csz3 = 1 ∨ csz3 = 2)
    (hew_lt : ew < 512) (hdisj : disj9 ew (or9 (maskToForb9 m1) (maskToForb9 m2)) = true) :
    checkEw m1 m2 csz3 ew = false := by
  unfold checkPair at hp; dsimp only at hp
  simp only [Bool.or_eq_false_iff] at hp
  have htree : checkEwTree m1 m2 csz3 (or9 (maskToForb9 m1) (maskToForb9 m2)) 9 0 = false := by
    rcases hcsz with rfl | rfl; exact hp.1; exact hp.2
  by_contra h
  have ht : checkEw m1 m2 csz3 ew = true := by cases hx : checkEw m1 m2 csz3 ew <;> simp_all
  have h0b : ∀ i < 9, bit 0 i = false := by
    have hd : ∀ i : Fin 9, bit 0 i.1 = false := by decide
    intro i hi; exact hd ⟨i, hi⟩
  have hdj : ∀ i < 9, bit ew i = true → bit (or9 (maskToForb9 m1) (maskToForb9 m2)) i = false := by
    unfold disj9 at hdisj; simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at hdisj
    intro i hi hewi
    have h0 := hdisj.1.1.1.1.1.1.1.1; have h1 := hdisj.1.1.1.1.1.1.1.2; have h2 := hdisj.1.1.1.1.1.1.2
    have h3 := hdisj.1.1.1.1.1.2; have h4 := hdisj.1.1.1.1.2; have h5 := hdisj.1.1.1.2
    have h6 := hdisj.1.1.2; have h7 := hdisj.1.2; have h8 := hdisj.2
    interval_cases i <;> simp_all
  have htr := checkEwTree_sound hew_lt 9 le_rfl 0 (by omega) h0b hdj (fun i hi1 hi2 => by omega) ht
  rw [htree] at htr; exact Bool.false_ne_true htr

private lemma checkPairs_mem_false {ps : List (Nat × Nat)} {a b : Nat}
    (hf : checkPairs ps = false) (hm : (a, b) ∈ ps) : checkPair a b = false := by
  unfold checkPairs at hf
  rw [List.any_eq_false] at hf
  exact Bool.eq_false_iff.mpr (hf (a, b) hm)

private lemma canon_checkPair (hDp : DpNy2Ok) (hG1 : G1) (hG2 : G2) (hG3 : G3) (hG4 : G4)
    {m1 m2 : Nat} (hm1 : m1 < 32) (hm2 : m2 < 32)
    (hb1 : bit m1 1 = false) (hb2 : bit m2 2 = false)
    (h1_34 : pop5 (and5 m1 24) ≤ 1) (h2_34 : pop5 (and5 m2 24) ≤ 1)
    (h1_4 : pop5 m1 ≤ 4) (h2_4 : pop5 m2 ≤ 4)
    (h12 : pop5 (and5 m1 m2) ≤ 1) (hle : pop5 m1 ≤ pop5 m2) (h1_4f : bit m1 4 = false) :
    checkPair m1 m2 = false := by
  have h0 := allRange_spec hDp.2.2.2.2 (Nat.zero_le m1) (by omega)
  have h1 := allRange_spec h0 (Nat.zero_le m2) (by omega)
  have hcond : (bit m1 1 || bit m2 2 || Nat.blt 1 (pop5 (and5 m1 24)) || Nat.blt 1 (pop5 (and5 m2 24)) ||
      Nat.blt 4 (pop5 m1) || Nat.blt 4 (pop5 m2) || Nat.blt 1 (pop5 (and5 m1 m2)) ||
      Nat.blt (pop5 m2) (pop5 m1) || bit m1 4) = false := by
    simp only [Bool.or_eq_false_iff, blt_eq_false]; exact ⟨⟨⟨⟨⟨⟨⟨⟨hb1, hb2⟩, h1_34⟩, h2_34⟩, h1_4⟩, h2_4⟩, h12⟩, hle⟩, h1_4f⟩
  rw [hcond] at h1
  simp only [Bool.false_eq_true, ↓reduceIte, List.any_eq_true] at h1
  obtain ⟨⟨a, b⟩, hmem, hab⟩ := h1
  simp only [Bool.and_eq_true, beq_iff_eq] at hab
  rcases hab with ⟨rfl, rfl⟩
  have hmem_all : ∀ p ∈ canon65List, checkPair p.1 p.2 = false := by
    intro p hp
    unfold canon65List at hp
    have b11 := hG1.1; have b12 := hG1.2.1; have b13 := hG1.2.2.1; have b14 := hG1.2.2.2
    have b21 := hG2.1; have b22 := hG2.2.1; have b23 := hG2.2.2.1; have b24 := hG2.2.2.2
    have b31 := hG3.1; have b32 := hG3.2.1; have b33 := hG3.2.2.1; have b34 := hG3.2.2.2
    have b41 := hG4.1; have b42 := hG4.2.1; have b43 := hG4.2.2.1; have b44 := hG4.2.2.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;>
      first | exact checkPairs_mem_false b11 (by decide) | exact checkPairs_mem_false b12 (by decide) |
              exact checkPairs_mem_false b13 (by decide) | exact checkPairs_mem_false b14 (by decide) |
              exact checkPairs_mem_false b21 (by decide) | exact checkPairs_mem_false b22 (by decide) |
              exact checkPairs_mem_false b23 (by decide) | exact checkPairs_mem_false b24 (by decide) |
              exact checkPairs_mem_false b31 (by decide) | exact checkPairs_mem_false b32 (by decide) |
              exact checkPairs_mem_false b33 (by decide) | exact checkPairs_mem_false b34 (by decide) |
              exact checkPairs_mem_false b41 (by decide) | exact checkPairs_mem_false b42 (by decide) |
              exact checkPairs_mem_false b43 (by decide) | exact checkPairs_mem_false b44 (by decide)
  exact hmem_all (a, b) hmem

private lemma checkC3Ex_sound {csz3 yHi mci totY c2B eAY eAY_u3 need kE2_tc nY5 yRem mT ex0 ex1 sumMtEff mc y5TriCap tdU3Yrem yRemBase c3Ex : Nat}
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
    checkC3Ex csz3 yHi mci totY c2B eAY eAY_u3 need kE2_tc nY5 yRem mT ex0 ex1 sumMtEff mc y5TriCap tdU3Yrem yRemBase = true := by
  extract_lets Rmax y5Cap at hbody
  obtain ⟨hR4, hy5c, hyr11, h15⟩ := hbody
  unfold checkC3Ex; dsimp only
  apply anyRange_eq_true hc3Lo hc3Hi
  rw [show Nat.blt Rmax 4 = false by rw [blt_eq_false]; exact hR4]
  have hc1 : (Nat.blt y5Cap totY && Nat.blt (c2 yRem) (minC2Bal Rmax (totY - y5Cap))) = false := by
    by_cases hlt : y5Cap < totY
    · rw [Nat.blt_eq.mpr hlt]; simp only [Bool.true_and, blt_eq_false]; exact hy5c hlt
    · simp only [Bool.and_eq_false_iff]; left; rw [blt_eq_false]; omega
  rw [hc1]; simp only [Bool.false_eq_true, ite_false]
  rw [show Nat.blt (11 * yRem) (yRemBase + (totY - y5Cap) + tdU3Yrem) = false by rw [blt_eq_false]; exact hyr11]; simp only [Bool.false_eq_true, ite_false]
  exact Nat.ble_eq.mpr h15

private lemma checkNy5Leaf_sound {csz3 t1m t2m c2B P eRYW_p ruA sumMt sumMtSlack wAvailU3 w012U3Cap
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
      ex0 ex1 pdA s034Cap nY5Mask o0 o1 o2 o3 o4 u0 u1 u2 u3 u4 ch0 ch1 ch2 ch3 ch4 cov0 cov1 cov2 = true := by
  extract_lets at hbody
  obtain ⟨hs0, hnd0, hnd, hu3y, hru, hklo, hkhi, hndk, hruk, helo, hehi, hp2e, hsp72, h36, hc3⟩ := hbody
  unfold checkNy5Leaf; dsimp only
  apply anyRange_eq_true hnY5.1 hnY5.2
  rw [hbit]
  rw [show Nat.blt 72 (15 + pdA + 2 * ((nY5 + 1) / 2)) = false by rw [blt_eq_false]; exact h72_0]
  rw [show Nat.blt (c2 nY5 - c2 (t1m - (6 - nY5)) - c2 (t2m - (6 - nY5))) ((nY5 + 1) / 2) = false by rw [blt_eq_false]; exact heAYMax]
  rw [show Nat.blt nY5 (maxN (t1m - (6 - nY5)) (cov0 - (6 - nY5)) + maxN (t2m - (6 - nY5)) (cov1 - (6 - nY5)) + (cov2 - (6 - nY5))) = false by rw [blt_eq_false]; exact hkLo]
  try dsimp only
  apply anyRange_eq_true hkE0.1 hkE0.2; try dsimp only
  apply anyRange_eq_true hkE1.1 hkE1.2; try dsimp only
  apply anyRange_eq_true hkE2.1 hkE2.2; try dsimp only
  apply anyRange_eq_true (Nat.zero_le s0) hs0; try dsimp only
  rw [show Nat.blt _ _ = false by rw [blt_eq_false]; exact hnd0]
  rw [show Nat.blt _ _ = false by rw [blt_eq_false]; exact hnd]
  rw [show (Nat.blt _ _ || Nat.blt _ _) = false by simp only [Bool.or_eq_false_iff, blt_eq_false]; exact ⟨hu3y, hru⟩]
  try dsimp only
  apply anyRange_eq_true hklo hkhi; try dsimp only
  rw [show Nat.blt _ _ = false by rw [blt_eq_false]; exact hndk]
  rw [show Nat.blt 100 _ = false by rw [blt_eq_false]; exact hruk]
  try dsimp only
  apply anyRange_eq_true helo hehi; try dsimp only
  rw [show Nat.blt _ _ = false by rw [blt_eq_false]; exact hp2e]
  rw [show Nat.blt 72 _ = false by rw [blt_eq_false]; exact hsp72]
  rw [show Nat.blt 36 _ = false by rw [blt_eq_false]; exact h36]
  try dsimp only
  exact hc3

private lemma checkULeaf_sound {m1 m2 csz3 ew t1m t2m c2B P eRYW_p uPdLim nY5Mask cov0 cov1 cov2 ex0 ex1 : Nat}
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
    checkULeaf m1 m2 csz3 ew t1m t2m c2B P eRYW_p uPdLim nY5Mask cov0 cov1 cov2 o0 o1 o2 o3 o4 u0 u1 u2 u3 u4 = true := by
  extract_lets at hrun
  obtain ⟨h0, h1, h2, h3, h4, hpd, hc1, hs0', hs1', hs2', hs3', hs4', hny⟩ := hrun
  unfold checkULeaf; dsimp only
  have hc0 : (csz3 == 1 && Nat.blt 6 ((EOpt.r o3) + (UOpt.na u3) + (EOpt.r o4) + (UOpt.na u4))) = false := by
    by_cases hc : csz3 = 1
    · simp only [hc, beq_self_eq_true, Bool.true_and, blt_eq_false]; exact hcsz3_6 hc
    · simp [hc]
  rw [hc0]
  rw [show Nat.blt 100 (40 + ((UOpt.ru u0) + (UOpt.ru u1) + (UOpt.ru u2) + (UOpt.ru u3) + (UOpt.ru u4)) + cov0 + cov1 + cov2) = false by rw [blt_eq_false]; exact hru100]
  simp only [Bool.false_eq_true, ite_false]
  have hre : (let fm := (if ex0 == 0 then 1 else 0) + (if ex1 == 0 then 2 else 0) + (if csz3 == 1 then 4 else 0)
      let fa0 := pop3 (and3 (UOpt.miss u0) fm); let fa1 := pop3 (and3 (UOpt.miss u1) fm); let fa2 := pop3 (and3 (UOpt.miss u2) fm)
      let fa3 := pop3 (and3 (UOpt.miss u3) fm); let fa4 := pop3 (and3 (UOpt.miss u4) fm)
      let na0 := maxN (UOpt.na u0) ((EOpt.ba o0) + (EOpt.p o0) + fa0); let na1 := maxN (UOpt.na u1) ((EOpt.ba o1) + (EOpt.p o1) + fa1)
      let na2 := maxN (UOpt.na u2) ((EOpt.ba o2) + (EOpt.p o2) + fa2); let na3 := maxN (UOpt.na u3) ((EOpt.ba o3) + (EOpt.p o3) + fa3)
      let na4 := maxN (UOpt.na u4) ((EOpt.ba o4) + (EOpt.p o4) + fa4)
      if Nat.blt (EOpt.ma o0) na0 || Nat.blt (EOpt.ma o1) na1 || Nat.blt (EOpt.ma o2) na2 || Nat.blt (EOpt.ma o3) na3 || Nat.blt (EOpt.ma o4) na4 then false else
      let pdA := ((EOpt.r o0) + na0 + (EOpt.nw o0) + (EOpt.p o0)) + ((EOpt.r o1) + na1 + (EOpt.nw o1) + (EOpt.p o1)) + ((EOpt.r o2) + na2 + (EOpt.nw o2) + (EOpt.p o2)) +
                 ((EOpt.r o3) + na3 + (EOpt.nw o3) + (EOpt.p o3)) + ((EOpt.r o4) + na4 + (EOpt.nw o4) + (EOpt.p o4))
      if Nat.blt uPdLim pdA then false else
      if csz3 == 1 && Nat.blt 6 ((EOpt.r o3) + na3 + (EOpt.r o4) + na4) then false else
      let fm0 := and3 (UOpt.miss u0) fm; let fm1 := and3 (UOpt.miss u1) fm; let fm2 := and3 (UOpt.miss u2) fm; let fm3 := and3 (UOpt.miss u3) fm; let fm4 := and3 (UOpt.miss u4) fm
      if (Nat.blt 0 (EOpt.p o0) && Nat.blt 6 ((EOpt.nw o0) + (EOpt.p o0) + uYW m1 m2 0 + soloYCnt ew fm0 fm1 fm2 fm3 fm4 0)) ||
         (Nat.blt 0 (EOpt.p o1) && Nat.blt 6 ((EOpt.nw o1) + (EOpt.p o1) + uYW m1 m2 1 + soloYCnt ew fm0 fm1 fm2 fm3 fm4 1)) ||
         (Nat.blt 0 (EOpt.p o2) && Nat.blt 6 ((EOpt.nw o2) + (EOpt.p o2) + uYW m1 m2 2 + soloYCnt ew fm0 fm1 fm2 fm3 fm4 2)) ||
         (Nat.blt 0 (EOpt.p o3) && Nat.blt 6 ((EOpt.nw o3) + (EOpt.p o3) + uYW m1 m2 3 + soloYCnt ew fm0 fm1 fm2 fm3 fm4 3)) ||
         (Nat.blt 0 (EOpt.p o4) && Nat.blt 6 ((EOpt.nw o4) + (EOpt.p o4) + uYW m1 m2 4 + soloYCnt ew fm0 fm1 fm2 fm3 fm4 4)) then false else
      let s034Cap := if csz3 == 1 then 6 - ((EOpt.r o3) + na3 + (EOpt.r o4) + na4) else 99
      let chOf (o : EOpt) (u : UOpt) (fa : Nat) : Nat :=
        if (EOpt.p o) == 0 then minN (UOpt.nwHi u) ((11 + (EOpt.ba o) + fa) - (2 * (UOpt.uMin u) + (EOpt.r o))) else 0
      checkNy5Leaf csz3 t1m t2m c2B P eRYW_p ((UOpt.ru u0) + (UOpt.ru u1) + (UOpt.ru u2) + (UOpt.ru u3) + (UOpt.ru u4))
        ((UOpt.mt0 u0) + (UOpt.mt0 u1) + (UOpt.mt0 u2) + (UOpt.mt0 u3) + (UOpt.mt0 u4)) ((UOpt.mtSlack u0) + (UOpt.mtSlack u1) + (UOpt.mtSlack u2) + (UOpt.mtSlack u3) + (UOpt.mtSlack u4))
        (((EOpt.ma o0) - (EOpt.ba o0) - (EOpt.p o0)) + ((EOpt.ma o1) - (EOpt.ba o1) - (EOpt.p o1)) + ((EOpt.ma o2) - (EOpt.ba o2) - (EOpt.p o2)) + ((EOpt.ma o3) - (EOpt.ba o3) - (EOpt.p o3)) + ((EOpt.ma o4) - (EOpt.ba o4) - (EOpt.p o4)))
        ((if bit (UOpt.u u0) 2 then minN 1 ((EOpt.ma o0) - (EOpt.ba o0) - (EOpt.p o0)) else 0) + (if bit (UOpt.u u1) 2 then minN 1 ((EOpt.ma o1) - (EOpt.ba o1) - (EOpt.p o1)) else 0) + (if bit (UOpt.u u2) 2 then minN 1 ((EOpt.ma o2) - (EOpt.ba o2) - (EOpt.p o2)) else 0))
        ex0 ex1 pdA s034Cap nY5Mask o0 o1 o2 o3 o4 u0 u1 u2 u3 u4
        (chOf o0 u0 fa0) (chOf o1 u1 fa1) (chOf o2 u2 fa2) (chOf o3 u3 fa3) (chOf o4 u4 fa4) cov0 cov1 cov2) = true := by
    dsimp only
    refine (if_neg (by simp only [Bool.or_eq_true, Nat.blt_eq]; exact not_or.mpr ⟨not_or.mpr ⟨not_or.mpr ⟨not_or.mpr ⟨Nat.not_lt.mpr h0, Nat.not_lt.mpr h1⟩, Nat.not_lt.mpr h2⟩, Nat.not_lt.mpr h3⟩, Nat.not_lt.mpr h4⟩)).trans ?_
    refine (if_neg (by rw [Nat.blt_eq]; exact Nat.not_lt.mpr hpd)).trans ?_
    refine (if_neg (by rw [Bool.and_eq_true]; rintro ⟨hc, hlt⟩; rw [beq_iff_eq] at hc; rw [Nat.blt_eq] at hlt; exact Nat.not_lt.mpr (hc1 hc) hlt)).trans ?_
    have hsol : ∀ {p x : Nat}, (0 < p → x ≤ 6) → ¬((Nat.blt 0 p && Nat.blt 6 x) = true) := fun h => by
      simp only [Bool.and_eq_true, Nat.blt_eq]; rintro ⟨hp, hx⟩; exact Nat.not_lt.mpr (h hp) hx
    refine (if_neg (by simp only [Bool.or_eq_true]; exact not_or.mpr ⟨not_or.mpr ⟨not_or.mpr ⟨not_or.mpr ⟨hsol hs0', hsol hs1'⟩, hsol hs2'⟩, hsol hs3'⟩, hsol hs4'⟩)).trans ?_
    exact hny
  rcases hex0 with rfl | rfl <;> rcases hex1 with rfl | rfl
  · exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl hre)))))
  · exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inr hre)))))
  · exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inr hre)))
  · exact Bool.or_eq_true_iff.mpr (Or.inr hre)

private lemma scanN_spec {csz3 t1m t2m c2B P eRYW_p sumMtHi pdLo ruLo : Nat}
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
    res.1 ≠ 0 ∧ bit res.1 nY5 = true ∧ res.2.1 ≤ 2 * snMin + 2 * eAY ∧ res.2.2 ≤ 2 * snMin := by
  -- Clean finite induction on k ∈ {2, 3, 4, 5, 6}!
  have hfindE : ∀ (P_ eRYW_ sumMtHi_ csz3_ c2B_ pdLo_ snMin_ needLo_ mci_ mc_ e0 rem e : Nat),
      e0 ≤ e → e ≤ e0 + rem →
      P_ + 2 * e ≤ 24 → 15 + pdLo_ + 2 * snMin_ + 2 * e ≤ 72 →
      eRYW_ + snMin_ + 2 * (t1m + t2m) + (24 - P_ - 2 * e) ≤ 36 →
      (let spE := 15 + pdLo_ + 2 * snMin_ + 2 * e
       let mTe := minN 13 ((126 - spE) / 6)
       let Rm := minN (mTe - 3 - mci_) (minN ((24 - P_ - 2 * e + sumMtHi_) / 3) (4 * mc_))
       4 ≤ Rm ∧ c2B_ + tblF4 6 csz3_ (24 - P_ - 2 * e) Rm + e + needLo_ ≤ 15) →
      checkELeaf.scanN.findE csz3_ t1m t2m c2B_ pdLo_ P_ eRYW_ sumMtHi_ mci_ mc_ snMin_ needLo_ e0 rem ≤ e := by
    intro P_ eRYW_ sumMtHi_ csz3_ c2B_ pdLo_ snMin_ needLo_ mci_ mc_ e0 rem
    induction rem generalizing e0 with
    | zero =>
      intro e h1 h2 h24 h72 h36 hok
      have heq : e = e0 := by omega
      subst heq
      unfold checkELeaf.scanN.findE; try dsimp only
      rw [show Nat.blt 24 (P_ + 2 * e) = false by rw [blt_eq_false]; exact h24]
      rw [show Nat.blt 72 (15 + pdLo_ + 2 * snMin_ + 2 * e) = false by rw [blt_eq_false]; exact h72]
      rw [show Nat.blt 36 _ = false by rw [blt_eq_false]; exact h36]
      rw [show Nat.blt _ 4 = false by rw [blt_eq_false]; exact hok.1]
      rw [show Nat.ble _ 15 = true by rw [Nat.ble_eq]; exact hok.2]
      exact le_rfl
    | succ k ih =>
      intro e h1 h2 h24 h72 h36 hok
      unfold checkELeaf.scanN.findE; dsimp only
      by_cases hlt : e0 < e
      · rw [show Nat.blt 24 (P_ + 2 * e0) = false by rw [blt_eq_false]; omega,
            show Nat.blt 72 (15 + pdLo_ + 2 * snMin_ + 2 * e0) = false by rw [blt_eq_false]; omega]
        simp only [Bool.false_eq_true, Bool.or_false, ite_false]
        split_ifs <;> first | omega | exact ih (e0 + 1) e (by omega) (by omega) h24 h72 h36 hok
      · have heq : e = e0 := by omega
        subst heq
        rw [show Nat.blt 24 (P_ + 2 * e) = false by rw [blt_eq_false]; exact h24]
        rw [show Nat.blt 72 (15 + pdLo_ + 2 * snMin_ + 2 * e) = false by rw [blt_eq_false]; exact h72]
        rw [show Nat.blt 36 _ = false by rw [blt_eq_false]; exact h36]
        rw [show Nat.blt _ 4 = false by rw [blt_eq_false]; exact hok.1]
        rw [show Nat.ble _ 15 = true by rw [Nat.ble_eq]; exact hok.2]
        exact le_rfl
  -- Clean induction on scanN from k down to 2 with invariant mask < 128 ∧ (∀ i, 2 ≤ i → i ≤ k → bit mask i = false)!
  have hscan_mono : ∀ (k : Nat), 2 ≤ k → k ≤ 6 →
      ∀ (mask mPd mRu : Nat), mask < 128 → (∀ i, 2 ≤ i → i ≤ k → bit mask i = false) →
      let r := checkELeaf.scanN csz3 t1m t2m c2B pdLo ruLo o0 o1 o2 o3 o4 P eRYW_p sumMtHi (csz3 - 1) (csz3 + 1) k mask mPd mRu
      r.2.1 ≤ mPd ∧ r.2.2 ≤ mRu ∧
      (∀ j, j < 7 → bit mask j = true → bit r.1 j = true) ∧
      (2 ≤ nY5 → nY5 ≤ k → bit r.1 nY5 = true ∧
        r.2.1 ≤ 2 * (4 * nY5 - ((if Nat.blt 0 (EOpt.p o0) then minN nY5 (EOpt.maxRy o0) else 0) + (if Nat.blt 0 (EOpt.p o1) then minN nY5 (EOpt.maxRy o1) else 0) +
          (if Nat.blt 0 (EOpt.p o2) then minN nY5 (EOpt.maxRy o2) else 0) + (if Nat.blt 0 (EOpt.p o3) then minN nY5 (EOpt.maxRy o3) else 0) +
          (if Nat.blt 0 (EOpt.p o4) then minN nY5 (EOpt.maxRy o4) else 0))) + 2 * eAY ∧
        r.2.2 ≤ 2 * (4 * nY5 - ((if Nat.blt 0 (EOpt.p o0) then minN nY5 (EOpt.maxRy o0) else 0) + (if Nat.blt 0 (EOpt.p o1) then minN nY5 (EOpt.maxRy o1) else 0) +
          (if Nat.blt 0 (EOpt.p o2) then minN nY5 (EOpt.maxRy o2) else 0) + (if Nat.blt 0 (EOpt.p o3) then minN nY5 (EOpt.maxRy o3) else 0) +
          (if Nat.blt 0 (EOpt.p o4) then minN nY5 (EOpt.maxRy o4) else 0)))) := by
    have hadd128 : ∀ (m : Fin 128) (k : Fin 7), bit m.1 k.1 = false → m.1 + pow2 k.1 < 128 := by
      intro ⟨m, hm⟩ ⟨k, hk⟩ hzb
      unfold bit at hzb; simp only [beq_eq_false_iff_ne] at hzb
      interval_cases k <;> simp only [pow2] at hzb ⊢ <;> omega
    intro k hk2 hk6
    induction k with
    | zero => omega
    | succ k' ih =>
      intro mask mPd mRu hlt hzero
      unfold checkELeaf.scanN
      extract_lets yRem' eAYLo' b1Y5' b2Y5' eAYHi' ryPHi' ry0Hi' snMin' needLo' bestE'
      have hmask'_ok :
          let (mask', mPd', mRu') :=
            if Nat.blt bestE' 99 then (mask + pow2 (k' + 1), minN mPd (2 * snMin' + 2 * bestE'), minN mRu (2 * snMin'))
            else (mask, mPd, mRu)
          mask' < 128 ∧ mPd' ≤ mPd ∧ mRu' ≤ mRu ∧
          (∀ j < 7, bit mask j = true → bit mask' j = true) ∧
          (∀ i, 2 ≤ i → i ≤ k' → bit mask' i = false) ∧
          (nY5 = k' + 1 → bit mask' nY5 = true ∧ mPd' ≤ 2 * snMin' + 2 * eAY ∧ mRu' ≤ 2 * snMin') := by
        split_ifs with hlt99
        · have hzk : bit mask (k' + 1) = false := hzero (k' + 1) (by omega) le_rfl
          have h128 : mask + pow2 (k' + 1) < 128 := hadd128 ⟨mask, hlt⟩ ⟨k' + 1, by omega⟩ hzk
          refine ⟨h128, by rw [minN_eq]; exact min_le_left _ _, by rw [minN_eq]; exact min_le_left _ _,
            fun j hj hbj => by
              rw [bit_add_pow2_lt9 (by omega) (by omega) (by omega) hzk]; split_ifs; rfl; exact hbj,
            fun i hi1 hi2 => by
              rw [bit_add_pow2_lt9 (by omega) (by omega) (by omega) hzk, if_neg (by simp; omega)]
              exact hzero i hi1 (by omega),
            fun hne => by
              subst hne
              have hbe : bestE' ≤ eAY := by
                extract_lets at he
                obtain ⟨helo, hehi, h24, hnd, hsp, hru, h36, hrm, h15⟩ := he
                dsimp only [bestE']
                have hf_cond : (Nat.blt eAYHi' eAYLo' || Nat.blt (minN (k' + 1) 3 * yRem') needLo' ||
                    Nat.blt 72 (15 + pdLo + 2 * snMin' + 2 * eAYLo') ||
                    Nat.blt 100 (40 + ruLo + t1m + t2m + 2 * snMin')) = false := by
                  simp only [Bool.or_eq_false_iff, blt_eq_false]; omega
                rw [hf_cond]; try dsimp only
                exact hfindE P eRYW_p sumMtHi csz3 c2B pdLo snMin' needLo' (csz3 - 1) (csz3 + 1) eAYLo' (eAYHi' - eAYLo') eAY helo (by omega) h24 hsp h36 ⟨hrm, h15⟩
              refine ⟨by rw [bit_add_pow2_lt9 (by omega) (by omega) (by omega) hzk]; simp,
                by rw [minN_eq]; exact (min_le_right _ _).trans (by omega),
                by rw [minN_eq]; exact min_le_right _ _⟩⟩
        · refine ⟨hlt, le_rfl, le_rfl, fun _ _ h => h, fun i hi1 hi2 => hzero i hi1 (by omega), fun hne => by
            subst hne
            extract_lets at he
            obtain ⟨helo, hehi, h24, hnd, hsp, hru, h36, hrm, h15⟩ := he
            have hbe : bestE' ≤ eAY := by
              dsimp only [bestE']
              have hf_cond : (Nat.blt eAYHi' eAYLo' || Nat.blt (minN (k' + 1) 3 * yRem') needLo' ||
                  Nat.blt 72 (15 + pdLo + 2 * snMin' + 2 * eAYLo') ||
                  Nat.blt 100 (40 + ruLo + t1m + t2m + 2 * snMin')) = false := by
                simp only [Bool.or_eq_false_iff, blt_eq_false]; omega
              rw [hf_cond]; try dsimp only
              exact hfindE P eRYW_p sumMtHi csz3 c2B pdLo snMin' needLo' (csz3 - 1) (csz3 + 1) eAYLo' (eAYHi' - eAYLo') eAY helo (by omega) h24 hsp h36 ⟨hrm, h15⟩
            have : bestE' < 99 := by omega
            exact absurd (Nat.blt_eq.mpr this) hlt99⟩
      rcases (show k' = 1 ∨ 2 ≤ k' by omega) with rfl | hk'2
      · refine ⟨hmask'_ok.2.1, hmask'_ok.2.2.1, hmask'_ok.2.2.2.1, fun hn2 hle2 => ?_⟩
        have heq : nY5 = 2 := by omega
        subst heq
        exact hmask'_ok.2.2.2.2.2 rfl
      · obtain ⟨j, rfl⟩ : ∃ j, k' = j + 2 := ⟨k' - 2, by omega⟩
        have hstep := ih (by omega) (by omega)
          (if Nat.blt bestE' 99 then (mask + pow2 (j + 2 + 1), minN mPd (2 * snMin' + 2 * bestE'), minN mRu (2 * snMin')) else (mask, mPd, mRu)).1
          (if Nat.blt bestE' 99 then (mask + pow2 (j + 2 + 1), minN mPd (2 * snMin' + 2 * bestE'), minN mRu (2 * snMin')) else (mask, mPd, mRu)).2.1
          (if Nat.blt bestE' 99 then (mask + pow2 (j + 2 + 1), minN mPd (2 * snMin' + 2 * bestE'), minN mRu (2 * snMin')) else (mask, mPd, mRu)).2.2
          hmask'_ok.1 hmask'_ok.2.2.2.2.1
        refine ⟨hstep.1.trans hmask'_ok.2.1, hstep.2.1.trans hmask'_ok.2.2.1,
          fun j' hj' hbj' => hstep.2.2.1 j' hj' (hmask'_ok.2.2.2.1 j' hj' hbj'),
          fun hn2 hlek => ?_⟩
        by_cases heq : nY5 = j + 2 + 1
        · have hm := hmask'_ok.2.2.2.2.2 heq
          subst heq
          exact ⟨hstep.2.2.1 _ (by omega) hm.1, hstep.1.trans hm.2.1, hstep.2.1.trans hm.2.2⟩
        · exact hstep.2.2.2 hn2 (by omega)
  have hres := (hscan_mono 6 (by omega) le_rfl 0 999 999 (by omega) (fun (i : Nat) hi1 hi2 => by interval_cases i <;> decide)).2.2.2 hn.1 hn.2
  refine ⟨fun h0 => by rw [h0] at hres; have hlo := hn.1; have hhi := hn.2; exact absurd hres.1 (by interval_cases nY5 <;> decide),
    hres.1, hres.2.1, hres.2.2⟩

set_option maxHeartbeats 800000 in
private lemma checkELeaf_sound {m1 m2 csz3 ew t1m t2m c2B f2Lim f3Lim f4Lim pdLo ruLo f2Lo f3Lo f4Lo : Nat}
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
    checkELeaf m1 m2 csz3 ew t1m t2m c2B f2Lim f3Lim f4Lim pdLo ruLo f2Lo f3Lo f4Lo o0 o1 o2 o3 o4 = true := by
  extract_lets P eRYW_p sumMtHi sc uPdLim uRuCovLim nv c0_0 c1_0 c2_0 c0_1 c1_1 c2_1 c0_2 c1_2 c2_2 c0_3 c1_3 c2_3 cov0 cov1 cov2 uOk at hscan
  obtain ⟨hsc_ne, hpd_lim, hru_lim, he01, he02, he12, he03, he13, he23, he04, he14, he24, huleaf⟩ := hscan
  unfold checkELeaf; dsimp only
  rw [show Nat.blt 16 ((EOpt.p o0) + (EOpt.p o1) + (EOpt.p o2) + (EOpt.p o3) + (EOpt.p o4)) = false by rw [blt_eq_false]; exact hP16]
  have hc1_f : (csz3 == 1 && Nat.blt 6 ((EOpt.r o3) + (EOpt.minNa o3) + (EOpt.r o4) + (EOpt.minNa o4))) = false := by
    by_cases h : csz3 = 1
    · simp only [h, beq_self_eq_true, Bool.true_and, blt_eq_false]; exact hcsz3_6 h
    · simp [h]
  rw [hc1_f]
  rw [show (sc.1 == 0) = false by rw [beq_eq_false_iff_ne]; exact hsc_ne]
  try dsimp only
  have hcov_mono : t1m ≤ c0_0 ∧ c0_0 ≤ c0_1 ∧ c0_1 ≤ c0_2 ∧ c0_2 ≤ c0_3 ∧ c0_3 ≤ cov0 ∧
      t2m ≤ c1_0 ∧ c1_0 ≤ c1_1 ∧ c1_1 ≤ c1_2 ∧ c1_2 ≤ c1_3 ∧ c1_3 ≤ cov1 ∧
      c2_0 ≤ c2_1 ∧ c2_1 ≤ c2_2 ∧ c2_2 ≤ c2_3 ∧ c2_3 ≤ cov2 := by
    dsimp only [c0_0, c0_1, c0_2, c0_3, cov0, c1_0, c1_1, c1_2, c1_3, cov1, c2_0, c2_1, c2_2, c2_3, cov2]
    simp only [maxN_eq]; omega
  have hfilt : ∀ (o : EOpt) (u : UOpt), u ∈ (EOpt.us o) →
      (UOpt.pd u) - (EOpt.minPd o) ≤ uPdLim - pdLo → (UOpt.ru u) - (EOpt.minRu o) ≤ 60 - t1m - t2m - sc.2.2 - ruLo →
      (UOpt.f2 u) - (EOpt.minF2 o) ≤ f2Lim - f2Lo → (UOpt.f3 u) - (EOpt.minF3 o) ≤ f3Lim - f3Lo → (UOpt.f4 u) - (EOpt.minF4 o) ≤ f4Lim - f4Lo →
      u ∈ (EOpt.us o).filter (fun u =>
        Nat.ble ((UOpt.pd u) - (EOpt.minPd o)) (uPdLim - pdLo) && Nat.ble ((UOpt.ru u) - (EOpt.minRu o)) (60 - t1m - t2m - sc.2.2 - ruLo) &&
        Nat.ble ((UOpt.f2 u) - (EOpt.minF2 o)) (f2Lim - f2Lo) && Nat.ble ((UOpt.f3 u) - (EOpt.minF3 o)) (f3Lim - f3Lo) &&
        Nat.ble ((UOpt.f4 u) - (EOpt.minF4 o)) (f4Lim - f4Lo)) := fun o u hu h1 h2 h3 h4 h5 => by
    rw [List.mem_filter]; refine ⟨hu, ?_⟩
    simp only [Bool.and_eq_true, Nat.ble_eq]; exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  have hu0' := hfilt o0 u0 hu0 (by omega) (by omega) (by omega) (by omega) (by omega)
  have hu1' := hfilt o1 u1 hu1 (by omega) (by omega) (by omega) (by omega) (by omega)
  have hu2' := hfilt o2 u2 hu2 (by omega) (by omega) (by omega) (by omega) (by omega)
  have hu3' := hfilt o3 u3 hu3 (by omega) (by omega) (by omega) (by omega) (by omega)
  have hu4' := hfilt o4 u4 hu4 (by omega) (by omega) (by omega) (by omega) (by omega)
  have hne : ∀ {α : Type} {x : α} {l : List α}, x ∈ l → l.isEmpty = false := by
    intro α x l h; cases l with | nil => cases h | cons _ _ => rfl
  rw [hne hu0', hne hu1', hne hu2', hne hu3', hne hu4']; simp only [Bool.or_false, Bool.false_eq_true, ite_false]
  dsimp only [uOk] at he01 he02 he12 he03 he13 he23 he04 he14 he24
  dsimp only [c0_0, c0_1, c0_2, c0_3, cov0, c1_0, c1_1, c1_2, c1_3, cov1, c2_0, c2_1, c2_2, c2_3, cov2, nv] at hcov_mono hru_lim
  have h5blt : ∀ {a b c d e a' b' c' d' e' : Nat},
      a ≤ a' → b ≤ b' → c ≤ c' → d ≤ d' → e ≤ e' →
      (Nat.blt a' a || Nat.blt b' b || Nat.blt c' c || Nat.blt d' d || Nat.blt e' e) = false := by
    intros; simp only [Bool.or_eq_false_iff, blt_eq_false]; omega
  rw [List.any_eq_true]; refine ⟨u0, hu0', ?_⟩
  rw [h5blt (le_trans (by omega) hpd_lim) (le_trans (by omega) hru_lim) (by omega) (by omega) (by omega)]
  simp only [Bool.false_eq_true, ite_false]; rw [List.any_eq_true]; refine ⟨u1, hu1', ?_⟩
  refine (if_neg (by rw [he01]; decide)).trans ?_
  rw [h5blt (le_trans (by omega) hpd_lim) (le_trans (by omega) hru_lim) (by omega) (by omega) (by omega)]
  simp only [Bool.false_eq_true, ite_false]; rw [List.any_eq_true]; refine ⟨u2, hu2', ?_⟩
  refine (if_neg (by rw [he02, he12]; decide)).trans ?_
  rw [h5blt (le_trans (by omega) hpd_lim) (le_trans (by omega) hru_lim) (by omega) (by omega) (by omega)]
  simp only [Bool.false_eq_true, ite_false]; rw [List.any_eq_true]; refine ⟨u3, hu3', ?_⟩
  refine (if_neg (by rw [he03, he13, he23]; decide)).trans ?_
  rw [h5blt (le_trans (by omega) hpd_lim) (le_trans (by omega) hru_lim) (by omega) (by omega) (by omega)]
  simp only [Bool.false_eq_true, ite_false]; rw [List.any_eq_true]; refine ⟨u4, hu4', ?_⟩
  refine (if_neg (by rw [he04, he14, he24]; decide)).trans ?_
  rw [h5blt (le_trans (by omega) hpd_lim) (le_trans (by omega) hru_lim) (by omega) (by omega) (by omega)]
  simp only [Bool.false_eq_true, ite_false]; exact huleaf

private lemma checkEw_sound {m1 m2 csz3 ew : Nat} {o0 o1 o2 o3 o4 : EOpt}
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
    checkEw m1 m2 csz3 ew = true := by
  extract_lets t1m t2m c2B pdLim ruLim f2Lim f3Lim f4Lim pd4 ru4 f24 f34 f44 pOk at hbody
  obtain ⟨hpd, hru, hf2, hf3, hf4, hp01, hp02, hp12, hp03, hp13, hp23, hp04, hp14, hp24, hleaf⟩ := hbody
  unfold checkEw; dsimp only
  have hne : ∀ {α : Type} {x : α} {l : List α}, x ∈ l → l.isEmpty = false := by
    intro α x l h; cases l with | nil => cases h | cons _ _ => rfl
  rw [hne ho0, hne ho1, hne ho2, hne ho3, hne ho4]; simp only [Bool.or_false, Bool.false_eq_true, ite_false]
  have m0 := minOpt5_le ho0; have m1' := minOpt5_le ho1; have m2' := minOpt5_le ho2
  have m3 := minOpt5_le ho3; have m4 := minOpt5_le ho4
  have hchk_if : ∀ {a b c d e : Nat} {k : Bool}, a ≤ pdLim → b ≤ ruLim → c ≤ f2Lim → d ≤ f3Lim → e ≤ f4Lim →
      k = true → (if !(Nat.ble a pdLim && Nat.ble b ruLim && Nat.ble c f2Lim && Nat.ble d f3Lim && Nat.ble e f4Lim) then false else k) = true := by
    intro a b c d e k h1 h2 h3 h4 h5 hk
    rw [show (Nat.ble a pdLim && Nat.ble b ruLim && Nat.ble c f2Lim && Nat.ble d f3Lim && Nat.ble e f4Lim) = true by
      simp only [Bool.and_eq_true, Nat.ble_eq]; exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩]; exact hk
  dsimp only [pOk] at hp01 hp02 hp12 hp03 hp13 hp23 hp04 hp14 hp24
  apply hchk_if (by dsimp [addSMin5]; omega) (by dsimp [addSMin5]; omega) (by dsimp [addSMin5]; omega) (by dsimp [addSMin5]; omega) (by dsimp [addSMin5]; omega)
  rw [List.any_eq_true]; refine ⟨o0, ho0, ?_⟩
  apply hchk_if (by dsimp [addSMin5]; omega) (by dsimp [addSMin5]; omega) (by dsimp [addSMin5]; omega) (by dsimp [addSMin5]; omega) (by dsimp [addSMin5]; omega)
  rw [List.any_eq_true]; refine ⟨o1, ho1, ?_⟩
  refine (if_neg (by rw [hp01]; decide)).trans ?_
  apply hchk_if (by dsimp [addSMin5]; omega) (by dsimp [addSMin5]; omega) (by dsimp [addSMin5]; omega) (by dsimp [addSMin5]; omega) (by dsimp [addSMin5]; omega)
  rw [List.any_eq_true]; refine ⟨o2, ho2, ?_⟩
  refine (if_neg (by rw [hp02, hp12]; decide)).trans ?_
  apply hchk_if (by dsimp [addSMin5]; omega) (by dsimp [addSMin5]; omega) (by dsimp [addSMin5]; omega) (by dsimp [addSMin5]; omega) (by dsimp [addSMin5]; omega)
  rw [List.any_eq_true]; refine ⟨o3, ho3, ?_⟩
  refine (if_neg (by rw [hp03, hp13, hp23]; decide)).trans ?_
  apply hchk_if (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [List.any_eq_true]; refine ⟨o4, ho4, ?_⟩
  refine (if_neg (by rw [hp04, hp14, hp24]; decide)).trans ?_
  exact hchk_if hpd hru hf2 hf3 hf4 hleaf



theorem ny2_sound : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1 :=
  Ny2DecideSound.mk @tblF4_anti @tblF4_le_dp @b12_le @dpF4_sum4
   @mem_sup3 @buildUs_go_mem @packEOpt_spec
   @checkEwTree_false_of_pair @canon_checkPair
   @checkC3Ex_sound @checkNy5Leaf_sound @checkULeaf_sound
   @scanN_spec @checkELeaf_sound @checkEw_sound

end SubA0Ny2Decide

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1 := SubA0Ny2Decide.ny2_sound
