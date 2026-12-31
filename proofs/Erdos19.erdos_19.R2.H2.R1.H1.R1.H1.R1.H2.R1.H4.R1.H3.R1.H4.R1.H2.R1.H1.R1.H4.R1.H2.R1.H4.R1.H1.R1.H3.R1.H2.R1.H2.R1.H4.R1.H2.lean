import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1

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

open private Ny2DecideSound Ny2DecideSound.tblF4_anti Ny2DecideSound.tblF4_le_dp Ny2DecideSound.b12_le Ny2DecideSound.dpF4_sum4 Ny2DecideSound.mem_sup3 Ny2DecideSound.buildUs_go_mem Ny2DecideSound.packEOpt_spec Ny2DecideSound.checkEwTree_false_of_pair Ny2DecideSound.canon_checkPair Ny2DecideSound.checkC3Ex_sound Ny2DecideSound.checkNy5Leaf_sound Ny2DecideSound.checkULeaf_sound Ny2DecideSound.scanN_spec Ny2DecideSound.checkELeaf_sound Ny2DecideSound.checkEw_sound
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1

namespace E19H4Absorb7Pd9H3_H2_H2
open Finset E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H1 E19H4Absorb7Pd9H3_H2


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

open scoped Classical

private lemma ny2_c2_eq_choose (n : Nat) : c2 n = n.choose 2 := by
  unfold c2; rw [Nat.choose_two_right]

private lemma ny2_minC2Bal_le_sum {α : Type*} [DecidableEq α] (S : Finset α) (f : α → Nat) :
    minC2Bal S.card (∑ a ∈ S, f a) ≤ ∑ a ∈ S, (f a).choose 2 := by
  unfold minC2Bal
  split_ifs with h
  · exact Nat.zero_le _
  · dsimp only
    set k := S.card
    set s := ∑ a ∈ S, f a
    set q := s / k
    set r := s % k
    have hk : 0 < k := by
      simp only [Bool.or_eq_true, beq_iff_eq, Nat.ble_eq, not_or] at h; omega
    have hqr : k * q + r = s := Nat.div_add_mod s k
    have hrk : r ≤ k := (Nat.mod_lt s hk).le
    have hmul2 : ∀ n : Nat, 2 * (n * (n - 1) / 2) = n * (n - 1) := fun n => by
      have hev : Even (n * (n - 1)) := by
        rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨m * (m + m - 1), by ring⟩
        · exact ⟨(2 * m + 1) * m, by simp [Nat.add_sub_cancel]; ring⟩
      exact Nat.mul_div_cancel' hev.two_dvd
    have h2lhs : 2 * (r * ((q + 1) * q / 2) + (k - r) * (q * (q - 1) / 2)) =
        r * ((q + 1) * q) + (k - r) * (q * (q - 1)) := by
      have h1 := hmul2 (q + 1); have h2 := hmul2 q
      simp only [Nat.add_sub_cancel] at h1
      calc 2 * (r * ((q + 1) * q / 2) + (k - r) * (q * (q - 1) / 2))
          = r * (2 * ((q + 1) * q / 2)) + (k - r) * (2 * (q * (q - 1) / 2)) := by ring
        _ = r * ((q + 1) * q) + (k - r) * (q * (q - 1)) := by rw [h1, h2]
    have h2rhs : 2 * ∑ a ∈ S, (f a).choose 2 = ∑ a ∈ S, f a * (f a - 1) := by
      rw [mul_sum]; apply sum_congr rfl; intro a _
      rw [Nat.choose_two_right]; exact hmul2 (f a)
    have hineq_int : (r * ((q + 1) * q) + (k - r) * (q * (q - 1)) : ℤ) ≤ ∑ a ∈ S, ((f a : ℤ) * ((f a : ℤ) - 1)) := by
      have hpt : ∀ a ∈ S, 2 * (q : ℤ) * (f a : ℤ) - (q : ℤ) * ((q : ℤ) + 1) ≤ (f a : ℤ) * ((f a : ℤ) - 1) := fun a _ => by
        have hconsec : 0 ≤ ((f a : ℤ) - (q : ℤ)) * ((f a : ℤ) - (q : ℤ) - 1) := by
          rcases le_or_gt (f a) q with hle | hgt
          · have h1 : (f a : ℤ) - q ≤ 0 := by omega
            have h2 : (f a : ℤ) - q - 1 ≤ 0 := by omega
            exact mul_nonneg_of_nonpos_of_nonpos h1 h2
          · have h1 : 0 ≤ (f a : ℤ) - q := by omega
            have h2 : 0 ≤ (f a : ℤ) - q - 1 := by omega
            exact mul_nonneg h1 h2
        linarith
      have hsum := sum_le_sum hpt
      rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hsum
      have hsq : (∑ a ∈ S, (f a : ℤ)) = (s : ℤ) := by norm_cast
      rw [hsq] at hsum
      have hqrZ : (k : ℤ) * (q : ℤ) + (r : ℤ) = (s : ℤ) := by exact_mod_cast hqr
      nlinarith
    have hcast_lhs : ((r * ((q + 1) * q) + (k - r) * (q * (q - 1)) : Nat) : ℤ) =
        (r : ℤ) * (((q : ℤ) + 1) * (q : ℤ)) + ((k : ℤ) - (r : ℤ)) * ((q : ℤ) * ((q : ℤ) - 1)) := by
      have hkr : ((k - r : Nat) : ℤ) = (k : ℤ) - (r : ℤ) := Nat.cast_sub hrk
      have hq_cases : (q : ℤ) * ((q - 1 : Nat) : ℤ) = (q : ℤ) * ((q : ℤ) - 1) := by
        cases q with | zero => simp | succ m => push_cast; ring
      push_cast [Nat.cast_add, Nat.cast_mul]; rw [hkr, hq_cases]
    have hcast_rhs : (∑ a ∈ S, ((f a : ℤ) * ((f a : ℤ) - 1))) = ((∑ a ∈ S, f a * (f a - 1) : Nat) : ℤ) := by
      push_cast; apply sum_congr rfl; intro a _
      cases hfa : f a with | zero => simp | succ m => push_cast; ring
    rw [← hcast_lhs, hcast_rhs] at hineq_int
    have hnat : r * ((q + 1) * q) + (k - r) * (q * (q - 1)) ≤ ∑ a ∈ S, f a * (f a - 1) := by exact_mod_cast hineq_int
    omega

private lemma ny2_minC2Bal_mono {k a b : Nat} (hab : a ≤ b) : minC2Bal k a ≤ minC2Bal k b := by
  -- Use convexity / direct step: minC2Bal k n ≤ minC2Bal k (n + 1)
  have hstep : ∀ n : Nat, minC2Bal k n ≤ minC2Bal k (n + 1) := fun n => by
    unfold minC2Bal
    by_cases hk0 : k = 0
    · simp [hk0]
    · by_cases hn : n ≤ k
      · rw [show (k == 0 || Nat.ble n k) = true by simp [Nat.ble_eq, hn]]; exact Nat.zero_le _
      · have hn1 : ¬ (n + 1 ≤ k) := by omega
        rw [show (k == 0 || Nat.ble n k) = false by
              simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ble_eq_false]; exact ⟨hk0, by omega⟩,
            show (k == 0 || Nat.ble (n + 1) k) = false by
              simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ble_eq_false]; exact ⟨hk0, by omega⟩]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hk : 0 < k := Nat.pos_of_ne_zero hk0
        have hmod := Nat.mod_lt n hk
        by_cases hwrap : n % k + 1 < k
        · have hq : (n + 1) / k = n / k := by
            have := Nat.div_add_mod n k
            have h1 : n + 1 = k * (n / k) + (n % k + 1) := by omega
            conv_lhs => rw [h1, Nat.mul_add_div hk, Nat.div_eq_of_lt hwrap, Nat.add_zero]
          have hr : (n + 1) % k = n % k + 1 := by
            have := Nat.div_add_mod n k
            have h1 : n + 1 = k * (n / k) + (n % k + 1) := by omega
            conv_lhs => rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]
          rw [hq, hr]
          have hle1 : (n / k) * (n / k - 1) / 2 ≤ (n / k + 1) * (n / k) / 2 :=
            Nat.div_le_div_right (by cases n / k with | zero => simp | succ q => simp only [Nat.succ_sub_one]; nlinarith)
          have hq_eq : (n / k + 1) * (n / k) = n / k * (n / k) + n / k := by ring
          have hksub : k - (n % k) = (k - (n % k + 1)) + 1 := by omega
          have hadd1 : (n % k + 1) * ((n / k + 1) * (n / k) / 2) = n % k * ((n / k + 1) * (n / k) / 2) + (n / k + 1) * (n / k) / 2 := by rw [Nat.add_mul, Nat.one_mul]
          have hadd2 : (k - n % k) * (n / k * (n / k - 1) / 2) = (k - (n % k + 1)) * (n / k * (n / k - 1) / 2) + n / k * (n / k - 1) / 2 := by rw [hksub, Nat.add_mul, Nat.one_mul]
          omega
        · have hrm : n % k = k - 1 := by omega
          have hq : (n + 1) / k = n / k + 1 := by
            have := Nat.div_add_mod n k
            have h1 : n + 1 = k * (n / k + 1) := by nlinarith
            rw [h1, Nat.mul_div_cancel_left _ hk]
          have hr : (n + 1) % k = 0 := by
            have := Nat.div_add_mod n k
            have h1 : n + 1 = k * (n / k + 1) := by nlinarith
            rw [h1, Nat.mul_mod_right]
          rw [hq, hr, hrm, Nat.zero_mul, Nat.zero_add, Nat.sub_zero, Nat.add_sub_cancel]
          have h1 : k - (k - 1) = 1 := by omega
          rw [h1, Nat.one_mul]
          have hle1 : (n / k) * (n / k - 1) / 2 ≤ (n / k + 1) * (n / k) / 2 :=
            Nat.div_le_div_right (by cases n / k with | zero => simp | succ q => simp only [Nat.succ_sub_one]; nlinarith)
          have hsplit : k * ((n / k + 1) * (n / k) / 2) = (k - 1) * ((n / k + 1) * (n / k) / 2) + ((n / k + 1) * (n / k) / 2) := by
            calc k * ((n / k + 1) * (n / k) / 2) = ((k - 1) + 1) * ((n / k + 1) * (n / k) / 2) := by rw [Nat.sub_add_cancel hk]
            _ = _ := by rw [Nat.add_mul, Nat.one_mul]
          omega
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hstep _)

-- Y5 partition & edge accounting lemma for SubA0_ny2+!
set_option maxHeartbeats 4000000 in
private lemma ny2_Y5_accounting {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hrx : rdeg M A x = 6) (hacx : ac A x = 3) (htdx : td M x = 1)
    {p0 : Entry} (hp0A : p0 ∈ A) (hxp0 : x ∈ p0.1)
    {ws : Fin 5 → V} (hws_inj : Function.Injective ws)
    {is : Fin 4 → I} (his_inj : Function.Injective is)
    {f0 : I} (hf0x : f0 ∉ used c A x) (hf0w0 : f0 ∉ used c A (ws 0))
    (hp0_eq : p0 = ({x, ws 0}, is 0))
    {Y W : B} (hYeq : Y = nb (remaining M A) x) (hYcard : Y.card = 6)
    (hWeq : W = {ws 0, ws 1, ws 2, ws 3, ws 4}) (hdisj_YW : Disjoint Y W)
    (hxY : x ∉ Y) (hxW : x ∉ W) (hun_V : insert x Y ∪ W = univ)
    {F4 U3 : Finset I} (hF4_eq : F4 = a1a0_F4 M c A x p0) (hU3_eq : U3 = {is 1, is 2, is 3})
    (hdisj_FU : Disjoint F4 U3) (hFU_univ : F4 ∪ U3 = univ)
    {B1 B2 T0 : ↑(Triples M)} (hB1c : c B1 = is 1) (hB2c : c B2 = is 2) (hT0c : c T0 = is 3)
    {t1m t2m : Nat} (ht1m : t1m ≤ (B1.1 ∩ Y).card) (ht2m : t2m ≤ (B2.1 ∩ Y).card) :
    let Y5 := a1a0_Y5 M c A x p0
    let Yrem := Y \ Y5
    let Y5_0 := Y5.filter fun y => is 1 ∉ used c A y ∧ is 2 ∉ used c A y ∧ is 3 ∉ used c A y
    let Y5_1 := Y5.filter fun y => is 1 ∈ used c A y
    let Y5_2 := Y5.filter fun y => is 2 ∈ used c A y
    let Y5_3 := Y5.filter fun y => is 3 ∈ used c A y
    let AY_F4 := A.filter fun q => q.2 ∈ F4 ∧ q.1 ⊆ Y
    Y5 ⊆ Y ∧ Y5.card ≤ 6 ∧ Yrem.card = 6 - Y5.card ∧
    Y5_1.card + Y5_2.card + Y5_3.card + Y5_0.card = Y5.card ∧
    t1m - Yrem.card ≤ Y5_1.card ∧ t2m - Yrem.card ≤ Y5_2.card ∧
    (Y5.card + 1) / 2 ≤ AY_F4.card ∧
    AY_F4.card ≤ c2 Y5.card - c2 (t1m - Yrem.card) - c2 (t2m - Yrem.card) ∧
    (∀ y ∈ Y5, ∀ y' ∈ Y5, ({y, y'} : B) ∉ remaining M A) ∧
    (∀ y ∈ Y5, 4 ≤ (nb (remaining M A) y ∩ W).card + (nb (remaining M A) y ∩ Yrem).card) := by
  intro Y5 Yrem Y5_0 Y5_1 Y5_2 Y5_3 AY_F4
  have hY5_sub : Y5 ⊆ Y := by rw [hYeq]; exact filter_subset _ _
  have hY5_le6 : Y5.card ≤ 6 := (card_le_card hY5_sub).trans (by rw [hYcard])
  have hYrem_c : Yrem.card = 6 - Y5.card := by
    have := card_sdiff_add_card_eq_card hY5_sub; rw [hYcard] at this; dsimp only [Yrem]; omega
  have hw0p0 : ws 0 ∈ p0.1 := by rw [hp0_eq]; simp
  have hw0x : ws 0 ≠ x := fun h => hxW (h ▸ (by rw [hWeq]; simp))
  have hy5p : ∀ y ∈ Y5, 5 ≤ rdeg M A y ∧ (used c A y ∩ U3).card ≤ 1 ∧ 2 ≤ ac A y ∧ 7 ≤ pd M y := fun y hy => by
    have hp := a1a0_y5_props hM hc hA hmin hrx hacx htdx hp0A hxp0 hf0x hw0p0 hw0x hf0w0 hy
    have hsd : used c A y \ a1a0_F4 M c A x p0 = used c A y ∩ U3 := by
      ext col; simp only [mem_sdiff, mem_inter]; rw [← hF4_eq]
      have hu := mem_union.mp (hFU_univ ▸ mem_univ col)
      have hd := disjoint_left.mp hdisj_FU
      tauto
    rw [hsd] at hp; exact hp
  -- Pairwise disjointness of Y5_1, Y5_2, Y5_3, Y5_0 and their union = Y5
  have hdisj_123 : ∀ a b : Fin 3, a ≠ b → Disjoint (Y5.filter fun y => is ⟨a.1 + 1, by omega⟩ ∈ used c A y)
      (Y5.filter fun y => is ⟨b.1 + 1, by omega⟩ ∈ used c A y) := fun a b hab =>
    disjoint_left.mpr fun y h1 h2 => by
      have hc1 := (hy5p y (mem_filter.mp h1).1).2.1
      have hne : is ⟨a.1 + 1, by omega⟩ ≠ is ⟨b.1 + 1, by omega⟩ := his_inj.ne (by intro h; apply hab; apply Fin.ext; have := Fin.mk.inj h; omega)
      have hsub : ({is ⟨a.1 + 1, by omega⟩, is ⟨b.1 + 1, by omega⟩} : Finset I) ⊆ used c A y ∩ U3 := by
        intro col hcol; simp only [mem_insert, mem_singleton] at hcol
        rcases hcol with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp h1).2, by rw [hU3_eq]; fin_cases a <;> simp⟩
        · exact mem_inter.mpr ⟨(mem_filter.mp h2).2, by rw [hU3_eq]; fin_cases b <;> simp⟩
      have := (card_le_card hsub).trans hc1; rw [card_pair hne] at this; omega
  have hpart : Y5_1.card + Y5_2.card + Y5_3.card + Y5_0.card = Y5.card := by
    have hun : Y5_1 ∪ (Y5_2 ∪ (Y5_3 ∪ Y5_0)) = Y5 := by
      ext y; simp only [Y5_1, Y5_2, Y5_3, Y5_0, mem_union, mem_filter]; tauto
    have hd12 : Disjoint Y5_1 Y5_2 := hdisj_123 0 1 (by decide)
    have hd13 : Disjoint Y5_1 Y5_3 := hdisj_123 0 2 (by decide)
    have hd23 : Disjoint Y5_2 Y5_3 := hdisj_123 1 2 (by decide)
    have hd01 : Disjoint Y5_1 Y5_0 := disjoint_left.mpr fun y h1 h0 => (mem_filter.mp h0).2.1 (mem_filter.mp h1).2
    have hd02 : Disjoint Y5_2 Y5_0 := disjoint_left.mpr fun y h2 h0 => (mem_filter.mp h0).2.2.1 (mem_filter.mp h2).2
    have hd03 : Disjoint Y5_3 Y5_0 := disjoint_left.mpr fun y h3 h0 => (mem_filter.mp h0).2.2.2 (mem_filter.mp h3).2
    rw [← hun, card_union_of_disjoint (disjoint_union_right.mpr ⟨hd12, disjoint_union_right.mpr ⟨hd13, hd01⟩⟩),
        card_union_of_disjoint (disjoint_union_right.mpr ⟨hd23, hd02⟩),
        card_union_of_disjoint hd03]; omega
  -- B1 ∩ Y5 ⊆ Y5_1 and B2 ∩ Y5 ⊆ Y5_2!
  have hB1_Y5_sub : B1.1 ∩ Y5 ⊆ Y5_1 := fun y hy =>
    mem_filter.mpr ⟨(mem_inter.mp hy).2, mem_union_left _ (mem_tc.mpr ⟨B1, (mem_inter.mp hy).1, hB1c⟩)⟩
  have hB2_Y5_sub : B2.1 ∩ Y5 ⊆ Y5_2 := fun y hy =>
    mem_filter.mpr ⟨(mem_inter.mp hy).2, mem_union_left _ (mem_tc.mpr ⟨B2, (mem_inter.mp hy).1, hB2c⟩)⟩
  have hB1_Y5_ge : t1m - Yrem.card ≤ (B1.1 ∩ Y5).card := by
    have hsub : B1.1 ∩ Y ⊆ (B1.1 ∩ Y5) ∪ Yrem := fun y hy => by
      by_cases hy5 : y ∈ Y5
      · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hy).1, hy5⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp hy).2, hy5⟩)
    have := (card_le_card hsub).trans (card_union_le _ _); omega
  have hB2_Y5_ge : t2m - Yrem.card ≤ (B2.1 ∩ Y5).card := by
    have hsub : B2.1 ∩ Y ⊆ (B2.1 ∩ Y5) ∪ Yrem := fun y hy => by
      by_cases hy5 : y ∈ Y5
      · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hy).1, hy5⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp hy).2, hy5⟩)
    have := (card_le_card hsub).trans (card_union_le _ _); omega
  -- AY_F4 bounds: every q ∈ AY_F4 has q.1 ⊆ Y5, and every y ∈ Y5 is in some q ∈ AY_F4!
  have hAY_sub_Y5 : ∀ q ∈ AY_F4, q.1 ⊆ Y5 := fun q hq y hyq => by
    obtain ⟨hqA, hqF4, hqY⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hYeq ▸ hqY hyq, q, mem_filter.mpr ⟨hqA, hF4_eq ▸ hqF4, hYeq ▸ hqY⟩, hyq⟩
  have heAY_lo : (Y5.card + 1) / 2 ≤ AY_F4.card := by
    have hsub : Y5 ⊆ AY_F4.biUnion Prod.fst := fun y hy => by
      obtain ⟨_, q, hq, hyq⟩ := mem_filter.mp hy
      obtain ⟨hqA, hqF4, hqY⟩ := mem_filter.mp hq
      exact mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨hqA, hF4_eq.symm ▸ hqF4, hYeq.symm ▸ hqY⟩, hyq⟩
    have h1 := (card_le_card hsub).trans card_biUnion_le
    have h2 : ∑ q ∈ AY_F4, q.1.card = 2 * AY_F4.card := by
      have : ∀ q ∈ AY_F4, q.1.card = 2 := fun q hq => pair2 (hA.1 q (mem_filter.mp hq).1).1
      rw [sum_congr rfl this, sum_const, smul_eq_mul]; omega
    omega
  have heAY_hi : AY_F4.card ≤ c2 Y5.card - c2 (t1m - Yrem.card) - c2 (t2m - Yrem.card) := by
    -- Image of AY_F4 under Prod.fst, (B1 ∩ Y5).powersetCard 2, (B2 ∩ Y5).powersetCard 2 are pairwise disjoint subsets of Y5.powersetCard 2!
    let P_all := Y5.powersetCard 2
    let P_A := AY_F4.image Prod.fst
    let P_B1 := (B1.1 ∩ Y5).powersetCard 2
    let P_B2 := (B2.1 ∩ Y5).powersetCard 2
    have hPA_card : P_A.card = AY_F4.card := card_image_of_injOn fun q1 h1 q2 h2 heq => by
      by_contra hne
      have hdisj := (hA.2 q1 (mem_filter.mp h1).1 q2 (mem_filter.mp h2).1 hne).1
      exact hdisj heq
    have hPA_sub : P_A ⊆ P_all := fun e he => by
      obtain ⟨q, hq, rfl⟩ := mem_image.mp he
      exact mem_powersetCard.mpr ⟨hAY_sub_Y5 q hq, pair2 (hA.1 q (mem_filter.mp hq).1).1⟩
    have hPB1_sub : P_B1 ⊆ P_all := powersetCard_mono inter_subset_right
    have hPB2_sub : P_B2 ⊆ P_all := powersetCard_mono inter_subset_right
    have hdisj_AB : ∀ (B0 : ↑(Triples M)), Disjoint P_A ((B0.1 ∩ Y5).powersetCard 2) := fun B0 =>
      disjoint_left.mpr fun e heA heB => by
        obtain ⟨q, hq, rfl⟩ := mem_image.mp heA
        obtain ⟨hsubB, hc2⟩ := mem_powersetCard.mp heB
        have hsubB' : q.1 ⊆ B0.1 := hsubB.trans inter_subset_left
        have hqM : q.1 ∈ M := (mem_filter.mp (hA.1 q (mem_filter.mp hq).1).1).1
        have hq2 : q.1.card = 2 := (mem_filter.mp (hA.1 q (mem_filter.mp hq).1).1).2
        have hlin := QuadFrame.linear hL q.1 (QuadCore.subset hM hqM)
          B0.1 (QuadCore.subset hM (mem_filter.mp B0.2).1)
          (fun h => by have hcard := congrArg Finset.card h; have h3 := (mem_filter.mp B0.2).2; omega)
        rw [inter_eq_left.mpr hsubB', hc2] at hlin; omega
    have hdisj_B12 : Disjoint P_B1 P_B2 := disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨hs1, hc1⟩ := mem_powersetCard.mp h1
      obtain ⟨hs2, _⟩ := mem_powersetCard.mp h2
      have hne : B1 ≠ B2 := fun h => his_inj.ne (by decide) (hB1c.symm.trans (h ▸ hB2c))
      have hlin := QuadFrame.linear hL B1.1 (QuadCore.subset hM (mem_filter.mp B1.2).1)
        B2.1 (QuadCore.subset hM (mem_filter.mp B2.2).1) (fun h => hne (Subtype.ext h))
      have hsub : e ⊆ B1.1 ∩ B2.1 := subset_inter (hs1.trans inter_subset_left) (hs2.trans inter_subset_left)
      have := card_le_card hsub; omega
    have hsum := card_le_card (union_subset hPA_sub (union_subset hPB1_sub hPB2_sub))
    rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hdisj_AB B1, hdisj_AB B2⟩),
        card_union_of_disjoint hdisj_B12, hPA_card, card_powersetCard, card_powersetCard, card_powersetCard] at hsum
    rw [ny2_c2_eq_choose, ny2_c2_eq_choose, ny2_c2_eq_choose]
    have h1 := Nat.choose_le_choose 2 hB1_Y5_ge
    have h2 := Nat.choose_le_choose 2 hB2_Y5_ge
    omega
  have hindep : ∀ y ∈ Y5, ∀ y' ∈ Y5, ({y, y'} : B) ∉ remaining M A := fun y hy y' hy' =>
    a1a0_y5_indep hM hc hA hmin hrx hacx htdx hp0A hxp0 hf0x hw0p0 hw0x hf0w0 hy hy'
  have hdeg4 : ∀ y ∈ Y5, 4 ≤ (nb (remaining M A) y ∩ W).card + (nb (remaining M A) y ∩ Yrem).card := fun y hy => by
    have hr5 := (hy5p y hy).1
    have hxy : x ∈ nb (remaining M A) y := mem_nb.mpr (by rw [Finset.pair_comm]; exact mem_nb.mp (hYeq ▸ hY5_sub hy))
    have hsub : (nb (remaining M A) y).erase x ⊆ (nb (remaining M A) y ∩ W) ∪ (nb (remaining M A) y ∩ Yrem) := fun z hz => by
      obtain ⟨hzx, hznb⟩ := mem_erase.mp hz
      rcases mem_union.mp (hun_V ▸ mem_univ z) with h1 | h2
      · rcases mem_insert.mp h1 with rfl | hzY
        · exact (hzx rfl).elim
        · have hz_nY5 : z ∉ Y5 := fun hz5 => hindep y hy z hz5 (mem_nb.mp hznb)
          exact mem_union_right _ (mem_inter.mpr ⟨hznb, mem_sdiff.mpr ⟨hzY, hz_nY5⟩⟩)
      · exact mem_union_left _ (mem_inter.mpr ⟨hznb, h2⟩)
    have hc1 := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_erase_of_mem hxy] at hc1
    have hyr := (hy5p y hy).1
    have hnb_y : (nb (remaining M A) y).card = rdeg M A y := by
      unfold rdeg; exact nb_card (fun e he => pair2 (mem_sdiff.mp he).1) y
    omega
  exact ⟨hY5_sub, hY5_le6, hYrem_c, hpart, hB1_Y5_ge.trans (card_le_card hB1_Y5_sub),
    hB2_Y5_ge.trans (card_le_card hB2_Y5_sub), heAY_lo, heAY_hi, hindep, hdeg4⟩

-- Helper: Y5-to-W and Y5-to-Yrem edge accounting (ryN0P, ryTotP, s0, needN0, need, minZ0, minZ, u3Y, sumAcMin)!
set_option maxHeartbeats 4000000 in
private lemma ny2_Y5_edge_bounds {L M : S} (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hrx : rdeg M A x = 6) (hacx : ac A x = 3) (htdx : td M x = 1)
    {p0 : Entry} (hp0A : p0 ∈ A) (hxp0 : x ∈ p0.1)
    {ws : Fin 5 → V} (hws_inj : Function.Injective ws)
    {is : Fin 4 → I} (his_inj : Function.Injective is)
    {f0 : I} (hf0x : f0 ∉ used c A x) (hf0w0 : f0 ∉ used c A (ws 0))
    (hp0_eq : p0 = ({x, ws 0}, is 0))
    {Y W : B} (hYeq : Y = nb (remaining M A) x) (hYcard : Y.card = 6)
    (hWeq : W = {ws 0, ws 1, ws 2, ws 3, ws 4}) (hdisj_YW : Disjoint Y W) (hxW : x ∉ W)
    {F4 U3 : Finset I} (hF4_eq : F4 = a1a0_F4 M c A x p0) (hF4_c : F4.card = 4)
    (hU3_eq : U3 = {is 1, is 2, is 3})
    (hdisj_FU : Disjoint F4 U3) (hFU_univ : F4 ∪ U3 = univ)
    (hF4_Y : ∀ y ∈ Y, F4 ⊆ used c A y)
    {uV nwHiV : Fin 5 → Nat}
    (huV_lt : ∀ k : Fin 5, uV k < 8)
    (huV_bits : ∀ (k : Fin 5) (j : Fin 3), bit (uV k) j.1 = decide (is ⟨j.1 + 1, by omega⟩ ∈ used c A (ws k)))
    (hnwHi : ∀ k : Fin 5, (nb (remaining M A) (ws k) ∩ Y).card ≤ nwHiV k)
    {pV : Fin 5 → Nat}
    {s034Cap : Nat}
    (hs034 : (if pV 3 == 0 then (nb (remaining M A) (ws 3) ∩ a1a0_Y5 M c A x p0).card else 0) +
             (if pV 4 == 0 then (nb (remaining M A) (ws 4) ∩ a1a0_Y5 M c A x p0).card else 0) ≤ s034Cap)
    (hdeg4 : ∀ y ∈ a1a0_Y5 M c A x p0, 4 ≤ (nb (remaining M A) y ∩ W).card + (nb (remaining M A) y ∩ (Y \ a1a0_Y5 M c A x p0)).card) :
    let Y5 := a1a0_Y5 M c A x p0
    let Yrem := Y \ Y5
    let Y5_0 := Y5.filter fun y => is 1 ∉ used c A y ∧ is 2 ∉ used c A y ∧ is 3 ∉ used c A y
    let Y5_1 := Y5.filter fun y => is 1 ∈ used c A y
    let Y5_2 := Y5.filter fun y => is 2 ∈ used c A y
    let Y5_3 := Y5.filter fun y => is 3 ∈ used c A y
    let nY5 := Y5.card; let yRem := Yrem.card
    let kE0 := Y5_1.card; let kE1 := Y5_2.card; let kE2 := Y5_3.card; let n0 := Y5_0.card
    let capN0 (k : Fin 5) : Nat := if uV k == 7 then minN n0 (nwHiV k) else 0
    let capTot (k : Fin 5) : Nat :=
      if uV k == 7 then minN nY5 (nwHiV k) else if uV k == 6 then minN kE0 (nwHiV k)
      else if uV k == 5 then minN kE1 (nwHiV k) else if uV k == 3 then minN kE2 (nwHiV k) else 0
    let ryN0P := ∑ k : Fin 5, if Nat.blt 0 (pV k) then capN0 k else 0
    let ryTotP := ∑ k : Fin 5, if Nat.blt 0 (pV k) then capTot k else 0
    let ryN0_0 := (∑ k : Fin 3, if pV ⟨k.1, by omega⟩ == 0 then capN0 ⟨k.1, by omega⟩ else 0) +
      minN ((if pV 3 == 0 then capN0 3 else 0) + (if pV 4 == 0 then capN0 4 else 0)) s034Cap
    let ryTot_0 := (∑ k : Fin 3, if pV ⟨k.1, by omega⟩ == 0 then capTot ⟨k.1, by omega⟩ else 0) +
      minN ((if pV 3 == 0 then capTot 3 else 0) + (if pV 4 == 0 then capTot 4 else 0)) s034Cap
    let s0_act := ∑ k : Fin 5, if pV k == 0 then (nb (remaining M A) (ws k) ∩ Y5).card else 0
    let needN0_act := ∑ y ∈ Y5_0, (nb (remaining M A) y ∩ Yrem).card
    let need_act := ∑ y ∈ Y5, (nb (remaining M A) y ∩ Yrem).card
    let Z0 := Yrem.filter fun z => (nb (remaining M A) z ∩ Y5_0).Nonempty
    let Zall := Yrem.filter fun z => (nb (remaining M A) z ∩ Y5).Nonempty
    (∀ k : Fin 5, (nb (remaining M A) (ws k) ∩ Y5_0).card ≤ capN0 k ∧ (nb (remaining M A) (ws k) ∩ Y5).card ≤ capTot k) ∧
    s0_act ≤ ryTot_0 ∧
    4 * n0 - ryN0P - minN s0_act ryN0_0 ≤ needN0_act ∧
    4 * nY5 - ryTotP - s0_act ≤ need_act ∧
    needN0_act ≤ minN n0 2 * yRem ∧
    need_act ≤ minN nY5 3 * yRem ∧
    (needN0_act + 1) / 2 ≤ Z0.card ∧
    (need_act + 2) / 3 ≤ Zall.card ∧
    (∀ z ∈ Z0, (used c A z ∩ U3).card = 3 ∧ 4 + (nb (remaining M A) z ∩ Y5_0).card ≤ ac A z) ∧
    (∀ z ∈ Zall, 2 ≤ (used c A z ∩ U3).card ∧ 2 + (nb (remaining M A) z ∩ Y5).card ≤ ac A z) ∧
    (Z0.card = 0 → need_act ≤ Zall.card * minN 3 (kE0 + kE1 + kE2)) := by
  intro Y5 Yrem Y5_0 Y5_1 Y5_2 Y5_3 nY5 yRem kE0 kE1 kE2 n0 capN0 capTot ryN0P ryTotP ryN0_0 ryTot_0
    s0_act needN0_act need_act Z0 Zall
  have hY5_sub : Y5 ⊆ Y := by rw [hYeq]; exact filter_subset _ _
  have hw0p0 : ws 0 ∈ p0.1 := by rw [hp0_eq]; simp
  have hw0x : ws 0 ≠ x := fun h => hxW (h ▸ (by rw [hWeq]; simp))
  have hy5p : ∀ y ∈ Y5, 5 ≤ rdeg M A y ∧ (used c A y ∩ U3).card ≤ 1 ∧ 2 ≤ ac A y ∧ 7 ≤ pd M y := fun y hy => by
    have hp := a1a0_y5_props hM hc hA hmin hrx hacx htdx hp0A hxp0 hf0x hw0p0 hw0x hf0w0 hy
    have hsd : used c A y \ a1a0_F4 M c A x p0 = used c A y ∩ U3 := by
      ext col; simp only [mem_sdiff, mem_inter]; rw [← hF4_eq]
      have hu := mem_union.mp (hFU_univ ▸ mem_univ col); have hd := disjoint_left.mp hdisj_FU; tauto
    rw [hsd] at hp; exact hp
  -- Bit-characterization for uV k
  have huV_val : ∀ (n : Nat), n < 8 →
      ((n = 7 ↔ bit n 0 = true ∧ bit n 1 = true ∧ bit n 2 = true) ∧
       (n = 6 ↔ bit n 0 = false ∧ bit n 1 = true ∧ bit n 2 = true) ∧
       (n = 5 ↔ bit n 0 = true ∧ bit n 1 = false ∧ bit n 2 = true) ∧
       (n = 3 ↔ bit n 0 = true ∧ bit n 1 = true ∧ bit n 2 = false)) := by
    have hd : ∀ m : Fin 8,
      ((m.1 = 7 ↔ bit m.1 0 = true ∧ bit m.1 1 = true ∧ bit m.1 2 = true) ∧
       (m.1 = 6 ↔ bit m.1 0 = false ∧ bit m.1 1 = true ∧ bit m.1 2 = true) ∧
       (m.1 = 5 ↔ bit m.1 0 = true ∧ bit m.1 1 = false ∧ bit m.1 2 = true) ∧
       (m.1 = 3 ↔ bit m.1 0 = true ∧ bit m.1 1 = true ∧ bit m.1 2 = false)) := by decide
    intro n hn; exact hd ⟨n, hn⟩
  -- Per-w bounds on (nb E (ws k) ∩ Y5_0) and (nb E (ws k) ∩ Y5)
  have hcap_k : ∀ k : Fin 5, (nb (remaining M A) (ws k) ∩ Y5_0).card ≤ capN0 k ∧ (nb (remaining M A) (ws k) ∩ Y5).card ≤ capTot k := fun k => by
    have hnw_le : (nb (remaining M A) (ws k) ∩ Y5).card ≤ nwHiV k :=
      (card_le_card (inter_subset_inter Subset.rfl hY5_sub)).trans (hnwHi k)
    have hnw0_le : (nb (remaining M A) (ws k) ∩ Y5_0).card ≤ nwHiV k :=
      (card_le_card (inter_subset_inter Subset.rfl (filter_subset _ _))).trans hnw_le
    have hcover : ∀ y ∈ nb (remaining M A) (ws k) ∩ Y5, ∀ j : Fin 3,
        is ⟨j.1 + 1, by omega⟩ ∈ used c A y ∨ bit (uV k) j.1 = true := fun y hy j => by
      have he : ({ws k, y} : B) ∈ remaining M A := mem_nb.mp (mem_inter.mp hy).1
      have hun := no_add hA hmin he
      rcases mem_union.mp (hun ▸ mem_univ (is ⟨j.1 + 1, by omega⟩)) with h1 | h2
      · right; rw [huV_bits k j, decide_eq_true_eq]; exact h1
      · left; exact h2
    have h0 : (nb (remaining M A) (ws k) ∩ Y5_0).card ≤ capN0 k := by
      dsimp only [capN0]; split_ifs with h7
      · rw [minN_eq]; exact le_min (card_le_card inter_subset_right) hnw0_le
      · rw [Nat.le_zero, card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro y hy
        obtain ⟨hnb, hy0⟩ := mem_inter.mp hy
        obtain ⟨hy5, hn1, hn2, hn3⟩ := mem_filter.mp hy0
        have hb0 := (hcover y (mem_inter.mpr ⟨hnb, hy5⟩) 0).resolve_left hn1
        have hb1 := (hcover y (mem_inter.mpr ⟨hnb, hy5⟩) 1).resolve_left hn2
        have hb2 := (hcover y (mem_inter.mpr ⟨hnb, hy5⟩) 2).resolve_left hn3
        exact absurd (beq_iff_eq.mpr ((huV_val (uV k) (huV_lt k)).1.mpr ⟨hb0, hb1, hb2⟩)) h7
    have htot : (nb (remaining M A) (ws k) ∩ Y5).card ≤ capTot k := by
      dsimp only [capTot]
      by_cases h7 : uV k = 7
      · simp only [h7, beq_self_eq_true, ↓reduceIte, minN_eq]
        exact le_min (card_le_card inter_subset_right) hnw_le
      · rw [if_neg (by simp [h7])]
        by_cases h6 : uV k = 6
        · simp only [h6, beq_self_eq_true, ↓reduceIte, minN_eq]
          have hsub : nb (remaining M A) (ws k) ∩ Y5 ⊆ Y5_1 := fun y hy => by
            have hb0 : bit (uV k) 0 = false := ((huV_val (uV k) (huV_lt k)).2.1.mp h6).1
            exact mem_filter.mpr ⟨(mem_inter.mp hy).2, (hcover y hy 0).resolve_right (by change bit (uV k) 0 ≠ true; rw [hb0]; decide)⟩
          exact le_min (card_le_card hsub) hnw_le
        · rw [if_neg (by simp [h6])]
          by_cases h5 : uV k = 5
          · simp only [h5, beq_self_eq_true, ↓reduceIte, minN_eq]
            have hsub : nb (remaining M A) (ws k) ∩ Y5 ⊆ Y5_2 := fun y hy => by
              have hb1 : bit (uV k) 1 = false := ((huV_val (uV k) (huV_lt k)).2.2.1.mp h5).2.1
              exact mem_filter.mpr ⟨(mem_inter.mp hy).2, (hcover y hy 1).resolve_right (by change bit (uV k) 1 ≠ true; rw [hb1]; decide)⟩
            exact le_min (card_le_card hsub) hnw_le
          · rw [if_neg (by simp [h5])]
            by_cases h3 : uV k = 3
            · simp only [h3, beq_self_eq_true, ↓reduceIte, minN_eq]
              have hsub : nb (remaining M A) (ws k) ∩ Y5 ⊆ Y5_3 := fun y hy => by
                have hb2 : bit (uV k) 2 = false := ((huV_val (uV k) (huV_lt k)).2.2.2.mp h3).2.2
                exact mem_filter.mpr ⟨(mem_inter.mp hy).2, (hcover y hy 2).resolve_right (by change bit (uV k) 2 ≠ true; rw [hb2]; decide)⟩
              exact le_min (card_le_card hsub) hnw_le
            · rw [if_neg (by simp [h3])]
              rw [Nat.le_zero, card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro y hy
              -- uV k ∉ {7, 6, 5, 3} => at least 2 bits of uV k are false, so y uses >= 2 colors in U3, contradicting hy5p!
              have hpop : pop3 (uV k) ≤ 1 := by
                have hd : ∀ m : Fin 8, m.1 ≠ 7 → m.1 ≠ 6 → m.1 ≠ 5 → m.1 ≠ 3 → pop3 m.1 ≤ 1 := by decide
                exact hd ⟨uV k, huV_lt k⟩ h7 h6 h5 h3
              have h2f : ∃ a b : Fin 3, a ≠ b ∧ bit (uV k) a.1 = false ∧ bit (uV k) b.1 = false := by
                have hd : ∀ m : Fin 8, pop3 m.1 ≤ 1 →
                    (bit m.1 0 = false ∧ bit m.1 1 = false) ∨ (bit m.1 0 = false ∧ bit m.1 2 = false) ∨ (bit m.1 1 = false ∧ bit m.1 2 = false) := by decide
                rcases hd ⟨uV k, huV_lt k⟩ hpop with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact ⟨0, 1, by decide, h1, h2⟩
                · exact ⟨0, 2, by decide, h1, h2⟩
                · exact ⟨1, 2, by decide, h1, h2⟩
              obtain ⟨a, b, hab, ha, hb⟩ := h2f
              have hya := (hcover y hy a).resolve_right (by rw [ha]; decide)
              have hyb := (hcover y hy b).resolve_right (by rw [hb]; decide)
              have hne : is ⟨a.1 + 1, by omega⟩ ≠ is ⟨b.1 + 1, by omega⟩ := his_inj.ne (by intro h; apply hab; apply Fin.ext; have := Fin.mk.inj h; omega)
              have hsub : ({is ⟨a.1 + 1, by omega⟩, is ⟨b.1 + 1, by omega⟩} : Finset I) ⊆ used c A y ∩ U3 := by
                intro col hcol; simp only [mem_insert, mem_singleton] at hcol
                rcases hcol with rfl | rfl
                · exact mem_inter.mpr ⟨hya, by rw [hU3_eq]; fin_cases a <;> simp⟩
                · exact mem_inter.mpr ⟨hyb, by rw [hU3_eq]; fin_cases b <;> simp⟩
              have := (card_le_card hsub).trans (hy5p y (mem_inter.mp hy).2).2.1
              rw [card_pair hne] at this; omega
    exact ⟨h0, htot⟩
  -- Double-count edges between S ⊆ Y5 and W!
  have hdc_W : ∀ S : Finset V, S ⊆ Y5 →
      ∑ y ∈ S, (nb (remaining M A) y ∩ W).card = ∑ k : Fin 5, (nb (remaining M A) (ws k) ∩ S).card := fun S _ => by
    have hW_eq : ∑ k : Fin 5, (nb (remaining M A) (ws k) ∩ S).card = ∑ w ∈ W, (nb (remaining M A) w ∩ S).card := by
      rw [hWeq, Fin.sum_univ_five]
      rw [sum_insert (by simp [hws_inj.ne (by decide : (0 : Fin 5) ≠ 1), hws_inj.ne (by decide : (0 : Fin 5) ≠ 2), hws_inj.ne (by decide : (0 : Fin 5) ≠ 3), hws_inj.ne (by decide : (0 : Fin 5) ≠ 4)]),
          sum_insert (by simp [hws_inj.ne (by decide : (1 : Fin 5) ≠ 2), hws_inj.ne (by decide : (1 : Fin 5) ≠ 3), hws_inj.ne (by decide : (1 : Fin 5) ≠ 4)]),
          sum_insert (by simp [hws_inj.ne (by decide : (2 : Fin 5) ≠ 3), hws_inj.ne (by decide : (2 : Fin 5) ≠ 4)]),
          sum_pair (hws_inj.ne (by decide : (3 : Fin 5) ≠ 4))]; omega
    rw [hW_eq]
    have h1 : ∀ y ∈ S, (nb (remaining M A) y ∩ W).card = ∑ w ∈ W, if ({y, w} : B) ∈ remaining M A then 1 else 0 := fun y _ => by
      rw [card_eq_sum_ones, ← sum_filter]; congr 1; ext w; simp [mem_inter, mem_nb, and_comm]
    have h2 : ∀ w ∈ W, (nb (remaining M A) w ∩ S).card = ∑ y ∈ S, if ({y, w} : B) ∈ remaining M A then 1 else 0 := fun w _ => by
      rw [card_eq_sum_ones, ← sum_filter]; congr 1; ext y; simp only [mem_inter, mem_nb, mem_filter]; rw [Finset.pair_comm]; exact and_comm
    rw [sum_congr rfl h1, sum_congr rfl h2, sum_comm]
  have hs0_le : s0_act ≤ ryTot_0 := by
    dsimp only [s0_act, ryTot_0]; rw [Fin.sum_univ_five, Fin.sum_univ_three, minN_eq]
    have c0 := (hcap_k 0).2; have c1 := (hcap_k 1).2; have c2 := (hcap_k 2).2
    have c3 := (hcap_k 3).2; have c4 := (hcap_k 4).2
    have h34 : (if pV 3 == 0 then (nb (remaining M A) (ws 3) ∩ Y5).card else 0) +
               (if pV 4 == 0 then (nb (remaining M A) (ws 4) ∩ Y5).card else 0) ≤
               min ((if pV 3 == 0 then capTot 3 else 0) + (if pV 4 == 0 then capTot 4 else 0)) s034Cap :=
      le_min (by split_ifs <;> omega) hs034
    change (if pV 0 == 0 then (nb (remaining M A) (ws 0) ∩ Y5).card else 0) +
           (if pV 1 == 0 then (nb (remaining M A) (ws 1) ∩ Y5).card else 0) +
           (if pV 2 == 0 then (nb (remaining M A) (ws 2) ∩ Y5).card else 0) +
           (if pV 3 == 0 then (nb (remaining M A) (ws 3) ∩ Y5).card else 0) +
           (if pV 4 == 0 then (nb (remaining M A) (ws 4) ∩ Y5).card else 0) ≤
           (if pV 0 == 0 then capTot 0 else 0) + (if pV 1 == 0 then capTot 1 else 0) +
           (if pV 2 == 0 then capTot 2 else 0) +
           min ((if pV 3 == 0 then capTot 3 else 0) + (if pV 4 == 0 then capTot 4 else 0)) s034Cap
    split_ifs at * <;> omega
  have hneed_ge : 4 * nY5 - ryTotP - s0_act ≤ need_act := by
    have hsum := sum_le_sum hdeg4
    rw [sum_const, smul_eq_mul, sum_add_distrib, hdc_W Y5 Subset.rfl] at hsum
    have hsplit : ∑ k : Fin 5, (nb (remaining M A) (ws k) ∩ Y5).card ≤ ryTotP + s0_act := by
      dsimp only [ryTotP, s0_act]; rw [← sum_add_distrib]
      apply sum_le_sum; intro k _
      have ck := (hcap_k k).2
      by_cases hp0 : pV k = 0
      · simp [hp0, Nat.blt_eq]
      · simp [hp0, Nat.blt_eq, Nat.pos_of_ne_zero hp0, ck]
    dsimp only [need_act, nY5, Yrem, Y5] at *; omega
  have hneedN0_ge : 4 * n0 - ryN0P - minN s0_act ryN0_0 ≤ needN0_act := by
    have hsum : ∑ _y ∈ Y5_0, 4 ≤ ∑ y ∈ Y5_0, ((nb (remaining M A) y ∩ W).card + (nb (remaining M A) y ∩ (Y \ Y5)).card) :=
      sum_le_sum (fun y hy => hdeg4 y (mem_filter.mp hy).1)
    rw [sum_const, smul_eq_mul, sum_add_distrib, hdc_W Y5_0 (filter_subset _ _)] at hsum
    have h0_le_tot : ∀ k : Fin 5, (nb (remaining M A) (ws k) ∩ Y5_0).card ≤ (nb (remaining M A) (ws k) ∩ Y5).card :=
      fun k => card_le_card (inter_subset_inter Subset.rfl (filter_subset _ _))
    have hs0_n0 : (∑ k : Fin 5, if pV k == 0 then (nb (remaining M A) (ws k) ∩ Y5_0).card else 0) ≤ minN s0_act ryN0_0 := by
      rw [minN_eq]; refine le_min (sum_le_sum fun k _ => by split_ifs; exact h0_le_tot k; exact le_rfl) ?_
      dsimp only [ryN0_0]; rw [Fin.sum_univ_five, Fin.sum_univ_three, minN_eq]
      have c0 := (hcap_k 0).1; have c1 := (hcap_k 1).1; have c2 := (hcap_k 2).1
      have c3 := (hcap_k 3).1; have c4 := (hcap_k 4).1
      have t3 := h0_le_tot 3; have t4 := h0_le_tot 4
      have hs034' : (if pV 3 == 0 then (nb (remaining M A) (ws 3) ∩ Y5).card else 0) +
                    (if pV 4 == 0 then (nb (remaining M A) (ws 4) ∩ Y5).card else 0) ≤ s034Cap := hs034
      have h34 : (if pV 3 == 0 then (nb (remaining M A) (ws 3) ∩ Y5_0).card else 0) +
                 (if pV 4 == 0 then (nb (remaining M A) (ws 4) ∩ Y5_0).card else 0) ≤
                 min ((if pV 3 == 0 then capN0 3 else 0) + (if pV 4 == 0 then capN0 4 else 0)) s034Cap :=
        le_min (by split_ifs <;> omega) (by split_ifs at hs034' ⊢ <;> omega)
      change (if pV 0 == 0 then (nb (remaining M A) (ws 0) ∩ Y5_0).card else 0) +
             (if pV 1 == 0 then (nb (remaining M A) (ws 1) ∩ Y5_0).card else 0) +
             (if pV 2 == 0 then (nb (remaining M A) (ws 2) ∩ Y5_0).card else 0) +
             (if pV 3 == 0 then (nb (remaining M A) (ws 3) ∩ Y5_0).card else 0) +
             (if pV 4 == 0 then (nb (remaining M A) (ws 4) ∩ Y5_0).card else 0) ≤
             (if pV 0 == 0 then capN0 0 else 0) + (if pV 1 == 0 then capN0 1 else 0) +
             (if pV 2 == 0 then capN0 2 else 0) +
             min ((if pV 3 == 0 then capN0 3 else 0) + (if pV 4 == 0 then capN0 4 else 0)) s034Cap
      have h0 : (if pV 0 == 0 then (nb (remaining M A) (ws 0) ∩ Y5_0).card else 0) ≤ (if pV 0 == 0 then capN0 0 else 0) := by split_ifs <;> omega
      have h1 : (if pV 1 == 0 then (nb (remaining M A) (ws 1) ∩ Y5_0).card else 0) ≤ (if pV 1 == 0 then capN0 1 else 0) := by split_ifs <;> omega
      have h2 : (if pV 2 == 0 then (nb (remaining M A) (ws 2) ∩ Y5_0).card else 0) ≤ (if pV 2 == 0 then capN0 2 else 0) := by split_ifs <;> omega
      omega
    have hsplit : ∑ k : Fin 5, (nb (remaining M A) (ws k) ∩ Y5_0).card ≤
        ryN0P + ∑ k : Fin 5, if pV k == 0 then (nb (remaining M A) (ws k) ∩ Y5_0).card else 0 := by
      dsimp only [ryN0P]; rw [← sum_add_distrib]
      apply sum_le_sum; intro k _
      have ck := (hcap_k k).1
      by_cases hp0 : pV k = 0
      · simp [hp0, Nat.blt_eq]
      · simp [hp0, Nat.blt_eq, Nat.pos_of_ne_zero hp0, ck]
    dsimp only [needN0_act, n0, Yrem, Y5] at *; omega
  -- Properties of z ∈ Z0 and z ∈ Zall!
  have hz_common : ∀ z ∈ Yrem, x ∈ nb (remaining M A) z ∧ (nb (remaining M A) z ∩ Y5).card + 1 ≤ rdeg M A z := fun z hz => by
    have hzY : z ∈ Y := (mem_sdiff.mp hz).1
    have hxz : x ∈ nb (remaining M A) z := mem_nb.mpr (by rw [Finset.pair_comm]; exact mem_nb.mp (hYeq ▸ hzY))
    have hx_nY5 : x ∉ nb (remaining M A) z ∩ Y5 := fun h => by
      have hxY' : x ∈ Y := hY5_sub (mem_inter.mp h).2
      have hxx := mem_nb.mp (hYeq ▸ hxY')
      have := pair2 (mem_sdiff.mp hxx).1; simp at this
    have hsub : insert x (nb (remaining M A) z ∩ Y5) ⊆ nb (remaining M A) z := insert_subset hxz inter_subset_left
    have hc1 := card_le_card hsub; rw [card_insert_of_notMem hx_nY5] at hc1
    have hnb_z : (nb (remaining M A) z).card = rdeg M A z := by
      unfold rdeg; exact nb_card (fun e he => pair2 (mem_sdiff.mp he).1) z
    rw [hnb_z] at hc1
    exact ⟨hxz, hc1⟩
  have hZ0_ok : ∀ z ∈ Z0, (used c A z ∩ U3).card = 3 ∧ 4 + (nb (remaining M A) z ∩ Y5_0).card ≤ ac A z ∧ (nb (remaining M A) z ∩ Y5_0).card ≤ 2 := fun z hz => by
    obtain ⟨hzR, y, hy⟩ := mem_filter.mp hz
    obtain ⟨hyz, hy0⟩ := mem_inter.mp hy
    obtain ⟨hy5, hn1, hn2, hn3⟩ := mem_filter.mp hy0
    have he : ({z, y} : B) ∈ remaining M A := mem_nb.mp hyz
    have hun := no_add hA hmin he
    have hU3_sub : U3 ⊆ used c A z := fun col hcol => by
      rw [hU3_eq] at hcol
      rcases (show col = is 1 ∨ col = is 2 ∨ col = is 3 by simpa using hcol) with rfl | rfl | rfl
      · exact (mem_union.mp (hun ▸ mem_univ _)).resolve_right hn1
      · exact (mem_union.mp (hun ▸ mem_univ _)).resolve_right hn2
      · exact (mem_union.mp (hun ▸ mem_univ _)).resolve_right hn3
    have hU3_c : U3.card = 3 := by
      rw [hU3_eq, card_insert_of_notMem (by simp [his_inj.ne (by decide : (1 : Fin 4) ≠ 2), his_inj.ne (by decide : (1 : Fin 4) ≠ 3)]),
          card_pair (his_inj.ne (by decide : (2 : Fin 4) ≠ 3))]
    have hu_int : (used c A z ∩ U3).card = 3 := by rw [inter_eq_right.mpr hU3_sub, hU3_c]
    have hu7 : (used c A z).card = 7 := by
      have hF4z := hF4_Y z (mem_sdiff.mp hzR).1
      have := card_le_card (union_subset hF4z hU3_sub)
      rw [card_union_of_disjoint hdisj_FU, hF4_c, hU3_c] at this
      have hle7 := (card_le_card (subset_univ (used c A z))).trans (by rw [card_univ, Fintype.card_fin])
      omega
    have hru10 := rdeg_add_used_le_ten hM hc hA z
    have hdb := d_bound hM z; have huc := used_card hc hA z; have hrac := residual_split hA z
    have hnb0_le : (nb (remaining M A) z ∩ Y5_0).card ≤ (nb (remaining M A) z ∩ Y5).card :=
      card_le_card (inter_subset_inter Subset.rfl (filter_subset _ _))
    have hrz := (hz_common z hzR).2
    exact ⟨hu_int, by omega, by omega⟩
  have hZall_ok : ∀ z ∈ Zall, 2 ≤ (used c A z ∩ U3).card ∧ 2 + (nb (remaining M A) z ∩ Y5).card ≤ ac A z ∧ (nb (remaining M A) z ∩ Y5).card ≤ 3 := fun z hz => by
    obtain ⟨hzR, y, hy⟩ := mem_filter.mp hz
    obtain ⟨hyz, hy5⟩ := mem_inter.mp hy
    have he : ({z, y} : B) ∈ remaining M A := mem_nb.mp hyz
    have hun := no_add hA hmin he
    have hU3_c : U3.card = 3 := by
      rw [hU3_eq, card_insert_of_notMem (by simp [his_inj.ne (by decide : (1 : Fin 4) ≠ 2), his_inj.ne (by decide : (1 : Fin 4) ≠ 3)]),
          card_pair (his_inj.ne (by decide : (2 : Fin 4) ≠ 3))]
    have hcov : U3 ⊆ (used c A z ∩ U3) ∪ (used c A y ∩ U3) := fun col hcol => by
      rcases mem_union.mp (hun ▸ mem_univ col) with h1 | h2
      · exact mem_union_left _ (mem_inter.mpr ⟨h1, hcol⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨h2, hcol⟩)
    have hu_int : 2 ≤ (used c A z ∩ U3).card := by
      have := (card_le_card hcov).trans (card_union_le _ _); have hy1 := (hy5p y hy5).2.1; omega
    have hu6 : 6 ≤ (used c A z).card := by
      have hF4z := hF4_Y z (mem_sdiff.mp hzR).1
      have := card_le_card (union_subset hF4z (inter_subset_left (s₁ := used c A z) (s₂ := U3)))
      rw [card_union_of_disjoint (Disjoint.mono_right inter_subset_right hdisj_FU), hF4_c] at this; omega
    have hru10 := rdeg_add_used_le_ten hM hc hA z
    have hdb := d_bound hM z; have huc := used_card hc hA z; have hrac := residual_split hA z
    have hrz := (hz_common z hzR).2
    exact ⟨hu_int, by omega, by omega⟩
  -- Double-count needN0_act and need_act from Yrem side!
  have hdc_Yrem : ∀ S : Finset V, ∑ y ∈ S, (nb (remaining M A) y ∩ Yrem).card = ∑ z ∈ Yrem, (nb (remaining M A) z ∩ S).card := fun S => by
    have h1 : ∀ y ∈ S, (nb (remaining M A) y ∩ Yrem).card = ∑ z ∈ Yrem, if ({y, z} : B) ∈ remaining M A then 1 else 0 := fun y _ => by
      rw [card_eq_sum_ones, ← sum_filter]; congr 1; ext z; simp [mem_inter, mem_nb, and_comm]
    have h2 : ∀ z ∈ Yrem, (nb (remaining M A) z ∩ S).card = ∑ y ∈ S, if ({y, z} : B) ∈ remaining M A then 1 else 0 := fun z _ => by
      rw [card_eq_sum_ones, ← sum_filter]; congr 1; ext y; simp only [mem_inter, mem_nb, mem_filter]; rw [Finset.pair_comm]; exact and_comm
    rw [sum_congr rfl h1, sum_congr rfl h2, sum_comm]
  have hneedN0_ub : needN0_act ≤ minN n0 2 * yRem ∧ (needN0_act + 1) / 2 ≤ Z0.card := by
    have hsum_eq : needN0_act = ∑ z ∈ Z0, (nb (remaining M A) z ∩ Y5_0).card := by
      dsimp only [needN0_act]; rw [hdc_Yrem Y5_0]
      symm; apply sum_subset (filter_subset _ _); intro z hzR hnot
      rw [card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro y hy
      exact hnot (mem_filter.mpr ⟨hzR, y, hy⟩)
    have hle_2Z0 : needN0_act ≤ 2 * Z0.card := by
      rw [hsum_eq]; exact (sum_le_sum fun z hz => (hZ0_ok z hz).2.2).trans (by rw [sum_const, smul_eq_mul]; omega)
    have hle_min : needN0_act ≤ minN n0 2 * yRem := by
      rw [hsum_eq, minN_eq]
      have h1 : ∑ z ∈ Z0, (nb (remaining M A) z ∩ Y5_0).card ≤ ∑ z ∈ Z0, min n0 2 :=
        sum_le_sum fun z hz => le_min (card_le_card inter_subset_right) (hZ0_ok z hz).2.2
      rw [sum_const, smul_eq_mul] at h1
      have hZ0_le : Z0.card ≤ yRem := card_le_card (filter_subset _ _)
      exact h1.trans (by rw [mul_comm Z0.card]; exact Nat.mul_le_mul_left _ hZ0_le)
    exact ⟨hle_min, by omega⟩
  have hneed_ub : need_act ≤ minN nY5 3 * yRem ∧ (need_act + 2) / 3 ≤ Zall.card := by
    have hsum_eq : need_act = ∑ z ∈ Zall, (nb (remaining M A) z ∩ Y5).card := by
      dsimp only [need_act]; rw [hdc_Yrem Y5]
      symm; apply sum_subset (filter_subset _ _); intro z hzR hnot
      rw [card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro y hy
      exact hnot (mem_filter.mpr ⟨hzR, y, hy⟩)
    have hle_3Z : need_act ≤ 3 * Zall.card := by
      rw [hsum_eq]; exact (sum_le_sum fun z hz => (hZall_ok z hz).2.2).trans (by rw [sum_const, smul_eq_mul, mul_comm])
    have hle_min : need_act ≤ minN nY5 3 * yRem := by
      rw [hsum_eq, minN_eq]
      have h1 : ∑ z ∈ Zall, (nb (remaining M A) z ∩ Y5).card ≤ ∑ z ∈ Zall, min nY5 3 :=
        sum_le_sum fun z hz => le_min (card_le_card inter_subset_right) (hZall_ok z hz).2.2
      rw [sum_const, smul_eq_mul] at h1
      have hZ_le : Zall.card ≤ yRem := card_le_card (filter_subset _ _)
      exact h1.trans (by rw [mul_comm Zall.card]; exact Nat.mul_le_mul_left _ hZ_le)
    exact ⟨hle_min, by omega⟩
  have hzNoZ0 : Z0.card = 0 → need_act ≤ Zall.card * minN 3 (kE0 + kE1 + kE2) := fun hZ0e => by
    have hsum_eq : need_act = ∑ z ∈ Zall, (nb (remaining M A) z ∩ Y5).card := by
      dsimp only [need_act]; rw [hdc_Yrem Y5]
      symm; apply sum_subset (filter_subset _ _); intro z hzR hnot
      rw [card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro y hy
      exact hnot (mem_filter.mpr ⟨hzR, y, hy⟩)
    rw [hsum_eq, minN_eq]
    have hle : ∑ z ∈ Zall, (nb (remaining M A) z ∩ Y5).card ≤ ∑ z ∈ Zall, min 3 (kE0 + kE1 + kE2) := by
      apply sum_le_sum; intro z hz
      have h3 := (hZall_ok z hz).2.2
      have hdisj0 : Disjoint (nb (remaining M A) z ∩ Y5) Y5_0 := disjoint_left.mpr fun y hy hy0 => by
        have hzZ0 : z ∈ Z0 := mem_filter.mpr ⟨(mem_filter.mp hz).1, y, mem_inter.mpr ⟨(mem_inter.mp hy).1, hy0⟩⟩
        have := card_pos.mpr ⟨z, hzZ0⟩; omega
      have hsub_s : nb (remaining M A) z ∩ Y5 ⊆ Y5 \ Y5_0 := subset_sdiff.mpr ⟨inter_subset_right, hdisj0⟩
      have hdiff_c : (Y5 \ Y5_0).card = kE0 + kE1 + kE2 := by
        have hdisj_i : ∀ a b : Fin 4, a ≠ b → a ≠ 0 → b ≠ 0 →
            Disjoint (Y5.filter fun y => is a ∈ used c A y) (Y5.filter fun y => is b ∈ used c A y) := fun a b hab ha0 hb0 =>
          disjoint_left.mpr fun y h1 h2 => by
            have hy5 := (mem_filter.mp h1).1
            have hsub : ({is a, is b} : Finset I) ⊆ used c A y ∩ U3 := by
              intro col hcol; simp only [mem_insert, mem_singleton] at hcol
              rcases hcol with rfl | rfl
              · exact mem_inter.mpr ⟨(mem_filter.mp h1).2, by rw [hU3_eq]; fin_cases a <;> simp_all⟩
              · exact mem_inter.mpr ⟨(mem_filter.mp h2).2, by rw [hU3_eq]; fin_cases b <;> simp_all⟩
            have h2c := (card_le_card hsub).trans (hy5p y hy5).2.1
            rw [card_pair (his_inj.ne hab)] at h2c; omega
        have hun : Y5 \ Y5_0 = Y5_1 ∪ Y5_2 ∪ Y5_3 := by
          ext y; simp only [mem_sdiff, mem_union, mem_filter, Y5_0, Y5_1, Y5_2, Y5_3]; tauto
        have hd12 := hdisj_i 1 2 (by decide) (by decide) (by decide)
        have hd13 := hdisj_i 1 3 (by decide) (by decide) (by decide)
        have hd23 := hdisj_i 2 3 (by decide) (by decide) (by decide)
        rw [hun, card_union_of_disjoint (disjoint_union_left.mpr ⟨hd13, hd23⟩), card_union_of_disjoint hd12]
      exact le_min h3 ((card_le_card hsub_s).trans hdiff_c.le)
    exact hle.trans (by rw [sum_const, smul_eq_mul])
  exact ⟨hcap_k, hs0_le, hneedN0_ge, hneed_ge, hneedN0_ub.1, hneed_ub.1, hneedN0_ub.2, hneed_ub.2,
    fun z hz => ⟨(hZ0_ok z hz).1, (hZ0_ok z hz).2.1⟩,
    fun z hz => ⟨(hZall_ok z hz).1, (hZall_ok z hz).2.1⟩, hzNoZ0⟩

private def ny2_edgeIdx (a b : Nat) : Nat :=
  let lo := min a b; let hi := max a b
  if lo == 0 then hi - 1
  else if lo == 1 then hi + 2
  else if lo == 2 then hi + 4
  else 9

private lemma ny2_bit_mk3 (b0 b1 b2 : Bool) :
    let m := b2n b0 + b2n b1 * 2 + b2n b2 * 4
    m < 8 ∧ bit m 0 = b0 ∧ bit m 1 = b1 ∧ bit m 2 = b2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide

private lemma ny2_bit_mk5 (b0 b1 b2 b3 b4 : Bool) :
    let m := b2n b0 + b2n b1 * 2 + b2n b2 * 4 + b2n b3 * 8 + b2n b4 * 16
    m < 32 ∧ bit m 0 = b0 ∧ bit m 1 = b1 ∧ bit m 2 = b2 ∧ bit m 3 = b3 ∧ bit m 4 = b4 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

private lemma ny2_bit_mk9 (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) :
    let m := b2n b0 + b2n b1 * 2 + b2n b2 * 4 + b2n b3 * 8 + b2n b4 * 16 +
             b2n b5 * 32 + b2n b6 * 64 + b2n b7 * 128 + b2n b8 * 256
    m < 512 ∧ bit m 0 = b0 ∧ bit m 1 = b1 ∧ bit m 2 = b2 ∧ bit m 3 = b3 ∧
    bit m 4 = b4 ∧ bit m 5 = b5 ∧ bit m 6 = b6 ∧ bit m 7 = b7 ∧ bit m 8 = b8 := by
  dsimp only
  have hb (b : Bool) : b2n b < 2 := by cases b <;> decide
  have hlt : b2n b0 + b2n b1 * 2 + b2n b2 * 4 + b2n b3 * 8 + b2n b4 * 16 +
      b2n b5 * 32 + b2n b6 * 64 + b2n b7 * 128 + b2n b8 * 256 < 512 := by
    have := hb b0; have := hb b1; have := hb b2; have := hb b3; have := hb b4
    have := hb b5; have := hb b6; have := hb b7; have := hb b8; omega
  have hbit : ∀ (k : Nat) (bk : Bool) (lo hi : Nat), k < 9 → lo < pow2 k →
      bit (lo + b2n bk * pow2 k + hi * pow2 (k + 1)) k = bk := by
    intro k bk lo hi hk hlo
    unfold bit
    have hp : pow2 (k + 1) = pow2 k * 2 := by interval_cases k <;> decide
    have hpos : 0 < pow2 k := by interval_cases k <;> decide
    have hdiv : (lo + b2n bk * pow2 k + hi * pow2 (k + 1)) / pow2 k = b2n bk + hi * 2 := by
      rw [hp, show lo + b2n bk * pow2 k + hi * (pow2 k * 2) = lo + (b2n bk + hi * 2) * pow2 k by ring,
          Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlo, Nat.zero_add]
    rw [hdiv, Nat.add_mul_mod_self_right]; cases bk <;> decide
  refine ⟨hlt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert hbit 0 b0 0 (b2n b1 + b2n b2 * 2 + b2n b3 * 4 + b2n b4 * 8 + b2n b5 * 16 + b2n b6 * 32 + b2n b7 * 64 + b2n b8 * 128) (by decide) (by decide) using 2; simp [pow2]; try ring
  · convert hbit 1 b1 (b2n b0) (b2n b2 + b2n b3 * 2 + b2n b4 * 4 + b2n b5 * 8 + b2n b6 * 16 + b2n b7 * 32 + b2n b8 * 64) (by decide) (by have := hb b0; simp [pow2]; omega) using 2; simp [pow2]; try ring
  · convert hbit 2 b2 (b2n b0 + b2n b1 * 2) (b2n b3 + b2n b4 * 2 + b2n b5 * 4 + b2n b6 * 8 + b2n b7 * 16 + b2n b8 * 32) (by decide) (by have := hb b0; have := hb b1; simp [pow2]; omega) using 2; simp [pow2]; try ring
  · convert hbit 3 b3 (b2n b0 + b2n b1 * 2 + b2n b2 * 4) (b2n b4 + b2n b5 * 2 + b2n b6 * 4 + b2n b7 * 8 + b2n b8 * 16) (by decide) (by have := hb b0; have := hb b1; have := hb b2; simp [pow2]; omega) using 2; simp [pow2]; try ring
  · convert hbit 4 b4 (b2n b0 + b2n b1 * 2 + b2n b2 * 4 + b2n b3 * 8) (b2n b5 + b2n b6 * 2 + b2n b7 * 4 + b2n b8 * 8) (by decide) (by have := hb b0; have := hb b1; have := hb b2; have := hb b3; simp [pow2]; omega) using 2; simp [pow2]; try ring
  · convert hbit 5 b5 (b2n b0 + b2n b1 * 2 + b2n b2 * 4 + b2n b3 * 8 + b2n b4 * 16) (b2n b6 + b2n b7 * 2 + b2n b8 * 4) (by decide) (by have := hb b0; have := hb b1; have := hb b2; have := hb b3; have := hb b4; simp [pow2]; omega) using 2; simp [pow2]; try ring
  · convert hbit 6 b6 (b2n b0 + b2n b1 * 2 + b2n b2 * 4 + b2n b3 * 8 + b2n b4 * 16 + b2n b5 * 32) (b2n b7 + b2n b8 * 2) (by decide) (by have := hb b0; have := hb b1; have := hb b2; have := hb b3; have := hb b4; have := hb b5; simp [pow2]; omega) using 2; simp [pow2]; try ring
  · convert hbit 7 b7 (b2n b0 + b2n b1 * 2 + b2n b2 * 4 + b2n b3 * 8 + b2n b4 * 16 + b2n b5 * 32 + b2n b6 * 64) (b2n b8) (by decide) (by have := hb b0; have := hb b1; have := hb b2; have := hb b3; have := hb b4; have := hb b5; have := hb b6; simp [pow2]; omega) using 2; simp [pow2]; try ring
  · convert hbit 8 b8 (b2n b0 + b2n b1 * 2 + b2n b2 * 4 + b2n b3 * 8 + b2n b4 * 16 + b2n b5 * 32 + b2n b6 * 64 + b2n b7 * 128) 0 (by decide) (by have := hb b0; have := hb b1; have := hb b2; have := hb b3; have := hb b4; have := hb b5; have := hb b6; have := hb b7; simp [pow2]; omega) using 2; simp [pow2]; try ring

private lemma ny2_ite_b2n (p : Prop) [Decidable p] {b : Bool} (h : b = decide p) :
    (if p then 1 else 0) = b2n b := by rw [h]; by_cases hp : p <;> simp [hp, b2n]

private lemma ny2_filter_W {ws : Fin 5 → V} (hws_inj : Function.Injective ws)
    {W : B} (hWeq : W = {ws 0, ws 1, ws 2, ws 3, ws 4}) (P : V → Prop) [DecidablePred P] :
    (W.filter P).card = (if P (ws 0) then 1 else 0) + (if P (ws 1) then 1 else 0) +
      (if P (ws 2) then 1 else 0) + (if P (ws 3) then 1 else 0) + (if P (ws 4) then 1 else 0) := by
  rw [hWeq, card_eq_sum_ones, sum_filter]
  rw [sum_insert (by simp [hws_inj.ne]), sum_insert (by simp [hws_inj.ne]),
      sum_insert (by simp [hws_inj.ne]), sum_pair (hws_inj.ne (by decide))]; omega

private lemma ny2_degW_eq {M : S} {A : Assign} {ws : Fin 5 → V} (hws_inj : Function.Injective ws)
    {W : B} (hWeq : W = {ws 0, ws 1, ws 2, ws 3, ws 4}) (hno34 : ({ws 3, ws 4} : B) ∉ remaining M A)
    {ew : Nat} (hbit : ∀ a b : Fin 5, a ≠ b → ¬((a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3)) →
      bit ew (ny2_edgeIdx a.1 b.1) = decide (({ws a, ws b} : B) ∈ remaining M A)) :
    ∀ k : Fin 5, degW ew k.1 = (nb (remaining M A) (ws k) ∩ W).card := by
  intro k
  let E := remaining M A
  have h1 : nb E (ws k) ∩ W = W.filter (fun v => ({ws k, v} : B) ∈ E) := by
    ext v; simp only [mem_inter, mem_filter, mem_nb]; exact ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a⟩⟩
  rw [h1, ny2_filter_W hws_inj hWeq]
  have hself (a : Fin 5) : (if ({ws a, ws a} : B) ∈ E then 1 else 0) = 0 :=
    if_neg fun h => not_self_nb (ws a) (mem_nb.mpr (mem_sdiff.mp h).1)
  have hpe (a b : Fin 5) (hab : a ≠ b) (h34 : ¬((a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3))) (e : Nat) (he : ny2_edgeIdx a.1 b.1 = e) :
      (if ({ws a, ws b} : B) ∈ E then 1 else 0) = b2n (bit ew e) := by
    rw [← he]; exact ny2_ite_b2n _ (hbit a b hab h34)
  have hno43 : ({ws 4, ws 3} : B) ∉ E := fun h => hno34 (by rwa [Finset.pair_comm])
  rcases k with ⟨k, hk⟩
  interval_cases k
  · change degW ew 0 = (if ({ws 0, ws 0} : B) ∈ E then 1 else 0) + (if ({ws 0, ws 1} : B) ∈ E then 1 else 0) + (if ({ws 0, ws 2} : B) ∈ E then 1 else 0) + (if ({ws 0, ws 3} : B) ∈ E then 1 else 0) + (if ({ws 0, ws 4} : B) ∈ E then 1 else 0)
    change b2n (bit ew 0) + b2n (bit ew 1) + b2n (bit ew 2) + b2n (bit ew 3) = _
    rw [hself 0, hpe 0 1 (by decide) (by decide) 0 rfl, hpe 0 2 (by decide) (by decide) 1 rfl, hpe 0 3 (by decide) (by decide) 2 rfl, hpe 0 4 (by decide) (by decide) 3 rfl]; omega
  · change degW ew 1 = (if ({ws 1, ws 0} : B) ∈ E then 1 else 0) + (if ({ws 1, ws 1} : B) ∈ E then 1 else 0) + (if ({ws 1, ws 2} : B) ∈ E then 1 else 0) + (if ({ws 1, ws 3} : B) ∈ E then 1 else 0) + (if ({ws 1, ws 4} : B) ∈ E then 1 else 0)
    change b2n (bit ew 0) + b2n (bit ew 4) + b2n (bit ew 5) + b2n (bit ew 6) = _
    rw [hpe 1 0 (by decide) (by decide) 0 rfl, hself 1, hpe 1 2 (by decide) (by decide) 4 rfl, hpe 1 3 (by decide) (by decide) 5 rfl, hpe 1 4 (by decide) (by decide) 6 rfl]; omega
  · change degW ew 2 = (if ({ws 2, ws 0} : B) ∈ E then 1 else 0) + (if ({ws 2, ws 1} : B) ∈ E then 1 else 0) + (if ({ws 2, ws 2} : B) ∈ E then 1 else 0) + (if ({ws 2, ws 3} : B) ∈ E then 1 else 0) + (if ({ws 2, ws 4} : B) ∈ E then 1 else 0)
    change b2n (bit ew 1) + b2n (bit ew 4) + b2n (bit ew 7) + b2n (bit ew 8) = _
    rw [hpe 2 0 (by decide) (by decide) 1 rfl, hpe 2 1 (by decide) (by decide) 4 rfl, hself 2, hpe 2 3 (by decide) (by decide) 7 rfl, hpe 2 4 (by decide) (by decide) 8 rfl]; omega
  · change degW ew 3 = (if ({ws 3, ws 0} : B) ∈ E then 1 else 0) + (if ({ws 3, ws 1} : B) ∈ E then 1 else 0) + (if ({ws 3, ws 2} : B) ∈ E then 1 else 0) + (if ({ws 3, ws 3} : B) ∈ E then 1 else 0) + (if ({ws 3, ws 4} : B) ∈ E then 1 else 0)
    change b2n (bit ew 2) + b2n (bit ew 5) + b2n (bit ew 7) = _
    rw [hpe 3 0 (by decide) (by decide) 2 rfl, hpe 3 1 (by decide) (by decide) 5 rfl, hpe 3 2 (by decide) (by decide) 7 rfl, hself 3, if_neg hno34]; omega
  · change degW ew 4 = (if ({ws 4, ws 0} : B) ∈ E then 1 else 0) + (if ({ws 4, ws 1} : B) ∈ E then 1 else 0) + (if ({ws 4, ws 2} : B) ∈ E then 1 else 0) + (if ({ws 4, ws 3} : B) ∈ E then 1 else 0) + (if ({ws 4, ws 4} : B) ∈ E then 1 else 0)
    change b2n (bit ew 3) + b2n (bit ew 6) + b2n (bit ew 8) = _
    rw [hpe 4 0 (by decide) (by decide) 3 rfl, hpe 4 1 (by decide) (by decide) 6 rfl, hpe 4 2 (by decide) (by decide) 8 rfl, if_neg hno43, hself 4]; omega

private lemma ny2_disj9_of_triples {ew m1 m2 : Nat} (hew : ew < 512) (hm1 : m1 < 32) (hm2 : m2 < 32)
    (h1 : ∀ a b : Fin 5, a ≠ b → ¬((a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3)) →
      bit m1 a.1 = true → bit m1 b.1 = true → bit ew (ny2_edgeIdx a.1 b.1) = false)
    (h2 : ∀ a b : Fin 5, a ≠ b → ¬((a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3)) →
      bit m2 a.1 = true → bit m2 b.1 = true → bit ew (ny2_edgeIdx a.1 b.1) = false) :
    disj9 ew (or9 (maskToForb9 m1) (maskToForb9 m2)) = true := by
  have hbit_or9 : ∀ x y i, i < 9 → bit (or9 x y) i = (bit x i || bit y i) := by
    intro x y i hi
    have hb := ny2_bit_mk9 (bit x 0 || bit y 0) (bit x 1 || bit y 1) (bit x 2 || bit y 2)
      (bit x 3 || bit y 3) (bit x 4 || bit y 4) (bit x 5 || bit y 5)
      (bit x 6 || bit y 6) (bit x 7 || bit y 7) (bit x 8 || bit y 8)
    have heq : or9 x y = b2n (bit x 0 || bit y 0) + b2n (bit x 1 || bit y 1) * 2 + b2n (bit x 2 || bit y 2) * 4 +
        b2n (bit x 3 || bit y 3) * 8 + b2n (bit x 4 || bit y 4) * 16 + b2n (bit x 5 || bit y 5) * 32 +
        b2n (bit x 6 || bit y 6) * 64 + b2n (bit x 7 || bit y 7) * 128 + b2n (bit x 8 || bit y 8) * 256 := rfl
    rw [heq]
    interval_cases i
    · exact hb.2.1
    · exact hb.2.2.1
    · exact hb.2.2.2.1
    · exact hb.2.2.2.2.1
    · exact hb.2.2.2.2.2.1
    · exact hb.2.2.2.2.2.2.1
    · exact hb.2.2.2.2.2.2.2.1
    · exact hb.2.2.2.2.2.2.2.2.1
    · exact hb.2.2.2.2.2.2.2.2.2
  have hbit_mf : ∀ m, bit (maskToForb9 m) 0 = (bit m 0 && bit m 1) ∧ bit (maskToForb9 m) 1 = (bit m 0 && bit m 2) ∧
      bit (maskToForb9 m) 2 = (bit m 0 && bit m 3) ∧ bit (maskToForb9 m) 3 = (bit m 0 && bit m 4) ∧
      bit (maskToForb9 m) 4 = (bit m 1 && bit m 2) ∧ bit (maskToForb9 m) 5 = (bit m 1 && bit m 3) ∧
      bit (maskToForb9 m) 6 = (bit m 1 && bit m 4) ∧ bit (maskToForb9 m) 7 = (bit m 2 && bit m 3) ∧
      bit (maskToForb9 m) 8 = (bit m 2 && bit m 4) := fun m => (ny2_bit_mk9 _ _ _ _ _ _ _ _ _).2
  have hm1f := hbit_mf m1; have hm2f := hbit_mf m2
  have hstep : ∀ (a b : Fin 5) (e : Nat), a ≠ b → ¬((a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3)) → ny2_edgeIdx a.1 b.1 = e →
      e < 9 → bit (maskToForb9 m1) e = (bit m1 a.1 && bit m1 b.1) →
      bit (maskToForb9 m2) e = (bit m2 a.1 && bit m2 b.1) →
      Bool.not (bit ew e && bit (or9 (maskToForb9 m1) (maskToForb9 m2)) e) = true := by
    intro a b e hab h34 he hlt hf1 hf2
    rw [hbit_or9 _ _ e hlt, hf1, hf2]
    cases hbe : bit ew e
    · rfl
    · cases h1a : bit m1 a.1 <;> cases h1b : bit m1 b.1 <;> cases h2a : bit m2 a.1 <;> cases h2b : bit m2 b.1
      all_goals first
        | rfl
        | (exfalso; have := h1 a b hab h34 h1a h1b; rw [he, hbe] at this; exact Bool.noConfusion this)
        | (exfalso; have := h2 a b hab h34 h2a h2b; rw [he, hbe] at this; exact Bool.noConfusion this)
  unfold disj9
  simp only [Bool.and_eq_true, and_assoc]
  exact ⟨hstep 0 1 0 (by decide) (by decide) rfl (by decide) hm1f.1 hm2f.1,
    hstep 0 2 1 (by decide) (by decide) rfl (by decide) hm1f.2.1 hm2f.2.1,
    hstep 0 3 2 (by decide) (by decide) rfl (by decide) hm1f.2.2.1 hm2f.2.2.1,
    hstep 0 4 3 (by decide) (by decide) rfl (by decide) hm1f.2.2.2.1 hm2f.2.2.2.1,
    hstep 1 2 4 (by decide) (by decide) rfl (by decide) hm1f.2.2.2.2.1 hm2f.2.2.2.2.1,
    hstep 1 3 5 (by decide) (by decide) rfl (by decide) hm1f.2.2.2.2.2.1 hm2f.2.2.2.2.2.1,
    hstep 1 4 6 (by decide) (by decide) rfl (by decide) hm1f.2.2.2.2.2.2.1 hm2f.2.2.2.2.2.2.1,
    hstep 2 3 7 (by decide) (by decide) rfl (by decide) hm1f.2.2.2.2.2.2.2.1 hm2f.2.2.2.2.2.2.2.1,
    hstep 2 4 8 (by decide) (by decide) rfl (by decide) hm1f.2.2.2.2.2.2.2.2 hm2f.2.2.2.2.2.2.2.2⟩

private lemma ny2_bal_csz_le2 {M : S} {c : Paint M 7} (hc : Proper c)
    (hbal : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c')
    {col0 f : I} (hne : f ≠ col0) {B0 : ↑(Triples M)} (hB0c : c B0 = col0)
    (hcsz1 : csz c col0 = 1) {blk : B}
    (hblk_no : ∀ T ∈ cblk c f, Disjoint T.1 blk)
    (hrem2 : (B0.1 \ blk).card ≤ 2) :
    csz c f ≤ 2 := by
  by_contra hgt
  have hge3 : 3 ≤ (cblk c f).card := by unfold csz at hgt; omega
  have hB0_uniq : ∀ T : ↑(Triples M), c T = col0 → T = B0 := fun T hTc => by
    unfold csz cblk at hcsz1
    obtain ⟨Z, hZ⟩ := card_eq_one.mp hcsz1
    exact (mem_singleton.mp (hZ ▸ mem_filter.mpr ⟨mem_attach _ _, hTc⟩)).trans
      (mem_singleton.mp (hZ ▸ mem_filter.mpr ⟨mem_attach _ _, hB0c⟩)).symm
  have hex_disj : ∃ T ∈ cblk c f, Disjoint T.1 B0.1 := by
    by_contra! hall
    have hne_s : ∀ T ∈ cblk c f, (T.1 ∩ (B0.1 \ blk)).Nonempty := fun T hT => by
      obtain ⟨v, hv⟩ := Finset.not_disjoint_iff.mp (hall T hT)
      exact ⟨v, mem_inter.mpr ⟨hv.1, mem_sdiff.mpr ⟨hv.2, fun hvb => disjoint_left.mp (hblk_no T hT) hv.1 hvb⟩⟩⟩
    let U := (cblk c f).biUnion fun T => T.1 ∩ (B0.1 \ blk)
    have hU_c : (cblk c f).card ≤ U.card := by
      rw [card_biUnion]
      · exact (by simp : (cblk c f).card = ∑ _T ∈ cblk c f, 1).le.trans (sum_le_sum fun T hT => card_pos.mpr (hne_s T hT))
      · intro T1 h1 T2 h2 h12
        exact disjoint_left.mpr fun v hv1 hv2 =>
          hc T1 T2 h12 ⟨v, mem_inter.mpr ⟨(mem_inter.mp hv1).1, (mem_inter.mp hv2).1⟩⟩
            ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
    have hU_sub : U ⊆ B0.1 \ blk := biUnion_subset.mpr fun _ _ => inter_subset_right
    have := hU_c.trans (card_le_card hU_sub); omega
  obtain ⟨T0, hT0m, hT0d⟩ := hex_disj
  have hT0c : c T0 = f := (mem_filter.mp hT0m).2
  let c' : Paint M 7 := fun T => if T = T0 then col0 else c T
  have hc' : Proper c' := fun T1 T2 h12 hne_i heq => by
    dsimp only [c'] at heq
    by_cases h1 : T1 = T0
    · subst h1; rw [if_pos rfl, if_neg h12.symm] at heq
      have h2 := hB0_uniq T2 heq.symm; subst h2
      obtain ⟨v, hv⟩ := hne_i
      exact disjoint_left.mp hT0d (mem_inter.mp hv).1 (mem_inter.mp hv).2
    · rw [if_neg h1] at heq
      by_cases h2 : T2 = T0
      · subst h2; rw [if_pos rfl] at heq
        have h1' := hB0_uniq T1 heq; subst h1'
        obtain ⟨v, hv⟩ := hne_i
        exact disjoint_left.mp hT0d (mem_inter.mp hv).2 (mem_inter.mp hv).1
      · rw [if_neg h2] at heq; exact hc T1 T2 h12 hne_i heq
  have hcsz_col0 : csz c' col0 = csz c col0 + 1 := by
    unfold csz cblk
    have heq : (Triples M).attach.filter (fun T => c' T = col0) = insert T0 ((Triples M).attach.filter fun T => c T = col0) := by
      ext T; simp only [mem_filter, mem_insert, mem_attach, true_and, c']
      by_cases hT : T = T0
      · subst hT; simp
      · rw [if_neg hT]; simp [hT]
    have hnot : T0 ∉ (Triples M).attach.filter (fun T => c T = col0) := fun h => hne (hT0c.symm.trans (mem_filter.mp h).2)
    rw [heq, card_insert_of_notMem hnot]
  have hcsz_f : csz c' f = csz c f - 1 := by
    unfold csz cblk
    have heq : (Triples M).attach.filter (fun T => c' T = f) = ((Triples M).attach.filter fun T => c T = f).erase T0 := by
      ext T; simp only [mem_filter, mem_erase, mem_attach, true_and, c']
      by_cases hT : T = T0
      · subst hT; simp [hne.symm]
      · rw [if_neg hT]; simp [hT]
    rw [heq, card_erase_of_mem (by unfold cblk at hT0m; exact hT0m)]
  have hcsz_oth : ∀ i : I, i ≠ col0 → i ≠ f → csz c' i = csz c i := fun i h1 h2 => by
    unfold csz cblk; congr 1; ext T; simp only [mem_filter, mem_attach, true_and, c']
    by_cases hT : T = T0
    · subst hT; simp [h1.symm, hT0c, h2.symm]
    · rw [if_neg hT]
  have hbal_le := hbal c' hc'
  unfold balScore at hbal_le
  have hsplit : ∀ g : I → Nat, ∑ i : I, g i = g col0 + g f + ∑ i ∈ (univ.erase col0).erase f, g i := fun g => by
    rw [← add_sum_erase _ _ (mem_univ col0), ← add_sum_erase _ _ (mem_erase.mpr ⟨hne, mem_univ f⟩)]; omega
  rw [hsplit (fun i => csz c i * csz c i), hsplit (fun i => csz c' i * csz c' i)] at hbal_le
  have hsum_eq : ∑ i ∈ (univ.erase col0).erase f, csz c' i * csz c' i = ∑ i ∈ (univ.erase col0).erase f, csz c i * csz c i :=
    sum_congr rfl fun i hi => by
      have hif : i ≠ f := (mem_erase.mp hi).1
      have hic : i ≠ col0 := (mem_erase.mp (mem_erase.mp hi).2).1
      rw [hcsz_oth i hic hif]
  rw [hsum_eq, hcsz_col0, hcsz_f, hcsz1] at hbal_le
  have hcf3 : 3 ≤ csz c f := hge3
  have hsq : (csz c f - 1) * (csz c f - 1) + 2 * csz c f = csz c f * csz c f + 1 := by
    cases h : csz c f with
    | zero => omega
    | succ k => simp only [Nat.succ_sub_one]; ring
  omega

private lemma ny2_edge_W {L M : S} (hM : QuadCore L M)
    {c : Paint M 7} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {is : Fin 4 → I} (his_inj : Function.Injective is)
    {u v : V} (he : ({u, v} : B) ∈ remaining M A)
    {uu uv : Nat} (huu : uu < 8) (huv : uv < 8)
    (hbu : ∀ j : Fin 3, bit uu j.1 = decide (is ⟨j.1 + 1, by omega⟩ ∈ used c A u))
    (hbv : ∀ j : Fin 3, bit uv j.1 = decide (is ⟨j.1 + 1, by omega⟩ ∈ used c A v)) :
    or3 uu uv = 7 ∧
    7 + pop3 (and3 uu uv) ≤ (used c A u).card + (used c A v).card ∧
    14 ≤ (pd M u + largeDegree L u) + (pd M v + largeDegree L v) := by
  have hun : used c A u ∪ used c A v = univ := no_add hA hmin he
  have hbit_or : ∀ j : Fin 3, (bit uu j.1 || bit uv j.1) = true := fun j => by
    rw [hbu j, hbv j]
    rcases mem_union.mp (hun ▸ mem_univ (is ⟨j.1 + 1, by omega⟩)) with h1 | h2
    · simp [h1]
    · simp [h2]
  have hor7 : or3 uu uv = 7 := by
    unfold or3
    have h0 := hbit_or 0; have h1 := hbit_or 1; have h2 := hbit_or 2; dsimp at h0 h1 h2
    rw [h0, h1, h2]; decide
  have hinter : pop3 (and3 uu uv) ≤ (used c A u ∩ used c A v).card := by
    let U3 : Finset I := {is 1, is 2, is 3}
    have hsub : U3.filter (fun col => col ∈ used c A u ∧ col ∈ used c A v) ⊆ used c A u ∩ used c A v := fun col hc =>
      mem_inter.mpr (mem_filter.mp hc).2
    have hcard : (U3.filter (fun col => col ∈ used c A u ∧ col ∈ used c A v)).card = pop3 (and3 uu uv) := by
      have hm := ny2_bit_mk3 (bit uu 0 && bit uv 0) (bit uu 1 && bit uv 1) (bit uu 2 && bit uv 2)
      have hp : pop3 (and3 uu uv) = b2n (bit uu 0 && bit uv 0) + b2n (bit uu 1 && bit uv 1) + b2n (bit uu 2 && bit uv 2) := by
        unfold pop3 and3; rw [hm.2.1, hm.2.2.1, hm.2.2.2]
      rw [hp, card_eq_sum_ones, sum_filter]
      dsimp only [U3]
      rw [sum_insert (by simp [his_inj.ne]), sum_pair (his_inj.ne (by decide))]
      have hite (j : Fin 3) : (if is ⟨j.1 + 1, by omega⟩ ∈ used c A u ∧ is ⟨j.1 + 1, by omega⟩ ∈ used c A v then 1 else 0) =
          b2n (bit uu j.1 && bit uv j.1) := by
        rw [hbu j, hbv j]; by_cases h1 : is ⟨j.1 + 1, by omega⟩ ∈ used c A u <;> by_cases h2 : is ⟨j.1 + 1, by omega⟩ ∈ used c A v <;> simp [h1, h2, b2n]
      have h0 := hite 0; have h1 := hite 1; have h2 := hite 2; dsimp at h0 h1 h2
      rw [h0, h1, h2]; omega
    exact hcard ▸ card_le_card hsub
  have hsum_u : 7 + pop3 (and3 uu uv) ≤ (used c A u).card + (used c A v).card := by
    have := card_union_add_card_inter (used c A u) (used c A v)
    rw [hun, card_univ, Fintype.card_fin] at this; omega
  have hne_uv : u ≠ v := fun h => not_self_nb u (mem_nb.mpr (by rw [← h] at he; exact (mem_sdiff.mp he).1))
  have hep := QuadCore.endpoints hM u v hne_uv (mem_filter.mp (mem_sdiff.mp he).1).1
  have hpd_u : pd M u = pairDegree M u := pd_eq_pairDegree M u
  have hpd_v : pd M v = pairDegree M v := pd_eq_pairDegree M v
  exact ⟨hor7, hsum_u, by omega⟩

-- Per-W-vertex option construction & bounds for SubA0_ny2+!
set_option maxHeartbeats 4000000 in
private lemma ny2_vertex_W (hS : Ny2DecideSound) {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6)
    (hbal : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c')
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (hr6 : ∀ D, Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) → ∀ v, rdeg M D v ≤ 6)
    {x : V} (hrx : rdeg M A x = 6) (hacx : ac A x = 3) (htdx : td M x = 1)
    {p0 : Entry} (hp0A : p0 ∈ A) (hxp0 : x ∈ p0.1)
    {ws : Fin 5 → V} (hws_inj : Function.Injective ws)
    {is : Fin 4 → I} (his_inj : Function.Injective is)
    {f0 : I} (hf0x : f0 ∉ used c A x) (hf0w0 : f0 ∉ used c A (ws 0))
    (hp0_eq : p0 = ({x, ws 0}, is 0))
    (hF0_w12 : ∀ f : I, f ∉ used c A x → f ∈ used c A (ws 1) ∧ f ∈ used c A (ws 2))
    (hAxw0 : (({x, ws 0} : B), is 0) ∈ A) (hAxw1 : (({x, ws 1} : B), is 1) ∈ A) (hAxw2 : (({x, ws 2} : B), is 2) ∈ A)
    {B1 B2 T0 : ↑(Triples M)} (hT0_eq : T0.1 = {x, ws 3, ws 4}) (hT0c : c T0 = is 3)
    (hB1c : c B1 = is 1) (hB2c : c B2 = is 2)
    {Y W : B} (hYeq : Y = nb (remaining M A) x) (hYcard : Y.card = 6)
    (hWeq : W = {ws 0, ws 1, ws 2, ws 3, ws 4}) (hdisj_YW : Disjoint Y W) (hxW : x ∉ W)
    (hun_V : insert x Y ∪ W = univ)
    {F4 U3 : Finset I} (hF4_eq : F4 = a1a0_F4 M c A x p0) (hF4_c : F4.card = 4)
    (hU3_eq : U3 = {is 1, is 2, is 3}) (hdisj_FU : Disjoint F4 U3) (hFU_univ : F4 ∪ U3 = univ)
    {m1 m2 csz3 ew : Nat} (hm1 : m1 < 32) (hm2 : m2 < 32)
    (hm1_b : ∀ k : Fin 5, bit m1 k.1 = decide (ws k ∈ B1.1))
    (hm2_b : ∀ k : Fin 5, bit m2 k.1 = decide (ws k ∈ B2.1))
    (hm1_pop : pop5 m1 = (B1.1 ∩ W).card) (hm2_pop : pop5 m2 = (B2.1 ∩ W).card)
    (hB1_no_x : x ∉ B1.1) (hB2_no_x : x ∉ B2.1)
    (hcsz3_eq : csz3 = min 2 (csz c (is 3)))
    (hdegW : ∀ k : Fin 5, degW ew k.1 = (nb (remaining M A) (ws k) ∩ W).card)
    (k : Fin 5) :
    let E := remaining M A
    let w := ws k
    let p_k := (A.filter fun q => q.2 ∈ F4 ∧ w ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card
    let r_k := if p_k == 0 then degW ew k.1 else rdeg M A w
    let u_k := b2n (decide (is 1 ∈ used c A w)) + b2n (decide (is 2 ∈ used c A w)) * 2 + b2n (decide (is 3 ∈ used c A w)) * 4
    let mt_k := ((Triples M).attach.filter fun T => c T ∈ F4 ∧ w ∈ T.1).card
    ∃ (o : EOpt) (u : UOpt),
      o ∈ buildEOpts k.1 csz3 (degW ew k.1) (buW m1 m2 k.1) (td0W m1 m2 k.1) (tdMinW m1 m2 csz3 k.1) (uYW m1 m2 k.1) ∧
      u ∈ (EOpt.us o) ∧
      ((EOpt.minNa o) ≤ (UOpt.na u) ∧ (EOpt.minPd o) ≤ (UOpt.pd u) ∧ (EOpt.minRu o) ≤ (UOpt.ru u) ∧ (EOpt.minF2 o) ≤ (UOpt.f2 u) ∧ (EOpt.minF3 o) ≤ (UOpt.f3 u) ∧ (EOpt.minF4 o) ≤ (UOpt.f4 u) ∧
       (if Nat.ble 2 (pop3 (UOpt.u u)) then (UOpt.nwHi u) else 0) ≤ (EOpt.maxRy o) ∧ (UOpt.pt u) ≤ (EOpt.maxPt o) ∧ (UOpt.uh u) ≤ (EOpt.maxUh o) ∧ (UOpt.mt0 u) ≤ (EOpt.maxMt o) ∧ sub3 (UOpt.u u) (EOpt.uOr o) = true) ∧
      (EOpt.p o) = p_k ∧ (EOpt.r o) = r_k ∧ (EOpt.nw o) = r_k - degW ew k.1 ∧
      (EOpt.ma o) = minN 9 (11 - 2 * tdMinW m1 m2 csz3 k.1) - r_k ∧
      (EOpt.ba o) = (if Nat.blt k.1 3 then 1 else 0) ∧
      (UOpt.u u) = u_k ∧
      (EOpt.r o) ≤ rdeg M A w ∧ (0 < (EOpt.p o) → (EOpt.r o) = rdeg M A w) ∧
      rdeg M A w + ac A w ≤ (EOpt.r o) + (EOpt.ma o) ∧
      (UOpt.na u) ≤ ac A w ∧ ac A w ≤ (EOpt.ma o) ∧
      (UOpt.uMin u) ≤ (used c A w).card ∧ (used c A w).card ≤ (UOpt.uh u) ∧
      pd M w + largeDegree L w ≤ (UOpt.pt u) ∧
      (nb E w ∩ Y).card ≤ (UOpt.nwHi u) ∧
      mt_k ≤ (UOpt.mt0 u) ∧
      ((EOpt.p o) = 0 → mt_k + ((rdeg M A w - degW ew k.1) - (UOpt.mtSlack u)) ≤ (UOpt.mt0 u)) ∧
      (∀ ex0 ex1 : Nat, (ex0 = 0 → csz c (is 1) = 1) → (ex1 = 0 → csz c (is 2) = 1) →
        let fm := (if ex0 == 0 then 1 else 0) + (if ex1 == 0 then 2 else 0) + (if csz3 == 1 then 4 else 0)
        let fa := pop3 (and3 (UOpt.miss u) fm)
        let na' := maxN (UOpt.na u) ((EOpt.ba o) + (EOpt.p o) + fa)
        na' ≤ ac A w ∧
        ((EOpt.p o) = 0 → na' + ((rdeg M A w - degW ew k.1) - minN (UOpt.nwHi u) ((11 + (EOpt.ba o) + fa) - (2 * (UOpt.uMin u) + (EOpt.r o)))) ≤ ac A w)) ∧
      (0 < (EOpt.p o) → ∀ j : Fin 3, bit (UOpt.u u) j.1 = false →
        (EOpt.nw o) + (if (EOpt.r o) == 5 then (EOpt.p o) else 0) ≤ (Y.filter fun y => is ⟨j.1 + 1, by omega⟩ ∈ used c A y).card) ∧
      ((UOpt.miss u) = diff3 (UOpt.u u) (buW m1 m2 k.1) ∧ (UOpt.pd u) = (EOpt.r o) + (UOpt.na u) + (EOpt.nw o) + (EOpt.p o) ∧ (UOpt.ru u) = (EOpt.r o) + (UOpt.uMin u) + (EOpt.nw o) ∧
       (UOpt.f2 u) = (EOpt.r o) + (UOpt.na u) + 2 * (EOpt.nw o) ∧ (UOpt.f3 u) = (UOpt.pd u) + 4 - (EOpt.p o) ∧ (UOpt.f4 u) = (UOpt.pd u) + 8 - 2 * (EOpt.p o)) := by
  intro E w p_k r_k u_k mt_k
  have hwW : w ∈ W := by dsimp only [w]; rw [hWeq]; fin_cases k <;> simp
  have hwx : w ≠ x := fun h => hxW (h ▸ hwW)
  have hw0p0 : ws 0 ∈ p0.1 := by rw [hp0_eq]; simp
  have hw0x : ws 0 ≠ x := fun h => hxW (h ▸ (by rw [hWeq]; simp))
  have hE2 : ∀ e ∈ E, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hr_le6 : rdeg M A w ≤ 6 := hr6 A hA hmin w
  -- Neighbor split of w: nb E w ⊆ Y ∪ W, disjoint from x? Wait: x ∉ nb E w because w ∈ W = univ \ insert x Y!
  have hx_not_nbw : x ∉ nb E w := fun h => by
    have hxw : w ∈ Y := by rw [hYeq]; exact mem_nb.mpr (by rw [Finset.pair_comm]; exact mem_nb.mp h)
    exact disjoint_left.mp hdisj_YW hxw hwW
  have hnb_split : rdeg M A w = degW ew k.1 + (nb E w ∩ Y).card := by
    have h1 : nb E w = (nb E w ∩ W) ∪ (nb E w ∩ Y) := by
      ext v; simp only [mem_union, mem_inter]
      constructor
      · intro hv
        rcases mem_union.mp (hun_V ▸ mem_univ v) with hxy | hvW
        · rcases mem_insert.mp hxy with rfl | hvY
          · exact absurd hv hx_not_nbw
          · exact Or.inr ⟨hv, hvY⟩
        · exact Or.inl ⟨hv, hvW⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint (nb E w ∩ W) (nb E w ∩ Y) :=
      disjoint_left.mpr fun v h1 h2 => disjoint_left.mp hdisj_YW (mem_inter.mp h2).2 (mem_inter.mp h1).2
    unfold rdeg; conv_lhs => rw [← nb_card hE2 w, h1, card_union_of_disjoint hdisj]
    dsimp only [w, E]; rw [← hdegW k]
  -- Each F4-pair of w to Y picks a distinct vertex in Y, disjoint from nb E w ∩ Y, and disjoint from (B1 ∩ Y) if w ∈ B1, (B2 ∩ Y) if w ∈ B2!
  let QFY := A.filter fun q => q.2 ∈ F4 ∧ w ∈ q.1 ∧ (q.1 ∩ Y).Nonempty
  have hp_k_eq : QFY.card = p_k := rfl
  let NY_F4 := Y.filter fun y => ∃ q ∈ QFY, y ∈ q.1
  have hNYF4_card : NY_F4.card = p_k := by
    -- Bijection between QFY and NY_F4: each q ∈ QFY has q.1 = {w, y} with unique y ∈ Y!
    have hq_y : ∀ q ∈ QFY, ∃ y ∈ Y, q.1 = {w, y} := fun q hq => by
      obtain ⟨hqA, _, hwq, ⟨y, hy⟩⟩ := mem_filter.mp hq
      obtain ⟨hyq, hyY⟩ := mem_inter.mp hy
      have hwy : y ≠ w := fun h => disjoint_left.mp hdisj_YW hyY (h ▸ hwW)
      obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 q hqA).1) hwq
      have hyz : y = z := (show y = w ∨ y = z by simpa [hz] using hyq).resolve_left hwy
      exact ⟨y, hyY, hz.trans (by rw [hyz])⟩
    choose fy hfy using hq_y
    have hcard_le : QFY.card ≤ NY_F4.card := by
      refine card_le_card_of_injOn (fun q => if hq : q ∈ QFY then fy q hq else w) ?_ ?_
      · intro q hq; have hq' : q ∈ QFY := mem_coe.mp hq; dsimp only; rw [dif_pos hq']; exact mem_filter.mpr ⟨(hfy q hq').1, q, hq', (hfy q hq').2 ▸ by simp⟩
      · intro q1 h1 q2 h2 heq
        have h1' : q1 ∈ QFY := mem_coe.mp h1; have h2' : q2 ∈ QFY := mem_coe.mp h2
        dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
        by_contra hne
        exact (hA.2 q1 (mem_filter.mp h1').1 q2 (mem_filter.mp h2').1 hne).1 ((hfy q1 h1').2.trans (heq ▸ (hfy q2 h2').2.symm))
    have hcard_ge : NY_F4.card ≤ QFY.card := by
      have hsub : NY_F4 ⊆ QFY.image (fun q => if hq : q ∈ QFY then fy q hq else w) := fun y hy => by
        obtain ⟨hyY, q, hq, hyq⟩ := mem_filter.mp hy
        refine mem_image.mpr ⟨q, hq, ?_⟩
        rw [dif_pos hq]
        have hwy : y ≠ w := fun h => disjoint_left.mp hdisj_YW hyY (h ▸ hwW)
        have : y ∈ ({w, fy q hq} : B) := (hfy q hq).2 ▸ hyq
        exact ((show y = w ∨ y = fy q hq by simpa using this).resolve_left hwy).symm
      exact (card_le_card hsub).trans card_image_le
    omega
  -- uYW bound: (nb E w ∩ Y), NY_F4, (if w ∈ B1 then B1 ∩ Y else ∅), (if w ∈ B2 then B2 ∩ Y else ∅) are pairwise disjoint subsets of Y!
  let S1Y := if ws k ∈ B1.1 then B1.1 ∩ Y else ∅
  let S2Y := if ws k ∈ B2.1 then B2.1 ∩ Y else ∅
  have hS12_disj : Disjoint S1Y S2Y := disjoint_left.mpr fun y h1 h2 => by
    dsimp only [S1Y, S2Y] at h1 h2
    split_ifs at h1 h2 with hw1 hw2
    · have hne : B1.1 ≠ B2.1 := fun h => his_inj.ne (by decide) (hB1c.symm.trans ((congrArg c (Subtype.ext h)).trans hB2c))
      have hlin := QuadFrame.linear hL B1.1 (QuadCore.subset hM (mem_filter.mp B1.2).1)
        B2.1 (QuadCore.subset hM (mem_filter.mp B2.2).1) hne
      have hwy : w ≠ y := fun h => disjoint_left.mp hdisj_YW (mem_inter.mp h1).2 (h ▸ hwW)
      have hsub : ({w, y} : B) ⊆ B1.1 ∩ B2.1 :=
        insert_subset (mem_inter.mpr ⟨hw1, hw2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp h1).1, (mem_inter.mp h2).1⟩))
      have := (card_le_card hsub).trans hlin; rw [card_pair hwy] at this; omega
    all_goals first | exact absurd h1 (notMem_empty _) | exact absurd h2 (notMem_empty _)
  have hnb_nNY : Disjoint (nb E w ∩ Y) NY_F4 := disjoint_left.mpr fun y h1 h2 => by
    obtain ⟨hyY, q, hq, hyq⟩ := mem_filter.mp h2
    obtain ⟨hqA, _, hwq, _⟩ := mem_filter.mp hq
    have hwy : w ≠ y := fun h => disjoint_left.mp hdisj_YW hyY (h ▸ hwW)
    have hqeq : q.1 = {w, y} := (eq_of_subset_of_card_le
      (insert_subset hwq (singleton_subset_iff.mpr hyq)) (by rw [card_pair hwy, pair2 (hA.1 q hqA).1])).symm
    exact (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h1).1)).2 (mem_image.mpr ⟨q, hqA, hqeq⟩)
  have hpair_nB : ∀ (B0 : ↑(Triples M)) (y : V), w ∈ B0.1 → y ∈ B0.1 → w ≠ y → ({w, y} : B) ∉ Pairs M := fun B0 y hwB hyB hwy hP =>
    E19H4Absorb7Pd9.lin_disj_pair_triple hL hM hwy hwB hyB hP
  have hnb_nS1 : Disjoint (nb E w ∩ Y) S1Y := disjoint_left.mpr fun y h1 h2 => by
    dsimp only [S1Y] at h2; split_ifs at h2 with hw1
    · exact hpair_nB B1 y hw1 (mem_inter.mp h2).1 (fun h => disjoint_left.mp hdisj_YW (mem_inter.mp h2).2 (h ▸ hwW))
        (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h1).1)).1
    · exact absurd h2 (notMem_empty _)
  have hnb_nS2 : Disjoint (nb E w ∩ Y) S2Y := disjoint_left.mpr fun y h1 h2 => by
    dsimp only [S2Y] at h2; split_ifs at h2 with hw2
    · exact hpair_nB B2 y hw2 (mem_inter.mp h2).1 (fun h => disjoint_left.mp hdisj_YW (mem_inter.mp h2).2 (h ▸ hwW))
        (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h1).1)).1
    · exact absurd h2 (notMem_empty _)
  have hNY_nS1 : Disjoint NY_F4 S1Y := disjoint_left.mpr fun y h1 h2 => by
    dsimp only [S1Y] at h2; split_ifs at h2 with hw1
    · obtain ⟨_, q, hq, hyq⟩ := mem_filter.mp h1
      obtain ⟨hqA, _, hwq, _⟩ := mem_filter.mp hq
      have hwy : w ≠ y := fun h => disjoint_left.mp hdisj_YW (mem_inter.mp h2).2 (h ▸ hwW)
      have hqeq : q.1 = {w, y} := (eq_of_subset_of_card_le
        (insert_subset hwq (singleton_subset_iff.mpr hyq)) (by rw [card_pair hwy, pair2 (hA.1 q hqA).1])).symm
      exact hpair_nB B1 y hw1 (mem_inter.mp h2).1 hwy (hqeq ▸ (hA.1 q hqA).1)
    · exact absurd h2 (notMem_empty _)
  have hNY_nS2 : Disjoint NY_F4 S2Y := disjoint_left.mpr fun y h1 h2 => by
    dsimp only [S2Y] at h2; split_ifs at h2 with hw2
    · obtain ⟨_, q, hq, hyq⟩ := mem_filter.mp h1
      obtain ⟨hqA, _, hwq, _⟩ := mem_filter.mp hq
      have hwy : w ≠ y := fun h => disjoint_left.mp hdisj_YW (mem_inter.mp h2).2 (h ▸ hwW)
      have hqeq : q.1 = {w, y} := (eq_of_subset_of_card_le
        (insert_subset hwq (singleton_subset_iff.mpr hyq)) (by rw [card_pair hwy, pair2 (hA.1 q hqA).1])).symm
      exact hpair_nB B2 y hw2 (mem_inter.mp h2).1 hwy (hqeq ▸ (hA.1 q hqA).1)
    · exact absurd h2 (notMem_empty _)
  have hB1Y_ge : 3 - pop5 m1 ≤ (B1.1 ∩ Y).card := by
    have hsub : B1.1 ⊆ (B1.1 ∩ Y) ∪ (B1.1 ∩ W) := fun v hv => by
      rcases mem_union.mp (hun_V ▸ mem_univ v) with hxy | hvW
      · rcases mem_insert.mp hxy with rfl | hvY
        · exact absurd hv hB1_no_x
        · exact mem_union_left _ (mem_inter.mpr ⟨hv, hvY⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hv, hvW⟩)
    have h3 : 3 ≤ B1.1.card := (mem_filter.mp B1.2).2
    have := (card_le_card hsub).trans (card_union_le _ _); omega
  have hB2Y_ge : 3 - pop5 m2 ≤ (B2.1 ∩ Y).card := by
    have hsub : B2.1 ⊆ (B2.1 ∩ Y) ∪ (B2.1 ∩ W) := fun v hv => by
      rcases mem_union.mp (hun_V ▸ mem_univ v) with hxy | hvW
      · rcases mem_insert.mp hxy with rfl | hvY
        · exact absurd hv hB2_no_x
        · exact mem_union_left _ (mem_inter.mpr ⟨hv, hvY⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hv, hvW⟩)
    have h3 : 3 ≤ B2.1.card := (mem_filter.mp B2.2).2
    have := (card_le_card hsub).trans (card_union_le _ _); omega
  have huYW_le : uYW m1 m2 k.1 ≤ S1Y.card + S2Y.card := by
    unfold uYW; rw [hm1_b k, hm2_b k]
    dsimp only [S1Y, S2Y]
    by_cases h1 : ws k ∈ B1.1 <;> by_cases h2 : ws k ∈ B2.1 <;> simp [h1, h2] <;> omega
  have hsum_Y6 : (nb E w ∩ Y).card + p_k + uYW m1 m2 k.1 ≤ 6 := by
    have hsub : (nb E w ∩ Y) ∪ NY_F4 ∪ S1Y ∪ S2Y ⊆ Y :=
      union_subset (union_subset (union_subset inter_subset_right (filter_subset _ _))
        (by dsimp only [S1Y]; split_ifs; exact inter_subset_right; exact empty_subset _))
        (by dsimp only [S2Y]; split_ifs; exact inter_subset_right; exact empty_subset _)
    have hc := card_le_card hsub
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hnb_nS2, hNY_nS2⟩, hS12_disj⟩),
        card_union_of_disjoint (disjoint_union_left.mpr ⟨hnb_nS1, hNY_nS1⟩),
        card_union_of_disjoint hnb_nNY, hNYF4_card, hYcard] at hc
    omega
  -- Triple degree lower bounds: td0W ≤ td M w and tdMinW ≤ td M w!
  have htd0_le : td0W m1 m2 k.1 ≤ td M w := by
    let T0set : Finset (↑(Triples M)) :=
      (if ws k ∈ B1.1 then {B1} else ∅) ∪ (if ws k ∈ B2.1 then {B2} else ∅) ∪ (if 3 ≤ k.1 then {T0} else ∅)
    have hsub : T0set ⊆ ti (M := M) w := fun T hT => by
      simp only [T0set, mem_union] at hT
      rcases hT with (h1 | h2) | h3
      · split_ifs at h1 with hw1
        · rw [mem_singleton.mp h1]; exact mem_filter.mpr ⟨mem_attach _ _, hw1⟩
        · exact absurd h1 (notMem_empty _)
      · split_ifs at h2 with hw2
        · rw [mem_singleton.mp h2]; exact mem_filter.mpr ⟨mem_attach _ _, hw2⟩
        · exact absurd h2 (notMem_empty _)
      · split_ifs at h3 with hk3
        · rw [mem_singleton.mp h3]; refine mem_filter.mpr ⟨mem_attach _ _, ?_⟩
          dsimp only [w]; rw [hT0_eq]; fin_cases k <;> simp at hk3 ⊢
        · exact absurd h3 (notMem_empty _)
    have hne12 : B1 ≠ B2 := fun h => his_inj.ne (by decide) (hB1c.symm.trans ((congrArg c h).trans hB2c))
    have hne10 : B1 ≠ T0 := fun h => his_inj.ne (by decide) (hB1c.symm.trans ((congrArg c h).trans hT0c))
    have hne20 : B2 ≠ T0 := fun h => his_inj.ne (by decide) (hB2c.symm.trans ((congrArg c h).trans hT0c))
    have hd12 : Disjoint (if ws k ∈ B1.1 then ({B1} : Finset _) else ∅) (if ws k ∈ B2.1 then {B2} else ∅) := by
      split_ifs <;> simp [hne12]
    have hd10 : Disjoint (if ws k ∈ B1.1 then ({B1} : Finset _) else ∅) (if 3 ≤ k.1 then {T0} else ∅) := by
      split_ifs <;> simp [hne10]
    have hd20 : Disjoint (if ws k ∈ B2.1 then ({B2} : Finset _) else ∅) (if 3 ≤ k.1 then {T0} else ∅) := by
      split_ifs <;> simp [hne20]
    have hc := (card_le_card hsub).trans (ti_card (M := M) w).le
    dsimp only [T0set] at hc
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd10, hd20⟩), card_union_of_disjoint hd12] at hc
    unfold td0W; rw [hm1_b k, hm2_b k]
    by_cases h1 : ws k ∈ B1.1 <;> by_cases h2 : ws k ∈ B2.1 <;> by_cases h3 : 3 ≤ k.1 <;> simp [h1, h2, h3, Nat.ble_eq, b2n] at hc ⊢ <;> omega
  have hcsz3_1_w34 : csz3 = 1 → 3 ≤ k.1 → 3 ≤ td M w ∧ p_k = 0 := by
    intro hc1 hk3
    have hc3_1 : csz c (is 3) = 1 := by
      have hpos3 : 1 ≤ csz c (is 3) := by
        unfold csz cblk; exact card_pos.mpr ⟨T0, mem_filter.mpr ⟨mem_attach _ _, hT0c⟩⟩
      omega
    have h34 := a1a0_csz3_eq1 hM hno6 hc hbal htdx hT0_eq (hT0c ▸ hc3_1)
    have htd3 : 3 ≤ td M w := by
      fin_cases k <;> simp at hk3
      · exact h34.1
      · exact h34.2.1
    have hp0 : p_k = 0 := by
      by_contra hne
      obtain ⟨q, hq⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
      obtain ⟨hqA, hqF4, hwq, ⟨y, hy⟩⟩ := mem_filter.mp hq
      obtain ⟨hyq, hyY⟩ := mem_inter.mp hy
      have hwy : y ≠ w := fun h => disjoint_left.mp hdisj_YW hyY (h ▸ hwW)
      have hqeq : q.1 = {y, w} := (eq_of_subset_of_card_le
        (insert_subset hyq (singleton_subset_iff.mpr hwq)) (by rw [card_pair hwy, pair2 (hA.1 q hqA).1])).symm
      have hr5 := a1a0_swap_rdeg_ge hA hmin hrx hp0A hxp0 hf0x hw0p0 hw0x hf0w0 (hYeq ▸ hyY)
        ((Prod.ext hqeq rfl : q = ({y, w}, q.2)) ▸ hqA) (hF4_eq ▸ hqF4)
      have hvb := QuadCore.vertexBudget hM w; rw [← pd_eq_pairDegree] at hvb
      have htd_ld : td M w ≤ largeDegree L w := card_le_card fun b hb =>
        mem_filter.mpr ⟨QuadCore.subset hM (mem_filter.mp (mem_filter.mp hb).1).1,
          (mem_filter.mp (mem_filter.mp hb).1).2, (mem_filter.mp hb).2⟩
      have hrs := residual_split hA w
      have hpd_w : pd M w ≤ 5 := by omega
      have : rdeg M A w + ac A w ≤ 5 := by omega
      have hac1 : 1 ≤ ac A w := card_pos.mpr ⟨q, mem_filter.mpr ⟨hqA, hwq⟩⟩
      omega
    exact ⟨htd3, hp0⟩
  have htdM_le : tdMinW m1 m2 csz3 k.1 ≤ td M w := by
    unfold tdMinW
    by_cases h1 : csz3 = 1 ∧ 3 ≤ k.1
    · have : (csz3 == 1 && Nat.ble 3 k.1) = true := by simp [h1.1, Nat.ble_eq, h1.2]
      rw [this, if_pos rfl, maxN_eq]; exact max_le htd0_le (hcsz3_1_w34 h1.1 h1.2).1
    · have : (csz3 == 1 && Nat.ble 3 k.1) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ble_eq_false]; omega
      rw [this]; exact htd0_le
  -- Vertex budget: pd M w ≤ min 9 (11 - 2 * tdMinW)
  have hpd_le_cap : pd M w ≤ minN 9 (11 - 2 * tdMinW m1 m2 csz3 k.1) := by
    have h9 : pd M w ≤ 9 := pd_le_nine hM w
    have hvb := QuadCore.vertexBudget hM w; rw [← pd_eq_pairDegree] at hvb
    have htd_ld : td M w ≤ largeDegree L w := card_le_card fun b hb =>
      mem_filter.mpr ⟨QuadCore.subset hM (mem_filter.mp (mem_filter.mp hb).1).1,
        (mem_filter.mp (mem_filter.mp hb).1).2, (mem_filter.mp hb).2⟩
    rw [minN_eq]; exact le_min h9 (by omega)
  have hpd_split : rdeg M A w + ac A w = pd M w := residual_split hA w
  -- If p_k > 0, rdeg M A w ≥ 5 (by a1a0_swap_rdeg_ge)!
  have hr_ge5_of_p : 0 < p_k → 5 ≤ rdeg M A w := fun hp => by
    obtain ⟨q, hq⟩ := card_pos.mp hp
    obtain ⟨hqA, hqF4, hwq, ⟨y, hy⟩⟩ := mem_filter.mp hq
    obtain ⟨hyq, hyY⟩ := mem_inter.mp hy
    have hwy : y ≠ w := fun h => disjoint_left.mp hdisj_YW hyY (h ▸ hwW)
    have hqeq : q.1 = {y, w} := (eq_of_subset_of_card_le
      (insert_subset hyq (singleton_subset_iff.mpr hwq)) (by rw [card_pair hwy, pair2 (hA.1 q hqA).1])).symm
    exact a1a0_swap_rdeg_ge hA hmin hrx hp0A hxp0 hf0x hw0p0 hw0x hf0w0 (hYeq ▸ hyY)
      ((Prod.ext hqeq rfl : q = ({y, w}, q.2)) ▸ hqA) (hF4_eq ▸ hqF4)
  -- p_k ≤ pLim (2 for w0, 0 for csz3=1 ∧ k≥3, 4 otherwise)!
  have hp_le_lim : p_k ≤ (if k.1 == 0 then 2 else if csz3 == 1 && Nat.ble 3 k.1 then 0 else 4) := by
    have hQFY_inj : ∀ q1 ∈ QFY, ∀ q2 ∈ QFY, q1.2 = q2.2 → q1 = q2 := fun q1 h1 q2 h2 hcol => by
      by_contra hne
      exact disjoint_left.mp ((hA.2 q1 (mem_filter.mp h1).1 q2 (mem_filter.mp h2).1 hne).2 hcol) (mem_filter.mp h1).2.2.1 (mem_filter.mp h2).2.2.1
    have hQFY_img : QFY.card = (QFY.image Prod.snd).card := (card_image_of_injOn hQFY_inj).symm
    have hsub_F4 : QFY.image Prod.snd ⊆ F4 := fun col hc => by
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hc; exact (mem_filter.mp hq).2.1
    by_cases hk0 : k.1 = 0
    · have hk0' : k = 0 := Fin.ext hk0; subst hk0'
      have hsub2 : QFY.image Prod.snd ⊆ (F4.erase (is 0)).erase f0 := fun col hc => by
        obtain ⟨q, hq, rfl⟩ := mem_image.mp hc
        obtain ⟨hqA, hqF4, hwq, ⟨y, hy⟩⟩ := mem_filter.mp hq
        refine mem_erase.mpr ⟨fun h0 => hf0w0 (h0 ▸ mem_union_right _ (mem_pc.mpr ⟨q, hqA, hwq, rfl⟩)),
          mem_erase.mpr ⟨fun his0 => ?_, hqF4⟩⟩
        have hne_q : q ≠ (({x, ws 0} : B), is 0) := fun h => by
          have hf : q.1 = ({x, ws 0} : B) := congrArg Prod.fst h
          have hy1 : y ∈ ({x, ws 0} : B) := hf ▸ (mem_inter.mp hy).1
          rcases (show y = x ∨ y = ws 0 by simpa using hy1) with hyx | rfl
          · exact not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (hyx ▸ (hYeq ▸ (mem_inter.mp hy).2)))).1)
          · exact disjoint_left.mp hdisj_YW (mem_inter.mp hy).2 hwW
        exact disjoint_left.mp ((hA.2 q hqA _ hAxw0 hne_q).2 his0) (by dsimp only [w] at hwq; exact hwq) (by simp)
      have his0_F4 : is 0 ∈ F4 := by rw [hF4_eq]; unfold a1a0_F4; rw [hp0_eq]; simp
      have hf0_F4 : f0 ∈ F4 := by rw [hF4_eq]; unfold a1a0_F4; exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, hf0x⟩)
      have hf0_ne_is0 : f0 ≠ is 0 := fun h => hf0x (by rw [h]; exact mem_union_right _ (mem_pc.mpr ⟨_, hAxw0, by simp, rfl⟩))
      have hc2 : ((F4.erase (is 0)).erase f0).card = 2 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hf0_ne_is0, hf0_F4⟩), card_erase_of_mem his0_F4, hF4_c]
      simp only [Fin.val_zero, beq_self_eq_true, ↓reduceIte]
      exact (hQFY_img ▸ card_le_card hsub2).trans hc2.le
    · rw [if_neg (by simp [hk0])]
      by_cases h13 : csz3 = 1 ∧ 3 ≤ k.1
      · rw [if_pos (by simp [h13.1, Nat.ble_eq, h13.2])]; exact (hcsz3_1_w34 h13.1 h13.2).2.le
      · rw [if_neg (by by_cases h1a : csz3 = 1 <;> by_cases h1b : 3 ≤ k.1 <;> simp_all [Nat.ble_eq])]
        exact (hQFY_img ▸ card_le_card hsub_F4).trans hF4_c.le
  -- Base assigned pairs ba = (if k < 3 then 1 else 0), disjoint from QFY!
  let ba_k := if Nat.blt k.1 3 then 1 else 0
  have hba_p_le_ac : ba_k + p_k ≤ ac A w := by
    have hQFY_sub : QFY ⊆ ai A w := fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.2.1⟩
    by_cases hk3 : k.1 < 3
    · have hba1 : ba_k = 1 := by dsimp only [ba_k]; rw [if_pos (Nat.blt_eq.mpr hk3)]
      have hqx : ∃ col : I, (({x, w} : B), col) ∈ A := by
        fin_cases k <;> simp at hk3
        · exact ⟨is 0, hAxw0⟩
        · exact ⟨is 1, hAxw1⟩
        · exact ⟨is 2, hAxw2⟩
      obtain ⟨col, hqxA⟩ := hqx
      have hqx_ai : (({x, w} : B), col) ∈ ai A w := mem_filter.mpr ⟨hqxA, by simp⟩
      have hqx_notQFY : (({x, w} : B), col) ∉ QFY := fun h => by
        obtain ⟨_, _, _, ⟨y, hy⟩⟩ := mem_filter.mp h
        obtain ⟨hyq, hyY⟩ := mem_inter.mp hy
        rcases (show y = x ∨ y = w by simpa using hyq) with rfl | rfl
        · exact not_self_nb y (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (hYeq ▸ hyY))).1)
        · exact disjoint_left.mp hdisj_YW hyY hwW
      have hsub : insert (({x, w} : B), col) QFY ⊆ ai A w := insert_subset hqx_ai hQFY_sub
      have := card_le_card hsub; rw [card_insert_of_notMem hqx_notQFY] at this; unfold ac; omega
    · have hba0 : ba_k = 0 := by dsimp only [ba_k]; rw [if_neg (by simp [Nat.blt_eq, hk3])]
      have := card_le_card hQFY_sub; unfold ac; omega
  -- u_k properties: u_k < 8, sub3 bu_k u_k = true, pop3 u_k = (used c A w ∩ U3).card!
  have hu_mk := ny2_bit_mk3 (decide (is 1 ∈ used c A w)) (decide (is 2 ∈ used c A w)) (decide (is 3 ∈ used c A w))
  have hu_lt : u_k < 8 := hu_mk.1
  have hu_bits : ∀ j : Fin 3, bit u_k j.1 = decide (is ⟨j.1 + 1, by omega⟩ ∈ used c A w) := fun j => by
    fin_cases j; exact hu_mk.2.1; exact hu_mk.2.2.1; exact hu_mk.2.2.2
  have hbu_lt : buW m1 m2 k.1 < 8 := by
    have hlt3 (b0 b1 b2 : Bool) : b2n b0 + b2n b1 * 2 + b2n b2 * 4 < 8 := (ny2_bit_mk3 b0 b1 b2).1
    have hkv : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3 ∨ k.1 = 4 := by omega
    rcases hkv with hk | hk | hk | hk | hk <;> rw [hk] <;> unfold buW
    · have := hlt3 (bit m1 0) (bit m2 0) false; simp [b2n] at this ⊢; omega
    · have := hlt3 true (bit m2 1) false; simp [b2n] at this ⊢; omega
    · have := hlt3 (bit m1 2) true false; simp [b2n] at this ⊢; omega
    · have := hlt3 (bit m1 3) (bit m2 3) true; simp [b2n] at this ⊢; omega
    · have := hlt3 (bit m1 4) (bit m2 4) true; simp [b2n] at this ⊢; omega
  have hbu_bits : ∀ j : Fin 3, bit (buW m1 m2 k.1) j.1 = true → is ⟨j.1 + 1, by omega⟩ ∈ used c A w := by
    intro j hj
    have hb_imp : ∀ b0 b1 b2 : Bool,
        (b0 = true → is 1 ∈ used c A w) → (b1 = true → is 2 ∈ used c A w) → (b2 = true → is 3 ∈ used c A w) →
        bit (b2n b0 + b2n b1 * 2 + b2n b2 * 4) j.1 = true → is ⟨j.1 + 1, by omega⟩ ∈ used c A w := by
      intro b0 b1 b2 h0 h1 h2 hb
      have hm := ny2_bit_mk3 b0 b1 b2
      fin_cases j
      · exact h0 (hm.2.1 ▸ hb)
      · exact h1 (hm.2.2.1 ▸ hb)
      · exact h2 (hm.2.2.2 ▸ hb)
    have hB1_in : bit m1 k.1 = true → is 1 ∈ used c A w := fun h =>
      mem_union_left _ (mem_tc.mpr ⟨B1, decide_eq_true_eq.mp (hm1_b k ▸ h), hB1c⟩)
    have hB2_in : bit m2 k.1 = true → is 2 ∈ used c A w := fun h =>
      mem_union_left _ (mem_tc.mpr ⟨B2, decide_eq_true_eq.mp (hm2_b k ▸ h), hB2c⟩)
    have hkv : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3 ∨ k.1 = 4 := by omega
    rcases hkv with hk | hk | hk | hk | hk
    · rw [hk] at hB1_in hB2_in hj; exact hb_imp (bit m1 0) (bit m2 0) false hB1_in hB2_in (by intro h; exact Bool.noConfusion h) (by simpa [buW, b2n] using hj)
    · have hk1 : k = 1 := Fin.ext hk
      rw [hk] at hB2_in hj; exact hb_imp true (bit m2 1) false (fun _ => mem_union_right _ (mem_pc.mpr ⟨_, hAxw1, by dsimp only [w]; rw [hk1]; simp, rfl⟩)) hB2_in (by intro h; exact Bool.noConfusion h) (by simpa [buW, b2n] using hj)
    · have hk2 : k = 2 := Fin.ext hk
      rw [hk] at hB1_in hj; exact hb_imp (bit m1 2) true false hB1_in (fun _ => mem_union_right _ (mem_pc.mpr ⟨_, hAxw2, by dsimp only [w]; rw [hk2]; simp, rfl⟩)) (by intro h; exact Bool.noConfusion h) (by simpa [buW, b2n] using hj)
    · have hk3 : k = 3 := Fin.ext hk
      rw [hk] at hB1_in hB2_in hj; exact hb_imp (bit m1 3) (bit m2 3) true hB1_in hB2_in (fun _ => mem_union_left _ (mem_tc.mpr ⟨T0, by dsimp only [w]; rw [hk3, hT0_eq]; simp, hT0c⟩)) (by simpa [buW, b2n, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hj)
    · have hk4 : k = 4 := Fin.ext hk
      rw [hk] at hB1_in hB2_in hj; exact hb_imp (bit m1 4) (bit m2 4) true hB1_in hB2_in (fun _ => mem_union_left _ (mem_tc.mpr ⟨T0, by dsimp only [w]; rw [hk4, hT0_eq]; simp, hT0c⟩)) (by simpa [buW, b2n, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hj)
  have hsub_bu : sub3 (buW m1 m2 k.1) u_k = true := by
    unfold sub3; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · cases h : bit (buW m1 m2 k.1) 0; left; rfl; right; rw [show bit u_k 0 = decide (is 1 ∈ used c A w) from hu_bits 0, decide_eq_true_eq]; exact hbu_bits 0 h
    · cases h : bit (buW m1 m2 k.1) 1; left; rfl; right; rw [show bit u_k 1 = decide (is 2 ∈ used c A w) from hu_bits 1, decide_eq_true_eq]; exact hbu_bits 1 h
    · cases h : bit (buW m1 m2 k.1) 2; left; rfl; right; rw [show bit u_k 2 = decide (is 3 ∈ used c A w) from hu_bits 2, decide_eq_true_eq]; exact hbu_bits 2 h
  have hpop_u : pop3 u_k = (used c A w ∩ U3).card := by
    have h1 : used c A w ∩ U3 = U3.filter (fun col => col ∈ used c A w) := by ext col; simp [and_comm]
    rw [h1, hU3_eq, card_eq_sum_ones, sum_filter, sum_insert (by simp [his_inj.ne]), sum_pair (his_inj.ne (by decide))]
    unfold pop3
    rw [show bit u_k 0 = decide (is 1 ∈ used c A w) from hu_bits 0,
        show bit u_k 1 = decide (is 2 ∈ used c A w) from hu_bits 1,
        show bit u_k 2 = decide (is 3 ∈ used c A w) from hu_bits 2]
    simp only [b2n]; by_cases h1 : is 1 ∈ used c A w <;> by_cases h2 : is 2 ∈ used c A w <;> by_cases h3 : is 3 ∈ used c A w <;> simp [h1, h2, h3]
  -- F4 used colors on w: mfW k.1 p_k ≤ (used c A w ∩ F4).card ≤ maxF4!
  have hF4_used_bounds : mfW k.1 p_k ≤ (used c A w ∩ F4).card ∧ (used c A w ∩ F4).card ≤ (if k.1 == 0 then 3 else 4) := by
    have hp_le_F4 : p_k ≤ (used c A w ∩ F4).card := by
      have hQFY_inj : ∀ q1 ∈ QFY, ∀ q2 ∈ QFY, q1.2 = q2.2 → q1 = q2 := fun q1 h1 q2 h2 hcol => by
        by_contra hne
        exact disjoint_left.mp ((hA.2 q1 (mem_filter.mp h1).1 q2 (mem_filter.mp h2).1 hne).2 hcol) (mem_filter.mp h1).2.2.1 (mem_filter.mp h2).2.2.1
      have hsub : QFY.image Prod.snd ⊆ used c A w ∩ F4 := fun col hc => by
        obtain ⟨q, hq, rfl⟩ := mem_image.mp hc
        exact mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨q, (mem_filter.mp hq).1, (mem_filter.mp hq).2.2.1, rfl⟩), (mem_filter.mp hq).2.1⟩
      dsimp only [p_k]; rw [← card_image_of_injOn hQFY_inj]; exact card_le_card hsub
    have hhi : (used c A w ∩ F4).card ≤ (if k.1 == 0 then 3 else 4) := by
      by_cases hk0 : k.1 = 0
      · have hk0' : k = 0 := Fin.ext hk0; subst hk0'
        have hf0_F4 : f0 ∈ F4 := by rw [hF4_eq]; unfold a1a0_F4; exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, hf0x⟩)
        have hsub : used c A (ws 0) ∩ F4 ⊆ F4.erase f0 := fun col hc =>
          mem_erase.mpr ⟨fun h => hf0w0 (h ▸ (mem_inter.mp hc).1), (mem_inter.mp hc).2⟩
        simp only [Fin.val_zero, beq_self_eq_true, ↓reduceIte]
        exact (card_le_card hsub).trans (by rw [card_erase_of_mem hf0_F4, hF4_c])
      · rw [if_neg (by simp [hk0])]
        exact (card_le_card inter_subset_right).trans hF4_c.le
    refine ⟨?_, hhi⟩
    unfold mfW
    by_cases hk0 : k.1 = 0
    · have hk0' : k = 0 := Fin.ext hk0; subst hk0'
      simp only [Fin.val_zero, beq_self_eq_true, ↓reduceIte]
      have hQFY_inj : ∀ q1 ∈ QFY, ∀ q2 ∈ QFY, q1.2 = q2.2 → q1 = q2 := fun q1 h1 q2 h2 hcol => by
        by_contra hne
        exact disjoint_left.mp ((hA.2 q1 (mem_filter.mp h1).1 q2 (mem_filter.mp h2).1 hne).2 hcol) (mem_filter.mp h1).2.2.1 (mem_filter.mp h2).2.2.1
      have his0_not : is 0 ∉ QFY.image Prod.snd := fun hc => by
        obtain ⟨q, hq, hqc⟩ := mem_image.mp hc
        obtain ⟨hqA, _, hwq, ⟨y, hy⟩⟩ := mem_filter.mp hq
        have hne_q : q ≠ (({x, ws 0} : B), is 0) := fun h => by
          have hf : q.1 = ({x, ws 0} : B) := congrArg Prod.fst h
          have hy1 : y ∈ ({x, ws 0} : B) := hf ▸ (mem_inter.mp hy).1
          rcases (show y = x ∨ y = ws 0 by simpa using hy1) with hyx | rfl
          · exact not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (hyx ▸ (hYeq ▸ (mem_inter.mp hy).2)))).1)
          · exact disjoint_left.mp hdisj_YW (mem_inter.mp hy).2 hwW
        exact disjoint_left.mp ((hA.2 q hqA _ hAxw0 hne_q).2 hqc) (by dsimp only [w] at hwq; exact hwq) (by simp)
      have hsub : insert (is 0) (QFY.image Prod.snd) ⊆ used c A (ws 0) ∩ F4 :=
        insert_subset (mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨_, hAxw0, by simp, rfl⟩), by rw [hF4_eq]; unfold a1a0_F4; rw [hp0_eq]; simp⟩)
          (fun col hc => by obtain ⟨q, hq, rfl⟩ := mem_image.mp hc; exact mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨q, (mem_filter.mp hq).1, (mem_filter.mp hq).2.2.1, rfl⟩), (mem_filter.mp hq).2.1⟩)
      have := card_le_card hsub; rw [card_insert_of_notMem his0_not, card_image_of_injOn hQFY_inj] at this; dsimp only [w]; dsimp only [p_k]; omega
    · rw [if_neg (by simp [hk0])]
      by_cases hk3 : k.1 < 3
      · have h12 : (k.1 == 1 || k.1 == 2) = true := by fin_cases k <;> simp at hk0 hk3 ⊢
        rw [if_pos h12, maxN_eq]
        refine max_le ?_ hp_le_F4
        have hF0_sub : (univ : Finset I) \ used c A x ⊆ used c A w ∩ F4 := fun f hf => by
          have hfx := (mem_sdiff.mp hf).2
          have hfw : f ∈ used c A w := by
            fin_cases k <;> simp at hk0 hk3
            · exact (hF0_w12 f hfx).1
            · exact (hF0_w12 f hfx).2
          exact mem_inter.mpr ⟨hfw, by rw [hF4_eq]; unfold a1a0_F4; exact mem_insert_of_mem hf⟩
        have hF0_c : ((univ : Finset I) \ used c A x).card = 3 := by
          have hux : (used c A x).card = 4 := by rw [used_card hc hA x, htdx, hacx]
          have := card_sdiff_add_card_eq_card (subset_univ (used c A x))
          rw [card_univ, Fintype.card_fin, hux] at this; omega
        exact hF0_c ▸ card_le_card hF0_sub
      · have h12 : (k.1 == 1 || k.1 == 2) = false := by fin_cases k <;> simp at hk0 hk3 ⊢
        rw [if_neg (by rw [h12]; decide)]; exact hp_le_F4
  have hused_split : (used c A w).card = (used c A w ∩ U3).card + (used c A w ∩ F4).card := by
    have hun : (used c A w ∩ U3) ∪ (used c A w ∩ F4) = used c A w := by
      ext col; simp only [mem_union, mem_inter]
      have := mem_union.mp (hFU_univ ▸ mem_univ col); tauto
    have hd : Disjoint (used c A w ∩ U3) (used c A w ∩ F4) :=
      disjoint_left.mpr fun col h1 h2 => disjoint_left.mp hdisj_FU (mem_inter.mp h2).2 (mem_inter.mp h1).2
    rw [← card_union_of_disjoint hd, hun]
  have huMin_le : pop3 u_k + mfW k.1 p_k ≤ (used c A w).card := by omega
  have hu_le_max : (used c A w).card ≤ (if k.1 == 0 then 3 else 4) + pop3 u_k := by omega
  -- Used-card and ac/rdeg budget relations from pd + 2*td ≤ 11 and ac + td = |used|!
  have hused_eq : (used c A w).card = td M w + ac A w := used_card hc hA w
  have hvb := QuadCore.vertexBudget hM w; rw [← pd_eq_pairDegree] at hvb
  have htd_ld : td M w ≤ largeDegree L w := card_le_card fun b hb =>
    mem_filter.mpr ⟨QuadCore.subset hM (mem_filter.mp (mem_filter.mp hb).1).1,
      (mem_filter.mp (mem_filter.mp hb).1).2, (mem_filter.mp hb).2⟩
  -- Key: rdeg + ac + 2*td ≤ 11 and ac + td = |used| => 2*|used| + rdeg - 11 ≤ ac!
  have hna_budget : 2 * (used c A w).card + rdeg M A w - 11 ≤ ac A w := by omega
  -- Key: forcedA from ex0, ex1, csz3!
  have hforced_ac : ∀ (ex0 ex1 : Nat), (ex0 = 0 → csz c (is 1) = 1) → (ex1 = 0 → csz c (is 2) = 1) →
      let fm := (if ex0 == 0 then 1 else 0) + (if ex1 == 0 then 2 else 0) + (if csz3 == 1 then 4 else 0)
      ba_k + p_k + pop3 (and3 (diff3 u_k (buW m1 m2 k.1)) fm) ≤ ac A w := by
    intro ex0 ex1 hex0 hex1 fm
    -- Any U3 color j in diff3 u_k bu_k AND in fm CANNOT be in tc c w (since its unique triple doesn't contain w!), so it's in pc A w!
    -- Those pairs have colors in U3, disjoint from QFY (colors in F4) AND disjoint from ({x, w}, col) (since if k < 3, col = is k: for k=0 is 0 ∈ F4, for k=1 bit bu 0 = true, for k=2 bit bu 1 = true)!
    let S_U3 := (U3.filter fun col => col ∈ pc A w ∧
      (col = is 1 → ex0 = 0 ∧ bit (buW m1 m2 k.1) 0 = false) ∧
      (col = is 2 → ex1 = 0 ∧ bit (buW m1 m2 k.1) 1 = false) ∧
      (col = is 3 → csz3 = 1 ∧ bit (buW m1 m2 k.1) 2 = false))
    have hcard_fa : pop3 (and3 (diff3 u_k (buW m1 m2 k.1)) fm) ≤ S_U3.card := by
      have hm_d := ny2_bit_mk3 (bit u_k 0 && !bit (buW m1 m2 k.1) 0) (bit u_k 1 && !bit (buW m1 m2 k.1) 1) (bit u_k 2 && !bit (buW m1 m2 k.1) 2)
      have hm_f := ny2_bit_mk3 (ex0 == 0) (ex1 == 0) (csz3 == 1)
      have hfm_eq : fm = b2n (ex0 == 0) + b2n (ex1 == 0) * 2 + b2n (csz3 == 1) * 4 := by
        dsimp only [fm]; cases (ex0 == 0) <;> cases (ex1 == 0) <;> cases (csz3 == 1) <;> simp [b2n]
      have hm_a := ny2_bit_mk3 (bit (diff3 u_k (buW m1 m2 k.1)) 0 && bit fm 0)
        (bit (diff3 u_k (buW m1 m2 k.1)) 1 && bit fm 1) (bit (diff3 u_k (buW m1 m2 k.1)) 2 && bit fm 2)
      have hpop_eq : pop3 (and3 (diff3 u_k (buW m1 m2 k.1)) fm) =
          b2n (bit (diff3 u_k (buW m1 m2 k.1)) 0 && bit fm 0) +
          b2n (bit (diff3 u_k (buW m1 m2 k.1)) 1 && bit fm 1) +
          b2n (bit (diff3 u_k (buW m1 m2 k.1)) 2 && bit fm 2) := by
        unfold pop3 and3; rw [hm_a.2.1, hm_a.2.2.1, hm_a.2.2.2]
      have hS_eq : S_U3.card = (if is 1 ∈ S_U3 then 1 else 0) + (if is 2 ∈ S_U3 then 1 else 0) + (if is 3 ∈ S_U3 then 1 else 0) := by
        have hsub : S_U3 ⊆ U3 := filter_subset _ _
        have heq : S_U3 = U3.filter (fun col => col ∈ S_U3) := by ext col; simp only [mem_filter]; exact ⟨fun h => ⟨hsub h, h⟩, fun h => h.2⟩
        conv_lhs => rw [heq, hU3_eq, card_eq_sum_ones, sum_filter, sum_insert (by simp [his_inj.ne]), sum_pair (his_inj.ne (by decide)), ← add_assoc]
      have huniq : ∀ (col : I) (B0 : ↑(Triples M)), c B0 = col → csz c col = 1 → w ∉ B0.1 → col ∈ used c A w → col ∈ pc A w := by
        intro col B0 hBc hcsz1 hwB hcol
        rcases mem_union.mp hcol with htc | hpc
        · exfalso; obtain ⟨T, hwT, hTc⟩ := mem_tc.mp htc
          obtain ⟨Z, hZ⟩ := card_eq_one.mp hcsz1
          have h1 : T = Z := mem_singleton.mp (hZ ▸ mem_filter.mpr ⟨mem_attach _ _, hTc⟩)
          have h2 : B0 = Z := mem_singleton.mp (hZ ▸ mem_filter.mpr ⟨mem_attach _ _, hBc⟩)
          exact hwB ((h1.trans h2.symm) ▸ hwT)
        · exact hpc
      have h0 : b2n (bit (diff3 u_k (buW m1 m2 k.1)) 0 && bit fm 0) ≤ if is 1 ∈ S_U3 then 1 else 0 := by
        rw [show bit (diff3 u_k (buW m1 m2 k.1)) 0 = (bit u_k 0 && !bit (buW m1 m2 k.1) 0) from hm_d.2.1,
            hfm_eq, hm_f.2.1]
        cases h1 : (bit u_k 0 && !bit (buW m1 m2 k.1) 0 && (ex0 == 0))
        · simp [b2n]
        · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h1
          have hin : is 1 ∈ used c A w := decide_eq_true_eq.mp (hu_bits 0 ▸ h1.1.1)
          have hnwB1 : w ∉ B1.1 := by
            have hbu0 : bit (buW m1 m2 k.1) 0 = false := h1.1.2
            have : bit m1 k.1 = false := by
              have hkv : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3 ∨ k.1 = 4 := by omega
              rcases hkv with hk | hk | hk | hk | hk <;> rw [hk] at hbu0 ⊢ <;> unfold buW at hbu0
              · cases h1 : bit m1 0 <;> cases h2 : bit m2 0 <;> simp [h1, h2, b2n] at hbu0 ⊢ <;> (revert hbu0; decide)
              · cases h1 : bit m1 1 <;> cases h2 : bit m2 1 <;> simp [h1, h2, b2n] at hbu0 ⊢ <;> (revert hbu0; decide)
              · cases h1 : bit m1 2 <;> simp [h1, b2n] at hbu0 ⊢ <;> (revert hbu0; decide)
              · cases h1 : bit m1 3 <;> cases h2 : bit m2 3 <;> simp [h1, h2, b2n] at hbu0 ⊢ <;> (revert hbu0; decide)
              · cases h1 : bit m1 4 <;> cases h2 : bit m2 4 <;> simp [h1, h2, b2n] at hbu0 ⊢ <;> (revert hbu0; decide)
            exact decide_eq_false_iff_not.mp (hm1_b k ▸ this)
          have hmem : is 1 ∈ S_U3 := mem_filter.mpr ⟨by rw [hU3_eq]; simp, huniq _ B1 hB1c (hex0 h1.2) hnwB1 hin,
            fun _ => ⟨h1.2, h1.1.2⟩, fun h => absurd h (his_inj.ne (by decide)), fun h => absurd h (his_inj.ne (by decide))⟩
          simp [hmem, b2n]
      have h1 : b2n (bit (diff3 u_k (buW m1 m2 k.1)) 1 && bit fm 1) ≤ if is 2 ∈ S_U3 then 1 else 0 := by
        rw [show bit (diff3 u_k (buW m1 m2 k.1)) 1 = (bit u_k 1 && !bit (buW m1 m2 k.1) 1) from hm_d.2.2.1,
            hfm_eq, hm_f.2.2.1]
        cases hb : (bit u_k 1 && !bit (buW m1 m2 k.1) 1 && (ex1 == 0))
        · simp [b2n]
        · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hb
          have hin : is 2 ∈ used c A w := decide_eq_true_eq.mp (hu_bits 1 ▸ hb.1.1)
          have hnwB2 : w ∉ B2.1 := by
            have hbu1 : bit (buW m1 m2 k.1) 1 = false := hb.1.2
            have : bit m2 k.1 = false := by
              have hkv : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3 ∨ k.1 = 4 := by omega
              rcases hkv with hk | hk | hk | hk | hk <;> rw [hk] at hbu1 ⊢ <;> unfold buW at hbu1
              · cases h1 : bit m1 0 <;> cases h2 : bit m2 0 <;> simp [h1, h2, b2n] at hbu1 ⊢ <;> (revert hbu1; decide)
              · cases h2 : bit m2 1 <;> simp [h2, b2n] at hbu1 ⊢ <;> (revert hbu1; decide)
              · cases h1 : bit m1 2 <;> cases h2 : bit m2 2 <;> simp [h1, h2, b2n] at hbu1 ⊢ <;> (revert hbu1; decide)
              · cases h1 : bit m1 3 <;> cases h2 : bit m2 3 <;> simp [h1, h2, b2n] at hbu1 ⊢ <;> (revert hbu1; decide)
              · cases h1 : bit m1 4 <;> cases h2 : bit m2 4 <;> simp [h1, h2, b2n] at hbu1 ⊢ <;> (revert hbu1; decide)
            exact decide_eq_false_iff_not.mp (hm2_b k ▸ this)
          have hmem : is 2 ∈ S_U3 := mem_filter.mpr ⟨by rw [hU3_eq]; simp, huniq _ B2 hB2c (hex1 hb.2) hnwB2 hin,
            fun h => absurd h (his_inj.ne (by decide)), fun _ => ⟨hb.2, hb.1.2⟩, fun h => absurd h (his_inj.ne (by decide))⟩
          simp [hmem, b2n]
      have h2 : b2n (bit (diff3 u_k (buW m1 m2 k.1)) 2 && bit fm 2) ≤ if is 3 ∈ S_U3 then 1 else 0 := by
        rw [show bit (diff3 u_k (buW m1 m2 k.1)) 2 = (bit u_k 2 && !bit (buW m1 m2 k.1) 2) from hm_d.2.2.2,
            hfm_eq, hm_f.2.2.2]
        cases hb : (bit u_k 2 && !bit (buW m1 m2 k.1) 2 && (csz3 == 1))
        · simp [b2n]
        · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hb
          have hin : is 3 ∈ used c A w := decide_eq_true_eq.mp (hu_bits 2 ▸ hb.1.1)
          have hnwT0 : w ∉ T0.1 := by
            have hbu2 : bit (buW m1 m2 k.1) 2 = false := hb.1.2
            dsimp only [w]; rw [hT0_eq]; fin_cases k <;> unfold buW at hbu2
            · simp only [Fin.zero_eta, mem_insert, mem_singleton, not_or]; exact ⟨hwx, hws_inj.ne (by decide), hws_inj.ne (by decide)⟩
            · simp only [Fin.mk_one, mem_insert, mem_singleton, not_or]; exact ⟨hwx, hws_inj.ne (by decide), hws_inj.ne (by decide)⟩
            · simp only [mem_insert, mem_singleton, not_or]; exact ⟨hwx, hws_inj.ne (by decide), hws_inj.ne (by decide)⟩
            · exfalso; cases h1 : bit m1 3 <;> cases h2 : bit m2 3 <;> simp [h1, h2, b2n] at hbu2 <;> (revert hbu2; decide)
            · exfalso; cases h1 : bit m1 4 <;> cases h2 : bit m2 4 <;> simp [h1, h2, b2n] at hbu2 <;> (revert hbu2; decide)
          have hc3_1 : csz c (is 3) = 1 := by
            have hpos3 : 1 ≤ csz c (is 3) := card_pos.mpr ⟨T0, mem_filter.mpr ⟨mem_attach _ _, hT0c⟩⟩
            omega
          have hmem : is 3 ∈ S_U3 := mem_filter.mpr ⟨by rw [hU3_eq]; simp, huniq _ T0 hT0c hc3_1 hnwT0 hin,
            fun h => absurd h (his_inj.ne (by decide)), fun h => absurd h (his_inj.ne (by decide)), fun _ => ⟨hb.2, hb.1.2⟩⟩
          simp [hmem, b2n]
      omega
    -- Map each col ∈ S_U3 to its unique pair in ai A w; disjoint from QFY (colors in F4) and from ({x,w}, col_k)!
    let Q_SU3 := (ai A w).filter fun q => q.2 ∈ S_U3
    have hQS_ge : S_U3.card ≤ Q_SU3.card := by
      have hsub : S_U3 ⊆ Q_SU3.image Prod.snd := fun col hc => by
        obtain ⟨q, hqA, hwq, hqc⟩ := mem_pc.mp (mem_filter.mp hc).2.1
        exact mem_image.mpr ⟨q, mem_filter.mpr ⟨mem_filter.mpr ⟨hqA, hwq⟩, hqc ▸ hc⟩, hqc⟩
      exact (card_le_card hsub).trans card_image_le
    have hdisj_FQ : Disjoint QFY Q_SU3 := disjoint_left.mpr fun q h1 h2 =>
      disjoint_left.mp hdisj_FU (mem_filter.mp h1).2.1 (filter_subset _ _ (mem_filter.mp h2).2)
    have hQFY_sub : QFY ⊆ ai A w := fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.2.1⟩
    by_cases hk3 : k.1 < 3
    · have hba1 : ba_k = 1 := by dsimp only [ba_k]; rw [if_pos (by simp [Nat.blt_eq, hk3])]
      have hqx : ∃ col : I, (({x, w} : B), col) ∈ A ∧ col ∉ S_U3 := by
        fin_cases k <;> simp at hk3
        · exact ⟨is 0, hAxw0, fun h => by
            have := filter_subset _ _ h; rw [hU3_eq] at this; simp [his_inj.ne] at this⟩
        · exact ⟨is 1, hAxw1, fun h => by
            have hbu0 := ((mem_filter.mp h).2.2.1 rfl).2
            have : bit (buW m1 m2 1) 0 = true := by unfold buW; cases h2 : bit m2 1 <;> simp [h2, b2n, bit, pow2]
            rw [this] at hbu0; exact Bool.noConfusion hbu0⟩
        · exact ⟨is 2, hAxw2, fun h => by
            have hbu1 := ((mem_filter.mp h).2.2.2.1 rfl).2
            have : bit (buW m1 m2 2) 1 = true := by unfold buW; cases h1 : bit m1 2 <;> simp [h1, b2n, bit, pow2]
            rw [this] at hbu1; exact Bool.noConfusion hbu1⟩
      obtain ⟨col, hqxA, hqx_nS⟩ := hqx
      have hqx_ai : (({x, w} : B), col) ∈ ai A w := mem_filter.mpr ⟨hqxA, by simp⟩
      have hqx_notQFY : (({x, w} : B), col) ∉ QFY := fun h => by
        obtain ⟨_, _, _, ⟨y, hy⟩⟩ := mem_filter.mp h
        rcases (show y = x ∨ y = w by simpa using (mem_inter.mp hy).1) with rfl | rfl
        · exact not_self_nb y (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (hYeq ▸ (mem_inter.mp hy).2))).1)
        · exact disjoint_left.mp hdisj_YW (mem_inter.mp hy).2 hwW
      have hqx_notQS : (({x, w} : B), col) ∉ Q_SU3 := fun h => hqx_nS (mem_filter.mp h).2
      have hsub : insert (({x, w} : B), col) (QFY ∪ Q_SU3) ⊆ ai A w :=
        insert_subset hqx_ai (union_subset hQFY_sub (filter_subset _ _))
      have hc := card_le_card hsub
      rw [card_insert_of_notMem (by simp [hqx_notQFY, hqx_notQS]), card_union_of_disjoint hdisj_FQ] at hc
      unfold ac; omega
    · have hba0 : ba_k = 0 := by dsimp only [ba_k]; rw [if_neg (by simp [Nat.blt_eq, hk3])]
      have hsub : QFY ∪ Q_SU3 ⊆ ai A w := union_subset hQFY_sub (filter_subset _ _)
      have hc := card_le_card hsub
      rw [card_union_of_disjoint hdisj_FQ] at hc; unfold ac; omega
  -- Construct u : UOpt in buildUs and o : EOpt in buildEOpts!
  let cap_k := minN 9 (11 - 2 * tdMinW m1 m2 csz3 k.1)
  let nw_k := r_k - degW ew k.1
  let ma_k := cap_k - r_k
  let maxF4_k := if k.1 == 0 then 3 else 4
  let mfF4_k := mfW k.1 p_k
  let pu_k := pop3 u_k
  let uMin_k := pu_k + mfF4_k
  let miss_k := diff3 u_k (buW m1 m2 k.1)
  let forcedA_k := if csz3 == 1 && bit miss_k 2 then 1 else 0
  let na_k := maxN (ba_k + p_k + forcedA_k) (2 * uMin_k + r_k - 11)
  let uh_k := minN 7 (minN (maxF4_k + pu_k) ((11 - r_k + ma_k) / 2))
  let mtCap_k := (if k.1 == 0 then 2 else 4) - p_k
  let mtRaw_k := 11 - r_k - uMin_k - td0W m1 m2 k.1
  let mt0_k := minN mtCap_k mtRaw_k
  let pt_k := (11 + r_k + ma_k) / 2
  let rCapU_k := minN 6 (minN (cap_k - ba_k - forcedA_k) ((11 + cap_k - 2 * uMin_k) / 2))
  let nwHi_k := if p_k == 0 then minN (6 - uYW m1 m2 k.1) (rCapU_k - degW ew k.1) else nw_k
  let mtSlack_k := if p_k == 0 then minN nwHi_k (mtRaw_k - mtCap_k) else 0
  let uOpt : UOpt := UOpt.mk u_k na_k uMin_k uh_k mt0_k pt_k miss_k (r_k + na_k + nw_k + p_k) (r_k + uMin_k + nw_k) nwHi_k mtSlack_k (r_k + na_k + 2 * nw_k) ((r_k + na_k + nw_k + p_k) + 4 - p_k) ((r_k + na_k + nw_k + p_k) + 8 - 2 * p_k)
  have hr_le_rdeg : r_k ≤ rdeg M A w := by
    dsimp only [r_k]; split_ifs
    · omega
    · exact le_rfl
  have hr_eq_of_p : 0 < p_k → r_k = rdeg M A w := fun hp => by
    dsimp only [r_k]; rw [if_neg (by simp; omega)]
  have hforcedA_le : ba_k + p_k + forcedA_k ≤ ac A w := by
    have h := hforced_ac 1 1 (by intro h; omega) (by intro h; omega)
    have hfm : (if (1 : Nat) == 0 then 1 else 0) + (if (1 : Nat) == 0 then 2 else 0) + (if csz3 == 1 then 4 else 0) =
        if csz3 == 1 then 4 else 0 := by simp
    rw [hfm] at h
    have hpop_eq : pop3 (and3 miss_k (if csz3 == 1 then 4 else 0)) = forcedA_k := by
      dsimp only [forcedA_k]
      by_cases hc1 : csz3 = 1
      · simp only [hc1, beq_self_eq_true, ↓reduceIte, Bool.true_and]
        have hm := ny2_bit_mk3 (bit miss_k 0 && bit 4 0) (bit miss_k 1 && bit 4 1) (bit miss_k 2 && bit 4 2)
        unfold pop3 and3; rw [hm.2.1, hm.2.2.1, hm.2.2.2]
        cases h : bit miss_k 2 <;> simp [h, b2n, bit, pow2]
      · simp only [beq_eq_false_iff_ne.mpr hc1, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        have : and3 miss_k 0 = 0 := by unfold and3; simp [bit, pow2, b2n]
        rw [this]; rfl
    exact hpop_eq ▸ h
  have hna_le_ac : na_k ≤ ac A w := by
    dsimp only [na_k]; rw [maxN_eq]; exact max_le hforcedA_le (by omega)
  have hac_le_ma : ac A w ≤ ma_k := by dsimp only [ma_k]; omega
  have hna_le_ma : na_k ≤ ma_k := hna_le_ac.trans hac_le_ma
  have hu_le_uh : (used c A w).card ≤ uh_k := by
    dsimp only [uh_k]; rw [minN_eq, minN_eq]
    have h7 : (used c A w).card ≤ 7 := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
    refine le_min h7 (le_min (by omega) ?_)
    have : 2 * (used c A w).card ≤ 11 - r_k + ma_k := by
      dsimp only [ma_k]; omega
    omega
  have huMin_le_uh : uMin_k ≤ uh_k := huMin_le.trans hu_le_uh
  have hpt_bound : pd M w + largeDegree L w ≤ pt_k := by
    dsimp only [pt_k, ma_k]
    have h1 : 2 * (pd M w + largeDegree L w) ≤ 11 + pd M w := by omega
    have h2 : pd M w ≤ cap_k := hpd_le_cap
    have h3 : r_k ≤ cap_k := by omega
    omega
  have hr_le_rCapU : p_k = 0 → rdeg M A w ≤ rCapU_k := fun hp0 => by
    dsimp only [rCapU_k]; rw [minN_eq, minN_eq]
    refine le_min hr_le6 (le_min ?_ ?_)
    · omega
    · have : 2 * rdeg M A w + 2 * uMin_k ≤ 11 + cap_k := by omega
      omega
  have hnw_le_nwHi : (nb E w ∩ Y).card ≤ nwHi_k := by
    dsimp only [nwHi_k]
    by_cases hp0 : p_k = 0
    · simp only [hp0, beq_self_eq_true, ↓reduceIte, minN_eq]
      have := hr_le_rCapU hp0; omega
    · simp only [beq_eq_false_iff_ne.mpr hp0, Bool.false_eq_true, ↓reduceIte]
      have := hr_eq_of_p (Nat.pos_of_ne_zero hp0); have := hnb_split; dsimp only [nw_k]; omega
  -- F4-triples on w: mt_k ≤ mtCap_k and mt_k ≤ 11 - rdeg w - uMin_k - td0W!
  have hmt_bounds : mt_k ≤ mtCap_k ∧ mt_k + td0W m1 m2 k.1 ≤ td M w := by
    have hmt_inj : ∀ T1 ∈ (Triples M).attach.filter (fun T => c T ∈ F4 ∧ w ∈ T.1),
        ∀ T2 ∈ (Triples M).attach.filter (fun T => c T ∈ F4 ∧ w ∈ T.1), c T1 = c T2 → T1 = T2 := fun T1 h1 T2 h2 hcol => by
      by_contra hne
      exact hc T1 T2 hne ⟨w, mem_inter.mpr ⟨(mem_filter.mp h1).2.2, (mem_filter.mp h2).2.2⟩⟩ hcol
    let C_mt := ((Triples M).attach.filter (fun T => c T ∈ F4 ∧ w ∈ T.1)).image c
    have hCmt_card : C_mt.card = mt_k := card_image_of_injOn hmt_inj
    have hCmt_sub_F4 : C_mt ⊆ F4 := fun col hc => by obtain ⟨T, hT, rfl⟩ := mem_image.mp hc; exact (mem_filter.mp hT).2.1
    have hCmt_disj_QFY : Disjoint C_mt (QFY.image Prod.snd) := disjoint_left.mpr fun col h1 h2 => by
      obtain ⟨T, hT, rfl⟩ := mem_image.mp h1
      obtain ⟨q, hq, hqc⟩ := mem_image.mp h2
      exact disjoint_left.mp ((hA.1 q (mem_filter.mp hq).1).2 T hqc.symm)
        (mem_filter.mp hT).2.2 (mem_filter.mp hq).2.2.1
    have hQFY_inj : ∀ q1 ∈ QFY, ∀ q2 ∈ QFY, q1.2 = q2.2 → q1 = q2 := fun q1 h1 q2 h2 hcol => by
      by_contra hne
      exact disjoint_left.mp ((hA.2 q1 (mem_filter.mp h1).1 q2 (mem_filter.mp h2).1 hne).2 hcol) (mem_filter.mp h1).2.2.1 (mem_filter.mp h2).2.2.1
    have hmt_cap : mt_k ≤ mtCap_k := by
      dsimp only [mtCap_k]
      by_cases hk0 : k.1 = 0
      · have hk0' : k = 0 := Fin.ext hk0; subst hk0'
        simp only [Fin.val_zero, beq_self_eq_true, ↓reduceIte]
        have his0_F4 : is 0 ∈ F4 := by rw [hF4_eq]; unfold a1a0_F4; rw [hp0_eq]; simp
        have hf0_F4 : f0 ∈ F4 := by rw [hF4_eq]; unfold a1a0_F4; exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, hf0x⟩)
        have hf0_ne_is0 : f0 ≠ is 0 := fun h => hf0x (by rw [h]; exact mem_union_right _ (mem_pc.mpr ⟨_, hAxw0, by simp, rfl⟩))
        have hsub2 : C_mt ∪ QFY.image Prod.snd ⊆ (F4.erase (is 0)).erase f0 := union_subset
          (fun col hc => by
            obtain ⟨T, hT, rfl⟩ := mem_image.mp hc
            refine mem_erase.mpr ⟨fun h0 => hf0w0 (h0 ▸ mem_union_left _ (mem_tc.mpr ⟨T, (mem_filter.mp hT).2.2, rfl⟩)),
              mem_erase.mpr ⟨fun his0 => disjoint_left.mp ((hA.1 _ hAxw0).2 T his0) (mem_filter.mp hT).2.2 (by dsimp only [w]; simp), (mem_filter.mp hT).2.1⟩⟩)
          (fun col hc => by
            obtain ⟨q, hq, rfl⟩ := mem_image.mp hc
            obtain ⟨hqA, hqF4, hwq, ⟨y, hy⟩⟩ := mem_filter.mp hq
            refine mem_erase.mpr ⟨fun h0 => hf0w0 (h0 ▸ mem_union_right _ (mem_pc.mpr ⟨q, hqA, hwq, rfl⟩)),
              mem_erase.mpr ⟨fun his0 => ?_, hqF4⟩⟩
            have hne_q : q ≠ (({x, ws 0} : B), is 0) := fun h => by
              have hf : q.1 = ({x, ws 0} : B) := congrArg Prod.fst h
              have hy1 : y ∈ ({x, ws 0} : B) := hf ▸ (mem_inter.mp hy).1
              rcases (show y = x ∨ y = ws 0 by simpa using hy1) with hyx | rfl
              · exact not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (hyx ▸ (hYeq ▸ (mem_inter.mp hy).2)))).1)
              · exact disjoint_left.mp hdisj_YW (mem_inter.mp hy).2 hwW
            exact disjoint_left.mp ((hA.2 q hqA _ hAxw0 hne_q).2 his0) (by dsimp only [w] at hwq; exact hwq) (by simp))
        have hc := card_le_card hsub2
        rw [card_union_of_disjoint hCmt_disj_QFY, hCmt_card, card_image_of_injOn hQFY_inj,
            card_erase_of_mem (mem_erase.mpr ⟨hf0_ne_is0, hf0_F4⟩), card_erase_of_mem his0_F4, hF4_c] at hc
        omega
      · rw [if_neg (by simp [hk0])]
        have hsub : C_mt ∪ QFY.image Prod.snd ⊆ F4 := union_subset hCmt_sub_F4 (fun col hc => by
          obtain ⟨q, hq, rfl⟩ := mem_image.mp hc; exact (mem_filter.mp hq).2.1)
        have hc := card_le_card hsub
        rw [card_union_of_disjoint hCmt_disj_QFY, hCmt_card, card_image_of_injOn hQFY_inj, hF4_c] at hc
        omega
    -- F4-triples on w are disjoint from B1, B2, T0 (whose colors are in U3)!
    have hmt_td : mt_k + td0W m1 m2 k.1 ≤ td M w := by
      let T0set : Finset (↑(Triples M)) :=
        (if ws k ∈ B1.1 then {B1} else ∅) ∪ (if ws k ∈ B2.1 then {B2} else ∅) ∪ (if 3 ≤ k.1 then {T0} else ∅)
      let Tmt := (Triples M).attach.filter (fun T => c T ∈ F4 ∧ w ∈ T.1)
      have hd : Disjoint Tmt T0set := disjoint_left.mpr fun T h1 h2 => by
        have hF : c T ∈ F4 := (mem_filter.mp h1).2.1
        have hU : c T ∈ U3 := by
          simp only [T0set, mem_union] at h2
          rcases h2 with (ha | hb) | hc'
          · split_ifs at ha with h
            · rw [mem_singleton.mp ha, hB1c, hU3_eq]; simp
            · exact absurd ha (notMem_empty _)
          · split_ifs at hb with h
            · rw [mem_singleton.mp hb, hB2c, hU3_eq]; simp
            · exact absurd hb (notMem_empty _)
          · split_ifs at hc' with h
            · rw [mem_singleton.mp hc', hT0c, hU3_eq]; simp
            · exact absurd hc' (notMem_empty _)
        exact disjoint_left.mp hdisj_FU hF hU
      have hsub : Tmt ∪ T0set ⊆ ti (M := M) w := union_subset
        (fun T hT => mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hT).2.2⟩)
        (fun T hT => by
          simp only [T0set, mem_union] at hT
          rcases hT with (ha | hb) | hc'
          · split_ifs at ha with h
            · rw [mem_singleton.mp ha]; exact mem_filter.mpr ⟨mem_attach _ _, h⟩
            · exact absurd ha (notMem_empty _)
          · split_ifs at hb with h
            · rw [mem_singleton.mp hb]; exact mem_filter.mpr ⟨mem_attach _ _, h⟩
            · exact absurd hb (notMem_empty _)
          · split_ifs at hc' with h
            · rw [mem_singleton.mp hc']; refine mem_filter.mpr ⟨mem_attach _ _, ?_⟩; dsimp only [w]; rw [hT0_eq]; fin_cases k <;> simp at h ⊢
            · exact absurd hc' (notMem_empty _))
      have hne12 : B1 ≠ B2 := fun h => his_inj.ne (by decide) (hB1c.symm.trans ((congrArg c h).trans hB2c))
      have hne10 : B1 ≠ T0 := fun h => his_inj.ne (by decide) (hB1c.symm.trans ((congrArg c h).trans hT0c))
      have hne20 : B2 ≠ T0 := fun h => his_inj.ne (by decide) (hB2c.symm.trans ((congrArg c h).trans hT0c))
      have hc0 := (card_le_card hsub).trans (ti_card (M := M) w).le
      rw [card_union_of_disjoint hd] at hc0
      have hT0c' : td0W m1 m2 k.1 = T0set.card := by
        dsimp only [T0set]
        have hd12 : Disjoint (if ws k ∈ B1.1 then ({B1} : Finset _) else ∅) (if ws k ∈ B2.1 then {B2} else ∅) := by split_ifs <;> simp [hne12]
        have hd10 : Disjoint (if ws k ∈ B1.1 then ({B1} : Finset _) else ∅) (if 3 ≤ k.1 then {T0} else ∅) := by split_ifs <;> simp [hne10]
        have hd20 : Disjoint (if ws k ∈ B2.1 then ({B2} : Finset _) else ∅) (if 3 ≤ k.1 then {T0} else ∅) := by split_ifs <;> simp [hne20]
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd10, hd20⟩), card_union_of_disjoint hd12]
        unfold td0W; rw [hm1_b k, hm2_b k]
        by_cases h1 : ws k ∈ B1.1 <;> by_cases h2 : ws k ∈ B2.1 <;> (rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by fin_cases k <;> simp) with rfl | rfl | rfl | rfl | rfl <;> simp [h1, h2, b2n] <;> omega)
      have hTmt_c : Tmt.card = mt_k := rfl
      omega
    exact ⟨hmt_cap, hmt_td⟩
  -- Wait: fix hmt_raw above for p_k > 0! Let's prove mt_k ≤ mt0_k and (p_k = 0 → ...) directly!
  have hmt_le_mt0 : mt_k ≤ mt0_k := by
    dsimp only [mt0_k]; rw [minN_eq]
    refine le_min hmt_bounds.1 ?_
    dsimp only [mtRaw_k]; omega
  -- Membership of uOpt in buildUs and o in buildEOpts!
  have hu_mem : uOpt ∈ buildUs k.1 csz3 (degW ew k.1) ba_k maxF4_k (buW m1 m2 k.1) (td0W m1 m2 k.1) (uYW m1 m2 k.1) cap_k p_k r_k := by
    unfold buildUs; dsimp only
    exact Ny2DecideSound.buildUs_go_mem hS (Ny2DecideSound.mem_sup3 hS hbu_lt hu_lt hsub_bu) hna_le_ma huMin_le_uh
      (fun hp0 => (by have := hnb_split; omega : degW ew k.1 ≤ rdeg M A w).trans (hr_le_rCapU hp0))
  obtain ⟨o, ho_eq, ho_p, ho_r, ho_nw, ho_ma, ho_ba, ho_us_eq, ho_mNa, ho_mPd, ho_mRu, ho_mF2, ho_mF3, ho_mF4, ho_xRy, ho_xPt, ho_xUh, ho_xMt, ho_uOr⟩ := Ny2DecideSound.packEOpt_spec hS hu_mem
  have ho_us : uOpt ∈ (EOpt.us o) := ho_us_eq ▸ hu_mem
  have ho_agg : (EOpt.minNa o) ≤ (UOpt.na uOpt) ∧ (EOpt.minPd o) ≤ (UOpt.pd uOpt) ∧ (EOpt.minRu o) ≤ (UOpt.ru uOpt) ∧ (EOpt.minF2 o) ≤ (UOpt.f2 uOpt) ∧ (EOpt.minF3 o) ≤ (UOpt.f3 uOpt) ∧ (EOpt.minF4 o) ≤ (UOpt.f4 uOpt) ∧
      (if Nat.ble 2 (pop3 (UOpt.u uOpt)) then (UOpt.nwHi uOpt) else 0) ≤ (EOpt.maxRy o) ∧ (UOpt.pt uOpt) ≤ (EOpt.maxPt o) ∧ (UOpt.uh uOpt) ≤ (EOpt.maxUh o) ∧ (UOpt.mt0 uOpt) ≤ (EOpt.maxMt o) ∧ sub3 (UOpt.u uOpt) (EOpt.uOr o) = true :=
    ⟨ho_mNa, ho_mPd, ho_mRu, ho_mF2, ho_mF3, ho_mF4, ho_xRy, ho_xPt, ho_xUh, ho_xMt, ho_uOr⟩
  have htry_mem : ∀ acc, o ∈ tryEOpt k.1 csz3 (degW ew k.1) ba_k maxF4_k (buW m1 m2 k.1) (td0W m1 m2 k.1) (uYW m1 m2 k.1) cap_k p_k r_k acc := by
    intro acc; unfold tryEOpt; dsimp only
    have hr_ge : degW ew k.1 ≤ r_k := by dsimp only [r_k]; split_ifs <;> omega
    have hnw_ok : r_k - degW ew k.1 + p_k + uYW m1 m2 k.1 ≤ 6 := by dsimp only [r_k]; split_ifs <;> omega
    have hcap_ok : r_k + ba_k + p_k ≤ cap_k := by dsimp only [r_k]; split_ifs <;> omega
    rw [show Nat.blt r_k (degW ew k.1) = false by rw [blt_eq_false]; omega]
    rw [if_neg (by decide)]
    rw [show (Nat.blt 6 (r_k - degW ew k.1 + p_k + uYW m1 m2 k.1) || Nat.blt cap_k (r_k + ba_k + p_k)) = false by
      simp only [Bool.or_eq_false_iff, blt_eq_false]; exact ⟨hnw_ok, hcap_ok⟩]
    rw [if_neg (by decide), ho_eq]; exact List.mem_cons_self
  have ho_mem : o ∈ buildEOpts k.1 csz3 (degW ew k.1) (buW m1 m2 k.1) (td0W m1 m2 k.1) (tdMinW m1 m2 csz3 k.1) (uYW m1 m2 k.1) := by
    unfold buildEOpts; dsimp only
    have htry_sub : ∀ (p' r' : Nat) (acc : List EOpt), o ∈ acc →
        o ∈ tryEOpt k.1 csz3 (degW ew k.1) ba_k maxF4_k (buW m1 m2 k.1) (td0W m1 m2 k.1) (uYW m1 m2 k.1) cap_k p' r' acc := by
      intro p' r' acc hmem; unfold tryEOpt; dsimp only
      split_ifs
      · exact hmem
      · exact hmem
      · cases packEOpt p' r' (r' - degW ew k.1) (cap_k - r') ba_k (buildUs k.1 csz3 (degW ew k.1) ba_k maxF4_k (buW m1 m2 k.1) (td0W m1 m2 k.1) (uYW m1 m2 k.1) cap_k p' r')
        · exact hmem
        · exact List.mem_cons_of_mem _ hmem
    have hgoP_mono : ∀ (n : Nat) (acc : List EOpt), o ∈ acc →
        o ∈ buildEOpts.goP k.1 csz3 (degW ew k.1) (buW m1 m2 k.1) (td0W m1 m2 k.1) (uYW m1 m2 k.1) ba_k maxF4_k cap_k n acc := by
      intro n; induction n with
      | zero =>
        intro acc hmem; unfold buildEOpts.goP; dsimp only; exact htry_sub _ _ _ hmem
      | succ m ih =>
        intro acc hmem; unfold buildEOpts.goP; dsimp only
        apply ih; split_ifs
        · exact htry_sub _ _ _ hmem
        · exact htry_sub _ _ _ (htry_sub _ _ _ hmem)
        · exact htry_sub _ _ _ hmem
    have hgoP_hit : ∀ (n : Nat) (acc : List EOpt), p_k ≤ n →
        o ∈ buildEOpts.goP k.1 csz3 (degW ew k.1) (buW m1 m2 k.1) (td0W m1 m2 k.1) (uYW m1 m2 k.1) ba_k maxF4_k cap_k n acc := by
      intro n; induction n with
      | zero =>
        intro acc hle
        have hp0 : p_k = 0 := by omega
        have hr0 : r_k = degW ew k.1 := by dsimp only [r_k]; rw [if_pos (beq_iff_eq.mpr hp0)]
        unfold buildEOpts.goP; dsimp only
        rw [show ((0 : Nat) == 0) = true from rfl, if_pos rfl]
        have h := htry_mem acc; rw [hp0, hr0] at h; exact h
      | succ m ih =>
        intro acc hle; unfold buildEOpts.goP; dsimp only
        by_cases hpeq : p_k = m + 1
        · apply hgoP_mono
          have hpos_p : 0 < p_k := by omega
          have hr56 : r_k = 5 ∨ r_k = 6 := by have := hr_ge5_of_p hpos_p; have := hr_eq_of_p hpos_p; omega
          have hm0 : ((m + 1) == 0) = false := beq_eq_false_iff_ne.mpr (Nat.succ_ne_zero m)
          rw [hm0, if_neg (by decide)]
          rcases hr56 with hr5 | hr6'
          · rw [if_pos (Nat.ble_eq.mpr (by omega))]
            have h := htry_mem (tryEOpt k.1 csz3 (degW ew k.1) ba_k maxF4_k (buW m1 m2 k.1) (td0W m1 m2 k.1) (uYW m1 m2 k.1) cap_k (m + 1) 6 acc)
            rw [hpeq, hr5] at h; exact h
          · split_ifs
            · exact htry_sub _ _ _ (by have h := htry_mem acc; rw [hpeq, hr6'] at h; exact h)
            · have h := htry_mem acc; rw [hpeq, hr6'] at h; exact h
        · exact ih _ (by omega)
    exact hgoP_hit _ [] hp_le_lim
  have ho_fields : (EOpt.p o) = p_k ∧ (EOpt.r o) = r_k ∧ (EOpt.nw o) = nw_k ∧ (EOpt.ma o) = ma_k ∧ (EOpt.ba o) = ba_k :=
    ⟨ho_p, ho_r, ho_nw, ho_ma, ho_ba⟩
  -- Swap color in adj bound for nv (o.p > 0 ∧ bit u 0 = false)!
  have hnv_bound : 0 < (EOpt.p o) → ∀ j : Fin 3, bit (UOpt.u uOpt) j.1 = false →
      (EOpt.nw o) + (if (EOpt.r o) == 5 then (EOpt.p o) else 0) ≤ (Y.filter fun y => is ⟨j.1 + 1, by omega⟩ ∈ used c A y).card := by
    intro hp_pos j hbj
    have hnot_w : is ⟨j.1 + 1, by omega⟩ ∉ used c A w := decide_eq_false_iff_not.mp (hu_bits j ▸ hbj)
    have hnb_sub : nb E w ∩ Y ⊆ Y.filter (fun y => is ⟨j.1 + 1, by omega⟩ ∈ used c A y) := fun y hy => by
      have he : ({w, y} : B) ∈ E := mem_nb.mp (mem_inter.mp hy).1
      have hin := (mem_union.mp (no_add hA hmin he ▸ mem_univ (is ⟨j.1 + 1, by omega⟩))).resolve_left hnot_w
      exact mem_filter.mpr ⟨(mem_inter.mp hy).2, hin⟩
    have hr_eq : (EOpt.r o) = rdeg M A w := ho_fields.2.1.trans (hr_eq_of_p (ho_fields.1 ▸ hp_pos))
    have hnw_eq : (EOpt.nw o) = (nb E w ∩ Y).card := by rw [ho_fields.2.2.1]; dsimp only [nw_k]; omega
    by_cases hr5 : (EOpt.r o) = 5
    · rw [hr5, beq_self_eq_true, if_pos rfl, hnw_eq, ho_fields.1]
      have hNY_sub : NY_F4 ⊆ Y.filter (fun y => is ⟨j.1 + 1, by omega⟩ ∈ used c A y) := fun y hy => by
        obtain ⟨hyY, q, hq, hyq⟩ := mem_filter.mp hy
        obtain ⟨hqA, hqF4, hwq, _⟩ := mem_filter.mp hq
        have hwy : y ≠ w := fun h => disjoint_left.mp hdisj_YW hyY (h ▸ hwW)
        have hqeq : q.1 = {y, w} := (eq_of_subset_of_card_le
          (insert_subset hyq (singleton_subset_iff.mpr hwq)) (by rw [card_pair hwy, pair2 (hA.1 q hqA).1])).symm
        -- Recolor p0 if q.2 = is 0, then swap ({x, y}, q.2) in and ({y, w}, q.2) out -> {w, y} ∈ remaining D -> no_add!
        have hcol_y : is ⟨j.1 + 1, by omega⟩ ∈ used c A y := by
          have haux : ∀ (B0 : Assign), Valid c B0 → (∀ F, Valid c F → phi M B0 ≤ phi M F) →
              rdeg M B0 x = 6 → rdeg M B0 w = 5 → ({x, y} : B) ∈ remaining M B0 →
              (({y, w} : B), q.2) ∈ B0 → q.2 ∉ used c B0 x → is ⟨j.1 + 1, by omega⟩ ∉ used c B0 w →
              is ⟨j.1 + 1, by omega⟩ ∈ used c B0 y := by
            intro B0 hB0 hBmin hrx' hrw' hxy' hq' hqx' hnw'
            obtain ⟨hD, hphi, _, _, _, _, hrest, _⟩ := swap_tie_of_rdeg6_5 hB0 hrx' hrw' hxy' hq' hqx'
            let D := insert (({x, y} : B), q.2) (B0.erase (({y, w} : B), q.2))
            have hwyD : ({w, y} : B) ∈ remaining M D := mem_sdiff.mpr ⟨by rw [Finset.pair_comm]; exact (hB0.1 _ hq').1, fun h => by
              obtain ⟨e, heD, heeq⟩ := mem_image.mp h
              rcases mem_insert.mp heD with rfl | he'
              · have hx_in : x ∈ ({w, y} : B) := heeq ▸ (by simp : x ∈ ({x, y} : B))
                rcases (show x = w ∨ x = y by simpa using hx_in) with rfl | rfl
                · exact hwx rfl
                · exact not_self_nb x (mem_nb.mpr (mem_sdiff.mp hxy').1)
              · obtain ⟨hne_e, heB0⟩ := mem_erase.mp he'
                have hsame : e.1 = ({y, w} : B) := heeq.trans (Finset.pair_comm w y)
                exact (hB0.2 e heB0 _ hq' hne_e).1 hsame⟩
            have hnwD : is ⟨j.1 + 1, by omega⟩ ∉ used c D w := fun h => by
              rcases mem_union.mp h with ht | hpc
              · exact hnw' (mem_union_left _ ht)
              · obtain ⟨e, heD, hwe, hec⟩ := mem_pc.mp hpc
                rcases mem_insert.mp heD with rfl | he'
                · rcases (show w = x ∨ w = y by simpa using hwe) with rfl | rfl
                  · exact hwx rfl
                  · exact hwy rfl
                · exact hnw' (mem_union_right _ (mem_pc.mpr ⟨e, (mem_erase.mp he').2, hwe, hec⟩))
            have hyD := (mem_union.mp (no_add hD (fun F hF => hphi.symm ▸ hBmin F hF) hwyD ▸ mem_univ (is ⟨j.1 + 1, by omega⟩))).resolve_left hnwD
            rcases mem_union.mp hyD with ht | hpc
            · exact mem_union_left _ ht
            · obtain ⟨e, heD, hye, hec⟩ := mem_pc.mp hpc
              rcases mem_insert.mp heD with rfl | he'
              · exact mem_union_right _ (mem_pc.mpr ⟨_, hq', by simp, hec⟩)
              · exact mem_union_right _ (mem_pc.mpr ⟨e, (mem_erase.mp he').2, hye, hec⟩)
          have hqA' : (({y, w} : B), q.2) ∈ A := (Prod.ext hqeq rfl : q = ({y, w}, q.2)) ▸ hqA
          have hqF4' : q.2 ∈ a1a0_F4 M c A x p0 := hF4_eq ▸ hqF4
          rcases mem_insert.mp hqF4' with hq_is0 | hqF0
          · have hq_is0' : q.2 = is 0 := hq_is0.trans (by rw [hp0_eq])
            obtain ⟨hD, hrem, hrdeg, hphi, hix, hused_eq'⟩ := recolor_preserve_phi hA hAxw0 hf0x hf0w0
            let A' := insert (({x, ws 0} : B), f0) (A.erase (({x, ws 0} : B), is 0))
            have hqne : (({y, w} : B), q.2) ≠ (({x, ws 0} : B), is 0) := fun h => by
              have h1 : ({y, w} : B) = {x, ws 0} := congrArg Prod.fst h
              have : y ∈ ({x, ws 0} : B) := by rw [← h1]; simp
              rcases (show y = x ∨ y = ws 0 by simpa using this) with rfl | rfl
              · exact not_self_nb y (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (hYeq ▸ hyY))).1)
              · exact disjoint_left.mp hdisj_YW hyY (by rw [hWeq]; simp)
            have hqA'' : (({y, w} : B), q.2) ∈ A' := mem_insert_of_mem (mem_erase.mpr ⟨hqne, hqA'⟩)
            have hnw' : is ⟨j.1 + 1, by omega⟩ ∉ used c A' w := fun h => by
              rcases mem_union.mp h with ht | hpc
              · exact hnot_w (mem_union_left _ ht)
              · obtain ⟨e, heA', hwe, hec⟩ := mem_pc.mp hpc
                rcases mem_insert.mp heA' with rfl | he'
                · have : is ⟨j.1 + 1, by omega⟩ = f0 := hec.symm
                  exact hf0x (this ▸ (by
                    have : is ⟨j.1 + 1, by omega⟩ ∈ ({is 0, is 1, is 2, is 3} : Finset I) := by fin_cases j <;> simp
                    have hux_sub : ({is 0, is 1, is 2, is 3} : Finset I) ⊆ used c A x := by
                      intro col hc; simp only [mem_insert, mem_singleton] at hc
                      rcases hc with rfl | rfl | rfl | rfl
                      · exact mem_union_right _ (mem_pc.mpr ⟨_, hAxw0, by simp, rfl⟩)
                      · exact mem_union_right _ (mem_pc.mpr ⟨_, hAxw1, by simp, rfl⟩)
                      · exact mem_union_right _ (mem_pc.mpr ⟨_, hAxw2, by simp, rfl⟩)
                      · exact mem_union_left _ (mem_tc.mpr ⟨T0, by rw [hT0_eq]; simp, hT0c⟩)
                    exact hux_sub this))
                · exact hnot_w (mem_union_right _ (mem_pc.mpr ⟨e, (mem_erase.mp he').2, hwe, hec⟩))
            have hres := haux A' hD (fun F hF => hphi.symm ▸ hmin F hF) (by rw [hrdeg x, hrx])
              (by rw [hrdeg w]; omega) (hrem.symm ▸ mem_nb.mp (hYeq ▸ hyY)) hqA'' (hq_is0' ▸ hix) hnw'
            have hy_not_xw0 : y ≠ x ∧ y ≠ ws 0 := ⟨fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (h ▸ (hYeq ▸ hyY)))).1),
              fun h => disjoint_left.mp hdisj_YW hyY (h ▸ (by rw [hWeq]; simp))⟩
            exact (hused_eq' y hy_not_xw0.1 hy_not_xw0.2) ▸ hres
          · exact haux A hA hmin hrx (by omega) (mem_nb.mp (hYeq ▸ hyY)) hqA' (mem_sdiff.mp hqF0).2 hnot_w
        exact mem_filter.mpr ⟨hyY, hcol_y⟩
      have hc := card_le_card (union_subset hnb_sub hNY_sub)
      rw [card_union_of_disjoint hnb_nNY, hNYF4_card] at hc; exact hc
    · rw [if_neg (by simp [hr5]), Nat.add_zero, hnw_eq]
      exact card_le_card hnb_sub
  refine ⟨o, uOpt, ho_mem, ho_us, ho_agg, ho_fields.1, ho_fields.2.1, ho_fields.2.2.1, ho_fields.2.2.2.1, ho_fields.2.2.2.2,
    rfl, ho_fields.2.1 ▸ hr_le_rdeg, fun hp => ho_fields.2.1.trans (hr_eq_of_p (ho_fields.1 ▸ hp)),
    by rw [ho_fields.2.1, ho_fields.2.2.2.1]; dsimp only [ma_k]; omega,
    hna_le_ac, ho_fields.2.2.2.1 ▸ hac_le_ma, huMin_le, hu_le_uh, hpt_bound, hnw_le_nwHi, hmt_le_mt0, ?_, ?_, hnv_bound,
    ⟨rfl, by rw [ho_fields.2.1, ho_fields.2.2.1, ho_fields.1],
     by rw [ho_fields.2.1, ho_fields.2.2.1],
     by rw [ho_fields.2.1, ho_fields.2.2.1],
     by rw [ho_fields.1],
     by rw [ho_fields.1]⟩⟩
  · intro hp0
    have hp0' : p_k = 0 := ho_fields.1 ▸ hp0
    have hr_eq : r_k = degW ew k.1 := by dsimp only [r_k]; rw [if_pos (beq_iff_eq.mpr hp0')]
    have hnw_le : rdeg M A w - degW ew k.1 ≤ nwHi_k := by omega
    show mt_k + ((rdeg M A w - degW ew k.1) - mtSlack_k) ≤ mt0_k
    dsimp only [mt0_k, mtSlack_k]; rw [if_pos (beq_iff_eq.mpr hp0'), minN_eq, minN_eq]
    have h1 := hmt_bounds.1
    have h2 : mt_k + (rdeg M A w - degW ew k.1) ≤ mtRaw_k := by
      have := hmt_bounds.2; dsimp only [mtRaw_k]; rw [hr_eq]; omega
    omega
  · intro ex0 ex1 hex0 hex1 fm fa na'
    have hfa_ac := hforced_ac ex0 ex1 hex0 hex1
    have hna'_le : na' ≤ ac A w := by
      dsimp only [na']; rw [maxN_eq, ho_fields.2.2.2.2, ho_fields.1]
      exact max_le hna_le_ac (by simpa [fm, fa] using hfa_ac)
    refine ⟨hna'_le, fun hp0 => ?_⟩
    have hp0' : p_k = 0 := ho_fields.1 ▸ hp0
    have hr_eq : r_k = degW ew k.1 := by dsimp only [r_k]; rw [if_pos (beq_iff_eq.mpr hp0')]
    have hnw_le : rdeg M A w - degW ew k.1 ≤ nwHi_k := by omega
    have h2u : 2 * uMin_k + rdeg M A w ≤ 11 + ac A w := by
      have hvb := QuadCore.vertexBudget hM w
      have := residual_split hA w; have := huMin_le; have := used_card hc hA w; omega
    have hfo_le_fa : forcedA_k ≤ fa := by
      have hd : ∀ (m : Fin 8) (a b c0 : Bool), (if c0 && bit m.1 2 then 1 else 0) ≤
          pop3 (and3 m.1 ((if a then 1 else 0) + (if b then 2 else 0) + (if c0 then 4 else 0))) := by decide
      have hm8 : miss_k < 8 := by
        dsimp only [miss_k]; unfold diff3
        have hb2 : ∀ x : Bool, b2n x < 2 := by intro x; cases x <;> decide
        have := hb2 (bit u_k 0 && !bit (buW m1 m2 k.1) 0)
        have := hb2 (bit u_k 1 && !bit (buW m1 m2 k.1) 1)
        have := hb2 (bit u_k 2 && !bit (buW m1 m2 k.1) 2); omega
      exact hd ⟨miss_k, hm8⟩ (ex0 == 0) (ex1 == 0) (csz3 == 1)
    dsimp only [na', uOpt, na_k]
    rw [ho_fields.2.2.2.2, ho_fields.2.1, ho_fields.1, hp0', minN_eq, maxN_eq, maxN_eq]
    have hnw_le' : rdeg M A w - degW ew k.1 ≤ nwHi_k := hnw_le
    dsimp only [na', uOpt] at hna'_le
    rw [ho_fields.2.2.2.2, ho_fields.1, hp0', maxN_eq] at hna'_le
    omega

set_option maxHeartbeats 4000000 in
private lemma ny2_F4_triples (hS : Ny2DecideSound) (hDp : DpNy2Ok) {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c)
    (hbal : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c')
    (hpos : ∀ i : I, 1 ≤ csz c i)
    {A : Assign} (hA : Valid c A)
    {x : V} (hrx : rdeg M A x = 6) (hacx : ac A x = 3) (htdx : td M x = 1)
    {p0 : Entry} (hp0A : p0 ∈ A) (hxp0 : x ∈ p0.1)
    {ws : Fin 5 → V} (hws_inj : Function.Injective ws)
    {is : Fin 4 → I} (his_inj : Function.Injective is)
    {f0 : I} (hf0x : f0 ∉ used c A x) (hf0w0 : f0 ∉ used c A (ws 0))
    (hp0_eq : p0 = ({x, ws 0}, is 0))
    {T0 : ↑(Triples M)} (hT0_eq : T0.1 = {x, ws 3, ws 4}) (hT0c : c T0 = is 3)
    {Y W : B} (hYeq : Y = nb (remaining M A) x) (hYcard : Y.card = 6)
    (hWeq : W = {ws 0, ws 1, ws 2, ws 3, ws 4}) (hdisj_YW : Disjoint Y W) (hxY : x ∉ Y) (hxW : x ∉ W)
    (hun_V : insert x Y ∪ W = univ)
    {F4 U3 : Finset I} (hF4_eq : F4 = a1a0_F4 M c A x p0) (hF4_c : F4.card = 4)
    (hU3_eq : U3 = {is 1, is 2, is 3}) (hdisj_FU : Disjoint F4 U3) (hFU_univ : F4 ∪ U3 = univ)
    (hF4_Y : ∀ y ∈ Y, F4 ⊆ used c A y)
    {csz3 : Nat} (hcsz3_eq : csz3 = min 2 (csz c (is 3)))
    {Y5_tc : B} (hY5tc_sub : Y5_tc ⊆ Y) (hY5tc_noF4 : ∀ y ∈ Y5_tc, ∀ T : ↑(Triples M), c T ∈ F4 → y ∉ T.1) :
    let R0S := (Triples M).attach.filter fun T => c T ∈ F4
    let P := ∑ k : Fin 5, (A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card
    let eAY := (A.filter fun q => q.2 ∈ F4 ∧ q.1 ⊆ Y).card
    let sumMt := ∑ k : Fin 5, ((Triples M).attach.filter fun T => c T ∈ F4 ∧ ws k ∈ T.1).card
    let ex0 := b2n (Nat.ble 2 (csz c (is 1)))
    let ex1 := b2n (Nat.ble 2 (csz c (is 2)))
    let c3Ex_act := csz c (is 3) - 1
    let Y5 := a1a0_Y5 M c A x p0
    let Yrem := Y \ Y5
    P + 2 * eAY ≤ 24 ∧
    4 ≤ R0S.card ∧
    R0S.card ≤ 4 * (csz3 + 1) ∧
    c3Ex_act ≤ 3 ∧
    R0S.card + 3 + ex0 + ex1 + c3Ex_act ≤ (Triples M).card ∧
    ∑ T ∈ R0S, (T.1 ∩ Y).card = 24 - P - 2 * eAY ∧
    3 * R0S.card ≤ (24 - P - 2 * eAY) + sumMt ∧
    (∀ Rmax, R0S.card ≤ Rmax → Rmax ≤ 12 →
      tblF4 (6 - Y5_tc.card) csz3 (24 - P - 2 * eAY) Rmax ≤ ∑ T ∈ R0S, (T.1 ∩ Y).card.choose 2) ∧
    (∀ y5TriCap Rmax, ∑ T ∈ R0S, (T.1 ∩ Y5).card ≤ y5TriCap → R0S.card ≤ Rmax →
      let y5Cap := if eAY == c2 Y5.card then minN Rmax y5TriCap else y5TriCap
      (24 - P - 2 * eAY) - y5Cap ≤ ∑ T ∈ R0S, (T.1 ∩ Yrem).card ∧
      (y5Cap < 24 - P - 2 * eAY → minC2Bal Rmax (24 - P - 2 * eAY - y5Cap) ≤ c2 (6 - Y5.card))) := by
  intro R0S P eAY sumMt ex0 ex1 c3Ex_act Y5 Yrem
  have hT0_only_x : ∀ T : ↑(Triples M), x ∈ T.1 → T = T0 := fun T hxT => by
    obtain ⟨Z, hZ⟩ := card_eq_one.mp ((ti_card (M := M) x).trans htdx)
    have h1 : T ∈ ti (M := M) x := mem_filter.mpr ⟨mem_attach _ _, hxT⟩
    have h2 : T0 ∈ ti (M := M) x := mem_filter.mpr ⟨mem_attach _ _, by rw [hT0_eq]; simp⟩
    rw [hZ, mem_singleton] at h1 h2; exact h1.trans h2.symm
  have hF4_no_x : ∀ T : ↑(Triples M), c T ∈ F4 → x ∉ T.1 := fun T hF hxT =>
    disjoint_left.mp hdisj_FU hF (by rw [hT0_only_x T hxT, hT0c, hU3_eq]; simp)
  have hcsz_F4_le : ∀ f ∈ F4, csz c f ≤ csz3 + 1 := fun f hf => by
    have h3_le11 : 3 * csz c f ≤ 11 := by
      let U := (cblk c f).biUnion fun T => T.1
      have hU_sub : U ⊆ univ.erase x := biUnion_subset.mpr fun T hT => fun v hv =>
        mem_erase.mpr ⟨fun hvx => hF4_no_x T ((mem_filter.mp hT).2.symm ▸ hf) (hvx ▸ hv), mem_univ v⟩
      have hU_c : 3 * (cblk c f).card ≤ U.card := by
        rw [card_biUnion]
        · exact le_trans (by rw [sum_const, smul_eq_mul, mul_comm]) (sum_le_sum fun T _ => (mem_filter.mp T.2).2)
        · intro T1 h1 T2 h2 h12
          exact disjoint_left.mpr fun v hv1 hv2 =>
            hc T1 T2 h12 ⟨v, mem_inter.mpr ⟨hv1, hv2⟩⟩ ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
      have hc11 : (univ.erase x).card = 11 := by rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]
      have := hU_c.trans ((card_le_card hU_sub).trans hc11.le); unfold csz; omega
    by_cases hc1 : csz c (is 3) = 1
    · have hcsz3_1 : csz3 = 1 := by omega
      have hfne : f ≠ is 3 := fun h => disjoint_left.mp hdisj_FU hf (by rw [h, hU3_eq]; simp)
      have hle2 := ny2_bal_csz_le2 hc hbal hfne hT0c hc1 (blk := {x})
        (fun T hT => disjoint_singleton_right.mpr (hF4_no_x T ((mem_filter.mp hT).2.symm ▸ hf)))
        (by rw [hT0_eq]; have : ({x, ws 3, ws 4} : B) \ {x} ⊆ {ws 3, ws 4} := fun v hv => by
              simp only [mem_sdiff, mem_insert, mem_singleton] at hv ⊢; tauto
            exact (card_le_card this).trans card_le_two)
      omega
    · have hpos3 : 1 ≤ csz c (is 3) := hpos (is 3); omega
  have hc3Ex_le3 : c3Ex_act ≤ 3 := by
    let U := (cblk c (is 3)).biUnion fun T => T.1
    have hU_c : 3 * (cblk c (is 3)).card ≤ U.card := by
      rw [card_biUnion]
      · exact le_trans (by rw [sum_const, smul_eq_mul, mul_comm]) (sum_le_sum fun T _ => (mem_filter.mp T.2).2)
      · intro T1 h1 T2 h2 h12
        exact disjoint_left.mpr fun v hv1 hv2 =>
          hc T1 T2 h12 ⟨v, mem_inter.mpr ⟨hv1, hv2⟩⟩ ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
    have h12 : U.card ≤ 12 := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
    dsimp only [c3Ex_act]; unfold csz at *; omega
  have hR0_card_sum : R0S.card = ∑ f ∈ F4, csz c f := by
    rw [card_eq_sum_ones, ← sum_fiberwise_of_maps_to (g := c) (t := F4) (fun T hT => (mem_filter.mp hT).2)]
    refine sum_congr rfl fun f hf => ?_
    rw [sum_const, smul_eq_mul, mul_one]; unfold csz cblk; congr 1; ext T
    simp only [mem_filter, mem_attach, true_and]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ hf, h⟩⟩
  have hR0_ge4 : 4 ≤ R0S.card := by
    rw [hR0_card_sum]
    have := sum_le_sum fun f (_ : f ∈ F4) => hpos f
    rw [sum_const, smul_eq_mul, hF4_c] at this; omega
  have hR0_le4mc : R0S.card ≤ 4 * (csz3 + 1) := by
    rw [hR0_card_sum]
    have := sum_le_sum hcsz_F4_le
    rw [sum_const, smul_eq_mul, hF4_c] at this; omega
  have hR0_mT : R0S.card + 3 + ex0 + ex1 + c3Ex_act ≤ (Triples M).card := by
    have hsum_all : ∑ i : I, csz c i = (Triples M).card := by
      have h1 := sum_fiberwise_of_maps_to (s := (Triples M).attach) (t := (univ : Finset I)) (g := c) (f := fun _ => 1) (fun _ _ => mem_univ _)
      simp only [sum_const, smul_eq_mul, mul_one, card_attach] at h1
      rw [← h1]; refine sum_congr rfl fun i _ => ?_
      unfold csz cblk; congr 1
    have hsplit : ∑ i : I, csz c i = (∑ i ∈ F4, csz c i) + ∑ i ∈ U3, csz c i := by
      rw [← sum_union hdisj_FU, hFU_univ]
    have hU3_sum : ∑ i ∈ U3, csz c i = csz c (is 1) + csz c (is 2) + csz c (is 3) := by
      rw [hU3_eq, sum_insert (by simp [his_inj.ne]), sum_pair (his_inj.ne (by decide))]; omega
    have h1 := hpos (is 1); have h2 := hpos (is 2); have h3 := hpos (is 3)
    have hex0_le : 1 + ex0 ≤ csz c (is 1) := by
      dsimp only [ex0]; by_cases h : 2 ≤ csz c (is 1)
      · rw [Nat.ble_eq.mpr h]; simp [b2n]; omega
      · rw [ble_eq_false.mpr (by omega)]; simp [b2n]; omega
    have hex1_le : 1 + ex1 ≤ csz c (is 2) := by
      dsimp only [ex1]; by_cases h : 2 ≤ csz c (is 2)
      · rw [Nat.ble_eq.mpr h]; simp [b2n]; omega
      · rw [ble_eq_false.mpr (by omega)]; simp [b2n]; omega
    omega
  have hcol_stats : ∀ f ∈ F4,
      let pf := ∑ k : Fin 5, (A.filter fun q => q.2 = f ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card
      let qf := (A.filter fun q => q.2 = f ∧ q.1 ⊆ Y).card
      let yT := ∑ T ∈ cblk c f, (T.1 ∩ Y).card
      pf + 2 * qf ≤ 6 ∧ yT = 6 - pf - 2 * qf ∧ yT ≤ 6 - Y5_tc.card ∧
      yT ≤ 4 * csz c f ∧ 3 * csz c f + (6 - yT) ≤ 11 ∧
      minC2Bal (csz c f) yT ≤ ∑ T ∈ cblk c f, (T.1 ∩ Y).card.choose 2 := fun f hf => by
    intro pf qf yT
    let Y_tc := Y.filter fun y => f ∈ tc c y
    let Y_pc := Y.filter fun y => f ∈ pc A y
    have hdisj_tp : Disjoint Y_tc Y_pc := disjoint_left.mpr fun y h1 h2 => by
      obtain ⟨T, hyT, hTc⟩ := mem_tc.mp (mem_filter.mp h1).2
      obtain ⟨q, hqA, hyq, hqc⟩ := mem_pc.mp (mem_filter.mp h2).2
      exact disjoint_left.mp ((hA.1 q hqA).2 T (hTc.trans hqc.symm)) hyT hyq
    have hun_tp : Y_tc ∪ Y_pc = Y := by
      ext y; simp only [Y_tc, Y_pc, mem_union, mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun hy => (mem_union.mp (hF4_Y y hy hf)).elim (fun ht => Or.inl ⟨hy, ht⟩) (fun hp => Or.inr ⟨hy, hp⟩)⟩
    have hyT_eq : yT = Y_tc.card := by
      have hbi : Y_tc = (cblk c f).biUnion fun T => T.1 ∩ Y := by
        ext y; simp only [Y_tc, mem_filter, mem_biUnion, mem_inter, mem_tc]
        exact ⟨fun ⟨hyY, T, hyT, hTc⟩ => ⟨T, mem_filter.mpr ⟨mem_attach _ _, hTc⟩, hyT, hyY⟩,
               fun ⟨T, hT, hyT, hyY⟩ => ⟨hyY, T, hyT, (mem_filter.mp hT).2⟩⟩
      rw [hbi, card_biUnion]
      intro T1 h1 T2 h2 h12
      exact disjoint_left.mpr fun y hy1 hy2 =>
        hc T1 T2 h12 ⟨y, mem_inter.mpr ⟨(mem_inter.mp hy1).1, (mem_inter.mp hy2).1⟩⟩
          ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
    have hYpc_eq : Y_pc.card = pf + 2 * qf := by
      let Q_WY := A.filter fun q => q.2 = f ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty
      let Q_YY := A.filter fun q => q.2 = f ∧ q.1 ⊆ Y
      have hQWY_card : Q_WY.card = pf := by
        have hpart : Q_WY = (univ : Finset (Fin 5)).biUnion (fun k => A.filter fun q => q.2 = f ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty) := by
          ext q; simp only [Q_WY, mem_filter, mem_biUnion, mem_univ, true_and]
          constructor
          · rintro ⟨hqA, hqf, ⟨w', hw'⟩, hYne⟩
            have hwW : w' ∈ W := (mem_inter.mp hw').2; rw [hWeq] at hwW
            have hk : ∃ k : Fin 5, ws k = w' := by
              simp only [mem_insert, mem_singleton] at hwW
              rcases hwW with rfl | rfl | rfl | rfl | rfl
              · exact ⟨0, rfl⟩
              · exact ⟨1, rfl⟩
              · exact ⟨2, rfl⟩
              · exact ⟨3, rfl⟩
              · exact ⟨4, rfl⟩
            obtain ⟨k, rfl⟩ := hk; exact ⟨k, hqA, hqf, (mem_inter.mp hw').1, hYne⟩
          · rintro ⟨k, hqA, hqf, hwk, hYne⟩
            exact ⟨hqA, hqf, ⟨ws k, mem_inter.mpr ⟨hwk, by rw [hWeq]; fin_cases k <;> simp⟩⟩, hYne⟩
        rw [hpart, card_biUnion]
        intro a _ b _ hab
        exact disjoint_left.mpr fun q ha hb => by
          obtain ⟨hqA, _, hwa, ⟨y, hy⟩⟩ := mem_filter.mp ha
          obtain ⟨_, _, hwb, _⟩ := mem_filter.mp hb
          have hsub : ({ws a, ws b, y} : B) ⊆ q.1 :=
            insert_subset hwa (insert_subset hwb (singleton_subset_iff.mpr (mem_inter.mp hy).1))
          have hya : y ≠ ws a := fun h => disjoint_left.mp hdisj_YW (mem_inter.mp hy).2 (h ▸ by rw [hWeq]; fin_cases a <;> simp)
          have hyb : y ≠ ws b := fun h => disjoint_left.mp hdisj_YW (mem_inter.mp hy).2 (h ▸ by rw [hWeq]; fin_cases b <;> simp)
          have h3 : ({ws a, ws b, y} : B).card = 3 := by
            rw [card_insert_of_notMem (by simp [hws_inj.ne hab, hya.symm]), card_pair hyb.symm]
          have := (card_le_card hsub).trans (pair2 (hA.1 q hqA).1).le; omega
      have hdisj_Q : Disjoint Q_WY Q_YY := disjoint_left.mpr fun q h1 h2 => by
        obtain ⟨_, _, ⟨w', hw'⟩, _⟩ := mem_filter.mp h1
        exact disjoint_left.mp hdisj_YW ((mem_filter.mp h2).2.2 (mem_inter.mp hw').1) (mem_inter.mp hw').2
      have hbi : Y_pc = (Q_WY ∪ Q_YY).biUnion fun q => q.1 ∩ Y := by
        ext y; simp only [Y_pc, mem_filter, mem_biUnion, mem_union, mem_inter, mem_pc]
        constructor
        · rintro ⟨hyY, q, hqA, hyq, hqf⟩
          obtain ⟨z, _, hqeq⟩ := ends (pair2 (hA.1 q hqA).1) hyq
          have hzx : z ≠ x := fun h => by
            subst h; exact (mem_sdiff.mp (mem_nb.mp (hYeq ▸ hyY))).2 (mem_image.mpr ⟨q, hqA, by rw [hqeq, Finset.pair_comm]⟩)
          rcases mem_union.mp (hun_V ▸ mem_univ z) with hzxy | hzW
          · exact ⟨q, Or.inr (mem_filter.mpr ⟨hqA, hqf, by rw [hqeq]; exact insert_subset hyY (singleton_subset_iff.mpr ((mem_insert.mp hzxy).resolve_left hzx))⟩), hyq, hyY⟩
          · exact ⟨q, Or.inl (mem_filter.mpr ⟨hqA, hqf, ⟨z, mem_inter.mpr ⟨by rw [hqeq]; simp, hzW⟩⟩, ⟨y, mem_inter.mpr ⟨hyq, hyY⟩⟩⟩), hyq, hyY⟩
        · rintro ⟨q, h1 | h2, hyq, hyY⟩
          · exact ⟨hyY, q, (mem_filter.mp h1).1, hyq, (mem_filter.mp h1).2.1⟩
          · exact ⟨hyY, q, (mem_filter.mp h2).1, hyq, (mem_filter.mp h2).2.1⟩
      rw [hbi, card_biUnion]
      · rw [sum_union hdisj_Q]
        have h1 : ∑ q ∈ Q_WY, (q.1 ∩ Y).card = Q_WY.card := by
          have : ∀ q ∈ Q_WY, (q.1 ∩ Y).card = 1 := fun q hq => by
            obtain ⟨hqA, _, ⟨w', hw'⟩, ⟨y, hy⟩⟩ := mem_filter.mp hq
            have hwy : y ≠ w' := fun h => disjoint_left.mp hdisj_YW (mem_inter.mp hy).2 (h ▸ (mem_inter.mp hw').2)
            have hqeq : q.1 = {y, w'} := (eq_of_subset_of_card_le
              (insert_subset (mem_inter.mp hy).1 (singleton_subset_iff.mpr (mem_inter.mp hw').1)) (by rw [card_pair hwy, pair2 (hA.1 q hqA).1])).symm
            have heq : q.1 ∩ Y = {y} := by
              ext v; simp only [hqeq, mem_inter, mem_insert, mem_singleton]
              exact ⟨fun ⟨h, hvY⟩ => h.resolve_right (fun hvw => disjoint_left.mp hdisj_YW hvY (hvw ▸ (mem_inter.mp hw').2)), fun h => ⟨Or.inl h, h ▸ (mem_inter.mp hy).2⟩⟩
            rw [heq, card_singleton]
          rw [sum_congr rfl this, sum_const, smul_eq_mul, mul_one]
        have h2 : ∑ q ∈ Q_YY, (q.1 ∩ Y).card = 2 * Q_YY.card := by
          have : ∀ q ∈ Q_YY, (q.1 ∩ Y).card = 2 := fun q hq => by
            rw [inter_eq_left.mpr (mem_filter.mp hq).2.2, pair2 (hA.1 q (mem_filter.mp hq).1).1]
          rw [sum_congr rfl this, sum_const, smul_eq_mul]; omega
        rw [h1, h2, hQWY_card]
      · intro q1 h1 q2 h2 h12
        have h1A : q1 ∈ A := (mem_union.mp h1).elim (fun h => (mem_filter.mp h).1) (fun h => (mem_filter.mp h).1)
        have h2A : q2 ∈ A := (mem_union.mp h2).elim (fun h => (mem_filter.mp h).1) (fun h => (mem_filter.mp h).1)
        have h1c : q1.2 = f := (mem_union.mp h1).elim (fun h => (mem_filter.mp h).2.1) (fun h => (mem_filter.mp h).2.1)
        have h2c : q2.2 = f := (mem_union.mp h2).elim (fun h => (mem_filter.mp h).2.1) (fun h => (mem_filter.mp h).2.1)
        exact disjoint_left.mpr fun y hy1 hy2 =>
          disjoint_left.mp ((hA.2 q1 h1A q2 h2A h12).2 (h1c.trans h2c.symm)) (mem_inter.mp hy1).1 (mem_inter.mp hy2).1
    have hsplit_Y : Y_tc.card + Y_pc.card = 6 := by rw [← card_union_of_disjoint hdisj_tp, hun_tp, hYcard]
    have hYtc_sub_comp : Y_tc ⊆ Y \ Y5_tc := fun y hy => by
      obtain ⟨hyY, htc⟩ := mem_filter.mp hy; obtain ⟨T, hyT, hTc⟩ := mem_tc.mp htc
      exact mem_sdiff.mpr ⟨hyY, fun h5 => hY5tc_noF4 y h5 T (hTc.symm ▸ hf) hyT⟩
    have hyT_le_yHi : yT ≤ 6 - Y5_tc.card := by
      rw [hyT_eq]; have h1 := card_le_card hYtc_sub_comp; have h2 := card_sdiff_add_card_eq_card hY5tc_sub; omega
    have hyT_le_4k : yT ≤ 4 * csz c f := by
      dsimp only [yT]; unfold csz
      have hle4 : ∀ T ∈ cblk c f, (T.1 ∩ Y).card ≤ 4 := fun T _ =>
        (card_le_card inter_subset_left).trans (QuadFrame.maxSize hL T.1 (QuadCore.subset hM (mem_filter.mp T.2).1))
      exact (sum_le_sum hle4).trans (by rw [sum_const, smul_eq_mul]; omega)
    have h3k_le11 : 3 * csz c f + (6 - yT) ≤ 11 := by
      let U := (cblk c f).biUnion fun T => T.1
      have hU_c : 3 * (cblk c f).card ≤ U.card := by
        rw [card_biUnion]
        · exact le_trans (by rw [sum_const, smul_eq_mul, mul_comm]) (sum_le_sum fun T _ => (mem_filter.mp T.2).2)
        · intro T1 h1 T2 h2 h12
          exact disjoint_left.mpr fun v hv1 hv2 =>
            hc T1 T2 h12 ⟨v, mem_inter.mpr ⟨hv1, hv2⟩⟩ ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
      have hdisj_U : Disjoint U (insert x Y_pc) := disjoint_left.mpr fun v hv1 hv2 => by
        obtain ⟨T, hT, hvT⟩ := mem_biUnion.mp hv1
        rcases mem_insert.mp hv2 with rfl | hvpc
        · exact hF4_no_x T ((mem_filter.mp hT).2.symm ▸ hf) hvT
        · exact disjoint_left.mp hdisj_tp (mem_filter.mpr ⟨(mem_filter.mp hvpc).1, mem_tc.mpr ⟨T, hvT, (mem_filter.mp hT).2⟩⟩) hvpc
      have h12 : U.card + (insert x Y_pc).card ≤ 12 := by
        rw [← card_union_of_disjoint hdisj_U]
        exact (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
      have hYpc : Y_pc.card = 6 - Y_tc.card := by omega
      rw [card_insert_of_notMem (fun h => hxY (mem_filter.mp h).1), hYpc] at h12; unfold csz; rw [hyT_eq]; omega
    exact ⟨by omega, by omega, hyT_le_yHi, hyT_le_4k, h3k_le11, ny2_minC2Bal_le_sum (cblk c f) (fun T => (T.1 ∩ Y).card)⟩
  have hP_sum : P = ∑ f ∈ F4, ∑ k : Fin 5, (A.filter fun q => q.2 = f ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card := by
    dsimp only [P]; rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [card_eq_sum_ones, ← sum_fiberwise_of_maps_to (g := Prod.snd) (t := F4) (fun q hq => (mem_filter.mp hq).2.1)]
    refine sum_congr rfl fun f hf => ?_
    rw [sum_const, smul_eq_mul, mul_one]; congr 1; ext q
    simp only [mem_filter]; exact ⟨fun ⟨⟨h1, _, h3, h4⟩, h2⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2 ▸ hf, h3, h4⟩, h2⟩⟩
  have heAY_sum : eAY = ∑ f ∈ F4, (A.filter fun q => q.2 = f ∧ q.1 ⊆ Y).card := by
    dsimp only [eAY]
    rw [card_eq_sum_ones, ← sum_fiberwise_of_maps_to (g := Prod.snd) (t := F4) (fun q hq => (mem_filter.mp hq).2.1)]
    refine sum_congr rfl fun f hf => ?_
    rw [sum_const, smul_eq_mul, mul_one]; congr 1; ext q
    simp only [mem_filter]; exact ⟨fun ⟨⟨h1, _, h3⟩, h2⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2 ▸ hf, h3⟩, h2⟩⟩
  have hR0_sum_Y : ∑ T ∈ R0S, (T.1 ∩ Y).card = ∑ f ∈ F4, ∑ T ∈ cblk c f, (T.1 ∩ Y).card := by
    rw [← sum_fiberwise_of_maps_to (g := c) (t := F4) (fun T hT => (mem_filter.mp hT).2)]
    refine sum_congr rfl fun f hf => sum_congr (by ext T; simp only [R0S, cblk, mem_filter, mem_attach, true_and]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ hf, h⟩⟩) (fun _ _ => rfl)
  have hR0_sum_c2 : ∑ T ∈ R0S, (T.1 ∩ Y).card.choose 2 = ∑ f ∈ F4, ∑ T ∈ cblk c f, (T.1 ∩ Y).card.choose 2 := by
    rw [← sum_fiberwise_of_maps_to (g := c) (t := F4) (fun T hT => (mem_filter.mp hT).2)]
    refine sum_congr rfl fun f hf => sum_congr (by ext T; simp only [R0S, cblk, mem_filter, mem_attach, true_and]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ hf, h⟩⟩) (fun _ _ => rfl)
  have hP2e_le24 : P + 2 * eAY ≤ 24 ∧ ∑ T ∈ R0S, (T.1 ∩ Y).card = 24 - P - 2 * eAY := by
    have hsum1 : P + 2 * eAY + ∑ T ∈ R0S, (T.1 ∩ Y).card = 24 := by
      rw [hP_sum, heAY_sum, hR0_sum_Y, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      trans ∑ _f ∈ F4, 6
      · exact sum_congr rfl fun f hf => by have hs1 := (hcol_stats f hf).1; have hs2 := (hcol_stats f hf).2.1; omega
      · rw [sum_const, smul_eq_mul, hF4_c]
    omega
  have h3R0 : 3 * R0S.card ≤ (24 - P - 2 * eAY) + sumMt := by
    have hmt_eq : sumMt = ∑ T ∈ R0S, (T.1 ∩ W).card := by
      have h1 : ∀ k : Fin 5, ((Triples M).attach.filter fun T => c T ∈ F4 ∧ ws k ∈ T.1).card =
          ∑ T ∈ R0S, if ws k ∈ T.1 then 1 else 0 := fun k => by
        rw [card_eq_sum_ones, sum_filter, sum_filter]
        refine sum_congr rfl fun T _ => ?_; by_cases hF : c T ∈ F4 <;> by_cases hw : ws k ∈ T.1 <;> simp [hF, hw]
      dsimp only [sumMt]; rw [sum_congr rfl (fun k _ => h1 k), sum_comm]
      refine sum_congr rfl fun T _ => ?_
      have heq : T.1 ∩ W = W.filter (fun v => v ∈ T.1) := by ext v; simp [and_comm]
      rw [heq, ny2_filter_W hws_inj hWeq]; simp only [Fin.sum_univ_five]
    rw [hmt_eq, ← hP2e_le24.2, ← sum_add_distrib]
    have hT3 : ∀ T ∈ R0S, 3 ≤ (T.1 ∩ Y).card + (T.1 ∩ W).card := fun T hT => by
      have hsub : T.1 ⊆ (T.1 ∩ Y) ∪ (T.1 ∩ W) := fun v hv => by
        rcases mem_union.mp (hun_V ▸ mem_univ v) with hxy | hvW
        · exact mem_union_left _ (mem_inter.mpr ⟨hv, (mem_insert.mp hxy).resolve_left (fun h => hF4_no_x T (mem_filter.mp hT).2 (h ▸ hv))⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨hv, hvW⟩)
      exact ((mem_filter.mp T.2).2).trans ((card_le_card hsub).trans (card_union_le _ _))
    exact le_trans (by rw [sum_const, smul_eq_mul, mul_comm]) (sum_le_sum hT3)
  have htbl_le : ∀ Rmax, R0S.card ≤ Rmax → Rmax ≤ 12 →
      tblF4 (6 - Y5_tc.card) csz3 (24 - P - 2 * eAY) Rmax ≤ ∑ T ∈ R0S, (T.1 ∩ Y).card.choose 2 := by
    intro Rmax hRmax hR12
    obtain ⟨a0, s1, ha0, rfl, hs1⟩ := card_eq_succ.mp hF4_c
    obtain ⟨a1, s2, ha1, rfl, hs2⟩ := card_eq_succ.mp hs1
    obtain ⟨a2, s3, ha2, rfl, hs3⟩ := card_eq_succ.mp hs2
    obtain ⟨a3, rfl⟩ := card_eq_one.mp hs3
    have ha0_m : a0 ∈ ({a0, a1, a2, a3} : Finset I) := by simp
    have ha1_m : a1 ∈ ({a0, a1, a2, a3} : Finset I) := by simp
    have ha2_m : a2 ∈ ({a0, a1, a2, a3} : Finset I) := by simp
    have ha3_m : a3 ∈ ({a0, a1, a2, a3} : Finset I) := by simp
    have s0 := hcol_stats a0 ha0_m; have s1' := hcol_stats a1 ha1_m
    have s2' := hcol_stats a2 ha2_m; have s3' := hcol_stats a3 ha3_m
    have hcsz3_rng : 1 ≤ csz3 ∧ csz3 ≤ 2 := by have := hpos (is 3); omega
    have hdp := Ny2DecideSound.dpF4_sum4 hS hDp (yHi := 6 - Y5_tc.card) (csz3 := csz3) (by omega) hcsz3_rng
      (y0 := ∑ T ∈ cblk c a0, (T.1 ∩ Y).card) (y1 := ∑ T ∈ cblk c a1, (T.1 ∩ Y).card)
      (y2 := ∑ T ∈ cblk c a2, (T.1 ∩ Y).card) (y3 := ∑ T ∈ cblk c a3, (T.1 ∩ Y).card)
      (k0 := csz c a0) (k1 := csz c a1) (k2 := csz c a2) (k3 := csz c a3)
      s0.2.2.1 s1'.2.2.1 s2'.2.2.1 s3'.2.2.1
      ⟨hpos a0, hcsz_F4_le a0 ha0_m⟩ ⟨hpos a1, hcsz_F4_le a1 ha1_m⟩
      ⟨hpos a2, hcsz_F4_le a2 ha2_m⟩ ⟨hpos a3, hcsz_F4_le a3 ha3_m⟩
      s0.2.2.2.2.1 s0.2.2.2.1 s1'.2.2.2.2.1 s1'.2.2.2.1
      s2'.2.2.2.2.1 s2'.2.2.2.1 s3'.2.2.2.2.1 s3'.2.2.2.1
    have hsy_eq : (∑ T ∈ cblk c a0, (T.1 ∩ Y).card) + (∑ T ∈ cblk c a1, (T.1 ∩ Y).card) +
        (∑ T ∈ cblk c a2, (T.1 ∩ Y).card) + (∑ T ∈ cblk c a3, (T.1 ∩ Y).card) = 24 - P - 2 * eAY := by
      rw [← hP2e_le24.2, hR0_sum_Y, sum_insert ha0, sum_insert ha1, sum_insert ha2, sum_singleton]; omega
    have hsk_eq : csz c a0 + csz c a1 + csz c a2 + csz c a3 = R0S.card := by
      rw [hR0_card_sum, sum_insert ha0, sum_insert ha1, sum_insert ha2, sum_singleton]; omega
    have hsum_c2_eq : ∑ T ∈ R0S, (T.1 ∩ Y).card.choose 2 =
        (∑ T ∈ cblk c a0, (T.1 ∩ Y).card.choose 2) + (∑ T ∈ cblk c a1, (T.1 ∩ Y).card.choose 2) +
        (∑ T ∈ cblk c a2, (T.1 ∩ Y).card.choose 2) + (∑ T ∈ cblk c a3, (T.1 ∩ Y).card.choose 2) := by
      rw [hR0_sum_c2, sum_insert ha0, sum_insert ha1, sum_insert ha2, sum_singleton]; omega
    have htbl := Ny2DecideSound.tblF4_le_dp hS hDp (yHi := 6 - Y5_tc.card) (totY := 24 - P - 2 * eAY) (Nat.sub_le 6 _) hcsz3_rng ((Nat.sub_le _ _).trans (Nat.sub_le 24 _)) hR12 hRmax
    rw [← hsy_eq, ← hsk_eq] at htbl
    have hle := htbl.trans hdp; rw [hsy_eq] at hle; rw [hsum_c2_eq]
    have c0 := s0.2.2.2.2.2; have c1 := s1'.2.2.2.2.2; have c2' := s2'.2.2.2.2.2; have c3' := s3'.2.2.2.2.2; omega
  have hy5Cap_bound : ∀ y5TriCap Rmax, ∑ T ∈ R0S, (T.1 ∩ Y5).card ≤ y5TriCap → R0S.card ≤ Rmax →
      let y5Cap := if eAY == c2 Y5.card then minN Rmax y5TriCap else y5TriCap
      (24 - P - 2 * eAY) - y5Cap ≤ ∑ T ∈ R0S, (T.1 ∩ Yrem).card ∧
      (y5Cap < 24 - P - 2 * eAY → minC2Bal Rmax (24 - P - 2 * eAY - y5Cap) ≤ c2 (6 - Y5.card)) := by
    intro y5TriCap Rmax hcap hRmax y5Cap
    have hY5_sub : Y5 ⊆ Y := by rw [hYeq]; exact filter_subset _ _
    have hYrem_c : Yrem.card = 6 - Y5.card := by have := card_sdiff_add_card_eq_card hY5_sub; rw [hYcard] at this; dsimp only [Yrem]; omega
    have hsum_y5_le : ∑ T ∈ R0S, (T.1 ∩ Y5).card ≤ y5Cap := by
      dsimp only [y5Cap]
      by_cases heq : eAY = c2 Y5.card
      · rw [if_pos (beq_iff_eq.mpr heq), minN_eq]
        refine le_min ?_ hcap
        let AY_F4 := A.filter fun q => q.2 ∈ F4 ∧ q.1 ⊆ Y
        have hAY_sub_Y5 : ∀ q ∈ AY_F4, q.1 ⊆ Y5 := fun q hq y hyq => by
          obtain ⟨hqA, hqF4, hqY⟩ := mem_filter.mp hq
          exact mem_filter.mpr ⟨hYeq ▸ hqY hyq, q, mem_filter.mpr ⟨hqA, hF4_eq ▸ hqF4, hYeq ▸ hqY⟩, hyq⟩
        have hPA_eq : AY_F4.image Prod.fst = Y5.powersetCard 2 := by
          have hsub : AY_F4.image Prod.fst ⊆ Y5.powersetCard 2 := fun e he => by
            obtain ⟨q, hq, rfl⟩ := mem_image.mp he
            exact mem_powersetCard.mpr ⟨hAY_sub_Y5 q hq, pair2 (hA.1 q (mem_filter.mp hq).1).1⟩
          have hcard : (AY_F4.image Prod.fst).card = (Y5.powersetCard 2).card := by
            rw [card_image_of_injOn (fun q1 h1 q2 h2 h => by by_contra hne; exact (hA.2 q1 (mem_filter.mp h1).1 q2 (mem_filter.mp h2).1 hne).1 h),
                card_powersetCard, ← ny2_c2_eq_choose]; exact heq
          exact eq_of_subset_of_card_le hsub hcard.ge
        have hle1 : ∀ T ∈ R0S, (T.1 ∩ Y5).card ≤ 1 := fun T _ => by
          by_contra hgt
          obtain ⟨y1, hy1, y2, hy2, h12⟩ := one_lt_card.mp (by omega : 1 < (T.1 ∩ Y5).card)
          have hpair : ({y1, y2} : B) ∈ Y5.powersetCard 2 :=
            mem_powersetCard.mpr ⟨insert_subset (mem_inter.mp hy1).2 (singleton_subset_iff.mpr (mem_inter.mp hy2).2), card_pair h12⟩
          rw [← hPA_eq] at hpair; obtain ⟨q, hq, hqeq⟩ := mem_image.mp hpair
          exact E19H4Absorb7Pd9.lin_disj_pair_triple hL hM h12 (mem_inter.mp hy1).1 (mem_inter.mp hy2).1 (hqeq ▸ (hA.1 q (mem_filter.mp hq).1).1)
        exact (sum_le_sum hle1).trans (by rw [sum_const, smul_eq_mul, mul_one]; exact hRmax)
      · rw [if_neg (by simp [heq])]; exact hcap
    have hsum_rem : (24 - P - 2 * eAY) - y5Cap ≤ ∑ T ∈ R0S, (T.1 ∩ Yrem).card := by
      have h1 : ∀ T ∈ R0S, (T.1 ∩ Y).card = (T.1 ∩ Y5).card + (T.1 ∩ Yrem).card := fun T _ => by
        have hun : (T.1 ∩ Y5) ∪ (T.1 ∩ Yrem) = T.1 ∩ Y := by
          ext y; simp only [Yrem, mem_union, mem_inter, mem_sdiff]
          exact ⟨fun h => h.elim (fun ⟨a, b⟩ => ⟨a, hY5_sub b⟩) (fun ⟨a, b, _⟩ => ⟨a, b⟩),
                 fun ⟨a, b⟩ => by by_cases h5 : y ∈ Y5; exact Or.inl ⟨a, h5⟩; exact Or.inr ⟨a, b, h5⟩⟩
        have hd : Disjoint (T.1 ∩ Y5) (T.1 ∩ Yrem) :=
          disjoint_left.mpr fun y h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
        rw [← card_union_of_disjoint hd, hun]
      have hs := sum_congr rfl h1; rw [sum_add_distrib, hP2e_le24.2] at hs; omega
    refine ⟨hsum_rem, fun _ => ?_⟩
    have hrem_mass : ∑ T ∈ R0S, (T.1 ∩ Yrem).card.choose 2 ≤ c2 (6 - Y5.card) := by
      have hlinM : Linear M := fun a ha b hb hab => QuadFrame.linear hL a (QuadCore.subset hM ha) b (QuadCore.subset hM hb) hab
      have h1 := sum_choose_two_inter_le hlinM Yrem; rw [hYrem_c, ← ny2_c2_eq_choose] at h1
      have h2 : ∑ T ∈ R0S, (T.1 ∩ Yrem).card.choose 2 ≤ ∑ b ∈ M, (b ∩ Yrem).card.choose 2 := by
        have hsub : R0S.image Subtype.val ⊆ M := fun b hb => by obtain ⟨T, _, rfl⟩ := mem_image.mp hb; exact (mem_filter.mp T.2).1
        rw [← sum_image (f := fun b => (b ∩ Yrem).card.choose 2) (fun T1 _ T2 _ h => Subtype.ext h)]; exact sum_le_sum_of_subset hsub
      exact h2.trans h1
    have hanti_k : ∀ k1 k2 s : Nat, 1 ≤ k1 → k1 ≤ k2 → minC2Bal k2 s ≤ minC2Bal k1 s := by
      intro k1 k2 s hk1 h12
      let q1 := s / k1; let r1 := s % k1
      let f : Fin k2 → Nat := fun i => if i.1 < k1 then (if i.1 < r1 then q1 + 1 else q1) else 0
      have hcard_lt : ∀ m ≤ k2, ((univ : Finset (Fin k2)).filter (fun i => i.1 < m)).card = m := fun m hm => by
        have : (univ : Finset (Fin k2)).filter (fun i => i.1 < m) = (Finset.range m).attach.image (fun x => ⟨x.1, by have := mem_range.mp x.2; omega⟩) := by
          ext ⟨v, hv⟩; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.mk.injEq]
          exact ⟨fun h => ⟨⟨v, mem_range.mpr h⟩, rfl⟩, fun ⟨⟨u, hu⟩, heq⟩ => heq ▸ mem_range.mp hu⟩
        rw [this, card_image_of_injOn (fun a _ b _ h => Subtype.ext (congrArg Fin.val h)), card_attach, card_range]
      have hr1_le : r1 ≤ k1 := (Nat.mod_lt _ (by omega)).le
      have h1 : (univ : Finset (Fin k2)).filter (fun i => i.1 < k1) =
          ((univ : Finset (Fin k2)).filter (fun i => i.1 < r1)) ∪
          ((univ : Finset (Fin k2)).filter (fun i => r1 ≤ i.1 ∧ i.1 < k1)) := by
        ext i; simp only [mem_filter, mem_union, mem_univ, true_and]; omega
      have hd : Disjoint ((univ : Finset (Fin k2)).filter (fun i => i.1 < r1))
          ((univ : Finset (Fin k2)).filter (fun i => r1 ≤ i.1 ∧ i.1 < k1)) :=
        disjoint_left.mpr fun i ha hb => by have := (mem_filter.mp ha).2; have := (mem_filter.mp hb).2; omega
      have hcB : ((univ : Finset (Fin k2)).filter (fun i => r1 ≤ i.1 ∧ i.1 < k1)).card = k1 - r1 := by
        have := card_union_of_disjoint hd; rw [← h1, hcard_lt k1 h12, hcard_lt r1 (hr1_le.trans h12)] at this; omega
      have hsum_f : ∑ i : Fin k2, f i = s := by
        have hz : ∑ i : Fin k2, f i = ∑ i ∈ (univ : Finset (Fin k2)).filter (fun i => i.1 < k1), (if i.1 < r1 then q1 + 1 else q1) := by
          rw [sum_filter]
        rw [hz, h1, sum_union hd, sum_congr rfl (fun i hi => if_pos (mem_filter.mp hi).2),
            sum_congr rfl (fun i hi => if_neg (by have := (mem_filter.mp hi).2; omega)),
            sum_const, sum_const, smul_eq_mul, smul_eq_mul, hcard_lt r1 (hr1_le.trans h12), hcB]
        have hdiv := Nat.div_add_mod s k1
        have : r1 * (q1 + 1) + (k1 - r1) * q1 = k1 * q1 + r1 := by zify [hr1_le]; ring
        dsimp only [q1, r1] at this ⊢; omega
      have hc2_f : ∑ i : Fin k2, (f i).choose 2 = minC2Bal k1 s := by
        have hz : ∑ i : Fin k2, (f i).choose 2 = ∑ i ∈ (univ : Finset (Fin k2)).filter (fun i => i.1 < k1), (if i.1 < r1 then (q1 + 1).choose 2 else q1.choose 2) := by
          rw [sum_filter]; refine sum_congr rfl fun i _ => ?_; dsimp only [f]; split_ifs <;> rfl
        rw [hz, h1, sum_union hd, sum_congr rfl (fun i hi => if_pos (mem_filter.mp hi).2),
            sum_congr rfl (fun i hi => if_neg (by have := (mem_filter.mp hi).2; omega)),
            sum_const, sum_const, smul_eq_mul, smul_eq_mul, hcard_lt r1 (hr1_le.trans h12), hcB]
        unfold minC2Bal
        by_cases hle : s ≤ k1
        · rw [if_pos (by simp [Nat.ble_eq, hle])]
          by_cases hlt1 : s < k1
          · rw [show q1 = 0 from Nat.div_eq_of_lt hlt1]; simp
          · have heq1 : s = k1 := by omega
            rw [show q1 = 1 by dsimp only [q1]; rw [heq1, Nat.div_self (by omega)],
                show r1 = 0 by dsimp only [r1]; rw [heq1, Nat.mod_self]]; simp
        · rw [if_neg (by simp only [Bool.or_eq_true, beq_iff_eq, Nat.ble_eq, not_or]; omega)]
          dsimp only [q1, r1]; rw [← ny2_c2_eq_choose, ← ny2_c2_eq_choose]; unfold c2
          have hev1 : 2 ∣ (s / k1 + 1) * (s / k1) := by
            rcases Nat.even_or_odd (s / k1) with ⟨m, hm⟩ | ⟨m, hm⟩
            · exact ⟨(2 * m + 1) * m, by rw [hm]; ring⟩
            · exact ⟨(m + 1) * (2 * m + 1), by rw [hm]; ring⟩
          have hev2 : 2 ∣ (s / k1) * (s / k1 - 1) := by
            cases hq : s / k1 with
            | zero => exact ⟨0, by simp⟩
            | succ m =>
              simp only [Nat.succ_sub_one]
              rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
              · exact ⟨(2 * t + 1) * t, by rw [ht]; ring⟩
              · exact ⟨(t + 1) * (2 * t + 1), by rw [ht]; ring⟩
          simp only [Nat.add_sub_cancel]
      have hle_sum := ny2_minC2Bal_le_sum (univ : Finset (Fin k2)) f
      rw [card_univ, Fintype.card_fin, hsum_f, hc2_f] at hle_sum; exact hle_sum
    exact (hanti_k R0S.card Rmax _ (by omega) hRmax).trans
      ((ny2_minC2Bal_mono hsum_rem).trans ((ny2_minC2Bal_le_sum R0S (fun T => (T.1 ∩ Yrem).card)).trans hrem_mass))
  exact ⟨hP2e_le24.1, hR0_ge4, hR0_le4mc, hc3Ex_le3, hR0_mT, hP2e_le24.2, h3R0, htbl_le, hy5Cap_bound⟩

private lemma ai_card (A : Assign) (v : V) : (ai A v).card = ac A v := rfl

private lemma ny2_sum_W {W : B} {ws : Fin 5 → V} (hinj : Function.Injective ws)
    (hWeq : W = {ws 0, ws 1, ws 2, ws 3, ws 4}) (f : V → Nat) :
    ∑ w ∈ W, f w = ∑ k : Fin 5, f (ws k) := by
  rw [hWeq, Fin.sum_univ_five]
  rw [sum_insert (by simp [hinj.ne (by decide : (0 : Fin 5) ≠ 1), hinj.ne (by decide : (0 : Fin 5) ≠ 2), hinj.ne (by decide : (0 : Fin 5) ≠ 3), hinj.ne (by decide : (0 : Fin 5) ≠ 4)]),
      sum_insert (by simp [hinj.ne (by decide : (1 : Fin 5) ≠ 2), hinj.ne (by decide : (1 : Fin 5) ≠ 3), hinj.ne (by decide : (1 : Fin 5) ≠ 4)]),
      sum_insert (by simp [hinj.ne (by decide : (2 : Fin 5) ≠ 3), hinj.ne (by decide : (2 : Fin 5) ≠ 4)]),
      sum_pair (hinj.ne (by decide : (3 : Fin 5) ≠ 4))]; omega

private lemma ny2_hper_ru0 {nb rd dw um us nw : Nat}
    (hnb : nb ≤ rd - dw) (hr : dw ≤ rd) (hu : um ≤ us) :
    dw + um + nw + nb ≤ rd + us + nw := by omega

private lemma ny2_hper_ru1 {r rd um us nw : Nat}
    (hr : r ≤ rd) (hu : um ≤ us) :
    r + um + nw + 0 ≤ rd + us + nw := by omega

private lemma ny2_hper_p0 {r deg nb5 ct ch na ac pd : Nat}
    (hpd : r + ac = pd) (hnb : nb5 ≤ r - deg) (hct : nb5 ≤ ct)
    (hnac : na + (r - deg - ch) ≤ ac) (hdeg : deg ≤ r) :
    deg + na + nb5 + (nb5 - min ct ch) ≤ pd := by omega

private lemma ny2_cheapCap_arith {b0 b1 b2 b3 b4 a0 a1 a2 a3 a4 c0 c1 c2 c3 c4 d0 d1 d2 d3 d4 cap : Nat}
    (h0 : b0 + a0 + (a0 - c0) ≤ d0) (h1 : b1 + a1 + (a1 - c1) ≤ d1)
    (h2 : b2 + a2 + (a2 - c2) ≤ d2) (h3 : b3 + a3 + (a3 - c3) ≤ d3)
    (h4 : b4 + a4 + (a4 - c4) ≤ d4) (h34 : a3 + a4 ≤ cap) :
    (b0 + b1 + b2 + b3 + b4) + (a0 + a1 + a2 + a3 + a4) +
      ((a0 + a1 + a2 + a3 + a4) - ((c0 + c1 + c2) + minN (c3 + c4) cap)) ≤
      d0 + d1 + d2 + d3 + d4 := by rw [minN_eq]; omega

private lemma ny2_sum5_ru {r0 r1 r2 r3 r4 a0 a1 a2 a3 a4 d0 d1 d2 d3 d4 e0 e1 e2 e3 e4 : Nat}
    (h0 : r0 + a0 ≤ d0 + e0) (h1 : r1 + a1 ≤ d1 + e1)
    (h2 : r2 + a2 ≤ d2 + e2) (h3 : r3 + a3 ≤ d3 + e3) (h4 : r4 + a4 ≤ d4 + e4) :
    (r0 + r1 + r2 + r3 + r4) + (a0 + a1 + a2 + a3 + a4) ≤
      (d0 + d1 + d2 + d3 + d4) + (e0 + e1 + e2 + e3 + e4) := by omega

private lemma ny2_sum5_mt {t0 t1 t2 t3 t4 a0 a1 a2 a3 a4 s0 s1 s2 s3 s4 m0 m1 m2 m3 m4 : Nat}
    (h0 : t0 + (a0 - s0) ≤ m0) (h1 : t1 + (a1 - s1) ≤ m1)
    (h2 : t2 + (a2 - s2) ≤ m2) (h3 : t3 + (a3 - s3) ≤ m3) (h4 : t4 + (a4 - s4) ≤ m4) :
    t0 + t1 + t2 + t3 + t4 ≤ (m0 + m1 + m2 + m3 + m4) - ((a0 + a1 + a2 + a3 + a4) - (s0 + s1 + s2 + s3 + s4)) := by omega

private lemma ny2_sum5_le {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Nat}
    (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4) :
    a0 + a1 + a2 + a3 + a4 ≤ b0 + b1 + b2 + b3 + b4 := by omega

private lemma ny2_needCap_arith {nY5 s0 nd a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Nat}
    (hnd : 4 * nY5 ≤ (a0 + a1 + a2 + a3 + a4) + s0 + nd)
    (c0 : a0 ≤ b0) (c1 : a1 ≤ b1) (c2 : a2 ≤ b2) (c3 : a3 ≤ b3) (c4 : a4 ≤ b4) :
    4 * nY5 - (b0 + b1 + b2 + b3 + b4) - s0 ≤ nd := by omega

private lemma ny2_soloY_noP_bool (a b : Fin 5) (f0 f1 f2 f3 f4 e0 e1 e2 e3 e4 e5 e6 e7 e8 : Bool)
    (hab : a ≠ b) (h34 : ¬((a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3)))
    (h : (match a.1 with
          | 0 => (f1 && !e0) || (f2 && !e1) || (f3 && !e2) || (f4 && !e3)
          | 1 => (f0 && !e0) || (f2 && !e4) || (f3 && !e5) || (f4 && !e6)
          | 2 => (f0 && !e1) || (f1 && !e4) || (f3 && !e7) || (f4 && !e8)
          | 3 => (f0 && !e2) || (f1 && !e5) || (f2 && !e7)
          | _ => (f0 && !e3) || (f1 && !e6) || (f2 && !e8)) = false) :
    ((match b.1 with | 0 => f0 | 1 => f1 | 2 => f2 | 3 => f3 | _ => f4) &&
      !(match ny2_edgeIdx a.1 b.1 with | 0 => e0 | 1 => e1 | 2 => e2 | 3 => e3 | 4 => e4 | 5 => e5 | 6 => e6 | 7 => e7 | _ => e8)) = false := by
  fin_cases a <;> fin_cases b <;>
    (try exact (hab rfl).elim) <;>
    (try exact (h34 (Or.inl ⟨rfl, rfl⟩)).elim) <;>
    (try exact (h34 (Or.inr ⟨rfl, rfl⟩)).elim) <;>
    (simp only [Bool.or_eq_false_iff, ny2_edgeIdx] at h ⊢; tauto)

private lemma ny2_soloY_bound {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} {A : Assign} (hA : Valid c A)
    {x : V} {ws : Fin 5 → V} {is : Fin 4 → I}
    (hws_inj : Function.Injective ws) (his_inj : Function.Injective is)
    (hAxw1 : (({x, ws 1} : B), is 1) ∈ A) (hAxw2 : (({x, ws 2} : B), is 2) ∈ A)
    {B1 B2 T0 : ↑(Triples M)} (hT0_eq : T0.1 = {x, ws 3, ws 4}) (hT0c : c T0 = is 3)
    (hB1c : c B1 = is 1) (hB2c : c B2 = is 2) (hnoP34 : ({ws 3, ws 4} : B) ∉ Pairs M)
    {Y W : B} (hY_eq : Y = nb (remaining M A) x) (hYcard : Y.card = 6)
    (hWeq : W = {ws 0, ws 1, ws 2, ws 3, ws 4}) (hdisj_YW : Disjoint Y W)
    (hxW : x ∉ W) (hun_V : insert x Y ∪ W = univ)
    {F4 U3 : Finset I} (hU3_eq : U3 = {is 1, is 2, is 3}) (hdisj_FU : Disjoint F4 U3)
    {m1 m2 ew csz3 ex0 ex1 : Nat} {uV : Fin 5 → UOpt}
    (hm1_b : ∀ k : Fin 5, bit m1 k.1 = decide (ws k ∈ B1.1))
    (hm2_b : ∀ k : Fin 5, bit m2 k.1 = decide (ws k ∈ B2.1))
    (hm1_pop : pop5 m1 = (B1.1 ∩ W).card) (hm2_pop : pop5 m2 = (B2.1 ∩ W).card)
    (hB1_no_x : x ∉ B1.1) (hB2_no_x : x ∉ B2.1) (hcsz3_def : csz3 = min 2 (csz c (is 3)))
    (hew_b : ∀ a b : Fin 5, a ≠ b → ¬((a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3)) →
      bit ew (ny2_edgeIdx a.1 b.1) = decide (({ws a, ws b} : B) ∈ remaining M A))
    (huV_bits : ∀ (k : Fin 5) (j : Fin 3), bit (UOpt.u (uV k)) j.1 = decide (is ⟨j.1 + 1, by omega⟩ ∈ used c A (ws k)))
    (hex0_eq1 : ex0 = 0 → csz c (is 1) = 1) (hex1_eq1 : ex1 = 0 → csz c (is 2) = 1)
    (k : Fin 5) :
    let fm := (if ex0 == 0 then 1 else 0) + (if ex1 == 0 then 2 else 0) + (if csz3 == 1 then 4 else 0)
    (nb (remaining M A) (ws k) ∩ Y).card +
      (A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card +
      uYW m1 m2 k.1 +
      soloYCnt ew (and3 (diff3 (UOpt.u (uV 0)) (buW m1 m2 0)) fm)
        (and3 (diff3 (UOpt.u (uV 1)) (buW m1 m2 1)) fm)
        (and3 (diff3 (UOpt.u (uV 2)) (buW m1 m2 2)) fm)
        (and3 (diff3 (UOpt.u (uV 3)) (buW m1 m2 3)) fm)
        (and3 (diff3 (UOpt.u (uV 4)) (buW m1 m2 4)) fm) k.1 ≤ 6 := by
  intro fm
  have hws_W : ∀ i : Fin 5, ws i ∈ W := fun i => by rw [hWeq]; fin_cases i <;> simp
  have hmem_W : ∀ v ∈ W, ∃ i : Fin 5, v = ws i := fun v hv => by
    rw [hWeq] at hv; simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
  have hbit_mod8 : ∀ n j : Nat, j < 3 → bit n j = bit (n % 8) j := fun n j hj => by
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl | rfl <;> (simp only [bit, pow2]; congr 1; omega)
  have hbit_and3 : ∀ a b j : Nat, j < 3 → bit (and3 a b) j = (bit a j && bit b j) := fun a b j hj => by
    have ha : a % 8 < 8 := Nat.mod_lt _ (by omega); have hb : b % 8 < 8 := Nat.mod_lt _ (by omega)
    have hand_eq : and3 a b = and3 (a % 8) (b % 8) := by
      dsimp only [and3]
      rw [hbit_mod8 a 0 (by omega), hbit_mod8 a 1 (by omega), hbit_mod8 a 2 (by omega),
          hbit_mod8 b 0 (by omega), hbit_mod8 b 1 (by omega), hbit_mod8 b 2 (by omega)]
    rw [hand_eq, hbit_mod8 a j hj, hbit_mod8 b j hj]
    have hfin : ∀ (a' b' : Fin 8) (j' : Fin 3), bit (and3 a'.1 b'.1) j'.1 = (bit a'.1 j'.1 && bit b'.1 j'.1) := by decide
    exact hfin ⟨a % 8, ha⟩ ⟨b % 8, hb⟩ ⟨j, hj⟩
  have hbit_diff3 : ∀ a b j : Nat, j < 3 → bit (diff3 a b) j = (bit a j && !bit b j) := fun a b j hj => by
    have ha : a % 8 < 8 := Nat.mod_lt _ (by omega); have hb : b % 8 < 8 := Nat.mod_lt _ (by omega)
    have hdiff_eq : diff3 a b = diff3 (a % 8) (b % 8) := by
      dsimp only [diff3]
      rw [hbit_mod8 a 0 (by omega), hbit_mod8 a 1 (by omega), hbit_mod8 a 2 (by omega),
          hbit_mod8 b 0 (by omega), hbit_mod8 b 1 (by omega), hbit_mod8 b 2 (by omega)]
    rw [hdiff_eq, hbit_mod8 a j hj, hbit_mod8 b j hj]
    have hfin : ∀ (a' b' : Fin 8) (j' : Fin 3), bit (diff3 a'.1 b'.1) j'.1 = (bit a'.1 j'.1 && !bit b'.1 j'.1) := by decide
    exact hfin ⟨a % 8, ha⟩ ⟨b % 8, hb⟩ ⟨j, hj⟩
  have hbit_fm : ∀ j : Fin 3, bit fm j.1 = true → csz c (is ⟨j.1 + 1, by omega⟩) = 1 := fun j hj => by
    fin_cases j
    · dsimp only [fm] at hj
      have h0 : (ex0 == 0) = true := by
        by_contra h; simp [h] at hj; split_ifs at hj <;> simp [bit, pow2] at hj
      exact hex0_eq1 (beq_iff_eq.mp h0)
    · dsimp only [fm] at hj
      have h1 : (ex1 == 0) = true := by
        by_contra h; simp [h] at hj; split_ifs at hj <;> simp [bit, pow2] at hj
      exact hex1_eq1 (beq_iff_eq.mp h1)
    · dsimp only [fm] at hj
      have h2 : (csz3 == 1) = true := by
        by_contra h; simp [h] at hj; split_ifs at hj <;> simp [bit, pow2] at hj
      have hc1 : min 2 (csz c (is 3)) = 1 := hcsz3_def.symm.trans (beq_iff_eq.mp h2)
      have hp : 1 ≤ csz c (is 3) := card_pos.mpr ⟨T0, mem_filter.mpr ⟨mem_attach _ _, hT0c⟩⟩
      change csz c (is 3) = 1; clear * - hc1 hp; omega
  have hbit_buW_eq : ∀ (i : Fin 5) (j : Fin 3),
      bit (buW m1 m2 i.1) j.1 =
        match j.1 with
        | 0 => if i.1 == 1 then true else bit m1 i.1
        | 1 => if i.1 == 2 then true else bit m2 i.1
        | _ => i.1 == 3 || i.1 == 4 := fun i j => by
    have h0 : ∀ a b : Bool, bit (b2n a + b2n b * 2) 0 = a := by decide
    have h1 : ∀ a b : Bool, bit (b2n a + b2n b * 2) 1 = b := by decide
    have h2 : ∀ a b : Bool, bit (b2n a + b2n b * 2) 2 = false := by decide
    have h3 : ∀ b : Bool, bit (1 + b2n b * 2) 0 = true := by decide
    have h4 : ∀ b : Bool, bit (1 + b2n b * 2) 1 = b := by decide
    have h5 : ∀ b : Bool, bit (1 + b2n b * 2) 2 = false := by decide
    have h6 : ∀ a : Bool, bit (b2n a + 2) 0 = a := by decide
    have h7 : ∀ a : Bool, bit (b2n a + 2) 1 = true := by decide
    have h8 : ∀ a : Bool, bit (b2n a + 2) 2 = false := by decide
    have h9 : ∀ a b : Bool, bit (4 + b2n a + b2n b * 2) 0 = a := by decide
    have h10 : ∀ a b : Bool, bit (4 + b2n a + b2n b * 2) 1 = b := by decide
    have h11 : ∀ a b : Bool, bit (4 + b2n a + b2n b * 2) 2 = true := by decide
    fin_cases i <;> fin_cases j <;> dsimp only [buW]
    · exact h0 _ _
    · exact h1 _ _
    · exact h2 _ _
    · exact h3 _
    · exact h4 _
    · exact h5 _
    · exact h6 _
    · exact h7 _
    · exact h8 _
    · exact h9 _ _
    · exact h10 _ _
    · exact h11 _ _
    · exact h9 _ _
    · exact h10 _ _
    · exact h11 _ _
  have hbit_buW : ∀ (i : Fin 5) (j : Fin 3),
      bit (buW m1 m2 i.1) j.1 = false →
        (j.1 = 0 → ws i ∉ B1.1 ∧ i ≠ 1) ∧
        (j.1 = 1 → ws i ∉ B2.1 ∧ i ≠ 2) ∧
        (j.1 = 2 → i ≠ 3 ∧ i ≠ 4) := fun i j hbj => by
    rw [hbit_buW_eq i j] at hbj
    refine ⟨fun hj0 => ?_, fun hj1 => ?_, fun hj2 => ?_⟩
    · simp only [hj0] at hbj
      have hne1 : i ≠ 1 := fun h => by subst h; simp at hbj
      have hif : (i.1 == 1) = false := beq_eq_false_iff_ne.mpr (fun h => hne1 (Fin.ext h))
      rw [if_neg (by simp [hif]), hm1_b i, decide_eq_false_iff_not] at hbj
      exact ⟨hbj, hne1⟩
    · simp only [hj1] at hbj
      have hne2 : i ≠ 2 := fun h => by subst h; simp at hbj
      have hif : (i.1 == 2) = false := beq_eq_false_iff_ne.mpr (fun h => hne2 (Fin.ext h))
      rw [if_neg (by simp [hif]), hm2_b i, decide_eq_false_iff_not] at hbj
      exact ⟨hbj, hne2⟩
    · simp only [hj2] at hbj
      exact ⟨fun h => by subst h; simp at hbj, fun h => by subst h; simp at hbj⟩
  have hpair_not_triple : ∀ (e : B) (T : ↑(Triples M)), e ∈ Pairs M → ¬ e ⊆ T.1 := fun e T he hsub => by
    have heM : e ∈ M := (mem_filter.mp he).1
    have he2 : e.card = 2 := (mem_filter.mp he).2
    have hT3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2
    have hlin := QuadFrame.linear hL e (QuadCore.subset hM heM) T.1 (QuadCore.subset hM (mem_filter.mp T.2).1)
      (fun h => by have := congrArg Finset.card h; omega)
    have : (e ∩ T.1).card = 2 := by rw [inter_eq_left.mpr hsub, he2]
    omega
  let S_nb := nb (remaining M A) (ws k) ∩ Y
  let S_F4 := Y.filter fun y => ∃ q ∈ A, q.2 ∈ F4 ∧ q.1 = {ws k, y}
  let S_B12 := (if ws k ∈ B1.1 then B1.1 ∩ Y else ∅) ∪ (if ws k ∈ B2.1 then B2.1 ∩ Y else ∅)
  let S_solo := Y.filter fun y => ∃ q ∈ A, q.2 ∈ U3 ∧ q.1 = {ws k, y}
  have hSF4_card : (A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card ≤ S_F4.card := by
    let AF4 := A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty
    have hex : ∀ q ∈ AF4, ∃ y ∈ Y, q.1 = {ws k, y} := fun q hq => by
      obtain ⟨hqA, _, hwkq, y, hy⟩ := mem_filter.mp hq
      have hq2 : q.1.card = 2 := (mem_filter.mp (hA.1 q hqA).1).2
      have hne : ws k ≠ y := fun h => disjoint_left.mp hdisj_YW (mem_inter.mp hy).2 (h ▸ hws_W k)
      have hsub : ({ws k, y} : B) ⊆ q.1 := insert_subset hwkq (singleton_subset_iff.mpr (mem_inter.mp hy).1)
      exact ⟨y, (mem_inter.mp hy).2, (eq_of_subset_of_card_le hsub (by rw [hq2, card_pair hne])).symm⟩
    have hinj : ∀ q1 ∈ AF4, ∀ q2 ∈ AF4, ∀ y, q1.1 = {ws k, y} → q2.1 = {ws k, y} → q1 = q2 := fun q1 h1 q2 h2 y e1 e2 => by
      by_contra hne; exact (hA.2 q1 (mem_filter.mp h1).1 q2 (mem_filter.mp h2).1 hne).1 (e1.trans e2.symm)
    classical
    let f : Entry → V := fun q => if h : q ∈ AF4 then (hex q h).choose else ws k
    have hmaps : ∀ q ∈ AF4, f q ∈ S_F4 := fun q hq => by
      dsimp only [f]; rw [dif_pos hq]
      exact mem_filter.mpr ⟨(hex q hq).choose_spec.1, q, (mem_filter.mp hq).1, (mem_filter.mp hq).2.1, (hex q hq).choose_spec.2⟩
    have hfinj : Set.InjOn f ↑AF4 := fun q1 h1 q2 h2 heq => by
      have h1' : q1 ∈ AF4 := Finset.mem_coe.mp h1
      have h2' : q2 ∈ AF4 := Finset.mem_coe.mp h2
      dsimp only [f] at heq; rw [dif_pos h1', dif_pos h2'] at heq
      exact hinj q1 h1' q2 h2' _ (hex q1 h1').choose_spec.2 (heq ▸ (hex q2 h2').choose_spec.2)
    exact card_le_card_of_injOn f hmaps hfinj
  have hSB12_card : uYW m1 m2 k.1 ≤ S_B12.card := by
    have hB1_Y : 3 - pop5 m1 ≤ (B1.1 ∩ Y).card := by
      rw [hm1_pop]
      have hsub : B1.1 ⊆ W ∪ Y := fun v hv => by
        have := mem_union.mp (hun_V.symm ▸ mem_univ v)
        rcases this with h1 | h2
        · rcases mem_insert.mp h1 with rfl | hy; exact (hB1_no_x hv).elim; exact mem_union_right _ hy
        · exact mem_union_left _ h2
      have hun : (B1.1 ∩ W) ∪ (B1.1 ∩ Y) = B1.1 := by
        rw [← inter_union_distrib_left, inter_eq_left.mpr hsub]
      have hdis : Disjoint (B1.1 ∩ W) (B1.1 ∩ Y) := Disjoint.mono inter_subset_right inter_subset_right hdisj_YW.symm
      have hc := congrArg Finset.card hun; have hge := (mem_filter.mp B1.2).2
      rw [card_union_of_disjoint hdis] at hc; omega
    have hB2_Y : 3 - pop5 m2 ≤ (B2.1 ∩ Y).card := by
      rw [hm2_pop]
      have hsub : B2.1 ⊆ W ∪ Y := fun v hv => by
        have := mem_union.mp (hun_V.symm ▸ mem_univ v)
        rcases this with h1 | h2
        · rcases mem_insert.mp h1 with rfl | hy; exact (hB2_no_x hv).elim; exact mem_union_right _ hy
        · exact mem_union_left _ h2
      have hun : (B2.1 ∩ W) ∪ (B2.1 ∩ Y) = B2.1 := by
        rw [← inter_union_distrib_left, inter_eq_left.mpr hsub]
      have hdis : Disjoint (B2.1 ∩ W) (B2.1 ∩ Y) := Disjoint.mono inter_subset_right inter_subset_right hdisj_YW.symm
      have hc := congrArg Finset.card hun; have hge := (mem_filter.mp B2.2).2
      rw [card_union_of_disjoint hdis] at hc; omega
    have hd12 : Disjoint (if ws k ∈ B1.1 then B1.1 ∩ Y else ∅) (if ws k ∈ B2.1 then B2.1 ∩ Y else ∅) := by
      split_ifs with h1 h2
      · refine disjoint_left.mpr fun y hy1 hy2 => ?_
        have hne : B1 ≠ B2 := fun h => his_inj.ne (by decide : (1 : Fin 4) ≠ 2) (hB1c.symm.trans (h ▸ hB2c))
        have hlin := QuadFrame.linear hL B1.1 (QuadCore.subset hM (mem_filter.mp B1.2).1)
          B2.1 (QuadCore.subset hM (mem_filter.mp B2.2).1) (fun h => hne (Subtype.ext h))
        have hney : ws k ≠ y := fun h => disjoint_left.mp hdisj_YW (mem_inter.mp hy1).2 (h ▸ hws_W k)
        have hsub : ({ws k, y} : B) ⊆ B1.1 ∩ B2.1 := insert_subset (mem_inter.mpr ⟨h1, h2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hy1).1, (mem_inter.mp hy2).1⟩))
        have hc := card_le_card hsub; rw [card_pair hney] at hc; omega
      · exact disjoint_empty_right _
      · exact disjoint_empty_left _
      · exact disjoint_empty_left _
    dsimp only [S_B12, uYW]; rw [card_union_of_disjoint hd12, hm1_b k, hm2_b k]
    by_cases h1 : ws k ∈ B1.1 <;> by_cases h2 : ws k ∈ B2.1 <;> simp [h1, h2] <;> omega
  let fmOf (i : Fin 5) : Nat := and3 (diff3 (UOpt.u (uV i)) (buW m1 m2 i.1)) fm
  have hfm_mem : ∀ (i : Fin 5) (j : Fin 3), bit (fmOf i) j.1 = true ↔
      (is ⟨j.1 + 1, by omega⟩ ∈ used c A (ws i) ∧ bit (buW m1 m2 i.1) j.1 = false ∧ bit fm j.1 = true) := fun i j => by
    dsimp only [fmOf]
    rw [hbit_and3 _ _ j.1 j.2, hbit_diff3 _ _ j.1 j.2, huV_bits i j]
    simp [Bool.and_eq_true, Bool.not_eq_true', and_assoc]
  have hsolo_step : ∀ (j : Fin 3),
      bit (fmOf k) j.1 = true →
      (∀ (w2 : Fin 5), w2 ≠ k → ¬((k = 3 ∧ w2 = 4) ∨ (k = 4 ∧ w2 = 3)) →
        (bit (fmOf w2) j.1 && !bit ew (ny2_edgeIdx k.1 w2.1)) = false) →
      ∃ y ∈ Y, ∃ q ∈ A, q.2 = is ⟨j.1 + 1, by omega⟩ ∧ q.1 = {ws k, y} := fun j hj hnoP => by
    obtain ⟨hused, hbuF, hfmT⟩ := (hfm_mem k j).mp hj
    have hcsz1 : csz c (is ⟨j.1 + 1, by omega⟩) = 1 := hbit_fm j hfmT
    have hbu_info := hbit_buW k j hbuF
    have hnot_tc : is ⟨j.1 + 1, by omega⟩ ∉ tc c (ws k) := fun htc => by
      obtain ⟨T, hwkT, hTc⟩ := mem_tc.mp htc
      have hT_eq_base : ∀ (B0 : ↑(Triples M)), c B0 = is ⟨j.1 + 1, by omega⟩ → T = B0 := fun B0 hB0 => by
        have hmemT : T ∈ cblk c (is ⟨j.1 + 1, by omega⟩) := mem_filter.mpr ⟨mem_attach _ _, hTc⟩
        have hmemB : B0 ∈ cblk c (is ⟨j.1 + 1, by omega⟩) := mem_filter.mpr ⟨mem_attach _ _, hB0⟩
        have hle1 : (cblk c (is ⟨j.1 + 1, by omega⟩)).card ≤ 1 := by dsimp only [csz] at hcsz1; omega
        exact card_le_one.mp hle1 T hmemT B0 hmemB
      fin_cases j
      · exact (hbu_info.1 rfl).1 (hT_eq_base B1 hB1c ▸ hwkT)
      · exact (hbu_info.2.1 rfl).1 (hT_eq_base B2 hB2c ▸ hwkT)
      · have hT0 : T = T0 := hT_eq_base T0 hT0c
        rw [hT0, hT0_eq] at hwkT; simp only [mem_insert, mem_singleton] at hwkT
        rcases hwkT with h | h | h
        · exact hxW (h ▸ hws_W k)
        · exact (hbu_info.2.2 rfl).1 (hws_inj h)
        · exact (hbu_info.2.2 rfl).2 (hws_inj h)
    have hpc : is ⟨j.1 + 1, by omega⟩ ∈ pc A (ws k) := by
      rcases mem_union.mp hused with h | h; exact (hnot_tc h).elim; exact h
    obtain ⟨q, hqA, hwkq, hqc⟩ := mem_pc.mp hpc
    have hq2 : q.1.card = 2 := (mem_filter.mp (hA.1 q hqA).1).2
    obtain ⟨v, hvq, hvne⟩ : ∃ v ∈ q.1, v ≠ ws k := by
      by_contra hall
      have hsub : q.1 ⊆ {ws k} := fun v hv => mem_singleton.mpr (by by_contra hne; exact hall ⟨v, hv, hne⟩)
      have := card_le_card hsub; rw [hq2, card_singleton] at this; omega
    have hq_eq : q.1 = {ws k, v} :=
      (eq_of_subset_of_card_le (insert_subset hwkq (singleton_subset_iff.mpr hvq)) (by rw [hq2, card_pair hvne.symm])).symm
    have hv_nx : v ≠ x := fun hvx => by
      fin_cases j
      · have hne : q ≠ ({x, ws 1}, is 1) := fun h => (hbu_info.1 rfl).2 (by
          have hq1 : q.1 = ({x, ws 1} : B) := congrArg Prod.fst h
          have h1 : ws k ∈ ({x, ws 1} : B) := hq1 ▸ hwkq
          simp only [mem_insert, mem_singleton] at h1
          rcases h1 with h2 | h2; exact (hxW (h2 ▸ hws_W k)).elim; exact hws_inj h2)
        exact disjoint_left.mp ((hA.2 q hqA _ hAxw1 hne).2 hqc) (hvx ▸ hvq) (mem_insert_self _ _)
      · have hne : q ≠ ({x, ws 2}, is 2) := fun h => (hbu_info.2.1 rfl).2 (by
          have hq1 : q.1 = ({x, ws 2} : B) := congrArg Prod.fst h
          have h1 : ws k ∈ ({x, ws 2} : B) := hq1 ▸ hwkq
          simp only [mem_insert, mem_singleton] at h1
          rcases h1 with h2 | h2; exact (hxW (h2 ▸ hws_W k)).elim; exact hws_inj h2)
        exact disjoint_left.mp ((hA.2 q hqA _ hAxw2 hne).2 hqc) (hvx ▸ hvq) (mem_insert_self _ _)
      · exact disjoint_right.mp ((hA.1 q hqA).2 T0 (hT0c.trans hqc.symm)) (hvx ▸ hvq) (by rw [hT0_eq]; exact mem_insert_self _ _)
    have hv_nW : v ∉ W := fun hvW => by
      obtain ⟨w2, rfl⟩ := hmem_W v hvW
      have hw2_ne : w2 ≠ k := fun h => hvne (congrArg ws h)
      have hnot34 : ¬((k = 3 ∧ w2 = 4) ∨ (k = 4 ∧ w2 = 3)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hnoP34 (hq_eq ▸ (hA.1 q hqA).1)
        · exact hnoP34 ((by rw [hq_eq, Finset.pair_comm] : ({ws 3, ws 4} : B) = q.1) ▸ (hA.1 q hqA).1)
      have hew_f : bit ew (ny2_edgeIdx k.1 w2.1) = false := by
        rw [hew_b k w2 hw2_ne.symm hnot34, decide_eq_false_iff_not]
        intro hrem
        exact (mem_sdiff.mp hrem).2 (mem_image.mpr ⟨q, hqA, hq_eq⟩)
      have hused2 : is ⟨j.1 + 1, by omega⟩ ∈ used c A (ws w2) :=
        mem_union_right _ (mem_pc.mpr ⟨q, hqA, hvq, hqc⟩)
      have hbu2_f : bit (buW m1 m2 w2.1) j.1 = false := by
        rw [hbit_buW_eq w2 j]
        fin_cases j
        · simp only [Fin.val_zero]
          have hne1 : w2 ≠ 1 := fun hw1 => by
            have hne : q ≠ ({x, ws 1}, is 1) := fun h => hv_nx (by
              have hq1 : q.1 = ({x, ws 1} : B) := congrArg Prod.fst h
              have hmem : ws k ∈ ({x, ws 1} : B) := hq1 ▸ hwkq
              simp only [mem_insert, mem_singleton] at hmem
              rcases hmem with h1 | h1
              · exact (hxW (h1 ▸ hws_W k)).elim
              · exact (hw2_ne (hw1.trans (hws_inj h1).symm)).elim)
            exact disjoint_left.mp ((hA.2 q hqA _ hAxw1 hne).2 hqc) hvq (hw1 ▸ mem_insert_of_mem (mem_singleton_self _))
          have hnotB1 : ws w2 ∉ B1.1 := fun hwB =>
            disjoint_right.mp ((hA.1 q hqA).2 B1 (hB1c.trans hqc.symm)) hvq hwB
          have hif : (w2.1 == 1) = false := beq_eq_false_iff_ne.mpr (fun h => hne1 (Fin.ext h))
          rw [if_neg (by simp [hif]), hm1_b w2, decide_eq_false_iff_not]; exact hnotB1
        · simp only [Fin.val_one]
          have hne2 : w2 ≠ 2 := fun hw2 => by
            have hne : q ≠ ({x, ws 2}, is 2) := fun h => hv_nx (by
              have hq1 : q.1 = ({x, ws 2} : B) := congrArg Prod.fst h
              have hmem : ws k ∈ ({x, ws 2} : B) := hq1 ▸ hwkq
              simp only [mem_insert, mem_singleton] at hmem
              rcases hmem with h1 | h1
              · exact (hxW (h1 ▸ hws_W k)).elim
              · exact (hw2_ne (hw2.trans (hws_inj h1).symm)).elim)
            exact disjoint_left.mp ((hA.2 q hqA _ hAxw2 hne).2 hqc) hvq (hw2 ▸ mem_insert_of_mem (mem_singleton_self _))
          have hnotB2 : ws w2 ∉ B2.1 := fun hwB =>
            disjoint_right.mp ((hA.1 q hqA).2 B2 (hB2c.trans hqc.symm)) hvq hwB
          have hif : (w2.1 == 2) = false := beq_eq_false_iff_ne.mpr (fun h => hne2 (Fin.ext h))
          rw [if_neg (by simp [hif]), hm2_b w2, decide_eq_false_iff_not]; exact hnotB2
        · simp only [Fin.val_two]
          have hdj := (hA.1 q hqA).2 T0 (hT0c.trans hqc.symm)
          have hne3 : w2 ≠ 3 := fun hw3 => disjoint_right.mp hdj hvq (by rw [hT0_eq, hw3]; simp)
          have hne4 : w2 ≠ 4 := fun hw4 => disjoint_right.mp hdj hvq (by rw [hT0_eq, hw4]; simp)
          have h3f : (w2.1 == 3) = false := beq_eq_false_iff_ne.mpr (fun h => hne3 (Fin.ext h))
          have h4f : (w2.1 == 4) = false := beq_eq_false_iff_ne.mpr (fun h => hne4 (Fin.ext h))
          rw [h3f, h4f]; rfl
      have hfm2 : bit (fmOf w2) j.1 = true := (hfm_mem w2 j).mpr ⟨hused2, hbu2_f, hfmT⟩
      have hc := hnoP w2 hw2_ne hnot34
      rw [hfm2, hew_f] at hc; simp at hc
    have hvY : v ∈ Y := by
      rcases mem_union.mp (hun_V.symm ▸ mem_univ v) with h1 | h2
      · rcases mem_insert.mp h1 with h | h; exact (hv_nx h).elim; exact h
      · exact (hv_nW h2).elim
    exact ⟨v, hvY, q, hqA, hqc, hq_eq⟩
  have hSsolo_card : soloYCnt ew (fmOf 0) (fmOf 1) (fmOf 2) (fmOf 3) (fmOf 4) k.1 ≤ S_solo.card := by
    let cond (j : Fin 3) : Bool :=
      bit (fmOf k) j.1 &&
      !(match k.1 with
        | 0 => (bit (fmOf 1) j.1 && !bit ew 0) || (bit (fmOf 2) j.1 && !bit ew 1) || (bit (fmOf 3) j.1 && !bit ew 2) || (bit (fmOf 4) j.1 && !bit ew 3)
        | 1 => (bit (fmOf 0) j.1 && !bit ew 0) || (bit (fmOf 2) j.1 && !bit ew 4) || (bit (fmOf 3) j.1 && !bit ew 5) || (bit (fmOf 4) j.1 && !bit ew 6)
        | 2 => (bit (fmOf 0) j.1 && !bit ew 1) || (bit (fmOf 1) j.1 && !bit ew 4) || (bit (fmOf 3) j.1 && !bit ew 7) || (bit (fmOf 4) j.1 && !bit ew 8)
        | 3 => (bit (fmOf 0) j.1 && !bit ew 2) || (bit (fmOf 1) j.1 && !bit ew 5) || (bit (fmOf 2) j.1 && !bit ew 7)
        | _ => (bit (fmOf 0) j.1 && !bit ew 3) || (bit (fmOf 1) j.1 && !bit ew 6) || (bit (fmOf 2) j.1 && !bit ew 8))
    have hcnt_eq : soloYCnt ew (fmOf 0) (fmOf 1) (fmOf 2) (fmOf 3) (fmOf 4) k.1 =
        (univ.filter fun j : Fin 3 => cond j = true).card := by
      have hcard : (univ.filter fun j : Fin 3 => cond j = true).card = b2n (cond 0) + b2n (cond 1) + b2n (cond 2) := by
        rw [card_eq_sum_ones, sum_filter, Fin.sum_univ_three]
        cases cond 0 <;> cases cond 1 <;> cases cond 2 <;> rfl
      rw [hcard]; fin_cases k <;> rfl
    rw [hcnt_eq]
    have hsol : ∀ j ∈ (univ.filter fun j : Fin 3 => cond j = true),
        ∃ y ∈ Y, ∃ q ∈ A, q.2 = is ⟨j.1 + 1, by omega⟩ ∧ q.1 = {ws k, y} := fun j hj => by
      have hc := (mem_filter.mp hj).2
      dsimp only [cond] at hc
      rw [Bool.and_eq_true, Bool.not_eq_true'] at hc
      refine hsolo_step j hc.1 fun w2 hw2 h34 => ?_
      have h2 := hc.2
      have hres := ny2_soloY_noP_bool k w2 (bit (fmOf 0) j.1) (bit (fmOf 1) j.1) (bit (fmOf 2) j.1) (bit (fmOf 3) j.1) (bit (fmOf 4) j.1)
        (bit ew 0) (bit ew 1) (bit ew 2) (bit ew 3) (bit ew 4) (bit ew 5) (bit ew 6) (bit ew 7) (bit ew 8) hw2.symm h34 h2
      have hfb : (match w2.1 with | 0 => bit (fmOf 0) j.1 | 1 => bit (fmOf 1) j.1 | 2 => bit (fmOf 2) j.1 | 3 => bit (fmOf 3) j.1 | _ => bit (fmOf 4) j.1) = bit (fmOf w2) j.1 := by fin_cases w2 <;> rfl
      have heb : (match ny2_edgeIdx k.1 w2.1 with | 0 => bit ew 0 | 1 => bit ew 1 | 2 => bit ew 2 | 3 => bit ew 3 | 4 => bit ew 4 | 5 => bit ew 5 | 6 => bit ew 6 | 7 => bit ew 7 | _ => bit ew 8) = bit ew (ny2_edgeIdx k.1 w2.1) := by
        fin_cases k <;> fin_cases w2 <;> (try exact (h34 (Or.inl ⟨rfl, rfl⟩)).elim) <;> (try exact (h34 (Or.inr ⟨rfl, rfl⟩)).elim) <;> (try exact (hw2 rfl).elim) <;> rfl
      rw [hfb, heb] at hres; exact hres
    classical
    let J := univ.filter fun j : Fin 3 => cond j = true
    let g : Fin 3 → V := fun j => if h : j ∈ J then (hsol j h).choose else ws k
    have hg_maps : ∀ j ∈ J, g j ∈ S_solo := fun j hj => by
      dsimp only [g]; rw [dif_pos hj]
      obtain ⟨hyY, q, hqA, hqc, hq1⟩ := (hsol j hj).choose_spec
      exact mem_filter.mpr ⟨hyY, q, hqA, by rw [hqc, hU3_eq]; fin_cases j <;> simp, hq1⟩
    have hg_inj : Set.InjOn g ↑J := fun j1 h1 j2 h2 heq => by
      have h1' : j1 ∈ J := Finset.mem_coe.mp h1
      have h2' : j2 ∈ J := Finset.mem_coe.mp h2
      dsimp only [g] at heq; rw [dif_pos h1', dif_pos h2'] at heq
      obtain ⟨_, q1, hq1A, hq1c, hq1e⟩ := (hsol j1 h1').choose_spec
      obtain ⟨_, q2, hq2A, hq2c, hq2e⟩ := (hsol j2 h2').choose_spec
      have hqeq : q1 = q2 := by
        by_contra hne; exact (hA.2 q1 hq1A q2 hq2A hne).1 (hq1e.trans (heq ▸ hq2e.symm))
      have hce : is ⟨j1.1 + 1, by omega⟩ = is ⟨j2.1 + 1, by omega⟩ := hq1c.symm.trans (hqeq ▸ hq2c)
      exact Fin.ext (by have := congrArg Fin.val (his_inj hce); dsimp only at this; omega)
    exact card_le_card_of_injOn g hg_maps hg_inj
  have hd_nb_F4 : Disjoint S_nb S_F4 := disjoint_left.mpr fun y h1 h2 => by
    obtain ⟨_, q, hqA, _, hq1⟩ := mem_filter.mp h2
    exact (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h1).1)).2 (mem_image.mpr ⟨q, hqA, hq1⟩)
  have hd_nb_B12 : Disjoint S_nb S_B12 := disjoint_left.mpr fun y h1 h2 => by
    have hp : ({ws k, y} : B) ∈ Pairs M := (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h1).1)).1
    rcases mem_union.mp h2 with h | h
    · split_ifs at h with hwk
      · exact hpair_not_triple _ B1 hp (insert_subset hwk (singleton_subset_iff.mpr (mem_inter.mp h).1))
      · exact notMem_empty _ h
    · split_ifs at h with hwk
      · exact hpair_not_triple _ B2 hp (insert_subset hwk (singleton_subset_iff.mpr (mem_inter.mp h).1))
      · exact notMem_empty _ h
  have hd_nb_solo : Disjoint S_nb S_solo := disjoint_left.mpr fun y h1 h2 => by
    obtain ⟨_, q, hqA, _, hq1⟩ := mem_filter.mp h2
    exact (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h1).1)).2 (mem_image.mpr ⟨q, hqA, hq1⟩)
  have hd_F4_B12 : Disjoint S_F4 S_B12 := disjoint_left.mpr fun y h1 h2 => by
    obtain ⟨_, q, hqA, _, hq1⟩ := mem_filter.mp h1
    have hp : ({ws k, y} : B) ∈ Pairs M := hq1 ▸ (hA.1 q hqA).1
    rcases mem_union.mp h2 with h | h
    · split_ifs at h with hwk
      · exact hpair_not_triple _ B1 hp (insert_subset hwk (singleton_subset_iff.mpr (mem_inter.mp h).1))
      · exact notMem_empty _ h
    · split_ifs at h with hwk
      · exact hpair_not_triple _ B2 hp (insert_subset hwk (singleton_subset_iff.mpr (mem_inter.mp h).1))
      · exact notMem_empty _ h
  have hd_F4_solo : Disjoint S_F4 S_solo := disjoint_left.mpr fun y h1 h2 => by
    obtain ⟨_, q1, h1A, h1F4, h1e⟩ := mem_filter.mp h1
    obtain ⟨_, q2, h2A, h2U3, h2e⟩ := mem_filter.mp h2
    have hqeq : q1 = q2 := by
      by_contra hne; exact (hA.2 q1 h1A q2 h2A hne).1 (h1e.trans h2e.symm)
    exact disjoint_left.mp hdisj_FU h1F4 (hqeq ▸ h2U3)
  have hd_B12_solo : Disjoint S_B12 S_solo := disjoint_left.mpr fun y h2 h1 => by
    obtain ⟨_, q, hqA, _, hq1⟩ := mem_filter.mp h1
    have hp : ({ws k, y} : B) ∈ Pairs M := hq1 ▸ (hA.1 q hqA).1
    rcases mem_union.mp h2 with h | h
    · split_ifs at h with hwk
      · exact hpair_not_triple _ B1 hp (insert_subset hwk (singleton_subset_iff.mpr (mem_inter.mp h).1))
      · exact notMem_empty _ h
    · split_ifs at h with hwk
      · exact hpair_not_triple _ B2 hp (insert_subset hwk (singleton_subset_iff.mpr (mem_inter.mp h).1))
      · exact notMem_empty _ h
  have hsubY : S_nb ∪ (S_F4 ∪ (S_B12 ∪ S_solo)) ⊆ Y :=
    union_subset inter_subset_right (union_subset (filter_subset _ _)
      (union_subset (union_subset (by split_ifs <;> simp [inter_subset_right]) (by split_ifs <;> simp [inter_subset_right])) (filter_subset _ _)))
  have htot := card_le_card hsubY
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hd_nb_F4, disjoint_union_right.mpr ⟨hd_nb_B12, hd_nb_solo⟩⟩),
      card_union_of_disjoint (disjoint_union_right.mpr ⟨hd_F4_B12, hd_F4_solo⟩),
      card_union_of_disjoint hd_B12_solo, hYcard] at htot
  dsimp only [S_nb, fmOf] at htot hSsolo_card
  change soloYCnt ew (and3 (diff3 (UOpt.u (uV 0)) (buW m1 m2 0)) fm) (and3 (diff3 (UOpt.u (uV 1)) (buW m1 m2 1)) fm)
    (and3 (diff3 (UOpt.u (uV 2)) (buW m1 m2 2)) fm) (and3 (diff3 (UOpt.u (uV 3)) (buW m1 m2 3)) fm)
    (and3 (diff3 (UOpt.u (uV 4)) (buW m1 m2 4)) fm) k.1 ≤ S_solo.card at hSsolo_card
  clear * - htot hSF4_card hSB12_card hSsolo_card; omega

private lemma ny2_csz_le4 {M : S} {c : Paint M 7} (hc : Proper c) (col : I) : csz c col ≤ 4 := by
  have hdisj : (cblk c col : Set (↑(Triples M))).PairwiseDisjoint (fun T => T.1) := by
    intro a ha b hb hne; show Disjoint a.1 b.1; by_contra hnd
    rw [Finset.not_disjoint_iff] at hnd
    exact hc a b hne ⟨hnd.choose, mem_inter.mpr hnd.choose_spec⟩ ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have hle : ((cblk c col).biUnion (fun T => T.1)).card ≤ 12 := by
    calc ((cblk c col).biUnion (fun T => T.1)).card ≤ (univ : B).card := card_le_card (subset_univ _)
      _ = 12 := by rw [card_univ, Fintype.card_fin]
  rw [card_biUnion hdisj] at hle
  have h3 : 3 * (cblk c col).card ≤ ∑ T ∈ cblk c col, T.1.card := by
    calc 3 * (cblk c col).card = ∑ _T ∈ cblk c col, 3 := by simp [mul_comm]
      _ ≤ ∑ T ∈ cblk c col, T.1.card := sum_le_sum fun T _ => (mem_filter.mp T.2).2
  unfold csz; omega

set_option maxHeartbeats 3200000 in
private lemma suba0_ny2_core (hS : Ny2DecideSound) (hDp : DpNy2Ok) (hG1 : G1) (hG2 : G2) (hG3 : G3) (hG4 : G4)
    {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6)
    {c : Paint M 7} (hc : Proper c)
    (hbal : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c')
    (hpos : ∀ i : I, 1 ≤ csz c i)
    (hr6 : ∀ D, Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) → ∀ v, rdeg M D v ≤ 6)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hrx : rdeg M A x = 6) (hacx : ac A x = 3) (htdx : td M x = 1)
    {p0 : Entry} (hp0A : p0 ∈ A) (hxp0 : x ∈ p0.1)
    (hrec0 : ∃ f : I, f ∉ used c A x ∧ ∃ w ∈ p0.1, w ≠ x ∧ f ∉ used c A w)
    (hnonrec : ∀ q ∈ A, x ∈ q.1 → q ≠ p0 → ∀ w ∈ q.1, w ≠ x → ∀ f : I, f ∉ used c A x → f ∈ used c A w)
    (hY5_ge2 : 2 ≤ (a1a0_Y5 M c A x p0).card) : False := by
  let E := remaining M A
  let Y := nb E x
  let W := (univ : B) \ insert x Y
  have hE2 : ∀ e ∈ E, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hYcard : Y.card = 6 := (nb_card hE2 x).trans hrx
  have hxY : x ∉ Y := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  have hxW : x ∉ W := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
  have hdisj_YW : Disjoint Y W := disjoint_left.mpr fun y hy hW => (mem_sdiff.mp hW).2 (mem_insert_of_mem hy)
  have hun_V : insert x Y ∪ W = univ := by
    ext v; simp only [W, mem_union, mem_sdiff, mem_univ, true_and]; exact ⟨fun _ => trivial, fun _ => Classical.em _⟩
  obtain ⟨ws, is, B1, B2, T0, f0, hws_inj, his_inj, hws_W, hWeq, husedx, hp0_eq,
      hf0x, hf0w0, hF0_w12, hAxw0, hAxw1, hAxw2, hT0_eq, hT0c, hnoP34,
      hB1c, hB2c, hB12_Wle, hw4_nB1⟩ :=
    a1a0_setup hL hM hc hpos hA hrx hacx htdx hp0A hxp0 hrec0 hnonrec
  let F4 : Finset I := a1a0_F4 M c A x p0
  let U3 : Finset I := {is 1, is 2, is 3}
  have hF4_c : F4.card = 4 := a1a0_F4_card hc hA hacx htdx hp0A hxp0
  have hdisj_FU : Disjoint F4 U3 := disjoint_left.mpr fun col hF hU => by
    unfold F4 a1a0_F4 at hF; rw [hp0_eq] at hF
    rcases mem_insert.mp hF with rfl | hF0
    · rw [mem_insert, mem_insert, mem_singleton] at hU
      rcases hU with h | h | h <;> exact his_inj.ne (by decide) h
    · exact (mem_sdiff.mp hF0).2 (by rw [husedx]; rw [mem_insert, mem_insert, mem_singleton] at hU; rcases hU with rfl | rfl | rfl <;> simp)
  have hFU_univ : F4 ∪ U3 = univ := by
    ext col; simp only [F4, a1a0_F4, U3, mem_union, mem_insert, mem_sdiff, mem_univ, true_and, mem_singleton, iff_true]
    rw [hp0_eq]
    by_cases h : col ∈ used c A x
    · rw [husedx] at h; rcases (show col = is 0 ∨ col = is 1 ∨ col = is 2 ∨ col = is 3 by simpa using h) with rfl | rfl | rfl | rfl
      exact Or.inl (Or.inl rfl); exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inl (Or.inr h)
  have hw0p0 : ws 0 ∈ p0.1 := by rw [hp0_eq]; simp
  have hw0x : ws 0 ≠ x := fun h => hxW (h ▸ hws_W 0)
  have hF4_Y : ∀ y ∈ Y, F4 ⊆ used c A y := fun y hy =>
    a1a0_F4_sub_Y hA hmin hp0A hxp0 hf0x hw0p0 hw0x hf0w0 hy
  have hT0_only_x : ∀ T : ↑(Triples M), x ∈ T.1 → T = T0 := fun T hxT => by
    obtain ⟨Z, hZ⟩ := card_eq_one.mp ((ti_card (M := M) x).trans htdx)
    have h1 : T ∈ ti (M := M) x := mem_filter.mpr ⟨mem_attach _ _, hxT⟩
    have h2 : T0 ∈ ti (M := M) x := mem_filter.mpr ⟨mem_attach _ _, by rw [hT0_eq]; simp⟩
    rw [hZ, mem_singleton] at h1 h2; exact h1.trans h2.symm
  have hB1_no_x : x ∉ B1.1 := fun hxB => his_inj.ne (by decide : (1 : Fin 4) ≠ 3) (hB1c.symm.trans (by rw [hT0_only_x B1 hxB, hT0c]))
  have hB2_no_x : x ∉ B2.1 := fun hxB => his_inj.ne (by decide : (2 : Fin 4) ≠ 3) (hB2c.symm.trans (by rw [hT0_only_x B2 hxB, hT0c]))
  have hqL1 : 1 ≤ (L.filter fun b => b.card = 4).card := by
    obtain ⟨Q, hQL, hQ4⟩ := QuadFrame.hasQuad hL; exact card_pos.mpr ⟨Q, mem_filter.mpr ⟨hQL, hQ4⟩⟩
  have hT_le_large : (Triples M).card ≤ (large L).card := card_le_card fun b hb =>
    mem_filter.mpr ⟨QuadCore.subset hM (mem_filter.mp hb).1, (mem_filter.mp hb).2⟩
  have hT13 : (Triples M).card ≤ 13 := by
    obtain ⟨Q, hQL, hQ4⟩ := QuadFrame.hasQuad hL
    have h30 : 2 * (large L).card + 3 * 1 ≤ 30 :=
      (Nat.add_le_add_left (Nat.mul_le_mul_left 3 (card_pos.mpr ⟨Q, mem_filter.mpr ⟨hQL, hQ4⟩⟩)) _).trans (QuadFrame.budget hL)
    omega
  have hpd72 : ∑ v : V, pd M v ≤ 72 := sum_pd_le_72 hL hM
  have hpd126 : (∑ v : V, pd M v) + 6 * (Triples M).card ≤ 126 := by have := sum_pd_add_6m_6q_le_132 hL hM; omega
  have hru100 : (∑ v : V, rdeg M A v) + (∑ v : V, (used c A v).card) ≤ 100 := sum_rdeg_add_used_le_100 hL hM hc hA
  have hru127 : (∑ v : V, rdeg M A v) + (∑ v : V, (used c A v).card) + 3 * (Triples M).card ≤ 127 := by
    have := sum_rdeg_add_used_le_132 hL hM hc hA; omega
  have hsp_even : (∑ v : V, pd M v) % 2 = 0 := by
    have h1 : ∑ v : V, pd M v = 2 * (Pairs M).card := by
      have hsum : ∑ v : V, pd M v = ∑ e ∈ Pairs M, e.card := by
        unfold pd PairDegree
        have (v : V) : ((Pairs M).filter fun e => v ∈ e).card = ∑ e ∈ Pairs M, if v ∈ e then 1 else 0 := by
          rw [card_eq_sum_ones, sum_filter]
        rw [sum_congr rfl (fun v _ => this v), sum_comm]
        refine sum_congr rfl fun e _ => ?_; rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext v; simp
      rw [hsum, sum_congr rfl (fun e he => pair2 he), sum_const, smul_eq_mul]; omega
    omega
  let m1 : Nat := b2n (decide (ws 0 ∈ B1.1)) + b2n (decide (ws 1 ∈ B1.1)) * 2 + b2n (decide (ws 2 ∈ B1.1)) * 4 +
    b2n (decide (ws 3 ∈ B1.1)) * 8 + b2n (decide (ws 4 ∈ B1.1)) * 16
  let m2 : Nat := b2n (decide (ws 0 ∈ B2.1)) + b2n (decide (ws 1 ∈ B2.1)) * 2 + b2n (decide (ws 2 ∈ B2.1)) * 4 +
    b2n (decide (ws 3 ∈ B2.1)) * 8 + b2n (decide (ws 4 ∈ B2.1)) * 16
  let ew : Nat := b2n (decide (({ws 0, ws 1} : B) ∈ E)) + b2n (decide (({ws 0, ws 2} : B) ∈ E)) * 2 +
    b2n (decide (({ws 0, ws 3} : B) ∈ E)) * 4 + b2n (decide (({ws 0, ws 4} : B) ∈ E)) * 8 +
    b2n (decide (({ws 1, ws 2} : B) ∈ E)) * 16 + b2n (decide (({ws 1, ws 3} : B) ∈ E)) * 32 +
    b2n (decide (({ws 1, ws 4} : B) ∈ E)) * 64 + b2n (decide (({ws 2, ws 3} : B) ∈ E)) * 128 +
    b2n (decide (({ws 2, ws 4} : B) ∈ E)) * 256
  let csz3 : Nat := min 2 (csz c (is 3))
  have hm1_mk := ny2_bit_mk5 (decide (ws 0 ∈ B1.1)) (decide (ws 1 ∈ B1.1)) (decide (ws 2 ∈ B1.1)) (decide (ws 3 ∈ B1.1)) (decide (ws 4 ∈ B1.1))
  have hm2_mk := ny2_bit_mk5 (decide (ws 0 ∈ B2.1)) (decide (ws 1 ∈ B2.1)) (decide (ws 2 ∈ B2.1)) (decide (ws 3 ∈ B2.1)) (decide (ws 4 ∈ B2.1))
  have hew_mk := ny2_bit_mk9 (decide (({ws 0, ws 1} : B) ∈ E)) (decide (({ws 0, ws 2} : B) ∈ E))
    (decide (({ws 0, ws 3} : B) ∈ E)) (decide (({ws 0, ws 4} : B) ∈ E))
    (decide (({ws 1, ws 2} : B) ∈ E)) (decide (({ws 1, ws 3} : B) ∈ E))
    (decide (({ws 1, ws 4} : B) ∈ E)) (decide (({ws 2, ws 3} : B) ∈ E)) (decide (({ws 2, ws 4} : B) ∈ E))
  have hm1_lt : m1 < 32 := hm1_mk.1
  have hm2_lt : m2 < 32 := hm2_mk.1
  have hew_lt : ew < 512 := hew_mk.1
  have hm1_b : ∀ k : Fin 5, bit m1 k.1 = decide (ws k ∈ B1.1) := fun k => by
    fin_cases k; exact hm1_mk.2.1; exact hm1_mk.2.2.1; exact hm1_mk.2.2.2.1; exact hm1_mk.2.2.2.2.1; exact hm1_mk.2.2.2.2.2
  have hm2_b : ∀ k : Fin 5, bit m2 k.1 = decide (ws k ∈ B2.1) := fun k => by
    fin_cases k; exact hm2_mk.2.1; exact hm2_mk.2.2.1; exact hm2_mk.2.2.2.1; exact hm2_mk.2.2.2.2.1; exact hm2_mk.2.2.2.2.2
  have hew_b : ∀ a b : Fin 5, a ≠ b → ¬((a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3)) →
      bit ew (ny2_edgeIdx a.1 b.1) = decide (({ws a, ws b} : B) ∈ E) := fun a b hab h34 => by
    fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl hab | (exfalso; exact h34 (by decide))
            | exact hew_mk.2.1 | exact hew_mk.2.2.1 | exact hew_mk.2.2.2.1 | exact hew_mk.2.2.2.2.1
            | exact hew_mk.2.2.2.2.2.1 | exact hew_mk.2.2.2.2.2.2.1 | exact hew_mk.2.2.2.2.2.2.2.1
            | exact hew_mk.2.2.2.2.2.2.2.2.1 | exact hew_mk.2.2.2.2.2.2.2.2.2
            | (rw [Finset.pair_comm]; first
                | exact hew_mk.2.1 | exact hew_mk.2.2.1 | exact hew_mk.2.2.2.1 | exact hew_mk.2.2.2.2.1
                | exact hew_mk.2.2.2.2.2.1 | exact hew_mk.2.2.2.2.2.2.1 | exact hew_mk.2.2.2.2.2.2.2.1
                | exact hew_mk.2.2.2.2.2.2.2.2.1 | exact hew_mk.2.2.2.2.2.2.2.2.2)
  have hcsz3_def : csz3 = min 2 (csz c (is 3)) := rfl
  clear_value m1 m2 ew csz3
  have hm1_pop : pop5 m1 = (B1.1 ∩ W).card := by
    have h1 : B1.1 ∩ W = W.filter (fun v => v ∈ B1.1) := by ext v; simp [and_comm]
    rw [h1, ny2_filter_W hws_inj hWeq]; unfold pop5
    have ht (k : Fin 5) : b2n (bit m1 k.1) = if ws k ∈ B1.1 then 1 else 0 := by rw [hm1_b k]; by_cases h : ws k ∈ B1.1 <;> simp [h, b2n]
    rw [show b2n (bit m1 0) = _ from ht 0, show b2n (bit m1 1) = _ from ht 1, show b2n (bit m1 2) = _ from ht 2,
        show b2n (bit m1 3) = _ from ht 3, show b2n (bit m1 4) = _ from ht 4]
  have hm2_pop : pop5 m2 = (B2.1 ∩ W).card := by
    have h1 : B2.1 ∩ W = W.filter (fun v => v ∈ B2.1) := by ext v; simp [and_comm]
    rw [h1, ny2_filter_W hws_inj hWeq]; unfold pop5
    have ht (k : Fin 5) : b2n (bit m2 k.1) = if ws k ∈ B2.1 then 1 else 0 := by rw [hm2_b k]; by_cases h : ws k ∈ B2.1 <;> simp [h, b2n]
    rw [show b2n (bit m2 0) = _ from ht 0, show b2n (bit m2 1) = _ from ht 1, show b2n (bit m2 2) = _ from ht 2,
        show b2n (bit m2 3) = _ from ht 3, show b2n (bit m2 4) = _ from ht 4]
  have hm1_b1 : bit m1 1 = false := by
    rw [show bit m1 1 = decide (ws 1 ∈ B1.1) from hm1_b 1, decide_eq_false_iff_not]; intro h; exact disjoint_left.mp ((hA.1 _ hAxw1).2 B1 hB1c) h (by simp)
  have hm2_b2 : bit m2 2 = false := by
    rw [show bit m2 2 = decide (ws 2 ∈ B2.1) from hm2_b 2, decide_eq_false_iff_not]; intro h; exact disjoint_left.mp ((hA.1 _ hAxw2).2 B2 hB2c) h (by simp)
  have hm1_b4 : bit m1 4 = false := by rw [show bit m1 4 = decide (ws 4 ∈ B1.1) from hm1_b 4, decide_eq_false_iff_not]; exact hw4_nB1
  have hm1_34 : pop5 (and5 m1 24) ≤ 1 := by
    have hd : pop5 (and5 m1 24) = b2n (bit m1 3) + b2n (bit m1 4) := by
      unfold pop5 and5
      have hb := ny2_bit_mk5 (bit m1 0 && bit 24 0) (bit m1 1 && bit 24 1) (bit m1 2 && bit 24 2) (bit m1 3 && bit 24 3) (bit m1 4 && bit 24 4)
      rw [hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2]
      have h24 : bit 24 0 = false ∧ bit 24 1 = false ∧ bit 24 2 = false ∧ bit 24 3 = true ∧ bit 24 4 = true := by decide
      rw [h24.1, h24.2.1, h24.2.2.1, h24.2.2.2.1, h24.2.2.2.2]; simp [b2n]
    rw [hd, hm1_b4]; cases bit m1 3 <;> decide
  have hm2_34 : pop5 (and5 m2 24) ≤ 1 := by
    have hd : pop5 (and5 m2 24) = b2n (bit m2 3) + b2n (bit m2 4) := by
      unfold pop5 and5
      have hb := ny2_bit_mk5 (bit m2 0 && bit 24 0) (bit m2 1 && bit 24 1) (bit m2 2 && bit 24 2) (bit m2 3 && bit 24 3) (bit m2 4 && bit 24 4)
      rw [hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2]
      have h24 : bit 24 0 = false ∧ bit 24 1 = false ∧ bit 24 2 = false ∧ bit 24 3 = true ∧ bit 24 4 = true := by decide
      rw [h24.1, h24.2.1, h24.2.2.1, h24.2.2.2.1, h24.2.2.2.2]; simp [b2n]
    rw [hd]; by_contra hgt
    have h3 : ws 3 ∈ B2.1 := decide_eq_true_eq.mp (hm2_b 3 ▸ (by cases h : bit m2 3 <;> cases h' : bit m2 4 <;> simp [h, h', b2n] at hgt ⊢))
    have h4 : ws 4 ∈ B2.1 := decide_eq_true_eq.mp (hm2_b 4 ▸ (by cases h : bit m2 3 <;> cases h' : bit m2 4 <;> simp [h, h', b2n] at hgt ⊢))
    have hne : B2.1 ≠ T0.1 := fun h => his_inj.ne (by decide) (hB2c.symm.trans ((congrArg c (Subtype.ext h)).trans hT0c))
    have hlin := QuadFrame.linear hL B2.1 (QuadCore.subset hM (mem_filter.mp B2.2).1) T0.1 (QuadCore.subset hM (mem_filter.mp T0.2).1) hne
    have hsub : ({ws 3, ws 4} : B) ⊆ B2.1 ∩ T0.1 :=
      insert_subset (mem_inter.mpr ⟨h3, by rw [hT0_eq]; simp⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h4, by rw [hT0_eq]; simp⟩))
    have := (card_le_card hsub).trans hlin; rw [card_pair (hws_inj.ne (by decide))] at this; omega
  have hm1_le4 : pop5 m1 ≤ 4 := by
    rw [hm1_pop]; exact (card_le_card inter_subset_left).trans (QuadFrame.maxSize hL B1.1 (QuadCore.subset hM (mem_filter.mp B1.2).1))
  have hm2_le4 : pop5 m2 ≤ 4 := by
    rw [hm2_pop]; exact (card_le_card inter_subset_left).trans (QuadFrame.maxSize hL B2.1 (QuadCore.subset hM (mem_filter.mp B2.2).1))
  have hm12_le1 : pop5 (and5 m1 m2) ≤ 1 := by
    have h1 : pop5 (and5 m1 m2) = (B1.1 ∩ B2.1 ∩ W).card := by
      have hsub : B1.1 ∩ B2.1 ∩ W = W.filter (fun v => v ∈ B1.1 ∧ v ∈ B2.1) := by ext v; simp only [mem_inter, mem_filter]; exact ⟨fun ⟨⟨h1, h2⟩, hW⟩ => ⟨hW, h1, h2⟩, fun ⟨hW, h1, h2⟩ => ⟨⟨h1, h2⟩, hW⟩⟩
      rw [hsub, ny2_filter_W hws_inj hWeq]
      have hd : pop5 (and5 m1 m2) = b2n (bit m1 0 && bit m2 0) + b2n (bit m1 1 && bit m2 1) +
          b2n (bit m1 2 && bit m2 2) + b2n (bit m1 3 && bit m2 3) + b2n (bit m1 4 && bit m2 4) := by
        unfold pop5 and5
        have hb := ny2_bit_mk5 (bit m1 0 && bit m2 0) (bit m1 1 && bit m2 1) (bit m1 2 && bit m2 2) (bit m1 3 && bit m2 3) (bit m1 4 && bit m2 4)
        rw [hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2]
      rw [hd]
      have ht (k : Fin 5) : b2n (bit m1 k.1 && bit m2 k.1) = if ws k ∈ B1.1 ∧ ws k ∈ B2.1 then 1 else 0 := by
        rw [hm1_b k, hm2_b k]; by_cases h1 : ws k ∈ B1.1 <;> by_cases h2 : ws k ∈ B2.1 <;> simp [h1, h2, b2n]
      rw [show b2n (bit m1 0 && bit m2 0) = if ws 0 ∈ B1.1 ∧ ws 0 ∈ B2.1 then 1 else 0 from ht 0,
          show b2n (bit m1 1 && bit m2 1) = if ws 1 ∈ B1.1 ∧ ws 1 ∈ B2.1 then 1 else 0 from ht 1,
          show b2n (bit m1 2 && bit m2 2) = if ws 2 ∈ B1.1 ∧ ws 2 ∈ B2.1 then 1 else 0 from ht 2,
          show b2n (bit m1 3 && bit m2 3) = if ws 3 ∈ B1.1 ∧ ws 3 ∈ B2.1 then 1 else 0 from ht 3,
          show b2n (bit m1 4 && bit m2 4) = if ws 4 ∈ B1.1 ∧ ws 4 ∈ B2.1 then 1 else 0 from ht 4]
    rw [h1]
    have hne : B1.1 ≠ B2.1 := fun h => his_inj.ne (by decide) (hB1c.symm.trans ((congrArg c (Subtype.ext h)).trans hB2c))
    exact (card_le_card inter_subset_left).trans (QuadFrame.linear hL B1.1 (QuadCore.subset hM (mem_filter.mp B1.2).1) B2.1 (QuadCore.subset hM (mem_filter.mp B2.2).1) hne)
  have hpair_false : checkPair m1 m2 = false :=
    Ny2DecideSound.canon_checkPair hS hDp hG1 hG2 hG3 hG4 hm1_lt hm2_lt hm1_b1 hm2_b2 hm1_34 hm2_34 hm1_le4 hm2_le4 hm12_le1 (by rw [hm1_pop, hm2_pop]; exact hB12_Wle) hm1_b4
  have hno34 : ({ws 3, ws 4} : B) ∉ E := fun h => hnoP34 (mem_sdiff.mp h).1
  have hdisj_forb : disj9 ew (or9 (maskToForb9 m1) (maskToForb9 m2)) = true :=
    ny2_disj9_of_triples hew_lt hm1_lt hm2_lt
      (fun a b hab h34 ha hb => by
        rw [hew_b a b hab h34, decide_eq_false_iff_not]; intro he
        exact E19H4Absorb7Pd9.lin_disj_pair_triple hL hM (hws_inj.ne hab) (decide_eq_true_eq.mp (hm1_b a ▸ ha)) (decide_eq_true_eq.mp (hm1_b b ▸ hb)) (mem_sdiff.mp he).1)
      (fun a b hab h34 ha hb => by
        rw [hew_b a b hab h34, decide_eq_false_iff_not]; intro he
        exact E19H4Absorb7Pd9.lin_disj_pair_triple hL hM (hws_inj.ne hab) (decide_eq_true_eq.mp (hm2_b a ▸ ha)) (decide_eq_true_eq.mp (hm2_b b ▸ hb)) (mem_sdiff.mp he).1)
  have hdegW : ∀ k : Fin 5, degW ew k.1 = (nb E (ws k) ∩ W).card := ny2_degW_eq hws_inj hWeq hno34 hew_b
  have hcsz3_12 : csz3 = 1 ∨ csz3 = 2 := by have := hpos (is 3); omega
  have hew_false : checkEw m1 m2 csz3 ew = false :=
    Ny2DecideSound.checkEwTree_false_of_pair hS hpair_false hcsz3_12 hew_lt hdisj_forb
  have hvW := fun k : Fin 5 => ny2_vertex_W hS hL hM hc hno6 hbal hA hmin hr6 hrx hacx htdx hp0A hxp0
    hws_inj his_inj hf0x hf0w0 hp0_eq hF0_w12 hAxw0 hAxw1 hAxw2 hT0_eq hT0c hB1c hB2c
    rfl hYcard hWeq hdisj_YW hxW hun_V rfl hF4_c rfl hdisj_FU hFU_univ
    hm1_lt hm2_lt hm1_b hm2_b hm1_pop hm2_pop hB1_no_x hB2_no_x hcsz3_def hdegW k
  choose oV uV hV using hvW
  let o0 := oV 0; let o1 := oV 1; let o2 := oV 2; let o3 := oV 3; let o4 := oV 4
  let u0 := uV 0; let u1 := uV 1; let u2 := uV 2; let u3 := uV 3; let u4 := uV 4
  have huV_lt : ∀ k : Fin 5, (UOpt.u (uV k)) < 8 := fun k => by rw [(hV k).2.2.2.2.2.2.2.2.1]; exact (ny2_bit_mk3 _ _ _).1
  have huV_bits : ∀ (k : Fin 5) (j : Fin 3), bit (UOpt.u (uV k)) j.1 = decide (is ⟨j.1 + 1, by omega⟩ ∈ used c A (ws k)) := fun k j => by
    rw [(hV k).2.2.2.2.2.2.2.2.1]
    have hm := ny2_bit_mk3 (decide (is 1 ∈ used c A (ws k))) (decide (is 2 ∈ used c A (ws k))) (decide (is 3 ∈ used c A (ws k)))
    fin_cases j; exact hm.2.1; exact hm.2.2.1; exact hm.2.2.2
  have hF4_no_xY : ∀ q ∈ A, q.2 ∈ F4 → x ∈ q.1 → ∀ y ∈ Y, y ∉ q.1 := fun q hqA hqF4 hxq y hyY hyq => by
    have hq_is0 : q.2 = is 0 := by
      have hux : q.2 ∈ used c A x := mem_union_right _ (mem_pc.mpr ⟨q, hqA, hxq, rfl⟩)
      unfold F4 a1a0_F4 at hqF4; rw [hp0_eq] at hqF4
      rcases mem_insert.mp hqF4 with h | h
      · exact h
      · exact absurd hux (mem_sdiff.mp h).2
    have hqp : q = p0 := by
      by_contra hne
      exact disjoint_left.mp ((hA.2 q hqA p0 hp0A hne).2 (by rw [hp0_eq]; exact hq_is0)) hxq hxp0
    rw [hqp, hp0_eq] at hyq
    rcases (show y = x ∨ y = ws 0 by simpa using hyq) with rfl | rfl
    · exact hxY hyY
    · exact disjoint_left.mp hdisj_YW hyY (hws_W 0)
  have hsub3_or7 : ∀ a b a' b' : Nat, a < 8 → b < 8 →
      sub3 a a' = true → sub3 b b' = true → or3 a b = 7 → or3 a' b' = 7 := by
    intro a b a' b' ha hb hsa hsb hor
    have hmod_bit : ∀ x : Nat, bit x 0 = bit (x % 8) 0 ∧ bit x 1 = bit (x % 8) 1 ∧ bit x 2 = bit (x % 8) 2 := fun x => by
      simp only [bit, pow2]; refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> omega
    have hsub_mod : ∀ x y : Nat, sub3 x y = sub3 x (y % 8) := fun x y => by
      unfold sub3; rw [(hmod_bit y).1, (hmod_bit y).2.1, (hmod_bit y).2.2]
    have hor_mod : ∀ x y : Nat, or3 x y = or3 (x % 8) (y % 8) := fun x y => by
      unfold or3; rw [(hmod_bit x).1, (hmod_bit x).2.1, (hmod_bit x).2.2, (hmod_bit y).1, (hmod_bit y).2.1, (hmod_bit y).2.2]
    rw [hsub_mod] at hsa hsb; rw [hor_mod]
    have hbit7 : ∀ b0 b1 b2 : Bool, b2n b0 + b2n b1 * 2 + b2n b2 * 4 = 7 ↔ b0 = true ∧ b1 = true ∧ b2 = true := by
      intro b0 b1 b2; cases b0 <;> cases b1 <;> cases b2 <;> decide
    have hstep : ∀ u u' v v' : Bool, (!u || u') = true → (!v || v') = true → (u || v) = true → (u' || v') = true := by
      intro u u' v v'; cases u <;> cases u' <;> cases v <;> cases v' <;> decide
    unfold sub3 at hsa hsb; unfold or3 at hor ⊢
    simp only [Bool.and_eq_true] at hsa hsb
    rw [hbit7] at hor ⊢
    exact ⟨hstep _ _ _ _ hsa.1.1 hsb.1.1 hor.1, hstep _ _ _ _ hsa.1.2 hsb.1.2 hor.2.1, hstep _ _ _ _ hsa.2 hsb.2 hor.2.2⟩
  have hedge_compat : ∀ (a b : Fin 5) (hab : a ≠ b) (h34 : ¬((a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3))),
      let ei := ny2_edgeIdx a.1 b.1
      (!bit ew ei || (or3 (EOpt.uOr (oV a)) (EOpt.uOr (oV b)) == 7 && Nat.ble 7 ((EOpt.maxUh (oV a)) + (EOpt.maxUh (oV b))) && Nat.ble 14 ((EOpt.maxPt (oV a)) + (EOpt.maxPt (oV b))))) = true ∧
      (!bit ew ei || (or3 (UOpt.u (uV a)) (UOpt.u (uV b)) == 7 && Nat.ble (7 + pop3 (and3 (UOpt.u (uV a)) (UOpt.u (uV b)))) ((UOpt.uh (uV a)) + (UOpt.uh (uV b))) && Nat.ble 14 ((UOpt.pt (uV a)) + (UOpt.pt (uV b))))) = true := by
    intro a b hab h34 ei
    by_cases hbe : bit ew ei = false
    · simp [hbe]
    · have hbt : bit ew ei = true := by cases h : bit ew ei; exact absurd h hbe; rfl
      have he : ({ws a, ws b} : B) ∈ remaining M A := decide_eq_true_eq.mp ((hew_b a b hab h34).symm.trans hbt)
      have hed := ny2_edge_W hM hA hmin his_inj he (huV_lt a) (huV_lt b) (huV_bits a) (huV_bits b)
      have ha_agg := (hV a).2.2.1; have hb_agg := (hV b).2.2.1
      have ha_uh := (hV a).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hb_uh := (hV b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have ha_pt := (hV a).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hb_pt := (hV b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hor_o : or3 (EOpt.uOr (oV a)) (EOpt.uOr (oV b)) = 7 := hsub3_or7 _ _ _ _ (huV_lt a) (huV_lt b) ha_agg.2.2.2.2.2.2.2.2.2.2 hb_agg.2.2.2.2.2.2.2.2.2.2 hed.1
      have h7u : 7 + pop3 (and3 (UOpt.u (uV a)) (UOpt.u (uV b))) ≤ (UOpt.uh (uV a)) + (UOpt.uh (uV b)) := by omega
      have h7o : 7 ≤ (EOpt.maxUh (oV a)) + (EOpt.maxUh (oV b)) := by have := ha_agg.2.2.2.2.2.2.2.2.1; have := hb_agg.2.2.2.2.2.2.2.2.1; omega
      have h14u : 14 ≤ (UOpt.pt (uV a)) + (UOpt.pt (uV b)) := by omega
      have h14o : 14 ≤ (EOpt.maxPt (oV a)) + (EOpt.maxPt (oV b)) := by have := ha_agg.2.2.2.2.2.2.2.1; have := hb_agg.2.2.2.2.2.2.2.1; omega
      refine ⟨by simp only [hbt, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq]; exact ⟨⟨hor_o, h7o⟩, h14o⟩,
              by simp only [hbt, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq]; exact ⟨⟨hed.1, h7u⟩, h14u⟩⟩
  -- Abbreviations for ex0, ex1, t1m, t2m, c2B
  let ex0 := b2n (Nat.ble 2 (csz c (is 1)))
  let ex1 := b2n (Nat.ble 2 (csz c (is 2)))
  have hex0_01 : ex0 = 0 ∨ ex0 = 1 := by dsimp only [ex0, b2n]; split_ifs <;> simp
  have hex1_01 : ex1 = 0 ∨ ex1 = 1 := by dsimp only [ex1, b2n]; split_ifs <;> simp
  have hex0_eq1 : ex0 = 0 → csz c (is 1) = 1 := fun h => by
    dsimp only [ex0, b2n] at h; have hp := hpos (is 1)
    by_cases h2 : 2 ≤ csz c (is 1)
    · rw [if_pos (Nat.ble_eq.mpr h2)] at h; omega
    · omega
  have hex1_eq1 : ex1 = 0 → csz c (is 2) = 1 := fun h => by
    dsimp only [ex1, b2n] at h; have hp := hpos (is 2)
    by_cases h2 : 2 ≤ csz c (is 2)
    · rw [if_pos (Nat.ble_eq.mpr h2)] at h; omega
    · omega
  let t1m := 3 - pop5 m1
  let t2m := 3 - pop5 m2
  let c2B := c2 t1m + c2 t2m
  have hB1Y_c : t1m ≤ (B1.1 ∩ Y).card ∧ (B1.1 ∩ Y).card ≤ t1m + 1 := by
    have hdisj_BW : Disjoint (B1.1 ∩ Y) (B1.1 ∩ W) := Disjoint.mono inter_subset_right inter_subset_right hdisj_YW
    have hun_B : B1.1 ∩ Y ∪ B1.1 ∩ W = B1.1 := by
      ext v; simp only [mem_union, mem_inter]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hv
        rcases mem_union.mp (hun_V ▸ mem_univ v) with h1 | h2
        · rcases mem_insert.mp h1 with rfl | hY
          · exact absurd hv hB1_no_x
          · exact Or.inl ⟨hv, hY⟩
        · exact Or.inr ⟨hv, h2⟩
    have hc3 : 3 ≤ B1.1.card := (mem_filter.mp B1.2).2
    have hc4 : B1.1.card ≤ 4 := QuadFrame.maxSize hL B1.1 (QuadCore.subset hM (mem_filter.mp B1.2).1)
    have hcu := card_union_of_disjoint hdisj_BW; rw [hun_B, ← hm1_pop] at hcu; dsimp only [t1m]; omega
  have hB2Y_c : t2m ≤ (B2.1 ∩ Y).card ∧ (B2.1 ∩ Y).card ≤ t2m + 1 := by
    have hdisj_BW : Disjoint (B2.1 ∩ Y) (B2.1 ∩ W) := Disjoint.mono inter_subset_right inter_subset_right hdisj_YW
    have hun_B : B2.1 ∩ Y ∪ B2.1 ∩ W = B2.1 := by
      ext v; simp only [mem_union, mem_inter]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hv
        rcases mem_union.mp (hun_V ▸ mem_univ v) with h1 | h2
        · rcases mem_insert.mp h1 with rfl | hY
          · exact absurd hv hB2_no_x
          · exact Or.inl ⟨hv, hY⟩
        · exact Or.inr ⟨hv, h2⟩
    have hc3 : 3 ≤ B2.1.card := (mem_filter.mp B2.2).2
    have hc4 : B2.1.card ≤ 4 := QuadFrame.maxSize hL B2.1 (QuadCore.subset hM (mem_filter.mp B2.2).1)
    have hcu := card_union_of_disjoint hdisj_BW; rw [hun_B, ← hm2_pop] at hcu; dsimp only [t2m]; omega
  have ht1m_le3 : t1m ≤ 3 := by dsimp only [t1m]; omega
  have ht2m_le3 : t2m ≤ 3 := by dsimp only [t2m]; omega
  have hc2B_le6 : c2B ≤ 6 := by
    dsimp only [c2B]; generalize ht1 : t1m = a at ht1m_le3 ⊢; generalize ht2 : t2m = b at ht2m_le3 ⊢
    interval_cases a <;> interval_cases b <;> decide
  -- Y5 accounting (p1)
  have hY5_acc := ny2_Y5_accounting hL hM hc hA hmin hrx hacx htdx hp0A hxp0 hws_inj his_inj hf0x hf0w0 hp0_eq
    rfl hYcard hWeq hdisj_YW hxY hxW hun_V rfl rfl hdisj_FU hFU_univ hB1c hB2c hT0c hB1Y_c.1 hB2Y_c.1
  let Y5 := a1a0_Y5 M c A x p0
  let Yrem := Y \ Y5
  let Y5_0 := Y5.filter fun y => is 1 ∉ used c A y ∧ is 2 ∉ used c A y ∧ is 3 ∉ used c A y
  let Y5_1 := Y5.filter fun y => is 1 ∈ used c A y
  let Y5_2 := Y5.filter fun y => is 2 ∈ used c A y
  let Y5_3 := Y5.filter fun y => is 3 ∈ used c A y
  let AY_F4 := A.filter fun q => q.2 ∈ F4 ∧ q.1 ⊆ Y
  let nY5 := Y5.card; let yRem := 6 - nY5
  let kE0 := Y5_1.card; let kE1 := Y5_2.card; let kE2 := Y5_3.card; let n0 := Y5_0.card
  let kE := kE0 + kE1 + kE2
  let eAY := AY_F4.card
  have hY5_sub : Y5 ⊆ Y := hY5_acc.1
  have hnY5_le6 : nY5 ≤ 6 := hY5_acc.2.1
  have hYrem_c : Yrem.card = yRem := hY5_acc.2.2.1
  have hY5_part : kE0 + kE1 + kE2 + n0 = nY5 := hY5_acc.2.2.2.1
  have hkE0_lo_t1 : t1m - yRem ≤ kE0 := by rw [← hYrem_c]; exact hY5_acc.2.2.2.2.1
  have hkE1_lo_t2 : t2m - yRem ≤ kE1 := by rw [← hYrem_c]; exact hY5_acc.2.2.2.2.2.1
  have heAY_lo : (nY5 + 1) / 2 ≤ eAY := hY5_acc.2.2.2.2.2.2.1
  have heAY_hi : eAY ≤ c2 nY5 - c2 (t1m - yRem) - c2 (t2m - yRem) := by rw [← hYrem_c]; exact hY5_acc.2.2.2.2.2.2.2.1
  have hY5_deg4 : ∀ y ∈ Y5, 4 ≤ (nb (remaining M A) y ∩ W).card + (nb (remaining M A) y ∩ Yrem).card := hY5_acc.2.2.2.2.2.2.2.2.2
  have hnY5_ge2 : 2 ≤ nY5 := hY5_ge2
  have heAY_ge1 : 1 ≤ eAY := by omega
  have heAY_le15 : eAY ≤ 15 := by have : c2 nY5 ≤ 15 := by unfold c2; rcases (show nY5 = 0 ∨ nY5 = 1 ∨ nY5 = 2 ∨ nY5 = 3 ∨ nY5 = 4 ∨ nY5 = 5 ∨ nY5 = 6 by omega) with h | h | h | h | h | h | h <;> rw [h] <;> decide
                                  omega
  -- Per-vertex Y5 properties & Y5_tc
  have hy5p : ∀ y ∈ Y5, 5 ≤ rdeg M A y ∧ (used c A y ∩ U3).card ≤ 1 ∧ 2 ≤ ac A y ∧ 7 ≤ pd M y := fun y hy => by
    have hp := a1a0_y5_props hM hc hA hmin hrx hacx htdx hp0A hxp0 hf0x hw0p0 hw0x hf0w0 hy
    have hsd : used c A y \ a1a0_F4 M c A x p0 = used c A y ∩ U3 := by
      ext col; simp only [mem_sdiff, mem_inter]
      have hu := mem_union.mp (hFU_univ ▸ mem_univ col)
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hu.resolve_left h2⟩, fun ⟨h1, h2⟩ => ⟨h1, fun hf => disjoint_left.mp hdisj_FU hf h2⟩⟩
    rw [hsd] at hp; exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩
  have hY5_123_disj : Disjoint Y5_1 Y5_2 ∧ Disjoint Y5_1 Y5_3 ∧ Disjoint Y5_2 Y5_3 := by
    have hd : ∀ (a b : Fin 3), a ≠ b → Disjoint (Y5.filter fun y => is ⟨a.1 + 1, by omega⟩ ∈ used c A y)
        (Y5.filter fun y => is ⟨b.1 + 1, by omega⟩ ∈ used c A y) := fun a b hab =>
      disjoint_left.mpr fun y h1 h2 => by
        have hsub : ({is ⟨a.1 + 1, by omega⟩, is ⟨b.1 + 1, by omega⟩} : Finset I) ⊆ used c A y ∩ U3 := fun col hcol => by
          rw [mem_inter]; rcases mem_insert.mp hcol with rfl | hcol'
          · exact ⟨(mem_filter.mp h1).2, by fin_cases a <;> simp [U3]⟩
          · rw [mem_singleton.mp hcol']; exact ⟨(mem_filter.mp h2).2, by fin_cases b <;> simp [U3]⟩
        have hc2 := card_le_card hsub
        rw [card_pair (his_inj.ne (by intro heq; exact hab (Fin.ext (by have := congrArg Fin.val heq; simp at this; omega))))] at hc2
        have := (hy5p y (mem_filter.mp h1).1).2.1; omega
    exact ⟨hd 0 1 (by decide), hd 0 2 (by decide), hd 1 2 (by decide)⟩
  have hAY_sub_Y5 : ∀ q ∈ AY_F4, q.1 ⊆ Y5 := fun q hq => by
    obtain ⟨hqA, hqF4, hqY⟩ := mem_filter.mp hq
    intro v hv; exact mem_filter.mpr ⟨hqY hv, q, mem_filter.mpr ⟨hqA, hqF4, hqY⟩, hv⟩
  let Y5_tc := (Y5_1 ∪ Y5_2 ∪ Y5_3).filter fun y => ∃ T : ↑(Triples M), c T ∈ U3 ∧ y ∈ T.1
  let kETc := Y5_tc.card
  let kEPc := kE - kETc
  have hY5tc_sub_U : Y5_tc ⊆ Y5_1 ∪ Y5_2 ∪ Y5_3 := filter_subset _ _
  have hY5_U_sub : Y5_1 ∪ Y5_2 ∪ Y5_3 ⊆ Y5 := union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have hY5_U_card : (Y5_1 ∪ Y5_2 ∪ Y5_3).card = kE := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hY5_123_disj.2.1, hY5_123_disj.2.2⟩), card_union_of_disjoint hY5_123_disj.1]
  have hkETc_le_kE : kETc ≤ kE := by rw [← hY5_U_card]; exact card_le_card hY5tc_sub_U
  have hY5tc_props : ∀ y ∈ Y5_tc, td M y = 1 ∧ (∀ T : ↑(Triples M), c T ∈ F4 → y ∉ T.1) ∧
      (A.filter fun q => q.2 ∈ F4 ∧ y ∈ q.1).card = 4 := fun y hy => by
    obtain ⟨hyU, T, hTU3, hyT⟩ := mem_filter.mp hy
    have hy5 : y ∈ Y5 := hY5_U_sub hyU
    have hp := hy5p y hy5
    have hF4y := hF4_Y y (hY5_sub hy5)
    have hU3_1 : 1 ≤ (used c A y ∩ U3).card := card_pos.mpr (by
      rcases mem_union.mp hyU with h12 | h3
      · rcases mem_union.mp h12 with h1 | h2
        · exact ⟨is 1, mem_inter.mpr ⟨(mem_filter.mp h1).2, by simp [U3]⟩⟩
        · exact ⟨is 2, mem_inter.mpr ⟨(mem_filter.mp h2).2, by simp [U3]⟩⟩
      · exact ⟨is 3, mem_inter.mpr ⟨(mem_filter.mp h3).2, by simp [U3]⟩⟩)
    have hu5 : 5 ≤ (used c A y).card := by
      have := card_le_card (union_subset hF4y (inter_subset_left (s₂ := U3)))
      rw [card_union_of_disjoint (Disjoint.mono_right inter_subset_right hdisj_FU), hF4_c] at this; omega
    have htd_ge1 : 1 ≤ td M y := by rw [← ti_card]; exact card_pos.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, hyT⟩⟩
    have hdb := d_bound hM y; have huc := used_card hc hA y; have hsp := residual_split hA y
    have htd1 : td M y = 1 := by omega
    have hac4 : ac A y = 4 := by omega
    have hT_uniq : ∀ T' : ↑(Triples M), y ∈ T'.1 → T' = T := fun T' hyT' => by
      obtain ⟨Z, hZ⟩ := card_eq_one.mp ((ti_card (M := M) y).trans htd1)
      have h1 : T' ∈ ti (M := M) y := mem_filter.mpr ⟨mem_attach _ _, hyT'⟩
      have h2 : T ∈ ti (M := M) y := mem_filter.mpr ⟨mem_attach _ _, hyT⟩
      rw [hZ, mem_singleton] at h1 h2; exact h1.trans h2.symm
    have hnoF4 : ∀ T' : ↑(Triples M), c T' ∈ F4 → y ∉ T'.1 := fun T' hF hyT' =>
      disjoint_left.mp hdisj_FU hF ((hT_uniq T' hyT') ▸ hTU3)
    have hAF4_c : (A.filter fun q => q.2 ∈ F4 ∧ y ∈ q.1).card = 4 := by
      have hsub : A.filter (fun q => q.2 ∈ F4 ∧ y ∈ q.1) ⊆ ai A y := fun q hq =>
        mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.2⟩
      have hle4 : (A.filter fun q => q.2 ∈ F4 ∧ y ∈ q.1).card ≤ 4 :=
        (card_le_card hsub).trans hac4.le
      have hF4_img : F4 ⊆ (A.filter fun q => q.2 ∈ F4 ∧ y ∈ q.1).image Prod.snd := fun f hf => by
        rcases mem_union.mp (hF4y hf) with htc | hpc
        · obtain ⟨T', hyT', hT'c⟩ := mem_tc.mp htc; exact absurd hyT' (hnoF4 T' (hT'c.symm ▸ hf))
        · obtain ⟨q, hqA, hyq, hqc⟩ := mem_pc.mp hpc
          exact mem_image.mpr ⟨q, mem_filter.mpr ⟨hqA, hqc.symm ▸ hf, hyq⟩, hqc⟩
      have hge4 : 4 ≤ (A.filter fun q => q.2 ∈ F4 ∧ y ∈ q.1).card :=
        by rw [← hF4_c]; exact (card_le_card hF4_img).trans card_image_le
      omega
    exact ⟨htd1, hnoF4, hAF4_c⟩
  -- Call ny2_F4_triples (p3b)
  have hF4T := ny2_F4_triples hS hDp hL hM hc hbal hpos hA hrx hacx htdx hp0A hxp0 hws_inj his_inj
    hf0x hf0w0 hp0_eq hT0_eq hT0c rfl hYcard hWeq hdisj_YW hxY hxW hun_V rfl hF4_c rfl hdisj_FU hFU_univ
    hF4_Y hcsz3_def (hY5tc_sub_U.trans (hY5_U_sub.trans hY5_sub)) (fun y hy => (hY5tc_props y hy).2.1)
  let R0S := (Triples M).attach.filter fun T => c T ∈ F4
  let P := (EOpt.p o0) + (EOpt.p o1) + (EOpt.p o2) + (EOpt.p o3) + (EOpt.p o4)
  let eRYW_p := (EOpt.nw o0) + (EOpt.nw o1) + (EOpt.nw o2) + (EOpt.nw o3) + (EOpt.nw o4)
  have hP_eq : P = ∑ k : Fin 5, (A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card := by
    rw [Fin.sum_univ_five]; dsimp only [P, o0, o1, o2, o3, o4]
    rw [(hV 0).2.2.2.1, (hV 1).2.2.2.1, (hV 2).2.2.2.1, (hV 3).2.2.2.1, (hV 4).2.2.2.1]
  have hP2e_le24 : P + 2 * eAY ≤ 24 := hP_eq ▸ hF4T.1
  have hR0S_ge4 : 4 ≤ R0S.card := hF4T.2.1
  have hR0S_le_mc : R0S.card ≤ 4 * (csz3 + 1) := hF4T.2.2.1
  let c3Ex_act := csz c (is 3) - 1
  have hc3Ex_le3 : c3Ex_act ≤ 3 := hF4T.2.2.2.1
  have hTri_ge : R0S.card + 3 + ex0 + ex1 + c3Ex_act ≤ (Triples M).card := hF4T.2.2.2.2.1
  have htotY_eq : ∑ T ∈ R0S, (T.1 ∩ Y).card = 24 - P - 2 * eAY := hP_eq ▸ hF4T.2.2.2.2.2.1
  have hP_le16 : P ≤ 16 := by
    rw [hP_eq]
    let QWY_all := A.filter fun q => q.2 ∈ F4 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty
    have hP_eq_all : ∑ k : Fin 5, (A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card = QWY_all.card := by
      have hW_part : ∀ q ∈ QWY_all, (q.1 ∩ W).card = 1 := fun q hq => by
        obtain ⟨hqA, _, ⟨w, hw⟩, ⟨y, hy⟩⟩ := mem_filter.mp hq
        have hwy : w ≠ y := fun h => disjoint_left.mp hdisj_YW (mem_inter.mp hy).2 (h ▸ (mem_inter.mp hw).2)
        obtain ⟨z, _, hqeq⟩ := ends (pair2 (hA.1 q hqA).1) (mem_inter.mp hw).1
        have hyz : y = z := (show y = w ∨ y = z by simpa [hqeq] using (mem_inter.mp hy).1).resolve_left hwy.symm
        have heq : q.1 ∩ W = {w} := by
          ext u; simp only [mem_inter, mem_singleton, hqeq, hyz, mem_insert]
          exact ⟨by rintro ⟨rfl | rfl, huW⟩; rfl; exact (disjoint_left.mp hdisj_YW (mem_inter.mp hy).2 (hyz ▸ huW)).elim,
                 by rintro rfl; exact ⟨Or.inl rfl, (mem_inter.mp hw).2⟩⟩
        rw [heq, card_singleton]
      have h1 : ∑ k : Fin 5, (A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card =
          ∑ k : Fin 5, (QWY_all.filter fun q => ws k ∈ q.1).card := sum_congr rfl fun k _ => by
        congr 1; ext q; simp only [QWY_all, mem_filter]
        exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, ⟨ws k, mem_inter.mpr ⟨h3, hws_W k⟩⟩, h4⟩, h3⟩, fun ⟨⟨h1, h2, _, h4⟩, h3⟩ => ⟨h1, h2, h3, h4⟩⟩
      rw [h1, show (∑ k : Fin 5, (QWY_all.filter fun q => ws k ∈ q.1).card) = ∑ w ∈ W, (QWY_all.filter fun q => w ∈ q.1).card by
        dsimp only [W]; rw [hWeq, Fin.sum_univ_five, sum_insert (by simp [hws_inj.ne]), sum_insert (by simp [hws_inj.ne]), sum_insert (by simp [hws_inj.ne]), sum_pair (hws_inj.ne (by decide))]; ring,
        ← sum_inter_incidence QWY_all Prod.fst W]
      calc ∑ q ∈ QWY_all, (q.1 ∩ W).card = ∑ _q ∈ QWY_all, 1 := sum_congr rfl hW_part
        _ = QWY_all.card := by simp
    rw [hP_eq_all]
    have hfib : QWY_all.card = ∑ f ∈ F4, (QWY_all.filter fun q => q.2 = f).card := by
      rw [← card_biUnion]
      · congr 1; ext q; simp only [mem_biUnion, mem_filter]; exact ⟨fun hq => ⟨q.2, (mem_filter.mp hq).2.1, hq, rfl⟩, fun ⟨_, _, hq, _⟩ => hq⟩
      · intro f1 _ f2 _ hne; exact disjoint_left.mpr fun q h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [hfib]
    calc ∑ f ∈ F4, (QWY_all.filter fun q => q.2 = f).card ≤ ∑ _f ∈ F4, 4 := sum_le_sum fun f hf => by
          let Qf := QWY_all.filter fun q => q.2 = f
          obtain ⟨T, hTm⟩ := card_pos.mp (hpos f)
          have hTc : c T = f := (mem_filter.mp hTm).2
          have hT3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2
          have hTnoX : x ∉ T.1 := fun hxT => by
            have := hT0_only_x T hxT; subst this
            exact disjoint_left.mp hdisj_FU hf (by rw [← hTc, hT0c]; dsimp only [U3]; simp)
          have hQnoX : ∀ q ∈ Qf, x ∉ q.1 := fun q hq hxq => by
            obtain ⟨hqWY, _⟩ := mem_filter.mp hq; obtain ⟨hqA, _, ⟨w, hw⟩, ⟨y, hy⟩⟩ := mem_filter.mp hqWY
            obtain ⟨z, _, hqeq⟩ := ends (pair2 (hA.1 q hqA).1) hxq
            have h1 : w = z := (show w = x ∨ w = z by simpa [hqeq] using (mem_inter.mp hw).1).resolve_left (fun h => hxW (h ▸ (mem_inter.mp hw).2))
            have h2 : y = z := (show y = x ∨ y = z by simpa [hqeq] using (mem_inter.mp hy).1).resolve_left (fun h => hxY (h ▸ (mem_inter.mp hy).2))
            exact disjoint_left.mp hdisj_YW (mem_inter.mp hy).2 (h2 ▸ h1 ▸ (mem_inter.mp hw).2)
          have hUQ : (Qf.biUnion fun q => q.1).card = 2 * Qf.card := by
            rw [card_biUnion]
            · calc ∑ q ∈ Qf, q.1.card = ∑ _q ∈ Qf, 2 := sum_congr rfl fun q hq => pair2 (hA.1 q (mem_filter.mp (mem_filter.mp hq).1).1).1
                _ = 2 * Qf.card := by simp [mul_comm]
            · intro q1 h1 q2 h2 hne; exact (hA.2 q1 (mem_filter.mp (mem_filter.mp h1).1).1 q2 (mem_filter.mp (mem_filter.mp h2).1).1 hne).2 ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
          have hdQT : Disjoint (Qf.biUnion fun q => q.1) T.1 := disjoint_left.mpr fun v hv1 hv2 => by
            obtain ⟨q, hq, hvq⟩ := mem_biUnion.mp hv1
            exact disjoint_left.mp ((hA.1 q (mem_filter.mp (mem_filter.mp hq).1).1).2 T (hTc.trans (mem_filter.mp hq).2.symm)) hv2 hvq
          have hsub : (Qf.biUnion fun q => q.1) ∪ T.1 ⊆ univ.erase x := fun v hv => mem_erase.mpr ⟨by
            rcases mem_union.mp hv with h1 | h2
            · obtain ⟨q, hq, hvq⟩ := mem_biUnion.mp h1; exact fun h => hQnoX q hq (h ▸ hvq)
            · exact fun h => hTnoX (h ▸ h2), mem_univ v⟩
          have hle := card_le_card hsub
          rw [card_union_of_disjoint hdQT, hUQ, card_erase_of_mem (mem_univ x), show (univ : Finset V).card = 12 from by decide] at hle; change Qf.card ≤ 4; omega
      _ = 16 := by rw [sum_const, smul_eq_mul, hF4_c]
  -- csz3 = 1 gives pd(ws 3) + pd(ws 4) <= 6!
  have hcsz3_pd6 : csz3 = 1 → pd M (ws 3) + pd M (ws 4) ≤ 6 := fun h1 => by
    have hc1 : csz c (is 3) = 1 := by
      have hp := hpos (is 3)
      have hle : csz c (is 3) ≤ 1 := Nat.le_of_not_lt fun hlt => by
        have hm2 : min 2 (csz c (is 3)) = 2 := min_eq_left hlt
        rw [hcsz3_def, hm2] at h1; exact absurd h1 (by decide)
      exact Nat.le_antisymm hle hp
    have hne_hit : ∀ f : I, f ≠ is 3 → ∃ T : ↑(Triples M), c T = f ∧ (ws 3 ∈ T.1 ∨ ws 4 ∈ T.1) := fun f hf => by
      by_contra hnone; push_neg at hnone
      have hdisj : ∀ T : ↑(Triples M), c T = f → Disjoint T0.1 T.1 := fun T hTf =>
        disjoint_left.mpr fun v hv0 hvT => by
          rw [hT0_eq] at hv0
          rcases (show v = x ∨ v = ws 3 ∨ v = ws 4 by simpa using hv0) with rfl | rfl | rfl
          · exact hf (hTf.symm.trans ((hT0_only_x T hvT) ▸ hT0c))
          · exact (hnone T hTf).1 hvT
          · exact (hnone T hTf).2 hvT
      let c' : Paint M 7 := fun T => if T = T0 then f else c T
      have hc' : Proper c' := fun T1 T2 hne hov hce => by
        dsimp only [c'] at hce
        split_ifs at hce with h1' h2' h2'
        · exact hne (h1'.trans h2'.symm)
        · subst h1'; obtain ⟨v, hv⟩ := hov; exact disjoint_left.mp (hdisj T2 hce.symm) (mem_inter.mp hv).1 (mem_inter.mp hv).2
        · subst h2'; obtain ⟨v, hv⟩ := hov; exact disjoint_left.mp (hdisj T1 hce) (mem_inter.mp hv).2 (mem_inter.mp hv).1
        · exact hc T1 T2 hne hov hce
      have hno_is3 : ∀ T : ↑(Triples M), c' T ≠ is 3 := fun T hT => by
        dsimp only [c'] at hT; split_ifs at hT with h1'
        · exact hf hT
        · obtain ⟨Z, hZ⟩ := card_eq_one.mp hc1
          have a1 : T ∈ cblk c (is 3) := mem_filter.mpr ⟨mem_attach _ _, hT⟩
          have a2 : T0 ∈ cblk c (is 3) := mem_filter.mpr ⟨mem_attach _ _, hT0c⟩
          rw [hZ, mem_singleton] at a1 a2; exact h1' (a1.trans a2.symm)
      let e : Fin 7 ≃ Fin 7 := Equiv.swap (is 3) ⟨6, by omega⟩
      have hlt6 : ∀ T : ↑(Triples M), (e (c' T)).1 < 6 := fun T => by
        have hne6 : e (c' T) ≠ ⟨6, by omega⟩ := fun h => hno_is3 T (e.injective (h.trans (Equiv.swap_apply_left _ _).symm))
        have hne6' : (e (c' T)).1 ≠ 6 := fun h => hne6 (Fin.ext h)
        have := (e (c' T)).2; omega
      exact hno6 ⟨fun T => ⟨(e (c' T)).1, hlt6 T⟩, fun T1 T2 hne hov heq =>
        hc' T1 T2 hne hov (e.injective (Fin.ext (congrArg (Fin.val (n := 6)) heq)))⟩
    let S3 := (ti (M := M) (ws 3)).erase T0
    let S4 := (ti (M := M) (ws 4)).erase T0
    have hdisj34 : Disjoint S3 S4 := disjoint_left.mpr fun T h3 h4 => by
      have hne : T ≠ T0 := (mem_erase.mp h3).1
      have hsub : ({ws 3, ws 4} : B) ⊆ T.1 ∩ T0.1 := fun v hv => by
        rw [mem_inter]; rcases mem_insert.mp hv with rfl | h'
        · exact ⟨(mem_filter.mp (mem_erase.mp h3).2).2, by rw [hT0_eq]; simp⟩
        · rw [mem_singleton.mp h']; exact ⟨(mem_filter.mp (mem_erase.mp h4).2).2, by rw [hT0_eq]; simp⟩
      have hlin := QuadFrame.linear hL T.1 (QuadCore.subset hM (mem_filter.mp T.2).1)
        T0.1 (QuadCore.subset hM (mem_filter.mp T0.2).1) (fun h => hne (Subtype.ext h))
      have hc2 := (card_le_card hsub).trans hlin
      rw [card_pair (hws_inj.ne (by decide))] at hc2; omega
    have hcol_sub : (univ.erase (is 3) : Finset I) ⊆ (S3 ∪ S4).image c := fun f hf => by
      obtain ⟨T, hTf, h34⟩ := hne_hit f (mem_erase.mp hf).1
      have hneT0 : T ≠ T0 := fun h => (mem_erase.mp hf).1 (hTf.symm.trans (h ▸ hT0c))
      refine mem_image.mpr ⟨T, ?_, hTf⟩
      rcases h34 with h3 | h4
      · exact mem_union_left _ (mem_erase.mpr ⟨hneT0, mem_filter.mpr ⟨mem_attach _ _, h3⟩⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨hneT0, mem_filter.mpr ⟨mem_attach _ _, h4⟩⟩)
    have h6 : 6 ≤ S3.card + S4.card := by
      rw [← card_union_of_disjoint hdisj34]
      have hce : (univ.erase (is 3) : Finset I).card = 6 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      exact hce ▸ (card_le_card hcol_sub).trans card_image_le
    have hT0_3 : T0 ∈ ti (M := M) (ws 3) := mem_filter.mpr ⟨mem_attach _ _, by rw [hT0_eq]; simp⟩
    have hT0_4 : T0 ∈ ti (M := M) (ws 4) := mem_filter.mpr ⟨mem_attach _ _, by rw [hT0_eq]; simp⟩
    have htd34 : 8 ≤ td M (ws 3) + td M (ws 4) := by
      rw [← ti_card, ← ti_card]
      have c3 := card_erase_of_mem hT0_3; have c4 := card_erase_of_mem hT0_4
      have p3 : 1 ≤ (ti (M := M) (ws 3)).card := card_pos.mpr ⟨T0, hT0_3⟩
      have p4 : 1 ≤ (ti (M := M) (ws 4)).card := card_pos.mpr ⟨T0, hT0_4⟩
      dsimp only [S3, S4] at h6; omega
    have db3 := d_bound hM (ws 3); have db4 := d_bound hM (ws 4)
    have pd3 := residual_split hA (ws 3); have pd4 := residual_split hA (ws 4)
    omega
  -- Per-W-vertex refined na_k, s034Cap, cheapCap
  let fm := (if ex0 == 0 then 1 else 0) + (if ex1 == 0 then 2 else 0) + (if csz3 == 1 then 4 else 0)
  let faV (k : Fin 5) : Nat := pop3 (and3 (UOpt.miss (uV k)) fm)
  let naV (k : Fin 5) : Nat := maxN (UOpt.na (uV k)) ((EOpt.ba (oV k)) + (EOpt.p (oV k)) + faV k)
  let na0 := naV 0; let na1 := naV 1; let na2 := naV 2; let na3 := naV 3; let na4 := naV 4
  have hnaV_spec : ∀ k : Fin 5, naV k ≤ ac A (ws k) ∧
      ((EOpt.p (oV k)) = 0 → naV k + ((rdeg M A (ws k) - degW ew k.1) - minN (UOpt.nwHi (uV k)) ((11 + (EOpt.ba (oV k)) + faV k) - (2 * (UOpt.uMin (uV k)) + (EOpt.r (oV k))))) ≤ ac A (ws k)) :=
    fun k => (hV k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ex0 ex1 hex0_eq1 hex1_eq1
  have hnaV_le_ma : ∀ k : Fin 5, naV k ≤ (EOpt.ma (oV k)) := fun k => (hnaV_spec k).1.trans (hV k).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let pdA := ((EOpt.r o0) + na0 + (EOpt.nw o0) + (EOpt.p o0)) + ((EOpt.r o1) + na1 + (EOpt.nw o1) + (EOpt.p o1)) + ((EOpt.r o2) + na2 + (EOpt.nw o2) + (EOpt.p o2)) +
             ((EOpt.r o3) + na3 + (EOpt.nw o3) + (EOpt.p o3)) + ((EOpt.r o4) + na4 + (EOpt.nw o4) + (EOpt.p o4))
  let ruA := (UOpt.ru u0) + (UOpt.ru u1) + (UOpt.ru u2) + (UOpt.ru u3) + (UOpt.ru u4)
  let sumMt := (UOpt.mt0 u0) + (UOpt.mt0 u1) + (UOpt.mt0 u2) + (UOpt.mt0 u3) + (UOpt.mt0 u4)
  let sumMtSlack := (UOpt.mtSlack u0) + (UOpt.mtSlack u1) + (UOpt.mtSlack u2) + (UOpt.mtSlack u3) + (UOpt.mtSlack u4)
  let s034Cap := if csz3 == 1 then 6 - ((EOpt.r o3) + na3 + (EOpt.r o4) + na4) else 99
  have hcsz3_na6 : csz3 = 1 → (EOpt.r o3) + na3 + (EOpt.r o4) + na4 ≤ 6 := fun h1 => by
    have h6 := hcsz3_pd6 h1
    have r3 := (hV 3).2.2.2.2.2.2.2.2.2.1; have r4 := (hV 4).2.2.2.2.2.2.2.2.2.1
    have a3 := (hnaV_spec 3).1; have a4 := (hnaV_spec 4).1
    have p3 := residual_split hA (ws 3); have p4 := residual_split hA (ws 4)
    dsimp only [o3, o4, na3, na4] at h6 r3 r4 a3 a4 p3 p4 ⊢; omega
  have hcsz3_una6 : csz3 = 1 → (EOpt.r o3) + (UOpt.na u3) + (EOpt.r o4) + (UOpt.na u4) ≤ 6 := fun h1 => by
    have h := hcsz3_na6 h1; dsimp only [o3, o4, u3, u4, na3, na4, naV] at h ⊢; rw [maxN_eq, maxN_eq] at h; omega
  have hcsz3_mna6 : csz3 = 1 → (EOpt.r o3) + (EOpt.minNa o3) + (EOpt.r o4) + (EOpt.minNa o4) ≤ 6 := fun h1 => by
    have h := hcsz3_una6 h1; have m3 := (hV 3).2.2.1.1; have m4 := (hV 4).2.2.1.1
    dsimp only [o3, o4, u3, u4] at h m3 m4 ⊢; omega
  have hnbWY_eq : ∀ k : Fin 5, (nb (remaining M A) (ws k) ∩ Y).card = rdeg M A (ws k) - degW ew k.1 := fun k => by
    have hwW : ws k ∈ W := hws_W k
    have hx_not : x ∉ nb (remaining M A) (ws k) := fun h => by
      have hwY : ws k ∈ Y := mem_nb.mpr (by rw [Finset.pair_comm]; exact mem_nb.mp h)
      exact disjoint_left.mp hdisj_YW hwY hwW
    have hun : nb (remaining M A) (ws k) ∩ Y ∪ nb (remaining M A) (ws k) ∩ W = nb (remaining M A) (ws k) := by
      ext v; simp only [mem_union, mem_inter]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hv
        rcases mem_union.mp (hun_V ▸ mem_univ v) with h1 | h2
        · rcases mem_insert.mp h1 with rfl | hY
          · exact absurd hv hx_not
          · exact Or.inl ⟨hv, hY⟩
        · exact Or.inr ⟨hv, h2⟩
    have hd : (nb (remaining M A) (ws k) ∩ Y ∪ nb (remaining M A) (ws k) ∩ W).card = (nb (remaining M A) (ws k) ∩ Y).card + (nb (remaining M A) (ws k) ∩ W).card := card_union_of_disjoint (Disjoint.mono inter_subset_right inter_subset_right hdisj_YW)
    have hdw : (nb (remaining M A) (ws k) ∩ W).card = degW ew k.1 := (hdegW k).symm
    have hnb_w : (nb (remaining M A) (ws k)).card = rdeg M A (ws k) := by
      unfold rdeg; exact nb_card (fun e he => pair2 (mem_sdiff.mp he).1) (ws k)
    rw [hun, hdw, hnb_w] at hd; omega
  have hs034 : (if (EOpt.p o3) == 0 then (nb (remaining M A) (ws 3) ∩ Y5).card else 0) +
      (if (EOpt.p o4) == 0 then (nb (remaining M A) (ws 4) ∩ Y5).card else 0) ≤ s034Cap := by
    by_cases h1 : csz3 = 1
    · dsimp only [s034Cap]; rw [if_pos (beq_iff_eq.mpr h1)]
      have h6 := hcsz3_pd6 h1
      have a3 := (hnaV_spec 3).1; have a4 := (hnaV_spec 4).1
      have r3 := (hV 3).2.2.2.2.2.2.2.2.2.1; have r4 := (hV 4).2.2.2.2.2.2.2.2.2.1
      have p3 := residual_split hA (ws 3); have p4 := residual_split hA (ws 4)
      have hnb3 : (nb (remaining M A) (ws 3) ∩ Y5).card ≤ rdeg M A (ws 3) - degW ew 3 :=
        (card_le_card (inter_subset_inter Subset.rfl hY5_sub)).trans (hnbWY_eq 3).le
      have hnb4 : (nb (remaining M A) (ws 4) ∩ Y5).card ≤ rdeg M A (ws 4) - degW ew 4 :=
        (card_le_card (inter_subset_inter Subset.rfl hY5_sub)).trans (hnbWY_eq 4).le
      have hr30 : (EOpt.p o3) = 0 → (EOpt.r o3) = degW ew 3 := fun hp => by
        rw [(hV 3).2.2.2.2.1]; simp [((hV 3).2.2.2.1).symm.trans hp]
      have hr40 : (EOpt.p o4) = 0 → (EOpt.r o4) = degW ew 4 := fun hp => by
        rw [(hV 4).2.2.2.2.1]; simp [((hV 4).2.2.2.1).symm.trans hp]
      have hb3 : (if (EOpt.p o3) == 0 then (nb (remaining M A) (ws 3) ∩ Y5).card else 0) + (EOpt.r o3) + na3 ≤ pd M (ws 3) := by
        by_cases h30 : (EOpt.p o3) = 0
        · rw [if_pos (beq_iff_eq.mpr h30)]; have := hr30 h30; dsimp only [o3, na3] at a3 r3 this ⊢; omega
        · rw [if_neg (by simp [h30])]; dsimp only [o3, na3] at a3 r3 ⊢; omega
      have hb4 : (if (EOpt.p o4) == 0 then (nb (remaining M A) (ws 4) ∩ Y5).card else 0) + (EOpt.r o4) + na4 ≤ pd M (ws 4) := by
        by_cases h40 : (EOpt.p o4) = 0
        · rw [if_pos (beq_iff_eq.mpr h40)]; have := hr40 h40; dsimp only [o4, na4] at a4 r4 this ⊢; omega
        · rw [if_neg (by simp [h40])]; dsimp only [o4, na4] at a4 r4 ⊢; omega
      omega
    · have hne1 : ¬((csz3 == 1) = true) := by simp [h1]
      dsimp only [s034Cap]; rw [if_neg hne1]
      have c3 : (nb (remaining M A) (ws 3) ∩ Y5).card ≤ 6 := (card_le_card inter_subset_right).trans hnY5_le6
      have c4 : (nb (remaining M A) (ws 4) ∩ Y5).card ≤ 6 := (card_le_card inter_subset_right).trans hnY5_le6
      have h3' : (if (EOpt.p o3) == 0 then (nb (remaining M A) (ws 3) ∩ Y5).card else 0) ≤ 6 := by split_ifs; exact c3; exact Nat.zero_le _
      have h4' : (if (EOpt.p o4) == 0 then (nb (remaining M A) (ws 4) ∩ Y5).card else 0) ≤ 6 := by split_ifs; exact c4; exact Nat.zero_le _
      exact (Nat.add_le_add h3' h4').trans (by decide)
  -- Call ny2_Y5_edge_bounds (p2)
  have hY5E := ny2_Y5_edge_bounds hM hc hA hmin hrx hacx htdx hp0A hxp0 hws_inj his_inj hf0x hf0w0 hp0_eq
    rfl hYcard hWeq hdisj_YW hxW rfl hF4_c rfl hdisj_FU hFU_univ hF4_Y
    (uV := fun k => (UOpt.u (uV k))) (nwHiV := fun k => (UOpt.nwHi (uV k)))
    huV_lt huV_bits (fun k => (hV k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (pV := fun k => (EOpt.p (oV k))) hs034 hY5_deg4
  let s0 := ∑ k : Fin 5, if (EOpt.p (oV k)) == 0 then (nb (remaining M A) (ws k) ∩ Y5).card else 0
  let needN0_act := ∑ y ∈ Y5_0, (nb (remaining M A) y ∩ Yrem).card
  let need_act := ∑ y ∈ Y5, (nb (remaining M A) y ∩ Yrem).card
  let Z0 := Yrem.filter fun z => (nb (remaining M A) z ∩ Y5_0).Nonempty
  let Zall := Yrem.filter fun z => (nb (remaining M A) z ∩ Y5).Nonempty
  -- Double count W-Y remaining edges & Y internal Y5-Yrem edges!
  have hdc_WY : ∑ y ∈ Y, (nb (remaining M A) y ∩ W).card = ∑ k : Fin 5, (nb (remaining M A) (ws k) ∩ Y).card := by
    have h1 : ∀ y ∈ Y, (nb (remaining M A) y ∩ W).card = ∑ w ∈ W, if ({y, w} : B) ∈ remaining M A then 1 else 0 := fun y _ => by
      rw [card_eq_sum_ones, ← sum_filter]; congr 1; ext w; simp only [mem_inter, mem_nb, mem_filter]; exact and_comm
    have h2 : ∀ w ∈ W, (nb (remaining M A) w ∩ Y).card = ∑ y ∈ Y, if ({y, w} : B) ∈ remaining M A then 1 else 0 := fun w _ => by
      rw [card_eq_sum_ones, ← sum_filter]; congr 1; ext y; simp only [mem_inter, mem_nb, mem_filter]; rw [Finset.pair_comm]; exact and_comm
    rw [sum_congr rfl h1, sum_comm, ← sum_congr rfl h2, ny2_sum_W hws_inj hWeq]
  have hsum_WY_ge : eRYW_p + s0 ≤ ∑ k : Fin 5, (nb (remaining M A) (ws k) ∩ Y).card := by
    dsimp only [eRYW_p, s0]; rw [Fin.sum_univ_five, Fin.sum_univ_five]
    have hk : ∀ k : Fin 5, (EOpt.nw (oV k)) + (if (EOpt.p (oV k)) == 0 then (nb (remaining M A) (ws k) ∩ Y5).card else 0) ≤
        (nb (remaining M A) (ws k) ∩ Y).card := fun k => by
      rw [hnbWY_eq k, (hV k).2.2.2.2.2.1]
      by_cases hp : (EOpt.p (oV k)) = 0
      · have hp' := ((hV k).2.2.2.1).symm.trans hp
        rw [hp, hp']
        simp only [beq_self_eq_true, ↓reduceIte, Nat.sub_self, Nat.zero_add]
        exact (card_le_card (inter_subset_inter Subset.rfl hY5_sub)).trans (hnbWY_eq k).le
      · have hp' : (A.filter fun q => q.2 ∈ a1a0_F4 M c A x p0 ∧ ws k ∈ q.1 ∧ (q.1 ∩ nb (remaining M A) x).Nonempty).card ≠ 0 :=
          fun h => hp (((hV k).2.2.2.1).trans h)
        rw [if_neg (by simp [hp']), if_neg (by simp [hp]), Nat.add_zero]
    have h0 := hk 0; have h1 := hk 1; have h2 := hk 2; have h3 := hk 3; have h4 := hk 4
    dsimp only [o0, o1, o2, o3, o4] at h0 h1 h2 h3 h4 ⊢; omega
  have hsum_rdegY_ge : 6 + eRYW_p + s0 + 2 * need_act ≤ ∑ y ∈ Y, rdeg M A y := by
    have hy_split : ∀ y ∈ Y, 1 + (nb (remaining M A) y ∩ W).card + (nb (remaining M A) y ∩ Y).card ≤ rdeg M A y := fun y hy => by
      have hxy : x ∈ nb (remaining M A) y := mem_nb.mpr (by rw [Finset.pair_comm]; exact mem_nb.mp hy)
      have hd1 : Disjoint (nb (remaining M A) y ∩ W) (nb (remaining M A) y ∩ Y) :=
        Disjoint.mono inter_subset_right inter_subset_right hdisj_YW.symm
      have hx_not : x ∉ nb (remaining M A) y ∩ W ∪ nb (remaining M A) y ∩ Y := fun h => by
        rcases mem_union.mp h with h1 | h2
        · exact hxW (mem_inter.mp h1).2
        · exact hxY (mem_inter.mp h2).2
      have hsub : insert x (nb (remaining M A) y ∩ W ∪ nb (remaining M A) y ∩ Y) ⊆ nb (remaining M A) y :=
        insert_subset hxy (union_subset inter_subset_left inter_subset_left)
      have hc := card_le_card hsub
      have hnb_y : (nb (remaining M A) y).card = rdeg M A y := nb_card (fun e he => pair2 (mem_sdiff.mp he).1) y
      rw [card_insert_of_notMem hx_not, card_union_of_disjoint hd1, hnb_y] at hc; omega
    have hsum1 := sum_le_sum hy_split
    rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one, hYcard, hdc_WY] at hsum1
    have hYY : 2 * need_act ≤ ∑ y ∈ Y, (nb (remaining M A) y ∩ Y).card := by
      rw [show ∑ y ∈ Y, (nb (remaining M A) y ∩ Y).card = ∑ y ∈ Y5, (nb (remaining M A) y ∩ Y).card + ∑ z ∈ Yrem, (nb (remaining M A) z ∩ Y).card from by rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hY5_sub]]
      have hA1 : need_act ≤ ∑ y ∈ Y5, (nb (remaining M A) y ∩ Y).card :=
        sum_le_sum fun y _ => card_le_card (inter_subset_inter Subset.rfl sdiff_subset)
      have hA2 : need_act ≤ ∑ z ∈ Yrem, (nb (remaining M A) z ∩ Y).card := by
        have hdc : need_act = ∑ z ∈ Yrem, (nb (remaining M A) z ∩ Y5).card := by
          dsimp only [need_act]
          have h1 : ∀ y ∈ Y5, (nb (remaining M A) y ∩ Yrem).card = ∑ z ∈ Yrem, if ({y, z} : B) ∈ remaining M A then 1 else 0 := fun y _ => by
            rw [card_eq_sum_ones, ← sum_filter]; congr 1; ext z; simp only [mem_inter, mem_nb, mem_filter]; exact and_comm
          have h2 : ∀ z ∈ Yrem, (nb (remaining M A) z ∩ Y5).card = ∑ y ∈ Y5, if ({y, z} : B) ∈ remaining M A then 1 else 0 := fun z _ => by
            rw [card_eq_sum_ones, ← sum_filter]; congr 1; ext y; simp only [mem_inter, mem_nb, mem_filter]; rw [Finset.pair_comm]; exact and_comm
          rw [sum_congr rfl h1, sum_congr rfl h2, sum_comm]
        rw [hdc]; exact sum_le_sum fun z _ => card_le_card (inter_subset_inter Subset.rfl hY5_sub)
      calc 2 * need_act = need_act + need_act := Nat.two_mul need_act
        _ ≤ _ := Nat.add_le_add hA1 hA2
    calc 6 + eRYW_p + s0 + 2 * need_act
        = 6 + (eRYW_p + s0) + 2 * need_act := by rw [Nat.add_assoc 6]
      _ ≤ 6 + (∑ k : Fin 5, (nb (remaining M A) (ws k) ∩ Y).card) + (∑ y ∈ Y, (nb (remaining M A) y ∩ Y).card) :=
          Nat.add_le_add (Nat.add_le_add_left hsum_WY_ge 6) hYY
      _ ≤ ∑ y ∈ Y, rdeg M A y := hsum1
  -- Coverage bounds cov0, cov1, cov2 on Y for is 1, is 2, is 3!
  let covY (j : Fin 3) : Nat := (Y.filter fun y => is ⟨j.1 + 1, by omega⟩ ∈ used c A y).card
  have hcovY_t1 : t1m ≤ covY 0 := hB1Y_c.1.trans (card_le_card fun y hy =>
    mem_filter.mpr ⟨(mem_inter.mp hy).2, mem_union_left _ (mem_tc.mpr ⟨B1, (mem_inter.mp hy).1, hB1c⟩)⟩)
  have hcovY_t2 : t2m ≤ covY 1 := hB2Y_c.1.trans (card_le_card fun y hy =>
    mem_filter.mpr ⟨(mem_inter.mp hy).2, mem_union_left _ (mem_tc.mpr ⟨B2, (mem_inter.mp hy).1, hB2c⟩)⟩)
  have hcovY_nv : ∀ (k : Fin 5) (j : Fin 3),
      (if !bit (UOpt.u (uV k)) j.1 then (if Nat.blt 0 (EOpt.p (oV k)) then (EOpt.nw (oV k)) + (if (EOpt.r (oV k)) == 5 then (EOpt.p (oV k)) else 0) else 0) else 0) ≤ covY j := fun k j => by
    by_cases hb : (!bit (UOpt.u (uV k)) j.1) = true
    · rw [if_pos hb]
      by_cases hp : Nat.blt 0 (EOpt.p (oV k)) = true
      · rw [if_pos hp]
        have hbf : bit (UOpt.u (uV k)) j.1 = false := by revert hb; cases bit (UOpt.u (uV k)) j.1 <;> simp
        exact (hV k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Nat.blt_eq.mp hp) j hbf
      · rw [if_neg hp]; exact Nat.zero_le _
    · rw [if_neg hb]; exact Nat.zero_le _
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
  have hcov0_le : cov0 ≤ covY 0 := by
    dsimp only [cov0, c0_3, c0_2, c0_1, c0_0]; simp only [maxN_eq]
    exact max_le (max_le (max_le (max_le (max_le hcovY_t1 (hcovY_nv 0 0)) (hcovY_nv 1 0)) (hcovY_nv 2 0)) (hcovY_nv 3 0)) (hcovY_nv 4 0)
  have hcov1_le : cov1 ≤ covY 1 := by
    dsimp only [cov1, c1_3, c1_2, c1_1, c1_0]; simp only [maxN_eq]
    exact max_le (max_le (max_le (max_le (max_le hcovY_t2 (hcovY_nv 0 1)) (hcovY_nv 1 1)) (hcovY_nv 2 1)) (hcovY_nv 3 1)) (hcovY_nv 4 1)
  have hcov2_le : cov2 ≤ covY 2 := by
    dsimp only [cov2, c2_3, c2_2, c2_1, c2_0]; simp only [maxN_eq]
    exact max_le (max_le (max_le (max_le (hcovY_nv 0 2) (hcovY_nv 1 2)) (hcovY_nv 2 2)) (hcovY_nv 3 2)) (hcovY_nv 4 2)
  have hcovY_sum : covY 0 + covY 1 + covY 2 = ∑ y ∈ Y, (used c A y ∩ U3).card := by
    have h1 : ∀ y ∈ Y, (used c A y ∩ U3).card =
        (if is 1 ∈ used c A y then 1 else 0) + (if is 2 ∈ used c A y then 1 else 0) + (if is 3 ∈ used c A y then 1 else 0) := fun y _ => by
      have hne12 := his_inj.ne (by decide : (1 : Fin 4) ≠ 2)
      have hne13 := his_inj.ne (by decide : (1 : Fin 4) ≠ 3)
      have hne23 := his_inj.ne (by decide : (2 : Fin 4) ≠ 3)
      by_cases a : is 1 ∈ used c A y <;> by_cases b : is 2 ∈ used c A y <;> by_cases d : is 3 ∈ used c A y <;>
        simp [U3, Finset.inter_insert_of_mem, Finset.inter_insert_of_notMem, a, b, d, hne12, hne13, hne23]
    rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib]
    change (Y.filter fun y => is 1 ∈ used c A y).card + (Y.filter fun y => is 2 ∈ used c A y).card + (Y.filter fun y => is 3 ∈ used c A y).card = _
    simp only [sum_boole, Nat.cast_id]
  have hkE0_cov0 : cov0 - yRem ≤ kE0 := by
    have h1 : covY 0 ≤ kE0 + yRem := by
      have hsub : Y.filter (fun y => is 1 ∈ used c A y) ⊆ Y5_1 ∪ Yrem := fun y hy => by
        by_cases h5 : y ∈ Y5
        · exact mem_union_left _ (mem_filter.mpr ⟨h5, (mem_filter.mp hy).2⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_filter.mp hy).1, h5⟩)
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (by rw [hYrem_c]))
    omega
  have hkE1_cov1 : cov1 - yRem ≤ kE1 := by
    have h1 : covY 1 ≤ kE1 + yRem := by
      have hsub : Y.filter (fun y => is 2 ∈ used c A y) ⊆ Y5_2 ∪ Yrem := fun y hy => by
        by_cases h5 : y ∈ Y5
        · exact mem_union_left _ (mem_filter.mpr ⟨h5, (mem_filter.mp hy).2⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_filter.mp hy).1, h5⟩)
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (by rw [hYrem_c]))
    omega
  have hkE2_cov2 : cov2 - yRem ≤ kE2 := by
    have h1 : covY 2 ≤ kE2 + yRem := by
      have hsub : Y.filter (fun y => is 3 ∈ used c A y) ⊆ Y5_3 ∪ Yrem := fun y hy => by
        by_cases h5 : y ∈ Y5
        · exact mem_union_left _ (mem_filter.mpr ⟨h5, (mem_filter.mp hy).2⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_filter.mp hy).1, h5⟩)
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (by rw [hYrem_c]))
    omega
  have hkE2_le_covY2 : kE2 ≤ covY 2 := card_le_card (fun y hy => mem_filter.mpr ⟨hY5_sub (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩)
  -- Y5_tc bounds: minKETc <= kETc <= maxKETc, ryTotPEff, needK <= need_act!
  let maxTc0 := if ex0 == 1 then kE0 else minN kE0 (t1m + 1)
  let maxTc1 := if ex1 == 1 then kE1 else minN kE1 (t2m + 1)
  let maxTc2 := if csz3 == 1 then 0 else kE2
  let maxKETcRaw := maxTc0 + maxTc1 + maxTc2
  let needP := 5 - nY5
  let maxKETc := if Nat.blt 0 needP then minN maxKETcRaw (P / needP) else maxKETcRaw
  have hkETc_lo : (t1m - yRem) + (t2m - yRem) ≤ kETc := by
    have hsub1 : B1.1 ∩ Y5 ⊆ Y5_tc := fun y hy => by
      have hy5 := (mem_inter.mp hy).2
      have h1 : is 1 ∈ used c A y := mem_union_left _ (mem_tc.mpr ⟨B1, (mem_inter.mp hy).1, hB1c⟩)
      exact mem_filter.mpr ⟨mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hy5, h1⟩)), B1, by simp [U3, hB1c], (mem_inter.mp hy).1⟩
    have hsub2 : B2.1 ∩ Y5 ⊆ Y5_tc := fun y hy => by
      have hy5 := (mem_inter.mp hy).2
      have h2 : is 2 ∈ used c A y := mem_union_left _ (mem_tc.mpr ⟨B2, (mem_inter.mp hy).1, hB2c⟩)
      exact mem_filter.mpr ⟨mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hy5, h2⟩)), B2, by simp [U3, hB2c], (mem_inter.mp hy).1⟩
    have hd12 : Disjoint (B1.1 ∩ Y5) (B2.1 ∩ Y5) := disjoint_left.mpr fun y h1 h2 =>
      disjoint_left.mp hY5_123_disj.1
        (mem_filter.mpr ⟨(mem_inter.mp h1).2, mem_union_left _ (mem_tc.mpr ⟨B1, (mem_inter.mp h1).1, hB1c⟩)⟩)
        (mem_filter.mpr ⟨(mem_inter.mp h2).2, mem_union_left _ (mem_tc.mpr ⟨B2, (mem_inter.mp h2).1, hB2c⟩)⟩)
    have hc1 : t1m - yRem ≤ (B1.1 ∩ Y5).card := by
      have hsub : B1.1 ∩ Y ⊆ B1.1 ∩ Y5 ∪ Yrem := fun y hy => by
        by_cases h5 : y ∈ Y5
        · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hy).1, h5⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp hy).2, h5⟩)
      exact Nat.sub_le_of_le_add (hB1Y_c.1.trans ((card_le_card hsub).trans ((card_union_le _ _).trans (by rw [hYrem_c]))))
    have hc2 : t2m - yRem ≤ (B2.1 ∩ Y5).card := by
      have hsub : B2.1 ∩ Y ⊆ B2.1 ∩ Y5 ∪ Yrem := fun y hy => by
        by_cases h5 : y ∈ Y5
        · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hy).1, h5⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp hy).2, h5⟩)
      exact Nat.sub_le_of_le_add (hB2Y_c.1.trans ((card_le_card hsub).trans ((card_union_le _ _).trans (by rw [hYrem_c]))))
    exact (Nat.add_le_add hc1 hc2).trans ((card_union_of_disjoint hd12).symm.trans_le (card_le_card (union_subset hsub1 hsub2)))
  have hY5tc_split : kETc = (Y5_tc ∩ Y5_1).card + (Y5_tc ∩ Y5_2).card + (Y5_tc ∩ Y5_3).card ∧
      (Y5_tc ∩ Y5_1).card ≤ maxTc0 ∧ (Y5_tc ∩ Y5_2).card ≤ maxTc1 ∧ (Y5_tc ∩ Y5_3).card ≤ maxTc2 := by
    have hun : Y5_tc ∩ Y5_1 ∪ Y5_tc ∩ Y5_2 ∪ Y5_tc ∩ Y5_3 = Y5_tc := by
      ext y; simp only [mem_union, mem_inter]; constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h; rcases mem_union.mp (hY5tc_sub_U h) with h12 | h3
        · rcases mem_union.mp h12 with h1 | h2
          · exact Or.inl (Or.inl ⟨h, h1⟩)
          · exact Or.inl (Or.inr ⟨h, h2⟩)
        · exact Or.inr ⟨h, h3⟩
    have hd12 : Disjoint (Y5_tc ∩ Y5_1) (Y5_tc ∩ Y5_2) := Disjoint.mono inter_subset_right inter_subset_right hY5_123_disj.1
    have hd13 : Disjoint (Y5_tc ∩ Y5_1) (Y5_tc ∩ Y5_3) := Disjoint.mono inter_subset_right inter_subset_right hY5_123_disj.2.1
    have hd23 : Disjoint (Y5_tc ∩ Y5_2) (Y5_tc ∩ Y5_3) := Disjoint.mono inter_subset_right inter_subset_right hY5_123_disj.2.2
    have hsum : kETc = (Y5_tc ∩ Y5_1).card + (Y5_tc ∩ Y5_2).card + (Y5_tc ∩ Y5_3).card := by
      dsimp only [kETc]; conv_lhs => rw [← hun]
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd13, hd23⟩), card_union_of_disjoint hd12]
    have h_is_j : ∀ (j : Fin 3) (y : V), y ∈ Y5_tc ∩ Y5.filter (fun v => is ⟨j.1 + 1, by omega⟩ ∈ used c A v) →
        ∃ T : ↑(Triples M), c T = is ⟨j.1 + 1, by omega⟩ ∧ y ∈ T.1 := fun j y hy => by
      obtain ⟨_, T, hTU3, hyT⟩ := mem_filter.mp (mem_inter.mp hy).1
      have hyj := (mem_inter.mp hy).2
      have hT_in : c T ∈ used c A y ∩ U3 := mem_inter.mpr ⟨mem_union_left _ (mem_tc.mpr ⟨T, hyT, rfl⟩), hTU3⟩
      have hj_in : is ⟨j.1 + 1, by omega⟩ ∈ used c A y ∩ U3 := mem_inter.mpr ⟨(mem_filter.mp hyj).2, by fin_cases j <;> simp [U3]⟩
      have hle1 := (hy5p y (mem_filter.mp hyj).1).2.1
      have heq : c T = is ⟨j.1 + 1, by omega⟩ := by
        by_contra hne
        have := card_le_card (show ({c T, is ⟨j.1 + 1, by omega⟩} : Finset I) ⊆ used c A y ∩ U3 from insert_subset hT_in (singleton_subset_iff.mpr hj_in))
        rw [card_pair hne] at this; omega
      exact ⟨T, heq, hyT⟩
    have hle0 : (Y5_tc ∩ Y5_1).card ≤ maxTc0 := by
      dsimp only [maxTc0]; split_ifs with h1
      · exact card_le_card inter_subset_right
      · rw [minN_eq]; refine le_min (card_le_card inter_subset_right) ?_
        have hc1 : csz c (is 1) = 1 := hex0_eq1 (by rcases hex0_01 with h | h; exact h; simp [h] at h1)
        refine (card_le_card ?_).trans hB1Y_c.2; intro y hy
        obtain ⟨T, hTc, hyT⟩ := h_is_j 0 y hy
        obtain ⟨Z, hZ⟩ := card_eq_one.mp hc1
        have hTB : T = B1 := by
          have a1 : T ∈ cblk c (is 1) := mem_filter.mpr ⟨mem_attach _ _, hTc⟩
          have a2 : B1 ∈ cblk c (is 1) := mem_filter.mpr ⟨mem_attach _ _, hB1c⟩
          rw [hZ, mem_singleton] at a1 a2; exact a1.trans a2.symm
        exact mem_inter.mpr ⟨hTB ▸ hyT, hY5_sub (mem_filter.mp (mem_inter.mp hy).2).1⟩
    have hle1 : (Y5_tc ∩ Y5_2).card ≤ maxTc1 := by
      dsimp only [maxTc1]; split_ifs with h1
      · exact card_le_card inter_subset_right
      · rw [minN_eq]; refine le_min (card_le_card inter_subset_right) ?_
        have hc1 : csz c (is 2) = 1 := hex1_eq1 (by rcases hex1_01 with h | h; exact h; simp [h] at h1)
        refine (card_le_card ?_).trans hB2Y_c.2; intro y hy
        obtain ⟨T, hTc, hyT⟩ := h_is_j 1 y hy
        obtain ⟨Z, hZ⟩ := card_eq_one.mp hc1
        have hTB : T = B2 := by
          have a1 : T ∈ cblk c (is 2) := mem_filter.mpr ⟨mem_attach _ _, hTc⟩
          have a2 : B2 ∈ cblk c (is 2) := mem_filter.mpr ⟨mem_attach _ _, hB2c⟩
          rw [hZ, mem_singleton] at a1 a2; exact a1.trans a2.symm
        exact mem_inter.mpr ⟨hTB ▸ hyT, hY5_sub (mem_filter.mp (mem_inter.mp hy).2).1⟩
    have hle2 : (Y5_tc ∩ Y5_3).card ≤ maxTc2 := by
      dsimp only [maxTc2]; split_ifs with h1
      · have hc1 : csz c (is 3) = 1 := by
          have hcs1 : min 2 (csz c (is 3)) = 1 := hcsz3_def.symm.trans (beq_iff_eq.mp h1)
          have hp := hpos (is 3)
          generalize csz c (is 3) = m at hcs1 hp ⊢; omega
        rw [Nat.le_zero, card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro y hy
        obtain ⟨T, hTc, hyT⟩ := h_is_j 2 y hy
        obtain ⟨Z, hZ⟩ := card_eq_one.mp hc1
        have hTB : T = T0 := by
          have a1 : T ∈ cblk c (is 3) := mem_filter.mpr ⟨mem_attach _ _, hTc⟩
          have a2 : T0 ∈ cblk c (is 3) := mem_filter.mpr ⟨mem_attach _ _, hT0c⟩
          rw [hZ, mem_singleton] at a1 a2; exact a1.trans a2.symm
        rw [hTB, hT0_eq] at hyT
        have hyY : y ∈ Y := hY5_sub (mem_filter.mp (mem_inter.mp hy).2).1
        rcases (show y = x ∨ y = ws 3 ∨ y = ws 4 by simpa using hyT) with rfl | rfl | rfl
        · exact hxY hyY
        · exact disjoint_left.mp hdisj_YW hyY (hws_W 3)
        · exact disjoint_left.mp hdisj_YW hyY (hws_W 4)
      · exact card_le_card inter_subset_right
    exact ⟨hsum, hle0, hle1, hle2⟩
  -- needP * kETc <= P AND sum_{o_k.p > 0} (nb E (ws k) ∩ Y5).card <= nPosP * nY5 - needP * kETc!
  let nPosP := b2n (Nat.blt 0 (EOpt.p o0)) + b2n (Nat.blt 0 (EOpt.p o1)) + b2n (Nat.blt 0 (EOpt.p o2)) + b2n (Nat.blt 0 (EOpt.p o3)) + b2n (Nat.blt 0 (EOpt.p o4))
  have hneedP_bounds : needP * kETc ≤ P ∧
      (∑ k : Fin 5, if Nat.blt 0 (EOpt.p (oV k)) then (nb (remaining M A) (ws k) ∩ Y5).card else 0) + needP * kETc ≤ nPosP * nY5 := by
    let Qtc (k : Fin 5) := Y5_tc.filter fun y => ∃ q ∈ A, q.2 ∈ F4 ∧ q.1 = {ws k, y}
    have hQtc_le_p : ∀ k : Fin 5, (Qtc k).card ≤ (EOpt.p (oV k)) := fun k => by
      rw [(hV k).2.2.2.1]
      have hsub : Qtc k ⊆ (A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).biUnion (fun q => q.1.erase (ws k)) := fun y hy => by
        obtain ⟨hytc, q, hqA, hqF4, hqeq⟩ := mem_filter.mp hy
        have hyY : y ∈ Y := hY5_sub (hY5_U_sub (hY5tc_sub_U hytc))
        have hne : y ≠ ws k := fun h => disjoint_left.mp hdisj_YW hyY (h ▸ hws_W k)
        exact mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨hqA, hqF4, by rw [hqeq]; simp, y, mem_inter.mpr ⟨by rw [hqeq]; simp, hyY⟩⟩,
          mem_erase.mpr ⟨hne, by rw [hqeq]; simp⟩⟩
      have h1 := (card_le_card hsub).trans card_biUnion_le
      have h2 : ∀ q ∈ A.filter (fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty), (q.1.erase (ws k)).card = 1 := fun q hq => by
        rw [card_erase_of_mem (mem_filter.mp hq).2.2.1, pair2 (hA.1 q (mem_filter.mp hq).1).1]
      rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_one] at h1; exact h1
    have hQtc_disj : ∀ k : Fin 5, Disjoint (nb (remaining M A) (ws k) ∩ Y5) (Qtc k) := fun k =>
      disjoint_left.mpr fun y h1 h2 => by
        obtain ⟨_, q, hqA, _, hqeq⟩ := mem_filter.mp h2
        have he := mem_nb.mp (mem_inter.mp h1).1
        exact (mem_sdiff.mp he).2 (mem_image.mpr ⟨q, hqA, hqeq⟩)
    have hQtc_sum_ge : needP * kETc ≤ ∑ k : Fin 5, (Qtc k).card := by
      have hdc : ∑ k : Fin 5, (Qtc k).card = ∑ y ∈ Y5_tc, (W.filter fun w => ∃ q ∈ A, q.2 ∈ F4 ∧ q.1 = {w, y}).card := by
        have h1 : ∀ k : Fin 5, (Qtc k).card = ∑ y ∈ Y5_tc, if ∃ q ∈ A, q.2 ∈ F4 ∧ q.1 = {ws k, y} then 1 else 0 := fun k => by
          dsimp only [Qtc]; rw [card_eq_sum_ones, sum_filter]
        have h2 : ∀ y ∈ Y5_tc, (W.filter fun w => ∃ q ∈ A, q.2 ∈ F4 ∧ q.1 = {w, y}).card =
            ∑ k : Fin 5, if ∃ q ∈ A, q.2 ∈ F4 ∧ q.1 = {ws k, y} then 1 else 0 := fun y _ => by
          rw [card_eq_sum_ones, sum_filter, ny2_sum_W hws_inj hWeq]
        rw [sum_congr rfl (fun k _ => h1 k), sum_comm, ← sum_congr rfl h2]
      rw [hdc]
      have hy_ge : ∀ y ∈ Y5_tc, needP ≤ (W.filter fun w => ∃ q ∈ A, q.2 ∈ F4 ∧ q.1 = {w, y}).card := fun y hy => by
        have hy5 : y ∈ Y5 := hY5_U_sub (hY5tc_sub_U hy)
        have h4 := (hY5tc_props y hy).2.2
        let Ay := A.filter fun q => q.2 ∈ F4 ∧ y ∈ q.1
        let AyY := Ay.filter fun q => q.1 ⊆ Y
        let AyW := Ay.filter fun q => ¬q.1 ⊆ Y
        have hAy_c : AyY.card + AyW.card = 4 := by
          rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]; rw [show AyY ∪ AyW = Ay from by ext q; simp only [AyY, AyW, mem_union, mem_filter]; exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun h => by by_cases hp : q.1 ⊆ Y; exact Or.inl ⟨h, hp⟩; exact Or.inr ⟨h, hp⟩⟩]; exact h4
        have hAyY_le : AyY.card ≤ nY5 - 1 := by
          have hsub : AyY.biUnion (fun q => q.1.erase y) ⊆ Y5.erase y := biUnion_subset.mpr fun q hq => by
            intro v hv; obtain ⟨hvne, hvq⟩ := mem_erase.mp hv
            have hqY : q.1 ⊆ Y := (mem_filter.mp hq).2
            have hqA := (mem_filter.mp (mem_filter.mp hq).1).1
            have hqF4 := (mem_filter.mp (mem_filter.mp hq).1).2.1
            exact mem_erase.mpr ⟨hvne, hAY_sub_Y5 q (mem_filter.mpr ⟨hqA, hqF4, hqY⟩) hvq⟩
          have hdisj : Set.PairwiseDisjoint (AyY : Set Entry) (fun q => q.1.erase y) := fun q1 h1 q2 h2 hne =>
            disjoint_left.mpr fun v hv1 hv2 => by
              have hq1 := (mem_filter.mp (mem_filter.mp h1).1)
              have hq2 := (mem_filter.mp (mem_filter.mp h2).1)
              have h1eq : q1.1 = {v, y} := (eq_of_subset_of_card_le (insert_subset (mem_erase.mp hv1).2 (singleton_subset_iff.mpr hq1.2.2))
                (by rw [pair2 (hA.1 q1 hq1.1).1, card_pair (mem_erase.mp hv1).1])).symm
              have h2eq : q2.1 = {v, y} := (eq_of_subset_of_card_le (insert_subset (mem_erase.mp hv2).2 (singleton_subset_iff.mpr hq2.2.2))
                (by rw [pair2 (hA.1 q2 hq2.1).1, card_pair (mem_erase.mp hv2).1])).symm
              exact (hA.2 q1 hq1.1 q2 hq2.1 hne).1 (h1eq.trans h2eq.symm)
          have hbc := card_biUnion hdisj
          have hones : ∀ q ∈ AyY, (q.1.erase y).card = 1 := fun q hq => by
            rw [card_erase_of_mem (mem_filter.mp (mem_filter.mp hq).1).2.2, pair2 (hA.1 q (mem_filter.mp (mem_filter.mp hq).1).1).1]
          rw [sum_congr rfl hones, sum_const, smul_eq_mul, mul_one] at hbc
          have := hbc ▸ card_le_card hsub; rw [card_erase_of_mem hy5] at this; exact this
        have hAyW_le : AyW.card ≤ (W.filter fun w => ∃ q ∈ A, q.2 ∈ F4 ∧ q.1 = {w, y}).card := by
          have hsub : AyW.biUnion (fun q => q.1.erase y) ⊆ W.filter fun w => ∃ q ∈ A, q.2 ∈ F4 ∧ q.1 = {w, y} :=
            biUnion_subset.mpr fun q hq => by
              intro w hw; obtain ⟨hwne, hwq⟩ := mem_erase.mp hw
              obtain ⟨hqAy, hnotY⟩ := mem_filter.mp hq
              obtain ⟨hqA, hqF4, hyq⟩ := mem_filter.mp hqAy
              have hqeq : q.1 = {w, y} := (eq_of_subset_of_card_le (insert_subset hwq (singleton_subset_iff.mpr hyq))
                (by rw [pair2 (hA.1 q hqA).1, card_pair hwne])).symm
              have hwW : w ∈ W := by
                rcases mem_union.mp (hun_V ▸ mem_univ w) with h1 | h2
                · rcases mem_insert.mp h1 with rfl | hwY
                  · exact absurd hyq (hF4_no_xY q hqA hqF4 hwq y (hY5_sub hy5))
                  · exact absurd (hqeq ▸ insert_subset hwY (singleton_subset_iff.mpr (hY5_sub hy5))) hnotY
                · exact h2
              exact mem_filter.mpr ⟨hwW, q, hqA, hqF4, hqeq⟩
          have hdisj : Set.PairwiseDisjoint (AyW : Set Entry) (fun q => q.1.erase y) := fun q1 h1 q2 h2 hne =>
            disjoint_left.mpr fun v hv1 hv2 => by
              have hq1 := (mem_filter.mp (mem_filter.mp h1).1)
              have hq2 := (mem_filter.mp (mem_filter.mp h2).1)
              have h1eq : q1.1 = {v, y} := (eq_of_subset_of_card_le (insert_subset (mem_erase.mp hv1).2 (singleton_subset_iff.mpr hq1.2.2))
                (by rw [pair2 (hA.1 q1 hq1.1).1, card_pair (mem_erase.mp hv1).1])).symm
              have h2eq : q2.1 = {v, y} := (eq_of_subset_of_card_le (insert_subset (mem_erase.mp hv2).2 (singleton_subset_iff.mpr hq2.2.2))
                (by rw [pair2 (hA.1 q2 hq2.1).1, card_pair (mem_erase.mp hv2).1])).symm
              exact (hA.2 q1 hq1.1 q2 hq2.1 hne).1 (h1eq.trans h2eq.symm)
          have hbc := card_biUnion hdisj
          have hones : ∀ q ∈ AyW, (q.1.erase y).card = 1 := fun q hq => by
            rw [card_erase_of_mem (mem_filter.mp (mem_filter.mp hq).1).2.2, pair2 (hA.1 q (mem_filter.mp (mem_filter.mp hq).1).1).1]
          rw [sum_congr rfl hones, sum_const, smul_eq_mul, mul_one] at hbc
          exact hbc ▸ card_le_card hsub
        dsimp only [needP]; omega
      exact (by dsimp only [kETc]; rw [mul_comm, ← smul_eq_mul, ← sum_const] : needP * kETc = ∑ _y ∈ Y5_tc, needP).trans_le (sum_le_sum hy_ge)
    refine ⟨hQtc_sum_ge.trans (by rw [Fin.sum_univ_five]; have := hQtc_le_p 0; have := hQtc_le_p 1; have := hQtc_le_p 2; have := hQtc_le_p 3; have := hQtc_le_p 4; dsimp only [P, o0, o1, o2, o3, o4]; omega), ?_⟩
    have hper : ∀ k : Fin 5, (if Nat.blt 0 (EOpt.p (oV k)) then (nb (remaining M A) (ws k) ∩ Y5).card else 0) + (Qtc k).card ≤
        b2n (Nat.blt 0 (EOpt.p (oV k))) * nY5 := fun k => by
      by_cases hp : 0 < (EOpt.p (oV k))
      · simp only [Nat.blt_eq.mpr hp, ↓reduceIte, b2n, one_mul]
        rw [← card_union_of_disjoint (hQtc_disj k)]
        exact card_le_card (union_subset inter_subset_right ((filter_subset _ _).trans (hY5tc_sub_U.trans hY5_U_sub)))
      · have hq0 : (Qtc k).card = 0 := by have := hQtc_le_p k; omega
        simp only [show Nat.blt 0 (EOpt.p (oV k)) = false by rw [blt_eq_false]; omega, Bool.false_eq_true, ↓reduceIte, b2n, hq0, zero_mul]; omega
    have hsum := sum_le_sum (s := univ) (fun k _ => hper k)
    rw [sum_add_distrib, Fin.sum_univ_five (f := fun k => b2n (Nat.blt 0 (EOpt.p (oV k))) * nY5)] at hsum
    exact (Nat.add_le_add_left hQtc_sum_ge _).trans (hsum.trans_eq (by dsimp only [nPosP, o0, o1, o2, o3, o4]; ring))
  have hkETc_hi : kETc ≤ maxKETc := by
    dsimp only [maxKETc, maxKETcRaw]
    split_ifs with hnp
    · rw [minN_eq]; refine le_min (by omega) ?_
      have hpos_np : 0 < needP := Nat.blt_eq.mp hnp
      exact (Nat.le_div_iff_mul_le hpos_np).mpr (by rw [mul_comm]; exact hneedP_bounds.1)
    · omega
  -- Exact Y5_tc / kEPc / n0 F4-A-pair sum bound and y5TriCap!
  have hY5_acF4_ge : 4 * kETc + 3 * kEPc + 2 * n0 ≤ ∑ y ∈ Y5, (A.filter fun q => q.2 ∈ F4 ∧ y ∈ q.1).card := by
    have hdisj_U0 : Disjoint (Y5_1 ∪ Y5_2 ∪ Y5_3) Y5_0 :=
      disjoint_left.mpr fun y hU h0 => by
        obtain ⟨_, hn1, hn2, hn3⟩ := mem_filter.mp h0
        rcases mem_union.mp hU with h12 | h3
        · rcases mem_union.mp h12 with h1 | h2
          · exact hn1 (mem_filter.mp h1).2
          · exact hn2 (mem_filter.mp h2).2
        · exact hn3 (mem_filter.mp h3).2
    have hun_Y5 : (Y5_1 ∪ Y5_2 ∪ Y5_3) ∪ Y5_0 = Y5 := by
      ext y; simp only [Y5_1, Y5_2, Y5_3, Y5_0, mem_union, mem_filter]; constructor
      · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h; by_cases h1 : is 1 ∈ used c A y
        · exact Or.inl (Or.inl (Or.inl ⟨h, h1⟩))
        · by_cases h2 : is 2 ∈ used c A y
          · exact Or.inl (Or.inl (Or.inr ⟨h, h2⟩))
          · by_cases h3 : is 3 ∈ used c A y
            · exact Or.inl (Or.inr ⟨h, h3⟩)
            · exact Or.inr ⟨h, h1, h2, h3⟩
    rw [← hun_Y5, sum_union hdisj_U0]
    let Y5_pc := (Y5_1 ∪ Y5_2 ∪ Y5_3) \ Y5_tc
    have hun_U : Y5_tc ∪ Y5_pc = Y5_1 ∪ Y5_2 ∪ Y5_3 := union_sdiff_of_subset hY5tc_sub_U
    have hpc_c : Y5_pc.card = kEPc := by
      have h := card_sdiff_add_card_eq_card hY5tc_sub_U; rw [hY5_U_card] at h; exact Nat.eq_sub_of_add_eq (by dsimp only [kETc]; exact h)
    have hdisj_tc_pc : Disjoint Y5_tc Y5_pc := disjoint_sdiff_self_right
    have hsum_U : ∑ y ∈ Y5_1 ∪ Y5_2 ∪ Y5_3, (A.filter fun q => q.2 ∈ F4 ∧ y ∈ q.1).card =
        (∑ y ∈ Y5_tc, (A.filter fun q => q.2 ∈ F4 ∧ y ∈ q.1).card) +
        (∑ y ∈ Y5_pc, (A.filter fun q => q.2 ∈ F4 ∧ y ∈ q.1).card) := by
      conv_lhs => rw [← hun_U]
      exact sum_union hdisj_tc_pc
    rw [hsum_U]
    have hS1 : 4 * kETc ≤ ∑ y ∈ Y5_tc, (A.filter fun q => q.2 ∈ F4 ∧ y ∈ q.1).card := by
      rw [sum_congr rfl fun y hy => (hY5tc_props y hy).2.2, sum_const, smul_eq_mul]; dsimp only [kETc]; omega
    have hacF4_ge : ∀ y ∈ Y5, 4 - td M y ≤ (A.filter fun q => q.2 ∈ F4 ∧ y ∈ q.1).card := fun y hy => by
      have hF4y := hF4_Y y (hY5_sub hy)
      have hsub : F4 ⊆ (A.filter fun q => q.2 ∈ F4 ∧ y ∈ q.1).image Prod.snd ∪ (ti (M := M) y).image c := fun f hf => by
        rcases mem_union.mp (hF4y hf) with htc | hpc
        · obtain ⟨T, hyT, hTc⟩ := mem_tc.mp htc
          exact mem_union_right _ (mem_image.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, hyT⟩, hTc⟩)
        · obtain ⟨q, hqA, hyq, hqc⟩ := mem_pc.mp hpc
          exact mem_union_left _ (mem_image.mpr ⟨q, mem_filter.mpr ⟨hqA, hqc.symm ▸ hf, hyq⟩, hqc⟩)
      have hc := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
      rw [hF4_c, ti_card] at hc; omega
    have hS2 : 3 * kEPc ≤ ∑ y ∈ Y5_pc, (A.filter fun q => q.2 ∈ F4 ∧ y ∈ q.1).card := by
      have h3 : ∀ y ∈ Y5_pc, 3 ≤ (A.filter fun q => q.2 ∈ F4 ∧ y ∈ q.1).card := fun y hy => by
        have hyU := (mem_sdiff.mp hy).1; have hy5 := hY5_U_sub hyU
        have hp := hy5p y hy5; have hF4y := hF4_Y y (hY5_sub hy5)
        have hU3_1 : 1 ≤ (used c A y ∩ U3).card := card_pos.mpr (by
          rcases mem_union.mp hyU with h12 | h3
          · rcases mem_union.mp h12 with h1 | h2
            · exact ⟨is 1, mem_inter.mpr ⟨(mem_filter.mp h1).2, by simp [U3]⟩⟩
            · exact ⟨is 2, mem_inter.mpr ⟨(mem_filter.mp h2).2, by simp [U3]⟩⟩
          · exact ⟨is 3, mem_inter.mpr ⟨(mem_filter.mp h3).2, by simp [U3]⟩⟩)
        have hu5 : 5 ≤ (used c A y).card := by
          have := card_le_card (union_subset hF4y (inter_subset_left (s₂ := U3)))
          rw [card_union_of_disjoint (Disjoint.mono_right inter_subset_right hdisj_FU), hF4_c] at this; omega
        have hdb := d_bound hM y; have huc := used_card hc hA y; have hrs := residual_split hA y
        have := hacF4_ge y hy5; omega
      exact (by rw [← hpc_c, mul_comm, ← smul_eq_mul, ← sum_const] : 3 * kEPc = ∑ _y ∈ Y5_pc, 3).trans_le (sum_le_sum h3)
    have hS3 : 2 * n0 ≤ ∑ y ∈ Y5_0, (A.filter fun q => q.2 ∈ F4 ∧ y ∈ q.1).card := by
      have h2 : ∀ y ∈ Y5_0, 2 ≤ (A.filter fun q => q.2 ∈ F4 ∧ y ∈ q.1).card := fun y hy => by
        have hy5 := (mem_filter.mp hy).1; have hp := hy5p y hy5
        have hdb := d_bound hM y; have huc := used_card hc hA y; have hrs := residual_split hA y
        have hu4 : 4 ≤ (used c A y).card := by rw [← hF4_c]; exact card_le_card (hF4_Y y (hY5_sub hy5))
        have := hacF4_ge y hy5; omega
      exact (by rw [mul_comm, ← smul_eq_mul, ← sum_const] : 2 * n0 = ∑ _y ∈ Y5_0, 2).trans_le (sum_le_sum h2)
    exact Nat.add_le_add (Nat.add_le_add hS1 hS2) hS3
  -- Total F4-A-pair incidences on Y = P + 2 * eAY, and on Y5 >= 2 * eAY
  have hY_acF4_eq : ∑ y ∈ Y, (A.filter fun q => q.2 ∈ F4 ∧ y ∈ q.1).card = P + 2 * eAY := by
    rw [hP_eq]
    let AQY := A.filter fun q => q.2 ∈ F4 ∧ (q.1 ∩ Y).Nonempty
    have hdc : ∑ y ∈ Y, (A.filter fun q => q.2 ∈ F4 ∧ y ∈ q.1).card = ∑ q ∈ AQY, (q.1 ∩ Y).card := by
      have h1 : ∀ y ∈ Y, (A.filter fun q => q.2 ∈ F4 ∧ y ∈ q.1).card = ∑ q ∈ AQY, if y ∈ q.1 then 1 else 0 := fun y hy => by
        rw [card_eq_sum_ones, ← sum_filter]; congr 1; ext q; simp only [AQY, mem_filter]
        exact ⟨fun ⟨hqA, hqF4, hyq⟩ => ⟨⟨hqA, hqF4, y, mem_inter.mpr ⟨hyq, hy⟩⟩, hyq⟩, fun ⟨⟨hqA, hqF4, _⟩, hyq⟩ => ⟨hqA, hqF4, hyq⟩⟩
      have h2 : ∀ q ∈ AQY, (q.1 ∩ Y).card = ∑ y ∈ Y, if y ∈ q.1 then 1 else 0 := fun q _ => by
        rw [card_eq_sum_ones, ← sum_filter]; congr 1; ext y; simp [mem_inter, and_comm]
      rw [sum_congr rfl h1, sum_comm, ← sum_congr rfl h2]
    rw [hdc]
    let AQY_W := AQY.filter fun q => ¬q.1 ⊆ Y
    have hun : AY_F4 ∪ AQY_W = AQY := by
      ext q; simp only [AY_F4, AQY_W, AQY, mem_union, mem_filter]; constructor
      · rintro (⟨hqA, hqF4, hqY⟩ | ⟨⟨hqA, hqF4, hne⟩, _⟩)
        · obtain ⟨v, hv⟩ := card_pos.mp (by rw [pair2 (hA.1 q hqA).1]; omega : 0 < q.1.card)
          exact ⟨hqA, hqF4, v, mem_inter.mpr ⟨hv, hqY hv⟩⟩
        · exact ⟨hqA, hqF4, hne⟩
      · intro ⟨hqA, hqF4, hne⟩
        by_cases hqY : q.1 ⊆ Y; exact Or.inl ⟨hqA, hqF4, hqY⟩; exact Or.inr ⟨⟨hqA, hqF4, hne⟩, hqY⟩
    have hd : Disjoint AY_F4 AQY_W := disjoint_left.mpr fun q h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2.2
    rw [← hun, sum_union hd]
    have hAY_sum : ∑ q ∈ AY_F4, (q.1 ∩ Y).card = 2 * eAY := by
      have h2 : ∀ q ∈ AY_F4, (q.1 ∩ Y).card = 2 := fun q hq => by
        rw [inter_eq_left.mpr (mem_filter.mp hq).2.2, pair2 (hA.1 q (mem_filter.mp hq).1).1]
      rw [sum_congr rfl h2, sum_const, smul_eq_mul]; dsimp only [eAY]; omega
    have hAW_sum : ∑ q ∈ AQY_W, (q.1 ∩ Y).card = ∑ k : Fin 5, (A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card := by
      have hq1 : ∀ q ∈ AQY_W, (q.1 ∩ Y).card = 1 ∧ (q.1 ∩ W).card = 1 := fun q hq => by
        obtain ⟨hqY, hnotY⟩ := mem_filter.mp hq
        obtain ⟨hqA, hqF4, y, hy⟩ := mem_filter.mp hqY
        have hq2 := pair2 (hA.1 q hqA).1
        obtain ⟨v, hvq, hvne⟩ : ∃ v ∈ q.1, v ≠ y := by
          have : 0 < (q.1.erase y).card := by rw [card_erase_of_mem (mem_inter.mp hy).1, hq2]; omega
          obtain ⟨v, hv⟩ := card_pos.mp this; exact ⟨v, (mem_erase.mp hv).2, (mem_erase.mp hv).1⟩
        have hqeq : q.1 = {v, y} := (eq_of_subset_of_card_le (insert_subset hvq (singleton_subset_iff.mpr (mem_inter.mp hy).1)) (by rw [hq2, card_pair hvne])).symm
        have hvW : v ∈ W := by
          rcases mem_union.mp (hun_V ▸ mem_univ v) with h1 | h2
          · rcases mem_insert.mp h1 with rfl | hvY
            · exact absurd (mem_inter.mp hy).1 (hF4_no_xY q hqA hqF4 hvq y (mem_inter.mp hy).2)
            · exact absurd (hqeq ▸ insert_subset hvY (singleton_subset_iff.mpr (mem_inter.mp hy).2)) hnotY
          · exact h2
        have hvy : y ∈ Y := (mem_inter.mp hy).2
        have hv_notY : v ∉ Y := fun h => disjoint_left.mp hdisj_YW h hvW
        have hy_notW : y ∉ W := fun h => disjoint_left.mp hdisj_YW hvy h
        have h1 : q.1 ∩ Y = {y} := by ext z; rw [hqeq]; simp only [mem_inter, mem_insert, mem_singleton]; constructor; rintro ⟨rfl | rfl, hz⟩; exact absurd hz hv_notY; rfl; rintro rfl; exact ⟨Or.inr rfl, hvy⟩
        have h2 : q.1 ∩ W = {v} := by ext z; rw [hqeq]; simp only [mem_inter, mem_insert, mem_singleton]; constructor; rintro ⟨rfl | rfl, hz⟩; rfl; exact absurd hz hy_notW; rintro rfl; exact ⟨Or.inl rfl, hvW⟩
        rw [h1, h2, card_singleton, card_singleton]; exact ⟨rfl, rfl⟩
      rw [sum_congr rfl fun q hq => (hq1 q hq).1, sum_congr rfl fun q hq => (hq1 q hq).2.symm]
      have h2 : ∀ q ∈ AQY_W, (q.1 ∩ W).card = ∑ k : Fin 5, if ws k ∈ q.1 then 1 else 0 := fun q _ => by
        have : (q.1 ∩ W) = W.filter (fun w => w ∈ q.1) := by ext w; simp [mem_inter, and_comm]
        rw [this, card_eq_sum_ones, sum_filter, ny2_sum_W hws_inj hWeq]
      rw [sum_congr rfl h2, sum_comm]
      apply sum_congr rfl; intro k _
      rw [card_eq_sum_ones, ← sum_filter]; congr 1; ext q
      simp only [AQY_W, AQY, mem_filter]; constructor
      · intro ⟨⟨⟨hqA, hqF4, hne⟩, _⟩, hwk⟩; exact ⟨hqA, hqF4, hwk, hne⟩
      · intro ⟨hqA, hqF4, hwk, hne⟩
        exact ⟨⟨⟨hqA, hqF4, hne⟩, fun hsub => disjoint_left.mp hdisj_YW (hsub hwk) (hws_W k)⟩, hwk⟩
    rw [hAY_sum, hAW_sum]; omega
  have hY5_acF4_2e : 2 * eAY ≤ ∑ y ∈ Y5, (A.filter fun q => q.2 ∈ F4 ∧ y ∈ q.1).card := by
    have hdc : 2 * eAY = ∑ y ∈ Y5, (AY_F4.filter fun q => y ∈ q.1).card := by
      have h1 : ∀ y ∈ Y5, (AY_F4.filter fun q => y ∈ q.1).card = ∑ q ∈ AY_F4, if y ∈ q.1 then 1 else 0 := fun y _ => by
        rw [card_eq_sum_ones, ← sum_filter]
      have h2 : ∀ q ∈ AY_F4, ∑ y ∈ Y5, (if y ∈ q.1 then 1 else 0) = 2 := fun q hq => by
        rw [← sum_filter, ← card_eq_sum_ones]
        have : Y5.filter (fun y => y ∈ q.1) = q.1 := by ext y; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hAY_sub_Y5 q hq h, h⟩⟩
        rw [this, pair2 (hA.1 q (mem_filter.mp hq).1).1]
      rw [sum_congr rfl h1, sum_comm, sum_congr rfl h2, sum_const, smul_eq_mul]; dsimp only [eAY]; omega
    rw [hdc]; exact sum_le_sum fun y _ => card_le_card fun q hq => by
      obtain ⟨hqAY, hyq⟩ := mem_filter.mp hq; obtain ⟨hqA, hqF4, _⟩ := mem_filter.mp hqAY
      exact mem_filter.mpr ⟨hqA, hqF4, hyq⟩
  have h432_le : 4 * kETc + 3 * kEPc + 2 * n0 ≤ P + 2 * eAY :=
    hY5_acF4_ge.trans ((sum_le_sum_of_subset hY5_sub).trans hY_acF4_eq.le)
  have hR0S_Y5_le : ∑ T ∈ R0S, (T.1 ∩ Y5).card ≤ 4 * nY5 - maxN (2 * eAY) (4 * kETc + 3 * kEPc + 2 * n0) := by
    have hdc : ∑ T ∈ R0S, (T.1 ∩ Y5).card = ∑ y ∈ Y5, (R0S.filter fun T => y ∈ T.1).card := by
      have h1 : ∀ T ∈ R0S, (T.1 ∩ Y5).card = ∑ y ∈ Y5, if y ∈ T.1 then 1 else 0 := fun T _ => by
        rw [card_eq_sum_ones, ← sum_filter]; congr 1; ext y; simp [mem_inter, and_comm]
      have h2 : ∀ y ∈ Y5, (R0S.filter fun T => y ∈ T.1).card = ∑ T ∈ R0S, if y ∈ T.1 then 1 else 0 := fun y _ => by
        rw [card_eq_sum_ones, ← sum_filter]
      rw [sum_congr rfl h1, sum_comm, ← sum_congr rfl h2]
    have hper : ∀ y ∈ Y5, (R0S.filter fun T => y ∈ T.1).card + (A.filter fun q => q.2 ∈ F4 ∧ y ∈ q.1).card ≤ 4 := fun y _ => by
      have hdisj : Disjoint ((R0S.filter fun T => y ∈ T.1).image c) ((A.filter fun q => q.2 ∈ F4 ∧ y ∈ q.1).image Prod.snd) :=
        disjoint_left.mpr fun f hf1 hf2 => by
          obtain ⟨T, hT, rfl⟩ := mem_image.mp hf1; obtain ⟨q, hq, hqc⟩ := mem_image.mp hf2
          exact disjoint_left.mp ((hA.1 q (mem_filter.mp hq).1).2 T hqc.symm) (mem_filter.mp hT).2 (mem_filter.mp hq).2.2
      have hinjT : Set.InjOn c (R0S.filter (fun T => y ∈ T.1) : Set ↑(Triples M)) := fun T1 h1 T2 h2 heq => by
        by_contra hne; exact hc T1 T2 hne ⟨y, mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩⟩ heq
      have hinjA : Set.InjOn Prod.snd (A.filter (fun q => q.2 ∈ F4 ∧ y ∈ q.1) : Set Entry) := fun q1 h1 q2 h2 heq => by
        by_contra hne
        exact disjoint_left.mp ((hA.2 q1 (mem_filter.mp h1).1 q2 (mem_filter.mp h2).1 hne).2 heq) (mem_filter.mp h1).2.2 (mem_filter.mp h2).2.2
      have hsub : (R0S.filter fun T => y ∈ T.1).image c ∪ (A.filter fun q => q.2 ∈ F4 ∧ y ∈ q.1).image Prod.snd ⊆ F4 :=
        union_subset (image_subset_iff.mpr fun T hT => (mem_filter.mp (mem_filter.mp hT).1).2)
          (image_subset_iff.mpr fun q hq => (mem_filter.mp hq).2.1)
      have := card_le_card hsub
      rw [card_union_of_disjoint hdisj, card_image_of_injOn hinjT, card_image_of_injOn hinjA, hF4_c] at this; exact this
    have hsum := sum_le_sum hper
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← hdc] at hsum
    rw [maxN_eq]; dsimp only [nY5] at hsum ⊢; omega
  -- U3-A-pair bounds on Y: exAcU3, wAvailU3, w012U3Cap, eAYU3!
  let AY_U3 := A.filter fun q => q.2 ∈ U3 ∧ q.1 ⊆ Y
  let eAY_U3_act := AY_U3.card
  let rmV (k : Fin 5) : Nat := (EOpt.ma (oV k)) - (EOpt.ba (oV k)) - (EOpt.p (oV k))
  let wAvailU3 := rmV 0 + rmV 1 + rmV 2 + rmV 3 + rmV 4
  let w012U3Cap := (if bit (UOpt.u u0) 2 then minN 1 (rmV 0) else 0) + (if bit (UOpt.u u1) 2 then minN 1 (rmV 1) else 0) + (if bit (UOpt.u u2) 2 then minN 1 (rmV 2) else 0)
  have hAY_U3_bound : (∑ y ∈ Y, (A.filter fun q => q.2 ∈ U3 ∧ y ∈ q.1).card) ≤ wAvailU3 + 2 * eAY_U3_act := by
    let S := A.filter fun q => q.2 ∈ U3 ∧ (q.1 ∩ Y).Nonempty
    have hdc : ∑ y ∈ Y, (A.filter fun q => q.2 ∈ U3 ∧ y ∈ q.1).card = ∑ q ∈ S, (q.1 ∩ Y).card := by
      have h1 : ∀ y ∈ Y, (A.filter fun q => q.2 ∈ U3 ∧ y ∈ q.1).card = ∑ q ∈ S, if y ∈ q.1 then 1 else 0 := fun y hy => by
        rw [card_eq_sum_ones, ← sum_filter]; congr 1; ext q; simp only [S, mem_filter]
        exact ⟨fun ⟨hqA, hqU, hyq⟩ => ⟨⟨hqA, hqU, y, mem_inter.mpr ⟨hyq, hy⟩⟩, hyq⟩, fun ⟨⟨hqA, hqU, _⟩, hyq⟩ => ⟨hqA, hqU, hyq⟩⟩
      have h2 : ∀ q ∈ S, (q.1 ∩ Y).card = ∑ y ∈ Y, if y ∈ q.1 then 1 else 0 := fun q _ => by
        rw [card_eq_sum_ones, ← sum_filter]; congr 1; ext y; simp [mem_inter, and_comm]
      rw [sum_congr rfl h1, sum_comm, ← sum_congr rfl h2]
    rw [hdc]
    let SY := S.filter fun q => q.1 ⊆ Y
    let SW := S.filter fun q => ¬q.1 ⊆ Y
    rw [show S = SY ∪ SW from by ext q; simp only [SY, SW, mem_union, mem_filter]; exact ⟨fun h => by by_cases hp : q.1 ⊆ Y; exact Or.inl ⟨h, hp⟩; exact Or.inr ⟨h, hp⟩, by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h⟩, sum_union (disjoint_filter.mpr fun _ _ a b => b a)]
    have hSY_le : ∑ q ∈ SY, (q.1 ∩ Y).card ≤ 2 * eAY_U3_act := by
      have hsub : SY ⊆ AY_U3 := fun q hq => by
        have h1 := mem_filter.mp (mem_filter.mp hq).1
        exact mem_filter.mpr ⟨h1.1, h1.2.1, (mem_filter.mp hq).2⟩
      have h2 : ∀ q ∈ SY, (q.1 ∩ Y).card ≤ 2 := fun q hq =>
        (card_le_card inter_subset_left).trans (pair2 (hA.1 q (mem_filter.mp (mem_filter.mp hq).1).1).1).le
      exact (sum_le_sum h2).trans (by rw [sum_const, smul_eq_mul]; have := card_le_card hsub; dsimp only [eAY_U3_act]; omega)
    have hSW_le : ∑ q ∈ SW, (q.1 ∩ Y).card ≤ wAvailU3 := by
      have hq1 : ∀ q ∈ SW, (q.1 ∩ Y).card ≤ ∑ k : Fin 5, if ws k ∈ q.1 then 1 else 0 := fun q hq => by
        obtain ⟨hqS, hnotY⟩ := mem_filter.mp hq
        obtain ⟨hqA, hqU3, y, hy⟩ := mem_filter.mp hqS
        have hq2 := pair2 (hA.1 q hqA).1
        obtain ⟨v, hvq, hvne⟩ : ∃ v ∈ q.1, v ≠ y := by
          have : 0 < (q.1.erase y).card := by rw [card_erase_of_mem (mem_inter.mp hy).1, hq2]; omega
          obtain ⟨v, hv⟩ := card_pos.mp this; exact ⟨v, (mem_erase.mp hv).2, (mem_erase.mp hv).1⟩
        have hqeq : q.1 = {v, y} := (eq_of_subset_of_card_le (insert_subset hvq (singleton_subset_iff.mpr (mem_inter.mp hy).1)) (by rw [hq2, card_pair hvne])).symm
        have hnot_x : v ≠ x := fun h => by
          subst v
          have hsub3 : ({({x, ws 0}, is 0), ({x, ws 1}, is 1), ({x, ws 2}, is 2)} : Finset Entry) ⊆ ai A x := by
            intro e he; rcases (show e = ({x, ws 0}, is 0) ∨ e = ({x, ws 1}, is 1) ∨ e = ({x, ws 2}, is 2) by simpa using he) with rfl | rfl | rfl
            · exact mem_filter.mpr ⟨hAxw0, by simp⟩
            · exact mem_filter.mpr ⟨hAxw1, by simp⟩
            · exact mem_filter.mpr ⟨hAxw2, by simp⟩
          have hne01 : (({x, ws 0} : B), is 0) ≠ ({x, ws 1}, is 1) := fun h => his_inj.ne (by decide) (congrArg Prod.snd h)
          have hne02 : (({x, ws 0} : B), is 0) ≠ ({x, ws 2}, is 2) := fun h => his_inj.ne (by decide) (congrArg Prod.snd h)
          have hne12 : (({x, ws 1} : B), is 1) ≠ ({x, ws 2}, is 2) := fun h => his_inj.ne (by decide) (congrArg Prod.snd h)
          have hc3 : ({({x, ws 0}, is 0), ({x, ws 1}, is 1), ({x, ws 2}, is 2)} : Finset Entry).card = 3 := by
            rw [card_insert_of_notMem (by simp [hne01, hne02]), card_pair hne12]
          have heqA := eq_of_subset_of_card_le hsub3 (by rw [hc3, ai_card, hacx])
          have hqin : q ∈ ({({x, ws 0}, is 0), ({x, ws 1}, is 1), ({x, ws 2}, is 2)} : Finset Entry) := heqA ▸ mem_filter.mpr ⟨hqA, hvq⟩
          rcases (show q = ({x, ws 0}, is 0) ∨ q = ({x, ws 1}, is 1) ∨ q = ({x, ws 2}, is 2) by simpa using hqin) with rfl | rfl | rfl
          · exact disjoint_left.mp hdisj_YW (mem_inter.mp hy).2 ((show y = x ∨ y = ws 0 by simpa using (mem_inter.mp hy).1).resolve_left (fun h => hxY (h ▸ (mem_inter.mp hy).2)) ▸ hws_W 0)
          · exact disjoint_left.mp hdisj_YW (mem_inter.mp hy).2 ((show y = x ∨ y = ws 1 by simpa using (mem_inter.mp hy).1).resolve_left (fun h => hxY (h ▸ (mem_inter.mp hy).2)) ▸ hws_W 1)
          · exact disjoint_left.mp hdisj_YW (mem_inter.mp hy).2 ((show y = x ∨ y = ws 2 by simpa using (mem_inter.mp hy).1).resolve_left (fun h => hxY (h ▸ (mem_inter.mp hy).2)) ▸ hws_W 2)
        have hvW : v ∈ W := by
          rcases mem_union.mp (hun_V ▸ mem_univ v) with h1 | h2
          · rcases mem_insert.mp h1 with rfl | hvY
            · exact absurd rfl hnot_x
            · exact absurd (hqeq ▸ insert_subset hvY (singleton_subset_iff.mpr (mem_inter.mp hy).2)) hnotY
          · exact h2
        have hv_notY : v ∉ Y := fun h => disjoint_left.mp hdisj_YW h hvW
        have hcY1 : (q.1 ∩ Y).card = 1 := by
          have : q.1 ∩ Y = {y} := by ext z; rw [hqeq]; simp only [mem_inter, mem_insert, mem_singleton]; constructor; rintro ⟨rfl | rfl, hz⟩; exact absurd hz hv_notY; rfl; rintro rfl; exact ⟨Or.inr rfl, (mem_inter.mp hy).2⟩
          rw [this, card_singleton]
        rw [hcY1]
        have ⟨k, hk⟩ : ∃ k : Fin 5, ws k = v := by
          dsimp only [W] at hvW; rw [hWeq] at hvW; rcases (show v = ws 0 ∨ v = ws 1 ∨ v = ws 2 ∨ v = ws 3 ∨ v = ws 4 by simpa using hvW) with rfl | rfl | rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
          · exact ⟨4, rfl⟩
        exact le_trans (le_of_eq (if_pos (hk.symm ▸ hvq)).symm) (single_le_sum (f := fun i : Fin 5 => if ws i ∈ q.1 then 1 else 0) (fun _ _ => Nat.zero_le _) (mem_univ k))
      refine (sum_le_sum hq1).trans ?_; rw [sum_comm]
      have hk_le : ∀ k : Fin 5, (∑ q ∈ SW, if ws k ∈ q.1 then 1 else 0) ≤ rmV k := fun k => by
        rw [← sum_filter, ← card_eq_sum_ones]
        let SU := SW.filter fun q => ws k ∈ q.1
        let SF := A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty
        let SX := A.filter fun q => x ∈ q.1 ∧ ws k ∈ q.1
        have hSU_sub : SU ⊆ ai A (ws k) := fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).1, (mem_filter.mp hq).2⟩
        have hSF_sub : SF ⊆ ai A (ws k) := fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.2.1⟩
        have hSX_sub : SX ⊆ ai A (ws k) := fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.2⟩
        have hd_UF : Disjoint SU SF := disjoint_left.mpr fun q h1 h2 =>
          disjoint_left.mp hdisj_FU (mem_filter.mp h2).2.1 (mem_filter.mp (mem_filter.mp (mem_filter.mp h1).1).1).2.1
        have hd_UX : Disjoint SU SX := disjoint_left.mpr fun q h1 h2 => by
          have hqA := (mem_filter.mp h2).1
          have hqeq : q.1 = {x, ws k} := (eq_of_subset_of_card_le (insert_subset (mem_filter.mp h2).2.1 (singleton_subset_iff.mpr (mem_filter.mp h2).2.2))
            (by rw [pair2 (hA.1 q hqA).1, card_pair (fun (h : x = ws k) => hxW (h.symm ▸ hws_W k))])).symm
          obtain ⟨y, hy⟩ := (mem_filter.mp (mem_filter.mp (mem_filter.mp h1).1).1).2.2
          rw [hqeq] at hy; rcases (show y = x ∨ y = ws k by simpa using (mem_inter.mp hy).1) with rfl | rfl
          · exact hxY (mem_inter.mp hy).2
          · exact disjoint_left.mp hdisj_YW (mem_inter.mp hy).2 (hws_W k)
        have hd_FX : Disjoint SF SX := disjoint_left.mpr fun q h1 h2 => by
          obtain ⟨y, hy⟩ := (mem_filter.mp h1).2.2.2
          exact hF4_no_xY q (mem_filter.mp h1).1 (mem_filter.mp h1).2.1 (mem_filter.mp h2).2.1 y (mem_inter.mp hy).2 (mem_inter.mp hy).1
        have hSX_ge : (EOpt.ba (oV k)) ≤ SX.card := by
          rw [(hV k).2.2.2.2.2.2.2.1]
          fin_cases k
          · exact card_pos.mpr ⟨({x, ws 0}, is 0), mem_filter.mpr ⟨hAxw0, by simp, by simp⟩⟩
          · exact card_pos.mpr ⟨({x, ws 1}, is 1), mem_filter.mpr ⟨hAxw1, by simp, by simp⟩⟩
          · exact card_pos.mpr ⟨({x, ws 2}, is 2), mem_filter.mpr ⟨hAxw2, by simp, by simp⟩⟩
          · exact Nat.zero_le _
          · exact Nat.zero_le _
        have htot := card_le_card (union_subset (union_subset hSU_sub hSF_sub) hSX_sub)
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd_UX, hd_FX⟩), card_union_of_disjoint hd_UF, ai_card] at htot
        have hSF_eq : SF.card = (EOpt.p (oV k)) := ((hV k).2.2.2.1).symm
        have hac_ma := (hV k).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have h1 : SU.card + (EOpt.p (oV k)) + (EOpt.ba (oV k)) ≤ (EOpt.ma (oV k)) :=
          (Nat.add_le_add (Nat.add_le_add_left hSF_eq.ge _) hSX_ge).trans (htot.trans hac_ma)
        dsimp only [rmV]; exact Nat.le_sub_of_add_le (Nat.le_sub_of_add_le h1)
      rw [Fin.sum_univ_five]; have := hk_le 0; have := hk_le 1; have := hk_le 2; have := hk_le 3; have := hk_le 4
      dsimp only [wAvailU3]; omega
    exact (Nat.add_le_add hSY_le hSW_le).trans_eq (Nat.add_comm _ _)
  have hY_acU3_ex :
      let exAc0 := if csz3 == 1 then kE0 + kE1 - kETc + maxN cov2 kE2 else kEPc
      let exAc1 := if ex0 == 0 then maxN exAc0 ((cov0 - (t1m + 1)) + (if csz3 == 1 then maxN cov2 kE2 else 0)) else exAc0
      let exAcU3 := if ex1 == 0 then maxN exAc1 ((cov1 - (t2m + 1)) + (if csz3 == 1 then maxN cov2 kE2 else 0)) else exAc1
      exAcU3 ≤ ∑ y ∈ Y, (A.filter fun q => q.2 ∈ U3 ∧ y ∈ q.1).card ∧
      kEPc ≤ ∑ y ∈ Y5, (A.filter fun q => q.2 ∈ U3 ∧ y ∈ q.1).card ∧
      (csz3 = 1 → (maxN cov2 kE2 - w012U3Cap + 1) / 2 ≤ eAY_U3_act) := by
    let cov2' := maxN cov2 kE2
    have hcov2'_le : cov2' ≤ covY 2 := by dsimp only [cov2']; rw [maxN_eq]; exact max_le hcov2_le hkE2_le_covY2
    have h_is3_A : csz3 = 1 → cov2' ≤ ∑ y ∈ Y, (A.filter fun q => q.2 = is 3 ∧ y ∈ q.1).card := fun h1 => by
      have hc1 : csz c (is 3) = 1 := by
        have hcs1 : min 2 (csz c (is 3)) = 1 := hcsz3_def.symm.trans h1
        have hp := hpos (is 3)
        generalize csz c (is 3) = m at hcs1 hp ⊢; omega
      have hsub : Y.filter (fun y => is 3 ∈ used c A y) ⊆ Y.filter (fun y => 1 ≤ (A.filter fun q => q.2 = is 3 ∧ y ∈ q.1).card) := fun y hy => by
        refine mem_filter.mpr ⟨(mem_filter.mp hy).1, ?_⟩
        rcases mem_union.mp (mem_filter.mp hy).2 with htc | hpc
        · obtain ⟨T, hyT, hTc⟩ := mem_tc.mp htc
          obtain ⟨Z, hZ⟩ := card_eq_one.mp hc1
          have hT0 : T = T0 := by
            have a1 : T ∈ cblk c (is 3) := mem_filter.mpr ⟨mem_attach _ _, hTc⟩
            have a2 : T0 ∈ cblk c (is 3) := mem_filter.mpr ⟨mem_attach _ _, hT0c⟩
            rw [hZ, mem_singleton] at a1 a2; exact a1.trans a2.symm
          rw [hT0, hT0_eq] at hyT
          rcases (show y = x ∨ y = ws 3 ∨ y = ws 4 by simpa using hyT) with rfl | rfl | rfl
          · exact absurd (mem_filter.mp hy).1 hxY
          · exact absurd (hws_W 3) (disjoint_left.mp hdisj_YW (mem_filter.mp hy).1)
          · exact absurd (hws_W 4) (disjoint_left.mp hdisj_YW (mem_filter.mp hy).1)
        · obtain ⟨q, hqA, hyq, hqc⟩ := mem_pc.mp hpc
          exact card_pos.mpr ⟨q, mem_filter.mpr ⟨hqA, hqc, hyq⟩⟩
      exact hcov2'_le.trans ((card_le_card hsub).trans (by
        rw [card_eq_sum_ones]; exact (sum_le_sum fun y hy => (mem_filter.mp hy).2).trans (sum_le_sum_of_subset (filter_subset _ _))))
    have h_is1_A : ex0 = 0 → cov0 - (t1m + 1) ≤ ∑ y ∈ Y, (A.filter fun q => q.2 = is 1 ∧ y ∈ q.1).card := fun h0 => by
      have hc1 := hex0_eq1 h0
      have hsub : (Y.filter (fun y => is 1 ∈ used c A y)) \ (B1.1 ∩ Y) ⊆ Y.filter (fun y => 1 ≤ (A.filter fun q => q.2 = is 1 ∧ y ∈ q.1).card) := fun y hy => by
        obtain ⟨hy1, hnotB1⟩ := mem_sdiff.mp hy
        refine mem_filter.mpr ⟨(mem_filter.mp hy1).1, ?_⟩
        rcases mem_union.mp (mem_filter.mp hy1).2 with htc | hpc
        · obtain ⟨T, hyT, hTc⟩ := mem_tc.mp htc
          obtain ⟨Z, hZ⟩ := card_eq_one.mp hc1
          have hTB : T = B1 := by
            have a1 : T ∈ cblk c (is 1) := mem_filter.mpr ⟨mem_attach _ _, hTc⟩
            have a2 : B1 ∈ cblk c (is 1) := mem_filter.mpr ⟨mem_attach _ _, hB1c⟩
            rw [hZ, mem_singleton] at a1 a2; exact a1.trans a2.symm
          exact absurd (mem_inter.mpr ⟨hTB ▸ hyT, (mem_filter.mp hy1).1⟩) hnotB1
        · obtain ⟨q, hqA, hyq, hqc⟩ := mem_pc.mp hpc
          exact card_pos.mpr ⟨q, mem_filter.mpr ⟨hqA, hqc, hyq⟩⟩
      have hdiff : covY 0 - (t1m + 1) ≤ ((Y.filter (fun y => is 1 ∈ used c A y)) \ (B1.1 ∩ Y)).card := by
        have h1 := card_sdiff_add_card_inter (Y.filter (fun y => is 1 ∈ used c A y)) (B1.1 ∩ Y)
        have hle := (card_le_card (inter_subset_right (s₁ := Y.filter (fun y => is 1 ∈ used c A y)) (s₂ := B1.1 ∩ Y))).trans hB1Y_c.2
        exact Nat.sub_le_of_le_add (h1.symm.trans_le (Nat.add_le_add_left hle _))
      exact (Nat.sub_le_sub_right hcov0_le (t1m + 1)).trans (hdiff.trans ((card_le_card hsub).trans (by
        rw [card_eq_sum_ones]; exact (sum_le_sum fun y hy => (mem_filter.mp hy).2).trans (sum_le_sum_of_subset (filter_subset _ _)))))
    have h_is2_A : ex1 = 0 → cov1 - (t2m + 1) ≤ ∑ y ∈ Y, (A.filter fun q => q.2 = is 2 ∧ y ∈ q.1).card := fun h0 => by
      have hc1 := hex1_eq1 h0
      have hsub : (Y.filter (fun y => is 2 ∈ used c A y)) \ (B2.1 ∩ Y) ⊆ Y.filter (fun y => 1 ≤ (A.filter fun q => q.2 = is 2 ∧ y ∈ q.1).card) := fun y hy => by
        obtain ⟨hy2, hnotB2⟩ := mem_sdiff.mp hy
        refine mem_filter.mpr ⟨(mem_filter.mp hy2).1, ?_⟩
        rcases mem_union.mp (mem_filter.mp hy2).2 with htc | hpc
        · obtain ⟨T, hyT, hTc⟩ := mem_tc.mp htc
          obtain ⟨Z, hZ⟩ := card_eq_one.mp hc1
          have hTB : T = B2 := by
            have a1 : T ∈ cblk c (is 2) := mem_filter.mpr ⟨mem_attach _ _, hTc⟩
            have a2 : B2 ∈ cblk c (is 2) := mem_filter.mpr ⟨mem_attach _ _, hB2c⟩
            rw [hZ, mem_singleton] at a1 a2; exact a1.trans a2.symm
          exact absurd (mem_inter.mpr ⟨hTB ▸ hyT, (mem_filter.mp hy2).1⟩) hnotB2
        · obtain ⟨q, hqA, hyq, hqc⟩ := mem_pc.mp hpc
          exact card_pos.mpr ⟨q, mem_filter.mpr ⟨hqA, hqc, hyq⟩⟩
      have hdiff : covY 1 - (t2m + 1) ≤ ((Y.filter (fun y => is 2 ∈ used c A y)) \ (B2.1 ∩ Y)).card := by
        have h1 := card_sdiff_add_card_inter (Y.filter (fun y => is 2 ∈ used c A y)) (B2.1 ∩ Y)
        have hle := (card_le_card (inter_subset_right (s₁ := Y.filter (fun y => is 2 ∈ used c A y)) (s₂ := B2.1 ∩ Y))).trans hB2Y_c.2
        exact Nat.sub_le_of_le_add (h1.symm.trans_le (Nat.add_le_add_left hle _))
      exact (Nat.sub_le_sub_right hcov1_le (t2m + 1)).trans (hdiff.trans ((card_le_card hsub).trans (by
        rw [card_eq_sum_ones]; exact (sum_le_sum fun y hy => (mem_filter.mp hy).2).trans (sum_le_sum_of_subset (filter_subset _ _)))))
    have hsplit3 : ∀ y : V, (A.filter fun q => q.2 ∈ U3 ∧ y ∈ q.1).card =
        (A.filter fun q => q.2 = is 1 ∧ y ∈ q.1).card + (A.filter fun q => q.2 = is 2 ∧ y ∈ q.1).card + (A.filter fun q => q.2 = is 3 ∧ y ∈ q.1).card := fun y => by
      have hun : (A.filter fun q => q.2 = is 1 ∧ y ∈ q.1) ∪ (A.filter fun q => q.2 = is 2 ∧ y ∈ q.1) ∪ (A.filter fun q => q.2 = is 3 ∧ y ∈ q.1) =
          A.filter fun q => q.2 ∈ U3 ∧ y ∈ q.1 := by
        ext q; simp only [mem_union, mem_filter, U3, mem_insert, mem_singleton]; exact ⟨by rintro ((⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩); exact ⟨h1, Or.inl h2, h3⟩; exact ⟨h1, Or.inr (Or.inl h2), h3⟩; exact ⟨h1, Or.inr (Or.inr h2), h3⟩, by rintro ⟨h1, h2 | h2 | h2, h3⟩; exact Or.inl (Or.inl ⟨h1, h2, h3⟩); exact Or.inl (Or.inr ⟨h1, h2, h3⟩); exact Or.inr ⟨h1, h2, h3⟩⟩
      rw [← hun, card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_left.mpr fun q h1 h3 => his_inj.ne (by decide) ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h3).2.1),
          disjoint_left.mpr fun q h2 h3 => his_inj.ne (by decide) ((mem_filter.mp h2).2.1.symm.trans (mem_filter.mp h3).2.1)⟩),
          card_union_of_disjoint (disjoint_left.mpr fun q h1 h2 => his_inj.ne (by decide) ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1))]
    have hsum3 : ∑ y ∈ Y, (A.filter fun q => q.2 ∈ U3 ∧ y ∈ q.1).card =
        (∑ y ∈ Y, (A.filter fun q => q.2 = is 1 ∧ y ∈ q.1).card) + (∑ y ∈ Y, (A.filter fun q => q.2 = is 2 ∧ y ∈ q.1).card) +
        (∑ y ∈ Y, (A.filter fun q => q.2 = is 3 ∧ y ∈ q.1).card) := by
      simp_rw [hsplit3]; rw [sum_add_distrib, sum_add_distrib]
    have hpc12 : ∀ y ∈ (Y5_1 ∪ Y5_2) \ Y5_tc, 1 ≤ (A.filter fun q => q.2 = is 1 ∧ y ∈ q.1).card + (A.filter fun q => q.2 = is 2 ∧ y ∈ q.1).card := fun y hy => by
      obtain ⟨hy12, hntc⟩ := mem_sdiff.mp hy
      rcases mem_union.mp hy12 with h1 | h2
      · rcases mem_union.mp (mem_filter.mp h1).2 with htc | hpc
        · obtain ⟨T, hyT, hTc⟩ := mem_tc.mp htc
          exact absurd (mem_filter.mpr ⟨mem_union_left _ hy12, T, by simp [U3, hTc], hyT⟩) hntc
        · obtain ⟨q, hqA, hyq, hqc⟩ := mem_pc.mp hpc
          exact Nat.le_add_right_of_le (card_pos.mpr ⟨q, mem_filter.mpr ⟨hqA, hqc, hyq⟩⟩)
      · rcases mem_union.mp (mem_filter.mp h2).2 with htc | hpc
        · obtain ⟨T, hyT, hTc⟩ := mem_tc.mp htc
          exact absurd (mem_filter.mpr ⟨mem_union_left _ hy12, T, by simp [U3, hTc], hyT⟩) hntc
        · obtain ⟨q, hqA, hyq, hqc⟩ := mem_pc.mp hpc
          exact Nat.le_add_left_of_le (card_pos.mpr ⟨q, mem_filter.mpr ⟨hqA, hqc, hyq⟩⟩)
    have hpc_all : kEPc ≤ ∑ y ∈ Y5, (A.filter fun q => q.2 ∈ U3 ∧ y ∈ q.1).card := by
      let Y5_pc := (Y5_1 ∪ Y5_2 ∪ Y5_3) \ Y5_tc
      have hpc_c : Y5_pc.card = kEPc := by
        have h := card_sdiff_add_card_eq_card hY5tc_sub_U; rw [hY5_U_card] at h; exact Nat.eq_sub_of_add_eq (by dsimp only [kETc]; exact h)
      have h1 : ∀ y ∈ Y5_pc, 1 ≤ (A.filter fun q => q.2 ∈ U3 ∧ y ∈ q.1).card := fun y hy => by
        obtain ⟨hyU, hntc⟩ := mem_sdiff.mp hy
        rcases mem_union.mp hyU with h12 | h3
        · rcases mem_union.mp h12 with h1 | h2
          · rcases mem_union.mp (mem_filter.mp h1).2 with htc | hpc
            · obtain ⟨T, hyT, hTc⟩ := mem_tc.mp htc; exact absurd (mem_filter.mpr ⟨hyU, T, by simp [U3, hTc], hyT⟩) hntc
            · obtain ⟨q, hqA, hyq, hqc⟩ := mem_pc.mp hpc; exact card_pos.mpr ⟨q, mem_filter.mpr ⟨hqA, by simp [U3, hqc], hyq⟩⟩
          · rcases mem_union.mp (mem_filter.mp h2).2 with htc | hpc
            · obtain ⟨T, hyT, hTc⟩ := mem_tc.mp htc; exact absurd (mem_filter.mpr ⟨hyU, T, by simp [U3, hTc], hyT⟩) hntc
            · obtain ⟨q, hqA, hyq, hqc⟩ := mem_pc.mp hpc; exact card_pos.mpr ⟨q, mem_filter.mpr ⟨hqA, by simp [U3, hqc], hyq⟩⟩
        · rcases mem_union.mp (mem_filter.mp h3).2 with htc | hpc
          · obtain ⟨T, hyT, hTc⟩ := mem_tc.mp htc; exact absurd (mem_filter.mpr ⟨hyU, T, by simp [U3, hTc], hyT⟩) hntc
          · obtain ⟨q, hqA, hyq, hqc⟩ := mem_pc.mp hpc; exact card_pos.mpr ⟨q, mem_filter.mpr ⟨hqA, by simp [U3, hqc], hyq⟩⟩
      exact (by rw [← hpc_c, card_eq_sum_ones] : kEPc = ∑ _y ∈ Y5_pc, 1).trans_le ((sum_le_sum h1).trans (sum_le_sum_of_subset (sdiff_subset.trans hY5_U_sub)))
    have hex0_le : (if csz3 == 1 then kE0 + kE1 - kETc + cov2' else kEPc) ≤ ∑ y ∈ Y, (A.filter fun q => q.2 ∈ U3 ∧ y ∈ q.1).card := by
      split_ifs with h1
      · have hc1 : csz3 = 1 := beq_iff_eq.mp h1
        have h3 := h_is3_A hc1
        have h12_c : kE0 + kE1 - kETc ≤ ((Y5_1 ∪ Y5_2) \ Y5_tc).card := by
          have := card_sdiff_add_card_inter (Y5_1 ∪ Y5_2) Y5_tc
          have hle := card_le_card (inter_subset_right (s₁ := Y5_1 ∪ Y5_2) (s₂ := Y5_tc))
          rw [card_union_of_disjoint hY5_123_disj.1] at this; dsimp only [kETc]; omega
        have h12_sum : ((Y5_1 ∪ Y5_2) \ Y5_tc).card ≤ (∑ y ∈ Y, (A.filter fun q => q.2 = is 1 ∧ y ∈ q.1).card) +
            (∑ y ∈ Y, (A.filter fun q => q.2 = is 2 ∧ y ∈ q.1).card) := by
          rw [← sum_add_distrib, card_eq_sum_ones]
          exact (sum_le_sum hpc12).trans (sum_le_sum_of_subset ((sdiff_subset.trans (union_subset (filter_subset _ _) (filter_subset _ _))).trans hY5_sub))
        rw [hsum3]; omega
      · exact hpc_all.trans (sum_le_sum_of_subset hY5_sub)
    refine ⟨?_, hpc_all, ?_⟩
    · have hex1_le : (if ex0 == 0 then maxN (if csz3 == 1 then kE0 + kE1 - kETc + cov2' else kEPc) ((cov0 - (t1m + 1)) + (if csz3 == 1 then cov2' else 0)) else (if csz3 == 1 then kE0 + kE1 - kETc + cov2' else kEPc)) ≤ ∑ y ∈ Y, (A.filter fun q => q.2 ∈ U3 ∧ y ∈ q.1).card := by
        by_cases he0 : (ex0 == 0) = true
        · rw [if_pos he0, maxN_eq]; refine max_le hex0_le ?_
          have h1 := h_is1_A (beq_iff_eq.mp he0)
          by_cases hcs : (csz3 == 1) = true
          · rw [if_pos hcs, hsum3]; have h3 := h_is3_A (beq_iff_eq.mp hcs); omega
          · rw [if_neg hcs, hsum3]; omega
        · rw [if_neg he0]; exact hex0_le
      by_cases he1 : (ex1 == 0) = true
      · rw [if_pos he1, maxN_eq]; refine max_le hex1_le ?_
        have h2 := h_is2_A (beq_iff_eq.mp he1)
        by_cases hcs : (csz3 == 1) = true
        · rw [if_pos hcs, hsum3]; have h3 := h_is3_A (beq_iff_eq.mp hcs); omega
        · rw [if_neg hcs, hsum3]; omega
      · rw [if_neg he1]; exact hex1_le
    · intro h1
      have h3 := h_is3_A h1
      let S3 := A.filter fun q => q.2 = is 3 ∧ (q.1 ∩ Y).Nonempty
      have hdc3 : ∑ y ∈ Y, (A.filter fun q => q.2 = is 3 ∧ y ∈ q.1).card = ∑ q ∈ S3, (q.1 ∩ Y).card := by
        have ha : ∀ y ∈ Y, (A.filter fun q => q.2 = is 3 ∧ y ∈ q.1).card = ∑ q ∈ S3, if y ∈ q.1 then 1 else 0 := fun y hy => by
          rw [card_eq_sum_ones, ← sum_filter]; congr 1; ext q; simp only [S3, mem_filter]
          exact ⟨fun ⟨hA, hc, hyq⟩ => ⟨⟨hA, hc, y, mem_inter.mpr ⟨hyq, hy⟩⟩, hyq⟩, fun ⟨⟨hA, hc, _⟩, hyq⟩ => ⟨hA, hc, hyq⟩⟩
        have hb : ∀ q ∈ S3, (q.1 ∩ Y).card = ∑ y ∈ Y, if y ∈ q.1 then 1 else 0 := fun q _ => by
          rw [card_eq_sum_ones, ← sum_filter]; congr 1; ext y; simp [mem_inter, and_comm]
        rw [sum_congr rfl ha, sum_comm, ← sum_congr rfl hb]
      rw [hdc3] at h3
      let S3Y := S3.filter fun q => q.1 ⊆ Y
      let S3W := S3.filter fun q => ¬q.1 ⊆ Y
      rw [show S3 = S3.filter (fun q => q.1 ⊆ Y) ∪ S3.filter (fun q => ¬q.1 ⊆ Y) from by ext q; simp only [mem_union, mem_filter]; exact ⟨fun h => by by_cases hp : q.1 ⊆ Y; exact Or.inl ⟨h, hp⟩; exact Or.inr ⟨h, hp⟩, by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h⟩, sum_union (disjoint_filter.mpr fun _ _ a b => b a)] at h3
      have hY_le : ∑ q ∈ S3Y, (q.1 ∩ Y).card ≤ 2 * eAY_U3_act := by
        have hsub : S3Y ⊆ AY_U3 := fun q hq => by
          obtain ⟨hq3, hqY⟩ := mem_filter.mp hq; obtain ⟨hqA, hqc, _⟩ := mem_filter.mp hq3
          exact mem_filter.mpr ⟨hqA, by simp [U3, hqc], hqY⟩
        have h2 : ∀ q ∈ S3Y, (q.1 ∩ Y).card ≤ 2 := fun q hq =>
          (card_le_card inter_subset_left).trans (pair2 (hA.1 q (mem_filter.mp (mem_filter.mp hq).1).1).1).le
        exact (sum_le_sum h2).trans (by rw [sum_const, smul_eq_mul]; have := card_le_card hsub; dsimp only [eAY_U3_act]; omega)
      have hW_le : ∑ q ∈ S3W, (q.1 ∩ Y).card ≤ w012U3Cap := by
        have hq_sub : ∀ q ∈ S3W, (q.1 ∩ Y).card ≤ ∑ k : Fin 3, if ws ⟨k.1, by omega⟩ ∈ q.1 then 1 else 0 := fun q hq => by
          obtain ⟨hq3, hnotY⟩ := mem_filter.mp hq; obtain ⟨hqA, hqc, y, hy⟩ := mem_filter.mp hq3
          have hq2 := pair2 (hA.1 q hqA).1
          obtain ⟨v, hvq, hvne⟩ : ∃ v ∈ q.1, v ≠ y := by
            have : 0 < (q.1.erase y).card := by rw [card_erase_of_mem (mem_inter.mp hy).1, hq2]; omega
            obtain ⟨v, hv⟩ := card_pos.mp this; exact ⟨v, (mem_erase.mp hv).2, (mem_erase.mp hv).1⟩
          have hqeq : q.1 = {v, y} := (eq_of_subset_of_card_le (insert_subset hvq (singleton_subset_iff.mpr (mem_inter.mp hy).1)) (by rw [hq2, card_pair hvne])).symm
          have hv_notT0 : v ∉ T0.1 := fun hvT => disjoint_left.mp ((hA.1 q hqA).2 T0 (hT0c.trans hqc.symm)) hvT hvq
          have hvW : v ∈ W := by
            rcases mem_union.mp (hun_V ▸ mem_univ v) with h1' | h2'
            · rcases mem_insert.mp h1' with rfl | hvY
              · exact absurd (by rw [hT0_eq]; simp) hv_notT0
              · exact absurd (hqeq ▸ insert_subset hvY (singleton_subset_iff.mpr (mem_inter.mp hy).2)) hnotY
            · exact h2'
          have hcY1 : (q.1 ∩ Y).card = 1 := by
            have : q.1 ∩ Y = {y} := by ext z; rw [hqeq]; simp only [mem_inter, mem_insert, mem_singleton]; constructor; rintro ⟨rfl | rfl, hz⟩; exact absurd hz (fun h => disjoint_left.mp hdisj_YW h hvW); rfl; rintro rfl; exact ⟨Or.inr rfl, (mem_inter.mp hy).2⟩
            rw [this, card_singleton]
          rw [hcY1]
          dsimp only [W] at hvW; rw [hWeq] at hvW
          rcases (show v = ws 0 ∨ v = ws 1 ∨ v = ws 2 ∨ v = ws 3 ∨ v = ws 4 by simpa using hvW) with rfl | rfl | rfl | rfl | rfl
          · exact le_trans (by change 1 ≤ if ws 0 ∈ q.1 then 1 else 0; rw [if_pos hvq]) (single_le_sum (f := fun k : Fin 3 => if ws ⟨k.1, Nat.lt_trans k.2 (by decide)⟩ ∈ q.1 then 1 else 0) (fun _ _ => Nat.zero_le _) (mem_univ (0 : Fin 3)))
          · exact le_trans (by change 1 ≤ if ws 1 ∈ q.1 then 1 else 0; rw [if_pos hvq]) (single_le_sum (f := fun k : Fin 3 => if ws ⟨k.1, Nat.lt_trans k.2 (by decide)⟩ ∈ q.1 then 1 else 0) (fun _ _ => Nat.zero_le _) (mem_univ (1 : Fin 3)))
          · exact le_trans (by change 1 ≤ if ws 2 ∈ q.1 then 1 else 0; rw [if_pos hvq]) (single_le_sum (f := fun k : Fin 3 => if ws ⟨k.1, Nat.lt_trans k.2 (by decide)⟩ ∈ q.1 then 1 else 0) (fun _ _ => Nat.zero_le _) (mem_univ (2 : Fin 3)))
          · exact absurd (by rw [hT0_eq]; simp) hv_notT0
          · exact absurd (by rw [hT0_eq]; simp) hv_notT0
        refine (sum_le_sum hq_sub).trans ?_; rw [sum_comm]
        have hk3 : ∀ k : Fin 3, (∑ q ∈ S3W, if ws ⟨k.1, by omega⟩ ∈ q.1 then 1 else 0) ≤
            if bit (UOpt.u (uV ⟨k.1, by omega⟩)) 2 then minN 1 (rmV ⟨k.1, by omega⟩) else 0 := fun k => by
          rw [← sum_filter, ← card_eq_sum_ones]
          let S3k := S3W.filter fun q => ws ⟨k.1, by omega⟩ ∈ q.1
          by_cases hne : S3k.Nonempty
          · obtain ⟨q0, hq0⟩ := hne
            have hq0A := (mem_filter.mp (mem_filter.mp (mem_filter.mp hq0).1).1).1
            have hq0c := (mem_filter.mp (mem_filter.mp (mem_filter.mp hq0).1).1).2.1
            have hq0w := (mem_filter.mp hq0).2
            have hbit : bit (UOpt.u (uV ⟨k.1, by omega⟩)) 2 = true := by
              have hb := huV_bits ⟨k.1, by omega⟩ 2
              exact hb.trans (decide_eq_true (mem_union_right _ (mem_pc.mpr ⟨q0, hq0A, hq0w, hq0c⟩)))
            rw [if_pos hbit, minN_eq]
            have hle1 : S3k.card ≤ 1 := card_le_one.mpr fun q1 h1 q2 h2 => by
              by_contra hneq
              have h1A := (mem_filter.mp (mem_filter.mp (mem_filter.mp h1).1).1).1
              have h2A := (mem_filter.mp (mem_filter.mp (mem_filter.mp h2).1).1).1
              have h1c := (mem_filter.mp (mem_filter.mp (mem_filter.mp h1).1).1).2.1
              have h2c := (mem_filter.mp (mem_filter.mp (mem_filter.mp h2).1).1).2.1
              exact disjoint_left.mp ((hA.2 q1 h1A q2 h2A hneq).2 (h1c.trans h2c.symm)) (mem_filter.mp h1).2 (mem_filter.mp h2).2
            have hle_rm : S3k.card ≤ rmV ⟨k.1, by omega⟩ := by
              let kk : Fin 5 := ⟨k.1, by omega⟩
              let SF := A.filter fun q => q.2 ∈ F4 ∧ ws kk ∈ q.1 ∧ (q.1 ∩ Y).Nonempty
              let SX := A.filter fun q => x ∈ q.1 ∧ ws kk ∈ q.1
              have h1s : S3k ⊆ ai A (ws kk) := fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).1, (mem_filter.mp hq).2⟩
              have h2s : SF ⊆ ai A (ws kk) := fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.2.1⟩
              have h3s : SX ⊆ ai A (ws kk) := fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.2⟩
              have hd12 : Disjoint S3k SF := disjoint_left.mpr fun q ha hb =>
                disjoint_left.mp hdisj_FU (mem_filter.mp hb).2.1 (by rw [(mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).2.1]; simp [U3])
              have hd13 : Disjoint S3k SX := disjoint_left.mpr fun q ha hb =>
                disjoint_left.mp ((hA.1 q (mem_filter.mp hb).1).2 T0 (hT0c.trans (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).2.1.symm)) (by rw [hT0_eq]; simp) (mem_filter.mp hb).2.1
              have hd23 : Disjoint SF SX := disjoint_left.mpr fun q ha hb => by
                obtain ⟨y, hy⟩ := (mem_filter.mp ha).2.2.2
                exact hF4_no_xY q (mem_filter.mp ha).1 (mem_filter.mp ha).2.1 (mem_filter.mp hb).2.1 y (mem_inter.mp hy).2 (mem_inter.mp hy).1
              have hSX_ge : (EOpt.ba (oV kk)) ≤ SX.card := by
                rw [(hV kk).2.2.2.2.2.2.2.1]
                fin_cases k
                · dsimp only [SX, kk]; simp only [show Nat.blt 0 3 = true by decide, ↓reduceIte]; exact card_pos.mpr ⟨({x, ws 0}, is 0), mem_filter.mpr ⟨hAxw0, by simp, by simp⟩⟩
                · dsimp only [SX, kk]; simp only [show Nat.blt 1 3 = true by decide, ↓reduceIte]; exact card_pos.mpr ⟨({x, ws 1}, is 1), mem_filter.mpr ⟨hAxw1, by simp, by simp⟩⟩
                · dsimp only [SX, kk]; simp only [show Nat.blt 2 3 = true by decide, ↓reduceIte]; exact card_pos.mpr ⟨({x, ws 2}, is 2), mem_filter.mpr ⟨hAxw2, by simp, by simp⟩⟩
              have htot := card_le_card (union_subset (union_subset h1s h2s) h3s)
              rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd13, hd23⟩), card_union_of_disjoint hd12, ai_card] at htot
              have hSF_eq : SF.card = (EOpt.p (oV kk)) := ((hV kk).2.2.2.1).symm
              have hac_ma := (hV kk).2.2.2.2.2.2.2.2.2.2.2.2.2.1
              have h1 : S3k.card + (EOpt.p (oV kk)) + (EOpt.ba (oV kk)) ≤ (EOpt.ma (oV kk)) :=
                (Nat.add_le_add (Nat.add_le_add_left hSF_eq.ge _) hSX_ge).trans (htot.trans hac_ma)
              dsimp only [rmV]; exact Nat.le_sub_of_add_le (Nat.le_sub_of_add_le h1)
            exact le_min hle1 hle_rm
          · change S3k.card ≤ _; rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _
        rw [Fin.sum_univ_three]
        exact Nat.add_le_add (Nat.add_le_add (hk3 0) (hk3 1)) (hk3 2)
      have h3' := h3.trans (Nat.add_le_add hY_le hW_le)
      dsimp only [cov2'] at h3'; omega
  -- Global V-split and W/Y sums!
  have hsum_V_split : ∀ f : V → Nat, ∑ v : V, f v = f x + (∑ y ∈ Y, f y) + ∑ k : Fin 5, f (ws k) := fun f => by
    rw [← hun_V, sum_union (disjoint_insert_left.mpr ⟨hxW, hdisj_YW⟩), sum_insert hxY, ny2_sum_W hws_inj hWeq]
  let ctV (k : Fin 5) : Nat :=
    if (UOpt.u (uV k)) == 7 then minN nY5 (UOpt.nwHi (uV k)) else if (UOpt.u (uV k)) == 6 then minN kE0 (UOpt.nwHi (uV k))
    else if (UOpt.u (uV k)) == 5 then minN kE1 (UOpt.nwHi (uV k)) else if (UOpt.u (uV k)) == 3 then minN kE2 (UOpt.nwHi (uV k)) else 0
  let chV (k : Fin 5) : Nat := if (EOpt.p (oV k)) == 0 then minN (UOpt.nwHi (uV k)) ((11 + (EOpt.ba (oV k)) + faV k) - (2 * (UOpt.uMin (uV k)) + (EOpt.r (oV k)))) else 0
  let cheapCap := ((if (EOpt.p o0) == 0 then minN (ctV 0) (chV 0) else 0) + (if (EOpt.p o1) == 0 then minN (ctV 1) (chV 1) else 0) +
      (if (EOpt.p o2) == 0 then minN (ctV 2) (chV 2) else 0)) +
      minN ((if (EOpt.p o3) == 0 then minN (ctV 3) (chV 3) else 0) + (if (EOpt.p o4) == 0 then minN (ctV 4) (chV 4) else 0)) s034Cap
  have hW_pd_ge : (∑ k : Fin 5, ((EOpt.r (oV k)) + naV k)) + s0 + (s0 - cheapCap) ≤ ∑ k : Fin 5, pd M (ws k) := by
    have hper : ∀ k : Fin 5, (EOpt.r (oV k)) + naV k +
        (if (EOpt.p (oV k)) == 0 then (nb (remaining M A) (ws k) ∩ Y5).card else 0) +
        ((if (EOpt.p (oV k)) == 0 then (nb (remaining M A) (ws k) ∩ Y5).card else 0) -
         (if (EOpt.p (oV k)) == 0 then minN (ctV k) (chV k) else 0)) ≤ pd M (ws k) := fun k => by
      have hpd := residual_split hA (ws k)
      have hna := hnaV_spec k
      by_cases hp : (EOpt.p (oV k)) = 0
      · have hp' : (A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card = 0 := ((hV k).2.2.2.1).symm.trans hp
        have hr_eq : (EOpt.r (oV k)) = degW ew k.1 := ((hV k).2.2.2.2.1).trans (if_pos (beq_iff_eq.mpr hp'))
        have hnb_le : (nb (remaining M A) (ws k) ∩ Y5).card ≤ rdeg M A (ws k) - degW ew k.1 :=
          (card_le_card (inter_subset_inter Subset.rfl hY5_sub)).trans (hnbWY_eq k).le
        have hct : (nb (remaining M A) (ws k) ∩ Y5).card ≤ ctV k := (hY5E.1 k).2
        have hnac := hna.2 hp
        have hr_ge : degW ew k.1 ≤ rdeg M A (ws k) := hr_eq ▸ (hV k).2.2.2.2.2.2.2.2.2.1
        have hch : chV k = minN (UOpt.nwHi (uV k)) (11 + (EOpt.ba (oV k)) + faV k - (2 * (UOpt.uMin (uV k)) + (EOpt.r (oV k)))) := by
          dsimp only [chV]; simp only [hp, beq_self_eq_true, ↓reduceIte]
        rw [← hch] at hnac
        rw [hr_eq]; simp only [hp, beq_self_eq_true, ↓reduceIte, minN_eq]
        exact ny2_hper_p0 hpd hnb_le hct hnac hr_ge
      · have hr_le := (hV k).2.2.2.2.2.2.2.2.2.1
        have hna1 := hna.1
        simp only [beq_eq_false_iff_ne.mpr hp]
        exact (Nat.add_le_add hr_le hna1).trans_eq hpd
    have h0 := hper 0; have h1 := hper 1; have h2 := hper 2; have h3 := hper 3; have h4 := hper 4
    have h34 := hs034
    dsimp only [s0, cheapCap, o0, o1, o2, o3, o4] at h34 ⊢
    rw [Fin.sum_univ_five, Fin.sum_univ_five, Fin.sum_univ_five]
    exact ny2_cheapCap_arith h0 h1 h2 h3 h4 h34
  have hW_ru_ge : ruA + s0 ≤ ∑ k : Fin 5, (rdeg M A (ws k) + (used c A (ws k)).card) + eRYW_p := by
    dsimp only [ruA, eRYW_p, s0]; rw [Fin.sum_univ_five, Fin.sum_univ_five]
    have hper : ∀ k : Fin 5, (UOpt.ru (uV k)) + (if (EOpt.p (oV k)) == 0 then (nb (remaining M A) (ws k) ∩ Y5).card else 0) ≤
        rdeg M A (ws k) + (used c A (ws k)).card + (EOpt.nw (oV k)) := fun k => by
      have hru_eq := (hV k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hu_le := (hV k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      by_cases hp : (EOpt.p (oV k)) = 0
      · have hp' : (A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card = 0 := ((hV k).2.2.2.1).symm.trans hp
        have hr_eq : (EOpt.r (oV k)) = degW ew k.1 := ((hV k).2.2.2.2.1).trans (if_pos (beq_iff_eq.mpr hp'))
        have hnb_le : (nb (remaining M A) (ws k) ∩ Y5).card ≤ rdeg M A (ws k) - degW ew k.1 :=
          (card_le_card (inter_subset_inter Subset.rfl hY5_sub)).trans (hnbWY_eq k).le
        have hr_ge : degW ew k.1 ≤ rdeg M A (ws k) := hr_eq ▸ (hV k).2.2.2.2.2.2.2.2.2.1
        rw [hru_eq, hr_eq]; simp only [hp, beq_self_eq_true, ↓reduceIte]
        exact ny2_hper_ru0 hnb_le hr_ge hu_le
      · have hr_le := (hV k).2.2.2.2.2.2.2.2.2.1
        rw [hru_eq]; simp only [beq_eq_false_iff_ne.mpr hp, Bool.false_eq_true, ↓reduceIte]
        exact ny2_hper_ru1 hr_le hu_le
    dsimp only [o0, o1, o2, o3, o4, u0, u1, u2, u3, u4]; exact ny2_sum5_ru (hper 0) (hper 1) (hper 2) (hper 3) (hper 4)
  have hW_mt_le : (∑ k : Fin 5, ((Triples M).attach.filter fun T => c T ∈ F4 ∧ ws k ∈ T.1).card) ≤ sumMt - (s0 - sumMtSlack) := by
    have hper : ∀ k : Fin 5, ((Triples M).attach.filter fun T => c T ∈ F4 ∧ ws k ∈ T.1).card +
        ((if (EOpt.p (oV k)) == 0 then (nb (remaining M A) (ws k) ∩ Y5).card else 0) - (UOpt.mtSlack (uV k))) ≤ (UOpt.mt0 (uV k)) := fun k => by
      by_cases hp : (EOpt.p (oV k)) = 0
      · have hnb_le : (nb (remaining M A) (ws k) ∩ Y5).card ≤ rdeg M A (ws k) - degW ew k.1 :=
          (card_le_card (inter_subset_inter Subset.rfl hY5_sub)).trans (hnbWY_eq k).le
        have hmt := (hV k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp
        simp only [hp, beq_self_eq_true, ↓reduceIte]
        exact (Nat.add_le_add_left (Nat.sub_le_sub_right hnb_le _) _).trans hmt
      · have hmt := (hV k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        simp only [beq_eq_false_iff_ne.mpr hp, Bool.false_eq_true, ↓reduceIte, Nat.zero_sub, Nat.add_zero]
        exact hmt
    dsimp only [s0, sumMt, sumMtSlack, u0, u1, u2, u3, u4]; rw [Fin.sum_univ_five, Fin.sum_univ_five]
    exact ny2_sum5_mt (hper 0) (hper 1) (hper 2) (hper 3) (hper 4)
  have hY_used_eq : ∑ y ∈ Y, (used c A y).card = 24 + ∑ y ∈ Y, (used c A y ∩ U3).card := by
    have h1 : ∀ y ∈ Y, (used c A y).card = 4 + (used c A y ∩ U3).card := fun y hy => by
      have hF4y := hF4_Y y hy
      have hun : F4 ∪ (used c A y ∩ U3) = used c A y := by
        ext col; simp only [mem_union, mem_inter]; constructor
        · rintro (h | ⟨h, _⟩); exact hF4y h; exact h
        · intro h; rcases mem_union.mp (hFU_univ ▸ mem_univ col) with hF | hU; exact Or.inl hF; exact Or.inr ⟨h, hU⟩
      (conv_lhs => rw [← hun]); rw [card_union_of_disjoint (Disjoint.mono_right inter_subset_right hdisj_FU), hF4_c]
    rw [sum_congr rfl h1, sum_add_distrib, sum_const, smul_eq_mul, hYcard]
  have hY5_u3_eq : ∑ y ∈ Y5, (used c A y ∩ U3).card = kE := by
    have h1 : ∀ y ∈ Y5, (used c A y ∩ U3).card = if y ∈ Y5_1 ∪ Y5_2 ∪ Y5_3 then 1 else 0 := fun y hy => by
      have hle1 := (hy5p y hy).2.1
      by_cases hU : y ∈ Y5_1 ∪ Y5_2 ∪ Y5_3
      · rw [if_pos hU]
        have hpos1 : 1 ≤ (used c A y ∩ U3).card := card_pos.mpr (by
          rcases mem_union.mp hU with h12 | h3
          · rcases mem_union.mp h12 with h1 | h2
            · exact ⟨is 1, mem_inter.mpr ⟨(mem_filter.mp h1).2, by simp [U3]⟩⟩
            · exact ⟨is 2, mem_inter.mpr ⟨(mem_filter.mp h2).2, by simp [U3]⟩⟩
          · exact ⟨is 3, mem_inter.mpr ⟨(mem_filter.mp h3).2, by simp [U3]⟩⟩)
        omega
      · rw [if_neg hU, card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro col hcol
        obtain ⟨hcy, hcU⟩ := mem_inter.mp hcol
        rcases (show col = is 1 ∨ col = is 2 ∨ col = is 3 by simpa [U3] using hcU) with rfl | rfl | rfl
        · exact hU (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hy, hcy⟩)))
        · exact hU (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hy, hcy⟩)))
        · exact hU (mem_union_right _ (mem_filter.mpr ⟨hy, hcy⟩))
    rw [sum_congr rfl h1, ← sum_filter, ← card_eq_sum_ones]
    have : Y5.filter (fun y => y ∈ Y5_1 ∪ Y5_2 ∪ Y5_3) = Y5_1 ∪ Y5_2 ∪ Y5_3 := by
      ext y; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hY5_U_sub h, h⟩⟩
    rw [this, hY5_U_card]
  have hY_td_ge : (24 - P - 2 * eAY) + t1m + t2m + (kETc - maxTc0 - maxTc1) ≤ ∑ y ∈ Y, td M y := by
    have hsplit : ∀ y ∈ Y, (R0S.filter fun T => y ∈ T.1).card +
        (if y ∈ B1.1 then 1 else 0) + (if y ∈ B2.1 then 1 else 0) + (if y ∈ Y5_tc ∩ Y5_3 then 1 else 0) ≤ td M y := fun y _ => by
      rw [← ti_card]
      let T_F4 := R0S.filter fun T => y ∈ T.1
      let T_U3 := (ti (M := M) y).filter fun T => c T ∈ U3
      have hdisj : Disjoint T_F4 T_U3 := disjoint_left.mpr fun T h1 h2 =>
        disjoint_left.mp hdisj_FU (mem_filter.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).2
      have hsub : T_F4 ∪ T_U3 ⊆ ti (M := M) y := union_subset (fun T hT => mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hT).2⟩) (filter_subset _ _)
      have hTU3_ge : (if y ∈ B1.1 then 1 else 0) + (if y ∈ B2.1 then 1 else 0) + (if y ∈ Y5_tc ∩ Y5_3 then 1 else 0) ≤ T_U3.card := by
        let C3 := (if y ∈ B1.1 then ({is 1} : Finset I) else ∅) ∪ (if y ∈ B2.1 then {is 2} else ∅) ∪ (if y ∈ Y5_tc ∩ Y5_3 then {is 3} else ∅)
        have hC_sub : C3 ⊆ T_U3.image c := fun col hcol => by
          rcases mem_union.mp hcol with h12 | h3
          · rcases mem_union.mp h12 with h1 | h2
            · split_ifs at h1 with hb1; rw [mem_singleton.mp h1]; exact mem_image.mpr ⟨B1, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_attach _ _, hb1⟩, by dsimp only [U3]; rw [hB1c]; exact mem_insert_self _ _⟩, hB1c⟩; exact absurd h1 (notMem_empty _)
            · split_ifs at h2 with hb2; rw [mem_singleton.mp h2]; exact mem_image.mpr ⟨B2, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_attach _ _, hb2⟩, by dsimp only [U3]; rw [hB2c]; exact mem_insert_of_mem (mem_insert_self _ _)⟩, hB2c⟩; exact absurd h2 (notMem_empty _)
          · split_ifs at h3 with hb3
            · rw [mem_singleton.mp h3]
              obtain ⟨_, T, hTU3, hyT⟩ := mem_filter.mp (mem_inter.mp hb3).1
              have hy3 := (mem_inter.mp hb3).2
              have hT_in : c T ∈ used c A y ∩ U3 := mem_inter.mpr ⟨mem_union_left _ (mem_tc.mpr ⟨T, hyT, rfl⟩), hTU3⟩
              have h3_in : is 3 ∈ used c A y ∩ U3 := mem_inter.mpr ⟨(mem_filter.mp hy3).2, by simp [U3]⟩
              have hle1 := (hy5p y (mem_filter.mp hy3).1).2.1
              have hTc3 : c T = is 3 := by
                by_contra hne
                have := card_le_card (show ({c T, is 3} : Finset I) ⊆ used c A y ∩ U3 from insert_subset hT_in (singleton_subset_iff.mpr h3_in))
                rw [card_pair hne] at this; omega
              exact mem_image.mpr ⟨T, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_attach _ _, hyT⟩, hTU3⟩, hTc3⟩
            · simp at h3
        have hC_card : C3.card = (if y ∈ B1.1 then 1 else 0) + (if y ∈ B2.1 then 1 else 0) + (if y ∈ Y5_tc ∩ Y5_3 then 1 else 0) := by
          dsimp only [C3]
          have hne12 := his_inj.ne (by decide : (1 : Fin 4) ≠ 2)
          have hne13 := his_inj.ne (by decide : (1 : Fin 4) ≠ 3)
          have hne23 := his_inj.ne (by decide : (2 : Fin 4) ≠ 3)
          split_ifs <;> simp [hne12, hne13, hne23]
        exact hC_card ▸ (card_le_card hC_sub).trans card_image_le
      have hc := card_le_card hsub; rw [card_union_of_disjoint hdisj] at hc; change T_F4.card + _ + _ + _ ≤ _; rw [Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc (if y ∈ B1.1 then 1 else 0)]; exact (Nat.add_le_add_left hTU3_ge _).trans hc
    have hsum := sum_le_sum hsplit
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib] at hsum
    have hF4_dc : ∑ y ∈ Y, (R0S.filter fun T => y ∈ T.1).card = 24 - P - 2 * eAY := by
      rw [← htotY_eq]
      have ha : ∀ y ∈ Y, (R0S.filter fun T => y ∈ T.1).card = ∑ T ∈ R0S, if y ∈ T.1 then 1 else 0 := fun y _ => by
        rw [card_eq_sum_ones, ← sum_filter]
      have hb : ∀ T ∈ R0S, (T.1 ∩ Y).card = ∑ y ∈ Y, if y ∈ T.1 then 1 else 0 := fun T _ => by
        rw [card_eq_sum_ones, ← sum_filter]; congr 1; ext y; simp [mem_inter, and_comm]
      rw [sum_congr rfl ha, sum_comm, ← sum_congr rfl hb]
    have hB1s : t1m ≤ ∑ y ∈ Y, (if y ∈ B1.1 then 1 else 0) := by
      rw [← sum_filter, ← card_eq_sum_ones]; have heq : Y.filter (fun y => y ∈ B1.1) = B1.1 ∩ Y := by ext y; simp [mem_inter, and_comm]
      rw [heq]; exact hB1Y_c.1
    have hB2s : t2m ≤ ∑ y ∈ Y, (if y ∈ B2.1 then 1 else 0) := by
      rw [← sum_filter, ← card_eq_sum_ones]; have heq : Y.filter (fun y => y ∈ B2.1) = B2.1 ∩ Y := by ext y; simp [mem_inter, and_comm]
      rw [heq]; exact hB2Y_c.1
    have h3s : ∑ y ∈ Y, (if y ∈ Y5_tc ∩ Y5_3 then 1 else 0) = (Y5_tc ∩ Y5_3).card := by
      rw [← sum_filter, ← card_eq_sum_ones]; congr 1; ext y; simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hY5_sub (mem_filter.mp (mem_inter.mp h).2).1, h⟩⟩
    rw [hF4_dc, h3s] at hsum
    have := hY5tc_split.1; have := hY5tc_split.2.1; have := hY5tc_split.2.2.1; omega
  have hY_sum66 : ∑ y ∈ Y, (rdeg M A y + (used c A y).card + td M y) ≤ 66 := by
    have h1 : ∀ y ∈ Y, rdeg M A y + (used c A y).card + td M y ≤ 11 := fun y _ => by
      have hdb := d_bound hM y; have huc := used_card hc hA y; have hrs := residual_split hA y; omega
    exact (sum_le_sum h1).trans (by rw [sum_const, smul_eq_mul, hYcard])
  -- 15-pairs-in-Y packing bound!
  have hpack15 : ∀ (Rmax : Nat), R0S.card ≤ Rmax → Rmax ≤ 12 →
      c2B + tblF4 (6 - kETc) csz3 (24 - P - 2 * eAY) Rmax + eAY + eAY_U3_act +
        (if Nat.blt 0 c3Ex_act && Nat.blt 0 (kETc - maxTc0 - maxTc1) then minC2Bal c3Ex_act (kETc - maxTc0 - maxTc1) else 0) + need_act ≤ 15 := by
    intro Rmax hRm hR12
    let P_all := Y.powersetCard 2
    let P_B1 := (B1.1 ∩ Y).powersetCard 2
    let P_B2 := (B2.1 ∩ Y).powersetCard 2
    let P_F4T := R0S.biUnion fun T => (T.1 ∩ Y).powersetCard 2
    let P_AY := AY_F4.image Prod.fst
    let P_AU3 := AY_U3.image Prod.fst
    let C3S := ((Triples M).attach.filter fun T => c T = is 3).erase T0
    let P_C3 := C3S.biUnion fun T => (T.1 ∩ Y).powersetCard 2
    let P_ND := ((Y5 ×ˢ Yrem).filter fun p => ({p.1, p.2} : B) ∈ remaining M A).image fun p => ({p.1, p.2} : B)
    have hcard_all : P_all.card = 15 := by rw [card_powersetCard, hYcard]; decide
    have hsB1 : P_B1 ⊆ P_all := powersetCard_mono inter_subset_right
    have hsB2 : P_B2 ⊆ P_all := powersetCard_mono inter_subset_right
    have hsF4T : P_F4T ⊆ P_all := biUnion_subset.mpr fun _ _ => powersetCard_mono inter_subset_right
    have hsAY : P_AY ⊆ P_all := image_subset_iff.mpr fun q hq => mem_powersetCard.mpr ⟨(mem_filter.mp hq).2.2, pair2 (hA.1 q (mem_filter.mp hq).1).1⟩
    have hsAU3 : P_AU3 ⊆ P_all := image_subset_iff.mpr fun q hq => mem_powersetCard.mpr ⟨(mem_filter.mp hq).2.2, pair2 (hA.1 q (mem_filter.mp hq).1).1⟩
    have hsC3 : P_C3 ⊆ P_all := biUnion_subset.mpr fun _ _ => powersetCard_mono inter_subset_right
    have hsND : P_ND ⊆ P_all := image_subset_iff.mpr fun p hp => by
      obtain ⟨hpr, _⟩ := mem_filter.mp hp
      have hne : p.1 ≠ p.2 := fun h => (mem_sdiff.mp (mem_product.mp hpr).2).2 (h ▸ (mem_product.mp hpr).1)
      exact mem_powersetCard.mpr ⟨insert_subset (hY5_sub (mem_product.mp hpr).1) (singleton_subset_iff.mpr (mem_sdiff.mp (mem_product.mp hpr).2).1), card_pair hne⟩
    have hdisj_blk : ∀ (X1 X2 : B), X1 ∈ M → X2 ∈ M → X1 ≠ X2 → ∀ e : B, e.card = 2 → ¬(e ⊆ X1 ∧ e ⊆ X2) := fun X1 X2 h1 h2 hne e he ⟨s1, s2⟩ => by
      have := (card_le_card (subset_inter s1 s2)).trans (QuadFrame.linear hL X1 (QuadCore.subset hM h1) X2 (QuadCore.subset hM h2) hne); omega
    have hmem_T : ∀ {T : ↑(Triples M)} {e : B}, e ∈ (T.1 ∩ Y).powersetCard 2 → e ⊆ T.1 ∧ e.card = 2 := fun h =>
      ⟨(mem_powersetCard.mp h).1.trans inter_subset_left, (mem_powersetCard.mp h).2⟩
    have hT_ne_P : ∀ (T : ↑(Triples M)) (e : B), e.card = 2 → T.1 ≠ e := fun T e he h => by
      have hcard := congrArg Finset.card h; have h3 := (mem_filter.mp T.2).2; omega
    have hP_ND_rem : ∀ e ∈ P_ND, e ∈ remaining M A := fun e he => by obtain ⟨p, hp, rfl⟩ := mem_image.mp he; exact (mem_filter.mp hp).2
    have hdisj_all : Disjoint P_B1 P_B2 ∧ Disjoint (P_B1 ∪ P_B2) P_F4T ∧
        Disjoint (P_B1 ∪ P_B2 ∪ P_F4T) P_AY ∧ Disjoint (P_B1 ∪ P_B2 ∪ P_F4T ∪ P_AY) P_AU3 ∧
        Disjoint (P_B1 ∪ P_B2 ∪ P_F4T ∪ P_AY ∪ P_AU3) P_C3 ∧
        Disjoint (P_B1 ∪ P_B2 ∪ P_F4T ∪ P_AY ∪ P_AU3 ∪ P_C3) P_ND := by
      have d_TT : ∀ (T1 T2 : ↑(Triples M)), T1 ≠ T2 → Disjoint ((T1.1 ∩ Y).powersetCard 2) ((T2.1 ∩ Y).powersetCard 2) := fun T1 T2 hne =>
        disjoint_left.mpr fun e h1 h2 => hdisj_blk T1.1 T2.1 (mem_filter.mp T1.2).1 (mem_filter.mp T2.2).1 (fun h => hne (Subtype.ext h)) e (hmem_T h1).2 ⟨(hmem_T h1).1, (hmem_T h2).1⟩
      have d_TP : ∀ (T : ↑(Triples M)) (S : Finset Entry), (∀ q ∈ S, q ∈ A) → Disjoint ((T.1 ∩ Y).powersetCard 2) (S.image Prod.fst) := fun T S hSA =>
        disjoint_left.mpr fun e h1 h2 => by
          obtain ⟨q, hqS, rfl⟩ := mem_image.mp h2
          exact hdisj_blk T.1 q.1 (mem_filter.mp T.2).1 (mem_filter.mp (hA.1 q (hSA q hqS)).1).1 (hT_ne_P T q.1 (pair2 (hA.1 q (hSA q hqS)).1)) q.1 (hmem_T h1).2 ⟨(hmem_T h1).1, Subset.rfl⟩
      have d_TR : ∀ (T : ↑(Triples M)), Disjoint ((T.1 ∩ Y).powersetCard 2) P_ND := fun T =>
        disjoint_left.mpr fun e h1 h2 =>
          hdisj_blk T.1 e (mem_filter.mp T.2).1 (mem_filter.mp (mem_sdiff.mp (hP_ND_rem e h2)).1).1 (hT_ne_P T e (hmem_T h1).2) e (hmem_T h1).2 ⟨(hmem_T h1).1, Subset.rfl⟩
      have d_PR : ∀ (S : Finset Entry), (∀ q ∈ S, q ∈ A) → Disjoint (S.image Prod.fst) P_ND := fun S hSA =>
        disjoint_left.mpr fun e h1 h2 => by
          obtain ⟨q, hqS, rfl⟩ := mem_image.mp h1
          exact (mem_sdiff.mp (hP_ND_rem q.1 h2)).2 (mem_image.mpr ⟨q, hSA q hqS, rfl⟩)
      have hB12 : B1 ≠ B2 := fun h => his_inj.ne (by decide) (hB1c.symm.trans (h ▸ hB2c))
      have hAY_A : ∀ q ∈ AY_F4, q ∈ A := fun q hq => (mem_filter.mp hq).1
      have hAU_A : ∀ q ∈ AY_U3, q ∈ A := fun q hq => (mem_filter.mp hq).1
      have dbR : ∀ {β : Type} [DecidableEq β] {s : Finset B} {t : Finset β} {f : β → Finset B}, (∀ b ∈ t, Disjoint s (f b)) → Disjoint s (t.biUnion f) :=
        fun h => disjoint_left.mpr fun a ha hb => by obtain ⟨b, hbt, hab⟩ := mem_biUnion.mp hb; exact disjoint_left.mp (h b hbt) ha hab
      have dbL : ∀ {β : Type} [DecidableEq β] {s : Finset B} {t : Finset β} {f : β → Finset B}, (∀ b ∈ t, Disjoint (f b) s) → Disjoint (t.biUnion f) s :=
        fun h => (dbR fun b hb => (h b hb).symm).symm
      refine ⟨d_TT B1 B2 hB12,
        disjoint_union_left.mpr ⟨dbR fun T hT => d_TT B1 T (fun h => disjoint_left.mp hdisj_FU (mem_filter.mp hT).2 (by rw [← h, hB1c]; simp [U3])),
          dbR fun T hT => d_TT B2 T (fun h => disjoint_left.mp hdisj_FU (mem_filter.mp hT).2 (by rw [← h, hB2c]; simp [U3]))⟩,
        disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨d_TP B1 AY_F4 hAY_A, d_TP B2 AY_F4 hAY_A⟩, dbL fun T _ => d_TP T AY_F4 hAY_A⟩,
        disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨d_TP B1 AY_U3 hAU_A, d_TP B2 AY_U3 hAU_A⟩, dbL fun T _ => d_TP T AY_U3 hAU_A⟩,
          disjoint_left.mpr fun e h1 h2 => by
            obtain ⟨q1, hq1, rfl⟩ := mem_image.mp h1; obtain ⟨q2, hq2, hqe⟩ := mem_image.mp h2
            have hne : q1 ≠ q2 := fun h => disjoint_left.mp hdisj_FU (mem_filter.mp hq1).2.1 (h ▸ (mem_filter.mp hq2).2.1)
            exact (hA.2 q1 (mem_filter.mp hq1).1 q2 (mem_filter.mp hq2).1 hne).1 hqe.symm⟩,
        disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
          ⟨dbR fun T hT => d_TT B1 T (fun h => his_inj.ne (by decide) (hB1c.symm.trans (h ▸ (mem_filter.mp (mem_erase.mp hT).2).2))),
           dbR fun T hT => d_TT B2 T (fun h => his_inj.ne (by decide) (hB2c.symm.trans (h ▸ (mem_filter.mp (mem_erase.mp hT).2).2)))⟩,
          dbL fun T1 hT1 => dbR fun T2 hT2 => d_TT T1 T2 (fun h => disjoint_left.mp hdisj_FU (mem_filter.mp hT1).2 (by rw [h, (mem_filter.mp (mem_erase.mp hT2).2).2]; simp [U3]))⟩,
          dbR fun T _ => (d_TP T AY_F4 hAY_A).symm⟩,
          dbR fun T _ => (d_TP T AY_U3 hAU_A).symm⟩,
        disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
          ⟨d_TR B1, d_TR B2⟩, dbL fun T _ => d_TR T⟩, d_PR AY_F4 hAY_A⟩, d_PR AY_U3 hAU_A⟩,
          dbL fun T _ => d_TR T⟩⟩
    have hc_B1 : c2 t1m ≤ P_B1.card := by rw [card_powersetCard, ny2_c2_eq_choose]; exact Nat.choose_le_choose 2 hB1Y_c.1
    have hc_B2 : c2 t2m ≤ P_B2.card := by rw [card_powersetCard, ny2_c2_eq_choose]; exact Nat.choose_le_choose 2 hB2Y_c.1
    have hc_F4T : tblF4 (6 - kETc) csz3 (24 - P - 2 * eAY) Rmax ≤ P_F4T.card := by
      have hpw : Set.PairwiseDisjoint (R0S : Set ↑(Triples M)) (fun T => (T.1 ∩ Y).powersetCard 2) := fun T1 _ T2 _ hne =>
        disjoint_left.mpr fun e h1 h2 => hdisj_blk T1.1 T2.1 (mem_filter.mp T1.2).1 (mem_filter.mp T2.2).1 (fun h => hne (Subtype.ext h)) e (hmem_T h1).2 ⟨(hmem_T h1).1, (hmem_T h2).1⟩
      rw [card_biUnion hpw]; simp_rw [card_powersetCard]
      exact hP_eq ▸ hF4T.2.2.2.2.2.2.2.1 Rmax hRm hR12
    have hc_AY : P_AY.card = eAY := card_image_of_injOn fun q1 h1 q2 h2 heq => by
      by_contra hne; exact (hA.2 q1 (mem_filter.mp h1).1 q2 (mem_filter.mp h2).1 hne).1 heq
    have hc_AU3 : P_AU3.card = eAY_U3_act := card_image_of_injOn fun q1 h1 q2 h2 heq => by
      by_contra hne; exact (hA.2 q1 (mem_filter.mp h1).1 q2 (mem_filter.mp h2).1 hne).1 heq
    have hc_C3 : (if Nat.blt 0 c3Ex_act && Nat.blt 0 (kETc - maxTc0 - maxTc1) then minC2Bal c3Ex_act (kETc - maxTc0 - maxTc1) else 0) ≤ P_C3.card := by
      split_ifs with hc3p
      · have hpw : Set.PairwiseDisjoint (C3S : Set ↑(Triples M)) (fun T => (T.1 ∩ Y).powersetCard 2) := fun T1 _ T2 _ hne =>
          disjoint_left.mpr fun e h1 h2 => hdisj_blk T1.1 T2.1 (mem_filter.mp T1.2).1 (mem_filter.mp T2.2).1 (fun h => hne (Subtype.ext h)) e (hmem_T h1).2 ⟨(hmem_T h1).1, (hmem_T h2).1⟩
        rw [card_biUnion hpw]; simp_rw [card_powersetCard]
        have hC3_card : C3S.card = c3Ex_act := by
          have hT0m : T0 ∈ (Triples M).attach.filter (fun T => c T = is 3) := mem_filter.mpr ⟨mem_attach _ _, hT0c⟩
          rw [card_erase_of_mem hT0m]; rfl
        have hC3_sum : kETc - maxTc0 - maxTc1 ≤ ∑ T ∈ C3S, (T.1 ∩ Y).card := by
          have hsub3 : Y5_tc ∩ Y5_3 ⊆ C3S.biUnion (fun T => T.1 ∩ Y) := fun y hy => by
            obtain ⟨_, T, hTU3, hyT⟩ := mem_filter.mp (mem_inter.mp hy).1
            have hy3 := (mem_inter.mp hy).2
            have hT_in : c T ∈ used c A y ∩ U3 := mem_inter.mpr ⟨mem_union_left _ (mem_tc.mpr ⟨T, hyT, rfl⟩), hTU3⟩
            have h3_in : is 3 ∈ used c A y ∩ U3 := mem_inter.mpr ⟨(mem_filter.mp hy3).2, by simp [U3]⟩
            have hle1 := (hy5p y (mem_filter.mp hy3).1).2.1
            have hTc3 : c T = is 3 := by
              by_contra hne
              have := card_le_card (show ({c T, is 3} : Finset I) ⊆ used c A y ∩ U3 from insert_subset hT_in (singleton_subset_iff.mpr h3_in))
              rw [card_pair hne] at this; omega
            have hneT0 : T ≠ T0 := fun h => by
              rw [h, hT0_eq] at hyT; have hyY := hY5_sub (mem_filter.mp hy3).1
              rcases (show y = x ∨ y = ws 3 ∨ y = ws 4 by simpa using hyT) with rfl | rfl | rfl
              · exact hxY hyY
              · exact disjoint_left.mp hdisj_YW hyY (hws_W 3)
              · exact disjoint_left.mp hdisj_YW hyY (hws_W 4)
            exact mem_biUnion.mpr ⟨T, mem_erase.mpr ⟨hneT0, mem_filter.mpr ⟨mem_attach _ _, hTc3⟩⟩, mem_inter.mpr ⟨hyT, hY5_sub (mem_filter.mp hy3).1⟩⟩
          have hge : kETc - maxTc0 - maxTc1 ≤ (Y5_tc ∩ Y5_3).card := by
            have := hY5tc_split.1; have := hY5tc_split.2.1; have := hY5tc_split.2.2.1; omega
          exact hge.trans ((card_le_card hsub3).trans card_biUnion_le)
        exact (ny2_minC2Bal_mono hC3_sum).trans (hC3_card ▸ ny2_minC2Bal_le_sum C3S fun T => (T.1 ∩ Y).card)
      · exact Nat.zero_le _
    have hc_ND : P_ND.card = need_act := by
      have hinj : Set.InjOn (fun p : V × V => ({p.1, p.2} : B)) (((Y5 ×ˢ Yrem).filter (fun p => ({p.1, p.2} : B) ∈ remaining M A)) : Set (V × V)) := fun p1 h1 p2 h2 heq => by
        dsimp only at heq
        have hp1 := mem_product.mp (mem_filter.mp h1).1; have hp2 := mem_product.mp (mem_filter.mp h2).1
        have h1m : p1.1 ∈ ({p2.1, p2.2} : B) := heq ▸ mem_insert_self _ _
        have h2m : p1.2 ∈ ({p2.1, p2.2} : B) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
        have h1eq : p1.1 = p2.1 := (show p1.1 = p2.1 ∨ p1.1 = p2.2 by simpa using h1m).resolve_right (fun h => (mem_sdiff.mp hp2.2).2 (h ▸ hp1.1))
        have h2eq : p1.2 = p2.2 := (show p1.2 = p2.1 ∨ p1.2 = p2.2 by simpa using h2m).resolve_left (fun h => (mem_sdiff.mp hp1.2).2 (h ▸ hp2.1))
        exact Prod.ext h1eq h2eq
      rw [card_image_of_injOn hinj]; dsimp only [need_act]
      have h1 : ∀ y ∈ Y5, (nb (remaining M A) y ∩ Yrem).card = ∑ z ∈ Yrem, if ({y, z} : B) ∈ remaining M A then 1 else 0 := fun y _ => by
        rw [card_eq_sum_ones, ← sum_filter]; congr 1; ext z; simp only [mem_inter, mem_nb, mem_filter]; exact and_comm
      rw [sum_congr rfl h1, ← sum_product', ← sum_filter, ← card_eq_sum_ones]
    have htot := card_le_card (union_subset (union_subset (union_subset (union_subset (union_subset (union_subset hsB1 hsB2) hsF4T) hsAY) hsAU3) hsC3) hsND)
    rw [card_union_of_disjoint hdisj_all.2.2.2.2.2, card_union_of_disjoint hdisj_all.2.2.2.2.1,
        card_union_of_disjoint hdisj_all.2.2.2.1, card_union_of_disjoint hdisj_all.2.2.1,
        card_union_of_disjoint hdisj_all.2.1, card_union_of_disjoint hdisj_all.1,
        hcard_all, hc_AY, hc_AU3, hc_ND] at htot
    dsimp only [c2B]; omega
  -- Global sp, ru, f2, f3, f4 bounds & scanN_spec!
  have hpd_tot_ge : ∀ (sAcY : Nat), sAcY ≤ ∑ y ∈ Y, ac A y →
      15 + pdA + 2 * s0 + (s0 - cheapCap) + 2 * need_act + (sAcY - P) ≤ ∑ v : V, pd M v := fun sAcY hsAc => by
    rw [hsum_V_split (pd M)]
    have hpdx : pd M x = 9 := by have := residual_split hA x; omega
    have hpdY : ∑ y ∈ Y, pd M y = (∑ y ∈ Y, rdeg M A y) + ∑ y ∈ Y, ac A y := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun y _ => (residual_split hA y).symm
    have hpdA_eq : pdA = (∑ k : Fin 5, ((EOpt.r (oV k)) + naV k)) + eRYW_p + P := by
      rw [Fin.sum_univ_five]; dsimp only [pdA, eRYW_p, P, o0, o1, o2, o3, o4, na0, na1, na2, na3, na4]; ring
    have hP_le_Y : P ≤ ∑ y ∈ Y, ac A y := by
      have : P + 2 * eAY ≤ ∑ y ∈ Y, ac A y := by
        rw [← hY_acF4_eq]; apply sum_le_sum; intro y _
        rw [← ai_card]; exact card_le_card fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.2⟩
      omega
    omega
  have hru_tot_ge : 40 + ruA + 2 * s0 + 2 * need_act + ∑ y ∈ Y, (used c A y ∩ U3).card ≤
      (∑ v : V, rdeg M A v) + ∑ v : V, (used c A v).card := by
    rw [hsum_V_split (rdeg M A), hsum_V_split (fun v => (used c A v).card)]
    have hux : (used c A x).card = 4 := by rw [used_card hc hA x, hacx, htdx]
    have hW_sum : ∑ k : Fin 5, rdeg M A (ws k) + ∑ k : Fin 5, (used c A (ws k)).card =
        ∑ k : Fin 5, (rdeg M A (ws k) + (used c A (ws k)).card) := (sum_add_distrib).symm
    omega
  -- Now define pdLo, ruLo, f2Lo, f3Lo, f4Lo and prove scanN_spec + b12_le!
  let pdLo := (EOpt.minPd o0) + (EOpt.minPd o1) + (EOpt.minPd o2) + (EOpt.minPd o3) + (EOpt.minPd o4)
  let ruLo := (EOpt.minRu o0) + (EOpt.minRu o1) + (EOpt.minRu o2) + (EOpt.minRu o3) + (EOpt.minRu o4)
  let f2Lo := (EOpt.minF2 o0) + (EOpt.minF2 o1) + (EOpt.minF2 o2) + (EOpt.minF2 o3) + (EOpt.minF2 o4)
  let f3Lo := (EOpt.minF3 o0) + (EOpt.minF3 o1) + (EOpt.minF3 o2) + (EOpt.minF3 o3) + (EOpt.minF3 o4)
  let f4Lo := (EOpt.minF4 o0) + (EOpt.minF4 o1) + (EOpt.minF4 o2) + (EOpt.minF4 o3) + (EOpt.minF4 o4)
  let sumMtHi := (EOpt.maxMt o0) + (EOpt.maxMt o1) + (EOpt.maxMt o2) + (EOpt.maxMt o3) + (EOpt.maxMt o4)
  have hu_pd_le : (UOpt.pd u0) + (UOpt.pd u1) + (UOpt.pd u2) + (UOpt.pd u3) + (UOpt.pd u4) ≤ pdA := by
    have hf : ∀ k : Fin 5, (UOpt.pd (uV k)) ≤ (EOpt.r (oV k)) + naV k + (EOpt.nw (oV k)) + (EOpt.p (oV k)) := fun k => by
      rw [(hV k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; dsimp only [naV]; rw [maxN_eq]; omega
    exact ny2_sum5_le (hf 0) (hf 1) (hf 2) (hf 3) (hf 4)
  have hpdLo_le : pdLo ≤ pdA := (ny2_sum5_le (hV 0).2.2.1.2.1 (hV 1).2.2.1.2.1 (hV 2).2.2.1.2.1 (hV 3).2.2.1.2.1 (hV 4).2.2.1.2.1).trans hu_pd_le
  have hruLo_le : ruLo ≤ ruA := ny2_sum5_le (hV 0).2.2.1.2.2.1 (hV 1).2.2.1.2.2.1 (hV 2).2.2.1.2.2.1 (hV 3).2.2.1.2.2.1 (hV 4).2.2.1.2.2.1
  have hsumMt_le : sumMt ≤ sumMtHi := ny2_sum5_le (hV 0).2.2.1.2.2.2.2.2.2.2.2.2.1 (hV 1).2.2.1.2.2.2.2.2.2.2.2.2.1 (hV 2).2.2.1.2.2.2.2.2.2.2.2.2.1 (hV 3).2.2.1.2.2.2.2.2.2.2.2.2.1 (hV 4).2.2.1.2.2.2.2.2.2.2.2.2.1
  have hsum_acY_P2e : P + 2 * eAY ≤ ∑ y ∈ Y, ac A y := by
    rw [← hY_acF4_eq]; apply sum_le_sum; intro y _
    rw [← ai_card]; exact card_le_card fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.2⟩
  have hsp_basic72 : 15 + pdA + 2 * s0 + 2 * need_act + 2 * eAY ≤ 72 := by
    have := hpd_tot_ge (P + 2 * eAY) hsum_acY_P2e; omega
  have h36_act : eRYW_p + s0 + 2 * need_act + (∑ y ∈ Y, (used c A y ∩ U3).card) + (24 - P - 2 * eAY) + t1m + t2m + (kETc - maxTc0 - maxTc1) ≤ 36 := by
    have h66 := hY_sum66; rw [sum_add_distrib, sum_add_distrib] at h66
    omega
  have hsnMin_le : 4 * nY5 - ((if Nat.blt 0 (EOpt.p o0) then minN nY5 (EOpt.maxRy o0) else 0) + (if Nat.blt 0 (EOpt.p o1) then minN nY5 (EOpt.maxRy o1) else 0) +
      (if Nat.blt 0 (EOpt.p o2) then minN nY5 (EOpt.maxRy o2) else 0) + (if Nat.blt 0 (EOpt.p o3) then minN nY5 (EOpt.maxRy o3) else 0) +
      (if Nat.blt 0 (EOpt.p o4) then minN nY5 (EOpt.maxRy o4) else 0)) ≤ s0 + need_act := by
    have hcap_le : ∀ k : Fin 5, (if Nat.blt 0 (EOpt.p (oV k)) then (if (UOpt.u (uV k)) == 7 then minN nY5 (UOpt.nwHi (uV k))
        else if (UOpt.u (uV k)) == 6 then minN kE0 (UOpt.nwHi (uV k)) else if (UOpt.u (uV k)) == 5 then minN kE1 (UOpt.nwHi (uV k))
        else if (UOpt.u (uV k)) == 3 then minN kE2 (UOpt.nwHi (uV k)) else 0) else 0) ≤
        if Nat.blt 0 (EOpt.p (oV k)) then minN nY5 (EOpt.maxRy (oV k)) else 0 := fun k => by
      by_cases hp : Nat.blt 0 (EOpt.p (oV k)) = true
      · rw [if_pos hp, if_pos hp]
        have hagg := (hV k).2.2.1.2.2.2.2.2.2.1
        have hpop : ∀ u : Fin 8, (u.1 == 7 ∨ u.1 == 6 ∨ u.1 == 5 ∨ u.1 == 3) → Nat.ble 2 (pop3 u.1) = true := by decide
        have hlt := huV_lt k
        by_cases h7 : (UOpt.u (uV k)) = 7
        · have hp2 := hpop ⟨(UOpt.u (uV k)), hlt⟩ (Or.inl (by simp [h7])); rw [hp2, if_pos rfl] at hagg
          simp only [h7, beq_self_eq_true, ↓reduceIte, minN_eq]; exact min_le_min le_rfl hagg
        · by_cases h6 : (UOpt.u (uV k)) = 6
          · have hp2 := hpop ⟨(UOpt.u (uV k)), hlt⟩ (Or.inr (Or.inl (by simp [h6]))); rw [hp2, if_pos rfl] at hagg
            simp only [beq_eq_false_iff_ne.mpr h7, h6, beq_self_eq_true, ↓reduceIte, minN_eq]
            exact min_le_min (by clear * - hY5_part; omega) hagg
          · by_cases h5 : (UOpt.u (uV k)) = 5
            · have hp2 := hpop ⟨(UOpt.u (uV k)), hlt⟩ (Or.inr (Or.inr (Or.inl (by simp [h5])))); rw [hp2, if_pos rfl] at hagg
              simp only [beq_eq_false_iff_ne.mpr h7, beq_eq_false_iff_ne.mpr h6, h5, beq_self_eq_true, ↓reduceIte, minN_eq]
              exact min_le_min (by clear * - hY5_part; omega) hagg
            · by_cases h3 : (UOpt.u (uV k)) = 3
              · have hp2 := hpop ⟨(UOpt.u (uV k)), hlt⟩ (Or.inr (Or.inr (Or.inr (by simp [h3])))); rw [hp2, if_pos rfl] at hagg
                simp only [beq_eq_false_iff_ne.mpr h7, beq_eq_false_iff_ne.mpr h6, beq_eq_false_iff_ne.mpr h5, h3, beq_self_eq_true, ↓reduceIte, minN_eq]
                exact min_le_min (by clear * - hY5_part; omega) hagg
              · simp only [beq_eq_false_iff_ne.mpr h7, beq_eq_false_iff_ne.mpr h6, beq_eq_false_iff_ne.mpr h5, beq_eq_false_iff_ne.mpr h3, ↓reduceIte]; exact Nat.zero_le _
      · rw [if_neg hp, if_neg hp]
    have hnd := hY5E.2.2.2.1; rw [Fin.sum_univ_five] at hnd
    have hnd' : 4 * nY5 - ((if Nat.blt 0 (EOpt.p (oV 0)) then (if (UOpt.u (uV 0)) == 7 then minN nY5 (UOpt.nwHi (uV 0)) else if (UOpt.u (uV 0)) == 6 then minN kE0 (UOpt.nwHi (uV 0)) else if (UOpt.u (uV 0)) == 5 then minN kE1 (UOpt.nwHi (uV 0)) else if (UOpt.u (uV 0)) == 3 then minN kE2 (UOpt.nwHi (uV 0)) else 0) else 0) + (if Nat.blt 0 (EOpt.p (oV 1)) then (if (UOpt.u (uV 1)) == 7 then minN nY5 (UOpt.nwHi (uV 1)) else if (UOpt.u (uV 1)) == 6 then minN kE0 (UOpt.nwHi (uV 1)) else if (UOpt.u (uV 1)) == 5 then minN kE1 (UOpt.nwHi (uV 1)) else if (UOpt.u (uV 1)) == 3 then minN kE2 (UOpt.nwHi (uV 1)) else 0) else 0) + (if Nat.blt 0 (EOpt.p (oV 2)) then (if (UOpt.u (uV 2)) == 7 then minN nY5 (UOpt.nwHi (uV 2)) else if (UOpt.u (uV 2)) == 6 then minN kE0 (UOpt.nwHi (uV 2)) else if (UOpt.u (uV 2)) == 5 then minN kE1 (UOpt.nwHi (uV 2)) else if (UOpt.u (uV 2)) == 3 then minN kE2 (UOpt.nwHi (uV 2)) else 0) else 0) + (if Nat.blt 0 (EOpt.p (oV 3)) then (if (UOpt.u (uV 3)) == 7 then minN nY5 (UOpt.nwHi (uV 3)) else if (UOpt.u (uV 3)) == 6 then minN kE0 (UOpt.nwHi (uV 3)) else if (UOpt.u (uV 3)) == 5 then minN kE1 (UOpt.nwHi (uV 3)) else if (UOpt.u (uV 3)) == 3 then minN kE2 (UOpt.nwHi (uV 3)) else 0) else 0) + (if Nat.blt 0 (EOpt.p (oV 4)) then (if (UOpt.u (uV 4)) == 7 then minN nY5 (UOpt.nwHi (uV 4)) else if (UOpt.u (uV 4)) == 6 then minN kE0 (UOpt.nwHi (uV 4)) else if (UOpt.u (uV 4)) == 5 then minN kE1 (UOpt.nwHi (uV 4)) else if (UOpt.u (uV 4)) == 3 then minN kE2 (UOpt.nwHi (uV 4)) else 0) else 0)) ≤ s0 + need_act :=
      Nat.sub_le_iff_le_add'.mp hnd
    exact (Nat.sub_le_sub_left (ny2_sum5_le (hcap_le 0) (hcap_le 1) (hcap_le 2) (hcap_le 3) (hcap_le 4)) (4 * nY5)).trans hnd'
  have hneedLo_le : 4 * nY5 - ((if Nat.blt 0 (EOpt.p o0) then minN nY5 (EOpt.maxRy o0) else 0) + (if Nat.blt 0 (EOpt.p o1) then minN nY5 (EOpt.maxRy o1) else 0) +
      (if Nat.blt 0 (EOpt.p o2) then minN nY5 (EOpt.maxRy o2) else 0) + (if Nat.blt 0 (EOpt.p o3) then minN nY5 (EOpt.maxRy o3) else 0) +
      (if Nat.blt 0 (EOpt.p o4) then minN nY5 (EOpt.maxRy o4) else 0)) -
      ((if (EOpt.p o0) == 0 then minN nY5 (EOpt.maxRy o0) else 0) + (if (EOpt.p o1) == 0 then minN nY5 (EOpt.maxRy o1) else 0) +
      (if (EOpt.p o2) == 0 then minN nY5 (EOpt.maxRy o2) else 0) + (if (EOpt.p o3) == 0 then minN nY5 (EOpt.maxRy o3) else 0) +
      (if (EOpt.p o4) == 0 then minN nY5 (EOpt.maxRy o4) else 0)) ≤ need_act := by
    have hcap0 : ∀ k : Fin 5, (if (EOpt.p (oV k)) == 0 then (nb (remaining M A) (ws k) ∩ Y5).card else 0) ≤
        if (EOpt.p (oV k)) == 0 then minN nY5 (EOpt.maxRy (oV k)) else 0 := fun k => by
      by_cases hp : ((EOpt.p (oV k)) == 0) = true
      · rw [if_pos hp, if_pos hp]
        have hct := (hY5E.1 k).2
        have hagg := (hV k).2.2.1.2.2.2.2.2.2.1
        have hpop : ∀ u : Fin 8, (u.1 == 7 ∨ u.1 == 6 ∨ u.1 == 5 ∨ u.1 == 3) → Nat.ble 2 (pop3 u.1) = true := by decide
        have hlt := huV_lt k
        by_cases h7 : (UOpt.u (uV k)) = 7
        · have hp2 := hpop ⟨(UOpt.u (uV k)), hlt⟩ (Or.inl (by simp [h7])); rw [hp2, if_pos rfl] at hagg
          simp only [h7, beq_self_eq_true, ↓reduceIte, minN_eq] at hct ⊢; exact hct.trans (min_le_min le_rfl hagg)
        · by_cases h6 : (UOpt.u (uV k)) = 6
          · have hp2 := hpop ⟨(UOpt.u (uV k)), hlt⟩ (Or.inr (Or.inl (by simp [h6]))); rw [hp2, if_pos rfl] at hagg
            simp only [beq_eq_false_iff_ne.mpr h7, h6, beq_self_eq_true, ↓reduceIte, minN_eq] at hct ⊢
            exact hct.trans (min_le_min (card_le_card (filter_subset _ _)) hagg)
          · by_cases h5 : (UOpt.u (uV k)) = 5
            · have hp2 := hpop ⟨(UOpt.u (uV k)), hlt⟩ (Or.inr (Or.inr (Or.inl (by simp [h5])))); rw [hp2, if_pos rfl] at hagg
              simp only [beq_eq_false_iff_ne.mpr h7, beq_eq_false_iff_ne.mpr h6, h5, beq_self_eq_true, ↓reduceIte, minN_eq] at hct ⊢
              exact hct.trans (min_le_min (card_le_card (filter_subset _ _)) hagg)
            · by_cases h3 : (UOpt.u (uV k)) = 3
              · have hp2 := hpop ⟨(UOpt.u (uV k)), hlt⟩ (Or.inr (Or.inr (Or.inr (by simp [h3])))); rw [hp2, if_pos rfl] at hagg
                simp only [beq_eq_false_iff_ne.mpr h7, beq_eq_false_iff_ne.mpr h6, beq_eq_false_iff_ne.mpr h5, h3, beq_self_eq_true, ↓reduceIte, minN_eq] at hct ⊢
                exact hct.trans (min_le_min (card_le_card (filter_subset _ _)) hagg)
              · simp only [beq_eq_false_iff_ne.mpr h7, beq_eq_false_iff_ne.mpr h6, beq_eq_false_iff_ne.mpr h5, beq_eq_false_iff_ne.mpr h3, ↓reduceIte] at hct
                exact hct.trans (Nat.zero_le _)
      · rw [if_neg hp, if_neg hp]
    have hs0_le : s0 ≤ (if (EOpt.p o0) == 0 then minN nY5 (EOpt.maxRy o0) else 0) + (if (EOpt.p o1) == 0 then minN nY5 (EOpt.maxRy o1) else 0) +
        (if (EOpt.p o2) == 0 then minN nY5 (EOpt.maxRy o2) else 0) + (if (EOpt.p o3) == 0 then minN nY5 (EOpt.maxRy o3) else 0) +
        (if (EOpt.p o4) == 0 then minN nY5 (EOpt.maxRy o4) else 0) := by
      dsimp only [s0, o0, o1, o2, o3, o4]; rw [Fin.sum_univ_five]
      exact ny2_sum5_le (hcap0 0) (hcap0 1) (hcap0 2) (hcap0 3) (hcap0 4)
    exact Nat.sub_le_iff_le_add'.mpr (hsnMin_le.trans (Nat.add_le_add_right hs0_le _))
  have hscan_he : ∀ (ryPHi ry0Hi : Nat),
      4 * nY5 - ryPHi ≤ s0 + need_act →
      4 * nY5 - ryPHi - ry0Hi ≤ need_act →
      (let snMin := 4 * nY5 - ryPHi; let needLo := 4 * nY5 - ryPHi - ry0Hi
       let spE := 15 + pdLo + 2 * snMin + 2 * eAY
       let mTe := minN 13 ((126 - spE) / 6)
       let Rm := minN (mTe - 3 - (csz3 - 1)) (minN ((24 - P - 2 * eAY + sumMtHi) / 3) (4 * (csz3 + 1)))
       (nY5 + 1) / 2 ≤ eAY ∧ eAY ≤ c2 nY5 - c2 (t1m - (6 - nY5)) - c2 (t2m - (6 - nY5)) ∧
       P + 2 * eAY ≤ 24 ∧ needLo ≤ minN nY5 3 * (6 - nY5) ∧
       spE ≤ 72 ∧ 40 + ruLo + t1m + t2m + 2 * snMin ≤ 100 ∧
       eRYW_p + snMin + 2 * (t1m + t2m) + (24 - P - 2 * eAY) ≤ 36 ∧
       4 ≤ Rm ∧ c2B + tblF4 6 csz3 (24 - P - 2 * eAY) Rm + eAY + needLo ≤ 15) := by
    clear hsnMin_le hneedLo_le
    intro ryPHi ry0Hi hsnM hndL
    dsimp only
    have hsp_le : 15 + pdLo + 2 * (4 * nY5 - ryPHi) + 2 * eAY ≤ ∑ v : V, pd M v := by
      have h := hpd_tot_ge (P + 2 * eAY) hsum_acY_P2e; clear * - h hpdLo_le hsnM; omega
    have hmT_le : (Triples M).card ≤ minN 13 ((126 - (15 + pdLo + 2 * (4 * nY5 - ryPHi) + 2 * eAY)) / 6) := by
      rw [minN_eq]; refine le_min hT13 (by clear * - hpd126 hsp_le; omega)
    have hR0_le : R0S.card ≤ minN (minN 13 ((126 - (15 + pdLo + 2 * (4 * nY5 - ryPHi) + 2 * eAY)) / 6) - 3 - (csz3 - 1))
        (minN ((24 - P - 2 * eAY + sumMtHi) / 3) (4 * (csz3 + 1))) := by
      rw [minN_eq, minN_eq, minN_eq]
      have h3R := hF4T.2.2.2.2.2.2.1; rw [← hP_eq] at h3R
      have hmt_hi : ∑ k : Fin 5, ((Triples M).attach.filter fun T => c T ∈ F4 ∧ ws k ∈ T.1).card ≤ sumMtHi :=
        (hW_mt_le.trans (Nat.sub_le _ _)).trans hsumMt_le
      have hc3_ge : csz3 - 1 ≤ c3Ex_act := by dsimp only [c3Ex_act]; clear * - hcsz3_def; omega
      rw [minN_eq] at hmT_le
      refine le_min (by clear * - hTri_ge hmT_le hc3_ge; omega) (le_min (by dsimp only [R0S, eAY, AY_F4, F4, Y, E, sumMtHi, P, o0, o1, o2, o3, o4] at h3R hmt_hi ⊢; clear * - h3R hmt_hi; omega) hR0S_le_mc)
    have hRm12 : minN (minN 13 ((126 - (15 + pdLo + 2 * (4 * nY5 - ryPHi) + 2 * eAY)) / 6) - 3 - (csz3 - 1))
        (minN ((24 - P - 2 * eAY + sumMtHi) / 3) (4 * (csz3 + 1))) ≤ 12 := by
      rw [minN_eq, minN_eq, minN_eq]; exact (min_le_left _ _).trans (by omega)
    have h15 := hpack15 _ hR0_le hRm12
    have hcsz12 : 1 ≤ csz3 ∧ csz3 ≤ 2 := by clear * - hcsz3_12; omega
    have htbl := Ny2DecideSound.tblF4_anti hS hDp (y1 := 6 - kETc) (y2 := 6) (csz3 := csz3) (totY := 24 - P - 2 * eAY) (Nat.sub_le 6 kETc) le_rfl hcsz12 ((Nat.sub_le _ _).trans (Nat.sub_le 24 P)) le_rfl hRm12
    have hneed_rem : 4 * nY5 - ryPHi - ry0Hi ≤ minN nY5 3 * (6 - nY5) := by
      have h1 := hY5E.2.2.2.2.2.1; rw [hYrem_c] at h1; exact hndL.trans h1
    have ht12_u3 : t1m + t2m ≤ ∑ y ∈ Y, (used c A y ∩ U3).card := by rw [← hcovY_sum]; exact (Nat.add_le_add hcovY_t1 hcovY_t2).trans (Nat.le_add_right _ _)
    exact ⟨heAY_lo, heAY_hi, hP2e_le24, hneed_rem,
      by clear * - hsp_le hpd72; omega,
      by clear * - hru_tot_ge hruLo_le hru100 hsnM ht12_u3; omega,
      by clear * - h36_act hsnM ht12_u3; omega,
      by clear * - hR0S_ge4 hR0_le; omega,
      by clear * - h15 htbl hndL; omega⟩
  have hscan := Ny2DecideSound.scanN_spec hS (csz3 := csz3) (t1m := t1m) (t2m := t2m) (c2B := c2B) (pdLo := pdLo) (ruLo := ruLo)
    (o0 := o0) (o1 := o1) (o2 := o2) (o3 := o3) (o4 := o4) (P := P) (eRYW_p := eRYW_p) (sumMtHi := sumMtHi)
    (nY5 := nY5) (eAY := eAY) ⟨hnY5_ge2, hnY5_le6⟩ (hscan_he _ _ hsnMin_le hneedLo_le)
  have hscan1 := hscan.1
  have hscan21 := hscan.2.1
  have hscan221 : (checkELeaf.scanN csz3 t1m t2m c2B pdLo ruLo o0 o1 o2 o3 o4 P eRYW_p sumMtHi (csz3 - 1) (csz3 + 1) 6 0 999 999).2.1 ≤ 2 * (s0 + need_act) + 2 * eAY :=
    hscan.2.2.1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hsnMin_le) _)
  have hscan222 : (checkELeaf.scanN csz3 t1m t2m c2B pdLo ruLo o0 o1 o2 o3 o4 P eRYW_p sumMtHi (csz3 - 1) (csz3 + 1) 6 0 999 999).2.2 ≤ 2 * (s0 + need_act) :=
    hscan.2.2.2.trans (Nat.mul_le_mul_left 2 hsnMin_le)
  clear hscan hscan_he hsnMin_le hneedLo_le
  -- Prove f2, f3, f4 global bounds (for checkELeaf_sound)
  have hf2_le : (UOpt.f2 u0) + (UOpt.f2 u1) + (UOpt.f2 u2) + (UOpt.f2 u3) + (UOpt.f2 u4) ≤ 69 - 2 * (t1m + t2m) := by
    have hf : ∀ k : Fin 5, (UOpt.f2 (uV k)) + (EOpt.p (oV k)) = (UOpt.pd (uV k)) + (EOpt.nw (oV k)) := fun k => by
      have h1 := (hV k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have h2 := (hV k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      omega
    have h0 := hf 0; have h1 := hf 1; have h2 := hf 2; have h3 := hf 3; have h4 := hf 4
    have ht : t1m + t2m ≤ ∑ y ∈ Y, (used c A y ∩ U3).card := by rw [← hcovY_sum]; exact (Nat.add_le_add hcovY_t1 hcovY_t2).trans (Nat.le_add_right _ _)
    have hsum_f2 : (UOpt.f2 u0) + (UOpt.f2 u1) + (UOpt.f2 u2) + (UOpt.f2 u3) + (UOpt.f2 u4) + P =
        ((UOpt.pd u0) + (UOpt.pd u1) + (UOpt.pd u2) + (UOpt.pd u3) + (UOpt.pd u4)) + eRYW_p := by
      dsimp only [P, eRYW_p, o0, o1, o2, o3, o4, u0, u1, u2, u3, u4] at h0 h1 h2 h3 h4 ⊢
      clear * - h0 h1 h2 h3 h4; omega
    clear * - hsum_f2 hu_pd_le hsp_basic72 h36_act hP2e_le24 ht; omega
  have hb12 : ((UOpt.pd u0) + (UOpt.pd u1) + (UOpt.pd u2) + (UOpt.pd u3) + (UOpt.pd u4)) + (20 - P) ≤ b1Lim csz3 c2B ∧
      ((UOpt.pd u0) + (UOpt.pd u1) + (UOpt.pd u2) + (UOpt.pd u3) + (UOpt.pd u4)) + 2 * (20 - P) ≤ b2Lim csz3 c2B := by
    let pdU := (UOpt.pd u0) + (UOpt.pd u1) + (UOpt.pd u2) + (UOpt.pd u3) + (UOpt.pd u4)
    have hpdU_le : pdU ≤ pdA := hu_pd_le
    have hspU : 15 + pdU + 2 * eAY ≤ 72 := by clear * - hpdU_le hsp_basic72; omega
    have hRm : R0S.card ≤ minN (minN 13 ((126 - (15 + pdU + 2 * eAY)) / 6) - 3 - (csz3 - 1)) (4 * (csz3 + 1)) := by
      have hsp_le : 15 + pdU + 2 * eAY ≤ ∑ v : V, pd M v := by
        have h := hpd_tot_ge (P + 2 * eAY) hsum_acY_P2e; clear * - h hpdU_le; omega
      have hc3_ge : csz3 - 1 ≤ c3Ex_act := by dsimp only [c3Ex_act]; clear * - hcsz3_def; omega
      rw [minN_eq, minN_eq]; clear * - hTri_ge hT13 hpd126 hsp_le hc3_ge hR0S_le_mc; omega
    have hRm12 : minN (minN 13 ((126 - (15 + pdU + 2 * eAY)) / 6) - 3 - (csz3 - 1)) (4 * (csz3 + 1)) ≤ 12 := by
      rw [minN_eq, minN_eq]; exact (min_le_left _ _).trans (by omega)
    have h15 := hpack15 _ hRm hRm12
    have hcsz12 : 1 ≤ csz3 ∧ csz3 ≤ 2 := by clear * - hcsz3_12; omega
    have htbl := Ny2DecideSound.tblF4_anti hS hDp (y1 := 6 - kETc) (y2 := 6) (csz3 := csz3) (totY := 24 - P - 2 * eAY) (Nat.sub_le 6 kETc) le_rfl hcsz12 ((Nat.sub_le _ _).trans (Nat.sub_le 24 P)) le_rfl hRm12
    exact Ny2DecideSound.b12_le hS hDp hcsz12 hc2B_le6 hP_le16 ⟨heAY_ge1, heAY_le15⟩ hP2e_le24 (by clear * - hspU; omega) hspU (hR0S_ge4.trans hRm) (by dsimp only [pdU] at h15 htbl; clear * - h15 htbl; omega)
  have hf3_le : (UOpt.f3 u0) + (UOpt.f3 u1) + (UOpt.f3 u2) + (UOpt.f3 u3) + (UOpt.f3 u4) ≤ b1Lim csz3 c2B := by
    have hf : ∀ k : Fin 5, (UOpt.f3 (uV k)) = (UOpt.pd (uV k)) + 4 - (EOpt.p (oV k)) := fun k => (hV k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hp4 : ∀ k : Fin 5, (EOpt.p (oV k)) ≤ 4 := fun k => by
      rw [(hV k).2.2.2.1]
      have hinj : Set.InjOn Prod.snd (A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty : Set Entry) := fun q1 h1 q2 h2 heq => by
        by_contra hne; exact disjoint_left.mp ((hA.2 q1 (mem_filter.mp h1).1 q2 (mem_filter.mp h2).1 hne).2 heq) (mem_filter.mp h1).2.2.1 (mem_filter.mp h2).2.2.1
      rw [← card_image_of_injOn hinj]; exact (card_le_card (image_subset_iff.mpr fun q hq => (mem_filter.mp hq).2.1)).trans hF4_c.le
    have h0 := hf 0; have h1 := hf 1; have h2 := hf 2; have h3 := hf 3; have h4 := hf 4
    have p0' := hp4 0; have p1' := hp4 1; have p2' := hp4 2; have p3' := hp4 3; have p4' := hp4 4
    have hb1 := hb12.1; dsimp only [P, o0, o1, o2, o3, o4, u0, u1, u2, u3, u4] at h0 h1 h2 h3 h4 p0' p1' p2' p3' p4' hb1 ⊢; clear * - h0 h1 h2 h3 h4 p0' p1' p2' p3' p4' hb1; omega
  have hf4_le : (UOpt.f4 u0) + (UOpt.f4 u1) + (UOpt.f4 u2) + (UOpt.f4 u3) + (UOpt.f4 u4) ≤ b2Lim csz3 c2B := by
    have hf : ∀ k : Fin 5, (UOpt.f4 (uV k)) = (UOpt.pd (uV k)) + 8 - 2 * (EOpt.p (oV k)) := fun k => (hV k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hp4 : ∀ k : Fin 5, (EOpt.p (oV k)) ≤ 4 := fun k => by
      rw [(hV k).2.2.2.1]
      have hinj : Set.InjOn Prod.snd (A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty : Set Entry) := fun q1 h1 q2 h2 heq => by
        by_contra hne; exact disjoint_left.mp ((hA.2 q1 (mem_filter.mp h1).1 q2 (mem_filter.mp h2).1 hne).2 heq) (mem_filter.mp h1).2.2.1 (mem_filter.mp h2).2.2.1
      rw [← card_image_of_injOn hinj]; exact (card_le_card (image_subset_iff.mpr fun q hq => (mem_filter.mp hq).2.1)).trans hF4_c.le
    have h0 := hf 0; have h1 := hf 1; have h2 := hf 2; have h3 := hf 3; have h4 := hf 4
    have p0' := hp4 0; have p1' := hp4 1; have p2' := hp4 2; have p3' := hp4 3; have p4' := hp4 4
    have hb2 := hb12.2; dsimp only [P, o0, o1, o2, o3, o4, u0, u1, u2, u3, u4] at h0 h1 h2 h3 h4 p0' p1' p2' p3' p4' hb2 ⊢; clear * - h0 h1 h2 h3 h4 p0' p1' p2' p3' p4' hb2; omega
  -- Wire checkC3Ex_sound -> checkNy5Leaf_sound -> checkULeaf_sound -> checkELeaf_sound -> checkEw_sound!
  have hcheck_ew_true : checkEw m1 m2 csz3 ew = true := by
    apply Ny2DecideSound.checkEw_sound hS (hV 0).1 (hV 1).1 (hV 2).1 (hV 3).1 (hV 4).1
    have ht12_u3_g : t1m + t2m ≤ ∑ y ∈ Y, (used c A y ∩ U3).card := by
      rw [← hcovY_sum]; exact (Nat.add_le_add hcovY_t1 hcovY_t2).trans (Nat.le_add_right _ _)
    refine ⟨by dsimp only [pdLo, o0, o1, o2, o3, o4] at hpdLo_le ⊢; clear * - hpdLo_le hsp_basic72 heAY_ge1; omega,
      by dsimp only [ruLo, t1m, t2m, o0, o1, o2, o3, o4] at hruLo_le ht12_u3_g ⊢; clear * - hru_tot_ge hruLo_le hru100 ht12_u3_g; omega,
      (ny2_sum5_le (hV 0).2.2.1.2.2.2.1 (hV 1).2.2.1.2.2.2.1 (hV 2).2.2.1.2.2.2.1 (hV 3).2.2.1.2.2.2.1 (hV 4).2.2.1.2.2.2.1).trans hf2_le,
      (ny2_sum5_le (hV 0).2.2.1.2.2.2.2.1 (hV 1).2.2.1.2.2.2.2.1 (hV 2).2.2.1.2.2.2.2.1 (hV 3).2.2.1.2.2.2.2.1 (hV 4).2.2.1.2.2.2.2.1).trans hf3_le,
      (ny2_sum5_le (hV 0).2.2.1.2.2.2.2.2.1 (hV 1).2.2.1.2.2.2.2.2.1 (hV 2).2.2.1.2.2.2.2.2.1 (hV 3).2.2.1.2.2.2.2.2.1 (hV 4).2.2.1.2.2.2.2.2.1).trans hf4_le,
      (hedge_compat 0 1 (by decide) (by decide)).1, (hedge_compat 0 2 (by decide) (by decide)).1,
      (hedge_compat 1 2 (by decide) (by decide)).1, (hedge_compat 0 3 (by decide) (by decide)).1,
      (hedge_compat 1 3 (by decide) (by decide)).1, (hedge_compat 2 3 (by decide) (by decide)).1,
      (hedge_compat 0 4 (by decide) (by decide)).1, (hedge_compat 1 4 (by decide) (by decide)).1,
      (hedge_compat 2 4 (by decide) (by decide)).1, ?_⟩
    apply Ny2DecideSound.checkELeaf_sound hS hP_le16 hcsz3_mna6 (hV 0).2.1 (hV 1).2.1 (hV 2).2.1 (hV 3).2.1 (hV 4).2.1
      rfl rfl rfl rfl rfl
      ⟨(hV 0).2.2.1.2.1, (hV 0).2.2.1.2.2.1, (hV 0).2.2.1.2.2.2.1, (hV 0).2.2.1.2.2.2.2.1, (hV 0).2.2.1.2.2.2.2.2.1⟩
      ⟨(hV 1).2.2.1.2.1, (hV 1).2.2.1.2.2.1, (hV 1).2.2.1.2.2.2.1, (hV 1).2.2.1.2.2.2.2.1, (hV 1).2.2.1.2.2.2.2.2.1⟩
      ⟨(hV 2).2.2.1.2.1, (hV 2).2.2.1.2.2.1, (hV 2).2.2.1.2.2.2.1, (hV 2).2.2.1.2.2.2.2.1, (hV 2).2.2.1.2.2.2.2.2.1⟩
      ⟨(hV 3).2.2.1.2.1, (hV 3).2.2.1.2.2.1, (hV 3).2.2.1.2.2.2.1, (hV 3).2.2.1.2.2.2.2.1, (hV 3).2.2.1.2.2.2.2.2.1⟩
      ⟨(hV 4).2.2.1.2.1, (hV 4).2.2.1.2.2.1, (hV 4).2.2.1.2.2.2.1, (hV 4).2.2.1.2.2.2.2.1, (hV 4).2.2.1.2.2.2.2.2.1⟩
      hf2_le hf3_le hf4_le
    refine ⟨hscan1, by dsimp only [pdLo, ruLo, t1m, t2m, P, eRYW_p, sumMtHi, c2B, o0, o1, o2, o3, o4, u0, u1, u2, u3, u4] at hu_pd_le hscan221 hsp_basic72 ⊢; clear * - hscan221 hu_pd_le hsp_basic72; omega, by rw [← hcovY_sum] at hru_tot_ge; dsimp only [pdLo, ruLo, ruA, cov0, cov1, cov2, c0_0, c0_1, c0_2, c0_3, c1_0, c1_1, c1_2, c1_3, c2_0, c2_1, c2_2, c2_3, nv, t1m, t2m, P, eRYW_p, sumMtHi, c2B, o0, o1, o2, o3, o4, u0, u1, u2, u3, u4] at hcov0_le hcov1_le hcov2_le hscan222 hru_tot_ge ⊢; clear * - hscan222 hru_tot_ge hru100 hcov0_le hcov1_le hcov2_le; omega,
      (hedge_compat 0 1 (by decide) (by decide)).2, (hedge_compat 0 2 (by decide) (by decide)).2,
      (hedge_compat 1 2 (by decide) (by decide)).2, (hedge_compat 0 3 (by decide) (by decide)).2,
      (hedge_compat 1 3 (by decide) (by decide)).2, (hedge_compat 2 3 (by decide) (by decide)).2,
      (hedge_compat 0 4 (by decide) (by decide)).2, (hedge_compat 1 4 (by decide) (by decide)).2,
      (hedge_compat 2 4 (by decide) (by decide)).2, ?_⟩
    apply Ny2DecideSound.checkULeaf_sound hS hex0_01 hex1_01 hcsz3_una6 (by rw [← hcovY_sum] at hru_tot_ge; dsimp only [ruA, cov0, cov1, cov2, c0_0, c0_1, c0_2, c0_3, c1_0, c1_1, c1_2, c1_3, c2_0, c2_1, c2_2, c2_3, nv, t1m, t2m, o0, o1, o2, o3, o4, u0, u1, u2, u3, u4] at hru_tot_ge hcov0_le hcov1_le hcov2_le ⊢; clear * - hru_tot_ge hru100 hcov0_le hcov1_le hcov2_le; omega)
    have hsolo : ∀ k : Fin 5, 0 < (EOpt.p (oV k)) →
        (EOpt.nw (oV k)) + (EOpt.p (oV k)) + uYW m1 m2 k.1 +
          soloYCnt ew (and3 (UOpt.miss u0) fm) (and3 (UOpt.miss u1) fm) (and3 (UOpt.miss u2) fm) (and3 (UOpt.miss u3) fm) (and3 (UOpt.miss u4) fm) k.1 ≤ 6 := fun k hpk => by
      have hs := ny2_soloY_bound hL hM hA hws_inj his_inj hAxw1 hAxw2 hT0_eq hT0c hB1c hB2c hnoP34
        rfl hYcard hWeq hdisj_YW hxW hun_V rfl hdisj_FU hm1_b hm2_b hm1_pop hm2_pop hB1_no_x hB2_no_x hcsz3_def hew_b
        huV_bits hex0_eq1 hex1_eq1 k
      have hm_eq : ∀ i : Fin 5, (UOpt.miss (uV i)) = diff3 (UOpt.u (uV i)) (buW m1 m2 i.1) := fun i => (hV i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hr_eq : (EOpt.r (oV k)) = rdeg M A (ws k) := (hV k).2.2.2.2.2.2.2.2.2.2.1 hpk
      have hnw_eq : (EOpt.nw (oV k)) = (nb (remaining M A) (ws k) ∩ Y).card := by
        rw [hnbWY_eq k, ← hr_eq, (hV k).2.2.2.2.2.1, (hV k).2.2.2.2.1]
      rw [hm_eq 0, hm_eq 1, hm_eq 2, hm_eq 3, hm_eq 4, hnw_eq, (hV k).2.2.2.1]; exact hs
    refine ⟨hnaV_le_ma 0, hnaV_le_ma 1, hnaV_le_ma 2, hnaV_le_ma 3, hnaV_le_ma 4,
      by dsimp only [pdA, na0, na1, na2, na3, na4, naV, faV, fm, pdLo, ruLo, t1m, t2m, P, eRYW_p, sumMtHi, c2B, o0, o1, o2, o3, o4, u0, u1, u2, u3, u4] at hsp_basic72 hscan221 ⊢; clear * - hscan221 hsp_basic72; omega, hcsz3_na6,
      hsolo 0, hsolo 1, hsolo 2, hsolo 3, hsolo 4, ?_⟩
    apply Ny2DecideSound.checkNy5Leaf_sound hS (nY5 := nY5) (kE0 := kE0) (kE1 := kE1) (kE2 := kE2) (s0 := s0) (kETc := kETc) (eAY := eAY)
      ⟨hnY5_ge2, hnY5_le6⟩ hscan21 (by dsimp only [pdA, na0, na1, na2, na3, na4, naV, faV, fm, o0, o1, o2, o3, o4, u0, u1, u2, u3, u4] at hsp_basic72 ⊢; clear * - hsp_basic72 heAY_lo; omega) (by simp only [t1m, t2m, yRem, nY5] at heAY_lo heAY_hi ⊢; clear * - heAY_lo heAY_hi; omega)
      (by simp only [maxN_eq, t1m, t2m, yRem, cov0, cov1, cov2, c0_0, c0_1, c0_2, c0_3, c1_0, c1_1, c1_2, c1_3, c2_0, c2_1, c2_2, c2_3, nv, o0, o1, o2, o3, o4, u0, u1, u2, u3, u4] at hkE0_lo_t1 hkE1_lo_t2 hkE0_cov0 hkE1_cov1 hkE2_cov2 ⊢; clear * - hY5_part hkE0_lo_t1 hkE1_lo_t2 hkE0_cov0 hkE1_cov1 hkE2_cov2; omega) (by simp only [maxN_eq, t1m, yRem, cov0, c0_0, c0_1, c0_2, c0_3, nv, o0, o1, o2, o3, o4, u0, u1, u2, u3, u4] at hkE0_lo_t1 hkE0_cov0 ⊢; clear * - hY5_part hkE0_lo_t1 hkE0_cov0; omega) (by simp only [maxN_eq, t2m, yRem, cov1, c1_0, c1_1, c1_2, c1_3, nv, o0, o1, o2, o3, o4, u0, u1, u2, u3, u4] at hkE1_lo_t2 hkE1_cov1 ⊢; clear * - hY5_part hkE1_lo_t2 hkE1_cov1; omega) (by simp only [yRem, cov2, c2_0, c2_1, c2_2, c2_3, nv, o0, o1, o2, o3, o4, u0, u1, u2, u3, u4] at hkE2_cov2 ⊢; clear * - hY5_part hkE2_cov2; omega)
    dsimp only
    have hn0_eq : nY5 - (kE0 + kE1 + kE2) = n0 := by clear * - hY5_part; omega
    rw [hn0_eq]
    -- Extract all intermediate lets of checkNy5Leaf_sound cleanly!
    let capN0 (u : UOpt) : Nat := if (UOpt.u u) == 7 then minN n0 (UOpt.nwHi u) else 0
    let capTot (u : UOpt) : Nat :=
      if (UOpt.u u) == 7 then minN nY5 (UOpt.nwHi u) else if (UOpt.u u) == 6 then minN kE0 (UOpt.nwHi u)
      else if (UOpt.u u) == 5 then minN kE1 (UOpt.nwHi u) else if (UOpt.u u) == 3 then minN kE2 (UOpt.nwHi u) else 0
    let ryN0P := (if Nat.blt 0 (EOpt.p o0) then capN0 u0 else 0) + (if Nat.blt 0 (EOpt.p o1) then capN0 u1 else 0) +
                 (if Nat.blt 0 (EOpt.p o2) then capN0 u2 else 0) + (if Nat.blt 0 (EOpt.p o3) then capN0 u3 else 0) + (if Nat.blt 0 (EOpt.p o4) then capN0 u4 else 0)
    let ryTotP := (if Nat.blt 0 (EOpt.p o0) then capTot u0 else 0) + (if Nat.blt 0 (EOpt.p o1) then capTot u1 else 0) +
                  (if Nat.blt 0 (EOpt.p o2) then capTot u2 else 0) + (if Nat.blt 0 (EOpt.p o3) then capTot u3 else 0) + (if Nat.blt 0 (EOpt.p o4) then capTot u4 else 0)
    let ryN0_0 := ((if (EOpt.p o0) == 0 then capN0 u0 else 0) + (if (EOpt.p o1) == 0 then capN0 u1 else 0) + (if (EOpt.p o2) == 0 then capN0 u2 else 0)) +
      minN ((if (EOpt.p o3) == 0 then capN0 u3 else 0) + (if (EOpt.p o4) == 0 then capN0 u4 else 0)) s034Cap
    let ryTot_0 := ((if (EOpt.p o0) == 0 then capTot u0 else 0) + (if (EOpt.p o1) == 0 then capTot u1 else 0) + (if (EOpt.p o2) == 0 then capTot u2 else 0)) +
      minN ((if (EOpt.p o3) == 0 then capTot u3 else 0) + (if (EOpt.p o4) == 0 then capTot u4 else 0)) s034Cap
    have hs0_le_ry : s0 ≤ ryTot_0 := by
      have h := hY5E.2.1; rw [Fin.sum_univ_three] at h; exact h
    have hneedN0_le : 4 * n0 - ryN0P - minN s0 ryN0_0 ≤ needN0_act := by
      have h := hY5E.2.2.1; rw [Fin.sum_univ_five, Fin.sum_univ_three] at h; exact h
    have hneed_le : maxN (4 * n0 - ryN0P - minN s0 ryN0_0) (4 * nY5 - ryTotP - s0) ≤ need_act := by
      have h := hY5E.2.2.2.1; rw [Fin.sum_univ_five] at h; rw [maxN_eq]
      exact max_le (hneedN0_le.trans (sum_le_sum_of_subset (filter_subset _ _))) h
    let needN0 := 4 * n0 - ryN0P - minN s0 ryN0_0
    let need := maxN needN0 (4 * nY5 - ryTotP - s0)
    let minZ0 := (needN0 + 1) / 2
    let minZ := maxN minZ0 ((need + 2) / 3)
    let zNoZ0 := if kE == 0 then 0 else (need + minN 3 kE - 1) / minN 3 kE
    let u3YremMin := maxN (maxN (3 * minZ0) (2 * minZ)) (if needN0 == 0 && Nat.blt 0 need then minN 3 (2 * zNoZ0) else 0)
    let u3Y := maxN (cov0 + cov1 + maxN cov2 kE2) (kE + u3YremMin)
    have hZ0_ge : minZ0 ≤ Z0.card := by have h1 := hY5E.2.2.2.2.2.2.1; dsimp only [minZ0, needN0_act, Z0, Y5_0, Yrem, Y5, Y, E] at h1 hneedN0_le ⊢; clear * - h1 hneedN0_le; omega
    have hZall_ge : minZ ≤ Zall.card := by
      have h1 := hY5E.2.2.2.2.2.2.2.1
      have hZ0_sub : Z0 ⊆ Zall := fun z hz => by
        obtain ⟨hzR, y, hy⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨hzR, y, mem_inter.mpr ⟨(mem_inter.mp hy).1, (mem_filter.mp (mem_inter.mp hy).2).1⟩⟩
      have h01 := card_le_card hZ0_sub; dsimp only [minZ, need, needN0, need_act, Zall, Yrem, Y5, Y, E] at h1 h01 hneed_le ⊢; rw [maxN_eq]; clear * - h1 h01 hZ0_ge hneed_le; omega
    have hu3Yrem_le : u3YremMin ≤ ∑ z ∈ Yrem, (used c A z ∩ U3).card := by
      have h1 : 3 * Z0.card ≤ ∑ z ∈ Yrem, (used c A z ∩ U3).card := by
        have h := sum_le_sum (fun z hz => (hY5E.2.2.2.2.2.2.2.2.1 z hz).1.ge)
        rw [sum_const, smul_eq_mul] at h; exact (Nat.mul_comm 3 Z0.card).le.trans (h.trans (sum_le_sum_of_subset (filter_subset _ _)))
      have h2 : 2 * Zall.card ≤ ∑ z ∈ Yrem, (used c A z ∩ U3).card := by
        have h := sum_le_sum (fun z hz => (hY5E.2.2.2.2.2.2.2.2.2.1 z hz).1)
        rw [sum_const, smul_eq_mul] at h; exact (Nat.mul_comm 2 Zall.card).le.trans (h.trans (sum_le_sum_of_subset (filter_subset _ _)))
      dsimp only [u3YremMin]; rw [maxN_eq, maxN_eq]
      refine max_le (max_le (by clear * - h1 hZ0_ge; omega) (by clear * - h2 hZall_ge; omega)) ?_
      split_ifs with hcond
      · simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hcond
        by_cases hZ0p : 0 < Z0.card
        · rw [minN_eq]; exact (min_le_left _ _).trans (by clear * - h1 hZ0p; omega)
        · have hZ0e : Z0.card = 0 := by clear * - hZ0p; omega
          have hnz := hY5E.2.2.2.2.2.2.2.2.2.2 hZ0e
          have hneed_pos : 0 < need_act := by dsimp only [need, needN0] at hcond; clear * - hcond hneed_le; omega
          have hkE_pos : 0 < kE := by
            by_contra h0; have hk0 : kE = 0 := by clear * - h0; omega
            dsimp only [kE] at hk0; rw [hk0, minN_eq, Nat.min_zero, Nat.mul_zero] at hnz; dsimp only [need_act, Y5, Yrem, Y, E] at hneed_pos hnz; clear * - hneed_pos hnz; omega
          have hz_le : zNoZ0 ≤ Zall.card := by
            dsimp only [zNoZ0]; rw [if_neg (by simp only [beq_iff_eq]; clear * - hkE_pos; omega)]
            have hm_pos : 0 < minN 3 kE := by rw [minN_eq]; clear * - hkE_pos; omega
            exact (Nat.div_le_iff_le_mul_add_pred hm_pos).mpr (by
              have hnz2 : need ≤ minN 3 kE * Zall.card := (hneed_le.trans hnz).trans (Nat.mul_comm _ _).le; clear * - hnz2 hm_pos; omega)
          rw [minN_eq]; exact (min_le_right _ _).trans (by clear * - h2 hz_le; omega)
      · exact Nat.zero_le _
    have hu3Y_le_sum : u3Y ≤ ∑ y ∈ Y, (used c A y ∩ U3).card := by
      have hsd : Y = Y5 ∪ Yrem := (union_sdiff_of_subset hY5_sub).symm
      have hsplit : ∑ y ∈ Y, (used c A y ∩ U3).card = kE + ∑ z ∈ Yrem, (used c A z ∩ U3).card := by
        have hd_yr : Disjoint Y5 Yrem := disjoint_sdiff_self_right
        rw [hsd, sum_union hd_yr, hY5_u3_eq]
      dsimp only [u3Y]; rw [maxN_eq]
      refine max_le ?_ (by clear * - hsplit hu3Yrem_le; omega)
      rw [← hcovY_sum, maxN_eq]; clear * - hcov0_le hcov1_le hcov2_le hkE2_le_covY2; omega
    have hu3Y_ub : u3Y ≤ kE + 3 * yRem := by
      have hsd : Y = Y5 ∪ Yrem := (union_sdiff_of_subset hY5_sub).symm
      have hsplit : ∑ y ∈ Y, (used c A y ∩ U3).card = kE + ∑ z ∈ Yrem, (used c A z ∩ U3).card := by
        have hd_yr : Disjoint Y5 Yrem := disjoint_sdiff_self_right
        rw [hsd, sum_union hd_yr, hY5_u3_eq]
      have hU3c : U3.card ≤ 3 := by dsimp only [U3]; exact (card_insert_le _ _).trans (by exact Nat.succ_le_succ (card_insert_le _ _))
      have hrem3 : ∑ z ∈ Yrem, (used c A z ∩ U3).card ≤ 3 * yRem := by
        have h1 := sum_le_sum (s := Yrem) (fun z _ => (card_le_card (inter_subset_right (s₁ := used c A z) (s₂ := U3))).trans hU3c)
        rw [sum_const, smul_eq_mul, hYrem_c] at h1; clear * - h1; omega
      clear * - hu3Y_le_sum hsplit hrem3; omega
    let ryTotPEff := if Nat.blt 0 needP then minN ryTotP (nPosP * nY5 - needP * kETc) else ryTotP
    let needK := maxN need (4 * nY5 - ryTotPEff - s0)
    have hneedK_le : needK ≤ need_act := by
      dsimp only [needK]; rw [maxN_eq]; refine max_le hneed_le ?_
      have hsum4 := sum_le_sum hY5_deg4
      rw [sum_const, smul_eq_mul, sum_add_distrib] at hsum4
      have hdc_W5 : ∑ y ∈ Y5, (nb (remaining M A) y ∩ W).card = ∑ k : Fin 5, (nb (remaining M A) (ws k) ∩ Y5).card := by
        have h1 : ∀ y ∈ Y5, (nb (remaining M A) y ∩ W).card = ∑ w ∈ W, if ({y, w} : B) ∈ remaining M A then 1 else 0 := fun y _ => by
          rw [card_eq_sum_ones, ← sum_filter]; congr 1; ext w; simp only [mem_inter, mem_nb, mem_filter]; exact and_comm
        have h2 : ∀ w ∈ W, (nb (remaining M A) w ∩ Y5).card = ∑ y ∈ Y5, if ({y, w} : B) ∈ remaining M A then 1 else 0 := fun w _ => by
          rw [card_eq_sum_ones, ← sum_filter]; congr 1; ext y; simp only [mem_inter, mem_nb, mem_filter]; rw [Finset.pair_comm]; exact and_comm
        rw [sum_congr rfl h1, sum_comm, ← sum_congr rfl h2, ny2_sum_W hws_inj hWeq]
      rw [hdc_W5] at hsum4
      have hsplit_W : ∑ k : Fin 5, (nb (remaining M A) (ws k) ∩ Y5).card =
          (∑ k : Fin 5, if Nat.blt 0 (EOpt.p (oV k)) then (nb (remaining M A) (ws k) ∩ Y5).card else 0) + s0 := by
        dsimp only [s0]; rw [← sum_add_distrib]; apply sum_congr rfl; intro k _
        by_cases hp : (EOpt.p (oV k)) = 0
        · simp [hp, Nat.blt_eq]
        · simp [hp, Nat.blt_eq, Nat.pos_of_ne_zero hp]
      have hposP_le : (∑ k : Fin 5, if Nat.blt 0 (EOpt.p (oV k)) then (nb (remaining M A) (ws k) ∩ Y5).card else 0) ≤ ryTotPEff := by
        have h1 : (∑ k : Fin 5, if Nat.blt 0 (EOpt.p (oV k)) then (nb (remaining M A) (ws k) ∩ Y5).card else 0) ≤ ryTotP := by
          have hterm : ∀ k : Fin 5, (if Nat.blt 0 (EOpt.p (oV k)) then (nb (remaining M A) (ws k) ∩ Y5).card else 0) ≤
              (if Nat.blt 0 (EOpt.p (oV k)) then capTot (uV k) else 0) := fun k => by
            split_ifs
            · exact (hY5E.1 k).2
            · exact Nat.zero_le _
          exact (sum_le_sum fun k _ => hterm k).trans (by rw [Fin.sum_univ_five])
        dsimp only [ryTotPEff]; split_ifs with hnp
        · rw [minN_eq]; refine le_min h1 ?_; have h2 := hneedP_bounds.2; clear * - h2; omega
        · exact h1
      rw [hsplit_W] at hsum4; dsimp only [need_act, nY5] at hsum4 ⊢; clear * - hsum4 hposP_le; omega
    -- sumAcY lower bound!
    let exAc0 := if csz3 == 1 then kE0 + kE1 - kETc + maxN cov2 kE2 else kEPc
    let exAc1 := if ex0 == 0 then maxN exAc0 ((cov0 - (t1m + 1)) + (if csz3 == 1 then maxN cov2 kE2 else 0)) else exAc0
    let exAcU3 := if ex1 == 0 then maxN exAc1 ((cov1 - (t2m + 1)) + (if csz3 == 1 then maxN cov2 kE2 else 0)) else exAc1
    let sumAcRem := maxN (4 * minZ0 + needN0) (2 * minZ + need)
    let sumAcY := maxN (P + 2 * eAY + exAcU3) (maxN (2 * eAY + kEPc) (4 * kE + 2 * n0) + sumAcRem)
    have hsumAcY_le : sumAcY ≤ ∑ y ∈ Y, ac A y := by
      have hac_split : ∀ y : V, (A.filter fun q => q.2 ∈ F4 ∧ y ∈ q.1).card + (A.filter fun q => q.2 ∈ U3 ∧ y ∈ q.1).card ≤ ac A y := fun y => by
        rw [← ai_card]
        have hd : Disjoint (A.filter fun q => q.2 ∈ F4 ∧ y ∈ q.1) (A.filter fun q => q.2 ∈ U3 ∧ y ∈ q.1) :=
          disjoint_left.mpr fun q h1 h2 => disjoint_left.mp hdisj_FU (mem_filter.mp h1).2.1 (mem_filter.mp h2).2.1
        have hsub : (A.filter fun q => q.2 ∈ F4 ∧ y ∈ q.1) ∪ (A.filter fun q => q.2 ∈ U3 ∧ y ∈ q.1) ⊆ ai A y :=
          union_subset (fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.2⟩)
            (fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.2⟩)
        rw [← card_union_of_disjoint hd]; exact card_le_card hsub
      have hbr1 : P + 2 * eAY + exAcU3 ≤ ∑ y ∈ Y, ac A y := by
        have h1 := sum_le_sum (s := Y) fun y _ => hac_split y
        rw [sum_add_distrib, hY_acF4_eq] at h1
        have h2 := hY_acU3_ex.1; dsimp only [exAcU3, exAc1, exAc0] at h2 ⊢; clear * - h1 h2; omega
      have hbr2 : maxN (2 * eAY + kEPc) (4 * kE + 2 * n0) + sumAcRem ≤ ∑ y ∈ Y, ac A y := by
        have hsd : Y = Y5 ∪ Yrem := (union_sdiff_of_subset hY5_sub).symm
        have hd_yr : Disjoint Y5 Yrem := disjoint_sdiff_self_right
        rw [hsd, sum_union hd_yr]
        have hY5_ac1 : 2 * eAY + kEPc ≤ ∑ y ∈ Y5, ac A y := by
          have h1 := sum_le_sum (s := Y5) fun y _ => hac_split y
          rw [sum_add_distrib] at h1; have h2 := hY_acU3_ex.2.1; clear * - h1 h2 hY5_acF4_2e; omega
        have hY5_ac2 : 4 * kE + 2 * n0 ≤ ∑ y ∈ Y5, ac A y := by
          have hdisj_U0 : Disjoint (Y5_1 ∪ Y5_2 ∪ Y5_3) Y5_0 :=
            disjoint_left.mpr fun y hU h0 => by
              obtain ⟨_, hn1, hn2, hn3⟩ := mem_filter.mp h0
              rcases mem_union.mp hU with h12 | h3
              · rcases mem_union.mp h12 with h1 | h2
                · exact hn1 (mem_filter.mp h1).2
                · exact hn2 (mem_filter.mp h2).2
              · exact hn3 (mem_filter.mp h3).2
          have hun_Y5 : (Y5_1 ∪ Y5_2 ∪ Y5_3) ∪ Y5_0 = Y5 := by
            ext y; simp only [Y5_1, Y5_2, Y5_3, Y5_0, mem_union, mem_filter]; constructor
            · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
            · intro h; by_cases h1 : is 1 ∈ used c A y; exact Or.inl (Or.inl (Or.inl ⟨h, h1⟩))
              by_cases h2 : is 2 ∈ used c A y; exact Or.inl (Or.inl (Or.inr ⟨h, h2⟩))
              by_cases h3 : is 3 ∈ used c A y; exact Or.inl (Or.inr ⟨h, h3⟩)
              exact Or.inr ⟨h, h1, h2, h3⟩
          rw [← hun_Y5, sum_union hdisj_U0]
          have hU4 : ∀ y ∈ Y5_1 ∪ Y5_2 ∪ Y5_3, 4 ≤ ac A y := fun y hyU => by
            have hy5 := hY5_U_sub hyU; have hp := hy5p y hy5; have hF4y := hF4_Y y (hY5_sub hy5)
            have hU3_1 : 1 ≤ (used c A y ∩ U3).card := card_pos.mpr (by
              rcases mem_union.mp hyU with h12 | h3
              · rcases mem_union.mp h12 with h1 | h2
                · exact ⟨is 1, mem_inter.mpr ⟨(mem_filter.mp h1).2, by simp [U3]⟩⟩
                · exact ⟨is 2, mem_inter.mpr ⟨(mem_filter.mp h2).2, by simp [U3]⟩⟩
              · exact ⟨is 3, mem_inter.mpr ⟨(mem_filter.mp h3).2, by simp [U3]⟩⟩)
            have hu5 : 5 ≤ (used c A y).card := by
              have := card_le_card (union_subset hF4y (inter_subset_left (s₂ := U3)))
              rw [card_union_of_disjoint (Disjoint.mono_right inter_subset_right hdisj_FU), hF4_c] at this; clear * - this hU3_1; omega
            have hdb := d_bound hM y; have huc := used_card hc hA y; have hrs := residual_split hA y; clear * - hp hu5 hdb huc hrs; omega
          have h02 : ∀ y ∈ Y5_0, 2 ≤ ac A y := fun y hy => (hy5p y (mem_filter.mp hy).1).2.2.1
          have s1 := (by rw [← hY5_U_card, mul_comm, ← smul_eq_mul, ← sum_const] : 4 * kE = ∑ _y ∈ Y5_1 ∪ Y5_2 ∪ Y5_3, 4).trans_le (sum_le_sum hU4)
          have s2 := (by rw [mul_comm, ← smul_eq_mul, ← sum_const] : 2 * n0 = ∑ _y ∈ Y5_0, 2).trans_le (sum_le_sum h02)
          clear * - s1 s2; omega
        have hYrem_ac : sumAcRem ≤ ∑ z ∈ Yrem, ac A z := by
          have hdc0 : needN0_act = ∑ z ∈ Z0, (nb (remaining M A) z ∩ Y5_0).card := by
            dsimp only [needN0_act]
            have h1 : ∀ y ∈ Y5_0, (nb (remaining M A) y ∩ Yrem).card = ∑ z ∈ Yrem, if ({y, z} : B) ∈ remaining M A then 1 else 0 := fun y _ => by
              rw [card_eq_sum_ones, ← sum_filter]; congr 1; ext z; simp only [mem_inter, mem_nb, mem_filter]; exact and_comm
            have h2 : ∀ z ∈ Yrem, (nb (remaining M A) z ∩ Y5_0).card = ∑ y ∈ Y5_0, if ({y, z} : B) ∈ remaining M A then 1 else 0 := fun z _ => by
              rw [card_eq_sum_ones, ← sum_filter]; congr 1; ext y; simp only [mem_inter, mem_nb, mem_filter]; rw [Finset.pair_comm]; exact and_comm
            rw [sum_congr rfl h1, sum_comm, ← sum_congr rfl h2]
            symm; apply sum_subset (filter_subset _ _); intro z hzR hnot
            rw [card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro y hy
            exact hnot (mem_filter.mpr ⟨hzR, y, hy⟩)
          have hdc1 : need_act = ∑ z ∈ Zall, (nb (remaining M A) z ∩ Y5).card := by
            dsimp only [need_act]
            have h1 : ∀ y ∈ Y5, (nb (remaining M A) y ∩ Yrem).card = ∑ z ∈ Yrem, if ({y, z} : B) ∈ remaining M A then 1 else 0 := fun y _ => by
              rw [card_eq_sum_ones, ← sum_filter]; congr 1; ext z; simp only [mem_inter, mem_nb, mem_filter]; exact and_comm
            have h2 : ∀ z ∈ Yrem, (nb (remaining M A) z ∩ Y5).card = ∑ y ∈ Y5, if ({y, z} : B) ∈ remaining M A then 1 else 0 := fun z _ => by
              rw [card_eq_sum_ones, ← sum_filter]; congr 1; ext y; simp only [mem_inter, mem_nb, mem_filter]; rw [Finset.pair_comm]; exact and_comm
            rw [sum_congr rfl h1, sum_comm, ← sum_congr rfl h2]
            symm; apply sum_subset (filter_subset _ _); intro z hzR hnot
            rw [card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro y hy
            exact hnot (mem_filter.mpr ⟨hzR, y, hy⟩)
          have ha0 : 4 * Z0.card + needN0_act ≤ ∑ z ∈ Yrem, ac A z := by
            have := sum_le_sum (fun z hz => (hY5E.2.2.2.2.2.2.2.2.1 z hz).2)
            rw [sum_add_distrib, sum_const, smul_eq_mul, ← hdc0] at this
            exact (Nat.add_le_add_right (Nat.mul_comm 4 Z0.card).le needN0_act).trans (this.trans (sum_le_sum_of_subset (filter_subset _ _)))
          have ha1 : 2 * Zall.card + need_act ≤ ∑ z ∈ Yrem, ac A z := by
            have := sum_le_sum (fun z hz => (hY5E.2.2.2.2.2.2.2.2.2.1 z hz).2)
            rw [sum_add_distrib, sum_const, smul_eq_mul, ← hdc1] at this
            exact (Nat.add_le_add_right (Nat.mul_comm 2 Zall.card).le need_act).trans (this.trans (sum_le_sum_of_subset (filter_subset _ _)))
          dsimp only [sumAcRem]; rw [maxN_eq]; exact max_le (by clear * - ha0 hZ0_ge hneedN0_le; omega) (by dsimp only [need, needN0] at ⊢; clear * - ha1 hZall_ge hneed_le; omega)
        rw [maxN_eq]; clear * - hY5_ac1 hY5_ac2 hYrem_ac; omega
      dsimp only [sumAcY]; rw [maxN_eq]; exact max_le hbr1 hbr2
    -- Final conjunction for checkNy5Leaf_sound + checkC3Ex_sound!
    let sp := 15 + pdA + 2 * s0 + (s0 - cheapCap) + 2 * needK + (sumAcY - P)
    let spEv := ((sp + 1) / 2) * 2
    let ruTot := 40 + ruA + 2 * s0 + u3Y + 2 * needK
    let mT := minN 13 (minN ((126 - spEv) / 6) ((127 - ruTot) / 3))
    have hsp_le_tot : sp ≤ ∑ v : V, pd M v := by have h1 := hpd_tot_ge sumAcY hsumAcY_le; dsimp only [sp]; clear * - h1 hneedK_le; omega
    have hspEv_le_tot : spEv ≤ ∑ v : V, pd M v := by dsimp only [spEv]; clear * - hsp_le_tot hsp_even; omega
    have hruTot_le_tot : ruTot ≤ (∑ v : V, rdeg M A v) + ∑ v : V, (used c A v).card := by dsimp only [ruTot]; clear * - hru_tot_ge hu3Y_le_sum hneedK_le; omega
    have hmT_ge : (Triples M).card ≤ mT := by dsimp only [mT]; rw [minN_eq, minN_eq]; clear * - hT13 hpd126 hru127 hspEv_le_tot hruTot_le_tot; omega
    have heAYU3_le : maxN (if csz3 == 1 then (maxN cov2 kE2 - w012U3Cap + 1) / 2 else 0) ((exAcU3 - wAvailU3 + 1) / 2) ≤ eAY_U3_act := by
      rw [maxN_eq]; refine max_le ?_ ?_
      · split_ifs with h1; exact hY_acU3_ex.2.2 (beq_iff_eq.mp h1); exact Nat.zero_le _
      · have h1 := hY_acU3_ex.1; dsimp only [exAcU3, exAc1, exAc0] at ⊢; clear * - h1 hAY_U3_bound; omega
    have hneedN0_ub : needN0 ≤ minN n0 2 * yRem := by
      have h1 := hY5E.2.2.2.2.1; rw [hYrem_c] at h1
      dsimp only [needN0, needN0_act, n0, Y5_0, Yrem, Y5, Y, E] at h1 hneedN0_le ⊢; clear * - h1 hneedN0_le; omega
    have hneed_ub : need ≤ minN nY5 3 * yRem := by
      have h1 := hY5E.2.2.2.2.2.1; rw [hYrem_c] at h1
      dsimp only [need, needN0, need_act, nY5, Yrem, Y5, Y, E] at h1 hneed_le ⊢; clear * - h1 hneed_le; omega
    have hru_le100 : 40 + ruA + 2 * s0 + u3Y + 2 * need ≤ 100 := by
      dsimp only [need, needN0] at ⊢; clear * - hru_tot_ge hru100 hu3Y_le_sum hneed_le; omega
    have hneedK_ub : needK ≤ minN nY5 3 * yRem := by
      have h1 := hY5E.2.2.2.2.2.1; rw [hYrem_c] at h1
      dsimp only [need_act, nY5, Yrem, Y5, Y, E] at h1 hneedK_le ⊢; clear * - h1 hneedK_le; omega
    have hruTot_le100 : ruTot ≤ 100 := by clear * - hruTot_le_tot hru100; omega
    have heAY_top : eAY ≤ minN (c2 nY5 - c2 (t1m - yRem) - c2 (t2m - yRem)) ((24 - P) / 2) := by
      rw [minN_eq]; clear * - heAY_hi hP2e_le24; omega
    have hsp_le72 : sp ≤ 72 := by clear * - hsp_le_tot hpd72; omega
    have h36_le : eRYW_p + s0 + 2 * need + u3Y + t1m + t2m + (kETc - maxTc0 - maxTc1) + (24 - P - 2 * eAY) ≤ 36 := by
      dsimp only [need, needN0] at ⊢; clear * - h36_act hneed_le hu3Y_le_sum; omega
    refine ⟨hs0_le_ry, hneedN0_ub, hneed_ub, hu3Y_ub, hru_le100, hkETc_lo, hkETc_hi,
      hneedK_ub, hruTot_le100, heAY_lo, heAY_top, h432_le, hsp_le72, h36_le, ?_⟩
    -- Apply checkC3Ex_sound with c3Ex := minN c3Ex_act c3ExHi!
    let kE2Tc := kETc - maxTc0 - maxTc1
    let c3ExHi := if csz3 == 1 then 0 else maxN 1 (minN 4 kE2Tc)
    let c3Ex := minN c3Ex_act c3ExHi
    have hc3_lo : (if csz3 == 1 then 0 else 1) ≤ c3Ex := by
      dsimp only [c3Ex, c3ExHi, c3Ex_act]; rw [minN_eq]; split_ifs with h1
      · exact Nat.zero_le _
      · rw [maxN_eq]; refine le_min ?_ (le_max_left _ _)
        have hne1 : csz3 ≠ 1 := by intro heq; simp [heq] at h1
        have hp := hpos (is 3); clear * - hcsz3_def hne1 hp; omega
    have hc3_hi : c3Ex ≤ c3ExHi := by dsimp only [c3Ex]; rw [minN_eq]; exact min_le_right _ _
    have hc3_le_act : c3Ex ≤ c3Ex_act := by dsimp only [c3Ex]; rw [minN_eq]; exact min_le_left _ _
    apply Ny2DecideSound.checkC3Ex_sound hS (c3Ex := c3Ex) hc3_lo hc3_hi
    dsimp only
    let Rmax := minN (mT - 3 - ex0 - ex1 - c3Ex) (minN ((24 - P - 2 * eAY + (sumMt - (s0 - sumMtSlack))) / 3) (4 * (csz3 + 1)))
    have hR0S_le_Rmax : R0S.card ≤ Rmax := by
      have h3R := hF4T.2.2.2.2.2.2.1; rw [← hP_eq] at h3R
      dsimp only [Rmax]; rw [minN_eq, minN_eq]
      refine le_min (by clear * - hTri_ge hmT_ge hc3_le_act; omega) (le_min (by dsimp only [R0S, sumMt, sumMtSlack, s0, eAY, AY_F4, F4, Y, E, P, o0, o1, o2, o3, o4] at h3R hW_mt_le ⊢; clear * - h3R hW_mt_le; omega) hR0S_le_mc)
    have hRmax_le12 : Rmax ≤ 12 := by dsimp only [Rmax, mT]; rw [minN_eq, minN_eq, minN_eq, minN_eq]; clear * - ; omega
    have hy5Cap_res := hF4T.2.2.2.2.2.2.2.2 (4 * nY5 - maxN (2 * eAY) (4 * kETc + 3 * kEPc + 2 * n0)) Rmax hR0S_Y5_le hR0S_le_Rmax
    rw [← hP_eq] at hy5Cap_res
    let y5TriCap := 4 * nY5 - maxN (2 * eAY) (4 * kETc + 3 * kEPc + 2 * n0)
    let y5Cap := if eAY == c2 nY5 then minN Rmax y5TriCap else y5TriCap
    have hyRem_11 : (yRem + needK) + (4 * yRem + (u3Y - kE)) + (24 - P - 2 * eAY - y5Cap) + ((t1m - kE0) + (t2m - kE1)) ≤ 11 * yRem := by
      have h11 : ∑ z ∈ Yrem, (rdeg M A z + (used c A z).card + td M z) ≤ 11 * yRem := by
        have h1 : ∀ z ∈ Yrem, rdeg M A z + (used c A z).card + td M z ≤ 11 := fun z _ => by
          have hdb := d_bound hM z; have huc := used_card hc hA z; have hrs := residual_split hA z; clear * - hdb huc hrs; omega
        exact (sum_le_sum h1).trans (by rw [sum_const, smul_eq_mul, hYrem_c, mul_comm])
      rw [sum_add_distrib, sum_add_distrib] at h11
      have hrem_rdeg : yRem + need_act ≤ ∑ z ∈ Yrem, rdeg M A z := by
        have h1 : ∀ z ∈ Yrem, 1 + (nb (remaining M A) z ∩ Y5).card ≤ rdeg M A z := fun z hz => by
          have hzY : z ∈ nb (remaining M A) x := (mem_sdiff.mp hz).1
          have hxz : x ∈ nb (remaining M A) z := mem_nb.mpr (by rw [Finset.pair_comm]; exact mem_nb.mp hzY)
          have hxn : x ∉ nb (remaining M A) z ∩ Y5 := fun h => hxY (hY5_sub (mem_inter.mp h).2)
          have hcard := card_le_card (insert_subset hxz (inter_subset_left (s₁ := nb (remaining M A) z) (s₂ := Y5)))
          have hnb_z : (nb (remaining M A) z).card = rdeg M A z := by unfold rdeg; exact nb_card (fun e he => pair2 (mem_sdiff.mp he).1) z
          rw [card_insert_of_notMem hxn, hnb_z] at hcard; exact (Nat.add_comm 1 _).le.trans hcard
        have hsum := sum_le_sum h1
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, hYrem_c] at hsum
        have hdc : need_act = ∑ z ∈ Yrem, (nb (remaining M A) z ∩ Y5).card := by
          dsimp only [need_act]
          have ha : ∀ y ∈ Y5, (nb (remaining M A) y ∩ Yrem).card = ∑ z ∈ Yrem, if ({y, z} : B) ∈ remaining M A then 1 else 0 := fun y _ => by
            rw [card_eq_sum_ones, ← sum_filter]; congr 1; ext z; simp only [mem_inter, mem_nb, mem_filter]; exact and_comm
          have hb : ∀ z ∈ Yrem, (nb (remaining M A) z ∩ Y5).card = ∑ y ∈ Y5, if ({y, z} : B) ∈ remaining M A then 1 else 0 := fun z _ => by
            rw [card_eq_sum_ones, ← sum_filter]; congr 1; ext y; simp only [mem_inter, mem_nb, mem_filter]; rw [Finset.pair_comm]; exact and_comm
          rw [sum_congr rfl ha, sum_comm, ← sum_congr rfl hb]
        clear * - hsum hdc; omega
      have hrem_used : 4 * yRem + (u3Y - kE) ≤ ∑ z ∈ Yrem, (used c A z).card := by
        have h1 : ∀ z ∈ Yrem, (used c A z).card = 4 + (used c A z ∩ U3).card := fun z hz => by
          have hF4z := hF4_Y z (mem_sdiff.mp hz).1
          have hun : F4 ∪ (used c A z ∩ U3) = used c A z := by
            ext col; simp only [mem_union, mem_inter]; constructor
            · rintro (h | ⟨h, _⟩); exact hF4z h; exact h
            · intro h; rcases mem_union.mp (hFU_univ ▸ mem_univ col) with hF | hU; exact Or.inl hF; exact Or.inr ⟨h, hU⟩
          (conv_lhs => rw [← hun]); rw [card_union_of_disjoint (Disjoint.mono_right inter_subset_right hdisj_FU), hF4_c]
        rw [sum_congr rfl h1, sum_add_distrib, sum_const, smul_eq_mul, hYrem_c]
        have hsd : Y = Y5 ∪ Yrem := (union_sdiff_of_subset hY5_sub).symm
        have hsp : ∑ y ∈ Y, (used c A y ∩ U3).card = kE + ∑ z ∈ Yrem, (used c A z ∩ U3).card := by
          have hd_yr : Disjoint Y5 Yrem := disjoint_sdiff_self_right
          rw [hsd, sum_union hd_yr, hY5_u3_eq]
        clear * - hu3Y_le_sum hsp; omega
      have hrem_td : (24 - P - 2 * eAY - y5Cap) + ((t1m - kE0) + (t2m - kE1)) ≤ ∑ z ∈ Yrem, td M z := by
        have hsplit : ∀ z ∈ Yrem, (R0S.filter fun T => z ∈ T.1).card + (if z ∈ B1.1 then 1 else 0) + (if z ∈ B2.1 then 1 else 0) ≤ td M z := fun z _ => by
          rw [← ti_card]
          let T_F4 := R0S.filter fun T => z ∈ T.1
          let T_U3 := (ti (M := M) z).filter fun T => c T ∈ U3
          have hd : Disjoint T_F4 T_U3 := disjoint_left.mpr fun T h1 h2 =>
            disjoint_left.mp hdisj_FU (mem_filter.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).2
          have hsub : T_F4 ∪ T_U3 ⊆ ti (M := M) z := union_subset (fun T hT => mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hT).2⟩) (filter_subset _ _)
          have hTU3 : (if z ∈ B1.1 then 1 else 0) + (if z ∈ B2.1 then 1 else 0) ≤ T_U3.card := by
            let C2 := (if z ∈ B1.1 then ({is 1} : Finset I) else ∅) ∪ (if z ∈ B2.1 then {is 2} else ∅)
            have hCs : C2 ⊆ T_U3.image c := fun col hcol => by
              rcases mem_union.mp hcol with h1 | h2
              · split_ifs at h1 with hb1; rw [mem_singleton.mp h1]; exact mem_image.mpr ⟨B1, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_attach _ _, hb1⟩, by dsimp only [U3]; rw [hB1c]; exact mem_insert_self _ _⟩, hB1c⟩; exact absurd h1 (notMem_empty _)
              · split_ifs at h2 with hb2; rw [mem_singleton.mp h2]; exact mem_image.mpr ⟨B2, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_attach _ _, hb2⟩, by dsimp only [U3]; rw [hB2c]; exact mem_insert_of_mem (mem_insert_self _ _)⟩, hB2c⟩; exact absurd h2 (notMem_empty _)
            have hCc : C2.card = (if z ∈ B1.1 then 1 else 0) + (if z ∈ B2.1 then 1 else 0) := by
              dsimp only [C2]; have hne12 := his_inj.ne (by decide : (1 : Fin 4) ≠ 2); split_ifs <;> simp [hne12]
            exact hCc ▸ (card_le_card hCs).trans card_image_le
          have hc := card_le_card hsub; rw [card_union_of_disjoint hd] at hc; change T_F4.card + _ + _ ≤ _; rw [Nat.add_assoc]; exact (Nat.add_le_add_left hTU3 _).trans hc
        have hsum := sum_le_sum hsplit
        rw [sum_add_distrib, sum_add_distrib] at hsum
        have hF4_dc : ∑ z ∈ Yrem, (R0S.filter fun T => z ∈ T.1).card = ∑ T ∈ R0S, (T.1 ∩ Yrem).card := by
          have ha : ∀ z ∈ Yrem, (R0S.filter fun T => z ∈ T.1).card = ∑ T ∈ R0S, if z ∈ T.1 then 1 else 0 := fun z _ => by
            rw [card_eq_sum_ones, ← sum_filter]
          have hb : ∀ T ∈ R0S, (T.1 ∩ Yrem).card = ∑ z ∈ Yrem, if z ∈ T.1 then 1 else 0 := fun T _ => by
            rw [card_eq_sum_ones, ← sum_filter]; congr 1; ext z; simp [mem_inter, and_comm]
          rw [sum_congr rfl ha, sum_comm, ← sum_congr rfl hb]
        have hB1_rem : t1m - kE0 ≤ ∑ z ∈ Yrem, if z ∈ B1.1 then 1 else 0 := by
          rw [← sum_filter, ← card_eq_sum_ones]
          have hsub : B1.1 ∩ Y ⊆ Yrem.filter (fun z => z ∈ B1.1) ∪ Y5_1 := fun y hy => by
            by_cases h5 : y ∈ Y5
            · exact mem_union_right _ (mem_filter.mpr ⟨h5, mem_union_left _ (mem_tc.mpr ⟨B1, (mem_inter.mp hy).1, hB1c⟩)⟩)
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hy).2, h5⟩, (mem_inter.mp hy).1⟩)
          have h1 := (card_le_card hsub).trans (card_union_le _ _); have h2 := hB1Y_c.1; dsimp only [kE0]; clear * - h1 h2; omega
        have hB2_rem : t2m - kE1 ≤ ∑ z ∈ Yrem, if z ∈ B2.1 then 1 else 0 := by
          rw [← sum_filter, ← card_eq_sum_ones]
          have hsub : B2.1 ∩ Y ⊆ Yrem.filter (fun z => z ∈ B2.1) ∪ Y5_2 := fun y hy => by
            by_cases h5 : y ∈ Y5
            · exact mem_union_right _ (mem_filter.mpr ⟨h5, mem_union_left _ (mem_tc.mpr ⟨B2, (mem_inter.mp hy).1, hB2c⟩)⟩)
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hy).2, h5⟩, (mem_inter.mp hy).1⟩)
          have h1 := (card_le_card hsub).trans (card_union_le _ _); have h2 := hB2Y_c.1; dsimp only [kE1]; clear * - h1 h2; omega
        have hy5c := hy5Cap_res.1
        rw [hF4_dc] at hsum; dsimp only [y5Cap, y5TriCap, R0S, F4, Yrem, Y5, Y, E, AY_F4, eAY, nY5, P, o0, o1, o2, o3, o4] at hsum hB1_rem hB2_rem hy5c ⊢; clear * - hsum hB1_rem hB2_rem hy5c; omega
      clear * - h11 hrem_rdeg hrem_used hrem_td hneedK_le; omega
    have hc2I3_le : (if Nat.blt 0 c3Ex && Nat.blt 0 kE2Tc then minC2Bal c3Ex kE2Tc else 0) ≤
        (if Nat.blt 0 c3Ex_act && Nat.blt 0 kE2Tc then minC2Bal c3Ex_act kE2Tc else 0) := by
      by_cases heq : c3Ex = c3Ex_act
      · rw [heq]
      · have hlt : c3Ex < c3Ex_act := by clear * - hc3_le_act heq; omega
        have hc3_eq_hi : c3Ex = c3ExHi := by dsimp only [c3Ex] at hlt ⊢; rw [minN_eq] at hlt ⊢; clear * - hlt; omega
        have hk_le : kE2Tc ≤ c3Ex := by
          rw [hc3_eq_hi]; dsimp only [c3ExHi]; split_ifs with h1
          · have : csz c (is 3) = 1 := by
              have hcs1 : min 2 (csz c (is 3)) = 1 := hcsz3_def.symm.trans (beq_iff_eq.mp h1)
              have hp := hpos (is 3)
              clear * - hcs1 hp; omega
            dsimp only [c3Ex_act] at hlt; clear * - this hlt; omega
          · have hle4 := ny2_csz_le4 hc (is 3)
            have hhi_lt : maxN 1 (minN 4 kE2Tc) < c3Ex_act := by dsimp only [c3ExHi] at hc3_eq_hi; rw [if_neg h1] at hc3_eq_hi; rw [← hc3_eq_hi]; exact hlt
            rw [maxN_eq, minN_eq] at hhi_lt ⊢; dsimp only [c3Ex_act] at hhi_lt; clear * - hhi_lt hle4; omega
        have hzero : minC2Bal c3Ex kE2Tc = 0 := by
          unfold minC2Bal; rw [if_pos (by simp [Nat.ble_eq, hk_le])]
        split_ifs <;> simp [hzero]
    have h15_act := hpack15 Rmax hR0S_le_Rmax hRmax_le12
    have hRmax_ge4 : 4 ≤ Rmax := by clear * - hR0S_ge4 hR0S_le_Rmax; omega
    have h15_fin : c2B + tblF4 (6 - kETc) csz3 (24 - P - 2 * eAY) Rmax + eAY +
        maxN (if csz3 == 1 then (maxN cov2 kE2 - w012U3Cap + 1) / 2 else 0) ((exAcU3 - wAvailU3 + 1) / 2) +
        (if Nat.blt 0 c3Ex && Nat.blt 0 kE2Tc then minC2Bal c3Ex kE2Tc else 0) + needK ≤ 15 := by
      dsimp only [kE2Tc] at hc2I3_le ⊢; clear * - h15_act heAYU3_le hc2I3_le hneedK_le; omega
    exact ⟨hRmax_ge4, hy5Cap_res.2, hyRem_11, h15_fin⟩
  rw [hew_false] at hcheck_ew_true; exact Bool.false_ne_true hcheck_ew_true

end E19H4Absorb7Pd9H3_H2_H2

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro hS hDp L M hL hM hno6 c hc hbal hpos hr6 A hA hmin x hrx hacx htdx p0 hp0A hxp0 hrec0 hnonrec hY5_ge2 ⟨hG1, hG2, hG3, hG4⟩
  exact E19H4Absorb7Pd9H3_H2_H2.suba0_ny2_core hS hDp hG1 hG2 hG3 hG4 hL hM hno6 hc hbal hpos hr6 hA hmin hrx hacx htdx hp0A hxp0 hrec0 hnonrec hY5_ge2
