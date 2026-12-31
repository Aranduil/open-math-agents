import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1

/-! Proof of H3.R1.H1 (A1 Subcase A1): rdeg(x) = 6, ac(x) = 3, td(x) = 1, and at least 2 recolorable A-edges at x. -/

open private Point Block Space large pairDegree largeDegree quadDegree
  QuadFrame QuadCore QuadCore.subset QuadCore.vertexBudget QuadCore.upper QuadCore.noAbsorption CanAbsorb
  QuadFrame.budget QuadFrame.hasQuad QuadFrame.linear
  QuadFrame.maxSize QuadFrame.fullSupport QuadFrame.vertexBudget
  QuadFrame.cover QuadFrame.minSize QuadFrame.enoughLarge
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

open private V B S I Entry Assign Pairs Triples PairDegree Paint Proper Linear pd td
  Valid ti ai ac tc pc used remaining rdeg phi phi2 cblk csz balScore nb cover
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1

open private g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 c2 b2n bit pop2 pop5 minC2Col colCost allUpDP stepCheck pminCheck antiCheck dp0 dp_2_1_1 dp_2_1_2 dp_2_1_3 dp_2_1_4 dp_2_1_5 tbl5_2_1 Tbl_2_1 dp_2_2_1 dp_2_2_2 dp_2_2_3 dp_2_2_4 dp_2_2_5 tbl5_2_2 Tbl_2_2 dp_2_3_1 dp_2_3_2 dp_2_3_3 dp_2_3_4 dp_2_3_5 tbl5_2_3 Tbl_2_3 dp_2_4_1 dp_2_4_2 dp_2_4_3 dp_2_4_4 dp_2_4_5 tbl5_2_4 Tbl_2_4 dp_3_1_1 dp_3_1_2 dp_3_1_3 dp_3_1_4 dp_3_1_5 tbl5_3_1 Tbl_3_1 dp_3_2_1 dp_3_2_2 dp_3_2_3 dp_3_2_4 dp_3_2_5 tbl5_3_2 Tbl_3_2 dp_3_3_1 dp_3_3_2 dp_3_3_3 dp_3_3_4 dp_3_3_5 tbl5_3_3 Tbl_3_3 dp_3_4_1 dp_3_4_2 dp_3_4_3 dp_3_4_4 dp_3_4_5 tbl5_3_4 Tbl_3_4 tbl5 Tbl5_2 Tbl5_3 eA eB maskForb degW disj10 anyUp anyRange sub2 or2 diff2 nyEayList reqW checkUm checkLeaf validW uHiW pdTotW ruTotW checkEw minN maxN anyRangeF anyF allUp g13 tblC g5vs rnaW vLen vP vR vPd vRu vUh vRna vsA vsB vsG vsM vsQ vsT vsU vsV1 vsV2 vsV3 vsV4 vsV5 checkLeafOne checkEwO1 checkM2NyO1F4 checkM2NyO1 checkM2FastO1 G1 G2 G3 G4 checkTblC kTd kBu kBa kUC kPL kMf checkVTable checkVsTable Tbl2 Tbl3
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1

namespace SubA1Decide

private lemma foldl_min_le_init {α : Type*} (f : Nat → α → Nat) (hf : ∀ b x, f b x ≤ b)
    (xs : List α) (init : Nat) : xs.foldl f init ≤ init := by
  induction xs generalizing init with
  | nil => exact le_refl _
  | cons x xs ih => exact (ih (f init x)).trans (hf init x)

private lemma foldl_min_le_of_mem {α : Type*} (f : Nat → α → Nat) (hf : ∀ b x, f b x ≤ b)
    (xs : List α) {init v : Nat} {a : α} (ha : a ∈ xs) (hv : ∀ b, f b a ≤ v) :
    xs.foldl f init ≤ v := by
  induction xs generalizing init with
  | nil => cases ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact (foldl_min_le_init f hf xs _).trans (hv init)
    · exact ih hmem

private lemma minC2Col_le_1 {s1 w : Nat} (h1 : s1 ≤ 4) (hw : 3 - s1 ≤ w) (_hw5 : w ≤ 5) :
    minC2Col s1 1 w ≤ c2 s1 := by
  unfold minC2Col
  rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h1, hw⟩)]
  exact min_le_right _ _

private lemma minC2Col_le_2 {s1 s2 w : Nat} (h1 : s1 ≤ 4) (h2 : s2 ≤ 4)
    (hs : s1 + s2 ≤ 6) (hw : (3 - s1) + (3 - s2) ≤ w) (_hw5 : w ≤ 5) :
    minC2Col (s1 + s2) 2 w ≤ c2 s1 + c2 s2 := by
  unfold minC2Col
  refine foldl_min_le_of_mem _ (fun b x => by split_ifs; exact min_le_left _ _; exact le_refl _) (List.range 5) (a := s1) (List.mem_range.mpr (by omega)) fun b => ?_
  rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨by omega, by omega⟩, by omega⟩)]
  have hsub : s1 + s2 - s1 = s2 := by omega
  rw [hsub]; exact (Nat.min_le_right _ _).trans (Nat.min_le_right _ _)

private lemma minC2Col_le_3 {s1 s2 s3 w : Nat} (h1 : s1 ≤ 4) (h2 : s2 ≤ 4) (h3 : s3 ≤ 4)
    (hs : s1 + s2 + s3 ≤ 6) (hw : (3 - s1) + (3 - s2) + (3 - s3) ≤ w) (_hw5 : w ≤ 5) :
    minC2Col (s1 + s2 + s3) 3 w ≤ c2 s1 + c2 s2 + c2 s3 := by
  unfold minC2Col
  refine foldl_min_le_of_mem _ (fun b x => foldl_min_le_init _ (fun b2 y => by split_ifs; exact min_le_left _ _; exact le_refl _) _ b) (List.range 5) (a := s1) (List.mem_range.mpr (by omega)) fun b => ?_
  refine foldl_min_le_of_mem _ (fun b2 y => by split_ifs; exact min_le_left _ _; exact le_refl _) (List.range 5) (a := s2) (List.mem_range.mpr (by omega)) fun b2 => ?_
  rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨by omega, by omega⟩, by omega⟩)]
  have hsub : s1 + s2 + s3 - s1 - s2 = s3 := by omega
  rw [hsub]; exact (Nat.min_le_right _ _).trans (Nat.min_le_right _ _)

private lemma allUpDP_elim {n : Nat} {f : Nat → Bool} (h : allUpDP n f = true) (k : Nat) (hk : k < n) :
    f k = true := by
  induction n with
  | zero => omega
  | succ m ih =>
    unfold allUpDP at h
    split at h
    · rename_i hfm
      by_cases hkm : k = m
      · subst hkm; exact hfm
      · exact ih h (by omega)
    · cases h

private lemma antiCheck_elim {Pmax : Nat} {g : Nat → Nat → Nat → Nat}
    (h : antiCheck Pmax g = true) {P e R1 R2 : Nat}
    (hP : P ≤ Pmax) (he : e ≤ 12) (h12 : R1 ≤ R2) (hR2 : R2 ≤ 11) :
    g P e R2 ≤ g P e R1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
  induction d with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have hstep : g P e (R1 + k + 1) ≤ g P e (R1 + k) :=
      Nat.ble_eq.mp (allUpDP_elim (allUpDP_elim (allUpDP_elim h P (by omega)) e (by omega)) (R1 + k) (by omega))
    exact Nat.le_trans hstep (ih (by omega) (by omega))

private lemma pminCheck_elim {Pmax : Nat} {f g : Nat → Nat → Nat → Nat}
    (hp : pminCheck Pmax f g = true) (ha : antiCheck Pmax g = true) {P e R r : Nat}
    (hP : P ≤ Pmax) (he : e ≤ 12) (hR : R ≤ 11) (hr : r ≤ R) :
    g P e R ≤ f P e r := by
  have h1 : g P e R ≤ g P e r := antiCheck_elim ha hP he hr hR
  have h2 : g P e r ≤ f P e r :=
    Nat.ble_eq.mp (allUpDP_elim (allUpDP_elim (allUpDP_elim hp P (by omega)) e (by omega)) r (by omega))
  exact Nat.le_trans h1 h2

private lemma stepCheck_elim {mc mp Pmax : Nat} {f g : Nat → Nat → Nat → Nat}
    (h : stepCheck mc mp Pmax f g = true) {P e R p q k : Nat}
    (hP : P ≤ Pmax) (he : e ≤ 12) (hR : R ≤ 11)
    (hp : p ≤ min mp 4) (hq : q ≤ 3) (hk : k ≤ mc)
    (hPp : P + p ≤ Pmax) (heq : e + q ≤ 12) (hRk : R + k ≤ 11)
    (hf : f P e R < 16) (hc : colCost mc mp p q k < 16) :
    g (P + p) (e + q) (R + k) ≤ f P e R + colCost mc mp p q k := by
  unfold stepCheck at h
  have h1 := allUpDP_elim (allUpDP_elim (allUpDP_elim h P (by omega)) e (by omega)) R (by omega)
  dsimp only at h1
  rw [Nat.blt_eq.mpr hf] at h1
  simp only [↓reduceIte, List.all_eq_true] at h1
  have hmp : p < (if Nat.blt mp 4 then mp + 1 else 5) := by
    by_cases hlt : mp < 4
    · rw [Nat.blt_eq.mpr hlt]; simp only [↓reduceIte]; omega
    · have hf2 : Nat.blt mp 4 = false := by
        cases hb : Nat.blt mp 4
        · rfl
        · exact absurd (Nat.blt_eq.mp hb) hlt
      rw [hf2]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  have hmem : (p, q, k, colCost mc mp p q k) ∈
      ((List.range (if Nat.blt mp 4 then mp + 1 else 5)).flatMap fun p =>
        (List.range 4).flatMap fun q =>
          (List.range (mc + 1)).filterMap fun k =>
            let c := colCost mc mp p q k
            if Nat.blt c 16 then some (p, q, k, c) else none) := by
    simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap]
    refine ⟨p, hmp, q, by omega, k, by omega, ?_⟩
    simp [Nat.blt_eq.mpr hc]
  have h2 := h1 _ hmem
  simp only [Nat.ble_eq.mpr hPp, Nat.ble_eq.mpr heq, Nat.ble_eq.mpr hRk, Bool.and_self, ↓reduceIte] at h2
  have hle := Nat.ble_eq.mp h2
  split at hle
  · exact hle
  · rename_i hge
    have h16 : ¬ (f P e R + colCost mc mp p q k < 16) := by
      intro hlt; exact hge (Nat.blt_eq.mpr hlt)
    omega

private lemma tbl5_anti (hT2 : Tbl5_2) (hT3 : Tbl5_3)
    {mc mp P e R1 R2 : Nat} (hP : P ≤ 17) (he : e ≤ 12) (h12 : R1 ≤ R2) (hR2 : R2 ≤ 11)
    (hPmp : mp = 1 → P ≤ 5) (hPmp2 : mp = 2 → P ≤ 10) (hPmp3 : mp = 3 → P ≤ 15) :
    tbl5 mc mp P e R2 ≤ tbl5 mc mp P e R1 := by
  unfold tbl5
  split_ifs
  · match mp with
    | 1 => exact antiCheck_elim hT2.1.2.2.2.2.2.2 (hPmp rfl) he h12 hR2
    | 2 => exact antiCheck_elim hT2.2.1.2.2.2.2.2.2 (hPmp2 rfl) he h12 hR2
    | 3 => exact antiCheck_elim hT2.2.2.1.2.2.2.2.2.2 (hPmp3 rfl) he h12 hR2
    | 0 | _ + 4 => exact antiCheck_elim hT2.2.2.2.2.2.2.2.2.2 hP he h12 hR2
  · match mp with
    | 1 => exact antiCheck_elim hT3.1.2.2.2.2.2.2 (hPmp rfl) he h12 hR2
    | 2 => exact antiCheck_elim hT3.2.1.2.2.2.2.2.2 (hPmp2 rfl) he h12 hR2
    | 3 => exact antiCheck_elim hT3.2.2.1.2.2.2.2.2.2 (hPmp3 rfl) he h12 hR2
    | 0 | _ + 4 => exact antiCheck_elim hT3.2.2.2.2.2.2.2.2.2 hP he h12 hR2

private lemma tbl5_step5 {mc mp Pmax : Nat}
    {d1 d2 d3 d4 d5 tbl : Nat → Nat → Nat → Nat}
    (hs1 : stepCheck mc mp Pmax dp0 d1 = true)
    (hs2 : stepCheck mc mp Pmax d1 d2 = true)
    (hs3 : stepCheck mc mp Pmax d2 d3 = true)
    (hs4 : stepCheck mc mp Pmax d3 d4 = true)
    (hs5 : stepCheck mc mp Pmax d4 d5 = true)
    (hpm : pminCheck Pmax d5 tbl = true)
    (ha : antiCheck Pmax tbl = true)
    {p1 p2 p3 p4 p5 q1 q2 q3 q4 q5 k1 k2 k3 k4 k5 Rmax : Nat}
    (hp1 : p1 ≤ min mp 4) (hp2 : p2 ≤ min mp 4) (hp3 : p3 ≤ min mp 4) (hp4 : p4 ≤ min mp 4) (hp5 : p5 ≤ min mp 4)
    (hq1 : q1 ≤ 3) (hq2 : q2 ≤ 3) (hq3 : q3 ≤ 3) (hq4 : q4 ≤ 3) (hq5 : q5 ≤ 3)
    (hk1 : k1 ≤ mc) (hk2 : k2 ≤ mc) (hk3 : k3 ≤ mc) (hk4 : k4 ≤ mc) (hk5 : k5 ≤ mc)
    (hP : p1 + p2 + p3 + p4 + p5 ≤ Pmax) (he : q1 + q2 + q3 + q4 + q5 ≤ 12)
    (hR : k1 + k2 + k3 + k4 + k5 ≤ Rmax) (hRmax : Rmax ≤ 11)
    (hsum : colCost mc mp p1 q1 k1 + colCost mc mp p2 q2 k2 + colCost mc mp p3 q3 k3 +
            colCost mc mp p4 q4 k4 + colCost mc mp p5 q5 k5 ≤ 15) :
    tbl (p1 + p2 + p3 + p4 + p5) (q1 + q2 + q3 + q4 + q5) Rmax ≤
      colCost mc mp p1 q1 k1 + colCost mc mp p2 q2 k2 + colCost mc mp p3 q3 k3 +
      colCost mc mp p4 q4 k4 + colCost mc mp p5 q5 k5 := by
  have h0 : dp0 0 0 0 = 0 := rfl
  have h1 := stepCheck_elim hs1 (P := 0) (e := 0) (R := 0) (by omega) (by omega) (by omega)
    hp1 hq1 hk1 (by omega) (by omega) (by omega) (by rw [h0]; omega) (by omega)
  simp only [Nat.zero_add, h0] at h1
  have h2 := stepCheck_elim hs2 (P := p1) (e := q1) (R := k1) (by omega) (by omega) (by omega) hp2 hq2 hk2 (by omega) (by omega) (by omega) (by omega) (by omega)
  have h3 := stepCheck_elim hs3 (P := p1 + p2) (e := q1 + q2) (R := k1 + k2) (by omega) (by omega) (by omega) hp3 hq3 hk3 (by omega) (by omega) (by omega) (by omega) (by omega)
  have h4 := stepCheck_elim hs4 (P := p1 + p2 + p3) (e := q1 + q2 + q3) (R := k1 + k2 + k3) (by omega) (by omega) (by omega) hp4 hq4 hk4 (by omega) (by omega) (by omega) (by omega) (by omega)
  have h5 := stepCheck_elim hs5 (P := p1 + p2 + p3 + p4) (e := q1 + q2 + q3 + q4) (R := k1 + k2 + k3 + k4) (by omega) (by omega) (by omega) hp5 hq5 hk5 (by omega) (by omega) (by omega) (by omega) (by omega)
  have h6 := pminCheck_elim hpm ha hP he hRmax hR
  omega

private lemma tbl5_le_sum5 (hT2 : Tbl5_2) (hT3 : Tbl5_3) {mc mp p1 p2 p3 p4 p5 q1 q2 q3 q4 q5 k1 k2 k3 k4 k5 Rmax : Nat}
    (hmc : mc = 2 ∨ mc = 3)
    (hp1 : p1 ≤ mp) (hp2 : p2 ≤ mp) (hp3 : p3 ≤ mp) (hp4 : p4 ≤ mp) (hp5 : p5 ≤ mp)
    (hp1' : p1 ≤ 4) (hp2' : p2 ≤ 4) (hp3' : p3 ≤ 4) (hp4' : p4 ≤ 4) (hp5' : p5 ≤ 4)
    (hq1 : q1 ≤ 3) (hq2 : q2 ≤ 3) (hq3 : q3 ≤ 3) (hq4 : q4 ≤ 3) (hq5 : q5 ≤ 3)
    (hk1 : k1 ≤ mc) (hk2 : k2 ≤ mc) (hk3 : k3 ≤ mc) (hk4 : k4 ≤ mc) (hk5 : k5 ≤ mc)
    (hP : p1 + p2 + p3 + p4 + p5 ≤ 17) (he : q1 + q2 + q3 + q4 + q5 ≤ 12)
    (hR : k1 + k2 + k3 + k4 + k5 ≤ Rmax) (hRmax : Rmax ≤ 11)
    (hsum : colCost mc 4 p1 q1 k1 + colCost mc 4 p2 q2 k2 + colCost mc 4 p3 q3 k3 +
            colCost mc 4 p4 q4 k4 + colCost mc 4 p5 q5 k5 ≤ 15) :
    tbl5 mc mp (p1 + p2 + p3 + p4 + p5) (q1 + q2 + q3 + q4 + q5) Rmax ≤
      colCost mc 4 p1 q1 k1 + colCost mc 4 p2 q2 k2 + colCost mc 4 p3 q3 k3 +
      colCost mc 4 p4 q4 k4 + colCost mc 4 p5 q5 k5 := by
  have hcc_eq : ∀ mp' p q k, p ≤ mp' → p ≤ 4 → colCost mc mp' p q k = colCost mc 4 p q k := by
    intro mp' p q k h1 h2; unfold colCost; simp only [decide_eq_false (by omega : ¬ mp' < p), decide_eq_false (by omega : ¬ 4 < p)]
  rcases hmc with rfl | rfl
  · unfold tbl5; simp only [beq_self_eq_true, ↓reduceIte]
    match mp with
    | 1 =>
      rw [← hcc_eq 1 p1 q1 k1 hp1 hp1', ← hcc_eq 1 p2 q2 k2 hp2 hp2', ← hcc_eq 1 p3 q3 k3 hp3 hp3',
          ← hcc_eq 1 p4 q4 k4 hp4 hp4', ← hcc_eq 1 p5 q5 k5 hp5 hp5'] at hsum ⊢
      exact tbl5_step5 hT2.1.1 hT2.1.2.1 hT2.1.2.2.1 hT2.1.2.2.2.1 hT2.1.2.2.2.2.1 hT2.1.2.2.2.2.2.1 hT2.1.2.2.2.2.2.2
        (by omega) (by omega) (by omega) (by omega) (by omega) hq1 hq2 hq3 hq4 hq5 hk1 hk2 hk3 hk4 hk5
        (by omega) he hR hRmax hsum
    | 2 =>
      rw [← hcc_eq 2 p1 q1 k1 hp1 hp1', ← hcc_eq 2 p2 q2 k2 hp2 hp2', ← hcc_eq 2 p3 q3 k3 hp3 hp3',
          ← hcc_eq 2 p4 q4 k4 hp4 hp4', ← hcc_eq 2 p5 q5 k5 hp5 hp5'] at hsum ⊢
      exact tbl5_step5 hT2.2.1.1 hT2.2.1.2.1 hT2.2.1.2.2.1 hT2.2.1.2.2.2.1 hT2.2.1.2.2.2.2.1 hT2.2.1.2.2.2.2.2.1 hT2.2.1.2.2.2.2.2.2
        (by omega) (by omega) (by omega) (by omega) (by omega) hq1 hq2 hq3 hq4 hq5 hk1 hk2 hk3 hk4 hk5
        (by omega) he hR hRmax hsum
    | 3 =>
      rw [← hcc_eq 3 p1 q1 k1 hp1 hp1', ← hcc_eq 3 p2 q2 k2 hp2 hp2', ← hcc_eq 3 p3 q3 k3 hp3 hp3',
          ← hcc_eq 3 p4 q4 k4 hp4 hp4', ← hcc_eq 3 p5 q5 k5 hp5 hp5'] at hsum ⊢
      exact tbl5_step5 hT2.2.2.1.1 hT2.2.2.1.2.1 hT2.2.2.1.2.2.1 hT2.2.2.1.2.2.2.1 hT2.2.2.1.2.2.2.2.1 hT2.2.2.1.2.2.2.2.2.1 hT2.2.2.1.2.2.2.2.2.2
        (by omega) (by omega) (by omega) (by omega) (by omega) hq1 hq2 hq3 hq4 hq5 hk1 hk2 hk3 hk4 hk5
        (by omega) he hR hRmax hsum
    | 0 | _ + 4 =>
      exact tbl5_step5 hT2.2.2.2.1 hT2.2.2.2.2.1 hT2.2.2.2.2.2.1 hT2.2.2.2.2.2.2.1 hT2.2.2.2.2.2.2.2.1 hT2.2.2.2.2.2.2.2.2.1 hT2.2.2.2.2.2.2.2.2.2
        (by omega) (by omega) (by omega) (by omega) (by omega) hq1 hq2 hq3 hq4 hq5 hk1 hk2 hk3 hk4 hk5
        (by omega) he hR hRmax hsum
  · unfold tbl5; simp only [show (3 == 2) = false by decide, Bool.false_eq_true, ↓reduceIte]
    match mp with
    | 1 =>
      rw [← hcc_eq 1 p1 q1 k1 hp1 hp1', ← hcc_eq 1 p2 q2 k2 hp2 hp2', ← hcc_eq 1 p3 q3 k3 hp3 hp3',
          ← hcc_eq 1 p4 q4 k4 hp4 hp4', ← hcc_eq 1 p5 q5 k5 hp5 hp5'] at hsum ⊢
      exact tbl5_step5 hT3.1.1 hT3.1.2.1 hT3.1.2.2.1 hT3.1.2.2.2.1 hT3.1.2.2.2.2.1 hT3.1.2.2.2.2.2.1 hT3.1.2.2.2.2.2.2
        (by omega) (by omega) (by omega) (by omega) (by omega) hq1 hq2 hq3 hq4 hq5 hk1 hk2 hk3 hk4 hk5
        (by omega) he hR hRmax hsum
    | 2 =>
      rw [← hcc_eq 2 p1 q1 k1 hp1 hp1', ← hcc_eq 2 p2 q2 k2 hp2 hp2', ← hcc_eq 2 p3 q3 k3 hp3 hp3',
          ← hcc_eq 2 p4 q4 k4 hp4 hp4', ← hcc_eq 2 p5 q5 k5 hp5 hp5'] at hsum ⊢
      exact tbl5_step5 hT3.2.1.1 hT3.2.1.2.1 hT3.2.1.2.2.1 hT3.2.1.2.2.2.1 hT3.2.1.2.2.2.2.1 hT3.2.1.2.2.2.2.2.1 hT3.2.1.2.2.2.2.2.2
        (by omega) (by omega) (by omega) (by omega) (by omega) hq1 hq2 hq3 hq4 hq5 hk1 hk2 hk3 hk4 hk5
        (by omega) he hR hRmax hsum
    | 3 =>
      rw [← hcc_eq 3 p1 q1 k1 hp1 hp1', ← hcc_eq 3 p2 q2 k2 hp2 hp2', ← hcc_eq 3 p3 q3 k3 hp3 hp3',
          ← hcc_eq 3 p4 q4 k4 hp4 hp4', ← hcc_eq 3 p5 q5 k5 hp5 hp5'] at hsum ⊢
      exact tbl5_step5 hT3.2.2.1.1 hT3.2.2.1.2.1 hT3.2.2.1.2.2.1 hT3.2.2.1.2.2.2.1 hT3.2.2.1.2.2.2.2.1 hT3.2.2.1.2.2.2.2.2.1 hT3.2.2.1.2.2.2.2.2.2
        (by omega) (by omega) (by omega) (by omega) (by omega) hq1 hq2 hq3 hq4 hq5 hk1 hk2 hk3 hk4 hk5
        (by omega) he hR hRmax hsum
    | 0 | _ + 4 =>
      exact tbl5_step5 hT3.2.2.2.1 hT3.2.2.2.2.1 hT3.2.2.2.2.2.1 hT3.2.2.2.2.2.2.1 hT3.2.2.2.2.2.2.2.1 hT3.2.2.2.2.2.2.2.2.1 hT3.2.2.2.2.2.2.2.2.2
        (by omega) (by omega) (by omega) (by omega) (by omega) hq1 hq2 hq3 hq4 hq5 hk1 hk2 hk3 hk4 hk5
        (by omega) he hR hRmax hsum

private lemma anyUp_eq_true {n lo x : Nat} {f : Nat → Bool}
    (hlo : lo ≤ x) (hhi : x < lo + n) (hf : f x = true) : anyUp n lo f = true := by
  induction n generalizing lo with
  | zero => omega
  | succ k ih =>
    unfold anyUp
    by_cases hx : x = lo
    · subst hx; simp [hf]
    · simp only [Bool.or_eq_true]; exact Or.inr (ih (by omega) (by omega))

private lemma anyRange_eq_true {lo hi x : Nat} {f : Nat → Bool}
    (hlo : lo ≤ x) (hhi : x ≤ hi) (hf : f x = true) : anyRange lo hi f = true := by
  unfold anyRange; rw [if_neg (by omega)]; exact anyUp_eq_true hlo (by omega) hf

private lemma mem_nyEayList {nY5 eAY : Nat} (hn : nY5 ≤ 6) (hne1 : nY5 ≠ 1)
    (h0 : nY5 = 0 → eAY = 0)
    (hp : 0 < nY5 → (nY5 + 1) / 2 ≤ eAY ∧ eAY ≤ c2 nY5 ∧ eAY ≤ 2 * nY5) :
    (nY5, eAY) ∈ nyEayList := by
  interval_cases nY5
  · have := h0 rfl; subst this; decide
  · exact absurd rfl hne1
  · obtain ⟨h1, h2, h3⟩ := hp (by omega); unfold c2 at h2; interval_cases eAY <;> decide
  · obtain ⟨h1, h2, h3⟩ := hp (by omega); unfold c2 at h2; interval_cases eAY <;> decide
  · obtain ⟨h1, h2, h3⟩ := hp (by omega); unfold c2 at h2; interval_cases eAY <;> decide
  · obtain ⟨h1, h2, h3⟩ := hp (by omega); unfold c2 at h2; interval_cases eAY <;> decide
  · obtain ⟨h1, h2, h3⟩ := hp (by omega); unfold c2 at h2; interval_cases eAY <;> decide

private lemma reqW_ge_init (u0 u1 u2 u3 u4 nv0 nv1 nv2 nv3 nv4 c init : Nat) :
    init ≤ reqW u0 u1 u2 u3 u4 nv0 nv1 nv2 nv3 nv4 c init := by
  have hstep : ∀ (b : Bool) (a v : Nat), a ≤ (if b then max a v else a) := fun b a v => by
    cases b <;> simp [le_max_left]
  unfold reqW; dsimp only
  exact (hstep _ _ _).trans ((hstep _ _ _).trans ((hstep _ _ _).trans ((hstep _ _ _).trans (hstep _ _ _))))

private lemma checkM2_false (hG1 : G1) (hG2 : G2) (hG3 : G3) (hG4 : G4) (m2 : Nat)
    (h : m2 = 0 ∨ m2 = 1 ∨ m2 = 2 ∨ m2 = 3 ∨ m2 = 8 ∨ m2 = 9 ∨ m2 = 10 ∨ m2 = 11) :
    checkM2FastO1 m2 = false := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hG1.1
  · exact hG1.2
  · exact hG2.1
  · exact hG2.2
  · exact hG3.1
  · exact hG3.2
  · exact hG4.1
  · exact hG4.2
private lemma bit_mask2 (b0 b1 : Bool) :
    let m := b2n b0 + 2 * b2n b1
    m ≤ 3 ∧ bit m 0 = b0 ∧ bit m 1 = b1 := by
  cases b0 <;> cases b1 <;> decide

private lemma bit_mask5 (b0 b1 b2 b3 b4 : Bool) :
    let m := b2n b0 + 2 * b2n b1 + 4 * b2n b2 + 8 * b2n b3 + 16 * b2n b4
    m ≤ 31 ∧ bit m 0 = b0 ∧ bit m 1 = b1 ∧ bit m 2 = b2 ∧ bit m 3 = b3 ∧ bit m 4 = b4 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

private lemma bit_add_mul (a c k : Nat) (b : Bool) (ha : a < 2 ^ k) :
    bit (a + 2 ^ k * b2n b + 2 ^ (k + 1) * c) k = b := by
  unfold bit
  have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have h1 : (a + 2 ^ k * b2n b + 2 ^ (k + 1) * c) / 2 ^ k = b2n b + 2 * c := by
    rw [hpow, show a + 2 ^ k * b2n b + 2 ^ k * 2 * c = a + 2 ^ k * (b2n b + 2 * c) by ring]
    rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt ha, Nat.zero_add]
  rw [h1]; cases b <;> simp [b2n]

private lemma bit_mask9 (e0 e1 e2 e3 e4 e5 e6 e7 e8 : Bool) :
    let ew := b2n e0 + 2 * b2n e1 + 4 * b2n e2 + 8 * b2n e3 +
              16 * b2n e4 + 32 * b2n e5 + 64 * b2n e6 + 128 * b2n e7 + 256 * b2n e8
    ew ≤ 511 ∧
    degW ew 0 = b2n e0 + b2n e1 + b2n e2 + b2n e3 ∧
    degW ew 1 = b2n e0 + b2n e4 + b2n e5 + b2n e6 ∧
    degW ew 2 = b2n e1 + b2n e4 + b2n e7 + b2n e8 ∧
    degW ew 3 = b2n e2 + b2n e5 + b2n e7 ∧
    degW ew 4 = b2n e3 + b2n e6 + b2n e8 ∧
    bit ew 0 = e0 ∧ bit ew 1 = e1 ∧ bit ew 2 = e2 ∧ bit ew 3 = e3 ∧
    bit ew 4 = e4 ∧ bit ew 5 = e5 ∧ bit ew 6 = e6 ∧ bit ew 7 = e7 ∧ bit ew 8 = e8 ∧ bit ew 9 = false := by
  dsimp only
  have hle : ∀ b : Bool, b2n b ≤ 1 := fun b => by cases b <;> decide
  have b0 := hle e0; have b1 := hle e1; have b2 := hle e2; have b3 := hle e3
  have b4 := hle e4; have b5 := hle e5; have b6 := hle e6; have b7 := hle e7; have b8 := hle e8
  let ew := b2n e0 + 2 * b2n e1 + 4 * b2n e2 + 8 * b2n e3 +
            16 * b2n e4 + 32 * b2n e5 + 64 * b2n e6 + 128 * b2n e7 + 256 * b2n e8
  have h0 : bit ew 0 = e0 := by
    have : ew = 0 + 2 ^ 0 * b2n e0 + 2 ^ 1 * (b2n e1 + 2 * b2n e2 + 4 * b2n e3 + 8 * b2n e4 + 16 * b2n e5 + 32 * b2n e6 + 64 * b2n e7 + 128 * b2n e8) := by dsimp [ew]; ring
    rw [this]; exact bit_add_mul _ _ 0 e0 (by omega)
  have h1 : bit ew 1 = e1 := by
    have : ew = b2n e0 + 2 ^ 1 * b2n e1 + 2 ^ 2 * (b2n e2 + 2 * b2n e3 + 4 * b2n e4 + 8 * b2n e5 + 16 * b2n e6 + 32 * b2n e7 + 64 * b2n e8) := by dsimp [ew]; ring
    rw [this]; exact bit_add_mul _ _ 1 e1 (by omega)
  have h2 : bit ew 2 = e2 := by
    have : ew = (b2n e0 + 2 * b2n e1) + 2 ^ 2 * b2n e2 + 2 ^ 3 * (b2n e3 + 2 * b2n e4 + 4 * b2n e5 + 8 * b2n e6 + 16 * b2n e7 + 32 * b2n e8) := by dsimp [ew]; ring
    rw [this]; exact bit_add_mul _ _ 2 e2 (by omega)
  have h3 : bit ew 3 = e3 := by
    have : ew = (b2n e0 + 2 * b2n e1 + 4 * b2n e2) + 2 ^ 3 * b2n e3 + 2 ^ 4 * (b2n e4 + 2 * b2n e5 + 4 * b2n e6 + 8 * b2n e7 + 16 * b2n e8) := by dsimp [ew]; ring
    rw [this]; exact bit_add_mul _ _ 3 e3 (by omega)
  have h4 : bit ew 4 = e4 := by
    have : ew = (b2n e0 + 2 * b2n e1 + 4 * b2n e2 + 8 * b2n e3) + 2 ^ 4 * b2n e4 + 2 ^ 5 * (b2n e5 + 2 * b2n e6 + 4 * b2n e7 + 8 * b2n e8) := by dsimp [ew]; ring
    rw [this]; exact bit_add_mul _ _ 4 e4 (by omega)
  have h5 : bit ew 5 = e5 := by
    have : ew = (b2n e0 + 2 * b2n e1 + 4 * b2n e2 + 8 * b2n e3 + 16 * b2n e4) + 2 ^ 5 * b2n e5 + 2 ^ 6 * (b2n e6 + 2 * b2n e7 + 4 * b2n e8) := by dsimp [ew]; ring
    rw [this]; exact bit_add_mul _ _ 5 e5 (by omega)
  have h6 : bit ew 6 = e6 := by
    have : ew = (b2n e0 + 2 * b2n e1 + 4 * b2n e2 + 8 * b2n e3 + 16 * b2n e4 + 32 * b2n e5) + 2 ^ 6 * b2n e6 + 2 ^ 7 * (b2n e7 + 2 * b2n e8) := by dsimp [ew]; ring
    rw [this]; exact bit_add_mul _ _ 6 e6 (by omega)
  have h7 : bit ew 7 = e7 := by
    have : ew = (b2n e0 + 2 * b2n e1 + 4 * b2n e2 + 8 * b2n e3 + 16 * b2n e4 + 32 * b2n e5 + 64 * b2n e6) + 2 ^ 7 * b2n e7 + 2 ^ 8 * b2n e8 := by dsimp only [ew]; ring
    rw [this]; exact bit_add_mul _ _ 7 e7 (by omega)
  have h8 : bit ew 8 = e8 := by
    have : ew = (b2n e0 + 2 * b2n e1 + 4 * b2n e2 + 8 * b2n e3 + 16 * b2n e4 + 32 * b2n e5 + 64 * b2n e6 + 128 * b2n e7) + 2 ^ 8 * b2n e8 + 2 ^ 9 * 0 := by dsimp only [ew]; ring
    rw [this]; exact bit_add_mul _ _ 8 e8 (by omega)
  have h9 : bit ew 9 = false := by
    have : ew = ew + 2 ^ 9 * b2n false + 2 ^ 10 * 0 := by simp [b2n]
    rw [this]; exact bit_add_mul ew 0 9 false (by dsimp [ew]; omega)
  have hbound : ew ≤ 511 := by dsimp [ew]; omega
  refine ⟨hbound, ?_, ?_, ?_, ?_, ?_, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · change b2n (bit ew 0) + b2n (bit ew 1) + b2n (bit ew 2) + b2n (bit ew 3) = _; rw [h0, h1, h2, h3]
  · change b2n (bit ew 0) + b2n (bit ew 4) + b2n (bit ew 5) + b2n (bit ew 6) = _; rw [h0, h4, h5, h6]
  · change b2n (bit ew 1) + b2n (bit ew 4) + b2n (bit ew 7) + b2n (bit ew 8) = _; rw [h1, h4, h7, h8]
  · change b2n (bit ew 2) + b2n (bit ew 5) + b2n (bit ew 7) + b2n (bit ew 9) = _; rw [h2, h5, h7, h9]; simp [b2n]
  · change b2n (bit ew 3) + b2n (bit ew 6) + b2n (bit ew 8) + b2n (bit ew 9) = _; rw [h3, h6, h8, h9]; simp [b2n]
private lemma bit_maskForb (m : Nat) (hm : m ≤ 31) :
    ∀ e < 10, bit (maskForb m) e = (bit m (eA e) && bit m (eB e)) := by
  have hall : (List.range 32).all (fun x => (List.range 10).all (fun e =>
      bit (maskForb x) e == (bit x (eA e) && bit x (eB e)))) = true := by decide +kernel
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hall
  intro e he; exact hall m (by omega) e he

private lemma disj10_iff (a b : Nat) :
    disj10 a b = true ↔ ∀ e < 10, !(bit a e && bit b e) = true := by
  unfold disj10; simp only [Bool.and_eq_true]
  constructor
  · intro h e he; interval_cases e <;> simp_all
  · intro h; exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨by simpa using h 0 (by omega), by simpa using h 1 (by omega)⟩, by simpa using h 2 (by omega)⟩, by simpa using h 3 (by omega)⟩, by simpa using h 4 (by omega)⟩, by simpa using h 5 (by omega)⟩, by simpa using h 6 (by omega)⟩, by simpa using h 7 (by omega)⟩, by simpa using h 8 (by omega)⟩, by simpa using h 9 (by omega)⟩

private lemma pop2_le_of_sub2 {a b : Nat} (h : sub2 a b = true) : pop2 a ≤ pop2 b := by
  unfold sub2 at h; unfold pop2
  cases ha0 : bit a 0 <;> cases hb0 : bit b 0 <;> cases ha1 : bit a 1 <;> cases hb1 : bit b 1 <;>
    simp [b2n, ha0, hb0, ha1, hb1] at h ⊢ <;> omega

private lemma c2_eq_choose (n : Nat) : c2 n = n.choose 2 := by
  unfold c2; rw [Nat.choose_two_right]

private lemma c2_mono {a b : Nat} (h : a ≤ b) : c2 a ≤ c2 b := by
  rw [c2_eq_choose, c2_eq_choose]; exact Nat.choose_le_choose 2 h

private lemma if_bool_false_elim {c b : Bool} (h : (if c = true then false else b) = true) :
    c = false ∧ b = true := by
  cases c
  · exact ⟨rfl, h⟩
  · cases h

private lemma if_bool_false_intro {c b : Bool} (hc : c = false) (hb : b = true) :
    (if c = true then false else b) = true := by
  rw [hc]; exact hb

private lemma if_prop_false_elim {p : Prop} [Decidable p] {b : Bool} (h : (if p then false else b) = true) :
    ¬ p ∧ b = true := by
  by_cases hp : p
  · rw [if_pos hp] at h; cases h
  · rw [if_neg hp] at h; exact ⟨hp, h⟩

private lemma if_prop_false_intro {p : Prop} [Decidable p] {b : Bool} (hp : ¬ p) (hb : b = true) :
    (if p then false else b) = true := by
  rw [if_neg hp]; exact hb

private lemma bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by cases a <;> cases b <;> cases h; rfl
private lemma bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by cases a <;> cases b <;> cases h; rfl
private lemma not_or_not_false {a b : Bool} (h : (!a || !b) = false) : a = true ∧ b = true := by
  cases a <;> cases b <;> cases h; exact ⟨rfl, rfl⟩

set_option maxHeartbeats 400000 in
private lemma checkLeaf_of_checkUm (hT2 : Tbl5_2) (hT3 : Tbl5_3)
    {m2 csz3 ew b2 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 csz2_0 : Nat}
    (hcsz3 : csz3 = 1 ∨ csz3 = 2)
    (hp0 : p0 ≤ 3) (hp1 : p1 ≤ 3) (hp2 : p2 ≤ 3) (hp3 : p3 ≤ 4) (hp4 : p4 ≤ 4)
    (hcsz2 : csz2_0 ≤ 1) (hu0 : u0 ≤ 3) (hu1 : u1 ≤ 3) (hu2 : u2 ≤ 3) (hu3 : u3 ≤ 3) (hu4 : u4 ≤ 3)
    (hcsz3_p34 : (csz3 == 1 && 6 < (r3 + max p3 (2 * (pop2 (2 + b2n (bit m2 3)) + p3) + r3 - 11)) +
      (r4 + max p4 (2 * (pop2 2 + p4) + r4 - 11))) = false)
    (hUm : checkUm m2 csz3 ew b2 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 csz2_0 = true) :
    checkLeaf m2 csz3 ew b2 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 = true := by
  have hUm0 := hUm
  unfold checkUm at hUm; dsimp only at hUm
  obtain ⟨hok_f, hUm⟩ := if_bool_false_elim hUm
  obtain ⟨hokU, hokE⟩ := not_or_not_false hok_f
  have hU5 := bool_and_left (bool_and_left (bool_and_left (bool_and_left (bool_and_left
    (bool_and_left (bool_and_left (bool_and_left (bool_and_left (bool_and_left hokU)))))))))
  have hs0 : sub2 (b2n (bit m2 0)) u0 = true := bool_and_left (bool_and_left (bool_and_left (bool_and_left hU5)))
  have hs1 : sub2 (b2n (bit m2 1)) u1 = true := bool_and_right (bool_and_left (bool_and_left (bool_and_left hU5)))
  have hs2 : sub2 1 u2 = true := bool_and_right (bool_and_left (bool_and_left hU5))
  have hs3 : sub2 (2 + b2n (bit m2 3)) u3 = true := bool_and_right (bool_and_left hU5)
  have hs4 : sub2 2 u4 = true := bool_and_right hU5
  have hpe : ∀ (b1 : Bool) (a b : Nat), (!b1 || (a == b)) = true → (b1 && (a != b)) = false := fun b1 a b h => by
    unfold bne; cases hb : (a == b) <;> cases b1 <;> simp only [hb] at h ⊢ <;> first | rfl | cases h
  have he8 := hpe _ _ _ (bool_and_right hokE); have hE7 := bool_and_left hokE
  have he7 := hpe _ _ _ (bool_and_right hE7); have hE6 := bool_and_left hE7
  have he6 := hpe _ _ _ (bool_and_right hE6); have hE5 := bool_and_left hE6
  have he5 := hpe _ _ _ (bool_and_right hE5); have hE4 := bool_and_left hE5
  have he4 := hpe _ _ _ (bool_and_right hE4); have hE3 := bool_and_left hE4
  have he3 := hpe _ _ _ (bool_and_right hE3); have hE2 := bool_and_left hE3
  have he2 := hpe _ _ _ (bool_and_right hE2); have hE1 := bool_and_left hE2
  have he1 := hpe _ _ _ (bool_and_right hE1); have he0 := hpe _ _ _ (bool_and_left hE1)
  have hpu0 := pop2_le_of_sub2 hs0; have hpu1 := pop2_le_of_sub2 hs1
  have hpu2 := pop2_le_of_sub2 hs2; have hpu3 := pop2_le_of_sub2 hs3
  have hpu4 := pop2_le_of_sub2 hs4
  obtain ⟨_, hUm⟩ := if_bool_false_elim hUm
  obtain ⟨_, hUm⟩ := if_prop_false_elim hUm
  rw [List.any_eq_true] at hUm
  obtain ⟨⟨nY5', eAY'⟩, hmem', hok'⟩ := hUm
  dsimp only at hok'
  obtain ⟨hg1, hok'⟩ := if_bool_false_elim hok'
  obtain ⟨hg2, hok'⟩ := if_prop_false_elim hok'
  obtain ⟨hg3, hok'⟩ := if_bool_false_elim hok'
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt] at hg1 hg2 hg3
  have hok'' := of_decide_eq_true hok'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok''
  have hP_mp : (b2n (0 < p0) + b2n (0 < p1) + b2n (0 < p2) + b2n (0 < p3) + b2n (0 < p4) = 1 → p0 + p1 + p2 + p3 + p4 ≤ 5) ∧
      (b2n (0 < p0) + b2n (0 < p1) + b2n (0 < p2) + b2n (0 < p3) + b2n (0 < p4) = 2 → p0 + p1 + p2 + p3 + p4 ≤ 10) ∧
      (b2n (0 < p0) + b2n (0 < p1) + b2n (0 < p2) + b2n (0 < p3) + b2n (0 < p4) = 3 → p0 + p1 + p2 + p3 + p4 ≤ 15) ∧
      p0 + p1 + p2 + p3 + p4 ≤ 17 := by
    have h4 (k : Nat) (hk : k ≤ 4) : k ≤ 4 * b2n (0 < k) := by cases k <;> simp [b2n] <;> omega
    have a0 := h4 p0 (by omega); have a1 := h4 p1 (by omega); have a2 := h4 p2 (by omega)
    have a3 := h4 p3 hp3; have a4 := h4 p4 hp4
    clear * - hp0 hp1 hp2 hp3 hp4 a0 a1 a2 a3 a4
    exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, by omega⟩
  have heAY'_le12 : eAY' ≤ 12 := by
    have hall : nyEayList.all (fun x => decide (x.2 ≤ 12)) = true := by decide
    rw [List.all_eq_true] at hall; exact of_decide_eq_true (hall _ hmem')
  set nw0 := r0 - degW ew 0; set nw1 := r1 - degW ew 1; set nw2 := r2 - degW ew 2
  set nw3 := r3 - degW ew 3; set nw4 := r4 - degW ew 4
  set nv0 := nw0 + (if r0 == 5 then p0 else 0); set nv1 := nw1 + (if r1 == 5 then p1 else 0)
  set nv2 := nw2 + (if r2 == 5 then p2 else 0); set nv3 := nw3 + (if r3 == 5 then p3 else 0)
  set nv4 := nw4 + (if r4 == 5 then p4 else 0)
  set req0 := reqW u0 u1 u2 u3 u4 nv0 nv1 nv2 nv3 nv4 0 (if b2 == 1 then 6 else 0)
  set req1 := reqW u0 u1 u2 u3 u4 nv0 nv1 nv2 nv3 nv4 1 0
  have hreq0_ge : (if b2 == 1 then 6 else 0) ≤ req0 := reqW_ge_init ..
  set exCov := if b2 == 1 then 6 else 3 - pop5 m2
  have hcov_ge : exCov ≤ max req0 (3 - pop5 m2) + req1 := by
    dsimp only [exCov]; clear * - hreq0_ge; cases hb : b2 == 1 <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at hreq0_ge ⊢ <;> omega
  have hcov_max : exCov ≤ max (max req0 (3 - pop5 m2)) req1 := by
    dsimp only [exCov]; clear * - hreq0_ge; cases hb : b2 == 1 <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at hreq0_ge ⊢ <;> omega
  set maxR_Um :=
    (if u0 == 3 then min nY5' nw0 else 0) + (if u1 == 3 then min nY5' nw1 else 0) +
    (if u2 == 3 then min nY5' nw2 else 0) + (if u3 == 3 then min nY5' nw3 else 0) +
    (if u4 == 3 then min nY5' nw4 else 0)
  set maxR_L := min nY5' nw0 + min nY5' nw1 + min nY5' nw2 + min nY5' nw3 + min nY5' nw4
  have hmaxR_le : maxR_Um ≤ maxR_L := by
    have hi : ∀ (b : Bool) (a : Nat), (if b then a else 0) ≤ a := fun b a => by cases b <;> simp
    have h0 := hi (u0 == 3) (min nY5' nw0); have h1 := hi (u1 == 3) (min nY5' nw1)
    have h2 := hi (u2 == 3) (min nY5' nw2); have h3 := hi (u3 == 3) (min nY5' nw3)
    have h4 := hi (u4 == 3) (min nY5' nw4)
    clear * - h0 h1 h2 h3 h4; dsimp only [maxR_Um, maxR_L]; omega
  set mf2 := if b2 == 0 then max p2 3 else p2
  set sp_Um := 15 +
    ((r0 + max (1 + p0 + pop2 (diff2 (diff2 u0 (b2n (bit m2 0))) (csz2_0 + if csz3 == 2 then 2 else 0))) (2 * (pop2 u0 + (1 + p0)) + r0 - 11) + nw0 + p0) +
     (r1 + max (1 + p1 + pop2 (diff2 (diff2 u1 (b2n (bit m2 1))) (csz2_0 + if csz3 == 2 then 2 else 0))) (2 * (pop2 u1 + (1 + p1)) + r1 - 11) + nw1 + p1) +
     (r2 + max (1 + p2 + pop2 (diff2 (diff2 u2 1) (csz2_0 + if csz3 == 2 then 2 else 0))) (2 * (pop2 u2 + mf2) + r2 - 11) + nw2 + p2) +
     (r3 + max (p3 + pop2 (diff2 (diff2 u3 (2 + b2n (bit m2 3))) (csz2_0 + if csz3 == 2 then 2 else 0))) (2 * (pop2 u3 + p3) + r3 - 11) + nw3 + p3) +
     (r4 + max (p4 + pop2 (diff2 (diff2 u4 2) (csz2_0 + if csz3 == 2 then 2 else 0))) (2 * (pop2 u4 + p4) + r4 - 11) + nw4 + p4)) +
    2 * (4 * nY5' - maxR_Um) +
    (max (p0 + p1 + p2 + p3 + p4 + 2 * eAY') (4 * nY5' + 4 * ((4 * nY5' - maxR_Um + 1) / 2) + (4 * nY5' - maxR_Um)) - (p0 + p1 + p2 + p3 + p4))
  set sp_L := 15 +
    ((r0 + max (1 + p0) (2 * (pop2 (b2n (bit m2 0)) + (1 + p0)) + r0 - 11) + nw0 + p0) +
     (r1 + max (1 + p1) (2 * (pop2 (b2n (bit m2 1)) + (1 + p1)) + r1 - 11) + nw1 + p1) +
     (r2 + max (1 + p2) (2 * (pop2 1 + mf2) + r2 - 11) + nw2 + p2) +
     (r3 + max p3 (2 * (pop2 (2 + b2n (bit m2 3)) + p3) + r3 - 11) + nw3 + p3) +
     (r4 + max p4 (2 * (pop2 2 + p4) + r4 - 11) + nw4 + p4)) +
    2 * (4 * nY5' - maxR_L) +
    (max (p0 + p1 + p2 + p3 + p4 + 2 * eAY') (4 * nY5' + 4 * ((4 * nY5' - maxR_L + 1) / 2) + (4 * nY5' - maxR_L)) - (p0 + p1 + p2 + p3 + p4))
  have hsp_le : sp_L ≤ sp_Um := by
    have hneed : 4 * nY5' - maxR_L ≤ 4 * nY5' - maxR_Um := by clear * - hmaxR_le; omega
    have hmz : (4 * nY5' - maxR_L + 1) / 2 ≤ (4 * nY5' - maxR_Um + 1) / 2 := by clear * - hneed; omega
    have hna0 : max (1 + p0) (2 * (pop2 (b2n (bit m2 0)) + (1 + p0)) + r0 - 11) ≤
        max (1 + p0 + pop2 (diff2 (diff2 u0 (b2n (bit m2 0))) (csz2_0 + if csz3 == 2 then 2 else 0))) (2 * (pop2 u0 + (1 + p0)) + r0 - 11) := by clear * - hpu0; omega
    have hna1 : max (1 + p1) (2 * (pop2 (b2n (bit m2 1)) + (1 + p1)) + r1 - 11) ≤
        max (1 + p1 + pop2 (diff2 (diff2 u1 (b2n (bit m2 1))) (csz2_0 + if csz3 == 2 then 2 else 0))) (2 * (pop2 u1 + (1 + p1)) + r1 - 11) := by clear * - hpu1; omega
    have hna2 : max (1 + p2) (2 * (pop2 1 + mf2) + r2 - 11) ≤
        max (1 + p2 + pop2 (diff2 (diff2 u2 1) (csz2_0 + if csz3 == 2 then 2 else 0))) (2 * (pop2 u2 + mf2) + r2 - 11) := by clear * - hpu2; omega
    have hna3 : max p3 (2 * (pop2 (2 + b2n (bit m2 3)) + p3) + r3 - 11) ≤
        max (p3 + pop2 (diff2 (diff2 u3 (2 + b2n (bit m2 3))) (csz2_0 + if csz3 == 2 then 2 else 0))) (2 * (pop2 u3 + p3) + r3 - 11) := by clear * - hpu3; omega
    have hna4 : max p4 (2 * (pop2 2 + p4) + r4 - 11) ≤
        max (p4 + pop2 (diff2 (diff2 u4 2) (csz2_0 + if csz3 == 2 then 2 else 0))) (2 * (pop2 u4 + p4) + r4 - 11) := by clear * - hpu4; omega
    have hsumA : max (p0 + p1 + p2 + p3 + p4 + 2 * eAY') (4 * nY5' + 4 * ((4 * nY5' - maxR_L + 1) / 2) + (4 * nY5' - maxR_L)) ≤
        max (p0 + p1 + p2 + p3 + p4 + 2 * eAY') (4 * nY5' + 4 * ((4 * nY5' - maxR_Um + 1) / 2) + (4 * nY5' - maxR_Um)) := by clear * - hneed hmz; omega
    dsimp only [sp_L, sp_Um]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (by clear * - hna0 hna1 hna2 hna3 hna4; omega) 15) (Nat.mul_le_mul_left 2 hneed)) (Nat.sub_le_sub_right hsumA _)
  set mR_Um := if csz3 == 1 then min (min 13 ((126 - sp_Um) / 6) - 2 - (csz2_0 + if csz3 == 2 then 1 else 0)) 10
               else min (min 13 ((126 - sp_Um) / 6) - 2 - (csz2_0 + if csz3 == 2 then 1 else 0)) 11
  set mR_L := if csz3 == 1 then min (min 13 ((126 - sp_L) / 6) - 2) 10
              else min (min 13 ((126 - sp_L) / 6) - 3) 11
  have hmR_le : mR_Um ≤ mR_L ∧ mR_L ≤ 11 := by
    have aux : ∀ a b c : Nat, a ≤ b →
        (if csz3 == 1 then min (min 13 ((126 - b) / 6) - 2 - (c + if csz3 == 2 then 1 else 0)) 10
         else min (min 13 ((126 - b) / 6) - 2 - (c + if csz3 == 2 then 1 else 0)) 11) ≤
        (if csz3 == 1 then min (min 13 ((126 - a) / 6) - 2) 10 else min (min 13 ((126 - a) / 6) - 3) 11) ∧
        (if csz3 == 1 then min (min 13 ((126 - a) / 6) - 2) 10 else min (min 13 ((126 - a) / 6) - 3) 11) ≤ 11 := by
      intro a b c hab; clear * - hcsz3 hab
      rcases hcsz3 with rfl | rfl <;>
        simp only [beq_self_eq_true, show (1 == 2) = false by decide, show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte] <;> omega
    exact aux sp_L sp_Um csz2_0 hsp_le
  have hanti := tbl5_anti hT2 hT3 (mc := if csz3 == 1 then 2 else 3)
    (mp := b2n (0 < p0) + b2n (0 < p1) + b2n (0 < p2) + b2n (0 < p3) + b2n (0 < p4))
    (P := p0 + p1 + p2 + p3 + p4) (e := eAY') (R1 := mR_Um) (R2 := mR_L)
    hP_mp.2.2.2 heAY'_le12 hmR_le.1 hmR_le.2 hP_mp.1 hP_mp.2.1 hP_mp.2.2.1
  unfold checkLeaf; dsimp only
  refine if_bool_false_intro hcsz3_p34 ?_
  have hanyN : (nyEayList.any fun (nY5, eAY) =>
      if (b2 == 1 && 0 < nY5) || (0 < nY5 && 6 - nY5 < exCov) then false
      else
        let maxRY5W := min nY5 nw0 + min nY5 nw1 + min nY5 nw2 + min nY5 nw3 + min nY5 nw4
        let needY5 := 4 * nY5 - maxRY5W
        if min nY5 2 * (6 - nY5) < needY5 then false
        else
          let eRY := needY5
          let minZ := (needY5 + 1) / 2
          let sumAcY := max (p0 + p1 + p2 + p3 + p4 + 2 * eAY) (4 * nY5 + 4 * minZ + needY5)
          let sp := 15 + ((r0 + max (1 + p0) (2 * (pop2 (b2n (bit m2 0)) + (1 + p0)) + r0 - 11) + nw0 + p0) +
                          (r1 + max (1 + p1) (2 * (pop2 (b2n (bit m2 1)) + (1 + p1)) + r1 - 11) + nw1 + p1) +
                          (r2 + max (1 + p2) (2 * (pop2 1 + mf2) + r2 - 11) + nw2 + p2) +
                          (r3 + max p3 (2 * (pop2 (2 + b2n (bit m2 3)) + p3) + r3 - 11) + nw3 + p3) +
                          (r4 + max p4 (2 * (pop2 2 + p4) + r4 - 11) + nw4 + p4)) + 2 * eRY + (sumAcY - (p0 + p1 + p2 + p3 + p4))
          if p0 + p1 + p2 + p3 + p4 + 2 * eAY < 2 * eRY + (3 - pop5 m2) + exCov + (nw0 + nw1 + nw2 + nw3 + nw4) ||
             72 < sp || 100 < 46 + ((r0 + (pop2 (b2n (bit m2 0)) + (1 + p0)) + nw0) +
                                    (r1 + (pop2 (b2n (bit m2 1)) + (1 + p1)) + nw1) +
                                    (r2 + (pop2 1 + mf2) + nw2) +
                                    (r3 + (pop2 (2 + b2n (bit m2 3)) + p3) + nw3) +
                                    (r4 + (pop2 2 + p4) + nw4)) + 2 * eRY + exCov then false
          else
            let mT := min 13 ((126 - sp) / 6)
            let mR := if csz3 == 1 then min (mT - 2) 10 else min (mT - 3) 11
            decide (5 ≤ mR && c2 (3 - pop5 m2) + eRY + eAY + tbl5 (if csz3 == 1 then 2 else 3)
              (b2n (0 < p0) + b2n (0 < p1) + b2n (0 < p2) + b2n (0 < p3) + b2n (0 < p4))
              (p0 + p1 + p2 + p3 + p4) eAY mR ≤ 15)) = true := by
    rw [List.any_eq_true]
    refine ⟨(nY5', eAY'), hmem', ?_⟩
    dsimp only
    refine if_bool_false_intro (by
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt]
      exact ⟨hg1.1, hg1.2.elim Or.inl (fun hle => Or.inr (le_trans hcov_max hle))⟩) ?_
    have hneed_le : 4 * nY5' - maxR_L ≤ 4 * nY5' - maxR_Um := Nat.sub_le_sub_left hmaxR_le _
    refine if_prop_false_intro (Nat.not_lt.mpr (le_trans hneed_le hg2)) ?_
    refine if_bool_false_intro (by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
      refine ⟨⟨?_, le_trans hsp_le hg3.1.2⟩, ?_⟩
      · exact le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hneed_le) _) hcov_ge) _) hg3.1.1
      · have hru_le :
          (r0 + (pop2 (b2n (bit m2 0)) + (1 + p0)) + nw0) + (r1 + (pop2 (b2n (bit m2 1)) + (1 + p1)) + nw1) +
          (r2 + (pop2 1 + mf2) + nw2) + (r3 + (pop2 (2 + b2n (bit m2 3)) + p3) + nw3) + (r4 + (pop2 2 + p4) + nw4) ≤
          (r0 + (pop2 u0 + (1 + p0)) + nw0) + (r1 + (pop2 u1 + (1 + p1)) + nw1) +
          (r2 + (pop2 u2 + mf2) + nw2) + (r3 + (pop2 u3 + p3) + nw3) + (r4 + (pop2 u4 + p4) + nw4) := by
            clear * - hpu0 hpu1 hpu2 hpu3 hpu4; omega
        exact le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hru_le 46) (Nat.mul_le_mul_left 2 hneed_le)) hcov_ge) hg3.2) ?_
    exact decide_eq_true (by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨le_trans hok''.1 hmR_le.1,
        le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left hneed_le _) _) hanti) hok''.2⟩)
  refine if_bool_false_intro (by rw [hanyN]; rfl) ?_
  refine anyRange_eq_true (Nat.zero_le _) hcsz2 <| anyRange_eq_true (Nat.zero_le _) hu0 ?_
  refine if_bool_false_intro (by rw [hs0]; rfl) <| anyRange_eq_true (Nat.zero_le _) hu1 ?_
  refine if_bool_false_intro (by rw [hs1, he0]; rfl) <| anyRange_eq_true (Nat.zero_le _) hu2 ?_
  refine if_bool_false_intro (by rw [hs2, he1, he4]; rfl) <| anyRange_eq_true (Nat.zero_le _) hu3 ?_
  refine if_bool_false_intro (by rw [hs3, he2, he5, he7]; rfl) <| anyRange_eq_true (Nat.zero_le _) hu4 ?_
  refine if_bool_false_intro (by rw [hs4, he3, he6, he8]; rfl) ?_
  exact hUm0


private lemma minN_eq (a b : Nat) : minN a b = min a b := by
  unfold minN; cases h : Nat.blt a b
  · have hge : ¬ a < b := fun hlt => by rw [Nat.blt_eq.mpr hlt] at h; exact Bool.false_ne_true h.symm
    simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · have hlt := Nat.blt_eq.mp h; simp only [↓reduceIte]; omega

private lemma anyRangeF_eq_true {lo hi x : Nat} {f : Nat → Bool}
    (hlo : lo ≤ x) (hhi : x ≤ hi) (hx : f x = true) : anyRangeF lo hi f = true := by
  unfold anyRangeF
  have hnb : Nat.blt hi lo = false := by
    cases h : Nat.blt hi lo
    · rfl
    · exact absurd (Nat.blt_eq.mp h) (by omega)
  rw [hnb]; simp only [Bool.false_eq_true, ↓reduceIte]
  exact anyUp_eq_true hlo (by omega) hx

private lemma anyUp_exists {n lo : Nat} {f : Nat → Bool} (h : anyUp n lo f = true) :
    ∃ x, lo ≤ x ∧ x < lo + n ∧ f x = true := by
  induction n generalizing lo with
  | zero => simp [anyUp] at h
  | succ k ih =>
    simp only [anyUp, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact ⟨lo, le_refl _, by omega, h1⟩
    · obtain ⟨x, hlo, hhi, hx⟩ := ih h2
      exact ⟨x, by omega, by omega, hx⟩

private lemma allUp_of_eq_true {n lo x : Nat} {f : Nat → Bool}
    (h : allUp n lo f = true) (hlo : lo ≤ x) (hhi : x < lo + n) : f x = true := by
  induction n generalizing lo with
  | zero => omega
  | succ k ih =>
    simp only [allUp, Bool.and_eq_true] at h
    by_cases heq : x = lo
    · subst heq; exact h.1
    · exact ih h.2 (by omega) (by omega)

private lemma anyF_eq_true {forb : Bool} {f : Bool → Bool} {b : Bool}
    (hforb : forb = true → b = false) (hf : f b = true) : anyF forb f = true := by
  unfold anyF
  cases forb
  · cases b <;> simp [hf]
  · have hb := hforb rfl; subst hb; simp [hf]

private lemma ew_eq_bits {ew : Nat} (hew : ew ≤ 511) :
    b2n (bit ew 0) + 2 * b2n (bit ew 1) + 4 * b2n (bit ew 2) + 8 * b2n (bit ew 3) +
    16 * b2n (bit ew 4) + 32 * b2n (bit ew 5) + 64 * b2n (bit ew 6) + 128 * b2n (bit ew 7) +
    256 * b2n (bit ew 8) = ew := by
  have hb (k : Nat) : b2n (bit ew k) = (ew / 2 ^ k) % 2 := by
    unfold bit b2n; cases h : ((ew / 2 ^ k) % 2 == 1) <;> simp_all <;> omega
  rw [hb 0, hb 1, hb 2, hb 3, hb 4, hb 5, hb 6, hb 7, hb 8]; omega

private lemma tblC_le (hC2 : checkTblC 2 = true) (hC3 : checkTblC 3 = true) {mc c2B eAY eRY P mp mR sp : Nat}
    (hmc : mc = 2 ∨ mc = 3) (hc2B : c2B = 0 ∨ c2B = 1 ∨ c2B = 3)
    (heAY : eAY ≤ 12) (heRY12 : eRY ≤ 12) (hP : P ≤ 17) (hmR : 5 ≤ mR ∧ mR ≤ 10)
    (hsp72 : sp ≤ 72) (hsp : sp ≤ 126 - 6 * (mR + mc))
    (hle : c2B + eRY + eAY + tbl5 mc mp P eAY mR ≤ 15) :
    68 + sp + 2 * eRY - 4 * P ≤ tblC mc c2B eAY := by
  have htbl_eq : ∃ mp' : Nat, 1 ≤ mp' ∧ mp' ≤ 4 ∧ tbl5 mc mp' P eAY mR = tbl5 mc mp P eAY mR := by
    by_cases h1 : mp = 1
    · exact ⟨1, by omega, by omega, by subst h1; rfl⟩
    · by_cases h2 : mp = 2
      · exact ⟨2, by omega, by omega, by subst h2; rfl⟩
      · by_cases h3 : mp = 3
        · exact ⟨3, by omega, by omega, by subst h3; rfl⟩
        · exact ⟨4, by omega, by omega, by rcases hmc with rfl | rfl <;> unfold tbl5 <;> simp [h1, h2, h3]⟩
  obtain ⟨mp', hmp1, hmp4, hmp_eq⟩ := htbl_eq
  have hok : checkTblC mc = true := by rcases hmc with rfl | rfl; exact hC2; exact hC3
  have hchk := allUp_of_eq_true hok (Nat.zero_le c2B) (by omega : c2B < 4)
  have hne : (c2B != 0 && c2B != 1 && c2B != 3) = false := by
    rcases hc2B with rfl | rfl | rfl <;> decide
  rw [if_neg (by simp [hne])] at hchk
  have hchk := allUp_of_eq_true (allUp_of_eq_true (allUp_of_eq_true (allUp_of_eq_true hchk
    (Nat.zero_le eAY) (by omega)) (Nat.zero_le P) (by omega)) hmp1 (by omega)) hmR.1 (by omega)
  dsimp only at hchk
  have hnb : Nat.blt 15 (c2B + eAY + tbl5 mc mp' P eAY mR) = false := by
    cases h : Nat.blt 15 (c2B + eAY + tbl5 mc mp' P eAY mR)
    · rfl
    · exact absurd (Nat.blt_eq.mp h) (by omega)
  rw [hnb] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hleC := Nat.le_of_ble_eq_true hchk
  omega

private lemma vTable_complete (hV : checkVTable = true) {k e p r : Nat}
    (hk : k < 8) (he : e ≤ 4) (hp : p ≤ kPL k)
    (hrLo : max e (if 0 < p then 5 else 0) ≤ r) (hr6 : r ≤ 6)
    (hv : validW (kTd k) (kBu k) (kMf k p) e (kBa k) (kUC k) p r = true) :
    ∃ i, i < vLen k e ∧ vP k e i = p ∧ vR k e i = r ∧
      vPd k e i = pdTotW (kBu k) (kMf k p) e (kBa k) p r ∧
      vRu k e i = ruTotW (kBu k) (kMf k p) e p r ∧
      vUh k e i = uHiW (kTd k) (kUC k) r ∧
      vRna k e i = rnaW (kBu k) (kMf k p) (kBa k) p r := by
  have h := allUp_of_eq_true (allUp_of_eq_true (allUp_of_eq_true (allUp_of_eq_true hV
    (Nat.zero_le k) (by omega)) (Nat.zero_le e) (by omega)) (Nat.zero_le p) (by omega)) (Nat.zero_le r) (by omega)
  dsimp only at h
  rw [if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', hv, Bool.true_eq_false, or_false, not_lt]; exact hrLo)] at h
  obtain ⟨i, _, hi, hbi⟩ := anyUp_exists h
  simp only [Bool.and_eq_true, beq_iff_eq] at hbi
  exact ⟨i, by omega, hbi.1.1.1.1.1, hbi.1.1.1.1.2, hbi.1.1.1.2, hbi.1.1.2, hbi.1.2, hbi.2⟩

private lemma vs_bound (hVs : checkVsTable = true) {k nY5 e i : Nat}
    (hk : k < 8) (hn : nY5 ≤ 6) (he : e ≤ 4) (hi : i < vLen k e) :
    let p := vP k e i; let r := vR k e i; let pd := vPd k e i; let ru := vRu k e i
    let nw := r - e; let m := minN nY5 nw
    let a := pd - 2 * m; let b := ru - 2 * m; let g := 6 + p + 2 * m - nw
    let q := pd + 22 - p - 5 * m; let t := pd + 20 - 4 * m - 4 * p; let u := pd + 32 - 7 * m - 5 * p
    vsA k nY5 e ≤ a ∧ vsB k nY5 e ≤ b ∧ g ≤ vsG k nY5 e ∧ m ≤ vsM k nY5 e ∧
    vsQ k nY5 e ≤ q ∧ vsT k nY5 e ≤ t ∧ vsU k nY5 e ≤ u ∧
    vsV1 k nY5 e ≤ a + t ∧ vsV2 k nY5 e ≤ 2 * b + t ∧ vsV3 k nY5 e ≤ 2 * b + u ∧
    vsV4 k nY5 e ≤ a + b + (16 - g) + t ∧ vsV5 k nY5 e ≤ 2 * b + (16 - g) + t := by
  have h := allUp_of_eq_true (allUp_of_eq_true (allUp_of_eq_true (allUp_of_eq_true hVs
    (Nat.zero_le k) (by omega)) (Nat.zero_le nY5) (by omega)) (Nat.zero_le e) (by omega)) (Nat.zero_le i) (by omega)
  dsimp only at h; simp only [Bool.and_eq_true] at h
  dsimp only; rw [minN_eq]
  exact ⟨Nat.le_of_ble_eq_true h.1.1.1.1.1.1.1.1.1.1.1, Nat.le_of_ble_eq_true h.1.1.1.1.1.1.1.1.1.1.2,
    Nat.le_of_ble_eq_true h.1.1.1.1.1.1.1.1.1.2, Nat.le_of_ble_eq_true h.1.1.1.1.1.1.1.1.2,
    Nat.le_of_ble_eq_true h.1.1.1.1.1.1.1.2, Nat.le_of_ble_eq_true h.1.1.1.1.1.1.2,
    Nat.le_of_ble_eq_true h.1.1.1.1.1.2, Nat.le_of_ble_eq_true h.1.1.1.1.2,
    Nat.le_of_ble_eq_true h.1.1.1.2, Nat.le_of_ble_eq_true h.1.1.2,
    Nat.le_of_ble_eq_true h.1.2, Nat.le_of_ble_eq_true h.2⟩

private lemma pd_ru_ge_2nw (buPop mf0 e ba p r : Nat) (hre : e ≤ r) :
    2 * (r - e) + p ≤ pdTotW buPop mf0 e ba p r ∧ 2 * (r - e) ≤ ruTotW buPop mf0 e p r := by
  unfold pdTotW ruTotW; dsimp only; omega

private lemma nyEay_bounds {nY5 eAY : Nat} (h : (nY5, eAY) ∈ nyEayList) :
    (nY5 = 0 ∨ nY5 = 2 ∨ nY5 = 3 ∨ nY5 = 4 ∨ nY5 = 5 ∨ nY5 = 6) ∧
    (if nY5 == 0 then 0 else (nY5 + 1) / 2) ≤ eAY ∧
    eAY ≤ (if nY5 == 0 then 0 else min (c2 nY5) (2 * nY5)) ∧ eAY ≤ 12 := by
  have hAll : nyEayList.all (fun x =>
      (x.1 == 0 || x.1 == 2 || x.1 == 3 || x.1 == 4 || x.1 == 5 || x.1 == 6) &&
      Nat.ble (if x.1 == 0 then 0 else (x.1 + 1) / 2) x.2 &&
      Nat.ble x.2 (if x.1 == 0 then 0 else min (c2 x.1) (2 * x.1)) && Nat.ble x.2 12) = true := by decide
  rw [List.all_eq_true] at hAll
  have hx := hAll (nY5, eAY) h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hx
  rcases hx with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  simp only [beq_iff_eq] at h1
  refine ⟨?_, h2, h3, h4⟩
  rcases h1 with ((((h | h) | h) | h) | h) | h <;> simp [h]

private lemma bool_of_not_false {b : Bool} (h : (!b) = false) : b = true := by cases b; exact absurd h Bool.false_ne_true.symm; rfl

private lemma if_false_eq_true {c : Bool} {x : Bool} (h : (if c = true then false else x) = true) :
    c = false ∧ x = true := by
  cases c
  · exact ⟨rfl, h⟩
  · exact absurd h Bool.false_ne_true

private lemma if_prop_false_eq_true {P : Prop} [Decidable P] {x : Bool} (h : (if P then false else x) = true) :
    ¬ P ∧ x = true := by
  by_cases hp : P
  · rw [if_pos hp] at h; exact absurd h Bool.false_ne_true
  · rw [if_neg hp] at h; exact ⟨hp, h⟩

private lemma edge_blt_false {b : Bool} {x : Nat} (h : b = true → 7 ≤ x) :
    (b && Nat.blt x 7) = false := by
  cases hb : b
  · rfl
  · simp only [Bool.true_and]
    cases hlt : Nat.blt x 7
    · rfl
    · exact absurd (Nat.blt_eq.mp hlt) (by have := h hb; omega)

private lemma checkLeaf_extract {m2 csz3 ew b2 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 : Nat}
    (h : checkLeaf m2 csz3 ew b2 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 = true) :
    ∃ nY5 eAY, (nY5, eAY) ∈ nyEayList ∧
      ((b2 == 1 && decide (0 < nY5)) || (decide (0 < nY5) && decide (6 - nY5 < if b2 == 1 then 6 else 3 - pop5 m2))) = false ∧
      let t2m := 3 - pop5 m2
      let exCov := if b2 == 1 then 6 else t2m
      let e0 := degW ew 0; let e1 := degW ew 1; let e2 := degW ew 2; let e3 := degW ew 3; let e4 := degW ew 4
      let nw0 := r0 - e0; let nw1 := r1 - e1; let nw2 := r2 - e2; let nw3 := r3 - e3; let nw4 := r4 - e4
      let P := p0 + p1 + p2 + p3 + p4
      let pdA := pdTotW (b2n (bit m2 0)) (1 + p0) e0 1 p0 r0 + pdTotW (b2n (bit m2 1)) (1 + p1) e1 1 p1 r1 +
        pdTotW 1 (if b2 == 0 then 3 else 0) e2 1 p2 r2 + pdTotW (1 + b2n (bit m2 3)) 0 e3 0 p3 r3 + pdTotW 1 0 e4 0 p4 r4
      let ruA := ruTotW (b2n (bit m2 0)) (1 + p0) e0 p0 r0 + ruTotW (b2n (bit m2 1)) (1 + p1) e1 p1 r1 +
        ruTotW 1 (if b2 == 0 then 3 else 0) e2 p2 r2 + ruTotW (1 + b2n (bit m2 3)) 0 e3 p3 r3 + ruTotW 1 0 e4 p4 r4
      let eRY := 4 * nY5 - (min nY5 nw0 + min nY5 nw1 + min nY5 nw2 + min nY5 nw3 + min nY5 nw4)
      let sp := 15 + pdA + 2 * eRY + (max (P + 2 * eAY) (4 * nY5 + 4 * ((eRY + 1) / 2) + eRY) - P)
      let mR := if csz3 == 1 then min (min 13 ((126 - sp) / 6) - 2) 10 else min (min 13 ((126 - sp) / 6) - 3) 11
      let mpF := b2n (0 < p0) + b2n (0 < p1) + b2n (0 < p2) + b2n (0 < p3) + b2n (0 < p4)
      (csz3 = 1 → rnaW (1 + b2n (bit m2 3)) 0 0 p3 r3 + rnaW 1 0 0 p4 r4 ≤ 6) ∧
      eRY ≤ min nY5 2 * (6 - nY5) ∧
      2 * eRY + t2m + exCov + (nw0 + nw1 + nw2 + nw3 + nw4) ≤ P + 2 * eAY ∧
      sp ≤ 72 ∧
      46 + ruA + 2 * eRY + exCov ≤ 100 ∧
      5 ≤ mR ∧
      c2 t2m + eRY + eAY + tbl5 (if csz3 == 1 then 2 else 3) mpF P eAY mR ≤ 15 ∧
      checkLeafOne m2 csz3 ew b2 nY5 eAY p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 = true := by
  have hpop0 : pop2 (b2n (bit m2 0)) = b2n (bit m2 0) := by cases bit m2 0 <;> decide
  have hpop1 : pop2 (b2n (bit m2 1)) = b2n (bit m2 1) := by cases bit m2 1 <;> decide
  have hpop2 : pop2 1 = 1 := by decide
  have hpop3 : pop2 (2 + b2n (bit m2 3)) = 1 + b2n (bit m2 3) := by cases bit m2 3 <;> decide
  have hpop4 : pop2 2 = 1 := by decide
  have hmf0 : max (1 + p0) p0 = 1 + p0 := by omega
  have hmf1 : max (1 + p1) p1 = 1 + p1 := by omega
  have hmf2 : max (if b2 == 0 then 3 else 0) p2 = (if b2 == 0 then max p2 3 else p2) := by split_ifs <;> omega
  have hmf3 : max 0 p3 = p3 := by omega
  have hmf4 : max 0 p4 = p4 := by omega
  unfold checkLeaf at h
  dsimp only at h
  obtain ⟨hcsz_ok, h⟩ := if_false_eq_true h
  obtain ⟨hanyN, h⟩ := if_false_eq_true h
  have hanyN_t := bool_of_not_false hanyN
  obtain ⟨⟨nY5, eAY⟩, hmem, hbody⟩ := List.any_eq_true.mp hanyN_t
  dsimp only at hbody
  obtain ⟨hguard1, hbody⟩ := if_false_eq_true hbody
  obtain ⟨hguard2, hbody⟩ := if_prop_false_eq_true hbody
  obtain ⟨hguard3, hbody⟩ := if_false_eq_true hbody
  have hfinal := of_decide_eq_true hbody
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfinal
  have hone : checkLeafOne m2 csz3 ew b2 nY5 eAY p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 = true := by
    unfold checkLeafOne; dsimp only
    rw [if_neg (by rw [hcsz_ok]; exact Bool.false_ne_true)]
    rw [if_neg hguard2]
    rw [if_neg (by rw [hguard3]; exact Bool.false_ne_true)]
    rw [if_neg (by simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or, not_not]; exact hfinal)]
    exact h
  have hrna34 : csz3 = 1 → rnaW (1 + b2n (bit m2 3)) 0 0 p3 r3 + rnaW 1 0 0 p4 r4 ≤ 6 := by
    intro hc1; subst hc1
    simp only [rnaW, hmf3, hmf4, Nat.zero_add]
    rw [← hpop3, ← hpop4]
    simp only [beq_self_eq_true, Bool.true_and, decide_eq_false_iff_not, not_lt] at hcsz_ok
    exact hcsz_ok
  refine ⟨nY5, eAY, hmem, hguard1, hrna34, ?_⟩
  · simp only [pdTotW, ruTotW, hmf0, hmf1, hmf2, hmf3, hmf4, Nat.zero_add]
    rw [hpop0, hpop1, hpop2, hpop3, hpop4] at hguard3 hfinal
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at hguard3
    exact ⟨Nat.le_of_not_lt hguard2, hguard3.1.1, hguard3.1.2, hguard3.2, hfinal.1, hfinal.2, hone⟩

private lemma blt_false_of_le {a b : Nat} (h : b ≤ a) : Nat.blt a b = false := by
  cases hlt : Nat.blt a b
  · rfl
  · exact absurd (Nat.blt_eq.mp hlt) (by omega)

private lemma if_bool_false_eq_true_of {c : Bool} {x : Bool} (hc : c = false) (hx : x = true) :
    (if c = true then false else x) = true := by
  rw [hc]; exact hx

private lemma sum5_le_parts {x0 x1 x2 x3 x4 s0 s1 s2 s3 s4 lim : Nat}
    (h0 : s0 ≤ x0) (h1 : s1 ≤ x1) (h2 : s2 ≤ x2) (h3 : s3 ≤ x3) (h4 : s4 ≤ x4)
    (htot : x0 + x1 + x2 + x3 + x4 ≤ lim) :
    s0 + (s1 + (s2 + (s3 + s4))) ≤ lim ∧
    x0 + (s1 + (s2 + (s3 + s4))) ≤ lim ∧
    (x0 + x1) + (s2 + (s3 + s4)) ≤ lim ∧
    (x0 + x1 + x2) + (s3 + s4) ≤ lim ∧
    (x0 + x1 + x2 + x3) + s4 ≤ lim ∧
    x0 + x1 + x2 + x3 + x4 ≤ lim := by omega

private lemma sum5_ge_parts {x0 x1 x2 x3 x4 s0 s1 s2 s3 s4 lim : Nat}
    (h0 : x0 ≤ s0) (h1 : x1 ≤ s1) (h2 : x2 ≤ s2) (h3 : x3 ≤ s3) (h4 : x4 ≤ s4)
    (htot : lim ≤ x0 + x1 + x2 + x3 + x4) :
    lim ≤ s0 + (s1 + (s2 + (s3 + s4))) ∧
    lim ≤ x0 + (s1 + (s2 + (s3 + s4))) ∧
    lim ≤ (x0 + x1) + (s2 + (s3 + s4)) ∧
    lim ≤ (x0 + x1 + x2) + (s3 + s4) ∧
    lim ≤ (x0 + x1 + x2 + x3) + s4 ∧
    lim ≤ x0 + x1 + x2 + x3 + x4 := by omega

private lemma or2_false {a b : Bool} (ha : a = false) (hb : b = false) : (a || b) = false := by rw [ha, hb]; rfl
private lemma or3_false {a b c : Bool} (ha : a = false) (hb : b = false) (hc : c = false) : (a || b || c) = false := by rw [ha, hb, hc]; rfl

private lemma guard3_false {bMax minRY5 qMax b m q : Nat}
    (hb : b ≤ bMax) (hm : minRY5 ≤ m) (hq : q ≤ qMax) :
    (Nat.blt bMax b || Nat.blt m minRY5 || Nat.blt qMax q) = false := by
  simp only [blt_false_of_le hb, blt_false_of_le hm, blt_false_of_le hq, Bool.false_or]

private lemma guard7_false {aMax bMax gMin minRY5 qMax tMax uMax a b g m q t u : Nat}
    (ha : a ≤ aMax) (hb : b ≤ bMax) (hg : gMin ≤ g) (hm : minRY5 ≤ m)
    (hq : q ≤ qMax) (ht : t ≤ tMax) (hu : u ≤ uMax) :
    (Nat.blt aMax a || Nat.blt bMax b || Nat.blt g gMin || Nat.blt m minRY5 ||
     Nat.blt qMax q || Nat.blt tMax t || Nat.blt uMax u) = false := by
  simp only [blt_false_of_le ha, blt_false_of_le hb, blt_false_of_le hg, blt_false_of_le hm,
    blt_false_of_le hq, blt_false_of_le ht, blt_false_of_le hu, Bool.false_or]

private lemma guard9_false {aMax gMin tMax uMax v1Max v2Max v3Max v4Max v5Max
    a g t u v1 v2 v3 v4 v5 : Nat}
    (ha : a ≤ aMax) (hg : gMin ≤ g) (ht : t ≤ tMax) (hu : u ≤ uMax)
    (hv1 : v1 ≤ v1Max) (hv2 : v2 ≤ v2Max) (hv3 : v3 ≤ v3Max) (hv4 : v4 ≤ v4Max) (hv5 : v5 ≤ v5Max) :
    (Nat.blt aMax a || Nat.blt g gMin || Nat.blt tMax t || Nat.blt uMax u ||
     Nat.blt v1Max v1 || Nat.blt v2Max v2 || Nat.blt v3Max v3 ||
     Nat.blt v4Max v4 || Nat.blt v5Max v5) = false := by
  simp only [blt_false_of_le ha, blt_false_of_le hg, blt_false_of_le ht, blt_false_of_le hu,
    blt_false_of_le hv1, blt_false_of_le hv2, blt_false_of_le hv3, blt_false_of_le hv4, blt_false_of_le hv5,
    Bool.false_or]

private lemma guard12_false {aMax bMax gMin minRY5 qMax tMax uMax v1Max v2Max v3Max v4Max v5Max
    a b g m q t u v1 v2 v3 v4 v5 : Nat}
    (ha : a ≤ aMax) (hb : b ≤ bMax) (hg : gMin ≤ g) (hm : minRY5 ≤ m)
    (hq : q ≤ qMax) (ht : t ≤ tMax) (hu : u ≤ uMax)
    (hv1 : v1 ≤ v1Max) (hv2 : v2 ≤ v2Max) (hv3 : v3 ≤ v3Max) (hv4 : v4 ≤ v4Max) (hv5 : v5 ≤ v5Max) :
    (Nat.blt aMax a || Nat.blt bMax b || Nat.blt g gMin || Nat.blt m minRY5 ||
     Nat.blt qMax q || Nat.blt tMax t || Nat.blt uMax u ||
     Nat.blt v1Max v1 || Nat.blt v2Max v2 || Nat.blt v3Max v3 ||
     Nat.blt v4Max v4 || Nat.blt v5Max v5) = false := by
  simp only [blt_false_of_le ha, blt_false_of_le hb, blt_false_of_le hg, blt_false_of_le hm,
    blt_false_of_le hq, blt_false_of_le ht, blt_false_of_le hu,
    blt_false_of_le hv1, blt_false_of_le hv2, blt_false_of_le hv3, blt_false_of_le hv4, blt_false_of_le hv5,
    Bool.false_or]

private lemma v1_sum5 {a0 a1 a2 a3 a4 t0 t1 t2 t3 t4 aMax tMax : Nat}
    (ha : a0 + a1 + a2 + a3 + a4 ≤ aMax) (ht : t0 + t1 + t2 + t3 + t4 ≤ tMax) :
    (a0 + t0) + (a1 + t1) + (a2 + t2) + (a3 + t3) + (a4 + t4) ≤ aMax + tMax := by omega

private lemma v2_sum5 {b0 b1 b2 b3 b4 t0 t1 t2 t3 t4 bMax tMax : Nat}
    (hb : b0 + b1 + b2 + b3 + b4 ≤ bMax) (ht : t0 + t1 + t2 + t3 + t4 ≤ tMax) :
    (2 * b0 + t0) + (2 * b1 + t1) + (2 * b2 + t2) + (2 * b3 + t3) + (2 * b4 + t4) ≤ 2 * bMax + tMax := by omega

private lemma v4_sum5 {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 g0 g1 g2 g3 g4 t0 t1 t2 t3 t4 aMax bMax gMin tMax : Nat}
    (hg0 : g0 ≤ 16) (hg1 : g1 ≤ 16) (hg2 : g2 ≤ 16) (hg3 : g3 ≤ 16) (hg4 : g4 ≤ 16)
    (ha : a0 + a1 + a2 + a3 + a4 ≤ aMax) (hb : b0 + b1 + b2 + b3 + b4 ≤ bMax)
    (hg : gMin ≤ g0 + g1 + g2 + g3 + g4) (ht : t0 + t1 + t2 + t3 + t4 ≤ tMax) :
    (a0 + b0 + (16 - g0) + t0) + (a1 + b1 + (16 - g1) + t1) + (a2 + b2 + (16 - g2) + t2) +
    (a3 + b3 + (16 - g3) + t3) + (a4 + b4 + (16 - g4) + t4) ≤ aMax + bMax + (80 - gMin) + tMax := by omega

private lemma v5_sum5 {b0 b1 b2 b3 b4 g0 g1 g2 g3 g4 t0 t1 t2 t3 t4 bMax gMin tMax : Nat}
    (hg0 : g0 ≤ 16) (hg1 : g1 ≤ 16) (hg2 : g2 ≤ 16) (hg3 : g3 ≤ 16) (hg4 : g4 ≤ 16)
    (hb : b0 + b1 + b2 + b3 + b4 ≤ bMax) (hg : gMin ≤ g0 + g1 + g2 + g3 + g4) (ht : t0 + t1 + t2 + t3 + t4 ≤ tMax) :
    (2 * b0 + (16 - g0) + t0) + (2 * b1 + (16 - g1) + t1) + (2 * b2 + (16 - g2) + t2) +
    (2 * b3 + (16 - g3) + t3) + (2 * b4 + (16 - g4) + t4) ≤ 2 * bMax + (80 - gMin) + tMax := by omega

private lemma checkEwO1_eq_true (hVs : checkVsTable = true) {m2 csz3 b2 t2m c2Base exCov ruLim maxCszF
    k0 k1 k2 k3 k4 nY5 eayLo eayHi eAY i0 i1 i2 i3 i4 : Nat}
    {f0 f1 f2 f3 f4 f5 f6 f7 f8 : Bool}
    (heAY : eayLo ≤ eAY ∧ eAY ≤ eayHi)
    (hi0 : i0 < vLen k0 (b2n f0 + b2n f1 + b2n f2 + b2n f3))
    (hi1 : i1 < vLen k1 (b2n f0 + b2n f4 + b2n f5 + b2n f6))
    (hi2 : i2 < vLen k2 (b2n f1 + b2n f4 + b2n f7 + b2n f8))
    (hi3 : i3 < vLen k3 (b2n f2 + b2n f5 + b2n f7))
    (hi4 : i4 < vLen k4 (b2n f3 + b2n f6 + b2n f8))
    (hk0 : k0 < 8) (hk1 : k1 < 8) (hk2 : k2 < 8) (hk3 : k3 < 8) (hk4 : k4 < 8)
    (hnY5 : nY5 ≤ 6)
    (he04 : b2n f0 + b2n f1 + b2n f2 + b2n f3 ≤ 4)
    (he14 : b2n f0 + b2n f4 + b2n f5 + b2n f6 ≤ 4)
    (he24 : b2n f1 + b2n f4 + b2n f7 + b2n f8 ≤ 4)
    (he34 : b2n f2 + b2n f5 + b2n f7 ≤ 4)
    (he44 : b2n f3 + b2n f6 + b2n f8 ≤ 4)
    (h01 : f0 = true → 7 ≤ vUh k0 (b2n f0 + b2n f1 + b2n f2 + b2n f3) i0 + vUh k1 (b2n f0 + b2n f4 + b2n f5 + b2n f6) i1)
    (h02 : f1 = true → 7 ≤ vUh k0 (b2n f0 + b2n f1 + b2n f2 + b2n f3) i0 + vUh k2 (b2n f1 + b2n f4 + b2n f7 + b2n f8) i2)
    (h12 : f4 = true → 7 ≤ vUh k1 (b2n f0 + b2n f4 + b2n f5 + b2n f6) i1 + vUh k2 (b2n f1 + b2n f4 + b2n f7 + b2n f8) i2)
    (h03 : f2 = true → 7 ≤ vUh k0 (b2n f0 + b2n f1 + b2n f2 + b2n f3) i0 + vUh k3 (b2n f2 + b2n f5 + b2n f7) i3)
    (h13 : f5 = true → 7 ≤ vUh k1 (b2n f0 + b2n f4 + b2n f5 + b2n f6) i1 + vUh k3 (b2n f2 + b2n f5 + b2n f7) i3)
    (h23 : f7 = true → 7 ≤ vUh k2 (b2n f1 + b2n f4 + b2n f7 + b2n f8) i2 + vUh k3 (b2n f2 + b2n f5 + b2n f7) i3)
    (h04 : f3 = true → 7 ≤ vUh k0 (b2n f0 + b2n f1 + b2n f2 + b2n f3) i0 + vUh k4 (b2n f3 + b2n f6 + b2n f8) i4)
    (h14 : f6 = true → 7 ≤ vUh k1 (b2n f0 + b2n f4 + b2n f5 + b2n f6) i1 + vUh k4 (b2n f3 + b2n f6 + b2n f8) i4)
    (h24 : f8 = true → 7 ≤ vUh k2 (b2n f1 + b2n f4 + b2n f7 + b2n f8) i2 + vUh k4 (b2n f3 + b2n f6 + b2n f8) i4)
    (hrna34 : csz3 = 1 → vRna k3 (b2n f2 + b2n f5 + b2n f7) i3 + vRna k4 (b2n f3 + b2n f6 + b2n f8) i4 ≤ 6)
    (hbounds :
      let e0 := b2n f0 + b2n f1 + b2n f2 + b2n f3; let e1 := b2n f0 + b2n f4 + b2n f5 + b2n f6
      let e2 := b2n f1 + b2n f4 + b2n f7 + b2n f8; let e3 := b2n f2 + b2n f5 + b2n f7; let e4 := b2n f3 + b2n f6 + b2n f8
      let p0 := vP k0 e0 i0; let r0 := vR k0 e0 i0; let pd0 := vPd k0 e0 i0; let ru0 := vRu k0 e0 i0
      let p1 := vP k1 e1 i1; let r1 := vR k1 e1 i1; let pd1 := vPd k1 e1 i1; let ru1 := vRu k1 e1 i1
      let p2 := vP k2 e2 i2; let r2 := vR k2 e2 i2; let pd2 := vPd k2 e2 i2; let ru2 := vRu k2 e2 i2
      let p3 := vP k3 e3 i3; let r3 := vR k3 e3 i3; let pd3 := vPd k3 e3 i3; let ru3 := vRu k3 e3 i3
      let p4 := vP k4 e4 i4; let r4 := vR k4 e4 i4; let pd4 := vPd k4 e4 i4; let ru4 := vRu k4 e4 i4
      let nw0 := r0 - e0; let nw1 := r1 - e1; let nw2 := r2 - e2; let nw3 := r3 - e3; let nw4 := r4 - e4
      let m0 := minN nY5 nw0; let m1 := minN nY5 nw1; let m2v := minN nY5 nw2; let m3 := minN nY5 nw3; let m4 := minN nY5 nw4
      let g0 := 6 + p0 + 2 * m0 - nw0; let g1 := 6 + p1 + 2 * m1 - nw1; let g2 := 6 + p2 + 2 * m2v - nw2
      let g3 := 6 + p3 + 2 * m3 - nw3; let g4 := 6 + p4 + 2 * m4 - nw4
      let C := tblC maxCszF c2Base eAY
      8 * nY5 + 2 * eAY ≤ 57 ∧ 16 * nY5 + 2 * eAY ≤ C + 17 ∧ 32 * nY5 ≤ C + 77 ∧
      g0 ≤ 16 ∧ g1 ≤ 16 ∧ g2 ≤ 16 ∧ g3 ≤ 16 ∧ g4 ≤ 16 ∧
      (pd0 - 2 * m0) + (pd1 - 2 * m1) + (pd2 - 2 * m2v) + (pd3 - 2 * m3) + (pd4 - 2 * m4) ≤ 57 - 8 * nY5 - 2 * eAY ∧
      (ru0 - 2 * m0) + (ru1 - 2 * m1) + (ru2 - 2 * m2v) + (ru3 - 2 * m3) + (ru4 - 2 * m4) ≤ ruLim - 8 * nY5 ∧
      30 + 8 * nY5 + t2m + exCov - 2 * eAY ≤ g0 + g1 + g2 + g3 + g4 ∧
      4 * nY5 - minN nY5 2 * (6 - nY5) ≤ m0 + m1 + m2v + m3 + m4 ∧
      (pd0 + 22 - p0 - 5 * m0) + (pd1 + 22 - p1 - 5 * m1) + (pd2 + 22 - p2 - 5 * m2v) + (pd3 + 22 - p3 - 5 * m3) + (pd4 + 22 - p4 - 5 * m4) ≤ 167 - 24 * nY5 ∧
      (pd0 + 20 - 4 * m0 - 4 * p0) + (pd1 + 20 - 4 * m1 - 4 * p1) + (pd2 + 20 - 4 * m2v - 4 * p2) + (pd3 + 20 - 4 * m3 - 4 * p3) + (pd4 + 20 - 4 * m4 - 4 * p4) ≤ C + 17 - 16 * nY5 - 2 * eAY ∧
      (pd0 + 32 - 7 * m0 - 5 * p0) + (pd1 + 32 - 7 * m1 - 5 * p1) + (pd2 + 32 - 7 * m2v - 5 * p2) + (pd3 + 32 - 7 * m3 - 5 * p3) + (pd4 + 32 - 7 * m4 - 5 * p4) ≤ C + 77 - 32 * nY5)
    (hone :
      let e0 := b2n f0 + b2n f1 + b2n f2 + b2n f3; let e1 := b2n f0 + b2n f4 + b2n f5 + b2n f6
      let e2 := b2n f1 + b2n f4 + b2n f7 + b2n f8; let e3 := b2n f2 + b2n f5 + b2n f7; let e4 := b2n f3 + b2n f6 + b2n f8
      checkLeafOne m2 csz3 (b2n f0 + 2 * b2n f1 + 4 * b2n f2 + 8 * b2n f3 + 16 * b2n f4 + 32 * b2n f5 + 64 * b2n f6 + 128 * b2n f7 + 256 * b2n f8)
        b2 nY5 eAY (vP k0 e0 i0) (vP k1 e1 i1) (vP k2 e2 i2) (vP k3 e3 i3) (vP k4 e4 i4)
        (vR k0 e0 i0) (vR k1 e1 i1) (vR k2 e2 i2) (vR k3 e3 i3) (vR k4 e4 i4) = true) :
    checkEwO1 m2 csz3 b2 t2m c2Base exCov ruLim maxCszF k0 k1 k2 k3 k4 nY5 eayLo eayHi f0 f1 f2 f3 f4 f5 f6 f7 f8 = true := by
  rcases hbounds with ⟨h8n, h16n, h32n, hg0_16, hg1_16, hg2_16, hg3_16, hg4_16,
    hAtot, hBtot, hGtot, hMtot, hQtot, hTtot, hUtot⟩
  rcases vs_bound hVs hk0 hnY5 he04 hi0 with ⟨hA0, hB0, hG0, hM0, hQ0, hT0, hU0, hV10, hV20, hV30, hV40, hV50⟩
  rcases vs_bound hVs hk1 hnY5 he14 hi1 with ⟨hA1, hB1, hG1, hM1, hQ1, hT1, hU1, hV11, hV21, hV31, hV41, hV51⟩
  rcases vs_bound hVs hk2 hnY5 he24 hi2 with ⟨hA2, hB2, hG2, hM2, hQ2, hT2, hU2, hV12, hV22, hV32, hV42, hV52⟩
  rcases vs_bound hVs hk3 hnY5 he34 hi3 with ⟨hA3, hB3, hG3, hM3, hQ3, hT3, hU3, hV13, hV23, hV33, hV43, hV53⟩
  rcases vs_bound hVs hk4 hnY5 he44 hi4 with ⟨hA4, hB4, hG4, hM4, hQ4, hT4, hU4, hV14, hV24, hV34, hV44, hV54⟩
  have hA := sum5_le_parts hA0 hA1 hA2 hA3 hA4 hAtot
  have hB := sum5_le_parts hB0 hB1 hB2 hB3 hB4 hBtot
  have hG := sum5_ge_parts hG0 hG1 hG2 hG3 hG4 hGtot
  have hM := sum5_ge_parts hM0 hM1 hM2 hM3 hM4 hMtot
  have hQ := sum5_le_parts hQ0 hQ1 hQ2 hQ3 hQ4 hQtot
  have hT := sum5_le_parts hT0 hT1 hT2 hT3 hT4 hTtot
  have hU := sum5_le_parts hU0 hU1 hU2 hU3 hU4 hUtot
  have hV1 := sum5_le_parts hV10 hV11 hV12 hV13 hV14 (v1_sum5 hAtot hTtot)
  have hV2 := sum5_le_parts hV20 hV21 hV22 hV23 hV24 (v2_sum5 hBtot hTtot)
  have hV3 := sum5_le_parts hV30 hV31 hV32 hV33 hV34 (v2_sum5 hBtot hUtot)
  have hV4 := sum5_le_parts hV40 hV41 hV42 hV43 hV44 (v4_sum5 hg0_16 hg1_16 hg2_16 hg3_16 hg4_16 hAtot hBtot hGtot hTtot)
  have hV5 := sum5_le_parts hV50 hV51 hV52 hV53 hV54 (v5_sum5 hg0_16 hg1_16 hg2_16 hg3_16 hg4_16 hBtot hGtot hTtot)
  unfold checkEwO1
  extract_lets
  refine if_bool_false_eq_true_of (guard3_false hB.1 hM.1 hQ.1) ?_
  extract_lets
  refine anyRangeF_eq_true heAY.1 heAY.2 ?_
  beta_reduce
  refine if_bool_false_eq_true_of (blt_false_of_le h8n) ?_
  extract_lets
  refine if_bool_false_eq_true_of (or2_false (blt_false_of_le h16n) (blt_false_of_le h32n)) ?_
  extract_lets
  refine if_bool_false_eq_true_of (guard9_false hA.1 hG.1 hT.1 hU.1 hV1.1 hV2.1 hV3.1 hV4.1 hV5.1) ?_
  refine anyUp_eq_true (Nat.zero_le i0) (by rw [Nat.zero_add]; exact hi0) ?_
  beta_reduce
  extract_lets
  refine if_bool_false_eq_true_of (guard12_false hA.2.1 hB.2.1 hG.2.1 hM.2.1 hQ.2.1 hT.2.1 hU.2.1 hV1.2.1 hV2.2.1 hV3.2.1 hV4.2.1 hV5.2.1) ?_
  extract_lets
  refine anyUp_eq_true (Nat.zero_le i1) (by rw [Nat.zero_add]; exact hi1) ?_
  beta_reduce
  extract_lets
  refine if_bool_false_eq_true_of (edge_blt_false h01) ?_
  extract_lets
  refine if_bool_false_eq_true_of (guard12_false hA.2.2.1 hB.2.2.1 hG.2.2.1 hM.2.2.1 hQ.2.2.1 hT.2.2.1 hU.2.2.1 hV1.2.2.1 hV2.2.2.1 hV3.2.2.1 hV4.2.2.1 hV5.2.2.1) ?_
  refine anyUp_eq_true (Nat.zero_le i2) (by rw [Nat.zero_add]; exact hi2) ?_
  beta_reduce
  extract_lets
  refine if_bool_false_eq_true_of (or2_false (edge_blt_false h02) (edge_blt_false h12)) ?_
  extract_lets
  refine if_bool_false_eq_true_of (guard12_false hA.2.2.2.1 hB.2.2.2.1 hG.2.2.2.1 hM.2.2.2.1 hQ.2.2.2.1 hT.2.2.2.1 hU.2.2.2.1 hV1.2.2.2.1 hV2.2.2.2.1 hV3.2.2.2.1 hV4.2.2.2.1 hV5.2.2.2.1) ?_
  refine anyUp_eq_true (Nat.zero_le i3) (by rw [Nat.zero_add]; exact hi3) ?_
  beta_reduce
  extract_lets
  refine if_bool_false_eq_true_of (or3_false (edge_blt_false h03) (edge_blt_false h13) (edge_blt_false h23)) ?_
  extract_lets
  refine if_bool_false_eq_true_of (guard12_false hA.2.2.2.2.1 hB.2.2.2.2.1 hG.2.2.2.2.1 hM.2.2.2.2.1 hQ.2.2.2.2.1 hT.2.2.2.2.1 hU.2.2.2.2.1 hV1.2.2.2.2.1 hV2.2.2.2.2.1 hV3.2.2.2.2.1 hV4.2.2.2.2.1 hV5.2.2.2.2.1) ?_
  extract_lets
  refine anyUp_eq_true (Nat.zero_le i4) (by rw [Nat.zero_add]; exact hi4) ?_
  beta_reduce
  have hcrna : ((csz3 == 1) && Nat.blt 6 (vRna k3 (b2n f2 + b2n f5 + b2n f7) i3 + vRna k4 (b2n f3 + b2n f6 + b2n f8) i4)) = false := by
    cases hc : (csz3 == 1)
    · rfl
    · simp only [Bool.true_and]
      exact blt_false_of_le (hrna34 (beq_iff_eq.mp hc))
  refine if_bool_false_eq_true_of hcrna ?_
  extract_lets
  refine if_bool_false_eq_true_of (or3_false (edge_blt_false h04) (edge_blt_false h14) (edge_blt_false h24)) ?_
  extract_lets
  refine if_bool_false_eq_true_of (guard7_false hA.2.2.2.2.2 hB.2.2.2.2.2 hG.2.2.2.2.2 hM.2.2.2.2.2 hQ.2.2.2.2.2 hT.2.2.2.2.2 hU.2.2.2.2.2) ?_
  exact hone

private lemma v5_vert {p nw m pd ru : Nat}
    (hp : p ≤ 4) (hnw : nw + p ≤ 6) (hm : m ≤ nw) (hg : 2 * nw + p ≤ pd ∧ 2 * nw ≤ ru) :
    2 * m ≤ pd ∧ 2 * m ≤ ru ∧ nw ≤ 6 + p + 2 * m ∧ 6 + p + 2 * m - nw ≤ 16 ∧
    p + 5 * m ≤ pd + 22 ∧ 4 * m + 4 * p ≤ pd + 20 ∧ 7 * m + 5 * p ≤ pd + 32 := by omega

private lemma sub_sum5 {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Nat}
    (h0 : b0 ≤ a0) (h1 : b1 ≤ a1) (h2 : b2 ≤ a2) (h3 : b3 ≤ a3) (h4 : b4 ≤ a4) :
    (a0 - b0) + (a1 - b1) + (a2 - b2) + (a3 - b3) + (a4 - b4) =
    (a0 + a1 + a2 + a3 + a4) - (b0 + b1 + b2 + b3 + b4) := by omega

private lemma sub_sum5_2 {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 c0 c1 c2 c3 c4 : Nat}
    (h0 : b0 + c0 ≤ a0) (h1 : b1 + c1 ≤ a1) (h2 : b2 + c2 ≤ a2) (h3 : b3 + c3 ≤ a3) (h4 : b4 + c4 ≤ a4) :
    (a0 - b0 - c0) + (a1 - b1 - c1) + (a2 - b2 - c2) + (a3 - b3 - c3) + (a4 - b4 - c4) =
    (a0 + a1 + a2 + a3 + a4) - (b0 + b1 + b2 + b3 + b4) - (c0 + c1 + c2 + c3 + c4) := by
  have h := sub_sum5 h0 h1 h2 h3 h4
  simp only [Nat.sub_sub] at h ⊢
  rw [h]; congr 1; ring

private lemma sum5_le_of {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Nat}
    (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4) :
    a0 + a1 + a2 + a3 + a4 ≤ b0 + b1 + b2 + b3 + b4 := by omega

private lemma suba1_v5_core {nY5 eAY t2m exCov eRYCap spExtra C Spd Sru Sm Sp Snw : Nat}
    (hSm_pd : 2 * Sm ≤ Spd) (hSm_ru : 2 * Sm ≤ Sru) (hSnw_g : Snw ≤ 30 + Sp + 2 * Sm)
    (hSp_pd : Sp + 5 * Sm ≤ Spd + 110) (hSt_pd : 4 * Sm + 4 * Sp ≤ Spd + 100) (hSu_pd : 7 * Sm + 5 * Sp ≤ Spd + 160)
    (h2e : 2 * eAY ≤ spExtra)
    (h4n : 4 * nY5 + 3 * (4 * nY5 - Sm) ≤ spExtra + Sp)
    (heRY : 4 * nY5 - Sm ≤ eRYCap)
    (hcov : 2 * (4 * nY5 - Sm) + t2m + exCov + Snw ≤ Sp + 2 * eAY)
    (hsp : 15 + Spd + 2 * (4 * nY5 - Sm) + spExtra ≤ 72)
    (hru : 46 + Sru + 2 * (4 * nY5 - Sm) + exCov ≤ 100)
    (hC : 68 + (15 + Spd + 2 * (4 * nY5 - Sm) + spExtra) + 2 * (4 * nY5 - Sm) - 4 * Sp ≤ C) :
    8 * nY5 + 2 * eAY ≤ 57 ∧ 16 * nY5 + 2 * eAY ≤ C + 17 ∧ 32 * nY5 ≤ C + 77 ∧
    Spd - 2 * Sm ≤ 57 - 8 * nY5 - 2 * eAY ∧
    Sru - 2 * Sm ≤ (54 - exCov) - 8 * nY5 ∧
    30 + 8 * nY5 + t2m + exCov - 2 * eAY ≤ 30 + Sp + 2 * Sm - Snw ∧
    4 * nY5 - eRYCap ≤ Sm ∧
    Spd + 110 - Sp - 5 * Sm ≤ 167 - 24 * nY5 ∧
    Spd + 100 - 4 * Sm - 4 * Sp ≤ C + 17 - 16 * nY5 - 2 * eAY ∧
    Spd + 160 - 7 * Sm - 5 * Sp ≤ C + 77 - 32 * nY5 := by
  set e := 4 * nY5 - Sm
  have he : 4 * nY5 ≤ Sm + e := by omega
  have hC' : 83 + Spd + 4 * e + spExtra ≤ C + 4 * Sp := by omega
  have h1 : 8 * nY5 + 2 * eAY ≤ 57 := by linarith
  have h2 : 16 * nY5 + 2 * eAY ≤ C + 17 := by linarith
  have h3 : 32 * nY5 ≤ C + 77 := by linarith
  refine ⟨h1, h2, h3, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

set_option maxHeartbeats 800000 in
private lemma suba1_v5_arith {nY5 eAY t2m exCov eRYCap spExtra C
    p0 p1 p2 p3 p4 nw0 nw1 nw2 nw3 nw4 m0 m1 m2 m3 m4
    pd0 pd1 pd2 pd3 pd4 ru0 ru1 ru2 ru3 ru4 : Nat}
    (hp0 : p0 ≤ 4) (hp1 : p1 ≤ 4) (hp2 : p2 ≤ 4) (hp3 : p3 ≤ 4) (hp4 : p4 ≤ 4)
    (hnw0 : nw0 + p0 ≤ 6) (hnw1 : nw1 + p1 ≤ 6) (hnw2 : nw2 + p2 ≤ 6) (hnw3 : nw3 + p3 ≤ 6) (hnw4 : nw4 + p4 ≤ 6)
    (hm0 : m0 ≤ nw0) (hm1 : m1 ≤ nw1) (hm2 : m2 ≤ nw2) (hm3 : m3 ≤ nw3) (hm4 : m4 ≤ nw4)
    (hg0 : 2 * nw0 + p0 ≤ pd0 ∧ 2 * nw0 ≤ ru0) (hg1 : 2 * nw1 + p1 ≤ pd1 ∧ 2 * nw1 ≤ ru1)
    (hg2 : 2 * nw2 + p2 ≤ pd2 ∧ 2 * nw2 ≤ ru2) (hg3 : 2 * nw3 + p3 ≤ pd3 ∧ 2 * nw3 ≤ ru3)
    (hg4 : 2 * nw4 + p4 ≤ pd4 ∧ 2 * nw4 ≤ ru4)
    (h2e : 2 * eAY ≤ spExtra)
    (h4n : 4 * nY5 + 3 * (4 * nY5 - (m0 + m1 + m2 + m3 + m4)) ≤ spExtra + (p0 + p1 + p2 + p3 + p4))
    (heRY : 4 * nY5 - (m0 + m1 + m2 + m3 + m4) ≤ eRYCap)
    (hcov : 2 * (4 * nY5 - (m0 + m1 + m2 + m3 + m4)) + t2m + exCov +
      (nw0 + nw1 + nw2 + nw3 + nw4) ≤ (p0 + p1 + p2 + p3 + p4) + 2 * eAY)
    (hsp : 15 + (pd0 + pd1 + pd2 + pd3 + pd4) +
      2 * (4 * nY5 - (m0 + m1 + m2 + m3 + m4)) + spExtra ≤ 72)
    (hru : 46 + (ru0 + ru1 + ru2 + ru3 + ru4) +
      2 * (4 * nY5 - (m0 + m1 + m2 + m3 + m4)) + exCov ≤ 100)
    (hC : 68 + (15 + (pd0 + pd1 + pd2 + pd3 + pd4) + 2 * (4 * nY5 - (m0 + m1 + m2 + m3 + m4)) + spExtra) +
      2 * (4 * nY5 - (m0 + m1 + m2 + m3 + m4)) - 4 * (p0 + p1 + p2 + p3 + p4) ≤ C) :
    8 * nY5 + 2 * eAY ≤ 57 ∧ 16 * nY5 + 2 * eAY ≤ C + 17 ∧ 32 * nY5 ≤ C + 77 ∧
    6 + p0 + 2 * m0 - nw0 ≤ 16 ∧ 6 + p1 + 2 * m1 - nw1 ≤ 16 ∧ 6 + p2 + 2 * m2 - nw2 ≤ 16 ∧
    6 + p3 + 2 * m3 - nw3 ≤ 16 ∧ 6 + p4 + 2 * m4 - nw4 ≤ 16 ∧
    (pd0 - 2 * m0) + (pd1 - 2 * m1) + (pd2 - 2 * m2) + (pd3 - 2 * m3) + (pd4 - 2 * m4) ≤ 57 - 8 * nY5 - 2 * eAY ∧
    (ru0 - 2 * m0) + (ru1 - 2 * m1) + (ru2 - 2 * m2) + (ru3 - 2 * m3) + (ru4 - 2 * m4) ≤ (54 - exCov) - 8 * nY5 ∧
    30 + 8 * nY5 + t2m + exCov - 2 * eAY ≤
      (6 + p0 + 2 * m0 - nw0) + (6 + p1 + 2 * m1 - nw1) + (6 + p2 + 2 * m2 - nw2) + (6 + p3 + 2 * m3 - nw3) + (6 + p4 + 2 * m4 - nw4) ∧
    4 * nY5 - eRYCap ≤ m0 + m1 + m2 + m3 + m4 ∧
    (pd0 + 22 - p0 - 5 * m0) + (pd1 + 22 - p1 - 5 * m1) + (pd2 + 22 - p2 - 5 * m2) + (pd3 + 22 - p3 - 5 * m3) + (pd4 + 22 - p4 - 5 * m4) ≤ 167 - 24 * nY5 ∧
    (pd0 + 20 - 4 * m0 - 4 * p0) + (pd1 + 20 - 4 * m1 - 4 * p1) + (pd2 + 20 - 4 * m2 - 4 * p2) + (pd3 + 20 - 4 * m3 - 4 * p3) + (pd4 + 20 - 4 * m4 - 4 * p4) ≤ C + 17 - 16 * nY5 - 2 * eAY ∧
    (pd0 + 32 - 7 * m0 - 5 * p0) + (pd1 + 32 - 7 * m1 - 5 * p1) + (pd2 + 32 - 7 * m2 - 5 * p2) + (pd3 + 32 - 7 * m3 - 5 * p3) + (pd4 + 32 - 7 * m4 - 5 * p4) ≤ C + 77 - 32 * nY5 := by
  obtain ⟨hpd0, hru0, hgn0, hg0_16, hq0, ht0, hu0⟩ := v5_vert hp0 hnw0 hm0 hg0
  obtain ⟨hpd1, hru1, hgn1, hg1_16, hq1, ht1, hu1⟩ := v5_vert hp1 hnw1 hm1 hg1
  obtain ⟨hpd2, hru2, hgn2, hg2_16, hq2, ht2, hu2⟩ := v5_vert hp2 hnw2 hm2 hg2
  obtain ⟨hpd3, hru3, hgn3, hg3_16, hq3, ht3, hu3⟩ := v5_vert hp3 hnw3 hm3 hg3
  obtain ⟨hpd4, hru4, hgn4, hg4_16, hq4, ht4, hu4⟩ := v5_vert hp4 hnw4 hm4 hg4
  have hSm_pd : 2 * (m0 + m1 + m2 + m3 + m4) ≤ pd0 + pd1 + pd2 + pd3 + pd4 := by
    have h := sum5_le_of hpd0 hpd1 hpd2 hpd3 hpd4; clear * - h; omega
  have hSm_ru : 2 * (m0 + m1 + m2 + m3 + m4) ≤ ru0 + ru1 + ru2 + ru3 + ru4 := by
    have h := sum5_le_of hru0 hru1 hru2 hru3 hru4; clear * - h; omega
  have hSnw_g : nw0 + nw1 + nw2 + nw3 + nw4 ≤ 30 + (p0 + p1 + p2 + p3 + p4) + 2 * (m0 + m1 + m2 + m3 + m4) := by
    have h := sum5_le_of hgn0 hgn1 hgn2 hgn3 hgn4; clear * - h; omega
  have hSp_pd : (p0 + p1 + p2 + p3 + p4) + 5 * (m0 + m1 + m2 + m3 + m4) ≤ (pd0 + pd1 + pd2 + pd3 + pd4) + 110 := by
    have h := sum5_le_of hq0 hq1 hq2 hq3 hq4; clear * - h; omega
  have hSt_pd : 4 * (m0 + m1 + m2 + m3 + m4) + 4 * (p0 + p1 + p2 + p3 + p4) ≤ (pd0 + pd1 + pd2 + pd3 + pd4) + 100 := by
    have h := sum5_le_of ht0 ht1 ht2 ht3 ht4; clear * - h; omega
  have hSu_pd : 7 * (m0 + m1 + m2 + m3 + m4) + 5 * (p0 + p1 + p2 + p3 + p4) ≤ (pd0 + pd1 + pd2 + pd3 + pd4) + 160 := by
    have h := sum5_le_of hu0 hu1 hu2 hu3 hu4; clear * - h; omega
  obtain ⟨hc1, hc2, hc3, hcA, hcB, hcG, hcM, hcQ, hcT, hcU⟩ :=
    suba1_v5_core hSm_pd hSm_ru hSnw_g hSp_pd hSt_pd hSu_pd h2e h4n heRY hcov hsp hru hC
  refine ⟨hc1, hc2, hc3, hg0_16, hg1_16, hg2_16, hg3_16, hg4_16, ?_, ?_, ?_, hcM, ?_, ?_, ?_⟩
  · rw [sub_sum5 hpd0 hpd1 hpd2 hpd3 hpd4, show 2 * m0 + 2 * m1 + 2 * m2 + 2 * m3 + 2 * m4 = 2 * (m0 + m1 + m2 + m3 + m4) by ring]; exact hcA
  · rw [sub_sum5 hru0 hru1 hru2 hru3 hru4, show 2 * m0 + 2 * m1 + 2 * m2 + 2 * m3 + 2 * m4 = 2 * (m0 + m1 + m2 + m3 + m4) by ring]; exact hcB
  · rw [sub_sum5 hgn0 hgn1 hgn2 hgn3 hgn4, show (6 + p0 + 2 * m0) + (6 + p1 + 2 * m1) + (6 + p2 + 2 * m2) + (6 + p3 + 2 * m3) + (6 + p4 + 2 * m4) = 30 + (p0 + p1 + p2 + p3 + p4) + 2 * (m0 + m1 + m2 + m3 + m4) by ring]; exact hcG
  · rw [sub_sum5_2 hq0 hq1 hq2 hq3 hq4, show (pd0 + 22) + (pd1 + 22) + (pd2 + 22) + (pd3 + 22) + (pd4 + 22) = (pd0 + pd1 + pd2 + pd3 + pd4) + 110 by ring, show 5 * m0 + 5 * m1 + 5 * m2 + 5 * m3 + 5 * m4 = 5 * (m0 + m1 + m2 + m3 + m4) by ring]; exact hcQ
  · rw [sub_sum5_2 ht0 ht1 ht2 ht3 ht4, show (pd0 + 20) + (pd1 + 20) + (pd2 + 20) + (pd3 + 20) + (pd4 + 20) = (pd0 + pd1 + pd2 + pd3 + pd4) + 100 by ring, show 4 * m0 + 4 * m1 + 4 * m2 + 4 * m3 + 4 * m4 = 4 * (m0 + m1 + m2 + m3 + m4) by ring, show 4 * p0 + 4 * p1 + 4 * p2 + 4 * p3 + 4 * p4 = 4 * (p0 + p1 + p2 + p3 + p4) by ring]; exact hcT
  · rw [sub_sum5_2 hu0 hu1 hu2 hu3 hu4, show (pd0 + 32) + (pd1 + 32) + (pd2 + 32) + (pd3 + 32) + (pd4 + 32) = (pd0 + pd1 + pd2 + pd3 + pd4) + 160 by ring, show 7 * m0 + 7 * m1 + 7 * m2 + 7 * m3 + 7 * m4 = 7 * (m0 + m1 + m2 + m3 + m4) by ring, show 5 * p0 + 5 * p1 + 5 * p2 + 5 * p3 + 5 * p4 = 5 * (p0 + p1 + p2 + p3 + p4) by ring]; exact hcU

private lemma validW_nw_p {tdw buPop mf0 ew ba uCap p r : Nat}
    (hv : validW tdw buPop mf0 ew ba uCap p r = true) : (r - ew) + p ≤ 6 := by
  unfold validW at hv; dsimp only at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  exact hv.1.1.2

private lemma degW_le4 (ew v : Nat) : degW ew v ≤ 4 := by
  have hb (b : Bool) : b2n b ≤ 1 := by cases b <;> decide
  have := hb (bit ew 0); have := hb (bit ew 1); have := hb (bit ew 2); have := hb (bit ew 3)
  have := hb (bit ew 4); have := hb (bit ew 5); have := hb (bit ew 6); have := hb (bit ew 7)
  have := hb (bit ew 8); have := hb (bit ew 9)
  match v with
  | 0 | 1 | 2 | 3 | _ + 4 => simp only [degW]; omega

private lemma mR_le_10 (csz3 sp : Nat) :
    (if csz3 == 1 then min (min 13 ((126 - sp) / 6) - 2) 10 else min (min 13 ((126 - sp) / 6) - 3) 11) ≤ 10 := by
  split_ifs <;> omega

private lemma sp_le_of_mR (csz3 sp : Nat)
    (h5 : 5 ≤ if csz3 == 1 then min (min 13 ((126 - sp) / 6) - 2) 10 else min (min 13 ((126 - sp) / 6) - 3) 11) :
    sp ≤ 126 - 6 * ((if csz3 == 1 then min (min 13 ((126 - sp) / 6) - 2) 10 else min (min 13 ((126 - sp) / 6) - 3) 11) + (if csz3 == 1 then 2 else 3)) := by
  split_ifs at h5 ⊢ <;> omega

private lemma le_spExtra (P eAY nY5 eRY : Nat) :
    2 * eAY ≤ max (P + 2 * eAY) (4 * nY5 + 4 * ((eRY + 1) / 2) + eRY) - P ∧
    4 * nY5 + 3 * eRY ≤ (max (P + 2 * eAY) (4 * nY5 + 4 * ((eRY + 1) / 2) + eRY) - P) + P := by omega

private lemma checkM2_sound (hT2 : Tbl2) (hT3 : Tbl3) {m2 csz3 ew b2 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 : Nat}
    (hm2 : m2 = 0 ∨ m2 = 1 ∨ m2 = 2 ∨ m2 = 3 ∨ m2 = 8 ∨ m2 = 9 ∨ m2 = 10 ∨ m2 = 11)
    (hcsz3 : 1 ≤ csz3 ∧ csz3 ≤ 2) (hew : ew ≤ 511) (hb2 : b2 ≤ 1)
    (hdisj : disj10 ew (maskForb m2) = true)
    (hp0 : p0 ≤ 3) (hp1 : p1 ≤ 3) (hp2 : p2 ≤ 3)
    (hp3 : p3 ≤ (if csz3 == 1 then 0 else 4)) (hp4 : p4 ≤ (if csz3 == 1 then 0 else 4))
    (hr0 : max (degW ew 0) (if 0 < p0 then 5 else 0) ≤ r0 ∧ r0 ≤ 6)
    (hr1 : max (degW ew 1) (if 0 < p1 then 5 else 0) ≤ r1 ∧ r1 ≤ 6)
    (hr2 : max (degW ew 2) (if 0 < p2 then 5 else 0) ≤ r2 ∧ r2 ≤ 6)
    (hr3 : max (degW ew 3) (if 0 < p3 then 5 else 0) ≤ r3 ∧ r3 ≤ 6)
    (hr4 : max (degW ew 4) (if 0 < p4 then 5 else 0) ≤ r4 ∧ r4 ≤ 6)
    (hv0 : validW (b2n (bit m2 0)) (b2n (bit m2 0)) (1 + p0) (degW ew 0) 1 6 p0 r0 = true)
    (hv1 : validW (b2n (bit m2 1)) (b2n (bit m2 1)) (1 + p1) (degW ew 1) 1 6 p1 r1 = true)
    (hv2 : validW 0 1 (if b2 == 0 then 3 else 0) (degW ew 2) 1 7 p2 r2 = true)
    (hv3 : validW (if csz3 == 1 then 3 else 1 + b2n (bit m2 3)) (1 + b2n (bit m2 3)) 0 (degW ew 3) 0 7 p3 r3 = true)
    (hv4 : validW (if csz3 == 1 then 3 else 1) 1 0 (degW ew 4) 0 7 p4 r4 = true)
    (he01 : bit ew 0 = true → 7 ≤ uHiW (b2n (bit m2 0)) 6 r0 + uHiW (b2n (bit m2 1)) 6 r1)
    (he02 : bit ew 1 = true → 7 ≤ uHiW (b2n (bit m2 0)) 6 r0 + uHiW 0 7 r2)
    (he12 : bit ew 4 = true → 7 ≤ uHiW (b2n (bit m2 1)) 6 r1 + uHiW 0 7 r2)
    (he03 : bit ew 2 = true → 7 ≤ uHiW (b2n (bit m2 0)) 6 r0 + uHiW (if csz3 == 1 then 3 else 1 + b2n (bit m2 3)) 7 r3)
    (he13 : bit ew 5 = true → 7 ≤ uHiW (b2n (bit m2 1)) 6 r1 + uHiW (if csz3 == 1 then 3 else 1 + b2n (bit m2 3)) 7 r3)
    (he23 : bit ew 7 = true → 7 ≤ uHiW 0 7 r2 + uHiW (if csz3 == 1 then 3 else 1 + b2n (bit m2 3)) 7 r3)
    (he04 : bit ew 3 = true → 7 ≤ uHiW (b2n (bit m2 0)) 6 r0 + uHiW (if csz3 == 1 then 3 else 1) 7 r4)
    (he14 : bit ew 6 = true → 7 ≤ uHiW (b2n (bit m2 1)) 6 r1 + uHiW (if csz3 == 1 then 3 else 1) 7 r4)
    (he24 : bit ew 8 = true → 7 ≤ uHiW 0 7 r2 + uHiW (if csz3 == 1 then 3 else 1) 7 r4)
    (hleaf : checkLeaf m2 csz3 ew b2 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 = true) :
    checkM2FastO1 m2 = true := by
  obtain ⟨nY5, eAY, hmem, hguard1, hrna34, heRY_le, hcov, hsp, hru_tot, hmR5, hdp5, hone⟩ := checkLeaf_extract hleaf
  obtain ⟨hnY5_cases, heAY_lo, heAY_hi, heAY_12⟩ := nyEay_bounds hmem
  have hnY5_6 : nY5 ≤ 6 := by rcases hnY5_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hc2B_cases : c2 (3 - pop5 m2) = 0 ∨ c2 (3 - pop5 m2) = 1 ∨ c2 (3 - pop5 m2) = 3 := by
    rcases hm2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hew_bits := ew_eq_bits hew
  have hbm9 := bit_mask9 (bit ew 0) (bit ew 1) (bit ew 2) (bit ew 3) (bit ew 4) (bit ew 5) (bit ew 6) (bit ew 7) (bit ew 8)
  dsimp only at hbm9; rw [hew_bits] at hbm9
  have hde0 : degW ew 0 = b2n (bit ew 0) + b2n (bit ew 1) + b2n (bit ew 2) + b2n (bit ew 3) := hbm9.2.1
  have hde1 : degW ew 1 = b2n (bit ew 0) + b2n (bit ew 4) + b2n (bit ew 5) + b2n (bit ew 6) := hbm9.2.2.1
  have hde2 : degW ew 2 = b2n (bit ew 1) + b2n (bit ew 4) + b2n (bit ew 7) + b2n (bit ew 8) := hbm9.2.2.2.1
  have hde3 : degW ew 3 = b2n (bit ew 2) + b2n (bit ew 5) + b2n (bit ew 7) := hbm9.2.2.2.2.1
  have hde4 : degW ew 4 = b2n (bit ew 3) + b2n (bit ew 6) + b2n (bit ew 8) := hbm9.2.2.2.2.2.1
  let k0 := b2n (bit m2 0)
  let k1 := b2n (bit m2 1)
  let k2 := if b2 == 0 then 2 else 3
  let k3 := if csz3 == 1 then (if 1 + b2n (bit m2 3) == 1 then 4 else 5) else (if 1 + b2n (bit m2 3) == 1 then 6 else 7)
  let k4 := if csz3 == 1 then 4 else 6
  have hk0_lt : k0 < 8 := by dsimp only [k0]; cases bit m2 0 <;> decide
  have hk1_lt : k1 < 8 := by dsimp only [k1]; cases bit m2 1 <;> decide
  have hk2_lt : k2 < 8 := by dsimp only [k2]; split_ifs <;> decide
  have hk3_lt : k3 < 8 := by dsimp only [k3]; split_ifs <;> decide
  have hk4_lt : k4 < 8 := by dsimp only [k4]; split_ifs <;> decide
  have hc12 : csz3 = 1 ∨ csz3 = 2 := by clear * - hcsz3; omega
  have hb01 : b2 = 0 ∨ b2 = 1 := by clear * - hb2; omega
  have hex0 : ∃ i, i < vLen k0 (degW ew 0) ∧ vP k0 (degW ew 0) i = p0 ∧ vR k0 (degW ew 0) i = r0 ∧
      vPd k0 (degW ew 0) i = pdTotW (b2n (bit m2 0)) (1 + p0) (degW ew 0) 1 p0 r0 ∧
      vRu k0 (degW ew 0) i = ruTotW (b2n (bit m2 0)) (1 + p0) (degW ew 0) p0 r0 ∧
      vUh k0 (degW ew 0) i = uHiW (b2n (bit m2 0)) 6 r0 := by
    dsimp only [k0]; cases hb : bit m2 0
    · rw [hb] at hv0; obtain ⟨i, h1, h2, h3, h4, h5, h6, _⟩ := vTable_complete hT2.2.2 (k := 0) (by decide) (degW_le4 ew 0) hp0 hr0.1 hr0.2 hv0; exact ⟨i, h1, h2, h3, h4, h5, h6⟩
    · rw [hb] at hv0; obtain ⟨i, h1, h2, h3, h4, h5, h6, _⟩ := vTable_complete hT2.2.2 (k := 1) (by decide) (degW_le4 ew 0) hp0 hr0.1 hr0.2 hv0; exact ⟨i, h1, h2, h3, h4, h5, h6⟩
  have hex1 : ∃ i, i < vLen k1 (degW ew 1) ∧ vP k1 (degW ew 1) i = p1 ∧ vR k1 (degW ew 1) i = r1 ∧
      vPd k1 (degW ew 1) i = pdTotW (b2n (bit m2 1)) (1 + p1) (degW ew 1) 1 p1 r1 ∧
      vRu k1 (degW ew 1) i = ruTotW (b2n (bit m2 1)) (1 + p1) (degW ew 1) p1 r1 ∧
      vUh k1 (degW ew 1) i = uHiW (b2n (bit m2 1)) 6 r1 := by
    dsimp only [k1]; cases hb : bit m2 1
    · rw [hb] at hv1; obtain ⟨i, h1, h2, h3, h4, h5, h6, _⟩ := vTable_complete hT2.2.2 (k := 0) (by decide) (degW_le4 ew 1) hp1 hr1.1 hr1.2 hv1; exact ⟨i, h1, h2, h3, h4, h5, h6⟩
    · rw [hb] at hv1; obtain ⟨i, h1, h2, h3, h4, h5, h6, _⟩ := vTable_complete hT2.2.2 (k := 1) (by decide) (degW_le4 ew 1) hp1 hr1.1 hr1.2 hv1; exact ⟨i, h1, h2, h3, h4, h5, h6⟩
  have hex2 : ∃ i, i < vLen k2 (degW ew 2) ∧ vP k2 (degW ew 2) i = p2 ∧ vR k2 (degW ew 2) i = r2 ∧
      vPd k2 (degW ew 2) i = pdTotW 1 (if b2 == 0 then 3 else 0) (degW ew 2) 1 p2 r2 ∧
      vRu k2 (degW ew 2) i = ruTotW 1 (if b2 == 0 then 3 else 0) (degW ew 2) p2 r2 ∧
      vUh k2 (degW ew 2) i = uHiW 0 7 r2 := by
    dsimp only [k2]; rcases hb01 with rfl | rfl
    · obtain ⟨i, h1, h2, h3, h4, h5, h6, _⟩ := vTable_complete hT2.2.2 (k := 2) (by decide) (degW_le4 ew 2) hp2 hr2.1 hr2.2 hv2; exact ⟨i, h1, h2, h3, h4, h5, h6⟩
    · obtain ⟨i, h1, h2, h3, h4, h5, h6, _⟩ := vTable_complete hT2.2.2 (k := 3) (by decide) (degW_le4 ew 2) hp2 hr2.1 hr2.2 hv2; exact ⟨i, h1, h2, h3, h4, h5, h6⟩
  have hex3 : ∃ i, i < vLen k3 (degW ew 3) ∧ vP k3 (degW ew 3) i = p3 ∧ vR k3 (degW ew 3) i = r3 ∧
      vPd k3 (degW ew 3) i = pdTotW (1 + b2n (bit m2 3)) 0 (degW ew 3) 0 p3 r3 ∧
      vRu k3 (degW ew 3) i = ruTotW (1 + b2n (bit m2 3)) 0 (degW ew 3) p3 r3 ∧
      vUh k3 (degW ew 3) i = uHiW (if csz3 == 1 then 3 else 1 + b2n (bit m2 3)) 7 r3 ∧
      vRna k3 (degW ew 3) i = rnaW (1 + b2n (bit m2 3)) 0 0 p3 r3 := by
    dsimp only [k3]; rcases hc12 with rfl | rfl <;> cases hb : bit m2 3
    · rw [hb] at hv3; exact vTable_complete hT2.2.2 (k := 4) (by decide) (degW_le4 ew 3) hp3 hr3.1 hr3.2 hv3
    · rw [hb] at hv3; exact vTable_complete hT2.2.2 (k := 5) (by decide) (degW_le4 ew 3) hp3 hr3.1 hr3.2 hv3
    · rw [hb] at hv3; exact vTable_complete hT2.2.2 (k := 6) (by decide) (degW_le4 ew 3) hp3 hr3.1 hr3.2 hv3
    · rw [hb] at hv3; exact vTable_complete hT2.2.2 (k := 7) (by decide) (degW_le4 ew 3) hp3 hr3.1 hr3.2 hv3
  have hex4 : ∃ i, i < vLen k4 (degW ew 4) ∧ vP k4 (degW ew 4) i = p4 ∧ vR k4 (degW ew 4) i = r4 ∧
      vPd k4 (degW ew 4) i = pdTotW 1 0 (degW ew 4) 0 p4 r4 ∧
      vRu k4 (degW ew 4) i = ruTotW 1 0 (degW ew 4) p4 r4 ∧
      vUh k4 (degW ew 4) i = uHiW (if csz3 == 1 then 3 else 1) 7 r4 ∧
      vRna k4 (degW ew 4) i = rnaW 1 0 0 p4 r4 := by
    dsimp only [k4]; rcases hc12 with rfl | rfl
    · exact vTable_complete hT2.2.2 (k := 4) (by decide) (degW_le4 ew 4) hp4 hr4.1 hr4.2 hv4
    · exact vTable_complete hT2.2.2 (k := 6) (by decide) (degW_le4 ew 4) hp4 hr4.1 hr4.2 hv4
  obtain ⟨i0, hi0, hp0e, hr0e, hpd0e, hru0e, huh0e⟩ := hex0
  obtain ⟨i1, hi1, hp1e, hr1e, hpd1e, hru1e, huh1e⟩ := hex1
  obtain ⟨i2, hi2, hp2e, hr2e, hpd2e, hru2e, huh2e⟩ := hex2
  obtain ⟨i3, hi3, hp3e, hr3e, hpd3e, hru3e, huh3e, hrna3e⟩ := hex3
  obtain ⟨i4, hi4, hp4e, hr4e, hpd4e, hru4e, huh4e, hrna4e⟩ := hex4
  have hp3_4 : p3 ≤ 4 := le_trans hp3 (by rcases hc12 with rfl | rfl <;> decide)
  have hp4_4 : p4 ≤ 4 := le_trans hp4 (by rcases hc12 with rfl | rfl <;> decide)
  have hP17 : p0 + p1 + p2 + p3 + p4 ≤ 17 := by clear * - hp0 hp1 hp2 hp3_4 hp4_4; omega
  let eRYv := 4 * nY5 - (min nY5 (r0 - degW ew 0) + min nY5 (r1 - degW ew 1) + min nY5 (r2 - degW ew 2) + min nY5 (r3 - degW ew 3) + min nY5 (r4 - degW ew 4))
  let spExtra := max (p0 + p1 + p2 + p3 + p4 + 2 * eAY) (4 * nY5 + 4 * ((eRYv + 1) / 2) + eRYv) - (p0 + p1 + p2 + p3 + p4)
  let spv := 15 + (pdTotW (b2n (bit m2 0)) (1 + p0) (degW ew 0) 1 p0 r0 + pdTotW (b2n (bit m2 1)) (1 + p1) (degW ew 1) 1 p1 r1 +
      pdTotW 1 (if b2 == 0 then 3 else 0) (degW ew 2) 1 p2 r2 + pdTotW (1 + b2n (bit m2 3)) 0 (degW ew 3) 0 p3 r3 + pdTotW 1 0 (degW ew 4) 0 p4 r4) +
      2 * eRYv + spExtra
  have hC_bound : 68 + spv + 2 * eRYv - 4 * (p0 + p1 + p2 + p3 + p4) ≤ tblC (if csz3 == 1 then 2 else 3) (c2 (3 - pop5 m2)) eAY := by
    have hmc : (if csz3 == 1 then 2 else 3) = 2 ∨ (if csz3 == 1 then 2 else 3) = 3 := by rcases hc12 with rfl | rfl <;> decide
    have heRY12 : eRYv ≤ 12 := le_trans heRY_le (by rcases hnY5_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    exact tblC_le hT2.2.1 hT3.2.1 hmc hc2B_cases heAY_12 heRY12 hP17 ⟨hmR5, mR_le_10 csz3 spv⟩ hsp (sp_le_of_mR csz3 spv hmR5) hdp5
  obtain ⟨h2e, h4n⟩ := le_spExtra (p0 + p1 + p2 + p3 + p4) eAY nY5 eRYv
  have hge0 := pd_ru_ge_2nw (b2n (bit m2 0)) (1 + p0) (degW ew 0) 1 p0 r0 (le_trans (le_max_left _ _) hr0.1)
  have hge1 := pd_ru_ge_2nw (b2n (bit m2 1)) (1 + p1) (degW ew 1) 1 p1 r1 (le_trans (le_max_left _ _) hr1.1)
  have hge2 := pd_ru_ge_2nw 1 (if b2 == 0 then 3 else 0) (degW ew 2) 1 p2 r2 (le_trans (le_max_left _ _) hr2.1)
  have hge3 := pd_ru_ge_2nw (1 + b2n (bit m2 3)) 0 (degW ew 3) 0 p3 r3 (le_trans (le_max_left _ _) hr3.1)
  have hge4 := pd_ru_ge_2nw 1 0 (degW ew 4) 0 p4 r4 (le_trans (le_max_left _ _) hr4.1)
  have harith := suba1_v5_arith (Nat.le_trans hp0 (by decide)) (Nat.le_trans hp1 (by decide)) (Nat.le_trans hp2 (by decide)) hp3_4 hp4_4
    (validW_nw_p hv0) (validW_nw_p hv1) (validW_nw_p hv2) (validW_nw_p hv3) (validW_nw_p hv4)
    (Nat.min_le_right _ _) (Nat.min_le_right _ _) (Nat.min_le_right _ _) (Nat.min_le_right _ _) (Nat.min_le_right _ _)
    hge0 hge1 hge2 hge3 hge4 h2e h4n heRY_le hcov hsp hru_tot hC_bound
  have hew_ok : checkEwO1 m2 csz3 b2 (3 - pop5 m2) (c2 (3 - pop5 m2)) (if b2 == 1 then 6 else 3 - pop5 m2)
      (54 - (if b2 == 1 then 6 else 3 - pop5 m2)) (if csz3 == 1 then 2 else 3)
      k0 k1 k2 k3 k4 nY5 (if nY5 == 0 then 0 else (nY5 + 1) / 2)
      (if nY5 == 0 then 0 else minN (c2 nY5) (2 * nY5))
      (bit ew 0) (bit ew 1) (bit ew 2) (bit ew 3) (bit ew 4) (bit ew 5) (bit ew 6) (bit ew 7) (bit ew 8) = true := by
    refine checkEwO1_eq_true hT3.2.2 (i0 := i0) (i1 := i1) (i2 := i2) (i3 := i3) (i4 := i4)
      ⟨heAY_lo, by rw [minN_eq]; exact heAY_hi⟩
      (by rw [← hde0]; exact hi0) (by rw [← hde1]; exact hi1) (by rw [← hde2]; exact hi2)
      (by rw [← hde3]; exact hi3) (by rw [← hde4]; exact hi4)
      hk0_lt hk1_lt hk2_lt hk3_lt hk4_lt hnY5_6
      (by rw [← hde0]; exact degW_le4 ew 0) (by rw [← hde1]; exact degW_le4 ew 1)
      (by rw [← hde2]; exact degW_le4 ew 2) (by rw [← hde3]; exact degW_le4 ew 3) (by rw [← hde4]; exact degW_le4 ew 4)
      (by rw [← hde0, ← hde1, huh0e, huh1e]; exact he01)
      (by rw [← hde0, ← hde2, huh0e, huh2e]; exact he02)
      (by rw [← hde1, ← hde2, huh1e, huh2e]; exact he12)
      (by rw [← hde0, ← hde3, huh0e, huh3e]; exact he03)
      (by rw [← hde1, ← hde3, huh1e, huh3e]; exact he13)
      (by rw [← hde2, ← hde3, huh2e, huh3e]; exact he23)
      (by rw [← hde0, ← hde4, huh0e, huh4e]; exact he04)
      (by rw [← hde1, ← hde4, huh1e, huh4e]; exact he14)
      (by rw [← hde2, ← hde4, huh2e, huh4e]; exact he24)
      (by rw [← hde3, ← hde4, hrna3e, hrna4e]; exact hrna34)
      (by dsimp only; simp only [minN_eq]; rw [← hde0, ← hde1, ← hde2, ← hde3, ← hde4, hp0e, hp1e, hp2e, hp3e, hp4e, hr0e, hr1e, hr2e, hr3e, hr4e, hpd0e, hpd1e, hpd2e, hpd3e, hpd4e, hru0e, hru1e, hru2e, hru3e, hru4e]; exact harith)
      (by dsimp only; rw [← hde0, ← hde1, ← hde2, ← hde3, ← hde4, hp0e, hp1e, hp2e, hp3e, hp4e, hr0e, hr1e, hr2e, hr3e, hr4e, hew_bits]; exact hone)
  have hdj := (disj10_iff ew (maskForb m2)).mp hdisj
  have hdj_f : ∀ j < 10, (bit ew j && bit (maskForb m2) j) = false := fun j hj => by
    have h := hdj j hj
    cases hb : (bit ew j && bit (maskForb m2) j)
    · rfl
    · rw [hb] at h; exact absurd h (by decide)
  have hfb : ∀ j < 9, bit (maskForb m2) j = true → bit ew j = false := by
    intro j hj hfj
    have h1 := hdj_f j (by clear * - hj; omega)
    rw [hfj, Bool.and_true] at h1; exact h1
  have hny_f4 : checkM2NyO1F4 m2 csz3 b2 nY5 (bit ew 1) (bit ew 3) (bit ew 4) (bit ew 6) = true := by
    unfold checkM2NyO1F4; dsimp only
    rw [if_neg (by
      have hblt_eq : ∀ a b, Nat.blt a b = decide (a < b) := fun a b => by
        cases h : Nat.blt a b
        · have : ¬ a < b := fun hlt => by rw [Nat.blt_eq.mpr hlt] at h; exact Bool.false_ne_true h.symm
          simp [this]
        · simp [Nat.blt_eq.mp h]
      simp only [hblt_eq]; rw [hguard1]; exact Bool.false_ne_true)]
    have hf1346 : ((bit ew 1 && bit (maskForb m2) 1) || (bit ew 3 && bit (maskForb m2) 3) ||
        (bit ew 4 && bit (maskForb m2) 4) || (bit ew 6 && bit (maskForb m2) 6)) = false := by
      rw [hdj_f 1 (by decide), hdj_f 3 (by decide), hdj_f 4 (by decide), hdj_f 6 (by decide)]; rfl
    rw [if_neg (by simp [hf1346])]
    refine anyF_eq_true (hfb 0 (by omega)) <| anyF_eq_true (hfb 2 (by omega)) <|
      anyF_eq_true (hfb 5 (by omega)) <| anyF_eq_true (hfb 7 (by omega)) <|
      anyF_eq_true (hfb 8 (by omega)) hew_ok
  have hny_ok : checkM2NyO1 m2 csz3 b2 nY5 = true := by
    unfold checkM2NyO1
    cases h1 : bit ew 1 <;> cases h3 : bit ew 3 <;> cases h4 : bit ew 4 <;> cases h6 : bit ew 6 <;>
      (rw [h1, h3, h4, h6] at hny_f4; simp only [hny_f4, Bool.true_or, Bool.or_true])
  unfold checkM2FastO1
  have hc : csz3 = 1 ∨ csz3 = 2 := by clear * - hcsz3; omega
  have hb : b2 = 0 ∨ b2 = 1 := by clear * - hb2; omega
  rcases hc with rfl | rfl <;> rcases hb with rfl | rfl
  · rcases hnY5_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [hny_ok, Bool.true_or, Bool.or_true]
  · have hn0 : nY5 = 0 := by
      by_contra hne; have hpos : 0 < nY5 := Nat.pos_of_ne_zero hne
      simp only [beq_self_eq_true, hpos, decide_true, Bool.and_true, Bool.true_or] at hguard1
      exact Bool.false_ne_true hguard1.symm
    subst hn0; simp only [hny_ok, Bool.true_or, Bool.or_true]
  · rcases hnY5_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [hny_ok, Bool.true_or, Bool.or_true]
  · have hn0 : nY5 = 0 := by
      by_contra hne; have hpos : 0 < nY5 := Nat.pos_of_ne_zero hne
      simp only [beq_self_eq_true, hpos, decide_true, Bool.and_true, Bool.true_or] at hguard1
      exact Bool.false_ne_true hguard1.symm
    subst hn0; simp only [hny_ok, Bool.true_or, Bool.or_true]

end SubA1Decide

namespace E19H4Absorb7Pd9H3_SubA1
open Finset E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H1 SubA1Decide

private lemma suba1_no_add_contra {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D) {x y : V} (he : ({x, y} : B) ∈ remaining M A)
    {col : I} (hx : col ∉ used c A x) (hy : col ∉ used c A y) : False :=
  (mem_union.mp ((no_add hA hmin he).symm ▸ mem_univ col)).elim hx hy

private lemma swap_add_of_rdeg5 {M : S} {c : Paint M 7}
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x y z : V} {f col : I} (hrx : rdeg M A x = 6) (hrz : rdeg M A z = 5)
    (hxy : ({x, y} : B) ∈ remaining M A) (hp : (({y, z} : B), f) ∈ A)
    (hfx : f ∉ used c A x) (hcz : col ∉ used c A z) : col ∈ used c A y := by
  by_contra hcy
  have hcolf : col ≠ f := fun h => hcy (h ▸ mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp, rfl⟩))
  obtain ⟨hD, hphi, _, _, _, _, _, _⟩ := swap_tie_of_rdeg6_5 hA hrx hrz hxy hp hfx
  let D : Assign := insert (({x, y} : B), f) (A.erase (({y, z} : B), f))
  have hDmin : ∀ F, Valid c F → phi M D ≤ phi M F := fun F hF => hphi.symm ▸ hmin F hF
  have hremD := mem_remaining_swap hA hp (by rw [Finset.pair_comm]; exact hxy)
  have hyzD : ({y, z} : B) ∈ remaining M D := by
    have : D = insert (({y, x} : B), f) (A.erase (({y, z} : B), f)) := by simp [D, Finset.pair_comm]
    rw [this, hremD]; exact mem_insert_self _ _
  have hczD : col ∉ used c D z := by
    intro h; rcases mem_union.mp h with ht | hp'
    · exact hcz (mem_union_left _ ht)
    · obtain ⟨q, hqD, hzq, hqc⟩ := mem_pc.mp hp'
      rcases mem_insert.mp hqD with rfl | hqA'
      · exact hcolf hqc.symm
      · exact hcz (mem_union_right _ (mem_pc.mpr ⟨q, (mem_erase.mp hqA').2, hzq, hqc⟩))
  have hcyD : col ∉ used c D y := by
    intro h; rcases mem_union.mp h with ht | hp'
    · exact hcy (mem_union_left _ ht)
    · obtain ⟨q, hqD, hyq, hqc⟩ := mem_pc.mp hp'
      rcases mem_insert.mp hqD with rfl | hqA'
      · exact hcolf hqc.symm
      · exact hcy (mem_union_right _ (mem_pc.mpr ⟨q, (mem_erase.mp hqA').2, hyq, hqc⟩))
  exact suba1_no_add_contra hD hDmin hyzD hcyD hczD

private lemma colCost_le_color {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    {x : V} {Y W : B} (hY6 : Y.card = 6) (hW5 : W.card = 5) (hdisjYW : Disjoint Y W) (hxY : x ∉ Y) (hxW : x ∉ W)
    (hpart : insert x (Y ∪ W) = univ)
    {f : I} {mc mp : Nat}
    (hxT : ∀ T ∈ cblk c f, x ∉ T.1) (hxY_noA : ∀ y ∈ Y, ∀ p ∈ A, p.1 = {x, y} → False)
    (hpos : 1 ≤ csz c f) (hk_le : csz c f ≤ mc) (hmc3 : mc ≤ 3)
    (hcov : ∀ y ∈ Y, f ∈ used c A y)
    (hpf_le_mp : (A.filter fun p => p.2 = f ∧ (p.1 ∩ Y).card = 1).card ≤ mp) :
    let pf := (A.filter fun p => p.2 = f ∧ (p.1 ∩ Y).card = 1).card
    let qf := (A.filter fun p => p.2 = f ∧ (p.1 ∩ Y).card = 2).card
    let kf := csz c f
    pf ≤ mp ∧ pf ≤ 4 ∧ qf ≤ 3 ∧ pf + 2 * qf ≤ 6 ∧ 1 ≤ kf ∧ kf ≤ mc ∧
    2 * pf + 2 * qf + 3 * kf ≤ 11 ∧
    ∑ T ∈ cblk c f, (T.1 ∩ Y).card = 6 - pf - 2 * qf ∧
    colCost mc 4 pf qf kf ≤ ∑ T ∈ cblk c f, c2 (T.1 ∩ Y).card := by
  intro pf qf kf
  let A1 := A.filter fun p => p.2 = f ∧ (p.1 ∩ Y).card = 1
  let A2 := A.filter fun p => p.2 = f ∧ (p.1 ∩ Y).card = 2
  have hdisj_A12 : Disjoint A1 A2 := by rw [disjoint_left]; intro p h1 h2; have := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2.2; omega
  have hA1_pw : (A1 : Set Entry).PairwiseDisjoint (fun p => p.1) := fun p hp q hq hpq =>
    (hA.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hpq).2 ((mem_filter.mp hp).2.1.trans (mem_filter.mp hq).2.1.symm)
  have hA2_pw : (A2 : Set Entry).PairwiseDisjoint (fun p => p.1) := fun p hp q hq hpq =>
    (hA.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hpq).2 ((mem_filter.mp hp).2.1.trans (mem_filter.mp hq).2.1.symm)
  have hT_pw : (cblk c f : Set ↑(Triples M)).PairwiseDisjoint (fun T => T.1) := fun T hT U hU hTU => by
    by_contra hnd; rw [Finset.not_disjoint_iff] at hnd; obtain ⟨v, hvT, hvU⟩ := hnd
    exact hc T U hTU ⟨v, mem_inter.mpr ⟨hvT, hvU⟩⟩ ((mem_filter.mp hT).2.trans (mem_filter.mp hU).2.symm)
  have hA1_noX : ∀ p ∈ A1, x ∉ p.1 := fun p hp hxp => by
    have hp2 := pair2 (hA.1 p (mem_filter.mp hp).1).1
    obtain ⟨v, hvx, hpeq⟩ := ends hp2 hxp
    have h1 := (mem_filter.mp hp).2.2
    rw [hpeq] at h1
    have hvY : v ∈ Y := by
      by_contra hvY; have : ({x, v} : B) ∩ Y = ∅ := by ext u; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]; rintro ⟨rfl | rfl, hu⟩; exact hxY hu; exact hvY hu
      rw [this, card_empty] at h1; omega
    exact hxY_noA v hvY p (mem_filter.mp hp).1 hpeq
  have hA2_noX : ∀ p ∈ A2, x ∉ p.1 := fun p hp hxp => by
    have hp2 := pair2 (hA.1 p (mem_filter.mp hp).1).1
    have h2 : (p.1 ∩ Y).card = 2 := (mem_filter.mp hp).2.2
    have heq : p.1 ∩ Y = p.1 := eq_of_subset_of_card_le inter_subset_left (by omega)
    exact hxY ((heq ▸ inter_subset_right : p.1 ⊆ Y) hxp)
  let U1 := A1.biUnion fun p => p.1
  let U2 := A2.biUnion fun p => p.1
  let UT := (cblk c f).biUnion fun T => T.1
  have hU1_card : U1.card = 2 * pf := by
    rw [card_biUnion hA1_pw, sum_congr rfl fun p hp => pair2 (hA.1 p (mem_filter.mp hp).1).1, sum_const, smul_eq_mul, mul_comm]
  have hU2_card : U2.card = 2 * qf := by
    rw [card_biUnion hA2_pw, sum_congr rfl fun p hp => pair2 (hA.1 p (mem_filter.mp hp).1).1, sum_const, smul_eq_mul, mul_comm]
  have hUT_card : 3 * kf ≤ UT.card := by
    rw [card_biUnion hT_pw]
    calc 3 * kf = ∑ _T ∈ cblk c f, 3 := by rw [sum_const, smul_eq_mul, mul_comm]; rfl
      _ ≤ ∑ T ∈ cblk c f, T.1.card := sum_le_sum fun T _ => (mem_filter.mp T.2).2
  have hdisj_12 : Disjoint U1 U2 := by
    rw [disjoint_left]; intro v h1 h2; obtain ⟨p, hp, hvp⟩ := mem_biUnion.mp h1; obtain ⟨q, hq, hvq⟩ := mem_biUnion.mp h2
    have hpq : p ≠ q := fun h => disjoint_left.mp hdisj_A12 hp (h ▸ hq)
    exact disjoint_left.mp ((hA.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hpq).2 ((mem_filter.mp hp).2.1.trans (mem_filter.mp hq).2.1.symm)) hvp hvq
  have hdisj_12_T : Disjoint (U1 ∪ U2) UT := by
    rw [disjoint_left]; intro v h12 hT; obtain ⟨T, hTm, hvT⟩ := mem_biUnion.mp hT
    rcases mem_union.mp h12 with h1 | h2
    · obtain ⟨p, hp, hvp⟩ := mem_biUnion.mp h1
      exact disjoint_left.mp ((hA.1 p (mem_filter.mp hp).1).2 T ((mem_filter.mp hTm).2.trans (mem_filter.mp hp).2.1.symm)) hvT hvp
    · obtain ⟨p, hp, hvp⟩ := mem_biUnion.mp h2
      exact disjoint_left.mp ((hA.1 p (mem_filter.mp hp).1).2 T ((mem_filter.mp hTm).2.trans (mem_filter.mp hp).2.1.symm)) hvT hvp
  have hnoX : x ∉ U1 ∪ U2 ∪ UT := by
    intro hx; rcases mem_union.mp hx with h12 | hT
    · rcases mem_union.mp h12 with h1 | h2
      · obtain ⟨p, hp, hxp⟩ := mem_biUnion.mp h1; exact hA1_noX p hp hxp
      · obtain ⟨p, hp, hxp⟩ := mem_biUnion.mp h2; exact hA2_noX p hp hxp
    · obtain ⟨T, hTm, hxTm⟩ := mem_biUnion.mp hT; exact hxT T hTm hxTm
  have htot11 : 2 * pf + 2 * qf + 3 * kf ≤ 11 := by
    have hsub : U1 ∪ U2 ∪ UT ⊆ (univ : Finset V).erase x := fun v hv => mem_erase.mpr ⟨fun h => hnoX (h ▸ hv), mem_univ v⟩
    have hc11 := card_le_card hsub
    rw [card_union_of_disjoint hdisj_12_T, card_union_of_disjoint hdisj_12, hU1_card, hU2_card,
        card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin] at hc11
    omega
  have hY_eq : Y = (U1 ∩ Y) ∪ (U2 ∩ Y) ∪ (UT ∩ Y) := by
    ext y; constructor
    · intro hyY
      rcases mem_union.mp (hcov y hyY) with ht | hp'
      · obtain ⟨T, hyT, hTc⟩ := mem_tc.mp ht
        exact mem_union_right _ (mem_inter.mpr ⟨mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, hTc⟩, hyT⟩, hyY⟩)
      · obtain ⟨p, hpA, hyp, hpc⟩ := mem_pc.mp hp'
        have hp2 := pair2 (hA.1 p hpA).1
        have hpos1 : 1 ≤ (p.1 ∩ Y).card := card_pos.mpr ⟨y, mem_inter.mpr ⟨hyp, hyY⟩⟩
        have hle2 : (p.1 ∩ Y).card ≤ 2 := (card_le_card inter_subset_left).trans (by omega)
        rcases (show (p.1 ∩ Y).card = 1 ∨ (p.1 ∩ Y).card = 2 by omega) with h1 | h2
        · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hpA, hpc, h1⟩, hyp⟩, hyY⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hpA, hpc, h2⟩, hyp⟩, hyY⟩))
    · intro h; rcases mem_union.mp h with h12 | hT
      · rcases mem_union.mp h12 with h1 | h2; exact (mem_inter.mp h1).2; exact (mem_inter.mp h2).2
      · exact (mem_inter.mp hT).2
  have hU1Y : (U1 ∩ Y).card = pf := by
    have : U1 ∩ Y = A1.biUnion (fun p => p.1 ∩ Y) := by
      ext v; simp only [U1, mem_inter, mem_biUnion]
      exact ⟨fun ⟨⟨p, hp, hv⟩, hY⟩ => ⟨p, hp, hv, hY⟩, fun ⟨p, hp, hv, hY⟩ => ⟨⟨p, hp, hv⟩, hY⟩⟩
    rw [this, card_biUnion (fun p hp q hq hpq => (hA1_pw hp hq hpq).mono inter_subset_left inter_subset_left),
        sum_congr rfl fun p hp => (mem_filter.mp hp).2.2, sum_const, smul_eq_mul, mul_one]
  have hU2Y : (U2 ∩ Y).card = 2 * qf := by
    have : U2 ∩ Y = A2.biUnion (fun p => p.1 ∩ Y) := by
      ext v; simp only [U2, mem_inter, mem_biUnion]
      exact ⟨fun ⟨⟨p, hp, hv⟩, hY⟩ => ⟨p, hp, hv, hY⟩, fun ⟨p, hp, hv, hY⟩ => ⟨⟨p, hp, hv⟩, hY⟩⟩
    rw [this, card_biUnion (fun p hp q hq hpq => (hA2_pw hp hq hpq).mono inter_subset_left inter_subset_left),
        sum_congr rfl fun p hp => (mem_filter.mp hp).2.2, sum_const, smul_eq_mul, mul_comm]
  have hUTY : (UT ∩ Y).card = ∑ T ∈ cblk c f, (T.1 ∩ Y).card := by
    have : UT ∩ Y = (cblk c f).biUnion (fun T => T.1 ∩ Y) := by
      ext v; simp only [UT, mem_inter, mem_biUnion]
      exact ⟨fun ⟨⟨T, hT, hv⟩, hY⟩ => ⟨T, hT, hv, hY⟩, fun ⟨T, hT, hv, hY⟩ => ⟨⟨T, hT, hv⟩, hY⟩⟩
    rw [this, card_biUnion (fun T hT U hU hTU => (hT_pw hT hU hTU).mono inter_subset_left inter_subset_left)]
  have hsumY : ∑ T ∈ cblk c f, (T.1 ∩ Y).card = 6 - pf - 2 * qf ∧ pf + 2 * qf ≤ 6 := by
    have h6 := hY6; rw [hY_eq, card_union_of_disjoint (by
      rw [disjoint_left]; intro v h12 hT; rcases mem_union.mp h12 with h1 | h2
      · exact disjoint_left.mp hdisj_12_T (mem_union_left _ (mem_inter.mp h1).1) (mem_inter.mp hT).1
      · exact disjoint_left.mp hdisj_12_T (mem_union_right _ (mem_inter.mp h2).1) (mem_inter.mp hT).1),
      card_union_of_disjoint (hdisj_12.mono inter_subset_left inter_subset_left), hU1Y, hU2Y, hUTY] at h6
    omega
  -- W-budget: sum_{T in cblk c f} (3 - (T.1 ∩ Y).card) ≤ 5 - pf
  have hsplit_YW : ∀ B0 : B, x ∉ B0 → B0.card = (B0 ∩ Y).card + (B0 ∩ W).card := fun B0 hxB0 => by
    have heq : B0 = (B0 ∩ Y) ∪ (B0 ∩ W) := by
      ext v; simp only [mem_union, mem_inter]; constructor
      · intro hv; rcases mem_insert.mp ((by rw [hpart]; exact mem_univ v)) with rfl | hYW
        · exact (hxB0 hv).elim
        · rcases mem_union.mp hYW with hY | hW; exact Or.inl ⟨hv, hY⟩; exact Or.inr ⟨hv, hW⟩
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    conv_lhs => rw [heq]
    exact card_union_of_disjoint (hdisjYW.mono inter_subset_right inter_subset_right)
  have hU1W : (U1 ∩ W).card = pf := by
    have hxU1 : x ∉ U1 := fun h => hnoX (mem_union_left _ (mem_union_left _ h))
    have := hsplit_YW U1 hxU1; omega
  have hUTW : (UT ∩ W).card = ∑ T ∈ cblk c f, (T.1 ∩ W).card := by
    have : UT ∩ W = (cblk c f).biUnion (fun T => T.1 ∩ W) := by
      ext v; simp only [UT, mem_inter, mem_biUnion]
      exact ⟨fun ⟨⟨T, hT, hv⟩, hW⟩ => ⟨T, hT, hv, hW⟩, fun ⟨T, hT, hv, hW⟩ => ⟨⟨T, hT, hv⟩, hW⟩⟩
    rw [this, card_biUnion (fun T hT U hU hTU => (hT_pw hT hU hTU).mono inter_subset_left inter_subset_left)]
  have hW_bud : ∑ T ∈ cblk c f, (3 - (T.1 ∩ Y).card) ≤ 5 - pf := by
    have hdisjW : Disjoint (U1 ∩ W) (UT ∩ W) :=
      (hdisj_12_T.mono subset_union_left (subset_refl _)).mono inter_subset_left inter_subset_left
    have hsubW : (U1 ∩ W) ∪ (UT ∩ W) ⊆ W := union_subset inter_subset_right inter_subset_right
    have hc5 := card_le_card hsubW; rw [card_union_of_disjoint hdisjW, hU1W, hUTW, hW5] at hc5
    have hpt : ∀ T ∈ cblk c f, 3 - (T.1 ∩ Y).card ≤ (T.1 ∩ W).card := fun T hT => by
      have h3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2
      have hsp := hsplit_YW T.1 (hxT T hT); omega
    have hsum := sum_le_sum hpt; omega
  have hT_le4 : ∀ T ∈ cblk c f, (T.1 ∩ Y).card ≤ 4 := fun T _ =>
    (card_le_card inter_subset_left).trans (QuadFrame.maxSize hL T.1 (QuadCore.subset hM (mem_filter.mp T.2).1))
  have hcc : colCost mc 4 pf qf kf ≤ ∑ T ∈ cblk c f, c2 (T.1 ∩ Y).card := by
    unfold colCost
    have hcond : (4 < pf || 4 < pf || 3 < qf || 6 < pf + 2 * qf || kf == 0 || mc < kf || 11 < 2 * pf + 2 * qf + 3 * kf) = false := by
      cases hk0 : kf
      · omega
      · simp; omega
    rw [if_neg (by rw [hcond]; decide), ← hsumY.1]
    rcases (show kf = 1 ∨ kf = 2 ∨ kf = 3 by omega) with hk1 | hk2 | hk3
    · obtain ⟨T1, hT1⟩ := card_eq_one.mp hk1
      have hT1m : T1 ∈ cblk c f := (by rw [hT1]; exact mem_singleton_self T1)
      rw [hk1, hT1, sum_singleton, sum_singleton]
      rw [hT1, sum_singleton] at hW_bud
      exact minC2Col_le_1 (hT_le4 T1 hT1m) hW_bud (by omega)
    · obtain ⟨T1, T2, hne, hT⟩ := card_eq_two.mp hk2
      have hT1m : T1 ∈ cblk c f := (by rw [hT]; simp)
      have hT2m : T2 ∈ cblk c f := (by rw [hT]; simp)
      rw [hk2, hT, sum_pair hne, sum_pair hne]
      rw [hT, sum_pair hne] at hW_bud hsumY
      exact minC2Col_le_2 (hT_le4 T1 hT1m) (hT_le4 T2 hT2m) (by omega) hW_bud (by omega)
    · obtain ⟨T1, T2, T3, h12, h13, h23, hT⟩ := card_eq_three.mp hk3
      have hT1m : T1 ∈ cblk c f := (by rw [hT]; simp)
      have hT2m : T2 ∈ cblk c f := (by rw [hT]; simp)
      have hT3m : T3 ∈ cblk c f := (by rw [hT]; simp)
      rw [hk3, hT, sum_insert (by simp [h12, h13]), sum_pair h23,
          sum_insert (by simp [h12, h13]), sum_pair h23, ← Nat.add_assoc, ← Nat.add_assoc]
      rw [hT, sum_insert (by simp [h12, h13]), sum_pair h23] at hW_bud hsumY
      exact minC2Col_le_3 (hT_le4 T1 hT1m) (hT_le4 T2 hT2m) (hT_le4 T3 hT3m) (by omega) (by omega) (by omega)
  exact ⟨hpf_le_mp, by omega, by omega, hsumY.2, hpos, hk_le, htot11, hsumY.1, hcc⟩

private lemma suba1_csz3_eq_one {L M : S} (hM : QuadCore L M)
    (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6)
    {c : Paint M 7} (hc : Proper c)
    (hbal : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c')
    {x w3 w4 : V} {i3 : I} {Tx : ↑(Triples M)}
    (hTx_eq : Tx.1 = {x, w3, w4}) (hTxc : c Tx = i3) (hcsz1 : csz c i3 = 1)
    (hx_not : ∀ j : I, j ≠ i3 → ∀ T ∈ cblk c j, x ∉ T.1) :
    3 ≤ td M w3 ∧ 3 ≤ td M w4 ∧ pd M w3 + pd M w4 ≤ 6 ∧
    ∀ j : I, j ≠ i3 → csz c j ≤ 2 := by
  have hcblk3 : cblk c i3 = {Tx} := by
    obtain ⟨Z, hZ⟩ := card_eq_one.mp hcsz1
    have hTxm : Tx ∈ cblk c i3 := mem_filter.mpr ⟨mem_attach _ _, hTxc⟩
    rw [hZ] at hTxm; rw [hZ, mem_singleton.mp hTxm]
  have hcov3 : cover c i3 = Tx.1 := by
    ext v; rw [mem_cover_iff, mem_tc]; constructor
    · rintro ⟨T, hvT, hTc⟩
      have hTm : T ∈ cblk c i3 := mem_filter.mpr ⟨mem_attach _ _, hTc⟩
      rw [hcblk3, mem_singleton] at hTm; exact hTm ▸ hvT
    · intro hv; exact ⟨Tx, hv, hTxc⟩
  -- Part A: 8 ≤ td M w3 + td M w4 from 6 colors j ≠ i3 hitting {w3, w4}
  have hex_hit : ∀ j ∈ (univ : Finset I).erase i3, ∃ T ∈ cblk c j, w3 ∈ T.1 ∨ w4 ∈ T.1 := fun j hj => by
    have hne : j ≠ i3 := (mem_erase.mp hj).1
    obtain ⟨v, hv⟩ := k7_color_adj_of_no6 hc hno6 j i3 hne
    rw [hcov3] at hv; obtain ⟨hvj, hvTx⟩ := mem_inter.mp hv
    obtain ⟨T, hvT, hTc⟩ := mem_tc.mp (mem_cover_iff.mp hvj)
    have hTm : T ∈ cblk c j := mem_filter.mpr ⟨mem_attach _ _, hTc⟩
    rw [hTx_eq] at hvTx
    rcases (show v = x ∨ v = w3 ∨ v = w4 by simpa using hvTx) with rfl | rfl | rfl
    · exact (hx_not j hne T hTm hvT).elim
    · exact ⟨T, hTm, Or.inl hvT⟩
    · exact ⟨T, hTm, Or.inr hvT⟩
  let g : I → ↑(Triples M) := fun j =>
    if h : j ∈ (univ : Finset I).erase i3 then Classical.choose (hex_hit j h) else Tx
  have hginj : Set.InjOn g ↑((univ : Finset I).erase i3) := fun j1 h1 j2 h2 heq => by
    have h1' : j1 ∈ (univ : Finset I).erase i3 := Finset.mem_coe.mp h1
    have h2' : j2 ∈ (univ : Finset I).erase i3 := Finset.mem_coe.mp h2
    have hg1 : g j1 ∈ cblk c j1 := by simp only [g, dif_pos h1']; exact (Classical.choose_spec (hex_hit j1 h1')).1
    have hg2 : g j2 ∈ cblk c j2 := by simp only [g, dif_pos h2']; exact (Classical.choose_spec (hex_hit j2 h2')).1
    have hc1 : c (g j1) = j1 := (mem_filter.mp hg1).2
    have hc2 : c (g j2) = j2 := (mem_filter.mp hg2).2
    rw [← hc1, heq, hc2]
  have hgsub : ((univ : Finset I).erase i3).image g ⊆ (ti (M := M) w3).erase Tx ∪ (ti (M := M) w4).erase Tx := by
    intro T hT; obtain ⟨j, hj, rfl⟩ := mem_image.mp hT
    have hspec := Classical.choose_spec (hex_hit j hj)
    have hgT : g j ∈ cblk c j := by simp only [g, dif_pos hj]; exact hspec.1
    have hneTx : g j ≠ Tx := fun h => (mem_erase.mp hj).1 ((mem_filter.mp hgT).2.symm.trans (congrArg c h |>.trans hTxc))
    have hmem : w3 ∈ (g j).1 ∨ w4 ∈ (g j).1 := by simp only [g, dif_pos hj]; exact hspec.2
    rcases hmem with h3 | h4
    · exact mem_union_left _ (mem_erase.mpr ⟨hneTx, mem_filter.mpr ⟨mem_attach _ _, h3⟩⟩)
    · exact mem_union_right _ (mem_erase.mpr ⟨hneTx, mem_filter.mpr ⟨mem_attach _ _, h4⟩⟩)
  have h6le : 6 ≤ (td M w3 - 1) + (td M w4 - 1) := by
    have hc1 := card_le_card hgsub
    rw [card_image_of_injOn hginj, card_erase_of_mem (mem_univ i3), card_univ, Fintype.card_fin] at hc1
    have hc2 := card_union_le ((ti (M := M) w3).erase Tx) ((ti (M := M) w4).erase Tx)
    rw [card_erase_of_mem (show Tx ∈ ti (M := M) w3 from mem_filter.mpr ⟨mem_attach _ _, by rw [hTx_eq]; simp⟩),
        card_erase_of_mem (show Tx ∈ ti (M := M) w4 from mem_filter.mpr ⟨mem_attach _ _, by rw [hTx_eq]; simp⟩),
        ti_card w3, ti_card w4] at hc2
    omega
  have hdb3 := d_bound hM w3; have hdb4 := d_bound hM w4
  have htd3_pos : 1 ≤ td M w3 := by rw [← ti_card w3]; exact card_pos.mpr ⟨Tx, mem_filter.mpr ⟨mem_attach _ _, by rw [hTx_eq]; simp⟩⟩
  have htd4_pos : 1 ≤ td M w4 := by rw [← ti_card w4]; exact card_pos.mpr ⟨Tx, mem_filter.mpr ⟨mem_attach _ _, by rw [hTx_eq]; simp⟩⟩
  -- Part B: ∀ j ≠ i3, csz c j ≤ 2 (by balScore!)
  have hcsz_le2 : ∀ j : I, j ≠ i3 → csz c j ≤ 2 := by
    intro j hj
    by_contra hgt
    have hge3 : 3 ≤ csz c j := by omega
    have hhit : ((cblk c j).filter fun T => w3 ∈ T.1 ∨ w4 ∈ T.1).card ≤ 2 := by
      have hsub : (cblk c j).filter (fun T => w3 ∈ T.1 ∨ w4 ∈ T.1) ⊆
          ((cblk c j).filter fun T => w3 ∈ T.1) ∪ ((cblk c j).filter fun T => w4 ∈ T.1) := by
        intro T hT; rcases (mem_filter.mp hT).2 with h3 | h4
        · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hT).1, h3⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hT).1, h4⟩)
      have h1 : ∀ v : V, ((cblk c j).filter fun T => v ∈ T.1).card ≤ 1 := fun v => by
        rw [card_le_one]; intro T hT U hU
        by_contra hne
        exact hc T U hne ⟨v, mem_inter.mpr ⟨(mem_filter.mp hT).2, (mem_filter.mp hU).2⟩⟩
          ((mem_filter.mp (mem_filter.mp hT).1).2.trans (mem_filter.mp (mem_filter.mp hU).1).2.symm)
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (by have := h1 w3; have := h1 w4; omega))
    have hrem : 0 < ((cblk c j).filter fun T => ¬(w3 ∈ T.1 ∨ w4 ∈ T.1)).card := by
      have := card_filter_add_card_filter_not (s := cblk c j) (p := fun T => w3 ∈ T.1 ∨ w4 ∈ T.1)
      change _ + _ = csz c j at this; omega
    obtain ⟨T0, hT0⟩ := card_pos.mp hrem
    obtain ⟨hT0j, hT0no⟩ := mem_filter.mp hT0
    have hT0c : c T0 = j := (mem_filter.mp hT0j).2
    have hT0_disj : Disjoint T0.1 Tx.1 := by
      rw [disjoint_left]; intro v hv0 hvTx; rw [hTx_eq] at hvTx
      rcases (show v = x ∨ v = w3 ∨ v = w4 by simpa using hvTx) with rfl | rfl | rfl
      · exact hx_not j hj T0 hT0j hv0
      · exact hT0no (Or.inl hv0)
      · exact hT0no (Or.inr hv0)
    let c' : Paint M 7 := Function.update c T0 i3
    have hc' : Proper c' := fun a b hab ⟨v, hv⟩ hcol => by
      obtain ⟨hva, hvb⟩ := mem_inter.mp hv
      by_cases ha : a = T0
      · subst ha
        have hb : b ≠ a := hab.symm
        dsimp only [c'] at hcol
        rw [Function.update_self, Function.update_of_ne hb] at hcol
        have hbm : b ∈ cblk c i3 := mem_filter.mpr ⟨mem_attach _ _, hcol.symm⟩
        rw [hcblk3, mem_singleton] at hbm; subst hbm
        exact disjoint_left.mp hT0_disj hva hvb
      · by_cases hb : b = T0
        · subst hb
          dsimp only [c'] at hcol
          rw [Function.update_self, Function.update_of_ne ha] at hcol
          have ham : a ∈ cblk c i3 := mem_filter.mpr ⟨mem_attach _ _, hcol⟩
          rw [hcblk3, mem_singleton] at ham; subst ham
          exact disjoint_left.mp hT0_disj hvb hva
        · simp only [c', Function.update_of_ne ha, Function.update_of_ne hb] at hcol
          exact hc a b hab ⟨v, hv⟩ hcol
    have hcsz_j : csz c' j = csz c j - 1 := by
      have heq : cblk c' j = (cblk c j).erase T0 := by
        ext T; simp only [cblk, mem_filter, mem_attach, true_and, mem_erase, c']
        by_cases hT : T = T0
        · subst hT; simp [hj.symm]
        · simp [hT]
      unfold csz; rw [heq, card_erase_of_mem hT0j]
    have hcsz_3 : csz c' i3 = csz c i3 + 1 := by
      have heq : cblk c' i3 = insert T0 (cblk c i3) := by
        ext T; simp only [cblk, mem_filter, mem_attach, true_and, mem_insert, c']
        by_cases hT : T = T0
        · subst hT; simp
        · simp [hT]
      have hnot : T0 ∉ cblk c i3 := fun h => hj (hT0c.symm.trans (mem_filter.mp h).2)
      unfold csz; rw [heq, card_insert_of_notMem hnot]
    have hcsz_oth : ∀ k : I, k ≠ j → k ≠ i3 → csz c' k = csz c k := fun k hkj hk3 => by
      have heq : cblk c' k = cblk c k := by
        ext T; simp only [cblk, mem_filter, mem_attach, true_and, c']
        by_cases hT : T = T0
        · subst hT; simp [hk3.symm, hT0c, hkj.symm]
        · simp [hT]
      unfold csz; rw [heq]
    have hbal_lt : balScore c' < balScore c := by
      unfold balScore
      have hsplit : ∀ f : I → Nat, ∑ k : I, f k = f j + f i3 + ∑ k ∈ (univ.erase j).erase i3, f k := fun f => by
        rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_erase.mpr ⟨hj.symm, mem_univ i3⟩)]; omega
      rw [hsplit (fun k => csz c' k * csz c' k), hsplit (fun k => csz c k * csz c k), hcsz_j, hcsz_3, hcsz1]
      have hrest : ∑ k ∈ (univ.erase j).erase i3, csz c' k * csz c' k = ∑ k ∈ (univ.erase j).erase i3, csz c k * csz c k :=
        sum_congr rfl fun k hk => by rw [hcsz_oth k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1]
      have hstep : (csz c j - 1) * (csz c j - 1) + (1 + 1) * (1 + 1) < csz c j * csz c j + 1 * 1 := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hge3
        rw [hk, show 3 + k - 1 = 2 + k by omega]
        have : (2 + k) * (2 + k) + (1 + 1) * (1 + 1) + (2 * k + 2) = (3 + k) * (3 + k) + 1 * 1 := by ring
        omega
      rw [hrest]; exact Nat.add_lt_add_right hstep _
    have := hbal c' hc'; omega
  exact ⟨by omega, by omega, by omega, hcsz_le2⟩

private lemma sa1_m2_canon (b0 b1 b3 : Bool) :
    let m := b2n b0 + 2 * b2n b1 + 4 * b2n false + 8 * b2n b3 + 16 * b2n false
    m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 := by
  cases b0 <;> cases b1 <;> cases b3 <;> decide

private lemma sa1_inter_card_eq_sum {α : Type*} [DecidableEq α] (s t : Finset α) :
    (s ∩ t).card = ∑ x ∈ t, if x ∈ s then 1 else 0 := by
  rw [← sum_filter, filter_mem_eq_inter, inter_comm, card_eq_sum_ones]

private lemma sa1_filter_card_eq_sum {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by
  rw [← sum_filter, card_eq_sum_ones]


private lemma uHiW_7_eq (td r : Nat) :
    uHiW td 7 r = min 7 (min (10 - r) ((11 - r + min (9 - r) (min 9 (11 - 2 * td) - r)) / 2)) := by
  unfold uHiW; dsimp only
  exact (fun a b : Nat => show min 7 (min a (min 7 b)) = min 7 (min a b) by omega) _ _

private lemma uHiW_6_eq (td r : Nat) :
    uHiW td 6 r = min 7 (min (10 - r) (min 6 ((11 - r + min (9 - r) (min 9 (11 - 2 * td) - r)) / 2))) := by
  unfold uHiW; rfl

private lemma p_le_of_validW {tdw buPop mf0 ew ba uCap p r : Nat}
    (hv : validW tdw buPop mf0 ew ba uCap p r = true)
    (h5 : 0 < p → 5 ≤ r) :
    p ≤ min 9 (11 - 2 * tdw) - 5 := by
  unfold validW at hv; dsimp only at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  have h1 := hv.1.1.1.2; clear hv
  by_cases h : 0 < p
  · have := h5 h; omega
  · omega


set_option maxHeartbeats 4000000 in
private lemma suba1_core (hT2 : Tbl2) (hT3 : Tbl3) (hG1 : G1) (hG2 : G2) (hG3 : G3) (hG4 : G4) {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6)
    {c : Paint M 7} (hc : Proper c)
    (hbal : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c')
    (hpos : ∀ i : I, 1 ≤ csz c i)
    (hr6 : ∀ D, Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) → ∀ v, rdeg M D v ≤ 6)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x w0 w1 w2 w3 w4 : V} {i0 i1 i2 i3 : I} {Tx B2 : ↑(Triples M)}
    (hrx : rdeg M A x = 6) (hacx : ac A x = 3) (htdx : td M x = 1)
    (hw01 : w0 ≠ w1) (hw02 : w0 ≠ w2) (hw03 : w0 ≠ w3) (hw04 : w0 ≠ w4)
    (hw12 : w1 ≠ w2) (hw13 : w1 ≠ w3) (hw14 : w1 ≠ w4)
    (hw23 : w2 ≠ w3) (hw24 : w2 ≠ w4) (hw34 : w3 ≠ w4)
    (hw0x : w0 ≠ x) (hw1x : w1 ≠ x) (hw2x : w2 ≠ x) (hw3x : w3 ≠ x) (hw4x : w4 ≠ x)
    (hWeq : (univ : Finset V) \ insert x (nb (remaining M A) x) = {w0, w1, w2, w3, w4})
    (hi01 : i0 ≠ i1) (hi02 : i0 ≠ i2) (hi03 : i0 ≠ i3) (hi12 : i1 ≠ i2) (hi13 : i1 ≠ i3) (hi23 : i2 ≠ i3)
    (hp0 : (({x, w0} : B), i0) ∈ A) (hp1 : (({x, w1} : B), i1) ∈ A) (hp2 : (({x, w2} : B), i2) ∈ A)
    (hTx_eq : Tx.1 = {x, w3, w4}) (hTxc : c Tx = i3) (hB2c : c B2 = i2) (hw4B2 : w4 ∉ B2.1)
    {f0 f1 : I} (hf0x : f0 ∉ used c A x) (hf0w : f0 ∉ used c A w0)
    (hf1x : f1 ∉ used c A x) (hf1w : f1 ∉ used c A w1) :
    False := by
  let E := remaining M A
  let Y := nb E x
  let W : B := {w0, w1, w2, w3, w4}
  let U2 : Finset I := {i2, i3}
  let Ux : Finset I := {i0, i1, i2, i3}
  let F0 : Finset I := (univ : Finset I) \ Ux
  let Feff : Finset I := (univ : Finset I) \ U2
  have hY6 : Y.card = 6 := by
    change (nb (remaining M A) x).card = 6
    exact (nb_card (fun e he => pair2 (mem_sdiff.mp he).1) x).trans hrx
  have hxY : x ∉ Y := fun hx => mem_pair_ne (mem_sdiff.mp (mem_nb.mp hx)).1 rfl
  have hxW : x ∉ W := by simp [W, hw0x.symm, hw1x.symm, hw2x.symm, hw3x.symm, hw4x.symm]
  have hW5 : W.card = 5 := by simp [W, hw01, hw02, hw03, hw04, hw12, hw13, hw14, hw23, hw24, hw34]
  have hdisjYW : Disjoint Y W := by
    rw [disjoint_left]; intro v hvY hvW; exact (mem_sdiff.mp ((by rw [hWeq]; exact hvW))).2 (mem_insert_of_mem hvY)
  have hpart : insert x (Y ∪ W) = univ := by
    ext v; simp only [mem_insert, mem_union, mem_univ, iff_true]
    by_cases hvx : v = x; · exact Or.inl hvx
    · by_cases hvY : v ∈ Y; · exact Or.inr (Or.inl hvY)
      · exact Or.inr (Or.inr (by dsimp only [W]; rw [← hWeq]; exact mem_sdiff.mpr ⟨mem_univ v, fun h => (mem_insert.mp h).elim hvx hvY⟩))
  have hUx4 : Ux.card = 4 := by simp [Ux, hi01, hi02, hi03, hi12, hi13, hi23]
  have hU2_2 : U2.card = 2 := card_pair hi23
  have hux_eq : used c A x = Ux := by
    have hsub : Ux ⊆ used c A x := by
      intro i hi; rcases (show i = i0 ∨ i = i1 ∨ i = i2 ∨ i = i3 by simpa [Ux] using hi) with rfl | rfl | rfl | rfl
      · exact mem_union_right _ (mem_pc.mpr ⟨_, hp0, by simp, rfl⟩)
      · exact mem_union_right _ (mem_pc.mpr ⟨_, hp1, by simp, rfl⟩)
      · exact mem_union_right _ (mem_pc.mpr ⟨_, hp2, by simp, rfl⟩)
      · exact mem_union_left _ (mem_tc.mpr ⟨Tx, by rw [hTx_eq]; simp, hTxc⟩)
    have hcard : (used c A x).card = 4 := by rw [used_card hc hA x, htdx, hacx]
    exact (eq_of_subset_of_card_le hsub (by rw [hUx4, hcard])).symm
  have hFeff_5 : Feff.card = 5 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hU2_2]
  have hF0_3 : F0.card = 3 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hUx4]
  have hF0_sub : F0 ⊆ Feff := fun f hf => mem_sdiff.mpr ⟨mem_univ f, fun h => (mem_sdiff.mp hf).2 (by simp [U2] at h; rcases h with rfl | rfl <;> simp [Ux])⟩
  have hFeff_cases : ∀ f ∈ Feff, f ∈ F0 ∨ f = i0 ∨ f = i1 := fun f hf => by
    have hne : f ≠ i2 ∧ f ≠ i3 := by simpa [Feff, U2] using hf
    by_cases h0 : f = i0; · exact Or.inr (Or.inl h0)
    · by_cases h1 : f = i1; · exact Or.inr (Or.inr h1)
      · exact Or.inl (mem_sdiff.mpr ⟨mem_univ f, by simp [Ux, h0, h1, hne.1, hne.2]⟩)
  -- Recolor witness for any f ∈ Feff!
  have hrec_Feff : ∀ f ∈ Feff, ∃ D : Assign, Valid c D ∧ remaining M D = E ∧
      (∀ v, rdeg M D v = rdeg M A v) ∧ phi M D = phi M A ∧ f ∉ used c D x ∧
      (∀ y ∈ Y, used c D y = used c A y) ∧
      (∀ p ∈ A, p.2 = f → x ∉ p.1 → p ∈ D) ∧
      (∀ w ∈ W, (∀ y ∈ Y, (({w, y} : B), f) ∈ A → used c D w = used c A w)) := by
    intro f hf
    rcases hFeff_cases f hf with hf0 | rfl | rfl
    · refine ⟨A, hA, rfl, fun _ => rfl, rfl, by rw [hux_eq]; exact (mem_sdiff.mp hf0).2, fun _ _ => rfl, fun _ hp _ _ => hp, fun _ _ _ _ _ => rfl⟩
    · obtain ⟨hD, hrem, hrdeg, hphi, hix, hoth⟩ := recolor_preserve_phi hA hp0 hf0x hf0w
      refine ⟨_, hD, hrem, hrdeg, hphi, hix,
        fun y hy => hoth y (fun h => hxY (h ▸ hy)) (fun h => disjoint_left.mp hdisjYW hy (h ▸ by simp [W])),
        fun p hpA hpf hxp => mem_insert_of_mem (mem_erase.mpr ⟨fun h => hxp (by rw [h]; simp), hpA⟩),
        fun w _ y hyY hwy => hoth w (fun h => hxW (h ▸ by assumption)) (fun h => by
          have hne : ((({w, y} : B), f) : Entry) ≠ (({x, w} : B), f) := fun he => hxY (by
            have hfst : ({w, y} : B) = ({x, w} : B) := congrArg Prod.fst he
            have hy_mem : y ∈ ({x, w} : B) := hfst ▸ by simp
            rcases (show y = x ∨ y = w by simpa using hy_mem) with rfl | rfl
            · exact hyY
            · exact (disjoint_left.mp hdisjYW hyY (by rw [h]; simp [W])).elim)
          exact (disjoint_left.mp ((hA.2 _ hwy _ (h.symm ▸ hp0) hne).2 rfl) (mem_insert_self w {y}) (mem_insert_of_mem (mem_singleton_self w))).elim)⟩
    · obtain ⟨hD, hrem, hrdeg, hphi, hix, hoth⟩ := recolor_preserve_phi hA hp1 hf1x hf1w
      refine ⟨_, hD, hrem, hrdeg, hphi, hix,
        fun y hy => hoth y (fun h => hxY (h ▸ hy)) (fun h => disjoint_left.mp hdisjYW hy (h ▸ by simp [W])),
        fun p hpA hpf hxp => mem_insert_of_mem (mem_erase.mpr ⟨fun h => hxp (by rw [h]; simp), hpA⟩),
        fun w _ y hyY hwy => hoth w (fun h => hxW (h ▸ by assumption)) (fun h => by
          have hne : ((({w, y} : B), f) : Entry) ≠ (({x, w} : B), f) := fun he => hxY (by
            have hfst : ({w, y} : B) = ({x, w} : B) := congrArg Prod.fst he
            have hy_mem : y ∈ ({x, w} : B) := hfst ▸ by simp
            rcases (show y = x ∨ y = w by simpa using hy_mem) with rfl | rfl
            · exact hyY
            · exact (disjoint_left.mp hdisjYW hyY (by rw [h]; simp [W])).elim)
          exact (disjoint_left.mp ((hA.2 _ hwy _ (h.symm ▸ hp1) hne).2 rfl) (mem_insert_self w {y}) (mem_insert_of_mem (mem_singleton_self w))).elim)⟩
  -- 4 key consequences of hrec_Feff:
  have hfullY : ∀ y ∈ Y, ∀ f ∈ Feff, f ∈ used c A y := fun y hy f hf => by
    obtain ⟨D, hD, hrem, _, hphi, hfx, hDy, _, _⟩ := hrec_Feff f hf
    by_contra hfy
    exact suba1_no_add_contra hD (fun F hF => hphi.symm ▸ hmin F hF) (hrem.symm ▸ mem_nb.mp hy) hfx (by rw [hDy y hy]; exact hfy)
  have hpz_rdeg5 : ∀ w ∈ W, ∀ y ∈ Y, ∀ f ∈ Feff, (({w, y} : B), f) ∈ A → 5 ≤ rdeg M A w := fun w hwW y hyY f hf hwy => by
    obtain ⟨D, hD, hrem, hrdeg, hphi, hfx, _, hpD, _⟩ := hrec_Feff f hf
    have hxnw : x ∉ ({w, y} : B) := by simp only [mem_insert, mem_singleton, not_or]; exact ⟨by rintro rfl; exact hxW hwW, by rintro rfl; exact hxY hyY⟩
    have hpywD : (({y, w} : B), f) ∈ D := by
      have : (({y, w} : B), f) = (({w, y} : B), f) := Prod.ext (Finset.pair_comm y w) rfl
      rw [this]; exact hpD _ hwy rfl hxnw
    obtain ⟨_, hle⟩ := swap_rdeg_ge hD (fun F hF => hphi.symm ▸ hmin F hF) (hrem.symm ▸ mem_nb.mp hyY) hpywD hfx
    rw [hrdeg x, hrdeg w] at hle; omega
  have hy5_props : ∀ y1 ∈ Y, ∀ y2 ∈ Y, ∀ f ∈ Feff, (({y1, y2} : B), f) ∈ A →
      rdeg M A y1 = 5 ∧ ac A y1 = 4 ∧ used c A y1 = Feff := fun y1 hy1 y2 hy2 f hf hp => by
    obtain ⟨D, hD, hrem, hrdeg, hphi, hfx, _, hpD, _⟩ := hrec_Feff f hf
    have hxny : x ∉ ({y1, y2} : B) := by simp only [mem_insert, mem_singleton, not_or]; exact ⟨by rintro rfl; exact hxY hy1, by rintro rfl; exact hxY hy2⟩
    have hpD' : (({y2, y1} : B), f) ∈ D := by
      have : (({y2, y1} : B), f) = (({y1, y2} : B), f) := Prod.ext (Finset.pair_comm y2 y1) rfl
      rw [this]; exact hpD _ hp rfl hxny
    obtain ⟨_, hle⟩ := swap_rdeg_ge hD (fun F hF => hphi.symm ▸ hmin F hF) (hrem.symm ▸ mem_nb.mp hy2) hpD' hfx
    rw [hrdeg x, hrdeg y1] at hle
    have hsub : Feff ⊆ used c A y1 := fun g hg => hfullY y1 hy1 g hg
    have h5le : 5 ≤ (used c A y1).card := (by rw [← hFeff_5]; exact card_le_card hsub)
    have hru := rdeg_add_used_le_ten hM hc hA y1
    have hpd := pd_le_nine hM y1
    have hdb := d_bound hM y1
    have hsp := residual_split hA y1
    have huc := used_card hc hA y1
    have hr5 : rdeg M A y1 = 5 := by omega
    have hu5 : (used c A y1).card = 5 := by omega
    exact ⟨hr5, by omega, (eq_of_subset_of_card_le hsub (by rw [hFeff_5, hu5])).symm⟩
  have hswap_r5 : ∀ w ∈ W, ∀ y ∈ Y, ∀ f ∈ Feff, rdeg M A w = 5 → (({w, y} : B), f) ∈ A →
      ∀ j ∉ used c A w, j ∈ used c A y := fun w hwW y hyY f hf hr5 hwy j hjw => by
    obtain ⟨D, hD, hrem, hrdeg, hphi, hfx, hDy, hpD, hDw⟩ := hrec_Feff f hf
    have hxnw : x ∉ ({w, y} : B) := by simp only [mem_insert, mem_singleton, not_or]; exact ⟨by rintro rfl; exact hxW hwW, by rintro rfl; exact hxY hyY⟩
    have hpywD : (({y, w} : B), f) ∈ D := by
      have : (({y, w} : B), f) = (({w, y} : B), f) := Prod.ext (Finset.pair_comm y w) rfl
      rw [this]; exact hpD _ hwy rfl hxnw
    have h1 := swap_add_of_rdeg5 hD (fun F hF => hphi.symm ▸ hmin F hF)
      (by rw [hrdeg x, hrx]) (by rw [hrdeg w, hr5]) (hrem.symm ▸ mem_nb.mp hyY) hpywD hfx
      (by rw [hDw w hwW y hyY hwy]; exact hjw)
    rw [hDy y hyY] at h1; exact h1
  -- Disjointness & m2 canonical mask
  have hw2B2 : w2 ∉ B2.1 := fun h => disjoint_left.mp ((hA.1 _ hp2).2 B2 hB2c) h (by simp)
  have hxB2 : x ∉ B2.1 := fun h => disjoint_left.mp ((hA.1 _ hp2).2 B2 hB2c) h (by simp)
  let m2 := b2n (decide (w0 ∈ B2.1)) + 2 * b2n (decide (w1 ∈ B2.1)) +
            4 * b2n (decide (w2 ∈ B2.1)) + 8 * b2n (decide (w3 ∈ B2.1)) + 16 * b2n (decide (w4 ∈ B2.1))
  have hm2_bits := bit_mask5 (decide (w0 ∈ B2.1)) (decide (w1 ∈ B2.1)) (decide (w2 ∈ B2.1)) (decide (w3 ∈ B2.1)) (decide (w4 ∈ B2.1))
  have hm2_canon : m2 = 0 ∨ m2 = 1 ∨ m2 = 2 ∨ m2 = 3 ∨ m2 = 8 ∨ m2 = 9 ∨ m2 = 10 ∨ m2 = 11 := by
    dsimp only [m2]; rw [decide_eq_false hw2B2, decide_eq_false hw4B2]
    exact sa1_m2_canon (decide (w0 ∈ B2.1)) (decide (w1 ∈ B2.1)) (decide (w3 ∈ B2.1))
  have hpop_m2 : pop5 m2 = (B2.1 ∩ W).card := by
    rw [pop5, hm2_bits.2.1, hm2_bits.2.2.1, hm2_bits.2.2.2.1, hm2_bits.2.2.2.2.1, hm2_bits.2.2.2.2.2]
    have h1 : (B2.1 ∩ W).card = ∑ w ∈ W, if w ∈ B2.1 then 1 else 0 := by
      exact sa1_inter_card_eq_sum _ _
    rw [h1]
    have hb (p : Prop) [Decidable p] : (if p then 1 else 0) = b2n (decide p) := by by_cases h : p <;> simp [b2n, h]
    simp only [W, sum_insert (show w0 ∉ ({w1, w2, w3, w4} : B) by simp [hw01, hw02, hw03, hw04]),
      sum_insert (show w1 ∉ ({w2, w3, w4} : B) by simp [hw12, hw13, hw14]),
      sum_insert (show w2 ∉ ({w3, w4} : B) by simp [hw23, hw24]),
      sum_insert (show w3 ∉ ({w4} : B) by simp [hw34]), sum_singleton, hb]; ac_rfl
  have ht2m_le : 3 - pop5 m2 ≤ (B2.1 ∩ Y).card := by
    have hsp : B2.1.card = (B2.1 ∩ Y).card + (B2.1 ∩ W).card := by
      have heq : B2.1 = (B2.1 ∩ Y) ∪ (B2.1 ∩ W) := by
        ext v; simp only [mem_union, mem_inter]; constructor
        · intro hv; rcases mem_insert.mp ((by rw [hpart]; exact mem_univ v)) with rfl | hYW
          · exact (hxB2 hv).elim
          · rcases mem_union.mp hYW with hY | hW; exact Or.inl ⟨hv, hY⟩; exact Or.inr ⟨hv, hW⟩
        · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
      conv_lhs => rw [heq]
      exact card_union_of_disjoint (hdisjYW.mono inter_subset_right inter_subset_right)
    have h3 : 3 ≤ B2.1.card := (mem_filter.mp B2.2).2
    rw [hpop_m2]; omega
  -- Encode ew (edge 9 = {w3, w4} forbidden by Tx!)
  have hno_pair_T : ∀ (T : ↑(Triples M)) {u v : V}, u ≠ v → u ∈ T.1 → v ∈ T.1 → ({u, v} : B) ∉ E := by
    intro T u v huv hu hv he
    exact E19H4Absorb7Pd9H1.lin_disj_pair_triple hL hM (T := T) huv hu hv (mem_sdiff.mp he).1
  have hno34 : ({w3, w4} : B) ∉ E := hno_pair_T Tx hw34 (by rw [hTx_eq]; simp) (by rw [hTx_eq]; simp)
  let ew :=
    b2n (decide (({w0, w1} : B) ∈ E)) + 2 * b2n (decide (({w0, w2} : B) ∈ E)) +
    4 * b2n (decide (({w0, w3} : B) ∈ E)) + 8 * b2n (decide (({w0, w4} : B) ∈ E)) +
    16 * b2n (decide (({w1, w2} : B) ∈ E)) + 32 * b2n (decide (({w1, w3} : B) ∈ E)) +
    64 * b2n (decide (({w1, w4} : B) ∈ E)) + 128 * b2n (decide (({w2, w3} : B) ∈ E)) +
    256 * b2n (decide (({w2, w4} : B) ∈ E))
  have hew_bits := bit_mask9
    (decide (({w0, w1} : B) ∈ E)) (decide (({w0, w2} : B) ∈ E))
    (decide (({w0, w3} : B) ∈ E)) (decide (({w0, w4} : B) ∈ E))
    (decide (({w1, w2} : B) ∈ E)) (decide (({w1, w3} : B) ∈ E))
    (decide (({w1, w4} : B) ∈ E)) (decide (({w2, w3} : B) ∈ E)) (decide (({w2, w4} : B) ∈ E))
  have hdisj_case : ∀ (u v : V) (bE b1 b2 : Bool), u ≠ v →
      bE = decide (({u, v} : B) ∈ E) → b1 = decide (u ∈ B2.1) → b2 = decide (v ∈ B2.1) →
      (!decide ((bE && (b1 && b2)) = true)) = true := by
    intro u v bE b1 b2 huv hE h1 h2; subst hE h1 h2
    by_cases he : ({u, v} : B) ∈ E <;> by_cases hu : u ∈ B2.1 <;> by_cases hv : v ∈ B2.1
    · exact (hno_pair_T B2 huv hu hv he).elim
    all_goals simp [he, hu, hv]
  have hdisj_ew : disj10 ew (maskForb m2) = true := by
    rw [disj10_iff]; intro e he10; rw [bit_maskForb m2 hm2_bits.1 e he10]
    interval_cases e
    · exact hdisj_case w0 w1 (bit ew 0) (bit m2 0) (bit m2 1) hw01 hew_bits.2.2.2.2.2.2.1 hm2_bits.2.1 hm2_bits.2.2.1
    · exact hdisj_case w0 w2 (bit ew 1) (bit m2 0) (bit m2 2) hw02 hew_bits.2.2.2.2.2.2.2.1 hm2_bits.2.1 hm2_bits.2.2.2.1
    · exact hdisj_case w0 w3 (bit ew 2) (bit m2 0) (bit m2 3) hw03 hew_bits.2.2.2.2.2.2.2.2.1 hm2_bits.2.1 hm2_bits.2.2.2.2.1
    · exact hdisj_case w0 w4 (bit ew 3) (bit m2 0) (bit m2 4) hw04 hew_bits.2.2.2.2.2.2.2.2.2.1 hm2_bits.2.1 hm2_bits.2.2.2.2.2
    · exact hdisj_case w1 w2 (bit ew 4) (bit m2 1) (bit m2 2) hw12 hew_bits.2.2.2.2.2.2.2.2.2.2.1 hm2_bits.2.2.1 hm2_bits.2.2.2.1
    · exact hdisj_case w1 w3 (bit ew 5) (bit m2 1) (bit m2 3) hw13 hew_bits.2.2.2.2.2.2.2.2.2.2.2.1 hm2_bits.2.2.1 hm2_bits.2.2.2.2.1
    · exact hdisj_case w1 w4 (bit ew 6) (bit m2 1) (bit m2 4) hw14 hew_bits.2.2.2.2.2.2.2.2.2.2.2.2.1 hm2_bits.2.2.1 hm2_bits.2.2.2.2.2
    · exact hdisj_case w2 w3 (bit ew 7) (bit m2 2) (bit m2 3) hw23 hew_bits.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm2_bits.2.2.2.1 hm2_bits.2.2.2.2.1
    · exact hdisj_case w2 w4 (bit ew 8) (bit m2 2) (bit m2 4) hw24 hew_bits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm2_bits.2.2.2.1 hm2_bits.2.2.2.2.2
    · rw [hew_bits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; simp
  -- W-degrees, remaining splits, and Feff W-Y A-edges
  have hnbE_card : ∀ v : V, (nb E v).card = rdeg M A v := fun v => nb_card (fun e he => pair2 (mem_sdiff.mp he).1) v
  have hnbE_part : ∀ w ∈ W, rdeg M A w = (nb E w ∩ W).card + (nb E w ∩ Y).card := fun w hwW => by
    rw [← hnbE_card w]
    have hsub : nb E w ⊆ W ∪ Y := fun u hu => by
      have hux : u ≠ x := fun h => disjoint_left.mp hdisjYW (mem_nb.mpr (by rw [Finset.pair_comm]; exact h ▸ mem_nb.mp hu)) hwW
      rcases mem_insert.mp ((by rw [hpart]; exact mem_univ u)) with rfl | hYW
      · exact (hux rfl).elim
      · rcases mem_union.mp hYW with hY | hW; exact mem_union_right _ hY; exact mem_union_left _ hW
    have heq : nb E w = (nb E w ∩ W) ∪ (nb E w ∩ Y) := by
      ext u; simp only [mem_union, mem_inter]; constructor
      · intro hu; rcases mem_union.mp (hsub hu) with hW | hY; exact Or.inl ⟨hu, hW⟩; exact Or.inr ⟨hu, hY⟩
      · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    conv_lhs => rw [heq]
    exact card_union_of_disjoint (hdisjYW.symm.mono inter_subset_right inter_subset_right)
  have hnbW_card : ∀ w ∈ W, (nb E w ∩ W).card =
      (if ({w, w0} : B) ∈ E then 1 else 0) + (if ({w, w1} : B) ∈ E then 1 else 0) +
      (if ({w, w2} : B) ∈ E then 1 else 0) + (if ({w, w3} : B) ∈ E then 1 else 0) +
      (if ({w, w4} : B) ∈ E then 1 else 0) := fun w _ => by
    have h1 : (nb E w ∩ W).card = ∑ u ∈ W, if u ∈ nb E w then 1 else 0 := by
      exact sa1_inter_card_eq_sum _ _
    rw [h1]
    simp only [W, mem_nb, sum_insert (show w0 ∉ ({w1, w2, w3, w4} : B) by simp [hw01, hw02, hw03, hw04]),
      sum_insert (show w1 ∉ ({w2, w3, w4} : B) by simp [hw12, hw13, hw14]),
      sum_insert (show w2 ∉ ({w3, w4} : B) by simp [hw23, hw24]),
      sum_insert (show w3 ∉ ({w4} : B) by simp [hw34]), sum_singleton]
    omega
  have hselfE : ∀ w : V, ({w, w} : B) ∉ E := fun w h => mem_pair_ne (mem_sdiff.mp h).1 rfl
  have he0_eq : degW ew 0 = (nb E w0 ∩ W).card := by
    rw [hew_bits.2.1, hnbW_card w0 (by simp [W]), if_neg (hselfE w0)]; simp only [b2n, decide_eq_true_eq]; omega
  have he1_eq : degW ew 1 = (nb E w1 ∩ W).card := by
    rw [hew_bits.2.2.1, hnbW_card w1 (by simp [W]), if_neg (hselfE w1), Finset.pair_comm w1 w0]; simp only [b2n, decide_eq_true_eq]; omega
  have he2_eq : degW ew 2 = (nb E w2 ∩ W).card := by
    rw [hew_bits.2.2.2.1, hnbW_card w2 (by simp [W]), if_neg (hselfE w2), Finset.pair_comm w2 w0, Finset.pair_comm w2 w1]
    simp only [b2n, decide_eq_true_eq]; omega
  have he3_eq : degW ew 3 = (nb E w3 ∩ W).card := by
    rw [hew_bits.2.2.2.2.1, hnbW_card w3 (by simp [W]), if_neg (hselfE w3), if_neg hno34,
        Finset.pair_comm w3 w0, Finset.pair_comm w3 w1, Finset.pair_comm w3 w2]
    simp only [b2n, decide_eq_true_eq]; omega
  have he4_eq : degW ew 4 = (nb E w4 ∩ W).card := by
    have hno43 : ({w4, w3} : B) ∉ E := by rw [Finset.pair_comm]; exact hno34
    rw [hew_bits.2.2.2.2.2.1, hnbW_card w4 (by simp [W]), if_neg (hselfE w4), if_neg hno43,
        Finset.pair_comm w4 w0, Finset.pair_comm w4 w1, Finset.pair_comm w4 w2]
    simp only [b2n, decide_eq_true_eq]; omega
  have hm2_bits : m2 ≤ 31 ∧ bit m2 0 = decide (w0 ∈ B2.1) ∧ bit m2 1 = decide (w1 ∈ B2.1) ∧ bit m2 2 = decide (w2 ∈ B2.1) ∧ bit m2 3 = decide (w3 ∈ B2.1) ∧ bit m2 4 = decide (w4 ∈ B2.1) := hm2_bits
  have hew_bits : ew ≤ 511 ∧
      degW ew 0 = b2n (decide (({w0, w1} : B) ∈ E)) + b2n (decide (({w0, w2} : B) ∈ E)) + b2n (decide (({w0, w3} : B) ∈ E)) + b2n (decide (({w0, w4} : B) ∈ E)) ∧
      degW ew 1 = b2n (decide (({w0, w1} : B) ∈ E)) + b2n (decide (({w1, w2} : B) ∈ E)) + b2n (decide (({w1, w3} : B) ∈ E)) + b2n (decide (({w1, w4} : B) ∈ E)) ∧
      degW ew 2 = b2n (decide (({w0, w2} : B) ∈ E)) + b2n (decide (({w1, w2} : B) ∈ E)) + b2n (decide (({w2, w3} : B) ∈ E)) + b2n (decide (({w2, w4} : B) ∈ E)) ∧
      degW ew 3 = b2n (decide (({w0, w3} : B) ∈ E)) + b2n (decide (({w1, w3} : B) ∈ E)) + b2n (decide (({w2, w3} : B) ∈ E)) ∧
      degW ew 4 = b2n (decide (({w0, w4} : B) ∈ E)) + b2n (decide (({w1, w4} : B) ∈ E)) + b2n (decide (({w2, w4} : B) ∈ E)) ∧
      bit ew 0 = decide (({w0, w1} : B) ∈ E) ∧ bit ew 1 = decide (({w0, w2} : B) ∈ E) ∧ bit ew 2 = decide (({w0, w3} : B) ∈ E) ∧
      bit ew 3 = decide (({w0, w4} : B) ∈ E) ∧ bit ew 4 = decide (({w1, w2} : B) ∈ E) ∧ bit ew 5 = decide (({w1, w3} : B) ∈ E) ∧
      bit ew 6 = decide (({w1, w4} : B) ∈ E) ∧ bit ew 7 = decide (({w2, w3} : B) ∈ E) ∧ bit ew 8 = decide (({w2, w4} : B) ∈ E) ∧
      bit ew 9 = false := hew_bits
  clear_value m2 ew
  -- Define csz3, b2, csz2_0, p0..p4, r0..r4, u0..u4
  let csz3 := if csz c i3 = 1 then 1 else 2
  have hcsz3_rng : 1 ≤ csz3 ∧ csz3 ≤ 2 := by dsimp [csz3]; split_ifs <;> omega
  let rec2 : Bool := decide (∃ f ∈ F0, f ∉ used c A w2)
  let b2 := b2n rec2
  have hb2_le : b2 ≤ 1 := by dsimp [b2, b2n]; split_ifs <;> omega
  let csz2_0 := b2n (decide (2 ≤ csz c i2))
  have hcsz2_0_le : csz2_0 ≤ 1 := by dsimp [csz2_0, b2n]; split_ifs <;> omega
  let pzA : V → Finset Entry := fun w => A.filter fun p => p.2 ∈ Feff ∧ w ∈ p.1 ∧ (p.1 ∩ Y).card = 1
  let p0 := (pzA w0).card; let p1 := (pzA w1).card; let p2 := (pzA w2).card
  let p3 := (pzA w3).card; let p4 := (pzA w4).card
  let r0 := rdeg M A w0; let r1 := rdeg M A w1; let r2 := rdeg M A w2
  let r3 := rdeg M A w3; let r4 := rdeg M A w4
  let uMask : V → Nat := fun w => b2n (decide (i2 ∈ used c A w)) + 2 * b2n (decide (i3 ∈ used c A w))
  let u0 := uMask w0; let u1 := uMask w1; let u2 := uMask w2; let u3 := uMask w3; let u4 := uMask w4
  have hu0_b := bit_mask2 (decide (i2 ∈ used c A w0)) (decide (i3 ∈ used c A w0))
  have hu1_b := bit_mask2 (decide (i2 ∈ used c A w1)) (decide (i3 ∈ used c A w1))
  have hu2_b := bit_mask2 (decide (i2 ∈ used c A w2)) (decide (i3 ∈ used c A w2))
  have hu3_b := bit_mask2 (decide (i2 ∈ used c A w3)) (decide (i3 ∈ used c A w3))
  have hu4_b := bit_mask2 (decide (i2 ∈ used c A w4)) (decide (i3 ∈ used c A w4))
  -- csz3 = 1 properties
  have hx_not_ne3 : ∀ j : I, j ≠ i3 → ∀ T ∈ cblk c j, x ∉ T.1 := fun j hj T hT hxT => by
    have hTc : c T = j := (mem_filter.mp hT).2
    have hmem : T ∈ ti (M := M) x := mem_filter.mpr ⟨mem_attach _ _, hxT⟩
    have hti1 : (ti (M := M) x).card = 1 := by rw [ti_card, htdx]
    obtain ⟨Z, hZ⟩ := card_eq_one.mp hti1
    have h1 : T = Z := mem_singleton.mp (hZ ▸ hmem)
    have h2 : Tx = Z := mem_singleton.mp (hZ ▸ mem_filter.mpr ⟨mem_attach _ _, by rw [hTx_eq]; simp⟩)
    exact hj (hTc.symm.trans (congrArg c (h1.trans h2.symm) |>.trans hTxc))
  have hcsz3_props : csz3 = 1 →
      3 ≤ td M w3 ∧ 3 ≤ td M w4 ∧ pd M w3 + pd M w4 ≤ 6 ∧ ∀ j : I, j ≠ i3 → csz c j ≤ 2 := fun h => by
    have h1 : csz c i3 = 1 := by dsimp [csz3] at h; split_ifs at h with hc1; exact hc1; omega
    exact suba1_csz3_eq_one hM hno6 hc hbal hTx_eq hTxc h1 hx_not_ne3
  -- pzA properties for any w ∈ W
  have hpz_props : ∀ w ∈ W,
      (0 < (pzA w).card → 5 ≤ rdeg M A w) ∧
      (nb E w ∩ Y).card + (pzA w).card ≤ 6 ∧
      (w = w0 → 1 + (pzA w).card ≤ ac A w ∧ 1 + (pzA w).card ≤ (used c A w ∩ Feff).card) ∧
      (w = w1 → 1 + (pzA w).card ≤ ac A w ∧ 1 + (pzA w).card ≤ (used c A w ∩ Feff).card) ∧
      (w = w2 → 1 + (pzA w).card ≤ ac A w) ∧
      (pzA w).card ≤ ac A w ∧ (pzA w).card ≤ (used c A w ∩ Feff).card ∧
      (rdeg M A w = 5 → ∀ col ∉ used c A w, (nb E w ∩ Y).card + (pzA w).card ≤ (Y.filter fun y => col ∈ used c A y).card) := by
    intro w hwW
    have hp_pair : ∀ p ∈ pzA w, ∃ y ∈ Y, p.1 = {w, y} := fun p hp => by
      obtain ⟨hpA, _, hwp, hc1⟩ := mem_filter.mp hp
      obtain ⟨y, hy⟩ := card_eq_one.mp hc1
      have hyin : y ∈ p.1 ∩ Y := (by rw [hy]; exact mem_singleton_self y)
      have hwy : w ≠ y := fun h => disjoint_left.mp hdisjYW (mem_inter.mp hyin).2 (h ▸ hwW)
      have hp2 := pair2 (hA.1 p hpA).1
      exact ⟨y, (mem_inter.mp hyin).2, (eq_of_subset_of_card_le (insert_subset hwp (singleton_subset_iff.mpr (mem_inter.mp hyin).1)) (by rw [card_pair hwy, hp2])).symm⟩
    have hpos_r5 : 0 < (pzA w).card → 5 ≤ rdeg M A w := fun h => by
      obtain ⟨p, hp⟩ := card_pos.mp h
      obtain ⟨y, hyY, hpeq⟩ := hp_pair p hp
      have hpy : (({w, y} : B), p.2) ∈ A := (Prod.ext hpeq.symm rfl : ({w, y}, p.2) = p) ▸ (mem_filter.mp hp).1
      exact hpz_rdeg5 w hwW y hyY p.2 (mem_filter.mp hp).2.1 hpy
    let AYw : B := (pzA w).biUnion fun p => p.1 ∩ Y
    have hAYw_card : AYw.card = (pzA w).card := by
      have hpw : (pzA w : Set Entry).PairwiseDisjoint (fun p => p.1 ∩ Y) := fun p hp q hq hpq => by
        change Disjoint _ _; rw [disjoint_left]; intro y h1 h2
        obtain ⟨yp, _, hpeq⟩ := hp_pair p hp; obtain ⟨yq, _, hqeq⟩ := hp_pair q hq
        have hyw : y ≠ w := fun h => disjoint_left.mp hdisjYW (mem_inter.mp h1).2 (h ▸ hwW)
        have h1' : y = yp := by rcases (show y = w ∨ y = yp by simpa [hpeq] using (mem_inter.mp h1).1) with rfl | rfl; exact (hyw rfl).elim; rfl
        have h2' : y = yq := by rcases (show y = w ∨ y = yq by simpa [hqeq] using (mem_inter.mp h2).1) with rfl | rfl; exact (hyw rfl).elim; rfl
        exact (hA.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hpq).1 (by rw [hpeq, hqeq, ← h1', h2'])
      rw [card_biUnion hpw, sum_congr rfl fun p hp => (mem_filter.mp hp).2.2.2, sum_const, smul_eq_mul, mul_one]
    have hdisj_RY_AY : Disjoint (nb E w ∩ Y) AYw := by
      rw [disjoint_left]; intro y h1 h2
      obtain ⟨p, hp, hyp⟩ := mem_biUnion.mp h2
      obtain ⟨yp, _, hpeq⟩ := hp_pair p hp
      have hyw : y ≠ w := fun h => disjoint_left.mp hdisjYW (mem_inter.mp h1).2 (h ▸ hwW)
      have h1' : y = yp := by rcases (show y = w ∨ y = yp by simpa [hpeq] using (mem_inter.mp hyp).1) with rfl | rfl; exact (hyw rfl).elim; rfl
      exact (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h1).1)).2 (mem_image.mpr ⟨p, (mem_filter.mp hp).1, hpeq.trans (by rw [h1'])⟩)
    have hle6 : (nb E w ∩ Y).card + (pzA w).card ≤ 6 := by
      rw [← hAYw_card, ← card_union_of_disjoint hdisj_RY_AY, ← hY6]
      exact card_le_card (union_subset inter_subset_right (biUnion_subset.mpr fun _ _ => inter_subset_right))
    have hle_ac : (pzA w).card ≤ ac A w := card_le_card fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.2.1⟩
    have hle_F : (pzA w).card ≤ (used c A w ∩ Feff).card := by
      have hinj : Set.InjOn Prod.snd (pzA w : Set Entry) := fun p hp q hq heq => by
        have hp' := Finset.mem_coe.mp hp; have hq' := Finset.mem_coe.mp hq
        by_contra hne; exact disjoint_left.mp ((hA.2 p (mem_filter.mp hp').1 q (mem_filter.mp hq').1 hne).2 heq)
          (mem_filter.mp hp').2.2.1 (mem_filter.mp hq').2.2.1
      rw [← card_image_of_injOn hinj]
      exact card_le_card fun col hcol => by
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hcol
        exact mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2.2.1, rfl⟩), (mem_filter.mp hp).2.1⟩
    have hnot_x : ∀ (p : Entry), x ∈ p.1 → p ∉ pzA w := fun p hxp hp => by
      obtain ⟨y, hyY, hpeq⟩ := hp_pair p hp
      rw [hpeq] at hxp
      rcases (show x = w ∨ x = y by simpa using hxp) with h | h
      · exact hxW (h ▸ hwW)
      · exact hxY (h ▸ hyY)
    have hba0 : w = w0 → 1 + (pzA w).card ≤ ac A w ∧ 1 + (pzA w).card ≤ (used c A w ∩ Feff).card := by
      rintro rfl
      have h1 : 1 + (pzA w).card ≤ ac A w := by
        have hsub : insert ((({x, w} : B), i0) : Entry) (pzA w) ⊆ ai A w :=
          insert_subset (mem_filter.mpr ⟨hp0, by simp⟩) (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.2.1⟩)
        have hc' := card_le_card hsub; rw [card_insert_of_notMem (hnot_x _ (by simp))] at hc'; change (pzA w).card + 1 ≤ ac A w at hc'; omega
      have h2 : 1 + (pzA w).card ≤ (used c A w ∩ Feff).card := by
        have hinj : Set.InjOn Prod.snd (pzA w : Set Entry) := fun p hp q hq heq => by
          have hp' := Finset.mem_coe.mp hp; have hq' := Finset.mem_coe.mp hq
          by_contra hne; exact disjoint_left.mp ((hA.2 p (mem_filter.mp hp').1 q (mem_filter.mp hq').1 hne).2 heq)
            (mem_filter.mp hp').2.2.1 (mem_filter.mp hq').2.2.1
        have hi0_not : i0 ∉ (pzA w).image Prod.snd := fun h => by
          obtain ⟨p, hp, hpe⟩ := mem_image.mp h
          have hne : p ≠ (({x, w} : B), i0) := fun h' => hnot_x _ (by simp) (h' ▸ hp)
          exact disjoint_left.mp ((hA.2 p (mem_filter.mp hp).1 _ hp0 hne).2 hpe) (mem_filter.mp hp).2.2.1 (by simp)
        have hsub : insert i0 ((pzA w).image Prod.snd) ⊆ used c A w ∩ Feff :=
          insert_subset (mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨_, hp0, by simp, rfl⟩), mem_sdiff.mpr ⟨mem_univ i0, by simp [U2, hi02, hi03]⟩⟩)
            (fun col hcol => by obtain ⟨p, hp, rfl⟩ := mem_image.mp hcol; exact mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2.2.1, rfl⟩), (mem_filter.mp hp).2.1⟩)
        have hc' := card_le_card hsub; rw [card_insert_of_notMem hi0_not, card_image_of_injOn hinj] at hc'; omega
      exact ⟨h1, h2⟩
    have hba1 : w = w1 → 1 + (pzA w).card ≤ ac A w ∧ 1 + (pzA w).card ≤ (used c A w ∩ Feff).card := by
      rintro rfl
      have h1 : 1 + (pzA w).card ≤ ac A w := by
        have hsub : insert ((({x, w} : B), i1) : Entry) (pzA w) ⊆ ai A w :=
          insert_subset (mem_filter.mpr ⟨hp1, by simp⟩) (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.2.1⟩)
        have hc' := card_le_card hsub; rw [card_insert_of_notMem (hnot_x _ (by simp))] at hc'; change (pzA w).card + 1 ≤ ac A w at hc'; omega
      have h2 : 1 + (pzA w).card ≤ (used c A w ∩ Feff).card := by
        have hinj : Set.InjOn Prod.snd (pzA w : Set Entry) := fun p hp q hq heq => by
          have hp' := Finset.mem_coe.mp hp; have hq' := Finset.mem_coe.mp hq
          by_contra hne; exact disjoint_left.mp ((hA.2 p (mem_filter.mp hp').1 q (mem_filter.mp hq').1 hne).2 heq)
            (mem_filter.mp hp').2.2.1 (mem_filter.mp hq').2.2.1
        have hi1_not : i1 ∉ (pzA w).image Prod.snd := fun h => by
          obtain ⟨p, hp, hpe⟩ := mem_image.mp h
          have hne : p ≠ (({x, w} : B), i1) := fun h' => hnot_x _ (by simp) (h' ▸ hp)
          exact disjoint_left.mp ((hA.2 p (mem_filter.mp hp).1 _ hp1 hne).2 hpe) (mem_filter.mp hp).2.2.1 (by simp)
        have hsub : insert i1 ((pzA w).image Prod.snd) ⊆ used c A w ∩ Feff :=
          insert_subset (mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨_, hp1, by simp, rfl⟩), mem_sdiff.mpr ⟨mem_univ i1, by simp [U2, hi12, hi13]⟩⟩)
            (fun col hcol => by obtain ⟨p, hp, rfl⟩ := mem_image.mp hcol; exact mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2.2.1, rfl⟩), (mem_filter.mp hp).2.1⟩)
        have hc' := card_le_card hsub; rw [card_insert_of_notMem hi1_not, card_image_of_injOn hinj] at hc'; omega
      exact ⟨h1, h2⟩
    have hba2 : w = w2 → 1 + (pzA w).card ≤ ac A w := by
      rintro rfl
      have hsub : insert ((({x, w} : B), i2) : Entry) (pzA w) ⊆ ai A w :=
        insert_subset (mem_filter.mpr ⟨hp2, by simp⟩) (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.2.1⟩)
      have hc' := card_le_card hsub; rw [card_insert_of_notMem (hnot_x _ (by simp))] at hc'; change (pzA w).card + 1 ≤ ac A w at hc'; omega
    have hr5_cov : rdeg M A w = 5 → ∀ col ∉ used c A w, (nb E w ∩ Y).card + (pzA w).card ≤ (Y.filter fun y => col ∈ used c A y).card := by
      intro hr5 col hcw
      rw [← hAYw_card, ← card_union_of_disjoint hdisj_RY_AY]
      refine card_le_card fun y hy => ?_
      rcases mem_union.mp hy with h1 | h2
      · refine mem_filter.mpr ⟨(mem_inter.mp h1).2, ?_⟩
        by_contra hcy; exact suba1_no_add_contra hA hmin (mem_nb.mp (mem_inter.mp h1).1) hcw hcy
      · obtain ⟨p, hp, hyp⟩ := mem_biUnion.mp h2
        obtain ⟨yp, hyY, hpeq⟩ := hp_pair p hp
        have hyw : y ≠ w := fun h => disjoint_left.mp hdisjYW (mem_inter.mp hyp).2 (h ▸ hwW)
        have h1' : y = yp := by rcases (show y = w ∨ y = yp by simpa [hpeq] using (mem_inter.mp hyp).1) with rfl | rfl; exact (hyw rfl).elim; rfl
        subst h1'
        have hpy : (({w, y} : B), p.2) ∈ A := (Prod.ext hpeq.symm rfl : ({w, y}, p.2) = p) ▸ (mem_filter.mp hp).1
        exact mem_filter.mpr ⟨hyY, hswap_r5 w hwW y hyY p.2 (mem_filter.mp hp).2.1 hr5 hpy col hcw⟩
    exact ⟨hpos_r5, hle6, hba0, hba1, hba2, hle_ac, hle_F, hr5_cov⟩
  -- Per-vertex td, used, validW, uHi, forcedA bounds
  have hpop2_u : ∀ w : V, pop2 (uMask w) = (used c A w ∩ U2).card := fun w => by
    have hb := bit_mask2 (decide (i2 ∈ used c A w)) (decide (i3 ∈ used c A w))
    unfold pop2; rw [hb.2.1, hb.2.2]
    have h1 : (used c A w ∩ U2).card = ∑ j ∈ U2, if j ∈ used c A w then 1 else 0 := by
      exact sa1_inter_card_eq_sum _ _
    rw [h1, sum_pair hi23]
    by_cases c2 : i2 ∈ used c A w <;> by_cases c3 : i3 ∈ used c A w <;> simp [b2n, c2, c3]
  have hused_split : ∀ w : V, (used c A w).card = pop2 (uMask w) + (used c A w ∩ Feff).card := fun w => by
    rw [hpop2_u w]
    have hdisj : Disjoint (used c A w ∩ U2) (used c A w ∩ Feff) := by
      rw [disjoint_left]; intro col h1 h2; exact (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
    have heq : (used c A w ∩ U2) ∪ (used c A w ∩ Feff) = used c A w := by
      ext col; simp only [mem_union, mem_inter, Feff, mem_sdiff, mem_univ, true_and]; exact ⟨fun h => h.elim And.left And.left, fun h => if hu : col ∈ U2 then Or.inl ⟨h, hu⟩ else Or.inr ⟨h, hu⟩⟩
    rw [← card_union_of_disjoint hdisj, heq]
  have htd_0 : b2n (bit m2 0) ≤ td M w0 := by
    rw [hm2_bits.2.1, ← ti_card w0]; by_cases h : w0 ∈ B2.1
    · simp only [b2n, h, decide_true, ↓reduceIte]; exact Finset.one_le_card.mpr ⟨B2, mem_filter.mpr ⟨mem_attach _ _, h⟩⟩
    · simp only [b2n, h, decide_false, ↓reduceIte]; exact Nat.zero_le _
  have htd_1 : b2n (bit m2 1) ≤ td M w1 := by
    rw [hm2_bits.2.2.1, ← ti_card w1]; by_cases h : w1 ∈ B2.1
    · simp only [b2n, h, decide_true, ↓reduceIte]; exact Finset.one_le_card.mpr ⟨B2, mem_filter.mpr ⟨mem_attach _ _, h⟩⟩
    · simp only [b2n, h, decide_false, ↓reduceIte]; exact Nat.zero_le _
  have htd_30 : 1 + b2n (bit m2 3) ≤ td M w3 := by
    rw [hm2_bits.2.2.2.2.1, ← ti_card w3]
    have hne : Tx ≠ B2 := fun h => hi23 (hB2c.symm.trans (congrArg c h.symm |>.trans hTxc))
    by_cases h : w3 ∈ B2.1
    · have hsub : ({Tx, B2} : Finset ↑(Triples M)) ⊆ ti (M := M) w3 := by
        intro T hT; rcases (show T = Tx ∨ T = B2 by simpa using hT) with rfl | rfl
        · exact mem_filter.mpr ⟨mem_attach _ _, by rw [hTx_eq]; simp⟩
        · exact mem_filter.mpr ⟨mem_attach _ _, h⟩
      have := card_le_card hsub; rw [card_pair hne] at this; simp [b2n, h]; exact this
    · have h1 : 1 ≤ (ti (M := M) w3).card := Finset.one_le_card.mpr ⟨Tx, mem_filter.mpr ⟨mem_attach _ _, by rw [hTx_eq]; simp⟩⟩
      simp only [b2n, h, decide_false, ↓reduceIte, Nat.add_zero]; exact h1
  have htd_40 : 1 ≤ td M w4 := by
    rw [← ti_card w4]; exact Finset.one_le_card.mpr ⟨Tx, mem_filter.mpr ⟨mem_attach _ _, by rw [hTx_eq]; simp⟩⟩
  let td0 := b2n (bit m2 0); let td1 := b2n (bit m2 1); let td2 := 0
  let td3 := if csz3 == 1 then max (1 + b2n (bit m2 3)) 3 else 1 + b2n (bit m2 3)
  let td4 := if csz3 == 1 then 3 else 1
  have htd_3 : td3 ≤ td M w3 := by
    dsimp [td3]; split_ifs with h
    · have hc1 : csz3 = 1 := by simpa using h
      exact max_le htd_30 (hcsz3_props hc1).1
    · exact htd_30
  have htd_4 : td4 ≤ td M w4 := by
    dsimp [td4]; split_ifs with h
    · have hc1 : csz3 = 1 := by simpa using h
      exact (hcsz3_props hc1).2.1
    · exact htd_40
  let bu0 := b2n (bit m2 0); let bu1 := b2n (bit m2 1); let bu2 := 1
  let bu3 := 2 + b2n (bit m2 3); let bu4 := 2
  have hsub_u0 : sub2 bu0 u0 = true := by
    unfold sub2; rw [hu0_b.2.1, hu0_b.2.2]
    have hbu : bit bu0 0 = bit m2 0 ∧ bit bu0 1 = false := by dsimp [bu0]; cases bit m2 0 <;> decide
    rw [hbu.1, hbu.2, hm2_bits.2.1]; by_cases h : w0 ∈ B2.1
    · have hi2 : i2 ∈ used c A w0 := mem_union_left _ (mem_tc.mpr ⟨B2, h, hB2c⟩)
      simp [h, hi2]
    · simp [h]
  have hsub_u1 : sub2 bu1 u1 = true := by
    unfold sub2; rw [hu1_b.2.1, hu1_b.2.2]
    have hbu : bit bu1 0 = bit m2 1 ∧ bit bu1 1 = false := by dsimp [bu1]; cases bit m2 1 <;> decide
    rw [hbu.1, hbu.2, hm2_bits.2.2.1]; by_cases h : w1 ∈ B2.1
    · have hi2 : i2 ∈ used c A w1 := mem_union_left _ (mem_tc.mpr ⟨B2, h, hB2c⟩)
      simp [h, hi2]
    · simp [h]
  have hsub_u2 : sub2 bu2 u2 = true := by
    unfold sub2; rw [hu2_b.2.1, hu2_b.2.2]
    have hbu : bit bu2 0 = true ∧ bit bu2 1 = false := by decide
    have hi2 : i2 ∈ used c A w2 := mem_union_right _ (mem_pc.mpr ⟨_, hp2, by simp, rfl⟩)
    rw [hbu.1, hbu.2]; simp [hi2]
  have hsub_u3 : sub2 bu3 u3 = true := by
    unfold sub2; rw [hu3_b.2.1, hu3_b.2.2]
    have hbu : bit bu3 0 = bit m2 3 ∧ bit bu3 1 = true := by dsimp [bu3]; cases bit m2 3 <;> decide
    rw [hbu.1, hbu.2, hm2_bits.2.2.2.2.1]
    have h3 : i3 ∈ used c A w3 := mem_union_left _ (mem_tc.mpr ⟨Tx, by rw [hTx_eq]; simp, hTxc⟩)
    by_cases h : w3 ∈ B2.1
    · have hi2 : i2 ∈ used c A w3 := mem_union_left _ (mem_tc.mpr ⟨B2, h, hB2c⟩)
      simp [h, h3, hi2]
    · simp [h, h3]
  have hsub_u4 : sub2 bu4 u4 = true := by
    unfold sub2; rw [hu4_b.2.1, hu4_b.2.2]
    have hbu : bit bu4 0 = false ∧ bit bu4 1 = true := by decide
    have h3 : i3 ∈ used c A w4 := mem_union_left _ (mem_tc.mpr ⟨Tx, by rw [hTx_eq]; simp, hTxc⟩)
    rw [hbu.1, hbu.2]; simp [h3]
  have hpop2_bu : pop2 bu0 = b2n (bit m2 0) ∧ pop2 bu1 = b2n (bit m2 1) ∧ pop2 bu2 = 1 ∧
      pop2 bu3 = 1 + b2n (bit m2 3) ∧ pop2 bu4 = 1 := by
    refine ⟨?_, ?_, by decide, ?_, by decide⟩
    · dsimp [bu0]; cases bit m2 0 <;> decide
    · dsimp [bu1]; cases bit m2 1 <;> decide
    · dsimp [bu3]; cases bit m2 3 <;> decide
  have hmf2_ge : (if b2 == 0 then max p2 3 else p2) ≤ (used c A w2 ∩ Feff).card := by
    have hp2F := (hpz_props w2 (by simp [W])).2.2.2.2.2.2.1
    by_cases hr : rec2 = true
    · have hb : b2 = 1 := by simp [b2, b2n, hr]
      simp [hb]; exact hp2F
    · have hb : b2 = 0 := by simp [b2, b2n, hr]
      simp only [hb, beq_self_eq_true, ↓reduceIte]
      have hF0_in : F0 ⊆ used c A w2 ∩ Feff := fun f hf => mem_inter.mpr ⟨by
        by_contra hfw; exact hr (decide_eq_true ⟨f, hf, hfw⟩), hF0_sub hf⟩
      exact max_le hp2F ((by rw [← hF0_3]; exact card_le_card hF0_in))
  have huCap0 : (used c A w0).card ≤ 6 := by
    have := card_le_card (fun j hj => mem_erase.mpr ⟨fun h => hf0w (h ▸ hj), mem_univ j⟩ : used c A w0 ⊆ (univ : Finset I).erase f0)
    rw [card_erase_of_mem (mem_univ f0), card_univ, Fintype.card_fin] at this; exact this
  have huCap1 : (used c A w1).card ≤ 6 := by
    have := card_le_card (fun j hj => mem_erase.mpr ⟨fun h => hf1w (h ▸ hj), mem_univ j⟩ : used c A w1 ⊆ (univ : Finset I).erase f1)
    rw [card_erase_of_mem (mem_univ f1), card_univ, Fintype.card_fin] at this; exact this
  -- General validW & uHi lemma
  have hvw_ok : ∀ (w : V) (tdw buPop mf0 ew_w ba uCap pw rw : Nat),
      w ∈ W → rw = rdeg M A w → pw = (pzA w).card → ew_w = (nb E w ∩ W).card →
      tdw ≤ td M w → ba + pw ≤ ac A w → buPop + max mf0 pw ≤ (used c A w).card →
      (used c A w).card ≤ uCap →
      validW tdw buPop mf0 ew_w ba uCap pw rw = true ∧ (used c A w).card ≤ uHiW tdw uCap rw := by
    intro w tdw buPop mf0 ew_w ba uCap pw rw hwW hrw hpw hew htd hba huM huC
    subst hrw
    have hpd9 := pd_le_nine hM w
    have hdb := d_bound hM w
    have hsp := residual_split hA w
    have huc := used_card hc hA w
    have hru := rdeg_add_used_le_ten hM hc hA w
    have hr6w := hr6 A hA hmin w
    have hpartw := hnbE_part w hwW
    have h6 := (hpz_props w hwW).2.1
    have hu7 : (used c A w).card ≤ 7 := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
    have hac_le : ac A w ≤ min (9 - rdeg M A w) (min 9 (11 - 2 * tdw) - rdeg M A w) := by omega
    have hu2 : 2 * (used c A w).card ≤ 11 - rdeg M A w + ac A w := by omega
    have huHi : (used c A w).card ≤ uHiW tdw uCap (rdeg M A w) := by unfold uHiW; dsimp only; omega
    refine ⟨?_, huHi⟩
    unfold validW
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩
  have hmf_all :
      (1 + p0) ≤ (used c A w0 ∩ Feff).card ∧
      (1 + p1) ≤ (used c A w1 ∩ Feff).card ∧
      (if b2 == 0 then max p2 3 else p2) ≤ (used c A w2 ∩ Feff).card ∧
      p3 ≤ (used c A w3 ∩ Feff).card ∧
      p4 ≤ (used c A w4 ∩ Feff).card :=
    ⟨((hpz_props w0 (by simp [W])).2.2.1 rfl).2,
     ((hpz_props w1 (by simp [W])).2.2.2.1 rfl).2,
     hmf2_ge,
     (hpz_props w3 (by simp [W])).2.2.2.2.2.2.1,
     (hpz_props w4 (by simp [W])).2.2.2.2.2.2.1⟩
  have hbu_le_u : pop2 bu0 ≤ pop2 u0 ∧ pop2 bu1 ≤ pop2 u1 ∧ pop2 bu2 ≤ pop2 u2 ∧ pop2 bu3 ≤ pop2 u3 ∧ pop2 bu4 ≤ pop2 u4 :=
    ⟨pop2_le_of_sub2 hsub_u0, pop2_le_of_sub2 hsub_u1, pop2_le_of_sub2 hsub_u2, pop2_le_of_sub2 hsub_u3, pop2_le_of_sub2 hsub_u4⟩
  have hv0 := hvw_ok w0 td0 (b2n (bit m2 0)) (1 + p0) (degW ew 0) 1 6 p0 r0 (by simp [W]) rfl rfl he0_eq htd_0
    ((hpz_props w0 (by simp [W])).2.2.1 rfl).1 (by rw [hused_split w0]; change _ ≤ pop2 u0 + _; omega) huCap0
  have hv1 := hvw_ok w1 td1 (b2n (bit m2 1)) (1 + p1) (degW ew 1) 1 6 p1 r1 (by simp [W]) rfl rfl he1_eq htd_1
    ((hpz_props w1 (by simp [W])).2.2.2.1 rfl).1 (by rw [hused_split w1]; change _ ≤ pop2 u1 + _; omega) huCap1
  have hv2 := hvw_ok w2 td2 1 (if b2 == 0 then 3 else 0) (degW ew 2) 1 7 p2 r2 (by simp [W]) rfl rfl he2_eq (Nat.zero_le _)
    ((hpz_props w2 (by simp [W])).2.2.2.2.1 rfl)
    (by rw [hused_split w2]; change _ ≤ pop2 u2 + _; cases hb : b2 == 0 <;> simp [hb] at hmf2_ge ⊢ <;> omega)
    ((card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin]))
  have hv3 := hvw_ok w3 td3 (1 + b2n (bit m2 3)) 0 (degW ew 3) 0 7 p3 r3 (by simp [W]) rfl rfl he3_eq htd_3
    (by have := (hpz_props w3 (by simp [W])).2.2.2.2.2.1; omega) (by rw [hused_split w3]; change _ ≤ pop2 u3 + _; omega)
    ((card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin]))
  have hv4 := hvw_ok w4 td4 1 0 (degW ew 4) 0 7 p4 r4 (by simp [W]) rfl rfl he4_eq htd_4
    (by have := (hpz_props w4 (by simp [W])).2.2.2.2.2.1; omega) (by rw [hused_split w4]; change _ ≤ pop2 u4 + _; omega)
    ((card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin]))
  -- Edge coverage: {u, v} ∈ E ⇒ used(u) ∪ used(v) = univ ⇒ or2 = 3 ∧ 7 ≤ |used(u)| + |used(v)|
  have hedge_cov : ∀ {u v : V}, ({u, v} : B) ∈ E →
      or2 (uMask u) (uMask v) = 3 ∧ 7 ≤ (used c A u).card + (used c A v).card := fun {u v} huv => by
    have hfull : used c A u ∪ used c A v = univ := by
      ext col; simp only [mem_union, mem_univ, iff_true]
      by_contra h; push_neg at h; exact suba1_no_add_contra hA hmin huv h.1 h.2
    have h7 : 7 ≤ (used c A u).card + (used c A v).card := by
      have := card_union_le (used c A u) (used c A v); rw [hfull, card_univ, Fintype.card_fin] at this; exact this
    have hu_b := bit_mask2 (decide (i2 ∈ used c A u)) (decide (i3 ∈ used c A u))
    have hv_b := bit_mask2 (decide (i2 ∈ used c A v)) (decide (i3 ∈ used c A v))
    have h2 : i2 ∈ used c A u ∨ i2 ∈ used c A v := mem_union.mp (hfull ▸ mem_univ i2)
    have h3 : i3 ∈ used c A u ∨ i3 ∈ used c A v := mem_union.mp (hfull ▸ mem_univ i3)
    refine ⟨?_, h7⟩
    unfold or2; rw [hu_b.2.1, hu_b.2.2, hv_b.2.1, hv_b.2.2]
    rcases h2 with h2u | h2v <;> rcases h3 with h3u | h3v
    · simp [b2n, h2u, h3u]
    · simp [b2n, h2u, h3v]
    · simp [b2n, h2v, h3u]
    · simp [b2n, h2v, h3v]
  -- Forced A-edges: fA_w = pop2 (diff2 (diff2 u_w bu_w) csz2)
  let csz2 := csz2_0 + (if csz3 == 2 then 2 else 0)
  have hcsz2_b : bit csz2 0 = decide (2 ≤ csz c i2) ∧ bit csz2 1 = decide (2 ≤ csz c i3) := by
    have h01 : csz2 = b2n (decide (2 ≤ csz c i2)) + 2 * b2n (decide (2 ≤ csz c i3)) := by
      dsimp [csz2, csz2_0, csz3]
      by_cases h3 : csz c i3 = 1
      · have : ¬ 2 ≤ csz c i3 := by omega
        simp [h3, this, b2n]
      · have hpos3 := hpos i3; have : 2 ≤ csz c i3 := by omega
        simp [h3, this, b2n]
    rw [h01]
    have hb := bit_mask2 (decide (2 ≤ csz c i2)) (decide (2 ≤ csz c i3))
    exact ⟨hb.2.1, hb.2.2⟩
  have hforcedA : ∀ (w : V) (buw ba : Nat), w ∈ W →
      (bit buw 0 = false → w ∉ B2.1) → (bit buw 1 = false → w ∉ Tx.1) →
      (ba = 1 → w = w0 ∨ w = w1 ∨ w = w2) → (ba = 0 ∨ ba = 1) →
      (ba = 1 → w = w2 → bit buw 0 = true) →
      ba + (pzA w).card + pop2 (diff2 (diff2 (uMask w) buw) csz2) ≤ ac A w := by
    intro w buw ba hwW hbu0 hbu1 hbaW hba01 hbw2
    have hbw := bit_mask2 (decide (i2 ∈ used c A w)) (decide (i3 ∈ used c A w))
    let fSet : Finset I :=
      (if bit (uMask w) 0 && !bit buw 0 && !bit csz2 0 then {i2} else ∅) ∪
      (if bit (uMask w) 1 && !bit buw 1 && !bit csz2 1 then {i3} else ∅)
    have hfSet_card : fSet.card = pop2 (diff2 (diff2 (uMask w) buw) csz2) := by
      have hdisj : Disjoint (if bit (uMask w) 0 && !bit buw 0 && !bit csz2 0 then ({i2} : Finset I) else ∅)
          (if bit (uMask w) 1 && !bit buw 1 && !bit csz2 1 then {i3} else ∅) := by
        split_ifs <;> simp [hi23]
      rw [card_union_of_disjoint hdisj]
      have hcard_i (p : Bool) (z : I) : (if p = true then ({z} : Finset I) else ∅).card = b2n p := by cases p <;> simp [b2n]
      have hb0 (a b : Bool) : bit (b2n a + b2n b * 2) 0 = a := by cases a <;> cases b <;> decide
      have hb1 (a b : Bool) : bit (b2n a + b2n b * 2) 1 = b := by cases a <;> cases b <;> decide
      rw [hcard_i, hcard_i]; simp only [pop2, diff2, hb0, hb1]
    have hfSet_pc : fSet ⊆ pc A w := fun col hcol => by
      rcases mem_union.mp hcol with h0 | h1
      · split_ifs at h0 with hc0
        · rw [mem_singleton.mp h0]
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc0
          have hu2 : i2 ∈ used c A w := of_decide_eq_true (hbw.2.1 ▸ hc0.1.1)
          have hnot_tc : i2 ∉ tc c w := fun ht => by
            obtain ⟨T, hwT, hTc⟩ := mem_tc.mp ht
            have h1 : csz c i2 = 1 := by have := hpos i2; have : ¬ 2 ≤ csz c i2 := of_decide_eq_false (hcsz2_b.1 ▸ hc0.2); omega
            obtain ⟨Z, hZ⟩ := card_eq_one.mp h1
            have hTZ : T = Z := mem_singleton.mp (hZ ▸ mem_filter.mpr ⟨mem_attach _ _, hTc⟩)
            have hBZ : B2 = Z := mem_singleton.mp (hZ ▸ mem_filter.mpr ⟨mem_attach _ _, hB2c⟩)
            exact hbu0 hc0.1.2 ((hTZ.trans hBZ.symm) ▸ hwT)
          rcases mem_union.mp hu2 with ht | hp'; exact (hnot_tc ht).elim; exact hp'
        · simp at h0
      · split_ifs at h1 with hc1
        · rw [mem_singleton.mp h1]
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc1
          have hu3 : i3 ∈ used c A w := of_decide_eq_true (hbw.2.2 ▸ hc1.1.1)
          have hnot_tc : i3 ∉ tc c w := fun ht => by
            obtain ⟨T, hwT, hTc⟩ := mem_tc.mp ht
            have h1' : csz c i3 = 1 := by have := hpos i3; have : ¬ 2 ≤ csz c i3 := of_decide_eq_false (hcsz2_b.2 ▸ hc1.2); omega
            obtain ⟨Z, hZ⟩ := card_eq_one.mp h1'
            have hTZ : T = Z := mem_singleton.mp (hZ ▸ mem_filter.mpr ⟨mem_attach _ _, hTc⟩)
            have hBZ : Tx = Z := mem_singleton.mp (hZ ▸ mem_filter.mpr ⟨mem_attach _ _, hTxc⟩)
            exact hbu1 hc1.1.2 ((hTZ.trans hBZ.symm) ▸ hwT)
          rcases mem_union.mp hu3 with ht | hp'; exact (hnot_tc ht).elim; exact hp'
        · simp at h1
    have hfSet_U2 : fSet ⊆ U2 := fun col hcol => by
      rcases mem_union.mp hcol with h0 | h1
      · split_ifs at h0; rw [mem_singleton.mp h0]; simp [U2]; simp at h0
      · split_ifs at h1; rw [mem_singleton.mp h1]; simp [U2]; simp at h1
    let pSet : Finset I := (pzA w).image Prod.snd
    have hpSet_card : pSet.card = (pzA w).card := card_image_of_injOn (show Set.InjOn Prod.snd (pzA w : Set Entry) from fun p hp q hq heq => by
      have hp' := Finset.mem_coe.mp hp; have hq' := Finset.mem_coe.mp hq
      by_contra hne; exact disjoint_left.mp ((hA.2 p (mem_filter.mp hp').1 q (mem_filter.mp hq').1 hne).2 heq)
        (mem_filter.mp hp').2.2.1 (mem_filter.mp hq').2.2.1)
    have hpSet_pc : pSet ⊆ pc A w := fun col hcol => by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hcol; exact mem_pc.mpr ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2.2.1, rfl⟩
    have hpSet_Feff : pSet ⊆ Feff := fun col hcol => by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hcol; exact (mem_filter.mp hp).2.1
    have hdisj_fp : Disjoint fSet pSet := by
      rw [disjoint_left]; intro col h1 h2; exact (mem_sdiff.mp (hpSet_Feff h2)).2 (hfSet_U2 h1)
    have hpc_le_ac : (pc A w).card ≤ ac A w := card_image_le
    rcases hba01 with rfl | rfl
    · have hle := (card_le_card (union_subset hfSet_pc hpSet_pc)).trans hpc_le_ac
      rw [card_union_of_disjoint hdisj_fp, hfSet_card, hpSet_card] at hle; omega
    · rcases hbaW rfl with rfl | rfl | rfl
      · have hi0_pc : i0 ∈ pc A w := mem_pc.mpr ⟨_, hp0, by simp, rfl⟩
        have hi0_not_f : i0 ∉ fSet := fun h => by have := hfSet_U2 h; simp [U2, hi02, hi03] at this
        have hi0_not_p : i0 ∉ pSet := fun h => by
          obtain ⟨p, hp, hpe⟩ := mem_image.mp h
          have hne : p ≠ (({x, w} : B), i0) := fun h' => by
            have h1 := (mem_filter.mp (h' ▸ hp)).2.2.2
            have : ({x, w} : B) ∩ Y = ∅ := by ext u; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]; rintro ⟨rfl | rfl, hu⟩; exact hxY hu; exact disjoint_left.mp hdisjYW hu (by simp [W])
            rw [this, card_empty] at h1; omega
          exact disjoint_left.mp ((hA.2 p (mem_filter.mp hp).1 _ hp0 hne).2 hpe) (mem_filter.mp hp).2.2.1 (by simp)
        have hle := (card_le_card (insert_subset hi0_pc (union_subset hfSet_pc hpSet_pc))).trans hpc_le_ac
        rw [card_insert_of_notMem (by simp [hi0_not_f, hi0_not_p]), card_union_of_disjoint hdisj_fp, hfSet_card, hpSet_card] at hle; omega
      · have hi1_pc : i1 ∈ pc A w := mem_pc.mpr ⟨_, hp1, by simp, rfl⟩
        have hi1_not_f : i1 ∉ fSet := fun h => by have := hfSet_U2 h; simp [U2, hi12, hi13] at this
        have hi1_not_p : i1 ∉ pSet := fun h => by
          obtain ⟨p, hp, hpe⟩ := mem_image.mp h
          have hne : p ≠ (({x, w} : B), i1) := fun h' => by
            have h1 := (mem_filter.mp (h' ▸ hp)).2.2.2
            have : ({x, w} : B) ∩ Y = ∅ := by ext u; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]; rintro ⟨rfl | rfl, hu⟩; exact hxY hu; exact disjoint_left.mp hdisjYW hu (by simp [W])
            rw [this, card_empty] at h1; omega
          exact disjoint_left.mp ((hA.2 p (mem_filter.mp hp).1 _ hp1 hne).2 hpe) (mem_filter.mp hp).2.2.1 (by simp)
        have hle := (card_le_card (insert_subset hi1_pc (union_subset hfSet_pc hpSet_pc))).trans hpc_le_ac
        rw [card_insert_of_notMem (by simp [hi1_not_f, hi1_not_p]), card_union_of_disjoint hdisj_fp, hfSet_card, hpSet_card] at hle; omega
      · have hi2_pc : i2 ∈ pc A w := mem_pc.mpr ⟨_, hp2, by simp, rfl⟩
        have hi2_not_f : i2 ∉ fSet := fun h => by
          rcases mem_union.mp h with h0 | h1
          · split_ifs at h0 with hc0
            · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc0; have := hbw2 rfl rfl; rw [this] at hc0; simp at hc0
            · simp at h0
          · split_ifs at h1; exact hi23 (mem_singleton.mp h1); simp at h1
        have hi2_not_p : i2 ∉ pSet := fun h => (mem_sdiff.mp (hpSet_Feff h)).2 (by simp [U2])
        have hle := (card_le_card (insert_subset hi2_pc (union_subset hfSet_pc hpSet_pc))).trans hpc_le_ac
        rw [card_insert_of_notMem (by simp [hi2_not_f, hi2_not_p]), card_union_of_disjoint hdisj_fp, hfSet_card, hpSet_card] at hle; omega
  -- Y5 and eAY setup
  let AYFeff := A.filter fun p => p.2 ∈ Feff ∧ (p.1 ∩ Y).card = 2
  let Y5 : B := Y.filter fun y => ∃ f ∈ Feff, ∃ y' ∈ Y, (({y, y'} : B), f) ∈ A
  let nY5 := Y5.card
  let eAY := AYFeff.card
  have hY5_sub : Y5 ⊆ Y := filter_subset _ _
  have hY5_p : ∀ y ∈ Y5, rdeg M A y = 5 ∧ ac A y = 4 ∧ used c A y = Feff := fun y hy => by
    obtain ⟨hyY, f, hf, y', hy'Y, hp⟩ := mem_filter.mp hy
    exact hy5_props y hyY y' hy'Y f hf hp
  have hnY5_le6 : nY5 ≤ 6 := hY6 ▸ card_le_card hY5_sub
  have hnY5_ne1 : nY5 ≠ 1 := fun h1 => by
    obtain ⟨y, hy⟩ := card_eq_one.mp h1
    have hym : y ∈ Y5 := (by rw [hy]; exact mem_singleton_self y)
    obtain ⟨hyY, f, hf, y', hy'Y, hp⟩ := mem_filter.mp hym
    have hy'5 : y' ∈ Y5 := mem_filter.mpr ⟨hy'Y, f, hf, y, hyY, by
      have : (({y', y} : B), f) = (({y, y'} : B), f) := Prod.ext (Finset.pair_comm y' y) rfl
      exact this ▸ hp⟩
    rw [hy, mem_singleton] at hy'5
    exact mem_pair_ne (hA.1 _ hp).1 hy'5.symm
  have hAYF_sub_Y5 : ∀ p ∈ AYFeff, p.1 ⊆ Y5 := fun p hp v hv => by
    obtain ⟨hpA, hpf, hc2⟩ := mem_filter.mp hp
    have hp2 := pair2 (hA.1 p hpA).1
    have hpY : p.1 ⊆ Y := eq_of_subset_of_card_le inter_subset_left (by rw [hp2, hc2]) ▸ inter_subset_right
    obtain ⟨v', hvv', hpeq⟩ := ends hp2 hv
    refine mem_filter.mpr ⟨hpY hv, p.2, hpf, v', hpY (hpeq ▸ by simp), ?_⟩
    have : (({v, v'} : B), p.2) = p := Prod.ext hpeq.symm rfl
    exact this ▸ hpA
  have hAYF_bounds : (nY5 = 0 → eAY = 0) ∧ (0 < nY5 → (nY5 + 1) / 2 ≤ eAY ∧ eAY ≤ c2 nY5 ∧ eAY ≤ 2 * nY5) := by
    have h2e_le : 2 * eAY ≤ 4 * nY5 := by
      have h1 : 2 * eAY = ∑ p ∈ AYFeff, (p.1 ∩ Y5).card := by
        rw [sum_congr rfl fun p hp => by rw [inter_eq_left.mpr (hAYF_sub_Y5 p hp), pair2 (hA.1 p (mem_filter.mp hp).1).1],
            sum_const, smul_eq_mul, mul_comm]
      have h2 : ∑ p ∈ AYFeff, (p.1 ∩ Y5).card = ∑ y ∈ Y5, (AYFeff.filter fun p => y ∈ p.1).card := by
        calc ∑ p ∈ AYFeff, (p.1 ∩ Y5).card
            = ∑ p ∈ AYFeff, ∑ y ∈ Y5, if y ∈ p.1 then 1 else 0 := sum_congr rfl fun p _ => sa1_inter_card_eq_sum _ _
          _ = ∑ y ∈ Y5, ∑ p ∈ AYFeff, if y ∈ p.1 then 1 else 0 := sum_comm
          _ = _ := sum_congr rfl fun y _ => (sa1_filter_card_eq_sum _ _).symm
      have h3 : ∑ y ∈ Y5, (AYFeff.filter fun p => y ∈ p.1).card ≤ ∑ y ∈ Y5, ac A y :=
        sum_le_sum fun y _ => card_le_card fun p hp => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
      have h4 : ∑ y ∈ Y5, ac A y = 4 * nY5 := by
        rw [sum_congr rfl fun y hy => (hY5_p y hy).2.1, sum_const, smul_eq_mul, mul_comm]
      omega
    have hn_le_2e : nY5 ≤ 2 * eAY := by
      have hsub : Y5 ⊆ AYFeff.biUnion fun p => p.1 := fun y hy => by
        obtain ⟨hyY, f, hf, y', hy'Y, hp⟩ := mem_filter.mp hy
        have hyy' : y ≠ y' := mem_pair_ne (hA.1 _ hp).1
        refine mem_biUnion.mpr ⟨(({y, y'} : B), f), mem_filter.mpr ⟨hp, hf, ?_⟩, by simp⟩
        rw [inter_eq_left.mpr (insert_subset hyY (singleton_subset_iff.mpr hy'Y)), card_pair hyy']
      calc nY5 ≤ (AYFeff.biUnion fun p => p.1).card := card_le_card hsub
        _ ≤ ∑ p ∈ AYFeff, p.1.card := card_biUnion_le
        _ = 2 * eAY := by rw [sum_congr rfl fun p hp => pair2 (hA.1 p (mem_filter.mp hp).1).1, sum_const, smul_eq_mul, mul_comm]
    have he_le_c2 : eAY ≤ c2 nY5 := by
      let H : Finset B := AYFeff.image Prod.fst
      have hinj : Set.InjOn Prod.fst (AYFeff : Set Entry) := fun p hp q hq heq => by
        have hp' := Finset.mem_coe.mp hp; have hq' := Finset.mem_coe.mp hq
        by_contra hne; exact (hA.2 p (mem_filter.mp hp').1 q (mem_filter.mp hq').1 hne).1 heq
      have hlinH : Linear H := fun a ha b hb hab => by
        obtain ⟨pa, hpa, rfl⟩ := mem_image.mp ha; obtain ⟨pb, hpb, rfl⟩ := mem_image.mp hb
        exact QuadFrame.linear hL pa.1 (QuadCore.subset hM (mem_filter.mp (hA.1 pa (mem_filter.mp hpa).1).1).1)
          pb.1 (QuadCore.subset hM (mem_filter.mp (hA.1 pb (mem_filter.mp hpb).1).1).1) hab
      have hsum := sum_choose_two_inter_le hlinH Y5
      rw [← c2_eq_choose, sum_image (fun p hp q hq h => hinj hp hq h)] at hsum
      have h1 : ∑ p ∈ AYFeff, (p.1 ∩ Y5).card.choose 2 = eAY := by
        rw [sum_congr rfl fun p hp => by rw [inter_eq_left.mpr (hAYF_sub_Y5 p hp), pair2 (hA.1 p (mem_filter.mp hp).1).1],
            sum_const, smul_eq_mul]; exact Nat.mul_one eAY
      rw [h1] at hsum; exact hsum
    exact ⟨fun h0 => by omega, fun _ => ⟨by omega, he_le_c2, by omega⟩⟩
  -- Check checkUm = true
  have hcheckUm : checkUm m2 csz3 ew b2 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 csz2_0 = true := by
    let e0 := degW ew 0; let e1 := degW ew 1; let e2 := degW ew 2; let e3 := degW ew 3; let e4 := degW ew 4
    let nw0 := r0 - e0; let nw1 := r1 - e1; let nw2 := r2 - e2; let nw3 := r3 - e3; let nw4 := r4 - e4
    let cap0 := min 9 (11 - 2 * td0); let cap1 := min 9 (11 - 2 * td1); let cap2 := min 9 (11 - 2 * td2)
    let cap3 := min 9 (11 - 2 * td3); let cap4 := min 9 (11 - 2 * td4)
    let ma0 := min (9 - r0) (cap0 - r0); let ma1 := min (9 - r1) (cap1 - r1); let ma2 := min (9 - r2) (cap2 - r2)
    let ma3 := min (9 - r3) (cap3 - r3); let ma4 := min (9 - r4) (cap4 - r4)
    let mf0 := 1 + p0; let mf1 := 1 + p1; let mf2 := if b2 == 0 then max p2 3 else p2; let mf3 := p3; let mf4 := p4
    let uh0 := min 7 (min (10 - r0) (min 6 ((11 - r0 + ma0) / 2)))
    let uh1 := min 7 (min (10 - r1) (min 6 ((11 - r1 + ma1) / 2)))
    let uh2 := min 7 (min (10 - r2) ((11 - r2 + ma2) / 2))
    let uh3 := min 7 (min (10 - r3) ((11 - r3 + ma3) / 2))
    let uh4 := min 7 (min (10 - r4) ((11 - r4 + ma4) / 2))
    let fA0 := pop2 (diff2 (diff2 u0 bu0) csz2)
    let fA1 := pop2 (diff2 (diff2 u1 bu1) csz2)
    let fA2 := pop2 (diff2 (diff2 u2 bu2) csz2)
    let fA3 := pop2 (diff2 (diff2 u3 bu3) csz2)
    let fA4 := pop2 (diff2 (diff2 u4 bu4) csz2)
    let uM0 := pop2 u0 + mf0; let uM1 := pop2 u1 + mf1; let uM2 := pop2 u2 + mf2
    let uM3 := pop2 u3 + mf3; let uM4 := pop2 u4 + mf4
    let na0 := max (1 + p0 + fA0) (2 * uM0 + r0 - 11)
    let na1 := max (1 + p1 + fA1) (2 * uM1 + r1 - 11)
    let na2 := max (1 + p2 + fA2) (2 * uM2 + r2 - 11)
    let na3 := max (p3 + fA3) (2 * uM3 + r3 - 11)
    let na4 := max (p4 + fA4) (2 * uM4 + r4 - 11)
    have hnw_eq : nw0 = (nb E w0 ∩ Y).card ∧ nw1 = (nb E w1 ∩ Y).card ∧ nw2 = (nb E w2 ∩ Y).card ∧
        nw3 = (nb E w3 ∩ Y).card ∧ nw4 = (nb E w4 ∩ Y).card := by
      have h0 := hnbE_part w0 (by simp [W]); have h1 := hnbE_part w1 (by simp [W])
      have h2 := hnbE_part w2 (by simp [W]); have h3 := hnbE_part w3 (by simp [W]); have h4 := hnbE_part w4 (by simp [W])
      omega
    have hna_le_ac : na0 ≤ ac A w0 ∧ na1 ≤ ac A w1 ∧ na2 ≤ ac A w2 ∧ na3 ≤ ac A w3 ∧ na4 ≤ ac A w4 := by
      have hf0 := hforcedA w0 bu0 1 (by simp [W])
        (fun h => by have hb : bit bu0 0 = bit m2 0 := by dsimp [bu0]; cases bit m2 0 <;> decide
                     rw [hb, hm2_bits.2.1] at h; exact of_decide_eq_false h)
        (fun _ => by rw [hTx_eq]; simp [hw0x, hw03, hw04]) (fun _ => Or.inl rfl) (Or.inr rfl) (fun _ h => (hw02 h).elim)
      have hf1 := hforcedA w1 bu1 1 (by simp [W])
        (fun h => by have hb : bit bu1 0 = bit m2 1 := by dsimp [bu1]; cases bit m2 1 <;> decide
                     rw [hb, hm2_bits.2.2.1] at h; exact of_decide_eq_false h)
        (fun _ => by rw [hTx_eq]; simp [hw1x, hw13, hw14]) (fun _ => Or.inr (Or.inl rfl)) (Or.inr rfl) (fun _ h => (hw12 h).elim)
      have hf2 := hforcedA w2 bu2 1 (by simp [W]) (fun h => by simp [bu2, bit] at h)
        (fun _ => by rw [hTx_eq]; simp [hw2x, hw23, hw24]) (fun _ => Or.inr (Or.inr rfl)) (Or.inr rfl) (fun _ _ => by decide)
      have hf3 := hforcedA w3 bu3 0 (by simp [W])
        (fun h => by have hb : bit bu3 0 = bit m2 3 := by dsimp [bu3]; cases bit m2 3 <;> decide
                     rw [hb, hm2_bits.2.2.2.2.1] at h; exact of_decide_eq_false h)
        (fun h => by have hb : bit bu3 1 = true := by dsimp [bu3]; cases bit m2 3 <;> decide
                     rw [hb] at h; simp at h)
        (fun h => by omega) (Or.inl rfl) (fun h => by omega)
      have hf4 := hforcedA w4 bu4 0 (by simp [W]) (fun _ => hw4B2) (fun h => by simp [bu4, bit] at h)
        (fun h => by omega) (Or.inl rfl) (fun h => by omega)
      have h2u : ∀ w : V, 2 * (used c A w).card + rdeg M A w - 11 ≤ ac A w := fun w => by
        have := d_bound hM w; have := residual_split hA w; have := used_card hc hA w; omega
      have hu0 := hused_split w0; have hu1 := hused_split w1; have hu2 := hused_split w2
      have hu3 := hused_split w3; have hu4 := hused_split w4
      have h0' := h2u w0; have h1' := h2u w1; have h2' := h2u w2; have h3' := h2u w3; have h4' := h2u w4
      have hm0 : mf0 ≤ (used c A w0 ∩ Feff).card := hmf_all.1
      have hm1 : mf1 ≤ (used c A w1 ∩ Feff).card := hmf_all.2.1
      have hm2 : mf2 ≤ (used c A w2 ∩ Feff).card := hmf_all.2.2.1
      have hm3 : mf3 ≤ (used c A w3 ∩ Feff).card := hmf_all.2.2.2.1
      have hm4 : mf4 ≤ (used c A w4 ∩ Feff).card := hmf_all.2.2.2.2
      refine ⟨by dsimp only [na0, uM0, u0, r0, p0, fA0]; clear * - hf0 hu0 h0' hm0; omega,
              by dsimp only [na1, uM1, u1, r1, p1, fA1]; clear * - hf1 hu1 h1' hm1; omega,
              by dsimp only [na2, uM2, u2, r2, p2, fA2]; clear * - hf2 hu2 h2' hm2; omega,
              by dsimp only [na3, uM3, u3, r3, p3, fA3]; clear * - hf3 hu3 h3' hm3; omega,
              by dsimp only [na4, uM4, u4, r4, p4, fA4]; clear * - hf4 hu4 h4' hm4; omega⟩
    have hac_le_ma : ac A w0 ≤ ma0 ∧ ac A w1 ≤ ma1 ∧ ac A w2 ≤ ma2 ∧ ac A w3 ≤ ma3 ∧ ac A w4 ≤ ma4 := by
      have hle : ∀ w tdw, tdw ≤ td M w → ac A w ≤ min (9 - rdeg M A w) (min 9 (11 - 2 * tdw) - rdeg M A w) := fun w tdw htd => by
        have := pd_le_nine hM w; have := d_bound hM w; have := residual_split hA w; omega
      exact ⟨hle w0 td0 htd_0, hle w1 td1 htd_1, hle w2 td2 (Nat.zero_le _), hle w3 td3 htd_3, hle w4 td4 htd_4⟩
    have huM_le_uh : uM0 ≤ uh0 ∧ uM1 ≤ uh1 ∧ uM2 ≤ uh2 ∧ uM3 ≤ uh3 ∧ uM4 ≤ uh4 := by
      have hu0 := hused_split w0; have hu1 := hused_split w1; have hu2 := hused_split w2
      have hu3 := hused_split w3; have hu4 := hused_split w4
      have hm0 : mf0 ≤ (used c A w0 ∩ Feff).card := hmf_all.1
      have hm1 : mf1 ≤ (used c A w1 ∩ Feff).card := hmf_all.2.1
      have hm2 : mf2 ≤ (used c A w2 ∩ Feff).card := hmf_all.2.2.1
      have hm3 : mf3 ≤ (used c A w3 ∩ Feff).card := hmf_all.2.2.2.1
      have hm4 : mf4 ≤ (used c A w4 ∩ Feff).card := hmf_all.2.2.2.2
      exact ⟨le_trans (by dsimp only [uM0, u0]; clear * - hu0 hm0; omega) (uHiW_6_eq td0 r0 ▸ hv0.2),
             le_trans (by dsimp only [uM1, u1]; clear * - hu1 hm1; omega) (uHiW_6_eq td1 r1 ▸ hv1.2),
             le_trans (by dsimp only [uM2, u2]; clear * - hu2 hm2; omega) (uHiW_7_eq td2 r2 ▸ hv2.2),
             le_trans (by dsimp only [uM3, u3]; clear * - hu3 hm3; omega) (uHiW_7_eq td3 r3 ▸ hv3.2),
             le_trans (by dsimp only [uM4, u4]; clear * - hu4 hm4; omega) (uHiW_7_eq td4 r4 ▸ hv4.2)⟩
    have hokU :
        (sub2 bu0 u0 && sub2 bu1 u1 && sub2 bu2 u2 && sub2 bu3 u3 && sub2 bu4 u4 &&
         uM0 ≤ uh0 && uM1 ≤ uh1 && uM2 ≤ uh2 && uM3 ≤ uh3 && uM4 ≤ uh4 &&
         na0 ≤ ma0 && na1 ≤ ma1 && na2 ≤ ma2 && na3 ≤ ma3 && na4 ≤ ma4) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub_u0, hsub_u1⟩, hsub_u2⟩, hsub_u3⟩, hsub_u4⟩,
        huM_le_uh.1⟩, huM_le_uh.2.1⟩, huM_le_uh.2.2.1⟩, huM_le_uh.2.2.2.1⟩, huM_le_uh.2.2.2.2⟩,
        hna_le_ac.1.trans hac_le_ma.1⟩, hna_le_ac.2.1.trans hac_le_ma.2.1⟩, hna_le_ac.2.2.1.trans hac_le_ma.2.2.1⟩, hna_le_ac.2.2.2.1.trans hac_le_ma.2.2.2.1⟩, hna_le_ac.2.2.2.2.trans hac_le_ma.2.2.2.2⟩
    have hokE :
        ((!bit ew 0 || or2 u0 u1 == 3) && (!bit ew 1 || or2 u0 u2 == 3) &&
         (!bit ew 2 || or2 u0 u3 == 3) && (!bit ew 3 || or2 u0 u4 == 3) &&
         (!bit ew 4 || or2 u1 u2 == 3) && (!bit ew 5 || or2 u1 u3 == 3) &&
         (!bit ew 6 || or2 u1 u4 == 3) && (!bit ew 7 || or2 u2 u3 == 3) &&
         (!bit ew 8 || or2 u2 u4 == 3)) = true := by
      have mk : ∀ {k : Nat} {a b : V}, bit ew k = decide (({a, b} : B) ∈ E) →
          (!bit ew k || or2 (uMask a) (uMask b) == 3) = true := by
        intro k a b hbk; rw [hbk]; by_cases h : ({a, b} : B) ∈ E; simp [h, (hedge_cov h).1]; simp [h]
      simp only [Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨mk hew_bits.2.2.2.2.2.2.1, mk hew_bits.2.2.2.2.2.2.2.1⟩,
        mk hew_bits.2.2.2.2.2.2.2.2.1⟩, mk hew_bits.2.2.2.2.2.2.2.2.2.1⟩,
        mk hew_bits.2.2.2.2.2.2.2.2.2.2.1⟩, mk hew_bits.2.2.2.2.2.2.2.2.2.2.2.1⟩,
        mk hew_bits.2.2.2.2.2.2.2.2.2.2.2.2.1⟩, mk hew_bits.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
        mk hew_bits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    -- req0, req1, covMin, and coverage of Y by U2
    let nv0 := nw0 + (if r0 == 5 then p0 else 0); let nv1 := nw1 + (if r1 == 5 then p1 else 0)
    let nv2 := nw2 + (if r2 == 5 then p2 else 0); let nv3 := nw3 + (if r3 == 5 then p3 else 0); let nv4 := nw4 + (if r4 == 5 then p4 else 0)
    have hcov_nv : ∀ (w : V) (ci : Nat) (col : I) (nvw : Nat), w ∈ W →
        nvw = (nb E w ∩ Y).card + (if rdeg M A w == 5 then (pzA w).card else 0) →
        (ci = 0 ∧ col = i2 ∨ ci = 1 ∧ col = i3) → bit (uMask w) ci = false →
        nvw ≤ (Y.filter fun y => col ∈ used c A y).card := by
      intro w ci col nvw hwW hnvw hci hbf
      have hbw := bit_mask2 (decide (i2 ∈ used c A w)) (decide (i3 ∈ used c A w))
      have hcw : col ∉ used c A w := by
        rcases hci with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hbw.2.1] at hbf; exact of_decide_eq_false hbf
        · rw [hbw.2.2] at hbf; exact of_decide_eq_false hbf
      by_cases hr5 : rdeg M A w = 5
      · rw [hnvw, show (rdeg M A w == 5) = true by simp [hr5], if_pos rfl]
        exact (hpz_props w hwW).2.2.2.2.2.2.2 hr5 col hcw
      · rw [hnvw, show (rdeg M A w == 5) = false by simp [hr5], if_neg Bool.false_ne_true, Nat.add_zero]
        exact card_le_card fun y hy => mem_filter.mpr ⟨(mem_inter.mp hy).2, by
          by_contra hcy; exact suba1_no_add_contra hA hmin (mem_nb.mp (mem_inter.mp hy).1) hcw hcy⟩
    have hb2_Y : b2 = 1 → ∀ y ∈ Y, i2 ∈ used c A y := fun hb1 y hyY => by
      have hr : rec2 = true := by dsimp [b2, b2n] at hb1; cases h : rec2 <;> simp [h] at hb1 ⊢
      obtain ⟨f2, hf2F0, hf2w⟩ := of_decide_eq_true hr
      have hf2x : f2 ∉ used c A x := by rw [hux_eq]; exact (mem_sdiff.mp hf2F0).2
      obtain ⟨hD, hrem, _, hphi, hi2x, hoth⟩ := recolor_preserve_phi hA hp2 hf2x hf2w
      by_contra hi2y
      exact suba1_no_add_contra hD (fun F hF => hphi.symm ▸ hmin F hF) (by rw [hrem]; exact mem_nb.mp hyY) hi2x
        (by rw [hoth y (fun h => hxY (h ▸ hyY)) (fun h => disjoint_left.mp hdisjYW hyY (h ▸ by simp [W]))]; exact hi2y)
    let req := reqW u0 u1 u2 u3 u4 nv0 nv1 nv2 nv3 nv4
    have hreq_le : ∀ (ci : Nat) (col : I) (init : Nat), (ci = 0 ∧ col = i2 ∨ ci = 1 ∧ col = i3) →
        init ≤ (Y.filter fun y => col ∈ used c A y).card → req ci init ≤ (Y.filter fun y => col ∈ used c A y).card := by
      intro ci col init hci hinit
      dsimp only [req]; unfold reqW
      have step : ∀ (w : V) (nvw acc : Nat), w ∈ W →
          nvw = (nb E w ∩ Y).card + (if rdeg M A w == 5 then (pzA w).card else 0) →
          acc ≤ (Y.filter fun y => col ∈ used c A y).card →
          (if !bit (uMask w) ci then max acc nvw else acc) ≤ (Y.filter fun y => col ∈ used c A y).card := fun w nvw acc hwW hnvw hacc => by
        by_cases hb : bit (uMask w) ci = false
        · simp [hb]; exact ⟨hacc, hcov_nv w ci col nvw hwW hnvw hci hb⟩
        · have hb' : bit (uMask w) ci = true := Bool.eq_true_of_not_eq_false hb
          simp [hb']; exact hacc
      exact step w4 nv4 _ (by simp [W]) (by dsimp only [nv4]; rw [hnw_eq.2.2.2.2])
        (step w3 nv3 _ (by simp [W]) (by dsimp only [nv3]; rw [hnw_eq.2.2.2.1])
          (step w2 nv2 _ (by simp [W]) (by dsimp only [nv2]; rw [hnw_eq.2.2.1])
            (step w1 nv1 _ (by simp [W]) (by dsimp only [nv1]; rw [hnw_eq.2.1])
              (step w0 nv0 init (by simp [W]) (by dsimp only [nv0]; rw [hnw_eq.1]) hinit))))
    let req0 := req 0 (if b2 == 1 then 6 else 0)
    let req1 := req 1 0
    have hcov2_le : max req0 (3 - pop5 m2) ≤ (Y.filter fun y => i2 ∈ used c A y).card := by
      refine max_le (hreq_le 0 i2 _ (Or.inl ⟨rfl, rfl⟩) ?_) ?_
      · by_cases hb : b2 = 1
        · simp [hb]; rw [filter_true_of_mem (hb2_Y hb), hY6]
        · simp [hb]
      · exact ht2m_le.trans (card_le_card fun y hy => mem_filter.mpr ⟨(mem_inter.mp hy).2, mem_union_left _ (mem_tc.mpr ⟨B2, (mem_inter.mp hy).1, hB2c⟩)⟩)
    have hcov3_le : req1 ≤ (Y.filter fun y => i3 ∈ used c A y).card :=
      hreq_le 1 i3 0 (Or.inr ⟨rfl, rfl⟩) (Nat.zero_le _)
    have hreq0_6 : req0 ≤ 6 := (le_max_left _ _).trans (hcov2_le.trans ((card_le_card (filter_subset _ _)).trans_eq hY6))
    have hreq1_6 : req1 ≤ 6 := hcov3_le.trans ((card_le_card (filter_subset _ _)).trans_eq hY6)
    let covMin := max req0 (3 - pop5 m2) + req1
    let sumRU2 := (r0 + uM0 + nw0) + (r1 + uM1 + nw1) + (r2 + uM2 + nw2) + (r3 + uM3 + nw3) + (r4 + uM4 + nw4)
    let P := p0 + p1 + p2 + p3 + p4
    let eRYW := nw0 + nw1 + nw2 + nw3 + nw4
    let mpF := b2n (0 < p0) + b2n (0 < p1) + b2n (0 < p2) + b2n (0 < p3) + b2n (0 < p4)
    let spW := (r0 + na0 + nw0 + p0) + (r1 + na1 + nw1 + p1) + (r2 + na2 + nw2 + p2) +
               (r3 + na3 + nw3 + p3) + (r4 + na4 + nw4 + p4)
    -- Double-counting remaining edges on Y and Y5
    let EY5 : Finset B := E.filter fun e => (e ∩ Y5).card = 1 ∧ (e ∩ (Y \ Y5)).card = 1
    let Z : B := (Y \ Y5).filter fun z => ∃ y ∈ Y5, ({y, z} : B) ∈ E
    have hnoY5_Y5 : ∀ y1 ∈ Y5, ∀ y2 ∈ Y5, ({y1, y2} : B) ∉ E := fun y1 hy1 y2 hy2 he => by
      have hu : used c A y1 ∪ used c A y2 = univ := by
        ext col; simp only [mem_union, mem_univ, iff_true]; by_contra h; push_neg at h; exact suba1_no_add_contra hA hmin he h.1 h.2
      rw [(hY5_p y1 hy1).2.2, (hY5_p y2 hy2).2.2, union_self] at hu
      have := congrArg Finset.card hu; rw [hFeff_5, card_univ, Fintype.card_fin] at this; omega
    have hY5_W_u3 : ∀ w ∈ W, ∀ y ∈ Y5, ({w, y} : B) ∈ E → uMask w = 3 := fun w _ y hy he => by
      have hu : used c A w ∪ Feff = univ := by
        rw [← (hY5_p y hy).2.2]; ext col; simp only [mem_union, mem_univ, iff_true]
        by_contra h; push_neg at h; exact suba1_no_add_contra hA hmin he h.1 h.2
      have h2 : i2 ∈ used c A w := by
        have := mem_union.mp (hu ▸ mem_univ i2)
        rcases this with h | h; exact h; exact ((mem_sdiff.mp h).2 (by simp [U2])).elim
      have h3 : i3 ∈ used c A w := by
        have := mem_union.mp (hu ▸ mem_univ i3)
        rcases this with h | h; exact h; exact ((mem_sdiff.mp h).2 (by simp [U2])).elim
      dsimp [uMask]; simp [b2n, h2, h3]
    let maxRY5W :=
      (if u0 == 3 then min nY5 nw0 else 0) + (if u1 == 3 then min nY5 nw1 else 0) +
      (if u2 == 3 then min nY5 nw2 else 0) + (if u3 == 3 then min nY5 nw3 else 0) +
      (if u4 == 3 then min nY5 nw4 else 0)
    let needY5 := 4 * nY5 - maxRY5W
    have hEY5_ge : needY5 ≤ EY5.card := by
      have hsum4 : 4 * nY5 = ∑ y ∈ Y5, ((nb E y ∩ W).card + (nb E y ∩ (Y \ Y5)).card) := by
        calc 4 * nY5 = ∑ y ∈ Y5, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ = ∑ y ∈ Y5, ((nb E y ∩ W).card + (nb E y ∩ (Y \ Y5)).card) := sum_congr rfl fun y hy => by
              have h5 : (nb E y).card = 5 := by rw [hnbE_card y, (hY5_p y hy).1]
              have hx_in : x ∈ nb E y := by rw [mem_nb, Finset.pair_comm]; exact mem_nb.mp (hY5_sub hy)
              have heq : nb E y = insert x ((nb E y ∩ W) ∪ (nb E y ∩ (Y \ Y5))) := by
                ext u; simp only [mem_insert, mem_union, mem_inter, mem_sdiff]; constructor
                · intro hu; rcases mem_insert.mp ((by rw [hpart]; exact mem_univ u)) with rfl | hYW
                  · exact Or.inl rfl
                  · rcases mem_union.mp hYW with hY | hW
                    · by_cases hu5 : u ∈ Y5
                      · exact (hnoY5_Y5 y hy u hu5 (mem_nb.mp hu)).elim
                      · exact Or.inr (Or.inr ⟨hu, hY, hu5⟩)
                    · exact Or.inr (Or.inl ⟨hu, hW⟩)
                · rintro (rfl | ⟨hu, _⟩ | ⟨hu, _⟩); exact hx_in; exact hu; exact hu
              rw [heq, card_insert_of_notMem (by simp [hxW, hxY]),
                  card_union_of_disjoint (hdisjYW.symm.mono inter_subset_right (inter_subset_right.trans sdiff_subset))] at h5
              omega
      have hW_le : ∑ y ∈ Y5, (nb E y ∩ W).card ≤ maxRY5W := by
        have hswap : ∑ y ∈ Y5, (nb E y ∩ W).card = ∑ w ∈ W, (nb E w ∩ Y5).card := by
          calc ∑ y ∈ Y5, (nb E y ∩ W).card
              = ∑ y ∈ Y5, ∑ w ∈ W, if ({w, y} : B) ∈ E then 1 else 0 := sum_congr rfl fun y _ => by
                  have hfw : nb E y ∩ W = W.filter fun w => ({w, y} : B) ∈ E := by ext w; simp [mem_nb, Finset.pair_comm, and_comm]
                  rw [hfw, card_eq_sum_ones, sum_filter]
            _ = ∑ w ∈ W, ∑ y ∈ Y5, if ({w, y} : B) ∈ E then 1 else 0 := sum_comm
            _ = ∑ w ∈ W, (nb E w ∩ Y5).card := sum_congr rfl fun w _ => by
                  have hfy : nb E w ∩ Y5 = Y5.filter fun y => ({w, y} : B) ∈ E := by ext y; simp only [mem_inter, mem_filter, mem_nb, and_comm]
                  rw [hfy, card_eq_sum_ones]; exact (sum_filter (s := Y5) (p := fun y => ({w, y} : B) ∈ E) (f := fun _ => 1)).symm
        rw [hswap]
        have hpt : ∀ w ∈ W, (nb E w ∩ Y5).card ≤ if uMask w == 3 then min nY5 (nb E w ∩ Y).card else 0 := fun w hwW => by
          by_cases hne : (nb E w ∩ Y5).card = 0
          · rw [hne]; exact Nat.zero_le _
          · obtain ⟨y, hy⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
            have hu3 := hY5_W_u3 w hwW y (mem_inter.mp hy).2 (mem_nb.mp (mem_inter.mp hy).1)
            simp only [hu3, beq_self_eq_true, ↓reduceIte]
            exact le_min (card_le_card inter_subset_right) (card_le_card (inter_subset_inter_left hY5_sub))
        have hsumW := sum_le_sum hpt
        simp only [W, sum_insert (show w0 ∉ ({w1, w2, w3, w4} : B) by simp [hw01, hw02, hw03, hw04]),
          sum_insert (show w1 ∉ ({w2, w3, w4} : B) by simp [hw12, hw13, hw14]),
          sum_insert (show w2 ∉ ({w3, w4} : B) by simp [hw23, hw24]),
          sum_insert (show w3 ∉ ({w4} : B) by simp [hw34]), sum_singleton] at hsumW ⊢
        rw [← hnw_eq.1, ← hnw_eq.2.1, ← hnw_eq.2.2.1, ← hnw_eq.2.2.2.1, ← hnw_eq.2.2.2.2] at hsumW
        dsimp only [maxRY5W, u0, u1, u2, u3, u4]; clear * - hsumW; omega
      have hEY5_eq : ∑ y ∈ Y5, (nb E y ∩ (Y \ Y5)).card = EY5.card := by
        have h1 : ∀ y ∈ Y5, (nb E y ∩ (Y \ Y5)).card = (EY5.filter fun e => y ∈ e).card := fun y hy => by
          refine card_bij (fun z _ => ({y, z} : B)) ?_ ?_ ?_
          · intro z hz; obtain ⟨hyz, hzY, hz5⟩ := by simpa only [mem_inter, mem_sdiff] using hz
            have hne : y ≠ z := fun h => hz5 (h ▸ hy)
            refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_nb.mp hyz, ?_, ?_⟩, by simp⟩
            · have : ({y, z} : B) ∩ Y5 = {y} := by ext u; simp only [mem_inter, mem_insert, mem_singleton]; constructor; rintro ⟨rfl | rfl, hu⟩; rfl; exact (hz5 hu).elim; rintro rfl; exact ⟨Or.inl rfl, hy⟩
              rw [this, card_singleton]
            · have : ({y, z} : B) ∩ (Y \ Y5) = {z} := by ext u; simp only [mem_inter, mem_insert, mem_singleton, mem_sdiff]; constructor; rintro ⟨rfl | rfl, hu, hu5⟩; exact (hu5 hy).elim; rfl; rintro rfl; exact ⟨Or.inr rfl, hzY, hz5⟩
              rw [this, card_singleton]
          · intro z1 hz1 z2 hz2 heq
            have hz1n : z1 ≠ y := fun h => (mem_sdiff.mp (mem_inter.mp hz1).2).2 (h ▸ hy)
            have : z1 ∈ ({y, z2} : B) := heq ▸ by simp
            rcases (show z1 = y ∨ z1 = z2 by simpa using this) with rfl | rfl; exact (hz1n rfl).elim; rfl
          · intro e he; obtain ⟨heE, hye⟩ := mem_filter.mp he; obtain ⟨heE', hc1, hc2⟩ := mem_filter.mp heE
            obtain ⟨z, hz⟩ := card_eq_one.mp hc2; have hzin : z ∈ e ∩ (Y \ Y5) := (by rw [hz]; exact mem_singleton_self z)
            have hyz : y ≠ z := fun h => (mem_sdiff.mp (mem_inter.mp hzin).2).2 (h ▸ hy)
            have heeq : e = {y, z} := (eq_of_subset_of_card_le (insert_subset hye (singleton_subset_iff.mpr (mem_inter.mp hzin).1))
              (by rw [card_pair hyz, pair2 (mem_sdiff.mp heE').1])).symm
            exact ⟨z, mem_inter.mpr ⟨mem_nb.mpr (heeq ▸ heE'), (mem_inter.mp hzin).2⟩, heeq.symm⟩
        rw [sum_congr rfl h1]
        calc ∑ y ∈ Y5, (EY5.filter fun e => y ∈ e).card
            = ∑ y ∈ Y5, ∑ e ∈ EY5, if y ∈ e then 1 else 0 := sum_congr rfl fun y _ => sa1_filter_card_eq_sum _ _
          _ = ∑ e ∈ EY5, ∑ y ∈ Y5, if y ∈ e then 1 else 0 := sum_comm
          _ = ∑ e ∈ EY5, (e ∩ Y5).card := sum_congr rfl fun e _ => (sa1_inter_card_eq_sum _ _).symm
          _ = EY5.card := by rw [sum_congr rfl fun e he => (mem_filter.mp he).2.1, sum_const, smul_eq_mul, mul_one]
      rw [sum_add_distrib, hEY5_eq] at hsum4; omega
    -- Z properties (|used(z)| = 7, rdeg(z) ≤ 3, ac(z) ≥ 4 + deg_{Y5}(z))
    have hZ_props : ∀ z ∈ Z, (used c A z).card = 7 ∧ rdeg M A z ≤ 3 ∧
        (nb E z ∩ Y5).card ≤ min nY5 2 ∧ 4 + (nb E z ∩ Y5).card ≤ ac A z := fun z hz => by
      obtain ⟨hzs, y, hy5, hyz⟩ := mem_filter.mp hz
      have hzY : z ∈ Y := (mem_sdiff.mp hzs).1
      have hfull : used c A z = univ := by
        ext col; simp only [mem_univ, iff_true]
        by_cases hF : col ∈ Feff
        · exact hfullY z hzY col hF
        · by_contra hcz; exact suba1_no_add_contra hA hmin hyz (by rw [(hY5_p y hy5).2.2]; exact hF) hcz
      have hu7 : (used c A z).card = 7 := by rw [hfull, card_univ, Fintype.card_fin]
      have hru := rdeg_add_used_le_ten hM hc hA z
      have hdb := d_bound hM z; have hsp := residual_split hA z; have huc := used_card hc hA z
      have hx_in : x ∈ nb E z := by rw [mem_nb, Finset.pair_comm]; exact mem_nb.mp hzY
      have hx_not5 : x ∉ nb E z ∩ Y5 := fun h => hxY (hY5_sub (mem_inter.mp h).2)
      have hd_le : (nb E z ∩ Y5).card + 1 ≤ rdeg M A z := by
        rw [← hnbE_card z]
        have := card_le_card (insert_subset hx_in inter_subset_left : insert x (nb E z ∩ Y5) ⊆ nb E z)
        rw [card_insert_of_notMem hx_not5] at this; omega
      exact ⟨hu7, by omega, le_min (card_le_card inter_subset_right) (by omega), by omega⟩
    have hEY5_Z : EY5.card = ∑ z ∈ Z, (nb E z ∩ Y5).card := by
      have h1 : ∀ z ∈ Z, (nb E z ∩ Y5).card = (EY5.filter fun e => z ∈ e).card := fun z hz => by
        have hzs := (mem_filter.mp hz).1
        refine card_bij (fun y _ => ({y, z} : B)) ?_ ?_ ?_
        · intro y hy; obtain ⟨hzy, hy5⟩ := mem_inter.mp hy
          have hne : y ≠ z := fun h => (mem_sdiff.mp hzs).2 (h ▸ hy5)
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨by rw [Finset.pair_comm]; exact mem_nb.mp hzy, ?_, ?_⟩, by simp⟩
          · have : ({y, z} : B) ∩ Y5 = {y} := by ext u; simp only [mem_inter, mem_insert, mem_singleton]; constructor; rintro ⟨rfl | rfl, hu⟩; rfl; exact ((mem_sdiff.mp hzs).2 hu).elim; rintro rfl; exact ⟨Or.inl rfl, hy5⟩
            rw [this, card_singleton]
          · have : ({y, z} : B) ∩ (Y \ Y5) = {z} := by ext u; simp only [mem_inter, mem_insert, mem_singleton, mem_sdiff]; constructor; rintro ⟨rfl | rfl, hu, hu5⟩; exact (hu5 hy5).elim; rfl; rintro rfl; exact ⟨Or.inr rfl, (mem_sdiff.mp hzs).1, (mem_sdiff.mp hzs).2⟩
            rw [this, card_singleton]
        · intro y1 hy1 y2 hy2 heq
          have hy1n : y1 ≠ z := fun h => (mem_sdiff.mp hzs).2 (h ▸ (mem_inter.mp hy1).2)
          have : y1 ∈ ({y2, z} : B) := heq ▸ by simp
          rcases (show y1 = y2 ∨ y1 = z by simpa using this) with rfl | rfl; rfl; exact (hy1n rfl).elim
        · intro e he; obtain ⟨heE, hze⟩ := mem_filter.mp he; obtain ⟨heE', hc1, _⟩ := mem_filter.mp heE
          obtain ⟨y, hy⟩ := card_eq_one.mp hc1; have hyin : y ∈ e ∩ Y5 := (by rw [hy]; exact mem_singleton_self y)
          have hyz : y ≠ z := fun h => (mem_sdiff.mp hzs).2 (h ▸ (mem_inter.mp hyin).2)
          have heeq : e = {y, z} := (eq_of_subset_of_card_le (insert_subset (mem_inter.mp hyin).1 (singleton_subset_iff.mpr hze))
            (by rw [card_pair hyz, pair2 (mem_sdiff.mp heE').1])).symm
          exact ⟨y, mem_inter.mpr ⟨mem_nb.mpr (by rw [Finset.pair_comm]; exact heeq ▸ heE'), (mem_inter.mp hyin).2⟩, heeq.symm⟩
      rw [sum_congr rfl h1]; symm
      calc ∑ z ∈ Z, (EY5.filter fun e => z ∈ e).card
          = ∑ z ∈ Z, ∑ e ∈ EY5, if z ∈ e then 1 else 0 := sum_congr rfl fun z _ => sa1_filter_card_eq_sum _ _
        _ = ∑ e ∈ EY5, ∑ z ∈ Z, if z ∈ e then 1 else 0 := sum_comm
        _ = ∑ e ∈ EY5, (e ∩ Z).card := sum_congr rfl fun e _ => (sa1_inter_card_eq_sum _ _).symm
        _ = EY5.card := by
            rw [sum_congr rfl fun e he => ?_, sum_const, smul_eq_mul, mul_one]
            obtain ⟨heE, hc1, hc2⟩ := mem_filter.mp he
            obtain ⟨y, hy⟩ := card_eq_one.mp hc1; have hyin : y ∈ e ∩ Y5 := (by rw [hy]; exact mem_singleton_self y)
            obtain ⟨z, hz⟩ := card_eq_one.mp hc2; have hzin : z ∈ e ∩ (Y \ Y5) := (by rw [hz]; exact mem_singleton_self z)
            have hyz : y ≠ z := fun h => (mem_sdiff.mp (mem_inter.mp hzin).2).2 (h ▸ (mem_inter.mp hyin).2)
            have heeq : e = {y, z} := (eq_of_subset_of_card_le (insert_subset (mem_inter.mp hyin).1 (singleton_subset_iff.mpr (mem_inter.mp hzin).1))
              (by rw [card_pair hyz, pair2 (mem_sdiff.mp heE).1])).symm
            have hzZ : z ∈ Z := mem_filter.mpr ⟨(mem_inter.mp hzin).2, y, (mem_inter.mp hyin).2, heeq ▸ heE⟩
            have : e ∩ Z = {z} := by
              ext u; simp only [mem_inter, mem_singleton]; constructor
              · rintro ⟨hue, huZ⟩; rw [heeq] at hue
                rcases (show u = y ∨ u = z by simpa using hue) with rfl | rfl
                · exact ((mem_sdiff.mp (mem_filter.mp huZ).1).2 (mem_inter.mp hyin).2).elim
                · rfl
              · rintro rfl; exact ⟨(mem_inter.mp hzin).1, hzZ⟩
            rw [this, card_singleton]
    have hneed_cap : needY5 ≤ min nY5 2 * (6 - nY5) := by
      have hZ_le : Z.card ≤ 6 - nY5 := by
        have := card_le_card (filter_subset _ _ : Z ⊆ Y \ Y5); rw [card_sdiff_of_subset hY5_sub, hY6] at this; exact this
      have hsum := sum_le_sum fun z hz => (hZ_props z hz).2.2.1
      rw [sum_const, smul_eq_mul, mul_comm, ← hEY5_Z] at hsum
      have hmul := Nat.mul_le_mul_left (min nY5 2) hZ_le; omega
    have hZ_ge : (needY5 + 1) / 2 ≤ Z.card := by
      have hsum := sum_le_sum fun z hz => (hZ_props z hz).2.2.1.trans (Nat.min_le_right _ _)
      rw [sum_const, smul_eq_mul, ← hEY5_Z] at hsum; omega
    -- sumAcY lower bound
    let minZ := (needY5 + 1) / 2
    let sumAcY := max (P + 2 * eAY) (4 * nY5 + 4 * minZ + needY5)
    have hAF_partW : (A.filter fun p => p.2 ∈ Feff ∧ (p.1 ∩ Y).card = 1).card = P := by
      let AF1 := A.filter fun p => p.2 ∈ Feff ∧ (p.1 ∩ Y).card = 1
      have h1 : ∀ p ∈ AF1, (p.1 ∩ W).card = 1 := fun p hp => by
        obtain ⟨hpA, _, hc1⟩ := mem_filter.mp hp
        have hxnp : x ∉ p.1 := fun hxp => by
          obtain ⟨v, _, hpeq⟩ := ends (pair2 (hA.1 p hpA).1) hxp; rw [hpeq] at hc1
          have hvY : v ∈ Y := by by_contra hvY; have : ({x, v} : B) ∩ Y = ∅ := by ext u; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]; rintro ⟨rfl | rfl, hu⟩; exact hxY hu; exact hvY hu
                                 rw [this, card_empty] at hc1; omega
          exact (mem_sdiff.mp (mem_nb.mp hvY)).2 (mem_image.mpr ⟨p, hpA, hpeq⟩)
        have heq : p.1 = (p.1 ∩ Y) ∪ (p.1 ∩ W) := by
          ext v; simp only [mem_union, mem_inter]; constructor
          · intro hv; rcases mem_insert.mp ((by rw [hpart]; exact mem_univ v)) with rfl | hYW; exact (hxnp hv).elim
            rcases mem_union.mp hYW with hY | hW; exact Or.inl ⟨hv, hY⟩; exact Or.inr ⟨hv, hW⟩
          · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
        have hp2 := pair2 (hA.1 p hpA).1; rw [heq, card_union_of_disjoint (hdisjYW.mono inter_subset_right inter_subset_right)] at hp2; omega
      calc AF1.card = ∑ p ∈ AF1, (p.1 ∩ W).card := by rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_one]
        _ = ∑ p ∈ AF1, ∑ w ∈ W, if w ∈ p.1 then 1 else 0 := sum_congr rfl fun p _ => sa1_inter_card_eq_sum _ _
        _ = ∑ w ∈ W, ∑ p ∈ AF1, if w ∈ p.1 then 1 else 0 := sum_comm
        _ = ∑ w ∈ W, (pzA w).card := sum_congr rfl fun w _ => by
              rw [← sum_filter, card_eq_sum_ones]; congr 1; ext p; simp only [mem_filter, AF1, pzA]; exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h4, h3⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h4⟩, h3⟩⟩
        _ = P := by
              simp only [W, sum_insert (show w0 ∉ ({w1, w2, w3, w4} : B) by simp [hw01, hw02, hw03, hw04]),
                sum_insert (show w1 ∉ ({w2, w3, w4} : B) by simp [hw12, hw13, hw14]),
                sum_insert (show w2 ∉ ({w3, w4} : B) by simp [hw23, hw24]),
                sum_insert (show w3 ∉ ({w4} : B) by simp [hw34]), sum_singleton]; omega
    have hsumAcY_le : sumAcY ≤ ∑ y ∈ Y, ac A y := by
      refine max_le ?_ ?_
      · let AF1 := A.filter fun p => p.2 ∈ Feff ∧ (p.1 ∩ Y).card = 1
        have hdisj : Disjoint AF1 AYFeff := by rw [disjoint_left]; intro p h1 h2; have := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2.2; omega
        have htot : P + 2 * eAY = ∑ p ∈ AF1 ∪ AYFeff, (p.1 ∩ Y).card := by
          have s1 : ∑ p ∈ AF1, (p.1 ∩ Y).card = P := by
            rw [sum_congr rfl fun p hp => (mem_filter.mp hp).2.2, sum_const, smul_eq_mul, mul_one, hAF_partW]
          have s2 : ∑ p ∈ AYFeff, (p.1 ∩ Y).card = 2 * eAY := by
            rw [sum_congr rfl fun p hp => (mem_filter.mp hp).2.2, sum_const, smul_eq_mul, mul_comm]
          rw [sum_union hdisj, s1, s2]
        rw [htot]
        calc ∑ p ∈ AF1 ∪ AYFeff, (p.1 ∩ Y).card
            = ∑ p ∈ AF1 ∪ AYFeff, ∑ y ∈ Y, if y ∈ p.1 then 1 else 0 := sum_congr rfl fun p _ => sa1_inter_card_eq_sum _ _
          _ = ∑ y ∈ Y, ∑ p ∈ AF1 ∪ AYFeff, if y ∈ p.1 then 1 else 0 := sum_comm
          _ ≤ ∑ y ∈ Y, ac A y := sum_le_sum fun y _ => by
                rw [← sum_filter, ← card_eq_sum_ones]
                exact card_le_card fun p hp => mem_filter.mpr ⟨by rcases mem_union.mp (mem_filter.mp hp).1 with h1 | h2; exact (mem_filter.mp h1).1; exact (mem_filter.mp h2).1, (mem_filter.mp hp).2⟩
      · have hdisj : Disjoint Y5 Z := disjoint_sdiff_self_right.mono_right (filter_subset _ _)
        have hsub : Y5 ∪ Z ⊆ Y := union_subset hY5_sub ((filter_subset _ _).trans sdiff_subset)
        have h1 : 4 * nY5 + (4 * Z.card + EY5.card) ≤ ∑ y ∈ Y5 ∪ Z, ac A y := by
          rw [sum_union hdisj, sum_congr rfl fun y hy => (hY5_p y hy).2.1, sum_const, smul_eq_mul, mul_comm, hEY5_Z]
          have h2 : ∑ z ∈ Z, (4 + (nb E z ∩ Y5).card) ≤ ∑ z ∈ Z, ac A z := sum_le_sum fun z hz => (hZ_props z hz).2.2.2
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm] at h2; omega
        exact le_trans (by omega) (h1.trans (sum_le_sum_of_subset hsub))
    -- Remaining degree sum on Y: 6 + eRYW + 2 * EY5.card ≤ ∑ y ∈ Y, rdeg M A y
    have hY_rdeg : 6 + eRYW + 2 * EY5.card ≤ ∑ y ∈ Y, rdeg M A y := by
      have h1 : ∀ y ∈ Y, 1 + (nb E y ∩ W).card + (EY5.filter fun e => y ∈ e).card ≤ rdeg M A y := fun y hyY => by
        rw [← hnbE_card y]
        let SY : B := (EY5.filter fun e => y ∈ e).biUnion fun e => e.erase y
        have hSY_card : SY.card = (EY5.filter fun e => y ∈ e).card := by
          have hpw : ((EY5.filter fun e => y ∈ e) : Set B).PairwiseDisjoint (fun e => e.erase y) := fun e1 h1 e2 h2 h12 => by
            change Disjoint _ _; rw [disjoint_left]; intro u hu1 hu2
            have hne : u ≠ y := (mem_erase.mp hu1).1
            have he1 := pair2 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h1).1).1).1
            have he2 := pair2 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h2).1).1).1
            have h1' : e1 = {u, y} := (eq_of_subset_of_card_le (insert_subset (mem_erase.mp hu1).2 (singleton_subset_iff.mpr (mem_filter.mp h1).2)) (by rw [card_pair hne, he1])).symm
            have h2' : e2 = {u, y} := (eq_of_subset_of_card_le (insert_subset (mem_erase.mp hu2).2 (singleton_subset_iff.mpr (mem_filter.mp h2).2)) (by rw [card_pair hne, he2])).symm
            exact h12 (h1'.trans h2'.symm)
          rw [card_biUnion hpw, sum_congr rfl fun e he => show (e.erase y).card = 1 by
            rw [card_erase_of_mem (mem_filter.mp he).2, pair2 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp he).1).1).1],
            sum_const, smul_eq_mul, mul_one]
        have hSY_sub_Y : SY ⊆ Y := biUnion_subset.mpr fun e he u hu => by
          obtain ⟨heE, _⟩ := mem_filter.mp he; obtain ⟨heE', hc1, hc2⟩ := mem_filter.mp heE
          obtain ⟨a, ha⟩ := card_eq_one.mp hc1; have hain : a ∈ e ∩ Y5 := (by rw [ha]; exact mem_singleton_self a)
          obtain ⟨b, hb⟩ := card_eq_one.mp hc2; have hbin : b ∈ e ∩ (Y \ Y5) := (by rw [hb]; exact mem_singleton_self b)
          have hab : a ≠ b := fun h => (mem_sdiff.mp (mem_inter.mp hbin).2).2 (h ▸ (mem_inter.mp hain).2)
          have heeq : e = {a, b} := (eq_of_subset_of_card_le (insert_subset (mem_inter.mp hain).1 (singleton_subset_iff.mpr (mem_inter.mp hbin).1))
            (by rw [card_pair hab, pair2 (mem_sdiff.mp heE').1])).symm
          rw [heeq] at hu; rcases (show u = a ∨ u = b by simpa using (mem_erase.mp hu).2) with rfl | rfl
          · exact hY5_sub (mem_inter.mp hain).2
          · exact (mem_sdiff.mp (mem_inter.mp hbin).2).1
        have hSY_nb : SY ⊆ nb E y := biUnion_subset.mpr fun e he u hu => by
          obtain ⟨heE, hye⟩ := mem_filter.mp he; have heE' := (mem_filter.mp heE).1
          have huy : u ≠ y := (mem_erase.mp hu).1
          have heeq : e = {y, u} := (eq_of_subset_of_card_le (insert_subset hye (singleton_subset_iff.mpr (mem_erase.mp hu).2))
            (by rw [card_pair huy.symm, pair2 (mem_sdiff.mp heE').1])).symm
          exact mem_nb.mpr (heeq ▸ heE')
        have hx_nb : x ∈ nb E y := by rw [mem_nb, Finset.pair_comm]; exact mem_nb.mp hyY
        have hsub : insert x ((nb E y ∩ W) ∪ SY) ⊆ nb E y := insert_subset hx_nb (union_subset inter_subset_left hSY_nb)
        have hc := card_le_card hsub
        rw [card_insert_of_notMem (by simp only [mem_union, mem_inter, not_or, not_and]; exact ⟨fun _ => hxW, fun h => hxY (hSY_sub_Y h)⟩),
            card_union_of_disjoint (hdisjYW.symm.mono inter_subset_right hSY_sub_Y), hSY_card] at hc
        omega
      have hsum := sum_le_sum h1
      rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, hY6, mul_one] at hsum
      have hW_sum : ∑ y ∈ Y, (nb E y ∩ W).card = eRYW := by
        calc ∑ y ∈ Y, (nb E y ∩ W).card
            = ∑ y ∈ Y, ∑ w ∈ W, if ({w, y} : B) ∈ E then 1 else 0 := sum_congr rfl fun y _ => by
                have hfw : nb E y ∩ W = W.filter fun w => ({w, y} : B) ∈ E := by ext w; simp [mem_nb, Finset.pair_comm, and_comm]
                rw [hfw, card_eq_sum_ones, sum_filter]
          _ = ∑ w ∈ W, ∑ y ∈ Y, if ({w, y} : B) ∈ E then 1 else 0 := sum_comm
          _ = ∑ w ∈ W, (nb E w ∩ Y).card := sum_congr rfl fun w _ => by
                have hfy : nb E w ∩ Y = Y.filter fun y => ({w, y} : B) ∈ E := by ext y; simp only [mem_inter, mem_filter, mem_nb, and_comm]
                rw [hfy, card_eq_sum_ones, sum_filter]
          _ = eRYW := by
                simp only [W, sum_insert (show w0 ∉ ({w1, w2, w3, w4} : B) by simp [hw01, hw02, hw03, hw04]),
                  sum_insert (show w1 ∉ ({w2, w3, w4} : B) by simp [hw12, hw13, hw14]),
                  sum_insert (show w2 ∉ ({w3, w4} : B) by simp [hw23, hw24]),
                  sum_insert (show w3 ∉ ({w4} : B) by simp [hw34]), sum_singleton]
                omega
      have hEY5_2 : ∑ y ∈ Y, (EY5.filter fun e => y ∈ e).card = 2 * EY5.card := by
        calc ∑ y ∈ Y, (EY5.filter fun e => y ∈ e).card
            = ∑ y ∈ Y, ∑ e ∈ EY5, if y ∈ e then 1 else 0 := sum_congr rfl fun y _ => sa1_filter_card_eq_sum _ _
          _ = ∑ e ∈ EY5, ∑ y ∈ Y, if y ∈ e then 1 else 0 := sum_comm
          _ = ∑ e ∈ EY5, (e ∩ Y).card := sum_congr rfl fun e _ => (sa1_inter_card_eq_sum _ _).symm
          _ = 2 * EY5.card := by
                rw [sum_congr rfl fun e he => ?_, sum_const, smul_eq_mul, mul_comm]
                obtain ⟨heE, hc1, hc2⟩ := mem_filter.mp he
                have heq : e ∩ Y = (e ∩ Y5) ∪ (e ∩ (Y \ Y5)) := by ext u; simp only [mem_inter, mem_union, mem_sdiff]; exact ⟨fun ⟨he', hY⟩ => if h : u ∈ Y5 then Or.inl ⟨he', h⟩ else Or.inr ⟨he', hY, h⟩, fun ho => ⟨ho.elim And.left And.left, ho.elim (fun ⟨_, h5⟩ => hY5_sub h5) (fun ⟨_, hY, _⟩ => hY)⟩⟩
                rw [heq, card_union_of_disjoint (disjoint_sdiff_self_right.mono inter_subset_right inter_subset_right), hc1, hc2]
      omega
    -- Y5 + b2/cov restrictions
    have hY5_b2 : (b2 == 1 && 0 < nY5) = false := by
      by_cases hb : b2 = 1
      · by_cases hn : 0 < nY5
        · obtain ⟨y, hy⟩ := card_pos.mp hn
          have hi2y := hb2_Y hb y (hY5_sub hy)
          rw [(hY5_p y hy).2.2] at hi2y
          exact ((mem_sdiff.mp hi2y).2 (by simp [U2])).elim
        · simp [hb, hn]
      · simp [hb]
    have hY5_cov : (0 < nY5 && 6 - nY5 < max (max req0 (3 - pop5 m2)) req1) = false := by
      by_cases hn : 0 < nY5
      · have hle2 : (Y.filter fun y => i2 ∈ used c A y).card ≤ 6 - nY5 := by
          have hsub : (Y.filter fun y => i2 ∈ used c A y) ⊆ Y \ Y5 := fun y hy => by
            obtain ⟨hyY, hi2⟩ := mem_filter.mp hy
            refine mem_sdiff.mpr ⟨hyY, fun hy5 => ?_⟩
            rw [(hY5_p y hy5).2.2] at hi2; exact (mem_sdiff.mp hi2).2 (by simp [U2])
          have := card_le_card hsub; rw [card_sdiff_of_subset hY5_sub, hY6] at this; exact this
        have hle3 : (Y.filter fun y => i3 ∈ used c A y).card ≤ 6 - nY5 := by
          have hsub : (Y.filter fun y => i3 ∈ used c A y) ⊆ Y \ Y5 := fun y hy => by
            obtain ⟨hyY, hi3⟩ := mem_filter.mp hy
            refine mem_sdiff.mpr ⟨hyY, fun hy5 => ?_⟩
            rw [(hY5_p y hy5).2.2] at hi3; exact (mem_sdiff.mp hi3).2 (by simp [U2])
          have := card_le_card hsub; rw [card_sdiff_of_subset hY5_sub, hY6] at this; exact this
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
      · simp [hn]
    -- Global pd, sumRU, and Y-balance inequalities
    let sp := 15 + spW + 2 * needY5 + (sumAcY - P)
    have hsp_le_sum : sp ≤ ∑ v : V, pd M v := by
      have hVsplit : ∑ v : V, pd M v = pd M x + (∑ y ∈ Y, pd M y) + (∑ w ∈ W, pd M w) := by
        rw [← hpart, sum_insert (by simp [hxY, hxW]), sum_union hdisjYW]; omega
      have hpdx : pd M x = 9 := by rw [← residual_split hA x, hrx, hacx]
      have hpdY : ∑ y ∈ Y, pd M y = (∑ y ∈ Y, rdeg M A y) + (∑ y ∈ Y, ac A y) := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun y _ => (residual_split hA y).symm
      have hpdW : ∑ w ∈ W, pd M w = pd M w0 + pd M w1 + pd M w2 + pd M w3 + pd M w4 := by
        simp only [W, sum_insert (show w0 ∉ ({w1, w2, w3, w4} : B) by simp [hw01, hw02, hw03, hw04]),
          sum_insert (show w1 ∉ ({w2, w3, w4} : B) by simp [hw12, hw13, hw14]),
          sum_insert (show w2 ∉ ({w3, w4} : B) by simp [hw23, hw24]),
          sum_insert (show w3 ∉ ({w4} : B) by simp [hw34]), sum_singleton]; omega
      have h0 := residual_split hA w0; have h1 := residual_split hA w1; have h2 := residual_split hA w2
      have h3 := residual_split hA w3; have h4 := residual_split hA w4
      have hP_le : P ≤ sumAcY := le_trans (Nat.le_add_right P (2 * eAY)) (le_max_left _ _)
      dsimp only [sp, spW, P, eRYW, r0, r1, r2, r3, r4] at hY_rdeg ⊢
      clear * - hVsplit hpdx hpdY hpdW h0 h1 h2 h3 h4 hY_rdeg hEY5_ge hsumAcY_le hna_le_ac hP_le
      omega
    have hsp_le_72 : sp ≤ 72 := hsp_le_sum.trans (sum_pd_le_72 hL hM)
    have hY_used : 30 + (Y.filter fun y => i2 ∈ used c A y).card + (Y.filter fun y => i3 ∈ used c A y).card ≤ ∑ y ∈ Y, (used c A y).card := by
      have hpt : ∀ y ∈ Y, 5 + (used c A y ∩ U2).card ≤ (used c A y).card := fun y hy => by
        have hdisj : Disjoint Feff (used c A y ∩ U2) := by
          rw [disjoint_left]; intro col h1 h2; exact (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
        have := card_le_card (union_subset (hfullY y hy) inter_subset_left : Feff ∪ (used c A y ∩ U2) ⊆ used c A y)
        rw [card_union_of_disjoint hdisj, hFeff_5] at this; exact this
      have hU2_sum : ∑ y ∈ Y, (used c A y ∩ U2).card =
          (Y.filter fun y => i2 ∈ used c A y).card + (Y.filter fun y => i3 ∈ used c A y).card := by
        calc ∑ y ∈ Y, (used c A y ∩ U2).card
            = ∑ y ∈ Y, ∑ j ∈ U2, if j ∈ used c A y then 1 else 0 := sum_congr rfl fun y _ => sa1_inter_card_eq_sum _ _
          _ = ∑ j ∈ U2, ∑ y ∈ Y, if j ∈ used c A y then 1 else 0 := sum_comm
          _ = ∑ j ∈ U2, (Y.filter fun y => j ∈ used c A y).card := sum_congr rfl fun j _ => (sa1_filter_card_eq_sum _ _).symm
          _ = _ := sum_pair hi23
      have hsum := sum_le_sum hpt; rw [sum_add_distrib, sum_const, smul_eq_mul, hY6, hU2_sum] at hsum; omega
    have hru_100 : 46 + sumRU2 + 2 * needY5 + covMin ≤ 100 := by
      have h100 := sum_rdeg_add_used_le_100 hL hM hc hA
      have hVsplit : ∑ v : V, (rdeg M A v + (used c A v).card) =
          (rdeg M A x + (used c A x).card) + ((∑ y ∈ Y, rdeg M A y) + (∑ y ∈ Y, (used c A y).card)) +
          (∑ w ∈ W, (rdeg M A w + (used c A w).card)) := by
        rw [← hpart, sum_insert (by simp [hxY, hxW]), sum_union hdisjYW, sum_add_distrib]; omega
      have hux4 : (used c A x).card = 4 := by rw [hux_eq, hUx4]
      have hW_sum : ∑ w ∈ W, (rdeg M A w + (used c A w).card) =
          (rdeg M A w0 + (used c A w0).card) + (rdeg M A w1 + (used c A w1).card) +
          (rdeg M A w2 + (used c A w2).card) + (rdeg M A w3 + (used c A w3).card) +
          (rdeg M A w4 + (used c A w4).card) := by
        simp only [W, sum_insert (show w0 ∉ ({w1, w2, w3, w4} : B) by simp [hw01, hw02, hw03, hw04]),
          sum_insert (show w1 ∉ ({w2, w3, w4} : B) by simp [hw12, hw13, hw14]),
          sum_insert (show w2 ∉ ({w3, w4} : B) by simp [hw23, hw24]),
          sum_insert (show w3 ∉ ({w4} : B) by simp [hw34]), sum_singleton]; omega
      have hu0 := hused_split w0; have hu1 := hused_split w1; have hu2 := hused_split w2
      have hu3 := hused_split w3; have hu4 := hused_split w4
      have htot : (∑ v : V, rdeg M A v) + (∑ v : V, (used c A v).card) = ∑ v : V, (rdeg M A v + (used c A v).card) :=
        sum_add_distrib.symm
      have huM_le : uM0 ≤ (used c A w0).card ∧ uM1 ≤ (used c A w1).card ∧ uM2 ≤ (used c A w2).card ∧
          uM3 ≤ (used c A w3).card ∧ uM4 ≤ (used c A w4).card := by
        dsimp only [uM0, uM1, uM2, uM3, uM4, mf0, mf1, mf2, mf3, mf4, p0, p1, p2, p3, p4, u0, u1, u2, u3, u4]
        refine ⟨by clear * - hu0 hmf_all; omega, by clear * - hu1 hmf_all; omega, ?_,
                by clear * - hu3 hmf_all; omega, by clear * - hu4 hmf_all; omega⟩
        clear * - hu2 hmf_all
        dsimp only [p2] at hmf_all
        have hm2' := hmf_all.2.2.1; clear * - hu2 hm2'; omega
      dsimp only [sumRU2, covMin, eRYW, r0, r1, r2, r3, r4] at hY_rdeg ⊢
      clear * - h100 htot hVsplit hrx hux4 hY_rdeg hEY5_ge hY_used hcov2_le hcov3_le hW_sum huM_le
      omega
    -- Enumerate the 5 colors of Feff
    obtain ⟨fA, fB, fC, hAB, hAC, hBC, hF0_vals⟩ := card_eq_three.mp hF0_3
    have hmemF0 : ∀ f ∈ ({fA, fB, fC} : Finset I), f ∈ F0 := fun f hf => hF0_vals.symm ▸ hf
    have hF0_ne_i01 : ∀ f ∈ F0, f ≠ i0 ∧ f ≠ i1 := fun f hf => by
      have hnot := (mem_sdiff.mp hf).2; exact ⟨fun h => hnot (by simp [Ux, h]), fun h => hnot (by simp [Ux, h])⟩
    have hFeff_vals : Feff = {i0, i1, fA, fB, fC} := by
      have hsub : ({i0, i1, fA, fB, fC} : Finset I) ⊆ Feff := fun f hf => by
        rcases (show f = i0 ∨ f = i1 ∨ f = fA ∨ f = fB ∨ f = fC by simpa using hf) with h | h | h | h | h
        · rw [h]; exact mem_sdiff.mpr ⟨mem_univ i0, by simp [U2, hi02, hi03]⟩
        · rw [h]; exact mem_sdiff.mpr ⟨mem_univ i1, by simp [U2, hi12, hi13]⟩
        · rw [h]; exact hF0_sub (hmemF0 fA (by simp))
        · rw [h]; exact hF0_sub (hmemF0 fB (by simp))
        · rw [h]; exact hF0_sub (hmemF0 fC (by simp))
      have hc5 : ({i0, i1, fA, fB, fC} : Finset I).card = 5 := by
        have hA' := hF0_ne_i01 fA (hmemF0 fA (by simp))
        have hB' := hF0_ne_i01 fB (hmemF0 fB (by simp))
        have hC' := hF0_ne_i01 fC (hmemF0 fC (by simp))
        simp [hi01, hA'.1.symm, hA'.2.symm, hB'.1.symm, hB'.2.symm, hC'.1.symm, hC'.2.symm, hAB, hAC, hBC]
      exact (eq_of_subset_of_card_le hsub (by rw [hc5, hFeff_5])).symm
    let maxCszF := if csz3 == 1 then 2 else 3
    have hcsz_Feff : ∀ f ∈ Feff, csz c f ≤ maxCszF := fun f hf => by
      dsimp [maxCszF]; split_ifs with hc1
      · exact (hcsz3_props (by simpa using hc1)).2.2.2 f (fun h => (mem_sdiff.mp hf).2 (by simp [U2, h]))
      · have hdisj_Tf : (cblk c f : Set ↑(Triples M)).PairwiseDisjoint (fun T => T.1) := fun T hT U hU hTU => by
          by_contra hnd; rw [Finset.not_disjoint_iff] at hnd; obtain ⟨v, hvT, hvU⟩ := hnd
          exact hc T U hTU ⟨v, mem_inter.mpr ⟨hvT, hvU⟩⟩ ((mem_filter.mp hT).2.trans (mem_filter.mp hU).2.symm)
        have h3k : 3 * csz c f ≤ ((cblk c f).biUnion fun T => T.1).card := by
          rw [card_biUnion hdisj_Tf]; calc 3 * csz c f = ∑ _T ∈ cblk c f, 3 := by rw [sum_const, smul_eq_mul, mul_comm]; rfl
            _ ≤ ∑ T ∈ cblk c f, T.1.card := sum_le_sum fun T _ => (mem_filter.mp T.2).2
        have hxnot : x ∉ (cblk c f).biUnion fun T => T.1 := fun hx => by
          obtain ⟨T, hT, hxT⟩ := mem_biUnion.mp hx
          exact hx_not_ne3 f (fun h => (mem_sdiff.mp hf).2 (by simp [U2, h])) T hT hxT
        have hle11 := card_le_card (fun v hv => mem_erase.mpr ⟨fun h => hxnot (h ▸ hv), mem_univ v⟩ :
          ((cblk c f).biUnion fun T => T.1) ⊆ (univ : Finset V).erase x)
        rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin] at hle11; clear * - h3k hle11; omega
    have hpf_le_mpF : ∀ f ∈ Feff, (A.filter fun p => p.2 = f ∧ (p.1 ∩ Y).card = 1).card ≤ mpF := fun f hf => by
      let S := A.filter fun p => p.2 = f ∧ (p.1 ∩ Y).card = 1
      let Wp : B := W.filter fun w => 0 < (pzA w).card
      have hWp_card : Wp.card = mpF := by
        have h1 : Wp.card = ∑ w ∈ W, if 0 < (pzA w).card then 1 else 0 := sa1_filter_card_eq_sum _ _
        rw [h1]
        have hb (n : Nat) : (if 0 < n then 1 else 0) = b2n (0 < n) := by cases n <;> rfl
        simp only [W, sum_insert (show w0 ∉ ({w1, w2, w3, w4} : B) by simp [hw01, hw02, hw03, hw04]),
          sum_insert (show w1 ∉ ({w2, w3, w4} : B) by simp [hw12, hw13, hw14]),
          sum_insert (show w2 ∉ ({w3, w4} : B) by simp [hw23, hw24]),
          sum_insert (show w3 ∉ ({w4} : B) by simp [hw34]), sum_singleton, hb]
        change b2n (0 < p0) + (b2n (0 < p1) + (b2n (0 < p2) + (b2n (0 < p3) + b2n (0 < p4)))) = _
        dsimp only [mpF]; ac_rfl
      rw [← hWp_card]
      have hS_W : ∀ p ∈ S, ∃ w ∈ Wp, w ∈ p.1 := fun p hp => by
        obtain ⟨hpA, hpf, hc1⟩ := mem_filter.mp hp
        have hxnp : x ∉ p.1 := fun hxp => by
          obtain ⟨v, _, hpeq⟩ := ends (pair2 (hA.1 p hpA).1) hxp; rw [hpeq] at hc1
          have hvY : v ∈ Y := by by_contra hvY; have : ({x, v} : B) ∩ Y = ∅ := by ext u; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]; rintro ⟨rfl | rfl, hu⟩; exact hxY hu; exact hvY hu
                                 rw [this, card_empty] at hc1; omega
          exact (mem_sdiff.mp (mem_nb.mp hvY)).2 (mem_image.mpr ⟨p, hpA, hpeq⟩)
        have heq : p.1 = (p.1 ∩ Y) ∪ (p.1 ∩ W) := by
          ext v; simp only [mem_union, mem_inter]; constructor
          · intro hv; rcases mem_insert.mp ((by rw [hpart]; exact mem_univ v)) with rfl | hYW; exact (hxnp hv).elim
            rcases mem_union.mp hYW with hY | hW; exact Or.inl ⟨hv, hY⟩; exact Or.inr ⟨hv, hW⟩
          · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
        have hp2 := pair2 (hA.1 p hpA).1; rw [heq, card_union_of_disjoint (hdisjYW.mono inter_subset_right inter_subset_right)] at hp2
        obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < (p.1 ∩ W).card)
        obtain ⟨hwp, hwW⟩ := mem_inter.mp hw
        exact ⟨w, mem_filter.mpr ⟨hwW, card_pos.mpr ⟨p, mem_filter.mpr ⟨hpA, hpf ▸ hf, hwp, hc1⟩⟩⟩, hwp⟩
      let phiW : Entry → V := fun p => if h : p ∈ S then Classical.choose (hS_W p h) else w0
      have hinj : Set.InjOn phiW (S : Set Entry) := fun p1 h1 p2 h2 heq => by
        have h1' := Finset.mem_coe.mp h1; have h2' := Finset.mem_coe.mp h2
        by_contra hne
        have hp1 : phiW p1 ∈ p1.1 := by simp only [phiW, dif_pos h1']; exact (Classical.choose_spec (hS_W p1 h1')).2
        have hp2 : phiW p2 ∈ p2.1 := by simp only [phiW, dif_pos h2']; exact (Classical.choose_spec (hS_W p2 h2')).2
        exact disjoint_left.mp ((hA.2 p1 (mem_filter.mp h1').1 p2 (mem_filter.mp h2').1 hne).2
          ((mem_filter.mp h1').2.1.trans (mem_filter.mp h2').2.1.symm)) hp1 (heq ▸ hp2)
      rw [← card_image_of_injOn hinj]
      exact card_le_card fun w hw => by obtain ⟨p, hp, rfl⟩ := mem_image.mp hw; simp only [phiW, dif_pos hp]; exact (Classical.choose_spec (hS_W p hp)).1
    have hcc_f : ∀ f ∈ Feff,
        let pf := (A.filter fun p => p.2 = f ∧ (p.1 ∩ Y).card = 1).card
        let qf := (A.filter fun p => p.2 = f ∧ (p.1 ∩ Y).card = 2).card
        let kf := csz c f
        pf ≤ mpF ∧ pf ≤ 4 ∧ qf ≤ 3 ∧ pf + 2 * qf ≤ 6 ∧ 1 ≤ kf ∧ kf ≤ maxCszF ∧
        2 * pf + 2 * qf + 3 * kf ≤ 11 ∧
        ∑ T ∈ cblk c f, (T.1 ∩ Y).card = 6 - pf - 2 * qf ∧
        colCost maxCszF 4 pf qf kf ≤ ∑ T ∈ cblk c f, c2 (T.1 ∩ Y).card := fun f hf =>
      colCost_le_color hL hM hc hA hY6 hW5 hdisjYW hxY hxW hpart
        (hx_not_ne3 f (fun h => (mem_sdiff.mp hf).2 (by simp [U2, h])))
        (fun y hy p hpA hpe => (mem_sdiff.mp (mem_nb.mp hy)).2 (mem_image.mpr ⟨p, hpA, hpe⟩))
        (hpos f) (hcsz_Feff f hf) (by dsimp [maxCszF]; split_ifs <;> omega)
        (fun y hy => hfullY y hy f hf) (hpf_le_mpF f hf)
    let RFeff : Finset ↑(Triples M) := (Triples M).attach.filter fun T => c T ∈ Feff
    have hA' := hF0_ne_i01 fA (hmemF0 fA (by simp))
    have hB' := hF0_ne_i01 fB (hmemF0 fB (by simp))
    have hC' := hF0_ne_i01 fC (hmemF0 fC (by simp))
    have hsumP_F : (A.filter fun p => p.2 = i0 ∧ (p.1 ∩ Y).card = 1).card +
        (A.filter fun p => p.2 = i1 ∧ (p.1 ∩ Y).card = 1).card +
        (A.filter fun p => p.2 = fA ∧ (p.1 ∩ Y).card = 1).card +
        (A.filter fun p => p.2 = fB ∧ (p.1 ∩ Y).card = 1).card +
        (A.filter fun p => p.2 = fC ∧ (p.1 ∩ Y).card = 1).card = P := by
      rw [← hAF_partW]
      have hgrp := sum_group_colors (A.filter fun p => (p.1 ∩ Y).card = 1) Feff Prod.snd (fun _ => 1)
      simp only [sum_const, smul_eq_mul, mul_one, filter_filter] at hgrp
      have heq1 : (A.filter fun p => (p.1 ∩ Y).card = 1 ∧ p.2 ∈ Feff) =
          (A.filter fun p => p.2 ∈ Feff ∧ (p.1 ∩ Y).card = 1) := by
        ext p; simp only [mem_filter]; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩⟩
      have heq2 : ∀ j : I, (A.filter fun p => (p.1 ∩ Y).card = 1 ∧ p.2 = j) =
          (A.filter fun p => p.2 = j ∧ (p.1 ∩ Y).card = 1) := fun j => by
        ext p; simp only [mem_filter]; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩⟩
      rw [heq1] at hgrp; simp only [heq2] at hgrp
      rw [← hgrp, hFeff_vals, sum_insert (by simp [hi01, hA'.1.symm, hB'.1.symm, hC'.1.symm]),
          sum_insert (by simp [hA'.2.symm, hB'.2.symm, hC'.2.symm]),
          sum_insert (by simp [hAB, hAC]), sum_pair hBC]; omega
    have hsumQ_F : (A.filter fun p => p.2 = i0 ∧ (p.1 ∩ Y).card = 2).card +
        (A.filter fun p => p.2 = i1 ∧ (p.1 ∩ Y).card = 2).card +
        (A.filter fun p => p.2 = fA ∧ (p.1 ∩ Y).card = 2).card +
        (A.filter fun p => p.2 = fB ∧ (p.1 ∩ Y).card = 2).card +
        (A.filter fun p => p.2 = fC ∧ (p.1 ∩ Y).card = 2).card = eAY := by
      have hgrp := sum_group_colors (A.filter fun p => (p.1 ∩ Y).card = 2) Feff Prod.snd (fun _ => 1)
      simp only [sum_const, smul_eq_mul, mul_one, filter_filter] at hgrp
      have heq1 : (A.filter fun p => (p.1 ∩ Y).card = 2 ∧ p.2 ∈ Feff) = AYFeff := by
        ext p; simp only [AYFeff, mem_filter]; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩⟩
      have heq2 : ∀ j : I, (A.filter fun p => (p.1 ∩ Y).card = 2 ∧ p.2 = j) =
          (A.filter fun p => p.2 = j ∧ (p.1 ∩ Y).card = 2) := fun j => by
        ext p; simp only [mem_filter]; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩⟩
      rw [heq1] at hgrp; simp only [heq2] at hgrp
      dsimp only [eAY]
      rw [← hgrp, hFeff_vals, sum_insert (by simp [hi01, hA'.1.symm, hB'.1.symm, hC'.1.symm]),
          sum_insert (by simp [hA'.2.symm, hB'.2.symm, hC'.2.symm]),
          sum_insert (by simp [hAB, hAC]), sum_pair hBC]; omega
    have hsumK_F : csz c i0 + csz c i1 + csz c fA + csz c fB + csz c fC = RFeff.card := by
      have hgrp := sum_group_colors (Triples M).attach Feff c (fun _ => 1)
      simp only [sum_const, smul_eq_mul, mul_one] at hgrp
      rw [← hgrp, hFeff_vals, sum_insert (by simp [hi01, hA'.1.symm, hB'.1.symm, hC'.1.symm]),
          sum_insert (by simp [hA'.2.symm, hB'.2.symm, hC'.2.symm]),
          sum_insert (by simp [hAB, hAC]), sum_pair hBC]; unfold csz cblk; omega
    have hFeff_Y_td : ∑ y ∈ Y, (RFeff.filter fun T => y ∈ T.1).card = 30 - P - 2 * eAY := by
      have h1 : ∑ y ∈ Y, (RFeff.filter fun T => y ∈ T.1).card = ∑ T ∈ RFeff, (T.1 ∩ Y).card := by
        calc ∑ y ∈ Y, (RFeff.filter fun T => y ∈ T.1).card
            = ∑ y ∈ Y, ∑ T ∈ RFeff, if y ∈ T.1 then 1 else 0 := sum_congr rfl fun y _ => sa1_filter_card_eq_sum _ _
          _ = ∑ T ∈ RFeff, ∑ y ∈ Y, if y ∈ T.1 then 1 else 0 := sum_comm
          _ = _ := sum_congr rfl fun T _ => (sa1_inter_card_eq_sum _ _).symm
      rw [h1]
      have hgrp := sum_group_colors (Triples M).attach Feff c (fun T => (T.1 ∩ Y).card)
      rw [← hgrp, hFeff_vals, sum_insert (by simp [hi01, hA'.1.symm, hB'.1.symm, hC'.1.symm]),
          sum_insert (by simp [hA'.2.symm, hB'.2.symm, hC'.2.symm]),
          sum_insert (by simp [hAB, hAC]), sum_pair hBC]
      have c0 := hcc_f i0 ((by rw [hFeff_vals]; simp)); have c1 := hcc_f i1 ((by rw [hFeff_vals]; simp))
      have cA := hcc_f fA ((by rw [hFeff_vals]; simp)); have cB := hcc_f fB ((by rw [hFeff_vals]; simp))
      have cC := hcc_f fC ((by rw [hFeff_vals]; simp))
      unfold cblk at c0 c1 cA cB cC
      rw [c0.2.2.2.2.2.2.2.1, c1.2.2.2.2.2.2.2.1, cA.2.2.2.2.2.2.2.1, cB.2.2.2.2.2.2.2.1, cC.2.2.2.2.2.2.2.1]
      have b0 := c0.2.2.2.1; have b1 := c1.2.2.2.1; have bA := cA.2.2.2.1; have bB := cB.2.2.2.1; have bC := cC.2.2.2.1
      clear * - b0 b1 bA bB bC hsumP_F hsumQ_F
      omega
    -- Y balance: 2 * needY5 + (3 - pop5 m2) + covMin + eRYW ≤ P + 2 * eAY
    have hY_bal : 2 * needY5 + (3 - pop5 m2) + covMin + eRYW ≤ P + 2 * eAY := by
      have hY_sum_11 : ∑ y ∈ Y, (rdeg M A y + td M y + (used c A y).card) ≤ 66 := by
        calc ∑ y ∈ Y, (rdeg M A y + td M y + (used c A y).card)
            ≤ ∑ _y ∈ Y, 11 := sum_le_sum fun y _ => by
                have := d_bound hM y; have := residual_split hA y; have := used_card hc hA y; omega
          _ = 66 := by rw [sum_const, smul_eq_mul, hY6]
      have hY_td : (30 - P - 2 * eAY) + (3 - pop5 m2) ≤ ∑ y ∈ Y, td M y := by
        have hB2_not : B2 ∉ RFeff := fun h => (mem_sdiff.mp (mem_filter.mp h).2).2 (by rw [hB2c]; simp [U2])
        have hpt : ∀ y ∈ Y, (RFeff.filter fun T => y ∈ T.1).card + (if y ∈ B2.1 then 1 else 0) ≤ td M y := fun y _ => by
          rw [← ti_card y]
          by_cases hyB : y ∈ B2.1
          · rw [if_pos hyB]
            have hsub : insert B2 (RFeff.filter fun T => y ∈ T.1) ⊆ ti (M := M) y :=
              insert_subset (mem_filter.mpr ⟨mem_attach _ _, hyB⟩) (fun T hT => mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hT).2⟩)
            have hc' := card_le_card hsub; rw [card_insert_of_notMem (fun h => hB2_not (mem_filter.mp h).1)] at hc'; omega
          · rw [if_neg hyB, Nat.add_zero]
            exact card_le_card fun T hT => mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hT).2⟩
        have hsum := sum_le_sum hpt
        have hB2Y : ∑ y ∈ Y, (if y ∈ B2.1 then 1 else 0) = (B2.1 ∩ Y).card := by
          exact (sa1_inter_card_eq_sum _ _).symm
        rw [sum_add_distrib, hFeff_Y_td, hB2Y] at hsum; omega
      rw [sum_add_distrib, sum_add_distrib] at hY_sum_11
      dsimp only [covMin]
      clear * - hY_sum_11 hY_rdeg hEY5_ge hY_used hcov2_le hcov3_le hY_td
      omega
    -- Pair budget on Y: c2 (3 - pop5 m2) + needY5 + eAY + tbl5 ≤ 15!
    let exT := csz2_0 + (if csz3 == 2 then 1 else 0)
    let mT := min 13 ((126 - sp) / 6)
    let mR := if csz3 == 1 then min (mT - 2 - exT) 10 else min (mT - 2 - exT) 11
    have hT_13 : (Triples M).card ≤ 13 := by
      have hbud : 2 * (large L).card + 3 * (L.filter fun b => b.card = 4).card ≤ 30 := by
        convert QuadFrame.budget hL
      obtain ⟨Q, hQL, hQ4⟩ := QuadFrame.hasQuad hL
      have hq : 1 ≤ (L.filter fun b => b.card = 4).card := Finset.one_le_card.mpr ⟨Q, mem_filter.mpr ⟨hQL, hQ4⟩⟩
      have hle := triples_card_le_large hM
      clear * - hbud hq hle; omega
    have hpd_6T : sp + 6 * (Triples M).card ≤ 126 := by
      have h132 := sum_pd_add_6m_6q_le_132 hL hM
      obtain ⟨Q, hQL, hQ4⟩ := QuadFrame.hasQuad hL
      have hq : 1 ≤ (L.filter fun b => b.card = 4).card := Finset.one_le_card.mpr ⟨Q, mem_filter.mpr ⟨hQL, hQ4⟩⟩
      have hle := triples_card_le_large hM
      clear * - h132 hq hle hsp_le_sum
      omega
    have hRFeff_le_mR : 5 ≤ RFeff.card ∧ RFeff.card ≤ mR := by
      have htotT : (Triples M).card = csz c i2 + csz c i3 + RFeff.card := by
        have hgrp := sum_group_colors (Triples M).attach univ c (fun _ => 1)
        simp only [sum_const, smul_eq_mul, mul_one, mem_univ, filter_true, card_attach] at hgrp
        have h1 : (Triples M).card = (∑ i ∈ U2, csz c i) + (∑ i ∈ Feff, csz c i) := by
          rw [← hgrp, ← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset (subset_univ _)]
          rfl
        have h2 : ∑ i ∈ Feff, csz c i = RFeff.card := by
          have := sum_group_colors (Triples M).attach Feff c (fun _ => 1)
          simp only [sum_const, smul_eq_mul, mul_one] at this; exact this
        rw [h1, sum_pair hi23, h2]
      have hc2_ge : 1 + csz2_0 ≤ csz c i2 := by
        dsimp only [csz2_0, b2n]; have hp := hpos i2; clear * - hp; by_cases h : 2 ≤ csz c i2 <;> simp [h] <;> omega
      have hc3_ge : 1 + (if csz3 == 2 then 1 else 0) ≤ csz c i3 := by
        dsimp only [csz3]; have hp := hpos i3; clear * - hp; by_cases h : csz c i3 = 1 <;> simp [h] <;> omega
      have h5le : 5 ≤ RFeff.card := by
        have p0' := hpos i0; have p1' := hpos i1; have pA' := hpos fA; have pB' := hpos fB; have pC' := hpos fC
        clear * - hsumK_F p0' p1' pA' pB' pC'; omega
      have h10_11 : RFeff.card ≤ if csz3 == 1 then 10 else 11 := by
        split_ifs with hc1
        · have h2 := (hcsz3_props (by simpa using hc1)).2.2.2
          have q0 := h2 i0 hi03; have q1 := h2 i1 hi13
          have qA := h2 fA (fun h => (mem_sdiff.mp (hF0_sub (hmemF0 fA (by simp)))).2 (by simp [U2, h]))
          have qB := h2 fB (fun h => (mem_sdiff.mp (hF0_sub (hmemF0 fB (by simp)))).2 (by simp [U2, h]))
          have qC := h2 fC (fun h => (mem_sdiff.mp (hF0_sub (hmemF0 fC (by simp)))).2 (by simp [U2, h]))
          clear * - hsumK_F q0 q1 qA qB qC; omega
        · clear * - htotT hT_13 hc2_ge hc3_ge; omega
      have haux : ∀ s T R c2v c3v c20 : Nat,
          T = c2v + c3v + R → 1 + c20 ≤ c2v → 1 + (if csz3 == 2 then 1 else 0) ≤ c3v →
          5 ≤ R → R ≤ (if csz3 == 1 then 10 else 11) → T ≤ 13 → s + 6 * T ≤ 126 →
          5 ≤ R ∧ R ≤ if csz3 == 1 then min (min 13 ((126 - s) / 6) - 2 - (c20 + if csz3 == 2 then 1 else 0)) 10
                      else min (min 13 ((126 - s) / 6) - 2 - (c20 + if csz3 == 2 then 1 else 0)) 11 := by
        intro s T R c2v c3v c20 h1 h2 h3 h4 h5 h6 h7
        clear * - h1 h2 h3 h4 h5 h6 h7
        cases hb1 : (csz3 == 1) <;> cases hb2 : (csz3 == 2) <;>
          simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at h3 h5 ⊢ <;> omega
      exact haux sp (Triples M).card RFeff.card (csz c i2) (csz c i3) csz2_0 htotT hc2_ge hc3_ge h5le h10_11 hT_13 hpd_6T
    have hpair15 : c2 (3 - pop5 m2) + needY5 + eAY + tbl5 maxCszF mpF P eAY mR ≤ 15 := by
      let Hall : Finset B := (insert B2 RFeff).image Subtype.val ∪ EY5 ∪ AYFeff.image Prod.fst
      have hlinH : Linear Hall := fun a ha b hb hab => by
        have hM_in : ∀ s ∈ Hall, s ∈ M := fun s hs => by
          rcases mem_union.mp hs with h1 | h2
          · rcases mem_union.mp h1 with hT | hE
            · obtain ⟨T, _, rfl⟩ := mem_image.mp hT; exact (mem_filter.mp T.2).1
            · exact (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hE).1).1).1
          · obtain ⟨p, hp, rfl⟩ := mem_image.mp h2; exact (mem_filter.mp (hA.1 p (mem_filter.mp hp).1).1).1
        exact QuadFrame.linear hL a (QuadCore.subset hM (hM_in a ha)) b (QuadCore.subset hM (hM_in b hb)) hab
      have hsum15 := sum_choose_two_inter_le hlinH Y
      rw [hY6, show (6 : Nat).choose 2 = 15 by decide] at hsum15
      have hd_TE : Disjoint ((insert B2 RFeff).image Subtype.val) EY5 := by
        rw [disjoint_left]; intro s h1 h2; obtain ⟨T, _, rfl⟩ := mem_image.mp h1
        have h3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2
        have h2' := pair2 (mem_sdiff.mp (mem_filter.mp h2).1).1; omega
      have hd_TEA : Disjoint ((insert B2 RFeff).image Subtype.val ∪ EY5) (AYFeff.image Prod.fst) := by
        rw [disjoint_left]; intro s h1 h2; obtain ⟨p, hp, rfl⟩ := mem_image.mp h2
        rcases mem_union.mp h1 with hT | hE
        · obtain ⟨T, _, hEq⟩ := mem_image.mp hT
          have h3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2; have h2' := pair2 (hA.1 p (mem_filter.mp hp).1).1; rw [hEq] at h3; omega
        · exact (mem_sdiff.mp (mem_filter.mp hE).1).2 (mem_image.mpr ⟨p, (mem_filter.mp hp).1, rfl⟩)
      have hB2_not : B2 ∉ RFeff := fun h => (mem_sdiff.mp (mem_filter.mp h).2).2 (by rw [hB2c]; simp [U2])
      have hinjA : Set.InjOn Prod.fst (AYFeff : Set Entry) := fun p hp q hq heq => by
        have hp' := Finset.mem_coe.mp hp; have hq' := Finset.mem_coe.mp hq
        by_contra hne; exact (hA.2 p (mem_filter.mp hp').1 q (mem_filter.mp hq').1 hne).1 heq
      rw [sum_union hd_TEA, sum_union hd_TE, sum_image (fun _ _ _ _ h => Subtype.ext h),
          sum_insert hB2_not, sum_image (fun p hp q hq h => hinjA hp hq h)] at hsum15
      have hEY5_c : ∑ e ∈ EY5, (e ∩ Y).card.choose 2 = EY5.card := by
        rw [sum_congr rfl fun e he => ?_, sum_const, smul_eq_mul, mul_one]
        obtain ⟨_, hc1, hc2⟩ := mem_filter.mp he
        have heq : e ∩ Y = (e ∩ Y5) ∪ (e ∩ (Y \ Y5)) := by ext u; simp only [mem_inter, mem_union, mem_sdiff]; exact ⟨fun ⟨he', hY⟩ => if h : u ∈ Y5 then Or.inl ⟨he', h⟩ else Or.inr ⟨he', hY, h⟩, fun ho => ⟨ho.elim And.left And.left, ho.elim (fun ⟨_, h5⟩ => hY5_sub h5) (fun ⟨_, hY, _⟩ => hY)⟩⟩
        rw [heq, card_union_of_disjoint (disjoint_sdiff_self_right.mono inter_subset_right inter_subset_right), hc1, hc2]; decide
      have hAY_c : ∑ p ∈ AYFeff, (p.1 ∩ Y).card.choose 2 = eAY := by
        rw [sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2.2], sum_const, smul_eq_mul]; exact Nat.mul_one eAY
      rw [hEY5_c, hAY_c] at hsum15
      simp only [← c2_eq_choose] at hsum15
      have hRFeff_c2 : ∑ T ∈ RFeff, c2 (T.1 ∩ Y).card =
          (∑ T ∈ cblk c i0, c2 (T.1 ∩ Y).card) + (∑ T ∈ cblk c i1, c2 (T.1 ∩ Y).card) +
          (∑ T ∈ cblk c fA, c2 (T.1 ∩ Y).card) + (∑ T ∈ cblk c fB, c2 (T.1 ∩ Y).card) +
          (∑ T ∈ cblk c fC, c2 (T.1 ∩ Y).card) := by
        have hgrp := sum_group_colors (Triples M).attach Feff c (fun T => c2 (T.1 ∩ Y).card)
        rw [← hgrp, hFeff_vals, sum_insert (by simp [hi01, hA'.1.symm, hB'.1.symm, hC'.1.symm]),
            sum_insert (by simp [hA'.2.symm, hB'.2.symm, hC'.2.symm]),
            sum_insert (by simp [hAB, hAC]), sum_pair hBC]; unfold cblk; ac_rfl
      have c0 := hcc_f i0 ((by rw [hFeff_vals]; simp)); have c1 := hcc_f i1 ((by rw [hFeff_vals]; simp))
      have cA := hcc_f fA ((by rw [hFeff_vals]; simp)); have cB := hcc_f fB ((by rw [hFeff_vals]; simp))
      have cC := hcc_f fC ((by rw [hFeff_vals]; simp))
      have hP17 : P ≤ 17 := by
        have hp03 : p0 ≤ 3 := by have h1 := hv0.1; unfold validW at h1; dsimp only at h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; have h2 := (hpz_props w0 (by simp [W])).1; clear * - h1 h2; by_cases h : 0 < p0 <;> omega
        have hp13 : p1 ≤ 3 := by have h1 := hv1.1; unfold validW at h1; dsimp only at h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; have h2 := (hpz_props w1 (by simp [W])).1; clear * - h1 h2; by_cases h : 0 < p1 <;> omega
        have hp23 : p2 ≤ 3 := by have h1 := hv2.1; unfold validW at h1; dsimp only at h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; have h2 := (hpz_props w2 (by simp [W])).1; clear * - h1 h2; by_cases h : 0 < p2 <;> omega
        have hp34 : p3 ≤ 4 := by have h1 := hv3.1; unfold validW at h1; dsimp only at h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; have h2 := (hpz_props w3 (by simp [W])).1; clear * - h1 h2; by_cases h : 0 < p3 <;> omega
        have hp44 : p4 ≤ 4 := by have h1 := hv4.1; unfold validW at h1; dsimp only at h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; have h2 := (hpz_props w4 (by simp [W])).1; clear * - h1 h2; by_cases h : 0 < p4 <;> omega
        clear * - hp03 hp13 hp23 hp34 hp44; dsimp only [P]; omega
      have d0 := c0.2.2.2.2.2.2.2.2; have d1 := c1.2.2.2.2.2.2.2.2
      have dA := cA.2.2.2.2.2.2.2.2; have dB := cB.2.2.2.2.2.2.2.2; have dC := cC.2.2.2.2.2.2.2.2
      have htbl := tbl5_le_sum5 hT2.1 hT3.1 (mc := maxCszF) (mp := mpF) (Rmax := mR)
        (by dsimp only [maxCszF]; split_ifs <;> simp)
        c0.1 c1.1 cA.1 cB.1 cC.1 c0.2.1 c1.2.1 cA.2.1 cB.2.1 cC.2.1
        c0.2.2.1 c1.2.2.1 cA.2.2.1 cB.2.2.1 cC.2.2.1
        c0.2.2.2.2.2.1 c1.2.2.2.2.2.1 cA.2.2.2.2.2.1 cB.2.2.2.2.2.1 cC.2.2.2.2.2.1
        (by clear * - hP17 hsumP_F; omega) (by clear * - hAYF_bounds hsumQ_F hnY5_le6; omega)
        (by clear * - hsumK_F hRFeff_le_mR; omega)
        (by dsimp only [mR]; cases (csz3 == 1) <;> simp only [Bool.false_eq_true, ↓reduceIte]; exact min_le_right _ _; exact (min_le_right _ _).trans (by decide))
        (by clear * - hsum15 hRFeff_c2 d0 d1 dA dB dC; omega)
      rw [hsumP_F, hsumQ_F] at htbl
      have hc2_t := c2_mono ht2m_le
      clear * - hsum15 hRFeff_c2 d0 d1 dA dB dC htbl hc2_t hEY5_ge; omega
    -- Assemble checkUm = true
    unfold checkUm
    refine if_bool_false_intro (by rw [hokU, hokE]; rfl) ?_
    refine if_bool_false_intro (by simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]; exact ⟨hreq0_6, hreq1_6⟩) ?_
    refine if_prop_false_intro (Nat.not_lt.mpr (le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) _) hru_100)) ?_
    rw [List.any_eq_true]
    refine ⟨(nY5, eAY), mem_nyEayList hnY5_le6 hnY5_ne1 hAYF_bounds.1 hAYF_bounds.2, ?_⟩
    refine if_bool_false_intro (by rw [hY5_b2, hY5_cov]; rfl) ?_
    refine if_prop_false_intro (Nat.not_lt.mpr hneed_cap) ?_
    refine if_bool_false_intro (by simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]; exact ⟨⟨hY_bal, hsp_le_72⟩, hru_100⟩) ?_
    exact decide_eq_true (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hRFeff_le_mR.1.trans hRFeff_le_mR.2, hpair15⟩)
  -- Deduce checkLeaf = true from checkUm = true
  have hp03 : p0 ≤ 3 := by have h1 := hv0.1; unfold validW at h1; dsimp only at h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; have h2 := (hpz_props w0 (by simp [W])).1; clear * - h1 h2; by_cases h : 0 < p0 <;> omega
  have hp13 : p1 ≤ 3 := by have h1 := hv1.1; unfold validW at h1; dsimp only at h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; have h2 := (hpz_props w1 (by simp [W])).1; clear * - h1 h2; by_cases h : 0 < p1 <;> omega
  have hp23 : p2 ≤ 3 := by have h1 := hv2.1; unfold validW at h1; dsimp only at h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; have h2 := (hpz_props w2 (by simp [W])).1; clear * - h1 h2; by_cases h : 0 < p2 <;> omega
  have hp34 : p3 ≤ if csz3 == 1 then 0 else 4 := by
    have h1 := p_le_of_validW hv3.1 (hpz_props w3 (by simp [W])).1
    have htd3_ge : (if csz3 == 1 then 3 else 1) ≤ td3 := by
      dsimp only [td3]; cases (csz3 == 1) <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · omega
      · exact le_max_right _ _
    clear * - h1 htd3_ge; split_ifs at htd3_ge ⊢ <;> omega
  have hp44 : p4 ≤ if csz3 == 1 then 0 else 4 := by
    have h1 := p_le_of_validW hv4.1 (hpz_props w4 (by simp [W])).1
    have htd4_ge : (if csz3 == 1 then 3 else 1) ≤ td4 := by
      dsimp only [td4]; exact le_rfl
    clear * - h1 htd4_ge; split_ifs at htd4_ge ⊢ <;> omega
  have hcsz3_p34 : (csz3 == 1 && 6 < (r3 + max p3 (2 * (pop2 bu3 + p3) + r3 - 11)) + (r4 + max p4 (2 * (pop2 bu4 + p4) + r4 - 11))) = false := by
    by_cases h : csz3 = 1
    · have hpd := (hcsz3_props h).2.2.1
      have h3 := residual_split hA w3; have h4 := residual_split hA w4
      have ha3 := (hpz_props w3 (by simp [W])).2.2.2.2.2.1; have ha4 := (hpz_props w4 (by simp [W])).2.2.2.2.2.1
      have hdb3 := d_bound hM w3; have hdb4 := d_bound hM w4
      have hu3 := used_card hc hA w3; have hu4 := used_card hc hA w4
      have hs3 := hused_split w3; have hs4 := hused_split w4
      have hpu3 := pop2_le_of_sub2 hsub_u3; have hpu4 := pop2_le_of_sub2 hsub_u4
      simp only [h, beq_self_eq_true, Bool.true_and, decide_eq_false_iff_not]
      dsimp only [r3, r4, p3, p4, u3, u4] at hpu3 hpu4 ⊢
      generalize pop2 bu3 = k3 at hpu3 ⊢; generalize pop2 bu4 = k4 at hpu4 ⊢
      clear * - hpd h3 h4 ha3 ha4 hdb3 hdb4 hu3 hu4 hs3 hs4 hpu3 hpu4 hmf_all
      omega
    · simp [h]
  have hcheckLeaf : checkLeaf m2 csz3 ew b2 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 = true :=
    checkLeaf_of_checkUm hT2.1 hT3.1 (by clear * - hcsz3_rng; omega) hp03 hp13 hp23
      (by clear * - hp34; split_ifs at hp34 <;> omega)
      (by clear * - hp44; split_ifs at hp44 <;> omega)
      hcsz2_0_le hu0_b.1 hu1_b.1 hu2_b.1 hu3_b.1 hu4_b.1 hcsz3_p34 hcheckUm
  -- Feed into checkM2_sound and contradict checkM2_false!
  have hr_rng : ∀ w pw eww, w ∈ W → pw = (pzA w).card → eww = (nb E w ∩ W).card →
      max eww (if 0 < pw then 5 else 0) ≤ rdeg M A w ∧ rdeg M A w ≤ 6 := fun w pw eww hwW hpw heww => by
    have h1 := hnbE_part w hwW; have h2 := hr6 A hA hmin w; have h3 := (hpz_props w hwW).1
    clear * - hpw heww h1 h2 h3; split_ifs with hp <;> omega
  have htd3_s : td3 = if csz3 == 1 then 3 else 1 + b2n (bit m2 3) := by
    dsimp only [td3]; cases bit m2 3 <;> cases (csz3 == 1) <;> rfl
  rw [htd3_s] at hv3
  have htrue := checkM2_sound hT2 hT3 hm2_canon hcsz3_rng hew_bits.1 hb2_le hdisj_ew hp03 hp13 hp23 hp34 hp44
    (hr_rng w0 p0 (degW ew 0) (by simp [W]) rfl he0_eq)
    (hr_rng w1 p1 (degW ew 1) (by simp [W]) rfl he1_eq)
    (hr_rng w2 p2 (degW ew 2) (by simp [W]) rfl he2_eq)
    (hr_rng w3 p3 (degW ew 3) (by simp [W]) rfl he3_eq)
    (hr_rng w4 p4 (degW ew 4) (by simp [W]) rfl he4_eq)
    hv0.1 hv1.1 hv2.1 hv3.1 hv4.1
    (fun h => le_trans (hedge_cov (of_decide_eq_true (hew_bits.2.2.2.2.2.2.1 ▸ h))).2 (Nat.add_le_add hv0.2 hv1.2))
    (fun h => le_trans (hedge_cov (of_decide_eq_true (hew_bits.2.2.2.2.2.2.2.1 ▸ h))).2 (Nat.add_le_add hv0.2 hv2.2))
    (fun h => le_trans (hedge_cov (of_decide_eq_true (hew_bits.2.2.2.2.2.2.2.2.2.2.1 ▸ h))).2 (Nat.add_le_add hv1.2 hv2.2))
    (fun h => le_trans (hedge_cov (of_decide_eq_true (hew_bits.2.2.2.2.2.2.2.2.1 ▸ h))).2 (Nat.add_le_add hv0.2 hv3.2))
    (fun h => le_trans (hedge_cov (of_decide_eq_true (hew_bits.2.2.2.2.2.2.2.2.2.2.2.1 ▸ h))).2 (Nat.add_le_add hv1.2 hv3.2))
    (fun h => le_trans (hedge_cov (of_decide_eq_true (hew_bits.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ h))).2 (Nat.add_le_add hv2.2 hv3.2))
    (fun h => le_trans (hedge_cov (of_decide_eq_true (hew_bits.2.2.2.2.2.2.2.2.2.1 ▸ h))).2 (Nat.add_le_add hv0.2 hv4.2))
    (fun h => le_trans (hedge_cov (of_decide_eq_true (hew_bits.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ h))).2 (Nat.add_le_add hv1.2 hv4.2))
    (fun h => le_trans (hedge_cov (of_decide_eq_true (hew_bits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ h))).2 (Nat.add_le_add hv2.2 hv4.2))
    hcheckLeaf
  rw [checkM2_false hG1 hG2 hG3 hG4 m2 hm2_canon] at htrue
  exact Bool.false_ne_true htrue

end E19H4Absorb7Pd9H3_SubA1

open Finset E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H1 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H4 := by
  intro hT2 hT3 L M hL hM hno6 c hc hbal hpos hr6 A hA hmin x hrx hac htd p q hpA hqA hpq hxp hxq
    ⟨f0, hf0x, u0, hu0p, hu0x, hf0u0⟩ ⟨f1, hf1x, u1, hu1q, hu1x, hf1u1⟩
  by_contra hno
  have hG1 : G1 := ⟨Bool.eq_false_iff.mpr fun h => hno ⟨0, Or.inl rfl, h⟩, Bool.eq_false_iff.mpr fun h => hno ⟨1, Or.inr (Or.inl rfl), h⟩⟩
  have hG2 : G2 := ⟨Bool.eq_false_iff.mpr fun h => hno ⟨2, Or.inr (Or.inr (Or.inl rfl)), h⟩, Bool.eq_false_iff.mpr fun h => hno ⟨3, Or.inr (Or.inr (Or.inr (Or.inl rfl))), h⟩⟩
  have hG3 : G3 := ⟨Bool.eq_false_iff.mpr fun h => hno ⟨8, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), h⟩, Bool.eq_false_iff.mpr fun h => hno ⟨9, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), h⟩⟩
  have hG4 : G4 := ⟨Bool.eq_false_iff.mpr fun h => hno ⟨10, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), h⟩, Bool.eq_false_iff.mpr fun h => hno ⟨11, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))), h⟩⟩
  let Y := nb (remaining M A) x
  have hY6 : Y.card = 6 := by
    change (nb (remaining M A) x).card = 6
    exact (nb_card (fun e he => pair2 (mem_sdiff.mp he).1) x).trans hrx
  have hxY : x ∉ Y := fun hx => mem_pair_ne (mem_sdiff.mp (mem_nb.mp hx)).1 rfl
  -- Extract the third A-edge r incident to x
  have hp_mem : p ∈ ai A x := mem_filter.mpr ⟨hpA, hxp⟩
  have hq_mem : q ∈ ai A x := mem_filter.mpr ⟨hqA, hxq⟩
  have hrem1 : ((ai A x).erase p |>.erase q).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hpq.symm, hq_mem⟩), card_erase_of_mem hp_mem]; change ac A x - 1 - 1 = 1; omega
  obtain ⟨r, hr_eq⟩ := card_eq_one.mp hrem1
  have hr_in : r ∈ ((ai A x).erase p).erase q := (by rw [hr_eq]; simp)
  have hrq : r ≠ q := (mem_erase.mp hr_in).1
  have hrp : r ≠ p := (mem_erase.mp (mem_erase.mp hr_in).2).1
  obtain ⟨hrA, hxr⟩ := mem_filter.mp (mem_erase.mp (mem_erase.mp hr_in).2).2
  obtain ⟨w0, hw0x, hp1⟩ := ends (pair2 (hA.1 p hpA).1) hxp
  obtain ⟨w1, hw1x, hq1⟩ := ends (pair2 (hA.1 q hqA).1) hxq
  obtain ⟨w2, hw2x, hr1⟩ := ends (pair2 (hA.1 r hrA).1) hxr
  have hu0_eq : u0 = w0 := by
    rw [hp1] at hu0p; rcases (show u0 = x ∨ u0 = w0 by simpa using hu0p) with rfl | rfl; exact (hu0x rfl).elim; rfl
  have hu1_eq : u1 = w1 := by
    rw [hq1] at hu1q; rcases (show u1 = x ∨ u1 = w1 by simpa using hu1q) with rfl | rfl; exact (hu1x rfl).elim; rfl
  subst u0; subst u1
  let i0 := p.2; let i1 := q.2; let i2 := r.2
  have hp0 : (({x, w0} : B), i0) ∈ A := (Prod.ext hp1.symm rfl : ({x, w0}, i0) = p) ▸ hpA
  have hp1' : (({x, w1} : B), i1) ∈ A := (Prod.ext hq1.symm rfl : ({x, w1}, i1) = q) ▸ hqA
  have hp2' : (({x, w2} : B), i2) ∈ A := (Prod.ext hr1.symm rfl : ({x, w2}, i2) = r) ▸ hrA
  have hw01 : w0 ≠ w1 := fun h => (hA.2 p hpA q hqA hpq).1 (by rw [hp1, hq1, h])
  have hw02 : w0 ≠ w2 := fun h => (hA.2 p hpA r hrA hrp.symm).1 (by rw [hp1, hr1, h])
  have hw12 : w1 ≠ w2 := fun h => (hA.2 q hqA r hrA hrq.symm).1 (by rw [hq1, hr1, h])
  have hi01 : i0 ≠ i1 := fun h => disjoint_left.mp ((hA.2 p hpA q hqA hpq).2 h) hxp hxq
  have hi02 : i0 ≠ i2 := fun h => disjoint_left.mp ((hA.2 p hpA r hrA hrp.symm).2 h) hxp hxr
  have hi12 : i1 ≠ i2 := fun h => disjoint_left.mp ((hA.2 q hqA r hrA hrq.symm).2 h) hxq hxr
  -- Extract unique triple Tx containing x (card 3 since pd x = 9 and pd + 2*td + qd ≤ 11)
  have hti1 : (ti (M := M) x).card = 1 := by rw [ti_card, htd]
  obtain ⟨Tx, hTx_s⟩ := card_eq_one.mp hti1
  have hTx_in : Tx ∈ ti (M := M) x := by rw [hTx_s]; exact mem_singleton_self _
  have hxTx : x ∈ Tx.1 := (mem_filter.mp hTx_in).2
  have hTx3 : Tx.1.card = 3 := by
    have hge3 : 3 ≤ Tx.1.card := (mem_filter.mp Tx.2).2
    have hle4 : Tx.1.card ≤ 4 := QuadFrame.maxSize hL Tx.1 (QuadCore.subset hM (mem_filter.mp Tx.2).1)
    have hdbq := d_bound_quad hM x; have hsp := residual_split hA x
    by_contra hne
    have h4 : Tx.1.card = 4 := by omega
    have hqpos : 1 ≤ (M.filter fun b => b.card = 4 ∧ x ∈ b).card :=
      Finset.one_le_card.mpr ⟨Tx.1, mem_filter.mpr ⟨(mem_filter.mp Tx.2).1, h4, hxTx⟩⟩
    omega
  have hTx_er : (Tx.1.erase x).card = 2 := by rw [card_erase_of_mem hxTx, hTx3]
  obtain ⟨w3, w4, hw34, hTx_er_eq⟩ := card_eq_two.mp hTx_er
  have hTx_eq : Tx.1 = {x, w3, w4} := by rw [← insert_erase hxTx, hTx_er_eq]
  have hw3x : w3 ≠ x := (mem_erase.mp ((by rw [hTx_er_eq]; simp))).1
  have hw4x : w4 ≠ x := (mem_erase.mp ((by rw [hTx_er_eq]; simp))).1
  let i3 := c Tx
  have hTxc : c Tx = i3 := rfl
  have hi03 : i0 ≠ i3 := fun h => disjoint_left.mp ((hA.1 _ hp0).2 Tx h.symm) hxTx (by simp)
  have hi13 : i1 ≠ i3 := fun h => disjoint_left.mp ((hA.1 _ hp1').2 Tx h.symm) hxTx (by simp)
  have hi23 : i2 ≠ i3 := fun h => disjoint_left.mp ((hA.1 _ hp2').2 Tx h.symm) hxTx (by simp)
  have hdisj_w : ∀ w, (({x, w} : B) ∈ Pairs M) → w ≠ x → w ∉ Tx.1 := fun w hpP hwx hwT =>
    E19H4Absorb7Pd9H1.lin_disj_pair_triple hL hM (T := Tx) hwx.symm hxTx hwT hpP
  have hw03 : w0 ≠ w3 := fun h => hdisj_w w0 (hA.1 _ hp0).1 hw0x (by rw [h, hTx_eq]; simp)
  have hw04 : w0 ≠ w4 := fun h => hdisj_w w0 (hA.1 _ hp0).1 hw0x (by rw [h, hTx_eq]; simp)
  have hw13 : w1 ≠ w3 := fun h => hdisj_w w1 (hA.1 _ hp1').1 hw1x (by rw [h, hTx_eq]; simp)
  have hw14 : w1 ≠ w4 := fun h => hdisj_w w1 (hA.1 _ hp1').1 hw1x (by rw [h, hTx_eq]; simp)
  have hw23 : w2 ≠ w3 := fun h => hdisj_w w2 (hA.1 _ hp2').1 hw2x (by rw [h, hTx_eq]; simp)
  have hw24 : w2 ≠ w4 := fun h => hdisj_w w2 (hA.1 _ hp2').1 hw2x (by rw [h, hTx_eq]; simp)
  let W := (univ : Finset V) \ insert x Y
  have hW5 : W.card = 5 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_insert_of_notMem hxY, hY6]
  have hWeq : W = {w0, w1, w2, w3, w4} := by
    have hsub : ({w0, w1, w2, w3, w4} : B) ⊆ W := fun v hv => by
      refine mem_sdiff.mpr ⟨mem_univ v, fun h => ?_⟩
      rcases (show v = w0 ∨ v = w1 ∨ v = w2 ∨ v = w3 ∨ v = w4 by simpa using hv) with rfl | rfl | rfl | rfl | rfl
      · rcases mem_insert.mp h with rfl | hY; exact hw0x rfl; exact (mem_sdiff.mp (mem_nb.mp hY)).2 (mem_image.mpr ⟨_, hp0, rfl⟩)
      · rcases mem_insert.mp h with rfl | hY; exact hw1x rfl; exact (mem_sdiff.mp (mem_nb.mp hY)).2 (mem_image.mpr ⟨_, hp1', rfl⟩)
      · rcases mem_insert.mp h with rfl | hY; exact hw2x rfl; exact (mem_sdiff.mp (mem_nb.mp hY)).2 (mem_image.mpr ⟨_, hp2', rfl⟩)
      · rcases mem_insert.mp h with rfl | hY; exact hw3x rfl; exact hdisj_w v (mem_sdiff.mp (mem_nb.mp hY)).1 hw3x (by rw [hTx_eq]; simp)
      · rcases mem_insert.mp h with rfl | hY; exact hw4x rfl; exact hdisj_w v (mem_sdiff.mp (mem_nb.mp hY)).1 hw4x (by rw [hTx_eq]; simp)
    have hc5 : ({w0, w1, w2, w3, w4} : B).card = 5 := by simp [hw01, hw02, hw03, hw04, hw12, hw13, hw14, hw23, hw24, hw34]
    exact (eq_of_subset_of_card_le hsub (by rw [hc5, hW5])).symm
  obtain ⟨B2, hB2⟩ := card_pos.mp (hpos i2)
  have hB2c : c B2 = i2 := (mem_filter.mp hB2).2
  by_cases hw4B2 : w4 ∉ B2.1
  · exact E19H4Absorb7Pd9H3_SubA1.suba1_core hT2 hT3 hG1 hG2 hG3 hG4 hL hM hno6 hc hbal hpos hr6 hA hmin hrx hac htd
      hw01 hw02 hw03 hw04 hw12 hw13 hw14 hw23 hw24 hw34 hw0x hw1x hw2x hw3x hw4x
      hWeq hi01 hi02 hi03 hi12 hi13 hi23 hp0 hp1' hp2' hTx_eq hTxc hB2c hw4B2 hf0x hf0u0 hf1x hf1u1
  · push_neg at hw4B2
    have hw3B2 : w3 ∉ B2.1 := fun hw3B2 => by
      have hne : B2.1 ≠ Tx.1 := fun h => hi23 (hB2c.symm.trans (congrArg c (Subtype.ext h) |>.trans hTxc))
      have hlin := QuadFrame.linear hL B2.1 (QuadCore.subset hM (mem_filter.mp B2.2).1) Tx.1 (QuadCore.subset hM (mem_filter.mp Tx.2).1) hne
      have hsub : ({w3, w4} : B) ⊆ B2.1 ∩ Tx.1 :=
        insert_subset (mem_inter.mpr ⟨hw3B2, by rw [hTx_eq]; simp⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hw4B2, by rw [hTx_eq]; simp⟩))
      have := (card_le_card hsub).trans hlin; rw [card_pair hw34] at this; omega
    exact E19H4Absorb7Pd9H3_SubA1.suba1_core hT2 hT3 hG1 hG2 hG3 hG4 hL hM hno6 hc hbal hpos hr6 hA hmin hrx hac htd
      hw01 hw02 hw04 hw03 hw12 hw14 hw13 hw24 hw23 hw34.symm hw0x hw1x hw2x hw4x hw3x
      (hWeq.trans (by ext z; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp⟩)) hi01 hi02 hi03 hi12 hi13 hi23 hp0 hp1' hp2'
      (hTx_eq.trans (by ext z; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩)) hTxc hB2c hw3B2 hf0x hf0u0 hf1x hf1u1
