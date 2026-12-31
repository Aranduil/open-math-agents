import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1

/-! Split H3.R1.H2 (A1 Subcase A0: rdeg=6, ac=3, td=1, unique recolorable A-edge at x)
    into Y5.card = 0 and 2 <= Y5.card, plus shared Subcase A0 structural setup and lemmas. -/

open private Point Block Space large pairDegree largeDegree quadDegree
  QuadFrame QuadCore QuadCore.subset QuadCore.vertexBudget QuadCore.upper QuadCore.noAbsorption CanAbsorb
  QuadFrame.budget QuadFrame.hasQuad QuadFrame.linear
  QuadFrame.maxSize QuadFrame.fullSupport QuadFrame.vertexBudget
  QuadFrame.cover QuadFrame.minSize QuadFrame.enoughLarge
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

open private V B S I Entry Assign Pairs Triples PairDegree Paint Proper Linear pd td
  Valid ti ai ac tc pc used remaining rdeg phi phi2 cblk csz balScore nb cover
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1

namespace E19H4Absorb7Pd9H3_H2
open Finset E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H1
open scoped Classical

private def a1a0_F4 (M : S) (c : Paint M 7) (A : Assign) (x : V) (p : Entry) : Finset I :=
  insert p.2 ((univ : Finset I) \ used c A x)

private def a1a0_AY (M : S) (c : Paint M 7) (A : Assign) (x : V) (p : Entry) : Assign :=
  A.filter fun q => q.2 ∈ a1a0_F4 M c A x p ∧ q.1 ⊆ nb (remaining M A) x

private def a1a0_Y5 (M : S) (c : Paint M 7) (A : Assign) (x : V) (p : Entry) : B :=
  (nb (remaining M A) x).filter fun y => ∃ q ∈ a1a0_AY M c A x p, y ∈ q.1

lemma a1a0_F4_card {M : S} {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    {x : V} (hacx : ac A x = 3) (htdx : td M x = 1) {p : Entry} (hpA : p ∈ A) (hxp : x ∈ p.1) :
    (a1a0_F4 M c A x p).card = 4 := by
  have hux : (used c A x).card = 4 := by rw [used_card hc hA x, htdx, hacx]
  have hF0 : ((univ : Finset I) \ used c A x).card = 3 := by
    have := card_sdiff_add_card_eq_card (subset_univ (used c A x))
    rw [card_univ, Fintype.card_fin, hux] at this; omega
  have hp_in : p.2 ∈ used c A x := mem_union_right _ (mem_pc.mpr ⟨p, hpA, hxp, rfl⟩)
  have hp_not : p.2 ∉ (univ : Finset I) \ used c A x := fun h => (mem_sdiff.mp h).2 hp_in
  unfold a1a0_F4; rw [card_insert_of_notMem hp_not, hF0]

lemma a1a0_F4_sub_Y {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} {p : Entry} (hpA : p ∈ A) (hxp : x ∈ p.1)
    {f0 : I} (hf0x : f0 ∉ used c A x) {w0 : V} (hw0p : w0 ∈ p.1) (hw0x : w0 ≠ x) (hf0w0 : f0 ∉ used c A w0)
    {y : V} (hy : y ∈ nb (remaining M A) x) :
    a1a0_F4 M c A x p ⊆ used c A y := by
  have hpeq : p.1 = {x, w0} := by
    obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 p hpA).1) hxp
    rw [hz, (show w0 = x ∨ w0 = z by simpa [hz] using hw0p).resolve_left hw0x]
  have hp1 : (({x, w0} : B), p.2) ∈ A := (Prod.ext hpeq rfl : p = ({x, w0}, p.2)) ▸ hpA
  have hfull := no_add hA hmin (mem_nb.mp hy)
  intro col hcol
  rcases mem_insert.mp hcol with rfl | hF0
  · obtain ⟨hD, hrem, _, hphi, hix, hother⟩ := recolor_preserve_phi hA hp1 hf0x hf0w0
    have hyx : y ≠ x := (mem_pair_ne (mem_sdiff.mp (mem_nb.mp hy)).1).symm
    have hyw0 : y ≠ w0 := fun h => (mem_sdiff.mp (mem_nb.mp hy)).2 (mem_image.mpr ⟨_, hp1, by rw [h]⟩)
    have hun := no_add hD (fun F hF => hphi.symm ▸ hmin F hF) (hrem.symm ▸ mem_nb.mp hy)
    have hmemD := (mem_union.mp (hun ▸ mem_univ p.2)).resolve_left hix
    rw [hother y hyx hyw0] at hmemD; exact hmemD
  · exact (mem_union.mp (hfull ▸ mem_univ col)).resolve_left (mem_sdiff.mp hF0).2

lemma a1a0_swap_rdeg_ge {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hrx : rdeg M A x = 6) {p : Entry} (hpA : p ∈ A) (hxp : x ∈ p.1)
    {f0 : I} (hf0x : f0 ∉ used c A x) {w0 : V} (hw0p : w0 ∈ p.1) (hw0x : w0 ≠ x) (hf0w0 : f0 ∉ used c A w0)
    {y u : V} {col : I} (hy : y ∈ nb (remaining M A) x)
    (hq : (({y, u} : B), col) ∈ A) (hcol : col ∈ a1a0_F4 M c A x p) :
    5 ≤ rdeg M A u := by
  have hpeq : p.1 = {x, w0} := by
    obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 p hpA).1) hxp
    rw [hz, (show w0 = x ∨ w0 = z by simpa [hz] using hw0p).resolve_left hw0x]
  have hp1 : (({x, w0} : B), p.2) ∈ A := (Prod.ext hpeq rfl : p = ({x, w0}, p.2)) ▸ hpA
  rcases mem_insert.mp hcol with rfl | hF0
  · obtain ⟨hD, hrem, hrdeg, hphi, hix, _⟩ := recolor_preserve_phi hA hp1 hf0x hf0w0
    let A' := insert (({x, w0} : B), f0) (A.erase (({x, w0} : B), p.2))
    have hqne : (({y, u} : B), p.2) ≠ (({x, w0} : B), p.2) := fun h => by
      have hfst : ({y, u} : B) = ({x, w0} : B) := congrArg Prod.fst h
      have hyin : y ∈ ({x, w0} : B) := by rw [← hfst]; simp
      rcases (show y = x ∨ y = w0 by simpa using hyin) with rfl | rfl
      · exact not_self_nb y (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp hy)).1)
      · exact (mem_sdiff.mp (mem_nb.mp hy)).2 (mem_image.mpr ⟨_, hp1, rfl⟩)
    have hqA' : (({y, u} : B), p.2) ∈ A' := mem_insert_of_mem (mem_erase.mpr ⟨hqne, hq⟩)
    have h5 := (swap_rdeg_ge hD (fun F hF => hphi.symm ▸ hmin F hF) (hrem.symm ▸ mem_nb.mp hy) hqA' hix).2
    rw [hrdeg x, hrdeg u, hrx] at h5; omega
  · have h5 := (swap_rdeg_ge hA hmin (mem_nb.mp hy) hq (mem_sdiff.mp hF0).2).2
    omega

lemma a1a0_swap_color_in_adj {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hrx : rdeg M A x = 6) {p : Entry} (hpA : p ∈ A) (hxp : x ∈ p.1)
    {f0 : I} (hf0x : f0 ∉ used c A x) {w0 : V} (hw0p : w0 ∈ p.1) (hw0x : w0 ≠ x) (hf0w0 : f0 ∉ used c A w0)
    {y u v : V} {col : I} (hru : rdeg M A u = 5) (hy : y ∈ nb (remaining M A) x)
    (hq : (({y, u} : B), col) ∈ A) (hcol : col ∈ a1a0_F4 M c A x p)
    (huv : ({u, v} : B) ∈ remaining M A) (hvx : v ≠ x) :
    col ∈ used c A v := by
  have hpeq : p.1 = {x, w0} := by
    obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 p hpA).1) hxp
    rw [hz, (show w0 = x ∨ w0 = z by simpa [hz] using hw0p).resolve_left hw0x]
  have hp1 : (({x, w0} : B), p.2) ∈ A := (Prod.ext hpeq rfl : p = ({x, w0}, p.2)) ▸ hpA
  have haux : ∀ (B0 : Assign), Valid c B0 → (∀ F, Valid c F → phi M B0 ≤ phi M F) →
      rdeg M B0 x = 6 → rdeg M B0 u = 5 → ({x, y} : B) ∈ remaining M B0 →
      (({y, u} : B), col) ∈ B0 → col ∉ used c B0 x → ({u, v} : B) ∈ remaining M B0 →
      col ∈ used c B0 v := by
    intro B0 hB0 hBmin hrx' hru' hxy' hq' hcol' huv'
    obtain ⟨hD, hphi, _, _, _, _, hrest, _⟩ := swap_tie_of_rdeg6_5 hB0 hrx' hru' hxy' hq' hcol'
    let D := insert (({x, y} : B), col) (B0.erase (({y, u} : B), col))
    have huvD : ({u, v} : B) ∈ remaining M D := mem_sdiff.mpr ⟨(mem_sdiff.mp huv').1, fun h => by
      obtain ⟨e, heD, heeq⟩ := mem_image.mp h
      rcases mem_insert.mp heD with rfl | he'
      · have : x ∈ ({u, v} : B) := heeq ▸ (by simp : x ∈ ({x, y} : B))
        rcases (show x = u ∨ x = v by simpa using this) with rfl | rfl
        · exact hcol' (mem_union_right _ (mem_pc.mpr ⟨_, hq', by simp, rfl⟩))
        · exact hvx rfl
      · exact (mem_sdiff.mp huv').2 (mem_image.mpr ⟨e, (mem_erase.mp he').2, heeq⟩)⟩
    have hnot_uD : col ∉ used c D u := fun h => by
      rcases mem_union.mp h with ht | hpc
      · obtain ⟨T, huT, hTc⟩ := mem_tc.mp ht
        exact disjoint_left.mp ((hB0.1 _ hq').2 T hTc) huT (by simp)
      · obtain ⟨e, heD, hue, hec⟩ := mem_pc.mp hpc
        rcases mem_insert.mp heD with rfl | he'
        · rcases (show u = x ∨ u = y by simpa using hue) with rfl | rfl
          · exact hcol' (mem_union_right _ (mem_pc.mpr ⟨_, hq', by simp, rfl⟩))
          · exact mem_pair_ne (hB0.1 _ hq').1 rfl
        · exact disjoint_left.mp ((hB0.2 e (mem_erase.mp he').2 _ hq' (mem_erase.mp he').1).2 hec) hue (by simp)
    have hvD : col ∈ used c D v := (mem_union.mp (no_add hD (fun F hF => hphi.symm ▸ hBmin F hF) huvD ▸ mem_univ col)).resolve_left hnot_uD
    by_cases hvy : v = y
    · subst hvy; exact mem_union_right _ (mem_pc.mpr ⟨_, hq', by simp, rfl⟩)
    · have hvu : v ≠ u := (mem_pair_ne (mem_sdiff.mp huv').1).symm
      rw [hrest v hvx hvu] at hvD; exact hvD
  rcases mem_insert.mp hcol with rfl | hF0
  · by_cases hvw0 : v = w0
    · subst hvw0; exact mem_union_right _ (mem_pc.mpr ⟨_, hp1, by simp, rfl⟩)
    · obtain ⟨hD, hrem, hrdeg, hphi, hix, hother⟩ := recolor_preserve_phi hA hp1 hf0x hf0w0
      let A' := insert (({x, w0} : B), f0) (A.erase (({x, w0} : B), p.2))
      have hqne : (({y, u} : B), p.2) ≠ (({x, w0} : B), p.2) := fun h => by
        have hfst : ({y, u} : B) = ({x, w0} : B) := congrArg Prod.fst h
        have hyin : y ∈ ({x, w0} : B) := by rw [← hfst]; simp
        rcases (show y = x ∨ y = w0 by simpa using hyin) with rfl | rfl
        · exact not_self_nb y (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp hy)).1)
        · exact (mem_sdiff.mp (mem_nb.mp hy)).2 (mem_image.mpr ⟨_, hp1, rfl⟩)
      have hqA' : (({y, u} : B), p.2) ∈ A' := mem_insert_of_mem (mem_erase.mpr ⟨hqne, hq⟩)
      have hvA' := haux A' hD (fun F hF => hphi.symm ▸ hmin F hF) (hrdeg x ▸ hrx) (hrdeg u ▸ hru)
        (hrem.symm ▸ mem_nb.mp hy) hqA' hix (hrem.symm ▸ huv)
      rw [hother v hvx hvw0] at hvA'; exact hvA'
  · exact haux A hA hmin hrx hru (mem_nb.mp hy) hq (mem_sdiff.mp hF0).2 huv

lemma a1a0_y5_props {L M : S} (hM : QuadCore L M) {c : Paint M 7} (hc : Proper c)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hrx : rdeg M A x = 6) (hacx : ac A x = 3) (htdx : td M x = 1)
    {p : Entry} (hpA : p ∈ A) (hxp : x ∈ p.1)
    {f0 : I} (hf0x : f0 ∉ used c A x) {w0 : V} (hw0p : w0 ∈ p.1) (hw0x : w0 ≠ x) (hf0w0 : f0 ∉ used c A w0)
    {y : V} (hy : y ∈ a1a0_Y5 M c A x p) :
    5 ≤ rdeg M A y ∧
    ((used c A y) \ a1a0_F4 M c A x p).card ≤ 1 ∧
    2 ≤ ac A y ∧
    7 ≤ pd M y := by
  obtain ⟨hyY, q, hqAY, hyq⟩ := mem_filter.mp hy
  obtain ⟨hqA, hqcol, hqsub⟩ := mem_filter.mp hqAY
  obtain ⟨z, _, hqeq⟩ := ends (pair2 (hA.1 q hqA).1) hyq
  have hzY : z ∈ nb (remaining M A) x := hqsub (by simp [hqeq])
  have hq' : (({z, y} : B), q.2) ∈ A := (Prod.ext (hqeq.trans (Finset.pair_comm y z)) rfl : q = ({z, y}, q.2)) ▸ hqA
  have hry5 := a1a0_swap_rdeg_ge hA hmin hrx hpA hxp hf0x hw0p hw0x hf0w0 hzY hq' hqcol
  have hF4sub := a1a0_F4_sub_Y hA hmin hpA hxp hf0x hw0p hw0x hf0w0 hyY
  have hF4c := a1a0_F4_card hc hA hacx htdx hpA hxp
  have hru := rdeg_add_used_le_ten hM hc hA y
  have hsd := card_sdiff_add_card_eq_card hF4sub
  have hsp := residual_split hA y; have huc := used_card hc hA y; have hdb := d_bound hM y
  exact ⟨hry5, by omega, by omega, by omega⟩

lemma a1a0_y5_indep {L M : S} (hM : QuadCore L M) {c : Paint M 7} (hc : Proper c)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hrx : rdeg M A x = 6) (hacx : ac A x = 3) (htdx : td M x = 1)
    {p : Entry} (hpA : p ∈ A) (hxp : x ∈ p.1)
    {f0 : I} (hf0x : f0 ∉ used c A x) {w0 : V} (hw0p : w0 ∈ p.1) (hw0x : w0 ≠ x) (hf0w0 : f0 ∉ used c A w0)
    {y1 y2 : V} (h1 : y1 ∈ a1a0_Y5 M c A x p) (h2 : y2 ∈ a1a0_Y5 M c A x p) :
    ({y1, y2} : B) ∉ remaining M A := by
  intro he
  have hp1 := a1a0_y5_props hM hc hA hmin hrx hacx htdx hpA hxp hf0x hw0p hw0x hf0w0 h1
  have hp2 := a1a0_y5_props hM hc hA hmin hrx hacx htdx hpA hxp hf0x hw0p hw0x hf0w0 h2
  have hun := no_add hA hmin he
  have hF4c := a1a0_F4_card hc hA hacx htdx hpA hxp
  have hU3c : ((univ : Finset I) \ a1a0_F4 M c A x p).card = 3 := by
    have := card_sdiff_add_card_eq_card (subset_univ (a1a0_F4 M c A x p))
    rw [card_univ, Fintype.card_fin, hF4c] at this; omega
  have hsub : (univ : Finset I) \ a1a0_F4 M c A x p ⊆ (used c A y1 \ a1a0_F4 M c A x p) ∪ (used c A y2 \ a1a0_F4 M c A x p) := fun col hcol => by
    rcases mem_union.mp (hun ▸ mem_univ col) with h | h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h, (mem_sdiff.mp hcol).2⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h, (mem_sdiff.mp hcol).2⟩)
  have hc' := (card_le_card hsub).trans (card_union_le _ _)
  omega

lemma a1a0_y5_ne_one {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A) (x : V) (p : Entry) :
    (a1a0_Y5 M c A x p).card ≠ 1 := by
  intro h1
  obtain ⟨y, hy⟩ := card_eq_one.mp h1
  obtain ⟨_, q, hqAY, hyq⟩ := mem_filter.mp (hy ▸ mem_singleton_self y)
  obtain ⟨hqA, _, hqsub⟩ := mem_filter.mp hqAY
  obtain ⟨z, hzy, hqeq⟩ := ends (pair2 (hA.1 q hqA).1) hyq
  have hzm : z ∈ a1a0_Y5 M c A x p := mem_filter.mpr ⟨hqsub (by simp [hqeq]), q, hqAY, by simp [hqeq]⟩
  exact hzy (mem_singleton.mp (hy ▸ hzm))

lemma a1a0_csz3_eq1 {L M : S} (hM : QuadCore L M) (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6)
    {c : Paint M 7} (hc : Proper c)
    (hbal : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c')
    {x w3 w4 : V} {T0 : ↑(Triples M)} (htdx : td M x = 1) (hT0 : T0.1 = {x, w3, w4})
    (hcsz1 : csz c (c T0) = 1) :
    3 ≤ td M w3 ∧ 3 ≤ td M w4 ∧ pd M w3 + pd M w4 ≤ 6 ∧
    (∀ f : I, f ≠ c T0 → (∀ T ∈ cblk c f, x ∉ T.1) → csz c f ≤ 2) := by
  have hT0_uniq : ∀ B : ↑(Triples M), c B = c T0 → B = T0 := fun B hBc => by
    obtain ⟨Z, hZ⟩ := card_eq_one.mp hcsz1
    have hBm : B ∈ cblk c (c T0) := mem_filter.mpr ⟨mem_attach _ _, hBc⟩
    have hT0m : T0 ∈ cblk c (c T0) := mem_filter.mpr ⟨mem_attach _ _, rfl⟩
    exact (mem_singleton.mp (hZ ▸ hBm)).trans (mem_singleton.mp (hZ ▸ hT0m)).symm
  have hno_x (T : ↑(Triples M)) (hTne : T ≠ T0) : x ∉ T.1 := fun hxT => by
    have hT0m : T0 ∈ ti (M := M) x := mem_filter.mpr ⟨mem_attach _ _, by rw [hT0]; simp⟩
    have hTm : T ∈ ti (M := M) x := mem_filter.mpr ⟨mem_attach _ _, hxT⟩
    obtain ⟨Z, hZ⟩ := card_eq_one.mp ((ti_card (M := M) x).trans htdx)
    exact hTne ((mem_singleton.mp (hZ ▸ hTm)).trans (mem_singleton.mp (hZ ▸ hT0m)).symm)
  -- Every color i != c T0 must have a triple meeting T0 (else we get a proper 6-coloring!)
  have hhit (col : I) (hne : col ≠ c T0) : ∃ T ∈ cblk c col, w3 ∈ T.1 ∨ w4 ∈ T.1 := by
    by_contra! hall
    have hdisj : ∀ T ∈ cblk c col, Disjoint T.1 T0.1 := fun T hT => disjoint_left.mpr fun v hvT hv0 => by
      rw [hT0] at hv0
      rcases (show v = x ∨ v = w3 ∨ v = w4 by simpa using hv0) with rfl | rfl | rfl
      · exact hno_x T (fun h => hne ((mem_filter.mp hT).2.symm.trans (congrArg c h))) hvT
      · exact (hall T hT).1 hvT
      · exact (hall T hT).2 hvT
    -- Recolor T0 from c T0 to col; then c T0 has 0 triples -> proper 6-coloring!
    let c' : Paint M 7 := fun B => if B = T0 then col else c B
    have hc' : Proper c' := fun a b hab hneI heq => by
      dsimp only [c'] at heq
      by_cases ha : a = T0
      · subst ha; rw [if_pos rfl, if_neg hab.symm] at heq
        have hb : b ∈ cblk c col := mem_filter.mpr ⟨mem_attach _ _, heq.symm⟩
        obtain ⟨v, hv⟩ := hneI; exact disjoint_left.mp (hdisj b hb) (mem_inter.mp hv).2 (mem_inter.mp hv).1
      · by_cases hb : b = T0
        · subst hb; rw [if_neg ha, if_pos rfl] at heq
          have ha' : a ∈ cblk c col := mem_filter.mpr ⟨mem_attach _ _, heq⟩
          obtain ⟨v, hv⟩ := hneI; exact disjoint_left.mp (hdisj a ha') (mem_inter.mp hv).1 (mem_inter.mp hv).2
        · rw [if_neg ha, if_neg hb] at heq; exact hc a b hab hneI heq
    have hmiss : ∀ B : ↑(Triples M), c' B ≠ c T0 := fun B => by
      dsimp only [c']
      split_ifs with h
      · exact hne
      · intro hEq; exact h (hT0_uniq B hEq)
    let emb : { i : I // i ≠ c T0 } ≃ Fin 6 :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique])
    let c6 : Paint M 6 := fun B => emb ⟨c' B, hmiss B⟩
    exact hno6 ⟨c6, fun a b hab hneI heq => hc' a b hab hneI (congrArg Subtype.val (emb.injective heq))⟩
  have hsum_td : 8 ≤ td M w3 + td M w4 := by
    let O := (univ : Finset I).erase (c T0)
    have hOcard : O.card = 6 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    have hsub : O ⊆ (tc c w3 \ {c T0}) ∪ (tc c w4 \ {c T0}) := fun col hcol => by
      obtain ⟨T, hT, h34⟩ := hhit col (mem_erase.mp hcol).1
      rcases h34 with h3 | h4
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_tc.mpr ⟨T, h3, (mem_filter.mp hT).2⟩, by simp [(mem_erase.mp hcol).1]⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_tc.mpr ⟨T, h4, (mem_filter.mp hT).2⟩, by simp [(mem_erase.mp hcol).1]⟩)
    have htc_card (v : V) : (tc c v).card = td M v := by
      rw [← ti_card]; unfold tc; exact card_image_of_injOn fun a ha b hb he => by
        by_contra hn; exact hc a b hn ⟨v, mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩⟩ he
    have h3m : c T0 ∈ tc c w3 := mem_tc.mpr ⟨T0, by rw [hT0]; simp, rfl⟩
    have h4m : c T0 ∈ tc c w4 := mem_tc.mpr ⟨T0, by rw [hT0]; simp, rfl⟩
    have hs3 : (tc c w3 \ {c T0}).card + 1 = td M w3 := by
      have := card_sdiff_add_card_eq_card (singleton_subset_iff.mpr h3m); rw [card_singleton, htc_card] at this; exact this
    have hs4 : (tc c w4 \ {c T0}).card + 1 = td M w4 := by
      have := card_sdiff_add_card_eq_card (singleton_subset_iff.mpr h4m); rw [card_singleton, htc_card] at this; exact this
    have hc' := (card_le_card hsub).trans (card_union_le _ _)
    rw [hOcard] at hc'; omega
  have hdb3 := d_bound hM w3; have hdb4 := d_bound hM w4
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro f hf hnox
  by_contra! hgt2
  have hex_disj : ∃ T ∈ cblk c f, Disjoint T.1 T0.1 := by
    by_contra! hall
    have hhit' (T : ↑(Triples M)) (hT : T ∈ cblk c f) : (T.1 ∩ ({w3, w4} : B)).Nonempty := by
      obtain ⟨v, hvT, hv0⟩ := not_disjoint_iff.mp (hall T hT)
      rw [hT0] at hv0
      rcases (show v = x ∨ v = w3 ∨ v = w4 by simpa using hv0) with rfl | rfl | rfl
      · exact (hnox T hT hvT).elim
      · exact ⟨v, mem_inter.mpr ⟨hvT, by simp⟩⟩
      · exact ⟨v, mem_inter.mpr ⟨hvT, by simp⟩⟩
    choose fv hfv using hhit'
    have hc' : (cblk c f).card ≤ ({w3, w4} : B).card := by
      refine card_le_card_of_injOn (fun T => if h : T ∈ cblk c f then fv T h else x) ?_ ?_
      · intro T hT; simp only [mem_coe.mp hT, dite_true]; exact (mem_inter.mp (hfv T (mem_coe.mp hT))).2
      · intro a ha b hb heq
        have ha' := mem_coe.mp ha; have hb' := mem_coe.mp hb; simp only [ha', hb', dite_true] at heq
        by_contra hne; exact hc a b hne ⟨fv a ha', mem_inter.mpr ⟨(mem_inter.mp (hfv a ha')).1, heq ▸ (mem_inter.mp (hfv b hb')).1⟩⟩
          ((mem_filter.mp ha').2.trans (mem_filter.mp hb').2.symm)
    have h2 : ({w3, w4} : B).card ≤ 2 := card_le_two
    dsimp only [csz] at hgt2; omega
  obtain ⟨T, hT, hdisj⟩ := hex_disj
  obtain ⟨U, hU, v, hv⟩ := rebalance_one hc hbal (T := T) (j := c T0) (by rw [(mem_filter.mp hT).2]; omega)
  have hUT0 : U = T0 := hT0_uniq U (mem_filter.mp hU).2
  exact disjoint_left.mp hdisj (mem_inter.mp hv).1 (hUT0 ▸ (mem_inter.mp hv).2)

lemma a1a0_setup {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) (hpos : ∀ i : I, 1 ≤ csz c i)
    {A : Assign} (hA : Valid c A)
    {x : V} (hrx : rdeg M A x = 6) (hacx : ac A x = 3) (htdx : td M x = 1)
    {p0 : Entry} (hp0A : p0 ∈ A) (hxp0 : x ∈ p0.1)
    (hrec0 : ∃ f : I, f ∉ used c A x ∧ ∃ w ∈ p0.1, w ≠ x ∧ f ∉ used c A w)
    (hnonrec : ∀ q ∈ A, x ∈ q.1 → q ≠ p0 → ∀ w ∈ q.1, w ≠ x → ∀ f : I, f ∉ used c A x → f ∈ used c A w) :
    let Y := nb (remaining M A) x
    let W := (univ : B) \ insert x Y
    ∃ (ws : Fin 5 → V) (is : Fin 4 → I) (B1 B2 T0 : ↑(Triples M)) (f0 : I),
      Function.Injective ws ∧ Function.Injective is ∧
      (∀ k : Fin 5, ws k ∈ W) ∧ W = {ws 0, ws 1, ws 2, ws 3, ws 4} ∧
      used c A x = {is 0, is 1, is 2, is 3} ∧
      p0 = ({x, ws 0}, is 0) ∧
      f0 ∉ used c A x ∧ f0 ∉ used c A (ws 0) ∧
      (∀ f : I, f ∉ used c A x → f ∈ used c A (ws 1) ∧ f ∈ used c A (ws 2)) ∧
      (({x, ws 0} : B), is 0) ∈ A ∧ (({x, ws 1} : B), is 1) ∈ A ∧ (({x, ws 2} : B), is 2) ∈ A ∧
      T0.1 = {x, ws 3, ws 4} ∧ c T0 = is 3 ∧ ({ws 3, ws 4} : B) ∉ Pairs M ∧
      c B1 = is 1 ∧ c B2 = is 2 ∧
      (B1.1 ∩ W).card ≤ (B2.1 ∩ W).card ∧ ws 4 ∉ B1.1 := by
  intro Y W
  have hE2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hYcard : Y.card = 6 := (nb_card hE2 x).trans hrx
  have hxY : x ∉ Y := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  have hWcard : W.card = 5 := by
    have := card_sdiff_add_card_eq_card (subset_univ (insert x Y))
    rw [card_univ, Fintype.card_fin, card_insert_of_notMem hxY, hYcard] at this
    dsimp only [W]; omega
  -- Unique triple T0 containing x (card 3, since pd x = 9 and pd + 2*td + qd <= 11)
  obtain ⟨T0, hT0_eq⟩ := card_eq_one.mp ((ti_card (M := M) x).trans htdx)
  have hxT0 : x ∈ T0.1 := (mem_filter.mp (by rw [hT0_eq]; simp : T0 ∈ ti (M := M) x)).2
  have hT0_card : T0.1.card = 3 := by
    have h3 : 3 ≤ T0.1.card := (mem_filter.mp T0.2).2
    have h4 : T0.1.card ≤ 4 := QuadFrame.maxSize hL T0.1 (QuadCore.subset hM (mem_filter.mp T0.2).1)
    by_contra hne
    have hT4 : T0.1.card = 4 := by omega
    have hvb := QuadCore.vertexBudget hM x
    rw [← pd_eq_pairDegree] at hvb
    have hpdx : pd M x = 9 := by have := residual_split hA x; omega
    have hld : 1 ≤ largeDegree L x := card_pos.mpr ⟨T0.1, mem_filter.mpr ⟨QuadCore.subset hM (mem_filter.mp T0.2).1, h3, hxT0⟩⟩
    have hqd : 1 ≤ quadDegree L x := card_pos.mpr ⟨T0.1, mem_filter.mpr ⟨QuadCore.subset hM (mem_filter.mp T0.2).1, hT4, hxT0⟩⟩
    omega
  obtain ⟨u3, u4, hu34, hT0_er⟩ := card_eq_two.mp (by rw [card_erase_of_mem hxT0, hT0_card] : (T0.1.erase x).card = 2)
  have hu3T0 : u3 ∈ T0.1 := (mem_erase.mp (by rw [hT0_er]; simp : u3 ∈ T0.1.erase x)).2
  have hu4T0 : u4 ∈ T0.1 := (mem_erase.mp (by rw [hT0_er]; simp : u4 ∈ T0.1.erase x)).2
  have hu3x : u3 ≠ x := (mem_erase.mp (by rw [hT0_er]; simp : u3 ∈ T0.1.erase x)).1
  have hu4x : u4 ≠ x := (mem_erase.mp (by rw [hT0_er]; simp : u4 ∈ T0.1.erase x)).1
  have hT0_vals : T0.1 = {x, u3, u4} := by rw [← insert_erase hxT0, hT0_er]
  have hnoP (a b : V) (hab : a ≠ b) (ha : a ∈ T0.1) (hb : b ∈ T0.1) : ({a, b} : B) ∉ Pairs M :=
    fun h => E19H4Absorb7Pd9.lin_disj_pair_triple hL hM (T := T0) hab ha hb h
  have hu3W : u3 ∈ W := mem_sdiff.mpr ⟨mem_univ u3, fun h => by
    rcases mem_insert.mp h with rfl | hY; · exact hu3x rfl
    · exact hnoP x u3 hu3x.symm hxT0 hu3T0 (mem_sdiff.mp (mem_nb.mp hY)).1⟩
  have hu4W : u4 ∈ W := mem_sdiff.mpr ⟨mem_univ u4, fun h => by
    rcases mem_insert.mp h with rfl | hY; · exact hu4x rfl
    · exact hnoP x u4 hu4x.symm hxT0 hu4T0 (mem_sdiff.mp (mem_nb.mp hY)).1⟩
  -- Extract the 3 entries in ai A x: p0 plus p1, p2!
  have hp0_mem : p0 ∈ ai A x := mem_filter.mpr ⟨hp0A, hxp0⟩
  obtain ⟨p1, p2, hp12, hai_er⟩ := card_eq_two.mp (by rw [card_erase_of_mem hp0_mem]; unfold ac at hacx; rw [hacx] : ((ai A x).erase p0).card = 2)
  have hp1_ai : p1 ∈ ai A x := (mem_erase.mp (by rw [hai_er]; simp : p1 ∈ (ai A x).erase p0)).2
  have hp2_ai : p2 ∈ ai A x := (mem_erase.mp (by rw [hai_er]; simp : p2 ∈ (ai A x).erase p0)).2
  have hp10 : p1 ≠ p0 := (mem_erase.mp (by rw [hai_er]; simp : p1 ∈ (ai A x).erase p0)).1
  have hp20 : p2 ≠ p0 := (mem_erase.mp (by rw [hai_er]; simp : p2 ∈ (ai A x).erase p0)).1
  have hai_eq : ai A x = {p0, p1, p2} := by rw [← insert_erase hp0_mem, hai_er]
  have hpmem (q : Entry) (hq : q ∈ ai A x) : ∃ u ∈ W, u ≠ u3 ∧ u ≠ u4 ∧ q.1 = {x, u} := by
    obtain ⟨hqA, hxq⟩ := mem_filter.mp hq
    obtain ⟨u, hux, hqeq⟩ := ends (pair2 (hA.1 q hqA).1) hxq
    have huP : ({x, u} : B) ∈ Pairs M := hqeq ▸ (hA.1 q hqA).1
    have hu3 : u ≠ u3 := fun h => hnoP x u3 hu3x.symm hxT0 hu3T0 (h ▸ huP)
    have hu4 : u ≠ u4 := fun h => hnoP x u4 hu4x.symm hxT0 hu4T0 (h ▸ huP)
    have huY : u ∉ Y := fun h => (mem_sdiff.mp (mem_nb.mp h)).2 (mem_image.mpr ⟨q, hqA, hqeq⟩)
    exact ⟨u, mem_sdiff.mpr ⟨mem_univ u, by simp [hux, huY]⟩, hu3, hu4, hqeq⟩
  obtain ⟨u0, hu0W, hu03, hu04, hp0eq⟩ := hpmem p0 hp0_mem
  obtain ⟨u1, hu1W, hu13, hu14, hp1eq⟩ := hpmem p1 hp1_ai
  obtain ⟨u2, hu2W, hu23, hu24, hp2eq⟩ := hpmem p2 hp2_ai
  have hu01 : u0 ≠ u1 := fun h => hp10.symm (by by_contra hne; exact (hA.2 p0 hp0A p1 (mem_filter.mp hp1_ai).1 hne).1 (hp0eq.trans (h ▸ hp1eq.symm)))
  have hu02 : u0 ≠ u2 := fun h => hp20.symm (by by_contra hne; exact (hA.2 p0 hp0A p2 (mem_filter.mp hp2_ai).1 hne).1 (hp0eq.trans (h ▸ hp2eq.symm)))
  have hu12 : u1 ≠ u2 := fun h => hp12 (by by_contra hne; exact (hA.2 p1 (mem_filter.mp hp1_ai).1 p2 (mem_filter.mp hp2_ai).1 hne).1 (hp1eq.trans (h ▸ hp2eq.symm)))
  have hW_eq0 : W = {u0, u1, u2, u3, u4} := by
    have hsub : ({u0, u1, u2, u3, u4} : B) ⊆ W := by intro v hv; rcases (show v = u0 ∨ v = u1 ∨ v = u2 ∨ v = u3 ∨ v = u4 by simpa using hv) with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hc5 : ({u0, u1, u2, u3, u4} : B).card = 5 := by
      rw [card_insert_of_notMem (by simp [hu01, hu02, hu03, hu04]), card_insert_of_notMem (by simp [hu12, hu13, hu14]),
          card_insert_of_notMem (by simp [hu23, hu24]), card_pair hu34]
    exact (eq_of_subset_of_card_le hsub (by omega)).symm
  -- Recolorable witness f0 for u0 and non-recolorable for u1, u2
  obtain ⟨f0, hf0x, w0', hw0'p, hw0'x, hf0w0'⟩ := hrec0
  have hw0'_eq : w0' = u0 := (show w0' = x ∨ w0' = u0 by simpa [hp0eq] using hw0'p).resolve_left hw0'x
  rw [hw0'_eq] at hf0w0'
  have hnon1 (f : I) (hfx : f ∉ used c A x) : f ∈ used c A u1 :=
    hnonrec p1 (mem_filter.mp hp1_ai).1 (mem_filter.mp hp1_ai).2 hp10 u1 (by simp [hp1eq]) (fun h => (mem_sdiff.mp hu1W).2 (h ▸ mem_insert_self _ _)) f hfx
  have hnon2 (f : I) (hfx : f ∉ used c A x) : f ∈ used c A u2 :=
    hnonrec p2 (mem_filter.mp hp2_ai).1 (mem_filter.mp hp2_ai).2 hp20 u2 (by simp [hp2eq]) (fun h => (mem_sdiff.mp hu2W).2 (h ▸ mem_insert_self _ _)) f hfx
  -- Colors i0, i1, i2, i3 are pairwise distinct and used c A x = {i0, i1, i2, i3}
  let i0 := p0.2; let i1 := p1.2; let i2 := p2.2; let i3 := c T0
  have hi_ne_pc (a b : Entry) (ha : a ∈ ai A x) (hb : b ∈ ai A x) (hab : a ≠ b) : a.2 ≠ b.2 := fun heq =>
    disjoint_left.mp ((hA.2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab).2 heq) (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have hi_ne_tc (a : Entry) (ha : a ∈ ai A x) : a.2 ≠ i3 := fun heq =>
    disjoint_left.mp ((hA.1 a (mem_filter.mp ha).1).2 T0 heq.symm) hxT0 (mem_filter.mp ha).2
  have hi01 : i0 ≠ i1 := hi_ne_pc p0 p1 hp0_mem hp1_ai hp10.symm
  have hi02 : i0 ≠ i2 := hi_ne_pc p0 p2 hp0_mem hp2_ai hp20.symm
  have hi12 : i1 ≠ i2 := hi_ne_pc p1 p2 hp1_ai hp2_ai hp12
  have hi03 : i0 ≠ i3 := hi_ne_tc p0 hp0_mem
  have hi13 : i1 ≠ i3 := hi_ne_tc p1 hp1_ai
  have hi23 : i2 ≠ i3 := hi_ne_tc p2 hp2_ai
  have husedx0 : used c A x = {i0, i1, i2, i3} := by
    ext col; simp only [used, tc, pc, mem_union, mem_image, mem_insert, mem_singleton]
    rw [hT0_eq, hai_eq]
    constructor
    · rintro (⟨T, hT, rfl⟩ | ⟨q, hq, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr (congrArg c (mem_singleton.mp hT))))
      · rcases (show q = p0 ∨ q = p1 ∨ q = p2 by simpa using hq) with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inr ⟨p0, by simp, rfl⟩
      · exact Or.inr ⟨p1, by simp, rfl⟩
      · exact Or.inr ⟨p2, by simp, rfl⟩
      · exact Or.inl ⟨T0, by simp, rfl⟩
  -- Pick triples B1_0 of color i1 and B2_0 of color i2
  obtain ⟨B1_0, hB1_0⟩ := card_pos.mp (hpos i1)
  obtain ⟨B2_0, hB2_0⟩ := card_pos.mp (hpos i2)
  have hB1c : c B1_0 = i1 := (mem_filter.mp hB1_0).2
  have hB2c : c B2_0 = i2 := (mem_filter.mp hB2_0).2
  -- Helper to assemble after WLOG swaps of (u1,u2) and (u3,u4)
  have hbuild (v1 v2 v3 v4 : V) (j1 j2 : I) (Ba Bb : ↑(Triples M))
      (hv1W : v1 ∈ W) (hv2W : v2 ∈ W) (hv3W : v3 ∈ W) (hv4W : v4 ∈ W)
      (h01 : u0 ≠ v1) (h02 : u0 ≠ v2) (h03 : u0 ≠ v3) (h04 : u0 ≠ v4)
      (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h34 : v3 ≠ v4)
      (hWe : W = {u0, v1, v2, v3, v4}) (hT0e : T0.1 = {x, v3, v4})
      (hj01 : i0 ≠ j1) (hj02 : i0 ≠ j2) (hj12 : j1 ≠ j2) (hj13 : j1 ≠ i3) (hj23 : j2 ≠ i3)
      (hux : used c A x = {i0, j1, j2, i3})
      (hA1 : (({x, v1} : B), j1) ∈ A) (hA2 : (({x, v2} : B), j2) ∈ A)
      (hn1 : ∀ f : I, f ∉ used c A x → f ∈ used c A v1) (hn2 : ∀ f : I, f ∉ used c A x → f ∈ used c A v2)
      (hBac : c Ba = j1) (hBbc : c Bb = j2)
      (hord : (Ba.1 ∩ W).card ≤ (Bb.1 ∩ W).card) (hv4not : v4 ∉ Ba.1) :
      ∃ (ws : Fin 5 → V) (is : Fin 4 → I) (B1 B2 T0' : ↑(Triples M)) (f0' : I),
        Function.Injective ws ∧ Function.Injective is ∧
        (∀ k : Fin 5, ws k ∈ W) ∧ W = {ws 0, ws 1, ws 2, ws 3, ws 4} ∧
        used c A x = {is 0, is 1, is 2, is 3} ∧ p0 = ({x, ws 0}, is 0) ∧
        f0' ∉ used c A x ∧ f0' ∉ used c A (ws 0) ∧
        (∀ f : I, f ∉ used c A x → f ∈ used c A (ws 1) ∧ f ∈ used c A (ws 2)) ∧
        (({x, ws 0} : B), is 0) ∈ A ∧ (({x, ws 1} : B), is 1) ∈ A ∧ (({x, ws 2} : B), is 2) ∈ A ∧
        T0'.1 = {x, ws 3, ws 4} ∧ c T0' = is 3 ∧ ({ws 3, ws 4} : B) ∉ Pairs M ∧
        c B1 = is 1 ∧ c B2 = is 2 ∧ (B1.1 ∩ W).card ≤ (B2.1 ∩ W).card ∧ ws 4 ∉ B1.1 := by
    let ws : Fin 5 → V := ![u0, v1, v2, v3, v4]
    let is : Fin 4 → I := ![i0, j1, j2, i3]
    have hws_inj : Function.Injective ws := by
      intro a b hab; fin_cases a <;> fin_cases b <;>
        first | rfl | exact absurd hab h01 | exact absurd hab h02 | exact absurd hab h03 | exact absurd hab h04 |
          exact absurd hab.symm h01 | exact absurd hab h12 | exact absurd hab h13 | exact absurd hab h14 |
          exact absurd hab.symm h02 | exact absurd hab.symm h12 | exact absurd hab h23 | exact absurd hab h24 |
          exact absurd hab.symm h03 | exact absurd hab.symm h13 | exact absurd hab.symm h23 | exact absurd hab h34 |
          exact absurd hab.symm h04 | exact absurd hab.symm h14 | exact absurd hab.symm h24 | exact absurd hab.symm h34
    have his_inj : Function.Injective is := by
      intro a b hab; fin_cases a <;> fin_cases b <;>
        first | rfl | exact absurd hab hj01 | exact absurd hab hj02 | exact absurd hab hi03 |
          exact absurd hab.symm hj01 | exact absurd hab hj12 | exact absurd hab hj13 |
          exact absurd hab.symm hj02 | exact absurd hab.symm hj12 | exact absurd hab hj23 |
          exact absurd hab.symm hi03 | exact absurd hab.symm hj13 | exact absurd hab.symm hj23
    have hv34_notP : ({v3, v4} : B) ∉ Pairs M := hnoP v3 v4 h34 (by rw [hT0e]; simp) (by rw [hT0e]; simp)
    exact ⟨ws, is, Ba, Bb, T0, f0, hws_inj, his_inj,
      fun k => by fin_cases k <;> assumption, hWe, hux, Prod.ext hp0eq rfl, hf0x, hf0w0',
      fun f hfx => ⟨hn1 f hfx, hn2 f hfx⟩, (Prod.ext hp0eq rfl : p0 = ({x, u0}, i0)) ▸ hp0A, hA1, hA2,
      hT0e, rfl, hv34_notP, hBac, hBbc, hord, hv4not⟩
  have hnot_both (Ba : ↑(Triples M)) (hBne : c Ba ≠ i3) : u3 ∉ Ba.1 ∨ u4 ∉ Ba.1 := by
    by_contra! h; obtain ⟨h3, h4⟩ := h
    have hne : Ba.1 ≠ T0.1 := fun hEq => hBne (congrArg c (Subtype.ext hEq))
    have hlin := QuadFrame.linear hL Ba.1 (QuadCore.subset hM (mem_filter.mp Ba.2).1) T0.1 (QuadCore.subset hM (mem_filter.mp T0.2).1) hne
    have hsub : ({u3, u4} : B) ⊆ Ba.1 ∩ T0.1 := fun v hv => mem_inter.mpr ⟨by rcases (show v = u3 ∨ v = u4 by simpa using hv) with rfl | rfl <;> assumption, by rw [hT0_vals]; rcases (show v = u3 ∨ v = u4 by simpa using hv) with rfl | rfl <;> simp⟩
    have hc' := (card_le_card hsub).trans hlin; rw [card_pair hu34] at hc'; omega
  have hA1_0 : (({x, u1} : B), i1) ∈ A := (Prod.ext hp1eq rfl : p1 = ({x, u1}, i1)) ▸ (mem_filter.mp hp1_ai).1
  have hA2_0 : (({x, u2} : B), i2) ∈ A := (Prod.ext hp2eq rfl : p2 = ({x, u2}, i2)) ▸ (mem_filter.mp hp2_ai).1
  have hsw5_34 (a b c d e : V) : ({a, b, c, d, e} : B) = {a, b, c, e, d} := by
    ext v; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl); exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr (Or.inr rfl))); exact Or.inr (Or.inr (Or.inr (Or.inl rfl))), by rintro (rfl|rfl|rfl|rfl|rfl); exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr (Or.inr rfl))); exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  have hsw5_12 (a b c d e : V) : ({a, b, c, d, e} : B) = {a, c, b, d, e} := by
    ext v; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl); exact Or.inl rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inr (Or.inl rfl))); exact Or.inr (Or.inr (Or.inr (Or.inr rfl))), by rintro (rfl|rfl|rfl|rfl|rfl); exact Or.inl rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inr (Or.inl rfl))); exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
  have hsw4_12 (a b c d : I) : ({a, b, c, d} : Finset I) = {a, c, b, d} := by
    ext v; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl); exact Or.inl rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inr rfl)), by rintro (rfl|rfl|rfl|rfl); exact Or.inl rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inr rfl))⟩
  have hsw3_12 (a b c : V) : ({a, b, c} : B) = {a, c, b} := by
    ext v; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl), by rintro (rfl|rfl|rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl)⟩
  by_cases hord : (B1_0.1 ∩ W).card ≤ (B2_0.1 ∩ W).card
  · rcases hnot_both B1_0 (hB1c.symm ▸ hi13) with h3n | h4n
    · exact hbuild u1 u2 u4 u3 i1 i2 B1_0 B2_0 hu1W hu2W hu4W hu3W hu01 hu02 hu04 hu03 hu12 hu14 hu13 hu24 hu23 hu34.symm
        (hW_eq0.trans (hsw5_34 _ _ _ _ _)) (hT0_vals.trans (hsw3_12 _ _ _)) hi01 hi02 hi12 hi13 hi23 husedx0
        hA1_0 hA2_0 hnon1 hnon2 hB1c hB2c hord h3n
    · exact hbuild u1 u2 u3 u4 i1 i2 B1_0 B2_0 hu1W hu2W hu3W hu4W hu01 hu02 hu03 hu04 hu12 hu13 hu14 hu23 hu24 hu34
        hW_eq0 hT0_vals hi01 hi02 hi12 hi13 hi23 husedx0 hA1_0 hA2_0 hnon1 hnon2 hB1c hB2c hord h4n
  · rcases hnot_both B2_0 (hB2c.symm ▸ hi23) with h3n | h4n
    · exact hbuild u2 u1 u4 u3 i2 i1 B2_0 B1_0 hu2W hu1W hu4W hu3W hu02 hu01 hu04 hu03 hu12.symm hu24 hu23 hu14 hu13 hu34.symm
        ((hW_eq0.trans (hsw5_12 _ _ _ _ _)).trans (hsw5_34 _ _ _ _ _)) (hT0_vals.trans (hsw3_12 _ _ _)) hi02 hi01 hi12.symm hi23 hi13
        (husedx0.trans (hsw4_12 _ _ _ _)) hA2_0 hA1_0 hnon2 hnon1 hB2c hB1c (by omega) h3n
    · exact hbuild u2 u1 u3 u4 i2 i1 B2_0 B1_0 hu2W hu1W hu3W hu4W hu02 hu01 hu03 hu04 hu12.symm hu23 hu24 hu13 hu14 hu34
        (hW_eq0.trans (hsw5_12 _ _ _ _ _)) hT0_vals hi02 hi01 hi12.symm hi23 hi13
        (husedx0.trans (hsw4_12 _ _ _ _)) hA2_0 hA1_0 hnon2 hnon1 hB2c hB1c (by omega) h4n

end E19H4Absorb7Pd9H3_H2

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    (∃ x : V, pd M x = 9) →
    (¬ ∃ c6 : Paint M 6, Proper c6) →
    ∀ (c : Paint M 7), Proper c →
    (∀ c' : Paint M 7, Proper c' →
      balScore c ≤ balScore c') →
    (∀ i : I, 1 ≤ csz c i) →
    (∀ (D : Assign), Valid c D →
      (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v ≤ 6) →
    (∀ (D : Assign), Valid c D →
      (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 3 →
        td M v = 0 → False) →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    ∀ x : V, rdeg M A x = 6 →
      ac A x = 3 → td M x = 1 →
      ∀ p : Entry, p ∈ A → x ∈ p.1 →
        (∃ f : I, f ∉ used c A x ∧ ∃ w ∈ p.1, w ≠ x ∧ f ∉ used c A w) →
        (∀ q ∈ A, x ∈ q.1 → q ≠ p →
          ∀ w ∈ q.1, w ≠ x → ∀ f : I, f ∉ used c A x → f ∈ used c A w) →
        (E19H4Absorb7Pd9H3_H2.a1a0_Y5 M c A x p).card = 0 → False

def H2 : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    (∃ x : V, pd M x = 9) →
    (¬ ∃ c6 : Paint M 6, Proper c6) →
    ∀ (c : Paint M 7), Proper c →
    (∀ c' : Paint M 7, Proper c' →
      balScore c ≤ balScore c') →
    (∀ i : I, 1 ≤ csz c i) →
    (∀ (D : Assign), Valid c D →
      (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v ≤ 6) →
    (∀ (D : Assign), Valid c D →
      (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 3 →
        td M v = 0 → False) →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    ∀ x : V, rdeg M A x = 6 →
      ac A x = 3 → td M x = 1 →
      ∀ p : Entry, p ∈ A → x ∈ p.1 →
        (∃ f : I, f ∉ used c A x ∧ ∃ w ∈ p.1, w ≠ x ∧ f ∉ used c A w) →
        (∀ q ∈ A, x ∈ q.1 → q ≠ p →
          ∀ w ∈ q.1, w ≠ x → ∀ f : I, f ∉ used c A x → f ∈ used c A w) →
        2 ≤ (E19H4Absorb7Pd9H3_H2.a1a0_Y5 M c A x p).card → False

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 L M hL hM h9 hno6 c hc hbal hpos hr6 hnoA0 A hA hmin x hrx hac htd p hp hxp hrec hnonrec
  have hne1 := E19H4Absorb7Pd9H3_H2.a1a0_y5_ne_one hA x p
  by_cases h0 : (E19H4Absorb7Pd9H3_H2.a1a0_Y5 M c A x p).card = 0
  · exact h1 L M hL hM h9 hno6 c hc hbal hpos hr6 hnoA0 A hA hmin x hrx hac htd p hp hxp hrec hnonrec h0
  · exact h2 L M hL hM h9 hno6 c hc hbal hpos hr6 hnoA0 A hA hmin x hrx hac htd p hp hxp hrec hnonrec (by omega)

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
