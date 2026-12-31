import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1

/-! Reduction for K = 7, pd <= 9: ruling out residual degree >= 6 via rdeg <= 6,
    A0 (rdeg=6, ac=3, td=0), A1 (rdeg=6, ac=3, td=1), and ac=2, closing ac <= 1 directly. -/

open private Point Block Space large pairDegree largeDegree quadDegree
  QuadFrame QuadCore QuadCore.subset QuadCore.vertexBudget QuadCore.upper QuadCore.noAbsorption CanAbsorb
  QuadFrame.budget QuadFrame.hasQuad QuadFrame.linear
  QuadFrame.maxSize QuadFrame.fullSupport QuadFrame.vertexBudget
  QuadFrame.cover QuadFrame.minSize QuadFrame.enoughLarge
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

open private V B S I Entry Assign Pairs Triples PairDegree Paint Proper Linear pd td
  Valid ti ai ac tc pc used remaining rdeg phi phi2 cblk csz balScore nb cover
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1

namespace E19H4Absorb7Pd9H1
open Finset E19QuadTight E19H4Absorb7Pd9
open scoped Classical

lemma used_card_le_four_of_pd_le_eight {L M : S} (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    {v : V} (hpd : pd M v ≤ 8) (hr : 5 ≤ rdeg M A v) :
    (used c A v).card ≤ 4 := by
  have h := rdeg_add_used_le_of_pd hM hc hA hpd ⟨le_rfl, by omega⟩
  omega

lemma pd_le_seven_of_swap6 {L M : S} (hM : QuadCore L M)
    {c : Paint M 7}
    (hr6 : ∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) → ∀ v, rdeg M D v ≤ 6)
    (hno63 : ∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 3 → False)
    (hno62 : ∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 2 → False)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x y z : V} {col : I}
    (hrx : rdeg M A x = 6) (hrz : 5 ≤ rdeg M A z)
    (hy : ({x, y} : B) ∈ remaining M A)
    (hp : (({y, z} : B), col) ∈ A) (hcol : col ∉ used c A x) :
    pd M z ≤ 7 := by
  have hspz := residual_split hA z
  have hdz := pd_le_nine hM z
  have hrz6 := hr6 A hA hmin z
  by_contra! hgt7
  by_cases h6 : rdeg M A z = 6
  · by_cases ha3 : ac A z = 3
    · exact hno63 A hA hmin z h6 ha3
    · exact hno62 A hA hmin z h6 (by omega)
  · have h5 : rdeg M A z = 5 := by omega
    let D := insert (({x, y} : B), col) (A.erase (({y, z} : B), col))
    obtain ⟨hD, hphi, _, hDz6, hDaz, _, _, _⟩ := swap_tie_of_rdeg6_5 hA hrx h5 hy hp hcol
    change Valid c D at hD
    change phi M D = phi M A at hphi
    change rdeg M D z = 6 at hDz6
    change ac D z + 1 = ac A z at hDaz
    by_cases ha4 : ac A z = 4
    · exact hno63 D hD (fun F hF => hphi.symm ▸ hmin F hF) z hDz6 (by omega)
    · exact hno62 D hD (fun F hF => hphi.symm ▸ hmin F hF) z hDz6 (by omega)

lemma pd_eq_pairDegree (M : S) (v : V) : pd M v = pairDegree M v := by
  unfold pd PairDegree Pairs pairDegree
  congr 1; ext e; simp [mem_filter, and_assoc]

lemma td_le_largeDegree {L M : S} (hM : QuadCore L M) (v : V) :
    td M v ≤ largeDegree L v := by
  unfold td PairDegree Triples largeDegree
  refine card_le_card fun b hb => ?_
  obtain ⟨hb1, hv⟩ := mem_filter.mp hb
  obtain ⟨hbM, hb3⟩ := mem_filter.mp hb1
  exact mem_filter.mpr ⟨QuadCore.subset hM hbM, hb3, hv⟩

lemma sum_largeDegree_eq {L : S} (hL : QuadFrame L) :
    ∑ v : V, largeDegree L v = 3 * (large L).card + (L.filter fun b => b.card = 4).card := by
  have h1 : ∑ v : V, largeDegree L v = ∑ b ∈ large L, b.card := by
    unfold largeDegree large
    calc ∑ v : V, (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card
        = ∑ v : V, ∑ b ∈ L.filter (fun b => 3 ≤ b.card), if v ∈ b then 1 else 0 := by
          refine sum_congr rfl fun v _ => ?_
          rw [← sum_filter, filter_filter, card_eq_sum_ones]
      _ = ∑ b ∈ L.filter (fun b => 3 ≤ b.card), ∑ v : V, if v ∈ b then 1 else 0 := sum_comm
      _ = ∑ b ∈ L.filter (fun b => 3 ≤ b.card), b.card := by
          refine sum_congr rfl fun b _ => ?_
          rw [← sum_filter, filter_mem_eq_inter, univ_inter, card_eq_sum_ones]
  rw [h1]
  have hq : L.filter (fun b => b.card = 4) = (large L).filter (fun b => b.card = 4) := by
    ext b; simp only [large, mem_filter]; constructor
    · rintro ⟨hb, h4⟩; exact ⟨⟨hb, by omega⟩, h4⟩
    · rintro ⟨⟨hb, _⟩, h4⟩; exact ⟨hb, h4⟩
  rw [hq]
  calc ∑ b ∈ large L, b.card
      = ∑ b ∈ large L, (3 + if b.card = 4 then 1 else 0) := by
        refine sum_congr rfl fun b hb => ?_
        obtain ⟨hbL, hb3⟩ := mem_filter.mp hb
        have hb4 := QuadFrame.maxSize hL b hbL
        interval_cases b.card <;> decide
    _ = 3 * (large L).card + ((large L).filter fun b => b.card = 4).card := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, sum_boole, Nat.cast_id]

lemma sum_quadDegree_eq {L : S} :
    ∑ v : V, quadDegree L v = 4 * (L.filter fun b => b.card = 4).card := by
  have h1 : ∑ v : V, quadDegree L v = ∑ b ∈ L.filter (fun b => b.card = 4), b.card := by
    unfold quadDegree
    calc ∑ v : V, (L.filter fun b => b.card = 4 ∧ v ∈ b).card
        = ∑ v : V, ∑ b ∈ L.filter (fun b => b.card = 4), if v ∈ b then 1 else 0 := by
          refine sum_congr rfl fun v _ => ?_
          rw [← sum_filter, filter_filter, card_eq_sum_ones]
      _ = ∑ b ∈ L.filter (fun b => b.card = 4), ∑ v : V, if v ∈ b then 1 else 0 := sum_comm
      _ = ∑ b ∈ L.filter (fun b => b.card = 4), b.card := by
          refine sum_congr rfl fun b _ => ?_
          rw [← sum_filter, filter_mem_eq_inter, univ_inter, card_eq_sum_ones]
  rw [h1]
  calc ∑ b ∈ L.filter (fun b => b.card = 4), b.card
      = ∑ _b ∈ L.filter (fun b => b.card = 4), 4 :=
        sum_congr rfl fun b hb => (mem_filter.mp hb).2
    _ = 4 * (L.filter fun b => b.card = 4).card := by rw [sum_const, smul_eq_mul, mul_comm]

lemma sum_pd_add_6m_6q_le_132 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M) :
    (∑ v : V, pd M v) + 6 * (large L).card + 6 * (L.filter fun b => b.card = 4).card ≤ 132 := by
  have hsum : ∑ v : V, (pd M v + 2 * largeDegree L v + quadDegree L v) ≤ ∑ _v : V, 11 := by
    refine sum_le_sum fun v _ => ?_
    rw [pd_eq_pairDegree]
    exact QuadCore.vertexBudget hM v
  have h132 : ∑ _v : V, (11 : ℕ) = 132 := by decide
  rw [h132, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_largeDegree_eq hL, sum_quadDegree_eq] at hsum
  omega

lemma sum_pd_le_72 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M) :
    ∑ v : V, pd M v ≤ 72 := by
  have h := sum_pd_add_6m_6q_le_132 hL hM
  have hm := QuadFrame.enoughLarge hL
  obtain ⟨Q, hQL, hQ4⟩ := QuadFrame.hasQuad hL
  have hq : 1 ≤ (L.filter fun b => b.card = 4).card :=
    card_pos.mpr ⟨Q, mem_filter.mpr ⟨hQL, hQ4⟩⟩
  omega

lemma sum_rdeg_add_used_le_132 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A) :
    (∑ v : V, rdeg M A v) + (∑ v : V, (used c A v).card) +
      3 * (large L).card + 5 * (L.filter fun b => b.card = 4).card ≤ 132 := by
  have hpd := sum_pd_add_6m_6q_le_132 hL hM
  have hsplit : ∑ v : V, pd M v = (∑ v : V, rdeg M A v) + (∑ v : V, ac A v) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => (residual_split hA v).symm
  have hused : ∑ v : V, (used c A v).card = (∑ v : V, td M v) + (∑ v : V, ac A v) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => used_card hc hA v
  have htd : ∑ v : V, td M v ≤ ∑ v : V, largeDegree L v :=
    sum_le_sum fun v _ => td_le_largeDegree hM v
  rw [sum_largeDegree_eq hL] at htd
  omega

lemma sum_rdeg_add_used_le_100 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A) :
    (∑ v : V, rdeg M A v) + (∑ v : V, (used c A v).card) ≤ 100 := by
  have h := sum_rdeg_add_used_le_132 hL hM hc hA
  have hm := QuadFrame.enoughLarge hL
  obtain ⟨Q, hQL, hQ4⟩ := QuadFrame.hasQuad hL
  have hq : 1 ≤ (L.filter fun b => b.card = 4).card :=
    card_pos.mpr ⟨Q, mem_filter.mpr ⟨hQL, hQ4⟩⟩
  omega

lemma sum_rdeg_eq_two_mul {M : S} {A : Assign} :
    ∑ v : V, rdeg M A v = 2 * (remaining M A).card := by
  calc ∑ v : V, rdeg M A v
      = ∑ v : V, ∑ e ∈ remaining M A, if v ∈ e then 1 else 0 := by
        refine sum_congr rfl fun v _ => ?_
        unfold rdeg PairDegree
        rw [← sum_filter, card_eq_sum_ones]
    _ = ∑ e ∈ remaining M A, ∑ v : V, if v ∈ e then 1 else 0 := sum_comm
    _ = ∑ e ∈ remaining M A, e.card := by
        refine sum_congr rfl fun e _ => ?_
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, card_eq_sum_ones]
    _ = ∑ _e ∈ remaining M A, 2 :=
        sum_congr rfl fun e he => pair2 (mem_sdiff.mp he).1
    _ = 2 * (remaining M A).card := by rw [sum_const, smul_eq_mul, mul_comm]

lemma sum_ac_eq_two_mul {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A) :
    ∑ v : V, ac A v = 2 * A.card := by
  calc ∑ v : V, ac A v
      = ∑ v : V, ∑ p ∈ A, if v ∈ p.1 then 1 else 0 := by
        refine sum_congr rfl fun v _ => ?_
        unfold ac ai
        rw [← sum_filter, card_eq_sum_ones]
    _ = ∑ p ∈ A, ∑ v : V, if v ∈ p.1 then 1 else 0 := sum_comm
    _ = ∑ p ∈ A, p.1.card := by
        refine sum_congr rfl fun p _ => ?_
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, card_eq_sum_ones]
    _ = ∑ _p ∈ A, 2 :=
        sum_congr rfl fun p hp => pair2 (hA.1 p hp).1
    _ = 2 * A.card := by rw [sum_const, smul_eq_mul, mul_comm]

lemma triples_card_le_large {L M : S} (hM : QuadCore L M) :
    (Triples M).card ≤ (large L).card := by
  refine card_le_card fun b hb => ?_
  obtain ⟨hbM, hb3⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨QuadCore.subset hM hbM, hb3⟩

lemma recolor_preserve_phi {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    {x w : V} {i j : I}
    (hp : (({x, w} : B), i) ∈ A) (hjx : j ∉ used c A x) (hjw : j ∉ used c A w) :
    let D := insert (({x, w} : B), j) (A.erase (({x, w} : B), i))
    Valid c D ∧ remaining M D = remaining M A ∧
    (∀ v, rdeg M D v = rdeg M A v) ∧ phi M D = phi M A ∧
    i ∉ used c D x ∧
    (∀ y, y ≠ x → y ≠ w → used c D y = used c A y) := by
  intro D
  have hA' : Valid c (A.erase (({x, w} : B), i)) := valid_sub hA (erase_subset _ _)
  have heP : ({x, w} : B) ∈ Pairs M := (hA.1 _ hp).1
  have hfresh : ({x, w} : B) ∉ (A.erase (({x, w} : B), i)).image Prod.fst := fresh_erase hA hp
  have hD : Valid c D := valid_ins hA' heP hfresh fun v hv => by
    rcases (show v = x ∨ v = w by simpa using hv) with h | h
    · rw [h]; exact fun h' => hjx (used_sub (erase_subset _ _) x h')
    · rw [h]; exact fun h' => hjw (used_sub (erase_subset _ _) w h')
  have himg : D.image Prod.fst = A.image Prod.fst := by
    ext e; simp only [D, image_insert, mem_insert, mem_image, mem_erase]
    constructor
    · rintro (rfl | ⟨q, ⟨_, hqA⟩, rfl⟩)
      · exact ⟨(({x, w} : B), i), hp, rfl⟩
      · exact ⟨q, hqA, rfl⟩
    · rintro ⟨q, hqA, rfl⟩
      by_cases hq : q = (({x, w} : B), i)
      · exact Or.inl (by simp [hq])
      · exact Or.inr ⟨q, ⟨hq, hqA⟩, rfl⟩
  have hrem : remaining M D = remaining M A := by simp [remaining, himg]
  have hrdeg : ∀ v, rdeg M D v = rdeg M A v := fun v => by simp [rdeg, hrem]
  have hphi : phi M D = phi M A := by
    unfold phi; exact sum_congr rfl fun v _ => by rw [hrdeg v]
  have hix : i ∉ used c D x := by
    have hi_er : i ∉ used c (A.erase (({x, w} : B), i)) x := erase_free hA hp (by simp)
    have hij : i ≠ j := fun h => hjx (h ▸ mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp, rfl⟩))
    intro h
    rcases mem_union.mp h with h | h
    · exact hi_er (mem_union_left _ h)
    · obtain ⟨q, hqD, hxq, hqi⟩ := mem_pc.mp h
      rcases mem_insert.mp hqD with rfl | hq'
      · exact hij hqi.symm
      · exact hi_er (mem_union_right _ (mem_pc.mpr ⟨q, hq', hxq, hqi⟩))
  have hother : ∀ y, y ≠ x → y ≠ w → used c D y = used c A y := by
    intro y hyx hyw
    ext col
    simp only [used, mem_union, mem_pc, D, mem_insert, mem_erase]
    constructor
    · rintro (ht | ⟨q, rfl | ⟨_, hqA⟩, hyq, hqc⟩)
      · exact Or.inl ht
      · dsimp only at hyq
        rcases Finset.mem_insert.mp hyq with h | h
        · exact absurd h hyx
        · exact absurd (Finset.mem_singleton.mp h) hyw
      · exact Or.inr ⟨q, hqA, hyq, hqc⟩
    · rintro (ht | ⟨q, hqA, hyq, hqc⟩)
      · exact Or.inl ht
      · refine Or.inr ⟨q, Or.inr ⟨fun hq => ?_, hqA⟩, hyq, hqc⟩
        rw [hq] at hyq
        dsimp only at hyq
        rcases Finset.mem_insert.mp hyq with h | h
        · exact absurd h hyx
        · exact absurd (Finset.mem_singleton.mp h) hyw
  exact ⟨hD, hrem, hrdeg, hphi, hix, hother⟩

lemma recolor_target_rdeg_ge {M : S} {c : Paint M 7} {A : Assign}
    (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x w y z : V} {i j : I}
    (hpw : (({x, w} : B), i) ∈ A) (hjx : j ∉ used c A x) (hjw : j ∉ used c A w)
    (hxy : ({x, y} : B) ∈ remaining M A) (hpyz : (({y, z} : B), i) ∈ A) :
    rdeg M A x ≤ rdeg M A z + 1 := by
  have hyx : y ≠ x := (mem_pair_ne (mem_sdiff.mp hxy).1).symm
  have hyw : y ≠ w := by
    intro h
    have hpyw : (({x, y} : B), i) ∈ A := h ▸ hpw
    exact (mem_sdiff.mp hxy).2 (mem_image.mpr ⟨_, hpyw, rfl⟩)
  have hzx : z ≠ x := by
    intro h
    have hpyz' : (({y, x} : B), i) ∈ A := h ▸ hpyz
    exact (mem_sdiff.mp hxy).2 (mem_image.mpr ⟨_, hpyz', Finset.pair_comm y x⟩)
  let D := insert (({x, w} : B), j) (A.erase (({x, w} : B), i))
  obtain ⟨hD, hrem, hrdeg, hphi, hix, _⟩ := recolor_preserve_phi hA hpw hjx hjw
  have hDmin : ∀ F, Valid c F → phi M D ≤ phi M F := fun F hF => hphi.symm ▸ hmin F hF
  have hxyD : ({x, y} : B) ∈ remaining M D := hrem ▸ hxy
  have hpyzD : (({y, z} : B), i) ∈ D := by
    apply mem_insert_of_mem
    refine mem_erase.mpr ⟨fun he => ?_, hpyz⟩
    have hfst : ({y, z} : B) = ({x, w} : B) := congrArg Prod.fst he
    have hy_in : y ∈ ({x, w} : B) := hfst ▸ (by simp : y ∈ ({y, z} : B))
    rcases (show y = x ∨ y = w by simpa using hy_in) with rfl | rfl
    · exact hyx rfl
    · exact hyw rfl
  obtain ⟨_, hle⟩ := swap_rdeg_ge hD hDmin hxyD hpyzD hix
  rw [hrdeg x, hrdeg z] at hle
  exact hle

private lemma p_endpoint_in_W_of_rdeg6 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6)
    {c : Paint M 7} (hc : Proper c)
    (hr6 : ∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) → ∀ v, rdeg M D v ≤ 6)
    (hno63 : ∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 3 → False)
    (hno62 : ∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 2 → False)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hrx : rdeg M A x = 6) (hux : (used c A x).card ≤ 3)
    {p : Entry} (hpA : p ∈ A) (hip : p.2 ∉ used c A x)
    (hne : (p.1 ∩ nb (remaining M A) x).Nonempty) :
    ∃ y ∈ nb (remaining M A) x, ∃ z ∈ (univ : B) \ insert x (nb (remaining M A) x),
      p.1 = {y, z} ∧ 5 ≤ rdeg M A z ∧ 6 ≤ pd M z ∧ 1 ≤ ac A z ∧ ac A z ≤ 2 := by
  set Y := nb (remaining M A) x
  obtain ⟨y, hyp⟩ := hne
  obtain ⟨hye, hyY⟩ := mem_inter.mp hyp
  obtain ⟨z, hyz, he⟩ := ends (pair2 (hA.1 p hpA).1) hye
  have hp' : (({y, z} : B), p.2) ∈ A := by simpa [← he] using hpA
  obtain ⟨hxz, hrz⟩ := swap_rdeg_ge hA hmin (mem_nb.mp hyY) hp' hip
  have hrz5 : 5 ≤ rdeg M A z := by omega
  have hrz6 : rdeg M A z ≤ 6 := hr6 A hA hmin z
  have haz_pos : 1 ≤ ac A z := card_pos.mpr ⟨p, mem_filter.mpr ⟨hpA, by simp [he]⟩⟩
  have hspz := residual_split hA z
  have hpdz_le7 : pd M z ≤ 7 := pd_le_seven_of_swap6 hM hr6 hno63 hno62 hA hmin hrx hrz5 (mem_nb.mp hyY) hp' hip
  have haz_le2 : ac A z ≤ 2 := by omega
  have hzY : z ∉ Y := by
    intro hz
    have hp'' : (({z, y} : B), p.2) ∈ A := by rw [Finset.pair_comm]; exact hp'
    obtain ⟨_, hry⟩ := swap_rdeg_ge hA hmin (mem_nb.mp hz) hp'' hip
    have hpdy_le7 : pd M y ≤ 7 := pd_le_seven_of_swap6 hM hr6 hno63 hno62 hA hmin hrx (by omega) (mem_nb.mp hz) hp'' hip
    have huy := used_card_le_four_of_pd_le_eight hM hc hA (by omega : pd M y ≤ 8) (by omega)
    have huz := used_card_le_four_of_pd_le_eight hM hc hA (by omega : pd M z ≤ 8) hrz5
    have hrec := recolor_used_univ hA hmin (mem_nb.mp hyY) hp' hip
    have hfx_y : (univ : Finset I) \ used c A x ⊆ used c A y := by
      intro i hi
      have hun := no_add hA hmin (mem_nb.mp hyY)
      have hmem : i ∈ used c A x ∪ used c A y := by rw [hun]; exact mem_univ i
      exact (mem_union.mp hmem).resolve_left (mem_sdiff.mp hi).2
    have hfx_z : (univ : Finset I) \ used c A x ⊆ used c A z := by
      intro i hi
      have hun := no_add hA hmin (mem_nb.mp hz)
      have hmem : i ∈ used c A x ∪ used c A z := by rw [hun]; exact mem_univ i
      exact (mem_union.mp hmem).resolve_left (mem_sdiff.mp hi).2
    have hinter : (univ : Finset I) \ used c A x ⊆ used c A y ∩ used c A z :=
      subset_inter hfx_y hfx_z
    have hci := card_le_card hinter
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at hci
    have hcu := card_union_add_card_inter (used c A y) (used c A z)
    rw [hrec, card_univ, Fintype.card_fin] at hcu
    omega
  exact ⟨y, hyY, z, mem_sdiff.mpr ⟨mem_univ _, by simp [hxz.symm, hzY]⟩,
    he, hrz5, by omega, haz_pos, by omega⟩

private lemma z_edge_common_color {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6)
    {c : Paint M 7} (hc : Proper c)
    (hr6 : ∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) → ∀ v, rdeg M D v ≤ 6)
    (hno63 : ∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 3 → False)
    (hno62 : ∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 2 → False)
    {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x y₁ y₂ z₁ z₂ : V} {c₁ c₂ : I}
    (hrx : rdeg M A x = 6) (hrz₁ : 5 ≤ rdeg M A z₁) (hrz₂ : 5 ≤ rdeg M A z₂)
    (hy₁ : ({x, y₁} : B) ∈ remaining M A) (hy₂ : ({x, y₂} : B) ∈ remaining M A)
    (hp₁ : (({y₁, z₁} : B), c₁) ∈ A) (hp₂ : (({y₂, z₂} : B), c₂) ∈ A)
    (hc₁ : c₁ ∉ used c A x) (hc₂ : c₂ ∉ used c A x)
    (hzz : ({z₁, z₂} : B) ∈ remaining M A) :
    c₁ = c₂ ∧ (used c A z₁).card = 4 ∧ (used c A z₂).card = 4 ∧
    used c A z₁ ∩ used c A z₂ = {c₁} ∧ ac A z₁ = 2 ∧ ac A z₂ = 2 ∧
    td M z₁ = 2 ∧ td M z₂ = 2 := by
  have hz₁z₂ := mem_pair_ne (mem_sdiff.mp hzz).1
  have hxz₁ : x ≠ z₁ := fun h => hc₁ (mem_union_right _ (mem_pc.mpr ⟨_, hp₁, by simp [h], rfl⟩))
  have hxz₂ : x ≠ z₂ := fun h => hc₂ (mem_union_right _ (mem_pc.mpr ⟨_, hp₂, by simp [h], rfl⟩))
  have hnx : x ∉ ({z₁, z₂} : B) := by simp [hxz₁, hxz₂]
  have hsp₁ := residual_split hA z₁; have hsp₂ := residual_split hA z₂
  have hd₁ : pd M z₁ ≤ 7 := pd_le_seven_of_swap6 hM hr6 hno63 hno62 hA hmin hrx hrz₁ hy₁ hp₁ hc₁
  have hd₂ : pd M z₂ ≤ 7 := pd_le_seven_of_swap6 hM hr6 hno63 hno62 hA hmin hrx hrz₂ hy₂ hp₂ hc₂
  have hu₁ := used_card_le_four_of_pd_le_eight hM hc hA (by omega : pd M z₁ ≤ 8) hrz₁
  have hu₂ := used_card_le_four_of_pd_le_eight hM hc hA (by omega : pd M z₂ ≤ 8) hrz₂
  have ha₁_pos : 1 ≤ ac A z₁ := card_pos.mpr ⟨_, mem_filter.mpr ⟨hp₁, by simp⟩⟩
  have ha₂_pos : 1 ≤ ac A z₂ := card_pos.mpr ⟨_, mem_filter.mpr ⟨hp₂, by simp⟩⟩
  have hun : used c A z₁ ∪ used c A z₂ = univ := no_add hA hmin hzz
  have hc₁_mem : c₁ ∈ used c A z₁ := mem_union_right _ (mem_pc.mpr ⟨_, hp₁, by simp, rfl⟩)
  have hc₂_mem : c₂ ∈ used c A z₂ := mem_union_right _ (mem_pc.mpr ⟨_, hp₂, by simp, rfl⟩)
  have hsum_ge : 7 ≤ (used c A z₁).card + (used c A z₂).card := by
    have h := card_union_le (used c A z₁) (used c A z₂)
    rw [hun, card_univ, Fintype.card_fin] at h; exact h
  have hstep (u v y : V) (col : I)
      (hru : 5 ≤ rdeg M A u) (hrv : 5 ≤ rdeg M A v)
      (hpdu : pd M u ≤ 7) (hpdv : pd M v ≤ 7)
      (hxu : x ≠ u) (hxv : x ≠ v) (huv : u ≠ v)
      (hy : ({x, y} : B) ∈ remaining M A) (hp : (({y, u} : B), col) ∈ A)
      (hcol : col ∉ used c A x) (huvE : ({u, v} : B) ∈ remaining M A) :
      rdeg M A u = 5 →
      (used c A u).card = 4 ∧ (used c A v).card = 4 ∧ used c A u ∩ used c A v = {col} := by
    intro hru5
    let D := insert (({x, y} : B), col) (A.erase (({y, u} : B), col))
    obtain ⟨hD, hphi, _, _, _, husedu, husedw, hkeep⟩ :=
      swap_tie_of_rdeg6_5 hA hrx hru5 hy hp hcol
    change Valid c D at hD
    change phi M D = phi M A at hphi
    change used c D u = (used c A u).erase col at husedu
    change ∀ w, w ≠ x → w ≠ u → used c D w = used c A w at husedw
    change ∀ e ∈ remaining M A, x ∉ e → e ∈ remaining M D at hkeep
    have hminD : ∀ E, Valid c E → phi M D ≤ phi M E := fun E hE => hphi.symm ▸ hmin E hE
    have hnx' : x ∉ ({u, v} : B) := by simp [hxu, hxv]
    have hunD := no_add hD hminD (hkeep _ huvE hnx')
    rw [husedu, husedw v hxv.symm huv.symm] at hunD
    have hcol_u : col ∈ used c A u := mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp, rfl⟩)
    have hcu := used_card_le_four_of_pd_le_eight hM hc hA (by omega : pd M u ≤ 8) hru
    have hcv := used_card_le_four_of_pd_le_eight hM hc hA (by omega : pd M v ≤ 8) hrv
    have her : ((used c A u).erase col).card + 1 = (used c A u).card :=
      card_erase_add_one hcol_u
    have hci := card_union_add_card_inter ((used c A u).erase col) (used c A v)
    rw [hunD, card_univ, Fintype.card_fin] at hci
    have h4u : (used c A u).card = 4 := by omega
    have h4v : (used c A v).card = 4 := by omega
    have hdisj : (used c A u).erase col ∩ used c A v = ∅ := card_eq_zero.mp (by omega)
    have hcol_v : col ∈ used c A v := by
      have hmem : col ∈ (used c A u).erase col ∪ used c A v := by rw [hunD]; exact mem_univ col
      exact (mem_union.mp hmem).resolve_left (notMem_erase col _)
    have heq : used c A u ∩ used c A v = {col} := by
      ext j
      simp only [mem_inter, mem_singleton]
      constructor
      · rintro ⟨hju, hjv⟩
        by_contra hne
        exact notMem_empty j (hdisj ▸ mem_inter.mpr ⟨mem_erase.mpr ⟨hne, hju⟩, hjv⟩)
      · rintro rfl; exact ⟨hcol_u, hcol_v⟩
    exact ⟨h4u, h4v, heq⟩
  have hrz₁5 : rdeg M A z₁ = 5 := by
    by_contra hne
    have hrz₁6 : rdeg M A z₁ = 6 := by omega
    have ha₁ : ac A z₁ = 1 := by omega
    have hbv₁ := d_bound hM z₁
    have h3 : (used c A z₁).card ≤ 3 := by rw [used_card hc hA]; omega
    have hrz₂5 : rdeg M A z₂ = 5 := by
      by_contra hne2
      have ha₂ : ac A z₂ = 1 := by omega
      have hbv₂ := d_bound hM z₂
      have h32 : (used c A z₂).card ≤ 3 := by rw [used_card hc hA]; omega
      omega
    have h := hstep z₂ z₁ y₂ c₂ hrz₂ hrz₁ hd₂ hd₁ hxz₂ hxz₁ hz₁z₂.symm hy₂ hp₂ hc₂
      (by rw [Finset.pair_comm]; exact hzz) hrz₂5
    omega
  obtain ⟨h4₁, h4₂, hint₁⟩ := hstep z₁ z₂ y₁ c₁ hrz₁ hrz₂ hd₁ hd₂ hxz₁ hxz₂ hz₁z₂ hy₁ hp₁ hc₁ hzz hrz₁5
  have hrz₂5 : rdeg M A z₂ = 5 := by
    by_contra hne
    have hbv₂ := d_bound hM z₂
    rw [used_card hc hA] at h4₂
    omega
  obtain ⟨_, _, hint₂⟩ := hstep z₂ z₁ y₂ c₂ hrz₂ hrz₁ hd₂ hd₁ hxz₂ hxz₁ hz₁z₂.symm hy₂ hp₂ hc₂
    (by rw [Finset.pair_comm]; exact hzz) hrz₂5
  rw [inter_comm] at hint₂
  have hc_eq : c₁ = c₂ := singleton_injective (hint₁.symm.trans hint₂)
  have hbv₁ := d_bound hM z₁; have hbv₂ := d_bound hM z₂
  rw [used_card hc hA] at h4₁ h4₂
  exact ⟨hc_eq, by rw [used_card hc hA]; omega, by rw [used_card hc hA]; omega,
    hint₁, by omega, by omega, by omega, by omega⟩

lemma lin_disj_pair_triple {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {T : ↑(Triples M)} {u v : V} (huv : u ≠ v) (hu : u ∈ T.1) (hv : v ∈ T.1) :
    ({u, v} : B) ∉ Pairs M := by
  intro hp
  have hT3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2
  have hne : ({u, v} : B) ≠ T.1 := by
    intro h; rw [← h, card_pair huv] at hT3; omega
  have hlin := QuadFrame.linear hL ({u, v} : B) (QuadCore.subset hM (mem_filter.mp hp).1)
    T.1 (QuadCore.subset hM (mem_filter.mp T.2).1) hne
  have hsub : ({u, v} : B) ⊆ ({u, v} : B) ∩ T.1 := by
    intro w hw; simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact mem_inter.mpr ⟨by simp, by assumption⟩
  have hc := card_le_card hsub
  rw [card_pair huv] at hc
  omega

lemma sdiff_union_sdiff_eq_sdiff_inter {α : Type*} [DecidableEq α] [Fintype α]
    (s t : Finset α) :
    ((univ : Finset α) \ s) ∪ ((univ : Finset α) \ t) = (univ : Finset α) \ (t ∩ s) := by
  ext i; simp only [mem_union, mem_sdiff, mem_univ, true_and, mem_inter]
  constructor
  · rintro (h | h) ⟨h1, h2⟩
    · exact h h2
    · exact h h1
  · intro h
    by_cases hs : i ∈ s
    · exact Or.inr (fun ht => h ⟨ht, hs⟩)
    · exact Or.inl hs

set_option maxHeartbeats 800000 in
private lemma step3_no_rdeg6_td2 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6)
    {c : Paint M 7} (hc : Proper c)
    (hbal : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c')
    (hr6 : ∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) → ∀ v, rdeg M D v ≤ 6)
    (hno63 : ∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 3 → False)
    (hno62 : ∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 2 → False)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hrx : rdeg M A x = 6) (hax1 : ac A x = 1) (htx2 : td M x = 2) : False := by
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun _ he => pair2 (mem_sdiff.mp he).1
  have hspx := residual_split hA x
  have hdx7 : pd M x = 7 := by omega
  have hqdx0 : (M.filter fun b => b.card = 4 ∧ x ∈ b).card = 0 := by
    have hq := d_bound_quad hM x; omega
  have hux3 : (used c A x).card = 3 := by rw [used_card hc hA, htx2, hax1]
  have hti2 : (ti (M := M) x).card = 2 := by rw [ti_card, htx2]
  obtain ⟨T₁, T₂, hT12, htiEq⟩ := card_eq_two.mp hti2
  have hT1m : T₁ ∈ ti (M := M) x := htiEq ▸ mem_insert_self T₁ {T₂}
  have hT2m : T₂ ∈ ti (M := M) x := htiEq ▸ mem_insert_of_mem (mem_singleton_self T₂)
  have hT1x : x ∈ T₁.1 := (mem_filter.mp hT1m).2
  have hT2x : x ∈ T₂.1 := (mem_filter.mp hT2m).2
  have hTcard3 (T : ↑(Triples M)) (hxT : x ∈ T.1) : T.1.card = 3 := by
    have h3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2
    have h4 : T.1.card ≤ 4 := QuadFrame.maxSize hL T.1 (QuadCore.subset hM (mem_filter.mp T.2).1)
    have hne4 : T.1.card ≠ 4 := by
      intro h4'
      have hpos : 0 < (M.filter fun b => b.card = 4 ∧ x ∈ b).card :=
        card_pos.mpr ⟨T.1, mem_filter.mpr ⟨(mem_filter.mp T.2).1, h4', hxT⟩⟩
      omega
    omega
  have hT1c : T₁.1.card = 3 := hTcard3 T₁ hT1x
  have hT2c : T₂.1.card = 3 := hTcard3 T₂ hT2x
  have hcT12 : c T₁ ≠ c T₂ := hc T₁ T₂ hT12 ⟨x, mem_inter.mpr ⟨hT1x, hT2x⟩⟩
  have hai1 : (ai A x).card = 1 := hax1
  obtain ⟨p₀, hp₀eq⟩ := card_eq_one.mp hai1
  have hp₀m : p₀ ∈ ai A x := hp₀eq ▸ mem_singleton_self p₀
  have hp₀A : p₀ ∈ A := (mem_filter.mp hp₀m).1
  have hxp₀ : x ∈ p₀.1 := (mem_filter.mp hp₀m).2
  obtain ⟨w₀, hw₀x, hp₀1⟩ := ends (pair2 (hA.1 p₀ hp₀A).1) hxp₀
  have hp₀A' : (({x, w₀} : B), p₀.2) ∈ A := by simpa [← hp₀1] using hp₀A
  set i₁ := c T₁; set i₂ := c T₂; set i₃ := p₀.2
  have hi3_ne1 : i₃ ≠ i₁ := by
    intro h; exact disjoint_left.mp ((hA.1 p₀ hp₀A).2 T₁ h.symm) hT1x hxp₀
  have hi3_ne2 : i₃ ≠ i₂ := by
    intro h; exact disjoint_left.mp ((hA.1 p₀ hp₀A).2 T₂ h.symm) hT2x hxp₀
  have husedx_eq : used c A x = {i₁, i₂, i₃} := by
    ext j; simp only [used, mem_union, mem_tc, mem_pc, mem_insert, mem_singleton]
    constructor
    · rintro (⟨T, hxT, rfl⟩ | ⟨q, hqA, hxq, rfl⟩)
      · have hTmem : T ∈ ({T₁, T₂} : Finset ↑(Triples M)) := htiEq ▸ mem_filter.mpr ⟨mem_attach _ _, hxT⟩
        rcases (show T = T₁ ∨ T = T₂ by simpa using hTmem) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · have hqmem : q ∈ ({p₀} : Assign) := hp₀eq ▸ mem_filter.mpr ⟨hqA, hxq⟩
        rw [show q = p₀ by simpa using hqmem]; exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact Or.inl ⟨T₁, hT1x, rfl⟩
      · exact Or.inl ⟨T₂, hT2x, rfl⟩
      · exact Or.inr ⟨p₀, hp₀A, hxp₀, rfl⟩
  let E := remaining M A
  let Y := nb E x
  let W := (univ : B) \ insert x Y
  let R := (Triples M).attach.filter (fun b => c b ∉ used c A x)
  let P := A.filter (fun p => p.2 ∉ used c A x ∧ (p.1 ∩ Y).Nonempty)
  have hY : Y.card = 6 := by
    change (nb E x).card = 6; rw [nb_card hrem2]; exact hrx
  have hxY : x ∉ Y := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  have hW : W.card = 5 := by
    change ((univ : B) \ insert x Y).card = 5
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_insert_of_notMem hxY, hY]
  have hxW : x ∉ W := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
  have hfull (y : V) (hy : y ∈ Y) : used c A x ∪ used c A y = univ :=
    no_add hA hmin (mem_nb.mp hy)
  -- R.card ≤ 8 via pigeonhole_triple_not_size3 + csz_pos_of_no6
  have hR_le8 : R.card ≤ 8 := by
    have hsumR : R.card = ∑ j ∈ (univ : Finset I) \ used c A x, csz c j := by
      rw [show R = ((univ : Finset I) \ used c A x).biUnion (cblk c) from by
        ext b; simp [R, cblk]]
      rw [card_biUnion (fun a _ b _ hab => by
        change Disjoint (cblk c a) (cblk c b)
        rw [disjoint_left]; intro T hTa hTb
        exact hab ((mem_filter.mp hTa).2.symm.trans (mem_filter.mp hTb).2))]
      rfl
    by_cases h1 : csz c i₁ = 1
    · have hle : ∀ j ∈ (univ : Finset I) \ used c A x, csz c j ≤ 2 := by
        intro j hj
        have hjx : j ∉ tc c x := fun h => (mem_sdiff.mp hj).2 (mem_union_left _ h)
        exact pigeonhole_triple_not_size3 hc hbal hT1x hT1c h1 hjx
      calc R.card = ∑ j ∈ (univ : Finset I) \ used c A x, csz c j := hsumR
        _ ≤ ∑ _j ∈ (univ : Finset I) \ used c A x, 2 := sum_le_sum hle
        _ = ((univ : Finset I) \ used c A x).card * 2 := by simp
        _ = 8 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hux3]
    · by_cases h2 : csz c i₂ = 1
      · have hle : ∀ j ∈ (univ : Finset I) \ used c A x, csz c j ≤ 2 := by
          intro j hj
          have hjx : j ∉ tc c x := fun h => (mem_sdiff.mp hj).2 (mem_union_left _ h)
          exact pigeonhole_triple_not_size3 hc hbal hT2x hT2c h2 hjx
        calc R.card = ∑ j ∈ (univ : Finset I) \ used c A x, csz c j := hsumR
          _ ≤ ∑ _j ∈ (univ : Finset I) \ used c A x, 2 := sum_le_sum hle
          _ = ((univ : Finset I) \ used c A x).card * 2 := by simp
          _ = 8 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hux3]
      · have hp1 := csz_pos_of_no6 hc hno6 i₁
        have hp2 := csz_pos_of_no6 hc hno6 i₂
        have hp3 := csz_pos_of_no6 hc hno6 i₃
        have htot : (Triples M).card = ∑ j : I, csz c j := by
          rw [← card_attach]
          have hun : (Triples M).attach = (univ : Finset I).biUnion (cblk c) := by
            ext b; simp [cblk]
          rw [hun, card_biUnion (fun a _ b _ hab => by
            change Disjoint (cblk c a) (cblk c b)
            rw [disjoint_left]; intro T hTa hTb
            exact hab ((mem_filter.mp hTa).2.symm.trans (mem_filter.mp hTb).2))]
          rfl
        have hsplit : ∑ j : I, csz c j =
            ∑ j ∈ used c A x, csz c j + ∑ j ∈ (univ : Finset I) \ used c A x, csz c j := by
          rw [← sum_sdiff (subset_univ (used c A x))]; ring
        have hu_sum : ∑ j ∈ used c A x, csz c j = csz c i₁ + csz c i₂ + csz c i₃ := by
          rw [husedx_eq, sum_insert (by simp [hcT12, hi3_ne1.symm]),
            sum_insert (by simp [hi3_ne2.symm]), sum_singleton]; ring
        have hlc := large_count hL hM
        omega
  -- Decompose W = {u₁, u₂, v₁, v₂, w₀}
  obtain ⟨u₁, u₂, hu12, hT1er⟩ := card_eq_two.mp (show (T₁.1.erase x).card = 2 by
    rw [card_erase_of_mem hT1x, hT1c])
  obtain ⟨v₁, v₂, hv12, hT2er⟩ := card_eq_two.mp (show (T₂.1.erase x).card = 2 by
    rw [card_erase_of_mem hT2x, hT2c])
  have hT1eq : T₁.1 = {x, u₁, u₂} := by
    rw [← insert_erase hT1x, hT1er]
  have hT2eq : T₂.1 = {x, v₁, v₂} := by
    rw [← insert_erase hT2x, hT2er]
  have hu1x : u₁ ≠ x := (mem_erase.mp (hT1er ▸ mem_insert_self u₁ {u₂})).1
  have hu2x : u₂ ≠ x := (mem_erase.mp (hT1er ▸ mem_insert_of_mem (mem_singleton_self u₂))).1
  have hv1x : v₁ ≠ x := (mem_erase.mp (hT2er ▸ mem_insert_self v₁ {v₂})).1
  have hv2x : v₂ ≠ x := (mem_erase.mp (hT2er ▸ mem_insert_of_mem (mem_singleton_self v₂))).1
  have hT12_inter : (T₁.1.erase x) ∩ (T₂.1.erase x) = ∅ := by
    ext w; simp only [mem_inter, mem_erase, notMem_empty, iff_false]
    rintro ⟨⟨hwx, hw1⟩, ⟨_, hw2⟩⟩
    have hlin := QuadFrame.linear hL T₁.1 (QuadCore.subset hM (mem_filter.mp T₁.2).1)
      T₂.1 (QuadCore.subset hM (mem_filter.mp T₂.2).1) (fun e => hT12 (Subtype.ext e))
    have hsub : ({x, w} : B) ⊆ T₁.1 ∩ T₂.1 := by
      intro a ha; rcases (show a = x ∨ a = w by simpa using ha) with rfl | rfl
      · exact mem_inter.mpr ⟨hT1x, hT2x⟩
      · exact mem_inter.mpr ⟨hw1, hw2⟩
    have hc := card_le_card hsub; rw [card_pair hwx.symm] at hc; omega
  have hw0_not_T1 : w₀ ∉ T₁.1 := fun hw =>
    lin_disj_pair_triple hL hM hw₀x.symm hT1x hw (hp₀1 ▸ (hA.1 p₀ hp₀A).1)
  have hw0_not_T2 : w₀ ∉ T₂.1 := fun hw =>
    lin_disj_pair_triple hL hM hw₀x.symm hT2x hw (hp₀1 ▸ (hA.1 p₀ hp₀A).1)
  have hu1W : u₁ ∈ W := mem_sdiff.mpr ⟨mem_univ _, by
    simp only [mem_insert, hu1x, false_or]
    intro h; exact lin_disj_pair_triple hL hM hu1x.symm hT1x (by simp [hT1eq]) (mem_sdiff.mp (mem_nb.mp h)).1⟩
  have hu2W : u₂ ∈ W := mem_sdiff.mpr ⟨mem_univ _, by
    simp only [mem_insert, hu2x, false_or]
    intro h; exact lin_disj_pair_triple hL hM hu2x.symm hT1x (by simp [hT1eq]) (mem_sdiff.mp (mem_nb.mp h)).1⟩
  have hv1W : v₁ ∈ W := mem_sdiff.mpr ⟨mem_univ _, by
    simp only [mem_insert, hv1x, false_or]
    intro h; exact lin_disj_pair_triple hL hM hv1x.symm hT2x (by simp [hT2eq]) (mem_sdiff.mp (mem_nb.mp h)).1⟩
  have hv2W : v₂ ∈ W := mem_sdiff.mpr ⟨mem_univ _, by
    simp only [mem_insert, hv2x, false_or]
    intro h; exact lin_disj_pair_triple hL hM hv2x.symm hT2x (by simp [hT2eq]) (mem_sdiff.mp (mem_nb.mp h)).1⟩
  have hw0W : w₀ ∈ W := mem_sdiff.mpr ⟨mem_univ _, by
    simp only [mem_insert, hw₀x, false_or]
    intro h; exact (mem_sdiff.mp (mem_nb.mp h)).2 (mem_image.mpr ⟨_, hp₀A', rfl⟩)⟩
  have hWeq : W = {u₁, u₂, v₁, v₂, w₀} := by
    have hsub : ({u₁, u₂, v₁, v₂, w₀} : B) ⊆ W := by
      intro z hz; rcases (show z = u₁ ∨ z = u₂ ∨ z = v₁ ∨ z = v₂ ∨ z = w₀ by simpa using hz) with
        rfl | rfl | rfl | rfl | rfl <;> assumption
    have hdisj (a : V) (ha1 : a ∈ ({u₁, u₂} : B)) (ha2 : a ∈ ({v₁, v₂} : B)) : False :=
      notMem_empty a (hT12_inter ▸ mem_inter.mpr ⟨hT1er ▸ ha1, hT2er ▸ ha2⟩)
    have hcard5 : ({u₁, u₂, v₁, v₂, w₀} : B).card = 5 := by
      have hu1v1 : u₁ ≠ v₁ := fun e => hdisj u₁ (by simp) (by simp [e])
      have hu1v2 : u₁ ≠ v₂ := fun e => hdisj u₁ (by simp) (by simp [e])
      have hu2v1 : u₂ ≠ v₁ := fun e => hdisj u₂ (by simp) (by simp [e])
      have hu2v2 : u₂ ≠ v₂ := fun e => hdisj u₂ (by simp) (by simp [e])
      have hu1w : u₁ ≠ w₀ := fun e => hw0_not_T1 (by simp [hT1eq, ← e])
      have hu2w : u₂ ≠ w₀ := fun e => hw0_not_T1 (by simp [hT1eq, ← e])
      have hv1w : v₁ ≠ w₀ := fun e => hw0_not_T2 (by simp [hT2eq, ← e])
      have hv2w : v₂ ≠ w₀ := fun e => hw0_not_T2 (by simp [hT2eq, ← e])
      simp [card_insert_of_notMem, hu12, hv12, hu1v1, hu1v2, hu2v1, hu2v2, hu1w, hu2w, hv1w, hv2w]
    exact (eq_of_subset_of_card_le hsub (by rw [hW, hcard5])).symm
  -- P structure and |P| ≥ 5
  have hblock (p : Entry) (hp : p ∈ P) :
      ∃ y ∈ Y, ∃ z ∈ W, p.1 = {y, z} ∧ 5 ≤ rdeg M A z ∧ 6 ≤ pd M z ∧ 1 ≤ ac A z ∧ ac A z ≤ 2 := by
    obtain ⟨hpA, hip, hne⟩ := mem_filter.mp hp
    exact p_endpoint_in_W_of_rdeg6 hL hM hno6 hc hr6 hno63 hno62 hA hmin hrx (by omega) hpA hip hne
  have hsumP : (∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ Y).card) = P.card := by
    calc
      _ = ∑ p ∈ A.filter (fun p => p.2 ∉ used c A x),
          (if (p.1 ∩ Y).Nonempty then (p.1 ∩ Y).card else 0) := by
        refine sum_congr rfl fun p _ => ?_
        split_ifs with hp
        · rfl
        · rw [not_nonempty_iff_eq_empty.mp hp, card_empty]
      _ = ∑ p ∈ P, (p.1 ∩ Y).card := by rw [← sum_filter, filter_filter]
      _ = P.card := by
        calc _ = ∑ _p ∈ P, 1 := by
              refine sum_congr rfl fun p hp => ?_
              obtain ⟨y, hy, z, hz, he, _⟩ := hblock p hp
              have hzY : z ∉ Y := fun h => (mem_sdiff.mp hz).2 (mem_insert_of_mem h)
              have eq : p.1 ∩ Y = {y} := by ext w; simp [he, hy, hzY]
              rw [eq, card_singleton]
          _ = P.card := by simp
  have hP_ge5 : 5 ≤ P.card := by
    have hmass := used_cover_mass_R hL hM x Y (by omega) hfull
    rw [hsumP, hux3, hY, show Nat.choose 6 2 = 15 by decide] at hmass
    change 48 ≤ 15 + 3 * R.card + 2 * P.card at hmass
    omega
  -- Z, pz, Z₂ setup
  let Z := P.biUnion (fun p => p.1 \ Y)
  let pz (z : V) : Assign := P.filter (fun p => z ∈ p.1)
  have hzW : Z ⊆ W := by
    intro z hz
    obtain ⟨p, hp, hzp⟩ := mem_biUnion.mp hz
    obtain ⟨y, hy, w, hw, he, _⟩ := hblock p hp
    have hzw : z = w := by
      have h1 := (mem_sdiff.mp hzp).1; rw [he] at h1
      exact (show z = y ∨ z = w by simpa using h1).resolve_left (fun e => (mem_sdiff.mp hzp).2 (e ▸ hy))
    exact hzw ▸ hw
  have hzY {z : V} (hz : z ∈ Z) : z ∉ Y := fun h => (mem_sdiff.mp (hzW hz)).2 (mem_insert_of_mem h)
  have hpz_mem {p : Entry} (hp : p ∈ P) : ∃! z ∈ Z, z ∈ p.1 := by
    obtain ⟨y, hy, z, hz, he, _⟩ := hblock p hp
    have hzY' : z ∉ Y := fun h => (mem_sdiff.mp hz).2 (mem_insert_of_mem h)
    have hzZ : z ∈ Z := mem_biUnion.mpr ⟨p, hp, mem_sdiff.mpr ⟨by simp [he], hzY'⟩⟩
    refine ⟨z, ⟨hzZ, by simp [he]⟩, fun w ⟨hwZ, hwp⟩ => ?_⟩
    rw [he] at hwp
    exact (show w = y ∨ w = z by simpa using hwp).resolve_left (fun e => hzY hwZ (e ▸ hy))
  have hpz_card_bounds (z : V) (hz : z ∈ Z) :
      1 ≤ (pz z).card ∧ (pz z).card ≤ ac A z ∧ ac A z ≤ 2 ∧ 5 ≤ rdeg M A z ∧ 6 ≤ pd M z := by
    obtain ⟨p, hp, hzp⟩ := mem_biUnion.mp hz
    obtain ⟨y, hy, w, hw, he, hrw, hdw, _, haw2⟩ := hblock p hp
    have hzw : z = w := by
      have h1 := (mem_sdiff.mp hzp).1; rw [he] at h1
      exact (show z = y ∨ z = w by simpa using h1).resolve_left (fun e => (mem_sdiff.mp hzp).2 (e ▸ hy))
    subst hzw
    have hpos : 1 ≤ (pz z).card := card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, by simp [he]⟩⟩
    have hsub : pz z ⊆ ai A z := fun q hq =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
    exact ⟨hpos, card_le_card hsub, haw2, hrw, hdw⟩
  have hpz_sum : P.card = ∑ z ∈ Z, (pz z).card := by
    have hun : P = Z.biUnion pz := by
      ext p; simp only [mem_biUnion, pz, mem_filter]
      constructor
      · intro hp; obtain ⟨z, ⟨hzZ, hzp⟩, _⟩ := hpz_mem hp; exact ⟨z, hzZ, hp, hzp⟩
      · rintro ⟨_, _, hp, _⟩; exact hp
    rw [hun, card_biUnion (fun a ha b hb hab => by
      change Disjoint (pz a) (pz b); rw [disjoint_left]; intro p hpa hpb
      obtain ⟨z, _, huniq⟩ := hpz_mem (mem_filter.mp hpa).1
      exact hab ((huniq a ⟨ha, (mem_filter.mp hpa).2⟩).trans (huniq b ⟨hb, (mem_filter.mp hpb).2⟩).symm))]
  have hkw0 : (pz w₀).card ≤ 1 := by
    by_cases hw : w₀ ∈ Z
    · have hsub : insert (({x, w₀} : B), i₃) (pz w₀) ⊆ ai A w₀ := by
        intro q hq
        rcases mem_insert.mp hq with rfl | hq
        · exact mem_filter.mpr ⟨hp₀A', by simp⟩
        · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
      have hnot : (({x, w₀} : B), i₃) ∉ pz w₀ := fun h =>
        (mem_filter.mp (mem_filter.mp h).1).2.1 (by simp [husedx_eq])
      have hle := card_le_card hsub
      rw [card_insert_of_notMem hnot] at hle
      have := (hpz_card_bounds w₀ hw).2.2.1
      change (pz w₀).card + 1 ≤ ac A w₀ at hle; omega
    · have hemp : pz w₀ = ∅ := by
        ext p; simp only [pz, mem_filter, notMem_empty, iff_false, not_and]
        intro hp hw'
        have hwY : w₀ ∉ Y := fun h => (mem_sdiff.mp hw0W).2 (mem_insert_of_mem h)
        exact hw (mem_biUnion.mpr ⟨p, hp, mem_sdiff.mpr ⟨hw', hwY⟩⟩)
      rw [hemp, card_empty]; omega
  let Z₂ := Z.filter (fun z => (pz z).card = 2)
  have hP_eq_Z : P.card = Z.card + Z₂.card := by
    rw [hpz_sum]
    have hsplit : ∑ z ∈ Z, (pz z).card = ∑ z ∈ Z, (1 + if (pz z).card = 2 then 1 else 0) := by
      refine sum_congr rfl fun z hz => ?_
      have hb := hpz_card_bounds z hz
      split_ifs <;> omega
    rw [hsplit, sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_boole]
    simp [Z₂]
  -- Helper: any p ∈ pz z gives ({x, y} ∈ E, ({y, z}, p.2) ∈ A, p.2 ∉ used x)
  have hpz_info {z : V} {p : Entry} (hz : z ∈ Z) (hp : p ∈ pz z) :
      ∃ y ∈ Y, p.1 = {y, z} ∧ (({y, z} : B), p.2) ∈ A ∧ p.2 ∉ used c A x := by
    obtain ⟨hpP, hzp⟩ := mem_filter.mp hp
    obtain ⟨y, hy, w, hw, he, _⟩ := hblock p hpP
    have hzw : z = w := by
      rw [he] at hzp
      exact (show z = y ∨ z = w by simpa using hzp).resolve_left (fun e => hzY hz (e ▸ hy))
    subst hzw
    exact ⟨y, hy, he, by simpa [← he] using (mem_filter.mp hpP).1, (mem_filter.mp hpP).2.1⟩
  -- Key lemma: NO E-edge between Z₂ and Z
  have hZ2_no_edge {z z' : V} (hz : z ∈ Z₂) (hz' : z' ∈ Z) : ({z, z'} : B) ∉ E := by
    intro hzz
    have hzZ : z ∈ Z := (mem_filter.mp hz).1
    obtain ⟨p₁, p₂, hp12, hpzEq⟩ := card_eq_two.mp (mem_filter.mp hz).2
    have hp₁ : p₁ ∈ pz z := hpzEq ▸ mem_insert_self p₁ {p₂}
    have hp₂ : p₂ ∈ pz z := hpzEq ▸ mem_insert_of_mem (mem_singleton_self p₂)
    obtain ⟨y₁, hy₁, _, hp₁A, hc₁⟩ := hpz_info hzZ hp₁
    obtain ⟨y₂, hy₂, _, hp₂A, hc₂⟩ := hpz_info hzZ hp₂
    obtain ⟨q, hq⟩ := card_pos.mp (hpz_card_bounds z' hz').1
    obtain ⟨yq, hyq, _, hqA, hcq⟩ := hpz_info hz' hq
    have hrz := (hpz_card_bounds z hzZ).2.2.2.1
    have hrz' := (hpz_card_bounds z' hz').2.2.2.1
    have h1 := (z_edge_common_color hL hM hno6 hc hr6 hno63 hno62 hA hmin hrx hrz hrz'
      (mem_nb.mp hy₁) (mem_nb.mp hyq) hp₁A hqA hc₁ hcq hzz).1
    have h2 := (z_edge_common_color hL hM hno6 hc hr6 hno63 hno62 hA hmin hrx hrz hrz'
      (mem_nb.mp hy₂) (mem_nb.mp hyq) hp₂A hqA hc₂ hcq hzz).1
    have hcol : p₁.2 = p₂.2 := h1.trans h2.symm
    have hdisj := (hA.2 p₁ (mem_filter.mp (mem_filter.mp hp₁).1).1
      p₂ (mem_filter.mp (mem_filter.mp hp₂).1).1 hp12).2 hcol
    exact disjoint_left.mp hdisj (mem_filter.mp hp₁).2 (mem_filter.mp hp₂).2
  -- Properties of any z ∈ Z₂: Py z (2 Y-endpoints), all y ∈ (nb E z ∩ Y) ∪ Py z satisfy F(x) ∪ F(z) ⊆ used y
  have hZ2_props {z : V} (hz : z ∈ Z₂) :
      z ≠ w₀ ∧ ac A z = 2 ∧ rdeg M A z = 5 ∧ pd M z = 7 ∧ td M z ≤ 2 ∧
      (M.filter fun b => b.card = 4 ∧ z ∈ b).card = 0 ∧
      (∃ Py : B, Py ⊆ Y ∧ Disjoint Py (nb E z) ∧ Py.card = 2 ∧
        (∀ y ∈ Py, ({y, z} : B) ∈ Pairs M) ∧
        ∀ y ∈ (nb E z ∩ Y) ∪ Py,
          ((univ : Finset I) \ used c A x) ∪ ((univ : Finset I) \ used c A z) ⊆ used c A y) := by
    have hzZ : z ∈ Z := (mem_filter.mp hz).1
    have hcard2 : (pz z).card = 2 := (mem_filter.mp hz).2
    have hzw0 : z ≠ w₀ := fun e => by rw [e] at hcard2; omega
    have hb := hpz_card_bounds z hzZ
    have hrz6 := hr6 A hA hmin z
    have hsp := residual_split hA z
    have hdz := pd_le_nine hM z
    have hbq := d_bound_quad hM z
    have hac2 : ac A z = 2 := by omega
    have hrz5 : rdeg M A z = 5 := by
      by_contra hne
      exact hno62 A hA hmin z (by omega) hac2
    have hpd7 : pd M z = 7 := by omega
    have htd2 : td M z ≤ 2 := by omega
    have hqd0 : (M.filter fun b => b.card = 4 ∧ z ∈ b).card = 0 := by
      by_contra hne
      have hpos : 1 ≤ (M.filter fun b => b.card = 4 ∧ z ∈ b).card := by omega
      have htd1 : 1 ≤ td M z := by
        obtain ⟨b, hb'⟩ := card_pos.mp hpos
        obtain ⟨hbM, hb4, hzb⟩ := mem_filter.mp hb'
        exact card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_filter.mpr ⟨hbM, by omega⟩, hzb⟩⟩
      -- if qd ≥ 1 then td = 1 and qd = 1, wait: 7 + 2*1 + 1 = 10 ≤ 11!
      -- Wait: if z ∈ T₁ or T₂ (which has size 3!), then z ALREADY has 1 size-3 triple!
      have hzT : z ∈ T₁.1 ∨ z ∈ T₂.1 := by
        have hzW' := hzW hzZ; rw [hWeq] at hzW'
        rcases (show z = u₁ ∨ z = u₂ ∨ z = v₁ ∨ z = v₂ ∨ z = w₀ by simpa using hzW') with
          rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (by simp [hT1eq])
        · exact Or.inl (by simp [hT1eq])
        · exact Or.inr (by simp [hT2eq])
        · exact Or.inr (by simp [hT2eq])
        · exact (hzw0 rfl).elim
      have htd2' : 2 ≤ td M z := by
        obtain ⟨Q, hQ⟩ := card_pos.mp hpos
        obtain ⟨hQM, hQ4, hzQ⟩ := mem_filter.mp hQ
        have hQT : Q ∈ (Triples M).filter (fun b => z ∈ b) :=
          mem_filter.mpr ⟨mem_filter.mpr ⟨hQM, by omega⟩, hzQ⟩
        rcases hzT with h1 | h2
        · have hne' : Q ≠ T₁.1 := fun e => by rw [e, hT1c] at hQ4; omega
          have hsub : ({Q, T₁.1} : S) ⊆ (Triples M).filter (fun b => z ∈ b) := by
            intro b hb'; rcases (show b = Q ∨ b = T₁.1 by simpa using hb') with rfl | rfl
            · exact hQT
            · exact mem_filter.mpr ⟨T₁.2, h1⟩
          have hc' := card_le_card hsub; rw [card_pair hne'] at hc'; exact hc'
        · have hne' : Q ≠ T₂.1 := fun e => by rw [e, hT2c] at hQ4; omega
          have hsub : ({Q, T₂.1} : S) ⊆ (Triples M).filter (fun b => z ∈ b) := by
            intro b hb'; rcases (show b = Q ∨ b = T₂.1 by simpa using hb') with rfl | rfl
            · exact hQT
            · exact mem_filter.mpr ⟨T₂.2, h2⟩
          have hc' := card_le_card hsub; rw [card_pair hne'] at hc'; exact hc'
      omega
    obtain ⟨p₁, p₂, hp12, hpzEq⟩ := card_eq_two.mp hcard2
    have hp₁ : p₁ ∈ pz z := hpzEq ▸ mem_insert_self p₁ {p₂}
    have hp₂ : p₂ ∈ pz z := hpzEq ▸ mem_insert_of_mem (mem_singleton_self p₂)
    obtain ⟨y₁, hy₁, he₁, hp₁A, hc₁⟩ := hpz_info hzZ hp₁
    obtain ⟨y₂, hy₂, he₂, hp₂A, hc₂⟩ := hpz_info hzZ hp₂
    have hy12 : y₁ ≠ y₂ := fun e =>
      (hA.2 p₁ (mem_filter.mp (mem_filter.mp hp₁).1).1
        p₂ (mem_filter.mp (mem_filter.mp hp₂).1).1 hp12).1 (by rw [he₁, he₂, e])
    refine ⟨hzw0, hac2, hrz5, hpd7, htd2, hqd0, {y₁, y₂}, ?_, ?_, card_pair hy12, ?_, ?_⟩
    · intro y hy; rcases (show y = y₁ ∨ y = y₂ by simpa using hy) with rfl | rfl <;> assumption
    · rw [disjoint_left]; intro y hy hnb
      have hF := (mem_sdiff.mp (mem_nb.mp hnb)).2
      rcases (show y = y₁ ∨ y = y₂ by simpa using hy) with rfl | rfl
      · exact hF (mem_image.mpr ⟨({y, z}, p₁.2), hp₁A, Finset.pair_comm y z⟩)
      · exact hF (mem_image.mpr ⟨({y, z}, p₂.2), hp₂A, Finset.pair_comm y z⟩)
    · intro y hy; rcases (show y = y₁ ∨ y = y₂ by simpa using hy) with rfl | rfl
      · exact (hA.1 _ hp₁A).1
      · exact (hA.1 _ hp₂A).1
    · intro y hy i hi
      rcases mem_union.mp hy with hyE | hyP
      · obtain ⟨hyEz, hyY⟩ := mem_inter.mp hyE
        rcases mem_union.mp hi with hix | hiz
        · have hun := no_add hA hmin (mem_nb.mp hyY)
          have hm : i ∈ used c A x ∪ used c A y := by rw [hun]; exact mem_univ i
          exact (mem_union.mp hm).resolve_left (mem_sdiff.mp hix).2
        · have hun := no_add hA hmin (mem_nb.mp hyEz)
          have hm : i ∈ used c A z ∪ used c A y := by rw [hun]; exact mem_univ i
          exact (mem_union.mp hm).resolve_left (mem_sdiff.mp hiz).2
      · rcases (show y = y₁ ∨ y = y₂ by simpa using hyP) with rfl | rfl
        · rcases mem_union.mp hi with hix | hiz
          · have hun := no_add hA hmin (mem_nb.mp hy₁)
            have hm : i ∈ used c A x ∪ used c A y := by rw [hun]; exact mem_univ i
            exact (mem_union.mp hm).resolve_left (mem_sdiff.mp hix).2
          · have hun := recolor_used_univ hA hmin (mem_nb.mp hy₁) hp₁A hc₁
            have hm : i ∈ used c A y ∪ used c A z := by rw [hun]; exact mem_univ i
            exact (mem_union.mp hm).resolve_right (mem_sdiff.mp hiz).2
        · rcases mem_union.mp hi with hix | hiz
          · have hun := no_add hA hmin (mem_nb.mp hy₂)
            have hm : i ∈ used c A x ∪ used c A y := by rw [hun]; exact mem_univ i
            exact (mem_union.mp hm).resolve_left (mem_sdiff.mp hix).2
          · have hun := recolor_used_univ hA hmin (mem_nb.mp hy₂) hp₂A hc₂
            have hm : i ∈ used c A y ∪ used c A z := by rw [hun]; exact mem_univ i
            exact (mem_union.mp hm).resolve_right (mem_sdiff.mp hiz).2
  -- Cross-edge identity and upper bound from used_cover_stats
  have hcross : ∑ z ∈ Z, (nb E z ∩ Y).card = ∑ y ∈ Y, (nb E y ∩ Z).card := by
    rw [sum_inter_incidence]
    refine sum_congr rfl fun y _ => ?_
    congr 1; ext z; simp only [mem_filter, mem_inter, mem_nb]
    rw [Finset.pair_comm z y, and_comm]
  have hcovR : 24 ≤ (∑ y ∈ Y, (R.filter (fun b => y ∈ b.1)).card) + P.card := by
    obtain ⟨_, _, hcov⟩ := used_cover_stats hL hM x Y hfull
    change (7 - (used c A x).card) * Y.card ≤ (∑ b ∈ R, (b.1 ∩ Y).card) +
      ∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ Y).card at hcov
    rw [hsumP, hux3, hY, sum_inter_incidence] at hcov
    exact hcov
  have hR_le_td (y : V) : (R.filter (fun b => y ∈ b.1)).card ≤ td M y := by
    rw [← ti_card]
    exact card_le_card fun b hb => mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2⟩
  have hxZ : x ∉ Z := fun h => hxW (hzW h)
  -- Helper: bound e_E(Z, Y) using a set S ⊆ Y of vertices with (used c A y).card ≥ k
  have hcross_bound (S : B) (hSY : S ⊆ Y) (k : ℕ) (hk : 4 ≤ k)
      (hS : ∀ y ∈ S, k ≤ (used c A y).card) :
      (∑ z ∈ Z, (nb E z ∩ Y).card) + (k - 4) * S.card ≤ 12 + P.card := by
    rw [hcross]
    have hsum_le : ∑ y ∈ Y, ((nb E y ∩ Z).card + (R.filter (fun b => y ∈ b.1)).card) ≤
        ∑ y ∈ Y, (6 - if y ∈ S then (k - 4) else 0) := by
      refine sum_le_sum fun y hy => ?_
      have hdt := deg_E_add_td_le hM hc hA hxZ hy
      change (nb E y ∩ Z).card + td M y + (used c A y).card ≤ 10 at hdt
      have hr := hR_le_td y
      have h4 : 4 ≤ (used c A y).card := by
        have hsub : (univ : Finset I) \ used c A x ⊆ used c A y := by
          intro i hi
          have hun := hfull y hy
          have hm : i ∈ used c A x ∪ used c A y := by rw [hun]; exact mem_univ i
          exact (mem_union.mp hm).resolve_left (mem_sdiff.mp hi).2
        have hle := card_le_card hsub
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hux3] at hle
        exact hle
      split_ifs with hyS
      · have hky := hS y hyS; omega
      · omega
    rw [sum_add_distrib] at hsum_le
    have hrhs : ∑ y ∈ Y, (6 - if y ∈ S then (k - 4) else 0) + (k - 4) * S.card = 36 := by
      have hpt (y : V) : (6 - if y ∈ S then (k - 4) else 0) + (if y ∈ S then (k - 4) else 0) = 6 := by
        split_ifs with hyS
        · have := hS y hyS; have := card_le_univ (used c A y); rw [Fintype.card_fin] at this; omega
        · omega
      have hs := sum_congr rfl fun y (_ : y ∈ Y) => hpt y
      rw [sum_add_distrib, sum_const, smul_eq_mul, hY] at hs
      have hSsum : ∑ y ∈ Y, (if y ∈ S then (k - 4) else 0) = (k - 4) * S.card := by
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hSY, sum_const, smul_eq_mul, mul_comm]
      rw [hSsum] at hs; exact hs
    omega
  -- Split by Z.card ≤ 5
  have hZle5 : Z.card ≤ 5 := by rw [← hW]; exact card_le_card hzW
  have hZ2_le : Z₂.card ≤ Z.card := card_le_card (filter_subset _ _)
  have hZge3 : 3 ≤ Z.card := by omega
  interval_cases hZc : Z.card
  · -- Case Z.card = 3: Z₂.card ≥ 2
    have hZ2_ge2 : 2 ≤ Z₂.card := by omega
    have hWZ2 : (W \ Z).card = 2 := by rw [card_sdiff_of_subset hzW, hW, hZc]
    have hZ_no_edge (z z' : V) (hz : z ∈ Z) (hz' : z' ∈ Z) : ({z, z'} : B) ∉ E := by
      by_cases h1 : z ∈ Z₂
      · exact hZ2_no_edge h1 hz'
      · by_cases h2 : z' ∈ Z₂
        · intro he; rw [Finset.pair_comm] at he; exact hZ2_no_edge h2 hz he
        · intro he
          have hne := mem_pair_ne (mem_sdiff.mp he).1
          have hsub : Z₂ ⊆ (Z.erase z).erase z' := fun w hw =>
            mem_erase.mpr ⟨fun e => h2 (e ▸ hw), mem_erase.mpr ⟨fun e => h1 (e ▸ hw), (mem_filter.mp hw).1⟩⟩
          have hc' := card_le_card hsub
          rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, hz'⟩), card_erase_of_mem hz, hZc] at hc'
          omega
    have hdegY_ge3 (z : V) (hz : z ∈ Z) : 3 ≤ (nb E z ∩ Y).card := by
      have hsp := card_sdiff_add_card_inter (nb E z) Y
      rw [nb_card hrem2] at hsp
      have hsub : nb E z \ Y ⊆ W \ Z := by
        intro w hw; obtain ⟨hwe, hwY⟩ := mem_sdiff.mp hw
        have hwx : w ≠ x := fun e => by
          subst e; have h := mem_nb.mp hwe; rw [Finset.pair_comm] at h; exact hzY hz (mem_nb.mpr h)
        have hwZ : w ∉ Z := fun h => hZ_no_edge z w hz h (mem_nb.mp hwe)
        exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩, hwZ⟩
      have hle := card_le_card hsub; rw [hWZ2] at hle
      have hrz := (hpz_card_bounds z hz).2.2.2.1
      change (nb E z \ Y).card + (nb E z ∩ Y).card = rdeg M A z at hsp
      omega
    have he_ge9 : 9 ≤ ∑ z ∈ Z, (nb E z ∩ Y).card := by
      calc 9 = ∑ _z ∈ Z, 3 := by rw [sum_const, smul_eq_mul, hZc]
        _ ≤ _ := sum_le_sum hdegY_ge3
    -- Every z ∈ Z₂ has td M z = 2, 2nd triple T' with c T' ∈ used c A x, AND W \ Z ⊆ nb E z!
    have hZ2_exact (z : V) (hz : z ∈ Z₂) :
        W \ Z ⊆ nb E z ∧
        ∃ T' : ↑(Triples M), z ∈ T'.1 ∧ T' ≠ T₁ ∧ T' ≠ T₂ ∧ T'.1.card = 3 ∧
          c T' ∈ used c A x ∧ (T'.1 ∩ Y).card = 1 := by
      have hzZ : z ∈ Z := (mem_filter.mp hz).1
      obtain ⟨hzw0, hac2, hrz5, hpd7, htd2, hqd0, Py, hPyY, hPyD, hPy2, hPyM, hPyUsed⟩ := hZ2_props hz
      have hS_sub : (nb E z ∩ Y) ∪ Py ⊆ Y := union_subset inter_subset_right hPyY
      have hS_disj : Disjoint (nb E z ∩ Y) Py :=
        disjoint_of_subset_left inter_subset_left hPyD.symm
      have hS_card : ((nb E z ∩ Y) ∪ Py).card = (nb E z ∩ Y).card + 2 := by
        rw [card_union_of_disjoint hS_disj, hPy2]
      have hS_ge5 : 5 ≤ ((nb E z ∩ Y) ∪ Py).card := by have := hdegY_ge3 z hzZ; omega
      have hne_6 : ¬ 6 ≤ (((univ : Finset I) \ used c A x) ∪ ((univ : Finset I) \ used c A z)).card := by
        intro h6
        have hcb := hcross_bound ((nb E z ∩ Y) ∪ Py) hS_sub 6 (by omega) (fun y hy =>
          h6.trans (card_le_card (hPyUsed y hy)))
        have hP6 : P.card ≤ 6 := by omega
        omega
      -- Therefore |used c A z ∩ used c A x| ≥ 2!
      have huz_inter : 2 ≤ (used c A z ∩ used c A x).card := by
        have hcompl := sdiff_union_sdiff_eq_sdiff_inter (used c A x) (used c A z)
        rw [hcompl, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at hne_6
        omega
      -- Since both absorbed edges of z have colors in pz z (∉ used c A x), tc c z ∩ used c A x has size ≥ 2!
      have hpc_disj : Disjoint (pc A z) (used c A x) := by
        rw [disjoint_left]; intro i hi hix
        obtain ⟨q, hqA, hzq, rfl⟩ := mem_pc.mp hi
        have hq_sub : pz z ⊆ ai A z := fun a ha =>
          mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).1, (mem_filter.mp ha).2⟩
        have heq : pz z = ai A z := eq_of_subset_of_card_le hq_sub (by rw [(mem_filter.mp hz).2]; exact hac2.le)
        have hqpz : q ∈ pz z := heq ▸ mem_filter.mpr ⟨hqA, hzq⟩
        exact (mem_filter.mp (mem_filter.mp hqpz).1).2.1 hix
      have htc_inter : used c A z ∩ used c A x ⊆ tc c z ∩ used c A x := by
        intro i hi; obtain ⟨huz, hux⟩ := mem_inter.mp hi
        rcases mem_union.mp huz with ht | hp
        · exact mem_inter.mpr ⟨ht, hux⟩
        · exact (disjoint_left.mp hpc_disj hp hux).elim
      have htc_ge2 : 2 ≤ (tc c z ∩ used c A x).card := huz_inter.trans (card_le_card htc_inter)
      have htd_eq2 : td M z = 2 := by
        have hle := card_le_card (inter_subset_left : tc c z ∩ used c A x ⊆ tc c z)
        rw [tc_card hc] at hle; omega
      have htc_sub : tc c z ⊆ used c A x := by
        have hle : (tc c z).card ≤ (tc c z ∩ used c A x).card := by rw [tc_card hc]; omega
        have heq := eq_of_subset_of_card_le inter_subset_left hle
        rw [← heq]; exact inter_subset_right
      -- Extract the 2nd triple T' through z (distinct from T₁ and T₂)
      have hti_z2 : (ti (M := M) z).card = 2 := by rw [ti_card, htd_eq2]
      obtain ⟨U₁, U₂, hU12, hUeq⟩ := card_eq_two.mp hti_z2
      have hzT : z ∈ T₁.1 ∨ z ∈ T₂.1 := by
        have hzW' := hzW hzZ; rw [hWeq] at hzW'
        rcases (show z = u₁ ∨ z = u₂ ∨ z = v₁ ∨ z = v₂ ∨ z = w₀ by simpa using hzW') with
          rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (by simp [hT1eq])
        · exact Or.inl (by simp [hT1eq])
        · exact Or.inr (by simp [hT2eq])
        · exact Or.inr (by simp [hT2eq])
        · exact (hzw0 rfl).elim
      have hT'ex : ∃ T' : ↑(Triples M), z ∈ T'.1 ∧ T' ≠ T₁ ∧ T' ≠ T₂ := by
        have hU1m : U₁ ∈ ti (M := M) z := hUeq ▸ mem_insert_self U₁ {U₂}
        have hU2m : U₂ ∈ ti (M := M) z := hUeq ▸ mem_insert_of_mem (mem_singleton_self U₂)
        have hzU1 : z ∈ U₁.1 := (mem_filter.mp hU1m).2
        have hzU2 : z ∈ U₂.1 := (mem_filter.mp hU2m).2
        rcases hzT with hz1 | hz2
        · have hz2' : z ∉ T₂.1 := fun h => notMem_empty z (hT12_inter ▸ mem_inter.mpr
            ⟨mem_erase.mpr ⟨fun e => hxZ (e ▸ hzZ), hz1⟩, mem_erase.mpr ⟨fun e => hxZ (e ▸ hzZ), h⟩⟩)
          have hT1in : T₁ ∈ ({U₁, U₂} : Finset ↑(Triples M)) := hUeq ▸ mem_filter.mpr ⟨mem_attach _ _, hz1⟩
          rcases (show T₁ = U₁ ∨ T₁ = U₂ by simpa using hT1in) with rfl | rfl
          · exact ⟨U₂, hzU2, hU12.symm, fun e => hz2' (e ▸ hzU2)⟩
          · exact ⟨U₁, hzU1, hU12, fun e => hz2' (e ▸ hzU1)⟩
        · have hz1' : z ∉ T₁.1 := fun h => notMem_empty z (hT12_inter ▸ mem_inter.mpr
            ⟨mem_erase.mpr ⟨fun e => hxZ (e ▸ hzZ), h⟩, mem_erase.mpr ⟨fun e => hxZ (e ▸ hzZ), hz2⟩⟩)
          have hT2in : T₂ ∈ ({U₁, U₂} : Finset ↑(Triples M)) := hUeq ▸ mem_filter.mpr ⟨mem_attach _ _, hz2⟩
          rcases (show T₂ = U₁ ∨ T₂ = U₂ by simpa using hT2in) with rfl | rfl
          · exact ⟨U₂, hzU2, fun e => hz1' (e ▸ hzU2), hU12.symm⟩
          · exact ⟨U₁, hzU1, fun e => hz1' (e ▸ hzU1), hU12⟩
      obtain ⟨T', hzT', hT'1, hT'2⟩ := hT'ex
      have hT'3 : T'.1.card = 3 := by
        have h3 : 3 ≤ T'.1.card := (mem_filter.mp T'.2).2
        have h4 : T'.1.card ≤ 4 := QuadFrame.maxSize hL T'.1 (QuadCore.subset hM (mem_filter.mp T'.2).1)
        have hne4 : T'.1.card ≠ 4 := fun h4' => by
          have hpos : 0 < (M.filter fun b => b.card = 4 ∧ z ∈ b).card :=
            card_pos.mpr ⟨T'.1, mem_filter.mpr ⟨(mem_filter.mp T'.2).1, h4', hzT'⟩⟩
          omega
        omega
      have hcT' : c T' ∈ used c A x := htc_sub (mem_tc.mpr ⟨T', hzT', rfl⟩)
      -- T' is disjoint from (nb E z ∩ Y) ∪ Py!
      have hT'disjS : Disjoint T'.1 ((nb E z ∩ Y) ∪ Py) := by
        rw [disjoint_left]; intro y hyT hyS
        have hyz : y ≠ z := fun e => by
          subst e
          rcases mem_union.mp hyS with h | h
          · exact hzY hzZ (mem_inter.mp h).2
          · exact hzY hzZ (hPyY h)
        rcases mem_union.mp hyS with hyE | hyP
        · exact lin_disj_pair_triple hL hM hyz.symm hzT' hyT (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hyE).1)).1
        · exact lin_disj_pair_triple hL hM hyz hyT hzT' (hPyM y hyP)
      have hT'Y_le1 : (T'.1 ∩ Y).card ≤ 1 := by
        have hsub : T'.1 ∩ Y ⊆ Y \ ((nb E z ∩ Y) ∪ Py) := fun y hy =>
          mem_sdiff.mpr ⟨(mem_inter.mp hy).2, disjoint_left.mp hT'disjS (mem_inter.mp hy).1⟩
        have hle := card_le_card hsub
        rw [card_sdiff_of_subset hS_sub, hY] at hle; omega
      -- T'.1 ∩ Y cannot be empty!
      have hT'Y_pos : 1 ≤ (T'.1 ∩ Y).card := by
        by_contra h0
        have hT'Y0 : T'.1 ∩ Y = ∅ := card_eq_zero.mp (by omega)
        have hxT' : x ∉ T'.1 := by
          intro hx'
          have hmem : T' ∈ ({T₁, T₂} : Finset ↑(Triples M)) := htiEq ▸ mem_filter.mpr ⟨mem_attach _ _, hx'⟩
          rcases (show T' = T₁ ∨ T' = T₂ by simpa using hmem) with rfl | rfl
          · exact hT'1 rfl
          · exact hT'2 rfl
        have hT'er_sub : T'.1.erase z ⊆ W := by
          intro w hw; obtain ⟨hwz, hwT'⟩ := mem_erase.mp hw
          refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
          simp only [mem_insert, not_or]
          exact ⟨fun e => hxT' (e ▸ hwT'), fun hy => notMem_empty w (hT'Y0 ▸ mem_inter.mpr ⟨hwT', hy⟩)⟩
        have hT'er_card : (T'.1.erase z).card = 2 := by rw [card_erase_of_mem hzT', hT'3]
        -- Case split on z ∈ T₁ vs z ∈ T₂
        rcases hzT with hz1 | hz2
        · have hcT'_ne1 : c T' ≠ i₁ := hc T' T₁ hT'1 ⟨z, mem_inter.mpr ⟨hzT', hz1⟩⟩
          have hT'disj1 : Disjoint (T'.1.erase z) (T₁.1) := by
            rw [disjoint_left]; intro w hw1 hw2
            have hlin := QuadFrame.linear hL T'.1 (QuadCore.subset hM (mem_filter.mp T'.2).1)
              T₁.1 (QuadCore.subset hM (mem_filter.mp T₁.2).1) (fun e => hT'1 (Subtype.ext e))
            have hsub : ({z, w} : B) ⊆ T'.1 ∩ T₁.1 := by
              intro a ha; rcases (show a = z ∨ a = w by simpa using ha) with rfl | rfl
              · exact mem_inter.mpr ⟨hzT', hz1⟩
              · exact mem_inter.mpr ⟨(mem_erase.mp hw1).2, hw2⟩
            have hc' := card_le_card hsub; rw [card_pair (mem_erase.mp hw1).1.symm] at hc'; omega
          have hsub3 : T'.1.erase z ⊆ {v₁, v₂, w₀} := by
            intro w hw
            have hwW := hT'er_sub hw; rw [hWeq] at hwW
            rcases (show w = u₁ ∨ w = u₂ ∨ w = v₁ ∨ w = v₂ ∨ w = w₀ by simpa using hwW) with
              rfl | rfl | rfl | rfl | rfl
            · exact (disjoint_left.mp hT'disj1 hw (by simp [hT1eq])).elim
            · exact (disjoint_left.mp hT'disj1 hw (by simp [hT1eq])).elim
            · simp
            · simp
            · simp
          rcases (show c T' = i₂ ∨ c T' = i₃ by rw [husedx_eq] at hcT'; simp [hcT'_ne1] at hcT'; exact hcT') with h2 | h3
          · have hT'disj2 : Disjoint T'.1 T₂.1 := by
              rw [disjoint_left]; intro w hw1 hw2; exact hc T' T₂ hT'2 ⟨w, mem_inter.mpr ⟨hw1, hw2⟩⟩ h2
            have hsub1 : T'.1.erase z ⊆ {w₀} := by
              intro w hw
              rcases (show w = v₁ ∨ w = v₂ ∨ w = w₀ by simpa using hsub3 hw) with rfl | rfl | rfl
              · exact (disjoint_left.mp hT'disj2 (mem_erase.mp hw).2 (by simp [hT2eq])).elim
              · exact (disjoint_left.mp hT'disj2 (mem_erase.mp hw).2 (by simp [hT2eq])).elim
              · simp
            have := card_le_card hsub1; rw [hT'er_card, card_singleton] at this; omega
          · have hT'disj3 : w₀ ∉ T'.1 := fun hw => disjoint_left.mp ((hA.1 _ hp₀A').2 T' h3) hw (by simp)
            have hsub2 : T'.1.erase z ⊆ {v₁, v₂} := by
              intro w hw
              rcases (show w = v₁ ∨ w = v₂ ∨ w = w₀ by simpa using hsub3 hw) with rfl | rfl | rfl
              · simp
              · simp
              · exact (hT'disj3 (mem_erase.mp hw).2).elim
            have hlin := QuadFrame.linear hL T'.1 (QuadCore.subset hM (mem_filter.mp T'.2).1)
              T₂.1 (QuadCore.subset hM (mem_filter.mp T₂.2).1) (fun e => hT'2 (Subtype.ext e))
            have hsubI : T'.1.erase z ⊆ T'.1 ∩ T₂.1 := fun w hw =>
              mem_inter.mpr ⟨(mem_erase.mp hw).2, by
                rcases (show w = v₁ ∨ w = v₂ by simpa using hsub2 hw) with rfl | rfl <;> simp [hT2eq]⟩
            have := card_le_card hsubI; rw [hT'er_card] at this; omega
        · have hcT'_ne2 : c T' ≠ i₂ := hc T' T₂ hT'2 ⟨z, mem_inter.mpr ⟨hzT', hz2⟩⟩
          have hT'disj2 : Disjoint (T'.1.erase z) (T₂.1) := by
            rw [disjoint_left]; intro w hw1 hw2
            have hlin := QuadFrame.linear hL T'.1 (QuadCore.subset hM (mem_filter.mp T'.2).1)
              T₂.1 (QuadCore.subset hM (mem_filter.mp T₂.2).1) (fun e => hT'2 (Subtype.ext e))
            have hsub : ({z, w} : B) ⊆ T'.1 ∩ T₂.1 := by
              intro a ha; rcases (show a = z ∨ a = w by simpa using ha) with rfl | rfl
              · exact mem_inter.mpr ⟨hzT', hz2⟩
              · exact mem_inter.mpr ⟨(mem_erase.mp hw1).2, hw2⟩
            have hc' := card_le_card hsub; rw [card_pair (mem_erase.mp hw1).1.symm] at hc'; omega
          have hsub3 : T'.1.erase z ⊆ {u₁, u₂, w₀} := by
            intro w hw
            have hwW := hT'er_sub hw; rw [hWeq] at hwW
            rcases (show w = u₁ ∨ w = u₂ ∨ w = v₁ ∨ w = v₂ ∨ w = w₀ by simpa using hwW) with
              rfl | rfl | rfl | rfl | rfl
            · simp
            · simp
            · exact (disjoint_left.mp hT'disj2 hw (by simp [hT2eq])).elim
            · exact (disjoint_left.mp hT'disj2 hw (by simp [hT2eq])).elim
            · simp
          rcases (show c T' = i₁ ∨ c T' = i₃ by rw [husedx_eq] at hcT'; simp [hcT'_ne2] at hcT'; exact hcT') with h1 | h3
          · have hT'disj1 : Disjoint T'.1 T₁.1 := by
              rw [disjoint_left]; intro w hw1 hw2; exact hc T' T₁ hT'1 ⟨w, mem_inter.mpr ⟨hw1, hw2⟩⟩ h1
            have hsub1 : T'.1.erase z ⊆ {w₀} := by
              intro w hw
              rcases (show w = u₁ ∨ w = u₂ ∨ w = w₀ by simpa using hsub3 hw) with rfl | rfl | rfl
              · exact (disjoint_left.mp hT'disj1 (mem_erase.mp hw).2 (by simp [hT1eq])).elim
              · exact (disjoint_left.mp hT'disj1 (mem_erase.mp hw).2 (by simp [hT1eq])).elim
              · simp
            have := card_le_card hsub1; rw [hT'er_card, card_singleton] at this; omega
          · have hT'disj3 : w₀ ∉ T'.1 := fun hw => disjoint_left.mp ((hA.1 _ hp₀A').2 T' h3) hw (by simp)
            have hsub2 : T'.1.erase z ⊆ {u₁, u₂} := by
              intro w hw
              rcases (show w = u₁ ∨ w = u₂ ∨ w = w₀ by simpa using hsub3 hw) with rfl | rfl | rfl
              · simp
              · simp
              · exact (hT'disj3 (mem_erase.mp hw).2).elim
            have hlin := QuadFrame.linear hL T'.1 (QuadCore.subset hM (mem_filter.mp T'.2).1)
              T₁.1 (QuadCore.subset hM (mem_filter.mp T₁.2).1) (fun e => hT'1 (Subtype.ext e))
            have hsubI : T'.1.erase z ⊆ T'.1 ∩ T₁.1 := fun w hw =>
              mem_inter.mpr ⟨(mem_erase.mp hw).2, by
                rcases (show w = u₁ ∨ w = u₂ by simpa using hsub2 hw) with rfl | rfl <;> simp [hT1eq]⟩
            have := card_le_card hsubI; rw [hT'er_card] at this; omega
      -- Since (T'.1 ∩ Y).card = 1, ((nb E z ∩ Y) ∪ Py).card ≤ 5, so (nb E z ∩ Y).card = 3, forcing W \ Z ⊆ nb E z!
      have hT'Y1 : (T'.1 ∩ Y).card = 1 := by omega
      have hdegY3 : (nb E z ∩ Y).card = 3 := by
        have hsub : T'.1 ∩ Y ⊆ Y \ ((nb E z ∩ Y) ∪ Py) := fun y hy =>
          mem_sdiff.mpr ⟨(mem_inter.mp hy).2, disjoint_left.mp hT'disjS (mem_inter.mp hy).1⟩
        have hle := card_le_card hsub; rw [card_sdiff_of_subset hS_sub, hY, hT'Y1, hS_card] at hle
        have := hdegY_ge3 z hzZ; omega
      have hWZ_sub : W \ Z ⊆ nb E z := by
        have hsub : nb E z \ Y ⊆ W \ Z := by
          intro w hw; obtain ⟨hwe, hwY⟩ := mem_sdiff.mp hw
          have hwx : w ≠ x := fun e => by
            subst e; have h := mem_nb.mp hwe; rw [Finset.pair_comm] at h; exact hzY hzZ (mem_nb.mpr h)
          have hwZ : w ∉ Z := fun h => hZ_no_edge z w hzZ h (mem_nb.mp hwe)
          exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩, hwZ⟩
        have hsp := card_sdiff_add_card_inter (nb E z) Y
        rw [nb_card hrem2] at hsp; change (nb E z \ Y).card + (nb E z ∩ Y).card = rdeg M A z at hsp
        have heq := eq_of_subset_of_card_le hsub (by rw [hWZ2]; omega)
        exact heq ▸ sdiff_subset
      exact ⟨hWZ_sub, T', hzT', hT'1, hT'2, hT'3, hcT', hT'Y1⟩
    -- Finish Z.card = 3! Every z ∈ Z₂ puts its twin in Z; hence Z₂ ⊆ T₁ or Z₂ ⊆ T₂
    have hZ2_twin {z : V} (hz : z ∈ Z₂) :
        (z ∈ T₁.1 → u₁ ∈ Z ∧ u₂ ∈ Z) ∧ (z ∈ T₂.1 → v₁ ∈ Z ∧ v₂ ∈ Z) := by
      have hWZ_sub := (hZ2_exact z hz).1
      have hno (a : V) (haW : a ∈ W) (hnoE : ({z, a} : B) ∉ E) : a ∈ Z := by
        by_contra haZ
        exact hnoE (mem_nb.mp (hWZ_sub (mem_sdiff.mpr ⟨haW, haZ⟩)))
      constructor
      · intro hz1
        refine ⟨hno u₁ hu1W fun he => ?_, hno u₂ hu2W fun he => ?_⟩
        · exact lin_disj_pair_triple hL hM (mem_pair_ne (mem_sdiff.mp he).1) hz1 (by simp [hT1eq]) (mem_sdiff.mp he).1
        · exact lin_disj_pair_triple hL hM (mem_pair_ne (mem_sdiff.mp he).1) hz1 (by simp [hT1eq]) (mem_sdiff.mp he).1
      · intro hz2
        refine ⟨hno v₁ hv1W fun he => ?_, hno v₂ hv2W fun he => ?_⟩
        · exact lin_disj_pair_triple hL hM (mem_pair_ne (mem_sdiff.mp he).1) hz2 (by simp [hT2eq]) (mem_sdiff.mp he).1
        · exact lin_disj_pair_triple hL hM (mem_pair_ne (mem_sdiff.mp he).1) hz2 (by simp [hT2eq]) (mem_sdiff.mp he).1
    have hZ2_sub_T : (Z₂ ⊆ {u₁, u₂}) ∨ (Z₂ ⊆ {v₁, v₂}) := by
      by_contra hnot
      rw [not_or, not_subset, not_subset] at hnot
      obtain ⟨⟨a, ha, ha_not⟩, ⟨b, hb, hb_not⟩⟩ := hnot
      have haW := hzW (mem_filter.mp ha).1; rw [hWeq] at haW
      have hbW := hzW (mem_filter.mp hb).1; rw [hWeq] at hbW
      have ha2 : a ∈ T₂.1 := by
        have haw0 := (hZ2_props ha).1
        rcases (show a = u₁ ∨ a = u₂ ∨ a = v₁ ∨ a = v₂ ∨ a = w₀ by simpa using haW) with
          rfl | rfl | rfl | rfl | rfl
        · exact (ha_not (by simp)).elim
        · exact (ha_not (by simp)).elim
        · simp [hT2eq]
        · simp [hT2eq]
        · exact (haw0 rfl).elim
      have hb1 : b ∈ T₁.1 := by
        have hbw0 := (hZ2_props hb).1
        rcases (show b = u₁ ∨ b = u₂ ∨ b = v₁ ∨ b = v₂ ∨ b = w₀ by simpa using hbW) with
          rfl | rfl | rfl | rfl | rfl
        · simp [hT1eq]
        · simp [hT1eq]
        · exact (hb_not (by simp)).elim
        · exact (hb_not (by simp)).elim
        · exact (hbw0 rfl).elim
      obtain ⟨hu1Z, hu2Z⟩ := (hZ2_twin hb).1 hb1
      obtain ⟨hv1Z, hv2Z⟩ := (hZ2_twin ha).2 ha2
      have hsub4 : ({u₁, u₂, v₁, v₂} : B) ⊆ Z := by
        intro w hw; rcases (show w = u₁ ∨ w = u₂ ∨ w = v₁ ∨ w = v₂ by simpa using hw) with
          rfl | rfl | rfl | rfl <;> assumption
      have hdisj (w : V) (h1 : w ∈ ({u₁, u₂} : B)) (h2 : w ∈ ({v₁, v₂} : B)) : False :=
        notMem_empty w (hT12_inter ▸ mem_inter.mpr ⟨hT1er ▸ h1, hT2er ▸ h2⟩)
      have hc4 : ({u₁, u₂, v₁, v₂} : B).card = 4 := by
        have hu1v1 : u₁ ≠ v₁ := fun e => hdisj u₁ (by simp) (by simp [e])
        have hu1v2 : u₁ ≠ v₂ := fun e => hdisj u₁ (by simp) (by simp [e])
        have hu2v1 : u₂ ≠ v₁ := fun e => hdisj u₂ (by simp) (by simp [e])
        have hu2v2 : u₂ ≠ v₂ := fun e => hdisj u₂ (by simp) (by simp [e])
        simp [card_insert_of_notMem, hu12, hv12, hu1v1, hu1v2, hu2v1, hu2v2]
      have := card_le_card hsub4; omega
    -- Symmetric helper: if {a₁, a₂} = Z₂ inside T_a, both T'(a₁), T'(a₂) contain the 3rd point z₃ ∈ Z!
    have hkill_pair (a₁ a₂ : V) (Ta Tb : ↑(Triples M)) (ha12 : a₁ ≠ a₂)
        (hTa_eq : Ta.1 = {x, a₁, a₂}) (hTa_ne_Tb : Ta ≠ Tb)
        (hTa_or : (Ta = T₁ ∧ Tb = T₂) ∨ (Ta = T₂ ∧ Tb = T₁))
        (ha1Z2 : a₁ ∈ Z₂) (ha2Z2 : a₂ ∈ Z₂) : False := by
      have ha1Z : a₁ ∈ Z := (mem_filter.mp ha1Z2).1
      have ha2Z : a₂ ∈ Z := (mem_filter.mp ha2Z2).1
      obtain ⟨z₃, hz3eq⟩ := card_eq_one.mp (show ((Z.erase a₁).erase a₂).card = 1 by
        rw [card_erase_of_mem (mem_erase.mpr ⟨ha12.symm, ha2Z⟩), card_erase_of_mem ha1Z, hZc])
      have hz3_mem : z₃ ∈ (Z.erase a₁).erase a₂ := hz3eq ▸ mem_singleton_self z₃
      have hz3a2 : z₃ ≠ a₂ := (mem_erase.mp hz3_mem).1
      have hz3a1 : z₃ ≠ a₁ := (mem_erase.mp (mem_erase.mp hz3_mem).2).1
      have hz3Z : z₃ ∈ Z := (mem_erase.mp (mem_erase.mp hz3_mem).2).2
      have hZeq3 : Z = {a₁, a₂, z₃} := by
        have hsub : ({a₁, a₂, z₃} : B) ⊆ Z := by
          intro w hw; rcases (show w = a₁ ∨ w = a₂ ∨ w = z₃ by simpa using hw) with rfl | rfl | rfl <;> assumption
        have hc3 : ({a₁, a₂, z₃} : B).card = 3 := by
          simp [card_insert_of_notMem, ha12, hz3a1.symm, hz3a2.symm]
        exact (eq_of_subset_of_card_le hsub (by rw [hZc, hc3])).symm
      obtain ⟨hWZ1, U₁, ha1U1, hU1_1, hU1_2, hU1_3, hcU1, hU1_Y⟩ := hZ2_exact a₁ ha1Z2
      obtain ⟨hWZ2, U₂, ha2U2, hU2_1, hU2_2, hU2_3, hcU2, hU2_Y⟩ := hZ2_exact a₂ ha2Z2
      have hz3_in (a : V) (haTa : a ∈ Ta.1) (U : ↑(Triples M)) (haU : a ∈ U.1)
          (hU1 : U ≠ T₁) (hU2 : U ≠ T₂) (hU3 : U.1.card = 3) (hUY : (U.1 ∩ Y).card = 1)
          (hWZ : W \ Z ⊆ nb E a) : z₃ ∈ U.1 := by
        have hUTa : U ≠ Ta := by rcases hTa_or with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
        have hS_card : ((U.1 \ {a}) \ (U.1 ∩ Y)).card = 1 := by
          have hsub : U.1 ∩ Y ⊆ U.1 \ {a} := fun w hw =>
            mem_sdiff.mpr ⟨(mem_inter.mp hw).1, by
              simp only [mem_singleton]; intro e; subst e
              have hwZ : w ∈ Z := by
                rcases (show w = x ∨ w = a₁ ∨ w = a₂ by simpa [hTa_eq] using haTa) with rfl | rfl | rfl
                · exact (hxY (mem_inter.mp hw).2).elim
                · exact ha1Z
                · exact ha2Z
              exact hzY hwZ (mem_inter.mp hw).2⟩
          rw [card_sdiff_of_subset hsub, card_sdiff_of_subset (singleton_subset_iff.mpr haU),
            hU3, card_singleton, hUY]
        obtain ⟨w, hweq⟩ := card_eq_one.mp hS_card
        have hw_mem : w ∈ (U.1 \ {a}) \ (U.1 ∩ Y) := hweq ▸ mem_singleton_self w
        have hwU : w ∈ U.1 := (mem_sdiff.mp (mem_sdiff.mp hw_mem).1).1
        have hwa : w ≠ a := by simpa using (mem_sdiff.mp (mem_sdiff.mp hw_mem).1).2
        have hwY : w ∉ Y := fun hy => (mem_sdiff.mp hw_mem).2 (mem_inter.mpr ⟨hwU, hy⟩)
        have hwx : w ≠ x := fun e => by
          subst e
          have hmem : U ∈ ({T₁, T₂} : Finset ↑(Triples M)) := htiEq ▸ mem_filter.mpr ⟨mem_attach _ _, hwU⟩
          rcases (show U = T₁ ∨ U = T₂ by simpa using hmem) with rfl | rfl
          · exact hU1 rfl
          · exact hU2 rfl
        have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
        have hwZ : w ∈ Z := by
          by_contra hwZ'
          exact lin_disj_pair_triple hL hM hwa.symm haU hwU
            (mem_sdiff.mp (mem_nb.mp (hWZ (mem_sdiff.mpr ⟨hwW, hwZ'⟩)))).1
        have hw_not_Ta : w ∉ Ta.1 := fun hwTa => by
          have hlin := QuadFrame.linear hL U.1 (QuadCore.subset hM (mem_filter.mp U.2).1)
            Ta.1 (QuadCore.subset hM (mem_filter.mp Ta.2).1) (fun e => hUTa (Subtype.ext e))
          have hsub : ({a, w} : B) ⊆ U.1 ∩ Ta.1 := by
            intro b hb; rcases (show b = a ∨ b = w by simpa using hb) with rfl | rfl
            · exact mem_inter.mpr ⟨haU, haTa⟩
            · exact mem_inter.mpr ⟨hwU, hwTa⟩
          have := card_le_card hsub; rw [card_pair hwa.symm] at this; omega
        rw [hZeq3] at hwZ
        rcases (show w = a₁ ∨ w = a₂ ∨ w = z₃ by simpa using hwZ) with rfl | rfl | rfl
        · exact (hw_not_Ta (by simp [hTa_eq])).elim
        · exact (hw_not_Ta (by simp [hTa_eq])).elim
        · exact hwU
      have hz3U1 : z₃ ∈ U₁.1 := hz3_in a₁ (by simp [hTa_eq]) U₁ ha1U1 hU1_1 hU1_2 hU1_3 hU1_Y hWZ1
      have hz3U2 : z₃ ∈ U₂.1 := hz3_in a₂ (by simp [hTa_eq]) U₂ ha2U2 hU2_1 hU2_2 hU2_3 hU2_Y hWZ2
      have hU12_ne : U₁ ≠ U₂ := by
        intro heq; subst heq
        have hU1Ta : U₁ ≠ Ta := by rcases hTa_or with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
        have hlin := QuadFrame.linear hL U₁.1 (QuadCore.subset hM (mem_filter.mp U₁.2).1)
          Ta.1 (QuadCore.subset hM (mem_filter.mp Ta.2).1) (fun e => hU1Ta (Subtype.ext e))
        have hsub : ({a₁, a₂} : B) ⊆ U₁.1 ∩ Ta.1 := by
          intro b hb; rcases (show b = a₁ ∨ b = a₂ by simpa using hb) with rfl | rfl
          · exact mem_inter.mpr ⟨ha1U1, by simp [hTa_eq]⟩
          · exact mem_inter.mpr ⟨ha2U2, by simp [hTa_eq]⟩
        have := card_le_card hsub; rw [card_pair ha12] at this; omega
      have hcU12 : c U₁ ≠ c U₂ := hc U₁ U₂ hU12_ne ⟨z₃, mem_inter.mpr ⟨hz3U1, hz3U2⟩⟩
      have hcU1_ne : c U₁ ≠ c Ta := hc U₁ Ta (by rcases hTa_or with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption)
        ⟨a₁, mem_inter.mpr ⟨ha1U1, by simp [hTa_eq]⟩⟩
      have hcU2_ne : c U₂ ≠ c Ta := hc U₂ Ta (by rcases hTa_or with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption)
        ⟨a₂, mem_inter.mpr ⟨ha2U2, by simp [hTa_eq]⟩⟩
      have hU_in_2 (U : ↑(Triples M)) (hUx : c U ∈ used c A x) (hUn : c U ≠ c Ta) :
          c U = c Tb ∨ c U = i₃ := by
        rw [husedx_eq] at hUx
        rcases (show c U = i₁ ∨ c U = i₂ ∨ c U = i₃ by simpa using hUx) with h | h | h
        · rcases hTa_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hUn h).elim
          · exact Or.inl h
        · rcases hTa_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl h
          · exact (hUn h).elim
        · exact Or.inr h
      have hboth : (c U₁ = c Tb ∧ c U₂ = i₃) ∨ (c U₁ = i₃ ∧ c U₂ = c Tb) := by
        rcases hU_in_2 U₁ hcU1 hcU1_ne with h1 | h1 <;>
        rcases hU_in_2 U₂ hcU2 hcU2_ne with h2 | h2
        · exact (hcU12 (h1.trans h2.symm)).elim
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact (hcU12 (h1.trans h2.symm)).elim
      have hz3_case : z₃ ∈ Tb.1 ∨ z₃ = w₀ := by
        have hz3W := hzW hz3Z; rw [hWeq] at hz3W
        rcases hTa_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases (show z₃ = u₁ ∨ z₃ = u₂ ∨ z₃ = v₁ ∨ z₃ = v₂ ∨ z₃ = w₀ by simpa using hz3W) with
            h | h | h | h | h
          · have : z₃ ∈ ({x, a₁, a₂} : B) := by rw [← hTa_eq, h]; simp [hT1eq]
            have hz3x : z₃ ≠ x := h ▸ hu1x
            simp [hz3x, hz3a1, hz3a2] at this
          · have : z₃ ∈ ({x, a₁, a₂} : B) := by rw [← hTa_eq, h]; simp [hT1eq]
            have hz3x : z₃ ≠ x := h ▸ hu2x
            simp [hz3x, hz3a1, hz3a2] at this
          · exact Or.inl (by rw [h]; simp [hT2eq])
          · exact Or.inl (by rw [h]; simp [hT2eq])
          · exact Or.inr h
        · rcases (show z₃ = u₁ ∨ z₃ = u₂ ∨ z₃ = v₁ ∨ z₃ = v₂ ∨ z₃ = w₀ by simpa using hz3W) with
            h | h | h | h | h
          · exact Or.inl (by rw [h]; simp [hT1eq])
          · exact Or.inl (by rw [h]; simp [hT1eq])
          · have : z₃ ∈ ({x, a₁, a₂} : B) := by rw [← hTa_eq, h]; simp [hT2eq]
            have hz3x : z₃ ≠ x := h ▸ hv1x
            simp [hz3x, hz3a1, hz3a2] at this
          · have : z₃ ∈ ({x, a₁, a₂} : B) := by rw [← hTa_eq, h]; simp [hT2eq]
            have hz3x : z₃ ≠ x := h ▸ hv2x
            simp [hz3x, hz3a1, hz3a2] at this
          · exact Or.inr h
      have hU1_ne_Tb : U₁ ≠ Tb := by rcases hTa_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hU2_ne_Tb : U₂ ≠ Tb := by rcases hTa_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      rcases hz3_case with hz3Tb | rfl
      · rcases hboth with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hc U₁ Tb hU1_ne_Tb ⟨z₃, mem_inter.mpr ⟨hz3U1, hz3Tb⟩⟩ h1
        · exact hc U₂ Tb hU2_ne_Tb ⟨z₃, mem_inter.mpr ⟨hz3U2, hz3Tb⟩⟩ h2
      · rcases hboth with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact disjoint_left.mp ((hA.1 _ hp₀A').2 U₂ h2) hz3U2 (by simp)
        · exact disjoint_left.mp ((hA.1 _ hp₀A').2 U₁ h1) hz3U1 (by simp)
    rcases hZ2_sub_T with hsub1 | hsub2
    · have heq : Z₂ = {u₁, u₂} := eq_of_subset_of_card_le hsub1 (by rw [card_pair hu12]; omega)
      exact hkill_pair u₁ u₂ T₁ T₂ hu12 hT1eq hT12 (Or.inl ⟨rfl, rfl⟩)
        (heq ▸ by simp) (heq ▸ by simp)
    · have heq : Z₂ = {v₁, v₂} := eq_of_subset_of_card_le hsub2 (by rw [card_pair hv12]; omega)
      exact hkill_pair v₁ v₂ T₂ T₁ hv12 hT2eq hT12.symm (Or.inr ⟨rfl, rfl⟩)
        (heq ▸ by simp) (heq ▸ by simp)
  · -- Case Z.card = 4: Z₂.card ≥ 1
    have hZ2_pos : 1 ≤ Z₂.card := by omega
    have hWZ1 : (W \ Z).card = 1 := by rw [card_sdiff_of_subset hzW, hW, hZc]
    obtain ⟨wstar, hwstar_eq⟩ := card_eq_one.mp hWZ1
    have hwstarW : wstar ∈ W := (mem_sdiff.mp (hwstar_eq ▸ mem_singleton_self wstar)).1
    have hwstarZ : wstar ∉ Z := (mem_sdiff.mp (hwstar_eq ▸ mem_singleton_self wstar)).2
    -- Prove ANY z ∈ Z₂ forces wstar ∈ nb E z, all 6 Y hit, td M z = 2,
    -- and T'(z) = {z} ∪ (Z \ T_a)!
    have hZ2_force (z : V) (hz : z ∈ Z₂) :
        wstar ∈ nb E z ∧ (nb E z ∩ Y).card = 4 ∧
        (∀ y ∈ Y, ((univ : Finset I) \ used c A x) ∪ ((univ : Finset I) \ used c A z) ⊆ used c A y) ∧
        td M z = 2 ∧
        (∃ T' : ↑(Triples M), z ∈ T'.1 ∧ T' ≠ T₁ ∧ T' ≠ T₂ ∧ T'.1.card = 3 ∧
          T'.1 \ {z} ⊆ Z) := by
      have hzZ : z ∈ Z := (mem_filter.mp hz).1
      obtain ⟨hzw0, hac2, hrz5, hpd7, htd2, hqd0, Py, hPyY, hPyD, hPy2, hPyM, hPyUsed⟩ := hZ2_props hz
      have hsub_sdiff : nb E z \ Y ⊆ {wstar} := by
        intro w hw; obtain ⟨hwe, hwY⟩ := mem_sdiff.mp hw
        have hwx : w ≠ x := fun e => by
          subst e; have h := mem_nb.mp hwe; rw [Finset.pair_comm] at h; exact hzY hzZ (mem_nb.mpr h)
        have hwZ : w ∉ Z := fun h => hZ2_no_edge hz h (mem_nb.mp hwe)
        rw [← hwstar_eq]; exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩, hwZ⟩
      have hsp := card_sdiff_add_card_inter (nb E z) Y
      rw [nb_card hrem2] at hsp; change (nb E z \ Y).card + (nb E z ∩ Y).card = rdeg M A z at hsp
      have hS_sub : (nb E z ∩ Y) ∪ Py ⊆ Y := union_subset inter_subset_right hPyY
      have hS_disj : Disjoint (nb E z ∩ Y) Py := disjoint_of_subset_left inter_subset_left hPyD.symm
      have hS_card : ((nb E z ∩ Y) ∪ Py).card = (nb E z ∩ Y).card + 2 := by
        rw [card_union_of_disjoint hS_disj, hPy2]
      have hleY := card_le_card hS_sub
      have hle1 := card_le_card hsub_sdiff; rw [card_singleton] at hle1
      have hdegY4 : (nb E z ∩ Y).card = 4 := by omega
      have hnb1 : (nb E z \ Y).card = 1 := by omega
      have hwstar_nb : wstar ∈ nb E z := by
        have heq := eq_of_subset_of_card_le hsub_sdiff (by rw [card_singleton, hnb1])
        exact (mem_sdiff.mp (heq ▸ mem_singleton_self wstar)).1
      have hSY_eq : (nb E z ∩ Y) ∪ Py = Y := eq_of_subset_of_card_le hS_sub (by rw [hS_card, hdegY4, hY])
      have hallY : ∀ y ∈ Y, ((univ : Finset I) \ used c A x) ∪ ((univ : Finset I) \ used c A z) ⊆ used c A y :=
        fun y hy => hPyUsed y (by rw [hSY_eq]; exact hy)
      -- Show td M z = 2 (if td M z ≤ 1, then |F(x) ∪ F(z)| ≥ 6 on all 6 Y ⇒ e_E(Z, Y) ≤ P.card ≤ 8, while e_E(Z, Y) ≥ 10!)
      have htd_eq2 : td M z = 2 := by
        by_contra hne
        have htd1 : td M z ≤ 1 := by omega
        have huz3 : (used c A z).card ≤ 3 := by rw [used_card hc hA]; omega
        -- Since pc A z ⊆ univ \ used c A x (size 2), |used c A z ∩ used c A x| ≤ 1!
        have hpc_disj : Disjoint (pc A z) (used c A x) := by
          rw [disjoint_left]; intro i hi hix
          obtain ⟨q, hqA, hzq, rfl⟩ := mem_pc.mp hi
          have hq_sub : pz z ⊆ ai A z := fun a ha =>
            mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).1, (mem_filter.mp ha).2⟩
          have heq : pz z = ai A z := eq_of_subset_of_card_le hq_sub (by rw [(mem_filter.mp hz).2]; exact hac2.le)
          have hq_mem : q ∈ pz z := heq ▸ (mem_filter.mpr ⟨hqA, hzq⟩ : q ∈ ai A z)
          exact (mem_filter.mp (mem_filter.mp hq_mem).1).2.1 hix
        have hinter_le1 : (used c A z ∩ used c A x).card ≤ 1 := by
          have hsub : used c A z ∩ used c A x ⊆ tc c z := fun i hi =>
            (mem_union.mp (mem_inter.mp hi).1).resolve_right
              (fun hp => disjoint_left.mp hpc_disj hp (mem_inter.mp hi).2)
          exact (card_le_card hsub).trans (by rw [tc_card hc]; exact htd1)
        have h6 : 6 ≤ (((univ : Finset I) \ used c A x) ∪ ((univ : Finset I) \ used c A z)).card := by
          have hcompl := sdiff_union_sdiff_eq_sdiff_inter (used c A x) (used c A z)
          rw [hcompl, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
        have hcb := hcross_bound Y (Subset.refl Y) 6 (by omega)
          (fun y hy => h6.trans (card_le_card (hallY y hy)))
        -- Lower bound e_E(Z, Y) ≥ 4 + 3 * 2 = 10: every w ∈ Z \ {z} avoids z (since z ∈ Z₂), so at most 3 non-Y nbrs!
        have he_ge10 : 10 ≤ ∑ w ∈ Z, (nb E w ∩ Y).card := by
          rw [← add_sum_erase Z _ hzZ, hdegY4]
          have hother : ∑ w ∈ Z.erase z, (nb E w ∩ Y).card ≥ 6 := by
            calc 6 = ∑ _w ∈ Z.erase z, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hzZ, hZc]
              _ ≤ _ := sum_le_sum fun w hw => by
                have hwZ : w ∈ Z := (mem_erase.mp hw).2
                have hspw := card_sdiff_add_card_inter (nb E w) Y
                rw [nb_card hrem2] at hspw; change (nb E w \ Y).card + (nb E w ∩ Y).card = rdeg M A w at hspw
                have hsub : nb E w \ Y ⊆ (W.erase z).erase w := by
                  intro u hu; obtain ⟨hue, huY⟩ := mem_sdiff.mp hu
                  have hux : u ≠ x := fun e => by
                    subst e; have h := mem_nb.mp hue; rw [Finset.pair_comm] at h; exact hzY hwZ (mem_nb.mpr h)
                  have huW : u ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hux, huY]⟩
                  have huw : u ≠ w := (mem_pair_ne (mem_sdiff.mp (mem_nb.mp hue)).1).symm
                  have huz : u ≠ z := fun e => by
                    subst e; have h := mem_nb.mp hue; rw [Finset.pair_comm] at h; exact hZ2_no_edge hz hwZ h
                  exact mem_erase.mpr ⟨huw, mem_erase.mpr ⟨huz, huW⟩⟩
                have hle := card_le_card hsub
                rw [card_erase_of_mem (mem_erase.mpr ⟨(mem_erase.mp hw).1, hzW hwZ⟩),
                  card_erase_of_mem (hzW hzZ), hW] at hle
                have hrw := (hpz_card_bounds w hwZ).2.2.2.1
                omega
          omega
        have hP8 : P.card ≤ 8 := by omega
        omega
      -- Extract the 2nd triple T' through z
      have hti_z2 : (ti (M := M) z).card = 2 := by rw [ti_card, htd_eq2]
      obtain ⟨U₁, U₂, hU12, hUeq⟩ := card_eq_two.mp hti_z2
      have hzT : z ∈ T₁.1 ∨ z ∈ T₂.1 := by
        have hzW' := hzW hzZ; rw [hWeq] at hzW'
        rcases (show z = u₁ ∨ z = u₂ ∨ z = v₁ ∨ z = v₂ ∨ z = w₀ by simpa using hzW') with
          rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (by simp [hT1eq])
        · exact Or.inl (by simp [hT1eq])
        · exact Or.inr (by simp [hT2eq])
        · exact Or.inr (by simp [hT2eq])
        · exact (hzw0 rfl).elim
      have hT'ex : ∃ T' : ↑(Triples M), z ∈ T'.1 ∧ T' ≠ T₁ ∧ T' ≠ T₂ := by
        have hU1m : U₁ ∈ ti (M := M) z := hUeq ▸ mem_insert_self U₁ {U₂}
        have hU2m : U₂ ∈ ti (M := M) z := hUeq ▸ mem_insert_of_mem (mem_singleton_self U₂)
        have hzU1 : z ∈ U₁.1 := (mem_filter.mp hU1m).2
        have hzU2 : z ∈ U₂.1 := (mem_filter.mp hU2m).2
        rcases hzT with hz1 | hz2
        · have hz2' : z ∉ T₂.1 := fun h => notMem_empty z (hT12_inter ▸ mem_inter.mpr
            ⟨mem_erase.mpr ⟨fun e => hxZ (e ▸ hzZ), hz1⟩, mem_erase.mpr ⟨fun e => hxZ (e ▸ hzZ), h⟩⟩)
          have hT1in : T₁ ∈ ({U₁, U₂} : Finset ↑(Triples M)) := hUeq ▸ mem_filter.mpr ⟨mem_attach _ _, hz1⟩
          rcases (show T₁ = U₁ ∨ T₁ = U₂ by simpa using hT1in) with rfl | rfl
          · exact ⟨U₂, hzU2, hU12.symm, fun e => hz2' (e ▸ hzU2)⟩
          · exact ⟨U₁, hzU1, hU12, fun e => hz2' (e ▸ hzU1)⟩
        · have hz1' : z ∉ T₁.1 := fun h => notMem_empty z (hT12_inter ▸ mem_inter.mpr
            ⟨mem_erase.mpr ⟨fun e => hxZ (e ▸ hzZ), h⟩, mem_erase.mpr ⟨fun e => hxZ (e ▸ hzZ), hz2⟩⟩)
          have hT2in : T₂ ∈ ({U₁, U₂} : Finset ↑(Triples M)) := hUeq ▸ mem_filter.mpr ⟨mem_attach _ _, hz2⟩
          rcases (show T₂ = U₁ ∨ T₂ = U₂ by simpa using hT2in) with rfl | rfl
          · exact ⟨U₂, hzU2, fun e => hz1' (e ▸ hzU2), hU12.symm⟩
          · exact ⟨U₁, hzU1, fun e => hz1' (e ▸ hzU1), hU12⟩
      obtain ⟨T', hzT', hT'1, hT'2⟩ := hT'ex
      have hT'3 : T'.1.card = 3 := by
        have h3 : 3 ≤ T'.1.card := (mem_filter.mp T'.2).2
        have h4 : T'.1.card ≤ 4 := QuadFrame.maxSize hL T'.1 (QuadCore.subset hM (mem_filter.mp T'.2).1)
        have hne4 : T'.1.card ≠ 4 := fun h4' => by
          have hpos : 0 < (M.filter fun b => b.card = 4 ∧ z ∈ b).card :=
            card_pos.mpr ⟨T'.1, mem_filter.mpr ⟨(mem_filter.mp T'.2).1, h4', hzT'⟩⟩
          omega
        omega
      have hT'subZ : T'.1 \ {z} ⊆ Z := by
        intro w hw; obtain ⟨hwT', hwz⟩ := mem_sdiff.mp hw
        have hwz' : w ≠ z := by simpa using hwz
        have hwx : w ≠ x := fun e => by
          subst e
          have hmem : T' ∈ ({T₁, T₂} : Finset ↑(Triples M)) := htiEq ▸ mem_filter.mpr ⟨mem_attach _ _, hwT'⟩
          rcases (show T' = T₁ ∨ T' = T₂ by simpa using hmem) with rfl | rfl
          · exact hT'1 rfl
          · exact hT'2 rfl
        have hwY : w ∉ Y := fun hy => by
          have hyS : w ∈ (nb E z ∩ Y) ∪ Py := hSY_eq.symm ▸ hy
          rcases mem_union.mp hyS with hyE | hyP
          · exact lin_disj_pair_triple hL hM hwz'.symm hzT' hwT' (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hyE).1)).1
          · exact lin_disj_pair_triple hL hM hwz' hwT' hzT' (hPyM w hyP)
        have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
        by_contra hwZ
        have heq : w = wstar := by
          have : w ∈ W \ Z := mem_sdiff.mpr ⟨hwW, hwZ⟩
          rw [hwstar_eq] at this; exact mem_singleton.mp this
        subst heq
        exact lin_disj_pair_triple hL hM hwz'.symm hzT' hwT' (mem_sdiff.mp (mem_nb.mp hwstar_nb)).1
      exact ⟨hwstar_nb, hdegY4, hallY, htd_eq2, T', hzT', hT'1, hT'2, hT'3, hT'subZ⟩
    -- Pick zstar ∈ Z₂! Symmetric helper for zstar ∈ Ta (Ta ∈ {T₁, T₂})
    obtain ⟨zstar, hzstar⟩ := card_pos.mp hZ2_pos
    have hkill4 (a₁ a₂ b₁ b₂ : V) (Ta Tb : ↑(Triples M))
        (ha12 : a₁ ≠ a₂) (hb12 : b₁ ≠ b₂)
        (hTa_eq : Ta.1 = {x, a₁, a₂}) (hTb_eq : Tb.1 = {x, b₁, b₂})
        (hTa_ne_Tb : Ta ≠ Tb) (hTa_or : (Ta = T₁ ∧ Tb = T₂) ∨ (Ta = T₂ ∧ Tb = T₁))
        (hW_ab : W = {a₁, a₂, b₁, b₂, w₀})
        (hdisj_ab : ∀ w, w ∈ ({a₁, a₂} : B) → w ∈ ({b₁, b₂} : B) → False)
        (hw0_not_a : w₀ ∉ Ta.1) (hw0_not_b : w₀ ∉ Tb.1)
        (ha1Z2 : a₁ ∈ Z₂) : False := by
      obtain ⟨hws_nb, ha1Y4, hallY, ha1_td2, T', ha1T', hT'1, hT'2, hT'3, hT'subZ⟩ := hZ2_force a₁ ha1Z2
      have ha1Z : a₁ ∈ Z := (mem_filter.mp ha1Z2).1
      have hT'Ta : T' ≠ Ta := by rcases hTa_or with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
      have hT'Tb : T' ≠ Tb := by rcases hTa_or with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
      -- a₂ ∉ T' (linearity with Ta)
      have ha2_not_T' : a₂ ∉ T'.1 := fun h => by
        have hlin := QuadFrame.linear hL T'.1 (QuadCore.subset hM (mem_filter.mp T'.2).1)
          Ta.1 (QuadCore.subset hM (mem_filter.mp Ta.2).1) (fun e => hT'Ta (Subtype.ext e))
        have hsub : ({a₁, a₂} : B) ⊆ T'.1 ∩ Ta.1 := by
          intro w hw; rcases (show w = a₁ ∨ w = a₂ by simpa using hw) with rfl | rfl
          · exact mem_inter.mpr ⟨ha1T', by simp [hTa_eq]⟩
          · exact mem_inter.mpr ⟨h, by simp [hTa_eq]⟩
        have := card_le_card hsub; rw [card_pair ha12] at this; omega
      -- wstar ≠ a₁ (a₁ ∈ Z), wstar ≠ a₂ (since {a₁, wstar} ∈ E while a₁, a₂ ∈ Ta)
      have hws_ne_a1 : wstar ≠ a₁ := fun e => hwstarZ (e ▸ ha1Z)
      have hws_ne_a2 : wstar ≠ a₂ := fun e =>
        lin_disj_pair_triple hL hM (T := Ta) ha12 (by simp [hTa_eq]) (by simp [hTa_eq])
          (e ▸ (mem_sdiff.mp (mem_nb.mp hws_nb)).1)
      -- wstar ≠ w₀ (else T' \ {a₁} = {b₁, b₂}, violating linearity with Tb!)
      have hws_ne_w0 : wstar ≠ w₀ := by
        intro hws0
        have hsub : T'.1 \ {a₁} ⊆ {b₁, b₂} := by
          intro w hw; have hwZ := hT'subZ hw; have hwW := hzW hwZ; rw [hW_ab] at hwW
          have hwa1 : w ≠ a₁ := by simpa using (mem_sdiff.mp hw).2
          have hwa2 : w ≠ a₂ := fun h => ha2_not_T' (h ▸ (mem_sdiff.mp hw).1)
          have hww0 : w ≠ w₀ := fun h => hwstarZ ((hws0.trans h.symm) ▸ hwZ)
          rcases (show w = a₁ ∨ w = a₂ ∨ w = b₁ ∨ w = b₂ ∨ w = w₀ by simpa using hwW) with
            h | h | h | h | h
          · exact (hwa1 h).elim
          · exact (hwa2 h).elim
          · simp [h]
          · simp [h]
          · exact (hww0 h).elim
        have hlin := QuadFrame.linear hL T'.1 (QuadCore.subset hM (mem_filter.mp T'.2).1)
          Tb.1 (QuadCore.subset hM (mem_filter.mp Tb.2).1) (fun e => hT'Tb (Subtype.ext e))
        have hsubI : T'.1 \ {a₁} ⊆ T'.1 ∩ Tb.1 := fun w hw =>
          mem_inter.mpr ⟨(mem_sdiff.mp hw).1, by
            rcases (show w = b₁ ∨ w = b₂ by simpa using hsub hw) with rfl | rfl <;> simp [hTb_eq]⟩
        have := card_le_card hsubI
        rw [card_sdiff_of_subset (singleton_subset_iff.mpr ha1T'), hT'3, card_singleton] at this
        omega
      -- So wstar ∈ {b₁, b₂}! Write b_in for the other one in {b₁, b₂}!
      have hws_b : wstar = b₁ ∨ wstar = b₂ := by
        have hw := hwstarW; rw [hW_ab] at hw
        rcases (show wstar = a₁ ∨ wstar = a₂ ∨ wstar = b₁ ∨ wstar = b₂ ∨ wstar = w₀ by simpa using hw) with
          rfl | rfl | rfl | rfl | rfl
        · exact (hws_ne_a1 rfl).elim
        · exact (hws_ne_a2 rfl).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hws_ne_w0 rfl).elim
      let bin := if wstar = b₁ then b₂ else b₁
      have hbin_Tb : bin ∈ Tb.1 := by dsimp only [bin]; split_ifs <;> simp [hTb_eq]
      have hws_Tb : wstar ∈ Tb.1 := by rcases hws_b with rfl | rfl <;> simp [hTb_eq]
      have hbin_ne_ws : bin ≠ wstar := by
        dsimp only [bin]; rcases hws_b with rfl | rfl
        · simp [hb12.symm]
        · simp [hb12, hb12.symm]
      have hZ_eq4 : Z = {a₁, a₂, bin, w₀} := by
        ext w; constructor
        · intro hwZ
          have hwW := hzW hwZ; rw [hW_ab] at hwW
          have hwws : w ≠ wstar := fun e => hwstarZ (e ▸ hwZ)
          dsimp only [bin]
          rcases hws_b with hws1 | hws2
          · rw [if_pos hws1]
            rcases (show w = a₁ ∨ w = a₂ ∨ w = b₁ ∨ w = b₂ ∨ w = w₀ by simpa using hwW) with
              h | h | h | h | h
            · simp [h]
            · simp [h]
            · exact (hwws (h.trans hws1.symm)).elim
            · simp [h]
            · simp [h]
          · rw [if_neg (hws2 ▸ hb12.symm)]
            rcases (show w = a₁ ∨ w = a₂ ∨ w = b₁ ∨ w = b₂ ∨ w = w₀ by simpa using hwW) with
              h | h | h | h | h
            · simp [h]
            · simp [h]
            · simp [h]
            · exact (hwws (h.trans hws2.symm)).elim
            · simp [h]
        · intro hw
          have hwW : w ∈ W := by
            rw [hW_ab]; dsimp only [bin] at hw; split_ifs at hw
            · rcases (show w = a₁ ∨ w = a₂ ∨ w = b₂ ∨ w = w₀ by simpa using hw) with rfl | rfl | rfl | rfl <;> simp
            · rcases (show w = a₁ ∨ w = a₂ ∨ w = b₁ ∨ w = w₀ by simpa using hw) with rfl | rfl | rfl | rfl <;> simp
          have hwws : w ≠ wstar := by
            have ha1_not_b : a₁ ≠ wstar := hws_ne_a1.symm
            have ha2_not_b : a₂ ≠ wstar := hws_ne_a2.symm
            rcases (show w = a₁ ∨ w = a₂ ∨ w = bin ∨ w = w₀ by simpa using hw) with rfl | rfl | rfl | rfl
            · exact ha1_not_b
            · exact ha2_not_b
            · exact hbin_ne_ws
            · exact hws_ne_w0.symm
          by_contra hwZ
          have : w ∈ W \ Z := mem_sdiff.mpr ⟨hwW, hwZ⟩
          rw [hwstar_eq] at this; exact hwws (mem_singleton.mp this)
      -- T' \ {a₁} = {bin, w₀}!
      have hT'eq_bw : T'.1 \ {a₁} = {bin, w₀} := by
        have hsub : T'.1 \ {a₁} ⊆ {bin, w₀} := by
          intro w hw; have hwZ := hT'subZ hw; rw [hZ_eq4] at hwZ
          have hwa1 : w ≠ a₁ := by simpa using (mem_sdiff.mp hw).2
          have hwa2 : w ≠ a₂ := fun h => ha2_not_T' (h ▸ (mem_sdiff.mp hw).1)
          rcases (show w = a₁ ∨ w = a₂ ∨ w = bin ∨ w = w₀ by simpa using hwZ) with rfl | rfl | rfl | rfl
          · exact (hwa1 rfl).elim
          · exact (hwa2 rfl).elim
          · simp
          · simp
        have hbin_ne_w0 : bin ≠ w₀ := fun e => hw0_not_b (e ▸ hbin_Tb)
        exact eq_of_subset_of_card_le hsub (by
          rw [card_sdiff_of_subset (singleton_subset_iff.mpr ha1T'), hT'3, card_singleton, card_pair hbin_ne_w0])
      have hbin_T' : bin ∈ T'.1 := (mem_sdiff.mp (hT'eq_bw ▸ mem_insert_self bin {w₀})).1
      have hw0_T' : w₀ ∈ T'.1 := (mem_sdiff.mp (hT'eq_bw ▸ mem_insert_of_mem (mem_singleton_self w₀))).1
      -- Show Z₂ = {a₁}, so P.card = 5!
      have hZ2_eq1 : Z₂ = {a₁} := by
        ext w; simp only [mem_singleton]; constructor
        · intro hwZ2
          have hwZ : w ∈ Z := (mem_filter.mp hwZ2).1; rw [hZ_eq4] at hwZ
          rcases (show w = a₁ ∨ w = a₂ ∨ w = bin ∨ w = w₀ by simpa using hwZ) with hw1 | hw2 | hw3 | hw4
          · exact hw1
          · -- a₂ ∈ Z₂ ⇒ its 2nd triple T'' has T'' \ {a₂} = {bin, w₀}, sharing {bin, w₀} with T'!
            obtain ⟨_, _, _, _, T'', ha2T'', hT''1, hT''2, hT''3, hT''subZ⟩ := hZ2_force a₂ (hw2 ▸ hwZ2)
            have hT''Ta : T'' ≠ Ta := by rcases hTa_or with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
            have ha1_not_T'' : a₁ ∉ T''.1 := fun h => by
              have hlin := QuadFrame.linear hL T''.1 (QuadCore.subset hM (mem_filter.mp T''.2).1)
                Ta.1 (QuadCore.subset hM (mem_filter.mp Ta.2).1) (fun e => hT''Ta (Subtype.ext e))
              have hsub : ({a₁, a₂} : B) ⊆ T''.1 ∩ Ta.1 := by
                intro u hu; rcases (show u = a₁ ∨ u = a₂ by simpa using hu) with rfl | rfl
                · exact mem_inter.mpr ⟨h, by simp [hTa_eq]⟩
                · exact mem_inter.mpr ⟨ha2T'', by simp [hTa_eq]⟩
              have := card_le_card hsub; rw [card_pair ha12] at this; omega
            have hsub : T''.1 \ {a₂} ⊆ {bin, w₀} := by
              intro u hu; have huZ := hT''subZ hu; rw [hZ_eq4] at huZ
              have hua2 : u ≠ a₂ := by simpa using (mem_sdiff.mp hu).2
              have hua1 : u ≠ a₁ := fun e => ha1_not_T'' (e ▸ (mem_sdiff.mp hu).1)
              rcases (show u = a₁ ∨ u = a₂ ∨ u = bin ∨ u = w₀ by simpa using huZ) with h | h | h | h
              · exact (hua1 h).elim
              · exact (hua2 h).elim
              · simp [h]
              · simp [h]
            have hT''neT' : T'' ≠ T' := fun e => ha2_not_T' (e ▸ ha2T'')
            have hlin := QuadFrame.linear hL T''.1 (QuadCore.subset hM (mem_filter.mp T''.2).1)
              T'.1 (QuadCore.subset hM (mem_filter.mp T'.2).1) (fun e => hT''neT' (Subtype.ext e))
            have hsubI : T''.1 \ {a₂} ⊆ T''.1 ∩ T'.1 := fun u hu =>
              mem_inter.mpr ⟨(mem_sdiff.mp hu).1, by
                rcases (show u = bin ∨ u = w₀ by simpa using hsub hu) with h | h
                · exact h ▸ hbin_T'
                · exact h ▸ hw0_T'⟩
            have := card_le_card hsubI
            rw [card_sdiff_of_subset (singleton_subset_iff.mpr ha2T''), hT''3, card_singleton] at this
            omega
          · -- bin ∈ Z₂ ⇒ wstar ∈ nb E bin, impossible since bin, wstar ∈ Tb!
            have hws_bin := (hZ2_force bin (hw3 ▸ hwZ2)).1
            exact (lin_disj_pair_triple hL hM hbin_ne_ws hbin_Tb hws_Tb
              (mem_sdiff.mp (mem_nb.mp hws_bin)).1).elim
          · exact ((hZ2_props (hw4 ▸ hwZ2)).1 rfl).elim
        · rintro rfl; exact ha1Z2
      have hP5 : P.card = 5 := by rw [hP_eq_Z, hZ2_eq1, card_singleton]
      -- All 6 y ∈ Y have |used c A y| ≥ 5 (since |used c A a₁ ∩ used c A x| ≤ 2, as pc(a₁) ∩ used(x) = ∅ and td(a₁) = 2!)
      have h5 : 5 ≤ (((univ : Finset I) \ used c A x) ∪ ((univ : Finset I) \ used c A a₁)).card := by
        have hpc_disj : Disjoint (pc A a₁) (used c A x) := by
          rw [disjoint_left]; intro i hi hix
          obtain ⟨q, hqA, hzq, rfl⟩ := mem_pc.mp hi
          have hq_sub : pz a₁ ⊆ ai A a₁ := fun a ha =>
            mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).1, (mem_filter.mp ha).2⟩
          have heq : pz a₁ = ai A a₁ := eq_of_subset_of_card_le hq_sub
            (by rw [(mem_filter.mp ha1Z2).2]; exact (hZ2_props ha1Z2).2.1.le)
          have hq_mem : q ∈ pz a₁ := heq ▸ (mem_filter.mpr ⟨hqA, hzq⟩ : q ∈ ai A a₁)
          exact (mem_filter.mp (mem_filter.mp hq_mem).1).2.1 hix
        have hinter_le2 : (used c A a₁ ∩ used c A x).card ≤ 2 := by
          have hsub : used c A a₁ ∩ used c A x ⊆ tc c a₁ := fun i hi =>
            (mem_union.mp (mem_inter.mp hi).1).resolve_right
              (fun hp => disjoint_left.mp hpc_disj hp (mem_inter.mp hi).2)
          exact (card_le_card hsub).trans (by rw [tc_card hc]; exact ha1_td2.le)
        have hcompl := sdiff_union_sdiff_eq_sdiff_inter (used c A x) (used c A a₁)
        rw [hcompl, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
      have hcb := hcross_bound Y (Subset.refl Y) 5 (by omega)
        (fun y hy => h5.trans (card_le_card (hallY y hy)))
      rw [hY, hP5] at hcb -- gives ∑ z ∈ Z, (nb E z ∩ Y).card ≤ 11!
      -- Lower bound ∑ z ∈ Z, (nb E z ∩ Y).card ≥ 4 + 2 + 4 + 3 = 13!
      have ha1_ne_bin : a₁ ≠ bin := fun e => by
        have h := hdisj_ab a₁ (by simp) (by dsimp only [bin] at e; split_ifs at e <;> simp [e])
        exact h
      have ha2_ne_bin : a₂ ≠ bin := fun e => by
        have h := hdisj_ab a₂ (by simp) (by dsimp only [bin] at e; split_ifs at e <;> simp [e])
        exact h
      have ha1_ne_w0 : a₁ ≠ w₀ := fun e => hw0_not_a (e ▸ by simp [hTa_eq])
      have ha2_ne_w0 : a₂ ≠ w₀ := fun e => hw0_not_a (e ▸ by simp [hTa_eq])
      have hbin_ne_w0 : bin ≠ w₀ := fun e => hw0_not_b (e ▸ hbin_Tb)
      have hsum4 : ∑ z ∈ Z, (nb E z ∩ Y).card =
          (nb E a₁ ∩ Y).card + (nb E a₂ ∩ Y).card + (nb E bin ∩ Y).card + (nb E w₀ ∩ Y).card := by
        rw [hZ_eq4, sum_insert (by simp [ha12, ha1_ne_bin, ha1_ne_w0]),
          sum_insert (by simp [ha2_ne_bin, ha2_ne_w0]),
          sum_insert (by simp [hbin_ne_w0]), sum_singleton]; ring
      have hdeg_lb (z : V) (hz : z ∈ Z) (Sbad : B) (hsub : nb E z \ Y ⊆ Sbad) :
          5 - Sbad.card ≤ (nb E z ∩ Y).card := by
        have hsp := card_sdiff_add_card_inter (nb E z) Y
        rw [nb_card hrem2] at hsp; change (nb E z \ Y).card + (nb E z ∩ Y).card = rdeg M A z at hsp
        have hle := card_le_card hsub
        have hrz := (hpz_card_bounds z hz).2.2.2.1
        omega
      have ha2Z : a₂ ∈ Z := by rw [hZ_eq4]; simp
      have hbinZ : bin ∈ Z := by rw [hZ_eq4]; simp
      have hw0Z : w₀ ∈ Z := by rw [hZ_eq4]; simp
      have ha2_ge2 : 2 ≤ (nb E a₂ ∩ Y).card := by
        have h := hdeg_lb a₂ ha2Z {bin, w₀, wstar} (fun w hw => by
          obtain ⟨hwe, hwY⟩ := mem_sdiff.mp hw
          have hwx : w ≠ x := fun e => by
            subst e; have h' := mem_nb.mp hwe; rw [Finset.pair_comm] at h'; exact hzY ha2Z (mem_nb.mpr h')
          have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
          have hwa2 : w ≠ a₂ := (mem_pair_ne (mem_sdiff.mp (mem_nb.mp hwe)).1).symm
          have hwa1 : w ≠ a₁ := fun e => by
            subst e; exact hZ2_no_edge ha1Z2 ha2Z (by rw [Finset.pair_comm]; exact mem_nb.mp hwe)
          by_cases hwZ : w ∈ Z
          · rw [hZ_eq4] at hwZ
            rcases (show w = a₁ ∨ w = a₂ ∨ w = bin ∨ w = w₀ by simpa using hwZ) with rfl | rfl | rfl | rfl
            · exact (hwa1 rfl).elim
            · exact (hwa2 rfl).elim
            · simp
            · simp
          · have : w = wstar := mem_singleton.mp (hwstar_eq ▸ mem_sdiff.mpr ⟨hwW, hwZ⟩)
            simp [this])
        have hc3 : ({bin, w₀, wstar} : B).card ≤ 3 :=
          (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1)
        omega
      have hbin_ge4 : 4 ≤ (nb E bin ∩ Y).card := by
        have h := hdeg_lb bin hbinZ {a₂} (fun w hw => by
          obtain ⟨hwe, hwY⟩ := mem_sdiff.mp hw
          have hwx : w ≠ x := fun e => by
            subst e; have h' := mem_nb.mp hwe; rw [Finset.pair_comm] at h'; exact hzY hbinZ (mem_nb.mpr h')
          have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
          have hwbin : w ≠ bin := (mem_pair_ne (mem_sdiff.mp (mem_nb.mp hwe)).1).symm
          have hwa1 : w ≠ a₁ := fun e => by
            subst e; exact hZ2_no_edge ha1Z2 hbinZ (by rw [Finset.pair_comm]; exact mem_nb.mp hwe)
          have hww0 : w ≠ w₀ := fun e => by
            subst e; exact lin_disj_pair_triple hL hM hbin_ne_w0 hbin_T' hw0_T' (mem_sdiff.mp (mem_nb.mp hwe)).1
          have hwws : w ≠ wstar := fun e => by
            subst e; exact lin_disj_pair_triple hL hM hbin_ne_ws hbin_Tb hws_Tb (mem_sdiff.mp (mem_nb.mp hwe)).1
          by_cases hwZ : w ∈ Z
          · rw [hZ_eq4] at hwZ
            rcases (show w = a₁ ∨ w = a₂ ∨ w = bin ∨ w = w₀ by simpa using hwZ) with rfl | rfl | rfl | rfl
            · exact (hwa1 rfl).elim
            · simp
            · exact (hwbin rfl).elim
            · exact (hww0 rfl).elim
          · exact (hwws (mem_singleton.mp (hwstar_eq ▸ mem_sdiff.mpr ⟨hwW, hwZ⟩))).elim)
        rw [card_singleton] at h; omega
      have hw0_ge3 : 3 ≤ (nb E w₀ ∩ Y).card := by
        have h := hdeg_lb w₀ hw0Z {a₂, wstar} (fun w hw => by
          obtain ⟨hwe, hwY⟩ := mem_sdiff.mp hw
          have hwx : w ≠ x := fun e => by
            subst e; have h' := mem_nb.mp hwe; rw [Finset.pair_comm] at h'; exact hzY hw0Z (mem_nb.mpr h')
          have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
          have hww0 : w ≠ w₀ := (mem_pair_ne (mem_sdiff.mp (mem_nb.mp hwe)).1).symm
          have hwa1 : w ≠ a₁ := fun e => by
            subst e; exact hZ2_no_edge ha1Z2 hw0Z (by rw [Finset.pair_comm]; exact mem_nb.mp hwe)
          have hwbin : w ≠ bin := fun e => by
            subst e; exact lin_disj_pair_triple hL hM hbin_ne_w0.symm hw0_T' hbin_T' (mem_sdiff.mp (mem_nb.mp hwe)).1
          by_cases hwZ : w ∈ Z
          · rw [hZ_eq4] at hwZ
            rcases (show w = a₁ ∨ w = a₂ ∨ w = bin ∨ w = w₀ by simpa using hwZ) with rfl | rfl | rfl | rfl
            · exact (hwa1 rfl).elim
            · simp
            · exact (hwbin rfl).elim
            · exact (hww0 rfl).elim
          · have : w = wstar := mem_singleton.mp (hwstar_eq ▸ mem_sdiff.mpr ⟨hwW, hwZ⟩)
            simp [this])
        have hc2 : ({a₂, wstar} : B).card ≤ 2 := card_insert_le _ _
        omega
      omega
    have hdisj_uv : ∀ w, w ∈ ({u₁, u₂} : B) → w ∈ ({v₁, v₂} : B) → False :=
      fun w h1 h2 => notMem_empty w (hT12_inter ▸ mem_inter.mpr ⟨hT1er ▸ h1, hT2er ▸ h2⟩)
    have hzsW := hzW (mem_filter.mp hzstar).1; rw [hWeq] at hzsW
    rcases (show zstar = u₁ ∨ zstar = u₂ ∨ zstar = v₁ ∨ zstar = v₂ ∨ zstar = w₀ by simpa using hzsW) with
      h | h | h | h | h
    · exact hkill4 u₁ u₂ v₁ v₂ T₁ T₂ hu12 hv12 hT1eq hT2eq hT12 (Or.inl ⟨rfl, rfl⟩)
        hWeq hdisj_uv hw0_not_T1 hw0_not_T2 (h ▸ hzstar)
    · exact hkill4 u₂ u₁ v₁ v₂ T₁ T₂ hu12.symm hv12
        (by rw [hT1eq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
        hT2eq hT12 (Or.inl ⟨rfl, rfl⟩)
        (by rw [hWeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp⟩)
        (fun w h1 h2 => hdisj_uv w (by simpa [or_comm] using h1) h2)
        hw0_not_T1 hw0_not_T2 (h ▸ hzstar)
    · exact hkill4 v₁ v₂ u₁ u₂ T₂ T₁ hv12 hu12 hT2eq hT1eq hT12.symm (Or.inr ⟨rfl, rfl⟩)
        (by rw [hWeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp⟩)
        (fun w h1 h2 => hdisj_uv w h2 h1)
        hw0_not_T2 hw0_not_T1 (h ▸ hzstar)
    · exact hkill4 v₂ v₁ u₁ u₂ T₂ T₁ hv12.symm hu12
        (by rw [hT2eq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
        hT1eq hT12.symm (Or.inr ⟨rfl, rfl⟩)
        (by rw [hWeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp⟩)
        (fun w h1 h2 => hdisj_uv w h2 (by simpa [or_comm] using h1))
        hw0_not_T2 hw0_not_T1 (h ▸ hzstar)
    · exact (hZ2_props (h ▸ hzstar)).1 rfl
  · -- Case Z.card = 5: Z = W, Z₂ = ∅, P.card = 5!
    have hZW_eq : Z = W := eq_of_subset_of_card_le hzW (by rw [hW, hZc])
    have hZ2_empty : Z₂ = ∅ := by
      ext z; simp only [notMem_empty, iff_false]; intro hz
      obtain ⟨_, _, hrz5, _, _, _, Py, hPyY, hPyD, hPy2, _, _⟩ := hZ2_props hz
      have hsub : nb E z \ Y = ∅ := by
        ext w; simp only [mem_sdiff, notMem_empty, iff_false, not_and]
        intro hwe hwY
        have hwx : w ≠ x := fun e => by
          subst e; have h := mem_nb.mp hwe; rw [Finset.pair_comm] at h; exact hzY (mem_filter.mp hz).1 (mem_nb.mpr h)
        have hwZ : w ∈ Z := hZW_eq ▸ mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
        exact hZ2_no_edge hz hwZ (mem_nb.mp hwe)
      have hsp := card_sdiff_add_card_inter (nb E z) Y
      rw [nb_card hrem2, hsub, card_empty, zero_add] at hsp
      change (nb E z ∩ Y).card = rdeg M A z at hsp
      have hS_sub : (nb E z ∩ Y) ∪ Py ⊆ Y := union_subset inter_subset_right hPyY
      have hS_disj : Disjoint (nb E z ∩ Y) Py := disjoint_of_subset_left inter_subset_left hPyD.symm
      have := card_le_card hS_sub
      rw [card_union_of_disjoint hS_disj, hPy2, hY] at this
      omega
    have hP5 : P.card = 5 := by rw [hP_eq_Z, hZ2_empty, card_empty]
    -- Every z ∈ W has unique p_z ∈ pz z
    have hpz1 (z : V) (hz : z ∈ W) : (pz z).card = 1 := by
      have hzZ : z ∈ Z := hZW_eq ▸ hz
      have hb := hpz_card_bounds z hzZ
      have hne2 : (pz z).card ≠ 2 := fun h2 => notMem_empty z (hZ2_empty ▸ mem_filter.mpr ⟨hzZ, h2⟩)
      omega
    have hex_pz (z : V) (hz : z ∈ W) :
        ∃ y ∈ Y, ∃ col : I, (({y, z} : B), col) ∈ A ∧ col ∉ used c A x := by
      obtain ⟨p, hp⟩ := card_pos.mp (by rw [hpz1 z hz]; omega)
      obtain ⟨y, hy, _, hpA, hcol⟩ := hpz_info (hZW_eq ▸ hz) hp
      exact ⟨y, hy, p.2, hpA, hcol⟩
    choose fy hfy fcol hfA hfcol using hex_pz
    -- Edge in H = E[W] forces equal fcol and complementary 3-subsets!
    have hH_edge {z₁ z₂ : V} (hz₁ : z₁ ∈ W) (hz₂ : z₂ ∈ W) (he : ({z₁, z₂} : B) ∈ E) :
        fcol z₁ hz₁ = fcol z₂ hz₂ ∧
        (used c A z₁).card = 4 ∧ (used c A z₂).card = 4 ∧
        used c A z₁ ∩ used c A z₂ = {fcol z₁ hz₁} := by
      have hr₁ := (hpz_card_bounds z₁ (hZW_eq ▸ hz₁)).2.2.2.1
      have hr₂ := (hpz_card_bounds z₂ (hZW_eq ▸ hz₂)).2.2.2.1
      have h := z_edge_common_color hL hM hno6 hc hr6 hno63 hno62 hA hmin hrx hr₁ hr₂
        (mem_nb.mp (hfy z₁ hz₁)) (mem_nb.mp (hfy z₂ hz₂))
        (hfA z₁ hz₁) (hfA z₂ hz₂) (hfcol z₁ hz₁) (hfcol z₂ hz₂) he
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    -- H is triangle-free!
    have hH_tri {a b d : V} (ha : a ∈ W) (hb : b ∈ W) (hdW : d ∈ W)
        (hab : ({a, b} : B) ∈ E) (hbd : ({b, d} : B) ∈ E) (had : ({a, d} : B) ∈ E) : False := by
      obtain ⟨hc1, h4a, h4b, hiab⟩ := hH_edge ha hb hab
      obtain ⟨hc2, _, h4d, hibd⟩ := hH_edge hb hdW hbd
      obtain ⟨_, _, _, hiad⟩ := hH_edge ha hdW had
      set col := fcol a ha
      have hcol_a : col ∈ used c A a := mem_union_right _ (mem_pc.mpr ⟨_, hfA a ha, by simp, rfl⟩)
      have hcol_b : col ∈ used c A b := by rw [hc1]; exact mem_union_right _ (mem_pc.mpr ⟨_, hfA b hb, by simp, rfl⟩)
      have hcol_d : col ∈ used c A d := by rw [hc1, hc2]; exact mem_union_right _ (mem_pc.mpr ⟨_, hfA d hdW, by simp, rfl⟩)
      let Sa := (used c A a).erase col
      let Sb := (used c A b).erase col
      let Sd := (used c A d).erase col
      have hca : Sa.card = 3 := by rw [card_erase_of_mem hcol_a, h4a]
      have hcb' : Sb.card = 3 := by rw [card_erase_of_mem hcol_b, h4b]
      have hcd : Sd.card = 3 := by rw [card_erase_of_mem hcol_d, h4d]
      have hd1 : Disjoint Sa Sb := by
        rw [disjoint_left]; intro j h1 h2
        have hmem : j ∈ ({col} : Finset I) := hiab ▸ mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩
        exact (mem_erase.mp h1).1 (mem_singleton.mp hmem)
      have hd2 : Disjoint Sa Sd := by
        rw [disjoint_left]; intro j h1 h2
        have hmem : j ∈ ({col} : Finset I) := hiad ▸ mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩
        exact (mem_erase.mp h1).1 (mem_singleton.mp hmem)
      have hd3 : Disjoint Sb Sd := by
        rw [disjoint_left]; intro j h1 h2
        have hmem : j ∈ ({fcol b hb} : Finset I) := hibd ▸ mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩
        exact (mem_erase.mp h1).1 (hc1.trans (mem_singleton.mp hmem).symm).symm
      have htot := card_le_univ (Sa ∪ Sb ∪ Sd)
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd2, hd3⟩),
        card_union_of_disjoint hd1, hca, hcb', hcd, Fintype.card_fin] at htot
      omega
    -- Upper bound: e_E(W, Y) ≤ 17, hence ∑_{z ∈ W} deg_H(z) ≥ 8!
    have heWY_le17 : ∑ z ∈ W, (nb E z ∩ Y).card ≤ 17 := by
      have hcb := hcross_bound ∅ (empty_subset Y) 4 (le_refl 4) (fun _ h => (notMem_empty _ h).elim)
      rw [hZW_eq, hP5, card_empty] at hcb; omega
    have hdegH_sum : 8 ≤ ∑ z ∈ W, (nb E z ∩ W).card := by
      have htot : ∑ z ∈ W, ((nb E z ∩ W).card + (nb E z ∩ Y).card) ≥ 25 := by
        calc 25 = ∑ _z ∈ W, 5 := by rw [sum_const, smul_eq_mul, hW]
          _ ≤ ∑ z ∈ W, rdeg M A z := sum_le_sum fun z hz => (hpz_card_bounds z (hZW_eq ▸ hz)).2.2.2.1
          _ = ∑ z ∈ W, ((nb E z ∩ W).card + (nb E z ∩ Y).card) := by
            refine sum_congr rfl fun z hz => ?_
            have hsp := card_sdiff_add_card_inter (nb E z) Y
            rw [nb_card hrem2] at hsp; change (nb E z \ Y).card + (nb E z ∩ Y).card = rdeg M A z at hsp
            have heq : nb E z \ Y = nb E z ∩ W := by
              ext w; simp only [mem_sdiff, mem_inter, W, mem_univ, true_and, mem_insert, not_or]
              constructor
              · rintro ⟨hwe, hwY⟩
                have hwx : w ≠ x := fun e => by
                  subst e; have h := mem_nb.mp hwe; rw [Finset.pair_comm] at h; exact hzY (hZW_eq ▸ hz) (mem_nb.mpr h)
                exact ⟨hwe, hwx, hwY⟩
              · rintro ⟨hwe, _, hwY⟩; exact ⟨hwe, hwY⟩
            rw [heq] at hsp; exact hsp.symm
      rw [sum_add_distrib] at htot; omega
    -- Pick a ∈ W with deg_H(a) ≥ 2
    have hex_a : ∃ a : V, ∃ ha : a ∈ W, 2 ≤ (nb E a ∩ W).card := by
      by_contra hno; push Not at hno
      have hle : ∑ z ∈ W, (nb E z ∩ W).card ≤ ∑ _z ∈ W, 1 :=
        sum_le_sum fun z hz => Nat.lt_succ_iff.mp (hno z hz)
      rw [sum_const, smul_eq_mul, hW] at hle; omega
    obtain ⟨a, haW, ha_deg2⟩ := hex_a
    set col := fcol a haW
    let K := W.filter (fun z => ∃ hz : z ∈ W, fcol z hz = col)
    have hK_sub : K ⊆ W := filter_subset _ _
    have hK_closed : ∀ z ∈ K, nb E z ∩ W ⊆ K := by
      intro z hz w hw
      obtain ⟨hzW', _, hcz⟩ := mem_filter.mp hz
      obtain ⟨hwe, hwW⟩ := mem_inter.mp hw
      exact mem_filter.mpr ⟨hwW, hwW, (hH_edge hzW' hwW (mem_nb.mp hwe)).1.symm.trans hcz⟩
    have haK : a ∈ K := mem_filter.mpr ⟨haW, haW, rfl⟩
    have hK_ge3 : 3 ≤ K.card := by
      have hsub : insert a (nb E a ∩ W) ⊆ K := insert_subset_iff.mpr ⟨haK, hK_closed a haK⟩
      have ha_not : a ∉ nb E a ∩ W := fun h => not_self_nb a (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h).1)).1)
      have := card_le_card hsub; rw [card_insert_of_notMem ha_not] at this; omega
    have hK_le5 : K.card ≤ 5 := by rw [← hW]; exact card_le_card hK_sub
    by_cases hK5 : K.card = 5
    · -- Case 5A: ALL 5 vertices of W share color `col` ⇒ M_col covers 10 vertices ⇒ csz c col = 0!
      have hKW : K = W := eq_of_subset_of_card_le hK_sub (by rw [hW, hK5])
      have hcol_all : ∀ z (hz : z ∈ W), fcol z hz = col := fun z hz => by
        have : z ∈ K := hKW ▸ hz
        obtain ⟨_, hz', h⟩ := mem_filter.mp this; exact h
      -- The 5 endpoints fy z hz in Y are pairwise distinct (disjoint pairs in color col!)
      have hfy_inj : ∀ z₁ (h₁ : z₁ ∈ W) z₂ (h₂ : z₂ ∈ W), fy z₁ h₁ = fy z₂ h₂ → z₁ = z₂ := by
        intro z₁ h₁ z₂ h₂ heq
        by_contra hne
        have hp1 : (({fy z₁ h₁, z₁} : B), col) ∈ A := hcol_all z₁ h₁ ▸ hfA z₁ h₁
        have hp2 : (({fy z₂ h₂, z₂} : B), col) ∈ A := hcol_all z₂ h₂ ▸ hfA z₂ h₂
        have hpeq_ne : (({fy z₁ h₁, z₁} : B), col) ≠ (({fy z₂ h₂, z₂} : B), col) := fun e => by
          have hpair : ({fy z₁ h₁, z₁} : B) = {fy z₂ h₂, z₂} := congrArg Prod.fst e
          have hmem : z₁ ∈ ({fy z₂ h₂, z₂} : B) := hpair ▸ by simp
          rcases (show z₁ = fy z₂ h₂ ∨ z₁ = z₂ by simpa using hmem) with h | h
          · exact hzY (hZW_eq ▸ h₁) (h ▸ hfy z₂ h₂)
          · exact hne h
        exact disjoint_left.mp ((hA.2 _ hp1 _ hp2 hpeq_ne).2 rfl)
          (show fy z₁ h₁ ∈ ({fy z₁ h₁, z₁} : B) by simp)
          (show fy z₁ h₁ ∈ ({fy z₂ h₂, z₂} : B) by rw [heq]; simp)
      -- Pick a triple T ∈ cblk c col (exists by csz_pos_of_no6!)
      obtain ⟨T, hT⟩ := card_pos.mp (csz_pos_of_no6 hc hno6 col)
      have hcT : c T = col := (mem_filter.mp hT).2
      -- T is disjoint from {x} ∪ W ∪ (W.attach.image (fun z => fy z.1 z.2))!
      let Y5 := W.attach.image (fun z => fy z.1 z.2)
      have hY5_sub : Y5 ⊆ Y := fun y hy => by
        obtain ⟨z, _, rfl⟩ := mem_image.mp hy; exact hfy z.1 z.2
      have hY5_card : Y5.card = 5 := by
        rw [card_image_of_injective _ (fun a b h => Subtype.ext (hfy_inj a.1 a.2 b.1 b.2 h)), card_attach, hW]
      have hT_sub : T.1 ⊆ Y \ Y5 := by
        intro v hvT
        have hvx : v ≠ x := fun e => hfcol a haW (mem_union_left _ (mem_tc.mpr ⟨T, e ▸ hvT, hcT⟩))
        have hvW : v ∉ W := fun hvW =>
          disjoint_left.mp ((hA.1 _ (hcol_all v hvW ▸ hfA v hvW)).2 T hcT) hvT (by simp)
        have hvY : v ∈ Y := by
          by_contra hvY'
          exact hvW (mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY']⟩)
        have hvY5 : v ∉ Y5 := fun hv => by
          obtain ⟨z, _, rfl⟩ := mem_image.mp hv
          exact disjoint_left.mp ((hA.1 _ (hcol_all z.1 z.2 ▸ hfA z.1 z.2)).2 T hcT) hvT (by simp)
        exact mem_sdiff.mpr ⟨hvY, hvY5⟩
      have hle := card_le_card hT_sub
      rw [card_sdiff_of_subset hY5_sub, hY, hY5_card] at hle
      have hT3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2
      omega
    · -- Case 5B: 3 ≤ K.card ≤ 4!
      have hK_no_out : ∀ z ∈ W \ K, nb E z ∩ W ⊆ W \ K := by
        intro z hz w hw
        obtain ⟨hwe, hwW⟩ := mem_inter.mp hw
        refine mem_sdiff.mpr ⟨hwW, fun hwK => ?_⟩
        have hzK : z ∈ K := hK_closed w hwK (mem_inter.mpr ⟨mem_nb.mpr (by rw [Finset.pair_comm]; exact mem_nb.mp hwe), (mem_sdiff.mp hz).1⟩)
        exact (mem_sdiff.mp hz).2 hzK
      -- Every vertex in a triangle-free graph on m vertices has ∑ deg ≤ 2 * (m/2) * ((m+1)/2)
      -- Specifically if K.card = 3: sum over K ≤ 4, sum over W \ K (size 2) ≤ 2, total ≤ 6 < 8!
      have hK4 : K.card = 4 := by
        by_contra hne
        have hK3 : K.card = 3 := by omega
        have hWK2 : (W \ K).card = 2 := by rw [card_sdiff_of_subset hK_sub, hW, hK3]
        have hsum_WK : ∑ z ∈ W \ K, (nb E z ∩ W).card ≤ 2 := by
          calc ∑ z ∈ W \ K, (nb E z ∩ W).card
              ≤ ∑ _z ∈ W \ K, 1 := sum_le_sum fun z hz => by
                have hsub : nb E z ∩ W ⊆ (W \ K).erase z := fun w hw =>
                  mem_erase.mpr ⟨(mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hw).1)).1).symm, hK_no_out z hz hw⟩
                have := card_le_card hsub; rw [card_erase_of_mem hz, hWK2] at this; exact this
            _ = 2 := by rw [sum_const, smul_eq_mul, hWK2, mul_one]
        have hsum_K : ∑ z ∈ K, (nb E z ∩ W).card ≤ 4 := by
          obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (nb E a ∩ W).card)
          have hsub : nb E a ∩ W ⊆ K.erase a := fun w hw =>
            mem_erase.mpr ⟨(mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hw).1)).1).symm, hK_closed a haK hw⟩
          have ha_le2 : (nb E a ∩ W).card ≤ 2 := by
            have := card_le_card hsub; rw [card_erase_of_mem haK, hK3] at this; exact this
          have hKa_eq : nb E a ∩ W = K.erase a := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem haK, hK3]; omega)
          rw [← add_sum_erase K _ haK]
          have hother : ∑ z ∈ K.erase a, (nb E z ∩ W).card ≤ 2 := by
            calc _ ≤ ∑ _z ∈ K.erase a, 1 := sum_le_sum fun z hz => by
                  have hsubz : nb E z ∩ W ⊆ {a} := fun w hw => by
                    rw [mem_singleton]; by_contra hwa
                    have hwK : w ∈ K := hK_closed z (mem_erase.mp hz).2 hw
                    have hw_er : w ∈ K.erase a := mem_erase.mpr ⟨hwa, hwK⟩
                    have hza : ({a, z} : B) ∈ E := mem_nb.mp (mem_inter.mp (hKa_eq.symm ▸ hz)).1
                    have hwa' : ({a, w} : B) ∈ E := mem_nb.mp (mem_inter.mp (hKa_eq.symm ▸ hw_er)).1
                    exact hH_tri haW (hK_sub (mem_erase.mp hz).2) (hK_sub hwK) hza (mem_nb.mp (mem_inter.mp hw).1) hwa'
                  exact (card_le_card hsubz).trans (by simp)
              _ = 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem haK, hK3, mul_one]
          omega
        have htot : ∑ z ∈ W, (nb E z ∩ W).card =
            ∑ z ∈ K, (nb E z ∩ W).card + ∑ z ∈ W \ K, (nb E z ∩ W).card := by
          rw [← sum_sdiff hK_sub]; ring
        omega
      -- K.card = 4, (W \ K).card = 1!
      have hWK1 : (W \ K).card = 1 := by rw [card_sdiff_of_subset hK_sub, hW, hK4]
      have hsum_WK0 : ∑ z ∈ W \ K, (nb E z ∩ W).card = 0 := by
        apply sum_eq_zero; intro z hz
        have hsub : nb E z ∩ W ⊆ (W \ K).erase z := fun w hw =>
          mem_erase.mpr ⟨(mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hw).1)).1).symm, hK_no_out z hz hw⟩
        have := card_le_card hsub; rw [card_erase_of_mem hz, hWK1] at this; omega
      have hsum_K_ge8 : 8 ≤ ∑ z ∈ K, (nb E z ∩ W).card := by
        have htot : ∑ z ∈ W, (nb E z ∩ W).card =
            ∑ z ∈ K, (nb E z ∩ W).card + ∑ z ∈ W \ K, (nb E z ∩ W).card := by
          rw [← sum_sdiff hK_sub]; ring
        omega
      -- Pick b ∈ nb E a ∩ W! Notice K has size 4 and is triangle-free with ∑ deg ≥ 8, so every z ∈ K has deg = 2!
      obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (nb E a ∩ W).card)
      have hbW : b ∈ W := (mem_inter.mp hb).2
      have habE : ({a, b} : B) ∈ E := mem_nb.mp (mem_inter.mp hb).1
      have hdeg_le2 (z : V) (hzK : z ∈ K) : (nb E z ∩ W).card = 2 := by
        -- Actually in any 4-vertex triangle-free graph, if some vertex has deg 3 then its 3 nbrs are independent (deg ≤ 1 each), sum ≤ 3 + 3 = 6 < 8!
        have hle2_all : ∀ u ∈ K, (nb E u ∩ W).card ≤ 2 := by
          intro u huK
          by_contra hgt2
          have hu_sub : nb E u ∩ W ⊆ K.erase u := fun w hw =>
            mem_erase.mpr ⟨(mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hw).1)).1).symm, hK_closed u huK hw⟩
          have hu3 : (nb E u ∩ W).card = 3 := by
            have := card_le_card hu_sub; rw [card_erase_of_mem huK, hK4] at this; omega
          have hu_eq : nb E u ∩ W = K.erase u := eq_of_subset_of_card_le hu_sub (by rw [card_erase_of_mem huK, hK4, hu3])
          have hsum_le6 : ∑ v ∈ K, (nb E v ∩ W).card ≤ 6 := by
            rw [← add_sum_erase K _ huK, hu3]
            have hother : ∑ v ∈ K.erase u, (nb E v ∩ W).card ≤ 3 := by
              calc _ ≤ ∑ _v ∈ K.erase u, 1 := sum_le_sum fun v hv => by
                    have hsubv : nb E v ∩ W ⊆ {u} := fun w hw => by
                      rw [mem_singleton]; by_contra hwu
                      have hwK : w ∈ K := hK_closed v (mem_erase.mp hv).2 hw
                      have huv : ({u, v} : B) ∈ E := mem_nb.mp (mem_inter.mp (hu_eq.symm ▸ hv)).1
                      have huw : ({u, w} : B) ∈ E := mem_nb.mp (mem_inter.mp (hu_eq.symm ▸ mem_erase.mpr ⟨hwu, hwK⟩)).1
                      exact hH_tri (hK_sub huK) (hK_sub (mem_erase.mp hv).2) (hK_sub hwK) huv (mem_nb.mp (mem_inter.mp hw).1) huw
                    exact (card_le_card hsubv).trans (by simp)
                _ = 3 := by rw [sum_const, smul_eq_mul, card_erase_of_mem huK, hK4, mul_one]
            omega
          omega
        by_contra hne
        have hlt : (nb E z ∩ W).card ≤ 1 := by have := hle2_all z hzK; omega
        have hsum_lt : ∑ u ∈ K, (nb E u ∩ W).card ≤ 7 := by
          rw [← add_sum_erase K _ hzK]
          have hother : ∑ u ∈ K.erase z, (nb E u ∩ W).card ≤ 6 := by
            calc _ ≤ ∑ _u ∈ K.erase z, 2 := sum_le_sum fun u hu => hle2_all u (mem_erase.mp hu).2
              _ = 6 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hzK, hK4]
          omega
        omega
      -- Now {a, b} ∈ E(H) gives used(a) \ {col} and used(b) \ {col} complementary 3-subsets of Fin 7 \ {col}!
      obtain ⟨hcab, h4a, h4b, hiab⟩ := hH_edge haW hbW habE
      have hcol_a : col ∈ used c A a := mem_union_right _ (mem_pc.mpr ⟨_, hfA a haW, by simp, rfl⟩)
      have hcol_b : col ∈ used c A b := by
        change fcol a haW ∈ used c A b; rw [hcab]
        exact mem_union_right _ (mem_pc.mpr ⟨_, hfA b hbW, by simp, rfl⟩)
      have hFa_card : ((univ : Finset I) \ used c A a).card = 3 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, h4a]
      have hFb_card : ((univ : Finset I) \ used c A b).card = 3 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, h4b]
      have hFa_eq : (univ : Finset I) \ used c A a = (used c A b).erase col := by
        apply eq_of_subset_of_card_le
        · intro i hi
          have hia : i ∉ used c A a := (mem_sdiff.mp hi).2
          have hun := no_add hA hmin habE
          have hm : i ∈ used c A a ∪ used c A b := by rw [hun]; exact mem_univ i
          exact mem_erase.mpr ⟨fun e => hia (e ▸ hcol_a), (mem_union.mp hm).resolve_left hia⟩
        · rw [card_erase_of_mem hcol_b, h4b, hFa_card]
      have hFb_eq : (univ : Finset I) \ used c A b = (used c A a).erase col := by
        apply eq_of_subset_of_card_le
        · intro i hi
          have hib : i ∉ used c A b := (mem_sdiff.mp hi).2
          have hun := no_add hA hmin habE
          have hm : i ∈ used c A a ∪ used c A b := by rw [hun]; exact mem_univ i
          exact mem_erase.mpr ⟨fun e => hib (e ▸ hcol_b), (mem_union.mp hm).resolve_right hib⟩
        · rw [card_erase_of_mem hcol_a, h4a, hFb_card]
      -- Since used c A x ⊆ (univ \ {col}) = F(a) ∪ F(b) has size 3, one of F(a) ∩ used x or F(b) ∩ used x has size ≥ 2!
      have hpart : used c A x ⊆ ((univ : Finset I) \ used c A a) ∪ ((univ : Finset I) \ used c A b) := by
        intro i hi
        have hic : i ≠ col := fun e => hfcol a haW (by change col ∈ used c A x; exact e ▸ hi)
        rw [hFa_eq, hFb_eq]
        have hun := no_add hA hmin habE
        have hm : i ∈ used c A a ∪ used c A b := by rw [hun]; exact mem_univ i
        rcases mem_union.mp hm with h | h
        · exact mem_union_right _ (mem_erase.mpr ⟨hic, h⟩)
        · exact mem_union_left _ (mem_erase.mpr ⟨hic, h⟩)
      have hge2_ab : 2 ≤ (((univ : Finset I) \ used c A a) ∩ used c A x).card ∨
          2 ≤ (((univ : Finset I) \ used c A b) ∩ used c A x).card := by
        have hsub : used c A x ⊆ (((univ : Finset I) \ used c A a) ∩ used c A x) ∪
            (((univ : Finset I) \ used c A b) ∩ used c A x) := fun i hi => by
          rcases mem_union.mp (hpart hi) with h | h
          · exact mem_union_left _ (mem_inter.mpr ⟨h, hi⟩)
          · exact mem_union_right _ (mem_inter.mpr ⟨h, hi⟩)
        have hle := (card_le_card hsub).trans (card_union_le _ _)
        rw [hux3] at hle; omega
      -- Helper: if u ∈ K has 2 ≤ |(univ \ used u) ∩ used x|, then u hits ≥ 4 vertices of Y with |used y| ≥ 6 ⇒ contradiction!
      have hkill_u (u : V) (huK : u ∈ K)
          (h2 : 2 ≤ (((univ : Finset I) \ used c A u) ∩ used c A x).card) : False := by
        have huW : u ∈ W := hK_sub huK
        have hdegW2 : (nb E u ∩ W).card = 2 := hdeg_le2 u huK
        have hdegY_ge3 : 3 ≤ (nb E u ∩ Y).card := by
          have hsp := card_sdiff_add_card_inter (nb E u) Y
          rw [nb_card hrem2] at hsp; change (nb E u \ Y).card + (nb E u ∩ Y).card = rdeg M A u at hsp
          have heq : nb E u \ Y = nb E u ∩ W := by
            ext w; simp only [mem_sdiff, mem_inter, W, mem_univ, true_and, mem_insert, not_or]
            constructor
            · rintro ⟨hwe, hwY⟩
              have hwx : w ≠ x := fun e => by
                subst e; have h := mem_nb.mp hwe; rw [Finset.pair_comm] at h; exact hzY (hZW_eq ▸ huW) (mem_nb.mpr h)
              exact ⟨hwe, hwx, hwY⟩
            · rintro ⟨hwe, _, hwY⟩; exact ⟨hwe, hwY⟩
          rw [heq] at hsp
          have hru := (hpz_card_bounds u (hZW_eq ▸ huW)).2.2.2.1; omega
        let Su := insert (fy u huW) (nb E u ∩ Y)
        have hfy_not : fy u huW ∉ nb E u ∩ Y := fun h =>
          (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h).1)).2
            (mem_image.mpr ⟨({fy u huW, u}, fcol u huW), hfA u huW, Finset.pair_comm (fy u huW) u⟩)
        have hSu_sub : Su ⊆ Y := insert_subset_iff.mpr ⟨hfy u huW, inter_subset_right⟩
        have hSu_ge4 : 4 ≤ Su.card := by rw [card_insert_of_notMem hfy_not]; omega
        have h6 : 6 ≤ (((univ : Finset I) \ used c A x) ∪ ((univ : Finset I) \ used c A u)).card := by
          have hdisj : Disjoint ((univ : Finset I) \ used c A x) (((univ : Finset I) \ used c A u) ∩ used c A x) := by
            rw [disjoint_left]; intro i h1 h2; exact (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
          have hsub : ((univ : Finset I) \ used c A x) ∪ (((univ : Finset I) \ used c A u) ∩ used c A x) ⊆
              ((univ : Finset I) \ used c A x) ∪ ((univ : Finset I) \ used c A u) :=
            union_subset_union_right inter_subset_left
          have hle := card_le_card hsub
          rw [card_union_of_disjoint hdisj, card_sdiff_of_subset (subset_univ _), card_univ,
            Fintype.card_fin, hux3] at hle
          omega
        have hSu_used : ∀ y ∈ Su, 6 ≤ (used c A y).card := fun y hy => by
          refine h6.trans (card_le_card fun i hi => ?_)
          rcases mem_insert.mp hy with rfl | hyE
          · rcases mem_union.mp hi with hix | hiu
            · have hun := hfull (fy u huW) (hfy u huW)
              have hm : i ∈ used c A x ∪ used c A (fy u huW) := by rw [hun]; exact mem_univ i
              exact (mem_union.mp hm).resolve_left (mem_sdiff.mp hix).2
            · have hun := recolor_used_univ hA hmin (mem_nb.mp (hfy u huW)) (hfA u huW) (hfcol u huW)
              have hm : i ∈ used c A (fy u huW) ∪ used c A u := by rw [hun]; exact mem_univ i
              exact (mem_union.mp hm).resolve_right (mem_sdiff.mp hiu).2
          · obtain ⟨hyEu, hyY⟩ := mem_inter.mp hyE
            rcases mem_union.mp hi with hix | hiu
            · have hun := hfull y hyY
              have hm : i ∈ used c A x ∪ used c A y := by rw [hun]; exact mem_univ i
              exact (mem_union.mp hm).resolve_left (mem_sdiff.mp hix).2
            · have hun := no_add hA hmin (mem_nb.mp hyEu)
              have hm : i ∈ used c A u ∪ used c A y := by rw [hun]; exact mem_univ i
              exact (mem_union.mp hm).resolve_left (mem_sdiff.mp hiu).2
        have hcb := hcross_bound Su hSu_sub 6 (by omega) hSu_used
        rw [hZW_eq, hP5] at hcb -- gives ∑ z ∈ W, (nb E z ∩ Y).card + 2 * Su.card ≤ 17 ⇒ ≤ 9!
        -- Meanwhile ∑_{z ∈ W} deg_H(z) = 8, so ∑_{z ∈ W} (nb E z ∩ Y).card ≥ 25 - 8 = 17!
        have hsum_K8 : ∑ z ∈ K, (nb E z ∩ W).card = 8 := by
          calc ∑ z ∈ K, (nb E z ∩ W).card = ∑ _z ∈ K, 2 := sum_congr rfl fun z hz => hdeg_le2 z hz
            _ = 8 := by rw [sum_const, smul_eq_mul, hK4]
        have hsum_W8 : ∑ z ∈ W, (nb E z ∩ W).card = 8 := by
          have htot : ∑ z ∈ W, (nb E z ∩ W).card =
              ∑ z ∈ K, (nb E z ∩ W).card + ∑ z ∈ W \ K, (nb E z ∩ W).card := by
            rw [← sum_sdiff hK_sub]; ring
          omega
        have htot25 : 25 ≤ ∑ z ∈ W, ((nb E z ∩ W).card + (nb E z ∩ Y).card) := by
          calc 25 = ∑ _z ∈ W, 5 := by rw [sum_const, smul_eq_mul, hW]
            _ ≤ ∑ z ∈ W, rdeg M A z := sum_le_sum fun z hz => (hpz_card_bounds z (hZW_eq ▸ hz)).2.2.2.1
            _ = _ := by
              refine sum_congr rfl fun z hz => ?_
              have hsp := card_sdiff_add_card_inter (nb E z) Y
              rw [nb_card hrem2] at hsp; change (nb E z \ Y).card + (nb E z ∩ Y).card = rdeg M A z at hsp
              have heq : nb E z \ Y = nb E z ∩ W := by
                ext w; simp only [mem_sdiff, mem_inter, W, mem_univ, true_and, mem_insert, not_or]
                constructor
                · rintro ⟨hwe, hwY⟩
                  have hwx : w ≠ x := fun e => by
                    subst e; have h := mem_nb.mp hwe; rw [Finset.pair_comm] at h; exact hzY (hZW_eq ▸ hz) (mem_nb.mpr h)
                  exact ⟨hwe, hwx, hwY⟩
                · rintro ⟨hwe, _, hwY⟩; exact ⟨hwe, hwY⟩
              rw [heq] at hsp; exact hsp.symm
        rw [sum_add_distrib] at htot25
        omega
      rcases hge2_ab with h2a | h2b
      · exact hkill_u a haK h2a
      · exact hkill_u b (hK_closed a haK hb) h2b

private lemma step2_no_rdeg6_td_le1 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6)
    {c : Paint M 7} (hc : Proper c)
    (hbal : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c')
    (hr6 : ∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) → ∀ v, rdeg M D v ≤ 6)
    (hno63 : ∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 3 → False)
    (hno62 : ∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 2 → False)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hrx : rdeg M A x = 6) (hax1 : ac A x = 1) (htx1 : td M x ≤ 1) : False := by
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun _ he => pair2 (mem_sdiff.mp he).1
  have hux_le2 : (used c A x).card ≤ 2 := by rw [used_card hc hA]; omega
  let E := remaining M A
  let Y := nb E x
  let W := (univ : B) \ insert x Y
  let R := (Triples M).attach.filter (fun b => c b ∉ used c A x)
  let P := A.filter (fun p => p.2 ∉ used c A x ∧ (p.1 ∩ Y).Nonempty)
  have hY : Y.card = 6 := by change (nb E x).card = 6; rw [nb_card hrem2]; exact hrx
  have hxY : x ∉ Y := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  have hW : W.card = 5 := by
    change ((univ : B) \ insert x Y).card = 5
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_insert_of_notMem hxY, hY]
  have hxW : x ∉ W := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
  have hfull (y : V) (hy : y ∈ Y) : used c A x ∪ used c A y = univ :=
    no_add hA hmin (mem_nb.mp hy)
  have hblock (p : Entry) (hp : p ∈ P) :
      ∃ y ∈ Y, ∃ z ∈ W, p.1 = {y, z} ∧ 5 ≤ rdeg M A z ∧ 6 ≤ pd M z ∧ 1 ≤ ac A z ∧ ac A z ≤ 2 := by
    obtain ⟨hpA, hip, hne⟩ := mem_filter.mp hp
    exact p_endpoint_in_W_of_rdeg6 hL hM hno6 hc hr6 hno63 hno62 hA hmin hrx (by omega) hpA hip hne
  have hsumP : (∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ Y).card) = P.card := by
    calc
      _ = ∑ p ∈ A.filter (fun p => p.2 ∉ used c A x),
          (if (p.1 ∩ Y).Nonempty then (p.1 ∩ Y).card else 0) := by
        refine sum_congr rfl fun p _ => ?_
        split_ifs with hp
        · rfl
        · rw [not_nonempty_iff_eq_empty.mp hp, card_empty]
      _ = ∑ p ∈ P, (p.1 ∩ Y).card := by rw [← sum_filter, filter_filter]
      _ = P.card := by
        calc _ = ∑ _p ∈ P, 1 := by
              refine sum_congr rfl fun p hp => ?_
              obtain ⟨y, hy, z, hz, he, _⟩ := hblock p hp
              have hzY : z ∉ Y := fun h => (mem_sdiff.mp hz).2 (mem_insert_of_mem h)
              have eq : p.1 ∩ Y = {y} := by ext w; simp [he, hy, hzY]
              rw [eq, card_singleton]
          _ = P.card := by simp
  have hP_ge5 : 5 ≤ P.card := by
    have hmass := used_cover_mass_R hL hM x Y (by omega) hfull
    obtain ⟨hR, _, _⟩ := used_cover_stats hL hM x Y hfull
    rw [hsumP, used_card hc hA, hax1, hY, show Nat.choose 6 2 = 15 by decide] at hmass
    change R.card + td M x ≤ 13 at hR
    change (7 - (td M x + 1)) * 6 * 2 ≤ 15 + 3 * R.card + 2 * P.card at hmass
    interval_cases td M x <;> omega
  let Z := P.biUnion (fun p => p.1 \ Y)
  have hzstep (z : V) (hz : z ∈ Z) :
      ∃ y ∈ Y, ∃ col : I, (({y, z} : B), col) ∈ A ∧ col ∉ used c A x ∧ z ∈ W ∧
        5 ≤ rdeg M A z ∧ 6 ≤ pd M z ∧ 1 ≤ ac A z ∧ ac A z ≤ 2 := by
    obtain ⟨p, hp, hzp⟩ := mem_biUnion.mp hz
    obtain ⟨y, hy, w, hw, he, hrw, hdw, haw1, haw2⟩ := hblock p hp
    have hzw : z = w := by
      have h1 := (mem_sdiff.mp hzp).1; rw [he] at h1
      exact (show z = y ∨ z = w by simpa using h1).resolve_left (fun e => (mem_sdiff.mp hzp).2 (e ▸ hy))
    subst hzw
    exact ⟨y, hy, p.2, by simpa [← he] using (mem_filter.mp hp).1, (mem_filter.mp hp).2.1,
      hw, hrw, hdw, haw1, haw2⟩
  have hzW : Z ⊆ W := fun z hz => (hzstep z hz).choose_spec.2.choose_spec.2.2.1
  have hzY {z : V} (hz : z ∈ Z) : z ∉ Y := fun h => (mem_sdiff.mp (hzW hz)).2 (mem_insert_of_mem h)
  have hxZ : x ∉ Z := fun h => hxW (hzW h)
  -- Z is independent in E via z_edge_common_color + step3_no_rdeg6_td2!
  have hZind (z w : V) (hz : z ∈ Z) (hw : w ∈ Z) : ({z, w} : B) ∉ E := by
    intro hzw
    obtain ⟨yz, hyz, cz, hpz, hcz, _, hrz, hdz, _, _⟩ := hzstep z hz
    obtain ⟨yw, hyw, cw, hpw, hcw, _, hrw, _, _, _⟩ := hzstep w hw
    have hcomm := z_edge_common_color hL hM hno6 hc hr6 hno63 hno62 hA hmin hrx hrz hrw
      (mem_nb.mp hyz) (mem_nb.mp hyw) hpz hpw hcz hcw hzw
    have haz2 : ac A z = 2 := hcomm.2.2.2.2.1
    have htdz2 : td M z = 2 := hcomm.2.2.2.2.2.2.1
    have hspz := residual_split hA z
    have hrz6z := hr6 A hA hmin z
    have hrz5 : rdeg M A z = 5 := by
      by_contra hne
      exact hno62 A hA hmin z (by omega) haz2
    let D := insert (({x, yz} : B), cz) (A.erase (({yz, z} : B), cz))
    obtain ⟨hD, hphi, _, hDz6, hDaz, _, _, _⟩ :=
      swap_tie_of_rdeg6_5 hA hrx hrz5 (mem_nb.mp hyz) hpz hcz
    change Valid c D at hD
    change phi M D = phi M A at hphi
    change rdeg M D z = 6 at hDz6
    change ac D z + 1 = ac A z at hDaz
    exact step3_no_rdeg6_td2 hL hM hno6 hc hbal hr6 hno63 hno62 hD (fun F hF => hphi.symm ▸ hmin F hF)
      hDz6 (by omega) htdz2
  have hupper : P.card ≤ Z.card * 2 := by
    have hpZ : P ⊆ Z.biUnion (ai A) := by
      intro p hp
      obtain ⟨y, hy, z, hz, he, _⟩ := hblock p hp
      have hzY' : z ∉ Y := fun h => (mem_sdiff.mp hz).2 (mem_insert_of_mem h)
      have hzZ : z ∈ Z := mem_biUnion.mpr ⟨p, hp, mem_sdiff.mpr ⟨by simp [he], hzY'⟩⟩
      exact mem_biUnion.mpr ⟨z, hzZ, mem_filter.mpr ⟨(mem_filter.mp hp).1, by simp [he]⟩⟩
    calc P.card ≤ (Z.biUnion (ai A)).card := card_le_card hpZ
      _ ≤ ∑ z ∈ Z, (ai A z).card := card_biUnion_le
      _ ≤ ∑ _z ∈ Z, 2 := sum_le_sum fun z hz => (hzstep z hz).choose_spec.2.choose_spec.2.2.2.2.2.2
      _ = Z.card * 2 := by simp [smul_eq_mul]
  have hcross : ∑ z ∈ Z, (nb E z ∩ Y).card = ∑ y ∈ Y, (nb E y ∩ Z).card := by
    rw [sum_inter_incidence]
    refine sum_congr rfl fun y _ => ?_
    congr 1; ext z; simp only [mem_filter, mem_inter, mem_nb]; rw [Finset.pair_comm z y, and_comm]
  have hcrossLow : Z.card * Z.card ≤ ∑ z ∈ Z, (nb E z ∩ Y).card := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun z hz => ?_
    have hsp := card_sdiff_add_card_inter (nb E z) Y
    rw [nb_card hrem2] at hsp; change (nb E z \ Y).card + (nb E z ∩ Y).card = rdeg M A z at hsp
    have hsub : nb E z \ Y ⊆ W \ Z := by
      intro w hw; obtain ⟨hwe, hwY⟩ := mem_sdiff.mp hw
      have hwx : w ≠ x := fun e => by
        subst e; have h := mem_nb.mp hwe; rw [Finset.pair_comm] at h; exact hzY hz (mem_nb.mpr h)
      have hwZ : w ∉ Z := fun h => hZind z w hz h (mem_nb.mp hwe)
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩, hwZ⟩
    have hle := card_le_card hsub
    have hZle := card_le_card hzW
    rw [card_sdiff_of_subset hzW, hW] at hle
    have hrz := (hzstep z hz).choose_spec.2.choose_spec.2.2.2.1
    omega
  have hcrossUpper : (∑ y ∈ Y, (nb E y ∩ Z).card) ≤ P.card := by
    obtain ⟨_, _, hcov⟩ := used_cover_stats hL hM x Y hfull
    change (7 - (used c A x).card) * Y.card ≤ (∑ b ∈ R, (b.1 ∩ Y).card) +
      ∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ Y).card at hcov
    rw [hsumP, used_card hc hA, hax1, hY, sum_inter_incidence] at hcov
    have hs : (∑ y ∈ Y, (nb E y ∩ Z).card) +
        (∑ y ∈ Y, (R.filter (fun b => y ∈ b.1)).card) ≤ ∑ _y ∈ Y, (4 + td M x) := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun y hy => ?_
      have hdt := deg_E_add_td_le hM hc hA hxZ hy
      change (nb E y ∩ Z).card + td M y + (used c A y).card ≤ 10 at hdt
      have hu := no_add_gt hc hA hmin (mem_nb.mp hy)
      rw [← used_card hc hA y] at hu
      have hr : (R.filter (fun b => y ∈ b.1)).card ≤ td M y := by
        rw [← ti_card]
        exact card_le_card fun b hb => mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2⟩
      omega
    rw [sum_const, smul_eq_mul, hY] at hs
    interval_cases td M x <;> omega
  rw [hcross] at hcrossLow
  have hZle : Z.card ≤ 5 := by rw [← hW]; exact card_le_card hzW
  interval_cases Z.card <;> omega

private lemma step4_no_rdeg6_ac0 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6)
    {c : Paint M 7} (hc : Proper c)
    (hbal : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c')
    (hr6 : ∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) → ∀ v, rdeg M D v ≤ 6)
    (hno63 : ∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 3 → False)
    (hno62 : ∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 2 → False)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hrx : rdeg M A x = 6) (hax0 : ac A x = 0) : False := by
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun _ he => pair2 (mem_sdiff.mp he).1
  have hspx := residual_split hA x
  have hdx6 : pd M x = 6 := by omega
  have hbx := d_bound hM x
  have htx2 : td M x ≤ 2 := by omega
  have hux_le2 : (used c A x).card ≤ 2 := by rw [used_card hc hA]; omega
  let E := remaining M A
  let Y := nb E x
  let W := (univ : B) \ insert x Y
  let P := A.filter (fun p => p.2 ∉ used c A x ∧ (p.1 ∩ Y).Nonempty)
  have hY : Y.card = 6 := by change (nb E x).card = 6; rw [nb_card hrem2]; exact hrx
  have hxY : x ∉ Y := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  have hW : W.card = 5 := by
    change ((univ : B) \ insert x Y).card = 5
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_insert_of_notMem hxY, hY]
  have hfull (y : V) (hy : y ∈ Y) : used c A x ∪ used c A y = univ :=
    no_add hA hmin (mem_nb.mp hy)
  have hstep (p : Entry) (hp : p ∈ P) :
      ∃ y ∈ Y, ∃ z ∈ W, p.1 = {y, z} ∧ ac A z = 1 := by
    obtain ⟨hpA, hip, hne⟩ := mem_filter.mp hp
    obtain ⟨y, hy, z, hz, he, hrz, hdz, haz1, haz2⟩ :=
      p_endpoint_in_W_of_rdeg6 hL hM hno6 hc hr6 hno63 hno62 hA hmin hrx (by omega) hpA hip hne
    have haz_eq1 : ac A z = 1 := by
      by_contra hne1
      have haz_eq2 : ac A z = 2 := by omega
      have hspz := residual_split hA z
      have hrz6z := hr6 A hA hmin z
      have hrz5 : rdeg M A z = 5 := by
        by_contra hne
        exact hno62 A hA hmin z (by omega) haz_eq2
      have hp' : (({y, z} : B), p.2) ∈ A := by simpa [← he] using hpA
      let D := insert (({x, y} : B), p.2) (A.erase (({y, z} : B), p.2))
      obtain ⟨hD, hphi, _, hDz6, hDaz, _, _, _⟩ :=
        swap_tie_of_rdeg6_5 hA hrx hrz5 (mem_nb.mp hy) hp' hip
      change Valid c D at hD
      change phi M D = phi M A at hphi
      change rdeg M D z = 6 at hDz6
      change ac D z + 1 = ac A z at hDaz
      have hbz := d_bound hM z
      by_cases htd2 : td M z = 2
      · exact step3_no_rdeg6_td2 hL hM hno6 hc hbal hr6 hno63 hno62 hD (fun F hF => hphi.symm ▸ hmin F hF)
          hDz6 (by omega) htd2
      · exact step2_no_rdeg6_td_le1 hL hM hno6 hc hbal hr6 hno63 hno62 hD (fun F hF => hphi.symm ▸ hmin F hF)
          hDz6 (by omega) (by omega)
    exact ⟨y, hy, z, hz, he, haz_eq1⟩
  have hsumP : (∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ Y).card) = P.card := by
    calc
      _ = ∑ p ∈ A.filter (fun p => p.2 ∉ used c A x),
          (if (p.1 ∩ Y).Nonempty then (p.1 ∩ Y).card else 0) := by
        refine sum_congr rfl fun p _ => ?_
        split_ifs with hp
        · rfl
        · rw [not_nonempty_iff_eq_empty.mp hp, card_empty]
      _ = ∑ p ∈ P, (p.1 ∩ Y).card := by rw [← sum_filter, filter_filter]
      _ = P.card := by
        calc _ = ∑ _p ∈ P, 1 := by
              refine sum_congr rfl fun p hp => ?_
              obtain ⟨y, hy, z, hz, he, _⟩ := hstep p hp
              have hzY : z ∉ Y := fun h => (mem_sdiff.mp hz).2 (mem_insert_of_mem h)
              have eq : p.1 ∩ Y = {y} := by ext w; simp [he, hy, hzY]
              rw [eq, card_singleton]
          _ = P.card := by simp
  have hP_le5 : P.card ≤ 5 := by
    rw [← hW]
    choose fy hfy fz hfz hfe hfaz using hstep
    refine card_le_card_of_injOn (fun p => if h : p ∈ P then fz p h else x) ?_ ?_
    · intro p hp; have hp' : p ∈ P := mem_coe.mp hp; simp only [hp', dite_true]; exact hfz p hp'
    · intro p hp q hq heq
      have hp' : p ∈ P := mem_coe.mp hp; have hq' : q ∈ P := mem_coe.mp hq
      simp only [hp', hq', dite_true] at heq
      have h1 : p ∈ ai A (fz p hp') := mem_filter.mpr ⟨(mem_filter.mp hp').1, by simp [hfe p hp']⟩
      have h2 : q ∈ ai A (fz p hp') := mem_filter.mpr ⟨(mem_filter.mp hq').1, by rw [heq]; simp [hfe q hq']⟩
      exact card_le_one.mp (show (ai A (fz p hp')).card ≤ 1 by rw [← ac, hfaz p hp']) p h1 q h2
  have hmass := used_cover_mass_R hL hM x Y (by omega) hfull
  obtain ⟨hR, _, _⟩ := used_cover_stats hL hM x Y hfull
  rw [hsumP, used_card hc hA, hax0, add_zero, hY, show Nat.choose 6 2 = 15 by decide] at hmass
  interval_cases td M x <;> omega
private lemma no_rdeg6_ac_le_one {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6)
    {c : Paint M 7} (hc : Proper c)
    (hbal : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c')
    (hr6 : ∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) → ∀ v, rdeg M D v ≤ 6)
    (hno63 : ∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 3 → False)
    (hno62 : ∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 2 → False)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hrx : rdeg M A x = 6) (hac : ac A x ≤ 1) : False := by
  by_cases ha0 : ac A x = 0
  · exact step4_no_rdeg6_ac0 hL hM hno6 hc hbal hr6 hno63 hno62 hA hmin hrx ha0
  · have ha1 : ac A x = 1 := by omega
    have hsp := residual_split hA x
    have hdb := d_bound hM x
    by_cases ht2 : td M x = 2
    · exact step3_no_rdeg6_td2 hL hM hno6 hc hbal hr6 hno63 hno62 hA hmin hrx ha1 ht2
    · exact step2_no_rdeg6_td_le1 hL hM hno6 hc hbal hr6 hno63 hno62 hA hmin hrx ha1 (by omega)

end E19H4Absorb7Pd9H1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1

def H1 : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    (∃ x : V, pd M x = 9) →
    (¬ ∃ c6 : Paint M 6, Proper c6) →
    ∀ (c : Paint M 7), Proper c →
    (∀ c' : Paint M 7, Proper c' →
      balScore c ≤ balScore c') →
    (∀ i : I, 1 ≤ csz c i) →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    ∀ x : V, rdeg M A x ≤ 6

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
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    ∀ x : V, rdeg M A x = 6 →
      ac A x = 3 → td M x = 0 → False

def H3 : Prop :=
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
      ac A x = 3 → td M x = 1 → False

def H4 : Prop :=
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
      ∀ v, rdeg M D v = 6 → ac D v = 3 → False) →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    ∀ x : V, rdeg M A x = 6 →
      ac A x = 2 → False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 L M hL hM h9 hno6 c hc hbal hpos A hA hmin2 x hrx_ge
  have hmin : ∀ D, Valid c D → phi M A ≤ phi M D :=
    fun D hD => E19H4Absorb7Pd9.phi_le_of_phi2_le (hmin2 D hD)
  have hr6 := h1 L M hL hM h9 hno6 c hc hbal hpos
  have hrx : rdeg M A x = 6 := by
    have := hr6 A hA hmin x; omega
  have hnoA0 := h2 L M hL hM h9 hno6 c hc hbal hpos hr6
  have hnoA1 := h3 L M hL hM h9 hno6 c hc hbal hpos hr6 hnoA0
  have hno63 : ∀ (D : Assign), Valid c D →
      (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 3 → False := by
    intro D hD hDmin v hrv hav
    have hsp := E19H4Absorb7Pd9.residual_split hD v
    have hdb := E19H4Absorb7Pd9.d_bound hM v
    by_cases ht0 : td M v = 0
    · exact hnoA0 D hD hDmin v hrv hav ht0
    · exact hnoA1 D hD hDmin v hrv hav (by omega)
  have hno62 := h4 L M hL hM h9 hno6 c hc hbal hpos hr6 hno63
  have hsp := E19H4Absorb7Pd9.residual_split hA x
  have hpd := E19H4Absorb7Pd9.pd_le_nine hM x
  by_cases ha3 : ac A x = 3
  · exact hno63 A hA hmin x hrx ha3
  · by_cases ha2 : ac A x = 2
    · exact hno62 A hA hmin x hrx ha2
    · exact E19H4Absorb7Pd9H1.no_rdeg6_ac_le_one hL hM hno6 hc hbal hr6 hno63 hno62 hA hmin hrx (by omega)

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1
