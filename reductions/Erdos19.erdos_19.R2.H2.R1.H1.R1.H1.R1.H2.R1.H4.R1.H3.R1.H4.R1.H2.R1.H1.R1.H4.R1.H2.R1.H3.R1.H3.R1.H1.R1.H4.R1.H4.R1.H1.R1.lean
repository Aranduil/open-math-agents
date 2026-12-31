import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1
/-! Reduction of H4.R1.H4.R1.H1 (u0 = 3 global bounds). -/

open private Point Block Space pairs large pairDegree largeDegree quadDegree
  QuadFrame QuadCore QuadCore.subset QuadFrame.linear QuadFrame.maxSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

open private V I B S Paint Proper Triples Pairs PairDegree Entry Assign Valid remaining
  rdeg phi used nb mem_nb nb_card pair2 mem_tc mem_pc balScore
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1

open private State Snd setRdLo setRdHi checkStream checkStream_sound
  Snd.setRdLo_sound Snd.setRdHi_sound Snd.orRYes_sound Snd.orRNo_sound
  Snd.orUYes_sound Snd.orUNo_sound not_self_nb
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1

open private okFalse hok_false u0MinProp
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1

open private stRYes stRNo stUYes stUNo stSetYRdHi mkU3BaseS6Y mkU3Base mkU3Y52
  snd_stSetYRdHi_1 snd_stSetYRdHi_2 snd_stSetYRdHi_3
  exists_cmap_u3 exists_vmap_u3_W swap_y1 swap_y2 swap_y3
  snd_mkU3BaseS6Y snd_mkU3Base
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1

open Finset

namespace E19K6H1_H4H4H1R1
open E19K6 E19K6H1 E19K6H1_H4R1 E19K6H1_H4H4R1

private def mkY53 (b1 b2 : Bool) : State :=
  stRNo (stRNo (stRNo (setRdLo (setRdLo (setRdLo (mkU3Base b1 b2) 1 5) 2 5) 3 5) 1 2) 1 3) 2 3

private def mkY53_b00_1011 : State :=
  setRdLo (setRdLo (setRdHi (setRdHi (mkY53 false false) 8 5) 9 5) 10 6) 11 6

end E19K6H1_H4H4H1R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1
open E19K6 E19K6H1 E19K6H1_H4R1 E19K6H1_H4H4R1 E19K6H1_H4H4H1R1

private abbrev H1_prop : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    (∃ x y : Point, x ≠ y ∧ pairDegree M x = 9 ∧ pairDegree M y = 9) →
    (∃ c7 : large L → Fin 7, Proper c7) →
    ∀ (c : Paint M 6), Proper c →
    (∀ c' : Paint M 6, Proper c' → balScore c ≤ balScore c') →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    (∀ D, Valid c D → phi M D ≤ phi M A → ∀ v : V, rdeg M D v ≤ 7) →
    (univ.filter fun v : V => rdeg M A v = 7).card = 1 →
    ∀ (x0 : V), rdeg M A x0 = 7 → u0MinProp M c A x0 → (used c A x0).card = 3 →
    ∀ (T0 : ↑(Triples M)) (w8 w9 w10 w11 : V) (c1 c2 : I) (b1 b2 : Bool),
      x0 ∈ T0.1 → w10 ∈ T0.1 → w11 ∈ T0.1 →
      w8 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      w9 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      w10 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      w11 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      w8 ≠ w9 → w8 ≠ w10 → w8 ≠ w11 → w9 ≠ w10 → w9 ≠ w11 → w10 ≠ w11 →
      c T0 ≠ c1 → c T0 ≠ c2 → c1 ≠ c2 →
      (({x0, w8} : B), c1) ∈ A → (({x0, w9} : B), c2) ∈ A →
      (if b1 then (∀ y ∈ nb (remaining M A) x0, c1 ∈ used c A y) else ((univ : Finset I) \ used c A x0 ⊆ used c A w8)) →
      (if b2 then (∀ y ∈ nb (remaining M A) x0, c2 ∈ used c A y) else ((univ : Finset I) \ used c A x0 ⊆ used c A w9)) →
      (b1 = false ∨ b2 = true) →
      (∀ y ∈ nb (remaining M A) x0, rdeg M A y ≤ 5) ∧
      (((univ : B) \ insert x0 (nb (remaining M A) x0)).filter fun w => 6 ≤ rdeg M A w).card ≤ 3 ∧
      (∀ y1 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5),
        ∀ y2 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5), y1 ≠ y2 → ({y1, y2} : B) ∉ remaining M A)

private abbrev H2_prop : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    (∃ x y : Point, x ≠ y ∧ pairDegree M x = 9 ∧ pairDegree M y = 9) →
    (∃ c7 : large L → Fin 7, Proper c7) →
    ∀ (c : Paint M 6), Proper c →
    (∀ c' : Paint M 6, Proper c' → balScore c ≤ balScore c') →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    (∀ D, Valid c D → phi M D ≤ phi M A → ∀ v : V, rdeg M D v ≤ 7) →
    (univ.filter fun v : V => rdeg M A v = 7).card = 1 →
    ∀ (x0 : V), rdeg M A x0 = 7 → u0MinProp M c A x0 → (used c A x0).card = 3 →
    ∀ (T0 : ↑(Triples M)) (w8 w9 w10 w11 : V) (c1 c2 : I) (b1 b2 : Bool),
      x0 ∈ T0.1 → w10 ∈ T0.1 → w11 ∈ T0.1 →
      w8 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      w9 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      w10 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      w11 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      w8 ≠ w9 → w8 ≠ w10 → w8 ≠ w11 → w9 ≠ w10 → w9 ≠ w11 → w10 ≠ w11 →
      c T0 ≠ c1 → c T0 ≠ c2 → c1 ≠ c2 →
      (({x0, w8} : B), c1) ∈ A → (({x0, w9} : B), c2) ∈ A →
      (if b1 then (∀ y ∈ nb (remaining M A) x0, c1 ∈ used c A y) else ((univ : Finset I) \ used c A x0 ⊆ used c A w8)) →
      (if b2 then (∀ y ∈ nb (remaining M A) x0, c2 ∈ used c A y) else ((univ : Finset I) \ used c A x0 ⊆ used c A w9)) →
      (b1 = false ∨ b2 = true) →
      (∀ y ∈ nb (remaining M A) x0, rdeg M A y ≤ 5) →
      (∀ y1 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5),
        ∀ y2 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5), y1 ≠ y2 → ({y1, y2} : B) ∉ remaining M A) →
      ¬ (b1 = false ∧ b2 = false ∧ rdeg M A w8 ≤ 5 ∧ rdeg M A w9 ≤ 5 ∧ 6 ≤ rdeg M A w10 ∧ 6 ≤ rdeg M A w11) →
      ((nb (remaining M A) x0).filter fun y => rdeg M A y = 5).card ≤ 2

private abbrev H3_prop : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    (∃ x y : Point, x ≠ y ∧ pairDegree M x = 9 ∧ pairDegree M y = 9) →
    (∃ c7 : large L → Fin 7, Proper c7) →
    ∀ (c : Paint M 6), Proper c →
    (∀ c' : Paint M 6, Proper c' → balScore c ≤ balScore c') →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    (∀ D, Valid c D → phi M D ≤ phi M A → ∀ v : V, rdeg M D v ≤ 7) →
    (univ.filter fun v : V => rdeg M A v = 7).card = 1 →
    ∀ (x0 : V), rdeg M A x0 = 7 → u0MinProp M c A x0 → (used c A x0).card = 3 →
    ∀ (T0 : ↑(Triples M)) (w8 w9 w10 w11 : V) (c1 c2 : I) (b1 b2 : Bool),
      x0 ∈ T0.1 → w10 ∈ T0.1 → w11 ∈ T0.1 →
      w8 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      w9 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      w10 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      w11 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      w8 ≠ w9 → w8 ≠ w10 → w8 ≠ w11 → w9 ≠ w10 → w9 ≠ w11 → w10 ≠ w11 →
      c T0 ≠ c1 → c T0 ≠ c2 → c1 ≠ c2 →
      (({x0, w8} : B), c1) ∈ A → (({x0, w9} : B), c2) ∈ A →
      (if b1 then (∀ y ∈ nb (remaining M A) x0, c1 ∈ used c A y) else ((univ : Finset I) \ used c A x0 ⊆ used c A w8)) →
      (if b2 then (∀ y ∈ nb (remaining M A) x0, c2 ∈ used c A y) else ((univ : Finset I) \ used c A x0 ⊆ used c A w9)) →
      b1 = false → b2 = false →
      (∀ y ∈ nb (remaining M A) x0, rdeg M A y ≤ 5) →
      (∀ y1 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5),
        ∀ y2 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5), y1 ≠ y2 → ({y1, y2} : B) ∉ remaining M A) →
      rdeg M A w8 ≤ 5 → rdeg M A w9 ≤ 5 → 6 ≤ rdeg M A w10 → 6 ≤ rdeg M A w11 →
      ∀ y1 y2 y3 : V,
        y1 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5) →
        y2 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5) →
        y3 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5) →
        y1 ≠ y2 → y1 ≠ y3 → y2 ≠ y3 → c T0 ∈ used c A y1 → False

private abbrev H4_prop : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    (∃ x y : Point, x ≠ y ∧ pairDegree M x = 9 ∧ pairDegree M y = 9) →
    (∃ c7 : large L → Fin 7, Proper c7) →
    ∀ (c : Paint M 6), Proper c →
    (∀ c' : Paint M 6, Proper c' → balScore c ≤ balScore c') →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    (∀ D, Valid c D → phi M D ≤ phi M A → ∀ v : V, rdeg M D v ≤ 7) →
    (univ.filter fun v : V => rdeg M A v = 7).card = 1 →
    ∀ (x0 : V), rdeg M A x0 = 7 → u0MinProp M c A x0 → (used c A x0).card = 3 →
    ∀ (T0 : ↑(Triples M)) (w8 w9 w10 w11 : V) (c1 c2 : I) (b1 b2 : Bool),
      x0 ∈ T0.1 → w10 ∈ T0.1 → w11 ∈ T0.1 →
      w8 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      w9 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      w10 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      w11 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      w8 ≠ w9 → w8 ≠ w10 → w8 ≠ w11 → w9 ≠ w10 → w9 ≠ w11 → w10 ≠ w11 →
      c T0 ≠ c1 → c T0 ≠ c2 → c1 ≠ c2 →
      (({x0, w8} : B), c1) ∈ A → (({x0, w9} : B), c2) ∈ A →
      (if b1 then (∀ y ∈ nb (remaining M A) x0, c1 ∈ used c A y) else ((univ : Finset I) \ used c A x0 ⊆ used c A w8)) →
      (if b2 then (∀ y ∈ nb (remaining M A) x0, c2 ∈ used c A y) else ((univ : Finset I) \ used c A x0 ⊆ used c A w9)) →
      b1 = false → b2 = false →
      (∀ y ∈ nb (remaining M A) x0, rdeg M A y ≤ 5) →
      (∀ y1 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5),
        ∀ y2 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5), y1 ≠ y2 → ({y1, y2} : B) ∉ remaining M A) →
      rdeg M A w8 ≤ 5 → rdeg M A w9 ≤ 5 → 6 ≤ rdeg M A w10 → 6 ≤ rdeg M A w11 →
      ∀ y1 y2 y3 : V,
        y1 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5) →
        y2 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5) →
        y3 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5) →
        y1 ≠ y2 → y1 ≠ y3 → y2 ≠ y3 →
        c T0 ∉ used c A y1 → c T0 ∉ used c A y2 → c T0 ∉ used c A y3 → False

def H1 : Prop := H1_prop

def H2 : Prop := H2_prop

def H3 : Prop := H3_prop

def H4 : Prop := H4_prop

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
    T0 w8 w9 w10 w11 c1 c2 b1 b2 hxT0 hw10T0 hw11T0 hw8W hw9W hw10W hw11W
    h89 h810 h811 h910 h911 h1011 hc01 hc02 hc12 hA8 hA9 hb1 hb2
  have hgo : ∀ (u8 u9 : V) (j1 j2 : I) (k1 k2 : Bool),
      u8 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      u9 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      u8 ≠ u9 → u8 ≠ w10 → u8 ≠ w11 → u9 ≠ w10 → u9 ≠ w11 →
      c T0 ≠ j1 → c T0 ≠ j2 → j1 ≠ j2 →
      (({x0, u8} : B), j1) ∈ A → (({x0, u9} : B), j2) ∈ A →
      (if k1 then (∀ y ∈ nb (remaining M A) x0, j1 ∈ used c A y) else ((univ : Finset I) \ used c A x0 ⊆ used c A u8)) →
      (if k2 then (∀ y ∈ nb (remaining M A) x0, j2 ∈ used c A y) else ((univ : Finset I) \ used c A x0 ⊆ used c A u9)) →
      (k1 = false ∨ k2 = true) →
      (∀ y ∈ nb (remaining M A) x0, rdeg M A y ≤ 5) ∧
      (((univ : B) \ insert x0 (nb (remaining M A) x0)).filter fun w => 6 ≤ rdeg M A w).card ≤ 3 ∧
      (∀ y1 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5),
        ∀ y2 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5), y1 ≠ y2 → ({y1, y2} : B) ∉ remaining M A) ∧
      ((nb (remaining M A) x0).filter fun y => rdeg M A y = 5).card ≤ 2 := by
    intro u8 u9 j1 j2 k1 k2 hu8W hu9W hu89 hu810 hu811 hu910 hu911 hj01 hj02 hj12 hAu8 hAu9 hk1 hk2 hord
    obtain ⟨hYle5, hS6le3, hY5_ind⟩ := h1 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
      T0 u8 u9 w10 w11 j1 j2 k1 k2 hxT0 hw10T0 hw11T0 hu8W hu9W hw10W hw11W
      hu89 hu810 hu811 hu910 hu911 h1011 hj01 hj02 hj12 hAu8 hAu9 hk1 hk2 hord
    refine ⟨hYle5, hS6le3, hY5_ind, ?_⟩
    by_cases hspec : k1 = false ∧ k2 = false ∧ rdeg M A u8 ≤ 5 ∧ rdeg M A u9 ≤ 5 ∧ 6 ≤ rdeg M A w10 ∧ 6 ≤ rdeg M A w11
    · rcases hspec with ⟨hk1f, hk2f, hr8, hr9, hr10, hr11⟩
      by_contra! hgt
      obtain ⟨y1, hy1, y2, hy2, h12⟩ := one_lt_card.mp (by omega : 1 < ((nb (remaining M A) x0).filter fun y => rdeg M A y = 5).card)
      have hrem : 1 ≤ (((nb (remaining M A) x0).filter fun y => rdeg M A y = 5) \ {y1, y2}).card := by
        have hsub : ({y1, y2} : B) ⊆ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5) := fun z hz => by
          rcases (show z = y1 ∨ z = y2 by simpa using hz) with rfl | rfl <;> assumption
        rw [card_sdiff_of_subset hsub, card_pair h12]; omega
      obtain ⟨y3, hy3m⟩ := card_pos.mp hrem
      have hy3 := (mem_sdiff.mp hy3m).1
      have h13 : y1 ≠ y3 := fun h => (mem_sdiff.mp hy3m).2 (by simp [h])
      have h23 : y2 ≠ y3 := fun h => (mem_sdiff.mp hy3m).2 (by simp [h])
      by_cases hc1 : c T0 ∈ used c A y1
      · exact h3 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
          T0 u8 u9 w10 w11 j1 j2 k1 k2 hxT0 hw10T0 hw11T0 hu8W hu9W hw10W hw11W
          hu89 hu810 hu811 hu910 hu911 h1011 hj01 hj02 hj12 hAu8 hAu9 hk1 hk2 hk1f hk2f hYle5 hY5_ind
          hr8 hr9 hr10 hr11 y1 y2 y3 hy1 hy2 hy3 h12 h13 h23 hc1
      · by_cases hc2 : c T0 ∈ used c A y2
        · exact h3 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
            T0 u8 u9 w10 w11 j1 j2 k1 k2 hxT0 hw10T0 hw11T0 hu8W hu9W hw10W hw11W
            hu89 hu810 hu811 hu910 hu911 h1011 hj01 hj02 hj12 hAu8 hAu9 hk1 hk2 hk1f hk2f hYle5 hY5_ind
            hr8 hr9 hr10 hr11 y2 y1 y3 hy2 hy1 hy3 h12.symm h23 h13 hc2
        · by_cases hc3 : c T0 ∈ used c A y3
          · exact h3 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
              T0 u8 u9 w10 w11 j1 j2 k1 k2 hxT0 hw10T0 hw11T0 hu8W hu9W hw10W hw11W
              hu89 hu810 hu811 hu910 hu911 h1011 hj01 hj02 hj12 hAu8 hAu9 hk1 hk2 hk1f hk2f hYle5 hY5_ind
              hr8 hr9 hr10 hr11 y3 y1 y2 hy3 hy1 hy2 h13.symm h23.symm h12 hc3
          · exact h4 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
              T0 u8 u9 w10 w11 j1 j2 k1 k2 hxT0 hw10T0 hw11T0 hu8W hu9W hw10W hw11W
              hu89 hu810 hu811 hu910 hu911 h1011 hj01 hj02 hj12 hAu8 hAu9 hk1 hk2 hk1f hk2f hYle5 hY5_ind
              hr8 hr9 hr10 hr11 y1 y2 y3 hy1 hy2 hy3 h12 h13 h23 hc1 hc2 hc3
    · exact h2 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
        T0 u8 u9 w10 w11 j1 j2 k1 k2 hxT0 hw10T0 hw11T0 hu8W hu9W hw10W hw11W
        hu89 hu810 hu811 hu910 hu911 h1011 hj01 hj02 hj12 hAu8 hAu9 hk1 hk2 hord hYle5 hY5_ind hspec
  cases b1 <;> cases b2
  · exact hgo w8 w9 c1 c2 false false hw8W hw9W h89 h810 h811 h910 h911 hc01 hc02 hc12 hA8 hA9 hb1 hb2 (Or.inl rfl)
  · exact hgo w8 w9 c1 c2 false true hw8W hw9W h89 h810 h811 h910 h911 hc01 hc02 hc12 hA8 hA9 hb1 hb2 (Or.inl rfl)
  · exact hgo w9 w8 c2 c1 false true hw9W hw8W h89.symm h910 h911 h810 h811 hc02 hc01 hc12.symm hA9 hA8 hb2 hb1 (Or.inl rfl)
  · exact hgo w8 w9 c1 c2 true true hw8W hw9W h89 h810 h811 h910 h911 hc01 hc02 hc12 hA8 hA9 hb1 hb2 (Or.inr rfl)

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1
