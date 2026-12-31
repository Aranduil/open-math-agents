import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1
/-! Reduction of H4.R1.H4.R1.H2 (u0 = 3 |S6W|=3 structure). -/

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

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1
open E19K6 E19K6H1 E19K6H1_H4R1 E19K6H1_H4H4R1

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
      (∀ y ∈ nb (remaining M A) x0, rdeg M A y ≤ 5) →
      (∀ y1 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5),
        ∀ y2 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5), y1 ≠ y2 → ({y1, y2} : B) ∉ remaining M A) →
      ((nb (remaining M A) x0).filter fun y => rdeg M A y = 5).card ≤ 2 →
      (((univ : B) \ insert x0 (nb (remaining M A) x0)).filter fun w => 6 ≤ rdeg M A w).card = 3 →
      ((nb (remaining M A) x0).filter fun y => rdeg M A y = 5).card ≤ 1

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
      (∀ y ∈ nb (remaining M A) x0, rdeg M A y ≤ 5) →
      let W := (univ : B) \ insert x0 (nb (remaining M A) x0)
      let S6W := W.filter fun w => 6 ≤ rdeg M A w
      (S6W.card = 3 → ((nb (remaining M A) x0).filter fun y => rdeg M A y = 5).card ≤ 1) →
      ((S6W = {w8, w9, w10} ∨ S6W = {w8, w9, w11}) → ∃ a b, a ∈ S6W ∧ b ∈ S6W ∧ a ≠ b ∧ ({a, b} : B) ∈ remaining M A) ∧
      (S6W = {w8, w10, w11} → ({w8, w10} : B) ∉ remaining M A → ({w8, w11} : B) ∉ remaining M A →
        ({w8, w9} : B) ∈ remaining M A ∨ ({w10, w9} : B) ∈ remaining M A ∨ ({w11, w9} : B) ∈ remaining M A)

def H1 : Prop := H1_prop

def H2 : Prop := H2_prop

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro h1 h2 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
    T0 w8 w9 w10 w11 c1 c2 b1 b2 hxT0 hw10T0 hw11T0 hw8W hw9W hw10W hw11W
    h89 h810 h811 h910 h911 h1011 hc01 hc02 hc12 hA8 hA9 hb1 hb2 hYle5 hY5_ind hY5le2
  have hY5le1 := h1 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
    T0 w8 w9 w10 w11 c1 c2 b1 b2 hxT0 hw10T0 hw11T0 hw8W hw9W hw10W hw11W
    h89 h810 h811 h910 h911 h1011 hc01 hc02 hc12 hA8 hA9 hb1 hb2 hYle5 hY5_ind hY5le2
  have hrest := h2 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
    T0 w8 w9 w10 w11 c1 c2 b1 b2 hxT0 hw10T0 hw11T0 hw8W hw9W hw10W hw11W
    h89 h810 h811 h910 h911 h1011 hc01 hc02 hc12 hA8 hA9 hb1 hb2 hYle5 hY5le1
  exact ⟨hY5le1, hrest.1, hrest.2⟩

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1
