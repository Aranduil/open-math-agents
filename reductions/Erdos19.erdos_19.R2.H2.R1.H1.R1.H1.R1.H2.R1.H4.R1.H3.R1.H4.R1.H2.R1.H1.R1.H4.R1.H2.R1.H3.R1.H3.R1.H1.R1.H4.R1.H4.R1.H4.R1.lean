import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1
/-! Reduction of H4.R1.H4.R1.H4 (u0 = 3, |Y5| = 2 path/T12 bounds). -/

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

open private okFalse hok_false u0MinProp block_no_pair_edge
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1

open private pair_symm stRYes stRNo stUYes stUNo stAddBlock2 mkU3Base mkU3Y52 mkU3Y52_T12
  snd_stAddBlock2 snd_stSetYRdHi_3 exists_cmap_u3 exists_vmap_u3_W
  swap_y2 swap_y3 snd_mkU3Base
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1

open Finset

namespace E19K6H1_H4H4H4R1
open E19K6 E19K6H1 E19K6H1_H4R1 E19K6H1_H4H4R1

private lemma exists_cmap_u3_c3 {M : S} {c : Paint M 6} {A : Assign} {x0 : V}
    (hu0 : (used c A x0).card = 3)
    {c0 c1 c2 c3 : I}
    (hc0 : c0 ∈ used c A x0) (hc1 : c1 ∈ used c A x0) (hc2 : c2 ∈ used c A x0)
    (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2)
    (hc3 : c3 ∉ used c A x0) :
    ∃ cmap : Fin 6 ≃ I,
      cmap 0 = c0 ∧ cmap 1 = c1 ∧ cmap 2 = c2 ∧ cmap 3 = c3 ∧
      (∀ j : Fin 6, j.val < 3 → cmap j ∈ used c A x0) ∧
      (∀ j : Fin 6, 3 ≤ j.val → cmap j ∉ used c A x0) := by
  obtain ⟨cm, h0, h1, h2, hU, hF⟩ := exists_cmap_u3 hu0 hc0 hc1 hc2 h01 h02 h12
  let k : Fin 6 := cm.symm c3
  have hk3 : 3 ≤ k.val := by
    by_contra! hlt
    exact hc3 (by simpa [k] using hU k hlt)
  let σ : Fin 6 ≃ Fin 6 := Equiv.swap (3 : Fin 6) k
  let cmap : Fin 6 ≃ I := σ.trans cm
  have hk0 : (0 : Fin 6) ≠ k := fun h => by rw [← h] at hk3; omega
  have hk1 : (1 : Fin 6) ≠ k := fun h => by rw [← h] at hk3; omega
  have hk2 : (2 : Fin 6) ≠ k := fun h => by rw [← h] at hk3; omega
  refine ⟨cmap, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show cm (σ 0) = c0
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) hk0]; exact h0
  · show cm (σ 1) = c1
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) hk1]; exact h1
  · show cm (σ 2) = c2
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) hk2]; exact h2
  · show cm (σ 3) = c3
    rw [Equiv.swap_apply_left]; exact cm.apply_symm_apply c3
  · intro j hj
    have hj3 : j ≠ (3 : Fin 6) := fun h => by subst h; omega
    have hjk : j ≠ k := fun h => by subst h; omega
    show cm (σ j) ∈ used c A x0
    rw [Equiv.swap_apply_of_ne_of_ne hj3 hjk]; exact hU j hj
  · intro j hj
    show cm (σ j) ∉ used c A x0
    by_cases hj3 : j = 3
    · rw [hj3, Equiv.swap_apply_left]; exact hF k hk3
    · by_cases hjk : j = k
      · rw [hjk, Equiv.swap_apply_right]; exact hF 3 (by decide)
      · rw [Equiv.swap_apply_of_ne_of_ne hj3 hjk]; exact hF j hj

private lemma snd_mkU3Y52 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (hle7_all : ∀ D, Valid c D → phi M D ≤ phi M A → ∀ v : V, rdeg M D v ≤ 7)
    (hS7eq1 : (univ.filter fun v : V => rdeg M A v = 7).card = 1)
    {x0 : V} (hrx0 : rdeg M A x0 = 7) (hu0min : u0MinProp M c A x0) (hu0 : (used c A x0).card = 3)
    (hYle5 : ∀ y ∈ nb (remaining M A) x0, rdeg M A y ≤ 5)
    (hY5_ind : ∀ y1 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5),
      ∀ y2 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5), y1 ≠ y2 → ({y1, y2} : B) ∉ remaining M A)
    (hY5le2 : ((nb (remaining M A) x0).filter fun y => rdeg M A y = 5).card ≤ 2)
    {T0 : ↑(Triples M)} {w8 w9 w10 w11 : V} {c1 c2 : I} {b1 b2 : Bool}
    (hxT0 : x0 ∈ T0.1) (hw10T0 : w10 ∈ T0.1) (hw11T0 : w11 ∈ T0.1)
    (hA8 : (({x0, w8} : B), c1) ∈ A) (hA9 : (({x0, w9} : B), c2) ∈ A)
    (hb1 : if b1 then (∀ y ∈ nb (remaining M A) x0, c1 ∈ used c A y) else ((univ : Finset I) \ used c A x0 ⊆ used c A w8))
    (hb2 : if b2 then (∀ y ∈ nb (remaining M A) x0, c2 ∈ used c A y) else ((univ : Finset I) \ used c A x0 ⊆ used c A w9))
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I}
    {y1 y2 : V} (hy1 : y1 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5))
    (hy2 : y2 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5)) (h12 : y1 ≠ y2)
    (hv0 : vmap 0 = x0) (hv1 : vmap 1 = y1) (hv2 : vmap 2 = y2)
    (hv8 : vmap 8 = w8) (hv9 : vmap 9 = w9) (hv10 : vmap 10 = w10) (hv11 : vmap 11 = w11)
    (hvY : ∀ k : Fin 12, 1 ≤ k.val → k.val ≤ 7 → vmap k ∈ nb (remaining M A) x0)
    (hvW : ∀ k : Fin 12, 8 ≤ k.val → vmap k ∈ (univ : B) \ insert x0 (nb (remaining M A) x0))
    (hcm0 : cmap 0 = c T0) (hcm1 : cmap 1 = c1) (hcm2 : cmap 2 = c2)
    (hcU : ∀ j : Fin 6, j.val < 3 → cmap j ∈ used c A x0)
    (hcF : ∀ j : Fin 6, 3 ≤ j.val → cmap j ∉ used c A x0) :
    Snd hL hM hc 7 4 1 vmap cmap A (mkU3Y52 b1 b2) := by
  have hs := snd_mkU3Base hL hM hc hA hmin hle7_all hS7eq1 hrx0 hu0min hu0 hYle5
    hxT0 hw10T0 hw11T0 hA8 hA9 hb1 hb2 hv0 hv8 hv9 hv10 hv11 hvY hvW hcm0 hcm1 hcm2 hcU hcF
  have hs := Snd.setRdLo_sound hs (a := 1) (val := 5) (by rw [hv1, (mem_filter.mp hy1).2])
  have hs := Snd.setRdLo_sound hs (a := 2) (val := 5) (by rw [hv2, (mem_filter.mp hy2).2])
  have hs := Snd.orRNo_sound hs (a := 1) (b := 2) (by rw [hv1, hv2]; exact hY5_ind y1 hy1 y2 hy2 h12)
  have hY5eq : (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5) = {y1, y2} :=
    (eq_of_subset_of_card_le
      (fun z hz => by rcases (show z = y1 ∨ z = y2 by simpa using hz) with rfl | rfl <;> assumption)
      (by rw [card_pair h12]; exact hY5le2)).symm
  refine snd_stSetYRdHi_3 hs (val := 4) (fun k hk3 hk7 => ?_)
  have hkY := hvY k (by omega) hk7
  have hle5 := hYle5 _ hkY
  have hne5 : rdeg M A (vmap k) ≠ 5 := fun h5 => by
    have hmem : vmap k ∈ ({y1, y2} : B) := hY5eq ▸ mem_filter.mpr ⟨hkY, h5⟩
    rcases (show vmap k = y1 ∨ vmap k = y2 by simpa using hmem) with h | h
    · have : k = 1 := vmap.injective (h.trans hv1.symm); omega
    · have : k = 2 := vmap.injective (h.trans hv2.symm); omega
  omega

private lemma snd_mkU3Y52_T12 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (hle7_all : ∀ D, Valid c D → phi M D ≤ phi M A → ∀ v : V, rdeg M D v ≤ 7)
    (hS7eq1 : (univ.filter fun v : V => rdeg M A v = 7).card = 1)
    {x0 : V} (hrx0 : rdeg M A x0 = 7) (hu0min : u0MinProp M c A x0) (hu0 : (used c A x0).card = 3)
    (hYle5 : ∀ y ∈ nb (remaining M A) x0, rdeg M A y ≤ 5)
    (hY5le2 : ((nb (remaining M A) x0).filter fun y => rdeg M A y = 5).card ≤ 2)
    {T0 : ↑(Triples M)} {w8 w9 w10 w11 : V} {c1 c2 : I} {b1 b2 : Bool}
    (hxT0 : x0 ∈ T0.1) (hw10T0 : w10 ∈ T0.1) (hw11T0 : w11 ∈ T0.1)
    (hA8 : (({x0, w8} : B), c1) ∈ A) (hA9 : (({x0, w9} : B), c2) ∈ A)
    (hb1 : if b1 then (∀ y ∈ nb (remaining M A) x0, c1 ∈ used c A y) else ((univ : Finset I) \ used c A x0 ⊆ used c A w8))
    (hb2 : if b2 then (∀ y ∈ nb (remaining M A) x0, c2 ∈ used c A y) else ((univ : Finset I) \ used c A x0 ⊆ used c A w9))
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I}
    {T : ↑(Triples M)} (hT3 : c T = cmap 3)
    {y1 y2 : V} (hy1 : y1 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5))
    (hy2 : y2 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5)) (h12 : y1 ≠ y2)
    (hy1T : y1 ∈ T.1) (hy2T : y2 ∈ T.1)
    (hv0 : vmap 0 = x0) (hv1 : vmap 1 = y1) (hv2 : vmap 2 = y2)
    (hv8 : vmap 8 = w8) (hv9 : vmap 9 = w9) (hv10 : vmap 10 = w10) (hv11 : vmap 11 = w11)
    (hvY : ∀ k : Fin 12, 1 ≤ k.val → k.val ≤ 7 → vmap k ∈ nb (remaining M A) x0)
    (hvW : ∀ k : Fin 12, 8 ≤ k.val → vmap k ∈ (univ : B) \ insert x0 (nb (remaining M A) x0))
    (hcm0 : cmap 0 = c T0) (hcm1 : cmap 1 = c1) (hcm2 : cmap 2 = c2)
    (hcU : ∀ j : Fin 6, j.val < 3 → cmap j ∈ used c A x0)
    (hcF : ∀ j : Fin 6, 3 ≤ j.val → cmap j ∉ used c A x0) :
    Snd hL hM hc 7 4 1 vmap cmap A (mkU3Y52_T12 b1 b2) := by
  have hs := snd_mkU3Base hL hM hc hA hmin hle7_all hS7eq1 hrx0 hu0min hu0 hYle5
    hxT0 hw10T0 hw11T0 hA8 hA9 hb1 hb2 hv0 hv8 hv9 hv10 hv11 hvY hvW hcm0 hcm1 hcm2 hcU hcF
  have hs := Snd.setRdLo_sound hs (a := 1) (val := 5) (by rw [hv1, (mem_filter.mp hy1).2])
  have hs := Snd.setRdLo_sound hs (a := 2) (val := 5) (by rw [hv2, (mem_filter.mp hy2).2])
  have hY5eq : (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5) = {y1, y2} :=
    (eq_of_subset_of_card_le
      (fun z hz => by rcases (show z = y1 ∨ z = y2 by simpa using hz) with rfl | rfl <;> assumption)
      (by rw [card_pair h12]; exact hY5le2)).symm
  have hs := snd_stSetYRdHi_3 hs (val := 4) (fun k hk3 hk7 => by
    have hkY := hvY k (by omega) hk7
    have hle5 := hYle5 _ hkY
    have hne5 : rdeg M A (vmap k) ≠ 5 := fun h5 => by
      have hmem : vmap k ∈ ({y1, y2} : B) := hY5eq ▸ mem_filter.mpr ⟨hkY, h5⟩
      rcases (show vmap k = y1 ∨ vmap k = y2 by simpa using hmem) with h | h
      · have : k = 1 := vmap.injective (h.trans hv1.symm); omega
      · have : k = 2 := vmap.injective (h.trans hv2.symm); omega
    omega)
  exact snd_stAddBlock2 hA hs (a := 1) (b := 2) (j := 3) hT3 (hv1 ▸ hy1T) (hv2 ▸ hy2T)

end E19K6H1_H4H4H4R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1
open E19K6 E19K6H1 E19K6H1_H4R1 E19K6H1_H4H4R1 E19K6H1_H4H4H4R1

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
      (((univ : B) \ insert x0 (nb (remaining M A) x0)).filter fun w => 6 ≤ rdeg M A w).card ≤ 2 →
      ∀ (T : ↑(Triples M)) (y1 y2 : V), c T ∉ used c A x0 →
        y1 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5) →
        y2 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5) → y1 ≠ y2 →
        y1 ∈ T.1 → y2 ∈ T.1 →
        ((b1 = false ∨ b2 = true) → 5 ≤ rdeg M A w8 → 5 ≤ rdeg M A w9 → ({y2, w8} : B) ∈ remaining M A → ({y2, w9} : B) ∈ remaining M A → False) ∧
        ((b1 = false ∨ b2 = true) → 5 ≤ rdeg M A w10 → 5 ≤ rdeg M A w11 → ({y2, w10} : B) ∈ remaining M A → ({y2, w11} : B) ∈ remaining M A → False) ∧
        (5 ≤ rdeg M A w8 → 5 ≤ rdeg M A w10 → ({y2, w8} : B) ∈ remaining M A → ({y2, w10} : B) ∈ remaining M A → False)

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
      (∀ y1 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5),
        ∀ y2 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5), y1 ≠ y2 → ({y1, y2} : B) ∉ remaining M A) →
      ((nb (remaining M A) x0).filter fun y => rdeg M A y = 5).card ≤ 2 →
      (((univ : B) \ insert x0 (nb (remaining M A) x0)).filter fun w => 6 ≤ rdeg M A w).card ≤ 2 →
      ∀ (y1 y2 : V),
        y1 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5) →
        y2 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5) → y1 ≠ y2 →
        ((b1 = false ∨ b2 = true) → 6 ≤ rdeg M A w8 → 6 ≤ rdeg M A w9 → ({y2, w8} : B) ∈ remaining M A → ({y2, w9} : B) ∈ remaining M A → False) ∧
        (6 ≤ rdeg M A w8 → 6 ≤ rdeg M A w10 → ({y2, w8} : B) ∈ remaining M A → ({y2, w10} : B) ∈ remaining M A → False) ∧
        (6 ≤ rdeg M A w10 → 6 ≤ rdeg M A w11 → rdeg M A w8 ≤ 5 → rdeg M A w9 ≤ 5 → 5 ≤ rdeg M A w8 →
          ({y2, w10} : B) ∈ remaining M A → ({y2, w11} : B) ∈ remaining M A →
          ({w8, w10} : B) ∈ remaining M A → ({w8, w11} : B) ∈ remaining M A → False) ∧
        (6 ≤ rdeg M A w10 → 6 ≤ rdeg M A w11 → rdeg M A w8 ≤ 5 → rdeg M A w9 ≤ 5 → 5 ≤ rdeg M A w8 → 5 ≤ rdeg M A w9 →
          ({y2, w10} : B) ∈ remaining M A → ({y2, w11} : B) ∈ remaining M A →
          ({w10, w8} : B) ∈ remaining M A → ({w8, w9} : B) ∈ remaining M A → ({w9, w11} : B) ∈ remaining M A → False)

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
      (∀ y ∈ nb (remaining M A) x0, rdeg M A y ≤ 5) →
      (∀ y1 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5),
        ∀ y2 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5), y1 ≠ y2 → ({y1, y2} : B) ∉ remaining M A) →
      ((nb (remaining M A) x0).filter fun y => rdeg M A y = 5).card ≤ 2 →
      (((univ : B) \ insert x0 (nb (remaining M A) x0)).filter fun w => 6 ≤ rdeg M A w).card ≤ 2 →
      ∀ (T : ↑(Triples M)) (y1 y2 y3 : V), c T ∉ used c A x0 →
        y1 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5) →
        y2 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5) → y1 ≠ y2 →
        y3 ∈ nb (remaining M A) x0 → y3 ≠ y1 → y3 ≠ y2 → y3 ∈ T.1 →
        (w8 ∈ T.1 → w10 ∈ T.1 → 5 ≤ rdeg M A w8 → 5 ≤ rdeg M A w9 → 5 ≤ rdeg M A w10 →
          ({y2, w8} : B) ∈ remaining M A → ({y2, w10} : B) ∈ remaining M A →
          (({w9, w8} : B) ∈ remaining M A → ({w9, w10} : B) ∈ remaining M A → False) ∧
          (5 ≤ rdeg M A w11 → ({w8, w11} : B) ∈ remaining M A → ({w11, w9} : B) ∈ remaining M A → ({w9, w10} : B) ∈ remaining M A → False)) ∧
        (6 ≤ rdeg M A w8 → 5 ≤ rdeg M A w9 → w9 ∈ T.1 → ({y2, w8} : B) ∈ remaining M A → ({y2, w9} : B) ∈ remaining M A → False) ∧
        (6 ≤ rdeg M A w8 → 5 ≤ rdeg M A w10 → w10 ∈ T.1 → ({y2, w8} : B) ∈ remaining M A → ({y2, w10} : B) ∈ remaining M A → False) ∧
        (6 ≤ rdeg M A w10 → 5 ≤ rdeg M A w11 → 5 ≤ rdeg M A w8 → w11 ∈ T.1 →
          ({y2, w10} : B) ∈ remaining M A → ({y2, w11} : B) ∈ remaining M A →
          (({w8, w10} : B) ∈ remaining M A → ({w8, w11} : B) ∈ remaining M A → False) ∧
          (5 ≤ rdeg M A w9 → ({w10, w8} : B) ∈ remaining M A → ({w8, w9} : B) ∈ remaining M A → ({w9, w11} : B) ∈ remaining M A → False))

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
      (∀ y ∈ nb (remaining M A) x0, rdeg M A y ≤ 5) →
      (∀ y1 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5),
        ∀ y2 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5), y1 ≠ y2 → ({y1, y2} : B) ∉ remaining M A) →
      ((nb (remaining M A) x0).filter fun y => rdeg M A y = 5).card ≤ 2 →
      (((univ : B) \ insert x0 (nb (remaining M A) x0)).filter fun w => 6 ≤ rdeg M A w).card ≤ 2 →
      ∀ (T : ↑(Triples M)) (y1 y2 y3 : V), c T ∉ used c A x0 →
        y1 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5) →
        y2 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5) → y1 ≠ y2 →
        y3 ∈ nb (remaining M A) x0 → y3 ≠ y1 → y3 ≠ y2 → y3 ∈ T.1 →
        6 ≤ rdeg M A w10 → 5 ≤ rdeg M A w8 → w8 ∈ T.1 →
        ({y2, w10} : B) ∈ remaining M A → ({y2, w8} : B) ∈ remaining M A → False

def H1 : Prop := H1_prop

def H2 : Prop := H2_prop

def H3 : Prop := H3_prop

def H4 : Prop := H4_prop

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
    T0 w8 w9 w10 w11 c1 c2 b1 b2 hxT0 hw10T0 hw11T0 hw8W hw9W hw10W hw11W
    h89 h810 h811 h910 h911 h1011 hc01 hc02 hc12 hA8 hA9 hb1 hb2 hYle5 hY5_ind hY5le2 hS62
  let E := remaining M A
  let Y := nb E x0
  let W := (univ : B) \ insert x0 Y
  have h2E : ∀ e ∈ E, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hW4 : W.card = 4 := by
    have hc' := card_sdiff_add_card_eq_card (subset_univ (insert x0 Y))
    rw [card_insert_of_notMem (not_self_nb h2E x0), nb_card h2E x0, show PairDegree E x0 = 7 from hrx0,
        card_univ, Fintype.card_fin] at hc'
    change W.card + (7 + 1) = 12 at hc'; omega
  have hWeq : W = {w8, w9, w10, w11} := (eq_of_subset_of_card_le
    (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption)
    (by rw [card_insert_of_notMem (by simp [h89, h810, h811]), card_insert_of_notMem (by simp [h910, h911]),
            card_pair h1011, hW4])).symm
  have hno1011 : ({w10, w11} : B) ∉ E := block_no_pair_edge hL hM hw10T0 hw11T0
  have hno_self : ∀ v : V, ({v, v} : B) ∉ E := fun v h => not_self_nb h2E v (mem_nb.mpr h)
  -- Helper wrappers instantiating h1..h4 under (w8,w9) and (w10,w11) symmetries
  have call_h1_89 : ∀ T y1 y2, c T ∉ used c A x0 →
      y1 ∈ Y.filter (fun y => rdeg M A y = 5) → y2 ∈ Y.filter (fun y => rdeg M A y = 5) → y1 ≠ y2 →
      y1 ∈ T.1 → y2 ∈ T.1 → 5 ≤ rdeg M A w8 → 5 ≤ rdeg M A w9 →
      ({y2, w8} : B) ∈ E → ({y2, w9} : B) ∈ E → False := fun T y1 y2 hTF hy1 hy2 h12 hy1T hy2T hr8 hr9 h8 h9 => by
    cases b1 <;> cases b2
    · exact (h1 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
        T0 w8 w9 w10 w11 c1 c2 false false hxT0 hw10T0 hw11T0 hw8W hw9W hw10W hw11W
        h89 h810 h811 h910 h911 h1011 hc01 hc02 hc12 hA8 hA9 hb1 hb2 hYle5 hY5_ind hY5le2 hS62
        T y1 y2 hTF hy1 hy2 h12 hy1T hy2T).1 (Or.inl rfl) hr8 hr9 h8 h9
    · exact (h1 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
        T0 w8 w9 w10 w11 c1 c2 false true hxT0 hw10T0 hw11T0 hw8W hw9W hw10W hw11W
        h89 h810 h811 h910 h911 h1011 hc01 hc02 hc12 hA8 hA9 hb1 hb2 hYle5 hY5_ind hY5le2 hS62
        T y1 y2 hTF hy1 hy2 h12 hy1T hy2T).1 (Or.inl rfl) hr8 hr9 h8 h9
    · exact (h1 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
        T0 w9 w8 w10 w11 c2 c1 false true hxT0 hw10T0 hw11T0 hw9W hw8W hw10W hw11W
        h89.symm h910 h911 h810 h811 h1011 hc02 hc01 hc12.symm hA9 hA8 hb2 hb1 hYle5 hY5_ind hY5le2 hS62
        T y1 y2 hTF hy1 hy2 h12 hy1T hy2T).1 (Or.inl rfl) hr9 hr8 h9 h8
    · exact (h1 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
        T0 w8 w9 w10 w11 c1 c2 true true hxT0 hw10T0 hw11T0 hw8W hw9W hw10W hw11W
        h89 h810 h811 h910 h911 h1011 hc01 hc02 hc12 hA8 hA9 hb1 hb2 hYle5 hY5_ind hY5le2 hS62
        T y1 y2 hTF hy1 hy2 h12 hy1T hy2T).1 (Or.inr rfl) hr8 hr9 h8 h9
  have call_h1_1011 : ∀ T y1 y2, c T ∉ used c A x0 →
      y1 ∈ Y.filter (fun y => rdeg M A y = 5) → y2 ∈ Y.filter (fun y => rdeg M A y = 5) → y1 ≠ y2 →
      y1 ∈ T.1 → y2 ∈ T.1 → 5 ≤ rdeg M A w10 → 5 ≤ rdeg M A w11 →
      ({y2, w10} : B) ∈ E → ({y2, w11} : B) ∈ E → False := fun T y1 y2 hTF hy1 hy2 h12 hy1T hy2T hr10 hr11 h10 h11 => by
    cases b1 <;> cases b2
    · exact (h1 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
        T0 w8 w9 w10 w11 c1 c2 false false hxT0 hw10T0 hw11T0 hw8W hw9W hw10W hw11W
        h89 h810 h811 h910 h911 h1011 hc01 hc02 hc12 hA8 hA9 hb1 hb2 hYle5 hY5_ind hY5le2 hS62
        T y1 y2 hTF hy1 hy2 h12 hy1T hy2T).2.1 (Or.inl rfl) hr10 hr11 h10 h11
    · exact (h1 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
        T0 w8 w9 w10 w11 c1 c2 false true hxT0 hw10T0 hw11T0 hw8W hw9W hw10W hw11W
        h89 h810 h811 h910 h911 h1011 hc01 hc02 hc12 hA8 hA9 hb1 hb2 hYle5 hY5_ind hY5le2 hS62
        T y1 y2 hTF hy1 hy2 h12 hy1T hy2T).2.1 (Or.inl rfl) hr10 hr11 h10 h11
    · exact (h1 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
        T0 w9 w8 w10 w11 c2 c1 false true hxT0 hw10T0 hw11T0 hw9W hw8W hw10W hw11W
        h89.symm h910 h911 h810 h811 h1011 hc02 hc01 hc12.symm hA9 hA8 hb2 hb1 hYle5 hY5_ind hY5le2 hS62
        T y1 y2 hTF hy1 hy2 h12 hy1T hy2T).2.1 (Or.inl rfl) hr10 hr11 h10 h11
    · exact (h1 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
        T0 w8 w9 w10 w11 c1 c2 true true hxT0 hw10T0 hw11T0 hw8W hw9W hw10W hw11W
        h89 h810 h811 h910 h911 h1011 hc01 hc02 hc12 hA8 hA9 hb1 hb2 hYle5 hY5_ind hY5le2 hS62
        T y1 y2 hTF hy1 hy2 h12 hy1T hy2T).2.1 (Or.inr rfl) hr10 hr11 h10 h11
  have call_h1_cross : ∀ (s8 s9 s10 s11 : V) (j1 j2 : I) (k1 k2 : Bool),
      s10 ∈ T0.1 → s11 ∈ T0.1 → s8 ∈ W → s9 ∈ W → s10 ∈ W → s11 ∈ W →
      s8 ≠ s9 → s8 ≠ s10 → s8 ≠ s11 → s9 ≠ s10 → s9 ≠ s11 → s10 ≠ s11 →
      c T0 ≠ j1 → c T0 ≠ j2 → j1 ≠ j2 → (({x0, s8} : B), j1) ∈ A → (({x0, s9} : B), j2) ∈ A →
      (if k1 then (∀ y ∈ Y, j1 ∈ used c A y) else ((univ : Finset I) \ used c A x0 ⊆ used c A s8)) →
      (if k2 then (∀ y ∈ Y, j2 ∈ used c A y) else ((univ : Finset I) \ used c A x0 ⊆ used c A s9)) →
      ∀ T y1 y2, c T ∉ used c A x0 →
      y1 ∈ Y.filter (fun y => rdeg M A y = 5) → y2 ∈ Y.filter (fun y => rdeg M A y = 5) → y1 ≠ y2 →
      y1 ∈ T.1 → y2 ∈ T.1 → 5 ≤ rdeg M A s8 → 5 ≤ rdeg M A s10 →
      ({y2, s8} : B) ∈ E → ({y2, s10} : B) ∈ E → False :=
    fun s8 s9 s10 s11 j1 j2 k1 k2 h10T h11T h8W h9W h10W h11W hn89 hn810 hn811 hn910 hn911 hn1011 hj01 hj02 hj12 hAs8 hAs9 hk1 hk2 T y1 y2 hTF hy1 hy2 h12 hy1T hy2T hr8 hr10 h8 h10 =>
      (h1 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
        T0 s8 s9 s10 s11 j1 j2 k1 k2 hxT0 h10T h11T h8W h9W h10W h11W
        hn89 hn810 hn811 hn910 hn911 hn1011 hj01 hj02 hj12 hAs8 hAs9 hk1 hk2 hYle5 hY5_ind hY5le2 hS62
        T y1 y2 hTF hy1 hy2 h12 hy1T hy2T).2.2 hr8 hr10 h8 h10
  constructor
  · -- Part 1: T12 (|nb E y2 ∩ W5| <= 1)
    intro T y1 y2 hTF hy1 hy2 h12 hy1T hy2T
    by_contra! hgt
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hgt
    have hu_nb := mem_nb.mp (mem_inter.mp hu).1; have hv_nb := mem_nb.mp (mem_inter.mp hv).1
    have huW := (mem_filter.mp (mem_inter.mp hu).2).1; have hr_u := (mem_filter.mp (mem_inter.mp hu).2).2
    have hvW := (mem_filter.mp (mem_inter.mp hv).2).1; have hr_v := (mem_filter.mp (mem_inter.mp hv).2).2
    have huW' : u ∈ W := huW; have hvW' : v ∈ W := hvW
    rw [hWeq] at huW' hvW'; simp only [mem_insert, mem_singleton] at huW' hvW'
    rcases huW' with hu' | hu' | hu' | hu' <;> rcases hvW' with hv' | hv' | hv' | hv' <;>
      rw [hu'] at huv hu_nb hr_u <;> rw [hv'] at huv hv_nb hr_v
    · exact huv rfl
    · exact call_h1_89 T y1 y2 hTF hy1 hy2 h12 hy1T hy2T hr_u hr_v hu_nb hv_nb
    · exact call_h1_cross w8 w9 w10 w11 c1 c2 b1 b2 hw10T0 hw11T0 hw8W hw9W hw10W hw11W h89 h810 h811 h910 h911 h1011 hc01 hc02 hc12 hA8 hA9 hb1 hb2 T y1 y2 hTF hy1 hy2 h12 hy1T hy2T hr_u hr_v hu_nb hv_nb
    · exact call_h1_cross w8 w9 w11 w10 c1 c2 b1 b2 hw11T0 hw10T0 hw8W hw9W hw11W hw10W h89 h811 h810 h911 h910 h1011.symm hc01 hc02 hc12 hA8 hA9 hb1 hb2 T y1 y2 hTF hy1 hy2 h12 hy1T hy2T hr_u hr_v hu_nb hv_nb
    · exact call_h1_89 T y1 y2 hTF hy1 hy2 h12 hy1T hy2T hr_v hr_u hv_nb hu_nb
    · exact huv rfl
    · exact call_h1_cross w9 w8 w10 w11 c2 c1 b2 b1 hw10T0 hw11T0 hw9W hw8W hw10W hw11W h89.symm h910 h911 h810 h811 h1011 hc02 hc01 hc12.symm hA9 hA8 hb2 hb1 T y1 y2 hTF hy1 hy2 h12 hy1T hy2T hr_u hr_v hu_nb hv_nb
    · exact call_h1_cross w9 w8 w11 w10 c2 c1 b2 b1 hw11T0 hw10T0 hw9W hw8W hw11W hw10W h89.symm h911 h910 h811 h810 h1011.symm hc02 hc01 hc12.symm hA9 hA8 hb2 hb1 T y1 y2 hTF hy1 hy2 h12 hy1T hy2T hr_u hr_v hu_nb hv_nb
    · exact call_h1_cross w8 w9 w10 w11 c1 c2 b1 b2 hw10T0 hw11T0 hw8W hw9W hw10W hw11W h89 h810 h811 h910 h911 h1011 hc01 hc02 hc12 hA8 hA9 hb1 hb2 T y1 y2 hTF hy1 hy2 h12 hy1T hy2T hr_v hr_u hv_nb hu_nb
    · exact call_h1_cross w9 w8 w10 w11 c2 c1 b2 b1 hw10T0 hw11T0 hw9W hw8W hw10W hw11W h89.symm h910 h911 h810 h811 h1011 hc02 hc01 hc12.symm hA9 hA8 hb2 hb1 T y1 y2 hTF hy1 hy2 h12 hy1T hy2T hr_v hr_u hv_nb hu_nb
    · exact huv rfl
    · exact call_h1_1011 T y1 y2 hTF hy1 hy2 h12 hy1T hy2T hr_u hr_v hu_nb hv_nb
    · exact call_h1_cross w8 w9 w11 w10 c1 c2 b1 b2 hw11T0 hw10T0 hw8W hw9W hw11W hw10W h89 h811 h810 h911 h910 h1011.symm hc01 hc02 hc12 hA8 hA9 hb1 hb2 T y1 y2 hTF hy1 hy2 h12 hy1T hy2T hr_v hr_u hv_nb hu_nb
    · exact call_h1_cross w9 w8 w11 w10 c2 c1 b2 b1 hw11T0 hw10T0 hw9W hw8W hw11W hw10W h89.symm h911 h910 h811 h810 h1011.symm hc02 hc01 hc12.symm hA9 hA8 hb2 hb1 T y1 y2 hTF hy1 hy2 h12 hy1T hy2T hr_v hr_u hv_nb hu_nb
    · exact call_h1_1011 T y1 y2 hTF hy1 hy2 h12 hy1T hy2T hr_v hr_u hv_nb hu_nb
    · exact huv rfl
  · -- Part 2: Y52 no path of length 1, 2, or 3 in XW between p, q in (S6W union T.1)
    intro T y1 y2 hTF hTY_out hTdisj hT_n89 hy1 hy2 h12 XW hXW_W hXW5 p hpXW q hqXW hpq hpST hqST hyp hyq
    obtain ⟨y3, hy3m⟩ := hTY_out
    have hy3T : y3 ∈ T.1 := (mem_inter.mp hy3m).1
    have hy3Y : y3 ∈ Y := (mem_sdiff.mp (mem_inter.mp hy3m).2).1
    have hy3_ne1 : y3 ≠ y1 := fun h => (mem_sdiff.mp (mem_inter.mp hy3m).2).2 (by simp [h])
    have hy3_ne2 : y3 ≠ y2 := fun h => (mem_sdiff.mp (mem_inter.mp hy3m).2).2 (by simp [h])
    have hT_n1011 : ¬ (w10 ∈ T.1 ∧ w11 ∈ T.1) := fun ⟨h10, h11⟩ => by
      have hx0_nT : x0 ∉ T.1 := fun h => hTF (mem_union_left _ (mem_tc.mpr ⟨T, h, rfl⟩))
      have hneT : T.1 ≠ T0.1 := fun h => hx0_nT (h ▸ hxT0)
      have hle1 := QuadFrame.linear hL T.1 (QuadCore.subset hM (mem_filter.mp T.2).1) T0.1 (QuadCore.subset hM (mem_filter.mp T0.2).1) hneT
      have hsub : ({w10, w11} : B) ⊆ T.1 ∩ T0.1 := fun z hz => by
        rcases (show z = w10 ∨ z = w11 by simpa using hz) with rfl | rfl
        · exact mem_inter.mpr ⟨h10, hw10T0⟩
        · exact mem_inter.mpr ⟨h11, hw11T0⟩
      have := card_le_card hsub; rw [card_pair h1011] at this; omega
    -- Symmetry of the goal in (p, q):
    have hgoal_swap : ∀ {a b : V},
        (({a, b} : B) ∉ E ∧ (∀ r ∈ XW, ({a, r} : B) ∈ E → ({r, b} : B) ∉ E) ∧
          (∀ r1 ∈ XW, ∀ r2 ∈ XW, ({a, r1} : B) ∈ E → ({r1, r2} : B) ∈ E → ({r2, b} : B) ∉ E)) →
        (({b, a} : B) ∉ E ∧ (∀ r ∈ XW, ({b, r} : B) ∈ E → ({r, a} : B) ∉ E) ∧
          (∀ r1 ∈ XW, ∀ r2 ∈ XW, ({b, r1} : B) ∈ E → ({r1, r2} : B) ∈ E → ({r2, a} : B) ∉ E)) :=
      fun ⟨h1, h2, h3⟩ =>
        ⟨fun h => h1 (pair_symm h),
         fun r hr hbr hra => h2 r hr (pair_symm hra) (pair_symm hbr),
         fun r1 hr1 r2 hr2 hbr1 hr12 hr2a => h3 r2 hr2 r1 hr1 (pair_symm hr2a) (pair_symm hr12) (pair_symm hbr1)⟩
    -- Reusable C3 (p in S6W, q in T.1) handler:
    have hC3 : ∀ (a b : V), a ∈ XW → b ∈ XW → a ≠ b → 6 ≤ rdeg M A a → b ∈ T.1 →
        ({y2, a} : B) ∈ E → ({y2, b} : B) ∈ E →
        ({a, b} : B) ∉ E ∧ (∀ r ∈ XW, ({a, r} : B) ∈ E → ({r, b} : B) ∉ E) ∧
        (∀ r1 ∈ XW, ∀ r2 ∈ XW, ({a, r1} : B) ∈ E → ({r1, r2} : B) ∈ E → ({r2, b} : B) ∉ E) := by
      intro a b haXW hbXW hab ha6 hbT hya hyb
      have hrb5 : 5 ≤ rdeg M A b := hXW5 b hbXW
      have haW : a ∈ W := hXW_W haXW; have hbW : b ∈ W := hXW_W hbXW
      rw [hWeq] at haW hbW; simp only [mem_insert, mem_singleton] at haW hbW
      have do_S8_T9 : ∀ (s8 s9 : V) (j1 j2 : I) (k1 k2 : Bool),
          s8 ∈ W → s9 ∈ W → s8 ≠ s9 → s8 ≠ w10 → s8 ≠ w11 → s9 ≠ w10 → s9 ≠ w11 →
          c T0 ≠ j1 → c T0 ≠ j2 → j1 ≠ j2 → (({x0, s8} : B), j1) ∈ A → (({x0, s9} : B), j2) ∈ A →
          (if k1 then (∀ y ∈ Y, j1 ∈ used c A y) else ((univ : Finset I) \ used c A x0 ⊆ used c A s8)) →
          (if k2 then (∀ y ∈ Y, j2 ∈ used c A y) else ((univ : Finset I) \ used c A x0 ⊆ used c A s9)) →
          6 ≤ rdeg M A s8 → 5 ≤ rdeg M A s9 → s9 ∈ T.1 → ({y2, s8} : B) ∈ E → ({y2, s9} : B) ∈ E → False :=
        fun s8 s9 j1 j2 k1 k2 h8W h9W hn89 hn810 hn811 hn910 hn911 hj01 hj02 hj12 hAs8 hAs9 hk1 hk2 hr8 hr9 h9T h8 h9 =>
          (h3 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
            T0 s8 s9 w10 w11 j1 j2 k1 k2 hxT0 hw10T0 hw11T0 h8W h9W hw10W hw11W
            hn89 hn810 hn811 hn910 hn911 h1011 hj01 hj02 hj12 hAs8 hAs9 hk1 hk2 hYle5 hY5_ind hY5le2 hS62
            T y1 y2 y3 hTF hy1 hy2 h12 hy3Y hy3_ne1 hy3_ne2 hy3T).2.1 hr8 hr9 h9T h8 h9
      have do_S8_T10 : ∀ (s8 s9 s10 s11 : V) (j1 j2 : I) (k1 k2 : Bool),
          s10 ∈ T0.1 → s11 ∈ T0.1 → s8 ∈ W → s9 ∈ W → s10 ∈ W → s11 ∈ W →
          s8 ≠ s9 → s8 ≠ s10 → s8 ≠ s11 → s9 ≠ s10 → s9 ≠ s11 → s10 ≠ s11 →
          c T0 ≠ j1 → c T0 ≠ j2 → j1 ≠ j2 → (({x0, s8} : B), j1) ∈ A → (({x0, s9} : B), j2) ∈ A →
          (if k1 then (∀ y ∈ Y, j1 ∈ used c A y) else ((univ : Finset I) \ used c A x0 ⊆ used c A s8)) →
          (if k2 then (∀ y ∈ Y, j2 ∈ used c A y) else ((univ : Finset I) \ used c A x0 ⊆ used c A s9)) →
          6 ≤ rdeg M A s8 → 5 ≤ rdeg M A s10 → s10 ∈ T.1 → ({y2, s8} : B) ∈ E → ({y2, s10} : B) ∈ E → False :=
        fun s8 s9 s10 s11 j1 j2 k1 k2 h10T h11T h8W h9W h10W h11W hn89 hn810 hn811 hn910 hn911 hn1011 hj01 hj02 hj12 hAs8 hAs9 hk1 hk2 hr8 hr10 h10T' h8 h10 =>
          (h3 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
            T0 s8 s9 s10 s11 j1 j2 k1 k2 hxT0 h10T h11T h8W h9W h10W h11W
            hn89 hn810 hn811 hn910 hn911 hn1011 hj01 hj02 hj12 hAs8 hAs9 hk1 hk2 hYle5 hY5_ind hY5le2 hS62
            T y1 y2 y3 hTF hy1 hy2 h12 hy3Y hy3_ne1 hy3_ne2 hy3T).2.2.1 hr8 hr10 h10T' h8 h10
      have do_S10_T8 : ∀ (s8 s9 s10 s11 : V) (j1 j2 : I) (k1 k2 : Bool),
          s10 ∈ T0.1 → s11 ∈ T0.1 → s8 ∈ W → s9 ∈ W → s10 ∈ W → s11 ∈ W →
          s8 ≠ s9 → s8 ≠ s10 → s8 ≠ s11 → s9 ≠ s10 → s9 ≠ s11 → s10 ≠ s11 →
          c T0 ≠ j1 → c T0 ≠ j2 → j1 ≠ j2 → (({x0, s8} : B), j1) ∈ A → (({x0, s9} : B), j2) ∈ A →
          (if k1 then (∀ y ∈ Y, j1 ∈ used c A y) else ((univ : Finset I) \ used c A x0 ⊆ used c A s8)) →
          (if k2 then (∀ y ∈ Y, j2 ∈ used c A y) else ((univ : Finset I) \ used c A x0 ⊆ used c A s9)) →
          6 ≤ rdeg M A s10 → 5 ≤ rdeg M A s8 → s8 ∈ T.1 → ({y2, s10} : B) ∈ E → ({y2, s8} : B) ∈ E → False :=
        fun s8 s9 s10 s11 j1 j2 k1 k2 h10T h11T h8W h9W h10W h11W hn89 hn810 hn811 hn910 hn911 hn1011 hj01 hj02 hj12 hAs8 hAs9 hk1 hk2 hr10 hr8 h8T h10 h8 =>
          h4 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
            T0 s8 s9 s10 s11 j1 j2 k1 k2 hxT0 h10T h11T h8W h9W h10W h11W
            hn89 hn810 hn811 hn910 hn911 hn1011 hj01 hj02 hj12 hAs8 hAs9 hk1 hk2 hYle5 hY5_ind hY5le2 hS62
            T y1 y2 y3 hTF hy1 hy2 h12 hy3Y hy3_ne1 hy3_ne2 hy3T hr10 hr8 h8T h10 h8
      have do_S10_T11 : ∀ (s10 s11 : V), s10 ∈ T0.1 → s11 ∈ T0.1 → s10 ∈ W → s11 ∈ W →
          w8 ≠ s10 → w8 ≠ s11 → w9 ≠ s10 → w9 ≠ s11 → s10 ≠ s11 →
          6 ≤ rdeg M A s10 → 5 ≤ rdeg M A s11 → s11 ∈ T.1 →
          ({y2, s10} : B) ∈ E → ({y2, s11} : B) ∈ E →
          ({s10, s11} : B) ∉ E ∧ (∀ r ∈ XW, ({s10, r} : B) ∈ E → ({r, s11} : B) ∉ E) ∧
          (∀ r1 ∈ XW, ∀ r2 ∈ XW, ({s10, r1} : B) ∈ E → ({r1, r2} : B) ∈ E → ({r2, s11} : B) ∉ E) := by
        intro s10 s11 h10T h11T h10W h11W hn810 hn811 hn910 hn911 hn1011 hr10 hr11 h11T' hy10 hy11
        have hnos : ({s10, s11} : B) ∉ E := block_no_pair_edge hL hM h10T h11T
        refine ⟨hnos, ?_, ?_⟩
        · intro r hrXW h10r hr11'
          have hr5 : 5 ≤ rdeg M A r := hXW5 r hrXW
          have hrW : r ∈ W := hXW_W hrXW; rw [hWeq] at hrW; simp only [mem_insert, mem_singleton] at hrW
          rcases hrW with hr' | hr' | hr' | hr' <;> rw [hr'] at hr5 h10r hr11'
          · exact ((h3 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
              T0 w8 w9 s10 s11 c1 c2 b1 b2 hxT0 h10T h11T hw8W hw9W h10W h11W
              h89 hn810 hn811 hn910 hn911 hn1011 hc01 hc02 hc12 hA8 hA9 hb1 hb2 hYle5 hY5_ind hY5le2 hS62
              T y1 y2 y3 hTF hy1 hy2 h12 hy3Y hy3_ne1 hy3_ne2 hy3T).2.2.2 hr10 hr11 hr5 h11T' hy10 hy11).1
              (pair_symm h10r) hr11'
          · exact ((h3 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
              T0 w9 w8 s10 s11 c2 c1 b2 b1 hxT0 h10T h11T hw9W hw8W h10W h11W
              h89.symm hn910 hn911 hn810 hn811 hn1011 hc02 hc01 hc12.symm hA9 hA8 hb2 hb1 hYle5 hY5_ind hY5le2 hS62
              T y1 y2 y3 hTF hy1 hy2 h12 hy3Y hy3_ne1 hy3_ne2 hy3T).2.2.2 hr10 hr11 hr5 h11T' hy10 hy11).1
              (pair_symm h10r) hr11'
          · exact block_no_pair_edge hL hM h10T hw10T0 h10r
          · exact block_no_pair_edge hL hM h10T hw11T0 h10r
        · intro r1 hr1XW r2 hr2XW h10r1 hr12 hr211
          have hr1_5 : 5 ≤ rdeg M A r1 := hXW5 r1 hr1XW
          have hr2_5 : 5 ≤ rdeg M A r2 := hXW5 r2 hr2XW
          have hr1W : r1 ∈ W := hXW_W hr1XW; have hr2W : r2 ∈ W := hXW_W hr2XW
          rw [hWeq] at hr1W hr2W; simp only [mem_insert, mem_singleton] at hr1W hr2W
          rcases hr1W with hr1' | hr1' | hr1' | hr1' <;> rcases hr2W with hr2' | hr2' | hr2' | hr2' <;>
            rw [hr1'] at hr1_5 h10r1 hr12 <;> rw [hr2'] at hr2_5 hr12 hr211
          · exact hno_self w8 hr12
          · exact ((h3 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
              T0 w8 w9 s10 s11 c1 c2 b1 b2 hxT0 h10T h11T hw8W hw9W h10W h11W
              h89 hn810 hn811 hn910 hn911 hn1011 hc01 hc02 hc12 hA8 hA9 hb1 hb2 hYle5 hY5_ind hY5le2 hS62
              T y1 y2 y3 hTF hy1 hy2 h12 hy3Y hy3_ne1 hy3_ne2 hy3T).2.2.2 hr10 hr11 hr1_5 h11T' hy10 hy11).2
              hr2_5 h10r1 hr12 hr211
          · exact block_no_pair_edge hL hM hw10T0 h11T hr211
          · exact block_no_pair_edge hL hM hw11T0 h11T hr211
          · exact ((h3 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
              T0 w9 w8 s10 s11 c2 c1 b2 b1 hxT0 h10T h11T hw9W hw8W h10W h11W
              h89.symm hn910 hn911 hn810 hn811 hn1011 hc02 hc01 hc12.symm hA9 hA8 hb2 hb1 hYle5 hY5_ind hY5le2 hS62
              T y1 y2 y3 hTF hy1 hy2 h12 hy3Y hy3_ne1 hy3_ne2 hy3T).2.2.2 hr10 hr11 hr1_5 h11T' hy10 hy11).2
              hr2_5 h10r1 hr12 hr211
          · exact hno_self w9 hr12
          · exact block_no_pair_edge hL hM hw10T0 h11T hr211
          · exact block_no_pair_edge hL hM hw11T0 h11T hr211
          · exact block_no_pair_edge hL hM h10T hw10T0 h10r1
          · exact block_no_pair_edge hL hM h10T hw10T0 h10r1
          · exact block_no_pair_edge hL hM h10T hw10T0 h10r1
          · exact block_no_pair_edge hL hM h10T hw10T0 h10r1
          · exact block_no_pair_edge hL hM h10T hw11T0 h10r1
          · exact block_no_pair_edge hL hM h10T hw11T0 h10r1
          · exact block_no_pair_edge hL hM h10T hw11T0 h10r1
          · exact block_no_pair_edge hL hM h10T hw11T0 h10r1
      rcases haW with ha' | ha' | ha' | ha' <;> rcases hbW with hb' | hb' | hb' | hb' <;>
        rw [ha'] at hab ha6 hya ⊢ <;> rw [hb'] at hab hrb5 hbT hyb ⊢
      · exact (hab rfl).elim
      · exact (do_S8_T9 w8 w9 c1 c2 b1 b2 hw8W hw9W h89 h810 h811 h910 h911 hc01 hc02 hc12 hA8 hA9 hb1 hb2 ha6 hrb5 hbT hya hyb).elim
      · exact (do_S8_T10 w8 w9 w10 w11 c1 c2 b1 b2 hw10T0 hw11T0 hw8W hw9W hw10W hw11W h89 h810 h811 h910 h911 h1011 hc01 hc02 hc12 hA8 hA9 hb1 hb2 ha6 hrb5 hbT hya hyb).elim
      · exact (do_S8_T10 w8 w9 w11 w10 c1 c2 b1 b2 hw11T0 hw10T0 hw8W hw9W hw11W hw10W h89 h811 h810 h911 h910 h1011.symm hc01 hc02 hc12 hA8 hA9 hb1 hb2 ha6 hrb5 hbT hya hyb).elim
      · exact (do_S8_T9 w9 w8 c2 c1 b2 b1 hw9W hw8W h89.symm h910 h911 h810 h811 hc02 hc01 hc12.symm hA9 hA8 hb2 hb1 ha6 hrb5 hbT hya hyb).elim
      · exact (hab rfl).elim
      · exact (do_S8_T10 w9 w8 w10 w11 c2 c1 b2 b1 hw10T0 hw11T0 hw9W hw8W hw10W hw11W h89.symm h910 h911 h810 h811 h1011 hc02 hc01 hc12.symm hA9 hA8 hb2 hb1 ha6 hrb5 hbT hya hyb).elim
      · exact (do_S8_T10 w9 w8 w11 w10 c2 c1 b2 b1 hw11T0 hw10T0 hw9W hw8W hw11W hw10W h89.symm h911 h910 h811 h810 h1011.symm hc02 hc01 hc12.symm hA9 hA8 hb2 hb1 ha6 hrb5 hbT hya hyb).elim
      · exact (do_S10_T8 w8 w9 w10 w11 c1 c2 b1 b2 hw10T0 hw11T0 hw8W hw9W hw10W hw11W h89 h810 h811 h910 h911 h1011 hc01 hc02 hc12 hA8 hA9 hb1 hb2 ha6 hrb5 hbT hya hyb).elim
      · exact (do_S10_T8 w9 w8 w10 w11 c2 c1 b2 b1 hw10T0 hw11T0 hw9W hw8W hw10W hw11W h89.symm h910 h911 h810 h811 h1011 hc02 hc01 hc12.symm hA9 hA8 hb2 hb1 ha6 hrb5 hbT hya hyb).elim
      · exact (hab rfl).elim
      · exact do_S10_T11 w10 w11 hw10T0 hw11T0 hw10W hw11W h810 h811 h910 h911 h1011 ha6 hrb5 hbT hya hyb
      · exact (do_S10_T8 w8 w9 w11 w10 c1 c2 b1 b2 hw11T0 hw10T0 hw8W hw9W hw11W hw10W h89 h811 h810 h911 h910 h1011.symm hc01 hc02 hc12 hA8 hA9 hb1 hb2 ha6 hrb5 hbT hya hyb).elim
      · exact (do_S10_T8 w9 w8 w11 w10 c2 c1 b2 b1 hw11T0 hw10T0 hw9W hw8W hw11W hw10W h89.symm h911 h910 h811 h810 h1011.symm hc02 hc01 hc12.symm hA9 hA8 hb2 hb1 ha6 hrb5 hbT hya hyb).elim
      · exact do_S10_T11 w11 w10 hw11T0 hw10T0 hw11W hw10W h811 h810 h911 h910 h1011.symm ha6 hrb5 hbT hya hyb
      · exact (hab rfl).elim
    rcases hpST with hp6 | hpT <;> rcases hqST with hq6 | hqT
    · -- C2: p, q in S6W
      have hpW : p ∈ W := hXW_W hpXW; have hqW : q ∈ W := hXW_W hqXW
      rw [hWeq] at hpW hqW; simp only [mem_insert, mem_singleton] at hpW hqW
      have do_S89 : 6 ≤ rdeg M A w8 → 6 ≤ rdeg M A w9 → ({y2, w8} : B) ∈ E → ({y2, w9} : B) ∈ E → False := fun hr8 hr9 h8 h9 => by
        cases b1 <;> cases b2
        · exact (h2 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
            T0 w8 w9 w10 w11 c1 c2 false false hxT0 hw10T0 hw11T0 hw8W hw9W hw10W hw11W
            h89 h810 h811 h910 h911 h1011 hc01 hc02 hc12 hA8 hA9 hb1 hb2 hYle5 hY5_ind hY5le2 hS62
            y1 y2 hy1 hy2 h12).1 (Or.inl rfl) hr8 hr9 h8 h9
        · exact (h2 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
            T0 w8 w9 w10 w11 c1 c2 false true hxT0 hw10T0 hw11T0 hw8W hw9W hw10W hw11W
            h89 h810 h811 h910 h911 h1011 hc01 hc02 hc12 hA8 hA9 hb1 hb2 hYle5 hY5_ind hY5le2 hS62
            y1 y2 hy1 hy2 h12).1 (Or.inl rfl) hr8 hr9 h8 h9
        · exact (h2 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
            T0 w9 w8 w10 w11 c2 c1 false true hxT0 hw10T0 hw11T0 hw9W hw8W hw10W hw11W
            h89.symm h910 h911 h810 h811 h1011 hc02 hc01 hc12.symm hA9 hA8 hb2 hb1 hYle5 hY5_ind hY5le2 hS62
            y1 y2 hy1 hy2 h12).1 (Or.inl rfl) hr9 hr8 h9 h8
        · exact (h2 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
            T0 w8 w9 w10 w11 c1 c2 true true hxT0 hw10T0 hw11T0 hw8W hw9W hw10W hw11W
            h89 h810 h811 h910 h911 h1011 hc01 hc02 hc12 hA8 hA9 hb1 hb2 hYle5 hY5_ind hY5le2 hS62
            y1 y2 hy1 hy2 h12).1 (Or.inr rfl) hr8 hr9 h8 h9
      have do_S810 : ∀ (s8 s9 s10 s11 : V) (j1 j2 : I) (k1 k2 : Bool),
          s10 ∈ T0.1 → s11 ∈ T0.1 → s8 ∈ W → s9 ∈ W → s10 ∈ W → s11 ∈ W →
          s8 ≠ s9 → s8 ≠ s10 → s8 ≠ s11 → s9 ≠ s10 → s9 ≠ s11 → s10 ≠ s11 →
          c T0 ≠ j1 → c T0 ≠ j2 → j1 ≠ j2 → (({x0, s8} : B), j1) ∈ A → (({x0, s9} : B), j2) ∈ A →
          (if k1 then (∀ y ∈ Y, j1 ∈ used c A y) else ((univ : Finset I) \ used c A x0 ⊆ used c A s8)) →
          (if k2 then (∀ y ∈ Y, j2 ∈ used c A y) else ((univ : Finset I) \ used c A x0 ⊆ used c A s9)) →
          6 ≤ rdeg M A s8 → 6 ≤ rdeg M A s10 → ({y2, s8} : B) ∈ E → ({y2, s10} : B) ∈ E → False :=
        fun s8 s9 s10 s11 j1 j2 k1 k2 h10T h11T h8W h9W h10W h11W hn89 hn810 hn811 hn910 hn911 hn1011 hj01 hj02 hj12 hAs8 hAs9 hk1 hk2 hr8 hr10 h8 h10 =>
          (h2 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
            T0 s8 s9 s10 s11 j1 j2 k1 k2 hxT0 h10T h11T h8W h9W h10W h11W
            hn89 hn810 hn811 hn910 hn911 hn1011 hj01 hj02 hj12 hAs8 hAs9 hk1 hk2 hYle5 hY5_ind hY5le2 hS62
            y1 y2 hy1 hy2 h12).2.1 hr8 hr10 h8 h10
      have do_S1011 : 6 ≤ rdeg M A w10 → 6 ≤ rdeg M A w11 → ({y2, w10} : B) ∈ E → ({y2, w11} : B) ∈ E →
          ({w10, w11} : B) ∉ E ∧ (∀ r ∈ XW, ({w10, r} : B) ∈ E → ({r, w11} : B) ∉ E) ∧
          (∀ r1 ∈ XW, ∀ r2 ∈ XW, ({w10, r1} : B) ∈ E → ({r1, r2} : B) ∈ E → ({r2, w11} : B) ∉ E) := by
        intro hr10 hr11 hy10 hy11
        have hS6eq : W.filter (fun w => 6 ≤ rdeg M A w) = {w10, w11} := (eq_of_subset_of_card_le
          (fun z hz => by
            rcases (show z = w10 ∨ z = w11 by simpa using hz) with rfl | rfl
            · exact mem_filter.mpr ⟨hw10W, hr10⟩
            · exact mem_filter.mpr ⟨hw11W, hr11⟩)
          (by rw [card_pair h1011]; exact hS62)).symm
        have hr8le5 : rdeg M A w8 ≤ 5 := by
          by_contra! h6
          have hm : w8 ∈ ({w10, w11} : B) := hS6eq ▸ mem_filter.mpr ⟨hw8W, h6⟩
          rcases (show w8 = w10 ∨ w8 = w11 by simpa using hm) with h | h; exact h810 h; exact h811 h
        have hr9le5 : rdeg M A w9 ≤ 5 := by
          by_contra! h6
          have hm : w9 ∈ ({w10, w11} : B) := hS6eq ▸ mem_filter.mpr ⟨hw9W, h6⟩
          rcases (show w9 = w10 ∨ w9 = w11 by simpa using hm) with h | h; exact h910 h; exact h911 h
        refine ⟨hno1011, ?_, ?_⟩
        · intro r hrXW h10r hr11'
          have hr5 : 5 ≤ rdeg M A r := hXW5 r hrXW
          have hrW : r ∈ W := hXW_W hrXW; rw [hWeq] at hrW; simp only [mem_insert, mem_singleton] at hrW
          rcases hrW with hr' | hr' | hr' | hr' <;> rw [hr'] at hr5 h10r hr11'
          · exact (h2 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
              T0 w8 w9 w10 w11 c1 c2 b1 b2 hxT0 hw10T0 hw11T0 hw8W hw9W hw10W hw11W
              h89 h810 h811 h910 h911 h1011 hc01 hc02 hc12 hA8 hA9 hb1 hb2 hYle5 hY5_ind hY5le2 hS62
              y1 y2 hy1 hy2 h12).2.2.1 hr10 hr11 hr8le5 hr9le5 hr5 hy10 hy11 (pair_symm h10r) hr11'
          · exact (h2 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
              T0 w9 w8 w10 w11 c2 c1 b2 b1 hxT0 hw10T0 hw11T0 hw9W hw8W hw10W hw11W
              h89.symm h910 h911 h810 h811 h1011 hc02 hc01 hc12.symm hA9 hA8 hb2 hb1 hYle5 hY5_ind hY5le2 hS62
              y1 y2 hy1 hy2 h12).2.2.1 hr10 hr11 hr9le5 hr8le5 hr5 hy10 hy11 (pair_symm h10r) hr11'
          · exact hno_self w10 h10r
          · exact hno1011 h10r
        · intro r1 hr1XW r2 hr2XW h10r1 hr12 hr211
          have hr1_5 : 5 ≤ rdeg M A r1 := hXW5 r1 hr1XW
          have hr2_5 : 5 ≤ rdeg M A r2 := hXW5 r2 hr2XW
          have hr1W : r1 ∈ W := hXW_W hr1XW; have hr2W : r2 ∈ W := hXW_W hr2XW
          rw [hWeq] at hr1W hr2W; simp only [mem_insert, mem_singleton] at hr1W hr2W
          rcases hr1W with hr1' | hr1' | hr1' | hr1' <;> rcases hr2W with hr2' | hr2' | hr2' | hr2' <;>
            rw [hr1'] at hr1_5 h10r1 hr12 <;> rw [hr2'] at hr2_5 hr12 hr211
          · exact hno_self w8 hr12
          · exact (h2 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
              T0 w8 w9 w10 w11 c1 c2 b1 b2 hxT0 hw10T0 hw11T0 hw8W hw9W hw10W hw11W
              h89 h810 h811 h910 h911 h1011 hc01 hc02 hc12 hA8 hA9 hb1 hb2 hYle5 hY5_ind hY5le2 hS62
              y1 y2 hy1 hy2 h12).2.2.2 hr10 hr11 hr8le5 hr9le5 hr1_5 hr2_5 hy10 hy11 h10r1 hr12 hr211
          · exact hno1011 hr211
          · exact hno_self w11 hr211
          · exact (h2 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
              T0 w9 w8 w10 w11 c2 c1 b2 b1 hxT0 hw10T0 hw11T0 hw9W hw8W hw10W hw11W
              h89.symm h910 h911 h810 h811 h1011 hc02 hc01 hc12.symm hA9 hA8 hb2 hb1 hYle5 hY5_ind hY5le2 hS62
              y1 y2 hy1 hy2 h12).2.2.2 hr10 hr11 hr9le5 hr8le5 hr1_5 hr2_5 hy10 hy11 h10r1 hr12 hr211
          · exact hno_self w9 hr12
          · exact hno1011 hr211
          · exact hno_self w11 hr211
          · exact hno_self w10 h10r1
          · exact hno_self w10 h10r1
          · exact hno_self w10 h10r1
          · exact hno_self w10 h10r1
          · exact hno1011 h10r1
          · exact hno1011 h10r1
          · exact hno1011 h10r1
          · exact hno1011 h10r1
      rcases hpW with hp' | hp' | hp' | hp' <;> rcases hqW with hq' | hq' | hq' | hq' <;>
        rw [hp'] at hpq hp6 hyp ⊢ <;> rw [hq'] at hpq hq6 hyq ⊢
      · exact (hpq rfl).elim
      · exact (do_S89 hp6 hq6 hyp hyq).elim
      · exact (do_S810 w8 w9 w10 w11 c1 c2 b1 b2 hw10T0 hw11T0 hw8W hw9W hw10W hw11W h89 h810 h811 h910 h911 h1011 hc01 hc02 hc12 hA8 hA9 hb1 hb2 hp6 hq6 hyp hyq).elim
      · exact (do_S810 w8 w9 w11 w10 c1 c2 b1 b2 hw11T0 hw10T0 hw8W hw9W hw11W hw10W h89 h811 h810 h911 h910 h1011.symm hc01 hc02 hc12 hA8 hA9 hb1 hb2 hp6 hq6 hyp hyq).elim
      · exact (do_S89 hq6 hp6 hyq hyp).elim
      · exact (hpq rfl).elim
      · exact (do_S810 w9 w8 w10 w11 c2 c1 b2 b1 hw10T0 hw11T0 hw9W hw8W hw10W hw11W h89.symm h910 h911 h810 h811 h1011 hc02 hc01 hc12.symm hA9 hA8 hb2 hb1 hp6 hq6 hyp hyq).elim
      · exact (do_S810 w9 w8 w11 w10 c2 c1 b2 b1 hw11T0 hw10T0 hw9W hw8W hw11W hw10W h89.symm h911 h910 h811 h810 h1011.symm hc02 hc01 hc12.symm hA9 hA8 hb2 hb1 hp6 hq6 hyp hyq).elim
      · exact (do_S810 w8 w9 w10 w11 c1 c2 b1 b2 hw10T0 hw11T0 hw8W hw9W hw10W hw11W h89 h810 h811 h910 h911 h1011 hc01 hc02 hc12 hA8 hA9 hb1 hb2 hq6 hp6 hyq hyp).elim
      · exact (do_S810 w9 w8 w10 w11 c2 c1 b2 b1 hw10T0 hw11T0 hw9W hw8W hw10W hw11W h89.symm h910 h911 h810 h811 h1011 hc02 hc01 hc12.symm hA9 hA8 hb2 hb1 hq6 hp6 hyq hyp).elim
      · exact (hpq rfl).elim
      · exact do_S1011 hp6 hq6 hyp hyq
      · exact (do_S810 w8 w9 w11 w10 c1 c2 b1 b2 hw11T0 hw10T0 hw8W hw9W hw11W hw10W h89 h811 h810 h911 h910 h1011.symm hc01 hc02 hc12 hA8 hA9 hb1 hb2 hq6 hp6 hyq hyp).elim
      · exact (do_S810 w9 w8 w11 w10 c2 c1 b2 b1 hw11T0 hw10T0 hw9W hw8W hw11W hw10W h89.symm h911 h910 h811 h810 h1011.symm hc02 hc01 hc12.symm hA9 hA8 hb2 hb1 hq6 hp6 hyq hyp).elim
      · exact hgoal_swap (do_S1011 hq6 hp6 hyq hyp)
      · exact (hpq rfl).elim
    · -- C3: p in S6W, q in T.1
      exact hC3 p q hpXW hqXW hpq hp6 hqT hyp hyq
    · -- C3 symmetric: p in T.1, q in S6W
      exact hgoal_swap (hC3 q p hqXW hpXW hpq.symm hq6 hpT hyq hyp)
    · -- C1: p, q in T.1
      have hp5 : 5 ≤ rdeg M A p := hXW5 p hpXW; have hq5 : 5 ≤ rdeg M A q := hXW5 q hqXW
      have hpW : p ∈ W := hXW_W hpXW; have hqW : q ∈ W := hXW_W hqXW
      rw [hWeq] at hpW hqW; simp only [mem_insert, mem_singleton] at hpW hqW
      have do_C1 : ∀ (s8 s9 s10 s11 : V) (j1 j2 : I) (k1 k2 : Bool),
          s10 ∈ T0.1 → s11 ∈ T0.1 → s8 ∈ W → s9 ∈ W → s10 ∈ W → s11 ∈ W →
          s8 ≠ s9 → s8 ≠ s10 → s8 ≠ s11 → s9 ≠ s10 → s9 ≠ s11 → s10 ≠ s11 →
          c T0 ≠ j1 → c T0 ≠ j2 → j1 ≠ j2 → (({x0, s8} : B), j1) ∈ A → (({x0, s9} : B), j2) ∈ A →
          (if k1 then (∀ y ∈ Y, j1 ∈ used c A y) else ((univ : Finset I) \ used c A x0 ⊆ used c A s8)) →
          (if k2 then (∀ y ∈ Y, j2 ∈ used c A y) else ((univ : Finset I) \ used c A x0 ⊆ used c A s9)) →
          s8 ∈ T.1 → s10 ∈ T.1 → 5 ≤ rdeg M A s8 → 5 ≤ rdeg M A s10 →
          ({y2, s8} : B) ∈ E → ({y2, s10} : B) ∈ E →
          ({s8, s10} : B) ∉ E ∧ (∀ r ∈ XW, ({s8, r} : B) ∈ E → ({r, s10} : B) ∉ E) ∧
          (∀ r1 ∈ XW, ∀ r2 ∈ XW, ({s8, r1} : B) ∈ E → ({r1, r2} : B) ∈ E → ({r2, s10} : B) ∉ E) := by
        intro s8 s9 s10 s11 j1 j2 k1 k2 h10T h11T h8W h9W h10W h11W hn89 hn810 hn811 hn910 hn911 hn1011 hj01 hj02 hj12 hAs8 hAs9 hk1 hk2 hs8T hs10T hr8 hr10 hy8 hy10
        have hno810 : ({s8, s10} : B) ∉ E := block_no_pair_edge hL hM hs8T hs10T
        have hnos1011 : ({s10, s11} : B) ∉ E := block_no_pair_edge hL hM h10T h11T
        have hWs : W = {s8, s9, s10, s11} := (eq_of_subset_of_card_le
          (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption)
          (by rw [card_insert_of_notMem (by simp [hn89, hn810, hn811]), card_insert_of_notMem (by simp [hn910, hn911]),
                  card_pair hn1011, hW4])).symm
        refine ⟨hno810, ?_, ?_⟩
        · intro r hrXW h8r hr10'
          have hr5 : 5 ≤ rdeg M A r := hXW5 r hrXW
          have hrW : r ∈ W := hXW_W hrXW; rw [hWs] at hrW; simp only [mem_insert, mem_singleton] at hrW
          rcases hrW with hr' | hr' | hr' | hr' <;> rw [hr'] at hr5 h8r hr10'
          · exact hno_self s8 h8r
          · exact ((h3 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
              T0 s8 s9 s10 s11 j1 j2 k1 k2 hxT0 h10T h11T h8W h9W h10W h11W
              hn89 hn810 hn811 hn910 hn911 hn1011 hj01 hj02 hj12 hAs8 hAs9 hk1 hk2 hYle5 hY5_ind hY5le2 hS62
              T y1 y2 y3 hTF hy1 hy2 h12 hy3Y hy3_ne1 hy3_ne2 hy3T).1 hs8T hs10T hr8 hr5 hr10 hy8 hy10).1
              (pair_symm h8r) hr10'
          · exact hno810 h8r
          · exact hnos1011 (pair_symm hr10')
        · intro r1 hr1XW r2 hr2XW h8r1 hr12 hr210
          have hr1_5 : 5 ≤ rdeg M A r1 := hXW5 r1 hr1XW
          have hr2_5 : 5 ≤ rdeg M A r2 := hXW5 r2 hr2XW
          have hr1W : r1 ∈ W := hXW_W hr1XW; have hr2W : r2 ∈ W := hXW_W hr2XW
          rw [hWs] at hr1W hr2W; simp only [mem_insert, mem_singleton] at hr1W hr2W
          rcases hr1W with hr1' | hr1' | hr1' | hr1' <;> rcases hr2W with hr2' | hr2' | hr2' | hr2' <;>
            rw [hr1'] at hr1_5 h8r1 hr12 <;> rw [hr2'] at hr2_5 hr12 hr210
          · exact hno_self s8 h8r1
          · exact hno_self s8 h8r1
          · exact hno_self s8 h8r1
          · exact hno_self s8 h8r1
          · exact hno810 hr210
          · exact hno_self s9 hr12
          · exact hno_self s10 hr210
          · exact hnos1011 (pair_symm hr210)
          · exact hno810 h8r1
          · exact hno810 h8r1
          · exact hno810 h8r1
          · exact hno810 h8r1
          · exact hno810 hr210
          · exact ((h3 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
              T0 s8 s9 s10 s11 j1 j2 k1 k2 hxT0 h10T h11T h8W h9W h10W h11W
              hn89 hn810 hn811 hn910 hn911 hn1011 hj01 hj02 hj12 hAs8 hAs9 hk1 hk2 hYle5 hY5_ind hY5le2 hS62
              T y1 y2 y3 hTF hy1 hy2 h12 hy3Y hy3_ne1 hy3_ne2 hy3T).1 hs8T hs10T hr8 hr2_5 hr10 hy8 hy10).2
              hr1_5 h8r1 hr12 hr210
          · exact hno_self s10 hr210
          · exact hnos1011 (pair_symm hr210)
      rcases hpW with hp' | hp' | hp' | hp' <;> rcases hqW with hq' | hq' | hq' | hq' <;>
        rw [hp'] at hpq hpT hp5 hyp ⊢ <;> rw [hq'] at hpq hqT hq5 hyq ⊢
      · exact (hpq rfl).elim
      · exact (hT_n89 ⟨hpT, hqT⟩).elim
      · exact do_C1 w8 w9 w10 w11 c1 c2 b1 b2 hw10T0 hw11T0 hw8W hw9W hw10W hw11W h89 h810 h811 h910 h911 h1011 hc01 hc02 hc12 hA8 hA9 hb1 hb2 hpT hqT hp5 hq5 hyp hyq
      · exact do_C1 w8 w9 w11 w10 c1 c2 b1 b2 hw11T0 hw10T0 hw8W hw9W hw11W hw10W h89 h811 h810 h911 h910 h1011.symm hc01 hc02 hc12 hA8 hA9 hb1 hb2 hpT hqT hp5 hq5 hyp hyq
      · exact (hT_n89 ⟨hqT, hpT⟩).elim
      · exact (hpq rfl).elim
      · exact do_C1 w9 w8 w10 w11 c2 c1 b2 b1 hw10T0 hw11T0 hw9W hw8W hw10W hw11W h89.symm h910 h911 h810 h811 h1011 hc02 hc01 hc12.symm hA9 hA8 hb2 hb1 hpT hqT hp5 hq5 hyp hyq
      · exact do_C1 w9 w8 w11 w10 c2 c1 b2 b1 hw11T0 hw10T0 hw9W hw8W hw11W hw10W h89.symm h911 h910 h811 h810 h1011.symm hc02 hc01 hc12.symm hA9 hA8 hb2 hb1 hpT hqT hp5 hq5 hyp hyq
      · exact hgoal_swap (do_C1 w8 w9 w10 w11 c1 c2 b1 b2 hw10T0 hw11T0 hw8W hw9W hw10W hw11W h89 h810 h811 h910 h911 h1011 hc01 hc02 hc12 hA8 hA9 hb1 hb2 hqT hpT hq5 hp5 hyq hyp)
      · exact hgoal_swap (do_C1 w9 w8 w10 w11 c2 c1 b2 b1 hw10T0 hw11T0 hw9W hw8W hw10W hw11W h89.symm h910 h911 h810 h811 h1011 hc02 hc01 hc12.symm hA9 hA8 hb2 hb1 hqT hpT hq5 hp5 hyq hyp)
      · exact (hpq rfl).elim
      · exact (hT_n1011 ⟨hpT, hqT⟩).elim
      · exact hgoal_swap (do_C1 w8 w9 w11 w10 c1 c2 b1 b2 hw11T0 hw10T0 hw8W hw9W hw11W hw10W h89 h811 h810 h911 h910 h1011.symm hc01 hc02 hc12 hA8 hA9 hb1 hb2 hqT hpT hq5 hp5 hyq hyp)
      · exact hgoal_swap (do_C1 w9 w8 w11 w10 c2 c1 b2 b1 hw11T0 hw10T0 hw9W hw8W hw11W hw10W h89.symm h911 h910 h811 h810 h1011.symm hc02 hc01 hc12.symm hA9 hA8 hb2 hb1 hqT hpT hq5 hp5 hyq hyp)
      · exact (hT_n1011 ⟨hqT, hpT⟩).elim
      · exact (hpq rfl).elim

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1
