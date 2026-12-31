import OMAReductions.R_efx_pareto_optimal_allocation_three_types_of_goods_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_efx_pareto_optimal_allocation_three_types_of_goods_R1_H3_R1_H2_R1_H2

open Finset

def single (c : Fin 3) : Fin 3 → ℕ :=
  fun r => if r = c then 1 else 0

lemma single_self (c : Fin 3) : single c c = 1 := by
  simp [single]

lemma eq_single_of_sum_eq_one (z : Fin 3 → ℕ) (hz : ∑ r, z r = 1) :
    ∃ c : Fin 3, z = single c := by
  rw [Fin.sum_univ_three] at hz
  by_cases h0 : z 0 = 1
  · refine ⟨0, funext fun r => ?_⟩
    fin_cases r <;> simp [single] <;> omega
  · by_cases h1 : z 1 = 1
    · refine ⟨1, funext fun r => ?_⟩
      fin_cases r <;> simp [single] <;> omega
    · refine ⟨2, funext fun r => ?_⟩
      fin_cases r <;> simp [single] <;> omega

end OMA.P_efx_pareto_optimal_allocation_three_types_of_goods_R1_H3_R1_H2_R1_H2

open Finset OMA.P_efx_pareto_optimal_allocation_three_types_of_goods_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_efx_pareto_optimal_allocation_three_types_of_goods_R1_H3_R1_H2_R1.H2 := by
  classical
  intro T _ _ n d m w R s hd hlt hs hrs htotal hcut x hx_pos hx_sum
  let K : Finset (Fin n) := Rᶜ
  let copies (t : T) (c : Fin 3) : Finset ↥K :=
    univ.filter fun u : ↥K => w u.1 = t ∧ x u = single c
  have hK_card : K.card + R.card = n := by
    dsimp only [K]
    rw [card_compl, Fintype.card_fin, Nat.sub_add_cancel hlt.le]
  have h_ku_bound : ∀ (U : Finset T) (V : Finset (Fin 3)),
      (∀ t ∈ U, ∀ c : Fin 3, c ∉ V → (copies t c).card < 5 * d) →
      (K.filter fun i => w i ∈ U).card ≤
        (∑ c ∈ V, (m c - s c)) + d + Fintype.card T * 3 * (5 * d) := by
    intro U V hsmall
    let KU : Finset ↥K := univ.filter fun u : ↥K => w u.1 ∈ U
    have hKU_card : (K.filter fun i => w i ∈ U).card = KU.card := by
      have hmap : KU.map ⟨Subtype.val, Subtype.val_injective⟩ = K.filter fun i => w i ∈ U := by
        ext i
        simp only [KU, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨⟨j, hjK⟩, hwj, rfl⟩
          exact ⟨hjK, hwj⟩
        · rintro ⟨hiK, hwi⟩
          exact ⟨⟨i, hiK⟩, hwi, rfl⟩
      rw [← hmap, card_map]
    rw [hKU_card]
    let P2a : Finset ↥K := V.biUnion fun c => univ.filter fun u : ↥K => 1 ≤ x u c
    let P1 : Finset ↥K := univ.filter fun u : ↥K => 2 ≤ ∑ r, x u r
    let P2b : Finset ↥K := (U ×ˢ Vᶜ).biUnion fun p => copies p.1 p.2
    have hsub : KU ⊆ (P2a ∪ P1) ∪ P2b := by
      intro u hu
      have hwu : w u.1 ∈ U := (mem_filter.mp hu).2
      by_cases h2 : 2 ≤ ∑ r, x u r
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h2⟩))
      · have h1 : ∑ r, x u r = 1 := by
          have := hx_pos u
          omega
        obtain ⟨c, hc⟩ := eq_single_of_sum_eq_one (x u) h1
        by_cases hcV : c ∈ V
        · apply mem_union_left
          apply mem_union_left
          refine mem_biUnion.mpr ⟨c, hcV, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
          rw [hc, single_self]
        · apply mem_union_right
          refine mem_biUnion.mpr ⟨(w u.1, c), mem_product.mpr ⟨hwu, mem_compl.mpr hcV⟩, ?_⟩
          exact mem_filter.mpr ⟨mem_univ _, rfl, hc⟩
    have hP2a : P2a.card ≤ ∑ c ∈ V, (m c - s c) := by
      refine (card_biUnion_le).trans (sum_le_sum fun c _ => ?_)
      calc (univ.filter fun u : ↥K => 1 ≤ x u c).card
          = ∑ _u ∈ univ.filter (fun u : ↥K => 1 ≤ x u c), 1 := by simp
        _ ≤ ∑ u ∈ univ.filter (fun u : ↥K => 1 ≤ x u c), x u c :=
            sum_le_sum fun u hu => (mem_filter.mp hu).2
        _ ≤ ∑ u : ↥K, x u c :=
            sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = m c - s c := hx_sum c
    have hP1 : P1.card ≤ d := by
      have hpt : ∀ u : ↥K, (if u ∈ P1 then 1 else 0) + 1 ≤ ∑ r, x u r := by
        intro u
        by_cases hu : u ∈ P1
        · simp only [if_pos hu]
          exact (mem_filter.mp hu).2
        · simp only [if_neg hu, zero_add]
          exact hx_pos u
      have hsum1 : ∑ u : ↥K, ((if u ∈ P1 then 1 else 0) + 1) ≤ ∑ u : ↥K, ∑ r, x u r :=
        sum_le_sum fun u _ => hpt u
      have hlhs : ∑ u : ↥K, ((if u ∈ P1 then 1 else 0) + 1) = P1.card + K.card := by
        rw [sum_add_distrib]
        simp [P1]
      have hrhs : (∑ u : ↥K, ∑ r, x u r) = K.card + d := by
        rw [sum_comm]
        have hms : (∑ r, ∑ u : ↥K, x u r) = ∑ r, (m r - s r) :=
          sum_congr rfl fun r _ => hx_sum r
        rw [hms]
        have hadd : (∑ r, (m r - s r)) + ∑ r, s r = ∑ r, m r := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun r _ => Nat.sub_add_cancel (hs r).le
        omega
      omega
    have hP2b : P2b.card ≤ Fintype.card T * 3 * (5 * d) := by
      calc P2b.card
          ≤ ∑ p ∈ U ×ˢ Vᶜ, (copies p.1 p.2).card := card_biUnion_le
        _ ≤ ∑ _p ∈ U ×ˢ Vᶜ, (5 * d) := by
            refine sum_le_sum fun p hp => ?_
            rcases mem_product.mp hp with ⟨hp1, hp2⟩
            exact (hsmall p.1 hp1 p.2 (mem_compl.mp hp2)).le
        _ = (U ×ˢ Vᶜ).card * (5 * d) := by simp
        _ = U.card * (Vᶜ).card * (5 * d) := by rw [card_product, mul_assoc]
        _ ≤ Fintype.card T * 3 * (5 * d) := by
            have hU : U.card ≤ Fintype.card T := card_le_univ U
            have hV : (Vᶜ).card ≤ 3 := (card_le_univ Vᶜ).trans (by simp)
            exact Nat.mul_le_mul_right (5 * d) (Nat.mul_le_mul hU hV)
    calc KU.card
        ≤ ((P2a ∪ P1) ∪ P2b).card := card_le_card hsub
      _ ≤ (P2a ∪ P1).card + P2b.card := card_union_le _ _
      _ ≤ P2a.card + P1.card + P2b.card := Nat.add_le_add_right (card_union_le _ _) _
      _ ≤ (∑ c ∈ V, (m c - s c)) + d + Fintype.card T * 3 * (5 * d) :=
          Nat.add_le_add (Nat.add_le_add hP2a hP1) hP2b
  let Slot := Σ c : Fin 3, Fin (s c)
  let rel1 (i : ↥R) (sl : Slot) : Prop := 5 * d ≤ (copies (w i.1) sl.1).card
  have hHall1 : ∀ S : Finset ↥R,
      S.card ≤ (univ.filter fun sl : Slot => ∃ i ∈ S, rel1 i sl).card := by
    intro S
    let U : Finset T := S.image fun i : ↥R => w i.1
    let V : Finset (Fin 3) := univ.filter fun c : Fin 3 => ∃ t ∈ U, 5 * d ≤ (copies t c).card
    have hsmall : ∀ t ∈ U, ∀ c : Fin 3, c ∉ V → (copies t c).card < 5 * d := by
      intro t ht c hcV
      have hnot : ∀ t' ∈ U, (copies t' c).card < 5 * d := by
        simpa [V] using hcV
      exact hnot t ht
    have hR_le : (R.filter fun j => w j ∈ U).card ≤ ∑ c ∈ V, s c := by
      by_contra! hgt
      have h1 := hcut U V hgt
      have h2 := h_ku_bound U V hsmall
      exact (h1.trans_le h2).false
    have hS_le : S.card ≤ (R.filter fun j => w j ∈ U).card := by
      rw [← card_map ⟨Subtype.val, Subtype.val_injective⟩]
      refine card_le_card fun j hj => ?_
      rcases mem_map.mp hj with ⟨i, hiS, rfl⟩
      exact mem_filter.mpr ⟨i.2, mem_image_of_mem _ hiS⟩
    have hV_le : (∑ c ∈ V, s c) ≤ (univ.filter fun sl : Slot => ∃ i ∈ S, rel1 i sl).card := by
      let VS : Finset (Σ c : Fin 3, Fin (s c)) := V.sigma fun c => (univ : Finset (Fin (s c)))
      have hVS_card : VS.card = ∑ c ∈ V, s c := by
        rw [show VS.card = ∑ c ∈ V, (univ : Finset (Fin (s c))).card from card_sigma V _]
        simp
      rw [← hVS_card]
      refine card_le_card fun sl hsl => ?_
      have hslV : sl.1 ∈ V := (mem_sigma.mp hsl).1
      obtain ⟨t, htU, hcop⟩ := (mem_filter.mp hslV).2
      obtain ⟨i, hiS, rfl⟩ := mem_image.mp htU
      exact mem_filter.mpr ⟨mem_univ _, i, hiS, hcop⟩
    exact hS_le.trans (hR_le.trans hV_le)
  obtain ⟨φ, hφ_inj, hφ_rel⟩ :=
    (Fintype.all_card_le_filter_rel_iff_exists_injective rel1).mp hHall1
  have hSlot_card : Fintype.card ↥R = Fintype.card Slot := by
    simp [Slot, Fintype.card_coe, hrs]
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hSlot_card⟩
  let eφ : ↥R ≃ Slot := Equiv.ofBijective φ hφ_bij
  let X : Fin n → Fin 3 → ℕ := fun i =>
    if h : i ∈ R then single (eφ ⟨i, h⟩).1
    else x ⟨i, mem_compl.mpr h⟩
  refine ⟨X, ?_, ?_⟩
  · intro c
    rw [← sum_compl_add_sum R (fun i => X i c)]
    have hRc_sum : (∑ i ∈ Rᶜ, X i c) = m c - s c := by
      rw [← sum_coe_sort Rᶜ (fun i => X i c)]
      have heq : ∀ u : ↥(Rᶜ), X u.1 c = x u c := by
        intro u
        have huR : u.1 ∉ R := mem_compl.mp u.2
        simp [X, dif_neg huR]
      rw [sum_congr rfl fun u _ => heq u]
      exact hx_sum c
    have hR_sum : (∑ i ∈ R, X i c) = s c := by
      rw [← sum_coe_sort R (fun i => X i c)]
      have heq : ∀ u : ↥R, X u.1 c = single (eφ u).1 c := by
        intro u
        simp [X, dif_pos u.2]
      rw [sum_congr rfl fun u _ => heq u]
      rw [eφ.sum_comp (fun sl : Slot => single sl.1 c)]
      change (∑ sl : (Σ c' : Fin 3, Fin (s c')), single sl.1 c) = s c
      rw [Fintype.sum_sigma]
      fin_cases c <;> simp [Fin.sum_univ_three, single]
    rw [hRc_sum, hR_sum, Nat.sub_add_cancel (hs c).le]
  · intro A hA
    let rel2 (a : ↥A) (u : ↥K) : Prop := w a.1 = w u.1 ∧ X a.1 = x u
    have hHall2 : ∀ S : Finset ↥A,
        S.card ≤ (univ.filter fun u : ↥K => ∃ a ∈ S, rel2 a u).card := by
      intro S
      by_cases hSR : ∃ a ∈ S, a.1 ∈ R
      · obtain ⟨a, haS, haR⟩ := hSR
        have hS_le : S.card ≤ 5 * d :=
          (card_le_univ S).trans ((by simp : Fintype.card ↥A = A.card).le.trans hA)
        have h5d : 5 * d ≤ (copies (w a.1) (eφ ⟨a.1, haR⟩).1).card :=
          hφ_rel ⟨a.1, haR⟩
        have hcop_le : (copies (w a.1) (eφ ⟨a.1, haR⟩).1).card ≤
            (univ.filter fun u : ↥K => ∃ a' ∈ S, rel2 a' u).card := by
          refine card_le_card fun u hu => ?_
          obtain ⟨hwu, hxu⟩ := (mem_filter.mp hu).2
          refine mem_filter.mpr ⟨mem_univ _, a, haS, hwu.symm, ?_⟩
          simp only [X, dif_pos haR]
          exact hxu.symm
        exact hS_le.trans (h5d.trans hcop_le)
      · simp only [not_exists, not_and] at hSR
        let emb : ↥S ↪ ↥K :=
          ⟨fun a => ⟨a.1.1, mem_compl.mpr (hSR a.1 a.2)⟩,
           fun a b hab => by
             ext1; ext1
             exact congr_arg (fun u : ↥K => u.1) hab⟩
        have hS_eq : S.card = ((univ : Finset ↥S).map emb).card := by
          simp
        rw [hS_eq]
        refine card_le_card fun u hu => ?_
        rcases mem_map.mp hu with ⟨a, _, rfl⟩
        have haR : a.1.1 ∉ R := hSR a.1 a.2
        refine mem_filter.mpr ⟨mem_univ _, a.1, a.2, rfl, ?_⟩
        simp only [X, dif_neg haR]
        rfl
    obtain ⟨f₀, hf₀_inj, hf₀_rel⟩ :=
      (Fintype.all_card_le_filter_rel_iff_exists_injective rel2).mp hHall2
    have hK_pos : 0 < K.card := by omega
    obtain ⟨i₀, hi₀⟩ := card_pos.mp hK_pos
    let u₀ : ↥K := ⟨i₀, hi₀⟩
    let f : Fin n → ↥K := fun i => if hi : i ∈ A then f₀ ⟨i, hi⟩ else u₀
    refine ⟨f, ?_, ?_⟩
    · intro i hi j hj hij
      simp only [mem_coe] at hi hj
      simp only [f, dif_pos hi, dif_pos hj] at hij
      exact congrArg Subtype.val (hf₀_inj hij)
    · intro i hi
      simp only [f, dif_pos hi]
      exact hf₀_rel ⟨i, hi⟩
